// SPDX-License-Identifier: MPL-2.0
//! Private state and an exclusive lifetime lock for a session root.
//! Filesystem identity, rather than a path spelling, protects this state from
//! the shell's own mutations. External programs retain their OS permissions.

use anyhow::{bail, Context, Result};
use cap_std::fs::Dir;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::HashSet;
use std::fs::{self, File, OpenOptions};
use std::io::{self, Write};
use std::path::{Path, PathBuf};

#[cfg(unix)]
use std::os::unix::fs::{DirBuilderExt, MetadataExt, OpenOptionsExt};

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq, Serialize, Deserialize)]
struct Identity {
    device: u64,
    inode: u64,
}

#[cfg(unix)]
fn identity(meta: &fs::Metadata) -> Identity {
    Identity {
        device: meta.dev(),
        inode: meta.ino(),
    }
}

/// State associated with one canonical session root. Dropping it releases the lock.
pub struct SessionState {
    pub directory: PathBuf,
    directory_handle: File,
    _application_handle: File,
    _root_handle: File,
    root_identity: Identity,
    protected: Identity,
    private_root: Identity,
    ancestors: HashSet<Identity>,
    root_inside_state: bool,
    #[cfg(unix)]
    _lock: nix::fcntl::Flock<File>,
}

impl SessionState {
    /// Determine the directory without opening or locking a session.
    pub fn directory_for(root: &Path) -> Result<PathBuf> {
        let base = match std::env::var_os("XDG_STATE_HOME")
            .map(PathBuf::from)
            .filter(|p| p.is_absolute())
        {
            Some(value) => value,
            None => {
                PathBuf::from(std::env::var_os("HOME").context("HOME is required for shell state")?)
                    .join(".local/state")
            }
        };
        if !base.is_absolute() {
            bail!("XDG state directory must be absolute");
        }
        let canonical = fs::canonicalize(root)?;
        let hash = Sha256::digest(canonical.as_os_str().as_encoded_bytes());
        Ok(base.join("valence-shell").join(hex::encode(hash)))
    }

    #[cfg(unix)]
    #[allow(
        clippy::disallowed_methods,
        reason = "owner-only state namespace, outside command path mutation APIs"
    )]
    pub fn open(root: &Path) -> Result<Self> {
        use nix::errno::Errno;
        use nix::fcntl::{Flock, FlockArg};
        let directory = Self::directory_for(root)?;
        let application = directory
            .parent()
            .context("state directory has no parent")?;
        create_durably(application)?;
        let application_handle = private_directory(application)?;
        create_durably(&directory)?;
        let directory_handle = private_directory(&directory)?;
        let root_file = OpenOptions::new()
            .read(true)
            .custom_flags(libc::O_DIRECTORY | libc::O_NOFOLLOW | libc::O_CLOEXEC)
            .open(root)?;
        let root_identity = identity(&root_file.metadata()?);
        let root_handle = root_file.try_clone()?;
        let lock = match Flock::lock(root_file, FlockArg::LockExclusiveNonblock) {
            Ok(lock) => lock,
            Err((_, Errno::EOPNOTSUPP | Errno::EINVAL | Errno::EBADF)) => {
                // A lack of directory-lock support permits a fallback. Contention
                // never does: both shells must contend for the same lock.
                let lock_file = OpenOptions::new()
                    .read(true)
                    .write(true)
                    .create(true)
                    .truncate(false)
                    .mode(0o600)
                    .custom_flags(libc::O_NOFOLLOW | libc::O_CLOEXEC)
                    .open(directory.join("lock"))?;
                vet_file(&lock_file)?;
                Flock::lock(lock_file, FlockArg::LockExclusiveNonblock)
                    .map_err(|(_, error)| anyhow::anyhow!("session root is locked: {error}"))?
            }
            Err((_, error)) => bail!("session root is locked or cannot be locked: {error}"),
        };
        for ancestor in root.ancestors() {
            File::open(ancestor)?.sync_all()?;
        }
        let binding_path = directory.join("root.json");
        match OpenOptions::new()
            .read(true)
            .write(true)
            .create_new(true)
            .mode(0o600)
            .custom_flags(libc::O_NOFOLLOW | libc::O_CLOEXEC)
            .open(&binding_path)
        {
            Ok(mut file) => {
                file.write_all(&serde_json::to_vec(&root_identity)?)?;
                file.sync_all()?;
            }
            Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {
                let file = OpenOptions::new()
                    .read(true)
                    .custom_flags(libc::O_NOFOLLOW | libc::O_CLOEXEC)
                    .open(&binding_path)?;
                vet_file(&file)?;
                let saved: Identity = serde_json::from_reader(file)
                    .context("state root binding is incomplete or damaged")?;
                if saved != root_identity {
                    bail!("session root identity changed; saved history was refused");
                }
            }
            Err(error) => return Err(error.into()),
        }
        directory_handle.sync_all()?;
        let protected = identity(&application_handle.metadata()?);
        let private_root = identity(&directory_handle.metadata()?);
        let mut ancestors = HashSet::new();
        for path in directory.ancestors() {
            ancestors.insert(identity(&fs::metadata(path)?));
        }
        let root_inside_state = root_identity == protected
            || root_identity == private_root
            || root
                .ancestors()
                .map(fs::metadata)
                .collect::<io::Result<Vec<_>>>()?
                .iter()
                .any(|meta| identity(meta) == protected);
        Ok(Self {
            directory,
            directory_handle,
            _application_handle: application_handle,
            _root_handle: root_handle,
            root_identity,
            protected,
            private_root,
            ancestors,
            root_inside_state,
            _lock: lock,
        })
    }

    #[cfg(not(unix))]
    pub fn open(_root: &Path) -> Result<Self> {
        bail!("private state locking is currently supported on Unix")
    }

    #[cfg(unix)]
    pub(crate) fn check_root(&self, root: &Dir) -> Result<()> {
        use cap_fs_ext::MetadataExt;
        let meta = root.dir_metadata()?;
        if (Identity {
            device: meta.dev(),
            inode: meta.ino(),
        }) != self.root_identity
        {
            bail!("session root changed while its capability was being opened");
        }
        Ok(())
    }

    #[cfg(not(unix))]
    pub(crate) fn check_root(&self, _root: &Dir) -> Result<()> {
        bail!("Unix state protection is required")
    }

    /// Check through the root capability, including resolved aliases and the
    /// existing parents of a path whose final components have not been created.
    #[cfg(unix)]
    pub fn protect(&self, root: &Dir, relative: &Path) -> Result<()> {
        use cap_fs_ext::MetadataExt;
        if self.root_inside_state {
            bail!("the private shell state namespace is protected");
        }
        if self.protect_without_symlinks(root, relative)? {
            return Ok(());
        }
        // Some Unix canonicalization implementations open the final entry.
        // Refuse special files before that operation can wait on a FIFO.
        if let Ok(meta) = root.metadata(relative) {
            if !meta.is_file() && !meta.is_dir() {
                bail!("state protection refuses a non-regular filesystem entry");
            }
            let target = Identity {
                device: meta.dev(),
                inode: meta.ino(),
            };
            if self.ancestors.contains(&target) {
                bail!("shell state and its ancestors are protected");
            }
            if meta.is_file() && meta.nlink() > 1 && self.contains_private_file(target)? {
                bail!("a hard-link alias of private shell state is protected");
            }
        }
        let mut existing = relative;
        let resolved = loop {
            match root.canonicalize(existing) {
                Ok(path) => break path,
                Err(error)
                    if error.kind() == io::ErrorKind::NotFound
                        || root
                            .symlink_metadata(existing)
                            .is_ok_and(|meta| meta.is_symlink()) =>
                {
                    // An outside-pointing link may itself be removed. Its parent
                    // must still pass protection; write APIs separately refuse
                    // following the link out of the root capability.
                    existing = existing
                        .parent()
                        .filter(|p| !p.as_os_str().is_empty())
                        .unwrap_or(Path::new("."));
                    if existing == Path::new(".") {
                        break PathBuf::from(".");
                    }
                }
                Err(error) => return Err(error.into()),
            }
        };
        // Walk the canonical path once through directory handles. Reopening
        // every prefix from the root made a depth-d check quadratic in d.
        use nix::fcntl::{openat, OFlag};
        use nix::sys::stat::Mode;
        use std::os::fd::AsFd;
        let mut directory = File::from(root.as_fd().try_clone_to_owned()?);
        let mut components = resolved.components().peekable();
        while let Some(component) = components.next() {
            if component == std::path::Component::CurDir {
                continue;
            }
            // canonicalize supplied a root-relative path. No-follow opens
            // retain that confinement if a component changes during the walk.
            match openat(
                &directory,
                component.as_os_str(),
                OFlag::O_RDONLY
                    | OFlag::O_DIRECTORY
                    | OFlag::O_NOFOLLOW
                    | OFlag::O_CLOEXEC
                    | OFlag::O_NONBLOCK,
                Mode::empty(),
            ) {
                Ok(next) => {
                    let next = File::from(next);
                    let meta = next.metadata()?;
                    if identity(&meta) == self.protected || identity(&meta) == self.private_root {
                        bail!("shell state directory and its contents are protected");
                    }
                    directory = next;
                }
                Err(nix::errno::Errno::ENOTDIR) if components.peek().is_none() => break,
                Err(error) => return Err(error.into()),
            }
        }
        Ok(())
    }

    /// The ordinary path needs one no-follow directory walk. Resolve through
    /// the root capability only when a symbolic link actually occurs.
    #[cfg(unix)]
    fn protect_without_symlinks(&self, root: &Dir, relative: &Path) -> Result<bool> {
        use nix::fcntl::{openat, OFlag};
        use nix::sys::stat::Mode;
        use std::os::fd::AsFd;
        use std::path::Component;
        let mut names = Vec::new();
        for component in relative.components() {
            match component {
                Component::Normal(name) => names.push(name),
                Component::CurDir => (),
                _ => bail!("state protection requires a root-relative normalized path"),
            }
        }
        let mut directory = File::from(root.as_fd().try_clone_to_owned()?);
        // This walk only needs identity and further relative opens. Linux's
        // path-only handles avoid opening every ancestor for directory reads.
        #[cfg(target_os = "linux")]
        let access = OFlag::O_PATH;
        #[cfg(not(target_os = "linux"))]
        let access = OFlag::O_RDONLY;
        if names.is_empty() {
            if self.ancestors.contains(&identity(&directory.metadata()?)) {
                bail!("shell state and its ancestors are protected");
            }
            return Ok(true);
        }
        for (index, name) in names.iter().enumerate() {
            let last = index + 1 == names.len();
            match openat(
                &directory,
                *name,
                access
                    | OFlag::O_DIRECTORY
                    | OFlag::O_NOFOLLOW
                    | OFlag::O_CLOEXEC
                    | OFlag::O_NONBLOCK,
                Mode::empty(),
            ) {
                Ok(fd) => {
                    let next = File::from(fd);
                    let target = identity(&next.metadata()?);
                    if target == self.protected
                        || target == self.private_root
                        || (last && self.ancestors.contains(&target))
                    {
                        bail!("shell state and its ancestors are protected");
                    }
                    directory = next;
                }
                Err(nix::errno::Errno::ENOENT) => return Ok(true),
                Err(nix::errno::Errno::ENOTDIR | nix::errno::Errno::ELOOP) => {
                    return self.not_a_directory(&directory, name, last);
                }
                Err(error) => return Err(error.into()),
            }
        }
        Ok(true)
    }

    /// The verdict of [`Self::protect_without_symlinks`] on an entry of
    /// `directory` that it could not open as a directory. `Ok(false)` is a
    /// symbolic link, for [`Self::protect`] to resolve; `Ok(true)` is an entry
    /// that is not shell state; an error refuses the path.
    #[cfg(unix)]
    fn not_a_directory(
        &self,
        directory: &File,
        name: &std::ffi::OsStr,
        last: bool,
    ) -> Result<bool> {
        use nix::fcntl::{openat, AtFlags, OFlag};
        use nix::sys::stat::{fstatat, Mode, SFlag};
        let stat = fstatat(directory, name, AtFlags::AT_SYMLINK_NOFOLLOW)?;
        let kind = SFlag::from_bits_truncate(stat.st_mode) & SFlag::S_IFMT;
        if kind == SFlag::S_IFLNK {
            return Ok(false);
        }
        if last && kind == SFlag::S_IFREG {
            if stat.st_nlink > 1 {
                let file = File::from(openat(
                    directory,
                    name,
                    OFlag::O_RDONLY | OFlag::O_NOFOLLOW | OFlag::O_CLOEXEC | OFlag::O_NONBLOCK,
                    Mode::empty(),
                )?);
                if self.contains_private_file(identity(&file.metadata()?))? {
                    bail!("a hard-link alias of private shell state is protected");
                }
            }
            return Ok(true);
        }
        // A FIFO, socket or device as the last entry, reached without a link,
        // is not shell state: the state directory and its ancestors are
        // directories, a private file is a regular file, and an inode keeps
        // its type. `fstatat` opened nothing, so nothing waited on a FIFO.
        let special = [
            SFlag::S_IFIFO,
            SFlag::S_IFSOCK,
            SFlag::S_IFCHR,
            SFlag::S_IFBLK,
        ];
        if last && special.contains(&kind) {
            return Ok(true);
        }
        bail!("state protection refuses a non-regular filesystem entry");
    }

    #[cfg(unix)]
    fn contains_private_file(&self, target: Identity) -> Result<bool> {
        use cap_fs_ext::MetadataExt;
        let application = Dir::from_std_file(self._application_handle.try_clone()?);
        let mut pending = vec![PathBuf::from(".")];
        while let Some(path) = pending.pop() {
            let directory = application.open_dir(&path)?;
            for entry in directory.entries()? {
                let entry = entry?;
                let kind = entry.file_type()?;
                if kind.is_symlink() {
                    continue;
                }
                let meta = entry.metadata()?;
                if (Identity {
                    device: meta.dev(),
                    inode: meta.ino(),
                }) == target
                {
                    return Ok(true);
                }
                if kind.is_dir() {
                    pending.push(path.join(entry.file_name()));
                }
            }
        }
        Ok(false)
    }

    #[cfg(not(unix))]
    pub fn protect(&self, _root: &Dir, _relative: &Path) -> Result<()> {
        bail!("unsupported state protection")
    }

    /// Detect a moved or replaced state-directory name before persistence.
    #[cfg(unix)]
    pub fn check_location(&self) -> io::Result<()> {
        let named = fs::symlink_metadata(&self.directory)?;
        if !named.is_dir() || identity(&named) != identity(&self.directory_handle.metadata()?) {
            return Err(io::Error::other(
                "private state directory was moved or replaced",
            ));
        }
        Ok(())
    }

    #[cfg(not(unix))]
    pub fn check_location(&self) -> io::Result<()> {
        Err(io::Error::new(
            io::ErrorKind::Unsupported,
            "Unix state protection is required",
        ))
    }
}

#[cfg(unix)]
fn vet_file(file: &File) -> Result<()> {
    let meta = file.metadata()?;
    if !meta.is_file()
        || meta.uid() != nix::unistd::geteuid().as_raw()
        || meta.nlink() != 1
        || meta.mode() & 0o077 != 0
    {
        bail!("state file must be a private regular file owned by this user");
    }
    Ok(())
}

#[cfg(unix)]
#[allow(
    clippy::disallowed_methods,
    reason = "create the private state namespace before opening command state"
)]
fn private_directory(path: &Path) -> Result<File> {
    let file = OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_DIRECTORY | libc::O_NOFOLLOW | libc::O_CLOEXEC)
        .open(path)?;
    let meta = file.metadata()?;
    if meta.uid() != nix::unistd::geteuid().as_raw() {
        bail!(
            "state directory must be owned by this user: {}",
            path.display()
        );
    }
    if meta.mode() & 0o077 != 0 {
        use std::os::unix::fs::PermissionsExt;
        file.set_permissions(fs::Permissions::from_mode(0o700))?;
        file.sync_all()?;
    }
    Ok(file)
}

/// Sync existing ancestors as well as newly created ones. A retry following a
/// failed parent sync must not mistake an existing directory for a durable one.
#[cfg(unix)]
#[allow(
    clippy::disallowed_methods,
    reason = "private state directories and their durable ancestor entries"
)]
fn create_durably(path: &Path) -> Result<()> {
    create_durably_with(path, |ancestor| File::open(ancestor)?.sync_all())
}

#[cfg(unix)]
#[allow(
    clippy::disallowed_methods,
    reason = "private directory bootstrap with an injectable durability boundary"
)]
fn create_durably_with(path: &Path, mut sync: impl FnMut(&Path) -> io::Result<()>) -> Result<()> {
    let mut builder = fs::DirBuilder::new();
    builder.recursive(true).mode(0o700).create(path)?;
    for ancestor in path.ancestors() {
        sync(ancestor)?;
    }
    Ok(())
}

#[cfg(all(test, unix))]
mod durability_tests {
    use super::*;

    #[test]
    fn retry_syncs_existing_directories_after_the_first_attempt_failed() -> Result<()> {
        let parent = tempfile::tempdir()?;
        let directory = parent.path().join("application/root");
        let first = create_durably_with(&directory, |path| {
            if path == parent.path() {
                return Err(io::Error::other("injected parent sync failure"));
            }
            File::open(path)?.sync_all()
        });
        assert!(first.is_err());
        assert!(directory.is_dir());
        let mut synced = Vec::new();
        create_durably_with(&directory, |path| {
            File::open(path)?.sync_all()?;
            synced.push(path.to_path_buf());
            Ok(())
        })?;
        assert!(synced.contains(&directory));
        assert!(synced.contains(&parent.path().to_path_buf()));
        Ok(())
    }
}
