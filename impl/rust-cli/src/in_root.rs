// SPDX-License-Identifier: MPL-2.0
//! Changes beneath the session root that the handle on the root
//! ([`cap_std::fs::Dir`]) does not make in the form the shell needs: the
//! mode and the owner of a file, and a copy whose source is read wherever
//! it is.
//!
//! Every function takes the handle and a path relative to it, as
//! [`crate::state::ShellState::contained`] gives one. A symbolic link inside
//! the root is followed. A link that leads out of the root, or that holds an
//! absolute path, is refused, as the handle refuses it everywhere else.
//!
//! The handle's own `set_permissions` opens the file before it changes the
//! mode, which a file with mode 000 does not allow except to root on
//! macOS. Here the mode and the owner are changed on the directory that
//! holds the file, by name, without following the name: if a link has
//! taken the name since the path was resolved, the change fails or reaches
//! the link itself, never what the link names.

use anyhow::{Context, Result};
use cap_std::fs::{Dir, Metadata};
use std::path::{Path, PathBuf};

/// The file that a change of mode or owner through a path changes: the
/// path with its links followed, inside the root.
///
/// The mode and the owner are read from this file and set on it, so a mode
/// computed from the one it has is set on the same file. (Read from the
/// path without following its last link, they were the link's own, and
/// `chmod u+x link` made the file it names world-writable.)
pub struct Resolved {
    /// The directory that holds the file, opened beneath the root.
    holder: Dir,
    /// The file's name in `holder`; `.` for the root itself.
    name: PathBuf,
    /// The file's metadata, read by name in `holder`.
    meta: Metadata,
}

impl Resolved {
    /// The file that `path` (relative to `root`) names.
    ///
    /// # Errors
    ///
    /// Fails if `path` does not name a file, if its links lead out of the
    /// root, or if the file is not a directory and has another name (a hard
    /// link), which can lie outside the root.
    pub fn open(root: &Dir, path: &Path) -> Result<Self> {
        let resolved = root
            .canonicalize(path)
            .with_context(|| format!("cannot access '{}'", path.display()))?;
        let (holder, name) = match (resolved.parent(), resolved.file_name()) {
            (Some(parent), Some(name)) if !parent.as_os_str().is_empty() => {
                (root.open_dir(parent)?, PathBuf::from(name))
            }
            (_, Some(name)) => (root.try_clone()?, PathBuf::from(name)),
            // `.`, the root itself.
            _ => (root.try_clone()?, PathBuf::from(".")),
        };
        let meta = holder
            .symlink_metadata(&name)
            .with_context(|| format!("cannot access '{}'", path.display()))?;
        refuse_other_names(&meta, path)?;
        Ok(Self { holder, name, meta })
    }

    /// The file's `st_mode`: its type and its permission bits.
    #[cfg(unix)]
    pub fn mode(&self) -> u32 {
        cap_std::fs::MetadataExt::mode(&self.meta)
    }

    /// The file's owner and group.
    #[cfg(unix)]
    pub fn owner(&self) -> (u32, u32) {
        use cap_std::fs::MetadataExt;
        (self.meta.uid(), self.meta.gid())
    }

    /// Give the file the permission bits of `mode` (its type bits are
    /// ignored).
    #[cfg(unix)]
    #[allow(
        clippy::disallowed_methods,
        reason = "relative to a directory opened through the handle on the root, and the name is not followed"
    )]
    pub fn set_mode(&self, mode: u32) -> Result<()> {
        use nix::sys::stat::{fchmodat, FchmodatFlags, Mode};
        let bits = Mode::from_bits_truncate((mode & 0o7777) as libc::mode_t);
        fchmodat(
            &self.holder,
            &self.name,
            bits,
            FchmodatFlags::NoFollowSymlink,
        )?;
        Ok(())
    }

    /// Give the file the owner `uid` and the group `gid`.
    #[cfg(unix)]
    #[allow(
        clippy::disallowed_methods,
        reason = "relative to a directory opened through the handle on the root, and the name is not followed"
    )]
    pub fn set_owner(&self, uid: u32, gid: u32) -> Result<()> {
        use nix::fcntl::AtFlags;
        use nix::unistd::{fchownat, Gid, Uid};
        fchownat(
            &self.holder,
            &self.name,
            Some(Uid::from_raw(uid)),
            Some(Gid::from_raw(gid)),
            AtFlags::AT_SYMLINK_NOFOLLOW,
        )?;
        Ok(())
    }
}

/// Refuse a file that has another name. Its mode and owner belong to the
/// file under every name, and another name can lie outside the session
/// root, where no check on the path sees it. Writing to such a file is
/// refused for the same reason (see `redirection::check_writable_target`).
/// A directory cannot have another name, and its link count says nothing
/// about one.
fn refuse_other_names(meta: &Metadata, shown: &Path) -> Result<()> {
    let links = cap_fs_ext::MetadataExt::nlink(meta);
    if !meta.is_dir() && links > 1 {
        anyhow::bail!(
            "{} has {} hard links, and changing it would change the file under its \
             other names too",
            shown.display(),
            links
        );
    }
    Ok(())
}

/// Copy the regular file at `source` to a new file at `dest` beneath the
/// root, and return the number of bytes copied.
///
/// `source` is read wherever it is: reading changes nothing, and the user
/// can read the file with any program anyway. `dest` is created beneath the
/// root, and only if nothing has the name, a link included. Until its
/// content is in place it is readable by its owner only; then it gets the
/// source's permission bits, as `std::fs::copy` gives them. If the copy
/// fails part way, the new file is removed.
pub fn copy_into(source: &Path, root: &Dir, dest: &Path) -> Result<u64> {
    let mut from = std::fs::File::open(source)
        .with_context(|| format!("cannot open '{}'", source.display()))?;
    let source_meta = from.metadata()?;
    if !source_meta.is_file() {
        anyhow::bail!("'{}' is not a regular file", source.display());
    }
    let mut options = cap_std::fs::OpenOptions::new();
    options.write(true).create_new(true);
    #[cfg(unix)]
    {
        use cap_std::fs::OpenOptionsExt;
        options.mode(0o600);
    }
    let mut to = root.open_with(dest, &options)?.into_std();
    let copied = std::io::copy(&mut from, &mut to).and_then(|copied| {
        to.set_permissions(source_meta.permissions())
            .map(|()| copied)
    });
    match copied {
        Ok(copied) => Ok(copied),
        Err(e) => {
            // Ours: it was created above, and nothing had the name before.
            let _ = root.remove_file(dest);
            Err(e.into())
        }
    }
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;
    use std::os::unix::fs::{symlink, MetadataExt, PermissionsExt};

    fn setup() -> (tempfile::TempDir, PathBuf, Dir) {
        let temp = tempfile::TempDir::new().unwrap();
        let root = temp.path().join("root");
        std::fs::create_dir(&root).unwrap();
        std::fs::create_dir(temp.path().join("outside")).unwrap();
        let dir = Dir::open_ambient_dir(&root, cap_std::ambient_authority()).unwrap();
        (temp, root, dir)
    }

    fn mode_of(path: &Path) -> u32 {
        std::fs::metadata(path).unwrap().mode() & 0o7777
    }

    #[test]
    fn a_link_inside_the_root_is_followed_to_its_file() {
        let (_temp, root, dir) = setup();
        std::fs::write(root.join("f"), "F").unwrap();
        std::fs::set_permissions(root.join("f"), std::fs::Permissions::from_mode(0o644)).unwrap();
        symlink("f", root.join("l")).unwrap();
        let file = Resolved::open(&dir, Path::new("l")).unwrap();
        assert_eq!(
            file.mode() & 0o7777,
            0o644,
            "the file's mode, not the link's"
        );
        file.set_mode(0o600).unwrap();
        assert_eq!(mode_of(&root.join("f")), 0o600);
    }

    #[test]
    fn a_file_with_mode_000_can_be_given_a_mode() {
        let (_temp, root, dir) = setup();
        std::fs::write(root.join("f"), "F").unwrap();
        std::fs::set_permissions(root.join("f"), std::fs::Permissions::from_mode(0o000)).unwrap();
        Resolved::open(&dir, Path::new("f"))
            .unwrap()
            .set_mode(0o644)
            .unwrap();
        assert_eq!(mode_of(&root.join("f")), 0o644);
    }

    #[test]
    fn the_root_itself_can_be_given_a_mode() {
        let (_temp, root, dir) = setup();
        Resolved::open(&dir, Path::new("."))
            .unwrap()
            .set_mode(0o750)
            .unwrap();
        assert_eq!(mode_of(&root), 0o750);
    }

    #[test]
    fn links_out_of_the_root_are_refused() {
        let (temp, root, dir) = setup();
        let outside = temp.path().join("outside");
        std::fs::write(outside.join("v"), "V").unwrap();
        symlink(outside.join("v"), root.join("absolute")).unwrap();
        symlink("../outside/v", root.join("relative")).unwrap();
        symlink(&outside, root.join("dir")).unwrap();
        for path in ["absolute", "relative", "dir/v"] {
            assert!(
                Resolved::open(&dir, Path::new(path)).is_err(),
                "{path} should be refused"
            );
        }
    }

    #[test]
    fn a_file_with_another_name_is_refused_and_a_directory_is_not() {
        let (_temp, root, dir) = setup();
        std::fs::write(root.join("f"), "F").unwrap();
        std::fs::hard_link(root.join("f"), root.join("g")).unwrap();
        std::fs::create_dir(root.join("d")).unwrap();
        std::fs::create_dir(root.join("d/sub")).unwrap();
        let refused = Resolved::open(&dir, Path::new("f")).err().unwrap();
        assert!(refused.to_string().contains("2 hard links"), "{refused}");
        assert!(Resolved::open(&dir, Path::new("d")).is_ok());
    }

    #[test]
    fn a_copy_is_made_beneath_the_root_with_the_source_mode() {
        let (temp, root, dir) = setup();
        let source = temp.path().join("outside/source");
        std::fs::write(&source, "CONTENT").unwrap();
        std::fs::set_permissions(&source, std::fs::Permissions::from_mode(0o640)).unwrap();
        assert_eq!(copy_into(&source, &dir, Path::new("copy")).unwrap(), 7);
        assert_eq!(std::fs::read(root.join("copy")).unwrap(), b"CONTENT");
        assert_eq!(mode_of(&root.join("copy")), 0o640);
    }

    #[test]
    fn a_copy_does_not_replace_or_go_through_a_name() {
        let (temp, root, dir) = setup();
        let source = temp.path().join("outside/source");
        std::fs::write(&source, "NEW").unwrap();
        std::fs::write(root.join("taken"), "OLD").unwrap();
        symlink(temp.path().join("outside/made"), root.join("dangling")).unwrap();
        symlink(temp.path().join("outside"), root.join("lp")).unwrap();
        for dest in ["taken", "dangling", "lp/made"] {
            assert!(
                copy_into(&source, &dir, Path::new(dest)).is_err(),
                "{dest} should be refused"
            );
        }
        assert_eq!(std::fs::read(root.join("taken")).unwrap(), b"OLD");
        assert!(!temp.path().join("outside/made").exists());
    }
}
