// SPDX-License-Identifier: MPL-2.0
// Copyright (c) Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
//! Command Implementations
//!
//! Each command performs the operation, records it in history,
//! and shows proof references if verbose mode is enabled.

use anyhow::{Context, Result};
use colored::Colorize;
use std::fs;
use std::io::Write;
use thiserror::Error;

use crate::proof_refs;
use crate::state::{Operation, OperationType, RedoData, ShellState};
use crate::verification;

/// Like [`Context::context`], but the message keeps its cause. The shell
/// prints only the outermost message of an error, and a change refused
/// beneath the session root has to say why ("a path led outside of the
/// filesystem").
trait ContextWithCause<T> {
    fn context_with_cause(self, context: &str) -> Result<T>;
}

impl<T, E: Into<anyhow::Error>> ContextWithCause<T> for std::result::Result<T, E> {
    fn context_with_cause(self, context: &str) -> Result<T> {
        self.map_err(|e| anyhow::anyhow!("{context}: {:#}", e.into()))
    }
}

/// The target of a symbolic link as the bytes an operation record stores.
///
/// On Unix a link target is a string of bytes and need not be text, so the
/// bytes are kept as they are. Turning them into text first replaced what
/// was not text, and undo then made a link to a different path.
#[cfg(unix)]
fn link_target_bytes(target: &std::path::Path) -> Vec<u8> {
    use std::os::unix::ffi::OsStrExt;
    target.as_os_str().as_bytes().to_vec()
}

#[cfg(not(unix))]
fn link_target_bytes(target: &std::path::Path) -> Vec<u8> {
    target.to_string_lossy().into_owned().into_bytes()
}

/// The link target an operation record stores, as a path.
#[cfg(unix)]
fn link_target_from_bytes(bytes: &[u8]) -> std::path::PathBuf {
    use std::os::unix::ffi::OsStrExt;
    std::path::PathBuf::from(std::ffi::OsStr::from_bytes(bytes))
}

#[cfg(not(unix))]
fn link_target_from_bytes(bytes: &[u8]) -> std::path::PathBuf {
    std::path::PathBuf::from(String::from_utf8_lossy(bytes).into_owned())
}

// Secure deletion (RMO - Remove-Match-Obliterate)
pub mod secure_deletion;

/// Typed errors raised by the command layer.
///
/// Previously several branches in the inverse/undo dispatch aborted the
/// process after upstream filters were supposed to exclude them.
/// Those panics have been replaced with typed `CommandError::Internal*`
/// variants so that any future regression in the filtering logic surfaces
/// as a *recoverable* error rather than aborting the shell.
#[derive(Debug, Error)]
#[non_exhaustive]
pub enum CommandError {
    /// An `OperationType` whose inverse is dispatched by an earlier match arm
    /// (e.g. `FileTruncated` → `WriteFile`, `CopyFile` → `DeleteFile`) reached
    /// a branch that should have been pre-handled.
    ///
    /// Encountering this in the wild indicates a bug in
    /// [`OperationType::inverse`](crate::state::OperationType::inverse)
    /// or in the surrounding match dispatch.
    #[error("internal invariant violated: inverse-type arm reached for {op_type:?} which should have been handled by an earlier branch (expected WriteFile / DeleteFile)")]
    InternalUnreachableInverseArm { op_type: OperationType },

    /// An irreversible operation (`Obliterate`, `HardwareErase`) reached the
    /// inverse dispatch despite `inverse()` returning `None` for these types.
    /// The filter at the top of `undo`/`rollback` is supposed to skip them.
    #[error("internal invariant violated: irreversible operation {op_type:?} reached inverse dispatch — `OperationType::inverse` should have returned None and the caller should have filtered")]
    InternalUnreachableIrreversible { op_type: OperationType },

    /// `explain_command` extracted the path-bearing arm of a pattern that
    /// only contains `Chmod` or `Chown`, but the inner re-match observed a
    /// different variant.
    #[error("internal invariant violated: explain_command path-extraction reached a non-{{Chmod,Chown}} arm")]
    InternalUnreachableExplainPathArm,
}

/// Create a directory at the specified path.
///
/// This operation is reversible via [`undo`] and corresponds to the Lean 4 theorem
/// `mkdir_rmdir_reversible` in FilesystemModel.lean.
///
/// # Arguments
/// * `state` - Mutable shell state for recording the operation
/// * `path` - Path relative to shell root or absolute path
/// * `verbose` - Whether to show proof references
///
/// # Errors
/// Returns error if:
/// - Path already exists (EEXIST)
/// - Parent directory doesn't exist (ENOENT)
/// - Insufficient permissions
///
/// # Examples
/// ```no_run
/// use vsh::commands;
/// use vsh::state::ShellState;
///
/// let mut state = ShellState::new("/tmp/test")?;
/// commands::mkdir(&mut state, "project", false)?;
/// # Ok::<(), anyhow::Error>(())
/// ```
pub fn mkdir(state: &mut ShellState, path: &str, verbose: bool) -> Result<()> {
    let op = apply_mkdir(state, path)?;
    let op_id = op.id;
    state.record_operation(op)?;

    // Output
    println!(
        "{} {} {}",
        format!("[op:{}]", &op_id.to_string()[..8]).bright_black(),
        "mkdir".bright_green(),
        path
    );

    if verbose {
        let proof = OperationType::Mkdir.proof_reference();
        println!("    {} {}", "Proof:".bright_black(), proof.format_short());
        println!("    {} rmdir {}", "Undo:".bright_black(), path);
    }

    Ok(())
}

/// Check, execute and describe a `mkdir`, without recording it.
///
/// The `apply_*` functions are the single place each operation checks its
/// preconditions, captures its undo data and touches the filesystem. The
/// command and [`redo`] both go through them, so a redone operation is checked
/// and recorded exactly like the original.
fn apply_mkdir(state: &ShellState, path: &str) -> Result<Operation> {
    let full_path = state.resolve_path(path);

    // Runtime check of the Lean 4 precondition (see verification.rs)
    verification::verify_mkdir(state.root(), &state.rooted(path))?;

    // Check preconditions (matching Coq)
    if full_path.exists() {
        anyhow::bail!("Path already exists (EEXIST)");
    }

    let parent = full_path.parent().context("Invalid path")?;
    if !parent.exists() {
        anyhow::bail!("Parent directory does not exist (ENOENT)");
    }

    // Execute operation, beneath the session root.
    let contained = state.contained(path)?;
    state
        .root_dir()
        .create_dir(&contained)
        .context("mkdir failed")?;

    Ok(Operation::new(OperationType::Mkdir, path.to_string(), None))
}

/// Remove an empty directory at the specified path.
///
/// This operation is reversible via [`undo`] and corresponds to the Lean 4 theorem
/// `rmdir_mkdir_reversible` in FilesystemModel.lean.
///
/// # Arguments
/// * `state` - Mutable shell state for recording the operation
/// * `path` - Path relative to shell root or absolute path
/// * `verbose` - Whether to show proof references
///
/// # Errors
/// Returns error if:
/// - Path does not exist (ENOENT)
/// - Path is not a directory (ENOTDIR)
/// - Directory is not empty (ENOTEMPTY)
/// - Insufficient permissions
///
/// # Examples
/// ```no_run
/// # use vsh::commands;
/// # use vsh::state::ShellState;
/// let mut state = ShellState::new("/tmp/test")?;
/// commands::mkdir(&mut state, "old_dir", false)?;
/// commands::rmdir(&mut state, "old_dir", false)?;
/// # Ok::<(), anyhow::Error>(())
/// ```
pub fn rmdir(state: &mut ShellState, path: &str, verbose: bool) -> Result<()> {
    let op = apply_rmdir(state, path)?;
    let op_id = op.id;
    state.record_operation(op)?;

    println!(
        "{} {} {}",
        format!("[op:{}]", &op_id.to_string()[..8]).bright_black(),
        "rmdir".bright_yellow(),
        path
    );

    if verbose {
        let proof = OperationType::Rmdir.proof_reference();
        println!("    {} {}", "Proof:".bright_black(), proof.format_short());
    }

    Ok(())
}

/// Check, execute and describe an `rmdir`, without recording it.
fn apply_rmdir(state: &ShellState, path: &str) -> Result<Operation> {
    // Runtime check of the Lean 4 precondition (see verification.rs)
    verification::verify_rmdir(state.root(), &state.rooted(path))?;

    // Check preconditions, and remove, beneath the session root. The
    // directory itself is not followed if it is a link: `rmdir` of a link
    // removes nothing, as rmdir(2) does.
    let contained = state.contained(path)?;
    let root = state.root_dir();
    let named = match root.symlink_metadata(&contained) {
        Ok(named) => named,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            anyhow::bail!("Path does not exist (ENOENT)")
        }
        Err(e) => return Err(e).context_with_cause("rmdir failed"),
    };
    if !named.is_dir() {
        anyhow::bail!("Path is not a directory (ENOTDIR)");
    }
    if root
        .read_dir(&contained)
        .context_with_cause("rmdir failed")?
        .next()
        .is_some()
    {
        anyhow::bail!("Directory is not empty (ENOTEMPTY)");
    }

    // Execute
    root.remove_dir(&contained)
        .context_with_cause("rmdir failed")?;

    Ok(Operation::new(OperationType::Rmdir, path.to_string(), None))
}

/// Create an empty file at the specified path.
///
/// This operation is reversible via [`undo`] and corresponds to the Lean 4 theorem
/// `createFile_deleteFile_reversible` in FileOperations.lean.
///
/// # Arguments
/// * `state` - Mutable shell state for recording the operation
/// * `path` - Path relative to shell root or absolute path
/// * `verbose` - Whether to show proof references
///
/// # Errors
/// Returns error if:
/// - Path already exists (EEXIST)
/// - Parent directory doesn't exist (ENOENT)
/// - Insufficient permissions
///
/// # Examples
/// ```no_run
/// # use vsh::commands;
/// # use vsh::state::ShellState;
/// let mut state = ShellState::new("/tmp/test")?;
/// commands::touch(&mut state, "README.md", false)?;
/// # Ok::<(), anyhow::Error>(())
/// ```
pub fn touch(state: &mut ShellState, path: &str, verbose: bool) -> Result<()> {
    let op = apply_create_file(state, path, &[], None)?;
    let op_id = op.id;
    state.record_operation(op)?;

    println!(
        "{} {} {}",
        format!("[op:{}]", &op_id.to_string()[..8]).bright_black(),
        "touch".bright_green(),
        path
    );

    if verbose {
        let proof = OperationType::CreateFile.proof_reference();
        println!("    {} {}", "Proof:".bright_black(), proof.format_short());
        println!("    {} rm {}", "Undo:".bright_black(), path);
    }

    Ok(())
}

/// Check, execute and describe the creation of a new file holding `content`,
/// without recording it. `touch` creates it empty; redo of a file that a `>`
/// redirection created puts back the bytes undo removed.
fn apply_create_file(
    state: &ShellState,
    path: &str,
    content: &[u8],
    mode: Option<u32>,
) -> Result<Operation> {
    let full_path = state.resolve_path(path);

    // Runtime check of the Lean 4 precondition (see verification.rs)
    verification::verify_create_file(state.root(), &state.rooted(path))?;

    if full_path.exists() {
        anyhow::bail!("Path already exists (EEXIST)");
    }

    let parent = full_path.parent().context("Invalid path")?;
    if !parent.exists() {
        anyhow::bail!("Parent directory does not exist (ENOENT)");
    }

    // Create beneath the session root. `create_new` so a file that appeared
    // since the check is never truncated.
    let contained = state.contained(path)?;
    let mut options = cap_std::fs::OpenOptions::new();
    options.write(true).create_new(true);
    // A mode to restore is also the creation mode, so the file is never
    // wider than it, even before the exact mode is set below.
    #[cfg(unix)]
    if let Some(mode) = mode {
        use cap_std::fs::OpenOptionsExt;
        options.mode(mode & 0o777);
    }
    let mut file = state
        .root_dir()
        .open_with(&contained, &options)
        .context("touch failed")?
        .into_std();
    let written = file.write_all(content).and_then(|()| {
        // After the write: the creation mode is cut down by the umask, and
        // writing can clear the set-user-ID and set-group-ID bits.
        #[cfg(unix)]
        if let Some(mode) = mode {
            use std::os::unix::fs::PermissionsExt;
            file.set_permissions(fs::Permissions::from_mode(mode & 0o7777))?;
        }
        Ok(())
    });
    if let Err(e) = written {
        // A partial file must not outlive the failure: it was not there
        // before, and it would block a retry.
        drop(file);
        let error = anyhow::Error::new(e).context("touch failed");
        return Err(match state.root_dir().remove_file(&contained) {
            Ok(()) => error,
            Err(cleanup_error) => error.context(format!(
                "the partial file {} could not be removed: {}",
                path, cleanup_error
            )),
        });
    }

    Ok(Operation::new(
        OperationType::CreateFile,
        path.to_string(),
        None,
    ))
}

/// The permissions, owner and modification time in `meta`.
#[cfg(unix)]
fn file_meta(meta: &cap_std::fs::Metadata) -> Option<crate::state::FileMeta> {
    use cap_std::fs::MetadataExt;
    Some(crate::state::FileMeta {
        mode: meta.mode() & 0o7777,
        uid: meta.uid(),
        gid: meta.gid(),
        mtime: meta.mtime(),
        mtime_nsec: meta.mtime_nsec(),
    })
}

#[cfg(not(unix))]
fn file_meta(_meta: &cap_std::fs::Metadata) -> Option<crate::state::FileMeta> {
    None
}

/// Put back a file that was removed: its content, and what it was if
/// `meta` is known.
///
/// `recorded` is a path from the history, relative to the session root. The
/// file is created beneath the session root, and only if nothing has the
/// name. Whatever has taken the name since the removal is left as it is:
/// writing over it replaced a file that another program had made. The file
/// is created readable by its owner only, and gets its recorded
/// permissions once the content is in place, so its content is never
/// exposed under looser permissions than it had.
fn restore_removed_file(
    state: &ShellState,
    recorded: &str,
    content: &[u8],
    meta: Option<&crate::state::FileMeta>,
) -> Result<()> {
    use std::io::Write;

    let contained = state.contained_abs(&state.resolve_op_path(recorded))?;
    let mut options = cap_std::fs::OpenOptions::new();
    options.write(true).create_new(true);
    #[cfg(unix)]
    {
        use cap_std::fs::OpenOptionsExt;
        options.mode(0o600);
    }
    let mut file = match state.root_dir().open_with(&contained, &options) {
        Ok(file) => file.into_std(),
        Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => anyhow::bail!(
            "something else has the name {recorded} now, and it was left as it is; \
             move it away to restore the removed file"
        ),
        Err(e) => return Err(e.into()),
    };
    file.write_all(content)?;

    #[cfg(unix)]
    if let Some(meta) = meta {
        use std::os::unix::fs::PermissionsExt;
        // The owner first: changing it clears set-ID bits. It needs
        // privilege when the owner differs, so a failure is not an error.
        let _ = std::os::unix::fs::fchown(&file, Some(meta.uid), Some(meta.gid));
        file.set_permissions(fs::Permissions::from_mode(meta.mode & 0o7777))?;
        if let Some(modified) = modification_time(meta) {
            file.set_modified(modified)?;
        }
    }
    #[cfg(not(unix))]
    let _ = meta;

    Ok(())
}

/// Put back the content of a file that a redirection emptied.
///
/// `recorded` is a path from the history, relative to the session root. The
/// file must still be there. It is opened beneath the session root without
/// truncating it and checked while open, as a redirection's target is: a
/// regular file with no other name. Only then is it emptied and written.
/// Opening it with truncation emptied whatever had the name by then, a
/// hard link to a file outside the session root included.
fn restore_content(state: &ShellState, recorded: &str, content: &[u8]) -> Result<()> {
    use std::io::Write;

    let path = state.resolve_op_path(recorded);
    let contained = state.contained_abs(&path)?;
    let mut file =
        crate::redirection::open_checked_target(state.root_dir(), &contained, &path)?.into_std();
    file.set_len(0)?;
    file.write_all(content)?;
    Ok(())
}

/// The recorded modification time as a `SystemTime`, if it is representable.
#[cfg(unix)]
fn modification_time(meta: &crate::state::FileMeta) -> Option<std::time::SystemTime> {
    let nanos = u32::try_from(meta.mtime_nsec).ok()?;
    if meta.mtime >= 0 {
        std::time::UNIX_EPOCH.checked_add(std::time::Duration::new(meta.mtime as u64, nanos))
    } else {
        std::time::UNIX_EPOCH
            .checked_sub(std::time::Duration::from_secs(meta.mtime.unsigned_abs()))?
            .checked_add(std::time::Duration::from_nanos(u64::from(nanos)))
    }
}

/// Remove the regular file at `contained` (beneath the session root), which
/// `named` describes, and return what undo needs to put it back: its content
/// and what the file was. `command` names the caller in the error.
///
/// A file that cannot be read cannot be restored, so it is not removed:
/// saving it as empty would lose it on undo.
fn remove_keeping(
    state: &ShellState,
    contained: &std::path::Path,
    named: &cap_std::fs::Metadata,
    command: &str,
) -> Result<(Vec<u8>, Option<crate::state::FileMeta>)> {
    // Only a regular file is read. Opening a FIFO would wait for a writer,
    // and a device can be read without end.
    if !named.is_file() {
        anyhow::bail!("{command} refused: not a regular file");
    }
    let content = state.root_dir().read(contained).with_context(|| {
        format!(
            "{command} refused: the file cannot be read, so undo could not restore it; \
             it was not deleted"
        )
    })?;
    let meta = file_meta(named);
    state
        .root_dir()
        .remove_file(contained)
        .with_context(|| format!("{command} failed"))?;
    Ok((content, meta))
}

/// Remove a file at the specified path.
///
/// The file's content is preserved for undo. This operation is reversible via [`undo`]
/// and corresponds to the Lean 4 theorem `deleteFile_createFile_reversible`.
///
/// # Arguments
/// * `state` - Mutable shell state for recording the operation
/// * `path` - Path relative to shell root or absolute path
/// * `verbose` - Whether to show proof references
///
/// # Errors
/// Returns error if:
/// - Path does not exist (ENOENT)
/// - Path is a directory (EISDIR) - use [`rmdir`] instead
/// - Insufficient permissions
///
/// # Examples
/// ```no_run
/// # use vsh::commands;
/// # use vsh::state::ShellState;
/// let mut state = ShellState::new("/tmp/test")?;
/// commands::touch(&mut state, "temp.txt", false)?;
/// commands::rm(&mut state, "temp.txt", false)?;
/// commands::undo(&mut state, 1, false)?;  // File restored
/// # Ok::<(), anyhow::Error>(())
/// ```
pub fn rm(state: &mut ShellState, path: &str, verbose: bool) -> Result<()> {
    let op = apply_rm(state, path, Removes::FileOrLink)?;
    let op_id = op.id;
    state.record_operation(op)?;

    println!(
        "{} {} {}",
        format!("[op:{}]", &op_id.to_string()[..8]).bright_black(),
        "rm".bright_red(),
        path
    );

    if verbose {
        let proof = OperationType::DeleteFile.proof_reference();
        println!("    {} {}", "Proof:".bright_black(), proof.format_short());
    }

    Ok(())
}

/// What [`apply_rm`] may remove.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Removes {
    /// A regular file, or a link (the link itself): the `rm` command.
    FileOrLink,
    /// A regular file only: redo of a removal. The entry removed a regular
    /// file, so a directory, a link or anything else that has taken its
    /// place since is not that file, and it is left as it is.
    RegularFile,
}

/// Check, execute and describe an `rm`, without recording it. The returned
/// operation carries the deleted file's content as its undo data.
fn apply_rm(state: &ShellState, path: &str, removes: Removes) -> Result<Operation> {
    let command = match removes {
        Removes::FileOrLink => "rm",
        Removes::RegularFile => "Redo rm",
    };

    // A redo removes only what was removed before: a regular file. Anything
    // else in its place is refused for that reason, before the precondition
    // check below can give another (for a directory, advice to use `rmdir`).
    // This look only words the refusal; the one below decides what is done.
    if removes == Removes::RegularFile {
        let contained = state.contained(path)?;
        if let Ok(meta) = state.root_dir().symlink_metadata(&contained) {
            if !meta.is_file() {
                anyhow::bail!("{command} refused: not a regular file");
            }
        }
    }

    // Runtime check of the Lean 4 precondition (see verification.rs)
    verification::verify_delete_file(state.root(), &state.rooted(path))?;

    // Look at the name itself, beneath the session root. What it names is
    // decided once, here: the removal below acts on what this saw.
    let contained = state.contained(path)?;
    let named = match state.root_dir().symlink_metadata(&contained) {
        Ok(meta) => meta,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            anyhow::bail!("Path does not exist (ENOENT)")
        }
        Err(e) => return Err(e).with_context(|| format!("{command} failed")),
    };
    if removes == Removes::FileOrLink && named.is_dir() {
        anyhow::bail!("Path is a directory - use rmdir (EISDIR)");
    }

    if removes == Removes::FileOrLink && named.is_symlink() {
        // Removing a link removes the link, not what it points to. Undo
        // puts the link back.
        let target = state
            .root_dir()
            .read_link_contents(&contained)
            .context("rm failed: cannot read the link")?;
        state
            .root_dir()
            .remove_file(&contained)
            .context("rm failed")?;
        Ok(
            Operation::new(OperationType::Unlink, path.to_string(), None)
                .with_undo_data(link_target_bytes(&target)),
        )
    } else {
        // The content is kept for undo, with what the file was. A file that
        // cannot be read cannot be restored, so it is not removed; nor is
        // anything that is not a regular file.
        let (content, meta) = remove_keeping(state, &contained, &named, command)?;
        let op = Operation::new(OperationType::DeleteFile, path.to_string(), None)
            .with_undo_data(content);
        Ok(match meta {
            Some(meta) => op.with_undo_meta(meta),
            None => op,
        })
    }
}

/// Copy a file from source to destination.
///
/// This operation is reversible via [`undo`] (deletes the copy) and corresponds
/// to the Lean 4 theorem `copyFile_reversible` in CopyMoveOperations.lean.
///
/// # Arguments
/// * `state` - Mutable shell state for recording the operation
/// * `src` - Source path relative to shell root or absolute path
/// * `dst` - Destination path relative to shell root or absolute path
/// * `verbose` - Whether to show proof references
///
/// # Errors
/// Returns error if:
/// - Source does not exist (ENOENT)
/// - Source is a directory (EISDIR) - directory copy not yet supported
/// - Destination already exists (EEXIST)
/// - Parent of destination doesn't exist (ENOENT)
///
/// # Examples
/// ```no_run
/// # use vsh::commands;
/// # use vsh::state::ShellState;
/// let mut state = ShellState::new("/tmp/test")?;
/// commands::touch(&mut state, "original.txt", false)?;
/// commands::cp(&mut state, "original.txt", "copy.txt", false)?;
/// commands::undo(&mut state, 1, false)?;  // Deletes copy.txt
/// # Ok::<(), anyhow::Error>(())
/// ```
pub fn cp(state: &mut ShellState, src: &str, dst: &str, verbose: bool) -> Result<()> {
    let op = apply_cp(state, src, dst)?;
    let op_id = op.id;
    state.record_operation(op)?;

    println!(
        "{} {} {} → {}",
        format!("[op:{}]", &op_id.to_string()[..8]).bright_black(),
        "cp".bright_green(),
        src,
        dst
    );

    if verbose {
        let proof = OperationType::CopyFile.proof_reference();
        println!("    {} {}", "Proof:".bright_black(), proof.format_short());
        println!("    {} rm {}", "Undo:".bright_black(), dst);
    }

    Ok(())
}

/// Check, execute and describe a `cp`, without recording it. The returned
/// operation carries the source path, which is what a redo copies from.
fn apply_cp(state: &ShellState, src: &str, dst: &str) -> Result<Operation> {
    let src_path = state.resolve_path(src);
    let dst_path = state.resolve_path(dst);

    // Runtime check of the Lean 4 precondition (see verification.rs)
    verification::verify_copy_file(state.root(), &state.rooted(src), &state.rooted(dst))?;

    // Check preconditions (matching Lean 4 copyFilePrecondition)
    if !src_path.exists() {
        anyhow::bail!("Source does not exist (ENOENT): {}", src);
    }
    if src_path.is_dir() {
        anyhow::bail!("Source is a directory - recursive copy not yet supported (EISDIR)");
    }
    if dst_path.exists() {
        anyhow::bail!("Destination already exists (EEXIST): {}", dst);
    }
    let dst_parent = dst_path.parent().context("Invalid destination path")?;
    if !dst_parent.exists() {
        anyhow::bail!("Parent of destination does not exist (ENOENT)");
    }

    // Execute operation. The copy is created beneath the session root, and
    // only if nothing has the name; the source is read where it is. A copy
    // that fails part way is removed by `copy_into`, so nothing partial is
    // left to block a retry, and the destination is never wider than the
    // source while the copy is in progress.
    let contained = state.contained(dst)?;
    crate::in_root::copy_into(&src_path, state.root_dir(), &contained)
        .context_with_cause("cp failed")?;

    // path = dst, undo_data = src path for reference; undo deletes the copy.
    // The source is stored relative to the session root, as the destination
    // is. Stored as typed, a copy made in `sub` was redone from the root
    // with the wrong source: another file of that name, or none.
    Ok(
        Operation::new(OperationType::CopyFile, dst.to_string(), None)
            .with_undo_data(state.rooted(src).into_bytes()),
    )
}

/// Move/rename a file or directory.
///
/// This operation is reversible via [`undo`] (moves it back) and corresponds
/// to the Lean 4 theorem `move_reversible` in CopyMoveOperations.lean.
///
/// # Arguments
/// * `state` - Mutable shell state for recording the operation
/// * `src` - Source path relative to shell root or absolute path
/// * `dst` - Destination path relative to shell root or absolute path
/// * `verbose` - Whether to show proof references
///
/// # Errors
/// Returns error if:
/// - Source does not exist (ENOENT)
/// - Destination already exists (EEXIST)
/// - Source and destination are the same
/// - Moving a directory into itself
///
/// # Examples
/// ```no_run
/// # use vsh::commands;
/// # use vsh::state::ShellState;
/// let mut state = ShellState::new("/tmp/test")?;
/// commands::touch(&mut state, "old.txt", false)?;
/// commands::mv(&mut state, "old.txt", "new.txt", false)?;
/// commands::undo(&mut state, 1, false)?;  // Moves new.txt back to old.txt
/// # Ok::<(), anyhow::Error>(())
/// ```
pub fn mv(state: &mut ShellState, src: &str, dst: &str, verbose: bool) -> Result<()> {
    let op = apply_mv(state, src, dst)?;
    let op_id = op.id;
    state.record_operation(op)?;

    println!(
        "{} {} {} → {}",
        format!("[op:{}]", &op_id.to_string()[..8]).bright_black(),
        "mv".bright_green(),
        src,
        dst
    );

    if verbose {
        let proof = OperationType::Move.proof_reference();
        println!("    {} {}", "Proof:".bright_black(), proof.format_short());
        println!("    {} mv {} {}", "Undo:".bright_black(), dst, src);
    }

    Ok(())
}

/// Check, execute and describe an `mv`, without recording it.
fn apply_mv(state: &ShellState, src: &str, dst: &str) -> Result<Operation> {
    let src_path = state.resolve_path(src);
    let dst_path = state.resolve_path(dst);

    // Runtime check of the Lean 4 precondition (see verification.rs)
    verification::verify_move(state.root(), &state.rooted(src), &state.rooted(dst))?;

    // Check preconditions (matching Lean 4 movePrecondition)
    if !src_path.exists() {
        anyhow::bail!("Source does not exist (ENOENT): {}", src);
    }
    if dst_path.exists() {
        anyhow::bail!("Destination already exists (EEXIST): {}", dst);
    }
    if src_path == dst_path {
        anyhow::bail!("Source and destination are the same");
    }
    // Prevent moving directory into itself
    if src_path.is_dir() && dst_path.starts_with(&src_path) {
        anyhow::bail!("Cannot move directory into itself");
    }
    let dst_parent = dst_path.parent().context("Invalid destination path")?;
    if !dst_parent.exists() {
        anyhow::bail!("Parent of destination does not exist (ENOENT)");
    }

    // Execute operation, beneath the session root.
    let (from, to) = (state.contained(src)?, state.contained(dst)?);
    state
        .root_dir()
        .rename(&from, state.root_dir(), &to)
        .context("mv failed")?;

    // Store both paths null-separated for undo:
    // path = "src\0dst" so undo can move dst back to src
    let combined_path = format!("{}\0{}", src, dst);
    Ok(Operation::new(OperationType::Move, combined_path, None))
}

/// Create a symbolic link.
///
/// This operation is reversible via [`undo`] (removes the symlink) and corresponds
/// to the Lean 4 theorem `symlink_unlink_reversible` in SymlinkOperations.lean.
///
/// # Arguments
/// * `state` - Mutable shell state for recording the operation
/// * `target` - The path the symlink points to
/// * `link` - The path where the symlink is created
/// * `verbose` - Whether to show proof references
///
/// # Errors
/// Returns error if:
/// - Link path already exists (EEXIST)
/// - Parent of link doesn't exist (ENOENT)
///
/// # Examples
/// ```no_run
/// # use vsh::commands;
/// # use vsh::state::ShellState;
/// let mut state = ShellState::new("/tmp/test")?;
/// commands::touch(&mut state, "real.txt", false)?;
/// commands::symlink(&mut state, "real.txt", "link.txt", false)?;
/// commands::undo(&mut state, 1, false)?;  // Removes link.txt
/// # Ok::<(), anyhow::Error>(())
/// ```
pub fn symlink(state: &mut ShellState, target: &str, link: &str, verbose: bool) -> Result<()> {
    let op = apply_symlink(state, std::path::Path::new(target), link)?;
    let op_id = op.id;
    state.record_operation(op)?;

    println!(
        "{} {} {} → {}",
        format!("[op:{}]", &op_id.to_string()[..8]).bright_black(),
        "ln -s".bright_green(),
        target,
        link
    );

    if verbose {
        let proof = OperationType::Symlink.proof_reference();
        println!("    {} {}", "Proof:".bright_black(), proof.format_short());
        println!("    {} unlink {}", "Undo:".bright_black(), link);
    }

    Ok(())
}

/// Check, execute and describe an `ln -s`, without recording it. The returned
/// operation carries the link target, which is what a redo links to.
fn apply_symlink(state: &ShellState, target: &std::path::Path, link: &str) -> Result<Operation> {
    let link_path = state.resolve_path(link);

    // Runtime check of the Lean 4 precondition (see verification.rs)
    verification::verify_symlink(state.root(), &target.to_string_lossy(), &state.rooted(link))?;

    // Check preconditions (matching Lean 4 SymlinkPrecondition)
    if link_path.exists() || link_path.symlink_metadata().is_ok() {
        anyhow::bail!("Link path already exists (EEXIST): {}", link);
    }
    let link_parent = link_path.parent().context("Invalid link path")?;
    if !link_parent.exists() {
        anyhow::bail!("Parent of link does not exist (ENOENT)");
    }

    // Execute operation, beneath the session root. The target is the
    // link's content, kept as given; only where the link is made is
    // checked.
    #[cfg(unix)]
    state
        .root_dir()
        .symlink_contents(target, state.contained(link)?)
        .context_with_cause("ln -s failed")?;

    #[cfg(not(unix))]
    anyhow::bail!("Symbolic links not supported on this platform");

    // path = link path, undo_data = target for re-creation
    Ok(
        Operation::new(OperationType::Symlink, link.to_string(), None)
            .with_undo_data(link_target_bytes(target)),
    )
}

/// Change file permissions (reversible — captures old mode for undo).
///
/// Supports octal modes (755, 0644) and symbolic modes (u+x, go-w, a=r).
/// Records the previous permissions in undo_data for perfect reversal.
///
/// # Proof Reference
/// PermissionOperations.lean: chmod_reversible
pub fn chmod(state: &mut ShellState, mode_str: &str, path: &str, verbose: bool) -> Result<()> {
    let (op, old_mode, new_mode) = apply_chmod(state, path, |old_mode| {
        parse_chmod_mode(mode_str, old_mode)
            .with_context(|| format!("chmod: invalid mode: '{}'", mode_str))
    })?;
    let op_id = op.id;
    state.record_operation(op)?;

    println!(
        "{} {} {:o} {}",
        format!("[op:{}]", &op_id.to_string()[..8]).bright_black(),
        "chmod".bright_green(),
        new_mode & 0o7777,
        path
    );

    if verbose {
        let proof = OperationType::Chmod.proof_reference();
        println!("    {} {}", "Proof:".bright_black(), proof.format_short());
        println!(
            "    {} chmod {:o} {}",
            "Undo:".bright_black(),
            old_mode & 0o7777,
            path
        );
    }

    Ok(())
}

/// Check, execute and describe a `chmod`, without recording it.
///
/// `new_mode` maps the file's current mode to the mode to set: the command
/// parses its mode string against it, redo returns the mode undo replaced.
/// Returns the operation (carrying the old mode as undo data), the old mode
/// and the new mode.
fn apply_chmod(
    state: &ShellState,
    path: &str,
    new_mode: impl FnOnce(u32) -> Result<u32>,
) -> Result<(Operation, u32, u32)> {
    // The file that `path` names, beneath the session root. Its mode is
    // read for undo and changed on that same file: through a link inside
    // the root, the file the link names.
    let file = crate::in_root::Resolved::open(state.root_dir(), &state.contained(path)?)
        .context_with_cause("chmod")?;

    // Capture current permissions for undo
    #[cfg(unix)]
    let old_mode = file.mode();
    #[cfg(not(unix))]
    let old_mode: u32 = 0;
    #[cfg(not(unix))]
    let _ = &file;

    let new_mode = new_mode(old_mode)?;

    // Apply permissions
    #[cfg(unix)]
    file.set_mode(new_mode).context_with_cause("chmod failed")?;
    #[cfg(not(unix))]
    anyhow::bail!("chmod not supported on this platform");

    // Old mode is the undo data
    let op = Operation::new(OperationType::Chmod, path.to_string(), None)
        .with_undo_data(old_mode.to_le_bytes().to_vec());
    Ok((op, old_mode, new_mode))
}

/// Parse chmod mode string — supports octal (755) and symbolic (u+x, go-w, a=rwx).
fn parse_chmod_mode(mode_str: &str, current_mode: u32) -> Result<u32> {
    // Try octal first
    if mode_str.chars().all(|c| c.is_ascii_digit()) {
        let mode = u32::from_str_radix(mode_str, 8).context("Invalid octal mode")?;
        if mode > 0o7777 {
            anyhow::bail!("Mode out of range: {:o}", mode);
        }
        // Preserve file type bits, only change permission bits
        return Ok((current_mode & !0o7777) | mode);
    }

    // Symbolic mode: [ugoa]*[+-=][rwxXst]*
    let mut result = current_mode;

    for part in mode_str.split(',') {
        let part = part.trim();
        if part.is_empty() {
            continue;
        }

        // Parse who: u, g, o, a
        let mut who_mask: u32 = 0;
        let mut chars = part.chars().peekable();

        while let Some(&c) = chars.peek() {
            match c {
                'u' => {
                    who_mask |= 0o700;
                    chars.next();
                }
                'g' => {
                    who_mask |= 0o070;
                    chars.next();
                }
                'o' => {
                    who_mask |= 0o007;
                    chars.next();
                }
                'a' => {
                    who_mask |= 0o777;
                    chars.next();
                }
                '+' | '-' | '=' => break,
                _ => anyhow::bail!("Invalid who character: '{}'", c),
            }
        }
        if who_mask == 0 {
            who_mask = 0o777; // default = all
        }

        // Parse operator
        let op = chars.next().context("Missing operator in chmod mode")?;

        // Parse permissions
        let mut perm_bits: u32 = 0;
        for c in chars {
            match c {
                'r' => perm_bits |= 0o444,
                'w' => perm_bits |= 0o222,
                'x' => perm_bits |= 0o111,
                'X' => {
                    // Execute only if directory or already has execute
                    if current_mode & 0o111 != 0 {
                        perm_bits |= 0o111;
                    }
                }
                's' => perm_bits |= 0o6000, // setuid/setgid
                't' => perm_bits |= 0o1000, // sticky
                _ => anyhow::bail!("Invalid permission character: '{}'", c),
            }
        }

        let masked = perm_bits & who_mask;
        match op {
            '+' => result |= masked,
            '-' => result &= !masked,
            '=' => {
                result &= !who_mask;
                result |= masked;
            }
            _ => anyhow::bail!("Invalid operator: '{}'", op),
        }
    }

    Ok(result)
}

/// Change file ownership (reversible — captures old uid:gid for undo).
///
/// Supports `user`, `user:group`, `:group`, and `user:` formats.
/// Records previous ownership in undo_data for perfect reversal.
///
/// # Proof Reference
/// PermissionOperations.lean: chown_reversible
#[cfg(unix)]
pub fn chown(state: &mut ShellState, owner_str: &str, path: &str, verbose: bool) -> Result<()> {
    let (op, (old_uid, old_gid)) = apply_chown(state, path, |old_uid, old_gid| {
        parse_chown_spec(owner_str, old_uid, old_gid)
    })?;
    let op_id = op.id;
    state.record_operation(op)?;

    println!(
        "{} {} {} {}",
        format!("[op:{}]", &op_id.to_string()[..8]).bright_black(),
        "chown".bright_green(),
        owner_str,
        path
    );

    if verbose {
        let proof = OperationType::Chown.proof_reference();
        println!("    {} {}", "Proof:".bright_black(), proof.format_short());
        println!(
            "    {} chown {}:{} {}",
            "Undo:".bright_black(),
            old_uid,
            old_gid,
            path
        );
    }

    Ok(())
}

/// Check, execute and describe a `chown`, without recording it.
///
/// `new_owner` maps the file's current `(uid, gid)` to the ownership to set:
/// the command parses its owner spec against it, redo returns the ownership
/// undo replaced. Returns the operation (carrying the old `uid:gid` as undo
/// data) and the old `(uid, gid)`.
#[cfg(unix)]
fn apply_chown(
    state: &ShellState,
    path: &str,
    new_owner: impl FnOnce(u32, u32) -> Result<(u32, u32)>,
) -> Result<(Operation, (u32, u32))> {
    // The file that `path` names, beneath the session root. Its owner is
    // read for undo and changed on that same file: through a link inside
    // the root, the file the link names.
    let file = crate::in_root::Resolved::open(state.root_dir(), &state.contained(path)?)
        .context_with_cause("chown")?;

    // Capture current ownership for undo
    let (old_uid, old_gid) = file.owner();

    let (new_uid, new_gid) = new_owner(old_uid, old_gid)?;

    // Apply ownership
    file.set_owner(new_uid, new_gid)
        .context_with_cause("chown failed")?;

    // Old uid:gid is the undo data
    let undo_str = format!("{}:{}", old_uid, old_gid);
    let op = Operation::new(OperationType::Chown, path.to_string(), None)
        .with_undo_data(undo_str.into_bytes());
    Ok((op, (old_uid, old_gid)))
}

/// Parse chown owner spec: `user`, `user:group`, `:group`, `user:`.
/// Returns (uid, gid) where unchanged values keep the original.
///
/// Each part is a numeric id or a name, resolved with `nix`'s
/// `User::from_name` / `Group::from_name` (the reentrant `getpwnam_r` /
/// `getgrnam_r`), so no raw `passwd`/`group` pointer is dereferenced here.
/// `u32::MAX` is rejected because `chown(2)` reads `(uid_t)-1` as "leave
/// unchanged", not as an id.
#[cfg(unix)]
fn parse_chown_spec(spec: &str, current_uid: u32, current_gid: u32) -> Result<(u32, u32)> {
    fn resolve_uid(part: &str) -> Option<u32> {
        part.parse::<u32>().ok().or_else(|| {
            nix::unistd::User::from_name(part)
                .ok()
                .flatten()
                .map(|u| u.uid.as_raw())
        })
    }
    fn resolve_gid(part: &str) -> Option<u32> {
        part.parse::<u32>().ok().or_else(|| {
            nix::unistd::Group::from_name(part)
                .ok()
                .flatten()
                .map(|g| g.gid.as_raw())
        })
    }

    let (user, group) = match spec.split_once(':') {
        Some((user, group)) => (user, Some(group)),
        None => (spec, None),
    };

    let uid = if user.is_empty() {
        current_uid
    } else {
        match resolve_uid(user) {
            Some(uid) if uid != u32::MAX => uid,
            _ => anyhow::bail!("chown: invalid user: '{}'", user),
        }
    };
    let gid = match group {
        None | Some("") => current_gid,
        Some(group) => match resolve_gid(group) {
            Some(gid) if gid != u32::MAX => gid,
            _ => anyhow::bail!("chown: invalid group: '{}'", group),
        },
    };
    Ok((uid, gid))
}

/// Refuse to reverse `ops` if a background job holds one of them.
///
/// A background job writes through the files its redirections opened for
/// as long as it runs. Undoing one of those redirections while it ran put
/// the old content back, and the job then wrote over it: the undo reported
/// success and did not hold. Such a job holds the records until it has
/// ended (see [`crate::job::JobTable::holder_of`]), and nothing is reversed
/// until then.
///
/// `command` names the command for the message; `nothing` says what was
/// not done.
fn refuse_held_operations(
    state: &mut ShellState,
    ops: &[Operation],
    command: &str,
    nothing: &str,
) -> Result<()> {
    // A job whose processes have all ended is collected now, and holds
    // nothing after that.
    state.reap_jobs();
    for op in ops {
        if let Some(job) = state.jobs.holder_of(op.id) {
            anyhow::bail!(
                "{command}: job [{}] is still running and can write to {} again; \
                 {nothing}. Wait for the job to end, then try again",
                job.id,
                op.path
            );
        }
    }
    Ok(())
}

/// Undo the last N operations.
///
/// Reverses operations in reverse order, executing their inverse operations.
/// Each undo is itself a new operation and can be undone with [`redo`].
///
/// # Arguments
/// * `state` - Mutable shell state for accessing history
/// * `count` - Number of operations to undo (default: 1)
/// * `verbose` - Whether to show proof references
///
/// # Errors
/// Returns error if:
/// - No operations to undo
/// - Inverse operation fails (filesystem inconsistency)
/// - Missing undo data for file operations
///
/// # Examples
/// ```no_run
/// # use vsh::commands;
/// # use vsh::state::ShellState;
/// let mut state = ShellState::new("/tmp/test")?;
/// commands::mkdir(&mut state, "test", false)?;
/// commands::undo(&mut state, 1, false)?;  // Removes test/
/// # Ok::<(), anyhow::Error>(())
/// ```
pub fn undo(state: &mut ShellState, count: usize, verbose: bool) -> Result<()> {
    // Clone operations to avoid borrowing state
    let ops_to_undo: Vec<Operation> = state.last_n_undoable(count).into_iter().cloned().collect();

    if ops_to_undo.is_empty() {
        println!("{}", "Nothing to undo".bright_yellow());
        return Ok(());
    }
    refuse_held_operations(state, &ops_to_undo, "undo", "nothing was undone")?;

    for op in &ops_to_undo {
        // Check if operation is reversible
        let Some(inverse_type) = op.op_type.inverse() else {
            println!(
                "{} {} (irreversible: {})",
                "Cannot undo".bright_red(),
                op.path,
                op.op_type
            );
            continue;
        };

        let path = state.resolve_op_path(&op.path);
        // The recorded path beneath the session root. Every change below
        // goes through the handle on the root: a directory in the path that
        // has been replaced by a link out of the root since is refused.
        // Moves validate their two recorded paths in their own arm. Variable
        // operations carry a variable name and perform no filesystem mutation.
        let in_root = if matches!(
            inverse_type,
            OperationType::Move | OperationType::SetVariable | OperationType::UnsetVariable
        ) {
            std::path::PathBuf::new()
        } else {
            state.contained_abs(&path)?
        };

        // Read what this undo is about to replace, so redo can put it back.
        let redo_data = capture_redo_data(state, op);

        // Execute inverse operation
        match inverse_type {
            OperationType::Rmdir => {
                state
                    .root_dir()
                    .remove_dir(&in_root)
                    .context_with_cause("Undo mkdir failed")?;
            }
            OperationType::Mkdir => {
                state
                    .root_dir()
                    .create_dir(&in_root)
                    .context_with_cause("Undo rmdir failed")?;
            }
            OperationType::DeleteFile => {
                state
                    .root_dir()
                    .remove_file(&in_root)
                    .context_with_cause("Undo touch failed")?;
            }
            OperationType::CreateFile => {
                // A record with no content cannot put the file back. An
                // empty file in its place would look like a restore.
                let content = op
                    .undo_data
                    .as_deref()
                    .context("Undo rm failed: the record holds no content")?;
                restore_removed_file(state, &op.path, content, op.undo_meta.as_ref())
                    .context("Undo rm failed")?;
            }
            OperationType::WriteFile => {
                let content = op
                    .undo_data
                    .as_deref()
                    .context("Undo write failed: the record holds no content")?;
                restore_content(state, &op.path, content).context("Undo write failed")?;
            }
            OperationType::FileAppended => {
                // Undo append: truncate file to original size
                let size_bytes = op
                    .undo_data
                    .as_ref()
                    .context("Missing original size for undo")?;
                let original_size =
                    u64::from_le_bytes(size_bytes[..8].try_into().context("Invalid size data")?);

                // Checked as a redirection's target is: a regular file with
                // no other name, whose other names could lie outside the
                // session root. Cut back only: a file already shorter than
                // the original size is not grown with zero bytes.
                let file =
                    crate::redirection::open_checked_target(state.root_dir(), &in_root, &path)
                        .context_with_cause("Failed to open file for truncation")?
                        .into_std();
                cut_back_to(&file, original_size)
                    .context_with_cause("Undo append (truncate) failed")?;
            }
            OperationType::Move => {
                // Undo move = move it back (dst -> src)
                let parts: Vec<&str> = op.path.splitn(2, '\0').collect();
                if parts.len() != 2 {
                    anyhow::bail!("Invalid move operation record");
                }
                let src = state.contained_abs(&state.resolve_op_path(parts[0]))?;
                let dst = state.contained_abs(&state.resolve_op_path(parts[1]))?;
                state
                    .root_dir()
                    .rename(&dst, state.root_dir(), &src)
                    .context_with_cause("Undo mv failed")?;
            }
            OperationType::Unlink => {
                // Undo symlink = remove the symlink
                state
                    .root_dir()
                    .remove_file(&in_root)
                    .context_with_cause("Undo ln -s failed")?;
            }
            OperationType::Symlink => {
                // Undo unlink = re-create the symlink
                let target = op
                    .undo_data
                    .as_ref()
                    .map(|d| link_target_from_bytes(d))
                    .context("Missing symlink target for undo")?;
                #[cfg(unix)]
                state
                    .root_dir()
                    .symlink_contents(&target, &in_root)
                    .context_with_cause("Undo unlink (re-create symlink) failed")?;
                #[cfg(not(unix))]
                anyhow::bail!("Symbolic links not supported on this platform");
            }
            OperationType::SetVariable => {
                // Undo variable set = restore previous value (or unset if was unset)
                let previous: Option<crate::state::VariableValue> = op
                    .undo_data
                    .as_ref()
                    .and_then(|d| serde_json::from_slice(d).ok())
                    .unwrap_or(None);
                match previous {
                    Some(val) => {
                        state.variables.insert(op.path.clone(), val);
                    }
                    None => {
                        state.variables.remove(&op.path);
                        state.exported_vars.remove(&op.path);
                    }
                }
            }
            OperationType::UnsetVariable => {
                // Undo unset = restore the variable to its previous value
                let previous: Option<crate::state::VariableValue> = op
                    .undo_data
                    .as_ref()
                    .and_then(|d| serde_json::from_slice(d).ok())
                    .unwrap_or(None);
                if let Some(val) = previous {
                    state.variables.insert(op.path.clone(), val);
                }
            }
            OperationType::Chmod => {
                // Undo chmod = restore previous mode from undo_data
                let mode_bytes = op
                    .undo_data
                    .as_ref()
                    .context("Missing mode data for undo chmod")?;
                let old_mode =
                    u32::from_le_bytes(mode_bytes[..4].try_into().context("Invalid mode data")?);
                #[cfg(unix)]
                crate::in_root::Resolved::open(state.root_dir(), &in_root)
                    .and_then(|file| file.set_mode(old_mode))
                    .context_with_cause("Undo chmod failed")?;
                #[cfg(not(unix))]
                let _ = old_mode;
            }
            OperationType::Chown => {
                // Undo chown = restore previous uid:gid from undo_data
                let uid_gid_str = op
                    .undo_data
                    .as_ref()
                    .map(|d| String::from_utf8_lossy(d).to_string())
                    .context("Missing uid:gid data for undo chown")?;
                #[cfg(unix)]
                {
                    let parts: Vec<&str> = uid_gid_str.splitn(2, ':').collect();
                    let uid: u32 = parts[0].parse().context("Invalid uid")?;
                    let gid: u32 = parts[1].parse().context("Invalid gid")?;
                    crate::in_root::Resolved::open(state.root_dir(), &in_root)
                        .and_then(|file| file.set_owner(uid, gid))
                        .context_with_cause("Undo chown failed")?;
                }
            }
            OperationType::FileTruncated | OperationType::CopyFile => {
                // FileTruncated inverse is WriteFile, CopyFile inverse is DeleteFile
                // Both handled by earlier arms — surface as typed error if reached.
                return Err(CommandError::InternalUnreachableInverseArm {
                    op_type: inverse_type,
                }
                .into());
            }
            OperationType::HardwareErase | OperationType::Obliterate => {
                // These have no inverse (inverse() returns None), so we never get here.
                return Err(CommandError::InternalUnreachableIrreversible {
                    op_type: inverse_type,
                }
                .into());
            }
        }

        // Record the undo operation
        let undo_op = Operation::new(inverse_type, op.path.clone(), None);
        let undo_id = undo_op.id;
        let orig_id = op.id;

        // The mark is made in this session whether or not it could be
        // saved, so the redo entry gets its data either way; a failure to
        // save is reported after that.
        let marked = state.mark_undone(orig_id, undo_id);
        keep_for_redo(state, op, redo_data);
        marked?;

        println!(
            "{} {} {} {} {}",
            format!("[op:{}]", &undo_id.to_string()[..8]).bright_black(),
            "undo".bright_magenta(),
            format!("[op:{}]", &orig_id.to_string()[..8]).bright_black(),
            inverse_type.to_string().bright_yellow(),
            op.path
        );

        if verbose {
            let proof = proof_refs::COMPOSITION_REVERSIBLE;
            println!("    {} {}", "Proof:".bright_black(), proof.format_short());
        }
    }

    Ok(())
}

/// Redo the last N undone operations.
///
/// Re-applies operations that were reversed with [`undo`]. Redo moves forward
/// in the operation history, restoring the previous state.
///
/// Each operation is re-applied through the same function the original
/// command used, so its preconditions are checked again and its undo data is
/// captured again from the current state. The state an operation produced
/// (the mode a `chmod` set, the bytes a redirection wrote) is what [`undo`]
/// read just before reversing it. A redone operation can therefore be undone
/// and redone again any number of times.
///
/// The redo stack is held in memory only, so redo is not available after a
/// restart.
///
/// # Arguments
/// * `state` - Mutable shell state for accessing redo stack
/// * `count` - Number of operations to redo (default: 1)
/// * `verbose` - Whether to show proof references
///
/// # Errors
/// Returns error if re-applying an operation fails, for example because a
/// precondition no longer holds (the destination of a `cp` exists again).
/// Nothing is recorded for that operation, and it stays on the redo stack.
/// Redoing with nothing to redo is not an error.
///
/// A failed redo leaves the filesystem as it found it, with one exception.
/// If a file write fails part-way, redo removes the partial file, puts the
/// overwritten bytes back or cuts off the partial append. If that clean-up
/// fails as well (an I/O error, or no space on a copy-on-write filesystem),
/// the file is left changed and the error says so. Retrying the redo would
/// then record the damaged content as undo data, so repair the file first.
///
/// # Examples
/// ```no_run
/// # use vsh::commands;
/// # use vsh::state::ShellState;
/// let mut state = ShellState::new("/tmp/test")?;
/// commands::mkdir(&mut state, "test", false)?;
/// commands::undo(&mut state, 1, false)?;   // Removes test/
/// commands::redo(&mut state, 1, false)?;   // Recreates test/
/// # Ok::<(), anyhow::Error>(())
/// ```
pub fn redo(state: &mut ShellState, count: usize, verbose: bool) -> Result<()> {
    for _ in 0..count {
        let op = match state.pop_redo() {
            Some(op) => op,
            None => {
                println!("{}", "Nothing to redo".bright_yellow());
                break;
            }
        };

        // Re-apply through the same path the original command took, so the
        // new record carries freshly captured undo data.
        let mut new_op = match reapply(state, &op) {
            Ok(Some(new_op)) => new_op,
            // Nothing to change, so nothing to record, as for the command
            // itself; the entry is used up.
            Ok(None) => continue,
            Err(e) => {
                // Nothing was redone. Keep the entry, so that the redo can
                // be tried again once the cause is fixed. An entry that can
                // never be redone is dropped, or it would block the ones
                // behind it for the rest of the session.
                if e.downcast_ref::<NeverRedoable>().is_none() {
                    state.redo_stack.push_front(op);
                }
                return Err(e);
            }
        };
        // `reapply` was given the recorded path in a form that resolves
        // under the session root whatever the working directory is; the
        // record itself keeps the recorded, root-relative path.
        new_op.path = op.path.clone();
        // The change is made, so the entry is used up, whether or not the
        // record can be saved. Put back, it would be redone a second time.
        record_redo(state, &op, new_op, verbose)?;
    }

    Ok(())
}

/// Record a redone change, and report it.
///
/// # Errors
///
/// Returns [`crate::state::NotRecorded`] if the record could not be saved.
/// The change is made all the same.
fn record_redo(
    state: &mut ShellState,
    op: &Operation,
    record: Operation,
    verbose: bool,
) -> Result<()> {
    let new_id = record.id;
    state.record_redo_operation(record)?;

    println!(
        "{} {} {}",
        format!("[op:{}]", &new_id.to_string()[..8]).bright_black(),
        "redo".bright_cyan(),
        op.path
    );

    if verbose {
        let proof = op.op_type.proof_reference();
        println!("    {} {}", "Proof:".bright_black(), proof.format_short());
    }

    Ok(())
}

/// Shell or environment variable that bounds how many bytes of file content
/// one undo keeps in memory for redo. A plain number of bytes; `0` means no
/// limit.
pub const REDO_CAPTURE_LIMIT_VAR: &str = "VSH_REDO_CAPTURE_LIMIT";

/// Limit used when [`REDO_CAPTURE_LIMIT_VAR`] is unset or not a number: 10 MiB,
/// the size at which a redirection already warns about saving a file for undo.
pub const DEFAULT_REDO_CAPTURE_LIMIT: u64 = 10 * 1024 * 1024;

/// Turn the setting's text into a limit in bytes; `None` is no limit.
fn parse_redo_capture_limit(setting: Option<&str>) -> Option<u64> {
    match setting.map(str::trim).map(str::parse::<u64>) {
        Some(Ok(0)) => None,
        Some(Ok(limit)) => Some(limit),
        Some(Err(_)) | None => Some(DEFAULT_REDO_CAPTURE_LIMIT),
    }
}

/// The capture limit in force: the shell variable if set, else the
/// environment variable, else the default.
fn redo_capture_limit(state: &ShellState) -> Option<u64> {
    let setting = state
        .get_variable(REDO_CAPTURE_LIMIT_VAR)
        .map(str::to_string)
        .or_else(|| std::env::var(REDO_CAPTURE_LIMIT_VAR).ok());
    parse_redo_capture_limit(setting.as_deref())
}

/// Cut `file` back to `size` bytes to reverse an append. A file that is
/// already that short or shorter is left alone: `set_len` would grow it with
/// zero bytes that were never in it.
fn cut_back_to(file: &fs::File, size: u64) -> std::io::Result<()> {
    if file.metadata()?.len() > size {
        file.set_len(size)?;
    }
    Ok(())
}

/// Read `reader` to its end, or return `None` once it has given more than
/// `limit` bytes. At most `limit + 1` bytes are held, however long the stream
/// turns out to be; with no limit, everything is read.
fn read_within_limit(
    reader: impl std::io::Read,
    limit: Option<u64>,
) -> std::io::Result<Option<Vec<u8>>> {
    use std::io::Read;
    let mut content = Vec::new();
    let Some(limit) = limit else {
        let mut reader = reader;
        reader.read_to_end(&mut content)?;
        return Ok(Some(content));
    };
    reader
        .take(limit.saturating_add(1))
        .read_to_end(&mut content)?;
    Ok((content.len() as u64 <= limit).then_some(content))
}

/// Open the regular file a history record names, beneath the session root,
/// for reading without blocking: a FIFO in its place gives an error at once
/// instead of waiting for a writer, and anything that is not a regular file
/// is refused. On Linux the read does not change the access time where the
/// kernel allows that (see [`crate::fs_pure`]).
fn open_recorded_regular(state: &ShellState, recorded: &str) -> std::io::Result<fs::File> {
    let contained = state
        .contained_abs(&state.resolve_op_path(recorded))
        .map_err(|e| std::io::Error::new(std::io::ErrorKind::InvalidInput, e.to_string()))?;
    let mut options = cap_std::fs::OpenOptions::new();
    options.read(true);
    #[cfg(unix)]
    {
        use cap_std::fs::OpenOptionsExt;
        options.custom_flags(libc::O_NONBLOCK);
    }
    #[cfg(target_os = "linux")]
    let file = {
        use cap_std::fs::OpenOptionsExt;
        let mut pure = options.clone();
        pure.custom_flags(libc::O_NONBLOCK | libc::O_NOATIME);
        match state.root_dir().open_with(&contained, &pure) {
            // Not the owner: the kernel refuses the flag. Open without it.
            Err(e) if e.raw_os_error() == Some(libc::EPERM) => {
                state.root_dir().open_with(&contained, &options)?
            }
            other => other?,
        }
    };
    #[cfg(not(target_os = "linux"))]
    let file = state.root_dir().open_with(&contained, &options)?;
    let file = file.into_std();
    if !file.metadata()?.is_file() {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            "not a regular file",
        ));
    }
    Ok(file)
}

/// Give the redo entry of `op`, which [`ShellState::mark_undone`] has just
/// pushed, what was read for it before `op` was reversed (by `undo` or by a
/// rollback), and say when that entry cannot be redone.
fn keep_for_redo(state: &mut ShellState, op: &Operation, redo_data: Option<RedoData>) {
    match &redo_data {
        Some(RedoData::OverLimit { size, limit }) => eprintln!(
            "{} {} was {} bytes, over the {} byte {} limit: this undo cannot be redone",
            "Warning:".bright_yellow(),
            op.path,
            size,
            limit,
            REDO_CAPTURE_LIMIT_VAR
        ),
        Some(RedoData::NotCaptured(reason)) => eprintln!(
            "{} {} could not be read ({}): this undo cannot be redone",
            "Warning:".bright_yellow(),
            op.path,
            reason
        ),
        _ => {}
    }
    if let Some(entry) = state.redo_stack.front_mut() {
        if entry.id == op.id {
            entry.redo_data = redo_data;
        }
    }
}

/// Read the state an undo of `op` is about to replace.
///
/// `undo_data` holds the state before an operation; redo needs the state after
/// it. For operations whose record does not already say what that was, read it
/// here, immediately before undo (or a rollback) reverses it. Returns `None` when the record
/// is enough (or when the state cannot be read, in which case redo of that
/// operation reports that it has nothing to restore).
///
/// File content is held in memory until the redo stack is cleared, so content
/// larger than the capture limit is not kept; redo of that entry then says so.
fn capture_redo_data(state: &ShellState, op: &Operation) -> Option<RedoData> {
    let limit = redo_capture_limit(state);
    // Read what is left of `file`, or say that it is over the limit. `skip` is
    // how many bytes at the start of the file are not part of the capture.
    let read = |mut file: fs::File, skip: u64| -> std::io::Result<RedoData> {
        // The size is only a way to skip the read: the file can grow after
        // this, and some files report no size, so the read is bounded too.
        let size = file.metadata()?.len().saturating_sub(skip);
        match limit {
            Some(limit) if size > limit => Ok(RedoData::OverLimit { size, limit }),
            _ => match read_within_limit(&mut file, limit)? {
                Some(content) => Ok(RedoData::Content(content)),
                None => {
                    let limit = limit.unwrap_or(u64::MAX);
                    let now = file.metadata()?.len().saturating_sub(skip);
                    Ok(RedoData::OverLimit {
                        size: now.max(limit.saturating_add(1)),
                        limit,
                    })
                }
            },
        }
    };
    match op.op_type {
        // A file that cannot be read is recorded as such, never as empty:
        // redo must refuse it, not recreate the file without its content.
        // The open never blocks: a path replaced by a FIFO is recorded as not
        // captured, and the undo goes on.
        OperationType::CreateFile => {
            // Undo deletes this file, so its mode goes with its content.
            let capture = || -> std::io::Result<RedoData> {
                let file = open_recorded_regular(state, &op.path)?;
                #[cfg(unix)]
                let mode = {
                    use std::os::unix::fs::PermissionsExt;
                    Some(file.metadata()?.permissions().mode() & 0o7777)
                };
                #[cfg(not(unix))]
                let mode = None;
                Ok(match read(file, 0)? {
                    RedoData::Content(content) => RedoData::Created { content, mode },
                    other => other,
                })
            };
            Some(capture().unwrap_or_else(|e| RedoData::NotCaptured(e.to_string())))
        }
        OperationType::FileTruncated | OperationType::WriteFile => {
            let capture = || read(open_recorded_regular(state, &op.path)?, 0);
            Some(capture().unwrap_or_else(|e| RedoData::NotCaptured(e.to_string())))
        }
        OperationType::FileAppended => {
            use std::io::{Seek, SeekFrom};
            let original_size =
                u64::from_le_bytes(op.undo_data.as_ref()?.get(..8)?.try_into().ok()?);
            let capture = || -> std::io::Result<RedoData> {
                let mut file = open_recorded_regular(state, &op.path)?;
                file.seek(SeekFrom::Start(original_size))?;
                Ok(match read(file, original_size)? {
                    RedoData::Content(appended) => RedoData::Appended(appended),
                    other => other,
                })
            };
            Some(capture().unwrap_or_else(|e| RedoData::NotCaptured(e.to_string())))
        }
        OperationType::Chmod => {
            #[cfg(unix)]
            {
                // The file `chmod` itself would change, beneath the root:
                // through a link inside the root, the file the link names.
                let contained = state.contained_abs(&state.resolve_op_path(&op.path)).ok()?;
                let file = crate::in_root::Resolved::open(state.root_dir(), &contained).ok()?;
                Some(RedoData::Mode(file.mode()))
            }
            #[cfg(not(unix))]
            None
        }
        OperationType::Chown => {
            #[cfg(unix)]
            {
                let contained = state.contained_abs(&state.resolve_op_path(&op.path)).ok()?;
                let file = crate::in_root::Resolved::open(state.root_dir(), &contained).ok()?;
                let (uid, gid) = file.owner();
                Some(RedoData::Owner { uid, gid })
            }
            #[cfg(not(unix))]
            None
        }
        OperationType::SetVariable => {
            // A variable that is no longer set is a state too, not a failed
            // capture: something outside the history removed it.
            Some(RedoData::Variable {
                value: state.variables.get(&op.path).cloned(),
                exported: state.is_exported(&op.path),
            })
        }
        OperationType::Mkdir
        | OperationType::Rmdir
        | OperationType::DeleteFile
        | OperationType::CopyFile
        | OperationType::Move
        | OperationType::Symlink
        | OperationType::Unlink
        | OperationType::UnsetVariable
        | OperationType::HardwareErase
        | OperationType::Obliterate => None,
    }
}

/// Why a redo can never succeed for its entry: what it needs was not kept
/// when the operation was undone, the record does not say what to do, or the
/// operation has no redo. Nothing that happens later changes that, so
/// [`redo`] drops the entry instead of keeping it to be tried again, where it
/// would block the entries behind it for the rest of the session.
#[derive(Debug)]
struct NeverRedoable(String);

impl std::fmt::Display for NeverRedoable {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for NeverRedoable {}

/// Re-apply an undone operation and return the record of doing so, or
/// `None` when there is nothing to change (an `unset` of a variable that is
/// no longer set): then nothing is recorded, as for the command itself.
///
/// Every arm goes through the function the original command used, so the
/// preconditions are checked again and the undo data is captured again from
/// the current state. Nothing is recorded here.
fn reapply(state: &mut ShellState, op: &Operation) -> Result<Option<Operation>> {
    // An error for an entry that can never be redone.
    let never = |why: String| -> anyhow::Error { NeverRedoable(why).into() };
    // What undo saved for this entry, or an error naming what is missing.
    // Nothing can supply it later, so the entry can never be redone.
    let missing = || -> anyhow::Error {
        never(match &op.redo_data {
            Some(RedoData::OverLimit { size, limit }) => format!(
                "Cannot redo {} {}: its {} bytes were over the {} byte limit when it was \
                 undone (set {} to raise it, 0 for no limit)",
                op.op_type, op.path, size, limit, REDO_CAPTURE_LIMIT_VAR
            ),
            Some(RedoData::NotCaptured(reason)) => format!(
                "Cannot redo {} {}: its content could not be read when it was undone ({})",
                op.op_type, op.path, reason
            ),
            _ => format!(
                "Cannot redo {} {}: the state to restore was not captured when it was undone",
                op.op_type, op.path
            ),
        })
    };
    // Recorded paths are relative to the session root. The `apply_*`
    // functions take a path as typed, so a recorded path is given in the
    // form that resolves under the root whatever the working directory is
    // now; `redo` puts the recorded path back on the new record.
    let typed = |recorded: &str| format!("/{recorded}");
    // The text an operation keeps in `undo_data` (the cp source).
    let recorded_text = |what: &str| -> Result<String> {
        op.undo_data
            .as_ref()
            .map(|d| String::from_utf8_lossy(d).to_string())
            .ok_or_else(|| never(format!("Missing {} for redo", what)))
    };

    let redone = match op.op_type {
        OperationType::Mkdir => apply_mkdir(state, &typed(&op.path)),
        OperationType::Rmdir => apply_rmdir(state, &typed(&op.path)),
        OperationType::CreateFile => {
            // Empty for `touch`; the redirected output for a file `>` created.
            // Anything but captured content is refused: recreating the file
            // empty would silently lose what the redirection wrote.
            let Some(RedoData::Created { content, mode }) = &op.redo_data else {
                return Err(missing());
            };
            apply_create_file(state, &typed(&op.path), content, *mode)
        }
        OperationType::DeleteFile => apply_rm(state, &typed(&op.path), Removes::RegularFile),
        OperationType::WriteFile | OperationType::FileTruncated => {
            let Some(RedoData::Content(content)) = &op.redo_data else {
                return Err(missing());
            };
            apply_replace_content(state, op.op_type, &typed(&op.path), content)
        }
        OperationType::FileAppended => {
            let Some(RedoData::Appended(appended)) = &op.redo_data else {
                return Err(missing());
            };
            apply_append(state, &typed(&op.path), appended)
        }
        OperationType::CopyFile => {
            let src = recorded_text("source path")?;
            apply_cp(state, &typed(&src), &typed(&op.path))
        }
        OperationType::Move => {
            let Some((src, dst)) = op.path.split_once('\0') else {
                return Err(never("Invalid move operation record for redo".to_string()));
            };
            apply_mv(state, &typed(src), &typed(dst))
        }
        OperationType::Symlink => {
            // The target is the link's content, kept as bytes: it need not
            // be text, and it is not resolved against anything.
            let target = op
                .undo_data
                .as_ref()
                .map(|d| link_target_from_bytes(d))
                .ok_or_else(|| never("Missing symlink target for redo".to_string()))?;
            apply_symlink(state, &target, &typed(&op.path))
        }
        OperationType::Unlink => apply_unlink(state, &typed(&op.path)),
        OperationType::SetVariable => {
            let Some(RedoData::Variable { value, exported }) = &op.redo_data else {
                return Err(missing());
            };
            let new_op = state.apply_variable_state(op.path.clone(), value.clone());
            // Put the export state back as undo found it, whichever way that
            // was: undo of an assignment drops the export, and something
            // outside the history may have set it since.
            if *exported {
                state.export_variable(op.path.clone());
            } else {
                state.exported_vars.remove(&op.path);
            }
            Ok(new_op)
        }
        // A variable that is already not set (removed outside the history
        // since the undo) is the state this redo is for: nothing changes, so
        // nothing is recorded, as `unset` itself records nothing then.
        OperationType::UnsetVariable => return Ok(state.apply_unset_variable(&op.path)),
        OperationType::Chmod => {
            let Some(RedoData::Mode(mode)) = op.redo_data else {
                return Err(missing());
            };
            apply_chmod(state, &typed(&op.path), |_| Ok(mode)).map(|(new_op, _, _)| new_op)
        }
        OperationType::Chown => {
            let Some(RedoData::Owner { uid, gid }) = op.redo_data else {
                return Err(missing());
            };
            #[cfg(unix)]
            {
                apply_chown(state, &typed(&op.path), |_, _| Ok((uid, gid)))
                    .map(|(new_op, _)| new_op)
            }
            #[cfg(not(unix))]
            {
                let _ = (uid, gid);
                Err(never("chown not supported on this platform".to_string()))
            }
        }
        OperationType::HardwareErase | OperationType::Obliterate => Err(never(format!(
            "{:?} cannot be redone - operation is irreversible",
            op.op_type
        ))),
    };
    redone.map(Some)
}

/// Replace a file's whole content and describe it, without recording it. The
/// returned operation (`FileTruncated` or `WriteFile`) carries the content
/// that was replaced as its undo data, as the redirection that first recorded
/// it did.
fn apply_replace_content(
    state: &ShellState,
    op_type: OperationType,
    path: &str,
    content: &[u8],
) -> Result<Operation> {
    // Opened beneath the session root and checked while open, as a
    // redirection's target is: a regular file with no other name, whose
    // other names could lie outside the root.
    let contained = state.contained(path)?;
    let mut file = crate::redirection::open_checked_target(
        state.root_dir(),
        &contained,
        &state.resolve_path(path),
    )
    .with_context(|| format!("Redo {} failed", op_type))?
    .into_std();
    match replace_through(&mut file, content) {
        Ok(original) => {
            Ok(Operation::new(op_type, path.to_string(), None).with_undo_data(original))
        }
        Err(failure) => {
            let error =
                anyhow::Error::new(failure.error).context(format!("Redo {} failed", op_type));
            Err(match failure.cleanup {
                None => error,
                Some(restore_error) => error.context(format!(
                    "{} could not be restored after a failed redo and may be damaged: {}",
                    path, restore_error
                )),
            })
        }
    }
}

/// A write through an open file that failed, and the error from putting the
/// file back as it was, if that failed too.
struct WriteFailure {
    error: std::io::Error,
    cleanup: Option<std::io::Error>,
}

/// Replace the whole content of `file` and return what it held before.
///
/// It takes a handle, not a path, so the content it returns and the content
/// it replaces belong to the same file whatever happens to the path meanwhile.
///
/// The new content is written over the old and the file is cut to length
/// afterwards, with no truncation first. The old bytes are then still in
/// place if the write fails, and putting them back never grows the file. On
/// a filesystem that overwrites in place, that needs none of the space or
/// quota the failed write ran out of. It is not a guarantee: a copy-on-write
/// filesystem can need new space even for an overwrite, and an I/O error can
/// fail any write, which is why a failed restore is reported.
fn replace_through(
    file: &mut fs::File,
    content: &[u8],
) -> std::result::Result<Vec<u8>, WriteFailure> {
    use std::io::{Read, Seek, SeekFrom};
    let mut original = Vec::new();
    file.seek(SeekFrom::Start(0))
        .and_then(|_| file.read_to_end(&mut original))
        .map_err(|error| WriteFailure {
            error,
            cleanup: None,
        })?;
    let written = file
        .seek(SeekFrom::Start(0))
        .and_then(|_| file.write_all(content))
        .and_then(|()| file.set_len(content.len() as u64));
    match written {
        Ok(()) => Ok(original),
        Err(error) => {
            // Only the bytes before the current position can have changed.
            let restored = file.stream_position().and_then(|position| {
                let changed = original.len().min(position as usize);
                file.seek(SeekFrom::Start(0))?;
                file.write_all(&original[..changed])?;
                file.set_len(original.len() as u64)
            });
            Err(WriteFailure {
                error,
                cleanup: restored.err(),
            })
        }
    }
}

/// Append to `file`, which must be open for appending, and return the size
/// it had before. The size comes from the handle, so it is the size of the
/// file that was appended to. A partial append is cut off again.
fn append_through(file: &mut fs::File, appended: &[u8]) -> std::result::Result<u64, WriteFailure> {
    let original_size = file
        .metadata()
        .map_err(|error| WriteFailure {
            error,
            cleanup: None,
        })?
        .len();
    // Count what this call wrote, so a failure cuts off only that.
    let mut written = 0usize;
    while written < appended.len() {
        match file.write(&appended[written..]) {
            Ok(0) => {
                let error = std::io::Error::from(std::io::ErrorKind::WriteZero);
                return Err(WriteFailure {
                    error,
                    cleanup: cut_back_if_unchanged(file, original_size, written).err(),
                });
            }
            Ok(n) => written += n,
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => {}
            Err(error) => {
                return Err(WriteFailure {
                    error,
                    cleanup: cut_back_if_unchanged(file, original_size, written).err(),
                })
            }
        }
    }
    Ok(original_size)
}

/// Cut off a failed append of `written` bytes, but only if the file is
/// exactly `original_size + written` long: anything else means another
/// writer has changed it, and cutting it back would remove that writer's
/// bytes. In that case the partial append is left in place and an error says
/// so. (A write between this check and the cut is not detected; redo assumes
/// no other process writes the file at the same time.)
fn cut_back_if_unchanged(
    file: &fs::File,
    original_size: u64,
    written: usize,
) -> std::io::Result<()> {
    let now = file.metadata()?.len();
    if now == original_size + written as u64 {
        file.set_len(original_size)
    } else {
        Err(std::io::Error::other(format!(
            "the file changed during the append ({} bytes, expected {}); the partial append was left in place",
            now,
            original_size + written as u64
        )))
    }
}

fn apply_append(state: &ShellState, path: &str, appended: &[u8]) -> Result<Operation> {
    // Opened for appending beneath the session root, without blocking on a
    // FIFO in its place, and checked while open as a redirection's target
    // is: a regular file with no other name.
    let contained = state.contained(path)?;
    let mut options = cap_std::fs::OpenOptions::new();
    options.append(true);
    #[cfg(unix)]
    {
        use cap_std::fs::OpenOptionsExt;
        options.custom_flags(libc::O_NONBLOCK);
    }
    let file = state
        .root_dir()
        .open_with(&contained, &options)
        .context("Redo append failed")?;
    let meta = file.metadata().context("Redo append failed")?;
    if !meta.is_file() {
        anyhow::bail!("Cannot redo append: {} is not a file", path);
    }
    let links = cap_fs_ext::MetadataExt::nlink(&meta);
    if links > 1 {
        anyhow::bail!(
            "Cannot redo append to {}: the file has {} hard links, and writing to it \
             would change the data under its other names too",
            path,
            links
        );
    }
    let mut file = file.into_std();
    let original_size = append_through(&mut file, appended).map_err(|failure| {
        let error = anyhow::Error::new(failure.error).context("Redo append failed");
        match failure.cleanup {
            None => error,
            Some(cleanup_error) => error.context(format!(
                "the partial append to {} could not be cut off: {}",
                path, cleanup_error
            )),
        }
    })?;

    Ok(
        Operation::new(OperationType::FileAppended, path.to_string(), None)
            .with_undo_data(original_size.to_le_bytes().to_vec()),
    )
}

/// Remove a symbolic link and describe it, without recording it. The returned
/// `Unlink` operation carries the link's target as its undo data.
fn apply_unlink(state: &ShellState, path: &str) -> Result<Operation> {
    let contained = state.contained(path)?;
    let target = state
        .root_dir()
        .read_link_contents(&contained)
        .with_context(|| format!("Cannot redo unlink: {} is not a symbolic link", path))?;
    state
        .root_dir()
        .remove_file(&contained)
        .context("Redo unlink failed")?;

    Ok(
        Operation::new(OperationType::Unlink, path.to_string(), None)
            .with_undo_data(link_target_bytes(&target)),
    )
}

/// Show operation history with optional proof references.
///
/// Displays the last N operations in reverse chronological order, showing operation
/// IDs, timestamps, types, and paths. With `show_proofs`, includes theorem references.
///
/// # Arguments
/// * `state` - Shell state for accessing history
/// * `count` - Number of operations to show (default: 10)
/// * `show_proofs` - Whether to show Lean 4 theorem references
///
/// # Examples
/// ```no_run
/// # use vsh::commands;
/// # use vsh::state::ShellState;
/// let state = ShellState::new("/tmp/test")?;
/// commands::history(&state, 10, false)?;  // Show last 10 operations
/// commands::history(&state, 5, true)?;    // Show last 5 with proofs
/// # Ok::<(), anyhow::Error>(())
/// ```
pub fn history(state: &ShellState, count: usize, show_proofs: bool) -> Result<()> {
    let history = state.get_history(count);

    if history.is_empty() {
        println!("{}", "No operations in history".bright_yellow());
        return Ok(());
    }

    println!("{}", "═══ Operation History ═══".bright_blue().bold());
    println!();

    for op in history.iter().rev() {
        let status = if op.undone {
            format!(
                "[undone by {}]",
                op.undone_by
                    .map(|u| u.to_string()[..8].to_string())
                    .unwrap_or_default()
            )
            .bright_red()
        } else {
            "".normal()
        };

        println!(
            "{} {} {} {} {}",
            format!("[{}]", &op.id.to_string()[..8]).bright_black(),
            op.timestamp.format("%H:%M:%S").to_string().bright_black(),
            op.op_type.to_string().bright_green(),
            op.path,
            status
        );

        if show_proofs {
            let proof = op.op_type.proof_reference();
            println!("    {} {}", "Theorem:".bright_black(), proof.format_short());
        }
    }

    println!();
    println!(
        "{} {} operations shown",
        "Total:".bright_black(),
        history.len()
    );

    Ok(())
}

/// Begin a new transaction group.
///
/// All subsequent operations are grouped under this transaction until
/// [`commit_transaction`] or [`rollback_transaction`] is called.
///
/// # Arguments
/// * `state` - Mutable shell state for transaction management
/// * `name` - Transaction name for identification
///
/// # Errors
/// Returns error if:
/// - A transaction is already active
/// - State persistence fails
///
/// # Examples
/// ```no_run
/// # use vsh::commands;
/// # use vsh::state::ShellState;
/// let mut state = ShellState::new("/tmp/test")?;
/// commands::begin_transaction(&mut state, "setup")?;
/// commands::mkdir(&mut state, "src", false)?;
/// commands::touch(&mut state, "src/main.rs", false)?;
/// commands::commit_transaction(&mut state)?;
/// # Ok::<(), anyhow::Error>(())
/// ```
pub fn begin_transaction(state: &mut ShellState, name: &str) -> Result<()> {
    let id = state.begin_transaction(name)?;
    println!(
        "{} {} {}",
        format!("[txn:{}]", &id.to_string()[..8]).bright_black(),
        "begin".bright_cyan(),
        name.bright_white()
    );
    Ok(())
}

/// Commit the current transaction, making all operations permanent.
///
/// Finalizes the active transaction started with [`begin_transaction`].
/// All operations in the transaction become part of the permanent history.
///
/// # Arguments
/// * `state` - Mutable shell state for transaction management
///
/// # Errors
/// Returns error if:
/// - No active transaction
/// - State persistence fails
///
/// # Examples
/// ```no_run
/// # use vsh::commands;
/// # use vsh::state::ShellState;
/// let mut state = ShellState::new("/tmp/test")?;
/// commands::begin_transaction(&mut state, "feature")?;
/// commands::mkdir(&mut state, "new_feature", false)?;
/// commands::commit_transaction(&mut state)?;  // Makes changes permanent
/// # Ok::<(), anyhow::Error>(())
/// ```
pub fn commit_transaction(state: &mut ShellState) -> Result<()> {
    let ops = state.current_transaction_ops();
    let op_count = ops.len();

    state.commit_transaction()?;

    println!(
        "{} {} operations",
        "Transaction committed:".bright_green(),
        op_count
    );
    Ok(())
}

/// Why `op` cannot be reversed, as far as its record alone shows: it has no
/// inverse, or the data its inverse needs was not recorded.
///
/// This does not look at the disk. A reversal can still fail for a reason
/// only the filesystem knows (a file removed by another program, say);
/// [`rollback_transaction`] then leaves the transaction open.
fn rollback_blocker(op: &crate::state::Operation) -> Option<String> {
    let Some(inverse) = op.op_type.inverse() else {
        return Some(format!("{} cannot be reversed", op.op_type));
    };
    let undo = op.undo_data.as_deref();
    let blocked = match inverse {
        OperationType::FileAppended => undo.is_none_or(|data| data.len() < 8),
        OperationType::Chmod => undo.is_none_or(|data| data.len() < 4),
        OperationType::Chown => undo.is_none_or(|data| {
            let text = String::from_utf8_lossy(data);
            let mut parts = text.splitn(2, ':');
            let valid = |part: Option<&str>| part.is_some_and(|p| p.parse::<u32>().is_ok());
            !(valid(parts.next()) && valid(parts.next()))
        }),
        OperationType::Symlink => undo.is_none(),
        OperationType::Move => !op.path.contains('\0'),
        // Restoring a removed file, or a file's earlier content, needs that
        // content. Without it the reversal would write an empty file.
        OperationType::CreateFile | OperationType::WriteFile => undo.is_none(),
        // Restoring a variable needs its earlier value, in the form the
        // shell saved it. Anything else would be read as "it was unset".
        OperationType::SetVariable => undo.is_none_or(|data| {
            serde_json::from_slice::<Option<crate::state::VariableValue>>(data).is_err()
        }),
        _ => false,
    };
    blocked.then(|| {
        format!(
            "the data needed to reverse this {} was not recorded",
            op.op_type
        )
    })
}

/// Rollback the current transaction, reversing its operations.
///
/// Undoes the operations of the active transaction started with
/// [`begin_transaction`], newest first. Each operation is marked undone as
/// soon as it has been reversed, so a later `undo` does not try to reverse
/// it again and an interrupted rollback can be resumed. Operations already
/// undone inside the transaction are left alone.
///
/// Before anything is reversed, every operation is checked: if one has no
/// inverse (`obliterate`, for example) or lacks the data its inverse needs,
/// the rollback is refused and nothing is changed. That check reads only
/// the operation records, not the disk.
///
/// If an earlier change could not be saved, rollback saves it first. If
/// the state still cannot be written, nothing is reversed: the saved state
/// is never let fall more than one change behind the disk.
///
/// The transaction is closed only when every operation has been reversed.
/// If a reversal fails on the disk, the transaction stays open: run
/// `rollback` again once the cause is fixed, or `commit` to keep what
/// remains.
///
/// # Arguments
/// * `state` - Mutable shell state for transaction management
///
/// # Errors
/// Returns error if an operation could not be reversed (reports which).
///
/// # Examples
/// ```no_run
/// # use vsh::commands;
/// # use vsh::state::ShellState;
/// let mut state = ShellState::new("/tmp/test")?;
/// commands::begin_transaction(&mut state, "experiment")?;
/// commands::mkdir(&mut state, "temp", false)?;
/// commands::touch(&mut state, "temp/file.txt", false)?;
/// commands::rollback_transaction(&mut state)?;  // Removes temp/ and file
/// # Ok::<(), anyhow::Error>(())
/// ```
pub fn rollback_transaction(state: &mut ShellState) -> Result<()> {
    // A change may be made on the disk but missing from the saved state:
    // the last reversal of a rollback that stopped, or the close of one
    // that finished. Save it before anything else. Reversing more while the
    // saved state is behind would put it further behind; and a rollback
    // whose close could not be saved is saved by running it again.
    match state.save_pending() {
        Ok(true) => println!(
            "{}",
            "Saved the changes that could not be saved before".bright_green()
        ),
        Ok(false) => {}
        Err(e) => {
            eprintln!(
                "{} the saved state is behind the disk, and it still cannot be \
                 written ({e:#}). Nothing was reversed.",
                "Rollback refused:".bright_red()
            );
            anyhow::bail!(
                "Transaction rollback refused: the saved state could not be written. \
                 Nothing was reversed"
            )
        }
    }

    let Some(txn_id) = state.active_transaction.as_ref().map(|txn| txn.id) else {
        println!("{}", "Nothing to rollback".bright_yellow());
        return Ok(());
    };

    // Every operation of the transaction must still be in the history.
    // The history size limit does not drop the operations of an open
    // transaction, so this holds for a state this version wrote. It is
    // checked all the same, for a state that came from somewhere else:
    // reversing only what is left and then closing the transaction would
    // leave the missing ones in place behind a transaction recorded as
    // rolled back.
    //
    // The history is indexed once. Looking each operation up by a scan of
    // the history took time that grew with the square of the transaction,
    // and an open transaction can now be longer than the history limit.
    let dropped = state.active_transaction.as_ref().map_or(0, |txn| {
        let present: std::collections::HashSet<uuid::Uuid> =
            state.history.iter().map(|op| op.id).collect();
        txn.operations
            .iter()
            .filter(|id| !present.contains(id))
            .count()
    });
    if dropped > 0 {
        eprintln!(
            "{} {} of this transaction's operations are no longer in the history, \
             so it cannot be rolled back. Nothing was changed. Commit to close \
             the transaction.",
            "Rollback refused:".bright_red(),
            dropped
        );
        anyhow::bail!(
            "Transaction rollback refused: {dropped} operations are no longer in the history"
        )
    }

    let ops: Vec<_> = state
        .current_transaction_ops()
        .iter()
        .filter(|o| !o.undone)
        .map(|o| (*o).clone())
        .collect();

    if ops.is_empty() {
        // Nothing to reverse, but the transaction must not stay open.
        close_rolled_back(state)?;
        println!("{}", "Nothing to rollback".bright_yellow());
        return Ok(());
    }
    refuse_held_operations(state, &ops, "rollback", "nothing was rolled back")?;

    // Check first: if any operation is known not to be reversible, refuse
    // the whole rollback before touching the disk, so a transaction is
    // never left half rolled back for a reason that was knowable.
    let blockers: Vec<(&str, String)> = ops
        .iter()
        .filter_map(|op| rollback_blocker(op).map(|why| (op.path.as_str(), why)))
        .collect();
    if !blockers.is_empty() {
        eprintln!(
            "{} {} of {} operations cannot be reversed. Nothing was changed.",
            "Rollback refused:".bright_red(),
            blockers.len(),
            ops.len()
        );
        for (path, why) in &blockers {
            eprintln!("  {} {}: {}", "Blocked:".bright_red(), path, why);
        }
        eprintln!("The transaction is still open. Commit to keep its operations.");
        anyhow::bail!(
            "Transaction rollback refused: {}/{} operations cannot be reversed",
            blockers.len(),
            ops.len()
        )
    }

    // The failure that stopped the rollback, if any, and how many
    // operations were reversed before it.
    let mut failed_rollbacks: Vec<(String, String)> = Vec::new();
    let mut reversed = 0usize;
    // Set when a reversal was done on the disk but could not be saved.
    let mut unsaved = false;

    // Undo all operations in reverse order
    for op in ops.iter().rev() {
        if let Some(inverse_type) = op.op_type.inverse() {
            let path = state.resolve_op_path(&op.path);

            // Read what this reversal is about to replace, so that redo can
            // put it back, as `undo` does: a rolled-back operation goes on
            // the redo stack like an undone one.
            let redo_data = capture_redo_data(state, op);

            // Every change below goes through the handle on the session
            // root: a directory in the path that has been replaced by a link
            // out of the root since is refused.
            let root = state.root_dir();
            let result = match inverse_type {
                OperationType::Rmdir => state
                    .contained_abs(&path)
                    .and_then(|in_root| Ok(root.remove_dir(in_root)?))
                    .context_with_cause("Failed to remove directory"),
                OperationType::Mkdir => state
                    .contained_abs(&path)
                    .and_then(|in_root| Ok(root.create_dir(in_root)?))
                    .context_with_cause("Failed to create directory"),
                OperationType::DeleteFile => state
                    .contained_abs(&path)
                    .and_then(|in_root| Ok(root.remove_file(in_root)?))
                    .context_with_cause("Failed to remove file"),
                OperationType::CreateFile => op
                    .undo_data
                    .as_deref()
                    .context("Failed to restore file: the record holds no content")
                    .and_then(|content| {
                        restore_removed_file(state, &op.path, content, op.undo_meta.as_ref())
                            .context("Failed to restore file")
                    }),
                OperationType::WriteFile => op
                    .undo_data
                    .as_deref()
                    .context("Failed to restore file content: the record holds no content")
                    .and_then(|content| {
                        restore_content(state, &op.path, content)
                            .context("Failed to restore file content")
                    }),
                OperationType::FileAppended => {
                    // Rollback append: truncate file to original size
                    if let Some(size_bytes) = op.undo_data.as_ref() {
                        if let Ok(size_array) = size_bytes[..8].try_into() {
                            let original_size = u64::from_le_bytes(size_array);
                            // Checked as a redirection's target is: a
                            // regular file with no other name. Cut back
                            // only, never grown with zero bytes.
                            state
                                .contained_abs(&path)
                                .and_then(|in_root| {
                                    crate::redirection::open_checked_target(root, &in_root, &path)
                                })
                                .and_then(|file| Ok(cut_back_to(&file.into_std(), original_size)?))
                                .context_with_cause("Failed to truncate file")
                        } else {
                            Err(anyhow::anyhow!("Invalid size data in undo_data"))
                        }
                    } else {
                        Err(anyhow::anyhow!("Missing size data for append rollback"))
                    }
                }
                OperationType::Move => {
                    // Rollback move: move it back (dst -> src)
                    let parts: Vec<&str> = op.path.splitn(2, '\0').collect();
                    if parts.len() == 2 {
                        let src = state.contained_abs(&state.resolve_op_path(parts[0]));
                        let dst = state.contained_abs(&state.resolve_op_path(parts[1]));
                        src.and_then(|src| Ok((src, dst?)))
                            .and_then(|(src, dst)| Ok(root.rename(dst, root, src)?))
                            .context_with_cause("Failed to undo move")
                    } else {
                        Err(anyhow::anyhow!("Invalid move operation record"))
                    }
                }
                OperationType::Unlink => {
                    // Rollback symlink: remove the symlink
                    state
                        .contained_abs(&path)
                        .and_then(|in_root| Ok(root.remove_file(in_root)?))
                        .context_with_cause("Failed to remove symlink")
                }
                OperationType::Symlink => {
                    // Rollback unlink: re-create the symlink
                    if let Some(target_bytes) = op.undo_data.as_ref() {
                        let target = link_target_from_bytes(target_bytes);
                        #[cfg(unix)]
                        {
                            state
                                .contained_abs(&path)
                                .and_then(|in_root| Ok(root.symlink_contents(&target, in_root)?))
                                .context_with_cause("Failed to re-create symlink")
                        }
                        #[cfg(not(unix))]
                        {
                            Err(anyhow::anyhow!(
                                "Symbolic links not supported on this platform"
                            ))
                        }
                    } else {
                        Err(anyhow::anyhow!("Missing symlink target for rollback"))
                    }
                }
                OperationType::SetVariable => {
                    // Rollback variable set: restore previous value
                    let previous: Option<crate::state::VariableValue> = op
                        .undo_data
                        .as_ref()
                        .and_then(|d| serde_json::from_slice(d).ok())
                        .unwrap_or(None);
                    match previous {
                        Some(val) => {
                            state.variables.insert(op.path.clone(), val);
                        }
                        None => {
                            state.variables.remove(&op.path);
                            state.exported_vars.remove(&op.path);
                        }
                    }
                    Ok(())
                }
                OperationType::UnsetVariable => {
                    // Rollback unset: restore the variable
                    let previous: Option<crate::state::VariableValue> = op
                        .undo_data
                        .as_ref()
                        .and_then(|d| serde_json::from_slice(d).ok())
                        .unwrap_or(None);
                    if let Some(val) = previous {
                        state.variables.insert(op.path.clone(), val);
                    }
                    Ok(())
                }
                OperationType::Chmod => {
                    // Rollback chmod: restore previous mode
                    if let Some(mode_bytes) = op.undo_data.as_ref() {
                        if let Ok(bytes) = mode_bytes[..4].try_into() {
                            let old_mode = u32::from_le_bytes(bytes);
                            #[cfg(unix)]
                            {
                                state
                                    .contained_abs(&path)
                                    .and_then(|in_root| {
                                        crate::in_root::Resolved::open(root, &in_root)
                                    })
                                    .and_then(|file| file.set_mode(old_mode))
                                    .context_with_cause("Failed to restore permissions")
                            }
                            #[cfg(not(unix))]
                            Ok(())
                        } else {
                            Err(anyhow::anyhow!("Invalid mode data for chmod rollback"))
                        }
                    } else {
                        Err(anyhow::anyhow!("Missing mode data for chmod rollback"))
                    }
                }
                OperationType::Chown => {
                    // Rollback chown: restore previous uid:gid
                    if let Some(undo_bytes) = op.undo_data.as_ref() {
                        let uid_gid_str = String::from_utf8_lossy(undo_bytes);
                        let parts: Vec<&str> = uid_gid_str.splitn(2, ':').collect();
                        if parts.len() == 2 {
                            #[cfg(unix)]
                            {
                                let uid: u32 = parts[0].parse().context("Invalid uid")?;
                                let gid: u32 = parts[1].parse().context("Invalid gid")?;
                                state
                                    .contained_abs(&path)
                                    .and_then(|in_root| {
                                        crate::in_root::Resolved::open(root, &in_root)
                                    })
                                    .and_then(|file| file.set_owner(uid, gid))
                                    .context_with_cause("Failed to restore ownership")
                            }
                            #[cfg(not(unix))]
                            Ok(())
                        } else {
                            Err(anyhow::anyhow!("Invalid uid:gid data for chown rollback"))
                        }
                    } else {
                        Err(anyhow::anyhow!("Missing uid:gid data for chown rollback"))
                    }
                }
                OperationType::FileTruncated | OperationType::CopyFile => {
                    // FileTruncated inverse is WriteFile, CopyFile inverse is DeleteFile
                    // Both handled by earlier arms — return typed error instead of panicking.
                    Err(CommandError::InternalUnreachableInverseArm {
                        op_type: inverse_type,
                    }
                    .into())
                }
                OperationType::HardwareErase | OperationType::Obliterate => {
                    // These have no inverse (inverse() returns None), so we never get here.
                    Err(CommandError::InternalUnreachableIrreversible {
                        op_type: inverse_type,
                    }
                    .into())
                }
            };

            // Record each reversal as it happens, so the history never
            // shows a reversed operation as live.
            match result {
                Ok(()) => {
                    unsaved = state.mark_undone(op.id, txn_id).is_err();
                    keep_for_redo(state, op, redo_data);
                    reversed += 1;
                }
                Err(e) => failed_rollbacks.push((op.path.clone(), e.to_string())),
            }
        } else {
            failed_rollbacks.push((
                op.path.clone(),
                format!("{} cannot be reversed", op.op_type),
            ));
        }

        // Stop at the first failure. Older operations may depend on the one
        // that could not be reversed (a file renamed, then written to), so
        // reversing them out of order could put the wrong content in the
        // wrong place.
        //
        // Stop as well when a reversal could not be saved. Going on would
        // put the saved state further behind the disk with each operation;
        // stopping keeps it at most one operation behind.
        if !failed_rollbacks.is_empty() || unsaved {
            break;
        }
    }

    if unsaved {
        eprintln!(
            "{} {} of {} operations were reversed, but the saved state could not be \
             written, so the last reversal is not recorded in it.",
            "Rollback stopped:".bright_red(),
            reversed,
            ops.len()
        );
        eprintln!(
            "The transaction is still open. Fix the cause and run rollback again before \
             closing the shell: the next write that succeeds saves the whole state."
        );
        anyhow::bail!(
            "Transaction rollback stopped: the saved state could not be written \
             after {} of {} operations were reversed",
            reversed,
            ops.len()
        )
    }

    // Report results
    if failed_rollbacks.is_empty() {
        // Everything is reversed: close the transaction as rolled back.
        close_rolled_back(state)?;
        println!(
            "{} {} operations",
            "Transaction rolled back:".bright_green(),
            ops.len()
        );
        Ok(())
    } else {
        eprintln!(
            "{} {} reversed, {} failed, {} not attempted",
            "Partial rollback:".bright_yellow(),
            reversed,
            failed_rollbacks.len(),
            ops.len() - reversed - failed_rollbacks.len()
        );

        for (path, err) in &failed_rollbacks {
            eprintln!("  {} {}: {}", "Failed:".bright_red(), path, err);
        }
        eprintln!(
            "The transaction is still open. Run rollback again once the cause is fixed, \
             or commit to keep the remaining operations."
        );

        anyhow::bail!(
            "Transaction rollback incomplete: {} of {} operations reversed",
            reversed,
            ops.len()
        )
    }
}

/// Close the open transaction as rolled back, and report it if that could
/// not be saved.
fn close_rolled_back(state: &mut ShellState) -> Result<()> {
    state.abort_transaction();
    if state.is_saved() {
        return Ok(());
    }
    eprintln!(
        "{} every operation was reversed and the transaction is closed, but the \
         saved state could not be written.",
        "Rollback not saved:".bright_red()
    );
    eprintln!(
        "The next write that succeeds saves the whole state. If the shell is closed \
         before that, the transaction will be shown as open when it starts again."
    );
    anyhow::bail!("Transaction rolled back, but the saved state could not be written")
}

/// Display the operation dependency graph (DAG).
///
/// Shows the current state in the operation history as a directed acyclic graph.
/// Illustrates how operations build upon each other and the undo path.
///
/// # Arguments
/// * `state` - Shell state for accessing operation history
///
/// # Examples
/// ```no_run
/// # use vsh::commands;
/// # use vsh::state::ShellState;
/// let state = ShellState::new("/tmp/test")?;
/// commands::show_graph(&state)?;  // Displays ASCII DAG
/// # Ok::<(), anyhow::Error>(())
/// ```
pub fn show_graph(state: &ShellState) -> Result<()> {
    let history = state.get_history(20);

    println!("{}", "═══ Operation DAG ═══".bright_blue().bold());
    println!();
    println!("┌─────────────────────────────────────┐");
    println!("│ {} │", "[initial state]".bright_black());
    println!("└───────────────┬─────────────────────┘");

    for (i, op) in history.iter().rev().enumerate() {
        let is_last = i == history.len() - 1;
        let status_marker = if op.undone { "✗" } else { "○" };

        println!("                │");
        println!(
            "                │ {} {} {}",
            format!("op:{}", i + 1).bright_black(),
            op.op_type,
            op.path
        );
        println!("                ▼");

        if is_last {
            println!("┌─────────────────────────────────────┐");
            println!(
                "│ {} state_{} {} │",
                status_marker.bright_green(),
                i + 1,
                "◄── YOU ARE HERE".bright_yellow()
            );
            println!("└─────────────────────────────────────┘");
        } else {
            println!("┌─────────────────────────────────────┐");
            println!("│ {} state_{} │", status_marker, i + 1);
            println!("└───────────────┬─────────────────────┘");
        }
    }

    if history.is_empty() {
        println!("                │");
        println!("                │ (no operations)");
        println!("                ▼");
        println!("┌─────────────────────────────────────┐");
        println!("│ {} │", "[current state] ◄── YOU ARE HERE".bright_yellow());
        println!("└─────────────────────────────────────┘");
    }

    println!();

    // Show undo path
    let undoable: Vec<_> = history.iter().filter(|o| !o.undone).collect();
    if !undoable.is_empty() {
        print!("{} ", "Undo path:".bright_black());
        for (i, op) in undoable.iter().enumerate() {
            if i > 0 {
                print!(" → ");
            }
            // Defensive: handle operations without inverses (shouldn't happen currently)
            let inverse_str = op
                .op_type
                .inverse()
                .map(|inv| format!("{} {}", inv, op.path))
                .unwrap_or_else(|| format!("[non-reversible: {}]", op.path));
            print!("{}", inverse_str.bright_yellow());
        }
        println!(" → [initial]");
    }

    Ok(())
}

/// Display formal verification status and proof system coverage.
///
/// Shows all proof references with their locations in Coq, Lean 4 and Agda, and
/// the archived (unchecked) Isabelle location. Provides verification statistics.
///
/// # Examples
/// ```no_run
/// use vsh::commands;
/// commands::show_proofs()?;  // Displays proof verification summary
/// # Ok::<(), anyhow::Error>(())
/// ```
pub fn show_proofs() -> Result<()> {
    proof_refs::print_verification_summary();
    Ok(())
}

/// List all jobs with their status.
///
/// Displays job ID, state (Running/Stopped/Done), and command string.
/// The current job is marked with `+`, the previous job with `-`.
///
/// # Arguments
/// * `state` - Shell state containing job table
/// * `long` - If true, show process IDs (not yet implemented)
///
/// # Examples
/// ```no_run
/// use vsh::commands;
/// use vsh::state::ShellState;
///
/// let state = ShellState::new("/tmp")?;
/// commands::jobs(&state, false)?;
/// # Ok::<(), anyhow::Error>(())
/// ```
pub fn jobs(state: &ShellState, _long: bool) -> Result<()> {
    let lines = state.jobs.list_jobs();

    if lines.is_empty() {
        // No jobs to display
        return Ok(());
    }

    for line in lines {
        println!("{}", line);
    }

    Ok(())
}

/// Bring a job to the foreground.
///
/// Moves the specified job (or current job if none specified) to foreground,
/// giving it terminal control. If the job was stopped, sends SIGCONT to resume it.
///
/// # Arguments
/// * `state` - Shell state containing job table
/// * `job_spec` - Job specification (%1, %+, etc.) or None for current job
///
/// # Errors
/// Returns error if job does not exist or terminal control fails.
pub fn fg(state: &mut ShellState, job_spec: Option<&str>) -> Result<()> {
    let spec = job_spec.unwrap_or("%+");

    // Find the job
    let job = state
        .jobs
        .get_job(spec)
        .ok_or_else(|| anyhow::anyhow!("fg: no such job: {}", spec))?;

    let pgid = job.pgid;
    let job_id = job.id;
    let job_state = job.state;
    // Clone the command up-front so subsequent use doesn't require
    // re-borrowing state.jobs after the mutating update_job_state call
    // below. Removes a previous panic site that re-fetched the job
    // purely to read this field.
    let job_cmd = job.command.clone();

    println!("{}", job_cmd.trim_end_matches(" &"));

    #[cfg(unix)]
    {
        use crate::job::JobState;

        // SAFETY: tcsetpgrp takes plain integers (a file descriptor and a
        // process group ID obtained from job control); no memory is shared.
        unsafe {
            libc::tcsetpgrp(libc::STDIN_FILENO, pgid);
        }

        // If job is stopped, send SIGCONT to resume
        if job_state == JobState::Stopped {
            // SAFETY: kill takes plain integers; the negative pgid targets the
            // job's whole process group. No memory is shared.
            unsafe {
                libc::kill(-pgid, libc::SIGCONT);
            }
        }

        // Update job state to running
        state.jobs.update_job_state(pgid, JobState::Running);

        // Wait for job to complete or stop
        let mut status: i32 = 0;
        // SAFETY: `status` is a live, exclusively borrowed i32 for the whole
        // call; waitpid writes the child's status into it and nothing else.
        unsafe {
            libc::waitpid(-pgid, &mut status, libc::WUNTRACED);
        }

        // Return terminal control to shell
        // SAFETY: getpgrp takes no arguments and cannot fail (POSIX).
        let shell_pgid = unsafe { libc::getpgrp() };
        // SAFETY: tcsetpgrp takes plain integers; no memory is shared.
        unsafe {
            libc::tcsetpgrp(libc::STDIN_FILENO, shell_pgid);
        }

        // Update job state based on wait result
        if libc::WIFSTOPPED(status) {
            state.jobs.update_job_state(pgid, JobState::Stopped);
            println!(
                "\n[{}]+  Stopped              {}",
                job_id,
                job_cmd.trim_end_matches(" &")
            );
        } else {
            // Job completed: nothing can open its FIFOs now, so release the
            // process substitutions it held, then remove it from the table.
            let subs = state.jobs.take_process_subs(job_id);
            state.jobs.finish_process_subs(subs);
            state.jobs.remove_job(job_id);
        }
    }

    #[cfg(not(unix))]
    {
        anyhow::bail!("fg: job control not supported on this platform");
    }

    Ok(())
}

/// Continue a stopped job in the background.
///
/// Sends SIGCONT to the specified job (or current job if none specified)
/// to resume execution in the background.
///
/// # Arguments
/// * `state` - Shell state containing job table
/// * `job_spec` - Job specification (%1, %+, etc.) or None for current job
///
/// # Errors
/// Returns error if job does not exist or is not stopped.
pub fn bg(state: &mut ShellState, job_spec: Option<&str>) -> Result<()> {
    let spec = job_spec.unwrap_or("%+");

    // Find the job
    let job = state
        .jobs
        .get_job(spec)
        .ok_or_else(|| anyhow::anyhow!("bg: no such job: {}", spec))?;

    let pgid = job.pgid;
    let job_id = job.id;
    let job_state = job.state;
    // Clone the command up-front so subsequent use doesn't require
    // re-borrowing state.jobs after the mutating update_job_state call
    // below. Removes a previous panic site that re-fetched the job
    // purely to read this field.
    let job_cmd = job.command.clone();

    #[cfg(unix)]
    {
        use crate::job::JobState;

        if job_state != JobState::Stopped {
            anyhow::bail!("bg: job is already running");
        }

        // SAFETY: pgid is a valid process group ID; kill with negative pid targets the group.
        unsafe {
            libc::kill(-pgid, libc::SIGCONT);
        }

        // Update job state
        state.jobs.update_job_state(pgid, JobState::Running);

        // Print job info (bash-style)
        println!("[{}]+ {}", job_id, job_cmd);
    }

    #[cfg(not(unix))]
    {
        anyhow::bail!("bg: job control not supported on this platform");
    }

    Ok(())
}

/// Send a signal to a job.
///
/// Sends the specified signal (or SIGTERM if none specified) to all processes
/// in the job's process group.
///
/// # Arguments
/// * `state` - Shell state containing job table
/// * `signal` - Signal to send (-9, -SIGTERM, etc.) or None for SIGTERM
/// * `job_spec` - Job specification (%1, %+, etc.)
///
/// # Errors
/// Returns error if job does not exist or signal sending fails.
pub fn kill_job(state: &mut ShellState, signal: Option<&str>, job_spec: &str) -> Result<()> {
    // Find the job
    let job = state
        .jobs
        .get_job(job_spec)
        .ok_or_else(|| anyhow::anyhow!("kill: no such job: {}", job_spec))?;

    let pgid = job.pgid;

    #[cfg(unix)]
    {
        // Parse signal (default SIGTERM)
        let sig = if let Some(sig_str) = signal {
            parse_signal(sig_str)?
        } else {
            libc::SIGTERM
        };

        // SAFETY: pgid is a valid process group ID; sig is a valid POSIX signal number.
        let result = unsafe { libc::kill(-pgid, sig) };

        if result == -1 {
            anyhow::bail!("kill: failed to send signal to job {}", job_spec);
        }

        // Mark job as done if we sent SIGKILL or SIGTERM
        if sig == libc::SIGKILL || sig == libc::SIGTERM {
            use crate::job::JobState;
            state.jobs.update_job_state(pgid, JobState::Done);
        }
    }

    #[cfg(not(unix))]
    {
        anyhow::bail!("kill: job control not supported on this platform");
    }

    Ok(())
}

/// Parse a signal specification (-9, -SIGTERM, etc.) into a signal number
#[cfg(unix)]
fn parse_signal(sig_str: &str) -> Result<i32> {
    let sig_str = sig_str.trim_start_matches('-');

    // Try to parse as number first
    if let Ok(num) = sig_str.parse::<i32>() {
        return Ok(num);
    }

    // Parse signal names
    match sig_str {
        "HUP" | "SIGHUP" => Ok(libc::SIGHUP),
        "INT" | "SIGINT" => Ok(libc::SIGINT),
        "QUIT" | "SIGQUIT" => Ok(libc::SIGQUIT),
        "KILL" | "SIGKILL" => Ok(libc::SIGKILL),
        "TERM" | "SIGTERM" => Ok(libc::SIGTERM),
        "STOP" | "SIGSTOP" => Ok(libc::SIGSTOP),
        "CONT" | "SIGCONT" => Ok(libc::SIGCONT),
        "TSTP" | "SIGTSTP" => Ok(libc::SIGTSTP),
        _ => anyhow::bail!("kill: unknown signal: {}", sig_str),
    }
}

/// Perform hardware-level secure erase on an entire device (SSD/HDD).
///
/// **CRITICAL WARNING:** This operation erases the **ENTIRE DEVICE**, not individual files!
/// All data on the device will be permanently destroyed.
///
/// This operation is **NOT REVERSIBLE** and includes comprehensive safety confirmations.
///
/// # Methods
/// - `ata-secure-erase` - ATA Secure Erase for SATA SSDs (NIST Purge)
/// - `nvme-format` - NVMe Format with crypto erase (NIST Purge, fast)
/// - `nvme-sanitize` - NVMe Sanitize with block erase (NIST Purge, thorough)
/// - `auto` - Auto-detect drive type and use appropriate method (default)
///
/// # Safety Features
/// - System drive detection (ABORTS if system drive)
/// - Mount point checking (offers to unmount)
/// - Device info display (type, size, mounts)
/// - Typed challenge (must type exact device name)
/// - Final yes/no confirmation
///
/// # Arguments
/// * `state` - Mutable shell state for recording the operation
/// * `device` - Device path (e.g., `/dev/sda`, `/dev/nvme0n1`)
/// * `method` - Secure erase method (default: auto)
///
/// # Examples
/// ```no_run
/// use vsh::commands;
/// use vsh::state::ShellState;
///
/// let mut state = ShellState::new("/tmp/test")?;
///
/// // Auto-detect and erase
/// commands::hardware_erase(&mut state, "/dev/sdb", None)?;
///
/// // Specific method
/// commands::hardware_erase(&mut state, "/dev/nvme0n1", Some("nvme-format"))?;
/// # Ok::<(), anyhow::Error>(())
/// ```
pub fn hardware_erase(state: &mut ShellState, device: &str, method: Option<&str>) -> Result<()> {
    use crate::confirmation::{confirm_destructive_operation, ConfirmationLevel};
    use crate::secure_erase::{
        ata_secure_erase, check_ata_secure_erase_support, check_nvme_sanitize_support,
        detect_drive_type, nvme_format_crypto, nvme_sanitize, DriveType,
    };

    // Detect drive type
    let drive_type = detect_drive_type(device).context("Failed to detect drive type")?;

    // Determine method
    let erase_method = match (drive_type, method) {
        (DriveType::SataSSD, None) | (DriveType::SataSSD, Some("auto")) => "ata-secure-erase",
        (DriveType::SataSSD, Some("ata-secure-erase")) => "ata-secure-erase",
        (DriveType::NVMeSSD, None) | (DriveType::NVMeSSD, Some("auto")) => "nvme-format",
        (DriveType::NVMeSSD, Some("nvme-format")) => "nvme-format",
        (DriveType::NVMeSSD, Some("nvme-sanitize")) => "nvme-sanitize",
        (DriveType::HDD, _) => {
            anyhow::bail!(
                "Hardware secure erase not supported for HDDs - use file-level obliterate instead"
            );
        }
        (DriveType::Unknown, _) => {
            anyhow::bail!("Unknown drive type - cannot determine secure erase method");
        }
        (_, Some(m)) => {
            anyhow::bail!("Invalid method '{}' for drive type {:?}", m, drive_type);
        }
    };

    // CRITICAL: Get user confirmation with device-level warnings
    let confirmed = confirm_destructive_operation(ConfirmationLevel::Device, device, erase_method)?;

    if !confirmed {
        println!();
        println!("{}", "Operation cancelled by user".yellow());
        return Ok(());
    }

    // Execute the appropriate secure erase method
    match erase_method {
        "ata-secure-erase" => {
            // Check support first
            if !check_ata_secure_erase_support(device)? {
                anyhow::bail!("ATA Secure Erase not supported on this device");
            }

            println!();
            println!("{}", "🔥 Executing ATA Secure Erase...".bright_cyan());
            ata_secure_erase(device, true)?;
            println!();
            println!("{}", "✓ Device securely erased".bright_green().bold());
        }

        "nvme-format" => {
            println!();
            println!(
                "{}",
                "🔥 Executing NVMe Format (Crypto Erase)...".bright_cyan()
            );
            nvme_format_crypto(device)?;
            println!();
            println!("{}", "✓ Device securely erased".bright_green().bold());
        }

        "nvme-sanitize" => {
            // Check support first
            if !check_nvme_sanitize_support(device)? {
                anyhow::bail!("NVMe Sanitize not supported on this device");
            }

            println!();
            println!(
                "{}",
                "🔥 Executing NVMe Sanitize (this may take hours)...".bright_cyan()
            );
            nvme_sanitize(device, true)?;
            println!();
            println!("{}", "✓ Device securely erased".bright_green().bold());
        }

        other => {
            // The earlier `match (drive_type, method)` block can only emit one of
            // "ata-secure-erase" / "nvme-format" / "nvme-sanitize"; reaching this
            // arm means that block grew a new method without updating us.
            anyhow::bail!(
                "internal invariant violated: erase_method dispatch received unrecognised value '{}'",
                other
            );
        }
    }

    // Record operation (NOT reversible)
    let op = Operation::new(
        OperationType::HardwareErase,
        device.to_string(),
        None, // Not part of a transaction
    );
    let op_id = op.id;
    state.record_operation(op)?;

    println!(
        "{} {} {} (method: {}, type: {:?})",
        format!("[op:{}]", &op_id.to_string()[..8]).bright_black(),
        "hardware_erase".bright_red().bold(),
        device,
        erase_method,
        drive_type
    );
    println!(
        "    {} {}",
        "Standard:".bright_black(),
        "NIST SP 800-88 Purge".bright_cyan()
    );
    println!(
        "    {} {}",
        "Warning:".bright_black(),
        "IRREVERSIBLE - All data permanently destroyed".bright_red()
    );

    Ok(())
}

// ============================================================================
// Wow-Factor Features — unique to a verified reversible shell
// ============================================================================

/// Explain: proof-annotated dry run showing preconditions, state transition,
/// inverse operation, and proof references (Agda source, Lean 4 and Coq rechecks;
/// Isabelle archived, unchecked).
///
/// Reads the current filesystem to report selected preconditions without
/// executing the command. Failed preconditions are displayed and still return
/// success; commands without dedicated checks receive a generic message.
pub fn explain_command(cmd: &crate::parser::Command, state: &ShellState) -> Result<()> {
    use crate::executable::ExecutableCommand;
    use crate::proof_refs::ProofReference;
    use crate::state::OperationType;

    println!("{}", "═══ Proof-Annotated Dry Run ═══".bright_blue().bold());
    println!();

    let desc = cmd.description();
    println!("  {}    {}", "Command:".bright_white().bold(), desc);

    // Get operation type and proof reference
    let (op_type, proof_ref) = match cmd {
        crate::parser::Command::Mkdir { .. } => (
            Some(OperationType::Mkdir),
            Some(ProofReference::for_operation(OperationType::Mkdir)),
        ),
        crate::parser::Command::Rmdir { .. } => (
            Some(OperationType::Rmdir),
            Some(ProofReference::for_operation(OperationType::Rmdir)),
        ),
        crate::parser::Command::Touch { .. } => (
            Some(OperationType::CreateFile),
            Some(ProofReference::for_operation(OperationType::CreateFile)),
        ),
        crate::parser::Command::Rm { .. } => (
            Some(OperationType::DeleteFile),
            Some(ProofReference::for_operation(OperationType::DeleteFile)),
        ),
        crate::parser::Command::Cp { .. } => (
            Some(OperationType::CopyFile),
            Some(ProofReference::for_operation(OperationType::CopyFile)),
        ),
        crate::parser::Command::Mv { .. } => (
            Some(OperationType::Move),
            Some(ProofReference::for_operation(OperationType::Move)),
        ),
        crate::parser::Command::Ln { .. } => (
            Some(OperationType::Symlink),
            Some(ProofReference::for_operation(OperationType::Symlink)),
        ),
        crate::parser::Command::Chmod { .. } => (
            Some(OperationType::Chmod),
            Some(ProofReference::for_operation(OperationType::Chmod)),
        ),
        crate::parser::Command::Chown { .. } => (
            Some(OperationType::Chown),
            Some(ProofReference::for_operation(OperationType::Chown)),
        ),
        _ => (None, None),
    };

    if let Some(ref proof) = proof_ref {
        println!(
            "  {}    {}",
            "Theorem:".bright_white().bold(),
            proof.theorem.bright_cyan()
        );
    }
    println!();

    // Check preconditions against current filesystem state
    println!("  {}", "Preconditions:".bright_yellow().bold());
    match cmd {
        crate::parser::Command::Mkdir { path, .. } => {
            let expanded = crate::parser::expand_variables(path, state);
            let resolved = state.resolve_path(&expanded);
            let parent = resolved.parent();
            let parent_exists = parent.is_some_and(|p| p.exists());
            let path_free = !resolved.exists();
            println!(
                "    {} Parent exists:       {}",
                if parent_exists {
                    "✓".bright_green()
                } else {
                    "✗".bright_red()
                },
                parent.map_or("(root)".to_string(), |p| p.display().to_string())
            );
            println!(
                "    {} Path doesn't exist:  {}",
                if path_free {
                    "✓".bright_green()
                } else {
                    "✗".bright_red()
                },
                resolved.display()
            );
        }
        crate::parser::Command::Rmdir { path, .. } | crate::parser::Command::Rm { path, .. } => {
            let expanded = crate::parser::expand_variables(path, state);
            let resolved = state.resolve_path(&expanded);
            let exists = resolved.exists();
            println!(
                "    {} Path exists:         {}",
                if exists {
                    "✓".bright_green()
                } else {
                    "✗".bright_red()
                },
                resolved.display()
            );
        }
        crate::parser::Command::Chmod { .. } | crate::parser::Command::Chown { .. } => {
            // Outer arm guarantees we are in {Chmod, Chown}; the inner match
            // exists only to extract the `path` field uniformly. Any other
            // variant here is a structural bug, surfaced as typed error.
            let p = match cmd {
                crate::parser::Command::Chmod { path, .. } => path,
                crate::parser::Command::Chown { path, .. } => path,
                _ => return Err(CommandError::InternalUnreachableExplainPathArm.into()),
            };
            let expanded = crate::parser::expand_variables(p, state);
            let resolved = state.resolve_path(&expanded);
            let exists = resolved.exists();
            println!(
                "    {} Path exists:         {}",
                if exists {
                    "✓".bright_green()
                } else {
                    "✗".bright_red()
                },
                resolved.display()
            );
        }
        crate::parser::Command::Cp { src, dst, .. }
        | crate::parser::Command::Mv { src, dst, .. } => {
            let src_exp = crate::parser::expand_variables(src, state);
            let dst_exp = crate::parser::expand_variables(dst, state);
            let src_resolved = state.resolve_path(&src_exp);
            let dst_resolved = state.resolve_path(&dst_exp);
            println!(
                "    {} Source exists:       {}",
                if src_resolved.exists() {
                    "✓".bright_green()
                } else {
                    "✗".bright_red()
                },
                src_resolved.display()
            );
            println!(
                "    {} Dest doesn't exist:  {}",
                if !dst_resolved.exists() {
                    "✓".bright_green()
                } else {
                    "✗".bright_red()
                },
                dst_resolved.display()
            );
        }
        _ => {
            println!(
                "    {} No preconditions (non-filesystem command)",
                "○".bright_yellow()
            );
        }
    }
    println!();

    // State transition
    println!("  {}", "State transition:".bright_yellow().bold());
    if let Some(ref ot) = op_type {
        let inverse = ot.inverse();
        println!(
            "    fs ─── {}({}) ───▶ fs'",
            format!("{}", ot).bright_green(),
            desc.split_whitespace()
                .skip(1)
                .collect::<Vec<_>>()
                .join(", ")
        );
        if let Some(inv) = inverse {
            println!();
            println!("  {}", "Inverse operation:".bright_yellow().bold());
            println!("    fs' ─── {} ───▶ fs", format!("{}", inv).bright_red(),);
            println!(
                "    Theorem (model): {}  {}",
                proof_ref
                    .as_ref()
                    .map_or("(none)", |p| p.description)
                    .bright_white(),
                "[see proof references below; Isabelle archived, unchecked]"
                    .bright_green()
                    .bold()
            );
        } else {
            println!(
                "    {} This operation is self-inverse (restores previous value)",
                "↺".bright_cyan()
            );
        }
    } else {
        println!("    (not a tracked filesystem operation)");
    }
    println!();

    // Full proof references
    if let Some(ref proof) = proof_ref {
        println!("  {}", "Proof references:".bright_yellow().bold());
        println!("    Coq:      {}", proof.coq_location);
        println!("    Lean 4:   {}", proof.lean_location);
        println!("    Agda:     {}", proof.agda_location);
        println!(
            "    Isabelle: {} (archived, unchecked)",
            proof.isabelle_location
        );
        println!();
    }

    Ok(())
}

/// Checkpoint: save a named snapshot of the current history position.
pub fn checkpoint(state: &mut ShellState, name: &str) -> Result<()> {
    let idx = state.history.len();
    let now = chrono::Utc::now();
    state.checkpoints.insert(name.to_string(), (idx, now));
    println!(
        "{} Checkpoint '{}' saved at state_{} ({})",
        "✓".bright_green(),
        name.bright_cyan().bold(),
        idx,
        now.format("%H:%M:%S")
    );
    Ok(())
}

/// Restore: undo back to a named checkpoint, printing proof references.
///
/// Uses the difference between the current history length and the saved history
/// index as the undo count. Returns success without undoing anything when the
/// saved index is at or beyond the current history length.
///
/// # Errors
/// Returns an error if `name` is unknown or an undo operation fails, including
/// filesystem errors and invalid undo data. Earlier successful undos remain
/// applied if a later one fails.
pub fn restore(state: &mut ShellState, name: &str) -> Result<()> {
    let (target_idx, _timestamp) = state
        .checkpoints
        .get(name)
        .copied()
        .ok_or_else(|| anyhow::anyhow!("restore: checkpoint '{}' not found", name))?;

    let current_idx = state.history.len();
    if target_idx >= current_idx {
        println!(
            "{} Already at or before checkpoint '{}'",
            "✓".bright_green(),
            name.bright_cyan()
        );
        return Ok(());
    }

    let ops_to_undo = current_idx - target_idx;
    // `undo` refuses too, but after the list below has been printed.
    let held: Vec<Operation> = state
        .last_n_undoable(ops_to_undo)
        .into_iter()
        .cloned()
        .collect();
    refuse_held_operations(state, &held, "restore", "nothing was undone")?;
    println!(
        "Restoring to '{}' (state_{}) — undoing {} operations:",
        name.bright_cyan().bold(),
        target_idx,
        ops_to_undo
    );
    println!();

    // Undo one at a time, printing each with its proof
    for i in 0..ops_to_undo {
        let op_idx = current_idx - 1 - i;
        if op_idx < state.history.len() {
            let op = &state.history[op_idx];
            let op_type = op.op_type;
            let path = op.path.clone();
            let proof = crate::proof_refs::ProofReference::for_operation(op_type);
            println!(
                "  {} {} {}  [{}]",
                "←".bright_yellow(),
                format!("{}", op_type).bright_white(),
                path.bright_black(),
                proof.theorem.bright_cyan()
            );
        }
    }

    // Actually perform the undos
    undo(state, ops_to_undo, false)?;

    println!();
    println!(
        "{} Restored to '{}' — {} operations reversed (in-model reversibility proofs; see EXPLAINME.adoc#proof-ledger)",
        "✓".bright_green(),
        name.bright_cyan().bold(),
        ops_to_undo
    );

    Ok(())
}

/// List all named checkpoints.
pub fn list_checkpoints(state: &ShellState) -> Result<()> {
    if state.checkpoints.is_empty() {
        println!(
            "{}",
            "No checkpoints saved. Use 'checkpoint <name>' to create one.".bright_black()
        );
        return Ok(());
    }

    println!("{}", "═══ Checkpoints ═══".bright_blue().bold());

    let current = state.history.len();
    let mut sorted: Vec<_> = state.checkpoints.iter().collect();
    sorted.sort_by_key(|(_, (idx, _))| *idx);

    for (name, (idx, ts)) in sorted {
        let ops_ago = if current > *idx { current - idx } else { 0 };
        println!(
            "  {}  state_{}  {} ops ago  [{}]",
            name.bright_cyan().bold(),
            idx,
            ops_ago,
            ts.format("%H:%M:%S").to_string().bright_black()
        );
    }
    Ok(())
}

/// Diff: show what would change if we undo back to a given state.
pub fn diff_state(state: &ShellState, target_op: usize) -> Result<()> {
    let current = state.history.len();
    if target_op >= current {
        println!("{}", "Already at or before target state.".bright_black());
        return Ok(());
    }

    let ops_to_undo = current - target_op;
    println!(
        "{}",
        format!("═══ State Diff: current vs state_{} ═══", target_op)
            .bright_blue()
            .bold()
    );
    println!();
    println!(
        "To reach state_{}, undo {} operations:",
        target_op, ops_to_undo
    );
    println!();

    let mut deletions = 0;
    let mut modifications = 0;

    for i in 0..ops_to_undo {
        let op_idx = current - 1 - i;
        if op_idx < state.history.len() {
            let op = &state.history[op_idx];
            let symbol;
            let color_fn: fn(&str) -> colored::ColoredString;
            let action;

            match op.op_type {
                OperationType::Mkdir
                | OperationType::CreateFile
                | OperationType::CopyFile
                | OperationType::Symlink => {
                    symbol = "-";
                    color_fn = |s: &str| s.bright_red();
                    action = format!("would be removed — {} at op:{}", op.op_type, op_idx);
                    deletions += 1;
                }
                OperationType::Rmdir | OperationType::DeleteFile | OperationType::Unlink => {
                    symbol = "+";
                    color_fn = |s: &str| s.bright_green();
                    action = format!("would be restored — {} at op:{}", op.op_type, op_idx);
                    deletions += 1; // counts as a change
                }
                OperationType::WriteFile
                | OperationType::FileTruncated
                | OperationType::FileAppended => {
                    symbol = "~";
                    color_fn = |s: &str| s.bright_yellow();
                    action = format!("content would revert — {} at op:{}", op.op_type, op_idx);
                    modifications += 1;
                }
                OperationType::Chmod => {
                    symbol = "~";
                    color_fn = |s: &str| s.bright_yellow();
                    action = format!("permissions would revert — chmod at op:{}", op_idx);
                    modifications += 1;
                }
                OperationType::Chown => {
                    symbol = "~";
                    color_fn = |s: &str| s.bright_yellow();
                    action = format!("ownership would revert — chown at op:{}", op_idx);
                    modifications += 1;
                }
                OperationType::Move => {
                    symbol = "↔";
                    color_fn = |s: &str| s.bright_cyan();
                    action = format!("would be moved back — mv at op:{}", op_idx);
                    modifications += 1;
                }
                OperationType::SetVariable | OperationType::UnsetVariable => {
                    symbol = "~";
                    color_fn = |s: &str| s.bright_yellow();
                    action = format!("variable would revert — {} at op:{}", op.op_type, op_idx);
                    modifications += 1;
                }
                _ => {
                    symbol = "!";
                    color_fn = |s: &str| s.bright_red();
                    action = format!("IRREVERSIBLE — {} at op:{}", op.op_type, op_idx);
                    modifications += 1;
                }
            };

            println!(
                "  {} {}  ({})",
                color_fn(symbol),
                color_fn(&op.path),
                action.bright_black()
            );
        }
    }

    println!();
    println!(
        "  {} changes | {} path operations | {} modifications",
        ops_to_undo, deletions, modifications
    );

    let composition_proof = crate::proof_refs::COMPOSITION_REVERSIBLE;
    // The theorem is about the model. Whether this code follows the model is
    // tested, not proved (EXPLAINME.adoc, proof ledger), so no tick is shown.
    println!(
        "  Reversal theorem (about the model): {}",
        composition_proof.theorem.bright_cyan()
    );
    Ok(())
}

/// What a replay says at the end about the theorems it showed.
///
/// It used to say that each operation has a reversal theorem. That is not
/// so for an obliteration or a hardware erase, whose theorem says that the
/// operation is not injective, nor for a redirection, which is shown under
/// the theorem for a write of a whole file, nor for a change to a variable,
/// for which no proof file states a theorem.
fn replay_summary(claims: &[crate::proof_refs::Claim]) -> String {
    use crate::proof_refs::Claim;

    let count = |wanted: Claim| claims.iter().filter(|claim| **claim == wanted).count();
    let link = "the link from the model to this code is tested, not proved.";
    let reversal = count(Claim::Reversal);
    if reversal == claims.len() {
        return format!("Each has a reversal theorem about the model; {link}");
    }
    let mut parts = vec![format!(
        "With a reversal theorem about the model: {reversal}."
    )];
    let others = [
        (
            Claim::ReversalOfAWrite,
            "Redirections, shown under the theorem for a write of a whole file \
             (none is stated for a redirection)",
        ),
        (
            Claim::ReversalNotStated,
            "Reversed from the shell's own record, with no theorem stated",
        ),
        (
            Claim::Irreversible,
            "Not reversible, with a theorem that the operation is not injective in the model",
        ),
        (
            Claim::IrreversibleNotStated,
            "Not reversible, with no theorem stated",
        ),
    ];
    for (claim, text) in others {
        let n = count(claim);
        if n > 0 {
            parts.push(format!("{text}: {n}."));
        }
    }
    parts.push(format!("Where a theorem is shown, {link}"));
    parts.join(" ")
}

/// What a replay adds after the theorem it shows for one step.
fn replay_note(claim: crate::proof_refs::Claim) -> &'static str {
    use crate::proof_refs::Claim;

    match claim {
        Claim::Reversal => "",
        Claim::ReversalOfAWrite => " (stated for a write of a whole file, not for a redirection)",
        Claim::ReversalNotStated => " (the shell reverses this from its own record)",
        Claim::Irreversible => " (not injective in the model: this operation cannot be reversed)",
        Claim::IrreversibleNotStated => " (this operation cannot be reversed)",
    }
}

/// What a replay adds after the composition theorem. That theorem is about
/// a sequence of operations that each have a reversal theorem, so it does
/// not cover a replay that holds any other kind.
fn replay_composition_note(claims: &[crate::proof_refs::Claim]) -> String {
    use crate::proof_refs::Claim;

    let covered = claims
        .iter()
        .filter(|claim| **claim == Claim::Reversal)
        .count();
    if covered == claims.len() {
        return String::new();
    }
    format!(
        " (about operations that each have a reversal theorem: {covered} of the {} here)",
        claims.len()
    )
}

/// The last line of the undo path of a replay. The path ends at the first
/// state only if every operation in it can be reversed.
fn replay_path_end(claims: &[crate::proof_refs::Claim]) -> String {
    use crate::proof_refs::Claim;

    let irreversible = claims
        .iter()
        .filter(|claim| matches!(claim, Claim::Irreversible | Claim::IrreversibleNotStated))
        .count();
    if irreversible == 0 {
        "  → fs₀".to_string()
    } else {
        format!("  → not fs₀: {irreversible} of these cannot be reversed")
    }
}

/// Replay: animated replay of operation history with proof narration.
pub fn replay(state: &ShellState, start: usize, end: usize) -> Result<()> {
    let end = end.min(state.history.len());
    if start >= end {
        println!("{}", "No operations to replay.".bright_black());
        return Ok(());
    }

    let total = end - start;
    println!(
        "{}",
        format!("═══ Session Replay (ops {}-{}) ═══", start + 1, end)
            .bright_blue()
            .bold()
    );
    println!();

    for (i, idx) in (start..end).enumerate() {
        let op = &state.history[idx];
        let step = i + 1;
        let proof = crate::proof_refs::ProofReference::for_operation(op.op_type);

        // Progress bar
        let filled = (step * 10) / total;
        let bar: String = (0..10)
            .map(|j| if j < filled { '█' } else { '░' })
            .collect();

        println!(
            "  {} {}: {} {}",
            format!("Step {}/{}", step, total).bright_white().bold(),
            format!("{}", op.op_type).bright_green(),
            op.path,
            format!("[op:{}]", &op.id.to_string()[..8]).bright_black()
        );
        let from_state = if idx == 0 {
            "₀".to_string()
        } else {
            format!("_{}", idx)
        };
        println!("    State: fs{} ──▶ fs_{}", from_state, idx + 1);
        let note = replay_note(crate::proof_refs::ProofReference::claim_for(op.op_type));
        println!(
            "    Theorem (model): {}{}",
            proof.theorem.bright_cyan(),
            note
        );
        println!("    [{}] {}%", bar.bright_green(), (step * 100) / total);
        println!();

        // Brief pause for animation effect (50ms per step)
        std::thread::sleep(std::time::Duration::from_millis(50));
    }

    println!(
        "Replay complete. {}: {} operations.",
        "Total".bright_white().bold(),
        total
    );
    let claims: Vec<crate::proof_refs::Claim> = (start..end)
        .map(|idx| crate::proof_refs::ProofReference::claim_for(state.history[idx].op_type))
        .collect();
    println!("{}", replay_summary(&claims));

    let composition = crate::proof_refs::COMPOSITION_REVERSIBLE;
    println!(
        "Composition theorem (model): {}{}",
        composition.theorem.bright_cyan(),
        replay_composition_note(&claims)
    );

    // Show the undo path
    if total > 0 {
        println!();
        println!("{}", "Undo path:".bright_yellow());
        for idx in (start..end).rev() {
            let op = &state.history[idx];
            let inv = op
                .op_type
                .inverse()
                .map_or("(none)".to_string(), |t| format!("{}", t));
            print!("  {} {}", inv.bright_red(), op.path);
            if idx > start {
                print!(" →");
            }
            println!();
        }
        println!("{}", replay_path_end(&claims));
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A replay that holds an operation with no inverse does not say that
    /// its undo path ends at the first state, nor that the composition
    /// theorem covers it. It said both.
    #[test]
    fn test_replay_does_not_claim_a_way_back_past_an_irreversible_step() {
        use crate::proof_refs::Claim;

        let reversible = [Claim::Reversal, Claim::Reversal];
        assert_eq!(replay_path_end(&reversible), "  → fs₀");
        assert_eq!(replay_composition_note(&reversible), "");

        let with_obliteration = [Claim::Reversal, Claim::Irreversible];
        let end = replay_path_end(&with_obliteration);
        assert!(end.contains("not fs₀"), "{end}");
        assert!(end.contains("1 of these cannot be reversed"), "{end}");
        let note = replay_composition_note(&with_obliteration);
        assert!(note.contains("1 of the 2 here"), "{note}");

        // A change to a variable can be undone, so the path still ends at
        // the first state. The composition theorem is not about it.
        let with_variable = [Claim::Reversal, Claim::ReversalNotStated];
        assert_eq!(replay_path_end(&with_variable), "  → fs₀");
        let note = replay_composition_note(&with_variable);
        assert!(note.contains("1 of the 2 here"), "{note}");

        let unstated = [Claim::IrreversibleNotStated];
        assert!(replay_path_end(&unstated).contains("not fs₀"));
    }

    /// The closing line of a replay says what the theorems it showed claim.
    /// It claimed a reversal theorem for every operation, an obliteration
    /// included.
    #[test]
    fn test_replay_summary_says_what_each_theorem_claims() {
        use crate::proof_refs::Claim;

        let all_reversible = replay_summary(&[Claim::Reversal, Claim::Reversal]);
        assert!(
            all_reversible.starts_with("Each has a reversal theorem"),
            "{all_reversible}"
        );

        let mixed = replay_summary(&[
            Claim::Reversal,
            Claim::ReversalOfAWrite,
            Claim::Irreversible,
        ]);
        assert!(!mixed.contains("Each has"), "{mixed}");
        assert!(
            mixed.contains("With a reversal theorem about the model: 1."),
            "{mixed}"
        );
        assert!(
            mixed.contains("(none is stated for a redirection): 1."),
            "{mixed}"
        );
        assert!(
            mixed.contains(
                "Not reversible, with a theorem that the operation is not injective in the model: 1."
            ),
            "{mixed}"
        );
        assert!(!mixed.contains("no theorem stated"), "{mixed}");
        assert!(mixed.ends_with("Where a theorem is shown, the link from the model to this code is tested, not proved."), "{mixed}");

        // A change to a variable has no theorem, and the replay says so
        // rather than count it among the reversal theorems.
        let with_variables = replay_summary(&[
            Claim::Reversal,
            Claim::ReversalNotStated,
            Claim::ReversalNotStated,
            Claim::IrreversibleNotStated,
        ]);
        assert!(!with_variables.contains("Each has"), "{with_variables}");
        assert!(
            with_variables.contains("With a reversal theorem about the model: 1."),
            "{with_variables}"
        );
        assert!(
            with_variables
                .contains("Reversed from the shell's own record, with no theorem stated: 2."),
            "{with_variables}"
        );
        assert!(
            with_variables.contains("Not reversible, with no theorem stated: 1."),
            "{with_variables}"
        );

        // A replay of changes to variables alone claims no theorem at all.
        let only_variables = replay_summary(&[Claim::ReversalNotStated]);
        assert!(
            only_variables.starts_with("With a reversal theorem about the model: 0."),
            "{only_variables}"
        );
    }

    /// The note beside the theorem of one step says what the theorem is
    /// about, and says nothing where the theorem is a reversal theorem for
    /// the operation itself.
    #[test]
    fn test_replay_note_for_each_claim() {
        use crate::proof_refs::Claim;

        assert_eq!(replay_note(Claim::Reversal), "");
        assert!(replay_note(Claim::ReversalOfAWrite).contains("not for a redirection"));
        assert!(replay_note(Claim::ReversalNotStated).contains("its own record"));
        assert!(replay_note(Claim::Irreversible).contains("not injective in the model"));
        assert!(replay_note(Claim::Irreversible).contains("cannot be reversed"));
        assert!(replay_note(Claim::IrreversibleNotStated).contains("cannot be reversed"));
        assert!(!replay_note(Claim::IrreversibleNotStated).contains("injective"));
    }

    #[test]
    fn test_parse_chmod_octal_755() {
        let result = parse_chmod_mode("755", 0o100644).unwrap();
        assert_eq!(result & 0o7777, 0o755);
    }

    #[test]
    fn test_parse_chmod_octal_644() {
        let result = parse_chmod_mode("644", 0o100755).unwrap();
        assert_eq!(result & 0o7777, 0o644);
    }

    #[test]
    fn test_parse_chmod_symbolic_u_plus_x() {
        let result = parse_chmod_mode("u+x", 0o100644).unwrap();
        assert_eq!(result & 0o7777, 0o744);
    }

    #[test]
    fn test_parse_chmod_symbolic_go_minus_w() {
        let result = parse_chmod_mode("go-w", 0o100666).unwrap();
        assert_eq!(result & 0o7777, 0o644);
    }

    #[test]
    fn test_parse_chmod_symbolic_a_equals_r() {
        let result = parse_chmod_mode("a=r", 0o100777).unwrap();
        assert_eq!(result & 0o7777, 0o444);
    }

    #[test]
    fn test_parse_chmod_symbolic_plus_x() {
        let result = parse_chmod_mode("+x", 0o100644).unwrap();
        assert_eq!(result & 0o7777, 0o755);
    }

    #[test]
    fn test_parse_chmod_symbolic_comma_separated() {
        let result = parse_chmod_mode("u+x,go-w", 0o100666).unwrap();
        assert_eq!(result & 0o7777, 0o744);
    }

    #[test]
    fn test_parse_chmod_preserves_file_type_bits() {
        let result = parse_chmod_mode("755", 0o100644).unwrap();
        assert_eq!(result & 0o170000, 0o100000);
    }

    #[test]
    fn test_parse_chmod_invalid_mode() {
        assert!(parse_chmod_mode("xyz", 0o100644).is_err());
    }

    /// Undo records content it cannot read as `NotCaptured`, never as empty.
    /// (A directory in the file's place stands in for an unreadable file,
    /// which root cannot produce with permissions alone.)
    #[test]
    fn test_capture_redo_data_records_unreadable_content() {
        let temp = tempfile::TempDir::new().unwrap();
        let state = ShellState::new(temp.path().to_str().unwrap()).unwrap();
        fs::create_dir(temp.path().join("f")).unwrap();

        for op_type in [OperationType::CreateFile, OperationType::FileTruncated] {
            let op = Operation::new(op_type, "f".to_string(), None);
            assert!(
                matches!(
                    capture_redo_data(&state, &op),
                    Some(RedoData::NotCaptured(_))
                ),
                "{op_type}"
            );
        }

        let appended = Operation::new(OperationType::FileAppended, "f".to_string(), None)
            .with_undo_data(0u64.to_le_bytes().to_vec());
        assert!(matches!(
            capture_redo_data(&state, &appended),
            Some(RedoData::NotCaptured(_))
        ));
    }

    /// `replace_through` and `append_through` take an open file, so what they
    /// read, measure and change is that file, whatever the path names by
    /// then. Here another file is renamed over the path after the open.
    #[test]
    fn test_redo_writes_go_to_the_file_that_was_opened() {
        let temp = tempfile::TempDir::new().unwrap();
        let path = temp.path().join("f");
        let other = temp.path().join("other");

        fs::write(&path, b"opened").unwrap();
        let mut file = fs::OpenOptions::new()
            .read(true)
            .write(true)
            .open(&path)
            .unwrap();
        fs::write(&other, b"renamed over the path").unwrap();
        fs::rename(&other, &path).unwrap();
        let original = replace_through(&mut file, b"new").ok().unwrap();
        assert_eq!(original, b"opened");
        assert_eq!(fs::read(&path).unwrap(), b"renamed over the path");

        fs::write(&path, b"12345").unwrap();
        let mut file = fs::OpenOptions::new().append(true).open(&path).unwrap();
        fs::write(&other, b"renamed over the path").unwrap();
        fs::rename(&other, &path).unwrap();
        let original_size = append_through(&mut file, b"678").ok().unwrap();
        assert_eq!(original_size, 5);
        assert_eq!(fs::read(&path).unwrap(), b"renamed over the path");
    }

    /// Without a rename in the way: the content and size returned are the
    /// ones before the write, and the file holds the new content.
    #[test]
    fn test_replace_through_and_append_through() {
        let temp = tempfile::TempDir::new().unwrap();
        let path = temp.path().join("f");

        fs::write(&path, b"a longer original").unwrap();
        let mut file = fs::OpenOptions::new()
            .read(true)
            .write(true)
            .open(&path)
            .unwrap();
        assert_eq!(
            replace_through(&mut file, b"short").ok().unwrap(),
            b"a longer original"
        );
        assert_eq!(fs::read(&path).unwrap(), b"short");
        // A second call on the same handle starts from the beginning again.
        assert_eq!(replace_through(&mut file, b"").ok().unwrap(), b"short");
        assert_eq!(fs::read(&path).unwrap(), b"");

        fs::write(&path, b"12345").unwrap();
        let mut file = fs::OpenOptions::new().append(true).open(&path).unwrap();
        assert_eq!(append_through(&mut file, b"678").ok().unwrap(), 5);
        assert_eq!(fs::read(&path).unwrap(), b"12345678");
    }

    /// A failed append is cut off only when no one else wrote to the file.
    #[test]
    fn test_cut_back_if_unchanged() {
        let temp = tempfile::TempDir::new().unwrap();
        let path = temp.path().join("f");

        // Only this call's 3 bytes after the original 5: cut back.
        fs::write(&path, b"12345abc").unwrap();
        let file = fs::OpenOptions::new().append(true).open(&path).unwrap();
        cut_back_if_unchanged(&file, 5, 3).unwrap();
        assert_eq!(fs::read(&path).unwrap(), b"12345");

        // Another writer added bytes too: nothing is removed.
        fs::write(&path, b"12345abcOTHER").unwrap();
        let file = fs::OpenOptions::new().append(true).open(&path).unwrap();
        let err = cut_back_if_unchanged(&file, 5, 3).unwrap_err();
        assert!(err.to_string().contains("left in place"), "{err}");
        assert_eq!(fs::read(&path).unwrap(), b"12345abcOTHER");
    }

    #[test]
    fn test_read_within_limit() {
        let read = |bytes: &[u8], limit| read_within_limit(bytes, limit).unwrap();
        assert_eq!(read(b"abcd", Some(4)), Some(b"abcd".to_vec()));
        assert_eq!(read(b"abcde", Some(4)), None);
        assert_eq!(read(b"", Some(4)), Some(Vec::new()));
        assert_eq!(read(b"abcde", None), Some(b"abcde".to_vec()));
        assert_eq!(read(b"a", Some(u64::MAX)), Some(b"a".to_vec()));
        // A stream with no end stops at the limit instead of filling memory.
        assert_eq!(
            read_within_limit(std::io::repeat(0), Some(16)).unwrap(),
            None
        );
    }

    /// Undo keeps only regular files for redo, and finds out without reading.
    /// A FIFO beneath the root is refused at once instead of being waited on
    /// for a writer. A link that leads out of the root, here to `/dev/zero`
    /// (a device that reports no size and never ends), is refused by the
    /// containment, so the device is never opened. The bound on the read
    /// itself is tested on an endless stream in `test_read_within_limit`.
    #[cfg(target_os = "linux")]
    #[test]
    fn test_capture_redo_data_refuses_what_is_not_a_regular_file() {
        use std::sync::mpsc::RecvTimeoutError;

        let temp = tempfile::TempDir::new().unwrap();
        nix::unistd::mkfifo(&temp.path().join("p"), nix::sys::stat::Mode::S_IRWXU).unwrap();
        std::os::unix::fs::symlink("/dev/zero", temp.path().join("z")).unwrap();
        let root = temp.path().to_str().unwrap().to_string();

        // On a thread of its own, so that an open which waits on the FIFO
        // fails the test instead of hanging the suite.
        let (done, finished) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            let state = ShellState::new(&root).unwrap();
            let mut captured = Vec::new();
            for path in ["p", "z"] {
                for op in [
                    Operation::new(OperationType::CreateFile, path.to_string(), None),
                    Operation::new(OperationType::FileTruncated, path.to_string(), None),
                    Operation::new(OperationType::FileAppended, path.to_string(), None)
                        .with_undo_data(8u64.to_le_bytes().to_vec()),
                ] {
                    let data = capture_redo_data(&state, &op);
                    captured.push((path, op.op_type.to_string(), data));
                }
            }
            let _ = done.send(captured);
        });
        let captured = match finished.recv_timeout(std::time::Duration::from_secs(10)) {
            Ok(captured) => captured,
            Err(RecvTimeoutError::Timeout) => panic!("capturing for redo waited on the FIFO"),
            Err(RecvTimeoutError::Disconnected) => panic!("the capturing thread failed"),
        };

        for (path, op, data) in captured {
            let refusal = if path == "p" {
                "not a regular file"
            } else {
                "a path led outside of the filesystem"
            };
            match data {
                Some(RedoData::NotCaptured(reason)) => {
                    assert!(reason.contains(refusal), "{path} {op}: {reason}")
                }
                other => panic!("{path} {op}: {other:?}"),
            }
        }
    }

    #[test]
    fn test_parse_redo_capture_limit() {
        // Unset or unreadable: the default.
        assert_eq!(
            parse_redo_capture_limit(None),
            Some(DEFAULT_REDO_CAPTURE_LIMIT)
        );
        assert_eq!(
            parse_redo_capture_limit(Some("lots")),
            Some(DEFAULT_REDO_CAPTURE_LIMIT)
        );
        assert_eq!(
            parse_redo_capture_limit(Some("-1")),
            Some(DEFAULT_REDO_CAPTURE_LIMIT)
        );
        // Zero: no limit.
        assert_eq!(parse_redo_capture_limit(Some("0")), None);
        // A number of bytes, surrounding whitespace ignored.
        assert_eq!(parse_redo_capture_limit(Some("4096")), Some(4096));
        assert_eq!(parse_redo_capture_limit(Some(" 1 \n")), Some(1));
    }

    #[test]
    fn test_chmod_undo_data_roundtrip() {
        let mode: u32 = 0o100755;
        let bytes = mode.to_le_bytes().to_vec();
        let restored = u32::from_le_bytes(bytes[..4].try_into().unwrap());
        assert_eq!(mode, restored);
    }

    #[cfg(unix)]
    #[test]
    fn test_parse_chown_user_only() {
        let (uid, gid) = parse_chown_spec("1000", 500, 500).unwrap();
        assert_eq!(uid, 1000);
        assert_eq!(gid, 500);
    }

    #[cfg(unix)]
    #[test]
    fn test_parse_chown_user_colon_group() {
        let (uid, gid) = parse_chown_spec("1000:1001", 500, 500).unwrap();
        assert_eq!(uid, 1000);
        assert_eq!(gid, 1001);
    }

    #[cfg(unix)]
    #[test]
    fn test_parse_chown_colon_group_only() {
        let (uid, gid) = parse_chown_spec(":1001", 500, 500).unwrap();
        assert_eq!(uid, 500);
        assert_eq!(gid, 1001);
    }

    #[cfg(unix)]
    #[test]
    fn test_chown_undo_data_roundtrip() {
        let uid: u32 = 1000;
        let gid: u32 = 1001;
        let data = format!("{}:{}", uid, gid);
        let parts: Vec<&str> = data.splitn(2, ':').collect();
        assert_eq!(parts[0].parse::<u32>().unwrap(), 1000);
        assert_eq!(parts[1].parse::<u32>().unwrap(), 1001);
    }

    // ── P8: Wow-factor feature tests ──────────────────────────────────

    #[test]
    fn test_checkpoint_save_and_list() {
        let tmp = tempfile::tempdir().unwrap();
        let mut state = ShellState::new(tmp.path().to_str().unwrap()).unwrap();

        assert!(state.checkpoints.is_empty());

        checkpoint(&mut state, "clean").unwrap();
        assert_eq!(state.checkpoints.len(), 1);
        assert!(state.checkpoints.contains_key("clean"));

        let (idx, _ts) = state.checkpoints["clean"];
        assert_eq!(idx, 0);
    }

    #[test]
    fn test_checkpoint_after_operations() {
        let tmp = tempfile::tempdir().unwrap();
        let mut state = ShellState::new(tmp.path().to_str().unwrap()).unwrap();

        mkdir(&mut state, "testdir", false).unwrap();
        assert_eq!(state.history.len(), 1);

        checkpoint(&mut state, "after-mkdir").unwrap();
        let (idx, _) = state.checkpoints["after-mkdir"];
        assert_eq!(idx, 1);
    }

    #[test]
    fn test_checkpoint_overwrite() {
        let tmp = tempfile::tempdir().unwrap();
        let mut state = ShellState::new(tmp.path().to_str().unwrap()).unwrap();

        checkpoint(&mut state, "snap").unwrap();
        let (idx1, _) = state.checkpoints["snap"];

        mkdir(&mut state, "dir1", false).unwrap();

        checkpoint(&mut state, "snap").unwrap();
        let (idx2, _) = state.checkpoints["snap"];

        assert!(idx2 > idx1);
        assert_eq!(state.checkpoints.len(), 1);
    }

    #[test]
    fn test_restore_to_checkpoint() {
        let tmp = tempfile::tempdir().unwrap();
        let mut state = ShellState::new(tmp.path().to_str().unwrap()).unwrap();

        checkpoint(&mut state, "start").unwrap();

        mkdir(&mut state, "dir1", false).unwrap();
        mkdir(&mut state, "dir2", false).unwrap();
        assert_eq!(state.history.len(), 2);
        assert!(tmp.path().join("dir1").exists());
        assert!(tmp.path().join("dir2").exists());

        restore(&mut state, "start").unwrap();
        assert!(!tmp.path().join("dir1").exists());
        assert!(!tmp.path().join("dir2").exists());
    }

    #[test]
    fn test_restore_nonexistent_checkpoint() {
        let tmp = tempfile::tempdir().unwrap();
        let mut state = ShellState::new(tmp.path().to_str().unwrap()).unwrap();
        let result = restore(&mut state, "nope");
        assert!(result.is_err());
    }

    #[test]
    fn test_restore_already_at_checkpoint() {
        let tmp = tempfile::tempdir().unwrap();
        let mut state = ShellState::new(tmp.path().to_str().unwrap()).unwrap();
        checkpoint(&mut state, "here").unwrap();
        restore(&mut state, "here").unwrap();
    }

    #[test]
    fn test_diff_state_empty() {
        let tmp = tempfile::tempdir().unwrap();
        let state = ShellState::new(tmp.path().to_str().unwrap()).unwrap();
        diff_state(&state, 0).unwrap();
    }

    #[test]
    fn test_diff_state_with_ops() {
        let tmp = tempfile::tempdir().unwrap();
        let mut state = ShellState::new(tmp.path().to_str().unwrap()).unwrap();

        mkdir(&mut state, "d1", false).unwrap();
        assert_eq!(state.history.len(), 1);

        diff_state(&state, 0).unwrap();
    }

    #[test]
    fn test_replay_empty_range() {
        let tmp = tempfile::tempdir().unwrap();
        let state = ShellState::new(tmp.path().to_str().unwrap()).unwrap();
        replay(&state, 5, 5).unwrap();
        replay(&state, 10, 5).unwrap();
    }

    #[test]
    fn test_replay_with_operations() {
        let tmp = tempfile::tempdir().unwrap();
        let mut state = ShellState::new(tmp.path().to_str().unwrap()).unwrap();

        mkdir(&mut state, "r1", false).unwrap();
        mkdir(&mut state, "r2", false).unwrap();

        replay(&state, 0, 2).unwrap();
    }

    #[test]
    fn test_replay_clamps_end() {
        let tmp = tempfile::tempdir().unwrap();
        let mut state = ShellState::new(tmp.path().to_str().unwrap()).unwrap();

        mkdir(&mut state, "clamp", false).unwrap();

        replay(&state, 0, 999).unwrap();
    }

    #[test]
    fn test_explain_mkdir() {
        let tmp = tempfile::tempdir().unwrap();
        let state = ShellState::new(tmp.path().to_str().unwrap()).unwrap();
        let cmd = crate::parser::Command::Mkdir {
            path: "newdir".to_string(),
            redirects: vec![],
        };
        explain_command(&cmd, &state).unwrap();
    }

    #[test]
    fn test_explain_external_command() {
        let tmp = tempfile::tempdir().unwrap();
        let state = ShellState::new(tmp.path().to_str().unwrap()).unwrap();
        let cmd = crate::parser::Command::External {
            program: "git".to_string(),
            args: vec!["status".into()],
            redirects: vec![],
            background: false,
        };
        explain_command(&cmd, &state).unwrap();
    }
}
