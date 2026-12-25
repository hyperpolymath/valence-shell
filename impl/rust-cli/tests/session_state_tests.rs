// SPDX-License-Identifier: MPL-2.0
#![cfg(unix)]

use anyhow::Context;
use std::fs;
use std::os::unix::fs::{FileTypeExt, MetadataExt, PermissionsExt};
use std::path::Path;
use std::process::{Command, Output};
use vsh::commands;
use vsh::commands::secure_deletion::obliterate_path;
use vsh::session_state::SessionState;
use vsh::state::ShellState;

fn open(root: &Path) -> anyhow::Result<ShellState> {
    ShellState::new(root.to_str().context("test path is not UTF-8")?)
}

#[test]
fn an_exclusive_root_lock_is_held_until_the_session_is_dropped() -> anyhow::Result<()> {
    let root = tempfile::tempdir()?;
    let first = open(root.path())?;
    let error = open(root.path())
        .err()
        .context("a second shell must be refused")?;
    assert!(error.to_string().contains("locked"), "{error:#}");
    let directory = SessionState::directory_for(root.path())?;
    assert!(
        !directory.join("lock").exists(),
        "contention must not select the fallback lock"
    );
    drop(first);
    assert!(open(root.path()).is_ok());
    Ok(())
}

#[test]
fn journal_and_audit_are_private_and_outside_the_command_root() -> anyhow::Result<()> {
    let root = tempfile::tempdir()?;
    let mut state = open(root.path())?;
    commands::touch(&mut state, "f", false)?;
    obliterate_path(&mut state, "f", false, true)?;
    let directory = SessionState::directory_for(root.path())?;
    assert_eq!(fs::metadata(&directory)?.mode() & 0o777, 0o700);
    for name in [".vsh_state.journal", ".vsh-audit.log"] {
        assert!(directory.join(name).is_file());
        assert!(!root.path().join(name).exists());
        assert_eq!(fs::metadata(directory.join(name))?.mode() & 0o777, 0o600);
    }
    Ok(())
}

#[test]
fn hard_link_aliases_of_private_history_cannot_be_mutated() -> anyhow::Result<()> {
    let bootstrap_root = tempfile::tempdir()?;
    let bootstrap = open(bootstrap_root.path())?;
    let directory = SessionState::directory_for(bootstrap_root.path())?;
    let state_base = directory
        .parent()
        .and_then(Path::parent)
        .context("state base missing")?;
    // Keep both names on the same filesystem, even when TMPDIR is tmpfs.
    let root = tempfile::tempdir_in(state_base)?;
    drop(bootstrap);
    let mut state = open(root.path())?;
    commands::touch(&mut state, "f", false)?;
    let journal = SessionState::directory_for(root.path())?.join(".vsh_state.journal");
    fs::hard_link(&journal, root.path().join("alias"))?;
    let before = fs::read(&journal)?;
    let error = commands::rm(&mut state, "alias", false)
        .err()
        .context("private alias must be refused")?;
    assert!(error.to_string().contains("hard-link alias"), "{error:#}");
    assert!(root.path().join("alias").is_file());
    assert_eq!(fs::read(&journal)?, before);
    std::os::unix::fs::symlink("alias", root.path().join("indirect"))?;
    assert!(commands::rm(&mut state, "indirect", false).is_err());
    assert_eq!(fs::read(&journal)?, before);
    Ok(())
}

#[test]
fn replacing_a_root_does_not_replay_another_directorys_history() -> anyhow::Result<()> {
    let parent = tempfile::tempdir()?;
    let root = parent.path().join("root");
    fs::create_dir(&root)?;
    let mut state = open(&root)?;
    commands::touch(&mut state, "f", false)?;
    drop(state);
    fs::rename(&root, parent.path().join("previous-root"))?;
    fs::create_dir(&root)?;
    let error = open(&root).err().context("root identity must be checked")?;
    assert!(error.to_string().contains("identity changed"), "{error:#}");
    assert!(!root.join("f").exists());
    Ok(())
}

fn shell(root: &Path, state_home: &Path, script: &str) -> anyhow::Result<Output> {
    Command::new(env!("CARGO_BIN_EXE_vsh"))
        .arg("-r")
        .arg(root)
        .arg("-c")
        .arg(script)
        .env("XDG_STATE_HOME", state_home)
        .output()
        .map_err(Into::into)
}

#[test]
fn another_process_cannot_evade_the_root_lock_with_a_different_state_home() -> anyhow::Result<()> {
    let root = tempfile::tempdir()?;
    let other_state_home = tempfile::tempdir()?;
    let first = open(root.path())?;
    let blocked = shell(root.path(), other_state_home.path(), "touch blocked")?;
    assert!(!blocked.status.success());
    assert!(String::from_utf8_lossy(&blocked.stderr).contains("locked"));
    assert!(!root.path().join("blocked").exists());
    drop(first);
    let admitted = shell(root.path(), other_state_home.path(), "touch admitted")?;
    assert!(
        admitted.status.success(),
        "{}",
        String::from_utf8_lossy(&admitted.stderr)
    );
    assert!(root.path().join("admitted").is_file());
    Ok(())
}

#[test]
fn the_shell_refuses_to_change_state_contents_ancestors_and_aliases() -> anyhow::Result<()> {
    use sha2::{Digest, Sha256};
    let root = tempfile::tempdir()?;
    let root_path = fs::canonicalize(root.path())?;
    let state_home = root_path.join("state");
    assert!(shell(&root_path, &state_home, "touch normal")?
        .status
        .success());
    let hash = hex::encode(Sha256::digest(root_path.as_os_str().as_encoded_bytes()));
    let relative = format!("state/valence-shell/{hash}");
    let journal = root_path.join(&relative).join(".vsh_state.journal");
    let bytes = fs::read(&journal)?;
    std::os::unix::fs::symlink(&relative, root_path.join("alias"))?;
    for script in [
        format!("echo changed > {relative}/.vsh_state.journal"),
        "echo changed > alias/.vsh_state.journal".to_string(),
        "mv state moved".to_string(),
        "chmod 777 state".to_string(),
        "obliterate state --force".to_string(),
    ] {
        let output = shell(&root_path, &state_home, &script)?;
        assert!(!output.status.success(), "{script}");
        assert_eq!(fs::read(&journal)?, bytes, "{script}");
        assert!(!root_path.join("moved").exists());
    }
    Ok(())
}

#[test]
fn complete_recovery_copies_are_scrubbed_only_for_the_recorded_path() -> anyhow::Result<()> {
    let root = tempfile::tempdir()?;
    let mut state = open(root.path())?;
    fs::write(root.path().join("other"), b"OTHER-CONTENT")?;
    commands::rm(&mut state, "other", false)?;
    let directory = SessionState::directory_for(root.path())?;
    let journal = directory.join(".vsh_state.journal");
    let unrelated = fs::read(&journal)?;
    let unrelated_path = directory.join(".vsh_state.journal.rejected.unrelated");
    fs::write(&unrelated_path, &unrelated)?;
    fs::set_permissions(&unrelated_path, fs::Permissions::from_mode(0o600))?;
    fs::write(root.path().join("f"), b"PRIVATE-CONTENT")?;
    commands::rm(&mut state, "f", false)?;
    commands::undo(&mut state, 1, false)?;
    let contents = fs::read(&journal)?;
    let copies = [
        ".vsh_state.journal.rejected.complete",
        ".vsh_state.journal.1234.abcd.tmp",
    ];
    for name in copies {
        fs::write(directory.join(name), &contents)?;
        fs::set_permissions(directory.join(name), fs::Permissions::from_mode(0o600))?;
    }
    obliterate_path(&mut state, "f", false, true)?;
    let secret = serde_json::to_string(b"PRIVATE-CONTENT".as_slice())?;
    let other = serde_json::to_string(b"OTHER-CONTENT".as_slice())?;
    for name in copies {
        let bytes = fs::read(directory.join(name))?;
        let decoded = vsh::journal::decode(&bytes);
        assert_eq!(decoded.accepted, bytes.len());
        let text = decoded
            .records
            .iter()
            .map(|p| std::str::from_utf8(p))
            .collect::<Result<Vec<_>, _>>()?
            .join("");
        assert!(!text.contains(&secret));
        assert!(text.contains(&other));
    }
    assert_eq!(fs::read(unrelated_path)?, unrelated);
    Ok(())
}

#[test]
fn an_incomplete_recovery_copy_stops_destruction() -> anyhow::Result<()> {
    let root = tempfile::tempdir()?;
    let mut state = open(root.path())?;
    fs::write(root.path().join("f"), b"CONTENTS")?;
    let directory = SessionState::directory_for(root.path())?;
    let copy = directory.join(".vsh_state.journal.rejected.partial");
    fs::write(&copy, b"incomplete evidence")?;
    fs::set_permissions(&copy, fs::Permissions::from_mode(0o600))?;
    assert!(obliterate_path(&mut state, "f", false, true).is_err());
    assert_eq!(fs::read(root.path().join("f"))?, b"CONTENTS");
    assert_eq!(fs::read(copy)?, b"incomplete evidence");
    Ok(())
}

#[test]
fn undo_refuses_a_protected_path_loaded_from_history() -> anyhow::Result<()> {
    use sha2::{Digest, Sha256};
    let root = tempfile::tempdir()?;
    let root_path = fs::canonicalize(root.path())?;
    let state_home = root_path.join("state");
    assert!(shell(&root_path, &state_home, "touch normal")?
        .status
        .success());
    let hash = hex::encode(Sha256::digest(root_path.as_os_str().as_encoded_bytes()));
    let relative = format!("state/valence-shell/{hash}/.vsh_state.journal");
    let journal = root_path.join(&relative);
    let bytes = fs::read(&journal)?;
    let decoded = vsh::journal::decode(&bytes);
    let mut event: serde_json::Value = serde_json::from_slice(
        decoded
            .records
            .first()
            .context("initial record is missing")?,
    )?;
    event["Recorded"]["op"]["path"] = serde_json::Value::String(relative);
    let poisoned = vsh::journal::frame(&serde_json::to_vec(&event)?)?;
    fs::write(&journal, &poisoned)?;
    let output = shell(&root_path, &state_home, "undo")?;
    assert!(!output.status.success());
    assert!(String::from_utf8_lossy(&output.stderr).contains("protected"));
    assert_eq!(fs::read(journal)?, poisoned);
    Ok(())
}

#[test]
fn redo_refuses_the_private_journal_and_keeps_the_pending_entry() -> anyhow::Result<()> {
    const CHILD: &str = "VSH_STATE_PROTECTION_TEST_ROOT";
    if let Some(root) = std::env::var_os(CHILD) {
        let root = std::path::PathBuf::from(root);
        let mut state = open(&root)?;
        commands::touch(&mut state, "normal", false)?;
        let journal = SessionState::directory_for(&root)?.join(".vsh_state.journal");
        let relative = journal
            .strip_prefix(&root)?
            .to_str()
            .context("test path is not UTF-8")?;
        let operation = vsh::state::Operation::new(
            vsh::state::OperationType::DeleteFile,
            relative.to_owned(),
            None,
        );
        let id = operation.id;
        state.redo_stack.push_front(operation);
        let bytes = fs::read(&journal)?;
        let error = commands::redo(&mut state, 1, false)
            .err()
            .context("operation unexpectedly succeeded")?;
        assert!(error.to_string().contains("protected"), "{error:#}");
        assert_eq!(
            state.redo_stack.front().context("redo entry missing")?.id,
            id
        );
        assert_eq!(fs::read(journal)?, bytes);
        return Ok(());
    }
    let root = tempfile::tempdir()?;
    let root_path = fs::canonicalize(root.path())?;
    let result = Command::new(std::env::current_exe()?)
        .args([
            "--exact",
            "redo_refuses_the_private_journal_and_keeps_the_pending_entry",
            "--nocapture",
        ])
        .env(CHILD, &root_path)
        .env("XDG_STATE_HOME", root_path.join("state"))
        .output()?;
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    Ok(())
}

/// A FIFO, socket or device reached without a link is not shell state: it
/// cannot be the state directory or one of its ancestors (those are
/// directories), nor a hard-link alias of a private file (those are regular
/// files, and an inode keeps its type). The check finds this out with
/// `fstatat`, which opens nothing, so a FIFO is moved, and moved back by
/// undo, without anything waiting for a writer.
#[test]
fn a_special_file_reached_without_a_link_is_not_protected() -> anyhow::Result<()> {
    let root = tempfile::tempdir()?;
    let mut state = open(root.path())?;
    nix::unistd::mkfifo(&root.path().join("p"), nix::sys::stat::Mode::S_IRWXU)?;

    commands::mv(&mut state, "p", "q", false)?;
    assert!(fs::symlink_metadata(root.path().join("q"))?
        .file_type()
        .is_fifo());
    commands::undo(&mut state, 1, false)?;
    assert!(fs::symlink_metadata(root.path().join("p"))?
        .file_type()
        .is_fifo());
    Ok(())
}

/// The other side of that rule: where a link has to be resolved, the check
/// still refuses a special file, because resolving the link can open the
/// final entry, and an open of a FIFO can wait for a writer.
#[test]
fn a_special_file_reached_through_a_link_is_still_refused() -> anyhow::Result<()> {
    let root = tempfile::tempdir()?;
    let mut state = open(root.path())?;
    nix::unistd::mkfifo(&root.path().join("p"), nix::sys::stat::Mode::S_IRWXU)?;
    std::os::unix::fs::symlink("p", root.path().join("l"))?;

    let error = commands::mv(&mut state, "l", "m", false)
        .err()
        .context("the move through a link to a FIFO must be refused")?;
    assert!(format!("{error:#}").contains("non-regular"), "{error:#}");
    assert!(fs::symlink_metadata(root.path().join("l"))?
        .file_type()
        .is_symlink());
    assert!(state.history.is_empty(), "nothing was recorded");
    Ok(())
}
