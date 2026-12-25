// SPDX-License-Identifier: MPL-2.0
//! Transaction rollback: what it reverses, what it marks, and when it
//! refuses.
//!
//! The rules under test (owner rulings 2026-11-17, route plan section 14):
//!
//! * Rollback marks each operation it reverses as undone, so a later `undo`
//!   does not try to reverse it again, and `redo` can bring it back.
//! * Before reversing anything, rollback checks every operation's record.
//!   If one cannot be reversed, the rollback is refused and nothing changes.
//! * If a reversal fails on the disk, the transaction stays open, and the
//!   rollback can be run again.

mod fixtures;

use fixtures::tempfile::TempDir;
use std::fs;
use uuid::Uuid;
use vsh::commands;
use vsh::journal::SimStorage;
use vsh::state::{Operation, OperationType, ShellState};

fn open(root: &TempDir) -> ShellState {
    ShellState::new(root.path().to_str().unwrap()).unwrap()
}

fn live(state: &ShellState) -> Vec<Uuid> {
    state
        .history
        .iter()
        .filter(|op| !op.undone)
        .map(|op| op.id)
        .collect()
}

#[test]
fn rollback_reverses_and_marks_every_operation() {
    let root = TempDir::new().unwrap();
    let mut state = open(&root);
    commands::touch(&mut state, "kept", false).unwrap();
    let kept = state.history[0].id;

    commands::begin_transaction(&mut state, "t").unwrap();
    let txn = state.active_transaction.as_ref().unwrap().id;
    commands::mkdir(&mut state, "dir", false).unwrap();
    commands::touch(&mut state, "dir/file", false).unwrap();
    commands::rollback_transaction(&mut state).unwrap();

    assert!(!root.path().join("dir").exists());
    assert!(root.path().join("kept").exists());
    assert!(state.active_transaction.is_none());
    assert_eq!(live(&state), vec![kept]);
    for op in &state.history[1..] {
        assert_eq!(op.undone_by, Some(txn));
    }

    // The reported bug: `undo` used to pick the rolled-back `touch` and fail
    // with "No such file or directory". It now undoes the operation before
    // the transaction.
    commands::undo(&mut state, 1, false).unwrap();
    assert!(!root.path().join("kept").exists());

    // The same after a restart.
    drop(state);
    let reloaded = open(&root);
    assert!(reloaded.active_transaction.is_none());
    assert!(live(&reloaded).is_empty());
}

#[test]
fn redo_brings_rolled_back_operations_back_in_order() {
    let root = TempDir::new().unwrap();
    let mut state = open(&root);
    commands::begin_transaction(&mut state, "t").unwrap();
    commands::mkdir(&mut state, "dir", false).unwrap();
    commands::touch(&mut state, "dir/file", false).unwrap();
    commands::rollback_transaction(&mut state).unwrap();
    assert!(!root.path().join("dir").exists());

    commands::redo(&mut state, 1, false).unwrap();
    assert!(root.path().join("dir").is_dir());
    assert!(!root.path().join("dir/file").exists());
    commands::redo(&mut state, 1, false).unwrap();
    assert!(root.path().join("dir/file").is_file());
}

#[test]
fn rollback_is_refused_whole_when_an_operation_has_no_inverse() {
    let root = TempDir::new().unwrap();
    let mut state = open(&root);
    commands::begin_transaction(&mut state, "t").unwrap();
    commands::touch(&mut state, "a", false).unwrap();
    // An irreversible operation inside the transaction.
    state
        .record_operation(Operation::new(
            OperationType::Obliterate,
            "gone".to_string(),
            None,
        ))
        .unwrap();
    commands::touch(&mut state, "b", false).unwrap();
    let before = live(&state);

    let refused = commands::rollback_transaction(&mut state).unwrap_err();
    assert!(refused.to_string().contains("refused"), "{refused}");

    // Nothing was reversed, nothing was marked, and the transaction is open.
    assert!(root.path().join("a").exists());
    assert!(root.path().join("b").exists());
    assert_eq!(live(&state), before);
    assert!(state.active_transaction.is_some());

    // Commit is the way out.
    commands::commit_transaction(&mut state).unwrap();
    assert!(state.active_transaction.is_none());
    assert_eq!(live(&state), before);
}

#[test]
fn rollback_is_refused_when_undo_data_is_missing() {
    let root = TempDir::new().unwrap();
    let mut state = open(&root);
    commands::begin_transaction(&mut state, "t").unwrap();
    commands::touch(&mut state, "a", false).unwrap();
    // A chmod record without the previous mode cannot be reversed. Before
    // the check, this record made rollback panic on a short slice.
    state
        .record_operation(
            Operation::new(OperationType::Chmod, "a".to_string(), None).with_undo_data(vec![1, 2]),
        )
        .unwrap();

    assert!(commands::rollback_transaction(&mut state).is_err());
    assert!(root.path().join("a").exists());
    assert!(state.active_transaction.is_some());
}

#[test]
fn a_reversal_that_fails_on_disk_leaves_the_transaction_open_to_retry() {
    let root = TempDir::new().unwrap();
    let mut state = open(&root);
    commands::begin_transaction(&mut state, "t").unwrap();
    commands::touch(&mut state, "a", false).unwrap();
    commands::touch(&mut state, "b", false).unwrap();
    let (a, b) = (state.history[0].id, state.history[1].id);

    // Something outside the shell removes `a`, so its reversal will fail.
    fs::remove_file(root.path().join("a")).unwrap();
    assert!(commands::rollback_transaction(&mut state).is_err());

    // `b` was reversed and is marked; `a` is still live; the transaction
    // is still open.
    assert!(!root.path().join("b").exists());
    assert_eq!(live(&state), vec![a]);
    assert!(state.history.iter().any(|op| op.id == b && op.undone));
    assert!(state.active_transaction.is_some());

    // The same after a restart: the rollback is resumable.
    drop(state);
    let mut state = open(&root);
    assert!(state.active_transaction.is_some());
    assert_eq!(live(&state), vec![a]);

    // Once the cause is fixed, a second rollback finishes the job without
    // touching `b` again.
    fs::write(root.path().join("a"), b"").unwrap();
    commands::rollback_transaction(&mut state).unwrap();
    assert!(!root.path().join("a").exists());
    assert!(state.active_transaction.is_none());
    assert!(live(&state).is_empty());
}

/// After a failed reversal, rollback stops. Older operations may depend on
/// the one that failed, so they are not reversed out of order.
#[test]
fn rollback_stops_at_the_first_failed_reversal() {
    let root = TempDir::new().unwrap();
    let mut state = open(&root);
    commands::begin_transaction(&mut state, "t").unwrap();
    commands::touch(&mut state, "older", false).unwrap();
    commands::touch(&mut state, "newer", false).unwrap();
    let older = state.history[0].id;

    // The newest operation is reversed first, and its reversal will fail.
    fs::remove_file(root.path().join("newer")).unwrap();
    assert!(commands::rollback_transaction(&mut state).is_err());

    // The older operation was not touched.
    assert!(root.path().join("older").exists());
    assert!(live(&state).contains(&older));
    assert!(state.active_transaction.is_some());
}

/// The history size limit does not drop the operations of an open
/// transaction: rollback has to reverse every one of them. Before, a
/// transaction longer than the limit could not be rolled back at all.
#[test]
fn an_open_transaction_keeps_its_operations_past_the_history_limit() {
    let root = TempDir::new().unwrap();
    let mut state = open(&root);
    state.max_history_size = Some(1);
    commands::touch(&mut state, "before", false).unwrap();
    commands::begin_transaction(&mut state, "t").unwrap();
    commands::touch(&mut state, "a", false).unwrap();
    commands::touch(&mut state, "b", false).unwrap();
    commands::touch(&mut state, "c", false).unwrap();
    assert_eq!(
        state.history.len(),
        3,
        "the operation before the transaction was dropped; its own were kept"
    );

    commands::rollback_transaction(&mut state).unwrap();
    for name in ["a", "b", "c"] {
        assert!(!root.path().join(name).exists(), "{name} was reversed");
    }
    assert!(root.path().join("before").exists());
    assert!(state.active_transaction.is_none());

    // With the transaction closed, the next operation brings the history
    // back under the limit, and a restart agrees with that.
    commands::touch(&mut state, "after", false).unwrap();
    assert_eq!(state.history.len(), 1);
    let expected = state.history[0].id;
    drop(state);
    let reloaded = open(&root);
    assert_eq!(reloaded.history.len(), 1);
    assert_eq!(reloaded.history[0].id, expected);
}

/// The same after a restart: the kept operations are in the journal, and the
/// reloaded transaction can still be rolled back.
#[test]
fn a_transaction_longer_than_the_limit_can_be_rolled_back_after_a_restart() {
    let root = TempDir::new().unwrap();
    {
        let mut state = open(&root);
        state.max_history_size = Some(2);
        commands::begin_transaction(&mut state, "t").unwrap();
        for name in ["a", "b", "c", "d"] {
            commands::touch(&mut state, name, false).unwrap();
        }
        assert_eq!(state.history.len(), 4);
    }

    let mut state = open(&root);
    state.max_history_size = Some(2);
    assert_eq!(state.history.len(), 4);
    assert_eq!(
        state.active_transaction.as_ref().unwrap().operations.len(),
        4
    );
    commands::rollback_transaction(&mut state).unwrap();
    for name in ["a", "b", "c", "d"] {
        assert!(!root.path().join(name).exists(), "{name} was reversed");
    }
    assert!(state.active_transaction.is_none());
}

/// An operation undone inside the transaction needs no reversal, so it never
/// stands in the way of a rollback, whatever the history limit is.
#[test]
fn an_operation_undone_inside_a_transaction_does_not_block_its_rollback() {
    let root = TempDir::new().unwrap();
    let mut state = open(&root);
    state.max_history_size = Some(2);
    commands::begin_transaction(&mut state, "t").unwrap();
    commands::touch(&mut state, "a", false).unwrap();
    commands::undo(&mut state, 1, false).unwrap();
    commands::touch(&mut state, "b", false).unwrap();
    commands::touch(&mut state, "c", false).unwrap();

    commands::rollback_transaction(&mut state).unwrap();
    for name in ["a", "b", "c"] {
        assert!(!root.path().join(name).exists(), "{name} is gone");
    }
    assert!(state.active_transaction.is_none());
}

/// A saved state from somewhere else may still lack an operation of its open
/// transaction. What is left cannot stand for the whole transaction, so
/// rollback is refused and nothing is changed.
#[test]
fn rollback_is_refused_when_an_operation_of_the_transaction_is_missing() {
    let root = TempDir::new().unwrap();
    let mut state = open(&root);
    commands::begin_transaction(&mut state, "t").unwrap();
    commands::touch(&mut state, "a", false).unwrap();
    commands::touch(&mut state, "b", false).unwrap();
    // This version never does this itself.
    state.history.remove(0);

    let refused = commands::rollback_transaction(&mut state).unwrap_err();
    assert!(
        refused.to_string().contains("no longer in the history"),
        "{refused}"
    );
    assert!(root.path().join("a").exists());
    assert!(root.path().join("b").exists());
    assert!(state.active_transaction.is_some());

    commands::commit_transaction(&mut state).unwrap();
    assert!(state.active_transaction.is_none());
}

/// A redo that fails has redone nothing, so its entry stays on the redo
/// stack and the redo can be tried again once the cause is fixed. Before,
/// the entry was dropped and the operation could not be redone in that
/// session.
#[test]
fn a_redo_that_fails_keeps_its_entry_to_try_again() {
    let root = TempDir::new().unwrap();
    let mut state = open(&root);
    let file = root.path().join("notes");
    fs::write(&file, "contents\n").unwrap();
    commands::rm(&mut state, "notes", false).unwrap();
    commands::undo(&mut state, 1, false).unwrap();
    let entry = state.get_redo_stack().front().unwrap().id;

    // The redo has to read the file first. Put a directory in its place, so
    // that the read fails whoever runs the test.
    fs::remove_file(&file).unwrap();
    fs::create_dir(&file).unwrap();
    let failed = commands::redo(&mut state, 1, false).unwrap_err();
    assert!(
        failed.to_string().contains("not a regular file"),
        "{failed}"
    );
    assert_eq!(state.get_redo_stack().len(), 1);
    assert_eq!(state.get_redo_stack().front().unwrap().id, entry);
    let records = state.history.len();

    // With the file back, the same redo goes through.
    fs::remove_dir(&file).unwrap();
    fs::write(&file, "contents\n").unwrap();
    commands::redo(&mut state, 1, false).unwrap();
    assert!(!file.exists());
    assert!(state.get_redo_stack().is_empty());
    assert_eq!(state.history.len(), records + 1);
}

/// An entry that can never be redone is dropped when its redo fails, so that
/// it does not block the entries behind it (owner ruling OD-73). Here undo
/// could not keep what `touch a` left in the file, because it was over the
/// capture limit, and nothing can supply it later.
///
/// Until #268 the append in the earlier form of this test could never be
/// redone; since #268 it can, so the entry that cannot be redone is now one
/// whose content was not captured.
#[test]
fn an_entry_that_can_never_be_redone_does_not_block_the_redo_stack() {
    let root = TempDir::new().unwrap();
    let mut state = open(&root);
    commands::touch(&mut state, "a", false).unwrap();
    fs::write(root.path().join("a"), "more than two bytes").unwrap();
    commands::mkdir(&mut state, "d", false).unwrap();
    state.set_variable(commands::REDO_CAPTURE_LIMIT_VAR, "2");
    commands::undo(&mut state, 2, false).unwrap();
    assert!(!root.path().join("a").exists());
    assert!(!root.path().join("d").exists());

    // The entries come back oldest first: `touch a`, which fails and is
    // dropped, then `mkdir d`, which it no longer blocks.
    let failed = commands::redo(&mut state, 1, false).unwrap_err();
    assert!(
        failed.to_string().contains("over the 2 byte limit"),
        "{failed}"
    );
    assert_eq!(state.get_redo_stack().len(), 1, "the entry is dropped");
    assert!(!root.path().join("a").exists(), "nothing was recreated");

    commands::redo(&mut state, 1, false).unwrap();
    assert!(root.path().join("d").is_dir());
    assert!(state.get_redo_stack().is_empty());
}

/// A state whose saved form goes to simulated storage, which can be made to
/// refuse writes.
fn open_on(root: &TempDir, storage: &SimStorage) -> ShellState {
    ShellState::with_storage(root.path().to_str().unwrap(), Box::new(storage.clone())).unwrap()
}

/// A reversal that is done on the disk but cannot be saved stops the
/// rollback with an error, so the saved state is never more than one
/// operation behind the disk. Before, rollback went on and reported success.
#[test]
fn rollback_stops_when_a_reversal_cannot_be_saved() {
    let root = TempDir::new().unwrap();
    let storage = SimStorage::new();
    let mut state = open_on(&root, &storage);
    commands::begin_transaction(&mut state, "t").unwrap();
    commands::touch(&mut state, "a", false).unwrap();
    commands::touch(&mut state, "b", false).unwrap();
    assert!(state.is_saved());

    // The storage stops taking writes.
    storage.fail_append(true);
    storage.fail_replace(true);
    let stopped = commands::rollback_transaction(&mut state).unwrap_err();
    assert!(
        stopped.to_string().contains("could not be written"),
        "{stopped}"
    );
    assert!(!root.path().join("b").exists(), "the newest was reversed");
    assert!(root.path().join("a").exists(), "the next was not attempted");
    assert!(state.active_transaction.is_some());
    assert!(!state.is_saved());

    // Writes work again. The rollback finishes and the saved state agrees.
    storage.fail_append(false);
    storage.fail_replace(false);
    commands::rollback_transaction(&mut state).unwrap();
    assert!(!root.path().join("a").exists());
    assert!(state.active_transaction.is_none());
    assert!(state.is_saved());

    let reloaded = open_on(&root, &storage);
    assert!(reloaded.active_transaction.is_none());
    assert!(live(&reloaded).is_empty());
}

/// Closing the transaction is a write too. If it cannot be saved, rollback
/// says so; the next write that succeeds saves the whole state.
#[test]
fn rollback_reports_a_close_that_cannot_be_saved() {
    let root = TempDir::new().unwrap();
    let storage = SimStorage::new();
    let mut state = open_on(&root, &storage);
    commands::begin_transaction(&mut state, "t").unwrap();

    storage.fail_append(true);
    storage.fail_replace(true);
    let unsaved = commands::rollback_transaction(&mut state).unwrap_err();
    assert!(
        unsaved.to_string().contains("could not be written"),
        "{unsaved}"
    );
    assert!(state.active_transaction.is_none());
    assert!(!state.is_saved());
    // A restart now would still show the transaction as open.
    assert!(open_on(&root, &storage).active_transaction.is_some());

    storage.fail_append(false);
    storage.fail_replace(false);
    commands::touch(&mut state, "later", false).unwrap();
    assert!(state.is_saved());
    assert!(open_on(&root, &storage).active_transaction.is_none());
}

/// Redo reads a file to keep its contents before it removes or truncates
/// it. Like `rm` and a truncating redirection, it must not change the
/// file's access time by doing so.
#[cfg(target_os = "linux")]
#[test]
fn redoing_a_truncation_does_not_change_the_access_time() {
    use std::time::{Duration, SystemTime};

    /// An access time long ago, so that a plain read would update it under
    /// the usual `relatime` mount option.
    fn set_old_access_time(path: &std::path::Path) -> SystemTime {
        let old = SystemTime::UNIX_EPOCH + Duration::from_secs(1_000_000_000);
        let file = fs::OpenOptions::new().write(true).open(path).unwrap();
        file.set_times(fs::FileTimes::new().set_accessed(old))
            .unwrap();
        old
    }

    let root = TempDir::new().unwrap();

    // Does this file system update access times on a plain read at all? If
    // it is mounted `noatime` the fault cannot show here.
    let control = root.path().join("control");
    fs::write(&control, "x").unwrap();
    let old = set_old_access_time(&control);
    fs::read(&control).unwrap();
    if fs::metadata(&control).unwrap().accessed().unwrap() == old {
        eprintln!("this file system does not update access times; nothing to check");
        return;
    }

    let mut state = open(&root);
    let file = root.path().join("log");
    fs::write(&file, "old contents\n").unwrap();

    // A truncation as the redirection code records it, then undone.
    let mut op = Operation::new(OperationType::FileTruncated, "log".to_string(), None);
    op.undo_data = Some(b"old contents\n".to_vec());
    fs::write(&file, "").unwrap();
    state.record_operation(op).unwrap();
    commands::undo(&mut state, 1, false).unwrap();
    assert_eq!(fs::read_to_string(&file).unwrap(), "old contents\n");

    let old = set_old_access_time(&file);
    commands::redo(&mut state, 1, false).unwrap();
    // Taken before this test reads the file itself.
    let accessed = fs::metadata(&file).unwrap().accessed().unwrap();
    assert_eq!(accessed, old, "redo changed the file's access time");
    assert_eq!(fs::read_to_string(&file).unwrap(), "");
}

/// Records that lack the data their reversal needs are found before
/// anything is reversed, whatever the operation type.
#[test]
fn rollback_checks_every_kind_of_undo_data_first() {
    for (kind, undo_data) in [
        (OperationType::DeleteFile, None),
        (OperationType::WriteFile, None),
        (OperationType::FileTruncated, None),
        (OperationType::SetVariable, None),
        (OperationType::SetVariable, Some(b"not json".to_vec())),
        (OperationType::UnsetVariable, None),
    ] {
        let root = TempDir::new().unwrap();
        let mut state = open(&root);
        commands::begin_transaction(&mut state, "t").unwrap();
        commands::touch(&mut state, "kept", false).unwrap();
        let mut op = Operation::new(kind, "x".to_string(), None);
        op.undo_data = undo_data.clone();
        state.record_operation(op).unwrap();

        let refused = commands::rollback_transaction(&mut state).unwrap_err();
        assert!(
            refused.to_string().contains("refused"),
            "{kind:?} with {undo_data:?}: {refused}"
        );
        assert!(
            root.path().join("kept").exists(),
            "{kind:?}: nothing reversed"
        );
        assert!(!root.path().join("x").exists(), "{kind:?}: nothing written");
    }
}

#[test]
fn rollback_skips_operations_already_undone_inside_the_transaction() {
    let root = TempDir::new().unwrap();
    let mut state = open(&root);
    commands::begin_transaction(&mut state, "t").unwrap();
    commands::touch(&mut state, "a", false).unwrap();
    commands::touch(&mut state, "b", false).unwrap();
    commands::undo(&mut state, 1, false).unwrap();
    assert!(!root.path().join("b").exists());

    // Before, rollback tried to remove `b` a second time and failed.
    commands::rollback_transaction(&mut state).unwrap();
    assert!(!root.path().join("a").exists());
    assert!(state.active_transaction.is_none());
}

#[test]
fn rollback_of_an_empty_transaction_closes_it() {
    let root = TempDir::new().unwrap();
    let mut state = open(&root);
    commands::begin_transaction(&mut state, "t").unwrap();
    commands::rollback_transaction(&mut state).unwrap();
    assert!(state.active_transaction.is_none());

    // A new transaction can begin, also after a restart.
    drop(state);
    let mut state = open(&root);
    assert!(state.active_transaction.is_none());
    commands::begin_transaction(&mut state, "next").unwrap();
}

#[test]
fn a_redone_removal_can_be_undone_with_its_contents() {
    let root = TempDir::new().unwrap();
    let mut state = open(&root);
    let file = root.path().join("notes");
    fs::write(&file, "kept across redo\n").unwrap();

    commands::rm(&mut state, "notes", false).unwrap();
    commands::undo(&mut state, 1, false).unwrap();
    assert_eq!(fs::read_to_string(&file).unwrap(), "kept across redo\n");

    commands::redo(&mut state, 1, false).unwrap();
    assert!(!file.exists());

    // The redo wrote a new record. Undoing it must bring the contents back,
    // not an empty file.
    commands::undo(&mut state, 1, false).unwrap();
    assert_eq!(fs::read_to_string(&file).unwrap(), "kept across redo\n");
}

#[test]
fn a_removal_redone_inside_a_transaction_can_be_rolled_back() {
    let root = TempDir::new().unwrap();
    let mut state = open(&root);
    let file = root.path().join("notes");
    fs::write(&file, "kept across rollback\n").unwrap();

    commands::rm(&mut state, "notes", false).unwrap();
    commands::undo(&mut state, 1, false).unwrap();

    commands::begin_transaction(&mut state, "t").unwrap();
    commands::redo(&mut state, 1, false).unwrap();
    assert!(!file.exists());

    commands::rollback_transaction(&mut state).unwrap();

    assert!(state.active_transaction.is_none());
    assert_eq!(fs::read_to_string(&file).unwrap(), "kept across rollback\n");
}

/// The contents that a redo of `rm` keeps are read from a regular file
/// only, and without waiting. When another program had put a FIFO where
/// the file was, opening it for reading waited for a writer: the redo hung,
/// and once a writer came it removed the FIFO and kept what it read as the
/// file's contents.
#[cfg(unix)]
#[test]
fn a_redo_of_rm_refuses_what_is_not_a_regular_file_without_waiting() {
    use std::os::unix::fs::{FileTypeExt, OpenOptionsExt};
    use std::sync::mpsc;
    use std::time::Duration;

    let root = TempDir::new().unwrap();
    let mut state = open(&root);
    let file = root.path().join("notes");
    fs::write(&file, "kept\n").unwrap();
    commands::rm(&mut state, "notes", false).unwrap();
    commands::undo(&mut state, 1, false).unwrap();

    // Another program puts a FIFO where the file was.
    fs::remove_file(&file).unwrap();
    nix::unistd::mkfifo(&file, nix::sys::stat::Mode::S_IRWXU).unwrap();

    // If the redo waits on the FIFO, open it for writing after a while, so
    // that the redo and this test can end.
    let (done, wait) = mpsc::channel::<()>();
    let fifo = file.clone();
    let watchdog = std::thread::spawn(move || {
        if wait.recv_timeout(Duration::from_secs(5)).is_ok() {
            return false;
        }
        for _ in 0..100 {
            let writer = fs::OpenOptions::new()
                .write(true)
                .custom_flags(libc::O_NONBLOCK)
                .open(&fifo);
            if writer.is_ok() {
                break;
            }
            std::thread::sleep(Duration::from_millis(50));
        }
        true
    });

    let outcome = commands::redo(&mut state, 1, false);
    let _ = done.send(());
    let waited = watchdog.join().unwrap();

    assert!(!waited, "the redo waited for a writer on the FIFO");
    assert!(outcome.is_err(), "a FIFO is not the file the record keeps");
    assert_eq!(
        state.get_redo_stack().len(),
        1,
        "the redo cannot be tried again"
    );
    assert!(fs::symlink_metadata(&file).unwrap().file_type().is_fifo());
}

/// The record of a redone unlink keeps the target the link has when it is
/// redone, as the redo of `rm` keeps the contents the file has then. It kept
/// the target from the first record, so when another program had pointed the
/// link elsewhere, undoing the redo made a link to the old target.
///
/// No command on this branch records an unlink yet; `rm` of a link does on
/// hyperpolymath/valence-shell#232. The record is written here as that `rm`
/// writes it.
#[cfg(unix)]
#[test]
fn a_redo_of_an_unlink_keeps_the_target_the_link_has_then() {
    use std::os::unix::fs::symlink;
    use std::path::Path;

    let root = TempDir::new().unwrap();
    let mut state = open(&root);
    let link = root.path().join("l");
    state
        .record_operation(
            Operation::new(OperationType::Unlink, "l".to_string(), None)
                .with_undo_data(b"a".to_vec()),
        )
        .unwrap();
    commands::undo(&mut state, 1, false).unwrap();
    assert_eq!(fs::read_link(&link).unwrap(), Path::new("a"));

    // Another program points the link at `b`.
    fs::remove_file(&link).unwrap();
    symlink("b", &link).unwrap();

    commands::redo(&mut state, 1, false).unwrap();
    assert!(fs::symlink_metadata(&link).is_err());

    commands::undo(&mut state, 1, false).unwrap();
    assert_eq!(fs::read_link(&link).unwrap(), Path::new("b"));
}

/// When the name to unlink is no longer a link, the redo changes nothing and
/// keeps its entry.
#[cfg(unix)]
#[test]
fn a_redo_of_an_unlink_leaves_what_is_no_longer_a_link() {
    let root = TempDir::new().unwrap();
    let mut state = open(&root);
    let link = root.path().join("l");
    state
        .record_operation(
            Operation::new(OperationType::Unlink, "l".to_string(), None)
                .with_undo_data(b"a".to_vec()),
        )
        .unwrap();
    commands::undo(&mut state, 1, false).unwrap();

    // Another program puts a file where the link was.
    fs::remove_file(&link).unwrap();
    fs::write(&link, "a file").unwrap();

    assert!(commands::redo(&mut state, 1, false).is_err());
    assert_eq!(fs::read_to_string(&link).unwrap(), "a file");
    assert_eq!(state.get_redo_stack().len(), 1);
}

/// Redoing an `unset` must keep the value it removes, as `unset` does, so
/// that undoing the redo puts the value back. Before, the redo kept nothing
/// and the undo left the variable unset.
#[test]
fn a_redone_unset_can_be_undone_with_its_value() {
    let root = TempDir::new().unwrap();
    let mut state = open(&root);
    state.set_variable_tracked("x".to_string(), "1".to_string());
    state.unset_variable_tracked("x");
    commands::undo(&mut state, 1, false).unwrap();
    assert_eq!(state.get_variable("x"), Some("1"));

    commands::redo(&mut state, 1, false).unwrap();
    assert_eq!(state.get_variable("x"), None);

    commands::undo(&mut state, 1, false).unwrap();
    assert_eq!(state.get_variable("x"), Some("1"), "the value was lost");
}

/// A redone `unset` inside a transaction can be rolled back. Before, its
/// record had no value, so rollback refused the whole transaction.
#[test]
fn a_transaction_with_a_redone_unset_can_be_rolled_back() {
    let root = TempDir::new().unwrap();
    let mut state = open(&root);
    state.set_variable_tracked("x".to_string(), "1".to_string());
    state.unset_variable_tracked("x");
    commands::undo(&mut state, 1, false).unwrap();

    commands::begin_transaction(&mut state, "t").unwrap();
    commands::redo(&mut state, 1, false).unwrap();
    commands::rollback_transaction(&mut state).unwrap();
    assert_eq!(state.get_variable("x"), Some("1"));
}

/// Redoing an `unset` of a variable that is no longer set changes nothing,
/// so it records nothing, as `unset` does.
#[test]
fn redoing_an_unset_of_a_variable_that_is_not_set_records_nothing() {
    let root = TempDir::new().unwrap();
    let mut state = open(&root);
    state.set_variable_tracked("x".to_string(), "1".to_string());
    state.unset_variable_tracked("x");
    commands::undo(&mut state, 1, false).unwrap();
    state.unset_variable("x"); // not a recorded change: the redo entry stays
    let before = state.history.len();

    commands::redo(&mut state, 1, false).unwrap();
    assert_eq!(state.history.len(), before);
}

/// The permission bits of `path`.
#[cfg(unix)]
fn mode(path: &std::path::Path) -> u32 {
    use std::os::unix::fs::PermissionsExt;
    fs::metadata(path).unwrap().permissions().mode() & 0o7777
}

/// A redo records its change with what is needed to reverse it, so undo of
/// the redone change works, and undo then reaches the operations before it.
///
/// Before #230, a redo that could not make the change again (`chmod` kept
/// no record of the mode it set) still recorded a live operation with no
/// data to reverse it, and `undo` failed on that record and could not reach
/// the operations before it; #230 made such a redo record nothing. Since
/// #268, undo keeps the mode for redo, so the redo sets it again and records
/// that.
#[cfg(unix)]
#[test]
fn undo_reaches_past_a_redone_mode_change() {
    use std::os::unix::fs::PermissionsExt;
    let root = TempDir::new().unwrap();
    let mut state = open(&root);
    let f = root.path().join("f");
    commands::touch(&mut state, "f", false).unwrap();
    commands::touch(&mut state, "g", false).unwrap();
    // Not left to the umask, which could make it 0600 already.
    fs::set_permissions(&f, fs::Permissions::from_mode(0o644)).unwrap();
    commands::chmod(&mut state, "600", "f", false).unwrap();
    commands::undo(&mut state, 1, false).unwrap();
    assert_eq!(mode(&f), 0o644);
    let before = state.history.len();

    commands::redo(&mut state, 1, false).unwrap();
    assert_eq!(mode(&f), 0o600, "the mode is set again");
    assert_eq!(state.history.len(), before + 1, "the redo is recorded");

    // Undo reverses the redone change, then reaches the one before it.
    commands::undo(&mut state, 1, false).unwrap();
    assert_eq!(mode(&f), 0o644);
    commands::undo(&mut state, 1, false).unwrap();
    assert!(!root.path().join("g").exists());
}

/// The same inside a transaction: the redone change belongs to the
/// transaction, so the rollback reverses it with the rest and does not stop
/// on it.
#[cfg(unix)]
#[test]
fn a_redone_change_is_rolled_back_with_its_transaction() {
    use std::os::unix::fs::PermissionsExt;
    let root = TempDir::new().unwrap();
    let mut state = open(&root);
    let f = root.path().join("f");
    commands::touch(&mut state, "f", false).unwrap();
    fs::set_permissions(&f, fs::Permissions::from_mode(0o644)).unwrap();
    commands::chmod(&mut state, "600", "f", false).unwrap();
    commands::undo(&mut state, 1, false).unwrap();

    commands::begin_transaction(&mut state, "t").unwrap();
    commands::redo(&mut state, 1, false).unwrap();
    assert_eq!(mode(&f), 0o600);
    commands::touch(&mut state, "h", false).unwrap();
    commands::rollback_transaction(&mut state).unwrap();
    assert!(!root.path().join("h").exists());
    assert_eq!(mode(&f), 0o644, "the redone chmod is rolled back");
}

/// The redirection is set up before the command runs: `2> err` empties
/// `err` at once. If the command then fails, that change still needs its
/// record, or undo cannot put the old contents back. Before, a command that
/// failed (an `rm` of a missing file, say) left no record.
#[test]
fn a_command_that_fails_keeps_the_record_of_its_redirection() {
    use vsh::redirection::{capture_and_redirect, Redirection};
    let root = TempDir::new().unwrap();
    let mut state = open(&root);
    fs::write(root.path().join("err"), "precious").unwrap();
    let redirects = [Redirection::ErrorOutput {
        file: "err".to_string(),
    }];

    let outcome = capture_and_redirect(&redirects, &mut state, |_| {
        anyhow::bail!("the command failed")
    });

    assert!(outcome.is_err());
    assert_eq!(fs::read_to_string(root.path().join("err")).unwrap(), "");
    let kept: Vec<&[u8]> = state
        .history
        .iter()
        .filter(|op| op.op_type == OperationType::FileTruncated)
        .filter_map(|op| op.undo_data.as_deref())
        .collect();
    assert_eq!(
        kept,
        [&b"precious"[..]],
        "the truncation of err has no record"
    );
    commands::undo(&mut state, 1, false).unwrap();
    assert_eq!(fs::read(root.path().join("err")).unwrap(), b"precious");
}
