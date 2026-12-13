// SPDX-License-Identifier: MPL-2.0
// Copyright (c) Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
//! A command whose record cannot be saved returns an error (owner ruling
//! OD-49, route plan section 14.5).
//!
//! The shell does an operation and then writes its record. If the write
//! fails, the operation has happened and the saved history does not know.
//! Every command except rollback used to print a warning and report
//! success, so a script or an agent could not see it.
//!
//! The rules under test:
//!
//! * The command returns a [`NotRecorded`] error. The change was made, and
//!   this session's history holds its record.
//! * The next record that can be written saves the whole history again, so
//!   nothing is lost if the shell keeps running until then.
//! * Assigning a variable and `cd` change no file. For them a record that
//!   cannot be saved stays a warning.

mod fixtures;

use fixtures::tempfile::TempDir;
use std::fs;
use vsh::commands;
use vsh::journal::SimStorage;
use vsh::state::{NotRecorded, OperationType, ShellState};

/// A state whose saved form goes to simulated storage, which can be made to
/// refuse writes.
fn open_on(root: &TempDir, storage: &SimStorage) -> ShellState {
    ShellState::with_storage(root.path().to_str().unwrap(), Box::new(storage.clone())).unwrap()
}

fn refuse_writes(storage: &SimStorage, refuse: bool) {
    storage.fail_append(refuse);
    storage.fail_replace(refuse);
}

/// Whether `outcome` is the error that says: done, but not recorded.
fn not_recorded<T>(outcome: anyhow::Result<T>) -> bool {
    match outcome {
        Ok(_) => false,
        Err(error) => error.downcast_ref::<NotRecorded>().is_some(),
    }
}

#[test]
fn a_command_whose_record_cannot_be_saved_returns_an_error() {
    let root = TempDir::new().unwrap();
    let storage = SimStorage::new();
    let mut state = open_on(&root, &storage);

    refuse_writes(&storage, true);
    let outcome = commands::mkdir(&mut state, "d", false);

    let error = outcome.unwrap_err();
    assert!(error.downcast_ref::<NotRecorded>().is_some(), "{error:#}");
    assert!(
        error.to_string().contains("the change was made"),
        "{error:#}"
    );
    // The change was made, and this session knows of it.
    assert!(root.path().join("d").is_dir());
    assert_eq!(state.history.len(), 1);
    assert!(!state.is_saved());
}

#[test]
fn the_next_record_that_can_be_written_saves_the_one_that_could_not() {
    let root = TempDir::new().unwrap();
    let storage = SimStorage::new();
    let mut state = open_on(&root, &storage);
    refuse_writes(&storage, true);
    assert!(not_recorded(commands::mkdir(&mut state, "d", false)));

    refuse_writes(&storage, false);
    commands::touch(&mut state, "f", false).unwrap();

    assert!(state.is_saved());
    let reloaded = open_on(&root, &storage);
    let recorded: Vec<&str> = reloaded.history.iter().map(|op| op.path.as_str()).collect();
    assert_eq!(recorded, ["d", "f"]);
}

#[test]
fn every_kind_of_change_reports_a_record_that_cannot_be_saved() {
    let root = TempDir::new().unwrap();
    let storage = SimStorage::new();
    let mut state = open_on(&root, &storage);
    fs::write(root.path().join("old"), "content").unwrap();
    commands::touch(&mut state, "made", false).unwrap();

    refuse_writes(&storage, true);

    // Each change is made, and each reports that it is not recorded.
    assert!(not_recorded(commands::touch(&mut state, "f", false)));
    assert!(root.path().join("f").exists());
    assert!(not_recorded(commands::rm(&mut state, "old", false)));
    assert!(!root.path().join("old").exists());
    assert!(not_recorded(commands::undo(&mut state, 1, false)));
    assert!(root.path().join("old").exists(), "the removal was undone");
    assert!(not_recorded(commands::redo(&mut state, 1, false)));
    assert!(!root.path().join("old").exists(), "the removal was redone");
    assert!(not_recorded(commands::begin_transaction(&mut state, "t")));
    assert!(state.active_transaction.is_some());
    assert!(not_recorded(commands::commit_transaction(&mut state)));
    assert!(state.active_transaction.is_none());
}

#[test]
fn a_variable_whose_record_cannot_be_saved_is_still_set() {
    let root = TempDir::new().unwrap();
    let storage = SimStorage::new();
    let mut state = open_on(&root, &storage);

    refuse_writes(&storage, true);
    state.set_variable_tracked("name".to_string(), "value".to_string());

    assert_eq!(state.get_variable("name"), Some("value"));
}

/// A redo that is done but cannot be saved has used its entry. Putting the
/// entry back made the next `redo` try the change a second time: it failed
/// (the file was already gone), was put back again, and kept every older
/// entry out of reach.
#[test]
fn a_redo_that_is_done_but_not_saved_is_not_queued_again() {
    let root = TempDir::new().unwrap();
    let storage = SimStorage::new();
    let mut state = open_on(&root, &storage);
    fs::write(root.path().join("old"), "content").unwrap();
    commands::rm(&mut state, "old", false).unwrap();
    commands::undo(&mut state, 1, false).unwrap();
    assert!(root.path().join("old").exists());

    refuse_writes(&storage, true);
    assert!(not_recorded(commands::redo(&mut state, 1, false)));
    assert!(!root.path().join("old").exists(), "the removal was redone");

    assert!(
        state.get_redo_stack().is_empty(),
        "a redo that was done must not be offered again"
    );
}

/// Rollback must not reverse an operation while the reversal before it is
/// done on the disk but not saved. Before, a second rollback reversed the
/// next operation as well, and the saved state fell two operations behind.
#[test]
fn rollback_reverses_nothing_more_while_an_earlier_reversal_is_unsaved() {
    let root = TempDir::new().unwrap();
    let storage = SimStorage::new();
    let mut state = open_on(&root, &storage);
    commands::begin_transaction(&mut state, "t").unwrap();
    commands::touch(&mut state, "a", false).unwrap();
    commands::touch(&mut state, "b", false).unwrap();

    refuse_writes(&storage, true);
    assert!(commands::rollback_transaction(&mut state).is_err());
    assert!(!root.path().join("b").exists(), "the newest was reversed");

    // The storage still refuses writes.
    let refused = commands::rollback_transaction(&mut state).unwrap_err();
    assert!(
        root.path().join("a").exists(),
        "a was reversed while the reversal of b was still unsaved"
    );
    assert!(
        refused.to_string().contains("Nothing was reversed"),
        "{refused}"
    );

    refuse_writes(&storage, false);
    commands::rollback_transaction(&mut state).unwrap();
    assert!(!root.path().join("a").exists());
    let reloaded = open_on(&root, &storage);
    assert!(reloaded.active_transaction.is_none());
    assert!(reloaded.history.iter().all(|op| op.undone));
}

/// A rollback whose close could not be saved is saved by running rollback
/// again. Before, the second rollback found no open transaction, said there
/// was nothing to roll back, and saved nothing: a restart showed the
/// transaction open again.
#[test]
fn a_rollback_that_could_not_be_saved_is_saved_by_running_it_again() {
    let root = TempDir::new().unwrap();
    let storage = SimStorage::new();
    let mut state = open_on(&root, &storage);
    commands::begin_transaction(&mut state, "t").unwrap();

    refuse_writes(&storage, true);
    assert!(commands::rollback_transaction(&mut state).is_err());
    assert!(open_on(&root, &storage).active_transaction.is_some());

    refuse_writes(&storage, false);
    commands::rollback_transaction(&mut state).unwrap();
    assert!(state.is_saved());
    assert!(
        open_on(&root, &storage).active_transaction.is_none(),
        "the second rollback should have saved the first"
    );
}

/// Both files a command redirects to are changed before it runs, so both
/// changes need a record. When the first record could not be saved, the
/// second was not made at all: undo could not restore that file even after
/// writes worked again.
#[test]
fn every_redirection_is_recorded_when_a_record_cannot_be_saved() {
    use vsh::redirection::{capture_and_redirect, Redirection};
    let root = TempDir::new().unwrap();
    let storage = SimStorage::new();
    let mut state = open_on(&root, &storage);
    fs::write(root.path().join("out"), "old out").unwrap();
    fs::write(root.path().join("err"), "old err").unwrap();
    let redirects = [
        Redirection::Output {
            file: "out".to_string(),
        },
        Redirection::ErrorOutput {
            file: "err".to_string(),
        },
    ];

    refuse_writes(&storage, true);
    let outcome = capture_and_redirect(&redirects, &mut state, |_| Ok(()));
    assert!(not_recorded(outcome));

    // Each truncation has a record that keeps the file's old contents.
    // Undo cannot use it yet: the record holds the file's absolute path,
    // which undo resolves under the root a second time, as on `main`.
    // hyperpolymath/valence-shell#232 fixes that, and lands first.
    let mut kept: Vec<Vec<u8>> = state
        .history
        .iter()
        .filter(|op| op.op_type == OperationType::FileTruncated)
        .filter_map(|op| op.undo_data.clone())
        .collect();
    kept.sort();
    assert_eq!(kept, [b"old err".to_vec(), b"old out".to_vec()]);

    // Once writes work, the next record saves both.
    refuse_writes(&storage, false);
    commands::touch(&mut state, "later", false).unwrap();
    let truncations = open_on(&root, &storage)
        .history
        .iter()
        .filter(|op| op.op_type == OperationType::FileTruncated)
        .count();
    assert_eq!(truncations, 2);
}

/// When the command fails and the record of what its redirection changed
/// cannot be saved either, the error says both. Only the command's error
/// was returned, so nothing said that the emptied file had no saved record.
#[test]
fn a_failed_command_whose_redirection_cannot_be_recorded_reports_both() {
    use vsh::redirection::{capture_and_redirect, Redirection};
    let root = TempDir::new().unwrap();
    let storage = SimStorage::new();
    let mut state = open_on(&root, &storage);
    fs::write(root.path().join("err"), "old err").unwrap();
    let redirects = [Redirection::ErrorOutput {
        file: "err".to_string(),
    }];

    refuse_writes(&storage, true);
    let error = capture_and_redirect(&redirects, &mut state, |_| {
        anyhow::bail!("the command failed")
    })
    .unwrap_err();

    let shown = error.to_string();
    assert!(shown.contains("the command failed"), "{shown}");
    assert!(shown.contains("the change was made"), "{shown}");
    assert!(error.downcast_ref::<NotRecorded>().is_some(), "{error:#}");
}
