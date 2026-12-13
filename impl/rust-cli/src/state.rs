// SPDX-License-Identifier: MPL-2.0
// Copyright (c) Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
//! Shell State Management
//!
//! Manages the undo/redo stack, transaction groups, and operation history.
//! This is where reversibility guarantees are maintained at runtime.

use anyhow::{Context, Result};
use chrono::{DateTime, Utc};
use colored::Colorize;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use uuid::Uuid;

use crate::functions::FunctionTable;
use crate::journal::{self, FileStorage, Storage};
use crate::posix_builtins::{AliasTable, TrapTable};
use crate::proof_refs::ProofReference;

/// Value type for shell variables - can be scalar or array
///
/// # Examples
/// ```
/// use vsh::state::VariableValue;
/// use std::collections::BTreeMap;
///
/// // Scalar variable
/// let name = VariableValue::Scalar("Alice".to_string());
///
/// // Array variable
/// let mut elements = BTreeMap::new();
/// elements.insert(0, "first".to_string());
/// elements.insert(1, "second".to_string());
/// let arr = VariableValue::Array(elements);
/// ```
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum VariableValue {
    /// Scalar string value
    Scalar(String),
    /// Indexed array with sparse indices (bash-style)
    /// Uses BTreeMap for ordered iteration of indices
    Array(BTreeMap<usize, String>),
}

/// Operation type enum matching formal proof definitions.
///
/// Each variant corresponds to a filesystem operation with a proven inverse.
/// The mapping to Lean 4 theorems is:
/// - `Mkdir`/`Rmdir`: mkdir_rmdir_reversible
/// - `CreateFile`/`DeleteFile`: createFile_deleteFile_reversible
/// - `WriteFile`: write_restore_reversible (self-inverse)
/// - `FileTruncated`/`FileAppended`: truncate_restore_reversible, append_truncate_reversible
///
/// # Examples
/// ```
/// use vsh::state::OperationType;
///
/// let op = OperationType::Mkdir;
/// assert_eq!(op.inverse(), Some(OperationType::Rmdir));
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum OperationType {
    Mkdir,
    Rmdir,
    CreateFile,
    DeleteFile,
    WriteFile,
    /// File was truncated by output redirection (> or 2>)
    /// undo_data contains original file content
    FileTruncated,
    /// File was appended to by append redirection (>> or 2>>)
    /// undo_data contains original file size (u64 encoded as bytes)
    FileAppended,
    /// Copy file: reversible via deleting the destination
    /// path stores the destination, undo_data stores the source path
    CopyFile,
    /// Move/rename: reversible via moving back
    /// path stores "src\0dst" (null-separated pair)
    Move,
    /// Create a symbolic link: reversible via unlink
    /// undo_data contains symlink target
    Symlink,
    /// Remove a symbolic link (inverse of Symlink)
    Unlink,
    /// Set a shell variable: reversible by restoring previous value (or unsetting)
    /// path stores variable name, undo_data stores previous VariableValue as JSON (None = was unset)
    SetVariable,
    /// Unset a shell variable: reversible by restoring previous value
    /// path stores variable name, undo_data stores previous VariableValue as JSON
    UnsetVariable,
    /// Change file permissions: reversible by restoring previous mode
    /// path stores file path, undo_data stores previous mode as u32 LE bytes
    Chmod,
    /// Change file ownership: reversible by restoring previous uid/gid
    /// path stores file path, undo_data stores previous uid:gid as "uid:gid" bytes
    Chown,
    /// Hardware-level secure erase (NIST SP 800-88 Purge)
    /// NOT REVERSIBLE - destroys entire device
    HardwareErase,
    /// Obliterate: best-effort overwrite and unlink
    /// NOT REVERSIBLE in shell history; physical recovery is storage-dependent
    Obliterate,
}

impl OperationType {
    /// Get the inverse operation type
    pub fn inverse(&self) -> Option<OperationType> {
        match self {
            OperationType::Mkdir => Some(OperationType::Rmdir),
            OperationType::Rmdir => Some(OperationType::Mkdir),
            OperationType::CreateFile => Some(OperationType::DeleteFile),
            OperationType::DeleteFile => Some(OperationType::CreateFile),
            OperationType::WriteFile => Some(OperationType::WriteFile), // Self-inverse with old content
            OperationType::FileTruncated => Some(OperationType::WriteFile), // Restore original content
            OperationType::FileAppended => Some(OperationType::FileAppended), // Self-inverse (truncate to original size)
            OperationType::CopyFile => Some(OperationType::DeleteFile), // Undo copy = delete destination
            OperationType::Move => Some(OperationType::Move),           // Self-inverse (move back)
            OperationType::Symlink => Some(OperationType::Unlink),
            OperationType::Unlink => Some(OperationType::Symlink),
            OperationType::SetVariable => Some(OperationType::SetVariable), // Self-inverse (restore previous)
            OperationType::UnsetVariable => Some(OperationType::SetVariable), // Restore = set previous value
            OperationType::Chmod => Some(OperationType::Chmod), // Self-inverse (restore previous mode)
            OperationType::Chown => Some(OperationType::Chown), // Self-inverse (restore previous uid:gid)
            OperationType::HardwareErase => None,               // NOT REVERSIBLE
            OperationType::Obliterate => None,                  // NOT REVERSIBLE - GDPR deletion
        }
    }

    /// Get the proof reference for this operation
    pub fn proof_reference(&self) -> ProofReference {
        ProofReference::for_operation(*self)
    }
}

impl std::fmt::Display for OperationType {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            OperationType::Mkdir => write!(f, "mkdir"),
            OperationType::Rmdir => write!(f, "rmdir"),
            OperationType::CreateFile => write!(f, "touch"),
            OperationType::DeleteFile => write!(f, "rm"),
            OperationType::WriteFile => write!(f, "write"),
            OperationType::FileTruncated => write!(f, "truncate"),
            OperationType::FileAppended => write!(f, "append"),
            OperationType::CopyFile => write!(f, "cp"),
            OperationType::Move => write!(f, "mv"),
            OperationType::Symlink => write!(f, "ln -s"),
            OperationType::Unlink => write!(f, "unlink"),
            OperationType::SetVariable => write!(f, "set"),
            OperationType::UnsetVariable => write!(f, "unset"),
            OperationType::Chmod => write!(f, "chmod"),
            OperationType::Chown => write!(f, "chown"),
            OperationType::HardwareErase => write!(f, "hardware_erase"),
            OperationType::Obliterate => write!(f, "obliterate"),
        }
    }
}

/// What [`crate::commands::redo`] needs in order to re-apply an undone operation.
///
/// `undo_data` records the state *before* an operation, so undo can go back.
/// Going forward again needs the state *after* it, which some operations never
/// recorded (the mode a `chmod` set, the bytes a `>` redirection wrote).
/// [`crate::commands::undo`] reads that state just before it reverses the
/// operation and keeps it here, on the redo-stack entry.
///
/// This lives in memory only (the redo stack is not persisted), so it adds
/// nothing to the saved state.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RedoData {
    /// Whole content of the file undo replaced (`FileTruncated`, `WriteFile`).
    Content(Vec<u8>),
    /// Whole content and mode of the file undo deleted (`CreateFile`). The
    /// mode is kept because undo removes the file itself, so nothing else
    /// remembers it. `None` where the platform has no mode bits.
    Created { content: Vec<u8>, mode: Option<u32> },
    /// The bytes undo cut off the end of the file (`FileAppended`).
    Appended(Vec<u8>),
    /// The mode undo replaced (`Chmod`).
    Mode(u32),
    /// The ownership undo replaced (`Chown`).
    Owner { uid: u32, gid: u32 },
    /// The value undo replaced, and whether the variable was exported
    /// (`SetVariable`). `None` is a variable that was not set when it was
    /// undone (removed outside the history, as when a function returns).
    Variable {
        value: Option<VariableValue>,
        exported: bool,
    },
    /// The content was larger than the capture limit, so undo did not keep it
    /// and this entry cannot be redone.
    OverLimit { size: u64, limit: u64 },
    /// The content could not be read when the operation was undone (the
    /// reason is kept), so this entry cannot be redone.
    NotCaptured(String),
}

/// What a file was, apart from its content: permission bits, owner and
/// modification time.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct FileMeta {
    /// Permission and set-ID bits (the low 12 bits of the mode).
    pub mode: u32,
    pub uid: u32,
    pub gid: u32,
    /// Modification time: seconds and nanoseconds since the Unix epoch.
    pub mtime: i64,
    pub mtime_nsec: i64,
}

/// A single filesystem operation with complete undo/redo information.
///
/// Each operation is assigned a unique UUID and records all data needed for reversal.
/// File deletion operations store the original file content in `undo_data` for restoration.
///
/// # Examples
/// ```
/// use vsh::state::{Operation, OperationType};
///
/// let op = Operation::new(OperationType::Mkdir, "project".to_string(), None);
/// assert_eq!(op.op_type, OperationType::Mkdir);
/// assert!(!op.undone);
/// ```
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Operation {
    /// Unique operation ID
    pub id: Uuid,

    /// Type of operation
    pub op_type: OperationType,

    /// Path operated on
    pub path: String,

    /// Timestamp
    pub timestamp: DateTime<Utc>,

    /// Transaction ID if part of a transaction
    pub transaction_id: Option<Uuid>,

    /// Data needed for undo (e.g., file contents before write)
    pub undo_data: Option<Vec<u8>>,

    /// The removed file's permissions, owner and modification time, so
    /// that undo restores the file as it was and not merely its content.
    /// Absent on operations that removed nothing and on records written
    /// before this field existed.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub undo_meta: Option<FileMeta>,

    /// Whether this operation has been undone
    pub undone: bool,

    /// The operation ID that undid this one (if any)
    pub undone_by: Option<Uuid>,

    /// The state undo replaced, kept on redo-stack entries so redo can put it
    /// back. Never persisted; `None` everywhere else.
    #[serde(skip)]
    pub redo_data: Option<RedoData>,
}

impl Operation {
    pub fn new(op_type: OperationType, path: String, transaction_id: Option<Uuid>) -> Self {
        Self {
            id: Uuid::new_v4(),
            op_type,
            path,
            timestamp: Utc::now(),
            transaction_id,
            undo_data: None,
            undo_meta: None,
            undone: false,
            undone_by: None,
            redo_data: None,
        }
    }

    pub fn with_undo_data(mut self, data: Vec<u8>) -> Self {
        self.undo_data = Some(data);
        self
    }

    pub fn with_undo_meta(mut self, meta: FileMeta) -> Self {
        self.undo_meta = Some(meta);
        self
    }
}

/// Transaction group for atomic multi-operation rollback.
///
/// Groups multiple operations together so they can be committed or rolled back
/// atomically. If rollback fails partway through, reports which operations succeeded
/// and which failed.
///
/// # Examples
/// ```no_run
/// # use vsh::commands;
/// # use vsh::state::ShellState;
/// let mut state = ShellState::new("/tmp/test")?;
/// commands::begin_transaction(&mut state, "feature")?;
/// commands::mkdir(&mut state, "src", false)?;
/// commands::mkdir(&mut state, "tests", false)?;
/// commands::commit_transaction(&mut state)?;
/// # Ok::<(), anyhow::Error>(())
/// ```
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Transaction {
    pub id: Uuid,
    pub name: String,
    pub started: DateTime<Utc>,
    pub operations: Vec<Uuid>,
    pub committed: bool,
}

/// What [`ShellState::scrub_obliterated`] changed: the operations as they
/// were, with their places in the history, and the redo stack as it was if
/// anything was taken off it.
#[derive(Debug)]
pub struct Scrubbed {
    operations: Vec<(usize, Operation)>,
    redo_stack: Option<VecDeque<Operation>>,
}

/// Main shell state managing operation history, undo/redo stacks, and transactions.
///
/// The state is persisted to `.vsh_state.journal` in the session root and restored on
/// shell startup.
/// All filesystem operations are relative to the `root` path.
///
/// # Invariants
/// - All operations in `history` are recorded in execution order
/// - `redo_stack` contains only operations that were undone
/// - At most one `active_transaction` can be active
/// - State persists across shell sessions
///
/// # Examples
/// ```no_run
/// use vsh::state::ShellState;
///
/// let mut state = ShellState::new("/tmp/workspace")?;
/// // Perform operations...
/// # Ok::<(), anyhow::Error>(())
/// ```
pub struct ShellState {
    /// The session root: the directory the shell was started on. It is
    /// fixed for the life of the session, and nothing the shell does may
    /// reach outside it. `cd` moves [`Self::cwd`], not this.
    pub root: PathBuf,

    /// The working directory. Always the session root or a directory
    /// beneath it. Paths a user types are relative to it; paths in the
    /// history are relative to the session root, so they mean the same
    /// thing after a `cd`.
    cwd: PathBuf,

    /// An open handle on the session root. Paths given to it are relative
    /// and are resolved beneath it by the operating system, so no symlink
    /// and no `..` can make them name anything outside the session root.
    root_dir: cap_std::fs::Dir,

    /// Operation history (append-only)
    pub history: Vec<Operation>,

    /// Redo stack (operations that were undone and can be redone)
    pub redo_stack: VecDeque<Operation>,

    /// Active transaction (if any)
    pub active_transaction: Option<Transaction>,

    /// Completed transactions
    pub transactions: Vec<Transaction>,

    /// Where the state is persisted: one journal file of framed records
    /// (see [`crate::journal`]). Every mutation that must survive a restart
    /// is one record appended and synced, so a crash leaves the state
    /// before or after it. The model is `proofs/agda/JournalModel.agda`.
    storage: Box<dyn Storage + Send>,

    session: Option<crate::session_state::SessionState>,

    /// Records in the journal since its last snapshot record. The journal
    /// is rewritten as one snapshot once this outgrows the history, which
    /// keeps persistence amortised O(1) per operation.
    journal_records: usize,

    /// A journal write failed, so the journal may be behind this state or
    /// end in a partial record. The next persist rewrites it whole.
    rewrite_pending: bool,

    /// Indices of a contiguous block of `history` known to be all undone.
    ///
    /// Repeated single-step undo used to rescan every already-undone
    /// operation at the end of the history (twice: to pick the next target
    /// and to mark it), so undoing n operations one at a time cost O(n²).
    /// Undo skips this block instead. It is a hint: it is checked before
    /// use and an empty range means "no hint".
    undone_run: std::ops::Range<usize>,

    /// Last exit code from external command (for $? support)
    pub last_exit_code: i32,

    /// Whether a person is typing into this shell. Set by the interactive
    /// loops. A script, or `-c`, leaves it unset. Only an interactive shell
    /// queues job notices: a script has no reader for them.
    pub interactive: bool,

    /// `set -e`: a simple command that fails ends the shell, with its status.
    pub errexit: bool,

    /// How many contexts are open in which `set -e` does not apply: the
    /// condition of `if`, `elif`, `while` and `until`, and every command of
    /// an `&&` or `||` list but the last. A function called there is inside
    /// the context too.
    pub errexit_suppressed: usize,

    /// Previous directory for cd - support
    pub previous_dir: Option<PathBuf>,

    /// Shell variables (VAR=value for scalars, arr=(v1 v2 v3) for arrays)
    pub variables: HashMap<String, VariableValue>,

    /// Variables that are exported to child processes
    pub exported_vars: HashSet<String>,

    /// Maximum history size (None = unlimited, Some(n) = limit to n operations)
    /// When limit is reached, oldest operations are removed
    /// Default: 10,000 operations
    ///
    /// The operations of an open transaction are never removed, so the
    /// history can be longer than this while a transaction is open.
    pub max_history_size: Option<usize>,

    /// Directory for archiving old history entries
    /// If set, entries removed from history are saved here
    pub history_archive_path: Option<PathBuf>,

    /// Positional parameters ($1, $2, ...) for script arguments
    pub positional_params: Vec<String>,

    /// Counter for generating unique FIFO IDs
    fifo_counter: std::sync::atomic::AtomicUsize,

    /// Job table for background job management
    pub jobs: crate::job::JobTable,

    /// Messages about background jobs that have ended (`[1]+  Done  cmd`),
    /// printed by the interactive shell before its next prompt.
    pub job_notices: Vec<String>,

    /// Named checkpoints mapping name → history index at checkpoint time
    pub checkpoints: HashMap<String, (usize, DateTime<Utc>)>,

    /// Shell function definitions and call stack
    pub functions: FunctionTable,

    /// Signal trap handlers (EXIT, INT, TERM, HUP)
    pub traps: TrapTable,

    /// Command aliases
    pub aliases: AliasTable,
}

/// A change was made, and its record could not be saved.
///
/// The change itself went through, and this session's history holds its
/// record. The saved history does not. The next record that can be
/// written saves the whole history again, which puts that right; if the
/// shell stops before then, the saved history will not know of the change.
///
/// Every command that changes something returns this error (owner ruling
/// OD-49). Before, the shell printed a warning and reported success, so a
/// script or an agent could not see that the saved history had fallen
/// behind the disk.
#[derive(Debug)]
pub struct NotRecorded {
    /// Why the record could not be written.
    pub cause: String,
}

impl NotRecorded {
    fn new(cause: anyhow::Error) -> Self {
        Self {
            cause: format!("{cause:#}"),
        }
    }
}

impl std::fmt::Display for NotRecorded {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "the change was made, but its record could not be saved ({}). \
             The next record that can be written will save it",
            self.cause
        )
    }
}

impl std::error::Error for NotRecorded {}

impl ShellState {
    /// Reap the background jobs that have ended, release their process
    /// substitutions and queue a `Done` notice for each in
    /// [`ShellState::job_notices`]. Cheap: one non-blocking `waitpid` per
    /// running process. Called at the safe points between commands.
    pub fn reap_jobs(&mut self) {
        for job in self.jobs.reap_finished() {
            self.jobs.finish_process_subs(job.process_subs);
            if self.interactive {
                self.job_notices.push(format!(
                    "[{}]{}  {:<20} {}",
                    job.id,
                    self.jobs.marker(job.id),
                    "Done",
                    job.command.trim_end_matches(" &")
                ));
            }
            self.jobs.remove_job(job.id);
        }
        // Not gated by SIGCHLD: one cheap try_wait per substitution.
        self.jobs.settle_process_subs();
    }

    /// Create new shell state with given root.
    ///
    /// State is kept in the private XDG namespace selected by `SessionState`.
    /// Legacy root-relative JSON history is copied and synced before its
    /// source is archived into that namespace. In-root journals are refused.
    ///
    /// # Errors
    ///
    /// Fails if the saved state cannot be read or understood. Nothing is
    /// overwritten in that case: the files are left as they are.
    pub fn new(root: &str) -> Result<Self> {
        let root_path = Self::prepare_root(root)?;
        let session = crate::session_state::SessionState::open(&root_path)?;
        let journal_path = session.directory.join(JOURNAL_FILE_NAME);
        if root_path.join(JOURNAL_FILE_NAME).exists() {
            anyhow::bail!("Pre-containment journals in the session root are refused; preserve them for explicit recovery");
        }
        let storage = FileStorage::new(journal_path);
        let legacy = root_path.join(LEGACY_STATE_FILE_NAME);
        let mut state = Self::open(root_path, Box::new(storage), Some(&legacy), Some(session))?;
        if legacy.exists() {
            state.archive_remaining_legacy(&legacy)?;
        }
        Ok(state)
    }

    /// Create shell state that persists to `storage` instead of a file
    /// under the root. Used by tests to run the shell against simulated
    /// storage.
    ///
    /// # Errors
    ///
    /// As [`Self::new`].
    pub fn with_storage(root: &str, storage: Box<dyn Storage + Send>) -> Result<Self> {
        let root_path = Self::prepare_root(root)?;
        Self::open(root_path, storage, None, None)
    }

    fn prepare_root(root: &str) -> Result<PathBuf> {
        let root_path = PathBuf::from(root);

        // Ensure root exists. A root made here must survive a crash, or the
        // records acknowledged in it go with it.
        create_dir_durably(&root_path).context("Failed to create sandbox root")?;

        fs::canonicalize(&root_path).context("Failed to canonicalize sandbox root")
    }

    fn open(
        root_path: PathBuf,
        storage: Box<dyn Storage + Send>,
        legacy: Option<&Path>,
        session: Option<crate::session_state::SessionState>,
    ) -> Result<Self> {
        let root_dir = cap_std::fs::Dir::open_ambient_dir(&root_path, cap_std::ambient_authority())
            .context("Failed to open sandbox root")?;
        if let Some(session) = &session {
            session.check_root(&root_dir)?;
        }

        let mut state = Self {
            cwd: root_path.clone(),
            root_dir,
            root: root_path,
            history: Vec::new(),
            redo_stack: VecDeque::new(),
            active_transaction: None,
            transactions: Vec::new(),
            storage,
            session,
            journal_records: 0,
            rewrite_pending: false,
            undone_run: 0..0,
            last_exit_code: 0,
            interactive: false,
            errexit: false,
            errexit_suppressed: 0,
            previous_dir: None,
            variables: HashMap::new(),
            exported_vars: HashSet::new(),
            max_history_size: Some(10_000), // Default: 10k operations
            history_archive_path: None,     // No archival by default
            positional_params: Vec::new(),
            fifo_counter: std::sync::atomic::AtomicUsize::new(0),
            jobs: crate::job::JobTable::new(),
            job_notices: Vec::new(),
            checkpoints: HashMap::new(),
            functions: FunctionTable::new(),
            traps: TrapTable::new(),
            aliases: AliasTable::new(),
        };

        // A saved state that cannot be loaded is an error, not an empty
        // history: starting empty would let the next write replace it.
        state.load(legacy)?;

        Ok(state)
    }

    /// Record an operation.
    ///
    /// # Errors
    ///
    /// Returns [`NotRecorded`] if the record could not be saved. The
    /// operation is in this session's history all the same.
    pub fn record_operation(&mut self, mut op: Operation) -> Result<(), NotRecorded> {
        self.root_operation_path(&mut op);
        self.record_rooted_operation(op)
    }

    /// Record an operation whose path is already relative to the session
    /// root.
    ///
    /// [`Self::record_operation`] takes a path as it was typed and makes it
    /// relative to the root, reading it against the working directory. A
    /// path that is relative to the root already must not go through that
    /// again: from `sub`, `sub/f` would become `sub/sub/f`.
    pub fn record_rooted_operation(&mut self, mut op: Operation) -> Result<(), NotRecorded> {
        // Associate with active transaction if any
        if let Some(ref mut txn) = self.active_transaction {
            op.transaction_id = Some(txn.id);
            txn.operations.push(op.id);
        }

        self.history.push(op);

        // Enforce history size limit
        let trimmed = self.enforce_history_limit();

        // Clear redo stack when new operation is performed
        self.redo_stack.clear();

        self.persist(Mutation::Recorded { trim: trimmed })
            .map_err(NotRecorded::new)
    }

    /// Record an operation from a redo without clearing the redo stack.
    ///
    /// Unlike [`Self::record_operation`], this preserves remaining redo entries
    /// so that multiple sequential redos work correctly.
    ///
    /// # Errors
    ///
    /// Returns [`NotRecorded`] if the record could not be saved.
    pub fn record_redo_operation(&mut self, mut op: Operation) -> Result<(), NotRecorded> {
        if let Some(ref mut txn) = self.active_transaction {
            op.transaction_id = Some(txn.id);
            txn.operations.push(op.id);
        }

        self.history.push(op);
        let trimmed = self.enforce_history_limit();

        self.persist(Mutation::Recorded { trim: trimmed })
            .map_err(NotRecorded::new)
    }

    /// Enforce history size limit by removing oldest operations
    ///
    /// When history exceeds max_history_size, removes the oldest operations.
    /// If history_archive_path is set, saves removed operations to archive.
    /// Returns the number of operations removed.
    ///
    /// An open transaction keeps all of its operations, however many there
    /// are: rollback has to reverse every one of them, and it cannot reverse
    /// one whose record is gone. The history can therefore be longer than
    /// the limit while a transaction is open. The first operation recorded
    /// after the transaction closes brings it back under the limit.
    fn enforce_history_limit(&mut self) -> usize {
        if let Some(limit) = self.max_history_size {
            if self.history.len() > limit {
                let over = self.history.len() - limit;
                let excess = over.min(self.droppable_prefix());
                if excess == 0 {
                    return 0;
                }

                // Archive old operations if path is set
                if let Some(ref archive_path) = self.history_archive_path {
                    if let Err(e) = self.archive_operations(&self.history[0..excess], archive_path)
                    {
                        eprintln!(
                            "{} Failed to archive old history: {}",
                            "Warning:".bright_yellow(),
                            e
                        );
                    }
                }

                // Remove oldest operations
                self.history.drain(0..excess);
                self.shift_undone_run(excess);

                // Note: This means undo can only go back `limit` operations
                // Users should be aware via configuration
                return excess;
            }
        }
        0
    }

    /// Archive operations to disk for later reference
    ///
    /// Saves operations as JSON lines to the archive file
    #[allow(
        clippy::disallowed_methods,
        reason = "the shell's own history archive, at the path the configuration gives (none by default)"
    )]
    fn archive_operations(&self, operations: &[Operation], archive_path: &PathBuf) -> Result<()> {
        use std::io::Write;

        // Create archive directory if it doesn't exist
        if let Some(parent) = archive_path.parent() {
            fs::create_dir_all(parent)?;
        }

        // Append operations to archive file
        let mut file = fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(archive_path)?;

        for op in operations {
            let json = serde_json::to_string(op)?;
            writeln!(file, "{}", json)?;
        }

        Ok(())
    }

    /// Whether the saved state holds everything this state has done.
    ///
    /// It does not after a write to it has failed. The next write that
    /// succeeds saves the whole state again and puts that right.
    pub fn is_saved(&self) -> bool {
        !self.rewrite_pending
    }

    /// If a write to the saved state has failed, save the whole state now.
    ///
    /// Returns whether anything was written: `false` when the saved state
    /// already holds everything.
    ///
    /// # Errors
    ///
    /// Fails if the state still cannot be written. It stays unsaved, and
    /// the next write that succeeds saves it.
    pub fn save_pending(&mut self) -> Result<bool> {
        if !self.rewrite_pending {
            return Ok(false);
        }
        self.rewrite_journal()?;
        Ok(true)
    }

    /// How many operations at the front of the history may be dropped: all
    /// of them, or those before the first operation of the open transaction.
    fn droppable_prefix(&self) -> usize {
        let Some(txn) = self.active_transaction.as_ref() else {
            return self.history.len();
        };
        self.history
            .iter()
            .position(|op| op.transaction_id == Some(txn.id))
            .unwrap_or(self.history.len())
    }

    /// Set the undone-block hint to the run of undone operations at the end
    /// of the history. Used when the history was replaced or marked in bulk,
    /// so that the next single-step undo does not rescan that run.
    fn rebuild_undone_run(&mut self) {
        let end = self.history.len();
        let start = self
            .history
            .iter()
            .rposition(|op| !op.undone)
            .map_or(0, |last_live| last_live + 1);
        self.undone_run = start..end;
    }

    /// Get the last N undoable operations
    pub fn last_n_undoable(&self, n: usize) -> Vec<&Operation> {
        self.undoable_indices_rev()
            .take(n)
            .map(|i| &self.history[i])
            .collect()
    }

    /// Indices of operations not yet undone, newest first, skipping the
    /// known-undone block instead of rescanning it.
    fn undoable_indices_rev(&self) -> impl Iterator<Item = usize> + '_ {
        let run = self.checked_undone_run();
        let mut next = self.history.len();
        std::iter::from_fn(move || {
            while next > 0 {
                next -= 1;
                if next + 1 == run.end {
                    next = run.start;
                    continue;
                }
                if !self.history[next].undone {
                    return Some(next);
                }
            }
            None
        })
    }

    /// The undone-block hint, or an empty range if it does not hold.
    fn checked_undone_run(&self) -> std::ops::Range<usize> {
        let run = self.undone_run.clone();
        let holds = !run.is_empty()
            && run.end <= self.history.len()
            && self.history[run.start].undone
            && self.history[run.end - 1].undone;
        if holds {
            run
        } else {
            0..0
        }
    }

    /// Record that `history[index]` is now undone in the block hint.
    fn extend_undone_run(&mut self, index: usize) {
        let run = self.checked_undone_run();
        self.undone_run = if run.is_empty() {
            index..index + 1
        } else if index + 1 == run.start {
            index..run.end
        } else if index == run.end {
            run.start..index + 1
        } else if run.contains(&index) {
            run
        } else {
            index..index + 1
        };
    }

    /// Keep the block hint aligned after the oldest `removed` operations
    /// were dropped from the front of the history.
    fn shift_undone_run(&mut self, removed: usize) {
        let start = self.undone_run.start.saturating_sub(removed);
        let end = self.undone_run.end.saturating_sub(removed);
        self.undone_run = start..end;
    }

    /// Mark an operation as undone.
    ///
    /// # Errors
    ///
    /// Returns [`NotRecorded`] if the mark could not be saved. The
    /// operation is marked in this session's history all the same.
    pub fn mark_undone(&mut self, op_id: Uuid, undone_by: Uuid) -> Result<(), NotRecorded> {
        // Undo targets the newest operations that are not yet undone, so look
        // there first; fall back to a full scan for any other id.
        let index = self
            .undoable_indices_rev()
            .find(|&i| self.history[i].id == op_id)
            .or_else(|| self.history.iter().rposition(|o| o.id == op_id));

        // An operation already undone keeps its first mark, as in the model.
        let found = match index {
            Some(i) if !self.history[i].undone => {
                let op = &mut self.history[i];
                op.undone = true;
                op.undone_by = Some(undone_by);

                // Push to redo stack
                self.redo_stack.push_front(op.clone());
                self.extend_undone_run(i);
                true
            }
            _ => false,
        };

        if !found {
            return Ok(());
        }
        self.persist(Mutation::Undone {
            id: op_id,
            undone_by,
        })
        .map_err(NotRecorded::new)
    }

    /// Begin a new transaction
    pub fn begin_transaction(&mut self, name: &str) -> Result<Uuid> {
        if self.active_transaction.is_some() {
            anyhow::bail!("Transaction already in progress");
        }

        let txn = Transaction {
            id: Uuid::new_v4(),
            name: name.to_string(),
            started: Utc::now(),
            operations: Vec::new(),
            committed: false,
        };

        let id = txn.id;
        self.active_transaction = Some(txn);

        // The transaction is open in this session whether or not that
        // could be saved.
        self.persist(Mutation::Begun).map_err(NotRecorded::new)?;

        Ok(id)
    }

    /// Commit current transaction
    pub fn commit_transaction(&mut self) -> Result<()> {
        let txn = self
            .active_transaction
            .take()
            .context("No active transaction")?;

        let mut committed = txn;
        committed.committed = true;
        self.transactions.push(committed);

        // The transaction is closed in this session whether or not that
        // could be saved.
        self.persist(Mutation::Committed)
            .map_err(NotRecorded::new)?;

        Ok(())
    }

    /// Set the directory `cd -` returns to, and journal it so it survives a
    /// restart without waiting for the next snapshot.
    ///
    /// A failure to save it is only a warning: `cd` changes no file, and a
    /// shell on a root it cannot write to must still be able to move about.
    pub fn set_previous_dir(&mut self, dir: PathBuf) {
        self.previous_dir = Some(dir);
        if let Err(e) = self.persist(Mutation::PreviousDir) {
            eprintln!(
                "{} Failed to save previous directory: {}",
                "Warning:".bright_yellow(),
                e
            );
        }
    }

    /// Close the active transaction as rolled back, and persist that, so a
    /// restart does not resurrect it.
    ///
    /// Every operation of the transaction that is not yet marked undone is
    /// marked undone by the transaction, as the model's `rolledBack` event
    /// does. Call this only once those operations have been reversed on
    /// disk; [`crate::commands::rollback_transaction`] does that.
    pub fn abort_transaction(&mut self) {
        let Some(txn) = self.active_transaction.take() else {
            return;
        };
        Self::mark_rolled_back(&mut self.history, &txn);
        self.rebuild_undone_run();

        // Persist state - warn on failure
        if let Err(e) = self.persist(Mutation::RolledBack) {
            eprintln!(
                "{} Failed to save transaction rollback: {}",
                "Warning:".bright_yellow(),
                e
            );
        }
    }

    /// Get operations in current transaction
    pub fn current_transaction_ops(&self) -> Vec<&Operation> {
        match &self.active_transaction {
            Some(txn) => {
                // Indexed once: looking each operation up in the list took
                // time that grew with the square of the transaction.
                let members: HashSet<Uuid> = txn.operations.iter().copied().collect();
                self.history
                    .iter()
                    .filter(|op| members.contains(&op.id))
                    .collect()
            }
            None => Vec::new(),
        }
    }

    /// The directory the session was started on. It does not move with
    /// `cd`.
    pub fn session_root(&self) -> &Path {
        &self.root
    }

    /// The working directory: the session root or a directory beneath it.
    pub fn cwd(&self) -> &Path {
        &self.cwd
    }

    /// Change the working directory to `target`, which must be a directory
    /// inside the session root once every symbolic link in it is resolved.
    ///
    /// # Errors
    ///
    /// Fails if `target` is not a directory or lies outside the session
    /// root. The working directory is then unchanged.
    pub fn set_cwd(&mut self, target: &Path) -> Result<()> {
        let resolved = fs::canonicalize(target)
            .with_context(|| format!("cd: {}: No such file or directory", target.display()))?;
        if !resolved.is_dir() {
            anyhow::bail!("cd: {}: Not a directory", target.display());
        }
        if !resolved.starts_with(&self.root) {
            anyhow::bail!(
                "cd: {}: outside the session root {}",
                target.display(),
                self.root.display()
            );
        }
        // The history stores paths as text. In a directory whose name is not
        // text, every operation would be recorded under a different path,
        // and undo would act on that one. The shell does not enter a
        // directory it could not name in its history. (A name typed at the
        // prompt is always text; this is reached through a symbolic link.)
        if resolved.to_str().is_none() {
            anyhow::bail!(
                "cd: {}: the directory's name is not valid UTF-8, so operations there \
                 could not be recorded for undo",
                target.display()
            );
        }
        self.cwd = resolved;
        Ok(())
    }

    /// `typed`, a path relative to the working directory, as a path
    /// relative to the session root. This is the form the history stores.
    /// A path that does not lie inside the session root is returned as it
    /// was typed.
    pub fn rooted(&self, typed: &str) -> String {
        match self.contained(typed) {
            Ok(relative) if relative.as_os_str() == "." => String::new(),
            Ok(relative) => relative.to_string_lossy().into_owned(),
            Err(_) => typed.to_string(),
        }
    }

    /// The location of a path recorded in the history. Recorded paths are
    /// relative to the session root, whatever the working directory is now.
    pub fn resolve_op_path(&self, recorded: &str) -> PathBuf {
        resolve_under_root(&self.root, recorded)
    }

    /// Forget what the history holds about a path that has been
    /// obliterated: `rooted` itself, or anything beneath it if it was a
    /// directory.
    ///
    /// Earlier operations on the path keep their place in the history, but
    /// lose their undo data (which may be the very content that was
    /// obliterated) and are marked undone by the obliteration `by`, so that
    /// no later `undo` or `redo` can bring any of it back. The caller
    /// records the obliteration next, which saves the scrubbed history.
    ///
    /// A recorded path concerns the obliterated one if it is that path or
    /// lies beneath it, as written or once the symbolic links in its
    /// directories are resolved. The same file can be reached under two
    /// names when a link inside the session root points at its directory;
    /// comparing the names as written left the other name's records, and
    /// the content in them, in place.
    ///
    /// Returns what was changed, so that [`Self::restore_scrubbed`] can put
    /// it back if the scrubbed history then cannot be saved.
    pub fn scrub_obliterated(&mut self, rooted: &str, by: Uuid) -> Scrubbed {
        let mut scrubbed = Scrubbed {
            operations: Vec::new(),
            redo_stack: None,
        };
        if rooted.is_empty() {
            return scrubbed;
        }
        let target = self.real_location(rooted);
        // By path component, so that it holds whatever separator the
        // platform writes: `dir` contains `dir/f`, and not `directory`.
        let concerned: Vec<bool> = self
            .history
            .iter()
            .map(|op| self.concerns(op, rooted, &target))
            .collect();
        for (index, op) in self.history.iter_mut().enumerate() {
            if !concerned[index] {
                continue;
            }
            scrubbed.operations.push((index, op.clone()));
            op.undo_data = None;
            op.undo_meta = None;
            if !op.undone {
                op.undone = true;
                op.undone_by = Some(by);
            }
        }
        let kept: VecDeque<Operation> = self
            .redo_stack
            .iter()
            .filter(|op| !self.concerns(op, rooted, &target))
            .cloned()
            .collect();
        if kept.len() != self.redo_stack.len() {
            scrubbed.redo_stack = Some(std::mem::replace(&mut self.redo_stack, kept));
        }
        scrubbed
    }

    /// Put back what [`Self::scrub_obliterated`] changed. For an
    /// obliteration that did not go ahead: the file is still there, so the
    /// history must still be able to undo what was done to it.
    pub fn restore_scrubbed(&mut self, scrubbed: Scrubbed) {
        for (index, op) in scrubbed.operations {
            if let Some(slot) = self.history.get_mut(index) {
                *slot = op;
            }
        }
        if let Some(redo_stack) = scrubbed.redo_stack {
            self.redo_stack = redo_stack;
        }
    }

    /// Whether a recorded operation is about `rooted`, whose real location
    /// is `target`, or about something beneath it.
    fn concerns(&self, op: &Operation, rooted: &str, target: &Path) -> bool {
        if matches!(
            op.op_type,
            OperationType::SetVariable
                | OperationType::UnsetVariable
                | OperationType::HardwareErase
        ) {
            return false;
        }
        // An operation on a link itself (making it, removing it, moving
        // it) is about the link. Any other operation went through the link
        // to the file it points at: `echo x > alias` saved the bytes of the
        // target under the name `alias`. Such a record is also compared by
        // where its path leads now, with the last link followed too.
        let on_the_link = matches!(
            op.op_type,
            OperationType::Symlink | OperationType::Unlink | OperationType::Move
        );
        op.path.split('\0').any(|recorded| {
            Path::new(recorded).starts_with(Path::new(rooted))
                || self.real_location(recorded).starts_with(target)
                || (!on_the_link
                    && fs::canonicalize(self.resolve_op_path(recorded))
                        .is_ok_and(|real| real.starts_with(target)))
        })
    }

    /// Take out of the history archive what it holds about a path that is
    /// about to be obliterated: the undo data of every archived operation
    /// that [`Self::scrub_obliterated`] would have scrubbed in the history.
    ///
    /// Operations that age out of the history are written to the archive
    /// with their undo data, which can be the content that is being
    /// obliterated. Scrubbing only the history left that copy on disk.
    ///
    /// The archive is rewritten through a temporary file and renamed into
    /// place, so it is either the old archive or the scrubbed one. A line
    /// that cannot be read as an operation is kept as it is. Nothing is
    /// done when no archive is configured or none has been written yet.
    ///
    /// # Errors
    ///
    /// Fails if the archive cannot be read or rewritten. The caller must
    /// then not obliterate.
    pub(crate) fn scrub_archive(&self, rooted: &str) -> Result<Option<String>> {
        let Some(archive_path) = self.history_archive_path.as_ref() else {
            return Ok(None);
        };
        if rooted.is_empty() {
            return Ok(None);
        }
        let archived = match fs::read_to_string(archive_path) {
            Ok(text) => text,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
            Err(e) => {
                return Err(e).with_context(|| {
                    format!("Failed to read history archive {}", archive_path.display())
                })
            }
        };

        let target = self.real_location(rooted);
        let mut changed = false;
        let mut scrubbed = String::with_capacity(archived.len());
        for line in archived.lines() {
            match serde_json::from_str::<Operation>(line) {
                Ok(mut op)
                    if (op.undo_data.is_some() || op.undo_meta.is_some())
                        && self.concerns(&op, rooted, &target) =>
                {
                    op.undo_data = None;
                    op.undo_meta = None;
                    scrubbed.push_str(&serde_json::to_string(&op)?);
                    changed = true;
                }
                _ => scrubbed.push_str(line),
            }
            scrubbed.push('\n');
        }
        if !changed {
            return Ok(None);
        }
        self.write_archive(&scrubbed)?;
        Ok(Some(archived))
    }

    /// Put back the archive text that [`Self::scrub_archive`] returned, when
    /// what was to follow the scrub failed and nothing was obliterated.
    pub(crate) fn restore_archive(&self, original: &str) -> Result<()> {
        self.write_archive(original)
    }

    /// Replace the history archive with `text`, durably and atomically. The
    /// new text goes to a file created afresh beside the archive (see
    /// [`replace_durably`]). It used to go to `<archive>.scrub`, opened even
    /// when that name was a symbolic link, which wrote through the link.
    fn write_archive(&self, text: &str) -> Result<()> {
        let Some(archive_path) = self.history_archive_path.as_ref() else {
            return Ok(());
        };
        replace_durably(archive_path, text.as_bytes()).with_context(|| {
            format!(
                "Failed to rewrite history archive {}",
                archive_path.display()
            )
        })
    }

    /// Where a recorded path is now, with the symbolic links in its
    /// directories resolved as far as they still exist. The last component
    /// is kept as written: a record about a link is about the link, not
    /// about what it points to.
    fn real_location(&self, recorded: &str) -> PathBuf {
        let path = self.resolve_op_path(recorded);
        let Some(name) = path.file_name().map(std::ffi::OsStr::to_os_string) else {
            return path;
        };
        let mut missing = Vec::new();
        let mut directory = path.parent();
        while let Some(current) = directory {
            if let Ok(real) = fs::canonicalize(current) {
                let mut location = real;
                location.extend(missing.iter().rev());
                location.push(&name);
                return location;
            }
            match current.file_name() {
                Some(part) => missing.push(part.to_os_string()),
                None => break,
            }
            directory = current.parent();
        }
        path
    }

    /// Rewrite the path of an operation about to be recorded so that it is
    /// relative to the session root. Variable operations carry a name, not
    /// a path, and are left alone. A move carries two paths.
    fn root_operation_path(&self, op: &mut Operation) {
        match op.op_type {
            OperationType::SetVariable | OperationType::UnsetVariable => {}
            // A hardware erase names a device (`/dev/nvme0n1`), not a file
            // in the session root. The record must keep that name.
            OperationType::HardwareErase => {}
            OperationType::Move => {
                let rooted: Vec<String> =
                    op.path.split('\0').map(|part| self.rooted(part)).collect();
                op.path = rooted.join("\0");
            }
            _ => op.path = self.rooted(&op.path),
        }
    }

    /// The handle on the session root. Use it, with a path from
    /// [`Self::contained`], for anything that creates, changes or removes a
    /// file.
    pub fn root_dir(&self) -> &cap_std::fs::Dir {
        &self.root_dir
    }

    /// `path`, as typed relative to the working directory, as a path
    /// relative to the session root, for use with [`Self::root_dir`].
    ///
    /// # Errors
    ///
    /// Fails if the path lies outside the session root.
    pub fn contained(&self, path: &str) -> Result<PathBuf> {
        self.contained_abs(&self.resolve_path(path))
    }

    /// As [`Self::contained`], for a path already resolved by
    /// [`Self::resolve_path`].
    ///
    /// # Errors
    ///
    /// Fails if the path lies outside the session root, or is not valid
    /// UTF-8. The history stores paths as text. A path that is not text
    /// would be stored as a different path, and undo would then act on
    /// that one, so the operation is refused before anything is done.
    pub fn contained_abs(&self, full: &Path) -> Result<PathBuf> {
        let relative = full
            .strip_prefix(&self.root)
            .map_err(|_| anyhow::anyhow!("{} is outside the session root", full.display()))?;
        if relative.to_str().is_none() {
            anyhow::bail!(
                "{} is not valid UTF-8, so it could not be recorded for undo; nothing was done",
                full.display()
            );
        }
        if let Some(session) = &self.session {
            session.protect(&self.root_dir, relative)?;
        }
        Ok(if relative.as_os_str().is_empty() {
            PathBuf::from(".")
        } else {
            relative.to_path_buf()
        })
    }

    pub(crate) fn audit_path(&self) -> PathBuf {
        self.session
            .as_ref()
            .map(|session| session.directory.clone())
            .unwrap_or_else(|| self.root.clone())
            .join(".vsh-audit.log")
    }

    fn check_state_location(&self) -> Result<()> {
        if let Some(session) = &self.session {
            session.check_location()?;
        }
        Ok(())
    }

    /// Resolve a path relative to sandbox root
    /// Prevents path traversal attacks via `..` components
    ///
    /// A path that starts with `/` is read from the session root, with one
    /// exception: a real path that lies inside the session root is that
    /// path. `pwd`, `$PWD`, `~+` and `~-` all give real paths, and reading
    /// them from the session root added the root a second time, so
    /// `touch ~+/f` failed in every directory. `cd` already read them this
    /// way. The result is inside the session root either way.
    pub fn resolve_path(&self, path: &str) -> PathBuf {
        if path.starts_with('/') && Path::new(path).starts_with(&self.root) {
            return normalise_within(&self.root, Path::new(path));
        }
        if path.starts_with('/') || self.cwd == self.root {
            return resolve_under_root(&self.root, path);
        }
        // Relative to the working directory, which is inside the root. The
        // working directory is used as the path it is: its name may hold
        // bytes that are not text, and writing it out as text and reading
        // it back would name another directory.
        resolve_under_base(&self.root, &self.cwd, path)
    }

    /// Get root path as string (for Lean FFI)
    pub fn root(&self) -> &str {
        self.root.to_str().unwrap_or("/")
    }

    /// Get history for display
    pub fn get_history(&self, count: usize) -> Vec<&Operation> {
        self.history.iter().rev().take(count).collect()
    }

    /// Get redo stack
    pub fn get_redo_stack(&self) -> &VecDeque<Operation> {
        &self.redo_stack
    }

    /// Pop from redo stack
    pub fn pop_redo(&mut self) -> Option<Operation> {
        self.redo_stack.pop_front()
    }

    /// Mark as undone, by the transaction, each of its operations that is
    /// not undone yet.
    fn mark_rolled_back(history: &mut [Operation], txn: &Transaction) {
        let members: HashSet<Uuid> = txn.operations.iter().copied().collect();
        for op in history.iter_mut() {
            if !op.undone && members.contains(&op.id) {
                op.undone = true;
                op.undone_by = Some(txn.id);
            }
        }
    }

    /// Persist one mutation that has just been applied to this state, as
    /// one journal record, appended and synced.
    fn persist(&mut self, mutation: Mutation) -> Result<()> {
        self.check_state_location()?;
        if self.journal_due_for_rewrite() {
            return self.rewrite_journal();
        }
        let event = match mutation {
            Mutation::Recorded { trim } => match self.history.last() {
                Some(op) => EventRef::Recorded { op, trim },
                // With `max_history_size == Some(0)` the operation is trimmed
                // at once and there is nothing to append.
                None => return self.rewrite_journal(),
            },
            Mutation::Undone { id, undone_by } => EventRef::Undone { id, undone_by },
            Mutation::Begun => match self.active_transaction.as_ref() {
                Some(txn) => EventRef::Begun(txn),
                None => return Ok(()),
            },
            Mutation::Committed => EventRef::Committed,
            Mutation::RolledBack => EventRef::RolledBack,
            Mutation::PreviousDir => EventRef::PreviousDir(self.previous_dir.as_ref()),
        };
        let appended = append_event(self.storage.as_mut(), &event);
        match appended {
            Ok(()) => self.journal_records += 1,
            // The journal may now end in a partial record, and it lacks this
            // mutation. Rewrite it whole before appending again.
            Err(_) => self.rewrite_pending = true,
        }
        appended
    }

    /// The journal is rewritten as one snapshot record once it holds at
    /// least half as many records as the history has operations (and at
    /// least `JOURNAL_MIN_RECORDS`). A rewrite costs O(history length),
    /// which is then at most twice the number of records it absorbs, so
    /// persistence stays amortised O(1) per operation.
    fn journal_due_for_rewrite(&self) -> bool {
        self.rewrite_pending
            || (self.journal_records >= JOURNAL_MIN_RECORDS
                && 2 * self.journal_records >= self.history.len())
    }

    /// Replace the journal with one snapshot record of the current state.
    ///
    /// The storage replaces the file all-or-nothing, so a crash leaves the
    /// old journal or the new one, and both load to this state (model:
    /// `compaction-safe`).
    pub(crate) fn rewrite_journal(&mut self) -> Result<()> {
        self.check_state_location()?;
        let snapshot = EventRef::Snapshot(SnapshotRef {
            version: SNAPSHOT_VERSION,
            history: &self.history,
            transactions: &self.transactions,
            active_transaction: self.active_transaction.as_ref(),
            previous_dir: self.previous_dir.as_ref(),
        });
        let replaced = encode_event(&snapshot)
            .and_then(|bytes| self.storage.replace(&bytes).map_err(anyhow::Error::from));
        match replaced {
            Ok(()) => {
                self.journal_records = 0;
                self.rewrite_pending = false;
            }
            Err(_) => self.rewrite_pending = true,
        }
        replaced
    }

    /// Rewrite the journal as one snapshot now. Normal operation does this
    /// by itself; tests call it to exercise the rewrite.
    #[doc(hidden)]
    pub fn compact_journal(&mut self) -> Result<()> {
        self.rewrite_journal()
    }

    /// Load the saved state by replaying the journal.
    ///
    /// Bytes at the end of the journal that are not a complete record are
    /// what an interrupted write leaves. They are set aside, reported, and
    /// removed from the journal, so that later records are not appended
    /// behind them. A complete record that is not a known event is an
    /// error: nothing is skipped.
    fn load(&mut self, legacy: Option<&Path>) -> Result<()> {
        let stored = self
            .storage
            .read()
            .context("Failed to read the saved shell state")?;
        match stored {
            // An empty journal holds nothing, so it does not stand in the
            // way of converting an older state file.
            Some(bytes) if !bytes.is_empty() => {
                let decoded = journal::decode(&bytes);
                // A record whose header fails its check, or a whole record
                // that fails its checksum, is damage, not an interrupted
                // write. Stop before anything is changed: the records after
                // it may be good, and only a person can decide what to keep.
                if decoded.tail == journal::Tail::Damaged {
                    anyhow::bail!(
                        "Saved shell state is damaged: record {} fails its integrity check \
                         ({} of {} bytes are readable). Nothing was changed.",
                        decoded.records.len() + 1,
                        decoded.accepted,
                        bytes.len()
                    );
                }
                for (index, payload) in decoded.records.iter().enumerate() {
                    let event: Event = serde_json::from_slice(payload).with_context(|| {
                        format!(
                            "Saved shell state is damaged: record {} is not a known event",
                            index + 1
                        )
                    })?;
                    self.apply_event(event)?;
                }
                if decoded.accepted < bytes.len() {
                    let rejected = &bytes[decoded.accepted..];
                    let kept = self
                        .storage
                        .set_aside(rejected)
                        .context("Failed to set aside an incomplete record of the saved state")?;
                    eprintln!(
                        "{} the saved shell state ended in {} bytes that are not a complete \
                         record (an interrupted write). They were set aside in {}.",
                        "Warning:".bright_yellow(),
                        rejected.len(),
                        kept
                    );
                    self.storage
                        .replace(&bytes[..decoded.accepted])
                        .context("Failed to repair the end of the saved shell state")?;
                }
            }
            _ => {
                if let Some(legacy) = legacy.filter(|path| path.exists()) {
                    self.migrate_legacy(legacy)?;
                }
            }
        }

        // The history was replaced wholesale. Point the undone-block hint at
        // the run of undone operations at its end, so that single-step undo
        // after a restart does not rescan that run every time.
        self.rebuild_undone_run();

        Ok(())
    }

    /// Read a `.vsh_state.json` written before the journal existed, write
    /// it out as a journal, and rename the old file out of the way.
    fn migrate_legacy(&mut self, legacy: &Path) -> Result<()> {
        // Read it under the same rules as the journal: a regular file, owned
        // by this user, with one name, never through a symbolic link, and
        // readable by its owner only from now on. It holds the same data.
        let json = FileStorage::new(legacy)
            .read()
            .with_context(|| format!("Failed to read {}", legacy.display()))?
            .with_context(|| format!("{} disappeared while it was read", legacy.display()))?;
        let snapshot: Snapshot = serde_json::from_slice(&json)
            .with_context(|| format!("{} is not a valid saved shell state", legacy.display()))?;
        if snapshot.version == 0 {
            let backup = self.set_legacy_aside(legacy, ".legacy", &json)?;
            eprintln!(
                "Legacy history uses unrooted paths and was set aside at {}",
                backup.display()
            );
            return Ok(());
        }
        self.apply_event(Event::Snapshot(snapshot))?;
        self.rewrite_journal()
            .context("Failed to convert the saved shell state to a journal")?;

        if let Err(e) = self.set_legacy_aside(legacy, ".migrated", &json) {
            eprintln!(
                "{} could not rename {} after converting it: {}",
                "Warning:".bright_yellow(),
                legacy.display(),
                e
            );
        }
        Ok(())
    }

    /// Give the converted old state file a name that is not in use:
    /// `<name>.migrated`, or `<name>.migrated.1`, `.2` and so on when an
    /// earlier backup is already there. A backup is never replaced.
    ///
    /// The new name is made as a second link to the file and the old name is
    /// then removed. Making a link fails when the name exists, which a rename
    /// does not, so nothing can be overwritten between a check and the move.
    #[allow(
        clippy::disallowed_methods,
        reason = "archive legacy state in its private directory"
    )]
    fn set_legacy_aside(&self, legacy: &Path, suffix: &str, bytes: &[u8]) -> io::Result<PathBuf> {
        use std::io::Write;
        let directory = self
            .session
            .as_ref()
            .map(|s| s.directory.as_path())
            .unwrap_or_else(|| legacy.parent().unwrap_or(Path::new(".")));
        for attempt in 0..1000 {
            let mut name = legacy
                .file_name()
                .ok_or_else(|| io::Error::other("legacy state has no name"))?
                .to_owned();
            name.push(suffix);
            if attempt > 0 {
                name.push(format!(".{attempt}"));
            }
            let candidate = directory.join(name);
            let mut options = fs::OpenOptions::new();
            options.write(true).create_new(true);
            #[cfg(unix)]
            {
                use std::os::unix::fs::OpenOptionsExt;
                options
                    .mode(0o600)
                    .custom_flags(libc::O_NOFOLLOW | libc::O_CLOEXEC);
            }
            match options.open(&candidate) {
                Ok(mut file) => {
                    file.write_all(bytes)?;
                    file.sync_all()?;
                    #[cfg(unix)]
                    fs::File::open(directory)?.sync_all()?;
                    fs::remove_file(legacy)?;
                    #[cfg(unix)]
                    fs::File::open(legacy.parent().unwrap_or(Path::new(".")))?.sync_all()?;
                    return Ok(candidate);
                }
                Err(error) if error.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(error) => return Err(error),
            }
        }
        Err(io::Error::new(
            io::ErrorKind::AlreadyExists,
            "earlier legacy backups occupy all candidate names",
        ))
    }

    fn archive_remaining_legacy(&mut self, legacy: &Path) -> Result<()> {
        if let Some(bytes) = FileStorage::new(legacy).read()? {
            let snapshot: Snapshot = serde_json::from_slice(&bytes)?;
            let suffix = if snapshot.version == 0 {
                ".legacy"
            } else {
                ".migrated"
            };
            self.set_legacy_aside(legacy, suffix, &bytes)?;
        }
        Ok(())
    }

    /// Sanitize complete recovery copies before irreversible deletion.
    /// Incomplete copies require explicit recovery. Unrelated complete copies
    /// retain their original bytes.
    pub(crate) fn scrub_sidecars(&self, rooted: &str, by: Uuid) -> Result<()> {
        let Some(session) = &self.session else {
            return Ok(());
        };
        session.check_location()?;
        let target = self.real_location(rooted);
        let mut replacements = Vec::new();
        for entry in fs::read_dir(&session.directory)? {
            let entry = entry?;
            let name = entry.file_name().to_string_lossy().into_owned();
            let framed = name.starts_with(".vsh_state.journal.rejected.")
                || (name.starts_with(".vsh_state.journal.") && name.ends_with(".tmp"));
            let legacy = name.starts_with(".vsh_state.json.migrated")
                || name.starts_with(".vsh_state.json.legacy");
            if !framed && !legacy {
                continue;
            }
            let path = entry.path();
            let bytes = FileStorage::new(&path)
                .read()?
                .context("recovery copy disappeared")?;
            let mut payloads = Vec::new();
            if framed {
                let decoded = journal::decode(&bytes);
                if decoded.accepted != bytes.len() {
                    anyhow::bail!(
                        "Recovery copy {} is incomplete or damaged; recover it before obliterate",
                        path.display()
                    );
                }
                for payload in decoded.records {
                    let _: Event =
                        serde_json::from_slice(payload).context("unrecognized recovery record")?;
                    payloads.push(serde_json::from_slice::<serde_json::Value>(payload)?);
                }
            } else {
                let snapshot: Snapshot = serde_json::from_slice(&bytes)?;
                if snapshot.version != SNAPSHOT_VERSION {
                    anyhow::bail!("Unrooted legacy recovery copy {} requires explicit recovery before obliterate", path.display());
                }
                payloads.push(serde_json::from_slice::<serde_json::Value>(&bytes)?);
            }
            let mut changed = false;
            for payload in &mut payloads {
                changed |= self.scrub_recovery_value(payload, rooted, &target, by)?;
            }
            if !changed {
                continue;
            }
            let mut replacement = Vec::new();
            for payload in payloads {
                let bytes = serde_json::to_vec(&payload)?;
                if framed {
                    journal::write_frame(&mut replacement, &bytes)?;
                } else {
                    replacement.extend_from_slice(&bytes);
                }
            }
            replacements.push((path, replacement));
        }
        for (path, bytes) in replacements {
            FileStorage::new(&path)
                .replace(&bytes)
                .with_context(|| format!("Failed to scrub recovery copy {}", path.display()))?;
        }
        Ok(())
    }

    fn scrub_recovery_value(
        &self,
        value: &mut serde_json::Value,
        rooted: &str,
        target: &Path,
        by: Uuid,
    ) -> Result<bool> {
        if value.get("op_type").is_some() && value.get("path").is_some() {
            let mut op: Operation = serde_json::from_value(value.clone())?;
            if !self.concerns(&op, rooted, target) {
                return Ok(false);
            }
            op.undo_data = None;
            op.undo_meta = None;
            op.undone = true;
            op.undone_by = Some(by);
            *value = serde_json::to_value(op)?;
            return Ok(true);
        }
        let mut changed = false;
        match value {
            serde_json::Value::Array(values) => {
                for child in values {
                    changed |= self.scrub_recovery_value(child, rooted, target, by)?;
                }
            }
            serde_json::Value::Object(values) => {
                for child in values.values_mut() {
                    changed |= self.scrub_recovery_value(child, rooted, target, by)?;
                }
            }
            _ => {}
        }
        Ok(changed)
    }

    /// Apply one journal event to the in-memory state (model: `apply`).
    /// Mirrors what the live mutation did, minus side effects (archiving,
    /// redo stack, I/O); the redo stack is not persisted.
    fn apply_event(&mut self, event: Event) -> Result<()> {
        match event {
            Event::Snapshot(snapshot) => {
                if snapshot.version > SNAPSHOT_VERSION {
                    anyhow::bail!(
                        "Saved shell state has format version {}, newer than this vsh \
                         understands ({})",
                        snapshot.version,
                        SNAPSHOT_VERSION
                    );
                }
                self.history = snapshot.history;
                self.transactions = snapshot.transactions;
                self.active_transaction = snapshot.active_transaction;
                self.previous_dir = snapshot.previous_dir;
                self.journal_records = 0;
                return Ok(());
            }
            Event::Recorded { op, trim } => {
                if let Some(txn) = self.active_transaction.as_mut() {
                    if op.transaction_id == Some(txn.id) {
                        txn.operations.push(op.id);
                    }
                }
                self.history.push(op);
                let trim = trim.min(self.history.len());
                self.history.drain(0..trim);
            }
            Event::Undone { id, undone_by } => {
                if let Some(op) = self.history.iter_mut().rev().find(|o| o.id == id) {
                    if !op.undone {
                        op.undone = true;
                        op.undone_by = Some(undone_by);
                    }
                }
            }
            Event::Begun(txn) => {
                if self.active_transaction.is_none() {
                    self.active_transaction = Some(txn);
                }
            }
            Event::Committed => {
                if let Some(mut txn) = self.active_transaction.take() {
                    txn.committed = true;
                    self.transactions.push(txn);
                }
            }
            Event::RolledBack => {
                if let Some(txn) = self.active_transaction.take() {
                    Self::mark_rolled_back(&mut self.history, &txn);
                }
            }
            Event::PreviousDir(dir) => {
                self.previous_dir = dir;
            }
        }
        self.journal_records += 1;
        Ok(())
    }

    // =========================================================================
    // Variable Management
    // =========================================================================

    /// Set a shell variable (no undo tracking — use set_variable_tracked for reversibility)
    pub fn set_variable(&mut self, name: impl Into<String>, value: impl Into<String>) {
        self.variables
            .insert(name.into(), VariableValue::Scalar(value.into()));
    }

    /// Set a shell variable with undo tracking.
    ///
    /// Records the previous value (or absence) so the operation can be reversed.
    pub fn set_variable_tracked(&mut self, name: impl Into<String>, value: impl Into<String>) {
        let op = self.apply_set_variable(name.into(), VariableValue::Scalar(value.into()));
        self.record_variable_operation(op);
    }

    /// Set a variable and return the operation describing it, without
    /// recording it. The operation's undo data is the previous value (or its
    /// absence). Shared by [`Self::set_variable_tracked`] and redo, so both
    /// capture the same undo data.
    pub fn apply_set_variable(&mut self, name: String, value: VariableValue) -> Operation {
        self.apply_variable_state(name, Some(value))
    }

    /// Put a variable into the given state (`None` is not set) and return a
    /// `SetVariable` operation whose undo data is the state it replaced.
    /// Redo uses the `None` case for an assignment whose variable was no
    /// longer set when it was undone.
    pub fn apply_variable_state(
        &mut self,
        name: String,
        value: Option<VariableValue>,
    ) -> Operation {
        // Capture previous state for undo
        let previous = self.variables.get(&name).cloned();
        let undo_data = serde_json::to_vec(&previous).unwrap_or_default();

        match value {
            Some(value) => {
                self.variables.insert(name.clone(), value);
            }
            None => {
                self.variables.remove(&name);
            }
        }

        Operation::new(OperationType::SetVariable, name, None).with_undo_data(undo_data)
    }

    /// Record an operation on a variable. If the record cannot be saved
    /// that is only a warning: an assignment changes no file, and a script
    /// on a root the shell cannot write to must still be able to set its
    /// variables.
    fn record_variable_operation(&mut self, op: Operation) {
        if let Err(e) = self.record_operation(op) {
            eprintln!("{} {}", "Warning:".bright_yellow(), e);
        }
    }

    /// Unset a shell variable with undo tracking.
    pub fn unset_variable_tracked(&mut self, name: &str) {
        // Nothing to unset is a no-op with no record.
        if let Some(op) = self.apply_unset_variable(name) {
            self.record_variable_operation(op);
        }
    }

    /// Unset a variable and return the operation describing it, without
    /// recording it; `None` if the variable was not set. Shared by
    /// [`Self::unset_variable_tracked`] and redo.
    pub fn apply_unset_variable(&mut self, name: &str) -> Option<Operation> {
        // Capture previous state for undo
        let previous = self.variables.get(name).cloned();
        previous.as_ref()?;
        let undo_data = serde_json::to_vec(&previous).unwrap_or_default();

        // Perform the unset
        self.variables.remove(name);
        self.exported_vars.remove(name);

        Some(
            Operation::new(OperationType::UnsetVariable, name.to_string(), None)
                .with_undo_data(undo_data),
        )
    }

    /// The record of an `unset` that found the variable already not set:
    /// an `UnsetVariable` operation whose undo data says there is nothing to
    /// restore. The `unset` command records nothing in that case; redo needs
    /// a record, because it replaces the entry it took off the redo stack.
    pub fn apply_variable_absent(&mut self, name: &str) -> Operation {
        self.exported_vars.remove(name);
        let undo_data = serde_json::to_vec(&None::<VariableValue>).unwrap_or_default();
        Operation::new(OperationType::UnsetVariable, name.to_string(), None)
            .with_undo_data(undo_data)
    }

    /// Get a shell variable value (scalar only)
    /// Returns None if variable doesn't exist or is an array
    pub fn get_variable(&self, name: &str) -> Option<&str> {
        self.variables.get(name).and_then(|v| match v {
            VariableValue::Scalar(s) => Some(s.as_str()),
            VariableValue::Array(_) => None,
        })
    }

    /// Unset a shell variable
    pub fn unset_variable(&mut self, name: &str) {
        self.variables.remove(name);
        self.exported_vars.remove(name);
    }

    /// Get all scalar variables as (name, value) pairs
    pub fn get_all_variables(&self) -> Vec<(&str, String)> {
        self.variables
            .iter()
            .filter_map(|(k, v)| match v {
                VariableValue::Scalar(s) => Some((k.as_str(), s.clone())),
                VariableValue::Array(_) => None,
            })
            .collect()
    }

    /// Export a variable (make it available to child processes)
    pub fn export_variable(&mut self, name: impl Into<String>) {
        self.exported_vars.insert(name.into());
    }

    // ========================================================================
    // Array variable methods
    // ========================================================================

    /// Set an entire array variable
    pub fn set_array(&mut self, name: impl Into<String>, elements: Vec<String>) {
        let mut array = BTreeMap::new();
        for (index, value) in elements.into_iter().enumerate() {
            array.insert(index, value);
        }
        self.variables
            .insert(name.into(), VariableValue::Array(array));
    }

    /// Get a single array element by index
    /// Returns None if variable doesn't exist, is not an array, or index doesn't exist
    pub fn get_array_element(&self, name: &str, index: usize) -> Option<&str> {
        self.variables.get(name).and_then(|v| match v {
            VariableValue::Array(arr) => arr.get(&index).map(|s| s.as_str()),
            VariableValue::Scalar(_) => None,
        })
    }

    /// Get all array elements as a vector
    /// Returns None if variable doesn't exist or is not an array
    pub fn get_array_all(&self, name: &str) -> Option<Vec<&str>> {
        self.variables.get(name).and_then(|v| match v {
            VariableValue::Array(arr) => Some(arr.values().map(|s| s.as_str()).collect()),
            VariableValue::Scalar(_) => None,
        })
    }

    /// Set a single array element by index
    /// If the variable doesn't exist, creates a sparse array with just this element
    /// If the variable is a scalar, converts it to an array
    pub fn set_array_element(&mut self, name: impl Into<String>, index: usize, value: String) {
        let name = name.into();
        let mut array = match self.variables.get(&name) {
            Some(VariableValue::Array(arr)) => arr.clone(),
            Some(VariableValue::Scalar(_)) | None => BTreeMap::new(),
        };
        array.insert(index, value);
        self.variables.insert(name, VariableValue::Array(array));
    }

    /// Get the length of an array (number of elements)
    /// Returns 0 if variable doesn't exist or is a scalar
    pub fn get_array_length(&self, name: &str) -> usize {
        self.variables.get(name).map_or(0, |v| match v {
            VariableValue::Array(arr) => arr.len(),
            VariableValue::Scalar(_) => 0,
        })
    }

    /// Get all array indices
    /// Returns empty vector if variable doesn't exist or is a scalar
    pub fn get_array_indices(&self, name: &str) -> Vec<usize> {
        self.variables.get(name).map_or(Vec::new(), |v| match v {
            VariableValue::Array(arr) => arr.keys().copied().collect(),
            VariableValue::Scalar(_) => Vec::new(),
        })
    }

    /// Append elements to an array
    /// If variable doesn't exist, creates new array
    /// If variable is scalar, converts to array with scalar as index 0
    pub fn append_to_array(&mut self, name: impl Into<String>, elements: Vec<String>) {
        let name = name.into();
        let mut array = match self.variables.get(&name) {
            Some(VariableValue::Array(arr)) => arr.clone(),
            Some(VariableValue::Scalar(s)) => {
                // Convert scalar to array with value at index 0
                let mut map = BTreeMap::new();
                map.insert(0, s.clone());
                map
            }
            None => BTreeMap::new(),
        };

        // Find the next index (max index + 1, or 0 if empty)
        let next_index = array.keys().max().map(|&i| i + 1).unwrap_or(0);

        for (offset, value) in elements.into_iter().enumerate() {
            array.insert(next_index + offset, value);
        }

        self.variables.insert(name, VariableValue::Array(array));
    }

    /// Check if a variable is an array
    pub fn is_array(&self, name: &str) -> bool {
        self.variables
            .get(name)
            .is_some_and(|v| matches!(v, VariableValue::Array(_)))
    }

    // ========================================================================
    // End of array variable methods
    // ========================================================================

    /// Check if a variable is exported
    pub fn is_exported(&self, name: &str) -> bool {
        self.exported_vars.contains(name)
    }

    /// Get all exported variables as environment key-value pairs
    /// Arrays are exported as space-separated values (bash behavior)
    pub fn get_exported_env(&self) -> Vec<(String, String)> {
        self.exported_vars
            .iter()
            .filter_map(|name| {
                self.variables.get(name).map(|value| {
                    let string_value = match value {
                        VariableValue::Scalar(s) => s.clone(),
                        VariableValue::Array(arr) => {
                            // Join array elements with spaces (bash behavior)
                            arr.values().cloned().collect::<Vec<_>>().join(" ")
                        }
                    };
                    (name.clone(), string_value)
                })
            })
            .collect()
    }

    /// Set positional parameters ($1, $2, ...)
    pub fn set_positional_params(&mut self, params: Vec<String>) {
        self.positional_params = params;
    }

    /// Get a positional parameter by index (1-based: $1, $2, ...)
    pub fn get_positional_param(&self, index: usize) -> Option<&str> {
        if index == 0 {
            Some("vsh") // $0 is the shell name
        } else if index > 0 && index <= self.positional_params.len() {
            Some(&self.positional_params[index - 1])
        } else {
            None
        }
    }

    /// Get all positional parameters as separate words ($@)
    pub fn get_all_params_separate(&self) -> String {
        self.positional_params.join(" ")
    }

    /// Get all positional parameters as single word ($*)
    pub fn get_all_params_joined(&self) -> String {
        self.positional_params.join(" ")
    }

    /// Get count of positional parameters ($#)
    pub fn get_param_count(&self) -> usize {
        self.positional_params.len()
    }

    /// Get next unique FIFO ID for process substitution.
    ///
    /// Uses a process-wide atomic so that FIFO paths are unique across all
    /// `ShellState` instances in the same process (e.g. parallel test threads
    /// that share a PID). A per-state counter would collide under
    /// `cargo test`, since each test creates a fresh state whose counter
    /// starts at 0 while they all share the same PID in the FIFO path
    /// template `/tmp/vsh-fifo-<pid>-<id>`.
    pub fn next_fifo_id(&self) -> usize {
        use std::sync::atomic::{AtomicUsize, Ordering};
        static GLOBAL_FIFO_COUNTER: AtomicUsize = AtomicUsize::new(0);
        // Keep the per-state counter too so its semantics (monotonic per
        // state) are preserved for any caller that reads it directly.
        let _ = self.fifo_counter.fetch_add(1, Ordering::SeqCst);
        GLOBAL_FIFO_COUNTER.fetch_add(1, Ordering::SeqCst)
    }

    /// Get special variable value ($$, $?, $HOME, etc.)
    pub fn get_special_variable(&self, name: &str) -> Option<String> {
        match name {
            "?" => Some(self.last_exit_code.to_string()),
            "$" => Some(std::process::id().to_string()),
            "#" => Some(self.positional_params.len().to_string()),
            "@" => Some(self.get_all_params_separate()),
            "*" => Some(self.get_all_params_joined()),
            "0" => Some("vsh".to_string()),
            "HOME" => std::env::var("HOME").ok(),
            "PWD" => std::env::current_dir()
                .ok()
                .and_then(|p| p.to_str().map(String::from)),
            "USER" => std::env::var("USER").ok(),
            "PATH" => std::env::var("PATH").ok(),
            "SHELL" => Some("vsh".to_string()),
            _ => {
                // Check for positional parameter ($1, $2, ...)
                if let Ok(index) = name.parse::<usize>() {
                    self.get_positional_param(index).map(String::from)
                } else {
                    None
                }
            }
        }
    }

    /// Expand a variable reference ($VAR or ${VAR})
    pub fn expand_variable(&self, name: &str) -> String {
        // Try special variables first
        if let Some(value) = self.get_special_variable(name) {
            return value;
        }

        // Then user-defined variables
        self.get_variable(name).unwrap_or("").to_string()
    }
}

/// The journal file, inside the session root.
const JOURNAL_FILE_NAME: &str = ".vsh_state.journal";

/// The single-file state written before the journal existed.
const LEGACY_STATE_FILE_NAME: &str = ".vsh_state.json";

/// Layout version written into every snapshot record.
const SNAPSHOT_VERSION: u32 = 1;

/// Minimum number of journal records before the journal is rewritten as one
/// snapshot.
const JOURNAL_MIN_RECORDS: usize = 1024;

/// The whole persisted state (model: the `State` in a `snapshot` event).
/// A `.vsh_state.json` from before the journal has the same fields, without
/// `version`.
#[derive(Deserialize)]
struct Snapshot {
    #[serde(default)]
    version: u32,
    history: Vec<Operation>,
    transactions: Vec<Transaction>,
    active_transaction: Option<Transaction>,
    #[serde(default)]
    previous_dir: Option<PathBuf>,
}

/// Borrowing twin of [`Snapshot`], so a rewrite does not clone the whole
/// history first.
#[derive(Serialize)]
struct SnapshotRef<'a> {
    version: u32,
    history: &'a [Operation],
    transactions: &'a [Transaction],
    active_transaction: Option<&'a Transaction>,
    previous_dir: Option<&'a PathBuf>,
}

/// One journal record (model: `Event` in `proofs/agda/JournalReplay.agda`).
#[derive(Deserialize)]
enum Event {
    /// The whole state; what a journal rewrite leaves as its only record.
    Snapshot(Snapshot),
    /// An operation appended to the history, then the oldest `trim`
    /// operations dropped by the history size limit (0 when under it). One
    /// record, so a crash cannot keep the operation without its trim.
    Recorded {
        op: Operation,
        #[serde(default)]
        trim: usize,
    },
    /// An operation marked undone.
    Undone { id: Uuid, undone_by: Uuid },
    /// A transaction opened.
    Begun(Transaction),
    /// The open transaction committed.
    Committed,
    /// The open transaction rolled back: each of its operations not yet
    /// undone is marked undone by it, and it is closed.
    RolledBack,
    /// The directory `cd -` returns to, as set by `cd`.
    PreviousDir(Option<PathBuf>),
}

/// Borrowing twin of [`Event`]; serialises to the same shape.
#[derive(Serialize)]
enum EventRef<'a> {
    Snapshot(SnapshotRef<'a>),
    Recorded { op: &'a Operation, trim: usize },
    Undone { id: Uuid, undone_by: Uuid },
    Begun(&'a Transaction),
    Committed,
    RolledBack,
    PreviousDir(Option<&'a PathBuf>),
}

/// A mutation already applied to the state, to be persisted. It names the
/// event; [`ShellState::persist`] reads the data from the state.
enum Mutation {
    Recorded { trim: usize },
    Undone { id: Uuid, undone_by: Uuid },
    Begun,
    Committed,
    RolledBack,
    PreviousDir,
}

/// The framed journal record for `event`.
fn encode_event(event: &EventRef<'_>) -> Result<Vec<u8>> {
    let payload = serde_json::to_vec(event)?;
    Ok(journal::frame(&payload)?)
}

/// Append `event` to the journal and make it durable.
fn append_event(storage: &mut dyn Storage, event: &EventRef<'_>) -> Result<()> {
    let bytes = encode_event(event)?;
    storage.append(&bytes)?;
    storage.sync()?;
    Ok(())
}

/// Create `dir` and those of its ancestors that are missing, and make the
/// entry of each new directory durable by syncing the directory that holds
/// it.
///
/// Syncing a file, or the directory the file is in, does not make the
/// entry of a directory just created durable. Without this, a crash soon
/// after the shell made its root could take the root away, with every
/// record already reported saved in it.
///
/// Returns the directories that were synced, outermost first.
#[allow(
    clippy::disallowed_methods,
    reason = "bootstrap the session root before its capability can be opened"
)]
fn create_dir_durably(dir: &Path) -> std::io::Result<Vec<PathBuf>> {
    let mut missing = Vec::new();
    let mut next = Some(dir);
    while let Some(path) = next {
        if path.as_os_str().is_empty() || path.exists() {
            break;
        }
        missing.push(path);
        next = path.parent();
    }

    let mut synced = Vec::new();
    for path in missing.into_iter().rev() {
        match fs::create_dir(path) {
            Ok(()) => {}
            // Made by another process in the meantime. Its entry is synced
            // all the same.
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {}
            Err(e) => return Err(e),
        }
        let parent = match path.parent() {
            Some(parent) if !parent.as_os_str().is_empty() => parent,
            _ => Path::new("."),
        };
        if cfg!(unix) {
            fs::File::open(parent)?.sync_all()?;
            synced.push(parent.to_path_buf());
        }
    }
    Ok(synced)
}

/// Resolve `path` against the sandbox `root`, clamping any `..` traversal so
/// the result never escapes `root`.
///
/// A leading `/` is treated as relative to `root`; `.` components are dropped.
/// This is the single path-resolution rule shared by [`ShellState::resolve_path`]
/// and the precondition checks in [`crate::verification`].
pub fn resolve_under_root(root: &Path, path: &str) -> PathBuf {
    let raw = if let Some(stripped) = path.strip_prefix('/') {
        root.join(stripped)
    } else {
        root.join(path)
    };
    normalise_within(root, &raw)
}

/// Resolve the relative `path` against `base`, a directory inside the
/// sandbox `root`, under the same rule as [`resolve_under_root`].
///
/// `base` is joined as the path it is. Its name may hold bytes that are not
/// text, which writing it out as text and reading it back would change.
pub fn resolve_under_base(root: &Path, base: &Path, path: &str) -> PathBuf {
    normalise_within(root, &base.join(path))
}

/// Drop `.` components and apply `..` components of `raw`, never going above
/// `root`.
fn normalise_within(root: &Path, raw: &Path) -> PathBuf {
    // Normalize path components to prevent traversal via ..
    let mut normalized = PathBuf::new();
    for component in raw.components() {
        match component {
            std::path::Component::ParentDir => {
                // Only pop if we're still within the sandbox root
                if normalized.starts_with(root) && normalized != root {
                    normalized.pop();
                }
                // If popping would escape root, silently clamp to root
            }
            std::path::Component::CurDir => {
                // Skip . components
            }
            other => {
                normalized.push(other);
            }
        }
    }

    // Final safety check: ensure result is within sandbox
    if !normalized.starts_with(root) {
        root.to_path_buf()
    } else {
        normalized
    }
}

/// Replace the file at `path` with `bytes`, so that it holds its old bytes
/// or the new ones, after a crash too, and never a mix of the two.
///
/// The bytes go to a new file beside `path`, created exclusively. A name
/// that already exists is never opened, so a symbolic link planted there
/// is not followed and nothing elsewhere is written through it. The new
/// file is synced and renamed over `path`, and the directory is synced so
/// that the rename is kept.
#[allow(
    clippy::disallowed_methods,
    reason = "the shell's own history, by its path in the session root: hole q, closed when C3 moves it out of the tree (OD-57)"
)]
fn replace_durably(path: &Path, bytes: &[u8]) -> std::io::Result<()> {
    use std::io::{Error, ErrorKind, Write};
    use std::sync::atomic::{AtomicUsize, Ordering};

    // Names already taken are skipped. A few tries is enough: the counter
    // and the process id make a clash with this shell's own files rare.
    const TRIES: usize = 16;
    static NEXT: AtomicUsize = AtomicUsize::new(0);

    let directory = path
        .parent()
        .filter(|parent| !parent.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let name = path
        .file_name()
        .ok_or_else(|| Error::new(ErrorKind::InvalidInput, "the path names no file"))?;
    let mut tries = 0;
    let (temporary, mut file) = loop {
        let mut candidate = name.to_os_string();
        candidate.push(format!(
            ".{}.{}.tmp",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        let candidate = directory.join(candidate);
        match fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&candidate)
        {
            Ok(file) => break (candidate, file),
            Err(e) if e.kind() == ErrorKind::AlreadyExists && tries + 1 < TRIES => tries += 1,
            Err(e) => return Err(e),
        }
    };
    let replaced = file
        .write_all(bytes)
        .and_then(|()| file.sync_all())
        .and_then(|()| fs::rename(&temporary, path));
    if let Err(e) = replaced {
        // The new file is this shell's own until it is renamed.
        let _ = fs::remove_file(&temporary);
        return Err(e);
    }
    fs::File::open(directory)?.sync_all()
}

#[cfg(test)]
mod replace_durably_tests {
    use super::*;

    /// A replacement that cannot be renamed into place fails, and leaves no
    /// new file behind.
    #[test]
    fn a_failed_replacement_leaves_nothing_behind() {
        let temp = tempfile::tempdir().unwrap();
        let target = temp.path().join("taken");
        // A file cannot be renamed over a directory.
        fs::create_dir(&target).unwrap();

        assert!(replace_durably(&target, b"new").is_err());

        let names: Vec<_> = fs::read_dir(temp.path())
            .unwrap()
            .map(|entry| entry.unwrap().file_name())
            .collect();
        assert_eq!(names, vec![std::ffi::OsString::from("taken")]);
    }

    /// A symbolic link at the path itself is replaced by the new file. The
    /// file it pointed to is not written.
    #[cfg(unix)]
    #[test]
    fn a_link_at_the_path_is_replaced_not_followed() {
        let temp = tempfile::tempdir().unwrap();
        let victim = temp.path().join("victim");
        fs::write(&victim, b"VICTIM").unwrap();
        let target = temp.path().join("saved");
        std::os::unix::fs::symlink(&victim, &target).unwrap();

        replace_durably(&target, b"new").unwrap();

        assert_eq!(fs::read(&victim).unwrap(), b"VICTIM");
        assert!(!fs::symlink_metadata(&target)
            .unwrap()
            .file_type()
            .is_symlink());
        assert_eq!(fs::read(&target).unwrap(), b"new");
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A hardware erase names a device, not a file under the session root.
    /// Its record keeps that name. It used to be rewritten as `dev/nvme0n1`.
    #[test]
    fn test_a_hardware_erase_record_keeps_its_device_name() {
        let root = tempfile::tempdir().unwrap();
        let mut state = ShellState::new(root.path().to_str().unwrap()).unwrap();

        state
            .record_operation(Operation::new(
                OperationType::HardwareErase,
                "/dev/nvme0n1".to_string(),
                None,
            ))
            .unwrap();

        assert_eq!(state.history.last().unwrap().path, "/dev/nvme0n1");
    }

    /// Scrubbing an obliterated directory reaches what is inside it and
    /// nothing else: not a neighbour whose name only starts the same way.
    #[test]
    fn test_scrub_reaches_what_is_inside_the_directory_and_nothing_else() {
        let root = tempfile::tempdir().unwrap();
        let mut state = ShellState::new(root.path().to_str().unwrap()).unwrap();
        for path in ["dir", "dir/f", "dir/deep/g", "directory/h", "dir2"] {
            state
                .record_rooted_operation(
                    Operation::new(OperationType::DeleteFile, path.to_string(), None)
                        .with_undo_data(b"content".to_vec()),
                )
                .unwrap();
        }

        state.scrub_obliterated("dir", Uuid::new_v4());

        let kept: Vec<&str> = state
            .history
            .iter()
            .filter(|op| op.undo_data.is_some())
            .map(|op| op.path.as_str())
            .collect();
        assert_eq!(kept, ["directory/h", "dir2"]);
    }

    /// A record of a write made through a link holds the bytes of the
    /// link's target, under the link's name. Obliterating the target must
    /// reach it. A record about the link itself (making it, removing it)
    /// is about the link, and stays.
    #[cfg(unix)]
    #[test]
    fn test_scrub_reaches_content_recorded_under_a_link_to_the_file() {
        let root = tempfile::tempdir().unwrap();
        let mut state = ShellState::new(root.path().to_str().unwrap()).unwrap();
        fs::write(root.path().join("real"), "now").unwrap();
        std::os::unix::fs::symlink("real", root.path().join("alias")).unwrap();
        for op_type in [
            OperationType::FileTruncated,
            OperationType::Symlink,
            OperationType::Unlink,
        ] {
            state
                .record_rooted_operation(
                    Operation::new(op_type, "alias".to_string(), None)
                        .with_undo_data(b"data".to_vec()),
                )
                .unwrap();
        }

        state.scrub_obliterated("real", Uuid::new_v4());

        let kept: Vec<OperationType> = state
            .history
            .iter()
            .filter(|op| op.undo_data.is_some())
            .map(|op| op.op_type)
            .collect();
        assert_eq!(kept, [OperationType::Symlink, OperationType::Unlink]);
    }

    #[test]
    fn test_operation_inverse() {
        assert_eq!(OperationType::Mkdir.inverse(), Some(OperationType::Rmdir));
        assert_eq!(OperationType::Rmdir.inverse(), Some(OperationType::Mkdir));
    }

    #[test]
    fn test_state_new() {
        let state = ShellState::new("/tmp/vsh_test").unwrap();
        assert!(state.root.exists());
    }

    // ========================================================================
    // Array variable tests
    // ========================================================================

    #[test]
    fn test_set_array() {
        let mut state = ShellState::new("/tmp/vsh_array_test_1").unwrap();
        let elements = vec!["one".to_string(), "two".to_string(), "three".to_string()];
        state.set_array("arr", elements);

        assert!(state.is_array("arr"));
        assert_eq!(state.get_array_length("arr"), 3);
    }

    #[test]
    fn test_get_array_element() {
        let mut state = ShellState::new("/tmp/vsh_array_test_2").unwrap();
        state.set_array("arr", vec!["first".to_string(), "second".to_string()]);

        assert_eq!(state.get_array_element("arr", 0), Some("first"));
        assert_eq!(state.get_array_element("arr", 1), Some("second"));
        assert_eq!(state.get_array_element("arr", 2), None);
    }

    #[test]
    fn test_get_array_all() {
        let mut state = ShellState::new("/tmp/vsh_array_test_3").unwrap();
        state.set_array(
            "arr",
            vec!["a".to_string(), "b".to_string(), "c".to_string()],
        );

        let all = state.get_array_all("arr").unwrap();
        assert_eq!(all, vec!["a", "b", "c"]);
    }

    #[test]
    fn test_set_array_element_new() {
        let mut state = ShellState::new("/tmp/vsh_array_test_4").unwrap();
        state.set_array_element("arr", 0, "first".to_string());
        state.set_array_element("arr", 1, "second".to_string());

        assert_eq!(state.get_array_element("arr", 0), Some("first"));
        assert_eq!(state.get_array_element("arr", 1), Some("second"));
        assert_eq!(state.get_array_length("arr"), 2);
    }

    #[test]
    fn test_set_array_element_sparse() {
        let mut state = ShellState::new("/tmp/vsh_array_test_5").unwrap();
        state.set_array_element("arr", 0, "zero".to_string());
        state.set_array_element("arr", 100, "hundred".to_string());

        assert_eq!(state.get_array_element("arr", 0), Some("zero"));
        assert_eq!(state.get_array_element("arr", 100), Some("hundred"));
        assert_eq!(state.get_array_element("arr", 50), None);
        assert_eq!(state.get_array_length("arr"), 2); // Only 2 elements, not 101
    }

    #[test]
    fn test_set_array_element_overwrite() {
        let mut state = ShellState::new("/tmp/vsh_array_test_6").unwrap();
        state.set_array("arr", vec!["old".to_string()]);
        state.set_array_element("arr", 0, "new".to_string());

        assert_eq!(state.get_array_element("arr", 0), Some("new"));
    }

    #[test]
    fn test_get_array_indices() {
        let mut state = ShellState::new("/tmp/vsh_array_test_7").unwrap();
        state.set_array_element("arr", 0, "a".to_string());
        state.set_array_element("arr", 2, "c".to_string());
        state.set_array_element("arr", 5, "f".to_string());

        let indices = state.get_array_indices("arr");
        assert_eq!(indices, vec![0, 2, 5]);
    }

    #[test]
    fn test_append_to_array() {
        let mut state = ShellState::new("/tmp/vsh_array_test_8").unwrap();
        state.set_array("arr", vec!["one".to_string(), "two".to_string()]);
        state.append_to_array("arr", vec!["three".to_string(), "four".to_string()]);

        assert_eq!(state.get_array_length("arr"), 4);
        assert_eq!(state.get_array_element("arr", 2), Some("three"));
        assert_eq!(state.get_array_element("arr", 3), Some("four"));
    }

    #[test]
    fn test_append_to_empty_array() {
        let mut state = ShellState::new("/tmp/vsh_array_test_9").unwrap();
        state.append_to_array("arr", vec!["first".to_string()]);

        assert_eq!(state.get_array_element("arr", 0), Some("first"));
        assert_eq!(state.get_array_length("arr"), 1);
    }

    #[test]
    fn test_append_to_scalar_converts() {
        let mut state = ShellState::new("/tmp/vsh_array_test_10").unwrap();
        state.set_variable("var", "scalar");
        state.append_to_array("var", vec!["new".to_string()]);

        assert!(state.is_array("var"));
        assert_eq!(state.get_array_element("var", 0), Some("scalar"));
        assert_eq!(state.get_array_element("var", 1), Some("new"));
    }

    #[test]
    fn test_scalar_and_array_separation() {
        let mut state = ShellState::new("/tmp/vsh_array_test_11").unwrap();
        state.set_variable("scalar", "value");
        state.set_array("arr", vec!["elem".to_string()]);

        // Scalar returns Some
        assert_eq!(state.get_variable("scalar"), Some("value"));
        // Array returns None for get_variable
        assert_eq!(state.get_variable("arr"), None);
        // Scalar returns None for get_array_element
        assert_eq!(state.get_array_element("scalar", 0), None);
    }

    #[test]
    fn test_unset_array() {
        let mut state = ShellState::new("/tmp/vsh_array_test_12").unwrap();
        state.set_array("arr", vec!["elem".to_string()]);
        assert!(state.is_array("arr"));

        state.unset_variable("arr");
        assert!(!state.is_array("arr"));
        assert_eq!(state.get_array_length("arr"), 0);
    }

    #[test]
    fn test_export_array() {
        let mut state = ShellState::new("/tmp/vsh_array_test_13").unwrap();
        state.set_array(
            "arr",
            vec!["one".to_string(), "two".to_string(), "three".to_string()],
        );
        state.export_variable("arr");

        let exported = state.get_exported_env();
        let arr_export = exported.iter().find(|(k, _)| k == "arr");
        assert!(arr_export.is_some());
        assert_eq!(arr_export.unwrap().1, "one two three");
    }

    #[test]
    fn test_is_array() {
        let mut state = ShellState::new("/tmp/vsh_array_test_14").unwrap();
        state.set_variable("scalar", "value");
        state.set_array("arr", vec!["elem".to_string()]);

        assert!(!state.is_array("scalar"));
        assert!(state.is_array("arr"));
        assert!(!state.is_array("nonexistent"));
    }

    #[test]
    fn test_get_array_length_scalar() {
        let mut state = ShellState::new("/tmp/vsh_array_test_15").unwrap();
        state.set_variable("scalar", "value");

        assert_eq!(state.get_array_length("scalar"), 0);
        assert_eq!(state.get_array_length("nonexistent"), 0);
    }

    #[test]
    fn test_get_array_all_nonexistent() {
        let state = ShellState::new("/tmp/vsh_array_test_16").unwrap();
        assert_eq!(state.get_array_all("nonexistent"), None);
    }

    #[test]
    fn test_get_array_all_scalar() {
        let mut state = ShellState::new("/tmp/vsh_array_test_17").unwrap();
        state.set_variable("scalar", "value");
        assert_eq!(state.get_array_all("scalar"), None);
    }

    #[test]
    fn test_empty_array() {
        let mut state = ShellState::new("/tmp/vsh_array_test_18").unwrap();
        state.set_array("arr", vec![]);

        assert!(state.is_array("arr"));
        assert_eq!(state.get_array_length("arr"), 0);
        assert_eq!(state.get_array_all("arr").unwrap(), Vec::<&str>::new());
        assert_eq!(state.get_array_indices("arr"), Vec::<usize>::new());
    }

    #[test]
    fn test_array_with_empty_strings() {
        let mut state = ShellState::new("/tmp/vsh_array_test_19").unwrap();
        state.set_array(
            "arr",
            vec!["".to_string(), "nonempty".to_string(), "".to_string()],
        );

        assert_eq!(state.get_array_length("arr"), 3);
        assert_eq!(state.get_array_element("arr", 0), Some(""));
        assert_eq!(state.get_array_element("arr", 1), Some("nonempty"));
        assert_eq!(state.get_array_element("arr", 2), Some(""));
    }

    #[test]
    fn test_variable_value_scalar() {
        let val = VariableValue::Scalar("test".to_string());
        match val {
            VariableValue::Scalar(s) => assert_eq!(s, "test"),
            _ => panic!("Expected Scalar variant"),
        }
    }

    #[test]
    fn test_variable_value_array() {
        let mut map = BTreeMap::new();
        map.insert(0, "first".to_string());
        map.insert(1, "second".to_string());
        let val = VariableValue::Array(map.clone());

        match val {
            VariableValue::Array(arr) => assert_eq!(arr, map),
            _ => panic!("Expected Array variant"),
        }
    }

    #[test]
    fn test_backward_compatibility() {
        // Test that old scalar variable usage still works
        let mut state = ShellState::new("/tmp/vsh_array_test_20").unwrap();

        // set_variable should create scalar
        state.set_variable("name", "value");
        assert_eq!(state.get_variable("name"), Some("value"));
        assert!(!state.is_array("name"));

        // expand_variable should work
        assert_eq!(state.expand_variable("name"), "value");
    }

    // ========================================================================
    // Tracked variable operation tests (undo/redo)
    // ========================================================================

    #[test]
    fn test_set_variable_tracked_records_operation() {
        // A fresh directory: these tests record an operation, which is saved.
        let root = persisted_root();
        let mut state = reopen(&root);
        state.set_variable_tracked("FOO", "bar");

        assert_eq!(state.get_variable("FOO"), Some("bar"));
        // Should have recorded a SetVariable operation
        assert!(!state.history.is_empty());
        let last_op = state.history.last().unwrap();
        assert_eq!(last_op.op_type, OperationType::SetVariable);
        assert_eq!(last_op.path, "FOO");
    }

    #[test]
    fn test_set_variable_tracked_captures_previous() {
        // A fresh directory: these tests record an operation, which is saved.
        let root = persisted_root();
        let mut state = reopen(&root);
        // Set initial value
        state.set_variable("FOO", "old_value");
        // Now track-set a new value
        state.set_variable_tracked("FOO", "new_value");

        assert_eq!(state.get_variable("FOO"), Some("new_value"));
        // undo_data should contain the previous value
        let last_op = state.history.last().unwrap();
        let previous: Option<VariableValue> =
            serde_json::from_slice(last_op.undo_data.as_ref().unwrap()).unwrap();
        assert_eq!(
            previous,
            Some(VariableValue::Scalar("old_value".to_string()))
        );
    }

    #[test]
    fn test_set_variable_tracked_new_var_captures_none() {
        // A fresh directory: these tests record an operation, which is saved.
        let root = persisted_root();
        let mut state = reopen(&root);
        state.set_variable_tracked("NEW_VAR", "value");

        let last_op = state.history.last().unwrap();
        let previous: Option<VariableValue> =
            serde_json::from_slice(last_op.undo_data.as_ref().unwrap()).unwrap();
        assert_eq!(previous, None);
    }

    #[test]
    fn test_unset_variable_tracked_records_operation() {
        // A fresh directory: these tests record an operation, which is saved.
        let root = persisted_root();
        let mut state = reopen(&root);
        state.set_variable("FOO", "bar");
        state.unset_variable_tracked("FOO");

        assert_eq!(state.get_variable("FOO"), None);
        let last_op = state.history.last().unwrap();
        assert_eq!(last_op.op_type, OperationType::UnsetVariable);
        assert_eq!(last_op.path, "FOO");
    }

    #[test]
    fn test_unset_variable_tracked_noop_for_nonexistent() {
        let mut state = ShellState::new("/tmp/vsh_tracked_var_5").unwrap();
        let history_len = state.history.len();
        state.unset_variable_tracked("NONEXISTENT");

        // Should not record anything
        assert_eq!(state.history.len(), history_len);
    }

    #[test]
    fn test_operation_type_set_variable_inverse() {
        assert_eq!(
            OperationType::SetVariable.inverse(),
            Some(OperationType::SetVariable)
        );
        assert_eq!(
            OperationType::UnsetVariable.inverse(),
            Some(OperationType::SetVariable)
        );
    }

    // ========================================================================
    // chmod/chown operation type tests
    // ========================================================================

    #[test]
    fn test_chmod_inverse() {
        assert_eq!(OperationType::Chmod.inverse(), Some(OperationType::Chmod));
    }

    #[test]
    fn test_chown_inverse() {
        assert_eq!(OperationType::Chown.inverse(), Some(OperationType::Chown));
    }

    #[test]
    fn test_chmod_display() {
        assert_eq!(format!("{}", OperationType::Chmod), "chmod");
    }

    #[test]
    fn test_chown_display() {
        assert_eq!(format!("{}", OperationType::Chown), "chown");
    }

    // ========================================================================
    // Persistence: the journal
    // ========================================================================

    use crate::journal::SimStorage;

    fn persisted_root() -> tempfile::TempDir {
        let root = tempfile::TempDir::new().unwrap();
        drop(reopen(&root));
        root
    }

    fn reopen(root: &tempfile::TempDir) -> ShellState {
        ShellState::new(root.path().to_str().unwrap()).unwrap()
    }

    fn restart(root: &tempfile::TempDir, previous: &mut ShellState) -> ShellState {
        previous.session.take();
        reopen(root)
    }

    fn journal_path(root: &tempfile::TempDir) -> PathBuf {
        crate::session_state::SessionState::directory_for(root.path())
            .unwrap()
            .join(JOURNAL_FILE_NAME)
    }

    /// The payloads of the records in the journal file, as text.
    fn journal_records(root: &tempfile::TempDir) -> Vec<String> {
        let bytes = fs::read(journal_path(root)).unwrap();
        let decoded = journal::decode(&bytes);
        assert_eq!(decoded.accepted, bytes.len(), "journal should be clean");
        decoded
            .records
            .iter()
            .map(|payload| String::from_utf8(payload.to_vec()).unwrap())
            .collect()
    }

    /// A state on simulated storage, and a handle to that storage.
    fn sim_state(root: &tempfile::TempDir) -> (ShellState, SimStorage) {
        let storage = SimStorage::new();
        let state =
            ShellState::with_storage(root.path().to_str().unwrap(), Box::new(storage.clone()))
                .unwrap();
        (state, storage)
    }

    /// A state loaded from simulated storage holding `bytes`.
    fn sim_reopen(root: &tempfile::TempDir, bytes: Vec<u8>) -> Result<ShellState> {
        ShellState::with_storage(
            root.path().to_str().unwrap(),
            Box::new(SimStorage::with_contents(bytes)),
        )
    }

    /// Record an operation on `path`. Some tests make the storage refuse
    /// the write and then check what the next write does, so a record that
    /// cannot be saved is not a failure here.
    fn record(state: &mut ShellState, path: &str) -> Uuid {
        let op = Operation::new(OperationType::CreateFile, path.to_string(), None);
        let id = op.id;
        let _ = state.record_operation(op);
        id
    }

    fn summary(state: &ShellState) -> Vec<(Uuid, bool, Option<Uuid>)> {
        state
            .history
            .iter()
            .map(|op| (op.id, op.undone, op.undone_by))
            .collect()
    }

    #[test]
    fn test_journal_replay_restores_history_and_undo_marks() {
        let root = persisted_root();
        let mut state = reopen(&root);
        record(&mut state, "a");
        let b = record(&mut state, "b");
        record(&mut state, "c");
        state.mark_undone(b, Uuid::new_v4()).unwrap();

        // One record per mutation, and no other state file.
        assert_eq!(journal_records(&root).len(), 4);
        assert!(!root.path().join(LEGACY_STATE_FILE_NAME).exists());

        let reloaded = restart(&root, &mut state);
        assert_eq!(summary(&reloaded), summary(&state));
    }

    #[test]
    fn test_journal_is_rewritten_as_one_snapshot_and_reloads() {
        let root = persisted_root();
        let mut state = reopen(&root);
        for i in 0..(JOURNAL_MIN_RECORDS + 10) {
            record(&mut state, &format!("f{i}"));
        }
        assert!(state.journal_records < JOURNAL_MIN_RECORDS);
        let records = journal_records(&root);
        assert!(
            records.len() < JOURNAL_MIN_RECORDS,
            "journal should be compact"
        );
        assert!(records[0].starts_with("{\"Snapshot\""));

        let reloaded = restart(&root, &mut state);
        assert_eq!(summary(&reloaded), summary(&state));
    }

    #[test]
    fn test_journal_replays_history_trim() {
        let root = persisted_root();
        let mut state = reopen(&root);
        state.max_history_size = Some(3);
        for i in 0..5 {
            record(&mut state, &format!("f{i}"));
        }
        assert_eq!(state.history.len(), 3);

        // The reopened state has the default (larger) limit, so the trim must
        // come from the journal, not from re-applying a limit.
        let reloaded = restart(&root, &mut state);
        assert_eq!(summary(&reloaded), summary(&state));
    }

    #[test]
    fn test_record_and_trim_share_one_record() {
        let root = persisted_root();
        let mut state = reopen(&root);
        state.max_history_size = Some(3);
        for i in 0..5 {
            record(&mut state, &format!("f{i}"));
        }
        // One record per operation: no trim can be split from its record.
        let records = journal_records(&root);
        assert_eq!(records.len(), 5);
        assert!(records[4].contains("\"trim\":1"));
    }

    /// An interrupted write leaves part of a record at the end of the file.
    fn append_torn_record(root: &tempfile::TempDir) -> Vec<u8> {
        use std::io::Write;
        let whole = journal::frame(b"{\"Recorded\":{\"op\":{\"path\":\"caf\xC3\xA9\"}}}").unwrap();
        let torn = whole[..whole.len() - 5].to_vec();
        let mut file = fs::OpenOptions::new()
            .append(true)
            .open(journal_path(root))
            .unwrap();
        file.write_all(&torn).unwrap();
        torn
    }

    #[test]
    fn test_torn_tail_is_set_aside_and_ignored() {
        let root = persisted_root();
        let mut state = reopen(&root);
        record(&mut state, "a");
        record(&mut state, "b");
        let torn = append_torn_record(&root);

        let reloaded = restart(&root, &mut state);
        assert_eq!(summary(&reloaded), summary(&state));

        // The journal is clean again, and the torn bytes were kept.
        assert_eq!(journal_records(&root).len(), 2);
        let aside: Vec<PathBuf> =
            fs::read_dir(crate::session_state::SessionState::directory_for(root.path()).unwrap())
                .unwrap()
                .map(|entry| entry.unwrap().path())
                .filter(|path| path.to_string_lossy().contains(".rejected."))
                .collect();
        assert_eq!(aside.len(), 1);
        assert_eq!(fs::read(&aside[0]).unwrap(), torn);
    }

    #[test]
    fn test_operations_after_torn_tail_survive_reload() {
        let root = persisted_root();
        let mut state = reopen(&root);
        record(&mut state, "a");
        append_torn_record(&root);

        // The restarted shell keeps working after the crash...
        let mut restarted = restart(&root, &mut state);
        record(&mut restarted, "b");
        record(&mut restarted, "c");

        // ...and those later operations must not hide behind the torn record.
        let reloaded = restart(&root, &mut restarted);
        assert_eq!(reloaded.history.len(), 3);
        assert_eq!(summary(&reloaded), summary(&restarted));
    }

    #[cfg(unix)]
    #[test]
    fn test_journal_file_is_private() {
        use std::os::unix::fs::PermissionsExt;
        let root = persisted_root();
        let mut state = reopen(&root);
        record(&mut state, "a");
        state.compact_journal().unwrap();
        record(&mut state, "b");
        let mode = fs::metadata(journal_path(&root))
            .unwrap()
            .permissions()
            .mode()
            & 0o777;
        assert_eq!(mode, 0o600);
    }

    #[test]
    fn test_previous_dir_survives_reload() {
        let root = persisted_root();
        let mut state = reopen(&root);
        record(&mut state, "a");
        state.set_previous_dir(PathBuf::from("/tmp/elsewhere"));

        let reloaded = restart(&root, &mut state);
        assert_eq!(
            reloaded.previous_dir.as_deref(),
            Some(Path::new("/tmp/elsewhere"))
        );
    }

    #[test]
    fn test_transaction_boundaries_are_journal_records() {
        let root = persisted_root();
        let mut state = reopen(&root);
        let txn = state.begin_transaction("t").unwrap();
        let a = record(&mut state, "a");
        state.commit_transaction().unwrap();

        // Begin, record and commit are three appended records: no rewrite.
        let records = journal_records(&root);
        assert_eq!(records.len(), 3);
        assert!(records[0].starts_with("{\"Begun\""));
        assert_eq!(records[2], "\"Committed\"");

        let reloaded = restart(&root, &mut state);
        assert!(reloaded.active_transaction.is_none());
        assert_eq!(reloaded.transactions.len(), 1);
        assert_eq!(reloaded.transactions[0].id, txn);
        assert!(reloaded.transactions[0].committed);
        assert_eq!(reloaded.transactions[0].operations, vec![a]);
        assert_eq!(summary(&reloaded), summary(&state));
    }

    #[test]
    fn test_rolled_back_transaction_is_closed_and_its_operations_undone() {
        let root = persisted_root();
        let mut state = reopen(&root);
        let before = record(&mut state, "before");
        let txn = state.begin_transaction("t").unwrap();
        let a = record(&mut state, "a");
        let b = record(&mut state, "b");
        let undo = Uuid::new_v4();
        state.mark_undone(b, undo).unwrap();
        state.abort_transaction();

        assert!(state.active_transaction.is_none());
        assert_eq!(
            summary(&state),
            vec![
                (before, false, None),
                (a, true, Some(txn)),
                // Already undone inside the transaction: keeps its first mark.
                (b, true, Some(undo)),
            ]
        );
        assert!(state
            .last_n_undoable(usize::MAX)
            .iter()
            .all(|op| op.id == before));

        let reloaded = restart(&root, &mut state);
        assert!(reloaded.active_transaction.is_none());
        assert_eq!(summary(&reloaded), summary(&state));
    }

    #[test]
    fn test_unknown_record_is_an_error_and_nothing_is_overwritten() {
        let root = persisted_root();
        let (mut state, storage) = sim_state(&root);
        record(&mut state, "a");
        let mut bytes = storage.point().durable;
        journal::write_frame(&mut bytes, b"{\"FromTheFuture\":1}").unwrap();

        let storage = SimStorage::with_contents(bytes.clone());
        let opened =
            ShellState::with_storage(root.path().to_str().unwrap(), Box::new(storage.clone()));
        let message = format!("{:#}", opened.err().expect("load must fail"));
        assert!(
            message.contains("record 2 is not a known event"),
            "{message}"
        );
        assert_eq!(storage.point().durable, bytes, "storage must be untouched");
        assert!(storage.trace().is_empty());
    }

    #[test]
    fn test_damaged_record_is_an_error_and_nothing_is_overwritten() {
        let root = persisted_root();
        let (mut state, storage) = sim_state(&root);
        record(&mut state, "a");
        record(&mut state, "b");
        record(&mut state, "c");
        let good = storage.point().durable;

        // Flip a bit in the middle record's payload. The third record is
        // still intact after it.
        let first_len =
            journal::decode(&good).records[0].len() + journal::HEADER_LEN + journal::SUM_LEN;
        let mut damaged = good.clone();
        damaged[first_len + journal::HEADER_LEN + 3] ^= 0x01;

        let storage = SimStorage::with_contents(damaged.clone());
        let opened =
            ShellState::with_storage(root.path().to_str().unwrap(), Box::new(storage.clone()));
        let message = format!("{:#}", opened.err().expect("load must fail"));
        assert!(
            message.contains("record 2 fails its integrity check"),
            "{message}"
        );
        assert_eq!(
            storage.point().durable,
            damaged,
            "storage must be untouched"
        );
        assert!(storage.trace().is_empty());
        assert!(storage.set_aside_bytes().is_empty());
    }

    /// A length field changed so that the record seems to run past the end
    /// of the file. Without a check on the length this looked like an
    /// interrupted write: every record from there on was set aside and the
    /// shell started with a shorter history, or an empty one.
    #[test]
    fn test_a_changed_length_is_damage_and_not_an_interrupted_write() {
        let root = persisted_root();
        let (mut state, storage) = sim_state(&root);
        record(&mut state, "a");
        record(&mut state, "b");
        record(&mut state, "c");
        let good = storage.point().durable;
        let first_len =
            journal::decode(&good).records[0].len() + journal::HEADER_LEN + journal::SUM_LEN;

        // The first record and the second, each with one high bit of its
        // length set, so the declared end is far past the end of the file.
        for (start, record_number) in [(0, 1), (first_len, 2)] {
            let mut damaged = good.clone();
            damaged[start + journal::LENGTH_FIELD_LEN - 1] ^= 0x40;

            let storage = SimStorage::with_contents(damaged.clone());
            let opened =
                ShellState::with_storage(root.path().to_str().unwrap(), Box::new(storage.clone()));
            let message = format!("{:#}", opened.err().expect("load must fail"));
            assert!(
                message.contains(&format!("record {record_number} fails its integrity check")),
                "{message}"
            );
            assert_eq!(
                storage.point().durable,
                damaged,
                "storage must be untouched"
            );
            assert!(storage.trace().is_empty());
            assert!(storage.set_aside_bytes().is_empty());
        }
    }

    #[cfg(unix)]
    #[test]
    fn test_legacy_state_file_that_is_a_symlink_or_fifo_is_refused() {
        let root = persisted_root();
        let legacy = root.path().join(LEGACY_STATE_FILE_NAME);

        // A symlink to a real state file elsewhere is not followed.
        let elsewhere = root.path().join("elsewhere.json");
        fs::write(&elsewhere, LEGACY_STATE).unwrap();
        std::os::unix::fs::symlink(&elsewhere, &legacy).unwrap();
        assert!(ShellState::new(root.path().to_str().unwrap()).is_err());
        assert!(!journal_path(&root).exists());
        fs::remove_file(&legacy).unwrap();

        // A FIFO is refused without waiting for a writer.
        nix::unistd::mkfifo(&legacy, nix::sys::stat::Mode::S_IRWXU).unwrap();
        let root_path = root.path().to_str().unwrap().to_string();
        let (done, finished) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            let _ = done.send(ShellState::new(&root_path).is_err());
        });
        let refused = finished
            .recv_timeout(std::time::Duration::from_secs(10))
            .expect("opening the shell must not block on a FIFO");
        assert!(refused);
    }

    #[cfg(unix)]
    #[test]
    fn test_legacy_state_file_is_made_private_before_it_is_kept() {
        use std::os::unix::fs::PermissionsExt;
        let root = persisted_root();
        let legacy = root.path().join(LEGACY_STATE_FILE_NAME);
        fs::write(&legacy, LEGACY_STATE).unwrap();
        fs::set_permissions(&legacy, fs::Permissions::from_mode(0o644)).unwrap();

        reopen(&root);
        let migrated = crate::session_state::SessionState::directory_for(root.path())
            .unwrap()
            .join(".vsh_state.json.migrated");
        let mode = fs::metadata(migrated).unwrap().permissions().mode() & 0o777;
        assert_eq!(mode, 0o600);
    }

    /// A root the shell has to make is made one level at a time, and the
    /// directory holding each new level is synced. Which directories are
    /// synced is what this checks; that a sync survives a power loss is
    /// the operating system's part. A directory is synced on Unix only, so
    /// elsewhere the root is made and nothing is synced.
    #[test]
    fn test_a_new_root_is_made_durable_level_by_level() {
        let base = tempfile::tempdir().unwrap();
        let root = base.path().join("a").join("b").join("c");

        let synced = create_dir_durably(&root).unwrap();

        assert!(root.is_dir());
        let expected = if cfg!(unix) {
            vec![
                base.path().to_path_buf(),
                base.path().join("a"),
                base.path().join("a").join("b"),
            ]
        } else {
            Vec::new()
        };
        assert_eq!(synced, expected);
        // A root that exists is left alone.
        assert!(create_dir_durably(&root).unwrap().is_empty());
    }

    #[test]
    fn test_newer_snapshot_version_is_refused() {
        let root = persisted_root();
        let payload = format!(
            "{{\"Snapshot\":{{\"version\":{},\"history\":[],\"transactions\":[],\"active_transaction\":null}}}}",
            SNAPSHOT_VERSION + 1
        );
        let bytes = journal::frame(payload.as_bytes()).unwrap();
        let message = format!(
            "{:#}",
            sim_reopen(&root, bytes).err().expect("load must fail")
        );
        assert!(message.contains("newer than this vsh"), "{message}");
    }

    /// `.vsh_state.json` as `main` wrote it before the journal:
    /// root-relative format, undo data as a number array.
    ///
    /// The ids are written as version-8 UUIDs, because the estate's check
    /// of UUID literals (ADR-008) accepts no other version. The shell
    /// makes its ids with `Uuid::new_v4`, so a real file holds version-4
    /// ids; [`LEGACY_IDS`] and
    /// `test_legacy_state_with_ids_the_shell_made_is_converted` cover that.
    const LEGACY_STATE: &str = r#"{
  "version": 1,
  "history": [
    {
      "id": "11111111-1111-8111-8111-111111111111",
      "op_type": "Mkdir",
      "path": "project",
      "timestamp": "2026-10-01T09:30:00.123456789Z",
      "transaction_id": null,
      "undo_data": null,
      "undone": false,
      "undone_by": null
    },
    {
      "id": "22222222-2222-8222-8222-222222222222",
      "op_type": "DeleteFile",
      "path": "project/notes.txt",
      "timestamp": "2026-10-01T09:31:00Z",
      "transaction_id": null,
      "undo_data": [104, 105, 10],
      "undone": true,
      "undone_by": "33333333-3333-8333-8333-333333333333"
    },
    {
      "id": "44444444-4444-8444-8444-444444444444",
      "op_type": "CreateFile",
      "path": "project/draft.txt",
      "timestamp": "2026-10-01T09:32:00Z",
      "transaction_id": "55555555-5555-8555-8555-555555555555",
      "undo_data": null,
      "undone": false,
      "undone_by": null
    }
  ],
  "transactions": [
    {
      "id": "66666666-6666-8666-8666-666666666666",
      "name": "earlier",
      "started": "2026-10-01T09:00:00Z",
      "operations": [],
      "committed": true
    }
  ],
  "active_transaction": {
    "id": "55555555-5555-8555-8555-555555555555",
    "name": "draft",
    "started": "2026-10-01T09:31:30Z",
    "operations": ["44444444-4444-8444-8444-444444444444"],
    "committed": false
  },
  "previous_dir": "/home/someone"
}"#;

    /// The ids in [`LEGACY_STATE`], in the order they first appear.
    const LEGACY_IDS: [&str; 6] = [
        "11111111-1111-8111-8111-111111111111",
        "22222222-2222-8222-8222-222222222222",
        "33333333-3333-8333-8333-333333333333",
        "44444444-4444-8444-8444-444444444444",
        "55555555-5555-8555-8555-555555555555",
        "66666666-6666-8666-8666-666666666666",
    ];

    /// A state file the shell wrote holds ids made as the shell makes them,
    /// by `Uuid::new_v4`. The conversion keeps each one, and keeps what
    /// each one refers to.
    #[test]
    fn test_legacy_state_with_ids_the_shell_made_is_converted() {
        let made: Vec<Uuid> = LEGACY_IDS.iter().map(|_| Uuid::new_v4()).collect();
        let text = LEGACY_IDS
            .iter()
            .zip(&made)
            .fold(LEGACY_STATE.to_string(), |text, (old, new)| {
                text.replace(old, &new.to_string())
            });
        assert!(made.iter().all(|id| id.get_version_num() == 4));
        let root = persisted_root();
        fs::write(root.path().join(LEGACY_STATE_FILE_NAME), &text).unwrap();

        let state = reopen(&root);

        let ids: Vec<Uuid> = state.history.iter().map(|op| op.id).collect();
        assert_eq!(ids, [made[0], made[1], made[3]]);
        assert_eq!(state.history[1].undone_by, Some(made[2]));
        assert_eq!(state.history[2].transaction_id, Some(made[4]));
        assert_eq!(state.transactions[0].id, made[5]);
        let txn = state.active_transaction.as_ref().unwrap().clone();
        assert_eq!(txn.id, made[4]);
        assert_eq!(txn.operations, vec![made[3]]);
    }

    #[test]
    fn test_legacy_state_file_is_converted_and_kept() {
        let root = persisted_root();
        let legacy = root.path().join(LEGACY_STATE_FILE_NAME);
        fs::write(&legacy, LEGACY_STATE).unwrap();

        let mut state = reopen(&root);
        assert_eq!(state.history.len(), 3);
        assert_eq!(state.history[0].op_type, OperationType::Mkdir);
        assert_eq!(state.history[1].undo_data.as_deref(), Some(&b"hi\n"[..]));
        assert!(state.history[1].undone);
        assert_eq!(state.transactions.len(), 1);
        let txn = state.active_transaction.as_ref().unwrap().clone();
        assert_eq!(txn.name, "draft");
        assert_eq!(txn.operations, vec![state.history[2].id]);
        assert_eq!(
            state.previous_dir.as_deref(),
            Some(Path::new("/home/someone"))
        );

        // The journal now holds the state; the old file is renamed, not lost.
        assert!(!legacy.exists());
        let migrated = crate::session_state::SessionState::directory_for(root.path())
            .unwrap()
            .join(".vsh_state.json.migrated");
        assert_eq!(fs::read_to_string(migrated).unwrap(), LEGACY_STATE);
        assert_eq!(journal_records(&root).len(), 1);

        let reloaded = restart(&root, &mut state);
        assert_eq!(summary(&reloaded), summary(&state));
        assert_eq!(
            reloaded.active_transaction.as_ref().unwrap().operations,
            txn.operations
        );
    }

    #[test]
    fn test_an_earlier_backup_of_the_legacy_state_is_not_replaced() {
        let root = persisted_root();
        let legacy = root.path().join(LEGACY_STATE_FILE_NAME);
        fs::write(&legacy, LEGACY_STATE).unwrap();
        let earlier = crate::session_state::SessionState::directory_for(root.path())
            .unwrap()
            .join(".vsh_state.json.migrated");
        fs::write(&earlier, "an earlier backup").unwrap();
        let earlier_still = crate::session_state::SessionState::directory_for(root.path())
            .unwrap()
            .join(".vsh_state.json.migrated.1");
        fs::write(&earlier_still, "one before that").unwrap();

        let state = reopen(&root);
        assert_eq!(state.history.len(), 3);

        assert!(!legacy.exists());
        assert_eq!(fs::read_to_string(&earlier).unwrap(), "an earlier backup");
        assert_eq!(
            fs::read_to_string(&earlier_still).unwrap(),
            "one before that"
        );
        let fresh = crate::session_state::SessionState::directory_for(root.path())
            .unwrap()
            .join(".vsh_state.json.migrated.2");
        assert_eq!(fs::read_to_string(fresh).unwrap(), LEGACY_STATE);
    }

    #[test]
    fn test_legacy_state_file_is_converted_beside_an_empty_journal() {
        let root = persisted_root();
        fs::write(root.path().join(LEGACY_STATE_FILE_NAME), LEGACY_STATE).unwrap();
        fs::write(journal_path(&root), b"").unwrap();

        let state = reopen(&root);
        assert_eq!(state.history.len(), 3);
        assert_eq!(journal_records(&root).len(), 1);
    }

    #[test]
    fn test_damaged_legacy_state_file_is_an_error_and_is_kept() {
        let root = persisted_root();
        let legacy = root.path().join(LEGACY_STATE_FILE_NAME);
        let damaged = &LEGACY_STATE[..LEGACY_STATE.len() / 2];
        fs::write(&legacy, damaged).unwrap();

        assert!(ShellState::new(root.path().to_str().unwrap()).is_err());
        assert_eq!(fs::read_to_string(&legacy).unwrap(), damaged);
        assert!(!journal_path(&root).exists());
    }

    #[test]
    fn test_failed_append_is_repaired_by_the_next_persist() {
        let root = persisted_root();
        let (mut state, storage) = sim_state(&root);
        record(&mut state, "a");

        storage.fail_append(true);
        record(&mut state, "b"); // an error; the journal lacks "b"
        assert!(state.rewrite_pending);
        storage.fail_append(false);

        record(&mut state, "c");
        assert!(!state.rewrite_pending);
        let reloaded = sim_reopen(&root, storage.point().durable).unwrap();
        assert_eq!(reloaded.history.len(), 3);
        assert_eq!(summary(&reloaded), summary(&state));
    }

    #[test]
    fn test_append_torn_by_a_failure_is_repaired_by_the_next_persist() {
        let root = persisted_root();
        let (mut state, storage) = sim_state(&root);
        record(&mut state, "a");

        // The write stops part of the way through the record.
        storage.fail_append_after(Some(7));
        record(&mut state, "b");
        assert!(state.rewrite_pending);
        assert_eq!(storage.point().pending.len(), 7);
        storage.fail_append_after(None);

        record(&mut state, "c");
        assert!(!state.rewrite_pending);
        let point = storage.point();
        assert!(point.pending.is_empty());
        let reloaded = sim_reopen(&root, point.durable).unwrap();
        assert_eq!(reloaded.history.len(), 3);
        assert_eq!(summary(&reloaded), summary(&state));
    }

    #[test]
    fn test_failed_sync_is_repaired_by_the_next_persist() {
        let root = persisted_root();
        let (mut state, storage) = sim_state(&root);
        record(&mut state, "a");

        storage.fail_sync(true);
        record(&mut state, "b"); // appended, never made durable
        assert!(state.rewrite_pending);
        storage.fail_sync(false);

        state
            .mark_undone(state.history[0].id, Uuid::new_v4())
            .unwrap();
        assert!(!state.rewrite_pending);
        let point = storage.point();
        assert!(point.pending.is_empty());
        let reloaded = sim_reopen(&root, point.durable).unwrap();
        assert_eq!(summary(&reloaded), summary(&state));
    }

    #[test]
    fn test_failed_rewrite_is_retried() {
        let root = persisted_root();
        let (mut state, storage) = sim_state(&root);
        record(&mut state, "a");

        storage.fail_replace(true);
        assert!(state.compact_journal().is_err());
        assert!(state.rewrite_pending);
        storage.fail_replace(false);

        record(&mut state, "b");
        assert!(!state.rewrite_pending);
        let reloaded = sim_reopen(&root, storage.point().durable).unwrap();
        assert_eq!(summary(&reloaded), summary(&state));
    }

    /// `last_n_undoable` must agree with a plain newest-first scan for
    /// non-undone operations, whatever the undone-block hint holds.
    fn assert_undoable_matches_scan(state: &ShellState) {
        let naive: Vec<Uuid> = state
            .history
            .iter()
            .rev()
            .filter(|op| !op.undone)
            .map(|op| op.id)
            .collect();
        let fast: Vec<Uuid> = state
            .last_n_undoable(usize::MAX)
            .iter()
            .map(|op| op.id)
            .collect();
        assert_eq!(fast, naive);
    }

    fn undo_one(state: &mut ShellState) {
        let id = state.last_n_undoable(1)[0].id;
        state.mark_undone(id, Uuid::new_v4()).unwrap();
    }

    #[test]
    fn test_undone_block_hint_agrees_with_full_scan() {
        let root = persisted_root();
        let mut state = reopen(&root);
        state.max_history_size = Some(12);
        for i in 0..10 {
            record(&mut state, &format!("a{i}"));
        }
        for _ in 0..3 {
            undo_one(&mut state);
            assert_undoable_matches_scan(&state);
        }
        // New operations after an undone block, then undo across it.
        for i in 0..4 {
            record(&mut state, &format!("b{i}"));
            assert_undoable_matches_scan(&state);
        }
        for _ in 0..6 {
            undo_one(&mut state);
            assert_undoable_matches_scan(&state);
        }
        // Out-of-order mark of an older operation.
        let oldest_live = state.last_n_undoable(usize::MAX).last().unwrap().id;
        state.mark_undone(oldest_live, Uuid::new_v4()).unwrap();
        assert_undoable_matches_scan(&state);
        // Trims from the front shift the block.
        for i in 0..8 {
            record(&mut state, &format!("c{i}"));
            assert_undoable_matches_scan(&state);
        }
        while !state.last_n_undoable(1).is_empty() {
            undo_one(&mut state);
            assert_undoable_matches_scan(&state);
        }
    }

    /// After a restart the hint covers the run of undone operations at the
    /// end of the history, so single-step undo does not rescan that run
    /// every time. The same after a rollback, which marks in bulk.
    #[test]
    fn test_undone_block_hint_is_rebuilt_after_reload_and_rollback() {
        let root = persisted_root();
        let mut state = reopen(&root);
        for i in 0..6 {
            record(&mut state, &format!("a{i}"));
        }
        for _ in 0..3 {
            undo_one(&mut state);
        }

        let mut reloaded = restart(&root, &mut state);
        assert_eq!(reloaded.checked_undone_run(), 3..6);
        assert_undoable_matches_scan(&reloaded);
        undo_one(&mut reloaded);
        assert_eq!(reloaded.checked_undone_run(), 2..6);
        assert_undoable_matches_scan(&reloaded);

        // A history that ends in a live operation has no such run.
        record(&mut reloaded, "b");
        let mut again = restart(&root, &mut reloaded);
        assert_eq!(again.checked_undone_run(), 0..0);
        assert_undoable_matches_scan(&again);

        // A rollback marks its operations in one go; they are the newest.
        again.begin_transaction("t").unwrap();
        record(&mut again, "c0");
        record(&mut again, "c1");
        again.abort_transaction();
        let len = again.history.len();
        assert_eq!(again.checked_undone_run(), len - 2..len);
        assert_undoable_matches_scan(&again);
    }

    #[test]
    fn test_transaction_membership_survives_journal_replay() {
        let root = persisted_root();
        let mut state = reopen(&root);
        state.begin_transaction("t").unwrap();
        let a = record(&mut state, "a");

        let reloaded = restart(&root, &mut state);
        let txn = reloaded.active_transaction.as_ref().unwrap();
        assert_eq!(txn.operations, vec![a]);
    }
}
