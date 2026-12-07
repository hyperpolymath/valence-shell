// SPDX-License-Identifier: MPL-2.0
// Copyright (c) Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
//! Process Substitution Implementation
//!
//! Implements process substitution, which lets a command read the output of
//! another command, or write into its input, through a path.
//!
//! # Examples
//!
//! ```bash
//! # Input process substitution
//! diff <(ls dir1) <(ls dir2)
//!
//! # Output process substitution
//! tee >(wc -l) >(grep pattern)
//! ```
//!
//! # How the path is made
//!
//! Where `/dev/fd` works (Linux, macOS), a substitution is an anonymous pipe,
//! and the command is given `/dev/fd/N`, as bash does. Nothing is made in the
//! file system. The shell holds one end, the substitution's child the other.
//! The shell's end is close-on-exec, so no other child inherits it, except
//! while the command that uses it starts ([`while_inherited`]). When that
//! command is a background job, the shell closes its own copy at once
//! ([`ProcessSubstitution::hand_over`]): the pipe then belongs to the job and
//! the child, and the kernel ends it when the last of them exits, even after
//! the shell has exited. A child whose pipe nobody reads or writes any more
//! gets `SIGPIPE` or end of file, so it never stays blocked.
//!
//! Elsewhere a named FIFO under `/tmp` is the fallback. Its child opens the
//! FIFO, which waits until the command opens the other end, and removes it at
//! once, so the FIFO exists only until both ends are open. A FIFO that no
//! command ever opens stays until the shell releases it.

use anyhow::{anyhow, Result};
use std::ffi::OsString;
#[cfg(unix)]
use std::os::fd::{AsRawFd, OwnedFd};
use std::path::{Path, PathBuf};
use std::process::{Child, Command as ProcessCommand};

use crate::parser::{parse_command, Command, ProcessSubType};
use crate::state::ShellState;

/// What carries the data between a substitution and the command that uses it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Backing {
    /// An anonymous pipe, named `/dev/fd/N`.
    Pipe,
    /// A named FIFO under `/tmp`, for systems without a usable `/dev/fd`.
    Fifo,
}

/// Process substitution instance
#[derive(Debug)]
pub struct ProcessSubstitution {
    /// The path the command is given: `/dev/fd/N` for a pipe, or the FIFO.
    pub path: PathBuf,
    /// Command being executed
    pub command: String,
    /// Type (input or output)
    pub sub_type: ProcessSubType,
    /// Background process handle
    pub child_process: Option<Child>,
    backing: Backing,
    /// Pipe only: the shell's end, the one `path` names. Closed once the
    /// command that uses it no longer needs the shell's copy.
    #[cfg(unix)]
    shell_end: Option<OwnedFd>,
    /// Pipe only: the child's end, until [`ProcessSubstitution::start`] gives
    /// it to the child.
    #[cfg(unix)]
    child_end: Option<OwnedFd>,
    /// False once the substitution is left to a job that still runs: drop
    /// then neither ends the child nor removes a FIFO.
    owned: bool,
}

impl ProcessSubstitution {
    /// Create a process substitution: a pipe where `/dev/fd` works, a FIFO
    /// otherwise.
    pub fn create(sub_type: ProcessSubType, cmd: String, state: &mut ShellState) -> Result<Self> {
        #[cfg(unix)]
        if let Some(sub) = Self::create_pipe(sub_type, &cmd)? {
            return Ok(sub);
        }
        Self::create_fifo(sub_type, cmd, state)
    }

    /// Create a process substitution with the given backing. A pipe falls
    /// back to a FIFO where `/dev/fd` does not name it.
    pub fn create_with(
        backing: Backing,
        sub_type: ProcessSubType,
        cmd: String,
        state: &mut ShellState,
    ) -> Result<Self> {
        match backing {
            Backing::Pipe => Self::create(sub_type, cmd, state),
            Backing::Fifo => Self::create_fifo(sub_type, cmd, state),
        }
    }

    /// What carries the data: a pipe or a FIFO.
    pub fn backing(&self) -> Backing {
        self.backing
    }

    /// A pipe whose end the shell keeps, or `None` when `/dev/fd/N` does not
    /// name an open descriptor here (FreeBSD without fdescfs, for one).
    #[cfg(unix)]
    fn create_pipe(sub_type: ProcessSubType, cmd: &str) -> Result<Option<Self>> {
        // Both ends are close-on-exec, so no child inherits them by accident.
        let (reader, writer) = std::io::pipe()?;
        let (shell_end, child_end): (OwnedFd, OwnedFd) = match sub_type {
            // <(cmd): the child writes, and the command reads the shell's end.
            ProcessSubType::Input => (reader.into(), writer.into()),
            // >(cmd): the child reads, and the command writes the shell's end.
            ProcessSubType::Output => (writer.into(), reader.into()),
        };
        let path = PathBuf::from(format!("/dev/fd/{}", shell_end.as_raw_fd()));
        if !path.exists() {
            return Ok(None);
        }
        Ok(Some(Self {
            path,
            command: cmd.to_string(),
            sub_type,
            child_process: None,
            backing: Backing::Pipe,
            shell_end: Some(shell_end),
            child_end: Some(child_end),
            owned: true,
        }))
    }

    /// A FIFO under `/tmp`.
    fn create_fifo(sub_type: ProcessSubType, cmd: String, state: &mut ShellState) -> Result<Self> {
        // Generate globally-unique FIFO path:
        //   /tmp/vsh-fifo-<pid>-<counter>-<uuidv4>
        // The pid + counter make collisions improbable in single-process use;
        // the UUID v4 suffix prevents collisions when two ShellState
        // instances share a pid (e.g., parallel cargo tests where each test
        // creates a fresh state with counter starting at 0).
        let pid = std::process::id();
        let fifo_id = state.next_fifo_id();
        let unique = uuid::Uuid::new_v4().simple();
        let fifo_path = PathBuf::from(format!("/tmp/vsh-fifo-{}-{}-{}", pid, fifo_id, unique));

        // Create FIFO using mkfifo(2) syscall
        #[cfg(unix)]
        {
            use nix::sys::stat::Mode;
            // `nix::unistd::mkfifo` takes the path directly, so no C string
            // or raw pointer is built here.
            let mode = Mode::S_IRUSR | Mode::S_IWUSR; // 0o600
            if let Err(err) = nix::unistd::mkfifo(&fifo_path, mode) {
                // If FIFO already exists, try to remove and recreate
                if err == nix::errno::Errno::EEXIST {
                    std::fs::remove_file(&fifo_path)?;
                    nix::unistd::mkfifo(&fifo_path, mode).map_err(|err| {
                        anyhow!("Failed to create FIFO {}: {}", fifo_path.display(), err)
                    })?;
                } else {
                    return Err(anyhow!(
                        "Failed to create FIFO {}: {}",
                        fifo_path.display(),
                        err
                    ));
                }
            }
        }

        #[cfg(not(unix))]
        {
            let _ = (sub_type, cmd, fifo_path);
            return Err(anyhow!(
                "Process substitution requires Unix (FIFOs not supported on Windows)"
            ));
        }

        #[cfg(unix)]
        Ok(Self {
            path: fifo_path,
            command: cmd,
            sub_type,
            child_process: None,
            backing: Backing::Fifo,
            shell_end: None,
            child_end: None,
            owned: true,
        })
    }

    /// Start background process
    pub fn start(&mut self, state: &mut ShellState) -> Result<()> {
        let parsed_cmd = parse_command(&self.command)?;
        let (script, args) = substitution_script(&parsed_cmd, state, self.sub_type)?;

        let mut command = match self.backing {
            Backing::Pipe => {
                let mut command = sh_command(&script, &args);
                #[cfg(unix)]
                {
                    let end = self
                        .child_end
                        .take()
                        .ok_or_else(|| anyhow!("process substitution started twice"))?;
                    match self.sub_type {
                        // <(cmd): the command's output goes into the pipe.
                        ProcessSubType::Input => command.stdout(end),
                        // >(cmd): the command's input comes from the pipe.
                        ProcessSubType::Output => command.stdin(end),
                    };
                }
                command
            }
            Backing::Fifo => sh_command(&fifo_script(&script, &self.path, self.sub_type), &args),
        };
        // `command` holds the child's end of a pipe and drops it after the
        // spawn, so the shell keeps only its own end.
        self.child_process = Some(command.spawn()?);
        Ok(())
    }

    /// Wait for background process and cleanup.
    ///
    /// Callers run this after the last command that could use the
    /// substitution has finished (for a background job, when the job has
    /// been reaped). A child that nothing connected to is released first (see
    /// [`ProcessSubstitution::try_finish`]); a connected child is not cut
    /// short: the shell keeps waiting until it exits, so a `>(cmd)` reader
    /// still finishes the work it was given.
    pub fn cleanup(mut self) -> Result<()> {
        while !self.try_finish()? {
            std::thread::sleep(std::time::Duration::from_millis(10));
        }
        Ok(())
    }

    /// One non-blocking step of [`ProcessSubstitution::cleanup`]: release a
    /// child that waits for a partner, then check whether it has exited. True
    /// when it has (a FIFO is then removed). A connected child that still
    /// works is left to work; the caller asks again later.
    ///
    /// For a pipe, closing the shell's end is the release: once the command
    /// has finished too, a `<(cmd)` writer gets `SIGPIPE` and a `>(cmd)`
    /// reader gets end of file. A FIFO child that nothing opened is still
    /// blocked in its `open(2)`, so the shell opens the end it waits for,
    /// without blocking, and closes it at once.
    pub fn try_finish(&mut self) -> Result<bool> {
        self.hand_over();
        if let Some(child) = self.child_process.as_mut() {
            let Some(status) = child.try_wait()? else {
                if self.backing == Backing::Fifo {
                    self.release_waiting_child();
                }
                return Ok(false);
            };
            self.child_process = None;
            // A `<(cmd)` writer whose reader has gone ends on SIGPIPE. That is
            // the normal end of an unread substitution, not a failure.
            if !status.success() && !ended_by_sigpipe(&status) {
                eprintln!(
                    "Process substitution command failed: {} (exit code: {})",
                    self.command,
                    status.code().unwrap_or(-1)
                );
            }
        }

        if self.backing == Backing::Fifo {
            // The child removes the FIFO once both ends are open; it is still
            // here when nothing opened it. NotFound is the usual case.
            match std::fs::remove_file(&self.path) {
                Ok(()) => {}
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
                Err(e) => return Err(e.into()),
            }
        }

        Ok(true)
    }
}

impl ProcessSubstitution {
    /// Close the shell's copy of a pipe end. A background job that was given
    /// `/dev/fd/N` holds its own copy, so after this the pipe belongs to the
    /// job and the child alone, and nothing is left for the shell to remove,
    /// even if it exits before the job. Nothing to do for a FIFO.
    pub fn hand_over(&mut self) {
        #[cfg(unix)]
        {
            self.shell_end = None;
        }
    }

    /// Leave the substitution to a job that still runs when the shell exits.
    /// The child keeps running. A pipe needs nothing more; a FIFO stays, so
    /// the job can still open it. Dropping a `Child` handle neither kills nor
    /// waits for the process.
    pub fn leave_running(mut self) {
        self.child_process = None;
        self.owned = false;
    }

    /// Whether the shell's pipe end is inherited by the children it starts.
    /// Off (close-on-exec) except inside [`while_inherited`].
    #[cfg(unix)]
    fn set_inherited(&self, inherited: bool) {
        use nix::fcntl::{fcntl, FcntlArg, FdFlag};
        let Some(end) = self.shell_end.as_ref() else {
            return;
        };
        let flags = if inherited {
            FdFlag::empty()
        } else {
            FdFlag::FD_CLOEXEC
        };
        if let Err(e) = fcntl(end, FcntlArg::F_SETFD(flags)) {
            eprintln!(
                "vsh: process substitution {}: cannot set close-on-exec: {e}",
                self.path.display()
            );
        }
    }

    /// Open the end of the FIFO that the child waits for, without blocking,
    /// and close it again at once. An error only means that the child has not
    /// reached its own `open` yet (no reader for a `>(cmd)` FIFO), or that it
    /// has opened and removed the FIFO; the caller tries again on its next
    /// turn.
    #[cfg(unix)]
    fn release_waiting_child(&self) {
        use std::os::unix::fs::OpenOptionsExt;
        let mut options = std::fs::OpenOptions::new();
        match self.sub_type {
            // The child writes, so the shell opens the read end.
            ProcessSubType::Input => options.read(true),
            // The child reads, so the shell opens the write end.
            ProcessSubType::Output => options.write(true),
        };
        let _ = options.custom_flags(libc::O_NONBLOCK).open(&self.path);
    }

    #[cfg(not(unix))]
    fn release_waiting_child(&self) {}
}

/// Run `start`, which starts the command that uses `subs`, with the shell's
/// pipe ends inherited by the children it starts, so `/dev/fd/N` names the
/// same pipe in them. Afterwards the ends are close-on-exec again, so no
/// later child holds them and a substitution ends when its command does.
pub fn while_inherited<R>(subs: &[ProcessSubstitution], start: impl FnOnce() -> R) -> R {
    let _inherited = Inherited::new(subs);
    start()
}

/// The pipe ends of [`while_inherited`], made inheritable for as long as it
/// lives.
struct Inherited<'a>(&'a [ProcessSubstitution]);

impl<'a> Inherited<'a> {
    fn new(subs: &'a [ProcessSubstitution]) -> Self {
        #[cfg(unix)]
        for sub in subs {
            sub.set_inherited(true);
        }
        Inherited(subs)
    }
}

impl Drop for Inherited<'_> {
    fn drop(&mut self) {
        #[cfg(unix)]
        for sub in self.0 {
            sub.set_inherited(false);
        }
    }
}

/// True when the process ended on SIGPIPE, either itself or (through `sh`)
/// as exit code 128 + SIGPIPE.
#[cfg(unix)]
fn ended_by_sigpipe(status: &std::process::ExitStatus) -> bool {
    use std::os::unix::process::ExitStatusExt;
    status.signal() == Some(libc::SIGPIPE) || status.code() == Some(128 + libc::SIGPIPE)
}

#[cfg(not(unix))]
fn ended_by_sigpipe(_status: &std::process::ExitStatus) -> bool {
    false
}

/// Safety net: end the child and remove a FIFO if cleanup() was never called.
/// A pipe end closes with the value.
impl Drop for ProcessSubstitution {
    fn drop(&mut self) {
        if !self.owned {
            return;
        }
        // Kill lingering child process
        if let Some(ref mut child) = self.child_process {
            let _ = child.kill();
            let _ = child.wait();
        }
        if self.backing == Backing::Fifo {
            // Remove leaked FIFO (unconditional — ignore NotFound to avoid TOCTOU)
            let _ = std::fs::remove_file(&self.path);
        }
    }
}

/// The `sh` script of a substitution's command, without any redirection, and
/// its arguments.
///
/// The arguments stay OsString values and reach the shell as positional
/// parameters, forwarded with "$@". Quoting them into the script text would
/// need UTF-8 and would lose the bytes of a name that is not UTF-8.
fn substitution_script(
    cmd: &Command,
    state: &mut ShellState,
    sub_type: ProcessSubType,
) -> Result<(String, Vec<OsString>)> {
    match (cmd, sub_type) {
        (Command::External { program, args, .. }, _) => {
            let expanded_program = crate::parser::expand_with_command_sub(program, state)?;
            let expansion =
                crate::word::expand_words(args, state, crate::word::ProcessSubs::Refuse)?;
            Ok((format!("{expanded_program} \"$@\""), expansion.fields))
        }
        (Command::Pwd { .. }, ProcessSubType::Input) => Ok(("pwd".to_string(), Vec::new())),
        (Command::Ls { path, .. }, ProcessSubType::Input) => {
            let mut cmd = "ls".to_string();
            if let Some(p) = path {
                let expanded = crate::parser::expand_with_command_sub(p, state)?;
                cmd.push(' ');
                cmd.push_str(&sh_quote(&expanded));
            }
            Ok((cmd, Vec::new()))
        }
        (_, ProcessSubType::Input) => Err(anyhow!(
            "Command type not supported in process substitution"
        )),
        (_, ProcessSubType::Output) => Err(anyhow!(
            "Command type not supported for output process substitution"
        )),
    }
}

/// The script of a FIFO substitution: open the FIFO (this waits until the
/// command opens the other end), remove it, then run `script`.
fn fifo_script(script: &str, fifo: &Path, sub_type: ProcessSubType) -> String {
    let path = sh_quote(&fifo.to_string_lossy());
    let redirect = match sub_type {
        ProcessSubType::Input => ">",
        ProcessSubType::Output => "<",
    };
    format!("exec {redirect}{path} || exit 1; rm -f {path}; {script}")
}

/// `text` in single quotes for `sh`.
fn sh_quote(text: &str) -> String {
    format!("'{}'", text.replace('\'', "'\\''"))
}

/// `sh -c script sh args...`. The arguments become `$1`, `$2`, ... and are
/// passed as raw OS strings, so their bytes and their boundaries survive.
fn sh_command(script: &str, args: &[OsString]) -> ProcessCommand {
    let mut command = ProcessCommand::new("sh");
    command.arg("-c").arg(script).arg("sh").args(args);
    command
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::{Duration, Instant};
    use tempfile::TempDir;

    const BOTH: [Backing; 2] = [Backing::Pipe, Backing::Fifo];

    /// Run `f` on another thread. True when it finishes within `secs`.
    /// A cleanup that waits forever fails the test instead of hanging the suite.
    fn finishes_within(secs: u64, f: impl FnOnce() + Send + 'static) -> bool {
        let (tx, rx) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            f();
            let _ = tx.send(());
        });
        rx.recv_timeout(Duration::from_secs(secs)).is_ok()
    }

    fn started(
        backing: Backing,
        sub_type: ProcessSubType,
        cmd: &str,
    ) -> (TempDir, ProcessSubstitution) {
        let temp_dir = TempDir::new().unwrap();
        let mut state = ShellState::new(temp_dir.path().to_str().unwrap()).unwrap();
        let mut sub =
            ProcessSubstitution::create_with(backing, sub_type, cmd.to_string(), &mut state)
                .unwrap();
        assert_eq!(sub.backing(), backing, "this system lacks a usable /dev/fd");
        sub.start(&mut state).unwrap();
        (temp_dir, sub)
    }

    /// A file holding "hi\n" and `cat` of it.
    fn cat_of_hi() -> (TempDir, String) {
        let src = TempDir::new().unwrap();
        let file = src.path().join("in.txt");
        std::fs::write(&file, "hi\n").unwrap();
        let cmd = format!("cat {}", file.display());
        (src, cmd)
    }

    #[cfg(unix)]
    #[test]
    fn a_pipe_substitution_is_named_by_dev_fd_and_makes_no_file() {
        let temp_dir = TempDir::new().unwrap();
        let mut state = ShellState::new(temp_dir.path().to_str().unwrap()).unwrap();
        let sub = ProcessSubstitution::create(ProcessSubType::Input, "pwd".to_string(), &mut state)
            .unwrap();
        assert_eq!(sub.backing(), Backing::Pipe);
        assert!(sub.path.starts_with("/dev/fd"), "{}", sub.path.display());
        let fd = sub.shell_end.as_ref().unwrap().as_raw_fd();
        assert_eq!(sub.path, PathBuf::from(format!("/dev/fd/{fd}")));
        sub.cleanup().unwrap();
    }

    #[cfg(unix)]
    #[test]
    fn a_fifo_substitution_is_a_fifo_until_cleanup() {
        use std::os::unix::fs::FileTypeExt;
        let temp_dir = TempDir::new().unwrap();
        let mut state = ShellState::new(temp_dir.path().to_str().unwrap()).unwrap();
        let proc_sub = ProcessSubstitution::create_with(
            Backing::Fifo,
            ProcessSubType::Input,
            "echo test".to_string(),
            &mut state,
        )
        .unwrap();
        let metadata = std::fs::metadata(&proc_sub.path).unwrap();
        assert!(metadata.file_type().is_fifo());
        let path = proc_sub.path.clone();
        proc_sub.cleanup().unwrap();
        assert!(!path.exists());
    }

    #[test]
    fn substitution_paths_are_unique() {
        for backing in BOTH {
            let temp_dir = TempDir::new().unwrap();
            let mut state = ShellState::new(temp_dir.path().to_str().unwrap()).unwrap();
            let one = ProcessSubstitution::create_with(
                backing,
                ProcessSubType::Input,
                "echo a".to_string(),
                &mut state,
            )
            .unwrap();
            let two = ProcessSubstitution::create_with(
                backing,
                ProcessSubType::Input,
                "echo b".to_string(),
                &mut state,
            )
            .unwrap();
            assert_ne!(one.path, two.path, "{backing:?}");
            one.cleanup().unwrap();
            two.cleanup().unwrap();
        }
    }

    // The two tests below make a file whose name is not UTF-8. Apple's file
    // systems (APFS, HFS+) refuse such a name ("Illegal byte sequence"), so
    // there the file cannot exist and the tests cannot be set up; they run on
    // every other Unix. `spawn_sh_passes_arguments_byte_for_byte` checks the
    // step they share, on every Unix.

    /// A file named `bad\xff.bin` (not UTF-8) and a pattern that matches it.
    #[cfg(all(unix, not(target_vendor = "apple")))]
    fn non_utf8_fixture(dir: &Path) -> String {
        use std::ffi::OsStr;
        use std::os::unix::ffi::OsStrExt;
        let name = OsStr::from_bytes(b"bad\xff.bin");
        std::fs::write(dir.join(name), "12345").unwrap();
        format!("{}/bad*.bin", crate::glob::escape(&dir.to_string_lossy()))
    }

    #[cfg(all(unix, not(target_vendor = "apple")))]
    #[test]
    fn an_input_substitution_keeps_non_utf8_filename_bytes() {
        let temp_dir = TempDir::new().unwrap();
        let mut state = ShellState::new(temp_dir.path().to_str().unwrap()).unwrap();
        let pattern = non_utf8_fixture(temp_dir.path());
        let cmd = parse_command(&format!("cat {pattern}")).unwrap();
        let out = temp_dir.path().join("out.txt");
        let (script, args) = substitution_script(&cmd, &mut state, ProcessSubType::Input).unwrap();

        let mut child = sh_command(&script, &args)
            .stdout(std::fs::File::create(&out).unwrap())
            .spawn()
            .unwrap();
        assert!(child.wait().unwrap().success());
        assert_eq!(std::fs::read_to_string(&out).unwrap(), "12345");
    }

    #[cfg(all(unix, not(target_vendor = "apple")))]
    #[test]
    fn an_output_substitution_keeps_non_utf8_filename_bytes() {
        let temp_dir = TempDir::new().unwrap();
        let mut state = ShellState::new(temp_dir.path().to_str().unwrap()).unwrap();
        let pattern = non_utf8_fixture(temp_dir.path());
        let copy = temp_dir.path().join("copy.txt");
        let cmd = parse_command(&format!("sort -o {} {pattern}", copy.display())).unwrap();
        let (script, args) = substitution_script(&cmd, &mut state, ProcessSubType::Output).unwrap();

        let mut child = sh_command(&script, &args)
            .stdin(std::process::Stdio::null())
            .spawn()
            .unwrap();
        assert!(child.wait().unwrap().success());
        assert_eq!(std::fs::read_to_string(&copy).unwrap(), "12345\n");
    }

    /// The arguments of `sh -c` reach it byte for byte and keep their
    /// boundaries. An argument can carry bytes that are not UTF-8 on every
    /// Unix, Apple's included, though a file name there cannot.
    #[cfg(unix)]
    #[test]
    fn spawn_sh_passes_arguments_byte_for_byte() {
        use std::os::unix::ffi::OsStringExt;
        let temp_dir = TempDir::new().unwrap();
        let out = temp_dir.path().join("arg.bin");
        let arg = OsString::from_vec(b"bad \xff.bin".to_vec());

        let mut child = spawn_sh(
            "printf '%s' \"$1\" > \"$2\"",
            &[arg, out.clone().into_os_string()],
        )
        .unwrap();
        assert!(child.wait().unwrap().success());
        assert_eq!(std::fs::read(&out).unwrap(), b"bad \xff.bin");
    }

    /// Run `f` on another thread. True when it finishes within `secs`.
    /// A cleanup that waits forever fails the test instead of hanging the suite.
    fn finishes_within(secs: u64, f: impl FnOnce() + Send + 'static) -> bool {
        let (tx, rx) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            f();
            let _ = tx.send(());
        });
        rx.recv_timeout(std::time::Duration::from_secs(secs))
            .is_ok()
    }

    fn started(sub_type: ProcessSubType, cmd: &str) -> (TempDir, ProcessSubstitution) {
        let temp_dir = TempDir::new().unwrap();
        let mut state = ShellState::new(temp_dir.path().to_str().unwrap()).unwrap();
        let mut sub = ProcessSubstitution::create(sub_type, cmd.to_string(), &mut state).unwrap();
        sub.start(&mut state).unwrap();
        (temp_dir, sub)
    }

    #[test]
    fn cleanup_releases_an_input_substitution_that_no_command_opened() {
        // `echo <(pwd)` prints the path and never opens it.
        for backing in BOTH {
            let (_dir, sub) = started(backing, ProcessSubType::Input, "pwd");
            let path = sub.path.clone();
            assert!(
                finishes_within(10, move || sub.cleanup().unwrap()),
                "cleanup waited forever for an unopened <(pwd) ({backing:?})"
            );
            if backing == Backing::Fifo {
                assert!(!path.exists());
            }
        }
    }

    #[test]
    fn cleanup_releases_an_output_substitution_that_no_command_opened() {
        // `echo >(cat)` prints the path and never writes to it.
        for backing in BOTH {
            let (_dir, sub) = started(backing, ProcessSubType::Output, "cat");
            let path = sub.path.clone();
            assert!(
                finishes_within(10, move || sub.cleanup().unwrap()),
                "cleanup waited forever for an unopened >(cat) ({backing:?})"
            );
            if backing == Backing::Fifo {
                assert!(!path.exists());
            }
        }
    }

    #[test]
    fn an_unread_writer_ends_once_the_shell_lets_go() {
        // `true <(yes)`: `yes` writes for ever. Once the command is done, the
        // shell's release ends it (SIGPIPE), and that is not reported as a
        // failure.
        for backing in BOTH {
            let (_dir, sub) = started(backing, ProcessSubType::Input, "yes");
            std::thread::sleep(Duration::from_millis(100));
            assert!(
                finishes_within(10, move || sub.cleanup().unwrap()),
                "an unread <(yes) was never ended ({backing:?})"
            );
        }
    }

    #[test]
    fn a_connected_input_substitution_still_delivers_its_output() {
        // `cat <(cat FILE)`: the reader gets everything, then cleanup returns.
        // (`echo` is a builtin, which a substitution does not run.)
        for backing in BOTH {
            let (_src, cmd) = cat_of_hi();
            let (_dir, sub) = started(backing, ProcessSubType::Input, &cmd);
            let text = std::fs::read_to_string(&sub.path).unwrap();
            assert_eq!(text, "hi\n", "{backing:?}");
            assert!(finishes_within(10, move || sub.cleanup().unwrap()));
        }
    }

    #[test]
    fn a_connected_output_substitution_finishes_its_work_before_cleanup_returns() {
        // `echo data > >(tee FILE)`: cleanup waits until tee has written FILE.
        for backing in BOTH {
            let dir = TempDir::new().unwrap();
            let out = dir.path().join("out.txt");
            let (_state_dir, sub) = started(
                backing,
                ProcessSubType::Output,
                &format!("tee {}", out.display()),
            );
            std::fs::write(&sub.path, "data\n").unwrap();
            assert!(finishes_within(10, move || sub.cleanup().unwrap()));
            assert_eq!(
                std::fs::read_to_string(&out).unwrap(),
                "data\n",
                "{backing:?}"
            );
        }
    }

    #[test]
    fn a_fifo_is_removed_as_soon_as_both_ends_are_open() {
        // The FIFO fallback leaves nothing behind once the command has
        // opened it, even before cleanup.
        let (_src, cmd) = cat_of_hi();
        let (_dir, sub) = started(Backing::Fifo, ProcessSubType::Input, &cmd);
        let path = sub.path.clone();
        assert_eq!(std::fs::read_to_string(&path).unwrap(), "hi\n");
        assert!(
            !path.exists(),
            "the FIFO is still there after it was opened"
        );
        sub.cleanup().unwrap();
    }

    #[cfg(unix)]
    #[test]
    fn the_shell_end_is_not_inherited_by_an_unrelated_child() {
        // A child started outside `while_inherited` must not hold the pipe:
        // if it did, `cat` would see end of file only when that child exits.
        let dir = TempDir::new().unwrap();
        let out = dir.path().join("out.txt");
        let (_state_dir, sub) = started(
            Backing::Pipe,
            ProcessSubType::Output,
            &format!("cat > {}", out.display()),
        );
        let mut bystander = std::process::Command::new("sleep")
            .arg("3")
            .spawn()
            .unwrap();
        let begun = Instant::now();
        assert!(finishes_within(10, move || sub.cleanup().unwrap()));
        let took = begun.elapsed();
        let _ = bystander.kill();
        let _ = bystander.wait();
        assert!(
            took < Duration::from_millis(1500),
            "cleanup waited {took:?} for the bystander"
        );
    }

    #[cfg(unix)]
    #[test]
    fn a_command_started_while_inherited_reads_the_pipe_and_the_end_is_closed_on_exec_again() {
        use nix::fcntl::{fcntl, FcntlArg, FdFlag};
        let (_src, cmd) = cat_of_hi();
        let (_dir, sub) = started(Backing::Pipe, ProcessSubType::Input, &cmd);
        let reader = while_inherited(std::slice::from_ref(&sub), || {
            std::process::Command::new("cat")
                .arg(&sub.path)
                .stdout(std::process::Stdio::piped())
                .spawn()
                .unwrap()
        });
        let end = sub.shell_end.as_ref().unwrap();
        let flags = FdFlag::from_bits_truncate(fcntl(end, FcntlArg::F_GETFD).unwrap());
        assert!(flags.contains(FdFlag::FD_CLOEXEC));
        let output = reader.wait_with_output().unwrap();
        assert_eq!(String::from_utf8_lossy(&output.stdout), "hi\n");
        sub.cleanup().unwrap();
    }

    #[cfg(unix)]
    #[test]
    fn a_job_keeps_its_pipe_after_the_shell_has_let_go() {
        // `sh -c 'sleep 0.5; cat "$1"' sh <(cat FILE) &`, then the shell
        // exits at once (issue #245). The job table closes the shell's end
        // and the table is dropped, as at exit, before the job reads. The
        // job still gets its input, and there is no file to leave behind.
        use crate::job::JobTable;
        let (_src, cmd) = cat_of_hi();
        let (dir, sub) = started(Backing::Pipe, ProcessSubType::Input, &cmd);
        let out = dir.path().join("job.out");
        let job = while_inherited(std::slice::from_ref(&sub), || {
            std::process::Command::new("sh")
                .arg("-c")
                .arg("sleep 0.5; cat \"$1\"")
                .arg("sh")
                .arg(&sub.path)
                .stdout(std::fs::File::create(&out).unwrap())
                .spawn()
                .unwrap()
        });
        let pid = job.id() as i32;
        let mut jobs = JobTable::new();
        let id = jobs.add_job(pid, "job &".to_string(), vec![pid]);
        jobs.attach_process_subs(id, vec![sub]);
        drop(jobs);

        let begun = Instant::now();
        while std::fs::read_to_string(&out).unwrap_or_default().is_empty() {
            assert!(
                begun.elapsed() < Duration::from_secs(10),
                "the job got no input"
            );
            std::thread::sleep(Duration::from_millis(20));
        }
        assert_eq!(std::fs::read_to_string(&out).unwrap(), "hi\n");
        // The job is not reaped by a table any more.
        let mut job = job;
        let _ = job.wait();
    }

    #[cfg(unix)]
    #[test]
    fn a_sigpipe_end_counts_as_normal_also_through_sh() {
        // The substitution runs through `sh`, which reports a child killed by
        // SIGPIPE as exit code 128 + SIGPIPE, not as a signal.
        use std::os::unix::process::ExitStatusExt;
        use std::process::ExitStatus;
        assert!(ended_by_sigpipe(&ExitStatus::from_raw(libc::SIGPIPE)));
        assert!(ended_by_sigpipe(&ExitStatus::from_raw(
            (128 + libc::SIGPIPE) << 8
        )));
        assert!(!ended_by_sigpipe(&ExitStatus::from_raw(1 << 8)));
    }

    #[test]
    fn a_fifo_substitution_left_running_keeps_its_fifo_and_its_child() {
        // At shell exit a job that still runs may open the FIFO later.
        let (_src, cmd) = cat_of_hi();
        let (_dir, sub) = started(Backing::Fifo, ProcessSubType::Input, &cmd);
        let path = sub.path.clone();
        sub.leave_running();
        assert!(path.exists());
        // The child was not killed: a late reader still gets its output, and
        // the child removes the FIFO once it is open.
        assert_eq!(std::fs::read_to_string(&path).unwrap(), "hi\n");
        assert!(!path.exists());
    }

    #[test]
    fn a_handed_off_fifo_substitution_waits_for_a_late_reader() {
        // With the FIFO fallback the shell hands the substitution to the job
        // table before the background job opens the FIFO. The writer must not
        // be released while the job runs, and the FIFO must still exist when
        // the job opens it. Cleanup follows the reaping of the job.
        use crate::job::JobTable;
        let (_src, cmd) = cat_of_hi();
        let (_dir, sub) = started(Backing::Fifo, ProcessSubType::Input, &cmd);
        let path = sub.path.clone();

        // The job table under test reaps this child, so no handle is kept.
        let pid = std::process::Command::new("sleep")
            .arg("1")
            .spawn()
            .unwrap()
            .id() as i32;
        let mut jobs = JobTable::new();
        let id = jobs.add_job(pid, "sleep 1 &".to_string(), vec![pid]);
        jobs.attach_process_subs(id, vec![sub]);

        assert!(jobs.reap_finished().is_empty(), "the job still runs");
        std::thread::sleep(Duration::from_millis(200));
        assert_eq!(std::fs::read_to_string(&path).unwrap(), "hi\n");

        let finished = loop {
            let finished = jobs.reap_finished();
            if !finished.is_empty() {
                break finished;
            }
            std::thread::sleep(Duration::from_millis(20));
        };
        assert!(finishes_within(10, move || {
            for job in finished {
                for sub in job.process_subs {
                    sub.cleanup().unwrap();
                }
            }
        }));
        assert!(!path.exists());
    }
}
