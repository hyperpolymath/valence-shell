// SPDX-License-Identifier: MPL-2.0
// Copyright (c) Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
//! Interactive REPL
//!
//! Provides an interactive shell experience with:
//! - Command history
//! - Tab completion
//! - Colored prompts showing transaction state

use anyhow::Result;
use colored::Colorize;
use std::io::{self, BufRead, Write};

use crate::executable::{self, ExecutableCommand, ExecutionResult};
use crate::parser;
use crate::signals;
use crate::state::ShellState;

/// Run the interactive REPL (Read-Eval-Print Loop).
///
/// Starts an interactive shell session with:
/// - Command history
/// - Colored prompts showing transaction state
/// - Ctrl+C handling for interrupting commands
/// - EOF (Ctrl+D) to exit
///
/// # Arguments
/// * `state` - Mutable shell state for command execution
///
/// # Errors
/// Returns error if:
/// - SIGINT handler installation fails
/// - Terminal I/O fails
/// - Command execution fails fatally
///
/// # Examples
/// ```no_run
/// use vsh::repl;
/// use vsh::state::ShellState;
///
/// let mut state = ShellState::new("/tmp/workspace")?;
/// repl::run(&mut state)?;  // Starts interactive shell
/// # Ok::<(), anyhow::Error>(())
/// ```
pub fn run(state: &mut ShellState) -> Result<()> {
    // A person is typing: job notices print before each prompt, and an
    // `exit` with too many operands reports the error and stays open.
    state.interactive = true;

    // Install SIGINT handler for graceful Ctrl+C handling; a failure only
    // means Ctrl-C keeps its default behaviour, so warn and continue.
    if let Err(e) = ctrlc::set_handler(move || {
        signals::request_interrupt();
    }) {
        eprintln!("vsh: warning: could not install Ctrl-C handler ({e})");
    }

    let stdin = io::stdin();
    let mut stdout = io::stdout();

    loop {
        // Report the background jobs that ended since the last prompt.
        state.reap_jobs();
        for notice in state.job_notices.drain(..) {
            println!("{notice}");
        }

        // Build prompt
        let prompt = build_prompt(state);
        print!("{}", prompt);
        stdout.flush()?;

        // Read line
        let mut input = String::new();
        if stdin.lock().read_line(&mut input)? == 0 {
            // EOF
            break;
        }

        let input = input.trim();
        if input.is_empty() || input.starts_with('#') {
            // Skip empty lines and comments
            continue;
        }

        // Split on semicolons and execute each segment
        let segments = parser::split_on_semicolons(input);
        let mut should_break = false;
        for segment in segments {
            let segment = segment.trim();
            if segment.is_empty() || segment.starts_with('#') {
                continue;
            }
            match execute_line(state, segment) {
                Ok(should_exit) => {
                    if should_exit {
                        should_break = true;
                        break;
                    }
                }
                Err(e) => {
                    eprintln!("{} {}", "Error:".bright_red(), e);
                    state.last_exit_code = 1;
                    // POSIX: continue executing remaining commands after error
                }
            }
        }

        // Fire any pending signal traps (e.g. trap 'handler' INT).
        if executable::run_pending_traps(state) {
            break;
        }

        if should_break {
            break;
        }
    }

    println!("{}", "\nGoodbye!".bright_blue());
    Ok(())
}

fn build_prompt(state: &ShellState) -> String {
    let txn_indicator = if let Some(ref txn) = state.active_transaction {
        format!("{}/", format!("txn:{}", txn.name).bright_cyan())
    } else {
        String::new()
    };

    let undo_count = state.history.iter().filter(|o| !o.undone).count();
    let undo_indicator = if undo_count > 0 {
        format!(" {}", format!("[{}↩]", undo_count).bright_black())
    } else {
        String::new()
    };

    format!(
        "{}{}{}> ",
        "vsh".bright_blue().bold(),
        txn_indicator,
        undo_indicator
    )
}

fn execute_line(state: &mut ShellState, input: &str) -> Result<bool> {
    // Handle special commands first (not parsed)
    let trimmed = input.trim();

    match trimmed {
        "help" | "?" => {
            print_help();
            return Ok(false);
        }
        "clear" => {
            print!("\x1B[2J\x1B[1;1H");
            return Ok(false);
        }
        "status" => {
            print_status(state);
            return Ok(false);
        }
        _ => {}
    }

    // Handle aliases before parsing
    let input_normalized = match trimmed {
        s if s.starts_with("u ") || s == "u" => trimmed.replacen("u", "undo", 1),
        s if s.starts_with("r ") || s == "r" => trimmed.replacen("r", "redo", 1),
        s if s.starts_with("h ") || s == "h" => trimmed.replacen("h", "history", 1),
        s if s.starts_with("g ") || s == "g" => trimmed.replacen("g", "graph", 1),
        "q" => "quit".to_string(),
        _ => trimmed.to_string(),
    };

    // POSIX §2.3.1: Expand user-defined aliases on the input before parsing.
    let input_aliased = state.aliases.expand(&input_normalized);

    // Parse command using the parser
    let cmd = parser::parse_command(&input_aliased)?;

    // Execute command using trait (Seam 1↔2)
    let result = cmd.execute(state)?;

    // Handle execution result
    match result {
        ExecutionResult::Exit => Ok(true),
        ExecutionResult::ExternalCommand { exit_code } | ExecutionResult::Return { exit_code } => {
            // Return leaking past a function boundary is defensive: the
            // `Command::Return` handler already errors if invoked outside
            // a function, so we treat it as a plain exit-code result here.
            state.last_exit_code = exit_code;
            Ok(false)
        }
        ExecutionResult::Success => {
            // A command that succeeded leaves status 0, as it does in a
            // script. Without this `$?`, and the status `exit` hands on,
            // stayed at whatever the last failing command left.
            state.last_exit_code = 0;
            Ok(false)
        }
    }
}

fn print_help() {
    println!("{}", "═══ Valence Shell Commands ═══".bright_blue().bold());
    println!();

    println!("{}", "Filesystem Operations:".bright_yellow());
    println!(
        "  {}      Create a directory",
        "mkdir <path>".bright_green()
    );
    println!(
        "  {}      Remove an empty directory",
        "rmdir <path>".bright_green()
    );
    println!(
        "  {}      Create an empty file",
        "touch <path>".bright_green()
    );
    println!("  {}         Remove a file", "rm <path>".bright_green());
    println!(
        "  {}         List directory contents",
        "ls [path]".bright_green()
    );
    println!("  {}         Change directory", "cd [path]".bright_green());
    println!(
        "  {}          Return to previous directory",
        "cd -".bright_green()
    );
    println!(
        "  {}            Show current directory",
        "pwd".bright_green()
    );
    println!();

    println!("{}", "Reversibility:".bright_yellow());
    println!(
        "  {}        Undo last operation(s)",
        "undo [N]".bright_cyan()
    );
    println!(
        "  {}        Redo last undone operation(s)",
        "redo [N]".bright_cyan()
    );
    println!("  {} Show operation history", "history [N]".bright_cyan());
    println!(
        "  {}       Add --proofs to see theorems",
        "history -p".bright_cyan()
    );
    println!("  {}           Show operation DAG", "graph".bright_cyan());
    println!();

    println!("{}", "Transactions:".bright_yellow());
    println!(
        "  {}  Start a transaction group",
        "begin <name>".bright_magenta()
    );
    println!(
        "  {}         Commit current transaction",
        "commit".bright_magenta()
    );
    println!(
        "  {}       Rollback current transaction",
        "rollback".bright_magenta()
    );
    println!();

    println!("{}", "Job Control:".bright_yellow());
    println!("  {}  Run command in background", "cmd &".bright_green());
    println!("  {}            List all jobs", "jobs".bright_green());
    println!("  {}       List jobs with PIDs", "jobs -l".bright_green());
    println!(
        "  {}        Bring job to foreground",
        "fg [%N]".bright_green()
    );
    println!(
        "  {}        Continue job in background",
        "bg [%N]".bright_green()
    );
    println!(
        "  {}      Send signal to job",
        "kill [-%N] %N".bright_green()
    );
    println!();

    println!("{}", "Information:".bright_yellow());
    println!(
        "  {}         Show verification info",
        "proofs".bright_white()
    );
    println!("  {}         Show shell status", "status".bright_white());
    println!("  {}           Show this help", "help".bright_white());
    println!();

    println!("{}", "Other:".bright_yellow());
    println!("  {}          Clear screen", "clear".bright_black());
    println!("  {}           Exit shell", "exit".bright_black());
    println!();

    println!("{}", "External Commands:".bright_yellow());
    println!("  Any other command will be executed as an external program");
    println!(
        "  Example: {} or {}",
        "ls -la".bright_green(),
        "cat file.txt".bright_green()
    );
    println!();

    println!(
        "{}",
        "All filesystem operations are reversible with 'undo'".bright_black()
    );
    println!(
        "{}",
        "Backed by formal proofs - use 'proofs' to see details".bright_black()
    );
}

/// The session root and the working directory, as `status` shows them. The
/// two differ after `cd`; the sandbox boundary is the first.
fn location_lines(state: &ShellState) -> [String; 2] {
    [
        format!(
            "  {}: {}",
            "Sandbox root".bright_black(),
            state.session_root().display()
        ),
        format!(
            "  {}: {}",
            "Working directory".bright_black(),
            state.cwd().display()
        ),
    ]
}

fn print_status(state: &ShellState) {
    println!("{}", "═══ Shell Status ═══".bright_blue().bold());
    println!();
    for line in location_lines(state) {
        println!("{line}");
    }
    println!(
        "  {}: {}",
        "Total operations".bright_black(),
        state.history.len()
    );
    println!(
        "  {}: {}",
        "Undoable ops".bright_black(),
        state.history.iter().filter(|o| !o.undone).count()
    );
    println!(
        "  {}: {}",
        "Redo stack".bright_black(),
        state.get_redo_stack().len()
    );

    if let Some(ref txn) = state.active_transaction {
        println!();
        println!(
            "  {}: {} ({})",
            "Active transaction".bright_cyan(),
            txn.name,
            format!("{} ops", txn.operations.len()).bright_black()
        );
    }

    println!(
        "  {}: {}",
        "Completed transactions".bright_black(),
        state.transactions.len()
    );
}

#[cfg(test)]
mod status_display_tests {
    use super::*;

    /// After `cd`, `status` still names the session root as the sandbox
    /// root, and shows the working directory beside it. It used to show the
    /// working directory under the label "Sandbox root".
    #[test]
    fn status_shows_the_session_root_and_the_working_directory() {
        let temp = tempfile::tempdir().unwrap();
        let root = std::fs::canonicalize(temp.path()).unwrap();
        std::fs::create_dir(root.join("sub")).unwrap();
        let mut state = ShellState::new(root.to_str().unwrap()).unwrap();
        state.set_cwd(&root.join("sub")).unwrap();

        let [sandbox, working] = location_lines(&state);

        assert!(sandbox.contains("Sandbox root"));
        assert!(sandbox.ends_with(&root.display().to_string()), "{sandbox}");
        assert!(working.contains("Working directory"));
        assert!(
            working.ends_with(&root.join("sub").display().to_string()),
            "{working}"
        );
    }
}

#[cfg(test)]
mod status_tests {
    use super::*;

    fn state() -> (tempfile::TempDir, ShellState) {
        let root = tempfile::tempdir().expect("temporary directory");
        let state = ShellState::new(root.path().to_str().expect("a UTF-8 path"))
            .expect("open the shell state");
        (root, state)
    }

    /// A command that succeeds leaves status 0. It used to leave whatever
    /// the last failing command had set, which `$?` and `exit` then showed.
    #[test]
    fn a_command_that_succeeds_resets_the_status() {
        let (_root, mut state) = state();
        state.last_exit_code = 7;

        let leave = execute_line(&mut state, "mkdir made").expect("mkdir runs");

        assert!(!leave);
        assert_eq!(state.last_exit_code, 0);
    }

    /// Typed at a prompt, `exit` with too many operands is reported and the
    /// shell stays open, as in bash.
    #[test]
    fn exit_with_too_many_operands_keeps_an_interactive_shell_open() {
        let (_root, mut state) = state();
        state.interactive = true;

        let leave = execute_line(&mut state, "exit 1 2").expect("exit is handled");

        assert!(!leave);
        assert_eq!(state.last_exit_code, 1);
    }
}
