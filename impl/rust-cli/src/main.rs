// SPDX-License-Identifier: MPL-2.0
// Copyright (c) Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
//! Valence Shell (vsh) - a reversible shell, a research prototype
//!
//! This is the user-facing CLI for Valence Shell. It provides:
//! - Interactive shell with command history
//! - Undo, and redo where it is implemented, for the shell's own
//!   filesystem operations (`obliterate` cannot be undone)
//! - Transaction grouping
//! - Proof references for each operation
//! - Shell script execution (`vsh script.sh`, `vsh -c "cmd"`)
//!
//! Architecture:
//! - This Rust binary does everything the shell does today
//! - The proofs are about a model; the link from the model to this code is
//!   tested, not proved (see the `proofs` command)
//! - The BEAM daemon is planned and not built, and the Zig FFI layer is not
//!   connected to this shell
//!
//! Author: Jonathan D.A. Jewell

// No file is changed by its path outside the places that say why (see
// `clippy.toml`).
#![deny(clippy::disallowed_methods)]

use anyhow::{Context, Result};
use clap::{Parser, Subcommand};
use colored::Colorize;

// Use library modules
use vsh::executable::{ExecutableCommand, ExecutionResult};
use vsh::{commands, state};

// REPL modules (choose one based on feature flags)
#[cfg(feature = "enhanced-repl")]
use vsh::enhanced_repl as repl_impl;
#[cfg(not(feature = "enhanced-repl"))]
use vsh::repl as repl_impl;

/// Valence Shell - Every operation is reversible
#[derive(Parser)]
#[command(name = "vsh")]
#[command(author = "Hyperpolymath")]
#[command(version = "0.9.0")]
#[command(about = "A formally verified reversible shell", long_about = None)]
struct Cli {
    /// Enable verbose output showing proof references
    #[arg(short, long)]
    verbose: bool,

    /// Path to sandbox root (default: current directory)
    #[arg(short, long)]
    root: Option<String>,

    /// Execute command string and exit (like bash -c)
    #[arg(short = 'c')]
    command_string: Option<String>,

    /// Script file to execute (positional argument)
    #[arg(value_name = "SCRIPT")]
    script: Option<String>,

    /// Arguments passed to the script ($1, $2, etc.)
    #[arg(value_name = "ARGS", trailing_var_arg = true)]
    script_args: Vec<String>,

    /// Subcommand to run (or enter interactive mode if none)
    #[command(subcommand)]
    command: Option<Commands>,
}

#[derive(Subcommand)]
enum Commands {
    /// Create a directory (reversible)
    Mkdir {
        /// Path to create
        path: String,
    },

    /// Remove a directory (reversible)
    Rmdir {
        /// Path to remove
        path: String,
    },

    /// Create an empty file (reversible)
    Touch {
        /// Path to create
        path: String,
    },

    /// Remove a file (reversible)
    Rm {
        /// Path to remove
        path: String,
    },

    /// Undo the last operation
    Undo {
        /// Number of operations to undo (default: 1)
        #[arg(short, long, default_value = "1")]
        count: usize,
    },

    /// Redo the last undone operation
    Redo {
        /// Number of operations to redo (default: 1)
        #[arg(short, long, default_value = "1")]
        count: usize,
    },

    /// Show operation history with proof references
    History {
        /// Show last N operations
        #[arg(short, long, default_value = "10")]
        count: usize,

        /// Show full proof references
        #[arg(short, long)]
        proofs: bool,
    },

    /// Start a transaction group
    Begin {
        /// Transaction name
        name: String,
    },

    /// Commit current transaction
    Commit,

    /// Rollback current transaction
    Rollback,

    /// Show undo graph
    Graph,

    /// Enter interactive shell mode
    Shell,

    /// Show proof status and verification info
    Proofs,
}

fn main() -> Result<()> {
    let cli = Cli::parse();

    // Initialize shell state
    let root = match cli.root {
        Some(r) => r,
        None => {
            let current = std::env::current_dir().context("Failed to get current directory")?;
            current.to_string_lossy().to_string()
        }
    };

    let mut state = state::ShellState::new(&root)?;

    // A script named on the command line is found from the directory the
    // shell was started in, so it is located before that directory is left.
    let script = cli.script.as_ref().map(|path| {
        std::env::current_dir()
            .map(|started_in| started_in.join(path))
            .unwrap_or_else(|_| std::path::PathBuf::from(path))
    });

    // Enter the session root. The shell's own working directory starts
    // there, and the process must be there too: a command that the shell
    // starts inherits the directory of the process, and `$PWD` reports it.
    // Started with `-r` from somewhere else, the shell ran its first
    // commands in that other directory, outside the session root.
    std::env::set_current_dir(state.cwd()).context("Failed to enter the session root")?;
    // `set_current_dir` leaves the inherited `PWD` naming the launch directory.
    std::env::set_var("PWD", state.cwd());

    // Reap background jobs when SIGCHLD says a child has ended. If the
    // handler cannot be installed, the shell polls at every safe point.
    #[cfg(unix)]
    if let Err(e) = vsh::job::install_sigchld_handler() {
        eprintln!("vsh: warning: could not install SIGCHLD handler ({e})");
    }

    // Mode 1: Execute inline command string (-c "command")
    if let Some(ref cmd_string) = cli.command_string {
        // Set positional parameters: $0 = "vsh", $1.. = script_args
        state.set_positional_params(cli.script_args.clone());
        return execute_script_content(cmd_string, &mut state);
    }

    // Mode 2: Execute a script file (vsh script.sh [args...])
    if let (Some(script_path), Some(script_file)) = (cli.script.as_ref(), script.as_ref()) {
        // Check for shebang or just execute
        let script_content = vsh::fs_pure::read_to_string(script_file)
            .context(format!("Cannot read script: {}", script_path))?;

        // Set positional parameters: $0 = script_path, $1.. = script_args
        state.set_positional_params(cli.script_args.clone());

        // Skip shebang line if present
        let content = if script_content.starts_with("#!") {
            // Skip first line (shebang)
            match script_content.find('\n') {
                Some(pos) => &script_content[pos + 1..],
                None => "",
            }
        } else {
            &script_content
        };

        return execute_script_content(content, &mut state);
    }

    // Mode 3: Interactive or subcommand mode

    // Print banner in interactive mode or verbose
    if cli.command.is_none() || cli.verbose {
        print_banner();
    }

    // An interactive shell leaves with the status of its last command, or the
    // one given to `exit`. The one-shot subcommands leave with 0 or an error.
    let interactive = matches!(cli.command, Some(Commands::Shell) | None);

    match cli.command {
        Some(Commands::Mkdir { path }) => {
            commands::mkdir(&mut state, &path, cli.verbose)?;
        }
        Some(Commands::Rmdir { path }) => {
            commands::rmdir(&mut state, &path, cli.verbose)?;
        }
        Some(Commands::Touch { path }) => {
            commands::touch(&mut state, &path, cli.verbose)?;
        }
        Some(Commands::Rm { path }) => {
            commands::rm(&mut state, &path, cli.verbose)?;
        }
        Some(Commands::Undo { count }) => {
            commands::undo(&mut state, count, cli.verbose)?;
        }
        Some(Commands::Redo { count }) => {
            commands::redo(&mut state, count, cli.verbose)?;
        }
        Some(Commands::History { count, proofs }) => {
            commands::history(&state, count, proofs)?;
        }
        Some(Commands::Begin { name }) => {
            commands::begin_transaction(&mut state, &name)?;
        }
        Some(Commands::Commit) => {
            commands::commit_transaction(&mut state)?;
        }
        Some(Commands::Rollback) => {
            commands::rollback_transaction(&mut state)?;
        }
        Some(Commands::Graph) => {
            commands::show_graph(&state)?;
        }
        Some(Commands::Shell) | None => {
            // Use enhanced REPL with tab completion and syntax highlighting
            repl_impl::run(&mut state)?;
        }
        Some(Commands::Proofs) => {
            commands::show_proofs()?;
        }
    }

    run_exit_trap(&mut state);

    if interactive {
        std::process::exit(state.last_exit_code);
    }

    Ok(())
}

/// Run the EXIT trap, if one is set.
///
/// The text of a trap is a list of commands, as a script is:
/// `trap 'echo a; echo b' EXIT` runs both. It used to be read as one
/// command, so `echo` was given `a; echo b` as its words. A statement that
/// cannot be read, or that fails with an error, is reported and the rest
/// still run; `exit` in the trap ends it.
fn run_exit_trap(state: &mut state::ShellState) {
    let Some(body) = state
        .traps
        .get(vsh::posix_builtins::TrapSignal::Exit)
        .map(|s| s.to_string())
    else {
        return;
    };
    for statement in vsh::parser::split_on_statement_separators(&body) {
        let statement = statement.trim();
        if statement.is_empty() {
            continue;
        }
        let ran = vsh::parser::parse_command(statement).and_then(|cmd| cmd.execute(state));
        match ran {
            Ok(ExecutionResult::Exit) => break,
            Ok(_) => {}
            Err(e) => eprintln!("vsh: trap: {e}"),
        }
    }
}

/// Execute script content (string of commands, one per line or semicolon-separated)
///
/// We split the *entire* content on top-level statement separators (both `;`
/// and `\n`, respecting quotes and control-structure depth), so multi-line
/// `if/fi`, `for/done`, `while/done`, and `case/esac` work exactly as they
/// do in a POSIX shell.
fn execute_script_content(content: &str, state: &mut state::ShellState) -> Result<()> {
    // Strip full-line comments before splitting. (A `#` inside a statement
    // may be part of a quoted string or a parameter expansion, so we only
    // trim whole-line comments here.)
    let stripped: String = content
        .lines()
        .map(|line| {
            let trimmed = line.trim_start();
            if trimmed.starts_with('#') {
                ""
            } else {
                line
            }
        })
        .collect::<Vec<_>>()
        .join("\n");

    for segment in vsh::parser::split_on_statement_separators(&stripped) {
        let segment = segment.trim();
        if segment.is_empty() || segment.starts_with('#') {
            continue;
        }

        match vsh::parser::parse_command(segment) {
            Ok(cmd) => {
                let result = cmd.execute(state)?;
                match result {
                    // `exit` has already set the status to leave with. Stop
                    // here; the EXIT trap and the exit itself follow the loop.
                    ExecutionResult::Exit => break,
                    ExecutionResult::ExternalCommand { exit_code }
                    | ExecutionResult::Return { exit_code } => {
                        state.last_exit_code = exit_code;
                    }
                    ExecutionResult::Success => {
                        state.last_exit_code = 0;
                    }
                }
            }
            Err(e) => {
                eprintln!("vsh: {}", e);
                state.last_exit_code = 1;
            }
        }
    }

    run_exit_trap(state);

    // process::exit runs no destructors: drop the job table first, so the
    // substitutions of ended jobs are released and running jobs keep theirs.
    drop(std::mem::take(&mut state.jobs));
    std::process::exit(state.last_exit_code);
}

/// Print the interactive shell banner and command hints to standard output.
///
/// # Panics
///
/// Panics if writing to standard output fails.
fn print_banner() {
    println!(
        "{}",
        r#"
╔══════════════════════════════════════════════════════════════╗
║  ██╗   ██╗ █████╗ ██╗     ███████╗███╗   ██╗ ██████╗███████╗ ║
║  ██║   ██║██╔══██╗██║     ██╔════╝████╗  ██║██╔════╝██╔════╝ ║
║  ██║   ██║███████║██║     █████╗  ██╔██╗ ██║██║     █████╗   ║
║  ╚██╗ ██╔╝██╔══██║██║     ██╔══╝  ██║╚██╗██║██║     ██╔══╝   ║
║   ╚████╔╝ ██║  ██║███████╗███████╗██║ ╚████║╚██████╗███████╗ ║
║    ╚═══╝  ╚═╝  ╚═╝╚══════╝╚══════╝╚═╝  ╚═══╝ ╚═════╝╚══════╝ ║
║                                                              ║
║  Algorithmic reversibility - not thermodynamic (Landauer)    ║
║  Proofs: Agda source, Lean 4 + Coq rechecks, Z3 checks       ║
╚══════════════════════════════════════════════════════════════╝
"#
        .bright_blue()
    );
    println!(
        "{}",
        "Type 'help' for commands, 'undo' to reverse, 'history --proofs' for proof refs\n"
            .bright_black()
    );
}
