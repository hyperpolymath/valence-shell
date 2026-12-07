// SPDX-License-Identifier: MPL-2.0
// Copyright (c) Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
//! Enhanced REPL with reedline
//!
//! Features:
//! - Tab completion for commands and paths
//! - Syntax highlighting
//! - History search (Ctrl+R)
//! - Multi-line editing
//! - Better prompts showing undo stack

use anyhow::Result;
use nu_ansi_term::{Color, Style};
use reedline::{
    default_emacs_keybindings, ColumnarMenu, Completer, DefaultHinter, DefaultValidator, Emacs,
    FileBackedHistory, KeyCode, KeyModifiers, MenuBuilder, Prompt, PromptEditMode,
    PromptHistorySearch, PromptHistorySearchStatus, Reedline, ReedlineEvent, ReedlineMenu, Signal,
    Span, Suggestion,
};
use std::borrow::Cow;
use std::path::PathBuf;

use crate::executable::{self, ExecutableCommand, ExecutionResult};
use crate::highlighter::VshHighlighter;
use crate::parser;
use crate::signals;
use crate::state::ShellState;

/// Shell commands for completion
const BUILTIN_COMMANDS: &[&str] = &[
    "cd",
    "pwd",
    "exit",
    "mkdir",
    "rmdir",
    "touch",
    "rm",
    "cp",
    "mv",
    "ln",
    "cat",
    "echo",
    "ls",
    "undo",
    "redo",
    "history",
    "begin",
    "commit",
    "rollback",
    "help",
    "true",
    "false",
    "read",
    "source",
    "set",
    "unset",
    "eval",
    "export",
    "if",
    "then",
    "elif",
    "else",
    "fi",
    "while",
    "until",
    "for",
    "do",
    "done",
    "case",
    "esac",
    "in",
    "test",
    "jobs",
    "fg",
    "bg",
    "kill",
    "chmod",
    "chown",
    "explain",
    "checkpoint",
    "restore",
    "checkpoints",
    "diff",
    "replay",
];

/// Custom completer for VSH
struct VshCompleter;

impl Completer for VshCompleter {
    fn complete(&mut self, line: &str, pos: usize) -> Vec<Suggestion> {
        let words: Vec<&str> = line[..pos].split_whitespace().collect();

        if words.is_empty() || (words.len() == 1 && !line.ends_with(' ')) {
            // Complete command
            let prefix = words.first().unwrap_or(&"");
            BUILTIN_COMMANDS
                .iter()
                .filter(|cmd| cmd.starts_with(prefix))
                .map(|cmd| Suggestion {
                    value: cmd.to_string(),
                    description: None,
                    style: None,
                    extra: None,
                    span: Span::new(pos.saturating_sub(prefix.len()), pos),
                    append_whitespace: true,
                })
                .collect()
        } else {
            // Complete file paths
            let last_word = words.last().unwrap_or(&"");
            complete_path(last_word, pos)
        }
    }
}

fn complete_path(prefix: &str, pos: usize) -> Vec<Suggestion> {
    let path = if prefix.is_empty() {
        PathBuf::from(".")
    } else if prefix.ends_with('/') {
        PathBuf::from(prefix)
    } else {
        PathBuf::from(prefix)
            .parent()
            .unwrap_or_else(|| std::path::Path::new("."))
            .to_path_buf()
    };

    let prefix_path = PathBuf::from(prefix);
    let filename_prefix = if prefix.ends_with('/') {
        ""
    } else {
        prefix_path
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or("")
    };

    let Ok(entries) = std::fs::read_dir(&path) else {
        return vec![];
    };

    entries
        .filter_map(|entry| {
            let entry = entry.ok()?;
            let name = entry.file_name().to_string_lossy().into_owned();

            if !name.starts_with(filename_prefix) {
                return None;
            }

            let is_dir = entry.file_type().ok()?.is_dir();
            let value = if is_dir {
                format!("{}/", name)
            } else {
                name.clone()
            };

            Some(Suggestion {
                value,
                description: if is_dir {
                    Some("directory".to_string())
                } else {
                    Some("file".to_string())
                },
                style: if is_dir {
                    Some(Style::new().fg(Color::Blue).bold())
                } else {
                    None
                },
                extra: None,
                span: Span::new(pos.saturating_sub(filename_prefix.len()), pos),
                append_whitespace: !is_dir,
            })
        })
        .take(50)
        .collect()
}

/// Custom prompt for VSH
struct VshPrompt {
    txn_name: Option<String>,
    undo_count: usize,
    #[allow(dead_code)]
    cwd: String,
    continuation: bool,
}

impl Prompt for VshPrompt {
    fn render_prompt_left(&self) -> Cow<'_, str> {
        Cow::Borrowed("")
    }

    fn render_prompt_right(&self) -> Cow<'_, str> {
        if let Some(ref txn) = self.txn_name {
            Cow::Owned(format!("[txn:{}]", txn))
        } else {
            Cow::Borrowed("")
        }
    }

    fn render_prompt_indicator(&self, _edit_mode: PromptEditMode) -> Cow<'_, str> {
        if self.continuation {
            return Cow::Owned(Color::Yellow.paint("...> ").to_string());
        }

        let undo_indicator = if self.undo_count > 0 {
            format!("({}) ", self.undo_count)
        } else {
            String::new()
        };

        let txn_indicator = if self.txn_name.is_some() {
            Color::Cyan.paint("txn> ")
        } else {
            Color::Green.paint("vsh> ")
        };

        Cow::Owned(format!("{}{}", undo_indicator, txn_indicator))
    }

    fn render_prompt_multiline_indicator(&self) -> Cow<'_, str> {
        Cow::Borrowed("...> ")
    }

    fn render_prompt_history_search_indicator(
        &self,
        history_search: PromptHistorySearch,
    ) -> Cow<'_, str> {
        let prefix = match history_search.status {
            PromptHistorySearchStatus::Passing => "",
            PromptHistorySearchStatus::Failing => "failing ",
        };

        Cow::Owned(format!(
            "({}reverse-search: {}) ",
            prefix, history_search.term
        ))
    }
}

/// Run enhanced REPL
pub fn run(state: &mut ShellState) -> Result<()> {
    // A person is typing: job notices print before each prompt, and an
    // `exit` with too many operands reports the error and stays open.
    state.interactive = true;

    // Set up history file
    let history_file = dirs::home_dir()
        .unwrap_or_else(|| PathBuf::from("/tmp"))
        .join(".vsh_history");

    // Set up completion menu
    let completion_menu = Box::new(ColumnarMenu::default().with_name("completion_menu"));

    // Set up keybindings
    let mut keybindings = default_emacs_keybindings();
    keybindings.add_binding(
        KeyModifiers::NONE,
        KeyCode::Tab,
        ReedlineEvent::UntilFound(vec![
            ReedlineEvent::Menu("completion_menu".to_string()),
            ReedlineEvent::MenuNext,
        ]),
    );

    let edit_mode = Box::new(Emacs::new(keybindings));

    // Create reedline instance
    let mut line_editor = Reedline::create()
        .with_completer(Box::new(VshCompleter))
        .with_highlighter(Box::new(VshHighlighter::new()))
        .with_hinter(Box::new(
            DefaultHinter::default().with_style(Style::new().fg(Color::DarkGray)),
        ))
        .with_validator(Box::new(DefaultValidator))
        .with_edit_mode(edit_mode)
        .with_menu(ReedlineMenu::EngineCompleter(completion_menu));

    // Attach a file-backed history if it opens; otherwise fall back to
    // reedline's in-memory history instead of aborting the shell.
    match FileBackedHistory::with_file(1000, history_file) {
        Ok(h) => line_editor = line_editor.with_history(Box::new(h)),
        Err(e) => eprintln!("vsh: warning: history disabled ({e}); using in-memory history"),
    }

    // Install SIGINT handler; a failure only means Ctrl-C keeps its default
    // behaviour, so warn and continue rather than panicking.
    if let Err(e) = ctrlc::set_handler(move || {
        signals::request_interrupt();
    }) {
        eprintln!("vsh: warning: could not install Ctrl-C handler ({e})");
    }

    let mut accumulated_input = String::new();

    loop {
        // Report the background jobs that ended since the last prompt.
        state.reap_jobs();
        for notice in state.job_notices.drain(..) {
            println!("{notice}");
        }

        // Build prompt
        let txn_name = state.active_transaction.as_ref().map(|t| t.name.clone());
        let undo_count = state.history.iter().filter(|o| !o.undone).count();
        let cwd = std::env::current_dir()
            .ok()
            .and_then(|p| p.to_str().map(|s| s.to_string()))
            .unwrap_or_else(|| "/".to_string());

        let is_continuation = !accumulated_input.is_empty();
        let prompt = VshPrompt {
            txn_name,
            undo_count,
            cwd,
            continuation: is_continuation,
        };

        // Read input
        let sig = line_editor.read_line(&prompt);

        match sig {
            Ok(Signal::Success(input)) => {
                let input = input.trim();

                // Multi-line accumulation for control structures
                if !accumulated_input.is_empty() {
                    accumulated_input.push_str("; ");
                    accumulated_input.push_str(input);

                    // Check if the control structure is now complete
                    if parser::is_incomplete_control_structure(&accumulated_input) {
                        continue; // Need more lines
                    }

                    // Complete — execute the accumulated input
                    let full_input = std::mem::take(&mut accumulated_input);
                    match execute_segments(state, &full_input) {
                        Ok(true) => break,
                        Ok(false) => {}
                        Err(e) => eprintln!("{} {}", Color::Red.paint("Error:"), e),
                    }
                    continue;
                }

                if input.is_empty() || input.starts_with('#') {
                    continue;
                }

                // Check if this starts an incomplete control structure
                if parser::is_incomplete_control_structure(input) {
                    accumulated_input = input.to_string();
                    continue; // Switch to multi-line mode
                }

                // Execute input segments
                match execute_segments(state, input) {
                    Ok(true) => break,
                    Ok(false) => {}
                    Err(e) => eprintln!("{} {}", Color::Red.paint("Error:"), e),
                }
            }
            Ok(Signal::CtrlD) => {
                if !accumulated_input.is_empty() {
                    accumulated_input.clear();
                    eprintln!("{}", Color::Yellow.paint("Cancelled incomplete input"));
                    continue;
                }
                println!("{}", Color::Blue.paint("\nGoodbye!"));
                break;
            }
            Ok(Signal::CtrlC) => {
                if !accumulated_input.is_empty() {
                    accumulated_input.clear();
                    // Cancel multi-line input
                }
                // Fire INT trap if registered (e.g. trap 'echo caught' INT).
                // Reedline handles Ctrl-C itself (returns Signal::CtrlC) so
                // we fire the trap synchronously here rather than relying on
                // the SIGINT flag.
                if let Some(handler) = state
                    .traps
                    .get(crate::posix_builtins::TrapSignal::Int)
                    .map(|s| s.to_string())
                {
                    if let Ok(cmd) = parser::parse_command(&handler) {
                        if let Ok(ExecutionResult::Exit) = cmd.execute(state) {
                            break;
                        }
                    }
                }
                continue;
            }
            Err(err) => {
                eprintln!("Error reading input: {}", err);
                break;
            }
        }
    }

    Ok(())
}

/// Execute input split into semicolon-delimited segments.
/// Returns Ok(true) if shell should exit.
fn execute_segments(state: &mut ShellState, input: &str) -> Result<bool> {
    let segments = parser::split_on_semicolons(input);
    for segment in segments {
        let segment = segment.trim();
        if segment.is_empty() || segment.starts_with('#') {
            continue;
        }
        match execute_line(state, segment) {
            Ok(true) => return Ok(true),
            Ok(false) => {}
            Err(e) => {
                eprintln!("{} {}", Color::Red.paint("Error:"), e);
                state.last_exit_code = 1;
                // POSIX: continue executing remaining commands after error
            }
        }
    }
    // Fire any pending signal traps (e.g. trap 'handler' INT); a trap that
    // runs `exit` ends the shell.
    Ok(executable::run_pending_traps(state))
}

fn execute_line(state: &mut ShellState, input: &str) -> Result<bool> {
    // Check for exit
    if input == "exit" || input == "quit" {
        return Ok(true);
    }

    // POSIX §2.3.1: Expand user-defined aliases before parsing.
    let input_aliased = state.aliases.expand(input);

    // Parse command
    let cmd = parser::parse_command(&input_aliased)?;

    // Execute command
    let result = cmd.execute(state)?;

    // Handle execution result
    match result {
        ExecutionResult::Exit => Ok(true),
        ExecutionResult::ExternalCommand { exit_code } | ExecutionResult::Return { exit_code } => {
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
