// SPDX-License-Identifier: MPL-2.0
// Copyright (c) Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
//! Executable Command Trait
//!
//! Decouples command parsing from execution, creating a clean seam
//! between Layer 1 (Implementation) and Layer 2 (Parser).

use anyhow::Result;

use crate::parser::Command;
use crate::proof_refs::ProofReference;
use crate::redirection;
use crate::state::ShellState;
use crate::{commands, external};

/// Trait for executable commands with proof references.
///
/// Separates concerns between parsing and execution:
/// - Parser creates [`Command`] enum from user input
/// - This trait handles command execution logic
/// - REPL just calls [`execute`](ExecutableCommand::execute)
///
/// # Examples
/// ```no_run
/// use vsh::executable::ExecutableCommand;
/// use vsh::parser::Command;
/// use vsh::state::ShellState;
///
/// let mut state = ShellState::new("/tmp/test")?;
/// let cmd = Command::Mkdir { path: "test".to_string(), redirects: vec![] };
/// cmd.execute(&mut state)?;
/// # Ok::<(), anyhow::Error>(())
/// ```
pub trait ExecutableCommand {
    /// Execute the command, potentially modifying shell state
    fn execute(&self, state: &mut ShellState) -> Result<ExecutionResult>;

    /// Check if this command is reversible (creates undo entry)
    #[allow(dead_code)]
    fn is_reversible(&self) -> bool;

    /// Get the proof reference for this command (if any)
    #[allow(dead_code)]
    fn proof_reference(&self) -> Option<ProofReference>;

    /// Get command description for display
    #[allow(dead_code)]
    fn description(&self) -> String;
}

/// Result of command execution indicating next REPL action.
///
/// Determines whether the REPL should continue, exit, or handle
/// external command exit codes.
#[derive(Debug)]
pub enum ExecutionResult {
    /// Command completed successfully
    Success,

    /// Command requests shell exit
    Exit,

    /// External command executed with exit code
    ExternalCommand { exit_code: i32 },

    /// `return` was invoked inside a function. This variant propagates
    /// up through nested control structures (if/while/for/case/&&/||)
    /// until it is caught by `execute_function_call`, which converts it
    /// back to a regular exit code result.
    Return { exit_code: i32 },
}

impl Command {
    /// Run the command itself. A failure can come back as an error here;
    /// [`ExecutableCommand::execute`] turns it into a failed status.
    fn run(&self, state: &mut ShellState) -> Result<ExecutionResult> {
        match self {
            // Filesystem operations (reversible)
            Command::Mkdir { path, redirects } => {
                let Some(expanded_path) = expand_operand("mkdir", path, state) else {
                    return Ok(REFUSED);
                };
                if redirects.is_empty() {
                    commands::mkdir(state, &expanded_path, false)?;
                } else {
                    redirection::capture_and_redirect(redirects, state, |s| {
                        commands::mkdir(s, &expanded_path, false)
                    })?;
                }
                Ok(ExecutionResult::Success)
            }

            Command::Rmdir { path, redirects } => {
                let Some(expanded_path) = expand_operand("rmdir", path, state) else {
                    return Ok(REFUSED);
                };
                if redirects.is_empty() {
                    commands::rmdir(state, &expanded_path, false)?;
                } else {
                    redirection::capture_and_redirect(redirects, state, |s| {
                        commands::rmdir(s, &expanded_path, false)
                    })?;
                }
                Ok(ExecutionResult::Success)
            }

            Command::Touch { path, redirects } => {
                let Some(expanded_path) = expand_operand("touch", path, state) else {
                    return Ok(REFUSED);
                };
                if redirects.is_empty() {
                    commands::touch(state, &expanded_path, false)?;
                } else {
                    redirection::capture_and_redirect(redirects, state, |s| {
                        commands::touch(s, &expanded_path, false)
                    })?;
                }
                Ok(ExecutionResult::Success)
            }

            Command::Rm { path, redirects } => {
                let Some(expanded_path) = expand_operand("rm", path, state) else {
                    return Ok(REFUSED);
                };
                if redirects.is_empty() {
                    commands::rm(state, &expanded_path, false)?;
                } else {
                    redirection::capture_and_redirect(redirects, state, |s| {
                        commands::rm(s, &expanded_path, false)
                    })?;
                }
                Ok(ExecutionResult::Success)
            }

            Command::Obliterate {
                path,
                force,
                redirects,
            } => {
                let Some(expanded_path) = expand_operand("obliterate", path, state) else {
                    return Ok(REFUSED);
                };
                if redirects.is_empty() {
                    commands::secure_deletion::obliterate_path(
                        state,
                        &expanded_path,
                        false,
                        *force,
                    )?;
                } else {
                    redirection::capture_and_redirect(redirects, state, |s| {
                        commands::secure_deletion::obliterate_path(s, &expanded_path, false, *force)
                    })?;
                }
                Ok(ExecutionResult::Success)
            }

            Command::Cp {
                src,
                dst,
                redirects,
            } => {
                let Some(expanded_src) = expand_operand("cp", src, state) else {
                    return Ok(REFUSED);
                };
                let Some(expanded_dst) = expand_operand("cp", dst, state) else {
                    return Ok(REFUSED);
                };
                if redirects.is_empty() {
                    commands::cp(state, &expanded_src, &expanded_dst, false)?;
                } else {
                    redirection::capture_and_redirect(redirects, state, |s| {
                        commands::cp(s, &expanded_src, &expanded_dst, false)
                    })?;
                }
                Ok(ExecutionResult::Success)
            }

            Command::Mv {
                src,
                dst,
                redirects,
            } => {
                let Some(expanded_src) = expand_operand("mv", src, state) else {
                    return Ok(REFUSED);
                };
                let Some(expanded_dst) = expand_operand("mv", dst, state) else {
                    return Ok(REFUSED);
                };
                if redirects.is_empty() {
                    commands::mv(state, &expanded_src, &expanded_dst, false)?;
                } else {
                    redirection::capture_and_redirect(redirects, state, |s| {
                        commands::mv(s, &expanded_src, &expanded_dst, false)
                    })?;
                }
                Ok(ExecutionResult::Success)
            }

            Command::Ln {
                target,
                link,
                redirects,
            } => {
                let Some(expanded_target) = expand_operand("ln", target, state) else {
                    return Ok(REFUSED);
                };
                let Some(expanded_link) = expand_operand("ln", link, state) else {
                    return Ok(REFUSED);
                };
                if redirects.is_empty() {
                    commands::symlink(state, &expanded_target, &expanded_link, false)?;
                } else {
                    redirection::capture_and_redirect(redirects, state, |s| {
                        commands::symlink(s, &expanded_target, &expanded_link, false)
                    })?;
                }
                Ok(ExecutionResult::Success)
            }

            Command::Chmod {
                mode,
                path,
                redirects,
            } => {
                // The mode may start with `-` (`chmod -x f`); only an option
                // spelling that an expansion produced is refused.
                let expanded_mode = crate::parser::expand_variables(mode, state);
                if crate::parser::is_chmod_option(&expanded_mode)
                    && !crate::parser::is_chmod_option(mode)
                {
                    eprintln!(
                        "vsh: chmod: '{mode}' expands to '{expanded_mode}', an option the \
                         built-in chmod does not handle; nothing was done"
                    );
                    return Ok(REFUSED);
                }
                let Some(expanded_path) = expand_operand("chmod", path, state) else {
                    return Ok(REFUSED);
                };
                if redirects.is_empty() {
                    commands::chmod(state, &expanded_mode, &expanded_path, false)?;
                } else {
                    redirection::capture_and_redirect(redirects, state, |s| {
                        commands::chmod(s, &expanded_mode, &expanded_path, false)
                    })?;
                }
                Ok(ExecutionResult::Success)
            }

            #[cfg(unix)]
            Command::Chown {
                owner,
                path,
                redirects,
            } => {
                let Some(expanded_owner) = expand_operand("chown", owner, state) else {
                    return Ok(REFUSED);
                };
                let Some(expanded_path) = expand_operand("chown", path, state) else {
                    return Ok(REFUSED);
                };
                if redirects.is_empty() {
                    commands::chown(state, &expanded_owner, &expanded_path, false)?;
                } else {
                    redirection::capture_and_redirect(redirects, state, |s| {
                        commands::chown(s, &expanded_owner, &expanded_path, false)
                    })?;
                }
                Ok(ExecutionResult::Success)
            }

            #[cfg(not(unix))]
            Command::Chown { .. } => {
                anyhow::bail!("chown not supported on this platform");
            }

            // Undo/redo operations
            Command::Undo { count } => {
                commands::undo(state, *count, false)?;
                Ok(ExecutionResult::Success)
            }

            Command::Redo { count } => {
                commands::redo(state, *count, false)?;
                Ok(ExecutionResult::Success)
            }

            Command::History { count, show_proofs } => {
                commands::history(state, *count, *show_proofs)?;
                Ok(ExecutionResult::Success)
            }

            // Transactions
            Command::Begin { name } => {
                let expanded_name = crate::parser::expand_variables(name, state);
                commands::begin_transaction(state, &expanded_name)?;
                Ok(ExecutionResult::Success)
            }

            Command::Commit => {
                commands::commit_transaction(state)?;
                Ok(ExecutionResult::Success)
            }

            Command::Rollback => {
                commands::rollback_transaction(state)?;
                Ok(ExecutionResult::Success)
            }

            // Display commands
            Command::Graph => {
                commands::show_graph(state)?;
                Ok(ExecutionResult::Success)
            }

            Command::Proofs => {
                commands::show_proofs()?;
                Ok(ExecutionResult::Success)
            }

            Command::Help { topic, redirects } => {
                let topic = topic
                    .as_ref()
                    .map(|t| crate::parser::expand_variables(t, state));
                let show =
                    || crate::help::display_help(topic.as_deref(), crate::help::HelpTier::Verbose);
                if redirects.is_empty() {
                    show()?;
                } else {
                    // `help mkdir > file`: the redirection was parsed and
                    // then dropped, so the text went to the terminal.
                    redirection::capture_and_redirect(redirects, state, |_| show())?;
                }
                Ok(ExecutionResult::Success)
            }

            // A built-in that does not take what it was given: say so,
            // do nothing, and fail like any other command that fails.
            Command::Refused { message } => {
                eprintln!("vsh: {message}");
                Ok(REFUSED)
            }

            // Exit commands
            Command::Exit { code, too_many } => {
                // A status that is not a number comes first: status 2, and
                // the shell ends, whatever else was given (bash and dash).
                let status = match code {
                    Some(code) => {
                        let text = crate::parser::expand_variables(code, state);
                        match text.trim().parse::<i64>() {
                            // Only the low eight bits reach the caller (POSIX).
                            Ok(status) => Some((status & 0xFF) as i32),
                            Err(_) => {
                                eprintln!("vsh: exit: {}: numeric argument required", text);
                                state.last_exit_code = 2;
                                return Ok(ExecutionResult::Exit);
                            }
                        }
                    }
                    None => None,
                };
                // More than one operand is an error. A shell that is running
                // a script stops there with status 1, as bash does. A shell a
                // person is typing into reports it and stays open.
                if *too_many {
                    eprintln!("vsh: exit: too many arguments");
                    state.last_exit_code = 1;
                    return Ok(if state.interactive {
                        ExecutionResult::ExternalCommand { exit_code: 1 }
                    } else {
                        ExecutionResult::Exit
                    });
                }
                // `exit` alone keeps the status of the last command.
                if let Some(status) = status {
                    state.last_exit_code = status;
                }
                Ok(ExecutionResult::Exit)
            }
            Command::Quit => Ok(ExecutionResult::Exit),

            // Navigation (built-ins but not reversible)
            Command::Ls { path, redirects } => {
                // Expand variables in path
                let expanded_path = match path {
                    Some(p) => match expand_operand("ls", p, state) {
                        Some(expanded) => Some(expanded),
                        None => return Ok(REFUSED),
                    },
                    None => None,
                };

                if redirects.is_empty() {
                    // Direct output to terminal
                    use std::fs;

                    let target = if let Some(ref p) = expanded_path {
                        state.resolve_path(p)
                    } else {
                        state.cwd().to_path_buf()
                    };

                    if !target.is_dir() {
                        anyhow::bail!("Not a directory");
                    }

                    for entry in fs::read_dir(&target)? {
                        let entry = entry?;
                        let name = entry.file_name();
                        let file_type = entry.file_type()?;
                        if file_type.is_dir() {
                            use colored::Colorize;
                            println!("{}/", name.to_string_lossy().bright_blue());
                        } else {
                            println!("{}", name.to_string_lossy());
                        }
                    }
                } else {
                    // Capture and redirect output
                    redirection::capture_and_redirect(redirects, state, |s| {
                        use std::fs;

                        let target = if let Some(ref p) = expanded_path {
                            s.resolve_path(p)
                        } else {
                            s.cwd().to_path_buf()
                        };

                        if !target.is_dir() {
                            anyhow::bail!("Not a directory");
                        }

                        for entry in fs::read_dir(&target)? {
                            let entry = entry?;
                            let name = entry.file_name();
                            let file_type = entry.file_type()?;
                            if file_type.is_dir() {
                                // No colors when redirecting
                                println!("{}/", name.to_string_lossy());
                            } else {
                                println!("{}", name.to_string_lossy());
                            }
                        }
                        Ok(())
                    })?;
                }
                Ok(ExecutionResult::Success)
            }

            Command::Pwd { redirects } => {
                if redirects.is_empty() {
                    println!("{}", state.cwd().display());
                } else {
                    redirection::capture_and_redirect(redirects, state, |s| {
                        println!("{}", s.cwd().display());
                        Ok(())
                    })?;
                }
                Ok(ExecutionResult::Success)
            }

            Command::Cd { path } => {
                use std::path::PathBuf;

                // Expand variables in path first
                let expanded_path = match path {
                    Some(p) => match expand_operand("cd", p, state) {
                        Some(expanded) => Some(expanded),
                        None => return Ok(REFUSED),
                    },
                    None => None,
                };

                let target = if let Some(ref p) = expanded_path {
                    if p == "-" {
                        // cd - : swap to previous directory
                        match &state.previous_dir {
                            Some(prev) => {
                                // Print the directory we're switching to (bash behavior)
                                println!("{}", prev.display());
                                prev.clone()
                            }
                            None => {
                                anyhow::bail!("cd: OLDPWD not set");
                            }
                        }
                    } else if p.starts_with('/') {
                        // A path that starts with `/`. If it names a real
                        // directory inside the session root (as `pwd` prints,
                        // or as `~/...` expands to), use it. Otherwise read it
                        // as relative to the session root, as every other
                        // command does.
                        let literal = PathBuf::from(p);
                        let inside = std::fs::canonicalize(&literal)
                            .map(|real| real.starts_with(state.session_root()))
                            .unwrap_or(false);
                        if inside {
                            literal
                        } else {
                            state.resolve_path(p)
                        }
                    } else {
                        // Relative to the working directory
                        state.resolve_path(p)
                    }
                } else {
                    // `cd` with no argument goes to the session root: the
                    // shell is confined to it, and the home directory is
                    // normally outside.
                    state.session_root().to_path_buf()
                };

                if !target.exists() {
                    anyhow::bail!("cd: {}: No such file or directory", target.display());
                }

                if !target.is_dir() {
                    anyhow::bail!("cd: {}: Not a directory", target.display());
                }

                // Confine the working directory to the session root. This
                // resolves symbolic links first, so a link that leads out of
                // the root is refused too.
                let previous = state.cwd().to_path_buf();
                state.set_cwd(&target)?;

                // Change the process's working directory, for external
                // commands. If that fails, the shell's own stays put.
                if let Err(e) = std::env::set_current_dir(state.cwd()) {
                    state.set_cwd(&previous)?;
                    return Err(e.into());
                }
                state.set_previous_dir(previous);

                Ok(ExecutionResult::Success)
            }

            // Conditionals
            Command::Test { args, redirects } => {
                // Expand arguments
                let expanded_args: Vec<String> = args
                    .iter()
                    .map(|arg| crate::parser::expand_variables(arg, state))
                    .collect();

                let exit_code = if redirects.is_empty() {
                    crate::test_command::execute_test(&expanded_args, false)?
                } else {
                    let mut code = 0;
                    redirection::capture_and_redirect(redirects, state, |_s| {
                        code = crate::test_command::execute_test(&expanded_args, false)?;
                        Ok(())
                    })?;
                    code
                };

                Ok(ExecutionResult::ExternalCommand { exit_code })
            }

            Command::Bracket { args, redirects } => {
                // Expand arguments
                let expanded_args: Vec<String> = args
                    .iter()
                    .map(|arg| crate::parser::expand_variables(arg, state))
                    .collect();

                // The parser has already checked for the closing `]` and
                // removed it, so the arguments are a plain `test` expression.
                let exit_code = if redirects.is_empty() {
                    crate::test_command::execute_test(&expanded_args, false)?
                } else {
                    let mut code = 0;
                    redirection::capture_and_redirect(redirects, state, |_s| {
                        code = crate::test_command::execute_test(&expanded_args, false)?;
                        Ok(())
                    })?;
                    code
                };

                Ok(ExecutionResult::ExternalCommand { exit_code })
            }

            Command::ExtendedTest { args, redirects } => {
                // Extended test [[ ... ]] - NO word splitting, pattern matching enabled
                // Expand variables but without word splitting (key difference from regular test)
                let expanded_args: Vec<String> = args
                    .iter()
                    .map(|arg| crate::parser::expand_variables(arg, state))
                    .collect();

                let exit_code = if redirects.is_empty() {
                    crate::test_command::execute_extended_test(&expanded_args)?
                } else {
                    let mut code = 0;
                    redirection::capture_and_redirect(redirects, state, |_s| {
                        code = crate::test_command::execute_extended_test(&expanded_args)?;
                        Ok(())
                    })?;
                    code
                };

                Ok(ExecutionResult::ExternalCommand { exit_code })
            }

            // External commands (not reversible by default, but redirections are)
            Command::External {
                program,
                args,
                redirects,
                background,
            } => {
                // Expand program name (no process substitutions in program name)
                let expanded_program = crate::parser::expand_with_command_sub(program, state)?;

                // Word expansion: variables, substitutions, braces, globs and
                // quote removal. A failed expansion (for example a glob that
                // reaches a limit) fails the command without running it.
                let expansion =
                    match crate::word::expand_words(args, state, crate::word::ProcessSubs::Allow) {
                        Ok(expansion) => expansion,
                        Err(e) => {
                            eprintln!("vsh: {}: {}", expanded_program, e);
                            return Ok(ExecutionResult::ExternalCommand { exit_code: 1 });
                        }
                    };

                // Check if the command is a shell function before external execution.
                // `if let Some(...)` performs a single map lookup; the former
                // double-lookup plus expect shape could panic and duplicated
                // the lookup.
                if let Some(func_def) = state.functions.get(&expanded_program).cloned() {
                    // The commands of the body may open `/dev/fd/N`. A
                    // background job started by the function inherits those
                    // descriptors too, and may not open a FIFO-backed
                    // substitution until after the function returns.
                    let jobs_before: Vec<usize> =
                        state.jobs.jobs().iter().map(|job| job.id).collect();
                    let result =
                        crate::process_sub::while_inherited(&expansion.process_subs, || {
                            execute_function_call(&func_def, &expansion.lossy_fields(), state)
                        });
                    let new_job_ids: Vec<usize> = state
                        .jobs
                        .jobs()
                        .iter()
                        .filter(|job| !jobs_before.contains(&job.id))
                        .map(|job| job.id)
                        .collect();
                    if new_job_ids.is_empty() {
                        expansion.finish(&mut state.jobs);
                    } else {
                        state
                            .jobs
                            .attach_process_subs_to_jobs(new_job_ids, expansion.process_subs);
                    }
                    return result;
                }

                let expanded_args = &expansion.fields;

                // Execute main command
                if *background {
                    // Background execution. The job inherits the pipe ends
                    // of its substitutions.
                    let started =
                        crate::process_sub::while_inherited(&expansion.process_subs, || {
                            external::execute_external_background(
                                &expanded_program,
                                expanded_args,
                                redirects,
                                state,
                            )
                        });
                    match started {
                        // The job holds its own copy of each pipe end, and may
                        // open a FIFO later: the job table closes the shell's
                        // copies and reaps the children when it reaps the job.
                        Ok(job_id) => state
                            .jobs
                            .attach_process_subs(job_id, expansion.process_subs),
                        // No job: nothing will use the substitutions.
                        Err(e) => {
                            eprintln!("{}: {}", expanded_program, e);
                            expansion.finish(&mut state.jobs);
                        }
                    }

                    Ok(ExecutionResult::Success)
                } else {
                    // Foreground execution. The program inherits the pipe
                    // ends of its substitutions.
                    let exit_code =
                        crate::process_sub::while_inherited(&expansion.process_subs, || {
                            if redirects.is_empty() {
                                // No redirections - use simple path
                                external::execute_external(&expanded_program, expanded_args)
                            } else {
                                // Has redirections - use redirection-aware execution
                                external::execute_external_with_redirects(
                                    &expanded_program,
                                    expanded_args,
                                    redirects,
                                    state,
                                )
                            }
                        })
                        .unwrap_or_else(|e| {
                            eprintln!("{}: {}", expanded_program, e);
                            127
                        });

                    expansion.finish(&mut state.jobs);

                    Ok(ExecutionResult::ExternalCommand { exit_code })
                }
            }

            // Pipeline commands (not reversible by default, but redirections are)
            Command::Pipeline {
                stages,
                redirects,
                background,
            } => {
                if *background && !stages.is_empty() {
                    return Err(anyhow::anyhow!(
                        "Background pipelines are not supported yet; refusing to run them in the foreground"
                    ));
                }

                // Expand every stage before any stage runs, so a failed
                // expansion runs no part of the pipeline.
                let mut expanded_stages: Vec<(String, Vec<std::ffi::OsString>)> = Vec::new();
                let mut process_subs = Vec::new();
                for (program, args) in stages {
                    let expanded_program = crate::parser::expand_with_command_sub(program, state)?;
                    match crate::word::expand_words(args, state, crate::word::ProcessSubs::Allow) {
                        Ok(expansion) => {
                            expanded_stages.push((expanded_program, expansion.fields));
                            process_subs.extend(expansion.process_subs);
                        }
                        Err(e) => {
                            eprintln!("vsh: {}: {}", expanded_program, e);
                            return Ok(ExecutionResult::ExternalCommand { exit_code: 1 });
                        }
                    }
                }

                // Every stage inherits the pipe ends of the substitutions.
                let exit_code = crate::process_sub::while_inherited(&process_subs, || {
                    external::execute_pipeline(&expanded_stages, redirects, state)
                })
                .unwrap_or_else(|e| {
                    eprintln!("Pipeline error: {}", e);
                    127
                });

                state.jobs.finish_process_subs(process_subs);

                Ok(ExecutionResult::ExternalCommand { exit_code })
            }

            // Variable assignment (tracked for undo/redo)
            Command::Assignment { name, value } => {
                // Expand variables and command substitutions in the value
                let expanded_value = crate::parser::expand_with_command_sub(value, state)?;
                state.set_variable_tracked(name, expanded_value);
                Ok(ExecutionResult::Success)
            }

            // Array assignment
            Command::ArrayAssignment { name, elements } => {
                // Expand variables in each element
                let expanded_elements: Vec<String> = elements
                    .iter()
                    .map(|elem| crate::parser::expand_variables(elem, state))
                    .collect();
                state.set_array(name, expanded_elements);
                Ok(ExecutionResult::Success)
            }

            // Array element assignment
            Command::ArrayElementAssignment { name, index, value } => {
                // Expand variables in the value
                let expanded_value = crate::parser::expand_variables(value, state);
                state.set_array_element(name, *index, expanded_value);
                Ok(ExecutionResult::Success)
            }

            // Array append
            Command::ArrayAppend { name, elements } => {
                // Expand variables in each element
                let expanded_elements: Vec<String> = elements
                    .iter()
                    .map(|elem| crate::parser::expand_variables(elem, state))
                    .collect();
                state.append_to_array(name, expanded_elements);
                Ok(ExecutionResult::Success)
            }

            // Export command
            Command::Export { name, value } => {
                if let Some(val) = value {
                    // export VAR=value
                    // Expand variables and command substitutions in the value
                    let expanded_value = crate::parser::expand_with_command_sub(val, state)?;
                    state.set_variable(name, expanded_value);
                    state.export_variable(name);
                } else {
                    // export VAR (export existing variable)
                    if state.get_variable(name).is_some() {
                        state.export_variable(name);
                    } else {
                        anyhow::bail!("export: {}: variable not set", name);
                    }
                }
                Ok(ExecutionResult::Success)
            }

            // Job control
            Command::Jobs { long } => {
                commands::jobs(state, *long)?;
                Ok(ExecutionResult::Success)
            }

            Command::Fg { job_spec } => {
                commands::fg(state, job_spec.as_deref())?;
                Ok(ExecutionResult::Success)
            }

            Command::Bg { job_spec } => {
                commands::bg(state, job_spec.as_deref())?;
                Ok(ExecutionResult::Success)
            }

            Command::Kill { signal, job_spec } => {
                commands::kill_job(state, signal.as_deref(), job_spec)?;
                Ok(ExecutionResult::Success)
            }

            // Shell builtins
            Command::Echo {
                args,
                no_newline,
                interpret_escapes,
                redirects,
            } => {
                let expansion =
                    match crate::word::expand_words(args, state, crate::word::ProcessSubs::Allow) {
                        Ok(expansion) => expansion,
                        Err(e) => {
                            eprintln!("vsh: echo: {}", e);
                            return Ok(ExecutionResult::ExternalCommand { exit_code: 1 });
                        }
                    };
                let expanded_args = &expansion.lossy_fields();

                let output = if *interpret_escapes {
                    expanded_args
                        .join(" ")
                        .replace("\\n", "\n")
                        .replace("\\t", "\t")
                        .replace("\\\\", "\\")
                        .replace("\\a", "\x07")
                        .replace("\\b", "\x08")
                } else {
                    expanded_args.join(" ")
                };

                if redirects.is_empty() {
                    if *no_newline {
                        print!("{}", output);
                        std::io::Write::flush(&mut std::io::stdout()).ok();
                    } else {
                        println!("{}", output);
                    }
                } else {
                    let full_output = if *no_newline {
                        output
                    } else {
                        format!("{}\n", output)
                    };
                    redirection::capture_and_redirect(redirects, state, |_s| {
                        print!("{}", full_output);
                        Ok(())
                    })?;
                }
                expansion.finish(&mut state.jobs);
                Ok(ExecutionResult::Success)
            }

            Command::True => Ok(ExecutionResult::ExternalCommand { exit_code: 0 }),

            Command::False => Ok(ExecutionResult::ExternalCommand { exit_code: 1 }),

            Command::Read {
                var_names,
                prompt,
                redirects: _,
            } => {
                if let Some(p) = prompt {
                    let expanded_prompt = crate::parser::expand_variables(p, state);
                    eprint!("{}", expanded_prompt);
                    std::io::Write::flush(&mut std::io::stderr()).ok();
                }

                let mut input = String::new();
                match std::io::stdin().read_line(&mut input) {
                    Ok(0) => {
                        // EOF
                        Ok(ExecutionResult::ExternalCommand { exit_code: 1 })
                    }
                    Ok(_) => {
                        let value = input.trim_end_matches('\n').trim_end_matches('\r');

                        // POSIX §2.21: split by IFS, assign fields to vars.
                        // The last variable gets the remainder (including
                        // any fields beyond the variable count).
                        let ifs = state
                            .get_variable("IFS")
                            .map(|s| s.to_string())
                            .unwrap_or_else(|| crate::posix_builtins::DEFAULT_IFS.to_string());

                        let fields = crate::posix_builtins::ifs_split(value, &ifs);

                        for (i, var_name) in var_names.iter().enumerate() {
                            let expanded_var = crate::parser::expand_variables(var_name, state);
                            if i == var_names.len() - 1 {
                                // Last variable gets the remainder.
                                // Rejoin un-consumed fields with a single
                                // space (POSIX behaviour).
                                let remainder = if i < fields.len() {
                                    fields[i..].join(" ")
                                } else {
                                    String::new()
                                };
                                state.set_variable(expanded_var, remainder);
                            } else {
                                let field = fields.get(i).cloned().unwrap_or_default();
                                state.set_variable(expanded_var, field);
                            }
                        }

                        Ok(ExecutionResult::Success)
                    }
                    Err(e) => Err(anyhow::anyhow!("read: {}", e)),
                }
            }

            Command::Source { file } => {
                let expanded_file = crate::parser::expand_variables(file, state);
                // For absolute paths, use directly; for relative, resolve against root
                let path = if expanded_file.starts_with('/') {
                    std::path::PathBuf::from(&expanded_file)
                } else {
                    state.resolve_path(&expanded_file)
                };

                let content = crate::fs_pure::read_to_string(&path)
                    .map_err(|e| anyhow::anyhow!("source: {}: {}", path.display(), e))?;

                // Strip whole-line comments first, then feed the entire
                // content to the statement splitter so multi-line `if/fi`,
                // `for/done`, etc. stay together.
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

                let mut last_result = ExecutionResult::Success;
                for segment in crate::parser::split_on_statement_separators(&stripped) {
                    let segment = segment.trim();
                    if segment.is_empty() || segment.starts_with('#') {
                        continue;
                    }
                    let cmd = crate::parser::parse_command(segment)?;
                    last_result = cmd.execute(state)?;
                    // Propagate Exit (shell-wide) and Return (function-scope).
                    // A `return` inside a sourced file that was itself sourced
                    // from a function must break out all the way to
                    // `execute_function_call`.
                    if matches!(
                        last_result,
                        ExecutionResult::Exit | ExecutionResult::Return { .. }
                    ) {
                        return Ok(last_result);
                    }
                }
                Ok(last_result)
            }

            Command::Set { args } => {
                if args.is_empty() {
                    // Display all variables
                    for (name, value) in state.get_all_variables() {
                        println!("{}={}", name, value);
                    }
                } else if args[0] == "--" {
                    // Set positional parameters: set -- arg1 arg2 ...
                    let params: Vec<String> = args[1..].to_vec();
                    state.set_positional_params(params);
                } else if args[0].starts_with('-') || args[0].starts_with('+') {
                    // Shell options. `-e` is honoured; `-x` and `-u` are only
                    // recorded.
                    for arg in args {
                        let enable = arg.starts_with('-');
                        for ch in arg[1..].chars() {
                            match ch {
                                'e' => state.errexit = enable,
                                'x' => state.set_variable(
                                    "SHOPT_X".to_string(),
                                    if enable { "1" } else { "0" }.to_string(),
                                ),
                                'u' => state.set_variable(
                                    "SHOPT_U".to_string(),
                                    if enable { "1" } else { "0" }.to_string(),
                                ),
                                _ => {}
                            }
                        }
                    }
                } else {
                    // Set positional params
                    state.set_positional_params(args.clone());
                }
                Ok(ExecutionResult::Success)
            }

            Command::Unset { name } => {
                let expanded_name = crate::parser::expand_variables(name, state);
                if let Some(func_name) = expanded_name.strip_prefix("-f ") {
                    // unset -f: remove a function
                    if !state.functions.unset(func_name) {
                        eprintln!("unset: {}: not a function", func_name);
                    }
                } else {
                    state.unset_variable_tracked(&expanded_name);
                }
                Ok(ExecutionResult::Success)
            }

            Command::Eval { args } => {
                if args.is_empty() {
                    return Ok(ExecutionResult::Success);
                }
                let expanded_args: Vec<String> = args
                    .iter()
                    .map(|a| crate::parser::expand_variables(a, state))
                    .collect();
                let combined = expanded_args.join(" ");
                match crate::parser::parse_command(&combined) {
                    Ok(cmd) => cmd.execute(state),
                    // A line that cannot be read is status 2, as in bash
                    // and dash.
                    Err(e) => {
                        eprintln!("vsh: eval: {e}");
                        Ok(ExecutionResult::ExternalCommand { exit_code: 2 })
                    }
                }
            }

            // Control structures
            Command::If {
                condition,
                then_body,
                elif_parts,
                else_body,
            } => {
                // Execute condition and get exit code. `set -e` does not
                // apply to it.
                let cond_result = as_condition(state, |s| condition.execute(s))?;
                let cond_exit = match cond_result {
                    ExecutionResult::Success => 0,
                    ExecutionResult::Exit => return Ok(ExecutionResult::Exit),
                    ExecutionResult::Return { .. } => return Ok(cond_result),
                    ExecutionResult::ExternalCommand { exit_code } => exit_code,
                };
                // What follows the condition sees its status as `$?`.
                state.last_exit_code = cond_exit;

                if cond_exit == 0 {
                    // Condition succeeded — execute then body
                    return execute_block(then_body, state);
                }

                // Try elif parts
                for (elif_cond, elif_body) in elif_parts {
                    let elif_result = as_condition(state, |s| elif_cond.execute(s))?;
                    let elif_exit = match elif_result {
                        ExecutionResult::Success => 0,
                        ExecutionResult::Exit => return Ok(ExecutionResult::Exit),
                        ExecutionResult::Return { .. } => return Ok(elif_result),
                        ExecutionResult::ExternalCommand { exit_code } => exit_code,
                    };
                    state.last_exit_code = elif_exit;

                    if elif_exit == 0 {
                        return execute_block(elif_body, state);
                    }
                }

                // Execute else body if present
                if let Some(ref else_cmds) = else_body {
                    return execute_block(else_cmds, state);
                }

                // No branch ran: the status is 0 (POSIX 2.9.4.4). It was 1,
                // which `set -e` would take for a failure.
                Ok(ExecutionResult::ExternalCommand { exit_code: 0 })
            }

            Command::WhileLoop { condition, body } => {
                execute_loop(condition, body, state, LoopKind::While)
            }

            Command::UntilLoop { condition, body } => {
                execute_loop(condition, body, state, LoopKind::Until)
            }

            Command::ForLoop { var, words, body } => {
                let mut last_result = ExecutionResult::Success;

                // POSIX §2.6.5: expand each word, then apply IFS splitting
                // to produce the actual iteration list.
                let ifs = state
                    .get_variable("IFS")
                    .map(|s| s.to_string())
                    .unwrap_or_else(|| crate::posix_builtins::DEFAULT_IFS.to_string());

                let expanded_words: Vec<String> = words
                    .iter()
                    .flat_map(|word| {
                        let expanded = crate::parser::expand_variables(word, state);
                        crate::posix_builtins::ifs_split(&expanded, &ifs)
                    })
                    .collect();

                for word in &expanded_words {
                    // Set loop variable
                    state.set_variable(var.clone(), word.clone());

                    // Execute body
                    last_result = execute_block(body, state)?;
                    if matches!(
                        last_result,
                        ExecutionResult::Exit | ExecutionResult::Return { .. }
                    ) {
                        return Ok(last_result);
                    }

                    // Check for SIGINT
                    if crate::signals::is_interrupt_requested() {
                        crate::signals::clear_interrupt();
                        break;
                    }
                }

                Ok(last_result)
            }

            Command::CaseStatement { word, arms } => {
                let expanded_word = crate::parser::expand_variables(word, state);

                for arm in arms {
                    for pattern in &arm.patterns {
                        let expanded_pattern = crate::parser::expand_variables(pattern, state);
                        if case_pattern_matches(&expanded_word, &expanded_pattern) {
                            return execute_block(&arm.body, state);
                        }
                    }
                }

                // No pattern matched
                Ok(ExecutionResult::ExternalCommand { exit_code: 0 })
            }

            // Logical operators (short-circuit evaluation)
            Command::LogicalOp {
                operator,
                left,
                right,
            } => {
                use crate::parser::LogicalOperator;

                // Execute left command. `set -e` does not apply to it, only
                // to the command that ends the list.
                let left_result = as_condition(state, |s| left.execute(s))?;

                // Get exit code from left command
                let left_exit_code = match left_result {
                    ExecutionResult::Success => 0,
                    ExecutionResult::Exit => return Ok(ExecutionResult::Exit),
                    ExecutionResult::Return { .. } => return Ok(left_result),
                    ExecutionResult::ExternalCommand { exit_code } => exit_code,
                };
                // The right side sees the status of the left as `$?`:
                // `false || echo $?` prints 1. It printed the status of
                // whatever had run before the list.
                state.last_exit_code = left_exit_code;

                // Short-circuit evaluation based on operator
                match operator {
                    LogicalOperator::And => {
                        // && : execute right only if left succeeded (exit code 0)
                        if left_exit_code == 0 {
                            right.execute(state)
                        } else {
                            Ok(ExecutionResult::ExternalCommand {
                                exit_code: left_exit_code,
                            })
                        }
                    }
                    LogicalOperator::Or => {
                        // || : execute right only if left failed (exit code != 0)
                        if left_exit_code != 0 {
                            right.execute(state)
                        } else {
                            Ok(ExecutionResult::ExternalCommand {
                                exit_code: left_exit_code,
                            })
                        }
                    }
                }
            }

            // Wow-factor features
            Command::Explain { inner } => {
                commands::explain_command(inner, state)?;
                Ok(ExecutionResult::Success)
            }
            Command::Checkpoint { name } => {
                commands::checkpoint(state, name)?;
                Ok(ExecutionResult::Success)
            }
            Command::Restore { name } => {
                commands::restore(state, name)?;
                Ok(ExecutionResult::Success)
            }
            Command::Checkpoints => {
                commands::list_checkpoints(state)?;
                Ok(ExecutionResult::Success)
            }
            Command::Diff { target_op } => {
                commands::diff_state(state, *target_op)?;
                Ok(ExecutionResult::Success)
            }
            Command::Replay { start, end } => {
                commands::replay(state, *start, *end)?;
                Ok(ExecutionResult::Success)
            }

            // Shell function definition
            Command::FunctionDef {
                name,
                body,
                raw_body,
            } => {
                use crate::functions::{FunctionDef as FuncDef, SourceLocation};
                let def = FuncDef {
                    name: name.clone(),
                    body: body.clone(),
                    raw_body: raw_body.clone(),
                    source_location: SourceLocation {
                        source: "stdin".to_string(),
                        line: 0,
                    },
                };
                state.functions.define(def);
                Ok(ExecutionResult::Success)
            }

            // Return from function
            Command::Return { code } => {
                if state.functions.call_depth() == 0 {
                    // Status 2, as bash gives.
                    eprintln!("vsh: return: can only return from a function");
                    return Ok(ExecutionResult::ExternalCommand { exit_code: 2 });
                }
                let exit_code = code.unwrap_or(state.last_exit_code);
                state.last_exit_code = exit_code;
                // Emit the sentinel Return variant so enclosing control
                // structures short-circuit up to the function boundary.
                Ok(ExecutionResult::Return { exit_code })
            }

            // Local variable declaration
            Command::Local { assignments } => {
                if state.functions.call_depth() == 0 {
                    anyhow::bail!("local: can only be used in a function");
                }
                for (name, value) in assignments {
                    let expanded_name = crate::parser::expand_variables(name, state);
                    let prev_value = state.get_variable(&expanded_name).map(|s| s.to_string());
                    state.functions.declare_local(&expanded_name, prev_value);
                    if let Some(val) = value {
                        let expanded_val = crate::parser::expand_variables(val, state);
                        state.set_variable(expanded_name, expanded_val);
                    }
                    // If no value, the variable is declared local but keeps current value
                    // (or empty string if unset, per POSIX)
                }
                Ok(ExecutionResult::Success)
            }

            // Trap builtin
            Command::Trap { action, signals } => {
                use crate::posix_builtins::TrapSignal;
                if action.is_none() && signals.is_empty() {
                    // List all traps
                    for (sig, action) in state.traps.list() {
                        println!("trap -- '{}' {}", action, sig.name());
                    }
                } else if let Some(action) = action {
                    for sig_name in signals {
                        let expanded = crate::parser::expand_variables(sig_name, state);
                        if let Some(sig) = TrapSignal::from_str(&expanded) {
                            state.traps.set(sig, action);
                        } else {
                            eprintln!("trap: {}: invalid signal specification", expanded);
                        }
                    }
                }
                Ok(ExecutionResult::Success)
            }

            // Alias builtin
            Command::Alias { definitions } => {
                if definitions.is_empty() {
                    // List all aliases
                    for (name, value) in state.aliases.list() {
                        println!("alias {}='{}'", name, value);
                    }
                } else {
                    for (name, value) in definitions {
                        let expanded_value = crate::parser::expand_variables(value, state);
                        state.aliases.set(name, &expanded_value);
                    }
                }
                Ok(ExecutionResult::Success)
            }

            // Unalias builtin
            Command::Unalias { names, all } => {
                if *all {
                    // unalias -a: remove all aliases (create a new empty table)
                    state.aliases = crate::posix_builtins::AliasTable::new();
                } else {
                    for name in names {
                        if !state.aliases.unset(name) {
                            eprintln!("unalias: {}: not found", name);
                        }
                    }
                }
                Ok(ExecutionResult::Success)
            }
        }
    }

    /// The commands that hold other commands. Their status is that of a
    /// command inside them, which `set -e` has already seen, or of a
    /// condition, which `set -e` does not apply to.
    fn is_compound(&self) -> bool {
        matches!(
            self,
            Command::If { .. }
                | Command::WhileLoop { .. }
                | Command::UntilLoop { .. }
                | Command::ForLoop { .. }
                | Command::CaseStatement { .. }
                | Command::LogicalOp { .. }
                | Command::Source { .. }
                | Command::Eval { .. }
        )
    }
}

impl ExecutableCommand for Command {
    /// Every command is a boundary. A command that fails prints what went
    /// wrong and fails with status 1; whatever ran it goes on, as in a POSIX
    /// shell: the next line of a script or a function, the next turn of a
    /// loop, the other side of `||`. It used to be an error that unwound
    /// through every enclosing command, so `mkdir x || echo no` never ran
    /// `echo no`, and a script ended at the first built-in that failed.
    ///
    /// With `set -e`, a simple command that fails ends the shell, outside
    /// the contexts listed at [`ShellState::errexit_suppressed`].
    ///
    /// This never returns `Err`. The type stays a `Result` for the callers.
    fn execute(&self, state: &mut ShellState) -> Result<ExecutionResult> {
        // Safe point: collect the background jobs that have ended, and
        // release their process substitutions, before the next command runs.
        state.reap_jobs();
        let result = match self.run(state) {
            Ok(result) => result,
            Err(e) => {
                eprintln!("vsh: {e}");
                state.last_exit_code = 1;
                ExecutionResult::ExternalCommand { exit_code: 1 }
            }
        };
        if let ExecutionResult::ExternalCommand { exit_code } = result {
            if exit_code != 0
                && state.errexit
                && state.errexit_suppressed == 0
                && !self.is_compound()
            {
                state.last_exit_code = exit_code;
                return Ok(ExecutionResult::Exit);
            }
        }
        Ok(result)
    }

    fn is_reversible(&self) -> bool {
        matches!(
            self,
            Command::Mkdir { .. }
                | Command::Rmdir { .. }
                | Command::Touch { .. }
                | Command::Rm { .. }
                | Command::Cp { .. }
                | Command::Mv { .. }
                | Command::Ln { .. }
                | Command::Chmod { .. }
                | Command::Chown { .. }
        )
    }

    fn proof_reference(&self) -> Option<ProofReference> {
        use crate::proof_refs::{
            CHMOD_REVERSIBLE, CHOWN_REVERSIBLE, COPY_FILE_REVERSIBLE, CREATE_DELETE_REVERSIBLE,
            MKDIR_RMDIR_REVERSIBLE, MOVE_REVERSIBLE, OBLITERATE_IRREVERSIBLE,
            SYMLINK_UNLINK_REVERSIBLE,
        };

        match self {
            Command::Mkdir { .. } | Command::Rmdir { .. } => Some(MKDIR_RMDIR_REVERSIBLE),
            Command::Touch { .. } | Command::Rm { .. } => Some(CREATE_DELETE_REVERSIBLE),
            Command::Cp { .. } => Some(COPY_FILE_REVERSIBLE),
            Command::Mv { .. } => Some(MOVE_REVERSIBLE),
            Command::Ln { .. } => Some(SYMLINK_UNLINK_REVERSIBLE),
            Command::Chmod { .. } => Some(CHMOD_REVERSIBLE),
            Command::Chown { .. } => Some(CHOWN_REVERSIBLE),
            // RMO: irreversible by design — the proof is of information loss.
            Command::Obliterate { .. } => Some(OBLITERATE_IRREVERSIBLE),
            _ => None,
        }
    }

    fn description(&self) -> String {
        match self {
            Command::Mkdir { path, .. } => format!("mkdir {}", path),
            Command::Rmdir { path, .. } => format!("rmdir {}", path),
            Command::Touch { path, .. } => format!("touch {}", path),
            Command::Rm { path, .. } => format!("rm {}", path),
            Command::Obliterate { path, force, .. } => {
                if *force {
                    format!("obliterate --force {}", path)
                } else {
                    format!("obliterate {}", path)
                }
            }
            Command::Cp { src, dst, .. } => format!("cp {} {}", src, dst),
            Command::Mv { src, dst, .. } => format!("mv {} {}", src, dst),
            Command::Ln { target, link, .. } => format!("ln -s {} {}", target, link),
            Command::Chmod { mode, path, .. } => format!("chmod {} {}", mode, path),
            Command::Chown { owner, path, .. } => format!("chown {} {}", owner, path),
            Command::Undo { count } => format!("undo {}", count),
            Command::Redo { count } => format!("redo {}", count),
            Command::History { count, show_proofs } => {
                if *show_proofs {
                    format!("history {} --proofs", count)
                } else {
                    format!("history {}", count)
                }
            }
            Command::Exit { .. } => "exit".to_string(),
            Command::Quit => "quit".to_string(),
            Command::Begin { name } => format!("begin {}", name),
            Command::Commit => "commit".to_string(),
            Command::Rollback => "rollback".to_string(),
            Command::Graph => "graph".to_string(),
            Command::Proofs => "proofs".to_string(),
            Command::Help { .. } => "help".to_string(),
            Command::Refused { .. } => "(refused)".to_string(),
            Command::Ls { path, .. } => {
                if let Some(p) = path {
                    format!("ls {}", p)
                } else {
                    "ls".to_string()
                }
            }
            Command::Pwd { .. } => "pwd".to_string(),
            Command::Cd { path } => {
                if let Some(p) = path {
                    format!("cd {}", p)
                } else {
                    "cd".to_string()
                }
            }
            Command::Test { args, .. } => {
                if args.is_empty() {
                    "test".to_string()
                } else {
                    format!("test {}", args.join(" "))
                }
            }
            Command::Bracket { args, .. } => {
                if args.is_empty() {
                    "[ ]".to_string()
                } else {
                    format!("[ {} ]", args.join(" "))
                }
            }
            Command::ExtendedTest { args, .. } => {
                if args.is_empty() {
                    "[[ ]]".to_string()
                } else {
                    format!("[[ {} ]]", args.join(" "))
                }
            }
            Command::External { program, args, .. } => {
                if args.is_empty() {
                    program.clone()
                } else {
                    format!("{} {}", program, join_words(args))
                }
            }
            Command::Pipeline { stages, .. } => {
                let stage_desc: Vec<_> = stages
                    .iter()
                    .map(|(prog, args)| {
                        if args.is_empty() {
                            prog.clone()
                        } else {
                            format!("{} {}", prog, join_words(args))
                        }
                    })
                    .collect();
                stage_desc.join(" | ")
            }

            Command::Assignment { name, value } => {
                format!("{}={}", name, value)
            }

            Command::ArrayAssignment { name, elements } => {
                format!("{}=({})", name, elements.join(" "))
            }

            Command::ArrayElementAssignment { name, index, value } => {
                format!("{}[{}]={}", name, index, value)
            }

            Command::ArrayAppend { name, elements } => {
                format!("{}+=({})", name, elements.join(" "))
            }

            Command::Export { name, value } => {
                if let Some(val) = value {
                    format!("export {}={}", name, val)
                } else {
                    format!("export {}", name)
                }
            }

            Command::Jobs { long } => {
                if *long {
                    "jobs -l".to_string()
                } else {
                    "jobs".to_string()
                }
            }

            Command::Fg { job_spec } => {
                if let Some(spec) = job_spec {
                    format!("fg {}", spec)
                } else {
                    "fg".to_string()
                }
            }

            Command::Bg { job_spec } => {
                if let Some(spec) = job_spec {
                    format!("bg {}", spec)
                } else {
                    "bg".to_string()
                }
            }

            Command::Kill { signal, job_spec } => {
                if let Some(sig) = signal {
                    format!("kill {} {}", sig, job_spec)
                } else {
                    format!("kill {}", job_spec)
                }
            }

            Command::LogicalOp {
                operator,
                left,
                right,
            } => {
                use crate::parser::LogicalOperator;
                let op_str = match operator {
                    LogicalOperator::And => "&&",
                    LogicalOperator::Or => "||",
                };
                format!("{} {} {}", left.description(), op_str, right.description())
            }

            Command::Echo { args, .. } => format!("echo {}", join_words(args)),
            Command::True => "true".to_string(),
            Command::False => "false".to_string(),
            Command::Read { var_names, .. } => format!("read {}", var_names.join(" ")),
            Command::Source { file } => format!("source {}", file),
            Command::Set { args } => format!("set {}", args.join(" ")),
            Command::Unset { name } => format!("unset {}", name),
            Command::Eval { args } => format!("eval {}", args.join(" ")),

            Command::If { condition, .. } => {
                format!("if {} then ...", condition.description())
            }

            Command::WhileLoop { condition, .. } => {
                format!("while {} do ...", condition.description())
            }

            Command::UntilLoop { condition, .. } => {
                format!("until {} do ...", condition.description())
            }

            Command::ForLoop { var, words, .. } => {
                format!("for {} in {} do ...", var, words.join(" "))
            }

            Command::CaseStatement { word, .. } => {
                format!("case {} in ...", word)
            }

            Command::FunctionDef { name, .. } => format!("{}() {{ ... }}", name),
            Command::Return { code } => match code {
                Some(c) => format!("return {}", c),
                None => "return".to_string(),
            },
            Command::Local { assignments } => {
                let vars: Vec<String> = assignments
                    .iter()
                    .map(|(n, v)| match v {
                        Some(val) => format!("{}={}", n, val),
                        None => n.clone(),
                    })
                    .collect();
                format!("local {}", vars.join(" "))
            }
            Command::Trap { action, signals } => match action {
                Some(a) => format!("trap '{}' {}", a, signals.join(" ")),
                None => "trap".to_string(),
            },
            Command::Alias { definitions } => {
                if definitions.is_empty() {
                    "alias".to_string()
                } else {
                    let defs: Vec<String> = definitions
                        .iter()
                        .map(|(n, v)| format!("{}='{}'", n, v))
                        .collect();
                    format!("alias {}", defs.join(" "))
                }
            }
            Command::Unalias { names, all } => {
                if *all {
                    "unalias -a".to_string()
                } else {
                    format!("unalias {}", names.join(" "))
                }
            }
            Command::Explain { inner } => format!("explain {}", inner.description()),
            Command::Checkpoint { name } => format!("checkpoint {}", name),
            Command::Restore { name } => format!("restore {}", name),
            Command::Checkpoints => "checkpoints".to_string(),
            Command::Diff { target_op } => format!("diff {}", target_op),
            Command::Replay { start, end } => format!("replay {}..{}", start, end),
        }
    }
}

/// What a built-in returns when it has refused its operands: it has done
/// nothing, and it fails with status 1. This is a result like any other
/// failed command's, so whatever ran the command goes on: a script, a
/// function body, a loop, or a person at the prompt.
const REFUSED: ExecutionResult = ExecutionResult::ExternalCommand { exit_code: 1 };

/// Expand a built-in's operand. If the expansion made it read as an option,
/// say so and return `None`; the caller then returns [`REFUSED`].
///
/// The parser has already refused the options a built-in does not handle,
/// but it sees the words as written. An operand written `$opt` passes it and
/// can still expand to `-p`. A program given that word would take it for an
/// option, so the built-in refuses it too, and does nothing, where it used
/// to make a directory named `-p`.
///
/// A word that already read as an option when it was written can only have
/// come after `--`, which makes it an operand, so it is let through. A word
/// after `--` that becomes one only by expansion (`mkdir -- "$name"`) is
/// still refused: the parser does not hand on where `--` stood. The message
/// says how to name such a file.
fn expand_operand(name: &str, raw: &str, state: &ShellState) -> Option<String> {
    let expanded = crate::parser::expand_variables(raw, state);
    if crate::parser::reads_as_option(&expanded) && !crate::parser::reads_as_option(raw) {
        eprintln!(
            "vsh: {name}: '{raw}' expands to '{expanded}', which reads as an option the \
             built-in {name} does not handle; nothing was done (write ./{expanded} to name a file)"
        );
        return None;
    }
    Some(expanded)
}

/// Execute a shell function call with arguments.
///
/// Steps:
/// 1. Save current positional parameters
/// 2. Set new positional parameters from function arguments
/// 3. Push a function frame for local variable scoping
/// 4. Run the body ([`run_function_body`])
/// 5. Pop the frame: restore positional parameters and local variables
///
/// Step 5 runs however the body ended: at its last command, at `return` or
/// `exit`, or at a command that returned an error. The error still goes to
/// the caller; the frame does not go with it.
fn execute_function_call(
    func_def: &crate::functions::FunctionDef,
    args: &[String],
    state: &mut ShellState,
) -> Result<ExecutionResult> {
    // Save current positional parameters
    let saved_params = state.positional_params.clone();

    // Set new positional parameters from function arguments
    state.set_positional_params(args.to_vec());

    // Push a function frame
    state.functions.push_frame(saved_params.clone());

    // Run the body. There is no `?` on this call, and there must not be one:
    // the frame is popped before the result goes back, whichever it is. An
    // error that left with the frame still pushed would leave the caller
    // with the function's local variables and positional parameters, and
    // with a call depth that lets `local` and `return` run outside any
    // function.
    let result = run_function_body(func_def, state);

    // Pop function frame and restore local variables
    if let Some(frame) = state.functions.pop_frame() {
        // Restore positional parameters
        state.set_positional_params(frame.saved_params);

        // Restore local variables to their previous values
        for (var_name, prev_value) in &frame.saved_vars {
            match prev_value {
                Some(val) => state.set_variable(var_name.clone(), val.clone()),
                None => {
                    state.unset_variable(var_name);
                }
            }
        }
    }

    result
}

/// Run the body of a shell function, inside the frame that
/// [`execute_function_call`] pushed and will pop.
///
/// 1. Parse the raw function body, splitting on semicolons/newlines with
///    control-structure awareness (so `if/fi`, `for/done`, `while/done`,
///    and `case/esac` work inside a function body)
/// 2. Execute each segment; stop early on `return` / `exit`
///
/// This is a function of its own so that every way out of the body, the `?`
/// below included, comes back to one place in the caller.
fn run_function_body(
    func_def: &crate::functions::FunctionDef,
    state: &mut ShellState,
) -> Result<ExecutionResult> {
    // Execute function body. We prefer the raw body string (which preserves
    // control-structure integrity) and fall back to the pre-split segments
    // for older in-memory definitions.
    let segments: Vec<String> = if !func_def.raw_body.is_empty() {
        // Treat each line as a script line, then split that line on top-level
        // semicolons (inside quotes / control structures those are preserved).
        func_def
            .raw_body
            .lines()
            .flat_map(|line| {
                crate::parser::split_on_semicolons(line)
                    .into_iter()
                    .map(|s| s.to_string())
                    .collect::<Vec<_>>()
            })
            .collect()
    } else {
        func_def.body.clone()
    };

    let mut last_result = ExecutionResult::Success;
    for cmd_str in &segments {
        let cmd_str = cmd_str.trim();
        if cmd_str.is_empty() || cmd_str.starts_with('#') {
            continue;
        }

        match crate::parser::parse_command(cmd_str) {
            Ok(cmd) => {
                last_result = cmd.execute(state)?;
                match &last_result {
                    ExecutionResult::Exit => break,
                    // `return` (possibly from deep inside nested control
                    // structures) — stop executing the body and convert the
                    // sentinel into a regular exit-code result so the caller
                    // sees `fn() returned N`, not the internal Return marker.
                    ExecutionResult::Return { exit_code } => {
                        let code = *exit_code;
                        state.last_exit_code = code;
                        last_result = ExecutionResult::ExternalCommand { exit_code: code };
                        break;
                    }
                    ExecutionResult::ExternalCommand { exit_code } => {
                        state.last_exit_code = *exit_code;
                    }
                    ExecutionResult::Success => {
                        state.last_exit_code = 0;
                    }
                }
            }
            Err(e) => {
                eprintln!("{}: {}", func_def.name, e);
                state.last_exit_code = 1;
                // The function's own status too: a body whose last line
                // could not be read returned the result of the line before
                // it, so the call counted as a success.
                last_result = ExecutionResult::ExternalCommand { exit_code: 1 };
            }
        }
    }

    Ok(last_result)
}

/// Run `f` where `set -e` does not apply: a condition, or a command of an
/// `&&` or `||` list that is not the last. The context closes on every way
/// out of `f`.
fn as_condition(
    state: &mut ShellState,
    f: impl FnOnce(&mut ShellState) -> Result<ExecutionResult>,
) -> Result<ExecutionResult> {
    state.errexit_suppressed += 1;
    let result = f(state);
    state.errexit_suppressed -= 1;
    result
}

/// Execute a block of commands in sequence, returning the result of the last command.
///
/// Short-circuits on `Exit` (shell-wide) and `Return` (function-scope) so the
/// signal propagates up through nested control structures.
fn execute_block(commands: &[Command], state: &mut ShellState) -> Result<ExecutionResult> {
    let mut last_result = ExecutionResult::Success;
    for cmd in commands {
        last_result = cmd.execute(state)?;
        match &last_result {
            ExecutionResult::Exit => return Ok(ExecutionResult::Exit),
            ExecutionResult::Return { exit_code } => {
                state.last_exit_code = *exit_code;
                return Ok(last_result);
            }
            ExecutionResult::ExternalCommand { exit_code } => {
                state.last_exit_code = *exit_code;
            }
            ExecutionResult::Success => {
                state.last_exit_code = 0;
            }
        }
    }
    Ok(last_result)
}

#[derive(Clone, Copy)]
enum LoopKind {
    While,
    Until,
}

/// Execute `while` and `until` without erasing their opposite condition
/// semantics in the parser representation.
fn execute_loop(
    condition: &Command,
    body: &[Command],
    state: &mut ShellState,
    kind: LoopKind,
) -> Result<ExecutionResult> {
    let mut last_result = ExecutionResult::Success;
    let max_iterations = 100_000;
    let mut iterations = 0;
    let label = match kind {
        LoopKind::While => "while",
        LoopKind::Until => "until",
    };

    loop {
        if iterations >= max_iterations {
            return Err(anyhow::anyhow!(
                "{}: exceeded {} iterations (safety limit)",
                label,
                max_iterations
            ));
        }
        iterations += 1;

        let cond_result = as_condition(state, |s| condition.execute(s))?;
        let cond_exit = match cond_result {
            ExecutionResult::Success => 0,
            ExecutionResult::Exit => return Ok(ExecutionResult::Exit),
            ExecutionResult::Return { exit_code } => {
                return Ok(ExecutionResult::Return { exit_code });
            }
            ExecutionResult::ExternalCommand { exit_code } => exit_code,
        };
        state.last_exit_code = cond_exit;
        let should_continue = match kind {
            LoopKind::While => cond_exit == 0,
            LoopKind::Until => cond_exit != 0,
        };
        if !should_continue {
            break;
        }

        last_result = execute_block(body, state)?;
        if matches!(
            last_result,
            ExecutionResult::Exit | ExecutionResult::Return { .. }
        ) {
            return Ok(last_result);
        }

        if crate::signals::is_interrupt_requested() {
            crate::signals::clear_interrupt();
            break;
        }
    }

    Ok(last_result)
}

/// Words written back as source and separated by spaces.
fn join_words(words: &[crate::word::Word]) -> String {
    words
        .iter()
        .map(|w| w.to_string())
        .collect::<Vec<_>>()
        .join(" ")
}

/// Match a word against a case pattern (supports glob-style wildcards)
fn case_pattern_matches(word: &str, pattern: &str) -> bool {
    if pattern == "*" {
        return true; // Match-all
    }

    // Use glob-style matching
    // Simple implementation: * matches any sequence, ? matches one char
    glob_match(pattern, word)
}

/// Simple glob pattern matching for case statements
fn glob_match(pattern: &str, text: &str) -> bool {
    let _p = pattern.chars().peekable();
    let _t = text.chars().peekable();

    glob_match_inner(
        &pattern.chars().collect::<Vec<_>>(),
        &text.chars().collect::<Vec<_>>(),
        0,
        0,
    )
}

fn glob_match_inner(pattern: &[char], text: &[char], pi: usize, ti: usize) -> bool {
    if pi == pattern.len() && ti == text.len() {
        return true;
    }
    if pi == pattern.len() {
        return false;
    }

    match pattern[pi] {
        '*' => {
            // Try matching 0 or more characters
            for skip in 0..=(text.len() - ti) {
                if glob_match_inner(pattern, text, pi + 1, ti + skip) {
                    return true;
                }
            }
            false
        }
        '?' => {
            if ti < text.len() {
                glob_match_inner(pattern, text, pi + 1, ti + 1)
            } else {
                false
            }
        }
        ch => {
            if ti < text.len() && text[ti] == ch {
                glob_match_inner(pattern, text, pi + 1, ti + 1)
            } else {
                false
            }
        }
    }
}

/// Check for pending signal traps and fire them.
///
/// Call this from the REPL loop after each command completes. If SIGINT
/// was received and the user has set `trap '...' INT`, the trap handler
/// is executed. If no trap is set, the interrupt is silently cleared
/// (the current behaviour — just cancel the current line).
///
/// Returns `true` if an EXIT result was produced by the trap handler
/// (i.e. the shell should quit).
pub fn run_pending_traps(state: &mut ShellState) -> bool {
    use crate::posix_builtins::TrapSignal;

    if crate::signals::is_interrupt_requested() {
        crate::signals::clear_interrupt();

        if let Some(handler) = state.traps.get(TrapSignal::Int).map(|s| s.to_string()) {
            if let Ok(cmd) = crate::parser::parse_command(&handler) {
                if let Ok(result) = cmd.execute(state) {
                    if matches!(result, ExecutionResult::Exit) {
                        return true;
                    }
                }
            }
        }
    }

    false
}
