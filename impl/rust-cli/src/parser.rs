// SPDX-License-Identifier: MPL-2.0
// Copyright (c) Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
//! Command Parser
//!
//! Parses shell input into structured commands.
//! Distinguishes between built-in commands and external programs.
//! Supports I/O redirections (>, <, >>, 2>, etc.)

use anyhow::{anyhow, Context, Result};

use crate::redirection::Redirection;
use crate::word::{Quote, Word};

/// Quote type for a word or word part
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum QuoteType {
    /// No quotes
    None,
    /// Single quotes '...' - no expansion
    Single,
    /// Double quotes "..." - expansion allowed
    Double,
}

/// Type of process substitution
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProcessSubType {
    /// Input: <(cmd) - command output as readable file
    Input,
    /// Output: >(cmd) - command input as writable file
    Output,
}

/// Part of a word that may contain literals and variable references
#[derive(Debug, Clone, PartialEq)]
enum WordPart {
    /// Literal text (no expansion)
    Literal(String),
    /// Variable reference $VAR
    Variable(String),
    /// Braced variable reference ${VAR}
    BracedVariable(String),
    /// Command substitution $(cmd) or `cmd`
    CommandSub(String),
    /// Process substitution <(cmd) or >(cmd)
    ProcessSub(ProcessSubType, String),
}

/// Parameter expansion operations supported in ${VAR...} syntax
#[derive(Debug, Clone, PartialEq)]
enum ExpansionOp {
    /// Simple expansion: ${VAR}
    Simple,
    /// Use default value: ${VAR:-default} or ${VAR-default}
    Default {
        value: String,
        check_null: bool, // true for :-, false for -
    },
    /// Assign default value: ${VAR:=default} or ${VAR=default}
    AssignDefault { value: String, check_null: bool },
    /// Use alternative value: ${VAR:+value} or ${VAR+value}
    UseAlternative { value: String, check_null: bool },
    /// Error if unset: ${VAR:?message} or ${VAR?message}
    ErrorIfUnset {
        message: Option<String>,
        check_null: bool,
    },
    /// String length: ${#VAR}
    Length,
    /// Substring extraction: ${VAR:offset} or ${VAR:offset:length}
    Substring { offset: i32, length: Option<usize> },
}

/// Parsed parameter expansion from ${VAR...} syntax
#[derive(Debug, Clone, PartialEq)]
struct ParameterExpansion {
    var_name: String,
    operation: ExpansionOp,
}

/// Word with quote information for expansion
#[derive(Debug, Clone, PartialEq)]
struct QuotedWord {
    parts: Vec<WordPart>,
    quote_type: QuoteType,
    /// The same word with the quoting of each piece kept (see `crate::word`).
    typed: Word,
}

impl QuotedWord {
    fn new() -> Self {
        Self {
            parts: Vec::new(),
            quote_type: QuoteType::None,
            typed: Word::new(),
        }
    }

    fn is_empty(&self) -> bool {
        self.parts.is_empty()
    }

    fn push_literal(&mut self, s: String) {
        if !s.is_empty() {
            self.parts.push(WordPart::Literal(s));
        }
    }

    fn push_variable(&mut self, name: String, quote: Quote) {
        self.typed.push_parameter(name.clone(), false, quote);
        self.parts.push(WordPart::Variable(name));
    }

    fn push_braced_variable(&mut self, name: String, quote: Quote) {
        self.typed.push_parameter(name.clone(), true, quote);
        self.parts.push(WordPart::BracedVariable(name));
    }

    fn push_command_sub(&mut self, cmd: String, quote: Quote) {
        self.typed.push_command_sub(cmd.clone(), quote);
        self.parts.push(WordPart::CommandSub(cmd));
    }

    fn push_process_sub(&mut self, sub_type: ProcessSubType, cmd: String) {
        self.typed.push_process_sub(sub_type, cmd.clone());
        self.parts.push(WordPart::ProcessSub(sub_type, cmd));
    }
}

/// Token from lexical analysis
#[derive(Debug, Clone, PartialEq)]
enum Token {
    /// Word with potential quoting and variables
    Word(QuotedWord),

    /// Output redirection operator: >
    OutputRedirect,

    /// Append redirection operator: >>
    AppendRedirect,

    /// Input redirection operator: <
    InputRedirect,

    /// Error output redirection operator: 2>
    ErrorRedirect,

    /// Error append redirection operator: 2>>
    ErrorAppendRedirect,

    /// Error to output redirection: 2>&1
    ErrorToOutput,

    /// Both output redirection (bash extension): &>
    BothRedirect,

    /// Pipeline operator: |
    Pipe,

    /// Here document: <<
    HereDoc,

    /// Here document with tab stripping: <<-
    HereDocDash,

    /// Here string: <<<
    HereString,

    /// Background operator: &
    Background,

    /// Logical AND operator: &&
    And,

    /// Logical OR operator: ||
    Or,

    /// Extended test open: [[
    ExtendedTestOpen,

    /// Extended test close: ]]
    ExtendedTestClose,
}

/// Parsed command with arguments and redirections.
///
/// Represents all built-in and external commands that can be executed.
/// Built-in commands are variants of this enum; external commands use
/// [`Command::External`].
///
/// # Examples
/// ```
/// use vsh::parser::{parse_command, Command};
///
/// let cmd = parse_command("mkdir test")?;
/// match cmd {
///     Command::Mkdir { path, .. } => assert_eq!(path, "test"),
///     _ => panic!("Wrong command"),
/// }
/// # Ok::<(), anyhow::Error>(())
/// ```
#[derive(Debug, PartialEq)]
pub enum Command {
    // Built-ins (existing)
    Mkdir {
        path: String,
        redirects: Vec<Redirection>,
    },
    Rmdir {
        path: String,
        redirects: Vec<Redirection>,
    },
    Touch {
        path: String,
        redirects: Vec<Redirection>,
    },
    Rm {
        path: String,
        redirects: Vec<Redirection>,
    },
    /// Securely obliterate a file/dir (RMO — irreversible; multi-pass overwrite +
    /// unlink + audit residue). Proven in `proofs/coq/rmo_operations.v`
    /// (`obliterate_overwrites_all_blocks`, `obliterate_not_injective`).
    Obliterate {
        path: String,
        force: bool,
        redirects: Vec<Redirection>,
    },
    /// Copy file (reversible — proven in CopyMoveOperations.lean)
    Cp {
        src: String,
        dst: String,
        redirects: Vec<Redirection>,
    },
    /// Move/rename (reversible — proven in CopyMoveOperations.lean)
    Mv {
        src: String,
        dst: String,
        redirects: Vec<Redirection>,
    },
    /// Create symbolic link (reversible — proven in SymlinkOperations.lean)
    Ln {
        target: String,
        link: String,
        redirects: Vec<Redirection>,
    },
    /// Change file permissions (reversible — proven in PermissionOperations.lean)
    Chmod {
        mode: String,
        path: String,
        redirects: Vec<Redirection>,
    },
    /// Change file ownership (reversible — proven in PermissionOperations.lean)
    Chown {
        owner: String,
        path: String,
        redirects: Vec<Redirection>,
    },
    Undo {
        count: usize,
    },
    Redo {
        count: usize,
    },
    History {
        count: usize,
        show_proofs: bool,
    },
    /// `exit [status]`. The status is kept unexpanded until it runs.
    /// `too_many` is set when more than one operand was given; what follows
    /// then depends on whether a person is typing, so it is decided when the
    /// command runs.
    Exit {
        code: Option<String>,
        too_many: bool,
    },
    Quit,

    // Transactions
    Begin {
        name: String,
    },
    Commit,
    Rollback,

    // Display commands
    Graph,
    Proofs,
    /// `help [command]`
    Help {
        topic: Option<String>,
        redirects: Vec<Redirection>,
    },

    /// A built-in that was given arguments it does not take: an option it
    /// does not handle, too many operands, or none where one is needed.
    /// Running it prints `message` and fails with status 1; nothing else
    /// is done.
    ///
    /// This is a command and not a parse error because the line is well
    /// formed, and what follows depends on the failure: in
    /// `mkdir -p x || echo fallback` the second command must run. As a
    /// parse error it stopped the whole list, condition or loop from being
    /// read at all.
    Refused {
        message: String,
    },
    Ls {
        path: Option<String>,
        redirects: Vec<Redirection>,
    },
    Pwd {
        redirects: Vec<Redirection>,
    },
    Cd {
        path: Option<String>,
    },

    // Shell builtins
    /// Echo: write arguments to stdout
    Echo {
        /// Arguments after the options, with their quoting.
        args: Vec<Word>,
        no_newline: bool,
        interpret_escapes: bool,
        redirects: Vec<Redirection>,
    },
    /// true: always returns exit code 0
    True,
    /// false: always returns exit code 1
    False,
    /// read: read a line from stdin, split by IFS, assign to variables
    Read {
        var_names: Vec<String>,
        prompt: Option<String>,
        redirects: Vec<Redirection>,
    },
    /// source/.: execute commands from a file in current shell
    Source {
        file: String,
    },
    /// set: set shell options or positional parameters
    Set {
        args: Vec<String>,
    },
    /// unset: remove a variable
    Unset {
        name: String,
    },
    /// eval: evaluate a string as a command
    Eval {
        args: Vec<String>,
    },

    // Conditionals
    Test {
        args: Vec<String>,
        redirects: Vec<Redirection>,
    },
    Bracket {
        args: Vec<String>,
        redirects: Vec<Redirection>,
    },
    /// Extended test [[ ... ]] - bash-style with pattern/regex matching
    ExtendedTest {
        args: Vec<String>,
        redirects: Vec<Redirection>,
    },

    // External command
    External {
        program: String,
        /// Arguments with their quoting; expanded by [`crate::word::expand_words`].
        args: Vec<Word>,
        redirects: Vec<Redirection>,
        background: bool,
    },

    /// Pipeline of external commands (cmd1 | cmd2 | cmd3)
    ///
    /// Each stage is a (program, args) pair. Intermediate stages use piped stdio.
    /// Final redirections apply to the last stage only.
    Pipeline {
        stages: Vec<(String, Vec<Word>)>,
        redirects: Vec<Redirection>,
        background: bool,
    },

    /// Variable assignment (VAR=value)
    ///
    /// Sets a shell variable. If followed by a command, the assignment is
    /// temporary for that command only (not yet implemented).
    Assignment {
        name: String,
        value: String,
    },

    /// Array assignment (arr=(val1 val2 val3))
    ///
    /// Sets an indexed array variable with initial values
    ArrayAssignment {
        name: String,
        elements: Vec<String>,
    },

    /// Array element assignment (`arr[index]=value`)
    ///
    /// Sets a single array element at the specified index (supports sparse arrays)
    ArrayElementAssignment {
        name: String,
        index: usize,
        value: String,
    },

    /// Array append (arr+=(val1 val2))
    ///
    /// Appends elements to an existing array
    ArrayAppend {
        name: String,
        elements: Vec<String>,
    },

    /// Export command (export VAR or export VAR=value)
    Export {
        name: String,
        value: Option<String>,
    },

    // Job control
    /// List jobs
    Jobs {
        long: bool,
    },

    /// Bring job to foreground
    Fg {
        job_spec: Option<String>,
    },

    /// Continue job in background
    Bg {
        job_spec: Option<String>,
    },

    /// Kill a job
    Kill {
        signal: Option<String>,
        job_spec: String,
    },

    /// Logical operation (cmd1 && cmd2 or cmd1 || cmd2)
    LogicalOp {
        operator: LogicalOperator,
        left: Box<Command>,
        right: Box<Command>,
    },

    // Control structures
    /// If/then/elif/else/fi conditional
    If {
        condition: Box<Command>,
        then_body: Vec<Command>,
        elif_parts: Vec<(Box<Command>, Vec<Command>)>,
        else_body: Option<Vec<Command>>,
    },

    /// While loop: while condition; do body; done
    WhileLoop {
        condition: Box<Command>,
        body: Vec<Command>,
    },

    /// Until loop: until condition; do body; done
    UntilLoop {
        condition: Box<Command>,
        body: Vec<Command>,
    },

    /// For loop: for var in words...; do body; done
    ForLoop {
        var: String,
        words: Vec<String>,
        body: Vec<Command>,
    },

    /// Case statement: case word in pattern) body;; esac
    CaseStatement {
        word: String,
        arms: Vec<CaseArm>,
    },

    // Wow-factor features (unique to verified reversible shell)
    /// Explain: proof-annotated dry run showing preconditions, state transition,
    /// inverse operation, and proof references (Agda source, Lean 4 and Coq rechecks)
    Explain {
        inner: Box<Command>,
    },

    /// Checkpoint: save a named snapshot of the current history position
    Checkpoint {
        name: String,
    },

    /// Restore: undo back to a named checkpoint, printing proof certificates
    Restore {
        name: String,
    },

    /// Checkpoints: list all named checkpoints
    Checkpoints,

    /// Diff: show what would change if we undo back to a given state
    Diff {
        target_op: usize,
    },

    /// Replay: animated replay of operation history with proof narration
    Replay {
        start: usize,
        end: usize,
    },

    // Shell functions and related builtins
    /// Function definition: `fname() { commands; }` or `function fname { commands; }`
    FunctionDef {
        name: String,
        body: Vec<String>,
        /// Raw text between the outermost `{` and `}`, preserving control
        /// structures that the naive `;`/`\n` split in `body` fragments.
        raw_body: String,
    },

    /// Return from a function with optional exit code
    Return {
        code: Option<i32>,
    },

    /// Local variable declaration within a function: `local var=value` or `local var`
    Local {
        assignments: Vec<(String, Option<String>)>,
    },

    // POSIX builtins (trap, alias, unalias)
    /// trap builtin: register signal handlers
    /// `trap 'command' SIGNAL...` or `trap - SIGNAL...` or `trap` (list)
    Trap {
        action: Option<String>,
        signals: Vec<String>,
    },

    /// alias builtin: define or list aliases
    /// `alias name=value` or `alias` (list all)
    Alias {
        definitions: Vec<(String, String)>,
    },

    /// unalias builtin: remove aliases
    /// `unalias name...` or `unalias -a` (remove all)
    Unalias {
        names: Vec<String>,
        all: bool,
    },
}

/// A single arm of a case statement: pattern) commands ;;
#[derive(Debug, PartialEq)]
pub struct CaseArm {
    pub patterns: Vec<String>,
    pub body: Vec<Command>,
}

/// Logical operators for command chaining
#[derive(Debug, Clone, PartialEq)]
pub enum LogicalOperator {
    /// AND (&&) - execute right only if left succeeds
    And,
    /// OR (||) - execute right only if left fails
    Or,
}

/// Quote state during tokenization
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum QuoteState {
    None,
    SingleQuote, // Inside '...'
    DoubleQuote, // Inside "..."
    Backslash,   // After \ (escape next char)
}

/// Tokenize input string into words and redirection operators
///
/// Handles:
/// - Single quotes '...' (no expansion)
/// - Double quotes "..." (expansion allowed)
/// - Backslash escaping \
/// - Redirection operators: >, >>, <, 2>, 2>>, 2>&1, &>
/// - Pipeline operator: |
fn tokenize(input: &str) -> Result<Vec<Token>> {
    let mut tokens = Vec::new();
    let mut chars = input.chars().peekable();
    let mut current_word = QuotedWord::new();
    let mut current_literal = String::new();
    let mut quote_state = QuoteState::None;

    /// Helper to push current literal to word if not empty
    macro_rules! push_literal {
        () => {
            if !current_literal.is_empty() {
                current_word.push_literal(current_literal.clone());
                current_literal.clear();
            }
        };
    }

    /// Helper to push current word to tokens if not empty
    macro_rules! push_word {
        () => {
            push_literal!();
            if !current_word.is_empty() {
                tokens.push(Token::Word(current_word.clone()));
                #[allow(unused_assignments)]
                {
                    current_word = QuotedWord::new();
                }
            }
        };
    }

    while let Some(ch) = chars.next() {
        match quote_state {
            QuoteState::Backslash => {
                // After backslash: take character literally
                // If escaping $, keep the backslash so expand_variables() skips it
                if ch == '$' {
                    current_literal.push('\\');
                }
                current_literal.push(ch);
                current_word.typed.push_char(ch, Quote::Backslash);
                quote_state = QuoteState::None;
            }

            QuoteState::SingleQuote => {
                // Inside single quotes: everything is literal except closing '
                if ch == '\'' {
                    push_literal!();
                    quote_state = QuoteState::None;
                } else {
                    current_literal.push(ch);
                    current_word.typed.push_char(ch, Quote::Single);
                }
            }

            QuoteState::DoubleQuote => {
                // Inside double quotes: expansion allowed, escape with \
                match ch {
                    '"' => {
                        // End double quote
                        push_literal!();
                        quote_state = QuoteState::None;
                    }
                    '\\' => {
                        // Backslash in double quotes
                        if let Some(&next_ch) = chars.peek() {
                            if matches!(next_ch, '"' | '$' | '\\' | '\n') {
                                // Escape these special chars
                                chars.next();
                                // If escaping $, keep backslash so expand_variables() skips it
                                if next_ch == '$' {
                                    current_literal.push('\\');
                                }
                                current_literal.push(next_ch);
                                current_word.typed.push_char(next_ch, Quote::Double);
                            } else {
                                // Not a special char, keep backslash
                                current_literal.push('\\');
                                current_word.typed.push_char('\\', Quote::Double);
                            }
                        } else {
                            current_literal.push('\\');
                            current_word.typed.push_char('\\', Quote::Double);
                        }
                    }
                    '$' => {
                        // Variable expansion in double quotes
                        push_literal!();
                        parse_variable(&mut chars, &mut current_word, Quote::Double)?;
                    }
                    '`' => {
                        // Backtick command substitution in double quotes
                        push_literal!();
                        let cmd = parse_command_sub_backtick(&mut chars)?;
                        current_word.push_command_sub(cmd, Quote::Double);
                    }
                    _ => {
                        current_literal.push(ch);
                        current_word.typed.push_char(ch, Quote::Double);
                    }
                }
            }

            QuoteState::None => {
                // Outside quotes
                match ch {
                    // Quotes
                    '\'' => {
                        push_literal!();
                        current_word.quote_type = QuoteType::Single;
                        quote_state = QuoteState::SingleQuote;
                    }
                    '"' => {
                        push_literal!();
                        current_word.quote_type = QuoteType::Double;
                        quote_state = QuoteState::DoubleQuote;
                    }
                    '\\' => {
                        push_literal!();
                        quote_state = QuoteState::Backslash;
                    }

                    // Variable expansion
                    '$' => {
                        push_literal!();
                        parse_variable(&mut chars, &mut current_word, Quote::None)?;
                    }

                    // Backtick command substitution
                    '`' => {
                        push_literal!();
                        let cmd = parse_command_sub_backtick(&mut chars)?;
                        current_word.push_command_sub(cmd, Quote::None);
                    }

                    // Whitespace: end current word
                    ' ' | '\t' => {
                        push_word!();
                    }

                    // Redirection operators and process substitution
                    '>' => {
                        if chars.peek() == Some(&'(') {
                            // Process substitution: >(cmd)
                            push_literal!();
                            let cmd = parse_process_sub_output(&mut chars)?;
                            current_word.push_process_sub(ProcessSubType::Output, cmd);
                        } else {
                            // Regular redirection: > or >>
                            push_word!();
                            if chars.peek() == Some(&'>') {
                                chars.next();
                                tokens.push(Token::AppendRedirect);
                            } else {
                                tokens.push(Token::OutputRedirect);
                            }
                        }
                    }

                    '<' => {
                        if chars.peek() == Some(&'<') {
                            // Could be << or <<<
                            chars.next(); // consume second <
                            if chars.peek() == Some(&'<') {
                                // Here string: <<<
                                chars.next(); // consume third <
                                push_word!();
                                tokens.push(Token::HereString);
                            } else if chars.peek() == Some(&'-') {
                                // Here document with tab stripping: <<-
                                chars.next(); // consume -
                                push_word!();
                                tokens.push(Token::HereDocDash);
                            } else {
                                // Here document: <<
                                push_word!();
                                tokens.push(Token::HereDoc);
                            }
                        } else if chars.peek() == Some(&'(') {
                            // Process substitution: <(cmd)
                            push_literal!();
                            let cmd = parse_process_sub_input(&mut chars)?;
                            current_word.push_process_sub(ProcessSubType::Input, cmd);
                        } else {
                            // Input redirection: <
                            push_word!();
                            tokens.push(Token::InputRedirect);
                        }
                    }

                    '2' => {
                        // Check if this is start of 2> or 2>&1
                        // Only treat as redirect if '2' is the start of a new token
                        // (not part of a word like "file2>out")
                        if current_literal.is_empty()
                            && current_word.is_empty()
                            && chars.peek() == Some(&'>')
                        {
                            chars.next(); // consume >

                            match chars.peek() {
                                Some(&'>') => {
                                    chars.next();
                                    tokens.push(Token::ErrorAppendRedirect);
                                }
                                Some(&'&') => {
                                    chars.next();
                                    if chars.peek() == Some(&'1') {
                                        chars.next();
                                        tokens.push(Token::ErrorToOutput);
                                    } else {
                                        // Invalid: 2>&[not 1]
                                        current_literal.push_str("2>&");
                                        current_word.typed.push_str("2>&", Quote::None);
                                    }
                                }
                                _ => {
                                    tokens.push(Token::ErrorRedirect);
                                }
                            }
                        } else {
                            // Regular '2' character, part of word
                            current_literal.push(ch);
                            current_word.typed.push_char(ch, Quote::None);
                        }
                    }

                    '&' => {
                        // Check for &&, &>, or &
                        if chars.peek() == Some(&'&') {
                            push_word!();
                            chars.next();
                            tokens.push(Token::And);
                        } else if chars.peek() == Some(&'>') {
                            push_word!();
                            chars.next();
                            tokens.push(Token::BothRedirect);
                        } else {
                            // Background job operator: &
                            push_word!();
                            tokens.push(Token::Background);
                        }
                    }

                    '|' => {
                        // Check for || or |
                        if chars.peek() == Some(&'|') {
                            push_word!();
                            chars.next();
                            tokens.push(Token::Or);
                        } else {
                            push_word!();
                            tokens.push(Token::Pipe);
                        }
                    }

                    '[' => {
                        // Check for [[ (extended test) or [ (regular test/bracket)
                        if chars.peek() == Some(&'[') {
                            push_word!();
                            chars.next();
                            tokens.push(Token::ExtendedTestOpen);
                        } else {
                            // Regular '[' character, part of word
                            current_literal.push(ch);
                            current_word.typed.push_char(ch, Quote::None);
                        }
                    }

                    ']' => {
                        // Check for ]] (extended test close) or ] (regular bracket)
                        if chars.peek() == Some(&']') {
                            push_word!();
                            chars.next();
                            tokens.push(Token::ExtendedTestClose);
                        } else {
                            // Regular ']' character, part of word
                            current_literal.push(ch);
                            current_word.typed.push_char(ch, Quote::None);
                        }
                    }

                    // Regular character
                    _ => {
                        current_literal.push(ch);
                        current_word.typed.push_char(ch, Quote::None);
                    }
                }
            }
        }
    }

    // Check for unclosed quotes
    match quote_state {
        QuoteState::SingleQuote => {
            return Err(anyhow!("Unclosed single quote"));
        }
        QuoteState::DoubleQuote => {
            return Err(anyhow!("Unclosed double quote"));
        }
        _ => {}
    }

    // Add final word if any
    push_word!();

    Ok(tokens)
}

/// Parse a variable reference ($VAR or ${VAR}) from the character stream
fn parse_variable(
    chars: &mut std::iter::Peekable<std::str::Chars>,
    word: &mut QuotedWord,
    quote: Quote,
) -> Result<()> {
    if chars.peek() == Some(&'(') {
        // Command substitution: $(cmd)
        chars.next(); // consume '('
        let cmd = parse_command_sub_dollar(chars)?;
        word.push_command_sub(cmd, quote);
    } else if chars.peek() == Some(&'{') {
        // Braced form: ${VAR}
        chars.next(); // consume '{'
        let mut var_name = String::new();

        loop {
            match chars.peek() {
                Some(&'}') => {
                    chars.next(); // consume '}'
                    break;
                }
                Some(&ch) => {
                    var_name.push(ch);
                    chars.next();
                }
                None => {
                    return Err(anyhow!("Unclosed braced variable reference"));
                }
            }
        }

        word.push_braced_variable(var_name, quote);
    } else if let Some(&next_ch) = chars.peek() {
        // Simple form: $VAR or special variables. The peek above already
        // bound next_ch by value; chars.next() is called purely to advance
        // the iterator and the bound value is used directly. This removes
        // three previous panic sites.
        if next_ch == '?' || next_ch == '$' || next_ch == '#' {
            // Single-character special variable
            chars.next();
            word.push_variable(next_ch.to_string(), quote);
        } else if next_ch.is_ascii_digit() {
            // Positional parameter: $0, $1, $2, etc.
            chars.next();
            word.push_variable(next_ch.to_string(), quote);
        } else if next_ch.is_alphabetic() || next_ch == '_' {
            // Variable name
            let mut var_name = String::new();

            while let Some(&c) = chars.peek() {
                if c.is_alphanumeric() || c == '_' {
                    var_name.push(c);
                    chars.next();
                } else {
                    break;
                }
            }

            word.push_variable(var_name, quote);
        } else if next_ch == '@' || next_ch == '*' {
            // Special positional parameters: $@ or $*
            chars.next();
            word.push_variable(next_ch.to_string(), quote);
        } else {
            // $ not followed by variable, treat as literal
            word.push_literal("$".to_string());
            word.typed.push_char('$', quote);
        }
    } else {
        // $ at end of string
        word.push_literal("$".to_string());
        word.typed.push_char('$', quote);
    }

    Ok(())
}

/// Parse command substitution in $(cmd) form
fn parse_command_sub_dollar(chars: &mut std::iter::Peekable<std::str::Chars>) -> Result<String> {
    let mut cmd = String::new();
    let mut depth = 1; // Parenthesis depth: nested $(), $((expr)) and (...)
                       // A parenthesis that is quoted or escaped is text, not nesting.
    let mut single = false;
    let mut double = false;
    let mut escaped = false;

    // A nested $() has its own quotes, even inside outer double quotes.
    let mut contexts = Vec::new();
    while let Some(ch) = chars.next() {
        if escaped {
            escaped = false;
            cmd.push(ch);
            continue;
        }
        match ch {
            '\\' if !single => {
                escaped = true;
                cmd.push(ch);
            }
            '\'' if !double => {
                single = !single;
                cmd.push(ch);
            }
            '"' if !single => {
                double = !double;
                cmd.push(ch);
            }
            '$' if !single && chars.peek() == Some(&'(') => {
                chars.next();
                cmd.push_str("$(");
                contexts.push((depth, single, double));
                (depth, single, double) = (1, false, false);
            }
            _ if single || double => cmd.push(ch),
            '(' => {
                // Every `(` nests, so the `)` that closes `$((1+2))` or
                // `$(echo $(pwd))` belongs to the substitution.
                depth += 1;
                cmd.push(ch);
            }
            ')' => {
                depth -= 1;
                if depth == 0 {
                    if let Some(context) = contexts.pop() {
                        (depth, single, double) = context;
                    } else {
                        return Ok(cmd);
                    }
                }
                cmd.push(ch);
            }
            _ => cmd.push(ch),
        }
    }

    Err(anyhow!("Unclosed command substitution: $("))
}

/// Parse command substitution in `cmd` form
fn parse_command_sub_backtick(chars: &mut std::iter::Peekable<std::str::Chars>) -> Result<String> {
    let mut cmd = String::new();
    let mut escaped = false;

    for ch in chars.by_ref() {
        match (ch, escaped) {
            ('\\', false) => escaped = true,
            ('`', false) => return Ok(cmd),
            ('`', true) => {
                cmd.push('`');
                escaped = false;
            }
            ('\\', true) => {
                cmd.push('\\');
                escaped = false;
            }
            ('$', true) => {
                cmd.push('$');
                escaped = false;
            }
            (_, true) => {
                // Other escaped characters: keep backslash
                cmd.push('\\');
                cmd.push(ch);
                escaped = false;
            }
            (_, false) => cmd.push(ch),
        }
    }

    Err(anyhow!("Unclosed command substitution: `"))
}

/// Parse process substitution in <(cmd) form (input)
fn parse_process_sub_input(chars: &mut std::iter::Peekable<std::str::Chars>) -> Result<String> {
    // Expects that '<(' has been detected and < consumed
    chars.next(); // consume '('

    let mut cmd = String::new();
    let mut depth = 1; // Track nesting depth

    for ch in chars.by_ref() {
        match ch {
            '(' => {
                depth += 1;
                cmd.push(ch);
            }
            ')' => {
                depth -= 1;
                if depth == 0 {
                    return Ok(cmd);
                }
                cmd.push(ch);
            }
            _ => cmd.push(ch),
        }
    }

    Err(anyhow!("Unclosed process substitution: <("))
}

/// Parse process substitution in >(cmd) form (output)
fn parse_process_sub_output(chars: &mut std::iter::Peekable<std::str::Chars>) -> Result<String> {
    // Expects that '>(' has been detected and > consumed
    chars.next(); // consume '('

    let mut cmd = String::new();
    let mut depth = 1; // Track nesting depth

    for ch in chars.by_ref() {
        match ch {
            '(' => {
                depth += 1;
                cmd.push(ch);
            }
            ')' => {
                depth -= 1;
                if depth == 0 {
                    return Ok(cmd);
                }
                cmd.push(ch);
            }
            _ => cmd.push(ch),
        }
    }

    Err(anyhow!("Unclosed process substitution: >("))
}

/// Parse extended test command [[ ... ]]
fn parse_extended_test(tokens: &[Token]) -> Result<Command> {
    // Verify structure: [[ ... ]]
    if tokens.first() != Some(&Token::ExtendedTestOpen) {
        return Err(anyhow!("Extended test must start with [["));
    }

    // Find closing ]]
    let close_pos = tokens
        .iter()
        .position(|t| matches!(t, Token::ExtendedTestClose))
        .ok_or_else(|| anyhow!("Extended test missing closing ]]"))?;

    // Extract arguments between [[ and ]]
    let mut args = Vec::new();
    for token in tokens.iter().take(close_pos).skip(1) {
        match token {
            Token::Word(w) => args.push(quoted_word_to_string(w)),
            Token::And => args.push("&&".to_string()),
            Token::Or => args.push("||".to_string()),
            other => {
                return Err(anyhow!(
                    "Unsupported token inside extended test: {:?}",
                    other
                ));
            }
        }
    }

    // Extract redirections after ]]
    let mut redirects = Vec::new();
    let mut i = close_pos + 1;
    while i < tokens.len() {
        match &tokens[i] {
            Token::OutputRedirect => {
                let file = expect_word(tokens, i + 1, "output redirection")?;
                redirects.push(Redirection::Output { file });
                i += 2;
            }
            Token::AppendRedirect => {
                let file = expect_word(tokens, i + 1, "append redirection")?;
                redirects.push(Redirection::Append { file });
                i += 2;
            }
            Token::InputRedirect => {
                let file = expect_word(tokens, i + 1, "input redirection")?;
                redirects.push(Redirection::Input { file });
                i += 2;
            }
            Token::ErrorRedirect => {
                let file = expect_word(tokens, i + 1, "error redirection")?;
                redirects.push(Redirection::ErrorOutput { file });
                i += 2;
            }
            _ => {
                return Err(anyhow!("Unexpected token after ]]"));
            }
        }
    }

    Ok(Command::ExtendedTest { args, redirects })
}

/// Parse logical operators (&& and ||)
fn parse_logical_op(tokens: &[Token], op_pos: usize) -> Result<Command> {
    // Get the operator type
    let operator = match &tokens[op_pos] {
        Token::And => LogicalOperator::And,
        Token::Or => LogicalOperator::Or,
        _ => return Err(anyhow!("Expected && or ||")),
    };

    // Split into left and right parts
    let left_tokens = &tokens[..op_pos];
    let right_tokens = &tokens[op_pos + 1..];

    if left_tokens.is_empty() {
        return Err(anyhow!("Missing command before {:?}", operator));
    }
    if right_tokens.is_empty() {
        return Err(anyhow!("Missing command after {:?}", operator));
    }

    // Recursively parse left and right commands
    // Convert tokens back to string for parsing (simplified approach)
    let left_str = tokens_to_string(left_tokens)?;
    let right_str = tokens_to_string(right_tokens)?;

    let left_cmd = parse_command(&left_str)?;
    let right_cmd = parse_command(&right_str)?;

    Ok(Command::LogicalOp {
        operator,
        left: Box::new(left_cmd),
        right: Box::new(right_cmd),
    })
}

/// Convert tokens back to a string for recursive parsing
fn tokens_to_string(tokens: &[Token]) -> Result<String> {
    let mut result = String::new();

    for (i, token) in tokens.iter().enumerate() {
        if i > 0 {
            result.push(' ');
        }

        match token {
            // The typed word keeps the quoting of each piece, so `'*'x.*`
            // comes back with only its unquoted part active.
            Token::Word(w) => result.push_str(&w.typed.to_string()),
            Token::OutputRedirect => result.push('>'),
            Token::AppendRedirect => result.push_str(">>"),
            Token::InputRedirect => result.push('<'),
            Token::ErrorRedirect => result.push_str("2>"),
            Token::ErrorAppendRedirect => result.push_str("2>>"),
            Token::ErrorToOutput => result.push_str("2>&1"),
            Token::BothRedirect => result.push_str("&>"),
            Token::Pipe => result.push('|'),
            Token::HereDoc => result.push_str("<<"),
            Token::HereDocDash => result.push_str("<<-"),
            Token::HereString => result.push_str("<<<"),
            Token::Background => result.push('&'),
            // A left-associative AND-OR list is split at its rightmost
            // operator. The left side can therefore still contain earlier
            // operators and must survive reconstruction for recursive parsing.
            Token::And => result.push_str("&&"),
            Token::Or => result.push_str("||"),
            Token::ExtendedTestOpen => result.push_str("[["),
            Token::ExtendedTestClose => result.push_str("]]"),
        }
    }

    Ok(result)
}

fn parse_pipeline(tokens: &[Token]) -> Result<Command> {
    if tokens
        .iter()
        .any(|token| matches!(token, Token::Background))
    {
        return Err(anyhow!(
            "Background pipelines are not supported yet; refusing to run them in the foreground"
        ));
    }

    // Split token stream on Pipe tokens
    let mut stages: Vec<Vec<Token>> = Vec::new();
    let mut current_stage: Vec<Token> = Vec::new();

    for token in tokens {
        match token {
            Token::Pipe => {
                if current_stage.is_empty() {
                    return Err(anyhow!("Empty pipeline stage"));
                }
                stages.push(current_stage.clone());
                current_stage.clear();
            }
            _ => current_stage.push(token.clone()),
        }
    }

    // Add final stage
    if current_stage.is_empty() {
        return Err(anyhow!("Pipeline ends with |"));
    }
    stages.push(current_stage);

    if stages.len() < 2 {
        return Err(anyhow!("Pipeline must have at least 2 stages"));
    }

    // Extract final redirections from last stage
    let last_stage_idx = stages.len() - 1;
    let (last_command_tokens, final_redirects) =
        extract_redirections_from_tokens(&stages[last_stage_idx])?;
    stages[last_stage_idx] = last_command_tokens;

    // Parse each stage as (program, args)
    let mut parsed_stages: Vec<(String, Vec<Word>)> = Vec::new();

    for stage_tokens in stages {
        if stage_tokens.is_empty() {
            return Err(anyhow!("Empty pipeline stage"));
        }

        let words: Vec<&QuotedWord> = stage_tokens
            .iter()
            .filter_map(|t| match t {
                Token::Word(w) => Some(w),
                _ => None,
            })
            .collect();

        let Some((program, args)) = words.split_first() else {
            return Err(anyhow!("Pipeline stage has no command"));
        };
        parsed_stages.push((
            quoted_word_to_string(program),
            args.iter().map(|w| w.typed.clone()).collect(),
        ));
    }

    Ok(Command::Pipeline {
        stages: parsed_stages,
        redirects: final_redirects,
        background: false,
    })
}

/// Extract redirections from a token slice, returning (command_tokens, redirections).
///
/// Separates command words from redirection operators and their targets.
fn extract_redirections_from_tokens(tokens: &[Token]) -> Result<(Vec<Token>, Vec<Redirection>)> {
    let mut command_tokens = Vec::new();
    let mut redirects = Vec::new();

    let mut i = 0;
    while i < tokens.len() {
        match &tokens[i] {
            Token::Word(_) => {
                command_tokens.push(tokens[i].clone());
                i += 1;
            }

            Token::OutputRedirect => {
                let file = expect_word(tokens, i + 1, "output redirection")?;
                redirects.push(Redirection::Output { file });
                i += 2;
            }

            Token::AppendRedirect => {
                let file = expect_word(tokens, i + 1, "append redirection")?;
                redirects.push(Redirection::Append { file });
                i += 2;
            }

            Token::InputRedirect => {
                let file = expect_word(tokens, i + 1, "input redirection")?;
                redirects.push(Redirection::Input { file });
                i += 2;
            }

            Token::ErrorRedirect => {
                let file = expect_word(tokens, i + 1, "error redirection")?;
                redirects.push(Redirection::ErrorOutput { file });
                i += 2;
            }

            Token::ErrorAppendRedirect => {
                let file = expect_word(tokens, i + 1, "error append redirection")?;
                redirects.push(Redirection::ErrorAppend { file });
                i += 2;
            }

            Token::ErrorToOutput => {
                redirects.push(Redirection::ErrorToOutput);
                i += 1;
            }

            Token::BothRedirect => {
                let file = expect_word(tokens, i + 1, "both redirection")?;
                redirects.push(Redirection::BothOutput { file });
                i += 2;
            }

            Token::HereDoc | Token::HereDocDash => {
                // Here document: << DELIMITER or <<- DELIMITER
                let strip_tabs = matches!(&tokens[i], Token::HereDocDash);
                let delimiter = expect_word(tokens, i + 1, "here document delimiter")?;

                // Check if delimiter is quoted (disables expansion)
                let (delimiter_clean, expand) =
                    if delimiter.starts_with('\'') || delimiter.starts_with('"') {
                        (
                            delimiter
                                .trim_matches(|c| c == '\'' || c == '"')
                                .to_string(),
                            false,
                        )
                    } else {
                        (delimiter.clone(), true)
                    };

                // Content will be provided by REPL after reading subsequent lines
                // For now, create placeholder - will be filled by execute_with_heredoc
                redirects.push(Redirection::HereDoc {
                    delimiter: delimiter_clean,
                    content: String::new(), // Filled later
                    expand,
                    strip_tabs,
                });
                i += 2;
            }

            Token::HereString => {
                // Here string: <<< word
                let content_word = expect_word(tokens, i + 1, "here string content")?;

                // Check if quoted (disables expansion)
                let (content, expand) = if content_word.starts_with('\'') {
                    (content_word.trim_matches('\'').to_string(), false)
                } else if content_word.starts_with('"') {
                    (content_word.trim_matches('"').to_string(), true)
                } else {
                    (content_word.clone(), true)
                };

                redirects.push(Redirection::HereString { content, expand });
                i += 2;
            }

            Token::Background => {
                // Background operator - skip it here, handled at top level
                i += 1;
            }

            Token::Pipe => {
                return Err(anyhow!("Unexpected pipe in stage"));
            }

            Token::And | Token::Or => {
                return Err(anyhow!("Unexpected logical operator in stage"));
            }

            Token::ExtendedTestOpen | Token::ExtendedTestClose => {
                return Err(anyhow!(
                    "Unexpected [[ or ]] token - should be handled at top level"
                ));
            }
        }
    }

    Ok((command_tokens, redirects))
}

/// Parse a command line into a structured [`Command`] with redirections.
///
/// Tokenizes the input, identifies built-in commands vs external programs,
/// and extracts I/O redirections.
///
/// # Arguments
/// * `input` - Raw command line string (e.g., "ls -la > output.txt")
///
/// # Returns
/// Parsed [`Command`] ready for execution
///
/// # Errors
/// Returns error if:
/// - Invalid redirection syntax
/// - Missing redirection target
/// - Malformed command
///
/// # Examples
/// ```
/// use vsh::parser::parse_command;
///
/// let cmd = parse_command("mkdir project > log.txt")?;
/// // Creates Mkdir command with Output redirection
/// # Ok::<(), anyhow::Error>(())
/// ```
/// Split input on unquoted semicolons into separate command strings.
///
/// Respects single quotes, double quotes, backslash escapes, and
/// parenthesized groups (command substitution, subshells).
///
/// # Examples
/// ```
/// use vsh::parser::split_on_semicolons;
///
/// let parts = split_on_semicolons("echo hello; echo world");
/// assert_eq!(parts, vec!["echo hello", " echo world"]);
///
/// // Semicolons inside quotes are not split
/// let parts = split_on_semicolons("echo 'hello; world'");
/// assert_eq!(parts, vec!["echo 'hello; world'"]);
/// ```
/// Check if a word is a control structure keyword that increases nesting depth
fn is_block_open_keyword(word: &str) -> bool {
    matches!(word, "if" | "while" | "until" | "for" | "case")
}

/// Check if a word is a control structure keyword that decreases nesting depth
fn is_block_close_keyword(word: &str) -> bool {
    matches!(word, "fi" | "done" | "esac")
}

pub fn split_on_semicolons(input: &str) -> Vec<&str> {
    split_on_top_level(input, false)
}

/// Like `split_on_semicolons`, but also treats top-level newlines as statement
/// separators (outside quotes and outside control-structure blocks).
///
/// Use this when feeding a multi-line script fragment into the parser: it
/// lets `if/then/fi`, `while/do/done`, `for/do/done`, and `case/esac` span
/// multiple lines — exactly like a POSIX shell — while still producing one
/// segment per top-level statement.
pub fn split_on_statement_separators(input: &str) -> Vec<&str> {
    split_on_top_level(input, true)
}

fn split_on_top_level(input: &str, split_on_newline: bool) -> Vec<&str> {
    let mut segments = Vec::new();
    let mut start = 0;
    let mut in_single_quote = false;
    let mut in_double_quote = false;
    let mut escaped = false;
    let mut paren_depth: i32 = 0;
    let mut block_depth: i32 = 0;
    // Brace depth is tracked only in statement-separator mode (i.e. when
    // we're splitting a whole script). It prevents a `;` inside a function
    // body or brace group — `foo() { cmd; }` — from being treated as a
    // statement boundary. Normal `${VAR}` expansions balance themselves
    // and cancel back out to zero.
    let mut brace_depth: i32 = 0;

    // Pre-scan to detect control structure keywords and track nesting
    // We need to identify word boundaries for keyword detection
    let bytes = input.as_bytes();
    let mut i = 0;

    while i < bytes.len() {
        let ch = bytes[i] as char;

        if escaped {
            escaped = false;
            i += 1;
            continue;
        }

        match ch {
            '\\' if !in_single_quote => {
                escaped = true;
                i += 1;
            }
            '\'' if !in_double_quote => {
                in_single_quote = !in_single_quote;
                i += 1;
            }
            '"' if !in_single_quote => {
                in_double_quote = !in_double_quote;
                i += 1;
            }
            '(' if !in_single_quote && !in_double_quote => {
                paren_depth += 1;
                i += 1;
            }
            ')' if !in_single_quote && !in_double_quote => {
                if paren_depth > 0 {
                    paren_depth -= 1;
                }
                i += 1;
            }
            '{' if split_on_newline && !in_single_quote && !in_double_quote => {
                brace_depth += 1;
                i += 1;
            }
            '}' if split_on_newline && !in_single_quote && !in_double_quote => {
                if brace_depth > 0 {
                    brace_depth -= 1;
                }
                i += 1;
            }
            ';' if !in_single_quote && !in_double_quote && paren_depth == 0 => {
                if block_depth == 0 && brace_depth == 0 {
                    segments.push(&input[start..i]);
                    start = i + 1;
                }
                i += 1;
            }
            '\n' if split_on_newline
                && !in_single_quote
                && !in_double_quote
                && paren_depth == 0 =>
            {
                if block_depth == 0 && brace_depth == 0 {
                    segments.push(&input[start..i]);
                    start = i + 1;
                }
                i += 1;
            }
            _ if !in_single_quote && !in_double_quote && paren_depth == 0
                // Check for keyword at word boundary
                && (ch.is_ascii_alphabetic() || ch == '_') =>
            {
                let word_start = i;
                while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                    i += 1;
                }
                let word = &input[word_start..i];
                // Keywords only count at word boundaries (followed by space, ;, newline, or EOF)
                let at_boundary = i >= bytes.len()
                    || bytes[i] == b' '
                    || bytes[i] == b'\t'
                    || bytes[i] == b';'
                    || bytes[i] == b'\n';
                if at_boundary {
                    if is_block_open_keyword(word) {
                        block_depth += 1;
                    } else if is_block_close_keyword(word) {
                        block_depth = (block_depth - 1).max(0);
                    }
                }
            }
            _ => {
                i += 1;
            }
        }
    }

    // Add the final segment
    segments.push(&input[start..]);

    segments
}

pub fn parse_command(input: &str) -> Result<Command> {
    // Skip comments (lines starting with #)
    let trimmed = input.trim_start();
    if trimmed.starts_with('#') || trimmed.is_empty() {
        return Err(anyhow!("Empty command"));
    }

    // Check for function definitions before tokenization
    // Function definitions contain braces which interact with tokenization
    if let Some((name, body, raw_body)) = crate::functions::parse_function_def(trimmed) {
        return Ok(Command::FunctionDef {
            name,
            body,
            raw_body,
        });
    }

    // Check for control structures before tokenization
    // Control structures are parsed at the string level because they contain
    // semicolons as internal separators between keywords
    let first_word = trimmed
        .split(|c: char| c.is_whitespace() || c == ';')
        .next()
        .unwrap_or("");
    match first_word {
        "if" => return parse_if_command(trimmed),
        "while" => return parse_while_command(trimmed),
        "until" => return parse_until_command(trimmed),
        "for" => return parse_for_command(trimmed),
        "case" => return parse_case_command(trimmed),
        _ => {}
    }

    // Tokenize input
    let tokens = tokenize(input)?;

    if tokens.is_empty() {
        return Err(anyhow!("Empty command"));
    }

    // Check for variable/array assignment
    // Must be first token and contain '=' but not be a redirection
    if !tokens.is_empty() {
        if let Token::Word(first_word) = &tokens[0] {
            let first_str = quoted_word_to_string(first_word);

            // Check for array element assignment: arr[index]=value
            if let Some(bracket_pos) = first_str.find('[') {
                if let Some(close_bracket) = first_str.find(']') {
                    if let Some(eq_pos) = first_str.find('=') {
                        if bracket_pos < close_bracket && close_bracket < eq_pos {
                            let name = &first_str[..bracket_pos];
                            let index_str = &first_str[bracket_pos + 1..close_bracket];
                            let value = &first_str[eq_pos + 1..];

                            if is_valid_var_name(name) {
                                if let Ok(index) = index_str.parse::<usize>() {
                                    return Ok(Command::ArrayElementAssignment {
                                        name: name.to_string(),
                                        index,
                                        value: value.to_string(),
                                    });
                                }
                            }
                        }
                    }
                }
            }

            // Check for array append: arr+=(val1 val2)
            if let Some(plus_pos) = first_str.find("+=(") {
                let name = &first_str[..plus_pos];
                if is_valid_var_name(name) {
                    // Extract array elements from parentheses
                    let rest = &first_str[plus_pos + 3..];
                    if let Some(close_paren) = rest.rfind(')') {
                        let elements_str = &rest[..close_paren];
                        let elements: Vec<String> = elements_str
                            .split_whitespace()
                            .map(|s| s.to_string())
                            .collect();
                        return Ok(Command::ArrayAppend {
                            name: name.to_string(),
                            elements,
                        });
                    }
                }
            }

            // Check for array assignment: arr=(val1 val2 val3)
            if let Some(eq_pos) = first_str.find("=(") {
                let name = &first_str[..eq_pos];
                if is_valid_var_name(name) {
                    // Extract array elements from parentheses
                    let rest = &first_str[eq_pos + 2..];
                    if let Some(close_paren) = rest.rfind(')') {
                        let elements_str = &rest[..close_paren];
                        let elements: Vec<String> = elements_str
                            .split_whitespace()
                            .map(|s| s.to_string())
                            .collect();
                        return Ok(Command::ArrayAssignment {
                            name: name.to_string(),
                            elements,
                        });
                    }
                }
            }

            // Check for scalar assignment: VAR=value
            if let Some(eq_pos) = first_str.find('=') {
                // Make sure it's not already handled above
                if !first_str.contains("=(")
                    && !first_str.contains("[")
                    && !first_str.contains("+=")
                {
                    let name = &first_str[..eq_pos];
                    let value = &first_str[eq_pos + 1..];

                    // Variable name must be valid: start with letter/underscore, then alphanumeric/underscore
                    if is_valid_var_name(name) {
                        return Ok(Command::Assignment {
                            name: name.to_string(),
                            value: value.to_string(),
                        });
                    }
                }
            }
        }
    }

    // Check for extended test [[ ... ]]
    if tokens.first() == Some(&Token::ExtendedTestOpen) {
        return parse_extended_test(&tokens);
    }

    // Check for logical operators (&&, ||) - lowest precedence
    // Use rposition to find RIGHTMOST operator for left-to-right associativity:
    // "a && b || c" splits at || giving "(a && b) || c" (POSIX correct)
    if let Some(op_pos) = tokens
        .iter()
        .rposition(|t| matches!(t, Token::And | Token::Or))
    {
        return parse_logical_op(&tokens, op_pos);
    }

    // Check if input contains pipes - if so, parse as pipeline
    if tokens.iter().any(|t| matches!(t, Token::Pipe)) {
        return parse_pipeline(&tokens);
    }

    // Separate command tokens from redirections
    let mut command_tokens: Vec<String> = Vec::new();
    let mut command_words: Vec<Word> = Vec::new();
    let mut redirects = Vec::new();
    let mut background = false;

    let mut i = 0;
    while i < tokens.len() {
        match &tokens[i] {
            Token::Word(w) => {
                command_tokens.push(quoted_word_to_string(w));
                command_words.push(w.typed.clone());
                i += 1;
            }

            Token::OutputRedirect => {
                let file = expect_word(&tokens, i + 1, "output redirection")?;
                redirects.push(Redirection::Output { file });
                i += 2;
            }

            Token::AppendRedirect => {
                let file = expect_word(&tokens, i + 1, "append redirection")?;
                redirects.push(Redirection::Append { file });
                i += 2;
            }

            Token::InputRedirect => {
                let file = expect_word(&tokens, i + 1, "input redirection")?;
                redirects.push(Redirection::Input { file });
                i += 2;
            }

            Token::ErrorRedirect => {
                let file = expect_word(&tokens, i + 1, "error redirection")?;
                redirects.push(Redirection::ErrorOutput { file });
                i += 2;
            }

            Token::ErrorAppendRedirect => {
                let file = expect_word(&tokens, i + 1, "error append redirection")?;
                redirects.push(Redirection::ErrorAppend { file });
                i += 2;
            }

            Token::ErrorToOutput => {
                redirects.push(Redirection::ErrorToOutput);
                i += 1;
            }

            Token::BothRedirect => {
                let file = expect_word(&tokens, i + 1, "both redirection")?;
                redirects.push(Redirection::BothOutput { file });
                i += 2;
            }

            Token::HereDoc | Token::HereDocDash => {
                // Here document: << DELIMITER or <<- DELIMITER
                let strip_tabs = matches!(&tokens[i], Token::HereDocDash);
                let delimiter = expect_word(&tokens, i + 1, "here document delimiter")?;

                // Check if delimiter is quoted (disables expansion)
                let (delimiter_clean, expand) =
                    if delimiter.starts_with('\'') || delimiter.starts_with('"') {
                        (
                            delimiter
                                .trim_matches(|c| c == '\'' || c == '"')
                                .to_string(),
                            false,
                        )
                    } else {
                        (delimiter.clone(), true)
                    };

                // Content will be provided by REPL after reading subsequent lines
                // For now, create placeholder - will be filled by execute_with_heredoc
                redirects.push(Redirection::HereDoc {
                    delimiter: delimiter_clean,
                    content: String::new(), // Filled later
                    expand,
                    strip_tabs,
                });
                i += 2;
            }

            Token::HereString => {
                // Here string: <<< word
                let content_word = expect_word(&tokens, i + 1, "here string content")?;

                // Check if quoted (disables expansion)
                let (content, expand) = if content_word.starts_with('\'') {
                    (content_word.trim_matches('\'').to_string(), false)
                } else if content_word.starts_with('"') {
                    (content_word.trim_matches('"').to_string(), true)
                } else {
                    (content_word.clone(), true)
                };

                redirects.push(Redirection::HereString { content, expand });
                i += 2;
            }

            Token::Background => {
                // Background job: &
                // Must be last token
                if i != tokens.len() - 1 {
                    return Err(anyhow!("Background operator & must be at end of command"));
                }
                background = true;
                i += 1;
            }

            Token::Pipe => {
                // Should never reach here - pipes are caught at parse_command() entry
                return Err(anyhow!("Unexpected pipe token in single command"));
            }

            Token::And | Token::Or => {
                // Should never reach here - logical operators are caught at parse_command() entry
                return Err(anyhow!("Unexpected logical operator in single command"));
            }

            Token::ExtendedTestOpen | Token::ExtendedTestClose => {
                // Should never reach here - extended test is caught at parse_command() entry
                return Err(anyhow!("Unexpected [[ or ]] in single command"));
            }
        }
    }

    // Must have at least command name
    if command_tokens.is_empty() {
        return Err(anyhow!("Missing command (only redirections found)"));
    }

    // Parse command from tokens
    let cmd = &command_tokens[0];
    let args: Vec<String> = command_tokens[1..].to_vec();
    let words: Vec<Word> = command_words[1..].to_vec();

    // Parse base command with redirections. A built-in that does not take
    // what it was given is a command that fails when it is run (see
    // `Command::Refused`).
    match parse_base_command(cmd, args, words, redirects, background) {
        Err(error) => match error.downcast::<Refusal>() {
            Ok(Refusal(message)) => Ok(Command::Refused { message }),
            Err(other) => Err(other),
        },
        parsed => parsed,
    }
}

/// What a built-in says when it does not take the arguments it was given.
/// It is raised while the command is read, and becomes
/// [`Command::Refused`] there. Any other error from reading a command is
/// still a parse error.
#[derive(Debug)]
struct Refusal(String);

impl std::fmt::Display for Refusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for Refusal {}

/// Check if a string is a valid variable name
/// Valid: starts with letter or underscore, then letters/digits/underscores
fn is_valid_var_name(name: &str) -> bool {
    // `let-else` covers the empty-name case directly: chars.next() returns
    // None on an empty &str, the same outcome as the previous explicit
    // `if name.is_empty()` guard. One construct, no panic site.
    let mut chars = name.chars();
    let Some(first) = chars.next() else {
        return false;
    };

    // First char must be letter or underscore
    if !first.is_alphabetic() && first != '_' {
        return false;
    }

    // Rest must be alphanumeric or underscore
    chars.all(|c| c.is_alphanumeric() || c == '_')
}

/// Expand variables in a string ($VAR and ${VAR} syntax).
///
/// Expands variable references to their values from the shell state.
/// Undefined variables expand to empty string (POSIX behavior).
///
/// # Syntax
/// - `$VAR` - Simple variable reference
/// - `${VAR}` - Braced variable reference
/// - `$$` - Process ID (special variable)
/// - `$?` - Last exit code (special variable)
/// - `$HOME`, `$PWD`, `$USER`, `$PATH` - Environment variables
///
/// # Examples
/// ```
/// use vsh::parser::expand_variables;
/// use vsh::state::ShellState;
///
/// let mut state = ShellState::new("/tmp/test")?;
/// state.set_variable("NAME", "Alice");
///
/// assert_eq!(expand_variables("Hello $NAME", &state), "Hello Alice");
/// assert_eq!(expand_variables("Hello ${NAME}!", &state), "Hello Alice!");
/// assert_eq!(expand_variables("Exit code: $?", &state), "Exit code: 0");
/// # Ok::<(), anyhow::Error>(())
/// ```
/// Expand variables and command substitutions in a string
pub fn expand_with_command_sub(
    input: &str,
    state: &mut crate::state::ShellState,
) -> Result<String> {
    let mut result = String::new();
    let mut chars = input.chars().peekable();

    while let Some(ch) = chars.next() {
        if ch == '\\' && chars.peek() == Some(&'$') {
            // Escaped dollar from single quotes - skip backslash, keep
            // literal $. peek above proved Some(&'$'); chars.next()
            // advances the iterator, the literal char is pushed directly.
            chars.next();
            result.push('$');
        } else if ch == '<' && chars.peek() == Some(&'(') {
            // Input process substitution: <(cmd)
            chars.next(); // consume '('
            let cmd = parse_process_sub_input(&mut chars)?;
            return Err(anyhow!(
                "Process substitution not yet implemented: execution requires FIFO support (<({}))",
                cmd
            ));
        } else if ch == '>' && chars.peek() == Some(&'(') {
            // Output process substitution: >(cmd)
            chars.next(); // consume '('
            let cmd = parse_process_sub_output(&mut chars)?;
            return Err(anyhow!(
                "Process substitution not yet implemented: execution requires FIFO support (>({}))",
                cmd
            ));
        } else if ch == '$' {
            // Check for $((expr)), $(cmd), ${VAR} or $VAR
            if chars.peek() == Some(&'(') {
                chars.next(); // consume first '('

                // Check for arithmetic expansion: $((
                if chars.peek() == Some(&'(') {
                    chars.next(); // consume second '('

                    // Read until ))
                    let mut expr_str = String::new();
                    let mut paren_depth = 0;

                    loop {
                        match chars.peek() {
                            None => return Err(anyhow!("Unclosed arithmetic expansion")),
                            Some(&')') => {
                                chars.next();
                                if chars.peek() == Some(&')') && paren_depth == 0 {
                                    chars.next(); // consume second ')'
                                    break;
                                } else if paren_depth > 0 {
                                    paren_depth -= 1;
                                    expr_str.push(')');
                                } else {
                                    expr_str.push(')');
                                }
                            }
                            Some(&'(') => {
                                paren_depth += 1;
                                chars.next();
                                expr_str.push('(');
                            }
                            Some(&c) => {
                                chars.next();
                                expr_str.push(c);
                            }
                        }
                    }

                    // Parse and evaluate arithmetic expression
                    let expr = crate::arith::parse_arithmetic(&expr_str)?;
                    let value = crate::arith::eval_arith(&expr, state)?;
                    result.push_str(&value.to_string());
                } else {
                    // Command substitution: $(cmd)
                    let cmd = parse_command_sub_dollar(&mut chars)?;
                    let output = expand_command_substitution(&cmd, state)?;
                    result.push_str(&output);
                }
            } else if chars.peek() == Some(&'{') {
                // Braced form: ${VAR}
                chars.next(); // consume '{'
                let mut var_name = String::new();

                // Read until '}'
                while let Some(&c) = chars.peek() {
                    if c == '}' {
                        chars.next(); // consume '}'
                        break;
                    }
                    chars.next();
                    var_name.push(c);
                }

                // Expand the variable
                result.push_str(&state.expand_variable(&var_name));
            } else if let Some(&next_ch) = chars.peek() {
                // Simple form: $VAR or special variables like $?, $$.
                // The peek above already bound next_ch by value;
                // chars.next() advances the iterator and the bound value
                // is used directly. Removes three previous panic sites.
                if next_ch == '?'
                    || next_ch == '$'
                    || next_ch == '#'
                    || next_ch == '@'
                    || next_ch == '*'
                {
                    // Single-character special variable
                    chars.next();
                    result.push_str(&state.expand_variable(&next_ch.to_string()));
                } else if next_ch.is_ascii_digit() {
                    // Positional parameter: $0, $1, etc.
                    chars.next();
                    result.push_str(&state.expand_variable(&next_ch.to_string()));
                } else if next_ch.is_alphabetic() || next_ch == '_' {
                    // Variable name: starts with letter or underscore
                    let mut var_name = String::new();

                    // Read variable name (alphanumeric + underscore)
                    while let Some(&c) = chars.peek() {
                        if c.is_alphanumeric() || c == '_' {
                            chars.next();
                            var_name.push(c);
                        } else {
                            break;
                        }
                    }

                    result.push_str(&state.expand_variable(&var_name));
                } else {
                    // $ followed by non-variable character, keep literal $
                    result.push('$');
                }
            } else {
                // $ at end of string, keep literal $
                result.push('$');
            }
        } else if ch == '`' {
            // Backtick command substitution
            let cmd = parse_command_sub_backtick(&mut chars)?;
            let output = expand_command_substitution(&cmd, state)?;
            result.push_str(&output);
        } else {
            // Regular character
            result.push(ch);
        }
    }

    Ok(result)
}

/// Expand string with process substitutions (returns expanded string + process sub objects)
pub fn expand_with_process_sub(
    input: &str,
    state: &mut crate::state::ShellState,
) -> Result<(String, Vec<crate::process_sub::ProcessSubstitution>)> {
    let mut result = String::new();
    let mut process_subs = Vec::new();
    let mut chars = input.chars().peekable();

    while let Some(ch) = chars.next() {
        if ch == '<' && chars.peek() == Some(&'(') {
            // Input process substitution: <(cmd)
            // parse_process_sub_input will consume '(' itself
            let cmd = parse_process_sub_input(&mut chars)?;

            // Create and start process substitution
            let mut proc_sub =
                crate::process_sub::ProcessSubstitution::create(ProcessSubType::Input, cmd, state)?;
            proc_sub.start(state)?;

            // Add FIFO path to result
            result.push_str(&proc_sub.path.to_string_lossy());
            process_subs.push(proc_sub);
        } else if ch == '>' && chars.peek() == Some(&'(') {
            // Output process substitution: >(cmd)
            // parse_process_sub_output will consume '(' itself
            let cmd = parse_process_sub_output(&mut chars)?;

            // Create and start process substitution
            let mut proc_sub = crate::process_sub::ProcessSubstitution::create(
                ProcessSubType::Output,
                cmd,
                state,
            )?;
            proc_sub.start(state)?;

            // Add FIFO path to result
            result.push_str(&proc_sub.path.to_string_lossy());
            process_subs.push(proc_sub);
        } else {
            // Not a process substitution, pass through to expand_with_command_sub
            result.push(ch);
        }
    }

    // Now expand variables and command substitutions in the result
    let expanded = expand_with_command_sub(&result, state)?;

    Ok((expanded, process_subs))
}

/// Parse parameter expansion syntax: ${VAR:-default}, ${VAR:offset}, ${#VAR}, etc.
fn parse_parameter_expansion(content: &str) -> Result<ParameterExpansion, String> {
    // Handle empty content
    if content.is_empty() {
        return Err("Empty parameter expansion".to_string());
    }

    // Offsets are bytes. Every operator is one ASCII byte, so a `+ 1` step
    // stays on a character boundary whatever the name contains.
    let bytes = content.as_bytes();

    // Check for length operator: ${#VAR}
    if bytes[0] == b'#' {
        let var_name = content[1..].to_string();
        return Ok(ParameterExpansion {
            var_name,
            operation: ExpansionOp::Length,
        });
    }

    // Extract variable name (until operator or end)
    let var_name_end = content
        .find([':', '-', '=', '+', '?'])
        .unwrap_or(content.len());

    let var_name = content[..var_name_end].to_string();

    // If no operator, simple expansion
    if var_name_end == content.len() {
        return Ok(ParameterExpansion {
            var_name,
            operation: ExpansionOp::Simple,
        });
    }

    let mut pos = var_name_end;
    let check_null = bytes[pos] == b':';
    if check_null {
        pos += 1; // Skip ':'
    }

    if pos >= content.len() {
        // ${VAR:} with nothing after - try substring with offset 0
        return Ok(ParameterExpansion {
            var_name,
            operation: ExpansionOp::Substring {
                offset: 0,
                length: None,
            },
        });
    }

    let Some(op_char) = content[pos..].chars().next() else {
        return Err("Empty parameter expansion".to_string());
    };
    let rest = &content[pos + op_char.len_utf8()..];

    // Disambiguate operators from substring syntax
    // - ${VAR-X}, ${VAR:-X} → Default operator (dash immediately after var or colon)
    // - ${VAR: -5} → Substring (space after colon, then dash)
    // - ${VAR:5} → Substring (digit after colon)

    match op_char {
        '-' => {
            // ${VAR:-default} or ${VAR-default}
            Ok(ParameterExpansion {
                var_name,
                operation: ExpansionOp::Default {
                    value: rest.to_string(),
                    check_null,
                },
            })
        }
        '=' => {
            // ${VAR:=default} or ${VAR=default}
            Ok(ParameterExpansion {
                var_name,
                operation: ExpansionOp::AssignDefault {
                    value: rest.to_string(),
                    check_null,
                },
            })
        }
        '+' => {
            // ${VAR:+value} or ${VAR+value}
            Ok(ParameterExpansion {
                var_name,
                operation: ExpansionOp::UseAlternative {
                    value: rest.to_string(),
                    check_null,
                },
            })
        }
        '?' => {
            // ${VAR:?message} or ${VAR?message}
            let message = if rest.is_empty() {
                None
            } else {
                Some(rest.to_string())
            };
            Ok(ParameterExpansion {
                var_name,
                operation: ExpansionOp::ErrorIfUnset {
                    message,
                    check_null,
                },
            })
        }
        c if c.is_ascii_digit() || c.is_whitespace() => {
            // ${VAR:offset} or ${VAR: -offset} (substring with space before negative)
            let offset_str = content[pos..].to_string();
            parse_substring_params(&offset_str).map(|(offset, length)| ParameterExpansion {
                var_name,
                operation: ExpansionOp::Substring { offset, length },
            })
        }
        _ => Err(format!("Unknown expansion operator: {}", op_char)),
    }
}

/// Parse substring parameters: offset or offset:length
fn parse_substring_params(params: &str) -> Result<(i32, Option<usize>), String> {
    let parts: Vec<&str> = params.split(':').collect();

    match parts.len() {
        1 => {
            // Just offset (trim to handle ${VAR: -5} with space before negative)
            let offset = parts[0]
                .trim()
                .parse::<i32>()
                .map_err(|_| format!("Invalid offset: {}", parts[0]))?;
            Ok((offset, None))
        }
        2 => {
            // Offset and length (trim both parts)
            let offset = parts[0]
                .trim()
                .parse::<i32>()
                .map_err(|_| format!("Invalid offset: {}", parts[0]))?;
            let length = parts[1]
                .trim()
                .parse::<usize>()
                .map_err(|_| format!("Invalid length: {}", parts[1]))?;
            Ok((offset, Some(length)))
        }
        _ => Err("Too many colons in substring expression".to_string()),
    }
}

/// Apply parameter expansion operation
fn apply_expansion(expansion: &ParameterExpansion, state: &crate::state::ShellState) -> String {
    let var_value = state.get_variable(&expansion.var_name);
    let is_unset = var_value.is_none();
    let is_null = var_value.map(|v| v.is_empty()).unwrap_or(false);

    match &expansion.operation {
        ExpansionOp::Simple => {
            // ${VAR} - just expand normally
            state.expand_variable(&expansion.var_name)
        }

        ExpansionOp::Default { value, check_null } => {
            // ${VAR:-default} or ${VAR-default}
            match var_value {
                // Set, and not null when `:-` asks for a null check.
                Some(v) if !(*check_null && is_null) => v.to_string(),
                // Unset, or null under `:-`: recursively expand the default.
                _ => expand_variables(value, state),
            }
        }

        ExpansionOp::AssignDefault { value, check_null } => {
            // ${VAR:=default} or ${VAR=default}
            // Semantic assignment requires threading mutable state (and error
            // propagation) through the expansion API; tracked by #189. Until
            // that seam is redesigned this returns the default value only.
            match var_value {
                Some(v) if !(*check_null && is_null) => v.to_string(),
                // Note: In bash, this would also assign to VAR.
                // Requires signature change: &mut ShellState
                _ => expand_variables(value, state),
            }
        }

        ExpansionOp::UseAlternative { value, check_null } => {
            // ${VAR:+value} or ${VAR+value}
            if is_unset || (*check_null && is_null) {
                String::new()
            } else {
                expand_variables(value, state)
            }
        }

        ExpansionOp::ErrorIfUnset {
            message,
            check_null,
        } => {
            // ${VAR:?message} or ${VAR?message}
            match var_value {
                Some(v) if !(*check_null && is_null) => v.to_string(),
                _ => {
                    let error_msg = message.as_deref().unwrap_or("parameter null or not set");
                    eprintln!("vsh: {}: {}", expansion.var_name, error_msg);
                    // Return empty string (bash exits non-interactively, but we continue)
                    String::new()
                }
            }
        }

        ExpansionOp::Length => {
            // ${#VAR}
            let value = state.expand_variable(&expansion.var_name);
            value.chars().count().to_string()
        }

        ExpansionOp::Substring { offset, length } => {
            // ${VAR:offset} or ${VAR:offset:length}
            let value = state.expand_variable(&expansion.var_name);
            apply_substring(&value, *offset, *length)
        }
    }
}

/// Apply substring extraction with bash-compatible negative offset handling
fn apply_substring(value: &str, offset: i32, length: Option<usize>) -> String {
    let chars: Vec<char> = value.chars().collect();
    let len = chars.len() as i32;

    // Handle negative offset (from end)
    let start = if offset < 0 {
        (len + offset).max(0) as usize
    } else {
        offset.min(len) as usize
    };

    match length {
        Some(n) => {
            let end = start.saturating_add(n).min(chars.len());
            chars[start..end].iter().collect()
        }
        None => chars[start..].iter().collect(),
    }
}

/// POSIX §2.6.1 tilde expansion.
///
/// Expands an unquoted leading `~` in a word:
///
/// - `~` or `~/path`  → `$HOME` / `$HOME/path`
/// - `~+` or `~+/...` → the working directory
/// - `~-` or `~-/...` → the directory the shell was in before the last `cd`
///
/// The working directory and the one before it are the shell's own. The
/// process's `PWD` and `OLDPWD` are what the shell was started with, and `cd`
/// does not change them, so reading them gave stale answers: after
/// `cd sub`, `cd ~-` went wherever the shell's parent had last been. Before
/// the first `cd` there is no previous directory of the shell's own, and
/// `~-` falls back to the `OLDPWD` it was started with.
///
/// `~user` is not yet supported (requires getpwnam). An escaped `\~`
/// (produced by `quoted_word_to_string` for quoted `~`) stays literal.
///
/// Returns the text the tilde stands for, and the rest of the word. The
/// first is a directory name and is used as it is; only the second is read
/// for variables. When the word starts with no tilde that expands, the
/// first is empty and the second is the whole word.
pub(crate) fn expand_tilde<'a>(
    input: &'a str,
    state: &crate::state::ShellState,
) -> (String, &'a str) {
    // An escaped tilde `\~` means the tilde was inside quotes — leave it.
    if let Some(stripped) = input.strip_prefix("\\~") {
        return ("~".to_string(), stripped);
    }

    if !input.starts_with('~') {
        return (String::new(), input);
    }

    // After the `~`, the "prefix" extends until the first `/` or end-of-string.
    let rest = &input[1..];
    let (prefix, suffix) = match rest.find('/') {
        Some(pos) => (&rest[..pos], &rest[pos..]),
        None => (rest, ""),
    };

    let replacement = match prefix {
        "" => std::env::var("HOME").ok(),
        "+" => Some(state.cwd().to_string_lossy().into_owned()),
        "-" => state
            .previous_dir
            .as_ref()
            .map(|dir| dir.to_string_lossy().into_owned())
            .or_else(|| std::env::var("OLDPWD").ok()),
        _ => {
            // ~user — not implemented yet; leave the tilde literal.
            return (String::new(), input);
        }
    };

    match replacement {
        Some(directory) => (directory, suffix),
        None => (String::new(), input),
    }
}

pub fn expand_variables(input: &str, state: &crate::state::ShellState) -> String {
    // Tilde expansion (POSIX §2.6.1) happens before variable expansion
    // and only at the start of a word (the word has already been split by
    // the tokeniser). An escaped `\~` (produced by quoted_word_to_string
    // for `'~'` or `"~"`) is left literal.
    //
    // The directory a tilde stands for is taken as it is. Only the rest of
    // the word is read for `$`: a working directory named `cash$NAME`
    // must not become `cashvalue`.
    let (directory, input) = expand_tilde(input, state);

    let mut result = directory;
    let mut chars = input.chars().peekable();

    while let Some(ch) = chars.next() {
        if ch == '\\' && chars.peek() == Some(&'$') {
            // Escaped dollar from single quotes - skip backslash, keep
            // literal $. peek above proved Some(&'$'); chars.next()
            // advances the iterator, the literal char is pushed directly.
            chars.next();
            result.push('$');
        } else if ch == '$' {
            // Check for ${VAR} or $VAR
            if chars.peek() == Some(&'{') {
                // Braced form: ${VAR} or ${VAR:-default}, etc.
                chars.next(); // consume '{'
                let mut var_expr = String::new();

                // Read until '}', handling nested braces
                let mut brace_depth = 1;
                while let Some(&c) = chars.peek() {
                    if c == '}' {
                        brace_depth -= 1;
                        if brace_depth == 0 {
                            chars.next(); // consume '}'
                            break;
                        }
                    } else if c == '{' {
                        brace_depth += 1;
                    }
                    chars.next();
                    var_expr.push(c);
                }

                // Parse the parameter expansion
                match parse_parameter_expansion(&var_expr) {
                    Ok(expansion) => {
                        let expanded = apply_expansion(&expansion, state);
                        result.push_str(&expanded);
                    }
                    Err(err) => {
                        // On parse error, keep the literal text (bash behavior)
                        eprintln!("vsh: bad substitution: {}", err);
                        result.push_str("${");
                        result.push_str(&var_expr);
                        result.push('}');
                    }
                }
            } else if let Some(&next_ch) = chars.peek() {
                // Simple form: $VAR or special variables like $?, $$, $#, $@, $*.
                // The peek above already bound next_ch; chars.next() advances
                // the iterator and the bound value is used directly. Removes
                // three previous panic sites.
                if next_ch == '?'
                    || next_ch == '$'
                    || next_ch == '#'
                    || next_ch == '@'
                    || next_ch == '*'
                {
                    // Single-character special variable
                    chars.next();
                    result.push_str(&state.expand_variable(&next_ch.to_string()));
                } else if next_ch.is_ascii_digit() {
                    // Positional parameter: $0, $1, $2, ...
                    chars.next();
                    result.push_str(&state.expand_variable(&next_ch.to_string()));
                } else if next_ch.is_alphabetic() || next_ch == '_' {
                    // Variable name: starts with letter or underscore
                    let mut var_name = String::new();

                    // Read variable name (alphanumeric + underscore)
                    while let Some(&c) = chars.peek() {
                        if c.is_alphanumeric() || c == '_' {
                            chars.next();
                            var_name.push(c);
                        } else {
                            break;
                        }
                    }

                    result.push_str(&state.expand_variable(&var_name));
                } else {
                    // $ followed by non-variable character, keep literal $
                    result.push('$');
                }
            } else {
                // $ at end of string, keep literal $
                result.push('$');
            }
        } else {
            // Regular character
            result.push(ch);
        }
    }

    result
}

/// Extract word token at index or return error, converting to String
fn expect_word(tokens: &[Token], index: usize, context: &str) -> Result<String> {
    match tokens.get(index) {
        Some(Token::Word(w)) => Ok(quoted_word_to_string(w)),
        Some(_) => Err(anyhow!(
            "{}: expected filename, got redirection operator",
            context
        )),
        None => Err(anyhow!("{}: missing filename", context)),
    }
}

/// Convert QuotedWord to String with quote removal but NO variable expansion
/// Variable markers ($VAR, ${VAR}) are preserved for later expansion during execution
/// Single-quoted content has $ escaped to prevent expansion
fn quoted_word_to_string(word: &QuotedWord) -> String {
    let mut result = String::new();

    for part in &word.parts {
        match part {
            WordPart::Literal(s) => {
                // In quotes (single or double), escape special characters
                // to prevent unwanted expansion later
                if word.quote_type != QuoteType::None {
                    // Escape $ in single quotes so expand_variables() doesn't expand
                    // Escape glob metacharacters (* ? [ {) in all quotes
                    // Escape ~ in all quotes so tilde expansion stays literal
                    for ch in s.chars() {
                        if (word.quote_type == QuoteType::Single && ch == '$')
                            || matches!(ch, '*' | '?' | '[' | '{' | '~')
                        {
                            result.push('\\');
                        }
                        result.push(ch);
                    }
                } else {
                    result.push_str(s);
                }
            }
            // The tokenizer makes a variable part only outside single quotes,
            // so it is always an expansion, whatever quotes follow in the word.
            // Braces keep a following literal out of the name (`$A''b`).
            WordPart::Variable(name) | WordPart::BracedVariable(name) => {
                if matches!(name.as_str(), "?" | "$" | "#" | "@" | "*") {
                    result.push('$');
                    result.push_str(name);
                } else {
                    result.push_str("${");
                    result.push_str(name);
                    result.push('}');
                }
            }
            WordPart::CommandSub(cmd) => {
                // Command substitution - keep as-is for now
                // Actual expansion happens in expand_quoted_word_with_state
                if word.quote_type != QuoteType::Single {
                    result.push_str("$(");
                    result.push_str(cmd);
                    result.push(')');
                } else {
                    // In single quotes, it's literal
                    result.push_str("$(");
                    result.push_str(cmd);
                    result.push(')');
                }
            }
            WordPart::ProcessSub(sub_type, cmd) => {
                // Process substitution - keep as-is for now
                // Actual expansion happens in expand_quoted_word_with_state
                match sub_type {
                    ProcessSubType::Input => {
                        result.push_str("<(");
                        result.push_str(cmd);
                        result.push(')');
                    }
                    ProcessSubType::Output => {
                        result.push_str(">(");
                        result.push_str(cmd);
                        result.push(')');
                    }
                }
            }
        }
    }

    result
}

/// Expand command substitution by executing the command and capturing output
pub fn expand_command_substitution(
    cmd: &str,
    state: &mut crate::state::ShellState,
) -> Result<String> {
    use std::process::{Command as ProcessCommand, Stdio};

    // Parse the command
    let parsed_cmd = parse_command(cmd)?;

    // Execute and capture output based on command type
    let output = match &parsed_cmd {
        Command::External { program, args, .. } => {
            // Execute external command and capture stdout
            let mut process_cmd = ProcessCommand::new(program);
            process_cmd.stdout(Stdio::piped());
            process_cmd.stderr(Stdio::null());

            // Expand the arguments (variables, command substitution, globs)
            // before execution.
            let expansion =
                crate::word::expand_words(args, state, crate::word::ProcessSubs::Refuse)?;

            process_cmd.args(&expansion.fields);

            let output_result = process_cmd
                .output()
                .with_context(|| format!("Failed to execute: {}", program))?;

            if output_result.status.success() {
                String::from_utf8_lossy(&output_result.stdout).to_string()
            } else {
                return Err(anyhow!(
                    "Command failed with exit code: {:?}",
                    output_result.status.code()
                ));
            }
        }

        Command::Echo {
            args,
            no_newline,
            interpret_escapes: false,
            redirects,
        } if redirects.is_empty() => {
            // echo builtin: its output is the joined, expanded arguments.
            let expansion =
                crate::word::expand_words(args, state, crate::word::ProcessSubs::Refuse)?;
            let mut out = expansion.lossy_fields().join(" ");
            if !no_newline {
                out.push('\n');
            }
            out
        }

        Command::Pwd { .. } => {
            // pwd builtin
            std::env::current_dir()
                .context("Failed to get current directory")?
                .to_string_lossy()
                .to_string()
                + "\n"
        }

        Command::Ls { path, .. } => {
            // ls builtin - delegate to external ls command
            let ls_path = path.as_deref().unwrap_or(".");
            let output_result = ProcessCommand::new("ls")
                .arg(ls_path)
                .stdout(Stdio::piped())
                .stderr(Stdio::null())
                .output()
                .context("Failed to execute ls")?;

            String::from_utf8_lossy(&output_result.stdout).to_string()
        }

        _ => {
            return Err(anyhow!(
                "Command substitution not supported for this command type"
            ));
        }
    };

    // Strip trailing newlines (POSIX behavior)
    let trimmed = output.trim_end_matches('\n').to_string();

    Ok(trimmed)
}

/// Expand a QuotedWord into a final string, respecting quote context
#[allow(dead_code, private_interfaces)]
pub(crate) fn expand_quoted_word_with_state(
    word: &QuotedWord,
    state: &mut crate::state::ShellState,
) -> Result<String> {
    let mut result = String::new();

    for part in &word.parts {
        match part {
            WordPart::Literal(s) => {
                result.push_str(s);
            }
            WordPart::Variable(name) | WordPart::BracedVariable(name) => {
                // Expand unless in single quotes
                if word.quote_type != QuoteType::Single {
                    result.push_str(&state.expand_variable(name));
                } else {
                    // In single quotes, variables are literal
                    if matches!(part, WordPart::BracedVariable(_)) {
                        result.push_str("${");
                        result.push_str(name);
                        result.push('}');
                    } else {
                        result.push('$');
                        result.push_str(name);
                    }
                }
            }
            WordPart::CommandSub(cmd) => {
                // Expand command substitution unless in single quotes
                if word.quote_type != QuoteType::Single {
                    let output = expand_command_substitution(cmd, state)?;
                    result.push_str(&output);
                } else {
                    // In single quotes, it's literal
                    result.push_str("$(");
                    result.push_str(cmd);
                    result.push(')');
                }
            }
            WordPart::ProcessSub(sub_type, cmd) => {
                // Process substitution parsing is implemented, but execution is deferred
                // Execution requires FIFO (named pipe) support which will be added later
                if word.quote_type != QuoteType::Single {
                    return Err(anyhow!(
                        "Process substitution not yet implemented: execution requires FIFO support ({})",
                        match sub_type {
                            ProcessSubType::Input => format!("<({})", cmd),
                            ProcessSubType::Output => format!(">({})", cmd),
                        }
                    ));
                } else {
                    // In single quotes, it's literal
                    match sub_type {
                        ProcessSubType::Input => {
                            result.push_str("<(");
                            result.push_str(cmd);
                            result.push(')');
                        }
                        ProcessSubType::Output => {
                            result.push_str(">(");
                            result.push_str(cmd);
                            result.push(')');
                        }
                    }
                }
            }
        }
    }

    Ok(result)
}

// ---------------------------------------------------------------------------
// Control structure parsers
// ---------------------------------------------------------------------------

/// Parse a block of commands from a string (semicolon or newline separated)
fn parse_command_block(block: &str) -> Result<Vec<Command>> {
    let mut commands = Vec::new();
    // Control-structure bodies may span multiple lines, so treat `;` AND
    // top-level `\n` as statement separators.
    for segment in split_on_statement_separators(block) {
        let segment = segment.trim();
        if segment.is_empty() || segment.starts_with('#') {
            continue;
        }
        commands.push(parse_command(segment)?);
    }
    Ok(commands)
}

/// Split input into keyword-delimited sections for control structures.
/// Returns a list of (keyword, content) pairs.
/// Keywords at depth 0 are split points; nested keywords are left in content.
fn split_control_keywords<'a>(input: &'a str, keywords: &[&str]) -> Vec<(&'a str, &'a str)> {
    let mut result = Vec::new();
    let mut in_single_quote = false;
    let mut in_double_quote = false;
    let mut escaped = false;
    // Tracks nesting of INNER control structures (not the outer one being parsed)
    let mut nested_depth: i32 = 0;
    let bytes = input.as_bytes();
    let mut i = 0;
    let mut last_keyword = "";
    let mut content_start = 0;

    while i < bytes.len() {
        let ch = bytes[i] as char;

        if escaped {
            escaped = false;
            i += 1;
            continue;
        }

        match ch {
            '\\' if !in_single_quote => {
                escaped = true;
                i += 1;
            }
            '\'' if !in_double_quote => {
                in_single_quote = !in_single_quote;
                i += 1;
            }
            '"' if !in_single_quote => {
                in_double_quote = !in_double_quote;
                i += 1;
            }
            _ if !in_single_quote
                && !in_double_quote
                && (ch.is_ascii_alphabetic() || ch == '_') =>
            {
                let word_start = i;
                while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                    i += 1;
                }
                let word = &input[word_start..i];

                let at_boundary = word_start == 0
                    || bytes[word_start - 1] == b' '
                    || bytes[word_start - 1] == b'\t'
                    || bytes[word_start - 1] == b';'
                    || bytes[word_start - 1] == b'\n';

                let ends_boundary = i >= bytes.len()
                    || bytes[i] == b' '
                    || bytes[i] == b'\t'
                    || bytes[i] == b';'
                    || bytes[i] == b'\n';

                if at_boundary && ends_boundary {
                    if nested_depth == 0 && keywords.contains(&word) {
                        // Top-level keyword split point
                        if !last_keyword.is_empty() || !result.is_empty() {
                            result.push((last_keyword, input[content_start..word_start].trim()));
                        }
                        last_keyword = word;
                        content_start = i;
                        // Do NOT change nested_depth — this is OUR keyword, not a nested one
                    } else if is_block_open_keyword(word) {
                        // Nested control structure — track depth so we skip inner keywords
                        nested_depth += 1;
                    } else if is_block_close_keyword(word) && nested_depth > 0 {
                        nested_depth -= 1;
                    }
                }
            }
            _ => {
                i += 1;
            }
        }
    }

    // Push final segment
    if !last_keyword.is_empty() {
        result.push((last_keyword, input[content_start..].trim()));
    }

    result
}

/// Parse: if condition; then body [; elif condition; then body]... [; else body]; fi
fn parse_if_command(input: &str) -> Result<Command> {
    // Strategy: find keyword positions at depth 0
    // Split the input into segments by: if, then, elif, else, fi
    let sections = split_control_keywords(input, &["if", "then", "elif", "else", "fi"]);

    if sections.is_empty() {
        return Err(anyhow!("if: syntax error"));
    }

    // Validate structure: must start with "if" and end with "fi"
    if sections.first().map(|s| s.0) != Some("if") {
        return Err(anyhow!("if: expected 'if' keyword"));
    }
    if sections.last().map(|s| s.0) != Some("fi") {
        return Err(anyhow!("if: missing 'fi' (incomplete if statement)"));
    }

    let mut condition: Option<Box<Command>> = None;
    let mut then_body: Vec<Command> = Vec::new();
    let mut elif_parts: Vec<(Box<Command>, Vec<Command>)> = Vec::new();
    let mut else_body: Option<Vec<Command>> = None;

    // State machine: if -> then -> (elif -> then)* -> else? -> fi
    let mut state = "start";
    let mut pending_condition: Option<Box<Command>> = None;

    for (keyword, content) in &sections {
        match (*keyword, state) {
            ("if", "start") => {
                let cond_str = content.trim().trim_end_matches(';').trim();
                if cond_str.is_empty() {
                    return Err(anyhow!("if: missing condition"));
                }
                pending_condition = Some(Box::new(parse_command(cond_str)?));
                state = "after_if";
            }
            ("then", "after_if") => {
                condition = pending_condition.take();
                let body_str = content.trim().trim_end_matches(';').trim();
                if !body_str.is_empty() {
                    then_body = parse_command_block(body_str)?;
                }
                state = "after_then";
            }
            ("elif", "after_then") => {
                // Previous then_body is complete; start elif
                let cond_str = content.trim().trim_end_matches(';').trim();
                if cond_str.is_empty() {
                    return Err(anyhow!("elif: missing condition"));
                }
                pending_condition = Some(Box::new(parse_command(cond_str)?));
                state = "after_elif";
            }
            ("then", "after_elif") => {
                // State-machine invariant: state == "after_elif" iff the
                // earlier ("elif", "after_then") arm set pending_condition
                // to Some. The match is exhaustive over (keyword, state)
                // shapes, so this take() is provably Some by construction.
                let elif_cond = pending_condition.take().ok_or_else(|| {
                    anyhow::anyhow!("parse error: `then` after `elif` with no pending condition")
                })?;
                let body_str = content.trim().trim_end_matches(';').trim();
                let elif_body = if !body_str.is_empty() {
                    parse_command_block(body_str)?
                } else {
                    Vec::new()
                };
                elif_parts.push((elif_cond, elif_body));
                state = "after_then";
            }
            ("else", "after_then") => {
                let body_str = content.trim().trim_end_matches(';').trim();
                if !body_str.is_empty() {
                    else_body = Some(parse_command_block(body_str)?);
                }
                state = "after_else";
            }
            ("fi", "after_then") | ("fi", "after_else") => {
                // Done
            }
            _ => {
                return Err(anyhow!("if: unexpected '{}' in state '{}'", keyword, state));
            }
        }
    }

    let cond = condition.ok_or_else(|| anyhow!("if: missing condition"))?;

    Ok(Command::If {
        condition: cond,
        then_body,
        elif_parts,
        else_body,
    })
}

/// Parse: while condition; do body; done
fn parse_while_command(input: &str) -> Result<Command> {
    let sections = split_control_keywords(input, &["while", "do", "done"]);

    let mut condition: Option<Box<Command>> = None;
    let mut body: Vec<Command> = Vec::new();

    for (keyword, content) in &sections {
        match *keyword {
            "while" => {
                let cond_str = content.trim().trim_end_matches(';').trim();
                if cond_str.is_empty() {
                    return Err(anyhow!("while: missing condition"));
                }
                condition = Some(Box::new(parse_command(cond_str)?));
            }
            "do" => {
                let body_str = content.trim().trim_end_matches(';').trim();
                if !body_str.is_empty() {
                    body = parse_command_block(body_str)?;
                }
            }
            "done" => {}
            _ => return Err(anyhow!("while: unexpected keyword '{}'", keyword)),
        }
    }

    if sections.last().map(|s| s.0) != Some("done") {
        return Err(anyhow!("while: missing 'done' (incomplete while loop)"));
    }

    Ok(Command::WhileLoop {
        condition: condition.ok_or_else(|| anyhow!("while: missing condition"))?,
        body,
    })
}

/// Parse: until condition; do body; done
fn parse_until_command(input: &str) -> Result<Command> {
    let sections = split_control_keywords(input, &["until", "do", "done"]);

    let mut condition: Option<Box<Command>> = None;
    let mut body: Vec<Command> = Vec::new();

    for (keyword, content) in &sections {
        match *keyword {
            "until" => {
                let cond_str = content.trim().trim_end_matches(';').trim();
                if cond_str.is_empty() {
                    return Err(anyhow!("until: missing condition"));
                }
                condition = Some(Box::new(parse_command(cond_str)?));
            }
            "do" => {
                let body_str = content.trim().trim_end_matches(';').trim();
                if !body_str.is_empty() {
                    body = parse_command_block(body_str)?;
                }
            }
            "done" => {}
            _ => return Err(anyhow!("until: unexpected keyword '{}'", keyword)),
        }
    }

    if sections.last().map(|s| s.0) != Some("done") {
        return Err(anyhow!("until: missing 'done' (incomplete until loop)"));
    }

    Ok(Command::UntilLoop {
        condition: condition.ok_or_else(|| anyhow!("until: missing condition"))?,
        body,
    })
}

/// Parse: for var in words...; do body; done
fn parse_for_command(input: &str) -> Result<Command> {
    let sections = split_control_keywords(input, &["for", "in", "do", "done"]);

    let mut var_name: Option<String> = None;
    let mut words: Vec<String> = Vec::new();
    let mut body: Vec<Command> = Vec::new();

    for (keyword, content) in &sections {
        match *keyword {
            "for" => {
                let var_str = content.trim().trim_end_matches(';').trim();
                if var_str.is_empty() {
                    return Err(anyhow!("for: missing variable name"));
                }
                // var_str should be just the variable name
                let first_word = var_str.split_whitespace().next().unwrap_or("");
                if !is_valid_var_name(first_word) {
                    return Err(anyhow!("for: invalid variable name: {}", first_word));
                }
                var_name = Some(first_word.to_string());
            }
            "in" => {
                let words_str = content.trim().trim_end_matches(';').trim();
                if !words_str.is_empty() {
                    words = words_str
                        .split_whitespace()
                        .map(|s| s.to_string())
                        .collect();
                }
            }
            "do" => {
                let body_str = content.trim().trim_end_matches(';').trim();
                if !body_str.is_empty() {
                    body = parse_command_block(body_str)?;
                }
            }
            "done" => {}
            _ => return Err(anyhow!("for: unexpected keyword '{}'", keyword)),
        }
    }

    if sections.last().map(|s| s.0) != Some("done") {
        return Err(anyhow!("for: missing 'done' (incomplete for loop)"));
    }

    Ok(Command::ForLoop {
        var: var_name.ok_or_else(|| anyhow!("for: missing variable name"))?,
        words,
        body,
    })
}

/// Parse: case word in pattern) body;; pattern) body;; esac
fn parse_case_command(input: &str) -> Result<Command> {
    let sections = split_control_keywords(input, &["case", "in", "esac"]);

    let mut word: Option<String> = None;
    let mut arms: Vec<CaseArm> = Vec::new();

    for (keyword, content) in &sections {
        match *keyword {
            "case" => {
                let word_str = content.trim().trim_end_matches(';').trim();
                if word_str.is_empty() {
                    return Err(anyhow!("case: missing word"));
                }
                word = Some(word_str.to_string());
            }
            "in" => {
                // Parse case arms from content
                // Format: pattern1 | pattern2) commands ;; pattern3) commands ;;
                let arms_str = content.trim();
                if !arms_str.is_empty() {
                    arms = parse_case_arms(arms_str)?;
                }
            }
            "esac" => {}
            _ => return Err(anyhow!("case: unexpected keyword '{}'", keyword)),
        }
    }

    if sections.last().map(|s| s.0) != Some("esac") {
        return Err(anyhow!("case: missing 'esac' (incomplete case statement)"));
    }

    Ok(Command::CaseStatement {
        word: word.ok_or_else(|| anyhow!("case: missing word"))?,
        arms,
    })
}

/// Parse case arms: pattern1 | pattern2) commands ;; pattern3) commands ;;
fn parse_case_arms(input: &str) -> Result<Vec<CaseArm>> {
    let mut arms = Vec::new();

    // Split on ;; to get individual arms
    for arm_str in input.split(";;") {
        let arm_str = arm_str.trim();
        if arm_str.is_empty() {
            continue;
        }

        // Find the ) that separates patterns from body
        // Must handle nested parens
        let mut paren_depth = 0;
        let mut close_pos = None;
        for (i, ch) in arm_str.char_indices() {
            match ch {
                '(' => paren_depth += 1,
                ')' if paren_depth > 0 => paren_depth -= 1,
                ')' => {
                    close_pos = Some(i);
                    break;
                }
                _ => {}
            }
        }

        let close_pos = close_pos.ok_or_else(|| anyhow!("case: missing ')' in pattern"))?;
        let pattern_str = arm_str[..close_pos].trim();
        let body_str = arm_str[close_pos + 1..].trim();

        // Patterns are separated by |
        let patterns: Vec<String> = pattern_str
            .split('|')
            .map(|p| p.trim().to_string())
            .filter(|p| !p.is_empty())
            .collect();

        if patterns.is_empty() {
            return Err(anyhow!("case: empty pattern"));
        }

        let body = if !body_str.is_empty() {
            parse_command_block(body_str)?
        } else {
            Vec::new()
        };

        arms.push(CaseArm { patterns, body });
    }

    Ok(arms)
}

/// Check if input represents an incomplete control structure (missing closing keyword)
/// Used by the REPL to determine when to request continuation lines
pub fn is_incomplete_control_structure(input: &str) -> bool {
    let trimmed = input.trim();
    if trimmed.is_empty() {
        return false;
    }

    let mut block_depth: i32 = 0;
    let mut in_single_quote = false;
    let mut in_double_quote = false;
    let mut escaped = false;
    let bytes = trimmed.as_bytes();
    let mut i = 0;

    while i < bytes.len() {
        let ch = bytes[i] as char;

        if escaped {
            escaped = false;
            i += 1;
            continue;
        }

        match ch {
            '\\' if !in_single_quote => {
                escaped = true;
                i += 1;
            }
            '\'' if !in_double_quote => {
                in_single_quote = !in_single_quote;
                i += 1;
            }
            '"' if !in_single_quote => {
                in_double_quote = !in_double_quote;
                i += 1;
            }
            _ if !in_single_quote
                && !in_double_quote
                && (ch.is_ascii_alphabetic() || ch == '_') =>
            {
                let word_start = i;
                while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                    i += 1;
                }
                let word = &trimmed[word_start..i];
                let at_boundary = word_start == 0
                    || bytes[word_start - 1] == b' '
                    || bytes[word_start - 1] == b'\t'
                    || bytes[word_start - 1] == b';'
                    || bytes[word_start - 1] == b'\n';
                let ends_boundary = i >= bytes.len()
                    || bytes[i] == b' '
                    || bytes[i] == b'\t'
                    || bytes[i] == b';'
                    || bytes[i] == b'\n';
                if at_boundary && ends_boundary {
                    if is_block_open_keyword(word) {
                        block_depth += 1;
                    } else if is_block_close_keyword(word) {
                        block_depth -= 1;
                    }
                }
            }
            _ => {
                i += 1;
            }
        }
    }

    block_depth > 0
}

/// Splits the arguments of a built-in command into options and operands, and
/// refuses what the built-in does not handle.
///
/// A built-in that took an option for a file name, or dropped the operands it
/// had no room for, did something other than what was typed and reported
/// success (`mkdir -p a/b` made a directory named `-p`). Refusing is the safe
/// answer until the option exists. `--` ends the options, so a name that
/// starts with `-` can still be given.
fn builtin_operands(
    name: &str,
    args: &[String],
    known_options: &[&str],
    min: usize,
    max: usize,
    missing: &str,
) -> Result<(Vec<String>, Vec<String>)> {
    let mut options = Vec::new();
    let mut operands = Vec::new();
    let mut options_ended = false;
    for arg in args {
        if !options_ended && arg == "--" {
            options_ended = true;
        } else if !options_ended && reads_as_option(arg) {
            if !known_options.contains(&arg.as_str()) {
                return Err(Refusal(format!(
                    "{name}: option '{arg}' is not supported by the built-in {name}; nothing was done"
                ))
                .into());
            }
            options.push(arg.clone());
        } else {
            operands.push(arg.clone());
        }
    }
    if operands.len() < min {
        return Err(Refusal(missing.to_string()).into());
    }
    if operands.len() > max {
        let takes = match max {
            0 => "no operands".to_string(),
            1 => "one operand".to_string(),
            n => format!("{n} operands"),
        };
        return Err(Refusal(format!(
            "{name}: the built-in {name} takes {takes}, but {} were given; nothing was done",
            operands.len()
        ))
        .into());
    }
    Ok((options, operands))
}

/// Whether `word` reads as an option to a built-in: it starts with `-` and is
/// not `-` alone, which names standard input or the previous directory.
pub(crate) fn reads_as_option(word: &str) -> bool {
    word.len() > 1 && word.starts_with('-')
}

/// Whether `word`, where `chmod` expects its mode, is an option. A mode may
/// start with `-` (`chmod -x f`), so only the option spellings count.
pub(crate) fn is_chmod_option(word: &str) -> bool {
    matches!(word, "-R" | "-c" | "-f" | "-v") || word.starts_with("--")
}

/// Parses the count given to `undo` or `redo`: nothing means one.
fn step_count(name: &str, args: &[String]) -> Result<usize> {
    match args {
        [] => Ok(1),
        [count] => match count.parse::<usize>() {
            Ok(n) if n > 0 => Ok(n),
            _ => Err(Refusal(format!(
                "{name}: '{count}' is not a count of operations; nothing was done"
            ))
            .into()),
        },
        _ => Err(Refusal(format!(
            "{name}: takes one count, but {} arguments were given; nothing was done",
            args.len()
        ))
        .into()),
    }
}

/// `args` are the arguments in the older string encoding, which the builtins
/// still read; `words` are the same arguments with their quoting, used by
/// `echo` and external commands. The two lists have the same length.
fn parse_base_command(
    cmd: &str,
    args: Vec<String>,
    words: Vec<Word>,
    redirects: Vec<Redirection>,
    background: bool,
) -> Result<Command> {
    match cmd {
        "mkdir" => {
            let (_, operands) =
                builtin_operands("mkdir", &args, &[], 1, 1, "mkdir: missing operand")?;
            Ok(Command::Mkdir {
                path: operands[0].clone(),
                redirects,
            })
        }
        "rmdir" => {
            let (_, operands) =
                builtin_operands("rmdir", &args, &[], 1, 1, "rmdir: missing operand")?;
            Ok(Command::Rmdir {
                path: operands[0].clone(),
                redirects,
            })
        }
        "touch" => {
            let (_, operands) =
                builtin_operands("touch", &args, &[], 1, 1, "touch: missing operand")?;
            Ok(Command::Touch {
                path: operands[0].clone(),
                redirects,
            })
        }
        "rm" => {
            let (_, operands) = builtin_operands("rm", &args, &[], 1, 1, "rm: missing operand")?;
            Ok(Command::Rm {
                path: operands[0].clone(),
                redirects,
            })
        }
        "obliterate" => {
            // GDPR-style secure deletion. `--force`/`-f` skips confirmation.
            // Exactly one target: an obliteration cannot be undone, so an
            // operand that would be passed over in silence is refused.
            let (options, operands) = builtin_operands(
                "obliterate",
                &args,
                &["--force", "-f"],
                1,
                1,
                "obliterate: missing operand",
            )?;
            Ok(Command::Obliterate {
                path: operands[0].clone(),
                force: !options.is_empty(),
                redirects,
            })
        }
        "cp" => {
            let (_, operands) =
                builtin_operands("cp", &args, &[], 2, 2, "cp: missing destination operand")?;
            Ok(Command::Cp {
                src: operands[0].clone(),
                dst: operands[1].clone(),
                redirects,
            })
        }
        "mv" => {
            let (_, operands) =
                builtin_operands("mv", &args, &[], 2, 2, "mv: missing destination operand")?;
            Ok(Command::Mv {
                src: operands[0].clone(),
                dst: operands[1].clone(),
                redirects,
            })
        }
        "chmod" => {
            // `--` ends the options here as it does for the other built-ins:
            // what follows is the mode and the file, whatever they look like.
            let options_ended = args.first().is_some_and(|first| first == "--");
            let args = if options_ended { &args[1..] } else { &args[..] };
            // The first argument is the mode, which may itself start with `-`
            // (`chmod -x f`), so only the option spellings are refused there.
            if !options_ended {
                if let Some(first) = args.first() {
                    if is_chmod_option(first) {
                        return Err(Refusal(format!(
                            "chmod: option '{first}' is not supported by the built-in chmod; nothing was done"
                        ))
                        .into());
                    }
                }
            }
            if args.len() < 2 {
                return Err(anyhow!("chmod: usage: chmod MODE FILE"));
            }
            let mut after_mode: Vec<String> = Vec::new();
            if options_ended {
                after_mode.push("--".to_string());
            }
            after_mode.extend_from_slice(&args[1..]);
            let (_, operands) = builtin_operands(
                "chmod",
                &after_mode,
                &[],
                1,
                1,
                "chmod: usage: chmod MODE FILE",
            )?;
            Ok(Command::Chmod {
                mode: args[0].clone(),
                path: operands[0].clone(),
                redirects,
            })
        }
        "chown" => {
            let (_, operands) = builtin_operands(
                "chown",
                &args,
                &[],
                2,
                2,
                "chown: usage: chown OWNER[:GROUP] FILE",
            )?;
            Ok(Command::Chown {
                owner: operands[0].clone(),
                path: operands[1].clone(),
                redirects,
            })
        }
        "ln" => {
            // ln -s target link_name
            let (options, filtered) = builtin_operands(
                "ln",
                &args,
                &["-s"],
                2,
                2,
                "ln: usage: ln -s target link_name",
            )?;
            if options.is_empty() {
                return Err(anyhow!("ln: only symbolic links supported (use ln -s)"));
            }
            Ok(Command::Ln {
                target: filtered[0].clone(),
                link: filtered[1].clone(),
                redirects,
            })
        }
        "undo" => {
            let count = step_count("undo", &args)?;
            Ok(Command::Undo { count })
        }
        "redo" => {
            let count = step_count("redo", &args)?;
            Ok(Command::Redo { count })
        }

        // Wow-factor features
        "explain" => {
            if args.is_empty() {
                return Err(anyhow!("explain: requires a command to explain"));
            }
            // Re-parse the inner command: first arg is the command name, rest are its args
            let inner_cmd = &args[0];
            let inner_args = args[1..].to_vec();
            let inner_words = words[1..].to_vec();
            let inner = parse_base_command(inner_cmd, inner_args, inner_words, vec![], false)?;
            Ok(Command::Explain {
                inner: Box::new(inner),
            })
        }
        "checkpoint" => {
            if args.is_empty() {
                return Err(anyhow!("checkpoint: requires a name"));
            }
            Ok(Command::Checkpoint {
                name: args[0].clone(),
            })
        }
        "restore" => {
            if args.is_empty() {
                return Err(anyhow!("restore: requires a checkpoint name"));
            }
            Ok(Command::Restore {
                name: args[0].clone(),
            })
        }
        "checkpoints" => Ok(Command::Checkpoints),
        "diff" => {
            let target = args.first().and_then(|s| s.parse().ok()).unwrap_or(0);
            Ok(Command::Diff { target_op: target })
        }
        "replay" => {
            let (start, end) = if args.is_empty() {
                (0, usize::MAX)
            } else if let Some(range) = args[0].split_once("..") {
                let s = range.0.parse().unwrap_or(0);
                let e = range.1.parse().unwrap_or(usize::MAX);
                (s, e)
            } else {
                let n = args[0].parse().unwrap_or(0);
                (n, n + 1)
            };
            Ok(Command::Replay { start, end })
        }

        "history" => {
            let show_proofs =
                args.contains(&"--proofs".to_string()) || args.contains(&"-p".to_string());
            let count = args
                .iter()
                .filter(|s| !s.starts_with('-'))
                .find_map(|s| s.parse().ok())
                .unwrap_or(10);
            Ok(Command::History { count, show_proofs })
        }
        "exit" => Ok(Command::Exit {
            code: args.first().cloned(),
            too_many: args.len() > 1,
        }),
        "quit" => Ok(Command::Quit),

        // Transactions
        "begin" => {
            if args.is_empty() {
                return Err(anyhow!("begin: missing transaction name"));
            }
            Ok(Command::Begin {
                name: args[0].clone(),
            })
        }
        "commit" => Ok(Command::Commit),
        "rollback" => Ok(Command::Rollback),

        // Display commands
        "graph" => Ok(Command::Graph),
        "proofs" | "proof" => Ok(Command::Proofs),
        "help" | "?" => {
            let (_, operands) =
                builtin_operands("help", &args, &[], 0, 1, "help: missing operand")?;
            Ok(Command::Help {
                topic: operands.first().cloned(),
                redirects,
            })
        }
        "ls" => {
            let (_, operands) = builtin_operands("ls", &args, &[], 0, 1, "ls: missing operand")?;
            Ok(Command::Ls {
                path: operands.first().cloned(),
                redirects,
            })
        }
        "pwd" => Ok(Command::Pwd { redirects }),
        "cd" => {
            // cd doesn't support redirections (it's a state change, not output)
            if !redirects.is_empty() {
                return Err(anyhow!("cd: redirections not supported for this command"));
            }
            let (_, operands) = builtin_operands("cd", &args, &[], 0, 1, "cd: missing operand")?;
            Ok(Command::Cd {
                path: operands.first().cloned(),
            })
        }

        "export" => {
            // export VAR or export VAR=value
            if args.is_empty() {
                return Err(anyhow!("export: missing variable name"));
            }

            let first_arg = &args[0];

            // Check if it's export VAR=value
            if let Some(eq_pos) = first_arg.find('=') {
                let name = &first_arg[..eq_pos];
                let value = &first_arg[eq_pos + 1..];

                if !is_valid_var_name(name) {
                    return Err(anyhow!("export: invalid variable name: {}", name));
                }

                Ok(Command::Export {
                    name: name.to_string(),
                    value: Some(value.to_string()),
                })
            } else {
                // export VAR (export existing variable)
                if !is_valid_var_name(first_arg) {
                    return Err(anyhow!("export: invalid variable name: {}", first_arg));
                }

                Ok(Command::Export {
                    name: first_arg.to_string(),
                    value: None,
                })
            }
        }

        // Job control
        "jobs" => {
            let long = args.contains(&"-l".to_string()) || args.contains(&"--long".to_string());
            Ok(Command::Jobs { long })
        }

        "fg" => {
            // fg with optional job spec
            Ok(Command::Fg {
                job_spec: args.first().map(|s| s.to_string()),
            })
        }

        "bg" => {
            // bg with optional job spec
            Ok(Command::Bg {
                job_spec: args.first().map(|s| s.to_string()),
            })
        }

        "kill" => {
            // kill [-SIGNAL] %job
            let (signal, job_spec) = if args.len() >= 2 && args[0].starts_with('-') {
                // kill -9 %1 or kill -SIGTERM %1
                (Some(args[0].clone()), args[1].clone())
            } else if !args.is_empty() {
                // kill %1 (default SIGTERM)
                (None, args[0].clone())
            } else {
                return Err(anyhow!("kill: missing job specification"));
            };

            Ok(Command::Kill { signal, job_spec })
        }

        // Shell builtins
        "echo" => {
            let mut no_newline = false;
            let mut interpret_escapes = false;
            let mut echo_args = Vec::new();
            let mut skip_flags = true;

            for (arg, word) in args.iter().zip(&words) {
                if skip_flags && arg.starts_with('-') {
                    for ch in arg[1..].chars() {
                        match ch {
                            'n' => no_newline = true,
                            'e' => interpret_escapes = true,
                            'E' => interpret_escapes = false,
                            _ => {
                                // Unknown flag — treat as regular argument
                                skip_flags = false;
                                echo_args.push(word.clone());
                                break;
                            }
                        }
                    }
                } else {
                    skip_flags = false;
                    echo_args.push(word.clone());
                }
            }

            Ok(Command::Echo {
                args: echo_args,
                no_newline,
                interpret_escapes,
                redirects,
            })
        }

        "true" => Ok(Command::True),
        "false" => Ok(Command::False),
        ":" => Ok(Command::True), // POSIX no-op, same as true

        "read" => {
            // read [-p prompt] var1 [var2 ...]
            let mut var_names: Vec<String> = Vec::new();
            let mut prompt = None;
            let mut i = 0;
            while i < args.len() {
                if args[i] == "-p" && i + 1 < args.len() {
                    prompt = Some(args[i + 1].clone());
                    i += 2;
                } else {
                    var_names.push(args[i].clone());
                    i += 1;
                }
            }
            if var_names.is_empty() {
                var_names.push("REPLY".to_string());
            }
            Ok(Command::Read {
                var_names,
                prompt,
                redirects,
            })
        }

        "source" | "." => {
            if args.is_empty() {
                return Err(anyhow!("source: missing filename"));
            }
            Ok(Command::Source {
                file: args[0].clone(),
            })
        }

        "set" => Ok(Command::Set { args }),

        "unset" => {
            if args.is_empty() {
                return Err(anyhow!("unset: missing variable name"));
            }
            // Check for -f flag (unset function)
            if args[0] == "-f" {
                if args.len() < 2 {
                    return Err(anyhow!("unset -f: missing function name"));
                }
                // We reuse Unset but prefix with "-f " so the executor can distinguish
                Ok(Command::Unset {
                    name: format!("-f {}", args[1]),
                })
            } else {
                Ok(Command::Unset {
                    name: args[0].clone(),
                })
            }
        }

        "eval" => Ok(Command::Eval { args }),

        "return" => {
            let code = args.first().and_then(|s| s.parse::<i32>().ok());
            Ok(Command::Return { code })
        }

        "local" => {
            // local var=value var2 var3=value3
            let mut assignments = Vec::new();
            for arg in &args {
                if let Some(eq_pos) = arg.find('=') {
                    let name = arg[..eq_pos].to_string();
                    let value = arg[eq_pos + 1..].to_string();
                    assignments.push((name, Some(value)));
                } else {
                    assignments.push((arg.clone(), None));
                }
            }
            if assignments.is_empty() {
                return Err(anyhow!("local: missing variable name"));
            }
            Ok(Command::Local { assignments })
        }

        "trap" => {
            if args.is_empty() {
                // trap with no args: list all traps
                Ok(Command::Trap {
                    action: None,
                    signals: vec![],
                })
            } else if args.len() == 1 {
                // trap SIGNAL (reset to default)
                Ok(Command::Trap {
                    action: Some("-".to_string()),
                    signals: vec![args[0].clone()],
                })
            } else {
                // trap 'action' SIGNAL...
                let action = args[0].clone();
                let signals = args[1..].to_vec();
                Ok(Command::Trap {
                    action: Some(action),
                    signals,
                })
            }
        }

        "alias" => {
            if args.is_empty() {
                // alias with no args: list all aliases
                Ok(Command::Alias {
                    definitions: vec![],
                })
            } else {
                let mut definitions = Vec::new();
                for arg in &args {
                    if let Some(eq_pos) = arg.find('=') {
                        let name = arg[..eq_pos].to_string();
                        let value = arg[eq_pos + 1..].to_string();
                        definitions.push((name, value));
                    }
                    // If no '=', it's a query (show alias value) - treat as empty def list
                }
                Ok(Command::Alias { definitions })
            }
        }

        "unalias" => {
            if args.is_empty() {
                return Err(anyhow!("unalias: missing alias name"));
            }
            let all = args.contains(&"-a".to_string());
            let names = args.iter().filter(|a| *a != "-a").cloned().collect();
            Ok(Command::Unalias { names, all })
        }

        // Conditionals
        "test" => Ok(Command::Test { args, redirects }),

        "[" => {
            // For bracket command, verify closing ]
            if args.is_empty() || args.last() != Some(&"]".to_string()) {
                return Err(anyhow!("[: missing closing bracket ]"));
            }

            // Remove the closing ] from args
            let mut test_args = args;
            test_args.pop();

            Ok(Command::Bracket {
                args: test_args,
                redirects,
            })
        }

        // Everything else: external command
        _ => Ok(Command::External {
            program: cmd.to_string(),
            args: words,
            redirects,
            background,
        }),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // Helper function for tests to create simple literal words
    #[allow(dead_code)]
    fn word(s: &str) -> QuotedWord {
        let mut w = QuotedWord::new();
        w.push_literal(s.to_string());
        w
    }

    #[test]
    fn test_parse_mkdir() {
        let cmd = parse_command("mkdir foo").unwrap();
        assert_eq!(
            cmd,
            Command::Mkdir {
                path: "foo".to_string(),
                redirects: vec![],
            }
        );
    }

    #[test]
    fn test_parse_external() {
        let cmd = parse_command("echo hello world").unwrap();
        match cmd {
            Command::Echo {
                args,
                no_newline,
                interpret_escapes,
                redirects,
            } => {
                assert_eq!(args, vec!["hello", "world"]);
                assert!(!no_newline);
                assert!(!interpret_escapes);
                assert_eq!(redirects, vec![]);
            }
            _ => panic!("Expected Echo command, got {:?}", cmd),
        }
    }

    #[test]
    fn test_parse_undo() {
        let cmd = parse_command("undo 3").unwrap();
        assert_eq!(cmd, Command::Undo { count: 3 });
    }

    #[test]
    fn test_parse_history() {
        let cmd = parse_command("history 20 --proofs").unwrap();
        assert_eq!(
            cmd,
            Command::History {
                count: 20,
                show_proofs: true
            }
        );
    }

    #[test]
    fn test_parse_begin() {
        let cmd = parse_command("begin mytxn").unwrap();
        assert_eq!(
            cmd,
            Command::Begin {
                name: "mytxn".to_string()
            }
        );
    }

    #[test]
    fn test_parse_ls() {
        let cmd = parse_command("ls /tmp").unwrap();
        match cmd {
            Command::Ls { path, redirects } => {
                assert_eq!(path, Some("/tmp".to_string()));
                assert_eq!(redirects, vec![]);
            }
            _ => panic!("Expected Ls command"),
        }
    }

    #[test]
    fn test_parse_cd() {
        let cmd = parse_command("cd /home").unwrap();
        match cmd {
            Command::Cd { path } => {
                assert_eq!(path, Some("/home".to_string()));
            }
            _ => panic!("Expected Cd command"),
        }
    }

    #[test]
    fn test_parse_cd_no_args() {
        let cmd = parse_command("cd").unwrap();
        match cmd {
            Command::Cd { path } => {
                assert_eq!(path, None);
            }
            _ => panic!("Expected Cd command"),
        }
    }

    #[test]
    fn test_parse_cd_dash() {
        let cmd = parse_command("cd -").unwrap();
        match cmd {
            Command::Cd { path } => {
                assert_eq!(path, Some("-".to_string()));
            }
            _ => panic!("Expected Cd command"),
        }
    }

    // Redirection parsing tests
    #[test]
    fn test_parse_output_redirect() {
        let cmd = parse_command("ls > output.txt").unwrap();
        match cmd {
            Command::Ls { redirects, .. } => {
                assert_eq!(redirects.len(), 1);
                assert_eq!(
                    redirects[0],
                    Redirection::Output {
                        file: "output.txt".to_string()
                    }
                );
            }
            _ => panic!("Expected Ls command"),
        }
    }

    #[test]
    fn test_parse_append_redirect() {
        let cmd = parse_command("echo test >> log.txt").unwrap();
        match cmd {
            Command::Echo { redirects, .. } => {
                assert_eq!(redirects.len(), 1);
                assert_eq!(
                    redirects[0],
                    Redirection::Append {
                        file: "log.txt".to_string()
                    }
                );
            }
            _ => panic!("Expected Echo command, got {:?}", cmd),
        }
    }

    #[test]
    fn test_parse_input_redirect() {
        let cmd = parse_command("cat < input.txt").unwrap();
        match cmd {
            Command::External { redirects, .. } => {
                assert_eq!(redirects.len(), 1);
                assert_eq!(
                    redirects[0],
                    Redirection::Input {
                        file: "input.txt".to_string()
                    }
                );
            }
            _ => panic!("Expected External command"),
        }
    }

    #[test]
    fn test_parse_error_redirect() {
        let cmd = parse_command("make 2> errors.log").unwrap();
        match cmd {
            Command::External { redirects, .. } => {
                assert_eq!(redirects.len(), 1);
                assert_eq!(
                    redirects[0],
                    Redirection::ErrorOutput {
                        file: "errors.log".to_string()
                    }
                );
            }
            _ => panic!("Expected External command"),
        }
    }

    #[test]
    fn test_parse_error_to_output() {
        let cmd = parse_command("make 2>&1").unwrap();
        match cmd {
            Command::External { redirects, .. } => {
                assert_eq!(redirects.len(), 1);
                assert_eq!(redirects[0], Redirection::ErrorToOutput);
            }
            _ => panic!("Expected External command"),
        }
    }

    #[test]
    fn test_parse_multiple_redirects() {
        let cmd = parse_command("cat < in.txt > out.txt 2> err.log").unwrap();
        match cmd {
            Command::External { redirects, .. } => {
                assert_eq!(redirects.len(), 3);
                assert_eq!(
                    redirects[0],
                    Redirection::Input {
                        file: "in.txt".to_string()
                    }
                );
                assert_eq!(
                    redirects[1],
                    Redirection::Output {
                        file: "out.txt".to_string()
                    }
                );
                assert_eq!(
                    redirects[2],
                    Redirection::ErrorOutput {
                        file: "err.log".to_string()
                    }
                );
            }
            _ => panic!("Expected External command"),
        }
    }

    #[test]
    fn test_parse_both_redirect() {
        let cmd = parse_command("make &> output.log").unwrap();
        match cmd {
            Command::External { redirects, .. } => {
                assert_eq!(redirects.len(), 1);
                assert_eq!(
                    redirects[0],
                    Redirection::BothOutput {
                        file: "output.log".to_string()
                    }
                );
            }
            _ => panic!("Expected External command"),
        }
    }

    // NOTE: Old tokenize tests disabled after Phase 6 M5 (Quote Parsing)
    // Token::Word now contains QuotedWord instead of String
    // These tests would need to be rewritten to construct QuotedWord structs
    // We test tokenization through integration tests (parse_command) instead

    // #[test]
    // fn test_tokenize_basic() { ... }
    // #[test]
    // fn test_tokenize_output_redirect() { ... }
    // #[test]
    // fn test_tokenize_append_redirect() { ... }
    // #[test]
    // fn test_tokenize_error_redirect() { ... }
    // #[test]
    // fn test_tokenize_error_to_output() { ... }
    // #[test]
    // fn test_tokenize_pipe() { ... }
    // #[test]
    // fn test_tokenize_multi_pipe() { ... }
    // #[test]
    // fn test_tokenize_pipe_with_redirect() { ... }

    #[test]
    fn test_parse_empty() {
        assert!(parse_command("").is_err());
        assert!(parse_command("   ").is_err());
    }

    #[test]
    fn test_parse_simple_pipeline() {
        let cmd = parse_command("ls | grep test").unwrap();
        match cmd {
            Command::Pipeline {
                stages,
                redirects,
                background,
            } => {
                assert_eq!(stages.len(), 2);
                assert_eq!(stages[0].0, "ls");
                assert_eq!(stages[0].1.len(), 0);
                assert_eq!(stages[1].0, "grep");
                assert_eq!(stages[1].1, vec!["test"]);
                assert!(redirects.is_empty());
                assert!(!background);
            }
            _ => panic!("Expected Pipeline"),
        }
    }

    #[test]
    fn test_parse_multi_stage_pipeline() {
        let cmd = parse_command("cat file.txt | grep foo | wc -l").unwrap();
        match cmd {
            Command::Pipeline { stages, .. } => {
                assert_eq!(stages.len(), 3);
                assert_eq!(stages[0].0, "cat");
                assert_eq!(stages[0].1, vec!["file.txt"]);
                assert_eq!(stages[1].0, "grep");
                assert_eq!(stages[1].1, vec!["foo"]);
                assert_eq!(stages[2].0, "wc");
                assert_eq!(stages[2].1, vec!["-l"]);
            }
            _ => panic!("Expected Pipeline"),
        }
    }

    #[test]
    fn test_parse_pipeline_with_redirect() {
        let cmd = parse_command("ls | grep test > output.txt").unwrap();
        match cmd {
            Command::Pipeline {
                stages,
                redirects,
                background,
            } => {
                assert_eq!(stages.len(), 2);
                assert_eq!(redirects.len(), 1);
                assert!(!background);
                match &redirects[0] {
                    Redirection::Output { file } => assert_eq!(file, "output.txt"),
                    _ => panic!("Expected Output redirection"),
                }
            }
            _ => panic!("Expected Pipeline"),
        }
    }

    #[test]
    fn test_parse_pipeline_empty_stage_error() {
        assert!(parse_command("ls |").is_err());
        assert!(parse_command("| grep test").is_err());
    }

    #[test]
    fn test_background_pipeline_is_rejected_instead_of_foregrounded() {
        let error = parse_command("printf data | wc -c &").unwrap_err();
        assert!(error.to_string().contains("Background pipelines"));
    }

    #[test]
    fn test_extended_test_preserves_logical_operator_tokens() {
        let cmd = parse_command("[[ a == a && b == b ]]").unwrap();
        match cmd {
            Command::ExtendedTest { args, .. } => {
                assert_eq!(args, vec!["a", "==", "a", "&&", "b", "==", "b"]);
            }
            _ => panic!("Expected ExtendedTest command"),
        }
    }

    #[test]
    fn test_parse_pipeline_single_stage_not_pipeline() {
        // Single command with no pipe should not create pipeline
        let cmd = parse_command("ls").unwrap();
        match cmd {
            Command::Ls { .. } => {} // Built-in command
            _ => panic!("Single command should not create pipeline"),
        }

        // Builtin command without pipe should also not create pipeline
        let cmd2 = parse_command("echo hello").unwrap();
        match cmd2 {
            Command::Echo { .. } => {}
            _ => panic!("echo should parse as Echo builtin, not pipeline"),
        }
    }

    #[test]
    fn test_variable_expansion_simple() {
        use crate::state::ShellState;

        let mut state =
            ShellState::with_storage("/tmp/vsh_test", Box::new(crate::journal::SimStorage::new()))
                .unwrap();

        // Test simple variable expansion
        state.set_variable("NAME", "Alice");
        assert_eq!(expand_variables("Hello $NAME", &state), "Hello Alice");

        // Test undefined variable (expands to empty string)
        assert_eq!(expand_variables("Hello $UNDEFINED", &state), "Hello ");

        // Test positional parameter expansion: $10 = ${1}0 (POSIX behavior)
        // With no positional params set, $1 expands to "" so $10 → "0"
        assert_eq!(expand_variables("Price: $10", &state), "Price: 0");
        assert_eq!(expand_variables("End$", &state), "End$");
    }

    #[test]
    fn test_variable_expansion_braced() {
        use crate::state::ShellState;

        let mut state =
            ShellState::with_storage("/tmp/vsh_test", Box::new(crate::journal::SimStorage::new()))
                .unwrap();

        state.set_variable("VAR", "test");

        // Test braced variable expansion
        assert_eq!(expand_variables("${VAR}", &state), "test");
        assert_eq!(
            expand_variables("prefix_${VAR}_suffix", &state),
            "prefix_test_suffix"
        );

        // Test concatenation
        assert_eq!(expand_variables("${VAR}file", &state), "testfile");
    }

    #[test]
    fn test_variable_expansion_special() {
        use crate::state::ShellState;

        let mut state =
            ShellState::with_storage("/tmp/vsh_test", Box::new(crate::journal::SimStorage::new()))
                .unwrap();

        // Test $?
        state.last_exit_code = 42;
        assert_eq!(expand_variables("Exit: $?", &state), "Exit: 42");

        // Test $$
        let result = expand_variables("PID: $$", &state);
        assert!(result.starts_with("PID: "));
        assert!(result.len() > 5); // PID should be numeric
    }

    #[test]
    fn test_variable_expansion_multiple() {
        use crate::state::ShellState;

        let mut state =
            ShellState::with_storage("/tmp/vsh_test", Box::new(crate::journal::SimStorage::new()))
                .unwrap();

        state.set_variable("FIRST", "Hello");
        state.set_variable("SECOND", "World");

        // Test multiple variables in one string
        assert_eq!(expand_variables("$FIRST $SECOND!", &state), "Hello World!");

        // Test mixed simple and braced
        assert_eq!(expand_variables("$FIRST ${SECOND}", &state), "Hello World");
    }

    #[test]
    fn test_variable_assignment() {
        let cmd = parse_command("VAR=value").unwrap();
        match cmd {
            Command::Assignment { name, value } => {
                assert_eq!(name, "VAR");
                assert_eq!(value, "value");
            }
            _ => panic!("Expected Assignment"),
        }
    }

    #[test]
    fn test_export_simple() {
        let cmd = parse_command("export VAR").unwrap();
        match cmd {
            Command::Export { name, value } => {
                assert_eq!(name, "VAR");
                assert!(value.is_none());
            }
            _ => panic!("Expected Export"),
        }
    }

    #[test]
    fn test_export_with_value() {
        let cmd = parse_command("export VAR=value").unwrap();
        match cmd {
            Command::Export { name, value } => {
                assert_eq!(name, "VAR");
                assert_eq!(value, Some("value".to_string()));
            }
            _ => panic!("Expected Export"),
        }
    }

    // =========================================================================
    // Quote Parsing Tests (Phase 6 M5)
    // =========================================================================

    #[test]
    fn command_substitution_quotes_have_separate_nested_contexts() {
        for source in [
            r#"echo "$(echo ")")" tail"#,
            r#"echo "$(echo '"')" tail"#,
            r#"echo "$(echo "$(echo ')')")" tail"#,
            r#"echo ')' "(" \) (echo nested) tail"#,
            r#"echo $(echo "(") tail"#,
        ] {
            let input = format!("{source})suffix");
            let mut chars = input.chars().peekable();
            assert_eq!(parse_command_sub_dollar(&mut chars).unwrap(), source);
            assert_eq!(chars.collect::<String>(), "suffix");
        }
        let mut chars = r#"echo "$(echo ")")""#.chars().peekable();
        assert!(parse_command_sub_dollar(&mut chars).is_err());
    }

    #[test]
    fn special_parameters_render_unbraced_and_names_keep_their_boundary() {
        for name in ["?", "$", "#", "@", "*"] {
            for source in [format!("${name}"), format!("${{{name}}}")] {
                let tokens = tokenize(&source).unwrap();
                let Token::Word(w) = &tokens[0] else {
                    panic!("Expected word")
                };
                assert_eq!(quoted_word_to_string(w), format!("${name}"));
            }
        }
        let tokens = tokenize("$A''suffix").unwrap();
        let Token::Word(w) = &tokens[0] else {
            panic!("Expected word")
        };
        assert_eq!(quoted_word_to_string(w), "${A}suffix");
    }

    #[test]
    fn test_single_quotes_no_expansion() {
        use crate::state::ShellState;

        let _state =
            ShellState::with_storage("/tmp/vsh_test", Box::new(crate::journal::SimStorage::new()))
                .unwrap();

        // Test that tokenize correctly preserves $ in single quotes
        let tokens = tokenize("echo '$NAME'").unwrap();
        assert_eq!(tokens.len(), 2);

        // Convert to string and verify $ is escaped
        if let Token::Word(w) = &tokens[1] {
            let s = quoted_word_to_string(w);
            assert!(s.contains("\\$") || s == "$NAME"); // Either escaped or literal
        }
    }

    #[test]
    fn test_double_quotes_with_expansion() {
        use crate::state::ShellState;

        let mut state =
            ShellState::with_storage("/tmp/vsh_test", Box::new(crate::journal::SimStorage::new()))
                .unwrap();
        state.set_variable("NAME", "Alice");

        // An external command: its argument is a typed word, expanded by
        // `word::expand_words`. `touch` is a builtin and would not take this
        // path, so the old form of this test never ran its external arm.
        let cmd = parse_command("wc \"file_$NAME\" \"a  $NAME\"x").unwrap();
        let Command::External { program, args, .. } = cmd else {
            panic!("Expected an external command");
        };
        assert_eq!(program, "wc");
        let expansion =
            crate::word::expand_words(&args, &mut state, crate::word::ProcessSubs::Refuse).unwrap();
        // The parameter is expanded, the quotes are removed, and the spaces
        // inside the quotes stay in one argument.
        assert_eq!(expansion.lossy_fields(), ["file_Alice", "a  Alicex"]);

        // The builtin still takes the older string form.
        match parse_command("touch \"file_$NAME\"").unwrap() {
            Command::Touch { path, .. } => {
                assert_eq!(expand_variables(&path, &state), "file_Alice");
            }
            other => panic!("Expected Touch, got {other:?}"),
        }
    }

    #[test]
    fn test_backslash_escaping_outside_quotes() {
        use crate::state::ShellState;

        let mut state =
            ShellState::with_storage("/tmp/vsh_test", Box::new(crate::journal::SimStorage::new()))
                .unwrap();
        state.set_variable("NAME", "Alice");

        // Test that \$ prevents expansion
        let result = expand_variables("\\$NAME", &state);
        assert_eq!(result, "$NAME");
    }

    #[test]
    fn test_backslash_in_double_quotes() {
        use crate::state::ShellState;

        let mut state =
            ShellState::with_storage("/tmp/vsh_test", Box::new(crate::journal::SimStorage::new()))
                .unwrap();
        state.set_variable("NAME", "Alice");

        // Test that \$ in double quotes prevents expansion
        let result = expand_variables("\"\\$NAME\"", &state);
        assert!(result.contains("$NAME"));
    }

    #[test]
    fn test_empty_quoted_strings() {
        let result = tokenize("echo '' \"\"");
        assert!(result.is_ok());
        let tokens = result.unwrap();
        // Should have at least echo token
        // Empty quoted strings may or may not create separate tokens
        assert!(!tokens.is_empty());
    }

    #[test]
    fn test_quotes_preserve_spaces() {
        let tokens = tokenize("echo \"one   two   three\"").unwrap();
        assert_eq!(tokens.len(), 2);

        if let Token::Word(w) = &tokens[1] {
            let s = quoted_word_to_string(w);
            // Should preserve internal spaces
            assert!(s.contains("   "));
        }
    }

    #[test]
    fn test_mixed_quotes() {
        let tokens = tokenize("echo 'Hello' \"World\"").unwrap();
        // Should have: echo, Hello, World (or combined)
        assert!(tokens.len() >= 2);
    }

    #[test]
    fn test_unclosed_single_quote_error() {
        let result = tokenize("echo 'hello");
        assert!(result.is_err());
        assert!(result.unwrap_err().to_string().contains("Unclosed"));
    }

    #[test]
    fn test_unclosed_double_quote_error() {
        let result = tokenize("echo \"hello");
        assert!(result.is_err());
        assert!(result.unwrap_err().to_string().contains("Unclosed"));
    }

    #[test]
    fn test_positional_param_expansion() {
        use crate::state::ShellState;

        let mut state =
            ShellState::with_storage("/tmp/vsh_test", Box::new(crate::journal::SimStorage::new()))
                .unwrap();
        state.set_positional_params(vec!["arg1".to_string(), "arg2".to_string()]);

        // Test $1 expansion
        assert_eq!(state.expand_variable("1"), "arg1");

        // Test $@ expansion
        assert_eq!(state.expand_variable("@"), "arg1 arg2");

        // Test $# expansion
        assert_eq!(state.expand_variable("#"), "2");
    }

    #[test]
    fn test_special_var_dollar_zero() {
        use crate::state::ShellState;

        let state =
            ShellState::with_storage("/tmp/vsh_test", Box::new(crate::journal::SimStorage::new()))
                .unwrap();

        // Test $0 expansion
        assert_eq!(state.expand_variable("0"), "vsh");
    }

    #[test]
    fn test_positional_param_in_command() {
        use crate::state::ShellState;

        let mut state =
            ShellState::with_storage("/tmp/vsh_test", Box::new(crate::journal::SimStorage::new()))
                .unwrap();
        state.set_positional_params(vec!["myfile".to_string()]);

        // Test using $1 in a command
        let cmd = parse_command("touch $1").unwrap();
        match cmd {
            Command::External { .. } | Command::Touch { .. } => {
                // After parsing, before execution, $1 should still be present
                // Expansion happens during execution
            }
            _ => {}
        }
    }

    #[test]
    fn test_comment_lines_rejected() {
        // Comments should be rejected as empty commands
        let result = parse_command("# this is a comment");
        assert!(result.is_err());

        let result = parse_command("   # comment with leading space");
        assert!(result.is_err());
    }

    // =========================================================================
    // Command Substitution Tests (Phase 6 M6)
    // =========================================================================

    #[test]
    fn test_command_sub_dollar_parse() {
        // Test $(cmd) parsing
        let tokens = tokenize("echo $(pwd)").unwrap();
        assert_eq!(tokens.len(), 2);

        if let Token::Word(w) = &tokens[1] {
            assert_eq!(w.parts.len(), 1);
            if let WordPart::CommandSub(cmd) = &w.parts[0] {
                assert_eq!(cmd, "pwd");
            } else {
                panic!("Expected CommandSub, got {:?}", w.parts[0]);
            }
        } else {
            panic!("Expected Word token");
        }
    }

    #[test]
    fn test_command_sub_backtick_parse() {
        // Test `cmd` parsing
        let tokens = tokenize("echo `date`").unwrap();
        assert_eq!(tokens.len(), 2);

        if let Token::Word(w) = &tokens[1] {
            if let WordPart::CommandSub(cmd) = &w.parts[0] {
                assert_eq!(cmd, "date");
            }
        }
    }

    #[test]
    fn test_command_sub_in_double_quotes() {
        // Command substitution should work inside double quotes
        let tokens = tokenize("echo \"Result: $(pwd)\"").unwrap();
        assert_eq!(tokens.len(), 2);

        if let Token::Word(w) = &tokens[1] {
            // Should have literal "Result: " and command sub
            assert!(!w.parts.is_empty());
            assert_eq!(w.quote_type, QuoteType::Double);
        }
    }

    #[test]
    fn test_command_sub_in_single_quotes() {
        // Command substitution should NOT work inside single quotes (literal)
        let tokens = tokenize("echo '$(pwd)'").unwrap();
        assert_eq!(tokens.len(), 2);

        if let Token::Word(w) = &tokens[1] {
            assert_eq!(w.quote_type, QuoteType::Single);
            // Should be literal text, not CommandSub
            if let WordPart::Literal(s) = &w.parts[0] {
                assert!(s.contains("$(pwd)") || s.contains("$"));
            }
        }
    }

    #[test]
    fn test_command_sub_nested_dollar() {
        // Test nested $(outer $(inner))
        let tokens = tokenize("echo $(echo $(echo nested))").unwrap();
        assert_eq!(tokens.len(), 2);

        if let Token::Word(w) = &tokens[1] {
            if let WordPart::CommandSub(cmd) = &w.parts[0] {
                // The nested command should be parsed as part of the outer command
                assert!(cmd.contains("$(echo nested)"));
            }
        }
    }

    #[test]
    fn test_command_sub_unclosed_dollar() {
        // Unclosed $( should be an error
        let result = tokenize("echo $(pwd");
        assert!(result.is_err());
        assert!(result.unwrap_err().to_string().contains("Unclosed"));
    }

    #[test]
    fn test_command_sub_unclosed_backtick() {
        // Unclosed ` should be an error
        let result = tokenize("echo `pwd");
        assert!(result.is_err());
        assert!(result.unwrap_err().to_string().contains("Unclosed"));
    }

    #[test]
    fn test_command_sub_empty() {
        // Empty command substitution should parse
        let tokens = tokenize("echo $()").unwrap();
        assert_eq!(tokens.len(), 2);

        if let Token::Word(w) = &tokens[1] {
            if let WordPart::CommandSub(cmd) = &w.parts[0] {
                assert_eq!(cmd, "");
            }
        }
    }

    #[test]
    fn test_command_sub_with_args() {
        // Command with arguments
        let tokens = tokenize("echo $(ls -la)").unwrap();
        assert_eq!(tokens.len(), 2);

        if let Token::Word(w) = &tokens[1] {
            if let WordPart::CommandSub(cmd) = &w.parts[0] {
                assert_eq!(cmd, "ls -la");
            }
        }
    }

    #[test]
    fn test_command_sub_multiple() {
        // Multiple command substitutions in one line
        let tokens = tokenize("echo $(pwd) $(date)").unwrap();
        assert_eq!(tokens.len(), 3);

        // First command sub
        if let Token::Word(w) = &tokens[1] {
            if let WordPart::CommandSub(cmd) = &w.parts[0] {
                assert_eq!(cmd, "pwd");
            }
        }

        // Second command sub
        if let Token::Word(w) = &tokens[2] {
            if let WordPart::CommandSub(cmd) = &w.parts[0] {
                assert_eq!(cmd, "date");
            }
        }
    }

    #[test]
    fn test_command_sub_mixed_with_variables() {
        // Mix of variables and command substitution
        let tokens = tokenize("echo $VAR $(pwd)").unwrap();
        assert_eq!(tokens.len(), 3);

        // Variable
        if let Token::Word(w) = &tokens[1] {
            if let WordPart::Variable(name) = &w.parts[0] {
                assert_eq!(name, "VAR");
            }
        }

        // Command sub
        if let Token::Word(w) = &tokens[2] {
            if let WordPart::CommandSub(cmd) = &w.parts[0] {
                assert_eq!(cmd, "pwd");
            }
        }
    }

    #[test]
    fn test_command_sub_backtick_escaped() {
        // Escaped backtick inside backtick command sub
        let tokens = tokenize("echo `echo \\`test\\``").unwrap();
        assert_eq!(tokens.len(), 2);

        if let Token::Word(w) = &tokens[1] {
            if let WordPart::CommandSub(cmd) = &w.parts[0] {
                assert!(cmd.contains("`test`"));
            }
        }
    }

    // ===== Process Substitution Tests =====

    #[test]
    fn test_process_sub_input_parse() {
        // Input process substitution: <(cmd)
        let tokens = tokenize("diff <(ls dir1) <(ls dir2)").unwrap();
        assert_eq!(tokens.len(), 3);

        // First arg: <(ls dir1)
        if let Token::Word(w) = &tokens[1] {
            assert_eq!(w.parts.len(), 1);
            if let WordPart::ProcessSub(sub_type, cmd) = &w.parts[0] {
                assert!(matches!(sub_type, ProcessSubType::Input));
                assert_eq!(cmd, "ls dir1");
            } else {
                panic!("Expected ProcessSub, got {:?}", w.parts[0]);
            }
        } else {
            panic!("Expected Word token");
        }

        // Second arg: <(ls dir2)
        if let Token::Word(w) = &tokens[2] {
            assert_eq!(w.parts.len(), 1);
            if let WordPart::ProcessSub(sub_type, cmd) = &w.parts[0] {
                assert!(matches!(sub_type, ProcessSubType::Input));
                assert_eq!(cmd, "ls dir2");
            } else {
                panic!("Expected ProcessSub, got {:?}", w.parts[0]);
            }
        } else {
            panic!("Expected Word token");
        }
    }

    #[test]
    fn test_process_sub_output_parse() {
        // Output process substitution: >(cmd)
        let tokens = tokenize("tee >(wc -l) >(grep pattern)").unwrap();
        assert_eq!(tokens.len(), 3);

        // First arg: >(wc -l)
        if let Token::Word(w) = &tokens[1] {
            assert_eq!(w.parts.len(), 1);
            if let WordPart::ProcessSub(sub_type, cmd) = &w.parts[0] {
                assert!(matches!(sub_type, ProcessSubType::Output));
                assert_eq!(cmd, "wc -l");
            } else {
                panic!("Expected ProcessSub, got {:?}", w.parts[0]);
            }
        } else {
            panic!("Expected Word token");
        }
    }

    #[test]
    fn test_process_sub_in_double_quotes() {
        // Process substitution in double quotes (should still parse)
        let tokens = tokenize("echo \"<(ls)\"").unwrap();
        assert_eq!(tokens.len(), 2);

        if let Token::Word(w) = &tokens[1] {
            assert_eq!(w.quote_type, QuoteType::Double);
            if let WordPart::ProcessSub(sub_type, cmd) = &w.parts[0] {
                assert!(matches!(sub_type, ProcessSubType::Input));
                assert_eq!(cmd, "ls");
            }
        }
    }

    #[test]
    fn test_process_sub_in_single_quotes() {
        // Process substitution in single quotes should be literal
        let tokens = tokenize("echo '<(ls)'").unwrap();
        assert_eq!(tokens.len(), 2);

        if let Token::Word(w) = &tokens[1] {
            assert_eq!(w.quote_type, QuoteType::Single);
            // In single quotes, should be parsed as literal
            if let WordPart::Literal(s) = &w.parts[0] {
                assert_eq!(s, "<(ls)");
            } else {
                panic!("Expected Literal in single quotes, got {:?}", w.parts[0]);
            }
        }
    }

    #[test]
    fn test_process_sub_unclosed_input() {
        // Unclosed <( should error
        let result = tokenize("diff <(ls dir1");
        assert!(result.is_err());
        let err = result.unwrap_err();
        assert!(err.to_string().contains("Unclosed process substitution"));
    }

    #[test]
    fn test_process_sub_unclosed_output() {
        // Unclosed >( should error
        let result = tokenize("tee >(wc -l");
        assert!(result.is_err());
        let err = result.unwrap_err();
        assert!(err.to_string().contains("Unclosed process substitution"));
    }

    #[test]
    fn test_process_sub_empty() {
        // Empty process substitution should parse
        let tokens = tokenize("cat <()").unwrap();
        assert_eq!(tokens.len(), 2);

        if let Token::Word(w) = &tokens[1] {
            if let WordPart::ProcessSub(_sub_type, cmd) = &w.parts[0] {
                assert_eq!(cmd, "");
            }
        }
    }

    #[test]
    fn test_process_sub_with_redirects() {
        // Process substitution with redirects inside
        let tokens = tokenize("cat <(ls > /tmp/out)").unwrap();
        assert_eq!(tokens.len(), 2);

        if let Token::Word(w) = &tokens[1] {
            if let WordPart::ProcessSub(_sub_type, cmd) = &w.parts[0] {
                assert_eq!(cmd, "ls > /tmp/out");
            }
        }
    }

    #[test]
    fn test_process_sub_nested_parens() {
        // Nested parentheses should track depth
        let tokens = tokenize("cat <(echo (test))").unwrap();
        assert_eq!(tokens.len(), 2);

        if let Token::Word(w) = &tokens[1] {
            if let WordPart::ProcessSub(_sub_type, cmd) = &w.parts[0] {
                assert_eq!(cmd, "echo (test)");
            }
        }
    }

    #[test]
    fn test_process_sub_vs_redirect() {
        // < followed by non-( should be redirect, not process sub
        let tokens = tokenize("cat < input.txt").unwrap();
        assert_eq!(tokens.len(), 3);
        assert!(matches!(tokens[1], Token::InputRedirect));

        // <( should be process sub
        let tokens2 = tokenize("cat <(echo test)").unwrap();
        assert_eq!(tokens2.len(), 2);
        if let Token::Word(w) = &tokens2[1] {
            assert!(matches!(w.parts[0], WordPart::ProcessSub(_, _)));
        }
    }

    // =========================================================================
    // Control Structure Tests
    // =========================================================================

    #[test]
    fn test_parse_if_then_fi() {
        let cmd = parse_command("if [ -f test.txt ]; then echo found; fi").unwrap();
        match cmd {
            Command::If {
                condition,
                then_body,
                elif_parts,
                else_body,
            } => {
                // Condition should be a bracket test
                assert!(matches!(*condition, Command::Bracket { .. }));
                assert_eq!(then_body.len(), 1);
                assert!(elif_parts.is_empty());
                assert!(else_body.is_none());
            }
            _ => panic!("Expected If command, got {:?}", cmd),
        }
    }

    #[test]
    fn test_parse_if_then_else_fi() {
        let cmd = parse_command("if [ -d /tmp ]; then echo yes; else echo no; fi").unwrap();
        match cmd {
            Command::If {
                condition,
                then_body,
                elif_parts,
                else_body,
            } => {
                assert!(matches!(*condition, Command::Bracket { .. }));
                assert_eq!(then_body.len(), 1);
                assert!(elif_parts.is_empty());
                assert!(else_body.is_some());
                assert_eq!(else_body.unwrap().len(), 1);
            }
            _ => panic!("Expected If command"),
        }
    }

    #[test]
    fn test_parse_if_elif_else_fi() {
        let cmd = parse_command(
            "if [ $x -eq 1 ]; then echo one; elif [ $x -eq 2 ]; then echo two; else echo other; fi",
        )
        .unwrap();
        match cmd {
            Command::If {
                then_body,
                elif_parts,
                else_body,
                ..
            } => {
                assert_eq!(then_body.len(), 1);
                assert_eq!(elif_parts.len(), 1);
                assert!(else_body.is_some());
            }
            _ => panic!("Expected If command"),
        }
    }

    #[test]
    fn test_parse_while_do_done() {
        let cmd = parse_command("while [ $i -lt 10 ]; do echo $i; done").unwrap();
        match cmd {
            Command::WhileLoop { condition, body } => {
                assert!(matches!(*condition, Command::Bracket { .. }));
                assert_eq!(body.len(), 1);
            }
            _ => panic!("Expected WhileLoop command"),
        }
    }

    #[test]
    fn test_parse_until_do_done() {
        let cmd = parse_command("until true; do echo waiting; done").unwrap();
        match cmd {
            Command::UntilLoop { condition, body } => {
                assert!(matches!(*condition, Command::True));
                assert_eq!(body.len(), 1);
            }
            _ => panic!("Expected UntilLoop command"),
        }
    }

    #[test]
    fn test_parse_for_in_do_done() {
        let cmd = parse_command("for x in a b c; do echo $x; done").unwrap();
        match cmd {
            Command::ForLoop { var, words, body } => {
                assert_eq!(var, "x");
                assert_eq!(words, vec!["a", "b", "c"]);
                assert_eq!(body.len(), 1);
            }
            _ => panic!("Expected ForLoop command"),
        }
    }

    #[test]
    fn test_parse_case_esac() {
        let cmd =
            parse_command("case $x in a) echo a;; b|c) echo bc;; *) echo default;; esac").unwrap();
        match cmd {
            Command::CaseStatement { word, arms } => {
                assert_eq!(word, "$x");
                assert_eq!(arms.len(), 3);
                assert_eq!(arms[0].patterns, vec!["a"]);
                assert_eq!(arms[1].patterns, vec!["b", "c"]);
                assert_eq!(arms[2].patterns, vec!["*"]);
            }
            _ => panic!("Expected CaseStatement command"),
        }
    }

    #[test]
    fn test_if_missing_fi() {
        let result = parse_command("if [ -f test.txt ]; then echo yes");
        assert!(result.is_err());
        assert!(result.unwrap_err().to_string().contains("fi"));
    }

    #[test]
    fn test_while_missing_done() {
        let result = parse_command("while true; do echo loop");
        assert!(result.is_err());
        assert!(result.unwrap_err().to_string().contains("done"));
    }

    #[test]
    fn test_split_semicolons_keyword_aware() {
        // Should NOT split inside an if...fi
        let segments = split_on_semicolons("if true; then echo yes; fi; echo after");
        // Should be 2 segments: "if true; then echo yes; fi" and " echo after"
        assert_eq!(segments.len(), 2);
        assert!(segments[0].contains("if"));
        assert!(segments[0].contains("fi"));
        assert!(segments[1].trim() == "echo after");
    }

    #[test]
    fn test_is_incomplete_control_structure() {
        assert!(is_incomplete_control_structure("if true; then"));
        assert!(is_incomplete_control_structure("while true; do"));
        assert!(is_incomplete_control_structure("for x in a b c; do"));
        assert!(!is_incomplete_control_structure(
            "if true; then echo yes; fi"
        ));
        assert!(!is_incomplete_control_structure(
            "while true; do echo yes; done"
        ));
        assert!(!is_incomplete_control_structure("echo hello"));
    }
}

/// Process here document content: strip tabs if needed, expand if needed
pub fn process_heredoc_content(
    content: &str,
    strip_tabs: bool,
    expand: bool,
    state: &mut crate::state::ShellState,
) -> Result<String> {
    let mut processed = String::new();

    for line in content.lines() {
        let line_to_add = if strip_tabs {
            line.trim_start_matches('\t')
        } else {
            line
        };

        if expand {
            // Perform variable expansion, command substitution, arithmetic
            let expanded = expand_with_command_sub(line_to_add, state)?;
            processed.push_str(&expanded);
        } else {
            processed.push_str(line_to_add);
        }
        processed.push('\n');
    }

    // Remove trailing newline if content didn't end with one
    if !content.ends_with('\n') && processed.ends_with('\n') {
        processed.pop();
    }

    Ok(processed)
}

/// Fill in here document content after reading from input
pub fn fill_heredoc_content(
    cmd: &mut Command,
    heredoc_contents: &[(String, String)], // (delimiter, content) pairs
) -> Result<()> {
    // Find redirections that need content filled
    let redirects = match cmd {
        Command::External { redirects, .. } => redirects,
        Command::Mkdir { redirects, .. }
        | Command::Rmdir { redirects, .. }
        | Command::Touch { redirects, .. }
        | Command::Rm { redirects, .. }
        | Command::Cp { redirects, .. }
        | Command::Mv { redirects, .. }
        | Command::Ln { redirects, .. }
        | Command::Chmod { redirects, .. }
        | Command::Chown { redirects, .. }
        | Command::Ls { redirects, .. }
        | Command::Pwd { redirects, .. }
        | Command::Echo { redirects, .. }
        | Command::Read { redirects, .. }
        | Command::Pipeline { redirects, .. } => redirects,
        _ => return Ok(()), // No redirects (Cd, Undo, History, etc.)
    };

    let mut heredoc_index = 0;
    for redirect in redirects.iter_mut() {
        if let Redirection::HereDoc {
            ref mut content, ..
        } = redirect
        {
            if heredoc_index < heredoc_contents.len() {
                *content = heredoc_contents[heredoc_index].1.clone();
                heredoc_index += 1;
            }
        }
    }

    Ok(())
}

/// Check if command contains here documents and extract delimiters
pub fn extract_heredoc_delimiters(input: &str) -> Result<Vec<String>> {
    let mut delimiters = Vec::new();
    let tokens = tokenize(input)?;

    for i in 0..tokens.len() {
        if matches!(tokens[i], Token::HereDoc | Token::HereDocDash) && i + 1 < tokens.len() {
            if let Token::Word(ref word) = tokens[i + 1] {
                let delimiter = quoted_word_to_string(word);
                // Remove quotes if present
                let clean = delimiter.trim_matches(|c| c == '\'' || c == '"');
                delimiters.push(clean.to_string());
            }
        }
    }

    Ok(delimiters)
}

#[cfg(test)]
mod heredoc_tests {
    use super::*;

    #[test]
    fn test_process_heredoc_literal() {
        let mut state = crate::state::ShellState::with_storage(
            "/tmp",
            Box::new(crate::journal::SimStorage::new()),
        )
        .unwrap();
        let content = "Line 1\nLine 2\nLine 3";

        let processed = process_heredoc_content(content, false, false, &mut state).unwrap();
        // Content without trailing newline adds newlines for each line
        assert_eq!(processed, "Line 1\nLine 2\nLine 3");
    }

    #[test]
    fn test_process_heredoc_with_expansion() {
        let mut state = crate::state::ShellState::with_storage(
            "/tmp",
            Box::new(crate::journal::SimStorage::new()),
        )
        .unwrap();
        state.set_variable("name", "World");

        let content = "Hello $name\nResult: $((5 + 3))";

        let processed = process_heredoc_content(content, false, true, &mut state).unwrap();
        assert_eq!(processed, "Hello World\nResult: 8");
    }

    #[test]
    fn test_process_heredoc_strip_tabs() {
        let mut state = crate::state::ShellState::with_storage(
            "/tmp",
            Box::new(crate::journal::SimStorage::new()),
        )
        .unwrap();
        let content = "\tLine 1\n\t\tLine 2\n\t\t\tLine 3";

        let processed = process_heredoc_content(content, true, false, &mut state).unwrap();
        // <<- strips ALL leading tabs from each line
        assert_eq!(processed, "Line 1\nLine 2\nLine 3");
    }

    #[test]
    fn test_tokenize_herestring() {
        let tokens = tokenize("cat <<<word").unwrap();
        assert_eq!(tokens.len(), 3);
        assert!(matches!(tokens[1], Token::HereString));
    }

    #[test]
    fn test_tokenize_heredoc() {
        let tokens = tokenize("cat <<EOF").unwrap();
        assert_eq!(tokens.len(), 3);
        assert!(matches!(tokens[1], Token::HereDoc));
    }

    #[test]
    fn test_tokenize_heredoc_dash() {
        let tokens = tokenize("cat <<-EOF").unwrap();
        assert_eq!(tokens.len(), 3);
        assert!(matches!(tokens[1], Token::HereDocDash));
    }

    #[test]
    fn test_extract_heredoc_delimiters() {
        let delimiters = extract_heredoc_delimiters("cat <<EOF").unwrap();
        assert_eq!(delimiters, vec!["EOF"]);

        let delimiters2 = extract_heredoc_delimiters("cat <<'EOF'").unwrap();
        assert_eq!(delimiters2, vec!["EOF"]);

        let delimiters3 = extract_heredoc_delimiters("cmd <<END1 arg <<END2").unwrap();
        assert_eq!(delimiters3, vec!["END1", "END2"]);
    }
}

#[cfg(test)]
mod job_control_tests {
    use super::*;

    #[test]
    fn test_tokenize_background() {
        let tokens = tokenize("sleep 10 &").unwrap();
        assert_eq!(tokens.len(), 3);
        assert!(matches!(tokens[2], Token::Background));
    }

    #[test]
    fn test_parse_background_job() {
        let cmd = parse_command("sleep 10 &").unwrap();
        match cmd {
            Command::External {
                program,
                args,
                background,
                ..
            } => {
                assert_eq!(program, "sleep");
                assert_eq!(args, vec!["10"]);
                assert!(background);
            }
            _ => panic!("Expected External command"),
        }
    }

    #[test]
    fn test_parse_jobs_command() {
        let cmd = parse_command("jobs").unwrap();
        match cmd {
            Command::Jobs { long } => {
                assert!(!long);
            }
            _ => panic!("Expected Jobs command"),
        }
    }

    #[test]
    fn test_parse_jobs_long() {
        let cmd = parse_command("jobs -l").unwrap();
        match cmd {
            Command::Jobs { long } => {
                assert!(long);
            }
            _ => panic!("Expected Jobs command"),
        }
    }

    #[test]
    fn test_parse_fg_no_spec() {
        let cmd = parse_command("fg").unwrap();
        match cmd {
            Command::Fg { job_spec } => {
                assert!(job_spec.is_none());
            }
            _ => panic!("Expected Fg command"),
        }
    }

    #[test]
    fn test_parse_fg_with_spec() {
        let cmd = parse_command("fg %1").unwrap();
        match cmd {
            Command::Fg { job_spec } => {
                assert_eq!(job_spec, Some("%1".to_string()));
            }
            _ => panic!("Expected Fg command"),
        }
    }

    #[test]
    fn test_parse_bg_no_spec() {
        let cmd = parse_command("bg").unwrap();
        match cmd {
            Command::Bg { job_spec } => {
                assert!(job_spec.is_none());
            }
            _ => panic!("Expected Bg command"),
        }
    }

    #[test]
    fn test_parse_kill_default_signal() {
        let cmd = parse_command("kill %1").unwrap();
        match cmd {
            Command::Kill { signal, job_spec } => {
                assert_eq!(job_spec, "%1");
                assert!(signal.is_none());
            }
            _ => panic!("Expected Kill command"),
        }
    }

    #[test]
    fn test_parse_kill_with_signal() {
        let cmd = parse_command("kill -9 %1").unwrap();
        match cmd {
            Command::Kill { signal, job_spec } => {
                assert_eq!(job_spec, "%1");
                assert_eq!(signal, Some("-9".to_string()));
            }
            _ => panic!("Expected Kill command"),
        }
    }

    #[test]
    fn test_parse_logical_and() {
        let cmd = parse_command("mkdir foo && touch bar").unwrap();
        match cmd {
            Command::LogicalOp {
                operator,
                left,
                right,
            } => {
                assert_eq!(operator, LogicalOperator::And);
                assert!(matches!(*left, Command::Mkdir { .. }));
                assert!(matches!(*right, Command::Touch { .. }));
            }
            _ => panic!("Expected LogicalOp command"),
        }
    }

    #[test]
    fn test_parse_logical_or() {
        let cmd = parse_command("test -f file.txt || touch file.txt").unwrap();
        match cmd {
            Command::LogicalOp {
                operator,
                left,
                right,
            } => {
                assert_eq!(operator, LogicalOperator::Or);
                assert!(matches!(*left, Command::Test { .. }));
                assert!(matches!(*right, Command::Touch { .. }));
            }
            _ => panic!("Expected LogicalOp command"),
        }
    }

    #[test]
    fn test_parse_mixed_logical_operators_left_associative() {
        let cmd = parse_command("test -f file && echo yes || echo no").unwrap();
        match cmd {
            Command::LogicalOp {
                operator: LogicalOperator::Or,
                left,
                right,
            } => {
                assert!(matches!(*right, Command::Echo { .. }));
                match *left {
                    Command::LogicalOp {
                        operator: LogicalOperator::And,
                        left,
                        right,
                    } => {
                        assert!(matches!(*left, Command::Test { .. }));
                        assert!(matches!(*right, Command::Echo { .. }));
                    }
                    other => panic!("Expected left-associated && expression, got {other:?}"),
                }
            }
            other => panic!("Expected outer || expression, got {other:?}"),
        }
    }

    #[test]
    fn test_parse_three_logical_operators_left_associative() {
        let cmd = parse_command("true || false && true || false").unwrap();
        match cmd {
            Command::LogicalOp {
                operator: LogicalOperator::Or,
                left,
                right,
            } => {
                assert!(matches!(*right, Command::False));
                match *left {
                    Command::LogicalOp {
                        operator: LogicalOperator::And,
                        left,
                        right,
                    } => {
                        assert!(matches!(*right, Command::True));
                        assert!(matches!(
                            *left,
                            Command::LogicalOp {
                                operator: LogicalOperator::Or,
                                ..
                            }
                        ));
                    }
                    other => panic!("Expected middle && expression, got {other:?}"),
                }
            }
            other => panic!("Expected outer || expression, got {other:?}"),
        }
    }

    #[test]
    fn test_tokenize_and_operator() {
        let tokens = tokenize("cmd1 && cmd2").unwrap();
        assert_eq!(tokens.len(), 3);
        assert!(matches!(tokens[1], Token::And));
    }

    #[test]
    fn test_tokenize_or_operator() {
        let tokens = tokenize("cmd1 || cmd2").unwrap();
        assert_eq!(tokens.len(), 3);
        assert!(matches!(tokens[1], Token::Or));
    }
}

#[cfg(test)]
mod semicolon_tests {
    use super::*;

    #[test]
    fn test_simple_semicolon_split() {
        let parts = split_on_semicolons("echo hello; echo world");
        assert_eq!(parts, vec!["echo hello", " echo world"]);
    }

    #[test]
    fn test_no_semicolon() {
        let parts = split_on_semicolons("echo hello world");
        assert_eq!(parts, vec!["echo hello world"]);
    }

    #[test]
    fn test_multiple_semicolons() {
        let parts = split_on_semicolons("a; b; c; d");
        assert_eq!(parts, vec!["a", " b", " c", " d"]);
    }

    #[test]
    fn test_semicolon_in_single_quotes() {
        let parts = split_on_semicolons("echo 'hello; world'");
        assert_eq!(parts, vec!["echo 'hello; world'"]);
    }

    #[test]
    fn test_semicolon_in_double_quotes() {
        let parts = split_on_semicolons("echo \"hello; world\"");
        assert_eq!(parts, vec!["echo \"hello; world\""]);
    }

    #[test]
    fn test_escaped_semicolon() {
        let parts = split_on_semicolons("echo hello\\; world");
        assert_eq!(parts, vec!["echo hello\\; world"]);
    }

    #[test]
    fn test_semicolon_in_command_substitution() {
        let parts = split_on_semicolons("echo $(echo a; echo b)");
        assert_eq!(parts, vec!["echo $(echo a; echo b)"]);
    }

    #[test]
    fn test_trailing_semicolon() {
        let parts = split_on_semicolons("echo hello;");
        assert_eq!(parts, vec!["echo hello", ""]);
    }

    #[test]
    fn test_empty_between_semicolons() {
        let parts = split_on_semicolons("echo a;; echo b");
        assert_eq!(parts, vec!["echo a", "", " echo b"]);
    }

    #[test]
    fn test_semicolon_only() {
        let parts = split_on_semicolons(";");
        assert_eq!(parts, vec!["", ""]);
    }
}

#[cfg(test)]
mod typed_word_tests {
    use super::*;
    use proptest::prelude::*;

    fn typed_words(input: &str) -> Vec<Word> {
        tokenize(input)
            .unwrap()
            .into_iter()
            .filter_map(|t| match t {
                Token::Word(w) => Some(w.typed),
                _ => None,
            })
            .collect()
    }

    fn word(parts: &[(&str, Quote)]) -> Word {
        let mut w = Word::new();
        for (text, quote) in parts {
            w.push_str(text, *quote);
        }
        w
    }

    #[test]
    fn the_tokenizer_records_the_quoting_of_each_piece() {
        assert_eq!(
            typed_words("echo '*'x\\?\"a $V\"*"),
            vec![Word::literal("echo"), {
                let mut w = word(&[("*", Quote::Single), ("x", Quote::None)]);
                w.push_char('?', Quote::Backslash);
                w.push_str("a ", Quote::Double);
                w.push_parameter("V".into(), false, Quote::Double);
                w.push_char('*', Quote::None);
                w
            }]
        );
    }

    #[test]
    fn arithmetic_expansion_is_one_command_substitution_piece() {
        let mut expected = Word::new();
        expected.push_command_sub("(1+(2*3))".into(), Quote::None);
        expected.push_char('x', Quote::None);
        assert_eq!(typed_words("$((1+(2*3)))x"), vec![expected]);
    }

    /// One literal piece: (text, quoting). Characters are limited to those
    /// the tokenizer reads literally in each quoting.
    fn piece() -> impl Strategy<Value = (String, Quote)> {
        prop_oneof![
            "[a-z0-9._/*?-]{1,4}".prop_map(|s| (s, Quote::None)),
            "[a-z *?$\"\\\\]{1,4}".prop_map(|s| (s, Quote::Single)),
            "[a-z '*?$\"\\\\]{1,4}".prop_map(|s| (s, Quote::Double)),
            "[a-z*?$'\"\\\\ ]".prop_map(|s| (s, Quote::Backslash)),
        ]
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(256))]

        /// `Display` writes a word as source that tokenizes back to the
        /// same word, so the quoting survives a round trip.
        #[test]
        fn display_then_tokenize_gives_the_same_word(pieces in prop::collection::vec(piece(), 1..6)) {
            let mut w = Word::new();
            for (text, quote) in &pieces {
                w.push_str(text, *quote);
            }
            let source = w.to_string();
            prop_assert_eq!(typed_words(&source), vec![w], "source: {}", source);
        }
    }
}
