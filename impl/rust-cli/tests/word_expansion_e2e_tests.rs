// SPDX-License-Identifier: MPL-2.0
// Copyright (c) Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
//! End-to-end tests for argument glob expansion, run through the `vsh` binary.
//!
//! Before the word-expansion stage (`vsh::word`), globs were expanded only
//! for external commands that also had a redirection: `wc -c *.txt` passed
//! `*.txt` to `wc`, pipelines and `echo` never expanded, and quoted patterns
//! reached the program with a stray backslash (`echo '*.txt'` printed
//! `\*.txt`). Each test runs `vsh -c` in a directory holding `a.txt`,
//! `b.txt` and `c.log`.

use std::path::Path;
use std::process::{Command, Output};

use tempfile::TempDir;

fn fixture() -> TempDir {
    let dir = TempDir::new().unwrap();
    for name in ["a.txt", "b.txt", "c.log"] {
        std::fs::write(dir.path().join(name), b"").unwrap();
    }
    dir
}

fn vsh(dir: &Path, script: &str) -> Output {
    Command::new(env!("CARGO_BIN_EXE_vsh"))
        .arg("-c")
        .arg(script)
        .current_dir(dir)
        .output()
        .expect("vsh runs")
}

fn stdout(dir: &Path, script: &str) -> String {
    let out = vsh(dir, script);
    assert!(
        out.status.success(),
        "`{script}` failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout).unwrap()
}

/// The lines of `text` with runs of white space made one space, so the column
/// padding of `wc` does not matter.
fn rows(text: &str) -> Vec<String> {
    text.lines()
        .map(|line| line.split_whitespace().collect::<Vec<_>>().join(" "))
        .collect()
}

#[test]
fn external_command_without_redirect_gets_the_matches() {
    let dir = fixture();
    assert_eq!(
        rows(&stdout(dir.path(), "wc -c *.txt")),
        ["0 a.txt", "0 b.txt", "0 total"]
    );
}

#[test]
fn external_command_with_redirect_gets_the_matches() {
    let dir = fixture();
    stdout(dir.path(), "wc -c *.txt > out.wc");
    assert_eq!(
        rows(&std::fs::read_to_string(dir.path().join("out.wc")).unwrap()),
        ["0 a.txt", "0 b.txt", "0 total"]
    );
}

#[test]
fn every_pipeline_stage_gets_the_matches() {
    let dir = fixture();
    assert_eq!(stdout(dir.path(), "ls *.txt | wc -l").trim(), "2");
    assert_eq!(stdout(dir.path(), "printf '%s\\n' *.log | cat"), "c.log\n");
}

#[test]
fn builtin_echo_gets_the_matches() {
    let dir = fixture();
    assert_eq!(stdout(dir.path(), "echo *.txt"), "a.txt b.txt\n");
    assert_eq!(stdout(dir.path(), "echo -n *.log"), "c.log");
}

#[test]
fn quoted_patterns_stay_literal_without_a_backslash() {
    let dir = fixture();
    assert_eq!(stdout(dir.path(), "echo '*.txt'"), "*.txt\n");
    assert_eq!(stdout(dir.path(), "echo \"*.txt\""), "*.txt\n");
    assert_eq!(stdout(dir.path(), "echo \\*.txt"), "*.txt\n");
    assert_eq!(
        stdout(dir.path(), "printf '%s\\n' '*.txt' \"*.txt\" \\*.txt"),
        "*.txt\n*.txt\n*.txt\n"
    );
    assert_eq!(
        stdout(dir.path(), "printf '%s\\n' '*.txt' | cat"),
        "*.txt\n"
    );
}

#[test]
fn a_pattern_that_matches_nothing_is_passed_literally() {
    let dir = fixture();
    assert_eq!(stdout(dir.path(), "echo *.none"), "*.none\n");
    assert_eq!(stdout(dir.path(), "printf '%s\\n' *.none"), "*.none\n");
    assert_eq!(
        stdout(dir.path(), "printf '%s\\n' *.none > out.none; cat out.none"),
        "*.none\n"
    );
}

#[test]
fn a_partly_quoted_word_globs_only_its_unquoted_part() {
    let dir = fixture();
    std::fs::write(dir.path().join("*x.txt"), b"").unwrap();
    std::fs::write(dir.path().join("ax.txt"), b"").unwrap();
    assert_eq!(stdout(dir.path(), "echo '*'x.*"), "*x.txt\n");
    assert_eq!(stdout(dir.path(), "echo *x.*"), "*x.txt ax.txt\n");
}

#[test]
fn braces_expand_unquoted_and_stay_literal_quoted() {
    let dir = fixture();
    assert_eq!(stdout(dir.path(), "echo a{1,2} '{a,b}'"), "a1 a2 {a,b}\n");
}

#[test]
fn function_arguments_get_the_matches() {
    let dir = fixture();
    assert_eq!(
        stdout(dir.path(), "f() { echo \"$#:$1:$2\"; }; f *.txt"),
        "2:a.txt:b.txt\n"
    );
}

// Regressions from the review of #242. Each of these once panicked, hung or
// gave the wrong arguments.

#[test]
fn non_ascii_text_does_not_hang_or_panic() {
    let dir = fixture();
    // The statement splitter looped for ever on an unquoted non-ASCII letter.
    assert_eq!(stdout(dir.path(), "echo é"), "é\n");
    assert_eq!(stdout(dir.path(), "if true; then echo ünï; fi"), "ünï\n");
    // Brace expansion sliced the word at a character count.
    assert_eq!(stdout(dir.path(), "echo 'é'{a,b}"), "éa éb\n");
    // So did `${...}`.
    assert_eq!(
        stdout(dir.path(), "é=1; echo ${é} ${é:-f} ${u:-é} ${#é}"),
        "1 1 é 1\n"
    );
}

#[test]
fn a_quoted_parenthesis_does_not_end_a_command_substitution() {
    let dir = fixture();
    assert_eq!(stdout(dir.path(), "echo $(echo ')')"), ")\n");
    assert_eq!(
        stdout(dir.path(), "echo $(echo \"(\") $(echo \\))"),
        "( )\n"
    );
    assert_eq!(
        stdout(dir.path(), "echo $(echo $(echo a)) $((1+(2*3)))"),
        "a 7\n"
    );
}

#[test]
fn a_quoted_hyphen_in_a_bracket_is_not_a_range() {
    let dir = fixture();
    for name in ["-.txt", "m.txt", "z.txt"] {
        std::fs::write(dir.path().join(name), b"").unwrap();
    }
    assert_eq!(
        stdout(dir.path(), "echo [a'-'z]*.txt"),
        "-.txt a.txt z.txt\n"
    );
    assert_eq!(
        stdout(dir.path(), "echo [a-z]*.txt"),
        "a.txt b.txt m.txt z.txt\n"
    );
}

#[test]
fn a_tilde_with_a_quoted_prefix_is_not_expanded() {
    let dir = fixture();
    assert_eq!(stdout(dir.path(), "echo ~'local'/x"), "~local/x\n");
}

#[test]
fn a_parameter_before_a_quoted_literal_keeps_its_name_in_a_list() {
    let dir = fixture();
    assert_eq!(
        stdout(dir.path(), "A=x; echo $A''suffix '$A' \"$A\"b && true"),
        "xsuffix $A xb\n"
    );
    assert_eq!(stdout(dir.path(), "A=x; echo $A''suffix"), "xsuffix\n");
}

#[test]
fn a_substring_length_past_the_end_gives_the_rest() {
    let dir = fixture();
    assert_eq!(
        stdout(
            dir.path(),
            "X=abcdef; echo ${X:2:18446744073709551615} ${X:1:2}"
        ),
        "cdef bc\n"
    );
}

#[test]
fn a_mixed_quote_word_keeps_its_quoting_in_a_list() {
    let dir = fixture();
    std::fs::write(dir.path().join("*x.txt"), b"").unwrap();
    std::fs::write(dir.path().join("ax.txt"), b"").unwrap();
    // The operands of && were written back with one quoting for the whole
    // word, so the unquoted `.*` stopped being a pattern.
    assert_eq!(stdout(dir.path(), "echo '*'x.* && true"), "*x.txt\n");
    assert_eq!(stdout(dir.path(), "false || echo *x.*"), "*x.txt ax.txt\n");
    assert_eq!(stdout(dir.path(), "echo '*.txt' && true"), "*.txt\n");
}

#[cfg(unix)]
#[test]
fn an_external_command_gets_the_exact_bytes_of_a_matched_name() {
    use std::os::unix::ffi::OsStrExt;
    let dir = fixture();
    let name = std::ffi::OsStr::from_bytes(b"bad\xff.bin");
    if std::fs::write(dir.path().join(name), b"12345").is_err() {
        return; // this file system refuses names that are not UTF-8
    }
    // A lossy name would not exist, and `cat` would fail.
    assert_eq!(stdout(dir.path(), "cat *.bin"), "12345");
    assert_eq!(stdout(dir.path(), "cat *.bin | cat"), "12345");
}

#[test]
fn a_later_pipeline_stage_gets_the_matches() {
    let dir = fixture();
    let out = stdout(dir.path(), "printf '' | wc -c *.txt");
    assert_eq!(rows(&out), ["0 a.txt", "0 b.txt", "0 total"]);
}

/// A `${...}` inside the word of another ends where its own `}` is, as in
/// bash: `${O:-${I}}` gave `ok}`, because the outer reference stopped at the
/// first `}`. Only `${` opens a level; a bare `{` does not, so
/// `${O:-a{b}c}` is the default `a{b` followed by `c}` (bash prints `a{bc}`).
#[test]
fn a_parameter_inside_the_default_of_another_ends_at_its_own_brace() {
    let dir = fixture();
    assert_eq!(stdout(dir.path(), "O=; I=ok; echo ${O:-${I}}"), "ok\n");
    assert_eq!(stdout(dir.path(), "O=; I=ok; echo \"${O:-${I}}\""), "ok\n");
    assert_eq!(stdout(dir.path(), "O=; I=ok; echo ${O:-${#I}}"), "2\n");
    assert_eq!(
        stdout(dir.path(), "A=; B=; C=deep; echo ${A:-${B:-${C}}}"),
        "deep\n"
    );
    assert_eq!(stdout(dir.path(), "O=; echo ${O:-a{b}c}"), "a{bc}\n");
}
