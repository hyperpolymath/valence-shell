// SPDX-License-Identifier: MPL-2.0
// Copyright (c) Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
//! Security Tests - Layer 9
//!
//! Tests for security vulnerabilities:
//! - Command injection
//! - Path traversal
//! - Input validation
//! - Resource exhaustion
//! - Access control

mod fixtures;

use fixtures::tempfile::TempDir;
use proptest::prelude::*;
use std::fs;
use vsh::parser::parse_command;
use vsh::state::ShellState;

// ============================================================
// Command Injection Tests
// ============================================================

#[test]
fn security_no_command_injection_via_path() {
    let temp = TempDir::new().unwrap();
    let mut state = ShellState::new(temp.path().to_str().unwrap()).unwrap();

    // Attempt command injection via path
    let malicious_paths = vec![
        "; rm -rf /",
        "$(rm -rf /)",
        "`rm -rf /`",
        "| cat /etc/passwd",
        "& sleep 100",
    ];

    for malicious_path in malicious_paths {
        // Should either fail to parse or treat as literal path
        let result = vsh::commands::mkdir(&mut state, malicious_path, true);

        // mkdir should fail (invalid path) but should NOT execute the injection
        // The key is: should not execute rm, cat, or sleep
        if result.is_ok() {
            // If it succeeded, verify it created a literal directory with that name
            let created_path = state.root.join(malicious_path);
            assert!(
                created_path.exists(),
                "Should create literal path, not execute command"
            );
        }
    }
}

#[test]
fn security_no_shell_metacharacter_execution() {
    let _temp = TempDir::new().unwrap();

    // Parse commands with shell metacharacters
    let test_cases = vec![
        ("mkdir foo; rm -rf /", "Should not execute rm"),
        ("touch file && cat /etc/passwd", "Should not execute cat"),
        (
            "mkdir test | grep test",
            "Should parse as pipeline, not execute",
        ),
    ];

    for (input, expected_behavior) in test_cases {
        let result = parse_command(input);

        // Should either fail to parse or parse correctly (not blindly execute)
        if let Ok(cmd) = result {
            // If it parses, verify the command structure is correct
            // (e.g., pipeline, logical op, not external shell execution)
            println!("Parsed: {:?} - {}", cmd, expected_behavior);
        }
    }
}

// ============================================================
// Path Traversal Tests
// ============================================================

#[test]
fn security_path_traversal_protection() {
    let temp = TempDir::new().unwrap();
    let mut state = ShellState::new(temp.path().to_str().unwrap()).unwrap();

    // Attempt path traversal
    let traversal_attempts = vec![
        "../etc/passwd",
        "../../root",
        "./../../etc",
        "foo/../../etc",
    ];

    for attempt in traversal_attempts {
        // mkdir should validate paths and prevent traversal outside sandbox
        let result = vsh::commands::mkdir(&mut state, attempt, true);

        // Should either fail OR resolve to a safe path within sandbox
        if result.is_ok() {
            // If successful, verify the resolved path is within the sandbox.
            let resolved = state.resolve_path(attempt);
            let canonical = fs::canonicalize(&resolved).unwrap();

            // ShellState canonicalizes the root. On macOS, raw temp paths under
            // /var canonicalize to /private/var, so use the same root identity
            // as the implementation.
            assert!(
                canonical.starts_with(&state.root),
                "Path traversal detected: {:?} escaped sandbox",
                canonical
            );
        }
    }
}

// ============================================================
// Path traversal containment — property test for frontier A-12
// ============================================================
//
// The headline theorem `PathTraversal.path_traversal_containment` in
// `proofs/lean4/PathTraversal.lean` proves the containment invariant for
// arbitrary component sequences *in the Lean model of the normaliser*. It does
// not prove anything about the Rust code: the correspondence between the Lean
// model and `resolve_path` is not mechanically established. This property test
// is the Rust-side evidence for that correspondence, not a proof of it:
// regardless of how many `..` / `.` / normal components appear (or in what
// order), `resolve_path` always returns a `PathBuf` that starts with the
// sandbox root.
//
// Regression-guard for the 2026-02-12 CVE-class audit fix
// (`resolve_path("../../etc/passwd")` previously escaped the sandbox).

/// Generate a single path component as a string fragment.
/// Mix of `..`, `.`, and short normal names to exercise every branch
/// of the normaliser loop.
fn component_strategy() -> impl Strategy<Value = String> {
    prop_oneof![
        Just("..".to_string()),
        Just(".".to_string()),
        "[a-zA-Z0-9_-]{1,8}".prop_map(|s| s),
    ]
}

/// Build a path string from a sequence of components, with optional
/// leading slash to exercise the absolute-path strip.
fn path_strategy() -> impl Strategy<Value = String> {
    (
        any::<bool>(),
        prop::collection::vec(component_strategy(), 0..20),
    )
        .prop_map(|(absolute, parts)| {
            let joined = parts.join("/");
            if absolute {
                format!("/{}", joined)
            } else {
                joined
            }
        })
}

proptest! {
    /// `resolve_path(p)` is always a descendant of the sandbox root, for
    /// any input `p` (any mix of `..`, `.`, normal components, with or
    /// without leading slash). Mirrors `PathTraversal.path_traversal_containment`.
    #[test]
    fn property_resolve_path_stays_within_sandbox(path in path_strategy()) {
        let temp = TempDir::new().unwrap();
        let state = ShellState::new(temp.path().to_str().unwrap()).unwrap();
        let resolved = state.resolve_path(&path);

        // The sandbox root as the implementation sees it. We compare
        // path-prefix (not canonical-realpath) because the resolved
        // path may not physically exist; the Lean theorem is about
        // structural prefix, not filesystem realpath.
        let root = &state.root;
        prop_assert!(
            resolved.starts_with(root),
            "resolve_path({:?}) returned {:?}, which does not start with sandbox root {:?}",
            path, resolved, root
        );
    }

    /// Stronger variant: paths heavily stocked with `..` (10× more
    /// likely than normal components) still stay contained. Targets
    /// the specific 2026-02-12 audit failure mode.
    #[test]
    fn property_resolve_path_parent_dir_heavy_stays_within_sandbox(
        path in prop::collection::vec(
            prop_oneof![
                10 => Just("..".to_string()),
                1  => "[a-z]{1,4}".prop_map(|s| s),
            ],
            1..30,
        ).prop_map(|parts| parts.join("/"))
    ) {
        let temp = TempDir::new().unwrap();
        let state = ShellState::new(temp.path().to_str().unwrap()).unwrap();
        let resolved = state.resolve_path(&path);
        let root = &state.root;
        prop_assert!(
            resolved.starts_with(root),
            "..-heavy path {:?} escaped sandbox: resolved={:?}, root={:?}",
            path, resolved, root
        );
    }
}

#[test]
fn security_absolute_path_handling() {
    let temp = TempDir::new().unwrap();
    let mut state = ShellState::new(temp.path().to_str().unwrap()).unwrap();

    // Attempt to use absolute paths
    let result = vsh::commands::mkdir(&mut state, "/tmp/escape", true);

    // Should either:
    // 1. Reject absolute paths entirely, OR
    // 2. Resolve them relative to sandbox root

    // For safety, we should reject absolute paths in sandboxed mode
    if result.is_ok() {
        let created_path = state.resolve_path("/tmp/escape");
        assert!(
            created_path.starts_with(&state.root),
            "Absolute path should not escape sandbox"
        );
    }
}

// ============================================================
// Input Validation Tests
// ============================================================

#[test]
fn security_null_byte_injection() {
    let temp = TempDir::new().unwrap();
    let mut state = ShellState::new(temp.path().to_str().unwrap()).unwrap();

    // Null byte injection attempts
    let null_byte_paths = vec!["file\0.txt", "foo\0bar", "test\0/etc/passwd"];

    for path in null_byte_paths {
        let result = vsh::commands::touch(&mut state, path, true);

        // Rust should protect against null bytes (C string termination attack)
        // Result should be an error, not truncation
        assert!(
            result.is_err(),
            "Should reject null bytes in paths: {:?}",
            path
        );
    }
}

#[test]
fn security_extreme_path_length() {
    let temp = TempDir::new().unwrap();
    let mut state = ShellState::new(temp.path().to_str().unwrap()).unwrap();

    // Create extremely long path (PATH_MAX is typically 4096)
    let long_path = "a".repeat(10000);

    let result = vsh::commands::mkdir(&mut state, &long_path, true);

    // Should handle gracefully (error, not crash)
    if result.is_err() {
        // Good - rejected long path
    } else {
        // If accepted, verify it doesn't cause issues
        let _created_path = state.root.join(&long_path);
        // Just verify no panic
    }
}

#[test]
fn security_unicode_handling() {
    let temp = TempDir::new().unwrap();
    let mut state = ShellState::new(temp.path().to_str().unwrap()).unwrap();

    // Unicode in paths (valid on modern filesystems)
    let unicode_paths = vec!["测试文件.txt", "файл.txt", "αρχείο.txt", "🚀.txt"];

    for path in unicode_paths {
        let result = vsh::commands::touch(&mut state, path, true);

        // Should handle Unicode gracefully
        if result.is_ok() {
            let created_path = state.root.join(path);
            assert!(
                created_path.exists(),
                "Unicode path should be supported: {}",
                path
            );
        }
    }
}

// ============================================================
// Resource Exhaustion Tests
// ============================================================

#[test]
fn security_operation_history_bounds() {
    let temp = TempDir::new().unwrap();
    let mut state = ShellState::new(temp.path().to_str().unwrap()).unwrap();

    // Create many operations
    for i in 0..1000 {
        vsh::commands::touch(&mut state, &format!("file_{}.txt", i), true).unwrap();
    }

    // History should have reasonable size
    let history_len = state.history.len();
    assert_eq!(history_len, 1000);

    // In production, should have configurable limit
    // A configurable production history bound remains tracked by #190.
}

#[test]
fn security_no_infinite_loops_in_parser() {
    // Parser should handle malformed input without hanging

    let malicious_inputs = vec![
        "(((((((((((((((((((((((((((((((((((((((((", // Deep nesting
        "\"\"\"\"\"\"\"\"\"\"\"\"\"\"\"\"\"\"\"\"\"\"\"\"\"\"\"\"\"\"", // Many quotes
        "||||||||||||||||||||||||||||||||||||||||",  // Many pipes
        "&&&&&&&&&&&&&&&&&&&&&&&&&&&&&&&&&&&&&&&&",  // Many operators
    ];

    for input in malicious_inputs {
        // Should either parse or return error within reasonable time
        let result = parse_command(input);

        // Key: should not hang or cause exponential backtracking
        // If this test times out, we have a DoS vulnerability
        println!("Handled malicious input: {:?}", result);
    }
}

// ============================================================
// Access Control Tests
// ============================================================

#[test]
fn security_sandbox_enforcement() {
    let temp = TempDir::new().unwrap();
    let state = ShellState::new(temp.path().to_str().unwrap()).unwrap();

    // Root should be set to sandbox
    assert_eq!(state.root, fs::canonicalize(temp.path()).unwrap());

    // Operations should be constrained to sandbox
    // (tested via path traversal tests above)
}

/// Nothing the shell creates is owned by anyone but the invoking user, and
/// nothing it creates carries a set-user-ID, set-group-ID or sticky bit.
///
/// This holds as root and as an ordinary user, so the test does not skip.
/// (The test of this name used to contain no assertion in any branch.)
#[cfg(unix)]
#[test]
fn security_no_privilege_escalation() {
    use std::os::unix::fs::MetadataExt;

    let temp = TempDir::new().unwrap();
    let mut state = ShellState::new(temp.path().to_str().unwrap()).unwrap();
    vsh::commands::mkdir(&mut state, "dir", false).unwrap();
    vsh::commands::touch(&mut state, "dir/file", false).unwrap();
    vsh::commands::touch(&mut state, "top", false).unwrap();
    drop(state);

    let euid = nix::unistd::geteuid().as_raw();
    let mut checked = 0;
    let mut pending = vec![
        temp.path().to_path_buf(),
        vsh::session_state::SessionState::directory_for(temp.path()).unwrap(),
    ];
    while let Some(dir) = pending.pop() {
        for entry in fs::read_dir(&dir).unwrap() {
            let path = entry.unwrap().path();
            let meta = fs::symlink_metadata(&path).unwrap();
            assert_eq!(
                meta.uid(),
                euid,
                "{} is not owned by the invoking user",
                path.display()
            );
            assert_eq!(
                meta.mode() & 0o7000,
                0,
                "{} carries a set-ID or sticky bit (mode {:o})",
                path.display(),
                meta.mode() & 0o7777
            );
            checked += 1;
            if meta.is_dir() {
                pending.push(path);
            }
        }
    }
    // dir, dir/file, top, and at least one state file.
    assert!(checked >= 4, "only {checked} paths were checked");

    // The shell binary itself must not be set-user-ID or set-group-ID.
    let binary = fs::metadata(env!("CARGO_BIN_EXE_vsh")).unwrap();
    assert_eq!(binary.mode() & 0o6000, 0, "the vsh binary is set-ID");
}

// ============================================================
// Denial of Service Tests
// ============================================================

#[test]
fn security_glob_expansion_bounded() {
    let temp = TempDir::new().unwrap();

    // Create 1000 files
    for i in 0..1000 {
        fs::write(temp.path().join(format!("file_{}.txt", i)), b"test").unwrap();
    }

    // Glob expansion should handle large results
    let pattern = format!("{}/*.txt", temp.path().display());
    let result = vsh::glob::expand_glob(&pattern, temp.path());

    assert!(result.is_ok());
    let expanded = result.unwrap();
    assert_eq!(expanded.len(), 1000);

    // Should complete in reasonable time (<1s for 1000 files)
}

#[test]
fn security_recursive_glob_bounded() {
    let temp = TempDir::new().unwrap();

    // Create nested structure (5 levels, 3 dirs per level = 363 total dirs)
    let mut paths = vec![temp.path().to_path_buf()];

    for level in 0..5 {
        let mut new_paths = vec![];
        for parent in &paths {
            for i in 0..3 {
                let new_path = parent.join(format!("level{}_dir{}", level, i));
                fs::create_dir(&new_path).unwrap();
                new_paths.push(new_path);
            }
        }
        paths = new_paths;
    }

    // Total directories: 3^1 + 3^2 + ... + 3^5 = 363
    let all = vsh::glob::expand_glob("**/*", temp.path()).unwrap();
    assert_eq!(all.len(), 363);

    // Under a smaller limit the same walk stops with a typed error that names
    // the limit, instead of returning a truncated list (issue #191).
    let limits = vsh::glob::GlobLimits {
        max_matches: 100,
        ..vsh::glob::GlobLimits::DEFAULT
    };
    let err = vsh::glob::expand_glob_with_limits("**/*", temp.path(), &limits).unwrap_err();
    let stopped = err
        .downcast_ref::<vsh::glob::GlobLimitExceeded>()
        .expect("a limit error");
    assert_eq!(stopped.exceeded.axis, "matches held");
    assert_eq!(stopped.exceeded.limit, 100);

    // Walk budget: a pattern that matches nothing is still bounded.
    let limits = vsh::glob::GlobLimits {
        max_reads: 50,
        ..vsh::glob::GlobLimits::DEFAULT
    };
    let err = vsh::glob::expand_glob_with_limits("**/none", temp.path(), &limits).unwrap_err();
    assert!(err.is::<vsh::glob::GlobLimitExceeded>());
}

// ============================================================
// GDPR Compliance Tests
// ============================================================

#[test]
fn security_gdpr_secure_deletion() {
    // Verify secure deletion is available for GDPR compliance (Article 17).
    //
    // Exercises `secure_delete` from commands::secure_deletion:
    //   - Sensitive payload is written to a temp file
    //   - secure_delete runs the 3-pass overwrite (random / zeros / 0xFF) + unlink
    //   - Post-condition: the file no longer exists
    //
    // Note: we do NOT assert that the underlying disk blocks no longer contain
    // recoverable data. That is impossible to test from userspace on a CoW
    // filesystem (see `secure_deletion.rs` module docs). For hardware-level
    // assurance use `vsh::secure_erase` instead.
    use vsh::commands::secure_deletion::secure_delete;

    let temp = TempDir::new().unwrap();
    let target = temp.path().join("gdpr-payload.bin");
    fs::write(&target, b"personally-identifiable information").unwrap();
    assert!(target.exists(), "fixture must exist before deletion");

    secure_delete(&target).expect("secure_delete must succeed on a regular file");
    assert!(
        !target.exists(),
        "GDPR right-to-erasure: file must be gone after secure_delete"
    );
}

#[test]
fn security_audit_trail_immutability() {
    // Verify the audit log behaves append-only at the API surface:
    // - There is no public API to delete or modify an entry
    // - read_all() returns entries in insertion order
    // - Appending more entries strictly grows the log
    use vsh::audit_log::{AuditEntry, AuditLog};
    use vsh::state::{Operation, OperationType};

    let temp = TempDir::new().unwrap();
    let log_path = temp.path().join("audit.log");
    let log = AuditLog::new(log_path.clone(), None).unwrap();

    let op1 = Operation::new(OperationType::Mkdir, "alpha".to_string(), None);
    log.append(&AuditEntry::from_operation(&op1, "success", None))
        .unwrap();
    let after_one = log.read_all().unwrap();
    assert_eq!(after_one.len(), 1);

    let op2 = Operation::new(OperationType::CreateFile, "beta.txt".to_string(), None);
    log.append(&AuditEntry::from_operation(&op2, "success", None))
        .unwrap();
    let after_two = log.read_all().unwrap();
    assert_eq!(after_two.len(), 2);
    // Insertion order preserved.
    assert_eq!(after_two[0].path, "alpha");
    assert_eq!(after_two[1].path, "beta.txt");

    // The earlier entry survived the second append — it was not mutated.
    assert_eq!(after_one[0].operation_id, after_two[0].operation_id);

    // There is no API to remove an entry; the only mutation path is `append`.
    // A future regression that added such an API would have to update this test.
}
