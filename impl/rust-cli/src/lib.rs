// SPDX-License-Identifier: MPL-2.0
// Copyright (c) Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
//! Library interface for Valence Shell
//!
//! This module exposes internal components for:
//! - Testing (unit and integration tests)
//! - Fuzzing (cargo-fuzz targets)
//! - Benchmarking (criterion benchmarks)
//!
//! The main binary (main.rs) provides the CLI interface.

// No file is changed by its path outside the places that say why: a path
// can lead out of the session root (see `clippy.toml`). The unit tests write
// their fixtures by path.
#![cfg_attr(not(test), deny(clippy::disallowed_methods))]

pub mod arith;
pub mod audit_log;
pub mod commands;
pub mod confirmation;
pub mod correction;
pub mod enhanced_repl;
pub mod executable;
pub mod external;
pub mod friendly_errors;
pub mod fs_pure;
pub mod functions;
pub mod glob;
pub mod grade;
pub mod help;
pub mod highlighter;
pub mod history;
pub mod in_root;
pub mod job;
pub mod journal;
pub mod pager;
pub mod parser;
pub mod posix_builtins;
pub mod process_sub;
pub mod proof_refs;
pub mod quotes;
pub mod redirection;
pub mod repl;
pub mod secure_erase;
pub mod session_state;
pub mod signals;
pub mod state;
pub mod test_command;

pub mod verification;
pub mod word;

/// Echidna property-based verification integration (optional feature)
#[cfg(feature = "echidna")]
pub mod echidna_integration;

// Re-export commonly used types
pub use executable::ExecutableCommand;
pub use state::ShellState;

// Re-export signal handling
pub use signals::INTERRUPT_REQUESTED;
