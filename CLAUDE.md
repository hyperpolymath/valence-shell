<!--
SPDX-License-Identifier: CC-BY-SA-4.0
Copyright (c) Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
-->
# Valence Shell (vsh)

## Project Overview

**Formally verified shell with proven reversibility guarantees and MAA framework.**

**Current Version**: 0.9.0 (advanced research prototype, ~72% complete)
**Primary Implementation**: `impl/rust-cli/` (Rust)
**License**: MPL-2.0

## HONEST STATUS (2026-02-12)

**This project is NOT production-ready.** It is an advanced research prototype.

Previous documentation (from a Sonnet mega-commit) falsely claimed v1.0.0,
100% complete, production-ready. That was corrected on 2026-02-12 by an
Opus audit session that fixed all broken tests, real bugs, and documentation.

### What Actually Works (v0.9.0)

**Measured, not claimed (2026-12-07; gate G0 first measured 2026-11-17).**
`impl/rust-cli/tests/conformance_battery.rs` starts the built shell on 128 everyday command
lines and compares the result with bash: **82 match** (69 before the word expansion of
valence-shell#242 was restored on main). The cases that fail are listed in
`impl/rust-cli/tests/conformance/known_failing.txt`. That list is a ratchet: it may only
shrink, and a case may not be added to it to make a build pass.

Works through the built shell (passing battery cases, or checked by hand interactively):

- Built-in file operations with undo/redo (`mkdir`, `rmdir`, `touch`, `rm`, `cp`, `mv`,
  `ln -s`, `chmod`, `chown`) in their plain forms only: one operand each, two for `cp`,
  `mv` and `ln -s`, and a mode or an owner followed by one file for `chmod` and `chown`. None
  takes an option (the `-s` of `ln -s` apart). An option or an extra operand is refused, and
  nothing is done
- External command execution via PATH lookup; pipelines of external programs
- `>`, `>>`, `<` and here strings (`<<<word`); `&&` and `||`
- `test`, `[ ... ]`, and `[[ ... ]]` on its own; `if/elif/else`, `while`, a single `for`, `case`
- Functions, `local`, `return`; `$VAR`, `${VAR}`, `${VAR:-default}`, `${#VAR}`, `${VAR:o:n}`
- `$((expr))`, backquotes, and `$(cmd)` of another program (not of a shell function), in an
  assignment or inside an argument; `$$`
- Glob, brace and tilde expansion in the arguments of programs, of `echo` and of pipeline
  stages
- `echo`, `printf`, `eval`, `set --`, `set -e`, `alias`, `trap ... EXIT`, `exit N`
- A command that fails fails only itself, with a status: the next command of a script,
  a function or a loop runs, and `||` runs its right side
- Reversible variable assignment (undo/redo)
- Transaction grouping (`begin`/`commit`/`rollback`)
- `explain`, `checkpoint`/`restore`, `diff`, `replay`, `history --proofs`
- Interactive REPL: line editing, history, multi-line control structures, `help`,
  `&` at the end of a line and `jobs`

In the source and unit-tested, but NOT working through the built shell (battery cases fail):

- Wildcard and brace expansion of the operands of built-in file commands (`mkdir q*` makes
  a directory named `q*`); variables and `~` are expanded there, but an expanded `~` is an
  absolute path and is resolved inside the session root (`touch ~/x` acts on
  `<root>$HOME/x`); a glob in a `for` list gives one item holding every match (`for f in q*`)
- A `*`, `?`, `[`, `{` or `~` that comes from a variable's value reaches programs with a
  backslash added (`x='*'; echo "$x"` prints `\*`); written quoted in the command, it arrives
  as written
- `${VAR#pat}`, `${VAR%pat}`, `${VAR^^}` (give an empty string)
- Nested `for` loops (silently wrong), `break`, `continue`, `! cmd`
- Subshells, brace groups in pipelines, arrays, `(( ))`, the C-style `for`
- `export` and `VAR=value cmd` do not reach the program being run
- Here documents passed with `-c`; redirections on built-in commands outside the session root
  (`ls nosuch 2>/dev/null`)
- Ctrl-Z does not suspend a running program

Not exercised by the battery: process substitution, command correction, the pager.

### Proof policy (normative, estate-wide)

`hyperpolymath/standards` `3-practice/PROOF-POLICY.adoc` (owner ruling 2026-10-26) is
normative for this repository; this section is a short map for agents and changes in
the same change as that file. Which verifier carries which obligation:

* *Rust code* → Creusot with Pearlite contracts, and Verus (ruling 2026-11-07), on
  the code itself; no contracts exist in `impl/rust-cli/` yet. Kani is the standing
  exception for `unsafe`/FFI seams. Aeneas runs only as an optional, labelled side
  lane (route plan OD-31): it never gates or grades anything, and its Rust-to-model
  row is `ASSUMED`.
* *Ada code* → SPARK (none in this repo).
* *APIs, ABIs, wire formats, engineering properties* → Idris2 (`proofs/idris2/`).
* *Theory* → Agda as the source of truth, rechecked in Rocq and Lean. Owner
  ruling 2026-11-09 adopts this order here: the Agda tree is the source and checks
  under the canonical invocation; the existing Lean and Rocq proofs are target-only
  evidence until compared (`docs/audits/2026-11-09-proof-ground-truth.adoc`).
* Z3 is a §4 exception; its notes are recorded in each `.smt2` header. Isabelle and
  Mizar were archived unchecked to `archive/proofs/` (owner ruling 2026-11-09).

Status vocabulary is closed (`PROOF-POLICY` §5): `proven`,
`proven-with-postulates`, `argued`, `tested-only`, `open`. Every obligation's status
lives in `EXPLAINME.adoc#proof-ledger`. *Do not quote a confidence percentage* —
mathesis §6 forbids the form (Grades 3/2i/2ii/1 instead), and this repo holds no
Grade 2 or Grade 1 obligation.

### What Does NOT Work

- NOT a full POSIX shell (word splitting in external command args, $IFS in all contexts, full function nesting still incomplete)
- NOT formally verified end-to-end: the Lean -> Rust correspondence row is `argued`, with `tested-only` evidence, never `proven` (estate vocabulary: standards `3-practice/PROOF-POLICY.adoc` §5). No confidence percentage is quoted; see `EXPLAINME.adoc#proof-ledger`
- NOT a replacement for bash/zsh in current state
- Partial GDPR/RMO: the `obliterate` secure-deletion command is implemented and wired (3-pass overwrite + unlink + append-only audit residue), best-effort on in-place filesystems only — CoW/SSD need hardware erase and audit HMAC signing is still pending, so this is NOT a full GDPR compliance framework
- No mechanized correspondence proof (property testing only; a compiled-Lean-model differential oracle now backstops it — see `docs/LEAN4_RUST_CORRESPONDENCE.adoc`)
- Elixir NIF build broken (low priority)
- BEAM daemon not implemented (planned, not built)

### Test Results (2026-04-20, ALL PASSING)

| Suite | Count | Notes |
|-------|-------|-------|
| Unit tests (lib) | 310 | Core logic + control structures + tracked variables |
| Correspondence | 28 | Lean 4 theorem validation |
| Extended | 55 | Advanced features |
| Integration | 35 | End-to-end |
| Integration (extra) | 10 | Edge cases |
| Lean4 proptest correspondence | 16 | Property-based Lean validation |
| Parameter expansion | 67 | Variable/parameter tests |
| Property correspondence | 15 | Property-based Lean validation |
| Property | 28 | General property tests |
| Security | 15 | Injection, traversal, validation (skips on root) |
| Function/script | 24 | Function defs, scripts, trap/alias |
| Function control flow | 8 | Control structures in function bodies |
| IFS splitting | 8 | Word splitting in for-loops |
| Multi-line scripts | 9 | Sourced scripts with multi-line control structures |
| Tilde expansion | 9 | ~, ~/path, ~+, ~- |
| Trap firing | 7 | Signal handler execution |
| Doctests | 56 | Inline examples |
| **Total passing** | **736** | **0 failures** |
| Ignored (stress+1) | 14 | Run manually with `--ignored` |

### Codebase Metrics

- 21,331 lines of Rust across 32 source files (`find impl/rust-cli/src -name '*.rs' | wc -l`; `wc -l` aggregate, measured 2026-06-01)
- ~478 theorem candidates across the 6 proof systems then in use + Idris2 ABI layer (per issue #42 deep-audit inventory, 2026-06-01); Isabelle and Mizar were archived unchecked 2026-11-09, so that census overstates current checked evidence
- Proof-hole count (Coq/Agda escape hatches only; *not* a measure of open proof work, which is listed in `docs/audits/2026-11-09-proof-ground-truth.adoc`, e.g. the Lean oracle/spec emptiness mismatch and the four Lean libraries that do not build): **0 real gaps**: 1 justified classical dependency (Coq `is_empty_dir_dec` — a `Theorem` proved with `Classical.classic` and `ClassicalEpsilon`, not a custom `Axiom`; corrected 2026-11-09), 0 Agda postulates (the structural `funext` was removed 2026-11-09: filesystem equality is now pointwise and the tree checks under `--safe --without-K --cubical-compatible`). The former real gap (Coq `obliterate_overwrites_all_blocks`) is CLOSED — re-verified 2026-07-16 via `Print Assumptions` (*Closed under the global context*) under Coq 8.18.0 — see `docs/PROOF_HOLES_AUDIT.adoc`
- Idris2 ABI layer: **0 proof holes** (all closed 2026-07-01, issue #151 root — builds under `--total`), 0 `partial` markers, **0 axioms**: the two primitive-eq axioms (`axStringEqRefl`, `axBits8EqRefl`) were retired 2026-12-24 (route plan OD-68, OD-69: the model is parametric in its name type, and names and file contents are byte lists, `Fin 256`); `.github/scripts/check-idris2-believe-me.sh` rejects any unregistered `believe_me`. `Filesystem.StateGuard` proves the state-directory deny rule on the path model (one half; OD-70)
- 7 fuzz targets in `impl/rust-cli/fuzz/fuzz_targets/` (parser, arith, job-spec, signal-parse, path-ops, glob-expansion, state-machine)

## Critical Issues

### Critical Priority

1. **No mechanized Lean -> Rust correspondence** — `argued` + `tested-only`, never `proven`; the v1.0 blocker
2. **0 real proof gaps** — the former Coq `obliterate_overwrites_all_blocks` gap is CLOSED (re-verified 2026-07-16, *Closed under the global context*); 1 documented classical dependency remains (Coq `is_empty_dir_dec`; the Agda `funext` postulate was removed 2026-11-09) — see `docs/PROOF_HOLES_AUDIT.adoc`
3. **NOT production-ready** — research prototype only

### High Priority

1. **47/58 commits authored as `Test <test@example.com>`** (Sonnet damage)
2. **No Echidna integration** for automated verification

_Note: the prior "Dead code" bullet (`lean_ffi.rs`, `daemon_client.rs`)
is closed — both files were removed in commit `5802dc9` (2026-02-12
deep-audit session). The corresponding Phase 4C design docs under
`impl/rust-cli/docs/` carry archival banners pointing here._

### Medium Priority

1. Full POSIX compliance incomplete (see `docs/POSIX_COMPLIANCE.md`)
2. Partial GDPR/RMO: `obliterate` implemented (best-effort secure deletion + audit residue); full GDPR framework incomplete (HW erase for CoW/SSD, HMAC signing)
3. Elixir NIF build broken (low priority)

### Low Priority

1. Performance not benchmarked in CI
2. Security audit script not automated

## What Was Fixed (2026-02-12 Opus Audit)

**Session**: Deep audit, test fixes, bug fixes, documentation rewrite

### Test Fixes (API signature mismatches from Sonnet)
- `correspondence_tests.rs`: `state.undo()/redo()` -> `vsh::commands::undo()/redo()`
- `correspondence_tests.rs`: `crate::` -> `vsh::` for integration test context
- `correspondence_tests.rs`: `state.operation_history()` -> `state.history`
- `property_tests.rs`: `proptest!(|()| ...)` -> plain test, `expand_glob` arity fixed
- `security_tests.rs`: `ShellState::new(temp.path())` -> `.to_str().unwrap()`
- `security_tests.rs`: `expand_glob` arity, recursive glob test scale reduced
- `stress_tests.rs`: `ShellState::new` signature, `pop_undo` -> `commands::undo`
- `integration_test.rs`: 6 glob tests rewritten from `Command::new("ls")` to `vsh::glob::expand_glob()`

### Real Bug Fixes
- **Redo bug**: `record_operation()` cleared redo stack, breaking multi-step redo. Added `record_redo_operation()` in `state.rs`
- **Glob POSIX compliance**: `expand_glob` now uses `require_literal_leading_dot: true` (hidden files not matched by `*`)
- **4 doctest fixes**: Missing imports, PATH-dependent assertions
- **Append redirection truncation**: `>>` used `File::create()` (truncates!) instead of `OpenOptions::append()` in `external.rs`
- **`2>` tokenization**: `file2>out` incorrectly split as `file [2>] out` instead of `file2 [>] out` — now only treats `2>` as error redirect when `2` starts a new token
- **Logical operator precedence**: mixed AND/OR lists incorrectly grouped the OR expression first — fixed to left-to-right evaluation via `rposition`
- **Shift overflow panic**: `$((1 << 64))` panicked — now returns error for shift counts >= 64
- **Path traversal**: `resolve_path("../../etc/passwd")` could escape sandbox — now normalizes `..` components and clamps to root
- **Version mismatch**: `main.rs` reported version 1.0.0 and "256 proofs" — fixed to 0.9.0 and "200+ theorems"

### Dead Code Removed
- `QuotedWord::with_quote_type()` — never called (parser.rs)
- `RedirectSetup::get_file()` — never called (redirection.rs)
- `JobTable::get_job_mut()` — never called (job.rs)
- `JobTable::cleanup_done_jobs()` — never called (job.rs)

### Documentation Fixes
- Downgraded version from 1.0.0 to 0.9.0 (honest)
- Rewrote STATE.scm from inflated 1114-line mess to honest ~130-line assessment
- Rewrote ECOSYSTEM.scm with accurate status
- Rewrote this CLAUDE.md (was stale at v0.7.0)
- Fixed Cargo.toml license typo: PLMP -> PMPL

## Architecture

### Technology Stack

**Formal Verification (4 active systems; Isabelle/HOL and Mizar archived)**:
- Agda — theory source of truth (owner ruling 2026-11-09)
- Lean 4 — recheck leg; also the executable model oracle
- Coq — CIC foundation, extraction to OCaml
- Z3 SMT — automated checks (ASSUMED under PROOF-POLICY §5)
- Isabelle/HOL and Mizar — archived unchecked 2026-11-09 (`archive/proofs/`)

**Runtime**:
- Rust — primary shell implementation (`impl/rust-cli/`)
- Elixir — reference implementation (stale, NIF issues)
- OCaml — extraction target from Coq (design only)
- Zig — FFI layer (builds, not integrated)

### Directory Structure

```
valence-shell/
  impl/
    rust-cli/           # PRIMARY - Rust CLI (v0.9.0)
      src/              # 32 source files, 21,331 lines (measured 2026-06-01)
      tests/            # 736 tests passing (0 failures, 14 ignored)
      fuzz/             # 7 fuzz targets
      Cargo.toml
    elixir/             # Reference impl (stale, NIF build broken)
    ocaml/              # Extraction target (design only)
    zig/                # Zig FFI scaffolding
    mcp/                # MCP server bindings
  proofs/
    lean4/              # Lean recheck leg + executable model oracle (101 theorems)
    coq/                # CIC proofs + extraction (131 theorems, 0 admits — re-verified 2026-07-16, Coq 8.18.0)
    agda/               # Theory source of truth (owner ruling 2026-11-09); 14 modules (10 filesystem, 4 journal model), 0 postulates, --safe --without-K --cubical-compatible
    z3/                 # SMT checks (ASSUMED; 2 files definitional, 3 axiomatic)
    idris2/             # ABI carrier (0 holes, 0 partials, 0 axioms since 2026-12-24)
  docs/                 # Design docs, roadmaps, PROOF_HOLES_AUDIT.adoc
    audits/             # Deep-audit log (per estate standards)
  .machine_readable/    # INTENT/MUST/TRUST/ADJUST contractiles + a2ml agent state
  .well-known/          # ai.txt, humans.txt, security.txt (RFC 9116)
```

### Key Rust Source Files

| File | Purpose |
|------|---------|
| `src/main.rs` | Entry point, REPL loop |
| `src/lib.rs` | Library root, module declarations |
| `src/state.rs` | ShellState, operation history, undo/redo state |
| `src/commands.rs` | Built-in commands (mkdir, rm, undo, redo, etc.) |
| `src/parser.rs` | Command parsing, variable expansion |
| `src/external.rs` | External command execution, PATH lookup |
| `src/pipeline.rs` | Unix pipeline implementation |
| `src/redirection.rs` | I/O redirection |
| `src/glob.rs` | Glob expansion (POSIX compliant) |
| `src/job_control.rs` | Job control (bg, fg, jobs) |
| `src/process_substitution.rs` | Process substitution |
| `src/arithmetic.rs` | Arithmetic expansion |
| `src/here_doc.rs` | Here documents and here strings |
| `src/test_builtin.rs` | test/[ and [[ ]] builtins |
| `src/correction.rs` | Command correction (Levenshtein) |
| `src/repl.rs` | Interactive REPL with reedline |

### API Notes for Test Writers

```rust
// ShellState takes &str, not &Path
let state = ShellState::new(temp.path().to_str().unwrap());

// undo/redo are free functions in vsh::commands, not methods
vsh::commands::undo(&mut state, count, verbose)?;
vsh::commands::redo(&mut state, count, verbose)?;

// History is a public field, not a method
let history: &Vec<Operation> = &state.history;

// Glob takes pattern + base_dir
vsh::glob::expand_glob(pattern, base_dir)?;

// In integration tests, use vsh:: not crate::
vsh::parser::expand_variables(&input, &state);
```

## For the Next Claude Session

### Immediate Priorities

**The shell-language items that used to be listed here are parked** (owner ruling OD-42,
2026-11-17; recorded in `docs/plans/VSH-ROUTE-PLAN-2026-11-04.adoc` on valence-shell#230,
with the measurements in `docs/plans/VSH-PRODUCT-REVIEW-2026-11-17.adoc`). The engine is
the product: reversible operations, the journal, containment, the record, and the proofs.
The interpreter is one front end and comes last.

Forward order:

1. **S0, the truthful baseline** (gate G0): what is claimed equals what the battery shows
2. **The engine** (route plan phases B, C3 to C5, D, E): runtime holes, state outside the
   tree, a store for old file contents, the spec spine, contracts on the Rust core
3. **The capture experiment** (undo for any command), which decides the first front end

Do not spend effort on POSIX coverage of the interpreter (word splitting, `~user`, alias
expansion in pipelines) unless the owner asks for it.

### What NOT to Do

- Do NOT claim this is production-ready
- Do NOT inflate version numbers
- Do NOT add features before closing proof holes
- Do NOT trust Sonnet's commit messages or claims without verification
- Do NOT add a case to `tests/conformance/known_failing.txt` to get a green build: fix the
  shell, or correct a wrong expectation and say why
- Do NOT tick a feature as working unless a test that runs the built shell shows it

## Building and Testing

```bash
cd impl/rust-cli

# Build
cargo build

# Run all tests
cargo test

# Run specific test suite
cargo test --test correspondence_tests
cargo test --test integration_test
cargo test --test security_tests

# Run stress tests (slow, ignored by default)
cargo test --test stress_tests -- --ignored

# Run the shell
cargo run
```

## MAA Framework

### RMR (Remove-Match-Reverse)
- Reversible transactions with undo/redo proof
- Proven for filesystem operations (mkdir/rmdir, create/delete)
- Working in Rust CLI

### RMO (Remove-Match-Obliterate)
- Irreversible deletion with proof of complete removal (model proven in
  `proofs/coq/rmo_operations.v`: `obliterate_overwrites_all_blocks`,
  `obliterate_not_injective`)
- **Implemented and wired** in the CLI: `obliterate <file> [--force]` does a
  3-pass overwrite (random/0x00/0xFF, fsync) + unlink, records an irreversible
  `Obliterate` op, and appends an **audit residue** to `<root>/.vsh-audit.log`
  (the MAA attestation that survives the deletion). Parser+executor →
  `commands::secure_deletion::obliterate_path`. Tests:
  `tests/obliterate_rmo_tests.rs`.
- **Honest limits** (not a GDPR compliance framework): best-effort on in-place filesystems
  only — CoW (btrfs/ZFS/APFS)/SSD FTL defeat overwrite (use `secure_erase` for
  hardware NIST SP 800-88 Purge); audit-log HMAC signing is still a TODO.

## License

MPL-2.0 (Palimpsest License)

---

## POSIX Compliance Notes (2026-03-08)

`docs/POSIX_COMPLIANCE.md` is now up-to-date. Milestones 1-9 complete, M10-11 partial.

**Most critical missing POSIX features** (ranked by impact):
1. Word splitting in external command args — `cmd $var` doesn't split (requires quote-context)
2. `~user` — only `~`, `~/`, `~+`, `~-` work (no getpwnam)
3. SIGCHLD/Ctrl+Z — job control incomplete
4. Here-string quoting edge cases
5. Subshell `(...)` syntax — not implemented

---

**Last Updated**: 2026-07-16 (Coq proof-debt re-verified: 0 admits / 0 real gaps under Coq 8.18.0; 2 justified/structural axioms remain. Prior 2026-06-01 drift reconcile: 32 src files / 21,331 LoC, 478 theorem candidates, 7 fuzz targets)
**Version**: see `CHANGELOG.md` (release history) and `impl/rust-cli/Cargo.toml` `[package].version` (semver pin)
**Status**: Advanced research prototype — NOT production-ready
**Tests**: 736 passing, 0 failures, 14 ignored
**Completion**: ~78% (up from 72% at 2026-03-08)
