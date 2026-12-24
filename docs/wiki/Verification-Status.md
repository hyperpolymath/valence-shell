<!--
SPDX-License-Identifier: CC-BY-SA-4.0
Copyright (c) Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
-->
# Verification Status & Honest Limits

This is the single honest-status page the rest of the wiki links to. It
summarises what is proven, what is merely tested, and what is not built. For the
authoritative, machine-checked accounting see
[`docs/PROOF_HOLES_AUDIT.adoc`](https://github.com/hyperpolymath/valence-shell/blob/main/docs/PROOF_HOLES_AUDIT.adoc)
and the deep-audit log in
[`docs/audits/`](https://github.com/hyperpolymath/valence-shell/tree/main/docs/audits).

**Bottom line:** Valence Shell is **v0.9.0, an advanced research prototype (~78%
of the roadmap), NOT production-ready.**

---

## The three trust levels

Valence Shell's claims live at three very different levels of assurance. Keeping
them apart is the whole point.

| Level | What it covers | Assurance | Status |
|-------|----------------|-----------|--------|
| **1. The proofs** | Abstract mathematical model of filesystem operations | Machine-checked, reproducible offline, in 6 systems | ✅ Solid |
| **2. Proof ⇄ code correspondence** | That the running Rust matches the proven model | `argued` + `tested-only` (property tests, differential oracle) | ⚠️ Never `proven` — the v1.0.0 blocker |
| **3. POSIX / OS reality** | Real syscalls, real kernel, concurrency, crashes | Kernel guarantees only | ⚠️ Outside the proofs |

The gap between level 1 and level 2 is the honest heart of the project. The math
is proven; wiring it irrefutably to the code is the remaining research problem.

## What IS guaranteed (by proof)

- If preconditions hold, `rmdir(mkdir(p, fs)) = fs`.
- If preconditions hold, `write(p, old, write(p, new, fs)) = fs`.
- Operations on distinct paths don't interfere.
- Composition: sequences of reversible operations reverse correctly.
- ~478 theorem candidates across 6 systems + the Idris2 ABI layer.

## What is NOT guaranteed

- That the implementation matches the proofs: that row is `argued`, with `tested-only` evidence (see `EXPLAINME.adoc#proof-ledger`).
- POSIX behaviour beyond the modeled operations.
- Performance (not optimized or benchmarked in CI).
- Correctness under concurrent multi-process access.
- Filesystem integrity after crashes.

## Open proof holes (as of the latest audit)

**0 real gaps.** Re-verified 2026-07-16 with `coqc` + `Print Assumptions` under
Coq 8.18.0: the full Coq tree compiles with zero `admit`/`Admitted`/`Axiom`
markers, and the load-bearing theorems are *Closed under the global context* or
depend only on standard `functional_extensionality`. None of the items below is
a gap:

| Item | System | Nature |
|------|--------|--------|
| `obliterate_overwrites_all_blocks` | Coq | **CLOSED** (was the one real gap) — *Closed under the global context* |
| `is_empty_dir_dec` | Coq | Justified axiom (infinite-domain decidability) |
| `funext` | Agda | **REMOVED** 2026-11-09 (valence-shell#223): filesystem equality is pointwise |

The **Idris2 ABI layer is hole-free** (builds under `--total`, closed via issue
#151 / PR #152) and has no axiom since 2026-12-24: the primitive-equality
axioms `axStringEqRefl` and `axBits8EqRefl` were retired (route plan OD-68,
OD-69), and `.github/scripts/check-idris2-believe-me.sh` rejects any
unregistered `believe_me`. `Filesystem.StateGuard` proves the state-directory
deny rule on the path model, for the half of the rule the model's operations
need (OD-70).

## Feature reality check

| Capability | Status |
|-----------|--------|
| Reversible ops (**RMR**): undo/redo, checkpoint/restore, transactions | ✅ Working & proven |
| Interactive shell surface (pipelines, redirs, glob, control structures, jobs, variables) | ✅ Working |
| Secure deletion (**RMO** / `obliterate`) | ⚠️ Implemented & wired (3-pass overwrite + unlink + audit residue); best-effort on in-place FS only (CoW/SSD need HW erase); not a full GDPR framework |
| Full POSIX compliance | ⚠️ Subset only (no external-arg word-splitting, subshells, `~user`) |
| Mechanized Lean → Rust correspondence | ⚠️ `argued`; differential oracle vs the compiled proven model is `tested-only` (`just test-correspondence-model`); a refinement proof remains the v1.0.0 blocker |

## Test posture

- **794 tests passing, 0 failures, 14 ignored** (`cargo test --all-features` in `impl/rust-cli/`, 2026-08-24).
- 7 `cargo-fuzz` targets, run in CI via ClusterFuzzLite (address sanitizer).
- Property-based correspondence tests against the Lean model.

## How to check any of this yourself

```bash
# The tests
cd impl/rust-cli && cargo test

# The proofs (reproducible, offline)
just verify-proofs
```

If a claim in this repository doesn't reproduce, that's a bug — please
[file an issue](https://github.com/hyperpolymath/valence-shell/issues) tagged
`docs` and cite the reality (`cargo test` output, prover version, etc.).

---

## Where to go next

- Back to the [Wiki Home](Home)
- The reasoning behind the design → [`EXPLAINME.adoc`](https://github.com/hyperpolymath/valence-shell/blob/main/EXPLAINME.adoc)
