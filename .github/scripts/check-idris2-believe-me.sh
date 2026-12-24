#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# Copyright (c) Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
#
# CI guard: reject any `believe_me` in proofs/idris2/**/*.idr that is
# not in the registered allow-list at
# .machine_readable/IDRIS2_AXIOMS.a2ml.
#
# Rationale: Q1-C pilot accepts named axiomatic uses of `believe_me`
# (e.g. primitive-eq reflexivity) but blocks ad-hoc closures that
# silently inject unsound assumptions.
#
# The allow-list is the single file `Filesystem.Axioms`. Any other
# file using `believe_me` is a policy violation, and so is a
# `believe_me` in that file without a registry entry, or a registry
# entry without its axiom. The registry may be empty (it is since
# 2026-12-24); the guard must pass then, not fail silently.

set -euo pipefail

REPO_ROOT="$(git rev-parse --show-toplevel)"
cd "$REPO_ROOT"

PROOFS_DIR="proofs/idris2/src"
ALLOWED_FILE="${PROOFS_DIR}/Filesystem/Axioms.idr"
REGISTRY=".machine_readable/IDRIS2_AXIOMS.a2ml"

if [[ ! -d "$PROOFS_DIR" ]]; then
  echo "ERROR: $PROOFS_DIR not found — wrong working directory?" >&2
  exit 2
fi

if [[ ! -f "$REGISTRY" ]]; then
  echo "ERROR: axiom registry $REGISTRY missing." >&2
  exit 2
fi

if [[ ! -f "$ALLOWED_FILE" ]]; then
  echo "ERROR: $ALLOWED_FILE missing; it is the only allowed home for axioms." >&2
  exit 2
fi

# Every believe_me occurrence in proofs/idris2/**/*.idr, as file:line:text,
# excluding comment and documentation lines. grep exits 1 when it selects
# nothing, which is the expected state once no axiom remains, so each stage
# tolerates an empty result instead of aborting the script under pipefail.
code_uses=$(
  { grep -rn --include='*.idr' '\bbelieve_me\b' "$PROOFS_DIR" || true; } \
    | { grep -v '^[^:]*:[0-9]*:[[:space:]]*--' || true; } \
    | { grep -v '^[^:]*:[0-9]*:[[:space:]]*|||' || true; }
)

violations=$(
  printf '%s\n' "$code_uses" \
    | { grep -v -e "^${ALLOWED_FILE}:" -e '^$' || true; }
)

if [[ -n "$violations" ]]; then
  echo "❌ Idris2 believe_me policy violation:"
  echo
  echo "$violations"
  echo
  echo "Policy (Q1-C, see $REGISTRY):"
  echo "  - believe_me is ONLY allowed in $ALLOWED_FILE."
  echo "  - To add a new axiom, edit $ALLOWED_FILE AND $REGISTRY together."
  echo "  - For any other proof, redesign the theorem-shape rather"
  echo "    than close with believe_me (see #60/#61 precedent)."
  exit 1
fi

# Every believe_me in the allowed file must have a registry entry, and
# every registry entry must name an axiom declared there.
allowed_count=$(
  printf '%s\n' "$code_uses" | { grep -c "^${ALLOWED_FILE}:" || true; }
)
registry_count=$(grep -c '^  - name:' "$REGISTRY" || true)

stale=""
while IFS= read -r axiom; do
  [[ -z "$axiom" ]] && continue
  if ! grep -q "^${axiom}[[:space:]]*:" "$ALLOWED_FILE"; then
    stale+="${axiom}"$'\n'
  fi
done < <(sed -n 's/^  - name:[[:space:]]*//p' "$REGISTRY")

if [[ -n "$stale" ]]; then
  echo "❌ Registered axiom(s) not declared in $ALLOWED_FILE:"
  printf '%s' "$stale" | sed 's/^/  - /'
  echo "Remove the entry from $REGISTRY, or restore the axiom."
  exit 1
fi

if [[ "$allowed_count" -ne "$registry_count" ]]; then
  echo "❌ believe_me count in $ALLOWED_FILE ($allowed_count) does not match"
  echo "   the registered axiom count in $REGISTRY ($registry_count)."
  echo "   Every axiom needs a registry entry, and every entry an axiom."
  exit 1
fi

echo "✓ believe_me policy check passed."
echo "  - $allowed_count occurrence(s) in $ALLOWED_FILE"
echo "  - $registry_count axiom(s) declared in $REGISTRY"
