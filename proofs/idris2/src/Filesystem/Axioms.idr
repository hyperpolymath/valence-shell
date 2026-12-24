-- SPDX-License-Identifier: MPL-2.0
-- Copyright (c) Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
-- The registered home of `believe_me`-backed axioms. It holds none.
--
-- This module is the only place in `proofs/idris2/**` where a
-- `believe_me`-backed axiom may be written. A `believe_me` anywhere else is
-- rejected by the CI guard at `.github/scripts/check-idris2-believe-me.sh`,
-- and so is one here that has no entry in
-- `.machine_readable/IDRIS2_AXIOMS.a2ml`.
--
-- History. Two axioms lived here from the Q1-C pilot until 2026-12-24:
-- `axStringEqRefl` and `axBits8EqRefl`, reflexivity of primitive `String`
-- and `Bits8` equality, which Idris2 0.8.0 cannot reduce on opaque values.
-- Both were retired by owner ruling (route plan OD-68 and OD-69): path
-- names are now any type with decidable equality, the shell's names are
-- byte lists, and bytes are `Fin 256`, which compares by pattern matching.
-- No theorem needs either axiom; deleting each and rebuilding confirmed it.
--
-- Adding an axiom requires:
--   1. Adding it to this module (and ONLY this module).
--   2. Adding the matching entry to `.machine_readable/IDRIS2_AXIOMS.a2ml`.
--   3. The CI guard checks that the two stay in sync.

module Filesystem.Axioms

%default total
