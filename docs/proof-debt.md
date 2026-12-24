<!-- SPDX-License-Identifier: CC-BY-SA-4.0 -->
# Proof debt

This register documents the three source-level escape hatches detected by the
shared trusted-base gate at revision `1c2346017abafd7dfb754ceca652c6393bb58684`.
It does not count imported library axioms or claim end-to-end verification.
See [the proof audit](PROOF_HOLES_AUDIT.adoc) and
[the open frontier](PROOF-OPEN-FRONTIER.adoc) for broader proof obligations.

The sections follow the
[estate trusted-base policy](https://github.com/hyperpolymath/standards/blob/74d2f66f575246cf6e313ae7775f44df6e097ff2/docs/TRUSTED-BASE-REDUCTION-POLICY.adoc).

## (a) Discharged in this repo

All three escape hatches that the gate found at that revision are gone.

- `proofs/agda/FilesystemModel.agda` — `funext` postulate. Removed on
  2026-11-09 (valence-shell#223): filesystem equality is now pointwise, and
  the Agda tree checks under `--safe --without-K --cubical-compatible`.
- `proofs/idris2/src/Filesystem/Axioms.idr` — `axStringEqRefl`, reflexivity
  of primitive `String` equality, `believe_me`-backed. Removed on 2026-12-24
  (route plan OD-68, OD-69): path names are now any type with decidable
  equality, compared through `decEq`, so `pathEqRefl` and its converse
  `pathEqSound` are proved.
- `proofs/idris2/src/Filesystem/Axioms.idr` — `axBits8EqRefl`, reflexivity
  of primitive `Bits8` equality, `believe_me`-backed. Removed on 2026-12-24
  (OD-69): a byte is `Fin 256`, compared by pattern matching, so
  `fileContentEqRefl`, restated over `decEq`, is proved.

`Filesystem.Axioms` stays as the only allowed home for an Idris2 axiom and
holds none; the [axiom registry](../.machine_readable/IDRIS2_AXIOMS.a2ml) is
empty, and `.github/scripts/check-idris2-believe-me.sh` rejects any
`believe_me` that is not registered.

## (b) Budgeted — tested with refutation budget

None.

## (c) Necessary axiom

None in this repo's sources. Coq's `is_empty_dir_dec` is a theorem proved
with the standard library's classical axioms, not a custom axiom, and is
recorded in [the proof audit](PROOF_HOLES_AUDIT.adoc).

## (d) DEBT — actively to be closed

None of the three detected escape hatches is unclassified. This does not
discharge the implementation correspondence and other obligations tracked in
the open frontier linked above.
