-- SPDX-License-Identifier: MPL-2.0
-- Copyright (c) Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
-- Filesystem Model - Core Types and Definitions
--
-- This module defines the abstract filesystem model used throughout
-- the valence-shell verification. All operations are total and proven
-- to terminate.
--
-- The model is parametric in the type of the names that make up a path.
-- Every definition and theorem here holds for any name type with
-- decidable equality (`DecEq`), and names are compared only through
-- `decEq`. So no theorem rests on how one particular type, such as the
-- primitive `String`, implements equality. The concrete name type is
-- chosen where the model meets the shell.
--
-- File content is a list of bytes, `Fin 256`, compared by pattern matching
-- rather than as the primitive `Bits8`. No theorem in this layer uses an
-- axiom; `Filesystem.Axioms` is where one would have to be registered.

module Filesystem.Model

import Data.Bool
import public Data.Fin
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import public Decidable.Decidable
import public Decidable.Equality

%default total

--------------------------------------------------------------------------------
-- Path Representation
--------------------------------------------------------------------------------

||| A filesystem path over names of type `name`, stored leaf first: `Root`
||| is `/`, and `Cons c p` is the entry named `c` in the directory `p`. So
||| `/foo/bar` is `Cons "bar" (Cons "foo" Root)`, and its `parent` is `/foo`.
public export
data Path : (name : Type) -> Type where
  ||| Root path /
  Root : Path name
  ||| The entry with the given name, in the given directory
  Cons : name -> Path name -> Path name

%name Path p, q, r

||| Render a path root first, for display: `/`, `/foo`, `/foo/bar`.
||| `render` shows one name.
export
pathToString : (render : name -> String) -> Path name -> String
pathToString render Root = "/"
pathToString render (Cons c Root) = "/" ++ render c
pathToString render (Cons c p) = pathToString render p ++ "/" ++ render c

||| The rendering order, checked when this module is compiled.
pathToStringRootFirst :
  pathToString Prelude.id (Cons "bar" (Cons "foo" Root)) = "/foo/bar"
pathToStringRootFirst = Refl

||| Path equality is decidable whenever name equality is.
public export
DecEq name => DecEq (Path name) where
  decEq Root Root = Yes Refl
  decEq Root (Cons _ _) = No (\case Refl impossible)
  decEq (Cons _ _) Root = No (\case Refl impossible)
  decEq (Cons x xs) (Cons y ys) with (decEq x y)
    decEq (Cons x xs) (Cons x ys) | Yes Refl with (decEq xs ys)
      decEq (Cons x xs) (Cons x xs) | Yes Refl | Yes Refl = Yes Refl
      decEq (Cons x xs) (Cons x ys) | Yes Refl | No contra =
        No (\Refl => contra Refl)
    decEq (Cons x xs) (Cons y ys) | No contra =
      No (\Refl => contra Refl)

||| Boolean equality on paths, required by `Data.List.lookup` and `/=`. It
||| is `isYes . decEq`, so `pathEqRefl` and `pathEqSound` below reflect it
||| exactly, for every name type.
public export
DecEq name => Eq (Path name) where
  p == q = isYes (decEq p q)

||| Parent of a path
export
parent : Path name -> Maybe (Path name)
parent Root = Nothing
parent (Cons _ p) = Just p

||| Check if path is root
export
isRoot : Path name -> Bool
isRoot Root = True
isRoot _ = False

--------------------------------------------------------------------------------
-- Filesystem State
--------------------------------------------------------------------------------

||| A byte: one of the values 0 to 255, as Rust's `u8`. `Fin 256` compares
||| its values by pattern matching, so no theorem about bytes needs an
||| axiom (the primitive `Bits8` would need one).
public export
Byte : Type
Byte = Fin 256

||| File content represented as list of bytes
public export
FileContent : Type
FileContent = List Byte

||| A filesystem entry - either directory or file
public export
data FSEntry : Type where
  ||| Directory entry
  Dir : FSEntry
  ||| File entry with content
  File : FileContent -> FSEntry

||| Entry equality is decidable: entries are compared by their structure.
public export
DecEq FSEntry where
  decEq Dir Dir = Yes Refl
  decEq Dir (File _) = No (\case Refl impossible)
  decEq (File _) Dir = No (\case Refl impossible)
  decEq (File c1) (File c2) with (decEq c1 c2)
    decEq (File c1) (File c1) | Yes Refl = Yes Refl
    decEq (File c1) (File c2) | No contra = No (\Refl => contra Refl)

||| Boolean equality on filesystem entries. Like path equality it is
||| `isYes . decEq`, so `fsEntryEqRefl` and `fsEntryEqSound` reflect it.
public export
Eq FSEntry where
  e1 == e2 = isYes (decEq e1 e2)

||| Filesystem state mapping paths to entries
public export
record Filesystem (name : Type) where
  constructor MkFS
  ||| Mapping from paths to entries
  entries : List (Path name, FSEntry)

%name Filesystem fs, fs1, fs2

||| Empty filesystem (only root directory)
export
empty : Filesystem name
empty = MkFS []

--------------------------------------------------------------------------------
-- Filesystem Queries
--------------------------------------------------------------------------------

||| Check if a path exists in the filesystem
export
pathExists : DecEq name => Path name -> Filesystem name -> Bool
pathExists p (MkFS entries) =
  isJust $ lookup p entries

||| Get entry at path
export
getEntry : DecEq name => Path name -> Filesystem name -> Maybe FSEntry
getEntry p (MkFS entries) = lookup p entries

||| Check if path is a directory
export
isDirectory : DecEq name => Path name -> Filesystem name -> Bool
isDirectory p fs = case getEntry p fs of
  Just Dir => True
  _ => False

||| Check if path is a file
export
isFile : DecEq name => Path name -> Filesystem name -> Bool
isFile p fs = case getEntry p fs of
  Just (File _) => True
  _ => False

||| Get file content
export
getFileContent : DecEq name => Path name -> Filesystem name -> Maybe FileContent
getFileContent p fs = case getEntry p fs of
  Just (File content) => Just content
  _ => Nothing

||| Check if directory is empty
export
isDirEmpty : DecEq name => Path name -> Filesystem name -> Bool
isDirEmpty p (MkFS entries) =
  let children = filter (\(q, _) => parent q == Just p) entries
  in null children

--------------------------------------------------------------------------------
-- Filesystem Modification
--------------------------------------------------------------------------------

||| Add an entry to filesystem
public export
addEntry : Path name -> FSEntry -> Filesystem name -> Filesystem name
addEntry p entry (MkFS entries) =
  MkFS ((p, entry) :: entries)

||| Predicate: keep entries at paths other than `p`. Named (rather than
||| inlined as a lambda) so that proofs about `removeEntry` can refer to
||| the *same* predicate as the implementation — anonymous lambdas at
||| separate call sites don't unify in Idris2 0.8.0.
public export
keepIfNotP : DecEq name => Path name -> (Path name, FSEntry) -> Bool
keepIfNotP p (q, _) = p /= q

||| Remove an entry from filesystem
public export
removeEntry : DecEq name => Path name -> Filesystem name -> Filesystem name
removeEntry p (MkFS entries) =
  MkFS (filter (keepIfNotP p) entries)

||| `removeEntry p` depends only on the `keepIfNotP p` projection of the
||| entries list. If two filesystems agree on this projection, they are
||| observationally identical after `removeEntry p`. This is the
||| structural lemma underlying RMO's non-injectivity (see
||| `Filesystem.RMO.secureDeleteNotInjective`, which mirrors Coq's
||| `obliterate_not_injective`).
public export
removeEntryDeterminedByFilter :
  DecEq name =>
  (p : Path name) ->
  (fs1, fs2 : Filesystem name) ->
  filter (keepIfNotP p) (entries fs1)
    = filter (keepIfNotP p) (entries fs2) ->
  removeEntry p fs1 = removeEntry p fs2
removeEntryDeterminedByFilter p (MkFS e1) (MkFS e2) agreeOff =
  cong MkFS agreeOff

||| Update entry at path
public export
updateEntry : DecEq name => Path name -> FSEntry -> Filesystem name -> Filesystem name
updateEntry p entry fs =
  addEntry p entry (removeEntry p fs)

--------------------------------------------------------------------------------
-- Equality, reflected
--
-- Until 2026-12 path names were `String`s and file bytes were `Bits8`, both
-- compared with primitive `==`, and the lemmas below rested on the
-- registered axioms `axStringEqRefl` and `axBits8EqRefl`. Every boolean
-- equality in the model is now `isYes . decEq`, so reflexivity and
-- soundness are theorems, for every name type, with no axiom.
--------------------------------------------------------------------------------

||| `decEq` says yes to equal arguments, for any type with decidable equality.
export
decEqSelfYes : DecEq a => (x : a) -> isYes (decEq x x) = True
decEqSelfYes x with (decEq x x)
  decEqSelfYes x | Yes _ = Refl
  decEqSelfYes x | No contra = void (contra Refl)

||| A yes from `decEq` is an equality.
export
decEqYesSound : DecEq a => (x, y : a) -> isYes (decEq x y) = True -> x = y
decEqYesSound x y prf with (decEq x y)
  decEqYesSound x y prf | Yes eq = eq
  decEqYesSound x y prf | No _ = absurd prf

||| `Path` equality is reflexive, for every name type.
export
pathEqRefl : DecEq name => (p : Path name) -> (p == p) = True
pathEqRefl p = decEqSelfYes p

||| `Path` equality is sound: `p == q` is true only when `p = q`. This is the
||| `==`-to-`=` lemma that the `String`-named model could not prove.
export
pathEqSound : DecEq name => (p, q : Path name) -> (p == q) = True -> p = q
pathEqSound p q prf = decEqYesSound p q prf

||| Equality of file contents is reflexive. Formerly `(xs == xs) = True` on
||| `List Bits8`, which rested on `axBits8EqRefl`. Base's `Eq` on `Fin` is
||| opaque outside its own module, so the statement is now about `decEq`.
export
fileContentEqRefl : (c : FileContent) -> isYes (decEq c c) = True
fileContentEqRefl c = decEqSelfYes c

||| `FSEntry` equality is reflexive.
export
fsEntryEqRefl : (e : FSEntry) -> (e == e) = True
fsEntryEqRefl e = decEqSelfYes e

||| `FSEntry` equality is sound: `e1 == e2` is true only when `e1 = e2`.
export
fsEntryEqSound : (e1, e2 : FSEntry) -> (e1 == e2) = True -> e1 = e2
fsEntryEqSound e1 e2 prf = decEqYesSound e1 e2 prf

||| Tuple `(Path name, FSEntry)` equality reflexivity — combines `pathEqRefl`
||| and `fsEntryEqRefl` through the derived `Eq` instance.
export
entryEqRefl : DecEq name => (e : (Path name, FSEntry)) -> (e == e) = True
entryEqRefl (p, fe) =
  rewrite pathEqRefl p in
  rewrite fsEntryEqRefl fe in
  Refl

--------------------------------------------------------------------------------
-- Structural lemmas about addEntry / removeEntry / lookup
--
-- These are the algebraic backbone the reversibility theorems in
-- `Filesystem.Operations` and `Filesystem.Composition` are built on.
-- They live here (not in the downstream modules) because `addEntry`,
-- `removeEntry` and `keepIfNotP` reduce definitionally only inside their
-- defining module; exporting the *lemmas* lets callers reason about the
-- operations without the definitions leaking across the module boundary.
--------------------------------------------------------------------------------

||| `keepIfNotP p` rejects the key `p` itself. Closes the leaf on
||| `pathEqRefl`.
export
keepSelfFalse : DecEq name => (p : Path name) -> (e : FSEntry) ->
                keepIfNotP p (p, e) = False
keepSelfFalse p e = rewrite pathEqRefl p in Refl

||| `lookup` on a list whose head key is exactly `p` returns that head's
||| value — the first-match semantics collapse via `pathEqRefl`.
export
lookupConsSame : DecEq name => (p : Path name) -> (v : FSEntry) ->
                 (es : List (Path name, FSEntry)) ->
                 lookup p ((p, v) :: es) = Just v
lookupConsSame p v es = rewrite pathEqRefl p in Refl

||| Filtering out a key that does not occur is the identity. Structural
||| induction on the entry list; the head case splits on `p == k` and the
||| matching branch is discharged by the `lookup … = Nothing` hypothesis.
export
removeAbsentId : DecEq name => (p : Path name) -> (es : List (Path name, FSEntry)) ->
                 lookup p es = Nothing -> filter (keepIfNotP p) es = es
removeAbsentId p [] prf = Refl
removeAbsentId p ((k, v) :: rest) prf with (p == k) proof eqPK
  removeAbsentId p ((k, v) :: rest) prf | True  = absurd prf
  removeAbsentId p ((k, v) :: rest) prf | False =
    cong ((k, v) ::) (removeAbsentId p rest prf)

||| Core reversibility building block: removing a key immediately after
||| adding it, when the key was absent beforehand, restores the original
||| filesystem exactly (not merely up to `Equiv`). This is what makes
||| mkdir/rmdir and touch/rm honest inverses on their preconditions.
export
removeAddAbsent : DecEq name => (p : Path name) -> (e : FSEntry) ->
                  (fs : Filesystem name) ->
                  lookup p (entries fs) = Nothing ->
                  removeEntry p (addEntry p e fs) = fs
removeAddAbsent p e (MkFS es) prf =
  rewrite keepSelfFalse p e in cong MkFS (removeAbsentId p es prf)

||| Querying the entry just added returns exactly that entry.
export
getEntryAfterAdd : DecEq name => (p : Path name) -> (e : FSEntry) ->
                   (fs : Filesystem name) ->
                   getEntry p (addEntry p e fs) = Just e
getEntryAfterAdd p e (MkFS es) = lookupConsSame p e es

||| The path just added exists.
export
pathExistsAfterAdd : DecEq name => (p : Path name) -> (e : FSEntry) ->
                     (fs : Filesystem name) ->
                     pathExists p (addEntry p e fs) = True
pathExistsAfterAdd p e (MkFS es) = rewrite lookupConsSame p e es in Refl

||| Adding a `File` entry makes the path a file.
export
isFileAfterAddFile : DecEq name => (p : Path name) -> (c : FileContent) ->
                     (fs : Filesystem name) ->
                     isFile p (addEntry p (File c) fs) = True
isFileAfterAddFile p c (MkFS es) = rewrite lookupConsSame p (File c) es in Refl

||| Adding a `Dir` entry makes the path a directory.
export
isDirAfterAddDir : DecEq name => (p : Path name) -> (fs : Filesystem name) ->
                   isDirectory p (addEntry p Dir fs) = True
isDirAfterAddDir p (MkFS es) = rewrite lookupConsSame p Dir es in Refl

||| A non-existent path has no `lookup` result — bridges the boolean
||| `pathExists … = False` precondition to the propositional
||| `lookup … = Nothing` form the reversibility lemmas consume.
export
notExistsLookupNothing : DecEq name => (p : Path name) -> (fs : Filesystem name) ->
                         pathExists p fs = False ->
                         lookup p (entries fs) = Nothing
notExistsLookupNothing p (MkFS es) prf with (lookup p es)
  notExistsLookupNothing p (MkFS es) prf | Nothing  = Refl
  notExistsLookupNothing p (MkFS es) prf | (Just x) = absurd prf

||| `updateEntry p e` depends only on the `keepIfNotP p` projection of the
||| entries (the new value `e` is fixed): two filesystems agreeing off `p`
||| land on the same state after an update at `p`. The `updateEntry`
||| analogue of `removeEntryDeterminedByFilter`, and the structural basis
||| for RMO's `overwriteIrreversible` (overwrite discards whatever was at
||| `p`, so distinct originals collapse — information loss).
export
updateEntryDeterminedByFilter :
  DecEq name =>
  (p : Path name) -> (e : FSEntry) -> (fs1, fs2 : Filesystem name) ->
  filter (keepIfNotP p) (entries fs1)
    = filter (keepIfNotP p) (entries fs2) ->
  updateEntry p e fs1 = updateEntry p e fs2
updateEntryDeterminedByFilter p e fs1 fs2 agree =
  cong (addEntry p e) (removeEntryDeterminedByFilter p fs1 fs2 agree)

||| `filter` is idempotent: filtering an already-filtered list changes
||| nothing (every survivor already satisfies the predicate).
export
filterIdem : (f : a -> Bool) -> (xs : List a) ->
             filter f (filter f xs) = filter f xs
filterIdem f [] = Refl
filterIdem f (x :: xs) with (f x) proof fx
  filterIdem f (x :: xs) | True  = rewrite fx in cong (x ::) (filterIdem f xs)
  filterIdem f (x :: xs) | False = filterIdem f xs

||| Overwriting collapses: an update at `p` completely supersedes any
||| immediately preceding update at the same `p`. The earlier value is
||| gone — this is the write-write coalescing law.
export
updateOverwrite : DecEq name => (p : Path name) -> (e1, e2 : FSEntry) ->
                  (fs : Filesystem name) ->
                  updateEntry p e2 (updateEntry p e1 fs) = updateEntry p e2 fs
updateOverwrite p e1 e2 (MkFS es) =
  cong (\t => MkFS ((p, e2) :: t))
       (rewrite keepSelfFalse p e1 in filterIdem (keepIfNotP p) es)

||| Writing the value a filesystem already holds in canonical head
||| position is the identity. `canonical` says `p` sits at the head with
||| value `e` and the tail is `p`-free — exactly the shape left by a prior
||| write of `e` at `p`.
export
updateCanonicalId : DecEq name => (p : Path name) -> (e : FSEntry) ->
                    (fs : Filesystem name) ->
                    entries fs = (p, e) :: filter (keepIfNotP p) (entries fs) ->
                    updateEntry p e fs = fs
updateCanonicalId p e (MkFS es) canonical = cong MkFS (sym canonical)

||| Removing `p` after adding it on top of a `p`-cleared state is the same
||| as just clearing `p`. The stability law behind undo/redo: redoing a
||| removal (remove ∘ add ∘ remove) lands on the same state as the single
||| removal, with no residual dependence on the intervening add.
export
removeAddRemove : DecEq name => (p : Path name) -> (e : FSEntry) ->
                  (fs : Filesystem name) ->
                  removeEntry p (addEntry p e (removeEntry p fs))
                    = removeEntry p fs
removeAddRemove p e (MkFS es) =
  cong MkFS (rewrite keepSelfFalse p e in filterIdem (keepIfNotP p) es)

--------------------------------------------------------------------------------
-- Frame lemmas: what a change at one path leaves alone
--
-- Each operation of the model changes the entry at one path. These lemmas
-- say that every other path sees the entry it saw before. They close on
-- `pathEqSound`, so they hold for every name type.
--------------------------------------------------------------------------------

||| The empty filesystem has no entry at any path.
export
getEntryEmpty : DecEq name => (p : Path name) -> getEntry p Model.empty = Nothing
getEntryEmpty p = Refl

||| Adding an entry at `t` leaves the entry at every other path as it was.
export
getEntryAddOther : DecEq name => (t, q : Path name) -> (e : FSEntry) ->
                   (fs : Filesystem name) -> Not (t = q) ->
                   getEntry q (addEntry t e fs) = getEntry q fs
getEntryAddOther t q e (MkFS es) ne with (q == t) proof qt
  getEntryAddOther t q e (MkFS es) ne | True = void (ne (sym (pathEqSound q t qt)))
  getEntryAddOther t q e (MkFS es) ne | False = Refl

||| Filtering out the key `t` leaves the lookup of every other key as it was.
export
lookupRemoveOther : DecEq name => (t, q : Path name) ->
                    (es : List (Path name, FSEntry)) -> Not (t = q) ->
                    lookup q (filter (keepIfNotP t) es) = lookup q es
lookupRemoveOther t q [] ne = Refl
lookupRemoveOther t q ((k, v) :: rest) ne with (t == k) proof tk
  lookupRemoveOther t q ((k, v) :: rest) ne | True with (q == k) proof qk
    lookupRemoveOther t q ((k, v) :: rest) ne | True | True =
      void (ne (trans (pathEqSound t k tk) (sym (pathEqSound q k qk))))
    lookupRemoveOther t q ((k, v) :: rest) ne | True | False =
      lookupRemoveOther t q rest ne
  lookupRemoveOther t q ((k, v) :: rest) ne | False with (q == k) proof qk
    lookupRemoveOther t q ((k, v) :: rest) ne | False | True = Refl
    lookupRemoveOther t q ((k, v) :: rest) ne | False | False =
      lookupRemoveOther t q rest ne

||| Removing the entry at `t` leaves the entry at every other path as it was.
export
getEntryRemoveOther : DecEq name => (t, q : Path name) -> (fs : Filesystem name) ->
                      Not (t = q) -> getEntry q (removeEntry t fs) = getEntry q fs
getEntryRemoveOther t q (MkFS es) ne = lookupRemoveOther t q es ne

||| Updating the entry at `t` leaves the entry at every other path as it was.
export
getEntryUpdateOther : DecEq name => (t, q : Path name) -> (e : FSEntry) ->
                      (fs : Filesystem name) -> Not (t = q) ->
                      getEntry q (updateEntry t e fs) = getEntry q fs
getEntryUpdateOther t q e fs ne =
  trans (getEntryAddOther t q e (removeEntry t fs) ne)
        (getEntryRemoveOther t q fs ne)

--------------------------------------------------------------------------------
-- Filesystem Equivalence (Q5 option 3: propositional `All` / `Elem`)
--
-- 2026-06-03 migration: the previous `equiv : Filesystem -> Filesystem
-- -> Bool` used `Foldable.all` which does NOT reduce on `(x :: xs)`
-- under Idris2 0.8.0's elaboration — `all p (x :: xs) = (p x && all p
-- xs)` fails by `Refl`. That blocked `equivTrans` and
-- `cnoWriteSameContent`. Replacing with the propositional `All` /
-- `Elem` view from `Data.List.Quantifiers` makes every reasoning step
-- structural and pattern-matchable. Equivalence is now a proof object,
-- not a boolean computation.
--
-- Decidability bridge below for callers that genuinely need `Bool`.
--------------------------------------------------------------------------------

||| Two filesystems are equivalent if every entry of one is an `Elem`
||| of the other and vice versa (set-of-entries equality ignoring
||| order). Stored as two `All`-witnesses — one per direction.
public export
data Equiv : Filesystem name -> Filesystem name -> Type where
  MkEquiv :
    {0 fs1, fs2 : Filesystem name} ->
    All (\e => Elem e (entries fs2)) (entries fs1) ->
    All (\e => Elem e (entries fs1)) (entries fs2) ->
    Equiv fs1 fs2

--------------------------------------------------------------------------------
-- Equivalence laws
--------------------------------------------------------------------------------

||| `mapProperty`-shape helper: weaken each `Elem e xs` witness in an
||| `All`-list to `Elem e (y :: xs)` by `There`.
private
allThere :
  {0 ys : List (Path name, FSEntry)} -> {0 y : (Path name, FSEntry)} ->
  All (\e => Elem e ys) xs ->
  All (\e => Elem e (y :: ys)) xs
allThere []        = []
allThere (p :: ps) = There p :: allThere ps

||| Reflexivity of equivalence. Structural induction on the entries
||| list: every entry is at `Here`, and the recursive hypothesis weakens
||| via `allThere`. No primitive-eq axioms, no `believe_me`.
export
equivRefl : (fs : Filesystem name) -> Equiv fs fs
equivRefl (MkFS [])         = MkEquiv [] []
equivRefl (MkFS (e :: rest)) =
  let MkEquiv fwd bwd = equivRefl (MkFS rest)
  in MkEquiv (Here :: allThere fwd) (Here :: allThere bwd)

||| Symmetry of equivalence. Constructor reorder — the two `All`
||| witnesses just swap. (Replaces the boolean-form `andCommutative`
||| rewrite, which was the same idea expressed via `&&`.)
export
equivSym : Equiv fs1 fs2 -> Equiv fs2 fs1
equivSym (MkEquiv fwd bwd) = MkEquiv bwd fwd

||| Transitivity of equivalence. Each entry of `fs1` has an `Elem`
||| witness in `entries fs2` (via `fwd12`); use that witness to index
||| into `fwd23`, which gives an `Elem` witness in `entries fs3`.
||| `mapProperty` lifts this pointwise step to the whole `All`. The
||| backward direction is symmetric.
|||
||| Closes #119 Cat-B `equivTransProof` cleanly without the foldl
||| destructuring problem that blocked the boolean form.
export
equivTrans : Equiv fs1 fs2 -> Equiv fs2 fs3 -> Equiv fs1 fs3
equivTrans (MkEquiv fwd12 bwd12) (MkEquiv fwd23 bwd23) =
  MkEquiv (mapProperty (\elemIn2 => indexAll elemIn2 fwd23) fwd12)
          (mapProperty (\elemIn1 => indexAll elemIn1 bwd12) bwd23)

||| Every entry of a list is a member of that same list — the `All`/`Elem`
||| reflexivity witness underlying `equivRefl`, exposed as a reusable
||| building block for permutation-style equivalences.
export
allElemSelf : (es : List (Path name, FSEntry)) -> All (\e => Elem e es) es
allElemSelf []        = []
allElemSelf (x :: xs) = Here :: allThere (allElemSelf xs)

||| Swapping the first two entries of a filesystem yields an equivalent
||| filesystem. `Equiv` is set-of-entries equality, so reordering the head
||| pair is a no-op — proved purely by reshuffling `Elem` witnesses, with
||| no primitive-equality reasoning. This is the order-independence lemma
||| that makes commuting independent operations an `Equiv` theorem.
export
equivSwapHead : (a, b : (Path name, FSEntry)) -> (es : List (Path name, FSEntry)) ->
                Equiv (MkFS (a :: b :: es)) (MkFS (b :: a :: es))
equivSwapHead a b es =
  MkEquiv
    (There Here :: Here :: allThere (allThere (allElemSelf es)))
    (There Here :: Here :: allThere (allThere (allElemSelf es)))

||| Two `addEntry`s on top of the same filesystem commute up to `Equiv`.
||| The concrete filesystems differ only in the order of their first two
||| entries, so this is `equivSwapHead` lifted to the `addEntry` interface.
||| Holds unconditionally — even when the two keys coincide — because
||| `Equiv` is order- and multiplicity-tolerant on the shared tail.
export
equivAddSwap : (p1 : Path name) -> (e1 : FSEntry) ->
               (p2 : Path name) -> (e2 : FSEntry) -> (fs : Filesystem name) ->
               Equiv (addEntry p1 e1 (addEntry p2 e2 fs))
                     (addEntry p2 e2 (addEntry p1 e1 fs))
equivAddSwap p1 e1 p2 e2 (MkFS es) = equivSwapHead (p1, e1) (p2, e2) es
