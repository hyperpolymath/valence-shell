-- SPDX-License-Identifier: MPL-2.0
-- Copyright (c) Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
-- Filesystem Composition - Operation Sequences and Undo/Redo
--
-- Proves that sequences of reversible operations are themselves reversible.
-- This is the foundation for the undo/redo mechanism.

module Filesystem.Composition

import Filesystem.Model
import Filesystem.Operations
import Data.List
import Data.List.Quantifiers
import Data.Nat

%default total

--------------------------------------------------------------------------------
-- Operation Type
--------------------------------------------------------------------------------

||| Abstract representation of filesystem operations
public export
data Operation : (name : Type) -> Type where
  ||| Create directory
  OpMkdir : Path name -> Operation name
  ||| Remove directory
  OpRmdir : Path name -> Operation name
  ||| Create file
  OpTouch : Path name -> Operation name
  ||| Remove file
  OpRm : Path name -> Operation name
  ||| Write to file
  OpWrite : Path name -> FileContent -> Operation name

%name Operation op, op1, op2

||| Check if operation is reversible
export
isReversible : Operation name -> Bool
isReversible (OpMkdir _) = True
isReversible (OpRmdir _) = True
isReversible (OpTouch _) = True
isReversible (OpRm _) = True
isReversible (OpWrite _ _) = True

||| All operations are reversible in our model
export
allOpsReversible : (op : Operation name) -> isReversible op = True
allOpsReversible (OpMkdir _) = Refl
allOpsReversible (OpRmdir _) = Refl
allOpsReversible (OpTouch _) = Refl
allOpsReversible (OpRm _) = Refl
allOpsReversible (OpWrite _ _) = Refl

--------------------------------------------------------------------------------
-- Inverse Operation
--------------------------------------------------------------------------------

||| Compute the inverse of an operation
export
inverse : Operation name -> Operation name
inverse (OpMkdir p) = OpRmdir p
inverse (OpRmdir p) = OpMkdir p
inverse (OpTouch p) = OpRm p
inverse (OpRm p) = OpTouch p
inverse (OpWrite p content) = OpWrite p content  -- Need old content!

||| Inverse of inverse is identity
export
inverseInvolution : (op : Operation name) -> inverse (inverse op) = op
inverseInvolution (OpMkdir p) = Refl
inverseInvolution (OpRmdir p) = Refl
inverseInvolution (OpTouch p) = Refl
inverseInvolution (OpRm p) = Refl
inverseInvolution (OpWrite p c) = Refl

||| The one path an operation reads or changes.
public export
target : Operation name -> Path name
target (OpMkdir p) = p
target (OpRmdir p) = p
target (OpTouch p) = p
target (OpRm p) = p
target (OpWrite p _) = p

||| Undoing an operation acts on the path the operation acted on.
export
targetInverse : (op : Operation name) -> target (inverse op) = target op
targetInverse (OpMkdir p) = Refl
targetInverse (OpRmdir p) = Refl
targetInverse (OpTouch p) = Refl
targetInverse (OpRm p) = Refl
targetInverse (OpWrite p c) = Refl

--------------------------------------------------------------------------------
-- Operation Application
--------------------------------------------------------------------------------

||| Apply a single operation to filesystem.
|||
||| Total: bypasses the precondition-requiring wrappers from `Filesystem.
||| Operations` (mkdir/rmdir/touch/rm/writeFile) by calling the underlying
||| primitives from `Filesystem.Model` directly. The semantics match: the
||| precondition-checking wrappers' bodies are `addEntry p Dir fs` etc.
||| Precondition-aware variants live in `Filesystem.Operations` for
||| theorem-proving contexts; this one is for sequence composition.
public export
applyOp : DecEq name => Operation name -> Filesystem name -> Filesystem name
applyOp (OpMkdir p) fs   = addEntry p Dir fs
applyOp (OpRmdir p) fs   = removeEntry p fs
applyOp (OpTouch p) fs   = addEntry p (File []) fs
applyOp (OpRm p) fs      = removeEntry p fs
applyOp (OpWrite p c) fs = updateEntry p (File c) fs

||| Apply a sequence of operations
public export
applySequence : DecEq name => List (Operation name) -> Filesystem name -> Filesystem name
applySequence [] fs = fs
applySequence (op :: ops) fs = applySequence ops (applyOp op fs)

--------------------------------------------------------------------------------
-- Single-operation reversibility
--------------------------------------------------------------------------------

||| When an operation may be cleanly undone-then-redone at a given state.
||| The additive operations (mkdir/touch) require their path to be absent —
||| otherwise the create shadows an existing entry and the round-trip loses
||| it. The subtractive and write operations are always applicable in this
||| (redo) sense.
public export
Applicable : DecEq name => Operation name -> Filesystem name -> Type
Applicable (OpMkdir p)   fs = lookup p (entries fs) = Nothing
Applicable (OpTouch p)   fs = lookup p (entries fs) = Nothing
Applicable (OpRmdir p)   fs = Unit
Applicable (OpRm p)      fs = Unit
Applicable (OpWrite p c) fs = Unit

||| Operation-level redo law: re-applying `op` after undoing it, on top of
||| `applyOp op fs`, returns to `applyOp op fs`. This
||| `op ∘ inverse op ∘ op = op` identity is exactly what makes the
||| undo→redo round-trip an identity (see `undoRedoIdentity`). Proved by
||| cases: additive ops via `removeAddAbsent` (needing `Applicable`),
||| subtractive ops via `removeAddRemove`, the write op via `updateOverwrite`.
export
opInvOpId : DecEq name => (op : Operation name) -> (fs : Filesystem name) -> Applicable op fs ->
            applyOp op (applyOp (inverse op) (applyOp op fs)) = applyOp op fs
opInvOpId (OpMkdir p) fs prf =
  cong (addEntry p Dir) (removeAddAbsent p Dir fs prf)
opInvOpId (OpTouch p) fs prf =
  cong (addEntry p (File [])) (removeAddAbsent p (File []) fs prf)
opInvOpId (OpRmdir p) fs _ = removeAddRemove p Dir fs
opInvOpId (OpRm p) fs _ = removeAddRemove p (File []) fs
opInvOpId (OpWrite p c) fs _ =
  trans (updateOverwrite p (File c) (File c) (updateEntry p (File c) fs))
        (updateOverwrite p (File c) (File c) fs)

--------------------------------------------------------------------------------
-- Reversibility of Sequences
--------------------------------------------------------------------------------

||| Sequences can be split and reversed independently.
export
sequenceSplit :
  DecEq name =>
  (ops1, ops2 : List (Operation name)) ->
  (fs : Filesystem name) ->
  applySequence (ops1 ++ ops2) fs =
  applySequence ops2 (applySequence ops1 fs)
sequenceSplit [] ops2 fs = Refl
sequenceSplit (op :: ops1) ops2 fs =
  rewrite sequenceSplit ops1 ops2 (applyOp op fs) in Refl

||| Reverse of concatenation is concatenation of reverses (reversed).
||| Closes via `Data.List.revAppend` from Idris2 0.8.0's base stdlib.
||| The stdlib lemma is stated with the equality symmetric to ours
||| (`revAppend xs ys : reverse ys ++ reverse xs = reverse (xs ++ ys)`),
||| so we apply `sym`. The local restatement keeps call sites stable
||| and matches the conventional "concatenation distributes over
||| reverse" framing.
export
reverseConcat :
  (xs, ys : List a) ->
  reverse (xs ++ ys) = reverse ys ++ reverse xs
reverseConcat xs ys = sym (revAppend xs ys)

||| A trace is reversible when every operation genuinely inverts at the
||| state it runs on. This replaces the vacuous `All (isReversible op =
||| True)` premise (`isReversible` is constantly `True`, so it carried no
||| information): the real content of "the sequence can be undone" is that
||| each step's inverse actually restores that step's input state.
public export
data TraceReversible : DecEq name => List (Operation name) -> Filesystem name -> Type where
  ||| The empty trace is reversible from any state.
  TNil : DecEq name => {0 fs : Filesystem name} -> TraceReversible [] fs
  ||| A `op :: ops` trace is reversible from `fs` when `op` inverts at `fs`
  ||| and `ops` is reversible from the resulting state `applyOp op fs`.
  TCons : DecEq name => {0 op : Operation name} -> {0 ops : List (Operation name)} ->
          {0 fs : Filesystem name} ->
          (applyOp (inverse op) (applyOp op fs) = fs) ->
          TraceReversible ops (applyOp op fs) ->
          TraceReversible (op :: ops) fs

||| `reverse` peels its head to the tail end. Derived from the local
||| `reverseConcat` (concatenation distributes over reverse).
reverseCons : (x : a) -> (xs : List a) -> reverse (x :: xs) = reverse xs ++ [x]
reverseCons x xs = reverseConcat [x] xs

||| Reversing a sequence and applying inverses undoes the sequence.
|||
||| The key theorem behind undo/redo: applying `ops` to `fs` and then the
||| reversed list of inverses returns to `fs` — provided the trace is
||| genuinely reversible (`TraceReversible`). By induction on that witness:
||| the head's inverse cancels the head (its `applyOp (inverse op) ∘ applyOp
||| op = id` field) while the inductive hypothesis cancels the tail,
||| stitched together with `reverseCons` and `sequenceSplit`.
export
sequenceReversible :
  DecEq name =>
  (ops : List (Operation name)) ->
  (fs : Filesystem name) ->
  TraceReversible ops fs ->
  applySequence (reverse (map Composition.inverse ops)) (applySequence ops fs) = fs
sequenceReversible [] fs TNil = Refl
sequenceReversible (op :: ops) fs (TCons revOp rest) =
  rewrite reverseCons (inverse op) (map Composition.inverse ops) in
  rewrite sequenceSplit (reverse (map Composition.inverse ops)) [inverse op]
                        (applySequence ops (applyOp op fs)) in
  rewrite sequenceReversible ops (applyOp op fs) rest in
  revOp

--------------------------------------------------------------------------------
-- Composition Properties
--------------------------------------------------------------------------------

||| Composition of reversible operations is reversible.
|||
||| The previous `isReversible op = True` hypotheses were vacuous (every op
||| satisfies that boolean), so the old statement was a non-theorem — e.g.
||| `OpWrite` discards the old content and does not actually invert. The
||| faithful hypotheses are the genuine per-step reversibility facts:
||| `op1` reverses at the intermediate state `applyOp op2 fs`, and `op2`
||| reverses at `fs`. Given those, the composite reverses by rewriting the
||| inner step then discharging the outer. Callers supply the hypotheses
||| from the single-op reversibility theorems (`removeAddAbsent`,
||| `mkdirRmdirReversible`, …).
export
compositionReversible :
  DecEq name =>
  (op1, op2 : Operation name) ->
  (fs : Filesystem name) ->
  (rev1 : applyOp (inverse op1) (applyOp op1 (applyOp op2 fs)) = applyOp op2 fs) ->
  (rev2 : applyOp (inverse op2) (applyOp op2 fs) = fs) ->
  applyOp (inverse op2) (applyOp (inverse op1) (applyOp op1 (applyOp op2 fs))) = fs
compositionReversible op1 op2 fs rev1 rev2 = rewrite rev1 in rev2

--------------------------------------------------------------------------------
-- Undo/Redo Stack
--------------------------------------------------------------------------------

||| Undo/redo state with operation history
public export
record UndoState (name : Type) where
  constructor MkUndoState
  ||| Current filesystem
  current : Filesystem name
  ||| Undo stack (operations that can be undone)
  undoStack : List (Operation name)
  ||| Redo stack (operations that can be redone)
  redoStack : List (Operation name)

||| Initial undo state
public export
initialUndoState : Filesystem name -> UndoState name
initialUndoState fs = MkUndoState fs [] []

||| Execute an operation and add to undo stack
public export
execute : DecEq name => Operation name -> UndoState name -> UndoState name
execute op (MkUndoState fs undos redos) =
  MkUndoState (applyOp op fs) (op :: undos) []  -- Clear redo stack

||| Undo the last operation
public export
undo : DecEq name => UndoState name -> Maybe (UndoState name)
undo (MkUndoState fs [] redos) = Nothing  -- Nothing to undo
undo (MkUndoState fs (op :: undos) redos) =
  Just $ MkUndoState (applyOp (Composition.inverse op) fs) undos (op :: redos)

||| Redo the last undone operation
public export
redo : DecEq name => UndoState name -> Maybe (UndoState name)
redo (MkUndoState fs undos []) = Nothing  -- Nothing to redo
redo (MkUndoState fs undos (op :: redos)) =
  Just $ MkUndoState (applyOp op fs) (op :: undos) redos

||| Undo followed by redo is identity.
|||
||| After `execute op`, one `undo` then one `redo` returns to the executed
||| state. Reduces (via the `public export` execute/undo/redo) to the
||| operation-level redo law `applyOp op ∘ applyOp (inverse op) ∘ applyOp
||| op = applyOp op`, i.e. `opInvOpId`, whence the `Applicable op` premise
||| (needed only so additive ops are not shadowing an existing entry).
||| `fromJust` (partial, undefined in Idris2 0.8.0) is avoided via the
||| Maybe-monadic `undo >>= redo` shape.
export
undoRedoIdentity :
  DecEq name =>
  (state : UndoState name) ->
  (op : Operation name) ->
  Applicable op (current state) ->
  (Composition.undo (execute op state) >>= Composition.redo) = Just (execute op state)
undoRedoIdentity (MkUndoState fs u r) op prf =
  cong (\x => Just (MkUndoState x (op :: u) [])) (opInvOpId op fs prf)

||| Apply a Maybe-returning function n times.
public export
applyN : Nat -> (a -> Maybe a) -> a -> Maybe a
applyN Z f x = Just x
applyN (S k) f x = f x >>= applyN k f

||| Right identity for the `Maybe` bind.
bindRightId : (m : Maybe a) -> (m >>= Just) = m
bindRightId Nothing  = Refl
bindRightId (Just x) = Refl

||| Associativity of the `Maybe` bind.
bindAssoc : (m : Maybe a) -> (f : a -> Maybe b) -> (g : b -> Maybe c) ->
            ((m >>= f) >>= g) = (m >>= (\x => f x >>= g))
bindAssoc Nothing  f g = Refl
bindAssoc (Just x) f g = Refl

||| Congruence for the `Maybe` bind under a pointwise-equal continuation.
||| Proved by casing on the `Maybe`, so it needs no functional
||| extensionality.
bindCong : (m : Maybe a) -> {0 g1, g2 : a -> Maybe b} ->
           ((y : a) -> g1 y = g2 y) -> (m >>= g1) = (m >>= g2)
bindCong Nothing  h = Refl
bindCong (Just y) h = h y

||| `applyN (S n)` peels its last iteration to the end: iterating `f`
||| `n + 1` times equals iterating `n` times then once more. Kleisli
||| associativity for the `n`-fold composition — the lemma that lets the
||| final redo line up with the first undo.
applyNSnoc : (n : Nat) -> (f : a -> Maybe a) -> (x : a) ->
             applyN (S n) f x = (applyN n f x >>= f)
applyNSnoc Z     f x = trans (bindCong (f x) (\y => Refl)) (bindRightId (f x))
applyNSnoc (S k) f x =
  trans (bindCong (f x) (\y => applyNSnoc k f y))
        (sym (bindAssoc (f x) (applyN k f) f))

||| A state is `n`-fold undoable when each of the next `n` undos is exactly
||| cancelled by a redo. Honest replacement for the old
||| `LTE n (length (undoStack state))` premise: stack depth alone does not
||| guarantee the round-trip (the operations must actually reverse). This
||| witness records, level by level, that `undo` then `redo` returns to the
||| same state — the undo/redo-stack analogue of `TraceReversible`.
public export
data Undoable : DecEq name => Nat -> UndoState name -> Type where
  ||| Zero undos: trivially undoable.
  UZ : DecEq name => {0 st : UndoState name} -> Undoable Z st
  ||| One undo to `s'` that a `redo` cancels, then `n` more from `s'`.
  US : DecEq name => {0 st : UndoState name} -> {0 n : Nat} ->
       (s' : UndoState name) ->
       undo st = Just s' ->
       redo s' = Just st ->
       Undoable n s' ->
       Undoable (S n) st

||| Multiple undos can all be redone: `n` undos followed by `n` redos is
||| the identity, for any `n`-fold-undoable state.
|||
||| The previous `LTE n (length (undoStack state))` premise was not enough
||| to make this true — a deep stack of *irreversible* steps would not
||| round-trip — so the theorem is stated over the `Undoable` witness that
||| supplies the per-level cancellation. Proof by induction on that
||| witness: `applyNSnoc` untangles the interleaving (redo peels off in the
||| reverse order the undos were pushed), the `Maybe` monad laws
||| (`bindAssoc`, `bindCong`) re-associate the composition, and each level's
||| `undo`/`redo` fields close the round-trip.
export
undoRedoComposition :
  DecEq name =>
  (state : UndoState name) ->
  (n : Nat) ->
  Undoable n state ->
  (applyN n Composition.undo state >>= applyN n Composition.redo) = Just state
undoRedoComposition state Z UZ = Refl
undoRedoComposition state (S n) (US s' uEq rEq inner) =
  rewrite uEq in
  trans (bindCong (applyN n Composition.undo s')
                  (\z => applyNSnoc n Composition.redo z))
        (trans (sym (bindAssoc (applyN n Composition.undo s')
                               (applyN n Composition.redo) Composition.redo))
               (rewrite undoRedoComposition s' n inner in rEq))

--------------------------------------------------------------------------------
-- Redo then undo
--------------------------------------------------------------------------------

||| Redo followed by undo is the identity, from any state with something to
||| redo, provided the redone operation genuinely inverts at the current
||| filesystem.
|||
||| This is the direction `undoRedoIdentity` does not cover: it starts from an
||| arbitrary redo stack, not from a state reached by `execute`. The premise
||| is the same per-step reversibility fact `TraceReversible` records. It is
||| a real premise: an operation re-applied by `redo` must carry everything
||| its inverse needs. (An implementation that redoes an operation but drops
||| the data its inverse needs satisfies `undoRedoIdentity` on the filesystem
||| component and still breaks this law.)
export
redoUndoIdentity :
  DecEq name =>
  (fs : Filesystem name) ->
  (undos, redos : List (Operation name)) ->
  (op : Operation name) ->
  applyOp (Composition.inverse op) (applyOp op fs) = fs ->
  (Composition.redo (MkUndoState fs undos (op :: redos)) >>= Composition.undo)
    = Just (MkUndoState fs undos (op :: redos))
redoUndoIdentity fs undos redos op prf =
  cong (\x => Just (MkUndoState x undos (op :: redos))) prf

||| Undo, redo, undo is the same as undo.
|||
||| After `execute op`, undoing, redoing and undoing again lands on the state
||| the first undo reached: filesystem, undo stack and redo stack alike. A
||| corollary of `undoRedoIdentity`, which equates whole `UndoState`s and so
||| already fixes the undo stack that the second undo reads.
export
undoRedoUndoIdentity :
  DecEq name =>
  (state : UndoState name) ->
  (op : Operation name) ->
  Applicable op (current state) ->
  ((Composition.undo (execute op state) >>= Composition.redo) >>= Composition.undo)
    = Composition.undo (execute op state)
undoRedoUndoIdentity state op prf =
  cong (>>= Composition.undo) (undoRedoIdentity state op prf)

||| A state is `n`-fold redoable when each of the next `n` redos is exactly
||| cancelled by an undo. The mirror image of `Undoable`.
public export
data Redoable : DecEq name => Nat -> UndoState name -> Type where
  ||| Zero redos: trivially redoable.
  RZ : DecEq name => {0 st : UndoState name} -> Redoable Z st
  ||| One redo to `s'` that an `undo` cancels, then `n` more from `s'`.
  RS : DecEq name => {0 st : UndoState name} -> {0 n : Nat} ->
       (s' : UndoState name) ->
       redo st = Just s' ->
       undo s' = Just st ->
       Redoable n s' ->
       Redoable (S n) st

||| `Redoable` is inhabited whenever the operation on top of the redo stack
||| inverts at the current filesystem: one step of the witness, built from
||| the same premise as `redoUndoIdentity`.
export
redoableStep :
  DecEq name =>
  (fs : Filesystem name) ->
  (undos, redos : List (Operation name)) ->
  (op : Operation name) ->
  applyOp (Composition.inverse op) (applyOp op fs) = fs ->
  Redoable n (MkUndoState (applyOp op fs) (op :: undos) redos) ->
  Redoable (S n) (MkUndoState fs undos (op :: redos))
redoableStep fs undos redos op prf rest =
  RS (MkUndoState (applyOp op fs) (op :: undos) redos)
     Refl
     (cong (\x => Just (MkUndoState x undos (op :: redos))) prf)
     rest

||| Multiple redos can all be undone: `n` redos followed by `n` undos is the
||| identity, for any `n`-fold-redoable state. The mirror image of
||| `undoRedoComposition`, by the same induction with the roles of `undo`
||| and `redo` exchanged.
export
redoUndoComposition :
  DecEq name =>
  (state : UndoState name) ->
  (n : Nat) ->
  Redoable n state ->
  (applyN n Composition.redo state >>= applyN n Composition.undo) = Just state
redoUndoComposition state Z RZ = Refl
redoUndoComposition state (S n) (RS s' rEq uEq inner) =
  rewrite rEq in
  trans (bindCong (applyN n Composition.redo s')
                  (\z => applyNSnoc n Composition.undo z))
        (trans (sym (bindAssoc (applyN n Composition.redo s')
                               (applyN n Composition.undo) Composition.undo))
               (rewrite redoUndoComposition s' n inner in uEq))
