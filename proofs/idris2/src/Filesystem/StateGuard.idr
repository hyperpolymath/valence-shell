-- SPDX-License-Identifier: MPL-2.0
-- Copyright (c) Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
-- The deny rule for the shell's state directory, on the path model.
--
-- The shell keeps its journal and other state in a directory of its own
-- (route plan OD-57, OD-67), and refuses an operation whose target is that
-- directory, lies under it, or is one of its ancestors. This module proves
-- what that rule buys in the filesystem model of `Filesystem.Model`, for
-- every name type:
--
--   * an operation whose target is not at or under the state directory
--     leaves every entry at or under it unchanged (`opKeepsState`), and so
--     does a sequence of such operations (`sequenceKeepsState`);
--   * so does any run of executes, undos and redos that starts from undo
--     and redo stacks holding only such operations (`reachesKeepsState`):
--     undo and redo apply only operations that passed the rule when they
--     were executed, and the stacks keep holding only those;
--   * the hypothesis is needed and can be met: an operation on the state
--     directory itself changes it (`unguardedChangesState`), and two
--     different names under the root pass the rule against each other
--     (`siblingsGuarded`). `Filesystem.Names` checks both at byte names.
--
-- What this does not prove. Each operation of the model changes the entry
-- at one path; the model has no recursive removal and no rename of a
-- subtree. So only the first half of the rule is used: no target at or
-- under the state directory. The second half, no target above it, protects
-- the state directory from operations on a whole subtree, and stays an
-- open obligation until the model has such operations (route plan OD-70).
-- Nor does this say anything about the Rust code, which checks the rule in
-- `impl/rust-cli/src/session_state.rs`; that it matches the model is not
-- proved.
--
-- `Filesystem.StateProtection` states the same rule over object
-- identities (device and inode), the way the shell checks it. This module
-- states it over paths, the way the model and its undo and redo work.
-- Neither result implies the other.

module Filesystem.StateGuard

import Data.List.Quantifiers
import Filesystem.Model
import Filesystem.Composition

%default total

--------------------------------------------------------------------------------
-- Where a path lies
--------------------------------------------------------------------------------

||| `Under s t`: the path `t` is `s` or lies below it. Paths are written
||| leaf first, so the children of `q` are the paths `Cons c q`.
public export
data Under : Path name -> Path name -> Type where
  UnderHere : Under s s
  UnderChild : Under s q -> Under s (Cons c q)

||| The root lies under no path but itself.
export
notUnderRoot : Not (s = Root) -> Not (Under s Root)
notUnderRoot different UnderHere = different Refl

export
notUnderCons : Not (s = Cons c q) -> Not (Under s q) -> Not (Under s (Cons c q))
notUnderCons different _ UnderHere = different Refl
notUnderCons _ notBelow (UnderChild below) = notBelow below

||| Whether `t` is `s` or lies below it is decidable.
public export
decUnder : DecEq name => (s, t : Path name) -> Dec (Under s t)
decUnder s Root with (decEq s Root)
  decUnder Root Root | Yes Refl = Yes UnderHere
  decUnder s Root | No different = No (notUnderRoot different)
decUnder s (Cons c q) with (decEq s (Cons c q))
  decUnder (Cons c q) (Cons c q) | Yes Refl = Yes UnderHere
  decUnder s (Cons c q) | No different with (decUnder s q)
    decUnder s (Cons c q) | No different | Yes below = Yes (UnderChild below)
    decUnder s (Cons c q) | No different | No notBelow =
      No (notUnderCons different notBelow)

--------------------------------------------------------------------------------
-- The rule
--------------------------------------------------------------------------------

||| The deny rule: the target `t` is neither at or under the state
||| directory `s`, nor above it.
public export
Guarded : Path name -> Path name -> Type
Guarded s t = (Not (Under s t), Not (Under t s))

||| Whether a target passes the rule is decidable.
public export
decGuarded : DecEq name => (s, t : Path name) -> Dec (Guarded s t)
decGuarded s t with (decUnder s t)
  decGuarded s t | Yes below = No (\guarded => fst guarded below)
  decGuarded s t | No notBelow with (decUnder t s)
    decGuarded s t | No notBelow | Yes above = No (\guarded => snd guarded above)
    decGuarded s t | No notBelow | No notAbove = Yes (notBelow, notAbove)

||| The half of the rule that the model's operations need: the operation's
||| target is not the state directory and does not lie under it.
public export
OutsideState : Path name -> Operation name -> Type
OutsideState s op = Not (Under s (target op))

||| `KeepsState s before after`: every entry at or under `s` is the same in
||| `after` as in `before`.
public export
KeepsState : {name : Type} -> DecEq name =>
             Path name -> Filesystem name -> Filesystem name -> Type
KeepsState s before after =
  (q : Path name) -> Under s q -> getEntry q after = getEntry q before

export
keepsRefl : DecEq name => (s : Path name) -> (fs : Filesystem name) ->
            KeepsState s fs fs
keepsRefl s fs q below = Refl

export
keepsTrans : DecEq name => {s : Path name} -> {a, b, c : Filesystem name} ->
             KeepsState s a b -> KeepsState s b c -> KeepsState s a c
keepsTrans ab bc q below = trans (bc q below) (ab q below)

--------------------------------------------------------------------------------
-- One operation
--------------------------------------------------------------------------------

||| An operation changes the entry at its target and at no other path.
export
applyOpFrame : DecEq name => (op : Operation name) -> (fs : Filesystem name) ->
               (q : Path name) -> Not (target op = q) ->
               getEntry q (applyOp op fs) = getEntry q fs
applyOpFrame (OpMkdir p) fs q different = getEntryAddOther p q Dir fs different
applyOpFrame (OpRmdir p) fs q different = getEntryRemoveOther p q fs different
applyOpFrame (OpTouch p) fs q different = getEntryAddOther p q (File []) fs different
applyOpFrame (OpRm p) fs q different = getEntryRemoveOther p q fs different
applyOpFrame (OpWrite p c) fs q different = getEntryUpdateOther p q (File c) fs different

outsideDiffers : Not (Under s t) -> Under s q -> Not (t = q)
outsideDiffers outside below Refl = outside below

||| An operation whose target is not at or under `s` leaves every entry at
||| or under `s` unchanged.
export
opKeepsState : DecEq name => (s : Path name) -> (op : Operation name) ->
               (fs : Filesystem name) -> OutsideState s op ->
               KeepsState s fs (applyOp op fs)
opKeepsState s op fs outside q below =
  applyOpFrame op fs q (outsideDiffers outside below)

||| The same, for an operation that passes the whole rule.
export
guardedOpKeepsState : DecEq name => (s : Path name) -> (op : Operation name) ->
                      (fs : Filesystem name) -> Guarded s (target op) ->
                      KeepsState s fs (applyOp op fs)
guardedOpKeepsState s op fs guarded = opKeepsState s op fs (fst guarded)

||| Undoing an operation acts where the operation acted.
export
inverseOutside : (s : Path name) -> (op : Operation name) ->
                 OutsideState s op -> OutsideState s (inverse op)
inverseOutside s op outside below =
  outside (replace {p = Under s} (targetInverse op) below)

--------------------------------------------------------------------------------
-- Sequences
--------------------------------------------------------------------------------

||| A sequence of operations that each pass the rule leaves every entry at
||| or under `s` unchanged.
export
sequenceKeepsState : DecEq name => (s : Path name) ->
                     (ops : List (Operation name)) -> (fs : Filesystem name) ->
                     All (OutsideState s) ops ->
                     KeepsState s fs (applySequence ops fs)
sequenceKeepsState s [] fs [] = keepsRefl s fs
sequenceKeepsState s (op :: ops) fs (outside :: rest) =
  keepsTrans {a = fs} {b = applyOp op fs} {c = applySequence ops (applyOp op fs)}
             (opKeepsState s op fs outside)
             (sequenceKeepsState s ops (applyOp op fs) rest)

--------------------------------------------------------------------------------
-- Undo and redo
--------------------------------------------------------------------------------

||| Both stacks hold only operations that passed the rule.
public export
record StacksGuarded (s : Path name) (st : UndoState name) where
  constructor MkStacksGuarded
  undosOutside : All (OutsideState s) (undoStack st)
  redosOutside : All (OutsideState s) (redoStack st)

||| A fresh shell's stacks are empty, so they hold nothing else.
export
initialGuarded : (s : Path name) -> (fs : Filesystem name) ->
                 StacksGuarded s (initialUndoState fs)
initialGuarded s fs = MkStacksGuarded [] []

export
executeKeepsState : DecEq name => (s : Path name) -> (op : Operation name) ->
                    (st : UndoState name) -> OutsideState s op ->
                    KeepsState s (current st) (current (execute op st))
executeKeepsState s op (MkUndoState fs u r) outside = opKeepsState s op fs outside

export
executeGuarded : DecEq name => {s : Path name} -> (op : Operation name) ->
                 (st : UndoState name) -> OutsideState s op ->
                 StacksGuarded s st -> StacksGuarded s (execute op st)
executeGuarded op (MkUndoState fs u r) outside (MkStacksGuarded undos redos) =
  MkStacksGuarded (outside :: undos) []

||| Undo applies the inverse of an operation that passed the rule, so it
||| leaves every entry at or under `s` unchanged.
export
undoKeepsState : DecEq name => (s : Path name) -> (st : UndoState name) ->
                 {0 st' : UndoState name} -> StacksGuarded s st ->
                 Composition.undo st = Just st' ->
                 KeepsState s (current st) (current st')
undoKeepsState s (MkUndoState fs [] r) _ Refl impossible
undoKeepsState s (MkUndoState fs (op :: u) r) (MkStacksGuarded (outside :: _) _) Refl =
  opKeepsState s (inverse op) fs (inverseOutside s op outside)

export
undoGuarded : DecEq name => {s : Path name} -> (st : UndoState name) ->
              {0 st' : UndoState name} -> StacksGuarded s st ->
              Composition.undo st = Just st' -> StacksGuarded s st'
undoGuarded (MkUndoState fs [] r) _ Refl impossible
undoGuarded (MkUndoState fs (op :: u) r) (MkStacksGuarded (outside :: undos) redos) Refl =
  MkStacksGuarded undos (outside :: redos)

||| Redo applies an operation that passed the rule, so it leaves every
||| entry at or under `s` unchanged.
export
redoKeepsState : DecEq name => (s : Path name) -> (st : UndoState name) ->
                 {0 st' : UndoState name} -> StacksGuarded s st ->
                 Composition.redo st = Just st' ->
                 KeepsState s (current st) (current st')
redoKeepsState s (MkUndoState fs u []) _ Refl impossible
redoKeepsState s (MkUndoState fs u (op :: r)) (MkStacksGuarded _ (outside :: _)) Refl =
  opKeepsState s op fs outside

export
redoGuarded : DecEq name => {s : Path name} -> (st : UndoState name) ->
              {0 st' : UndoState name} -> StacksGuarded s st ->
              Composition.redo st = Just st' -> StacksGuarded s st'
redoGuarded (MkUndoState fs u []) _ Refl impossible
redoGuarded (MkUndoState fs u (op :: r)) (MkStacksGuarded undos (outside :: redos)) Refl =
  MkStacksGuarded (outside :: undos) redos

||| `Reaches s st st'`: the shell gets from `st` to `st'` by executing
||| operations whose targets are not at or under `s`, and by undos and
||| redos.
public export
data Reaches : DecEq name => Path name -> UndoState name -> UndoState name -> Type where
  ||| Stop here.
  Done : DecEq name => {0 s : Path name} -> {0 st : UndoState name} ->
         Reaches s st st
  ||| Execute an operation that passes the rule, then go on.
  ByExecute : DecEq name => {0 s : Path name} -> {st, st' : UndoState name} ->
              (op : Operation name) -> OutsideState s op ->
              Reaches s (execute op st) st' -> Reaches s st st'
  ||| Undo the last operation, then go on.
  ByUndo : DecEq name => {0 s : Path name} -> {st, next, st' : UndoState name} ->
           Composition.undo st = Just next -> Reaches s next st' -> Reaches s st st'
  ||| Redo the last undone operation, then go on.
  ByRedo : DecEq name => {0 s : Path name} -> {st, next, st' : UndoState name} ->
           Composition.redo st = Just next -> Reaches s next st' -> Reaches s st st'

||| The frame theorem for the shell's history: from stacks that hold only
||| operations that passed the rule, every run of executes, undos and redos
||| leaves every entry at or under `s` unchanged.
export
reachesKeepsState : DecEq name => {s : Path name} -> {st, st' : UndoState name} ->
                    StacksGuarded s st -> Reaches s st st' ->
                    KeepsState s (current st) (current st')
reachesKeepsState guarded Done = keepsRefl s (current st)
reachesKeepsState guarded (ByExecute op outside rest) =
  keepsTrans {a = current st} {b = current (execute op st)} {c = current st'}
             (executeKeepsState s op st outside)
             (reachesKeepsState (executeGuarded op st outside guarded) rest)
reachesKeepsState guarded (ByUndo {next} step rest) =
  keepsTrans {a = current st} {b = current next} {c = current st'}
             (undoKeepsState s st guarded step)
             (reachesKeepsState (undoGuarded st guarded step) rest)
reachesKeepsState guarded (ByRedo {next} step rest) =
  keepsTrans {a = current st} {b = current next} {c = current st'}
             (redoKeepsState s st guarded step)
             (reachesKeepsState (redoGuarded st guarded step) rest)

||| From a fresh shell, every such run leaves every entry at or under `s`
||| unchanged.
export
freshShellKeepsState : DecEq name => {s : Path name} -> {fs : Filesystem name} ->
                       {st' : UndoState name} ->
                       Reaches s (initialUndoState fs) st' ->
                       KeepsState s fs (current st')
freshShellKeepsState run = reachesKeepsState (initialGuarded s fs) run

--------------------------------------------------------------------------------
-- The rule is not vacuous
--------------------------------------------------------------------------------

justNotNothing : Not (Just x = Nothing)
justNotNothing Refl impossible

||| The hypothesis is needed: creating the state directory itself changes
||| the entry there, so `opKeepsState` fails without it.
export
unguardedChangesState : DecEq name => (s : Path name) ->
                        Not (KeepsState s Model.empty (applyOp (OpMkdir s) Model.empty))
unguardedChangesState s keeps =
  justNotNothing (trans (trans (sym (getEntryAfterAdd s Dir Model.empty))
                               (keeps s UnderHere))
                        (getEntryEmpty s))

||| So the rule cannot be dropped: that every operation leaves the state
||| subtree unchanged is false, for every name type.
export
ruleNeeded : DecEq name =>
             Not ((s : Path name) -> (op : Operation name) -> (fs : Filesystem name) ->
                  KeepsState s fs (applyOp op fs))
ruleNeeded claim = unguardedChangesState Root (claim Root (OpMkdir Root) Model.empty)

consNotUnderRoot : Not (Under (Cons c q) Root)
consNotUnderRoot UnderHere impossible
consNotUnderRoot (UnderChild _) impossible

siblingNotUnder : Not (x = y) -> Not (Under (Cons x Root) (Cons y Root))
siblingNotUnder different UnderHere = different Refl
siblingNotUnder _ (UnderChild below) = consNotUnderRoot below

||| The rule can be met: under the root, a name different from the state
||| directory's passes the rule.
export
siblingsGuarded : Not (a = b) -> Guarded (Cons a Root) (Cons b Root)
siblingsGuarded different =
  (siblingNotUnder different, siblingNotUnder (\same => different (sym same)))
