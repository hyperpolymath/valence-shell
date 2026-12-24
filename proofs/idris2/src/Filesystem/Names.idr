-- SPDX-License-Identifier: MPL-2.0
-- Copyright (c) Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
-- The shell's names: bytes, where the model meets the shell.
--
-- The model is parametric in its name type (`Filesystem.Model`). The shell
-- gets names from the operating system as `OsStr`, which on Unix is a
-- sequence of bytes: on Linux any bytes but `/` and NUL, UTF-8 or not.
-- This module fixes the name type to lists of bytes and checks, by
-- evaluation, that the parametric results apply at it and compute: name
-- and path comparison, a round trip on a name that is not UTF-8, and the
-- deny rule of `Filesystem.StateGuard`, which both passes and refuses
-- targets here.
--
-- Bytes are `Fin 256` (`Filesystem.Model.Byte`), compared by pattern
-- matching. The primitive `String` or `Bits8` would bring back the axioms
-- that route plan OD-69 retired.
--
-- Not proved here: that the Rust shell's names are these byte lists. That
-- is the boundary assumption of this layer.

module Filesystem.Names

import Filesystem.Model
import Filesystem.Composition
import Filesystem.StateGuard

%default total

||| A name as the shell gets it from the operating system: a list of bytes.
public export
Name : Type
Name = List Byte

--------------------------------------------------------------------------------
-- Names that are not UTF-8
--------------------------------------------------------------------------------

||| The single byte 0xFF, which never occurs in UTF-8. Linux file systems
||| accept it as a name.
public export
nonUtf8 : Name
nonUtf8 = [255]

||| The path `/<0xFF>`.
public export
nonUtf8Path : Path Name
nonUtf8Path = Cons Names.nonUtf8 Root

-- Name comparison computes: no primitive and no axiom is involved.
nameDecEqComputes : decEq Names.nonUtf8 [255] = Yes Refl
nameDecEqComputes = Refl

-- A different byte is a different name.
otherByte : Not (Names.nonUtf8 = [254])
otherByte Refl impossible

-- Path comparison computes at byte names.
pathEqComputes : (Names.nonUtf8Path == Names.nonUtf8Path) = True
pathEqComputes = Refl

-- Making and then removing a directory with that name, by evaluation.
roundTrip : applyOp (OpRmdir Names.nonUtf8Path)
                    (applyOp (OpMkdir Names.nonUtf8Path) (MkFS []))
            = MkFS []
roundTrip = Refl

-- The parametric theorems apply at this name type.
undoRedoAtBytes : (st : UndoState Name) -> (op : Operation Name) ->
                  Applicable op (current st) ->
                  (Composition.undo (execute op st) >>= Composition.redo)
                    = Just (execute op st)
undoRedoAtBytes = undoRedoIdentity

--------------------------------------------------------------------------------
-- The deny rule at byte names
--------------------------------------------------------------------------------

||| An example state directory, `/state`.
public export
stateDir : Path Name
stateDir = Cons [115, 116, 97, 116, 101] Root

||| An entry under it, `/state/journal`.
public export
journal : Path Name
journal = Cons [106, 111, 117, 114, 110, 97, 108] Names.stateDir

||| A sibling of it, `/notes`.
public export
notes : Path Name
notes = Cons [110, 111, 116, 101, 115] Root

fromYes : (d : Dec a) -> isYes d = True -> a
fromYes (Yes x) _ = x
fromYes (No _) prf = absurd prf

-- The rule computes. It passes a sibling of the state directory, also one
-- whose name is not UTF-8 ...
notesPasses : Guarded Names.stateDir Names.notes
notesPasses = fromYes (decGuarded Names.stateDir Names.notes) Refl

nonUtf8Passes : Guarded Names.stateDir Names.nonUtf8Path
nonUtf8Passes = fromYes (decGuarded Names.stateDir Names.nonUtf8Path) Refl

-- ... and refuses the state directory, an entry under it, and the root
-- above it.
stateDirRefused : isYes (decGuarded Names.stateDir Names.stateDir) = False
stateDirRefused = Refl

journalRefused : isYes (decGuarded Names.stateDir Names.journal) = False
journalRefused = Refl

rootRefused : isYes (decGuarded Names.stateDir Root) = False
rootRefused = Refl

-- A run the frame theorem covers: from a fresh shell, make `/notes`, undo
-- it, and redo it.
exampleRun : (end : UndoState Name **
              Reaches Names.stateDir (initialUndoState Model.empty) end)
exampleRun = (_ ** ByExecute (OpMkdir Names.notes) (fst Names.notesPasses)
                     (ByUndo Refl (ByRedo Refl Done)))

-- Through it, every entry at or under the state directory is unchanged.
exampleRunKeepsState :
  KeepsState Names.stateDir Model.empty (current (fst Names.exampleRun))
exampleRunKeepsState =
  freshShellKeepsState {s = Names.stateDir} {fs = Model.empty}
                       {st' = fst Names.exampleRun} (snd Names.exampleRun)

-- And the rule's hypothesis is needed at byte names too: making the state
-- directory itself changes it.
stateDirChanges :
  Not (KeepsState Names.stateDir Model.empty
                  (applyOp (OpMkdir Names.stateDir) Model.empty))
stateDirChanges = unguardedChangesState Names.stateDir
