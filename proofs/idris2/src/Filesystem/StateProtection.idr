-- SPDX-License-Identifier: MPL-2.0
module Filesystem.StateProtection

import Data.List.Elem
import Decidable.Equality

%default total

||| Device and inode identify an object independently of its path spelling.
public export
Identity : Type
Identity = (Nat, Nat)

||| A command may target neither a state ancestor (including the state
||| directory itself) nor a descendant reached through a resolved alias.
public export
record Permit (target : Identity) (state : Identity)
              (stateAncestors : List Identity) (targetAncestors : List Identity) where
  constructor Permitted
  outsideStateAncestors : Not (Elem target stateAncestors)
  outsideStateTree : Not (Elem state targetAncestors)

export
ancestorDenied : Permit target state stateAncestors targetAncestors ->
                 Elem target stateAncestors -> Void
ancestorDenied permission member = outsideStateAncestors permission member

export
descendantDenied : Permit target state stateAncestors targetAncestors ->
                   Elem state targetAncestors -> Void
descendantDenied permission member = outsideStateTree permission member

||| Resolving another path to the same object cannot evade the rule.
export
aliasDenied : (alias = target) ->
              Permit target state stateAncestors targetAncestors ->
              Elem alias stateAncestors -> Void
aliasDenied Refl permission member = outsideStateAncestors permission member

||| The object-level effect of a permitted write.
public export
writeObject : Identity -> value -> (Identity -> value) -> Identity -> value
writeObject target replacement store key with (decEq key target)
  writeObject target replacement store target | Yes Refl = replacement
  writeObject target replacement store key | No different = store key

||| If the protected directory is included in its ancestor set, an allowed
||| object write preserves its value. Directory operations additionally need
||| the descendant/ancestor guards above and a complete implementation footprint.
export
protectedPreserved : {target, state : Identity} ->
                     (permission : Permit target state stateAncestors targetAncestors) ->
                     Elem state stateAncestors ->
                     (replacement : value) -> (store : Identity -> value) ->
                     writeObject target replacement store state = store state
protectedPreserved {target} {state} permission member replacement store with (decEq state target)
  protectedPreserved {target} {state = target} permission member replacement store | Yes Refl =
    absurd (outsideStateAncestors permission member)
  protectedPreserved {target} {state} permission member replacement store | No different = Refl
