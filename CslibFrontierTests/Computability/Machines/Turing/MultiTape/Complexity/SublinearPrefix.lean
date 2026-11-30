/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.SublinearPrefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat

/-! # Clients of prefix reading

The bounds mention the first component only, so each client runs in time independent of the second.
-/

open Turing.MultiTapeTM

/-- As many bits of `v` as `u` has, in time `O(|u|)` however long `v` is. -/
example : ComputableInO (fun p : List Bool × List Bool => p.2.take p.1.length)
    (encPair encBits encBits) encBits (fun p => p.1.length) (fun p => p.1.length) :=
  (ComputableInO.takeAfterFrame ComputableInO.lengthUnary).mono 2
    (fun p => by rw [encBits_apply]; omega) (fun p => by rw [encBits_apply]; omega)

/-- A unary count as the first component. -/
example : ComputableInO (fun p : ℕ × List Bool => p.2.take p.1)
    (encPair encUnary encBits) encBits (fun p => p.1) (fun p => p.1) :=
  (ComputableInO.takeAfterFrame (L := fun n => n) (encA := encUnary)
    (ComputableInO.of_eq (encMid := encUnary) fun _ => rfl)).mono 2
    (fun p => by simp; omega) (fun p => by simp; omega)
