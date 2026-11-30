/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.MIPStar.Defs
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.RE

/-! # The class `MIP*` and recursively enumerable sets

Checked clients of the native definitions behind `MIP* = RE`: `NP ⊆ MIP*` puts `SAT` (and every
problem in `P`) in `MIP*`, verifiers with a winning deterministic strategy or rejecting all answers
of the prescribed length have entangled values `1` and `0`, the trivial problems are in `MIP*`, and
a recursively enumerable language is recursively enumerable in Mathlib's sense.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.MIPStar

open Cslib.Complexity Turing.MultiTapeTM

/-- `NP ⊆ MIP*` puts `SAT` in `MIP*`. -/
example : SAT ∈ MIPStar encCNF := NP_subset_MIPStar SAT.mem_NP

/-- Composing `P_subset_NP` with `NP_subset_MIPStar` gives `P ⊆ MIP*`. -/
example {α : Type} (enc : α ↪ List Bool) : P enc ⊆ MIPStar enc :=
  P_subset_NP.trans NP_subset_MIPStar

/-- A verifier that checks a one-bit witness against the instance's head bit has entangled value `1`
on every nonempty word (via the deterministic strategy sending that head bit), and `0` on the empty
word. -/
private noncomputable def matchNonemptyHead : GameVerifier (List Bool) where
  length := 1
  sample _ := ([], [])
  decide
    | (b :: _, _, (u :: _, _)) => b == u
    | _ => false

example (b : Bool) (bs : List Bool) :
    (matchNonemptyHead.game encBits (b :: bs)).quantumValue = 1 :=
  matchNonemptyHead.quantumValue_game_eq_one_of_deterministic encBits
    (fun _ _ => b) (fun _ _ => false) fun _ => by simp [matchNonemptyHead, GameVerifier.bound]

example : (matchNonemptyHead.game encBits []).quantumValue = 0 :=
  matchNonemptyHead.quantumValue_game_eq_zero_of_forall encBits fun _ _ _ => rfl

/-- The game of the verifier accepting everything, on any instance, has entangled value `1`. -/
example (z : List Bool) : ((GameVerifier.const true).game encBits z).quantumValue = 1 :=
  GameVerifier.quantumValue_game_eq_one_of_deterministic _ _ (fun _ _ => false) (fun _ _ => false)
    fun _ => rfl

/-- The game of the verifier rejecting everything has entangled value `0`. -/
example (z : List Bool) : ((GameVerifier.const false).game encBits z).quantumValue = 0 :=
  GameVerifier.quantumValue_game_eq_zero_of_forall _ _ fun _ _ _ => rfl

example : (∅ : Set (List Bool)) ∈ MIPStar encBits := empty_mem_MIPStar encBits

example : (Set.univ : Set (List Bool)) ∈ MIPStar encBits := univ_mem_MIPStar encBits

/-- The verifier's game on an instance draws its seed and answers of the stated length. -/
example (V : GameVerifier (List Bool)) (z : List Bool) :
    V.bound encBits z = V.length.eval z.length := by
  simp [GameVerifier.bound]

example {L : Set (List Bool)} (hL : IsRE L encBits) : REPred (· ∈ L) := hL.rePred_bits

end CslibFrontierTests.MIPStar
