/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Foundations.Data.BitString
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Computability.Circuit.Boolean.BitBlast

/-!
# Boolean simulation of binary field circuits

Represent each element of `ZMod 2` by its nonzero bit. The one-bit case of
`Synthesis.bitBlast` uses at most 25 De Morgan gates per gate of the full binary
basis, including arbitrary two-input field operations and constants. The encoded
inputs are already Boolean wires, so there is no input-size term in the bound.
-/

public section

namespace Cslib.Circuits.Boolean

/-- Convert a single-output circuit over the full binary basis of `ZMod 2` to a
Boolean circuit testing whether its output is nonzero. -/
theorem exists_of_full_zmod_two {n : ℕ} (c : Circuit (fullSignature 2 (ZMod 2)) n 1) :
    ∃ d : Circuit signature n 1, d.size ≤ 25 * c.size ∧
      ∀ x : BitString n, d.eval interpretation x 0 =
        decide (c.eval fullInterpretation (fun i => if x i then 1 else 0) 0 ≠ 0) := by
  let enc (a : ZMod 2) : BitString 1 := fun _ => decide (a ≠ 0)
  let dec (x : BitString 1) : ZMod 2 := if x 0 then 1 else 0
  have left : Function.LeftInverse dec enc := by
    intro a
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) a with rfl | rfl <;> rfl
  let φ (i : Fin n) (x : BitString n) : ZMod 2 := if x i then 1 else 0
  have available (i : Fin n) (j : Fin 1) : bitsOf enc (φ i) j ∈ inputs n := by
    refine ⟨i, funext fun x => ?_⟩
    simp only [bitsOf, enc, φ]
    cases x i <;> rfl
  have h := Synthesis.bitBlast enc dec left c φ available
  obtain ⟨d, hd, hs⟩ := (h.mono Set.Subset.rfl
    (Set.singleton_subset_iff.mpr ⟨(0, 0), rfl⟩) le_rfl).exists_circuit
  refine ⟨d, ?_, fun x => congrFun (hd x) 0⟩
  rw [Nat.mul_comm]
  exact hs

end Cslib.Circuits.Boolean
