/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.EXPSPACE
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.TwoPow

/-!
# Padding to exponential length in `EXPSPACE`

Polynomial-space computation on an instance `b` paired with unary padding `2 ^ L b`, for an exponent
`L b` computable in unary in polynomial time, gives a problem in `EXPSPACE`
(`Cslib.Complexity.setOf_mem_EXPSPACE_of_computableInPolySpace_pad`, and
`Cslib.Complexity.setOf_mem_EXPSPACE_of_mem_PSPACE_pad` for a language in `PSPACE`), lifting
`Turing.MultiTapeTM.ComputableInPolySpace.exists_inSpace_pad`. Because `L b` is polynomial in
`|b|`, the padded space bound `((|b| + 1) ^ E) * 2 ^ (E * L b)` is `2 ^ poly(|b|)`. This is the
`EXPSPACE` counterpart of `Cslib.Complexity.setOf_mem_EXP_of_computableInPolyTime_pad`.

## Main results

* `Cslib.Complexity.setOf_mem_EXPSPACE_of_computableInPolySpace_pad`: polynomial space on instances
  padded by `2 ^ L b`, for a polynomial-time unary exponent `L`, gives `EXPSPACE`.
* `Cslib.Complexity.setOf_mem_EXPSPACE_of_mem_PSPACE_pad`: a `PSPACE` language on instances paired
  with unary padding `2 ^ L b` places the unpadded set in `EXPSPACE`.
-/

public section

namespace Cslib.Complexity

open Turing Turing.MultiTapeTM

/-- **Padding to exponential length in `EXPSPACE`.** If `Ψ` is computable in polynomial space on
pairs of an instance and a unary number, and the exponent `L` is computable in unary in polynomial
time, then `{b | Ψ (b, 2 ^ L b) = true}` lies in `EXPSPACE`. -/
theorem setOf_mem_EXPSPACE_of_computableInPolySpace_pad {β : Type} {encB : β ↪ List Bool}
    {Ψ : β × ℕ → Bool}
    (hΨ : ComputableInPolySpace Ψ (encProd encB encUnary) encBool)
    {L : β → ℕ} (hL : ComputableInPolyTime L encB encUnary) :
    {b | Ψ (b, 2 ^ L b) = true} ∈ EXPSPACE encB := by
  obtain ⟨E, t, c, hc, -⟩ := hΨ.exists_inSpace_pad hL
  obtain ⟨cL, dL, hcL⟩ := hL.polyBounded.exists_le
  refine DSPACE_two_pow_subset_EXPSPACE (h := fun n => E * (cL * (n + 1) ^ dL + n)) (by fun_prop)
    (mem_DSPACE_iff.mpr ⟨2 * c, 0, t, decidableInTimeAndSpace_iff.mpr
      ⟨_, hc.mono (fun _ => le_rfl) fun b => ?_, fun _ => Iff.rfl⟩⟩)
  set n := (encB b).length
  have hpow : (n + 1) ^ E * 2 ^ (E * L b) ≤ 2 ^ (E * (cL * (n + 1) ^ dL + n)) := by
    calc (n + 1) ^ E * 2 ^ (E * L b)
        ≤ (2 ^ n) ^ E * 2 ^ (E * L b) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left n.lt_two_pow_self E)
      _ = 2 ^ (E * (L b + n)) := by
          rw [← pow_mul, ← pow_add, Nat.mul_comm n E, ← mul_add, add_comm]
      _ ≤ 2 ^ (E * (cL * (n + 1) ^ dL + n)) :=
          Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left E (Nat.add_le_add_right (hcL b) n))
  rw [Nat.add_zero, Nat.mul_comm 2 c, Nat.mul_assoc]
  exact Nat.mul_le_mul_left c
    ((Nat.add_le_add hpow Nat.one_le_two_pow).trans_eq (two_mul _).symm)

/-- **Padding a `PSPACE` language to exponential length in `EXPSPACE`.** If `B` is in `PSPACE` on
pairs `(b, N)` with `N` in unary, and `L` is computable in unary in polynomial time, then
`{b | (b, 2 ^ L b) ∈ B}` lies in `EXPSPACE`. -/
theorem setOf_mem_EXPSPACE_of_mem_PSPACE_pad {β : Type} {encB : β ↪ List Bool}
    {B : Set (β × ℕ)} (hB : B ∈ PSPACE (encProd encB encUnary))
    {L : β → ℕ} (hL : ComputableInPolyTime L encB encUnary) :
    {b | (b, 2 ^ L b) ∈ B} ∈ EXPSPACE encB := by
  obtain ⟨Ψ, hΨ, hmem⟩ := mem_PSPACE.mp hB
  simpa only [hmem] using setOf_mem_EXPSPACE_of_computableInPolySpace_pad hΨ hL

end Cslib.Complexity
