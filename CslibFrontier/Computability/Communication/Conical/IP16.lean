/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Data.Matrix.Mul
import CslibFrontier.Computability.Communication.Conical.Lifting
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Certificate lifting for ordinary inner product on sixteen bits

The first two coordinates of the row and column words are restricted to `(s, true)`
and `(true, t)`. Their contribution to the inner product is the sum of the two masks
over the binary field. Pulling back each rectangle therefore gives a cover for
`maskedIP` with the same index set.
-/

public section

namespace Cslib.Communication.Conical

/-- A sound rectangle cover of a fiber of ordinary sixteen-bit inner product needs
at least `2 ^ d` rectangles if every certificate at the target string has size at least `d`. -/
theorem certificate_lifting_ip16 {n d : ℕ} {b : Fin n → Bool} {P : (Fin n → Bool) → Prop}
    (hd : ∀ S : Finset (Fin n), (∀ z, (∀ i ∈ S, z i = b i) → P z) → d ≤ S.card)
    {ι : Type*} [Fintype ι] (A B : ι → Set (Fin n → BitString 16))
    (hsound : ∀ j, ∀ x ∈ A j, ∀ y ∈ B j, P (fun i => x i ⬝ᵥ y i))
    (hcover : ∀ x y, (fun i => x i ⬝ᵥ y i) = b → ∃ j, x ∈ A j ∧ y ∈ B j) :
    2 ^ d ≤ Fintype.card ι := by
  let row (x : BitString 14 × Bool) := Matrix.vecCons x.2 (Matrix.vecCons true x.1)
  let col (y : BitString 14 × Bool) := Matrix.vecCons true (Matrix.vecCons y.2 y.1)
  have hmask (x y : BitString 14 × Bool) : row x ⬝ᵥ col y = maskedIP x y := by
    simp only [row, col, Matrix.cons_dotProduct_cons, Bool.mul_eq_and, Bool.and_true,
      Bool.true_and, Bool.add_eq_xor, maskedIP]
    rw [← Bool.xor_assoc, Bool.xor_comm]
  refine certificate_lifting hd (fun j => (fun x i => row (x i)) ⁻¹' A j)
    (fun j => (fun y i => col (y i)) ⁻¹' B j) ?_ ?_
  · intro j x hx y hy
    simpa only [hmask] using hsound j (fun i => row (x i)) hx (fun i => col (y i)) hy
  · intro x y hxy
    exact hcover (fun i => row (x i)) (fun i => col (y i)) (by simpa only [hmask] using hxy)

/-- A disjointness-style promise on sixteen-bit blocks. Accept pairs whose blockwise inner
products are all zero and reject pairs with exactly `k` nonzero inner products. All other
pairs are unrestricted. For example, when `n = 2 * k`, any cover of the accepting pairs
that avoids the rejecting pairs needs at least `2 ^ (k + 1)` rectangles. -/
theorem ip16_zero_vs_weight {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    {ι : Type*} [Fintype ι] (A B : ι → Set (Fin n → BitString 16))
    (hsound : ∀ j, ∀ x ∈ A j, ∀ y ∈ B j, BitString.weight (fun i => x i ⬝ᵥ y i) ≠ k)
    (hcover : ∀ x y, (∀ i, x i ⬝ᵥ y i = false) → ∃ j, x ∈ A j ∧ y ∈ B j) :
    2 ^ (n - k + 1) ≤ Fintype.card ι := by
  refine certificate_lifting_ip16 (b := fun _ => false) (P := fun z => BitString.weight z ≠ k)
    ?_ A B hsound (fun x y h => hcover x y (congrFun h))
  intro S hS
  by_contra! hsmall
  have hcard : k ≤ Sᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨T, hT, hTk⟩ := Finset.exists_subset_card_eq hcard
  apply hS (fun i => decide (i ∈ T))
  · intro i hi
    exact decide_eq_false (fun hit => Finset.mem_compl.mp (hT hit) hi)
  · simpa [BitString.weight, Finset.filter_mem_eq_inter] using hTk

end Cslib.Communication.Conical
