/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Correlation.SeededCut
public import CslibFrontier.Foundations.Data.BitString.ZModTwo
import CslibFrontier.Foundations.LinearAlgebra.Matrix.ToeplitzMinor
import Mathlib.Tactic.Positivity

/-!
# Correlation with the explicit seeded Hankel quadratic form

The full input consists of `n` data bits and `n + n - 1` visible seed bits. A coefficient
is the seed bit indexed by the sum of the zero-based indices. For any one data cut,
the polar submatrix is a minor of a Toeplitz matrix after reversing columns.

## Main definitions

* `Cslib.Circuits.Frontier.hankelFormMatrix` gives the upper triangular matrix on a slice.
* `Cslib.Circuits.Frontier.hankelTarget` combines the data and seed into one Boolean input.

## Main results

* `Cslib.Circuits.Frontier.ncard_bad_hankel_seeds_le` controls any fixed cut.
* `Cslib.Circuits.Frontier.abs_correlation_hankelTarget_le` gives a layout bound.
-/

public section
namespace Cslib.Circuits.Frontier
open Matrix Set
open Cslib.ForMathlib.Matrix (card_toeplitz_submatrix_nullity_ge)

/-- Coefficients above the diagonal, with zero diagonal. -/
@[expose] def hankelFormMatrix (n : ℕ) (z : Fin (n + n - 1) → Bool) :
    Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun i j =>
    if i < j then BitString.bitVal (ZMod 2) (z ⟨i.val + j.val, by omega⟩) else 0

/-- For data `x` and seed `z`, compute the parity of `z[i+j] x[i] x[j]` over `i < j`. -/
@[expose] def hankelTarget (n : ℕ) : Set (Fin (n + (n + n - 1)) → Bool) :=
  {u | BitString.quadForm (hankelFormMatrix n (u ∘ Fin.natAdd n))
    (u ∘ Fin.castAdd (n + n - 1))}

variable {n : ℕ}

private theorem polar_hankel_entry (z : Fin (n + n - 1) → Bool) {i j : Fin n} (h : i ≠ j) :
    (hankelFormMatrix n z + (hankelFormMatrix n z)ᵀ) i j =
      (toeplitz (m := n) (n := n) (BitString.bitVal (ZMod 2) ∘ z)) i j.rev := by
  simp only [Matrix.add_apply, Matrix.transpose_apply, hankelFormMatrix, Matrix.of_apply,
    toeplitz_apply, Function.comp_apply]
  rcases lt_or_gt_of_ne h with hl | hl
  · rw [ite_eq_left hl, ite_eq_right hl.not_gt, add_zero]
    congr 3
    simp [Fin.val_rev]
    omega
  · rw [ite_eq_right hl.not_gt, ite_eq_left hl, zero_add]
    congr 3
    simp [Fin.val_rev]
    omega

/-- A loss of more than `t` ranks costs at most a fraction `2^(-t)` of the seeds.
The side `X` may be any set of at most half the coordinates. -/
theorem ncard_bad_hankel_seeds_le (X : Set (Fin n)) (hX : X.ncard ≤ n / 2) (t : ℕ) :
    {z | (hankelFormMatrix n z + (hankelFormMatrix n z)ᵀ).cutRank X < X.ncard - t}.ncard *
      2 ^ t ≤ 2 ^ (n + n - 1) := by
  classical
  let r : ↥Xᶜ ↪ Fin n := Function.Embedding.subtype _
  let c : X ↪ Fin n := ⟨fun j => j.val.rev, Fin.rev_injective.comp Subtype.val_injective⟩
  let D := Finset.univ.filter fun a : Fin (n + n - 1) → ZMod 2 =>
    t + 1 ≤ X.ncard - ((toeplitz a).submatrix r c).rank
  have hd : {z | (hankelFormMatrix n z + (hankelFormMatrix n z)ᵀ).cutRank X <
      X.ncard - t}.ncard ≤ D.card := by
    rw [← ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn (fun z => BitString.bitVal (ZMod 2) ∘ z) ?_ ?_
    · intro z hz
      let M := hankelFormMatrix n z + (hankelFormMatrix n z)ᵀ
      have ht : Mᵀ.submatrix (fun i : ↥Xᶜ => i.val) (fun j : X => j.val) =
          (toeplitz (BitString.bitVal (ZMod 2) ∘ z)).submatrix r c := by
        ext i j
        have h : j.val ≠ i.val := fun e => i.prop (e ▸ j.prop)
        rw [submatrix_apply, transpose_apply]
        have hM : M.IsSymm := by simp [M, Matrix.IsSymm, add_comm]
        rw [hM.apply]
        exact polar_hankel_entry z h.symm
      change M.cutRank X < X.ncard - t at hz
      rw [← M.cutRank_transpose_compl, cutRank_eq_rank, compl_compl, ht] at hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    · exact fun _ _ _ _ h => funext fun i => BitString.bitVal_zmod_two_injective (congrFun h i)
  have hb := card_toeplitz_submatrix_nullity_ge (K := ZMod 2) r c (t + 1)
  rw [ZMod.card, Set.fintypeCard_eq_ncard, Set.fintypeCard_eq_ncard] at hb
  have hxy : X.ncard + Xᶜ.ncard = n := (ncard_add_ncard_compl X).trans (Nat.card_fin n)
  have hpow : 2 ^ X.ncard - 1 ≤ 2 ^ Xᶜ.ncard :=
    (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have ht : 2 ^ t ≤ 2 ^ (t + 1) - 1 := by
    rw [pow_succ]
    have : 0 < 2 ^ t := by positivity
    omega
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2 ^ Xᶜ.ncard)
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul hd ht)).trans
    (hb.trans ((Nat.mul_le_mul_right _ hpow).trans_eq (Nat.mul_comm _ _)))

/-- Absolute uniform correlation for the explicit form on data and seed together.
The layout includes every gate reading the seed. -/
theorem abs_correlation_hankelTarget_le {σ : Signature}
    (c : Circuit σ (n + (n + n - 1)) 1) (I : Interpretation σ Bool) (Acc : Set Bool)
    (π : Layout (Compiler.Vertex c)) {ε : ℝ} (hε : 0 ≤ ε) (t : ℕ)
    (hgap : 2 * (2 : ℝ) ^ (Compiler.graph c).width π ≤ ε ^ 2 * 2 ^ (n / 2 - t)) :
    |correlation (hankelTarget n) {u | c.eval I u 0 ∈ Acc}| ≤ ε + (2 ^ t : ℝ)⁻¹ := by
  let k := n + n - 1
  have hs (x : Fin n → Bool) (z : Fin k → Bool) :
      Fin.append x z ∈ hankelTarget n ↔ BitString.quadForm (hankelFormMatrix n z) x := by
    simp [hankelTarget, Function.comp_def, k]
  have hb (X : Set (Fin n)) (hX : X.ncard = n / 2) :
      {z | (hankelFormMatrix n z + (hankelFormMatrix n z)ᵀ).cutRank X < n / 2 - t}.ncard ≤
        2 ^ k / 2 ^ t := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    simpa only [hX] using ncard_bad_hankel_seeds_le X hX.le t
  refine (abs_correlation_le_of_seededLayout c I Acc π _ _ hs (Nat.div_le_self _ _) hb
    hε hgap).trans (add_le_add le_rfl ?_)
  rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast Nat.div_mul_le_self (2 ^ k) (2 ^ t)

end Cslib.Circuits.Frontier
