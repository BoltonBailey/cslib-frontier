/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.TwoHalfspacesThresholdDegree

/-!
# Tests for threshold degree of the intersection of two halfspaces

Direct evaluation and non-vacuity checks for the definitions and parameter regimes of
`CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.TwoHalfspacesThresholdDegree`:

* direct evaluation of concrete 3-bit integer-weight halfspaces (`ltfEval && ltfEval` taking both
  `true` and `false`) together with satisfiability of the BRS / Newman weight hypothesis;
* direct evaluation of `dyadicBlockHalfspace 2 1` taking both `true` and `false`;
* executable coordinate checks on `twoHalfspacesWeightsLeft 5 1 0` and
  `twoHalfspacesWeightsRight 5 1 0` (zero padding at index `4`, disjoint support on `Fin 5`, and
  exact weight vectors) together with concrete `true` and `false` evaluations of
  `twoHalfspacesFin 5 1 0`;
* explicit non-trivial regime witness at `(N = 252, W = 2 ^ 41, d = 2)` where both the lower bound
  `deg_± > 2` and the BRS upper bound `deg_± ≤ 180` lie strictly below `N = 252`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CslibFrontierTests.Foundations.BooleanAnalysis.TwoHalfspacesThresholdDegree

open Cslib Cslib.BitString Cslib.Circuits.Boolean.WeightedThreshold Finset

-- Concrete 3-bit two-halfspace intersection takes both `true` and `false` and satisfies the
-- integer-weight margin hypothesis of `hasRationalApprox_ltfEval` / `isPTF_and_ltfEval`.
example :
    let w1 : Fin 3 → ℤ := ![1, 2, -1]
    let w2 : Fin 3 → ℤ := ![-1, 1, 2]
    ((ltfEval (fun i => (w1 i : ℝ)) (1 : ℤ) (fun _ => true) &&
      ltfEval (fun i => (w2 i : ℝ)) (1 : ℤ) (fun _ => true)) = true) ∧
    ((ltfEval (fun i => (w1 i : ℝ)) (1 : ℤ) (fun _ => false) &&
      ltfEval (fun i => (w2 i : ℝ)) (1 : ℤ) (fun _ => false)) = false) ∧
    HasRationalApprox 8 (2 / (3 : ℝ) ^ 2) (ltfEval (fun i => (w1 i : ℝ)) (1 : ℤ)) := by
  intro w1 w2
  have hm1 (x : Fin 3 → Bool) : |2 * (∑ i : Fin 3, w1 i * (x i).toNat - 1) + 1| ≤ 2 ^ 3 := by
    rw [Fin.sum_univ_three]
    simp only [w1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> decide
  refine ⟨?_, ?_, hasRationalApprox_ltfEval w1 1 3 1 hm1⟩
  · simp only [ltfEval, Fin.sum_univ_three, w1, w2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Bool.toNat_true, Nat.cast_one, mul_one, Int.cast_one, Int.cast_ofNat,
      Int.cast_neg]
    norm_num
  · simp only [ltfEval, Fin.sum_univ_three, Bool.toNat_false, Nat.cast_zero, mul_zero,
      Int.cast_one]
    norm_num

-- Direct evaluation: `dyadicBlockHalfspace 2 1` takes both `true` and `false`.
example :
    dyadicBlockHalfspace 2 1 (Sum.elim (fun _ => true) (fun _ => false)) = true ∧
    dyadicBlockHalfspace 2 1 (Sum.elim (fun _ => false) (fun _ => true)) = false := by
  constructor
  · simp only [dyadicBlockHalfspace, ltfEval, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      dyadicBlockWeights, Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero, mul_one,
      mul_zero, Finset.sum_const_zero, add_zero, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.val_zero, Fin.val_one, pow_zero, pow_one, Int.cast_one, Int.cast_ofNat]
    norm_num
  · simp only [dyadicBlockHalfspace, ltfEval, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      dyadicBlockWeights, Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero, mul_one,
      mul_zero, Finset.sum_const_zero, zero_add, Int.cast_neg, Int.cast_pow, Int.cast_ofNat]
    norm_num

-- Executable coordinate checks on `twoHalfspacesWeightsLeft 5 1 0`,
-- `twoHalfspacesWeightsRight 5 1 0`, and `twoHalfspacesFin 5 1 0`: zero padding at index `4`,
-- disjoint support across `Fin 5`, exact weight vectors `![1, -2, 0, 0, 0]` and
-- `![0, 0, 1, -2, 0]`, and concrete `true` and `false` evaluations of `twoHalfspacesFin 5 1 0`.
example :
    twoHalfspacesWeightsLeft 5 1 0 4 = 0 ∧
    twoHalfspacesWeightsRight 5 1 0 4 = 0 ∧
    (∀ i : Fin 5,
      twoHalfspacesWeightsLeft 5 1 0 i = 0 ∨ twoHalfspacesWeightsRight 5 1 0 i = 0) ∧
    twoHalfspacesWeightsLeft 5 1 0 = ![1, -2, 0, 0, 0] ∧
    twoHalfspacesWeightsRight 5 1 0 = ![0, 0, 1, -2, 0] ∧
    twoHalfspacesFin 5 1 0 ![true, false, true, false, false] = true ∧
    twoHalfspacesFin 5 1 0 ![false, true, true, false, false] = false ∧
    twoHalfspacesFin 5 1 0 ![true, false, false, true, false] = false := by
  have hL : twoHalfspacesWeightsLeft 5 1 0 = ![1, -2, 0, 0, 0] := funext (by decide)
  have hR : twoHalfspacesWeightsRight 5 1 0 = ![0, 0, 1, -2, 0] := funext (by decide)
  refine ⟨by decide, by decide, by decide, hL, hR, ?_, ?_, ?_⟩
  · simp only [twoHalfspacesFin, hL, hR, ltfEval, Fin.sum_univ_five]
    norm_num
  · simp only [twoHalfspacesFin, hL, hR, ltfEval, Fin.sum_univ_five]
    norm_num
  · simp only [twoHalfspacesFin, hL, hR, ltfEval, Fin.sum_univ_five]
    norm_num

-- Fixed small per-coordinate ceiling `W = 2` forces `d = 0` even at `N = 252`, yielding the
-- constant upper bound `4 * (1 + Nat.clog 2 3 + 1) = 16` rather than growing with `N`.
example :
    ((∀ d : ℕ, 2 ^ (20 * d + 1) ≤ 2 ↔ d = 0) ∧ 4 * (1 + Nat.clog 2 3 + 1) = 16) ∧
    ∃ a₁ a₂ : Fin 252 → ℤ,
      (∀ i, |a₁ i| ≤ (2 : ℤ) ∧ |a₂ i| ≤ (2 : ℤ)) ∧
      ¬ IsPTF 0 (fun x =>
          ltfEval (fun i => (a₁ i : ℝ)) 0 x && ltfEval (fun i => (a₂ i : ℝ)) 0 x) ∧
      IsPTF (4 * (1 + Nat.clog 2 3 + 1)) (fun x =>
          ltfEval (fun i => (a₁ i : ℝ)) 0 x && ltfEval (fun i => (a₂ i : ℝ)) 0 x) :=
  ⟨⟨fun d => ⟨fun h => by
      have h1 : 20 * d + 1 ≤ 1 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
      omega,
    by
      rintro rfl
      decide⟩, by decide⟩,
   exists_two_ltfEval_threshold_degree_bounds (N := 252) (W := 2) (d := 0) (by decide) le_rfl⟩

-- Non-vacuity and strict non-triviality below `N` at `(N = 252, W = 2 ^ 41, d = 2)`:
-- `2 < 4 * (41 + Nat.clog 2 7 + 1) = 180 < 252`.
example :
    (2 < 4 * (41 + Nat.clog 2 7 + 1) ∧ 4 * (41 + Nat.clog 2 7 + 1) < 252) ∧
    ∃ a₁ a₂ : Fin 252 → ℤ,
      (∀ i, |a₁ i| ≤ ((2 ^ 41 : ℕ) : ℤ) ∧ |a₂ i| ≤ ((2 ^ 41 : ℕ) : ℤ)) ∧
      ¬ IsPTF 2 (fun x =>
          ltfEval (fun i => (a₁ i : ℝ)) 0 x && ltfEval (fun i => (a₂ i : ℝ)) 0 x) ∧
      IsPTF (4 * (41 + Nat.clog 2 7 + 1)) (fun x =>
          ltfEval (fun i => (a₁ i : ℝ)) 0 x && ltfEval (fun i => (a₂ i : ℝ)) 0 x) :=
  ⟨by decide,
   exists_two_ltfEval_threshold_degree_bounds (N := 252) (W := 2 ^ 41) (d := 2)
     (by decide) le_rfl⟩

end CslibFrontierTests.Foundations.BooleanAnalysis.TwoHalfspacesThresholdDegree
