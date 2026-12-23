/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Quantum.PurifiedOracle.Cell
import CslibFrontier.Computability.QueryComplexity.Quantum.PurifiedOracle.Occupation
import CslibFrontier.Foundations.Data.Finset.ExpectResample

/-!
# Selecting a cell from the value of a uniform cell

The value `y` at a uniform cell `z` selects a cell `c y`. The selection is
injective. A single-cell score bound at `c y` controls the contribution from the
uniform part there. The total occupation controls the remaining part.

If some value selects `z` itself, the score hypothesis already bounds the average
over `z` for every setting of the other cells. In that case the occupation term
is unnecessary. The proof works with table slices and never measures `z`.

## Main results

* `sum_mul_norm_sq_slice_le_of_outerCell` bounds the table score using the total occupation.
  For a sparse state, `sum_norm_sq_occupiedAt_le` supplies this hypothesis.
-/

public section

namespace Cslib.Quantum.PurifiedOracle

open Matrix Finset Function TableRegister

variable {X : Type*} {V : X → Type*} {D : Type*}

/-- Use the `T`-slice of `u (T z)`. -/
private noncomputable def selectSlice (z : X) (u : V z → EuclideanSpace ℂ (D × Table V)) :
    EuclideanSpace ℂ (D × Table V) :=
  WithLp.toLp 2 fun p => (u (p.2 z)).ofLp p

private theorem slice_selectSlice {z : X} (u : V z → EuclideanSpace ℂ (D × Table V)) (T : Table V) :
    slice (selectSlice z u) T = slice (u (T z)) T := rfl

variable [Fintype X] [DecidableEq X] [∀ x, Fintype (V x)]

/-- Averaging a function over a fresh value at a fixed address preserves the sum over tables. -/
private theorem resample (x : X) (f : Table V → ℝ) :
    ∑ T, f T = (Fintype.card (V x) : ℝ)⁻¹ * ∑ T, ∑ v, f (update T x v) := by
  rw [← Fintype.card_smul_expect, ← Fintype.expect_expect_update_pi f x,
    Fintype.card_smul_expect]
  simp only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, Finset.mul_sum]

variable [∀ x, DecidableEq (V x)] [Fintype D] [DecidableEq D]
  {z : X} {c : V z → X} {ξ : EuclideanSpace ℂ (D × Table V)}

private theorem norm_sq_selectSlice (u : V z → EuclideanSpace ℂ (D × Table V))
    (hu : ∀ y, (uniformAt V D z).toEuclideanLin (u y) = u y) :
    ‖selectSlice z u‖ ^ 2 = (Fintype.card (V z) : ℝ)⁻¹ * ∑ y, ‖u y‖ ^ 2 := by
  rw [norm_sq_eq_sum_slice, resample z]
  simp only [slice_selectSlice, update_self, slice_update_of_uniformAt (hu _)]
  rw [Finset.sum_comm]
  simp only [← norm_sq_eq_sum_slice]

omit [DecidableEq D] [∀ x, DecidableEq (V x)] in
private theorem uniform_score_bound (hc : ∀ y, c y ≠ z) {Γ : Table V → ℝ} {ε : ℝ}
    (hΓ : ∀ T, (Fintype.card (V (c (T z))) : ℝ)⁻¹ *
      ∑ v, Γ (update T (c (T z)) v) ≤ ε)
    (hu : ∀ T v, slice ξ (update T (c (T z)) v) = slice ξ T) :
    ∑ T, Γ T * ‖slice ξ T‖ ^ 2 ≤ ε * ‖ξ‖ ^ 2 := by
  classical
  have split (g : Table V → ℝ) :
      ∑ T, g T = ∑ y, ∑ T, if T z = y then g T else 0 := by
    rw [Finset.sum_comm]
    simp
  rw [norm_sq_eq_sum_slice, split, split (fun T => ‖slice ξ T‖ ^ 2), Finset.mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [resample (c y), Finset.mul_sum, Finset.mul_sum]
  refine sum_le_sum fun T _ => ?_
  simp only [update_of_ne (hc y).symm]
  by_cases h : T z = y
  · subst y
    simp only [ite_true, hu, ← Finset.sum_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hΓ T) (sq_nonneg _)
  · simp [h]

/-- If some value selects the uniform cell itself, resample just that cell. -/
private theorem self_score_bound {Γ : Table V → ℝ} {ε : ℝ} {y : V z} (hy : c y = z)
    (hΓ : ∀ T, (Fintype.card (V (c (T z))) : ℝ)⁻¹ *
      ∑ v, Γ (update T (c (T z)) v) ≤ ε)
    (hz : (uniformAt V D z).toEuclideanLin ξ = ξ) :
    ∑ T, Γ T * ‖slice ξ T‖ ^ 2 ≤ ε * ‖ξ‖ ^ 2 := by
  rw [resample z, norm_sq_eq_sum_slice, Finset.mul_sum, Finset.mul_sum]
  refine sum_le_sum fun T _ => ?_
  have h := hΓ (update T z y)
  rw [update_self, hy] at h
  simp only [update_idem] at h
  simp only [slice_update_of_uniformAt hz, ← Finset.sum_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

private theorem occupied_bound (hinj : Injective c)
    (hz : (uniformAt V D z).toEuclideanLin ξ = ξ) {k : ℝ}
    (hk : ∑ x, ‖(occupiedAt V D x).toEuclideanLin ξ‖ ^ 2 ≤ k * ‖ξ‖ ^ 2) :
    ‖selectSlice z (fun y => (occupiedAt V D (c y)).toEuclideanLin ξ)‖ ^ 2 ≤
      k / Fintype.card (V z) * ‖ξ‖ ^ 2 := by
  have fix (y : V z) :
      (uniformAt V D z).toEuclideanLin ((occupiedAt V D (c y)).toEuclideanLin ξ) =
        (occupiedAt V D (c y)).toEuclideanLin ξ := by
    rw [toEuclideanLin_comm_apply (uniformAt_commute_occupiedAt z (c y)), hz]
  rw [norm_sq_selectSlice _ fix, div_eq_inv_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ hk) (by positivity)
  rw [← Finset.sum_image (f := fun x => ‖(occupiedAt V D x).toEuclideanLin ξ‖ ^ 2)
    hinj.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

private theorem uniform_bound
    (hz : (uniformAt V D z).toEuclideanLin ξ = ξ) :
    ‖selectSlice z (fun y => (uniformAt V D (c y)).toEuclideanLin ξ)‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
  rw [norm_sq_selectSlice _ fun y => by
    rw [toEuclideanLin_comm_apply (uniformAt_commute z (c y)), hz]]
  calc
    _ ≤ (Fintype.card (V z) : ℝ)⁻¹ * ∑ _ : V z, ‖ξ‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => norm_sq_uniformAt_le (c y) ξ)
        (by positivity)
    _ ≤ _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc]
      exact mul_le_of_le_one_left (sq_nonneg _) (inv_mul_le_one_of_le₀ le_rfl (by positivity))

/-- A nonnegative score bounded by one has weighted norm at most the original norm. -/
private theorem score_contraction {Γ : Table V → ℝ} (hΓ₀ : ∀ T, 0 ≤ Γ T) (hΓ₁ : ∀ T, Γ T ≤ 1)
    (ψ : EuclideanSpace ℂ (D × Table V)) :
    ‖(scoreOp Γ).toEuclideanLin ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
  rw [norm_sq_scoreOp Γ hΓ₀, norm_sq_eq_sum_slice ψ]
  exact sum_le_sum fun T _ => mul_le_of_le_one_left (sq_nonneg _) (hΓ₁ T)

private theorem norm_le_sqrt_mul {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : a ^ 2 ≤ b * c ^ 2) : a ≤ √b * c := by
  simpa only [Real.sqrt_sq ha, Real.sqrt_mul' b (sq_nonneg c), Real.sqrt_sq hc]
    using Real.sqrt_le_sqrt h

/-- Suppose `ξ` is uniform at `z` and has total occupation at most `k` times its
squared norm. If the score averages at most `ε` over the cell `c (T z)` for each fixed
choice of the other entries, its expectation on a normalized state is at most
`(√ε + √(k / |V z|))²`. The statement also covers unnormalized branches. -/
theorem sum_mul_norm_sq_slice_le_of_outerCell (hinj : Injective c)
    {Γ : Table V → ℝ} {ε k : ℝ} (hΓ₀ : ∀ T, 0 ≤ Γ T) (hΓ₁ : ∀ T, Γ T ≤ 1)
    (hΓ : ∀ T, (Fintype.card (V (c (T z))) : ℝ)⁻¹ *
      ∑ v, Γ (update T (c (T z)) v) ≤ ε)
    (hz : (uniformAt V D z).toEuclideanLin ξ = ξ)
    (hk : ∑ x, ‖(occupiedAt V D x).toEuclideanLin ξ‖ ^ 2 ≤ k * ‖ξ‖ ^ 2) :
    ∑ T, Γ T * ‖slice ξ T‖ ^ 2 ≤ (√ε + √(k / Fintype.card (V z))) ^ 2 * ‖ξ‖ ^ 2 := by
  cases isEmpty_or_nonempty (Table V) with
  | inl _ =>
    rw [Fintype.sum_empty]
    positivity
  | inr ht =>
    obtain ⟨T⟩ := ht
    have hε : 0 ≤ ε :=
      (mul_nonneg (by positivity) (sum_nonneg fun _ _ => hΓ₀ _)).trans (hΓ T)
    by_cases hc : ∃ y, c y = z
    · obtain ⟨y, hy⟩ := hc
      refine (self_score_bound hy hΓ hz).trans ?_
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact (Real.sq_sqrt hε).symm.le.trans
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_right (Real.sqrt_nonneg _)) 2)
    have hc : ∀ y, c y ≠ z := not_exists.mp hc
    have he : selectSlice z (fun y => (uniformAt V D (c y)).toEuclideanLin ξ) +
        selectSlice z (fun y => (occupiedAt V D (c y)).toEuclideanLin ξ) = ξ := by
      ext ⟨d, T⟩
      simp only [PiLp.add_apply, selectSlice]
      rw [← PiLp.add_apply, ← LinearMap.add_apply, ← map_add, uniformAt_add_occupiedAt,
        Matrix.toLpLin_one, LinearMap.id_apply]
    have hη : ‖(scoreOp Γ).toEuclideanLin
        (selectSlice z (fun y => (uniformAt V D (c y)).toEuclideanLin ξ))‖ ≤ √ε * ‖ξ‖ := by
      apply norm_le_sqrt_mul (norm_nonneg _) (norm_nonneg _)
      rw [norm_sq_scoreOp _ hΓ₀]
      refine (uniform_score_bound hc hΓ ?_).trans (mul_le_mul_of_nonneg_left
        (uniform_bound (c := c) hz) hε)
      intro U v
      rw [slice_selectSlice, slice_selectSlice, update_of_ne (hc (U z)).symm]
      apply slice_update_of_uniformAt
      rw [← toEuclideanLin_mul_apply, uniformAt_mul_self]
    have hρ := norm_le_sqrt_mul (norm_nonneg _) (norm_nonneg _)
      ((score_contraction hΓ₀ hΓ₁ _).trans (occupied_bound hinj hz hk))
    generalize selectSlice z (fun y => (uniformAt V D (c y)).toEuclideanLin ξ) = η at he hη
    generalize selectSlice z (fun y => (occupiedAt V D (c y)).toEuclideanLin ξ) = ρ at he hρ
    rw [← norm_sq_scoreOp Γ hΓ₀, ← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [← he, map_add, add_mul, he]
    exact (norm_add_le _ _).trans (add_le_add hη hρ)

end Cslib.Quantum.PurifiedOracle
