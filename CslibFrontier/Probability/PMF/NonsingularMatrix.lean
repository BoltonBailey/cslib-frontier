/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import CslibFrontier.Foundations.Algebra.BigOperators.OneSubProd
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Singularity and invertibility probabilities of uniform matrices over finite fields

Exact cardinality and uniform probability bounds for invertible and singular `m × m` matrices over
a finite field `𝔽`, shared by UOV vinegar-retry analysis and prime-modulus normal-form LWE
reductions.

## Main definitions

* `Cslib.Probability.PMF.singularMatrixProb`: real-valued probability that a uniformly sampled
  `m × m` matrix over `𝔽` is singular.

## Main results

* `Cslib.Probability.PMF.card_nonsingularMatrices`: exact number of invertible `m × m` matrices
  over `𝔽`, `∏ i : Fin m, (|𝔽| ^ m - |𝔽| ^ i)`.
* `Cslib.Probability.PMF.toReal_nonsingularMatrixProb`: exact invertibility probability
  `∏ k < m, (1 - |𝔽|⁻¹ ^ (k + 1))`.
* `Cslib.Probability.PMF.singularMatrixProb_eq`: exact singularity probability
  `1 - ∏ k < m, (1 - |𝔽|⁻¹ ^ (k + 1))`.
* `Cslib.Probability.PMF.singularMatrixProb_le`,
  `Cslib.Probability.PMF.toOuterMeasure_singularMatrices_le`: uniform singularity upper bound
  `(|𝔽| - 1)⁻¹` in `ℝ` and `ℝ≥0∞`.
* `Cslib.Probability.PMF.quarter_le_one_sub_singularMatrixProb`: universal invertibility lower
  bound `1 / 4 ≤ 1 - singularMatrixProb 𝔽 m` for every finite field `𝔽` and dimension `m`.
-/

public section

namespace Cslib.Probability.PMF

open Matrix
open scoped ENNReal BigOperators

variable (𝔽 : Type*) [Field 𝔽] [Fintype 𝔽]

private noncomputable def nonsingularMatrixEquivGL (m : ℕ) :
    {A : Matrix (Fin m) (Fin m) 𝔽 // IsUnit A.det} ≃ GL (Fin m) 𝔽 where
  toFun A := ((Matrix.isUnit_iff_isUnit_det A.val).mpr A.property).unit
  invFun g := ⟨g.val, (Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Units.ext rfl

/-- Exact number of invertible `m × m` matrices over a finite field `𝔽`. -/
theorem card_nonsingularMatrices [DecidableEq 𝔽] (m : ℕ) :
    Fintype.card {A : Matrix (Fin m) (Fin m) 𝔽 // IsUnit A.det} =
      ∏ i : Fin m, (Fintype.card 𝔽 ^ m - Fintype.card 𝔽 ^ (i : ℕ)) := by
  classical
  rw [Fintype.card_congr (nonsingularMatrixEquivGL 𝔽 m), ← Nat.card_eq_fintype_card,
    Matrix.card_GL_field]

/-- Probability that a uniformly sampled `m × m` matrix over a finite field `𝔽` is singular. -/
@[expose]
noncomputable def singularMatrixProb (m : ℕ) : ℝ :=
  ((PMF.uniformOfFintype (Matrix (Fin m) (Fin m) 𝔽)).toOuterMeasure {A | ¬ IsUnit A.det}).toReal

/-- Exact invertibility probability of a uniformly sampled `m × m` matrix over `𝔽`:
`∏ k < m, (1 - |𝔽|⁻¹ ^ (k + 1))`. -/
theorem toReal_nonsingularMatrixProb (m : ℕ) :
    ((PMF.uniformOfFintype (Matrix (Fin m) (Fin m) 𝔽)).toOuterMeasure
        {A | IsUnit A.det}).toReal =
      ∏ k ∈ Finset.range m, (1 - ((Fintype.card 𝔽 : ℝ)⁻¹) ^ (k + 1)) := by
  classical
  set q : ℕ := Fintype.card 𝔽
  have hq : 0 < q := Fintype.card_pos
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [toOuterMeasure_uniformOfFintype_toReal,
    show (Finset.univ.filter (· ∈ ({A : Matrix (Fin m) (Fin m) 𝔽 | IsUnit A.det} : Set _))).card =
      Fintype.card {A : Matrix (Fin m) (Fin m) 𝔽 // IsUnit A.det} from
      (Fintype.card_subtype _).symm,
    card_nonsingularMatrices,
    ← Nat.card_eq_fintype_card (α := Matrix (Fin m) (Fin m) 𝔽), Matrix.card_matrix,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, Nat.cast_prod,
    Nat.cast_pow, pow_mul,
    show ((Fintype.card 𝔽 : ℝ) ^ m) ^ m = ∏ _ : Fin m, (Fintype.card 𝔽 : ℝ) ^ m by
      simp [Finset.prod_const],
    ← Finset.prod_div_distrib, ← Fin.prod_univ_eq_prod_range,
    ← Equiv.prod_comp (Fin.revPerm (n := m))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Nat.cast_sub (Nat.pow_le_pow_right hq (Fin.revPerm i).isLt.le), Nat.cast_pow, Nat.cast_pow,
    sub_div, div_self (pow_ne_zero _ hqR), inv_pow]
  congr 1
  rw [div_eq_iff (pow_ne_zero _ hqR), eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ hqR), ← pow_add,
    Fin.revPerm_apply, Fin.val_rev]
  congr 1
  omega

/-- Exact formula for the singularity probability of a uniform `m × m` matrix over `𝔽`:
`1 - ∏ k < m, (1 - |𝔽|⁻¹ ^ (k + 1))`. -/
theorem singularMatrixProb_eq (m : ℕ) :
    singularMatrixProb 𝔽 m =
      1 - ∏ k ∈ Finset.range m, (1 - ((Fintype.card 𝔽 : ℝ)⁻¹) ^ (k + 1)) := by
  rw [singularMatrixProb,
    show {A : Matrix (Fin m) (Fin m) 𝔽 | ¬ IsUnit A.det} = {A | IsUnit A.det}ᶜ from rfl,
    toOuterMeasure_toReal_compl, toReal_nonsingularMatrixProb]

private theorem sum_geom_succ_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (m : ℕ) :
    ∑ k ∈ Finset.range m, p ^ (k + 1) ≤ p / (1 - p) := by
  rw [le_div_iff₀ (sub_pos.mpr hp1),
    Finset.sum_congr rfl fun k _ => pow_succ' p k, ← Finset.mul_sum, mul_assoc, geom_sum_mul_neg]
  nlinarith [pow_nonneg hp0 m]

/-- Uniform upper bound `singularMatrixProb 𝔽 m ≤ (|𝔽| - 1)⁻¹` for every finite field `𝔽` and
matrix dimension `m`. -/
theorem singularMatrixProb_le (m : ℕ) :
    singularMatrixProb 𝔽 m ≤ ((Fintype.card 𝔽 : ℝ) - 1)⁻¹ := by
  have hq1 : (1 : ℝ) < Fintype.card 𝔽 := Nat.one_lt_cast.mpr Fintype.one_lt_card
  set p : ℝ := (Fintype.card 𝔽 : ℝ)⁻¹
  have hp0 : 0 ≤ p := inv_nonneg.mpr (by linarith)
  have hp1 : p < 1 := inv_lt_one_of_one_lt₀ hq1
  rw [singularMatrixProb_eq 𝔽 m]
  refine ((Finset.range m).one_sub_prod_le_sum_one_sub
    (fun k _ => sub_nonneg.2 (pow_le_one₀ hp0 hp1.le))
    (fun k _ => sub_le_self _ (pow_nonneg hp0 _))).trans ?_
  simp only [sub_sub_cancel]
  refine (sum_geom_succ_le hp0 hp1 m).trans_eq ?_
  dsimp only [p]
  field_simp [show (Fintype.card 𝔽 : ℝ) ≠ 0 by linarith,
    show (Fintype.card 𝔽 : ℝ) - 1 ≠ 0 by linarith]

/-- Extended-nonnegative singularity bound: the `PMF.uniformOfFintype` probability that an
`m × m` matrix over `𝔽` is singular is at most `(|𝔽| - 1)⁻¹`. -/
theorem toOuterMeasure_singularMatrices_le (m : ℕ) :
    (PMF.uniformOfFintype (Matrix (Fin m) (Fin m) 𝔽)).toOuterMeasure {A | ¬ IsUnit A.det} ≤
      ((Fintype.card 𝔽 - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  have hq2 : 2 ≤ Fintype.card 𝔽 := Fintype.one_lt_card
  have hne : ((Fintype.card 𝔽 - 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ennreal_to_real
  rw [Nat.cast_sub (by omega), Nat.cast_one]
  exact singularMatrixProb_le 𝔽 m

/-- For every finite field `𝔽` and dimension `m`, a uniformly sampled `m × m` matrix over `𝔽` is
invertible with probability at least `1 / 4`. -/
theorem quarter_le_one_sub_singularMatrixProb (m : ℕ) :
    (1 / 4 : ℝ) ≤ 1 - singularMatrixProb 𝔽 m := by
  rw [singularMatrixProb_eq, sub_sub_cancel]
  rcases m with _ | r
  · norm_num
  · rw [Finset.prod_range_succ']
    set p : ℝ := (Fintype.card 𝔽 : ℝ)⁻¹
    have hq2 : (2 : ℝ) ≤ Fintype.card 𝔽 := by exact_mod_cast Fintype.one_lt_card (α := 𝔽)
    have hp0 : 0 ≤ p := inv_nonneg.mpr (by linarith)
    have hp_half : p ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ zero_lt_two hq2
    have hu := (Finset.range r).one_sub_prod_le_sum_one_sub (b := fun k => 1 - p ^ (k + 2))
      (fun k _ => sub_nonneg.2 (pow_le_one₀ hp0 (by linarith)))
      (fun k _ => sub_le_self _ (pow_nonneg hp0 _))
    simp only [sub_sub_cancel] at hu
    have hsum : ∑ k ∈ Finset.range r, p ^ (k + 2) ≤ 1 / 2 := by
      rw [Finset.sum_congr rfl fun k _ => pow_succ' p (k + 1), ← Finset.mul_sum]
      have hgeom : ∑ k ∈ Finset.range r, p ^ (k + 1) ≤ 1 :=
        (sum_geom_succ_le hp0 (by linarith) r).trans ((div_le_one (by linarith)).mpr (by linarith))
      nlinarith
    nlinarith [show p ^ (0 + 1) = p by simp]

end Cslib.Probability.PMF
