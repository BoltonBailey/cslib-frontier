/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Quantum.Algebra.Measurement
import CslibFrontier.Foundations.Quantum.Algebra.Consistency

/-!
# State-dependent bounds for measurement distributions

Inserting all effects of a measurement between two families of operators gives a sum of
matrix coefficients bounded by the product of the families' state norms. In particular,
the bound has no factor for the number of outcomes of the inserted measurement. When
one family of projectors commutes with the state in its trace pairing, the same Cauchy–Schwarz
argument controls the error of replacing a second projective measurement.
-/

public section

namespace Cslib.Quantum.Measurement

open Finset

variable {A α β : Type*} [Fintype α] [Fintype β] [Ring A] [StarRing A] [PartialOrder A]
  [StarOrderedRing A] [Algebra ℂ A] [StarModule ℂ A] [SelfAdjointDecompose A]
  [TopologicalSpace A] [T2Space A] [IsSemitopologicalRing A]
  [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint]

omit [Fintype α] [Fintype β] [TopologicalSpace A] [T2Space A] [IsSemitopologicalRing A]
  [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint] in
private theorem sum_abs_re_apply_star_mul_le {γ : Type*} [Fintype γ] (φ : AlgState A)
    (u v : γ → A) :
    (∑ i, |(φ (star (u i) * v i)).re|) ≤
      √(∑ i, φ.norm (u i) ^ 2) * √(∑ i, φ.norm (v i) ^ 2) :=
  (sum_le_sum fun i _ => (Complex.abs_re_le_norm _).trans (φ.norm_apply_star_mul_le (u i) (v i)))
    |>.trans (Real.sum_mul_le_sqrt_mul_sqrt _ _ _)

/-- Cauchy–Schwarz for a sum of coefficients weighted by the effects of a measurement. -/
private theorem sum_abs_re_apply_star_mul_effect_mul_le (φ : AlgState A) (M : Measurement β A)
    (u v : α → A) :
    (∑ a, ∑ b, |(φ (star (u a) * M.effect b * v a)).re|) ≤
      √(∑ a, φ.norm (u a) ^ 2) * √(∑ a, φ.norm (v a) ^ 2) := by
  let R (b : β) := CFC.sqrt (M.effect b)
  have hR (b : β) : star (R b) * R b = M.effect b :=
    (CFC.sqrt_nonneg (M.effect b)).isSelfAdjoint.star_eq.symm ▸
      CFC.sqrt_mul_sqrt_self _ (M.nonneg b)
  have hprod (b : β) (x y : A) : star (R b * x) * (R b * y) = star x * M.effect b * y := by
    rw [star_mul, mul_assoc, ← mul_assoc (star (R b)), hR, mul_assoc]
  have hnorm (w : α → A) :
      (∑ p : α × β, φ.norm (R p.2 * w p.1) ^ 2) = ∑ a, φ.norm (w a) ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    simp only [AlgState.norm_sq, hprod, ← Complex.re_sum, ← map_sum, ← sum_mul, ← mul_sum,
      M.sum_effect, mul_one]
  simpa only [Fintype.sum_prod_type, hprod, hnorm] using
    sum_abs_re_apply_star_mul_le φ (fun p : α × β => R p.2 * u p.1) (fun p => R p.2 * v p.1)

/-- Replacing the operators on both sides of a measurement changes the resulting weights
by at most the state-norm distance of the replacement times the sum of the two norms. -/
private theorem sum_abs_re_apply_conjugation_sub_le (φ : AlgState A) (M : Measurement β A)
    (u v : α → A) :
    (∑ a, ∑ b, |(φ (star (u a) * M.effect b * u a)).re -
        (φ (star (v a) * M.effect b * v a)).re|) ≤
      √(∑ a, φ.norm (u a - v a) ^ 2) *
        (√(∑ a, φ.norm (u a) ^ 2) + √(∑ a, φ.norm (v a) ^ 2)) := by
  have hdiff (a : α) (b : β) :
      (φ (star (u a) * M.effect b * u a)).re - (φ (star (v a) * M.effect b * v a)).re =
        (φ (star (u a) * M.effect b * (u a - v a))).re +
          (φ (star (u a - v a) * M.effect b * v a)).re := by
    rw [← Complex.sub_re, ← Complex.add_re, ← map_sub, ← map_add]
    refine congrArg (fun z => (φ z).re) ?_
    rw [star_sub]
    noncomm_ring
  refine (sum_le_sum fun a _ => sum_le_sum fun b _ => hdiff a b ▸ abs_add_le _ _).trans ?_
  simp only [sum_add_distrib, mul_add,
    mul_comm (√(∑ a, φ.norm (u a - v a) ^ 2)) (√(∑ a, φ.norm (u a) ^ 2))]
  exact add_le_add (M.sum_abs_re_apply_star_mul_effect_mul_le φ u fun a => u a - v a)
    (M.sum_abs_re_apply_star_mul_effect_mul_le φ (fun a => u a - v a) v)

omit [T2Space A] [IsSemitopologicalRing A] in
private theorem sum_effect_norm_sq_le_one (φ : AlgState A) (P : Measurement α A) :
    (∑ a, φ.norm (P.effect a) ^ 2) ≤ 1 := by
  simpa only [AlgState.norm_sq, (P.nonneg _).isSelfAdjoint.star_eq] using
    sum_re_effect_sq_le_one φ P

/-- Replacing one measurement inside a quadratic expression changes its weights by at
most twice the state-dependent distance between the two families of effects. -/
private theorem sum_abs_re_apply_effect_conjugation_sub_le (φ : AlgState A) (M : Measurement β A)
    (P Q : Measurement α A) :
    (∑ a, ∑ b, |(φ (P.effect a * M.effect b * P.effect a)).re -
        (φ (Q.effect a * M.effect b * Q.effect a)).re|) ≤
      2 * √(∑ a, φ.norm (P.effect a - Q.effect a) ^ 2) := by
  have h := M.sum_abs_re_apply_conjugation_sub_le φ P.effect Q.effect
  simp only [(P.nonneg _).isSelfAdjoint.star_eq, (Q.nonneg _).isSelfAdjoint.star_eq] at h
  refine h.trans ?_
  rw [mul_comm 2]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  simpa only [Real.sqrt_one, one_add_one_eq_two] using add_le_add
    (Real.sqrt_le_sqrt (sum_effect_norm_sq_le_one φ P))
    (Real.sqrt_le_sqrt (sum_effect_norm_sq_le_one φ Q))

/-- A projective measurement commuting with `M` can be moved to the same side as `M`
with an error controlled by its distance from the replacement. -/
theorem sum_abs_re_apply_effect_mul_sub_conjugation_le (φ : AlgState A)
    (M : Measurement β A) (P Q : Measurement α A) (hP : P.IsProjective)
    (hcomm : ∀ a b, Commute (P.effect a) (M.effect b)) :
    (∑ a, ∑ b, |(φ (P.effect a * M.effect b)).re -
        (φ (Q.effect a * M.effect b * Q.effect a)).re|) ≤
      2 * √(∑ a, φ.norm (P.effect a - Q.effect a) ^ 2) := by
  have h (a : α) (b : β) :
      P.effect a * M.effect b * P.effect a = P.effect a * M.effect b := by
    rw [mul_assoc, (hcomm a b).symm.eq, ← mul_assoc, hP a]
  simpa only [h] using M.sum_abs_re_apply_effect_conjugation_sub_le φ P Q

omit [T2Space A] [IsSemitopologicalRing A] in
/-- If the projectors of `M` commute with the state in the trace pairing, changing a
projective second measurement changes the joint weights by at most twice its
state-dependent distance. The other two measurements may act on the same algebra as `M`. -/
private theorem sum_abs_re_apply_mul_sub_mul_le_of_central (φ : AlgState A)
    (M : Measurement β A) (P Q : Measurement α A)
    (hM : M.IsProjective) (hP : P.IsProjective) (hQ : Q.IsProjective)
    (hcentral : ∀ b z, φ (M.effect b * z) = φ (z * M.effect b)) :
    (∑ a, ∑ b, |(φ (M.effect b * P.effect a)).re - (φ (M.effect b * Q.effect a)).re|) ≤
      2 * √(∑ a, φ.norm (P.effect a - Q.effect a) ^ 2) := by
  let D (a : α) := P.effect a - Q.effect a
  let restrict (w : α → A) (p : α × β) := w p.1 * M.effect p.2
  have hcoeff (u v : α → A) (a : α) (b : β) :
      φ (star (restrict u (a, b)) * restrict v (a, b)) = φ (M.effect b * (star (u a) * v a)) := by
    simp only [restrict, star_mul, (M.nonneg b).isSelfAdjoint.star_eq, mul_assoc]
    rw [hcentral b (star (u a) * (v a * M.effect b)), mul_assoc, mul_assoc, hM b, ← mul_assoc,
      ← hcentral b]
  have hnorm (w : α → A) :
      (∑ p, φ.norm (restrict w p) ^ 2) = ∑ a, φ.norm (w a) ^ 2 := by
    simp only [Fintype.sum_prod_type, AlgState.norm_sq, hcoeff, ← Complex.re_sum, ← map_sum,
      ← sum_mul, M.sum_effect, one_mul]
  have hdiff (a : α) (b : β) :
      (φ (M.effect b * P.effect a)).re - (φ (M.effect b * Q.effect a)).re =
        (φ (star (restrict P.effect (a, b)) * restrict D (a, b))).re +
        (φ (star (restrict D (a, b)) * restrict Q.effect (a, b))).re := by
    rw [hcoeff, hcoeff, ← Complex.sub_re, ← Complex.add_re, ← map_sub, ← map_add]
    exact congrArg (fun z => (φ z).re) (by
      simp only [D, star_sub, (P.nonneg a).isSelfAdjoint.star_eq,
        (Q.nonneg a).isSelfAdjoint.star_eq, mul_sub, sub_mul, hP a, hQ a]
      abel)
  have h₁ := sum_abs_re_apply_star_mul_le φ (restrict P.effect) (restrict D)
  have h₂ := sum_abs_re_apply_star_mul_le φ (restrict D) (restrict Q.effect)
  simp only [hnorm, Fintype.sum_prod_type] at h₁ h₂
  refine (sum_le_sum fun a _ => sum_le_sum fun b _ => hdiff a b ▸ abs_add_le _ _).trans ?_
  simp only [sum_add_distrib]
  refine (add_le_add h₁ h₂).trans (by
    rw [mul_comm (√(∑ a, φ.norm (P.effect a) ^ 2)), ← mul_add, mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by
      simpa only [Real.sqrt_one, one_add_one_eq_two] using add_le_add
        (Real.sqrt_le_sqrt (sum_effect_norm_sq_le_one φ P))
        (Real.sqrt_le_sqrt (sum_effect_norm_sq_le_one φ Q))) (Real.sqrt_nonneg _))

/-- Sequential weights are close to the product weights of two projective measurements
when the first replacement commutes with the state in the trace pairing. -/
theorem sum_abs_re_apply_conjugation_sub_mul_le_of_central (φ : AlgState A)
    (P Q : Measurement α A) (R T : Measurement β A) (hQ : Q.IsProjective)
    (hR : R.IsProjective) (hT : T.IsProjective)
    (hcentral : ∀ a z, φ (Q.effect a * z) = φ (z * Q.effect a)) :
    (∑ a, ∑ b, |(φ (P.effect a * R.effect b * P.effect a)).re -
        (φ (Q.effect a * T.effect b)).re|) ≤
      2 * √(∑ a, φ.norm (P.effect a - Q.effect a) ^ 2) +
        2 * √(∑ b, φ.norm (R.effect b - T.effect b) ^ 2) := by
  have hx := R.sum_abs_re_apply_effect_conjugation_sub_le φ P Q
  simp only [show ∀ a b, φ (Q.effect a * R.effect b * Q.effect a) = φ (Q.effect a * R.effect b) from
    fun a b => by rw [mul_assoc, hcentral a (R.effect b * Q.effect a), mul_assoc, hQ a,
      hcentral a]] at hx
  have hy := Q.sum_abs_re_apply_mul_sub_mul_le_of_central φ R T hQ hR hT hcentral
  rw [sum_comm] at hy
  refine (sum_le_sum fun a _ => sum_le_sum fun b _ =>
    abs_sub_le _ (φ (Q.effect a * R.effect b)).re _).trans ?_
  simp only [sum_add_distrib]
  exact add_le_add hx hy

end Cslib.Quantum.Measurement
