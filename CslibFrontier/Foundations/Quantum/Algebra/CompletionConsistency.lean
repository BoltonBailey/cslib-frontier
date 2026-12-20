/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Quantum.Algebra.CompletedMeasurement
public import CslibFrontier.Foundations.Quantum.Algebra.Consistency
public import Mathlib.Algebra.BigOperators.Expect
import CslibFrontier.Foundations.Data.Finset.Expect

/-!
# Consistency after completing a submeasurement

Completing two commuting submeasurements makes failure an ordinary outcome.
When the successful marginals agree, the full disagreement probability is at
most twice the gap between successful mass and diagonal agreement. Under
equality of the squared marginals, this also bounds the local projectivity
defect to which measurement orthogonalization applies.

## Main results

* `Cslib.Quantum.Measurement.one_sub_agreement_le_two_mul_successfulGap` controls
  consistency on the completed alphabet.
* `Cslib.Quantum.Measurement.agreement_le_sum_effect_sq_of_equal` controls
  two-sided agreement by the local squared effects.
* `Cslib.Quantum.Measurement.agreement_le_agreement_map`,
  `Cslib.Quantum.Measurement.abs_agreement_sub_left_le`,
  `Cslib.Quantum.Measurement.abs_agreement_sub_right_le`, and
  `Cslib.Quantum.Measurement.one_sub_agreement_le_of_close` transfer agreement
  through shared relabeling and changes of measurement.
-/

public section

namespace Cslib.Quantum.Measurement

open Finset
open scoped BigOperators Real

variable {A α : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Fintype α]

/-- With identical successful masses, disagreement on the completed alphabet
costs at most twice the successful disagreement on one side. A successful
answer on either side accounts for every disagreement, and an outcome on
which both sides succeed and disagree is counted twice on the right. -/
theorem one_sub_agreement_le_two_mul_successfulGap (φ : AlgState A)
    (L R : Measurement (Option α) A)
    (hcomm : ∀ a b, Commute (L.effect a) (R.effect b))
    (hmass : (φ L.successfulEffect).re = (φ R.successfulEffect).re) :
    1 - agreement φ L R ≤ 2 * ((φ L.successfulEffect).re -
      ∑ a, (φ (L.effect (some a) * R.effect (some a))).re) := by
  have hdiag : (∑ a, (φ (L.effect (some a) * R.effect (some a))).re) ≤
      (φ (L.successfulEffect * R.successfulEffect)).re := by
    simp only [successfulEffect, sum_mul, mul_sum, map_sum, Complex.re_sum]
    exact sum_le_sum fun a _ => single_le_sum (fun b _ => φ.re_apply_nonneg
      ((hcomm (some b) (some a)).mul_nonneg (L.nonneg _) (R.nonneg _))) (mem_univ a)
  have hnone : (φ (L.effect none * R.effect none)).re =
      1 - (φ L.successfulEffect).re - (φ R.successfulEffect).re +
        (φ (L.successfulEffect * R.successfulEffect)).re := by
    rw [L.effect_none_eq_one_sub_successfulEffect, R.effect_none_eq_one_sub_successfulEffect]
    simp only [sub_mul, mul_sub, one_mul, mul_one, map_sub, φ.map_one, Complex.one_re,
      Complex.sub_re]
    ring
  rw [agreement, Fintype.sum_option, hnone]
  linarith only [hdiag, hmass]

/-- Equal squared marginals bound the diagonal agreement by the sum of the
squared effects on either side. In a symmetric tensor strategy the marginal
equality follows from swap invariance of the state. -/
theorem agreement_le_sum_effect_sq_of_equal (φ : AlgState A) (L R : Measurement α A)
    (hcomm : ∀ a, Commute (L.effect a) (R.effect a))
    (hsq : ∀ a, (φ (L.effect a * L.effect a)).re = (φ (R.effect a * R.effect a)).re) :
    agreement φ L R ≤ ∑ a, (φ (L.effect a * L.effect a)).re := by
  have h := two_mul_agreement_le_sum_re_effect_sq φ L R hcomm
  simp only [← hsq] at h
  linarith only [h]

/-- Relabeling both commuting measurements by the same function can only increase
the probability that their outcomes match. -/
theorem agreement_le_agreement_map {β : Type*} [Fintype β] [DecidableEq β]
    (φ : AlgState A) (P Q : Measurement α A) (f : α → β)
    (hcomm : ∀ a b, Commute (P.effect a) (Q.effect b)) :
    agreement φ P Q ≤ agreement φ (P.map f) (Q.map f) := by
  rw [agreement_map_map, agreement]
  refine sum_le_sum fun a _ => ?_
  refine le_trans ?_ (single_le_sum (f := fun b =>
    if f a = f b then (φ (P.effect a * Q.effect b)).re else 0) (fun b _ => ?_) (mem_univ a))
  · simp
  · exact ite_nonneg (φ.re_apply_nonneg ((hcomm a b).mul_nonneg (P.nonneg a) (Q.nonneg b))) le_rfl

/-- Replacing one measurement changes its agreement with a fixed measurement by
at most the square root of the state-dependent squared distance. -/
theorem abs_agreement_sub_right_le (φ : AlgState A) (P Q R : Measurement α A) :
    |agreement φ P Q - agreement φ P R| ≤
      √(∑ a, φ.norm (Q.effect a - R.effect a) ^ 2) := by
  have hP : (∑ a, φ.norm (P.effect a) ^ 2) ≤ 1 := by
    simpa only [AlgState.norm_sq, (P.nonneg _).isSelfAdjoint.star_eq] using
      sum_re_effect_sq_le_one φ P
  simpa only [agreement, (P.nonneg _).isSelfAdjoint.star_eq, mul_sub, map_sub,
    Complex.sub_re, sum_sub_distrib] using
    φ.abs_sum_re_star_mul_le_of_normalized P.effect (fun a => Q.effect a - R.effect a) hP

/-- Replacing the left measurement changes its agreement with a fixed measurement by
at most the square root of the state-dependent squared distance. -/
theorem abs_agreement_sub_left_le (φ : AlgState A) (P Q R : Measurement α A) :
    |agreement φ P R - agreement φ Q R| ≤
      √(∑ a, φ.norm (P.effect a - Q.effect a) ^ 2) := by
  have hR : (∑ a, φ.norm (R.effect a) ^ 2) ≤ 1 := by
    simpa only [AlgState.norm_sq, (R.nonneg _).isSelfAdjoint.star_eq] using
      sum_re_effect_sq_le_one φ R
  simpa only [agreement, (P.nonneg _).isSelfAdjoint.star_eq, (Q.nonneg _).isSelfAdjoint.star_eq,
    star_sub, sub_mul, map_sub, Complex.sub_re, sum_sub_distrib] using
    φ.abs_sum_re_star_mul_le_of_normalized_right (fun a => P.effect a - Q.effect a) R.effect hR

/-- Changing the right measurement increases the mean disagreement by at most
the square root of the mean squared state distance. -/
theorem expect_one_sub_agreement_le_of_distance {X : Type*} [Fintype X]
    (φ : AlgState A) (P Q R : X → Measurement α A) {σ ρ : ℝ}
    (hσ : (𝔼 x, (1 - agreement φ (P x) (Q x))) ≤ σ)
    (hρ : (𝔼 x, ∑ a, φ.norm ((Q x).effect a - (R x).effect a) ^ 2) ≤ ρ) :
    (𝔼 x, (1 - agreement φ (P x) (R x))) ≤ σ + √ρ := by
  let D (x : X) := ∑ a, φ.norm ((Q x).effect a - (R x).effect a) ^ 2
  refine (expect_le_expect fun x _ => by
    linarith only [(abs_le.mp (abs_agreement_sub_right_le φ (P x) (Q x) (R x))).2] :
      (𝔼 x, (1 - agreement φ (P x) (R x))) ≤ 𝔼 x, (1 - agreement φ (P x) (Q x) + √(D x))).trans ?_
  rw [expect_add_distrib]
  exact add_le_add hσ ((Fintype.expect_sqrt_le_sqrt_expect D
    fun _ => sum_nonneg fun _ _ => sq_nonneg _).trans (Real.sqrt_le_sqrt hρ))

/-- Successful mass changes by at most the state norm of the difference of
the two failure effects. -/
theorem abs_successfulMass_sub_le (φ : AlgState A) (P Q : Measurement (Option α) A) :
    |(φ P.successfulEffect).re - (φ Q.successfulEffect).re| ≤
      φ.norm (Q.effect none - P.effect none) := by
  simpa only [Q.effect_none_eq_one_sub_successfulEffect, P.effect_none_eq_one_sub_successfulEffect,
    sub_sub_sub_cancel_left, map_sub, Complex.sub_re] using
    (Complex.abs_re_le_norm (φ (Q.effect none - P.effect none))).trans (φ.norm_apply_le_norm _)

/-- For two close measurements on one side, a measurement on the other side
that agrees with the original controls the distance after relabeling. The
bound is independent of the number of outcomes merged into each fiber. -/
theorem sum_norm_sub_sq_map_le_of_agreement {β : Type*} [Fintype β] [DecidableEq β]
    (φ : AlgState A) (L R P : Measurement α A) (f : α → β)
    (hLR : ∀ a b, Commute (L.effect a) (R.effect b))
    (hLP : ∀ a b, Commute (L.effect a) (P.effect b))
    {δ ρ : ℝ} (hag : 1 - δ ≤ agreement φ L R)
    (happrox : (∑ a, φ.norm (R.effect a - P.effect a) ^ 2) ≤ ρ) :
    ∑ b, φ.norm ((R.map f).effect b - (P.map f).effect b) ^ 2 ≤ 8 * δ + 4 * √ρ := by
  have hcross : 1 - (δ + √ρ) ≤ agreement φ L P := by
    linarith only [(abs_le.mp ((abs_agreement_sub_right_le φ L R P).trans
      (Real.sqrt_le_sqrt happrox))).2, hag]
  have hR := sum_norm_sub_sq_le_of_agreement φ (L.map f) (R.map f)
    (fun b => commute_map_map L R hLR f f b b)
    (hag.trans (agreement_le_agreement_map φ L R f hLR))
  have hP := sum_norm_sub_sq_le_of_agreement φ (L.map f) (P.map f)
    (fun b => commute_map_map L P hLP f f b b)
    (hcross.trans (agreement_le_agreement_map φ L P f hLP))
  have htri := sum_norm_sub_sq_triangle φ (R.map f) (L.map f) (P.map f)
  simp only [fun b => φ.norm_sub_comm ((R.map f).effect b) ((L.map f).effect b)] at htri
  linarith only [hR, hP, htri]

/-- Two measurements close to an agreeing pair of measurements still agree up to the
square-root distance bounds. -/
theorem one_sub_agreement_le_of_close (φ : AlgState A) (L R PL PR : Measurement α A)
    {δ ρL ρR : ℝ} (hLR : 1 - δ ≤ agreement φ L R)
    (hdistL : (∑ a, φ.norm (L.effect a - PL.effect a) ^ 2) ≤ ρL)
    (hdistR : (∑ a, φ.norm (R.effect a - PR.effect a) ^ 2) ≤ ρR) :
    1 - agreement φ PL PR ≤ δ + √ρL + √ρR := by
  have hright := (abs_agreement_sub_right_le φ L R PR).trans (Real.sqrt_le_sqrt hdistR)
  have hleft := (abs_agreement_sub_left_le φ L PL PR).trans (Real.sqrt_le_sqrt hdistL)
  linarith only [hLR, (abs_le.mp hright).2, (abs_le.mp hleft).2]

end Cslib.Quantum.Measurement
