/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF

/-!
# Expectations that only see the support

Expectations under `p : PMF α` depend only on the score on `p.support`. This applies to
extended nonnegative expectations and to finite real expectations. These lemmas package the
off-support case split (`p a = 0`) that otherwise recurs whenever an invariant holds only on the
support, such as a pinned abstract state in the randomized state-transition certificates.

## Main results

* `Cslib.Probability.PMF.tsum_mul_congr_support`: expectations of functions agreeing on the
  support are equal.
* `Cslib.Probability.PMF.tsum_mul_const`, `.tsum_mul_eq_const_of_support`: a score
  constant on the support has expectation equal to that constant.
* `Cslib.Probability.PMF.tsum_mul_affine`: affine functions of a score can be averaged by
  averaging the score before scaling and adding the constant.
* `Cslib.Probability.PMF.tsum_mul_add_of_support`: a summand that is constant on the support
  leaves the expectation as that constant.
* `Cslib.Probability.PMF.tsum_mul_mono_support`: pointwise inequalities on the support preserve
  expectations.
* `Cslib.Probability.PMF.tsum_mul_le_of_support`, `.le_tsum_mul_of_support`: pointwise upper
  and lower bounds on the support give the same bounds on the expectation.
* `Cslib.Probability.PMF.sum_toReal_mul_mono_support`,
  `.sum_toReal_mul_congr_support`: the same monotonicity and congruence for finite real scores.
-/

public section

namespace Cslib.Probability.PMF

open scoped ENNReal

variable {α : Type*}

/-- An expectation depends only on the values of the integrand on the support. -/
theorem tsum_mul_congr_support (p : PMF α) {f g : α → ℝ≥0∞} (h : ∀ a ∈ p.support, f a = g a) :
    ∑' a, p a * f a = ∑' a, p a * g a := by
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [(PMF.apply_eq_zero_iff p a).mpr ha, zero_mul, zero_mul]

/-- The expectation of a constant is that constant. -/
theorem tsum_mul_const (p : PMF α) (c : ℝ≥0∞) : ∑' a, p a * c = c := by
  rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

/-- A score constant on the support has expectation equal to that constant. -/
theorem tsum_mul_eq_const_of_support (p : PMF α) {f : α → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ a ∈ p.support, f a = c) : ∑' a, p a * f a = c :=
  (tsum_mul_congr_support p h).trans (tsum_mul_const p c)

/-- The expectation of an affine function of a score is that function of its expectation. -/
theorem tsum_mul_affine (p : PMF α) (f : α → ℝ≥0∞) (c b : ℝ≥0∞) :
    (∑' a, p a * (c * f a + b)) = c * (∑' a, p a * f a) + b := by
  simp only [mul_add, mul_left_comm _ c, tsum_add, ENNReal.tsum_mul_left, tsum_mul_const]

/-- A summand equal to the constant `c` on the support contributes exactly `c` to the
expectation. -/
theorem tsum_mul_add_of_support (p : PMF α) {g f : α → ℝ≥0∞} {c : ℝ≥0∞}
    (hg : ∀ a ∈ p.support, g a = c) :
    ∑' a, p a * (g a + f a) = c + ∑' a, p a * f a := by
  rw [tsum_mul_congr_support p (g := fun a => c + f a) fun a ha => by rw [hg a ha]]
  simpa only [one_mul, add_comm c] using tsum_mul_affine p f 1 c

/-- Pointwise inequalities on the support preserve `ℝ≥0∞`-valued expectations. -/
theorem tsum_mul_mono_support (p : PMF α) {f g : α → ℝ≥0∞}
    (h : ∀ a ∈ p.support, f a ≤ g a) :
    ∑' a, p a * f a ≤ ∑' a, p a * g a := by
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ p.support
  · exact mul_le_mul_right (h a ha) _
  · rw [(PMF.apply_eq_zero_iff p a).mpr ha, zero_mul, zero_mul]

/-- An integrand bounded by `c` on the support has expectation at most `c`. This is the
support-restricted form of `Cslib.Probability.PMF.tsum_mul_le_of_forall_le`. -/
theorem tsum_mul_le_of_support (p : PMF α) {f : α → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ a ∈ p.support, f a ≤ c) :
    ∑' a, p a * f a ≤ c :=
  (tsum_mul_mono_support p h).trans_eq (tsum_mul_const p c)

/-- An integrand bounded below by `c` on the support has expectation at least `c`. -/
theorem le_tsum_mul_of_support (p : PMF α) {f : α → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ a ∈ p.support, c ≤ f a) : c ≤ ∑' a, p a * f a :=
  (tsum_mul_const p c).symm.trans_le (tsum_mul_mono_support p h)

/-- Finite real expectations are monotone under pointwise inequalities on the support. -/
theorem sum_toReal_mul_mono_support {α : Type*} [Fintype α] (p : PMF α) {f g : α → ℝ}
    (h : ∀ a ∈ p.support, f a ≤ g a) :
    ∑ a, (p a).toReal * f a ≤ ∑ a, (p a).toReal * g a := by
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases ha : a ∈ p.support
  · exact mul_le_mul_of_nonneg_left (h a ha) ENNReal.toReal_nonneg
  · rw [(p.apply_eq_zero_iff a).mpr ha, ENNReal.toReal_zero, zero_mul, zero_mul]

/-- Finite real expectations depend only on the values of the scores on the support. -/
theorem sum_toReal_mul_congr_support {α : Type*} [Fintype α] (p : PMF α)
    {f g : α → ℝ} (h : ∀ a ∈ p.support, f a = g a) :
    ∑ a, (p a).toReal * f a = ∑ a, (p a).toReal * g a :=
  le_antisymm (sum_toReal_mul_mono_support p fun a ha => (h a ha).le)
    (sum_toReal_mul_mono_support p fun a ha => (h a ha).ge)

end Cslib.Probability.PMF
