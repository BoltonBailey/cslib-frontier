/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF.RealExpect
public import Mathlib.Analysis.Convex.Function
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.Variance

/-!
# Finite expectations and the operations on distributions

Facts about `Cslib.Probability.PMF.expect` that its unfolding `∑ a, (p a).toReal * f a` does not
already have in `Cslib.Probability.PMF.sum_bind_mul`, `Cslib.Probability.PMF.sum_map_mul`,
`Cslib.Probability.PMF.sum_toReal_mul_mono_support` and their neighbours: point masses, the
exchange of two independent expectations, averaging, Jensen's inequality for concave functions and
the comparison of expectations under a bounded density. A point of the support has positive mass
(`Cslib.Probability.PMF.toReal_apply_pos`), a fact that downstream comparisons of divergences use.

## Main results

* `Cslib.Probability.PMF.expect_pure`: the expectation under a point mass.
* `Cslib.Probability.PMF.expect_comm`: two independent expectations may be exchanged.
* `Cslib.Probability.PMF.exists_mem_support_le_expect`: some possible outcome is at most the mean.
* `Cslib.Probability.PMF.toReal_apply_pos`: a point of the support has positive probability.
* `Cslib.Probability.PMF.expect_comp_le_of_concaveOn`: Jensen's inequality.
* `Cslib.Probability.PMF.expect_le_mul_expect`: a density bounded by `c` multiplies the expectations
  of functions nonnegative on the support by at most `c`.
* `Cslib.Probability.PMF.expect_uniformOfFintype_bool`: the mean under a fair bit is the average
  of the two values.
* `Cslib.Probability.PMF.ext_of_expect_eq`: a distribution on a finite type is determined by its
  expectations.
-/

public section

namespace Cslib.Probability.PMF

open Finset

variable {α β : Type*} [Fintype α]

/-- The expectation under a point mass is the value at the point. -/
@[simp] theorem expect_pure (a : α) (f : α → ℝ) : expect (PMF.pure a) f = f a :=
  sum_pure_toReal_mul (mem_univ a) f

/-- Expectation is monotone. -/
@[gcongr] theorem expect_mono (p : PMF α) {f g : α → ℝ} (h : ∀ a, f a ≤ g a) :
    expect p f ≤ expect p g :=
  sum_toReal_mul_mono_support p fun a _ => h a

/-- Pulling a left constant factor out of an expectation. -/
theorem expect_const_mul (p : PMF α) (c : ℝ) (f : α → ℝ) :
    expect p (fun a => c * f a) = c * expect p f := by
  simp only [expect, mul_sum, mul_left_comm c]

/-- Two independent expectations may be exchanged. -/
theorem expect_comm [Fintype β] (p : PMF α) (q : PMF β) (f : α → β → ℝ) :
    (expect p fun a => expect q (f a)) = expect q fun b => expect p fun a => f a b := by
  simp only [expect, mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm]

/-- Averaging: some possible outcome is at most the mean. -/
theorem exists_mem_support_le_expect (p : PMF α) (f : α → ℝ) :
    ∃ a ∈ p.support, f a ≤ expect p f := by
  classical
  obtain ⟨a, ha⟩ := p.support_nonempty
  obtain ⟨b, hb, least⟩ := (univ.filter (· ∈ p.support)).exists_min_image f
    ⟨a, mem_filter.2 ⟨mem_univ a, ha⟩⟩
  exact ⟨b, (mem_filter.1 hb).2,
    le_sum_toReal_mul_of_support p fun c hc => least c (mem_filter.2 ⟨mem_univ c, hc⟩)⟩

/-- A point of the support has positive real-valued probability. -/
theorem toReal_apply_pos {γ : Type*} (p : PMF γ) {a : γ} (h : a ∈ p.support) : 0 < (p a).toReal :=
  ENNReal.toReal_pos ((p.mem_support_iff a).1 h) (p.apply_ne_top a)

/-- One term of the expectation of a function that is nonnegative on the support is at most the
expectation. -/
theorem toReal_mul_le_expect (p : PMF α) {f : α → ℝ} (hf : ∀ a ∈ p.support, 0 ≤ f a) (a : α) :
    (p a).toReal * f a ≤ expect p f := by
  refine single_le_sum (f := fun b => (p b).toReal * f b) (fun b _ => ?_) (mem_univ a)
  by_cases hb : b ∈ p.support
  · exact mul_nonneg ENNReal.toReal_nonneg (hf b hb)
  · simp [(p.apply_eq_zero_iff b).2 hb]

/-- Under a density bounded by `c`, the expectation of a function that is nonnegative on the support
of `q` grows by at most the factor `c`. -/
theorem expect_le_mul_expect {p q : PMF α} {c : ℝ} (h : ∀ a, (p a).toReal ≤ c * (q a).toReal)
    {f : α → ℝ} (hf : ∀ a ∈ q.support, 0 ≤ f a) : expect p f ≤ c * expect q f := by
  rw [expect, expect, mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [← mul_assoc]
  by_cases ha : a ∈ q.support
  · exact mul_le_mul_of_nonneg_right (h a) (hf a ha)
  · have hq : (q a).toReal = 0 := by simp [(q.apply_eq_zero_iff a).2 ha]
    have hp : (p a).toReal = 0 := le_antisymm (by simpa [hq] using h a) ENNReal.toReal_nonneg
    simp [hp, hq]

/-- **Jensen's inequality** for a concave function. -/
theorem expect_comp_le_of_concaveOn {s : Set ℝ} {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ s φ) (p : PMF α)
    {X : α → ℝ} (h : ∀ a ∈ p.support, X a ∈ s) :
    (expect p fun a => φ (X a)) ≤ φ (expect p X) := by
  classical
  set t := univ.filter (· ∈ p.support)
  have on_t (f : α → ℝ) : expect p f = ∑ a ∈ t, (p a).toReal * f a :=
    (sum_subset (subset_univ t) fun a _ ha => by
      rw [(p.apply_eq_zero_iff a).2 fun h => ha (mem_filter.2 ⟨mem_univ a, h⟩),
        ENNReal.toReal_zero, zero_mul]).symm
  rw [on_t, on_t]
  simpa only [smul_eq_mul] using hφ.le_map_sum (t := t) (w := fun a => (p a).toReal) (p := X)
    (fun a _ => ENNReal.toReal_nonneg)
    (by simpa using (on_t fun _ => 1).symm.trans (expect_const p 1))
    fun a ha => h a (mem_filter.1 ha).2

/-- The mass of a point is the expectation of its indicator. -/
theorem toReal_apply_eq_expect [DecidableEq α] (p : PMF α) (a : α) :
    (p a).toReal = expect p fun b => if b = a then 1 else 0 := by
  simp [expect]

/-- Distributions on a finite type with the same expectations are equal. -/
theorem ext_of_expect_eq {p q : PMF α} (h : ∀ f : α → ℝ, expect p f = expect q f) : p = q := by
  classical
  exact PMF.ext fun a => (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top a) (q.apply_ne_top a)).1
    (by rw [toReal_apply_eq_expect, h, ← toReal_apply_eq_expect])

/-- The mean under a uniform bit is the average of the two values. -/
theorem expect_uniformOfFintype_bool (g : Bool → ℝ) :
    expect (PMF.uniformOfFintype Bool) g = (g false + g true) / 2 := by
  rw [expect_uniformOfFintype, Fintype.expect_eq_sum_div_card]
  simp [add_comm]

end Cslib.Probability.PMF
