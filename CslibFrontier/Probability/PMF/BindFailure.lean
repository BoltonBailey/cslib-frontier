/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (addition to `Cslib/Probability/PMF.lean`)

public import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.SupportTsum

/-!
# Failure of a continuation after a bad first stage

After a random first stage `p`, a continuation `kernel` reaches `event` with probability at most
the probability that the first stage is bad plus a bound on reaching `event` from its supported
good outcomes. This is `toOuterMeasure_bind_failure_le` stated for the bad set instead of its
complement; it replaces the recurring split of `∑' a, p a * (kernel a).toOuterMeasure event` into
`bad.indicator 1 a + error`.

## Main results

* `Cslib.Probability.PMF.toOuterMeasure_bind_le_add_of_le`: compare two continuations off a bad
  first-stage event, retaining their pointwise slack.
* `Cslib.Probability.PMF.toOuterMeasure_bind_le_add`: the failure bound for a bad first stage.
-/

public section

namespace Cslib.Probability.PMF

open scoped ENNReal

variable {α β : Type*}

/-- A continuation reaches `event` with probability at most that of a bad first stage plus
`error`, when every supported good first-stage outcome leads to `event` with probability at most
`error`. -/
theorem toOuterMeasure_bind_le_add (p : PMF α) (kernel : α → PMF β) (bad : Set α)
    (event : Set β) (error : ℝ≥0∞)
    (hstep : ∀ a ∈ p.support, a ∉ bad → (kernel a).toOuterMeasure event ≤ error) :
    (p.bind kernel).toOuterMeasure event ≤ p.toOuterMeasure bad + error := by
  simpa only [compl_compl] using toOuterMeasure_bind_failure_le p kernel badᶜ event error hstep

/-- Compare two randomized continuations after the same first stage. On supported outcomes
outside `bad`, pay the pointwise slack `δ`; outside that guarantee, pay the mass of `bad`. -/
theorem toOuterMeasure_bind_le_add_of_le {γ : Type*} (μ : PMF α) (f : α → PMF β) (g : α → PMF γ)
    (a : Set β) (b : Set γ) (bad : Set α) (δ : ℝ≥0∞)
    (h : ∀ x ∈ μ.support, x ∉ bad → (f x).toOuterMeasure a ≤ (g x).toOuterMeasure b + δ) :
    (μ.bind f).toOuterMeasure a ≤ (μ.bind g).toOuterMeasure b + δ + μ.toOuterMeasure bad := by
  classical
  simp only [PMF.toOuterMeasure_bind_apply]
  calc _ ≤ ∑' x, μ x * ((g x).toOuterMeasure b + δ + if x ∈ bad then 1 else 0) := by
          apply tsum_mul_mono_support
          intro x hx
          by_cases hb : x ∈ bad
          · simp only [hb, ↓reduceIte]
            exact (toOuterMeasure_le_one _ _).trans le_add_self
          · simpa [hb] using h x hx hb
       _ = _ := by
          simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, μ.tsum_coe, one_mul,
            PMF.toOuterMeasure_apply, Set.indicator_apply, mul_ite, mul_one, mul_zero]

end Cslib.Probability.PMF
