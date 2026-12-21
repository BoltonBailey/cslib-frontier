/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.PMF
public import Mathlib.Analysis.Complex.Exponential
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.ToReal

/-!
# Independent one-sided trial repetition on `PMF`

Models up to `R` independent draws from a discrete distribution `μ : PMF α`, stopping at the first
outcome satisfying a Boolean success test `ok : α → Bool`
(`Cslib.Probability.PMF.repeatUntil`). All `R` trials fail with exact probability `(1 - p) ^ R`
(`Cslib.Probability.PMF.repeatUntil_false`, `Cslib.Probability.PMF.repeatUntil_false_toReal`),
which yields the standard `e ^ (-c)` one-sided amplification bound whenever `c ≤ R * p`
(`Cslib.Probability.PMF.repeatUntil_false_le_exp`).

## Main definitions

* `Cslib.Probability.PMF.repeatUntil`: the output law of up to `R` independent draws from `μ`,
  stopping at the first outcome satisfying `ok`.

## Main results

* `Cslib.Probability.PMF.repeatUntil_false`: exact `ℝ≥0∞` failure probability
  `(μ.toOuterMeasure {a | ok a = true}ᶜ) ^ R`.
* `Cslib.Probability.PMF.repeatUntil_false_toReal`: exact real-valued failure probability
  `(1 - p) ^ R`.
* `Cslib.Probability.PMF.repeatUntil_false_le_exp`: one-sided exponential amplification bound
  `exp (-c)` from `p ≤ (μ.toOuterMeasure {a | ok a = true}).toReal` and `c ≤ R * p`.
-/

public section

namespace Cslib.Probability.PMF

/-- The output of up to `R` independent draws from `μ`, stopping at the first outcome satisfying
`ok`: `true` if some trial succeeded, `false` if all `R` failed. -/
@[expose] noncomputable def repeatUntil {α : Type*} (μ : PMF α) (ok : α → Bool) : ℕ → PMF Bool
  | 0 => PMF.pure false
  | R + 1 => μ.bind fun a => if ok a then PMF.pure true else repeatUntil μ ok R

/-- Zero trials always fail (`false`). -/
@[simp, scoped grind =]
theorem repeatUntil_zero {α : Type*} (μ : PMF α) (ok : α → Bool) :
    repeatUntil μ ok 0 = PMF.pure false := rfl

/-- Unfolding one step of `repeatUntil`: draw from `μ`, stop with `true` on success, or recurse
on the remaining `R` trials. -/
@[simp, scoped grind =]
theorem repeatUntil_succ {α : Type*} (μ : PMF α) (ok : α → Bool) (R : ℕ) :
    repeatUntil μ ok (R + 1) =
      μ.bind fun a => if ok a then PMF.pure true else repeatUntil μ ok R := rfl

/-- **All `R` independent trials fail** with probability
`(μ.toOuterMeasure {a | ok a = true}ᶜ) ^ R` in `ℝ≥0∞`. -/
theorem repeatUntil_false {α : Type*} (μ : PMF α) (ok : α → Bool) (R : ℕ) :
    repeatUntil μ ok R false = (μ.toOuterMeasure {a | ok a = true}ᶜ) ^ R := by
  induction R with
  | zero => grind [PMF.pure_apply_self]
  | succ R ih =>
    rw [repeatUntil_succ, PMF.bind_apply, pow_succ', ← ih, PMF.toOuterMeasure_apply,
      ← ENNReal.tsum_mul_right]
    refine tsum_congr fun a => ?_
    by_cases ha : ok a = true <;> simp [ha]

/-- **All `R` independent trials fail** with probability `(1 - p) ^ R`, where
`p = (μ.toOuterMeasure {a | ok a = true}).toReal` is the single-trial success probability. -/
theorem repeatUntil_false_toReal {α : Type*} (μ : PMF α) (ok : α → Bool) (R : ℕ) :
    (repeatUntil μ ok R false).toReal =
      (1 - (μ.toOuterMeasure {a | ok a = true}).toReal) ^ R := by
  rw [repeatUntil_false, ENNReal.toReal_pow, toOuterMeasure_toReal_compl]

/-- **One-sided amplification**: if a single trial from `μ` satisfies `ok` with probability at
least `p`, and `c ≤ R * p`, then `R` independent trials all fail with probability at most
`exp (-c)`. -/
theorem repeatUntil_false_le_exp {α : Type*} {μ : PMF α} {ok : α → Bool} {p c : ℝ} {R : ℕ}
    (hp : p ≤ (μ.toOuterMeasure {a | ok a = true}).toReal) (hR : c ≤ R * p) :
    (repeatUntil μ ok R false).toReal ≤ Real.exp (-c) := by
  rw [repeatUntil_false_toReal]
  exact Real.one_sub_pow_le_exp (toOuterMeasure_toReal_le_one _ _)
    (hR.trans (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg R)))

end Cslib.Probability.PMF
