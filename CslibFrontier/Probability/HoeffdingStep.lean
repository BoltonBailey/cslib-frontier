/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import CslibFrontier.Probability.PMF.ToMeasure
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.Ring

/-!
# Hoeffding's centered moment-generating function bound on `PMF`s

If a real score `g : α → ℝ` lies in `[a, b]` on the support of a discrete distribution `q : PMF α`,
its centered exponential moment at any `t : ℝ` is at most `exp (t² (b - a)² / 8)`. Equip `α`
with the discrete measurable space `⊤` so the support bound holds almost everywhere for
`q.toMeasure`. This gives the hypotheses of Mathlib's
`ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc` without
requiring `[Fintype α]` or a caller-supplied `[MeasurableSpace α]`.

## Main results

* `Cslib.Probability.PMF.tsum_mul_exp_sub_mean_le`: Hoeffding's centered moment-generating function
  bound on arbitrary `PMF`s, written with `tsum` and `ENNReal.ofReal`.
* `Cslib.Probability.PMF.sum_mul_exp_sub_mean_le`: finite-type specialization written with ordinary
  `Finset` sums in `ℝ`.
* `Cslib.Probability.PMF.log_sum_mul_exp_le`: uncentered finite log-MGF form of Hoeffding's lemma.

## References

* [W. Hoeffding, *Probability inequalities for sums of bounded random
  variables*][Hoeffding1963]
-/

public section

namespace Cslib.Probability.PMF

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

variable {α : Type*}

/-- **Hoeffding's lemma** for a discrete `PMF`: if `g` takes values in `[a, b]` on `q.support`,
its centered exponential moment at `t` is at most `exp (t² (b - a)² / 8)`. -/
theorem tsum_mul_exp_sub_mean_le (q : PMF α) (g : α → ℝ) {a b : ℝ}
    (hg : ∀ x ∈ q.support, g x ∈ Set.Icc a b) (t : ℝ) :
    ∑' x, q x * ENNReal.ofReal (Real.exp (t * (g x - ∑' y, (q y).toReal * g y))) ≤
      ENNReal.ofReal (Real.exp (t ^ 2 * (b - a) ^ 2 / 8)) := by
  let _ : MeasurableSpace α := ⊤
  have hbound := (ae_mem_support q).mono hg
  have hgint : Integrable g q.toMeasure :=
    Integrable.of_mem_Icc a b measurable_from_top.aemeasurable hbound
  have hsub := hasSubgaussianMGF_of_mem_Icc (μ := q.toMeasure) measurable_from_top.aemeasurable
    hbound
  rw [← integral_toMeasure_eq_tsum q hgint, ← q.lintegral_toMeasure measurable_from_top,
    ← ofReal_integral_eq_lintegral_ofReal (hsub.integrable_exp_mul t)
      (ae_of_all _ fun x => (Real.exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal ((hsub.mgf_le t).trans_eq (congrArg Real.exp ?_))
  simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_ofNat,
    div_pow, sq_abs]
  ring

/-- Finite-type specialization of `tsum_mul_exp_sub_mean_le`, written with ordinary `Finset`
sums. -/
theorem sum_mul_exp_sub_mean_le [Fintype α] (q : PMF α) (g : α → ℝ) {a b : ℝ}
    (hg : ∀ x ∈ q.support, g x ∈ Set.Icc a b) (t : ℝ) :
    ∑ x, (q x).toReal * Real.exp (t * (g x - ∑ y, (q y).toReal * g y)) ≤
      Real.exp (t ^ 2 * (b - a) ^ 2 / 8) := by
  let _ : MeasurableSpace α := ⊤
  rw [← ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, ← integral_toMeasure_fintype q,
    ofReal_integral_eq_lintegral_ofReal (integrable_toMeasure_of_finite q _)
      (ae_of_all _ fun _ => (Real.exp_pos _).le),
    q.lintegral_toMeasure measurable_from_top]
  simpa only [tsum_fintype] using tsum_mul_exp_sub_mean_le q g hg t

/-- Uncentered finite log-MGF form of Hoeffding's lemma: if `g` takes values in `[a, b]` on
`q.support`, then `log (∑ x, (q x).toReal * exp (t * g x))` is at most
`t * ∑ x, (q x).toReal * g x + t ^ 2 * (b - a) ^ 2 / 8`. -/
theorem log_sum_mul_exp_le [Fintype α] (q : PMF α) (g : α → ℝ) {a b : ℝ}
    (hg : ∀ x ∈ q.support, g x ∈ Set.Icc a b) (t : ℝ) :
    Real.log (∑ x, (q x).toReal * Real.exp (t * g x)) ≤
      t * (∑ x, (q x).toReal * g x) + t ^ 2 * (b - a) ^ 2 / 8 := by
  set μ : ℝ := ∑ y, (q y).toReal * g y
  have hmul := mul_le_mul_of_nonneg_left (sum_mul_exp_sub_mean_le q g hg t)
    (Real.exp_pos (t * μ)).le
  have hlhs : Real.exp (t * μ) * ∑ x, (q x).toReal * Real.exp (t * (g x - μ)) =
      ∑ x, (q x).toReal * Real.exp (t * g x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_left_comm, ← Real.exp_add, show t * μ + t * (g x - μ) = t * g x by ring]
  rw [hlhs, ← Real.exp_add] at hmul
  have hpos : 0 < ∑ x, (q x).toReal * Real.exp (t * g x) :=
    let ⟨x, hx⟩ := q.support_nonempty
    Finset.sum_pos' (fun _ _ => mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
      ⟨x, Finset.mem_univ _, mul_pos (ENNReal.toReal_pos hx (q.apply_ne_top x)) (Real.exp_pos _)⟩
  exact (Real.log_le_iff_le_exp hpos).mpr hmul

end Cslib.Probability.PMF
