/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.States
public import CslibFrontier.Init
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Rat.Floor
import CslibFrontier.Foundations.Data.Rat.ClearDenom
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential-Moment Induction, Rational Trial Replay, and Complexity Arithmetic

This module develops the recursive trial moment analysis and concrete complexity arithmetic from
Sections 5 and 7 of [OpenAI2026StronglyPolynomialLP]: trial constants (`Moment.sigma`,
`Moment.tau`, `Moment.eta`, `Moment.scale`, `Moment.probes`), local multiplicative-weight updates
and exponential estimates (`Moment.allocationGain`, `Moment.localWeight`,
`Moment.local_exponential_estimate`), denominator and magnitude tracking for local rational updates
(`Moment.local_update_den_dvd`, `Moment.local_run_den_dvd`, `Moment.local_run_weight_bounds`),
score rounding and deep cumulative weights (`Moment.roundedScore`, `Moment.rationalScore`,
`Moment.deepWeight`), grouped moment bounds (`Moment.local_rounded_moment`,
`Moment.deep_rounded_moment`), recursive trial transcripts and their exponential moment
(`Moment.Trial`, `Moment.Trial.score`, `Moment.Trial.Admissible`, `Moment.Trial.moment`),
polynomial height and multiplier bit-length bounds (`Moment.Trial.height`,
`Moment.Trial.score_le_height`, `Moment.Trial.multiplier_size_le`), rational market replay
(`Moment.etaQ`, `Moment.gainQ`, `Moment.localWeightQ`, `Moment.deepWeightQ`,
`Moment.Trial.node_admissible_of_rational_market`), concrete tree-size, price-magnitude, and
fixed-share denominator bounds (`Complexity`), and recursive query-count and probe-log arithmetic
(`TrialExecution`).

## Main definitions

Inside `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame`:

* `Moment.sigma`, `Moment.tau`, `Moment.eta`, `Moment.scale`, `Moment.probes`, `Moment.sigmaQ`,
  `Moment.scaleQ`, `Moment.etaQ`:
  real and rational trial thresholds, learning rates, rounding scale, and probe count.
* `Moment.allocationGain`, `Moment.localWeight`, `Moment.roundedScore`, `Moment.rationalScore`,
  `Moment.deepWeight`:
  market allocation gains, multiplicative local weights, thresholded integer scores, and
  cumulative deeper-expert weights.
* `Moment.Trial`, `Moment.Trial.score`, `Moment.Trial.Admissible`, `Moment.Trial.height`:
  finite recursive trial transcripts, rational score replay, adaptive admissibility, and tree
  depth.
* `Moment.gainQ`, `Moment.localWeightQ`, `Moment.deepWeightQ`, `Moment.localPartQ`,
  `Moment.deepPartQ`:
  exact rational counterparts of market gains and expert weights.
* `Complexity.nodeCount`, `Complexity.calls`, `Complexity.priceMax`, `Complexity.shareDen`:
  recursive call-count, ancestral baseline-magnitude, and fixed-share denominator recurrences.
* `TrialExecution.probeLogBound`:
  recursive probe-record count bound across trial layers.

## Main results

* `Moment.trialBranch_of_large`, `Moment.trialBranch_deeper`, `Moment.trialBranch_local`:
  tail-absorption inequalities for both local and deeper branches of the recursive trial.
* `Moment.local_exponential_estimate`, `Moment.roundedScore_moment`,
  `Moment.cumulative_deep_moment`:
  multiplicative-weight, rounding, and cumulative deep-weight exponential moment inequalities.
* `Moment.Trial.moment`, `Moment.Trial.node_admissible_of_allocation`,
  `Moment.Trial.node_admissible_of_rational_market`:
  Section 5 equation (5.4) exponential moment bound for adaptive trial transcripts and rational
  market admissibility bridges.
* `Moment.Trial.score_le_height`, `Moment.Trial.multiplier_size_le`:
  polynomial score and multiplier bit-length bounds at logarithmic trial depth.
* `Complexity.trial_nodes_le`, `Complexity.trial_calls_polynomial`,
  `Complexity.price_numerator_size`, `Complexity.fixed_share_den_dvd`, `Complexity.shareDen_size`:
  polynomial bounds on trial calls, price numerator bit lengths, and fixed-share denominators.
* `TrialExecution.queryRec_le`, `TrialExecution.probeBranchPow_le`,
  `TrialExecution.probeLogBound_polynomial`:
  fixed-degree polynomial bounds on recursive query counts and probe-log records.

## References

* [OpenAI, *Strongly polynomial linear programming*][OpenAI2026StronglyPolynomialLP],
  Sections 5 and 7 (equation (5.4) and Section 7)
* Adapted from `openai/math` at revision `d8a83e95f2784780115951f4e26343f0de305676`,
  modules `OAI.Optimization.LinearProgramming.PriceGame.{MomentConstants,MomentLocal}`,
  `OAI.Optimization.LinearProgramming.PriceGame.{MomentLocalCost,MomentThreshold,MomentGroups}`,
  `OAI.Optimization.LinearProgramming.PriceGame.{MomentTrial,Moment,MomentScoreBound}`,
  `OAI.Optimization.LinearProgramming.PriceGame.{MomentRational,Complexity}`, and
  `OAI.Optimization.LinearProgramming.PriceGame.TrialQueryArithmetic`
-/

public section

namespace Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame

universe u

namespace Moment

open Finset

/-! ## Trial constants and tail-absorption estimates -/

/-- The threshold used to round an expert's mean gain or child score. -/
@[expose] noncomputable def sigma : ℝ := 1 / 2 ^ 272

/-- Per-trial exponential-moment growth exponent `sigma / 8`. -/
@[expose] noncomputable def tau : ℝ := sigma / 8

/-- Multiplicative-weight learning rate `sigma / 8` for local probes. -/
@[expose] noncomputable def eta : ℝ := sigma / 8

/-- Rounding scale factor `2 / sigma` applied above the half-threshold. -/
@[expose] noncomputable def scale : ℝ := 2 / sigma

/-- Fixed odd probe count `2 ^ 600 + 1` per internal trial node. -/
@[expose] def probes : ℕ := 2 ^ 600 + 1

/-- The rounding threshold `sigma` is strictly positive. -/
theorem sigma_pos : 0 < sigma := by norm_num [sigma]

/-- The moment growth exponent `tau` is strictly positive. -/
theorem tau_pos : 0 < tau := div_pos sigma_pos (by norm_num)

/-- The local learning rate `eta` is strictly positive. -/
theorem eta_pos : 0 < eta := tau_pos

/-- The rounding scale factor `scale` is strictly positive. -/
theorem scale_pos : 0 < scale := div_pos (by norm_num) sigma_pos

/-- The probe count `probes` is strictly positive. -/
theorem probes_pos : 0 < probes := by
  rw [probes]
  exact Nat.add_pos_right (2 ^ 600) Nat.one_pos

/-- The probe count `probes = 2 ^ 600 + 1` is odd. -/
theorem probes_odd : Odd probes := by
  refine ⟨2 ^ 599, ?_⟩
  change 2 ^ 600 + 1 = 2 * 2 ^ 599 + 1
  rw [show 600 = 599 + 1 from rfl, pow_succ, Nat.mul_comm (2 ^ 599) 2]

private theorem pow272 : (2 : ℝ) ^ 272 = 2 ^ 136 * 2 ^ 136 := pow_add 2 136 136
private theorem pow325 : (2 : ℝ) ^ 325 = 2 ^ 162 * 2 ^ 163 := pow_add 2 162 163
private theorem pow277 : (2 : ℝ) ^ (277 : ℝ) = (2 : ℝ) ^ 138 * 2 ^ 139 :=
  (Real.rpow_natCast _ 277).trans (pow_add 2 138 139)

/-- Exact algebraic match between `sigma` and the Section 5 trial-constant expression. -/
theorem sigma_eq_trial_constants :
    sigma = (1 / 16 : ℝ) / (32 * (8 * (1 / 16 : ℝ) ^ (-(64 + 1) : ℤ))) := by
  norm_num [sigma, pow272]

/-- At either exponent used in the trial, the tail paid for rounding is absorbed by
the exponential moment at the parent. -/
theorem trialBranch_of_large {K : ℝ} (hK : 2 ^ 325 ≤ K) :
    scale ≤ K ∧ 1 + 2 * (2 : ℝ) ^ (-K * sigma / 4) ≤ 2 ^ tau := by
  constructor
  · exact le_trans (by norm_num [scale, sigma, pow325, pow272]) hK
  have hprod : (2 : ℝ) ^ 325 * sigma / 4 ≤ K * sigma / 4 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hK sigma_pos.le) (by norm_num)
  have hexp : -K * sigma / 4 ≤ -(277 : ℝ) := by
    have hsmall : (277 : ℝ) ≤ 2 ^ 325 * sigma / 4 := by
      norm_num [sigma, pow325, pow272]
    rw [neg_mul, neg_div]
    exact neg_le_neg (hsmall.trans hprod)
  have hrpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
  have htail : 2 * (2 : ℝ) ^ (-(277 : ℝ)) = tau / 2 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), pow277]
    norm_num [tau, sigma, pow272]
  have hlog : (1 / 2 : ℝ) ≤ Real.log 2 :=
    le_trans (by norm_num) (Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2))
  have hlogmul := mul_le_mul_of_nonneg_right hlog tau_pos.le
  calc
    1 + 2 * (2 : ℝ) ^ (-K * sigma / 4)
        ≤ 1 + 2 * (2 : ℝ) ^ (-(277 : ℝ)) := by linarith only [hrpow]
    _ = 1 + tau / 2 := by rw [htail]
    _ ≤ Real.log 2 * tau + 1 := by linarith only [hlogmul]
    _ ≤ Real.exp (Real.log 2 * tau) := Real.add_one_le_exp _
    _ = 2 ^ tau := (Real.rpow_def_of_pos (by norm_num) _).symm

private theorem probes_coe : (probes : ℝ) = (2 : ℝ) ^ 200 * 2 ^ 200 * 2 ^ 200 + 1 := by
  simp only [probes, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  rw [show 600 = (200 + 200) + 200 from rfl, pow_add, pow_add]

/-- Tail-absorption bound specialized to the deeper-expert exponent `2 * probes`. -/
theorem trialBranch_deeper :
    scale ≤ 2 * probes ∧
      1 + 2 * (2 : ℝ) ^ (-(2 * probes : ℝ) * sigma / 4) ≤ 2 ^ tau := by
  apply trialBranch_of_large
  rw [probes_coe]
  norm_num [pow325]

/-- Tail-absorption bound specialized to the local-probe exponent `eta * probes / log 2`. -/
theorem trialBranch_local :
    scale ≤ eta * probes / Real.log 2 ∧
      1 + 2 * (2 : ℝ) ^ (-(eta * probes / Real.log 2) * sigma / 4) ≤ 2 ^ tau := by
  apply trialBranch_of_large
  apply (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).2
  have hlog : Real.log 2 ≤ 1 :=
    (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by norm_num)
  calc
    (2 : ℝ) ^ 325 * Real.log 2 ≤ 2 ^ 325 * 1 :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ ≤ eta * probes := by
      rw [probes_coe]
      norm_num [eta, sigma, pow325, pow272]

/-! ## Local allocation gains and multiplicative-weight exponential estimate -/

/-- Gain on allocated coordinates. Mass on the outside option contributes zero. -/
@[expose] def allocationGain {E I : Type*} [Fintype I] (f : E → I → ℝ)
    (u : E → ℝ) (z : I → ℝ) (e : E) : ℝ := ∑ i, f e i * u e * z i

/-- A nonnegative sub-probability allocation with unit-magnitude signs and labels has gain in
`[-1, 1]`. -/
theorem allocationGain_abs_le_one {E I : Type*} [Fintype I] {f : E → I → ℝ}
    {u : E → ℝ} {z : I → ℝ} (e : E) (hf : ∀ i, 0 ≤ f e i) (hu : |u e| = 1)
    (hz : ∀ i, |z i| = 1) (hmass : ∑ i, f e i ≤ 1) :
    |allocationGain f u z e| ≤ 1 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa [abs_mul, abs_of_nonneg (hf _), hu, hz] using hmass

/-- Coordinatewise signed market balance implies zero weight-averaged allocation gain for any
label vector `z`. -/
theorem allocationGain_balanced {E I : Type*} [Fintype E] [Fintype I]
    (L : E → ℝ) (f : E → I → ℝ) (u : E → ℝ) (z : I → ℝ)
    (hbal : ∀ i, ∑ e, L e * u e * f e i = 0) :
    ∑ e, L e * allocationGain f u z e = 0 := by
  simp only [allocationGain, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  calc
    ∑ e, L e * (f e i * u e * z i) = (∑ e, L e * u e * f e i) * z i := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = 0 := by rw [hbal i, zero_mul]

/-- Weight immediately before probe `r`, numbering probes from zero. -/
@[expose] def localWeight {E : Type*} (η : ℝ) (initial : E → ℝ) (gain : ℕ → E → ℝ)
    (r : ℕ) (e : E) : ℝ := initial e * ∏ t ∈ Finset.range r, (1 + η * gain t e)

/-- Before any probes, `localWeight` equals the initial weight. -/
@[simp, scoped grind =]
theorem localWeight_zero {E : Type*} (η : ℝ) (initial : E → ℝ)
    (gain : ℕ → E → ℝ) (e : E) : localWeight η initial gain 0 e = initial e := by
  simp [localWeight]

/-- One multiplicative local-weight update multiplies by `1 + η * gain r e`. -/
@[simp, scoped grind =]
theorem localWeight_succ {E : Type*} (η : ℝ) (initial : E → ℝ)
    (gain : ℕ → E → ℝ) (r : ℕ) (e : E) :
    localWeight η initial gain (r + 1) e =
      localWeight η initial gain r e * (1 + η * gain r e) := by
  simp [localWeight, Finset.prod_range_succ, mul_assoc]

/-- Balanced probe gains preserve the total local weight across all `r` steps. -/
theorem localWeight_sum_eq {E : Type*} [Fintype E] (η : ℝ) (initial : E → ℝ)
    (gain : ℕ → E → ℝ) (r : ℕ)
    (hbal : ∀ t < r, ∑ e, localWeight η initial gain t e * gain t e = 0) :
    ∑ e, localWeight η initial gain r e = ∑ e, initial e := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hprev := ih fun t ht => hbal t (Nat.lt_trans ht (Nat.lt_succ_self _))
    calc
      ∑ e, localWeight η initial gain (r + 1) e =
          ∑ e, (localWeight η initial gain r e +
            η * (localWeight η initial gain r e * gain r e)) :=
        Finset.sum_congr rfl fun _ _ => by
          rw [localWeight_succ]
          ring
      _ = ∑ e, initial e := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hbal r (Nat.lt_succ_self r), hprev]
        ring

/-- The lower Taylor estimate for the logarithm on the half-unit interval. -/
theorem sub_sq_le_log_one_add (x : ℝ) (hx : |x| ≤ 1 / 2) :
    x - x ^ 2 ≤ Real.log (1 + x) := by
  have hnorm : ‖(x : ℂ)‖ = |x| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hpos : 0 < 1 + x := by linarith [(abs_le.mp hx).1]
  have hlt : ‖(x : ℂ)‖ < 1 := by
    rw [hnorm]
    linarith
  have h := Complex.norm_log_one_add_sub_self_le (z := (x : ℂ)) hlt
  have hre : (1 + (x : ℂ)) = ((1 + x : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hre, ← Complex.ofReal_log hpos.le, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, hnorm] at h
  have hden : 0 < 1 - |x| := by linarith
  have hinv : (1 - |x|)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ hden]
    linarith
  have hsq := mul_le_mul_of_nonneg_left hinv (sq_nonneg |x|)
  rw [sq_abs] at hsq h
  linarith [neg_le_abs (Real.log (1 + x) - x)]

/-- Exponential lower bound on one multiplicative weight update factor `1 + η * g`. -/
theorem exp_gain_sub_sq_le_update {η g : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1 / 2)
    (hg : |g| ≤ 1) : Real.exp (η * g - η ^ 2) ≤ 1 + η * g := by
  have habs : |η * g| ≤ η := by
    rw [abs_mul, abs_of_nonneg hη]
    simpa using mul_le_mul_of_nonneg_left hg hη
  have hsq : (η * g) ^ 2 ≤ η ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (η * g)) habs 2
  have hlog := sub_sq_le_log_one_add _ (habs.trans hη')
  have hpos : 0 < 1 + η * g := by linarith [(abs_le.mp (habs.trans hη')).1]
  exact (Real.exp_le_exp.mpr (by linarith : η * g - η ^ 2 ≤ Real.log (1 + η * g))).trans_eq
    (Real.exp_log hpos)

/-- Exponential moment bound for cumulative balanced local probe gains. -/
theorem local_exponential_estimate {E : Type*} [Fintype E]
    (η : ℝ) (initial : E → ℝ) (gain : ℕ → E → ℝ) (r : ℕ)
    (hinit : ∀ e, 0 ≤ initial e) (hη : 0 ≤ η) (hη' : η ≤ 1 / 2)
    (hg : ∀ t < r, ∀ e, |gain t e| ≤ 1)
    (hbal : ∀ t < r, ∑ e, localWeight η initial gain t e * gain t e = 0) :
    (∑ e, initial e * Real.exp (η * ∑ t ∈ Finset.range r, gain t e)) ≤
      Real.exp (η ^ 2 * r) * ∑ e, initial e := by
  have hpoint (e : E) :
      Real.exp (η * ∑ t ∈ Finset.range r, gain t e - η ^ 2 * r) ≤
        ∏ t ∈ Finset.range r, (1 + η * gain t e) := by
    calc
      _ = ∏ t ∈ Finset.range r, Real.exp (η * gain t e - η ^ 2) := by
        rw [← Real.exp_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
        simp [mul_comm]
      _ ≤ _ := Finset.prod_le_prod₀ (fun t _ => (Real.exp_pos _).le)
        (fun t ht => exp_gain_sub_sq_le_update hη hη' (hg t (Finset.mem_range.mp ht) e))
  rw [← localWeight_sum_eq η initial gain r hbal, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  have hs :
      Real.exp (η * ∑ t ∈ Finset.range r, gain t e) =
        Real.exp (η ^ 2 * r) * Real.exp (η * ∑ t ∈ Finset.range r, gain t e - η ^ 2 * r) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hs, localWeight, mul_left_comm (initial e)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hpoint e) (hinit e))
    (Real.exp_pos _).le

/-! ## Denominator and magnitude bounds for local rational updates -/

/-- When flows use units of `1/Q`, one multiplicative local update only introduces
the fixed denominator of the learning rate. -/
theorem local_update_den_dvd {I : Type*} [Fintype I] (wt η : ℚ) (f : I → ℚ)
    (signed : I → ℤ) (Q : ℕ) (hw : wt.den ∣ Q)
    (hf : ∀ i, (wt * f i).den ∣ Q) :
    (wt * (1 + η * ∑ i, f i * (signed i : ℚ))).den ∣ Q * η.den := by
  have hg : (∑ i, (wt * f i) * (signed i : ℚ)).den ∣ Q := by
    apply Cslib.ForMathlib.Rat.sum_den_dvd
    intro i _
    apply (Rat.mul_den_dvd _ _).trans
    simpa using hf i
  have eqn : wt * (1 + η * ∑ i, f i * (signed i : ℚ)) =
      wt + η * ∑ i, (wt * f i) * (signed i : ℚ) := by
    simp only [mul_add, mul_one, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [eqn]
  refine (Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd ?_ ?_)
  · exact hw.trans (Nat.dvd_mul_right _ _)
  · apply (Rat.mul_den_dvd _ _).trans
    rw [Nat.mul_comm Q]
    exact Nat.mul_dvd_mul_left _ hg

/-- Denominators through an entire node's sequence of probes. -/
theorem local_run_den_dvd {E I : Type*} [Fintype I] (Q : ℕ) (η : ℚ)
    (weight : ℕ → E → ℚ) (f : ℕ → E → I → ℚ) (signed : ℕ → E → I → ℤ) (r : ℕ)
    (hinit : ∀ e, (weight 0 e).den ∣ Q)
    (hstep : ∀ t < r, ∀ e, weight (t + 1) e = weight t e *
      (1 + η * ∑ i, f t e i * (signed t e i : ℚ)))
    (hflow : ∀ t < r, ∀ e i, (weight t e * f t e i).den ∣ Q * η.den ^ t) :
    ∀ e, (weight r e).den ∣ Q * η.den ^ r := by
  induction r with
  | zero => simpa using hinit
  | succ r ih =>
    intro e
    have ht := ih (fun t h => hstep t (Nat.lt_succ_of_lt h))
      (fun t h => hflow t (Nat.lt_succ_of_lt h))
    rw [hstep r (Nat.lt_succ_self _) e, pow_succ, ← Nat.mul_assoc]
    exact local_update_den_dvd _ _ _ _ _ (ht e) (hflow r (Nat.lt_succ_self _) e)

/-- A positive incoming local weight remains positive, and at most doubles in a probe. -/
theorem local_run_weight_bounds (η : ℚ) (w g : ℕ → ℚ) (r : ℕ)
    (hη : 0 ≤ η) (hsmall : η ≤ 1 / 2) (hw : 0 < w 0)
    (hstep : ∀ t < r, w (t + 1) = w t * (1 + η * g t))
    (hg : ∀ t < r, |g t| ≤ 1) :
    0 < w r ∧ w r ≤ (2 : ℚ) ^ r * w 0 := by
  induction r with
  | zero => simpa using hw
  | succ r ih =>
    have hprev := ih (fun t ht => hstep t (Nat.lt_succ_of_lt ht))
      (fun t ht => hg t (Nat.lt_succ_of_lt ht))
    have hb := abs_le.mp (hg r (Nat.lt_succ_self r))
    have hlo := mul_le_mul_of_nonneg_left hb.1 hη
    have hhi := mul_le_mul_of_nonneg_left hb.2 hη
    have hp : 0 < 1 + η * g r := by linarith
    have hup : 1 + η * g r ≤ 2 := by linarith
    rw [hstep r (Nat.lt_succ_self _)]
    refine ⟨mul_pos hprev.1 hp, ?_⟩
    calc
      _ ≤ ((2 : ℚ) ^ r * w 0) * 2 := mul_le_mul hprev.2 hup hp.le (by positivity)
      _ = 2 ^ (r + 1) * w 0 := by ring

/-- Bounding the magnitude and giving a common denominator bounds the reduced numerator. -/
theorem rat_num_abs_le_of_den_dvd (q : ℚ) (B Q : ℕ) (hQ : 0 < Q)
    (hb : |q| ≤ (B : ℚ)) (hd : q.den ∣ Q) : q.num.natAbs ≤ B * Q := by
  have hdq : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
  have hnum : (q.num : ℚ) = q * q.den := (div_eq_iff hdq).mp q.num_div_den
  have hsize : (q.den : ℚ) ≤ (Q : ℚ) := by exact_mod_cast Nat.le_of_dvd hQ hd
  have habs : (q.num.natAbs : ℚ) = |q| * q.den := by
    rw [Nat.cast_natAbs, Int.cast_abs, hnum, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg q.den : (0 : ℚ) ≤ q.den)]
  have hbound : (q.num.natAbs : ℚ) ≤ (B : ℚ) * (Q : ℚ) := by
    rw [habs]
    exact mul_le_mul hb hsize (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact_mod_cast hbound

/-! ## Score thresholding, rounding, and cumulative deep weights -/

/-- Return the rounded score for an expert with mean `H`. -/
@[expose] noncomputable def roundedScore (C σ H : ℝ) : ℕ := ⌈C * max 0 (H - σ / 2)⌉₊

/-- On implementation data the score is computed entirely by rational arithmetic. -/
@[expose] def rationalScore (C σ H : ℚ) : ℕ := ⌈C * max 0 (H - σ / 2)⌉₊

/-- Casting rational parameters to `ℝ` agrees with `rationalScore`. -/
@[simp, scoped grind =]
theorem roundedScore_ratCast (C σ H : ℚ) :
    roundedScore C σ H = rationalScore C σ H := by
  unfold roundedScore rationalScore
  rw [← Int.ceil_toNat, ← Int.ceil_toNat]
  norm_cast

/-- Any mean at or below the half-threshold rounds to zero score. -/
theorem roundedScore_eq_zero {C σ H : ℝ} (h : H ≤ σ / 2) : roundedScore C σ H = 0 := by
  simp [roundedScore, max_eq_left (sub_nonpos.mpr h)]

/-- Linear lower bound on the rounded score in terms of the shifted mean `H - σ / 2`. -/
theorem roundedScore_lower {C σ H : ℝ} (hC : 0 ≤ C) :
    C * (H - σ / 2) ≤ roundedScore C σ H :=
  (mul_le_mul_of_nonneg_left (le_max_right _ _) hC).trans (Nat.le_ceil _)

/-- Pointwise exponential upper bound controlling `2 ^ roundedScore C σ H` via `2 ^ (K * H)`. -/
theorem roundedScore_pointwise {C σ K H : ℝ} (hC : 0 ≤ C) (hK : C ≤ K) :
    (2 : ℝ) ^ roundedScore C σ H ≤
      1 + (2 * (2 : ℝ) ^ (-(K * σ / 2))) * (2 : ℝ) ^ (K * H) := by
  by_cases h : H ≤ σ / 2
  · rw [roundedScore_eq_zero h, pow_zero]
    exact le_add_of_nonneg_right (by positivity)
  have hp : 0 ≤ H - σ / 2 := sub_nonneg.mpr (le_of_lt (lt_of_not_ge h))
  have hround : (roundedScore C σ H : ℝ) ≤ 1 + K * (H - σ / 2) := by
    rw [roundedScore, max_eq_right hp]
    apply (Nat.ceil_lt_add_one (mul_nonneg hC hp)).le.trans
    linarith [mul_le_mul_of_nonneg_right hK hp]
  rw [← Real.rpow_natCast]
  refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) hround).trans ?_
  have he : 1 + K * (H - σ / 2) = (1 + -(K * σ / 2)) + K * H := by ring
  rw [he, Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_one]
  linarith

/-- The incoming exponential estimate survives thresholding and rounding. -/
theorem roundedScore_moment {E : Type*} [Fintype E] (w H : E → ℝ) {C σ τ K : ℝ}
    (hw : ∀ e, 0 ≤ w e) (hC : 0 ≤ C) (hσ : 0 ≤ σ) (hK : C ≤ K)
    (hbranch : 1 + 2 * (2 : ℝ) ^ (-K * σ / 4) ≤ (2 : ℝ) ^ τ)
    (havg : (∑ e, w e * (2 : ℝ) ^ (K * H e)) ≤ (2 : ℝ) ^ (K * σ / 8) * ∑ e, w e) :
    (∑ e, w e * (2 : ℝ) ^ roundedScore C σ (H e)) ≤ (2 : ℝ) ^ τ * ∑ e, w e := by
  let a : ℝ := 2 * (2 : ℝ) ^ (-(K * σ / 2))
  have ha : 0 ≤ a := by
    dsimp only [a]
    positivity
  have hcoeff : 1 + a * (2 : ℝ) ^ (K * σ / 8) ≤ (2 : ℝ) ^ τ := by
    apply le_trans _ hbranch
    dsimp only [a]
    rw [mul_assoc, ← Real.rpow_add (by norm_num)]
    gcongr <;> nlinarith [mul_nonneg (hC.trans hK) hσ]
  calc
    (∑ e, w e * (2 : ℝ) ^ roundedScore C σ (H e)) ≤
        ∑ e, (w e + a * (w e * (2 : ℝ) ^ (K * H e))) := by
          apply sum_le_sum
          intro e _
          calc
            _ ≤ w e * (1 + a * (2 : ℝ) ^ (K * H e)) :=
              mul_le_mul_of_nonneg_left (roundedScore_pointwise hC hK) (hw e)
            _ = _ := by ring
    _ = (∑ e, w e) + a * ∑ e, w e * (2 : ℝ) ^ (K * H e) := by
      rw [sum_add_distrib, mul_sum]
    _ ≤ (∑ e, w e) + a * ((2 : ℝ) ^ (K * σ / 8) * ∑ e, w e) := by gcongr
    _ = (1 + a * (2 : ℝ) ^ (K * σ / 8)) * ∑ e, w e := by ring
    _ ≤ (2 : ℝ) ^ τ * ∑ e, w e :=
      mul_le_mul_of_nonneg_right hcoeff (sum_nonneg fun e _ => hw e)

/-- Deeper experts are updated only by the nonnegative integer scores of their children. -/
@[expose] def deepWeight {E : Type*} (initial : E → ℝ) (score : ℕ → E → ℕ)
    (t : ℕ) (e : E) : ℝ :=
  initial e * 2 ^ ∑ j ∈ range t, score j e

/-- Before any child calls, `deepWeight` equals the initial weight. -/
@[simp, scoped grind =]
theorem deepWeight_zero {E : Type*} (w : E → ℝ) (s : ℕ → E → ℕ) (e : E) :
    deepWeight w s 0 e = w e := by simp [deepWeight]

/-- Appending child `t` multiplies `deepWeight` by `2 ^ s t e`. -/
@[simp, scoped grind =]
theorem deepWeight_succ {E : Type*} (w : E → ℝ) (s : ℕ → E → ℕ) (t : ℕ) (e : E) :
    deepWeight w s (t + 1) e = deepWeight w s t e * 2 ^ s t e := by
  simp [deepWeight, sum_range_succ, pow_add, mul_assoc]

/-- Nonnegative initial weights remain nonnegative under `deepWeight`. -/
theorem deepWeight_nonneg {E : Type*} {w : E → ℝ} (s : ℕ → E → ℕ) (t : ℕ) (e : E)
    (hw : 0 ≤ w e) : 0 ≤ deepWeight w s t e := by
  unfold deepWeight
  positivity

/-- Stepwise `2 ^ τ` moment bounds compose to a `2 ^ (r * τ)` cumulative deep-weight bound. -/
theorem cumulative_deep_moment {E : Type*} [Fintype E] (w : E → ℝ) (s : ℕ → E → ℕ)
    (r : ℕ) (τ : ℝ)
    (h : ∀ t < r, (∑ e, deepWeight w s t e * 2 ^ s t e) ≤
      (2 : ℝ) ^ τ * ∑ e, deepWeight w s t e) :
    (∑ e, deepWeight w s r e) ≤ (2 : ℝ) ^ ((r : ℝ) * τ) * ∑ e, w e := by
  induction r with
  | zero => simp
  | succ r ih =>
    calc
      _ = ∑ e, deepWeight w s r e * 2 ^ s r e := by simp only [deepWeight_succ]
      _ ≤ (2 : ℝ) ^ τ * ∑ e, deepWeight w s r e := h _ (Nat.lt_succ_self _)
      _ ≤ (2 : ℝ) ^ τ * ((2 : ℝ) ^ ((r : ℝ) * τ) * ∑ e, w e) :=
        mul_le_mul_of_nonneg_left (ih fun t ht => h t (Nat.lt_succ_of_lt ht)) (by positivity)
      _ = _ := by
        rw [← mul_assoc, ← Real.rpow_add (by norm_num)]
        congr 2
        push_cast
        ring

/-! ## Grouped local and deeper rounded-moment bounds -/

/-- The scores of the local experts after the probe half of one trial. -/
theorem local_rounded_moment {E : Type*} [Fintype E] (w : E → ℝ) (gain : ℕ → E → ℝ)
    (hw : ∀ e, 0 ≤ w e) (hg : ∀ t < probes, ∀ e, |gain t e| ≤ 1)
    (hbal : ∀ t < probes, ∑ e, localWeight eta w gain t e * gain t e = 0) :
    (∑ e, w e * (2 : ℝ) ^ roundedScore scale sigma ((∑ t ∈ range probes, gain t e) / probes)) ≤
      (2 : ℝ) ^ tau * ∑ e, w e := by
  apply roundedScore_moment _ _ hw scale_pos.le sigma_pos.le
    trialBranch_local.1 trialBranch_local.2
  have hbot : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hr : (probes : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr probes_pos.ne'
  have hmean (x : ℝ) :
      (2 : ℝ) ^ ((eta * probes / Real.log 2) * (x / probes)) = Real.exp (eta * x) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    congr 1
    calc
      Real.log 2 * ((eta * (probes : ℝ) / Real.log 2) * (x / probes)) =
          (Real.log 2 / Real.log 2) * ((probes : ℝ) / probes) * (eta * x) := by ring
      _ = eta * x := by rw [div_self hbot, div_self hr, one_mul, one_mul]
  have hscale :
      (2 : ℝ) ^ ((eta * probes / Real.log 2) * sigma / 8) = Real.exp (eta ^ 2 * probes) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    congr 1
    unfold eta
    calc
      Real.log 2 * ((sigma / 8 * (probes : ℝ) / Real.log 2) * sigma / 8) =
          (Real.log 2 / Real.log 2) * ((sigma / 8) ^ 2 * probes) := by ring
      _ = (sigma / 8) ^ 2 * probes := by rw [div_self hbot, one_mul]
  have hhalf : eta ≤ 1 / 2 := by
    have hpow : 1 ≤ (2 : ℝ) ^ 272 := one_le_pow₀ (by norm_num)
    have hsig : sigma ≤ 1 := by
      simpa [sigma] using one_div_le_one_div_of_le zero_lt_one hpow
    dsimp only [eta]
    linarith
  simp only [hmean, hscale]
  exact local_exponential_estimate eta w gain probes hw eta_pos.le hhalf hg hbal

/-- Deeper experts accumulate child scores in both halves of the trial. -/
theorem deep_rounded_moment {E : Type*} [Fintype E] (w : E → ℝ) (s : ℕ → E → ℕ)
    (hw : ∀ e, 0 ≤ w e)
    (hstep : ∀ t < 2 * probes, (∑ e, deepWeight w s t e * 2 ^ s t e) ≤
      (2 : ℝ) ^ tau * ∑ e, deepWeight w s t e) :
    (∑ e, w e * (2 : ℝ) ^ roundedScore scale sigma
      ((∑ t ∈ range (2 * probes), (s t e : ℝ)) / (2 * (probes : ℝ)))) ≤
      (2 : ℝ) ^ tau * ∑ e, w e := by
  apply roundedScore_moment _ _ hw scale_pos.le sigma_pos.le
    trialBranch_deeper.1 trialBranch_deeper.2
  have hn : 2 * (probes : ℝ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr probes_pos.ne')
  have hterm (e : E) :
      (2 : ℝ) ^ ((2 * (probes : ℝ)) * ((∑ t ∈ range (2 * probes), (s t e : ℝ)) /
        (2 * (probes : ℝ)))) = (2 : ℝ) ^ ∑ t ∈ range (2 * probes), s t e := by
    rw [mul_comm (2 * (probes : ℝ)) _, div_mul_cancel₀ _ hn, ← Real.rpow_natCast]
    push_cast
    rfl
  have hrhs : (2 * (probes : ℝ)) * sigma / 8 = ((2 * probes : ℕ) : ℝ) * tau := by
    push_cast
    unfold tau
    ring
  simp only [hterm, hrhs]
  exact cumulative_deep_moment w s (2 * probes) tau hstep

/-! ## Finite recursive score transcripts and grouped moment induction -/

/-- Zero-extended lookup of a finite probe sequence `Fin n → α` at a natural index `t`. -/
@[expose] def probeAt {n : ℕ} {α : Type*} [Zero α] (f : Fin n → α) (t : ℕ) : α :=
  if h : t < n then f ⟨t, h⟩ else 0

/-- Looking up `probeAt f` at an in-range index `t : Fin n` returns `f t`. -/
@[simp, scoped grind =]
theorem probeAt_fin {n : ℕ} {α : Type*} [Zero α] (f : Fin n → α) (t : Fin n) :
    probeAt f t.val = f t := by simp [probeAt, t.isLt]

/-- Restrict real expert weights `w` to the experts selected by `mask`. -/
@[expose] def localPart {E : Type*} (mask : E → Bool) (w : E → ℝ) (e : E) : ℝ :=
  if mask e then w e else 0

/-- Restrict real expert weights `w` to the experts outside `mask`. -/
@[expose] def deepPart {E : Type*} (mask : E → Bool) (w : E → ℝ) (e : E) : ℝ :=
  if mask e then 0 else w e

/-- Experts here may be identified by any finite label type, including distinct
identifiers for experts with identical raw values. -/
inductive Trial (E : Type u) (r : ℕ) : Type u
  /-- Terminal trial leaf contributing zero score to every expert. -/
  | leaf
  /-- Internal trial node partitioning experts by `mask`, recording `r` rational probe gains
  `gain`, and invoking `2 * r` recursive child trials `children`. -/
  | node (mask : E → Bool) (gain : Fin r → E → ℚ) (children : Fin (2 * r) → Trial E r)

/-- Exact rational arithmetic mean of the first `k` values of `f`. -/
@[expose] def meanQ (k : ℕ) (f : ℕ → ℚ) : ℚ := (∑ t ∈ range k, f t) / k

/-- Casting `meanQ` from `ℚ` to `ℝ` commutes with the finite sum and division. -/
theorem cast_meanQ (k : ℕ) (f : ℕ → ℚ) :
    ((meanQ k f : ℚ) : ℝ) = (∑ t ∈ range k, (f t : ℝ)) / k := by
  unfold meanQ
  push_cast
  rfl

/-- Recursively replay a `Trial` transcript in rational arithmetic to compute each expert's
nonnegative integer score. -/
@[expose] def Trial.score {E : Type*} {r : ℕ} (C σ : ℚ) : Trial E r → E → ℕ
  | .leaf, _ => 0
  | .node mask gain children, e =>
    if mask e then rationalScore C σ (meanQ r fun t => probeAt gain t e)
    else rationalScore C σ
      (meanQ (2 * r) fun t => (probeAt (fun k => (children k).score C σ) t e : ℕ))

/-- Real-valued probe gain at natural index `j` and expert `e`, zero-extended past `r`. -/
@[expose] def gainAt {E : Type*} {r : ℕ} (gain : Fin r → E → ℚ) (j : ℕ) (e : E) : ℝ :=
  (probeAt gain j e : ℚ)

/-- Integer score emitted by child `j` for expert `e`, zero-extended past `2 * r`. -/
@[expose] def childScoreAt {E : Type*} {r : ℕ} (C σ : ℚ) (children : Fin (2 * r) → Trial E r)
    (j : ℕ) (e : E) : ℕ := probeAt (fun k => (children k).score C σ) j e

/-- Unfolding `Trial.score` at an internal node expresses both branches via `roundedScore` over
`ℝ`. -/
theorem Trial.score_node {E : Type*} {r : ℕ} (C σ : ℚ) (mask : E → Bool)
    (gain : Fin r → E → ℚ) (children : Fin (2 * r) → Trial E r) (e : E) :
    (Trial.node mask gain children).score C σ e =
      if mask e then roundedScore C σ ((∑ t ∈ range r, gainAt gain t e) / (r : ℝ))
      else roundedScore C σ ((∑ t ∈ range (2 * r), (childScoreAt C σ children t e : ℝ)) /
        ((2 * r : ℕ) : ℝ)) := by
  simp only [Trial.score, ← roundedScore_ratCast, cast_meanQ, Rat.cast_natCast, childScoreAt,
    gainAt]

/-- Admissibility only checks the geometric feedback's bound, its balance against current
weights, and its recursively correct use of the actual incoming weights. -/
@[expose] def Trial.Admissible {E : Type*} [Fintype E] {r : ℕ} (C σ : ℚ) (η : ℝ) :
    Trial E r → (E → ℝ) → Prop
  | .leaf, _ => True
  | .node mask gain children, w =>
    (∀ t < r, ∀ e, |gainAt gain t e| ≤ 1) ∧
    (∀ t < r, ∑ e, localWeight η (localPart mask w) (gainAt gain) t e * gainAt gain t e = 0) ∧
    ∀ t : Fin (2 * r), (children t).Admissible C σ η
      (deepWeight (deepPart mask w) (childScoreAt C σ children) t)

/-- Combine separate moment bounds on the masked (`localPart`) and unmasked (`deepPart`)
experts into a single bound on `w`. -/
theorem sum_split_moment {E : Type*} [Fintype E] (w : E → ℝ) (mask : E → Bool)
    (localScore deepScore : E → ℕ) (B : ℝ)
    (hl : (∑ e, localPart mask w e * 2 ^ localScore e) ≤ B * ∑ e, localPart mask w e)
    (hd : (∑ e, deepPart mask w e * 2 ^ deepScore e) ≤ B * ∑ e, deepPart mask w e) :
    (∑ e, w e * 2 ^ (if mask e then localScore e else deepScore e)) ≤ B * ∑ e, w e := by
  have h := add_le_add hl hd
  rw [← mul_add, ← sum_add_distrib, ← sum_add_distrib] at h
  convert h using 1
  · apply sum_congr rfl
    intro e _
    cases he : mask e <;> simp [localPart, deepPart, he]
  · congr 1
    apply sum_congr rfl
    intro e _
    cases he : mask e <;> simp [localPart, deepPart, he]

/-- The two group estimates imply the score moment simultaneously at every node of a trial.
This structural induction admits arbitrary adaptive sequences of balanced probe replies. -/
theorem Trial.moment_of_groups {E : Type*} [Fintype E] {r : ℕ} (C σ : ℚ) (η τ : ℝ)
    (hτ : 0 ≤ τ)
    (hl : ∀ (w : E → ℝ) (g : ℕ → E → ℝ), (∀ e, 0 ≤ w e) →
      (∀ t < r, ∀ e, |g t e| ≤ 1) →
      (∀ t < r, ∑ e, localWeight η w g t e * g t e = 0) →
      (∑ e, w e * (2 : ℝ) ^ roundedScore C σ ((∑ t ∈ range r, g t e) / (r : ℝ))) ≤
        (2 : ℝ) ^ τ * ∑ e, w e)
    (hd : ∀ (w : E → ℝ) (s : ℕ → E → ℕ), (∀ e, 0 ≤ w e) →
      (∀ j < 2 * r, (∑ e, deepWeight w s j e * (2 : ℝ) ^ s j e) ≤
        (2 : ℝ) ^ τ * ∑ e, deepWeight w s j e) →
      (∑ e, w e * (2 : ℝ) ^ roundedScore C σ
        ((∑ j ∈ range (2 * r), (s j e : ℝ)) / ((2 * r : ℕ) : ℝ))) ≤ (2 : ℝ) ^ τ * ∑ e, w e)
    (tr : Trial E r) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (ha : tr.Admissible C σ η w) :
    (∑ e, w e * (2 : ℝ) ^ tr.score C σ e) ≤ (2 : ℝ) ^ τ * ∑ e, w e := by
  induction tr generalizing w with
  | leaf =>
    simp only [Trial.score, pow_zero, mul_one]
    exact le_mul_of_one_le_left (sum_nonneg fun e _ => hw e)
      (Real.one_le_rpow (by norm_num) hτ)
  | node mask gain children ih =>
    obtain ⟨hg, hbal, hc⟩ := ha
    simp only [Trial.score_node]
    apply sum_split_moment
    · apply hl _ _ _ hg hbal
      intro e
      simp only [localPart]
      split <;> simp [hw e]
    · apply hd
      · intro e
        simp only [deepPart]
        split <;> simp [hw e]
      · intro t ht
        let k : Fin (2 * r) := ⟨t, ht⟩
        have hw' (e : E) :
            0 ≤ deepWeight (deepPart mask w) (childScoreAt C σ children) t e := by
          apply deepWeight_nonneg
          simp only [deepPart]
          split <;> simp [hw e]
        have hi := ih k _ hw' (hc k)
        have hs (e : E) : childScoreAt C σ children t e = (children k).score C σ e := by
          simp [childScoreAt, probeAt, ht, k]
        simpa only [hs] using hi

/-! ## Section 5 exponential moment of a recursive trial -/

/-- Exact rational counterpart of the rounding threshold `sigma = 1 / 2 ^ 272`. -/
@[expose] def sigmaQ : ℚ := 1 / 2 ^ 272

/-- Exact rational counterpart of the rounding scale `scale = 2 / sigma`. -/
@[expose] def scaleQ : ℚ := 2 / sigmaQ

/-- Casting `sigmaQ` to `ℝ` equals `sigma`. -/
@[simp]
theorem sigmaQ_cast : (sigmaQ : ℝ) = sigma := by
  simp [sigmaQ, sigma]

/-- Casting `scaleQ` to `ℝ` equals `scale`. -/
@[simp]
theorem scaleQ_cast : (scaleQ : ℝ) = scale := by
  simp [scaleQ, scale]

/-- The exponential moment of Section 5 (equation (5.4)). This covers every adaptive
transcript, including one generated by inconsistent labels. Replaying the rational gains
and every child's scores gives the same integer output as the ceiling in the manuscript. -/
theorem Trial.moment {E : Type*} [Fintype E] (tr : Trial E probes) (w : E → ℝ)
    (hw : ∀ e, 0 ≤ w e) (ha : tr.Admissible scaleQ sigmaQ eta w) :
    (∑ e, w e * (2 : ℝ) ^ tr.score scaleQ sigmaQ e) ≤ (2 : ℝ) ^ tau * ∑ e, w e := by
  apply Trial.moment_of_groups scaleQ sigmaQ eta tau tau_pos.le _ _ tr w hw ha
  · intro w g hw hg hbal
    simpa only [scaleQ_cast, sigmaQ_cast] using local_rounded_moment w g hw hg hbal
  · intro w s hw hstep
    simpa only [scaleQ_cast, sigmaQ_cast, Nat.cast_mul, Nat.cast_ofNat] using
      deep_rounded_moment w s hw hstep

/-- At an internal node market balance on each coordinate gives score admissibility
for arbitrary signs reported by the label oracle, including arbitrary ties. -/
theorem Trial.node_admissible_of_allocation {E I : Type*} [Fintype E] [Fintype I] {r : ℕ}
    (C σ : ℚ) (η : ℝ) (mask : E → Bool) (w : E → ℝ)
    (gain : Fin r → E → ℚ) (children : Fin (2 * r) → Trial E r)
    (allocation : Fin r → E → I → ℝ) (sign : E → ℝ) (label : Fin r → I → ℝ)
    (hsign : ∀ e, |sign e| = 1) (hlabel : ∀ t i, |label t i| = 1)
    (hnn : ∀ t e i, 0 ≤ allocation t e i)
    (hmass : ∀ t e, ∑ i, allocation t e i ≤ 1)
    (hgain : ∀ t : Fin r, ∀ e, (gain t e : ℝ) = allocationGain (allocation t) sign (label t) e)
    (hbal : ∀ t : Fin r, ∀ i, ∑ e, localWeight η (localPart mask w) (gainAt gain) t e *
      sign e * allocation t e i = 0)
    (hchildren : ∀ t : Fin (2 * r), (children t).Admissible C σ η
      (deepWeight (deepPart mask w) (childScoreAt C σ children) t)) :
    (Trial.node mask gain children).Admissible C σ η w := by
  refine ⟨?_, ?_, hchildren⟩
  · intro t ht e
    let k : Fin r := ⟨t, ht⟩
    have he : gainAt gain t e = allocationGain (allocation k) sign (label k) e := by
      simpa only [gainAt, probeAt, dite_eq_left ht, k] using hgain k e
    rw [he]
    exact allocationGain_abs_le_one e (hnn k e) (hsign e) (hlabel k) (hmass k e)
  · intro t ht
    let k : Fin r := ⟨t, ht⟩
    have he (e : E) : gainAt gain t e = allocationGain (allocation k) sign (label k) e := by
      simpa only [gainAt, probeAt, dite_eq_left ht, k] using hgain k e
    simp_rw [he]
    exact allocationGain_balanced _ (allocation k) sign (label k) (hbal k)

/-! ## Score magnitude and multiplier bit-length bounds -/

/-- Number of internal layers on a longest branch in this trial. -/
@[expose] def Trial.height {E : Type*} {r : ℕ} : Trial E r → ℕ
  | .leaf => 0
  | .node _ _ children => univ.sup (fun j => (children j).height) + 1

private theorem mean_le_bound (k : ℕ) (f : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ i < k, f i ≤ B) : (∑ i ∈ range k, f i) / k ≤ B := by
  by_cases hk : k = 0
  · simpa [hk] using hB
  apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk))).2
  calc
    (∑ i ∈ range k, f i) ≤ ∑ _i ∈ range k, B :=
      sum_le_sum fun i hi => hf i (mem_range.mp hi)
    _ = B * k := by simp [mul_comm]

/-- One height step of the exponential-in-depth upper bound on `roundedScore`. -/
theorem roundedScore_le_height_step (C k : ℕ) {σ H : ℝ} (hσ : 0 ≤ σ)
    (hH : H ≤ (C + 2 : ℝ) ^ k) : roundedScore C σ H ≤ (C + 2) ^ (k + 1) := by
  rw [roundedScore, Nat.ceil_le]
  push_cast
  have hB : 0 ≤ (C + 2 : ℝ) ^ k := by positivity
  have hmax : max 0 (H - σ / 2) ≤ (C + 2 : ℝ) ^ k := max_le hB (by linarith)
  calc
    (C : ℝ) * max 0 (H - σ / 2) ≤ C * (C + 2 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_left hmax (Nat.cast_nonneg _)
    _ ≤ (C + 2 : ℝ) ^ (k + 1) := by
      rw [pow_succ]
      nlinarith

/-- The actual rational score computed by a trial has polynomially bounded value
when the branching depth is logarithmic. -/
theorem Trial.score_le_height {E : Type*} [Fintype E] {r : ℕ}
    (C : ℕ) (σ : ℚ) (η : ℝ) (hσ : 0 ≤ σ) (tr : Trial E r)
    (w : E → ℝ) (ha : tr.Admissible C σ η w) (e : E) :
    tr.score C σ e ≤ (C + 2) ^ tr.height := by
  have hσ' : (0 : ℝ) ≤ (σ : ℝ) := by exact_mod_cast hσ
  induction tr generalizing w with
  | leaf => simp [Trial.score, Trial.height]
  | node mask gain children ih =>
    obtain ⟨hg, _, hc⟩ := ha
    let k := univ.sup fun j => (children j).height
    change (Trial.node mask gain children).score C σ e ≤ (C + 2) ^ (k + 1)
    have hbase : (1 : ℝ) ≤ (C + 2 : ℝ) ^ k :=
      one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) C])
    rw [Trial.score_node]
    simp only [Rat.cast_natCast]
    split
    · apply roundedScore_le_height_step C k hσ'
      exact mean_le_bound _ _ (zero_le_one.trans hbase) fun i hi =>
        ((le_abs_self _).trans (hg i hi e)).trans hbase
    · apply roundedScore_le_height_step C k hσ'
      apply mean_le_bound _ _ (zero_le_one.trans hbase)
      intro i hi
      let j : Fin (2 * r) := ⟨i, hi⟩
      have hchild : childScoreAt C σ children i e = (children j).score C σ e := by
        simp [childScoreAt, probeAt, hi, j]
      rw [hchild]
      have hh : (children j).height ≤ k :=
        Finset.le_sup (f := fun p => (children p).height) (mem_univ j)
      exact_mod_cast (ih j _ (hc j)).trans
        (pow_le_pow_right (by omega : 1 ≤ C + 2) hh)

/-- If the trial follows the depth (`D = ⌊log₂ N⌋ + 1`), the bit length of the exact
integer multiplier is at most a fixed polynomial in the number of root coordinates. -/
theorem Trial.multiplier_size_le {E : Type*} [Fintype E] {r : ℕ}
    (C B N : ℕ) (σ : ℚ) (η : ℝ) (hσ : 0 ≤ σ) (hN : N ≠ 0) (hC : C + 2 ≤ 2 ^ B)
    (tr : Trial E r) (hd : tr.height ≤ Nat.log 2 N + 1)
    (w : E → ℝ) (ha : tr.Admissible C σ η w) (e : E) :
    Nat.size (2 ^ tr.score C σ e) ≤ (2 * N) ^ B + 1 := by
  rw [Nat.size_pow]
  apply Nat.add_le_add_right
  calc
    tr.score C σ e ≤ (C + 2) ^ tr.height := tr.score_le_height C σ η hσ w ha e
    _ ≤ (C + 2) ^ (Nat.log 2 N + 1) := pow_le_pow_right (by omega) hd
    _ ≤ (2 ^ B) ^ (Nat.log 2 N + 1) := Nat.pow_le_pow_left hC _
    _ = (2 * 2 ^ Nat.log 2 N) ^ B := by
      rw [← pow_mul, Nat.mul_comm B _, pow_mul, pow_succ, Nat.mul_comm (2 ^ Nat.log 2 N) 2]
    _ ≤ (2 * N) ^ B := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hN)) B

/-! ## Rational replay of weights and market-to-moment interface -/

/-- Exact rational counterpart of the local learning rate `eta = sigma / 8`. -/
@[expose] def etaQ : ℚ := sigmaQ / 8

/-- Casting `etaQ` to `ℝ` equals `eta`. -/
@[simp]
theorem etaQ_cast : (etaQ : ℝ) = eta := by simp [etaQ, eta]

/-- Exact rational allocation gain for expert `e` under allocation `f`, sign `u`, and labels `z`. -/
@[expose] def gainQ {E I : Type*} [Fintype I] (f : E → I → ℚ) (u : E → ℚ)
    (z : I → ℚ) (e : E) : ℚ :=
  ∑ i, f e i * u e * z i

/-- Casting `gainQ` from `ℚ` to `ℝ` agrees with `allocationGain`. -/
@[simp, scoped grind =]
theorem gainQ_cast {E I : Type*} [Fintype I] (f : E → I → ℚ)
    (u : E → ℚ) (z : I → ℚ) (e : E) :
    ((gainQ f u z e : ℚ) : ℝ) =
      allocationGain (fun e i => (f e i : ℝ)) (fun e => (u e : ℝ)) (fun i => (z i : ℝ)) e := by
  simp only [gainQ, allocationGain, Rat.cast_sum, Rat.cast_mul]

/-- Exact rational multiplicative local weight before probe `t`. -/
@[expose] def localWeightQ {E : Type*} (η : ℚ) (initial : E → ℚ) (g : ℕ → E → ℚ)
    (t : ℕ) (e : E) : ℚ :=
  initial e * ∏ j ∈ range t, (1 + η * g j e)

/-- Casting `localWeightQ` from `ℚ` to `ℝ` agrees with `localWeight`. -/
@[simp, scoped grind =]
theorem localWeightQ_cast {E : Type*} (η : ℚ) (initial : E → ℚ)
    (g : ℕ → E → ℚ) (t : ℕ) (e : E) :
    ((localWeightQ η initial g t e : ℚ) : ℝ) =
      localWeight η (fun e => (initial e : ℝ)) (fun j e => (g j e : ℝ)) t e := by
  simp only [localWeightQ, localWeight, Rat.cast_mul, Rat.cast_prod, Rat.cast_add, Rat.cast_one]

/-- Exact rational deeper-expert weight after `t` child score updates. -/
@[expose] def deepWeightQ {E : Type*} (initial : E → ℚ) (s : ℕ → E → ℕ) (t : ℕ) (e : E) : ℚ :=
  initial e * 2 ^ ∑ j ∈ range t, s j e

/-- Casting `deepWeightQ` from `ℚ` to `ℝ` agrees with `deepWeight`. -/
@[simp, scoped grind =]
theorem deepWeightQ_cast {E : Type*} (initial : E → ℚ) (s : ℕ → E → ℕ) (t : ℕ) (e : E) :
    ((deepWeightQ initial s t e : ℚ) : ℝ) = deepWeight (fun e => (initial e : ℝ)) s t e := by
  simp only [deepWeightQ, deepWeight, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat]

/-- Restrict rational expert weights `w` to the experts selected by `mask`. -/
@[expose] def localPartQ {E : Type*} (mask : E → Bool) (w : E → ℚ) (e : E) : ℚ :=
  if mask e then w e else 0

/-- Restrict rational expert weights `w` to the experts outside `mask`. -/
@[expose] def deepPartQ {E : Type*} (mask : E → Bool) (w : E → ℚ) (e : E) : ℚ :=
  if mask e then 0 else w e

/-- Casting `localPartQ` from `ℚ` to `ℝ` agrees with `localPart`. -/
@[simp, scoped grind =]
theorem localPartQ_cast {E : Type*} (mask : E → Bool) (w : E → ℚ) (e : E) :
    ((localPartQ mask w e : ℚ) : ℝ) = localPart mask (fun e => (w e : ℝ)) e := by
  cases he : mask e <;> simp [localPartQ, localPart, he]

/-- Casting `deepPartQ` from `ℚ` to `ℝ` agrees with `deepPart`. -/
@[simp, scoped grind =]
theorem deepPartQ_cast {E : Type*} (mask : E → Bool) (w : E → ℚ) (e : E) :
    ((deepPartQ mask w e : ℚ) : ℝ) = deepPart mask (fun e => (w e : ℝ)) e := by
  cases he : mask e <;> simp [deepPartQ, deepPart, he]

/-- A rational allocation at each probe supplies exactly the admissibility conditions of
the moment proof. All premises about allocations, gains and updates are checked over `ℚ`. -/
theorem Trial.node_admissible_of_rational_market {E I : Type*} [Fintype E] [Fintype I] {r : ℕ}
    (C σ η : ℚ) (mask : E → Bool) (w : E → ℚ)
    (gain : Fin r → E → ℚ) (children : Fin (2 * r) → Trial E r)
    (allocation : Fin r → E → I → ℚ) (sign : E → ℚ) (label : Fin r → I → ℚ)
    (hsign : ∀ e, |sign e| = 1) (hlabel : ∀ t i, |label t i| = 1)
    (hnn : ∀ t e i, 0 ≤ allocation t e i)
    (hmass : ∀ t e, ∑ i, allocation t e i ≤ 1)
    (hgain : ∀ t e, gain t e = gainQ (allocation t) sign (label t) e)
    (hbal : ∀ t : Fin r, ∀ i, ∑ e, localWeightQ η (localPartQ mask w) (probeAt gain) t e *
      sign e * allocation t e i = 0)
    (hc : ∀ t : Fin (2 * r), (children t).Admissible C σ η
      (fun e => (deepWeightQ (deepPartQ mask w) (childScoreAt C σ children) t e : ℝ))) :
    (Trial.node mask gain children).Admissible C σ η (fun e => (w e : ℝ)) := by
  apply Trial.node_admissible_of_allocation C σ η mask _ gain children
    (fun t e i => (allocation t e i : ℝ)) (fun e => (sign e : ℝ)) (fun t i => (label t i : ℝ))
  · intro e
    exact_mod_cast hsign e
  · intro t i
    exact_mod_cast hlabel t i
  · intro t e i
    exact_mod_cast hnn t e i
  · intro t e
    exact_mod_cast hmass t e
  · intro t e
    simpa only [gainQ_cast] using congrArg (fun x : ℚ => (x : ℝ)) (hgain t e)
  · intro t i
    have h := congrArg (fun x : ℚ => (x : ℝ)) (hbal t i)
    have hg : (fun j e => ((probeAt gain j e : ℚ) : ℝ)) = gainAt gain := rfl
    have hw : (fun e => ((localPartQ mask w e : ℚ) : ℝ)) =
        localPart mask (fun e => (w e : ℝ)) := by
      funext e
      exact localPartQ_cast mask w e
    simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_zero, localWeightQ_cast, hw, hg] using h
  · intro t
    simpa only [deepWeightQ_cast, deepPartQ_cast] using hc t

end Moment

/-! ## Concrete trial-tree, price-size, and fixed-share denominator bounds -/

namespace Complexity

open Moment (probes)
open States.Mass (depth)

/-- Count every call, including the root and all leaf calls. -/
@[expose] def nodeCount (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | l + 1 => 1 + b * nodeCount b l

/-- The complete `b`-ary tree of depth `l` has at most `(b + 1) ^ l` nodes. -/
theorem nodeCount_le (b l : ℕ) : nodeCount b l ≤ (b + 1) ^ l := by
  induction l with
  | zero => simp [nodeCount]
  | succ l ih =>
    have hpow : 1 ≤ (b + 1) ^ l := Nat.one_le_pow l (b + 1) (by omega)
    calc
      nodeCount b (l + 1) = 1 + b * nodeCount b l := rfl
      _ ≤ (b + 1) ^ l + b * (b + 1) ^ l := Nat.add_le_add hpow (Nat.mul_le_mul_left _ ih)
      _ = (b + 1) ^ (l + 1) := by
        rw [pow_succ]
        ring

/-- Any constant base `b ≤ 2 ^ k` raised to `depth n` is bounded by `(2 * n) ^ k`. -/
theorem const_pow_depth_le (n b k : ℕ) (hn : 0 < n) (hb : b ≤ 2 ^ k) :
    b ^ depth n ≤ (2 * n) ^ k := by
  have hd : 2 ^ depth n ≤ 2 * n := by
    rw [depth, pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.log2_self_le hn.ne')
  calc
    b ^ depth n ≤ (2 ^ k) ^ depth n := Nat.pow_le_pow_left hb _
    _ = (2 ^ depth n) ^ k := by rw [← pow_mul, ← pow_mul, Nat.mul_comm k]
    _ ≤ (2 * n) ^ k := Nat.pow_le_pow_left hd _

private theorem branching_pow_le (k : ℕ) (hk : 1 ≤ k) :
    2 * (2 ^ k + 1) + 1 ≤ (2 : ℕ) ^ (k + 2) := by
  have h : 2 ≤ (2 : ℕ) ^ k := by
    calc
      2 = (2 : ℕ) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hk
  rw [show k + 2 = (k + 1) + 1 from rfl, pow_succ 2 (k + 1), pow_succ 2 k]
  omega

/-- The full recursive trial tree at depth `depth n` has at most `(2 * n) ^ 602` nodes. -/
theorem trial_nodes_le (n : ℕ) (hn : 0 < n) :
    nodeCount (2 * probes) (depth n) ≤ (2 * n) ^ 602 := by
  unfold probes
  have hb := branching_pow_le 600 (by omega)
  have he : (2 : ℕ) ^ (600 + 2) = 2 ^ 602 :=
    congrArg (fun k : ℕ => 2 ^ k) (show (600 : ℕ) + 2 = 602 by rfl)
  exact (nodeCount_le _ _).trans
    (const_pow_depth_le n _ 602 hn (hb.trans_eq he))

/-- Calls in an actual adaptive trial, including early leaves. -/
@[expose] def calls {E : Type*} {r : ℕ} : Moment.Trial E r → ℕ
  | .leaf => 1
  | .node _ _ children => 1 + ∑ j, calls (children j)

private theorem nodeCount_pos (b d : ℕ) : 1 ≤ nodeCount b d := by
  cases d <;> simp [nodeCount]

/-- Total recursive calls of any adaptive trial of height `≤ d` are bounded by `nodeCount`. -/
theorem calls_le_nodeCount {E : Type*} {r : ℕ} (tr : Moment.Trial E r)
    (d : ℕ) (hh : tr.height ≤ d) : calls tr ≤ nodeCount (2 * r) d := by
  induction tr generalizing d with
  | leaf => exact nodeCount_pos _ _
  | node mask gain children ih =>
    cases d with
    | zero => simp [Moment.Trial.height] at hh
    | succ d =>
      have hs : (Finset.univ.sup fun j => (children j).height) ≤ d := by
        simpa [Moment.Trial.height] using hh
      change 1 + (∑ j, calls (children j)) ≤ 1 + 2 * r * nodeCount (2 * r) d
      apply Nat.add_le_add_left
      calc
        _ ≤ ∑ _ : Fin (2 * r), nodeCount (2 * r) d := Finset.sum_le_sum fun i hi =>
          ih i d ((Finset.le_sup (f := fun j => (children j).height) hi).trans hs)
        _ = _ := by simp

/-- Any trial of height at most `depth n` executes at most `(2 * n) ^ 602` recursive calls. -/
theorem trial_calls_polynomial {E : Type*} (n : ℕ) (hn : 0 < n)
    (tr : Moment.Trial E probes) (hh : tr.height ≤ depth n) : calls tr ≤ (2 * n) ^ 602 :=
  (calls_le_nodeCount tr _ hh).trans (trial_nodes_le n hn)

/-- Every nonleaf makes `r` probes, querying at most the number of its coordinates
when computing feedback. Each such designated-label procedure uses one root query. -/
theorem trial_label_calls_le (n : ℕ) (hn : 0 < n) :
    nodeCount (2 * probes) (depth n) * probes * (2 * n ^ 2) ≤
      (2 * n) ^ 602 * probes * (2 * n ^ 2) :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (trial_nodes_le n hn))

/-- Bound for the largest baseline on the first `d` levels. -/
@[expose] def priceMax (R G : ℕ) : ℕ → ℕ
  | 0 => R + 1
  | d + 1 => 2 * G * (2 * (R + 1) + priceMax R G d)

/-- Closed-form geometric upper bound on `priceMax R G d`. -/
theorem priceMax_le (R G d : ℕ) :
    priceMax R G d ≤ (R + 1) * (8 * G + 1) ^ d := by
  induction d with
  | zero => simp [priceMax]
  | succ d ih =>
    have hp : 1 ≤ (8 * G + 1) ^ d := Nat.one_le_pow d _ (by omega)
    have hR : R + 1 ≤ (R + 1) * (8 * G + 1) ^ d := by
      simpa using Nat.mul_le_mul_left (R + 1) hp
    calc
      priceMax R G (d + 1) ≤
          2 * G * (2 * ((R + 1) * (8 * G + 1) ^ d) + (R + 1) * (8 * G + 1) ^ d) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ hR) ih)
      _ ≤ (R + 1) * (8 * G + 1) ^ (d + 1) := by
        rw [pow_succ]
        nlinarith only [Nat.zero_le ((R + 1) * (8 * G + 1) ^ d),
          Nat.zero_le (G * ((R + 1) * (8 * G + 1) ^ d))]

/-- Binary logarithm bound, including the common denominator `Q` for prices. -/
theorem price_numerator_lt (Q R G d : ℕ) :
    Q * priceMax R G d <
      2 ^ (Q.log2 + 1 + ((R + 1).log2 + 1) + d * ((8 * G + 1).log2 + 1)) := by
  have hQ := Nat.lt_log2_self (n := Q)
  have hR := Nat.lt_log2_self (n := R + 1)
  have hG := Nat.lt_log2_self (n := 8 * G + 1)
  calc
    Q * priceMax R G d ≤ (Q * (R + 1)) * (8 * G + 1) ^ d := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (priceMax_le ..)
    _ < (2 ^ (Q.log2 + 1) * 2 ^ ((R + 1).log2 + 1)) * (2 ^ ((8 * G + 1).log2 + 1)) ^ d := by
      apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right
        (Nat.mul_lt_mul_of_pos_right hQ (by omega)) (by positivity))
      apply Nat.mul_le_mul
      · exact Nat.mul_le_mul_left _ hR.le
      · exact Nat.pow_le_pow_left hG.le _
    _ = _ := by rw [← pow_add, ← pow_mul, ← pow_add, Nat.mul_comm d]

/-- Bounds every earlier baseline, so the next market can refer to any ancestor. -/
theorem price_along_path (R G : ℕ) (hG : 0 < G) (v : ℕ → ℚ)
    (hstart : |v 0| ≤ R + 1)
    (hmarket : ∀ k U : ℕ, (∀ j ≤ k, |v j| ≤ U) →
      |v (k + 1)| ≤ (2 * G : ℚ) * (2 * (R + 1) + U)) :
    ∀ k j : ℕ, j ≤ k → |v j| ≤ priceMax R G k := by
  intro k
  induction k with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by omega
    simpa [hj0, priceMax] using hstart
  | succ k ih =>
    intro j hj
    rcases Nat.le_succ_iff_eq_or_le.mp hj with rfl | hle
    · simpa [priceMax] using hmarket k _ ih
    · apply (ih j hle).trans
      have hmono : priceMax R G k ≤ priceMax R G (k + 1) := by
        simp only [priceMax]
        have hx := Nat.mul_le_mul_right (2 * (R + 1) + priceMax R G k)
          (show 1 ≤ 2 * G by omega)
        rw [one_mul] at hx
        omega
      exact_mod_cast hmono

/-- Bit-length bound on the reduced numerator of the depth-`d` baseline price along a path. -/
theorem price_numerator_size (R G Q : ℕ) (hG : 0 < G) (hQ : 0 < Q) (v : ℕ → ℚ)
    (hstart : |v 0| ≤ R + 1)
    (hmarket : ∀ k U : ℕ, (∀ j ≤ k, |v j| ≤ U) →
      |v (k + 1)| ≤ (2 * G : ℚ) * (2 * (R + 1) + U))
    (hden : ∀ j, (v j).den ∣ Q) (d : ℕ) :
    (v d).num.natAbs.size ≤ Q.log2 + 1 + ((R + 1).log2 + 1) + d * ((8 * G + 1).log2 + 1) := by
  apply Nat.size_le.mpr
  have hnum := Moment.rat_num_abs_le_of_den_dvd (v d) _ Q hQ
    (price_along_path R G hG v hstart hmarket d d le_rfl) (hden d)
  rw [Nat.mul_comm] at hnum
  exact hnum.trans_lt (price_numerator_lt Q R G d)

private theorem integerFraction_den (a : ℤ) (b : ℕ) :
    ((a : ℚ) / (b : ℚ)).den ∣ b := by
  have hz := Rat.den_dvd a (b : ℤ)
  have hn : (Rat.divInt a (b : ℤ)).den ∣ b := by exact_mod_cast hz
  simpa only [Rat.divInt_eq_div, Int.cast_natCast] using hn

/-- After sharing a fraction `1 / 64`, the entire new set of weights has common
denominator `64` times the new list size times the previous common denominator. -/
theorem fixed_share_den_dvd (m Q : ℕ) (wt total : ℚ)
    (hw : wt.den ∣ Q) (ht : total.den ∣ Q) :
    ((1 - 1 / 64 : ℚ) * wt + (1 / (64 * (m : ℚ))) * total).den ∣ (64 * m) * Q := by
  apply (Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd ?_ ?_)
  · apply (Rat.mul_den_dvd _ _).trans
    have hden : (1 - 1 / 64 : ℚ).den ∣ 64 := by
      rw [show (1 - 1 / 64 : ℚ) = 63 / 64 by norm_num]
      exact integerFraction_den 63 64
    exact (Nat.mul_dvd_mul hden hw).trans ⟨m, by ring⟩
  · apply (Rat.mul_den_dvd _ _).trans
    have hden : (1 / (64 * (m : ℚ)) : ℚ).den ∣ 64 * m := by
      simpa only [Int.cast_one, Nat.cast_mul, Nat.cast_ofNat] using
        integerFraction_den 1 (64 * m)
    exact Nat.mul_dvd_mul hden ht

/-- The recurrence counts the denominator supplied to the next trial, even when the
individual reduced rational would have a smaller denominator. -/
@[expose] def shareDen (Q : ℕ) (m : ℕ → ℕ) : ℕ → ℕ
  | 0 => Q
  | t + 1 => (64 * m t) * shareDen Q m t

/-- Multiplicative upper bound on `shareDen Q m T` when expert counts are bounded by `M`. -/
theorem shareDen_bound (Q M : ℕ) (m : ℕ → ℕ) (T : ℕ) (hm : ∀ t < T, m t ≤ M) :
    shareDen Q m T ≤ Q * (64 * M) ^ T := by
  induction T with
  | zero => simp [shareDen]
  | succ t ih =>
    have h₀ := hm t (Nat.lt_succ_self _)
    have h₁ := ih fun j hj => hm j (Nat.lt_succ_of_lt hj)
    calc
      _ ≤ (64 * M) * (Q * (64 * M) ^ t) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 64 h₀) h₁
      _ = _ := by
        rw [pow_succ]
        ring

/-- Linear-in-`T` bit-length bound on the fixed-share denominator `shareDen Q m T`. -/
theorem shareDen_size (Q M : ℕ) (m : ℕ → ℕ) (T : ℕ) (hm : ∀ t < T, m t ≤ M) :
    (shareDen Q m T).size ≤ Q.size + T * (64 * M).size := by
  apply Nat.size_le.mpr
  refine (shareDen_bound Q M m T hm).trans_lt ?_
  have hQ := Nat.lt_size_self Q
  have hM := Nat.lt_size_self (64 * M)
  calc
    Q * (64 * M) ^ T ≤ Q * (2 ^ (64 * M).size) ^ T :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM.le _)
    _ < (2 ^ Q.size) * (2 ^ (64 * M).size) ^ T :=
      Nat.mul_lt_mul_of_pos_right hQ (by positivity)
    _ = _ := by rw [← pow_mul, ← pow_add, Nat.mul_comm T]

end Complexity

/-! ## Polynomial query-count and probe-log arithmetic for trial execution -/

namespace TrialExecution

/-- The extra factor `2 ^ l` accounts for the growing coordinate set at depth `l`. -/
theorem queryRec_le (N r : ℕ) (f : ℕ → ℕ → ℕ)
    (h0 : ∀ l, f 0 l = 0)
    (hstep : ∀ k l, f (k + 1) l ≤ 2 * r * (f k (l + 1) + N * 2 ^ l)) (fuel l : ℕ) :
    f fuel l ≤ N * 2 ^ l * (6 * r + 1) ^ fuel := by
  induction fuel generalizing l with
  | zero => simp [h0]
  | succ k ih =>
    have hone : 1 ≤ (6 * r + 1) ^ k := Nat.one_le_pow k _ (by omega)
    have hlevel : N * 2 ^ l ≤ N * 2 ^ l * (6 * r + 1) ^ k := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (N * 2 ^ l) hone
    calc
      _ ≤ 2 * r * (f k (l + 1) + N * 2 ^ l) := hstep _ _
      _ ≤ 2 * r * (N * 2 ^ (l + 1) * (6 * r + 1) ^ k + N * 2 ^ l * (6 * r + 1) ^ k) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add (ih _) hlevel)
      _ = (N * 2 ^ l * (6 * r + 1) ^ k) * (6 * r) := by
        rw [pow_succ]
        ring
      _ ≤ (N * 2 ^ l * (6 * r + 1) ^ k) * (6 * r + 1) :=
        Nat.mul_le_mul_left _ (Nat.le_succ _)
      _ = _ := by
        rw [pow_succ]
        ring

/-- For all `N` (including `N = 0`), `2 ^ depth N ≤ 2 * (N + 1)`. -/
theorem two_pow_trial_depth_le (N : ℕ) : 2 ^ (States.Mass.depth N) ≤ 2 * (N + 1) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · decide
  · rw [States.Mass.depth, pow_succ]
    have h := Nat.log2_self_le hN.ne'
    omega

private theorem six_times_probe_le (n : ℕ) : 6 * (2 ^ n + 1) + 1 ≤ 2 ^ (n + 4) := by
  rw [pow_add]
  change 6 * (2 ^ n + 1) + 1 ≤ 2 ^ n * 16
  have h : 0 < 2 ^ n := Nat.pow_pos (by decide)
  omega

private theorem six_times_fixed_probe_le (p n : ℕ) (hp : p = 2 ^ n + 1) :
    6 * p + 1 ≤ (2 : ℕ) ^ (n + 4) := hp ▸ six_times_probe_le n

private theorem pow_at_depth_le (N base k : ℕ) (hb : base ≤ 2 ^ k) :
    base ^ (States.Mass.depth N) ≤ (2 * (N + 1)) ^ k := by
  calc
    _ ≤ (2 ^ k) ^ (States.Mass.depth N) := Nat.pow_le_pow_left hb _
    _ = (2 ^ (States.Mass.depth N)) ^ k := by rw [← pow_mul, ← pow_mul, Nat.mul_comm k]
    _ ≤ _ := Nat.pow_le_pow_left (two_pow_trial_depth_le N) k

/-- The query-recurrence branching factor `(6 * probes + 1) ^ depth N` is polynomially bounded
by `(2 * (N + 1)) ^ 604`. -/
theorem probeBranchPow_le (N : ℕ) :
    (6 * Moment.probes + 1) ^ (States.Mass.depth N) ≤ (2 * (N + 1)) ^ 604 := by
  have hbase : 6 * Moment.probes + 1 ≤ 2 ^ 604 := by
    have h := six_times_fixed_probe_le Moment.probes 600 rfl
    have e : (2 : ℕ) ^ (600 + 4) = 2 ^ 604 :=
      congrArg (fun d : ℕ => 2 ^ d) (show (600 : ℕ) + 4 = 604 from rfl)
    exact h.trans_eq e
  exact pow_at_depth_le N (6 * Moment.probes + 1) 604 hbase

/-- One probe record per coordinate-price proposal, and no record at a leaf. -/
@[expose] def probeLogBound (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 * r * (probeLogBound r k + 1)

/-- Adding one to `probeLogBound r k` recovers `Complexity.nodeCount (2 * r) k`. -/
theorem probeLogBound_succ_eq_nodeCount (r k : ℕ) :
    probeLogBound r k + 1 = Complexity.nodeCount (2 * r) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change 2 * r * (probeLogBound r k + 1) + 1 = 1 + 2 * r * Complexity.nodeCount (2 * r) k
    rw [ih, Nat.add_comm]

/-- `probeLogBound r k` is bounded above by `Complexity.nodeCount (2 * r) k`. -/
theorem probeLogBound_le_nodeCount (r k : ℕ) :
    probeLogBound r k ≤ Complexity.nodeCount (2 * r) k := by
  rw [← probeLogBound_succ_eq_nodeCount]
  exact Nat.le_succ _

/-- Coarse exponential upper bound `probeLogBound r k ≤ (6 * r + 1) ^ k`. -/
theorem probeLogBound_le (r k : ℕ) : probeLogBound r k ≤ (6 * r + 1) ^ k := by
  induction k with
  | zero => simp [probeLogBound]
  | succ k ih =>
    have hone : 1 ≤ (6 * r + 1) ^ k := Nat.one_le_pow k _ (by omega)
    calc
      _ ≤ 2 * r * ((6 * r + 1) ^ k + (6 * r + 1) ^ k) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add ih hone)
      _ = (6 * r + 1) ^ k * (4 * r) := by ring
      _ ≤ (6 * r + 1) ^ k * (6 * r + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := (pow_succ _ _).symm

/-- At depth `depth N`, `probeLogBound Moment.probes` is at most `(2 * (N + 1)) ^ 604`. -/
theorem probeLogBound_polynomial (N : ℕ) :
    probeLogBound Moment.probes (States.Mass.depth N) ≤ (2 * (N + 1)) ^ 604 :=
  (probeLogBound_le ..).trans (probeBranchPow_le N)

end TrialExecution

end Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame
