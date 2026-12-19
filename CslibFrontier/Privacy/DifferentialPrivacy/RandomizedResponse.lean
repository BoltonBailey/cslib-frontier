/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Privacy.DifferentialPrivacy.Hamming
public import CslibFrontier.Privacy.DifferentialPrivacy.Renyi
public import CslibFrontier.Languages.Probabilistic.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.UnitInterval
import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.Concentration
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.SumRing

/-!
# Randomized response

Randomized response [DworkRoth2014, §3.2; Vadhan2016, §1.5] is a survey protocol for a yes/no
question. In the two-fair-coin version, the respondent flips a coin; on tails they answer
truthfully, and on heads they flip a second coin and answer "Yes" on heads and "No" on tails.
`randomizedResponse truth` is this protocol as a `ProbComp Bool` program over fair coins, with
`true` for "Yes" and for a truthful answer. The privacy statements apply `DifferentiallyPrivate` to
its output law `ProbComp.eval (randomizedResponse truth)`: the protocol is a finite program, and
only its semantics is a `PMF`.

For a general truthful probability `p ∈ [0, 1]`, `randomizedResponseLaw p truth` is the discrete
output distribution that outputs `truth` with probability `p` and `!truth` with probability `1 - p`
[Mironov2017, §VI-A; Vadhan2016, §1.5]. For `p ∈ (0, 1)`, `randomizedResponseLaw p` is
`(|ln (p / (1 - p))|, 0)`-differentially private (`differentiallyPrivate_randomizedResponseLaw`),
tight by `differentiallyPrivate_randomizedResponseLaw_iff`. For every finite
order `1 < α`, it satisfies
`(α, log (p ^ α · (1 - p) ^ (1 - α) + (1 - p) ^ α · p ^ (1 - α)) / (α - 1))`-Rényi differential
privacy (`renyiDifferentiallyPrivate_randomizedResponseLaw`, tight by
`renyiDifferentiallyPrivate_randomizedResponseLaw_iff`, and for any binary predicate `f : D → Bool`
by `renyiDifferentiallyPrivate_randomizedResponseLaw_comp`) [Mironov2017, Proposition 5].

For `n` independent respondents, `randomizedResponseSurveyLaw p x` is the product law
`PMF.pi (fun i => randomizedResponseLaw p (x i))`. It inherits both pure DP
(`differentiallyPrivate_randomizedResponseSurveyLaw`) and order-`α` RDP
(`renyiDifferentiallyPrivate_randomizedResponseSurveyLaw`) under `HammingAdjacent`. The expected
number of "Yes" answers is `n · (1 - p) + (2p - 1) · (number of true "Yes")`
(`sum_randomizedResponseSurveyLaw_mul_card`), so `randomizedResponseEstimator p` is unbiased for
the true fraction whenever `p ≠ 1 / 2` and `n ≠ 0` (`sum_randomizedResponseSurveyLaw_mul_estimator`)
and concentrates around the true fraction with Hoeffding tail
`2 exp (-2 n (2p - 1)² α²)` (`randomizedResponseSurveyLaw_toOuterMeasure_estimator_ge`) and
`(α, β)`-accuracy `√(ln (2 / β) / (2 n)) / |2p - 1|`
(`randomizedResponseSurveyLaw_toOuterMeasure_estimator_ge_sqrt`). Instantiating `p = (1 + ε) / 2`
for `0 ≤ ε < 1` recovers the Vadhan §1.5 bias `(1 ± ε) / 2` parameterization: exact
`(ln ((1 + ε) / (1 - ε)), 0)`-DP (`differentiallyPrivate_randomizedResponseSurveyLaw_half_add`),
explicit `(4 ε, 0)`-DP for
`0 ≤ ε ≤ 1 / 2` (`differentiallyPrivate_randomizedResponseSurveyLaw_half_add_linear`), and
additive error `√(ln (2 / β) / (2 n)) / ε = O(1 / (√n · ε))`
(`randomizedResponseSurveyLaw_half_add_toOuterMeasure_estimator_ge_sqrt`) [Vadhan2016, §1.5].

Specializing `p = 3 / 4` (`eval_randomizedResponse_eq_randomizedResponseLaw`,
`eval_randomizedResponseSurvey_eq_randomizedResponseSurveyLaw`) yields the two-fair-coin protocol
results: exact `(ln 3, 0)`-DP for a single respondent (`differentiallyPrivate_randomizedResponse`,
`differentiallyPrivate_randomizedResponse_iff`) [DworkRoth2014, Claim 3.5], `(ln 3, 0)`-DP for the
survey (`differentiallyPrivate_randomizedResponseSurvey`), order-`α` RDP
(`renyiDifferentiallyPrivate_randomizedResponse`,
`renyiDifferentiallyPrivate_randomizedResponseSurvey`), and unbiasedness of
`2 · (fraction of "Yes") - 1/2` (`sum_eval_randomizedResponseSurvey_mul_card`,
`sum_eval_randomizedResponseSurvey_mul_estimator`) [DworkRoth2014, §2.3].

## Main definitions

* `Cslib.Privacy.randomizedResponseEstimator?`: the estimator guarded against empty surveys
  and the fair-coin singularity; its non-singular theorem consumer is tracked in [#17934](https://github.com/cslib-community/cslib-frontier/issues/17934).
* `Cslib.Privacy.randomizedResponseLaw`: output distribution of binary randomized response with
  truthful probability `p ∈ [0, 1]` [Mironov2017, §VI-A; Vadhan2016, §1.5].
* `Cslib.Privacy.randomizedResponseSurveyLaw`: `n`-respondent independent product law with
  truthful probability `p ∈ [0, 1]`.
* `Cslib.Privacy.randomizedResponseEstimator`: debiased estimator of the true "Yes" fraction for
  truthful probability `p`.
* `Cslib.Privacy.randomizedResponse`: one respondent's two-fair-coin randomized response
  (`p = 3 / 4`).
* `Cslib.Privacy.randomizedResponseSurvey`: `n` independent respondents (`p = 3 / 4`).

## Main results

* `Cslib.Privacy.differentiallyPrivate_randomizedResponseLaw`,
  `Cslib.Privacy.differentiallyPrivate_randomizedResponseLaw_iff`: exact pure differential privacy
  `|ln (p / (1 - p))|` for arbitrary truthful probability `p ∈ (0, 1)`.
* `Cslib.Privacy.differentiallyPrivate_randomizedResponseSurveyLaw`,
  `Cslib.Privacy.renyiDifferentiallyPrivate_randomizedResponseSurveyLaw`: pure DP and order-`α` RDP
  of the general-bias `n`-respondent survey under `HammingAdjacent`.
* `Cslib.Privacy.sum_randomizedResponseSurveyLaw_mul_estimator`,
  `Cslib.Privacy.randomizedResponseSurveyLaw_toOuterMeasure_estimator_ge`,
  `Cslib.Privacy.randomizedResponseSurveyLaw_toOuterMeasure_estimator_ge_sqrt`: unbiasedness,
  Hoeffding tail, and `√(ln (2 / β) / (2 n)) / |2p - 1|` accuracy for general `p ≠ 1 / 2`.
* `Cslib.Privacy.differentiallyPrivate_randomizedResponseSurveyLaw_half_add`,
  `Cslib.Privacy.differentiallyPrivate_randomizedResponseSurveyLaw_half_add_linear`,
  `Cslib.Privacy.randomizedResponseSurveyLaw_half_add_toOuterMeasure_estimator_ge_sqrt`:
  the `p = (1 + ε) / 2` pure DP and `O(1 / (√n · ε))` accuracy bounds [Vadhan2016, §1.5].
* `Cslib.Privacy.renyiDifferentiallyPrivate_randomizedResponseLaw`,
  `Cslib.Privacy.renyiDifferentiallyPrivate_randomizedResponseLaw_iff`,
  `Cslib.Privacy.renyiDifferentiallyPrivate_randomizedResponseLaw_comp`: exact order-`α` (`1 < α`)
  Rényi differential privacy for arbitrary truthful probability `p ∈ (0, 1)`
  [Mironov2017, Proposition 5].
* `Cslib.Privacy.differentiallyPrivate_randomizedResponse`,
  `Cslib.Privacy.differentiallyPrivate_randomizedResponse_iff`: the two-fair-coin protocol is
  exactly `(ln 3, 0)`-private [DworkRoth2014, Claim 3.5].
* `Cslib.Privacy.differentiallyPrivate_randomizedResponseSurvey`: the survey is
  `(ln 3, 0)`-private for Hamming adjacency.
* `Cslib.Privacy.renyiDifferentiallyPrivate_randomizedResponse`,
  `Cslib.Privacy.renyiDifferentiallyPrivate_randomizedResponseSurvey`: `p = 3 / 4` specialization of
  order-`α` Rényi differential privacy [Mironov2017, Proposition 5].
* `Cslib.Privacy.sum_eval_randomizedResponseSurvey_mul_estimator`: the unbiased estimator for
  `p = 3 / 4`.

## References

* [DworkRoth2014]
* [Mironov2017]
* [Vadhan2016]
-/

open scoped ENNReal unitInterval

public section

namespace Cslib.Privacy

/-- Binary randomized response with truthful probability `p ∈ [0, 1]` [Mironov2017, §VI-A]:
outputs `truth` with probability `p` and `!truth` with probability `1 - p`. -/
noncomputable def randomizedResponseLaw (p : I) (truth : Bool) : PMF Bool :=
  (Probability.PMF.coin p).map fun truthful => if truthful then truth else !truth

/-- `randomizedResponseLaw p truth` assigns mass `p` to `truth` and `1 - p` to `!truth`. -/
theorem randomizedResponseLaw_apply (p : I) (truth answer : Bool) :
    randomizedResponseLaw p truth answer =
      if answer = truth then ENNReal.ofReal p else ENNReal.ofReal (1 - p) := by
  simp only [randomizedResponseLaw, PMF.map_apply, tsum_fintype, Fintype.sum_bool,
    Probability.PMF.coin_apply, ite_true, Bool.false_eq_true, ite_false]
  cases truth <;> cases answer <;> simp

/-- Binary randomized response with truthful probability `p ∈ (0, 1)` is
`(|ln (p / (1 - p))|, 0)`-differentially private for a single respondent whose datum may change
arbitrarily. -/
theorem differentiallyPrivate_randomizedResponseLaw {p : I} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) :
    DifferentiallyPrivate (fun _ _ => True) (randomizedResponseLaw p)
      |Real.log ((p : ℝ) / (1 - p))| 0 := by
  have hq0 : 0 < (1 : ℝ) - p := sub_pos.mpr hp1
  have h1 : (p : ℝ) / (1 - p) ≤ Real.exp |Real.log ((p : ℝ) / (1 - p))| :=
    (Real.log_le_iff_le_exp (div_pos hp0 hq0)).mp (le_abs_self _)
  have h2 : (1 - (p : ℝ)) / p ≤ Real.exp |Real.log ((p : ℝ) / (1 - p))| := by
    rw [← Real.log_le_iff_le_exp (div_pos hq0 hp0), ← inv_div (p : ℝ) (1 - p), Real.log_inv]
    exact neg_le_abs _
  have h1' : (p : ℝ) ≤ Real.exp |Real.log ((p : ℝ) / (1 - p))| * (1 - p) :=
    (div_le_iff₀ hq0).mp h1
  have h2' : 1 - (p : ℝ) ≤ Real.exp |Real.log ((p : ℝ) / (1 - p))| * p :=
    (div_le_iff₀ hp0).mp h2
  have hone : (1 : ℝ) ≤ Real.exp |Real.log ((p : ℝ) / (1 - p))| :=
    Real.one_le_exp (abs_nonneg _)
  refine DifferentiallyPrivate.of_apply_le fun x y _ r => ?_
  rw [randomizedResponseLaw_apply, randomizedResponseLaw_apply]
  split_ifs <;> ennreal_to_real <;> nlinarith

/-- `|ln (p / (1 - p))|` is optimal: for `p ∈ (0, 1)`, `randomizedResponseLaw p` is
`(ε, 0)`-differentially private against arbitrary bit changes if and only if
`|ln (p / (1 - p))| ≤ ε`. -/
theorem differentiallyPrivate_randomizedResponseLaw_iff {p : I} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {ε : ℝ} :
    DifferentiallyPrivate (fun _ _ => True) (randomizedResponseLaw p) ε 0 ↔
      |Real.log ((p : ℝ) / (1 - p))| ≤ ε := by
  refine ⟨fun h => ?_, fun h => (differentiallyPrivate_randomizedResponseLaw hp0 hp1).mono h le_rfl⟩
  have hq0 : 0 < (1 : ℝ) - p := sub_pos.mpr hp1
  have htrue := DifferentiallyPrivate.iff_apply_le.mp h (x := true) (y := false) trivial true
  have hfalse := DifferentiallyPrivate.iff_apply_le.mp h (x := true) (y := false) trivial false
  simp only [randomizedResponseLaw_apply, ite_true, Bool.true_eq_false, ite_false] at htrue hfalse
  ennreal_to_real at htrue hfalse
  have h1 : Real.log ((p : ℝ) / (1 - p)) ≤ ε :=
    (Real.log_le_iff_le_exp (div_pos hp0 hq0)).mpr ((div_le_iff₀ hq0).mpr htrue)
  have h2 : -Real.log ((p : ℝ) / (1 - p)) ≤ ε := by
    rw [← Real.log_inv, inv_div]
    exact (Real.log_le_iff_le_exp (div_pos hq0 hp0)).mpr ((div_le_iff₀ hp0).mpr hfalse)
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- The `n`-respondent binary randomized-response survey with truthful probability `p ∈ [0, 1]`:
each respondent independently applies `randomizedResponseLaw p` to their own bit. -/
noncomputable def randomizedResponseSurveyLaw (p : I) {n : ℕ} (x : Fin n → Bool) :
    PMF (Fin n → Bool) :=
  Probability.PMF.pi fun i => randomizedResponseLaw p (x i)

/-- The output mass of `randomizedResponseSurveyLaw p x` factors across the `n` respondents. -/
theorem randomizedResponseSurveyLaw_apply (p : I) {n : ℕ} (x answers : Fin n → Bool) :
    randomizedResponseSurveyLaw p x answers = ∏ i, randomizedResponseLaw p (x i) (answers i) :=
  Probability.PMF.pi_apply _ _

/-- The `n`-respondent randomized-response survey with truthful probability `p ∈ (0, 1)` is
`(|ln (p / (1 - p))|, 0)`-differentially private for Hamming adjacency. -/
theorem differentiallyPrivate_randomizedResponseSurveyLaw {p : I} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (n : ℕ) :
    DifferentiallyPrivate HammingAdjacent (randomizedResponseSurveyLaw p (n := n))
      |Real.log ((p : ℝ) / (1 - p))| 0 :=
  DifferentiallyPrivate.pi (abs_nonneg _) fun _ =>
    differentiallyPrivate_randomizedResponseLaw hp0 hp1

/-- The debiased estimator of the true fraction of "Yes" answers from `n` randomized responses
with truthful probability `p`: `((fraction of "Yes" answers) - (1 - p)) / (2p - 1)`.
This raw expression uses total division and has statistical meaning only for a nonempty survey
with `p ≠ 1/2`. Use `randomizedResponseEstimator?` to check those conditions. -/
@[expose] noncomputable def randomizedResponseEstimator (p : I) {n : ℕ}
    (answers : Fin n → Bool) : ℝ :=
  ((Finset.univ.filter fun i => answers i = true).card / n - (1 - (p : ℝ))) / (2 * (p : ℝ) - 1)

/-- Return no estimate on an empty survey or when responses contain no signal. -/
@[expose]
noncomputable def randomizedResponseEstimator? (p : I) {n : ℕ}
    (answers : Fin n → Bool) : Option ℝ :=
  if 0 < n ∧ (p : ℝ) ≠ 1 / 2 then some (randomizedResponseEstimator p answers) else none

/-- The expected number of "Yes" answers under `randomizedResponseSurveyLaw p x` is
`n · (1 - p) + (2p - 1) · (number of true "Yes")`. -/
theorem sum_randomizedResponseSurveyLaw_mul_card (p : I) {n : ℕ} (x : Fin n → Bool) :
    ∑ answers, (randomizedResponseSurveyLaw p x answers).toReal *
        (Finset.univ.filter fun i => answers i = true).card =
      n * (1 - (p : ℝ)) + (2 * (p : ℝ) - 1) * (Finset.univ.filter fun i => x i = true).card := by
  have hcard (a : Fin n → Bool) : ((Finset.univ.filter fun i => a i = true).card : ℝ) =
      ∑ i, if a i = true then 1 else 0 := by
    simp [Finset.sum_boole]
  simp only [hcard, randomizedResponseSurveyLaw]
  rw [Probability.PMF.sum_pi_mul_sum (fun i => randomizedResponseLaw p (x i))
    (fun _ b => if b = true then (1 : ℝ) else 0)]
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_zero, add_zero,
    randomizedResponseLaw_apply]
  rw [show (n : ℝ) * (1 - (p : ℝ)) +
        (2 * (p : ℝ) - 1) * ∑ i, (if x i = true then (1 : ℝ) else 0) =
      ∑ i, ((1 - (p : ℝ)) + (2 * (p : ℝ) - 1) * (if x i = true then (1 : ℝ) else 0)) by
        sum_ring [Fintype.card_fin]]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases x i
  · simp only [Bool.true_eq_false, Bool.false_eq_true, ite_false, mul_zero, add_zero,
      ENNReal.toReal_ofReal (sub_nonneg.mpr p.property.2)]
  · simp only [ite_true, mul_one, ENNReal.toReal_ofReal p.property.1]
    ring

/-- For any truthful probability `p ≠ 1 / 2` and `n ≠ 0`, `randomizedResponseEstimator p` is an
unbiased estimator of the true fraction of "Yes" respondents. -/
theorem sum_randomizedResponseSurveyLaw_mul_estimator {p : I} (hp : (p : ℝ) ≠ 1 / 2) {n : ℕ}
    (hn : n ≠ 0) (x : Fin n → Bool) :
    ∑ answers, (randomizedResponseSurveyLaw p x answers).toReal *
        randomizedResponseEstimator p answers =
      (Finset.univ.filter fun i => x i = true).card / n := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hbias : 2 * (p : ℝ) - 1 ≠ 0 := fun h => hp (by linarith)
  set μ := randomizedResponseSurveyLaw p x
  calc ∑ answers, (μ answers).toReal * randomizedResponseEstimator p answers
      = (1 / ((n : ℝ) * (2 * (p : ℝ) - 1))) *
            ∑ answers, (μ answers).toReal *
              (Finset.univ.filter fun i => answers i = true).card -
          ((1 - (p : ℝ)) / (2 * (p : ℝ) - 1)) * ∑ answers, (μ answers).toReal := by
            simp only [randomizedResponseEstimator]
            sum_ring [sub_div, div_div, mul_sub]
    _ = (Finset.univ.filter fun i => x i = true).card / n := by
        rw [sum_randomizedResponseSurveyLaw_mul_card, Probability.PMF.sum_toReal]
        field_simp [hn', hbias]
        ring

/-- Two-sided Hoeffding concentration bound for `randomizedResponseEstimator p`: for `p ≠ 1 / 2`,
`n ≠ 0`, and `α ≥ 0`, the estimate deviates from the true "Yes" fraction by at least `α` with
probability at most `2 exp (-2 n (2p - 1)² α²)`. -/
theorem randomizedResponseSurveyLaw_toOuterMeasure_estimator_ge {p : I} (hp : (p : ℝ) ≠ 1 / 2)
    {n : ℕ} (hn : n ≠ 0) (x : Fin n → Bool) {α : ℝ} (hα : 0 ≤ α) :
    (randomizedResponseSurveyLaw p x).toOuterMeasure
        {answers | α ≤ |randomizedResponseEstimator p answers -
          (Finset.univ.filter fun i => x i = true).card / n|} ≤
      ENNReal.ofReal (2 * Real.exp (-2 * n * (2 * (p : ℝ) - 1) ^ 2 * α ^ 2)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hbias : 2 * (p : ℝ) - 1 ≠ 0 := fun h => hp (by linarith)
  have hbias_pos : 0 < |2 * (p : ℝ) - 1| := abs_pos.mpr hbias
  rw [ENNReal.le_ofReal_iff_toReal_le (Probability.PMF.toOuterMeasure_ne_top _ _) (by positivity)]
  have hmean :
      ∑ i : Fin n, ∑ b : Bool, (randomizedResponseLaw p (x i) b).toReal *
          (if b = true then (1 : ℝ) else 0) =
        n * (1 - (p : ℝ)) +
          (2 * (p : ℝ) - 1) * (Finset.univ.filter fun i => x i = true).card := by
    rw [← Probability.PMF.sum_pi_mul_sum]
    simpa only [randomizedResponseSurveyLaw, Finset.sum_boole] using
      sum_randomizedResponseSurveyLaw_mul_card p x
  have hevent :
      {answers : Fin n → Bool | α ≤ |randomizedResponseEstimator p answers -
        (Finset.univ.filter fun i => x i = true).card / n|} =
      {answers : Fin n → Bool |
        (Fintype.card (Fin n) : ℝ) * (α * |2 * (p : ℝ) - 1|) ≤
          |(∑ i : Fin n, if answers i = true then (1 : ℝ) else 0) -
            ∑ i : Fin n, ∑ b : Bool, (randomizedResponseLaw p (x i) b).toReal *
              (if b = true then (1 : ℝ) else 0)|} := by
    ext answers
    have hsum :
        (∑ i : Fin n, if answers i = true then (1 : ℝ) else 0) -
          (n * (1 - (p : ℝ)) +
            (2 * (p : ℝ) - 1) * (Finset.univ.filter fun i => x i = true).card) =
        (n : ℝ) * (2 * (p : ℝ) - 1) *
          (randomizedResponseEstimator p answers -
            (Finset.univ.filter fun i => x i = true).card / n) := by
      simp only [Finset.sum_boole, randomizedResponseEstimator]
      rw [mul_assoc, mul_sub (2 * (p : ℝ) - 1), mul_div_cancel₀ _ hbias]
      field_simp [hn'.ne']
      ring
    simp only [Set.mem_ofPred_eq, hmean, hsum, Fintype.card_fin, abs_mul, abs_of_pos hn']
    rw [show (n : ℝ) * (α * |2 * (p : ℝ) - 1|) = (n : ℝ) * |2 * (p : ℝ) - 1| * α by ring]
    exact (mul_le_mul_iff_right₀ (mul_pos hn' hbias_pos)).symm
  rw [hevent, randomizedResponseSurveyLaw]
  refine (Probability.PMF.pi_sum_abs_sub_mean_ge_card_mul
    (fun i => randomizedResponseLaw p (x i))
    (fun _ b => if b = true then (1 : ℝ) else 0)
    (fun _ b _ => by cases b <;> simp)
    (mul_nonneg hα (abs_nonneg _))).trans_eq ?_
  simp only [Fintype.card_fin, mul_pow, sq_abs]
  ring_nf

/-- High-probability additive accuracy for `randomizedResponseEstimator p`: for `p ≠ 1 / 2`,
`n ≠ 0`, and `0 < β ≤ 2`, the estimator has additive error at least
`√(ln (2 / β) / (2 n)) / |2p - 1|` with probability at most `β`. -/
theorem randomizedResponseSurveyLaw_toOuterMeasure_estimator_ge_sqrt {p : I}
    (hp : (p : ℝ) ≠ 1 / 2) {n : ℕ} (hn : n ≠ 0) (x : Fin n → Bool) {β : ℝ} (hβ : 0 < β)
    (hβ2 : β ≤ 2) :
    (randomizedResponseSurveyLaw p x).toOuterMeasure
        {answers | Real.sqrt (Real.log (2 / β) / (2 * n)) / |2 * (p : ℝ) - 1| ≤
          |randomizedResponseEstimator p answers -
            (Finset.univ.filter fun i => x i = true).card / n|} ≤
      ENNReal.ofReal β := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hbias : 2 * (p : ℝ) - 1 ≠ 0 := fun h => hp (by linarith)
  have hlog : 0 ≤ Real.log (2 / β) := Real.log_nonneg ((one_le_div hβ).mpr hβ2)
  have hrad : 0 ≤ Real.log (2 / β) / (2 * n) := by positivity
  refine (randomizedResponseSurveyLaw_toOuterMeasure_estimator_ge hp hn x (by positivity)).trans_eq
    ?_
  congr 1
  rw [div_pow, Real.sq_sqrt hrad, sq_abs]
  have hexp :
      -2 * (n : ℝ) * (2 * (p : ℝ) - 1) ^ 2 *
        (Real.log (2 / β) / (2 * n) / (2 * (p : ℝ) - 1) ^ 2) = -Real.log (2 / β) := by
    field_simp [hn'.ne', hbias]
  rw [hexp, Real.exp_neg, Real.exp_log (div_pos two_pos hβ)]
  field_simp [hβ.ne']

/-- The `n`-respondent survey with Vadhan's bias `p = (1 + ε) / 2` (`0 ≤ ε < 1`) is
`(ln ((1 + ε) / (1 - ε)), 0)`-differentially private for Hamming adjacency [Vadhan2016, §1.5]. -/
theorem differentiallyPrivate_randomizedResponseSurveyLaw_half_add {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε < 1) (n : ℕ) :
    DifferentiallyPrivate HammingAdjacent
      (randomizedResponseSurveyLaw ⟨(1 + ε) / 2, by constructor <;> linarith⟩ (n := n))
      (Real.log ((1 + ε) / (1 - ε))) 0 := by
  have h := differentiallyPrivate_randomizedResponseSurveyLaw
    (p := ⟨(1 + ε) / 2, by constructor <;> linarith⟩) (by linarith) (by linarith) n
  have hdiv : ((1 + ε) / 2) / (1 - (1 + ε) / 2) = (1 + ε) / (1 - ε) := by
    rw [show (1 : ℝ) - (1 + ε) / 2 = (1 - ε) / 2 by ring, div_div_div_cancel_right₀ two_ne_zero]
  have hratio : 1 ≤ (1 + ε) / (1 - ε) := (one_le_div (sub_pos.mpr hε1)).mpr (by linarith)
  simpa only [Subtype.coe_mk, hdiv, abs_of_nonneg (Real.log_nonneg hratio)] using h

/-- Explicit `O(ε)` pure-privacy bound for the `p = (1 + ε) / 2` survey: for `0 ≤ ε ≤ 1 / 2`,
`(1 + ε) / (1 - ε) ≤ 1 + 4 ε ≤ exp (4 ε)`, so the survey is `(4 ε, 0)`-differentially private
under Hamming adjacency [Vadhan2016, §1.5]. -/
theorem differentiallyPrivate_randomizedResponseSurveyLaw_half_add_linear {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1 / 2) (n : ℕ) :
    DifferentiallyPrivate HammingAdjacent
      (randomizedResponseSurveyLaw ⟨(1 + ε) / 2, by constructor <;> linarith⟩ (n := n))
      (4 * ε) 0 := by
  refine (differentiallyPrivate_randomizedResponseSurveyLaw_half_add hε0 (by linarith) n).mono ?_
    le_rfl
  have hpos : 0 < (1 + ε) / (1 - ε) := div_pos (by linarith) (by linarith)
  have hsub : (1 + ε) / (1 - ε) - 1 ≤ 4 * ε := by
    rw [div_sub_one (by linarith : (1 : ℝ) - ε ≠ 0), div_le_iff₀ (by linarith : (0 : ℝ) < 1 - ε)]
    nlinarith
  exact (Real.log_le_sub_one_of_pos hpos).trans hsub

/-- High-probability `O(1 / (√n · ε))` additive accuracy for the `p = (1 + ε) / 2` survey
(`0 < ε ≤ 1`, `n ≠ 0`, `0 < β ≤ 2`): `randomizedResponseEstimator` deviates from the true "Yes"
fraction by at least `√(ln (2 / β) / (2 n)) / ε` with probability at most `β`
[Vadhan2016, §1.5]. -/
theorem randomizedResponseSurveyLaw_half_add_toOuterMeasure_estimator_ge_sqrt {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) {n : ℕ} (hn : n ≠ 0) (x : Fin n → Bool) {β : ℝ} (hβ : 0 < β)
    (hβ2 : β ≤ 2) :
    (randomizedResponseSurveyLaw ⟨(1 + ε) / 2, by constructor <;> linarith⟩ x).toOuterMeasure
        {answers | Real.sqrt (Real.log (2 / β) / (2 * n)) / ε ≤
          |randomizedResponseEstimator ⟨(1 + ε) / 2, by constructor <;> linarith⟩ answers -
            (Finset.univ.filter fun i => x i = true).card / n|} ≤
      ENNReal.ofReal β := by
  have h := randomizedResponseSurveyLaw_toOuterMeasure_estimator_ge_sqrt
    (p := ⟨(1 + ε) / 2, by constructor <;> linarith⟩) (by dsimp; linarith) hn x hβ hβ2
  have hbias : |2 * ((1 + ε) / 2) - 1| = ε := by
    rw [show 2 * ((1 + ε) / 2) - 1 = ε by ring, abs_of_pos hε0]
  simpa only [Subtype.coe_mk, hbias] using h

/-- Randomized response [DworkRoth2014, §3.2]: flip a coin; on tails (`truthful = true`) answer
truthfully, and on heads answer with a second fair coin. -/
noncomputable def randomizedResponse (truth : Bool) : ProbComp Bool := do
  let truthful ← ProbComp.uniform Bool
  if truthful then return truth else ProbComp.uniform Bool

/-- Randomized response agrees with the truth with probability `3/4`. -/
theorem eval_randomizedResponse_apply (truth answer : Bool) :
    ProbComp.eval (randomizedResponse truth) answer = if answer = truth then 3 / 4 else 1 / 4 := by
  simp only [randomizedResponse, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_apply,
    tsum_fintype, Fintype.sum_bool, Probability.PMF.uniformOfFintype_apply, Fintype.card_bool,
    ite_true, Bool.false_eq_true, ite_false, ProbComp.eval_pure, PMF.pure_apply]
  have h1 : (2 : ℝ≥0∞)⁻¹ * 2⁻¹ = 4⁻¹ := by
    rw [← ENNReal.mul_inv (by simp) (by simp)]; norm_num
  have h3 : (2 : ℝ≥0∞)⁻¹ + 4⁻¹ = 3 / 4 := by
    ennreal_to_real
    norm_num
  cases truth <;> cases answer <;> simp [h1, h3]

/-- The two-fair-coin protocol `randomizedResponse` has output law
`randomizedResponseLaw (3 / 4)`. -/
theorem eval_randomizedResponse_eq_randomizedResponseLaw (truth : Bool) :
    ProbComp.eval (randomizedResponse truth) =
      randomizedResponseLaw ⟨3 / 4, by norm_num, by norm_num⟩ truth := by
  ext answer
  rw [eval_randomizedResponse_apply, randomizedResponseLaw_apply]
  split_ifs <;> ennreal_to_real
  norm_num

/-- `ln 3` is optimal: randomized response is `(ε, 0)`-differentially private exactly when
`ln 3 ≤ ε`. -/
theorem differentiallyPrivate_randomizedResponse_iff {ε : ℝ} :
    DifferentiallyPrivate (fun _ _ => True) (fun truth => ProbComp.eval (randomizedResponse truth))
      ε 0 ↔ Real.log 3 ≤ ε := by
  have hfun : (fun truth => ProbComp.eval (randomizedResponse truth)) =
      randomizedResponseLaw ⟨3 / 4, by norm_num, by norm_num⟩ :=
    funext eval_randomizedResponse_eq_randomizedResponseLaw
  have hlog : |Real.log ((3 / 4 : ℝ) / (1 - 3 / 4))| = Real.log 3 := by
    rw [show (3 / 4 : ℝ) / (1 - 3 / 4) = 3 by norm_num,
      abs_of_nonneg (Real.log_nonneg (by norm_num))]
  rw [hfun, differentiallyPrivate_randomizedResponseLaw_iff (by norm_num) (by norm_num)]
  simp only [hlog]

/-- Randomized response is `(ln 3, 0)`-differentially private for a single respondent, whose
datum may change arbitrarily [DworkRoth2014, Claim 3.5]. -/
theorem differentiallyPrivate_randomizedResponse :
    DifferentiallyPrivate (fun _ _ => True) (fun truth => ProbComp.eval (randomizedResponse truth))
      (Real.log 3) 0 :=
  differentiallyPrivate_randomizedResponse_iff.mpr le_rfl

/-- The survey in which each of `n` respondents independently applies randomized response to
their own answer. -/
noncomputable def randomizedResponseSurvey {n : ℕ} (x : Fin n → Bool) : ProbComp (Fin n → Bool) :=
  OracleComp.pi fun i => randomizedResponse (x i)

/-- The survey's answers are independent randomized responses. -/
theorem eval_randomizedResponseSurvey {n : ℕ} (x : Fin n → Bool) :
    ProbComp.eval (randomizedResponseSurvey x) =
      Probability.PMF.pi fun i => ProbComp.eval (randomizedResponse (x i)) :=
  ProbComp.eval_pi _

/-- The two-fair-coin survey has output law `randomizedResponseSurveyLaw (3 / 4)`. -/
theorem eval_randomizedResponseSurvey_eq_randomizedResponseSurveyLaw {n : ℕ} (x : Fin n → Bool) :
    ProbComp.eval (randomizedResponseSurvey x) =
      randomizedResponseSurveyLaw ⟨3 / 4, by norm_num, by norm_num⟩ x := by
  simp only [eval_randomizedResponseSurvey, randomizedResponseSurveyLaw,
    eval_randomizedResponse_eq_randomizedResponseLaw]

/-- The randomized-response survey is `(ln 3, 0)`-differentially private for Hamming
adjacency. -/
theorem differentiallyPrivate_randomizedResponseSurvey (n : ℕ) :
    DifferentiallyPrivate HammingAdjacent
      (fun x : Fin n → Bool => ProbComp.eval (randomizedResponseSurvey x)) (Real.log 3) 0 := by
  simp only [eval_randomizedResponseSurvey]
  exact DifferentiallyPrivate.pi (M := fun _ truth => ProbComp.eval (randomizedResponse truth))
    (Real.log_nonneg (by norm_num)) fun _ => differentiallyPrivate_randomizedResponse

private lemma ofReal_mul_div_rpow_sub_one {a b α : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ENNReal.ofReal a * (ENNReal.ofReal a / ENNReal.ofReal b) ^ (α - 1) =
      ENNReal.ofReal (a ^ α * b ^ (1 - α)) := by
  rw [← ENNReal.ofReal_div_of_pos hb, ENNReal.ofReal_rpow_of_pos (div_pos ha hb),
    ← ENNReal.ofReal_mul ha.le]
  congr 1
  have hpow : a * a ^ (α - 1) = a ^ α := by
    simpa only [Real.rpow_one, add_sub_cancel] using (Real.rpow_add ha 1 (α - 1)).symm
  rw [Real.div_rpow ha.le hb.le, div_eq_mul_inv, ← Real.rpow_neg hb.le,
    show -(α - 1) = 1 - α by ring, ← mul_assoc, hpow]

private theorem renyiMoment_randomizedResponseLaw_ne {p : I} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {α : ℝ} {x y : Bool} (hxy : x ≠ y) :
    Probability.renyiMoment α (randomizedResponseLaw p x) (randomizedResponseLaw p y) =
      ENNReal.ofReal ((p : ℝ) ^ α * (1 - p) ^ (1 - α) + (1 - p) ^ α * (p : ℝ) ^ (1 - α)) := by
  have hq0 : 0 < (1 : ℝ) - p := sub_pos.mpr hp1
  have h1 := ofReal_mul_div_rpow_sub_one (α := α) hp0 hq0
  have h2 := ofReal_mul_div_rpow_sub_one (α := α) hq0 hp0
  have hnn1 : 0 ≤ (p : ℝ) ^ α * (1 - p) ^ (1 - α) := by positivity
  have hnn2 : 0 ≤ (1 - p : ℝ) ^ α * (p : ℝ) ^ (1 - α) := by positivity
  rw [Probability.renyiMoment, tsum_fintype, Fintype.sum_bool]
  cases x <;> cases y <;> try exact absurd rfl hxy
  · simp only [randomizedResponseLaw_apply, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      h1, h2]
    rw [← ENNReal.ofReal_add hnn2 hnn1]
    exact congrArg ENNReal.ofReal (add_comm _ _)
  · simp only [randomizedResponseLaw_apply, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      h1, h2]
    rw [← ENNReal.ofReal_add hnn1 hnn2]

/-- Binary randomized response with truthful probability `p ∈ (0, 1)` satisfies
`(α, log (p ^ α · (1 - p) ^ (1 - α) + (1 - p) ^ α · p ^ (1 - α)) / (α - 1))`-Rényi differential
privacy for every finite order `1 < α` [Mironov2017, Proposition 5]. -/
theorem renyiDifferentiallyPrivate_randomizedResponseLaw {p : I} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {α : ℝ} (hα : 1 < α) :
    RenyiDifferentiallyPrivate (fun _ _ => True) (randomizedResponseLaw p) α
      (Real.log ((p : ℝ) ^ α * (1 - p) ^ (1 - α) + (1 - p) ^ α * (p : ℝ) ^ (1 - α)) /
        (α - 1)) := by
  set M : ℝ := (p : ℝ) ^ α * (1 - p) ^ (1 - α) + (1 - p) ^ α * (p : ℝ) ^ (1 - α)
  have hM1 : 1 ≤ M := ENNReal.one_le_ofReal.mp <| by
    simpa only [renyiMoment_randomizedResponseLaw_ne hp0 hp1 (by decide : true ≠ false)] using
      Probability.PMF.one_le_renyiMoment hα
        (randomizedResponseLaw p true) (randomizedResponseLaw p false)
  have hε_nn : 0 ≤ Real.log M / (α - 1) := div_nonneg (Real.log_nonneg hM1) (sub_pos.mpr hα).le
  refine ⟨hα, hε_nn, fun x y _ => ?_⟩
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · rw [Probability.PMF.renyiDiv_le_ofReal_iff hα _ _ hε_nn,
      renyiMoment_randomizedResponseLaw_ne hp0 hp1 hxy,
      mul_div_cancel₀ _ (sub_pos.mpr hα).ne', Real.exp_log (zero_lt_one.trans_le hM1)]

/-- Exactness of Mironov's binary randomized response RDP bound [Mironov2017, Proposition 5]:
for `p ∈ (0, 1)`, `randomizedResponseLaw p` is `(α, ε)`-Rényi differentially private against
arbitrary bit changes if and only if `1 < α` and
`log (p ^ α · (1 - p) ^ (1 - α) + (1 - p) ^ α · p ^ (1 - α)) / (α - 1) ≤ ε`. -/
theorem renyiDifferentiallyPrivate_randomizedResponseLaw_iff {p : I} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {α ε : ℝ} :
    RenyiDifferentiallyPrivate (fun _ _ => True) (randomizedResponseLaw p) α ε ↔
      1 < α ∧
        Real.log ((p : ℝ) ^ α * (1 - p) ^ (1 - α) + (1 - p) ^ α * (p : ℝ) ^ (1 - α)) /
          (α - 1) ≤ ε := by
  refine ⟨fun h => ⟨h.order, ?_⟩, fun ⟨hα, hε⟩ =>
    (renyiDifferentiallyPrivate_randomizedResponseLaw hp0 hp1 hα).mono hε⟩
  set M : ℝ := (p : ℝ) ^ α * (1 - p) ^ (1 - α) + (1 - p) ^ α * (p : ℝ) ^ (1 - α)
  have hq0 : 0 < (1 : ℝ) - p := sub_pos.mpr hp1
  have hM0 : 0 < M := by positivity
  have hmom := (Probability.PMF.renyiDiv_le_ofReal_iff h.order _ _ h.budget).mp
    (h.bound (x := true) (y := false) trivial)
  rw [renyiMoment_randomizedResponseLaw_ne hp0 hp1 (by decide : true ≠ false),
    ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le] at hmom
  rw [div_le_iff₀ (sub_pos.mpr h.order), mul_comm ε (α - 1)]
  exact (Real.log_le_iff_le_exp hM0).mpr hmom

/-- **Mironov's binary randomized response RDP bound** [Mironov2017, Proposition 5]: for any
binary predicate `f : D → Bool`, any adjacency relation `Adj`, any truthful probability
`p ∈ (0, 1)`, and every finite order `1 < α`, applying `randomizedResponseLaw p` to `f` satisfies
`(α, log (p ^ α · (1 - p) ^ (1 - α) + (1 - p) ^ α · p ^ (1 - α)) / (α - 1))`-Rényi differential
privacy. -/
theorem renyiDifferentiallyPrivate_randomizedResponseLaw_comp {D : Type*} (Adj : D → D → Prop)
    (f : D → Bool) {p : I} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) {α : ℝ} (hα : 1 < α) :
    RenyiDifferentiallyPrivate Adj (fun x => randomizedResponseLaw p (f x)) α
      (Real.log ((p : ℝ) ^ α * (1 - p) ^ (1 - α) + (1 - p) ^ α * (p : ℝ) ^ (1 - α)) /
        (α - 1)) :=
  let h := renyiDifferentiallyPrivate_randomizedResponseLaw hp0 hp1 hα
  ⟨h.order, h.budget, fun _ _ _ => h.bound trivial⟩

/-- The `n`-respondent randomized-response survey with truthful probability `p ∈ (0, 1)` satisfies
the same order-`α` Rényi differential privacy bound under `HammingAdjacent` for every `1 < α`. -/
theorem renyiDifferentiallyPrivate_randomizedResponseSurveyLaw {p : I} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (n : ℕ) {α : ℝ} (hα : 1 < α) :
    RenyiDifferentiallyPrivate HammingAdjacent (randomizedResponseSurveyLaw p (n := n)) α
      (Real.log ((p : ℝ) ^ α * (1 - p) ^ (1 - α) + (1 - p) ^ α * (p : ℝ) ^ (1 - α)) /
        (α - 1)) :=
  RenyiDifferentiallyPrivate.pi hα
    (renyiDifferentiallyPrivate_randomizedResponseLaw hp0 hp1 hα).budget
    fun _ => renyiDifferentiallyPrivate_randomizedResponseLaw hp0 hp1 hα

/-- The two-fair-coin protocol `randomizedResponse` satisfies
`(α, log ((3 / 4) · 3 ^ (α - 1) + (1 / 4) · 3 ^ (1 - α)) / (α - 1))`-Rényi differential privacy
for every finite order `1 < α` (the `p = 3 / 4` specialization of [Mironov2017, Proposition 5]). -/
theorem renyiDifferentiallyPrivate_randomizedResponse {α : ℝ} (hα : 1 < α) :
    RenyiDifferentiallyPrivate (fun _ _ => True)
      (fun truth => ProbComp.eval (randomizedResponse truth)) α
      (Real.log ((3 / 4) * (3 : ℝ) ^ (α - 1) + (1 / 4) * (3 : ℝ) ^ (1 - α)) / (α - 1)) := by
  have h := renyiDifferentiallyPrivate_randomizedResponseLaw
    (p := ⟨3 / 4, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) hα
  have hfun : (fun truth => ProbComp.eval (randomizedResponse truth)) =
      randomizedResponseLaw ⟨3 / 4, by norm_num, by norm_num⟩ :=
    funext eval_randomizedResponse_eq_randomizedResponseLaw
  have hterm1 : ((3 / 4 : ℝ) ^ α) * (1 - 3 / 4 : ℝ) ^ (1 - α) = (3 / 4) * (3 : ℝ) ^ (α - 1) := by
    rw [show (1 - 3 / 4 : ℝ) = 1 / 4 by norm_num,
      show (3 / 4 : ℝ) = 3 * (1 / 4) by norm_num,
      Real.mul_rpow (by norm_num) (by norm_num), mul_assoc,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 4), add_sub_cancel, Real.rpow_one,
      show (3 : ℝ) ^ α = 3 * (3 : ℝ) ^ (α - 1) by
        simpa only [Real.rpow_one, add_sub_cancel] using
          (Real.rpow_add (by norm_num : (0 : ℝ) < 3) 1 (α - 1))]
    ring
  have hterm2 : (1 - 3 / 4 : ℝ) ^ α * (3 / 4 : ℝ) ^ (1 - α) = (1 / 4) * (3 : ℝ) ^ (1 - α) := by
    rw [show (1 - 3 / 4 : ℝ) = 1 / 4 by norm_num,
      show (3 / 4 : ℝ) = 3 * (1 / 4) by norm_num,
      Real.mul_rpow (by norm_num) (by norm_num), mul_left_comm,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 4), add_sub_cancel, Real.rpow_one]
    ring
  rw [hfun]
  simpa only [Subtype.coe_mk, hterm1, hterm2] using h

/-- The `n`-respondent randomized-response survey satisfies the same order-`α` Rényi differential
privacy bound under `HammingAdjacent` for every `1 < α`. -/
theorem renyiDifferentiallyPrivate_randomizedResponseSurvey (n : ℕ) {α : ℝ} (hα : 1 < α) :
    RenyiDifferentiallyPrivate HammingAdjacent
      (fun x : Fin n → Bool => ProbComp.eval (randomizedResponseSurvey x)) α
      (Real.log ((3 / 4) * (3 : ℝ) ^ (α - 1) + (1 / 4) * (3 : ℝ) ^ (1 - α)) / (α - 1)) := by
  simp only [eval_randomizedResponseSurvey]
  exact RenyiDifferentiallyPrivate.pi (M := fun _ truth => ProbComp.eval (randomizedResponse truth))
    hα (renyiDifferentiallyPrivate_randomizedResponse hα).budget
    fun _ => renyiDifferentiallyPrivate_randomizedResponse hα

/-- The expected number of "Yes" answers is `n / 4 + (number of true "Yes") / 2`
[DworkRoth2014, §2.3]. -/
theorem sum_eval_randomizedResponseSurvey_mul_card {n : ℕ} (x : Fin n → Bool) :
    ∑ answers, (ProbComp.eval (randomizedResponseSurvey x) answers).toReal *
        (Finset.univ.filter fun i => answers i = true).card =
      n / 4 + (Finset.univ.filter fun i => x i = true).card / 2 := by
  rw [eval_randomizedResponseSurvey_eq_randomizedResponseSurveyLaw,
    sum_randomizedResponseSurveyLaw_mul_card]
  dsimp only [Subtype.coe_mk]
  ring

/-- The estimator `2 · (fraction of "Yes" answers) - 1/2` is unbiased for the fraction of
respondents whose true answer is "Yes" [DworkRoth2014, §2.3]. -/
theorem sum_eval_randomizedResponseSurvey_mul_estimator {n : ℕ} (hn : n ≠ 0) (x : Fin n → Bool) :
    ∑ answers, (ProbComp.eval (randomizedResponseSurvey x) answers).toReal *
        (2 * ((Finset.univ.filter fun i => answers i = true).card / n) - 1 / 2) =
      (Finset.univ.filter fun i => x i = true).card / n := by
  rw [eval_randomizedResponseSurvey_eq_randomizedResponseSurveyLaw]
  have h := sum_randomizedResponseSurveyLaw_mul_estimator
    (p := ⟨3 / 4, by norm_num, by norm_num⟩) (by norm_num) hn x
  refine (Finset.sum_congr rfl fun answers _ => ?_).trans h
  dsimp only [randomizedResponseEstimator, Subtype.coe_mk]
  ring

end Cslib.Privacy
