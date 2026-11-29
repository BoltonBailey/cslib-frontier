/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.OnlineLearning.FTRL
public import CslibFrontier.MachineLearning.OnlineLearning.Hedge
import CslibFrontier.Probability.Divergence
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Entropic follow the regularized leader and Hedge

Over the finite probability simplex `simplex ι = {p : ι → ℝ | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}`,
negative Shannon entropy in nats `negEntropy p = ∑ i, p i * Real.log (p i)` (with `0 * log 0 = 0`)
is `1`-strongly convex with respect to the `ℓ¹` norm `v ↦ ∑ i, |v i|`
(`strongConvexOnWrt_negEntropy`), proved directly from Pinsker's inequality
`Cslib.Probability.PMF.two_mul_dist_sq_le_sum_mul_log_div` applied to `(p, m)` and `(q, m)` at
the convex combination `m = a • p + b • q`, requiring no strict-positivity boundary assumption.

With linear losses `p ↦ ∑ i, p i * loss t i` and entropic regularizers `p ↦ negEntropy p / η t`
(`η t > 0`), the unique FTRL minimizer over `simplex ι` is explicitly the exponential-weights
distribution `entropicFTRLProb η loss t i = exp (-η t ∑ s < t, loss s i) / Z t`
(`isTimeVaryingFTRL_entropic_iff`), proved directly from Gibbs' inequality
`Cslib.Probability.PMF.sum_mul_log_div_nonneg` and its equality case
`Cslib.Probability.PMF.sum_mul_log_div_eq_zero_iff`. For a constant learning rate `η > 0`, this
recovers `Experts.prob (Experts.hedgeFactor η) loss` (`entropicFTRLProb_const_eq_hedge`,
`isFTRL_hedge_iff`).

Applying the FTRL regret bounds with `ℓ¹`-norm strong convexity (`σ = 1`) and `ℓ∞`-bounded losses
`|loss t i| ≤ L` yields:
* `hedge_regret_le_of_ftrl`: for any `η > 0`, regret against every `u ∈ simplex ι` is at most
  `log n / η + η * T * L ^ 2 / 2` (with no `η ≤ 1` cap).
* `hedge_regret_le_sqrt_two` / `hedge_regret_le_sqrt_two_expert`: for `n ≥ 2`, `T ≥ 1`, and
  `|loss t i| ≤ 1`, tuning `η = √(2 * log n / T)` recovers the exact `√(2 * T * log n)` Hedge
  regret bound without requiring `T ≥ log n`.
* `entropicFTRL_regret_le_anytime`: for `n ≥ 2` and `|loss t i| ≤ 1`, the horizon-independent
  schedule `η t = √(log n / (t + 1))` guarantees anytime regret at most `2 * √(T * log n)` for
  every `T : ℕ`.

## Main definitions

* `Cslib.MachineLearning.OnlineLearning.OCO.simplex`: the finite probability simplex
  `{p : ι → ℝ | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}`.
* `Cslib.MachineLearning.OnlineLearning.OCO.negEntropy`: negative Shannon entropy in nats.
* `Cslib.MachineLearning.OnlineLearning.OCO.entropicFTRLProb`: exponential-weights distribution for
  entropic FTRL with learning-rate schedule `η`.

## Main results

* `Cslib.MachineLearning.OnlineLearning.OCO.negEntropy_sub_le_log_card`: `negEntropy` oscillates by
  at most `log (card ι)` on `simplex ι`.
* `Cslib.MachineLearning.OnlineLearning.OCO.strongConvexOnWrt_negEntropy`: `negEntropy` is
  `1`-strongly convex on `simplex ι` with respect to the `ℓ¹` norm.
* `Cslib.MachineLearning.OnlineLearning.OCO.isTimeVaryingFTRL_entropic_iff`,
  `Cslib.MachineLearning.OnlineLearning.OCO.isFTRL_hedge_iff`: entropic FTRL uniquely produces the
  exponential-weights / Hedge distribution.
* `Cslib.MachineLearning.OnlineLearning.OCO.hedge_regret_le_of_ftrl`,
  `Cslib.MachineLearning.OnlineLearning.OCO.hedge_regret_le_sqrt_two`,
  `Cslib.MachineLearning.OnlineLearning.OCO.hedge_regret_le_sqrt_two_expert`: Hedge regret bounds
  via FTRL, including the exact `√(2 * T * log n)` bound.
* `Cslib.MachineLearning.OnlineLearning.OCO.entropicFTRL_regret_le_anytime`: anytime
  `2 * √(T * log n)` regret bound for time-varying entropic FTRL.

## References

Exact section and corollary numbers below beyond those verified in `FTRL.lean` are unverified
against primary PDFs.

* [F. Orabona, *A Modern Introduction to Online Learning*][Orabona2019], §7 (locators for entropic
  FTRL / Hedge unverified against primary PDF)
* [E. Hazan, *Introduction to Online Convex Optimization*, 2nd ed.][Hazan2022] (locator unverified)
-/

public section

open Finset Real
open Cslib.MachineLearning.OnlineLearning.Experts
open Cslib.Probability.PMF

namespace Cslib.MachineLearning.OnlineLearning.OCO

variable {ι : Type*} [Fintype ι]

/-- The finite probability simplex `{p : ι → ℝ | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}`. -/
abbrev simplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

theorem convex_simplex : Convex ℝ (simplex ι) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hp.2, hq.2, mul_one, hab]

private theorem le_one_of_mem_simplex {p : ι → ℝ} (hp : p ∈ simplex ι) (i : ι) : p i ≤ 1 := by
  have hle := Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)
  linarith [hp.2]

/-- Negative Shannon entropy in nats on `ι → ℝ`: `∑ i, p i * Real.log (p i)` (with `0 * log 0 = 0`
automatically from `Real.log 0 = 0`). -/
noncomputable def negEntropy (p : ι → ℝ) : ℝ :=
  ∑ i, p i * Real.log (p i)

theorem negEntropy_def (p : ι → ℝ) : negEntropy p = ∑ i, p i * Real.log (p i) := by
  rw [negEntropy]

/-- Convert a point of the finite probability simplex to a `PMF`. -/
private noncomputable def simplexToPMF {p : ι → ℝ} (hp : p ∈ simplex ι) : PMF ι :=
  PMF.ofFintype (fun i => ENNReal.ofReal (p i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp.1 i), hp.2, ENNReal.ofReal_one])

private theorem simplexToPMF_toReal {p : ι → ℝ} (hp : p ∈ simplex ι) (i : ι) :
    ((simplexToPMF hp) i).toReal = p i := by
  simp only [simplexToPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hp.1 i)]

private theorem mem_support_simplexToPMF_iff {p : ι → ℝ} (hp : p ∈ simplex ι) (i : ι) :
    i ∈ (simplexToPMF hp).support ↔ 0 < p i := by
  rw [PMF.mem_support_iff]
  simp only [simplexToPMF, PMF.ofFintype_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]

/-- Negative entropy is nonpositive on the probability simplex. -/
theorem negEntropy_nonpos {p : ι → ℝ} (hp : p ∈ simplex ι) : negEntropy p ≤ 0 := by
  rw [negEntropy_def]
  refine sum_nonpos fun i _ => ?_
  exact mul_nonpos_of_nonneg_of_nonpos (hp.1 i)
    (Real.log_nonpos (hp.1 i) (le_one_of_mem_simplex hp i))

/-- Negative entropy on the probability simplex is at least `-Real.log (Fintype.card ι)`. -/
theorem neg_log_card_le_negEntropy {p : ι → ℝ} (hp : p ∈ simplex ι) :
    -Real.log (Fintype.card ι) ≤ negEntropy p := by
  have hne : Nonempty ι := by
    by_contra h
    have : IsEmpty ι := not_nonempty_iff.mp h
    have h1 := hp.2
    rw [Fintype.sum_empty] at h1
    norm_num at h1
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hconc := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ)
    (w := fun _ : ι => (Fintype.card ι : ℝ)⁻¹) (p := p)
    (fun _ _ => by positivity) (by simp [hcard]) (fun i _ => hp.1 i)
  simp only [smul_eq_mul, ← Finset.mul_sum, hp.2, mul_one] at hconc
  have hmul := mul_le_mul_of_nonneg_left hconc (Nat.cast_nonneg (Fintype.card ι))
  simp only [Real.negMulLog, Real.log_inv, mul_neg, neg_mul, neg_neg, ← mul_assoc,
    mul_inv_cancel₀ hcard, one_mul, Finset.sum_neg_distrib] at hmul
  rw [negEntropy_def]
  linarith

/-- On `simplex ι`, negative entropy oscillates by at most `Real.log (Fintype.card ι)`. -/
theorem negEntropy_sub_le_log_card {p q : ι → ℝ} (hp : p ∈ simplex ι) (hq : q ∈ simplex ι) :
    negEntropy p - negEntropy q ≤ Real.log (Fintype.card ι) := by
  linarith [negEntropy_nonpos hp, neg_log_card_le_negEntropy hq]

/-- **Strong convexity of negative entropy on the simplex** (via Pinsker's inequality): `negEntropy`
is `1`-strongly convex on `simplex ι` with respect to the `ℓ¹` norm `v ↦ ∑ i, |v i|`. -/
theorem strongConvexOnWrt_negEntropy :
    StrongConvexOnWrt (simplex ι) (fun v => ∑ i, |v i|) 1 negEntropy := by
  refine ⟨convex_simplex, fun p hp q hq a b ha hb hab => ?_⟩
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simp
  rcases hb.eq_or_lt with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1
    simp
  set m : ι → ℝ := a • p + b • q with hm_def
  have hm : m ∈ simplex ι := convex_simplex hp hq ha hb hab
  have hsupp_p : (simplexToPMF hp).support ⊆ (simplexToPMF hm).support := fun i hi => by
    rw [mem_support_simplexToPMF_iff] at hi ⊢
    change 0 < a * p i + b * q i
    linarith [mul_pos ha_pos hi, mul_nonneg hb (hq.1 i)]
  have hsupp_q : (simplexToPMF hq).support ⊆ (simplexToPMF hm).support := fun i hi => by
    rw [mem_support_simplexToPMF_iff] at hi ⊢
    change 0 < a * p i + b * q i
    linarith [mul_nonneg ha (hp.1 i), mul_pos hb_pos hi]
  have hkl_id :
      a * ∑ i, p i * Real.log (p i / m i) + b * ∑ i, q i * Real.log (q i / m i) =
        a * negEntropy p + b * negEntropy q - negEntropy m := by
    simp only [negEntropy_def, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hm_i : m i = a * p i + b * q i := rfl
    rcases (hm.1 i).eq_or_lt with hm0 | hm_pos
    · have hp0 : p i = 0 := by
        by_contra hne
        have hpos : 0 < p i := lt_of_le_of_ne (hp.1 i) (Ne.symm hne)
        linarith [mul_pos ha_pos hpos, mul_nonneg hb (hq.1 i)]
      have hq0 : q i = 0 := by
        by_contra hne
        have hpos : 0 < q i := lt_of_le_of_ne (hq.1 i) (Ne.symm hne)
        linarith [mul_nonneg ha (hp.1 i), mul_pos hb_pos hpos]
      simp [hp0, hq0, ← hm0]
    · have hlogp : p i * Real.log (p i / m i) = p i * Real.log (p i) - p i * Real.log (m i) := by
        rcases (hp.1 i).eq_or_lt with hp0 | hp_pos
        · simp [← hp0]
        · rw [Real.log_div hp_pos.ne' hm_pos.ne']; ring
      have hlogq : q i * Real.log (q i / m i) = q i * Real.log (q i) - q i * Real.log (m i) := by
        rcases (hq.1 i).eq_or_lt with hq0 | hq_pos
        · simp [← hq0]
        · rw [Real.log_div hq_pos.ne' hm_pos.ne']; ring
      rw [hlogp, hlogq, hm_i]
      ring
  have hpin_p := two_mul_dist_sq_le_sum_mul_log_div hsupp_p
  have hpin_q := two_mul_dist_sq_le_sum_mul_log_div hsupp_q
  rw [Cslib.Probability.PMF.dist_eq] at hpin_p hpin_q
  simp only [simplexToPMF_toReal] at hpin_p hpin_q
  have hdist_p : ∑ i, |p i - m i| = b * ∑ i, |p i - q i| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsub : p i - m i = b * (p i - q i) := by
      change p i - (a * p i + b * q i) = b * (p i - q i)
      rw [show a = 1 - b by linarith]; ring
    rw [hsub, abs_mul, abs_of_nonneg hb]
  have hdist_q : ∑ i, |q i - m i| = a * ∑ i, |p i - q i| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsub : q i - m i = a * (q i - p i) := by
      change q i - (a * p i + b * q i) = a * (q i - p i)
      rw [show b = 1 - a by linarith]; ring
    rw [hsub, abs_mul, abs_of_nonneg ha, abs_sub_comm]
  rw [hdist_p] at hpin_p
  rw [hdist_q] at hpin_q
  have ha_pin := mul_le_mul_of_nonneg_left hpin_p ha
  have hb_pin := mul_le_mul_of_nonneg_left hpin_q hb
  set L1 := ∑ i, |p i - q i|
  have hcomb : a * b * (1 / 2 * L1 ^ 2) =
      a * (2 * (b * L1 / 2) ^ 2) + b * (2 * (a * L1 / 2) ^ 2) := by
    calc a * b * (1 / 2 * L1 ^ 2) = a * b * (a + b) * (1 / 2 * L1 ^ 2) := by rw [hab, mul_one]
      _ = a * (2 * (b * L1 / 2) ^ 2) + b * (2 * (a * L1 / 2) ^ 2) := by ring
  change negEntropy m ≤ a * negEntropy p + b * negEntropy q - a * b * (1 / 2 * L1 ^ 2)
  linarith

/-- Exponential-weights distribution played by entropic FTRL at round `t` with learning rate `η t`
on cumulative losses `∑ s < t, loss s`:
`p_t(i) = exp (-η t * ∑ s < t, loss s i) / ∑ j, exp (-η t * ∑ s < t, loss s j)`. -/
noncomputable def entropicFTRLProb (η : ℕ → ℝ) (loss : ℕ → ι → ℝ) (t : ℕ) (i : ι) : ℝ :=
  Real.exp (-(η t * ∑ s ∈ range t, loss s i)) /
    ∑ j, Real.exp (-(η t * ∑ s ∈ range t, loss s j))

theorem entropicFTRLProb_def (η : ℕ → ℝ) (loss : ℕ → ι → ℝ) (t : ℕ) (i : ι) :
    entropicFTRLProb η loss t i =
      Real.exp (-(η t * ∑ s ∈ range t, loss s i)) /
        ∑ j, Real.exp (-(η t * ∑ s ∈ range t, loss s j)) := by
  rw [entropicFTRLProb]

theorem entropicFTRLProb_pos [Nonempty ι] (η : ℕ → ℝ) (loss : ℕ → ι → ℝ) (t : ℕ) (i : ι) :
    0 < entropicFTRLProb η loss t i :=
  div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)

theorem entropicFTRLProb_mem_simplex [Nonempty ι] (η : ℕ → ℝ) (loss : ℕ → ι → ℝ) (t : ℕ) :
    entropicFTRLProb η loss t ∈ simplex ι := by
  refine ⟨fun i => (entropicFTRLProb_pos η loss t i).le, ?_⟩
  simp only [entropicFTRLProb, ← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne'

/-- With a constant learning rate `η`, `entropicFTRLProb` coincides pointwise with Hedge
`Experts.prob (Experts.hedgeFactor η) loss`. -/
theorem entropicFTRLProb_const_eq_hedge (η : ℝ) (loss : ℕ → ι → ℝ) (t : ℕ) :
    entropicFTRLProb (fun _ => η) loss t = prob (hedgeFactor η) loss t := by
  funext i
  have hwt (j : ι) :
      weight (hedgeFactor η) loss t j = Real.exp (-(η * ∑ s ∈ range t, loss s j)) := by
    simp only [weight, hedgeFactor_apply, ← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
  simp only [entropicFTRLProb, prob, potential, hwt]

/-- **Entropic FTRL uniquely produces the exponential-weights distribution** (via Gibbs'
inequality): for `[Nonempty ι]` and positive learning rates `η`, a sequence `x` is a time-varying
FTRL run for `ψ t p = negEntropy p / η t` and linear losses `p ↦ ∑ i, p i * loss t i` on
`simplex ι` iff `x = entropicFTRLProb η loss`. -/
theorem isTimeVaryingFTRL_entropic_iff [Nonempty ι] {η : ℕ → ℝ} (hη : ∀ t, 0 < η t)
    (loss : ℕ → ι → ℝ) (x : ℕ → ι → ℝ) :
    IsTimeVaryingFTRL (simplex ι) (fun t p => negEntropy p / η t)
        (fun t p => ∑ i, p i * loss t i) x ↔
      x = entropicFTRLProb η loss := by
  set pStar := entropicFTRLProb η loss with hpStar_def
  have hobj_eq : ∀ t, ∀ p ∈ simplex ι,
      timeVaryingFtrlObjective (fun t p => negEntropy p / η t) (fun t p => ∑ i, p i * loss t i)
          t p =
        (∑ i, p i * Real.log (p i / pStar t i)) / η t -
          Real.log (∑ j, Real.exp (-(η t * ∑ s ∈ range t, loss s j))) / η t := by
    intro t p hp
    set Z := ∑ j, Real.exp (-(η t * ∑ s ∈ range t, loss s j))
    have hZ : 0 < Z := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
    rw [timeVaryingFtrlObjective_def, negEntropy_def, Finset.sum_comm]
    have hloss : ∑ i, ∑ s ∈ range t, p i * loss s i =
        ∑ i, p i * (∑ s ∈ range t, loss s i) :=
      Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
    rw [hloss, ← sub_div]
    have hlog_pStar (i : ι) :
        Real.log (pStar t i) = -(η t * ∑ s ∈ range t, loss s i) - Real.log Z := by
      simp only [hpStar_def, entropicFTRLProb]
      rw [Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
    have hterm : ∑ i, p i * Real.log (p i / pStar t i) - Real.log Z =
        ∑ i, p i * Real.log (p i) + η t * ∑ i, p i * ∑ s ∈ range t, loss s i := by
      have h1 : ∑ i, p i * Real.log (p i / pStar t i) =
          ∑ i, p i * Real.log (p i) - ∑ i, p i * Real.log (pStar t i) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases (hp.1 i).eq_or_lt with hp0 | hp_pos
        · simp [← hp0]
        · rw [Real.log_div hp_pos.ne' (entropicFTRLProb_pos η loss t i).ne']; ring
      have h2 : ∑ i, p i * Real.log (pStar t i) =
          -(η t * ∑ i, p i * ∑ s ∈ range t, loss s i) - Real.log Z := by
        have hstep : ∑ i, p i * Real.log (pStar t i) =
            ∑ i, -(η t * (p i * ∑ s ∈ range t, loss s i)) - ∑ i, p i * Real.log Z := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by rw [hlog_pStar i]; ring
        rw [hstep, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hp.2, one_mul]
      rw [h1, h2]
      ring
    rw [hterm, add_div, mul_div_cancel_left₀ _ (hη t).ne']
  have hmin_pStar : IsTimeVaryingFTRL (simplex ι) (fun t p => negEntropy p / η t)
      (fun t p => ∑ i, p i * loss t i) pStar := by
    refine ⟨fun t => entropicFTRLProb_mem_simplex η loss t, fun t p hp => ?_⟩
    change timeVaryingFtrlObjective (fun t p => negEntropy p / η t)
        (fun t p => ∑ i, p i * loss t i) t (pStar t) ≤
      timeVaryingFtrlObjective (fun t p => negEntropy p / η t)
        (fun t p => ∑ i, p i * loss t i) t p
    rw [hobj_eq t p hp, hobj_eq t (pStar t) (entropicFTRLProb_mem_simplex η loss t)]
    have hself : ∑ i, pStar t i * Real.log (pStar t i / pStar t i) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        rw [div_self (entropicFTRLProb_pos η loss t i).ne', Real.log_one, mul_zero]
    rw [hself, zero_div]
    have hsupp : (simplexToPMF hp).support ⊆
        (simplexToPMF (entropicFTRLProb_mem_simplex η loss t)).support := fun i _ =>
      (mem_support_simplexToPMF_iff _ i).mpr (entropicFTRLProb_pos η loss t i)
    have hgibbs := sum_mul_log_div_nonneg hsupp
    simp only [simplexToPMF_toReal] at hgibbs
    linarith [div_nonneg hgibbs (hη t).le]
  refine ⟨fun hx => ?_, fun h => h ▸ hmin_pStar⟩
  funext t
  have hle1 := hx.objective_le t (entropicFTRLProb_mem_simplex η loss t)
  have hle2 := hmin_pStar.objective_le t (hx.mem t)
  have heq : timeVaryingFtrlObjective (fun t p => negEntropy p / η t)
      (fun t p => ∑ i, p i * loss t i) t (x t) =
      timeVaryingFtrlObjective (fun t p => negEntropy p / η t)
      (fun t p => ∑ i, p i * loss t i) t (pStar t) := le_antisymm hle1 hle2
  rw [hobj_eq t (x t) (hx.mem t), hobj_eq t (pStar t) (entropicFTRLProb_mem_simplex η loss t)]
    at heq
  have hself : ∑ i, pStar t i * Real.log (pStar t i / pStar t i) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      rw [div_self (entropicFTRLProb_pos η loss t i).ne', Real.log_one, mul_zero]
  rw [hself, zero_div, sub_left_inj, div_eq_zero_iff] at heq
  have hkl0 : ∑ i, x t i * Real.log (x t i / pStar t i) = 0 :=
    heq.resolve_right (hη t).ne'
  have hsupp : (simplexToPMF (hx.mem t)).support ⊆
      (simplexToPMF (entropicFTRLProb_mem_simplex η loss t)).support := fun i _ =>
    (mem_support_simplexToPMF_iff _ i).mpr (entropicFTRLProb_pos η loss t i)
  have hpmf : simplexToPMF (hx.mem t) = simplexToPMF (entropicFTRLProb_mem_simplex η loss t) :=
    (sum_mul_log_div_eq_zero_iff hsupp).mp (by simpa only [simplexToPMF_toReal] using hkl0)
  funext i
  have hi := congrArg (fun q : PMF ι => (q i).toReal) hpmf
  simpa only [simplexToPMF_toReal] using hi

/-- **Hedge is entropic FTRL**: for `[Nonempty ι]` and constant `η > 0`, a sequence `x` is an FTRL
run for `p ↦ negEntropy p / η` and linear losses `p ↦ ∑ i, p i * loss t i` on `simplex ι` iff
`x = Experts.prob (Experts.hedgeFactor η) loss`. -/
theorem isFTRL_hedge_iff [Nonempty ι] {η : ℝ} (hη : 0 < η) (loss : ℕ → ι → ℝ) (x : ℕ → ι → ℝ) :
    IsFTRL (simplex ι) (fun p => negEntropy p / η) (fun t p => ∑ i, p i * loss t i) x ↔
      x = prob (hedgeFactor η) loss := by
  rw [← isTimeVaryingFTRL_const_iff, isTimeVaryingFTRL_entropic_iff (fun _ => hη)]
  have hfun : entropicFTRLProb (fun _ => η) loss = prob (hedgeFactor η) loss :=
    funext fun t => entropicFTRLProb_const_eq_hedge η loss t
  rw [hfun]

/-- Linear losses `p ↦ ∑ i, p i * c i` are convex on `simplex ι`. -/
private theorem convexOn_linear_loss (c : ι → ℝ) :
    ConvexOn ℝ (simplex ι) (fun p => ∑ i, p i * c i) :=
  ⟨convex_simplex, fun p _ q _ a b _ _ _ => le_of_eq (by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum, mul_assoc])⟩

/-- Hölder's inequality (`ℓ∞`/`ℓ¹`) for bounded linear losses: if `|c i| ≤ L`, then
`∑ i, p i * c i - ∑ i, q i * c i ≤ L * ∑ i, |p i - q i|`. -/
private theorem linear_loss_sub_le {c : ι → ℝ} {L : ℝ} (hc : ∀ i, |c i| ≤ L) (p q : ι → ℝ) :
    ∑ i, p i * c i - ∑ i, q i * c i ≤ L * ∑ i, |p i - q i| := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  calc p i * c i - q i * c i = (p i - q i) * c i := by ring
    _ ≤ |(p i - q i) * c i| := le_abs_self _
    _ = |p i - q i| * |c i| := abs_mul _ _
    _ ≤ |p i - q i| * L := mul_le_mul_of_nonneg_left (hc i) (abs_nonneg _)
    _ = L * |p i - q i| := mul_comm _ _

/-- **Hedge regret via entropic FTRL**: for `[Nonempty ι]`, any `η > 0`, losses with
`|loss t i| ≤ L` for `t < T`, and any comparator distribution `u ∈ simplex ι`,
`∑ t < T, (⟨p t, loss t⟩ - ⟨u, loss t⟩) ≤ log n / η + η * T * L ^ 2 / 2`.
Unlike `Experts.hedge_regret_le`, this holds for every `η > 0` without assuming `η ≤ 1`. -/
theorem hedge_regret_le_of_ftrl [Nonempty ι] {η L : ℝ} (hη : 0 < η) {loss : ℕ → ι → ℝ} {T : ℕ}
    (hloss : ∀ t < T, ∀ i, |loss t i| ≤ L) {u : ι → ℝ} (hu : u ∈ simplex ι) :
    ∑ t ∈ range T,
        (∑ i, prob (hedgeFactor η) loss t i * loss t i - ∑ i, u i * loss t i) ≤
      Real.log (Fintype.card ι) / η + η * (T : ℝ) * L ^ 2 / 2 := by
  have hftrl : IsFTRL (simplex ι) (fun p => negEntropy p / η)
      (fun t p => ∑ i, p i * loss t i) (prob (hedgeFactor η) loss) :=
    (isFTRL_hedge_iff hη loss _).mpr rfl
  have hb := hftrl.regret_le_div_wrt strongConvexOnWrt_negEntropy one_pos hη
    (fun t _ => convexOn_linear_loss (loss t)) (L := fun _ => L)
    (fun t ht y _ => linear_loss_sub_le (hloss t ht) _ y) hu
  have hrange := negEntropy_sub_le_log_card hu (hftrl.mem 0)
  have h1 : (negEntropy u - negEntropy (prob (hedgeFactor η) loss 0)) / η ≤
      Real.log (Fintype.card ι) / η := div_le_div_of_nonneg_right hrange hη.le
  simp only [sum_const, card_range, nsmul_eq_mul] at hb
  have h2 : η / (2 * 1) * ((T : ℝ) * L ^ 2) = η * (T : ℝ) * L ^ 2 / 2 := by ring
  linarith

/-- **Hedge `√(2 T ln n)` regret bound via entropic FTRL**: for `n ≥ 2` experts, `T ≥ 1` rounds,
and losses in `[-1, 1]`, Hedge with `η = √(2 * log n / T)` achieves regret at most
`√(2 * T * log n)` against every comparator distribution `u ∈ simplex ι`. -/
theorem hedge_regret_le_sqrt_two (hn : 2 ≤ Fintype.card ι) {loss : ℕ → ι → ℝ} {T : ℕ}
    (hT : 0 < T) (hloss : ∀ t < T, ∀ i, |loss t i| ≤ 1) {u : ι → ℝ} (hu : u ∈ simplex ι) :
    ∑ t ∈ range T,
        (∑ i, prob (hedgeFactor √(2 * Real.log (Fintype.card ι) / T)) loss t i * loss t i -
          ∑ i, u i * loss t i) ≤
      √(2 * (T : ℝ) * Real.log (Fintype.card ι)) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hlog : 0 < Real.log (Fintype.card ι) := Real.log_pos (by exact_mod_cast hn)
  have hD : 0 < √(Real.log (Fintype.card ι)) := sqrt_pos.mpr hlog
  have hη_eq : √(2 * Real.log (Fintype.card ι) / T) =
      √(Real.log (Fintype.card ι)) / 1 * √(2 * 1 / T) := by
    rw [div_one, mul_one, ← sqrt_mul hlog.le]
    congr 1
    ring
  have hftrl : IsFTRL (simplex ι)
      (fun p => negEntropy p / (√(Real.log (Fintype.card ι)) / 1 * √(2 * 1 / T)))
      (fun t p => ∑ i, p i * loss t i)
      (prob (hedgeFactor √(2 * Real.log (Fintype.card ι) / T)) loss) := by
    rw [← hη_eq]
    exact (isFTRL_hedge_iff (sqrt_pos.mpr (by positivity)) loss _).mpr rfl
  have hb := hftrl.regret_le_sqrt_wrt one_pos hD one_pos hT strongConvexOnWrt_negEntropy
    (fun y hy z hz => (negEntropy_sub_le_log_card hy hz).trans_eq (sq_sqrt hlog.le).symm)
    (fun t _ => convexOn_linear_loss (loss t))
    (fun t ht y _ => linear_loss_sub_le (hloss t ht) _ y) hu
  refine hb.trans_eq ?_
  rw [mul_one, div_one, ← sqrt_mul hlog.le]
  congr 1
  ring

/-- **Hedge `√(2 T ln n)` regret against every pure expert** `j : ι`. -/
theorem hedge_regret_le_sqrt_two_expert (hn : 2 ≤ Fintype.card ι) {loss : ℕ → ι → ℝ} {T : ℕ}
    (hT : 0 < T) (hloss : ∀ t < T, ∀ i, |loss t i| ≤ 1) (j : ι) :
    ∑ t ∈ range T,
        ∑ i, prob (hedgeFactor √(2 * Real.log (Fintype.card ι) / T)) loss t i * loss t i ≤
      ∑ t ∈ range T, loss t j + √(2 * (T : ℝ) * Real.log (Fintype.card ι)) := by
  classical
  have hmem : (Pi.single j (1 : ℝ) : ι → ℝ) ∈ simplex ι :=
    ⟨fun i => by simp only [Pi.single_apply]; split_ifs <;> norm_num, by simp⟩
  have hb := hedge_regret_le_sqrt_two hn hT hloss hmem
  have hsingle (t : ℕ) : ∑ i : ι, (Pi.single j (1 : ℝ) : ι → ℝ) i * loss t i = loss t j := by
    simp [Pi.single_apply]
  simp only [hsingle, Finset.sum_sub_distrib] at hb
  linarith

/-- **Anytime `2 √(T ln n)` regret for time-varying entropic FTRL**: for `n ≥ 2` experts and losses
in `[-1, 1]`, the horizon-independent schedule `η t = √(log n / (t + 1))` guarantees regret at most
`2 * √(T * log n)` for every `T : ℕ` against every `u ∈ simplex ι`. -/
theorem entropicFTRL_regret_le_anytime (hn : 2 ≤ Fintype.card ι) {loss : ℕ → ι → ℝ} {T : ℕ}
    (hloss : ∀ t < T, ∀ i, |loss t i| ≤ 1) {u : ι → ℝ} (hu : u ∈ simplex ι) :
    ∑ t ∈ range T,
        (∑ i, entropicFTRLProb (fun t => √(Real.log (Fintype.card ι) / ((t : ℝ) + 1)))
              loss t i * loss t i -
          ∑ i, u i * loss t i) ≤
      2 * √((T : ℝ) * Real.log (Fintype.card ι)) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hlog : 0 < Real.log (Fintype.card ι) := Real.log_pos (by exact_mod_cast hn)
  have hD : 0 < √(Real.log (Fintype.card ι)) := sqrt_pos.mpr hlog
  have hη_eq (t : ℕ) : √(Real.log (Fintype.card ι) / ((t : ℝ) + 1)) =
      (√(Real.log (Fintype.card ι)) * √1 / 1) / √((t : ℝ) + 1) := by
    rw [sqrt_one, mul_one, div_one, sqrt_div hlog.le]
  have hftrl : IsTimeVaryingFTRL (simplex ι)
      (fun t p => negEntropy p / ((√(Real.log (Fintype.card ι)) * √1 / 1) / √((t : ℝ) + 1)))
      (fun t p => ∑ i, p i * loss t i)
      (entropicFTRLProb (fun t => √(Real.log (Fintype.card ι) / ((t : ℝ) + 1))) loss) := by
    simp_rw [← hη_eq]
    exact (isTimeVaryingFTRL_entropic_iff (fun t => sqrt_pos.mpr (by positivity)) loss _).mpr rfl
  have hb := hftrl.regret_le_sqrt_anytime_optimal one_pos hD one_pos strongConvexOnWrt_negEntropy
    (fun y hy z hz => (negEntropy_sub_le_log_card hy hz).trans_eq (sq_sqrt hlog.le).symm)
    (fun t _ => convexOn_linear_loss (loss t))
    (fun t ht y _ => linear_loss_sub_le (hloss t ht) _ y) hu
  refine hb.trans_eq ?_
  rw [mul_one, div_one, mul_assoc, ← sqrt_mul hlog.le]
  congr 2
  ring

end Cslib.MachineLearning.OnlineLearning.OCO
