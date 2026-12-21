/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Probability.StochasticDomination.Adapted
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.StochasticDomination.SequentialUpper
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Asymmetric multiplicative Azuma–Chernoff bounds for adapted Bernoulli processes

This module proves upper- and lower-tail multiplicative Azuma–Chernoff concentration inequalities
for the hit count `Cslib.Probability.PMF.seqCount` of an adapted sequential `PMF` process whose
per-step conditional event probabilities are bounded by a deterministic sequence `p : ℕ → ℝ`:

* `azuma_bernoulli_upper`: if conditional probabilities are at most `p t` with `μ = ∑_{t < N} p t`,
  then `Pr[X ≥ μ + Δ] ≤ exp(-Δ² / (2μ + 2Δ))` for every `Δ > 0`.
* `azuma_bernoulli_lower`: if conditional probabilities are at least `p t` with `μ = ∑_{t < N} p t`,
  then `Pr[X ≤ μ - Δ] ≤ exp(-Δ² / (2(N - μ) + 2Δ))` for every `Δ > 0`.
-/

public section

namespace Cslib.Probability

open Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators ENNReal

private theorem seqProcess_exp_seqCount_ennreal_le {α : Type*}
    (step : ∀ t : ℕ, (Fin t → α) → PMF α)
    (E : ∀ t : ℕ, (Fin t → α) → Set α)
    (p : ℕ → ℝ) (N : ℕ) (u : ℝ)
    (hp_nonneg : ∀ t < N, 0 ≤ 1 + p t * (Real.exp u - 1))
    (hcond : ∀ t < N, ∀ h ∈ (seqProcess step t).support,
      ((step t h).toOuterMeasure (E t h)).toReal * (Real.exp u - 1) ≤
        p t * (Real.exp u - 1)) :
    ∑' h : Fin N → α,
        seqProcess step N h * ENNReal.ofReal (Real.exp (u * (seqCount E N h : ℝ))) ≤
      ENNReal.ofReal (∏ t ∈ Finset.range N, (1 + p t * (Real.exp u - 1))) := by
  classical
  refine (tsum_seqProcess_le_mul_prod step
    (fun k h => ENNReal.ofReal (Real.exp (u * (seqCount E k h : ℝ))))
    (fun k => ENNReal.ofReal (1 + p k * (Real.exp u - 1))) N fun k hk h hh => ?_).trans_eq ?_
  · have hstep_eq (x : α) :
        step k h x * ENNReal.ofReal (Real.exp (u * (seqCount E (k + 1) (Fin.snoc h x) : ℝ))) =
        ENNReal.ofReal (Real.exp (u * (seqCount E k h : ℝ))) *
          ((E k h).indicator (step k h) x * ENNReal.ofReal (Real.exp u) +
            (E k h)ᶜ.indicator (step k h) x) := by
      rw [seqCount_snoc]
      by_cases hx : x ∈ E k h
      · simp only [hx, ↓reduceIte, Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.exp_add,
          Set.indicator_of_mem, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx), add_zero,
          ENNReal.ofReal_mul (Real.exp_pos _).le]
        ring
      · simp only [hx, ↓reduceIte, add_zero, Set.indicator_of_notMem hx,
          Set.indicator_of_mem (Set.mem_compl hx), zero_mul, zero_add]
        ring
    simp_rw [hstep_eq]
    rw [ENNReal.tsum_mul_left, tsum_add, ENNReal.tsum_mul_right,
      ← PMF.toOuterMeasure_apply, ← PMF.toOuterMeasure_apply]
    refine mul_le_mul_right ?_ _
    have hlin : ((step k h).toOuterMeasure (E k h)).toReal * Real.exp u +
        ((step k h).toOuterMeasure (E k h)ᶜ).toReal ≤ 1 + p k * (Real.exp u - 1) := by
      rw [PMF.toOuterMeasure_toReal_compl]
      linarith [hcond k hk h hh]
    ennreal_to_real using hlin
  · rw [seqCount_zero, Nat.cast_zero, mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul,
      ← ENNReal.ofReal_prod_of_nonneg fun t ht => hp_nonneg t (Finset.mem_range.1 ht)]

/-- Sequential MGF bound for `seqCount` valid for both signs of `u`: the sign of `Real.exp u - 1`
determines whether the conditional probability is bounded above (`u ≥ 0`) or below (`u ≤ 0`). -/
theorem seqProcess_exp_seqCount_le {α : Type*}
    (step : ∀ t : ℕ, (Fin t → α) → PMF α)
    (E : ∀ t : ℕ, (Fin t → α) → Set α)
    (p : ℕ → ℝ) (N : ℕ) (u : ℝ)
    (hp_nonneg : ∀ t < N, 0 ≤ 1 + p t * (Real.exp u - 1))
    (hcond : ∀ t < N, ∀ h ∈ (seqProcess step t).support,
      ((step t h).toOuterMeasure (E t h)).toReal * (Real.exp u - 1) ≤
        p t * (Real.exp u - 1)) :
    ∑' h : Fin N → α, ((seqProcess step N) h).toReal * Real.exp (u * (seqCount E N h : ℝ)) ≤
      ∏ t ∈ Finset.range N, (1 + p t * (Real.exp u - 1)) := by
  have hle := seqProcess_exp_seqCount_ennreal_le step E p N u hp_nonneg hcond
  have hprod_nn : 0 ≤ ∏ t ∈ Finset.range N, (1 + p t * (Real.exp u - 1)) :=
    Finset.prod_nonneg fun t ht => hp_nonneg t (Finset.mem_range.1 ht)
  have htsum : ∑' h : Fin N → α,
      ((seqProcess step N) h).toReal * Real.exp (u * (seqCount E N h : ℝ)) =
      (∑' h : Fin N → α,
        seqProcess step N h * ENNReal.ofReal (Real.exp (u * (seqCount E N h : ℝ)))).toReal := by
    rw [ENNReal.tsum_toReal_eq fun h =>
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top]
    exact tsum_congr fun h => by
      ennreal_to_real
  rw [htsum, ← ENNReal.toReal_ofReal hprod_nn]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

/-- **Upper-tail multiplicative Azuma–Chernoff inequality** for adapted Bernoulli indicators:
if conditional event probabilities are at most `p t` with `μ = ∑_{t < N} p t` and `Δ > 0`, then
`Pr[X ≥ μ + Δ] ≤ exp(-Δ² / (2μ + 2Δ))`. -/
theorem azuma_bernoulli_upper {α : Type*}
    (step : ∀ t : ℕ, (Fin t → α) → PMF α)
    (E : ∀ t : ℕ, (Fin t → α) → Set α)
    (p : ℕ → ℝ) (N : ℕ)
    (hp0 : ∀ t < N, 0 ≤ p t)
    (hp : ∀ t < N, ∀ h ∈ (seqProcess step t).support,
      ((step t h).toOuterMeasure (E t h)).toReal ≤ p t)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    let μ := ∑ t ∈ Finset.range N, p t
    ((seqProcess step N).toOuterMeasure {h | μ + Δ ≤ (seqCount E N h : ℝ)}).toReal ≤
      Real.exp (-(Δ ^ 2 / (2 * μ + 2 * Δ))) := by
  intro μ
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg fun t ht => hp0 t (Finset.mem_range.1 ht)
  have hμΔ : 0 < μ + Δ := by linarith
  set v : ℝ := Δ / (μ + Δ)
  have hv0 : 0 < v := div_pos hΔ hμΔ
  set u : ℝ := Real.log (1 + v)
  have hu_pos : 0 < u := Real.log_pos (by linarith)
  have hexpu : Real.exp u = 1 + v := Real.exp_log (by linarith)
  have hprod_le : ∏ t ∈ Finset.range N, (1 + p t * (Real.exp u - 1)) ≤ Real.exp (v * μ) := by
    calc ∏ t ∈ Finset.range N, (1 + p t * (Real.exp u - 1))
        = ∏ t ∈ Finset.range N, (1 + p t * v) :=
          Finset.prod_congr rfl fun t _ => by rw [hexpu]; ring
      _ ≤ ∏ t ∈ Finset.range N, Real.exp (p t * v) :=
          Finset.prod_le_prod₀
            (fun t ht => by nlinarith [hp0 t (Finset.mem_range.1 ht)])
            (fun t _ => by linarith [Real.add_one_le_exp (p t * v)])
      _ = Real.exp (∑ t ∈ Finset.range N, p t * v) := (Real.exp_sum _ _).symm
      _ = Real.exp (v * μ) := by rw [← Finset.sum_mul, mul_comm]
  have hprob_le :
      ((seqProcess step N).toOuterMeasure {h | μ + Δ ≤ (seqCount E N h : ℝ)}).toReal ≤
        Real.exp (v * μ - u * (μ + Δ)) :=
    toOuterMeasure_ge_toReal_le_of_tsum_mul_exp_le (seqProcess step N)
      (fun h => (seqCount E N h : ℝ)) hu_pos.le
      ((seqProcess_exp_seqCount_ennreal_le step E p N u
        (fun t ht => by nlinarith [hp0 t ht, Real.one_le_exp hu_pos.le])
        (fun t ht h hh => mul_le_mul_of_nonneg_right (hp t ht h hh)
          (sub_nonneg.2 (Real.one_le_exp hu_pos.le)))).trans
        (ENNReal.ofReal_le_ofReal hprod_le))
  refine hprob_le.trans (Real.exp_le_exp.2 ?_)
  have hu_lb : v - v ^ 2 / 2 ≤ u := by
    have hrat : v - v ^ 2 / 2 ≤ 2 * v / (v + 2) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith [sq_nonneg v]
    exact hrat.trans (Real.le_log_one_add_of_nonneg hv0.le)
  have h2 : v * μ - (v - v ^ 2 / 2) * (μ + Δ) = -(Δ ^ 2 / (2 * μ + 2 * Δ)) := by
    dsimp only [v]
    field_simp [hμΔ.ne']
    ring
  nlinarith

/-- **Lower-tail multiplicative Azuma–Chernoff inequality** for adapted Bernoulli indicators:
if conditional event probabilities are at least `p t` with `μ = ∑_{t < N} p t` and `Δ > 0`, then
`Pr[X ≤ μ - Δ] ≤ exp(-Δ² / (2(N - μ) + 2Δ))`. -/
theorem azuma_bernoulli_lower {α : Type*}
    (step : ∀ t : ℕ, (Fin t → α) → PMF α)
    (E : ∀ t : ℕ, (Fin t → α) → Set α)
    (p : ℕ → ℝ) (N : ℕ)
    (hp1 : ∀ t < N, p t ≤ 1)
    (hp : ∀ t < N, ∀ h ∈ (seqProcess step t).support,
      p t ≤ ((step t h).toOuterMeasure (E t h)).toReal)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    let μ := ∑ t ∈ Finset.range N, p t
    ((seqProcess step N).toOuterMeasure {h | (seqCount E N h : ℝ) ≤ μ - Δ}).toReal ≤
      Real.exp (-(Δ ^ 2 / (2 * ((N : ℝ) - μ) + 2 * Δ))) := by
  classical
  intro μ
  let q : ℕ → ℝ := fun t => 1 - p t
  have hq0 : ∀ t < N, 0 ≤ q t := fun t ht => sub_nonneg.2 (hp1 t ht)
  have hq : ∀ t < N, ∀ h ∈ (seqProcess step t).support,
      ((step t h).toOuterMeasure ((E t h)ᶜ)).toReal ≤ q t := fun t ht h hh => by
    rw [PMF.toOuterMeasure_toReal_compl]
    linarith [hp t ht h hh]
  have hμq : ∑ t ∈ Finset.range N, q t = (N : ℝ) - μ := by
    simp only [q, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one, μ]
  have hset : {h : Fin N → α | (seqCount E N h : ℝ) ≤ μ - Δ} =
      {h : Fin N → α | (∑ t ∈ Finset.range N, q t) + Δ ≤
        (seqCount (fun t h => (E t h)ᶜ) N h : ℝ)} := by
    ext h
    simp only [Set.mem_ofPred_eq, hμq]
    constructor <;> intro hle <;> cast_linarith only [hle, seqCount_add_compl E N h]
  rw [hset]
  simpa only [hμq] using azuma_bernoulli_upper step (fun t h => (E t h)ᶜ) q N hq0 hq hΔ

end Cslib.Probability
