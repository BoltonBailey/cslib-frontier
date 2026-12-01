/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.StochasticDomination.SequentialUpper
public import CslibFrontier.Probability.StochasticDomination.Adapted
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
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
open scoped BigOperators

private theorem sub_sq_div_two_le_log_one_add {v : ℝ} (hv : 0 ≤ v) :
    v - v ^ 2 / 2 ≤ Real.log (1 + v) := by
  let g : ℝ → ℝ := fun x => Real.log (1 + x) - (x - x ^ 2 / 2)
  suffices hmono : MonotoneOn g (Set.Ici 0) by
    have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hv) hv
    simp only [g, add_zero, Real.log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, sub_self] at this
    linarith
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
  · intro x hx
    have hx1 : (1 : ℝ) + x ≠ 0 := by have := Set.mem_Ici.1 hx; linarith
    exact ((continuousAt_const.add continuousAt_id).log hx1).sub
      (continuousAt_id.sub ((continuousAt_id.pow 2).div_const 2)) |>.continuousWithinAt
  · intro x hx
    have hx1 : (1 : ℝ) + x ≠ 0 := by rw [interior_Ici] at hx; linarith [Set.mem_Ioi.1 hx]
    exact ((((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).log hx1).sub
      ((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 2))
      ).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hxpos : 0 < x := Set.mem_Ioi.1 hx
    have hx1 : 0 < 1 + x := by linarith
    have hd : HasDerivAt g ((1 + x)⁻¹ - (1 - x)) x := by
      have h1 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) ((0 + 1) / (1 + x)) x :=
        ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).log hx1.ne'
      have h2 : HasDerivAt (fun t : ℝ => t - t ^ 2 / 2) (1 - (2 * x ^ 1) / 2) x :=
        (hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 2)
      refine (h1.sub h2).congr_deriv ?_
      ring
    rw [hd.deriv]
    have : (1 + x)⁻¹ - (1 - x) = x ^ 2 / (1 + x) := by field_simp; ring
    rw [this]
    positivity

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
  classical
  induction N with
  | zero =>
    have huniq : ∀ h : Fin 0 → α, h = Fin.elim0 := fun h => funext fun i => i.elim0
    rw [tsum_eq_single Fin.elim0 (fun h hh => (hh (huniq h)).elim)]
    have hprob : (seqProcess step 0) Fin.elim0 = 1 := by
      simp [seqProcess]
    simp [seqCount_zero, hprob]
  | succ N ih =>
    have hC : ∀ h : Fin (N + 1) → α,
        |Real.exp (u * (seqCount E (N + 1) h : ℝ))| ≤ Real.exp (|u| * (N + 1 : ℝ)) := by
      intro h
      rw [abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.2 ?_
      have hsc : (seqCount E (N + 1) h : ℝ) ≤ (N + 1 : ℝ) := by
        exact_mod_cast Cslib.Probability.PMF.seqCount_le E (N + 1) h
      calc u * (seqCount E (N + 1) h : ℝ)
          ≤ |u| * (seqCount E (N + 1) h : ℝ) :=
            mul_le_mul_of_nonneg_right (le_abs_self u) (Nat.cast_nonneg _)
        _ ≤ |u| * (N + 1 : ℝ) := mul_le_mul_of_nonneg_left hsc (abs_nonneg u)
    rw [tsum_toReal_seqProcess_step step N _ hC]
    have hstep_le : ∀ h ∈ (seqProcess step N).support,
        ∑' x : α, ((step N h) x).toReal *
          Real.exp (u * (seqCount E (N + 1) (Fin.snoc h x) : ℝ)) ≤
          Real.exp (u * (seqCount E N h : ℝ)) * (1 + p N * (Real.exp u - 1)) := by
      intro h hh
      have hrew : ∀ x : α,
          ((step N h) x).toReal * Real.exp (u * (seqCount E (N + 1) (Fin.snoc h x) : ℝ)) =
          Real.exp (u * (seqCount E N h : ℝ)) *
            (((step N h) x).toReal +
              ((step N h) x).toReal * (if x ∈ E N h then Real.exp u - 1 else 0)) := by
        intro x
        rw [seqCount_snoc]
        by_cases hx : x ∈ E N h
        · simp only [hx, ite_true, Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.exp_add]
          ring
        · simp only [hx, ite_false, add_zero, mul_zero]
          ring
      simp_rw [hrew]
      rw [tsum_mul_left]
      have hsum1 : Summable fun x : α => ((step N h) x).toReal :=
        PMF.summable_toReal (step N h)
      have hsum2 : Summable fun x : α =>
          ((step N h) x).toReal * (if x ∈ E N h then Real.exp u - 1 else 0) :=
        summable_toReal_mul_of_abs_le (step N h)
          (fun x => if x ∈ E N h then Real.exp u - 1 else 0) (C := |Real.exp u - 1|) fun x _ => by
            split_ifs <;> simp [abs_nonneg]
      rw [hsum1.tsum_add hsum2]
      have htot : ∑' x : α, ((step N h) x).toReal = 1 := PMF.tsum_toReal (step N h)
      have hind : ∑' x : α, ((step N h) x).toReal * (if x ∈ E N h then Real.exp u - 1 else 0) =
          ((step N h).toOuterMeasure (E N h)).toReal * (Real.exp u - 1) := by
        have hrew2 : ∀ x : α,
            ((step N h) x).toReal * (if x ∈ E N h then Real.exp u - 1 else 0) =
            ((E N h).indicator (fun y => (step N h) y) x).toReal * (Real.exp u - 1) := by
          intro x
          by_cases hx : x ∈ E N h <;> simp [Set.indicator, hx]
        simp_rw [hrew2]
        rw [tsum_mul_right, ← ENNReal.tsum_toReal_eq (fun x => by
          by_cases hx : x ∈ E N h
          · simp [Set.indicator, hx, (step N h).apply_ne_top]
          · simp [Set.indicator, hx]), PMF.toOuterMeasure_apply]
      rw [htot, hind]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (hcond N (Nat.lt_succ_self N) h hh))
        (Real.exp_pos _).le
    have hsumm_lhs : Summable fun h : Fin N → α =>
        ((seqProcess step N) h).toReal *
          ∑' x : α, ((step N h) x).toReal *
            Real.exp (u * (seqCount E (N + 1) (Fin.snoc h x) : ℝ)) := by
      refine summable_toReal_mul_of_abs_le (seqProcess step N) _
        (C := Real.exp (|u| * (N + 1 : ℝ))) ?_
      intro h _
      have hpos : 0 ≤ ∑' x : α, ((step N h) x).toReal *
          Real.exp (u * (seqCount E (N + 1) (Fin.snoc h x) : ℝ)) :=
        tsum_nonneg fun x => mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
      rw [abs_of_nonneg hpos]
      have hle1 : ∑' x : α, ((step N h) x).toReal *
          Real.exp (u * (seqCount E (N + 1) (Fin.snoc h x) : ℝ)) ≤
          ∑' x : α, ((step N h) x).toReal * Real.exp (|u| * (N + 1 : ℝ)) := by
        refine Summable.tsum_le_tsum (fun x => mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans (hC (Fin.snoc h x))) ENNReal.toReal_nonneg) ?_ ?_
        · exact summable_toReal_mul_of_abs_le (step N h) _ (C := Real.exp (|u| * (N + 1 : ℝ)))
            fun x _ => hC (Fin.snoc h x)
        · exact (PMF.summable_toReal (step N h)).mul_right _
      calc ∑' x : α, ((step N h) x).toReal *
            Real.exp (u * (seqCount E (N + 1) (Fin.snoc h x) : ℝ))
          ≤ ∑' x : α, ((step N h) x).toReal * Real.exp (|u| * (N + 1 : ℝ)) := hle1
        _ = (∑' x : α, ((step N h) x).toReal) * Real.exp (|u| * (N + 1 : ℝ)) := tsum_mul_right
        _ = Real.exp (|u| * (N + 1 : ℝ)) := by rw [PMF.tsum_toReal, one_mul]
    have hsumm_mid : Summable fun h : Fin N → α =>
        ((seqProcess step N) h).toReal *
          (Real.exp (u * (seqCount E N h : ℝ)) * (1 + p N * (Real.exp u - 1))) := by
      have hC' : ∀ h : Fin N → α,
          |Real.exp (u * (seqCount E N h : ℝ)) * (1 + p N * (Real.exp u - 1))| ≤
            Real.exp (|u| * (N : ℝ)) * (1 + p N * (Real.exp u - 1)) := by
        intro h
        rw [abs_mul, abs_of_pos (Real.exp_pos _),
          abs_of_nonneg (hp_nonneg N (Nat.lt_succ_self N))]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_)
          (hp_nonneg N (Nat.lt_succ_self N))
        have hsc : (seqCount E N h : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast Cslib.Probability.PMF.seqCount_le E N h
        calc u * (seqCount E N h : ℝ)
            ≤ |u| * (seqCount E N h : ℝ) :=
              mul_le_mul_of_nonneg_right (le_abs_self u) (Nat.cast_nonneg _)
          _ ≤ |u| * (N : ℝ) := mul_le_mul_of_nonneg_left hsc (abs_nonneg u)
      exact summable_toReal_mul_of_abs_le (seqProcess step N) _ (fun h _ => hC' h)
    have hle_mid : ∑' h : Fin N → α, ((seqProcess step N) h).toReal *
          ∑' x : α, ((step N h) x).toReal *
            Real.exp (u * (seqCount E (N + 1) (Fin.snoc h x) : ℝ)) ≤
        ∑' h : Fin N → α, ((seqProcess step N) h).toReal *
          (Real.exp (u * (seqCount E N h : ℝ)) * (1 + p N * (Real.exp u - 1))) := by
      refine hsumm_lhs.tsum_le_tsum (fun h => ?_) hsumm_mid
      by_cases hh : h ∈ (seqProcess step N).support
      · exact mul_le_mul_of_nonneg_left (hstep_le h hh) ENNReal.toReal_nonneg
      · have hzero : (seqProcess step N) h = 0 := by simpa [PMF.mem_support_iff] using hh
        simp [hzero]
    have hpull : ∑' h : Fin N → α, ((seqProcess step N) h).toReal *
          (Real.exp (u * (seqCount E N h : ℝ)) * (1 + p N * (Real.exp u - 1))) =
        (∑' h : Fin N → α, ((seqProcess step N) h).toReal *
          Real.exp (u * (seqCount E N h : ℝ))) * (1 + p N * (Real.exp u - 1)) := by
      simp_rw [← mul_assoc]
      exact tsum_mul_right
    rw [Finset.prod_range_succ]
    calc ∑' h : Fin N → α, ((seqProcess step N) h).toReal *
          ∑' x : α, ((step N h) x).toReal *
            Real.exp (u * (seqCount E (N + 1) (Fin.snoc h x) : ℝ))
        ≤ (∑' h : Fin N → α, ((seqProcess step N) h).toReal *
            Real.exp (u * (seqCount E N h : ℝ))) * (1 + p N * (Real.exp u - 1)) := by
          rw [← hpull]; exact hle_mid
      _ ≤ (∏ t ∈ Finset.range N, (1 + p t * (Real.exp u - 1))) *
            (1 + p N * (Real.exp u - 1)) := by
          refine mul_le_mul_of_nonneg_right ?_ (hp_nonneg N (Nat.lt_succ_self N))
          exact ih (fun t ht => hp_nonneg t (Nat.lt_succ_of_lt ht))
            (fun t ht h hh => hcond t (Nat.lt_succ_of_lt ht) h hh)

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
  classical
  intro μ
  have hμ0 : 0 ≤ μ := Finset.sum_nonneg fun t ht => hp0 t (Finset.mem_range.1 ht)
  have hμΔ : 0 < μ + Δ := by linarith
  set v : ℝ := Δ / (μ + Δ)
  have hv0 : 0 ≤ v := div_nonneg hΔ.le hμΔ.le
  set u : ℝ := Real.log (1 + v)
  have hu0 : 0 ≤ u := Real.log_nonneg (by linarith)
  have hexpu : Real.exp u = 1 + v := Real.exp_log (by linarith)
  have hmgf : ∑' h : Fin N → α, ((seqProcess step N) h).toReal *
      Real.exp (u * (seqCount E N h : ℝ)) ≤ Real.exp (v * μ) := by
    refine (seqProcess_exp_seqCount_le step E p N u
      (fun t ht => by have := hp0 t ht; have := Real.one_le_exp hu0; nlinarith)
      (fun t ht h hh => mul_le_mul_of_nonneg_right (hp t ht h hh)
        (sub_nonneg.2 (Real.one_le_exp hu0)))).trans ?_
    calc ∏ t ∈ Finset.range N, (1 + p t * (Real.exp u - 1))
        = ∏ t ∈ Finset.range N, (1 + p t * v) := by
          refine Finset.prod_congr rfl fun t _ => ?_; rw [hexpu]; ring
      _ ≤ ∏ t ∈ Finset.range N, Real.exp (p t * v) := by
          have hprod : ∀ m ≤ N,
              ∏ t ∈ Finset.range m, (1 + p t * v) ≤ ∏ t ∈ Finset.range m, Real.exp (p t * v) := by
            intro m hm
            induction m with
            | zero => simp
            | succ m ih =>
              rw [Finset.prod_range_succ, Finset.prod_range_succ]
              refine mul_le_mul (ih (Nat.le_of_succ_le hm))
                (by linarith [Real.add_one_le_exp (p m * v)]) ?_ ?_
              · have := hp0 m (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm)
                positivity
              · exact Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
          exact hprod N le_rfl
      _ = Real.exp (∑ t ∈ Finset.range N, p t * v) := (Real.exp_sum _ _).symm
      _ = Real.exp (v * μ) := by rw [← Finset.sum_mul, mul_comm]
  have hmarkov :
      ((seqProcess step N).toOuterMeasure {h | μ + Δ ≤ (seqCount E N h : ℝ)}).toReal *
        Real.exp (u * (μ + Δ)) ≤
      ∑' h : Fin N → α, ((seqProcess step N) h).toReal * Real.exp (u * (seqCount E N h : ℝ)) := by
    let S : Set (Fin N → α) := {h | μ + Δ ≤ (seqCount E N h : ℝ)}
    have hS : ((seqProcess step N).toOuterMeasure S).toReal * Real.exp (u * (μ + Δ)) =
        ∑' h : Fin N → α,
          (S.indicator (fun y => (seqProcess step N) y) h).toReal * Real.exp (u * (μ + Δ)) := by
      rw [tsum_mul_right, ← ENNReal.tsum_toReal_eq (fun h => by
        by_cases hh : h ∈ S
        · simp [Set.indicator, hh, (seqProcess step N).apply_ne_top]
        · simp [Set.indicator, hh]), PMF.toOuterMeasure_apply]
    rw [hS]
    have hsumL : Summable fun h : Fin N → α =>
        (S.indicator (fun y => (seqProcess step N) y) h).toReal * Real.exp (u * (μ + Δ)) := by
      refine Summable.mul_right _ ?_
      refine Summable.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg) (fun h => ?_)
        (PMF.summable_toReal (seqProcess step N))
      by_cases hh : h ∈ S
      · simp [Set.indicator, hh]
      · simp [Set.indicator, hh]
    have hsumR : Summable fun h : Fin N → α =>
        ((seqProcess step N) h).toReal * Real.exp (u * (seqCount E N h : ℝ)) :=
      summable_toReal_mul_of_abs_le (seqProcess step N) _ (C := Real.exp (u * N)) fun h _ => by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
          (by exact_mod_cast Cslib.Probability.PMF.seqCount_le E N h) hu0)
    refine hsumL.tsum_le_tsum (fun h => ?_) hsumR
    by_cases hh : h ∈ S
    · simp only [Set.indicator_of_mem hh]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hh hu0)
    · simp only [Set.indicator_of_notMem hh, ENNReal.toReal_zero, zero_mul]
      exact mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
  have hprob_le :
      ((seqProcess step N).toOuterMeasure {h | μ + Δ ≤ (seqCount E N h : ℝ)}).toReal ≤
        Real.exp (v * μ - u * (μ + Δ)) := by
    have h1 : ((seqProcess step N).toOuterMeasure {h | μ + Δ ≤ (seqCount E N h : ℝ)}).toReal ≤
        Real.exp (v * μ) / Real.exp (u * (μ + Δ)) :=
      (le_div_iff₀ (Real.exp_pos _)).2 (hmarkov.trans hmgf)
    rwa [← Real.exp_sub] at h1
  refine hprob_le.trans (Real.exp_le_exp.2 ?_)
  have hu_lb : v - v ^ 2 / 2 ≤ u := sub_sq_div_two_le_log_one_add hv0
  have h1 : v * μ - u * (μ + Δ) ≤ v * μ - (v - v ^ 2 / 2) * (μ + Δ) := by nlinarith
  have h2 : v * μ - (v - v ^ 2 / 2) * (μ + Δ) = -(Δ ^ 2 / (2 * μ + 2 * Δ)) := by
    dsimp only [v]
    field_simp [hμΔ.ne']
    ring
  linarith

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
      ((step t h).toOuterMeasure ((E t h)ᶜ)).toReal ≤ q t := by
    intro t ht h hh
    have hcompl : ((step t h).toOuterMeasure ((E t h)ᶜ)).toReal +
        ((step t h).toOuterMeasure (E t h)).toReal = 1 := by
      rw [add_comm]; exact PMF.toOuterMeasure_toReal_add_compl (step t h) (E t h)
    dsimp only [q]
    linarith [hp t ht h hh]
  have hμq : ∑ t ∈ Finset.range N, q t = (N : ℝ) - μ := by
    simp only [q, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one, μ]
  have hset : {h : Fin N → α | (seqCount E N h : ℝ) ≤ μ - Δ} =
      {h : Fin N → α | (∑ t ∈ Finset.range N, q t) + Δ ≤
        (seqCount (fun t h => (E t h)ᶜ) N h : ℝ)} := by
    ext h
    simp only [Set.mem_ofPred_eq, hμq]
    have hadd : (seqCount E N h : ℝ) + (seqCount (fun t h => (E t h)ᶜ) N h : ℝ) = (N : ℝ) := by
      exact_mod_cast seqCount_add_compl E N h
    constructor <;> intro hle <;> linarith
  rw [hset]
  simpa only [hμq] using azuma_bernoulli_upper step (fun t h => (E t h)ᶜ) q N hq0 hq hΔ

end Cslib.Probability
