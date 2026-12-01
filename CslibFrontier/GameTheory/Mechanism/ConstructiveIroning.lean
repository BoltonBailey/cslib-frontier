/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Mechanism.Bayesian
public import CslibFrontier.GameTheory.Mechanism.Ironing
import CslibFrontier.Foundations.Algebra.BigOperators.Fin
import CslibFrontier.Foundations.Data.Finset.ApplyUpdate
import CslibFrontier.Foundations.MeasureTheory.Integral.PiUpdate
import CslibFrontier.GameTheory.Mechanism.FirstPrice
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constructive Myerson ironing and unconditional irregular and BIC optimal auctions

This module completes the constructive half of Myerson's ironing theory ([Myerson1981];
[HartlineKarlin2007], §13.2.2, p. 337; Exercise 13.1 & Exercise 13.3, p. 360) and extends
Myerson's revenue optimality from dominant-strategy (`IsDSIC`) mechanisms to arbitrary
Bayes–Nash equilibria (`IsBayesNash`, including Bayesian incentive-compatible direct mechanisms
`IsBayesNash μ h (fun _ v => v)`) satisfying interim individual rationality (`IsInterimIR`).

1. **Quantile-space upper concave envelope and right slope** (`upperConcaveEnvelope`, `rightSlope`):
   for a continuous nonnegative curve `R` on `[0, M]` with `R 0 = R M = 0`, the pointwise infimum
   `R̂` of affine majorants on `[0, M]` is continuous and concave, matches `R` at `0` and `M`, is
   locally affine on every open gap where `R q < R̂ q`, and is recovered on `[0, M]` as the
   Lebesgue integral of its antitone right slope `rightSlope R̂ M`.
2. **Constructive continuous Myerson ironing** (`quantileValue`, `revenueCurve`, `revenueEnvelope`,
   `ironedVirtualValue`, `HasValueDensity.isIronedVirtualValue_ironedVirtualValue`):
   for an arbitrary `HasValueDensity μ f h` (`[IsFiniteMeasure μ]`, `0 < h`), with no regularity or
   bounded-density hypotheses, the survival-quantile map `v ↦ μ.real (Ioi v)` pushes `μ` forward to
   `volume.restrict (Icc 0 (μ.real univ))` (`HasValueDensity.measurePreserving_measureReal_Ioi`).
   Pulling back the right slope of the upper concave envelope of the Bulow–Roberts revenue curve
   `R(q) = q · V(q)` constructs `ironedVirtualValue μ h` satisfying `IsIronedVirtualValue μ f h`
   and `MonotoneOn (ironedVirtualValue μ h) (Ioi 0)`, with exact tail-integral uniqueness
   (`IsIronedVirtualValue.setIntegral_Ioi_eq_revenueEnvelope`).
3. **Constructive discrete Myerson ironing** (`DiscretePrior.ironedVirtualValue`,
   `DiscretePrior.isDiscreteIronedVirtualValue_ironedVirtualValue`,
   `IsDiscreteIronedVirtualValue.eq_ironedVirtualValue`, `expectedDiscreteSumPayment_le_ironed`):
   unconditional construction and uniqueness of discrete ironed virtual valuations via the upper
   concave hull of the discrete quantile revenue curve, yielding unconditional multi-bidder
   discrete optimality.
4. **Interim IR, Bayes–Nash / BIC optimality, and unconditional irregular auctions**
   (`Mechanism.IsInterimIR`, `Mechanism.IsBayesNash.integral_sum_payment_le_ironed`,
   `integral_sum_payment_le_ironed_myerson`,
   `Mechanism.IsBayesNash.integral_sum_payment_le_ironed_myerson`,
   `Vickrey.ironedOptimalAllocation`, `Vickrey.integral_sum_payment_le_ironed`,
   `Vickrey.IsBayesNash.integral_sum_payment_le_ironed`,
   `Vickrey.ironedSellerReserveAllocation`, `Vickrey.integral_profit_le_ironed_sellerReserve`,
   `Vickrey.IsBayesNash.integral_profit_le_ironed_sellerReserve`):
   unconditional irregular Myerson optimal auctions for general feasible sets, single-item
   auctions, and seller reservation values `v₀ ≥ 0`, with deterministic optimal allocations
   (`Vickrey.singleItemFeasible`) optimal across all single-item mechanisms (which may randomize
   their allocations in the probability simplex `Vickrey.singleItemSimplex`,
   `{y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1}`), both for pure-strategy Bayes–Nash equilibria
   `β : ι → ℝ → ℝ` (in particular all BIC direct mechanisms) and for DSIC mechanisms.

## References

* [R. B. Myerson, *Optimal Auction Design*][Myerson1981]
* [J. D. Hartline and A. R. Karlin, *Profit Maximization in Mechanism Design*][HartlineKarlin2007]
* [J. D. Hartline, *Mechanism Design and Approximation*][Hartline2021]
-/

open MeasureTheory Set Filter
open scoped Topology

public section

namespace Cslib.GameTheory.SingleParameter

/-! ### 1. Quantile-space upper concave envelope and right slope -/

section ConcaveEnvelope

/-- An affine function `t ↦ slope * t + intercept` dominating `R` on `[0, M]`. -/
private structure AffineMajorant (R : ℝ → ℝ) (M : ℝ) where
  slope : ℝ
  intercept : ℝ
  le : ∀ t ∈ Icc 0 M, R t ≤ slope * t + intercept

/-- The **upper concave envelope** of `R` on `[0, M]`: the pointwise infimum of all affine
functions dominating `R` on `[0, M]`. -/
noncomputable def upperConcaveEnvelope (R : ℝ → ℝ) (M q : ℝ) : ℝ :=
  ⨅ p : AffineMajorant R M, p.slope * q + p.intercept

private theorem affineMajorant_nonempty {R : ℝ → ℝ} {M C : ℝ} (hC : ∀ t ∈ Icc 0 M, R t ≤ C) :
    Nonempty (AffineMajorant R M) :=
  ⟨⟨0, C, fun t ht => by simpa only [zero_mul, zero_add] using hC t ht⟩⟩

private theorem upperConcaveEnvelope_bddBelow {R : ℝ → ℝ} {M q : ℝ} (hq : q ∈ Icc 0 M) :
    BddBelow (range fun p : AffineMajorant R M => p.slope * q + p.intercept) :=
  ⟨R q, by rintro _ ⟨p, rfl⟩; exact p.le q hq⟩

theorem le_upperConcaveEnvelope {R : ℝ → ℝ} {M C q : ℝ} (hC : ∀ t ∈ Icc 0 M, R t ≤ C)
    (hq : q ∈ Icc 0 M) : R q ≤ upperConcaveEnvelope R M q := by
  have : Nonempty (AffineMajorant R M) := affineMajorant_nonempty hC
  exact le_ciInf fun p => p.le q hq

theorem upperConcaveEnvelope_le {R : ℝ → ℝ} {M q a b : ℝ} (hq : q ∈ Icc 0 M)
    (hL : ∀ t ∈ Icc 0 M, R t ≤ a * t + b) :
    upperConcaveEnvelope R M q ≤ a * q + b :=
  ciInf_le (upperConcaveEnvelope_bddBelow hq) ⟨a, b, hL⟩

theorem concaveOn_upperConcaveEnvelope {R : ℝ → ℝ} {M C : ℝ} (hC : ∀ t ∈ Icc 0 M, R t ≤ C) :
    ConcaveOn ℝ (Icc 0 M) (upperConcaveEnvelope R M) := by
  have : Nonempty (AffineMajorant R M) := affineMajorant_nonempty hC
  refine ⟨convex_Icc 0 M, fun x hx y hy a b ha hb hab => ?_⟩
  refine le_ciInf fun p => ?_
  have hpx : upperConcaveEnvelope R M x ≤ p.slope * x + p.intercept :=
    ciInf_le (upperConcaveEnvelope_bddBelow hx) p
  have hpy : upperConcaveEnvelope R M y ≤ p.slope * y + p.intercept :=
    ciInf_le (upperConcaveEnvelope_bddBelow hy) p
  have hlin : a * (p.slope * x + p.intercept) + b * (p.slope * y + p.intercept) =
      p.slope * (a * x + b * y) + p.intercept := by
    calc a * (p.slope * x + p.intercept) + b * (p.slope * y + p.intercept)
        = p.slope * (a * x + b * y) + (a + b) * p.intercept := by ring
      _ = p.slope * (a * x + b * y) + p.intercept := by rw [hab, one_mul]
  simpa only [smul_eq_mul] using
    (add_le_add (mul_le_mul_of_nonneg_left hpx ha) (mul_le_mul_of_nonneg_left hpy hb)).trans_eq hlin

private theorem upperConcaveEnvelope_zero_of_continuous {R : ℝ → ℝ} {M B : ℝ} (hM : 0 < M)
    (hcont : ContinuousOn R (Icc 0 M)) (hR0 : R 0 = 0) (hRnn : ∀ t ∈ Icc 0 M, 0 ≤ R t)
    (hRB : ∀ t ∈ Icc 0 M, R t ≤ B) :
    upperConcaveEnvelope R M 0 = 0 ∧
      ContinuousWithinAt (upperConcaveEnvelope R M) (Icc 0 M) 0 := by
  have hB0 : 0 ≤ B := (hRnn 0 ⟨le_rfl, hM.le⟩).trans (hRB 0 ⟨le_rfl, hM.le⟩)
  have hbound : ∀ ε > 0, ∃ δ > 0, ∀ q ∈ Icc 0 M, q < δ → upperConcaveEnvelope R M q ≤ ε := by
    intro ε hε
    have hcont0 : ContinuousWithinAt R (Icc 0 M) 0 := hcont 0 ⟨le_rfl, hM.le⟩
    rw [Metric.continuousWithinAt_iff] at hcont0
    obtain ⟨δ, hδ, hclose⟩ := hcont0 (ε / 2) (half_pos hε)
    refine ⟨min δ (ε / 2 * δ / (B + 1)), lt_min hδ (by positivity), fun q hq hqδ => ?_⟩
    have hL : ∀ t ∈ Icc 0 M, R t ≤ ((B + 1) / δ) * t + ε / 2 := by
      intro t ht
      by_cases htδ : t < δ
      · have hdist : dist t 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
          exact htδ
        have hR := hclose ht hdist
        rw [Real.dist_eq, hR0, sub_zero, abs_of_nonneg (hRnn t ht)] at hR
        have hterm : 0 ≤ ((B + 1) / δ) * t := mul_nonneg (by positivity) ht.1
        linarith
      · have htge : δ ≤ t := le_of_not_gt htδ
        have h1 : B + 1 ≤ ((B + 1) / δ) * t := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
          exact mul_le_mul_of_nonneg_left htge (by linarith)
        linarith [hRB t ht]
    have hle := upperConcaveEnvelope_le hq hL
    have hq2 : q < ε / 2 * δ / (B + 1) := lt_of_lt_of_le hqδ (min_le_right _ _)
    have hprod : ((B + 1) / δ) * q ≤ ε / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hδ]
      have hB1 : (0 : ℝ) < B + 1 := by linarith
      have := (lt_div_iff₀ hB1).1 hq2
      linarith
    linarith
  have hval0 : upperConcaveEnvelope R M 0 = 0 := by
    refine le_antisymm ?_ (by simpa only [hR0] using le_upperConcaveEnvelope hRB ⟨le_rfl, hM.le⟩)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨δ, hδ, hle⟩ := hbound ε hε
    simpa only [zero_add] using hle 0 ⟨le_rfl, hM.le⟩ hδ
  refine ⟨hval0, ?_⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hle⟩ := hbound (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun q hq hqdist => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hq.1] at hqdist
  rw [Real.dist_eq, hval0, sub_zero,
    abs_of_nonneg ((hRnn q hq).trans (le_upperConcaveEnvelope hRB hq))]
  linarith [hle q hq hqdist]

private theorem upperConcaveEnvelope_right_of_continuous {R : ℝ → ℝ} {M B : ℝ} (hM : 0 < M)
    (hcont : ContinuousOn R (Icc 0 M)) (hRM : R M = 0) (hRnn : ∀ t ∈ Icc 0 M, 0 ≤ R t)
    (hRB : ∀ t ∈ Icc 0 M, R t ≤ B) :
    upperConcaveEnvelope R M M = 0 ∧
      ContinuousWithinAt (upperConcaveEnvelope R M) (Icc 0 M) M := by
  have hB0 : 0 ≤ B := (hRnn 0 ⟨le_rfl, hM.le⟩).trans (hRB 0 ⟨le_rfl, hM.le⟩)
  have hbound : ∀ ε > 0, ∃ δ > 0, ∀ q ∈ Icc 0 M, M - q < δ → upperConcaveEnvelope R M q ≤ ε := by
    intro ε hε
    have hcontM : ContinuousWithinAt R (Icc 0 M) M := hcont M ⟨hM.le, le_rfl⟩
    rw [Metric.continuousWithinAt_iff] at hcontM
    obtain ⟨δ, hδ, hclose⟩ := hcontM (ε / 2) (half_pos hε)
    refine ⟨min δ (ε / 2 * δ / (B + 1)), lt_min hδ (by positivity), fun q hq hqδ => ?_⟩
    have hL : ∀ t ∈ Icc 0 M, R t ≤ (-(B + 1) / δ) * t + (((B + 1) / δ) * M + ε / 2) := by
      intro t ht
      have hrw : (-(B + 1) / δ) * t + (((B + 1) / δ) * M + ε / 2) =
          ((B + 1) / δ) * (M - t) + ε / 2 := by ring
      rw [hrw]
      by_cases htδ : M - t < δ
      · have hdist : dist t M < δ := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht.2)]
          exact htδ
        have hR := hclose ht hdist
        rw [Real.dist_eq, hRM, sub_zero, abs_of_nonneg (hRnn t ht)] at hR
        have hterm : 0 ≤ ((B + 1) / δ) * (M - t) :=
          mul_nonneg (by positivity) (sub_nonneg.2 ht.2)
        linarith
      · have htge : δ ≤ M - t := le_of_not_gt htδ
        have h1 : B + 1 ≤ ((B + 1) / δ) * (M - t) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
          exact mul_le_mul_of_nonneg_left htge (by linarith)
        linarith [hRB t ht]
    have hle := upperConcaveEnvelope_le hq hL
    have hq2 : M - q < ε / 2 * δ / (B + 1) := lt_of_lt_of_le hqδ (min_le_right _ _)
    have hprod : ((B + 1) / δ) * (M - q) ≤ ε / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hδ]
      have hB1 : (0 : ℝ) < B + 1 := by linarith
      have := (lt_div_iff₀ hB1).1 hq2
      linarith
    have hrw : (-(B + 1) / δ) * q + (((B + 1) / δ) * M + ε / 2) =
        ((B + 1) / δ) * (M - q) + ε / 2 := by ring
    rw [hrw] at hle
    linarith
  have hvalM : upperConcaveEnvelope R M M = 0 := by
    refine le_antisymm ?_ (by simpa only [hRM] using le_upperConcaveEnvelope hRB ⟨hM.le, le_rfl⟩)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨δ, hδ, hle⟩ := hbound ε hε
    simpa only [zero_add] using hle M ⟨hM.le, le_rfl⟩ (by simpa only [sub_self] using hδ)
  refine ⟨hvalM, ?_⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hle⟩ := hbound (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun q hq hqdist => ?_⟩
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hq.2)] at hqdist
  rw [Real.dist_eq, hvalM, sub_zero,
    abs_of_nonneg ((hRnn q hq).trans (le_upperConcaveEnvelope hRB hq))]
  linarith [hle q hq hqdist]

private theorem continuousOn_upperConcaveEnvelope {R : ℝ → ℝ} {M B : ℝ} (hM : 0 < M)
    (hcont : ContinuousOn R (Icc 0 M)) (hR0 : R 0 = 0) (hRM : R M = 0)
    (hRnn : ∀ t ∈ Icc 0 M, 0 ≤ R t) (hRB : ∀ t ∈ Icc 0 M, R t ≤ B) :
    ContinuousOn (upperConcaveEnvelope R M) (Icc 0 M) := by
  have h0 := (upperConcaveEnvelope_zero_of_continuous hM hcont hR0 hRnn hRB).2
  have h1 := (upperConcaveEnvelope_right_of_continuous hM hcont hRM hRnn hRB).2
  have hint := (concaveOn_upperConcaveEnvelope hRB).continuousOn_interior
  rw [interior_Icc] at hint
  intro q hq
  rcases hq.1.eq_or_lt with rfl | hq0
  · exact h0
  · rcases hq.2.eq_or_lt with rfl | hqM
    · exact h1
    · exact (hint q ⟨hq0, hqM⟩).continuousAt (Ioo_mem_nhds hq0 hqM) |>.continuousWithinAt

/-- Outside `[a, b]`, a concave function on `[0, M]` lies below its secant line through
`(a, G a)` and `(b, G b)`. -/
private theorem concaveOn_le_secant_outside {G : ℝ → ℝ} {M a b q : ℝ}
    (hG : ConcaveOn ℝ (Icc 0 M) G) (ha : a ∈ Icc 0 M) (hb : b ∈ Icc 0 M) (hab : a < b)
    (hq : q ∈ Icc 0 M) (hout : q ≤ a ∨ b ≤ q) :
    G q ≤ G a + ((G b - G a) / (b - a)) * (q - a) := by
  rcases hout with hqa | hbq
  · rcases hqa.eq_or_lt with rfl | hqa
    · simp
    · have hslope := hG.slope_anti_adjacent hq hb hqa hab
      have h1 : 0 < a - q := sub_pos.2 hqa
      have h2 : 0 < b - a := sub_pos.2 hab
      rw [div_le_div_iff₀ h2 h1] at hslope
      have h3 : G q - G a ≤ ((G b - G a) / (b - a)) * (q - a) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ h2]
        nlinarith
      linarith
  · rcases hbq.eq_or_lt with hba | hbq
    · rw [← hba]
      have hne : b - a ≠ 0 := (sub_pos.2 hab).ne'
      rw [div_mul_cancel₀ _ hne]
      linarith
    · have hslope := hG.slope_anti_adjacent ha hq hab hbq
      have h1 : 0 < q - b := sub_pos.2 hbq
      have h2 : 0 < b - a := sub_pos.2 hab
      rw [div_le_div_iff₀ h1 h2] at hslope
      have h3 : G q - G a ≤ ((G b - G a) / (b - a)) * (q - a) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ h2]
        nlinarith
      linarith

/-- Inside `[a, b]`, a concave function on `[0, M]` lies above its secant line through
`(a, G a)` and `(b, G b)`. -/
private theorem secant_le_concaveOn_inside {G : ℝ → ℝ} {M a b q : ℝ}
    (hG : ConcaveOn ℝ (Icc 0 M) G) (ha : a ∈ Icc 0 M) (hb : b ∈ Icc 0 M) (hab : a < b)
    (hq : q ∈ Icc a b) :
    G a + ((G b - G a) / (b - a)) * (q - a) ≤ G q := by
  rcases hq.1.eq_or_lt with rfl | haq
  · simp
  · rcases hq.2.eq_or_lt with hqb | hqb
    · rw [hqb]
      have hne : b - a ≠ 0 := (sub_pos.2 hab).ne'
      rw [div_mul_cancel₀ _ hne]
      linarith
    · have hslope := hG.slope_anti_adjacent ha hb haq hqb
      have h1 : 0 < b - q := sub_pos.2 hqb
      have h2 : 0 < q - a := sub_pos.2 haq
      have h3 : 0 < b - a := sub_pos.2 hab
      rw [div_le_div_iff₀ h1 h2] at hslope
      have h4 : ((G b - G a) / (b - a)) * (q - a) ≤ G q - G a := by
        rw [div_mul_eq_mul_div, div_le_iff₀ h3]
        nlinarith
      linarith

/-- Given continuous functions `f ≤ g` on `[0, M]` that agree at `0` and `M` and satisfy
`f q₀ < g q₀` at `q₀ ∈ (0, M)`, there exist `a < q₀ < b` in `[0, M]` where `f` and `g` agree at
`a` and `b` and `f q < g q` throughout `(a, b)`. -/
private theorem exists_enclosing_eq_interval {f g : ℝ → ℝ} {M q₀ : ℝ} (hM : 0 < M)
    (hf : ContinuousOn f (Icc 0 M)) (hg : ContinuousOn g (Icc 0 M))
    (h0 : f 0 = g 0) (hM_eq : f M = g M) (hle : ∀ q ∈ Icc 0 M, f q ≤ g q)
    (hq₀ : q₀ ∈ Ioo 0 M) (hlt : f q₀ < g q₀) :
    ∃ a b : ℝ, a ∈ Icc 0 M ∧ b ∈ Icc 0 M ∧ a < q₀ ∧ q₀ < b ∧
      f a = g a ∧ f b = g b ∧ ∀ q ∈ Ioo a b, f q < g q := by
  set S_eq : Set ℝ := {q ∈ Icc 0 M | f q = g q}
  have hS_closed : IsClosed S_eq := by
    have hdiff : ContinuousOn (fun q => g q - f q) (Icc 0 M) := hg.sub hf
    have hpre : S_eq = Icc 0 M ∩ (fun q => g q - f q) ⁻¹' {0} := by
      ext q
      simp only [S_eq, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_singleton_iff]
      exact and_congr_right fun _ => ⟨fun h => by linarith, fun h => by linarith⟩
    rw [hpre]
    exact hdiff.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  set L : Set ℝ := S_eq ∩ Iic q₀
  set U : Set ℝ := S_eq ∩ Ici q₀
  have hL_ne : L.Nonempty := ⟨0, ⟨⟨le_rfl, hM.le⟩, h0⟩, hq₀.1.le⟩
  have hU_ne : U.Nonempty := ⟨M, ⟨⟨hM.le, le_rfl⟩, hM_eq⟩, hq₀.2.le⟩
  have hL_bdd : BddAbove L := ⟨q₀, fun _ h => h.2⟩
  have hU_bdd : BddBelow U := ⟨q₀, fun _ h => h.2⟩
  set a : ℝ := sSup L
  set b : ℝ := sInf U
  have ha_mem : a ∈ L := (hS_closed.inter isClosed_Iic).csSup_mem hL_ne hL_bdd
  have hb_mem : b ∈ U := (hS_closed.inter isClosed_Ici).csInf_mem hU_ne hU_bdd
  have ha_lt : a < q₀ := lt_of_le_of_ne ha_mem.2 fun h => by
    have := ha_mem.1.2; rw [h] at this; linarith
  have hb_gt : q₀ < b := lt_of_le_of_ne hb_mem.2 fun h => by
    have := hb_mem.1.2; rw [← h] at this; linarith
  refine ⟨a, b, ha_mem.1.1, hb_mem.1.1, ha_lt, hb_gt, ha_mem.1.2, hb_mem.1.2, fun q hq => ?_⟩
  have hqM : q ∈ Icc 0 M := ⟨ha_mem.1.1.1.trans hq.1.le, hq.2.le.trans hb_mem.1.1.2⟩
  refine lt_of_le_of_ne (hle q hqM) fun heq => ?_
  rcases le_total q q₀ with hle' | hge'
  · exact not_le.2 hq.1 (le_csSup hL_bdd ⟨⟨hqM, heq⟩, hle'⟩)
  · exact not_le.2 hq.2 (csInf_le hU_bdd ⟨⟨hqM, heq⟩, hge'⟩)

/-- **Local affineness on strict-gap intervals**: wherever `R q₀ < upperConcaveEnvelope R M q₀`
in `(0, M)`, `upperConcaveEnvelope R M` agrees with a single affine function on an open interval
containing `q₀`. -/
private theorem upperConcaveEnvelope_locally_affine {R : ℝ → ℝ} {M B q₀ : ℝ} (hM : 0 < M)
    (hcont : ContinuousOn R (Icc 0 M)) (hR0 : R 0 = 0) (hRM : R M = 0)
    (hRnn : ∀ t ∈ Icc 0 M, 0 ≤ R t) (hRB : ∀ t ∈ Icc 0 M, R t ≤ B)
    (hq₀ : q₀ ∈ Ioo 0 M) (hlt : R q₀ < upperConcaveEnvelope R M q₀) :
    ∃ a b m c : ℝ, 0 ≤ a ∧ a < q₀ ∧ q₀ < b ∧ b ≤ M ∧
      ∀ q ∈ Icc a b, upperConcaveEnvelope R M q = m * q + c := by
  set Rhat := upperConcaveEnvelope R M
  have hconc : ConcaveOn ℝ (Icc 0 M) Rhat := concaveOn_upperConcaveEnvelope hRB
  have hcontHat : ContinuousOn Rhat (Icc 0 M) :=
    continuousOn_upperConcaveEnvelope hM hcont hR0 hRM hRnn hRB
  have hRhat0 : Rhat 0 = 0 := (upperConcaveEnvelope_zero_of_continuous hM hcont hR0 hRnn hRB).1
  have hRhatM : Rhat M = 0 := (upperConcaveEnvelope_right_of_continuous hM hcont hRM hRnn hRB).1
  obtain ⟨a, b, haM, hbM, ha_lt, hb_gt, ha_eq, hb_eq, hgap⟩ :=
    exists_enclosing_eq_interval hM hcont hcontHat (hR0.trans hRhat0.symm) (hRM.trans hRhatM.symm)
      (fun q hq => le_upperConcaveEnvelope hRB hq) hq₀ hlt
  have hab : a < b := ha_lt.trans hb_gt
  set m : ℝ := (Rhat b - Rhat a) / (b - a)
  set c : ℝ := Rhat a - m * a
  have hlin_eq : ∀ q, m * q + c = Rhat a + ((Rhat b - Rhat a) / (b - a)) * (q - a) := fun q => by
    simp only [m, c]; ring
  have hcont_diff : ContinuousOn (fun q => R q - (m * q + c)) (Icc a b) :=
    (hcont.mono (Icc_subset_Icc haM.1 hbM.2)).sub
      ((continuous_const.mul continuous_id).add continuous_const).continuousOn
  obtain ⟨qStar, hqStar_mem, hqStar_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab.le) hcont_diff
  set d : ℝ := R qStar - (m * qStar + c)
  have hd_nonneg : 0 ≤ d := by
    have hmax_a : R a - (m * a + c) ≤ R qStar - (m * qStar + c) := hqStar_max ⟨le_rfl, hab.le⟩
    have ha_val : R a - (m * a + c) = 0 := by
      rw [hlin_eq, sub_self, mul_zero, add_zero, ha_eq, sub_self]
    linarith
  have hmaj : ∀ t ∈ Icc 0 M, R t ≤ m * t + (c + d) := by
    intro t ht
    by_cases htab : t ∈ Icc a b
    · have hmax : R t - (m * t + c) ≤ d := hqStar_max htab
      linarith
    · have hout : t ≤ a ∨ b ≤ t := by
        simp only [mem_Icc, not_and_or, not_le] at htab
        exact htab.elim (fun h => Or.inl h.le) (fun h => Or.inr h.le)
      have hsec := concaveOn_le_secant_outside hconc haM hbM hab ht hout
      rw [← hlin_eq] at hsec
      linarith [le_upperConcaveEnvelope hRB ht]
  have hqStar_eq : Rhat qStar = R qStar := by
    have hqStarM : qStar ∈ Icc 0 M := ⟨haM.1.trans hqStar_mem.1, hqStar_mem.2.trans hbM.2⟩
    have h1 : Rhat qStar ≤ m * qStar + (c + d) := upperConcaveEnvelope_le hqStarM hmaj
    have h2 : m * qStar + (c + d) = R qStar := by simp only [d]; ring
    exact le_antisymm (h1.trans_eq h2) (le_upperConcaveEnvelope hRB hqStarM)
  have hd_zero : d = 0 := by
    rcases hqStar_mem.1.eq_or_lt with hqa | hlt_a
    · dsimp only [d]
      rw [← hqa, hlin_eq, sub_self, mul_zero, add_zero, ha_eq, sub_self]
    · rcases hqStar_mem.2.eq_or_lt with hqb | hlt_b
      · have hne : b - a ≠ 0 := (sub_pos.2 hab).ne'
        dsimp only [d]
        rw [hqb, hlin_eq, hb_eq, div_mul_cancel₀ _ hne]
        ring
      · exact absurd hqStar_eq.symm (hgap qStar ⟨hlt_a, hlt_b⟩).ne
  refine ⟨a, b, m, c, haM.1, ha_lt, hb_gt, hbM.2, fun q hq => ?_⟩
  have hqM : q ∈ Icc 0 M := ⟨haM.1.trans hq.1, hq.2.trans hbM.2⟩
  have hle1 : Rhat q ≤ m * q + c := by
    simpa only [hd_zero, add_zero] using upperConcaveEnvelope_le hqM hmaj
  have hle2 : m * q + c ≤ Rhat q := by
    rw [hlin_eq]
    exact secant_le_concaveOn_inside hconc haM hbM hab hq
  exact le_antisymm hle1 hle2

/-- The **right slope** (right directional derivative) of a concave function `G` on `(0, M)`:
`sSup { (G t - G q) / (t - q) | t ∈ (q, M) }`. -/
noncomputable def rightSlope (G : ℝ → ℝ) (M q : ℝ) : ℝ :=
  sSup ((fun t => (G t - G q) / (t - q)) '' Ioo q M)

private theorem rightSlope_bddAbove {G : ℝ → ℝ} {M q : ℝ} (hG : ConcaveOn ℝ (Icc 0 M) G)
    (hq : q ∈ Ioo 0 M) :
    BddAbove ((fun t => (G t - G q) / (t - q)) '' Ioo q M) := by
  refine ⟨(G q - G 0) / (q - 0), ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact hG.slope_anti_adjacent ⟨le_rfl, (hq.1.trans hq.2).le⟩ ⟨(hq.1.trans ht.1).le, ht.2.le⟩
    hq.1 ht.1

private theorem secant_le_rightSlope {G : ℝ → ℝ} {M q t : ℝ} (hG : ConcaveOn ℝ (Icc 0 M) G)
    (hq : q ∈ Ioo 0 M) (ht : t ∈ Ioo q M) :
    (G t - G q) / (t - q) ≤ rightSlope G M q :=
  le_csSup (rightSlope_bddAbove hG hq) ⟨t, ht, rfl⟩

private theorem rightSlope_le_left_secant {G : ℝ → ℝ} {M s q : ℝ} (hG : ConcaveOn ℝ (Icc 0 M) G)
    (hs : s ∈ Icc 0 M) (hq : q ∈ Ioo 0 M) (hsq : s < q) :
    rightSlope G M q ≤ (G q - G s) / (q - s) := by
  have hne : ((fun t => (G t - G q) / (t - q)) '' Ioo q M).Nonempty :=
    (nonempty_Ioo.2 hq.2).image _
  refine csSup_le hne ?_
  rintro _ ⟨t, ht, rfl⟩
  exact hG.slope_anti_adjacent hs ⟨(hq.1.trans ht.1).le, ht.2.le⟩ hsq ht.1

private theorem rightSlope_le_secant_le {G : ℝ → ℝ} {M q₁ q₂ : ℝ} (hG : ConcaveOn ℝ (Icc 0 M) G)
    (hq₁ : q₁ ∈ Ioo 0 M) (hq₂ : q₂ ∈ Ioo 0 M) (h12 : q₁ < q₂) :
    rightSlope G M q₂ ≤ (G q₂ - G q₁) / (q₂ - q₁) ∧
      (G q₂ - G q₁) / (q₂ - q₁) ≤ rightSlope G M q₁ :=
  ⟨rightSlope_le_left_secant hG ⟨hq₁.1.le, hq₁.2.le⟩ hq₂ h12,
    secant_le_rightSlope hG hq₁ ⟨h12, hq₂.2⟩⟩

private theorem antitoneOn_rightSlope {G : ℝ → ℝ} {M : ℝ} (hG : ConcaveOn ℝ (Icc 0 M) G) :
    AntitoneOn (rightSlope G M) (Ioo 0 M) := by
  intro q₁ hq₁ q₂ hq₂ h12
  rcases h12.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have h := rightSlope_le_secant_le hG hq₁ hq₂ hlt
    exact h.1.trans h.2

/-- For concave `G` on `[0, M]` and `x < y < z` in `[0, M]`, the secant slope on `[x, z]` is at
most the secant slope on `[x, y]`. -/
private theorem concaveOn_secant_anti_right {G : ℝ → ℝ} {M x y z : ℝ}
    (hG : ConcaveOn ℝ (Icc 0 M) G) (hx : x ∈ Icc 0 M) (hz : z ∈ Icc 0 M)
    (hxy : x < y) (hyz : y < z) :
    (G z - G x) / (z - x) ≤ (G y - G x) / (y - x) := by
  have h1 := hG.slope_anti_adjacent hx hz hxy hyz
  have hsub1 : 0 < y - x := sub_pos.2 hxy
  have hsub2 : 0 < z - y := sub_pos.2 hyz
  have hsub3 : 0 < z - x := sub_pos.2 (hxy.trans hyz)
  rw [div_le_div_iff₀ hsub2 hsub1] at h1
  rw [div_le_div_iff₀ hsub3 hsub1]
  nlinarith

private theorem rightSlope_eq_of_hasDerivAt {G : ℝ → ℝ} {M q d : ℝ} (hG : ConcaveOn ℝ (Icc 0 M) G)
    (hq : q ∈ Ioo 0 M) (hd : HasDerivAt G d q) : rightSlope G M q = d := by
  have hlim : Tendsto (fun t => (G t - G q) / (t - q)) (𝓝[>] q) (𝓝 d) := by
    have hsub : Ioi q ⊆ {q}ᶜ := fun _ ht => ne_of_gt ht
    have h1 := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left (nhdsWithin_mono q hsub)
    refine h1.congr' (Eventually.of_forall fun t => ?_)
    simp only [slope_def_field]
  refine le_antisymm ?_ ?_
  · have hne : ((fun t => (G t - G q) / (t - q)) '' Ioo q M).Nonempty :=
      (nonempty_Ioo.2 hq.2).image _
    refine csSup_le hne ?_
    rintro _ ⟨t, ht, rfl⟩
    refine ge_of_tendsto hlim ?_
    have hev : Ioo q t ∈ 𝓝[>] q := Ioo_mem_nhdsGT ht.1
    filter_upwards [hev] with s hs
    exact concaveOn_secant_anti_right hG ⟨hq.1.le, hq.2.le⟩ ⟨(hq.1.trans ht.1).le, ht.2.le⟩
      hs.1 hs.2
  · refine le_of_tendsto hlim ?_
    have hev : Ioo q M ∈ 𝓝[>] q := Ioo_mem_nhdsGT hq.2
    filter_upwards [hev] with t ht
    exact secant_le_rightSlope hG hq ht

private theorem rightSlope_eq_of_affine {G : ℝ → ℝ} {M a b m c q : ℝ}
    (hG : ConcaveOn ℝ (Icc 0 M) G) (ha : 0 ≤ a) (hb : b ≤ M) (hq : q ∈ Ioo a b)
    (haff : ∀ t ∈ Icc a b, G t = m * t + c) : rightSlope G M q = m := by
  have hqM : q ∈ Ioo 0 M := ⟨ha.trans_lt hq.1, hq.2.trans_le hb⟩
  have hd : HasDerivAt G m q := by
    have hlin : HasDerivAt (fun t : ℝ => m * t + c) m q := by
      simpa only [id_eq, mul_one, add_zero] using ((hasDerivAt_id q).const_mul m).add_const c
    refine hlin.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds hq.1 hq.2] with t ht
    exact haff t ht
  exact rightSlope_eq_of_hasDerivAt hG hqM hd

private theorem lipschitzOnWith_of_concaveOn {G : ℝ → ℝ} {M a b : ℝ} (hG : ConcaveOn ℝ (Icc 0 M) G)
    (ha : 0 < a) (hab : a ≤ b) (hb : b < M) :
    ∃ K : NNReal, LipschitzOnWith K G (Icc a b) := by
  set Lhi : ℝ := (G a - G 0) / (a - 0)
  set Llo : ℝ := (G M - G b) / (M - b)
  set Kreal : ℝ := max |Lhi| |Llo|
  refine ⟨Kreal.toNNReal, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  have hmain : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y → dist (G x) (G y) ≤ Kreal * dist x y := by
    intro x hx y hy hxy
    have h0M : (0 : ℝ) ∈ Icc 0 M := ⟨le_rfl, (ha.trans_le hab |>.trans hb).le⟩
    have hMM : M ∈ Icc 0 M := ⟨(ha.trans_le hab |>.trans hb).le, le_rfl⟩
    have hxI : x ∈ Ioo 0 M := ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩
    have hyI : y ∈ Ioo 0 M := ⟨ha.trans_le hy.1, hy.2.trans_lt hb⟩
    have hslope_hi : (G y - G x) / (y - x) ≤ Lhi := by
      have h1 : (G y - G x) / (y - x) ≤ (G x - G 0) / (x - 0) :=
        hG.slope_anti_adjacent h0M ⟨hyI.1.le, hyI.2.le⟩ hxI.1 hxy
      have h2 : (G x - G 0) / (x - 0) ≤ (G a - G 0) / (a - 0) := by
        rcases hx.1.eq_or_lt with hax | hax
        · rw [hax]
        · exact concaveOn_secant_anti_right hG h0M ⟨hxI.1.le, hxI.2.le⟩ ha hax
      exact h1.trans h2
    have hslope_lo : Llo ≤ (G y - G x) / (y - x) := by
      have h1 : (G M - G y) / (M - y) ≤ (G y - G x) / (y - x) :=
        hG.slope_anti_adjacent ⟨hxI.1.le, hxI.2.le⟩ hMM hxy hyI.2
      have h2 : (G M - G b) / (M - b) ≤ (G M - G y) / (M - y) := by
        rcases hy.2.eq_or_lt with hyb | hyb
        · rw [hyb]
        · have hs := hG.slope_anti_adjacent ⟨hyI.1.le, hyI.2.le⟩ hMM hyb hb
          have hsub1 : 0 < M - b := sub_pos.2 hb
          have hsub2 : 0 < b - y := sub_pos.2 hyb
          have hsub3 : 0 < M - y := sub_pos.2 hyI.2
          rw [div_le_div_iff₀ hsub1 hsub2] at hs
          rw [div_le_div_iff₀ hsub1 hsub3]
          nlinarith
      exact h2.trans h1
    have habs : |(G y - G x) / (y - x)| ≤ Kreal :=
      abs_le.2 ⟨by linarith [neg_abs_le Llo, le_max_right |Lhi| |Llo|],
        hslope_hi.trans ((le_abs_self Lhi).trans (le_max_left |Lhi| |Llo|))⟩
    have hyx : 0 < y - x := sub_pos.2 hxy
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm x y, abs_sub_comm (G x) (G y), abs_of_pos hyx]
    rwa [abs_div, abs_of_pos hyx, div_le_iff₀ hyx] at habs
  intro x hx y hy
  rw [Real.coe_toNNReal _ (by positivity)]
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact hmain x hx y hy hxy
  · simp
  · rw [dist_comm, dist_comm x y]
    exact hmain y hy x hx hyx

private theorem intervalIntegral_rightSlope_eq_sub {G : ℝ → ℝ} {M a b : ℝ}
    (hG : ConcaveOn ℝ (Icc 0 M) G) (ha : 0 < a) (hab : a ≤ b) (hb : b < M) :
    ∫ q in a..b, rightSlope G M q = G b - G a := by
  obtain ⟨K, hLip⟩ := lipschitzOnWith_of_concaveOn hG ha hab hb
  have hac : AbsolutelyContinuousOnInterval G a b :=
    (uIcc_of_le hab ▸ hLip).absolutelyContinuousOnInterval
  rw [← hac.integral_deriv_eq_sub]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hac.ae_differentiableAt, volume.ae_ne b] with q hdiff hqb hq
  rw [uIoc_of_le hab] at hq
  have hqIcc : q ∈ uIcc a b := by rw [uIcc_of_le hab]; exact ⟨hq.1.le, hq.2⟩
  have hqIoo : q ∈ Ioo 0 M := ⟨ha.trans hq.1, hq.2.trans_lt hb⟩
  exact rightSlope_eq_of_hasDerivAt hG hqIoo (hdiff hqIcc).hasDerivAt

private theorem measurable_rightSlope_Ioo {G : ℝ → ℝ} {M : ℝ} (hG : ConcaveOn ℝ (Icc 0 M) G) :
    Measurable ((Ioo 0 M).indicator (rightSlope G M)) := by
  refine measurable_of_Ioi fun c => ?_
  set S : Set ℝ := {q ∈ Ioo 0 M | c < rightSlope G M q}
  have hpre : (Ioo 0 M).indicator (rightSlope G M) ⁻¹' Ioi c =
      S ∪ if c < 0 then (Ioo 0 M)ᶜ else ∅ := by
    ext q
    by_cases hq : q ∈ Ioo 0 M
    · simp only [mem_preimage, mem_Ioi, indicator_of_mem hq, mem_union, S, mem_ofPred_eq, hq,
        true_and]
      split_ifs <;> simp [hq]
    · simp only [mem_preimage, mem_Ioi, indicator_of_notMem hq, mem_union, S, mem_ofPred_eq, hq,
        false_and, false_or]
      split_ifs with hc <;> simp [hq, hc]
  rw [hpre]
  refine MeasurableSet.union ?_
    (by split_ifs <;> [exact measurableSet_Ioo.compl; exact MeasurableSet.empty])
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · rw [hSe]; exact MeasurableSet.empty
  · have hSbdd : BddAbove S := ⟨M, fun _ h => h.1.2.le⟩
    set s : ℝ := sSup S
    have hsub1 : Ioo 0 s ⊆ S := fun q hq => by
      obtain ⟨w, hwS, hqw⟩ := exists_lt_of_lt_csSup hSne hq.2
      have hqM : q ∈ Ioo 0 M := ⟨hq.1, hqw.trans hwS.1.2⟩
      exact ⟨hqM, hwS.2.trans_le (antitoneOn_rightSlope hG hqM hwS.1 hqw.le)⟩
    have hsub2 : S ⊆ Ioc 0 s := fun q hq => ⟨hq.1.1, le_csSup hSbdd hq⟩
    by_cases hs : s ∈ S
    · have hEq : S = Ioc 0 s := subset_antisymm hsub2 fun q hq => by
        rcases hq.2.eq_or_lt with rfl | hlt
        · exact hs
        · exact hsub1 ⟨hq.1, hlt⟩
      rw [hEq]; exact measurableSet_Ioc
    · have hEq : S = Ioo 0 s := subset_antisymm
        (fun q hq => ⟨hq.1.1, lt_of_le_of_ne (le_csSup hSbdd hq) fun h => hs (h ▸ hq)⟩) hsub1
      rw [hEq]; exact measurableSet_Ioo

private theorem integrableOn_rightSlope_and_setIntegral {G : ℝ → ℝ} {M h : ℝ} (hM : 0 < M)
    (hG : ConcaveOn ℝ (Icc 0 M) G) (hcont : ContinuousOn G (Icc 0 M))
    (hG0 : G 0 = 0) (hGM : G M = 0) (hG_le : ∀ q ∈ Icc 0 M, G q ≤ h * q) :
    IntegrableOn (rightSlope G M) (Ioo 0 M) volume ∧
      ∀ q ∈ Icc 0 M, ∫ t in Ioo 0 q, rightSlope G M t = G q := by
  have hle_h : ∀ q ∈ Ioo 0 M, rightSlope G M q ≤ h := fun q hq => by
    have h1 := rightSlope_le_left_secant hG ⟨le_rfl, hM.le⟩ hq hq.1
    rw [hG0, sub_zero, sub_zero] at h1
    exact h1.trans ((div_le_iff₀ hq.1).2 (hG_le q ⟨hq.1.le, hq.2.le⟩))
  have hmeas_ind : Measurable ((Ioo 0 M).indicator (rightSlope G M)) :=
    measurable_rightSlope_Ioo hG
  have hmeas : AEStronglyMeasurable (rightSlope G M) (volume.restrict (Ioo 0 M)) := by
    refine hmeas_ind.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
    exact indicator_of_mem hq _
  set g : ℝ → ℝ := fun q => h - rightSlope G M q
  have hg_nn : ∀ q ∈ Ioo 0 M, 0 ≤ g q := fun q hq => sub_nonneg.2 (hle_h q hq)
  set a : ℕ → ℝ := fun n => M / ((n : ℝ) + 3)
  set b : ℕ → ℝ := fun n => M * (1 - 1 / ((n : ℝ) + 3))
  have ha_pos : ∀ n, 0 < a n := fun n => by positivity
  have hab : ∀ n, a n < b n := fun n => by
    have h3 : (3 : ℝ) ≤ (n : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1 : a n = M * (1 / ((n : ℝ) + 3)) := by simp only [a]; ring
    rw [h1]
    refine mul_lt_mul_of_pos_left ?_ hM
    have hlt : 1 / ((n : ℝ) + 3) < 1 / 2 := by
      rw [one_div_lt_one_div (by positivity) (by norm_num)]
      linarith
    linarith
  have hb_lt : ∀ n, b n < M := fun n => by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 3) := by positivity
    nlinarith
  have hIoc_sub : ∀ n, Ioc (a n) (b n) ⊆ Ioo 0 M := fun n q hq =>
    ⟨(ha_pos n).trans hq.1, hq.2.trans_lt (hb_lt n)⟩
  have ha_anti : Antitone a := fun m n hmn => by
    dsimp only [a]
    exact div_le_div_of_nonneg_left hM.le (by positivity) (by gcongr)
  have hb_mono : Monotone b := fun m n hmn => by
    dsimp only [b]
    refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ 1) hM.le
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have ha_tend : Tendsto a atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 3)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [a, div_eq_mul_inv, mul_zero] using h1.const_mul M
  have hb_tend : Tendsto b atTop (𝓝 M) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 3)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h2 : Tendsto (fun n : ℕ => M * (1 - ((n : ℝ) + 3)⁻¹)) atTop (𝓝 (M * (1 - 0))) :=
      (tendsto_const_nhds.sub h1).const_mul M
    simpa only [b, one_div, sub_zero, mul_one] using h2
  have hunion : Ioo 0 M = ⋃ n : ℕ, Ioc (a n) (b n) := by
    ext q
    simp only [mem_Ioo, mem_iUnion, mem_Ioc]
    constructor
    · rintro ⟨hq0, hqM⟩
      have hev1 : ∀ᶠ n in atTop, a n < q := ha_tend.eventually (gt_mem_nhds hq0)
      have hev2 : ∀ᶠ n in atTop, q < b n := hb_tend.eventually (lt_mem_nhds hqM)
      obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
      exact ⟨n, hn1, hn2.le⟩
    · rintro ⟨n, h1, h2⟩
      exact ⟨(ha_pos n).trans h1, h2.trans_lt (hb_lt n)⟩
  have hmono_set : Monotone fun n : ℕ => Ioc (a n) (b n) := fun m n hmn =>
    Ioc_subset_Ioc (ha_anti hmn) (hb_mono hmn)
  have hint_g_sub : ∀ n : ℕ, IntegrableOn g (Ioc (a n) (b n)) volume ∧
      ∫ q in Ioc (a n) (b n), g q = h * (b n - a n) - (G (b n) - G (a n)) := by
    intro n
    have hI : IntegrableOn (rightSlope G M) (Ioc (a n) (b n)) volume := by
      refine Integrable.of_bound (hmeas.mono_set (hIoc_sub n))
        (max |rightSlope G M (a n)| |rightSlope G M (b n)|) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
      have hqI : q ∈ Ioo 0 M := hIoc_sub n hq
      have hlo := antitoneOn_rightSlope hG hqI ⟨(ha_pos n).trans (hab n), hb_lt n⟩ hq.2
      have hhi := antitoneOn_rightSlope hG ⟨ha_pos n, (hab n).trans (hb_lt n)⟩ hqI hq.1.le
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [neg_abs_le (rightSlope G M (b n)),
          le_max_right |rightSlope G M (a n)| |rightSlope G M (b n)|],
        by linarith [le_abs_self (rightSlope G M (a n)),
          le_max_left |rightSlope G M (a n)| |rightSlope G M (b n)|]⟩
    refine ⟨(integrableOn_const measure_Ioc_lt_top.ne).sub hI, ?_⟩
    rw [integral_sub (integrableOn_const measure_Ioc_lt_top.ne) hI, setIntegral_const,
      Real.volume_real_Ioc_of_le (hab n).le, smul_eq_mul, mul_comm,
      ← intervalIntegral.integral_of_le (hab n).le,
      intervalIntegral_rightSlope_eq_sub hG (ha_pos n) (hab n).le (hb_lt n)]
  have hGa_tend : Tendsto (fun n => G (a n)) atTop (𝓝 0) := by
    rw [← hG0]
    exact (hcont 0 ⟨le_rfl, hM.le⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha_tend
        (Eventually.of_forall fun n => ⟨(ha_pos n).le, ((hab n).trans (hb_lt n)).le⟩))
  have hGb_tend : Tendsto (fun n => G (b n)) atTop (𝓝 0) := by
    rw [← hGM]
    exact (hcont M ⟨hM.le, le_rfl⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hb_tend
        (Eventually.of_forall fun n => ⟨((ha_pos n).trans (hab n)).le, (hb_lt n).le⟩))
  have hg_lint : ∫⁻ q in Ioo 0 M, ENNReal.ofReal (g q) = ENNReal.ofReal (h * M) := by
    set F : ℕ → ℝ → ENNReal := fun n =>
      (Ioc (a n) (b n)).indicator fun q =>
        ENNReal.ofReal (h - (Ioo 0 M).indicator (rightSlope G M) q)
    have hF_eq : ∀ n q, F n q = (Ioc (a n) (b n)).indicator (fun t => ENNReal.ofReal (g t)) q :=
      fun n q => by
        dsimp only [F]
        by_cases hq : q ∈ Ioc (a n) (b n)
        · rw [indicator_of_mem hq, indicator_of_mem hq, indicator_of_mem (hIoc_sub n hq)]
        · rw [indicator_of_notMem hq, indicator_of_notMem hq]
    have hF_meas : ∀ n, Measurable (F n) := fun n =>
      (measurable_const.sub hmeas_ind).ennreal_ofReal.indicator measurableSet_Ioc
    have hF_mono : Monotone F := fun m n hmn q => by
      dsimp only [F]
      by_cases hq : q ∈ Ioc (a m) (b m)
      · rw [indicator_of_mem hq, indicator_of_mem (hmono_set hmn hq)]
      · rw [indicator_of_notMem hq]; exact bot_le
    have hF_sup : ∀ q, (⨆ n, F n q) = (Ioo 0 M).indicator (fun t => ENNReal.ofReal (g t)) q := by
      intro q
      by_cases hq : q ∈ Ioo 0 M
      · rw [indicator_of_mem hq]
        have hq' := hq
        rw [hunion, mem_iUnion] at hq'
        obtain ⟨n₀, hn₀⟩ := hq'
        refine le_antisymm (iSup_le fun n => ?_)
          (le_iSup_of_le n₀ (by rw [hF_eq, indicator_of_mem hn₀]))
        rw [hF_eq]
        by_cases hn : q ∈ Ioc (a n) (b n)
        · rw [indicator_of_mem hn]
        · rw [indicator_of_notMem hn]; exact bot_le
      · rw [indicator_of_notMem hq]
        refine le_antisymm (iSup_le fun n => ?_) bot_le
        have hnot : q ∉ Ioc (a n) (b n) := fun hn => hq (hIoc_sub n hn)
        rw [hF_eq, indicator_of_notMem hnot]
    have hInt_F : ∀ n, ∫⁻ q, F n q = ENNReal.ofReal (h * (b n - a n) - (G (b n) - G (a n))) := by
      intro n
      have hcongr : ∫⁻ q, F n q = ∫⁻ q in Ioc (a n) (b n), ENNReal.ofReal (g q) := by
        rw [← lintegral_indicator measurableSet_Ioc]
        exact lintegral_congr (hF_eq n)
      rw [hcongr,
        ← ofReal_integral_eq_lintegral_ofReal (hint_g_sub n).1
          ((ae_restrict_mem measurableSet_Ioc).mono fun q hq => hg_nn q (hIoc_sub n hq)),
        (hint_g_sub n).2]
    have hsup_eq : ∫⁻ q in Ioo 0 M, ENNReal.ofReal (g q) = ⨆ n, ∫⁻ q, F n q := by
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_iSup hF_meas hF_mono]
      exact lintegral_congr fun q => (hF_sup q).symm
    have hseq1 : Tendsto (fun n => ∫⁻ q, F n q) atTop (𝓝 (⨆ n, ∫⁻ q, F n q)) :=
      tendsto_atTop_iSup fun m n hmn => lintegral_mono (hF_mono hmn)
    have hseq2 : Tendsto (fun n => ∫⁻ q, F n q) atTop (𝓝 (ENNReal.ofReal (h * M))) := by
      simp_rw [hInt_F]
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      have hsub := ((hb_tend.sub ha_tend).const_mul h).sub (hGb_tend.sub hGa_tend)
      simpa only [sub_zero, sub_self] using hsub
    rw [hsup_eq]
    exact tendsto_nhds_unique hseq1 hseq2
  have hg_int : IntegrableOn g (Ioo 0 M) volume := by
    refine ⟨aestronglyMeasurable_const.sub hmeas, ?_⟩
    rw [HasFiniteIntegral]
    have heq : ∫⁻ q in Ioo 0 M, ‖g q‖ₑ = ∫⁻ q in Ioo 0 M, ENNReal.ofReal (g q) :=
      setLIntegral_congr_fun measurableSet_Ioo fun q hq => Real.eNorm_eq_ofReal (hg_nn q hq)
    rw [heq, hg_lint]
    exact ENNReal.ofReal_lt_top
  have hr_int : IntegrableOn (rightSlope G M) (Ioo 0 M) volume := by
    have hconst : IntegrableOn (fun _ : ℝ => h) (Ioo 0 M) volume :=
      integrableOn_const measure_Ioo_lt_top.ne
    exact (hconst.sub hg_int).congr (Eventually.of_forall fun q => by
      simp only [Pi.sub_apply, g]; ring)
  refine ⟨hr_int, fun q hq => ?_⟩
  rcases hq.1.eq_or_lt with rfl | hq0
  · simp [hG0]
  · rcases hq.2.eq_or_lt with hqM | hqM
    · rw [hqM, hGM]
      have hdom : Tendsto (fun n => ∫ t in Ioc (a n) (b n), rightSlope G M t) atTop
          (𝓝 (∫ t in Ioo 0 M, rightSlope G M t)) := by
        have h1 : ∀ n, ∫ t in Ioc (a n) (b n), rightSlope G M t =
            ∫ t in Ioo 0 M, (Ioc (a n) (b n)).indicator (rightSlope G M) t := fun n => by
          rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
            inter_eq_left.2 (hIoc_sub n)]
        simp_rw [h1]
        refine tendsto_integral_of_dominated_convergence (fun t => ‖rightSlope G M t‖)
          (fun n => hmeas.indicator measurableSet_Ioc) hr_int.norm
          (fun n => Eventually.of_forall fun t => norm_indicator_le_norm_self _ _) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hev1 : ∀ᶠ n in atTop, a n < t := ha_tend.eventually (gt_mem_nhds ht.1)
        have hev2 : ∀ᶠ n in atTop, t < b n := hb_tend.eventually (lt_mem_nhds ht.2)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev1, hev2] with n hn1 hn2
        exact (indicator_of_mem (show t ∈ Ioc (a n) (b n) from ⟨hn1, hn2.le⟩) _).symm
      have hdom2 : Tendsto (fun n => ∫ t in Ioc (a n) (b n), rightSlope G M t) atTop (𝓝 0) := by
        have heq : ∀ n, ∫ t in Ioc (a n) (b n), rightSlope G M t = G (b n) - G (a n) := fun n => by
          rw [← intervalIntegral.integral_of_le (hab n).le,
            intervalIntegral_rightSlope_eq_sub hG (ha_pos n) (hab n).le (hb_lt n)]
        simp_rw [heq]
        simpa only [sub_self] using hGb_tend.sub hGa_tend
      exact tendsto_nhds_unique hdom hdom2
    · have hdom : Tendsto (fun n => ∫ t in Ioc (min (a n) q) q, rightSlope G M t) atTop
          (𝓝 (∫ t in Ioo 0 q, rightSlope G M t)) := by
        have h1 : ∀ n, ∫ t in Ioc (min (a n) q) q, rightSlope G M t =
            ∫ t in Ioo 0 q, (Ioc (min (a n) q) q).indicator (rightSlope G M) t := fun n => by
          rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
          have hsub : Ioc (min (a n) q) q ∩ Ioo 0 q = Ioo (min (a n) q) q := by
            ext t
            simp only [mem_inter_iff, mem_Ioc, mem_Ioo]
            exact ⟨fun ⟨⟨h1, _⟩, ⟨_, h2⟩⟩ => ⟨h1, h2⟩,
              fun ⟨h1, h2⟩ => ⟨⟨h1, h2.le⟩, ⟨(lt_min (ha_pos n) hq0).trans h1, h2⟩⟩⟩
          rw [hsub, integral_Ioc_eq_integral_Ioo]
        simp_rw [h1]
        refine tendsto_integral_of_dominated_convergence (fun t => ‖rightSlope G M t‖)
          (fun n => (hmeas.mono_set (Ioo_subset_Ioo_right hqM.le)).indicator measurableSet_Ioc)
          (hr_int.mono_set (Ioo_subset_Ioo_right hqM.le)).norm
          (fun n => Eventually.of_forall fun t => norm_indicator_le_norm_self _ _) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hev : ∀ᶠ n in atTop, a n < t := ha_tend.eventually (gt_mem_nhds ht.1)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev] with n hn
        exact (indicator_of_mem
          (show t ∈ Ioc (min (a n) q) q from ⟨(min_le_left _ _).trans_lt hn, ht.2.le⟩) _).symm
      have hdom2 : Tendsto (fun n => ∫ t in Ioc (min (a n) q) q, rightSlope G M t) atTop
          (𝓝 (G q)) := by
        have hev : ∀ᶠ n in atTop, a n < q := ha_tend.eventually (gt_mem_nhds hq0)
        refine (tendsto_const_nhds.sub hGa_tend).congr' ?_ |>.trans (by rw [sub_zero])
        filter_upwards [hev] with n hn
        rw [min_eq_left hn.le, ← intervalIntegral.integral_of_le hn.le,
          intervalIntegral_rightSlope_eq_sub hG (ha_pos n) hn.le hqM]
      exact tendsto_nhds_unique hdom hdom2

private theorem upperConcaveEnvelope_le_of_concaveOn {R G : ℝ → ℝ} {M : ℝ}
    (hG : ConcaveOn ℝ (Icc 0 M) G) (hRG : ∀ t ∈ Icc 0 M, R t ≤ G t) {q : ℝ} (hq : q ∈ Ioo 0 M) :
    upperConcaveEnvelope R M q ≤ G q := by
  set m : ℝ := rightSlope G M q
  have hmaj : ∀ t ∈ Icc 0 M, R t ≤ m * t + (G q - m * q) := by
    intro t ht
    refine (hRG t ht).trans ?_
    rcases lt_trichotomy t q with hlt | rfl | hgt
    · have h1 := rightSlope_le_left_secant hG ht hq hlt
      have hpos : 0 < q - t := sub_pos.2 hlt
      rw [le_div_iff₀ hpos] at h1
      linarith
    · ring_nf; exact le_rfl
    · rcases ht.2.eq_or_lt with htM | htM
      · rw [htM]
        have hpos : 0 < M - q := sub_pos.2 hq.2
        have hsec : (G M - G q) / (M - q) ≤ m := by
          obtain ⟨s, hqs, hsM⟩ := exists_between hq.2
          exact (concaveOn_secant_anti_right hG ⟨hq.1.le, hq.2.le⟩ ⟨(hq.1.trans hq.2).le, le_rfl⟩
            hqs hsM).trans (secant_le_rightSlope hG hq ⟨hqs, hsM⟩)
        rw [div_le_iff₀ hpos] at hsec
        linarith
      · have h1 := secant_le_rightSlope hG hq ⟨hgt, htM⟩
        have hpos : 0 < t - q := sub_pos.2 hgt
        rw [div_le_iff₀ hpos] at h1
        linarith
  have hle := upperConcaveEnvelope_le ⟨hq.1.le, hq.2.le⟩ hmaj
  linarith

end ConcaveEnvelope

/-! ### 2. Survival quantile bijection and constructive continuous Myerson ironing -/

section ContinuousIroning

/-- The survival-quantile inverse `V(q) = inf {v ∈ [0, h] | μ((v, ∞)) ≤ q}` mapping quantile
`q ∈ [0, μ(ℝ)]` to the valuation `v ∈ [0, h]` with tail mass `q`. -/
noncomputable def quantileValue (μ : Measure ℝ) (h q : ℝ) : ℝ :=
  sInf {v ∈ Icc 0 h | μ.real (Ioi v) ≤ q}

/-- The **Bulow–Roberts revenue curve** `R(q) = q · V(q)` in survival-quantile space. -/
noncomputable def revenueCurve (μ : Measure ℝ) (h q : ℝ) : ℝ :=
  q * quantileValue μ h q

/-- The **upper concave envelope** `R̂(q)` of the Bulow–Roberts revenue curve `revenueCurve μ h` on
`[0, μ(ℝ)]`. -/
noncomputable def revenueEnvelope (μ : Measure ℝ) (h q : ℝ) : ℝ :=
  upperConcaveEnvelope (revenueCurve μ h) (μ.real univ) q

/-- **Constructive continuous Myerson ironed virtual valuation** `φ̄(v)` ([Myerson1981];
[HartlineKarlin2007], §13.2.2, p. 337): on `(0, h)`, `φ̄(v)` is the right slope of the upper
concave envelope `revenueEnvelope μ h` evaluated at the survival quantile `μ((v, ∞))`; at and above
`h`, `φ̄(v) = v`; for `v ≤ 0`, `φ̄(v) = 0`. -/
@[expose] noncomputable def ironedVirtualValue (μ : Measure ℝ) (h v : ℝ) : ℝ :=
  if v ≤ 0 then 0
  else if v < h then rightSlope (revenueEnvelope μ h) (μ.real univ) (μ.real (Ioi v))
  else v

namespace HasValueDensity

variable {μ : Measure ℝ} {f : ℝ → NNReal} {h : ℝ}

/-- If `μ` has a value density on `[0, h]` with `0 < h`, then `μ` has strictly positive total
mass `0 < μ.real univ`. -/
theorem measureReal_univ_pos [IsFiniteMeasure μ] (hμ : HasValueDensity μ f h) (hh : 0 < h) :
    0 < μ.real univ := by
  have hpos_lint : 0 < ∫⁻ v in Ioo 0 h, (f v : ENNReal) := by
    rw [lintegral_pos_iff_support hμ.measurable.coe_nnreal_ennreal]
    have hsub : Ioo 0 h ⊆ Function.support fun v => (f v : ENNReal) := fun v hv => by
      simp only [Function.mem_support, ne_eq, ENNReal.coe_eq_zero]
      exact (hμ.pos v hv).ne'
    have hvol : 0 < volume (Ioo 0 h) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.2 (by linarith)
    exact hvol.trans_le (by
      rw [Measure.restrict_apply (measurableSet_support hμ.measurable.coe_nnreal_ennreal),
        inter_eq_right.2 hsub])
  have hμ_pos : 0 < μ (Ioo 0 h) := by
    rw [hμ.eq_withDensity, withDensity_apply _ measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.2 Ioo_subset_Icc_self]
    exact hpos_lint
  have huniv : 0 < μ univ := hμ_pos.trans_le (measure_mono (subset_univ _))
  rw [measureReal_def]
  exact ENNReal.toReal_pos huniv.ne' (measure_ne_top μ univ)

/-- The survival tail `v ↦ μ.real (Ioi v)` is strictly decreasing on `[0, h]`. -/
theorem strictAntiOn_measureReal_Ioi [IsFiniteMeasure μ] (hμ : HasValueDensity μ f h) :
    StrictAntiOn (fun v => μ.real (Ioi v)) (Icc 0 h) := by
  intro v₁ hv₁ v₂ hv₂ h12
  have hpos_lint : 0 < ∫⁻ v in Ioo v₁ v₂, (f v : ENNReal) := by
    rw [lintegral_pos_iff_support hμ.measurable.coe_nnreal_ennreal]
    have hsub : Ioo v₁ v₂ ⊆ Function.support fun v => (f v : ENNReal) := fun v hv => by
      simp only [Function.mem_support, ne_eq, ENNReal.coe_eq_zero]
      exact (hμ.pos v ⟨hv₁.1.trans_lt hv.1, hv.2.trans_le hv₂.2⟩).ne'
    have hvol : 0 < volume (Ioo v₁ v₂) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.2 (sub_pos.2 h12)
    exact hvol.trans_le (by
      rw [Measure.restrict_apply (measurableSet_support hμ.measurable.coe_nnreal_ennreal),
        inter_eq_right.2 hsub])
  have hμ_Ioc : 0 < μ (Ioc v₁ v₂) := by
    have hμ_Ioo : 0 < μ (Ioo v₁ v₂) := by
      rw [hμ.eq_withDensity, withDensity_apply _ measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_left.2 (Ioo_subset_Icc_self.trans (Icc_subset_Icc hv₁.1 hv₂.2))]
      exact hpos_lint
    exact hμ_Ioo.trans_le (measure_mono Ioo_subset_Ioc_self)
  have hunion : Ioi v₁ = Ioc v₁ v₂ ∪ Ioi v₂ := by
    ext z
    simp only [mem_Ioi, mem_union, mem_Ioc]
    constructor
    · intro hz
      rcases le_or_gt z v₂ with h2 | h2
      · exact Or.inl ⟨hz, h2⟩
      · exact Or.inr h2
    · exact fun hz => hz.elim (fun h => h.1) (fun h => h12.trans h)
  have hdisj : Disjoint (Ioc v₁ v₂) (Ioi v₂) :=
    disjoint_left.2 fun _ h1 h2 => not_lt.2 h1.2 h2
  have hadd : μ.real (Ioi v₁) = μ.real (Ioc v₁ v₂) + μ.real (Ioi v₂) := by
    rw [hunion, measureReal_union hdisj measurableSet_Ioi]
  have hpos_real : 0 < μ.real (Ioc v₁ v₂) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos hμ_Ioc.ne' (measure_ne_top μ _)
  linarith

/-- The survival tail `v ↦ μ.real (Ioi v)` is continuous everywhere on `ℝ`. -/
theorem continuous_measureReal_Ioi [IsFiniteMeasure μ] (hμ : HasValueDensity μ f h) :
    Continuous fun v => μ.real (Ioi v) := by
  set g : ℝ → ℝ := (Icc 0 h).indicator fun w => (f w : ℝ)
  have hg_int : Integrable g volume := by
    have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) μ := integrable_const 1
    rw [hμ.eq_withDensity, integrable_withDensity_iff_integrable_smul hμ.measurable] at h1
    have h2 : IntegrableOn (fun w => (f w : ℝ)) (Icc 0 h) volume := by
      change Integrable (fun w => (f w : ℝ)) (volume.restrict (Icc 0 h))
      simpa only [NNReal.smul_def, smul_eq_mul, mul_one] using h1
    exact h2.integrable_indicator measurableSet_Icc
  have hprim : Continuous fun v : ℝ => ∫ z in (0 : ℝ)..v, g z :=
    intervalIntegral.continuous_primitive (fun a b => hg_int.intervalIntegrable) 0
  have heq : (fun v : ℝ => μ.real (Ioi v)) = fun v => μ.real univ - ∫ z in (0 : ℝ)..v, g z := by
    funext v
    have hcompl : μ.real (Ioi v) = μ.real univ - μ.real (Iic v) := by
      have hu : Iic v ∪ Ioi v = univ := Iic_union_Ioi
      have hd : Disjoint (Iic v) (Ioi v) := disjoint_left.2 fun _ h1 h2 => not_lt.2 h1 h2
      have hadd := measureReal_union (μ := μ) hd measurableSet_Ioi
      rw [hu] at hadd
      linarith
    rw [hcompl]
    congr 1
    have hμ_Iic : μ.real (Iic v) = ∫ z in Iic v, g z := by
      have hset : μ.real (Iic v) = ∫ z in Iic v, (1 : ℝ) ∂μ := by
        rw [setIntegral_const, smul_eq_mul, mul_one]
      rw [hset, ← integral_indicator measurableSet_Iic, hμ.integral_eq,
        ← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Iic]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      by_cases h1 : z ∈ Iic v <;> by_cases h2 : z ∈ Icc 0 h <;> simp [g, h1, h2]
    rw [hμ_Iic]
    rcases le_total 0 v with hv0 | hv0
    · rw [intervalIntegral.integral_of_le hv0, ← integral_indicator measurableSet_Iic,
        ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae ?_
      filter_upwards [volume.ae_ne (0 : ℝ)] with z hz0
      by_cases hzv : z ≤ v
      · by_cases hzpos : 0 < z
        · rw [indicator_of_mem (show z ∈ Iic v from hzv),
            indicator_of_mem (show z ∈ Ioc 0 v from ⟨hzpos, hzv⟩)]
        · have hz_lt : z < 0 := lt_of_le_of_ne (not_lt.1 hzpos) hz0
          rw [indicator_of_mem (show z ∈ Iic v from hzv),
            indicator_of_notMem (show z ∉ Ioc 0 v from fun hm => hzpos hm.1)]
          exact indicator_of_notMem (show z ∉ Icc 0 h from fun hm => not_lt.2 hm.1 hz_lt) _
      · rw [indicator_of_notMem (show z ∉ Iic v from hzv),
          indicator_of_notMem (show z ∉ Ioc 0 v from fun hm => hzv hm.2)]
    · rw [intervalIntegral.integral_of_ge hv0]
      have hL : ∫ z in Iic v, g z = 0 := by
        rw [← integral_indicator measurableSet_Iic]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [volume.ae_ne (0 : ℝ)] with z hz0
        by_cases hzv : z ≤ v
        · rw [indicator_of_mem (show z ∈ Iic v from hzv)]
          exact indicator_of_notMem (show z ∉ Icc 0 h from fun hm =>
            hz0 (le_antisymm (hzv.trans hv0) hm.1)) _
        · exact indicator_of_notMem (show z ∉ Iic v from hzv) _
      have hR : ∫ z in Ioc v 0, g z = 0 := by
        rw [← integral_indicator measurableSet_Ioc]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [volume.ae_ne (0 : ℝ)] with z hz0
        by_cases hz : z ∈ Ioc v 0
        · rw [indicator_of_mem hz]
          exact indicator_of_notMem (show z ∉ Icc 0 h from fun hm =>
            hz0 (le_antisymm hz.2 hm.1)) _
        · exact indicator_of_notMem hz _
      rw [hL, hR, neg_zero]
  rw [heq]
  exact continuous_const.sub hprim

theorem measureReal_Ioi_zero (hμ : HasValueDensity μ f h) :
    μ.real (Ioi 0) = μ.real univ := by
  have h1 : μ (Ioi 0) = μ univ := by
    rw [← Measure.restrict_eq_self_of_ae_mem (s := Ioi 0) hμ.ae_pos]
    simp
  rw [measureReal_def, measureReal_def, h1]

theorem measureReal_Ioi_of_ge (hμ : HasValueDensity μ f h) {v : ℝ}
    (hv : h ≤ v) : μ.real (Ioi v) = 0 := by
  rw [measureReal_def, hμ.measure_Ioi_eq_zero hv, ENNReal.toReal_zero]

private theorem exists_measureReal_Ioi_eq [IsFiniteMeasure μ] (hμ : HasValueDensity μ f h)
    (hh : 0 ≤ h) {q : ℝ} (hq : q ∈ Icc 0 (μ.real univ)) :
    ∃ v ∈ Icc 0 h, μ.real (Ioi v) = q := by
  have hcont : ContinuousOn (fun v => -μ.real (Ioi v)) (Icc 0 h) :=
    hμ.continuous_measureReal_Ioi.neg.continuousOn
  have hmem : -q ∈ Icc (-μ.real (Ioi 0)) (-μ.real (Ioi h)) := by
    rw [hμ.measureReal_Ioi_zero, hμ.measureReal_Ioi_of_ge le_rfl, neg_zero]
    exact ⟨neg_le_neg hq.2, neg_nonpos.2 hq.1⟩
  obtain ⟨v, hv, heq⟩ := intermediate_value_Icc hh hcont hmem
  exact ⟨v, hv, neg_inj.1 heq⟩

private theorem quantileValue_spec [IsFiniteMeasure μ] (hμ : HasValueDensity μ f h) (hh : 0 ≤ h)
    {q : ℝ} (hq : q ∈ Icc 0 (μ.real univ)) :
    quantileValue μ h q ∈ Icc 0 h ∧ μ.real (Ioi (quantileValue μ h q)) = q := by
  obtain ⟨v₀, hv₀, hv₀_eq⟩ := hμ.exists_measureReal_Ioi_eq hh hq
  have hset : {v ∈ Icc 0 h | μ.real (Ioi v) ≤ q} = Icc v₀ h := by
    ext v
    simp only [mem_ofPred_eq, mem_Icc]
    constructor
    · rintro ⟨hv, hle⟩
      refine ⟨?_, hv.2⟩
      by_contra hlt
      exact not_lt.2 hle (hv₀_eq ▸ hμ.strictAntiOn_measureReal_Ioi hv hv₀ (lt_of_not_ge hlt))
    · rintro ⟨hv1, hv2⟩
      have hv : v ∈ Icc 0 h := ⟨hv₀.1.trans hv1, hv2⟩
      exact ⟨hv, hv₀_eq ▸ hμ.strictAntiOn_measureReal_Ioi.antitoneOn hv₀ hv hv1⟩
  rw [quantileValue, hset, csInf_Icc hv₀.2]
  exact ⟨hv₀, hv₀_eq⟩

theorem quantileValue_mem_Icc [IsFiniteMeasure μ] (hμ : HasValueDensity μ f h) (hh : 0 ≤ h)
    {q : ℝ} (hq : q ∈ Icc 0 (μ.real univ)) : quantileValue μ h q ∈ Icc 0 h :=
  (hμ.quantileValue_spec hh hq).1

theorem measureReal_Ioi_quantileValue [IsFiniteMeasure μ] (hμ : HasValueDensity μ f h) (hh : 0 ≤ h)
    {q : ℝ} (hq : q ∈ Icc 0 (μ.real univ)) : μ.real (Ioi (quantileValue μ h q)) = q :=
  (hμ.quantileValue_spec hh hq).2

theorem quantileValue_measureReal_Ioi [IsFiniteMeasure μ] (hμ : HasValueDensity μ f h)
    {v : ℝ} (hv : v ∈ Icc 0 h) : quantileValue μ h (μ.real (Ioi v)) = v := by
  have hh : 0 ≤ h := hv.1.trans hv.2
  have hq : μ.real (Ioi v) ∈ Icc 0 (μ.real univ) :=
    ⟨measureReal_nonneg, measureReal_mono (subset_univ _)⟩
  have hmem := hμ.quantileValue_mem_Icc hh hq
  have heq := hμ.measureReal_Ioi_quantileValue hh hq
  exact hμ.strictAntiOn_measureReal_Ioi.injOn hmem hv heq

theorem quantileValue_zero [IsFiniteMeasure μ] (hμ : HasValueDensity μ f h) (hh : 0 ≤ h) :
    quantileValue μ h 0 = h := by
  simpa only [hμ.measureReal_Ioi_of_ge le_rfl] using
    hμ.quantileValue_measureReal_Ioi ⟨hh, le_rfl⟩

theorem quantileValue_total [IsFiniteMeasure μ] (hμ : HasValueDensity μ f h) (hh : 0 ≤ h) :
    quantileValue μ h (μ.real univ) = 0 := by
  simpa only [hμ.measureReal_Ioi_zero] using hμ.quantileValue_measureReal_Ioi ⟨le_rfl, hh⟩

theorem strictAntiOn_quantileValue [IsFiniteMeasure μ] (hμ : HasValueDensity μ f h) (hh : 0 ≤ h) :
    StrictAntiOn (quantileValue μ h) (Icc 0 (μ.real univ)) := by
  intro q₁ hq₁ q₂ hq₂ h12
  by_contra hge
  have hle := hμ.strictAntiOn_measureReal_Ioi.antitoneOn
    (hμ.quantileValue_mem_Icc hh hq₁) (hμ.quantileValue_mem_Icc hh hq₂) (le_of_not_gt hge)
  rw [hμ.measureReal_Ioi_quantileValue hh hq₁, hμ.measureReal_Ioi_quantileValue hh hq₂] at hle
  linarith

theorem continuousOn_quantileValue [IsFiniteMeasure μ] (hμ : HasValueDensity μ f h) (hh : 0 ≤ h) :
    ContinuousOn (quantileValue μ h) (Icc 0 (μ.real univ)) := by
  let e : Icc 0 h ≃ Icc 0 (μ.real univ) :=
    { toFun := fun v => ⟨μ.real (Ioi v.val), measureReal_nonneg, measureReal_mono (subset_univ _)⟩
      invFun := fun q => ⟨quantileValue μ h q.val, hμ.quantileValue_mem_Icc hh q.property⟩
      left_inv := fun v => Subtype.ext (hμ.quantileValue_measureReal_Ioi v.property)
      right_inv := fun q => Subtype.ext (hμ.measureReal_Ioi_quantileValue hh q.property) }
  have he_cont : Continuous e :=
    (hμ.continuous_measureReal_Ioi.comp continuous_subtypeVal).subtype_mk _
  have hsymm : Continuous e.symm := (he_cont.homeoOfEquivCompactToT2).continuous_symm
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtypeVal.comp hsymm

/-- **Quantile pushforward identity:** the survival-quantile map `v ↦ μ.real (Ioi v)` pushes `μ`
forward to Lebesgue measure restricted to `[0, μ(ℝ)]`. -/
theorem measurePreserving_measureReal_Ioi [IsFiniteMeasure μ] (hμ : HasValueDensity μ f h)
    (hh : 0 ≤ h) :
    MeasurePreserving (fun v => μ.real (Ioi v)) μ (volume.restrict (Icc 0 (μ.real univ))) := by
  have hmeas : Measurable fun v => μ.real (Ioi v) := hμ.continuous_measureReal_Ioi.measurable
  refine ⟨hmeas, ?_⟩
  have hnull := hμ.nullSingletonClass
  refine Measure.ext_of_Iic _ _ fun q => ?_
  rw [Measure.map_apply hmeas measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
  rcases lt_or_ge q 0 with hq0 | hq0
  · have hL : (fun v => μ.real (Ioi v)) ⁻¹' Iic q = ∅ := by
      ext v
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact hq0.trans_le measureReal_nonneg
    have hR : Iic q ∩ Icc 0 (μ.real univ) = ∅ := by
      ext t
      simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_empty_iff_false, iff_false, not_and]
      intro h1 h2; linarith
    rw [hL, hR, measure_empty, measure_empty]
  · rcases le_or_gt q (μ.real univ) with hqM | hqM
    · have hR : Iic q ∩ Icc 0 (μ.real univ) = Icc 0 q := by
        ext t
        simp only [mem_inter_iff, mem_Iic, mem_Icc]
        exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.trans hqM⟩⟩
      rw [hR, Real.volume_Icc, sub_zero]
      set v₀ : ℝ := quantileValue μ h q
      have hv₀_mem : v₀ ∈ Icc 0 h := hμ.quantileValue_mem_Icc hh ⟨hq0, hqM⟩
      have hv₀_eq : μ.real (Ioi v₀) = q := hμ.measureReal_Ioi_quantileValue hh ⟨hq0, hqM⟩
      have hae : ((fun v => μ.real (Ioi v)) ⁻¹' Iic q : Set ℝ) =ᵐ[μ] Ioi v₀ := by
        filter_upwards [hμ.ae_mem, μ.ae_ne v₀] with v hv hvne
        simp only [mem_preimage, mem_Iic, mem_Ioi]
        exact ⟨fun hle => by
            rcases lt_or_gt_of_ne hvne with hlt | hgt
            · exfalso
              exact not_lt.2 hle (hv₀_eq ▸ hμ.strictAntiOn_measureReal_Ioi hv hv₀_mem hlt)
            · exact hgt,
          fun (hgt : v₀ < v) =>
            hv₀_eq ▸ hμ.strictAntiOn_measureReal_Ioi.antitoneOn hv₀_mem hv hgt.le⟩
      rw [measure_congr hae, ← hv₀_eq, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
    · have hL : (fun v => μ.real (Ioi v)) ⁻¹' Iic q = univ := by
        ext v
        simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
        exact (measureReal_mono (subset_univ _)).trans hqM.le
      have hR : Iic q ∩ Icc 0 (μ.real univ) = Icc 0 (μ.real univ) := by
        ext t
        simp only [mem_inter_iff, mem_Iic, mem_Icc, and_iff_right_iff_imp]
        exact fun ht => ht.2.trans hqM.le
      rw [hL, hR, Real.volume_Icc, sub_zero, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top μ _)]

private theorem revenueCurve_props [IsFiniteMeasure μ] (hμ : HasValueDensity μ f h) (hh : 0 ≤ h) :
    ContinuousOn (revenueCurve μ h) (Icc 0 (μ.real univ)) ∧
      revenueCurve μ h 0 = 0 ∧ revenueCurve μ h (μ.real univ) = 0 ∧
      (∀ q ∈ Icc 0 (μ.real univ), 0 ≤ revenueCurve μ h q) ∧
      (∀ q ∈ Icc 0 (μ.real univ), revenueCurve μ h q ≤ h * q) ∧
      (∀ q ∈ Icc 0 (μ.real univ), revenueCurve μ h q ≤ μ.real univ * h) := by
  refine ⟨continuousOn_id.mul (hμ.continuousOn_quantileValue hh),
    by simp only [revenueCurve, zero_mul],
    by simp only [revenueCurve, hμ.quantileValue_total hh, mul_zero],
    fun q hq => mul_nonneg hq.1 (hμ.quantileValue_mem_Icc hh hq).1,
    fun q hq => by
      rw [revenueCurve, mul_comm]
      exact mul_le_mul_of_nonneg_right (hμ.quantileValue_mem_Icc hh hq).2 hq.1,
    fun q hq => mul_le_mul hq.2 (hμ.quantileValue_mem_Icc hh hq).2
      (hμ.quantileValue_mem_Icc hh hq).1 measureReal_nonneg⟩

private theorem measureReal_Ioi_mem_Ioo [IsFiniteMeasure μ] (hμ : HasValueDensity μ f h)
    {v : ℝ} (hv : v ∈ Ioo 0 h) : μ.real (Ioi v) ∈ Ioo 0 (μ.real univ) :=
  ⟨hμ.measureReal_Ioi_of_ge le_rfl ▸
      hμ.strictAntiOn_measureReal_Ioi ⟨hv.1.le, hv.2.le⟩ ⟨(hv.1.trans hv.2).le, le_rfl⟩ hv.2,
    hμ.measureReal_Ioi_zero ▸
      hμ.strictAntiOn_measureReal_Ioi ⟨le_rfl, (hv.1.trans hv.2).le⟩ ⟨hv.1.le, hv.2.le⟩ hv.1⟩

private theorem revenueEnvelope_props [IsFiniteMeasure μ] (hμ : HasValueDensity μ f h)
    (hh : 0 < h) :
    0 < μ.real univ ∧ ConcaveOn ℝ (Icc 0 (μ.real univ)) (revenueEnvelope μ h) ∧
      ContinuousOn (revenueEnvelope μ h) (Icc 0 (μ.real univ)) ∧
      revenueEnvelope μ h 0 = 0 ∧ revenueEnvelope μ h (μ.real univ) = 0 ∧
      (∀ q ∈ Icc 0 (μ.real univ), revenueEnvelope μ h q ≤ h * q) ∧
      IntegrableOn (rightSlope (revenueEnvelope μ h) (μ.real univ)) (Ioo 0 (μ.real univ)) volume ∧
      (∀ q ∈ Icc 0 (μ.real univ),
        ∫ t in Ioo 0 q, rightSlope (revenueEnvelope μ h) (μ.real univ) t =
          revenueEnvelope μ h q) := by
  obtain ⟨hcont, hR0, hRM, hRnn, hRle_h, hRB⟩ := hμ.revenueCurve_props hh.le
  have hM : 0 < μ.real univ := hμ.measureReal_univ_pos hh
  have hconc : ConcaveOn ℝ (Icc 0 (μ.real univ)) (revenueEnvelope μ h) :=
    concaveOn_upperConcaveEnvelope hRB
  have hcontEnv : ContinuousOn (revenueEnvelope μ h) (Icc 0 (μ.real univ)) :=
    continuousOn_upperConcaveEnvelope hM hcont hR0 hRM hRnn hRB
  have hEnv0 : revenueEnvelope μ h 0 = 0 :=
    (upperConcaveEnvelope_zero_of_continuous hM hcont hR0 hRnn hRB).1
  have hEnvM : revenueEnvelope μ h (μ.real univ) = 0 :=
    (upperConcaveEnvelope_right_of_continuous hM hcont hRM hRnn hRB).1
  have hEnv_le : ∀ q ∈ Icc 0 (μ.real univ), revenueEnvelope μ h q ≤ h * q := fun q hq => by
    unfold revenueEnvelope
    simpa only [add_zero] using upperConcaveEnvelope_le (a := h) (b := 0) hq fun t ht => by
      simpa only [add_zero] using hRle_h t ht
  have ⟨hr_int, hr_set⟩ :=
    integrableOn_rightSlope_and_setIntegral hM hconc hcontEnv hEnv0 hEnvM hEnv_le
  exact ⟨hM, hconc, hcontEnv, hEnv0, hEnvM, hEnv_le, hr_int, hr_set⟩

/-- The constructed `ironedVirtualValue μ h` is nondecreasing on `(0, ∞)`. -/
theorem monotoneOn_ironedVirtualValue_Ioi [IsFiniteMeasure μ] (hμ : HasValueDensity μ f h)
    (hh : 0 < h) : MonotoneOn (ironedVirtualValue μ h) (Ioi 0) := by
  obtain ⟨hM, hconc, _, hEnv0, _, hEnv_le, _, _⟩ := hμ.revenueEnvelope_props hh
  have hle_h : ∀ v ∈ Ioo 0 h, ironedVirtualValue μ h v ≤ h := fun v hv => by
    have hv0 : ¬ v ≤ 0 := not_le.2 hv.1
    simp only [ironedVirtualValue, hv0, hv.2, ↓reduceIte]
    have hq_mem := hμ.measureReal_Ioi_mem_Ioo hv
    have h1 := rightSlope_le_left_secant hconc ⟨le_rfl, hM.le⟩ hq_mem hq_mem.1
    rw [hEnv0, sub_zero, sub_zero] at h1
    exact h1.trans ((div_le_iff₀ hq_mem.1).2 (hEnv_le _ ⟨hq_mem.1.le, hq_mem.2.le⟩))
  intro v₁ hv₁ v₂ hv₂ h12
  have hv₁0 : ¬ v₁ ≤ 0 := not_le.2 hv₁
  have hv₂0 : ¬ v₂ ≤ 0 := not_le.2 hv₂
  by_cases h1h : v₁ < h <;> by_cases h2h : v₂ < h
  · simp only [ironedVirtualValue, hv₁0, hv₂0, h1h, h2h, ↓reduceIte]
    exact antitoneOn_rightSlope hconc (hμ.measureReal_Ioi_mem_Ioo ⟨hv₂, h2h⟩)
      (hμ.measureReal_Ioi_mem_Ioo ⟨hv₁, h1h⟩)
      (hμ.strictAntiOn_measureReal_Ioi.antitoneOn ⟨hv₁.le, h1h.le⟩ ⟨hv₂.le, h2h.le⟩ h12)
  · have hv2_ge : h ≤ v₂ := le_of_not_gt h2h
    calc ironedVirtualValue μ h v₁ ≤ h := hle_h v₁ ⟨hv₁, h1h⟩
      _ ≤ v₂ := hv2_ge
      _ = ironedVirtualValue μ h v₂ := by simp [ironedVirtualValue, hv₂0, h2h]
  · exfalso; linarith
  · simp only [ironedVirtualValue, hv₁0, hv₂0, h1h, h2h, ↓reduceIte]
    exact h12

/-- Tail integral of `ironedVirtualValue μ h` over `(v, ∞)` equals the upper concave envelope
`revenueEnvelope μ h (μ.real (Ioi v))`. -/
theorem setIntegral_Ioi_ironedVirtualValue_eq [IsFiniteMeasure μ] (hμ : HasValueDensity μ f h)
    (hh : 0 < h) {v : ℝ} (hv : v ∈ Icc 0 h) :
    ∫ z in Ioi v, ironedVirtualValue μ h z ∂μ = revenueEnvelope μ h (μ.real (Ioi v)) := by
  obtain ⟨_, hconc, _, _, _, _, _, hr_set⟩ := hμ.revenueEnvelope_props hh
  set q₀ : ℝ := μ.real (Ioi v)
  have hq₀ : q₀ ∈ Icc 0 (μ.real univ) := ⟨measureReal_nonneg, measureReal_mono (subset_univ _)⟩
  have hmp := hμ.measurePreserving_measureReal_Ioi hh.le
  have hnull := hμ.nullSingletonClass
  set ψ : ℝ → ℝ := (Ioo 0 (μ.real univ)).indicator (rightSlope (revenueEnvelope μ h) (μ.real univ))
  have hψ_meas : Measurable ψ := measurable_rightSlope_Ioo hconc
  have hae_eq : (Ioi v).indicator (ironedVirtualValue μ h) =ᵐ[μ]
      fun z => (Ioo 0 q₀).indicator ψ (μ.real (Ioi z)) := by
    filter_upwards [hμ.ae_mem, μ.ae_ne 0, μ.ae_ne h, μ.ae_ne v] with z hz hz0 hzh hzv
    have hz_Ioo : z ∈ Ioo 0 h := ⟨lt_of_le_of_ne hz.1 hz0.symm, lt_of_le_of_ne hz.2 hzh⟩
    have hqz := hμ.measureReal_Ioi_mem_Ioo hz_Ioo
    have hval : ironedVirtualValue μ h z = ψ (μ.real (Ioi z)) := by
      simp only [ironedVirtualValue, not_le.2 hz_Ioo.1, hz_Ioo.2, ↓reduceIte, ψ,
        indicator_of_mem hqz]
    rcases lt_or_gt_of_ne hzv with hlt | hgt
    · have hnot : μ.real (Ioi z) ∉ Ioo 0 q₀ := fun hm =>
        not_lt.2 hm.2.le (hμ.strictAntiOn_measureReal_Ioi hz hv hlt)
      rw [indicator_of_notMem (not_lt.2 hlt.le), indicator_of_notMem hnot]
    · have hmem : μ.real (Ioi z) ∈ Ioo 0 q₀ :=
        ⟨hqz.1, hμ.strictAntiOn_measureReal_Ioi hv hz hgt⟩
      rw [indicator_of_mem hgt, indicator_of_mem hmem, hval]
  rw [← integral_indicator measurableSet_Ioi, integral_congr_ae hae_eq,
    ← integral_map hmp.measurable.aemeasurable
      (hψ_meas.indicator measurableSet_Ioo).aestronglyMeasurable,
    hmp.map_eq, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo]
  have hinter : Ioo 0 q₀ ∩ Icc 0 (μ.real univ) = Ioo 0 q₀ :=
    inter_eq_left.2 fun t ht => ⟨ht.1.le, ht.2.le.trans hq₀.2⟩
  rw [hinter]
  have hcongr : ∫ t in Ioo 0 q₀, ψ t =
      ∫ t in Ioo 0 q₀, rightSlope (revenueEnvelope μ h) (μ.real univ) t :=
    setIntegral_congr_fun measurableSet_Ioo fun t ht =>
      indicator_of_mem (show t ∈ Ioo 0 (μ.real univ) from ⟨ht.1, ht.2.trans_le hq₀.2⟩) _
  rw [hcongr, hr_set q₀ hq₀]

/-- **Constructive continuous Myerson ironing theorem** ([Myerson1981]; [HartlineKarlin2007],
§13.2.2, p. 337): for **every** finite measure `μ` with density `f` on `[0, h]` (`0 < h`),
with no regularity or bounded-density assumptions, `ironedVirtualValue μ h` satisfies
`IsIronedVirtualValue μ f h (ironedVirtualValue μ h)`. -/
theorem isIronedVirtualValue_ironedVirtualValue [IsFiniteMeasure μ] (hμ : HasValueDensity μ f h)
    (hh : 0 < h) : IsIronedVirtualValue μ f h (ironedVirtualValue μ h) := by
  obtain ⟨hcont, hR0, hRM, hRnn, _, hRB⟩ := hμ.revenueCurve_props hh.le
  obtain ⟨hM, hconc, _, _, hEnvM, _, hr_int, _⟩ := hμ.revenueEnvelope_props hh
  have hmono_Ioi := hμ.monotoneOn_ironedVirtualValue_Ioi hh
  have hmeas : Measurable (ironedVirtualValue μ h) := by
    have hψ : Measurable ((Ioo 0 (μ.real univ)).indicator
        (rightSlope (revenueEnvelope μ h) (μ.real univ))) := measurable_rightSlope_Ioo hconc
    have hfun : ironedVirtualValue μ h = fun v =>
        if v ≤ 0 then 0
        else if v < h then (Ioo 0 (μ.real univ)).indicator
          (rightSlope (revenueEnvelope μ h) (μ.real univ)) (μ.real (Ioi v))
        else v := by
      funext v
      by_cases hv0 : v ≤ 0
      · simp [ironedVirtualValue, hv0]
      · by_cases hvh : v < h
        · have hqv := hμ.measureReal_Ioi_mem_Ioo ⟨lt_of_not_ge hv0, hvh⟩
          simp [ironedVirtualValue, hv0, hvh, indicator_of_mem hqv]
        · simp [ironedVirtualValue, hv0, hvh]
    rw [hfun]
    exact Measurable.ite measurableSet_Iic measurable_const
      (Measurable.ite measurableSet_Iio (hψ.comp hμ.continuous_measureReal_Ioi.measurable)
        measurable_id)
  have hint : Integrable (ironedVirtualValue μ h) μ := by
    have hmp := hμ.measurePreserving_measureReal_Ioi hh.le
    have hnull := hμ.nullSingletonClass
    set ψ : ℝ → ℝ := (Ioo 0 (μ.real univ)).indicator
      (rightSlope (revenueEnvelope μ h) (μ.real univ))
    have hψ_int : Integrable ψ (volume.restrict (Icc 0 (μ.real univ))) := by
      change IntegrableOn ψ (Icc 0 (μ.real univ)) volume
      rw [integrableOn_Icc_iff_integrableOn_Ioo]
      refine hr_int.congr_fun (fun q hq => (indicator_of_mem hq _).symm) measurableSet_Ioo
    refine (hmp.integrable_comp_of_integrable hψ_int).congr ?_
    filter_upwards [hμ.ae_mem, μ.ae_ne 0, μ.ae_ne h] with v hv hv0 hvh
    have hv_Ioo : v ∈ Ioo 0 h := ⟨lt_of_le_of_ne hv.1 hv0.symm, lt_of_le_of_ne hv.2 hvh⟩
    simp [ironedVirtualValue, not_le.2 hv_Ioo.1, hv_Ioo.2, ψ,
      indicator_of_mem (hμ.measureReal_Ioi_mem_Ioo hv_Ioo)]
  refine ⟨hmeas, hint, hmono_Ioi.mono Ioc_subset_Ioi_self, ?_, ?_, ?_⟩
  · intro v hv
    rw [hμ.setIntegral_Ioi_virtualValue_eq hv.1, hμ.setIntegral_Ioi_ironedVirtualValue_eq hh hv]
    have hq_mem : μ.real (Ioi v) ∈ Icc 0 (μ.real univ) :=
      ⟨measureReal_nonneg, measureReal_mono (subset_univ _)⟩
    have hR_eq : v * μ.real (Ioi v) = revenueCurve μ h (μ.real (Ioi v)) := by
      rw [revenueCurve, hμ.quantileValue_measureReal_Ioi hv, mul_comm]
    rw [hR_eq]
    exact le_upperConcaveEnvelope hRB hq_mem
  · have hL : ∫ z, virtualValue μ f z ∂μ = ∫ z in Ioi 0, virtualValue μ f z ∂μ := by
      rw [← integral_indicator measurableSet_Ioi]
      exact integral_congr_ae (hμ.ae_pos.mono fun z hz => (indicator_of_mem hz _).symm)
    have hR : ∫ z, ironedVirtualValue μ h z ∂μ = ∫ z in Ioi 0, ironedVirtualValue μ h z ∂μ := by
      rw [← integral_indicator measurableSet_Ioi]
      exact integral_congr_ae (hμ.ae_pos.mono fun z hz => (indicator_of_mem hz _).symm)
    rw [hL, hR, hμ.setIntegral_Ioi_virtualValue_eq le_rfl, zero_mul,
      hμ.setIntegral_Ioi_ironedVirtualValue_eq hh ⟨le_rfl, hh.le⟩,
      hμ.measureReal_Ioi_zero, hEnvM]
  · intro v hv hlt
    rw [hμ.setIntegral_Ioi_virtualValue_eq hv.1.le,
      hμ.setIntegral_Ioi_ironedVirtualValue_eq hh ⟨hv.1.le, hv.2.le⟩] at hlt
    set q₀ : ℝ := μ.real (Ioi v)
    have hq₀ := hμ.measureReal_Ioi_mem_Ioo hv
    have hR_eq : v * q₀ = revenueCurve μ h q₀ := by
      rw [revenueCurve, hμ.quantileValue_measureReal_Ioi ⟨hv.1.le, hv.2.le⟩, mul_comm]
    rw [hR_eq] at hlt
    obtain ⟨a, b, m, c, ha0, haq, hqb, hbM, haff⟩ :=
      upperConcaveEnvelope_locally_affine hM hcont hR0 hRM hRnn hRB hq₀ hlt
    have hpre : (fun z => μ.real (Ioi z)) ⁻¹' Ioo a b ∈ 𝓝 v :=
      hμ.continuous_measureReal_Ioi.continuousAt.preimage_mem_nhds (Ioo_mem_nhds haq hqb)
    rw [Metric.mem_nhds_iff] at hpre
    obtain ⟨δ₁, hδ₁, hball⟩ := hpre
    refine ⟨min δ₁ (min v (h - v)), lt_min hδ₁ (lt_min hv.1 (sub_pos.2 hv.2)), fun z _ hzv => ?_⟩
    have hqz : μ.real (Ioi z) ∈ Ioo a b :=
      hball (show dist z v < δ₁ by rw [Real.dist_eq]; exact lt_of_lt_of_le hzv (min_le_left _ _))
    have hz_pos : 0 < z := by
      linarith [(abs_lt.1 (lt_of_lt_of_le hzv ((min_le_right _ _).trans (min_le_left _ _)))).1]
    have hz_lt : z < h := by
      linarith [(abs_lt.1 (lt_of_lt_of_le hzv ((min_le_right _ _).trans (min_le_right _ _)))).2]
    have hv_val : ironedVirtualValue μ h v = m := by
      simp only [ironedVirtualValue, not_le.2 hv.1, hv.2, ↓reduceIte]
      exact rightSlope_eq_of_affine hconc ha0 hbM ⟨haq, hqb⟩ haff
    have hz_val : ironedVirtualValue μ h z = m := by
      simp only [ironedVirtualValue, not_le.2 hz_pos, hz_lt, ↓reduceIte]
      exact rightSlope_eq_of_affine hconc ha0 hbM hqz haff
    rw [hz_val, hv_val]

end HasValueDensity

/-- Shared quantile pullback of an arbitrary `IsIronedVirtualValue μ f h φBar`: measurability,
integrability on `ℝ`, and the tail-integral representation via `∫ t in 0..μ.real (Ioi w), ψ t`. -/
private theorem IsIronedVirtualValue.quantilePullback_props {μ : Measure ℝ} [IsFiniteMeasure μ]
    {f : ℝ → NNReal} {h : ℝ} {φBar : ℝ → ℝ} (hμ : HasValueDensity μ f h) (hh : 0 < h)
    (hφ : IsIronedVirtualValue μ f h φBar) :
    let ψ : ℝ → ℝ := (Ioo 0 (μ.real univ)).indicator fun q => φBar (quantileValue μ h q)
    Measurable ψ ∧ Integrable ψ volume ∧
      ∀ w ∈ Icc 0 h, ∫ z in Ioi w, φBar z ∂μ = ∫ t in (0 : ℝ)..(μ.real (Ioi w)), ψ t := by
  intro ψ
  have hM : 0 < μ.real univ := hμ.measureReal_univ_pos hh
  have hmp := hμ.measurePreserving_measureReal_Ioi hh.le
  have hnull := hμ.nullSingletonClass
  have hV_proj_cont : Continuous fun q => quantileValue μ h (projIcc 0 (μ.real univ) hM.le q) :=
    (hμ.continuousOn_quantileValue hh.le).comp_continuous
      (continuous_subtypeVal.comp continuous_projIcc) fun _ => Subtype.prop _
  have hψ_meas : Measurable ψ := by
    have heq : ψ = (Ioo 0 (μ.real univ)).indicator
        (fun q => φBar (quantileValue μ h (projIcc 0 (μ.real univ) hM.le q))) := by
      funext q
      dsimp only [ψ]
      by_cases hq : q ∈ Ioo 0 (μ.real univ)
      · rw [indicator_of_mem hq, indicator_of_mem hq, projIcc_of_mem hM.le ⟨hq.1.le, hq.2.le⟩]
      · rw [indicator_of_notMem hq, indicator_of_notMem hq]
    rw [heq]
    exact (hφ.measurable.comp hV_proj_cont.measurable).indicator measurableSet_Ioo
  have hψ_int : Integrable ψ volume := by
    have hcomp_ae : (fun z => ψ (μ.real (Ioi z))) =ᵐ[μ] φBar := by
      filter_upwards [hμ.ae_mem, μ.ae_ne 0, μ.ae_ne h] with z hz hz0 hzh
      have hqz := hμ.measureReal_Ioi_mem_Ioo ⟨lt_of_le_of_ne hz.1 hz0.symm, lt_of_le_of_ne hz.2 hzh⟩
      simp [ψ, indicator_of_mem hqz, hμ.quantileValue_measureReal_Ioi hz]
    have h_int_map : Integrable ψ (Measure.map (fun z => μ.real (Ioi z)) μ) :=
      (integrable_map_measure hψ_meas.aestronglyMeasurable hmp.measurable.aemeasurable).2
        (hφ.integrable.congr hcomp_ae.symm)
    rw [hmp.map_eq] at h_int_map
    change IntegrableOn ψ (Icc 0 (μ.real univ)) volume at h_int_map
    have h_eq_ind : ψ = (Ioo 0 (μ.real univ)).indicator ψ := by
      funext q; by_cases hq : q ∈ Ioo 0 (μ.real univ) <;> simp [ψ, hq]
    rw [h_eq_ind]
    exact (h_int_map.mono_set Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo
  refine ⟨hψ_meas, hψ_int, fun w hw => ?_⟩
  set qw : ℝ := μ.real (Ioi w)
  have hqw : qw ∈ Icc 0 (μ.real univ) := ⟨measureReal_nonneg, measureReal_mono (subset_univ _)⟩
  have hae : (Ioi w).indicator φBar =ᵐ[μ] fun z => (Ioo 0 qw).indicator ψ (μ.real (Ioi z)) := by
    filter_upwards [hμ.ae_mem, μ.ae_ne 0, μ.ae_ne h, μ.ae_ne w] with z hz hz0 hzh hzw
    have hqz := hμ.measureReal_Ioi_mem_Ioo ⟨lt_of_le_of_ne hz.1 hz0.symm, lt_of_le_of_ne hz.2 hzh⟩
    rcases lt_or_gt_of_ne hzw with hlt | hgt
    · have hnot : μ.real (Ioi z) ∉ Ioo 0 qw := fun hm =>
        not_lt.2 hm.2.le (hμ.strictAntiOn_measureReal_Ioi hz hw hlt)
      rw [indicator_of_notMem (not_lt.2 hlt.le), indicator_of_notMem hnot]
    · have hmem : μ.real (Ioi z) ∈ Ioo 0 qw :=
        ⟨hqz.1, hμ.strictAntiOn_measureReal_Ioi hw hz hgt⟩
      rw [indicator_of_mem hgt, indicator_of_mem hmem]
      simp [ψ, indicator_of_mem hqz, hμ.quantileValue_measureReal_Ioi hz]
  rw [← integral_indicator measurableSet_Ioi, integral_congr_ae hae,
    ← integral_map hmp.measurable.aemeasurable
      (hψ_meas.indicator measurableSet_Ioo).aestronglyMeasurable,
    hmp.map_eq, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo]
  have hinter : Ioo 0 qw ∩ Icc 0 (μ.real univ) = Ioo 0 qw :=
    inter_eq_left.2 fun t ht => ⟨ht.1.le, ht.2.le.trans hqw.2⟩
  rw [hinter, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hqw.1]

/-- **Uniqueness of cumulative tail integrals for any continuous `IsIronedVirtualValue`:** every
`φBar` satisfying `IsIronedVirtualValue μ f h φBar` has tail integral
`∫ z in Ioi v, φBar z ∂μ = revenueEnvelope μ h (μ.real (Ioi v))` for all `v ∈ [0, h]`. -/
theorem IsIronedVirtualValue.setIntegral_Ioi_eq_revenueEnvelope {μ : Measure ℝ} [IsFiniteMeasure μ]
    {f : ℝ → NNReal} {h : ℝ} {φBar : ℝ → ℝ} (hμ : HasValueDensity μ f h) (hh : 0 < h)
    (hφ : IsIronedVirtualValue μ f h φBar) {v : ℝ} (hv : v ∈ Icc 0 h) :
    ∫ z in Ioi v, φBar z ∂μ = revenueEnvelope μ h (μ.real (Ioi v)) := by
  obtain ⟨_, _, _, _, _, hRB⟩ := hμ.revenueCurve_props hh.le
  obtain ⟨hM, hconcEnv, hcontEnv, hEnv0, hEnvM, _, _, _⟩ := hμ.revenueEnvelope_props hh
  obtain ⟨_, hψ_int, hG_eq⟩ := hφ.quantilePullback_props hμ hh
  set ψ : ℝ → ℝ := (Ioo 0 (μ.real univ)).indicator fun q => φBar (quantileValue μ h q)
  set G : ℝ → ℝ := fun q => ∫ t in (0 : ℝ)..q, ψ t
  have hG_cont : Continuous G :=
    intervalIntegral.continuous_primitive (fun _ _ => hψ_int.intervalIntegrable) 0
  have hψ_anti : AntitoneOn ψ (Ioo 0 (μ.real univ)) := by
    intro q₁ hq₁ q₂ hq₂ h12
    simp only [ψ, indicator_of_mem hq₁, indicator_of_mem hq₂]
    have hv_Ioc : ∀ q ∈ Ioo 0 (μ.real univ), quantileValue μ h q ∈ Ioc 0 h := fun q hq => by
      have hm := hμ.quantileValue_mem_Icc hh.le ⟨hq.1.le, hq.2.le⟩
      have hpos : 0 < quantileValue μ h q := by
        rw [← hμ.quantileValue_total hh.le]
        exact hμ.strictAntiOn_quantileValue hh.le ⟨hq.1.le, hq.2.le⟩ ⟨hM.le, le_rfl⟩ hq.2
      exact ⟨hpos, hm.2⟩
    exact hφ.monotoneOn (hv_Ioc q₂ hq₂) (hv_Ioc q₁ hq₁)
      ((hμ.strictAntiOn_quantileValue hh.le).antitoneOn
        ⟨hq₁.1.le, hq₁.2.le⟩ ⟨hq₂.1.le, hq₂.2.le⟩ h12)
  have hG_conc : ConcaveOn ℝ (Icc 0 (μ.real univ)) G := by
    refine concaveOn_of_slope_anti_adjacent (convex_Icc 0 (μ.real univ))
      fun {x y z} hx hz hxy hyz => ?_
    have hyIoo : y ∈ Ioo 0 (μ.real univ) := ⟨hx.1.trans_lt hxy, hyz.trans_le hz.2⟩
    have hdiff : ∀ {p q : ℝ}, p ≤ q → G q - G p = ∫ t in Ioo p q, ψ t := fun {p q} hpq => by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hψ_int.intervalIntegrable (a := 0) (b := p))
        (hψ_int.intervalIntegrable (a := p) (b := q))
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpq]
      dsimp only [G]; linarith
    have hupper : ∫ t in Ioo y z, ψ t ≤ (z - y) * ψ y := by
      have hle := setIntegral_mono_on hψ_int.integrableOn
        (integrableOn_const measure_Ioo_lt_top.ne) measurableSet_Ioo fun t ht =>
          hψ_anti hyIoo ⟨hyIoo.1.trans ht.1, ht.2.trans_le hz.2⟩ ht.1.le
      simpa only [setIntegral_const, Real.volume_real_Ioo_of_le hyz.le, smul_eq_mul] using hle
    have hlower : (y - x) * ψ y ≤ ∫ t in Ioo x y, ψ t := by
      have hle := setIntegral_mono_on (integrableOn_const measure_Ioo_lt_top.ne)
        hψ_int.integrableOn measurableSet_Ioo fun t ht =>
          hψ_anti ⟨hx.1.trans_lt ht.1, ht.2.trans hyIoo.2⟩ hyIoo ht.2.le
      simpa only [setIntegral_const, Real.volume_real_Ioo_of_le hxy.le, smul_eq_mul] using hle
    rw [hdiff hyz.le, hdiff hxy.le, div_le_iff₀ (sub_pos.2 hyz)]
    calc ∫ t in Ioo y z, ψ t ≤ (z - y) * ψ y := hupper
      _ = ψ y * (z - y) := mul_comm _ _
      _ ≤ ((∫ t in Ioo x y, ψ t) / (y - x)) * (z - y) :=
        mul_le_mul_of_nonneg_right ((le_div_iff₀ (sub_pos.2 hxy)).2 (by linarith))
          (sub_pos.2 hyz).le
  have hRG : ∀ q ∈ Icc 0 (μ.real univ), revenueCurve μ h q ≤ G q := fun q hq => by
    have hvq := hμ.quantileValue_mem_Icc hh.le hq
    have h1 := hφ.setIntegral_Ioi_le (quantileValue μ h q) hvq
    rw [hμ.setIntegral_Ioi_virtualValue_eq hvq.1, hG_eq _ hvq,
      hμ.measureReal_Ioi_quantileValue hh.le hq] at h1
    simpa only [revenueCurve, mul_comm] using h1
  have hG0 : G 0 = 0 := by simp [G]
  have hGM : G (μ.real univ) = 0 := by
    have h0 := hG_eq 0 ⟨le_rfl, hh.le⟩
    rw [hμ.measureReal_Ioi_zero] at h0
    dsimp only [G]
    rw [← h0]
    have hA : ∫ z in Ioi 0, φBar z ∂μ = ∫ z, φBar z ∂μ := by
      rw [← integral_indicator measurableSet_Ioi]
      exact integral_congr_ae (hμ.ae_pos.mono fun z hz => indicator_of_mem hz _)
    have hB : ∫ z in Ioi 0, virtualValue μ f z ∂μ = ∫ z, virtualValue μ f z ∂μ := by
      rw [← integral_indicator measurableSet_Ioi]
      exact integral_congr_ae (hμ.ae_pos.mono fun z hz => indicator_of_mem hz _)
    rw [hA, ← hφ.integral_eq, ← hB, hμ.setIntegral_Ioi_virtualValue_eq le_rfl, zero_mul]
  have hEnv_le_G : ∀ q ∈ Icc 0 (μ.real univ), revenueEnvelope μ h q ≤ G q := fun q hq => by
    rcases hq.1.eq_or_lt with rfl | hq0
    · rw [hEnv0, hG0]
    · rcases hq.2.eq_or_lt with hqM | hqM
      · rw [hqM, hEnvM, hGM]
      · exact upperConcaveEnvelope_le_of_concaveOn hG_conc hRG ⟨hq0, hqM⟩
  have hG_le_Env : ∀ q ∈ Icc 0 (μ.real univ), G q ≤ revenueEnvelope μ h q := by
    intro q₀ hq₀
    by_contra hlt
    have hstrict : revenueEnvelope μ h q₀ < G q₀ := lt_of_not_ge hlt
    have hq₀0 : 0 < q₀ :=
      lt_of_le_of_ne hq₀.1 fun h => by rw [← h, hEnv0, hG0] at hstrict; linarith
    have hq₀M : q₀ < μ.real univ :=
      lt_of_le_of_ne hq₀.2 fun h => by rw [h, hEnvM, hGM] at hstrict; linarith
    obtain ⟨a, b, haM, hbM, ha_lt, hb_gt, ha_eq, hb_eq, hgap⟩ :=
      exists_enclosing_eq_interval hM hcontEnv hG_cont.continuousOn (hEnv0.trans hG0.symm)
        (hEnvM.trans hGM.symm) hEnv_le_G ⟨hq₀0, hq₀M⟩ hstrict
    have hab : a < b := ha_lt.trans hb_gt
    have hψ_const : ∀ q ∈ Ioo a b, ψ q = ψ q₀ := by
      have hloc : ∀ q ∈ Ioo a b, ∃ ε > 0, ∀ t ∈ Ioo a b, |t - q| < ε → ψ t = ψ q := by
        intro q hq
        have hqM : q ∈ Ioo 0 (μ.real univ) := ⟨haM.1.trans_lt hq.1, hq.2.trans_le hbM.2⟩
        have hq_strict : revenueEnvelope μ h q < G q := hgap q hq
        set vq : ℝ := quantileValue μ h q
        have hvq_Ioo : vq ∈ Ioo 0 h := by
          refine ⟨?_, ?_⟩
          · rw [← hμ.quantileValue_total hh.le]
            exact hμ.strictAntiOn_quantileValue hh.le ⟨hqM.1.le, hqM.2.le⟩ ⟨hM.le, le_rfl⟩ hqM.2
          · rw [← hμ.quantileValue_zero hh.le]
            exact hμ.strictAntiOn_quantileValue hh.le ⟨le_rfl, hM.le⟩ ⟨hqM.1.le, hqM.2.le⟩ hqM.1
        have hvq_lt : ∫ z in Ioi vq, virtualValue μ f z ∂μ < ∫ z in Ioi vq, φBar z ∂μ := by
          rw [hμ.setIntegral_Ioi_virtualValue_eq hvq_Ioo.1.le,
            hG_eq vq ⟨hvq_Ioo.1.le, hvq_Ioo.2.le⟩,
            hμ.measureReal_Ioi_quantileValue hh.le ⟨hqM.1.le, hqM.2.le⟩]
          have hRq : vq * q = revenueCurve μ h q := by rw [revenueCurve, mul_comm]
          rw [hRq]
          exact (le_upperConcaveEnvelope hRB ⟨hqM.1.le, hqM.2.le⟩).trans_lt hq_strict
        obtain ⟨δ, hδ, hconst_v⟩ := hφ.locallyConstant_of_lt vq hvq_Ioo hvq_lt
        have hV_cont_at : ContinuousAt (quantileValue μ h) q :=
          (hμ.continuousOn_quantileValue hh.le).continuousAt (Icc_mem_nhds hqM.1 hqM.2)
        rw [Metric.continuousAt_iff] at hV_cont_at
        obtain ⟨ε, hε, hclose⟩ := hV_cont_at δ hδ
        refine ⟨ε, hε, fun t ht htq => ?_⟩
        have htM : t ∈ Ioo 0 (μ.real univ) := ⟨haM.1.trans_lt ht.1, ht.2.trans_le hbM.2⟩
        have hvt_Ioc : quantileValue μ h t ∈ Ioc 0 h := by
          refine ⟨?_, (hμ.quantileValue_mem_Icc hh.le ⟨htM.1.le, htM.2.le⟩).2⟩
          rw [← hμ.quantileValue_total hh.le]
          exact hμ.strictAntiOn_quantileValue hh.le ⟨htM.1.le, htM.2.le⟩ ⟨hM.le, le_rfl⟩ htM.2
        have hdist : |quantileValue μ h t - vq| < δ := by
          simpa only [Real.dist_eq] using hclose (by simpa only [Real.dist_eq] using htq)
        simp only [ψ, indicator_of_mem htM, indicator_of_mem hqM]
        exact hconst_v (quantileValue μ h t) hvt_Ioc hdist
      have hopen_of_loc : ∀ P : ℝ → Prop, IsOpen {q ∈ Ioo a b | P (ψ q)} := fun P => by
        rw [Metric.isOpen_iff]
        intro q hq
        obtain ⟨ε, hε, hconst⟩ := hloc q hq.1
        refine ⟨min ε (min (q - a) (b - q)),
          lt_min hε (lt_min (sub_pos.2 hq.1.1) (sub_pos.2 hq.1.2)), fun t ht => ?_⟩
        rw [Metric.mem_ball, Real.dist_eq] at ht
        have ht_ab : t ∈ Ioo a b :=
          ⟨by linarith [(abs_lt.1 (lt_of_lt_of_le ht ((min_le_right _ _).trans
              (min_le_left _ _)))).1],
           by linarith [(abs_lt.1 (lt_of_lt_of_le ht ((min_le_right _ _).trans
              (min_le_right _ _)))).2]⟩
        exact ⟨ht_ab, by rw [hconst t ht_ab (lt_of_lt_of_le ht (min_le_left _ _))]; exact hq.2⟩
      intro q hq
      by_contra hne
      have hcov : Ioo a b ⊆ {q ∈ Ioo a b | ψ q = ψ q₀} ∪ {q ∈ Ioo a b | ψ q ≠ ψ q₀} :=
        fun q hq => by by_cases h : ψ q = ψ q₀ <;> [exact Or.inl ⟨hq, h⟩; exact Or.inr ⟨hq, h⟩]
      obtain ⟨w, _, hw1, hw2⟩ := isPreconnected_Ioo _ _ (hopen_of_loc (· = ψ q₀))
        (hopen_of_loc (· ≠ ψ q₀)) hcov ⟨q₀, ⟨ha_lt, hb_gt⟩, ⟨ha_lt, hb_gt⟩, rfl⟩ ⟨q, hq, hq, hne⟩
      exact hw2.2 hw1.2
    have hG_seg : ∀ {r : ℝ}, a < r → r ≤ b → G r - G a = ψ q₀ * (r - a) := fun {r} har hrb => by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hψ_int.intervalIntegrable (a := 0) (b := a))
        (hψ_int.intervalIntegrable (a := a) (b := r))
      have heq : ∫ t in a..r, ψ t = ψ q₀ * (r - a) := by
        rw [intervalIntegral.integral_of_le har.le, integral_Ioc_eq_integral_Ioo,
          setIntegral_congr_fun measurableSet_Ioo fun t ht =>
            hψ_const t ⟨ht.1, ht.2.trans_le hrb⟩,
          setIntegral_const, Real.volume_real_Ioo_of_le har.le, smul_eq_mul, mul_comm]
      dsimp only [G]; linarith
    have hG_sec : G q₀ = revenueEnvelope μ h a +
        ((revenueEnvelope μ h b - revenueEnvelope μ h a) / (b - a)) * (q₀ - a) := by
      have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
      rw [ha_eq, hb_eq, hG_seg hab le_rfl, mul_div_cancel_right₀ _ hba]
      linarith [hG_seg ha_lt hb_gt.le]
    have hle_env := secant_le_concaveOn_inside hconcEnv haM hbM hab ⟨ha_lt.le, hb_gt.le⟩
    linarith
  rw [hG_eq v hv]
  exact le_antisymm (hG_le_Env _ ⟨measureReal_nonneg, measureReal_mono (subset_univ _)⟩)
    (hEnv_le_G _ ⟨measureReal_nonneg, measureReal_mono (subset_univ _)⟩)

/-- **Pointwise uniqueness at continuity points:** if `φBar` satisfies
`IsIronedVirtualValue μ f h φBar` and is continuous at `v ∈ (0, h)`, then
`ironedVirtualValue μ h v = φBar v`. -/
theorem IsIronedVirtualValue.eq_ironedVirtualValue_of_continuousAt {μ : Measure ℝ}
    [IsFiniteMeasure μ] {f : ℝ → NNReal} {h : ℝ} {φBar : ℝ → ℝ} (hμ : HasValueDensity μ f h)
    (hh : 0 < h) (hφ : IsIronedVirtualValue μ f h φBar) {v : ℝ} (hv : v ∈ Ioo 0 h)
    (hcont : ContinuousAt φBar v) : ironedVirtualValue μ h v = φBar v := by
  obtain ⟨_, hconcEnv, _, _, _, _, _, _⟩ := hμ.revenueEnvelope_props hh
  obtain ⟨hψ_meas, hψ_int, htail_pull⟩ := hφ.quantilePullback_props hμ hh
  set ψ : ℝ → ℝ := (Ioo 0 (μ.real univ)).indicator fun q => φBar (quantileValue μ h q)
  set q₀ : ℝ := μ.real (Ioi v)
  have hq₀ := hμ.measureReal_Ioi_mem_Ioo hv
  have hEnv_eq : ∀ q ∈ Ioo 0 (μ.real univ), revenueEnvelope μ h q = ∫ t in (0 : ℝ)..q, ψ t := by
    intro q hq
    have hvq := hμ.quantileValue_mem_Icc hh.le ⟨hq.1.le, hq.2.le⟩
    have h1 := hφ.setIntegral_Ioi_eq_revenueEnvelope hμ hh hvq
    have h2 := htail_pull _ hvq
    rw [hμ.measureReal_Ioi_quantileValue hh.le ⟨hq.1.le, hq.2.le⟩] at h1 h2
    exact h1.symm.trans h2
  have hψ_cont : ContinuousAt ψ q₀ := by
    have hV_cont : ContinuousAt (quantileValue μ h) q₀ :=
      (hμ.continuousOn_quantileValue hh.le).continuousAt (Icc_mem_nhds hq₀.1 hq₀.2)
    have hqV : quantileValue μ h q₀ = v := hμ.quantileValue_measureReal_Ioi ⟨hv.1.le, hv.2.le⟩
    have hcont' : ContinuousAt φBar (quantileValue μ h q₀) := by rwa [hqV]
    refine (hcont'.comp hV_cont).congr ?_
    filter_upwards [Ioo_mem_nhds hq₀.1 hq₀.2] with q hq
    exact (indicator_of_mem hq (fun t => φBar (quantileValue μ h t))).symm
  have hderiv_prim : HasDerivAt (fun q => ∫ t in (0 : ℝ)..q, ψ t) (ψ q₀) q₀ :=
    intervalIntegral.integral_hasDerivAt_right (hψ_int.intervalIntegrable)
      (hψ_meas.stronglyMeasurable.stronglyMeasurableAtFilter) hψ_cont
  have hderiv_env : HasDerivAt (revenueEnvelope μ h) (φBar v) q₀ := by
    have hval : ψ q₀ = φBar v := by
      rw [show ψ q₀ = φBar (quantileValue μ h q₀) from indicator_of_mem hq₀ _,
        hμ.quantileValue_measureReal_Ioi ⟨hv.1.le, hv.2.le⟩]
    rw [← hval]
    refine hderiv_prim.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hq₀.1 hq₀.2] with q hq
    exact hEnv_eq q hq
  simp only [ironedVirtualValue, not_le.2 hv.1, hv.2, ↓reduceIte]
  exact rightSlope_eq_of_hasDerivAt hconcEnv hq₀ hderiv_env

end ContinuousIroning

/-! ### 3. Constructive discrete Myerson ironing (Exercise 13.3) -/

section DiscreteIroning

namespace DiscretePrior

variable {m : ℕ} (D : DiscretePrior m)

/-- Cumulative upper-tail probability `q(s)` of the top `s` discrete types (`0 ≤ s ≤ m + 1`). -/
def upperTailProb (s : Fin (m + 2)) : ℝ :=
  ∑ j : Fin (m + 1) with m + 1 ≤ j.val + s.val, D.prob j

/-- Cumulative upper-tail virtual surplus `R(s)` of the top `s` discrete types. -/
noncomputable def upperTailVirtualSurplus (s : Fin (m + 2)) : ℝ :=
  ∑ j : Fin (m + 1) with m + 1 ≤ j.val + s.val, D.prob j * D.virtualValue j

private theorem upperTailProb_zero : D.upperTailProb 0 = 0 := by
  unfold upperTailProb
  refine Finset.sum_eq_zero fun j hj => ?_
  have h1 := (Finset.mem_filter.1 hj).2
  simp only [Fin.val_zero, add_zero] at h1
  have := j.isLt
  omega

private theorem upperTailVirtualSurplus_zero : D.upperTailVirtualSurplus 0 = 0 := by
  unfold upperTailVirtualSurplus
  refine Finset.sum_eq_zero fun j hj => ?_
  have h1 := (Finset.mem_filter.1 hj).2
  simp only [Fin.val_zero, add_zero] at h1
  have := j.isLt
  omega

private theorem upperTailVirtualSurplus_last :
    D.upperTailVirtualSurplus (Fin.last (m + 1)) = ∑ j, D.prob j * D.virtualValue j := by
  unfold upperTailVirtualSurplus
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last, iff_true]
  omega

private theorem filter_upperTail_succ (s : Fin (m + 1)) :
    (Finset.univ.filter fun j : Fin (m + 1) => m + 1 ≤ j.val + s.succ.val) =
      insert (Fin.rev s) (Finset.univ.filter fun j : Fin (m + 1) =>
        m + 1 ≤ j.val + s.castSucc.val) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.val_succ,
    Fin.val_castSucc, Fin.ext_iff, Fin.val_rev]
  omega

private theorem rev_notMem_filter_upperTail (s : Fin (m + 1)) :
    Fin.rev s ∉ (Finset.univ.filter fun j : Fin (m + 1) => m + 1 ≤ j.val + s.castSucc.val) := by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev, Fin.val_castSucc]
  omega

private theorem upperTailProb_succ (s : Fin (m + 1)) :
    D.upperTailProb s.succ = D.upperTailProb s.castSucc + D.prob (Fin.rev s) := by
  unfold upperTailProb
  rw [filter_upperTail_succ, Finset.sum_insert (rev_notMem_filter_upperTail s), add_comm]

private theorem upperTailVirtualSurplus_succ (s : Fin (m + 1)) :
    D.upperTailVirtualSurplus s.succ =
      D.upperTailVirtualSurplus s.castSucc + D.prob (Fin.rev s) * D.virtualValue (Fin.rev s) := by
  unfold upperTailVirtualSurplus
  rw [filter_upperTail_succ, Finset.sum_insert (rev_notMem_filter_upperTail s), add_comm]

private theorem upperTailProb_strictMono : StrictMono D.upperTailProb := by
  refine Fin.strictMono_iff_lt_succ.2 fun s => ?_
  rw [D.upperTailProb_succ s]
  linarith [D.prob_pos (Fin.rev s)]

private theorem upperTailVirtualSurplus_rev_succ (k : Fin (m + 1)) :
    D.upperTailVirtualSurplus (Fin.rev k).succ =
      ∑ j with k ≤ j, D.prob j * D.virtualValue j := by
  unfold upperTailVirtualSurplus
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ, Fin.val_rev, Fin.le_def]
  omega

/-- Affine majorants `(slope, intercept)` of the discrete quantile revenue curve
`(D.upperTailProb, D.upperTailVirtualSurplus)`. -/
private structure DiscreteAffineMajorant (D : DiscretePrior m) where
  slope : ℝ
  intercept : ℝ
  le : ∀ s : Fin (m + 2), D.upperTailVirtualSurplus s ≤ slope * D.upperTailProb s + intercept

/-- Upper concave envelope of the discrete quantile revenue curve on `Fin (m + 2)`. -/
noncomputable def discreteRevenueEnvelope (s : Fin (m + 2)) : ℝ :=
  ⨅ p : DiscreteAffineMajorant D, p.slope * D.upperTailProb s + p.intercept

private theorem discreteAffineMajorant_nonempty : Nonempty (DiscreteAffineMajorant D) := by
  set C : ℝ := Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ D.upperTailVirtualSurplus
  exact ⟨⟨0, C, fun s => by
    simpa only [zero_mul, zero_add] using
      Finset.le_sup' D.upperTailVirtualSurplus (Finset.mem_univ s)⟩⟩

private theorem discreteRevenueEnvelope_bddBelow (s : Fin (m + 2)) :
    BddBelow (range fun p : DiscreteAffineMajorant D =>
      p.slope * D.upperTailProb s + p.intercept) :=
  ⟨D.upperTailVirtualSurplus s, by rintro _ ⟨p, rfl⟩; exact p.le s⟩

private theorem upperTailVirtualSurplus_le_envelope (s : Fin (m + 2)) :
    D.upperTailVirtualSurplus s ≤ D.discreteRevenueEnvelope s := by
  have : Nonempty (DiscreteAffineMajorant D) := D.discreteAffineMajorant_nonempty
  exact le_ciInf fun p => p.le s

private theorem discreteRevenueEnvelope_le (s : Fin (m + 2)) {a b : ℝ}
    (hL : ∀ r : Fin (m + 2), D.upperTailVirtualSurplus r ≤ a * D.upperTailProb r + b) :
    D.discreteRevenueEnvelope s ≤ a * D.upperTailProb s + b :=
  ciInf_le (D.discreteRevenueEnvelope_bddBelow s) ⟨a, b, hL⟩

private theorem discreteRevenueEnvelope_zero : D.discreteRevenueEnvelope 0 = 0 := by
  refine le_antisymm ?_ (by simpa only [D.upperTailVirtualSurplus_zero] using
    D.upperTailVirtualSurplus_le_envelope 0)
  set a : ℝ := Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ fun r : Fin (m + 1) =>
    (D.upperTailVirtualSurplus r.succ - D.upperTailVirtualSurplus 0) /
      (D.upperTailProb r.succ - D.upperTailProb 0)
  have hmaj : ∀ s : Fin (m + 2), D.upperTailVirtualSurplus s ≤ a * D.upperTailProb s + 0 := by
    intro s
    refine Fin.cases ?_ (fun r => ?_) s
    · simp only [D.upperTailVirtualSurplus_zero, D.upperTailProb_zero, mul_zero, add_zero, le_refl]
    · have hpos : 0 < D.upperTailProb r.succ - D.upperTailProb 0 :=
        sub_pos.2 (D.upperTailProb_strictMono (Fin.succ_pos r))
      have hle : (D.upperTailVirtualSurplus r.succ - D.upperTailVirtualSurplus 0) /
          (D.upperTailProb r.succ - D.upperTailProb 0) ≤ a :=
        Finset.le_sup' (f := fun j : Fin (m + 1) =>
          (D.upperTailVirtualSurplus j.succ - D.upperTailVirtualSurplus 0) /
            (D.upperTailProb j.succ - D.upperTailProb 0)) (Finset.mem_univ r)
      rw [div_le_iff₀ hpos, D.upperTailVirtualSurplus_zero, D.upperTailProb_zero, sub_zero,
        sub_zero] at hle
      linarith
  simpa only [D.upperTailProb_zero, mul_zero, add_zero] using D.discreteRevenueEnvelope_le 0 hmaj

private theorem discreteRevenueEnvelope_last :
    D.discreteRevenueEnvelope (Fin.last (m + 1)) =
      D.upperTailVirtualSurplus (Fin.last (m + 1)) := by
  refine le_antisymm ?_ (D.upperTailVirtualSurplus_le_envelope _)
  set a : ℝ := Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ fun r : Fin (m + 1) =>
    (D.upperTailVirtualSurplus (Fin.last (m + 1)) - D.upperTailVirtualSurplus r.castSucc) /
      (D.upperTailProb (Fin.last (m + 1)) - D.upperTailProb r.castSucc)
  set b : ℝ := D.upperTailVirtualSurplus (Fin.last (m + 1)) - a * D.upperTailProb (Fin.last (m + 1))
  have hmaj : ∀ s : Fin (m + 2), D.upperTailVirtualSurplus s ≤ a * D.upperTailProb s + b := by
    intro s
    refine Fin.lastCases ?_ (fun r => ?_) s
    · simp only [b]; linarith
    · have hlt : r.castSucc < Fin.last (m + 1) := Fin.castSucc_lt_last r
      have hpos : 0 < D.upperTailProb (Fin.last (m + 1)) - D.upperTailProb r.castSucc :=
        sub_pos.2 (D.upperTailProb_strictMono hlt)
      have hle : a ≤ (D.upperTailVirtualSurplus (Fin.last (m + 1)) -
            D.upperTailVirtualSurplus r.castSucc) /
          (D.upperTailProb (Fin.last (m + 1)) - D.upperTailProb r.castSucc) :=
        Finset.inf'_le (f := fun j : Fin (m + 1) =>
          (D.upperTailVirtualSurplus (Fin.last (m + 1)) - D.upperTailVirtualSurplus j.castSucc) /
            (D.upperTailProb (Fin.last (m + 1)) - D.upperTailProb j.castSucc)) (Finset.mem_univ r)
      rw [le_div_iff₀ hpos] at hle
      dsimp only [b]
      linarith
  have h := D.discreteRevenueEnvelope_le (Fin.last (m + 1)) hmaj
  dsimp only [b] at h
  linarith

private theorem discreteRevenueEnvelope_slope_anti {r₁ r₂ r₃ : Fin (m + 2)}
    (h12 : r₁ < r₂) (h23 : r₂ < r₃) :
    (D.discreteRevenueEnvelope r₃ - D.discreteRevenueEnvelope r₂) /
        (D.upperTailProb r₃ - D.upperTailProb r₂) ≤
      (D.discreteRevenueEnvelope r₂ - D.discreteRevenueEnvelope r₁) /
        (D.upperTailProb r₂ - D.upperTailProb r₁) := by
  have : Nonempty (DiscreteAffineMajorant D) := D.discreteAffineMajorant_nonempty
  have hq12 : 0 < D.upperTailProb r₂ - D.upperTailProb r₁ :=
    sub_pos.2 (D.upperTailProb_strictMono h12)
  have hq23 : 0 < D.upperTailProb r₃ - D.upperTailProb r₂ :=
    sub_pos.2 (D.upperTailProb_strictMono h23)
  have hq13 : 0 < D.upperTailProb r₃ - D.upperTailProb r₁ := by linarith
  set α : ℝ := (D.upperTailProb r₃ - D.upperTailProb r₂) /
    (D.upperTailProb r₃ - D.upperTailProb r₁)
  set β : ℝ := (D.upperTailProb r₂ - D.upperTailProb r₁) /
    (D.upperTailProb r₃ - D.upperTailProb r₁)
  have hα : 0 ≤ α := by positivity
  have hβ : 0 ≤ β := by positivity
  have hαβ : α + β = 1 := by
    simp only [α, β, ← add_div]
    rw [show D.upperTailProb r₃ - D.upperTailProb r₂ + (D.upperTailProb r₂ - D.upperTailProb r₁) =
      D.upperTailProb r₃ - D.upperTailProb r₁ by ring, div_self hq13.ne']
  have hqmid : α * D.upperTailProb r₁ + β * D.upperTailProb r₃ = D.upperTailProb r₂ := by
    simp only [α, β]
    field_simp [hq13.ne']
    ring
  have hconc : α * D.discreteRevenueEnvelope r₁ + β * D.discreteRevenueEnvelope r₃ ≤
      D.discreteRevenueEnvelope r₂ := by
    refine le_ciInf fun p => ?_
    have h1 := ciInf_le (D.discreteRevenueEnvelope_bddBelow r₁) p
    have h3 := ciInf_le (D.discreteRevenueEnvelope_bddBelow r₃) p
    have hlin : α * (p.slope * D.upperTailProb r₁ + p.intercept) +
        β * (p.slope * D.upperTailProb r₃ + p.intercept) =
        p.slope * D.upperTailProb r₂ + p.intercept := by
      calc α * (p.slope * D.upperTailProb r₁ + p.intercept) +
            β * (p.slope * D.upperTailProb r₃ + p.intercept)
          = p.slope * (α * D.upperTailProb r₁ + β * D.upperTailProb r₃) + (α + β) * p.intercept :=
            by ring
        _ = p.slope * D.upperTailProb r₂ + p.intercept := by rw [hqmid, hαβ, one_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left h1 hα) (mul_le_mul_of_nonneg_left h3 hβ)).trans_eq
      hlin
  rw [div_le_div_iff₀ hq23 hq12]
  have hmul := mul_le_mul_of_nonneg_left hconc hq13.le
  simp only [α, β, mul_add] at hmul
  rw [← mul_assoc, mul_div_cancel₀ _ hq13.ne', ← mul_assoc, mul_div_cancel₀ _ hq13.ne'] at hmul
  nlinarith

private theorem discreteRevenueEnvelope_eq_chord_of_lt (s : Fin m)
    (hlt : D.upperTailVirtualSurplus s.succ.castSucc <
      D.discreteRevenueEnvelope s.succ.castSucc) :
    (D.discreteRevenueEnvelope s.succ.succ - D.discreteRevenueEnvelope s.succ.castSucc) /
        (D.upperTailProb s.succ.succ - D.upperTailProb s.succ.castSucc) =
      (D.discreteRevenueEnvelope s.succ.castSucc - D.discreteRevenueEnvelope s.castSucc.castSucc) /
        (D.upperTailProb s.succ.castSucc - D.upperTailProb s.castSucc.castSucc) := by
  set a : Fin (m + 2) := s.castSucc.castSucc
  set mid : Fin (m + 2) := s.succ.castSucc
  set b : Fin (m + 2) := s.succ.succ
  have ham : a < mid := by simp [a, mid, Fin.lt_def]
  have hmb : mid < b := by simp [mid, b, Fin.lt_def]
  have hab : a < b := ham.trans hmb
  have hqab : 0 < D.upperTailProb b - D.upperTailProb a :=
    sub_pos.2 (D.upperTailProb_strictMono hab)
  have hqam : 0 < D.upperTailProb mid - D.upperTailProb a :=
    sub_pos.2 (D.upperTailProb_strictMono ham)
  have hqmb : 0 < D.upperTailProb b - D.upperTailProb mid :=
    sub_pos.2 (D.upperTailProb_strictMono hmb)
  set sl : ℝ := (D.discreteRevenueEnvelope b - D.discreteRevenueEnvelope a) /
    (D.upperTailProb b - D.upperTailProb a)
  set ic : ℝ := D.discreteRevenueEnvelope a - sl * D.upperTailProb a
  set d : ℝ := max 0 (D.upperTailVirtualSurplus mid - (sl * D.upperTailProb mid + ic))
  have hmaj : ∀ r : Fin (m + 2),
      D.upperTailVirtualSurplus r ≤ sl * D.upperTailProb r + (ic + d) := by
    intro r
    by_cases hrmid : r = mid
    · rw [hrmid]
      have hd : D.upperTailVirtualSurplus mid - (sl * D.upperTailProb mid + ic) ≤ d :=
        le_max_right _ _
      linarith
    · have hle_d : 0 ≤ d := le_max_left _ _
      have hout : r ≤ a ∨ b ≤ r := by
        simp only [a, mid, b, Fin.ext_iff, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at hrmid ⊢
        omega
      refine (D.upperTailVirtualSurplus_le_envelope r).trans ?_
      rcases hout with hra | hbr
      · rcases hra.eq_or_lt with rfl | hralt
        · simp only [ic]; linarith
        · have hs := D.discreteRevenueEnvelope_slope_anti hralt hab
          have hqr : 0 < D.upperTailProb a - D.upperTailProb r :=
            sub_pos.2 (D.upperTailProb_strictMono hralt)
          rw [div_le_div_iff₀ hqab hqr] at hs
          have h1 : D.discreteRevenueEnvelope r - D.discreteRevenueEnvelope a ≤
              sl * (D.upperTailProb r - D.upperTailProb a) := by
            simp only [sl]
            rw [div_mul_eq_mul_div, le_div_iff₀ hqab]
            nlinarith
          dsimp only [ic]; linarith
      · rcases hbr.eq_or_lt with rfl | hbrlt
        · have hlin : sl * D.upperTailProb b + ic = D.discreteRevenueEnvelope b := by
            simp only [sl, ic]
            field_simp [hqab.ne']
            ring
          linarith
        · have hs := D.discreteRevenueEnvelope_slope_anti hab hbrlt
          have hqr : 0 < D.upperTailProb r - D.upperTailProb b :=
            sub_pos.2 (D.upperTailProb_strictMono hbrlt)
          rw [div_le_div_iff₀ hqr hqab] at hs
          have h1 : D.discreteRevenueEnvelope r - D.discreteRevenueEnvelope a ≤
              sl * (D.upperTailProb r - D.upperTailProb a) := by
            simp only [sl]
            rw [div_mul_eq_mul_div, le_div_iff₀ hqab]
            nlinarith
          dsimp only [ic]; linarith
  have hmid_le : D.discreteRevenueEnvelope mid ≤ sl * D.upperTailProb mid + (ic + d) :=
    D.discreteRevenueEnvelope_le mid hmaj
  have hmid_eq : D.discreteRevenueEnvelope mid ≤ sl * D.upperTailProb mid + ic := by
    by_cases hd0 : 0 ≤ D.upperTailVirtualSurplus mid - (sl * D.upperTailProb mid + ic)
    · exfalso
      have hd_eq : d = D.upperTailVirtualSurplus mid - (sl * D.upperTailProb mid + ic) :=
        max_eq_right hd0
      rw [hd_eq] at hmid_le
      linarith
    · have hd_eq : d = 0 := max_eq_left (le_of_not_ge hd0)
      rw [hd_eq, add_zero] at hmid_le
      exact hmid_le
  refine le_antisymm (D.discreteRevenueEnvelope_slope_anti ham hmb) ?_
  rw [div_le_div_iff₀ hqam hqmb]
  have hlin : D.discreteRevenueEnvelope mid - D.discreteRevenueEnvelope a ≤
      ((D.discreteRevenueEnvelope b - D.discreteRevenueEnvelope a) /
        (D.upperTailProb b - D.upperTailProb a)) * (D.upperTailProb mid - D.upperTailProb a) := by
    simp only [sl, ic] at hmid_eq
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hqab] at hlin
  nlinarith

/-- **Constructive discrete Myerson ironed virtual valuation** ([Myerson1981];
[HartlineKarlin2007], Exercise 13.3, p. 360): the incremental slope of the discrete upper concave
envelope `discreteRevenueEnvelope` across type `k`. -/
@[expose] noncomputable def ironedVirtualValue (k : Fin (m + 1)) : ℝ :=
  (D.discreteRevenueEnvelope (Fin.rev k).succ -
    D.discreteRevenueEnvelope (Fin.rev k).castSucc) / D.prob k

private theorem sum_ironedVirtualValue_upperTail (s : Fin (m + 2)) :
    (∑ j : Fin (m + 1) with m + 1 ≤ j.val + s.val, D.prob j * D.ironedVirtualValue j) =
      D.discreteRevenueEnvelope s := by
  induction s using Fin.inductionOn with
  | zero =>
    rw [D.discreteRevenueEnvelope_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    have h1 := (Finset.mem_filter.1 hj).2
    simp only [Fin.val_zero, add_zero] at h1
    have := j.isLt
    omega
  | succ s ih =>
    rw [filter_upperTail_succ, Finset.sum_insert (rev_notMem_filter_upperTail s), ih,
      ironedVirtualValue, Fin.rev_rev,
      mul_div_cancel₀ _ (D.prob_pos (Fin.rev s)).ne']
    ring

private theorem sum_ironedVirtualValue_Ici (k : Fin (m + 1)) :
    (∑ j with k ≤ j, D.prob j * D.ironedVirtualValue j) =
      D.discreteRevenueEnvelope (Fin.rev k).succ := by
  rw [← D.sum_ironedVirtualValue_upperTail (Fin.rev k).succ]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ, Fin.val_rev, Fin.le_def]
  omega

/-- **Constructive discrete Myerson ironing theorem** ([Myerson1981]; [HartlineKarlin2007],
Exercise 13.3, p. 360): for every `DiscretePrior m`, `D.ironedVirtualValue` unconditionally
satisfies `IsDiscreteIronedVirtualValue D D.ironedVirtualValue`. -/
theorem isDiscreteIronedVirtualValue_ironedVirtualValue :
    IsDiscreteIronedVirtualValue D D.ironedVirtualValue where
  monotone := by
    refine Fin.monotone_iff_le_succ.2 fun i => ?_
    set s : Fin m := Fin.rev i
    have hrev_succ : Fin.rev i.succ = s.castSucc := by
      ext; simp only [s, Fin.val_rev, Fin.val_succ, Fin.val_castSucc]; omega
    have hrev_cast : Fin.rev i.castSucc = s.succ := by
      ext; simp only [s, Fin.val_rev, Fin.val_succ, Fin.val_castSucc]; omega
    have hprob1 : D.upperTailProb s.succ.succ - D.upperTailProb s.succ.castSucc =
        D.prob i.castSucc := by
      rw [D.upperTailProb_succ s.succ, ← hrev_cast, Fin.rev_rev]; ring
    have hprob2 : D.upperTailProb s.castSucc.succ - D.upperTailProb s.castSucc.castSucc =
        D.prob i.succ := by
      rw [D.upperTailProb_succ s.castSucc, ← hrev_succ, Fin.rev_rev]; ring
    have hslope := D.discreteRevenueEnvelope_slope_anti
      (show s.castSucc.castSucc < s.succ.castSucc by
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega)
      (show s.succ.castSucc < s.succ.succ by
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega)
    have hmid : s.castSucc.succ = s.succ.castSucc := by ext; simp
    rw [ironedVirtualValue, ironedVirtualValue, hrev_cast, hrev_succ, hmid, ← hprob1, ← hprob2]
    exact hslope
  tail_le k := by
    rw [D.sum_ironedVirtualValue_Ici k, ← D.upperTailVirtualSurplus_rev_succ k]
    exact D.upperTailVirtualSurplus_le_envelope _
  sum_eq := by
    have h0 : (∑ j : Fin (m + 1), D.prob j * D.ironedVirtualValue j) =
        ∑ j : Fin (m + 1) with (0 : Fin (m + 1)) ≤ j, D.prob j * D.ironedVirtualValue j :=
      Finset.sum_congr (by ext j; simp) fun _ _ => rfl
    rw [h0, D.sum_ironedVirtualValue_Ici 0]
    have hlast : (Fin.rev (0 : Fin (m + 1))).succ = Fin.last (m + 1) := by
      ext; simp [Fin.val_last]
    rw [hlast, D.discreteRevenueEnvelope_last, D.upperTailVirtualSurplus_last]
  eq_of_lt i hlt := by
    set s : Fin m := Fin.rev i
    have hrev_succ : Fin.rev i.succ = s.castSucc := by
      ext; simp only [s, Fin.val_rev, Fin.val_succ, Fin.val_castSucc]; omega
    have hrev_cast : Fin.rev i.castSucc = s.succ := by
      ext; simp only [s, Fin.val_rev, Fin.val_succ, Fin.val_castSucc]; omega
    have hmid : s.castSucc.succ = s.succ.castSucc := by ext; simp
    rw [D.sum_ironedVirtualValue_Ici i.succ, ← D.upperTailVirtualSurplus_rev_succ i.succ,
      hrev_succ, hmid] at hlt
    have heq := D.discreteRevenueEnvelope_eq_chord_of_lt s hlt
    have hprob1 : D.upperTailProb s.succ.succ - D.upperTailProb s.succ.castSucc =
        D.prob i.castSucc := by
      rw [D.upperTailProb_succ s.succ, ← hrev_cast, Fin.rev_rev]; ring
    have hprob2 : D.upperTailProb s.succ.castSucc - D.upperTailProb s.castSucc.castSucc =
        D.prob i.succ := by
      rw [← hmid, D.upperTailProb_succ s.castSucc, ← hrev_succ, Fin.rev_rev]; ring
    rw [ironedVirtualValue, ironedVirtualValue, hrev_cast, hrev_succ, hmid, ← hprob1, ← hprob2]
    exact heq

end DiscretePrior

/-- **Uniqueness of discrete ironed virtual valuations:** any `φBar` satisfying
`IsDiscreteIronedVirtualValue D φBar` equals the constructed `D.ironedVirtualValue` pointwise. -/
theorem IsDiscreteIronedVirtualValue.eq_ironedVirtualValue {m : ℕ} {D : DiscretePrior m}
    {φBar : Fin (m + 1) → ℝ} (hφ : IsDiscreteIronedVirtualValue D φBar) :
    φBar = D.ironedVirtualValue := by
  set G : Fin (m + 2) → ℝ := fun s =>
    ∑ j : Fin (m + 1) with m + 1 ≤ j.val + s.val, D.prob j * φBar j
  have hG0 : G 0 = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have h1 := (Finset.mem_filter.1 hj).2
    simp only [Fin.val_zero, add_zero] at h1
    have := j.isLt; omega
  have hGsucc : ∀ s : Fin (m + 1),
      G s.succ = G s.castSucc + D.prob (Fin.rev s) * φBar (Fin.rev s) :=
    fun s => by
      dsimp only [G]
      rw [DiscretePrior.filter_upperTail_succ,
        Finset.sum_insert (DiscretePrior.rev_notMem_filter_upperTail s), add_comm]
  have hG_last : G (Fin.last (m + 1)) = D.discreteRevenueEnvelope (Fin.last (m + 1)) := by
    rw [D.discreteRevenueEnvelope_last, D.upperTailVirtualSurplus_last, hφ.sum_eq]
    dsimp only [G]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last, iff_true]
    omega
  have hRG : ∀ s : Fin (m + 2), D.upperTailVirtualSurplus s ≤ G s := fun s => by
    refine Fin.cases ?_ (fun r => ?_) s
    · rw [D.upperTailVirtualSurplus_zero, hG0]
    · set k : Fin (m + 1) := Fin.rev r
      have hr : (Fin.rev k).succ = r.succ := by simp [k]
      rw [← hr, D.upperTailVirtualSurplus_rev_succ k]
      have hGk : G (Fin.rev k).succ = ∑ j with k ≤ j, D.prob j * φBar j := by
        dsimp only [G]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ, Fin.val_rev,
          Fin.le_def]
        omega
      rw [hGk]
      exact hφ.tail_le k
  have hG_step_le : ∀ (r : Fin (m + 2)) (s : Fin (m + 1)),
      G r - G s.castSucc ≤ φBar (Fin.rev s) * (D.upperTailProb r - D.upperTailProb s.castSucc) := by
    intro r s
    have hdiff : ∀ (u v : Fin (m + 2)), u ≤ v →
        G v - G u = ∑ t : Fin (m + 1) with u.val ≤ t.val ∧ t.val < v.val,
          D.prob (Fin.rev t) * φBar (Fin.rev t) ∧
        D.upperTailProb v - D.upperTailProb u =
          ∑ t : Fin (m + 1) with u.val ≤ t.val ∧ t.val < v.val, D.prob (Fin.rev t) := by
      intro u v huv
      induction v using Fin.inductionOn with
      | zero =>
        have hu0 : u = 0 := Fin.le_zero_iff.1 huv
        subst hu0
        simp
      | succ v ih =>
        rcases huv.eq_or_lt with rfl | hlt
        · have hemp : (Finset.univ.filter fun t : Fin (m + 1) =>
              v.succ.val ≤ t.val ∧ t.val < v.succ.val) = ∅ := by
            ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]; omega
          rw [hemp, Finset.sum_empty, Finset.sum_empty, sub_self, sub_self]
          exact ⟨rfl, rfl⟩
        · have huv' : u ≤ v.castSucc := by
            simp only [Fin.le_def, Fin.lt_def, Fin.val_succ, Fin.val_castSucc] at hlt ⊢
            omega
          obtain ⟨h1, h2⟩ := ih huv'
          have hfilt : (Finset.univ.filter fun t : Fin (m + 1) =>
                u.val ≤ t.val ∧ t.val < v.succ.val) =
              insert v (Finset.univ.filter fun t : Fin (m + 1) =>
                u.val ≤ t.val ∧ t.val < v.castSucc.val) := by
            ext t
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
            have := Fin.le_def.1 huv'
            simp only [Fin.val_castSucc] at this
            omega
          have hnot : v ∉ (Finset.univ.filter fun t : Fin (m + 1) =>
              u.val ≤ t.val ∧ t.val < v.castSucc.val) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc]
            omega
          rw [hfilt, Finset.sum_insert hnot, Finset.sum_insert hnot, hGsucc, D.upperTailProb_succ]
          exact ⟨by linarith, by linarith⟩
    rcases le_total s.castSucc r with hle | hge
    · obtain ⟨h1, h2⟩ := hdiff s.castSucc r hle
      rw [h1, h2, Finset.mul_sum]
      refine Finset.sum_le_sum fun t ht => ?_
      have hst : s ≤ t := (Finset.mem_filter.1 ht).2.1
      have hrev : Fin.rev t ≤ Fin.rev s := Fin.rev_le_rev.2 hst
      rw [mul_comm (φBar (Fin.rev s))]
      exact mul_le_mul_of_nonneg_left (hφ.monotone hrev) (D.prob_pos _).le
    · obtain ⟨h1, h2⟩ := hdiff r s.castSucc hge
      have h1' : G r - G s.castSucc = -(G s.castSucc - G r) := by ring
      have h2' : D.upperTailProb r - D.upperTailProb s.castSucc =
          -(D.upperTailProb s.castSucc - D.upperTailProb r) := by ring
      rw [h1', h2', mul_neg, neg_le_neg_iff, h1, h2, Finset.mul_sum]
      refine Finset.sum_le_sum fun t ht => ?_
      have hts : t < s := (Finset.mem_filter.1 ht).2.2
      have hrev : Fin.rev s ≤ Fin.rev t := Fin.rev_le_rev.2 hts.le
      rw [mul_comm (φBar (Fin.rev s))]
      exact mul_le_mul_of_nonneg_left (hφ.monotone hrev) (D.prob_pos _).le
  have hEnv_le_G : ∀ s : Fin (m + 2), D.discreteRevenueEnvelope s ≤ G s := fun s => by
    refine Fin.lastCases (by rw [hG_last]) (fun r => ?_) s
    have hmaj : ∀ u : Fin (m + 2),
        D.upperTailVirtualSurplus u ≤
          φBar (Fin.rev r) * D.upperTailProb u +
            (G r.castSucc - φBar (Fin.rev r) * D.upperTailProb r.castSucc) := fun u => by
      linarith [hRG u, hG_step_le u r]
    have hle := D.discreteRevenueEnvelope_le r.castSucc hmaj
    linarith
  have hG_eq_Env : ∀ s : Fin (m + 2), G s = D.discreteRevenueEnvelope s := by
    by_contra hne
    push Not at hne
    set M : ℝ := Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ fun s =>
      G s - D.discreteRevenueEnvelope s
    have hM_pos : 0 < M := by
      obtain ⟨s₀, hs₀⟩ := hne
      have hlt : D.discreteRevenueEnvelope s₀ < G s₀ := lt_of_le_of_ne (hEnv_le_G s₀) hs₀.symm
      exact (sub_pos.2 hlt).trans_le
        (Finset.le_sup' (f := fun s => G s - D.discreteRevenueEnvelope s) (Finset.mem_univ s₀))
    set Smax : Finset (Fin (m + 2)) :=
      Finset.univ.filter fun s => G s - D.discreteRevenueEnvelope s = M
    have hSmax_ne : Smax.Nonempty := by
      obtain ⟨s, _, hs⟩ := Finset.exists_mem_eq_sup' ⟨0, Finset.mem_univ _⟩
        (fun s : Fin (m + 2) => G s - D.discreteRevenueEnvelope s)
      exact ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ s, hs.symm⟩⟩
    set sStar : Fin (m + 2) := Smax.min' hSmax_ne
    have hsStar_mem : sStar ∈ Smax := Finset.min'_mem Smax hSmax_ne
    have hsStar_eq : G sStar - D.discreteRevenueEnvelope sStar = M :=
      (Finset.mem_filter.1 hsStar_mem).2
    have hs0 : sStar ≠ 0 := fun h => by
      rw [h, hG0, D.discreteRevenueEnvelope_zero, sub_self] at hsStar_eq; linarith
    have hsLast : sStar ≠ Fin.last (m + 1) := fun h => by
      rw [h, hG_last, sub_self] at hsStar_eq; linarith
    have hs_pos : 0 < sStar.val := Nat.pos_of_ne_zero fun h => hs0 (Fin.ext h)
    have hs_lt : sStar.val < m + 1 :=
      lt_of_le_of_ne (Nat.lt_succ_iff.1 sStar.isLt) fun h => hsLast (Fin.ext h)
    set t : Fin m := ⟨sStar.val - 1, by omega⟩
    have ht_mid : sStar = t.succ.castSucc := by ext; simp [t]; omega
    set i : Fin m := Fin.rev t
    have hrev_succ : Fin.rev i.succ = t.castSucc := by
      ext; simp only [i, Fin.val_rev, Fin.val_succ, Fin.val_castSucc]; omega
    have hrev_cast : Fin.rev i.castSucc = t.succ := by
      ext; simp only [i, Fin.val_rev, Fin.val_succ, Fin.val_castSucc]; omega
    have hlt_tail : ∑ j with i.succ ≤ j, D.prob j * D.virtualValue j <
        ∑ j with i.succ ≤ j, D.prob j * φBar j := by
      have hmid_eq : (Fin.rev i.succ).succ = sStar := by
        rw [hrev_succ, ht_mid]; ext; simp
      rw [← D.upperTailVirtualSurplus_rev_succ i.succ, hmid_eq]
      have hG_i : G sStar = ∑ j with i.succ ≤ j, D.prob j * φBar j := by
        rw [← hmid_eq]
        dsimp only [G]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ, Fin.val_rev,
          Fin.le_def]
        omega
      rw [← hG_i]
      linarith [D.upperTailVirtualSurplus_le_envelope sStar]
    have hpool : φBar i.castSucc = φBar i.succ := hφ.eq_of_lt i hlt_tail
    have hprev_lt : G t.castSucc.castSucc - D.discreteRevenueEnvelope t.castSucc.castSucc < M := by
      have hle : G t.castSucc.castSucc - D.discreteRevenueEnvelope t.castSucc.castSucc ≤ M :=
        Finset.le_sup' (f := fun s => G s - D.discreteRevenueEnvelope s) (Finset.mem_univ _)
      refine lt_of_le_of_ne hle fun heq => ?_
      have hmem : t.castSucc.castSucc ∈ Smax := Finset.mem_filter.2 ⟨Finset.mem_univ _, heq⟩
      have hmin := Finset.min'_le Smax _ hmem
      have : t.castSucc.castSucc < sStar := by
        rw [ht_mid]; simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega
      exact not_lt.2 hmin this
    have hnext_le : G t.succ.succ - D.discreteRevenueEnvelope t.succ.succ ≤ M :=
      Finset.le_sup' (f := fun s => G s - D.discreteRevenueEnvelope s) (Finset.mem_univ _)
    have hq1 : 0 < D.upperTailProb t.succ.castSucc - D.upperTailProb t.castSucc.castSucc :=
      sub_pos.2 (D.upperTailProb_strictMono
        (by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega))
    have hq2 : 0 < D.upperTailProb t.succ.succ - D.upperTailProb t.succ.castSucc :=
      sub_pos.2 (D.upperTailProb_strictMono
        (by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega))
    have hG1 : G t.succ.castSucc - G t.castSucc.castSucc =
        φBar i.succ * (D.upperTailProb t.succ.castSucc - D.upperTailProb t.castSucc.castSucc) := by
      have hmid : t.castSucc.succ = t.succ.castSucc := by ext; simp
      rw [← hmid, hGsucc, D.upperTailProb_succ, ← hrev_succ, Fin.rev_rev]; ring
    have hG2 : G t.succ.succ - G t.succ.castSucc =
        φBar i.castSucc * (D.upperTailProb t.succ.succ - D.upperTailProb t.succ.castSucc) := by
      rw [hGsucc, D.upperTailProb_succ, ← hrev_cast, Fin.rev_rev]; ring
    have hconc := D.discreteRevenueEnvelope_slope_anti
      (show t.castSucc.castSucc < t.succ.castSucc by
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega)
      (show t.succ.castSucc < t.succ.succ by
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega)
    rw [div_le_div_iff₀ hq2 hq1] at hconc
    rw [ht_mid] at hsStar_eq
    have h1 : (D.discreteRevenueEnvelope t.succ.succ - D.discreteRevenueEnvelope t.succ.castSucc) ≥
        G t.succ.succ - G t.succ.castSucc := by linarith
    have h2 : (D.discreteRevenueEnvelope t.succ.castSucc -
          D.discreteRevenueEnvelope t.castSucc.castSucc) <
        G t.succ.castSucc - G t.castSucc.castSucc := by linarith
    rw [hG2, hpool] at h1
    rw [hG1] at h2
    nlinarith
  ext k
  have h1 := hG_eq_Env (Fin.rev k).succ
  have h2 := hG_eq_Env (Fin.rev k).castSucc
  have hstep := hGsucc (Fin.rev k)
  rw [Fin.rev_rev] at hstep
  rw [DiscretePrior.ironedVirtualValue, ← h1, ← h2, hstep]
  have hpos : D.prob k ≠ 0 := (D.prob_pos k).ne'
  field_simp
  ring

/-- **Unconditional discrete Myerson optimal auction theorem** ([Myerson1981];
[HartlineKarlin2007], Exercise 13.3, p. 360).

Given independent finite-support priors `D : ∀ i, DiscretePrior (m i)`, if
`x : (∀ i, Fin (m i + 1)) → ι → ℝ` maximizes discrete ironed virtual welfare
`∑ᵢ (D i).ironedVirtualValue (k i) * y i` over `X` at every grid profile `k` and is constant across
every pooled adjacent step of `(D i).ironedVirtualValue`, then pairing `x` with coordinatewise
discrete envelope payments achieves at least the expected revenue of every discrete DSIC, IR
feasible mechanism `(x', p')`. -/
theorem expectedDiscreteSumPayment_le_ironed {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} (D : ∀ i, DiscretePrior (m i)) {X : Set (ι → ℝ)}
    {x : (∀ i, Fin (m i + 1)) → ι → ℝ}
    (hx_max : ∀ k, x k ∈ X ∧
      ∀ y ∈ X, ∑ i, (D i).ironedVirtualValue (k i) * y i ≤
        ∑ i, (D i).ironedVirtualValue (k i) * x k i)
    (hx_pool : ∀ i k (r : Fin (m i)),
      (D i).ironedVirtualValue r.castSucc = (D i).ironedVirtualValue r.succ →
        x (Function.update k i r.castSucc) i = x (Function.update k i r.succ) i)
    {x' p' : (∀ i, Fin (m i + 1)) → ι → ℝ} (hx'_mem : ∀ k, x' k ∈ X)
    (hdsic : ∀ i k, (D i).IsDiscreteDSIC (fun r => x' (Function.update k i r) i)
      (fun r => p' (Function.update k i r) i))
    (hir : ∀ i k, (D i).IsDiscreteIR (fun r => x' (Function.update k i r) i)
      (fun r => p' (Function.update k i r) i)) :
    (∑ k : ∀ i, Fin (m i + 1), (∏ j, (D j).prob (k j)) * ∑ i, p' k i) ≤
      ∑ k : ∀ i, Fin (m i + 1), (∏ j, (D j).prob (k j)) *
        ∑ i, (D i).envelopePayment (fun r => x (Function.update k i r) i) (k i) := by
  have hφ : ∀ i, IsDiscreteIronedVirtualValue (D i) (D i).ironedVirtualValue :=
    fun i => (D i).isDiscreteIronedVirtualValue_ironedVirtualValue
  have hsum_coord : ∀ (i : ι) (G : (∀ j, Fin (m j + 1)) → Fin (m i + 1) → ℝ),
      (∑ k : ∀ j, Fin (m j + 1), (∏ j, (D j).prob (k j)) * G k (k i)) =
        ∑ k : ∀ j, Fin (m j + 1), (∏ j, (D j).prob (k j)) *
          ∑ r : Fin (m i + 1), (D i).prob r * G (Function.update k i r) r := by
    intro i G
    have hinv : Function.Involutive fun x : (∀ j, Fin (m j + 1)) × Fin (m i + 1) =>
        (Function.update x.1 i x.2, x.1 i) := fun x => by simp
    calc ∑ k : ∀ j, Fin (m j + 1), (∏ j, (D j).prob (k j)) * G k (k i)
        = ∑ x : (∀ j, Fin (m j + 1)) × Fin (m i + 1),
            (∏ j, (D j).prob (x.1 j)) * (D i).prob x.2 * G x.1 (x.1 i) := by
          simp only [Fintype.sum_prod_type, ← Finset.sum_mul, ← Finset.mul_sum, (D i).sum_prob,
            mul_one]
      _ = ∑ x : (∀ j, Fin (m j + 1)) × Fin (m i + 1),
            (∏ j, (D j).prob (x.1 j)) *
              ((D i).prob x.2 * G (Function.update x.1 i x.2) x.2) := by
          refine (Fintype.sum_equiv (Function.Involutive.toPerm _ hinv) _ _ fun x => ?_).symm
          simp only [Function.Involutive.coe_toPerm, Function.update_self,
            Finset.prod_apply_update_of_mem (Finset.mem_univ i) (fun j a => (D j).prob a)]
          rw [← Finset.mul_prod_erase _ (fun j => (D j).prob (x.1 j)) (Finset.mem_univ i)]
          ring
      _ = _ := by simp only [Fintype.sum_prod_type, Finset.mul_sum]
  have hLHS_le : (∑ k : ∀ j, Fin (m j + 1), (∏ j, (D j).prob (k j)) * ∑ i, p' k i) ≤
      ∑ k : ∀ j, Fin (m j + 1), (∏ j, (D j).prob (k j)) *
        ∑ i, (D i).ironedVirtualValue (k i) * x' k i := by
    simp_rw [Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hsum_coord i (fun k _ => p' k i),
      hsum_coord i (fun k r => (D i).ironedVirtualValue r * x' k i)]
    refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_
      (Finset.prod_nonneg fun j _ => ((D j).prob_pos (k j)).le)
    simp_rw [← mul_assoc]
    exact ((D i).expectedPayment_le_expectedVirtualSurplus (hdsic i k) (hir i k)).trans
      ((hφ i).sum_virtualValue_mul_le ((hdsic i k).monotone (D i)))
  have hRHS_eq : (∑ k : ∀ j, Fin (m j + 1), (∏ j, (D j).prob (k j)) *
        ∑ i, (D i).envelopePayment (fun r => x (Function.update k i r) i) (k i)) =
      ∑ k : ∀ j, Fin (m j + 1), (∏ j, (D j).prob (k j)) *
        ∑ i, (D i).ironedVirtualValue (k i) * x k i := by
    simp_rw [Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsum_coord i (fun k r => (D i).envelopePayment (fun s => x (Function.update k i s) i) r),
      hsum_coord i (fun k r => (D i).ironedVirtualValue r * x k i)]
    simp only [Function.update_idem]
    refine Finset.sum_congr rfl fun k _ => congrArg ((∏ j, (D j).prob (k j)) * ·) ?_
    simp_rw [← mul_assoc]
    exact ((D i).expectedEnvelopePayment_eq_expectedVirtualSurplus _).trans
      ((hφ i).sum_virtualValue_mul_eq (hx_pool i k))
  rw [hRHS_eq]
  exact hLHS_le.trans (Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left ((hx_max k).2 _ (hx'_mem k))
      (Finset.prod_nonneg fun j _ => ((D j).prob_pos (k j)).le))

end DiscreteIroning

/-! ### 4. Interim IR, Bayes–Nash / BIC ironing bound, and unconditional irregular auctions -/

section UnconditionalBIC

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : ι → Measure ℝ}
  [∀ i, IsProbabilityMeasure (μ i)] {f : ι → ℝ → NNReal} {h : ι → ℝ}

/-- **Interim individual rationality** of a mechanism `M` under strategy profile `β` and independent
priors `μ` on `[0, hᵢ]` ([Myerson1981]; [Hartline2021], §2.4): every bidder `i` and every type
`v ∈ [0, hᵢ]` obtains nonnegative expected utility `v · x̃ᵢ(βᵢ(v)) − p̃ᵢ(βᵢ(v)) ≥ 0`. -/
@[expose] def Mechanism.IsInterimIR (M : Mechanism ι) (μ : ι → Measure ℝ) (h : ι → ℝ)
    (β : ι → ℝ → ℝ) : Prop :=
  ∀ i, ∀ v ∈ Icc 0 (h i),
    0 ≤ v * M.interimAllocation μ β i (β i v) - M.interimPayment μ β i (β i v)

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem Mechanism.IsInterimIR.interimPayment_zero_nonpos {M : Mechanism ι} {β : ι → ℝ → ℝ}
    (hIR : M.IsInterimIR μ h β) {i : ι} (hh : 0 ≤ h i) :
    M.interimPayment μ β i (β i 0) ≤ 0 := by
  have h0 := hIR i 0 ⟨le_rfl, hh⟩
  linarith

/-- Ex-post individual rationality implies interim individual rationality under truthful bidding
(`β = fun _ v => v`) whenever the interim allocation and payment integrands are integrable. -/
theorem Mechanism.IsIR.isInterimIR_id {M : Mechanism ι} (hIR : M.IsIR)
    (hμ : ∀ i, ∀ᵐ v ∂μ i, 0 ≤ v)
    (hx : ∀ i, ∀ v ∈ Icc 0 (h i),
      Integrable (fun w => M.allocation (Function.update w i v) i) (Measure.pi μ))
    (hp : ∀ i, ∀ v ∈ Icc 0 (h i),
      Integrable (fun w => M.payment (Function.update w i v) i) (Measure.pi μ)) :
    M.IsInterimIR μ h (fun _ v => v) := by
  have hae : ∀ᵐ w ∂Measure.pi μ, 0 ≤ w :=
    ae_all_iff.mpr fun j => (Measure.quasiMeasurePreserving_eval μ j).ae (hμ j)
  intro i v hv
  simp only [Mechanism.interimAllocation, Mechanism.interimPayment]
  rw [← integral_const_mul, ← integral_sub ((hx i v hv).const_mul v) (hp i v hv)]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hae] with w hw
  have hupd := hIR i (Function.update w i v) (update_nonneg hw i hv.1)
  simp only [Mechanism.utility, Function.update_self] at hupd
  exact hupd

omit [Fintype ι] in
private theorem measurable_update_const (i : ι) (z : ℝ) :
    Measurable fun w : ι → ℝ => Function.update w i z :=
  Measurable.of_eval fun j => by
    by_cases hji : j = i
    · subst hji; simpa only [Function.update_self] using measurable_const
    · simpa only [Function.update_of_ne hji] using measurable_pi_apply j

private theorem myerson_integrable_update (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i))
    {x : (ι → ℝ) → ι → ℝ} (hmono : IsMonotone x)
    (hxm : ∀ i, Measurable fun v => x v i) (hx01 : ∀ v, 0 ≤ v → ∀ i, 0 ≤ x v i ∧ x v i ≤ 1)
    (i : ι) {z : ℝ} (hz : 0 ≤ z) :
    Integrable (fun w => x (Function.update w i z) i) (Measure.pi μ) ∧
      Integrable (fun w => myersonPayment x (Function.update w i z) i) (Measure.pi μ) := by
  have hae : ∀ᵐ w ∂Measure.pi μ, 0 ≤ w := ae_nonneg hμ
  refine ⟨Integrable.of_bound
      ((hxm i).comp (measurable_update_const i z)).aestronglyMeasurable 1 ?_,
    Integrable.of_bound
      ((measurable_myersonPayment i (hxm i)).comp
        (measurable_update_const i z)).aestronglyMeasurable z ?_⟩
  · filter_upwards [hae] with w hw
    have h01 := hx01 _ (update_nonneg hw i hz) i
    change ‖x (Function.update w i z) i‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg h01.1]
    exact h01.2
  · filter_upwards [hae] with w hw
    have hwz : 0 ≤ Function.update w i z := update_nonneg hw i hz
    have hnn : 0 ≤ myersonPayment x (Function.update w i z) i := myersonPayment_nonneg hmono hwz i
    have hle : myersonPayment x (Function.update w i z) i ≤ z := by
      have h1 := myersonPayment_le hmono hwz i (hx01 _ (update_nonneg hwz i le_rfl) i).1
      have h01 := hx01 _ hwz i
      simp only [Function.update_self] at h1
      exact h1.trans (mul_le_of_le_one_right hz h01.2)
    change ‖myersonPayment x (Function.update w i z) i‖ ≤ z
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact hle

/-- For any measurable, bounded, monotone allocation rule `x` with `0 ≤ x ≤ 1`, Myerson's mechanism
`myerson x` is Bayesian incentive-compatible (`IsBayesNash μ h (fun _ v => v)`). -/
theorem myerson_isBayesNash_id (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i))
    {x : (ι → ℝ) → ι → ℝ} (hmono : IsMonotone x)
    (hxm : ∀ i, Measurable fun v => x v i) (hx01 : ∀ v, 0 ≤ v → ∀ i, 0 ≤ x v i ∧ x v i ≤ 1) :
    (myerson x).IsBayesNash μ h (fun _ v => v) :=
  (myerson_isDSIC hmono).isBayesNash_id (fun i => (hμ i).ae_mem.mono fun _ hv => hv.1)
    (fun i _ hz => (myerson_integrable_update hμ hmono hxm hx01 i hz).1)
    (fun i _ hz => (myerson_integrable_update hμ hmono hxm hx01 i hz).2)

/-- For any measurable, bounded, monotone allocation rule `x` with `0 ≤ x ≤ 1`, Myerson's mechanism
`myerson x` is interim individually rational under truthful bidding. -/
theorem myerson_isInterimIR_id (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i))
    {x : (ι → ℝ) → ι → ℝ} (hmono : IsMonotone x)
    (hxm : ∀ i, Measurable fun v => x v i) (hx01 : ∀ v, 0 ≤ v → ∀ i, 0 ≤ x v i ∧ x v i ≤ 1) :
    (myerson x).IsInterimIR μ h (fun _ v => v) :=
  (myerson_isIR fun b hb i => (hx01 b hb i).1).isInterimIR_id
    (fun i => (hμ i).ae_mem.mono fun _ hv => hv.1)
    (fun i _ hv => (myerson_integrable_update hμ hmono hxm hx01 i hv.1).1)
    (fun i _ hv => (myerson_integrable_update hμ hmono hxm hx01 i hv.1).2)

private theorem integrable_ironed_mul_comp (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i))
    {M : Mechanism ι} {β : ι → ℝ → ℝ} (hM : M.IsBayesNash μ h β) (i : ι)
    (hx : Measurable fun v : ι → ℝ => M.allocation (fun j => β j (v j)) i) {B : ℝ}
    (hB : ∀ b, 0 ≤ b → |M.allocation b i| ≤ B) :
    Integrable (fun v => ironedVirtualValue (μ i) (h i) (v i) *
      M.allocation (fun j => β j (v j)) i) (Measure.pi μ) := by
  have hφi :=
    (hμ i).isIronedVirtualValue_ironedVirtualValue (FirstPrice.hasValueDensity_h_pos (hμ i))
  have hcomp : Integrable (fun v : ι → ℝ => ironedVirtualValue (μ i) (h i) (v i)) (Measure.pi μ) :=
    integrable_comp_eval hφi.integrable
  refine Integrable.mono' (hcomp.norm.mul_const B)
    ((hφi.measurable.comp (measurable_pi_apply i)).mul hx).aestronglyMeasurable ?_
  filter_upwards [ae_mem_box hμ] with v hv
  rw [norm_mul, Real.norm_eq_abs (M.allocation _ _)]
  exact mul_le_mul_of_nonneg_left (hB _ fun j => hM.nonneg (hv j)) (norm_nonneg _)

/-- **Expected revenue of any Bayes–Nash equilibrium (in particular any BIC direct mechanism) with
interim IR is at most its expected ironed virtual welfare** ([Myerson1981]). -/
theorem Mechanism.IsBayesNash.integral_sum_payment_le_ironed {M : Mechanism ι} {β : ι → ℝ → ℝ}
    (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i)) (hM : M.IsBayesNash μ h β)
    (hIR : M.IsInterimIR μ h β)
    (hp : ∀ i, Integrable (fun v => M.payment (fun j => β j (v j)) i) (Measure.pi μ))
    (hx : ∀ i, Measurable fun v : ι → ℝ => M.allocation (fun j => β j (v j)) i) {B : ℝ}
    (hB : ∀ b, 0 ≤ b → ∀ i, |M.allocation b i| ≤ B) :
    ∫ v, ∑ i, M.payment (fun j => β j (v j)) i ∂Measure.pi μ ≤
      ∫ v, ∑ i, ironedVirtualValue (μ i) (h i) (v i) * M.allocation (fun j => β j (v j)) i
        ∂Measure.pi μ := by
  rw [integral_finsetSum _ fun i _ => hp i,
    integral_finsetSum _ fun i _ => integrable_ironed_mul_comp hμ hM i (hx i) fun b hb => hB b hb i]
  refine Finset.sum_le_sum fun i _ => ?_
  have hhi : 0 < h i := (FirstPrice.hasValueDensity_h_pos (hμ i))
  have hφi := (hμ i).isIronedVirtualValue_ironedVirtualValue hhi
  have hpay := hM.integral_payment_eq_integral_interimAllocation hμ i (hp i) fun b hb => hB b hb i
  have hp0 : M.interimPayment μ β i (β i 0) ≤ 0 := hIR.interimPayment_zero_nonpos hhi.le
  set g : ℝ → ℝ := fun z => M.interimAllocation μ β i (β i (projIcc 0 (h i) hhi.le z))
  have hg_mono : Monotone g := fun a b hab =>
    hM.monotoneOn i (Subtype.prop _) (Subtype.prop _)
      (Subtype.coe_le_coe.2 (monotone_projIcc hhi.le hab))
  have hg_ae : ∀ᵐ z ∂μ i, M.interimAllocation μ β i (β i z) = g z :=
    (hμ i).ae_mem.mono fun z hz => by simp only [g, projIcc_of_mem hhi.le hz]
  have hiron := hφi.integral_virtualValue_mul_le (hμ i) hg_mono.measurable (hg_mono.monotoneOn _)
  have hL : ∫ z, virtualValue (μ i) (f i) z * M.interimAllocation μ β i (β i z) ∂μ i =
      ∫ z, virtualValue (μ i) (f i) z * g z ∂μ i :=
    integral_congr_ae (hg_ae.mono fun z hz => by dsimp only; rw [hz])
  have hR : ∫ z, ironedVirtualValue (μ i) (h i) z * g z ∂μ i =
      ∫ v, ironedVirtualValue (μ i) (h i) (v i) * M.allocation (fun j => β j (v j)) i
        ∂Measure.pi μ := by
    have h1 : ∫ z, ironedVirtualValue (μ i) (h i) z * g z ∂μ i =
        ∫ z, ironedVirtualValue (μ i) (h i) z * M.interimAllocation μ β i (β i z) ∂μ i :=
      integral_congr_ae (hg_ae.mono fun z hz => by dsimp only; rw [hz])
    rw [h1, ← integral_integral_update_swap μ
      (integrable_ironed_mul_comp hμ hM i (hx i) fun b hb => hB b hb i) i]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have hupd : ∀ w : ι → ℝ,
        (fun j => β j (Function.update w i z j)) =
          Function.update (fun j => β j (w j)) i (β i z) :=
      fun w => funext fun j => Function.apply_update β w i z j
    simp only [Function.update_self, hupd, Mechanism.interimAllocation, integral_const_mul]
  linarith

/-- **Unconditional Myerson (1981) optimal irregular auction theorem over all Bayes–Nash equilibria
and BIC mechanisms** ([Myerson1981]; [HartlineKarlin2007], §13.2.2, p. 337).

For independent (possibly irregular and asymmetric) valuation distributions `(μᵢ, fᵢ, hᵢ)` and
feasible set `X ⊆ [0, 1]^ι`, if `x` is a monotone, measurable, pooling-invariant allocation rule
maximizing constructed ironed virtual welfare `∑ᵢ ironedVirtualValue (μ i) (h i) (v i) * y i` over
`X` at every strictly positive profile `v`, then `myerson x` (which is DSIC, IR, BIC, and interim
IR) achieves at least the expected revenue of **every** Bayes–Nash equilibrium `(M, β)` (in
particular every BIC direct mechanism `β = fun _ v => v`) satisfying interim IR with allocations
in `X`. -/
theorem Mechanism.IsBayesNash.integral_sum_payment_le_ironed_myerson
    (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i))
    {X : Set (ι → ℝ)} (hX : ∀ y ∈ X, ∀ i, 0 ≤ y i ∧ y i ≤ 1) {x : (ι → ℝ) → ι → ℝ}
    (hx_max : ∀ v, (∀ i, 0 < v i) → x v ∈ X ∧
      ∀ y ∈ X, ∑ i, ironedVirtualValue (μ i) (h i) (v i) * y i ≤
        ∑ i, ironedVirtualValue (μ i) (h i) (v i) * x v i)
    (hmono : IsMonotone x) (hxm : ∀ i, Measurable fun v => x v i)
    (hx_mem : ∀ v, 0 ≤ v → x v ∈ X)
    (hpool : ∀ i v, 0 ≤ v → ∀ z₁ ∈ Ioc 0 (h i), ∀ z₂ ∈ Ioc 0 (h i),
      ironedVirtualValue (μ i) (h i) z₁ = ironedVirtualValue (μ i) (h i) z₂ →
        x (Function.update v i z₁) i = x (Function.update v i z₂) i)
    {M : Mechanism ι} {β : ι → ℝ → ℝ} (hM : M.IsBayesNash μ h β) (hIR : M.IsInterimIR μ h β)
    (hMX : ∀ b, 0 ≤ b → M.allocation b ∈ X)
    (hp : ∀ i, Integrable (fun v => M.payment (fun j => β j (v j)) i) (Measure.pi μ))
    (hMm : ∀ i, Measurable fun v : ι → ℝ => M.allocation (fun j => β j (v j)) i) :
    ∫ v, ∑ i, M.payment (fun j => β j (v j)) i ∂Measure.pi μ ≤
      ∫ v, ∑ i, (myerson x).payment v i ∂Measure.pi μ := by
  have hφ : ∀ i, IsIronedVirtualValue (μ i) (f i) (h i) (ironedVirtualValue (μ i) (h i)) :=
    fun i =>
      (hμ i).isIronedVirtualValue_ironedVirtualValue (FirstPrice.hasValueDensity_h_pos (hμ i))
  have hbound : ∀ y ∈ X, ∀ i, |y i| ≤ 1 := fun y hy i => by
    rw [abs_of_nonneg (hX y hy i).1]; exact (hX y hy i).2
  have hMB : ∀ b, 0 ≤ b → ∀ i, |M.allocation b i| ≤ 1 := fun b hb => hbound _ (hMX b hb)
  have hxB : ∀ v, 0 ≤ v → ∀ i, |x v i| ≤ 1 := fun v hv => hbound _ (hx_mem v hv)
  refine (hM.integral_sum_payment_le_ironed hμ hIR hp hMm hMB).trans ?_
  change _ ≤ ∫ v, ∑ i, myersonPayment x v i ∂Measure.pi μ
  rw [integral_sum_myersonPayment_eq_ironed hμ hφ hmono hxm hxB hpool]
  refine integral_mono_ae
    (integrable_finsetSum _ fun i _ =>
      integrable_ironed_mul_comp hμ hM i (hMm i) fun b hb => hMB b hb i)
    (integrable_finsetSum _ fun i _ =>
      integrable_ironed_mul hμ hφ i (hxm i) fun v hv => hxB v hv i) ?_
  have hae_pos : ∀ᵐ v ∂Measure.pi μ, ∀ i, 0 < v i :=
    ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval μ i).ae (hμ i).ae_pos
  filter_upwards [ae_mem_box hμ, hae_pos] with v hv hvpos
  exact (hx_max v hvpos).2 _ (hMX _ fun j => hM.nonneg (hv j))

/-- **Unconditional Myerson (1981) optimal irregular auction theorem over DSIC, IR mechanisms**
([Myerson1981]; [HartlineKarlin2007], §13.2.2, p. 337), superseding the conditional
`integral_sum_payment_le_ironed_myerson_of_isIronedVirtualValue`. -/
theorem integral_sum_payment_le_ironed_myerson
    (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i))
    {X : Set (ι → ℝ)} (hX : ∀ y ∈ X, ∀ i, 0 ≤ y i ∧ y i ≤ 1) {x : (ι → ℝ) → ι → ℝ}
    (hx_max : ∀ v, (∀ i, 0 < v i) → x v ∈ X ∧
      ∀ y ∈ X, ∑ i, ironedVirtualValue (μ i) (h i) (v i) * y i ≤
        ∑ i, ironedVirtualValue (μ i) (h i) (v i) * x v i)
    (hmono : IsMonotone x) (hxm : ∀ i, Measurable fun v => x v i)
    (hx_mem : ∀ v, 0 ≤ v → x v ∈ X)
    (hpool : ∀ i v, 0 ≤ v → ∀ z₁ ∈ Ioc 0 (h i), ∀ z₂ ∈ Ioc 0 (h i),
      ironedVirtualValue (μ i) (h i) z₁ = ironedVirtualValue (μ i) (h i) z₂ →
        x (Function.update v i z₁) i = x (Function.update v i z₂) i)
    {M : Mechanism ι} (hM : M.IsDSIC) (hIR : M.IsIR)
    (hMX : ∀ v, 0 ≤ v → M.allocation v ∈ X) (hMm : ∀ i, Measurable fun v => M.allocation v i) :
    ∫ v, ∑ i, M.payment v i ∂Measure.pi μ ≤ ∫ v, ∑ i, (myerson x).payment v i ∂Measure.pi μ := by
  have hφ : ∀ i, IsIronedVirtualValue (μ i) (f i) (h i) (ironedVirtualValue (μ i) (h i)) :=
    fun i =>
      (hμ i).isIronedVirtualValue_ironedVirtualValue (FirstPrice.hasValueDensity_h_pos (hμ i))
  have hbound : ∀ y ∈ X, ∀ i, |y i| ≤ 1 := fun y hy i => by
    rw [abs_of_nonneg (hX y hy i).1]; exact (hX y hy i).2
  have hMB : ∀ v, 0 ≤ v → ∀ i, |M.allocation v i| ≤ 1 := fun v hv => hbound _ (hMX v hv)
  have hxB : ∀ v, 0 ≤ v → ∀ i, |x v i| ≤ 1 := fun v hv => hbound _ (hx_mem v hv)
  refine (hM.integral_sum_payment_le_ironed hIR hμ hφ hMm hMB).trans ?_
  change _ ≤ ∫ v, ∑ i, myersonPayment x v i ∂Measure.pi μ
  rw [integral_sum_myersonPayment_eq_ironed hμ hφ hmono hxm hxB hpool]
  refine integral_mono_ae
    (integrable_finsetSum _ fun i _ => integrable_ironed_mul hμ hφ i (hMm i) fun v hv => hMB v hv i)
    (integrable_finsetSum _ fun i _ => integrable_ironed_mul hμ hφ i (hxm i) fun v hv => hxB v hv i)
    ?_
  have hae_pos : ∀ᵐ v ∂Measure.pi μ, ∀ i, 0 < v i :=
    ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval μ i).ae (hμ i).ae_pos
  filter_upwards [ae_nonneg hμ, hae_pos] with v hv hvpos
  exact (hx_max v hvpos).2 _ (hMX v hv)

/-! ### Unconditional single-item and seller-reserve irregular + BIC optimal auctions -/

open Classical in
/-- Clamps a shifted ironed virtual valuation `φ v - t` at positive bids (`0 < v ∧ t ≤ φ v`) and
maps zero bids and sub-threshold bids to `-1`. This turns any `MonotoneOn φ (Ioi 0)` into a
function monotone on all of `[0, ∞)`, avoiding boundary artifacts when `φ(v) → -∞` as `v → 0⁺`. -/
@[expose] noncomputable def clampPosThreshold (φ : ℝ → ℝ) (t v : ℝ) : ℝ :=
  if 0 < v ∧ t ≤ φ v then φ v - t else -1

theorem monotoneOn_clampPosThreshold {φ : ℝ → ℝ} (hφ : MonotoneOn φ (Ioi 0)) (t : ℝ) :
    MonotoneOn (clampPosThreshold φ t) (Ici 0) := by
  intro a _ b _ hab
  unfold clampPosThreshold
  split_ifs with h1 h2 h2
  · exact sub_le_sub_right (hφ h1.1 h2.1 hab) t
  · exfalso
    have hb0 : 0 < b := h1.1.trans_le hab
    exact h2 ⟨hb0, h1.2.trans (hφ h1.1 hb0 hab)⟩
  · linarith [h2.2]
  · exact le_rfl

theorem measurable_clampPosThreshold {φ : ℝ → ℝ} (hφ : Measurable φ) (t : ℝ) :
    Measurable (clampPosThreshold φ t) := by
  unfold clampPosThreshold
  exact Measurable.ite
    (measurableSet_Ioi.inter (measurableSet_le measurable_const hφ))
    (hφ.sub measurable_const) measurable_const

end UnconditionalBIC

namespace Vickrey

section UnconditionalSingleItem

variable {ι : Type*} [LinearOrder ι] {μ : ι → Measure ℝ}
  [∀ i, IsProbabilityMeasure (μ i)] {f : ι → ℝ → NNReal} {h : ι → ℝ}

/-- **Unconditional single-item ironed allocation rule with seller reservation value `v₀`**
([Myerson1981]; [HartlineKarlin2007], §13.2.2 & Exercise 13.1, pp. 337, 360): awards the item to
the highest positive-bid bidder whose constructed ironed virtual valuation meets `v₀` (breaking
ties by bidder index). -/
@[expose] noncomputable def ironedSellerReserveAllocation (μ : ι → Measure ℝ) (h : ι → ℝ)
    (v₀ : ℝ) : (ι → ℝ) → ι → ℝ :=
  ironedAllocation fun i => clampPosThreshold (ironedVirtualValue (μ i) (h i)) v₀

/-- **Unconditional single-item ironed optimal allocation rule** (`v₀ = 0`). -/
noncomputable abbrev ironedOptimalAllocation (μ : ι → Measure ℝ) (h : ι → ℝ) :
    (ι → ℝ) → ι → ℝ :=
  ironedSellerReserveAllocation μ h 0

theorem ironedSellerReserveAllocation_mem_singleItemFeasible [Fintype ι] (μ : ι → Measure ℝ)
    (h : ι → ℝ) (v₀ : ℝ) (b : ι → ℝ) :
    ironedSellerReserveAllocation μ h v₀ b ∈ singleItemFeasible :=
  ironedAllocation_mem_singleItemFeasible _ b

theorem isMonotone_ironedSellerReserveAllocation [Finite ι]
    (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i)) (v₀ : ℝ) :
    IsMonotone (ironedSellerReserveAllocation μ h v₀) :=
  Vickrey.isMonotone_ironedAllocation fun i =>
    monotoneOn_clampPosThreshold
      ((hμ i).monotoneOn_ironedVirtualValue_Ioi (FirstPrice.hasValueDensity_h_pos (hμ i))) v₀

theorem measurable_ironedSellerReserveAllocation [Countable ι]
    (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i)) (v₀ : ℝ) (i : ι) :
    Measurable fun b => ironedSellerReserveAllocation μ h v₀ b i :=
  measurable_ironedAllocation (fun j => measurable_clampPosThreshold
    ((hμ j).isIronedVirtualValue_ironedVirtualValue
      (FirstPrice.hasValueDensity_h_pos (hμ j))).measurable
    v₀) i

theorem myerson_ironedSellerReserve_isDSIC [Finite ι]
    (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i)) (v₀ : ℝ) :
    (myerson (ironedSellerReserveAllocation μ h v₀)).IsDSIC :=
  myerson_isDSIC (isMonotone_ironedSellerReserveAllocation hμ v₀)

theorem myerson_ironedSellerReserve_isIR [Finite ι] (μ : ι → Measure ℝ) (h : ι → ℝ) (v₀ : ℝ) :
    (myerson (ironedSellerReserveAllocation μ h v₀)).IsIR := by
  cases nonempty_fintype ι
  exact myerson_isIR fun b _ i => by
    rcases (ironedSellerReserveAllocation_mem_singleItemFeasible μ h v₀ b).1 i with h0 | h1 <;>
      [rw [h0]; rw [h1]] <;> norm_num

theorem myerson_ironedSellerReserve_isNormalized (μ : ι → Measure ℝ) (h : ι → ℝ) (v₀ : ℝ) :
    (myerson (ironedSellerReserveAllocation μ h v₀)).IsNormalized :=
  myerson_isNormalized _

theorem myerson_ironedSellerReserve_isBayesNash_id [Fintype ι]
    (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i)) (v₀ : ℝ) :
    (myerson (ironedSellerReserveAllocation μ h v₀)).IsBayesNash μ h (fun _ v => v) :=
  myerson_isBayesNash_id hμ (isMonotone_ironedSellerReserveAllocation hμ v₀)
    (measurable_ironedSellerReserveAllocation hμ v₀)
    fun b _ i => by
      rcases (ironedSellerReserveAllocation_mem_singleItemFeasible μ h v₀ b).1 i with h0 | h1 <;>
        [rw [h0]; rw [h1]] <;> norm_num

theorem myerson_ironedSellerReserve_isInterimIR_id [Fintype ι]
    (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i)) (v₀ : ℝ) :
    (myerson (ironedSellerReserveAllocation μ h v₀)).IsInterimIR μ h (fun _ v => v) :=
  myerson_isInterimIR_id hμ (isMonotone_ironedSellerReserveAllocation hμ v₀)
    (measurable_ironedSellerReserveAllocation hμ v₀)
    fun b _ i => by
      rcases (ironedSellerReserveAllocation_mem_singleItemFeasible μ h v₀ b).1 i with h0 | h1 <;>
        [rw [h0]; rw [h1]] <;> norm_num

private theorem clampPosThreshold_max_singleItem [Fintype ι] {φ : ι → ℝ → ℝ} (t : ℝ) {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) {y : ι → ℝ} (hy : y ∈ singleItemSimplex) :
    ∑ i, (φ i (v i) - t) * y i ≤
      ∑ i, (φ i (v i) - t) *
        ironedAllocation (fun j => clampPosThreshold (φ j) t) v i := by
  classical
  set w : ι → ℝ := fun i => clampPosThreshold (φ i) t (v i)
  set y' : ι → ℝ := fun i => if t ≤ φ i (v i) then y i else 0
  have hy'_mem : y' ∈ singleItemSimplex := by
    refine ⟨fun i => ?_, ?_⟩
    · dsimp only [y']; split_ifs
      · exact hy.1 i
      · exact le_rfl
    · refine (Finset.sum_le_sum fun i _ => ?_).trans hy.2
      dsimp only [y']; split_ifs
      · exact le_rfl
      · exact hy.1 i
  have h1 : ∑ i, (φ i (v i) - t) * y i ≤ ∑ i, w i * y' i := by
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hge : t ≤ φ i (v i)
    · have hw : w i = φ i (v i) - t := by simp only [w, clampPosThreshold, hv i, hge, and_self,
        ↓reduceIte]
      have hy' : y' i = y i := by simp only [y', hge, ↓reduceIte]
      rw [hw, hy']
    · have hy' : y' i = 0 := by simp only [y', hge, ↓reduceIte]
      rw [hy', mul_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hy.1 i)
  have hRHS : ∑ i, w i * virtualWinnerAllocation w i =
      ∑ i, (φ i (v i) - t) * virtualWinnerAllocation w i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold virtualWinnerAllocation
    split_ifs with hwin
    · have hge : t ≤ φ i (v i) := by
        by_contra hlt
        have hw : w i = -1 := by simp [w, clampPosThreshold, hv i, hlt]
        linarith [hwin.2]
      have hw : w i = φ i (v i) - t := by simp [w, clampPosThreshold, hv i, hge]
      rw [hw]
    · simp
  exact h1.trans (((virtualWinnerAllocation_mem_and_max w).2 y' hy'_mem).trans_eq hRHS)

omit [LinearOrder ι] in
private theorem integrable_sellerCost_comp [Fintype ι] {v₀ : ℝ} (hv₀ : 0 ≤ v₀)
    {x : (ι → ℝ) → ι → ℝ} (hx : ∀ i, Measurable fun v => x v i)
    (hB : ∀ᵐ v ∂Measure.pi μ, ∀ i, |x v i| ≤ 1) :
    Integrable (fun v : ι → ℝ => v₀ * ∑ i, x v i) (Measure.pi μ) := by
  refine Integrable.of_bound
    (measurable_const.mul (Finset.measurable_sum _ fun i _ => hx i)).aestronglyMeasurable
    (v₀ * Fintype.card ι) ?_
  filter_upwards [hB] with v hv
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hv₀]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hv₀
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using
    Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hv i

private theorem integral_profit_myerson_ironedSellerReserve_eq [Fintype ι]
    (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i)) {v₀ : ℝ} (hv₀ : 0 ≤ v₀) :
    Integrable (fun v => (∑ i, ironedVirtualValue (μ i) (h i) (v i) *
        ironedSellerReserveAllocation μ h v₀ v i) -
      v₀ * ∑ i, ironedSellerReserveAllocation μ h v₀ v i) (Measure.pi μ) ∧
      ∫ v, ((∑ i, (myerson (ironedSellerReserveAllocation μ h v₀)).payment v i) -
          v₀ * ∑ i, ironedSellerReserveAllocation μ h v₀ v i) ∂Measure.pi μ =
        ∫ v, ((∑ i, ironedVirtualValue (μ i) (h i) (v i) *
            ironedSellerReserveAllocation μ h v₀ v i) -
          v₀ * ∑ i, ironedSellerReserveAllocation μ h v₀ v i) ∂Measure.pi μ := by
  have hφ : ∀ i, IsIronedVirtualValue (μ i) (f i) (h i) (ironedVirtualValue (μ i) (h i)) :=
    fun i =>
      (hμ i).isIronedVirtualValue_ironedVirtualValue (FirstPrice.hasValueDensity_h_pos (hμ i))
  have hB_I : ∀ v, 0 ≤ v → ∀ i, |ironedSellerReserveAllocation μ h v₀ v i| ≤ 1 := fun v _ i => by
    rcases (ironedSellerReserveAllocation_mem_singleItemFeasible μ h v₀ v).1 i with h0 | h1 <;>
      [simp [h0]; simp [h1]]
  have hIm := measurable_ironedSellerReserveAllocation hμ v₀
  have hc_I : Integrable (fun v => v₀ * ∑ i, ironedSellerReserveAllocation μ h v₀ v i)
      (Measure.pi μ) :=
    integrable_sellerCost_comp hv₀ hIm ((ae_nonneg hμ).mono fun v hv => hB_I v hv)
  have hint_pay_I : Integrable (fun v => ∑ i, myersonPayment
      (ironedSellerReserveAllocation μ h v₀) v i) (Measure.pi μ) :=
    integrable_finsetSum _ fun i _ => integrable_myersonPayment hμ i (hIm i) fun v hv => hB_I v hv i
  have hint_ir_I : Integrable (fun v => ∑ i, ironedVirtualValue (μ i) (h i) (v i) *
      ironedSellerReserveAllocation μ h v₀ v i) (Measure.pi μ) :=
    integrable_finsetSum _ fun i _ => integrable_ironed_mul hμ hφ i (hIm i) fun v hv => hB_I v hv i
  have hpool : ∀ i v, 0 ≤ v → ∀ z₁ ∈ Ioc 0 (h i), ∀ z₂ ∈ Ioc 0 (h i),
      ironedVirtualValue (μ i) (h i) z₁ = ironedVirtualValue (μ i) (h i) z₂ →
        ironedSellerReserveAllocation μ h v₀ (Function.update v i z₁) i =
          ironedSellerReserveAllocation μ h v₀ (Function.update v i z₂) i := by
    intro i v _ z₁ hz₁ z₂ hz₂ heq
    have hcl : clampPosThreshold (ironedVirtualValue (μ i) (h i)) v₀ z₁ =
        clampPosThreshold (ironedVirtualValue (μ i) (h i)) v₀ z₂ := by
      simp only [clampPosThreshold, hz₁.1, hz₂.1, heq]
    exact congrFun (ironedAllocation_eq_of_eq _ virtualWinnerAllocation v i hcl) i
  refine ⟨hint_ir_I.sub hc_I, ?_⟩
  change ∫ v, ((∑ i, myersonPayment (ironedSellerReserveAllocation μ h v₀) v i) - _)
    ∂Measure.pi μ = _
  rw [integral_sub hint_pay_I hc_I, integral_sub hint_ir_I hc_I,
    integral_sum_myersonPayment_eq_ironed hμ hφ (isMonotone_ironedSellerReserveAllocation hμ v₀)
      hIm hB_I hpool]

/-- **Unconditional single-item irregular optimal auction with seller reservation value `v₀ ≥ 0`
over pure-strategy Bayes–Nash equilibria and BIC mechanisms with randomized allocations**
([Myerson1981], §3 eq. (3.3); [HartlineKarlin2007], §13.1.2 p. 334 and Exercise 13.1 p. 360).

With NO caller-supplied ironed virtual valuations and NO regularity or symmetry assumptions, the
deterministic auction `myerson (Vickrey.ironedSellerReserveAllocation μ h v₀)` is DSIC, IR,
normalized, BIC, and interim IR, and achieves expected seller profit `E[∑ᵢ pᵢ − v₀ ∑ᵢ xᵢ]` at least
that of **every** pure-strategy Bayes–Nash equilibrium `(M, β)` (`β : ι → ℝ → ℝ` assigning one bid
to each type; in particular every BIC direct mechanism `β = fun _ v => v`) satisfying interim IR
where the competing mechanism `M` may randomize its allocation in the probability simplex
`Vickrey.singleItemSimplex` (`0 ≤ xᵢ`, `∑ᵢ xᵢ ≤ 1`), under measurable composed allocations
`v ↦ M.allocation (fun j => β j (v j)) i` and jointly integrable payments
`Integrable (fun v => M.payment (fun j => β j (v j)) i) (Measure.pi μ)`. -/
theorem IsBayesNash.integral_profit_le_ironed_sellerReserve [Fintype ι]
    (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i)) {v₀ : ℝ} (hv₀ : 0 ≤ v₀)
    {M : Mechanism ι} {β : ι → ℝ → ℝ} (hM : M.IsBayesNash μ h β) (hIR : M.IsInterimIR μ h β)
    (hMX : ∀ b, 0 ≤ b → M.allocation b ∈ singleItemSimplex)
    (hp : ∀ i, Integrable (fun v => M.payment (fun j => β j (v j)) i) (Measure.pi μ))
    (hMm : ∀ i, Measurable fun v : ι → ℝ => M.allocation (fun j => β j (v j)) i) :
    ∫ v, ((∑ i, M.payment (fun j => β j (v j)) i) -
        v₀ * ∑ i, M.allocation (fun j => β j (v j)) i) ∂Measure.pi μ ≤
      ∫ v, ((∑ i, (myerson (ironedSellerReserveAllocation μ h v₀)).payment v i) -
        v₀ * ∑ i, ironedSellerReserveAllocation μ h v₀ v i) ∂Measure.pi μ := by
  have hB_M : ∀ b, 0 ≤ b → ∀ i, |M.allocation b i| ≤ 1 :=
    fun b hb => abs_le_one_of_mem_singleItemSimplex (hMX b hb)
  have hc_M : Integrable (fun v => v₀ * ∑ i, M.allocation (fun j => β j (v j)) i) (Measure.pi μ) :=
    integrable_sellerCost_comp hv₀ hMm
      ((ae_mem_box hμ).mono fun v hv i => hB_M _ (fun j => hM.nonneg (hv j)) i)
  have hint_ir_M : Integrable (fun v => ∑ i, ironedVirtualValue (μ i) (h i) (v i) *
      M.allocation (fun j => β j (v j)) i) (Measure.pi μ) :=
    integrable_finsetSum _ fun i _ =>
      integrable_ironed_mul_comp hμ hM i (hMm i) fun b hb => hB_M b hb i
  obtain ⟨hint_RHS, hRHS_eq⟩ := integral_profit_myerson_ironedSellerReserve_eq hμ hv₀
  rw [hRHS_eq, integral_sub (integrable_finsetSum _ fun i _ => hp i) hc_M]
  have hLHS_le : (∫ v, ∑ i, M.payment (fun j => β j (v j)) i ∂Measure.pi μ) -
        ∫ v, v₀ * ∑ i, M.allocation (fun j => β j (v j)) i ∂Measure.pi μ ≤
      ∫ v, ((∑ i, ironedVirtualValue (μ i) (h i) (v i) *
          M.allocation (fun j => β j (v j)) i) -
        v₀ * ∑ i, M.allocation (fun j => β j (v j)) i) ∂Measure.pi μ := by
    rw [integral_sub hint_ir_M hc_M]
    exact sub_le_sub_right (hM.integral_sum_payment_le_ironed hμ hIR hp hMm hB_M) _
  refine hLHS_le.trans (integral_mono_ae (hint_ir_M.sub hc_M) hint_RHS ?_)
  have hae_pos : ∀ᵐ v ∂Measure.pi μ, ∀ i, 0 < v i :=
    ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval μ i).ae (hμ i).ae_pos
  filter_upwards [ae_mem_box hμ, hae_pos] with v hv hvpos
  rw [sum_mul_sub_const_mul_sum, sum_mul_sub_const_mul_sum]
  exact clampPosThreshold_max_singleItem (φ := fun i => ironedVirtualValue (μ i) (h i)) v₀ hvpos
    (hMX _ fun j => hM.nonneg (hv j))

/-- **Unconditional single-item irregular optimal auction with seller reservation value `v₀ ≥ 0`
over all (possibly randomized) DSIC, IR mechanisms in `Vickrey.singleItemSimplex`** ([Myerson1981];
[HartlineKarlin2007], §13.1.2 p. 334 and Exercise 13.1 p. 360), superseding
`Vickrey.integral_profit_le_ironed_sellerReserve_of_isIronedVirtualValue`. -/
theorem integral_profit_le_ironed_sellerReserve [Fintype ι]
    (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i))
    {v₀ : ℝ} (hv₀ : 0 ≤ v₀) {M : Mechanism ι} (hM : M.IsDSIC) (hIR : M.IsIR)
    (hMX : ∀ v, 0 ≤ v → M.allocation v ∈ singleItemSimplex)
    (hMm : ∀ i, Measurable fun v => M.allocation v i) :
    ∫ v, ((∑ i, M.payment v i) - v₀ * ∑ i, M.allocation v i) ∂Measure.pi μ ≤
      ∫ v, ((∑ i, (myerson (ironedSellerReserveAllocation μ h v₀)).payment v i) -
        v₀ * ∑ i, ironedSellerReserveAllocation μ h v₀ v i) ∂Measure.pi μ := by
  have hφ : ∀ i, IsIronedVirtualValue (μ i) (f i) (h i) (ironedVirtualValue (μ i) (h i)) :=
    fun i =>
      (hμ i).isIronedVirtualValue_ironedVirtualValue (FirstPrice.hasValueDensity_h_pos (hμ i))
  have hB_M : ∀ v, 0 ≤ v → ∀ i, |M.allocation v i| ≤ 1 :=
    fun v hv => abs_le_one_of_mem_singleItemSimplex (hMX v hv)
  have hc_M := integrable_sellerCost_comp hv₀ hMm ((ae_nonneg hμ).mono fun v hv => hB_M v hv)
  obtain ⟨hint_RHS, hRHS_eq⟩ := integral_profit_myerson_ironedSellerReserve_eq hμ hv₀
  rw [hRHS_eq]
  have hae_pos : ∀ᵐ v ∂Measure.pi μ, ∀ i, 0 < v i :=
    ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval μ i).ae (hμ i).ae_pos
  by_cases hp : Integrable (fun v => ∑ i, M.payment v i) (Measure.pi μ)
  · have hint_ir_M : Integrable (fun v => ∑ i, ironedVirtualValue (μ i) (h i) (v i) *
        M.allocation v i) (Measure.pi μ) :=
      integrable_finsetSum _ fun i _ =>
        integrable_ironed_mul hμ hφ i (hMm i) fun v hv => hB_M v hv i
    have hLHS_le : ∫ v, ((∑ i, M.payment v i) - v₀ * ∑ i, M.allocation v i) ∂Measure.pi μ ≤
        ∫ v, ((∑ i, ironedVirtualValue (μ i) (h i) (v i) * M.allocation v i) -
          v₀ * ∑ i, M.allocation v i) ∂Measure.pi μ := by
      rw [integral_sub hp hc_M, integral_sub hint_ir_M hc_M]
      exact sub_le_sub_right (hM.integral_sum_payment_le_ironed hIR hμ hφ hMm hB_M) _
    refine hLHS_le.trans (integral_mono_ae (hint_ir_M.sub hc_M) hint_RHS ?_)
    filter_upwards [ae_nonneg hμ, hae_pos] with v hv hvpos
    rw [sum_mul_sub_const_mul_sum, sum_mul_sub_const_mul_sum]
    exact clampPosThreshold_max_singleItem (φ := fun i => ironedVirtualValue (μ i) (h i)) v₀ hvpos
      (hMX v hv)
  · have hnot_int : ¬ Integrable (fun v => (∑ i, M.payment v i) - v₀ * ∑ i, M.allocation v i)
        (Measure.pi μ) :=
      fun hsub => hp ((hsub.add hc_M).congr (Eventually.of_forall fun _ => sub_add_cancel _ _))
    rw [integral_undef hnot_int]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hae_pos] with v hvpos
    rw [sum_mul_sub_const_mul_sum]
    have h0_mem : (0 : ι → ℝ) ∈ singleItemSimplex :=
      ⟨fun _ => le_rfl, by simp⟩
    have h0 := clampPosThreshold_max_singleItem (φ := fun i => ironedVirtualValue (μ i) (h i)) v₀
      hvpos h0_mem
    simpa only [ironedSellerReserveAllocation, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero] using h0

/-- **Unconditional Myerson (1981) optimal irregular single-item auction over pure-strategy
Bayes–Nash equilibria and BIC mechanisms with randomized allocations** ([Myerson1981], §3
eq. (3.3); [HartlineKarlin2007], §13.1.2 p. 334 and §13.2.2 p. 337).

The deterministic auction `myerson (Vickrey.ironedOptimalAllocation μ h)` achieves expected revenue
at least that of every pure-strategy Bayes–Nash equilibrium `(M, β)` (`β : ι → ℝ → ℝ` assigning one
bid to each type; in particular every BIC direct mechanism `β = fun _ v => v`) satisfying interim
IR where the competing mechanism `M` may randomize its allocation in `Vickrey.singleItemSimplex`
(`0 ≤ xᵢ`, `∑ᵢ xᵢ ≤ 1`), under measurable composed allocations
`v ↦ M.allocation (fun j => β j (v j)) i` and jointly integrable payments
`Integrable (fun v => M.payment (fun j => β j (v j)) i) (Measure.pi μ)`. -/
theorem IsBayesNash.integral_sum_payment_le_ironed [Fintype ι]
    (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i))
    {M : Mechanism ι} {β : ι → ℝ → ℝ} (hM : M.IsBayesNash μ h β) (hIR : M.IsInterimIR μ h β)
    (hMX : ∀ b, 0 ≤ b → M.allocation b ∈ singleItemSimplex)
    (hp : ∀ i, Integrable (fun v => M.payment (fun j => β j (v j)) i) (Measure.pi μ))
    (hMm : ∀ i, Measurable fun v : ι → ℝ => M.allocation (fun j => β j (v j)) i) :
    ∫ v, ∑ i, M.payment (fun j => β j (v j)) i ∂Measure.pi μ ≤
      ∫ v, ∑ i, (myerson (ironedOptimalAllocation μ h)).payment v i ∂Measure.pi μ := by
  simpa only [zero_mul, sub_zero] using
    IsBayesNash.integral_profit_le_ironed_sellerReserve hμ le_rfl hM hIR hMX hp hMm

/-- **Unconditional Myerson (1981) optimal irregular single-item auction over all (possibly
randomized) DSIC, IR mechanisms in `Vickrey.singleItemSimplex`** ([Myerson1981], §3 eq. (3.3);
[HartlineKarlin2007], §13.1.2 p. 334 and §13.2.2 p. 337), superseding the conditional
`Vickrey.integral_sum_payment_le_ironed_of_isIronedVirtualValue`. -/
theorem integral_sum_payment_le_ironed [Fintype ι] (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i))
    {M : Mechanism ι} (hM : M.IsDSIC) (hIR : M.IsIR)
    (hMX : ∀ v, 0 ≤ v → M.allocation v ∈ singleItemSimplex)
    (hMm : ∀ i, Measurable fun v => M.allocation v i) :
    ∫ v, ∑ i, M.payment v i ∂Measure.pi μ ≤
      ∫ v, ∑ i, (myerson (ironedOptimalAllocation μ h)).payment v i ∂Measure.pi μ := by
  simpa only [zero_mul, sub_zero] using
    integral_profit_le_ironed_sellerReserve hμ le_rfl hM hIR hMX hMm

end UnconditionalSingleItem

end Vickrey

end Cslib.GameTheory.SingleParameter


