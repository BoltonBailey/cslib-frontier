/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Mechanism.Bayesian
public import CslibFrontier.GameTheory.Mechanism.Ironing
import CslibFrontier.Foundations.Analysis.Convex.SecantSlope
import CslibFrontier.Foundations.Data.Finset.ApplyUpdate
import CslibFrontier.Foundations.MeasureTheory.Integral.PiUpdate
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.LocallyConstant.Basic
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
Bayes–Nash equilibria (`InterimOptimal`, including Bayesian incentive-compatible direct mechanisms
`InterimOptimal μ h (fun _ v => v)`) satisfying interim individual rationality (`IsInterimIR`).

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
3. **Constructive discrete Myerson ironing** (`DiscretePrior.ironedVirtualValue` and
   `DiscretePrior.isDiscreteIronedVirtualValue_ironedVirtualValue` from
   `CslibFrontier.GameTheory.Mechanism.Ironing`, together with
   `expectedDiscreteSumPayment_le_ironed`): unconditional multi-bidder discrete revenue optimality.
4. **Interim IR, Bayes–Nash / BIC optimality, and unconditional irregular auctions**
   (`Mechanism.IsInterimIR`, `Mechanism.InterimOptimal.integral_sum_payment_le_ironed`,
   `integral_sum_payment_le_ironed_myerson`,
   `Mechanism.InterimOptimal.integral_sum_payment_le_ironed_myerson`,
   `Vickrey.ironedOptimalAllocation`, `Vickrey.integral_sum_payment_le_ironed`,
   `Vickrey.InterimOptimal.integral_sum_payment_le_ironed`,
   `Vickrey.ironedSellerReserveAllocation`, `Vickrey.integral_profit_le_ironed_sellerReserve`,
   `Vickrey.InterimOptimal.integral_profit_le_ironed_sellerReserve`):
   unconditional irregular Myerson optimal auctions for general feasible sets, single-item
   auctions, and arbitrary real seller reservation values `v₀`, with deterministic optimal
   allocations (`Vickrey.singleItemFeasible`) optimal across all single-item mechanisms (which may
   randomize their allocations in the probability simplex `Vickrey.singleItemSimplex`,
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
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.1 (hcont 0 ⟨le_rfl, hM.le⟩)
      (ε / 2) (half_pos hε)
    refine ⟨min δ (ε / 2 * δ / (B + 1)), lt_min hδ (by positivity), fun q hq hqδ => ?_⟩
    have hL : ∀ t ∈ Icc 0 M, R t ≤ ((B + 1) / δ) * t + ε / 2 := fun t ht => by
      by_cases htδ : t < δ
      · have hR := hclose ht (by rwa [Real.dist_eq, sub_zero, abs_of_nonneg ht.1])
        rw [Real.dist_eq, hR0, sub_zero, abs_of_nonneg (hRnn t ht)] at hR
        linarith [mul_nonneg (show 0 ≤ (B + 1) / δ by positivity) ht.1]
      · have h1 : B + 1 ≤ ((B + 1) / δ) * t := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
          exact mul_le_mul_of_nonneg_left (le_of_not_gt htδ) (by linarith)
        linarith [hRB t ht]
    have hq2 := (lt_div_iff₀ (show (0 : ℝ) < B + 1 by linarith)).1
      (lt_of_lt_of_le hqδ (min_le_right _ _))
    have hprod : ((B + 1) / δ) * q ≤ ε / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hδ]
      linarith
    linarith [upperConcaveEnvelope_le hq hL]
  have hval0 : upperConcaveEnvelope R M 0 = 0 :=
    le_antisymm (le_of_forall_pos_le_add fun ε hε => by
      obtain ⟨δ, hδ, hle⟩ := hbound ε hε
      simpa only [zero_add] using hle 0 ⟨le_rfl, hM.le⟩ hδ)
      (by simpa only [hR0] using le_upperConcaveEnvelope hRB ⟨le_rfl, hM.le⟩)
  refine ⟨hval0, Metric.continuousWithinAt_iff.2 fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hle⟩ := hbound (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun q hq hqdist => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hq.1] at hqdist
  rw [Real.dist_eq, hval0, sub_zero,
    abs_of_nonneg ((hRnn q hq).trans (le_upperConcaveEnvelope hRB hq))]
  linarith [hle q hq hqdist]

private theorem upperConcaveEnvelope_reflect {R : ℝ → ℝ} {M q : ℝ} :
    upperConcaveEnvelope (fun t => R (M - t)) M (M - q) = upperConcaveEnvelope R M q := by
  let e : AffineMajorant R M ≃ AffineMajorant (fun t => R (M - t)) M :=
    { toFun := fun p => ⟨-p.slope, p.slope * M + p.intercept, fun t ht => by
        linarith [p.le (M - t) ⟨sub_nonneg.2 ht.2, sub_le_self M ht.1⟩]⟩
      invFun := fun p => ⟨-p.slope, p.slope * M + p.intercept, fun t ht => by
        have h := p.le (M - t) ⟨sub_nonneg.2 ht.2, sub_le_self M ht.1⟩
        rw [sub_sub_cancel] at h
        linarith⟩
      left_inv := fun ⟨_, _, _⟩ => by simp only [neg_neg, neg_mul, neg_add_cancel_left]
      right_inv := fun ⟨_, _, _⟩ => by simp only [neg_neg, neg_mul, neg_add_cancel_left] }
  refine (e.iInf_congr fun p => ?_).symm
  change (-p.slope) * (M - q) + (p.slope * M + p.intercept) = p.slope * q + p.intercept
  ring

private theorem upperConcaveEnvelope_right_of_continuous {R : ℝ → ℝ} {M B : ℝ} (hM : 0 < M)
    (hcont : ContinuousOn R (Icc 0 M)) (hRM : R M = 0) (hRnn : ∀ t ∈ Icc 0 M, 0 ≤ R t)
    (hRB : ∀ t ∈ Icc 0 M, R t ≤ B) :
    upperConcaveEnvelope R M M = 0 ∧
      ContinuousWithinAt (upperConcaveEnvelope R M) (Icc 0 M) M := by
  have hmaps : MapsTo (fun t : ℝ => M - t) (Icc 0 M) (Icc 0 M) := fun t ht =>
    ⟨sub_nonneg.2 ht.2, sub_le_self M ht.1⟩
  have hzero := upperConcaveEnvelope_zero_of_continuous (R := fun t => R (M - t)) hM
    (hcont.comp (continuous_const.sub continuous_id).continuousOn hmaps) (by simp [hRM])
    (fun t ht => hRnn (M - t) (hmaps ht)) (fun t ht => hRB (M - t) (hmaps ht))
  refine ⟨?_, ?_⟩
  · rw [← upperConcaveEnvelope_reflect (q := M), sub_self]
    exact hzero.1
  · have h0 : ContinuousWithinAt (upperConcaveEnvelope (fun s => R (M - s)) M) (Icc 0 M)
        (M - M) := by
      simpa only [sub_self] using hzero.2
    have hcomp : ContinuousWithinAt (fun t => upperConcaveEnvelope (fun s => R (M - s)) M (M - t))
        (Icc 0 M) M :=
      h0.comp (continuous_const.sub continuous_id).continuousWithinAt hmaps
    simpa only [upperConcaveEnvelope_reflect] using hcomp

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

/-- Inside `[a, b]`, a concave function on `[0, M]` lies above its secant line through
`(a, G a)` and `(b, G b)`. -/
private theorem secant_le_concaveOn_inside {G : ℝ → ℝ} {M a b q : ℝ}
    (hG : ConcaveOn ℝ (Icc 0 M) G) (ha : a ∈ Icc 0 M) (hb : b ∈ Icc 0 M) (hab : a < b)
    (hq : q ∈ Icc a b) :
    G a + ((G b - G a) / (b - a)) * (q - a) ≤ G q := by
  have hba : 0 < b - a := sub_pos.2 hab
  have ht0 : 0 ≤ (q - a) / (b - a) := div_nonneg (sub_nonneg.2 hq.1) hba.le
  have ht1 : 0 ≤ 1 - (q - a) / (b - a) :=
    sub_nonneg.2 ((div_le_one hba).2 (sub_le_sub_right hq.2 a))
  have h := hG.2 ha hb ht1 ht0 (sub_add_cancel _ _)
  simp only [smul_eq_mul] at h
  rw [show (1 - (q - a) / (b - a)) * a + (q - a) / (b - a) * b = q by field_simp; ring] at h
  linarith [show (1 - (q - a) / (b - a)) * G a + (q - a) / (b - a) * G b =
    G a + ((G b - G a) / (b - a)) * (q - a) by ring]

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
    have hpre : S_eq = Icc 0 M ∩ (fun q => g q - f q) ⁻¹' {0} := by
      ext q; simp [S_eq, sub_eq_zero, eq_comm]
    rw [hpre]
    exact (hg.sub hf).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  set L : Set ℝ := S_eq ∩ Iic q₀
  set U : Set ℝ := S_eq ∩ Ici q₀
  have hL_bdd : BddAbove L := ⟨q₀, fun _ h => h.2⟩
  have hU_bdd : BddBelow U := ⟨q₀, fun _ h => h.2⟩
  set a : ℝ := sSup L
  set b : ℝ := sInf U
  have ha_mem : a ∈ L := (hS_closed.inter isClosed_Iic).csSup_mem
    ⟨0, ⟨⟨le_rfl, hM.le⟩, h0⟩, hq₀.1.le⟩ hL_bdd
  have hb_mem : b ∈ U := (hS_closed.inter isClosed_Ici).csInf_mem
    ⟨M, ⟨⟨hM.le, le_rfl⟩, hM_eq⟩, hq₀.2.le⟩ hU_bdd
  have ha_lt : a < q₀ := lt_of_le_of_ne ha_mem.2 fun h => hlt.ne (h ▸ ha_mem.1.2)
  have hb_gt : q₀ < b := lt_of_le_of_ne hb_mem.2 fun h => hlt.ne (h ▸ hb_mem.1.2)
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
  have ha_lin : m * a + c = Rhat a := by simp only [c]; ring
  have hb_lin : m * b + c = Rhat b := by
    rw [hlin_eq, div_mul_cancel₀ _ (sub_pos.2 hab).ne', add_sub_cancel]
  have hcont_diff : ContinuousOn (fun q => R q - (m * q + c)) (Icc a b) :=
    (hcont.mono (Icc_subset_Icc haM.1 hbM.2)).sub
      ((continuous_const.mul continuous_id).add continuous_const).continuousOn
  obtain ⟨qStar, hqStar_mem, hqStar_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab.le) hcont_diff
  set d : ℝ := R qStar - (m * qStar + c)
  have hd_nonneg : 0 ≤ d := by
    linarith [show R a - (m * a + c) ≤ d from hqStar_max ⟨le_rfl, hab.le⟩, ha_lin, ha_eq]
  have hmaj : ∀ t ∈ Icc 0 M, R t ≤ m * t + (c + d) := fun t ht => by
    by_cases htab : t ∈ Icc a b
    · linarith [show R t - (m * t + c) ≤ d from hqStar_max htab]
    · have hout : t ≤ a ∨ b ≤ t := by
        simp only [mem_Icc, not_and_or, not_le] at htab
        exact htab.imp le_of_lt le_of_lt
      have hsec := le_secant_outside_of_slope_anti (x := fun q => q) strictMonoOn_id
        (fun _ _ _ hu _ hw huv hvw => hconc.slope_anti_adjacent hu hw huv hvw) haM hbM ht hab hout
      rw [← hlin_eq] at hsec
      linarith [le_upperConcaveEnvelope hRB ht]
  have hqStar_eq : Rhat qStar = R qStar := by
    have hqStarM : qStar ∈ Icc 0 M := ⟨haM.1.trans hqStar_mem.1, hqStar_mem.2.trans hbM.2⟩
    exact le_antisymm
      ((upperConcaveEnvelope_le hqStarM hmaj).trans_eq (by simp only [d]; ring))
      (le_upperConcaveEnvelope hRB hqStarM)
  have hd_zero : d = 0 := by
    rcases hqStar_mem.1.eq_or_lt with hqa | hlt_a
    · simp only [d, ← hqa, ha_lin, ha_eq, sub_self]
    · rcases hqStar_mem.2.eq_or_lt with hqb | hlt_b
      · simp only [d, hqb, hb_lin, hb_eq, sub_self]
      · exact absurd hqStar_eq.symm (hgap qStar ⟨hlt_a, hlt_b⟩).ne
  refine ⟨a, b, m, c, haM.1, ha_lt, hb_gt, hbM.2, fun q hq => le_antisymm ?_ ?_⟩
  · simpa only [hd_zero, add_zero] using
      upperConcaveEnvelope_le ⟨haM.1.trans hq.1, hq.2.trans hbM.2⟩ hmaj
  · rw [hlin_eq]
    exact secant_le_concaveOn_inside hconc haM hbM hab hq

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

private theorem antitoneOn_rightSlope {G : ℝ → ℝ} {M : ℝ} (hG : ConcaveOn ℝ (Icc 0 M) G) :
    AntitoneOn (rightSlope G M) (Ioo 0 M) := by
  intro q₁ hq₁ q₂ hq₂ h12
  rcases h12.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (rightSlope_le_left_secant hG ⟨hq₁.1.le, hq₁.2.le⟩ hq₂ hlt).trans
      (secant_le_rightSlope hG hq₁ ⟨hlt, hq₂.2⟩)

private theorem rightSlope_eq_of_hasDerivWithinAt {G : ℝ → ℝ} {M q d : ℝ}
    (hG : ConcaveOn ℝ (Icc 0 M) G) (hq : q ∈ Ioo 0 M) (hd : HasDerivWithinAt G d (Ioi q) q) :
    rightSlope G M q = d := by
  have hlim : Tendsto (fun t => (G t - G q) / (t - q)) (𝓝[>] q) (𝓝 d) := by
    simpa only [slope_fun_def_field, mem_Ioi, lt_self_iff_false, not_false_eq_true,
      sdiff_singleton_eq_self] using hasDerivWithinAt_iff_tendsto_slope.1 hd
  refine le_antisymm (csSup_le ((nonempty_Ioo.2 hq.2).image _) ?_) (le_of_tendsto hlim ?_)
  · rintro _ ⟨t, ht, rfl⟩
    simpa only [slope_def_field] using
      hG.slope_le_of_hasDerivWithinAt_Ioi ⟨hq.1.le, hq.2.le⟩ ⟨(hq.1.trans ht.1).le, ht.2.le⟩ ht.1 hd
  · filter_upwards [Ioo_mem_nhdsGT hq.2] with t ht
    exact secant_le_rightSlope hG hq ht

/-- The right slope of a concave function is its right derivative at interior points. -/
private theorem hasDerivWithinAt_rightSlope {G : ℝ → ℝ} {M q : ℝ} (hG : ConcaveOn ℝ (Icc 0 M) G)
    (hq : q ∈ Ioo 0 M) : HasDerivWithinAt G (rightSlope G M q) (Ioi q) q := by
  have hd : DifferentiableWithinAt ℝ G (Ioi q) q := by
    simpa only [neg_neg] using
      (ConvexOn.differentiableWithinAt_Ioi_of_mem_interior hG.neg
        (by rwa [interior_Icc])).neg
  rw [rightSlope_eq_of_hasDerivWithinAt hG hq hd.hasDerivWithinAt]
  exact hd.hasDerivWithinAt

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
  exact rightSlope_eq_of_hasDerivWithinAt hG hqM hd.hasDerivWithinAt

private theorem measurable_rightSlope_Ioo {G : ℝ → ℝ} {M : ℝ} (hG : ConcaveOn ℝ (Icc 0 M) G) :
    Measurable ((Ioo 0 M).indicator (rightSlope G M)) := by
  rw [indicator_congr fun q hq =>
    ((hasDerivWithinAt_rightSlope hG hq).derivWithin (uniqueDiffWithinAt_Ioi q)).symm]
  exact (measurable_derivWithin_Ioi G).indicator measurableSet_Ioo

private theorem integrableOn_rightSlope_and_setIntegral {G : ℝ → ℝ} {M h : ℝ} (hM : 0 < M)
    (hG : ConcaveOn ℝ (Icc 0 M) G) (hcont : ContinuousOn G (Icc 0 M))
    (hG0 : G 0 = 0) (hG_le : ∀ q ∈ Icc 0 M, G q ≤ h * q) :
    IntegrableOn (rightSlope G M) (Ioo 0 M) volume ∧
      ∀ q ∈ Icc 0 M, ∫ t in Ioo 0 q, rightSlope G M t = G q := by
  have hderiv : ∀ q ∈ Ioo 0 M, HasDerivWithinAt G (rightSlope G M q) (Ioi q) q :=
    fun q hq => hasDerivWithinAt_rightSlope hG hq
  -- `q ↦ h * q - G q` is continuous with nonnegative right derivative `h - rightSlope G M q`.
  have hgap : IntegrableOn (fun q => h - rightSlope G M q) (Ioc 0 M) volume := by
    refine intervalIntegral.integrableOn_deriv_right_of_nonneg (g := fun q => h * q - G q)
      ((continuousOn_const.mul continuousOn_id).sub hcont)
      (fun q hq => by
        simpa only [mul_one] using ((hasDerivAt_id' q).const_mul h).hasDerivWithinAt.fun_sub
          (hderiv q hq)) ?_
    intro q hq
    have h1 := rightSlope_le_left_secant hG ⟨le_rfl, hM.le⟩ hq hq.1
    rw [hG0, sub_zero, sub_zero] at h1
    exact sub_nonneg.2 (h1.trans ((div_le_iff₀ hq.1).2 (hG_le q ⟨hq.1.le, hq.2.le⟩)))
  have hint : IntegrableOn (rightSlope G M) (Ioc 0 M) volume :=
    ((integrableOn_const (C := h) measure_Ioc_lt_top.ne).sub hgap).congr_fun
      (fun q _ => sub_sub_cancel h _) measurableSet_Ioc
  refine ⟨hint.mono_set Ioo_subset_Ioc_self, fun q hq => ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hq.1,
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hq.1
      (hcont.mono (Icc_subset_Icc_right hq.2))
      (fun t ht => hderiv t ⟨ht.1, ht.2.trans_le hq.2⟩)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hq.1).2
        (hint.mono_set (Ioc_subset_Ioc_right hq.2))), hG0, sub_zero]

private theorem upperConcaveEnvelope_le_of_concaveOn {R G : ℝ → ℝ} {M : ℝ}
    (hG : ConcaveOn ℝ (Icc 0 M) G) (hRG : ∀ t ∈ Icc 0 M, R t ≤ G t) {q : ℝ} (hq : q ∈ Ioo 0 M) :
    upperConcaveEnvelope R M q ≤ G q := by
  set m : ℝ := rightSlope G M q
  have hmaj : ∀ t ∈ Icc 0 M, R t ≤ m * t + (G q - m * q) := by
    intro t ht
    refine (hRG t ht).trans ?_
    rcases lt_trichotomy t q with hlt | rfl | hgt
    · have h1 := rightSlope_le_left_secant hG ht hq hlt
      rw [le_div_iff₀ (sub_pos.2 hlt)] at h1
      linarith
    · linarith
    · have h1 := hG.slope_le_of_hasDerivWithinAt_Ioi ⟨hq.1.le, hq.2.le⟩ ht hgt
        (hasDerivWithinAt_rightSlope hG hq)
      rw [slope_def_field, div_le_iff₀ (sub_pos.2 hgt)] at h1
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

private theorem measure_Ioo_pos (hμ : HasValueDensity μ f h) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ h) (hab : a < b) : 0 < μ (Ioo a b) := by
  have hsub : Ioo a b ⊆ Function.support fun v => (f v : ENNReal) := fun v hv => by
    simp only [Function.mem_support, ne_eq, ENNReal.coe_eq_zero]
    exact (hμ.pos v ⟨ha.trans_lt hv.1, hv.2.trans_le hb⟩).ne'
  rw [hμ.eq_withDensity, withDensity_apply _ measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.2 (Ioo_subset_Icc_self.trans (Icc_subset_Icc ha hb)),
    lintegral_pos_iff_support hμ.measurable.coe_nnreal_ennreal,
    Measure.restrict_apply (measurableSet_support hμ.measurable.coe_nnreal_ennreal),
    inter_eq_right.2 hsub, Real.volume_Ioo]
  exact ENNReal.ofReal_pos.2 (sub_pos.2 hab)

/-- If `μ` has a value density on `[0, h]` with `0 < h`, then `μ` has strictly positive total
mass `0 < μ.real univ`. -/
theorem measureReal_univ_pos [IsFiniteMeasure μ] (hμ : HasValueDensity μ f h) (hh : 0 < h) :
    0 < μ.real univ := by
  rw [measureReal_def]
  exact ENNReal.toReal_pos
    ((hμ.measure_Ioo_pos le_rfl le_rfl hh).trans_le (measure_mono (subset_univ _))).ne'
    (measure_ne_top μ univ)

/-- The survival tail `v ↦ μ.real (Ioi v)` is strictly decreasing on `[0, h]`. -/
theorem strictAntiOn_measureReal_Ioi [IsFiniteMeasure μ] (hμ : HasValueDensity μ f h) :
    StrictAntiOn (fun v => μ.real (Ioi v)) (Icc 0 h) := by
  intro v₁ hv₁ v₂ hv₂ h12
  have hμ_Ioc : 0 < μ (Ioc v₁ v₂) :=
    (hμ.measure_Ioo_pos hv₁.1 hv₂.2 h12).trans_le (measure_mono Ioo_subset_Ioc_self)
  have hpos_real : 0 < μ.real (Ioc v₁ v₂) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos hμ_Ioc.ne' (measure_ne_top μ _)
  have hadd : μ.real (Ioi v₁) = μ.real (Ioc v₁ v₂) + μ.real (Ioi v₂) := by
    rw [← Ioc_union_Ioi_eq_Ioi h12.le, measureReal_union Ioc_disjoint_Ioi_same measurableSet_Ioi]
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
  have hg_Iic_zero : ∀ w ≤ 0, ∫ z in Iic w, g z = 0 := fun w hw => by
    rw [integral_Iic_eq_integral_Iio]
    exact setIntegral_eq_zero_of_forall_eq_zero fun z hz =>
      indicator_of_notMem (fun (hm : z ∈ Icc 0 h) => (hz.trans_le hw).not_ge hm.1) _
  have heq : (fun v : ℝ => μ.real (Ioi v)) = fun v => μ.real univ - ∫ z in (0 : ℝ)..v, g z := by
    funext v
    rw [← compl_Iic, measureReal_compl measurableSet_Iic]
    congr 1
    have hμ_Iic : μ.real (Iic v) = ∫ z in Iic v, g z := by
      rw [← mul_one (μ.real (Iic v)), ← smul_eq_mul, ← setIntegral_const,
        ← integral_indicator measurableSet_Iic, hμ.integral_eq,
        ← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Iic]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      by_cases h1 : z ∈ Iic v <;> by_cases h2 : z ∈ Icc 0 h <;> simp [g, h1, h2]
    rw [hμ_Iic]
    rcases le_total 0 v with hv0 | hv0
    · rw [intervalIntegral.integral_of_le hv0, ← Iic_union_Ioc_eq_Iic hv0,
        setIntegral_union (disjoint_left.2 fun _ h1 (h2 : _ ∈ Ioc 0 v) => h2.1.not_ge h1)
          measurableSet_Ioc hg_int.integrableOn hg_int.integrableOn, hg_Iic_zero 0 le_rfl, zero_add]
    · rw [hg_Iic_zero v hv0, intervalIntegral.integral_of_ge hv0, integral_Ioc_eq_integral_Ioo,
        setIntegral_eq_zero_of_forall_eq_zero fun z (hz : z ∈ Ioo v 0) =>
          indicator_of_notMem (fun (hm : z ∈ Icc 0 h) => hz.2.not_ge hm.1) _, neg_zero]
  rw [heq]
  exact continuous_const.sub
    (intervalIntegral.continuous_primitive (fun _ _ => hg_int.intervalIntegrable) 0)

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

private theorem quantileValue_mem_Ioo [IsFiniteMeasure μ] (hμ : HasValueDensity μ f h)
    (hh : 0 < h) {q : ℝ} (hq : q ∈ Ioo 0 (μ.real univ)) : quantileValue μ h q ∈ Ioo 0 h :=
  ⟨hμ.quantileValue_total hh.le ▸
      hμ.strictAntiOn_quantileValue hh.le ⟨hq.1.le, hq.2.le⟩ ⟨(hq.1.trans hq.2).le, le_rfl⟩ hq.2,
    (hμ.strictAntiOn_quantileValue hh.le ⟨le_rfl, (hq.1.trans hq.2).le⟩ ⟨hq.1.le, hq.2.le⟩
      hq.1).trans_eq (hμ.quantileValue_zero hh.le)⟩

theorem continuousOn_quantileValue [IsFiniteMeasure μ] (hμ : HasValueDensity μ f h) (hh : 0 ≤ h) :
    ContinuousOn (quantileValue μ h) (Icc 0 (μ.real univ)) := by
  let e : Icc 0 h ≃ Icc 0 (μ.real univ) :=
    { toFun := fun v => ⟨μ.real (Ioi v.val), measureReal_nonneg, measureReal_mono (subset_univ _)⟩
      invFun := fun q => ⟨quantileValue μ h q.val, hμ.quantileValue_mem_Icc hh q.property⟩
      left_inv := fun v => Subtype.ext (hμ.quantileValue_measureReal_Ioi v.property)
      right_inv := fun q => Subtype.ext (hμ.measureReal_Ioi_quantileValue hh q.property) }
  have he_cont : Continuous e :=
    (hμ.continuous_measureReal_Ioi.comp continuous_subtypeVal).subtype_mk _
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtypeVal.comp he_cont.homeoOfEquivCompactToT2.continuous_symm

/-- **Quantile pushforward identity:** the survival-quantile map `v ↦ μ.real (Ioi v)` pushes `μ`
forward to Lebesgue measure restricted to `[0, μ(ℝ)]`. -/
theorem measurePreserving_measureReal_Ioi [IsFiniteMeasure μ] (hμ : HasValueDensity μ f h)
    (hh : 0 ≤ h) :
    MeasurePreserving (fun v => μ.real (Ioi v)) μ (volume.restrict (Icc 0 (μ.real univ))) := by
  have hmeas : Measurable fun v => μ.real (Ioi v) := hμ.continuous_measureReal_Ioi.measurable
  refine ⟨hmeas, Measure.ext_of_Iic _ _ fun q => ?_⟩
  have hnull := hμ.nullSingletonClass
  rw [Measure.map_apply hmeas measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
  rcases lt_or_ge q 0 with hq0 | hq0
  · have hL : (fun v => μ.real (Ioi v)) ⁻¹' Iic q = ∅ :=
      eq_empty_of_forall_notMem fun _ hv => (hq0.trans_le measureReal_nonneg).not_ge hv
    have hR : Iic q ∩ Icc 0 (μ.real univ) = ∅ :=
      eq_empty_of_forall_notMem fun _ ⟨h1, h2, _⟩ => not_le.2 (hq0.trans_le h2) h1
    rw [hL, hR, measure_empty, measure_empty]
  · rcases le_or_gt q (μ.real univ) with hqM | hqM
    · have hR : Iic q ∩ Icc 0 (μ.real univ) = Icc 0 q := by
        ext t; simp only [mem_inter_iff, mem_Iic, mem_Icc]
        exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.trans hqM⟩⟩
      rw [hR, Real.volume_Icc, sub_zero]
      set v₀ : ℝ := quantileValue μ h q
      have hv₀_mem : v₀ ∈ Icc 0 h := hμ.quantileValue_mem_Icc hh ⟨hq0, hqM⟩
      have hv₀_eq : μ.real (Ioi v₀) = q := hμ.measureReal_Ioi_quantileValue hh ⟨hq0, hqM⟩
      have hae : ((fun v => μ.real (Ioi v)) ⁻¹' Iic q : Set ℝ) =ᵐ[μ] Ioi v₀ := by
        filter_upwards [hμ.ae_mem, μ.ae_ne v₀] with v hv hvne
        simp only [mem_preimage, mem_Iic, mem_Ioi]
        exact ⟨fun hle => (lt_or_gt_of_ne hvne).resolve_left fun hlt =>
            not_lt.2 hle (hv₀_eq ▸ hμ.strictAntiOn_measureReal_Ioi hv hv₀_mem hlt),
          fun hgt => hv₀_eq ▸ hμ.strictAntiOn_measureReal_Ioi.antitoneOn hv₀_mem hv hgt.le⟩
      rw [measure_congr hae, ← hv₀_eq, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
    · have hL : (fun v => μ.real (Ioi v)) ⁻¹' Iic q = univ :=
        eq_univ_of_forall fun _ => (measureReal_mono (subset_univ _)).trans hqM.le
      have hR : Iic q ∩ Icc 0 (μ.real univ) = Icc 0 (μ.real univ) :=
        inter_eq_right.2 fun _ ht => ht.2.trans hqM.le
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
    integrableOn_rightSlope_and_setIntegral hM hconc hcontEnv hEnv0 hEnv_le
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

private theorem setIntegral_Ioi_eq_setIntegral_Ioo_quantile [IsFiniteMeasure μ]
    (hμ : HasValueDensity μ f h) (hh : 0 ≤ h) {g ψ : ℝ → ℝ} (hψ_meas : Measurable ψ)
    (hmatch : ∀ z ∈ Ioo 0 h, g z = ψ (μ.real (Ioi z))) {w : ℝ} (hw : w ∈ Icc 0 h) :
    ∫ z in Ioi w, g z ∂μ = ∫ t in Ioo 0 (μ.real (Ioi w)), ψ t := by
  set qw : ℝ := μ.real (Ioi w)
  have hqw : qw ∈ Icc 0 (μ.real univ) := ⟨measureReal_nonneg, measureReal_mono (subset_univ _)⟩
  have hmp := hμ.measurePreserving_measureReal_Ioi hh
  have hnull := hμ.nullSingletonClass
  have hae : (Ioi w).indicator g =ᵐ[μ] fun z => (Ioo 0 qw).indicator ψ (μ.real (Ioi z)) := by
    filter_upwards [hμ.ae_mem, μ.ae_ne 0, μ.ae_ne h, μ.ae_ne w] with z hz hz0 hzh hzw
    have hz_Ioo : z ∈ Ioo 0 h := ⟨lt_of_le_of_ne hz.1 hz0.symm, lt_of_le_of_ne hz.2 hzh⟩
    have hqz := hμ.measureReal_Ioi_mem_Ioo hz_Ioo
    rcases lt_or_gt_of_ne hzw with hlt | hgt
    · have hnot : μ.real (Ioi z) ∉ Ioo 0 qw := fun hm =>
        not_lt.2 hm.2.le (hμ.strictAntiOn_measureReal_Ioi hz hw hlt)
      rw [indicator_of_notMem (not_lt.2 hlt.le), indicator_of_notMem hnot]
    · have hmem : μ.real (Ioi z) ∈ Ioo 0 qw :=
        ⟨hqz.1, hμ.strictAntiOn_measureReal_Ioi hw hz hgt⟩
      rw [indicator_of_mem hgt, indicator_of_mem hmem, hmatch z hz_Ioo]
  rw [← integral_indicator measurableSet_Ioi, integral_congr_ae hae,
    ← integral_map hmp.measurable.aemeasurable
      (hψ_meas.indicator measurableSet_Ioo).aestronglyMeasurable,
    hmp.map_eq, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo]
  have hinter : Ioo 0 qw ∩ Icc 0 (μ.real univ) = Ioo 0 qw :=
    inter_eq_left.2 fun t ht => ⟨ht.1.le, ht.2.le.trans hqw.2⟩
  rw [hinter]

/-- Tail integral of `ironedVirtualValue μ h` over `(v, ∞)` equals the upper concave envelope
`revenueEnvelope μ h (μ.real (Ioi v))`. -/
theorem setIntegral_Ioi_ironedVirtualValue_eq [IsFiniteMeasure μ] (hμ : HasValueDensity μ f h)
    (hh : 0 < h) {v : ℝ} (hv : v ∈ Icc 0 h) :
    ∫ z in Ioi v, ironedVirtualValue μ h z ∂μ = revenueEnvelope μ h (μ.real (Ioi v)) := by
  obtain ⟨_, hconc, _, _, _, _, _, hr_set⟩ := hμ.revenueEnvelope_props hh
  set q₀ : ℝ := μ.real (Ioi v)
  have hq₀ : q₀ ∈ Icc 0 (μ.real univ) := ⟨measureReal_nonneg, measureReal_mono (subset_univ _)⟩
  set ψ : ℝ → ℝ := (Ioo 0 (μ.real univ)).indicator (rightSlope (revenueEnvelope μ h) (μ.real univ))
  rw [hμ.setIntegral_Ioi_eq_setIntegral_Ioo_quantile hh.le (measurable_rightSlope_Ioo hconc)
    (fun z hz => by simp only [ironedVirtualValue, not_le.2 hz.1, hz.2, ↓reduceIte,
      indicator_of_mem (hμ.measureReal_Ioi_mem_Ioo hz)]) hv]
  have hcongr : ∫ t in Ioo 0 q₀, ψ t =
      ∫ t in Ioo 0 q₀, rightSlope (revenueEnvelope μ h) (μ.real univ) t :=
    setIntegral_congr_fun measurableSet_Ioo fun t ht =>
      indicator_of_mem (show t ∈ Ioo 0 (μ.real univ) from ⟨ht.1, ht.2.trans_le hq₀.2⟩) _
  rw [hcongr, hr_set q₀ hq₀]

private theorem setIntegral_Ioi_zero (hμ : HasValueDensity μ f h) (g : ℝ → ℝ) :
    ∫ z in Ioi 0, g z ∂μ = ∫ z, g z ∂μ := by
  rw [Measure.restrict_eq_self_of_ae_mem (s := Ioi 0) hμ.ae_pos]

/-- **Constructive continuous Myerson ironing theorem** ([Myerson1981]; [HartlineKarlin2007],
§13.2.2, p. 337): for **every** finite measure `μ` with density `f` on `[0, h]` (`0 < h`),
with no regularity or bounded-density assumptions, `ironedVirtualValue μ h` satisfies
`IsIronedVirtualValue μ f h (ironedVirtualValue μ h)`. -/
theorem isIronedVirtualValue_ironedVirtualValue [IsFiniteMeasure μ] (hμ : HasValueDensity μ f h)
    (hh : 0 < h) : IsIronedVirtualValue μ f h (ironedVirtualValue μ h) := by
  obtain ⟨hcont, hR0, hRM, hRnn, _, hRB⟩ := hμ.revenueCurve_props hh.le
  obtain ⟨hM, hconc, _, _, hEnvM, _, hr_int, _⟩ := hμ.revenueEnvelope_props hh
  set ψ : ℝ → ℝ := (Ioo 0 (μ.real univ)).indicator (rightSlope (revenueEnvelope μ h) (μ.real univ))
  have hmeas : Measurable (ironedVirtualValue μ h) := by
    have hfun : ironedVirtualValue μ h = fun v =>
        if v ≤ 0 then 0 else if v < h then ψ (μ.real (Ioi v)) else v := by
      funext v
      simp only [ironedVirtualValue]
      split_ifs with hv0 hvh
      · rfl
      · exact (indicator_of_mem (hμ.measureReal_Ioi_mem_Ioo ⟨lt_of_not_ge hv0, hvh⟩) _).symm
      · rfl
    rw [hfun]
    exact Measurable.ite measurableSet_Iic measurable_const
      (Measurable.ite measurableSet_Iio
        ((measurable_rightSlope_Ioo hconc).comp hμ.continuous_measureReal_Ioi.measurable)
        measurable_id)
  have hint : Integrable (ironedVirtualValue μ h) μ := by
    have hnull := hμ.nullSingletonClass
    have hψ_int : Integrable ψ (volume.restrict (Icc 0 (μ.real univ))) := by
      change IntegrableOn ψ (Icc 0 (μ.real univ)) volume
      rw [integrableOn_Icc_iff_integrableOn_Ioo]
      exact hr_int.congr_fun (fun q hq => (indicator_of_mem hq _).symm) measurableSet_Ioo
    refine ((hμ.measurePreserving_measureReal_Ioi hh.le).integrable_comp_of_integrable
      hψ_int).congr ?_
    filter_upwards [hμ.ae_mem, μ.ae_ne 0, μ.ae_ne h] with v hv hv0 hvh
    have hv_Ioo : v ∈ Ioo 0 h := ⟨lt_of_le_of_ne hv.1 hv0.symm, lt_of_le_of_ne hv.2 hvh⟩
    simp [ironedVirtualValue, not_le.2 hv_Ioo.1, hv_Ioo.2, ψ,
      indicator_of_mem (hμ.measureReal_Ioi_mem_Ioo hv_Ioo)]
  refine ⟨hmeas, hint, (hμ.monotoneOn_ironedVirtualValue_Ioi hh).mono Ioc_subset_Ioi_self,
    ?_, ?_, ?_⟩
  · intro v hv
    rw [hμ.setIntegral_Ioi_virtualValue_eq hv.1, hμ.setIntegral_Ioi_ironedVirtualValue_eq hh hv,
      show v * μ.real (Ioi v) = revenueCurve μ h (μ.real (Ioi v)) by
        rw [revenueCurve, hμ.quantileValue_measureReal_Ioi hv, mul_comm]]
    exact le_upperConcaveEnvelope hRB ⟨measureReal_nonneg, measureReal_mono (subset_univ _)⟩
  · rw [← hμ.setIntegral_Ioi_zero, ← hμ.setIntegral_Ioi_zero,
      hμ.setIntegral_Ioi_virtualValue_eq le_rfl, zero_mul,
      hμ.setIntegral_Ioi_ironedVirtualValue_eq hh ⟨le_rfl, hh.le⟩,
      hμ.measureReal_Ioi_zero, hEnvM]
  · intro v hv hlt
    rw [hμ.setIntegral_Ioi_virtualValue_eq hv.1.le,
      hμ.setIntegral_Ioi_ironedVirtualValue_eq hh ⟨hv.1.le, hv.2.le⟩,
      show v * μ.real (Ioi v) = revenueCurve μ h (μ.real (Ioi v)) by
        rw [revenueCurve, hμ.quantileValue_measureReal_Ioi ⟨hv.1.le, hv.2.le⟩, mul_comm]] at hlt
    obtain ⟨a, b, m, c, ha0, haq, hqb, hbM, haff⟩ :=
      upperConcaveEnvelope_locally_affine hM hcont hR0 hRM hRnn hRB
        (hμ.measureReal_Ioi_mem_Ioo hv) hlt
    have hnhds : ((fun z => μ.real (Ioi z)) ⁻¹' Ioo a b) ∩ Ioo 0 h ∈ 𝓝 v :=
      Filter.inter_mem
        (hμ.continuous_measureReal_Ioi.continuousAt.preimage_mem_nhds (Ioo_mem_nhds haq hqb))
        (Ioo_mem_nhds hv.1 hv.2)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hnhds
    have hval : ∀ w ∈ Ioo 0 h, μ.real (Ioi w) ∈ Ioo a b → ironedVirtualValue μ h w = m :=
      fun w hw hqw => by
        simp only [ironedVirtualValue, not_le.2 hw.1, hw.2, ↓reduceIte]
        exact rightSlope_eq_of_affine hconc ha0 hbM hqw haff
    refine ⟨δ, hδ, fun z _ hzv => ?_⟩
    obtain ⟨hqz, hz_Ioo⟩ := hball (by simpa only [Metric.mem_ball, Real.dist_eq] using hzv)
    rw [hval z hz_Ioo hqz, hval v hv ⟨haq, hqb⟩]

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
        (fun q => φBar (quantileValue μ h (projIcc 0 (μ.real univ) hM.le q))) :=
      indicator_congr fun q hq => by rw [projIcc_of_mem hM.le ⟨hq.1.le, hq.2.le⟩]
    rw [heq]
    exact (hφ.measurable.comp hV_proj_cont.measurable).indicator measurableSet_Ioo
  have hψ_int : Integrable ψ volume := by
    have hcomp_ae : (fun z => ψ (μ.real (Ioi z))) =ᵐ[μ] φBar := by
      filter_upwards [hμ.ae_mem, μ.ae_ne 0, μ.ae_ne h] with z hz hz0 hzh
      have hqz := hμ.measureReal_Ioi_mem_Ioo ⟨lt_of_le_of_ne hz.1 hz0.symm, lt_of_le_of_ne hz.2 hzh⟩
      simp [ψ, indicator_of_mem hqz, hμ.quantileValue_measureReal_Ioi hz]
    have h_int_map : IntegrableOn ψ (Icc 0 (μ.real univ)) volume := by
      change Integrable ψ (volume.restrict (Icc 0 (μ.real univ)))
      rw [← hmp.map_eq]
      exact (integrable_map_measure hψ_meas.aestronglyMeasurable hmp.measurable.aemeasurable).2
        (hφ.integrable.congr hcomp_ae.symm)
    rw [show ψ = (Ioo 0 (μ.real univ)).indicator ψ by rw [indicator_indicator, inter_self]]
    exact (h_int_map.mono_set Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo
  refine ⟨hψ_meas, hψ_int, fun w hw => ?_⟩
  rw [hμ.setIntegral_Ioi_eq_setIntegral_Ioo_quantile hh.le hψ_meas (fun z hz => by
    simp [ψ, indicator_of_mem (hμ.measureReal_Ioi_mem_Ioo hz),
      hμ.quantileValue_measureReal_Ioi ⟨hz.1.le, hz.2.le⟩]) hw,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le measureReal_nonneg]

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
  have hdiff : ∀ {p q : ℝ}, p ≤ q → G q - G p = ∫ t in Ioo p q, ψ t := fun {p q} hpq => by
    rw [intervalIntegral.integral_interval_sub_left hψ_int.intervalIntegrable
      hψ_int.intervalIntegrable, intervalIntegral.integral_of_le hpq, integral_Ioc_eq_integral_Ioo]
  have hψ_anti : AntitoneOn ψ (Ioo 0 (μ.real univ)) := fun q₁ hq₁ q₂ hq₂ h12 => by
    simp only [ψ, indicator_of_mem hq₁, indicator_of_mem hq₂]
    exact hφ.monotoneOn (Ioo_subset_Ioc_self (hμ.quantileValue_mem_Ioo hh hq₂))
      (Ioo_subset_Ioc_self (hμ.quantileValue_mem_Ioo hh hq₁))
      ((hμ.strictAntiOn_quantileValue hh.le).antitoneOn
        (Ioo_subset_Icc_self hq₁) (Ioo_subset_Icc_self hq₂) h12)
  have hG_conc : ConcaveOn ℝ (Icc 0 (μ.real univ)) G := by
    refine concaveOn_of_slope_anti_adjacent (convex_Icc 0 (μ.real univ))
      fun {x y z} hx hz hxy hyz => ?_
    have hyIoo : y ∈ Ioo 0 (μ.real univ) := ⟨hx.1.trans_lt hxy, hyz.trans_le hz.2⟩
    have hupper : ∫ t in Ioo y z, ψ t ≤ (z - y) * ψ y := by
      simpa only [setIntegral_const, Real.volume_real_Ioo_of_le hyz.le, smul_eq_mul] using
        setIntegral_mono_on hψ_int.integrableOn (integrableOn_const measure_Ioo_lt_top.ne)
          measurableSet_Ioo fun t ht =>
            hψ_anti hyIoo ⟨hyIoo.1.trans ht.1, ht.2.trans_le hz.2⟩ ht.1.le
    have hlower : (y - x) * ψ y ≤ ∫ t in Ioo x y, ψ t := by
      simpa only [setIntegral_const, Real.volume_real_Ioo_of_le hxy.le, smul_eq_mul] using
        setIntegral_mono_on (integrableOn_const measure_Ioo_lt_top.ne) hψ_int.integrableOn
          measurableSet_Ioo fun t ht =>
            hψ_anti ⟨hx.1.trans_lt ht.1, ht.2.trans hyIoo.2⟩ hyIoo ht.2.le
    rw [hdiff hyz.le, hdiff hxy.le]
    exact ((div_le_iff₀ (sub_pos.2 hyz)).2 (by linarith : _ ≤ ψ y * (z - y))).trans
      ((le_div_iff₀ (sub_pos.2 hxy)).2 (by linarith))
  have hRG : ∀ q ∈ Icc 0 (μ.real univ), revenueCurve μ h q ≤ G q := fun q hq => by
    have hvq := hμ.quantileValue_mem_Icc hh.le hq
    have h1 := hφ.setIntegral_Ioi_le (quantileValue μ h q) hvq
    rw [hμ.setIntegral_Ioi_virtualValue_eq hvq.1, hG_eq _ hvq,
      hμ.measureReal_Ioi_quantileValue hh.le hq] at h1
    simpa only [revenueCurve, mul_comm] using h1
  have hG0 : G 0 = 0 := by simp [G]
  have hGM : G (μ.real univ) = 0 := by
    rw [show G (μ.real univ) = ∫ z in Ioi 0, φBar z ∂μ from by
        rw [hG_eq 0 ⟨le_rfl, hh.le⟩, hμ.measureReal_Ioi_zero],
      hμ.setIntegral_Ioi_zero, ← hφ.integral_eq, ← hμ.setIntegral_Ioi_zero,
      hμ.setIntegral_Ioi_virtualValue_eq le_rfl, zero_mul]
  have hEnv_le_G : ∀ q ∈ Icc 0 (μ.real univ), revenueEnvelope μ h q ≤ G q := fun q hq => by
    rcases hq.1.eq_or_lt with rfl | hq0
    · rw [hEnv0, hG0]
    · rcases hq.2.eq_or_lt with rfl | hqM
      · rw [hEnvM, hGM]
      · exact upperConcaveEnvelope_le_of_concaveOn hG_conc hRG ⟨hq0, hqM⟩
  have hG_le_Env : ∀ q ∈ Icc 0 (μ.real univ), G q ≤ revenueEnvelope μ h q := fun q₀ hq₀ => by
    by_contra hlt
    have hstrict : revenueEnvelope μ h q₀ < G q₀ := lt_of_not_ge hlt
    have hq₀0 : 0 < q₀ := lt_of_le_of_ne hq₀.1 fun h => by subst h; linarith [hEnv0, hG0]
    have hq₀M : q₀ < μ.real univ := lt_of_le_of_ne hq₀.2 fun h => by rw [h] at hstrict; linarith
    obtain ⟨a, b, haM, hbM, ha_lt, hb_gt, ha_eq, hb_eq, hgap⟩ :=
      exists_enclosing_eq_interval hM hcontEnv hG_cont.continuousOn (hEnv0.trans hG0.symm)
        (hEnvM.trans hGM.symm) hEnv_le_G ⟨hq₀0, hq₀M⟩ hstrict
    have hab : a < b := ha_lt.trans hb_gt
    have hloc : ∀ q ∈ Ioo a b, ∀ᶠ t in 𝓝 q, ψ t = ψ q := fun q hq => by
      have hqM : q ∈ Ioo 0 (μ.real univ) := ⟨haM.1.trans_lt hq.1, hq.2.trans_le hbM.2⟩
      have hvq : quantileValue μ h q ∈ Ioo 0 h := hμ.quantileValue_mem_Ioo hh hqM
      have hvq_lt : ∫ z in Ioi (quantileValue μ h q), virtualValue μ f z ∂μ <
          ∫ z in Ioi (quantileValue μ h q), φBar z ∂μ := by
        rw [hμ.setIntegral_Ioi_virtualValue_eq hvq.1.le, hG_eq _ (Ioo_subset_Icc_self hvq),
          hμ.measureReal_Ioi_quantileValue hh.le (Ioo_subset_Icc_self hqM), mul_comm]
        exact (le_upperConcaveEnvelope hRB (Ioo_subset_Icc_self hqM)).trans_lt (hgap q hq)
      obtain ⟨δ, hδ, hconst_v⟩ := hφ.locallyConstant_of_lt _ hvq hvq_lt
      have hV_ev : ∀ᶠ t in 𝓝 q,
          quantileValue μ h t ∈ Ioo 0 h ∩ Metric.ball (quantileValue μ h q) δ :=
        ((hμ.continuousOn_quantileValue hh.le).continuousAt (Icc_mem_nhds hqM.1 hqM.2)).eventually
          (Filter.inter_mem (Ioo_mem_nhds hvq.1 hvq.2) (Metric.ball_mem_nhds _ hδ))
      filter_upwards [Ioo_mem_nhds hqM.1 hqM.2, hV_ev] with t htM ⟨hvt, hball⟩
      simp only [ψ, indicator_of_mem htM, indicator_of_mem hqM]
      exact hconst_v _ (Ioo_subset_Ioc_self hvt)
        (by simpa only [Metric.mem_ball, Real.dist_eq] using hball)
    have hψ_lc : IsLocallyConstant fun q : Ioo a b => ψ q :=
      (IsLocallyConstant.iff_eventually_eq _).2 fun q =>
        continuous_subtypeVal.continuousAt.eventually (hloc q q.property)
    have hψ_const : ∀ q ∈ Ioo a b, ψ q = ψ q₀ :=
      have : PreconnectedSpace (Ioo a b) :=
        isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
      fun q hq => hψ_lc.apply_eq_of_preconnectedSpace ⟨q, hq⟩ ⟨q₀, ha_lt, hb_gt⟩
    have hG_seg : ∀ {r : ℝ}, a < r → r ≤ b → G r - G a = ψ q₀ * (r - a) := fun {r} har hrb => by
      rw [hdiff har.le, setIntegral_congr_fun measurableSet_Ioo fun t ht =>
        hψ_const t ⟨ht.1, ht.2.trans_le hrb⟩, setIntegral_const,
        Real.volume_real_Ioo_of_le har.le, smul_eq_mul, mul_comm]
    have hG_sec : G q₀ = revenueEnvelope μ h a +
        ((revenueEnvelope μ h b - revenueEnvelope μ h a) / (b - a)) * (q₀ - a) := by
      rw [ha_eq, hb_eq, hG_seg hab le_rfl, mul_div_cancel_right₀ _ (sub_pos.2 hab).ne']
      linarith [hG_seg ha_lt hb_gt.le]
    linarith [secant_le_concaveOn_inside hconcEnv haM hbM hab ⟨ha_lt.le, hb_gt.le⟩]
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
  exact rightSlope_eq_of_hasDerivWithinAt hconcEnv hq₀ hderiv_env.hasDerivWithinAt

end ContinuousIroning

/-! ### 3. Constructive discrete Myerson ironing (Exercise 13.3) -/

section DiscreteIroning

private theorem sum_prod_weight_apply_update_eq {ι M : Type*} {α : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ j, Fintype (α j)] [CommSemiring M]
    (w : ∀ j, α j → M) (hw : ∀ i, ∑ r : α i, w i r = 1)
    (F : ∀ i, (∀ j, α j) → α i → M) :
    (∑ k : ∀ j, α j, (∏ j, w j (k j)) * ∑ i, F i k (k i)) =
      ∑ i, ∑ k : ∀ j, α j, (∏ j, w j (k j)) *
        ∑ r : α i, w i r * F i (Function.update k i r) r := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hinv : Function.Involutive fun p : (∀ j, α j) × α i =>
      (Function.update p.1 i p.2, p.1 i) := fun p => by simp
  calc ∑ k : ∀ j, α j, (∏ j, w j (k j)) * F i k (k i)
      = ∑ p : (∀ j, α j) × α i, (∏ j, w j (p.1 j)) * w i p.2 * F i p.1 (p.1 i) := by
        simp only [Fintype.sum_prod_type, ← Finset.sum_mul, ← Finset.mul_sum, hw i, mul_one]
    _ = ∑ p : (∀ j, α j) × α i,
          (∏ j, w j (p.1 j)) * (w i p.2 * F i (Function.update p.1 i p.2) p.2) := by
        refine (Fintype.sum_equiv (Function.Involutive.toPerm _ hinv) _ _ fun p => ?_).symm
        simp only [Function.Involutive.coe_toPerm, Function.update_self,
          Finset.prod_apply_update_of_mem (Finset.mem_univ i) w]
        rw [← Finset.mul_prod_erase _ (fun j => w j (p.1 j)) (Finset.mem_univ i)]
        ac_rfl
    _ = _ := by simp only [Fintype.sum_prod_type]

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
  have hprob_nn : ∀ k : ∀ j, Fin (m j + 1), 0 ≤ ∏ j, (D j).prob (k j) := fun k =>
    Finset.prod_nonneg fun j _ => ((D j).prob_pos (k j)).le
  have hLHS_le : (∑ k : ∀ j, Fin (m j + 1), (∏ j, (D j).prob (k j)) * ∑ i, p' k i) ≤
      ∑ k : ∀ j, Fin (m j + 1), (∏ j, (D j).prob (k j)) *
        ∑ i, (D i).ironedVirtualValue (k i) * x' k i := by
    rw [sum_prod_weight_apply_update_eq (fun j => (D j).prob) (fun i => (D i).sum_prob)
        (fun i k _ => p' k i),
      sum_prod_weight_apply_update_eq (fun j => (D j).prob) (fun i => (D i).sum_prob)
        (fun i k r => (D i).ironedVirtualValue r * x' k i)]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left ?_ (hprob_nn k)
    simp_rw [← mul_assoc]
    exact ((D i).expectedPayment_le_expectedVirtualSurplus (hdsic i k) (hir i k)).trans
      ((hφ i).sum_virtualValue_mul_le ((hdsic i k).monotone (D i)))
  have hRHS_eq : (∑ k : ∀ j, Fin (m j + 1), (∏ j, (D j).prob (k j)) *
        ∑ i, (D i).envelopePayment (fun r => x (Function.update k i r) i) (k i)) =
      ∑ k : ∀ j, Fin (m j + 1), (∏ j, (D j).prob (k j)) *
        ∑ i, (D i).ironedVirtualValue (k i) * x k i := by
    rw [sum_prod_weight_apply_update_eq (fun j => (D j).prob) (fun i => (D i).sum_prob)
        (fun i k r => (D i).envelopePayment (fun s => x (Function.update k i s) i) r),
      sum_prod_weight_apply_update_eq (fun j => (D j).prob) (fun i => (D i).sum_prob)
        (fun i k r => (D i).ironedVirtualValue r * x k i)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
      congrArg ((∏ j, (D j).prob (k j)) * ·) ?_
    simp only [Function.update_idem]
    simp_rw [← mul_assoc]
    exact ((D i).expectedEnvelopePayment_eq_expectedVirtualSurplus _).trans
      ((hφ i).sum_virtualValue_mul_eq (hx_pool i k))
  rw [hRHS_eq]
  exact hLHS_le.trans (Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left ((hx_max k).2 _ (hx'_mem k)) (hprob_nn k))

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

private theorem myerson_integrable_update (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i))
    {x : (ι → ℝ) → ι → ℝ} (hmono : IsMonotone x)
    (hxm : ∀ i, Measurable fun v => x v i) (hx01 : ∀ v, 0 ≤ v → ∀ i, 0 ≤ x v i ∧ x v i ≤ 1)
    (i : ι) {z : ℝ} (hz : 0 ≤ z) :
    Integrable (fun w => x (Function.update w i z) i) (Measure.pi μ) ∧
      Integrable (fun w => myersonPayment x (Function.update w i z) i) (Measure.pi μ) := by
  have hae : ∀ᵐ w ∂Measure.pi μ, 0 ≤ w := ae_nonneg hμ
  have hupd : Measurable fun w : ι → ℝ => Function.update w i z := measurable_update_left
  refine ⟨Integrable.of_bound ((hxm i).comp hupd).aestronglyMeasurable 1 ?_,
    Integrable.of_bound
      ((measurable_myersonPayment i (hxm i)).comp hupd).aestronglyMeasurable z ?_⟩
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
`myerson x` satisfies the interim inequalities `InterimOptimal μ h (fun _ v => v)`. -/
theorem myerson_interimOptimal_id (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i))
    {x : (ι → ℝ) → ι → ℝ} (hmono : IsMonotone x)
    (hxm : ∀ i, Measurable fun v => x v i) (hx01 : ∀ v, 0 ≤ v → ∀ i, 0 ≤ x v i ∧ x v i ≤ 1) :
    (myerson x).InterimOptimal μ h (fun _ v => v) :=
  (myerson_isDSIC hmono).interimOptimal_id (fun i => (hμ i).ae_mem.mono fun _ hv => hv.1)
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

omit [DecidableEq ι] in
private theorem integrable_ironed_mul_ae (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i)) (i : ι)
    {y : (ι → ℝ) → ι → ℝ} (hy : Measurable fun v => y v i) {B : ℝ}
    (hB : ∀ᵐ v ∂Measure.pi μ, |y v i| ≤ B) :
    Integrable (fun v => ironedVirtualValue (μ i) (h i) (v i) * y v i) (Measure.pi μ) := by
  have hφi :=
    (hμ i).isIronedVirtualValue_ironedVirtualValue (hμ i).h_pos
  have hcomp : Integrable (fun v : ι → ℝ => ironedVirtualValue (μ i) (h i) (v i)) (Measure.pi μ) :=
    integrable_comp_eval hφi.integrable
  refine Integrable.mono' (hcomp.norm.mul_const B)
    ((hφi.measurable.comp (measurable_pi_apply i)).mul hy).aestronglyMeasurable ?_
  filter_upwards [hB] with v hv
  rw [norm_mul, Real.norm_eq_abs (y v i)]
  exact mul_le_mul_of_nonneg_left hv (norm_nonneg _)

private theorem integrable_ironed_mul_comp (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i))
    {M : Mechanism ι} {β : ι → ℝ → ℝ} (hM : M.InterimOptimal μ h β) (i : ι)
    (hx : Measurable fun v : ι → ℝ => M.allocation (fun j => β j (v j)) i) {B : ℝ}
    (hB : ∀ b, 0 ≤ b → |M.allocation b i| ≤ B) :
    Integrable (fun v => ironedVirtualValue (μ i) (h i) (v i) *
      M.allocation (fun j => β j (v j)) i) (Measure.pi μ) :=
  integrable_ironed_mul_ae hμ i hx
    ((ae_mem_box hμ).mono fun _ hv => hB _ fun j => hM.nonneg (hv j))

/-- **Expected revenue of any Bayes–Nash equilibrium (in particular any BIC direct mechanism) with
interim IR is at most its expected ironed virtual welfare** ([Myerson1981]). -/
theorem Mechanism.InterimOptimal.integral_sum_payment_le_ironed {M : Mechanism ι} {β : ι → ℝ → ℝ}
    (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i)) (hM : M.InterimOptimal μ h β)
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
  have hhi : 0 < h i := (hμ i).h_pos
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
    simp only [Function.update_self, Function.apply_update, Mechanism.interimAllocation,
      integral_const_mul]
  linarith

private theorem integral_sum_ironed_mul_le_myerson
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
    {y : (ι → ℝ) → ι → ℝ} (hy_ae : ∀ᵐ v ∂Measure.pi μ, y v ∈ X)
    (hym : ∀ i, Measurable fun v => y v i) :
    ∫ v, ∑ i, ironedVirtualValue (μ i) (h i) (v i) * y v i ∂Measure.pi μ ≤
      ∫ v, ∑ i, (myerson x).payment v i ∂Measure.pi μ := by
  have hφ : ∀ i, IsIronedVirtualValue (μ i) (f i) (h i) (ironedVirtualValue (μ i) (h i)) :=
    fun i => (hμ i).isIronedVirtualValue_ironedVirtualValue (hμ i).h_pos
  have hbound : ∀ z ∈ X, ∀ i, |z i| ≤ 1 := fun z hz i => by
    rw [abs_of_nonneg (hX z hz i).1]; exact (hX z hz i).2
  have hxB : ∀ v, 0 ≤ v → ∀ i, |x v i| ≤ 1 := fun v hv => hbound _ (hx_mem v hv)
  change _ ≤ ∫ v, ∑ i, myersonPayment x v i ∂Measure.pi μ
  rw [integral_sum_myersonPayment_eq_ironed hμ hφ hmono hxm hxB hpool]
  refine integral_mono_ae
    (integrable_finsetSum _ fun i _ =>
      integrable_ironed_mul_ae hμ i (hym i) (hy_ae.mono fun _ hv => hbound _ hv i))
    (integrable_finsetSum _ fun i _ =>
      integrable_ironed_mul hμ hφ i (hxm i) fun v hv => hxB v hv i) ?_
  have hae_pos : ∀ᵐ v ∂Measure.pi μ, ∀ i, 0 < v i :=
    ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval μ i).ae (hμ i).ae_pos
  filter_upwards [hy_ae, hae_pos] with v hv hvpos
  exact (hx_max v hvpos).2 _ hv

/-- **Unconditional Myerson (1981) optimal irregular auction theorem over all Bayes–Nash equilibria
and BIC mechanisms** ([Myerson1981]; [HartlineKarlin2007], §13.2.2, p. 337).

For independent (possibly irregular and asymmetric) valuation distributions `(μᵢ, fᵢ, hᵢ)` and
feasible set `X ⊆ [0, 1]^ι`, if `x` is a monotone, measurable, pooling-invariant allocation rule
maximizing constructed ironed virtual welfare `∑ᵢ ironedVirtualValue (μ i) (h i) (v i) * y i` over
`X` at every strictly positive profile `v`, then `myerson x` (which is DSIC, IR, BIC, and interim
IR) achieves at least the expected revenue of **every** Bayes–Nash equilibrium `(M, β)` (in
particular every BIC direct mechanism `β = fun _ v => v`) satisfying interim IR with allocations
in `X`. -/
theorem Mechanism.InterimOptimal.integral_sum_payment_le_ironed_myerson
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
    {M : Mechanism ι} {β : ι → ℝ → ℝ} (hM : M.InterimOptimal μ h β) (hIR : M.IsInterimIR μ h β)
    (hMX : ∀ b, 0 ≤ b → M.allocation b ∈ X)
    (hp : ∀ i, Integrable (fun v => M.payment (fun j => β j (v j)) i) (Measure.pi μ))
    (hMm : ∀ i, Measurable fun v : ι → ℝ => M.allocation (fun j => β j (v j)) i) :
    ∫ v, ∑ i, M.payment (fun j => β j (v j)) i ∂Measure.pi μ ≤
      ∫ v, ∑ i, (myerson x).payment v i ∂Measure.pi μ := by
  refine (hM.integral_sum_payment_le_ironed (B := 1) hμ hIR hp hMm fun b hb i => ?_).trans
    (integral_sum_ironed_mul_le_myerson hμ hX hx_max hmono hxm hx_mem hpool
      ((ae_mem_box hμ).mono fun _ hv => hMX _ fun j => hM.nonneg (hv j)) hMm)
  rw [abs_of_nonneg (hX _ (hMX b hb) i).1]
  exact (hX _ (hMX b hb) i).2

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
    fun i => (hμ i).isIronedVirtualValue_ironedVirtualValue (hμ i).h_pos
  refine (hM.integral_sum_payment_le_ironed (B := 1) hIR hμ hφ hMm fun v hv i => ?_).trans
    (integral_sum_ironed_mul_le_myerson hμ hX hx_max hmono hxm hx_mem hpool
      ((ae_nonneg hμ).mono fun _ hv => hMX _ hv) hMm)
  rw [abs_of_nonneg (hX _ (hMX v hv) i).1]
  exact (hX _ (hMX v hv) i).2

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
      ((hμ i).monotoneOn_ironedVirtualValue_Ioi (hμ i).h_pos) v₀

theorem measurable_ironedSellerReserveAllocation [Countable ι]
    (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i)) (v₀ : ℝ) (i : ι) :
    Measurable fun b => ironedSellerReserveAllocation μ h v₀ b i :=
  measurable_ironedAllocation (fun j => measurable_clampPosThreshold
    ((hμ j).isIronedVirtualValue_ironedVirtualValue (hμ j).h_pos).measurable
    v₀) i

theorem myerson_ironedSellerReserve_isDSIC [Finite ι]
    (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i)) (v₀ : ℝ) :
    (myerson (ironedSellerReserveAllocation μ h v₀)).IsDSIC :=
  myerson_isDSIC (isMonotone_ironedSellerReserveAllocation hμ v₀)

private theorem ironedSellerReserveAllocation_nonneg_le_one [Finite ι]
    (μ : ι → Measure ℝ) (h : ι → ℝ) (v₀ : ℝ) (b : ι → ℝ) (i : ι) :
    0 ≤ ironedSellerReserveAllocation μ h v₀ b i ∧
      ironedSellerReserveAllocation μ h v₀ b i ≤ 1 := by
  cases nonempty_fintype ι
  rcases (ironedSellerReserveAllocation_mem_singleItemFeasible μ h v₀ b).1 i with h0 | h1 <;>
    [rw [h0]; rw [h1]] <;> norm_num

theorem myerson_ironedSellerReserve_isIR [Finite ι] (μ : ι → Measure ℝ) (h : ι → ℝ) (v₀ : ℝ) :
    (myerson (ironedSellerReserveAllocation μ h v₀)).IsIR := by
  cases nonempty_fintype ι
  exact myerson_isIR fun b _ i => (ironedSellerReserveAllocation_nonneg_le_one μ h v₀ b i).1

theorem myerson_ironedSellerReserve_isNormalized (μ : ι → Measure ℝ) (h : ι → ℝ) (v₀ : ℝ) :
    (myerson (ironedSellerReserveAllocation μ h v₀)).IsNormalized :=
  myerson_isNormalized _

theorem myerson_ironedSellerReserve_interimOptimal_id [Fintype ι]
    (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i)) (v₀ : ℝ) :
    (myerson (ironedSellerReserveAllocation μ h v₀)).InterimOptimal μ h (fun _ v => v) :=
  myerson_interimOptimal_id hμ (isMonotone_ironedSellerReserveAllocation hμ v₀)
    (measurable_ironedSellerReserveAllocation hμ v₀)
    fun b _ i => ironedSellerReserveAllocation_nonneg_le_one μ h v₀ b i

theorem myerson_ironedSellerReserve_isInterimIR_id [Fintype ι]
    (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i)) (v₀ : ℝ) :
    (myerson (ironedSellerReserveAllocation μ h v₀)).IsInterimIR μ h (fun _ v => v) :=
  myerson_isInterimIR_id hμ (isMonotone_ironedSellerReserveAllocation hμ v₀)
    (measurable_ironedSellerReserveAllocation hμ v₀)
    fun b _ i => ironedSellerReserveAllocation_nonneg_le_one μ h v₀ b i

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

private theorem integral_profit_myerson_ironedSellerReserve_eq [Fintype ι]
    (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i)) (v₀ : ℝ) :
    Integrable (fun v => (∑ i, ironedVirtualValue (μ i) (h i) (v i) *
        ironedSellerReserveAllocation μ h v₀ v i) -
      v₀ * ∑ i, ironedSellerReserveAllocation μ h v₀ v i) (Measure.pi μ) ∧
      ∫ v, ((∑ i, (myerson (ironedSellerReserveAllocation μ h v₀)).payment v i) -
          v₀ * ∑ i, ironedSellerReserveAllocation μ h v₀ v i) ∂Measure.pi μ =
        ∫ v, ((∑ i, ironedVirtualValue (μ i) (h i) (v i) *
            ironedSellerReserveAllocation μ h v₀ v i) -
          v₀ * ∑ i, ironedSellerReserveAllocation μ h v₀ v i) ∂Measure.pi μ := by
  have hφ : ∀ i, IsIronedVirtualValue (μ i) (f i) (h i) (ironedVirtualValue (μ i) (h i)) :=
    fun i => (hμ i).isIronedVirtualValue_ironedVirtualValue (hμ i).h_pos
  have hB_I : ∀ v, 0 ≤ v → ∀ i, |ironedSellerReserveAllocation μ h v₀ v i| ≤ 1 := fun v _ i => by
    rcases (ironedSellerReserveAllocation_mem_singleItemFeasible μ h v₀ v).1 i with h0 | h1 <;>
      [simp [h0]; simp [h1]]
  have hIm := measurable_ironedSellerReserveAllocation hμ v₀
  have hc_I : Integrable (fun v => v₀ * ∑ i, ironedSellerReserveAllocation μ h v₀ v i)
      (Measure.pi μ) :=
    integrable_sellerCost v₀ hIm ((ae_nonneg hμ).mono fun v hv => hB_I v hv)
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

private theorem integral_profit_ironed_mul_le_sellerReserve [Fintype ι]
    (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i)) (v₀ : ℝ)
    {y : (ι → ℝ) → ι → ℝ} (hy_ae : ∀ᵐ v ∂Measure.pi μ, y v ∈ singleItemSimplex)
    (hym : ∀ i, Measurable fun v => y v i) :
    (∫ v, ∑ i, ironedVirtualValue (μ i) (h i) (v i) * y v i ∂Measure.pi μ) -
        ∫ v, v₀ * ∑ i, y v i ∂Measure.pi μ ≤
      ∫ v, ((∑ i, (myerson (ironedSellerReserveAllocation μ h v₀)).payment v i) -
        v₀ * ∑ i, ironedSellerReserveAllocation μ h v₀ v i) ∂Measure.pi μ := by
  have hc_y : Integrable (fun v => v₀ * ∑ i, y v i) (Measure.pi μ) :=
    integrable_sellerCost v₀ hym
      (hy_ae.mono fun _ hv => abs_le_one_of_mem_singleItemSimplex hv)
  have hint_ir_y : Integrable (fun v => ∑ i, ironedVirtualValue (μ i) (h i) (v i) * y v i)
      (Measure.pi μ) :=
    integrable_finsetSum _ fun i _ =>
      integrable_ironed_mul_ae hμ i (hym i)
        (hy_ae.mono fun _ hv => abs_le_one_of_mem_singleItemSimplex hv i)
  obtain ⟨hint_RHS, hRHS_eq⟩ := integral_profit_myerson_ironedSellerReserve_eq hμ v₀
  rw [hRHS_eq, ← integral_sub hint_ir_y hc_y]
  refine integral_mono_ae (hint_ir_y.sub hc_y) hint_RHS ?_
  have hae_pos : ∀ᵐ v ∂Measure.pi μ, ∀ i, 0 < v i :=
    ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval μ i).ae (hμ i).ae_pos
  filter_upwards [hy_ae, hae_pos] with v hv hvpos
  rw [sum_mul_sub_const_mul_sum, sum_mul_sub_const_mul_sum]
  exact clampPosThreshold_max_singleItem (φ := fun i => ironedVirtualValue (μ i) (h i)) v₀ hvpos hv

/-- **Unconditional single-item irregular optimal auction with seller reservation value `v₀`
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
theorem InterimOptimal.integral_profit_le_ironed_sellerReserve [Fintype ι]
    (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i)) (v₀ : ℝ)
    {M : Mechanism ι} {β : ι → ℝ → ℝ} (hM : M.InterimOptimal μ h β) (hIR : M.IsInterimIR μ h β)
    (hMX : ∀ b, 0 ≤ b → M.allocation b ∈ singleItemSimplex)
    (hp : ∀ i, Integrable (fun v => M.payment (fun j => β j (v j)) i) (Measure.pi μ))
    (hMm : ∀ i, Measurable fun v : ι → ℝ => M.allocation (fun j => β j (v j)) i) :
    ∫ v, ((∑ i, M.payment (fun j => β j (v j)) i) -
        v₀ * ∑ i, M.allocation (fun j => β j (v j)) i) ∂Measure.pi μ ≤
      ∫ v, ((∑ i, (myerson (ironedSellerReserveAllocation μ h v₀)).payment v i) -
        v₀ * ∑ i, ironedSellerReserveAllocation μ h v₀ v i) ∂Measure.pi μ := by
  have hB_M : ∀ b, 0 ≤ b → ∀ i, |M.allocation b i| ≤ 1 :=
    fun b hb => abs_le_one_of_mem_singleItemSimplex (hMX b hb)
  have hy_ae : ∀ᵐ v ∂Measure.pi μ, M.allocation (fun j => β j (v j)) ∈ singleItemSimplex :=
    (ae_mem_box hμ).mono fun _ hv => hMX _ fun j => hM.nonneg (hv j)
  have hc_M : Integrable (fun v => v₀ * ∑ i, M.allocation (fun j => β j (v j)) i)
      (Measure.pi μ) :=
    integrable_sellerCost v₀ hMm
      (hy_ae.mono fun _ hv => abs_le_one_of_mem_singleItemSimplex hv)
  rw [integral_sub (integrable_finsetSum _ fun i _ => hp i) hc_M]
  exact (sub_le_sub_right (hM.integral_sum_payment_le_ironed hμ hIR hp hMm hB_M) _).trans
    (integral_profit_ironed_mul_le_sellerReserve hμ v₀ hy_ae hMm)

/-- **Unconditional single-item irregular optimal auction with seller reservation value `v₀`
over all (possibly randomized) DSIC, IR mechanisms in `Vickrey.singleItemSimplex`** ([Myerson1981];
[HartlineKarlin2007], §13.1.2 p. 334 and Exercise 13.1 p. 360), superseding
`Vickrey.integral_profit_le_ironed_sellerReserve_of_isIronedVirtualValue`. -/
theorem integral_profit_le_ironed_sellerReserve [Fintype ι]
    (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i))
    (v₀ : ℝ) {M : Mechanism ι} (hM : M.IsDSIC) (hIR : M.IsIR)
    (hMX : ∀ v, 0 ≤ v → M.allocation v ∈ singleItemSimplex)
    (hMm : ∀ i, Measurable fun v => M.allocation v i) :
    ∫ v, ((∑ i, M.payment v i) - v₀ * ∑ i, M.allocation v i) ∂Measure.pi μ ≤
      ∫ v, ((∑ i, (myerson (ironedSellerReserveAllocation μ h v₀)).payment v i) -
        v₀ * ∑ i, ironedSellerReserveAllocation μ h v₀ v i) ∂Measure.pi μ := by
  have hφ : ∀ i, IsIronedVirtualValue (μ i) (f i) (h i) (ironedVirtualValue (μ i) (h i)) :=
    fun i => (hμ i).isIronedVirtualValue_ironedVirtualValue (hμ i).h_pos
  have hB_M : ∀ v, 0 ≤ v → ∀ i, |M.allocation v i| ≤ 1 :=
    fun v hv => abs_le_one_of_mem_singleItemSimplex (hMX v hv)
  have hy_ae : ∀ᵐ v ∂Measure.pi μ, M.allocation v ∈ singleItemSimplex :=
    (ae_nonneg hμ).mono fun _ hv => hMX _ hv
  have hc_M := integrable_sellerCost v₀ hMm
    (hy_ae.mono fun _ hv => abs_le_one_of_mem_singleItemSimplex hv)
  by_cases hp : Integrable (fun v => ∑ i, M.payment v i) (Measure.pi μ)
  · rw [integral_sub hp hc_M]
    exact (sub_le_sub_right (hM.integral_sum_payment_le_ironed hIR hμ hφ hMm hB_M) _).trans
      (integral_profit_ironed_mul_le_sellerReserve hμ v₀ hy_ae hMm)
  · have hnot_int : ¬ Integrable (fun v => (∑ i, M.payment v i) - v₀ * ∑ i, M.allocation v i)
        (Measure.pi μ) :=
      fun hsub => hp ((hsub.add hc_M).congr (Eventually.of_forall fun _ => sub_add_cancel _ _))
    have hae_pos : ∀ᵐ v ∂Measure.pi μ, ∀ i, 0 < v i :=
      ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval μ i).ae (hμ i).ae_pos
    obtain ⟨_, hRHS_eq⟩ := integral_profit_myerson_ironedSellerReserve_eq hμ v₀
    rw [integral_undef hnot_int, hRHS_eq]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hae_pos] with v hvpos
    rw [sum_mul_sub_const_mul_sum]
    have h0_mem : (0 : ι → ℝ) ∈ singleItemSimplex := ⟨fun _ => le_rfl, by simp⟩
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
theorem InterimOptimal.integral_sum_payment_le_ironed [Fintype ι]
    (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i))
    {M : Mechanism ι} {β : ι → ℝ → ℝ} (hM : M.InterimOptimal μ h β) (hIR : M.IsInterimIR μ h β)
    (hMX : ∀ b, 0 ≤ b → M.allocation b ∈ singleItemSimplex)
    (hp : ∀ i, Integrable (fun v => M.payment (fun j => β j (v j)) i) (Measure.pi μ))
    (hMm : ∀ i, Measurable fun v : ι → ℝ => M.allocation (fun j => β j (v j)) i) :
    ∫ v, ∑ i, M.payment (fun j => β j (v j)) i ∂Measure.pi μ ≤
      ∫ v, ∑ i, (myerson (ironedOptimalAllocation μ h)).payment v i ∂Measure.pi μ := by
  simpa only [zero_mul, sub_zero] using
    InterimOptimal.integral_profit_le_ironed_sellerReserve hμ 0 hM hIR hMX hp hMm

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
    integral_profit_le_ironed_sellerReserve hμ 0 hM hIR hMX hMm

end UnconditionalSingleItem

end Vickrey

end Cslib.GameTheory.SingleParameter


