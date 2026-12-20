/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import CslibFrontier.Foundations.Analysis.Complex.BorelCaratheodoryBall
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.CanonicalDecomposition
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Landau Local Logarithmic-Derivative Lemma via Blaschke Canonical Decomposition

This module proves Landau's local Borel–Carathéodory upper bound for `-Re(g' / g)` (retaining
explicit negative real-part terms `-m_z * Re((w - z)⁻¹)` from any finite collection `S` of
nearby zeros) and the companion norm upper bound `‖-g' / g‖` away from zeros, for any function
`g : ℂ → ℂ` analytic and bounded by `M` on a disk `Metric.ball s₀ R` (`0 < R`) with `g s₀ ≠ 0`.

Rather than constructing a global Hadamard factorization, the proof rescales to the unit disk,
isolates a zero-free circle `sphere 0 r₀` (`7 / 8 < r₀ < 15 / 16`), applies Mathlib's Blaschke
`MeromorphicOn.exists_ecanonicalDecomp` on `closedBall 0 r₀`, bounds inner zero counts and outer
Blaschke weights `r₀ ^ 2 - ‖z‖ ^ 2` via `ECanonicalDecomp.log_norm_eq` at the origin, and
controls the zero-free quotient `h` via `Complex.exists_continuousOn_eqOn_exp_comp`,
`Cslib.ForMathlib.Complex.borelCaratheodory_zero_closedBall`, and Cauchy's derivative estimate.

## Main results

* `Cslib.ForMathlib.Complex.re_neg_logDeriv_le_of_ball`:
  `(-deriv g w / g w).re ≤ 194 * Real.log (M / ‖g s₀‖) / R -
    ∑ z ∈ S, (analyticOrderNatAt g z : ℝ) * ((w - z)⁻¹).re`
  for `w ∈ closedBall s₀ (5 / 8 * R)`, when all zeros of `g` in `ball s₀ (3 / 4 * R)` satisfy
  `z.re < w.re`.
* `Cslib.ForMathlib.Complex.norm_neg_logDeriv_le_of_ball`:
  `‖-deriv g w / g w‖ ≤ 201 * Real.log (M / ‖g s₀‖) / δ` when `0 < δ ≤ R` and all zeros of `g`
  in `ball s₀ (3 / 4 * R)` satisfy `δ ≤ ‖w - z‖` for `w ∈ closedBall s₀ (5 / 8 * R)`.
-/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Cslib.ForMathlib.Complex

open _root_.Complex Finset Metric
open scoped BigOperators Topology ComplexConjugate

/-! ### Local divisor, Blaschke canonical factorization, and quotient bounds -/

section CanonicalLocal

private lemma re_inv_sub_pos {s ρ : ℂ} (h : ρ.re < s.re) : 0 < ((s - ρ)⁻¹).re := by
  rw [Complex.inv_re, Complex.sub_re]
  exact div_pos (sub_pos.mpr h) (Complex.normSq_pos.mpr fun heq =>
    h.ne (sub_eq_zero.mp (congrArg Complex.re heq)).symm)

private lemma analyticOrderAt_ne_top_ball {g : ℂ → ℂ} (hg_an : AnalyticOnNhd ℂ g (ball 0 1))
    (hg0 : g 0 ≠ 0) {z : ℂ} (hz : z ∈ ball 0 1) : analyticOrderAt g z ≠ ⊤ :=
  hg_an.analyticOrderAt_ne_top_of_isPreconnected (convex_ball 0 1).isPreconnected
    (mem_ball_self zero_lt_one) hz <| by
    rw [(hg_an 0 (mem_ball_self zero_lt_one)).analyticOrderAt_eq_zero.2 hg0]
    exact ENat.zero_ne_top

private lemma divisor_ball_eq_analyticOrderNatAt {g : ℂ → ℂ}
    (hg_an : AnalyticOnNhd ℂ g (ball 0 1)) (hg0 : g 0 ≠ 0)
    {r₀ : ℝ} (hr₀ : r₀ ∈ Set.Ioo 0 1) {z : ℂ} (hz : z ∈ ball 0 r₀) :
    MeromorphicOn.divisor g (ball 0 r₀) z = (analyticOrderNatAt g z : ℤ) := by
  have hz1 := ball_subset_ball hr₀.2.le hz
  rw [(hg_an.mono (ball_subset_ball hr₀.2.le)).meromorphicOn.divisor_apply hz,
    (hg_an z hz1).meromorphicOrderAt_eq,
    ← Nat.cast_analyticOrderNatAt (analyticOrderAt_ne_top_ball hg_an hg0 hz1)]
  rfl

private lemma analyticOrderNatAt_ne_zero_iff {g : ℂ → ℂ}
    (hg_an : AnalyticOnNhd ℂ g (ball 0 1)) (hg0 : g 0 ≠ 0) {z : ℂ} (hz : z ∈ ball 0 1) :
    analyticOrderNatAt g z ≠ 0 ↔ g z = 0 := by
  rw [ne_eq, ← Nat.cast_eq_zero (R := ℕ∞),
    Nat.cast_analyticOrderNatAt (analyticOrderAt_ne_top_ball hg_an hg0 hz),
    (hg_an z hz).analyticOrderAt_eq_zero, not_not]

private lemma mem_T_spec {g : ℂ → ℂ} (hg_an : AnalyticOnNhd ℂ g (ball 0 1)) (hg0 : g 0 ≠ 0)
    {r₀ : ℝ} (hr₀ : r₀ ∈ Set.Ioo (0 : ℝ) 1) {T : Finset ℂ}
    (hT : (T : Set ℂ) = (MeromorphicOn.divisor g (ball 0 r₀)).support)
    {i : ℂ} (hi : i ∈ T) :
    i ∈ ball (0 : ℂ) r₀ ∧ g i = 0 ∧ i ≠ 0 := by
  have hi_sup : i ∈ (MeromorphicOn.divisor g (ball 0 r₀)).support := hT ▸ hi
  have hi_ball := (MeromorphicOn.divisor g (ball 0 r₀)).supportWithinDomain hi_sup
  have hgi0 := (analyticOrderNatAt_ne_zero_iff hg_an hg0 (ball_subset_ball hr₀.2.le hi_ball)).mp <|
    by rwa [Function.mem_support, divisor_ball_eq_analyticOrderNatAt hg_an hg0 hr₀ hi_ball,
      Nat.cast_ne_zero] at hi_sup
  exact ⟨hi_ball, hgi0, fun h0 => hg0 (h0 ▸ hgi0)⟩

private lemma exists_good_radius_ball {g : ℂ → ℂ}
    (hg_diff : DifferentiableOn ℂ g (ball 0 1)) (hg0 : g 0 ≠ 0) :
    ∃ r₀ ∈ Set.Ioo (7 / 8 : ℝ) (15 / 16), ∀ z ∈ sphere (0 : ℂ) r₀, g z ≠ 0 := by
  have hg_an := hg_diff.analyticOnNhd isOpen_ball
  have hmer : MeromorphicOn g (closedBall (0 : ℂ) (31 / 32)) :=
    (hg_an.mono (closedBall_subset_ball (by norm_num))).meromorphicOn
  have hZ_sub : {z ∈ closedBall (0 : ℂ) (15 / 16) | g z = 0} ⊆
      (MeromorphicOn.divisor g (ball (0 : ℂ) (31 / 32))).support := fun z hz => by
    have hz_ball : z ∈ ball (0 : ℂ) (31 / 32) := closedBall_subset_ball (by norm_num) hz.1
    rw [Function.mem_support, divisor_ball_eq_analyticOrderNatAt hg_an hg0 (by norm_num) hz_ball,
      Nat.cast_ne_zero]
    exact (analyticOrderNatAt_ne_zero_iff hg_an hg0
      (ball_subset_ball (by norm_num) hz_ball)).mpr hz.2
  obtain ⟨r₀, hr₀_mem, hr₀_not⟩ := ((Set.Ioo_infinite (by norm_num : (7 / 8 : ℝ) < 15 / 16)).sdiff
    ((hmer.divisor_ball_support_finite.subset hZ_sub).image norm)).nonempty
  exact ⟨r₀, hr₀_mem, fun z hz hgz => hr₀_not ⟨z, ⟨mem_closedBall_zero_iff.mpr
    (mem_sphere_zero_iff_norm.mp hz ▸ hr₀_mem.2.le), hgz⟩, mem_sphere_zero_iff_norm.mp hz⟩⟩

private lemma divisor_sphere_zero_of_ne_zero {g : ℂ → ℂ} (hg_an : AnalyticOnNhd ℂ g (ball 0 1))
    {r₀ : ℝ} (hr₀ : r₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hnozero : ∀ z ∈ sphere (0 : ℂ) r₀, g z ≠ 0) (i : ℂ) :
    MeromorphicOn.divisor g (sphere (0 : ℂ) r₀) i = 0 := by
  by_cases hi : i ∈ sphere (0 : ℂ) r₀
  · have hi1 : i ∈ ball 0 1 := closedBall_subset_ball hr₀.2 (sphere_subset_closedBall hi)
    have hmer : MeromorphicOn g (sphere (0 : ℂ) r₀) :=
      (hg_an.mono (sphere_subset_closedBall.trans (closedBall_subset_ball hr₀.2))).meromorphicOn
    simp [hmer.divisor_apply hi, (hg_an i hi1).meromorphicOrderAt_eq,
      (hg_an i hi1).analyticOrderAt_eq_zero.2 (hnozero i hi)]
  · exact Function.notMem_support.mp fun h0 =>
      hi ((MeromorphicOn.divisor g (sphere 0 r₀)).supportWithinDomain h0)

private lemma canonical_log_norm_eq {g h : ℂ → ℂ} {r₀ : ℝ}
    (hg_an : AnalyticOnNhd ℂ g (ball 0 1)) (hr₀ : r₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hnozero : ∀ z ∈ sphere (0 : ℂ) r₀, g z ≠ 0) (D : Complex.ECanonicalDecomp g h r₀)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) r₀) (hgz : g z ≠ 0) :
    Real.log ‖h z‖ =
      (∑ᶠ i, (MeromorphicOn.divisor g (ball 0 r₀) i : ℝ) *
        Real.log ‖Complex.canonicalFactor r₀ i z‖) + Real.log ‖g z‖ := by
  have hz1 := closedBall_subset_ball hr₀.2 hz
  have hord : meromorphicOrderAt g z = 0 := by
    rw [(hg_an z hz1).meromorphicOrderAt_eq, (hg_an z hz1).analyticOrderAt_eq_zero.2 hgz]
    rfl
  simpa only [divisor_sphere_zero_of_ne_zero hg_an hr₀ hnozero, Int.cast_zero, zero_mul,
    finsum_zero, sub_zero, (hg_an z hz1).meromorphicTrailingCoeffAt_of_ne_zero hgz] using
    D.log_norm_eq hz hord hr₀.1

private lemma canonical_sphere_norm_le {g h : ℂ → ℂ} {r₀ M : ℝ}
    (hg_an : AnalyticOnNhd ℂ g (ball 0 1)) (hr₀ : r₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hnozero : ∀ z ∈ sphere (0 : ℂ) r₀, g z ≠ 0) (hg_bd : ∀ z ∈ ball 0 1, ‖g z‖ ≤ M)
    (D : Complex.ECanonicalDecomp g h r₀) {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) r₀) :
    ‖h w‖ ≤ M := by
  have hdiff_on : DiffContOnCl ℂ h (ball 0 r₀) :=
    ⟨D.analyticOnNhd.differentiableOn.mono ball_subset_closedBall,
      D.analyticOnNhd.continuousOn.mono (by simp [closure_ball _ hr₀.1.ne'])⟩
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff_on (fun z hz => ?_)
    (closure_ball (0 : ℂ) hr₀.1.ne' ▸ hw)
  rw [frontier_ball (0 : ℂ) hr₀.1.ne'] at hz
  have hz_cb := sphere_subset_closedBall hz
  have hlog := canonical_log_norm_eq hg_an hr₀ hnozero D hz_cb (hnozero z hz)
  have hcan : (∑ᶠ i, (MeromorphicOn.divisor g (ball 0 r₀) i : ℝ) *
      Real.log ‖Complex.canonicalFactor r₀ i z‖) = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun i => by
      by_cases hi : i ∈ ball (0 : ℂ) r₀
      · rw [Complex.norm_canonicalFactor_eval_circle_eq_one hi hz, Real.log_one, mul_zero]
      · simp only [Function.notMem_support.mp fun h =>
          hi ((MeromorphicOn.divisor g (ball 0 r₀)).supportWithinDomain h), Int.cast_zero, zero_mul]
  rw [hcan, zero_add] at hlog
  rw [Real.log_injOn_pos (norm_pos_iff.mpr (D.ne_zero z hz_cb))
    (norm_pos_iff.mpr (hnozero z hz)) hlog]
  exact hg_bd z (closedBall_subset_ball hr₀.2 hz_cb)

private lemma canonical_origin_sum_eq {g h : ℂ → ℂ} {r₀ : ℝ}
    (hg_an : AnalyticOnNhd ℂ g (ball 0 1)) (hg0 : g 0 ≠ 0) (hr₀ : r₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hnozero : ∀ z ∈ sphere (0 : ℂ) r₀, g z ≠ 0) (D : Complex.ECanonicalDecomp g h r₀)
    (T : Finset ℂ) (hT : (T : Set ℂ) = (MeromorphicOn.divisor g (ball 0 r₀)).support) :
    (∑ i ∈ T, (analyticOrderNatAt g i : ℝ) * Real.log (r₀ / ‖i‖) =
        Real.log ‖h 0‖ - Real.log ‖g 0‖) ∧
      ‖g 0‖ ≤ ‖h 0‖ := by
  have h0_cb : (0 : ℂ) ∈ closedBall 0 r₀ := mem_closedBall_self hr₀.1.le
  have hlog := canonical_log_norm_eq hg_an hr₀ hnozero D h0_cb hg0
  have hfin_eq : (∑ᶠ i, (MeromorphicOn.divisor g (ball 0 r₀) i : ℝ) *
      Real.log ‖Complex.canonicalFactor r₀ i 0‖) =
      ∑ i ∈ T, (analyticOrderNatAt g i : ℝ) * Real.log (r₀ / ‖i‖) := by
    rw [finsum_eq_sum_of_support_subset (s := T) _ fun i hi =>
      hT ▸ Function.mem_support.mpr fun h0 => hi (by simp [h0])]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hi_ball, _, hi0⟩ := mem_T_spec hg_an hg0 hr₀ hT hi
    rw [divisor_ball_eq_analyticOrderNatAt hg_an hg0 hr₀ hi_ball, Complex.canonicalFactor_apply,
      mul_zero, sub_zero, zero_sub, norm_div, norm_mul, norm_neg, Complex.norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀.1]
    congr 2
    field_simp [hr₀.1.ne', norm_ne_zero_iff.mpr hi0]
  have hsum_nn : 0 ≤ ∑ i ∈ T, (analyticOrderNatAt g i : ℝ) * Real.log (r₀ / ‖i‖) :=
    Finset.sum_nonneg fun i hi => by
      obtain ⟨hi_ball, _, hi0⟩ := mem_T_spec hg_an hg0 hr₀ hT hi
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg
        ((one_le_div (norm_pos_iff.mpr hi0)).mpr (mem_ball_zero_iff.mp hi_ball).le))
  exact ⟨by linarith, (Real.log_le_log_iff (norm_pos_iff.mpr hg0)
    (norm_pos_iff.mpr (D.ne_zero 0 h0_cb))).mp (by linarith)⟩

private lemma exists_canonical_on_good_radius {g : ℂ → ℂ} {M : ℝ}
    (hg_diff : DifferentiableOn ℂ g (ball 0 1)) (hg0 : g 0 ≠ 0)
    (hg_bd : ∀ z ∈ ball 0 1, ‖g z‖ ≤ M) :
    ∃ (r₀ : ℝ) (h : ℂ → ℂ) (_ : Complex.ECanonicalDecomp g h r₀) (T : Finset ℂ),
      r₀ ∈ Set.Ioo (7 / 8 : ℝ) (15 / 16) ∧
      (T : Set ℂ) = (MeromorphicOn.divisor g (ball 0 r₀)).support ∧
      (∀ z ∈ sphere (0 : ℂ) r₀, g z ≠ 0) ∧
      (∀ w ∈ closedBall (0 : ℂ) r₀, ‖h w‖ ≤ M) ∧
      ‖g 0‖ ≤ ‖h 0‖ ∧
      ∑ i ∈ T, (analyticOrderNatAt g i : ℝ) * Real.log (r₀ / ‖i‖) ≤ Real.log (M / ‖g 0‖) := by
  have hg_an := hg_diff.analyticOnNhd isOpen_ball
  obtain ⟨r₀, hr₀_mem, hnozero⟩ := exists_good_radius_ball hg_diff hg0
  have hr₀_01 : r₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hr₀_mem.1], by linarith [hr₀_mem.2]⟩
  obtain ⟨h, D⟩ :=
    (hg_an.mono (closedBall_subset_ball hr₀_01.2)).meromorphicOn.exists_ecanonicalDecomp
    fun u => by
      have hu1 := closedBall_subset_ball hr₀_01.2 u.property
      simp [(hg_an u hu1).meromorphicOrderAt_eq, analyticOrderAt_ne_top_ball hg_an hg0 hu1]
  lift (MeromorphicOn.divisor g (ball 0 r₀)).support to Finset ℂ
    using D.meromorphicOn.divisor_ball_support_finite with T hT
  have hcb_bd : ∀ w ∈ closedBall (0 : ℂ) r₀, ‖h w‖ ≤ M := fun w hw =>
    canonical_sphere_norm_le hg_an hr₀_01 hnozero hg_bd D hw
  obtain ⟨hsum_eq, h0_ge⟩ := canonical_origin_sum_eq hg_an hg0 hr₀_01 hnozero D T hT
  have hM0 : 0 < M := lt_of_lt_of_le (norm_pos_iff.mpr hg0) (hg_bd 0 (mem_ball_self zero_lt_one))
  have hlog_le : Real.log ‖h 0‖ - Real.log ‖g 0‖ ≤ Real.log (M / ‖g 0‖) := by
    rw [Real.log_div hM0.ne' (norm_ne_zero_iff.mpr hg0)]
    linarith [Real.log_le_log (norm_pos_iff.mpr (D.ne_zero 0 (mem_closedBall_self hr₀_01.1.le)))
      (hcb_bd 0 (mem_closedBall_self hr₀_01.1.le))]
  exact ⟨r₀, h, D, T, hr₀_mem, hT, hnozero, hcb_bd, h0_ge, hsum_eq ▸ hlog_le⟩

private lemma canonical_zero_sum_bounds {g : ℂ → ℂ} {r₀ L₀ : ℝ}
    (hg_an : AnalyticOnNhd ℂ g (ball 0 1)) (hg0 : g 0 ≠ 0)
    (hr₀ : r₀ ∈ Set.Ioo (7 / 8 : ℝ) (15 / 16))
    {T : Finset ℂ} (hT : (T : Set ℂ) = (MeromorphicOn.divisor g (ball 0 r₀)).support)
    (hsum : ∑ i ∈ T, (analyticOrderNatAt g i : ℝ) * Real.log (r₀ / ‖i‖) ≤ L₀) :
    (∑ i ∈ T.filter (fun z => ‖z‖ < 3 / 4), (analyticOrderNatAt g i : ℝ) ≤ 7 * L₀) ∧
      (∑ i ∈ T.filter (fun z => 3 / 4 ≤ ‖z‖),
        (analyticOrderNatAt g i : ℝ) * (r₀ ^ 2 - ‖i‖ ^ 2) ≤ 2 * L₀) := by
  have hr₀_01 : r₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hr₀.1], by linarith [hr₀.2]⟩
  have hsub_le : ∀ {p : ℂ → Prop} [DecidablePred p],
      ∑ i ∈ T.filter p, (analyticOrderNatAt g i : ℝ) * Real.log (r₀ / ‖i‖) ≤ L₀ := fun {_} _ =>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i hi _ => by
      obtain ⟨hi_ball, _, hi0⟩ := mem_T_spec hg_an hg0 hr₀_01 hT hi
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg
        ((one_le_div (norm_pos_iff.mpr hi0)).mpr (mem_ball_zero_iff.mp hi_ball).le))).trans hsum
  have hlog76 : (1 / 7 : ℝ) ≤ Real.log (7 / 6) := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 7 / 6)]
  refine ⟨?_, ?_⟩
  · refine le_trans ?_
      (mul_le_mul_of_nonneg_left (hsub_le (p := fun z => ‖z‖ < 3 / 4)) (by norm_num))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi_mem := Finset.mem_filter.mp hi
    obtain ⟨_, _, hi0⟩ := mem_T_spec hg_an hg0 hr₀_01 hT hi_mem.1
    have hlog_ge : (1 / 7 : ℝ) ≤ Real.log (r₀ / ‖i‖) :=
      hlog76.trans <| Real.log_le_log (by norm_num)
      ((le_div_iff₀ (norm_pos_iff.mpr hi0)).mpr (by nlinarith [hi_mem.2, hr₀.1]))
    nlinarith [show (0 : ℝ) ≤ (analyticOrderNatAt g i : ℝ) from Nat.cast_nonneg _]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (hsub_le (p := fun z => 3 / 4 ≤ ‖z‖)) zero_le_two)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi_mem := Finset.mem_filter.mp hi
    have hi_lt := mem_ball_zero_iff.mp (mem_T_spec hg_an hg0 hr₀_01 hT hi_mem.1).1
    have hi_pos : 0 < ‖i‖ := by linarith [hi_mem.2]
    have h1_sub : 1 - ‖i‖ / r₀ ≤ Real.log (r₀ / ‖i‖) := by
      simpa only [inv_div] using Real.one_sub_inv_le_log_of_pos (div_pos hr₀_01.1 hi_pos)
    have hr_sub : r₀ - ‖i‖ ≤ r₀ * Real.log (r₀ / ‖i‖) := by
      have := mul_le_mul_of_nonneg_left h1_sub hr₀_01.1.le
      rwa [mul_sub, mul_one, mul_div_cancel₀ _ hr₀_01.1.ne'] at this
    have hlog_nn := Real.log_nonneg ((one_le_div hi_pos).mpr hi_lt.le)
    have hdiff_sq : r₀ ^ 2 - ‖i‖ ^ 2 ≤ 2 * Real.log (r₀ / ‖i‖) := by
      nlinarith [show r₀ ^ 2 - ‖i‖ ^ 2 = (r₀ + ‖i‖) * (r₀ - ‖i‖) by ring, hr₀.2, hr₀_01.2]
    nlinarith [show (0 : ℝ) ≤ (analyticOrderNatAt g i : ℝ) from Nat.cast_nonneg _]

private lemma norm_logDeriv_h_le {g h : ℂ → ℂ} {r₀ M : ℝ}
    (hg0 : g 0 ≠ 0) (hr₀ : r₀ ∈ Set.Ioo (7 / 8 : ℝ) (15 / 16))
    (hh_an : AnalyticOnNhd ℂ h (closedBall 0 r₀)) (hh_nz : ∀ w ∈ closedBall 0 r₀, h w ≠ 0)
    (hh_bd : ∀ w ∈ closedBall 0 r₀, ‖h w‖ ≤ M) (h0_ge : ‖g 0‖ ≤ ‖h 0‖)
    {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) (5 / 8)) :
    ‖deriv h w / h w‖ ≤ 96 * Real.log (M / ‖g 0‖) := by
  have hr₀_pos : 0 < r₀ := by linarith [hr₀.1]
  have hsc : IsSimplyConnected (ball (0 : ℂ) r₀) :=
    @SimplyConnectedSpace.ofContractible _ _
      ((convex_ball (0 : ℂ) r₀).contractibleSpace ⟨0, mem_ball_self hr₀_pos⟩)
  obtain ⟨L₀, hL₀_cont, hL₀_exp⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_ball
    (hh_an.continuousOn.mono ball_subset_closedBall)
    (fun ⟨z, hz, hhz⟩ => hh_nz z (ball_subset_closedBall hz) hhz)
  let L : ℂ → ℂ := fun z => L₀ z - L₀ 0
  have hL_deriv : ∀ z ∈ ball 0 r₀, HasDerivAt L (deriv h z / h z) z := fun z hz => by
    have hL₀_at := (Complex.hasDerivAt_exp (L₀ z)).of_comp_left
      (hL₀_cont.continuousAt (isOpen_ball.mem_nhds hz))
      (hh_an z (ball_subset_closedBall hz)).differentiableAt.hasDerivAt (Complex.exp_ne_zero _)
      (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨ball 0 r₀, isOpen_ball.mem_nhds hz, fun _ hu => hL₀_exp hu⟩)
    have hexp : Complex.exp (L₀ z) = h z := hL₀_exp hz
    simpa only [L, hexp] using hL₀_at.sub_const (L₀ 0)
  have hL_diff : DifferentiableOn ℂ L (ball 0 r₀) := fun z hz =>
    (hL_deriv z hz).differentiableAt.differentiableWithinAt
  have hL_re : ∀ z ∈ ball 0 r₀, (L z).re ≤ Real.log (M / ‖g 0‖) := fun z hz => by
    have h1 : Complex.exp (L₀ z) = h z := hL₀_exp hz
    have h2 : Complex.exp (L₀ 0) = h 0 := hL₀_exp (mem_ball_self hr₀_pos)
    have hnorm_exp : Real.exp (L z).re = ‖h z‖ / ‖h 0‖ := by
      rw [← Complex.norm_exp, Complex.exp_sub, h1, h2, norm_div]
    rw [← Real.log_exp (L z).re]
    exact Real.log_le_log (Real.exp_pos _) <| hnorm_exp.trans_le <|
      div_le_div₀ ((norm_nonneg _).trans (hh_bd 0 (mem_closedBall_self hr₀_pos.le)))
        (hh_bd z (ball_subset_closedBall hz)) (norm_pos_iff.mpr hg0) h0_ge
  have hL_34 : ∀ z ∈ closedBall (0 : ℂ) (3 / 4), ‖L z‖ ≤ 12 * Real.log (M / ‖g 0‖) := fun z hz => by
    have hbc := borelCaratheodory_zero_closedBall hL_diff (by norm_num : (0 : ℝ) ≤ 3 / 4)
      (by linarith [hr₀.1]) (sub_self (L₀ 0)) hL_re (by simpa using hz)
    have hlog_nn : 0 ≤ Real.log (M / ‖g 0‖) :=
      Real.log_nonneg ((one_le_div (norm_pos_iff.mpr hg0)).mpr
        (h0_ge.trans (hh_bd 0 (mem_closedBall_self hr₀_pos.le))))
    exact (hbc.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num : (0 : ℝ) < 1 / 8)
      (by linarith [hr₀.1]))).trans_eq (by ring)
  have hsub_cb : closedBall w (1 / 8) ⊆ closedBall (0 : ℂ) (3 / 4) :=
    closedBall_subset_closedBall'
      (by rw [dist_zero_right]; linarith [mem_closedBall_zero_iff.mp hw])
  have hsub_open : closedBall w (1 / 8) ⊆ ball (0 : ℂ) r₀ :=
    hsub_cb.trans (closedBall_subset_ball (by linarith [hr₀.1]))
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 8)
    ⟨hL_diff.mono (ball_subset_closedBall.trans hsub_open),
      (hL_diff.mono hsub_open).continuousOn.mono closure_ball_subset_closedBall⟩
    fun z hz => hL_34 z (hsub_cb (sphere_subset_closedBall hz))
  rw [(hL_deriv w (hsub_open (mem_closedBall_self (by norm_num)))).deriv] at hcauchy
  exact hcauchy.trans_eq (by ring)

end CanonicalLocal

/-! ### Logarithmic-derivative decomposition and Blaschke bounds -/

section BlaschkeBounds

private lemma norm_sq_sub_conj_mul_ge {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (i w : ℂ) :
    r₀ ^ 2 - ‖i‖ * ‖w‖ ≤ ‖(r₀ : ℂ) ^ 2 - starRingEnd ℂ i * w‖ := by
  have h := norm_sub_norm_le ((r₀ : ℂ) ^ 2) (starRingEnd ℂ i * w)
  rw [Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr₀, norm_mul,
    Complex.norm_conj] at h
  linarith

private lemma logDeriv_canonicalFactor_eq {r₀ : ℝ} (hr₀ : 0 < r₀) {i w : ℂ}
    (hi : i ∈ ball (0 : ℂ) r₀) (hw : w ∈ closedBall (0 : ℂ) r₀) (hwi : w ≠ i) :
    logDeriv (Complex.canonicalFactor r₀ i) w =
      -((w - i)⁻¹ + starRingEnd ℂ i / ((r₀ : ℂ) ^ 2 - starRingEnd ℂ i * w)) := by
  have hnum_ne : (r₀ : ℂ) ^ 2 - starRingEnd ℂ i * w ≠ 0 := norm_ne_zero_iff.mp <| by
    nlinarith [norm_sq_sub_conj_mul_ge hr₀.le i w, mem_ball_zero_iff.mp hi,
      mem_closedBall_zero_iff.mp hw, norm_nonneg i, norm_nonneg w]
  have hden_ne : (r₀ : ℂ) * (w - i) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hr₀.ne') (sub_ne_zero.mpr hwi)
  have hnum_d : HasDerivAt (fun z : ℂ => (r₀ : ℂ) ^ 2 - starRingEnd ℂ i * z)
      (-starRingEnd ℂ i) w := by
    simpa using ((hasDerivAt_id w).const_mul (starRingEnd ℂ i)).const_sub ((r₀ : ℂ) ^ 2)
  have hden_d : HasDerivAt (fun z : ℂ => (r₀ : ℂ) * (z - i)) (r₀ : ℂ) w := by
    simpa using ((hasDerivAt_id w).sub_const i).const_mul (r₀ : ℂ)
  rw [show Complex.canonicalFactor r₀ i =
      fun z : ℂ => ((r₀ : ℂ) ^ 2 - starRingEnd ℂ i * z) / ((r₀ : ℂ) * (z - i)) from
      funext (Complex.canonicalFactor_apply r₀ i),
    logDeriv_fun_div w hnum_ne hden_ne hnum_d.differentiableAt hden_d.differentiableAt,
    logDeriv_apply, logDeriv_apply, hnum_d.deriv, hden_d.deriv]
  field_simp [hnum_ne, sub_ne_zero.mpr hwi, Complex.ofReal_ne_zero.mpr hr₀.ne']
  ring

private lemma neg_logDeriv_eq_of_decomp {g h : ℂ → ℂ} {r₀ : ℝ}
    (hg_an : AnalyticOnNhd ℂ g (ball 0 1)) (hg0 : g 0 ≠ 0) (hr₀ : r₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hnozero : ∀ z ∈ sphere (0 : ℂ) r₀, g z ≠ 0)
    (D : Complex.ECanonicalDecomp g h r₀) (T : Finset ℂ)
    (hT : (T : Set ℂ) = (MeromorphicOn.divisor g (ball 0 r₀)).support)
    {w : ℂ} (hw_ball : w ∈ ball (0 : ℂ) r₀) (hgw : g w ≠ 0) :
    -deriv g w / g w =
      -(∑ i ∈ T, (analyticOrderNatAt g i : ℂ) *
          ((w - i)⁻¹ + starRingEnd ℂ i / ((r₀ : ℂ) ^ 2 - starRingEnd ℂ i * w))) -
        deriv h w / h w := by
  let B : ℂ → ℂ := fun z =>
    (∏ i ∈ T, (Complex.canonicalFactor r₀ i z) ^ (-(analyticOrderNatAt g i : ℤ))) * h z
  have hT_mem : ∀ i ∈ T, i ∈ ball (0 : ℂ) r₀ ∧ i ≠ w := fun i hi => by
    obtain ⟨hi_ball, hgi0, _⟩ := mem_T_spec hg_an hg0 hr₀ hT hi
    exact ⟨hi_ball, fun heq => hgw (heq ▸ hgi0)⟩
  have hcf_ne : ∀ i ∈ T, Complex.canonicalFactor r₀ i w ≠ 0 := fun i hi =>
    Complex.canonicalFactor_ne_zero (hT_mem i hi).1 (ball_subset_closedBall hw_ball)
      (hT_mem i hi).2.symm
  have hcf_an : ∀ i ∈ T, AnalyticAt ℂ (Complex.canonicalFactor r₀ i) w := fun i hi =>
    Complex.analyticOnNhd_canonicalFactor r₀ i w (hT_mem i hi).2.symm
  have hprod_an : AnalyticAt ℂ (fun z =>
      ∏ i ∈ T, (Complex.canonicalFactor r₀ i z) ^ (-(analyticOrderNatAt g i : ℤ))) w :=
    Finset.analyticAt_fun_prod T fun i hi => (hcf_an i hi).zpow (hcf_ne i hi)
  have hh_an : AnalyticAt ℂ h w := D.analyticOnNhd w (ball_subset_closedBall hw_ball)
  have hev_ne : g =ᶠ[𝓝[≠] w] B := by
    have hdiv_sph : MeromorphicOn.divisor g (sphere 0 r₀) = 0 := by
      ext i
      exact divisor_sphere_zero_of_ne_zero hg_an hr₀ hnozero i
    have hsupp : Function.mulSupport (fun u =>
        (Complex.canonicalFactor r₀ u) ^ (-MeromorphicOn.divisor g (ball 0 r₀) u)) ⊆ (T : Set ℂ) :=
      fun u hu => hT ▸ Function.mem_support.mpr fun h0 => hu (by simp [h0])
    have hRHS : (((∏ᶠ u, (Complex.canonicalFactor r₀ u) ^
        (-MeromorphicOn.divisor g (ball 0 r₀) u)) *
        Function.factorizedRational (MeromorphicOn.divisor g (sphere 0 r₀))) • h) = B := by
      ext y
      rw [Pi.smul_apply', Pi.mul_apply, smul_eq_mul,
        show Function.factorizedRational (MeromorphicOn.divisor g (sphere 0 r₀)) y = 1 by
          simp [Function.factorizedRational, hdiv_sph], mul_one,
        finprod_apply (T.finite_toSet.subset hsupp),
        finprod_eq_prod_of_mulSupport_subset (s := T) _ fun u hu =>
          hsupp fun h1 => hu (congrArg (fun φ => φ y) h1)]
      refine congrArg (· * h y) (Finset.prod_congr rfl fun i hi => ?_)
      change (Complex.canonicalFactor r₀ i y) ^ (-MeromorphicOn.divisor g (ball 0 r₀) i) = _
      rw [divisor_ball_eq_analyticOrderNatAt hg_an hg0 hr₀ (hT_mem i hi).1]
    exact (D.meromorphicOn w (ball_subset_closedBall hw_ball))
      |>.eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin_preperfect
      (hprod_an.mul hh_an).meromorphicAt (ball_subset_closedBall hw_ball)
      (by rw [← closure_ball _ hr₀.1.ne']; exact isOpen_ball.perfect_closure.preperfect)
      (by simpa only [hRHS] using D.eventuallyEq)
  have hev_nhds : g =ᶠ[𝓝 w] B := by
    have hgw_eq : g w = B w := tendsto_nhds_unique
      ((hg_an w (ball_subset_ball hr₀.2.le hw_ball)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds)
      (((hprod_an.mul hh_an).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hev_ne.symm)
    exact (eventually_nhdsWithin_iff.mp hev_ne).mono fun y => (eq_or_ne y w).elim (· ▸ hgw_eq)
  rw [show -deriv g w / g w = -logDeriv g w by rw [logDeriv_apply]; ring,
    (logDeriv_congr_nhds hev_nhds).eq_of_nhds,
    logDeriv_fun_mul w (Finset.prod_ne_zero_iff.mpr fun i hi => zpow_ne_zero _ (hcf_ne i hi))
      (D.ne_zero w (ball_subset_closedBall hw_ball))
      hprod_an.differentiableAt hh_an.differentiableAt,
    logDeriv_fun_prod (s := T)
      (f := fun i z => (Complex.canonicalFactor r₀ i z) ^ (-(analyticOrderNatAt g i : ℤ)))
      (fun i hi => zpow_ne_zero _ (hcf_ne i hi))
      (fun i hi => (hcf_an i hi).differentiableAt.zpow (Or.inl (hcf_ne i hi))),
    logDeriv_apply h,
    Finset.sum_congr rfl fun i hi => by
      rw [logDeriv_fun_zpow (hcf_an i hi).differentiableAt, Int.cast_neg, Int.cast_natCast,
        logDeriv_canonicalFactor_eq hr₀.1 (hT_mem i hi).1 (ball_subset_closedBall hw_ball)
          (hT_mem i hi).2.symm, neg_mul_neg]]
  ring

private lemma blaschke_inner_conj_norm_le {r₀ : ℝ} (hr₀ : 7 / 8 < r₀)
    {i w : ℂ} (hi : ‖i‖ < 3 / 4) (hw : ‖w‖ ≤ 5 / 8) :
    ‖starRingEnd ℂ i / ((r₀ : ℂ) ^ 2 - starRingEnd ℂ i * w)‖ ≤ 64 / 19 := by
  have hden_ge : (19 / 64 : ℝ) ≤ ‖(r₀ : ℂ) ^ 2 - starRingEnd ℂ i * w‖ := by
    nlinarith [norm_sq_sub_conj_mul_ge (by linarith : (0 : ℝ) ≤ r₀) i w,
      norm_nonneg i, norm_nonneg w]
  rw [norm_div, Complex.norm_conj]
  exact (div_le_div₀ (by norm_num) hi.le (by norm_num) hden_ge).trans (by norm_num)

private lemma blaschke_outer_norm_le {r₀ : ℝ} (hr₀ : 7 / 8 < r₀)
    {i w : ℂ} (hi_lo : 3 / 4 ≤ ‖i‖) (hi_hi : ‖i‖ < r₀) (hw : ‖w‖ ≤ 5 / 8) :
    ‖(w - i)⁻¹ + starRingEnd ℂ i / ((r₀ : ℂ) ^ 2 - starRingEnd ℂ i * w)‖ ≤
      (256 / 7) * (r₀ ^ 2 - ‖i‖ ^ 2) := by
  have hwi_ge : (1 / 8 : ℝ) ≤ ‖w - i‖ := by linarith [norm_sub_rev i w ▸ norm_sub_norm_le i w]
  have hden2_ge : (7 / 32 : ℝ) ≤ ‖(r₀ : ℂ) ^ 2 - starRingEnd ℂ i * w‖ := by
    nlinarith [norm_sq_sub_conj_mul_ge (by linarith : (0 : ℝ) ≤ r₀) i w,
      norm_nonneg i, norm_nonneg w]
  have hwi_ne : w - i ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hden2_ne : (r₀ : ℂ) ^ 2 - starRingEnd ℂ i * w ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hid : (w - i)⁻¹ + starRingEnd ℂ i / ((r₀ : ℂ) ^ 2 - starRingEnd ℂ i * w) =
      ((r₀ ^ 2 - ‖i‖ ^ 2 : ℝ) : ℂ) / ((w - i) * ((r₀ : ℂ) ^ 2 - starRingEnd ℂ i * w)) := by
    field_simp [hwi_ne, hden2_ne, show (r₀ : ℂ) ^ 2 - w * starRingEnd ℂ i ≠ 0 by rwa [mul_comm]]
    push_cast
    rw [← Complex.conj_mul' i]
    ring
  have hdiff_nn : 0 ≤ r₀ ^ 2 - ‖i‖ ^ 2 := by nlinarith [norm_nonneg i]
  rw [hid, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdiff_nn]
  exact (div_le_div_of_nonneg_left hdiff_nn (by norm_num : (0 : ℝ) < 7 / 256)
    (by nlinarith)).trans_eq (by ring)

private lemma exists_unitBall_logDeriv_decomp {g : ℂ → ℂ} {M : ℝ}
    (hg_diff : DifferentiableOn ℂ g (ball 0 1)) (hg0 : g 0 ≠ 0)
    (hg_bd : ∀ z ∈ ball 0 1, ‖g z‖ ≤ M) {w : ℂ} (hw_ball : w ∈ closedBall (0 : ℂ) (5 / 8))
    (hgw : g w ≠ 0) :
    ∃ (T_in : Finset ℂ) (R : ℂ),
      (∀ z, z ∈ T_in ↔ z ∈ ball (0 : ℂ) (3 / 4) ∧ g z = 0) ∧
      (∑ i ∈ T_in, (analyticOrderNatAt g i : ℝ) ≤ 7 * Real.log (M / ‖g 0‖)) ∧
      -deriv g w / g w =
        -(∑ i ∈ T_in, (analyticOrderNatAt g i : ℂ) * (w - i)⁻¹) + R ∧
      ‖R‖ ≤ 194 * Real.log (M / ‖g 0‖) := by
  have hg_an := hg_diff.analyticOnNhd isOpen_ball
  obtain ⟨r₀, h, D, T, hr₀, hT, hnozero, hh_bd, h0_ge, hsum_le⟩ :=
    exists_canonical_on_good_radius hg_diff hg0 hg_bd
  have hr₀_01 : r₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hr₀.1], by linarith [hr₀.2]⟩
  obtain ⟨hin_bd, hout_bd⟩ := canonical_zero_sum_bounds hg_an hg0 hr₀ hT hsum_le
  have hh_norm := norm_logDeriv_h_le hg0 hr₀ D.analyticOnNhd D.ne_zero hh_bd h0_ge hw_ball
  have hdec := neg_logDeriv_eq_of_decomp hg_an hg0 hr₀_01 hnozero D T hT
    (closedBall_subset_ball (by linarith [hr₀.1]) hw_ball) hgw
  have hL0 : 0 ≤ Real.log (M / ‖g 0‖) :=
    Real.log_nonneg ((one_le_div (norm_pos_iff.mpr hg0)).mpr (hg_bd 0 (mem_ball_self zero_lt_one)))
  set T_in := T.filter (fun z => ‖z‖ < 3 / 4)
  set T_out := T.filter (fun z => 3 / 4 ≤ ‖z‖)
  set R_conj : ℂ := ∑ i ∈ T_in, (analyticOrderNatAt g i : ℂ) *
    (starRingEnd ℂ i / ((r₀ : ℂ) ^ 2 - starRingEnd ℂ i * w))
  set R_out : ℂ := ∑ i ∈ T_out, (analyticOrderNatAt g i : ℂ) *
    ((w - i)⁻¹ + starRingEnd ℂ i / ((r₀ : ℂ) ^ 2 - starRingEnd ℂ i * w))
  refine ⟨T_in, -R_conj - R_out - deriv h w / h w, fun z => ?_, hin_bd, ?_, ?_⟩
  · refine ⟨fun hz => ?_, fun ⟨hz34, hgz0⟩ => Finset.mem_filter.mpr ⟨?_, mem_ball_zero_iff.mp hz34⟩⟩
    · have hz' := Finset.mem_filter.mp hz
      exact ⟨mem_ball_zero_iff.mpr hz'.2, (mem_T_spec hg_an hg0 hr₀_01 hT hz'.1).2.1⟩
    · rw [← Finset.mem_coe, hT, Function.mem_support,
        divisor_ball_eq_analyticOrderNatAt hg_an hg0 hr₀_01
          (ball_subset_ball (by linarith [hr₀.1]) hz34), Nat.cast_ne_zero]
      exact (analyticOrderNatAt_ne_zero_iff hg_an hg0
        (ball_subset_ball (by norm_num) hz34)).mpr hgz0
  · rw [hdec, ← Finset.sum_filter_add_sum_filter_not T (fun z => ‖z‖ < 3 / 4)]
    dsimp only [T_in, T_out, R_conj, R_out]
    simp only [not_lt, mul_add, Finset.sum_add_distrib]
    ring
  · have hw58 : ‖w‖ ≤ 5 / 8 := mem_closedBall_zero_iff.mp hw_ball
    have hconj_norm : ‖R_conj‖ ≤ 24 * Real.log (M / ‖g 0‖) := by
      have h1 : ‖R_conj‖ ≤ (∑ i ∈ T_in, (analyticOrderNatAt g i : ℝ)) * (64 / 19) := by
        rw [Finset.sum_mul]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => by
          rw [norm_mul, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left
            (blaschke_inner_conj_norm_le hr₀.1 (Finset.mem_filter.mp hi).2 hw58)
            (Nat.cast_nonneg _))
      nlinarith
    have hout_norm : ‖R_out‖ ≤ 74 * Real.log (M / ‖g 0‖) := by
      have h1 : ‖R_out‖ ≤ (256 / 7) * ∑ i ∈ T_out,
          (analyticOrderNatAt g i : ℝ) * (r₀ ^ 2 - ‖i‖ ^ 2) := by
        rw [Finset.mul_sum]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => by
          have hi_mem := Finset.mem_filter.mp hi
          have hi_lt := mem_ball_zero_iff.mp (mem_T_spec hg_an hg0 hr₀_01 hT hi_mem.1).1
          rw [norm_mul, Complex.norm_natCast, ← mul_left_comm]
          exact mul_le_mul_of_nonneg_left
            (blaschke_outer_norm_le hr₀.1 hi_mem.2 hi_lt hw58) (Nat.cast_nonneg _))
      nlinarith
    have htri := (norm_sub_le (-R_conj - R_out) (deriv h w / h w)).trans
      (add_le_add (norm_sub_le (-R_conj) R_out) le_rfl)
    rw [norm_neg] at htri
    linarith

end BlaschkeBounds

/-! ### Unit-disk core and affine-rescaled public theorems -/

private lemma re_neg_logDeriv_le_of_unitBall {g : ℂ → ℂ} {M : ℝ}
    (hg_diff : DifferentiableOn ℂ g (ball 0 1)) (hg0 : g 0 ≠ 0)
    (hg_bd : ∀ z ∈ ball 0 1, ‖g z‖ ≤ M) {w : ℂ} (hw_ball : w ∈ closedBall (0 : ℂ) (5 / 8))
    (hw_re : ∀ z ∈ ball (0 : ℂ) (3 / 4), g z = 0 → z.re < w.re)
    (S : Finset ℂ) (hS : ∀ z ∈ S, z ∈ ball (0 : ℂ) (3 / 4) ∧ g z = 0) :
    (-deriv g w / g w).re ≤ 194 * Real.log (M / ‖g 0‖) -
      ∑ z ∈ S, (analyticOrderNatAt g z : ℝ) * ((w - z)⁻¹).re := by
  have hgw : g w ≠ 0 := fun h0 => (hw_re w (closedBall_subset_ball (by norm_num) hw_ball) h0).false
  obtain ⟨T_in, R, hT_in, _, hR_eq, hR_norm⟩ :=
    exists_unitBall_logDeriv_decomp hg_diff hg0 hg_bd hw_ball hgw
  have hpole_ge : ∑ z ∈ S, (analyticOrderNatAt g z : ℝ) * ((w - z)⁻¹).re ≤
      ∑ i ∈ T_in, (analyticOrderNatAt g i : ℝ) * ((w - i)⁻¹).re :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => (hT_in z).2 (hS z hz)) fun i hi _ => by
      obtain ⟨hi34, hgi0⟩ := (hT_in i).1 hi
      exact mul_nonneg (Nat.cast_nonneg _) (re_inv_sub_pos (hw_re i hi34 hgi0)).le
  have hre_eq : (-deriv g w / g w).re =
      -(∑ i ∈ T_in, (analyticOrderNatAt g i : ℝ) * ((w - i)⁻¹).re) + R.re := by
    rw [hR_eq, Complex.add_re, Complex.neg_re, Complex.re_sum]
    congr 2
    exact Finset.sum_congr rfl fun i _ => by rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]
  linarith [Complex.re_le_norm R]

private lemma norm_neg_logDeriv_le_of_unitBall {g : ℂ → ℂ} {M δ : ℝ}
    (hg_diff : DifferentiableOn ℂ g (ball 0 1)) (hg0 : g 0 ≠ 0)
    (hg_bd : ∀ z ∈ ball 0 1, ‖g z‖ ≤ M) {w : ℂ} (hw_ball : w ∈ closedBall (0 : ℂ) (5 / 8))
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hsep : ∀ z ∈ ball (0 : ℂ) (3 / 4), g z = 0 → δ ≤ ‖w - z‖) :
    ‖-deriv g w / g w‖ ≤ 201 * Real.log (M / ‖g 0‖) / δ := by
  have hgw : g w ≠ 0 := fun h0 => by
    have := hsep w (closedBall_subset_ball (by norm_num) hw_ball) h0
    simp only [sub_self, norm_zero] at this
    linarith
  obtain ⟨T_in, R, hT_in, hin_bd, hR_eq, hR_norm⟩ :=
    exists_unitBall_logDeriv_decomp hg_diff hg0 hg_bd hw_ball hgw
  have hL0 : 0 ≤ Real.log (M / ‖g 0‖) :=
    Real.log_nonneg ((one_le_div (norm_pos_iff.mpr hg0)).mpr (hg_bd 0 (mem_ball_self zero_lt_one)))
  have hin_norm : ‖∑ i ∈ T_in, (analyticOrderNatAt g i : ℂ) * (w - i)⁻¹‖ ≤
      7 * Real.log (M / ‖g 0‖) / δ := by
    have h1 : ‖∑ i ∈ T_in, (analyticOrderNatAt g i : ℂ) * (w - i)⁻¹‖ ≤
        (∑ i ∈ T_in, (analyticOrderNatAt g i : ℝ)) * δ⁻¹ := by
      rw [Finset.sum_mul]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => by
        obtain ⟨hi34, hgi0⟩ := (hT_in i).1 hi
        rw [norm_mul, Complex.norm_natCast, norm_inv]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ hδ0 (hsep i hi34 hgi0)) (Nat.cast_nonneg _))
    exact h1.trans <| (mul_le_mul_of_nonneg_right hin_bd (by positivity)).trans_eq
      (div_eq_mul_inv _ _).symm
  have h194 : 194 * Real.log (M / ‖g 0‖) ≤ 194 * Real.log (M / ‖g 0‖) / δ :=
    (le_div_iff₀ hδ0).mpr (mul_le_of_le_one_right (by positivity) hδ1)
  have htri : ‖-deriv g w / g w‖ ≤ ‖∑ i ∈ T_in, (analyticOrderNatAt g i : ℂ) * (w - i)⁻¹‖ + ‖R‖ :=
    hR_eq ▸ (norm_add_le _ R).trans (by rw [norm_neg])
  linarith [show 7 * Real.log (M / ‖g 0‖) / δ + 194 * Real.log (M / ‖g 0‖) / δ =
    201 * Real.log (M / ‖g 0‖) / δ by ring]

private lemma affine_rescale_setup {g : ℂ → ℂ} {s₀ w : ℂ} {R M : ℝ}
    (hg_diff : DifferentiableOn ℂ g (ball s₀ R)) (hR : 0 < R) (hg0 : g s₀ ≠ 0)
    (hg_bd : ∀ z ∈ ball s₀ R, ‖g z‖ ≤ M) (hw_ball : w ∈ closedBall s₀ (5 / 8 * R)) :
    DifferentiableOn ℂ (fun z => g (s₀ + (R : ℂ) * z)) (ball 0 1) ∧
    (fun z => g (s₀ + (R : ℂ) * z)) 0 ≠ 0 ∧
    (∀ z ∈ ball 0 1, ‖g (s₀ + (R : ℂ) * z)‖ ≤ M) ∧
    (w - s₀) / (R : ℂ) ∈ closedBall (0 : ℂ) (5 / 8) ∧
    s₀ + (R : ℂ) * ((w - s₀) / (R : ℂ)) = w ∧
    -deriv (fun z => g (s₀ + (R : ℂ) * z)) ((w - s₀) / (R : ℂ)) /
        g (s₀ + (R : ℂ) * ((w - s₀) / (R : ℂ))) = (R : ℂ) * (-deriv g w / g w) ∧
    (∀ {r : ℝ} {z : ℂ}, z ∈ ball (0 : ℂ) r → s₀ + (R : ℂ) * z ∈ ball s₀ (r * R)) ∧
    (∀ {z : ℂ}, analyticOrderNatAt (fun z => g (s₀ + (R : ℂ) * z)) z =
      analyticOrderNatAt g (s₀ + (R : ℂ) * z)) := by
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hmap : ∀ {r : ℝ} {z : ℂ}, z ∈ ball (0 : ℂ) r → s₀ + (R : ℂ) * z ∈ ball s₀ (r * R) := by
    intro r z hz
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hR]
    nlinarith [mem_ball_zero_iff.mp hz]
  have hwu : s₀ + (R : ℂ) * ((w - s₀) / (R : ℂ)) = w := by simp [mul_div_cancel₀ _ hRc]
  have haff (z : ℂ) : HasDerivAt (fun ξ : ℂ => s₀ + (R : ℂ) * ξ) (R : ℂ) z := by
    simpa using ((hasDerivAt_id z).const_mul (R : ℂ)).const_add s₀
  have hgw_diff : DifferentiableAt ℂ g w :=
    hg_diff.differentiableAt (isOpen_ball.mem_nhds (closedBall_subset_ball (by linarith) hw_ball))
  have hlog : -deriv (fun z => g (s₀ + (R : ℂ) * z)) ((w - s₀) / (R : ℂ)) /
      g (s₀ + (R : ℂ) * ((w - s₀) / (R : ℂ))) = (R : ℂ) * (-deriv g w / g w) := by
    have hd : deriv (g ∘ fun z : ℂ => s₀ + (R : ℂ) * z) ((w - s₀) / (R : ℂ)) =
        (R : ℂ) * deriv g w := by
      rw [(hgw_diff.hasDerivAt.comp_of_eq ((w - s₀) / (R : ℂ)) (haff _) hwu.symm).deriv, mul_comm]
    rw [show deriv (fun z => g (s₀ + (R : ℂ) * z)) ((w - s₀) / (R : ℂ)) = (R : ℂ) * deriv g w from
      hd, hwu]
    ring
  refine ⟨fun z hz => (hg_diff.differentiableAt (isOpen_ball.mem_nhds
      (by simpa using hmap hz))).comp z (by fun_prop) |>.differentiableWithinAt,
    by simpa using hg0, fun z hz => hg_bd _ (by simpa using hmap hz), ?_, hwu, hlog,
    hmap, fun {z} => congrArg ENat.toNat <| analyticOrderAt_comp_of_deriv_ne_zero (f := g)
      (analyticAt_const.add (analyticAt_const.mul analyticAt_id)) (by rwa [(haff z).deriv])⟩
  rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
    div_le_iff₀ hR]
  simpa [dist_eq_norm] using hw_ball

/-! ### Public Landau local logarithmic-derivative theorems -/

/-- **Landau Local `-Re(g'/g)` Inequality**: if `g` is analytic and bounded by `M` on
`ball s₀ R` (`0 < R`) with `g s₀ ≠ 0`, `w ∈ closedBall s₀ (5 / 8 * R)`, every zero `z` of `g`
in `ball s₀ (3 / 4 * R)` satisfies `z.re < w.re`, and `S` is any finite set of zeros of `g` in
`ball s₀ (3 / 4 * R)`, then
`(-deriv g w / g w).re ≤ 194 * Real.log (M / ‖g s₀‖) / R -
  ∑ z ∈ S, (analyticOrderNatAt g z : ℝ) * ((w - z)⁻¹).re`. -/
theorem re_neg_logDeriv_le_of_ball {g : ℂ → ℂ} {s₀ : ℂ} {R M : ℝ}
    (hg_diff : DifferentiableOn ℂ g (ball s₀ R)) (hR : 0 < R) (hg0 : g s₀ ≠ 0)
    (hg_bd : ∀ z ∈ ball s₀ R, ‖g z‖ ≤ M) {w : ℂ} (hw_ball : w ∈ closedBall s₀ (5 / 8 * R))
    (hw_re : ∀ z ∈ ball s₀ (3 / 4 * R), g z = 0 → z.re < w.re)
    (S : Finset ℂ) (hS : ∀ z ∈ S, z ∈ ball s₀ (3 / 4 * R) ∧ g z = 0) :
    (-deriv g w / g w).re ≤ 194 * Real.log (M / ‖g s₀‖) / R -
      ∑ z ∈ S, (analyticOrderNatAt g z : ℝ) * ((w - z)⁻¹).re := by
  let f : ℂ → ℂ := fun z => g (s₀ + (R : ℂ) * z)
  let u : ℂ := (w - s₀) / (R : ℂ)
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  obtain ⟨hf_diff, hf0, hf_bd, hu_ball, hwu, hlog, hmap, hord⟩ :=
    affine_rescale_setup hg_diff hR hg0 hg_bd hw_ball
  have hu_re : ∀ z ∈ ball (0 : ℂ) (3 / 4), f z = 0 → z.re < u.re := fun z hz hfz => by
    have hlt := hw_re _ (hmap hz) hfz
    rw [← hwu] at hlt
    simp only [Complex.add_re, Complex.re_ofReal_mul, add_lt_add_iff_left] at hlt
    exact (mul_lt_mul_iff_right₀ hR).mp (by simpa only [mul_comm, u] using hlt)
  set S' : Finset ℂ := S.image (fun z => (z - s₀) / (R : ℂ))
  have hS' : ∀ z ∈ S', z ∈ ball (0 : ℂ) (3 / 4) ∧ f z = 0 := fun z hz => by
    obtain ⟨w', hw'S, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hw'ball, hw'0⟩ := hS w' hw'S
    refine ⟨?_, by simpa [f, mul_div_cancel₀ _ hRc] using hw'0⟩
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
      div_lt_iff₀ hR]
    simpa [dist_eq_norm] using hw'ball
  have hld := re_neg_logDeriv_le_of_unitBall hf_diff hf0 hf_bd hu_ball hu_re S' hS'
  have hsum : ∑ z ∈ S', (analyticOrderNatAt f z : ℝ) * ((u - z)⁻¹).re =
      R * ∑ z ∈ S, (analyticOrderNatAt g z : ℝ) * ((w - z)⁻¹).re := by
    rw [Finset.sum_image (fun a _ b _ hab => by
        simpa [hRc] using congrArg (fun ξ : ℂ => ξ * (R : ℂ) + s₀) hab), Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hz_eq : s₀ + (R : ℂ) * ((z - s₀) / (R : ℂ)) = z := by simp [mul_div_cancel₀ _ hRc]
    rw [show analyticOrderNatAt f ((z - s₀) / (R : ℂ)) = analyticOrderNatAt g z by
        simpa only [hz_eq] using hord (z := (z - s₀) / (R : ℂ)),
      show u - (z - s₀) / (R : ℂ) = (w - z) / (R : ℂ) by dsimp only [u]; ring,
      inv_div, div_eq_mul_inv, Complex.re_ofReal_mul]
    ring
  rw [show (-deriv f u / f u).re = R * (-deriv g w / g w).re by
      rw [show -deriv f u / f u = (R : ℂ) * (-deriv g w / g w) from hlog, Complex.re_ofReal_mul],
    show g (s₀ + (R : ℂ) * 0) = g s₀ by simp, hsum, le_sub_iff_add_le] at hld
  rw [le_sub_iff_add_le]
  exact (le_div_iff₀' hR).mpr (by linarith)

/-- **Landau Local `‖-g'/g‖` Bound**: if `g` is analytic and bounded by `M` on `ball s₀ R` with
`g s₀ ≠ 0`, `w ∈ closedBall s₀ (5 / 8 * R)`, and every zero `z` of `g` in `ball s₀ (3 / 4 * R)`
satisfies `δ ≤ ‖w - z‖` (`0 < δ ≤ R`), then
`‖-deriv g w / g w‖ ≤ 201 * Real.log (M / ‖g s₀‖) / δ`. -/
theorem norm_neg_logDeriv_le_of_ball {g : ℂ → ℂ} {s₀ : ℂ} {R M δ : ℝ}
    (hg_diff : DifferentiableOn ℂ g (ball s₀ R)) (hg0 : g s₀ ≠ 0)
    (hg_bd : ∀ z ∈ ball s₀ R, ‖g z‖ ≤ M) {w : ℂ} (hw_ball : w ∈ closedBall s₀ (5 / 8 * R))
    (hδ0 : 0 < δ) (hδR : δ ≤ R) (hsep : ∀ z ∈ ball s₀ (3 / 4 * R), g z = 0 → δ ≤ ‖w - z‖) :
    ‖-deriv g w / g w‖ ≤ 201 * Real.log (M / ‖g s₀‖) / δ := by
  have hR : 0 < R := hδ0.trans_le hδR
  let f : ℂ → ℂ := fun z => g (s₀ + (R : ℂ) * z)
  let u : ℂ := (w - s₀) / (R : ℂ)
  obtain ⟨hf_diff, hf0, hf_bd, hu_ball, hwu, hlog, hmap, _⟩ :=
    affine_rescale_setup hg_diff hR hg0 hg_bd hw_ball
  have hu_sep : ∀ z ∈ ball (0 : ℂ) (3 / 4), f z = 0 → δ / R ≤ ‖u - z‖ := fun z hz hfz => by
    have hle := hsep _ (hmap hz) hfz
    rw [show w - (s₀ + (R : ℂ) * z) = (R : ℂ) * (u - z) by rw [← hwu]; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR] at hle
    exact (div_le_iff₀' hR).mpr hle
  have hld := norm_neg_logDeriv_le_of_unitBall hf_diff hf0 hf_bd hu_ball (div_pos hδ0 hR)
    ((div_le_one hR).mpr hδR) hu_sep
  rw [show ‖-deriv f u / f u‖ = R * ‖-deriv g w / g w‖ by
      rw [show -deriv f u / f u = (R : ℂ) * (-deriv g w / g w) from hlog,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR],
    show g (s₀ + (R : ℂ) * 0) = g s₀ by simp,
    show 201 * Real.log (M / ‖g s₀‖) / (δ / R) =
      R * (201 * Real.log (M / ‖g s₀‖) / δ) by field_simp [hR.ne', hδ0.ne']] at hld
  exact (mul_le_mul_iff_right₀ hR).mp hld

/-! ### Non-vacuity check -/

private example :
    let g : ℂ → ℂ := fun z => z - 1
    (-deriv g 2 / g 2).re ≤ 194 * Real.log ((3 : ℝ) / ‖g 2‖) / 2 -
      (analyticOrderNatAt g 1 : ℝ) * (((2 - 1 : ℂ)⁻¹).re) ∧
    ‖-deriv g 2 / g 2‖ ≤ 201 * Real.log ((3 : ℝ) / ‖g 2‖) / 1 := by
  intro g
  have hdiff : DifferentiableOn ℂ g (ball (2 : ℂ) 2) :=
    (differentiable_id.sub_const 1).differentiableOn
  have hg2 : g 2 ≠ 0 := by norm_num [g]
  have hbd : ∀ z ∈ ball (2 : ℂ) 2, ‖g z‖ ≤ 3 := fun z hz => by
    have hlt : ‖z - 2‖ < 2 := by simpa only [mem_ball, dist_eq_norm] using hz
    have htri := norm_add_le (z - 2) (1 : ℂ)
    rw [show (z - 2) + 1 = z - 1 by ring, norm_one] at htri
    linarith
  refine ⟨?_, ?_⟩
  · simpa using re_neg_logDeriv_le_of_ball hdiff (by norm_num) hg2 hbd
      (mem_closedBall_self (by norm_num))
      (fun z _ hz => by norm_num [sub_eq_zero.mp hz]) {1} fun z hz => by
        obtain rfl := Finset.mem_singleton.mp hz
        exact ⟨by rw [mem_ball, dist_eq_norm]; norm_num, by norm_num [g]⟩
  · exact norm_neg_logDeriv_le_of_ball hdiff hg2 hbd (mem_closedBall_self (by norm_num))
      zero_lt_one (by norm_num) fun z _ hz => by norm_num [sub_eq_zero.mp hz]

end Cslib.ForMathlib.Complex
