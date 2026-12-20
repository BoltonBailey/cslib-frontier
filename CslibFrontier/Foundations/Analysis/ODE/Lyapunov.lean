/-
Copyright (c) 2026 Matthew Doty, Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Nick L. Leppelmeier
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Local-Lipschitz autonomous ODEs on open sets: existence, uniqueness, and Lyapunov convergence

This module develops autonomous vector fields `v : E → E` that are locally Lipschitz
(`LocallyLipschitzOn`) on an open domain `U : Set E`:

* `Cslib.ForMathlib.IsIntegralCurveOn.apply_eq_zero_of_tendsto_Ici`: if a forward solution in `U`
  converges to `e` as `t → ∞` and `v` is continuous at `e` within `U`, then `v e = 0`.
* `Cslib.ForMathlib.IsIntegralCurveOn.eqOn_Icc_of_locallyLipschitzOn` and
  `Cslib.ForMathlib.IsIntegralCurveOn.eqOn_Ici_of_locallyLipschitzOn`: solutions inside `U` with a
  shared value agree on `[a, b]` and `[t₀, ∞)`.
* `Cslib.ForMathlib.exists_isIntegralCurveOn_Icc_of_locallyLipschitzOn`: local Picard–Lindelöf
  solutions around any `x₀ ∈ U`.
* `Cslib.ForMathlib.exists_hasDerivAt_Ici_of_isCompact_invariant`: if `K ⊆ U` is compact and
  positively invariant for local solutions inside `U`, then every `x₀ ∈ K` starts a global forward
  solution on `[0, ∞)` staying in `K` (differentiable at `0` as well via a short backward
  extension).
* `Cslib.ForMathlib.eq_zero_of_tendsto_subseq_of_lyapunov` and
  `Cslib.ForMathlib.exists_tendsto_of_lyapunov_family`: a LaSalle / Lyapunov convergence principle
  for forward trajectories in a compact invariant set `K ⊆ U`.

## Main definitions

No new structures or definitions are introduced; this module builds directly on Mathlib's
`IsIntegralCurveOn` and `LocallyLipschitzOn`.

## Main results

* `Cslib.ForMathlib.IsIntegralCurveOn.apply_eq_zero_of_tendsto_Ici`: convergent forward solutions
  tend to zeros of the vector field.
* `Cslib.ForMathlib.IsIntegralCurveOn.mem_ball_of_norm_le`: MVT ball-trapping estimate.
* `Cslib.ForMathlib.IsIntegralCurveOn.eqOn_Icc_of_locallyLipschitzOn` and
  `Cslib.ForMathlib.IsIntegralCurveOn.eqOn_Ici_of_locallyLipschitzOn`: uniqueness on `[a, b]` and
  `[t₀, ∞)`.
* `Cslib.ForMathlib.exists_isIntegralCurveOn_Icc_of_locallyLipschitzOn`,
  `Cslib.ForMathlib.exists_uniform_step_of_isCompact`, `Cslib.ForMathlib.concat_integralCurveOn`,
  `Cslib.ForMathlib.exists_hasDerivAt_Ici_of_isCompact_invariant`: local Picard–Lindelöf existence,
  uniform compact step, interval gluing, and global forward existence in a compact positively
  invariant set.
* `Cslib.ForMathlib.eq_zero_of_tendsto_subseq_of_lyapunov` and
  `Cslib.ForMathlib.exists_tendsto_of_lyapunov_family`: LaSalle / Lyapunov cluster-point and
  trajectory convergence theorems.
-/

public section

open Set Filter Topology Metric
open scoped NNReal

namespace Cslib.ForMathlib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section LimitEquilibrium

/-- The limit `e` of a convergent forward solution of `ẋ = v x` in `U` is an equilibrium
(`v e = 0`) whenever `v` is continuous at `e` within `U`. -/
theorem IsIntegralCurveOn.apply_eq_zero_of_tendsto_Ici {v : E → E} {x : ℝ → E} {U : Set E}
    {e : E} (hv : ContinuousWithinAt v U e) (hx : IsIntegralCurveOn x (fun _ => v) (Ici 0))
    (hxU : ∀ t ≥ 0, x t ∈ U) (he : Tendsto x atTop (𝓝 e)) :
    v e = 0 := by
  have hxe : Tendsto x atTop (𝓝[U] e) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ he
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => hxU t ht)
  have hve : Tendsto (fun t => v (x t) - v e) atTop (𝓝 0) := by
    have h1 := (hv.tendsto.comp hxe).sub_const (v e)
    rw [sub_self] at h1
    exact h1
  have hdiff : Tendsto (fun t => x (t + 1) - x t) atTop (𝓝 0) := by
    have hadd : Tendsto (fun t : ℝ => t + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop)
    have h1 := (he.comp hadd).sub he
    rw [sub_self] at h1
    exact h1
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  have hη : 0 < ε / 2 := half_pos hε
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hve.eventually (closedBall_mem_nhds 0 hη))
  obtain ⟨t, ht0, htT, ht⟩ :=
    ((eventually_ge_atTop (0 : ℝ)).and
      ((eventually_ge_atTop T).and (hdiff.eventually (closedBall_mem_nhds 0 hη)))).exists
  have hy : ∀ s ∈ Icc t (t + 1), HasDerivWithinAt (fun s => x s - s • v e)
      (v (x s) - v e) (Icc t (t + 1)) s := fun s hs => by
    have hxs : HasDerivWithinAt x (v (x s)) (Icc t (t + 1)) s :=
      (hx s (ht0.trans hs.1)).mono fun u hu => ht0.trans hu.1
    have hlin : HasDerivWithinAt (fun y : ℝ => y • v e) ((1 : ℝ) • v e) (Icc t (t + 1)) s :=
      ((hasDerivAt_id' s).smul_const (v e)).hasDerivWithinAt
    rw [one_smul] at hlin
    exact hxs.fun_sub hlin
  have hbound : ∀ s ∈ Ico t (t + 1), ‖v (x s) - v e‖ ≤ ε / 2 := fun s hs => by
    simpa only [mem_closedBall, dist_zero_right] using hT s (htT.trans hs.1)
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hy hbound (t + 1)
    (right_mem_Icc.2 (by linarith))
  have hstep : x (t + 1) - x t - v e =
      (x (t + 1) - (t + 1) • v e) - (x t - t • v e) := by
    rw [add_smul, one_smul]
    abel
  have h1 : ‖x (t + 1) - x t‖ ≤ ε / 2 := by
    simpa only [mem_closedBall, dist_zero_right] using ht
  calc ‖v e‖ = ‖(x (t + 1) - x t) - (x (t + 1) - x t - v e)‖ := by congr 1; abel
    _ ≤ ‖x (t + 1) - x t‖ + ‖x (t + 1) - x t - v e‖ := norm_sub_le _ _
    _ ≤ ε / 2 + ε / 2 * (t + 1 - t) := by rw [hstep]; exact add_le_add h1 hmvt
    _ = 0 + ε := by ring

end LimitEquilibrium

section LocalLipschitzHelpers

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private lemma mul_div_add_one_lt {L : ℝ} (hL : 0 ≤ L) {c : ℝ} (hc : 0 < c) :
    L * (c / (L + 1)) < c := by
  have hL1 : L / (L + 1) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  calc L * (c / (L + 1)) = (L / (L + 1)) * c := by ring
    _ < 1 * c := mul_lt_mul_of_pos_right hL1 hc
    _ = c := one_mul c

omit [NormedSpace ℝ E] in
private lemma exists_ball_lipschitz_norm_le {U : Set E} {v : E → E}
    (hU : IsOpen U) (hv : LocallyLipschitzOn U v) {x₀ : E} (hx₀ : x₀ ∈ U) :
    ∃ r > (0 : ℝ), ∃ K L : ℝ≥0,
      closedBall x₀ r ⊆ U ∧ LipschitzOnWith K v (closedBall x₀ r) ∧
      ∀ x ∈ closedBall x₀ r, ‖v x‖ ≤ L := by
  obtain ⟨K, s, hs, hlip⟩ := hv hx₀
  rw [hU.nhdsWithin_eq hx₀] at hs
  obtain ⟨a, ha, has⟩ := Metric.mem_nhds_iff.1 (inter_mem (hU.mem_nhds hx₀) hs)
  set r : ℝ := a / 2
  have hr : 0 < r := half_pos ha
  have hsub : closedBall x₀ r ⊆ U ∩ s :=
    (closedBall_subset_ball (half_lt_self ha)).trans has
  have hlip' : LipschitzOnWith K v (closedBall x₀ r) :=
    hlip.mono (hsub.trans inter_subset_right)
  set L : ℝ≥0 := K * ⟨r, hr.le⟩ + ⟨‖v x₀‖, norm_nonneg _⟩
  refine ⟨r, hr, K, L, hsub.trans inter_subset_left, hlip', fun x hx => ?_⟩
  have hdist : ‖v x - v x₀‖ ≤ (K : ℝ) * ‖x - x₀‖ := by
    simpa only [dist_eq_norm] using hlip'.dist_le_mul x hx x₀ (mem_closedBall_self hr.le)
  have hxnorm : ‖x - x₀‖ ≤ r := by
    simpa only [mem_closedBall, dist_eq_norm] using hx
  have hle : ‖v x‖ ≤ ‖v x - v x₀‖ + ‖v x₀‖ := norm_le_norm_sub_add _ _
  have hKr : (K : ℝ) * ‖x - x₀‖ ≤ (K : ℝ) * r := mul_le_mul_of_nonneg_left hxnorm K.coe_nonneg
  change ‖v x‖ ≤ (K : ℝ) * r + ‖v x₀‖
  linarith

/-- If `α` solves `ẋ = v x` on `[a, b]` starting in `closedBall y r₀`, `‖v x‖ ≤ L` on
`closedBall y r`, and `L * (b - a) < r - r₀`, then `α t ∈ ball y r` for all `t ∈ [a, b]`. -/
theorem IsIntegralCurveOn.mem_ball_of_norm_le {v : E → E} {α : ℝ → E} {y : E}
    {r₀ r : ℝ} {L : ℝ≥0} {a b : ℝ}
    (hα : IsIntegralCurveOn α (fun _ => v) (Icc a b))
    (ha : α a ∈ closedBall y r₀)
    (hnorm : ∀ x ∈ closedBall y r, ‖v x‖ ≤ L)
    (hstep : (L : ℝ) * (b - a) < r - r₀) :
    ∀ t ∈ Icc a b, α t ∈ ball y r := by
  by_contra! hnot
  obtain ⟨t₀, ht₀_mem, ht₀_ge⟩ := hnot
  simp only [mem_ball, not_lt] at ht₀_ge
  let S : Set ℝ := Icc a b ∩ (fun t => dist (α t) y) ⁻¹' Ici r
  have hS_closed : IsClosed S :=
    ((continuous_id.dist continuous_const).comp_continuousOn
      hα.continuousOn).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hS_comp : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed inter_subset_left
  obtain ⟨s, hs_mem, hs_least⟩ := hS_comp.exists_isLeast ⟨t₀, ht₀_mem, ht₀_ge⟩
  have hsa : a < s := by
    refine lt_of_le_of_ne hs_mem.1.1 ?_
    rintro rfl
    have h1 : dist (α a) y ≤ r₀ := mem_closedBall.1 ha
    have h2 : r ≤ dist (α a) y := hs_mem.2
    have hL_nn : 0 ≤ (L : ℝ) * (b - a) :=
      mul_nonneg L.coe_nonneg (sub_nonneg.2 (ht₀_mem.1.trans ht₀_mem.2))
    linarith
  have hsub : ∀ u ∈ Ico a s, α u ∈ closedBall y r := fun u hu => by
    have hu_nmem : u ∉ S := fun h => hu.2.not_ge (hs_least h)
    have hu_mem : u ∈ Icc a b := ⟨hu.1, hu.2.le.trans hs_mem.1.2⟩
    exact (not_lt.1 fun hge => hu_nmem ⟨hu_mem, hge.le⟩)
  have hderiv : ∀ u ∈ Icc a s, HasDerivWithinAt α (v (α u)) (Icc a s) u := fun u hu =>
    (hα u ⟨hu.1, hu.2.trans hs_mem.1.2⟩).mono fun w hw => ⟨hw.1, hw.2.trans hs_mem.1.2⟩
  have hbound : ∀ u ∈ Ico a s, ‖v (α u)‖ ≤ L := fun u hu => hnorm (α u) (hsub u hu)
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound s ⟨hsa.le, le_rfl⟩
  rw [← dist_eq_norm] at hmvt
  have hL_le : (L : ℝ) * (s - a) ≤ (L : ℝ) * (b - a) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right hs_mem.1.2 a) L.coe_nonneg
  have hdist_s : dist (α s) y ≤ dist (α s) (α a) + dist (α a) y := dist_triangle _ _ _
  have ha_dist : dist (α a) y ≤ r₀ := mem_closedBall.1 ha
  have hs_ge : r ≤ dist (α s) y := hs_mem.2
  linarith

end LocalLipschitzHelpers

section Uniqueness

/-- Two solutions of `ẋ = v x` on `[a, b]` inside an open set `U` where `v` is locally
Lipschitz agree on `[a, b]` if they agree at `a`. -/
theorem IsIntegralCurveOn.eqOn_Icc_of_locallyLipschitzOn {v : E → E} {x y : ℝ → E} {U : Set E}
    (hU : IsOpen U) (hv : LocallyLipschitzOn U v) {a b : ℝ}
    (hx : IsIntegralCurveOn x (fun _ => v) (Icc a b))
    (hxU : ∀ t ∈ Icc a b, x t ∈ U)
    (hy : IsIntegralCurveOn y (fun _ => v) (Icc a b))
    (h0 : x a = y a) : EqOn x y (Icc a b) := by
  refine IsClosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset (s := {t | x t = y t}) ?_ h0 ?_
  · have heq : {t | x t = y t} ∩ Icc a b = Icc a b ∩ (fun t => ‖x t - y t‖) ⁻¹' {0} := by
      ext t
      simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff, norm_eq_zero,
        sub_eq_zero, and_comm]
    rw [heq]
    exact (hx.continuousOn.fun_sub hy.continuousOn).norm.preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_singleton
  · intro t₁ ht₁ hpre
    have hxy₁ : x t₁ = y t₁ := hpre ⟨ht₁.1, le_rfl⟩
    have ht₁_mem : t₁ ∈ Icc a b := ⟨ht₁.1, ht₁.2.le⟩
    obtain ⟨r, hr, _, _, _, hlip, _⟩ := exists_ball_lipschitz_norm_le hU hv (hxU t₁ ht₁_mem)
    have hx_nhd : ∀ᶠ s in 𝓝[Icc a b] t₁, x s ∈ closedBall (x t₁) r :=
      (hx.continuousWithinAt ht₁_mem).tendsto (closedBall_mem_nhds _ hr)
    have hy_nhd : ∀ᶠ s in 𝓝[Icc a b] t₁, y s ∈ closedBall (x t₁) r := by
      rw [hxy₁]
      exact (hy.continuousWithinAt ht₁_mem).tendsto (closedBall_mem_nhds _ hr)
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.1 (inter_mem hx_nhd hy_nhd)
    set t₂ : ℝ := min b (t₁ + δ / 2)
    have ht₁₂ : t₁ < t₂ := lt_min ht₁.2 (by linarith)
    have hIcc_sub : Icc t₁ t₂ ⊆ Icc a b :=
      fun s hs => ⟨ht₁.1.trans hs.1, hs.2.trans (min_le_left _ _)⟩
    have hball_mem : ∀ s ∈ Icc t₁ t₂,
        x s ∈ closedBall (x t₁) r ∧ y s ∈ closedBall (x t₁) r := fun s hs => by
      refine hδ_sub ⟨?_, hIcc_sub hs⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hs.1)]
      linarith [hs.2, min_le_right b (t₁ + δ / 2)]
    have huniq := ODE_solution_unique_of_mem_Icc_right (s := fun _ => closedBall (x t₁) r)
      (fun _ _ => hlip) (hx.continuousOn.mono hIcc_sub)
      (fun s hs => (hx s (hIcc_sub (Ico_subset_Icc_self hs))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨ht₁.1.trans hs.1, hs.2.trans_le (min_le_left _ _)⟩))
      (fun s hs => (hball_mem s (Ico_subset_Icc_self hs)).1)
      (hy.continuousOn.mono hIcc_sub)
      (fun s hs => (hy s (hIcc_sub (Ico_subset_Icc_self hs))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨ht₁.1.trans hs.1, hs.2.trans_le (min_le_left _ _)⟩))
      (fun s hs => (hball_mem s (Ico_subset_Icc_self hs)).2)
      hxy₁
    exact Filter.mem_of_superset (Ioc_mem_nhdsGT ht₁₂) fun s hs => huniq ⟨hs.1.le, hs.2⟩

/-- Two forward solutions of `ẋ = v x` on `[t₀, ∞)` inside an open set `U` where `v` is locally
Lipschitz agree on `[t₀, ∞)` if they agree at `t₀`. -/
theorem IsIntegralCurveOn.eqOn_Ici_of_locallyLipschitzOn {v : E → E} {x y : ℝ → E} {U : Set E}
    (hU : IsOpen U) (hv : LocallyLipschitzOn U v) {t₀ : ℝ}
    (hx : IsIntegralCurveOn x (fun _ => v) (Ici t₀))
    (hxU : ∀ t ∈ Ici t₀, x t ∈ U)
    (hy : IsIntegralCurveOn y (fun _ => v) (Ici t₀))
    (h0 : x t₀ = y t₀) : EqOn x y (Ici t₀) := fun t ht => by
  have hsub : Icc t₀ t ⊆ Ici t₀ := Icc_subset_Ici_self
  exact eqOn_Icc_of_locallyLipschitzOn hU hv (hx.mono hsub) (fun s hs => hxU s (hsub hs))
    (hy.mono hsub) h0 ⟨ht, le_rfl⟩

end Uniqueness

section Existence

variable [CompleteSpace E]

/-- **Local Picard–Lindelöf existence** on an open set `U` for a locally Lipschitz autonomous
vector field `v`: around any `x₀ ∈ U` and `t₀ : ℝ`, there is a neighborhood `closedBall x₀ (r / 2)`
and a duration `ε > 0` on which solutions exist in `closedBall x₀ r ⊆ U`. -/
theorem exists_isIntegralCurveOn_Icc_of_locallyLipschitzOn {v : E → E} {U : Set E}
    (hU : IsOpen U) (hv : LocallyLipschitzOn U v) {x₀ : E} (hx₀ : x₀ ∈ U) (t₀ : ℝ) :
    ∃ r > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ K L : ℝ≥0,
      closedBall x₀ r ⊆ U ∧ LipschitzOnWith K v (closedBall x₀ r) ∧
      (∀ x ∈ closedBall x₀ r, ‖v x‖ ≤ L) ∧
      ∀ y ∈ closedBall x₀ (r / 2), ∃ α : ℝ → E, α t₀ = y ∧
        IsIntegralCurveOn α (fun _ => v) (Icc (t₀ - ε) (t₀ + ε)) ∧
        ∀ t ∈ Icc (t₀ - ε) (t₀ + ε), α t ∈ closedBall x₀ r := by
  obtain ⟨r, hr, K, L, hsubU, hlip, hnorm⟩ := exists_ball_lipschitz_norm_le hU hv hx₀
  set ε : ℝ := (r / 2) / ((L : ℝ) + 1)
  have hε : 0 < ε := div_pos (half_pos hr) (by positivity)
  have ht₀mem : t₀ ∈ Icc (t₀ - ε) (t₀ + ε) := ⟨by linarith, by linarith⟩
  have hmul : (L : ℝ) * max ((t₀ + ε) - t₀) (t₀ - (t₀ - ε)) ≤ r - r / 2 := by
    have heq : max ((t₀ + ε) - t₀) (t₀ - (t₀ - ε)) = ε := by
      simp only [add_sub_cancel_left, sub_sub_cancel, max_self]
    rw [heq]
    have hL1 : (L : ℝ) / ((L : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity : (0 : ℝ) < (L : ℝ) + 1)).2 (by linarith)
    calc (L : ℝ) * ((r / 2) / ((L : ℝ) + 1))
        = ((L : ℝ) / ((L : ℝ) + 1)) * (r / 2) := by ring
      _ ≤ 1 * (r / 2) := mul_le_mul_of_nonneg_right hL1 (half_pos hr).le
      _ = r - r / 2 := by ring
  have hpl : IsPicardLindelof (fun _ => v) ⟨t₀, ht₀mem⟩ x₀
      ⟨r, hr.le⟩ ⟨r / 2, (half_pos hr).le⟩ L K :=
    IsPicardLindelof.of_time_independent hnorm hlip hmul
  refine ⟨r, hr, ε, hε, K, L, hsubU, hlip, hnorm, fun y hy => ?_⟩
  obtain ⟨α, hα0, hαd⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt hy
  have hαd' : IsIntegralCurveOn α (fun _ => v) (Icc (t₀ - ε) (t₀ + ε)) := hαd
  refine ⟨α, hα0, hαd', fun t ht => ?_⟩
  have hLε_lt : (L : ℝ) * ((t₀ + ε) - t₀) < r - r / 2 := by
    have hsub : (t₀ + ε) - t₀ = (r / 2) / ((L : ℝ) + 1) := by
      dsimp [ε]
      ring
    rw [hsub]
    linarith [mul_div_add_one_lt L.coe_nonneg (half_pos hr)]
  rcases le_total t₀ t with ht_ge | ht_le
  · have hsub_Icc : Icc t₀ (t₀ + ε) ⊆ Icc (t₀ - ε) (t₀ + ε) :=
      fun s hs => ⟨by linarith [hs.1], hs.2⟩
    exact ball_subset_closedBall <| IsIntegralCurveOn.mem_ball_of_norm_le (hαd'.mono hsub_Icc)
      (hα0 ▸ hy) hnorm hLε_lt t ⟨ht_ge, ht.2⟩
  · let β : ℝ → E := fun s => α (t₀ - s)
    have hβ_deriv : IsIntegralCurveOn β (fun _ => -v) (Icc 0 ε) := fun s hs => by
      have ht_mem : t₀ - s ∈ Icc (t₀ - ε) (t₀ + ε) := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have hmaps : MapsTo (fun u => t₀ - u) (Icc 0 ε) (Icc (t₀ - ε) (t₀ + ε)) :=
        fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hsub_d : HasDerivWithinAt (fun u => t₀ - u) (-1) (Icc 0 ε) s :=
        ((hasDerivAt_const (c := t₀) (x := s)).fun_sub
          (hasDerivAt_id' s)).hasDerivWithinAt.congr_deriv (by ring)
      have hcomp := (hαd' (t₀ - s) ht_mem).scomp s hsub_d hmaps
      simpa only [β, Function.comp_def, Pi.neg_apply, neg_one_smul] using hcomp
    have hβ_norm : ∀ x ∈ closedBall x₀ r, ‖(-v) x‖ ≤ L := fun x hx => by
      simpa only [Pi.neg_apply, norm_neg] using hnorm x hx
    have hLε_lt' : (L : ℝ) * (ε - 0) < r - r / 2 := by
      simpa only [sub_zero, add_sub_cancel_left] using hLε_lt
    have hmem := IsIntegralCurveOn.mem_ball_of_norm_le hβ_deriv
      (by simpa only [β, sub_zero, hα0] using hy) hβ_norm hLε_lt' (t₀ - t)
      ⟨sub_nonneg.2 ht_le, by linarith [ht.1]⟩
    simpa only [β, sub_sub_cancel] using ball_subset_closedBall hmem

/-- **Uniform local existence step on a compact subset**: if `K ⊆ U` is compact in an open set
`U` where `v` is locally Lipschitz, there exists a uniform step duration `ε > 0` yielding local
integral curves on `[t₀, t₀ + ε]` inside `U` from every `(t₀, y) ∈ ℝ × K`. -/
theorem exists_uniform_step_of_isCompact {v : E → E} {U K : Set E}
    (hU : IsOpen U) (hv : LocallyLipschitzOn U v) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ ε > (0 : ℝ), ∀ (t₀ : ℝ) (y : E), y ∈ K → ∃ α : ℝ → E, α t₀ = y ∧
      IsIntegralCurveOn α (fun _ => v) (Icc t₀ (t₀ + ε)) ∧
      ∀ t ∈ Icc t₀ (t₀ + ε), α t ∈ U := by
  have hcov : ∀ x : K, ∃ r > (0 : ℝ), ∃ ε > (0 : ℝ),
      closedBall x.val r ⊆ U ∧
      ∀ t₀ : ℝ, ∀ y ∈ closedBall x.val (r / 2), ∃ α : ℝ → E, α t₀ = y ∧
        IsIntegralCurveOn α (fun _ => v) (Icc t₀ (t₀ + ε)) ∧
        ∀ t ∈ Icc t₀ (t₀ + ε), α t ∈ closedBall x.val r := fun x => by
    obtain ⟨r, hr, ε, hε, _, _, hsubU, _, _, hpl⟩ :=
      exists_isIntegralCurveOn_Icc_of_locallyLipschitzOn hU hv (hKU x.property) 0
    refine ⟨r, hr, ε, hε, hsubU, fun t₀ y hy => ?_⟩
    obtain ⟨α₀, hα0, hαd, hαball⟩ := hpl y hy
    refine ⟨fun t => α₀ (t - t₀), by simpa only [sub_self] using hα0,
      fun t ht => ?_, fun t ht => ?_⟩
    · have hmaps : MapsTo (fun τ => τ - t₀) (Icc t₀ (t₀ + ε)) (Icc (0 - ε) (0 + ε)) :=
        fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have hsub_d : HasDerivWithinAt (fun τ => τ - t₀) 1 (Icc t₀ (t₀ + ε)) t :=
        ((hasDerivAt_id' t).sub_const t₀).hasDerivWithinAt
      have hcomp := (hαd (t - t₀) (hmaps ht)).scomp t hsub_d hmaps
      simpa only [Function.comp_def, one_smul] using hcomp
    · exact hαball (t - t₀) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  choose r hr ε hε hsubU hsol using hcov
  obtain ⟨t, ht_cov⟩ := hK.elim_finite_subcover (fun x : K => ball x.val (r x / 2))
    (fun _ => isOpen_ball) fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (half_pos (hr _))⟩
  rcases Finset.eq_empty_or_nonempty t with rfl | ht_nonempty
  · exact ⟨1, one_pos, fun _ _ hyK => False.elim (by simpa using ht_cov hyK)⟩
  · set ε₀ : ℝ := t.inf' ht_nonempty ε
    have hε₀ : 0 < ε₀ := (Finset.lt_inf'_iff _).2 fun x _ => hε x
    refine ⟨ε₀, hε₀, fun t₀ y hyK => ?_⟩
    obtain ⟨x, hx_t, hy_ball⟩ := mem_iUnion₂.1 (ht_cov hyK)
    have hε₀_le : ε₀ ≤ ε x := Finset.inf'_le ε hx_t
    obtain ⟨α, hα0, hαd, hαball⟩ := hsol x t₀ y (ball_subset_closedBall hy_ball)
    have hsub_Icc : Icc t₀ (t₀ + ε₀) ⊆ Icc t₀ (t₀ + ε x) :=
      fun s hs => ⟨hs.1, hs.2.trans (by linarith)⟩
    exact ⟨α, hα0, hαd.mono hsub_Icc, fun s hs => hsubU x (hαball s (hsub_Icc hs))⟩

omit [CompleteSpace E] in
/-- **Interval concatenation for integral curves**: gluing an integral curve `α` on `[a, b]` with
an integral curve `β` on `[b, c]` (`a ≤ b ≤ c`) satisfying `β b = α b` yields an integral curve
on `[a, c]`. -/
theorem concat_integralCurveOn {v : E → E} {α β : ℝ → E} {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c)
    (hαd : IsIntegralCurveOn α (fun _ => v) (Icc a b))
    (hβd : IsIntegralCurveOn β (fun _ => v) (Icc b c)) (hβ0 : β b = α b) :
    IsIntegralCurveOn (fun t => if t ≤ b then α t else β t) (fun _ => v) (Icc a c) := by
  have hγ_left : EqOn (fun t => if t ≤ b then α t else β t) α (Icc a b) := fun t ht => by
    simp only [ht.2, ↓reduceIte]
  have hγ_right : EqOn (fun t => if t ≤ b then α t else β t) β (Icc b c) := fun t ht => by
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · simp only [le_rfl, ↓reduceIte, hβ0]
    · simp only [hlt.not_ge, ↓reduceIte]
  intro t ht
  rcases lt_trichotomy t b with hlt | heq | hgt
  · have hev : (fun t => if t ≤ b then α t else β t) =ᶠ[𝓝[Icc a c] t] α :=
      Filter.eventually_of_mem
        (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hlt)))
        fun s hs => by simp only [hs.2.le, ↓reduceIte]
    have hsub : Icc a b ∈ 𝓝[Icc a c] t := Filter.mem_of_superset
      (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iic_mem_nhds hlt)))
      fun s hs => ⟨hs.1.1, hs.2⟩
    have ht_eq : (if t ≤ b then α t else β t) = α t := by simp only [hlt.le, ↓reduceIte]
    exact (((hαd t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin hsub).congr_of_eventuallyEq hev
      ht_eq).congr_deriv (congrArg v ht_eq.symm)
  · subst heq
    have ht_eq : (if t ≤ t then α t else β t) = α t := hγ_left ⟨hab, le_rfl⟩
    have hd1 : HasDerivWithinAt (fun s => if s ≤ t then α s else β s)
        (v (if t ≤ t then α t else β t)) (Icc a t) t :=
      ((hαd t ⟨hab, le_rfl⟩).congr hγ_left ht_eq).congr_deriv (congrArg v ht_eq.symm)
    have ht_eq2 : (if t ≤ t then α t else β t) = β t := hγ_right ⟨le_rfl, hbc⟩
    have hd2 : HasDerivWithinAt (fun s => if s ≤ t then α s else β s)
        (v (if t ≤ t then α t else β t)) (Icc t c) t :=
      ((hβd t ⟨le_rfl, hbc⟩).congr hγ_right ht_eq2).congr_deriv
        (congrArg v ht_eq2.symm)
    rw [← Icc_union_Icc_eq_Icc hab hbc]
    exact hd1.union hd2
  · have hev : (fun t => if t ≤ b then α t else β t) =ᶠ[𝓝[Icc a c] t] β :=
      Filter.eventually_of_mem
        (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Ioi_mem_nhds hgt)))
        fun s hs => by simp only [hs.2.not_ge, ↓reduceIte]
    have hsub : Icc b c ∈ 𝓝[Icc a c] t := Filter.mem_of_superset
      (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Ici_mem_nhds hgt)))
      fun s hs => ⟨hs.2, hs.1.2⟩
    have ht_eq : (if t ≤ b then α t else β t) = β t := by simp only [hgt.not_ge, ↓reduceIte]
    exact (((hβd t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin hsub).congr_of_eventuallyEq hev
      ht_eq).congr_deriv (congrArg v ht_eq.symm)

omit [CompleteSpace E] in
private lemma exists_seq_Icc_of_uniform_step {v : E → E} {U K : Set E} {ε : ℝ} (hε : 0 < ε)
    (hstep : ∀ (t₀ : ℝ) (y : E), y ∈ K → ∃ α : ℝ → E, α t₀ = y ∧
      IsIntegralCurveOn α (fun _ => v) (Icc t₀ (t₀ + ε)) ∧
      ∀ t ∈ Icc t₀ (t₀ + ε), α t ∈ U)
    (hinv : ∀ ⦃a b : ℝ⦄ ⦃α : ℝ → E⦄, a ≤ b → α a ∈ K →
      IsIntegralCurveOn α (fun _ => v) (Icc a b) → (∀ t ∈ Icc a b, α t ∈ U) →
      ∀ t ∈ Icc a b, α t ∈ K)
    {x₀ : E} (hx₀ : x₀ ∈ K) (n : ℕ) :
    ∃ α : ℝ → E, α 0 = x₀ ∧ IsIntegralCurveOn α (fun _ => v) (Icc 0 ((n + 1 : ℕ) * ε)) ∧
      ∀ t ∈ Icc 0 ((n + 1 : ℕ) * ε), α t ∈ K := by
  induction n with
  | zero =>
    obtain ⟨α, hα0, hαd, hαU⟩ := hstep 0 x₀ hx₀
    have hαd' : IsIntegralCurveOn α (fun _ => v) (Icc 0 ((0 + 1 : ℕ) * ε)) := by
      simpa only [zero_add, Nat.cast_one, one_mul] using hαd
    have hαU' : ∀ t ∈ Icc 0 ((0 + 1 : ℕ) * ε), α t ∈ U := by
      simpa only [zero_add, Nat.cast_one, one_mul] using hαU
    exact ⟨α, hα0, hαd', hinv (by positivity) (hα0 ▸ hx₀) hαd' hαU'⟩
  | succ k ih =>
    obtain ⟨α, hα0, hαd, hαK⟩ := ih
    set T : ℝ := (k + 1 : ℕ) * ε
    have hT_nn : 0 ≤ T := by positivity
    have hαT : α T ∈ K := hαK T ⟨hT_nn, le_rfl⟩
    obtain ⟨β, hβ0, hβd, hβU⟩ := hstep T (α T) hαT
    have hβK : ∀ t ∈ Icc T (T + ε), β t ∈ K := hinv (by linarith) (hβ0 ▸ hαT) hβd hβU
    have hT_eq : T + ε = ((k + 1 + 1 : ℕ) * ε) := by dsimp only [T]; push_cast; ring
    refine ⟨fun t => if t ≤ T then α t else β t, by simp only [hT_nn, ↓reduceIte, hα0],
      hT_eq ▸ concat_integralCurveOn hT_nn (le_add_of_nonneg_right hε.le) hαd hβd hβ0,
      fun t ht => ?_⟩
    rw [← hT_eq] at ht
    by_cases h : t ≤ T
    · simpa only [h, ↓reduceIte] using hαK t ⟨ht.1, h⟩
    · simpa only [h, ↓reduceIte] using hβK t ⟨(not_le.1 h).le, ht.2⟩

/-- **Global forward existence in a compact invariant set**: if `U` is open, `v` is locally
Lipschitz on `U`, `K ⊆ U` is compact, and every solution in `U` starting in `K` remains in `K`,
then every `x₀ ∈ K` admits a forward solution `x` on `[0, ∞)` staying in `K` with
`HasDerivAt x (v (x t)) t` for all `t ≥ 0`. -/
theorem exists_hasDerivAt_Ici_of_isCompact_invariant {v : E → E} {U K : Set E}
    (hU : IsOpen U) (hv : LocallyLipschitzOn U v) (hK : IsCompact K) (hKU : K ⊆ U)
    (hinv : ∀ ⦃a b : ℝ⦄ ⦃α : ℝ → E⦄, a ≤ b → α a ∈ K →
      IsIntegralCurveOn α (fun _ => v) (Icc a b) → (∀ t ∈ Icc a b, α t ∈ U) →
      ∀ t ∈ Icc a b, α t ∈ K)
    {x₀ : E} (hx₀ : x₀ ∈ K) :
    ∃ x : ℝ → E, x 0 = x₀ ∧ (∀ t ≥ 0, HasDerivAt x (v (x t)) t) ∧ ∀ t ≥ 0, x t ∈ K := by
  obtain ⟨ε, hε, hstep⟩ := exists_uniform_step_of_isCompact hU hv hK hKU
  choose α hα0 hαd hαK using exists_seq_Icc_of_uniform_step hε hstep hinv hx₀
  have hagree : ∀ m n : ℕ, m ≤ n → EqOn (α m) (α n) (Icc 0 ((m + 1 : ℕ) * ε)) := fun m n hmn => by
    have hsub : Icc 0 ((m + 1 : ℕ) * ε) ⊆ Icc 0 ((n + 1 : ℕ) * ε) := fun s hs =>
      ⟨hs.1, hs.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hmn 1)
        hε.le)⟩
    exact IsIntegralCurveOn.eqOn_Icc_of_locallyLipschitzOn hU hv
      (hαd m) (fun s hs => hKU (hαK m s hs))
      ((hαd n).mono hsub) ((hα0 m).trans (hα0 n).symm)
  obtain ⟨_, _, δ, hδ, _, _, _, _, _, hpl⟩ :=
    exists_isIntegralCurveOn_Icc_of_locallyLipschitzOn hU hv (hKU hx₀) 0
  obtain ⟨β₀, hβ₀0, hβ₀d, _⟩ := hpl x₀ (mem_closedBall_self (by positivity))
  let x : ℝ → E := fun t => if t < 0 then β₀ t else α ⌊t / ε⌋₊ t
  have hx0 : x 0 = x₀ := by simp only [x, lt_irrefl, ↓reduceIte, zero_div, Nat.floor_zero, hα0]
  refine ⟨x, hx0, fun t ht => ?_, fun t ht => ?_⟩
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · have hev_l : x =ᶠ[𝓝[Iic 0] 0] β₀ :=
        Filter.eventually_of_mem (Ioc_mem_nhdsLE (neg_lt_zero.2 hδ)) fun s hs => by
          rcases lt_or_eq_of_le hs.2 with hlt | rfl
          · simp only [x, hlt, ↓reduceIte]
          · rw [hx0, hβ₀0]
      have hd_l : HasDerivWithinAt x (v x₀) (Iic 0) 0 :=
        (hβ₀0 ▸ (hβ₀d 0 ⟨by linarith, by linarith⟩).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsLE_of_mem ⟨by linarith, by linarith⟩)).congr_of_eventuallyEq
          hev_l (hx0.trans hβ₀0.symm)
      have hev_r : x =ᶠ[𝓝[Ici 0] 0] α 0 :=
        Filter.eventually_of_mem (Ico_mem_nhdsGE hε) fun s hs => by
          simp only [x, not_lt.2 hs.1, ↓reduceIte, Nat.floor_eq_zero.2 ((div_lt_one hε).2 hs.2)]
      have h1_ε : (0 : ℝ) < ((0 + 1 : ℕ) * ε) := by positivity
      have hd_r : HasDerivWithinAt x (v x₀) (Ici 0) 0 :=
        ((hα0 0) ▸ (hαd 0 0 ⟨le_rfl, h1_ε.le⟩).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE h1_ε)).congr_of_eventuallyEq hev_r (hx0.trans (hα0 0).symm)
      have hunion := hd_l.union hd_r
      rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      rw [hx0]
      exact hunion
    · set N : ℕ := ⌊t / ε⌋₊ + 1
      have htN : t < (N : ℝ) * ε := (div_lt_iff₀ hε).1
        (by simpa only [N, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (t / ε))
      have hev : x =ᶠ[𝓝 t] α N := Filter.eventually_of_mem (Ioo_mem_nhds ht_pos htN) fun s hs => by
        have hs_mem : s ∈ Icc 0 ((⌊s / ε⌋₊ + 1 : ℕ) * ε) :=
          ⟨hs.1.le, ((div_lt_iff₀ hε).1 (by push_cast; exact Nat.lt_floor_add_one (s / ε))).le⟩
        simp only [x, not_lt.2 hs.1.le, ↓reduceIte]
        exact hagree ⌊s / ε⌋₊ N (Nat.floor_le_of_le ((div_le_iff₀ hε).2 hs.2.le)) hs_mem
      have hN1 : Ioo 0 ((N : ℝ) * ε) ⊆ Icc 0 ((N + 1 : ℕ) * ε) := fun s hs =>
        ⟨hs.1.le, hs.2.le.trans (mul_le_mul_of_nonneg_right (by push_cast; linarith) hε.le)⟩
      have hd' : HasDerivAt (α N) (v (α N t)) t :=
        ((hαd N t ⟨ht_pos.le, htN.le.trans (mul_le_mul_of_nonneg_right (by push_cast; linarith)
          hε.le)⟩).mono hN1).hasDerivAt (Ioo_mem_nhds ht_pos htN)
      rw [hev.eq_of_nhds]
      exact hd'.congr_of_eventuallyEq hev
  · simp only [x, not_lt.2 ht, ↓reduceIte]
    exact hαK ⌊t / ε⌋₊ t
      ⟨ht, ((div_lt_iff₀ hε).1 (by push_cast; exact Nat.lt_floor_add_one (t / ε))).le⟩

end Existence

section LaSalle

variable [CompleteSpace E]

omit [CompleteSpace E] in
private lemma tendsto_shift_of_tendsto_subseq {v : E → E} {x γ : ℝ → E} {y : E}
    {r ε : ℝ} {K_v L_v : ℝ≥0} (hε : 0 < ε) (hr : 0 < r)
    (hx : IsIntegralCurveOn x (fun _ => v) (Ici 0))
    (hlip : LipschitzOnWith K_v v (closedBall y r))
    (hnorm : ∀ z ∈ closedBall y r, ‖v z‖ ≤ L_v)
    (hLε : (L_v : ℝ) * (ε - 0) < r - r / 4)
    (hγ0 : γ 0 = y) (hγd : IsIntegralCurveOn γ (fun _ => v) (Icc 0 ε))
    (hγball : ∀ s ∈ Icc 0 ε, γ s ∈ closedBall y r)
    {φ : ℕ → ℝ} (hφ_nn : ∀ᶠ n in atTop, 0 ≤ φ n)
    (hlim : Tendsto (fun n => x (φ n)) atTop (𝓝 y)) :
    Tendsto (fun n => x (φ n + ε)) atTop (𝓝 (γ ε)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hev_ball : ∀ᶠ n in atTop, x (φ n) ∈ closedBall y (r / 4) :=
    hlim (closedBall_mem_nhds y (by positivity))
  have hbound : ∀ᶠ n in atTop,
      dist (x (φ n + ε)) (γ ε) ≤ dist (x (φ n)) y * Real.exp ((K_v : ℝ) * ε) := by
    filter_upwards [hev_ball, hφ_nn] with n hn hφn
    let x_n : ℝ → E := fun s => x (φ n + s)
    have hx_n_deriv : IsIntegralCurveOn x_n (fun _ => v) (Icc 0 ε) := fun s hs => by
      have hmaps : MapsTo (fun u => φ n + u) (Icc 0 ε) (Ici 0) :=
        fun u hu => add_nonneg hφn hu.1
      have hadd_d : HasDerivWithinAt (fun u => φ n + u) 1 (Icc 0 ε) s :=
        ((hasDerivAt_const (c := φ n) (x := s)).fun_add
          (hasDerivAt_id' s)).hasDerivWithinAt.congr_deriv (zero_add 1)
      simpa only [x_n, Function.comp_def, one_smul] using
        (hx (φ n + s) (hmaps hs)).scomp s hadd_d hmaps
    have hx_n_ball : ∀ s ∈ Icc 0 ε, x_n s ∈ closedBall y r := fun s hs =>
      ball_subset_closedBall <| IsIntegralCurveOn.mem_ball_of_norm_le hx_n_deriv
        (by simpa only [x_n, add_zero] using hn) hnorm hLε s hs
    have hgr := dist_le_of_trajectories_ODE_of_mem (s := fun _ => closedBall y r)
      (fun _ _ => hlip) hx_n_deriv.continuousOn
      (fun s hs => (hx_n_deriv s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hs))
      (fun s hs => hx_n_ball s (Ico_subset_Icc_self hs))
      hγd.continuousOn
      (fun s hs => (hγd s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hs))
      (fun s hs => hγball s (Ico_subset_Icc_self hs))
      (by simpa only [x_n, add_zero, hγ0] using le_rfl)
      ε ⟨hε.le, le_rfl⟩
    simpa only [x_n, sub_zero] using hgr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) hbound ?_
  have h0 : Tendsto (fun n => dist (x (φ n)) y) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 hlim
  simpa only [zero_mul] using h0.mul_const (Real.exp ((K_v : ℝ) * ε))

/-- **LaSalle cluster-point equilibrium lemma**: if `x` solves `ẋ = v x` on `[0, ∞)` inside a
closed set `K ⊆ U`, `V` is continuous on `U` and nonincreasing along `x`, and `V` strictly
decreases along local solutions starting at any non-equilibrium point `y ∈ K`, then every
subsequential limit `y` of `x(φ n)` (`φ n → ∞`) is an equilibrium (`v y = 0`). -/
theorem eq_zero_of_tendsto_subseq_of_lyapunov {v : E → E} {U K : Set E} {V : E → ℝ} {x : ℝ → E}
    (hU : IsOpen U) (hv : LocallyLipschitzOn U v) (hK : IsClosed K) (hKU : K ⊆ U)
    (hx : IsIntegralCurveOn x (fun _ => v) (Ici 0)) (hxK : ∀ t ≥ 0, x t ∈ K)
    (hV_cont : ContinuousOn V U) (hV_anti : AntitoneOn (V ∘ x) (Ici 0))
    (hV_dec : ∀ y ∈ K, v y ≠ 0 → ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ γ : ℝ → E,
      γ 0 = y → IsIntegralCurveOn γ (fun _ => v) (Icc 0 ε) → (∀ s ∈ Icc 0 ε, γ s ∈ U) →
      V (γ ε) < V y)
    {φ : ℕ → ℝ} (hφ_top : Tendsto φ atTop atTop)
    {y : E} (hlim : Tendsto (fun n => x (φ n)) atTop (𝓝 y)) :
    v y = 0 := by
  by_contra hvy
  have hφ_ev : ∀ᶠ n in atTop, 0 ≤ φ n := hφ_top (eventually_ge_atTop (0 : ℝ))
  have hyK : y ∈ K := hK.mem_of_tendsto hlim (hφ_ev.mono fun n hn => hxK (φ n) hn)
  obtain ⟨ε₀, hε₀, hdec⟩ := hV_dec y hyK hvy
  obtain ⟨r, hr, ε₁, hε₁, K_v, L_v, hsubU, hlip, hnorm, hpl⟩ :=
    exists_isIntegralCurveOn_Icc_of_locallyLipschitzOn hU hv (hKU hyK) 0
  set ε : ℝ := min ε₀ (min ε₁ ((r / 4) / ((L_v : ℝ) + 1)))
  have hε : 0 < ε := lt_min hε₀ (lt_min hε₁ (div_pos (by positivity) (by positivity)))
  have hε_le₁ : ε ≤ ε₁ := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨γ, hγ0, hγd, hγball⟩ := hpl y (mem_closedBall_self (half_pos hr).le)
  have hγ_sub : Icc 0 ε ⊆ Icc (0 - ε₁) (0 + ε₁) :=
    fun s hs => ⟨by linarith [hs.1, hε₁], by linarith [hs.2, hε_le₁]⟩
  have hV_lt : V (γ ε) < V y := hdec ε ⟨hε, min_le_left _ _⟩ γ hγ0 (hγd.mono hγ_sub)
    fun s hs => hsubU (hγball s (hγ_sub hs))
  have hLε_lt : (L_v : ℝ) * (ε - 0) < r - r / 4 := by
    have h1 : (L_v : ℝ) * (ε - 0) ≤ (L_v : ℝ) * ((r / 4) / ((L_v : ℝ) + 1)) := by
      rw [sub_zero]
      exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _))
        L_v.coe_nonneg
    linarith [h1, mul_div_add_one_lt L_v.coe_nonneg (by positivity : 0 < r / 4)]
  have hdist_lim := tendsto_shift_of_tendsto_subseq hε hr hx hlip hnorm hLε_lt hγ0
    (hγd.mono hγ_sub) (fun s hs => hγball s (hγ_sub hs)) hφ_ev hlim
  have hV_eps : Tendsto (fun n => V (x (φ n + ε))) atTop (𝓝 (V (γ ε))) :=
    (hV_cont (γ ε) (hsubU (hγball ε (hγ_sub ⟨hε.le, le_rfl⟩)))).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hdist_lim
        (hφ_ev.mono fun n hn => hKU (hxK (φ n + ε) (add_nonneg hn hε.le))))
  have hV_phi : Tendsto (fun n => V (x (φ n))) atTop (𝓝 (V y)) :=
    (hV_cont y (hKU hyK)).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      hlim (hφ_ev.mono fun n hn => hKU (hxK (φ n) hn)))
  obtain ⟨n₀, hn₀_nn, hn₀_lt⟩ := (hφ_ev.and (hV_eps.eventually (Iio_mem_nhds hV_lt))).exists
  have hV_le : V y ≤ V (x (φ n₀ + ε)) := le_of_tendsto hV_phi
    ((hφ_top.eventually (eventually_ge_atTop (φ n₀ + ε))).mono fun n hn =>
      hV_anti (add_nonneg hn₀_nn hε.le) (le_trans (add_nonneg hn₀_nn hε.le) hn) hn)
  linarith

/-- **Lyapunov convergence from a family of nonincreasing Lyapunov functions**: if `x` stays in
a compact set `K ⊆ U`, `V₀` is a strict Lyapunov function on `K` (yielding equilibrium cluster
points), and every equilibrium `e ∈ K` admits a nonincreasing Lyapunov function `W e` that
vanishes at `e` and controls `dist · e` on `K`, then `x t` converges to some equilibrium
`e ∈ K`. -/
theorem exists_tendsto_of_lyapunov_family {v : E → E} {U K : Set E} {V₀ : E → ℝ}
    {W : E → E → ℝ} {x : ℝ → E}
    (hU : IsOpen U) (hv : LocallyLipschitzOn U v) (hK : IsCompact K) (hKU : K ⊆ U)
    (hx : IsIntegralCurveOn x (fun _ => v) (Ici 0)) (hxK : ∀ t ≥ 0, x t ∈ K)
    (hV_cont : ContinuousOn V₀ U) (hV_anti : AntitoneOn (V₀ ∘ x) (Ici 0))
    (hV_dec : ∀ y ∈ K, v y ≠ 0 → ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ γ : ℝ → E,
      γ 0 = y → IsIntegralCurveOn γ (fun _ => v) (Icc 0 ε) → (∀ s ∈ Icc 0 ε, γ s ∈ U) →
      V₀ (γ ε) < V₀ y)
    (hW_anti : ∀ e ∈ K, v e = 0 → AntitoneOn (fun t => W e (x t)) (Ici 0))
    (hW_tendsto : ∀ e ∈ K, v e = 0 → Tendsto (W e) (𝓝[K] e) (𝓝 0))
    (hW_coercive : ∀ e ∈ K, v e = 0 → ∀ ε > (0 : ℝ), ∃ η > (0 : ℝ),
      ∀ q ∈ K, W e q < η → dist q e < ε) :
    ∃ e ∈ K, v e = 0 ∧ Tendsto x atTop (𝓝 e) := by
  obtain ⟨e, heK, φ, hφ_mono, hlim⟩ :=
    hK.tendsto_subseq fun n : ℕ => hxK (n : ℝ) (Nat.cast_nonneg n)
  have hφ_top : Tendsto (fun n : ℕ => (φ n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop
  have hve : v e = 0 := eq_zero_of_tendsto_subseq_of_lyapunov hU hv hK.isClosed hKU hx hxK hV_cont
    hV_anti hV_dec hφ_top hlim
  have hanti := hW_anti e heK hve
  have hW_lim : Tendsto (fun n => W e (x (φ n : ℝ))) atTop (𝓝 0) :=
    (hW_tendsto e heK hve).comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
      (Eventually.of_forall fun n => hxK (φ n : ℝ) (Nat.cast_nonneg (φ n))))
  refine ⟨e, heK, hve, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨η, hη, hcoerc⟩ := hW_coercive e heK hve ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hW_lim.eventually (Iio_mem_nhds hη))
  refine ⟨(φ N : ℝ), fun t ht => ?_⟩
  have hle := hanti (Nat.cast_nonneg (φ N)) (le_trans (Nat.cast_nonneg (φ N)) ht) ht
  exact hcoerc (x t) (hxK t (le_trans (Nat.cast_nonneg (φ N)) ht)) (hle.trans_lt (hN N le_rfl))

end LaSalle

end Cslib.ForMathlib
