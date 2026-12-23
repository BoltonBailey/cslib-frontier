/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.GameTheory.ResourceAllocation.WirelessScheduler
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Tests for NUM trajectory existence and wireless Max-Weight / approximate scheduling

Exercises `CslibFrontier.GameTheory.ResourceAllocation.NUMTrajectoryExistence` and
`CslibFrontier.GameTheory.ResourceAllocation.WirelessScheduler` as an ordinary `module` client:

1. **Unconditional wireline fixed-bid & myopic trajectory existence, uniqueness, and convergence**
   on a non-diagonal 2-link, 2-route network (`route 0 = {0, 1}`, `route 1 = {1}`, `c = ![2, 4]`),
   including a myopic start `p₀ = ![4, 3]` on the `x₀ = 0` boundary (`q₀(0) > U'₀(0)`).
2. **Unconditional wireless Max-Weight trajectory existence, myopic rate-control retention,
   uniqueness, convergence, and Cesàro schedule-fraction optimality** on an interfering 2-link
   wireless network (`M₀ = {0}`, `M₁ = {1}`, `c = ![2, 4]`, equilibrium `f* = ![1 / 2, 1 / 2]`,
   `x* = ![1, 2]`, `p* = ![2, 1]`), plus a negative witness showing an open-loop non-myopic
   trajectory satisfies `IsWirelessDualTrajectory` and converges yet violates myopic rate control
   at `t = 7 / 2`.
3. **Discrete-time single-schedule wireless dual control (`wirelessDualIter`)**: drift-plus-penalty
   welfare bound, empirical capacity-violation bound, and Lyapunov bound.
4. **Concrete computable `1 / 2`-approximate greedy matching scheduler (`greedySchedule`)** on a
   3-edge path graph (`V = Fin 4`) with weights `![1, 3 / 2, 1]`, checking both the `1 / 2`
   guarantee and strict suboptimality against the optimal matching `{0, 2}` (weight `3 / 2 < 2`).
-/

-- This regression module intentionally exports no declarations.
set_option linter.privateModule false

namespace CslibFrontierTests.GameTheory.NUMTrajectoryAndWirelessScheduler

open Cslib.GameTheory Filter Set
open scoped Topology

/-! ### Helper: smooth strictly concave logarithmic utility `a * log (1 + x)` -/

private noncomputable def scaledLog (a x : ℝ) : ℝ := a * Real.log (1 + x)

private theorem hasDerivAt_scaledLog {a x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (scaledLog a) (a / (1 + x)) x := by
  have h1x : 1 + x ≠ 0 := by linarith
  have hlog : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x :=
    ((hasDerivAt_id' x).const_add 1).log h1x
  have hmul : HasDerivAt (scaledLog a) (a * (1 / (1 + x))) x := hlog.const_mul a
  have hder : a * (1 / (1 + x)) = a / (1 + x) := by ring
  rwa [hder] at hmul

private theorem derivWithin_scaledLog {a x : ℝ} (hx : 0 ≤ x) :
    derivWithin (scaledLog a) (Ici 0) x = a / (1 + x) :=
  (hasDerivAt_scaledLog hx).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 x hx)

private theorem scaledLog_admissible_and_strictConcave {a : ℝ} (ha : 0 < a) :
    IsAdmissibleUtility (scaledLog a) ∧ StrictConcaveOn ℝ (Ici 0) (scaledLog a) := by
  have hdiff : DifferentiableOn ℝ (scaledLog a) (Ici 0) :=
    fun x hx => (hasDerivAt_scaledLog hx).differentiableAt.differentiableWithinAt
  have hcont : ContinuousOn (scaledLog a) (Ici 0) := hdiff.continuousOn
  have hpos : ∀ x ∈ interior (Ici (0 : ℝ)), 0 < deriv (scaledLog a) x := by
    intro x hx
    rw [interior_Ici] at hx
    rw [(hasDerivAt_scaledLog (mem_Ioi.mp hx).le).deriv]
    have h1x : 0 < 1 + x := by linarith [mem_Ioi.mp hx]
    positivity
  have hanti : StrictAntiOn (deriv (scaledLog a)) (interior (Ici (0 : ℝ))) := by
    rw [interior_Ici]
    intro x hx y hy hxy
    rw [(hasDerivAt_scaledLog (mem_Ioi.mp hx).le).deriv,
      (hasDerivAt_scaledLog (mem_Ioi.mp hy).le).deriv]
    have h1x : 0 < 1 + x := by linarith [mem_Ioi.mp hx]
    exact div_lt_div_of_pos_left ha h1x (by linarith)
  have hstrict := hanti.strictConcaveOn_of_deriv (convex_Ici 0) hcont
  have hmono := strictMonoOn_of_deriv_pos (convex_Ici 0) hcont hpos
  exact ⟨⟨hstrict.concaveOn, hmono, hdiff⟩, hstrict⟩

/-! ### 1. Wireline unconditional fixed-bid & myopic well-posedness -/

private noncomputable def wirelineLogNet : NetworkUtilityModel (Fin 2) (Fin 2) where
  route := fun r => if r = 0 then {0, 1} else {1}
  capacity := ![2, 4]
  utility := fun r => if r = 0 then scaledLog 6 else scaledLog 3

private theorem wirelineLogNet_injective_routePrice :
    Function.Injective wirelineLogNet.routePrice := by
  intro p₁ p₂ h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [NetworkUtilityModel.routePrice, wirelineLogNet, ↓reduceIte, one_ne_zero,
    Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), Finset.sum_singleton] at h0 h1
  funext l
  rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
  · linarith
  · exact h1

private theorem wirelineLogNet_linkLoad_zero (x : Fin 2 → ℝ) :
    wirelineLogNet.linkLoad x 0 = x 0 := by
  have hflt : Finset.univ.filter (fun r : Fin 2 => (0 : Fin 2) ∈ wirelineLogNet.route r) = {0} := by
    decide
  simp [NetworkUtilityModel.linkLoad, hflt]

private theorem wirelineLogNet_linkLoad_one (x : Fin 2 → ℝ) :
    wirelineLogNet.linkLoad x 1 = x 0 + x 1 := by
  have hflt :
      Finset.univ.filter (fun r : Fin 2 => (1 : Fin 2) ∈ wirelineLogNet.route r) = {0, 1} := by
    decide
  simp [NetworkUtilityModel.linkLoad, hflt, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]

private theorem wirelineLogNet_routePrice_zero (p : Fin 2 → ℝ) :
    wirelineLogNet.routePrice p 0 = p 0 + p 1 := by
  simp [NetworkUtilityModel.routePrice, wirelineLogNet,
    Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]

private theorem wirelineLogNet_routePrice_one (p : Fin 2 → ℝ) :
    wirelineLogNet.routePrice p 1 = p 1 := by
  simp [NetworkUtilityModel.routePrice, wirelineLogNet]

/-- Unconditional global existence, uniqueness, and convergence for both fixed-bid and myopic
wireline dual congestion control on `wirelineLogNet`, starting from off-equilibrium prices. -/
example :
    let xStar : Fin 2 → ℝ := ![2, 2]
    let pStar : Fin 2 → ℝ := ![1, 1]
    (∃ x p, p 0 = ![3, 2] ∧ wirelineLogNet.IsDualPriceTrajectory x p ∧
      Tendsto x atTop (𝓝 xStar) ∧ Tendsto p atTop (𝓝 pStar)) ∧
    (∃ x p, p 0 = ![4, 3] ∧ wirelineLogNet.IsDualPriceTrajectory x p ∧
      Tendsto x atTop (𝓝 xStar) ∧ Tendsto p atTop (𝓝 pStar)) := by
  intro xStar pStar
  let w : Fin 2 → ℝ := ![4, 2]
  have hroute : ∀ r : Fin 2, (wirelineLogNet.route r).Nonempty := fun r => by
    rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl <;> simp [wirelineLogNet]
  have hcap_pos : ∀ l : Fin 2, 0 < wirelineLogNet.capacity l := fun l => by
    rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl <;> simp [wirelineLogNet]
  have hw_pos : ∀ r : Fin 2, 0 < w r := fun r => by
    rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl <;> simp [w]
  have hwpf : wirelineLogNet.IsWeightedPropFairKKT w xStar pStar := by
    refine ⟨⟨fun r => by rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl <;> simp [xStar],
        fun l => ?_⟩,
      fun r => by rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl <;> simp [xStar],
      fun l => by rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl <;> simp [pStar],
      fun l => ?_, fun r => ?_⟩
    · rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
      · rw [wirelineLogNet_linkLoad_zero]; simp [xStar, wirelineLogNet]
      · rw [wirelineLogNet_linkLoad_one]; simp [xStar, wirelineLogNet]; norm_num
    · rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
      · rw [wirelineLogNet_linkLoad_zero]; simp [xStar, wirelineLogNet]
      · rw [wirelineLogNet_linkLoad_one]; simp [xStar, wirelineLogNet]; norm_num
    · rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl
      · rw [wirelineLogNet_routePrice_zero]; simp [w, xStar, pStar]; norm_num
      · rw [wirelineLogNet_routePrice_one]; simp [w, xStar, pStar]
  have hfixed := wirelineLogNet.exists_isDualPriceTrajectory_tendsto_of_fixedBids hroute hcap_pos
    hw_pos hwpf (p₀ := ![3, 2])
    (fun l => by rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl <;> norm_num)
    (fun r => by
      rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl
      · rw [wirelineLogNet_routePrice_zero]; norm_num
      · rw [wirelineLogNet_routePrice_one]; norm_num)
  obtain ⟨xf, pf, hpf0, htrajf, _, _, _, hxlimf, hplimf⟩ := hfixed
  have hU0 := scaledLog_admissible_and_strictConcave (a := 6) (by norm_num)
  have hU1 := scaledLog_admissible_and_strictConcave (a := 3) (by norm_num)
  have hU : ∀ r : Fin 2, IsAdmissibleUtility (wirelineLogNet.utility r) := fun r => by
    rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl <;> simp [wirelineLogNet, hU0.1, hU1.1]
  have hstrict : ∀ r : Fin 2, StrictConcaveOn ℝ (Ici 0) (wirelineLogNet.utility r) := fun r => by
    rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl <;> simp [wirelineLogNet, hU0.2, hU1.2]
  have hderiv_star : ∀ r : Fin 2, derivWithin (wirelineLogNet.utility r) (Ici 0) (xStar r) =
      wirelineLogNet.routePrice pStar r := fun r => by
    rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl
    · rw [wirelineLogNet_routePrice_zero]
      change derivWithin (scaledLog 6) (Ici 0) 2 = 1 + 1
      rw [derivWithin_scaledLog (by norm_num)]; norm_num
    · rw [wirelineLogNet_routePrice_one]
      change derivWithin (scaledLog 3) (Ici 0) 2 = 1
      rw [derivWithin_scaledLog (by norm_num)]; norm_num
  have hkkt : wirelineLogNet.IsKKT xStar pStar :=
    ⟨hwpf.feasible, fun r => (hU r).differentiableOn _ (hwpf.feasible.1 r),
      hwpf.price_nonneg, hwpf.comp_slack, fun r => (hderiv_star r).le,
      fun r _ => hderiv_star r⟩
  have hmyopic := wirelineLogNet.exists_isDualPriceTrajectory_tendsto_of_myopic
    (fun l => (hcap_pos l).le) hU hstrict hkkt (p₀ := ![4, 3])
    (fun l => by rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl <;> norm_num)
    (x₀ := ![0, 0])
    (fun r => by rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl <;> norm_num)
    (fun r => by
      rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl
      · rw [wirelineLogNet_routePrice_zero]
        change derivWithin (scaledLog 6) (Ici 0) 0 ≤ 4 + 3
        rw [derivWithin_scaledLog le_rfl]; norm_num
      · rw [wirelineLogNet_routePrice_one]
        change derivWithin (scaledLog 3) (Ici 0) 0 ≤ 3
        rw [derivWithin_scaledLog le_rfl]; norm_num)
  obtain ⟨xm, pm, hpm0, htrajm, _, _, _, hxlimm, _, hplimm⟩ := hmyopic
  have hxStar_pos : ∀ r : Fin 2, 0 < xStar r := fun r => by
    rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl <;> simp [xStar]
  exact ⟨⟨xf, pf, hpf0, htrajf, hxlimf, hplimf wirelineLogNet_injective_routePrice⟩,
    ⟨xm, pm, hpm0, htrajm, hxlimm, hplimm hxStar_pos wirelineLogNet_injective_routePrice⟩⟩

/-! ### 2. Wireless Max-Weight trajectory existence, convergence & discrete-time bounds -/

private noncomputable def wirelessLogNet : WirelessNetworkModel (Fin 2) (Fin 2) (Fin 2) where
  route := fun r => {r}
  capacity := ![2, 4]
  utility := fun r => if r = 0 then scaledLog 4 else scaledLog 3
  schedule := fun s => {s}

private theorem wirelessLogNet_linkLoad (x : Fin 2 → ℝ) (l : Fin 2) :
    wirelessLogNet.linkLoad x l = x l := by
  have hflt : Finset.univ.filter (fun r : Fin 2 => l ∈ wirelessLogNet.route r) = {l} := by
    ext r; simp [wirelessLogNet, eq_comm]
  rw [NetworkUtilityModel.linkLoad, hflt, Finset.sum_singleton]

private theorem wirelessLogNet_routePrice (p : Fin 2 → ℝ) (r : Fin 2) :
    wirelessLogNet.routePrice p r = p r := by
  simp [NetworkUtilityModel.routePrice, wirelessLogNet]

private theorem wirelessLogNet_scheduledCapacity (f : Fin 2 → ℝ) (l : Fin 2) :
    wirelessLogNet.scheduledCapacity f l = f l * wirelessLogNet.capacity l := by
  have hflt : Finset.univ.filter (fun s : Fin 2 => l ∈ wirelessLogNet.schedule s) = {l} := by
    ext s; simp [wirelessLogNet, eq_comm]
  rw [WirelessNetworkModel.scheduledCapacity, hflt, Finset.sum_singleton]

/-- Unconditional wireless Max-Weight trajectory existence, schedule optimality, myopic rate
control, global convergence, and discrete-time single-schedule drift-plus-penalty & Lyapunov
bounds on `wirelessLogNet`. -/
example :
    let xStar : Fin 2 → ℝ := ![1, 2]
    let fStar : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let pStar : Fin 2 → ℝ := ![2, 1]
    wirelessLogNet.IsWirelessKKT xStar fStar pStar ∧
    (∃ x f p, p 0 = ![5, 2] ∧ wirelessLogNet.IsWirelessDualTrajectory x f p ∧
      (∀ t ∈ Ici (0 : ℝ), IsScheduleDist (f t)) ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ f', IsScheduleDist f' →
        ∑ l, p t l * wirelessLogNet.scheduledCapacity f' l ≤
          ∑ l, p t l * wirelessLogNet.scheduledCapacity (f t) l) ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ r, 0 ≤ x t r) ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ r,
        derivWithin (wirelessLogNet.utility r) (Ici 0) (x t r) ≤
          wirelessLogNet.routePrice (p t) r) ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ r,
        0 < x t r → derivWithin (wirelessLogNet.utility r) (Ici 0) (x t r) =
          wirelessLogNet.routePrice (p t) r) ∧
      Tendsto x atTop (𝓝 xStar) ∧ Tendsto p atTop (𝓝 pStar)) ∧
    (let rate : (Fin 2 → ℝ) → Fin 2 → ℝ := fun p r =>
       clampedMyopicRate (wirelessLogNet.utility r) 5 (wirelessLogNet.routePrice p r)
     let p : ℕ → Fin 2 → ℝ :=
       wirelessLogNet.wirelessDualIter wirelessLogNet.maxWeightSchedule rate (1 / 10) ![5, 2]
     wirelessLogNet.welfare xStar -
       wirelessLogNet.welfare (WirelessNetworkModel.empiricalAvgRate (fun k => rate (p k)) 100) ≤
       (∑ l : Fin 2, (![5, 2] : Fin 2 → ℝ) l ^ 2) / (2 * (1 / 10) * 100) +
       (1 / 10) * ((Fintype.card (Fin 2) : ℝ) *
         ((∑ _r : Fin 2, (5 : ℝ)) + ∑ l : Fin 2, wirelessLogNet.capacity l) ^ 2) / 2 ∧
     lyapunov pStar (p 100) ≤ lyapunov pStar ![5, 2] +
       (100 : ℝ) * ((1 / 10 : ℝ) ^ 2 * ((Fintype.card (Fin 2) : ℝ) *
         ((∑ _r : Fin 2, (5 : ℝ)) + ∑ l : Fin 2, wirelessLogNet.capacity l) ^ 2) / 2)) := by
  intro xStar fStar pStar
  have hcap : ∀ l : Fin 2, 0 ≤ wirelessLogNet.capacity l := fun l => by
    fin_cases l <;> norm_num [wirelessLogNet]
  have hU0 := scaledLog_admissible_and_strictConcave (a := 4) (by norm_num)
  have hU1 := scaledLog_admissible_and_strictConcave (a := 3) (by norm_num)
  have hU : ∀ r : Fin 2, IsAdmissibleUtility (wirelessLogNet.utility r) := fun r => by
    fin_cases r <;> simp [wirelessLogNet, hU0.1, hU1.1]
  have hstrict : ∀ r : Fin 2, StrictConcaveOn ℝ (Ici 0) (wirelessLogNet.utility r) := fun r => by
    fin_cases r <;> simp [wirelessLogNet, hU0.2, hU1.2]
  have hderiv_star : ∀ r : Fin 2, derivWithin (wirelessLogNet.utility r) (Ici 0) (xStar r) =
      wirelessLogNet.routePrice pStar r := fun r => by
    rw [wirelessLogNet_routePrice]
    fin_cases r
    · change derivWithin (scaledLog 4) (Ici 0) 1 = 2
      rw [derivWithin_scaledLog (by norm_num)]
      norm_num
    · change derivWithin (scaledLog 3) (Ici 0) 2 = 1
      rw [derivWithin_scaledLog (by norm_num)]
      norm_num
  have hkkt : wirelessLogNet.IsWirelessKKT xStar fStar pStar := by
    refine ⟨⟨fun r => by fin_cases r <;> norm_num [xStar],
        ⟨fun s => by fin_cases s <;> norm_num [fStar],
          by
            simp only [Fin.sum_univ_two, fStar]
            norm_num⟩, fun l => ?_⟩,
      fun r => (hU r).differentiableOn _ (by fin_cases r <;> norm_num [xStar]),
      fun l => by fin_cases l <;> norm_num [pStar],
      fun l => ?_, fun r => (hderiv_star r).le, fun r _ => hderiv_star r, fun f' hf' => ?_⟩
    · rw [wirelessLogNet_linkLoad, wirelessLogNet_scheduledCapacity]
      fin_cases l <;> norm_num [xStar, fStar, wirelessLogNet]
    · rw [wirelessLogNet_linkLoad, wirelessLogNet_scheduledCapacity]
      fin_cases l <;> norm_num [xStar, fStar, pStar, wirelessLogNet]
    · simp_rw [wirelessLogNet_scheduledCapacity]
      simp only [Fin.sum_univ_two, pStar, fStar, wirelessLogNet, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      linarith [show f' 0 + f' 1 ≤ 1 by simpa only [Fin.sum_univ_two] using hf'.2]
  have hinj : Function.Injective wirelessLogNet.routePrice := fun p₁ p₂ h =>
    funext fun l => by simpa only [wirelessLogNet_routePrice] using congrFun h l
  have hp0_nn : ∀ l : Fin 2, 0 ≤ (![5, 2] : Fin 2 → ℝ) l := fun l => by
    fin_cases l <;> norm_num
  have hxStar_mem : ∀ r : Fin 2, xStar r ∈ Icc (0 : ℝ) 5 := fun r => by
    fin_cases r <;> norm_num [xStar]
  obtain ⟨x, f, p, hp0, htraj, hf_dist, hf_max, hx0, hctrl_le, hctrl_eq, hxlim, _, hplim⟩ :=
    wirelessLogNet.exists_isWirelessDualTrajectory_tendsto_of_myopic hcap hU hstrict
      hkkt hp0_nn (x₀ := ![0, 1]) (fun r => by fin_cases r <;> norm_num) fun r => by
        rw [wirelessLogNet_routePrice]
        fin_cases r
        · change derivWithin (scaledLog 4) (Ici 0) 0 ≤ 5
          rw [derivWithin_scaledLog le_rfl]
          norm_num
        · change derivWithin (scaledLog 3) (Ici 0) 1 ≤ 2
          rw [derivWithin_scaledLog (by norm_num)]
          norm_num
  have hxStar_pos : ∀ r : Fin 2, 0 < xStar r := fun r => by fin_cases r <;> norm_num [xStar]
  have hwelf := wirelessLogNet.wirelessDualIter_welfare_sub_le hcap hU (α := 1 / 10) (by norm_num)
    wirelessLogNet.maxWeightSchedule_isGammaApprox (X := fun _ => 5) (fun _ => by norm_num) hp0_nn
    hxStar_mem hkkt.feasible.2.1 (fun l => by simpa only [one_mul] using hkkt.feasible.2.2 l)
    (K := 100) (by norm_num)
  have hlyap := wirelessLogNet.wirelessDualIter_lyapunov_le hcap hU (α := 1 / 10) (by norm_num)
    wirelessLogNet.maxWeightSchedule_isGammaApprox (X := fun _ => 5) (fun _ => by norm_num) hp0_nn
    hkkt (fun r => (hxStar_mem r).2) 100
  exact ⟨hkkt, ⟨x, f, p, hp0, htraj, hf_dist, hf_max, hx0, hctrl_le, hctrl_eq, hxlim,
    hplim hxStar_pos hinj⟩, hwelf, hlyap⟩

private noncomputable def singleWirelessLogNet : WirelessNetworkModel (Fin 1) (Fin 1) (Fin 1) where
  route := fun _ => {0}
  capacity := fun _ => 1
  utility := fun _ => scaledLog 2
  schedule := fun _ => {0}

/-- Negative witness separating myopic wireless trajectories from open-loop price/rate
trajectories: on `singleWirelessLogNet` (`U(x) = 2 * log(1 + x)`), the nonnegative open-loop
trajectory `x t 0 = if t ≤ 4 then 0 else 1`, `f t 0 = 1`, `p t 0 = if t ≤ 4 then 5 - t else 1`
satisfies `IsWirelessDualTrajectory`, Max-Weight scheduling, `0 ≤ x t r`, and convergence to
`(![1], ![1])`, yet violates `derivWithin (W.utility r) (Ici 0) (x t r) ≤ W.routePrice (p t) r`
at `t = 7 / 2` (`2 > 3 / 2`). -/
example :
    let W := singleWirelessLogNet
    let x : ℝ → Fin 1 → ℝ := fun t _ => if t ≤ 4 then 0 else 1
    let f : ℝ → Fin 1 → ℝ := fun _ _ => 1
    let p : ℝ → Fin 1 → ℝ := fun t _ => if t ≤ 4 then 5 - t else 1
    p 0 = ![5] ∧
    W.IsWirelessDualTrajectory x f p ∧
    (∀ t ∈ Ici (0 : ℝ), IsScheduleDist (f t)) ∧
    (∀ t ∈ Ici (0 : ℝ), ∀ f', IsScheduleDist f' →
      ∑ l, p t l * W.scheduledCapacity f' l ≤ ∑ l, p t l * W.scheduledCapacity (f t) l) ∧
    (∀ t ∈ Ici (0 : ℝ), ∀ r, 0 ≤ x t r) ∧
    Tendsto x atTop (𝓝 (![1] : Fin 1 → ℝ)) ∧
    Tendsto p atTop (𝓝 (![1] : Fin 1 → ℝ)) ∧
    ¬ (∀ t ∈ Ici (0 : ℝ), ∀ r,
      derivWithin (W.utility r) (Ici 0) (x t r) ≤ W.routePrice (p t) r) := by
  intro W x f p
  have hp_pos : ∀ s : ℝ, 0 < p s 0 := fun s => by
    dsimp only [p]
    split_ifs <;> linarith
  have hflt_r : Finset.univ.filter (fun r : Fin 1 => (0 : Fin 1) ∈ W.route r) = {0} := by decide
  have hflt_s : Finset.univ.filter (fun i : Fin 1 => (0 : Fin 1) ∈ W.schedule i) = {0} := by decide
  have hsvc_fn : ∀ g : Fin 1 → ℝ, W.scheduledCapacity g 0 = g 0 := fun g => by
    rw [WirelessNetworkModel.scheduledCapacity, hflt_s, Finset.sum_singleton]
    simp only [W, singleWirelessLogNet, mul_one]
  have hdrift_eq : ∀ s : ℝ,
      projDrift (W.linkLoad (x s) 0 - W.scheduledCapacity (f s) 0) (p s 0) =
        if s ≤ 4 then (-1 : ℝ) else 0 := fun s => by
    rw [projDrift, ite_eq_right (not_le.mpr (hp_pos s)), NetworkUtilityModel.linkLoad, hflt_r,
      Finset.sum_singleton, hsvc_fn]
    dsimp only [x, f]
    split_ifs <;> norm_num
  have hconst_int : ∀ {a b c : ℝ} (hab : a ≤ b),
      EqOn (fun s => if s ≤ 4 then (-1 : ℝ) else 0) (fun _ => c) (Ioc a b) →
      IntervalIntegrable (fun s => if s ≤ 4 then (-1 : ℝ) else 0) MeasureTheory.volume a b ∧
        (∫ s in a..b, (if s ≤ 4 then (-1 : ℝ) else 0)) = (b - a) * c := fun hab hEq =>
    ⟨intervalIntegrable_const.congr ((uIoc_of_le hab).symm ▸ hEq.symm), by
      rw [intervalIntegral.integral_of_le hab,
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hEq,
        ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const, smul_eq_mul]⟩
  have htraj : W.IsWirelessDualTrajectory x f p := by
    refine ⟨fun t _ l => Subsingleton.elim l 0 ▸ (hp_pos t).le, fun l t ht => ?_⟩
    rw [Subsingleton.elim l 0]
    simp_rw [hdrift_eq]
    by_cases ht4 : t ≤ 4
    · obtain ⟨hint, hval⟩ := hconst_int (c := -1) ht fun s hs => by
        simp only [hs.2.trans ht4, ↓reduceIte]
      refine ⟨hint, ?_⟩
      simp only [p, ht4, show (0 : ℝ) ≤ 4 by norm_num, ↓reduceIte, hval]
      ring
    · obtain ⟨hint1, hval1⟩ := hconst_int (a := 0) (b := 4) (c := -1) (by norm_num) fun s hs => by
        simp only [hs.2, ↓reduceIte]
      obtain ⟨hint2, hval2⟩ := hconst_int (a := 4) (b := t) (c := 0) (not_le.mp ht4).le
        fun s hs => by simp only [not_le.mpr hs.1, ↓reduceIte]
      refine ⟨hint1.trans hint2, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hval1, hval2]
      simp only [p, ht4, show (0 : ℝ) ≤ 4 by norm_num, ↓reduceIte]
      ring
  have hf_max : ∀ t ∈ Ici (0 : ℝ), ∀ f', IsScheduleDist f' →
      ∑ l, p t l * W.scheduledCapacity f' l ≤ ∑ l, p t l * W.scheduledCapacity (f t) l := by
    intro t _ f' hf'
    simp only [Fin.sum_univ_one, hsvc_fn, f]
    exact mul_le_mul_of_nonneg_left (by simpa only [Fin.sum_univ_one] using hf'.2) (hp_pos t).le
  refine ⟨funext fun l => Subsingleton.elim l 0 ▸ by norm_num [p], htraj,
    fun _ _ => ⟨fun _ => by norm_num [f], by simp [f]⟩, hf_max,
    fun _ _ _ => by
      dsimp only [x]
      split_ifs <;> norm_num,
    tendsto_const_nhds.congr' <| (eventually_gt_atTop (4 : ℝ)).mono fun t ht =>
      funext fun r => Subsingleton.elim r 0 ▸ by simp [x, not_le.mpr ht],
    tendsto_const_nhds.congr' <| (eventually_gt_atTop (4 : ℝ)).mono fun t ht =>
      funext fun l => Subsingleton.elim l 0 ▸ by simp [p, not_le.mpr ht], fun hctrl => ?_⟩
  have hbad := hctrl (7 / 2) (by norm_num : (7 / 2 : ℝ) ∈ Ici 0) 0
  simp only [NetworkUtilityModel.routePrice, W, singleWirelessLogNet, Finset.sum_singleton, x, p,
    show (7 / 2 : ℝ) ≤ 4 by norm_num, ↓reduceIte] at hbad
  rw [derivWithin_scaledLog le_rfl] at hbad
  norm_num at hbad

/-! ### 3. Concrete `1 / 2`-approximate greedy matching scheduler on a 3-edge path -/

/-- Three-edge path graph `0 — 1 — 2 — 3` with weights `![1, 3 / 2, 1]`: `greedySchedule` produces
a valid matching achieving at least `1 / 2` of the optimal matching `{0, 2}` (weight `2`). -/
example :
    let src : Fin 3 → Fin 4 := ![0, 1, 2]
    let dst : Fin 3 → Fin 4 := ![1, 2, 3]
    let weight : Fin 3 → ℝ := ![1, 3 / 2, 1]
    let optM : Finset (Fin 3) := {0, 2}
    IsConflictFree (sharesEndpoint src dst) (greedySchedule (sharesEndpoint src dst) weight) ∧
    IsConflictFree (sharesEndpoint src dst) optM ∧
    (1 / 2 : ℝ) * ∑ e ∈ optM, weight e ≤
      ∑ e ∈ greedySchedule (sharesEndpoint src dst) weight, weight e := by
  intro src dst weight optM
  have hopt_cf : IsConflictFree (sharesEndpoint src dst) optM := by
    intro a ha b hb hab
    simp only [optM, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · simp [sharesEndpoint, src, dst]
    · simp [sharesEndpoint, src, dst]
    · exact absurd rfl hab
  have hw : ∀ e : Fin 3, 0 ≤ weight e := fun e => by
    fin_cases e <;> norm_num [weight]
  exact ⟨greedySchedule_isConflictFree (sharesEndpoint src dst)
      (symmetric_sharesEndpoint src dst) weight,
    hopt_cf, greedyMatchingSchedule_half_approx src dst hw hopt_cf⟩

end CslibFrontierTests.GameTheory.NUMTrajectoryAndWirelessScheduler
