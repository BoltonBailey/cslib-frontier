/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.GameTheory.ResourceAllocation.NetworkUtilityMax
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tests and concrete witnesses for NRTV §22.1 Network Utility Maximization and Wireless Max-Weight

Exercises `CslibFrontier.GameTheory.ResourceAllocation.NetworkUtilityMax` as an ordinary `module`
client without exposing internals:

1. **Multi-link wireline network (`R = Fin 2`, `L = Fin 2`, `route 0 = {0, 1}`, `route 1 = {1}`,
   `c = ![2, 4]`)**: non-diagonal full-row-rank routing matrix with strictly concave admissible
   piecewise quadratic-logarithmic utilities, witnessing KKT optimality (`IsKKT`), social
   optimality (`IsSocialOptimum`), price-taking decentralization (Eq. (22.7)), uniqueness of rates
   and Lagrange multipliers, weighted proportional fairness and myopic bid alignment
   (`w = ![4, 2]`, Eqs. (22.8)–(22.12), (22.15)), fixed-bid convergence (`tendsto_of_fixedBids`),
   and an explicit non-stationary Carathéodory dual congestion-control trajectory
   `p(t) = ![1 + e⁻ᵗ, 1 + 2 e⁻ᵗ]`, `x(t) = ![2 - e⁻ᵗ, 2 - e⁻ᵗ]` satisfying `IsDualPriceTrajectory`,
   integral Lyapunov drift (`lyapunov_sub_le_integral`), Lyapunov monotonicity, and global
   convergence to `(x*, p*)`.
2. **Wireline boundary-hitting (`p_l = 0`) and myopic boundary (`q_r > U'_r(0)`) witnesses**:
   - A 1-route, 2-link in-series network (`c = ![1, 3]`, `U₀ = quadLog 4 2 1`, equilibrium
     `x* = ![1]`, `p* = ![2, 0]`) starting at `p(0) = ![5, 3]` with `q₀(0) = 8 > 4 = U'₀(0)` and
     `x₀(t) = 0` on `[0, 1]`, hitting `p₁(1) = 0` transversely with an explicit non-differentiable
     corner (`¬ DifferentiableAt`), entering `x₀(t) > 0` on `(1, ∞)`, and converging globally.
   - A 1-route, 2-link fixed-bid network (`c = ![1, 2]`, `w = ![1]`, `p* = ![1, 0]`) whose slack
     link price hits `p₁(1) = 0` with an explicit corner (`¬ DifferentiableAt`) while satisfying
     `IsDualPriceTrajectory`, Lyapunov monotonicity, and `tendsto_of_fixedBids`.
3. **Boundary `x_r = 0` KKT and convergence witnesses**:
   - Single-link 2-route network with linear utilities `2 x` and `x` where `x* = ![1, 0]`,
     `p* = ![2]` satisfies `IsKKT` with strict inequality `U'_1(0) = 1 < 2 = q*_1`.
   - Single-link 2-route network with strictly concave utilities (`quadLog 4 1 1`, `quadLog 2 1 1`)
     and boundary equilibrium `x* = ![1, 0]`, `p* = ![3]` (`U'_1(0) = 2 < 3 = q*_1`), witnessing
     global rate convergence `x(t) → ![1, 0]` and active-route price convergence `q₀(t) → 3`.
4. **Interfering 2-link wireless network (`WirelessNetworkModel (Fin 2) (Fin 2) (Fin 2)`)**:
   mutually interfering links with schedules `M₀ = {0}`, `M₁ = {1}` and capacities `c = ![2, 4]`,
   witnessing the Max-Weight corner-point identity (Eq. (22.20)), joint rate-and-schedule KKT
   optimality at time-sharing `f* = ![1 / 2, 1 / 2]`, a smooth tie-line trajectory, and an
   explicit schedule-switching / sliding-mode entry trajectory starting strictly off the tie line
   `2 p₀ = 4 p₁` at `p(0) = ![4, 3 / 2]`, switching at `t₀ = log (6 / 5)` from pure schedule
   `![1, 0]` to sliding-mode `![1 / 2, 1 / 2]` with an explicit corner (`¬ DifferentiableAt`)
   while satisfying `IsWirelessDualTrajectory`, Lyapunov monotonicity, and global convergence.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.GameTheory.NetworkUtilityMax

open Cslib.GameTheory Filter MeasureTheory Set
open scoped Topology

/-! ### Smooth strictly concave admissible utility family -/

/-- Smooth strictly concave utility equal to `a x - (b / 2) x^2` on `[0, x₀]` and extended by
`(a x₀ - (b / 2) x₀^2) + (a - b x₀) x₀ log(x / x₀)` for `x > x₀`, with continuous strictly
decreasing positive derivative on `[0, ∞)` whenever `0 < b`, `0 < x₀`, and `0 < a - b x₀`. -/
private noncomputable def quadLog (a b x₀ x : ℝ) : ℝ :=
  if x ≤ x₀ then a * x - (b / 2) * x ^ 2
  else (a * x₀ - (b / 2) * x₀ ^ 2) + (a - b * x₀) * x₀ * Real.log (x / x₀)

private noncomputable def quadLogDeriv (a b x₀ x : ℝ) : ℝ :=
  if x ≤ x₀ then a - b * x else (a - b * x₀) * x₀ / x

private theorem hasDerivAt_quadLog {a b x₀ x : ℝ} (hx₀ : 0 < x₀) :
    HasDerivAt (quadLog a b x₀) (quadLogDeriv a b x₀ x) x := by
  let leftFn : ℝ → ℝ := fun z => a * z - (b / 2) * z ^ 2
  let rightFn : ℝ → ℝ := fun z =>
    (a * x₀ - (b / 2) * x₀ ^ 2) + (a - b * x₀) * x₀ * Real.log (z / x₀)
  have hL : ∀ z, HasDerivAt leftFn (a - b * z) z := fun z => by
    have h1 := (hasDerivAt_id' z).const_mul a
    have h2 := ((hasDerivAt_id' z).pow 2).const_mul (b / 2)
    convert h1.sub h2 using 1
    ring
  have hR : ∀ z, 0 < z → HasDerivAt rightFn ((a - b * x₀) * x₀ / z) z := fun z hz => by
    have hdiv : HasDerivAt (fun w : ℝ => w / x₀) (1 / x₀) z := (hasDerivAt_id' z).div_const x₀
    have hlog : HasDerivAt (fun w : ℝ => Real.log (w / x₀)) ((1 / x₀) / (z / x₀)) z :=
      hdiv.log (div_pos hz hx₀).ne'
    have hmul := (hlog.const_mul ((a - b * x₀) * x₀)).const_add (a * x₀ - (b / 2) * x₀ ^ 2)
    convert hmul using 1
    field_simp [hz.ne', hx₀.ne']
  rcases lt_trichotomy x x₀ with hlt | hEq | hgt
  · have hEq' : quadLog a b x₀ =ᶠ[𝓝 x] leftFn := by
      filter_upwards [Iio_mem_nhds hlt] with z hz
      simp only [quadLog, leftFn, (mem_Iio.mp hz).le, ↓reduceIte]
    simpa only [quadLogDeriv, hlt.le, ↓reduceIte] using (hL x).congr_of_eventuallyEq hEq'
  · subst hEq
    have hleft_w : HasDerivWithinAt (quadLog a b x) (a - b * x) (Iic x) x := by
      have hEq' : EqOn (quadLog a b x) leftFn (Iic x) := fun z hz => by
        simp only [quadLog, leftFn, mem_Iic.mp hz, ↓reduceIte]
      exact ((hL x).hasDerivWithinAt (s := Iic x)).congr hEq' (hEq' le_rfl)
    have hright_w : HasDerivWithinAt (quadLog a b x) (a - b * x) (Ici x) x := by
      have hEq' : EqOn (quadLog a b x) rightFn (Ici x) := fun z hz => by
        rcases eq_or_lt_of_le (mem_Ici.mp hz) with rfl | hzgt
        · simp [quadLog, rightFn, div_self hx₀.ne']
        · simp [quadLog, rightFn, not_le.mpr hzgt]
      have hRx₀ : HasDerivAt rightFn (a - b * x) x := by
        simpa only [mul_div_cancel_right₀ _ hx₀.ne'] using hR x hx₀
      exact (hRx₀.hasDerivWithinAt (s := Ici x)).congr hEq' (hEq' le_rfl)
    have hunion : HasDerivWithinAt (quadLog a b x) (a - b * x) Set.univ x := by
      simpa only [Iic_union_Ici] using hleft_w.union hright_w
    simpa only [quadLogDeriv, le_rfl, ↓reduceIte] using hasDerivWithinAt_univ.mp hunion
  · have hEq' : quadLog a b x₀ =ᶠ[𝓝 x] rightFn := by
      filter_upwards [Ioi_mem_nhds hgt] with z hz
      simp only [quadLog, rightFn, not_le.mpr (mem_Ioi.mp hz), ↓reduceIte]
    simpa only [quadLogDeriv, not_le.mpr hgt, ↓reduceIte] using
      (hR x (hx₀.trans hgt)).congr_of_eventuallyEq hEq'

private theorem derivWithin_quadLog {a b x₀ x : ℝ} (hx₀ : 0 < x₀) (hx : 0 ≤ x) :
    derivWithin (quadLog a b x₀) (Ici 0) x = quadLogDeriv a b x₀ x :=
  (hasDerivAt_quadLog hx₀).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 x hx)

private theorem quadLog_admissible_and_strictConcave {a b x₀ : ℝ}
    (hb : 0 < b) (hx₀ : 0 < x₀) (hpos : 0 < a - b * x₀) :
    IsAdmissibleUtility (quadLog a b x₀) ∧ StrictConcaveOn ℝ (Ici 0) (quadLog a b x₀) := by
  have hdiff : DifferentiableOn ℝ (quadLog a b x₀) (Ici 0) :=
    fun _ _ => (hasDerivAt_quadLog hx₀).differentiableAt.differentiableWithinAt
  have hcont : ContinuousOn (quadLog a b x₀) (Ici 0) := hdiff.continuousOn
  have hderiv_pos : ∀ x ∈ interior (Ici (0 : ℝ)), 0 < deriv (quadLog a b x₀) x := by
    intro x hx
    rw [interior_Ici] at hx
    rw [(hasDerivAt_quadLog hx₀).deriv]
    dsimp only [quadLogDeriv]
    split_ifs with hle
    · nlinarith
    · exact div_pos (mul_pos hpos hx₀) hx
  have hderiv_anti : StrictAntiOn (deriv (quadLog a b x₀)) (interior (Ici (0 : ℝ))) := by
    rw [interior_Ici]
    intro x hx y hy hxy
    rw [(hasDerivAt_quadLog hx₀).deriv, (hasDerivAt_quadLog hx₀).deriv]
    dsimp only [quadLogDeriv]
    split_ifs with hyle hxle hxle
    · nlinarith
    · linarith [not_le.mp hxle]
    · have h1 : a - b * x₀ ≤ a - b * x := by nlinarith
      have h2 : (a - b * x₀) * x₀ / y < a - b * x₀ := by
        rw [div_lt_iff₀ hy]
        nlinarith [not_le.mp hyle]
      linarith
    · exact div_lt_div_of_pos_left (mul_pos hpos hx₀) hx hxy
  have hstrict : StrictConcaveOn ℝ (Ici 0) (quadLog a b x₀) :=
    hderiv_anti.strictConcaveOn_of_deriv (convex_Ici 0) hcont
  have hmono : StrictMonoOn (quadLog a b x₀) (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hcont hderiv_pos
  exact ⟨⟨hstrict.concaveOn, hmono, hdiff⟩, hstrict⟩

/-! ### Carathéodory trajectory and corner helpers -/

private theorem caratheodory_smooth {p d g' : ℝ → ℝ}
    (hp : ∀ s, HasDerivAt p (g' s) s) (hg'_cont : Continuous g')
    (hd : ∀ s ∈ Ici (0 : ℝ), d s = g' s) :
    ∀ t ∈ Ici (0 : ℝ), IntervalIntegrable d volume 0 t ∧ p t = p 0 + ∫ s in (0 : ℝ)..t, d s := by
  intro t ht
  have ht0 : 0 ≤ t := mem_Ici.mp ht
  have hg_int : IntervalIntegrable g' volume 0 t := hg'_cont.intervalIntegrable 0 t
  have hEq : EqOn d g' (uIoo (0 : ℝ) t) := fun s hs =>
    hd s (by rw [uIoo_of_le ht0] at hs; exact hs.1.le)
  have hd_int : IntervalIntegrable d volume 0 t := hg_int.congr_uIoo hEq.symm
  refine ⟨hd_int, ?_⟩
  rw [intervalIntegral.integral_congr_uIoo hEq,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hp s) hg_int]
  ring

private theorem caratheodory_piecewise {p d g₁ g₁' g₂ g₂' : ℝ → ℝ} {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hg₁ : ∀ s, HasDerivAt g₁ (g₁' s) s) (hg₁'_cont : Continuous g₁')
    (hg₂ : ∀ s, HasDerivAt g₂ (g₂' s) s) (hg₂'_cont : Continuous g₂')
    (hmatch : g₁ t₀ = g₂ t₀)
    (hp₁ : ∀ s ∈ Icc 0 t₀, p s = g₁ s)
    (hp₂ : ∀ s ∈ Ici t₀, p s = g₂ s)
    (hd₁ : ∀ s ∈ Ioo 0 t₀, d s = g₁' s)
    (hd₂ : ∀ s ∈ Ioi t₀, d s = g₂' s) :
    ∀ t ∈ Ici (0 : ℝ), IntervalIntegrable d volume 0 t ∧ p t = p 0 + ∫ s in (0 : ℝ)..t, d s := by
  intro t ht
  have ht0 : 0 ≤ t := mem_Ici.mp ht
  rcases le_or_gt t t₀ with hle | hgt
  · have hg_int : IntervalIntegrable g₁' volume 0 t := hg₁'_cont.intervalIntegrable 0 t
    have hEq : EqOn d g₁' (uIoo (0 : ℝ) t) := fun s hs => by
      rw [uIoo_of_le ht0] at hs
      exact hd₁ s ⟨hs.1, hs.2.trans_le hle⟩
    have hd_int : IntervalIntegrable d volume 0 t := hg_int.congr_uIoo hEq.symm
    refine ⟨hd_int, ?_⟩
    rw [intervalIntegral.integral_congr_uIoo hEq,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hg₁ s) hg_int,
      hp₁ t ⟨ht0, hle⟩, hp₁ 0 ⟨le_rfl, ht₀⟩]
    ring
  · have hg1_int : IntervalIntegrable g₁' volume 0 t₀ := hg₁'_cont.intervalIntegrable 0 t₀
    have hEq1 : EqOn d g₁' (uIoo (0 : ℝ) t₀) := fun s hs => by
      rw [uIoo_of_le ht₀] at hs
      exact hd₁ s hs
    have hd1_int : IntervalIntegrable d volume 0 t₀ := hg1_int.congr_uIoo hEq1.symm
    have hg2_int : IntervalIntegrable g₂' volume t₀ t := hg₂'_cont.intervalIntegrable t₀ t
    have hEq2 : EqOn d g₂' (uIoo t₀ t) := fun s hs => by
      rw [uIoo_of_le hgt.le] at hs
      exact hd₂ s hs.1
    have hd2_int : IntervalIntegrable d volume t₀ t := hg2_int.congr_uIoo hEq2.symm
    refine ⟨hd1_int.trans hd2_int, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hd1_int hd2_int,
      intervalIntegral.integral_congr_uIoo hEq1,
      intervalIntegral.integral_congr_uIoo hEq2,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hg₁ s) hg1_int,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hg₂ s) hg2_int,
      hp₁ 0 ⟨le_rfl, ht₀⟩, hp₂ t hgt.le, hmatch]
    ring

private theorem not_differentiableAt_piecewise {p g₁ g₂ : ℝ → ℝ} {t₀ d₁ d₂ : ℝ}
    (ht₀ : 0 < t₀) (hg₁ : HasDerivAt g₁ d₁ t₀) (hg₂ : HasDerivAt g₂ d₂ t₀) (hne : d₁ ≠ d₂)
    (hp₁ : EqOn p g₁ (Icc 0 t₀)) (hp₂ : EqOn p g₂ (Ici t₀)) :
    ¬ DifferentiableAt ℝ p t₀ := by
  intro hdiff
  have h1 : HasDerivWithinAt p d₁ (Icc 0 t₀) t₀ :=
    (hg₁.hasDerivWithinAt (s := Icc 0 t₀)).congr hp₁ (hp₁ ⟨ht₀.le, le_rfl⟩)
  have h2 : HasDerivWithinAt p d₂ (Ici t₀) t₀ :=
    (hg₂.hasDerivWithinAt (s := Ici t₀)).congr hp₂ (hp₂ le_rfl)
  have hu1 : d₁ = deriv p t₀ :=
    (h1.derivWithin (uniqueDiffOn_Icc ht₀ t₀ ⟨ht₀.le, le_rfl⟩)).symm.trans
      (hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc ht₀ t₀ ⟨ht₀.le, le_rfl⟩))
  have hu2 : d₂ = deriv p t₀ :=
    (h2.derivWithin (uniqueDiffOn_Ici t₀ t₀ le_rfl)).symm.trans
      (hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici t₀ t₀ le_rfl))
  exact hne (hu1.trans hu2.symm)

private theorem hasDerivAt_sub_mul (c a s : ℝ) :
    HasDerivAt (fun z : ℝ => c - a * z) (-a) s := by
  have h := (hasDerivAt_const s c).sub ((hasDerivAt_id' s).const_mul a)
  convert h using 1
  ring

private theorem hasDerivAt_const_add_mul_exp_neg (c a s : ℝ) :
    HasDerivAt (fun z : ℝ => c + a * Real.exp (-z)) (-(a * Real.exp (-s))) s := by
  have h := (((hasDerivAt_neg s).exp).const_mul a).const_add c
  convert h using 1
  ring

/-! ### 1. Multi-link wireline network witness (Eqs. (22.1)–(22.15)) -/

section WirelineNetwork

/-- Two-link, two-route wireline network with routing matrix `R = [[1, 0], [1, 1]]`,
capacities `c = ![2, 4]`, and smooth strictly concave utilities `quadLog 8 3 2` and
`quadLog 5 2 2`. -/
private noncomputable def wirelineNet : NetworkUtilityModel (Fin 2) (Fin 2) where
  route := fun r => if r = 0 then {0, 1} else {1}
  capacity := ![2, 4]
  utility := fun r => if r = 0 then quadLog 8 3 2 else quadLog 5 2 2

private theorem wirelineNet_injective_routePrice :
    Function.Injective wirelineNet.routePrice := by
  intro p₁ p₂ h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [NetworkUtilityModel.routePrice, wirelineNet, ↓reduceIte, one_ne_zero,
    Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), Finset.sum_singleton] at h0 h1
  funext l
  rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
  · linarith
  · exact h1

private theorem wirelineNet_admissible_and_strict :
    (∀ r, IsAdmissibleUtility (wirelineNet.utility r)) ∧
      (∀ r, StrictConcaveOn ℝ (Ici 0) (wirelineNet.utility r)) := by
  have h0 := quadLog_admissible_and_strictConcave (a := 8) (b := 3) (x₀ := 2)
    (by norm_num) (by norm_num) (by norm_num)
  have h1 := quadLog_admissible_and_strictConcave (a := 5) (b := 2) (x₀ := 2)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fun r => ?_, fun r => ?_⟩ <;>
    rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl <;>
    simp [wirelineNet, h0, h1]

private theorem wirelineNet_linkLoad_zero (x : Fin 2 → ℝ) :
    wirelineNet.linkLoad x 0 = x 0 := by
  have hflt : Finset.univ.filter (fun r : Fin 2 => (0 : Fin 2) ∈ wirelineNet.route r) = {0} := by
    decide
  simp [NetworkUtilityModel.linkLoad, hflt]

private theorem wirelineNet_linkLoad_one (x : Fin 2 → ℝ) :
    wirelineNet.linkLoad x 1 = x 0 + x 1 := by
  have hflt : Finset.univ.filter (fun r : Fin 2 => (1 : Fin 2) ∈ wirelineNet.route r) = {0, 1} := by
    decide
  simp [NetworkUtilityModel.linkLoad, hflt, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]

private theorem wirelineNet_routePrice_zero (p : Fin 2 → ℝ) :
    wirelineNet.routePrice p 0 = p 0 + p 1 := by
  simp [NetworkUtilityModel.routePrice, wirelineNet, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]

private theorem wirelineNet_routePrice_one (p : Fin 2 → ℝ) :
    wirelineNet.routePrice p 1 = p 1 := by
  simp [NetworkUtilityModel.routePrice, wirelineNet]

/-- KKT optimality, price-taking decentralization (Eq. (22.7)), uniqueness of optimal rates and
link prices, weighted proportional fairness alignment (`w = ![4, 2]`, Eqs. (22.8)–(22.12)),
myopic bid optimality, and fixed-bid dual convergence on `wirelineNet`. -/
example :
    let xStar : Fin 2 → ℝ := ![2, 2]
    let pStar : Fin 2 → ℝ := ![1, 1]
    let w : Fin 2 → ℝ := ![4, 2]
    wirelineNet.IsKKT xStar pStar ∧
    wirelineNet.IsSocialOptimum xStar ∧
    (∀ y, wirelineNet.IsSocialOptimum y → y = xStar) ∧
    (∀ p', wirelineNet.IsKKT xStar p' → p' = pStar) ∧
    wirelineNet.IsWeightedPropFair w xStar ∧
    wirelineNet.IsWeightedPropFairKKT w xStar pStar ∧
    (∀ t : ℝ, 0 ≤ t →
      wirelineNet.utility 0 (t / 2) - t ≤ wirelineNet.utility 0 (4 / 2) - 4) ∧
    (∀ x p, wirelineNet.IsDualPriceTrajectory x p →
      (∀ t ∈ Ici (0 : ℝ), ∀ r, 0 < wirelineNet.routePrice (p t) r) →
      (∀ t ∈ Ici (0 : ℝ), ∀ r, x t r = w r / wirelineNet.routePrice (p t) r) →
      Tendsto x atTop (𝓝 xStar) ∧ Tendsto p atTop (𝓝 pStar)) := by
  intro xStar pStar w
  obtain ⟨hU, hstrict⟩ := wirelineNet_admissible_and_strict
  have hderiv : ∀ r : Fin 2, derivWithin (wirelineNet.utility r) (Ici 0) (xStar r) =
      wirelineNet.routePrice pStar r := by
    intro r
    rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl
    · rw [wirelineNet_routePrice_zero]
      change derivWithin (quadLog 8 3 2) (Ici 0) 2 = 1 + 1
      rw [derivWithin_quadLog (by norm_num) (by norm_num)]
      simp [quadLogDeriv]; norm_num
    · rw [wirelineNet_routePrice_one]
      change derivWithin (quadLog 5 2 2) (Ici 0) 2 = 1
      rw [derivWithin_quadLog (by norm_num) (by norm_num)]
      simp [quadLogDeriv]; norm_num
  have hkkt : wirelineNet.IsKKT xStar pStar := by
    refine ⟨⟨fun r => by rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl <;> simp [xStar],
      fun l => ?_⟩,
      fun l => by rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl <;> simp [pStar],
      fun l => ?_, fun r => (hderiv r).le, fun r _ => hderiv r⟩
    · rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
      · rw [wirelineNet_linkLoad_zero]; simp [xStar, wirelineNet]
      · rw [wirelineNet_linkLoad_one]; simp [xStar, wirelineNet]; norm_num
    · rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
      · rw [wirelineNet_linkLoad_zero]; simp [xStar, wirelineNet]
      · rw [wirelineNet_linkLoad_one]; simp [xStar, wirelineNet]; norm_num
  have hopt : wirelineNet.IsSocialOptimum xStar :=
    hkkt.isSocialOptimum (fun r => (hU r).concaveOn) (fun r => (hU r).differentiableOn)
  have hxpos : ∀ r : Fin 2, 0 < xStar r := fun r => by
    rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl <;> simp [xStar]
  have hmyopic := hkkt.isWeightedPropFairKKT_of_myopicBids hxpos fun r =>
    (hU r).derivWithin_pos (hxpos r).le
  have hw_eq : (fun r => xStar r * derivWithin (wirelineNet.utility r) (Ici 0) (xStar r)) = w := by
    funext r
    rw [hderiv r]
    rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl
    · rw [wirelineNet_routePrice_zero]; simp [xStar, pStar, w]; norm_num
    · rw [wirelineNet_routePrice_one]; simp [xStar, pStar, w]
  rw [hw_eq] at hmyopic
  have hbid0 : ∀ t : ℝ, 0 ≤ t →
      wirelineNet.utility 0 (t / 2) - t ≤ wirelineNet.utility 0 (4 / 2) - 4 :=
    (myopicBid_isMax_iff_derivWithin_eq (hU 0).concaveOn (hU 0).differentiableOn
      (by norm_num) (by norm_num)).mpr (by
        have h42 : (4 : ℝ) / 2 = xStar 0 := by simp [xStar]; norm_num
        rw [h42, hderiv 0, wirelineNet_routePrice_zero]
        simp [pStar]; norm_num)
  have hroute : ∀ r : Fin 2, (wirelineNet.route r).Nonempty := fun r => by
    rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl <;> simp [wirelineNet]
  have hcap : ∀ l : Fin 2, 0 < wirelineNet.capacity l := fun l => by
    rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl <;> simp [wirelineNet]
  have hfixed : ∀ x p, wirelineNet.IsDualPriceTrajectory x p →
      (∀ t ∈ Ici (0 : ℝ), ∀ r, 0 < wirelineNet.routePrice (p t) r) →
      (∀ t ∈ Ici (0 : ℝ), ∀ r, x t r = w r / wirelineNet.routePrice (p t) r) →
      Tendsto x atTop (𝓝 xStar) ∧ Tendsto p atTop (𝓝 pStar) := fun x p htraj hqpos hctrl => by
    obtain ⟨_, hxlim, hplim⟩ :=
      htraj.tendsto_of_fixedBids hroute hcap hmyopic.1 hmyopic.2.1 hqpos hctrl
    exact ⟨hxlim, hplim wirelineNet_injective_routePrice⟩
  exact ⟨hkkt, hopt,
    fun y hy => hy.eq_of_strictConcaveOn hopt hstrict,
    fun p' hp' => hp'.price_eq_of_injective_routePrice hkkt hxpos wirelineNet_injective_routePrice,
    hmyopic.2.2, hmyopic.2.1, hbid0, hfixed⟩

/-- Explicit non-stationary dual congestion-control trajectory on `wirelineNet`:
`p(t) = ![1 + e⁻ᵗ, 1 + 2 e⁻ᵗ]`, `x(t) = ![2 - e⁻ᵗ, 2 - e⁻ᵗ]` satisfies `IsDualPriceTrajectory`,
integral Lyapunov drift, Lyapunov monotonicity, and global convergence
`(x(t), q(t), p(t)) → (x*, q*, p*)`. -/
example :
    let xStar : Fin 2 → ℝ := ![2, 2]
    let pStar : Fin 2 → ℝ := ![1, 1]
    let p : ℝ → Fin 2 → ℝ := fun t => ![1 + Real.exp (-t), 1 + 2 * Real.exp (-t)]
    let x : ℝ → Fin 2 → ℝ := fun t => ![2 - Real.exp (-t), 2 - Real.exp (-t)]
    wirelineNet.IsDualPriceTrajectory x p ∧
    (lyapunov pStar (p 1) - lyapunov pStar (p 0) ≤
      ∫ s in (0 : ℝ)..1,
        ∑ r, (wirelineNet.routePrice (p s) r - wirelineNet.routePrice pStar r) *
          (x s r - xStar r)) ∧
    AntitoneOn (fun t => lyapunov pStar (p t)) (Ici 0) ∧
    Tendsto x atTop (𝓝 xStar) ∧
    Tendsto (fun t => wirelineNet.routePrice (p t)) atTop (𝓝 (wirelineNet.routePrice pStar)) ∧
    Tendsto p atTop (𝓝 pStar) := by
  intro xStar pStar p x
  obtain ⟨hU, hstrict⟩ := wirelineNet_admissible_and_strict
  have hcap : ∀ l : Fin 2, 0 ≤ wirelineNet.capacity l := fun l => by
    rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl <;> simp [wirelineNet]
  have hderiv_star : ∀ r : Fin 2, derivWithin (wirelineNet.utility r) (Ici 0) (xStar r) =
      wirelineNet.routePrice pStar r := fun r => by
    rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl
    · rw [wirelineNet_routePrice_zero]
      change derivWithin (quadLog 8 3 2) (Ici 0) 2 = 1 + 1
      rw [derivWithin_quadLog (by norm_num) (by norm_num)]
      simp [quadLogDeriv]; norm_num
    · rw [wirelineNet_routePrice_one]
      change derivWithin (quadLog 5 2 2) (Ici 0) 2 = 1
      rw [derivWithin_quadLog (by norm_num) (by norm_num)]
      simp [quadLogDeriv]; norm_num
  have hkkt : wirelineNet.IsKKT xStar pStar := by
    refine ⟨⟨fun r => by rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl <;> simp [xStar],
      fun l => ?_⟩,
      fun l => by rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl <;> simp [pStar],
      fun l => ?_, fun r => (hderiv_star r).le, fun r _ => hderiv_star r⟩
    · rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
      · rw [wirelineNet_linkLoad_zero]; simp [xStar, wirelineNet]
      · rw [wirelineNet_linkLoad_one]; simp [xStar, wirelineNet]; norm_num
    · rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
      · rw [wirelineNet_linkLoad_zero]; simp [xStar, wirelineNet]
      · rw [wirelineNet_linkLoad_one]; simp [xStar, wirelineNet]; norm_num
  have hexp_le : ∀ t ∈ Ici (0 : ℝ), Real.exp (-t) ≤ 1 := fun t ht =>
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mem_Ici.mp ht))
  have hx0 : ∀ t ∈ Ici (0 : ℝ), ∀ r : Fin 2, 0 ≤ x t r := fun t ht r => by
    have h1 := hexp_le t ht
    rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl <;>
      change 0 ≤ 2 - Real.exp (-t) <;> linarith
  have hctrl : ∀ t ∈ Ici (0 : ℝ), ∀ r : Fin 2,
      derivWithin (wirelineNet.utility r) (Ici 0) (x t r) = wirelineNet.routePrice (p t) r := by
    intro t ht r
    have hle : 2 - Real.exp (-t) ≤ 2 := by linarith [Real.exp_pos (-t)]
    have hnn : 0 ≤ 2 - Real.exp (-t) := by linarith [hexp_le t ht]
    rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl
    · rw [wirelineNet_routePrice_zero]
      change derivWithin (quadLog 8 3 2) (Ici 0) (2 - Real.exp (-t)) =
        (1 + Real.exp (-t)) + (1 + 2 * Real.exp (-t))
      rw [derivWithin_quadLog (by norm_num) hnn]
      simp only [quadLogDeriv, hle, ↓reduceIte]
      ring
    · rw [wirelineNet_routePrice_one]
      change derivWithin (quadLog 5 2 2) (Ici 0) (2 - Real.exp (-t)) = 1 + 2 * Real.exp (-t)
      rw [derivWithin_quadLog (by norm_num) hnn]
      simp only [quadLogDeriv, hle, ↓reduceIte]
      ring
  have htraj : wirelineNet.IsDualPriceTrajectory x p := by
    refine ⟨fun t _ l => ?_, fun l => ?_⟩
    · have he : 0 < Real.exp (-t) := Real.exp_pos (-t)
      rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
      · change 0 ≤ 1 + Real.exp (-t); linarith
      · change 0 ≤ 1 + 2 * Real.exp (-t); linarith
    · rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
      · refine caratheodory_smooth (g' := fun s => -Real.exp (-s))
          (fun s => by
            have hfun : (fun z => p z 0) = fun z => 1 + Real.exp (-z) := by ext z; rfl
            rw [hfun]
            simpa only [mul_neg_one] using ((hasDerivAt_neg s).exp).const_add 1)
          (by fun_prop) fun s _ => ?_
        have hp_pos : ¬ (p s 0 ≤ 0) := by
          change ¬ (1 + Real.exp (-s) ≤ 0); linarith [Real.exp_pos (-s)]
        simp only [projDrift, hp_pos, ↓reduceIte, wirelineNet_linkLoad_zero]
        change (2 - Real.exp (-s)) - 2 = -Real.exp (-s)
        ring
      · refine caratheodory_smooth (g' := fun s => -(2 * Real.exp (-s)))
          (fun s => by
            have hfun : (fun z => p z 1) = fun z => 1 + 2 * Real.exp (-z) := by ext z; rfl
            rw [hfun]
            exact hasDerivAt_const_add_mul_exp_neg 1 2 s)
          (by fun_prop) fun s _ => ?_
        have hp_pos : ¬ (p s 1 ≤ 0) := by
          change ¬ (1 + 2 * Real.exp (-s) ≤ 0); linarith [Real.exp_pos (-s)]
        simp only [projDrift, hp_pos, ↓reduceIte, wirelineNet_linkLoad_one]
        change (2 - Real.exp (-s)) + (2 - Real.exp (-s)) - 4 = -(2 * Real.exp (-s))
        ring
  have hx_int : ∀ r : Fin 2, IntervalIntegrable (fun s => x s r) volume 0 1 := fun r => by
    rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl <;>
      exact (show Continuous fun s : ℝ => 2 - Real.exp (-s) by fun_prop).intervalIntegrable 0 1
  have hdrift_int := htraj.lyapunov_sub_le_integral hkkt.feasible hkkt.price_nonneg
    hkkt.comp_slack le_rfl zero_le_one hx_int
  have hanti := htraj.antitoneOn_lyapunov_of_myopic hU hkkt hx0
    (fun t ht r => (hctrl t ht r).le) (fun t ht r _ => hctrl t ht r)
  obtain ⟨hxlim, hqlim, hplim⟩ := htraj.tendsto_of_myopic hcap hU hstrict hkkt hx0
    (fun t ht r => (hctrl t ht r).le) (fun t ht r _ => hctrl t ht r)
  have hxStar_pos : ∀ r : Fin 2, 0 < xStar r := fun r => by
    rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl <;> simp [xStar]
  exact ⟨htraj, hdrift_int, hanti, hxlim,
    tendsto_pi_nhds.mpr fun r => hqlim r (hxStar_pos r),
    hplim hxStar_pos wirelineNet_injective_routePrice⟩

/-- Wireline boundary-hitting (`p_1 = 0`) and myopic-boundary (`q_0 > U'_0(0)`) witness:
on a 1-route, 2-link in-series network (`c = ![1, 3]`, `U_0 = quadLog 4 2 1`, equilibrium
`x* = ![1]`, `p* = ![2, 0]`), starting at `p(0) = ![5, 3]` gives `q_0(0) = 8 > 4 = U'_0(0)` with
`x_0(t) = 0` on `[0, 1]`, hits `p_1(1) = 0` transversely with an explicit non-differentiable corner
(left derivative `-3`, right derivative `0`), activates `x_0(t) = 1 - e^{-(t - 1)/2} > 0` on
`(1, ∞)`, and satisfies `IsDualPriceTrajectory`, Lyapunov monotonicity, and global convergence. -/
example :
    let M : NetworkUtilityModel (Fin 1) (Fin 2) :=
      { route := fun _ => {0, 1}
        capacity := ![1, 3]
        utility := fun _ => quadLog 4 2 1 }
    let xStar : Fin 1 → ℝ := ![1]
    let pStar : Fin 2 → ℝ := ![2, 0]
    let p : ℝ → Fin 2 → ℝ := fun t =>
      ![if t ≤ 1 then 5 - t else 2 + 2 * Real.exp (-(t - 1) / 2),
        if t ≤ 1 then 3 - 3 * t else 0]
    let x : ℝ → Fin 1 → ℝ := fun t => ![if t ≤ 1 then 0 else 1 - Real.exp (-(t - 1) / 2)]
    M.IsKKT xStar pStar ∧
    M.IsDualPriceTrajectory x p ∧
    ¬ DifferentiableAt ℝ (fun s => p s 1) 1 ∧
    derivWithin (M.utility 0) (Ici 0) 0 < M.routePrice (p 0) 0 ∧
    AntitoneOn (fun t => lyapunov pStar (p t)) (Ici 0) ∧
    Tendsto x atTop (𝓝 xStar) ∧
    Tendsto (fun t => M.routePrice (p t) 0) atTop (𝓝 (M.routePrice pStar 0)) := by
  intro M xStar pStar p x
  have hU0 := quadLog_admissible_and_strictConcave (a := 4) (b := 2) (x₀ := 1)
    (by norm_num) (by norm_num) (by norm_num)
  have hU : ∀ r : Fin 1, IsAdmissibleUtility (M.utility r) := fun _ => hU0.1
  have hstrict : ∀ r : Fin 1, StrictConcaveOn ℝ (Ici 0) (M.utility r) := fun _ => hU0.2
  have hcap : ∀ l : Fin 2, 0 ≤ M.capacity l := fun l => by
    rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl <;> simp [M]
  have hload : ∀ (y : Fin 1 → ℝ) (l : Fin 2), M.linkLoad y l = y 0 := fun y l => by
    have hflt : Finset.univ.filter (fun r : Fin 1 => l ∈ M.route r) = {0} := by
      ext r; rw [Subsingleton.elim r 0]
      rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl <;> simp [M]
    rw [NetworkUtilityModel.linkLoad, hflt, Finset.sum_singleton]
  have hq : ∀ (q : Fin 2 → ℝ), M.routePrice q 0 = q 0 + q 1 := fun q => by
    simp [NetworkUtilityModel.routePrice, M, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
  have hderiv_star : derivWithin (M.utility 0) (Ici 0) (xStar 0) = M.routePrice pStar 0 := by
    rw [hq]
    change derivWithin (quadLog 4 2 1) (Ici 0) 1 = 2 + 0
    rw [derivWithin_quadLog (by norm_num) (by norm_num)]
    simp [quadLogDeriv]; norm_num
  have hkkt : M.IsKKT xStar pStar := by
    refine ⟨⟨fun r => by rw [Subsingleton.elim r 0]; simp [xStar], fun l => ?_⟩,
      fun l => by rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl <;> simp [pStar],
      fun l => ?_,
      fun r => by rw [Subsingleton.elim r 0]; exact hderiv_star.le,
      fun r _ => by rw [Subsingleton.elim r 0]; exact hderiv_star⟩
    · rw [hload]; rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl <;> simp [M, xStar]
    · rw [hload]; rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl <;> simp [M, xStar, pStar]
  have hx0 : ∀ t ∈ Ici (0 : ℝ), ∀ r : Fin 1, 0 ≤ x t r := fun t _ r => by
    rw [Subsingleton.elim r 0]
    change 0 ≤ if t ≤ 1 then (0 : ℝ) else 1 - Real.exp (-(t - 1) / 2)
    split_ifs with hle
    · exact le_rfl
    · have hexp : Real.exp (-(t - 1) / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [not_le.mp hle])
      linarith
  have hctrl_le : ∀ t ∈ Ici (0 : ℝ), ∀ r : Fin 1,
      derivWithin (M.utility r) (Ici 0) (x t r) ≤ M.routePrice (p t) r := by
    intro t _ r
    rw [Subsingleton.elim r 0, hq]
    by_cases hle : t ≤ 1
    · change derivWithin (quadLog 4 2 1) (Ici 0) (if t ≤ 1 then 0 else _) ≤
        (if t ≤ 1 then 5 - t else _) + (if t ≤ 1 then 3 - 3 * t else _)
      simp only [hle, ↓reduceIte]
      rw [derivWithin_quadLog (by norm_num) le_rfl]
      simp only [quadLogDeriv, zero_le_one, ↓reduceIte]
      linarith
    · have hgt : 1 < t := not_le.mp hle
      have hexp_pos : 0 < Real.exp (-(t - 1) / 2) := Real.exp_pos _
      have hexp_le : Real.exp (-(t - 1) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      change derivWithin (quadLog 4 2 1) (Ici 0)
          (if t ≤ 1 then 0 else 1 - Real.exp (-(t - 1) / 2)) ≤
        (if t ≤ 1 then 5 - t else 2 + 2 * Real.exp (-(t - 1) / 2)) +
        (if t ≤ 1 then 3 - 3 * t else 0)
      simp only [hle, ↓reduceIte]
      rw [derivWithin_quadLog (by norm_num) (by linarith)]
      simp only [quadLogDeriv, show 1 - Real.exp (-(t - 1) / 2) ≤ 1 by linarith, ↓reduceIte]
      linarith
  have hctrl_eq : ∀ t ∈ Ici (0 : ℝ), ∀ r : Fin 1, 0 < x t r →
      derivWithin (M.utility r) (Ici 0) (x t r) = M.routePrice (p t) r := by
    intro t _ r hxpos
    rw [Subsingleton.elim r 0, hq]
    rw [Subsingleton.elim r 0] at hxpos
    by_cases hle : t ≤ 1
    · change 0 < if t ≤ 1 then (0 : ℝ) else _ at hxpos
      simp only [hle, ↓reduceIte, lt_self_iff_false] at hxpos
    · have hgt : 1 < t := not_le.mp hle
      have hexp_pos : 0 < Real.exp (-(t - 1) / 2) := Real.exp_pos _
      have hexp_le : Real.exp (-(t - 1) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      change derivWithin (quadLog 4 2 1) (Ici 0)
          (if t ≤ 1 then 0 else 1 - Real.exp (-(t - 1) / 2)) =
        (if t ≤ 1 then 5 - t else 2 + 2 * Real.exp (-(t - 1) / 2)) +
        (if t ≤ 1 then 3 - 3 * t else 0)
      simp only [hle, ↓reduceIte]
      rw [derivWithin_quadLog (by norm_num) (by linarith)]
      simp only [quadLogDeriv, show 1 - Real.exp (-(t - 1) / 2) ≤ 1 by linarith, ↓reduceIte]
      ring
  have hd_g2_0 : ∀ s : ℝ, HasDerivAt (fun z => 2 + 2 * Real.exp (-(z - 1) / 2))
      (-Real.exp (-(s - 1) / 2)) s := fun s => by
    have hlin : HasDerivAt (fun z : ℝ => -(z - 1) / 2) (-1 / 2) s := by
      have hfun : (fun z : ℝ => -(z - 1) / 2) = fun z => (1 / 2 : ℝ) - (1 / 2) * z := by
        ext z; ring
      rw [hfun]
      simpa only [neg_div] using hasDerivAt_sub_mul (1 / 2) (1 / 2) s
    have h2 := ((hlin.exp).const_mul 2).const_add 2
    convert h2 using 1
    ring
  have htraj : M.IsDualPriceTrajectory x p := by
    refine ⟨fun t ht l => ?_, fun l => ?_⟩
    · rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
      · change 0 ≤ if t ≤ 1 then 5 - t else 2 + 2 * Real.exp (-(t - 1) / 2)
        split_ifs with hle
        · linarith
        · linarith [Real.exp_pos (-(t - 1) / 2)]
      · change 0 ≤ if t ≤ 1 then 3 - 3 * t else 0
        split_ifs with hle
        · linarith
        · exact le_rfl
    · rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
      · refine caratheodory_piecewise (t₀ := 1) zero_le_one
          (g₁ := fun z => 5 - z) (g₁' := fun _ => -1)
          (g₂ := fun z => 2 + 2 * Real.exp (-(z - 1) / 2))
          (g₂' := fun z => -Real.exp (-(z - 1) / 2))
          (fun s => by simpa only [one_mul] using hasDerivAt_sub_mul 5 1 s)
          continuous_const hd_g2_0 (by fun_prop) (by norm_num)
          (fun s hs => by change (if s ≤ 1 then 5 - s else _) = 5 - s; simp [hs.2])
          (fun s hs => by
            change (if s ≤ 1 then 5 - s else 2 + 2 * Real.exp (-(s - 1) / 2)) =
              2 + 2 * Real.exp (-(s - 1) / 2)
            rcases eq_or_lt_of_le (mem_Ici.mp hs) with rfl | hgt
            · norm_num
            · simp [not_le.mpr hgt])
          (fun s hs => by
            rw [hload]
            have hp_pos : ¬ (p s 0 ≤ 0) := by
              change ¬ ((if s ≤ 1 then 5 - s else _) ≤ 0)
              simp only [hs.2.le, ↓reduceIte]; linarith [hs.2]
            simp only [projDrift, hp_pos, ↓reduceIte]
            change (if s ≤ 1 then (0 : ℝ) else _) - 1 = -1
            simp [hs.2.le])
          (fun s hs => by
            rw [hload]
            have hnot : ¬ (s ≤ 1) := not_le.mpr (mem_Ioi.mp hs)
            have hp_pos : ¬ (p s 0 ≤ 0) := by
              change ¬ ((if s ≤ 1 then 5 - s else 2 + 2 * Real.exp (-(s - 1) / 2)) ≤ 0)
              simp only [hnot, ↓reduceIte]; linarith [Real.exp_pos (-(s - 1) / 2)]
            simp only [projDrift, hp_pos, ↓reduceIte]
            change (if s ≤ 1 then (0 : ℝ) else 1 - Real.exp (-(s - 1) / 2)) - 1 =
              -Real.exp (-(s - 1) / 2)
            simp only [hnot, ↓reduceIte]; ring)
      · refine caratheodory_piecewise (t₀ := 1) zero_le_one
          (g₁ := fun z => 3 - 3 * z) (g₁' := fun _ => -3)
          (g₂ := fun _ => 0) (g₂' := fun _ => 0)
          (fun s => hasDerivAt_sub_mul 3 3 s)
          continuous_const (fun s => hasDerivAt_const s (0 : ℝ)) continuous_const (by norm_num)
          (fun s hs => by change (if s ≤ 1 then 3 - 3 * s else 0) = 3 - 3 * s; simp [hs.2])
          (fun s hs => by
            change (if s ≤ 1 then 3 - 3 * s else 0) = 0
            rcases eq_or_lt_of_le (mem_Ici.mp hs) with rfl | hgt
            · norm_num
            · simp [not_le.mpr hgt])
          (fun s hs => by
            rw [hload]
            have hp_pos : ¬ (p s 1 ≤ 0) := by
              change ¬ ((if s ≤ 1 then 3 - 3 * s else 0) ≤ 0)
              simp only [hs.2.le, ↓reduceIte]; linarith [hs.2]
            simp only [projDrift, hp_pos, ↓reduceIte]
            change (if s ≤ 1 then (0 : ℝ) else _) - 3 = -3
            simp [hs.2.le])
          (fun s hs => by
            rw [hload]
            have hnot : ¬ (s ≤ 1) := not_le.mpr (mem_Ioi.mp hs)
            have hp_zero : p s 1 ≤ 0 := by
              change (if s ≤ 1 then 3 - 3 * s else 0) ≤ 0; simp [hnot]
            simp only [projDrift, hp_zero, ↓reduceIte]
            change max ((if s ≤ 1 then (0 : ℝ) else 1 - Real.exp (-(s - 1) / 2)) - 3) 0 = 0
            simp only [hnot, ↓reduceIte]
            exact max_eq_right (by linarith [Real.exp_pos (-(s - 1) / 2)]))
  have hcorner : ¬ DifferentiableAt ℝ (fun s => p s 1) 1 :=
    not_differentiableAt_piecewise zero_lt_one
      (g₁ := fun z => 3 - 3 * z) (g₂ := fun _ => 0) (d₁ := -3) (d₂ := 0)
      (hasDerivAt_sub_mul 3 3 1)
      (hasDerivAt_const (1 : ℝ) (0 : ℝ))
      (by norm_num)
      (fun s hs => by change (if s ≤ 1 then 3 - 3 * s else 0) = 3 - 3 * s; simp [hs.2])
      (fun s hs => by
        change (if s ≤ 1 then 3 - 3 * s else 0) = 0
        rcases eq_or_lt_of_le (mem_Ici.mp hs) with rfl | hgt
        · norm_num
        · simp [not_le.mpr hgt])
  have hq0_gt : derivWithin (M.utility 0) (Ici 0) 0 < M.routePrice (p 0) 0 := by
    rw [hq]
    change derivWithin (quadLog 4 2 1) (Ici 0) 0 < (if (0 : ℝ) ≤ 1 then 5 - 0 else _) +
      (if (0 : ℝ) ≤ 1 then 3 - 3 * 0 else _)
    rw [derivWithin_quadLog (by norm_num) le_rfl]
    simp [quadLogDeriv]; norm_num
  have hanti := htraj.antitoneOn_lyapunov_of_myopic hU hkkt hx0 hctrl_le hctrl_eq
  obtain ⟨hxlim, hqlim, _⟩ := htraj.tendsto_of_myopic hcap hU hstrict hkkt hx0 hctrl_le hctrl_eq
  exact ⟨hkkt, htraj, hcorner, hq0_gt, hanti, hxlim, hqlim 0 (by simp [xStar])⟩

/-- Fixed-bid boundary-hitting (`p_1 = 0`) witness: on a 1-route, 2-link network with slack link 1
(`route _ = {0}`, `c = ![1, 2]`, `w = ![1]`, `x* = ![1]`, `p* = ![1, 0]`), the trajectory
`p(t) = ![1, max (2 - 2 t) 0]`, `x(t) = ![1]` hits `p_1(1) = 0` with an explicit non-differentiable
corner yet satisfies `IsDualPriceTrajectory`, Lyapunov monotonicity, and `tendsto_of_fixedBids`. -/
example :
    let M : NetworkUtilityModel (Fin 1) (Fin 2) :=
      { route := fun _ => {0}
        capacity := ![1, 2]
        utility := fun _ x => x }
    let w : Fin 1 → ℝ := ![1]
    let xStar : Fin 1 → ℝ := ![1]
    let pStar : Fin 2 → ℝ := ![1, 0]
    let p : ℝ → Fin 2 → ℝ := fun t => ![1, if t ≤ 1 then 2 - 2 * t else 0]
    let x : ℝ → Fin 1 → ℝ := fun _ => ![1]
    M.IsWeightedPropFairKKT w xStar pStar ∧
    M.IsDualPriceTrajectory x p ∧
    ¬ DifferentiableAt ℝ (fun s => p s 1) 1 ∧
    AntitoneOn (fun t => lyapunov pStar (p t)) (Ici 0) ∧
    Tendsto x atTop (𝓝 xStar) := by
  intro M w xStar pStar p x
  have hroute : ∀ r : Fin 1, (M.route r).Nonempty := fun r => by
    rw [Subsingleton.elim r 0]; simp [M]
  have hcap : ∀ l : Fin 2, 0 < M.capacity l := fun l => by
    rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl <;> simp [M]
  have hw : ∀ r : Fin 1, 0 < w r := fun r => by rw [Subsingleton.elim r 0]; simp [w]
  have hload0 : ∀ y : Fin 1 → ℝ, M.linkLoad y 0 = y 0 := fun y => by
    have hflt : Finset.univ.filter (fun r : Fin 1 => (0 : Fin 2) ∈ M.route r) = {0} := by
      ext r; rw [Subsingleton.elim r 0]; simp [M]
    rw [NetworkUtilityModel.linkLoad, hflt, Finset.sum_singleton]
  have hload1 : ∀ y : Fin 1 → ℝ, M.linkLoad y 1 = 0 := fun y => by
    have hflt : Finset.univ.filter (fun r : Fin 1 => (1 : Fin 2) ∈ M.route r) = ∅ := by
      ext r; rw [Subsingleton.elim r 0]; simp [M]
    rw [NetworkUtilityModel.linkLoad, hflt, Finset.sum_empty]
  have hq : ∀ q : Fin 2 → ℝ, M.routePrice q 0 = q 0 := fun q => by
    simp [NetworkUtilityModel.routePrice, M]
  have hkkt : M.IsWeightedPropFairKKT w xStar pStar := by
    refine ⟨⟨fun r => by rw [Subsingleton.elim r 0]; simp [xStar], fun l => ?_⟩,
      fun r => by rw [Subsingleton.elim r 0]; simp [xStar],
      fun l => by rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl <;> simp [pStar],
      fun l => ?_,
      fun r => by rw [Subsingleton.elim r 0, hq]; simp [w, xStar, pStar]⟩
    · rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
      · rw [hload0]; simp [M, xStar]
      · rw [hload1]; simp [M]
    · rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
      · rw [hload0]; simp [M, xStar, pStar]
      · rw [hload1]; simp [M, pStar]
  have htraj : M.IsDualPriceTrajectory x p := by
    refine ⟨fun t _ l => ?_, fun l => ?_⟩
    · rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
      · simp [p]
      · change 0 ≤ if t ≤ 1 then 2 - 2 * t else 0
        split_ifs with hle <;> linarith
    · rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
      · refine caratheodory_smooth (g' := fun _ => 0)
          (fun s => by
            have hfun : (fun z => p z 0) = fun _ => 1 := by ext z; rfl
            rw [hfun]; exact hasDerivAt_const s (1 : ℝ))
          continuous_const fun s _ => ?_
        rw [hload0]
        have hp_pos : ¬ (p s 0 ≤ 0) := by change ¬ ((1 : ℝ) ≤ 0); norm_num
        simp [projDrift, hp_pos, x, M]
      · refine caratheodory_piecewise (t₀ := 1) zero_le_one
          (g₁ := fun z => 2 - 2 * z) (g₁' := fun _ => -2)
          (g₂ := fun _ => 0) (g₂' := fun _ => 0)
          (fun s => hasDerivAt_sub_mul 2 2 s)
          continuous_const (fun s => hasDerivAt_const s (0 : ℝ)) continuous_const (by norm_num)
          (fun s hs => by change (if s ≤ 1 then 2 - 2 * s else 0) = 2 - 2 * s; simp [hs.2])
          (fun s hs => by
            change (if s ≤ 1 then 2 - 2 * s else 0) = 0
            rcases eq_or_lt_of_le (mem_Ici.mp hs) with rfl | hgt
            · norm_num
            · simp [not_le.mpr hgt])
          (fun s hs => by
            rw [hload1]
            have hp_pos : ¬ (p s 1 ≤ 0) := by
              change ¬ ((if s ≤ 1 then 2 - 2 * s else 0) ≤ 0)
              simp only [hs.2.le, ↓reduceIte]; linarith [hs.2]
            simp [projDrift, hp_pos, M])
          (fun s hs => by
            rw [hload1]
            have hnot : ¬ (s ≤ 1) := not_le.mpr (mem_Ioi.mp hs)
            have hp_zero : p s 1 ≤ 0 := by
              change (if s ≤ 1 then 2 - 2 * s else 0) ≤ 0; simp [hnot]
            simp [projDrift, hp_zero, M])
  have hcorner : ¬ DifferentiableAt ℝ (fun s => p s 1) 1 :=
    not_differentiableAt_piecewise zero_lt_one
      (g₁ := fun z => 2 - 2 * z) (g₂ := fun _ => 0) (d₁ := -2) (d₂ := 0)
      (hasDerivAt_sub_mul 2 2 1)
      (hasDerivAt_const (1 : ℝ) (0 : ℝ)) (by norm_num)
      (fun s hs => by change (if s ≤ 1 then 2 - 2 * s else 0) = 2 - 2 * s; simp [hs.2])
      (fun s hs => by
        change (if s ≤ 1 then 2 - 2 * s else 0) = 0
        rcases eq_or_lt_of_le (mem_Ici.mp hs) with rfl | hgt
        · norm_num
        · simp [not_le.mpr hgt])
  have hqpos : ∀ t ∈ Ici (0 : ℝ), ∀ r : Fin 1, 0 < M.routePrice (p t) r := fun t _ r => by
    rw [Subsingleton.elim r 0, hq]; simp [p]
  have hctrl : ∀ t ∈ Ici (0 : ℝ), ∀ r : Fin 1, x t r = w r / M.routePrice (p t) r := fun t _ r => by
    rw [Subsingleton.elim r 0, hq]; simp [x, w, p]
  have hanti := htraj.antitoneOn_lyapunov_of_fixedBids hw hkkt hqpos hctrl
  obtain ⟨_, hxlim, _⟩ := htraj.tendsto_of_fixedBids hroute hcap hw hkkt hqpos hctrl
  exact ⟨hkkt, htraj, hcorner, hanti, hxlim⟩

end WirelineNetwork

/-! ### 2. Boundary `x_r = 0` KKT witness -/

section BoundaryZeroRate

/-- Single-link 2-route network with linear utilities `U₀(x) = 2 x` and `U₁(x) = x`, where the
unique optimal allocation `x* = ![1, 0]` has `x* 1 = 0` and strict inequality
`U'₁(0) = 1 < 2 = q*₁`, witnessing boundary KKT handling. -/
example :
    let M : NetworkUtilityModel (Fin 2) (Fin 1) :=
      { route := fun _ => {0}
        capacity := fun _ => 1
        utility := fun r x => if r = 0 then 2 * x else x }
    M.IsKKT ![1, 0] ![2] ∧ M.IsSocialOptimum ![1, 0] ∧
      derivWithin (M.utility 1) (Ici 0) ((![1, 0] : Fin 2 → ℝ) 1) < M.routePrice ![2] 1 := by
  intro M
  have hflt : Finset.univ.filter (fun r : Fin 2 => (0 : Fin 1) ∈ M.route r) = {0, 1} := by decide
  have hload : M.linkLoad ![1, 0] 0 = 1 := by
    rw [NetworkUtilityModel.linkLoad, hflt, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
    norm_num
  have hq : ∀ r : Fin 2, M.routePrice ![2] r = 2 := fun _ => by
    simp [NetworkUtilityModel.routePrice, M]
  have hd0 : ∀ x ≥ 0, derivWithin (M.utility 0) (Ici 0) x = 2 := fun x hx => by
    have hfun : M.utility 0 = fun z => 2 * z := by ext z; simp [M]
    rw [hfun]
    simpa only [mul_one] using
      ((hasDerivAt_id' x).const_mul (2 : ℝ)).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 x hx)
  have hd1 : ∀ x ≥ 0, derivWithin (M.utility 1) (Ici 0) x = 1 := fun x hx => by
    have hfun : M.utility 1 = fun z => z := by ext z; simp [M]
    rw [hfun]
    exact (hasDerivAt_id' x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 x hx)
  have hkkt : M.IsKKT ![1, 0] ![2] := by
    refine ⟨⟨fun r => by rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl <;> norm_num,
      fun l => ?_⟩,
      fun l => by rw [Subsingleton.elim l 0]; norm_num, fun l => ?_, fun r => ?_, fun r hr => ?_⟩
    · rw [Subsingleton.elim l 0, hload]
    · rw [Subsingleton.elim l 0, hload]; change (2 : ℝ) * (1 - 1) = 0; ring
    · rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl
      · rw [hq 0]; change derivWithin (M.utility 0) (Ici 0) 1 ≤ 2; rw [hd0 1 zero_le_one]
      · rw [hq 1]; change derivWithin (M.utility 1) (Ici 0) 0 ≤ 2; rw [hd1 0 le_rfl]; norm_num
    · rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl
      · rw [hq 0]; change derivWithin (M.utility 0) (Ici 0) 1 = 2; exact hd0 1 zero_le_one
      · simp at hr
  have hU : ∀ r : Fin 2, IsAdmissibleUtility (M.utility r) := fun r => by
    rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl
    · simpa only [M, ↓reduceIte] using
        KellyGame.isAdmissibleUtility_linear (by norm_num : (0 : ℝ) < 2)
    · have hfun : M.utility 1 = fun x => 1 * x := by ext x; simp [M]
      rw [hfun]
      exact KellyGame.isAdmissibleUtility_linear zero_lt_one
  refine ⟨hkkt, hkkt.isSocialOptimum (fun r => (hU r).concaveOn) (fun r => (hU r).differentiableOn),
    ?_⟩
  rw [hq 1]
  change derivWithin (M.utility 1) (Ici 0) 0 < 2
  rw [hd1 0 le_rfl]
  norm_num

/-- Boundary-equilibrium (`x* 1 = 0`, `U'_1(0) = 2 < 3 = q*_1`) myopic convergence witness:
on a single-link 2-route network with strictly concave admissible utilities (`quadLog 4 1 1` and
`quadLog 2 1 1`), the trajectory `p(t) = ![3 + e⁻ᵗ]`, `x(t) = ![1 - e⁻ᵗ, 0]` satisfies
`IsDualPriceTrajectory`, Lyapunov monotonicity, global rate convergence `x(t) → ![1, 0]`, and
active-route price convergence `q_0(t) → 3`. -/
example :
    let M : NetworkUtilityModel (Fin 2) (Fin 1) :=
      { route := fun _ => {0}
        capacity := ![1]
        utility := fun r => if r = 0 then quadLog 4 1 1 else quadLog 2 1 1 }
    let xStar : Fin 2 → ℝ := ![1, 0]
    let pStar : Fin 1 → ℝ := ![3]
    let p : ℝ → Fin 1 → ℝ := fun t => ![3 + Real.exp (-t)]
    let x : ℝ → Fin 2 → ℝ := fun t => ![1 - Real.exp (-t), 0]
    M.IsKKT xStar pStar ∧
    derivWithin (M.utility 1) (Ici 0) (xStar 1) < M.routePrice pStar 1 ∧
    M.IsDualPriceTrajectory x p ∧
    AntitoneOn (fun t => lyapunov pStar (p t)) (Ici 0) ∧
    Tendsto x atTop (𝓝 xStar) ∧
    Tendsto (fun t => M.routePrice (p t) 0) atTop (𝓝 (M.routePrice pStar 0)) := by
  intro M xStar pStar p x
  have hU0 := quadLog_admissible_and_strictConcave (a := 4) (b := 1) (x₀ := 1)
    (by norm_num) (by norm_num) (by norm_num)
  have hU1 := quadLog_admissible_and_strictConcave (a := 2) (b := 1) (x₀ := 1)
    (by norm_num) (by norm_num) (by norm_num)
  have hU : ∀ r : Fin 2, IsAdmissibleUtility (M.utility r) := fun r => by
    rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl <;> simp [M, hU0.1, hU1.1]
  have hstrict : ∀ r : Fin 2, StrictConcaveOn ℝ (Ici 0) (M.utility r) := fun r => by
    rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl <;> simp [M, hU0.2, hU1.2]
  have hcap : ∀ l : Fin 1, 0 ≤ M.capacity l := fun l => by rw [Subsingleton.elim l 0]; simp [M]
  have hflt : Finset.univ.filter (fun r : Fin 2 => (0 : Fin 1) ∈ M.route r) = {0, 1} := by decide
  have hload : ∀ y : Fin 2 → ℝ, M.linkLoad y 0 = y 0 + y 1 := fun y => by
    rw [NetworkUtilityModel.linkLoad, hflt, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
  have hq : ∀ (q : Fin 1 → ℝ) (r : Fin 2), M.routePrice q r = q 0 := fun q r => by
    simp [NetworkUtilityModel.routePrice, M]
  have hkkt : M.IsKKT xStar pStar := by
    refine ⟨⟨fun r => by rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl <;> simp [xStar],
      fun l => by rw [Subsingleton.elim l 0, hload]; simp [xStar, M]⟩,
      fun l => by rw [Subsingleton.elim l 0]; simp [pStar],
      fun l => by rw [Subsingleton.elim l 0, hload]; simp [xStar, pStar, M],
      fun r => ?_, fun r hr => ?_⟩
    · rw [hq]
      rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl
      · change derivWithin (quadLog 4 1 1) (Ici 0) 1 ≤ 3
        rw [derivWithin_quadLog (by norm_num) zero_le_one]; simp [quadLogDeriv]; norm_num
      · change derivWithin (quadLog 2 1 1) (Ici 0) 0 ≤ 3
        rw [derivWithin_quadLog (by norm_num) le_rfl]; simp [quadLogDeriv]; norm_num
    · rw [hq]
      rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl
      · change derivWithin (quadLog 4 1 1) (Ici 0) 1 = 3
        rw [derivWithin_quadLog (by norm_num) zero_le_one]; simp [quadLogDeriv]; norm_num
      · simp [xStar] at hr
  have hstrict_ineq : derivWithin (M.utility 1) (Ici 0) (xStar 1) < M.routePrice pStar 1 := by
    rw [hq]
    change derivWithin (quadLog 2 1 1) (Ici 0) 0 < 3
    rw [derivWithin_quadLog (by norm_num) le_rfl]; simp [quadLogDeriv]; norm_num
  have hexp_le : ∀ t ∈ Ici (0 : ℝ), Real.exp (-t) ≤ 1 := fun t ht =>
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mem_Ici.mp ht))
  have hx0 : ∀ t ∈ Ici (0 : ℝ), ∀ r : Fin 2, 0 ≤ x t r := fun t ht r => by
    rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl
    · change 0 ≤ 1 - Real.exp (-t); linarith [hexp_le t ht]
    · simp [x]
  have hctrl_le : ∀ t ∈ Ici (0 : ℝ), ∀ r : Fin 2,
      derivWithin (M.utility r) (Ici 0) (x t r) ≤ M.routePrice (p t) r := fun t ht r => by
    rw [hq]
    have he := Real.exp_pos (-t)
    rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl
    · change derivWithin (quadLog 4 1 1) (Ici 0) (1 - Real.exp (-t)) ≤ 3 + Real.exp (-t)
      rw [derivWithin_quadLog (by norm_num) (by linarith [hexp_le t ht])]
      simp only [quadLogDeriv, show 1 - Real.exp (-t) ≤ 1 by linarith, ↓reduceIte]
      linarith
    · change derivWithin (quadLog 2 1 1) (Ici 0) 0 ≤ 3 + Real.exp (-t)
      rw [derivWithin_quadLog (by norm_num) le_rfl]
      simp only [quadLogDeriv, zero_le_one, ↓reduceIte]
      linarith
  have hctrl_eq : ∀ t ∈ Ici (0 : ℝ), ∀ r : Fin 2, 0 < x t r →
      derivWithin (M.utility r) (Ici 0) (x t r) = M.routePrice (p t) r := fun t ht r hr => by
    rw [hq]
    have he := Real.exp_pos (-t)
    rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl
    · change derivWithin (quadLog 4 1 1) (Ici 0) (1 - Real.exp (-t)) = 3 + Real.exp (-t)
      rw [derivWithin_quadLog (by norm_num) (by linarith [hexp_le t ht])]
      simp only [quadLogDeriv, show 1 - Real.exp (-t) ≤ 1 by linarith, ↓reduceIte]
      ring
    · simp [x] at hr
  have htraj : M.IsDualPriceTrajectory x p := by
    refine ⟨fun t _ l => ?_, fun l => ?_⟩
    · rw [Subsingleton.elim l 0]
      change 0 ≤ 3 + Real.exp (-t); linarith [Real.exp_pos (-t)]
    · rw [Subsingleton.elim l 0]
      refine caratheodory_smooth (g' := fun s => -Real.exp (-s))
        (fun s => by
          have hfun : (fun z => p z 0) = fun z => 3 + Real.exp (-z) := by ext z; rfl
          rw [hfun]
          simpa only [mul_neg_one] using ((hasDerivAt_neg s).exp).const_add 3)
        (by fun_prop) fun s _ => ?_
      rw [hload]
      have hp_pos : ¬ (p s 0 ≤ 0) := by
        change ¬ (3 + Real.exp (-s) ≤ 0); linarith [Real.exp_pos (-s)]
      simp only [projDrift, hp_pos, ↓reduceIte]
      change (1 - Real.exp (-s)) + 0 - 1 = -Real.exp (-s)
      ring
  have hanti := htraj.antitoneOn_lyapunov_of_myopic hU hkkt hx0 hctrl_le hctrl_eq
  obtain ⟨hxlim, hqlim, _⟩ := htraj.tendsto_of_myopic hcap hU hstrict hkkt hx0 hctrl_le hctrl_eq
  exact ⟨hkkt, hstrict_ineq, htraj, hanti, hxlim, hqlim 0 (by simp [xStar])⟩

end BoundaryZeroRate

/-! ### 3. Interfering 2-link wireless network witness (Eqs. (22.16)–(22.21)) -/

section WirelessNetwork

/-- Two mutually interfering wireless links (`M₀ = {0}`, `M₁ = {1}`) with capacities `c = ![2, 4]`,
single-link routes, and smooth strictly concave utilities `quadLog 4 1 1` and
`quadLog (7 / 2) 1 2`. -/
private noncomputable def wirelessNet : WirelessNetworkModel (Fin 2) (Fin 2) (Fin 2) where
  route := fun r => {r}
  capacity := ![2, 4]
  utility := fun r => if r = 0 then quadLog 4 1 1 else quadLog (7 / 2) 1 2
  schedule := fun s => {s}

private theorem wirelessNet_admissible_and_strict :
    (∀ r, IsAdmissibleUtility (wirelessNet.utility r)) ∧
      (∀ r, StrictConcaveOn ℝ (Ici 0) (wirelessNet.utility r)) := by
  have h0 := quadLog_admissible_and_strictConcave (a := 4) (b := 1) (x₀ := 1)
    (by norm_num) (by norm_num) (by norm_num)
  have h1 := quadLog_admissible_and_strictConcave (a := 7 / 2) (b := 1) (x₀ := 2)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨fun r => ?_, fun r => ?_⟩ <;>
    rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl <;>
    simp [wirelessNet, h0, h1]

/-- Max-Weight corner-point identity (Eq. (22.20)) at asymmetric prices `p = ![4, 1]`: pure
schedule `s* = 0` achieves exact maximum weight `8` over all schedule distributions. -/
example :
    let p : Fin 2 → ℝ := ![4, 1]
    Finset.univ.sup' Finset.univ_nonempty (wirelessNet.scheduleWeight p) = 8 ∧
    IsScheduleDist (Pi.single (0 : Fin 2) (1 : ℝ)) ∧
    ∑ l, p l * wirelessNet.scheduledCapacity (Pi.single (0 : Fin 2) (1 : ℝ)) l = 8 ∧
    ∀ f, IsScheduleDist f → ∑ l, p l * wirelessNet.scheduledCapacity f l ≤ 8 := by
  intro p
  have hsup : Finset.univ.sup' Finset.univ_nonempty (wirelessNet.scheduleWeight p) = 8 := by
    have h0 : wirelessNet.scheduleWeight p 0 = 8 := by
      simp [WirelessNetworkModel.scheduleWeight, wirelessNet, p]; norm_num
    have h1 : wirelessNet.scheduleWeight p 1 = 4 := by
      simp [WirelessNetworkModel.scheduleWeight, wirelessNet, p]
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]
      intro s _
      rcases Fin.exists_fin_two.mp ⟨s, rfl⟩ with rfl | rfl <;> linarith
    · exact h0 ▸ Finset.le_sup' (wirelessNet.scheduleWeight p) (Finset.mem_univ 0)
  have hdist : IsScheduleDist (Pi.single (0 : Fin 2) (1 : ℝ)) :=
    ⟨fun s => by rcases Fin.exists_fin_two.mp ⟨s, rfl⟩ with rfl | rfl <;> simp, by simp⟩
  have heq : ∑ l, p l * wirelessNet.scheduledCapacity (Pi.single (0 : Fin 2) (1 : ℝ)) l = 8 := by
    rw [wirelessNet.sum_price_mul_scheduledCapacity_eq, Fin.sum_univ_two]
    simp [WirelessNetworkModel.scheduleWeight, wirelessNet, p]
    norm_num
  have hle : ∀ f, IsScheduleDist f → ∑ l, p l * wirelessNet.scheduledCapacity f l ≤ 8 :=
    fun f hf => hsup ▸ wirelessNet.sum_price_mul_scheduledCapacity_le_maxWeight
      (fun l => by rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl <;> simp [p])
      (fun l => by rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl <;> simp [wirelessNet]) hf
  exact ⟨hsup, hdist, heq, hle⟩

/-- Wireless KKT optimality (`IsWirelessKKT`, `IsWirelessOptimum`) at `x* = ![1, 2]`,
`f* = ![1 / 2, 1 / 2]`, `p* = ![3, 3 / 2]`, and explicit non-stationary Max-Weight dual trajectory
`p(t) = ![3 + e⁻ᵗ, 3 / 2 + (1 / 2) e⁻ᵗ]`, `x(t) = ![1 - e⁻ᵗ, 2 - (1 / 2) e⁻ᵗ]` witnessing
integral Lyapunov drift, stability, and global convergence (Eqs. (22.15)–(22.21)). -/
example :
    let xStar : Fin 2 → ℝ := ![1, 2]
    let fStar : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let pStar : Fin 2 → ℝ := ![3, 3 / 2]
    let p : ℝ → Fin 2 → ℝ := fun t => ![3 + Real.exp (-t), 3 / 2 + (1 / 2) * Real.exp (-t)]
    let x : ℝ → Fin 2 → ℝ := fun t => ![1 - Real.exp (-t), 2 - (1 / 2) * Real.exp (-t)]
    let f : ℝ → Fin 2 → ℝ := fun _ => fStar
    wirelessNet.IsWirelessKKT xStar fStar pStar ∧
    wirelessNet.IsWirelessOptimum xStar fStar ∧
    wirelessNet.IsWirelessDualTrajectory x f p ∧
    (lyapunov pStar (p 1) - lyapunov pStar (p 0) ≤
      ∫ s in (0 : ℝ)..1,
        ∑ r, (wirelessNet.routePrice (p s) r - wirelessNet.routePrice pStar r) *
          (x s r - xStar r)) ∧
    AntitoneOn (fun t => lyapunov pStar (p t)) (Ici 0) ∧
    Tendsto x atTop (𝓝 xStar) ∧
    Tendsto p atTop (𝓝 pStar) := by
  intro xStar fStar pStar p x f
  obtain ⟨hU, hstrict⟩ := wirelessNet_admissible_and_strict
  have hcap : ∀ l : Fin 2, 0 ≤ wirelessNet.capacity l := fun l => by
    rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl <;> simp [wirelessNet]
  have hload : ∀ (y : Fin 2 → ℝ) (l : Fin 2), wirelessNet.linkLoad y l = y l := fun y l => by
    have hflt : Finset.univ.filter (fun r : Fin 2 => l ∈ wirelessNet.route r) = {l} := by
      ext r; simp [wirelessNet, eq_comm]
    simp [NetworkUtilityModel.linkLoad, hflt]
  have hsched : ∀ (g : Fin 2 → ℝ) (l : Fin 2),
      wirelessNet.scheduledCapacity g l = g l * wirelessNet.capacity l := fun g l => by
    have hflt : Finset.univ.filter (fun s : Fin 2 => l ∈ wirelessNet.schedule s) = {l} := by
      ext s; simp [wirelessNet, eq_comm]
    simp [WirelessNetworkModel.scheduledCapacity, hflt]
  have hq : ∀ (q : Fin 2 → ℝ) (r : Fin 2), wirelessNet.routePrice q r = q r := fun q r => by
    simp [NetworkUtilityModel.routePrice, wirelessNet]
  have hfStar_dist : IsScheduleDist fStar :=
    ⟨fun s => by rcases Fin.exists_fin_two.mp ⟨s, rfl⟩ with rfl | rfl <;> simp [fStar],
      by simp [Fin.sum_univ_two, fStar]; norm_num⟩
  have hsched_max_tie : ∀ (q : Fin 2 → ℝ) (W : ℝ), 0 ≤ W →
      (∀ s : Fin 2, wirelessNet.scheduleWeight q s = W) →
      ∀ f', IsScheduleDist f' →
        ∑ l, q l * wirelessNet.scheduledCapacity f' l ≤
          ∑ l, q l * wirelessNet.scheduledCapacity fStar l := by
    intro q W hW htie f' hf'
    rw [wirelessNet.sum_price_mul_scheduledCapacity_eq q f',
      wirelessNet.sum_price_mul_scheduledCapacity_eq q fStar]
    simp_rw [htie, ← Finset.sum_mul]
    have hsumStar : ∑ s : Fin 2, fStar s = 1 := by simp [Fin.sum_univ_two, fStar]; norm_num
    rw [hsumStar, one_mul]
    exact mul_le_mul_of_nonneg_right hf'.2 hW |> fun h => by linarith
  have hderiv_star : ∀ r : Fin 2,
      derivWithin (wirelessNet.utility r) (Ici 0) (xStar r) = wirelessNet.routePrice pStar r := by
    intro r
    rw [hq]
    rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl
    · change derivWithin (quadLog 4 1 1) (Ici 0) 1 = 3
      rw [derivWithin_quadLog (by norm_num) (by norm_num)]
      simp [quadLogDeriv]; norm_num
    · change derivWithin (quadLog (7 / 2) 1 2) (Ici 0) 2 = 3 / 2
      rw [derivWithin_quadLog (by norm_num) (by norm_num)]
      simp [quadLogDeriv]; norm_num
  have hkkt : wirelessNet.IsWirelessKKT xStar fStar pStar := by
    refine ⟨⟨fun r => by rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl <;> simp [xStar],
      hfStar_dist, fun l => ?_⟩,
      fun l => by
        rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
        · simp [pStar]
        · simp [pStar]; norm_num,
      fun l => ?_, fun r => (hderiv_star r).le, fun r _ => hderiv_star r,
      hsched_max_tie pStar 6 (by norm_num) fun s => ?_⟩
    · rw [hload, hsched]
      rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
      · simp [xStar, fStar, wirelessNet]
      · simp [xStar, fStar, wirelessNet]; norm_num
    · rw [hload, hsched]
      rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
      · simp [xStar, fStar, wirelessNet]
      · simp [xStar, fStar, wirelessNet]; norm_num
    · rcases Fin.exists_fin_two.mp ⟨s, rfl⟩ with rfl | rfl <;>
        (simp [WirelessNetworkModel.scheduleWeight, wirelessNet, pStar]; norm_num)
  have hopt : wirelessNet.IsWirelessOptimum xStar fStar :=
    hkkt.isWirelessOptimum (fun r => (hU r).concaveOn) (fun r => (hU r).differentiableOn)
  have hexp_le : ∀ t ∈ Ici (0 : ℝ), Real.exp (-t) ≤ 1 := fun t ht =>
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mem_Ici.mp ht))
  have hx0 : ∀ t ∈ Ici (0 : ℝ), ∀ r : Fin 2, 0 ≤ x t r := fun t ht r => by
    have h1 := hexp_le t ht
    rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl
    · change 0 ≤ 1 - Real.exp (-t); linarith
    · change 0 ≤ 2 - (1 / 2) * Real.exp (-t); linarith
  have hctrl : ∀ t ∈ Ici (0 : ℝ), ∀ r : Fin 2,
      derivWithin (wirelessNet.utility r) (Ici 0) (x t r) = wirelessNet.routePrice (p t) r := by
    intro t ht r
    rw [hq]
    have h1 := hexp_le t ht
    have he := Real.exp_pos (-t)
    rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl
    · change derivWithin (quadLog 4 1 1) (Ici 0) (1 - Real.exp (-t)) = 3 + Real.exp (-t)
      rw [derivWithin_quadLog (by norm_num) (by linarith)]
      simp only [quadLogDeriv, show 1 - Real.exp (-t) ≤ 1 by linarith, ↓reduceIte]
      ring
    · change derivWithin (quadLog (7 / 2) 1 2) (Ici 0) (2 - (1 / 2) * Real.exp (-t)) =
        3 / 2 + (1 / 2) * Real.exp (-t)
      rw [derivWithin_quadLog (by norm_num) (by linarith)]
      simp only [quadLogDeriv, show 2 - (1 / 2) * Real.exp (-t) ≤ 2 by linarith, ↓reduceIte]
      ring
  have htraj : wirelessNet.IsWirelessDualTrajectory x f p := by
    refine ⟨fun t _ l => ?_, fun l => ?_⟩
    · have he := Real.exp_pos (-t)
      rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
      · change 0 ≤ 3 + Real.exp (-t); linarith
      · change 0 ≤ 3 / 2 + (1 / 2) * Real.exp (-t); linarith
    · rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
      · refine caratheodory_smooth (g' := fun s => -Real.exp (-s))
          (fun s => by
            have hfun : (fun z => p z 0) = fun z => 3 + Real.exp (-z) := by ext z; rfl
            rw [hfun]
            simpa only [mul_neg_one] using ((hasDerivAt_neg s).exp).const_add 3)
          (by fun_prop) fun s _ => ?_
        rw [hload, hsched]
        have hp_pos : ¬ (p s 0 ≤ 0) := by
          change ¬ (3 + Real.exp (-s) ≤ 0); linarith [Real.exp_pos (-s)]
        simp only [projDrift, hp_pos, ↓reduceIte]
        change (1 - Real.exp (-s)) - (1 / 2) * 2 = -Real.exp (-s)
        ring
      · refine caratheodory_smooth (g' := fun s => -(1 / 2 * Real.exp (-s)))
          (fun s => by
            have hfun : (fun z => p z 1) = fun z => 3 / 2 + (1 / 2) * Real.exp (-z) := by
              ext z; rfl
            rw [hfun]
            exact hasDerivAt_const_add_mul_exp_neg (3 / 2) (1 / 2) s)
          (by fun_prop) fun s _ => ?_
        rw [hload, hsched]
        have hp_pos : ¬ (p s 1 ≤ 0) := by
          change ¬ (3 / 2 + (1 / 2) * Real.exp (-s) ≤ 0); linarith [Real.exp_pos (-s)]
        simp only [projDrift, hp_pos, ↓reduceIte]
        change (2 - (1 / 2) * Real.exp (-s)) - (1 / 2) * 4 = -(1 / 2 * Real.exp (-s))
        ring
  have hf_max : ∀ t ∈ Ici (0 : ℝ), ∀ f', IsScheduleDist f' →
      ∑ l, p t l * wirelessNet.scheduledCapacity f' l ≤
        ∑ l, p t l * wirelessNet.scheduledCapacity (f t) l := fun t _ =>
    hsched_max_tie (p t) (6 + 2 * Real.exp (-t)) (by linarith [Real.exp_pos (-t)]) fun s => by
      rcases Fin.exists_fin_two.mp ⟨s, rfl⟩ with rfl | rfl <;>
        simp [WirelessNetworkModel.scheduleWeight, wirelessNet, p] <;> ring
  have hx_int : ∀ r : Fin 2, IntervalIntegrable (fun s => x s r) volume 0 1 := fun r => by
    rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl
    · exact (show Continuous fun s : ℝ => 1 - Real.exp (-s) by fun_prop).intervalIntegrable 0 1
    · exact (show Continuous fun s : ℝ => 2 - (1 / 2) * Real.exp (-s) by
        fun_prop).intervalIntegrable 0 1
  have hdrift_int := htraj.lyapunov_sub_le_integral hkkt le_rfl zero_le_one
    (fun _ _ => hfStar_dist) (fun s hs => hf_max s hs.1) hx_int
  have hanti := htraj.antitoneOn_lyapunov_of_myopic hU hkkt
    (fun _ _ => hfStar_dist) hf_max hx0
    (fun t ht r => (hctrl t ht r).le) (fun t ht r _ => hctrl t ht r)
  obtain ⟨hxlim, _, hplim⟩ := htraj.tendsto_of_myopic hcap hU hstrict hkkt
    (fun _ _ => hfStar_dist) hf_max hx0
    (fun t ht r => (hctrl t ht r).le) (fun t ht r _ => hctrl t ht r)
  have hxStar_pos : ∀ r : Fin 2, 0 < xStar r := fun r => by
    rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl <;> simp [xStar]
  have hinj : Function.Injective wirelessNet.routePrice := fun q₁ q₂ h => funext fun l => by
    simpa only [hq] using congrFun h l
  exact ⟨hkkt, hopt, htraj, hdrift_int, hanti, hxlim, hplim hxStar_pos hinj⟩

/-- Wireless Max-Weight schedule-switching and sliding-mode entry witness on `wirelessNet`:
starting strictly off the switching line `2 p₀ = 4 p₁` at `p(0) = ![4, 3 / 2]` (where
`scheduleWeight (p 0) 0 = 8 > 6 = scheduleWeight (p 0) 1`), the trajectory runs pure schedule
`![1, 0]` on `[0, t₀)` with `t₀ = Real.log (6 / 5)`, hits the tie line transversely at `t₀` with
an explicit non-differentiable corner (`p₀` has left derivative `-5 / 3` and right derivative
`-2 / 3`), switches to sliding-mode time-sharing `![1 / 2, 1 / 2]` on `[t₀, ∞)`, and satisfies
`IsWirelessDualTrajectory`, Lyapunov monotonicity, and global convergence to `(x*, p*)`. -/
example :
    let xStar : Fin 2 → ℝ := ![1, 2]
    let fStar : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let pStar : Fin 2 → ℝ := ![3, 3 / 2]
    let t₀ : ℝ := Real.log (6 / 5)
    let p : ℝ → Fin 2 → ℝ := fun t =>
      if t < t₀ then ![2 + 2 * Real.exp (-t), 7 / 2 - 2 * Real.exp (-t)]
      else ![3 + (2 / 3) * Real.exp (-(t - t₀)), 3 / 2 + (1 / 3) * Real.exp (-(t - t₀))]
    let x : ℝ → Fin 2 → ℝ := fun t =>
      if t < t₀ then ![2 - 2 * Real.exp (-t), 2 * Real.exp (-t)]
      else ![1 - (2 / 3) * Real.exp (-(t - t₀)), 2 - (1 / 3) * Real.exp (-(t - t₀))]
    let f : ℝ → Fin 2 → ℝ := fun t => if t < t₀ then ![1, 0] else fStar
    wirelessNet.scheduleWeight (p 0) 1 < wirelessNet.scheduleWeight (p 0) 0 ∧
    wirelessNet.IsWirelessDualTrajectory x f p ∧
    ¬ DifferentiableAt ℝ (fun s => p s 0) t₀ ∧
    AntitoneOn (fun t => lyapunov pStar (p t)) (Ici 0) ∧
    Tendsto x atTop (𝓝 xStar) ∧
    Tendsto p atTop (𝓝 pStar) := by
  intro xStar fStar pStar t₀ p x f
  obtain ⟨hU, hstrict⟩ := wirelessNet_admissible_and_strict
  have ht₀_pos : 0 < t₀ := Real.log_pos (by norm_num)
  have hexp_t₀ : Real.exp (-t₀) = 5 / 6 := by
    dsimp only [t₀]
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have hcap : ∀ l : Fin 2, 0 ≤ wirelessNet.capacity l := fun l => by
    rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl <;> simp [wirelessNet]
  have hload : ∀ (y : Fin 2 → ℝ) (l : Fin 2), wirelessNet.linkLoad y l = y l := fun y l => by
    have hflt : Finset.univ.filter (fun r : Fin 2 => l ∈ wirelessNet.route r) = {l} := by
      ext r; simp [wirelessNet, eq_comm]
    simp [NetworkUtilityModel.linkLoad, hflt]
  have hsched : ∀ (g : Fin 2 → ℝ) (l : Fin 2),
      wirelessNet.scheduledCapacity g l = g l * wirelessNet.capacity l := fun g l => by
    have hflt : Finset.univ.filter (fun s : Fin 2 => l ∈ wirelessNet.schedule s) = {l} := by
      ext s; simp [wirelessNet, eq_comm]
    simp [WirelessNetworkModel.scheduledCapacity, hflt]
  have hq : ∀ (q : Fin 2 → ℝ) (r : Fin 2), wirelessNet.routePrice q r = q r := fun q r => by
    simp [NetworkUtilityModel.routePrice, wirelessNet]
  have hfStar_dist : IsScheduleDist fStar :=
    ⟨fun s => by rcases Fin.exists_fin_two.mp ⟨s, rfl⟩ with rfl | rfl <;> simp [fStar],
      by simp [Fin.sum_univ_two, fStar]; norm_num⟩
  have hf0_dist : IsScheduleDist (![1, 0] : Fin 2 → ℝ) :=
    ⟨fun s => by rcases Fin.exists_fin_two.mp ⟨s, rfl⟩ with rfl | rfl <;> simp,
      by simp [Fin.sum_univ_two]⟩
  have hf_dist : ∀ t ∈ Ici (0 : ℝ), IsScheduleDist (f t) := fun t _ => by
    dsimp only [f]; split_ifs
    · exact hf0_dist
    · exact hfStar_dist
  have hsched_max_tie : ∀ (q : Fin 2 → ℝ) (W : ℝ), 0 ≤ W →
      (∀ s : Fin 2, wirelessNet.scheduleWeight q s = W) →
      ∀ f', IsScheduleDist f' →
        ∑ l, q l * wirelessNet.scheduledCapacity f' l ≤
          ∑ l, q l * wirelessNet.scheduledCapacity fStar l := by
    intro q W hW htie f' hf'
    rw [wirelessNet.sum_price_mul_scheduledCapacity_eq q f',
      wirelessNet.sum_price_mul_scheduledCapacity_eq q fStar]
    simp_rw [htie, ← Finset.sum_mul]
    have hsumStar : ∑ s : Fin 2, fStar s = 1 := by simp [Fin.sum_univ_two, fStar]; norm_num
    rw [hsumStar, one_mul]
    exact mul_le_mul_of_nonneg_right hf'.2 hW |> fun h => by linarith
  have hderiv_star : ∀ r : Fin 2,
      derivWithin (wirelessNet.utility r) (Ici 0) (xStar r) = wirelessNet.routePrice pStar r := by
    intro r; rw [hq]
    rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl
    · change derivWithin (quadLog 4 1 1) (Ici 0) 1 = 3
      rw [derivWithin_quadLog (by norm_num) (by norm_num)]; simp [quadLogDeriv]; norm_num
    · change derivWithin (quadLog (7 / 2) 1 2) (Ici 0) 2 = 3 / 2
      rw [derivWithin_quadLog (by norm_num) (by norm_num)]; simp [quadLogDeriv]; norm_num
  have hkkt : wirelessNet.IsWirelessKKT xStar fStar pStar := by
    refine ⟨⟨fun r => by rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl <;> simp [xStar],
      hfStar_dist, fun l => ?_⟩,
      fun l => by
        rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
        · simp [pStar]
        · simp [pStar]; norm_num,
      fun l => ?_, fun r => (hderiv_star r).le, fun r _ => hderiv_star r,
      hsched_max_tie pStar 6 (by norm_num) fun s => ?_⟩
    · rw [hload, hsched]
      rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
      · simp [xStar, fStar, wirelessNet]
      · simp [xStar, fStar, wirelessNet]; norm_num
    · rw [hload, hsched]
      rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
      · simp [xStar, fStar, wirelessNet]
      · simp [xStar, fStar, wirelessNet]; norm_num
    · rcases Fin.exists_fin_two.mp ⟨s, rfl⟩ with rfl | rfl <;>
        (simp [WirelessNetworkModel.scheduleWeight, wirelessNet, pStar]; norm_num)
  have hexp_lt : ∀ t : ℝ, t < t₀ → 5 / 6 < Real.exp (-t) := fun t hlt => by
    rw [← hexp_t₀]; exact Real.exp_lt_exp.mpr (neg_lt_neg hlt)
  have hexp_le1 : ∀ t : ℝ, 0 ≤ t → Real.exp (-t) ≤ 1 := fun t ht =>
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have hexp_shift_le1 : ∀ t : ℝ, t₀ ≤ t → Real.exp (-(t - t₀)) ≤ 1 := fun t hge =>
    Real.exp_le_one_iff.mpr (by linarith)
  have hoff_line : wirelessNet.scheduleWeight (p 0) 1 < wirelessNet.scheduleWeight (p 0) 0 := by
    have h0lt : (0 : ℝ) < t₀ := ht₀_pos
    simp [WirelessNetworkModel.scheduleWeight, wirelessNet, p, h0lt]
    norm_num
  have hx0 : ∀ t ∈ Ici (0 : ℝ), ∀ r : Fin 2, 0 ≤ x t r := by
    intro t ht r
    by_cases hlt : t < t₀
    · have h1 := hexp_le1 t ht
      have h2 := Real.exp_pos (-t)
      dsimp only [x]; simp only [hlt, ↓reduceIte]
      rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl
      · change 0 ≤ 2 - 2 * Real.exp (-t); linarith
      · change 0 ≤ 2 * Real.exp (-t); linarith
    · have h1 := hexp_shift_le1 t (not_lt.mp hlt)
      dsimp only [x]; simp only [hlt, ↓reduceIte]
      rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl
      · change 0 ≤ 1 - (2 / 3) * Real.exp (-(t - t₀)); linarith
      · change 0 ≤ 2 - (1 / 3) * Real.exp (-(t - t₀)); linarith
  have hctrl : ∀ t ∈ Ici (0 : ℝ), ∀ r : Fin 2,
      derivWithin (wirelessNet.utility r) (Ici 0) (x t r) = wirelessNet.routePrice (p t) r := by
    intro t ht r
    rw [hq]
    by_cases hlt : t < t₀
    · have h1 := hexp_le1 t ht
      have h2 := hexp_lt t hlt
      dsimp only [x, p]; simp only [hlt, ↓reduceIte]
      rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl
      · change derivWithin (quadLog 4 1 1) (Ici 0) (2 - 2 * Real.exp (-t)) = 2 + 2 * Real.exp (-t)
        rw [derivWithin_quadLog (by norm_num) (by linarith)]
        simp only [quadLogDeriv, show 2 - 2 * Real.exp (-t) ≤ 1 by linarith, ↓reduceIte]; ring
      · change derivWithin (quadLog (7 / 2) 1 2) (Ici 0) (2 * Real.exp (-t)) =
          7 / 2 - 2 * Real.exp (-t)
        rw [derivWithin_quadLog (by norm_num) (by linarith)]
        simp only [quadLogDeriv, show 2 * Real.exp (-t) ≤ 2 by linarith, ↓reduceIte]; ring
    · have h1 := hexp_shift_le1 t (not_lt.mp hlt)
      have h2 := Real.exp_pos (-(t - t₀))
      dsimp only [x, p]; simp only [hlt, ↓reduceIte]
      rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl
      · change derivWithin (quadLog 4 1 1) (Ici 0) (1 - (2 / 3) * Real.exp (-(t - t₀))) =
          3 + (2 / 3) * Real.exp (-(t - t₀))
        rw [derivWithin_quadLog (by norm_num) (by linarith)]
        simp only [quadLogDeriv, show 1 - (2 / 3) * Real.exp (-(t - t₀)) ≤ 1 by linarith,
          ↓reduceIte]; ring
      · change derivWithin (quadLog (7 / 2) 1 2) (Ici 0) (2 - (1 / 3) * Real.exp (-(t - t₀))) =
          3 / 2 + (1 / 3) * Real.exp (-(t - t₀))
        rw [derivWithin_quadLog (by norm_num) (by linarith)]
        simp only [quadLogDeriv, show 2 - (1 / 3) * Real.exp (-(t - t₀)) ≤ 2 by linarith,
          ↓reduceIte]; ring
  have hf_max : ∀ t ∈ Ici (0 : ℝ), ∀ f', IsScheduleDist f' →
      ∑ l, p t l * wirelessNet.scheduledCapacity f' l ≤
        ∑ l, p t l * wirelessNet.scheduledCapacity (f t) l := by
    intro t ht f' hf'
    by_cases hlt : t < t₀
    · have h2 := hexp_lt t hlt
      have hw0 : wirelessNet.scheduleWeight (p t) 0 = 4 + 4 * Real.exp (-t) := by
        simp [WirelessNetworkModel.scheduleWeight, wirelessNet, p, hlt]; ring
      have hw1 : wirelessNet.scheduleWeight (p t) 1 = 14 - 8 * Real.exp (-t) := by
        simp [WirelessNetworkModel.scheduleWeight, wirelessNet, p, hlt]; ring
      rw [wirelessNet.sum_price_mul_scheduledCapacity_eq (p t) f',
        wirelessNet.sum_price_mul_scheduledCapacity_eq (p t) (f t),
        Fin.sum_univ_two, Fin.sum_univ_two, hw0, hw1]
      have hf_eq : f t 0 = 1 ∧ f t 1 = 0 := by simp [f, hlt]
      rw [hf_eq.1, hf_eq.2]
      have hsum' : f' 0 + f' 1 ≤ 1 := by simpa only [Fin.sum_univ_two] using hf'.2
      have h0' : 0 ≤ f' 0 := hf'.1 0
      have h1' : 0 ≤ f' 1 := hf'.1 1
      nlinarith
    · have hge : t₀ ≤ t := not_lt.mp hlt
      have hft_eq : f t = fStar := by simp [f, hlt]
      rw [hft_eq]
      exact hsched_max_tie (p t) (6 + (4 / 3) * Real.exp (-(t - t₀)))
        (by linarith [Real.exp_pos (-(t - t₀))]) (fun s => by
          rcases Fin.exists_fin_two.mp ⟨s, rfl⟩ with rfl | rfl <;>
            simp [WirelessNetworkModel.scheduleWeight, wirelessNet, p, hlt] <;> ring)
        f' hf'
  have hd_shift : ∀ s : ℝ, HasDerivAt (fun z => Real.exp (-(z - t₀)))
      (-Real.exp (-(s - t₀))) s := fun s => by
    have hlin : HasDerivAt (fun z : ℝ => -(z - t₀)) (-1) s := by
      have hfun : (fun z : ℝ => -(z - t₀)) = fun z => t₀ - 1 * z := by ext z; ring
      rw [hfun]
      exact hasDerivAt_sub_mul t₀ 1 s
    have h1 := hlin.exp
    convert h1 using 1
    ring
  have htraj : wirelessNet.IsWirelessDualTrajectory x f p := by
    refine ⟨fun t ht l => ?_, fun l => ?_⟩
    · by_cases hlt : t < t₀
      · have h1 := hexp_le1 t ht
        have h2 := Real.exp_pos (-t)
        dsimp only [p]; simp only [hlt, ↓reduceIte]
        rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
        · change 0 ≤ 2 + 2 * Real.exp (-t); linarith
        · change 0 ≤ 7 / 2 - 2 * Real.exp (-t); linarith
      · have h2 := Real.exp_pos (-(t - t₀))
        dsimp only [p]; simp only [hlt, ↓reduceIte]
        rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
        · change 0 ≤ 3 + (2 / 3) * Real.exp (-(t - t₀)); linarith
        · change 0 ≤ 3 / 2 + (1 / 3) * Real.exp (-(t - t₀)); linarith
    · rcases Fin.exists_fin_two.mp ⟨l, rfl⟩ with rfl | rfl
      · refine caratheodory_piecewise ht₀_pos.le
          (g₁ := fun z => 2 + 2 * Real.exp (-z)) (g₁' := fun z => -2 * Real.exp (-z))
          (g₂ := fun z => 3 + (2 / 3) * Real.exp (-(z - t₀)))
          (g₂' := fun z => -(2 / 3) * Real.exp (-(z - t₀)))
          (fun s => by
            have := (((hasDerivAt_neg s).exp).const_mul 2).const_add 2
            convert this using 1; ring)
          (by fun_prop)
          (fun s => by
            have := ((hd_shift s).const_mul (2 / 3 : ℝ)).const_add 3
            convert this using 1; ring)
          (by fun_prop)
          (by simp only [hexp_t₀, sub_self, neg_zero, Real.exp_zero]; norm_num)
          (fun s hs => by
            dsimp only [p]
            rcases eq_or_lt_of_le hs.2 with rfl | hlt
            · simp only [lt_irrefl, ↓reduceIte, sub_self, neg_zero, Real.exp_zero, hexp_t₀]
              change 3 + 2 / 3 * 1 = 2 + 2 * (5 / 6); norm_num
            · simp [hlt])
          (fun s hs => by
            dsimp only [p]; simp [not_lt.mpr (mem_Ici.mp hs)])
          (fun s hs => by
            rw [hload, hsched]
            have hlt : s < t₀ := hs.2
            have hp_pos : ¬ (p s 0 ≤ 0) := by
              dsimp only [p]; simp only [hlt, ↓reduceIte]
              change ¬ (2 + 2 * Real.exp (-s) ≤ 0); linarith [Real.exp_pos (-s)]
            simp only [projDrift, hp_pos, ↓reduceIte]
            dsimp only [x, f]; simp only [hlt, ↓reduceIte]
            change (2 - 2 * Real.exp (-s)) - 1 * 2 = -2 * Real.exp (-s); ring)
          (fun s hs => by
            rw [hload, hsched]
            have hnot : ¬ (s < t₀) := not_lt.mpr (mem_Ioi.mp hs).le
            have hp_pos : ¬ (p s 0 ≤ 0) := by
              dsimp only [p]; simp only [hnot, ↓reduceIte]
              change ¬ (3 + (2 / 3) * Real.exp (-(s - t₀)) ≤ 0)
              linarith [Real.exp_pos (-(s - t₀))]
            simp only [projDrift, hp_pos, ↓reduceIte]
            dsimp only [x, f]; simp only [hnot, ↓reduceIte]
            change (1 - (2 / 3) * Real.exp (-(s - t₀))) - (1 / 2) * 2 =
              -(2 / 3) * Real.exp (-(s - t₀)); ring)
      · refine caratheodory_piecewise ht₀_pos.le
          (g₁ := fun z => 7 / 2 - 2 * Real.exp (-z)) (g₁' := fun z => 2 * Real.exp (-z))
          (g₂ := fun z => 3 / 2 + (1 / 3) * Real.exp (-(z - t₀)))
          (g₂' := fun z => -(1 / 3) * Real.exp (-(z - t₀)))
          (fun s => by
            have := (hasDerivAt_const s (7 / 2 : ℝ)).sub (((hasDerivAt_neg s).exp).const_mul 2)
            convert this using 1; ring)
          (by fun_prop)
          (fun s => by
            have := ((hd_shift s).const_mul (1 / 3 : ℝ)).const_add (3 / 2 : ℝ)
            convert this using 1; ring)
          (by fun_prop)
          (by simp only [hexp_t₀, sub_self, neg_zero, Real.exp_zero]; norm_num)
          (fun s hs => by
            dsimp only [p]
            rcases eq_or_lt_of_le hs.2 with rfl | hlt
            · simp only [lt_irrefl, ↓reduceIte, sub_self, neg_zero, Real.exp_zero, hexp_t₀]
              change 3 / 2 + 1 / 3 * 1 = 7 / 2 - 2 * (5 / 6); norm_num
            · simp [hlt])
          (fun s hs => by
            dsimp only [p]; simp [not_lt.mpr (mem_Ici.mp hs)])
          (fun s hs => by
            rw [hload, hsched]
            have hlt : s < t₀ := hs.2
            have h1 := hexp_le1 s hs.1.le
            have hp_pos : ¬ (p s 1 ≤ 0) := by
              dsimp only [p]; simp only [hlt, ↓reduceIte]
              change ¬ (7 / 2 - 2 * Real.exp (-s) ≤ 0); linarith
            simp only [projDrift, hp_pos, ↓reduceIte]
            dsimp only [x, f]; simp only [hlt, ↓reduceIte]
            change 2 * Real.exp (-s) - 0 * 4 = 2 * Real.exp (-s); ring)
          (fun s hs => by
            rw [hload, hsched]
            have hnot : ¬ (s < t₀) := not_lt.mpr (mem_Ioi.mp hs).le
            have hp_pos : ¬ (p s 1 ≤ 0) := by
              dsimp only [p]; simp only [hnot, ↓reduceIte]
              change ¬ (3 / 2 + (1 / 3) * Real.exp (-(s - t₀)) ≤ 0)
              linarith [Real.exp_pos (-(s - t₀))]
            simp only [projDrift, hp_pos, ↓reduceIte]
            dsimp only [x, f]; simp only [hnot, ↓reduceIte]
            change (2 - (1 / 3) * Real.exp (-(s - t₀))) - (1 / 2) * 4 =
              -(1 / 3) * Real.exp (-(s - t₀)); ring)
  have hcorner : ¬ DifferentiableAt ℝ (fun s => p s 0) t₀ :=
    not_differentiableAt_piecewise ht₀_pos
      (g₁ := fun z => 2 + 2 * Real.exp (-z))
      (g₂ := fun z => 3 + (2 / 3) * Real.exp (-(z - t₀)))
      (d₁ := -5 / 3) (d₂ := -2 / 3)
      (by
        have h := (((hasDerivAt_neg t₀).exp).const_mul 2).const_add 2
        convert h using 1; rw [hexp_t₀]; norm_num)
      (by
        have h := ((hd_shift t₀).const_mul (2 / 3 : ℝ)).const_add 3
        convert h using 1; simp; norm_num)
      (by norm_num)
      (fun s hs => by
        dsimp only [p]
        rcases eq_or_lt_of_le hs.2 with rfl | hlt
        · simp only [lt_irrefl, ↓reduceIte, sub_self, neg_zero, Real.exp_zero, hexp_t₀]
          change 3 + 2 / 3 * 1 = 2 + 2 * (5 / 6); norm_num
        · simp [hlt])
      (fun s hs => by dsimp only [p]; simp [not_lt.mpr (mem_Ici.mp hs)])
  have hanti := htraj.antitoneOn_lyapunov_of_myopic hU hkkt hf_dist hf_max hx0
    (fun t ht r => (hctrl t ht r).le) (fun t ht r _ => hctrl t ht r)
  obtain ⟨hxlim, _, hplim⟩ := htraj.tendsto_of_myopic hcap hU hstrict hkkt hf_dist hf_max hx0
    (fun t ht r => (hctrl t ht r).le) (fun t ht r _ => hctrl t ht r)
  have hxStar_pos : ∀ r : Fin 2, 0 < xStar r := fun r => by
    rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl <;> simp [xStar]
  have hinj : Function.Injective wirelessNet.routePrice := fun q₁ q₂ h => funext fun l => by
    simpa only [hq] using congrFun h l
  exact ⟨hoff_line, htraj, hcorner, hanti, hxlim, hplim hxStar_pos hinj⟩

end WirelessNetwork

end CslibFrontierTests.GameTheory.NetworkUtilityMax
