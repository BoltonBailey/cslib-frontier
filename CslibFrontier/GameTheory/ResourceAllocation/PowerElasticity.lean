/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.ResourceAllocation.MarketClearing
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import CslibFrontier.Foundations.Analysis.Convex.FirstOrder
import CslibFrontier.Foundations.MeasureTheory.Integral.IntervalPrimitive
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Potential problem `GAME` and variational efficiency for power-elasticity mechanisms

For the power-elasticity market-clearing family `D_c(p, θ) = θ * p ^ (-1 / c)` (`c ≥ 1`,
[Johari2007], Example 21.9, pp. 553–554), Exercises 21.1 and 21.2 of [Johari2007] (pp. 567–568)
extend the `GAME` potential and variational-inequality proof of Theorem 21.4 from Kelly's
mechanism (`c = 1`) to all `c ≥ 1`.

Given a utility `u : [0, ∞) → ℝ` satisfying Assumption 1 (`IsAdmissibleUtility u`) and capacity
`C > 0`, the generalized modified utility ([Johari2007], Exercise 21.1(b), Eq. (E1.1), p. 567) is
`Û_{c, C}(d) = ∫_0^d ((1 - z / C) / (1 + (c - 1) * (z / C))) * u'(z) dz`.

This module formalizes Exercises 21.1(b)–(c) and 21.2(a)–(c) of [Johari2007] (building on
Exercise 21.1(a), `isMarketNashEquilibrium_powerElasticity_iff_kkt`, and
`efficiencyRatio_powerElasticity` in `CslibFrontier.GameTheory.ResourceAllocation.MarketClearing`):

* **Exercise 21.1(c)**: `powerElasticityModifiedUtility c C u` is continuously differentiable on
  `[0, ∞)` with derivative `((1 - x / C) / (1 + (c - 1) * (x / C))) * u'(x)` (matching `u'(0)` at
  `0`), and is strictly concave and strictly increasing on the feasible domain `[0, C]` (satisfying
  every clause of Assumption 1 on `[0, C]`; beyond `C`, `1 - z / C < 0`, so `Û` decreases on
  `[C, ∞)` as witnessed in the test suite). At `c = 1`, it coincides with
  `KellyGame.modifiedUtility` up to the additive constant `u 0`
  (`powerElasticityModifiedUtility_one`).
* **Exercise 21.1(b)**: at any price-anticipating Nash equilibrium `θ` of
  `powerElasticityMechanism c`, the resulting allocation `d` is the unique maximizer of the
  modified-welfare problem `GAME` (`IsPowerElasticityGameOptimum`) and satisfies the variational
  inequality `∑_i Û_i'(d_i) (x_i - d_i) ≤ 0` for all feasible `x`.
* **Exercise 21.2(a)–(c)**: defining `β(D_c)` (`powerElasticityBeta c`) as the infimum of
  `(u d + Û'(d) (x - d)) / u x` over admissible nonnegative `u`, `C > 0`, `0 ≤ d ≤ C`, and
  `0 < x ≤ C` ([Johari2007], Eq. (21.24) and Footnote 1, p. 550; Exercise 21.2, p. 567), we prove
  `powerElasticityBeta c ≤ efficiencyRatio (powerElasticityMechanism c)` via the variational
  inequality (part (a)), `powerElasticityBeta c = elasticityEfficiencyBound c` (part (b) with exact
  attainment at `u(x) = x`, `d = 1 / (√c + 1)`, `x = 1`), and explicit tightness instances achieving
  ratio `< G(c) + δ` for every `δ > 0` (part (c)).

## Main definitions

* `Cslib.GameTheory.powerElasticityModifiedUtility`: modified utility `Û_r` of Eq. (E1.1)
  ([Johari2007], Exercise 21.1(b), p. 567).
* `Cslib.GameTheory.IsPowerElasticityGameOptimum`: feasibility and optimality for the generalized
  `GAME` problem maximizing `∑_i Û_i(d_i)`.
* `Cslib.GameTheory.powerElasticityBeta`: variational efficiency constant `β(D_c)`
  ([Johari2007], Exercise 21.2, p. 567).

## Main results

* `Cslib.GameTheory.hasDerivWithinAt_powerElasticityModifiedUtility`,
  `Cslib.GameTheory.continuousOn_derivWithin_powerElasticityModifiedUtility`,
  `Cslib.GameTheory.powerElasticityModifiedUtility_strictConcaveOn`,
  `Cslib.GameTheory.powerElasticityModifiedUtility_strictMonoOn`: `C¹` regularity, strict concavity,
  and strict monotonicity of `Û` on `[0, C]` ([Johari2007], Exercise 21.1(c), p. 567).
* `Cslib.GameTheory.powerElasticityModifiedUtility_one`: exact agreement with
  `KellyGame.modifiedUtility` up to `u 0` at `c = 1`.
* `Cslib.GameTheory.IsMarketNashEquilibrium.variational_inequality_powerElasticity`,
  `Cslib.GameTheory.IsMarketNashEquilibrium.isPowerElasticityGameOptimum_unique`: variational
  inequality and unique `GAME` optimality of the Nash allocation for `powerElasticityMechanism c`
  ([Johari2007], Exercise 21.1(b) and Exercise 21.2(a), p. 567).
* `Cslib.GameTheory.powerElasticityBeta_le_efficiencyRatio`,
  `Cslib.GameTheory.powerElasticityBeta_eq_elasticityEfficiencyBound`,
  `Cslib.GameTheory.exists_powerElasticity_nash_welfare_ratio_lt`: `β(D_c) ≤ ρ(D_c)`,
  `β(D_c) = G(c)`, and `∀ δ > 0` tightness witnesses ([Johari2007], Exercise 21.2(a)–(c),
  pp. 567–568).

## References

* [Johari2007]
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Cslib.GameTheory

/-! ### Generalized modified utility `Û` (Exercise 21.1(b, c)) -/

/-- The generalized modified utility
`Û(x) = ∫_0^x ((1 - z / C) / (1 + (c - 1) * (z / C))) * u'(z) dz` for the power-elasticity
mechanism `D_c(p, θ) = θ * p ^ (-1 / c)` ([Johari2007], Exercise 21.1(b), Eq. (E1.1), p. 567). -/
noncomputable def powerElasticityModifiedUtility (c C : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..x, ((1 - z / C) / (1 + (c - 1) * (z / C))) * derivWithin u (Ici 0) z

private theorem continuousOn_powerElasticityIntegrand {c C : ℝ} {u : ℝ → ℝ}
    (hc : 1 ≤ c) (hC : 0 < C) (hu : IsAdmissibleUtility u) :
    ContinuousOn
      (fun z => ((1 - z / C) / (1 + (c - 1) * (z / C))) * derivWithin u (Ici 0) z) (Ici 0) := by
  have hden : ∀ z ∈ Ici (0 : ℝ), 1 + (c - 1) * (z / C) ≠ 0 := fun z hz => by
    have : 0 ≤ (c - 1) * (z / C) := mul_nonneg (by linarith) (div_nonneg (mem_Ici.mp hz) hC.le)
    linarith
  have hwt : ContinuousOn (fun z : ℝ => (1 - z / C) / (1 + (c - 1) * (z / C))) (Ici 0) :=
    (continuousOn_const.sub (continuousOn_id.div_const C)).div
      (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.div_const C))) hden
  exact hwt.mul hu.continuousOn_derivWithin

/-- **Derivative of `powerElasticityModifiedUtility`** ([Johari2007], Exercise 21.1(b, c), p. 567):
for `c ≥ 1`, `C > 0`, and admissible `u`, `powerElasticityModifiedUtility c C u` is differentiable
within `[0, ∞)` at every `x ≥ 0` with derivative
`((1 - x / C) / (1 + (c - 1) * (x / C))) * derivWithin u (Ici 0) x`. -/
theorem hasDerivWithinAt_powerElasticityModifiedUtility {c C : ℝ} {u : ℝ → ℝ}
    (hc : 1 ≤ c) (hC : 0 < C) (hu : IsAdmissibleUtility u) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt (powerElasticityModifiedUtility c C u)
      (((1 - x / C) / (1 + (c - 1) * (x / C))) * derivWithin u (Ici 0) x) (Ici 0) x :=
  hasDerivWithinAt_integral_Ici_of_continuousOn
    (continuousOn_powerElasticityIntegrand hc hC hu) hx

/-- Derivative formula for `powerElasticityModifiedUtility` within `[0, ∞)` at every `x ≥ 0`. -/
theorem derivWithin_powerElasticityModifiedUtility {c C : ℝ} {u : ℝ → ℝ}
    (hc : 1 ≤ c) (hC : 0 < C) (hu : IsAdmissibleUtility u) {x : ℝ} (hx : 0 ≤ x) :
    derivWithin (powerElasticityModifiedUtility c C u) (Ici 0) x =
      ((1 - x / C) / (1 + (c - 1) * (x / C))) * derivWithin u (Ici 0) x :=
  (hasDerivWithinAt_powerElasticityModifiedUtility hc hC hu hx).derivWithin
    (uniqueDiffOn_Ici 0 x hx)

/-- **Continuous differentiability of `powerElasticityModifiedUtility`** ([Johari2007],
Exercise 21.1(c), p. 567): for `c ≥ 1`, `C > 0`, and admissible `u`, the derivative of `Û` within
`[0, ∞)` is continuous on `[0, ∞)` (in particular `Û` is `C¹` on `(0, C)` with finite right
derivative `u'(0)` at `0`). -/
theorem continuousOn_derivWithin_powerElasticityModifiedUtility {c C : ℝ} {u : ℝ → ℝ}
    (hc : 1 ≤ c) (hC : 0 < C) (hu : IsAdmissibleUtility u) :
    ContinuousOn (derivWithin (powerElasticityModifiedUtility c C u) (Ici 0)) (Ici 0) :=
  (continuousOn_powerElasticityIntegrand hc hC hu).congr fun _ hx =>
    derivWithin_powerElasticityModifiedUtility hc hC hu hx

/-- **Strict concavity of `powerElasticityModifiedUtility` on `[0, C]`** ([Johari2007],
Exercise 21.1(c), p. 567): for `c ≥ 1`, `C > 0`, and admissible `u`, `Û` is strictly concave on
the feasible domain `[0, C]`. -/
theorem powerElasticityModifiedUtility_strictConcaveOn {c C : ℝ} {u : ℝ → ℝ}
    (hc : 1 ≤ c) (hC : 0 < C) (hu : IsAdmissibleUtility u) :
    StrictConcaveOn ℝ (Icc 0 C) (powerElasticityModifiedUtility c C u) := by
  have hcont : ContinuousOn (powerElasticityModifiedUtility c C u) (Icc 0 C) := fun x hx =>
    ((hasDerivWithinAt_powerElasticityModifiedUtility hc hC hu hx.1).mono
      Icc_subset_Ici_self).continuousWithinAt
  have hderiv_Ioo : ∀ x ∈ Ioo 0 C,
      deriv (powerElasticityModifiedUtility c C u) x =
        ((1 - x / C) / (1 + (c - 1) * (x / C))) * derivWithin u (Ici 0) x := fun x hx =>
    ((hasDerivWithinAt_powerElasticityModifiedUtility hc hC hu hx.1.le).hasDerivAt
      (Ici_mem_nhds hx.1)).deriv
  have hanti :
      StrictAntiOn (deriv (powerElasticityModifiedUtility c C u)) (interior (Icc 0 C)) := by
    rw [interior_Icc]
    intro x hx y hy hxy
    rw [hderiv_Ioo x hx, hderiv_Ioo y hy]
    have hux : 0 < derivWithin u (Ici 0) x := hu.derivWithin_pos hx.1.le
    have huy : derivWithin u (Ici 0) y ≤ derivWithin u (Ici 0) x :=
      hu.derivWithin_antitoneOn hx.1.le hy.1.le hxy.le
    have hdx_pos : 0 < 1 + (c - 1) * (x / C) := by
      have : 0 ≤ (c - 1) * (x / C) := mul_nonneg (by linarith) (div_nonneg hx.1.le hC.le)
      linarith
    have hdy_pos : 0 < 1 + (c - 1) * (y / C) := by
      have : 0 ≤ (c - 1) * (y / C) := mul_nonneg (by linarith) (div_nonneg hy.1.le hC.le)
      linarith
    have hwy_pos : 0 < (1 - y / C) / (1 + (c - 1) * (y / C)) :=
      div_pos (sub_pos.mpr ((div_lt_one hC).mpr hy.2)) hdy_pos
    have hw_lt : (1 - y / C) / (1 + (c - 1) * (y / C)) <
        (1 - x / C) / (1 + (c - 1) * (x / C)) := by
      rw [div_lt_div_iff₀ hdy_pos hdx_pos]
      have hdiff : (1 - x / C) * (1 + (c - 1) * (y / C)) -
          (1 - y / C) * (1 + (c - 1) * (x / C)) = c * ((y - x) / C) := by ring
      have hpos : 0 < c * ((y - x) / C) := mul_pos (by linarith) (div_pos (by linarith) hC)
      linarith
    calc (1 - y / C) / (1 + (c - 1) * (y / C)) * derivWithin u (Ici 0) y
        ≤ (1 - y / C) / (1 + (c - 1) * (y / C)) * derivWithin u (Ici 0) x :=
          mul_le_mul_of_nonneg_left huy hwy_pos.le
      _ < (1 - x / C) / (1 + (c - 1) * (x / C)) * derivWithin u (Ici 0) x :=
          mul_lt_mul_of_pos_right hw_lt hux
  exact hanti.strictConcaveOn_of_deriv (convex_Icc 0 C) hcont

/-- **Strict monotonicity of `powerElasticityModifiedUtility` on `[0, C]`** ([Johari2007],
Exercise 21.1(c), p. 567): for `c ≥ 1`, `C > 0`, and admissible `u`, `Û` is strictly increasing on
the feasible domain `[0, C]`. -/
theorem powerElasticityModifiedUtility_strictMonoOn {c C : ℝ} {u : ℝ → ℝ}
    (hc : 1 ≤ c) (hC : 0 < C) (hu : IsAdmissibleUtility u) :
    StrictMonoOn (powerElasticityModifiedUtility c C u) (Icc 0 C) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 C)
    (fun x hx => ((hasDerivWithinAt_powerElasticityModifiedUtility hc hC hu hx.1).mono
      Icc_subset_Ici_self).continuousWithinAt) fun x hx => ?_
  rw [interior_Icc] at hx
  rw [((hasDerivWithinAt_powerElasticityModifiedUtility hc hC hu hx.1.le).hasDerivAt
    (Ici_mem_nhds hx.1)).deriv]
  have hden : 0 < 1 + (c - 1) * (x / C) := by
    have : 0 ≤ (c - 1) * (x / C) := mul_nonneg (by linarith) (div_nonneg hx.1.le hC.le)
    linarith
  exact mul_pos (div_pos (sub_pos.mpr ((div_lt_one hC).mpr hx.2)) hden) (hu.derivWithin_pos hx.1.le)

/-- At `c = 1`, `powerElasticityModifiedUtility` coincides on `[0, C]` with Kelly's
`modifiedUtility` up to the additive constant `G.utility i 0` ([Johari2007], Theorem 21.2 and
Exercise 21.1(b)). -/
theorem powerElasticityModifiedUtility_one {ι : Type*} {G : KellyGame ι} (hC : 0 < G.capacity)
    {i : ι} (hu : IsAdmissibleUtility (G.utility i)) {x : ℝ} (hx : x ∈ Icc 0 G.capacity) :
    powerElasticityModifiedUtility 1 G.capacity (G.utility i) x =
      G.modifiedUtility i x - G.utility i 0 := by
  set h : ℝ → ℝ := fun t =>
    powerElasticityModifiedUtility 1 G.capacity (G.utility i) t -
      (G.modifiedUtility i t - G.utility i 0)
  have hdiff : ∀ t ∈ Icc 0 G.capacity, HasDerivWithinAt h 0 (Icc 0 G.capacity) t := fun t ht => by
    have h1 := (hasDerivWithinAt_powerElasticityModifiedUtility le_rfl hC hu ht.1).mono
      (Icc_subset_Ici_self : Icc 0 G.capacity ⊆ Ici 0)
    have h2 := (G.hasDerivWithinAt_modifiedUtility hu ht).sub_const (G.utility i 0)
    have hsub := h1.sub h2
    refine hsub.congr_deriv ?_
    ring
  have hconst := (convex_Icc (0 : ℝ) G.capacity).is_const_of_fderivWithin_eq_zero
    (fun t ht => (hdiff t ht).differentiableWithinAt)
    (fun t ht => by
      have hfd := (hdiff t ht).hasFDerivWithinAt
      rw [hfd.fderivWithin (uniqueDiffOn_Icc hC t ht)]
      simp) hx ⟨le_rfl, hC.le⟩
  have h0 : h 0 = 0 := by
    simp [h, powerElasticityModifiedUtility, KellyGame.modifiedUtility]
  linarith [hconst, h0]

/-! ### Generalized `GAME` problem and variational inequality (Exercises 21.1(b), 21.2(a)) -/

/-- A feasible allocation `d` solves the generalized `GAME` problem for `powerElasticityMechanism c`
if it maximizes `∑_i Û_i(d_i)` over all feasible allocations ([Johari2007], Exercise 21.1(b),
p. 567). -/
@[expose] def IsPowerElasticityGameOptimum {ι : Type*} [Fintype ι] (c : ℝ) (G : KellyGame ι)
    (d : ι → ℝ) : Prop :=
  G.IsFeasibleAllocation d ∧
    ∀ x, G.IsFeasibleAllocation x →
      ∑ i, powerElasticityModifiedUtility c G.capacity (G.utility i) (x i) ≤
        ∑ i, powerElasticityModifiedUtility c G.capacity (G.utility i) (d i)

/-- **Variational inequality for `powerElasticityMechanism c`** ([Johari2007], Exercise 21.2(a),
p. 567): for `c ≥ 1`, `2 ≤ Fintype.card ι`, positive capacity, and admissible utilities, the Nash
equilibrium allocation `d = marketAllocation (powerElasticityMechanism c) G.capacity θ` satisfies
`∑_i Û_i'(d_i) * (x_i - d_i) ≤ 0` for every feasible allocation `x`. -/
theorem IsMarketNashEquilibrium.variational_inequality_powerElasticity
    {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℝ} (hc : 1 ≤ c) {G : KellyGame ι}
    {θ : ι → ℝ} (hne : IsMarketNashEquilibrium (powerElasticityMechanism c) G θ)
    (hcard : 2 ≤ Fintype.card ι) (hC : 0 < G.capacity)
    (hU : ∀ i, IsAdmissibleUtility (G.utility i)) {x : ι → ℝ} (hx : G.IsFeasibleAllocation x) :
    let d := marketAllocation (powerElasticityMechanism c) G.capacity θ
    ∑ i, derivWithin (powerElasticityModifiedUtility c G.capacity (G.utility i)) (Ici 0) (d i) *
      (x i - d i) ≤ 0 := by
  intro d
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hreg := isRegularMarketClearing_powerElasticity hc
  obtain ⟨hθ0, herase, hle, heq⟩ :=
    (isMarketNashEquilibrium_powerElasticity_iff_kkt hc hcard hC hU).mp hne
  have hd_eq : d = G.allocation θ :=
    hreg.marketAllocation_eq_kellyAllocation hcard hC hθ0 hne.exists_ne_zero
  rw [hd_eq]
  set C := G.capacity
  set μ := (∑ j, θ j) / C
  have hW_pos : 0 < ∑ j, θ j := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    linarith [hθ0 i₀, herase i₀]
  have hμ_pos : 0 < μ := div_pos hW_pos hC
  have hsum_d : ∑ i, G.allocation θ i = C := G.sum_allocation_eq_capacity hW_pos.ne'
  have hd_feas : G.IsFeasibleAllocation (G.allocation θ) :=
    G.isFeasibleAllocation_allocation hC.le hθ0
  set lam := μ ^ c
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos hμ_pos c
  have hden_pos : ∀ i, 0 < 1 + (c - 1) * (G.allocation θ i / C) := fun i => by
    have : 0 ≤ (c - 1) * (G.allocation θ i / C) :=
      mul_nonneg (by linarith) (div_nonneg (hd_feas.1 i) hC.le)
    linarith
  have hderiv_eq : ∀ i,
      derivWithin (powerElasticityModifiedUtility c C (G.utility i)) (Ici 0) (G.allocation θ i) =
        ((1 - G.allocation θ i / C) / (1 + (c - 1) * (G.allocation θ i / C))) *
          derivWithin (G.utility i) (Ici 0) (G.allocation θ i) :=
    fun i => derivWithin_powerElasticityModifiedUtility hc hC (hU i) (hd_feas.1 i)
  have hkkt_le : ∀ i,
      derivWithin (powerElasticityModifiedUtility c C (G.utility i)) (Ici 0)
        (G.allocation θ i) ≤ lam := fun i => by
    rw [hderiv_eq i, div_mul_eq_mul_div, div_le_iff₀ (hden_pos i)]
    linarith [hle i]
  have hkkt_eq : ∀ i, 0 < G.allocation θ i →
      derivWithin (powerElasticityModifiedUtility c C (G.utility i)) (Ici 0)
        (G.allocation θ i) = lam := fun i hdi => by
    rw [hderiv_eq i, div_mul_eq_mul_div, div_eq_iff (hden_pos i).ne']
    linarith [heq i hdi]
  calc ∑ i, derivWithin (powerElasticityModifiedUtility c C (G.utility i)) (Ici 0)
        (G.allocation θ i) * (x i - G.allocation θ i)
      ≤ ∑ i, lam * (x i - G.allocation θ i) := Finset.sum_le_sum fun i _ => by
        rcases eq_or_lt_of_le (hd_feas.1 i) with hi0 | hi_pos
        · have hle_i := hkkt_le i
          rw [← hi0] at hle_i ⊢
          rw [sub_zero]
          exact mul_le_mul_of_nonneg_right hle_i (hx.1 i)
        · rw [hkkt_eq i hi_pos]
    _ = lam * (∑ i, x i - ∑ i, G.allocation θ i) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam_pos.le (by linarith [hx.2])

/-- **Unique `GAME` optimality of the Nash allocation** ([Johari2007], Exercise 21.1(b), p. 567):
for `c ≥ 1`, `2 ≤ Fintype.card ι`, positive capacity, and admissible utilities, the allocation
`d = marketAllocation (powerElasticityMechanism c) G.capacity θ` at any Nash equilibrium `θ` is
the unique solution to the generalized `GAME` problem maximizing `∑_i Û_i(d_i)`. -/
theorem IsMarketNashEquilibrium.isPowerElasticityGameOptimum_unique
    {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℝ} (hc : 1 ≤ c) {G : KellyGame ι}
    {θ : ι → ℝ} (hne : IsMarketNashEquilibrium (powerElasticityMechanism c) G θ)
    (hcard : 2 ≤ Fintype.card ι) (hC : 0 < G.capacity)
    (hU : ∀ i, IsAdmissibleUtility (G.utility i)) :
    let d := marketAllocation (powerElasticityMechanism c) G.capacity θ
    IsPowerElasticityGameOptimum c G d ∧ ∀ d', IsPowerElasticityGameOptimum c G d' → d' = d := by
  intro d
  have hreg := isRegularMarketClearing_powerElasticity hc
  have hd_feas : G.IsFeasibleAllocation d :=
    hreg.smooth.isFeasibleAllocation_marketAllocation hcard hC hne.nonneg hne.exists_ne_zero
  have hd_opt : IsPowerElasticityGameOptimum c G d := by
    refine ⟨hd_feas, fun x hx => ?_⟩
    have hvi := hne.variational_inequality_powerElasticity hc hcard hC hU hx
    have htan : ∀ i,
        powerElasticityModifiedUtility c G.capacity (G.utility i) (x i) ≤
          powerElasticityModifiedUtility c G.capacity (G.utility i) (d i) +
            derivWithin (powerElasticityModifiedUtility c G.capacity (G.utility i)) (Ici 0) (d i) *
              (x i - d i) := fun i => by
      have hsc := powerElasticityModifiedUtility_strictConcaveOn hc hC (hU i)
      have hhd := (hasDerivWithinAt_powerElasticityModifiedUtility hc hC (hU i) (hd_feas.1 i)).mono
        (Icc_subset_Ici_self : Icc 0 G.capacity ⊆ Ici 0)
      rw [← derivWithin_powerElasticityModifiedUtility hc hC (hU i) (hd_feas.1 i)] at hhd
      exact hsc.concaveOn.le_add_mul_of_hasDerivWithinAt
        ⟨hd_feas.1 i, G.isFeasibleAllocation_le_capacity hd_feas i⟩
        ⟨hx.1 i, G.isFeasibleAllocation_le_capacity hx i⟩ hhd
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => htan i
    rw [Finset.sum_add_distrib] at hsum
    linarith
  refine ⟨hd_opt, fun d' hd' => ?_⟩
  by_contra hne_d
  obtain ⟨i₀, hi₀⟩ : ∃ i, d' i ≠ d i := by
    by_contra! hall
    exact hne_d (funext hall)
  set m : ι → ℝ := fun i => (1 / 2 : ℝ) * d' i + (1 / 2 : ℝ) * d i
  have hm_feas : G.IsFeasibleAllocation m := by
    refine ⟨fun i => by dsimp only [m]; linarith [hd'.1.1 i, hd_feas.1 i], ?_⟩
    calc ∑ i, m i = (1 / 2 : ℝ) * ∑ i, d' i + (1 / 2 : ℝ) * ∑ i, d i := by
          simp only [m, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (1 / 2 : ℝ) * G.capacity + (1 / 2 : ℝ) * G.capacity := by linarith [hd'.1.2, hd_feas.2]
      _ = G.capacity := by ring
  have hle_i : ∀ i,
      (1 / 2 : ℝ) * powerElasticityModifiedUtility c G.capacity (G.utility i) (d' i) +
        (1 / 2 : ℝ) * powerElasticityModifiedUtility c G.capacity (G.utility i) (d i) ≤
      powerElasticityModifiedUtility c G.capacity (G.utility i) (m i) := fun i => by
    have hc_i := (powerElasticityModifiedUtility_strictConcaveOn hc hC (hU i)).concaveOn.2
      ⟨hd'.1.1 i, G.isFeasibleAllocation_le_capacity hd'.1 i⟩
      ⟨hd_feas.1 i, G.isFeasibleAllocation_le_capacity hd_feas i⟩
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simpa only [m, smul_eq_mul] using hc_i
  have hlt_i0 :
      (1 / 2 : ℝ) * powerElasticityModifiedUtility c G.capacity (G.utility i₀) (d' i₀) +
        (1 / 2 : ℝ) * powerElasticityModifiedUtility c G.capacity (G.utility i₀) (d i₀) <
      powerElasticityModifiedUtility c G.capacity (G.utility i₀) (m i₀) := by
    have hsc_i0 := (powerElasticityModifiedUtility_strictConcaveOn hc hC (hU i₀)).2
      ⟨hd'.1.1 i₀, G.isFeasibleAllocation_le_capacity hd'.1 i₀⟩
      ⟨hd_feas.1 i₀, G.isFeasibleAllocation_le_capacity hd_feas i₀⟩ hi₀
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simpa only [m, smul_eq_mul] using hsc_i0
  have hsum_lt := Finset.sum_lt_sum (fun i _ => hle_i i) ⟨i₀, Finset.mem_univ i₀, hlt_i0⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_lt
  linarith [hd_opt.2 m hm_feas, hd'.2 d hd_feas]

/-! ### Variational efficiency constant `β(D_c)` (Exercise 21.2(a, b, c)) -/

private def powerElasticityBetaSet (c : ℝ) : Set ℝ :=
  { q : ℝ | ∃ (u : ℝ → ℝ) (C d x : ℝ),
    IsAdmissibleUtility u ∧ 0 ≤ u 0 ∧ 0 < C ∧ d ∈ Icc 0 C ∧ x ∈ Ioc 0 C ∧
    q = (u d + derivWithin (powerElasticityModifiedUtility c C u) (Ici 0) d * (x - d)) / u x }

/-- The variational-inequality efficiency constant `β(D_c)` for `powerElasticityMechanism c`
([Johari2007], Exercise 21.2, p. 567 and Eq. (21.24) with Footnote 1, p. 550):
`inf_{u ∈ U, u(0) ≥ 0} inf_{C > 0} inf_{0 ≤ d ≤ C, 0 < x ≤ C} (u d + Û'(d) (x - d)) / u x`. -/
noncomputable def powerElasticityBeta (c : ℝ) : ℝ :=
  sInf (powerElasticityBetaSet c)

private theorem mem_powerElasticityBetaSet_linear {c d : ℝ} (hc : 1 ≤ c) (hd : d ∈ Icc (0 : ℝ) 1) :
    d + ((1 - d) / (1 + (c - 1) * d)) * (1 - d) ∈ powerElasticityBetaSet c := by
  refine ⟨fun t => 1 * t, 1, d, 1, KellyGame.isAdmissibleUtility_linear zero_lt_one, by norm_num,
    zero_lt_one, hd, ⟨zero_lt_one, le_rfl⟩, ?_⟩
  rw [derivWithin_powerElasticityModifiedUtility hc zero_lt_one
    (KellyGame.isAdmissibleUtility_linear zero_lt_one) hd.1,
    KellyGame.derivWithin_linear hd.1]
  simp

private theorem elasticityEfficiencyBound_le_of_mem_betaSet {c q : ℝ} (hc : 1 ≤ c)
    (hq : q ∈ powerElasticityBetaSet c) : elasticityEfficiencyBound c ≤ q := by
  rcases hq with ⟨u, C, d, x, hu, hu0, hC, hd, hx, rfl⟩
  have hux_pos : 0 < u x := lt_of_le_of_lt hu0 (hu.strictMonoOn le_rfl hx.1.le hx.1)
  rw [le_div_iff₀ hux_pos, derivWithin_powerElasticityModifiedUtility hc hC hu hd.1]
  have hpt := pointwise_powerElasticity_bound hu hu0 hc hC hd ⟨hx.1.le, hx.2⟩
  linarith

private theorem bddBelow_powerElasticityBetaSet {c : ℝ} (hc : 1 ≤ c) :
    BddBelow (powerElasticityBetaSet c) :=
  ⟨elasticityEfficiencyBound c, fun _ hq => elasticityEfficiencyBound_le_of_mem_betaSet hc hq⟩

/-- **Exact evaluation of `β(D_c)`** ([Johari2007], Exercise 21.2(b), p. 567): for every `c ≥ 1`,
`powerElasticityBeta c = elasticityEfficiencyBound c` (establishing both `β(D_c) ≥ G(c)` and
exact attainment at `u(x) = x`, `C = 1`, `d = 1 / (√c + 1)`, `x = 1`). -/
theorem powerElasticityBeta_eq_elasticityEfficiencyBound {c : ℝ} (hc : 1 ≤ c) :
    powerElasticityBeta c = elasticityEfficiencyBound c := by
  set s := Real.sqrt c
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = c := Real.sq_sqrt (by linarith)
  set dStar := 1 / (s + 1)
  have hdStar_mem : dStar ∈ Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]; linarith
  have hval : dStar + ((1 - dStar) / (1 + (c - 1) * dStar)) * (1 - dStar) =
      elasticityEfficiencyBound c := by
    rw [elasticityEfficiencyBound_def]
    change dStar + ((1 - dStar) / (1 + (c - 1) * dStar)) * (1 - dStar) =
      (2 * s + 1) / (s + 1) ^ 2
    have hden : 1 + (c - 1) * dStar = s := by
      dsimp only [dStar]
      rw [← hs_sq]
      field_simp [(by positivity : s + 1 ≠ 0)]
      ring
    rw [hden]
    dsimp only [dStar]
    field_simp [(by positivity : s + 1 ≠ 0), hs_pos.ne']
    ring
  have hmem : elasticityEfficiencyBound c ∈ powerElasticityBetaSet c :=
    hval ▸ mem_powerElasticityBetaSet_linear hc hdStar_mem
  exact le_antisymm (csInf_le (bddBelow_powerElasticityBetaSet hc) hmem)
    (le_csInf ⟨_, hmem⟩ fun _ hq => elasticityEfficiencyBound_le_of_mem_betaSet hc hq)

/-- **Variational-inequality lower bound `β(D_c) ≤ ρ(D_c)`** ([Johari2007], Exercise 21.2(a),
p. 567): proved directly from the variational inequality for `powerElasticityModifiedUtility`. -/
theorem powerElasticityBeta_le_efficiencyRatio {c : ℝ} (hc : 1 ≤ c) :
    powerElasticityBeta c ≤ efficiencyRatio (powerElasticityMechanism c) := by
  have hreg := isRegularMarketClearing_powerElasticity hc
  have hbdd := bddBelow_powerElasticityBetaSet hc
  have hbeta_le_one : powerElasticityBeta c ≤ 1 := by
    have h1 := mem_powerElasticityBetaSet_linear hc (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1)
    have hsimp : (1 : ℝ) + ((1 - 1) / (1 + (c - 1) * 1)) * (1 - 1) = 1 := by ring
    rw [hsimp] at h1
    exact csInf_le hbdd h1
  refine hreg.le_efficiencyRatio fun R hR G dOpt θ hC hU hU0 hdOpt hne => ?_
  set d := marketAllocation (powerElasticityMechanism c) G.capacity θ
  have hd_feas : G.IsFeasibleAllocation d :=
    hreg.smooth.isFeasibleAllocation_marketAllocation (by simpa using hR) hC
      hne.nonneg hne.exists_ne_zero
  have hvi := hne.variational_inequality_powerElasticity hc (by simpa using hR) hC hU hdOpt.1
  have hpt : ∀ r, powerElasticityBeta c * G.utility r (dOpt r) ≤
      G.utility r (d r) +
        derivWithin (powerElasticityModifiedUtility c G.capacity (G.utility r)) (Ici 0) (d r) *
          (dOpt r - d r) := fun r => by
    rcases eq_or_lt_of_le (hdOpt.1.1 r) with hr0 | hr_pos
    · rw [← hr0, zero_sub, derivWithin_powerElasticityModifiedUtility hc hC (hU r) (hd_feas.1 r)]
      have hdC_nn : 0 ≤ d r / G.capacity := div_nonneg (hd_feas.1 r) hC.le
      have hden_ge : 1 ≤ 1 + (c - 1) * (d r / G.capacity) := by
        have : 0 ≤ (c - 1) * (d r / G.capacity) := mul_nonneg (by linarith) hdC_nn
        linarith
      have hwt_le : (1 - d r / G.capacity) / (1 + (c - 1) * (d r / G.capacity)) ≤ 1 := by
        rw [div_le_one (by linarith)]
        nlinarith
      have htan := (hU r).le_add_derivWithin (hd_feas.1 r) le_rfl
      have hdu_pos : 0 < derivWithin (G.utility r) (Ici 0) (d r) :=
        (hU r).derivWithin_pos (hd_feas.1 r)
      have hmul : ((1 - d r / G.capacity) / (1 + (c - 1) * (d r / G.capacity))) *
            derivWithin (G.utility r) (Ici 0) (d r) * d r ≤
          derivWithin (G.utility r) (Ici 0) (d r) * d r := by
        have h1 : ((1 - d r / G.capacity) / (1 + (c - 1) * (d r / G.capacity))) *
              derivWithin (G.utility r) (Ici 0) (d r) ≤
            1 * derivWithin (G.utility r) (Ici 0) (d r) :=
          mul_le_mul_of_nonneg_right hwt_le hdu_pos.le
        rw [one_mul] at h1
        exact mul_le_mul_of_nonneg_right h1 (hd_feas.1 r)
      have hbeta_u0 : powerElasticityBeta c * G.utility r 0 ≤ G.utility r 0 :=
        mul_le_of_le_one_left (hU0 r) hbeta_le_one
      linarith
    · have hu_pos : 0 < G.utility r (dOpt r) :=
        lt_of_le_of_lt (hU0 r) ((hU r).strictMonoOn le_rfl hr_pos.le hr_pos)
      have hmem :
          (G.utility r (d r) +
            derivWithin (powerElasticityModifiedUtility c G.capacity (G.utility r)) (Ici 0) (d r) *
              (dOpt r - d r)) / G.utility r (dOpt r) ∈ powerElasticityBetaSet c :=
        ⟨G.utility r, G.capacity, d r, dOpt r, hU r, hU0 r, hC,
          ⟨hd_feas.1 r, G.isFeasibleAllocation_le_capacity hd_feas r⟩,
          ⟨hr_pos, G.isFeasibleAllocation_le_capacity hdOpt.1 r⟩, rfl⟩
      exact (le_div_iff₀ hu_pos).mp (csInf_le hbdd hmem)
  have hsum := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hpt r
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  change powerElasticityBeta c * ∑ r, G.utility r (dOpt r) ≤ ∑ r, G.utility r (d r)
  linarith

/-- **Tightness instances for `powerElasticityMechanism c`** ([Johari2007], Exercise 21.2(c),
p. 568): for every `c ≥ 1` and `δ > 0`, there exists a finite admissible nonnegative utility system
whose unique Nash equilibrium achieves welfare ratio strictly below `G(c) + δ` (matching
`efficiencyRatio_powerElasticity : efficiencyRatio (powerElasticityMechanism c) = G(c)`). -/
theorem exists_powerElasticity_nash_welfare_ratio_lt {c δ : ℝ} (hc : 1 ≤ c) (hδ : 0 < δ) :
    ∃ (R : ℕ) (_ : 2 ≤ R) (G : KellyGame (Fin R)) (d θ : Fin R → ℝ),
      0 < G.capacity ∧
      (∀ r, IsAdmissibleUtility (G.utility r)) ∧
      (∀ r, 0 ≤ G.utility r 0) ∧
      G.IsSocialOptimum d ∧
      IsMarketNashEquilibrium (powerElasticityMechanism c) G θ ∧
      G.welfare (marketAllocation (powerElasticityMechanism c) G.capacity θ) / G.welfare d <
        elasticityEfficiencyBound c + δ := by
  have hlt : efficiencyRatio (powerElasticityMechanism c) < elasticityEfficiencyBound c + δ := by
    rw [efficiencyRatio_powerElasticity hc]; linarith
  exact (isRegularMarketClearing_powerElasticity hc).exists_nash_welfare_ratio_lt hlt

end Cslib.GameTheory
