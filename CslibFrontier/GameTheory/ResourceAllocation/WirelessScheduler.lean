/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.ResourceAllocation.NUMTrajectoryExistence
import CslibFrontier.Foundations.Analysis.Convex.FirstOrder
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact

/-!
# Wireless Max-Weight trajectory existence, Cesàro optimality, and approximate scheduling

This module closes the wireless scheduling, Carathéodory trajectory well-posedness, and
long-run time-fraction optimality gaps for Section 22.1 of [OzdaglarSrikant2007] (pp. 577–578,
Eqs. (22.15)–(22.21)):

1. **Continuous-time wireless Max-Weight trajectory existence, Filippov/Euler-limit
   identification, uniqueness, unconditional convergence, and Cesàro time-fraction optimality**:
   * `WirelessNetworkModel.maxWeightSchedule` and `maxWeightCornerDist` select an explicit single
     pure schedule maximizing `∑_{l ∈ M_s} p_l c_l` (Eq. (22.20), p. 578).
   * `WirelessNetworkModel.IsWirelessDualTrajectory.eqOn_of_myopic` proves global uniqueness of
     both link prices `p(t)` and source rates `x(t)` on `[0, ∞)` across all Carathéodory
     trajectories under myopic rate control and Max-Weight scheduling.
   * `WirelessNetworkModel.exists_isWirelessDualTrajectory_of_myopic` proves global trajectory
     existence on `[0, ∞)` via `exists_projDrift_trajectory_of_compactSelection`, explicitly
     identifying the trajectory as the uniform-on-compacts limit of single-schedule projected
     Euler trajectories (`maxWeightCornerDist`), and
     `exists_isWirelessDualTrajectory_tendsto_of_myopic` yields unconditional global convergence.
   * `WirelessNetworkModel.IsWirelessDualTrajectory.isWirelessOptimum_of_cesaro_cluster` proves
     that every cluster point of the continuous-time Cesàro time-average schedule distribution
     `cesaroSchedule f T s = (1 / T) ∫_0^T f s t dt` as `T → ∞` satisfies `W.IsWirelessOptimum`,
     formalizing the long-run time-fraction optimality statement on p. 578.
2. **Discrete-time single-schedule `γ`-approximate & exact Max-Weight dual congestion control**:
   * `WirelessNetworkModel.wirelessDualIter` runs a single pure schedule `sched (p k)` at every
     slot `k` with projected queue/price updates
     `p_{k + 1, l} = max 0 (p_{k, l} + α (y_{k, l} - 1_{l ∈ M_{s_k}} c_l))`.
   * Under any `γ`-approximate scheduler (`IsGammaApproxScheduler γ sched`, `0 < γ ≤ 1`),
     `wirelessDualIter_welfare_sub_le` proves the exact drift-plus-penalty welfare guarantee
     `W.welfare x* - W.welfare (empiricalAvgRate x K) ≤ (∑ l, p₀ l ^ 2) / (2 α K) + α |L| B^2 / 2`
     against every `γ`-scaled feasible optimum `(x*, f*)`.
   * `wirelessDualIter_load_sub_scheduledCapacity_le` and `wirelessDualIter_lyapunov_le` bound
     empirical capacity violation by `O(1 / (α K) + 1 / √K)` under exact Max-Weight (`γ = 1`).
3. **Concrete computable greedy local-conflict & `1 / 2`-approximate matching scheduler**:
   * `greedySchedule` sorts links by weight and greedily adds conflict-free links;
     `greedySchedule_approx` proves a `1 / k` weight approximation whenever every link conflicts
     with at most `k` links in any valid schedule (yielding `1 / (Δ + 1)` on degree-`Δ`
     interference graphs).
   * `greedyMatchingSchedule_half_approx` specializes to primary-interference (node-exclusive
     matching) wireless networks, establishing `γ = 1 / 2` (`IsGammaApproxScheduler (1 / 2)`) and
     providing a concrete, end-to-end approximate wireless scheduler.

## Main definitions

* `Cslib.GameTheory.WirelessNetworkModel.scheduledCapacityLinearMap`, `maxWeightSchedule`,
  `maxWeightCornerDist`, `cesaroSchedule`: continuous-time wireless scheduling operators.
* `Cslib.GameTheory.WirelessNetworkModel.IsGammaApproxScheduler`, `wirelessDualStep`,
  `wirelessDualIter`, `empiricalAvgRate`, `empiricalScheduleDist`: discrete-time single-schedule
  wireless dual control.
* `Cslib.GameTheory.IsConflictFree`, `greedyFromList`, `greedySchedule`, `sharesEndpoint`:
  computable greedy conflict-free and matching wireless schedulers.

## Main results

* `Cslib.GameTheory.WirelessNetworkModel.IsWirelessDualTrajectory.eqOn_of_myopic`,
  `WirelessNetworkModel.exists_isWirelessDualTrajectory_of_myopic`,
  `WirelessNetworkModel.exists_isWirelessDualTrajectory_tendsto_of_myopic`,
  `WirelessNetworkModel.IsWirelessDualTrajectory.isWirelessOptimum_of_cesaro_cluster`: wireless
  trajectory uniqueness, Filippov/Euler-limit existence, unconditional convergence, and Cesàro
  schedule-fraction optimality ([OzdaglarSrikant2007], §22.1, Eqs. (22.15)–(22.21), pp. 577–578).
* `Cslib.GameTheory.WirelessNetworkModel.wirelessDualIter_welfare_sub_le`,
  `wirelessDualIter_load_sub_scheduledCapacity_le`, `wirelessDualIter_lyapunov_le`: discrete-time
  single-schedule `γ`-approximate and exact Max-Weight performance bounds.
* `Cslib.GameTheory.greedySchedule_isConflictFree`, `greedySchedule_approx`,
  `greedyMatchingSchedule_half_approx`: computable greedy `1 / k` and `1 / 2` matching
  approximations.

## References

* [OzdaglarSrikant2007]
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Cslib.GameTheory

/-! ### Part 1: Wireless Max-Weight trajectory existence, uniqueness, and Cesàro optimality -/

theorem isCompact_isScheduleDist {S : Type*} [Fintype S] :
    IsCompact {f : S → ℝ | IsScheduleDist f} := by
  have hsub : {f : S → ℝ | IsScheduleDist f} ⊆ Set.pi Set.univ fun _ : S => Icc (0 : ℝ) 1 :=
    fun f hf s _ => ⟨hf.1 s, (Finset.single_le_sum (fun s' _ => hf.1 s') (Finset.mem_univ s)).trans
      hf.2⟩
  have h1 : IsClosed {f : S → ℝ | ∀ s, 0 ≤ f s} := by
    simpa only [Set.ofPred_forall] using
      isClosed_iInter fun s => isClosed_le continuous_const (continuous_apply s)
  have h2 : IsClosed {f : S → ℝ | ∑ s, f s ≤ 1} :=
    isClosed_le (continuous_finsetSum _ fun s _ => continuous_apply s) continuous_const
  have heq : {f : S → ℝ | IsScheduleDist f} =
      {f : S → ℝ | ∀ s, 0 ≤ f s} ∩ {f : S → ℝ | ∑ s, f s ≤ 1} := by
    ext f; rfl
  rw [heq]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset (h1.inter h2) hsub

theorem convex_isScheduleDist {S : Type*} [Fintype S] :
    Convex ℝ {f : S → ℝ | IsScheduleDist f} := by
  intro f₁ hf₁ f₂ hf₂ a b ha hb hab
  refine ⟨fun s => add_nonneg (mul_nonneg ha (hf₁.1 s)) (mul_nonneg hb (hf₂.1 s)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  nlinarith [hf₁.2, hf₂.2]

namespace WirelessNetworkModel

variable {R L S : Type*} (W : WirelessNetworkModel R L S)

/-- `W.scheduledCapacity` bundled as a linear map `(S → ℝ) →ₗ[ℝ] (L → ℝ)`. -/
@[expose] def scheduledCapacityLinearMap [Fintype S] [DecidableEq L] :
    (S → ℝ) →ₗ[ℝ] (L → ℝ) where
  toFun := W.scheduledCapacity
  map_add' f₁ f₂ := funext fun l => by
    simp only [scheduledCapacity, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c f := funext fun l => by
    simp only [scheduledCapacity, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
      Finset.mul_sum]

@[simp]
theorem scheduledCapacityLinearMap_apply [Fintype S] [DecidableEq L] (f : S → ℝ) (l : L) :
    W.scheduledCapacityLinearMap f l = W.scheduledCapacity f l := rfl

/-- Explicit single-schedule Max-Weight selector choosing a schedule `s* ∈ S` maximizing
`W.scheduleWeight p s = ∑_{l ∈ M_s} p_l c_l` ([OzdaglarSrikant2007], §22.1, p. 578). -/
noncomputable def maxWeightSchedule [Fintype S] [Nonempty S] (p : L → ℝ) : S :=
  Classical.choose (Finset.exists_max_image Finset.univ (W.scheduleWeight p) Finset.univ_nonempty)

theorem scheduleWeight_le_maxWeightSchedule [Fintype S] [Nonempty S] (p : L → ℝ) (s : S) :
    W.scheduleWeight p s ≤ W.scheduleWeight p (W.maxWeightSchedule p) :=
  (Classical.choose_spec
    (Finset.exists_max_image Finset.univ (W.scheduleWeight p) Finset.univ_nonempty)).2
    s (Finset.mem_univ s)

/-- Pure corner schedule distribution `Pi.single (W.maxWeightSchedule p) 1` activating the single
Max-Weight schedule at link prices `p`. -/
@[expose] noncomputable def maxWeightCornerDist [Fintype S] [DecidableEq S] [Nonempty S]
    (p : L → ℝ) : S → ℝ :=
  Pi.single (W.maxWeightSchedule p) 1

theorem isScheduleDist_single [Fintype S] [DecidableEq S] (s : S) :
    IsScheduleDist (Pi.single s (1 : ℝ) : S → ℝ) := by
  refine ⟨fun s' => ?_, ?_⟩
  · by_cases h : s' = s <;> simp [h]
  · simp

theorem scheduledCapacity_single [Fintype S] [DecidableEq L] [DecidableEq S] (s : S) (l : L) :
    W.scheduledCapacity (Pi.single s (1 : ℝ)) l = if l ∈ W.schedule s then W.capacity l else 0 := by
  classical
  unfold scheduledCapacity
  by_cases hl : l ∈ W.schedule s
  · rw [ite_eq_left hl, Finset.sum_eq_single s]
    · simp
    · intro s' _ hne; simp [Pi.single_eq_of_ne hne]
    · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hl⟩) hnot
  · rw [ite_eq_right hl]
    refine Finset.sum_eq_zero fun s' hs' => ?_
    have hne : s' ≠ s := fun heq => hl (heq ▸ (Finset.mem_filter.mp hs').2)
    simp [Pi.single_eq_of_ne hne]

theorem maxWeightCornerDist_isScheduleDist [Fintype S] [DecidableEq S] [Nonempty S] (p : L → ℝ) :
    IsScheduleDist (W.maxWeightCornerDist p) :=
  isScheduleDist_single (W.maxWeightSchedule p)

theorem maxWeightCornerDist_opt [Fintype L] [Fintype S] [DecidableEq L] [DecidableEq S]
    [Nonempty S] (hcap : ∀ l, 0 ≤ W.capacity l) {p : L → ℝ} (hp : ∀ l, 0 ≤ p l)
    {f' : S → ℝ} (hf' : IsScheduleDist f') :
    ∑ l, p l * W.scheduledCapacity f' l ≤
      ∑ l, p l * W.scheduledCapacity (W.maxWeightCornerDist p) l := by
  have hle := W.sum_price_mul_scheduledCapacity_le_maxWeight hp hcap hf'
  have heq_corner : ∑ l, p l * W.scheduledCapacity (W.maxWeightCornerDist p) l =
      W.scheduleWeight p (W.maxWeightSchedule p) := by
    rw [W.sum_price_mul_scheduledCapacity_eq, maxWeightCornerDist]
    simp [Pi.single_apply]
  have hsup_le : Finset.univ.sup' Finset.univ_nonempty (W.scheduleWeight p) ≤
      W.scheduleWeight p (W.maxWeightSchedule p) :=
    Finset.sup'_le _ _ fun s _ => W.scheduleWeight_le_maxWeightSchedule p s
  linarith

/-- **Global uniqueness of wireless Max-Weight price and rate trajectories**
([OzdaglarSrikant2007], §22.1, Eqs. (22.15), (22.21), p. 578): any two Carathéodory trajectories
`(x₁, f₁, p₁)` and `(x₂, f₂, p₂)` starting at `p₁ 0 = p₂ 0` under myopic rate control and
Max-Weight scheduling have identical link prices `p₁ t = p₂ t` and identical source rates
`x₁ t = x₂ t` for all `t ≥ 0`. -/
theorem IsWirelessDualTrajectory.eqOn_of_myopic [Fintype R] [Fintype L] [Fintype S]
    [DecidableEq L] {W : WirelessNetworkModel R L S}
    {x₁ x₂ : ℝ → R → ℝ} {f₁ f₂ : ℝ → S → ℝ} {p₁ p₂ : ℝ → L → ℝ}
    (hU : ∀ r, IsAdmissibleUtility (W.utility r))
    (hstrict : ∀ r, StrictConcaveOn ℝ (Ici 0) (W.utility r))
    (h₁ : W.IsWirelessDualTrajectory x₁ f₁ p₁) (h₂ : W.IsWirelessDualTrajectory x₂ f₂ p₂)
    (hf₁_dist : ∀ t ∈ Ici (0 : ℝ), IsScheduleDist (f₁ t))
    (hf₁_max : ∀ t ∈ Ici (0 : ℝ), ∀ f', IsScheduleDist f' →
      ∑ l, p₁ t l * W.scheduledCapacity f' l ≤ ∑ l, p₁ t l * W.scheduledCapacity (f₁ t) l)
    (hf₂_dist : ∀ t ∈ Ici (0 : ℝ), IsScheduleDist (f₂ t))
    (hf₂_max : ∀ t ∈ Ici (0 : ℝ), ∀ f', IsScheduleDist f' →
      ∑ l, p₂ t l * W.scheduledCapacity f' l ≤ ∑ l, p₂ t l * W.scheduledCapacity (f₂ t) l)
    (hx₁0 : ∀ t ∈ Ici (0 : ℝ), ∀ r, 0 ≤ x₁ t r)
    (hx₂0 : ∀ t ∈ Ici (0 : ℝ), ∀ r, 0 ≤ x₂ t r)
    (hctrl₁_le : ∀ t ∈ Ici (0 : ℝ), ∀ r,
      derivWithin (W.utility r) (Ici 0) (x₁ t r) ≤ W.routePrice (p₁ t) r)
    (hctrl₁_eq : ∀ t ∈ Ici (0 : ℝ), ∀ r,
      0 < x₁ t r → derivWithin (W.utility r) (Ici 0) (x₁ t r) = W.routePrice (p₁ t) r)
    (hctrl₂_le : ∀ t ∈ Ici (0 : ℝ), ∀ r,
      derivWithin (W.utility r) (Ici 0) (x₂ t r) ≤ W.routePrice (p₂ t) r)
    (hctrl₂_eq : ∀ t ∈ Ici (0 : ℝ), ∀ r,
      0 < x₂ t r → derivWithin (W.utility r) (Ici 0) (x₂ t r) = W.routePrice (p₂ t) r)
    (hinit : p₁ 0 = p₂ 0) :
    (∀ t ∈ Ici (0 : ℝ), p₁ t = p₂ t) ∧ ∀ t ∈ Ici (0 : ℝ), x₁ t = x₂ t := by
  have hp_eq : ∀ t ∈ Ici (0 : ℝ), p₁ t = p₂ t :=
    eqOn_of_monotone_projDrift_traj h₁.1 h₂.1 h₁.2 h₂.2 hinit fun s hs => by
      have hsplit : ∑ l, (p₁ s l - p₂ s l) *
            ((W.linkLoad (x₁ s) l - W.scheduledCapacity (f₁ s) l) -
              (W.linkLoad (x₂ s) l - W.scheduledCapacity (f₂ s) l)) =
          (∑ r, (W.routePrice (p₁ s) r - W.routePrice (p₂ s) r) * (x₁ s r - x₂ s r)) +
          (∑ l, p₁ s l * W.scheduledCapacity (f₂ s) l -
            ∑ l, p₁ s l * W.scheduledCapacity (f₁ s) l) +
          (∑ l, p₂ s l * W.scheduledCapacity (f₁ s) l -
            ∑ l, p₂ s l * W.scheduledCapacity (f₂ s) l) := by
        have hload : ∑ r, (W.routePrice (p₁ s) r - W.routePrice (p₂ s) r) * (x₁ s r - x₂ s r) =
            ∑ l, (p₁ s l - p₂ s l) * (W.linkLoad (x₁ s) l - W.linkLoad (x₂ s) l) := by
          simpa only [W.toNetworkUtilityModel.routePrice_sub, W.toNetworkUtilityModel.linkLoad_sub]
            using W.toNetworkUtilityModel.sum_routePrice_mul_eq_sum_price_mul_linkLoad
              (fun l => p₁ s l - p₂ s l) (fun r => x₁ s r - x₂ s r)
        rw [hload]
        simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [hsplit]
      have hrate : ∑ r, (W.routePrice (p₁ s) r - W.routePrice (p₂ s) r) * (x₁ s r - x₂ s r) ≤ 0 :=
        Finset.sum_nonpos fun r _ =>
          let h := NetworkUtilityModel.myopic_rate_term_le (hU r) (hx₁0 s hs r) (hx₂0 s hs r)
            (hctrl₁_le s hs r) (hctrl₁_eq s hs r) (hctrl₂_le s hs r) (hctrl₂_eq s hs r)
          h.1.trans h.2
      linarith [hf₁_max s hs (f₂ s) (hf₂_dist s hs), hf₂_max s hs (f₁ s) (hf₁_dist s hs)]
  refine ⟨hp_eq, fun t ht => funext fun r => ?_⟩
  have hq_eq : W.routePrice (p₁ t) r = W.routePrice (p₂ t) r := by rw [hp_eq t ht]
  exact myopic_rate_eq_of_routePrice_eq (hU r) (hstrict r) (hx₁0 t ht r) (hx₂0 t ht r)
    (hctrl₁_le t ht r) (hctrl₁_eq t ht r)
    (hq_eq ▸ hctrl₂_le t ht r) (fun h => hq_eq ▸ hctrl₂_eq t ht r h)

/-- **Global existence and single-schedule Euler/Filippov limit of wireless Max-Weight dual
trajectories** ([OzdaglarSrikant2007], §22.1, Eqs. (22.15), (22.21), p. 578):
for nonnegative link capacities, strictly concave admissible utilities, nonempty finite schedules
`S`, and any nonnegative initial price `p₀` admitting an initial myopic rate `x₀ ≥ 0`, there exists
a global Carathéodory trajectory `(x, f, p)` on `[0, ∞)` satisfying `W.IsWirelessDualTrajectory`,
myopic rate control, and Max-Weight scheduling at every instant, realized as the
uniform-on-compacts limit of a subsequence of explicit single-schedule projected Euler
interpolants using `W.maxWeightCornerDist`. -/
theorem exists_isWirelessDualTrajectory_of_myopic [Fintype R] [Fintype L] [Fintype S]
    [DecidableEq L] [DecidableEq S] [Nonempty S]
    (hcap : ∀ l, 0 ≤ W.capacity l)
    (hU : ∀ r, IsAdmissibleUtility (W.utility r))
    (hstrict : ∀ r, StrictConcaveOn ℝ (Ici 0) (W.utility r))
    {p₀ : L → ℝ} (hp₀ : ∀ l, 0 ≤ p₀ l)
    {x₀ : R → ℝ} (hx₀0 : ∀ r, 0 ≤ x₀ r)
    (hx₀_le : ∀ r, derivWithin (W.utility r) (Ici 0) (x₀ r) ≤ W.routePrice p₀ r) :
    let X : R → ℝ := fun r => max (x₀ r) ((∑ l ∈ W.route r, W.capacity l) + 1)
    let g : (L → ℝ) → L → ℝ := fun p l =>
      W.linkLoad (fun r => clampedMyopicRate (W.utility r) (X r) (W.routePrice p r)) l
    ∃ x f p, p 0 = p₀ ∧ W.IsWirelessDualTrajectory x f p ∧
      (∀ t ∈ Ici (0 : ℝ), IsScheduleDist (f t)) ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ f', IsScheduleDist f' →
        ∑ l, p t l * W.scheduledCapacity f' l ≤ ∑ l, p t l * W.scheduledCapacity (f t) l) ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ r, 0 ≤ x t r) ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ r,
        derivWithin (W.utility r) (Ici 0) (x t r) ≤ W.routePrice (p t) r) ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ r,
        0 < x t r → derivWithin (W.utility r) (Ici 0) (x t r) = W.routePrice (p t) r) ∧
      ∃ diag : ℕ → ℕ, StrictMono diag ∧
        ∀ T ∈ Ici (0 : ℝ), ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t ∈ Icc (0 : ℝ) T, ∀ l,
          |projEulerInterp
              (projEulerSeq g 0 W.scheduledCapacityLinearMap W.maxWeightCornerDist p₀
                (1 / ((diag n : ℝ) + 1)))
              (1 / ((diag n : ℝ) + 1)) t l - p t l| < ε := by
  intro X g
  have hX0 : ∀ r, 0 ≤ X r := fun r => (hx₀0 r).trans (le_max_left _ _)
  let B : ℝ := (∑ r : R, X r) + ∑ l : L, W.capacity l
  have hB0 : 0 ≤ B := add_nonneg (Finset.sum_nonneg fun r _ => hX0 r)
    (Finset.sum_nonneg fun l _ => hcap l)
  have hg_cont : ContinuousOn g {p | ∀ l, 0 ≤ p l} :=
    (continuous_pi fun l => continuous_finsetSum _ fun r _ =>
      (continuous_clampedMyopicRate (hU r) (hstrict r) (hX0 r)).comp
        (continuous_finsetSum _ fun l' _ => continuous_apply l')).continuousOn
  have hB : ∀ p, (∀ l, 0 ≤ p l) → ∀ f ∈ {f : S → ℝ | IsScheduleDist f}, ∀ l,
      |g p l - ((0 : L → ℝ) l + W.scheduledCapacityLinearMap f l)| ≤ B := by
    intro p _ f hf l
    simp only [Pi.zero_apply, zero_add, scheduledCapacityLinearMap_apply]
    have hload_nn : 0 ≤ g p l := Finset.sum_nonneg fun r _ =>
      (clampedMyopicRate_spec (hU r) (hX0 r) (W.routePrice p r)).1.1
    have hload_le : g p l ≤ ∑ r : R, X r := by
      calc g p l
          ≤ ∑ r ∈ Finset.univ.filter (fun r => l ∈ W.route r), X r :=
            Finset.sum_le_sum fun r _ =>
              (clampedMyopicRate_spec (hU r) (hX0 r) (W.routePrice p r)).1.2
        _ ≤ ∑ r : R, X r :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun r _ _ => hX0 r
    have hsvc_nn : 0 ≤ W.scheduledCapacity f l := W.scheduledCapacity_nonneg hcap hf l
    have hsvc_le : W.scheduledCapacity f l ≤ ∑ l' : L, W.capacity l' :=
      (W.scheduledCapacity_le_capacity hcap hf l).trans
        (Finset.single_le_sum (fun l' _ => hcap l') (Finset.mem_univ l))
    have hsum_r_nn : 0 ≤ ∑ r : R, X r := Finset.sum_nonneg fun r _ => hX0 r
    have hsum_l_nn : 0 ≤ ∑ l' : L, W.capacity l' := Finset.sum_nonneg fun l' _ => hcap l'
    dsimp only [B]
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨f, p, hp0_eq, hp_nn, hf_prop, hp_traj, diag, hdiag_mono, hp_unif⟩ :=
    exists_projDrift_trajectory_of_compactSelection isCompact_isScheduleDist convex_isScheduleDist
      hB0 hg_cont (fun p _ => W.maxWeightCornerDist_isScheduleDist p)
      (fun p hp _ hf' => W.maxWeightCornerDist_opt hcap hp hf') hB hp₀
  let x : ℝ → R → ℝ := fun t r => clampedMyopicRate (W.utility r) (X r) (W.routePrice (p t) r)
  have hp_traj' : ∀ l, ∀ t ∈ Ici (0 : ℝ),
      IntervalIntegrable
        (fun s => projDrift (W.linkLoad (x s) l - W.scheduledCapacity (f s) l) (p s l))
        volume 0 t ∧
      p t l = p 0 l +
        ∫ s in (0 : ℝ)..t,
          projDrift (W.linkLoad (x s) l - W.scheduledCapacity (f s) l) (p s l) := fun l t ht => by
    simpa only [hp0_eq, Pi.zero_apply, zero_add, scheduledCapacityLinearMap_apply, g, x] using
      hp_traj l t ht
  have hx0 : ∀ t ∈ Ici (0 : ℝ), ∀ r, 0 ≤ x t r := fun t _ r =>
    (clampedMyopicRate_spec (hU r) (hX0 r) (W.routePrice (p t) r)).1.1
  have hq_ge : ∀ t ∈ Ici (0 : ℝ), ∀ r, derivWithin (W.utility r) (Ici 0) (X r) ≤
      W.routePrice (p t) r := by
    intro t ht r
    have hq0 : derivWithin (W.utility r) (Ici 0) (X r) ≤ W.routePrice (p 0) r := by
      rw [hp0_eq]
      exact ((hU r).derivWithin_antitoneOn (hx₀0 r) (hX0 r) (le_max_left _ _)).trans (hx₀_le r)
    refine W.toNetworkUtilityModel.routePrice_ge_of_barrier hp_traj'
      (fun s hs l => W.scheduledCapacity_le_capacity hcap (hf_prop s hs).1 l) hx0 hq0 ?_ t ht
    intro s _ hlt l hl
    have hx_eq : x s r = X r := clampedMyopicRate_eq_cap_of_lt (hU r) (hX0 r) hlt
    have hcap_le : W.capacity l ≤ ∑ l' ∈ W.route r, W.capacity l' :=
      Finset.single_le_sum (fun l' _ => hcap l') hl
    rw [hx_eq]
    exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  exact ⟨x, f, p, hp0_eq, ⟨hp_nn, hp_traj'⟩,
    fun t ht => (hf_prop t ht).1, fun t ht f' hf' => (hf_prop t ht).2 f' hf', hx0,
    fun t ht r => (clampedMyopicRate_myopic_of_ge (hU r) (hX0 r) (hq_ge t ht r)).1,
    fun t ht r => (clampedMyopicRate_myopic_of_ge (hU r) (hX0 r) (hq_ge t ht r)).2,
    diag, hdiag_mono, hp_unif⟩

/-- **Unconditional global convergence of wireless Max-Weight dual congestion control**
([OzdaglarSrikant2007], §22.1, Eqs. (22.15), (22.21), p. 578): combines wireless Carathéodory
trajectory existence (as the single-schedule Euler/Filippov limit) with Lyapunov convergence. -/
theorem exists_isWirelessDualTrajectory_tendsto_of_myopic [Fintype R] [Fintype L] [Fintype S]
    [DecidableEq L] [Nonempty S]
    (hcap : ∀ l, 0 ≤ W.capacity l)
    (hU : ∀ r, IsAdmissibleUtility (W.utility r))
    (hstrict : ∀ r, StrictConcaveOn ℝ (Ici 0) (W.utility r))
    {xStar : R → ℝ} {fStar : S → ℝ} {pStar : L → ℝ} (hkkt : W.IsWirelessKKT xStar fStar pStar)
    {p₀ : L → ℝ} (hp₀ : ∀ l, 0 ≤ p₀ l)
    {x₀ : R → ℝ} (hx₀0 : ∀ r, 0 ≤ x₀ r)
    (hx₀_le : ∀ r, derivWithin (W.utility r) (Ici 0) (x₀ r) ≤ W.routePrice p₀ r) :
    ∃ x f p, p 0 = p₀ ∧ W.IsWirelessDualTrajectory x f p ∧
      (∀ t ∈ Ici (0 : ℝ), IsScheduleDist (f t)) ∧
      (∀ t ∈ Ici (0 : ℝ), ∀ f', IsScheduleDist f' →
        ∑ l, p t l * W.scheduledCapacity f' l ≤ ∑ l, p t l * W.scheduledCapacity (f t) l) ∧
      Tendsto x atTop (𝓝 xStar) ∧
      (∀ r, 0 < xStar r →
        Tendsto (fun t => W.routePrice (p t) r) atTop (𝓝 (W.routePrice pStar r))) ∧
      ((∀ r, 0 < xStar r) → Function.Injective W.routePrice → Tendsto p atTop (𝓝 pStar)) := by
  classical
  obtain ⟨x, f, p, hp0_eq, htraj, hf_dist, hf_max, hx0, hctrl_le, hctrl_eq, _⟩ :=
    W.exists_isWirelessDualTrajectory_of_myopic hcap hU hstrict hp₀ hx₀0 hx₀_le
  obtain ⟨hxlim, hqlim, hplim⟩ :=
    htraj.tendsto_of_myopic hcap hU hstrict hkkt hf_dist hf_max hx0 hctrl_le hctrl_eq
  exact ⟨x, f, p, hp0_eq, htraj, hf_dist, hf_max, hxlim, hqlim, hplim⟩

/-- Continuous-time Cesàro time-average schedule distribution `(1 / T) ∫_0^T f t s dt`
([OzdaglarSrikant2007], §22.1, p. 578). -/
@[expose] noncomputable def cesaroSchedule (f : ℝ → S → ℝ) (T : ℝ) (s : S) : ℝ :=
  (1 / T) * ∫ t in (0 : ℝ)..T, f t s

theorem cesaroSchedule_isScheduleDist [Fintype S] {f : ℝ → S → ℝ} {T : ℝ} (hT : 0 < T)
    (hf_dist : ∀ t ∈ Icc (0 : ℝ) T, IsScheduleDist (f t))
    (hf_int : ∀ s, IntervalIntegrable (fun t => f t s) volume 0 T) :
    IsScheduleDist (cesaroSchedule f T) := by
  refine ⟨fun s => ?_, ?_⟩
  · refine mul_nonneg (div_nonneg zero_le_one hT.le) ?_
    exact intervalIntegral.integral_nonneg hT.le fun t ht => (hf_dist t ht).1 s
  · simp only [cesaroSchedule, ← Finset.mul_sum]
    rw [← intervalIntegral.integral_finsetSum fun s _ => hf_int s]
    have hsum_int : IntervalIntegrable (fun t => ∑ s, f t s) volume 0 T := by
      have hfun : (fun t => ∑ s, f t s) = ∑ s : S, fun t => f t s := by
        ext t; simp only [Finset.sum_apply]
      rw [hfun]
      exact IntervalIntegrable.sum Finset.univ fun s _ => hf_int s
    have hle : ∫ t in (0 : ℝ)..T, ∑ s, f t s ≤ ∫ _t in (0 : ℝ)..T, (1 : ℝ) :=
      intervalIntegral.integral_mono_on hT.le hsum_int intervalIntegrable_const
        fun t ht => (hf_dist t ht).2
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (div_nonneg zero_le_one hT.le)
    have hinv : (1 / T) * T = 1 := by field_simp [hT.ne']
    linarith

/-- Continuous-time Cesàro average of a function tending to `c` tends to `c`. -/
private theorem tendsto_cesaro_integral {φ : ℝ → ℝ} {c : ℝ}
    (hlim : Tendsto φ atTop (𝓝 c))
    (hint : ∀ T ∈ Ici (0 : ℝ), IntervalIntegrable φ volume 0 T) :
    Tendsto (fun T => (1 / T) * ∫ t in (0 : ℝ)..T, φ t) atTop (𝓝 c) := by
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε
  obtain ⟨M, hM⟩ := hlim (ε / 2) (half_pos hε)
  let M₀ : ℝ := max M 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right M 0
  have hM_le : M ≤ M₀ := le_max_left M 0
  let C : ℝ := |∫ t in (0 : ℝ)..M₀, (φ t - c)|
  have hC0 : 0 ≤ C := abs_nonneg _
  refine ⟨max (M₀ + 1) (2 * C / ε + 1), fun T hT => ?_⟩
  have hT_gt : M₀ < T := lt_of_lt_of_le (by linarith) (le_trans (le_max_left _ _) hT)
  have hT_pos : 0 < T := lt_of_le_of_lt hM₀_nn hT_gt
  have hsub_int_0T : IntervalIntegrable (fun t => φ t - c) volume 0 T :=
    (hint T hT_pos.le).sub intervalIntegrable_const
  have hsub_int_0M : IntervalIntegrable (fun t => φ t - c) volume 0 M₀ :=
    (hint M₀ hM₀_nn).sub intervalIntegrable_const
  have hsub_int_MT : IntervalIntegrable (fun t => φ t - c) volume M₀ T :=
    hsub_int_0M.symm.trans hsub_int_0T
  have hsplit : (1 / T) * (∫ t in (0 : ℝ)..T, φ t) - c =
      (1 / T) * ((∫ t in (0 : ℝ)..M₀, (φ t - c)) + ∫ t in M₀..T, (φ t - c)) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hsub_int_0M hsub_int_MT,
      intervalIntegral.integral_sub (hint T hT_pos.le) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [hT_pos.ne']
  have htail : |∫ t in M₀..T, (φ t - c)| ≤ (ε / 2) * (T - M₀) := by
    rw [← Real.norm_eq_abs]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2)
      (a := M₀) (b := T) (f := fun t => φ t - c) fun t ht => by
        rw [uIoc_of_le hT_gt.le] at ht
        have hmt : M ≤ t := hM_le.trans ht.1.le
        have hlt := hM t hmt
        rw [Real.dist_eq] at hlt
        simpa only [Real.norm_eq_abs] using hlt.le
    rwa [abs_of_nonneg (sub_nonneg.mpr hT_gt.le)] at h1
  rw [Real.dist_eq, hsplit, abs_mul, abs_of_pos (one_div_pos.mpr hT_pos)]
  have htri : |(∫ t in (0 : ℝ)..M₀, (φ t - c)) + ∫ t in M₀..T, (φ t - c)| ≤
      C + (ε / 2) * (T - M₀) :=
    (abs_add_le _ _).trans (add_le_add le_rfl htail)
  have hC_small : (1 / T) * C < ε / 2 := by
    have h1 : 2 * C / ε < T := lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) hT)
    have h2 : 2 * C < T * ε := (div_lt_iff₀ hε).mp h1
    rw [one_div, inv_mul_eq_div, div_lt_iff₀ hT_pos]
    linarith
  have htail_small : (1 / T) * ((ε / 2) * (T - M₀)) ≤ ε / 2 := by
    rw [one_div, inv_mul_eq_div, div_le_iff₀ hT_pos]
    nlinarith [hM₀_nn, hε]
  have hmul := mul_le_mul_of_nonneg_left htri (one_div_pos.mpr hT_pos).le
  rw [mul_add] at hmul
  linarith

/-- **Long-run Cesàro schedule time-fraction optimality** ([OzdaglarSrikant2007], §22.1, p. 578):
along any wireless dual trajectory `(x, f, p)` with `x(t) → x*`, uniformly bounded prices `p`,
and optimal welfare pair `(x*, f*)`, every cluster point `fLim` of the Cesàro time-average schedule
`cesaroSchedule f T` along any `T_n → ∞` is feasible with `x*` and therefore attains joint wireless
social optimality `W.IsWirelessOptimum x* fLim` (and such a cluster point always exists). -/
theorem IsWirelessDualTrajectory.isWirelessOptimum_of_cesaro_cluster [Fintype R] [Fintype S]
    [DecidableEq L] {W : WirelessNetworkModel R L S}
    {x : ℝ → R → ℝ} {f : ℝ → S → ℝ} {p : ℝ → L → ℝ}
    (htraj : W.IsWirelessDualTrajectory x f p)
    (hf_dist : ∀ t ∈ Ici (0 : ℝ), IsScheduleDist (f t))
    (hf_int : ∀ s, ∀ T ∈ Ici (0 : ℝ), IntervalIntegrable (fun t => f t s) volume 0 T)
    (hx_int : ∀ r, ∀ T ∈ Ici (0 : ℝ), IntervalIntegrable (fun t => x t r) volume 0 T)
    {xStar : R → ℝ} {fStar : S → ℝ}
    (hopt : W.IsWirelessOptimum xStar fStar)
    (hxlim : Tendsto x atTop (𝓝 xStar))
    {P : ℝ} (hp_bdd : ∀ t ∈ Ici (0 : ℝ), ∀ l, p t l ≤ P) :
    (∀ (Tn : ℕ → ℝ) (fLim : S → ℝ), Tendsto Tn atTop atTop →
      Tendsto (fun n => cesaroSchedule f (Tn n)) atTop (𝓝 fLim) →
      W.IsWirelessOptimum xStar fLim) ∧
    ∃ (Tn : ℕ → ℝ) (fLim : S → ℝ), Tendsto Tn atTop atTop ∧
      Tendsto (fun n => cesaroSchedule f (Tn n)) atTop (𝓝 fLim) ∧
      W.IsWirelessOptimum xStar fLim := by
  have hcluster : ∀ (Tn : ℕ → ℝ) (fLim : S → ℝ), Tendsto Tn atTop atTop →
      Tendsto (fun n => cesaroSchedule f (Tn n)) atTop (𝓝 fLim) →
      W.IsWirelessOptimum xStar fLim := by
    intro Tn fLim hTn hflim
    have hTn_pos : ∀ᶠ n in atTop, 0 < Tn n := hTn.eventually (Ioi_mem_atTop 0)
    have hfLim_dist : IsScheduleDist fLim := by
      have hmem : ∀ᶠ n in atTop, cesaroSchedule f (Tn n) ∈ {q : S → ℝ | IsScheduleDist q} :=
        hTn_pos.mono fun n hn =>
          cesaroSchedule_isScheduleDist hn (fun t ht => hf_dist t ht.1)
            fun s => hf_int s (Tn n) hn.le
      exact isCompact_isScheduleDist.isClosed.mem_of_tendsto hflim hmem
    have hcap_le : ∀ l, W.linkLoad xStar l ≤ W.scheduledCapacity fLim l := by
      intro l
      have hload_lim : Tendsto (fun t => W.linkLoad (x t) l) atTop (𝓝 (W.linkLoad xStar l)) :=
        tendsto_finsetSum _ fun r _ => (tendsto_pi_nhds.mp hxlim r)
      have hload_int : ∀ T ∈ Ici (0 : ℝ), IntervalIntegrable (fun t => W.linkLoad (x t) l)
          volume 0 T := fun T hT => by
        have hfun : (fun t => W.linkLoad (x t) l) =
            ∑ r ∈ Finset.univ.filter (fun r => l ∈ W.route r), fun t => x t r := by
          ext t; simp [NetworkUtilityModel.linkLoad]
        rw [hfun]
        exact IntervalIntegrable.sum _ fun r _ => hx_int r T hT
      have hces_load : Tendsto (fun n => (1 / Tn n) * ∫ t in (0 : ℝ)..(Tn n), W.linkLoad (x t) l)
          atTop (𝓝 (W.linkLoad xStar l)) :=
        (tendsto_cesaro_integral hload_lim hload_int).comp hTn
      have hces_svc : Tendsto (fun n => W.scheduledCapacity (cesaroSchedule f (Tn n)) l)
          atTop (𝓝 (W.scheduledCapacity fLim l)) :=
        tendsto_finsetSum _ fun s _ =>
          ((tendsto_pi_nhds.mp hflim s).mul tendsto_const_nhds)
      have hbound_zero : Tendsto (fun n => P / Tn n) atTop (𝓝 0) := by
        simpa only [div_eq_mul_inv, Function.comp_def, mul_zero] using
          (tendsto_const_nhds (x := P)).mul (tendsto_inv_atTop_zero.comp hTn)
      have hineq : ∀ᶠ n in atTop,
          (1 / Tn n) * (∫ t in (0 : ℝ)..(Tn n), W.linkLoad (x t) l) -
            W.scheduledCapacity (cesaroSchedule f (Tn n)) l ≤ P / Tn n := by
        filter_upwards [hTn_pos] with n hn
        have hsvc_int : IntervalIntegrable (fun t => W.scheduledCapacity (f t) l)
            volume 0 (Tn n) := by
          have hfun : (fun t => W.scheduledCapacity (f t) l) =
              ∑ s ∈ Finset.univ.filter (fun s => l ∈ W.schedule s),
                fun t => f t s * W.capacity l := by
            ext t; simp [scheduledCapacity]
          rw [hfun]
          exact IntervalIntegrable.sum _ fun s _ => (hf_int s (Tn n) hn.le).mul_const _
        have hdiff_le : ∫ t in (0 : ℝ)..(Tn n), (W.linkLoad (x t) l - W.scheduledCapacity (f t) l) ≤
            p (Tn n) l - p 0 l := by
          have h1 := (htraj.2 l (Tn n) hn.le).2
          have h2 : ∫ t in (0 : ℝ)..(Tn n), (W.linkLoad (x t) l - W.scheduledCapacity (f t) l) ≤
              ∫ t in (0 : ℝ)..(Tn n),
                projDrift (W.linkLoad (x t) l - W.scheduledCapacity (f t) l) (p t l) :=
            intervalIntegral.integral_mono_on hn.le ((hload_int (Tn n) hn.le).sub hsvc_int)
              (htraj.2 l (Tn n) hn.le).1 fun _ _ => le_projDrift _ _
          linarith
        have hsvc_eq : (1 / Tn n) * ∫ t in (0 : ℝ)..(Tn n), W.scheduledCapacity (f t) l =
            W.scheduledCapacity (cesaroSchedule f (Tn n)) l := by
          simp only [scheduledCapacity, cesaroSchedule]
          rw [intervalIntegral.integral_finsetSum fun s _ => (hf_int s (Tn n) hn.le).mul_const _,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [intervalIntegral.integral_mul_const]
          ring
        rw [intervalIntegral.integral_sub (hload_int (Tn n) hn.le) hsvc_int] at hdiff_le
        have hmul := mul_le_mul_of_nonneg_left hdiff_le (div_nonneg zero_le_one hn.le)
        rw [mul_sub, hsvc_eq] at hmul
        have hp_le : (1 / Tn n) * (p (Tn n) l - p 0 l) ≤ P / Tn n := by
          have hp0_nn : 0 ≤ p 0 l := htraj.1 0 le_rfl l
          have hpT_le : p (Tn n) l ≤ P := hp_bdd (Tn n) hn.le l
          have h1 : p (Tn n) l - p 0 l ≤ P := by linarith
          have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg zero_le_one hn.le)
          simpa only [one_div, inv_mul_eq_div] using h2
        linarith
      have hlim_sub := le_of_tendsto_of_tendsto (hces_load.sub hces_svc) hbound_zero hineq
      linarith
    exact ⟨⟨hopt.1.1, hfLim_dist, hcap_le⟩, hopt.2⟩
  refine ⟨hcluster, ?_⟩
  let seqT : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hmem : ∀ n : ℕ, cesaroSchedule f (seqT n) ∈ {q : S → ℝ | IsScheduleDist q} := fun n =>
    cesaroSchedule_isScheduleDist (by dsimp only [seqT]; positivity)
      (fun t ht => hf_dist t ht.1)
      fun s => hf_int s (seqT n) (Set.mem_Ici.mpr (by dsimp only [seqT]; positivity))
  obtain ⟨fLim, _, ψ, hψ_mono, hψ_lim⟩ := isCompact_isScheduleDist.tendsto_subseq hmem
  have hTn_top : Tendsto (fun n => seqT (ψ n)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).comp hψ_mono.tendsto_atTop
  exact ⟨fun n => seqT (ψ n), fLim, hTn_top, hψ_lim, hcluster _ fLim hTn_top hψ_lim⟩

/-! ### Part 2: Discrete-time single-schedule `γ`-approximate & exact Max-Weight dual control -/

/-- A deterministic single-schedule selector `sched : (L → ℝ) → S` is **`γ`-approximate** if at
every nonnegative link-price vector `p` it achieves at least a `γ`-fraction of every schedule's
weighted price ([OzdaglarSrikant2007], §22.1, p. 578). -/
@[expose] def IsGammaApproxScheduler (γ : ℝ) (sched : (L → ℝ) → S) : Prop :=
  ∀ p : L → ℝ, (∀ l, 0 ≤ p l) → ∀ s : S, γ * W.scheduleWeight p s ≤ W.scheduleWeight p (sched p)

theorem maxWeightSchedule_isGammaApprox [Fintype S] [Nonempty S] :
    W.IsGammaApproxScheduler 1 W.maxWeightSchedule := fun p _ s => by
  rw [one_mul]
  exact W.scheduleWeight_le_maxWeightSchedule p s

theorem IsGammaApproxScheduler.le_scheduledCapacity_single [Fintype L] [Fintype S]
    [DecidableEq L] [DecidableEq S] {W : WirelessNetworkModel R L S} {γ : ℝ}
    {sched : (L → ℝ) → S} (hsched : W.IsGammaApproxScheduler γ sched)
    (hcap : ∀ l, 0 ≤ W.capacity l) {p : L → ℝ} (hp : ∀ l, 0 ≤ p l)
    {f : S → ℝ} (hf : IsScheduleDist f) :
    γ * ∑ l, p l * W.scheduledCapacity f l ≤
      ∑ l, p l * W.scheduledCapacity (Pi.single (sched p) 1) l := by
  have h1 : ∑ l, p l * W.scheduledCapacity f l = ∑ s, f s * W.scheduleWeight p s :=
    W.sum_price_mul_scheduledCapacity_eq p f
  have h2 : ∑ l, p l * W.scheduledCapacity (Pi.single (sched p) 1) l =
      W.scheduleWeight p (sched p) := by
    rw [W.sum_price_mul_scheduledCapacity_eq]
    simp [Pi.single_apply]
  rw [h1, h2, Finset.mul_sum]
  have hweight_nn : 0 ≤ W.scheduleWeight p (sched p) :=
    Finset.sum_nonneg fun l _ => mul_nonneg (hp l) (hcap l)
  calc ∑ s, γ * (f s * W.scheduleWeight p s)
      = ∑ s, f s * (γ * W.scheduleWeight p s) := Finset.sum_congr rfl fun s _ => by ring
    _ ≤ ∑ s, f s * W.scheduleWeight p (sched p) :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hsched p hp s) (hf.1 s)
    _ = (∑ s, f s) * W.scheduleWeight p (sched p) := (Finset.sum_mul ..).symm
    _ ≤ 1 * W.scheduleWeight p (sched p) := mul_le_mul_of_nonneg_right hf.2 hweight_nn
    _ = W.scheduleWeight p (sched p) := one_mul _

/-- One discrete-time slot of single-schedule wireless dual congestion control with step size `α`:
each link updates its queue/price by `max 0 (p_l + α (y_l(x(p)) - 1_{l ∈ M_{sched(p)}} c_l))`. -/
@[expose] noncomputable def wirelessDualStep [Fintype R] [DecidableEq L]
    (sched : (L → ℝ) → S) (rate : (L → ℝ) → R → ℝ) (α : ℝ) (p : L → ℝ) (l : L) : ℝ :=
  max 0 (p l + α * (W.linkLoad (rate p) l - if l ∈ W.schedule (sched p) then W.capacity l else 0))

/-- Discrete-time iterate `p_k` of single-schedule wireless dual congestion control starting from
`p₀`. -/
@[expose] noncomputable def wirelessDualIter [Fintype R] [DecidableEq L]
    (sched : (L → ℝ) → S) (rate : (L → ℝ) → R → ℝ) (α : ℝ) (p₀ : L → ℝ) : ℕ → L → ℝ
  | 0 => p₀
  | k + 1 => W.wirelessDualStep sched rate α (wirelessDualIter sched rate α p₀ k)

/-- Empirical time-average rate vector `(1 / K) ∑_{k < K} x k r` over `K` discrete slots. -/
@[expose] noncomputable def empiricalAvgRate (x : ℕ → R → ℝ) (K : ℕ) (r : R) : ℝ :=
  (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, x k r

/-- Empirical schedule time-fraction distribution `(1 / K) |{k < K | s k = s₀}|` over `K` slots. -/
@[expose] noncomputable def empiricalScheduleDist [DecidableEq S]
    (s : ℕ → S) (K : ℕ) (s₀ : S) : ℝ :=
  (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, if s k = s₀ then (1 : ℝ) else 0

theorem wirelessDualIter_nonneg [Fintype R] [DecidableEq L]
    (sched : (L → ℝ) → S) (rate : (L → ℝ) → R → ℝ) (α : ℝ)
    {p₀ : L → ℝ} (hp₀ : ∀ l, 0 ≤ p₀ l) :
    ∀ k l, 0 ≤ W.wirelessDualIter sched rate α p₀ k l
  | 0, l => hp₀ l
  | _ + 1, _ => le_max_left 0 _

theorem empiricalScheduleDist_isScheduleDist [Fintype S] [DecidableEq S]
    (s : ℕ → S) {K : ℕ} (hK : 0 < K) :
    IsScheduleDist (empiricalScheduleDist s K) := by
  have hKr : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  refine ⟨fun s₀ => mul_nonneg (div_nonneg zero_le_one hKr.le)
    (Finset.sum_nonneg fun k _ => by split_ifs <;> norm_num), ?_⟩
  simp only [empiricalScheduleDist, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ k ∈ Finset.range K, ∑ s₀ : S, (if s k = s₀ then (1 : ℝ) else 0) = 1 :=
    fun k _ => by simp
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    one_div, inv_mul_cancel₀ hKr.ne']

/-- Quadratic projection nonexpansiveness on `[0, ∞)`: for `0 ≤ q`,
`(max 0 (p + δ) - q)^2 ≤ (p - q)^2 + 2 (p - q) δ + δ^2`. -/
private theorem sq_max_zero_sub_le {p q δ : ℝ} (hq : 0 ≤ q) :
    (max 0 (p + δ) - q) ^ 2 ≤ (p - q) ^ 2 + 2 * (p - q) * δ + δ ^ 2 := by
  have h1 : (max 0 (p + δ) - q) ^ 2 ≤ (p + δ - q) ^ 2 := by
    rcases le_or_gt 0 (p + δ) with hnn | hneg
    · rw [max_eq_right hnn]
    · rw [max_eq_left hneg.le, zero_sub, neg_sq]
      nlinarith
  linarith [show (p + δ - q) ^ 2 = (p - q) ^ 2 + 2 * (p - q) * δ + δ ^ 2 by ring]

/-- Uniform squared-drift bound for any bounded rate vector `x ∈ [0, X]` and pure schedule `s`. -/
private theorem sum_wirelessDualDrift_sq_le [Fintype R] [Fintype L] [DecidableEq L]
    (hcap : ∀ l, 0 ≤ W.capacity l) {x X : R → ℝ} (hx : ∀ r, x r ∈ Icc (0 : ℝ) (X r)) (s : S) :
    ∑ l, (W.linkLoad x l - if l ∈ W.schedule s then W.capacity l else 0) ^ 2 ≤
      (Fintype.card L : ℝ) * ((∑ r : R, X r) + ∑ l : L, W.capacity l) ^ 2 := by
  have hX0 : ∀ r, 0 ≤ X r := fun r => (hx r).1.trans (hx r).2
  set B : ℝ := (∑ r : R, X r) + ∑ l : L, W.capacity l
  calc ∑ l, (W.linkLoad x l - if l ∈ W.schedule s then W.capacity l else 0) ^ 2
      ≤ ∑ _l : L, B ^ 2 := by
        refine Finset.sum_le_sum fun l _ => ?_
        have hload_nn : 0 ≤ W.linkLoad x l := Finset.sum_nonneg fun r _ => (hx r).1
        have hload_le : W.linkLoad x l ≤ ∑ r : R, X r :=
          (Finset.sum_le_sum fun r _ => (hx r).2).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun r _ _ => hX0 r)
        have hsvc_nn : 0 ≤ if l ∈ W.schedule s then W.capacity l else 0 := by
          split_ifs <;> [exact hcap l; exact le_rfl]
        have hsvc_le : (if l ∈ W.schedule s then W.capacity l else 0) ≤
            ∑ l' : L, W.capacity l' :=
          (by split_ifs <;> [exact le_rfl; exact hcap l] : _ ≤ W.capacity l).trans
            (Finset.single_le_sum (fun l' _ => hcap l') (Finset.mem_univ l))
        have hsum_r_nn : 0 ≤ ∑ r : R, X r := Finset.sum_nonneg fun r _ => hX0 r
        have hsum_l_nn : 0 ≤ ∑ l' : L, W.capacity l' := Finset.sum_nonneg fun l' _ => hcap l'
        have habs : |W.linkLoad x l - if l ∈ W.schedule s then W.capacity l else 0| ≤ B := by
          dsimp only [B]; rw [abs_le]; exact ⟨by linarith, by linarith⟩
        exact sq_le_sq' (abs_le.mp habs).1 (abs_le.mp habs).2
    _ = (Fintype.card L : ℝ) * B ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Discrete-time single-schedule `γ`-approximate Max-Weight drift-plus-penalty welfare bound**
([OzdaglarSrikant2007], §22.1, p. 578): running `W.wirelessDualIter` with any `γ`-approximate
single-schedule selector (`0 < γ ≤ 1`), step size `α > 0`, and capped myopic rate controller
`clampedMyopicRate (W.utility r) (X r)` achieves time-average welfare within
`(∑ l, p₀ l ^ 2) / (2 α K) + α |L| B^2 / 2` of every `γ`-scaled feasible pair `(xStar, fStar)`
with `xStar r ≤ X r`. -/
theorem wirelessDualIter_welfare_sub_le [Fintype R] [Fintype L] [Fintype S]
    [DecidableEq L]
    (hcap : ∀ l, 0 ≤ W.capacity l) (hU : ∀ r, IsAdmissibleUtility (W.utility r))
    {γ α : ℝ} (hα : 0 < α)
    {sched : (L → ℝ) → S} (hsched : W.IsGammaApproxScheduler γ sched)
    {X : R → ℝ} (hX0 : ∀ r, 0 ≤ X r)
    {p₀ : L → ℝ} (hp₀ : ∀ l, 0 ≤ p₀ l)
    {xStar : R → ℝ} {fStar : S → ℝ}
    (hxStar : ∀ r, xStar r ∈ Icc (0 : ℝ) (X r))
    (hfStar : IsScheduleDist fStar)
    (hfeas : ∀ l, W.linkLoad xStar l ≤ γ * W.scheduledCapacity fStar l)
    {K : ℕ} (hK : 0 < K) :
    let rate : (L → ℝ) → R → ℝ := fun p r =>
      clampedMyopicRate (W.utility r) (X r) (W.routePrice p r)
    let p : ℕ → L → ℝ := W.wirelessDualIter sched rate α p₀
    let B : ℝ := (∑ r : R, X r) + ∑ l : L, W.capacity l
    W.welfare xStar - W.welfare (empiricalAvgRate (fun k => rate (p k)) K) ≤
      (∑ l, p₀ l ^ 2) / (2 * α * (K : ℝ)) + α * ((Fintype.card L : ℝ) * B ^ 2) / 2 := by
  classical
  intro rate p B
  have hKr : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hp_nn : ∀ k l, 0 ≤ p k l := W.wirelessDualIter_nonneg sched rate α hp₀
  have hrate_mem : ∀ k r, rate (p k) r ∈ Icc (0 : ℝ) (X r) := fun k r =>
    (clampedMyopicRate_spec (hU r) (hX0 r) (W.routePrice (p k) r)).1
  have hdrift_sq : ∀ k, ∑ l, (W.linkLoad (rate (p k)) l -
      if l ∈ W.schedule (sched (p k)) then W.capacity l else 0) ^ 2 ≤
      (Fintype.card L : ℝ) * B ^ 2 := fun k =>
    W.sum_wirelessDualDrift_sq_le hcap (hrate_mem k) (sched (p k))
  -- One-slot drift-plus-penalty inequality:
  have hslot : ∀ k, α * (W.welfare xStar - W.welfare (rate (p k))) ≤
      (1 / 2) * (∑ l, p k l ^ 2) - (1 / 2) * (∑ l, p (k + 1) l ^ 2) +
      α ^ 2 * ((Fintype.card L : ℝ) * B ^ 2) / 2 := by
    intro k
    have hw_sub : W.welfare xStar - W.welfare (rate (p k)) ≤
        ∑ l, p k l * (W.linkLoad xStar l - W.linkLoad (rate (p k)) l) := by
      have h1 : W.welfare xStar - W.welfare (rate (p k)) =
          ∑ r, (W.utility r (xStar r) - W.utility r (rate (p k) r)) := by
        simp only [NetworkUtilityModel.welfare, Finset.sum_sub_distrib]
      rw [h1]
      calc ∑ r, (W.utility r (xStar r) - W.utility r (rate (p k) r))
          ≤ ∑ r, W.routePrice (p k) r * (xStar r - rate (p k) r) :=
            Finset.sum_le_sum fun r _ =>
              utility_sub_clampedMyopicRate_le (hU r) (hX0 r) (hxStar r)
        _ = ∑ l, p k l * (W.linkLoad xStar l - W.linkLoad (rate (p k)) l) := by
            simpa only [W.toNetworkUtilityModel.linkLoad_sub] using
              W.toNetworkUtilityModel.sum_routePrice_mul_eq_sum_price_mul_linkLoad
                (p k) (fun r => xStar r - rate (p k) r)
    have hsched_cmp : ∑ l, p k l * W.linkLoad xStar l ≤
        ∑ l, p k l * (if l ∈ W.schedule (sched (p k)) then W.capacity l else 0) := by
      have h1 : ∑ l, p k l * W.linkLoad xStar l ≤
          γ * ∑ l, p k l * W.scheduledCapacity fStar l := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun l _ => ?_
        have := mul_le_mul_of_nonneg_left (hfeas l) (hp_nn k l)
        linarith
      have h2 := hsched.le_scheduledCapacity_single hcap (hp_nn k) hfStar
      have h3 : ∑ l, p k l * W.scheduledCapacity (Pi.single (sched (p k)) 1) l =
          ∑ l, p k l * (if l ∈ W.schedule (sched (p k)) then W.capacity l else 0) :=
        Finset.sum_congr rfl fun l _ => by rw [W.scheduledCapacity_single]
      linarith
    have hpot : ∑ l, p (k + 1) l ^ 2 ≤ (∑ l, p k l ^ 2) +
        2 * α * (∑ l, p k l * (W.linkLoad (rate (p k)) l -
          if l ∈ W.schedule (sched (p k)) then W.capacity l else 0)) +
        α ^ 2 * ((Fintype.card L : ℝ) * B ^ 2) := by
      have hsum_step : ∑ l, p (k + 1) l ^ 2 ≤
          ∑ l, (p k l ^ 2 + 2 * p k l * (α * (W.linkLoad (rate (p k)) l -
            if l ∈ W.schedule (sched (p k)) then W.capacity l else 0)) +
            (α * (W.linkLoad (rate (p k)) l -
              if l ∈ W.schedule (sched (p k)) then W.capacity l else 0)) ^ 2) :=
        Finset.sum_le_sum fun l _ => by
          simpa only [p, wirelessDualIter, wirelessDualStep, sub_zero] using
            sq_max_zero_sub_le (p := p k l) (q := (0 : ℝ))
              (δ := α * (W.linkLoad (rate (p k)) l -
                if l ∈ W.schedule (sched (p k)) then W.capacity l else 0)) le_rfl
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_step
      have ht1 : ∑ l, 2 * p k l * (α * (W.linkLoad (rate (p k)) l -
            if l ∈ W.schedule (sched (p k)) then W.capacity l else 0)) =
          2 * α * ∑ l, p k l * (W.linkLoad (rate (p k)) l -
            if l ∈ W.schedule (sched (p k)) then W.capacity l else 0) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
      have ht2 : ∑ l, (α * (W.linkLoad (rate (p k)) l -
            if l ∈ W.schedule (sched (p k)) then W.capacity l else 0)) ^ 2 =
          α ^ 2 * ∑ l, (W.linkLoad (rate (p k)) l -
            if l ∈ W.schedule (sched (p k)) then W.capacity l else 0) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
      rw [ht1, ht2] at hsum_step
      have hsq_b := mul_le_mul_of_nonneg_left (hdrift_sq k) (sq_nonneg α)
      linarith
    have hcombine : ∑ l, p k l * (W.linkLoad xStar l - W.linkLoad (rate (p k)) l) ≤
        -(∑ l, p k l * (W.linkLoad (rate (p k)) l -
          if l ∈ W.schedule (sched (p k)) then W.capacity l else 0)) := by
      have h1 : ∑ l, p k l * (W.linkLoad xStar l - W.linkLoad (rate (p k)) l) =
          (∑ l, p k l * W.linkLoad xStar l) - ∑ l, p k l * W.linkLoad (rate (p k)) l := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun l _ => by ring
      have h2 : ∑ l, p k l * (W.linkLoad (rate (p k)) l -
            if l ∈ W.schedule (sched (p k)) then W.capacity l else 0) =
          (∑ l, p k l * W.linkLoad (rate (p k)) l) -
            ∑ l, p k l * (if l ∈ W.schedule (sched (p k)) then W.capacity l else 0) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun l _ => by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left (hw_sub.trans hcombine) hα.le
    linarith
  -- Sum over `k = 0, ..., K - 1` and apply Jensen's inequality for concave `W.utility r`.
  have hsum_slot := Finset.sum_le_sum fun k (_ : k ∈ Finset.range K) => hslot k
  have htele : ∑ k ∈ Finset.range K,
      ((1 / 2 : ℝ) * (∑ l, p k l ^ 2) - (1 / 2) * (∑ l, p (k + 1) l ^ 2)) =
      (1 / 2) * (∑ l, p₀ l ^ 2) - (1 / 2) * (∑ l, p K l ^ 2) := by
    have h1 := Finset.sum_range_sub' (fun k => (1 / 2 : ℝ) * ∑ l, p k l ^ 2) K
    exact h1
  rw [← Finset.mul_sum, Finset.sum_add_distrib, htele, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hsum_slot
  have hpK_nn : 0 ≤ ∑ l, p K l ^ 2 := Finset.sum_nonneg fun l _ => sq_nonneg _
  have hjensen : (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, W.welfare (rate (p k)) ≤
      W.welfare (empiricalAvgRate (fun k => rate (p k)) K) := by
    simp only [NetworkUtilityModel.welfare, empiricalAvgRate]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    have hsum_w : ∑ _k ∈ Finset.range K, (1 / (K : ℝ)) = 1 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, one_div, mul_inv_cancel₀ hKr.ne']
    have hj := (hU r).concaveOn.le_map_sum (t := Finset.range K)
      (w := fun _ => (1 / (K : ℝ))) (p := fun k => rate (p k) r)
      (fun _ _ => div_nonneg zero_le_one hKr.le) hsum_w (fun k _ => (hrate_mem k r).1)
    simpa only [smul_eq_mul, ← Finset.mul_sum] using hj
  have hsum_w_eq : ∑ k ∈ Finset.range K, (W.welfare xStar - W.welfare (rate (p k))) =
      (K : ℝ) * W.welfare xStar - ∑ k ∈ Finset.range K, W.welfare (rate (p k)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum_w_eq] at hsum_slot
  have hdiv_step : W.welfare xStar - (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, W.welfare (rate (p k)) ≤
      (∑ l, p₀ l ^ 2) / (2 * α * (K : ℝ)) + α * ((Fintype.card L : ℝ) * B ^ 2) / 2 := by
    have hαK : 0 < α * (K : ℝ) := mul_pos hα hKr
    have h1 : α * ((K : ℝ) * W.welfare xStar - ∑ k ∈ Finset.range K, W.welfare (rate (p k))) ≤
        (1 / 2) * (∑ l, p₀ l ^ 2) + (K : ℝ) * (α ^ 2 * ((Fintype.card L : ℝ) * B ^ 2) / 2) := by
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hαK.le)
    have hlhs : (α * (K : ℝ))⁻¹ *
        (α * ((K : ℝ) * W.welfare xStar - ∑ k ∈ Finset.range K, W.welfare (rate (p k)))) =
        W.welfare xStar - (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, W.welfare (rate (p k)) := by
      field_simp [hα.ne', hKr.ne']
    have hrhs : (α * (K : ℝ))⁻¹ *
        ((1 / 2) * (∑ l, p₀ l ^ 2) + (K : ℝ) * (α ^ 2 * ((Fintype.card L : ℝ) * B ^ 2) / 2)) =
        (∑ l, p₀ l ^ 2) / (2 * α * (K : ℝ)) + α * ((Fintype.card L : ℝ) * B ^ 2) / 2 := by
      field_simp [hα.ne', hKr.ne']
    linarith
  linarith

/-- **Empirical capacity-violation bound for discrete-time single-schedule wireless dual control**:
for any selector `sched`, rate controller `rate`, step size `α > 0`, and horizon `K > 0`,
`W.linkLoad (empiricalAvgRate x K) l - W.scheduledCapacity (empiricalScheduleDist s K) l ≤
(p K l - p₀ l) / (α * K)`. -/
theorem wirelessDualIter_load_sub_scheduledCapacity_le [Fintype R] [Fintype S]
    [DecidableEq L] [DecidableEq S]
    (sched : (L → ℝ) → S) (rate : (L → ℝ) → R → ℝ) {α : ℝ} (hα : 0 < α)
    (p₀ : L → ℝ) {K : ℕ} (hK : 0 < K) (l : L) :
    let p : ℕ → L → ℝ := W.wirelessDualIter sched rate α p₀
    W.linkLoad (empiricalAvgRate (fun k => rate (p k)) K) l -
      W.scheduledCapacity (empiricalScheduleDist (fun k => sched (p k)) K) l ≤
      (p K l - p₀ l) / (α * (K : ℝ)) := by
  intro p
  have hKr : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hstep : ∀ k, α * (W.linkLoad (rate (p k)) l -
      if l ∈ W.schedule (sched (p k)) then W.capacity l else 0) ≤ p (k + 1) l - p k l := fun k => by
    have hmax : p k l + α * (W.linkLoad (rate (p k)) l -
        if l ∈ W.schedule (sched (p k)) then W.capacity l else 0) ≤ p (k + 1) l := by
      dsimp only [p, wirelessDualIter, wirelessDualStep]
      exact le_max_right 0 _
    linarith
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range K) => hstep k
  rw [Finset.sum_range_sub (fun k => p k l) K, ← Finset.mul_sum, Finset.sum_sub_distrib] at hsum
  have hload_eq : (1 / (K : ℝ)) * ∑ k ∈ Finset.range K, W.linkLoad (rate (p k)) l =
      W.linkLoad (empiricalAvgRate (fun k => rate (p k)) K) l := by
    simp only [NetworkUtilityModel.linkLoad, empiricalAvgRate, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hsvc_eq : (1 / (K : ℝ)) * ∑ k ∈ Finset.range K,
      (if l ∈ W.schedule (sched (p k)) then W.capacity l else 0) =
      W.scheduledCapacity (empiricalScheduleDist (fun k => sched (p k)) K) l := by
    simp only [scheduledCapacity, empiricalScheduleDist]
    have h1 : ∀ k ∈ Finset.range K,
        (if l ∈ W.schedule (sched (p k)) then W.capacity l else 0) =
        ∑ s ∈ Finset.univ.filter (fun s => l ∈ W.schedule s),
          (if sched (p k) = s then (1 : ℝ) else 0) * W.capacity l := fun k _ => by
      by_cases hl : l ∈ W.schedule (sched (p k))
      · rw [ite_eq_left hl, Finset.sum_eq_single (sched (p k))]
        · simp
        · intro s _ hne; simp [Ne.symm hne]
        · intro hnot
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (sched (p k)), hl⟩) hnot
      · rw [ite_eq_right hl]
        refine (Finset.sum_eq_zero fun s hs => ?_).symm
        have hne : sched (p k) ≠ s := fun heq => hl (heq ▸ (Finset.mem_filter.mp hs).2)
        simp [hne]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_mul, mul_assoc]
  have hαK : 0 < α * (K : ℝ) := mul_pos hα hKr
  rw [le_div_iff₀ hαK]
  have hlhs : (W.linkLoad (empiricalAvgRate (fun k => rate (p k)) K) l -
      W.scheduledCapacity (empiricalScheduleDist (fun k => sched (p k)) K) l) * (α * (K : ℝ)) =
      α * ((∑ k ∈ Finset.range K, W.linkLoad (rate (p k)) l) -
        ∑ k ∈ Finset.range K, if l ∈ W.schedule (sched (p k)) then W.capacity l else 0) := by
    rw [← hload_eq, ← hsvc_eq]
    field_simp [hKr.ne']
  have hp0_eq : p 0 l = p₀ l := rfl
  rw [hp0_eq] at hsum
  linarith

/-- **Discrete-time Lyapunov bound under exact single-schedule Max-Weight (`γ = 1`)**:
for any wireless KKT triple `(xStar, fStar, pStar)` with `xStar r ≤ X r`, the quadratic Lyapunov
function satisfies `lyapunov pStar (p K) ≤ lyapunov pStar p₀ + K * α^2 * |L| * B^2 / 2`, which
combined with `wirelessDualIter_load_sub_scheduledCapacity_le` bounds empirical capacity violation
by `O(1 / (α K) + 1 / √K)`. -/
theorem wirelessDualIter_lyapunov_le [Fintype R] [Fintype L] [Fintype S]
    [DecidableEq L]
    (hcap : ∀ l, 0 ≤ W.capacity l) (hU : ∀ r, IsAdmissibleUtility (W.utility r))
    {α : ℝ} (hα : 0 < α)
    {sched : (L → ℝ) → S} (hsched : W.IsGammaApproxScheduler 1 sched)
    {X : R → ℝ} (hX0 : ∀ r, 0 ≤ X r)
    {p₀ : L → ℝ} (hp₀ : ∀ l, 0 ≤ p₀ l)
    {xStar : R → ℝ} {fStar : S → ℝ} {pStar : L → ℝ}
    (hkkt : W.IsWirelessKKT xStar fStar pStar)
    (hxStar_le : ∀ r, xStar r ≤ X r) (K : ℕ) :
    let rate : (L → ℝ) → R → ℝ := fun p r =>
      clampedMyopicRate (W.utility r) (X r) (W.routePrice p r)
    let p : ℕ → L → ℝ := W.wirelessDualIter sched rate α p₀
    let B : ℝ := (∑ r : R, X r) + ∑ l : L, W.capacity l
    lyapunov pStar (p K) ≤
      lyapunov pStar p₀ + (K : ℝ) * (α ^ 2 * ((Fintype.card L : ℝ) * B ^ 2) / 2) := by
  classical
  intro rate p B
  have hp_nn : ∀ k l, 0 ≤ p k l := W.wirelessDualIter_nonneg sched rate α hp₀
  have hrate_mem : ∀ k r, rate (p k) r ∈ Icc (0 : ℝ) (X r) := fun k r =>
    (clampedMyopicRate_spec (hU r) (hX0 r) (W.routePrice (p k) r)).1
  have hstep_lyap : ∀ k, lyapunov pStar (p (k + 1)) - lyapunov pStar (p k) ≤
      α ^ 2 * ((Fintype.card L : ℝ) * B ^ 2) / 2 := by
    intro k
    have hdrift_nonpos : ∑ l, (p k l - pStar l) *
        (W.linkLoad (rate (p k)) l -
          if l ∈ W.schedule (sched (p k)) then W.capacity l else 0) ≤ 0 := by
      have hsched_eq : ∀ l, (if l ∈ W.schedule (sched (p k)) then W.capacity l else 0) =
          W.scheduledCapacity (Pi.single (sched (p k)) 1) l := fun l =>
        (W.scheduledCapacity_single (sched (p k)) l).symm
      simp_rw [hsched_eq]
      have hsplit : ∑ l, (p k l - pStar l) *
            (W.linkLoad (rate (p k)) l - W.scheduledCapacity (Pi.single (sched (p k)) 1) l) =
          (∑ r, (W.routePrice (p k) r - W.routePrice pStar r) * (rate (p k) r - xStar r)) +
          (∑ l, (p k l - pStar l) * (W.linkLoad xStar l - W.scheduledCapacity fStar l)) +
          (∑ l, p k l * W.scheduledCapacity fStar l -
            ∑ l, p k l * W.scheduledCapacity (Pi.single (sched (p k)) 1) l) +
          (∑ l, pStar l * W.scheduledCapacity (Pi.single (sched (p k)) 1) l -
            ∑ l, pStar l * W.scheduledCapacity fStar l) := by
        have hload : ∑ r, (W.routePrice (p k) r - W.routePrice pStar r) * (rate (p k) r - xStar r) =
            ∑ l, (p k l - pStar l) * (W.linkLoad (rate (p k)) l - W.linkLoad xStar l) := by
          simpa only [W.toNetworkUtilityModel.routePrice_sub, W.toNetworkUtilityModel.linkLoad_sub]
            using W.toNetworkUtilityModel.sum_routePrice_mul_eq_sum_price_mul_linkLoad
              (fun l => p k l - pStar l) (fun r => rate (p k) r - xStar r)
        rw [hload]
        simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [hsplit]
      have hrate_np : ∑ r, (W.routePrice (p k) r - W.routePrice pStar r) *
          (rate (p k) r - xStar r) ≤ 0 := by
        refine Finset.sum_nonpos fun r _ => ?_
        have h1 := utility_sub_clampedMyopicRate_le (hU r) (q := W.routePrice (p k) r) (hX0 r)
          ⟨hkkt.feasible.1 r, hxStar_le r⟩
        have h2 : W.utility r (rate (p k) r) - W.utility r (xStar r) ≤
            W.routePrice pStar r * (rate (p k) r - xStar r) := by
          have htan := (hU r).concaveOn.le_add_mul_of_hasDerivWithinAt
            (hkkt.feasible.1 r) (hrate_mem k r).1 ((hU r).hasDerivWithinAt (hkkt.feasible.1 r))
          have hprod : (derivWithin (W.utility r) (Ici 0) (xStar r) - W.routePrice pStar r) *
              (rate (p k) r - xStar r) ≤ 0 := by
            rcases eq_or_lt_of_le (hkkt.feasible.1 r) with hx0 | hxpos
            · rw [← hx0, sub_zero]
              exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hx0 ▸ hkkt.deriv_le r))
                (hrate_mem k r).1
            · rw [hkkt.deriv_eq_of_pos r hxpos, sub_self, zero_mul]
          linarith
        nlinarith
      have hcs_np : ∑ l, (p k l - pStar l) * (W.linkLoad xStar l - W.scheduledCapacity fStar l) ≤
          0 := by
        refine Finset.sum_nonpos fun l _ => ?_
        have h1 := mul_nonpos_of_nonneg_of_nonpos (hp_nn k l) (sub_nonpos.mpr (hkkt.feasible.2.2 l))
        linarith [hkkt.comp_slack l]
      have hsched1 := hsched.le_scheduledCapacity_single hcap (hp_nn k) hkkt.feasible.2.1
      rw [one_mul] at hsched1
      have hsched2 := hkkt.schedule_opt (Pi.single (sched (p k)) 1) (isScheduleDist_single _)
      linarith
    have hsq_b : ∑ l, (W.linkLoad (rate (p k)) l -
        if l ∈ W.schedule (sched (p k)) then W.capacity l else 0) ^ 2 ≤
        (Fintype.card L : ℝ) * B ^ 2 :=
      W.sum_wirelessDualDrift_sq_le hcap (hrate_mem k) (sched (p k))
    have hsum_sq : ∑ l, (p (k + 1) l - pStar l) ^ 2 ≤
        (∑ l, (p k l - pStar l) ^ 2) +
        2 * α * (∑ l, (p k l - pStar l) * (W.linkLoad (rate (p k)) l -
          if l ∈ W.schedule (sched (p k)) then W.capacity l else 0)) +
        α ^ 2 * ((Fintype.card L : ℝ) * B ^ 2) := by
      have h1 : ∑ l, (p (k + 1) l - pStar l) ^ 2 ≤
          ∑ l, ((p k l - pStar l) ^ 2 +
            2 * (p k l - pStar l) * (α * (W.linkLoad (rate (p k)) l -
              if l ∈ W.schedule (sched (p k)) then W.capacity l else 0)) +
            (α * (W.linkLoad (rate (p k)) l -
              if l ∈ W.schedule (sched (p k)) then W.capacity l else 0)) ^ 2) :=
        Finset.sum_le_sum fun l _ => by
          dsimp only [p, wirelessDualIter, wirelessDualStep]
          exact sq_max_zero_sub_le (hkkt.price_nonneg l)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
      have ht1 : ∑ l, 2 * (p k l - pStar l) * (α * (W.linkLoad (rate (p k)) l -
            if l ∈ W.schedule (sched (p k)) then W.capacity l else 0)) =
          2 * α * ∑ l, (p k l - pStar l) * (W.linkLoad (rate (p k)) l -
            if l ∈ W.schedule (sched (p k)) then W.capacity l else 0) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
      have ht2 : ∑ l, (α * (W.linkLoad (rate (p k)) l -
            if l ∈ W.schedule (sched (p k)) then W.capacity l else 0)) ^ 2 =
          α ^ 2 * ∑ l, (W.linkLoad (rate (p k)) l -
            if l ∈ W.schedule (sched (p k)) then W.capacity l else 0) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
      rw [ht1, ht2] at h1
      linarith [mul_le_mul_of_nonneg_left hsq_b (sq_nonneg α)]
    have hmul_np : 2 * α * (∑ l, (p k l - pStar l) * (W.linkLoad (rate (p k)) l -
        if l ∈ W.schedule (sched (p k)) then W.capacity l else 0)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hdrift_nonpos
    unfold lyapunov
    linarith
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range K) => hstep_lyap k
  rw [Finset.sum_range_sub (fun k => lyapunov pStar (p k)) K, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hsum
  have hp0_eq : p 0 = p₀ := rfl
  rw [hp0_eq] at hsum
  linarith

end WirelessNetworkModel

/-! ### Part 3: Concrete greedy conflict-free & `1 / 2`-approximate matching scheduler -/

/-- A subset of links `M` is **conflict-free** (an independent set in the interference graph)
under symmetric conflict relation `conflict` when no two distinct links in `M` conflict. -/
@[expose] def IsConflictFree {L : Type*} (conflict : L → L → Prop) (M : Finset L) : Prop :=
  ∀ a ∈ M, ∀ b ∈ M, a ≠ b → ¬ conflict a b

/-- Greedy conflict-free link selection scanning an ordered list `order` from heaviest to lightest,
inserting each positive-weight link that does not conflict with previously selected links. -/
@[expose] noncomputable def greedyFromList {L : Type*} [DecidableEq L]
    (conflict : L → L → Prop) [DecidableRel conflict] (weight : L → ℝ) (order : List L) :
    Finset L :=
  order.foldl (fun acc a =>
    if 0 < weight a ∧ ∀ b ∈ acc, a ≠ b ∧ ¬ conflict a b then insert a acc else acc) ∅

private theorem foldl_greedy_subset {L : Type*} [DecidableEq L]
    (conflict : L → L → Prop) [DecidableRel conflict] (weight : L → ℝ)
    (order : List L) (acc : Finset L) :
    acc ⊆ order.foldl (fun s a =>
      if 0 < weight a ∧ ∀ b ∈ s, a ≠ b ∧ ¬ conflict a b then insert a s else s) acc := by
  induction order generalizing acc with
  | nil => exact Finset.Subset.rfl
  | cons a rest ih =>
    simp only [List.foldl_cons]
    split_ifs
    · exact (Finset.subset_insert a acc).trans (ih _)
    · exact ih acc

private theorem foldl_greedy_isConflictFree {L : Type*} [DecidableEq L]
    (conflict : L → L → Prop) [DecidableRel conflict]
    (hsym : ∀ a b, conflict a b → conflict b a)
    (weight : L → ℝ) (order : List L) {acc : Finset L} (hacc : IsConflictFree conflict acc) :
    IsConflictFree conflict (order.foldl (fun s a =>
      if 0 < weight a ∧ ∀ b ∈ s, a ≠ b ∧ ¬ conflict a b then insert a s else s) acc) := by
  induction order generalizing acc with
  | nil => exact hacc
  | cons a rest ih =>
    simp only [List.foldl_cons]
    split_ifs with hcond
    · refine ih fun u hu v hv huv => ?_
      rcases Finset.mem_insert.mp hu with rfl | hu' <;>
        rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact absurd rfl huv
      · exact (hcond.2 v hv').2
      · exact fun hc => (hcond.2 u hu').2 (hsym _ _ hc)
      · exact hacc u hu' v hv' huv
    · exact ih hacc

private theorem foldl_greedy_dominated {L : Type*} [DecidableEq L]
    (conflict : L → L → Prop) [DecidableRel conflict]
    (hsym : ∀ a b, conflict a b → conflict b a)
    (weight : L → ℝ) (order : List L) (acc : Finset L)
    (hacc_ge : ∀ b ∈ acc, ∀ x ∈ order, weight x ≤ weight b)
    (hord : order.Pairwise fun a b => weight b ≤ weight a) :
    ∀ x ∈ order, 0 < weight x →
      ∃ y ∈ order.foldl (fun s a =>
        if 0 < weight a ∧ ∀ b ∈ s, a ≠ b ∧ ¬ conflict a b then insert a s else s) acc,
        (y = x ∨ conflict y x) ∧ weight x ≤ weight y := by
  induction order generalizing acc with
  | nil => intro _ hx; simp at hx
  | cons a rest ih =>
    rw [List.pairwise_cons] at hord
    intro x hx hwx
    simp only [List.foldl_cons]
    have hacc_rest : ∀ b ∈ acc, ∀ z ∈ rest, weight z ≤ weight b :=
      fun b hb z hz => hacc_ge b hb z (List.mem_cons_of_mem a hz)
    rcases List.mem_cons.mp hx with rfl | hx_rest
    · by_cases hcond : 0 < weight x ∧ ∀ b ∈ acc, x ≠ b ∧ ¬ conflict x b
      · rw [ite_eq_left hcond]
        exact ⟨x, foldl_greedy_subset conflict weight rest (insert x acc)
          (Finset.mem_insert_self x acc), Or.inl rfl, le_rfl⟩
      · rw [ite_eq_right hcond]
        push Not at hcond
        obtain ⟨b, hb_acc, hb_blk⟩ := hcond hwx
        have hblk : b = x ∨ conflict b x := by
          by_cases hxb : x = b
          · exact Or.inl hxb.symm
          · exact Or.inr (hsym _ _ (hb_blk hxb))
        exact ⟨b, foldl_greedy_subset conflict weight rest acc hb_acc, hblk,
          hacc_ge b hb_acc x (List.mem_cons_self ..)⟩
    · split_ifs with hcond
      · refine ih (insert a acc) (fun b hb z hz => ?_) hord.2 x hx_rest hwx
        rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact hord.1 z hz
        · exact hacc_rest b hb' z hz
      · exact ih acc hacc_rest hord.2 x hx_rest hwx

/-- **Greedy conflict-free wireless scheduler** on a finite link set `L`: sorts all links in
nonincreasing order of `weight` and greedily adds conflict-free links with positive weight. -/
@[expose] noncomputable def greedySchedule {L : Type*} [Fintype L] [DecidableEq L]
    (conflict : L → L → Prop) [DecidableRel conflict] (weight : L → ℝ) : Finset L :=
  greedyFromList conflict weight
    ((Finset.univ : Finset L).toList.mergeSort fun a b => decide (weight b ≤ weight a))

theorem greedySchedule_isConflictFree {L : Type*} [Fintype L] [DecidableEq L]
    (conflict : L → L → Prop) [DecidableRel conflict]
    (hsym : ∀ a b, conflict a b → conflict b a) (weight : L → ℝ) :
    IsConflictFree conflict (greedySchedule conflict weight) :=
  foldl_greedy_isConflictFree conflict hsym weight _ fun _ ha => absurd ha (Finset.notMem_empty _)

/-- **Greedy `1 / k` approximation for conflict-free wireless scheduling** ([OzdaglarSrikant2007],
§22.1, p. 578): if every link `y` in `greedySchedule conflict weight` blocks at most `k` links in
a conflict-free schedule `M`, then `∑ x ∈ M, weight x ≤ k * ∑ y ∈ greedySchedule conflict weight,
weight y` (giving `1 / (Δ + 1)` on degree-`Δ` interference graphs and `1 / 2` on matchings). -/
theorem greedySchedule_approx {L : Type*} [Fintype L] [DecidableEq L]
    (conflict : L → L → Prop) [DecidableRel conflict]
    (hsym : ∀ a b, conflict a b → conflict b a)
    {weight : L → ℝ} (hw : ∀ l, 0 ≤ weight l) {M : Finset L} {k : ℕ}
    (hdeg : ∀ y ∈ greedySchedule conflict weight,
      (M.filter fun x => y = x ∨ conflict y x).card ≤ k) :
    ∑ x ∈ M, weight x ≤ (k : ℝ) * ∑ y ∈ greedySchedule conflict weight, weight y := by
  classical
  let ord := (Finset.univ : Finset L).toList.mergeSort fun a b => decide (weight b ≤ weight a)
  have hord_pair : ord.Pairwise fun a b => weight b ≤ weight a := by
    have h1 := List.pairwise_mergeSort (l := (Finset.univ : Finset L).toList)
      (le := fun a b => decide (weight b ≤ weight a))
      (fun a b c hab hbc => decide_eq_true ((of_decide_eq_true hbc).trans (of_decide_eq_true hab)))
      (fun a b => by
        rcases le_total (weight a) (weight b) with h | h
        · exact Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true h))
        · exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true h)))
    exact h1.imp fun h => of_decide_eq_true h
  have hmem_ord : ∀ x : L, x ∈ ord := fun x =>
    (List.mem_mergeSort (le := fun a b => decide (weight b ≤ weight a))).mpr
      (Finset.mem_toList.mpr (Finset.mem_univ x))
  have hdom : ∀ x ∈ M.filter (fun l => 0 < weight l),
      ∃ y ∈ greedySchedule conflict weight, (y = x ∨ conflict y x) ∧ weight x ≤ weight y := by
    intro x hx
    exact foldl_greedy_dominated conflict hsym weight ord ∅
      (fun _ hb => absurd hb (Finset.notMem_empty _))
      hord_pair x (hmem_ord x) (Finset.mem_filter.mp hx).2
  let Mpos : Finset L := M.filter fun l => 0 < weight l
  have hsum_pos : ∑ x ∈ M, weight x = ∑ x ∈ Mpos, weight x := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hxnot => ?_
    have hle : weight x ≤ 0 := not_lt.mp fun hgt => hxnot (Finset.mem_filter.mpr ⟨hx, hgt⟩)
    exact le_antisymm hle (hw x)
  rw [hsum_pos]
  let blocker : L → L := fun x =>
    if h : x ∈ Mpos then Classical.choose (hdom x h) else x
  have hmaps : Set.MapsTo blocker (Mpos : Set L) (greedySchedule conflict weight : Set L) := by
    intro x hx
    have hx' : x ∈ Mpos := hx
    dsimp only [blocker]
    rw [dite_eq_left hx']
    exact (Classical.choose_spec (hdom x hx')).1
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy => ?_
  have hsub : Mpos.filter (fun x => blocker x = y) ⊆ M.filter (fun x => y = x ∨ conflict y x) := by
    intro x hx
    obtain ⟨hx_pos, hblk_eq⟩ := Finset.mem_filter.mp hx
    have hspec := Classical.choose_spec (hdom x hx_pos)
    have hch_eq : Classical.choose (hdom x hx_pos) = y := by
      simpa only [blocker, dite_eq_left hx_pos] using hblk_eq
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx_pos).1, hch_eq ▸ hspec.2.1⟩
  have hcard_le : (Mpos.filter (fun x => blocker x = y)).card ≤ k :=
    (Finset.card_le_card hsub).trans (hdeg y hy)
  calc ∑ x ∈ Mpos.filter (fun x => blocker x = y), weight x
      ≤ ∑ _x ∈ Mpos.filter (fun x => blocker x = y), weight y := by
        refine Finset.sum_le_sum fun x hx => ?_
        obtain ⟨hx_pos, hblk_eq⟩ := Finset.mem_filter.mp hx
        have hch_eq : Classical.choose (hdom x hx_pos) = y := by
          simpa only [blocker, dite_eq_left hx_pos] using hblk_eq
        exact hch_eq ▸ (Classical.choose_spec (hdom x hx_pos)).2.2
    _ = ((Mpos.filter (fun x => blocker x = y)).card : ℝ) * weight y := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (k : ℝ) * weight y :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) (hw y)

/-- Primary-interference (node-exclusive) conflict relation between wireless links with endpoints
`src l, dst l : V`: two links conflict when they share an endpoint. -/
@[expose] def sharesEndpoint {L V : Type*} (src dst : L → V) (a b : L) : Prop :=
  src a = src b ∨ src a = dst b ∨ dst a = src b ∨ dst a = dst b

instance {L V : Type*} [DecidableEq V] (src dst : L → V) :
    DecidableRel (sharesEndpoint src dst) :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

theorem symmetric_sharesEndpoint {L V : Type*} (src dst : L → V) :
    ∀ a b, sharesEndpoint src dst a b → sharesEndpoint src dst b a := by
  intro a b h
  rcases h with h | h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr (Or.inl h.symm))
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr (Or.inr h.symm))

/-- In any node-exclusive matching `M` (`IsConflictFree (sharesEndpoint src dst) M`), every link
`y` shares an endpoint with at most `2` links of `M` (at most one at `src y` and at most one at
`dst y`). -/
theorem card_filter_sharesEndpoint_le_two {L V : Type*} [DecidableEq L] [DecidableEq V]
    (src dst : L → V) {M : Finset L} (hM : IsConflictFree (sharesEndpoint src dst) M) (y : L) :
    (M.filter fun x => y = x ∨ sharesEndpoint src dst y x).card ≤ 2 := by
  let S₁ : Finset L := M.filter fun x => src y = src x ∨ src y = dst x
  let S₂ : Finset L := M.filter fun x => dst y = src x ∨ dst y = dst x
  have hsub : M.filter (fun x => y = x ∨ sharesEndpoint src dst y x) ⊆ S₁ ∪ S₂ := by
    intro x hx
    obtain ⟨hxM, hrel⟩ := Finset.mem_filter.mp hx
    rw [Finset.mem_union]
    rcases hrel with rfl | hsh
    · exact Or.inl (Finset.mem_filter.mpr ⟨hxM, Or.inl rfl⟩)
    · rcases hsh with h | h | h | h
      · exact Or.inl (Finset.mem_filter.mpr ⟨hxM, Or.inl h⟩)
      · exact Or.inl (Finset.mem_filter.mpr ⟨hxM, Or.inr h⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hxM, Or.inl h⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hxM, Or.inr h⟩)
  have hcard_touch : ∀ v : V, (M.filter fun x => v = src x ∨ v = dst x).card ≤ 1 := by
    intro v
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    obtain ⟨haM, hva⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbM, hvb⟩ := Finset.mem_filter.mp hb
    by_contra hne
    apply hM a haM b hbM hne
    rcases hva with h1 | h1 <;> rcases hvb with h2 | h2
    · exact Or.inl (h1.symm.trans h2)
    · exact Or.inr (Or.inl (h1.symm.trans h2))
    · exact Or.inr (Or.inr (Or.inl (h1.symm.trans h2)))
    · exact Or.inr (Or.inr (Or.inr (h1.symm.trans h2)))
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le S₁ S₂).trans
    (Nat.add_le_add (hcard_touch (src y)) (hcard_touch (dst y))))

/-- **Concrete `1 / 2`-approximate greedy matching wireless scheduler** ([OzdaglarSrikant2007],
§22.1, p. 578): on any primary-interference (node-exclusive) wireless network whose valid schedules
are matchings (`IsConflictFree (sharesEndpoint src dst)`), `greedySchedule` achieves at least
`1 / 2` of the maximum weighted price of every matching. -/
theorem greedyMatchingSchedule_half_approx {L V : Type*} [Fintype L] [DecidableEq L] [DecidableEq V]
    (src dst : L → V) {weight : L → ℝ} (hw : ∀ l, 0 ≤ weight l)
    {M : Finset L} (hM : IsConflictFree (sharesEndpoint src dst) M) :
    (1 / 2 : ℝ) * ∑ x ∈ M, weight x ≤
      ∑ y ∈ greedySchedule (sharesEndpoint src dst) weight, weight y := by
  have h2 := greedySchedule_approx (sharesEndpoint src dst) (symmetric_sharesEndpoint src dst) hw
    (M := M) (k := 2) fun y _ => card_filter_sharesEndpoint_le_two src dst hM y
  norm_num at h2
  linarith

end Cslib.GameTheory
