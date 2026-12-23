/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.ResourceAllocation.NetworkUtilityMax.Core
public import CslibFrontier.GameTheory.ResourceAllocation.NetworkUtilityMax.DualControl
public import CslibFrontier.GameTheory.ResourceAllocation.NetworkUtilityMax.Lyapunov
public import CslibFrontier.GameTheory.ResourceAllocation.NetworkUtilityMax.PropFair
import CslibFrontier.Foundations.Analysis.Convex.PolyhedralKKT
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-link network utility maximization, dual congestion control, and wireless Max-Weight

This module re-exports the core static multi-link NUM KKT theory (`NetworkUtilityMax.Core`),
weighted proportional fairness (`NetworkUtilityMax.PropFair`), shared projected-drift Lyapunov
analysis (`NetworkUtilityMax.Lyapunov`), and wireline dual congestion control
(`NetworkUtilityMax.DualControl`), and formalizes the wireless Max-Weight scheduling extension
([OzdaglarSrikant2007], §22.1, Eqs. (22.16)–(22.21), pp. 577–578):

* The scheduling dual subproblem (Eq. (22.20)) attains its exact maximum at a
  maximum-weighted-price corner schedule (`sum_price_mul_scheduledCapacity_le_maxWeight`,
  `exists_maxWeight_corner`).
* The wireless KKT conditions (`IsWirelessKKT`) are necessary and sufficient for joint
  rate-and-schedule optimality (`IsWirelessKKT.isWirelessOptimum`,
  `IsWirelessOptimum.exists_isWirelessKKT`, `exists_isWirelessKKT`).
* Under the Carathéodory integral model with relaxed Max-Weight scheduling
  (`IsWirelessDualTrajectory`, Eq. (22.21)), `lyapunov pStar ∘ p` obeys the integral drift bound
  (`IsWirelessDualTrajectory.lyapunov_sub_le_integral`), is nonincreasing, and converges globally
  under myopic rate control (`IsWirelessDualTrajectory.tendsto_of_myopic`).

## Main definitions

* `Cslib.GameTheory.IsScheduleDist`, `Cslib.GameTheory.WirelessNetworkModel`: wireless network
  extension with `schedule`, `scheduledCapacity`, `scheduleWeight`, `IsWirelessFeasible`,
  `IsWirelessOptimum`, `IsWirelessKKT`, and `IsWirelessDualTrajectory`.

## Main results

* `Cslib.GameTheory.WirelessNetworkModel.sum_price_mul_scheduledCapacity_eq`,
  `sum_price_mul_scheduledCapacity_le_maxWeight`, `exists_maxWeight_corner`,
  `IsWirelessKKT.isWirelessOptimum`, `IsWirelessOptimum.exists_isWirelessKKT`,
  `exists_isWirelessKKT`, `IsWirelessDualTrajectory.lyapunov_sub_le_integral`,
  `IsWirelessDualTrajectory.antitoneOn_lyapunov_of_myopic`,
  `IsWirelessDualTrajectory.tendsto_of_myopic`: wireless Max-Weight dual decomposition, KKT
  optimality, and Lyapunov stability and global convergence in the Carathéodory integral model
  with relaxed Max-Weight scheduling ([OzdaglarSrikant2007], §22.1, Eqs. (22.16)–(22.21)).

## References

* [Kelly1997]
* [OzdaglarSrikant2007]
* [Vazirani2007]
-/

public section

open Filter Matrix MeasureTheory Set
open Cslib.ForMathlib.LinearMap (exists_kkt_of_forall_eventually_le)
open scoped Topology

namespace Cslib.GameTheory

/-! ### Wireless NUM and Max-Weight Scheduling (Eqs. (22.16)–(22.21)) -/

/-- A valid schedule time-sharing distribution on a finite schedule set `S`: `f ≥ 0` and
`∑_s f_s ≤ 1` ([OzdaglarSrikant2007], Eqs. (22.17)–(22.18), p. 577). -/
@[expose] def IsScheduleDist {S : Type*} [Fintype S] (f : S → ℝ) : Prop :=
  (∀ s, 0 ≤ f s) ∧ ∑ s, f s ≤ 1

/-- A wireless network utility maximization model with routes `R`, links `L`, and interference-free
schedules `S` ([OzdaglarSrikant2007], §22.1, pp. 577–578). Schedule `s : S` simultaneously activates
the links in `schedule s`, serving `capacity l` packets per unit time on each `l ∈ schedule s`. -/
structure WirelessNetworkModel (R L S : Type*) extends NetworkUtilityModel R L where
  /-- Subset of links `M_s` activated simultaneously under schedule `s`. -/
  schedule : S → Finset L

namespace WirelessNetworkModel

variable {R L S : Type*} (W : WirelessNetworkModel R L S)

/-- Effective service rate `∑_{s : l ∈ M_s} f_s c_l` of link `l` under schedule time-sharing
fractions `f : S → ℝ` ([OzdaglarSrikant2007], Eq. (22.16), p. 577). -/
@[expose] def scheduledCapacity [Fintype S] [DecidableEq L] (f : S → ℝ) (l : L) : ℝ :=
  ∑ s ∈ Finset.univ.filter (fun s => l ∈ W.schedule s), f s * W.capacity l

/-- Weighted price `∑_{l ∈ M_s} p_l c_l` of schedule `s` under link prices `p`
([OzdaglarSrikant2007], §22.1, p. 578). -/
@[expose] def scheduleWeight (p : L → ℝ) (s : S) : ℝ :=
  ∑ l ∈ W.schedule s, p l * W.capacity l

/-- Primal feasibility of `(x, f)` for wireless network utility maximization
([OzdaglarSrikant2007], Eqs. (22.16)–(22.18), p. 577). -/
@[expose] def IsWirelessFeasible [Fintype R] [Fintype S] [DecidableEq L]
    (x : R → ℝ) (f : S → ℝ) : Prop :=
  (∀ r, 0 ≤ x r) ∧ IsScheduleDist f ∧ ∀ l, W.linkLoad x l ≤ W.scheduledCapacity f l

/-- Joint rate-and-schedule social optimality for wireless NUM
([OzdaglarSrikant2007], §22.1, pp. 577–578). -/
@[expose] def IsWirelessOptimum [Fintype R] [Fintype S] [DecidableEq L]
    (x : R → ℝ) (f : S → ℝ) : Prop :=
  W.IsWirelessFeasible x f ∧ ∀ x' f', W.IsWirelessFeasible x' f' → W.welfare x' ≤ W.welfare x

/-- Wireless KKT optimality conditions for joint rate control and scheduling
([OzdaglarSrikant2007], §22.1, Eqs. (22.16)–(22.20), pp. 577–578). Each source's utility is
required to be differentiable within `[0, ∞)` at `x r`, so totalized `derivWithin = 0` values at
non-differentiable points cannot satisfy rate-control stationarity. -/
structure IsWirelessKKT [Fintype R] [Fintype L] [Fintype S] [DecidableEq L]
    (x : R → ℝ) (f : S → ℝ) (p : L → ℝ) : Prop where
  /-- Primal feasibility (Eqs. (22.16)–(22.18)). -/
  feasible : W.IsWirelessFeasible x f
  /-- Differentiability within `[0, ∞)` at `x_r` for every source `r`. -/
  differentiableWithinAt : ∀ r, DifferentiableWithinAt ℝ (W.utility r) (Ici 0) (x r)
  /-- Dual nonnegativity of link congestion prices. -/
  price_nonneg : ∀ l, 0 ≤ p l
  /-- Complementary slackness between link prices and scheduled capacity slack. -/
  comp_slack : ∀ l, p l * (W.linkLoad x l - W.scheduledCapacity f l) = 0
  /-- Rate-control stationarity: `U'_r(x_r) ≤ q_r`. -/
  deriv_le : ∀ r, derivWithin (W.utility r) (Ici 0) (x r) ≤ W.routePrice p r
  /-- Interior rate-control equality: `U'_r(x_r) = q_r` whenever `0 < x_r`. -/
  deriv_eq_of_pos : ∀ r, 0 < x r → derivWithin (W.utility r) (Ici 0) (x r) = W.routePrice p r
  /-- Scheduling dual optimality: `f` maximizes `∑_l p_l ∑_{s : l ∈ M_s} f_s c_l` over all
  schedule distributions (Eq. (22.20)). -/
  schedule_opt : ∀ f', IsScheduleDist f' →
    ∑ l, p l * W.scheduledCapacity f' l ≤ ∑ l, p l * W.scheduledCapacity f l

/-- Wireless dual-congestion-control and scheduling price trajectory on `[0, ∞)` in the
Carathéodory integral model with relaxed scheduling: prices stay nonnegative and satisfy
`p_l(t) = p_l(0) + ∫_0^t (y_l(s) - ∑_{s' : l ∈ M_{s'}} f_{s'}(s) c_l)^+_{p_l(s)} ds`
([OzdaglarSrikant2007], §22.1, Eq. (22.21), p. 578). Unlike p. 578, which selects a single
maximizing schedule at each instant and interprets fractional allocations as long-run time
fractions, this formulation takes a supplied fractional schedule allocation `f(t)`
(`IsScheduleDist`) at each instant. The integral (absolutely continuous) equation accommodates
corners at the projection boundary `p_l = 0` and at schedule switches or fractional time-sharing
(a Filippov sliding-mode interpretation), without identifying solutions with the Filippov
regularization of a single-schedule controller, establishing trajectory existence, or providing
the source's approximate distributed scheduler. -/
@[expose] def IsWirelessDualTrajectory [Fintype R] [Fintype S] [DecidableEq L]
    (x : ℝ → R → ℝ) (f : ℝ → S → ℝ) (p : ℝ → L → ℝ) : Prop :=
  (∀ t ∈ Ici (0 : ℝ), ∀ l, 0 ≤ p t l) ∧
  ∀ l, ∀ t ∈ Ici (0 : ℝ),
    IntervalIntegrable
      (fun s => projDrift (W.linkLoad (x s) l - W.scheduledCapacity (f s) l) (p s l)) volume 0 t ∧
    p t l = p 0 l +
      ∫ s in (0 : ℝ)..t, projDrift (W.linkLoad (x s) l - W.scheduledCapacity (f s) l) (p s l)

/-- A pure single-schedule indicator `Pi.single s 1` is a valid schedule distribution. -/
theorem isScheduleDist_single [Fintype S] [DecidableEq S] (s : S) :
    IsScheduleDist (Pi.single s (1 : ℝ) : S → ℝ) := by
  refine ⟨fun s' => ?_, ?_⟩
  · by_cases h : s' = s <;> simp [h]
  · simp

/-- Effective capacity of link `l` under a pure schedule `Pi.single s 1`. -/
theorem scheduledCapacity_single [Fintype S] [DecidableEq L] [DecidableEq S] (s : S) (l : L) :
    W.scheduledCapacity (Pi.single s (1 : ℝ)) l = if l ∈ W.schedule s then W.capacity l else 0 := by
  classical
  unfold scheduledCapacity
  by_cases hl : l ∈ W.schedule s
  · rw [ite_eq_left hl, Finset.sum_eq_single s]
    · simp
    · intro s' _ hne
      simp [Pi.single_eq_of_ne hne]
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hl⟩) hnot
  · rw [ite_eq_right hl]
    refine Finset.sum_eq_zero fun s' hs' => ?_
    have hne : s' ≠ s := fun heq => hl (heq ▸ (Finset.mem_filter.mp hs').2)
    simp [Pi.single_eq_of_ne hne]

/-- Sum-interchange identity for the wireless scheduling dual subproblem
([OzdaglarSrikant2007], §22.1, p. 578, first equality):
`∑_l p_l ∑_{s : l ∈ M_s} f_s c_l = ∑_s f_s ∑_{l ∈ M_s} p_l c_l`. -/
theorem sum_price_mul_scheduledCapacity_eq [Fintype L] [Fintype S] [DecidableEq L]
    (p : L → ℝ) (f : S → ℝ) :
    ∑ l, p l * W.scheduledCapacity f l = ∑ s, f s * W.scheduleWeight p s := by
  classical
  calc ∑ l, p l * W.scheduledCapacity f l
      = ∑ l, ∑ s ∈ Finset.univ.filter (fun s => l ∈ W.schedule s), p l * (f s * W.capacity l) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [scheduledCapacity, Finset.mul_sum]
    _ = ∑ l : L, ∑ s : S, if l ∈ W.schedule s then p l * (f s * W.capacity l) else 0 := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_filter]
    _ = ∑ s : S, ∑ l : L, if l ∈ W.schedule s then f s * (p l * W.capacity l) else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun l _ => ?_
          split_ifs <;> ring
    _ = ∑ s : S, ∑ l ∈ W.schedule s, f s * (p l * W.capacity l) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← Finset.sum_filter]
          congr 1
          ext l
          simp
    _ = ∑ s, f s * W.scheduleWeight p s := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [scheduleWeight, Finset.mul_sum]

theorem scheduledCapacity_nonneg [Fintype S] [DecidableEq L]
    (hcap : ∀ l, 0 ≤ W.capacity l) {f : S → ℝ} (hf : IsScheduleDist f) (l : L) :
    0 ≤ W.scheduledCapacity f l :=
  Finset.sum_nonneg fun s _ => mul_nonneg (hf.1 s) (hcap l)

theorem scheduledCapacity_le_capacity [Fintype S] [DecidableEq L]
    (hcap : ∀ l, 0 ≤ W.capacity l) {f : S → ℝ} (hf : IsScheduleDist f) (l : L) :
    W.scheduledCapacity f l ≤ W.capacity l := by
  calc W.scheduledCapacity f l
      = (∑ s ∈ Finset.univ.filter (fun s => l ∈ W.schedule s), f s) * W.capacity l := by
          rw [scheduledCapacity, Finset.sum_mul]
    _ ≤ (∑ s : S, f s) * W.capacity l :=
          mul_le_mul_of_nonneg_right
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun s _ _ => hf.1 s)
            (hcap l)
    _ ≤ 1 * W.capacity l := mul_le_mul_of_nonneg_right hf.2 (hcap l)
    _ = W.capacity l := one_mul _

/-- **Max-Weight upper bound** ([OzdaglarSrikant2007], §22.1, p. 578, Eq. (22.20)): for
nonnegative link prices and capacities, every schedule distribution `f` has weighted service rate
at most the maximum-weighted-price schedule `max_s ∑_{l ∈ M_s} p_l c_l`. -/
theorem sum_price_mul_scheduledCapacity_le_maxWeight [Fintype L] [Fintype S] [DecidableEq L]
    [Nonempty S] {p : L → ℝ} (hp : ∀ l, 0 ≤ p l) (hcap : ∀ l, 0 ≤ W.capacity l)
    {f : S → ℝ} (hf : IsScheduleDist f) :
    ∑ l, p l * W.scheduledCapacity f l ≤
      Finset.univ.sup' Finset.univ_nonempty (W.scheduleWeight p) := by
  set M := Finset.univ.sup' Finset.univ_nonempty (W.scheduleWeight p)
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have hM0 : 0 ≤ M :=
    (Finset.sum_nonneg fun l _ => mul_nonneg (hp l) (hcap l)).trans
      (Finset.le_sup' (W.scheduleWeight p) (Finset.mem_univ s₀))
  calc ∑ l, p l * W.scheduledCapacity f l
      = ∑ s, f s * W.scheduleWeight p s := W.sum_price_mul_scheduledCapacity_eq p f
    _ ≤ ∑ s, f s * M := Finset.sum_le_sum fun s _ =>
        mul_le_mul_of_nonneg_left (Finset.le_sup' (W.scheduleWeight p) (Finset.mem_univ s)) (hf.1 s)
    _ = (∑ s, f s) * M := (Finset.sum_mul ..).symm
    _ ≤ 1 * M := mul_le_mul_of_nonneg_right hf.2 hM0
    _ = M := one_mul M

/-- **Max-Weight corner-point attainment** ([OzdaglarSrikant2007], §22.1, p. 578, Eq. (22.20)):
there exists a pure schedule `s*` whose corner distribution `Pi.single s* 1` attains the exact
maximum `max_s ∑_{l ∈ M_s} p_l c_l` over all schedule distributions `IsScheduleDist`. -/
theorem exists_maxWeight_corner [Fintype L] [Fintype S] [DecidableEq L] [DecidableEq S]
    [Nonempty S] {p : L → ℝ} (hp : ∀ l, 0 ≤ p l) (hcap : ∀ l, 0 ≤ W.capacity l) :
    ∃ sStar : S, IsScheduleDist (Pi.single sStar 1) ∧
      ∑ l, p l * W.scheduledCapacity (Pi.single sStar 1) l =
        Finset.univ.sup' Finset.univ_nonempty (W.scheduleWeight p) ∧
      ∀ f, IsScheduleDist f →
        ∑ l, p l * W.scheduledCapacity f l ≤
          ∑ l, p l * W.scheduledCapacity (Pi.single sStar 1) l := by
  obtain ⟨sStar, _, hsStar⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (W.scheduleWeight p)
  have heq : ∑ l, p l * W.scheduledCapacity (Pi.single sStar 1) l =
      Finset.univ.sup' Finset.univ_nonempty (W.scheduleWeight p) := by
    rw [W.sum_price_mul_scheduledCapacity_eq, Finset.sum_eq_single sStar]
    · simpa only [Pi.single_eq_same, one_mul] using hsStar.symm
    · intro s _ hne
      simp [Pi.single_eq_of_ne hne]
    · intro h
      exact absurd (Finset.mem_univ sStar) h
  refine ⟨sStar, isScheduleDist_single sStar, heq, fun f hf => ?_⟩
  rw [heq]
  exact W.sum_price_mul_scheduledCapacity_le_maxWeight hp hcap hf

/-- **Wireless KKT sufficiency and dual decomposition** ([OzdaglarSrikant2007], §22.1,
Eqs. (22.16)–(22.20), pp. 577–578): every wireless KKT triple `(x, f, p)` for concave utilities on
`[0, ∞)` maximizes aggregate utility over all wireless-feasible `(x', f')`. -/
theorem IsWirelessKKT.isWirelessOptimum [Fintype R] [Fintype L] [Fintype S] [DecidableEq L]
    {W : WirelessNetworkModel R L S} {x : R → ℝ} {f : S → ℝ} {p : L → ℝ}
    (hkkt : W.IsWirelessKKT x f p)
    (hconc : ∀ r, ConcaveOn ℝ (Ici 0) (W.utility r)) :
    W.IsWirelessOptimum x f := by
  refine ⟨hkkt.feasible, fun x' f' hfeas' => ?_⟩
  have hpt : ∀ r, W.utility r (x' r) - W.routePrice p r * x' r ≤
      W.utility r (x r) - W.routePrice p r * x r := fun r =>
    NetworkUtilityModel.IsKKT.priceTaking_optimal
      (M := { W.toNetworkUtilityModel with capacity := W.scheduledCapacity f })
      ⟨⟨hkkt.feasible.1, hkkt.feasible.2.2⟩, hkkt.differentiableWithinAt, hkkt.price_nonneg,
        hkkt.comp_slack, hkkt.deriv_le, hkkt.deriv_eq_of_pos⟩ hconc r (hfeas'.1 r)
  have hsum := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hpt r
  simp only [Finset.sum_sub_distrib] at hsum
  rw [W.toNetworkUtilityModel.sum_routePrice_mul_eq_sum_price_mul_linkLoad p x',
    W.toNetworkUtilityModel.sum_routePrice_mul_eq_sum_price_mul_linkLoad p x] at hsum
  have hcap : ∑ l, p l * W.linkLoad x' l ≤ ∑ l, p l * W.linkLoad x l := by
    calc ∑ l, p l * W.linkLoad x' l
        ≤ ∑ l, p l * W.scheduledCapacity f' l :=
          Finset.sum_le_sum fun l _ =>
            mul_le_mul_of_nonneg_left (hfeas'.2.2 l) (hkkt.price_nonneg l)
      _ ≤ ∑ l, p l * W.scheduledCapacity f l := hkkt.schedule_opt f' hfeas'.2.1
      _ = ∑ l, p l * W.linkLoad x l :=
          Finset.sum_congr rfl fun l _ => by linarith [hkkt.comp_slack l]
  change ∑ r, W.utility r (x' r) ≤ ∑ r, W.utility r (x r)
  linarith

/-- The wireless constraints on `z = (x, f)` as one linear map: the link slack `R x - C f`, the
total schedule time `∑_s f_s`, and the negated coordinates `-z`, so that
`W.IsWirelessFeasible x f ↔ W.constraintMap (x, f) ≤ (0, 1, 0)`. -/
private def constraintMap [Fintype R] [Fintype S] [DecidableEq L] :
    (R ⊕ S → ℝ) →ₗ[ℝ] (L ⊕ Unit ⊕ (R ⊕ S) → ℝ) where
  toFun z := Sum.elim (fun l => W.linkLoad (z ∘ Sum.inl) l - W.scheduledCapacity (z ∘ Sum.inr) l)
    (Sum.elim (fun _ => ∑ s, z (Sum.inr s)) (-z))
  map_add' z z' := by
    ext (l | _ | i) <;>
      simp [NetworkUtilityModel.linkLoad, scheduledCapacity, Finset.sum_add_distrib, add_mul] <;>
      ring
  map_smul' c z := by
    ext (l | _ | i) <;>
      simp [NetworkUtilityModel.linkLoad, scheduledCapacity, Finset.mul_sum, mul_assoc, mul_sub]

private theorem isWirelessFeasible_iff_constraintMap_le [Fintype R] [Fintype S] [DecidableEq L]
    {x : R → ℝ} {f : S → ℝ} :
    W.IsWirelessFeasible x f ↔
      W.constraintMap (Sum.elim x f) ≤ (Sum.elim 0 (Sum.elim 1 0) : L ⊕ Unit ⊕ (R ⊕ S) → ℝ) := by
  simp [IsWirelessFeasible, IsScheduleDist, constraintMap, Pi.le_def]
  tauto

/-- **Wireless KKT necessity via Farkas' lemma** ([OzdaglarSrikant2007], §22.1,
Eqs. (22.16)–(22.20), pp. 577–578): every wireless optimum `(x, f)` for utilities differentiable on
`[0, ∞)` admits nonnegative link prices `p` satisfying `W.IsWirelessKKT x f p`. -/
theorem IsWirelessOptimum.exists_isWirelessKKT [Fintype R] [Fintype L] [Fintype S] [DecidableEq L]
    {W : WirelessNetworkModel R L S} {x : R → ℝ} {f : S → ℝ}
    (hopt : W.IsWirelessOptimum x f)
    (hdiff : ∀ r, DifferentiableOn ℝ (W.utility r) (Ici 0)) :
    ∃ p : L → ℝ, W.IsWirelessKKT x f p := by
  classical
  obtain ⟨μ, hμ0, hcs, hμ⟩ := exists_kkt_of_forall_eventually_le W.constraintMap
    (g := Sum.elim (fun r => derivWithin (W.utility r) (Ici 0) (x r)) 0)
    (W.isWirelessFeasible_iff_constraintMap_le.1 hopt.1) fun d hd => by
      rw [← Sum.elim_comp_inl_inr d, sumElim_dotProduct_sumElim, zero_dotProduct, add_zero]
      refine W.derivWithin_dotProduct_nonpos (fun r => hdiff r (x r) (hopt.1.1 r))
        (hd.mono fun t ht => ?_)
      have hfeas : W.IsWirelessFeasible (x + t • (d ∘ Sum.inl)) (f + t • (d ∘ Sum.inr)) :=
        W.isWirelessFeasible_iff_constraintMap_le.2 <| by
          convert ht using 2
          ext (r | s) <;> rfl
      exact ⟨hfeas.1, hopt.2 _ _ hfeas⟩
  have hcs_s : ∀ s, μ (.inr (.inr (.inr s))) * f s = 0 := fun s => by
    simpa [constraintMap] using hcs (.inr (.inr (.inr s)))
  have hlam : μ (.inr (.inl ())) * ∑ s, f s = μ (.inr (.inl ())) := by
    linarith [show μ (.inr (.inl ())) * (∑ s, f s - 1) = 0 by
      simpa [constraintMap] using hcs (.inr (.inl ()))]
  have hsched : ∀ f' : S → ℝ, ∑ l, μ (.inl l) * W.scheduledCapacity f' l =
      μ (.inr (.inl ())) * ∑ s, f' s - ∑ s, μ (.inr (.inr (.inr s))) * f' s := fun f' => by
    have := hμ (Sum.elim 0 f')
    simp [constraintMap, dotProduct, Fintype.sum_sum_type, NetworkUtilityModel.linkLoad] at this
    linarith
  obtain ⟨hle, heq⟩ := W.le_routePrice_of_forall_dotProduct (fun r => hμ0 (.inr (.inr (.inl r))))
    (fun r => by simpa [constraintMap] using hcs (.inr (.inr (.inl r)))) fun dx => by
      simpa [constraintMap, dotProduct, Fintype.sum_sum_type, scheduledCapacity, sub_eq_add_neg]
        using hμ (Sum.elim dx 0)
  refine ⟨fun l => μ (.inl l), hopt.1, fun r => hdiff r (x r) (hopt.1.1 r), fun l => hμ0 _,
    fun l => by simpa [constraintMap] using hcs (.inl l), hle, heq,
    fun f' hf' => ?_⟩
  have hν : 0 ≤ ∑ s, μ (.inr (.inr (.inr s))) * f' s :=
    Finset.sum_nonneg fun s _ => mul_nonneg (hμ0 _) (hf'.1 s)
  rw [hsched f', hsched f, Finset.sum_eq_zero fun s _ => hcs_s s, hlam]
  linarith [mul_le_mul_of_nonneg_left hf'.2 (hμ0 (.inr (.inl ())))]

/-- Existence of a wireless KKT primal-dual optimal triple `(x, f, p)` when every route is
nonempty, capacities are nonnegative, and utilities are differentiable on `[0, ∞)`
([OzdaglarSrikant2007], §22.1, Eqs. (22.16)–(22.20), pp. 577–578). -/
theorem exists_isWirelessKKT [Fintype R] [Fintype L] [Fintype S] [DecidableEq L]
    (hroute : ∀ r, (W.route r).Nonempty) (hcap : ∀ l, 0 ≤ W.capacity l)
    (hdiff : ∀ r, DifferentiableOn ℝ (W.utility r) (Ici 0)) :
    ∃ x f p, W.IsWirelessKKT x f p ∧ W.IsWirelessOptimum x f := by
  let K := {z : R ⊕ S → ℝ |
    W.constraintMap z ≤ (Sum.elim 0 (Sum.elim 1 0) : L ⊕ Unit ⊕ (R ⊕ S) → ℝ)}
  have hfeas : ∀ z ∈ K, W.IsWirelessFeasible (z ∘ Sum.inl) (z ∘ Sum.inr) := fun z hz =>
    W.isWirelessFeasible_iff_constraintMap_le.2 (by rwa [Sum.elim_comp_inl_inr])
  have hK : IsCompact K := by
    refine (isCompact_univ_pi fun i => isCompact_Icc (a := 0)
      (b := Sum.elim (fun r => ∑ l ∈ W.route r, W.capacity l) 1 i)).of_isClosed_subset
      (isClosed_le W.constraintMap.continuous_of_finiteDimensional continuous_const)
      fun z hz => ?_
    obtain ⟨hx0, hf, hload⟩ := hfeas z hz
    rintro (r | s) -
    · exact ⟨hx0 r, W.le_sum_capacity_of_linkLoad_le hroute hcap hx0
        (fun l => (hload l).trans (W.scheduledCapacity_le_capacity hcap hf l)) r⟩
    · exact ⟨hf.1 s, (Finset.single_le_sum (fun s' _ => hf.1 s') (Finset.mem_univ s)).trans hf.2⟩
  obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn (f := fun z => W.welfare (z ∘ Sum.inl))
    ⟨0, by simp [K, Pi.le_def]⟩ <| continuousOn_finsetSum _ fun r _ =>
      (hdiff r).continuousOn.comp (continuous_apply (Sum.inl r)).continuousOn
        fun z hz => (hfeas z hz).1 r
  have hopt : W.IsWirelessOptimum (z ∘ Sum.inl) (z ∘ Sum.inr) := ⟨hfeas z hz, fun x' f' h' =>
    hmax (show Sum.elim x' f' ∈ K from W.isWirelessFeasible_iff_constraintMap_le.1 h')⟩
  obtain ⟨p, hkkt⟩ := hopt.exists_isWirelessKKT hdiff
  exact ⟨_, _, p, hkkt, hopt⟩

private theorem wireless_lyapunov_integrand_le [Fintype R] [Fintype L] [Fintype S]
    [DecidableEq L] {x xStar : R → ℝ} {f fStar : S → ℝ} {p pStar : L → ℝ}
    (hkkt : W.IsWirelessKKT xStar fStar pStar)
    (hp : ∀ l, 0 ≤ p l) (hf_dist : IsScheduleDist f)
    (hf_max : ∀ f', IsScheduleDist f' →
      ∑ l, p l * W.scheduledCapacity f' l ≤ ∑ l, p l * W.scheduledCapacity f l) :
    ∑ l, (p l - pStar l) * projDrift (W.linkLoad x l - W.scheduledCapacity f l) (p l) ≤
      ∑ r, (W.routePrice p r - W.routePrice pStar r) * (x r - xStar r) := by
  have hsched_term : ∑ l, (p l - pStar l) *
      (W.scheduledCapacity fStar l - W.scheduledCapacity f l) ≤ 0 := by
    have hsplit : ∑ l, (p l - pStar l) *
        (W.scheduledCapacity fStar l - W.scheduledCapacity f l) =
        (∑ l, p l * W.scheduledCapacity fStar l - ∑ l, p l * W.scheduledCapacity f l) +
        (∑ l, pStar l * W.scheduledCapacity f l -
          ∑ l, pStar l * W.scheduledCapacity fStar l) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [hsplit]
    linarith [hf_max fStar hkkt.feasible.2.1, hkkt.schedule_opt f hf_dist]
  have hcs_term : ∑ l, (p l - pStar l) *
      (W.linkLoad xStar l - W.scheduledCapacity fStar l) ≤ 0 := by
    refine Finset.sum_nonpos fun l _ => ?_
    have h1 : p l * (W.linkLoad xStar l - W.scheduledCapacity fStar l) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hp l) (sub_nonpos.mpr (hkkt.feasible.2.2 l))
    linarith [hkkt.comp_slack l]
  calc ∑ l, (p l - pStar l) *
          projDrift (W.linkLoad x l - W.scheduledCapacity f l) (p l)
      ≤ ∑ l, (p l - pStar l) * (W.linkLoad x l - W.scheduledCapacity f l) :=
        Finset.sum_le_sum fun l _ => mul_projDrift_le (hp l) (hkkt.price_nonneg l)
    _ = (∑ l, (p l - pStar l) * (W.linkLoad x l - W.linkLoad xStar l)) +
        (∑ l, (p l - pStar l) * (W.linkLoad xStar l - W.scheduledCapacity fStar l)) +
        (∑ l, (p l - pStar l) * (W.scheduledCapacity fStar l - W.scheduledCapacity f l)) := by
          simp only [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun l _ => by ring
    _ ≤ ∑ l, (p l - pStar l) * (W.linkLoad x l - W.linkLoad xStar l) := by linarith
    _ = ∑ r, (W.routePrice p r - W.routePrice pStar r) * (x r - xStar r) :=
        (W.toNetworkUtilityModel.sum_routePrice_sub_mul_eq_sum_price_sub_mul_linkLoad
          p pStar x xStar).symm

/-- **Wireless integral Lyapunov drift inequality under relaxed Max-Weight scheduling**
([OzdaglarSrikant2007], §22.1, Eq. (22.21), p. 578): along any trajectory of the Carathéodory
integral model with relaxed Max-Weight scheduling (`IsWirelessDualTrajectory`) with locally
integrable rates `x`, where `f s` is a supplied maximizing fractional schedule allocation
(`IsScheduleDist`) at each `s ∈ [a, b]` (rather than choosing a single maximizing schedule at
each instant as on p. 578; admitting a Filippov sliding-mode interpretation),
`lyapunov pStar (p b) - lyapunov pStar (p a)` is bounded above by
`∫ s in a..b, ∑ r, (q_r(s) - q*_r) (x_r(s) - x*_r)`. This statement does not identify its
solutions with the Filippov regularization of a single-schedule controller, establish trajectory
existence, or provide the source's approximate distributed scheduler. -/
theorem IsWirelessDualTrajectory.lyapunov_sub_le_integral [Fintype R] [Fintype L] [Fintype S]
    [DecidableEq L] {W : WirelessNetworkModel R L S}
    {x : ℝ → R → ℝ} {f : ℝ → S → ℝ} {p : ℝ → L → ℝ}
    (htraj : W.IsWirelessDualTrajectory x f p)
    {xStar : R → ℝ} {fStar : S → ℝ} {pStar : L → ℝ}
    (hkkt : W.IsWirelessKKT xStar fStar pStar)
    {a b : ℝ} (ha : a ∈ Ici (0 : ℝ)) (hab : a ≤ b)
    (hf_dist : ∀ s ∈ Icc a b, IsScheduleDist (f s))
    (hf_max : ∀ s ∈ Icc a b, ∀ f', IsScheduleDist f' →
      ∑ l, p s l * W.scheduledCapacity f' l ≤ ∑ l, p s l * W.scheduledCapacity (f s) l)
    (hx_int : ∀ r, IntervalIntegrable (fun s => x s r) volume a b) :
    lyapunov pStar (p b) - lyapunov pStar (p a) ≤
      ∫ s in a..b, ∑ r, (W.routePrice (p s) r - W.routePrice pStar r) * (x s r - xStar r) :=
  W.toNetworkUtilityModel.lyapunov_sub_le_integral_of_pointwise ha hab htraj.2 hx_int fun s hs =>
    W.wireless_lyapunov_integrand_le hkkt (htraj.1 s (ha.trans hs.1)) (hf_dist s hs) (hf_max s hs)

/-- **Lyapunov stability of wireless dual congestion control with relaxed Max-Weight scheduling**
([OzdaglarSrikant2007], §22.1, Eqs. (22.15), (22.21), p. 578): `lyapunov pStar ∘ p` is
nonincreasing on `[0, ∞)` along any trajectory of the Carathéodory integral model with relaxed
Max-Weight scheduling (`IsWirelessDualTrajectory`, taking a supplied maximizing fractional
schedule allocation `IsScheduleDist` at each instant rather than choosing a single maximizing
schedule as on p. 578; admitting a Filippov sliding-mode interpretation) under myopic
price-taking rate control. This statement does not identify its solutions with the Filippov
regularization of a single-schedule controller, establish trajectory existence, or provide the
source's approximate distributed scheduler. -/
theorem IsWirelessDualTrajectory.antitoneOn_lyapunov_of_myopic [Fintype R] [Fintype L] [Fintype S]
    [DecidableEq L] {W : WirelessNetworkModel R L S}
    {x : ℝ → R → ℝ} {f : ℝ → S → ℝ} {p : ℝ → L → ℝ}
    {xStar : R → ℝ} {fStar : S → ℝ} {pStar : L → ℝ}
    (hU : ∀ r, IsAdmissibleUtility (W.utility r))
    (hkkt : W.IsWirelessKKT xStar fStar pStar)
    (htraj : W.IsWirelessDualTrajectory x f p)
    (hf_dist : ∀ t ∈ Ici (0 : ℝ), IsScheduleDist (f t))
    (hf_max : ∀ t ∈ Ici (0 : ℝ), ∀ f', IsScheduleDist f' →
      ∑ l, p t l * W.scheduledCapacity f' l ≤ ∑ l, p t l * W.scheduledCapacity (f t) l)
    (hx0 : ∀ t ∈ Ici (0 : ℝ), ∀ r, 0 ≤ x t r)
    (hctrl_le : ∀ t ∈ Ici (0 : ℝ), ∀ r,
      derivWithin (W.utility r) (Ici 0) (x t r) ≤ W.routePrice (p t) r)
    (hctrl_eq : ∀ t ∈ Ici (0 : ℝ), ∀ r,
      0 < x t r → derivWithin (W.utility r) (Ici 0) (x t r) = W.routePrice (p t) r) :
    AntitoneOn (fun t => lyapunov pStar (p t)) (Ici 0) :=
  antitoneOn_lyapunov_of_pointwise_nonpos htraj.2 fun t ht =>
    (W.wireless_lyapunov_integrand_le hkkt (htraj.1 t ht) (hf_dist t ht) (hf_max t ht)).trans <|
      Finset.sum_nonpos fun r _ =>
        let h := NetworkUtilityModel.myopic_rate_term_le (hU r) (hx0 t ht r) (hkkt.feasible.1 r)
          (hctrl_le t ht r) (hctrl_eq t ht r) (hkkt.deriv_le r) (hkkt.deriv_eq_of_pos r)
        h.1.trans h.2

/-- **Global asymptotic convergence of wireless dual congestion control with relaxed Max-Weight
scheduling** ([OzdaglarSrikant2007], §22.1, Eqs. (22.15), (22.21), p. 578): for strictly concave
admissible utilities, any trajectory of the Carathéodory integral model with relaxed Max-Weight
scheduling (`IsWirelessDualTrajectory`, taking a supplied maximizing fractional schedule
allocation `IsScheduleDist` at each instant rather than choosing a single maximizing schedule as
on p. 578; admitting a Filippov sliding-mode interpretation) under myopic price-taking rate
control (`U'_r(x_r) ≤ q_r` with equality at `0 < x_r`) satisfies global rate convergence
`x(t) → x*`, route-price convergence `q_r(t) → q*_r` for every route with `0 < x*_r`, and under
`0 < x*` and full row rank (`Function.Injective W.routePrice`) link-price convergence
`p(t) → p*`. This statement does not identify its solutions with the Filippov regularization of
a single-schedule controller, establish trajectory existence, or provide the source's approximate
distributed scheduler. -/
theorem IsWirelessDualTrajectory.tendsto_of_myopic [Fintype R] [Fintype L] [Fintype S]
    [DecidableEq L] {W : WirelessNetworkModel R L S}
    {x : ℝ → R → ℝ} {f : ℝ → S → ℝ} {p : ℝ → L → ℝ}
    {xStar : R → ℝ} {fStar : S → ℝ} {pStar : L → ℝ}
    (hcap : ∀ l, 0 ≤ W.capacity l)
    (hU : ∀ r, IsAdmissibleUtility (W.utility r))
    (hstrict : ∀ r, StrictConcaveOn ℝ (Ici 0) (W.utility r))
    (hkkt : W.IsWirelessKKT xStar fStar pStar)
    (htraj : W.IsWirelessDualTrajectory x f p)
    (hf_dist : ∀ t ∈ Ici (0 : ℝ), IsScheduleDist (f t))
    (hf_max : ∀ t ∈ Ici (0 : ℝ), ∀ f', IsScheduleDist f' →
      ∑ l, p t l * W.scheduledCapacity f' l ≤ ∑ l, p t l * W.scheduledCapacity (f t) l)
    (hx0 : ∀ t ∈ Ici (0 : ℝ), ∀ r, 0 ≤ x t r)
    (hctrl_le : ∀ t ∈ Ici (0 : ℝ), ∀ r,
      derivWithin (W.utility r) (Ici 0) (x t r) ≤ W.routePrice (p t) r)
    (hctrl_eq : ∀ t ∈ Ici (0 : ℝ), ∀ r,
      0 < x t r → derivWithin (W.utility r) (Ici 0) (x t r) = W.routePrice (p t) r) :
    Tendsto x atTop (𝓝 xStar) ∧
      (∀ r, 0 < xStar r →
        Tendsto (fun t => W.routePrice (p t) r) atTop (𝓝 (W.routePrice pStar r))) ∧
      ((∀ r, 0 < xStar r) → Function.Injective W.routePrice → Tendsto p atTop (𝓝 pStar)) :=
  W.toNetworkUtilityModel.tendsto_of_myopic_drift hU hstrict hkkt.feasible.1 hkkt.deriv_le
    hkkt.deriv_eq_of_pos htraj.2
    (fun t ht l => ⟨W.scheduledCapacity_nonneg hcap (hf_dist t ht) l,
      W.scheduledCapacity_le_capacity hcap (hf_dist t ht) l⟩)
    hx0 hctrl_le hctrl_eq
    fun t ht => W.wireless_lyapunov_integrand_le hkkt (htraj.1 t ht) (hf_dist t ht) (hf_max t ht)

end WirelessNetworkModel

end Cslib.GameTheory
