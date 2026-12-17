/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Congestion.Nonatomic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
import CslibFrontier.Foundations.Data.Finset.ApplyUpdate
import CslibFrontier.Foundations.Data.Finset.SumAveraging
import CslibFrontier.Foundations.MeasureTheory.Integral.IntervalPrimitive
import CslibFrontier.Foundations.Topology.NonnegSumCompact
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Priced Wardrop equilibria, Pigovian tolls, and monopoly efficiency

In a communication network with congestion externalities and per-unit bandwidth prices `p i`,
nonatomic end users route up to `d` units of flow across parallel links `Link` along paths of
minimum effective cost `latency i (x i) + p i`, declining to transmit when the minimum effective
cost exceeds their reservation utility `R` ([Ozdaglar and Srikant, Section 22.2.2,
Eq. (22.22), p. 581][OzdaglarSrikant2007]).

When all `d` units are routed, a priced Wardrop equilibrium coincides with an ordinary Wardrop
equilibrium of `Cslib.GameTheory.NonatomicCongestionGame` under effective latencies
`latency i · + p i`. Minimizing Beckmann's convex potential over the compact feasible simplex
yields existence of a priced Wardrop equilibrium for every price vector and continuous latency
family.

For smooth convex nondecreasing latencies with `latency i 0 = 0`:

1. **Pigovian marginal-congestion pricing** ([Ozdaglar and Srikant, Section 22.2.2, Eq. (22.24),
   p. 581][OzdaglarSrikant2007]): charging `pigovianPrice latencyDeriv xS i = xS i *
   latencyDeriv i (xS i)` decentralizes every social-surplus-maximizing flow `xS` (whether full or
   partial demand is routed).
2. **Monopoly efficiency** ([Ozdaglar and Srikant, Section 22.2.3, p. 582][OzdaglarSrikant2007];
   [Acemoglu and Ozdaglar, Proposition 3.2, p. 7][AcemogluOzdaglar2007MOR]): a flow vector `x` is
   supported by a two-stage Monopoly Equilibrium `(p, x)` if and only if `x` maximizes social
   surplus, and at every Monopoly Equilibrium active links charge `p i = R - latency i (x i)`,
   extracting all consumer surplus.

## Main definitions

* `Cslib.GameTheory.pricedParallelCongestionGame`: parallel-link `NonatomicCongestionGame` with
  effective latencies `latency i u + p i`.
* `Cslib.GameTheory.IsFeasiblePricedFlow`, `IsPricedWardrop`: feasible flows with elastic cutoff at
  demand `d` and priced Wardrop equilibria ([OzdaglarSrikant2007], Eq. (22.22), p. 581).
* `Cslib.GameTheory.socialSurplus`, `consumerSurplus`, `monopolyProfit`, `IsSocialOptimum`:
  welfare and revenue functionals ([OzdaglarSrikant2007], Eqs. (22.23), (22.25), pp. 581–582).
* `Cslib.GameTheory.SmoothConvexLatencies`: standard regularity bundle (zero latency at zero flow,
  monotone, convex, differentiable on `[0, ∞)`).
* `Cslib.GameTheory.pigovianPrice`: marginal-congestion toll `x i * latencyDeriv i (x i)`.
* `Cslib.GameTheory.IsMonopolyEquilibrium`: two-stage Monopoly Equilibrium ([OzdaglarSrikant2007],
  Section 22.2.3, p. 582; [AcemogluOzdaglar2007MOR], Definition 3.1, p. 7).

## Main results

* `Cslib.GameTheory.isPricedWardrop_iff_isWardrop_of_sum_eq`: equivalence with
  `NonatomicCongestionGame.IsWardrop` when full demand `d` is routed.
* `Cslib.GameTheory.exists_isPricedWardrop`: existence of a priced Wardrop equilibrium for
  continuous latencies.
* `Cslib.GameTheory.exists_isSocialOptimum`: existence of a social-surplus-maximizing flow.
* `Cslib.GameTheory.SmoothConvexLatencies.isSocialOptimum_iff_kkt`: first-order KKT
  characterization of social optima.
* `Cslib.GameTheory.IsPricedWardrop.eq_of_strictMonoOn`: uniqueness of priced Wardrop equilibria
  under strictly increasing latencies.
* `Cslib.GameTheory.SmoothConvexLatencies.isPricedWardrop_pigovianPrice`: Pigovian
  marginal-congestion tolls decentralize social optima ([OzdaglarSrikant2007],
  Eq. (22.24), p. 581).
* `Cslib.GameTheory.IsMonopolyEquilibrium.price_eq_sub_latency`,
  `Cslib.GameTheory.IsMonopolyEquilibrium.consumerSurplus_eq_zero`,
  `Cslib.GameTheory.exists_isMonopolyEquilibrium_iff_isSocialOptimum`: Acemoglu–Ozdaglar monopoly
  efficiency and full surplus extraction ([AcemogluOzdaglar2007MOR], Proposition 3.2, p. 7).

## References

* [AcemogluOzdaglar2007MOR]
* [OzdaglarSrikant2007]
-/

public section

namespace Cslib.GameTheory

section Definitions

/-- The single-commodity parallel-link `NonatomicCongestionGame` routing `d` units of traffic across
`Link` under effective latencies `latency i u + p i`. -/
@[expose] def pricedParallelCongestionGame {Link : Type*} (d : ℝ) (latency : Link → ℝ → ℝ)
    (p : Link → ℝ) : NonatomicCongestionGame Unit Link Link where
  commodity _ := ()
  resources i := {i}
  rate _ := d
  latency i u := latency i u + p i

variable {Link : Type*} [Fintype Link]

@[simp]
theorem edgeFlow_pricedParallelCongestionGame [DecidableEq Link] (d : ℝ) (latency : Link → ℝ → ℝ)
    (p f : Link → ℝ) (i : Link) :
    (pricedParallelCongestionGame d latency p).edgeFlow f i = f i := by
  simp only [pricedParallelCongestionGame, NonatomicCongestionGame.edgeFlow,
    Finset.mem_singleton, Finset.sum_filter]
  simp

@[simp]
theorem pathLatency_pricedParallelCongestionGame [DecidableEq Link] (d : ℝ)
    (latency : Link → ℝ → ℝ) (p f : Link → ℝ) (i : Link) :
    (pricedParallelCongestionGame d latency p).pathLatency f i = latency i (f i) + p i := by
  simp only [NonatomicCongestionGame.pathLatency, edgeFlow_pricedParallelCongestionGame]
  simp [pricedParallelCongestionGame]

/-- A link flow `x` is **feasible** up to total demand `d` when link flows are nonnegative and sum
to at most `d`. -/
@[expose] def IsFeasiblePricedFlow (d : ℝ) (x : Link → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ d

/-- A **priced Wardrop equilibrium** at price vector `p` with demand `d` and reservation utility `R`
([Ozdaglar and Srikant, Section 22.2.2, Eq. (22.22), p. 581][OzdaglarSrikant2007]): active links
minimize effective cost `latency i (x i) + p i`, never exceed `R`, and route all `d` units whenever
some link has effective cost strictly below `R`. -/
@[expose] def IsPricedWardrop (d R : ℝ) (latency : Link → ℝ → ℝ) (p x : Link → ℝ) : Prop :=
  IsFeasiblePricedFlow d x ∧
    (∀ i j, 0 < x i → latency i (x i) + p i ≤ latency j (x j) + p j) ∧
    (∀ i, 0 < x i → latency i (x i) + p i ≤ R) ∧
    ((∃ j, latency j (x j) + p j < R) → ∑ i, x i = d)

namespace IsPricedWardrop

variable {d R : ℝ} {latency : Link → ℝ → ℝ} {p x : Link → ℝ}
  (h : IsPricedWardrop d R latency p x)

include h

theorem feasible : IsFeasiblePricedFlow d x := h.1

theorem flow_nonneg : ∀ i, 0 ≤ x i := h.1.1

theorem sum_le_demand : ∑ i, x i ≤ d := h.1.2

theorem used_le : ∀ i j, 0 < x i → latency i (x i) + p i ≤ latency j (x j) + p j :=
  h.2.1

theorem used_le_reservation : ∀ i, 0 < x i → latency i (x i) + p i ≤ R := h.2.2.1

theorem saturated : (∃ j, latency j (x j) + p j < R) → ∑ i, x i = d := h.2.2.2

end IsPricedWardrop

/-- **Social surplus** `∑ i, (R - latency i (x i)) * x i` ([Ozdaglar and Srikant, Eq. (22.25),
p. 582][OzdaglarSrikant2007]). -/
@[expose] def socialSurplus (R : ℝ) (latency : Link → ℝ → ℝ) (x : Link → ℝ) : ℝ :=
  ∑ i, (R - latency i (x i)) * x i

/-- **Consumer surplus** `∑ i, (R - latency i (x i) - p i) * x i` ([Ozdaglar and Srikant,
Section 22.2.1, Footnote 3, p. 580][OzdaglarSrikant2007]; [Acemoglu and Ozdaglar, Section 3,
p. 8][AcemogluOzdaglar2007MOR]). -/
@[expose] def consumerSurplus (R : ℝ) (latency : Link → ℝ → ℝ) (p x : Link → ℝ) : ℝ :=
  ∑ i, (R - latency i (x i) - p i) * x i

/-- Total **monopoly profit** `∑ i, p i * x i` across all links ([Ozdaglar and Srikant,
Section 22.2.3, p. 582][OzdaglarSrikant2007]). -/
@[expose] def monopolyProfit (p x : Link → ℝ) : ℝ :=
  ∑ i, p i * x i

/-- A flow `xS` is a **social optimum** if it maximizes `socialSurplus R latency` over feasible
flows ([Ozdaglar and Srikant, Eq. (22.23), p. 581][OzdaglarSrikant2007]). -/
@[expose] def IsSocialOptimum (d R : ℝ) (latency : Link → ℝ → ℝ) (xS : Link → ℝ) : Prop :=
  IsFeasiblePricedFlow d xS ∧
    ∀ y, IsFeasiblePricedFlow d y → socialSurplus R latency y ≤ socialSurplus R latency xS

/-- **Pigovian marginal-congestion price** `x i * latencyDeriv i (x i)` ([Ozdaglar and Srikant,
Section 22.2.2, Eq. (22.24), p. 581][OzdaglarSrikant2007]). -/
@[expose] def pigovianPrice (latencyDeriv : Link → ℝ → ℝ) (x : Link → ℝ) (i : Link) : ℝ :=
  x i * latencyDeriv i (x i)

/-- A **Monopoly Equilibrium** `(p, x)` of the two-stage dynamic pricing-congestion game ([Ozdaglar
and Srikant, Section 22.2.3, p. 582][OzdaglarSrikant2007]; [Acemoglu and Ozdaglar, Definition 3.1,
p. 7][AcemogluOzdaglar2007MOR]): prices and flows are nonnegative, `x` is a priced Wardrop
equilibrium at `p`, and no nonnegative price vector `p'` and equilibrium flow `x'` at `p'` yields
strictly higher monopoly profit. -/
@[expose] def IsMonopolyEquilibrium (d R : ℝ) (latency : Link → ℝ → ℝ) (p x : Link → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧
    IsPricedWardrop d R latency p x ∧
    ∀ p' x', (∀ i, 0 ≤ p' i) → IsPricedWardrop d R latency p' x' →
      monopolyProfit p' x' ≤ monopolyProfit p x

/-- Standard smoothness, monotonicity, convexity, and zero-base-delay assumptions on link latency
functions ([Ozdaglar and Srikant, Section 22.2.2, p. 581][OzdaglarSrikant2007]). -/
structure SmoothConvexLatencies {Link : Type*} (latency latencyDeriv : Link → ℝ → ℝ) : Prop where
  zero_at_zero : ∀ i, latency i 0 = 0
  monotoneOn : ∀ i, MonotoneOn (latency i) (Set.Ici 0)
  convexOn : ∀ i, ConvexOn ℝ (Set.Ici 0) (latency i)
  hasDerivAt : ∀ i x, 0 ≤ x → HasDerivAt (latency i) (latencyDeriv i x) x

end Definitions

section BasicProperties

variable {Link : Type*} [Fintype Link]

/-- Adding `t` units of flow to link `i` increases total flow by `t`. -/
theorem sum_update_add_eq [DecidableEq Link] (x : Link → ℝ) (i : Link) (t : ℝ) :
    ∑ k, Function.update x i (x i + t) k = (∑ k, x k) + t := by
  rw [Finset.sum_apply_update_of_mem (Finset.mem_univ i) (fun _ u => u) x,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  ring

/-- Adding `t ≥ 0` units of flow to link `j` preserves feasibility when `(∑ k, x k) + t ≤ d`. -/
theorem isFeasiblePricedFlow_update_add [DecidableEq Link] {d : ℝ} {x : Link → ℝ}
    (hx : IsFeasiblePricedFlow d x) {j : Link} {t : ℝ} (ht0 : 0 ≤ t)
    (htd : (∑ k, x k) + t ≤ d) :
    IsFeasiblePricedFlow d (Function.update x j (x j + t)) := by
  refine ⟨fun k => ?_, (sum_update_add_eq x j t).trans_le htd⟩
  by_cases hkj : k = j
  · subst hkj
    simp only [Function.update_self]
    linarith [hx.1 k]
  · simp only [Function.update_of_ne hkj]
    exact hx.1 k

/-- Splitting a filtered sum at `i` when `f` and `g` agree on all other elements satisfying
`own`. -/
theorem sum_filter_eq_add_erase [DecidableEq Link] (own : Link → Prop) [DecidablePred own]
    {i : Link} (hi : own i) (f g : Link → ℝ) (hfg : ∀ m, own m → m ≠ i → f m = g m) :
    ∑ m with own m, f m = f i + ∑ m ∈ (Finset.univ.filter own).erase i, g m := by
  have hmem : i ∈ Finset.univ.filter own := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  rw [← Finset.add_sum_erase _ _ hmem]
  congr 1
  exact Finset.sum_congr rfl fun m hm =>
    hfg m (Finset.mem_filter.mp (Finset.mem_erase.mp hm).2).2 (Finset.mem_erase.mp hm).1

/-- Redistributing signed steps `step q` across `q ∈ S` (`i ∉ S`) balanced by `-∑ q ∈ S, step q` on
link `i`. -/
@[expose] def flowShift {ι : Type*} [DecidableEq ι] (i : ι) (S : Finset ι) (step x : ι → ℝ)
    (k : ι) : ℝ :=
  if k = i then x i - ∑ q ∈ S, step q else if k ∈ S then x k + step k else x k

/-- `flowShift` preserves total network flow whenever `i ∉ S`. -/
theorem sum_flowShift_eq [DecidableEq Link] {i : Link} {S : Finset Link} (hi : i ∉ S)
    (step x : Link → ℝ) :
    ∑ k, flowShift i S step x k = ∑ k, x k := by
  have h1 : ∀ k, flowShift i S step x k =
      x k + (if k = i then -∑ q ∈ S, step q else if k ∈ S then step k else 0) := fun k => by
    by_cases hki : k = i
    · subst hki
      simp only [flowShift, ↓reduceIte]
      ring
    · by_cases hkS : k ∈ S <;> simp [flowShift, hki, hkS]
  have hzero : ∑ k : Link, (if k = i then -∑ q ∈ S, step q else if k ∈ S then step k else 0) =
      0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have hrest : ∑ k ∈ Finset.univ.erase i,
        (if k = i then -∑ q ∈ S, step q else if k ∈ S then step k else 0) =
        ∑ q ∈ S, step q := by
      rw [← Finset.sum_subset (fun q hq => Finset.mem_erase.mpr
        ⟨fun (h : q = i) => hi (h ▸ hq), Finset.mem_univ q⟩)]
      · exact Finset.sum_congr rfl fun q hq => by
          have hne : q ≠ i := fun h => hi (h ▸ hq)
          simp [hne, hq]
      · intro k hk hkS
        simp [(Finset.mem_erase.mp hk).1, hkS]
    rw [hrest]
    ring
  simp [h1, Finset.sum_add_distrib, hzero]

/-- `flowShift` preserves coordinatewise nonnegativity when `∑ q ∈ S, step q ≤ x i` and
`0 ≤ x q + step q` on `S`. -/
theorem nonneg_flowShift {ι : Type*} [DecidableEq ι] {i : ι} {S : Finset ι} {step x : ι → ℝ}
    (hx : ∀ k, 0 ≤ x k) (hi : ∑ q ∈ S, step q ≤ x i) (hS : ∀ q ∈ S, 0 ≤ x q + step q)
    (k : ι) :
    0 ≤ flowShift i S step x k := by
  simp only [flowShift]
  split_ifs with hki hkS
  · linarith
  · exact hS k hkS
  · exact hx k

/-- Shifting `t ∈ [0, x i]` units of flow from link `i` to `j` preserves coordinatewise
nonnegativity. -/
theorem nonneg_update_sub_add {ι : Type*} [DecidableEq ι] {x : ι → ℝ} (hx : ∀ k, 0 ≤ x k)
    {i j : ι} {t : ℝ} (ht0 : 0 ≤ t) (hti : t ≤ x i) (k : ι) :
    0 ≤ Function.update (Function.update x i (x i - t)) j (x j + t) k := by
  simp only [Function.update_apply]
  split_ifs <;> linarith [hx k, hx j]

/-- Social surplus decomposes into consumer surplus plus monopoly profit. -/
theorem socialSurplus_eq_consumerSurplus_add_monopolyProfit (R : ℝ) (latency : Link → ℝ → ℝ)
    (p x : Link → ℝ) :
    socialSurplus R latency x = consumerSurplus R latency p x + monopolyProfit p x := by
  simp only [socialSurplus, consumerSurplus, monopolyProfit, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- When full demand `d` is routed and active links satisfy the reservation ceiling `R`, priced
Wardrop equilibrium coincides with `NonatomicCongestionGame.IsWardrop` under effective latencies
`latency i u + p i`. -/
theorem isPricedWardrop_iff_isWardrop_of_sum_eq [DecidableEq Link] {d R : ℝ}
    {latency : Link → ℝ → ℝ} {p x : Link → ℝ} (hsum : ∑ i, x i = d)
    (hR : ∀ i, 0 < x i → latency i (x i) + p i ≤ R) :
    IsPricedWardrop d R latency p x ↔
      (pricedParallelCongestionGame d latency p).IsWardrop x := by
  constructor
  · intro hw
    refine ⟨⟨hw.1.1, fun k => ?_⟩, fun i j _ hi => ?_⟩
    · cases k
      simpa [pricedParallelCongestionGame] using hsum
    · simpa using hw.2.1 i j hi
  · intro hw
    refine ⟨⟨hw.1.1, hsum.le⟩, fun i j hi => ?_, hR, fun _ => hsum⟩
    simpa using hw.2 i j rfl hi

/-- A feasible flow with uniform effective cost `K ≤ R` is a priced Wardrop flow, provided it
routes full demand whenever `K < R`. -/
theorem isPricedWardrop_of_effectiveCost_eq {d R K : ℝ} {latency : Link → ℝ → ℝ}
    {p x : Link → ℝ} (hx : IsFeasiblePricedFlow d x)
    (hcost : ∀ k, latency k (x k) + p k = K) (hKR : K ≤ R) (hd : K < R → ∑ k, x k = d) :
    IsPricedWardrop d R latency p x :=
  ⟨hx, fun a b _ => ((hcost a).trans (hcost b).symm).le, fun a _ => (hcost a).trans_le hKR,
    fun ⟨a, ha⟩ => hd ((hcost a).symm.trans_lt ha)⟩

/-- Any two links carrying positive flow at a priced Wardrop equilibrium have equal effective
cost. -/
theorem IsPricedWardrop.effectiveCost_eq_of_pos {d R : ℝ} {latency : Link → ℝ → ℝ}
    {p x : Link → ℝ} (hw : IsPricedWardrop d R latency p x) {i j : Link}
    (hi : 0 < x i) (hj : 0 < x j) :
    latency i (x i) + p i = latency j (x j) + p j :=
  le_antisymm (hw.2.1 i j hi) (hw.2.1 j i hj)

/-- If total routed flow is strictly less than demand `d`, every link's effective cost at a priced
Wardrop equilibrium is at least `R`. -/
theorem IsPricedWardrop.le_effectiveCost_of_sum_lt {d R : ℝ} {latency : Link → ℝ → ℝ}
    {p x : Link → ℝ} (hw : IsPricedWardrop d R latency p x) (hlt : ∑ i, x i < d) (j : Link) :
    R ≤ latency j (x j) + p j := by
  by_contra h
  exact hlt.ne (hw.2.2.2 ⟨j, lt_of_not_ge h⟩)

/-- If total routed flow is strictly less than demand `d`, every active link at a priced Wardrop
equilibrium has effective cost equal to `R`. -/
theorem IsPricedWardrop.effectiveCost_eq_R_of_sum_lt {d R : ℝ} {latency : Link → ℝ → ℝ}
    {p x : Link → ℝ} (hw : IsPricedWardrop d R latency p x) (hlt : ∑ i, x i < d) {i : Link}
    (hi : 0 < x i) :
    latency i (x i) + p i = R :=
  le_antisymm (hw.2.2.1 i hi) (hw.le_effectiveCost_of_sum_lt hlt i)

/-- Consumer surplus is nonnegative at any priced Wardrop equilibrium. -/
theorem IsPricedWardrop.consumerSurplus_nonneg {d R : ℝ} {latency : Link → ℝ → ℝ} {p x : Link → ℝ}
    (hw : IsPricedWardrop d R latency p x) :
    0 ≤ consumerSurplus R latency p x := by
  refine Finset.sum_nonneg fun i _ => ?_
  rcases (hw.1.1 i).eq_or_lt with hxi | hxi
  · simp [← hxi]
  · have hsub : 0 ≤ R - latency i (x i) - p i := by linarith [hw.2.2.1 i hxi]
    exact mul_nonneg hsub hxi.le

/-- Social surplus is nonnegative at any priced Wardrop equilibrium with nonnegative prices. -/
theorem IsPricedWardrop.socialSurplus_nonneg {d R : ℝ} {latency : Link → ℝ → ℝ} {p x : Link → ℝ}
    (hw : IsPricedWardrop d R latency p x) (hp : ∀ i, 0 ≤ p i) :
    0 ≤ socialSurplus R latency x := by
  rw [socialSurplus_eq_consumerSurplus_add_monopolyProfit R latency p x]
  exact add_nonneg hw.consumerSurplus_nonneg
    (Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hw.1.1 i))

/-- **Uniqueness of priced Wardrop equilibrium** for strictly increasing latencies on `[0, ∞)`:
if every `latency i` is strictly monotone on `[0, ∞)`, any two priced Wardrop flows at the same
price vector `p` coincide. -/
theorem IsPricedWardrop.eq_of_strictMonoOn {d R : ℝ} {latency : Link → ℝ → ℝ}
    (hmono : ∀ i, StrictMonoOn (latency i) (Set.Ici 0)) {p x y : Link → ℝ}
    (hx : IsPricedWardrop d R latency p x) (hy : IsPricedWardrop d R latency p y) :
    x = y := by
  have hsum_le : ∀ {a b : Link → ℝ},
      IsPricedWardrop d R latency p a → IsPricedWardrop d R latency p b →
        ∑ i, a i ≤ ∑ i, b i := by
    intro a b ha hb
    by_contra hgt
    push Not at hgt
    have hlt_d : ∑ i, b i < d := hgt.trans_le ha.1.2
    have hex : ∃ k, b k < a k := by
      by_contra hall
      push Not at hall
      exact hgt.not_ge (Finset.sum_le_sum fun k _ => hall k)
    obtain ⟨k, hbk⟩ := hex
    have hak_pos : 0 < a k := (hb.1.1 k).trans_lt hbk
    have hR_le : R ≤ latency k (b k) + p k := hb.le_effectiveCost_of_sum_lt hlt_d k
    have hle_R : latency k (a k) + p k ≤ R := ha.2.2.1 k hak_pos
    have hlat_lt : latency k (b k) < latency k (a k) := hmono k (hb.1.1 k) (ha.1.1 k) hbk
    linarith
  have hsum_eq : ∑ i, x i = ∑ i, y i := le_antisymm (hsum_le hx hy) (hsum_le hy hx)
  by_contra hne
  have hex_lt : ∃ i, x i < y i := by
    by_contra hall
    push Not at hall
    have hge : ∀ i, y i ≤ x i := fun i => hall i
    have heq_all : ∀ i, y i = x i := fun i => by
      by_contra hne_i
      have hlt_i : y i < x i := lt_of_le_of_ne (hge i) hne_i
      have hsum_lt : ∑ k, y k < ∑ k, x k :=
        Finset.sum_lt_sum (fun k _ => hge k) ⟨i, Finset.mem_univ i, hlt_i⟩
      linarith
    exact hne (funext fun i => (heq_all i).symm)
  have hex_gt : ∃ j, y j < x j := by
    by_contra hall
    push Not at hall
    have hle : ∀ j, x j ≤ y j := fun j => hall j
    obtain ⟨i, hi⟩ := hex_lt
    have hsum_lt : ∑ k, x k < ∑ k, y k :=
      Finset.sum_lt_sum (fun k _ => hle k) ⟨i, Finset.mem_univ i, hi⟩
    linarith
  obtain ⟨i, hi⟩ := hex_lt
  obtain ⟨j, hj⟩ := hex_gt
  have hyi_pos : 0 < y i := (hx.1.1 i).trans_lt hi
  have hxj_pos : 0 < x j := (hy.1.1 j).trans_lt hj
  have h1 : latency i (y i) + p i ≤ latency j (y j) + p j := hy.2.1 i j hyi_pos
  have h2 : latency j (x j) + p j ≤ latency i (x i) + p i := hx.2.1 j i hxj_pos
  have h3 : latency i (x i) < latency i (y i) := hmono i (hx.1.1 i) (hy.1.1 i) hi
  have h4 : latency j (y j) < latency j (x j) := hmono j (hy.1.1 j) (hx.1.1 j) hj
  linarith

/-- If link `i₀` has zero latency at unit flow and all link latencies are nonnegative on `[0, ∞)`,
then routing the entire unit demand on `i₀` is a social optimum for `d = 1`, `R = 1` with social
surplus `1`. -/
theorem isSocialOptimum_unit_zero [DecidableEq Link] {latency : Link → ℝ → ℝ} (i₀ : Link)
    (hzero : latency i₀ 1 = 0) (hnn : ∀ i u, 0 ≤ u → 0 ≤ latency i u) :
    IsSocialOptimum 1 1 latency (fun i => if i = i₀ then 1 else 0) ∧
      socialSurplus 1 latency (fun i => if i = i₀ then 1 else 0) = 1 := by
  have hval : socialSurplus 1 latency (fun i => if i = i₀ then 1 else 0) = 1 := by
    simp [socialSurplus, hzero]
  refine ⟨⟨⟨fun i => by by_cases hi : i = i₀ <;> simp [hi], by simp⟩, fun y hy => ?_⟩, hval⟩
  rw [hval]
  exact (Finset.sum_le_sum fun i _ => by
    nlinarith [hnn i (y i) (hy.1 i), hy.1 i]).trans hy.2

end BasicProperties

namespace SmoothConvexLatencies

variable {Link : Type*} {latency latencyDeriv : Link → ℝ → ℝ}

theorem latency_nonneg (h : SmoothConvexLatencies latency latencyDeriv) (i : Link) {x : ℝ}
    (hx : 0 ≤ x) : 0 ≤ latency i x := by
  rw [← h.zero_at_zero i]
  exact h.monotoneOn i (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx

theorem continuousOn (h : SmoothConvexLatencies latency latencyDeriv) (i : Link) :
    ContinuousOn (latency i) (Set.Ici 0) :=
  fun x hx => (h.hasDerivAt i x hx).continuousAt.continuousWithinAt

theorem latencyDeriv_nonneg (h : SmoothConvexLatencies latency latencyDeriv) (i : Link) {x : ℝ}
    (hx : 0 ≤ x) : 0 ≤ latencyDeriv i x := by
  have hnotMem : x ∉ Set.Ioi x := lt_irrefl x
  have hslope : Filter.Tendsto (slope (latency i) x) (nhdsWithin x (Set.Ioi x))
      (nhds (latencyDeriv i x)) :=
    (hasDerivWithinAt_iff_tendsto_slope' hnotMem).mp (h.hasDerivAt i x hx).hasDerivWithinAt
  refine ge_of_tendsto hslope ?_
  rw [eventually_nhdsWithin_iff]
  filter_upwards with t ht
  rw [Set.mem_Ioi] at ht
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (h.monotoneOn i hx (hx.trans ht.le) ht.le)) (sub_pos.mpr ht).le

/-- First-order supporting-hyperplane inequality for a smooth convex latency function on
`[0, ∞)`. -/
theorem add_deriv_mul_le (h : SmoothConvexLatencies latency latencyDeriv) (i : Link) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    latency i x + latencyDeriv i x * (y - x) ≤ latency i y := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hslope := (h.convexOn i).le_slope_of_hasDerivAt hx hy hxy (h.hasDerivAt i x hx)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hxy)] at hslope
    linarith
  · simp
  · have hslope := (h.convexOn i).slope_le_of_hasDerivAt hy hx hyx (h.hasDerivAt i x hx)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hyx)] at hslope
    linarith

/-- Convexity and `latency i 0 = 0` imply `latency i x ≤ x * latencyDeriv i x` for `x ≥ 0`. -/
theorem latency_le_mul_deriv (h : SmoothConvexLatencies latency latencyDeriv) (i : Link) {x : ℝ}
    (hx : 0 ≤ x) :
    latency i x ≤ x * latencyDeriv i x := by
  have h0 := h.add_deriv_mul_le i hx le_rfl
  rw [h.zero_at_zero i] at h0
  linarith

/-- If `latency i x > 0` for `x ≥ 0`, then both `x > 0` and `latencyDeriv i x > 0`. -/
theorem deriv_pos_of_latency_pos (h : SmoothConvexLatencies latency latencyDeriv) (i : Link)
    {x : ℝ} (hx : 0 ≤ x) (hpos : 0 < latency i x) :
    0 < x ∧ 0 < latencyDeriv i x := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    linarith [h.zero_at_zero i]
  have hxpos : 0 < x := lt_of_le_of_ne hx hx0.symm
  have hle := h.latency_le_mul_deriv i hx
  exact ⟨hxpos, pos_of_mul_pos_right (lt_of_lt_of_le hpos hle) hx⟩

/-- Concavity inequality for single-link social surplus `(R - latency i y) * y`. -/
theorem term_surplus_le_add_marginal (h : SmoothConvexLatencies latency latencyDeriv) (R : ℝ)
    (i : Link) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (R - latency i y) * y ≤
      (R - latency i x) * x + (R - latency i x - x * latencyDeriv i x) * (y - x) := by
  have htan := h.add_deriv_mul_le i hx hy
  have hd := h.latencyDeriv_nonneg i hx
  have hmul : y * (latency i x + latencyDeriv i x * (y - x)) ≤ y * latency i y :=
    mul_le_mul_of_nonneg_left htan hy
  have hsq : 0 ≤ latencyDeriv i x * (y - x) ^ 2 := mul_nonneg hd (sq_nonneg _)
  nlinarith

/-- Nonnegative linear latencies `fun i u => a i * u` satisfy `SmoothConvexLatencies` with
constant derivatives `fun i _ => a i`. -/
theorem linear {a : Link → ℝ} (ha : ∀ i, 0 ≤ a i) :
    SmoothConvexLatencies (fun i u => a i * u) (fun i _ => a i) where
  zero_at_zero i := mul_zero (a i)
  monotoneOn i _ _ _ _ hab := mul_le_mul_of_nonneg_left hab (ha i)
  convexOn i :=
    ⟨convex_Ici 0, fun _ _ _ _ _ _ _ _ _ => by
      simp only [smul_eq_mul]
      linarith⟩
  hasDerivAt i x _ := by simpa only [mul_one] using (hasDerivAt_id' x).const_mul (a i)

end SmoothConvexLatencies

section ExistenceAndPigou

variable {Link : Type*} [Fintype Link]

/-- The set `{x : Link → ℝ | IsFeasiblePricedFlow d x}` of feasible priced flows is compact. -/
theorem isCompact_feasiblePricedFlows {d : ℝ} :
    IsCompact {x : Link → ℝ | IsFeasiblePricedFlow d x} :=
  isCompact_nonneg_sum_le d

/-- A one-sided derivative inequality along `t ∈ (0, δ)` implies `0 ≤ g'`. -/
theorem nonneg_of_hasDerivAt_of_forall_pos {g : ℝ → ℝ} {g' δ : ℝ} (hδ : 0 < δ)
    (hd : HasDerivAt g g' 0) (hle : ∀ t, 0 < t → t < δ → g 0 ≤ g t) :
    0 ≤ g' := by
  have hnotMem : (0 : ℝ) ∉ Set.Ioi (0 : ℝ) := lt_irrefl 0
  have hslope : Filter.Tendsto (slope g 0) (nhdsWithin 0 (Set.Ioi 0)) (nhds g') :=
    (hasDerivWithinAt_iff_tendsto_slope' hnotMem).mp hd.hasDerivWithinAt
  refine ge_of_tendsto hslope ?_
  rw [eventually_nhdsWithin_iff]
  filter_upwards [eventually_lt_nhds hδ] with t ht1 ht2
  rw [Set.mem_Ioi] at ht2
  rw [slope_def_field, sub_zero]
  exact div_nonneg (sub_nonneg.mpr (hle t ht2 ht1)) ht2.le

/-- First-order necessary conditions for minimizing a differentiable objective `F : (Link → ℝ) → ℝ`
with directional derivative `∑ k, g k * v k` over elastic feasible priced flows
`IsFeasiblePricedFlow d`. -/
theorem firstOrder_of_isMinOn_feasiblePricedFlow_of_hasDerivAt {d : ℝ} {F : (Link → ℝ) → ℝ}
    {g x : Link → ℝ} (hx : IsFeasiblePricedFlow d x)
    (hmin : ∀ y, IsFeasiblePricedFlow d y → F x ≤ F y)
    (hd : ∀ v : Link → ℝ, HasDerivAt (fun t : ℝ => F (x + t • v)) (∑ k, g k * v k) 0) :
    (∀ i j, 0 < x i → g i ≤ g j) ∧
      (∀ i, 0 < x i → g i ≤ 0) ∧
      (∑ k, x k < d → ∀ j, 0 ≤ g j) := by
  classical
  have hpert {i j : Link} {a b δ : ℝ} (hδ : 0 < δ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hi : δ * b ≤ x i)
      (hsum : (∑ k, x k) + δ * (a - b) ≤ d) : 0 ≤ a * g j - b * g i := by
    let v : Link → ℝ := a • Pi.single j 1 - b • Pi.single i 1
    have h0 := nonneg_of_hasDerivAt_of_forall_pos hδ (hd v) fun t ht0 htδ => by
      simpa only [zero_smul, add_zero] using hmin (x + t • v)
        ⟨fun k => by
          have hxk := hx.1 k
          simp only [v, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
          split_ifs <;> subst_vars <;> nlinarith,
        by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum,
            show ∑ k, v k = a - b by simp [v, Finset.sum_sub_distrib, ← Finset.mul_sum]]
          nlinarith [hx.2]⟩
    have hdot : ∑ k, g k * v k = a * g j - b * g i := by
      simp [v, mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_comm]
    linarith
  refine ⟨fun i j hi => ?_, fun i hi => ?_, fun hlt j => ?_⟩
  · linarith [hpert (i := i) (j := j) (a := 1) (b := 1) hi zero_le_one zero_le_one (by linarith)
      (by linarith [hx.2])]
  · linarith [hpert (i := i) (j := i) (a := 0) (b := 1) hi le_rfl zero_le_one (by linarith)
      (by linarith [hx.2])]
  · linarith [hpert (i := j) (j := j) (a := 1) (b := 0) (sub_pos.mpr hlt) zero_le_one le_rfl
      (by linarith [hx.1 j]) (by linarith)]

/-- First-order necessary conditions for minimizing a separable differentiable objective
`∑ k, f k (y k)` over elastic feasible priced flows `IsFeasiblePricedFlow d`. -/
private theorem firstOrder_of_isMinOn_feasiblePricedFlow {d : ℝ} {f : Link → ℝ → ℝ}
    {f' x : Link → ℝ} (hx : IsFeasiblePricedFlow d x)
    (hmin : ∀ y, IsFeasiblePricedFlow d y → ∑ k, f k (x k) ≤ ∑ k, f k (y k))
    (hd : ∀ k, HasDerivAt (f k) (f' k) (x k)) :
    (∀ i j, 0 < x i → f' i ≤ f' j) ∧
      (∀ i, 0 < x i → f' i ≤ 0) ∧
      (∑ k, x k < d → ∀ j, 0 ≤ f' j) :=
  firstOrder_of_isMinOn_feasiblePricedFlow_of_hasDerivAt (F := fun y => ∑ k, f k (y k)) hx hmin
    fun v => HasDerivAt.fun_sum fun k _ => by
      simpa only [zero_mul, add_zero, one_mul, Function.comp_def, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] using
        (by simpa using hd k : HasDerivAt (f k) (f' k) (x k + 0 * v k)).comp 0
          (((hasDerivAt_id' (0 : ℝ)).mul_const (v k)).const_add (x k))

/-- **Existence of a priced Wardrop equilibrium** via Beckmann's convex potential: for any `0 ≤ d`,
reservation utility `R`, price vector `p`, and latencies continuous on `[0, ∞)`, there exists a
priced Wardrop equilibrium `x`. -/
theorem exists_isPricedWardrop {d R : ℝ} {latency : Link → ℝ → ℝ}
    (hl : ∀ i, ContinuousOn (latency i) (Set.Ici 0)) (hd : 0 ≤ d) (p : Link → ℝ) :
    ∃ x, IsPricedWardrop d R latency p x := by
  let potTerm : Link → ℝ → ℝ := fun i u =>
    (∫ t in (0 : ℝ)..u, latency i (max 0 t)) + (p i - R) * u
  have hpotDeriv : ∀ i u, HasDerivAt (potTerm i) (latency i (max 0 u) + (p i - R)) u :=
    fun i u => (MeasureTheory.hasDerivAt_integral_comp_max_zero (hl i) u).add
      (by simpa only [mul_one] using (hasDerivAt_id' u).const_mul (p i - R))
  have hpotCont : Continuous (fun x : Link → ℝ => ∑ i, potTerm i (x i)) :=
    continuous_finsetSum Finset.univ fun i _ =>
      (continuous_iff_continuousAt.mpr fun u => (hpotDeriv i u).continuousAt).comp
        (continuous_apply i)
  obtain ⟨x, hxFeas, hxMin⟩ :=
    (isCompact_feasiblePricedFlows (d := d)).exists_isMinOn ⟨0, fun _ => le_rfl, by simp [hd]⟩
      hpotCont.continuousOn
  obtain ⟨h1, h2, h3⟩ := firstOrder_of_isMinOn_feasiblePricedFlow hxFeas (fun y hy => hxMin hy)
    (f' := fun k => latency k (x k) + (p k - R))
    fun k => by simpa only [max_eq_right (hxFeas.1 k)] using hpotDeriv k (x k)
  exact ⟨x, hxFeas, fun i j hi => by linarith [h1 i j hi], fun i hi => by linarith [h2 i hi],
    fun ⟨j, hj⟩ => hxFeas.2.eq_of_not_lt fun hlt => by linarith [h3 hlt j]⟩

/-- **Existence of a social optimum** for continuous latency functions on `[0, ∞)` and `0 ≤ d`. -/
theorem exists_isSocialOptimum {d R : ℝ} {latency : Link → ℝ → ℝ}
    (hl : ∀ i, ContinuousOn (latency i) (Set.Ici 0)) (hd : 0 ≤ d) :
    ∃ xS, IsSocialOptimum d R latency xS := by
  have hcont :
      ContinuousOn (socialSurplus R latency) {x : Link → ℝ | IsFeasiblePricedFlow d x} := by
    refine continuousOn_finsetSum Finset.univ fun i _ => ?_
    have hi : ContinuousOn (fun x : Link → ℝ => latency i (x i))
        {x : Link → ℝ | IsFeasiblePricedFlow d x} :=
      (hl i).comp (continuous_apply i).continuousOn fun x hx => hx.1 i
    exact (continuousOn_const.sub hi).mul (continuous_apply i).continuousOn
  have hne : ({x : Link → ℝ | IsFeasiblePricedFlow d x}).Nonempty :=
    ⟨0, fun _ => le_rfl, by simp [hd]⟩
  obtain ⟨xS, hxS, hmax⟩ := isCompact_feasiblePricedFlows.exists_isMaxOn hne hcont
  exact ⟨xS, hxS, fun y hy => hmax hy⟩

private theorem hasDerivAt_surplusTerm {Link : Type*} {latency latencyDeriv : Link → ℝ → ℝ}
    (h : SmoothConvexLatencies latency latencyDeriv) (R : ℝ) (k : Link) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (fun w => (R - latency k w) * w)
      (R - latency k u - u * latencyDeriv k u) u := by
  have hd : HasDerivAt (fun w => R - latency k w) (0 - latencyDeriv k u) u :=
    (hasDerivAt_const u R).sub (h.hasDerivAt k u hu)
  have hm : HasDerivAt (fun w => (R - latency k w) * w)
      ((0 - latencyDeriv k u) * u + (R - latency k u) * 1) u :=
    hd.mul (hasDerivAt_id' u)
  convert hm using 1
  ring

/-- **First-order KKT characterization of social optima** ([Acemoglu and Ozdaglar, Eq. (7),
p. 7][AcemogluOzdaglar2007MOR]): for smooth convex latencies, a feasible flow `xS` maximizes social
surplus if and only if there exists a multiplier `μ ≥ 0` with `μ * (d - ∑ i, xS i) = 0` such that
marginal social benefit `R - latency i (xS i) - xS i * latencyDeriv i (xS i)` equals `μ` on active
links and is at most `μ` on all links. -/
theorem SmoothConvexLatencies.isSocialOptimum_iff_kkt {d R : ℝ}
    {latency latencyDeriv : Link → ℝ → ℝ} (h : SmoothConvexLatencies latency latencyDeriv)
    {xS : Link → ℝ} :
    IsSocialOptimum d R latency xS ↔
      IsFeasiblePricedFlow d xS ∧
        ∃ μ : ℝ, 0 ≤ μ ∧ μ * (d - ∑ i, xS i) = 0 ∧
          (∀ i, R - latency i (xS i) - xS i * latencyDeriv i (xS i) ≤ μ) ∧
          (∀ i, 0 < xS i → R - latency i (xS i) - xS i * latencyDeriv i (xS i) = μ) := by
  constructor
  · intro hopt
    refine ⟨hopt.1, ?_⟩
    obtain ⟨hswap, hdec, hinc⟩ := firstOrder_of_isMinOn_feasiblePricedFlow hopt.1
      (f := fun k u => -((R - latency k u) * u))
      (fun y hy => by simpa [socialSurplus] using neg_le_neg (hopt.2 y hy))
      fun k => (hasDerivAt_surplusTerm h R k (hopt.1.1 k)).neg
    rcases hopt.1.2.lt_or_eq with hlt | hsum_eq
    · refine ⟨0, le_rfl, by ring, fun j => by linarith [hinc hlt j],
        fun i hi => by linarith [hinc hlt i, hdec i hi]⟩
    · rcases em (∃ i₀, 0 < xS i₀) with ⟨i₀, hi₀⟩ | hpos
      · refine ⟨R - latency i₀ (xS i₀) - xS i₀ * latencyDeriv i₀ (xS i₀),
          by linarith [hdec i₀ hi₀], by simp [hsum_eq],
          fun j => by linarith [hswap i₀ j hi₀],
          fun i hi => by linarith [hswap i₀ i hi₀, hswap i i₀ hi]⟩
      · have hx0 (i : Link) : xS i = 0 :=
          le_antisymm (not_lt.mp fun hi => hpos ⟨i, hi⟩) (hopt.1.1 i)
        refine ⟨max 0 R, le_max_left _ _, by simp [hsum_eq],
          fun i => by simp [hx0 i, h.zero_at_zero i],
          fun i hi => absurd hi (by linarith [hx0 i])⟩
  · rintro ⟨hfeas, μ, hμ0, hcomp, hle, heq⟩
    refine ⟨hfeas, fun y hy => ?_⟩
    have hsum_term : socialSurplus R latency y ≤
        socialSurplus R latency xS +
          ∑ i, (R - latency i (xS i) - xS i * latencyDeriv i (xS i)) * (y i - xS i) := by
      simp only [socialSurplus, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => h.term_surplus_le_add_marginal R i (hfeas.1 i) (hy.1 i)
    have hsum_μ : ∑ i, (R - latency i (xS i) - xS i * latencyDeriv i (xS i)) * (y i - xS i) ≤
        μ * ((∑ i, y i) - ∑ i, xS i) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rcases (hfeas.1 i).eq_or_lt with hxi | hxi
      · rw [← hxi, sub_zero]
        exact mul_le_mul_of_nonneg_right (hxi ▸ hle i) (hy.1 i)
      · rw [heq i hxi]
    linarith [mul_nonpos_of_nonneg_of_nonpos hμ0 (sub_nonpos.mpr hy.2)]

/-- **Pigovian marginal-congestion decentralization** ([Ozdaglar and Srikant, Section 22.2.2,
Eq. (22.24), p. 581][OzdaglarSrikant2007]): for smooth convex latencies, every social optimum `xS`
(whether routing full or partial demand) is a priced Wardrop equilibrium under
`pigovianPrice latencyDeriv xS`. -/
theorem SmoothConvexLatencies.isPricedWardrop_pigovianPrice {d R : ℝ}
    {latency latencyDeriv : Link → ℝ → ℝ} (h : SmoothConvexLatencies latency latencyDeriv)
    {xS : Link → ℝ} (hopt : IsSocialOptimum d R latency xS) :
    IsPricedWardrop d R latency (pigovianPrice latencyDeriv xS) xS := by
  obtain ⟨hfeas, μ, hμ0, hcomp, hle, heq⟩ := h.isSocialOptimum_iff_kkt.mp hopt
  refine ⟨hfeas, fun i j hi => ?_, fun i hi => ?_, fun ⟨j, hj⟩ => ?_⟩
  · simp only [pigovianPrice]
    linarith [heq i hi, hle j]
  · simp only [pigovianPrice]
    linarith [heq i hi]
  · simp only [pigovianPrice] at hj
    have hμ_pos : 0 < μ := by linarith [hle j]
    linarith [(mul_eq_zero.mp hcomp).resolve_left hμ_pos.ne']

end ExistenceAndPigou

section MonopolyEfficiency

variable {Link : Type*} [Fintype Link]

/-- At any Monopoly Equilibrium `(p, x)` under nonnegative zero-flow latencies `0 ≤ latency k 0`,
every link carrying positive flow sets effective cost equal to the reservation utility `R`, i.e.
`p i = R - latency i (x i)` ([Acemoglu and Ozdaglar, Proposition 3.2,
p. 7][AcemogluOzdaglar2007MOR]). -/
theorem IsMonopolyEquilibrium.price_eq_sub_latency {d R : ℝ} {latency : Link → ℝ → ℝ}
    {p x : Link → ℝ} (hme : IsMonopolyEquilibrium d R latency p x)
    (hlat0 : ∀ k, 0 ≤ latency k 0) {i : Link} (hi : 0 < x i) :
    p i = R - latency i (x i) := by
  classical
  obtain ⟨hp, hw, hmax⟩ := hme
  have hle : latency i (x i) + p i ≤ R := hw.2.2.1 i hi
  by_contra hne
  have hlt : latency i (x i) + p i < R := lt_of_le_of_ne hle fun heq => hne (by linarith)
  let p' : Link → ℝ := fun k => if 0 < x k then R - latency k (x k) else max (p k) R
  have hp'0 : ∀ k, 0 ≤ p' k := by
    intro k
    simp only [p']
    split_ifs with hxk
    · have hk := hw.2.2.1 k hxk
      linarith [hp k]
    · exact (hp k).trans (le_max_left _ _)
  have hp'Pos : ∀ k, 0 < x k → p' k = R - latency k (x k) := fun k hxk => by
    simp only [p', hxk, ↓reduceIte]
  have hw' : IsPricedWardrop d R latency p' x := by
    refine ⟨hw.1, fun a b ha => ?_, fun a ha => ?_, fun ⟨j, hj⟩ => ?_⟩
    · rw [hp'Pos a ha]
      simp only [p']
      split_ifs with hb
      · linarith
      · have hx0 : x b = 0 := le_antisymm (not_lt.mp hb) (hw.1.1 b)
        rw [hx0]
        linarith [hlat0 b, le_max_right (p b) R]
    · rw [hp'Pos a ha]
      linarith
    · exfalso
      simp only [p'] at hj
      split_ifs at hj with hjx
      · linarith
      · have hx0 : x j = 0 := le_antisymm (not_lt.mp hjx) (hw.1.1 j)
        rw [hx0] at hj
        linarith [hlat0 j, le_max_right (p j) R]
  have hprof_lt : monopolyProfit p x < monopolyProfit p' x := by
    refine Finset.sum_lt_sum (fun k _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · rcases (hw.1.1 k).eq_or_lt with hxk | hxk
      · simp [← hxk]
      · rw [hp'Pos k hxk]
        have hk := hw.2.2.1 k hxk
        nlinarith
    · rw [hp'Pos i hi]
      nlinarith
  linarith [hmax p' x hp'0 hw']

/-- At any Monopoly Equilibrium under `0 ≤ latency k 0`, consumer surplus is zero: the monopolist
extracts the entire social surplus ([Acemoglu and Ozdaglar, Section 3,
p. 8][AcemogluOzdaglar2007MOR]). -/
theorem IsMonopolyEquilibrium.consumerSurplus_eq_zero {d R : ℝ} {latency : Link → ℝ → ℝ}
    {p x : Link → ℝ} (hme : IsMonopolyEquilibrium d R latency p x)
    (hlat0 : ∀ k, 0 ≤ latency k 0) :
    consumerSurplus R latency p x = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases (hme.2.1.flow_nonneg i).eq_or_lt with hxi | hxi
  · simp [← hxi]
  · rw [hme.price_eq_sub_latency hlat0 hxi]
    ring

/-- At any Monopoly Equilibrium under `0 ≤ latency k 0`, monopoly profit equals social surplus. -/
theorem IsMonopolyEquilibrium.monopolyProfit_eq_socialSurplus {d R : ℝ} {latency : Link → ℝ → ℝ}
    {p x : Link → ℝ} (hme : IsMonopolyEquilibrium d R latency p x)
    (hlat0 : ∀ k, 0 ≤ latency k 0) :
    monopolyProfit p x = socialSurplus R latency x := by
  rw [socialSurplus_eq_consumerSurplus_add_monopolyProfit R latency p x,
    hme.consumerSurplus_eq_zero hlat0, zero_add]

/-- **Monopoly Equilibrium Efficiency** ([Ozdaglar and Srikant, Section 22.2.3,
p. 582][OzdaglarSrikant2007]; [Acemoglu and Ozdaglar, Proposition 3.2,
p. 7][AcemogluOzdaglar2007MOR]): for nonnegative reservation utility `0 ≤ R` and latencies with
`latency i 0 = 0`, a flow vector `x` is the flow at some Monopoly Equilibrium `(p, x)` if and only
if `x` is a social optimum. -/
theorem exists_isMonopolyEquilibrium_iff_isSocialOptimum {d R : ℝ} {latency : Link → ℝ → ℝ}
    (hR : 0 ≤ R) (hzero : ∀ i, latency i 0 = 0) {x : Link → ℝ} :
    (∃ p, IsMonopolyEquilibrium d R latency p x) ↔ IsSocialOptimum d R latency x := by
  classical
  have hlat0 : ∀ k, 0 ≤ latency k 0 := fun k => by rw [hzero k]
  constructor
  · rintro ⟨p, hme⟩
    refine ⟨hme.2.1.1, fun y hy => ?_⟩
    let yPos : Link → ℝ := fun i => if latency i (y i) ≤ R then y i else 0
    have hyPosFeas : IsFeasiblePricedFlow d yPos := by
      refine ⟨fun i => ?_, ?_⟩
      · simp only [yPos]
        split_ifs <;> [exact hy.1 i; exact le_rfl]
      · refine (Finset.sum_le_sum fun i _ => ?_).trans hy.2
        simp only [yPos]
        split_ifs <;> [exact le_rfl; exact hy.1 i]
    let p' : Link → ℝ := fun i => R - latency i (yPos i)
    have hp'0 : ∀ i, 0 ≤ p' i := by
      intro i
      simp only [p', yPos]
      split_ifs with hle
      · linarith
      · simp [hzero i, hR]
    have hw' : IsPricedWardrop d R latency p' yPos := by
      refine ⟨hyPosFeas, fun i j _ => ?_, fun i _ => ?_, fun ⟨j, hj⟩ => ?_⟩
      · simp [p']
      · simp [p']
      · simp [p'] at hj
    have hsurp_le : socialSurplus R latency y ≤ monopolyProfit p' yPos := by
      simp only [socialSurplus, monopolyProfit, p']
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [yPos]
      split_ifs with hle
      · exact le_rfl
      · push Not at hle
        have hyi := hy.1 i
        nlinarith
    have hprof := hme.2.2 p' yPos hp'0 hw'
    rw [hme.monopolyProfit_eq_socialSurplus hlat0] at hprof
    exact hsurp_le.trans hprof
  · intro hopt
    have hlat_le : ∀ i, 0 < x i → latency i (x i) ≤ R := by
      intro i hi
      by_contra hgt
      push Not at hgt
      let y : Link → ℝ := Function.update x i 0
      have hyFeas : IsFeasiblePricedFlow d y := by
        refine ⟨fun k => ?_, ?_⟩
        · by_cases hki : k = i
          · subst hki
            simp [y]
          · simp [y, hki, hopt.1.1 k]
        · refine (Finset.sum_le_sum fun k _ => ?_).trans hopt.1.2
          by_cases hki : k = i
          · subst hki
            simp [y, hi.le]
          · simp [y, hki]
      have hstrict : socialSurplus R latency x < socialSurplus R latency y := by
        refine Finset.sum_lt_sum (fun k _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
        · by_cases hki : k = i
          · subst hki
            simp [y]
            nlinarith
          · simp [y, hki]
        · simp [y]
          nlinarith
      linarith [hopt.2 y hyFeas]
    let p : Link → ℝ := fun i => R - latency i (x i)
    have hp0 : ∀ i, 0 ≤ p i := by
      intro i
      rcases (hopt.1.1 i).eq_or_lt with hxi | hxi
      · simp [p, ← hxi, hzero i, hR]
      · linarith [hlat_le i hxi]
    have hw : IsPricedWardrop d R latency p x :=
      ⟨hopt.1, fun i j _ => by simp [p], fun i _ => by simp [p], fun ⟨j, hj⟩ => by simp [p] at hj⟩
    refine ⟨p, hp0, hw, fun p' x' _ hw' => ?_⟩
    have hprof_le : monopolyProfit p' x' ≤ socialSurplus R latency x' := by
      rw [socialSurplus_eq_consumerSurplus_add_monopolyProfit R latency p' x']
      linarith [hw'.consumerSurplus_nonneg]
    have hprof_eq : monopolyProfit p x = socialSurplus R latency x := by
      simp [monopolyProfit, socialSurplus, p]
    linarith [hopt.2 x' hw'.1]

end MonopolyEfficiency

section MarkupPerturbation

open Filter Topology

/-- Inverse-step lemma on `[0, r]`: if `g` is monotone and continuous on `[0, r]` with `g 0 = 0`,
`0 < r`, and `0 < μ ≤ g r`, then there exists `t ∈ (0, r]` with `g t = μ`; moreover `t < ε`
whenever `0 < ε ≤ r` and `μ < g ε`. -/
theorem exists_pos_step_eq_of_monotoneOn {g : ℝ → ℝ} {r μ : ℝ}
    (hr : 0 < r) (hμ0 : 0 < μ) (hmono : MonotoneOn g (Set.Icc 0 r))
    (hcont : ContinuousOn g (Set.Icc 0 r)) (hg0 : g 0 = 0) (hgr : μ ≤ g r) :
    ∃ t, 0 < t ∧ t ≤ r ∧ g t = μ ∧ ∀ ε, 0 < ε → ε ≤ r → μ < g ε → t < ε := by
  obtain ⟨t, htIcc, hteq⟩ := isPreconnected_Icc.intermediate_value₂ (g := fun _ => μ)
    ⟨le_rfl, hr.le⟩ ⟨hr.le, le_rfl⟩ hcont continuousOn_const (by linarith) hgr
  have ht0 : 0 < t := lt_of_le_of_ne htIcc.1 fun h0 => by
    subst h0
    linarith
  refine ⟨t, ht0, htIcc.2, hteq, fun ε hε hεr hμε => lt_of_not_ge fun hge =>
    hμε.not_ge (hteq ▸ hmono ⟨hε.le, hεr⟩ htIcc hge)⟩

/-- Rightward inverse-step lemma on `[0, ∞)`: if `f` is monotone and continuous on `[0, ∞)`, then
for `x ≥ 0` and `0 < μ ≤ f (x + 1) - f x` there exists `t ∈ (0, 1]` with `f (x + t) - f x = μ`;
moreover `t < ε` whenever `μ < f (x + ε) - f x`. -/
private theorem exists_pos_step_add_eq {f : ℝ → ℝ} (hmono : MonotoneOn f (Set.Ici 0))
    (hcont : ContinuousOn f (Set.Ici 0)) {x μ : ℝ} (hx : 0 ≤ x) (hμ0 : 0 < μ)
    (hμ1 : μ ≤ f (x + 1) - f x) :
    ∃ t, 0 < t ∧ t ≤ 1 ∧ f (x + t) - f x = μ ∧
      ∀ ε, 0 < ε → μ < f (x + ε) - f x → t < ε := by
  have hg_mono : MonotoneOn (fun t => f (x + t) - f x) (Set.Icc 0 1) := fun a ha b hb hab =>
    sub_le_sub_right
      (hmono (Set.mem_Ici.mpr (by linarith [ha.1])) (Set.mem_Ici.mpr (by linarith [hb.1]))
        (by linarith)) _
  have hg_cont : ContinuousOn (fun t => f (x + t) - f x) (Set.Icc 0 1) :=
    (hcont.comp (continuous_const.add continuous_id).continuousOn fun t ht =>
      Set.mem_Ici.mpr (by
        dsimp
        linarith [ht.1])).sub continuousOn_const
  obtain ⟨t, ht0, ht1, hteq, hsmall⟩ :=
    exists_pos_step_eq_of_monotoneOn one_pos hμ0 hg_mono hg_cont (by simp) hμ1
  exact ⟨t, ht0, ht1, hteq, fun ε hε hμε =>
    (le_or_gt ε 1).elim (fun hle => hsmall ε hε hle hμε) fun hgt => ht1.trans_lt hgt⟩

/-- Leftward inverse-step lemma on `[0, x]`: if `f` is monotone and continuous on `[0, ∞)` with
`f 0 = 0 < f x`, then for `0 < μ < f x` there exists `t ∈ (0, x)` with `f x - f (x - t) = μ`;
moreover `t < ε` whenever `0 < ε ≤ x` and `μ < f x - f (x - ε)`. -/
theorem exists_pos_step_sub_eq {f : ℝ → ℝ} (hzero : f 0 = 0) (hmono : MonotoneOn f (Set.Ici 0))
    (hcont : ContinuousOn f (Set.Ici 0)) {x μ : ℝ} (hx : 0 < x) (hμ0 : 0 < μ)
    (hμx : μ < f x) :
    ∃ t, 0 < t ∧ t < x ∧ f x - f (x - t) = μ ∧
      ∀ ε, 0 < ε → ε ≤ x → μ < f x - f (x - ε) → t < ε := by
  have hg_mono : MonotoneOn (fun t => f x - f (x - t)) (Set.Icc 0 x) := fun a ha b hb hab =>
    sub_le_sub_left
      (hmono (Set.mem_Ici.mpr (by linarith [hb.2])) (Set.mem_Ici.mpr (by linarith [ha.2]))
        (by linarith)) _
  have hg_cont : ContinuousOn (fun t => f x - f (x - t)) (Set.Icc 0 x) :=
    continuousOn_const.sub (hcont.comp (continuous_const.sub continuous_id).continuousOn fun t ht =>
      Set.mem_Ici.mpr (by linarith [ht.2]))
  obtain ⟨t, ht0, htx_le, hteq, hsmall⟩ := exists_pos_step_eq_of_monotoneOn hx hμ0 hg_mono hg_cont
    (by simp) (by simpa [hzero] using hμx.le)
  have htx : t < x := lt_of_le_of_ne htx_le fun htx_eq => by
    subst htx_eq
    simp [hzero] at hteq
    linarith
  exact ⟨t, ht0, htx, hteq, hsmall⟩

/-- Left-difference quotient inequality: if `g` has derivative `g'` at `x` and
`((g x - g (x - δ)) / δ) * (x - δ) ≤ B` holds for arbitrarily small `δ > 0`, then
`x * g' ≤ B`. -/
theorem mul_deriv_le_of_frequently {g : ℝ → ℝ} {x g' B : ℝ} (hd : HasDerivAt g g' x)
    (hstep : ∃ᶠ δ in 𝓝[>] 0, ((g x - g (x - δ)) / δ) * (x - δ) ≤ B) :
    x * g' ≤ B := by
  have hslope : Tendsto (fun δ => (g x - g (x - δ)) / δ) (𝓝[>] 0) (𝓝 g') :=
    (hd.tendsto_slope_zero_left.comp (by simpa using tendsto_neg_nhdsGT (a := (0 : ℝ)))).congr
      fun δ => by
        simp only [Function.comp_apply, smul_eq_mul, ← sub_eq_add_neg, inv_mul_eq_div, div_neg,
          ← neg_div, neg_sub]
  rw [mul_comm]
  exact le_of_tendsto_of_frequently (hslope.mul
    (((continuous_sub_left x).tendsto' 0 x (sub_zero x)).mono_left nhdsWithin_le_nhds)) hstep

/-- Left-difference quotient inequality: if `g` has derivative `g'` at `x > 0` and along every
tolerance `η > 0` there is a positive step `0 < δ < η` with `δ < x` satisfying
`((g x - g (x - δ)) / δ) * (x - δ) ≤ B`, then `x * g' ≤ B`. -/
theorem mul_deriv_le_of_forall_pos_sub {g : ℝ → ℝ} {x g' B : ℝ} (_hx : 0 < x)
    (hd : HasDerivAt g g' x)
    (hstep : ∀ η, 0 < η → ∃ δ, 0 < δ ∧ δ < η ∧ δ < x ∧
      ((g x - g (x - δ)) / δ) * (x - δ) ≤ B) :
    x * g' ≤ B :=
  mul_deriv_le_of_frequently hd <| (nhdsGT_basis 0).frequently_iff.2 fun η hη =>
    let ⟨δ, hδ0, hδη, _, hle⟩ := hstep η hη
    ⟨δ, ⟨hδ0, hδη⟩, hle⟩

/-- For a smooth convex latency with `latency i 0 = 0` and `0 < x`, `latency i x = 0` if and only
if `latencyDeriv i x = 0`. -/
theorem SmoothConvexLatencies.latency_eq_zero_iff_deriv_eq_zero {Link : Type*}
    {latency latencyDeriv : Link → ℝ → ℝ} (h : SmoothConvexLatencies latency latencyDeriv)
    (i : Link) {x : ℝ} (hx : 0 < x) :
    latency i x = 0 ↔ latencyDeriv i x = 0 := by
  constructor
  · intro hz
    have hmul : x * latencyDeriv i x ≤ 0 := by
      refine mul_deriv_le_of_forall_pos_sub hx (h.hasDerivAt i x hx.le) fun η hη => ?_
      let δ : ℝ := min η x / 2
      have hδ0 : 0 < δ := half_pos (lt_min hη hx)
      have hδlt : δ < min η x := half_lt_self (lt_min hη hx)
      have hδx : δ < x := hδlt.trans_le (min_le_right _ _)
      have h0 : latency i (x - δ) = 0 := le_antisymm
        ((h.monotoneOn i (Set.mem_Ici.mpr (by linarith)) hx.le (by linarith)).trans hz.le)
        (h.latency_nonneg i (by linarith))
      exact ⟨δ, hδ0, hδlt.trans_le (min_le_left _ _), hδx, by simp [hz, h0]⟩
    exact le_antisymm (nonpos_of_mul_nonpos_right hmul hx) (h.latencyDeriv_nonneg i hx.le)
  · intro hd0
    have hle := h.latency_le_mul_deriv i hx.le
    rw [hd0, mul_zero] at hle
    exact le_antisymm hle (h.latency_nonneg i hx.le)

/-- Strict decrease on `(0, x)` when `latency i x > 0`: by convexity and `latency i 0 = 0`,
`latency i (x - r) < latency i x` for every `0 < r < x`. -/
theorem SmoothConvexLatencies.latency_sub_lt_of_pos {Link : Type*}
    {latency latencyDeriv : Link → ℝ → ℝ} (h : SmoothConvexLatencies latency latencyDeriv)
    (i : Link) {x r : ℝ} (hr0 : 0 < r) (hrx : r < x) (hpos : 0 < latency i x) :
    latency i (x - r) < latency i x := by
  have hx : 0 < x := hr0.trans hrx
  have hsum : r / x + (x - r) / x = 1 := by rw [← add_div, add_sub_cancel, div_self hx.ne']
  have hconv := (h.convexOn i).2 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le)
    (div_nonneg hr0.le hx.le) (show 0 ≤ (x - r) / x from div_nonneg (by linarith) hx.le) hsum
  have hcomb : (r / x) • (0 : ℝ) + ((x - r) / x) • x = x - r := by
    simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hx.ne']
  rw [hcomb, h.zero_at_zero i, smul_eq_mul, mul_zero, zero_add, smul_eq_mul] at hconv
  linarith [mul_lt_mul_of_pos_right ((div_lt_one hx).mpr (show x - r < x by linarith)) hpos]

/-- Right-difference quotient inequality: if `g` has derivative `g'` at `x ≥ 0` and for every
`ε > 0` and `η > 0` there is `0 < δ < η` satisfying
`B ≤ ((g (x + δ) - g x) / δ) * (x + δ) + (C + ε)`, then `B ≤ x * g' + C`. -/
theorem le_mul_deriv_add_of_forall_pos_add {g : ℝ → ℝ} {x g' B C : ℝ}
    (hd : HasDerivAt g g' x)
    (hstep : ∀ ε η, 0 < ε → 0 < η → ∃ δ, 0 < δ ∧ δ < η ∧
      B ≤ ((g (x + δ) - g x) / δ) * (x + δ) + (C + ε)) :
    B ≤ x * g' + C := by
  by_contra hlt
  push Not at hlt
  have hlim := hd.tendsto_slope_zero_right.mul
    (((continuous_const.add continuous_id).tendsto' 0 x (add_zero x)).mono_left nhdsWithin_le_nhds)
  obtain ⟨η, hη, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hlim.eventually
    (eventually_lt_nhds (by linarith : g' * x < x * g' + (B - (x * g' + C)) / 2)))
  obtain ⟨δ, hδ0, hδη, hge⟩ := hstep ((B - (x * g' + C)) / 2) η (by linarith) hη
  have hlt_δ : δ⁻¹ • (g (x + δ) - g x) * (x + δ) < x * g' + (B - (x * g' + C)) / 2 :=
    hsub ⟨hδ0, hδη⟩
  rw [smul_eq_mul, inv_mul_eq_div] at hlt_δ
  linarith

/-- A positive function on a finite set admits a strictly positive strict lower bound. -/
theorem exists_pos_lt_finset {ι : Type*} (S : Finset ι) {f : ι → ℝ}
    (hf : ∀ q ∈ S, 0 < f q) : ∃ b > 0, ∀ q ∈ S, b < f q := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  · have hm : 0 < S.inf' hne f := (Finset.lt_inf'_iff hne).2 hf
    exact ⟨S.inf' hne f / 2, half_pos hm, fun q hq =>
      (half_lt_self hm).trans_le (Finset.inf'_le f hq)⟩

/-- For a finite set `S` of nonnegative-flow links whose monotone continuous latencies strictly
increase above `x q`, and any total-step budget `B > 0`, there is a margin `b > 0` such that every
latency rise `μ ∈ (0, b)` is realized by positive steps `step q > 0` with
`latency q (x q + step q) - latency q (x q) = μ` and total step `∑ q ∈ S, step q < B`. -/
theorem exists_add_steps_of_monotoneOn {Link : Type*} (S : Finset Link)
    {latency : Link → ℝ → ℝ} {x : Link → ℝ} (hx : ∀ q ∈ S, 0 ≤ x q)
    (hmono : ∀ q ∈ S, MonotoneOn (latency q) (Set.Ici 0))
    (hcont : ∀ q ∈ S, ContinuousOn (latency q) (Set.Ici 0))
    (hinc : ∀ q ∈ S, ∀ t > 0, latency q (x q) < latency q (x q + t)) {B : ℝ} (hB : 0 < B) :
    ∃ b > 0, ∀ μ, 0 < μ → μ < b →
      ∃ step : Link → ℝ,
        (∀ q ∈ S, 0 < step q ∧ latency q (x q + step q) - latency q (x q) = μ) ∧
        ∑ q ∈ S, step q < B := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun _ _ _ => ⟨0, by simp, by simpa using hB⟩⟩
  have hcard : 0 < (S.card : ℝ) := Nat.cast_pos.2 hne.card_pos
  let rStep : ℝ := min 1 (B / S.card)
  have hr_pos : 0 < rStep := lt_min one_pos (div_pos hB hcard)
  obtain ⟨b, hb, hb_lt⟩ := exists_pos_lt_finset S
    (f := fun q => latency q (x q + rStep) - latency q (x q)) fun q hq =>
      sub_pos.2 (hinc q hq rStep hr_pos)
  refine ⟨b, hb, fun μ hμ0 hμb => ?_⟩
  have hex : ∀ q ∈ S, ∃ t, 0 < t ∧ t < rStep ∧ latency q (x q + t) - latency q (x q) = μ := by
    intro q hq
    have hμr : μ < latency q (x q + rStep) - latency q (x q) := hμb.trans (hb_lt q hq)
    have hle1 := hmono q hq (Set.mem_Ici.mpr (by linarith [hx q hq]))
      (Set.mem_Ici.mpr (by linarith [hx q hq]))
      (show x q + rStep ≤ x q + 1 by linarith [min_le_left 1 (B / S.card)])
    obtain ⟨t, ht0, _, hteq, htsmall⟩ := exists_pos_step_add_eq
      (hmono q hq) (hcont q hq) (hx q hq) hμ0 (by linarith)
    exact ⟨t, ht0, htsmall rStep hr_pos hμr, hteq⟩
  choose! step hstep_pos hstep_lt hstep_eq using hex
  refine ⟨step, fun q hq => ⟨hstep_pos q hq, hstep_eq q hq⟩, ?_⟩
  exact (Finset.sum_lt_card_mul hne fun q hq =>
    (hstep_lt q hq).trans_le (min_le_right _ _)).trans_eq
    (mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hne.card_pos.ne'))

/-- Finitely many strict lower bounds `c < a q` (for `q` with `P q`), together with `c < R`, leave
a common positive margin `ε`. -/
private theorem exists_pos_margin {ι : Type*} [Finite ι] {P : ι → Prop} {a : ι → ℝ} {c R : ℝ}
    (hR : c < R) (ha : ∀ q, P q → c < a q) :
    ∃ ε > 0, c + ε < R ∧ ∀ q, P q → c + ε < a q := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨ε, hε, hlt⟩ := exists_pos_lt_finset (insert R ((Finset.univ.filter P).image a))
    (f := (· - c)) fun y hy => by
      rcases Finset.mem_insert.1 hy with rfl | hy
      · linarith
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
        linarith [ha q (Finset.mem_filter.1 hq).2]
  exact ⟨ε, hε, by linarith [hlt R (Finset.mem_insert_self _ _)], fun q hq => by
    linarith [hlt (a q) (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem a (Finset.mem_filter.2 ⟨Finset.mem_univ q, hq⟩)))]⟩

/-- **One perturbation of an owned link.** Let owned link `i` be active at the priced Wardrop flow
`x`, with effective cost `cStar`. Suppose `x'` lowers link `i` to `x i - Δ`, keeps the other owned
links, and leaves each competitor at a nonnegative flow whose effective cost is at least a new level
`c ∈ [cStar, R]`, with equality where the competitor is active. Pricing `i` at
`c - latency i (x i - Δ)` and raising every other owned price by `c - cStar` makes `x'` a priced
Wardrop flow, so a best response bounds the new revenue from `i` by its old revenue `p i * x i`. -/
private theorem revenue_le_of_shift {Link : Type*} [Fintype Link] {d R : ℝ}
    {latency : Link → ℝ → ℝ} {p x : Link → ℝ} (own : Link → Prop) [DecidablePred own] {i : Link}
    (hown_i : own i) (hp : ∀ k, 0 ≤ p k) (hw : IsPricedWardrop d R latency p x) (hxi : 0 < x i)
    (hmono_i : MonotoneOn (latency i) (Set.Ici 0))
    (hbest : ∀ p' x', (∀ k, 0 ≤ p' k) → (∀ q, ¬ own q → p' q = p q) →
      ((∃ m, own m ∧ p' m ≠ p m) ∨ x' i ≤ x i) →
      IsPricedWardrop d R latency p' x' →
      (∑ m with own m, p' m * x' m) ≤ ∑ m with own m, p m * x m)
    (c Δ : ℝ) (x' : Link → ℝ) (hc : latency i (x i) + p i ≤ c) (hcR : c ≤ R)
    (hΔ0 : 0 ≤ Δ) (hΔx : Δ ≤ x i) (hx'i : x' i = x i - Δ)
    (hx'own : ∀ k, own k → k ≠ i → x' k = x k)
    (hcomp : ∀ q, ¬ own q → 0 ≤ x' q ∧ c ≤ latency q (x' q) + p q ∧
      (0 < x' q → latency q (x' q) + p q = c))
    (hsum : ∑ k, x' k ≤ d) (hsumR : c < R → ∑ k, x' k = d) :
    (c - latency i (x i - Δ)) * (x i - Δ) ≤ p i * x i := by
  classical
  have hlat : latency i (x i - Δ) ≤ latency i (x i) :=
    hmono_i (Set.mem_Ici.2 (sub_nonneg.2 hΔx)) (Set.mem_Ici.2 hxi.le) (sub_le_self _ hΔ0)
  let p' : Link → ℝ := fun k => if k = i then c - latency i (x i - Δ)
    else if own k then p k + (c - (latency i (x i) + p i)) else p k
  have hcost : ∀ k, 0 ≤ x' k ∧ c ≤ latency k (x' k) + p' k ∧
      (0 < x' k → latency k (x' k) + p' k = c) := fun k => by
    by_cases hki : k = i
    · subst hki
      simp [p', hx'i, hΔx]
    by_cases hk : own k
    · simp only [p', hki, hk, hx'own k hk hki, ↓reduceIte]
      exact ⟨hw.1.1 k, by linarith [hw.2.1 i k hxi],
        fun hxk => by linarith [hw.effectiveCost_eq_of_pos hxk hxi]⟩
    · simpa only [p', hki, hk, ↓reduceIte] using hcomp k hk
  have hw' : IsPricedWardrop d R latency p' x' :=
    ⟨⟨fun k => (hcost k).1, hsum⟩, fun a b ha => ((hcost a).2.2 ha).trans_le (hcost b).2.1,
      fun a ha => ((hcost a).2.2 ha).trans_le hcR,
      fun ⟨j, hj⟩ => hsumR ((hcost j).2.1.trans_lt hj)⟩
  have hprof := hbest p' x'
    (fun k => by
      simp only [p']
      split_ifs <;> linarith [hp k, hp i])
    (fun q hq => by simp [p', hq, show q ≠ i from fun h => hq (h ▸ hown_i)])
    (Or.inr (by linarith)) hw'
  have hmem : i ∈ Finset.univ.filter own := Finset.mem_filter.2 ⟨Finset.mem_univ i, hown_i⟩
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem] at hprof
  have hrest : ∑ m ∈ (Finset.univ.filter own).erase i, p m * x m ≤
      ∑ m ∈ (Finset.univ.filter own).erase i, p' m * x' m :=
    Finset.sum_le_sum fun m hm => by
      obtain ⟨hmi, hm⟩ := Finset.mem_erase.1 hm
      have hmo := (Finset.mem_filter.1 hm).2
      simp only [p', hmi, hmo, hx'own m hmo hmi, ↓reduceIte]
      nlinarith [mul_nonneg (sub_nonneg.2 hc) (hw.1.1 m)]
  have hi : p' i * x' i = (c - latency i (x i - Δ)) * (x i - Δ) := by simp [p', hx'i]
  linarith

/-- **General downward-flow markup bound** shared across parallel and parallel-serial oligopolies:
if a portfolio `own : Link → Prop` owns link `i` (`own i`) and cannot increase its portfolio profit
`∑ m with own m, p' m * x' m` by adjusting prices on `own`, then `x i * d_i ≤ p i`. -/
theorem markup_ge_mul_deriv_of_wardrop_bestResponse {Link : Type*} [Fintype Link]
    {d R : ℝ} {latency : Link → ℝ → ℝ} {p x : Link → ℝ}
    (own : Link → Prop) [DecidablePred own] {i : Link} {di : ℝ}
    (hown_i : own i) (hp : ∀ k, 0 ≤ p k) (hw : IsPricedWardrop d R latency p x)
    (hmono_i : MonotoneOn (latency i) (Set.Ici 0))
    (hderiv_i : HasDerivAt (latency i) di (x i))
    (hcomp_mono : ∀ q, ¬ own q → MonotoneOn (latency q) (Set.Ici 0))
    (hcomp_cont : ∀ q, ¬ own q → ContinuousOn (latency q) (Set.Ici 0))
    (hbest : ∀ p' x', (∀ k, 0 ≤ p' k) → (∀ q, ¬ own q → p' q = p q) →
      ((∃ m, own m ∧ p' m ≠ p m) ∨ x' i ≤ x i) →
      IsPricedWardrop d R latency p' x' →
      (∑ m with own m, p' m * x' m) ≤ ∑ m with own m, p m * x m) :
    x i * di ≤ p i := by
  classical
  rcases (hw.1.1 i).eq_or_lt with hxi0 | hxi
  · rw [← hxi0, zero_mul]
    exact hp i
  set cStar : ℝ := latency i (x i) + p i with hcStar
  have shift := revenue_le_of_shift own hown_i hp hw hxi hmono_i hbest
  -- A shift lowering `i` by `Δ ∈ (0, x i)` at a level `c ≥ cStar` bounds the left slope at `Δ`.
  have hslope : ∀ {c Δ : ℝ}, 0 < Δ → Δ < x i → cStar ≤ c →
      (c - latency i (x i - Δ)) * (x i - Δ) ≤ p i * x i →
      ((latency i (x i) - latency i (x i - Δ)) / Δ) * (x i - Δ) ≤ p i :=
    fun hΔ0 hΔx hc h => by
      rw [div_mul_eq_mul_div, div_le_iff₀ hΔ0]
      nlinarith [mul_nonneg (sub_nonneg.2 hc) (sub_nonneg.2 hΔx.le)]
  -- Competitors whose flow is unchanged keep their equilibrium position relative to `cStar`.
  have hstay : ∀ q, 0 ≤ x q ∧ cStar ≤ latency q (x q) + p q ∧
      (0 < x q → latency q (x q) + p q = cStar) :=
    fun q => ⟨hw.1.1 q, hw.2.1 i q hxi, fun hxq => hw.effectiveCost_eq_of_pos hxq hxi⟩
  have hne_i : ∀ q, ¬ own q → q ≠ i := fun q hq h => hq (h ▸ hown_i)
  rcases (hw.2.2.1 i hxi).eq_or_lt with hc_eq_R | hc_lt_R
  · -- Case 1: `cStar = R`. Shed flow from `i` out of the network at level `R`.
    refine mul_deriv_le_of_frequently hderiv_i (Eventually.frequently ?_)
    filter_upwards [Ioo_mem_nhdsGT hxi] with δ ⟨hδ0, hδx⟩
    refine hslope hδ0 hδx le_rfl (shift cStar δ (Function.update x i (x i - δ)) le_rfl
      hc_eq_R.le hδ0.le hδx.le (by simp) (fun k _ hki => by simp [hki])
      (fun q hq => by simpa [hne_i q hq] using hstay q) ?_ fun h => absurd hc_eq_R h.ne)
    have hsum := sum_update_add_eq x i (-δ)
    rw [← sub_eq_add_neg] at hsum
    linarith [hw.1.2]
  -- Case 2: `cStar < R`, so all demand is routed.
  have hsum_d : ∑ k, x k = d := hw.2.2.2 ⟨i, hc_lt_R⟩
  let Q0 : Finset Link := Finset.univ.filter fun q => ¬ own q ∧ latency q (x q) + p q = cStar
  have hmem_Q0 : ∀ q, q ∈ Q0 ↔ ¬ own q ∧ latency q (x q) + p q = cStar := by simp [Q0]
  -- Some competitor ties with `cStar`; otherwise raising every owned price would pay off.
  have hQ0_nonempty : Q0.Nonempty := by
    by_contra hemp
    have hcomp_gt : ∀ q, ¬ own q → cStar < latency q (x q) + p q := fun q hq =>
      (hw.2.1 i q hxi).lt_of_ne fun h => hemp ⟨q, (hmem_Q0 q).2 ⟨hq, h.symm⟩⟩
    obtain ⟨ε, hε0, hcεR, hcomp_ge⟩ := exists_pos_margin hc_lt_R hcomp_gt
    have h := shift (cStar + ε) 0 x (by linarith) hcεR.le le_rfl hxi.le (sub_zero _).symm
      (fun _ _ _ => rfl) (fun q hq => ⟨hw.1.1 q, (hcomp_ge q hq).le,
        fun hxq => absurd ((hstay q).2.2 hxq) (hcomp_gt q hq).ne'⟩) hw.1.2 fun _ => hsum_d
    simp only [sub_zero] at h
    nlinarith [mul_pos hε0 hxi]
  by_cases hflat : ∃ q ∈ Q0, ∃ δ₀ > 0, latency q (x q + δ₀) = latency q (x q)
  · -- Subcase 2a: a tied competitor `q` is flat just above `x q`; move flow from `i` to `q`.
    obtain ⟨q, hqQ0, δ₀, hδ₀, hlat_flat⟩ := hflat
    obtain ⟨hq_not_own, hq_cost⟩ := (hmem_Q0 q).1 hqQ0
    have hqi := hne_i q hq_not_own
    refine mul_deriv_le_of_frequently hderiv_i (Eventually.frequently ?_)
    filter_upwards [Ioo_mem_nhdsGT (lt_min hxi hδ₀)] with δ ⟨hδ0, hδ⟩
    have hδx : δ < x i := hδ.trans_le (min_le_left _ _)
    have hxq := hw.1.1 q
    have hlat_q : latency q (x q + δ) = latency q (x q) := le_antisymm
      ((hcomp_mono q hq_not_own (Set.mem_Ici.2 (by linarith)) (Set.mem_Ici.2 (by linarith))
        (by linarith [min_le_right (x i) δ₀])).trans_eq hlat_flat)
      (hcomp_mono q hq_not_own (Set.mem_Ici.2 hxq) (Set.mem_Ici.2 (by linarith)) (by linarith))
    have hx'sum := (Fintype.sum_update_sub_add_eq x hqi.symm δ).trans hsum_d
    refine hslope hδ0 hδx le_rfl (shift cStar δ
      (Function.update (Function.update x i (x i - δ)) q (x q + δ)) le_rfl hc_lt_R.le hδ0.le
      hδx.le (by simp [hqi.symm]) (fun k hk hki => by simp [hki,
        show k ≠ q from fun h => hq_not_own (h ▸ hk)]) (fun r hr => ?_) ?_ fun _ => ?_)
    · by_cases hrq : r = q
      · subst hrq
        simp only [Function.update_self, hlat_q]
        exact ⟨by linarith, hq_cost.ge, fun _ => hq_cost⟩
      · simpa [hrq, hne_i r hr] using hstay r
    · exact hx'sum.le
    · exact hx'sum
  · -- Subcase 2b: every tied competitor strictly increases above its flow. Raise the common
    -- level by a small `μ > 0` and move to each tied competitor the flow that absorbs it.
    push Not at hflat
    refine mul_deriv_le_of_forall_pos_sub hxi hderiv_i fun η hη => ?_
    obtain ⟨b_Q, hb_Q, hadd⟩ := exists_add_steps_of_monotoneOn Q0 (fun q _ => hw.1.1 q)
      (fun q hq => hcomp_mono q ((hmem_Q0 q).1 hq).1)
      (fun q hq => hcomp_cont q ((hmem_Q0 q).1 hq).1)
      (fun q hq t ht => (hcomp_mono q ((hmem_Q0 q).1 hq).1 (Set.mem_Ici.mpr (hw.1.1 q))
        (Set.mem_Ici.mpr (by linarith [hw.1.1 q]))
        (by linarith)).lt_of_ne (hflat q hq t ht).symm)
      (lt_min hη hxi)
    have hgap : ∀ q, ¬ own q → cStar < if q ∈ Q0 then cStar + b_Q else latency q (x q) + p q :=
      fun q hq => by
        split_ifs with hqQ
        · linarith
        · exact (hw.2.1 i q hxi).lt_of_ne fun h => hqQ ((hmem_Q0 q).2 ⟨hq, h.symm⟩)
    obtain ⟨μ, hμ0, hcμR, hμ⟩ := exists_pos_margin hc_lt_R hgap
    have hμ_bQ : μ < b_Q := by
      obtain ⟨q₀, hq₀Q⟩ := hQ0_nonempty
      have h := hμ q₀ ((hmem_Q0 q₀).1 hq₀Q).1
      simp only [hq₀Q, ↓reduceIte] at h
      linarith
    obtain ⟨step, hstep, hΔ_lt⟩ := hadd μ hμ0 hμ_bQ
    have hΔ0 : 0 < ∑ q ∈ Q0, step q := Finset.sum_pos (fun q hq => (hstep q hq).1) hQ0_nonempty
    have hΔx := hΔ_lt.trans_le (min_le_right _ _)
    have hx'sum : ∑ k, flowShift i Q0 step x k = d :=
      (sum_flowShift_eq (fun hiQ => ((hmem_Q0 i).1 hiQ).1 hown_i) step x).trans hsum_d
    refine ⟨_, hΔ0, hΔ_lt.trans_le (min_le_left _ _), hΔx, hslope hΔ0 hΔx (by linarith)
      (shift (cStar + μ) _ (flowShift i Q0 step x) (by linarith) hcμR.le hΔ0.le hΔx.le
        (by simp [flowShift]) (fun k hk hki => ?_) (fun r hr => ?_) hx'sum.le fun _ => hx'sum)⟩
    · simp [flowShift, hki, show k ∉ Q0 from fun h => ((hmem_Q0 k).1 h).1 hk]
    · by_cases hrQ : r ∈ Q0
      · have hr_cost := ((hmem_Q0 r).1 hrQ).2
        simp only [flowShift, hne_i r hr, hrQ, ↓reduceIte]
        exact ⟨by linarith [hw.1.1 r, (hstep r hrQ).1], by linarith [(hstep r hrQ).2],
          fun _ => by linarith [(hstep r hrQ).2]⟩
      · have hgap_r := hμ r hr
        simp only [hrQ, ↓reduceIte] at hgap_r
        simp only [flowShift, hne_i r hr, hrQ, ↓reduceIte]
        exact ⟨hw.1.1 r, hgap_r.le, fun hxr => by linarith [(hstay r).2.2 hxr]⟩

end MarkupPerturbation

end Cslib.GameTheory
