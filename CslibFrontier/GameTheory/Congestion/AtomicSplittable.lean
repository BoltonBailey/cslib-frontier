/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import CslibFrontier.Foundations.Data.Finset.Update
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Atomic splittable selfish routing and the player-splitting paradox

In an **atomic splittable selfish routing game** ([Roughgarden2007Routing], Section 18.6.2, p. 483,
and Exercise 18.9, pp. 485–486), finitely many players `i : ι` each control a nonnegligible traffic
rate `rate i` for commodity `playerCommodity i : K` and may split their traffic fractionally across
paths of their commodity (`f i : P → ℝ`). Unlike nonatomic players, each player `i` internalizes the
congestion its own flow causes on its own traffic while ignoring the externality it imposes on other
players.

This module develops the atomic splittable model and proves its core structural properties together
with [Roughgarden2007Routing], Exercise 18.9 (pp. 485–486; attributed in Section 18.6.2, p. 483, to
Catoni and Pallottino, 1991):

* **Basic cost identities and single-player optimality** (`playerCost_eq_sum_playerEdgeFlow`,
  `cost_eq_sum_edgeFlow`, `isEquilibrium_iff_isOptimal_of_unique`): total cost equals
  `∑ e, edgeFlow f e * latency e (edgeFlow f e)`, and when a single player controls all traffic,
  equilibria coincide exactly with socially optimal flows ([Roughgarden2007Routing], p. 483).
* **Affine variational characterization and essential uniqueness**
  (`isEquilibrium_iff_affine_vi`, `isEquilibrium_cost_eq_of_hasAffineLatencies`): for nonnegative
  affine latencies `c_e(x) = a_e x + b_e`, a feasible flow `f` is an equilibrium if and only if
  every player `i` satisfies the first-order variational inequality with per-player marginal costs
  `a_e f_e + b_e + a_e f_{i,e}`. Consequently, any two equilibria of an affine atomic splittable
  game have identical total cost (`PoA = PoS`).
* **Player splitting preserves optimal cost** (`splitPlayer`, `splitFlow`, `mergeFlow`,
  `isOptimal_splitFlow_iff`): replacing a player `i₀` of demand `r` by two players of demand `r / 2`
  serving the same commodity preserves the exact set of achievable total edge flows and social
  costs, and therefore leaves the optimal cost unchanged ([Roughgarden2007Routing], Exercise 18.9,
  p. 486).
* **Player-splitting paradox (Exercise 18.9)** (`splittingParadoxGame`,
  `splitting_strictly_decreases_equilibrium_cost`): on a two-commodity, three-edge affine network
  with latencies `x`, `2x`, and `2` and two unit-demand players, the optimal cost before and after
  splitting player `0` is `5 / 2`. Before splitting, every equilibrium has cost `64 / 25`
  (`PoA = 128 / 125`); after splitting player `0` into two demand-`1/2` players, every equilibrium
  has cost `124 / 49 < 64 / 25` (`PoA = 248 / 245 < 128 / 125`), proving that splitting a player in
  two can strictly decrease the price of anarchy.

## Main definitions

* `Cslib.GameTheory.AtomicSplittableGame`: multicommodity atomic splittable congestion game.
* `Cslib.GameTheory.AtomicSplittableGame.IsPlayerFeasible`, `IsFeasible`, `playerEdgeFlow`,
  `edgeFlow`, `pathLatency`, `playerCost`, `cost`, `IsEquilibrium`, `IsOptimal`,
  `HasAffineLatencies`.
* `Cslib.GameTheory.AtomicSplittableGame.splitPlayer`, `splitFlow`, `mergeFlow`: splitting one
  player of demand `r` into two players of demand `r / 2`.
* `Cslib.GameTheory.AtomicSplittableGame.splittingParadoxGame`: two-commodity, three-edge affine
  instance witnessing Exercise 18.9.

## Main results

* `Cslib.GameTheory.AtomicSplittableGame.playerCost_eq_sum_playerEdgeFlow`,
  `Cslib.GameTheory.AtomicSplittableGame.cost_eq_sum_edgeFlow`.
* `Cslib.GameTheory.AtomicSplittableGame.isEquilibrium_iff_isOptimal_of_unique`
  ([Roughgarden2007Routing], Section 18.6.2, p. 483): single-player equilibria are social optima.
* `Cslib.GameTheory.AtomicSplittableGame.isEquilibrium_iff_affine_vi`,
  `Cslib.GameTheory.AtomicSplittableGame.isEquilibrium_cost_eq_of_hasAffineLatencies`: first-order
  characterization and essential uniqueness of equilibrium cost for affine latencies.
* `Cslib.GameTheory.AtomicSplittableGame.isOptimal_splitFlow_iff` ([Roughgarden2007Routing],
  Exercise 18.9, p. 486): splitting a player leaves the optimal cost unchanged.
* `Cslib.GameTheory.AtomicSplittableGame.splitting_strictly_decreases_equilibrium_cost`
  ([Roughgarden2007Routing], Exercise 18.9, pp. 485–486): splitting player `0` in
  `splittingParadoxGame` preserves optimal cost `5 / 2` while strictly reducing every equilibrium's
  cost from `64 / 25` to `124 / 49`.

## References

* [Roughgarden2007Routing]
-/

public section

namespace Cslib.GameTheory

/-- An **atomic splittable selfish routing game** ([Roughgarden2007Routing], Section 18.6.2,
p. 483): each path `p : P` belongs to commodity `commodity p : K` and uses resource set
`resources p : Finset E`, each player `i : ι` routes demand `rate i` for commodity
`playerCommodity i : K` fractionally over paths of that commodity, and resource `e` has latency
`latency e x` at total edge flow `x`. -/
structure AtomicSplittableGame (K ι P E : Type*) where
  /-- The commodity served by path `p`. -/
  commodity : P → K
  /-- The resources (edges) used by path `p`. -/
  resources : P → Finset E
  /-- The commodity routed by player `i`. -/
  playerCommodity : ι → K
  /-- The traffic demand `r_i` controlled by player `i`. -/
  rate : ι → ℝ
  /-- The latency of resource `e` as a function of total flow on `e`. -/
  latency : E → ℝ → ℝ

namespace AtomicSplittableGame

section Basic

variable {K ι P E : Type*} [Fintype P] [DecidableEq E] (G : AtomicSplittableGame K ι P E)

omit [DecidableEq E] in
/-- A path flow `g : P → ℝ` is **feasible for player `i`** if it is nonnegative, vanishes on paths
of commodities other than `playerCommodity i`, and routes total demand `rate i`. -/
structure IsPlayerFeasible [DecidableEq K] (i : ι) (g : P → ℝ) : Prop where
  /-- Every path carries nonnegative flow. -/
  nonneg : ∀ p, 0 ≤ g p
  /-- No flow is routed on paths outside player `i`'s commodity. -/
  zero_of_ne : ∀ p, G.commodity p ≠ G.playerCommodity i → g p = 0
  /-- Total flow across player `i`'s commodity equals `rate i`. -/
  sum_eq : ∑ p with G.commodity p = G.playerCommodity i, g p = G.rate i

omit [DecidableEq E] in
/-- A flow profile `f : ι → P → ℝ` is **feasible** if each player's flow is feasible for that
player. -/
@[expose] def IsFeasible [DecidableEq K] (f : ι → P → ℝ) : Prop :=
  ∀ i, G.IsPlayerFeasible i (f i)

/-- The flow routed by player `i` across resource `e`. -/
@[expose] def playerEdgeFlow (f : ι → P → ℝ) (i : ι) (e : E) : ℝ :=
  ∑ p with e ∈ G.resources p, f i p

/-- The total flow routed by all players across resource `e`. -/
@[expose] def edgeFlow [Fintype ι] (f : ι → P → ℝ) (e : E) : ℝ :=
  ∑ i, G.playerEdgeFlow f i e

/-- The latency of path `p` under flow profile `f`. -/
@[expose] def pathLatency [Fintype ι] (f : ι → P → ℝ) (p : P) : ℝ :=
  ∑ e ∈ G.resources p, G.latency e (G.edgeFlow f e)

/-- The total latency cost experienced by player `i` under flow profile `f`. -/
@[expose] def playerCost [Fintype ι] (f : ι → P → ℝ) (i : ι) : ℝ :=
  ∑ p, f i p * G.pathLatency f p

/-- The social cost (total latency) of flow profile `f`. -/
@[expose] def cost [Fintype ι] (f : ι → P → ℝ) : ℝ :=
  ∑ i, G.playerCost f i

/-- An **atomic splittable equilibrium flow** ([Roughgarden2007Routing], Section 18.6.2, p. 483):
a feasible flow profile `f` from which no player can strictly reduce its own cost by rerouting its
own demand fractionally. -/
@[expose] def IsEquilibrium [DecidableEq K] [Fintype ι] [DecidableEq ι] (f : ι → P → ℝ) : Prop :=
  G.IsFeasible f ∧
    ∀ i (g : P → ℝ), G.IsPlayerFeasible i g →
      G.playerCost f i ≤ G.playerCost (Function.update f i g) i

/-- A **socially optimal flow** minimizes `G.cost` over all feasible flow profiles. -/
@[expose] def IsOptimal [DecidableEq K] [Fintype ι] (f : ι → P → ℝ) : Prop :=
  G.IsFeasible f ∧ ∀ g, G.IsFeasible g → G.cost f ≤ G.cost g

omit [Fintype P] [DecidableEq E] in
/-- `G` has **affine latencies** if every resource latency has the form `a e * x + b e` with
`a e, b e ≥ 0`. -/
@[expose] def HasAffineLatencies : Prop :=
  ∃ a b : E → ℝ, (∀ e, 0 ≤ a e) ∧ (∀ e, 0 ≤ b e) ∧ ∀ e x, G.latency e x = a e * x + b e

/-- Exchanging path and resource sums for a single player's flow. -/
theorem sum_mul_sum_resources [Fintype E] (w : P → ℝ) (h : E → ℝ) :
    ∑ p, w p * ∑ e ∈ G.resources p, h e =
      ∑ e, (∑ p with e ∈ G.resources p, w p) * h e := by
  simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_filter, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- Player `i`'s cost equals `∑ e, playerEdgeFlow f i e * latency e (edgeFlow f e)`. -/
theorem playerCost_eq_sum_playerEdgeFlow [Fintype ι] [Fintype E] (f : ι → P → ℝ) (i : ι) :
    G.playerCost f i = ∑ e, G.playerEdgeFlow f i e * G.latency e (G.edgeFlow f e) :=
  G.sum_mul_sum_resources (f i) fun e => G.latency e (G.edgeFlow f e)

/-- Total social cost equals `∑ e, edgeFlow f e * latency e (edgeFlow f e)`. -/
theorem cost_eq_sum_edgeFlow [Fintype ι] [Fintype E] (f : ι → P → ℝ) :
    G.cost f = ∑ e, G.edgeFlow f e * G.latency e (G.edgeFlow f e) := by
  simp only [cost, G.playerCost_eq_sum_playerEdgeFlow]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => by rw [← Finset.sum_mul, edgeFlow]

/-- **Single-player optimality** ([Roughgarden2007Routing], Section 18.6.2, p. 483): if a single
player controls all traffic in the network (`[Unique ι]`), then a flow profile is an equilibrium if
and only if it is socially optimal. -/
theorem isEquilibrium_iff_isOptimal_of_unique [DecidableEq K] [Unique ι] [DecidableEq ι]
    (f : ι → P → ℝ) :
    G.IsEquilibrium f ↔ G.IsOptimal f := by
  have hcost_eq (h : ι → P → ℝ) : G.cost h = G.playerCost h default := by
    simp [cost]
  refine ⟨fun ⟨hf, heq⟩ => ⟨hf, fun g hg => ?_⟩, fun ⟨hf, hopt⟩ => ⟨hf, fun i g hg => ?_⟩⟩
  · have hupd : Function.update f default (g default) = g := by
      funext j
      rw [Unique.eq_default j, Function.update_self]
    rw [hcost_eq f, hcost_eq g, ← hupd]
    exact heq default (g default) (hg default)
  · have hi : i = default := Unique.eq_default i
    subst hi
    rw [← hcost_eq f, ← hcost_eq (Function.update f default g)]
    refine hopt (Function.update f default g) fun j => ?_
    rw [Unique.eq_default j, Function.update_self]
    exact hg

end Basic

/-! ### Affine variational characterization and essential uniqueness -/

section AffineEquilibrium

private theorem playerEdgeFlow_update_self {K ι P E : Type*} [DecidableEq ι] [Fintype P]
    [DecidableEq E] (G : AtomicSplittableGame K ι P E) (f : ι → P → ℝ) (i : ι) (g : P → ℝ)
    (e : E) :
    G.playerEdgeFlow (Function.update f i g) i e = ∑ p with e ∈ G.resources p, g p := by
  simp [playerEdgeFlow]

private theorem edgeFlow_update {K ι P E : Type*} [Fintype ι] [DecidableEq ι] [Fintype P]
    [DecidableEq E] (G : AtomicSplittableGame K ι P E) (f : ι → P → ℝ) (i : ι) (g : P → ℝ)
    (e : E) :
    G.edgeFlow (Function.update f i g) e =
      G.edgeFlow f e + (G.playerEdgeFlow (Function.update f i g) i e - G.playerEdgeFlow f i e) := by
  simpa only [edgeFlow, playerEdgeFlow, Function.update_self] using
    Finset.sum_apply_update_eq_add_sub_of_mem (Finset.mem_univ i)
      (fun j h => ∑ p with e ∈ G.resources p, h p) f g

/-- Exact quadratic cost-change identity for unilateral deviations under affine latencies
`c_e(x) = a_e x + b_e`. -/
private theorem playerCost_update_sub_affine {K ι P E : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype P] [DecidableEq E] [Fintype E] (G : AtomicSplittableGame K ι P E) {a b : E → ℝ}
    (hl : ∀ e x, G.latency e x = a e * x + b e) (f : ι → P → ℝ) (i : ι) (g : P → ℝ) :
    G.playerCost (Function.update f i g) i - G.playerCost f i =
      (∑ e, (a e * G.edgeFlow f e + b e + a e * G.playerEdgeFlow f i e) *
          (G.playerEdgeFlow (Function.update f i g) i e - G.playerEdgeFlow f i e)) +
        ∑ e, a e * (G.playerEdgeFlow (Function.update f i g) i e - G.playerEdgeFlow f i e) ^ 2 := by
  sum_ring [G.playerCost_eq_sum_playerEdgeFlow, hl, edgeFlow_update G f i g]

private theorem isPlayerFeasible_convexCombo {K ι P E : Type*} [DecidableEq K] [Fintype P]
    {G : AtomicSplittableGame K ι P E} {i : ι} {g₁ g₂ : P → ℝ}
    (h₁ : G.IsPlayerFeasible i g₁) (h₂ : G.IsPlayerFeasible i g₂)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    G.IsPlayerFeasible i (fun p => (1 - t) * g₁ p + t * g₂ p) := by
  refine ⟨fun p => add_nonneg (mul_nonneg (sub_nonneg.2 ht1) (h₁.nonneg p))
      (mul_nonneg ht0 (h₂.nonneg p)),
    fun p hp => by rw [h₁.zero_of_ne p hp, h₂.zero_of_ne p hp]; ring, ?_⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h₁.sum_eq, h₂.sum_eq]
  ring

variable {K ι P E : Type*} [DecidableEq K] [Fintype ι] [DecidableEq ι] [Fintype P]
  [DecidableEq E] {G : AtomicSplittableGame K ι P E}

/-- **First-order variational characterization of affine atomic splittable equilibria**: when
`G.latency e x = a e * x + b e` with `a e ≥ 0`, a feasible flow `f` is an equilibrium if and only
if for every player `i` and every player-feasible flow `g`,
`0 ≤ ∑ e, (a e * edgeFlow f e + b e + a e * playerEdgeFlow f i e) * (x'_e - x_e)`. -/
theorem isEquilibrium_iff_affine_vi [Fintype E] {a b : E → ℝ} (ha : ∀ e, 0 ≤ a e)
    (hl : ∀ e x, G.latency e x = a e * x + b e) {f : ι → P → ℝ} :
    G.IsEquilibrium f ↔
      G.IsFeasible f ∧
        ∀ i (g : P → ℝ), G.IsPlayerFeasible i g →
          0 ≤ ∑ e, (a e * G.edgeFlow f e + b e + a e * G.playerEdgeFlow f i e) *
            ((∑ p with e ∈ G.resources p, g p) - G.playerEdgeFlow f i e) := by
  refine ⟨fun ⟨hf, heq⟩ => ⟨hf, fun i g hg => ?_⟩, fun ⟨hf, hvi⟩ => ⟨hf, fun i g hg => ?_⟩⟩
  · set L := ∑ e, (a e * G.edgeFlow f e + b e + a e * G.playerEdgeFlow f i e) *
      ((∑ p with e ∈ G.resources p, g p) - G.playerEdgeFlow f i e)
    set Q := ∑ e, a e * ((∑ p with e ∈ G.resources p, g p) - G.playerEdgeFlow f i e) ^ 2
    have hQ : 0 ≤ Q := Finset.sum_nonneg fun e _ => mul_nonneg (ha e) (sq_nonneg _)
    by_contra! hneg
    set t : ℝ := min 1 (-L / (2 * (Q + 1)))
    have ht0 : 0 < t := lt_min zero_lt_one (div_pos (by linarith) (by positivity))
    let gt : P → ℝ := fun p => (1 - t) * f i p + t * g p
    have hgt : G.IsPlayerFeasible i gt :=
      isPlayerFeasible_convexCombo (hf i) hg ht0.le (min_le_left _ _)
    have hdiff_e (e : E) :
        G.playerEdgeFlow (Function.update f i gt) i e - G.playerEdgeFlow f i e =
          t * ((∑ p with e ∈ G.resources p, g p) - G.playerEdgeFlow f i e) := by
      rw [playerEdgeFlow_update_self]
      sum_ring [gt, playerEdgeFlow]
    have hcost_diff := playerCost_update_sub_affine G hl f i gt
    have hge0 : 0 ≤ G.playerCost (Function.update f i gt) i - G.playerCost f i :=
      sub_nonneg.2 (heq i gt hgt)
    have hquad : G.playerCost (Function.update f i gt) i - G.playerCost f i =
        t * L + t ^ 2 * Q := by
      sum_ring [hcost_diff, L, Q, hdiff_e]
    have h1 : t * (2 * (Q + 1)) ≤ -L := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith
  · have hquad := playerCost_update_sub_affine G hl f i g
    have hQ : 0 ≤ ∑ e, a e *
        (G.playerEdgeFlow (Function.update f i g) i e - G.playerEdgeFlow f i e) ^ 2 :=
      Finset.sum_nonneg fun e _ => mul_nonneg (ha e) (sq_nonneg _)
    have hL := hvi i g hg
    simp_rw [playerEdgeFlow_update_self] at hquad hQ
    linarith

/-- **Essential uniqueness of equilibrium cost for affine atomic splittable games**: any two
equilibria `f` and `g` of an atomic splittable game with nonnegative affine latencies have the exact
same total social cost (in particular, `PoA = PoS`). -/
theorem isEquilibrium_cost_eq_of_hasAffineLatencies [Finite E] (haff : G.HasAffineLatencies)
    {f g : ι → P → ℝ} (hf : G.IsEquilibrium f) (hg : G.IsEquilibrium g) :
    G.cost f = G.cost g := by
  have := Fintype.ofFinite E
  obtain ⟨a, b, ha, -, hl⟩ := haff
  let V (f₁ f₂ : ι → P → ℝ) := ∑ e, ∑ i,
    (a e * G.edgeFlow f₁ e + b e + a e * G.playerEdgeFlow f₁ i e) *
      (G.playerEdgeFlow f₂ i e - G.playerEdgeFlow f₁ i e)
  have hV {f₁ f₂} (h₁ : G.IsEquilibrium f₁) (h₂ : G.IsFeasible f₂) : 0 ≤ V f₁ f₂ := by
    rw [show V f₁ f₂ = _ from Finset.sum_comm]
    exact Finset.sum_nonneg fun i _ => ((isEquilibrium_iff_affine_vi ha hl).1 h₁).2 i (f₂ i) (h₂ i)
  have hsum_neg : ∑ e, (a e * (G.edgeFlow f e - G.edgeFlow g e) ^ 2 +
      ∑ i, a e * (G.playerEdgeFlow f i e - G.playerEdgeFlow g i e) ^ 2) ≤ 0 := by
    have hcomb : V f g + V g f = -∑ e, (a e * (G.edgeFlow f e - G.edgeFlow g e) ^ 2 +
        ∑ i, a e * (G.playerEdgeFlow f i e - G.playerEdgeFlow g i e) ^ 2) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hsq : a e * (G.edgeFlow f e - G.edgeFlow g e) ^ 2 =
          ∑ i, a e * (G.edgeFlow f e - G.edgeFlow g e) *
            (G.playerEdgeFlow f i e - G.playerEdgeFlow g i e) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← edgeFlow, ← edgeFlow]
        ring
      sum_ring [hsq]
    linarith [hV hf hg.1, hV hg hf.1]
  have ha_cases (e : E) : a e = 0 ∨ ∀ i, G.playerEdgeFlow f i e = G.playerEdgeFlow g i e := by
    refine or_iff_not_imp_left.2 fun hne i => ?_
    have hpe_nn (e' : E) (i' : ι) := mul_nonneg (ha e')
      (sq_nonneg (G.playerEdgeFlow f i' e' - G.playerEdgeFlow g i' e'))
    have h1 := Finset.single_le_sum (fun i' _ => hpe_nn e i') (Finset.mem_univ i)
    have h2 := Finset.single_le_sum (fun e' _ => add_nonneg
      (mul_nonneg (ha e') (sq_nonneg (G.edgeFlow f e' - G.edgeFlow g e')))
      (Finset.sum_nonneg (s := Finset.univ) fun i' _ => hpe_nn e' i')) (Finset.mem_univ e)
    have h0 : a e * (G.playerEdgeFlow f i e - G.playerEdgeFlow g i e) ^ 2 = 0 := by
      nlinarith [mul_nonneg (ha e) (sq_nonneg (G.edgeFlow f e - G.edgeFlow g e)), hpe_nn e i]
    exact eq_of_sub_eq_zero (sq_eq_zero_iff.1 ((mul_eq_zero.1 h0).resolve_left hne))
  have hV_b (f₁ f₂ : ι → P → ℝ)
      (hc : ∀ e, a e = 0 ∨ ∀ i, G.playerEdgeFlow f₁ i e = G.playerEdgeFlow f₂ i e) :
      V f₁ f₂ = ∑ e, G.edgeFlow f₂ e * b e - ∑ e, G.edgeFlow f₁ e * b e := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rcases hc e with h | h <;>
      simp [h, edgeFlow, Finset.mul_sum, Finset.sum_sub_distrib, mul_sub, mul_comm]
  have hVf := hV hf hg.1
  have hVg := hV hg hf.1
  rw [hV_b f g ha_cases] at hVf
  rw [hV_b g f fun e => (ha_cases e).imp_right fun h i => (h i).symm] at hVg
  simp only [G.cost_eq_sum_edgeFlow, hl, mul_add, Finset.sum_add_distrib]
  have ha_eq : ∑ e, G.edgeFlow f e * (a e * G.edgeFlow f e) =
      ∑ e, G.edgeFlow g e * (a e * G.edgeFlow g e) :=
    Finset.sum_congr rfl fun e _ =>
      (ha_cases e).elim (fun h => by simp [h]) (fun h => by simp [h, edgeFlow])
  linarith

end AffineEquilibrium

/-! ### Player splitting and invariance of optimal cost -/

section PlayerSplitting

/-- Player index type after splitting player `i₀` into two players `Sum.inl false` and
`Sum.inl true`, keeping every other player `j ≠ i₀` as `Sum.inr ⟨j, hj⟩`. -/
abbrev SplitPlayer (ι : Type*) (i₀ : ι) : Type _ :=
  Bool ⊕ {j : ι // j ≠ i₀}

variable {K ι P E : Type*} (G : AtomicSplittableGame K ι P E) (i₀ : ι)

/-- **Split player `i₀` into two equal half-demand players** ([Roughgarden2007Routing],
Exercise 18.9, pp. 485–486): replaces player `i₀` (rate `r`) by two players `Sum.inl false` and
`Sum.inl true` of rate `r / 2` serving the same commodity `playerCommodity i₀`. -/
@[expose] noncomputable def splitPlayer : AtomicSplittableGame K (SplitPlayer ι i₀) P E where
  commodity := G.commodity
  resources := G.resources
  playerCommodity
    | .inl _ => G.playerCommodity i₀
    | .inr j => G.playerCommodity j.val
  rate
    | .inl _ => G.rate i₀ / 2
    | .inr j => G.rate j.val
  latency := G.latency

/-- Lift a flow profile `f` of `G` to `G.splitPlayer i₀` by splitting `f i₀` equally between the
two half-players. -/
@[expose] noncomputable def splitFlow (f : ι → P → ℝ) : SplitPlayer ι i₀ → P → ℝ
  | .inl _, p => f i₀ p / 2
  | .inr j, p => f j.val p

/-- Project a flow profile `f'` of `G.splitPlayer i₀` back to `G` by summing the two half-players'
flows on player `i₀`. -/
@[expose] def mergeFlow [DecidableEq ι] (f' : SplitPlayer ι i₀ → P → ℝ) : ι → P → ℝ :=
  fun i p => if h : i = i₀ then f' (.inl false) p + f' (.inl true) p else f' (.inr ⟨i, h⟩) p

variable [Fintype P]

theorem isFeasible_splitFlow [DecidableEq K] {f : ι → P → ℝ} (hf : G.IsFeasible f) :
    (G.splitPlayer i₀).IsFeasible (splitFlow i₀ f) := by
  rintro (b | j)
  · refine ⟨fun p => div_nonneg ((hf i₀).nonneg p) zero_le_two,
      fun p hp => by dsimp only [splitFlow]; rw [(hf i₀).zero_of_ne p hp, zero_div], ?_⟩
    change (∑ p with G.commodity p = G.playerCommodity i₀, f i₀ p / 2) = G.rate i₀ / 2
    rw [← Finset.sum_div, (hf i₀).sum_eq]
  · exact ⟨(hf j.val).nonneg, (hf j.val).zero_of_ne, (hf j.val).sum_eq⟩

theorem isFeasible_mergeFlow [DecidableEq K] [DecidableEq ι] {f' : SplitPlayer ι i₀ → P → ℝ}
    (hf' : (G.splitPlayer i₀).IsFeasible f') :
    G.IsFeasible (mergeFlow i₀ f') := by
  intro i
  by_cases hi : i = i₀
  · subst hi
    refine ⟨fun p => by
        simpa [mergeFlow] using
          add_nonneg ((hf' (.inl false)).nonneg p) ((hf' (.inl true)).nonneg p),
      fun p hp => by
        simp [mergeFlow, (hf' (.inl false)).zero_of_ne p hp,
          (hf' (.inl true)).zero_of_ne p hp], ?_⟩
    simp only [mergeFlow, ↓reduceDIte, Finset.sum_add_distrib]
    have h1 : ∑ p with G.commodity p = G.playerCommodity i, f' (.inl false) p = G.rate i / 2 :=
      (hf' (.inl false)).sum_eq
    have h2 : ∑ p with G.commodity p = G.playerCommodity i, f' (.inl true) p = G.rate i / 2 :=
      (hf' (.inl true)).sum_eq
    linarith
  · refine ⟨fun p => by simpa [mergeFlow, hi] using (hf' (.inr ⟨i, hi⟩)).nonneg p,
      fun p hp => by simpa [mergeFlow, hi] using (hf' (.inr ⟨i, hi⟩)).zero_of_ne p hp, ?_⟩
    exact (Finset.sum_congr rfl fun p _ => by simp [mergeFlow, hi]).trans
      (hf' (.inr ⟨i, hi⟩)).sum_eq

omit [Fintype P] in
private theorem sum_splitFlow [Fintype ι] [DecidableEq ι] (f : ι → P → ℝ) (p : P) :
    ∑ j : SplitPlayer ι i₀, splitFlow i₀ f j p = ∑ i, f i p := by
  rw [Fintype.sum_sum_type, Fintype.sum_bool, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  simp only [splitFlow, add_halves]
  congr 1
  exact (Finset.sum_subtype (Finset.univ.erase i₀) (p := (· ≠ i₀)) (fun _ => by simp)
    (fun j => f j p)).symm

omit [Fintype P] in
private theorem sum_mergeFlow [Fintype ι] [DecidableEq ι] (f' : SplitPlayer ι i₀ → P → ℝ) (p : P) :
    ∑ i, mergeFlow i₀ f' i p = ∑ j : SplitPlayer ι i₀, f' j p := by
  rw [Fintype.sum_sum_type, Fintype.sum_bool, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  simp only [mergeFlow, ↓reduceDIte, add_comm]
  congr 1
  rw [Finset.sum_subtype (Finset.univ.erase i₀) (p := (· ≠ i₀)) (fun _ => by simp)]
  exact Finset.sum_congr rfl fun j _ => by simp [j.property]

variable [DecidableEq E]

theorem edgeFlow_splitFlow [Fintype ι] [DecidableEq ι] (f : ι → P → ℝ) (e : E) :
    (G.splitPlayer i₀).edgeFlow (splitFlow i₀ f) e = G.edgeFlow f e := by
  simp only [edgeFlow, playerEdgeFlow]
  change ∑ j, ∑ p with e ∈ G.resources p, splitFlow i₀ f j p = _
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => sum_splitFlow i₀ f p

theorem edgeFlow_mergeFlow [Fintype ι] [DecidableEq ι] (f' : SplitPlayer ι i₀ → P → ℝ) (e : E) :
    G.edgeFlow (mergeFlow i₀ f') e = (G.splitPlayer i₀).edgeFlow f' e := by
  simp only [edgeFlow, playerEdgeFlow]
  change _ = ∑ j, ∑ p with e ∈ G.resources p, f' j p
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => sum_mergeFlow i₀ f' p

theorem cost_splitFlow [Fintype ι] [DecidableEq ι] (f : ι → P → ℝ) :
    (G.splitPlayer i₀).cost (splitFlow i₀ f) = G.cost f := by
  simp only [cost, playerCost, pathLatency, G.edgeFlow_splitFlow i₀ f]
  change ∑ j, ∑ p, splitFlow i₀ f j p * G.pathLatency f p = _
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => by
    rw [← Finset.sum_mul, ← Finset.sum_mul, sum_splitFlow, pathLatency]

theorem cost_mergeFlow [Fintype ι] [DecidableEq ι] (f' : SplitPlayer ι i₀ → P → ℝ) :
    G.cost (mergeFlow i₀ f') = (G.splitPlayer i₀).cost f' := by
  simp only [cost, playerCost, pathLatency, G.edgeFlow_mergeFlow i₀ f']
  change ∑ i, ∑ p, mergeFlow i₀ f' i p * (G.splitPlayer i₀).pathLatency f' p = _
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => by
    rw [← Finset.sum_mul, ← Finset.sum_mul, sum_mergeFlow, pathLatency]

/-- **Splitting a player preserves optimal flows and optimal cost** ([Roughgarden2007Routing],
Exercise 18.9, p. 486): `f` is socially optimal for `G` if and only if `splitFlow i₀ f` is socially
optimal for `G.splitPlayer i₀` (with the exact same cost). -/
theorem isOptimal_splitFlow_iff [DecidableEq K] [Fintype ι] [DecidableEq ι]
    {f : ι → P → ℝ} :
    G.IsOptimal f ↔ (G.splitPlayer i₀).IsOptimal (splitFlow i₀ f) := by
  refine ⟨fun ⟨hf, hopt⟩ => ⟨G.isFeasible_splitFlow i₀ hf, fun g' hg' => ?_⟩,
    fun ⟨hf', hopt'⟩ => ⟨?_, fun g hg => ?_⟩⟩
  · rw [G.cost_splitFlow, ← G.cost_mergeFlow i₀ g']
    exact hopt _ (G.isFeasible_mergeFlow i₀ hg')
  · have hmerge : mergeFlow i₀ (splitFlow i₀ f) = f := funext fun i => funext fun p => by
      by_cases hi : i = i₀
      · subst hi
        simp [mergeFlow, splitFlow]
      · simp [mergeFlow, splitFlow, hi]
    rw [← hmerge]
    exact G.isFeasible_mergeFlow i₀ hf'
  · rw [← G.cost_splitFlow i₀ f, ← G.cost_splitFlow i₀ g]
    exact hopt' _ (G.isFeasible_splitFlow i₀ hg)

end PlayerSplitting

/-! ### Exercise 18.9: the player-splitting paradox -/

section SplittingParadox

/-- **Two-commodity, three-edge affine atomic splittable network** witnessing Exercise 18.9
([Roughgarden2007Routing], pp. 485–486; cf. Catoni and Pallottino, 1991):
* Resources `Fin 3` have affine latencies `c_0(x) = x`, `c_1(x) = 2x`, `c_2(x) = 2`.
* Paths `Fin 4`: commodity `0` has `{0}` (path `0`) and `{1}` (path `1`); commodity `1` has `{1}`
  (path `2`) and `{2}` (path `3`).
* Players `Fin 2`: player `0` routes rate `1` on commodity `0`; player `1` routes rate `1` on
  commodity `1`. -/
@[expose] def splittingParadoxGame : AtomicSplittableGame (Fin 2) (Fin 2) (Fin 4) (Fin 3) where
  commodity p := if p.val < 2 then 0 else 1
  resources
    | 0 => {0}
    | 1 => {1}
    | 2 => {1}
    | 3 => {2}
  playerCommodity i := i
  rate _ := 1
  latency
    | 0, x => x
    | 1, x => 2 * x
    | 2, _ => 2

theorem splittingParadoxGame_hasAffineLatencies : splittingParadoxGame.HasAffineLatencies :=
  ⟨![1, 2, 0], ![0, 0, 2],
    fun e => by fin_cases e <;> norm_num,
    fun e => by fin_cases e <;> norm_num,
    fun e x => by fin_cases e <;> simp [splittingParadoxGame]⟩

theorem splittingParadoxGame_split_hasAffineLatencies :
    (splittingParadoxGame.splitPlayer 0).HasAffineLatencies :=
  splittingParadoxGame_hasAffineLatencies

/-- Socially optimal flow profile of `splittingParadoxGame` (cost `5 / 2`): player `0` puts all
flow on edge `0` and player `1` splits evenly `(1 / 2, 1 / 2)` across edges `1` and `2`. -/
@[expose] noncomputable def splittingParadoxOpt : Fin 2 → Fin 4 → ℝ
  | 0 => ![1, 0, 0, 0]
  | 1 => ![0, 0, 1 / 2, 1 / 2]

/-- Equilibrium flow profile of `splittingParadoxGame` before splitting (cost `64 / 25`): player `0`
routes `(4 / 5, 1 / 5)` on `(e_0, e_1)` and player `1` routes `(2 / 5, 3 / 5)` on `(e_1, e_2)`. -/
@[expose] noncomputable def splittingParadoxEq : Fin 2 → Fin 4 → ℝ
  | 0 => ![4 / 5, 1 / 5, 0, 0]
  | 1 => ![0, 0, 2 / 5, 3 / 5]

/-- Equilibrium flow profile of `splittingParadoxGame.splitPlayer 0` after splitting player `0` into
two demand-`1 / 2` players (cost `124 / 49 < 64 / 25`): each half-player routes `(3 / 7, 1 / 14)` on
`(e_0, e_1)` and player `1` routes `(3 / 7, 4 / 7)` on `(e_1, e_2)`. -/
@[expose] noncomputable def splittingParadoxSplitEq : SplitPlayer (Fin 2) 0 → Fin 4 → ℝ
  | .inl _ => ![3 / 7, 1 / 14, 0, 0]
  | .inr _ => ![0, 0, 3 / 7, 4 / 7]

private theorem splittingParadox_sum_resources {ι : Type*}
    {G : AtomicSplittableGame (Fin 2) ι (Fin 4) (Fin 3)}
    (hres : G.resources = splittingParadoxGame.resources) (g : Fin 4 → ℝ) (e : Fin 3) :
    (∑ p with e ∈ G.resources p, g p) =
      match e with
      | 0 => g 0
      | 1 => g 1 + g 2
      | 2 => g 3 := by
  rw [Finset.sum_filter, Fin.sum_univ_four]
  fin_cases e <;> simp [hres, splittingParadoxGame]

private theorem splittingParadox_isPlayerFeasible_iff {ι : Type*}
    {G : AtomicSplittableGame (Fin 2) ι (Fin 4) (Fin 3)}
    (hcomm : G.commodity = splittingParadoxGame.commodity) (i : ι) (g : Fin 4 → ℝ) :
    G.IsPlayerFeasible i g ↔
      match G.playerCommodity i with
      | 0 => 0 ≤ g 0 ∧ 0 ≤ g 1 ∧ g 2 = 0 ∧ g 3 = 0 ∧ g 0 + g 1 = G.rate i
      | 1 => g 0 = 0 ∧ g 1 = 0 ∧ 0 ≤ g 2 ∧ 0 ≤ g 3 ∧ g 2 + g 3 = G.rate i := by
  have hk : G.playerCommodity i = 0 ∨ G.playerCommodity i = 1 := by
    have := (G.playerCommodity i).isLt
    omega
  rcases hk with h | h <;> rw [h] <;> refine ⟨fun hg => ?_, fun ⟨h0, h1, h2, h3, hs⟩ => ?_⟩
  · exact ⟨hg.nonneg 0, hg.nonneg 1,
      hg.zero_of_ne 2 (by simp [hcomm, splittingParadoxGame, h]),
      hg.zero_of_ne 3 (by simp [hcomm, splittingParadoxGame, h]),
      by simpa [hcomm, splittingParadoxGame, h, Finset.sum_filter, Fin.sum_univ_four]
        using hg.sum_eq⟩
  · exact ⟨fun p => by fin_cases p <;> simp [h0, h1, h2, h3],
      fun p hp => by fin_cases p <;> simp [hcomm, splittingParadoxGame, h, h2, h3] at hp ⊢,
      by simpa [hcomm, splittingParadoxGame, h, Finset.sum_filter, Fin.sum_univ_four] using hs⟩
  · exact ⟨hg.zero_of_ne 0 (by simp [hcomm, splittingParadoxGame, h]),
      hg.zero_of_ne 1 (by simp [hcomm, splittingParadoxGame, h]),
      hg.nonneg 2, hg.nonneg 3,
      by simpa [hcomm, splittingParadoxGame, h, Finset.sum_filter, Fin.sum_univ_four]
        using hg.sum_eq⟩
  · exact ⟨fun p => by fin_cases p <;> simp [h0, h1, h2, h3],
      fun p hp => by fin_cases p <;> simp [hcomm, splittingParadoxGame, h, h0, h1] at hp ⊢,
      by simpa [hcomm, splittingParadoxGame, h, Finset.sum_filter, Fin.sum_univ_four] using hs⟩

/-- `splittingParadoxOpt` is socially optimal for `splittingParadoxGame` with exact cost `5 / 2`. -/
theorem splittingParadoxOpt_isOptimal :
    splittingParadoxGame.IsOptimal splittingParadoxOpt ∧
      splittingParadoxGame.cost splittingParadoxOpt = 5 / 2 := by
  have hopt_cost : splittingParadoxGame.cost splittingParadoxOpt = 5 / 2 := by
    rw [splittingParadoxGame.cost_eq_sum_edgeFlow, Fin.sum_univ_three]
    simp_rw [edgeFlow, Fin.sum_univ_two, playerEdgeFlow,
      splittingParadox_sum_resources (G := splittingParadoxGame) rfl]
    norm_num [splittingParadoxOpt, splittingParadoxGame]
  refine ⟨⟨fun i => ?_, fun g hg => ?_⟩, hopt_cost⟩
  · rw [splittingParadox_isPlayerFeasible_iff (G := splittingParadoxGame) rfl]
    fin_cases i <;> norm_num [splittingParadoxGame, splittingParadoxOpt]
  · rw [hopt_cost, splittingParadoxGame.cost_eq_sum_edgeFlow, Fin.sum_univ_three]
    simp_rw [edgeFlow, Fin.sum_univ_two, playerEdgeFlow,
      splittingParadox_sum_resources (G := splittingParadoxGame) rfl]
    simp only [splittingParadoxGame]
    have h0 := (splittingParadox_isPlayerFeasible_iff (G := splittingParadoxGame) rfl 0 (g 0)).1
      (hg 0)
    have h1 := (splittingParadox_isPlayerFeasible_iff (G := splittingParadoxGame) rfl 1 (g 1)).1
      (hg 1)
    simp only [splittingParadoxGame] at h0 h1
    nlinarith [sq_nonneg (g 0 1), sq_nonneg (g 0 1 + g 1 2 - 1 / 2)]

/-- `splittingParadoxEq` is an equilibrium of `splittingParadoxGame` with exact cost `64 / 25`. -/
theorem splittingParadoxEq_isEquilibrium :
    splittingParadoxGame.IsEquilibrium splittingParadoxEq ∧
      splittingParadoxGame.cost splittingParadoxEq = 64 / 25 := by
  have hcost : splittingParadoxGame.cost splittingParadoxEq = 64 / 25 := by
    rw [splittingParadoxGame.cost_eq_sum_edgeFlow, Fin.sum_univ_three]
    simp_rw [edgeFlow, Fin.sum_univ_two, playerEdgeFlow,
      splittingParadox_sum_resources (G := splittingParadoxGame) rfl]
    norm_num [splittingParadoxEq, splittingParadoxGame]
  refine ⟨(isEquilibrium_iff_affine_vi (a := ![1, 2, 0]) (b := ![0, 0, 2])
    (fun e => by fin_cases e <;> norm_num)
    (fun e x => by fin_cases e <;> simp [splittingParadoxGame])).2 ⟨fun i => ?_, fun i g hg => ?_⟩,
    hcost⟩
  · rw [splittingParadox_isPlayerFeasible_iff (G := splittingParadoxGame) rfl]
    fin_cases i <;> norm_num [splittingParadoxGame, splittingParadoxEq]
  · rw [splittingParadox_isPlayerFeasible_iff (G := splittingParadoxGame) rfl] at hg
    rw [Fin.sum_univ_three]
    simp_rw [splittingParadox_sum_resources (G := splittingParadoxGame) rfl, edgeFlow,
      Fin.sum_univ_two, playerEdgeFlow,
      splittingParadox_sum_resources (G := splittingParadoxGame) rfl]
    fin_cases i <;>
      simp only [splittingParadoxGame, splittingParadoxEq,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg ⊢ <;>
      linarith

/-- `splittingParadoxSplitEq` is an equilibrium of `splittingParadoxGame.splitPlayer 0` with exact
cost `124 / 49`. -/
theorem splittingParadoxSplitEq_isEquilibrium :
    (splittingParadoxGame.splitPlayer 0).IsEquilibrium splittingParadoxSplitEq ∧
      (splittingParadoxGame.splitPlayer 0).cost splittingParadoxSplitEq = 124 / 49 := by
  have hsub : (Finset.univ : Finset {j : Fin 2 // j ≠ 0}) = {⟨1, by decide⟩} := by
    ext ⟨j, hj⟩
    fin_cases j
    · exact absurd rfl hj
    · simp
  have hedge (e : Fin 3) :
      (splittingParadoxGame.splitPlayer 0).edgeFlow splittingParadoxSplitEq e =
        match e with | 0 => 6 / 7 | 1 => 4 / 7 | 2 => 4 / 7 := by
    rw [edgeFlow, Fintype.sum_sum_type, Fintype.sum_bool, hsub, Finset.sum_singleton]
    simp_rw [playerEdgeFlow,
      splittingParadox_sum_resources (G := splittingParadoxGame.splitPlayer 0) rfl]
    fin_cases e <;> norm_num [splittingParadoxSplitEq]
  have hcost : (splittingParadoxGame.splitPlayer 0).cost splittingParadoxSplitEq = 124 / 49 := by
    rw [(splittingParadoxGame.splitPlayer 0).cost_eq_sum_edgeFlow, Fin.sum_univ_three]
    simp_rw [hedge]
    norm_num [splitPlayer, splittingParadoxGame]
  refine ⟨(isEquilibrium_iff_affine_vi (G := splittingParadoxGame.splitPlayer 0)
    (a := ![1, 2, 0]) (b := ![0, 0, 2])
    (fun e => by fin_cases e <;> norm_num)
    (fun e x => by fin_cases e <;> simp [splitPlayer, splittingParadoxGame])).2
      ⟨fun i => ?_, fun i g hg => ?_⟩, hcost⟩
  · rw [splittingParadox_isPlayerFeasible_iff (G := splittingParadoxGame.splitPlayer 0) rfl]
    rcases i with b | ⟨j, hj⟩
    · norm_num [splitPlayer, splittingParadoxGame, splittingParadoxSplitEq]
    · obtain rfl : j = 1 := by omega
      norm_num [splitPlayer, splittingParadoxGame, splittingParadoxSplitEq]
  · rw [splittingParadox_isPlayerFeasible_iff (G := splittingParadoxGame.splitPlayer 0) rfl] at hg
    rw [Fin.sum_univ_three]
    simp_rw [splittingParadox_sum_resources (G := splittingParadoxGame.splitPlayer 0) rfl, hedge,
      playerEdgeFlow, splittingParadox_sum_resources (G := splittingParadoxGame.splitPlayer 0) rfl]
    rcases i with b | ⟨j, hj⟩
    · simp only [splitPlayer, splittingParadoxGame, splittingParadoxSplitEq,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg ⊢
      linarith
    · obtain rfl : j = 1 := by omega
      simp only [splitPlayer, splittingParadoxGame, splittingParadoxSplitEq,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg ⊢
      linarith

/-- **Player-splitting paradox** ([Roughgarden2007Routing], Exercise 18.9, pp. 485–486;
Catoni–Pallottino 1991): in the multicommodity affine atomic splittable network
`splittingParadoxGame`, splitting player `0` into two half-demand players preserves the positive
optimal cost (`5 / 2`), while strictly decreasing the cost of **every** equilibrium from `64 / 25`
to `124 / 49` (lowering the price of anarchy from `128 / 125` to `248 / 245`). -/
theorem splitting_strictly_decreases_equilibrium_cost :
    splittingParadoxGame.IsOptimal splittingParadoxOpt ∧
      (splittingParadoxGame.splitPlayer 0).IsOptimal (splitFlow 0 splittingParadoxOpt) ∧
      splittingParadoxGame.cost splittingParadoxOpt = 5 / 2 ∧
      (splittingParadoxGame.splitPlayer 0).cost (splitFlow 0 splittingParadoxOpt) = 5 / 2 ∧
      (∃ f, splittingParadoxGame.IsEquilibrium f) ∧
      (∃ f', (splittingParadoxGame.splitPlayer 0).IsEquilibrium f') ∧
      ∀ f f', splittingParadoxGame.IsEquilibrium f →
        (splittingParadoxGame.splitPlayer 0).IsEquilibrium f' →
          (splittingParadoxGame.splitPlayer 0).cost f' = 124 / 49 ∧
            splittingParadoxGame.cost f = 64 / 25 ∧
            (splittingParadoxGame.splitPlayer 0).cost f' < splittingParadoxGame.cost f := by
  refine ⟨splittingParadoxOpt_isOptimal.1,
    (splittingParadoxGame.isOptimal_splitFlow_iff 0).1 splittingParadoxOpt_isOptimal.1,
    splittingParadoxOpt_isOptimal.2,
    (splittingParadoxGame.cost_splitFlow 0 splittingParadoxOpt).trans
      splittingParadoxOpt_isOptimal.2,
    ⟨splittingParadoxEq, splittingParadoxEq_isEquilibrium.1⟩,
    ⟨splittingParadoxSplitEq, splittingParadoxSplitEq_isEquilibrium.1⟩,
    fun f f' hf hf' => ?_⟩
  have h1 : splittingParadoxGame.cost f = 64 / 25 :=
    (isEquilibrium_cost_eq_of_hasAffineLatencies splittingParadoxGame_hasAffineLatencies hf
      splittingParadoxEq_isEquilibrium.1).trans splittingParadoxEq_isEquilibrium.2
  have h2 : (splittingParadoxGame.splitPlayer 0).cost f' = 124 / 49 :=
    (isEquilibrium_cost_eq_of_hasAffineLatencies splittingParadoxGame_split_hasAffineLatencies hf'
      splittingParadoxSplitEq_isEquilibrium.1).trans splittingParadoxSplitEq_isEquilibrium.2
  exact ⟨h2, h1, by linarith⟩

end SplittingParadox

end AtomicSplittableGame

end Cslib.GameTheory
