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
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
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

/-- A path flow `g : P → ℝ` is **feasible for player `i`** if it is nonnegative, vanishes on paths
of commodities other than `playerCommodity i`, and routes total demand `rate i`. -/
structure IsPlayerFeasible [DecidableEq K] (i : ι) (g : P → ℝ) : Prop where
  /-- Every path carries nonnegative flow. -/
  nonneg : ∀ p, 0 ≤ g p
  /-- No flow is routed on paths outside player `i`'s commodity. -/
  zero_of_ne : ∀ p, G.commodity p ≠ G.playerCommodity i → g p = 0
  /-- Total flow across player `i`'s commodity equals `rate i`. -/
  sum_eq : ∑ p with G.commodity p = G.playerCommodity i, g p = G.rate i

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
  rw [edgeFlow, edgeFlow, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hrest : ∑ j ∈ Finset.univ.erase i, G.playerEdgeFlow (Function.update f i g) j e =
      ∑ j ∈ Finset.univ.erase i, G.playerEdgeFlow f j e :=
    Finset.sum_congr rfl fun j hj => by
      simp [playerEdgeFlow, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hrest]
  ring

/-- Exact quadratic cost-change identity for unilateral deviations under affine latencies
`c_e(x) = a_e x + b_e`. -/
private theorem playerCost_update_sub_affine {K ι P E : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype P] [DecidableEq E] [Fintype E] (G : AtomicSplittableGame K ι P E) {a b : E → ℝ}
    (hl : ∀ e x, G.latency e x = a e * x + b e) (f : ι → P → ℝ) (i : ι) (g : P → ℝ) :
    G.playerCost (Function.update f i g) i - G.playerCost f i =
      (∑ e, (a e * G.edgeFlow f e + b e + a e * G.playerEdgeFlow f i e) *
          (G.playerEdgeFlow (Function.update f i g) i e - G.playerEdgeFlow f i e)) +
        ∑ e, a e * (G.playerEdgeFlow (Function.update f i g) i e - G.playerEdgeFlow f i e) ^ 2 := by
  rw [G.playerCost_eq_sum_playerEdgeFlow, G.playerCost_eq_sum_playerEdgeFlow,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [hl, hl, edgeFlow_update G f i g e]
  ring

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
    by_contra hneg
    push Not at hneg
    set t : ℝ := min 1 (-L / (2 * (Q + 1)))
    have ht0 : 0 < t := lt_min zero_lt_one (div_pos (by linarith) (by positivity))
    have ht1 : t ≤ 1 := min_le_left _ _
    have ht_ub : t ≤ -L / (2 * (Q + 1)) := min_le_right _ _
    let gt : P → ℝ := fun p => (1 - t) * f i p + t * g p
    have hgt : G.IsPlayerFeasible i gt := isPlayerFeasible_convexCombo (hf i) hg ht0.le ht1
    have hdiff_e (e : E) :
        G.playerEdgeFlow (Function.update f i gt) i e - G.playerEdgeFlow f i e =
          t * ((∑ p with e ∈ G.resources p, g p) - G.playerEdgeFlow f i e) := by
      rw [playerEdgeFlow_update_self]
      dsimp only [gt]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      change (1 - t) * G.playerEdgeFlow f i e + t * (∑ p with e ∈ G.resources p, g p) -
        G.playerEdgeFlow f i e = _
      ring
    have hcost_diff := playerCost_update_sub_affine G hl f i gt
    have hge0 : 0 ≤ G.playerCost (Function.update f i gt) i - G.playerCost f i :=
      sub_nonneg.2 (heq i gt hgt)
    have hquad : G.playerCost (Function.update f i gt) i - G.playerCost f i =
        t * L + t ^ 2 * Q := by
      rw [hcost_diff]
      congr 1
      · dsimp only [L]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ => by rw [hdiff_e e]; ring
      · dsimp only [Q]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ => by rw [hdiff_e e]; ring
    have htQ : t * Q ≤ -L / 2 := by
      have h1 : t * (2 * (Q + 1)) ≤ -L := (le_div_iff₀ (by positivity)).1 ht_ub
      nlinarith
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
  have hvi_f := (isEquilibrium_iff_affine_vi ha hl).1 hf
  have hvi_g := (isEquilibrium_iff_affine_vi ha hl).1 hg
  have hsum_f : 0 ≤ ∑ i, ∑ e, (a e * G.edgeFlow f e + b e + a e * G.playerEdgeFlow f i e) *
      (G.playerEdgeFlow g i e - G.playerEdgeFlow f i e) :=
    Finset.sum_nonneg fun i _ => hvi_f.2 i (g i) (hvi_g.1 i)
  have hsum_g : 0 ≤ ∑ i, ∑ e, (a e * G.edgeFlow g e + b e + a e * G.playerEdgeFlow g i e) *
      (G.playerEdgeFlow f i e - G.playerEdgeFlow g i e) :=
    Finset.sum_nonneg fun i _ => hvi_g.2 i (f i) (hvi_f.1 i)
  have hmono_nonpos :
      ∑ e, (a e * (G.edgeFlow f e - G.edgeFlow g e) ^ 2 +
        ∑ i, a e * (G.playerEdgeFlow f i e - G.playerEdgeFlow g i e) ^ 2) ≤ 0 := by
    have hexpand :
        (∑ i, ∑ e, (a e * G.edgeFlow f e + b e + a e * G.playerEdgeFlow f i e) *
            (G.playerEdgeFlow g i e - G.playerEdgeFlow f i e)) +
        (∑ i, ∑ e, (a e * G.edgeFlow g e + b e + a e * G.playerEdgeFlow g i e) *
            (G.playerEdgeFlow f i e - G.playerEdgeFlow g i e)) =
        -(∑ e, (a e * (G.edgeFlow f e - G.edgeFlow g e) ^ 2 +
            ∑ i, a e * (G.playerEdgeFlow f i e - G.playerEdgeFlow g i e) ^ 2)) := by
      have hc1 :
          ∑ i, ∑ e, (a e * G.edgeFlow f e + b e + a e * G.playerEdgeFlow f i e) *
              (G.playerEdgeFlow g i e - G.playerEdgeFlow f i e) =
          ∑ e, ∑ i, (a e * G.edgeFlow f e + b e + a e * G.playerEdgeFlow f i e) *
              (G.playerEdgeFlow g i e - G.playerEdgeFlow f i e) := Finset.sum_comm
      have hc2 :
          ∑ i, ∑ e, (a e * G.edgeFlow g e + b e + a e * G.playerEdgeFlow g i e) *
              (G.playerEdgeFlow f i e - G.playerEdgeFlow g i e) =
          ∑ e, ∑ i, (a e * G.edgeFlow g e + b e + a e * G.playerEdgeFlow g i e) *
              (G.playerEdgeFlow f i e - G.playerEdgeFlow g i e) := Finset.sum_comm
      rw [hc1, hc2, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← Finset.sum_add_distrib]
      have h1 : ∑ i, ((a e * G.edgeFlow f e + b e + a e * G.playerEdgeFlow f i e) *
            (G.playerEdgeFlow g i e - G.playerEdgeFlow f i e) +
          (a e * G.edgeFlow g e + b e + a e * G.playerEdgeFlow g i e) *
            (G.playerEdgeFlow f i e - G.playerEdgeFlow g i e)) =
          ∑ i, (-a e * (G.edgeFlow f e - G.edgeFlow g e) *
              (G.playerEdgeFlow f i e - G.playerEdgeFlow g i e) -
            a e * (G.playerEdgeFlow f i e - G.playerEdgeFlow g i e) ^ 2) :=
        Finset.sum_congr rfl fun i _ => by ring
      rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
      change -a e * (G.edgeFlow f e - G.edgeFlow g e) * (G.edgeFlow f e - G.edgeFlow g e) - _ = _
      ring
    linarith
  have hterm_nn : ∀ e ∈ (Finset.univ : Finset E),
      0 ≤ a e * (G.edgeFlow f e - G.edgeFlow g e) ^ 2 +
        ∑ i, a e * (G.playerEdgeFlow f i e - G.playerEdgeFlow g i e) ^ 2 := fun e _ =>
    add_nonneg (mul_nonneg (ha e) (sq_nonneg _))
      (Finset.sum_nonneg fun i _ => mul_nonneg (ha e) (sq_nonneg _))
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).1
    (le_antisymm hmono_nonpos (Finset.sum_nonneg hterm_nn))
  have ha_eq : ∀ e, a e * G.edgeFlow f e = a e * G.edgeFlow g e := fun e => by
    have hz := hzero e (Finset.mem_univ e)
    have h1 : 0 ≤ a e * (G.edgeFlow f e - G.edgeFlow g e) ^ 2 := mul_nonneg (ha e) (sq_nonneg _)
    have h2 : 0 ≤ ∑ i, a e * (G.playerEdgeFlow f i e - G.playerEdgeFlow g i e) ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (ha e) (sq_nonneg _)
    have hsq0 : a e * (G.edgeFlow f e - G.edgeFlow g e) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.1 hsq0 with ha0 | hdiff0
    · simp [ha0]
    · have := eq_of_sub_eq_zero (sq_eq_zero_iff.1 hdiff0)
      rw [this]
  have ha_player_eq : ∀ e i, a e * G.playerEdgeFlow f i e = a e * G.playerEdgeFlow g i e := by
    intro e i
    have hz := hzero e (Finset.mem_univ e)
    have h1 : 0 ≤ a e * (G.edgeFlow f e - G.edgeFlow g e) ^ 2 := mul_nonneg (ha e) (sq_nonneg _)
    have h2_nn : ∀ j ∈ (Finset.univ : Finset ι),
        0 ≤ a e * (G.playerEdgeFlow f j e - G.playerEdgeFlow g j e) ^ 2 :=
      fun j _ => mul_nonneg (ha e) (sq_nonneg _)
    have hsum0 : ∑ j, a e * (G.playerEdgeFlow f j e - G.playerEdgeFlow g j e) ^ 2 = 0 := by
      linarith [Finset.sum_nonneg h2_nn]
    have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg h2_nn).1 hsum0 i (Finset.mem_univ i)
    rcases mul_eq_zero.1 hsq0 with ha0 | hdiff0
    · simp [ha0]
    · have := eq_of_sub_eq_zero (sq_eq_zero_iff.1 hdiff0)
      rw [this]
  have hb_eq : ∑ e, b e * G.edgeFlow f e = ∑ e, b e * G.edgeFlow g e := by
    have hsimp (f₁ f₂ : ι → P → ℝ)
        (he : ∀ e, a e * G.edgeFlow f₁ e = a e * G.edgeFlow f₂ e)
        (hp : ∀ e i, a e * G.playerEdgeFlow f₁ i e = a e * G.playerEdgeFlow f₂ i e) :
        ∑ i, ∑ e, (a e * G.edgeFlow f₁ e + b e + a e * G.playerEdgeFlow f₁ i e) *
            (G.playerEdgeFlow f₂ i e - G.playerEdgeFlow f₁ i e) =
          ∑ e, b e * G.edgeFlow f₂ e - ∑ e, b e * G.edgeFlow f₁ e := by
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hterm (i : ι) :
          (a e * G.edgeFlow f₁ e + b e + a e * G.playerEdgeFlow f₁ i e) *
              (G.playerEdgeFlow f₂ i e - G.playerEdgeFlow f₁ i e) =
            b e * (G.playerEdgeFlow f₂ i e - G.playerEdgeFlow f₁ i e) := by
        have h1 : a e * (G.playerEdgeFlow f₂ i e - G.playerEdgeFlow f₁ i e) = 0 := by
          linarith [hp e i]
        calc (a e * G.edgeFlow f₁ e + b e + a e * G.playerEdgeFlow f₁ i e) *
              (G.playerEdgeFlow f₂ i e - G.playerEdgeFlow f₁ i e)
            = (G.edgeFlow f₁ e + G.playerEdgeFlow f₁ i e) *
                (a e * (G.playerEdgeFlow f₂ i e - G.playerEdgeFlow f₁ i e)) +
              b e * (G.playerEdgeFlow f₂ i e - G.playerEdgeFlow f₁ i e) := by ring
          _ = b e * (G.playerEdgeFlow f₂ i e - G.playerEdgeFlow f₁ i e) := by
              rw [h1, mul_zero, zero_add]
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
      change b e * (G.edgeFlow f₂ e - G.edgeFlow f₁ e) = _
      ring
    have hfg := hsimp f g ha_eq ha_player_eq
    have hgf := hsimp g f (fun e => (ha_eq e).symm) (fun e i => (ha_player_eq e i).symm)
    linarith
  rw [G.cost_eq_sum_edgeFlow, G.cost_eq_sum_edgeFlow]
  simp_rw [hl, mul_add, Finset.sum_add_distrib]
  have ha_sq : ∑ e, G.edgeFlow f e * (a e * G.edgeFlow f e) =
      ∑ e, G.edgeFlow g e * (a e * G.edgeFlow g e) :=
    Finset.sum_congr rfl fun e _ => by
      have h1 := ha_eq e
      calc G.edgeFlow f e * (a e * G.edgeFlow f e)
          = (a e * G.edgeFlow f e) * G.edgeFlow f e := by ring
        _ = (a e * G.edgeFlow g e) * G.edgeFlow f e := by rw [h1]
        _ = G.edgeFlow g e * (a e * G.edgeFlow f e) := by ring
        _ = G.edgeFlow g e * (a e * G.edgeFlow g e) := by rw [h1]
  have hb_comm : ∑ e, G.edgeFlow f e * b e = ∑ e, G.edgeFlow g e * b e := by
    simpa only [mul_comm] using hb_eq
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
  intro j
  cases j with
  | inl b =>
    refine ⟨fun p => div_nonneg ((hf i₀).nonneg p) zero_le_two,
      fun p hp => by dsimp only [splitFlow]; rw [(hf i₀).zero_of_ne p hp, zero_div], ?_⟩
    have hfilt : (Finset.univ.filter fun p =>
        (G.splitPlayer i₀).commodity p = (G.splitPlayer i₀).playerCommodity (.inl b)) =
        (Finset.univ.filter fun p => G.commodity p = G.playerCommodity i₀) := by
      refine Finset.ext fun p => ?_
      rw [Finset.mem_filter, Finset.mem_filter]
      rfl
    change (∑ p ∈ Finset.univ.filter _, f i₀ p / 2) = G.rate i₀ / 2
    rw [hfilt, ← Finset.sum_div, (hf i₀).sum_eq]
  | inr j =>
    refine ⟨(hf j.val).nonneg, (hf j.val).zero_of_ne, ?_⟩
    have hfilt : (Finset.univ.filter fun p =>
        (G.splitPlayer i₀).commodity p = (G.splitPlayer i₀).playerCommodity (.inr j)) =
        (Finset.univ.filter fun p => G.commodity p = G.playerCommodity j.val) :=
      Finset.ext fun p => by rw [Finset.mem_filter, Finset.mem_filter]; rfl
    change (∑ p ∈ Finset.univ.filter _, f j.val p) = G.rate j.val
    rw [hfilt, (hf j.val).sum_eq]

theorem isFeasible_mergeFlow [DecidableEq K] [DecidableEq ι] {f' : SplitPlayer ι i₀ → P → ℝ}
    (hf' : (G.splitPlayer i₀).IsFeasible f') :
    G.IsFeasible (mergeFlow i₀ f') := by
  intro i
  by_cases hi : i = i₀
  · subst hi
    refine ⟨fun p => by
        simp only [mergeFlow, ↓reduceDIte]
        exact add_nonneg ((hf' (.inl false)).nonneg p) ((hf' (.inl true)).nonneg p),
      fun p hp => by
        simp only [mergeFlow, ↓reduceDIte]
        rw [(hf' (.inl false)).zero_of_ne p hp, (hf' (.inl true)).zero_of_ne p hp, add_zero], ?_⟩
    simp only [mergeFlow, ↓reduceDIte, Finset.sum_add_distrib]
    have h1 : ∑ p with G.commodity p = G.playerCommodity i, f' (.inl false) p = G.rate i / 2 :=
      (hf' (.inl false)).sum_eq
    have h2 : ∑ p with G.commodity p = G.playerCommodity i, f' (.inl true) p = G.rate i / 2 :=
      (hf' (.inl true)).sum_eq
    linarith
  · refine ⟨fun p => by simpa [mergeFlow, hi] using (hf' (.inr ⟨i, hi⟩)).nonneg p,
      fun p hp => by simpa [mergeFlow, hi] using (hf' (.inr ⟨i, hi⟩)).zero_of_ne p hp, ?_⟩
    have hsum : ∑ p with G.commodity p = G.playerCommodity i, mergeFlow i₀ f' i p =
        ∑ p with G.commodity p = G.playerCommodity i, f' (.inr ⟨i, hi⟩) p :=
      Finset.sum_congr rfl fun p _ => by simp [mergeFlow, hi]
    rw [hsum]
    exact (hf' (.inr ⟨i, hi⟩)).sum_eq

variable [DecidableEq E]

theorem edgeFlow_splitFlow [Fintype ι] [DecidableEq ι] (f : ι → P → ℝ) (e : E) :
    (G.splitPlayer i₀).edgeFlow (splitFlow i₀ f) e = G.edgeFlow f e := by
  rw [edgeFlow, edgeFlow, Fintype.sum_sum_type, Fintype.sum_bool,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have h1 : (G.splitPlayer i₀).playerEdgeFlow (splitFlow i₀ f) (.inl true) e +
      (G.splitPlayer i₀).playerEdgeFlow (splitFlow i₀ f) (.inl false) e =
      G.playerEdgeFlow f i₀ e := by
    have hfilt : (Finset.univ.filter fun p => e ∈ (G.splitPlayer i₀).resources p) =
        (Finset.univ.filter fun p => e ∈ G.resources p) :=
      Finset.ext fun p => by rw [Finset.mem_filter, Finset.mem_filter]; rfl
    change (∑ p ∈ Finset.univ.filter _, f i₀ p / 2) +
        (∑ p ∈ Finset.univ.filter _, f i₀ p / 2) =
      ∑ p ∈ Finset.univ.filter _, f i₀ p
    rw [hfilt, ← Finset.sum_div]
    ring
  have h2 : ∑ j : {j : ι // j ≠ i₀},
      (G.splitPlayer i₀).playerEdgeFlow (splitFlow i₀ f) (.inr j) e =
      ∑ j ∈ Finset.univ.erase i₀, G.playerEdgeFlow f j e :=
    (Finset.sum_subtype (Finset.univ.erase i₀) (p := (· ≠ i₀)) (fun _ => by simp)
      (fun j => G.playerEdgeFlow f j e)).symm
  rw [h1, h2]

theorem edgeFlow_mergeFlow [Fintype ι] [DecidableEq ι] (f' : SplitPlayer ι i₀ → P → ℝ) (e : E) :
    G.edgeFlow (mergeFlow i₀ f') e = (G.splitPlayer i₀).edgeFlow f' e := by
  rw [edgeFlow, edgeFlow, Fintype.sum_sum_type, Fintype.sum_bool,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have hfilt : (Finset.univ.filter fun p => e ∈ (G.splitPlayer i₀).resources p) =
      (Finset.univ.filter fun p => e ∈ G.resources p) :=
    Finset.ext fun p => by rw [Finset.mem_filter, Finset.mem_filter]; rfl
  have h1 : G.playerEdgeFlow (mergeFlow i₀ f') i₀ e =
      (G.splitPlayer i₀).playerEdgeFlow f' (.inl true) e +
        (G.splitPlayer i₀).playerEdgeFlow f' (.inl false) e := by
    change (∑ p ∈ Finset.univ.filter _, mergeFlow i₀ f' i₀ p) =
      (∑ p ∈ Finset.univ.filter _, f' (.inl true) p) +
      (∑ p ∈ Finset.univ.filter _, f' (.inl false) p)
    rw [hfilt]
    simp only [mergeFlow, ↓reduceDIte, Finset.sum_add_distrib]
    ring
  have h2 : ∑ j ∈ Finset.univ.erase i₀, G.playerEdgeFlow (mergeFlow i₀ f') j e =
      ∑ j : {j : ι // j ≠ i₀}, (G.splitPlayer i₀).playerEdgeFlow f' (.inr j) e := by
    rw [Finset.sum_subtype (Finset.univ.erase i₀) (p := (· ≠ i₀)) (fun _ => by simp)]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (∑ p ∈ Finset.univ.filter _, mergeFlow i₀ f' j.val p) =
      ∑ p ∈ Finset.univ.filter _, f' (.inr j) p
    rw [hfilt]
    exact Finset.sum_congr rfl fun p _ => by simp [mergeFlow, j.property]
  rw [h1, h2]

theorem cost_splitFlow [Fintype ι] [DecidableEq ι] [Finite E] (f : ι → P → ℝ) :
    (G.splitPlayer i₀).cost (splitFlow i₀ f) = G.cost f := by
  have := Fintype.ofFinite E
  rw [(G.splitPlayer i₀).cost_eq_sum_edgeFlow, G.cost_eq_sum_edgeFlow]
  exact Finset.sum_congr rfl fun e _ => by rw [G.edgeFlow_splitFlow i₀ f e]; rfl

theorem cost_mergeFlow [Fintype ι] [DecidableEq ι] [Finite E] (f' : SplitPlayer ι i₀ → P → ℝ) :
    G.cost (mergeFlow i₀ f') = (G.splitPlayer i₀).cost f' := by
  have := Fintype.ofFinite E
  rw [(G.splitPlayer i₀).cost_eq_sum_edgeFlow, G.cost_eq_sum_edgeFlow]
  exact Finset.sum_congr rfl fun e _ => by rw [G.edgeFlow_mergeFlow i₀ f' e]; rfl

/-- **Splitting a player preserves optimal flows and optimal cost** ([Roughgarden2007Routing],
Exercise 18.9, p. 486): `f` is socially optimal for `G` if and only if `splitFlow i₀ f` is socially
optimal for `G.splitPlayer i₀` (with the exact same cost). -/
theorem isOptimal_splitFlow_iff [DecidableEq K] [Fintype ι] [DecidableEq ι] [Finite E]
    {f : ι → P → ℝ} :
    G.IsOptimal f ↔ (G.splitPlayer i₀).IsOptimal (splitFlow i₀ f) := by
  refine ⟨fun ⟨hf, hopt⟩ => ⟨G.isFeasible_splitFlow i₀ hf, fun g' hg' => ?_⟩,
    fun ⟨hf', hopt'⟩ => ⟨?_, fun g hg => ?_⟩⟩
  · rw [G.cost_splitFlow, ← G.cost_mergeFlow i₀ g']
    exact hopt _ (G.isFeasible_mergeFlow i₀ hg')
  · have hmerge : mergeFlow i₀ (splitFlow i₀ f) = f := by
      funext i p
      by_cases hi : i = i₀
      · subst hi; simp [mergeFlow, splitFlow]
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

private theorem splittingParadox_sum_resources (g : Fin 4 → ℝ) (e : Fin 3) :
    (∑ p with e ∈ splittingParadoxGame.resources p, g p) =
      match e with
      | 0 => g 0
      | 1 => g 1 + g 2
      | 2 => g 3 := by
  rw [Finset.sum_filter, Fin.sum_univ_four]
  fin_cases e <;> simp [splittingParadoxGame]

private theorem splittingParadox_playerEdgeFlow (f : Fin 2 → Fin 4 → ℝ) (i : Fin 2) (e : Fin 3) :
    splittingParadoxGame.playerEdgeFlow f i e =
      match e with
      | 0 => f i 0
      | 1 => f i 1 + f i 2
      | 2 => f i 3 :=
  splittingParadox_sum_resources (f i) e

private theorem splittingParadox_split_playerEdgeFlow (f : SplitPlayer (Fin 2) 0 → Fin 4 → ℝ)
    (i : SplitPlayer (Fin 2) 0) (e : Fin 3) :
    (splittingParadoxGame.splitPlayer 0).playerEdgeFlow f i e =
      match e with
      | 0 => f i 0
      | 1 => f i 1 + f i 2
      | 2 => f i 3 :=
  splittingParadox_sum_resources (f i) e

/-- `splittingParadoxOpt` is socially optimal for `splittingParadoxGame` with exact cost `5 / 2`. -/
theorem splittingParadoxOpt_isOptimal :
    splittingParadoxGame.IsOptimal splittingParadoxOpt ∧
      splittingParadoxGame.cost splittingParadoxOpt = 5 / 2 := by
  have hopt_cost : splittingParadoxGame.cost splittingParadoxOpt = 5 / 2 := by
    rw [splittingParadoxGame.cost_eq_sum_edgeFlow, Fin.sum_univ_three]
    simp_rw [edgeFlow, Fin.sum_univ_two, splittingParadox_playerEdgeFlow]
    simp [splittingParadoxOpt, splittingParadoxGame]
    norm_num
  refine ⟨⟨fun i => ?_, fun g hg => ?_⟩, hopt_cost⟩
  · fin_cases i
    · refine ⟨fun p => by fin_cases p <;> norm_num [splittingParadoxOpt],
        fun p hp => by fin_cases p <;> simp [splittingParadoxGame, splittingParadoxOpt] at hp ⊢, ?_⟩
      simp [splittingParadoxGame, splittingParadoxOpt, Finset.sum_filter, Fin.sum_univ_four]
    · refine ⟨fun p => by fin_cases p <;> norm_num [splittingParadoxOpt],
        fun p hp => by fin_cases p <;> simp [splittingParadoxGame, splittingParadoxOpt] at hp ⊢, ?_⟩
      simp [splittingParadoxGame, splittingParadoxOpt, Finset.sum_filter, Fin.sum_univ_four]
      norm_num
  · rw [hopt_cost, splittingParadoxGame.cost_eq_sum_edgeFlow, Fin.sum_univ_three]
    simp_rw [edgeFlow, Fin.sum_univ_two, splittingParadox_playerEdgeFlow]
    simp only [splittingParadoxGame]
    have h02 : g 0 2 = 0 := (hg 0).zero_of_ne 2 (by decide)
    have h03 : g 0 3 = 0 := (hg 0).zero_of_ne 3 (by decide)
    have h10 : g 1 0 = 0 := (hg 1).zero_of_ne 0 (by decide)
    have h11 : g 1 1 = 0 := (hg 1).zero_of_ne 1 (by decide)
    have hs0 : g 0 0 + g 0 1 = 1 := by
      have h := (hg 0).sum_eq
      simpa [splittingParadoxGame, Finset.sum_filter, Fin.sum_univ_four] using h
    have hs1 : g 1 2 + g 1 3 = 1 := by
      have h := (hg 1).sum_eq
      simpa [splittingParadoxGame, Finset.sum_filter, Fin.sum_univ_four] using h
    rw [h02, h03, h10, h11]
    have hg00 : g 0 0 = 1 - g 0 1 := by linarith
    have hg13 : g 1 3 = 1 - g 1 2 := by linarith
    rw [hg00, hg13]
    nlinarith [sq_nonneg (g 0 1), sq_nonneg (g 0 1 + g 1 2 - 1 / 2)]

/-- `splittingParadoxEq` is an equilibrium of `splittingParadoxGame` with exact cost `64 / 25`. -/
theorem splittingParadoxEq_isEquilibrium :
    splittingParadoxGame.IsEquilibrium splittingParadoxEq ∧
      splittingParadoxGame.cost splittingParadoxEq = 64 / 25 := by
  have hcost : splittingParadoxGame.cost splittingParadoxEq = 64 / 25 := by
    rw [splittingParadoxGame.cost_eq_sum_edgeFlow, Fin.sum_univ_three]
    simp_rw [edgeFlow, Fin.sum_univ_two, splittingParadox_playerEdgeFlow]
    simp [splittingParadoxEq, splittingParadoxGame]
    norm_num
  refine ⟨(isEquilibrium_iff_affine_vi (a := ![1, 2, 0]) (b := ![0, 0, 2])
    (fun e => by fin_cases e <;> norm_num)
    (fun e x => by fin_cases e <;> simp [splittingParadoxGame])).2 ⟨fun i => ?_, fun i g hg => ?_⟩,
    hcost⟩
  · fin_cases i
    · refine ⟨fun p => by fin_cases p <;> norm_num [splittingParadoxEq],
        fun p hp => by fin_cases p <;> simp [splittingParadoxGame, splittingParadoxEq] at hp ⊢, ?_⟩
      simp [splittingParadoxGame, splittingParadoxEq, Finset.sum_filter, Fin.sum_univ_four]
      norm_num
    · refine ⟨fun p => by fin_cases p <;> norm_num [splittingParadoxEq],
        fun p hp => by fin_cases p <;> simp [splittingParadoxGame, splittingParadoxEq] at hp ⊢, ?_⟩
      simp [splittingParadoxGame, splittingParadoxEq, Finset.sum_filter, Fin.sum_univ_four]
      norm_num
  · rw [Fin.sum_univ_three]
    simp_rw [splittingParadox_sum_resources, edgeFlow, Fin.sum_univ_two,
      splittingParadox_playerEdgeFlow]
    simp only [splittingParadoxEq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    fin_cases i
    · have h2 : g 2 = 0 := hg.zero_of_ne 2 (by decide)
      have h3 : g 3 = 0 := hg.zero_of_ne 3 (by decide)
      have hsum : g 0 + g 1 = 1 := by
        simpa [splittingParadoxGame, Finset.sum_filter, Fin.sum_univ_four] using hg.sum_eq
      rw [h2, h3]
      norm_num
      linarith
    · have h0 : g 0 = 0 := hg.zero_of_ne 0 (by decide)
      have h1 : g 1 = 0 := hg.zero_of_ne 1 (by decide)
      have hsum : g 2 + g 3 = 1 := by
        simpa [splittingParadoxGame, Finset.sum_filter, Fin.sum_univ_four] using hg.sum_eq
      rw [h0, h1]
      norm_num
      linarith

/-- `splittingParadoxSplitEq` is an equilibrium of `splittingParadoxGame.splitPlayer 0` with exact
cost `124 / 49`. -/
theorem splittingParadoxSplitEq_isEquilibrium :
    (splittingParadoxGame.splitPlayer 0).IsEquilibrium splittingParadoxSplitEq ∧
      (splittingParadoxGame.splitPlayer 0).cost splittingParadoxSplitEq = 124 / 49 := by
  have hsub : (Finset.univ : Finset {j : Fin 2 // j ≠ 0}) = {⟨1, by decide⟩} := by
    refine Finset.ext fun j => ?_
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    rcases j with ⟨j, hj⟩
    fin_cases j
    · exact absurd rfl hj
    · rfl
  have hedge (e : Fin 3) :
      (splittingParadoxGame.splitPlayer 0).edgeFlow splittingParadoxSplitEq e =
        match e with | 0 => 6 / 7 | 1 => 4 / 7 | 2 => 4 / 7 := by
    rw [edgeFlow, Fintype.sum_sum_type, Fintype.sum_bool, hsub, Finset.sum_singleton]
    fin_cases e <;>
      simp [splittingParadox_split_playerEdgeFlow, splittingParadoxSplitEq] <;> norm_num
  have hcost : (splittingParadoxGame.splitPlayer 0).cost splittingParadoxSplitEq = 124 / 49 := by
    rw [(splittingParadoxGame.splitPlayer 0).cost_eq_sum_edgeFlow, Fin.sum_univ_three]
    simp_rw [hedge]
    simp only [splitPlayer, splittingParadoxGame]
    norm_num
  refine ⟨(isEquilibrium_iff_affine_vi (G := splittingParadoxGame.splitPlayer 0)
    (a := ![1, 2, 0]) (b := ![0, 0, 2])
    (fun e => by fin_cases e <;> norm_num)
    (fun e x => by fin_cases e <;> simp [splitPlayer, splittingParadoxGame])).2
      ⟨fun i => ?_, fun i g hg => ?_⟩, hcost⟩
  · rcases i with b | ⟨j, hj⟩
    · refine ⟨fun p => by fin_cases p <;> norm_num [splittingParadoxSplitEq],
        fun p hp => by
          fin_cases p <;> simp [splitPlayer, splittingParadoxGame, splittingParadoxSplitEq] at hp ⊢,
        ?_⟩
      simp [splitPlayer, splittingParadoxGame, splittingParadoxSplitEq, Finset.sum_filter,
        Fin.sum_univ_four]
      norm_num
    · fin_cases j
      · exact absurd rfl hj
      · refine ⟨fun p => by fin_cases p <;> norm_num [splittingParadoxSplitEq],
          fun p hp => by
            fin_cases p <;>
              simp [splitPlayer, splittingParadoxGame, splittingParadoxSplitEq] at hp ⊢,
          ?_⟩
        simp [splitPlayer, splittingParadoxGame, splittingParadoxSplitEq, Finset.sum_filter,
          Fin.sum_univ_four]
        norm_num
  · rw [Fin.sum_univ_three]
    simp_rw [show ∀ e, (∑ p with e ∈ (splittingParadoxGame.splitPlayer 0).resources p, g p) =
        match e with | 0 => g 0 | 1 => g 1 + g 2 | 2 => g 3 from
        splittingParadox_sum_resources g,
      hedge, splittingParadox_split_playerEdgeFlow]
    simp only [splittingParadoxSplitEq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rcases i with b | ⟨j, hj⟩
    · have h2 : g 2 = 0 := hg.zero_of_ne 2 (by simp [splitPlayer, splittingParadoxGame])
      have h3 : g 3 = 0 := hg.zero_of_ne 3 (by simp [splitPlayer, splittingParadoxGame])
      have hsum : g 0 + g 1 = 1 / 2 := by
        simpa [splitPlayer, splittingParadoxGame, Finset.sum_filter, Fin.sum_univ_four] using
          hg.sum_eq
      rw [h2, h3]
      norm_num
      linarith
    · fin_cases j
      · exact absurd rfl hj
      · have h0 : g 0 = 0 := hg.zero_of_ne 0 (by simp [splitPlayer, splittingParadoxGame])
        have h1 : g 1 = 0 := hg.zero_of_ne 1 (by simp [splitPlayer, splittingParadoxGame])
        have hsum : g 2 + g 3 = 1 := by
          simpa [splitPlayer, splittingParadoxGame, Finset.sum_filter, Fin.sum_univ_four] using
            hg.sum_eq
        rw [h0, h1]
        norm_num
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
