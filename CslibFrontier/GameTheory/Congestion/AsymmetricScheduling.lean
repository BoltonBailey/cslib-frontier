/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Multidigraph.Connectivity
public import CslibFrontier.GameTheory.Congestion.Weighted
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.GameTheory.Congestion.WeightedAffine
import Mathlib.Algebra.Field.GeomSum
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymmetric parallel-link scheduling games and tight affine price of anarchy

In an **asymmetric parallel-link scheduling game** ([Roughgarden2007Routing], Exercise 18.3, p. 485;
[Suri2007]; [CaragiannisFlamminiKaklamanisKanellopoulosMoscardelli2011]), finitely many players
`i : ι` with demand weights `weight i` each select a single link from a player-specific subset
`allowed i : Finset E` of parallel links `E`, paying `weight i * latency e (load s e)` on their
chosen link `e`.

This module formalizes both parts of [Roughgarden2007Routing], Exercise 18.3 (p. 485):

1. **Part (a) — Reduction to directed atomic selfish routing** (`AtomicRoutingGame`,
   `AsymmetricSchedulingGame.toAtomicRoutingGame`, `AsymmetricSchedulingGame.reductionPathEquiv`,
   `AsymmetricSchedulingGame.toAtomicRoutingGame_cost_eq`,
   `AsymmetricSchedulingGame.toAtomicRoutingGame_isPureNash_iff`): every asymmetric parallel-link
   scheduling game is cost- and equilibrium-isomorphic to a single-sink directed multigraph atomic
   selfish routing game whose arc latencies consist solely of the original link latencies plus the
   all-zero latency function. Each player `i` gets a source vertex `source i` connected by
   zero-latency feeder arcs to entry vertices `entry e` for `e ∈ allowed i`, and each `entry e`
   connects to the common `sink` via a single arc carrying `latency e`; simple directed
   `source i`–`sink` paths are in exact bijection with `allowed i`.
2. **Part (b) — Exact affine price of anarchy** (`5 / 2` unweighted and `(3 + √5) / 2` weighted):
   * Embedding `AsymmetricSchedulingGame` into `WeightedCongestionGame` (and `CongestionGame` when
     all weights equal `1`) immediately yields the upper bounds `5 / 2` (unweighted,
     `AsymmetricSchedulingGame.socialCost_le_five_halves_mul_of_isPureNash`) and `(3 + √5) / 2`
     (weighted, `AsymmetricSchedulingGame.socialCost_le_golden_mul_of_isPureNash`).
   * **Weighted lower bound `(3 + √5) / 2`** (`weightedChain`,
     `exists_weighted_socialCost_gt_mul_of_lt_golden`): an `(L + 1)`-player, `(L + 2)`-link chain
     with weights `φ ^ i` (`φ = (1 + √5) / 2`), linear latencies `φ ^ (2 * (L - e)) * x`, and
     two-link strategy sets `{i, i + 1}` has an exact pure Nash equilibrium achieving social-cost
     ratio `(L + 1) / (L + φ ^ 2) * φ ^ 2 → (3 + √5) / 2`.
   * **Unweighted lower bound `5 / 2`** (`unweightedTreeTail`,
     `exists_unweighted_socialCost_gt_mul_of_lt_five_halves`): a layered binary-tree-plus-tail
     family of parallel links with linear latencies `(2 / 3) ^ ℓ * x` on tree levels `0 ≤ ℓ ≤ k`
     and `(2 / 3) ^ k * (1 / 2) ^ min(t, L - 1) * x` on length-`L` geometric tails has two-link
     strategy sets and an exact pure Nash equilibrium achieving social-cost ratio
     `((20 - 4 * (1 / 2) ^ L) * (4 / 3) ^ k - 12) / (8 * (4 / 3) ^ k - 4) → 5 / 2`.

## Main definitions

* `Cslib.GameTheory.AsymmetricSchedulingGame`: parallel-link scheduling game with player-specific
  allowed link sets `allowed : ι → Finset E`.
* `Cslib.GameTheory.AtomicRoutingGame`: directed multigraph atomic selfish routing game over
  `Cslib.Multidigraph.IsDipath`.
* `Cslib.GameTheory.AsymmetricSchedulingGame.toAtomicRoutingGame`: exact reduction of Exercise
  18.3(a) using only the original latencies and `0`.
* `Cslib.GameTheory.AsymmetricSchedulingGame.weightedChain`: `(L + 1)`-player weighted chain
  approaching `(3 + √5) / 2`.
* `Cslib.GameTheory.AsymmetricSchedulingGame.unweightedTreeTail`: unweighted tree-plus-tail family
  approaching `5 / 2`.

## Main results

* `Cslib.GameTheory.AsymmetricSchedulingGame.reductionPathEquiv`,
  `Cslib.GameTheory.AsymmetricSchedulingGame.toAtomicRoutingGame_latency_mem`,
  `Cslib.GameTheory.AsymmetricSchedulingGame.toAtomicRoutingGame_cost_eq`,
  `Cslib.GameTheory.AsymmetricSchedulingGame.toAtomicRoutingGame_isPureNash_iff`
  ([Roughgarden2007Routing], Exercise 18.3(a), p. 485).
* `Cslib.GameTheory.AsymmetricSchedulingGame.socialCost_le_golden_mul_of_isPureNash`,
  `Cslib.GameTheory.AsymmetricSchedulingGame.exists_weighted_socialCost_gt_mul_of_lt_golden`,
  `Cslib.GameTheory.AsymmetricSchedulingGame.socialCost_le_five_halves_mul_of_isPureNash`,
  `Cslib.GameTheory.AsymmetricSchedulingGame.exists_unweighted_socialCost_gt_mul_of_lt_five_halves`
  ([Roughgarden2007Routing], Exercise 18.3(b), p. 485).

## References

* [AwerbuchAzarEpstein2005]
* [CaragiannisFlamminiKaklamanisKanellopoulosMoscardelli2011]
* [Roughgarden2007Routing]
* [Suri2007]
-/

public section

namespace Cslib.GameTheory

open Finset

/-! ### Asymmetric parallel-link scheduling games -/

/-- An **asymmetric parallel-link scheduling game** ([Roughgarden2007Routing], Exercise 18.3,
p. 485): each player `i : ι` has demand `weight i` and chooses a single link from its prescribed
subset `allowed i : Finset E`, incurring per-unit latency `latency e (load s e)`. -/
structure AsymmetricSchedulingGame (ι E : Type*) where
  /-- The subset of parallel links permitted to player `i`. -/
  allowed : ι → Finset E
  /-- The demand weight routed by player `i`. -/
  weight : ι → ℝ
  /-- The per-unit latency of link `e` as a function of total load on `e`. -/
  latency : E → ℝ → ℝ

namespace AsymmetricSchedulingGame

variable {ι E : Type*} (G : AsymmetricSchedulingGame ι E)

/-- A strategy of player `i` in `G`: a single permitted link `e ∈ G.allowed i`. -/
abbrev Strategy (i : ι) : Type _ :=
  {e : E // e ∈ G.allowed i}

/-- View `G` as a `WeightedCongestionGame` with singleton resource sets `{a.val}`. -/
@[expose] def toWeightedCongestionGame : WeightedCongestionGame ι G.Strategy E where
  resources _ a := {a.val}
  weight := G.weight
  latency := G.latency

/-- The strategic cost game induced by `G`. -/
@[expose] def toCostGame [Fintype ι] [DecidableEq E] : CostGame ι G.Strategy :=
  G.toWeightedCongestionGame.toCostGame

/-- `G` has **affine latencies** if every link latency has the form `a e * x + b e` with
`a e, b e ≥ 0`. -/
@[expose] def HasAffineLatencies : Prop :=
  G.toWeightedCongestionGame.HasAffineLatencies

/-- Load on link `e` equals the total weight of players choosing `e`. -/
theorem load_eq_sum [Fintype ι] [DecidableEq E] (s : ∀ i, G.Strategy i) (e : E) :
    G.toWeightedCongestionGame.load s e = ∑ i with (s i).val = e, G.weight i := by
  simp [WeightedCongestionGame.load, toWeightedCongestionGame, eq_comm]

/-- Player `i`'s cost is `weight i * latency (s i).val (load s (s i).val)`. -/
theorem toCostGame_cost [Fintype ι] [DecidableEq E] (s : ∀ i, G.Strategy i) (i : ι) :
    G.toCostGame.cost i s =
      G.weight i * G.latency (s i).val (G.toWeightedCongestionGame.load s (s i).val) := by
  simp [toCostGame, WeightedCongestionGame.toCostGame, WeightedCongestionGame.unitCost,
    toWeightedCongestionGame]

/-- If the players choosing link `e` form a fiber of size at most one described by `opt`, then
the load on `e` is `0` when `opt = none` and `G.weight i₀` when `opt = some i₀`. -/
private theorem load_eq_of_fiber [Fintype ι] [DecidableEq E]
    (s : ∀ i, G.Strategy i) (e : E) (opt : Option ι)
    (h : ∀ i, (s i).val = e ↔ opt = some i) :
    G.toWeightedCongestionGame.load s e = opt.elim 0 G.weight := by
  rw [load_eq_sum]
  cases opt with
  | none => simp [h]
  | some i₀ =>
    refine Finset.sum_eq_single i₀ (fun i hi hne => ?_) fun hi₀ => ?_
    · exact absurd (Option.some.inj ((h i).mp (Finset.mem_filter.mp hi).2)).symm hne
    · exact absurd ((h i₀).mpr rfl) (by simpa using hi₀)

/-- Pure-Nash check when every player has nonnegative weight and all allowed links lie in
`{(s i).val, alt i}`. -/
private theorem isPureNash_of_two_allowed [Fintype ι] [DecidableEq ι] [DecidableEq E]
    (s : ∀ i, G.Strategy i) (alt : ι → E)
    (hallowed : ∀ i, G.allowed i ⊆ {(s i).val, alt i})
    (hw : ∀ i, 0 ≤ G.weight i)
    (hdev : ∀ i,
      G.latency (s i).val (G.toWeightedCongestionGame.load s (s i).val) ≤
        G.latency (alt i) (G.toWeightedCongestionGame.load s (alt i) + G.weight i)) :
    G.toCostGame.IsPureNash s := by
  intro i a
  by_cases ha : a.val = (s i).val
  · rw [Subtype.ext ha, Function.update_eq_self]
  · have halt : a.val = alt i := by simpa [ha] using hallowed i a.property
    have hne : alt i ≠ (s i).val := halt ▸ ha
    rw [toCostGame_cost, toCostGame_cost, Function.update_self, halt]
    refine mul_le_mul_of_nonneg_left ?_ (hw i)
    rw [WeightedCongestionGame.load_update]
    simpa [toWeightedCongestionGame, halt, hne] using hdev i

/-- **Weighted affine price of anarchy upper bound `(3 + √5) / 2`** for asymmetric parallel-link
scheduling ([Roughgarden2007Routing], Exercise 18.3(b), p. 485). -/
theorem socialCost_le_golden_mul_of_isPureNash [Fintype ι] [DecidableEq ι] [DecidableEq E]
    (h : G.HasAffineLatencies) (hw : ∀ i, 0 ≤ G.weight i)
    {s : ∀ i, G.Strategy i} (hs : G.toCostGame.IsPureNash s) (s' : ∀ i, G.Strategy i) :
    G.toCostGame.socialCost s ≤ (3 + Real.sqrt 5) / 2 * G.toCostGame.socialCost s' :=
  G.toWeightedCongestionGame.socialCost_le_of_isPureNash h hw hs s'

/-- **Unweighted affine price of anarchy upper bound `5 / 2`** for asymmetric parallel-link
scheduling ([Roughgarden2007Routing], Exercise 18.3(b), p. 485). -/
theorem socialCost_le_five_halves_mul_of_isPureNash [Fintype ι] [DecidableEq ι] [DecidableEq E]
    [Finite E] (h : G.HasAffineLatencies) (hw : ∀ i, G.weight i = 1)
    {s : ∀ i, G.Strategy i} (hs : G.toCostGame.IsPureNash s) (s' : ∀ i, G.Strategy i) :
    G.toCostGame.socialCost s ≤ 5 / 2 * G.toCostGame.socialCost s' := by
  let C := G.toWeightedCongestionGame.toUniformCongestionGame 1
  have hcost : C.toCostGame = G.toCostGame :=
    G.toWeightedCongestionGame.toCostGame_toUniformCongestionGame 1 hw
  obtain ⟨a, b, ha, hb, hl⟩ := h
  have hC : C.HasAffineLatencies :=
    ⟨a, b, ha, hb, fun e k => by
      simp [C, WeightedCongestionGame.toUniformCongestionGame, hl]⟩
  rw [← hcost] at hs ⊢
  exact C.socialCost_le_of_isPureNash hC hs s'

end AsymmetricSchedulingGame

/-! ### Exercise 18.3(a): directed atomic selfish routing reduction -/

/-- A **directed multigraph atomic selfish routing game** ([Roughgarden2007Routing], Section 18.2.2,
pp. 465–466): each player `i : ι` routes demand `weight i` along a simple directed
`source i`–`sink i` path (`Cslib.Multidigraph.IsDipath`) in `(src, tgt : A → V)`. -/
structure AtomicRoutingGame (ι V A : Type*) where
  /-- Source endpoint of each directed arc. -/
  src : A → V
  /-- Target endpoint of each directed arc. -/
  tgt : A → V
  /-- Source vertex of player `i`. -/
  source : ι → V
  /-- Sink vertex of player `i`. -/
  sink : ι → V
  /-- Demand weight routed by player `i`. -/
  weight : ι → ℝ
  /-- Latency function of each directed arc. -/
  latency : A → ℝ → ℝ

namespace AtomicRoutingGame

variable {ι V A : Type*} (R : AtomicRoutingGame ι V A)

/-- A strategy of player `i`: a simple directed `source i`–`sink i` arc path. -/
abbrev Path (i : ι) : Type _ :=
  {q : List A // Multidigraph.IsDipath R.src R.tgt (R.source i) (R.sink i) q}

/-- Weighted atomic congestion game induced by `R`, using the arc set `q.val.toFinset` of each
simple path. -/
@[expose] def toWeightedCongestionGame [DecidableEq A] : WeightedCongestionGame ι R.Path A where
  resources _ q := q.val.toFinset
  weight := R.weight
  latency := R.latency

/-- Strategic cost game induced by `R`. -/
@[expose] def toCostGame [Fintype ι] [DecidableEq A] : CostGame ι R.Path :=
  R.toWeightedCongestionGame.toCostGame

end AtomicRoutingGame

namespace AsymmetricSchedulingGame

section RoutingReduction

/-- Vertices of the Exercise 18.3(a) reduction digraph: one source `source i` per player, one entry
node `entry e` per parallel link, and a common `sink`. -/
inductive ReductionVertex (ι E : Type*) where
  | source (i : ι)
  | entry (e : E)
  | sink
  deriving DecidableEq

/-- Directed arcs of the Exercise 18.3(a) reduction digraph: zero-latency feeder arcs
`source i → entry a.val` for each permitted link `a : G.Strategy i`, and one link arc
`entry e → sink` carrying `G.latency e` for each `e : E`. -/
inductive ReductionArc {ι E : Type*} (G : AsymmetricSchedulingGame ι E) where
  | feeder (i : ι) (a : G.Strategy i)
  | link (e : E)
  deriving DecidableEq

variable {ι E : Type*} (G : AsymmetricSchedulingGame ι E)

/-- Source endpoint of a reduction arc. -/
@[expose] def ReductionArc.src : ReductionArc G → ReductionVertex ι E
  | .feeder i _ => .source i
  | .link e => .entry e

/-- Target endpoint of a reduction arc. -/
@[expose] def ReductionArc.tgt : ReductionArc G → ReductionVertex ι E
  | .feeder _ a => .entry a.val
  | .link _ => .sink

/-- Arc latency in the reduction digraph: `0` on feeder arcs and `G.latency e` on `link e`. -/
@[expose] def ReductionArc.latency : ReductionArc G → ℝ → ℝ
  | .feeder _ _ => fun _ => 0
  | .link e => G.latency e

/-- **Directed atomic selfish routing reduction** ([Roughgarden2007Routing], Exercise 18.3(a),
p. 485): maps an asymmetric parallel-link scheduling game `G` to a single-sink directed multigraph
atomic routing game using only the original latencies of `G` and the all-zero latency function. -/
@[expose] def toAtomicRoutingGame :
    AtomicRoutingGame ι (ReductionVertex ι E) (ReductionArc G) where
  src := ReductionArc.src G
  tgt := ReductionArc.tgt G
  source := ReductionVertex.source
  sink _ := ReductionVertex.sink
  weight := G.weight
  latency := ReductionArc.latency G

/-- Every arc latency in `G.toAtomicRoutingGame` is either one of `G`'s link latencies or the
all-zero function ([Roughgarden2007Routing], Exercise 18.3(a), p. 485). -/
theorem toAtomicRoutingGame_latency_mem (a : ReductionArc G) :
    (∃ e : E, G.toAtomicRoutingGame.latency a = G.latency e) ∨
      G.toAtomicRoutingGame.latency a = fun _ => 0 := by
  cases a with
  | feeder _ _ => exact Or.inr rfl
  | link e => exact Or.inl ⟨e, rfl⟩

/-- The reduction preserves nonnegative affine latencies. -/
theorem HasAffineLatencies.toAtomicRoutingGame [DecidableEq ι] [DecidableEq E]
    {G : AsymmetricSchedulingGame ι E} (h : G.HasAffineLatencies) :
    G.toAtomicRoutingGame.toWeightedCongestionGame.HasAffineLatencies := by
  obtain ⟨a, b, ha, hb, hl⟩ := h
  exact ⟨fun | .feeder _ _ => 0 | .link e => a e, fun | .feeder _ _ => 0 | .link e => b e,
    fun | .feeder _ _ => le_rfl | .link e => ha e,
    fun | .feeder _ _ => le_rfl | .link e => hb e,
    fun | .feeder _ _ => fun _ => by simp [AtomicRoutingGame.toWeightedCongestionGame,
            AsymmetricSchedulingGame.toAtomicRoutingGame, ReductionArc.latency]
        | .link e => hl e⟩

/-- The canonical 2-arc dipath `[feeder i a, link a.val]` corresponding to strategy `a`. -/
@[expose] def reductionPath {i : ι} (a : G.Strategy i) : G.toAtomicRoutingGame.Path i :=
  ⟨[.feeder i a, .link a.val],
    List.isChain_cons_cons.mpr ⟨rfl, List.isChain_singleton _⟩,
    by simp [toAtomicRoutingGame, ReductionArc.tgt],
    fun _ he => by cases he; rfl,
    by simp,
    fun e he => by
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
        Option.some.injEq] at he
      subst he
      rfl⟩

/-- Every simple directed `source i`–`sink` path in `G.toAtomicRoutingGame` has the form
`reductionPath a` for a unique `a : G.Strategy i`. -/
theorem reductionPath_surjective {i : ι} (p : G.toAtomicRoutingGame.Path i) :
    ∃ a : G.Strategy i, p = G.reductionPath a := by
  obtain ⟨q, hchain, _, hhd, hnil, hlast⟩ := p
  rcases q with _ | ⟨e₁, qs⟩
  · cases hnil rfl
  cases e₁ with
  | link e => cases hhd _ rfl
  | feeder j a =>
    cases hhd _ rfl
    rcases qs with _ | ⟨e₂, rest⟩
    · cases hlast _ rfl
    cases e₂ with
    | feeder _ _ => cases (List.isChain_cons_cons.mp hchain).1
    | link e =>
      obtain rfl := ReductionVertex.entry.inj (List.isChain_cons_cons.mp hchain).1.symm
      rcases rest with _ | ⟨e₃, _⟩
      · exact ⟨a, rfl⟩
      · cases e₃ <;> cases (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hchain).2).1

/-- **Strategy-space bijection** between `G.Strategy i` and simple directed `source i`–`sink` paths
in `G.toAtomicRoutingGame` ([Roughgarden2007Routing], Exercise 18.3(a), p. 485). -/
noncomputable def reductionPathEquiv (i : ι) : G.Strategy i ≃ G.toAtomicRoutingGame.Path i :=
  Equiv.ofBijective G.reductionPath
    ⟨fun a b h => by
      have hval := congrArg Subtype.val h
      simp only [reductionPath, List.cons.injEq] at hval
      exact eq_of_heq (ReductionArc.feeder.inj hval.1).2,
     fun p => let ⟨a, ha⟩ := G.reductionPath_surjective p; ⟨a, ha.symm⟩⟩

@[simp]
theorem reductionPathEquiv_apply (i : ι) (a : G.Strategy i) :
    G.reductionPathEquiv i a = G.reductionPath a :=
  Equiv.ofBijective_apply G.reductionPath _ a

private theorem reduction_load_link [Fintype ι] [DecidableEq ι] [DecidableEq E]
    (s : ∀ i, G.Strategy i) (e : E) :
    G.toAtomicRoutingGame.toWeightedCongestionGame.load
        (fun j => G.reductionPath (s j)) (.link e) =
      G.toWeightedCongestionGame.load s e := by
  rw [WeightedCongestionGame.load, G.load_eq_sum]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j
  simp [AtomicRoutingGame.toWeightedCongestionGame, reductionPath, eq_comm]

/-- **Exact player-cost equivalence** between `G` and `G.toAtomicRoutingGame`
([Roughgarden2007Routing], Exercise 18.3(a), p. 485). -/
theorem toAtomicRoutingGame_cost_eq [Fintype ι] [DecidableEq ι] [DecidableEq E]
    (s : ∀ i, G.Strategy i) (i : ι) :
    G.toAtomicRoutingGame.toCostGame.cost i (fun j => G.reductionPath (s j)) =
      G.toCostGame.cost i s := by
  rw [G.toCostGame_cost, AtomicRoutingGame.toCostGame, WeightedCongestionGame.toCostGame_cost,
    WeightedCongestionGame.unitCost]
  have hres : G.toAtomicRoutingGame.toWeightedCongestionGame.resources i (G.reductionPath (s i)) =
      {.feeder i (s i), .link (s i).val} := by
    simp [AtomicRoutingGame.toWeightedCongestionGame, reductionPath]
  rw [hres, Finset.sum_pair (by rintro ⟨⟩), G.reduction_load_link]
  simp [AtomicRoutingGame.toWeightedCongestionGame, toAtomicRoutingGame, ReductionArc.latency]

/-- **Exact social-cost equivalence** between `G` and `G.toAtomicRoutingGame`. -/
theorem toAtomicRoutingGame_socialCost_eq [Fintype ι] [DecidableEq ι] [DecidableEq E]
    (s : ∀ i, G.Strategy i) :
    G.toAtomicRoutingGame.toCostGame.socialCost (fun j => G.reductionPath (s j)) =
      G.toCostGame.socialCost s :=
  Finset.sum_congr rfl fun i _ => G.toAtomicRoutingGame_cost_eq s i

/-- **Exact pure-Nash equivalence** between `G` and `G.toAtomicRoutingGame`
([Roughgarden2007Routing], Exercise 18.3(a), p. 485). -/
theorem toAtomicRoutingGame_isPureNash_iff [Fintype ι] [DecidableEq ι] [DecidableEq E]
    (s : ∀ i, G.Strategy i) :
    G.toAtomicRoutingGame.toCostGame.IsPureNash (fun j => G.reductionPath (s j)) ↔
      G.toCostGame.IsPureNash s := by
  have hupd (i : ι) (a : G.Strategy i) :
      Function.update (fun j => G.reductionPath (s j)) i (G.reductionPath a) =
        fun j => G.reductionPath (Function.update s i a j) :=
    funext fun j => (Function.apply_update (fun _ => G.reductionPath) s i a j).symm
  refine ⟨fun h i a => ?_, fun h i p => ?_⟩
  · simpa only [hupd, G.toAtomicRoutingGame_cost_eq] using h i (G.reductionPath a)
  · obtain ⟨a, rfl⟩ := G.reductionPath_surjective p
    simpa only [hupd, G.toAtomicRoutingGame_cost_eq] using h i a

end RoutingReduction

/-! ### Exercise 18.3(b): tight weighted `(3 + √5) / 2` chain -/

section WeightedLowerBound

/-- **Weighted linear parallel-link chain** of length `L + 1` ([Roughgarden2007Routing],
Exercise 18.3(b), p. 485): player `i : Fin (L + 1)` has demand `φ ^ i` and may choose link
`i.castSucc` or `i.succ`, and link `e : Fin (L + 2)` has linear latency `φ ^ (2 * (L - e)) * x`. -/
noncomputable def weightedChain (L : ℕ) :
    AsymmetricSchedulingGame (Fin (L + 1)) (Fin (L + 2)) where
  allowed i := {i.castSucc, i.succ}
  weight i := Real.goldenRatio ^ (i : ℕ)
  latency e x := Real.goldenRatio ^ (2 * (L - (e : ℕ))) * x

theorem weightedChain_hasAffineLatencies (L : ℕ) : (weightedChain L).HasAffineLatencies :=
  ⟨fun e => Real.goldenRatio ^ (2 * (L - (e : ℕ))), fun _ => 0,
    fun _ => pow_nonneg Real.goldenRatio_pos.le _, fun _ => le_rfl,
    fun _ _ => by simp [toWeightedCongestionGame, weightedChain]⟩

theorem weightedChain_weight_pos (L : ℕ) (i : Fin (L + 1)) : 0 < (weightedChain L).weight i :=
  pow_pos Real.goldenRatio_pos _

/-- Equilibrium profile of `weightedChain L`: each player `i` chooses `i.castSucc`. -/
noncomputable def weightedChainNE (L : ℕ) : ∀ i, (weightedChain L).Strategy i :=
  fun i => ⟨i.castSucc, by simp [weightedChain]⟩

/-- Benchmark profile of `weightedChain L`: each player `i` chooses `i.succ`. -/
noncomputable def weightedChainOpt (L : ℕ) : ∀ i, (weightedChain L).Strategy i :=
  fun i => ⟨i.succ, by simp [weightedChain]⟩

private theorem weightedChainNE_load (L : ℕ) (e : Fin (L + 2)) :
    (weightedChain L).toWeightedCongestionGame.load (weightedChainNE L) e =
      if (e : ℕ) < L + 1 then Real.goldenRatio ^ (e : ℕ) else 0 := by
  split_ifs with he
  · exact (weightedChain L).load_eq_of_fiber (weightedChainNE L) e (some ⟨e, he⟩) fun i => by
      simp [weightedChainNE, Fin.ext_iff, eq_comm]
  · exact (weightedChain L).load_eq_of_fiber (weightedChainNE L) e none fun i => by
      simp only [weightedChainNE, Fin.ext_iff, Fin.val_castSucc, reduceCtorEq, iff_false]
      omega

private theorem weightedChainOpt_load (L : ℕ) (e : Fin (L + 2)) :
    (weightedChain L).toWeightedCongestionGame.load (weightedChainOpt L) e =
      if 0 < (e : ℕ) then Real.goldenRatio ^ ((e : ℕ) - 1) else 0 := by
  split_ifs with he
  · exact (weightedChain L).load_eq_of_fiber (weightedChainOpt L) e (some ⟨e - 1, by omega⟩)
      fun i => by
        simp only [weightedChainOpt, Fin.ext_iff, Fin.val_succ, Option.some.injEq]
        omega
  · exact (weightedChain L).load_eq_of_fiber (weightedChainOpt L) e none fun i => by
      simp only [weightedChainOpt, Fin.ext_iff, Fin.val_succ, reduceCtorEq, iff_false]
      omega

/-- `weightedChainNE L` is a pure Nash equilibrium of `weightedChain L` for every `L`. -/
theorem isPureNash_weightedChainNE (L : ℕ) :
    (weightedChain L).toCostGame.IsPureNash (weightedChainNE L) := by
  refine (weightedChain L).isPureNash_of_two_allowed (weightedChainNE L) Fin.succ
    (fun _ => Finset.Subset.rfl) (fun i => (weightedChain_weight_pos L i).le) fun i => ?_
  rw [weightedChainNE_load, weightedChainNE_load]
  simp only [weightedChainNE, Fin.val_castSucc, Fin.val_succ, i.isLt, ↓reduceIte, weightedChain]
  split_ifs with hi
  · rw [show 2 * (L - (i : ℕ)) = 2 * (L - ((i : ℕ) + 1)) + 2 by omega, pow_add,
      Real.goldenRatio_sq, pow_succ]
    exact le_of_eq (by ring)
  · simp [show (i : ℕ) = L by omega]

/-- Exact social cost of `weightedChainNE L`: `(L + 1) * ((1 + √5) / 2) ^ (2 * L)`. -/
theorem socialCost_weightedChainNE (L : ℕ) :
    (weightedChain L).toCostGame.socialCost (weightedChainNE L) =
      ((L : ℝ) + 1) * ((1 + Real.sqrt 5) / 2) ^ (2 * L) := by
  have hterm (i : Fin (L + 1)) :
      (weightedChain L).toCostGame.cost i (weightedChainNE L) = Real.goldenRatio ^ (2 * L) := by
    rw [toCostGame_cost, weightedChainNE_load]
    simp only [weightedChainNE, Fin.val_castSucc, i.isLt, ↓reduceIte, weightedChain, ← pow_add]
    rw [show (i : ℕ) + (2 * (L - (i : ℕ)) + (i : ℕ)) = 2 * L by omega]
  simp [CostGame.socialCost, hterm, Real.goldenRatio]

/-- Exact social cost of `weightedChainOpt L` for `1 ≤ L`:
`(L + ((1 + √5) / 2) ^ 2) * ((1 + √5) / 2) ^ (2 * L - 2)`. -/
theorem socialCost_weightedChainOpt {L : ℕ} (hL : 1 ≤ L) :
    (weightedChain L).toCostGame.socialCost (weightedChainOpt L) =
      ((L : ℝ) + ((1 + Real.sqrt 5) / 2) ^ 2) * ((1 + Real.sqrt 5) / 2) ^ (2 * L - 2) := by
  rw [CostGame.socialCost, Fin.sum_univ_castSucc]
  have hcost (i : Fin (L + 1)) :
      (weightedChain L).toCostGame.cost i (weightedChainOpt L) =
        Real.goldenRatio ^ (2 * (i : ℕ) + 2 * (L - ((i : ℕ) + 1))) := by
    rw [toCostGame_cost, weightedChainOpt_load]
    simp only [weightedChainOpt, Fin.val_succ, Nat.succ_pos', ↓reduceIte,
      Nat.add_sub_cancel, weightedChain, ← pow_add]
    congr 1
    omega
  simp only [hcost, Fin.val_castSucc, Fin.val_last,
    show ∀ i : Fin L, 2 * (i : ℕ) + 2 * (L - ((i : ℕ) + 1)) = 2 * L - 2 from fun i => by omega,
    show 2 * L + 2 * (L - (L + 1)) = 2 + (2 * L - 2) by omega, pow_add,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.goldenRatio]
  ring

/-- **Tightness of `(3 + √5) / 2` for weighted affine asymmetric scheduling**
([Roughgarden2007Routing], Exercise 18.3(b), p. 485;
[CaragiannisFlamminiKaklamanisKanellopoulosMoscardelli2011]): for every `r < (3 + √5) / 2`, some
weighted linear asymmetric parallel-link scheduling game has a pure Nash equilibrium `s` and a
profile `s'` with `0 < socialCost s'` and `r * socialCost s' < socialCost s`. -/
theorem exists_weighted_socialCost_gt_mul_of_lt_golden {r : ℝ} (hr : r < (3 + Real.sqrt 5) / 2) :
    ∃ (L : ℕ) (s s' : ∀ i, (weightedChain L).Strategy i),
      (weightedChain L).HasAffineLatencies ∧
      (∀ i, 0 < (weightedChain L).weight i) ∧
      (weightedChain L).toCostGame.IsPureNash s ∧
      0 < (weightedChain L).toCostGame.socialCost s' ∧
      r * (weightedChain L).toCostGame.socialCost s' <
        (weightedChain L).toCostGame.socialCost s := by
  rw [show (3 + Real.sqrt 5) / 2 = Real.goldenRatio ^ 2 by grind [Real.goldenRatio_sq]] at hr
  obtain ⟨N, hN⟩ := exists_nat_gt ((r * Real.goldenRatio ^ 2 - Real.goldenRatio ^ 2) /
    (Real.goldenRatio ^ 2 - r))
  set L : ℕ := max N 1
  have hL1 : 1 ≤ L := le_max_right N 1
  have hlin : r * ((L : ℝ) + Real.goldenRatio ^ 2) < ((L : ℝ) + 1) * Real.goldenRatio ^ 2 := by
    have := (div_lt_iff₀ (sub_pos.2 hr)).1 (hN.trans_le (Nat.cast_le.2 (le_max_left N 1)))
    nlinarith
  have hφ : 0 < (1 + Real.sqrt 5) / 2 := Real.goldenRatio_pos
  refine ⟨L, weightedChainNE L, weightedChainOpt L, weightedChain_hasAffineLatencies L,
    weightedChain_weight_pos L, isPureNash_weightedChainNE L, ?_, ?_⟩
  · rw [socialCost_weightedChainOpt hL1]
    positivity
  · rw [socialCost_weightedChainNE L, socialCost_weightedChainOpt hL1]
    have hpow : ((1 + Real.sqrt 5) / 2) ^ (2 * L) =
        ((1 + Real.sqrt 5) / 2) ^ 2 * ((1 + Real.sqrt 5) / 2) ^ (2 * L - 2) := by
      rw [← pow_add, show 2 + (2 * L - 2) = 2 * L by omega]
    dsimp only [Real.goldenRatio] at hlin
    rw [hpow]
    nlinarith [mul_lt_mul_of_pos_right hlin (pow_pos hφ (2 * L - 2))]

end WeightedLowerBound

/-! ### Exercise 18.3(b): tight unweighted `5 / 2` tree-plus-tail family -/

section UnweightedLowerBound

/-- Append a bit `b` to a bitstring `v : Fin m → Bool`, padding indices `≥ m` with `b`. -/
private def appendBit {m n : ℕ} (v : Fin m → Bool) (b : Bool) : Fin n → Bool :=
  fun i => if h : (i : ℕ) < m then v ⟨i, h⟩ else b

private lemma appendBit_surj {m : ℕ} (w : Fin (m + 1) → Bool) :
    appendBit (fun i : Fin m => w i.castSucc) (w (Fin.last m)) = w := by
  funext i
  dsimp only [appendBit]
  split_ifs with hi
  · rfl
  · exact congrArg w (Fin.ext (show m = (i : ℕ) by omega))

/-- Players of `unweightedTreeTail k L`: binary-tree players on levels `0 ≤ ℓ ≤ k` and geometric-
tail players on levels `0 ≤ t < L` attached to each of the `2 ^ (k + 1)` leaves. -/
abbrev TreeTailPlayer (k L : ℕ) : Type :=
  (Σ ℓ : Fin (k + 1), (Fin (ℓ : ℕ) → Bool) × Bool) ⊕ ((Fin (k + 1) → Bool) × Fin L)

/-- Links of `unweightedTreeTail k L`: tree links on levels `0 ≤ ℓ ≤ k` and tail links on levels
`0 ≤ t ≤ L` for each of the `2 ^ (k + 1)` leaves. -/
abbrev TreeTailLink (k L : ℕ) : Type :=
  (Σ ℓ : Fin (k + 1), Fin (ℓ : ℕ) → Bool) ⊕ ((Fin (k + 1) → Bool) × Fin (L + 1))

/-- Equilibrium link of each player in `unweightedTreeTail k L`. -/
private def treeTailNELink (k L : ℕ) : TreeTailPlayer k L → TreeTailLink k L
  | .inl ⟨ℓ, (v, _)⟩ => .inl ⟨ℓ, v⟩
  | .inr (v, t) => .inr (v, t.castSucc)

/-- Benchmark (optimal) link of each player in `unweightedTreeTail k L`. -/
private def treeTailOptLink (k L : ℕ) : TreeTailPlayer k L → TreeTailLink k L
  | .inl ⟨ℓ, (v, b)⟩ =>
      if h : (ℓ : ℕ) + 1 < k + 1 then
        .inl ⟨⟨(ℓ : ℕ) + 1, h⟩, appendBit v b⟩
      else
        .inr (appendBit v b, 0)
  | .inr (v, t) => .inr (v, t.succ)

/-- Linear slope of each link in `unweightedTreeTail k L`. -/
private noncomputable def treeTailSlope (k L : ℕ) : TreeTailLink k L → ℝ
  | .inl ⟨ℓ, _⟩ => (2 / 3 : ℝ) ^ (ℓ : ℕ)
  | .inr (_, t) => (2 / 3 : ℝ) ^ k * (1 / 2 : ℝ) ^ (min (t : ℕ) (L - 1))

/-- **Unweighted linear parallel-link tree-plus-tail game** ([Roughgarden2007Routing],
Exercise 18.3(b), p. 485; [CaragiannisFlamminiKaklamanisKanellopoulosMoscardelli2011]): all players
have unit weight and two allowed links `{neLink, optLink}`, with pure linear link latencies. -/
noncomputable def unweightedTreeTail (k L : ℕ) :
    AsymmetricSchedulingGame (TreeTailPlayer k L) (TreeTailLink k L) where
  allowed p := {treeTailNELink k L p, treeTailOptLink k L p}
  weight _ := 1
  latency e x := treeTailSlope k L e * x

theorem unweightedTreeTail_hasAffineLatencies (k L : ℕ) :
    (unweightedTreeTail k L).HasAffineLatencies :=
  ⟨treeTailSlope k L, fun _ => 0,
    fun e => by cases e <;> dsimp [treeTailSlope] <;> positivity,
    fun _ => le_rfl,
    fun _ _ => by simp [toWeightedCongestionGame, unweightedTreeTail]⟩

theorem unweightedTreeTail_weight_eq_one (k L : ℕ) (p : TreeTailPlayer k L) :
    (unweightedTreeTail k L).weight p = 1 := by
  rw [unweightedTreeTail]

/-- Equilibrium profile of `unweightedTreeTail k L`. -/
noncomputable def treeTailNE (k L : ℕ) : ∀ p, (unweightedTreeTail k L).Strategy p :=
  fun p => ⟨treeTailNELink k L p, by simp [unweightedTreeTail]⟩

/-- Benchmark profile of `unweightedTreeTail k L`. -/
noncomputable def treeTailOpt (k L : ℕ) : ∀ p, (unweightedTreeTail k L).Strategy p :=
  fun p => ⟨treeTailOptLink k L p, by simp [unweightedTreeTail]⟩

private theorem treeTailNE_load_inl (k L : ℕ) (ℓ : Fin (k + 1)) (v : Fin (ℓ : ℕ) → Bool) :
    (unweightedTreeTail k L).toWeightedCongestionGame.load (treeTailNE k L) (.inl ⟨ℓ, v⟩) = 2 := by
  rw [load_eq_sum, Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [treeTailNE, treeTailNELink, unweightedTreeTail, reduceCtorEq, ↓reduceIte,
    Finset.sum_const_zero, add_zero, Sum.inl.injEq, Sigma.mk.inj_iff]
  rw [Finset.sum_eq_single ℓ (fun _ _ hne => by simp [hne]) (by simp), Fintype.sum_prod_type]
  simp

private theorem treeTailNE_load_inr (k L : ℕ) (v : Fin (k + 1) → Bool) (t : Fin (L + 1)) :
    (unweightedTreeTail k L).toWeightedCongestionGame.load (treeTailNE k L) (.inr (v, t)) =
      if (t : ℕ) < L then 1 else 0 := by
  rw [load_eq_sum, Finset.sum_filter, Fintype.sum_sum_type]
  simp only [treeTailNE, treeTailNELink, unweightedTreeTail, reduceCtorEq, ↓reduceIte,
    Finset.sum_const_zero, zero_add, Sum.inr.injEq, Fintype.sum_prod_type]
  split_ifs with ht
  · rw [Finset.sum_eq_single v (fun _ _ h => by simp [h]) (by simp),
      Finset.sum_eq_single ⟨t, ht⟩ (fun s _ h => by
        simp [Fin.ext_iff, show (s : ℕ) ≠ (t : ℕ) from fun h' => h (Fin.ext h')]) (by simp)]
    simp
  · exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun s _ => by
      simp [Fin.ext_iff, show (s : ℕ) ≠ (t : ℕ) by omega]

/-- `treeTailNE k L` is a pure Nash equilibrium of `unweightedTreeTail k L` for `1 ≤ L`. -/
theorem isPureNash_treeTailNE (k : ℕ) {L : ℕ} (hL : 1 ≤ L) :
    (unweightedTreeTail k L).toCostGame.IsPureNash (treeTailNE k L) := by
  refine (unweightedTreeTail k L).isPureNash_of_two_allowed (treeTailNE k L) (treeTailOptLink k L)
    (fun _ => Finset.Subset.rfl) (fun _ => zero_le_one) fun p => ?_
  dsimp only [treeTailNE]
  rcases p with ⟨ℓ, ⟨v, b⟩⟩ | ⟨v, t⟩
  · dsimp only [treeTailNELink, treeTailOptLink]
    rw [treeTailNE_load_inl]
    split_ifs with hℓ
    · rw [treeTailNE_load_inl]
      simp only [unweightedTreeTail, treeTailSlope, pow_succ]
      linarith
    · rw [treeTailNE_load_inr]
      simp only [unweightedTreeTail, Fin.val_zero, show 0 < L by omega, ↓reduceIte, treeTailSlope,
        Nat.zero_min, pow_zero, mul_one, show (ℓ : ℕ) = k by omega]
      linarith
  · dsimp only [treeTailNELink, treeTailOptLink]
    rw [treeTailNE_load_inr, treeTailNE_load_inr]
    simp only [unweightedTreeTail, Fin.val_castSucc, Fin.val_succ, t.isLt, ↓reduceIte,
      treeTailSlope, show min (t : ℕ) (L - 1) = (t : ℕ) by omega]
    split_ifs <;>
      [rw [show min ((t : ℕ) + 1) (L - 1) = (t : ℕ) + 1 by omega, pow_succ];
       rw [show min ((t : ℕ) + 1) (L - 1) = (t : ℕ) by omega]] <;>
      linarith

/-- Partial inverse of `treeTailOptLink k L`, returning `none` on the root link `ℓ = 0` and
`some p` on every other link. -/
private def treeTailOptPreimage (k L : ℕ) : TreeTailLink k L → Option (TreeTailPlayer k L)
  | .inl ⟨⟨0, _⟩, _⟩ => none
  | .inl ⟨⟨ℓ + 1, h⟩, w⟩ =>
      some (.inl ⟨⟨ℓ, by omega⟩, (fun i => w i.castSucc, w (Fin.last ℓ))⟩)
  | .inr (w, ⟨0, _⟩) =>
      some (.inl ⟨Fin.last k, (fun i => w i.castSucc, w (Fin.last k))⟩)
  | .inr (w, ⟨t + 1, h⟩) =>
      some (.inr (w, ⟨t, by omega⟩))

private theorem treeTailOptLink_eq_iff (k L : ℕ) (p : TreeTailPlayer k L) (e : TreeTailLink k L) :
    treeTailOptLink k L p = e ↔ treeTailOptPreimage k L e = some p := by
  constructor
  · rintro rfl
    rcases p with ⟨⟨ℓ, hℓ⟩, ⟨v, b⟩⟩ | ⟨v, ⟨t, ht⟩⟩
    · dsimp only [treeTailOptLink]
      split_ifs with h
      · simp only [treeTailOptPreimage, Option.some.injEq, Sum.inl.injEq, Sigma.mk.inj_iff,
          heq_eq_eq, Prod.mk.injEq, true_and]
        exact ⟨funext fun i => by simp [appendBit, i.isLt], by simp [appendBit]⟩
      · obtain rfl : k = ℓ := by omega
        change treeTailOptPreimage k L (.inr (appendBit v b, ⟨0, Nat.zero_lt_succ L⟩)) = _
        simp only [treeTailOptPreimage, Option.some.injEq, Sum.inl.injEq, Sigma.mk.inj_iff,
          Fin.last, heq_eq_eq, Prod.mk.injEq, true_and]
        exact ⟨funext fun i => by simp [appendBit, i.isLt], by simp [appendBit]⟩
    · rfl
  · rcases e with ⟨⟨_ | ℓ, hℓ⟩, w⟩ | ⟨w, ⟨_ | t, ht⟩⟩ <;>
      simp only [treeTailOptPreimage, reduceCtorEq, false_implies, Option.some.injEq] <;>
      rintro rfl
    · simp only [treeTailOptLink, hℓ, ↓reduceDIte, appendBit_surj]
    · simp only [treeTailOptLink, Fin.val_last, lt_self_iff_false, ↓reduceDIte, appendBit_surj]
      rfl
    · rfl

private theorem treeTailOpt_load_inl (k L : ℕ) (ℓ : Fin (k + 1)) (w : Fin (ℓ : ℕ) → Bool) :
    (unweightedTreeTail k L).toWeightedCongestionGame.load (treeTailOpt k L) (.inl ⟨ℓ, w⟩) =
      if 0 < (ℓ : ℕ) then 1 else 0 := by
  rw [(unweightedTreeTail k L).load_eq_of_fiber (treeTailOpt k L) (.inl ⟨ℓ, w⟩)
    (treeTailOptPreimage k L (.inl ⟨ℓ, w⟩)) fun p => treeTailOptLink_eq_iff k L p _]
  rcases ℓ with ⟨_ | ℓ, hℓ⟩ <;> simp [treeTailOptPreimage, unweightedTreeTail]

private theorem treeTailOpt_load_inr (k L : ℕ) (w : Fin (k + 1) → Bool) (t : Fin (L + 1)) :
    (unweightedTreeTail k L).toWeightedCongestionGame.load (treeTailOpt k L) (.inr (w, t)) = 1 := by
  rw [(unweightedTreeTail k L).load_eq_of_fiber (treeTailOpt k L) (.inr (w, t))
    (treeTailOptPreimage k L (.inr (w, t))) fun p => treeTailOptLink_eq_iff k L p _]
  rcases t with ⟨_ | t, ht⟩ <;> simp [treeTailOptPreimage, unweightedTreeTail]

private theorem unweightedTreeTail_socialCost_eq (k L : ℕ)
    (s : ∀ p, (unweightedTreeTail k L).Strategy p)
    (fTree : Fin (k + 1) → ℝ) (fTail : Fin (L + 1) → ℝ)
    (hTree : ∀ ℓ v,
      (unweightedTreeTail k L).toWeightedCongestionGame.load s (.inl ⟨ℓ, v⟩) = fTree ℓ)
    (hTail : ∀ v t,
      (unweightedTreeTail k L).toWeightedCongestionGame.load s (.inr (v, t)) = fTail t) :
    (unweightedTreeTail k L).toCostGame.socialCost s =
      (∑ ℓ : Fin (k + 1), fTree ℓ ^ 2 * (4 / 3 : ℝ) ^ (ℓ : ℕ)) +
        2 * (4 / 3 : ℝ) ^ k *
          ∑ t : Fin (L + 1), fTail t ^ 2 * (1 / 2 : ℝ) ^ (min (t : ℕ) (L - 1)) := by
  rw [toCostGame, WeightedCongestionGame.socialCost_toCostGame, Fintype.sum_sum_type,
    Fintype.sum_sigma, Fintype.sum_prod_type]
  have hpow : (4 / 3 : ℝ) = 2 * (2 / 3) := by norm_num
  congr 1
  · refine Finset.sum_congr rfl fun ℓ _ => ?_
    simp_rw [hTree]
    simp only [toWeightedCongestionGame, unweightedTreeTail, treeTailSlope, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, hpow, mul_pow]
    ring
  · simp_rw [hTail]
    simp only [toWeightedCongestionGame, unweightedTreeTail, treeTailSlope, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hpow, mul_pow, pow_succ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- Exact social cost of `treeTailNE k L`: `(20 - 4 * (1 / 2) ^ L) * (4 / 3) ^ k - 12`. -/
theorem socialCost_treeTailNE (k L : ℕ) :
    (unweightedTreeTail k L).toCostGame.socialCost (treeTailNE k L) =
      (20 - 4 * (1 / 2 : ℝ) ^ L) * (4 / 3 : ℝ) ^ k - 12 := by
  rw [unweightedTreeTail_socialCost_eq k L (treeTailNE k L) (fun _ => 2)
    (fun t => if (t : ℕ) < L then 1 else 0) (treeTailNE_load_inl k L) (treeTailNE_load_inr k L),
    ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun n => (4 / 3 : ℝ) ^ n),
    Fin.sum_univ_castSucc]
  simp only [Fin.val_last, lt_self_iff_false, ↓reduceIte, zero_pow two_ne_zero, zero_mul, add_zero,
    Fin.val_castSucc, Fin.is_lt, one_pow, one_mul,
    show ∀ t : Fin L, min (t : ℕ) (L - 1) = (t : ℕ) from fun t => by omega,
    Fin.sum_univ_eq_sum_range (fun n => (1 / 2 : ℝ) ^ n),
    geom_sum_eq (x := (4 / 3 : ℝ)) (by norm_num), geom_sum_eq (x := (1 / 2 : ℝ)) (by norm_num),
    pow_succ]
  ring

/-- Exact social cost of `treeTailOpt k L` for `1 ≤ L`: `8 * (4 / 3) ^ k - 4`. -/
theorem socialCost_treeTailOpt (k : ℕ) {L : ℕ} (hL : 1 ≤ L) :
    (unweightedTreeTail k L).toCostGame.socialCost (treeTailOpt k L) =
      8 * (4 / 3 : ℝ) ^ k - 4 := by
  rw [unweightedTreeTail_socialCost_eq k L (treeTailOpt k L)
    (fun ℓ => if 0 < (ℓ : ℕ) then 1 else 0) (fun _ => 1)
    (treeTailOpt_load_inl k L) (treeTailOpt_load_inr k L),
    Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_pow two_ne_zero, zero_mul, zero_add,
    Fin.val_succ, Nat.succ_pos', one_pow, one_mul, pow_succ, ← Finset.sum_mul, Fin.val_castSucc,
    show ∀ t : Fin L, min (t : ℕ) (L - 1) = (t : ℕ) from fun t => by omega,
    Fin.sum_univ_eq_sum_range (fun n => (4 / 3 : ℝ) ^ n),
    Fin.sum_univ_eq_sum_range (fun n => (1 / 2 : ℝ) ^ n),
    geom_sum_eq (x := (4 / 3 : ℝ)) (by norm_num), geom_sum_eq (x := (1 / 2 : ℝ)) (by norm_num),
    Fin.val_last, show min L (L - 1) = L - 1 by omega]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hL
  simp only [Nat.add_sub_cancel, pow_succ']
  ring

/-- **Tightness of `5 / 2` for unweighted affine asymmetric scheduling** ([Roughgarden2007Routing],
Exercise 18.3(b), p. 485; [CaragiannisFlamminiKaklamanisKanellopoulosMoscardelli2011]): for every
`r < 5 / 2`, some unweighted linear asymmetric parallel-link scheduling game has a pure Nash
equilibrium `s` and a profile `s'` with `0 < socialCost s'` and `r * socialCost s' < socialCost s`.
-/
theorem exists_unweighted_socialCost_gt_mul_of_lt_five_halves {r : ℝ} (hr : r < 5 / 2) :
    ∃ (k L : ℕ) (s s' : ∀ p, (unweightedTreeTail k L).Strategy p),
      (unweightedTreeTail k L).HasAffineLatencies ∧
      (∀ p, (unweightedTreeTail k L).weight p = 1) ∧
      (unweightedTreeTail k L).toCostGame.IsPureNash s ∧
      0 < (unweightedTreeTail k L).toCostGame.socialCost s' ∧
      r * (unweightedTreeTail k L).toCostGame.socialCost s' <
        (unweightedTreeTail k L).toCostGame.socialCost s := by
  set r₀ : ℝ := max r 0
  set δ : ℝ := (5 / 2 - r₀) / 2
  have hδ : 0 < δ := half_pos (sub_pos.2 (max_lt hr (by norm_num)))
  obtain ⟨L₀, hL₀⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  set L : ℕ := max L₀ 1
  have hL1 : 1 ≤ L := le_max_right L₀ 1
  have hhalf_L : (1 / 2 : ℝ) ^ L < δ :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left L₀ 1)).trans_lt hL₀
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (3 / 4 : ℝ) < 1)
  have hk1 : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  refine ⟨k, L, treeTailNE k L, treeTailOpt k L, unweightedTreeTail_hasAffineLatencies k L,
    unweightedTreeTail_weight_eq_one k L, isPureNash_treeTailNE k hL1, ?_, ?_⟩
  · rw [socialCost_treeTailOpt k hL1]
    linarith
  · rw [socialCost_treeTailNE k L, socialCost_treeTailOpt k hL1]
    have h1 : 1 < δ * (4 / 3 : ℝ) ^ k := by
      simpa [← mul_pow] using mul_lt_mul_of_pos_right hk (show (0 : ℝ) < (4 / 3) ^ k by positivity)
    dsimp only [δ] at hhalf_L h1
    nlinarith [le_max_left r 0, le_max_right r 0]

end UnweightedLowerBound

end AsymmetricSchedulingGame

end Cslib.GameTheory
