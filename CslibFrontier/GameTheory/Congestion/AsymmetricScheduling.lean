/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Multidigraph.Connectivity
public import CslibFrontier.GameTheory.Congestion.WeightedAffine
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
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

/-- **Weighted affine price of anarchy upper bound `(3 + √5) / 2`** for asymmetric parallel-link
scheduling ([Roughgarden2007Routing], Exercise 18.3(b), p. 485). -/
theorem socialCost_le_golden_mul_of_isPureNash [Fintype ι] [DecidableEq ι] [DecidableEq E]
    [Finite E] (h : G.HasAffineLatencies) (hw : ∀ i, 0 ≤ G.weight i)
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
  refine ⟨fun | .feeder _ _ => 0 | .link e => a e,
    fun | .feeder _ _ => 0 | .link e => b e,
    fun r => by cases r <;> simp [ha], fun r => by cases r <;> simp [hb],
    fun r x => ?_⟩
  cases r with
  | feeder _ _ =>
    simp [AtomicRoutingGame.toWeightedCongestionGame, AsymmetricSchedulingGame.toAtomicRoutingGame,
      ReductionArc.latency]
  | link e => exact hl e x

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
  · exact absurd (hnil rfl) (by rintro ⟨⟩)
  cases e₁ with
  | link e => exact absurd (hhd (.link e) rfl) (by rintro ⟨⟩)
  | feeder j a =>
    cases hhd (.feeder j a) rfl
    rcases qs with _ | ⟨e₂, rest⟩
    · exact absurd (hlast (.feeder i a) rfl) (by rintro ⟨⟩)
    cases e₂ with
    | feeder _ _ => exact absurd (List.isChain_cons_cons.mp hchain).1.symm (by rintro ⟨⟩)
    | link e =>
      have he : e = a.val := by
        have h := (List.isChain_cons_cons.mp hchain).1
        exact ReductionVertex.entry.inj h.symm
      subst he
      rcases rest with _ | ⟨e₃, _⟩
      · exact ⟨a, rfl⟩
      · have hno := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hchain).2).1
        cases e₃ <;> exact absurd hno.symm (by rintro ⟨⟩)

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
        fun j => G.reductionPath (Function.update s i a j) := by
    funext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  refine ⟨fun h i a => ?_, fun h i p => ?_⟩
  · simpa only [hupd, G.toAtomicRoutingGame_cost_eq] using h i (G.reductionPath a)
  · obtain ⟨a, rfl⟩ := G.reductionPath_surjective p
    simpa only [hupd, G.toAtomicRoutingGame_cost_eq] using h i a

end RoutingReduction

/-! ### Exercise 18.3(b): tight weighted `(3 + √5) / 2` chain -/

section WeightedLowerBound

private noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

private lemma phi_pos : 0 < phi := by
  have h2 : (2 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  dsimp [phi]; linarith

private lemma phi_sq : phi ^ 2 = phi + 1 := by
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  dsimp [phi]
  calc ((1 + Real.sqrt 5) / 2) ^ 2 = (1 + 2 * Real.sqrt 5 + Real.sqrt 5 ^ 2) / 4 := by ring
    _ = (1 + Real.sqrt 5) / 2 + 1 := by rw [hs5]; ring

private lemma phi_sq_eq_golden : phi ^ 2 = (3 + Real.sqrt 5) / 2 := by
  rw [phi_sq]; dsimp [phi]; ring

/-- **Weighted linear parallel-link chain** of length `L + 1` ([Roughgarden2007Routing],
Exercise 18.3(b), p. 485): player `i : Fin (L + 1)` has demand `φ ^ i` and may choose link
`i.castSucc` or `i.succ`, and link `e : Fin (L + 2)` has linear latency `φ ^ (2 * (L - e)) * x`. -/
noncomputable def weightedChain (L : ℕ) :
    AsymmetricSchedulingGame (Fin (L + 1)) (Fin (L + 2)) where
  allowed i := {i.castSucc, i.succ}
  weight i := phi ^ (i : ℕ)
  latency e x := phi ^ (2 * (L - (e : ℕ))) * x

theorem weightedChain_hasAffineLatencies (L : ℕ) : (weightedChain L).HasAffineLatencies :=
  ⟨fun e => phi ^ (2 * (L - (e : ℕ))), fun _ => 0,
    fun _ => pow_nonneg phi_pos.le _, fun _ => le_rfl,
    fun _ _ => by simp [toWeightedCongestionGame, weightedChain]⟩

theorem weightedChain_weight_pos (L : ℕ) (i : Fin (L + 1)) : 0 < (weightedChain L).weight i :=
  pow_pos phi_pos _

/-- Equilibrium profile of `weightedChain L`: each player `i` chooses `i.castSucc`. -/
noncomputable def weightedChainNE (L : ℕ) : ∀ i, (weightedChain L).Strategy i :=
  fun i => ⟨i.castSucc, by simp [weightedChain]⟩

/-- Benchmark profile of `weightedChain L`: each player `i` chooses `i.succ`. -/
noncomputable def weightedChainOpt (L : ℕ) : ∀ i, (weightedChain L).Strategy i :=
  fun i => ⟨i.succ, by simp [weightedChain]⟩

private theorem weightedChainNE_load (L : ℕ) (e : Fin (L + 2)) :
    (weightedChain L).toWeightedCongestionGame.load (weightedChainNE L) e =
      if (e : ℕ) < L + 1 then phi ^ (e : ℕ) else 0 := by
  rw [load_eq_sum]
  by_cases he : (e : ℕ) < L + 1
  · rw [ite_eq_left he]
    let i₀ : Fin (L + 1) := ⟨(e : ℕ), he⟩
    have hfilt : (Finset.univ.filter fun i : Fin (L + 1) =>
        (weightedChainNE L i).val = e) = {i₀} := by
      refine Finset.ext fun i => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        weightedChainNE, Fin.ext_iff, Fin.val_castSucc, i₀]
    rw [hfilt, Finset.sum_singleton]
    rfl
  · rw [ite_eq_right he]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hval := congrArg Fin.val (Finset.mem_filter.mp hi).2
    simp only [weightedChainNE, Fin.val_castSucc] at hval
    omega

private theorem weightedChainOpt_load (L : ℕ) (e : Fin (L + 2)) :
    (weightedChain L).toWeightedCongestionGame.load (weightedChainOpt L) e =
      if 0 < (e : ℕ) then phi ^ ((e : ℕ) - 1) else 0 := by
  rw [load_eq_sum]
  by_cases he : 0 < (e : ℕ)
  · rw [ite_eq_left he]
    let i₀ : Fin (L + 1) := ⟨(e : ℕ) - 1, by omega⟩
    have hfilt : (Finset.univ.filter fun i : Fin (L + 1) =>
        (weightedChainOpt L i).val = e) = {i₀} := by
      refine Finset.ext fun i => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        weightedChainOpt, Fin.ext_iff, Fin.val_succ, i₀]
      omega
    rw [hfilt, Finset.sum_singleton]
    rfl
  · rw [ite_eq_right he]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hval := congrArg Fin.val (Finset.mem_filter.mp hi).2
    simp only [weightedChainOpt, Fin.val_succ] at hval
    omega

/-- `weightedChainNE L` is a pure Nash equilibrium of `weightedChain L` for every `L`. -/
theorem isPureNash_weightedChainNE (L : ℕ) :
    (weightedChain L).toCostGame.IsPureNash (weightedChainNE L) := by
  intro i a
  have ha : a = ⟨i.castSucc, by simp [weightedChain]⟩ ∨ a = ⟨i.succ, by simp [weightedChain]⟩ := by
    have hmem := a.property
    simp only [weightedChain, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h <;> [left; right] <;> exact Subtype.ext h
  rcases ha with rfl | rfl
  · change (weightedChain L).toCostGame.cost i (weightedChainNE L) ≤
      (weightedChain L).toCostGame.cost i
        (Function.update (weightedChainNE L) i (weightedChainNE L i))
    rw [Function.update_eq_self]
  · rw [toCostGame_cost, toCostGame_cost, Function.update_self]
    refine mul_le_mul_of_nonneg_left ?_ (weightedChain_weight_pos L i).le
    have hne : i.succ ≠ i.castSucc := by
      intro h; have := congrArg Fin.val h; simp at this
    have hload_dev : (weightedChain L).toWeightedCongestionGame.load
        (Function.update (weightedChainNE L) i ⟨i.succ, by simp [weightedChain]⟩) i.succ =
        (weightedChain L).toWeightedCongestionGame.load (weightedChainNE L) i.succ +
          phi ^ (i : ℕ) := by
      rw [WeightedCongestionGame.load_update]
      simp [toWeightedCongestionGame, weightedChain, weightedChainNE, hne]
    rw [hload_dev, weightedChainNE_load, weightedChainNE_load]
    simp only [weightedChainNE, Fin.val_castSucc, Fin.val_succ, i.isLt, ↓reduceIte, weightedChain]
    by_cases hi : (i : ℕ) + 1 < L + 1
    · rw [ite_eq_left hi]
      have h1 : phi ^ ((i : ℕ) + 1) + phi ^ (i : ℕ) = phi ^ (i : ℕ) * phi ^ 2 := by
        rw [phi_sq, pow_succ]; ring
      have hexp : 2 * (L - (i : ℕ)) = 2 * (L - ((i : ℕ) + 1)) + 2 := by omega
      calc phi ^ (2 * (L - (i : ℕ))) * phi ^ (i : ℕ)
          = phi ^ (2 * (L - ((i : ℕ) + 1)) + 2) * phi ^ (i : ℕ) := by rw [hexp]
        _ = phi ^ (2 * (L - ((i : ℕ) + 1))) * (phi ^ (i : ℕ) * phi ^ 2) := by
            rw [pow_add]; ring
        _ = phi ^ (2 * (L - ((i : ℕ) + 1))) * (phi ^ ((i : ℕ) + 1) + phi ^ (i : ℕ)) := by
            rw [h1]
        _ ≤ _ := le_rfl
    · rw [ite_eq_right hi, zero_add]
      have hiL : (i : ℕ) = L := by omega
      simp [hiL]

/-- Exact social cost of `weightedChainNE L`: `(L + 1) * ((1 + √5) / 2) ^ (2 * L)`. -/
theorem socialCost_weightedChainNE (L : ℕ) :
    (weightedChain L).toCostGame.socialCost (weightedChainNE L) =
      ((L : ℝ) + 1) * ((1 + Real.sqrt 5) / 2) ^ (2 * L) := by
  change (weightedChain L).toCostGame.socialCost (weightedChainNE L) =
    ((L : ℝ) + 1) * phi ^ (2 * L)
  rw [toCostGame, WeightedCongestionGame.socialCost_toCostGame, Fin.sum_univ_castSucc]
  have hlast :
      (weightedChain L).toWeightedCongestionGame.load
        (weightedChainNE L) (Fin.last (L + 1)) = 0 := by
    rw [weightedChainNE_load]; simp
  rw [hlast, zero_mul, add_zero]
  have hterm (i : Fin (L + 1)) :
      (weightedChain L).toWeightedCongestionGame.load (weightedChainNE L) i.castSucc *
        (weightedChain L).toWeightedCongestionGame.latency i.castSucc
          ((weightedChain L).toWeightedCongestionGame.load (weightedChainNE L) i.castSucc) =
      phi ^ (2 * L) := by
    rw [weightedChainNE_load]
    simp only [Fin.val_castSucc, i.isLt, ↓reduceIte, toWeightedCongestionGame, weightedChain]
    have hexp : 2 * (L - (i : ℕ)) + (i : ℕ) + (i : ℕ) = 2 * L := by omega
    calc phi ^ (i : ℕ) * (phi ^ (2 * (L - (i : ℕ))) * phi ^ (i : ℕ))
        = phi ^ (2 * (L - (i : ℕ))) * phi ^ (i : ℕ) * phi ^ (i : ℕ) := by ring
      _ = phi ^ (2 * (L - (i : ℕ)) + (i : ℕ) + (i : ℕ)) := by rw [← pow_add, ← pow_add]
      _ = phi ^ (2 * L) := by rw [hexp]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one]

/-- Exact social cost of `weightedChainOpt L` for `1 ≤ L`:
`(L + ((1 + √5) / 2) ^ 2) * ((1 + √5) / 2) ^ (2 * L - 2)`. -/
theorem socialCost_weightedChainOpt {L : ℕ} (hL : 1 ≤ L) :
    (weightedChain L).toCostGame.socialCost (weightedChainOpt L) =
      ((L : ℝ) + ((1 + Real.sqrt 5) / 2) ^ 2) * ((1 + Real.sqrt 5) / 2) ^ (2 * L - 2) := by
  change (weightedChain L).toCostGame.socialCost (weightedChainOpt L) =
    ((L : ℝ) + phi ^ 2) * phi ^ (2 * L - 2)
  rw [toCostGame, WeightedCongestionGame.socialCost_toCostGame, Fin.sum_univ_succ]
  have h0 : (weightedChain L).toWeightedCongestionGame.load (weightedChainOpt L) 0 = 0 := by
    rw [weightedChainOpt_load]; simp
  rw [h0, zero_mul, zero_add, Fin.sum_univ_castSucc]
  have hlast :
      (weightedChain L).toWeightedCongestionGame.load (weightedChainOpt L) (Fin.last L).succ *
        (weightedChain L).toWeightedCongestionGame.latency (Fin.last L).succ
          ((weightedChain L).toWeightedCongestionGame.load (weightedChainOpt L) (Fin.last L).succ) =
      phi ^ 2 * phi ^ (2 * L - 2) := by
    rw [weightedChainOpt_load]
    simp only [Fin.val_succ, Fin.val_last, Nat.succ_pos', ↓reduceIte, Nat.add_sub_cancel,
      toWeightedCongestionGame, weightedChain]
    have hsub : L - (L + 1) = 0 := by omega
    have hexp : 2 + (2 * L - 2) = L + L := by omega
    rw [hsub, mul_zero, pow_zero, one_mul, ← pow_add, ← pow_add, hexp]
  have hmid (i : Fin L) :
      (weightedChain L).toWeightedCongestionGame.load (weightedChainOpt L) i.castSucc.succ *
        (weightedChain L).toWeightedCongestionGame.latency i.castSucc.succ
          ((weightedChain L).toWeightedCongestionGame.load (weightedChainOpt L) i.castSucc.succ) =
      phi ^ (2 * L - 2) := by
    rw [weightedChainOpt_load]
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.succ_pos', ↓reduceIte, Nat.add_sub_cancel,
      toWeightedCongestionGame, weightedChain]
    have hexp : 2 * (L - ((i : ℕ) + 1)) + (i : ℕ) + (i : ℕ) = 2 * L - 2 := by omega
    calc phi ^ (i : ℕ) * (phi ^ (2 * (L - ((i : ℕ) + 1))) * phi ^ (i : ℕ))
        = phi ^ (2 * (L - ((i : ℕ) + 1))) * phi ^ (i : ℕ) * phi ^ (i : ℕ) := by ring
      _ = phi ^ (2 * (L - ((i : ℕ) + 1)) + (i : ℕ) + (i : ℕ)) := by rw [← pow_add, ← pow_add]
      _ = phi ^ (2 * L - 2) := by rw [hexp]
  rw [hlast, Finset.sum_congr rfl fun i _ => hmid i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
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
  rw [← phi_sq_eq_golden] at hr
  have hgap : 0 < phi ^ 2 - r := sub_pos.2 hr
  obtain ⟨N, hN⟩ := exists_nat_gt ((r * phi ^ 2 - phi ^ 2) / (phi ^ 2 - r))
  set L : ℕ := max N 1
  have hL1 : 1 ≤ L := le_max_right N 1
  have hNL : (N : ℝ) ≤ (L : ℝ) := Nat.cast_le.2 (le_max_left N 1)
  have hLgt : (r * phi ^ 2 - phi ^ 2) / (phi ^ 2 - r) < (L : ℝ) := lt_of_lt_of_le hN hNL
  have hlin : r * ((L : ℝ) + phi ^ 2) < ((L : ℝ) + 1) * phi ^ 2 := by
    have := (div_lt_iff₀ hgap).1 hLgt
    nlinarith
  have hpow : phi ^ (2 * L) = phi ^ 2 * phi ^ (2 * L - 2) := by
    rw [← pow_add, show 2 + (2 * L - 2) = 2 * L by omega]
  have hpow_pos : 0 < phi ^ (2 * L - 2) := pow_pos phi_pos _
  refine ⟨L, weightedChainNE L, weightedChainOpt L, weightedChain_hasAffineLatencies L,
    weightedChain_weight_pos L, isPureNash_weightedChainNE L, ?_, ?_⟩
  · rw [socialCost_weightedChainOpt hL1]
    exact mul_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (pow_pos phi_pos 2)) hpow_pos
  · rw [socialCost_weightedChainNE L, socialCost_weightedChainOpt hL1]
    change r * (((L : ℝ) + phi ^ 2) * phi ^ (2 * L - 2)) < ((L : ℝ) + 1) * phi ^ (2 * L)
    rw [hpow]
    nlinarith [mul_lt_mul_of_pos_right hlin hpow_pos]

end WeightedLowerBound

/-! ### Exercise 18.3(b): tight unweighted `5 / 2` tree-plus-tail family -/

section UnweightedLowerBound

/-- Append a bit `b` to a bitstring `v : Fin m → Bool`, padding indices `≥ m` with `b`. -/
private def appendBit {m n : ℕ} (v : Fin m → Bool) (b : Bool) : Fin n → Bool :=
  fun i => if h : (i : ℕ) < m then v ⟨i, h⟩ else b

private lemma appendBit_inj {m : ℕ} {v₁ v₂ : Fin m → Bool} {b₁ b₂ : Bool}
    (h : appendBit (n := m + 1) v₁ b₁ = appendBit (n := m + 1) v₂ b₂) :
    v₁ = v₂ ∧ b₁ = b₂ := by
  refine ⟨funext fun i => ?_, ?_⟩
  · have hi := congrFun h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    simpa [appendBit, i.isLt] using hi
  · have hm := congrFun h ⟨m, Nat.lt_succ_self m⟩
    simpa [appendBit] using hm

private lemma appendBit_surj {m : ℕ} (w : Fin (m + 1) → Bool) :
    appendBit (fun i : Fin m => w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (w ⟨m, Nat.lt_succ_self m⟩) = w := by
  funext i
  dsimp only [appendBit]
  split_ifs with hi
  · rfl
  · have him : (i : ℕ) = m := by omega
    exact congrArg w (Fin.ext him.symm)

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
  rw [load_eq_sum]
  have hfilt : (Finset.univ.filter fun p : TreeTailPlayer k L =>
      (treeTailNE k L p).val = .inl ⟨ℓ, v⟩) =
      {.inl ⟨ℓ, (v, false)⟩, .inl ⟨ℓ, (v, true)⟩} := by
    refine Finset.ext fun p => ?_
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, treeTailNE]
    rcases p with ⟨ℓ', ⟨v', b⟩⟩ | ⟨w, t⟩
    · simp only [treeTailNELink, Sum.inl.injEq, Sigma.mk.inj_iff]
      constructor
      · rintro ⟨rfl, hv⟩
        have hv' : v' = v := eq_of_heq hv
        subst hv'
        cases b <;> simp
      · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩) <;>
          exact ⟨rfl, heq_of_eq (congrArg Prod.fst (eq_of_heq h))⟩
    · simp [treeTailNELink]
  rw [hfilt, Finset.sum_pair (by rintro ⟨⟩)]
  norm_num [unweightedTreeTail]

private theorem treeTailNE_load_inr (k L : ℕ) (v : Fin (k + 1) → Bool) (t : Fin (L + 1)) :
    (unweightedTreeTail k L).toWeightedCongestionGame.load (treeTailNE k L) (.inr (v, t)) =
      if (t : ℕ) < L then 1 else 0 := by
  rw [load_eq_sum]
  by_cases ht : (t : ℕ) < L
  · rw [ite_eq_left ht]
    let t₀ : Fin L := ⟨(t : ℕ), ht⟩
    have hfilt : (Finset.univ.filter fun p : TreeTailPlayer k L =>
        (treeTailNE k L p).val = .inr (v, t)) = {.inr (v, t₀)} := by
      refine Finset.ext fun p => ?_
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Finset.mem_singleton, treeTailNE]
      rcases p with ⟨ℓ', ⟨v', b⟩⟩ | ⟨w, s⟩
      · simp [treeTailNELink]
      · simp only [treeTailNELink, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc, t₀]
    rw [hfilt, Finset.sum_singleton]
    rfl
  · rw [ite_eq_right ht]
    refine Finset.sum_eq_zero fun p hp => ?_
    have h := (Finset.mem_filter.mp hp).2
    rcases p with ⟨ℓ', ⟨v', b⟩⟩ | ⟨w, s⟩
    · simp [treeTailNE, treeTailNELink] at h
    · simp only [treeTailNE, treeTailNELink, Sum.inr.injEq, Prod.mk.injEq] at h
      have hs := congrArg Fin.val h.2
      simp only [Fin.val_castSucc] at hs
      omega

private theorem treeTailNELink_ne_optLink (k L : ℕ) (p : TreeTailPlayer k L) :
    treeTailNELink k L p ≠ treeTailOptLink k L p := by
  rcases p with ⟨ℓ, ⟨v, b⟩⟩ | ⟨v, t⟩
  · dsimp only [treeTailNELink, treeTailOptLink]
    split_ifs with h
    · intro heq
      have h1 := congrArg (fun x : Fin (k + 1) => (x : ℕ)) (Sigma.mk.inj_iff.mp (Sum.inl.inj heq)).1
      dsimp only at h1
      omega
    · rintro ⟨⟩
  · dsimp only [treeTailNELink, treeTailOptLink]
    intro heq
    have h1 := congrArg Fin.val (Prod.mk.inj (Sum.inr.inj heq)).2
    simp at h1

/-- `treeTailNE k L` is a pure Nash equilibrium of `unweightedTreeTail k L` for `1 ≤ L`. -/
theorem isPureNash_treeTailNE (k : ℕ) {L : ℕ} (hL : 1 ≤ L) :
    (unweightedTreeTail k L).toCostGame.IsPureNash (treeTailNE k L) := by
  intro p a
  have ha : a = treeTailNE k L p ∨ a = treeTailOpt k L p := by
    have hmem := a.property
    simp only [unweightedTreeTail, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h <;> [left; right] <;> exact Subtype.ext h
  rcases ha with rfl | rfl
  · rw [Function.update_eq_self]
  · rw [toCostGame_cost, toCostGame_cost, Function.update_self]
    have hload_dev :
        (unweightedTreeTail k L).toWeightedCongestionGame.load
          (Function.update (treeTailNE k L) p (treeTailOpt k L p)) (treeTailOpt k L p).val =
        (unweightedTreeTail k L).toWeightedCongestionGame.load (treeTailNE k L)
          (treeTailOptLink k L p) + 1 := by
      rw [WeightedCongestionGame.load_update]
      simp [toWeightedCongestionGame, unweightedTreeTail, treeTailNE, treeTailOpt,
        (treeTailNELink_ne_optLink k L p).symm]
    rw [hload_dev]
    simp only [unweightedTreeTail_weight_eq_one, one_mul]
    change treeTailSlope k L (treeTailNELink k L p) *
        (unweightedTreeTail k L).toWeightedCongestionGame.load (treeTailNE k L)
          (treeTailNELink k L p) ≤
      treeTailSlope k L (treeTailOptLink k L p) *
        ((unweightedTreeTail k L).toWeightedCongestionGame.load (treeTailNE k L)
          (treeTailOptLink k L p) + 1)
    rcases p with ⟨ℓ, ⟨v, b⟩⟩ | ⟨v, t⟩
    · dsimp only [treeTailNELink, treeTailOptLink]
      rw [treeTailNE_load_inl]
      split_ifs with hℓ
      · rw [treeTailNE_load_inl]
        dsimp only [treeTailSlope]
        rw [pow_succ]; ring_nf; exact le_rfl
      · have hℓk : (ℓ : ℕ) = k := by omega
        have hL0 : 0 < L := by omega
        rw [treeTailNE_load_inr]
        simp only [Fin.val_zero, hL0, ↓reduceIte, treeTailSlope, Nat.zero_min, pow_zero, mul_one,
          hℓk]
        linarith
    · dsimp only [treeTailNELink, treeTailOptLink]
      rw [treeTailNE_load_inr, treeTailNE_load_inr]
      simp only [Fin.val_castSucc, Fin.val_succ, t.isLt, ↓reduceIte, treeTailSlope]
      have hmin1 : min (t : ℕ) (L - 1) = (t : ℕ) := by omega
      rw [hmin1]
      split_ifs with ht1
      · have hmin2 : min ((t : ℕ) + 1) (L - 1) = (t : ℕ) + 1 := by omega
        rw [hmin2, pow_succ]
        ring_nf
        exact le_rfl
      · have hmin2 : min ((t : ℕ) + 1) (L - 1) = (t : ℕ) := by omega
        rw [hmin2]
        ring_nf
        exact le_rfl

private theorem treeTailOpt_load_inl (k L : ℕ) (ℓ : Fin (k + 1)) (w : Fin (ℓ : ℕ) → Bool) :
    (unweightedTreeTail k L).toWeightedCongestionGame.load (treeTailOpt k L) (.inl ⟨ℓ, w⟩) =
      if 0 < (ℓ : ℕ) then 1 else 0 := by
  rw [load_eq_sum]
  by_cases hℓ : 0 < (ℓ : ℕ)
  · rw [ite_eq_left hℓ]
    let ℓ' : Fin (k + 1) := ⟨(ℓ : ℕ) - 1, by omega⟩
    have hℓ_eq : (ℓ' : ℕ) + 1 = (ℓ : ℕ) := by dsimp [ℓ']; omega
    let v₀ : Fin (ℓ' : ℕ) → Bool := fun i => w ⟨i.val, by omega⟩
    let b₀ : Bool := w ⟨(ℓ' : ℕ), by omega⟩
    have hfilt : (Finset.univ.filter fun p : TreeTailPlayer k L =>
        (treeTailOpt k L p).val = .inl ⟨ℓ, w⟩) = {.inl ⟨ℓ', (v₀, b₀)⟩} := by
      refine Finset.ext fun p => ?_
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Finset.mem_singleton, treeTailOpt]
      rcases p with ⟨m, ⟨v, b⟩⟩ | ⟨u, t⟩
      · dsimp only [treeTailOptLink]
        split_ifs with hm
        · simp only [Sum.inl.injEq, Sigma.mk.inj_iff]
          constructor
          · rintro ⟨hmℓ, hvw⟩
            have hm_eq : m = ℓ' := Fin.ext (by
              have := congrArg Fin.val hmℓ
              dsimp only [ℓ'] at this ⊢; omega)
            subst hm_eq
            refine ⟨rfl, heq_of_eq ?_⟩
            have hw_eq : appendBit (n := (ℓ' : ℕ) + 1) v b =
                appendBit (n := (ℓ' : ℕ) + 1) v₀ b₀ := by
              have h1 : ∀ (n : ℕ) (hn : n = (ℓ : ℕ)) (f : Fin n → Bool),
                  HEq f w → ∀ (i : Fin n), f i = w ⟨i.val, by omega⟩ := by
                rintro n rfl f hf i
                exact congrFun (eq_of_heq hf) i
              funext i
              rw [h1 _ hℓ_eq _ hvw i]
              dsimp only [appendBit, v₀, b₀]
              split_ifs with hi
              · rfl
              · have him : (i : ℕ) = (ℓ' : ℕ) := by omega
                exact congrArg w (Fin.ext him)
            obtain ⟨rfl, rfl⟩ := appendBit_inj hw_eq
            rfl
          · rintro ⟨rfl, hvb⟩
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq hvb)
            refine ⟨Fin.ext hℓ_eq, ?_⟩
            have hheq : ∀ (n : ℕ) (hn : n = (ℓ : ℕ)) (f : Fin n → Bool),
                (∀ i : Fin n, f i = w ⟨i.val, by omega⟩) → HEq f w := by
              rintro n rfl f hf
              exact heq_of_eq (funext fun i => hf i)
            refine hheq _ hℓ_eq _ fun i => ?_
            dsimp only [appendBit, v₀, b₀]
            split_ifs with hi
            · rfl
            · have him : (i : ℕ) = (ℓ' : ℕ) := by omega
              exact congrArg w (Fin.ext him.symm)
        · simp only [Sum.inl.injEq, Sigma.mk.inj_iff, false_iff, not_and]
          intro hm_eq
          subst hm_eq
          dsimp [ℓ'] at hm
          omega
      · simp [treeTailOptLink]
    rw [hfilt, Finset.sum_singleton]
    rfl
  · rw [ite_eq_right hℓ]
    refine Finset.sum_eq_zero fun p hp => ?_
    have h := (Finset.mem_filter.mp hp).2
    rcases p with ⟨m, ⟨v, b⟩⟩ | ⟨u, t⟩
    · dsimp only [treeTailOpt, treeTailOptLink] at h
      split_ifs at h with hm
      have h1 := congrArg (fun x : Fin (k + 1) => (x : ℕ)) (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).1
      dsimp only at h1
      omega
    · exact absurd h (by rintro ⟨⟩)

private theorem treeTailOpt_load_inr (k L : ℕ) (w : Fin (k + 1) → Bool) (t : Fin (L + 1)) :
    (unweightedTreeTail k L).toWeightedCongestionGame.load (treeTailOpt k L) (.inr (w, t)) = 1 := by
  rw [load_eq_sum]
  by_cases ht : (t : ℕ) = 0
  · have ht0 : t = 0 := Fin.ext ht
    subst ht0
    let v₀ : Fin (Fin.last k : ℕ) → Bool := fun i => w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    let b₀ : Bool := w ⟨k, Nat.lt_succ_self k⟩
    have hfilt : (Finset.univ.filter fun p : TreeTailPlayer k L =>
        (treeTailOpt k L p).val = .inr (w, 0)) = {.inl ⟨Fin.last k, (v₀, b₀)⟩} := by
      refine Finset.ext fun p => ?_
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Finset.mem_singleton, treeTailOpt]
      rcases p with ⟨m, ⟨v, b⟩⟩ | ⟨u, s⟩
      · dsimp only [treeTailOptLink]
        split_ifs with hm
        · simp only [Sum.inl.injEq, Sigma.mk.inj_iff, false_iff, not_and]
          intro hml
          subst hml
          simp at hm
        · simp only [Sum.inr.injEq, Prod.mk.injEq, and_true, Sum.inl.injEq, Sigma.mk.inj_iff]
          have hml : m = Fin.last k := Fin.ext (by simp; omega)
          subst hml
          constructor
          · intro hvw
            refine ⟨rfl, heq_of_eq ?_⟩
            have hvw' : appendBit (m := k) (n := k + 1) v b =
                appendBit (m := k) (n := k + 1) v₀ b₀ := by
              dsimp only [v₀, b₀]
              exact hvw.trans (appendBit_surj w).symm
            obtain ⟨rfl, rfl⟩ := appendBit_inj hvw'
            rfl
          · rintro ⟨_, hvb⟩
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq hvb)
            exact appendBit_surj w
      · simp only [treeTailOptLink, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq, iff_false, not_and]
        intro _ h0
        have := congrArg Fin.val h0
        simp at this
    rw [hfilt, Finset.sum_singleton]
    rfl
  · let t' : Fin L := ⟨(t : ℕ) - 1, by omega⟩
    have hfilt : (Finset.univ.filter fun p : TreeTailPlayer k L =>
        (treeTailOpt k L p).val = .inr (w, t)) = {.inr (w, t')} := by
      refine Finset.ext fun p => ?_
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Finset.mem_singleton, treeTailOpt]
      rcases p with ⟨m, ⟨v, b⟩⟩ | ⟨u, s⟩
      · dsimp only [treeTailOptLink]
        split_ifs with hm
        · simp
        · simp only [Sum.inr.injEq, Prod.mk.injEq, iff_false, not_and]
          intro _ h0
          exact ht (congrArg Fin.val h0.symm)
      · simp only [treeTailOptLink, Sum.inr.injEq, Prod.mk.injEq]
        refine and_congr_right fun _ => ?_
        simp only [Fin.ext_iff, Fin.val_succ, t']
        omega
    rw [hfilt, Finset.sum_singleton]
    rfl

private lemma sum_four_thirds_pow (k : ℕ) :
    ∑ ℓ : Fin (k + 1), (4 / 3 : ℝ) ^ (ℓ : ℕ) = 4 * (4 / 3 : ℝ) ^ k - 3 := by
  induction k with
  | zero => simp; norm_num
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, pow_succ]
    ring

private lemma sum_half_pow (L : ℕ) :
    ∑ t : Fin L, (1 / 2 : ℝ) ^ (t : ℕ) = 2 - 2 * (1 / 2 : ℝ) ^ L := by
  induction L with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, pow_succ]
    ring

private lemma sum_bits_const_mul_two_thirds_pow (k : ℕ) (c : ℝ) :
    ∑ _v : Fin (k + 1) → Bool, c * (2 / 3 : ℝ) ^ k = 2 * c * (4 / 3 : ℝ) ^ k := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [show (4 / 3 : ℝ) = 2 * (2 / 3) by norm_num, mul_pow, pow_succ]
  ring

private lemma sum_bits_level_two_thirds_pow (ℓ : ℕ) (c : ℝ) :
    ∑ _v : Fin ℓ → Bool, c * (2 / 3 : ℝ) ^ ℓ = c * (4 / 3 : ℝ) ^ ℓ := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [show (4 / 3 : ℝ) = 2 * (2 / 3) by norm_num, mul_pow]
  ring

/-- Exact social cost of `treeTailNE k L` for `1 ≤ L`:
`(20 - 4 * (1 / 2) ^ L) * (4 / 3) ^ k - 12`. -/
theorem socialCost_treeTailNE (k : ℕ) {L : ℕ} (hL : 1 ≤ L) :
    (unweightedTreeTail k L).toCostGame.socialCost (treeTailNE k L) =
      (20 - 4 * (1 / 2 : ℝ) ^ L) * (4 / 3 : ℝ) ^ k - 12 := by
  rw [toCostGame, WeightedCongestionGame.socialCost_toCostGame, Fintype.sum_sum_type,
    Fintype.sum_sigma, Fintype.sum_prod_type]
  have htree : ∑ ℓ : Fin (k + 1), ∑ v : Fin (ℓ : ℕ) → Bool,
      (unweightedTreeTail k L).toWeightedCongestionGame.load (treeTailNE k L) (.inl ⟨ℓ, v⟩) *
        (unweightedTreeTail k L).toWeightedCongestionGame.latency (.inl ⟨ℓ, v⟩)
          ((unweightedTreeTail k L).toWeightedCongestionGame.load (treeTailNE k L) (.inl ⟨ℓ, v⟩)) =
      16 * (4 / 3 : ℝ) ^ k - 12 := by
    have hinner (ℓ : Fin (k + 1)) :
        ∑ v : Fin (ℓ : ℕ) → Bool,
          (unweightedTreeTail k L).toWeightedCongestionGame.load (treeTailNE k L) (.inl ⟨ℓ, v⟩) *
            (unweightedTreeTail k L).toWeightedCongestionGame.latency (.inl ⟨ℓ, v⟩)
              ((unweightedTreeTail k L).toWeightedCongestionGame.load (treeTailNE k L)
                (.inl ⟨ℓ, v⟩)) =
        4 * (4 / 3 : ℝ) ^ (ℓ : ℕ) := by
      simp_rw [treeTailNE_load_inl]
      simpa only [toWeightedCongestionGame, unweightedTreeTail, treeTailSlope,
        show ∀ x : ℝ, (2 : ℝ) * (x * 2) = 4 * x by intro; ring] using
        sum_bits_level_two_thirds_pow (ℓ : ℕ) 4
    simp_rw [hinner, ← Finset.mul_sum, sum_four_thirds_pow]
    ring
  have htail : ∑ v : Fin (k + 1) → Bool, ∑ t : Fin (L + 1),
      (unweightedTreeTail k L).toWeightedCongestionGame.load (treeTailNE k L) (.inr (v, t)) *
        (unweightedTreeTail k L).toWeightedCongestionGame.latency (.inr (v, t))
          ((unweightedTreeTail k L).toWeightedCongestionGame.load (treeTailNE k L) (.inr (v, t))) =
      (4 - 4 * (1 / 2 : ℝ) ^ L) * (4 / 3 : ℝ) ^ k := by
    have hinner (v : Fin (k + 1) → Bool) :
        ∑ t : Fin (L + 1),
          (unweightedTreeTail k L).toWeightedCongestionGame.load (treeTailNE k L) (.inr (v, t)) *
            (unweightedTreeTail k L).toWeightedCongestionGame.latency (.inr (v, t))
              ((unweightedTreeTail k L).toWeightedCongestionGame.load (treeTailNE k L)
                (.inr (v, t))) =
        (2 - 2 * (1 / 2 : ℝ) ^ L) * (2 / 3 : ℝ) ^ k := by
      rw [Fin.sum_univ_castSucc]
      have hlast : (unweightedTreeTail k L).toWeightedCongestionGame.load (treeTailNE k L)
          (.inr (v, Fin.last L)) = 0 := by rw [treeTailNE_load_inr]; simp
      rw [hlast, zero_mul, add_zero]
      have hstep (t : Fin L) :
          (unweightedTreeTail k L).toWeightedCongestionGame.load (treeTailNE k L)
              (.inr (v, t.castSucc)) *
            (unweightedTreeTail k L).toWeightedCongestionGame.latency (.inr (v, t.castSucc))
              ((unweightedTreeTail k L).toWeightedCongestionGame.load (treeTailNE k L)
                (.inr (v, t.castSucc))) =
          (2 / 3 : ℝ) ^ k * (1 / 2 : ℝ) ^ (t : ℕ) := by
        rw [treeTailNE_load_inr]
        simp only [Fin.val_castSucc, t.isLt, ↓reduceIte, toWeightedCongestionGame,
          unweightedTreeTail, treeTailSlope, one_mul, mul_one]
        rw [show min (t : ℕ) (L - 1) = (t : ℕ) by omega]
      simp_rw [hstep, ← Finset.mul_sum, sum_half_pow]
      ring
    simp_rw [hinner]
    rw [sum_bits_const_mul_two_thirds_pow]
    ring
  rw [htree, htail]
  ring

/-- Exact social cost of `treeTailOpt k L` for `1 ≤ L`: `8 * (4 / 3) ^ k - 4`. -/
theorem socialCost_treeTailOpt (k : ℕ) {L : ℕ} (hL : 1 ≤ L) :
    (unweightedTreeTail k L).toCostGame.socialCost (treeTailOpt k L) =
      8 * (4 / 3 : ℝ) ^ k - 4 := by
  rw [toCostGame, WeightedCongestionGame.socialCost_toCostGame, Fintype.sum_sum_type,
    Fintype.sum_sigma, Fintype.sum_prod_type]
  have htree : ∑ ℓ : Fin (k + 1), ∑ v : Fin (ℓ : ℕ) → Bool,
      (unweightedTreeTail k L).toWeightedCongestionGame.load (treeTailOpt k L) (.inl ⟨ℓ, v⟩) *
        (unweightedTreeTail k L).toWeightedCongestionGame.latency (.inl ⟨ℓ, v⟩)
          ((unweightedTreeTail k L).toWeightedCongestionGame.load (treeTailOpt k L) (.inl ⟨ℓ, v⟩)) =
      4 * (4 / 3 : ℝ) ^ k - 4 := by
    have hinner (ℓ : Fin (k + 1)) :
        ∑ v : Fin (ℓ : ℕ) → Bool,
          (unweightedTreeTail k L).toWeightedCongestionGame.load (treeTailOpt k L) (.inl ⟨ℓ, v⟩) *
            (unweightedTreeTail k L).toWeightedCongestionGame.latency (.inl ⟨ℓ, v⟩)
              ((unweightedTreeTail k L).toWeightedCongestionGame.load (treeTailOpt k L)
                (.inl ⟨ℓ, v⟩)) =
        if 0 < (ℓ : ℕ) then (4 / 3 : ℝ) ^ (ℓ : ℕ) else 0 := by
      simp_rw [treeTailOpt_load_inl]
      split_ifs with hℓ
      · simpa only [toWeightedCongestionGame, unweightedTreeTail, treeTailSlope, one_mul, mul_one]
          using sum_bits_level_two_thirds_pow (ℓ : ℕ) 1
      · simp
    simp_rw [hinner]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add, Fin.val_succ, Nat.succ_pos']
    have hsum := sum_four_thirds_pow k
    rw [Fin.sum_univ_succ] at hsum
    simp only [Fin.val_zero, pow_zero, Fin.val_succ] at hsum
    linarith
  have htail : ∑ v : Fin (k + 1) → Bool, ∑ t : Fin (L + 1),
      (unweightedTreeTail k L).toWeightedCongestionGame.load (treeTailOpt k L) (.inr (v, t)) *
        (unweightedTreeTail k L).toWeightedCongestionGame.latency (.inr (v, t))
          ((unweightedTreeTail k L).toWeightedCongestionGame.load (treeTailOpt k L) (.inr (v, t))) =
      4 * (4 / 3 : ℝ) ^ k := by
    have hinner (v : Fin (k + 1) → Bool) :
        ∑ t : Fin (L + 1),
          (unweightedTreeTail k L).toWeightedCongestionGame.load (treeTailOpt k L) (.inr (v, t)) *
            (unweightedTreeTail k L).toWeightedCongestionGame.latency (.inr (v, t))
              ((unweightedTreeTail k L).toWeightedCongestionGame.load (treeTailOpt k L)
                (.inr (v, t))) =
        2 * (2 / 3 : ℝ) ^ k := by
      simp_rw [treeTailOpt_load_inr]
      simp only [toWeightedCongestionGame, unweightedTreeTail, treeTailSlope, one_mul, mul_one,
        ← Finset.mul_sum]
      rw [Fin.sum_univ_castSucc]
      have hcast (t : Fin L) : min ((t.castSucc : Fin (L + 1)) : ℕ) (L - 1) = (t : ℕ) := by
        simp only [Fin.val_castSucc]; omega
      have hlast : min ((Fin.last L : Fin (L + 1)) : ℕ) (L - 1) = L - 1 := by
        simp only [Fin.val_last]; omega
      simp_rw [hcast, hlast, sum_half_pow]
      have hpow_eq : (1 / 2 : ℝ) ^ (L - 1) = 2 * (1 / 2 : ℝ) ^ L := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hL
        simp [pow_succ]; ring
      rw [hpow_eq]; ring
    simp_rw [hinner]
    rw [sum_bits_const_mul_two_thirds_pow]
    ring
  rw [htree, htail]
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
  have hr₀_nn : 0 ≤ r₀ := le_max_right r 0
  have hr_le : r ≤ r₀ := le_max_left r 0
  have hr₀_lt : r₀ < 5 / 2 := max_lt hr (by norm_num)
  set δ : ℝ := (5 / 2 - r₀) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  obtain ⟨L₀, hL₀⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  set L : ℕ := max L₀ 1
  have hL1 : 1 ≤ L := le_max_right L₀ 1
  have hhalf_L : (1 / 2 : ℝ) ^ L < δ :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left L₀ 1)).trans_lt hL₀
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (3 / 4 : ℝ) < 1)
  have hX_ge : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hopt_pos : 0 < 8 * (4 / 3 : ℝ) ^ k - 4 := by linarith
  refine ⟨k, L, treeTailNE k L, treeTailOpt k L, unweightedTreeTail_hasAffineLatencies k L,
    unweightedTreeTail_weight_eq_one k L, isPureNash_treeTailNE k hL1, ?_, ?_⟩
  · rw [socialCost_treeTailOpt k hL1]; exact hopt_pos
  · rw [socialCost_treeTailNE k hL1, socialCost_treeTailOpt k hL1]
    have hprod : (3 / 4 : ℝ) ^ k * (4 / 3 : ℝ) ^ k = 1 := by
      rw [← mul_pow]; norm_num
    have h1 : 1 < δ * (4 / 3 : ℝ) ^ k := by
      have := mul_lt_mul_of_pos_right hk (by positivity : (0 : ℝ) < (4 / 3 : ℝ) ^ k)
      linarith
    have hcoeff : 12 * δ < 20 - 4 * (1 / 2 : ℝ) ^ L - 8 * r₀ := by
      dsimp only [δ] at hhalf_L ⊢; linarith
    have h2 : r₀ * (8 * (4 / 3 : ℝ) ^ k - 4) ≤ 8 * r₀ * (4 / 3 : ℝ) ^ k := by nlinarith
    have h3 : 8 * r₀ * (4 / 3 : ℝ) ^ k < (20 - 4 * (1 / 2 : ℝ) ^ L) * (4 / 3 : ℝ) ^ k - 12 := by
      nlinarith
    nlinarith

end UnweightedLowerBound

end AsymmetricSchedulingGame

end Cslib.GameTheory
