/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.WithBot

import Batteries.Data.Vector.Lemmas
import CslibFrontier.Foundations.Data.List.ArgMin
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-!
# Mean-Payoff Game Positional Progress Measures and 1-Player Potential Duality

This module formalizes finite sink-free deterministic 1-player and 2-player mean-payoff games
(MPGs) with bounded integer edge weights (`|w| ≤ W`) via capped `WithTop ℕ` energy progress
measures, monotone single-vertex lifting, 1-player Karp cycle-mean exactness, Bellman–Ford integer
potential duality, and rational threshold scaling (`w ↦ q * w - p`).

## Scope and model notes

* **Positional Player-0 progress measures (not full 2-player determinacy).** On two-player arenas
  `MeanPayoffGame n` (`Fin n`, `List (Edge n)` with `edges_nonempty`, `|w| ≤ W`), we prove soundness
  and completeness of small energy progress measures `g : Fin n → WithTop ℕ` capped at
  `G.cap = (n - 1) * W` (adapting [BrimEtAl2011, Section 3], which caps at
  `M_G = ∑_v max({0} ∪ {-w(v, v')})`; here `|w| ≤ W` bounds every simple-path drop by
  `(n - 1) * W`) with respect to **positional** Player-0 strategies `σ : Fin n → Edge n`. Player-1
  counter-strategy extraction on `{u | leastProgressMeasure G u = ⊤}`, history-dependent strategies,
  and polynomial-time solvability (`MPG ∈ P` remains open) are not formalized here.
* **Combinatorial lift-count and lifted out-degree bounds (not machine runtime).** The reference
  fixed-point computation `leastProgressMeasure` scans `Fin n` to pick an inconsistent vertex at
  each step rather than maintaining the worklist and predecessor counters of [BrimEtAl2011].
  Accordingly, `liftedOutDegreeSum G = ∑_{u ∈ liftTrace G} deg⁺(u)` is the combinatorial sum of
  outgoing degrees of lifted vertices—bounded by `|E| * ((n - 1) * W + 1)` in general (equal to
  `|E|` at `W = 0`) and by `|E| * (n - 1) * W` when Player 0 wins from every vertex—not a
  `WordRAM` or `MultiTapeTM` running-time bound.
* **Sink-free reversed-walk Karp formula and `(n - 1)`-round Bellman–Ford duality.** Whereas
  [Karp1978] states the minimum cycle mean using minimum length-`k` edge progressions *from* a fixed
  source on a strongly connected digraph, `karpMinCycleMean` uses minimum length-`k` walks
  *starting* at each `u : Fin n` on a sink-free multidigraph (`edges_nonempty`), avoiding any
  strong-connectivity assumption, and pairs it with `(n - 1)`-round Bellman–Ford potential duality
  [Bellman1958] [CLRS2009, Sections 24.1 and 24.4] and rational threshold scaling
  [ZwickPaterson1996] [BrimEtAl2011].

## Main definitions

* `Cslib.Algorithms.Games.MeanPayoff.Player`: two-player partition (`zero` / `one`).
* `Cslib.Algorithms.Games.MeanPayoff.Edge`: weighted directed edge on `Fin n`.
* `Cslib.Algorithms.Games.MeanPayoff.MeanPayoffGame`: finite sink-free multidigraph game arena with
  integer edge weights bounded in absolute value by `maxWeight`.
* `Cslib.Algorithms.Games.MeanPayoff.IsValidProgressMeasure`: small energy progress measure
  `g : Fin n → WithTop ℕ` with finite values capped at `(n - 1) * maxWeight`.
* `Cslib.Algorithms.Games.MeanPayoff.leastProgressMeasure`,
  `Cslib.Algorithms.Games.MeanPayoff.liftTrace`,
  `Cslib.Algorithms.Games.MeanPayoff.liftedOutDegreeSum`: computable least small energy progress
  measure, single-vertex lift trace, and combinatorial sum of lifted-vertex out-degrees.
* `Cslib.Algorithms.Games.MeanPayoff.inducedStrategy0`: computable positional Player 0 strategy
  extracted from a progress measure via `List.argmin`.
* `Cslib.Algorithms.Games.MeanPayoff.bellmanFordPotential`: computable `(n - 1)`-round Bellman–Ford
  integer potential.
* `Cslib.Algorithms.Games.MeanPayoff.karpMinCycleMean`: computable 1-player Karp minimum cycle mean
  over `ℚ`.
* `Cslib.Algorithms.Games.MeanPayoff.thresholdGame`: edge-scaled threshold game
  (`w ↦ q * w - p`, `0 < q`).

## Main results

* `Cslib.Algorithms.Games.MeanPayoff.inducedStrategy0_valid`,
  `Cslib.Algorithms.Games.MeanPayoff.IsValidProgressMeasure.reachable_simpleCycle_nonneg`,
  `Cslib.Algorithms.Games.MeanPayoff.IsValidProgressMeasure.player0WinsSafePrefix`: positional
  Player-0 soundness of small energy progress measures for reachable simple cycles and infinite-play
  prefix drops.
* `Cslib.Algorithms.Games.MeanPayoff.leastProgressMeasure_isValid`,
  `Cslib.Algorithms.Games.MeanPayoff.leastProgressMeasure_le`: exact least progress measure in the
  pointwise `WithTop ℕ` order.
* `Cslib.Algorithms.Games.MeanPayoff.leastProgressMeasure_ne_top_iff_exists_progressMeasure`,
  `Cslib.Algorithms.Games.MeanPayoff.leastProgressMeasure_ne_top_iff_player0WinsSimpleCycles`,
  `Cslib.Algorithms.Games.MeanPayoff.leastProgressMeasure_ne_top_iff_player0WinsSafePrefix`:
  positional Player-0 soundness and completeness equivalences for `leastProgressMeasure G u ≠ ⊤`.
* `Cslib.Algorithms.Games.MeanPayoff.mem_liftTrace_iff_leastProgressMeasure_ne_zero`,
  `Cslib.Algorithms.Games.MeanPayoff.liftTrace_eq_nil_iff`: exact membership and emptiness
  characterizations of `liftTrace` via `leastProgressMeasure` and `IsValidProgressMeasure`.
* `Cslib.Algorithms.Games.MeanPayoff.liftTrace_count_le_rank`,
  `Cslib.Algorithms.Games.MeanPayoff.liftTrace_count_le_cap_of_winning`,
  `Cslib.Algorithms.Games.MeanPayoff.liftTrace_length_le`,
  `Cslib.Algorithms.Games.MeanPayoff.liftTrace_length_le_of_all_winning`,
  `Cslib.Algorithms.Games.MeanPayoff.liftedOutDegreeSum_le`,
  `Cslib.Algorithms.Games.MeanPayoff.liftedOutDegreeSum_le_of_all_winning`: per-vertex and global
  combinatorial lift-count and lifted out-degree sum bounds.
* `Cslib.Algorithms.Games.MeanPayoff.karpMinCycleMean_le_cycleMean`,
  `Cslib.Algorithms.Games.MeanPayoff.exists_simpleCycle_cycleMean_eq_karpMinCycleMean`: exactness of
  Karp's 1-player minimum cycle-mean formula on sink-free multidigraphs.
* `Cslib.Algorithms.Games.MeanPayoff.karpMinCycleMean_nonneg_iff_exists_potential`,
  `Cslib.Algorithms.Games.MeanPayoff.karpMinCycleMean_nonneg_iff_bellmanFordPotential`,
  `Cslib.Algorithms.Games.MeanPayoff.bellmanFordPotential_valid_of_nonneg_simpleCycles`: 1-player
  potential duality and computable `(n - 1)`-round Bellman–Ford witness.
* `Cslib.Algorithms.Games.MeanPayoff.player0WinsThreshold_iff_leastProgressMeasure_ne_top`,
  `Cslib.Algorithms.Games.MeanPayoff.threshold_le_karpMinCycleMean_iff_exists_potential`,
  `Cslib.Algorithms.Games.MeanPayoff.threshold_le_karpMinCycleMean_iff_bellmanFordPotential`:
  positional Player-0 and 1-player rational threshold reductions (`0 < q`).

## References

* [Bellman1958]
* [BrimEtAl2011]
* [CLRS2009], Sections 24.1 and 24.4
* [Karp1978]
* [ZwickPaterson1996]
-/

public section

namespace Cslib.Algorithms.Games.MeanPayoff

/-! ### Finite deterministic mean-payoff game arenas, walks, and plays -/

/-- The two players of a deterministic mean-payoff game: `zero` (maximizer / energy maintainer)
and `one` (minimizer / adversary). -/
inductive Player : Type
  | zero
  | one
  deriving DecidableEq, Repr

/-- A directed weighted edge to `target : Fin n` with integer weight `weight : ℤ`. -/
structure Edge (n : ℕ) : Type where
  /-- Destination vertex of the edge. -/
  target : Fin n
  /-- Integer weight of the edge. -/
  weight : ℤ
  deriving DecidableEq, Repr

/-- A finite deterministic two-player mean-payoff game on vertex set `Fin n` where every vertex
has at least one outgoing edge and every edge weight has absolute value at most `maxWeight`. -/
structure MeanPayoffGame (n : ℕ) : Type where
  /-- Partition of vertices between Player 0 and Player 1. -/
  owner : Fin n → Player
  /-- Outgoing edge list for each vertex. -/
  edges : Fin n → List (Edge n)
  /-- Upper bound `W` on `|e.weight|` across all edges. -/
  maxWeight : ℕ
  /-- Every vertex has at least one outgoing edge (no deadlocks). -/
  edges_nonempty : ∀ u : Fin n, edges u ≠ []
  /-- Every edge weight lies in `[-maxWeight, maxWeight]`. -/
  weight_bound : ∀ (u : Fin n) (e : Edge n), e ∈ edges u → e.weight.natAbs ≤ maxWeight

/-- Energy progress measure cap `M = (n - 1) * W`. -/
@[expose] def MeanPayoffGame.cap {n : ℕ} (G : MeanPayoffGame n) : ℕ :=
  (n - 1) * G.maxWeight

/-- Total number of directed edges `|E| = ∑ u, deg⁺(u)` in `G`. -/
@[expose] def MeanPayoffGame.totalEdges {n : ℕ} (G : MeanPayoffGame n) : ℕ :=
  ∑ u : Fin n, (G.edges u).length

/-- A positional strategy `σ` for Player 0 picks a valid outgoing edge at every Player 0 vertex. -/
@[expose] def IsValidStrategy0 {n : ℕ} (G : MeanPayoffGame n) (σ : Fin n → Edge n) : Prop :=
  ∀ u : Fin n, G.owner u = Player.zero → σ u ∈ G.edges u

/-- Edge `e` is allowed from vertex `u` under Player 0's positional strategy `σ`. -/
@[expose] def IsAllowedEdge {n : ℕ} (G : MeanPayoffGame n) (σ : Fin n → Edge n)
    (u : Fin n) (e : Edge n) : Prop :=
  e ∈ G.edges u ∧ (G.owner u = Player.zero → e = σ u)

/-- A finite edge list `p` forms a valid directed walk in `G` starting at `u`. -/
@[expose] def IsWalkFrom {n : ℕ} (G : MeanPayoffGame n) : Fin n → List (Edge n) → Prop
  | _, [] => True
  | u, e :: rest => e ∈ G.edges u ∧ IsWalkFrom G e.target rest

/-- A finite edge list `p` forms a valid walk from `u` consistent with Player 0's strategy `σ`. -/
@[expose] def IsStratWalkFrom {n : ℕ} (G : MeanPayoffGame n) (σ : Fin n → Edge n) :
    Fin n → List (Edge n) → Prop
  | _, [] => True
  | u, e :: rest => IsAllowedEdge G σ u e ∧ IsStratWalkFrom G σ e.target rest

/-- Final vertex reached after following edge walk `p` from `u`. -/
@[expose] def walkEnd {n : ℕ} : Fin n → List (Edge n) → Fin n
  | u, [] => u
  | _, e :: rest => walkEnd e.target rest

/-- Sum of integer weights along edge walk `p`. -/
@[expose] def walkWeight {n : ℕ} : List (Edge n) → ℤ
  | [] => 0
  | e :: rest => e.weight + walkWeight rest

/-- List of source vertices of each edge in walk `p` starting from `u`. -/
@[expose] def walkStarts {n : ℕ} : Fin n → List (Edge n) → List (Fin n)
  | _, [] => []
  | u, e :: rest => u :: walkStarts e.target rest

/-- `c` is a simple directed cycle in `G` starting and ending at `u`. -/
@[expose] def IsSimpleCycle {n : ℕ} (G : MeanPayoffGame n) (u : Fin n)
    (c : List (Edge n)) : Prop :=
  IsWalkFrom G u c ∧ c ≠ [] ∧ walkEnd u c = u ∧ (walkStarts u c).Nodup

/-- `c` is a simple directed cycle starting and ending at `u` consistent with strategy `σ`. -/
@[expose] def IsStratSimpleCycle {n : ℕ} (G : MeanPayoffGame n) (σ : Fin n → Edge n)
    (u : Fin n) (c : List (Edge n)) : Prop :=
  IsStratWalkFrom G σ u c ∧ c ≠ [] ∧ walkEnd u c = u ∧ (walkStarts u c).Nodup

/-- Rational cycle mean `(∑ w) / |c|` of a walk or cycle `c`. -/
@[expose] def cycleMean {n : ℕ} (c : List (Edge n)) : ℚ :=
  (walkWeight c : ℚ) / (c.length : ℚ)

/-- Vertex reached at step `k` of an infinite play `π : ℕ → Edge n` starting at `u`. -/
@[expose] def playVertex {n : ℕ} (u : Fin n) (π : ℕ → Edge n) : ℕ → Fin n
  | 0 => u
  | k + 1 => (π k).target

/-- `π` is a valid infinite play from `u` against Player 0's positional strategy `σ`. -/
@[expose] def IsInfinitePlay {n : ℕ} (G : MeanPayoffGame n) (σ : Fin n → Edge n)
    (u : Fin n) (π : ℕ → Edge n) : Prop :=
  ∀ k : ℕ, IsAllowedEdge G σ (playVertex u π k) (π k)

/-- Partial sum of the first `k` edge weights along an infinite play `π`. -/
@[expose] def playPrefixSum {n : ℕ} (π : ℕ → Edge n) : ℕ → ℤ
  | 0 => 0
  | k + 1 => playPrefixSum π k + (π k).weight

/-- Positional strategy `σ` guarantees every simple cycle reachable from `u` has sum `≥ 0`. -/
@[expose] def Player0WinsSimpleCycles {n : ℕ} (G : MeanPayoffGame n) (σ : Fin n → Edge n)
    (u : Fin n) : Prop :=
  IsValidStrategy0 G σ ∧
    ∀ (p c : List (Edge n)), IsStratWalkFrom G σ u p →
      IsStratSimpleCycle G σ (walkEnd u p) c → 0 ≤ walkWeight c

/-- Positional strategy `σ` guarantees every infinite play from `u` avoids `< -M` prefix drops. -/
@[expose] def Player0WinsSafePrefix {n : ℕ} (G : MeanPayoffGame n) (σ : Fin n → Edge n)
    (u : Fin n) : Prop :=
  IsValidStrategy0 G σ ∧
    ∀ (π : ℕ → Edge n), IsInfinitePlay G σ u π → ∀ k : ℕ, -(G.cap : ℤ) ≤ playPrefixSum π k

/-! ### Capped energy progress measures and computable monotone lifting -/

/-- Predicate asserting that a progress-measure value in `WithTop ℕ` is capped at `M`
(`x ≤ M` or `x = ⊤`). -/
@[expose] def IsCapped (M : ℕ) (x : WithTop ℕ) : Prop :=
  x ≤ (M : WithTop ℕ) ∨ x = ⊤

/-- Ordinal rank of a `WithTop ℕ` progress-measure value in `{0, …, M + 1}`, mapping `⊤` to
`M + 1`. -/
@[expose] def energyRank (M : ℕ) (x : WithTop ℕ) : ℕ :=
  x.untopD (M + 1)

/-- Local energy-consistency inequality `x + w ≥ y` on `WithTop ℕ`. -/
@[expose] def energyValidEdge : WithTop ℕ → ℤ → WithTop ℕ → Prop
  | ⊤, _, _ => True
  | (_ : ℕ), _, ⊤ => False
  | (a : ℕ), w, (b : ℕ) => (b : ℤ) ≤ (a : ℤ) + w

private def edgeReq (M : ℕ) (w : ℤ) : WithTop ℕ → WithTop ℕ
  | ⊤ => ⊤
  | (b : ℕ) =>
    let r := ((b : ℤ) - w).toNat
    if r ≤ M then WithTop.some r else ⊤

/-- Computable positional Player 0 strategy induced by an energy progress measure `g`, selecting
the first outgoing edge minimizing the local energy requirement [BrimEtAl2011, Section 3]. -/
def inducedStrategy0 {n : ℕ} (G : MeanPayoffGame n)
    (g : Fin n → WithTop ℕ) (u : Fin n) : Edge n :=
  ((G.edges u).argmin fun e => edgeReq G.cap e.weight (g e.target)).getD
    ((G.edges u).head (G.edges_nonempty u))

private def liftTarget {n : ℕ} (G : MeanPayoffGame n)
    (g : Fin n → WithTop ℕ) (u : Fin n) : WithTop ℕ :=
  match G.owner u with
  | Player.zero =>
    let best := inducedStrategy0 G g u
    edgeReq G.cap best.weight (g best.target)
  | Player.one =>
    ((G.edges u).map fun e => edgeReq G.cap e.weight (g e.target)).foldl max ((0 : ℕ) : WithTop ℕ)

/-- `g : Fin n → WithTop ℕ` is a valid small energy progress measure capped at `M = (n - 1) * W`
[BrimEtAl2011, Section 3]. -/
@[expose] def IsValidProgressMeasure {n : ℕ} (G : MeanPayoffGame n)
    (g : Fin n → WithTop ℕ) : Prop :=
  (∀ u : Fin n, IsCapped G.cap (g u)) ∧
    ∀ u : Fin n, match G.owner u with
      | Player.zero => ∃ e ∈ G.edges u, energyValidEdge (g u) e.weight (g e.target)
      | Player.one => ∀ e ∈ G.edges u, energyValidEdge (g u) e.weight (g e.target)

private def liftVertex {n : ℕ} (G : MeanPayoffGame n)
    (g : Fin n → WithTop ℕ) (u : Fin n) : Fin n → WithTop ℕ :=
  fun v => if v = u then max (g u) (liftTarget G g u) else g v

private def findInconsistent {n : ℕ} (G : MeanPayoffGame n)
    (g : Fin n → WithTop ℕ) : Option (Fin n) :=
  (List.finRange n).find? fun u => decide (¬ liftTarget G g u ≤ g u)

private structure LiftResult (n : ℕ) : Type where
  measure : Fin n → WithTop ℕ
  trace : List (Fin n)

private def liftLoop {n : ℕ} (G : MeanPayoffGame n) :
    ℕ → (Fin n → WithTop ℕ) → LiftResult n
  | 0, g => ⟨g, []⟩
  | fuel + 1, g =>
    match findInconsistent G g with
    | none => ⟨g, []⟩
    | some u =>
      let res := liftLoop G fuel (liftVertex G g u)
      ⟨res.measure, u :: res.trace⟩

private def runEnergyLifting {n : ℕ} (G : MeanPayoffGame n) : LiftResult n :=
  liftLoop G (n * (G.cap + 1)) (fun _ => ((0 : ℕ) : WithTop ℕ))

/-- Computable least small energy progress measure of `G` [BrimEtAl2011, Section 3]. -/
def leastProgressMeasure {n : ℕ} (G : MeanPayoffGame n) : Fin n → WithTop ℕ :=
  (runEnergyLifting G).measure

/-- Sequence of single-vertex lifts performed while computing `leastProgressMeasure G`. -/
def liftTrace {n : ℕ} (G : MeanPayoffGame n) : List (Fin n) :=
  (runEnergyLifting G).trace

/-- Combinatorial sum of outgoing degrees `∑_{u ∈ liftTrace G} deg⁺(u)` over the lifted-vertex
sequence `liftTrace G`. Note: this counts outgoing edges of lifted vertices only, not machine
running time (each step of the reference loop also rescans `Fin n` to locate an inconsistent
vertex). -/
@[expose] def liftedOutDegreeSum {n : ℕ} (G : MeanPayoffGame n) : ℕ :=
  ((liftTrace G).map fun u => (G.edges u).length).sum

/-! ### 1-player Karp minimum cycle mean, Bellman–Ford potential, and threshold reduction -/

/-- Integer potential `φ : Fin n → ℤ` certifying non-negative cycle weights: `φ u + w ≥ φ v`
[CLRS2009, Section 24.4]. -/
@[expose] def IsValidPotential {n : ℕ} (G : MeanPayoffGame n) (φ : Fin n → ℤ) : Prop :=
  ∀ (u : Fin n) (e : Edge n), e ∈ G.edges u → φ e.target ≤ φ u + e.weight

private def exactWalkStep {n : ℕ} (G : MeanPayoffGame n) (d : Fin n → ℤ) (u : Fin n) : ℤ :=
  let best := ((G.edges u).argmin fun e => e.weight + d e.target).getD
    ((G.edges u).head (G.edges_nonempty u))
  best.weight + d best.target

private def bfStep {n : ℕ} (G : MeanPayoffGame n) (d : Fin n → ℤ) (u : Fin n) : ℤ :=
  min (d u) (exactWalkStep G d u)

private def bfIter {n : ℕ} (G : MeanPayoffGame n) : ℕ → Fin n → ℤ
  | 0 => fun _ => 0
  | k + 1 => bfStep G (bfIter G k)

/-- Computable `(n - 1)`-round Bellman–Ford integer potential witness `u ↦ -bfIter G (n - 1) u`
[Bellman1958] [CLRS2009, Section 24.1]. -/
def bellmanFordPotential {n : ℕ} (G : MeanPayoffGame n) : Fin n → ℤ :=
  fun u => -bfIter G (n - 1) u

private def exactWalkMin {n : ℕ} (G : MeanPayoffGame n) : ℕ → Fin n → ℤ
  | 0 => fun _ => 0
  | k + 1 => exactWalkStep G (exactWalkMin G k)

private def karpVertexRatio {n : ℕ} (G : MeanPayoffGame n) (hn : 0 < n) (u : Fin n) : ℚ :=
  let ratio : Fin n → ℚ := fun k =>
    ((exactWalkMin G n u - exactWalkMin G k.val u : ℤ) : ℚ) / ((n - k.val : ℕ) : ℚ)
  ((List.finRange n).map ratio).foldl max (ratio ⟨0, hn⟩)

/-- Computable 1-player Karp minimum cycle mean `min_u max_{k < n} (d_n(u) - d_k(u)) / (n - k)`
on a sink-free multidigraph (using minimum length-`k` walks starting at `u`, the reversed-walk
variant of [Karp1978]). -/
def karpMinCycleMean {n : ℕ} (G : MeanPayoffGame n) (hn : 0 < n) : ℚ :=
  let best := ((List.finRange n).argmin (karpVertexRatio G hn)).getD ⟨0, hn⟩
  karpVertexRatio G hn best

private def scaleEdge {n : ℕ} (p : ℤ) (q : ℕ) (e : Edge n) : Edge n :=
  ⟨e.target, (q : ℤ) * e.weight - p⟩

/-- Threshold-shifted game reducing cycle-mean threshold `≥ p / q` (`0 < q`) to `≥ 0` via edge
scaling `w ↦ q * w - p` [ZwickPaterson1996] [BrimEtAl2011]. At zero denominator this map
still produces weights `-p`, but `Player0WinsThreshold` excludes that case. -/
@[expose] def thresholdGame {n : ℕ} (G : MeanPayoffGame n) (p : ℤ) (q : ℕ) :
    MeanPayoffGame n where
  owner := G.owner
  edges := fun u => (G.edges u).map fun e => ⟨e.target, (q : ℤ) * e.weight - p⟩
  maxWeight := q * G.maxWeight + p.natAbs
  edges_nonempty u := by simp [G.edges_nonempty u]
  weight_bound u e he := by
    rcases List.mem_map.mp he with ⟨e₀, he₀, rfl⟩
    have hbw := G.weight_bound u e₀ he₀
    have h1 := Int.natAbs_add_le ((q : ℤ) * e₀.weight) (-p)
    rw [← sub_eq_add_neg, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_neg] at h1
    exact le_trans h1 (Nat.add_le_add_right (Nat.mul_le_mul_left q hbw) _)

/-- A positive denominator and a positional strategy `σ` guaranteeing that every reachable
simple cycle from `u` has mean `≥ p / q`. -/
@[expose] def Player0WinsThreshold {n : ℕ} (G : MeanPayoffGame n) (p : ℤ) (q : ℕ)
    (σ : Fin n → Edge n) (u : Fin n) : Prop :=
  0 < q ∧ IsValidStrategy0 G σ ∧
    ∀ (pwalk c : List (Edge n)), IsStratWalkFrom G σ u pwalk →
      IsStratSimpleCycle G σ (walkEnd u pwalk) c → (p : ℚ) / (q : ℚ) ≤ cycleMean c

/-! ### Walk, energy-rank, and cycle decomposition lemmas -/

attribute [scoped grind =] walkEnd walkWeight playVertex playPrefixSum

/-- Concatenating walks composes their endpoints. -/
@[simp, scoped grind =]
theorem walkEnd_append {n : ℕ} : ∀ (u : Fin n) (p₁ p₂ : List (Edge n)),
    walkEnd u (p₁ ++ p₂) = walkEnd (walkEnd u p₁) p₂
  | _, [], _ => rfl
  | _, e :: rest, p₂ => walkEnd_append e.target rest p₂

/-- The weight of a concatenated walk is the sum of the two weights. -/
@[simp, scoped grind =]
theorem walkWeight_append {n : ℕ} : ∀ (p₁ p₂ : List (Edge n)),
    walkWeight (p₁ ++ p₂) = walkWeight p₁ + walkWeight p₂
  | [], _ => by simp [walkWeight]
  | e :: rest, p₂ => by simp [walkWeight, walkWeight_append rest p₂, add_assoc]

/-- The list of source vertices along a walk has the same length as the edge list. -/
@[simp, scoped grind =]
theorem walkStarts_length {n : ℕ} : ∀ (u : Fin n) (p : List (Edge n)),
    (walkStarts u p).length = p.length
  | _, [] => rfl
  | _, e :: rest => by simp [walkStarts, walkStarts_length e.target rest]

/-- A concatenated list is a valid walk iff both parts are valid walks meeting at the midpoint. -/
@[simp, scoped grind =]
theorem isWalkFrom_append {n : ℕ} (G : MeanPayoffGame n) :
    ∀ (u : Fin n) (p₁ p₂ : List (Edge n)),
      IsWalkFrom G u (p₁ ++ p₂) ↔ IsWalkFrom G u p₁ ∧ IsWalkFrom G (walkEnd u p₁) p₂
  | _, [], _ => by simp [IsWalkFrom, walkEnd]
  | _, e :: rest, p₂ => by
    simp only [List.cons_append, IsWalkFrom, walkEnd, isWalkFrom_append G e.target rest p₂,
      and_assoc]

/-- Ordinal rank of a finite `WithTop ℕ` progress-measure value. -/
@[scoped grind =]
theorem energyRank_coe (M a : ℕ) : energyRank M (WithTop.some a) = a := rfl

/-- Ordinal rank of `⊤` is `M + 1`. -/
@[simp, scoped grind =]
theorem energyRank_top (M : ℕ) : energyRank M ⊤ = M + 1 := rfl

/-- A finite `WithTop ℕ` value is capped at `M` iff it is at most `M`. -/
@[scoped grind =]
theorem isCapped_coe_iff (M a : ℕ) : IsCapped M (WithTop.some a) ↔ a ≤ M := by
  simp [IsCapped]

/-- Every value capped at `M` has ordinal rank at most `M + 1`. -/
theorem IsCapped.energyRank_le {M : ℕ} {x : WithTop ℕ} (hx : IsCapped M x) :
    energyRank M x ≤ M + 1 := by
  cases x with
  | top => exact le_rfl
  | coe a => grind

scoped grind_pattern IsCapped.energyRank_le => energyRank M x, IsCapped M x

section
variable {n : ℕ}

private theorem isWalkFrom_getElem {G : MeanPayoffGame n} {w : Fin n} :
    ∀ {q : List (Edge n)}, IsWalkFrom G w q → ∀ (i : ℕ) (_ : i < q.length),
      q[i] ∈ G.edges (walkEnd w (q.take i)) ∧ q[i].target = walkEnd w (q.take (i + 1))
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, hq, 0, _ => ⟨hq.1, rfl⟩
  | _ :: _, hq, i + 1, hi => isWalkFrom_getElem hq.2 i (Nat.lt_of_succ_lt_succ hi)

private theorem simple_walk_length_lt {u : Fin n} {p : List (Edge n)}
    (hnd : (walkStarts u p ++ [walkEnd u p]).Nodup) : p.length < n := by
  have hc := List.Nodup.length_le_card hnd
  simp only [Fintype.card_fin] at hc
  grind

private theorem split_at_mem_walkStarts {u v : Fin n} : ∀ {p : List (Edge n)},
    v ∈ walkStarts u p → ∃ p₁ p₂, p = p₁ ++ p₂ ∧ p₂ ≠ [] ∧ walkEnd u p₁ = v
  | [], hv => by simp [walkStarts] at hv
  | e :: rest, hv => by
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact ⟨[], e :: rest, rfl, List.cons_ne_nil _ _, rfl⟩
    · rcases split_at_mem_walkStarts hv' with ⟨q₁, q₂, hq, hq2, hend⟩
      exact ⟨e :: q₁, q₂, by simp [hq], hq2, hend⟩

private theorem split_of_not_nodup_starts {u : Fin n} : ∀ {p : List (Edge n)},
    ¬ (walkStarts u p).Nodup →
    ∃ a b d, p = a ++ b ++ d ∧ b ≠ [] ∧ d ≠ [] ∧ walkEnd (walkEnd u a) b = walkEnd u a
  | [], hnd => absurd List.nodup_nil hnd
  | e :: rest, hnd => by
    simp only [walkStarts, List.nodup_cons, not_and] at hnd
    by_cases hmem : u ∈ walkStarts e.target rest
    · rcases split_at_mem_walkStarts hmem with ⟨q₁, q₂, hq, hq2, hend⟩
      exact ⟨[], e :: q₁, q₂, by simp [hq], List.cons_ne_nil _ _, hq2, hend⟩
    · rcases split_of_not_nodup_starts (hnd hmem) with ⟨a, b, d, hq, hb, hd, hend⟩
      exact ⟨e :: a, b, d, by simp [hq], hb, hd, hend⟩

private theorem split_of_not_nodup_vertices {u : Fin n} {p : List (Edge n)}
    (hnd : ¬ (walkStarts u p ++ [walkEnd u p]).Nodup) :
    ∃ a b d, p = a ++ b ++ d ∧ b ≠ [] ∧ walkEnd (walkEnd u a) b = walkEnd u a := by
  by_cases hs : (walkStarts u p).Nodup
  · rcases split_at_mem_walkStarts (by_contra fun hnot => hnd (List.nodup_append.mpr
      ⟨hs, List.nodup_singleton _, fun _ hx _ hy hxy =>
        hnot ((hxy.trans (List.mem_singleton.mp hy)) ▸ hx)⟩)) with ⟨a, b, rfl, hb, hend⟩
    exact ⟨a, b, [], by simp, hb, by grind⟩
  · rcases split_of_not_nodup_starts hs with ⟨a, b, d, hq, hb, _, hend⟩
    exact ⟨a, b, d, hq, hb, hend⟩

private theorem cycle_weight_rat_ge_of_simple {G : MeanPayoffGame n} {u : Fin n} {μ : ℚ}
    (hsimple : ∀ p c, IsWalkFrom G u p →
      IsSimpleCycle G (walkEnd u p) c → μ * (c.length : ℚ) ≤ (walkWeight c : ℚ))
    (p c : List (Edge n)) (hp : IsWalkFrom G u p) (hc : IsWalkFrom G (walkEnd u p) c)
    (hne : c ≠ []) (hend : walkEnd (walkEnd u p) c = walkEnd u p) :
    μ * (c.length : ℚ) ≤ (walkWeight c : ℚ) := by
  by_cases hnd : (walkStarts (walkEnd u p) c).Nodup
  · exact hsimple p c hp ⟨hc, hne, hend, hnd⟩
  · rcases split_of_not_nodup_starts hnd with ⟨a, b, d, rfl, hb, hd, hbend⟩
    simp only [isWalkFrom_append, walkEnd_append, hbend] at hc hend
    have _ : b.length < (a ++ b ++ d).length := by
      simpa [Nat.add_assoc] using
        Nat.lt_add_left a.length (Nat.lt_add_of_pos_right (List.length_pos_of_ne_nil hd))
    have _ : a.length + d.length < (a ++ b ++ d).length := by
      simpa [Nat.add_assoc] using Nat.add_lt_add_left
        (Nat.lt_add_of_pos_left (n := d.length) (List.length_pos_of_ne_nil hb)) a.length
    have h1 := cycle_weight_rat_ge_of_simple hsimple (p ++ a) b
      ((isWalkFrom_append G u p a).mpr ⟨hp, hc.1.1⟩) (walkEnd_append u p a ▸ hc.1.2) hb
      (by rw [walkEnd_append, hbend])
    have h2 := cycle_weight_rat_ge_of_simple hsimple p (a ++ d) hp
      ((isWalkFrom_append G _ a d).mpr ⟨hc.1.1, hc.2⟩)
      (fun h => hd (List.append_eq_nil_iff.mp h).2) (by rw [walkEnd_append, hend])
    simp only [List.length_append, walkWeight_append, Nat.cast_add, Int.cast_add] at h1 h2 ⊢
    linarith
termination_by c.length

private theorem exists_simple_walk_rat_le {G : MeanPayoffGame n} {u : Fin n} {μ : ℚ}
    (hsimple : ∀ p c, IsWalkFrom G u p →
      IsSimpleCycle G (walkEnd u p) c → μ * (c.length : ℚ) ≤ (walkWeight c : ℚ))
    (p : List (Edge n)) (hp : IsWalkFrom G u p) :
    ∃ q, IsWalkFrom G u q ∧ (walkStarts u q ++ [walkEnd u q]).Nodup ∧
      walkEnd u q = walkEnd u p ∧ q.length ≤ p.length ∧
      (walkWeight q : ℚ) + μ * ((p.length - q.length : ℕ) : ℚ) ≤ (walkWeight p : ℚ) := by
  by_cases hnd : (walkStarts u p ++ [walkEnd u p]).Nodup
  · exact ⟨p, hp, hnd, rfl, le_rfl, by simp⟩
  · rcases split_of_not_nodup_vertices hnd with ⟨a, b, d, rfl, hb, hbend⟩
    simp only [isWalkFrom_append, walkEnd_append, hbend] at hp
    have hlt : a.length + d.length < (a ++ b ++ d).length := by
      simpa [Nat.add_assoc] using Nat.add_lt_add_left
        (Nat.lt_add_of_pos_left (n := d.length) (List.length_pos_of_ne_nil hb)) a.length
    have hb_ge := cycle_weight_rat_ge_of_simple hsimple a b hp.1.1 hp.1.2 hb hbend
    rcases exists_simple_walk_rat_le hsimple (a ++ d)
      ((isWalkFrom_append G u a d).mpr ⟨hp.1.1, hp.2⟩) with ⟨q, hq, hqnd, hqend, hqlen, hqw⟩
    have hqle : q.length ≤ (a ++ b ++ d).length := hqlen.trans (List.length_append ▸ hlt.le)
    refine ⟨q, hq, hqnd, by simp [hqend, hbend], hqle, ?_⟩
    rw [Nat.cast_sub hqle]
    rw [Nat.cast_sub hqlen] at hqw
    simp only [List.length_append, walkWeight_append, Nat.cast_add, Int.cast_add] at hqw ⊢
    linarith
termination_by p.length

end

/-! ### Private energy-order algebra and soundness helpers -/

private theorem zero_le_withTop (x : WithTop ℕ) : ((0 : ℕ) : WithTop ℕ) ≤ x := by
  cases x <;> simp

private theorem edgeReq_isCapped (M : ℕ) (w : ℤ) : ∀ val, IsCapped M (edgeReq M w val)
  | ⊤ => Or.inr rfl
  | WithTop.some b => by
    dsimp only [edgeReq]
    split_ifs with h
    · exact Or.inl (WithTop.coe_le_coe.mpr h)
    · exact Or.inr rfl

private theorem edgeReq_le_iff {M : ℕ} {w : ℤ} : ∀ {val x : WithTop ℕ}, IsCapped M x →
    (edgeReq M w val ≤ x ↔ energyValidEdge x w val)
  | _, ⊤, _ => iff_of_true le_top trivial
  | ⊤, WithTop.some _, _ => by simp [edgeReq, energyValidEdge]
  | WithTop.some b, WithTop.some a, hx => by
    have ha := (isCapped_coe_iff M a).mp hx
    dsimp only [edgeReq, energyValidEdge]
    split_ifs with h
    · simp only [WithTop.coe_le_coe]
      omega
    · simp only [top_le_iff, WithTop.coe_ne_top, false_iff]
      omega

private theorem edgeReq_mono {M : ℕ} {w : ℤ} : ∀ {v₁ v₂ : WithTop ℕ},
    v₁ ≤ v₂ → edgeReq M w v₁ ≤ edgeReq M w v₂
  | ⊤, _, h => by simp [top_le_iff.mp h]
  | WithTop.some _, ⊤, _ => le_top
  | WithTop.some a, WithTop.some b, h => by
    have hab := WithTop.coe_le_coe.mp h
    dsimp only [edgeReq]
    split_ifs
    · exact WithTop.coe_le_coe.mpr (by omega)
    · exact le_top
    · omega
    · exact le_rfl

private theorem energyRank_lt_max_of_not_le {M : ℕ} : ∀ {x y : WithTop ℕ},
    IsCapped M x → ¬ y ≤ x → energyRank M x < energyRank M (max x y)
  | ⊤, _, _, hnot => absurd le_top hnot
  | WithTop.some _, ⊤, hx, _ => by
    rw [max_eq_right le_top]
    grind
  | WithTop.some a, WithTop.some b, hx, hnot => by
    have : ¬ b ≤ a := fun h => hnot (WithTop.coe_le_coe.mpr h)
    rw [← WithTop.coe_max]
    grind

private theorem inducedStrategy0_validEdge {n : ℕ} {G : MeanPayoffGame n} {g : Fin n → WithTop ℕ}
    (hg : IsValidProgressMeasure G g) (u : Fin n) (e : Edge n)
    (he : IsAllowedEdge G (inducedStrategy0 G g) u e) :
    energyValidEdge (g u) e.weight (g e.target) := by
  cases hown : G.owner u with
  | one => exact (hown ▸ hg.2 u) e he.1
  | zero =>
    rcases hown ▸ hg.2 u with ⟨e₀, he₀, hve₀⟩
    rw [he.2 hown, ← edgeReq_le_iff (hg.1 u)]
    exact (List.getD_argmin_le
      (f := fun e' => edgeReq G.cap e'.weight (g e'.target)) he₀ _).trans
      ((edgeReq_le_iff (hg.1 u)).mpr hve₀)

private theorem energy_step_of_validEdge {a : ℕ} {w : ℤ} : ∀ {val : WithTop ℕ},
    energyValidEdge (WithTop.some a) w val →
    ∃ c : ℕ, val = WithTop.some c ∧ (c : ℤ) ≤ (a : ℤ) + w
  | ⊤, hve => False.elim hve
  | WithTop.some c, hve => ⟨c, rfl, hve⟩

private theorem walk_energy_step {n : ℕ} {G : MeanPayoffGame n} {g : Fin n → WithTop ℕ}
    (hg : IsValidProgressMeasure G g) :
    ∀ {u : Fin n} {p : List (Edge n)}, IsStratWalkFrom G (inducedStrategy0 G g) u p →
    ∀ {a : ℕ}, g u = WithTop.some a →
    ∃ b : ℕ, g (walkEnd u p) = WithTop.some b ∧ (b : ℤ) ≤ (a : ℤ) + walkWeight p
  | _, [], _, a, hu => ⟨a, hu, by simp [walkWeight]⟩
  | u, e :: rest, hp, a, hu => by
    obtain ⟨c, hgt, hce⟩ := energy_step_of_validEdge (hu ▸ inducedStrategy0_validEdge hg u e hp.1)
    obtain ⟨b, hgb, hle⟩ := walk_energy_step hg hp.2 hgt
    exact ⟨b, hgb, by grind⟩

private theorem play_energy_step {n : ℕ} {G : MeanPayoffGame n} {g : Fin n → WithTop ℕ}
    (hg : IsValidProgressMeasure G g) {u : Fin n} {a : ℕ} (hgu : g u = WithTop.some a)
    {π : ℕ → Edge n} (hπ : IsInfinitePlay G (inducedStrategy0 G g) u π) :
    ∀ k : ℕ, ∃ b : ℕ,
      g (playVertex u π k) = WithTop.some b ∧ (b : ℤ) ≤ (a : ℤ) + playPrefixSum π k
  | 0 => ⟨a, hgu, by simp [playPrefixSum]⟩
  | k + 1 => by
    obtain ⟨b, hgb, hle⟩ := play_energy_step hg hgu hπ k
    obtain ⟨c, hgt, hce⟩ := energy_step_of_validEdge
      (hgb ▸ inducedStrategy0_validEdge hg (playVertex u π k) (π k) (hπ k))
    exact ⟨c, hgt, by grind⟩

/-! ### Positional Player-0 soundness of small energy progress measures -/

/-- The positional Player 0 strategy induced by any `g : Fin n → WithTop ℕ` picks a valid outgoing
edge at every Player 0 vertex. -/
theorem inducedStrategy0_valid {n : ℕ} (G : MeanPayoffGame n) (g : Fin n → WithTop ℕ) :
    IsValidStrategy0 G (inducedStrategy0 G g) :=
  fun u _ => List.getD_argmin_mem (G.edges_nonempty u) _

/-- Positional soundness (simple cycles): a valid small energy progress measure finite at `u`
(`g u ≠ ⊤`) ensures every reachable simple cycle under `inducedStrategy0 G g` has non-negative
weight [BrimEtAl2011, Section 3]. -/
theorem IsValidProgressMeasure.reachable_simpleCycle_nonneg {n : ℕ} {G : MeanPayoffGame n}
    {g : Fin n → WithTop ℕ} {u : Fin n} (hg : IsValidProgressMeasure G g) (hu : g u ≠ ⊤) :
    Player0WinsSimpleCycles G (inducedStrategy0 G g) u := by
  refine ⟨inducedStrategy0_valid G g, fun p c hp ⟨hc_walk, _, hc_end, _⟩ => ?_⟩
  obtain ⟨a, hgu⟩ := WithTop.ne_top_iff_exists.mp hu
  obtain ⟨b, hgb, _⟩ := walk_energy_step hg hp hgu.symm
  obtain ⟨b', hgb', hle⟩ := walk_energy_step hg hc_walk hgb
  rcases WithTop.coe_inj.mp (hgb.symm.trans (hc_end ▸ hgb')) with rfl
  omega

/-- Positional soundness (prefix drops): a valid small energy progress measure finite at `u`
(`g u ≠ ⊤`) ensures every infinite play under `inducedStrategy0 G g` avoids prefix drops below
`-G.cap` [BrimEtAl2011, Section 3]. -/
theorem IsValidProgressMeasure.player0WinsSafePrefix {n : ℕ} {G : MeanPayoffGame n}
    {g : Fin n → WithTop ℕ} {u : Fin n} (hg : IsValidProgressMeasure G g) (hu : g u ≠ ⊤) :
    Player0WinsSafePrefix G (inducedStrategy0 G g) u := by
  refine ⟨inducedStrategy0_valid G g, fun π hπ k => ?_⟩
  obtain ⟨a, hgu⟩ := WithTop.ne_top_iff_exists.mp hu
  have hcap := hg.1 u
  obtain ⟨b, _, hle⟩ := play_energy_step hg hgu.symm hπ k
  grind

/-! ### Monotone lifting invariants and least fixed point -/

section
variable {n : ℕ}

private theorem liftTarget_isCapped (G : MeanPayoffGame n) (g : Fin n → WithTop ℕ) (u : Fin n) :
    IsCapped G.cap (liftTarget G g u) := by
  unfold liftTarget
  cases G.owner u with
  | zero => exact edgeReq_isCapped _ _ _
  | one =>
    by_cases htop : ⊤ ∈ (G.edges u).map fun e => edgeReq G.cap e.weight (g e.target)
    · exact Or.inr (top_le_iff.mp (List.mem_le_foldl_max htop))
    · refine Or.inl (List.foldl_max_le (WithTop.coe_le_coe.mpr (Nat.zero_le G.cap)) fun y hy => ?_)
      rcases List.mem_map.mp hy with ⟨e, _, rfl⟩
      exact (edgeReq_isCapped G.cap e.weight (g e.target)).resolve_right fun h => htop (h ▸ hy)

private theorem liftTarget_le_iff (G : MeanPayoffGame n) (g : Fin n → WithTop ℕ)
    (u : Fin n) {x : WithTop ℕ} (hx : IsCapped G.cap x) :
    liftTarget G g u ≤ x ↔
      match G.owner u with
      | Player.zero => ∃ e ∈ G.edges u, energyValidEdge x e.weight (g e.target)
      | Player.one => ∀ e ∈ G.edges u, energyValidEdge x e.weight (g e.target) := by
  unfold liftTarget
  cases G.owner u with
  | zero =>
    refine ⟨fun hle => ⟨inducedStrategy0 G g u, List.getD_argmin_mem (G.edges_nonempty u) _,
        (edgeReq_le_iff hx).mp hle⟩, fun ⟨e, he, hve⟩ =>
      (List.getD_argmin_le (f := fun e' => edgeReq G.cap e'.weight (g e'.target)) he _).trans
        ((edgeReq_le_iff hx).mpr hve)⟩
  | one =>
    refine ⟨fun hle e he =>
        (edgeReq_le_iff hx).mp ((List.mem_le_foldl_max (List.mem_map_of_mem he)).trans hle),
      fun h => List.foldl_max_le (zero_le_withTop x) fun y hy => ?_⟩
    rcases List.mem_map.mp hy with ⟨e, he, rfl⟩
    exact (edgeReq_le_iff hx).mpr (h e he)

private theorem liftTarget_mono (G : MeanPayoffGame n) {g₁ g₂ : Fin n → WithTop ℕ}
    (hle : ∀ v, g₁ v ≤ g₂ v) (u : Fin n) : liftTarget G g₁ u ≤ liftTarget G g₂ u := by
  unfold liftTarget
  cases hown : G.owner u with
  | zero =>
    exact (List.getD_argmin_le (f := fun e' => edgeReq G.cap e'.weight (g₁ e'.target))
      (inducedStrategy0_valid G g₂ u hown) _).trans (edgeReq_mono (hle _))
  | one =>
    refine List.foldl_max_le (List.le_foldl_max_self _ _) fun y hy => ?_
    rcases List.mem_map.mp hy with ⟨e, he, rfl⟩
    exact (edgeReq_mono (hle e.target)).trans (List.mem_le_foldl_max (List.mem_map_of_mem he))

private theorem liftVertex_isCapped (G : MeanPayoffGame n) {g : Fin n → WithTop ℕ}
    (hg : ∀ v, IsCapped G.cap (g v)) (u v : Fin n) : IsCapped G.cap (liftVertex G g u v) := by
  dsimp only [liftVertex]
  split_ifs
  · rcases hg u with hx | htop <;> rcases liftTarget_isCapped G g u with hy | htop' <;>
      simp [IsCapped, *]
  · exact hg v

private theorem liftVertex_le_of_valid {G : MeanPayoffGame n} {g h : Fin n → WithTop ℕ}
    (hgh : ∀ v, g v ≤ h v) (hh : IsValidProgressMeasure G h) (u v : Fin n) :
    liftVertex G g u v ≤ h v := by
  dsimp only [liftVertex]
  split_ifs with hvu
  · subst hvu
    exact max_le (hgh v) ((liftTarget_mono G hgh v).trans
      ((liftTarget_le_iff G h v (hh.1 v)).mpr (hh.2 v)))
  · exact hgh v

private theorem liftLoop_zero_valid (G : MeanPayoffGame n) {g : Fin n → WithTop ℕ}
    (hg : ∀ v, IsCapped G.cap (g v))
    (hsum : n * (G.cap + 1) ≤ ∑ v : Fin n, energyRank G.cap (g v)) :
    IsValidProgressMeasure G g := by
  refine ⟨hg, fun u => (liftTarget_le_iff G g u (hg u)).mp ?_⟩
  cases hgu : g u with
  | top => exact le_top
  | coe a =>
    have := hg u
    have hlt := Finset.sum_lt_sum (fun v _ => (hg v).energyRank_le) ⟨u, Finset.mem_univ u, by grind⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_id] at hlt
    omega

private theorem sum_energyRank_lt_liftVertex (G : MeanPayoffGame n) {g : Fin n → WithTop ℕ}
    {u : Fin n} (hgu : IsCapped G.cap (g u)) (hnot : ¬ liftTarget G g u ≤ g u) :
    ∑ v : Fin n, energyRank G.cap (g v) < ∑ v : Fin n, energyRank G.cap (liftVertex G g u v) := by
  have hlt := energyRank_lt_max_of_not_le hgu hnot
  refine Finset.sum_lt_sum (fun v _ => ?_) ⟨u, Finset.mem_univ u, by simpa [liftVertex] using hlt⟩
  by_cases hvu : v = u
  · subst hvu
    simpa [liftVertex] using le_of_lt hlt
  · simp [liftVertex, hvu]

private def LiftInv (G : MeanPayoffGame n) (fuel : ℕ) (g : Fin n → WithTop ℕ) : Prop :=
  (∀ v, IsCapped G.cap ((liftLoop G fuel g).measure v)) ∧
  (∀ h, IsValidProgressMeasure G h → (∀ v, g v ≤ h v) → ∀ v, (liftLoop G fuel g).measure v ≤ h v) ∧
  (∀ v, (liftLoop G fuel g).trace.count v + energyRank G.cap (g v) ≤
    energyRank G.cap ((liftLoop G fuel g).measure v)) ∧
  (n * (G.cap + 1) ≤ fuel + ∑ v : Fin n, energyRank G.cap (g v) →
    IsValidProgressMeasure G (liftLoop G fuel g).measure) ∧
  (∀ v, (liftLoop G fuel g).measure v ≠ g v → v ∈ (liftLoop G fuel g).trace)

private theorem liftLoop_invariants (G : MeanPayoffGame n) :
    ∀ (fuel : ℕ) (g : Fin n → WithTop ℕ), (∀ v, IsCapped G.cap (g v)) → LiftInv G fuel g
  | 0, g, hg =>
    ⟨hg, fun _ _ hgh => hgh, fun _ => by simp [liftLoop],
      fun hfuel => liftLoop_zero_valid G hg (by simpa [liftLoop] using hfuel),
      fun _ hne => absurd rfl hne⟩
  | fuel + 1, g, hg => by
    dsimp only [LiftInv, liftLoop]
    cases hfind : findInconsistent G g with
    | none =>
      exact ⟨hg, fun _ _ hgh => hgh, fun _ => by simp,
        fun _ => ⟨hg, fun u => (liftTarget_le_iff G g u (hg u)).mp
          (by simpa using List.find?_eq_none.mp hfind u (List.mem_finRange u))⟩,
        fun _ hne => absurd rfl hne⟩
    | some u =>
      have hnot : ¬ liftTarget G g u ≤ g u := by simpa using List.find?_some hfind
      have hsum_lt := sum_energyRank_lt_liftVertex G (hg u) hnot
      rcases liftLoop_invariants G fuel (liftVertex G g u) (liftVertex_isCapped G hg u) with
        ⟨hcap', hle', hcnt', hval', hmem'⟩
      refine ⟨hcap', fun h hh hgh => hle' h hh (liftVertex_le_of_valid hgh hh u), ?_,
        fun hfuel => hval' (by omega), ?_⟩
      · intro v
        have hcv := hcnt' v
        by_cases hvu : v = u
        · subst hvu
          have := energyRank_lt_max_of_not_le (hg v) hnot
          simp only [liftVertex, ↓reduceIte, List.count_cons_self] at hcv ⊢
          omega
        · simpa [liftVertex, hvu, List.count_cons_of_ne (Ne.symm hvu)] using hcv
      · intro v hne
        by_cases hvu : v = u
        · exact hvu ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem u (hmem' v (by simpa [liftVertex, hvu] using hne))

private theorem runEnergyLifting_invariants (G : MeanPayoffGame n) :
    LiftInv G (n * (G.cap + 1)) (fun _ => ((0 : ℕ) : WithTop ℕ)) :=
  liftLoop_invariants G _ _ (fun _ => Or.inl (WithTop.coe_le_coe.mpr (Nat.zero_le _)))

end

/-- Monotone energy lifting always reaches a valid small energy progress measure
[BrimEtAl2011, Section 3]. -/
theorem leastProgressMeasure_isValid {n : ℕ} (G : MeanPayoffGame n) :
    IsValidProgressMeasure G (leastProgressMeasure G) :=
  (runEnergyLifting_invariants G).2.2.2.1 (by simp)

/-- `leastProgressMeasure G` is pointwise below every valid small energy progress measure
[BrimEtAl2011, Section 3]. -/
theorem leastProgressMeasure_le {n : ℕ} {G : MeanPayoffGame n} {g : Fin n → WithTop ℕ}
    (hg : IsValidProgressMeasure G g) (u : Fin n) :
    leastProgressMeasure G u ≤ g u :=
  (runEnergyLifting_invariants G).2.1 g hg (fun v => zero_le_withTop (g v)) u

/-- `leastProgressMeasure G u ≠ ⊤` iff some valid small energy progress measure is finite at `u`. -/
theorem leastProgressMeasure_ne_top_iff_exists_progressMeasure {n : ℕ} (G : MeanPayoffGame n)
    (u : Fin n) :
    leastProgressMeasure G u ≠ ⊤ ↔
      ∃ g : Fin n → WithTop ℕ, IsValidProgressMeasure G g ∧ g u ≠ ⊤ :=
  ⟨fun h => ⟨leastProgressMeasure G, leastProgressMeasure_isValid G, h⟩,
    fun ⟨_, hg, hgu⟩ htop => hgu (top_le_iff.mp (htop ▸ leastProgressMeasure_le hg u))⟩

/-! ### Bellman–Ford walk bounds, positional completeness, and combinatorial lift bounds -/

section
variable {n : ℕ}

private theorem bfIter_le_walk (G : MeanPayoffGame n) :
    ∀ (k : ℕ) (u : Fin n) (p : List (Edge n)),
      IsWalkFrom G u p → p.length ≤ k → bfIter G k u ≤ walkWeight p
  | 0, _, [], _, _ => le_rfl
  | 0, _, _ :: _, _, hlen => by simp at hlen
  | k + 1, u, [], _, _ => (min_le_left _ _).trans (bfIter_le_walk G k u [] trivial (Nat.zero_le k))
  | k + 1, u, e :: rest, hp, hlen => by
    have h1 : bfIter G (k + 1) u ≤ e.weight + bfIter G k e.target :=
      (min_le_right _ _).trans
        (List.getD_argmin_le (f := fun e' => e'.weight + bfIter G k e'.target) hp.1 _)
    have h2 := bfIter_le_walk G k e.target rest hp.2 (Nat.le_of_succ_le_succ hlen)
    grind

private theorem exists_edge_exactWalkStep (G : MeanPayoffGame n) (d : Fin n → ℤ) (u : Fin n) :
    ∃ e ∈ G.edges u, exactWalkStep G d u = e.weight + d e.target :=
  ⟨_, List.getD_argmin_mem (G.edges_nonempty u) _, rfl⟩

private theorem exists_walk_eq_bfIter (G : MeanPayoffGame n) :
    ∀ (k : ℕ) (u : Fin n), ∃ p, IsWalkFrom G u p ∧ p.length ≤ k ∧ walkWeight p = bfIter G k u
  | 0, _ => ⟨[], trivial, le_rfl, rfl⟩
  | k + 1, u => by
    rcases min_choice (bfIter G k u) (exactWalkStep G (bfIter G k) u) with h | h
    · rcases exists_walk_eq_bfIter G k u with ⟨p, hp, hlen, hw⟩
      exact ⟨p, hp, Nat.le_succ_of_le hlen, hw.trans h.symm⟩
    · rcases exists_edge_exactWalkStep G (bfIter G k) u with ⟨e, he, hfe⟩
      rcases exists_walk_eq_bfIter G k e.target with ⟨p, hp, hlen, hw⟩
      exact ⟨e :: p, ⟨he, hp⟩, Nat.succ_le_succ hlen,
        (congrArg (e.weight + ·) hw).trans (hfe.symm.trans h.symm)⟩

private theorem walkWeight_natAbs_le (G : MeanPayoffGame n) :
    ∀ {w : Fin n} {p : List (Edge n)}, IsWalkFrom G w p →
      (walkWeight p).natAbs ≤ p.length * G.maxWeight
  | _, [], _ => by simp [walkWeight]
  | w, e :: rest, hp => by
    have h1 := G.weight_bound w e hp.1
    have h2 := walkWeight_natAbs_le G hp.2
    have hadd := Int.natAbs_add_le e.weight (walkWeight rest)
    simp only [walkWeight, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem bfIter_edge_le_of_nonneg_cycles (G : MeanPayoffGame n)
    {u : Fin n} {e : Edge n} (he : e ∈ G.edges u)
    (hcyc : ∀ p c, IsWalkFrom G u p → IsSimpleCycle G (walkEnd u p) c → 0 ≤ walkWeight c) :
    bfIter G (n - 1) u ≤ e.weight + bfIter G (n - 1) e.target := by
  obtain ⟨p, hp, _, hwp⟩ := exists_walk_eq_bfIter G (n - 1) e.target
  obtain ⟨q, hq, hqnd, _, _, hqw⟩ := exists_simple_walk_rat_le (μ := 0)
    (fun p₁ c hp₁ hc => by simpa using Int.cast_nonneg (R := ℚ) (hcyc p₁ c hp₁ hc))
    (e :: p) ⟨he, hp⟩
  have hlt := simple_walk_length_lt hqnd
  have hle := bfIter_le_walk G (n - 1) u q hq (by omega)
  have hqw_int : walkWeight q ≤ walkWeight (e :: p) := by
    exact_mod_cast (by simpa using hqw : (walkWeight q : ℚ) ≤ (walkWeight (e :: p) : ℚ))
  grind

private def stratGame (G : MeanPayoffGame n) (σ : Fin n → Edge n)
    (hσ : IsValidStrategy0 G σ) : MeanPayoffGame n where
  owner _ := Player.one
  edges u := if G.owner u = Player.zero then [σ u] else G.edges u
  maxWeight := G.maxWeight
  edges_nonempty u := by split_ifs <;> simp [G.edges_nonempty u]
  weight_bound u e he := by
    split_ifs at he with hown
    · exact List.mem_singleton.mp he ▸ G.weight_bound u (σ u) (hσ u hown)
    · exact G.weight_bound u e he

private theorem mem_stratGame_edges_iff {G : MeanPayoffGame n} {σ : Fin n → Edge n}
    (hσ : IsValidStrategy0 G σ) (u : Fin n) (e : Edge n) :
    e ∈ (stratGame G σ hσ).edges u ↔ IsAllowedEdge G σ u e := by
  dsimp [stratGame, IsAllowedEdge]
  split_ifs with hown
  · exact ⟨fun h => ⟨List.mem_singleton.mp h ▸ hσ u hown, fun _ => List.mem_singleton.mp h⟩,
      fun h => List.mem_singleton.mpr (h.2 hown)⟩
  · exact ⟨fun h => ⟨h, fun h0 => absurd h0 hown⟩, fun h => h.1⟩

private theorem isWalkFrom_stratGame_iff {G : MeanPayoffGame n} {σ : Fin n → Edge n}
    (hσ : IsValidStrategy0 G σ) : ∀ u p, IsWalkFrom (stratGame G σ hσ) u p ↔ IsStratWalkFrom G σ u p
  | _, [] => Iff.rfl
  | u, e :: rest =>
    and_congr (mem_stratGame_edges_iff hσ u e) (isWalkFrom_stratGame_iff hσ e.target rest)

private theorem isStratSimpleCycle_stratGame_iff {G : MeanPayoffGame n} {σ : Fin n → Edge n}
    (hσ : IsValidStrategy0 G σ) (u : Fin n) (c : List (Edge n)) :
    IsSimpleCycle (stratGame G σ hσ) u c ↔ IsStratSimpleCycle G σ u c :=
  and_congr (isWalkFrom_stratGame_iff hσ u c) Iff.rfl

private theorem exists_progressMeasure_of_player0WinsSimpleCycles {G : MeanPayoffGame n}
    {σ : Fin n → Edge n} {u : Fin n} (hwin : Player0WinsSimpleCycles G σ u) :
    ∃ g : Fin n → WithTop ℕ, IsValidProgressMeasure G g ∧ g u ≠ ⊤ := by
  classical
  let H := stratGame G σ hwin.1
  let R : Fin n → Prop := fun v =>
    ∀ p c, IsWalkFrom H v p → IsSimpleCycle H (walkEnd v p) c → 0 ≤ walkWeight c
  let d : Fin n → ℤ := fun v => bfIter H (n - 1) v
  let g : Fin n → WithTop ℕ := fun v => if R v then WithTop.some (-d v).toNat else ⊤
  have hd_le_zero : ∀ v, d v ≤ 0 := fun v => bfIter_le_walk H (n - 1) v [] trivial (Nat.zero_le _)
  have hRu : R u := fun p c hp hc => hwin.2 p c
    ((isWalkFrom_stratGame_iff hwin.1 u p).mp hp)
    ((isStratSimpleCycle_stratGame_iff hwin.1 _ c).mp hc)
  refine ⟨g, ⟨fun v => ?_, fun v => ?_⟩, by simp [g, hRu]⟩
  · dsimp only [g]
    split_ifs
    · obtain ⟨p, hp, hlen, hwp⟩ := exists_walk_eq_bfIter H (n - 1) v
      have : (walkWeight p).natAbs ≤ G.cap :=
        (walkWeight_natAbs_le H hp).trans (Nat.mul_le_mul_right G.maxWeight hlen)
      have := hd_le_zero v
      have : d v = walkWeight p := hwp.symm
      exact (isCapped_coe_iff G.cap _).mpr (by omega)
    · exact Or.inr rfl
  · have hve_H : ∀ e ∈ H.edges v, energyValidEdge (g v) e.weight (g e.target) := fun e he => by
      by_cases hRv : R v
      · have hRt : R e.target := fun p c hp hc => hRv (e :: p) c ⟨he, hp⟩ hc
        have := hd_le_zero v
        have := hd_le_zero e.target
        have : d v ≤ e.weight + d e.target := bfIter_edge_le_of_nonneg_cycles H he hRv
        simp only [g, hRv, hRt, ↓reduceIte, energyValidEdge]
        omega
      · simp [g, hRv, energyValidEdge]
    cases hown : G.owner v with
    | zero => exact ⟨σ v, hwin.1 v hown, hve_H (σ v) (by simp [H, stratGame, hown])⟩
    | one => exact fun e he => hve_H e (by simp [H, stratGame, hown, he])

private def lassoPlay (p c : List (Edge n)) (hcpos : 0 < c.length) (k : ℕ) : Edge n :=
  if hk : k < p.length then p[k] else c[(k - p.length) % c.length]'(Nat.mod_lt _ hcpos)

private theorem lassoPlay_vertex {G : MeanPayoffGame n} {u : Fin n} {p c : List (Edge n)}
    (hcpos : 0 < c.length) (hp : IsWalkFrom G u p) (hc : IsWalkFrom G (walkEnd u p) c)
    (hc_end : walkEnd (walkEnd u p) c = walkEnd u p) :
    ∀ k : ℕ, playVertex u (lassoPlay p c hcpos) k =
      if k < p.length then walkEnd u (p.take k)
      else walkEnd (walkEnd u p) (c.take ((k - p.length) % c.length))
  | 0 => by
    split_ifs with h0
    · rfl
    · simp [List.eq_nil_of_length_eq_zero (by omega : p.length = 0), playVertex, walkEnd]
  | k + 1 => by
    dsimp only [playVertex]
    by_cases hk : k < p.length
    · simp only [lassoPlay, hk, ↓reduceDIte, (isWalkFrom_getElem hp k hk).2]
      split_ifs with hk1
      · rfl
      · rw [show k + 1 = p.length by omega, List.take_length, Nat.sub_self, Nat.zero_mod,
          List.take_zero, walkEnd]
    · simp only [lassoPlay, hk, ↓reduceDIte, show ¬ k + 1 < p.length by omega, ↓reduceIte,
        (isWalkFrom_getElem hc _ (Nat.mod_lt _ hcpos)).2,
        show k + 1 - p.length = (k - p.length) + 1 by omega]
      rw [← Nat.mod_add_mod _ c.length 1]
      by_cases hwrap : (k - p.length) % c.length + 1 = c.length
      · rw [hwrap, List.take_length, hc_end, Nat.mod_self, List.take_zero, walkEnd]
      · have hm := Nat.mod_lt (k - p.length) hcpos
        rw [Nat.mod_eq_of_lt (by omega : (k - p.length) % c.length + 1 < c.length)]

private theorem playPrefixSum_add_eq_take (q : List (Edge n)) (f : ℕ → Edge n) (base : ℕ)
    (hf : ∀ (i : ℕ) (hi : i < q.length), f (base + i) = q[i]) :
    ∀ m ≤ q.length, playPrefixSum f (base + m) = playPrefixSum f base + walkWeight (q.take m)
  | 0, _ => by simp [walkWeight]
  | m + 1, hm => by
    rw [← Nat.add_assoc, playPrefixSum, playPrefixSum_add_eq_take q f base hf m (by omega),
      hf m (by omega), List.take_succ_eq_append_getElem (by omega), walkWeight_append]
    grind

private theorem lasso_play_valid {G : MeanPayoffGame n} {σ : Fin n → Edge n}
    (hσ : IsValidStrategy0 G σ) {u : Fin n} {p c : List (Edge n)} (hp : IsStratWalkFrom G σ u p)
    (hc : IsStratSimpleCycle G σ (walkEnd u p) c) :
    let hcpos : 0 < c.length := List.length_pos_of_ne_nil hc.2.1
    IsInfinitePlay G σ u (lassoPlay p c hcpos) ∧
      ∀ t : ℕ, playPrefixSum (lassoPlay p c hcpos) (p.length + t * c.length) =
        walkWeight p + (t : ℤ) * walkWeight c := by
  obtain ⟨hc_walk, hc_ne, hc_end, _⟩ := hc
  have hcpos : 0 < c.length := List.length_pos_of_ne_nil hc_ne
  have hp' := (isWalkFrom_stratGame_iff hσ u p).mpr hp
  have hc' := (isWalkFrom_stratGame_iff hσ (walkEnd u p) c).mpr hc_walk
  refine ⟨fun k => by
    rw [← mem_stratGame_edges_iff hσ, lassoPlay_vertex hcpos hp' hc' hc_end k]
    split_ifs with hk
    · simpa [lassoPlay, hk] using (isWalkFrom_getElem hp' k hk).1
    · simpa [lassoPlay, hk] using
        (isWalkFrom_getElem hc' ((k - p.length) % c.length) (Nat.mod_lt _ hcpos)).1, fun t => ?_⟩
  induction t with
  | zero =>
    simpa [playPrefixSum] using playPrefixSum_add_eq_take p (lassoPlay p c hcpos) 0
      (fun i hi => by simp [lassoPlay, hi]) p.length le_rfl
  | succ t ih =>
    rw [show p.length + (t + 1) * c.length = (p.length + t * c.length) + c.length by ring]
    have hseg := playPrefixSum_add_eq_take c (lassoPlay p c hcpos) (p.length + t * c.length)
      (fun i hi => by
        have hmod : (p.length + t * c.length + i - p.length) % c.length = i := by
          rw [show p.length + t * c.length + i - p.length = t * c.length + i by omega,
            Nat.mul_comm t c.length, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
        simp [lassoPlay, show ¬ p.length + t * c.length + i < p.length by omega, hmod])
      c.length le_rfl
    rw [hseg, ih, List.take_length]
    push_cast
    ring

end

/-- Positional Player-0 soundness and completeness for reachable simple cycles:
`leastProgressMeasure G u ≠ ⊤` iff Player 0 has a positional strategy `σ : Fin n → Edge n`
making every reachable simple cycle non-negative [BrimEtAl2011, Section 3]. -/
theorem leastProgressMeasure_ne_top_iff_player0WinsSimpleCycles {n : ℕ} (G : MeanPayoffGame n)
    (u : Fin n) :
    leastProgressMeasure G u ≠ ⊤ ↔
      ∃ σ : Fin n → Edge n, Player0WinsSimpleCycles G σ u :=
  ⟨fun hne => ⟨inducedStrategy0 G (leastProgressMeasure G),
      (leastProgressMeasure_isValid G).reachable_simpleCycle_nonneg hne⟩,
    fun ⟨_, hwin⟩ => (leastProgressMeasure_ne_top_iff_exists_progressMeasure G u).mpr
      (exists_progressMeasure_of_player0WinsSimpleCycles hwin)⟩

/-- Positional Player-0 soundness and completeness for bounded prefix drops:
`leastProgressMeasure G u ≠ ⊤` iff Player 0 has a positional strategy `σ : Fin n → Edge n`
avoiding prefix drops below `-G.cap` along every infinite play [BrimEtAl2011, Section 3]. -/
theorem leastProgressMeasure_ne_top_iff_player0WinsSafePrefix {n : ℕ} (G : MeanPayoffGame n)
    (u : Fin n) :
    leastProgressMeasure G u ≠ ⊤ ↔
      ∃ σ : Fin n → Edge n, Player0WinsSafePrefix G σ u := by
  refine ⟨fun hne => ⟨inducedStrategy0 G (leastProgressMeasure G),
      (leastProgressMeasure_isValid G).player0WinsSafePrefix hne⟩,
    fun ⟨σ, hσ⟩ => (leastProgressMeasure_ne_top_iff_player0WinsSimpleCycles G u).mpr
      ⟨σ, hσ.1, fun p c hp hc => by_contra fun hneg => ?_⟩⟩
  obtain ⟨hplay, hsum⟩ := lasso_play_valid hσ.1 hp hc
  let t : ℕ := (walkWeight p).natAbs + G.cap + 1
  have hsafe := hσ.2 _ hplay (p.length + t * c.length)
  have hval := hsum t
  have hwp : walkWeight p ≤ (walkWeight p).natAbs := Int.le_natAbs
  have ht : (t : ℤ) = (walkWeight p).natAbs + G.cap + 1 := by simp [t]
  nlinarith

private theorem list_map_sum_eq_sum_count {n : ℕ} (L : List (Fin n)) (f : Fin n → ℕ) :
    (L.map f).sum = ∑ u : Fin n, L.count u * f u := by
  induction L with
  | nil => simp
  | cons v tl ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.count_cons, beq_iff_eq, add_mul,
      Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, add_comm]

/-- Per-vertex combinatorial lift-count bound: vertex `u` is lifted at most
`energyRank G.cap (leastProgressMeasure G u)` times in `liftTrace G` (at most `G.cap` when
`leastProgressMeasure G u ≠ ⊤`, and at most `G.cap + 1` when lifted to `⊤`). -/
theorem liftTrace_count_le_rank {n : ℕ} (G : MeanPayoffGame n) (u : Fin n) :
    (liftTrace G).count u ≤ energyRank G.cap (leastProgressMeasure G u) := by
  simpa [liftTrace, leastProgressMeasure, runEnergyLifting, energyRank] using
    (runEnergyLifting_invariants G).2.2.1 u

/-- Exact membership characterization of `liftTrace`: a vertex `u` appears in `liftTrace G` if and
only if monotone lifting raises `leastProgressMeasure G u` strictly above `0`. -/
theorem mem_liftTrace_iff_leastProgressMeasure_ne_zero {n : ℕ} (G : MeanPayoffGame n)
    (u : Fin n) :
    u ∈ liftTrace G ↔ leastProgressMeasure G u ≠ ((0 : ℕ) : WithTop ℕ) := by
  refine ⟨fun hmem hzero => ?_, fun hne => (runEnergyLifting_invariants G).2.2.2.2 u hne⟩
  have hpos := List.count_pos_iff.mpr hmem
  have hle : (liftTrace G).count u ≤ 0 := by
    simpa [hzero, energyRank] using liftTrace_count_le_rank G u
  omega

/-- `liftTrace G` is empty if and only if the all-zero assignment is already a valid small energy
progress measure for `G`. -/
theorem liftTrace_eq_nil_iff {n : ℕ} (G : MeanPayoffGame n) :
    liftTrace G = [] ↔ IsValidProgressMeasure G (fun _ => ((0 : ℕ) : WithTop ℕ)) := by
  refine ⟨fun hnil => ?_, fun hvalid => List.eq_nil_iff_forall_not_mem.mpr fun u hmem =>
      (mem_liftTrace_iff_leastProgressMeasure_ne_zero G u).mp hmem
        (le_antisymm (leastProgressMeasure_le hvalid u) (zero_le_withTop _))⟩
  have hzero : leastProgressMeasure G = fun _ => ((0 : ℕ) : WithTop ℕ) :=
    funext fun u => by_contra fun hne =>
      List.not_mem_nil (hnil ▸ (mem_liftTrace_iff_leastProgressMeasure_ne_zero G u).mpr hne)
  exact hzero ▸ leastProgressMeasure_isValid G

/-- Per-vertex winning lift-count bound: if Player 0 has a positional strategy ensuring
non-negative reachable simple cycles from `u`, then `u` is lifted at most
`G.cap = (n - 1) * G.maxWeight` times in `liftTrace G`. -/
theorem liftTrace_count_le_cap_of_winning {n : ℕ} (G : MeanPayoffGame n) (u : Fin n)
    (hu : ∃ σ : Fin n → Edge n, Player0WinsSimpleCycles G σ u) :
    (liftTrace G).count u ≤ G.cap := by
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp
    ((leastProgressMeasure_ne_top_iff_player0WinsSimpleCycles G u).mpr hu)
  have hcap := (leastProgressMeasure_isValid G).1 u
  have hle := liftTrace_count_le_rank G u
  grind

private theorem liftTrace_weighted_sum_le {n : ℕ} (G : MeanPayoffGame n) (f : Fin n → ℕ)
    (B : ℕ) (hB : ∀ u : Fin n, (liftTrace G).count u ≤ B) :
    ((liftTrace G).map f).sum ≤ (∑ u : Fin n, f u) * B := by
  rw [list_map_sum_eq_sum_count, mul_comm, Finset.mul_sum]
  exact Finset.sum_le_sum fun u _ => Nat.mul_le_mul_right _ (hB u)

/-- Global combinatorial lift-count bound obtained by summing `liftTrace_count_le_rank` over
`Fin n` (matching the initial fuel `n * (G.cap + 1)` shown sufficient for validity in
`leastProgressMeasure_isValid`; see `liftTrace_count_le_rank` and
`liftTrace_length_le_of_all_winning` for per-vertex and winning-game bounds strictly below fuel). -/
theorem liftTrace_length_le {n : ℕ} (G : MeanPayoffGame n) :
    (liftTrace G).length ≤ n * ((n - 1) * G.maxWeight + 1) := by
  simpa [MeanPayoffGame.cap] using liftTrace_weighted_sum_le G (fun _ => 1) (G.cap + 1) fun u => by
    have := liftTrace_count_le_rank G u
    have := (leastProgressMeasure_isValid G).1 u
    grind

/-- Winning-game combinatorial lift-count bound: when Player 0 has a positional winning strategy
from every vertex, monotone lifting performs at most `n * ((n - 1) * W)` single-vertex lifts. -/
theorem liftTrace_length_le_of_all_winning {n : ℕ} (G : MeanPayoffGame n)
    (hwin : ∀ u : Fin n, ∃ σ : Fin n → Edge n, Player0WinsSimpleCycles G σ u) :
    (liftTrace G).length ≤ n * ((n - 1) * G.maxWeight) := by
  simpa [MeanPayoffGame.cap] using liftTrace_weighted_sum_le G (fun _ => 1) G.cap fun u =>
    liftTrace_count_le_cap_of_winning G u (hwin u)

/-- Combinatorial upper bound on the sum of outgoing degrees of lifted vertices
(`|E| * ((n - 1) * W + 1)`, equal to `|E|` at `W = 0`; not a machine running-time bound). -/
theorem liftedOutDegreeSum_le {n : ℕ} (G : MeanPayoffGame n) :
    liftedOutDegreeSum G ≤ G.totalEdges * ((n - 1) * G.maxWeight + 1) :=
  liftTrace_weighted_sum_le G (fun u => (G.edges u).length) (G.cap + 1) fun u =>
    (liftTrace_count_le_rank G u).trans ((leastProgressMeasure_isValid G).1 u).energyRank_le

/-- Winning-game combinatorial upper bound `|E| * ((n - 1) * W)` on the sum of outgoing degrees of
lifted vertices (not a machine running-time bound). -/
theorem liftedOutDegreeSum_le_of_all_winning {n : ℕ} (G : MeanPayoffGame n)
    (hwin : ∀ u : Fin n, ∃ σ : Fin n → Edge n, Player0WinsSimpleCycles G σ u) :
    liftedOutDegreeSum G ≤ G.totalEdges * ((n - 1) * G.maxWeight) :=
  liftTrace_weighted_sum_le G (fun u => (G.edges u).length) G.cap fun u =>
    liftTrace_count_le_cap_of_winning G u (hwin u)

/-! ### 1-player Karp cycle-mean exactness and Bellman–Ford potential duality -/

section
variable {n : ℕ}

private theorem exactWalkMin_le_walk (G : MeanPayoffGame n) :
    ∀ (k : ℕ) (u : Fin n) (p : List (Edge n)),
      IsWalkFrom G u p → p.length = k → exactWalkMin G k u ≤ walkWeight p
  | 0, _, [], _, _ => le_rfl
  | 0, _, _ :: _, _, hlen => by simp at hlen
  | _ + 1, _, [], _, hlen => by simp at hlen
  | k + 1, u, e :: rest, hp, hlen => by
    have hrest := exactWalkMin_le_walk G k e.target rest hp.2 (Nat.succ.inj hlen)
    have hstep : exactWalkMin G (k + 1) u ≤ e.weight + exactWalkMin G k e.target :=
      List.getD_argmin_le (f := fun e' => e'.weight + exactWalkMin G k e'.target) hp.1 _
    grind

private theorem exists_walk_eq_exactWalkMin (G : MeanPayoffGame n) :
    ∀ (k : ℕ) (u : Fin n), ∃ p, IsWalkFrom G u p ∧ p.length = k ∧ walkWeight p = exactWalkMin G k u
  | 0, _ => ⟨[], trivial, rfl, rfl⟩
  | k + 1, u => by
    rcases exists_edge_exactWalkStep G (exactWalkMin G k) u with ⟨e, he, hfe⟩
    rcases exists_walk_eq_exactWalkMin G k e.target with ⟨p, hp, hlen, hw⟩
    exact ⟨e :: p, ⟨he, hp⟩, congrArg Nat.succ hlen, (congrArg (e.weight + ·) hw).trans hfe.symm⟩

private theorem exists_simpleCycle_of_cycle (G : MeanPayoffGame n)
    u c (hc : IsWalkFrom G u c) (hne : c ≠ []) (hend : walkEnd u c = u) :
    ∃ v c', IsSimpleCycle G v c' := by
  by_cases hnd : (walkStarts u c).Nodup
  · exact ⟨u, c, hc, hne, hend, hnd⟩
  · rcases split_of_not_nodup_starts hnd with ⟨a, b, d, rfl, hb, hd, hbend⟩
    have _ : b.length < (a ++ b ++ d).length := by
      simpa [Nat.add_assoc] using
        Nat.lt_add_left a.length (Nat.lt_add_of_pos_right (List.length_pos_of_ne_nil hd))
    exact exists_simpleCycle_of_cycle G (walkEnd u a) b (by grind) hb hbend
termination_by c.length

private theorem exists_min_simpleCycle (G : MeanPayoffGame n) (hn : 0 < n) :
    ∃ u c, IsSimpleCycle G u c ∧ ∀ v c', IsSimpleCycle G v c' → cycleMean c ≤ cycleMean c' := by
  classical
  let B : ℤ := (n * G.maxWeight : ℕ)
  let U : Finset ℚ :=
    ((Finset.Icc (-B) B ×ˢ Finset.Icc 1 n).image fun x => (x.1 : ℚ) / (x.2 : ℚ)).filter
      fun q => ∃ u c, IsSimpleCycle G u c ∧ cycleMean c = q
  have hmem_U : ∀ u c, IsSimpleCycle G u c → cycleMean c ∈ U := fun u c hc => by
    have hle : c.length ≤ n := by simpa [walkStarts_length] using List.Nodup.length_le_card hc.2.2.2
    have habs := (walkWeight_natAbs_le G hc.1).trans (Nat.mul_le_mul_right G.maxWeight hle)
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(walkWeight c, c.length),
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        Finset.mem_Icc.mpr ⟨List.length_pos_of_ne_nil hc.2.1, hle⟩⟩, rfl⟩, u, c, hc, rfl⟩
  have hmin_ne : U.Nonempty := by
    obtain ⟨p, hp, hlen, _⟩ := exists_walk_eq_exactWalkMin G n ⟨0, hn⟩
    obtain ⟨a, b, d, rfl, hb, hbend⟩ := split_of_not_nodup_vertices (u := ⟨0, hn⟩) (p := p)
      fun h => absurd (simple_walk_length_lt h) (by omega)
    obtain ⟨u, c, hc⟩ := exists_simpleCycle_of_cycle G _ b (by grind) hb hbend
    exact ⟨cycleMean c, hmem_U u c hc⟩
  obtain ⟨u, c, hc, hcm⟩ := (Finset.mem_filter.mp (Finset.min'_mem U hmin_ne)).2
  exact ⟨u, c, hc, fun v c' hc' => hcm.symm ▸ Finset.min'_le U (cycleMean c') (hmem_U v c' hc')⟩

private theorem exists_short_exactWalkMin_le_walk (G : MeanPayoffGame n) {μ : ℚ}
    (hμ : ∀ u c, IsSimpleCycle G u c → μ ≤ cycleMean c)
    (u : Fin n) (p : List (Edge n)) (hp : IsWalkFrom G u p) :
    ∃ k : Fin n, k.val ≤ p.length ∧
      (exactWalkMin G k.val u : ℚ) + μ * ((p.length - k.val : ℕ) : ℚ) ≤ (walkWeight p : ℚ) := by
  obtain ⟨q, hq, hqnd, _, hqle, hqw⟩ := exists_simple_walk_rat_le (μ := μ)
    (fun _ c _ hc => (le_div_iff₀ (Nat.cast_pos.mpr (List.length_pos_of_ne_nil hc.2.1))).mp
      (hμ _ c hc)) p hp
  have hqmin := exactWalkMin_le_walk G q.length u q hq rfl
  exact ⟨⟨q.length, simple_walk_length_lt hqnd⟩, hqle, by cast_linarith⟩

private theorem le_karpMinCycleMean_of_simpleCycles (G : MeanPayoffGame n) (hn : 0 < n)
    {μ : ℚ} (hμ : ∀ u c, IsSimpleCycle G u c → μ ≤ cycleMean c) : μ ≤ karpMinCycleMean G hn := by
  dsimp only [karpMinCycleMean]
  generalize ((List.finRange n).argmin (karpVertexRatio G hn)).getD ⟨0, hn⟩ = u
  obtain ⟨p, hp, hlen, hwp⟩ := exists_walk_eq_exactWalkMin G n u
  obtain ⟨k, _, hqw⟩ := exists_short_exactWalkMin_le_walk G hμ u p hp
  refine le_trans ((le_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < n - k.val))).mpr ?_)
    (List.mem_le_foldl_max (List.mem_map_of_mem (List.mem_finRange k)))
  rw [hlen] at hqw
  rw [← hwp]
  cast_linarith

private def karpPotential (G : MeanPayoffGame n) (hn : 0 < n) (μ : ℚ) (u : Fin n) : ℚ :=
  let term : Fin n → ℚ := fun k => (exactWalkMin G k.val u : ℚ) - μ * (k.val : ℚ)
  term (((List.finRange n).argmin term).getD ⟨0, hn⟩)

private theorem karpPotential_le_walk (G : MeanPayoffGame n) (hn : 0 < n) {μ : ℚ}
    (hμ : ∀ v c', IsSimpleCycle G v c' → μ ≤ cycleMean c')
    (u : Fin n) (p : List (Edge n)) (hp : IsWalkFrom G u p) :
    karpPotential G hn μ u ≤ (walkWeight p : ℚ) - μ * (p.length : ℚ) := by
  obtain ⟨k, hkle, hqw⟩ := exists_short_exactWalkMin_le_walk G hμ u p hp
  have hFk : karpPotential G hn μ u ≤ (exactWalkMin G k.val u : ℚ) - μ * (k.val : ℚ) :=
    List.getD_argmin_le (f := fun j : Fin n => (exactWalkMin G j.val u : ℚ) - μ * (j.val : ℚ))
      (List.mem_finRange k) ⟨0, hn⟩
  rw [Nat.cast_sub hkle] at hqw
  linarith

private theorem exists_walk_eq_karpPotential (G : MeanPayoffGame n) (hn : 0 < n) (μ : ℚ)
    (u : Fin n) :
    ∃ p, IsWalkFrom G u p ∧ p.length < n ∧
      karpPotential G hn μ u = (walkWeight p : ℚ) - μ * (p.length : ℚ) := by
  obtain ⟨p, hp, hlen, hwp⟩ := exists_walk_eq_exactWalkMin G
    (((List.finRange n).argmin fun j : Fin n =>
      (exactWalkMin G j.val u : ℚ) - μ * (j.val : ℚ)).getD ⟨0, hn⟩).val u
  exact ⟨p, hp, hlen ▸ Fin.isLt _, hlen ▸ hwp ▸ rfl⟩

private theorem karpPotential_walk_diff (G : MeanPayoffGame n) (hn : 0 < n) {μ : ℚ}
    (hμ : ∀ v c', IsSimpleCycle G v c' → μ ≤ cycleMean c')
    (v : Fin n) (q : List (Edge n)) (hq : IsWalkFrom G v q) :
    karpPotential G hn μ v ≤
      (walkWeight q : ℚ) - μ * (q.length : ℚ) + karpPotential G hn μ (walkEnd v q) := by
  obtain ⟨p, hp, _, hFp⟩ := exists_walk_eq_karpPotential G hn μ (walkEnd v q)
  have h := karpPotential_le_walk G hn hμ v (q ++ p) (by grind)
  simp only [walkWeight_append, Int.cast_add, List.length_append, Nat.cast_add] at h
  linarith

private theorem karpPotential_tight_on_min_cycle (G : MeanPayoffGame n) (hn : 0 < n)
    {u₀ : Fin n} {c₀ : List (Edge n)} (hc₀ : IsSimpleCycle G u₀ c₀)
    (hmin : ∀ v c', IsSimpleCycle G v c' → cycleMean c₀ ≤ cycleMean c')
    (i : ℕ) (hi : i < c₀.length) :
    karpPotential G hn (cycleMean c₀) (walkEnd u₀ (c₀.take i)) =
      ((c₀[i]).weight : ℚ) - cycleMean c₀ +
        karpPotential G hn (cycleMean c₀) (walkEnd u₀ (c₀.take (i + 1))) := by
  have hsplit : c₀ = c₀.take i ++ [c₀[i]] ++ c₀.drop (i + 1) := by
    rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hi,
      List.take_append_drop]
  have hstep := isWalkFrom_getElem hc₀.1 i hi
  have hparts : IsWalkFrom G u₀ (c₀.take i ++ [c₀[i]] ++ c₀.drop (i + 1)) := hsplit ▸ hc₀.1
  have hend' : walkEnd u₀ (c₀.take i ++ [c₀[i]] ++ c₀.drop (i + 1)) = u₀ := hsplit ▸ hc₀.2.2.1
  simp only [isWalkFrom_append, walkEnd_append, walkEnd, hstep.2] at hparts hend'
  have h1 := karpPotential_walk_diff G hn hmin (walkEnd u₀ (c₀.take i)) [c₀[i]] ⟨hstep.1, trivial⟩
  have hle_arc := karpPotential_walk_diff G hn hmin (walkEnd u₀ (c₀.take (i + 1)))
    (c₀.drop (i + 1) ++ c₀.take i)
    ((isWalkFrom_append G _ _ _).mpr ⟨hparts.2, hend'.symm ▸ hparts.1.1⟩)
  rw [walkEnd_append, hend'] at hle_arc
  have hwsum : walkWeight c₀ = c₀[i].weight + walkWeight (c₀.drop (i + 1) ++ c₀.take i) := by
    have hw := congrArg walkWeight hsplit
    simp only [walkWeight_append, walkWeight, add_zero] at hw ⊢
    omega
  have hlen : c₀.length = 1 + (c₀.drop (i + 1) ++ c₀.take i).length := by
    simp only [List.length_append, List.length_drop, List.length_take]
    omega
  have hμlen : (walkWeight c₀ : ℚ) = cycleMean c₀ * (c₀.length : ℚ) :=
    (div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (List.length_pos_of_ne_nil hc₀.2.1).ne')).symm
  simp only [walkWeight, add_zero, List.length_singleton, Nat.cast_one, mul_one, walkEnd,
    hstep.2] at h1
  rw [hlen, Nat.cast_add, Nat.cast_one, mul_add, mul_one] at hμlen
  cast_linarith [hwsum]

private theorem karpPotential_back_walk (G : MeanPayoffGame n) (hn : 0 < n)
    {u₀ : Fin n} {c₀ : List (Edge n)} (hc₀ : IsSimpleCycle G u₀ c₀)
    (hmin : ∀ v c', IsSimpleCycle G v c' → cycleMean c₀ ≤ cycleMean c') :
    ∀ m : ℕ, ∃ (j : ℕ) (_ : j < c₀.length) (q : List (Edge n)),
      IsWalkFrom G (walkEnd u₀ (c₀.take j)) q ∧ q.length = m ∧
      walkEnd (walkEnd u₀ (c₀.take j)) q = u₀ ∧
      karpPotential G hn (cycleMean c₀) (walkEnd u₀ (c₀.take j)) =
        (walkWeight q : ℚ) - cycleMean c₀ * (m : ℚ) + karpPotential G hn (cycleMean c₀) u₀
  | 0 =>
    ⟨0, List.length_pos_of_ne_nil hc₀.2.1, [], trivial, rfl, rfl, by simp [walkWeight, walkEnd]⟩
  | m + 1 => by
    obtain ⟨j, hj, q, hq, hqlen, hqend, hqF⟩ := karpPotential_back_walk G hn hc₀ hmin m
    let j' := if j = 0 then c₀.length - 1 else j - 1
    have hj' : j' < c₀.length := by grind
    have hstep := isWalkFrom_getElem hc₀.1 j' hj'
    have hnext : walkEnd u₀ (c₀.take (j' + 1)) = walkEnd u₀ (c₀.take j) := by
      cases j with
      | zero => simpa [j', show c₀.length - 1 + 1 = c₀.length by omega, walkEnd] using hc₀.2.2.1
      | succ j => simp [j']
    have ht := hnext ▸ karpPotential_tight_on_min_cycle G hn hc₀ hmin j' hj'
    refine ⟨j', hj', c₀[j'] :: q, ⟨hstep.1, by rwa [hstep.2, hnext]⟩, by simp [hqlen],
      by simpa [walkEnd, hstep.2, hnext] using hqend, ?_⟩
    simp only [walkWeight, Int.cast_add, Nat.cast_add, Nat.cast_one]
    linarith

private theorem karpMinCycleMean_le_of_min_simpleCycle (G : MeanPayoffGame n) (hn : 0 < n)
    {u₀ : Fin n} {c₀ : List (Edge n)} (hc₀ : IsSimpleCycle G u₀ c₀)
    (hmin : ∀ v c', IsSimpleCycle G v c' → cycleMean c₀ ≤ cycleMean c') :
    karpMinCycleMean G hn ≤ cycleMean c₀ := by
  let μ := cycleMean c₀
  obtain ⟨p₀, hp₀, hp₀lt, hFp₀⟩ := exists_walk_eq_karpPotential G hn μ u₀
  obtain ⟨j, _, q, hq, hqlen, hqend, hqF⟩ := karpPotential_back_walk G hn hc₀ hmin (n - p₀.length)
  let uq := walkEnd u₀ (c₀.take j)
  have hmin_n := exactWalkMin_le_walk G n uq (q ++ p₀)
    ((isWalkFrom_append G uq q p₀).mpr ⟨hq, hqend.symm ▸ hp₀⟩)
    (by simp [hqlen, Nat.sub_add_cancel (le_of_lt hp₀lt)])
  have hFuq : (exactWalkMin G n uq : ℚ) - μ * (n : ℚ) ≤ karpPotential G hn μ uq := by
    rw [Nat.cast_sub (le_of_lt hp₀lt)] at hqF
    cast_linarith [hmin_n, walkWeight_append q p₀]
  have hratio : ∀ k : Fin n,
      ((exactWalkMin G n uq - exactWalkMin G k.val uq : ℤ) : ℚ) / ((n - k.val : ℕ) : ℚ) ≤ μ := by
    intro k
    rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < n - k.val)), Nat.cast_sub (le_of_lt k.isLt)]
    obtain ⟨pk, hpk, hpklen, hpkw⟩ := exists_walk_eq_exactWalkMin G k.val uq
    have hFk := hpklen ▸ hpkw ▸ karpPotential_le_walk G hn hmin uq pk hpk
    cast_linarith
  refine (List.getD_argmin_le (f := karpVertexRatio G hn) (List.mem_finRange uq) ⟨0, hn⟩).trans ?_
  exact List.foldl_max_le (hratio ⟨0, hn⟩) fun y hy => by
    rcases List.mem_map.mp hy with ⟨k, _, rfl⟩
    exact hratio k

end

/-- Karp lower bound: `karpMinCycleMean G hn` lies below every simple cycle mean in `G`
(sink-free reversed-walk variant of [Karp1978]). -/
theorem karpMinCycleMean_le_cycleMean {n : ℕ} (G : MeanPayoffGame n) (hn : 0 < n)
    (u : Fin n) (c : List (Edge n)) (hc : IsSimpleCycle G u c) :
    karpMinCycleMean G hn ≤ cycleMean c := by
  rcases exists_min_simpleCycle G hn with ⟨u₀, c₀, hc₀, hmin⟩
  exact le_trans (karpMinCycleMean_le_of_min_simpleCycle G hn hc₀ hmin) (hmin u c hc)

/-- Karp exactness: `karpMinCycleMean G hn` is attained by an actual simple cycle in `G`
(sink-free reversed-walk variant of [Karp1978]). -/
theorem exists_simpleCycle_cycleMean_eq_karpMinCycleMean {n : ℕ} (G : MeanPayoffGame n)
    (hn : 0 < n) :
    ∃ (u : Fin n) (c : List (Edge n)), IsSimpleCycle G u c ∧
      cycleMean c = karpMinCycleMean G hn := by
  rcases exists_min_simpleCycle G hn with ⟨u₀, c₀, hc₀, hmin⟩
  exact ⟨u₀, c₀, hc₀, le_antisymm (le_karpMinCycleMean_of_simpleCycles G hn hmin)
    (karpMinCycleMean_le_of_min_simpleCycle G hn hc₀ hmin)⟩

private theorem walkWeight_ge_sub_of_potential {n : ℕ} {G : MeanPayoffGame n} {φ : Fin n → ℤ}
    (hφ : IsValidPotential G φ) : ∀ {u : Fin n} {p : List (Edge n)}, IsWalkFrom G u p →
    φ (walkEnd u p) ≤ φ u + walkWeight p
  | _, [], _ => by simp [walkWeight, walkEnd]
  | u, e :: rest, hp => by
    have h1 := hφ u e hp.1
    have h2 := walkWeight_ge_sub_of_potential hφ hp.2
    grind

private theorem walkWeight_nonneg_of_cycleMean_nonneg {n : ℕ} {c : List (Edge n)}
    (hne : c ≠ []) (hcm : 0 ≤ cycleMean c) : 0 ≤ walkWeight c := by
  have hq := (le_div_iff₀ (Nat.cast_pos.mpr (List.length_pos_of_ne_nil hne))).mp hcm
  exact_mod_cast (by linarith : (0 : ℚ) ≤ (walkWeight c : ℚ))

/-- If every simple cycle in `G` has non-negative weight, the `(n - 1)`-round Bellman–Ford witness
`bellmanFordPotential G` is a valid integer potential [Bellman1958] [CLRS2009, Section 24.4]. -/
theorem bellmanFordPotential_valid_of_nonneg_simpleCycles {n : ℕ} (G : MeanPayoffGame n)
    (hcyc : ∀ (u : Fin n) (c : List (Edge n)), IsSimpleCycle G u c → 0 ≤ walkWeight c) :
    IsValidPotential G (bellmanFordPotential G) := fun u e he => by
  have := bfIter_edge_le_of_nonneg_cycles G he (fun _ c _ hc => hcyc _ c hc)
  dsimp only [bellmanFordPotential]
  omega

private theorem karpMinCycleMean_nonneg_of_potential {n : ℕ} {G : MeanPayoffGame n} (hn : 0 < n)
    {φ : Fin n → ℤ} (hφ : IsValidPotential G φ) : 0 ≤ karpMinCycleMean G hn := by
  obtain ⟨u, c, ⟨hc_walk, _, hc_end, _⟩, hcm⟩ :=
    exists_simpleCycle_cycleMean_eq_karpMinCycleMean G hn
  have hpot := hc_end ▸ walkWeight_ge_sub_of_potential hφ hc_walk
  rw [← hcm]
  exact div_nonneg (by exact_mod_cast (by omega : 0 ≤ walkWeight c)) (Nat.cast_nonneg _)

/-- Computable `(n - 1)`-round Bellman–Ford 1-player potential duality: `0 ≤ karpMinCycleMean G hn`
iff `bellmanFordPotential G` is a valid integer potential [CLRS2009, Section 24.4]. -/
theorem karpMinCycleMean_nonneg_iff_bellmanFordPotential {n : ℕ} (G : MeanPayoffGame n)
    (hn : 0 < n) :
    0 ≤ karpMinCycleMean G hn ↔ IsValidPotential G (bellmanFordPotential G) :=
  ⟨fun hnonneg => bellmanFordPotential_valid_of_nonneg_simpleCycles G fun u c hc =>
      walkWeight_nonneg_of_cycleMean_nonneg hc.2.1
        (le_trans hnonneg (karpMinCycleMean_le_cycleMean G hn u c hc)),
    karpMinCycleMean_nonneg_of_potential hn⟩

/-- 1-player potential duality: `0 ≤ karpMinCycleMean G hn` iff an integer potential
`φ u + w(u, v) ≥ φ v` exists [Karp1978] [CLRS2009, Section 24.4]. -/
theorem karpMinCycleMean_nonneg_iff_exists_potential {n : ℕ} (G : MeanPayoffGame n)
    (hn : 0 < n) :
    0 ≤ karpMinCycleMean G hn ↔ ∃ φ : Fin n → ℤ, IsValidPotential G φ :=
  ⟨fun h => ⟨_, (karpMinCycleMean_nonneg_iff_bellmanFordPotential G hn).mp h⟩,
    fun ⟨_, hφ⟩ => karpMinCycleMean_nonneg_of_potential hn hφ⟩

/-! ### Rational threshold-game scaling reduction -/

section
variable {n : ℕ}

private theorem scaleEdge_inj {p : ℤ} {q : ℕ} (hq : 0 < q) :
    Function.Injective (scaleEdge (n := n) p q) := by
  rintro ⟨t₁, w₁⟩ ⟨t₂, w₂⟩ h
  simp only [scaleEdge, Edge.mk.injEq] at h
  exact congrArg₂ Edge.mk h.1 (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hq.ne') (by omega))

private theorem walkEnd_map_scaleEdge (p : ℤ) (q : ℕ) :
    ∀ (u : Fin n) (c : List (Edge n)), walkEnd u (c.map (scaleEdge p q)) = walkEnd u c
  | _, [] => rfl
  | _, e :: rest => walkEnd_map_scaleEdge p q e.target rest

private theorem walkStarts_map_scaleEdge (p : ℤ) (q : ℕ) :
    ∀ (u : Fin n) (c : List (Edge n)), walkStarts u (c.map (scaleEdge p q)) = walkStarts u c
  | _, [] => rfl
  | u, e :: rest => congrArg (u :: ·) (walkStarts_map_scaleEdge p q e.target rest)

private theorem walkWeight_map_scaleEdge (p : ℤ) (q : ℕ) :
    ∀ c : List (Edge n),
      walkWeight (c.map (scaleEdge p q)) = (q : ℤ) * walkWeight c - (c.length : ℤ) * p
  | [] => by simp [walkWeight]
  | e :: rest => by
    simp only [List.map_cons, walkWeight, scaleEdge, walkWeight_map_scaleEdge p q rest,
      List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

private theorem threshold_cycle_nonneg_iff {p : ℤ} {q : ℕ} (hq : 0 < q)
    {c : List (Edge n)} (hne : c ≠ []) :
    (p : ℚ) / (q : ℚ) ≤ cycleMean c ↔ 0 ≤ walkWeight (c.map (scaleEdge p q)) := by
  rw [walkWeight_map_scaleEdge, cycleMean,
    div_le_div_iff₀ (Nat.cast_pos.mpr hq) (Nat.cast_pos.mpr (List.length_pos_of_ne_nil hne)),
    sub_nonneg, ← Int.cast_le (R := ℚ)]
  push_cast
  rw [mul_comm (p : ℚ), mul_comm (walkWeight c : ℚ)]

private theorem isWalkFrom_threshold_iff (G : MeanPayoffGame n) {p : ℤ} {q : ℕ} (hq : 0 < q) :
    ∀ u c, IsWalkFrom (thresholdGame G p q) u (c.map (scaleEdge p q)) ↔ IsWalkFrom G u c
  | _, [] => Iff.rfl
  | u, e :: rest => by
    change (scaleEdge p q e ∈ (G.edges u).map (scaleEdge p q) ∧ _) ↔ _
    rw [List.mem_map_of_injective (scaleEdge_inj hq)]
    exact and_congr_right fun _ => isWalkFrom_threshold_iff G hq e.target rest

private theorem exists_preimage_walk_threshold (G : MeanPayoffGame n) (p : ℤ) (q : ℕ) :
    ∀ u c', IsWalkFrom (thresholdGame G p q) u c' →
      ∃ c, c' = c.map (scaleEdge p q) ∧ IsWalkFrom G u c
  | _, [], _ => ⟨[], rfl, trivial⟩
  | u, _ :: rest', hc' => by
    rcases List.mem_map.mp hc'.1 with ⟨e, he, rfl⟩
    rcases exists_preimage_walk_threshold G p q e.target rest' hc'.2 with ⟨rest, rfl, hrest⟩
    exact ⟨e :: rest, rfl, he, hrest⟩

private theorem isSimpleCycle_threshold_iff (G : MeanPayoffGame n) (p : ℤ) {q : ℕ} (hq : 0 < q)
    (u : Fin n) (c : List (Edge n)) :
    IsSimpleCycle (thresholdGame G p q) u (c.map (scaleEdge p q)) ↔ IsSimpleCycle G u c := by
  simp only [IsSimpleCycle, isWalkFrom_threshold_iff G hq, ne_eq, List.map_eq_nil_iff,
    walkEnd_map_scaleEdge, walkStarts_map_scaleEdge]

private theorem isStratWalkFrom_threshold_iff_stratGame {G : MeanPayoffGame n} {p : ℤ} {q : ℕ}
    {σ : Fin n → Edge n} (hσ : IsValidStrategy0 G σ) :
    ∀ u c, IsStratWalkFrom (thresholdGame G p q) (fun v => scaleEdge p q (σ v)) u c ↔
      IsWalkFrom (thresholdGame (stratGame G σ hσ) p q) u c
  | _, [] => Iff.rfl
  | u, e :: rest => by
    have hedges : IsAllowedEdge (thresholdGame G p q) (fun v => scaleEdge p q (σ v)) u e ↔
        e ∈ (thresholdGame (stratGame G σ hσ) p q).edges u := by
      rw [← mem_stratGame_edges_iff (G := thresholdGame G p q) (σ := fun v => scaleEdge p q (σ v))
        (fun v hv => List.mem_map_of_mem (f := scaleEdge p q) (hσ v hv))]
      dsimp only [stratGame, thresholdGame]
      split_ifs <;> rfl
    exact and_congr hedges (isStratWalkFrom_threshold_iff_stratGame hσ e.target rest)

private theorem exists_preimage_strategy_threshold (G : MeanPayoffGame n) {p : ℤ} {q : ℕ}
    {σ' : Fin n → Edge n} (hσ'v : IsValidStrategy0 (thresholdGame G p q) σ') :
    ∃ σ, IsValidStrategy0 G σ ∧ ∀ w qwalk,
      IsStratWalkFrom (thresholdGame G p q) (fun v => scaleEdge p q (σ v)) w qwalk →
      IsStratWalkFrom (thresholdGame G p q) σ' w qwalk := by
  classical
  let hex (v : Fin n) : ∃ e : Edge n,
      G.owner v = Player.zero → e ∈ G.edges v ∧ scaleEdge p q e = σ' v :=
    if h0 : G.owner v = Player.zero then
      let ⟨e, he, hse⟩ := List.mem_map.mp (hσ'v v h0)
      ⟨e, fun _ => ⟨he, hse⟩⟩
    else ⟨⟨v, 0⟩, fun h => absurd h h0⟩
  refine ⟨fun v => (hex v).choose, fun v hv => ((hex v).choose_spec hv).1, fun w qwalk => ?_⟩
  induction qwalk generalizing w with
  | nil => exact id
  | cons e rest ih => exact fun hq =>
      ⟨⟨hq.1.1, fun h0 => (hq.1.2 h0).trans ((hex w).choose_spec h0).2⟩, ih e.target hq.2⟩

end

/-- Positional Player-0 threshold reduction: Player 0 has a positional strategy `σ : Fin n → Edge n`
guaranteeing reachable simple-cycle mean `≥ p / q` (`0 < q`) from `u` iff
`leastProgressMeasure (thresholdGame G p q) u ≠ ⊤` [ZwickPaterson1996] [BrimEtAl2011]. -/
theorem player0WinsThreshold_iff_leastProgressMeasure_ne_top {n : ℕ} (G : MeanPayoffGame n)
    (p : ℤ) (q : ℕ) (hq : 0 < q) (u : Fin n) :
    (∃ σ : Fin n → Edge n, Player0WinsThreshold G p q σ u) ↔
      leastProgressMeasure (thresholdGame G p q) u ≠ ⊤ := by
  rw [leastProgressMeasure_ne_top_iff_player0WinsSimpleCycles]
  constructor
  · rintro ⟨σ, _, hσv, hσw⟩
    let H := stratGame G σ hσv
    refine ⟨fun v => scaleEdge p q (σ v), fun v hv => List.mem_map_of_mem (hσv v hv),
      fun pwalk' c' hp' hc' => ?_⟩
    obtain ⟨pwalk, rfl, hp⟩ := exists_preimage_walk_threshold H p q u pwalk'
      ((isStratWalkFrom_threshold_iff_stratGame hσv u pwalk').mp hp')
    rw [walkEnd_map_scaleEdge] at hc'
    have hc1 := (isStratWalkFrom_threshold_iff_stratGame hσv _ c').mp hc'.1
    obtain ⟨c, rfl, _⟩ := exists_preimage_walk_threshold H p q _ c' hc1
    have hsc := (isSimpleCycle_threshold_iff H p hq _ c).mp ⟨hc1, hc'.2⟩
    exact (threshold_cycle_nonneg_iff hq hsc.2.1).mp (hσw pwalk c
      ((isWalkFrom_stratGame_iff hσv u pwalk).mp hp)
      ((isStratSimpleCycle_stratGame_iff hσv _ c).mp hsc))
  · rintro ⟨σ', hσ'v, hσ'w⟩
    obtain ⟨σ, hσv, hstrat_eq⟩ := exists_preimage_strategy_threshold G hσ'v
    let H := stratGame G σ hσv
    refine ⟨σ, hq, hσv, fun pwalk c hp hc => ?_⟩
    have hp' := hstrat_eq u _ ((isStratWalkFrom_threshold_iff_stratGame hσv u _).mpr
      ((isWalkFrom_threshold_iff H hq u pwalk).mpr ((isWalkFrom_stratGame_iff hσv u pwalk).mpr hp)))
    have hsc' := (isSimpleCycle_threshold_iff H p hq _ c).mpr
      ((isStratSimpleCycle_stratGame_iff hσv _ c).mpr hc)
    refine (threshold_cycle_nonneg_iff hq hc.2.1).mpr (hσ'w _ (c.map (scaleEdge p q)) hp' ?_)
    rw [walkEnd_map_scaleEdge]
    exact ⟨hstrat_eq _ _ ((isStratWalkFrom_threshold_iff_stratGame hσv _ _).mpr hsc'.1), hsc'.2⟩

/-- 1-player rational threshold potential duality via edge scaling `q * w - p` (`0 < q`). -/
theorem threshold_le_karpMinCycleMean_iff_exists_potential {n : ℕ} (G : MeanPayoffGame n)
    (hn : 0 < n) (p : ℤ) (q : ℕ) (hq : 0 < q) :
    (p : ℚ) / (q : ℚ) ≤ karpMinCycleMean G hn ↔
      ∃ φ : Fin n → ℤ, IsValidPotential (thresholdGame G p q) φ := by
  rw [← karpMinCycleMean_nonneg_iff_exists_potential (thresholdGame G p q) hn]
  constructor
  · intro hle
    obtain ⟨u, c', hc', hcm'⟩ :=
      exists_simpleCycle_cycleMean_eq_karpMinCycleMean (thresholdGame G p q) hn
    obtain ⟨c, rfl, _⟩ := exists_preimage_walk_threshold G p q u c' hc'.1
    have hc := (isSimpleCycle_threshold_iff G p hq u c).mp hc'
    rw [← hcm']
    exact div_nonneg (Int.cast_nonneg ((threshold_cycle_nonneg_iff hq hc.2.1).mp
      (le_trans hle (karpMinCycleMean_le_cycleMean G hn u c hc)))) (Nat.cast_nonneg _)
  · intro hnonneg
    obtain ⟨u, c, hc, hcm⟩ := exists_simpleCycle_cycleMean_eq_karpMinCycleMean G hn
    have hc' := (isSimpleCycle_threshold_iff G p hq u c).mpr hc
    rw [← hcm]
    exact (threshold_cycle_nonneg_iff hq hc.2.1).mpr (walkWeight_nonneg_of_cycleMean_nonneg
      hc'.2.1 (le_trans hnonneg (karpMinCycleMean_le_cycleMean _ hn u _ hc')))

/-- Computable `(n - 1)`-round Bellman–Ford witness for 1-player rational threshold
`p / q ≤ karpMinCycleMean G hn` (`0 < q`). -/
theorem threshold_le_karpMinCycleMean_iff_bellmanFordPotential {n : ℕ} (G : MeanPayoffGame n)
    (hn : 0 < n) (p : ℤ) (q : ℕ) (hq : 0 < q) :
    (p : ℚ) / (q : ℚ) ≤ karpMinCycleMean G hn ↔
      IsValidPotential (thresholdGame G p q) (bellmanFordPotential (thresholdGame G p q)) := by
  rw [threshold_le_karpMinCycleMean_iff_exists_potential G hn p q hq,
    ← karpMinCycleMean_nonneg_iff_exists_potential (thresholdGame G p q) hn,
    karpMinCycleMean_nonneg_iff_bellmanFordPotential (thresholdGame G p q) hn]

/-! ### Materialized compiler implementations -/

section FastImpl

private def liftLoopVec {n : ℕ} (G : MeanPayoffGame n) :
    ℕ → Vector (WithTop ℕ) n → Array (Fin n) → Vector (WithTop ℕ) n × List (Fin n)
  | 0, g, acc => (g, acc.toList)
  | fuel + 1, g, acc =>
    match findInconsistent G g.get with
    | none => (g, acc.toList)
    | some u =>
      let gu' := max (g.get u) (liftTarget G g.get u)
      liftLoopVec G fuel (g.set u.val gu' u.isLt) (acc.push u)

private theorem get_set_eq_liftVertex {n : ℕ} (G : MeanPayoffGame n)
    (g : Vector (WithTop ℕ) n) (u : Fin n) :
    (g.set u.val (max (g.get u) (liftTarget G g.get u)) u.isLt).get =
      liftVertex G g.get u := by
  funext v
  simp only [Vector.get_eq_getElem, liftVertex]
  by_cases hvu : v = u
  · subst hvu
    simp only [↓reduceIte, Vector.getElem_set_self]
  · have hne : u.val ≠ v.val := fun h => hvu (Fin.ext h.symm)
    simp only [hvu, ↓reduceIte, Vector.getElem_set_ne u.isLt v.isLt hne]

private theorem liftLoopVec_spec {n : ℕ} (G : MeanPayoffGame n) :
    ∀ (fuel : ℕ) (g : Vector (WithTop ℕ) n) (acc : Array (Fin n)),
      (liftLoopVec G fuel g acc).1.get = (liftLoop G fuel g.get).measure ∧
        (liftLoopVec G fuel g acc).2 = acc.toList ++ (liftLoop G fuel g.get).trace
  | 0, _, _ => ⟨rfl, by simp only [liftLoopVec, liftLoop, List.append_nil]⟩
  | fuel + 1, g, acc => by
    simp only [liftLoopVec, liftLoop]
    cases hfind : findInconsistent G g.get with
    | none => exact ⟨rfl, by simp only [List.append_nil]⟩
    | some u =>
      obtain ⟨h1, h2⟩ := liftLoopVec_spec G fuel
        (g.set u.val (max (g.get u) (liftTarget G g.get u)) u.isLt) (acc.push u)
      rw [get_set_eq_liftVertex] at h1 h2
      rw [Array.toList_push, List.append_assoc, List.singleton_append] at h2
      exact ⟨h1, h2⟩

/-- Materialized energy-lifting vector and single-vertex lift trace for `G`. -/
def runEnergyLiftingVec {n : ℕ} (G : MeanPayoffGame n) :
    Vector (WithTop ℕ) n × List (Fin n) :=
  liftLoopVec G (n * (G.cap + 1)) (Vector.replicate n ((0 : ℕ) : WithTop ℕ)) #[]

private theorem runEnergyLiftingVec_spec {n : ℕ} (G : MeanPayoffGame n) :
    (runEnergyLiftingVec G).1.get = leastProgressMeasure G ∧
      (runEnergyLiftingVec G).2 = liftTrace G := by
  have hzero : (Vector.replicate n ((0 : ℕ) : WithTop ℕ)).get =
      fun _ : Fin n => ((0 : ℕ) : WithTop ℕ) := by
    funext u
    exact Vector.getElem_replicate u.isLt
  obtain ⟨h1, h2⟩ := liftLoopVec_spec G (n * (G.cap + 1))
    (Vector.replicate n ((0 : ℕ) : WithTop ℕ)) #[]
  rw [hzero] at h1 h2
  exact ⟨h1, h2⟩

/-- Compiler implementation of `leastProgressMeasure` that binds the materialized
`runEnergyLiftingVec` state before projecting vertex coordinates. -/
@[expose, macro_inline] def leastProgressMeasureImpl {n : ℕ} (G : MeanPayoffGame n) :
    Fin n → WithTop ℕ :=
  have st : Vector (WithTop ℕ) n := (runEnergyLiftingVec G).1
  fun u => st[u.val]

/-- Proved compiler replacement of `leastProgressMeasure` by `leastProgressMeasureImpl`. -/
@[csimp] theorem leastProgressMeasure_eq_leastProgressMeasureImpl :
    @leastProgressMeasure = @leastProgressMeasureImpl := by
  funext n G u
  exact (congrFun (runEnergyLiftingVec_spec G).1 u).symm

/-- Compiler implementation of `liftTrace` backed by `runEnergyLiftingVec`. -/
def liftTraceImpl {n : ℕ} (G : MeanPayoffGame n) : List (Fin n) :=
  (runEnergyLiftingVec G).2

/-- Proved compiler replacement of `liftTrace` by `liftTraceImpl`. -/
@[csimp] theorem liftTrace_eq_liftTraceImpl : @liftTrace = @liftTraceImpl := by
  funext n G
  exact (runEnergyLiftingVec_spec G).2.symm

/-- Compiler implementation of `liftedOutDegreeSum` backed by `liftTraceImpl`. -/
def liftedOutDegreeSumImpl {n : ℕ} (G : MeanPayoffGame n) : ℕ :=
  ((liftTraceImpl G).map fun u => (G.edges u).length).sum

/-- Proved compiler replacement of `liftedOutDegreeSum` by `liftedOutDegreeSumImpl`. -/
@[csimp] theorem liftedOutDegreeSum_eq_liftedOutDegreeSumImpl :
    @liftedOutDegreeSum = @liftedOutDegreeSumImpl := by
  funext n G
  rw [liftedOutDegreeSum, liftedOutDegreeSumImpl, liftTrace_eq_liftTraceImpl]

/-- Materialized `(n - 1)`-round Bellman-Ford distance vector on `G`. -/
def bellmanFordVec {n : ℕ} (G : MeanPayoffGame n) : Vector ℤ n :=
  (fun d : Vector ℤ n => Vector.ofFn fun u => bfStep G d.get u)^[n - 1]
    (Vector.replicate n 0)

private theorem get_bellmanFordIter {n : ℕ} (G : MeanPayoffGame n) :
    ∀ k : ℕ,
      ((fun d : Vector ℤ n => Vector.ofFn fun u => bfStep G d.get u)^[k]
        (Vector.replicate n 0)).get = bfIter G k
  | 0 => by
    funext u
    exact Vector.getElem_replicate u.isLt
  | k + 1 => by
    rw [Function.iterate_succ_apply', bfIter, ← get_bellmanFordIter G k]
    funext u
    exact Vector.getElem_ofFn u.isLt

/-- Compiler implementation of `bellmanFordPotential` that binds the materialized
`bellmanFordVec` vector before projecting vertex coordinates. -/
@[expose, macro_inline] def bellmanFordPotentialImpl {n : ℕ} (G : MeanPayoffGame n) : Fin n → ℤ :=
  have d : Vector ℤ n := bellmanFordVec G
  fun u => -d[u.val]

/-- Proved compiler replacement of `bellmanFordPotential` by `bellmanFordPotentialImpl`. -/
@[csimp] theorem bellmanFordPotential_eq_bellmanFordPotentialImpl :
    @bellmanFordPotential = @bellmanFordPotentialImpl := by
  funext n G u
  simp only [bellmanFordPotential, bellmanFordPotentialImpl, bellmanFordVec]
  rw [← get_bellmanFordIter G (n - 1)]
  rfl

private def exactWalkTable {n : ℕ} (G : MeanPayoffGame n) :
    (m : ℕ) → Vector (Vector ℤ n) (m + 1)
  | 0 => #v[Vector.replicate n 0]
  | m + 1 =>
    let prev := exactWalkTable G m
    let last := prev[m]
    prev.push (Vector.ofFn fun u => exactWalkStep G last.get u)

private theorem get_exactWalkTable {n : ℕ} (G : MeanPayoffGame n) :
    ∀ (m k : ℕ) (hk : k < m + 1),
      (exactWalkTable G m)[k].get = exactWalkMin G k
  | 0, k, hk => by
    obtain rfl : k = 0 := by omega
    funext u
    exact Vector.getElem_replicate u.isLt
  | m + 1, k, hk => by
    simp only [exactWalkTable, Vector.getElem_push]
    split_ifs with hlt
    · exact get_exactWalkTable G m k hlt
    · obtain rfl : k = m + 1 := by omega
      rw [exactWalkMin, ← get_exactWalkTable G m m (Nat.lt_succ_self m)]
      funext u
      exact Vector.getElem_ofFn u.isLt

/-- Compiler implementation of `karpMinCycleMean` tabulating all `n + 1` minimum-walk layers in
materialized `Vector` rows. -/
def karpMinCycleMeanImpl {n : ℕ} (G : MeanPayoffGame n) (hn : 0 < n) : ℚ :=
  let table := exactWalkTable G n
  let dn := table[n]
  let vertexRatios : Vector ℚ n := Vector.ofFn fun u =>
    let dnu := dn[u.val]
    let ratio : Fin n → ℚ := fun k =>
      ((dnu - table[k.val][u.val] : ℤ) : ℚ) / ((n - k.val : ℕ) : ℚ)
    ((List.finRange n).map ratio).foldl max (ratio ⟨0, hn⟩)
  let best := ((List.finRange n).argmin vertexRatios.get).getD ⟨0, hn⟩
  vertexRatios.get best

/-- Proved compiler replacement of `karpMinCycleMean` by `karpMinCycleMeanImpl`. -/
@[csimp] theorem karpMinCycleMean_eq_karpMinCycleMeanImpl :
    @karpMinCycleMean = @karpMinCycleMeanImpl := by
  funext n G hn
  simp only [karpMinCycleMean, karpMinCycleMeanImpl]
  have hvr : ∀ u : Fin n,
      (((List.finRange n).map fun k : Fin n =>
          (((exactWalkTable G n)[n][u.val] - (exactWalkTable G n)[k.val][u.val] : ℤ) : ℚ) /
            ((n - k.val : ℕ) : ℚ)).foldl max
        ((((exactWalkTable G n)[n][u.val] - (exactWalkTable G n)[0][u.val] : ℤ) : ℚ) /
          ((n - 0 : ℕ) : ℚ))) =
        karpVertexRatio G hn u := by
    intro u
    have hn_eq := congrFun (get_exactWalkTable G n n (Nat.lt_succ_self n)) u
    have hk_eq : ∀ k : Fin n,
        (exactWalkTable G n)[k.val][u.val] = exactWalkMin G k.val u := fun k =>
      congrFun (get_exactWalkTable G n k.val (Nat.lt_succ_of_lt k.isLt)) u
    have h0_eq : (exactWalkTable G n)[0][u.val] = exactWalkMin G 0 u :=
      hk_eq ⟨0, hn⟩
    simp only [karpVertexRatio, Vector.get_eq_getElem] at hn_eq h0_eq ⊢
    simp only [hn_eq, hk_eq, h0_eq]
  have hfn :
      (Vector.ofFn fun v : Fin n =>
        ((List.finRange n).map fun k : Fin n =>
          (((exactWalkTable G n)[n][v.val] - (exactWalkTable G n)[k.val][v.val] : ℤ) : ℚ) /
            ((n - k.val : ℕ) : ℚ)).foldl max
          ((((exactWalkTable G n)[n][v.val] - (exactWalkTable G n)[0][v.val] : ℤ) : ℚ) /
            ((n - 0 : ℕ) : ℚ))).get =
      karpVertexRatio G hn := by
    funext u
    rw [Vector.get_eq_getElem, Vector.getElem_ofFn u.isLt, hvr u]
  rw [hfn]

end FastImpl

end Cslib.Algorithms.Games.MeanPayoff
