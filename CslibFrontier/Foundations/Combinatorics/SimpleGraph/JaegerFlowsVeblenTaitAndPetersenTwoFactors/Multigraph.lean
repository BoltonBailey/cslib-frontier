/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Computable Finite Multigraphs, Cuts, Kirchhoff Flows, Colorings, and Factors

Foundational definitions, computable `Decidable` instances, and the `SimpleGraph` embedding for
zero-`Real`, zero-`Complex` finite-multigraph flow theory and even-regular factorization.

## Main definitions

* `FinLoopMultigraph`, `IsLooplessMulti`, `simpleGraphCanonEdges`, `ofSimpleGraphMulti`:
  computable finite multigraphs permitting parallel edges and self-loops, plus the canonical
  embedding from `SimpleGraph (Fin n)`.
* `MultiEdgeAdj`, `MultiWalkIn`, `multiReachFrontier`, `MultiEdgeConn`, `multiCompCount`,
  `IsMultiForest`, `IsMultiSpanningTree`: edge-subset reachability (with tabulated BFS frontier
  decidability), component count, forests, and spanning trees.
* `IsFinVertPartition`, `crossMultiEdgeSet`, `crossMultiEdgeCount`, `HasDisjointSpanningTrees`,
  `cutMultiEdgeSet`, `cutMultiEdgeCount`, `IsMultiKEdgeConn`: vertex partitions, cut sizes,
  `c`-edge-connectivity, and disjoint spanning-tree packings.
* `multiVertDegree`, `IsBridgeMultiEdge`, `IsBridgelessMulti`, `IsKirchhoffFlow`,
  `IsNowhereZeroGroupFlow`, `HasNowhereZeroGroupFlow`, `IsNowhereZeroIntFlow`,
  `HasNowhereZeroIntFlow`, `flipEdgeOrient`: multigraph degrees, bridges, Kirchhoff flows,
  nowhere-zero group and integer flows, and edge-orientation flips.
* `IsProperMultiEdgeColorable`, `IsMultiKFactor`: proper edge colorings and spanning `r`-factors.

## Main results

* `ofSimpleGraphMulti_loopless_and_card`: `ofSimpleGraphMulti` is loopless, preserves edge count,
  and reflects adjacency.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.SimpleGraph.JaegerFlowsAndTwoFactors

open scoped BigOperators

universe u

/-! ### 1. Finite multigraphs and `SimpleGraph` embedding -/

/-- A finite edge-indexed multigraph on `Fin n` with `m` oriented reference edges, permitting
parallel edges and self-loops. -/
structure FinLoopMultigraph (n m : ℕ) where
  /-- Source vertex of each reference-oriented edge. -/
  tail : Fin m → Fin n
  /-- Target vertex of each reference-oriented edge. -/
  head : Fin m → Fin n
  deriving DecidableEq

/-- Predicate that a multigraph has no self-loops. -/
@[expose] def IsLooplessMulti {n m : ℕ} (G : FinLoopMultigraph n m) : Prop :=
  ∀ e : Fin m, G.tail e ≠ G.head e

instance instDecidableIsLooplessMulti {n m : ℕ} (G : FinLoopMultigraph n m) :
    Decidable (IsLooplessMulti G) :=
  inferInstanceAs (Decidable (∀ e : Fin m, G.tail e ≠ G.head e))

/-- Canonical computable list of ordered pairs `(u, v)` with `u < v` and `G.Adj u v`. -/
@[expose] def simpleGraphCanonEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun u =>
    ((List.finRange n).filter fun v => decide (u < v ∧ G.Adj u v)).map fun v => (u, v)

/-- Canonical embedding of a `SimpleGraph (Fin n)` as a loopless `FinLoopMultigraph`. -/
@[expose] def ofSimpleGraphMulti {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    FinLoopMultigraph n (simpleGraphCanonEdges G).length where
  tail e := (simpleGraphCanonEdges G)[e.val].fst
  head e := (simpleGraphCanonEdges G)[e.val].snd

private theorem mem_simpleGraphCanonEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {p : Fin n × Fin n} :
    p ∈ simpleGraphCanonEdges G ↔ p.fst < p.snd ∧ G.Adj p.fst p.snd := by
  rcases p with ⟨u, v⟩
  simp only [simpleGraphCanonEdges, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_filter, decide_eq_true_eq, Prod.mk.injEq]
  exact ⟨fun ⟨_, _, h, rfl, rfl⟩ => h, fun h => ⟨u, v, h, rfl, rfl⟩⟩

private theorem nodup_simpleGraphCanonEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (simpleGraphCanonEdges G).Nodup := by
  unfold simpleGraphCanonEdges
  rw [List.nodup_flatMap]
  refine ⟨fun u _ => ((List.nodup_finRange n).filter _).map fun _ _ h => (Prod.mk.inj h).right,
    (List.nodup_finRange n).imp fun {u v} huv => List.disjoint_left.mpr fun p hp1 hp2 => ?_⟩
  rcases List.mem_map.mp hp1 with ⟨_, _, rfl⟩
  rcases List.mem_map.mp hp2 with ⟨_, _, hEq⟩
  exact huv (Prod.mk.inj hEq).left.symm

/-- `ofSimpleGraphMulti G` is loopless, has `G.edgeFinset.card` edges, and preserves adjacency. -/
theorem ofSimpleGraphMulti_loopless_and_card {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    IsLooplessMulti (ofSimpleGraphMulti G) ∧
      (simpleGraphCanonEdges G).length = G.edgeFinset.card ∧
      ∀ u v : Fin n, G.Adj u v ↔
        ∃ e : Fin (simpleGraphCanonEdges G).length,
          ((ofSimpleGraphMulti G).tail e = u ∧ (ofSimpleGraphMulti G).head e = v) ∨
            ((ofSimpleGraphMulti G).tail e = v ∧ (ofSimpleGraphMulti G).head e = u) := by
  have edge_mem (e : Fin (simpleGraphCanonEdges G).length) :
      ((ofSimpleGraphMulti G).tail e, (ofSimpleGraphMulti G).head e) ∈ simpleGraphCanonEdges G := by
    simpa only [ofSimpleGraphMulti, Prod.mk.eta] using List.getElem_mem e.isLt
  have of_lt {a b : Fin n} (hlt : a < b) (hadj : G.Adj a b) :
      ∃ e : Fin (simpleGraphCanonEdges G).length,
        (ofSimpleGraphMulti G).tail e = a ∧ (ofSimpleGraphMulti G).head e = b := by
    rcases List.getElem_of_mem ((mem_simpleGraphCanonEdges G (p := (a, b))).mpr ⟨hlt, hadj⟩) with
      ⟨i, hi, hget⟩
    exact ⟨⟨i, hi⟩, by simp only [ofSimpleGraphMulti, hget, and_self]⟩
  refine ⟨fun e => ne_of_lt ((mem_simpleGraphCanonEdges G).mp (edge_mem e)).left, ?_, fun u v => ?_⟩
  · rw [← List.toFinset_card_of_nodup (nodup_simpleGraphCanonEdges G)]
    refine Finset.card_bij (fun p _ => s(p.fst, p.snd))
      (fun p hp => SimpleGraph.mem_edgeFinset.mpr
        ((mem_simpleGraphCanonEdges G).mp (List.mem_toFinset.mp hp)).right)
      (fun ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ hEq => ?_) (fun a ha => ?_)
    · rw [List.mem_toFinset, mem_simpleGraphCanonEdges] at hp₁ hp₂
      rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd (lt_trans hp₁.left hp₂.left) (lt_irrefl _)
    · induction a using Sym2.ind with
      | _ u v =>
        have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp ha
        rcases lt_or_gt_of_ne (G.ne_of_adj hadj) with hlt | hgt
        · exact ⟨(u, v), List.mem_toFinset.mpr ((mem_simpleGraphCanonEdges G).mpr ⟨hlt, hadj⟩), rfl⟩
        · exact ⟨(v, u), List.mem_toFinset.mpr ((mem_simpleGraphCanonEdges G).mpr
            ⟨hgt, hadj.symm⟩), Sym2.eq_swap⟩
  · refine ⟨fun hadj => ?_, ?_⟩
    · rcases lt_or_gt_of_ne (G.ne_of_adj hadj) with hlt | hgt
      · rcases of_lt hlt hadj with ⟨e, he⟩
        exact ⟨e, Or.inl he⟩
      · rcases of_lt hgt hadj.symm with ⟨e, he⟩
        exact ⟨e, Or.inr he⟩
    · rintro ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ((mem_simpleGraphCanonEdges G).mp (edge_mem e)).right
      · exact ((mem_simpleGraphCanonEdges G).mp (edge_mem e)).right.symm

/-! ### 2. Reachability, connected components, forests, and spanning trees -/

/-- Undirected adjacency of vertices `u` and `v` using an edge in `F`. -/
@[expose] def MultiEdgeAdj {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m))
    (u v : Fin n) : Prop :=
  ∃ e ∈ F, (G.tail e = u ∧ G.head e = v) ∨ (G.tail e = v ∧ G.head e = u)

instance instDecidableMultiEdgeAdj {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m))
    (u v : Fin n) : Decidable (MultiEdgeAdj G F u v) :=
  inferInstanceAs (Decidable (∃ e ∈ F, (G.tail e = u ∧ G.head e = v) ∨
    (G.tail e = v ∧ G.head e = u)))

/-- Bounded-length reachability in at most `d` steps using edges from `F`. -/
@[expose] def MultiWalkIn {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m)) :
    ℕ → Fin n → Fin n → Prop
  | 0, u, v => u = v
  | d + 1, u, v =>
      MultiWalkIn G F d u v ∨ ∃ w : Fin n, MultiWalkIn G F d u w ∧ MultiEdgeAdj G F w v

/-- Tabulated `d`-step BFS reachability frontier from vertex set `S` along undirected edges in
`F`, with fixed-point early termination. -/
@[expose] def multiReachFrontier {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m)) :
    ℕ → Finset (Fin n) → Finset (Fin n)
  | 0, S => S
  | d + 1, S =>
      let S' := S ∪ ((F.filter fun e => G.tail e ∈ S).image G.head ∪
        (F.filter fun e => G.head e ∈ S).image G.tail)
      if S' = S then S else multiReachFrontier G F d S'

private theorem multiWalkIn_refl_aux {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m)) :
    ∀ (d : ℕ) (u : Fin n), MultiWalkIn G F d u u
  | 0, _ => rfl
  | d + 1, u => Or.inl (multiWalkIn_refl_aux G F d u)

private theorem mem_multiReachStep_iff {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m))
    (S : Finset (Fin n)) (v : Fin n) :
    v ∈ S ∪ ((F.filter fun e => G.tail e ∈ S).image G.head ∪
      (F.filter fun e => G.head e ∈ S).image G.tail) ↔
      v ∈ S ∨ ∃ w ∈ S, MultiEdgeAdj G F w v := by
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, MultiEdgeAdj]
  grind

private theorem multiWalkIn_succ_iff_first {n m : ℕ} (G : FinLoopMultigraph n m)
    (F : Finset (Fin m)) (d : ℕ) (u v : Fin n) :
    MultiWalkIn G F (d + 1) u v ↔
      MultiWalkIn G F d u v ∨ ∃ w : Fin n, MultiEdgeAdj G F u w ∧ MultiWalkIn G F d w v := by
  induction d generalizing u v with
  | zero =>
    exact ⟨fun h => h.elim Or.inl fun ⟨_, h1, h2⟩ => Or.inr ⟨v, h1 ▸ h2, rfl⟩,
      fun h => h.elim Or.inl fun ⟨_, h1, h2⟩ => Or.inr ⟨u, rfl, h2 ▸ h1⟩⟩
  | succ d ih =>
    constructor
    · rintro (h | ⟨x, hx, hxv⟩)
      · exact Or.inl h
      · rcases (ih u x).mp hx with hdx | ⟨w, huw, hwx⟩
        · exact Or.inl (Or.inr ⟨x, hdx, hxv⟩)
        · exact Or.inr ⟨w, huw, Or.inr ⟨x, hwx, hxv⟩⟩
    · rintro (h | ⟨w, huw, hdw | ⟨x, hwx, hxv⟩⟩)
      · exact Or.inl h
      · exact Or.inl ((ih u v).mpr (Or.inr ⟨w, huw, hdw⟩))
      · exact Or.inr ⟨x, (ih u x).mpr (Or.inr ⟨w, huw, hwx⟩), hxv⟩

private theorem mem_multiReachFrontier_iff {n m : ℕ} (G : FinLoopMultigraph n m)
    (F : Finset (Fin m)) (d : ℕ) (S : Finset (Fin n)) (v : Fin n) :
    v ∈ multiReachFrontier G F d S ↔ ∃ u ∈ S, MultiWalkIn G F d u v := by
  induction d generalizing S with
  | zero =>
    simp only [multiReachFrontier, MultiWalkIn]
    exact ⟨fun hv => ⟨v, hv, rfl⟩, fun ⟨_, hu, h⟩ => h ▸ hu⟩
  | succ d ih =>
    dsimp only [multiReachFrontier]
    set S' := S ∪ ((F.filter fun e => G.tail e ∈ S).image G.head ∪
      (F.filter fun e => G.head e ∈ S).image G.tail)
    by_cases hfix : S' = S
    · simp only [hfix, ↓reduceIte]
      have hwalk : ∀ k u, u ∈ S → ∀ x, MultiWalkIn G F k u x → x ∈ S := by
        intro k
        induction k with
        | zero =>
          intro _ hu _ h
          exact h ▸ hu
        | succ k ihk =>
          rintro u hu x (h1 | ⟨w, huw, hwx⟩)
          · exact ihk u hu x h1
          · exact hfix ▸ (mem_multiReachStep_iff G F S x).mpr (Or.inr ⟨w, ihk u hu w huw, hwx⟩)
      exact ⟨fun hv => ⟨v, hv, multiWalkIn_refl_aux G F (d + 1) v⟩,
        fun ⟨u, hu, huv⟩ => hwalk (d + 1) u hu v huv⟩
    · simp only [hfix, ↓reduceIte, ih S', S', mem_multiReachStep_iff, multiWalkIn_succ_iff_first]
      grind

instance instDecidableMultiWalkIn {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m))
    (d : ℕ) (u v : Fin n) : Decidable (MultiWalkIn G F d u v) :=
  decidable_of_iff (v ∈ multiReachFrontier G F d {u}) (by
    rw [mem_multiReachFrontier_iff]
    simp only [Finset.mem_singleton, exists_eq_left])

/-- Reachability between `u` and `v` in `(Fin n, F)` (stabilized at `n` steps). -/
@[expose] def MultiEdgeConn {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m))
    (u v : Fin n) : Prop :=
  MultiWalkIn G F n u v

instance instDecidableMultiEdgeConn {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m))
    (u v : Fin n) : Decidable (MultiEdgeConn G F u v) :=
  instDecidableMultiWalkIn G F n u v

/-- Number of connected components of `(Fin n, F)`, counted via minimum-vertex representatives. -/
@[expose] def multiCompCount {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m)) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter fun v => ∀ u : Fin n, MultiEdgeConn G F v u → v ≤ u).card

/-- Predicate that `F` is a forest in `G` (`|F| + c(F) = n`). -/
@[expose] def IsMultiForest {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m)) : Prop :=
  F.card + multiCompCount G F = n

instance instDecidableIsMultiForest {n m : ℕ} (G : FinLoopMultigraph n m) (F : Finset (Fin m)) :
    Decidable (IsMultiForest G F) :=
  inferInstanceAs (Decidable (F.card + multiCompCount G F = n))

/-- Predicate that `T` is a spanning tree of `G` (a forest with exactly one component). -/
@[expose] def IsMultiSpanningTree {n m : ℕ} (G : FinLoopMultigraph n m)
    (T : Finset (Fin m)) : Prop :=
  IsMultiForest G T ∧ multiCompCount G T = 1

instance instDecidableIsMultiSpanningTree {n m : ℕ} (G : FinLoopMultigraph n m)
    (T : Finset (Fin m)) : Decidable (IsMultiSpanningTree G T) :=
  inferInstanceAs (Decidable (IsMultiForest G T ∧ multiCompCount G T = 1))

/-! ### 3. Partitions, cuts, connectivity, flows, colorings, and factors -/

/-- Partition of `Fin n` into pairwise disjoint nonempty blocks covering `Fin n`. -/
@[expose] def IsFinVertPartition (n : ℕ) (P : Finset (Finset (Fin n))) : Prop :=
  (∀ B ∈ P, B.Nonempty) ∧
    (∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → Disjoint B₁ B₂) ∧
    (∀ v : Fin n, ∃ B ∈ P, v ∈ B)

instance instDecidableIsFinVertPartition (n : ℕ) (P : Finset (Finset (Fin n))) :
    Decidable (IsFinVertPartition n P) :=
  inferInstanceAs (Decidable ((∀ B ∈ P, B.Nonempty) ∧
    (∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → Disjoint B₁ B₂) ∧
    (∀ v : Fin n, ∃ B ∈ P, v ∈ B)))

/-- Set of edges of `G` whose endpoints lie in different blocks of `P`. -/
@[expose] def crossMultiEdgeSet {n m : ℕ} (G : FinLoopMultigraph n m)
    (P : Finset (Finset (Fin n))) : Finset (Fin m) :=
  Finset.univ.filter fun e => ∀ B ∈ P, ¬ (G.tail e ∈ B ∧ G.head e ∈ B)

/-- Number of edges of `G` crossing between distinct blocks of `P`. -/
@[expose] def crossMultiEdgeCount {n m : ℕ} (G : FinLoopMultigraph n m)
    (P : Finset (Finset (Fin n))) : ℕ :=
  (crossMultiEdgeSet G P).card

/-- Existence of `k` pairwise edge-disjoint spanning trees of `G`. -/
@[expose] def HasDisjointSpanningTrees {n m : ℕ} (G : FinLoopMultigraph n m) (k : ℕ) : Prop :=
  ∃ T : Fin k → Finset (Fin m),
    (∀ i : Fin k, IsMultiSpanningTree G (T i)) ∧
      (∀ i j : Fin k, i ≠ j → Disjoint (T i) (T j))

/-- Set of edges of `G` with exactly one endpoint in `S`. -/
@[expose] def cutMultiEdgeSet {n m : ℕ} (G : FinLoopMultigraph n m)
    (S : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter fun e =>
    (G.tail e ∈ S ∧ G.head e ∉ S) ∨ (G.tail e ∉ S ∧ G.head e ∈ S)

/-- Number of edges of `G` crossing the cut `(S, Sᶜ)`. -/
@[expose] def cutMultiEdgeCount {n m : ℕ} (G : FinLoopMultigraph n m) (S : Finset (Fin n)) : ℕ :=
  (cutMultiEdgeSet G S).card

/-- Predicate that every nonempty proper vertex cut of `G` has at least `c` crossing edges. -/
@[expose] def IsMultiKEdgeConn {n m : ℕ} (G : FinLoopMultigraph n m) (c : ℕ) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → c ≤ cutMultiEdgeCount G S

instance instDecidableIsMultiKEdgeConn {n m : ℕ} (G : FinLoopMultigraph n m) (c : ℕ) :
    Decidable (IsMultiKEdgeConn G c) :=
  inferInstanceAs (Decidable (∀ S : Finset (Fin n),
    S.Nonempty → S ≠ Finset.univ → c ≤ cutMultiEdgeCount G S))

/-- Undirected multigraph degree of vertex `v` (each self-loop contributes `2`). -/
@[expose] def multiVertDegree {n m : ℕ} (G : FinLoopMultigraph n m) (v : Fin n) : ℕ :=
  (Finset.univ.filter fun e => G.tail e = v).card +
    (Finset.univ.filter fun e => G.head e = v).card

/-- Predicate that deleting edge `e` strictly increases the connected-component count of `G`. -/
@[expose] def IsBridgeMultiEdge {n m : ℕ} (G : FinLoopMultigraph n m) (e : Fin m) : Prop :=
  multiCompCount G Finset.univ < multiCompCount G (Finset.univ.erase e)

instance instDecidableIsBridgeMultiEdge {n m : ℕ} (G : FinLoopMultigraph n m) (e : Fin m) :
    Decidable (IsBridgeMultiEdge G e) :=
  inferInstanceAs (Decidable (multiCompCount G Finset.univ <
    multiCompCount G (Finset.univ.erase e)))

/-- Predicate that `G` has no bridge edge. -/
@[expose] def IsBridgelessMulti {n m : ℕ} (G : FinLoopMultigraph n m) : Prop :=
  ∀ e : Fin m, ¬ IsBridgeMultiEdge G e

instance instDecidableIsBridgelessMulti {n m : ℕ} (G : FinLoopMultigraph n m) :
    Decidable (IsBridgelessMulti G) :=
  inferInstanceAs (Decidable (∀ e : Fin m, ¬ IsBridgeMultiEdge G e))

/-- Kirchhoff flow conservation at every vertex `v : Fin n`. -/
@[expose] def IsKirchhoffFlow {n m : ℕ} (G : FinLoopMultigraph n m) {A : Type u}
    [AddCommGroup A] (φ : Fin m → A) : Prop :=
  ∀ v : Fin n,
    (∑ e ∈ Finset.univ.filter (fun e => G.tail e = v), φ e) =
      ∑ e ∈ Finset.univ.filter (fun e => G.head e = v), φ e

/-- Nowhere-zero `A`-flow on `G`. -/
@[expose] def IsNowhereZeroGroupFlow {n m : ℕ} (G : FinLoopMultigraph n m) {A : Type u}
    [AddCommGroup A] (φ : Fin m → A) : Prop :=
  IsKirchhoffFlow G φ ∧ ∀ e : Fin m, φ e ≠ 0

/-- Existence of a nowhere-zero `A`-flow on `G`. -/
@[expose] def HasNowhereZeroGroupFlow {n m : ℕ} (G : FinLoopMultigraph n m) (A : Type u)
    [AddCommGroup A] : Prop :=
  ∃ φ : Fin m → A, IsNowhereZeroGroupFlow G φ

/-- Nowhere-zero integer `k`-flow (`1 ≤ |φ e| ≤ k - 1` on every edge). -/
@[expose] def IsNowhereZeroIntFlow {n m : ℕ} (G : FinLoopMultigraph n m) (k : ℕ)
    (φ : Fin m → ℤ) : Prop :=
  IsKirchhoffFlow G φ ∧ ∀ e : Fin m, 1 ≤ |φ e| ∧ |φ e| + 1 ≤ (k : ℤ)

/-- Existence of a nowhere-zero integer `k`-flow on `G`. -/
@[expose] def HasNowhereZeroIntFlow {n m : ℕ} (G : FinLoopMultigraph n m) (k : ℕ) : Prop :=
  ∃ φ : Fin m → ℤ, IsNowhereZeroIntFlow G k φ

/-- Re-orientation of `G` reversing the direction of all edges in `R`. -/
@[expose] def flipEdgeOrient {n m : ℕ} (G : FinLoopMultigraph n m)
    (R : Finset (Fin m)) : FinLoopMultigraph n m where
  tail e := if e ∈ R then G.head e else G.tail e
  head e := if e ∈ R then G.tail e else G.head e

/-- Predicate that a multigraph admits a proper `c`-edge-coloring (incident edges have distinct
colors). -/
@[expose] def IsProperMultiEdgeColorable {n m : ℕ} (G : FinLoopMultigraph n m) (c : ℕ) : Prop :=
  ∃ col : Fin m → Fin c, ∀ e₁ e₂ : Fin m, e₁ ≠ e₂ →
    (G.tail e₁ = G.tail e₂ ∨ G.tail e₁ = G.head e₂ ∨
      G.head e₁ = G.tail e₂ ∨ G.head e₁ = G.head e₂) →
    col e₁ ≠ col e₂

/-- Spanning `r`-regular edge subset (`r`-factor) of a multigraph. -/
@[expose] def IsMultiKFactor {n m : ℕ} (G : FinLoopMultigraph n m) (r : ℕ)
    (F : Finset (Fin m)) : Prop :=
  ∀ v : Fin n,
    (F.filter fun e => G.tail e = v).card + (F.filter fun e => G.head e = v).card = r

instance instDecidableIsMultiKFactor {n m : ℕ} (G : FinLoopMultigraph n m) (r : ℕ)
    (F : Finset (Fin m)) : Decidable (IsMultiKFactor G r F) :=
  @Fintype.decidableForallFintype (Fin n) _ (fun _ => Nat.decEq _ _) _

end Cslib.Combinatorics.SimpleGraph.JaegerFlowsAndTwoFactors
