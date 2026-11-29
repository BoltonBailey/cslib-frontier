/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Euler.Handshake
public import CslibFrontier.Algorithms.Lean.TSP.PerfectMatching

/-!
# Combinatorial 3/2-ratio step and exhaustive-matching Christofides prototype for metric TSP

This module formalizes the combinatorial `3/2`-approximation ratio step after Christofides'
construction ([Christofides1976]; [WilliamsonShmoys2011], Section 2.4, Theorem 2.13), together
with an exponential-time prototype (`christofidesExhaustive`) that substitutes exhaustive search
over all `(2k - 1)!!` perfect matchings (`minPerfectMatching`) for Edmonds' polynomial-time
weighted matching algorithm. It does **not** formalize Christofides' polynomial-time algorithm
([Christofides1976]; [WilliamsonShmoys2011], Theorem 2.13): formalizing Edmonds' weighted blossom
algorithm ([Edmonds1965]) and certifying polynomial running time remain open in `#2869` and
`#3337`.

Given a minimum spanning tree `T` and a minimum-weight perfect matching `M` on the odd-degree
vertices of `T`, the construction builds a tour as follows:

1. compute a minimum spanning tree `T` of the complete graph (Kruskal's algorithm, `kruskalEdges`);
2. supply a minimum-weight perfect matching `M` on `oddVertices T` (instantiated in the prototype
   `christofidesExhaustive` by super-exponential exhaustive search `minPerfectMatching`);
3. compute an Euler circuit of the multigraph `T ⊎ M` (Hierholzer's algorithm, `eulerCircuit`);
4. shortcut it to a tour visiting every vertex once (`List.dedup`).

The resulting tour costs at most `c(T) + c(M) ≤ OPT + OPT / 2`.

## Model

Vertices are `Fin n` and `δ : Fin n → Fin n → ℕ` is an arbitrary cost function; the cost of a tour
is `cycleCost δ`, as for the minimum-spanning-tree 2-approximation `mstTour`. The approximation
bound assumes that `δ` is symmetric and satisfies the triangle inequality for all triples; diagonal
entries need not be zero. The multigraph `T ⊎ M` is the edge list
`T.map WeightedEdge.endpoints ++ M`, so an edge of `T` that `M` repeats appears twice.

## Source mapping

Combinatorial steps after [WilliamsonShmoys2011], Section 2.4 (not the polynomial-time algorithm
of Theorem 2.13; see `#2869` and `#3337`):

* the handshake argument before Theorem 2.13 (`O` has even cardinality) is
  `even_length_oddVertices`, from `Cslib.Algorithms.Lean.Euler.even_length_filter_odd_degree`;
* "it is connected (since the spanning tree is connected) and has even degree" is
  `shortcutTour_perm` (via `Cslib.Algorithms.Lean.Euler.isEulerCircuit_eulerCircuit`);
* shortcutting (proof of Theorem 2.12) is `cycleCost_shortcutTour_le`;
* Lemma 2.10 (the tree costs at most `OPT`) is `totalWeight_kruskalEdges_le_cycleCost`;
* the matching costs at most `OPT / 2` (proof of Theorem 2.13) is `two_mul_sum_le_cycleCost`;
* the combinatorial ratio step after Theorem 2.13 is
  `two_mul_cycleCost_shortcutTour_le_three_mul` for any supplied minimum spanning tree and
  minimum-weight perfect matching; `two_mul_cycleCost_christofidesExhaustive_le_three_mul`
  instantiates it with `(2k - 1)!!` exhaustive matching (`minPerfectMatching`) and is a prototype
  step rather than the cited polynomial-time theorem.

The textbook shortcut keeps the first visit to each city; `List.dedup` keeps the last. Both are
subsequences of the Euler circuit, which is all the bound uses.

## Limitations

The concrete tour `christofidesExhaustive` replaces Edmonds' polynomial-time weighted matching
algorithm ([Edmonds1965]) with exhaustive search (`minPerfectMatching`), which examines
`(2k - 1)!!` matchings on `2k` odd-degree vertices (super-exponential in `n`, e.g. on even-order
star metrics where all `n = 2k` vertices have odd degree in the MST). Neither Edmonds' weighted
blossom algorithm nor a machine-level polynomial-time certificate is formalized; both remain open
in `#2869` and `#3337`.

## Main definitions

* `Cslib.Algorithms.Lean.TSP.oddVertices`: the odd-degree vertices of an edge list.
* `Cslib.Algorithms.Lean.TSP.shortcutTour`: the shortcut Euler circuit of a tree and a matching.
* `Cslib.Algorithms.Lean.TSP.christofidesExhaustive`: exhaustive-matching prototype tour (not the
  polynomial-time Christofides algorithm; see `#2869` and `#3337`).

## Main results

* `even_length_oddVertices`: an edge list has an even number of odd-degree vertices.
* `shortcutTour_perm`: given a spanning edge list and a perfect matching on its odd-degree
  vertices, `shortcutTour` visits every vertex exactly once.
* `cycleCost_shortcutTour_le`: the shortcut tour costs at most the tree plus the matching.
* `numComponents_edgePartition_completeEdges`: the complete graph is connected.
* `two_mul_cycleCost_shortcutTour_le_three_mul`: combinatorial `3/2`-ratio step (after
  [Christofides1976]; [WilliamsonShmoys2011], Theorem 2.13) for any supplied minimum spanning tree
  and minimum-weight perfect matching on its odd-degree vertices.
* `christofidesExhaustive_perm`, `two_mul_cycleCost_christofidesExhaustive_le_three_mul`:
  feasibility and combinatorial `3/2`-ratio bound for the `(2k - 1)!!` exhaustive-matching
  prototype (not the cited polynomial-time algorithm; `#2869`, `#3337`).

## References

* [N. Christofides, *Worst-case analysis of a new heuristic for the travelling salesman
  problem*][Christofides1976]
* [D. P. Williamson and D. B. Shmoys, *The Design of Approximation
  Algorithms*][WilliamsonShmoys2011], Section 2.4.
* [J. Edmonds, *Maximum matching and a polyhedron with 0,1-vertices*][Edmonds1965]
-/

public section

namespace Cslib.Algorithms.Lean.TSP

open Cslib.DataStructure Cslib.DataStructure.DisjointSet Cslib.Algorithms.Lean.Kruskal
  Cslib.Algorithms.Lean.Euler Cslib.Algorithms.Lean.VertexCover

variable {n : ℕ}

/-! ### Odd-degree vertices -/

/-- The vertices of odd degree in the multigraph of the edges of `T`, in increasing order. -/
@[expose] def oddVertices {W : Type} (T : List (WeightedEdge n W)) : List (Fin n) :=
  (List.finRange n).filter fun x => Odd (degree (T.map WeightedEdge.endpoints) x)

theorem mem_oddVertices {W : Type} {T : List (WeightedEdge n W)} {x : Fin n} :
    x ∈ oddVertices T ↔ Odd (degree (T.map WeightedEdge.endpoints) x) := by
  simp [oddVertices]

theorem nodup_oddVertices {W : Type} (T : List (WeightedEdge n W)) : (oddVertices T).Nodup :=
  (List.nodup_finRange n).filter _

theorem length_oddVertices_le {W : Type} (T : List (WeightedEdge n W)) :
    (oddVertices T).length ≤ n :=
  (List.length_filter_le _ _).trans (List.length_finRange).le

/-- **The handshake lemma** for `T`: it has an even number of odd-degree vertices. -/
theorem even_length_oddVertices {W : Type} (T : List (WeightedEdge n W)) :
    Even (oddVertices T).length :=
  even_length_filter_odd_degree (List.nodup_finRange n) fun _ _ =>
    ⟨List.mem_finRange _, List.mem_finRange _⟩

/-! ### The shortcut tour and exhaustive-matching prototype -/

/-- **The shortcut Euler tour** of `T` and `M`: Hierholzer's Euler circuit of the multigraph with
the edges of `T` and of `M`, from vertex `0`, keeping only the last visit to each vertex
(`List.dedup`). -/
@[expose] def shortcutTour {W : Type} (T : List (WeightedEdge n W)) (M : List (Fin n × Fin n)) :
    List (Fin n) :=
  if h : 0 < n then (eulerCircuit (T.map WeightedEdge.endpoints ++ M) ⟨0, h⟩).dedup else []

/-- Exhaustive-matching prototype after Christofides' construction ([Christofides1976];
[WilliamsonShmoys2011], Section 2.4): **not** the cited polynomial-time algorithm. It computes
Kruskal's minimum spanning tree `T` of the complete graph weighted by `δ`, finds a minimum-weight
perfect matching `M` on `oddVertices T` via super-exponential `(2k - 1)!!` exhaustive search
(`minPerfectMatching`), and shortcuts an Euler circuit of `T` together with `M`. Replacing
exhaustive search with Edmonds' polynomial-time weighted matching ([Edmonds1965]) and certifying
polynomial running time remain open in `#2869` and `#3337`. -/
@[expose] def christofidesExhaustive (δ : Fin n → Fin n → ℕ) : List (Fin n) :=
  let T := kruskalEdges (completeEdges δ)
  shortcutTour T (minPerfectMatching δ n (oddVertices T))

/-! ### Feasibility and cost of the shortcut tour -/

private theorem even_degree_append {W : Type} {T : List (WeightedEdge n W)}
    {M : List (Fin n × Fin n)} (hM : (endpoints M).Perm (oddVertices T)) (x : Fin n) :
    Even (degree (T.map WeightedEdge.endpoints ++ M) x) := by
  rw [degree_append, degree_eq_count_endpoints M, hM.count_eq, (nodup_oddVertices T).count]
  by_cases h : Odd (degree (T.map WeightedEdge.endpoints) x)
  · rw [ite_eq_left (mem_oddVertices.2 h)]
    exact h.add_one
  · rw [ite_eq_right (mt mem_oddVertices.1 h), Nat.add_zero]
    exact Nat.not_odd_iff_even.1 h

private theorem eqvGen_append {W : Type} {T : List (WeightedEdge n W)}
    (hT : ∀ a b : Fin n, Relation.EqvGen (fun x y => ∃ e ∈ T, x = e.u ∧ y = e.v) a b)
    (M : List (Fin n × Fin n)) (a b : Fin n) :
    Relation.EqvGen (fun a b => (a, b) ∈ T.map WeightedEdge.endpoints ++ M) a b :=
  Relation.EqvGen.mono (fun x y ⟨e, he, hx, hy⟩ => List.mem_append_left _
    (List.mem_map.2 ⟨e, he, by rw [hx, hy]; rfl⟩)) _ _ (hT a b)

/-- **Feasibility.** If the edges of `T` connect all vertices and `M` is a perfect matching on the
odd-degree vertices of `T`, the shortcut Euler tour visits every vertex exactly once. -/
theorem shortcutTour_perm {W : Type} {T : List (WeightedEdge n W)}
    (hT : ∀ a b : Fin n, Relation.EqvGen (fun x y => ∃ e ∈ T, x = e.u ∧ y = e.v) a b)
    {M : List (Fin n × Fin n)} (hM : (endpoints M).Perm (oddVertices T)) :
    (shortcutTour T M).Perm (List.finRange n) := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp [shortcutTour]
  · rw [shortcutTour, dite_eq_left h]
    refine (List.perm_ext_iff_of_nodup (List.nodup_dedup _) (List.nodup_finRange n)).2 fun x => ?_
    simp only [List.mem_dedup, List.mem_finRange, iff_true]
    exact mem_of_isEulerCircuit
      (isEulerCircuit_eulerCircuit (u := ⟨0, h⟩) (even_degree_append hM)
        fun e _ => eqvGen_append hT M e.1 _)
      (eqvGen_append hT M x _)

/-- Combinatorial shortcutting bound (a step after [WilliamsonShmoys2011], proof of Theorem 2.13):
for symmetric `δ` with the triangle inequality and at least two vertices, if the edges of `T`
connect all vertices and are weighted by `δ`, and `M` is a perfect matching on the odd-degree
vertices of `T`, the shortcut Euler tour costs at most `T` and `M` together. -/
theorem cycleCost_shortcutTour_le {δ : Fin n → Fin n → ℕ} (hsymm : ∀ x y, δ x y = δ y x)
    (htri : ∀ x y z, δ x z ≤ δ x y + δ y z) (hn : 2 ≤ n) {T : List (WeightedEdge n ℕ)}
    (hTw : ∀ e ∈ T, e.weight = δ e.u e.v)
    (hT : ∀ a b : Fin n, Relation.EqvGen (fun x y => ∃ e ∈ T, x = e.u ∧ y = e.v) a b)
    {M : List (Fin n × Fin n)} (hM : (endpoints M).Perm (oddVertices T)) :
    cycleCost δ (shortcutTour T M) ≤ totalWeight T + (M.map fun e => δ e.1 e.2).sum := by
  have h : 0 < n := by omega
  have hw := isEulerCircuit_eulerCircuit (u := ⟨0, h⟩) (even_degree_append hM)
    fun e _ => eqvGen_append hT M e.1 _
  have hH : T.map WeightedEdge.endpoints ++ M ≠ [] := by
    cases T with
    | nil =>
      have key {a b : Fin n}
          (hab : Relation.EqvGen (fun x y => ∃ e ∈ ([] : List (WeightedEdge n ℕ)),
            x = e.u ∧ y = e.v) a b) : a = b := by
        induction hab with
        | rel _ _ h =>
          let ⟨_, h, _⟩ := h
          nomatch h
        | refl => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
      exact absurd (congrArg Fin.val (key (hT ⟨0, h⟩ ⟨1, hn⟩))) Nat.zero_ne_one
    | cons _ _ => exact List.cons_ne_nil _ _
  rw [shortcutTour, dite_eq_left h]
  refine (cycleCost_dedup_le_of_isEulerCircuit htri hsymm hw hH).trans_eq ?_
  have hTmap : T.map ((fun e => δ e.1 e.2) ∘ WeightedEdge.endpoints) = T.map WeightedEdge.weight :=
    List.map_congr_left fun e he => (hTw e he).symm
  simp only [List.map_append, List.sum_append, totalWeight, List.map_map, hTmap]

/-! ### Combinatorial 3/2-ratio step and exhaustive-matching bound -/

private theorem eq_of_perm_of_length_le_one {α : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂)
    (hl : l₂.length ≤ 1) : l₁ = l₂ := by
  match l₂, h, hl with
  | [], h, _ => exact h.eq_nil
  | [_], h, _ => exact List.perm_singleton.1 h
  | _ :: _ :: _, _, hl => simp at hl

/-- With at most one vertex there is only one tour. -/
private theorem eq_of_perm_finRange {l₁ q : List (Fin n)} (hn : n < 2)
    (h : l₁.Perm (List.finRange n)) (hq : q.Nodup) (hcov : ∀ x, x ∈ q) : l₁ = q := by
  have hperm : q.Perm (List.finRange n) :=
    (List.perm_ext_iff_of_nodup hq (List.nodup_finRange n)).2 (by simp [hcov])
  rw [eq_of_perm_of_length_le_one h (by simp; omega),
    eq_of_perm_of_length_le_one hperm (by simp; omega)]

private theorem rel_eq_true_of_numComponents_eq_one {p : Partition n} (hp : p.numComponents = 1)
    (x y : Fin n) : p.rel x y = true := by
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hp
  exact Partition.classOf_eq_iff.mp
    ((Finset.mem_singleton.mp (hc ▸ p.classOf_mem_components x)).trans
      (Finset.mem_singleton.mp (hc ▸ p.classOf_mem_components y)).symm)

/-- The complete graph on at least one vertex is connected. -/
theorem numComponents_edgePartition_completeEdges (δ : Fin n → Fin n → ℕ) (hn : 0 < n) :
    (edgePartition (completeEdges δ)).numComponents = 1 := by
  set p := edgePartition (completeEdges δ)
  have hcomp : p.components = {p.classOf ⟨0, hn⟩} := by
    ext c
    simp only [Partition.mem_components, Finset.mem_singleton]
    exact ⟨fun ⟨x, hx⟩ => hx ▸ Partition.classOf_eq_iff.mpr ((rel_edgePartition_iff_eqvGen _ x _).2
      (.rel _ _ ⟨⟨x, _, δ x _⟩, mem_completeEdges.2 rfl, rfl, rfl⟩)), fun h => ⟨_, h.symm⟩⟩
  rw [Partition.numComponents, hcomp, Finset.card_singleton]

/-- Intermediate feasibility step for the `(2k - 1)!!` exhaustive-matching prototype
`christofidesExhaustive` (not the polynomial-time algorithm of [Christofides1976];
[WilliamsonShmoys2011], Theorem 2.13; see `#2869` and `#3337`): the prototype tour visits every
vertex exactly once. -/
theorem christofidesExhaustive_perm (δ : Fin n → Fin n → ℕ) :
    (christofidesExhaustive δ).Perm (List.finRange n) :=
  shortcutTour_perm (eqvGen_kruskalEdges_completeEdges δ) (endpoints_minPerfectMatching_perm δ
    (by have := length_oddVertices_le (kruskalEdges (completeEdges δ)); omega)
    (even_length_oddVertices _))

/-- Combinatorial `3/2`-ratio step (after [Christofides1976]; [WilliamsonShmoys2011],
Theorem 2.13) for any supplied minimum spanning tree `T` and any supplied minimum-weight perfect
matching `M` on `oddVertices T`; this is **not** the cited polynomial-time algorithm (Edmonds'
polynomial-time weighted matching [Edmonds1965] and machine-level polynomial-time certification
remain open in `#2869` and `#3337`). For symmetric `δ` with the triangle inequality, the shortcut
Euler tour of `T` and `M` costs at most `3/2` times any closed walk visiting every vertex exactly
once, in particular an optimal tour. -/
theorem two_mul_cycleCost_shortcutTour_le_three_mul {δ : Fin n → Fin n → ℕ}
    (hsymm : ∀ x y, δ x y = δ y x) (htri : ∀ x y z, δ x z ≤ δ x y + δ y z)
    {T : List (WeightedEdge n ℕ)} (hT : IsMinSpanningTree (completeEdges δ) T)
    {M : List (Fin n × Fin n)} (hM : (endpoints M).Perm (oddVertices T))
    (hmin : ∀ M' : List (Fin n × Fin n), (endpoints M').Perm (oddVertices T) →
      (M.map fun e => δ e.1 e.2).sum ≤ (M'.map fun e => δ e.1 e.2).sum)
    {q : List (Fin n)} (hq : q.Nodup) (hcov : ∀ x, x ∈ q) :
    2 * cycleCost δ (shortcutTour T M) ≤ 3 * cycleCost δ q := by
  obtain ⟨⟨hsub, -, hcomp⟩, hTmin⟩ := hT
  have hconn (a b : Fin n) : Relation.EqvGen (fun x y => ∃ e ∈ T, x = e.u ∧ y = e.v) a b :=
    (rel_edgePartition_iff_eqvGen T a b).1 (rel_eq_true_of_numComponents_eq_one hcomp a b)
  rcases Nat.lt_or_ge n 2 with hn | hn
  · rw [eq_of_perm_finRange hn (shortcutTour_perm hconn hM) hq hcov]; omega
  · have h1 := cycleCost_shortcutTour_le hsymm htri hn
      (fun e he => mem_completeEdges.1 (hsub.subset he)) hconn hM
    have h2 := (hTmin _ (kruskalEdges_isMinSpanningTree
      (numComponents_edgePartition_completeEdges δ (by omega))).1).trans
      (totalWeight_kruskalEdges_le_cycleCost δ hq hcov)
    have h3 := two_mul_sum_le_cycleCost htri (nodup_oddVertices T) hM hmin hq fun x _ => hcov x
    omega

/-- Prototype combinatorial `3/2`-ratio step instantiating
`two_mul_cycleCost_shortcutTour_le_three_mul` with `(2k - 1)!!` exhaustive matching
(`minPerfectMatching`); this is **not** the polynomial-time algorithm of [Christofides1976] /
[WilliamsonShmoys2011], Theorem 2.13 (Edmonds' polynomial-time weighted matching [Edmonds1965]
and a polynomial-time certificate remain open in `#2869` and `#3337`). For symmetric `δ` with the
triangle inequality, `christofidesExhaustive δ` costs at most `3/2` times any closed walk visiting
every vertex exactly once, in particular an optimal tour. -/
theorem two_mul_cycleCost_christofidesExhaustive_le_three_mul {δ : Fin n → Fin n → ℕ}
    (hsymm : ∀ x y, δ x y = δ y x) (htri : ∀ x y z, δ x z ≤ δ x y + δ y z) {q : List (Fin n)}
    (hq : q.Nodup) (hcov : ∀ x, x ∈ q) :
    2 * cycleCost δ (christofidesExhaustive δ) ≤ 3 * cycleCost δ q := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp [christofidesExhaustive, shortcutTour, cycleCost]
  · have hk : (oddVertices (kruskalEdges (completeEdges δ))).length ≤ 2 * n :=
      (length_oddVertices_le _).trans (by omega)
    exact two_mul_cycleCost_shortcutTour_le_three_mul hsymm htri
      (kruskalEdges_isMinSpanningTree (numComponents_edgePartition_completeEdges δ h))
      (endpoints_minPerfectMatching_perm δ hk (even_length_oddVertices _))
      (fun M' hM' => sum_minPerfectMatching_le hsymm hk hM') hq hcov

end Cslib.Algorithms.Lean.TSP
