/-
Copyright (c) 2026 Vincent Palma, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.OrderingPrinciple
public import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# The graph ordering principle

For an undirected graph `G` on `Fin n`, the **graph ordering principle** `GOP(G)`
(`Cslib.Logic.PL.CNF.graphOrdering G`) says that there is a strict total order on the vertices in
which no vertex is minimal, as witnessed by a neighbour that is smaller: every vertex `v` has a
neighbour `u` with `u < v`. Its variables are the pairs `(u, v) : Fin n × Fin n`, read as
"`u < v`", exactly as in the ordering principle `GT_n` (`Cslib.Logic.PL.CNF.ordering`), and its
clauses are

* the **transitivity** clauses `¬x_{u,v} ∨ ¬x_{v,w} ∨ x_{u,w}` for pairwise distinct `u, v, w`
  (`Cslib.Logic.PL.CNF.orderingTransClause`),
* the **asymmetry** clauses `¬x_{u,v} ∨ ¬x_{v,u}` (`Cslib.Logic.PL.CNF.orderingAsymClause`),
* the **totality** clauses `x_{u,v} ∨ x_{v,u}` (`Cslib.Logic.PL.CNF.orderingTotalClause`), and
* the **non-minimality** clauses `⋁_{u ∈ N(v)} x_{u,v}`
  (`Cslib.Logic.PL.CNF.graphOrderingNoMinClause`).

For the complete graph this is the linear ordering principle with totality clauses added, whose
non-minimality clauses are wide. Taking a graph of bounded degree brings the width of these clauses
down; this is the formula of Galesi and Lauria [GalesiLauria2010] studied in Section 5 of
[MiksaNordstrom2024] (equation (5.1)).

## Main definitions

* `Cslib.Logic.PL.CNF.graphOrderingNoMinClause`, `Cslib.Logic.PL.CNF.orderingTotalClause`: the
  non-minimality and totality clauses.
* `Cslib.Logic.PL.CNF.graphOrdering`: the formula `GOP(G)`.

## Main results

* `Cslib.Logic.PL.CNF.mem_graphOrdering`: clause characterization of `GOP(G)`.
* `Cslib.Logic.PL.CNF.eval_graphOrdering_eq_true_iff`: semantics of `GOP(G)`.
* `Cslib.Logic.PL.CNF.not_satisfiable_graphOrdering`: `GOP(G)` is unsatisfiable for `n ≥ 1`.
* `Cslib.Logic.PL.CNF.nodup_of_mem_graphOrdering`: its clauses have no repeated literal.

## References

* [M. Mikša, J. Nordström, *A generalized method for proving polynomial calculus degree lower
  bounds*][MiksaNordstrom2024], Section 5, equation (5.1)
* [N. Galesi, M. Lauria, *Optimality of size-degree tradeoffs for polynomial
  calculus*][GalesiLauria2010]
-/

public section

namespace Cslib.Logic.PL

namespace CNF

variable {n : ℕ}

/-- The **non-minimality clause** of vertex `v` in `GOP(G)`: `v` has a smaller neighbour. -/
@[expose] def graphOrderingNoMinClause (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) : Clause (Fin n × Fin n) :=
  ((List.finRange n).filter fun u => decide (G.Adj v u)).map fun u => ((u, v), true)

/-- The **totality clause** of `i` and `j`: `i < j` or `j < i`. -/
@[expose] def orderingTotalClause (i j : Fin n) : Clause (Fin n × Fin n) :=
  [((i, j), true), ((j, i), true)]

/-- The **graph ordering principle** `GOP(G)` of an undirected graph `G` on `Fin n`: a strict total
order on the vertices in which every vertex has a smaller neighbour
[Mikša and Nordström, equation (5.1)][MiksaNordstrom2024]. -/
@[expose] def graphOrdering (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    CNF (Fin n × Fin n) :=
  (List.finRange n).map (graphOrderingNoMinClause G) ++
    ((List.finRange n).flatMap fun i =>
      ((List.finRange n).filter (i < ·)).map fun j => orderingAsymClause i j) ++
    ((List.finRange n).flatMap fun i =>
      ((List.finRange n).filter (i < ·)).map fun j => orderingTotalClause i j) ++
    ((List.finRange n).flatMap fun i =>
      ((List.finRange n).filter (· ≠ i)).flatMap fun j =>
        ((List.finRange n).filter (fun k => k ≠ i ∧ k ≠ j)).map fun k =>
          orderingTransClause i j k)

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- The clauses of `GOP(G)` are its non-minimality, asymmetry, totality and transitivity clauses. -/
theorem mem_graphOrdering {c : Clause (Fin n × Fin n)} :
    c ∈ graphOrdering G ↔
      (∃ j, c = graphOrderingNoMinClause G j) ∨
      (∃ i j, i < j ∧ c = orderingAsymClause i j) ∨
      (∃ i j, i < j ∧ c = orderingTotalClause i j) ∨
      (∃ i j k, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ c = orderingTransClause i j k) := by
  simp only [graphOrdering, List.mem_append, List.mem_map, List.mem_finRange, true_and,
    List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro (((⟨j, rfl⟩ | ⟨i, j, hij, rfl⟩) | ⟨i, j, hij, rfl⟩) | ⟨i, j, hji, k, ⟨hki, hkj⟩, rfl⟩)
    · exact Or.inl ⟨j, rfl⟩
    · exact Or.inr (Or.inl ⟨i, j, hij, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, j, k, hji.symm, hkj.symm, hki.symm, rfl⟩))
  · rintro (⟨j, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, k, hij, hjk, hik, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨j, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨i, j, hij, rfl⟩))
    · exact Or.inl (Or.inr ⟨i, j, hij, rfl⟩)
    · exact Or.inr ⟨i, j, hij.symm, k, ⟨hik.symm, hjk.symm⟩, rfl⟩

/-- `graphOrderingNoMinClause G v` holds under `σ` iff some neighbour `u` of `v` satisfies
`σ (u, v) = true`. -/
@[simp] theorem eval_graphOrderingNoMinClause (σ : Fin n × Fin n → Bool) (v : Fin n) :
    (graphOrderingNoMinClause G v).eval σ = true ↔ ∃ u, G.Adj v u ∧ σ (u, v) = true := by
  simp [graphOrderingNoMinClause, Clause.eval_eq_true_iff]

/-- `orderingTotalClause i j` holds under `σ` iff `σ (i, j) = true` or `σ (j, i) = true`. -/
@[simp] theorem eval_orderingTotalClause (σ : Fin n × Fin n → Bool) (i j : Fin n) :
    (orderingTotalClause i j).eval σ = true ↔ σ (i, j) = true ∨ σ (j, i) = true := by
  simp [orderingTotalClause]

/-- **The semantics of `GOP(G)`**: an assignment satisfies `graphOrdering G` iff it defines, on
distinct vertices, an asymmetric, total and transitive relation in which every vertex has a smaller
neighbour. -/
theorem eval_graphOrdering_eq_true_iff (σ : Fin n × Fin n → Bool) :
    (graphOrdering G).eval σ = true ↔
      (∀ v, ∃ u, G.Adj v u ∧ σ (u, v) = true) ∧
      (∀ i j, i ≠ j → σ (i, j) = true → σ (j, i) = false) ∧
      (∀ i j, i ≠ j → σ (i, j) = true ∨ σ (j, i) = true) ∧
      (∀ i j k, i ≠ j → j ≠ k → i ≠ k → σ (i, j) = true → σ (j, k) = true → σ (i, k) = true) := by
  rw [eval_eq_true_iff]
  constructor
  · intro h
    have hasym : ∀ i j, i ≠ j → σ (i, j) = true → σ (j, i) = false := fun i j hne hij => by
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := (eval_orderingAsymClause σ i j).1
          (h _ ((mem_graphOrdering G).2 (.inr (.inl ⟨i, j, hlt, rfl⟩))))
        simp_all
      · have := (eval_orderingAsymClause σ j i).1
          (h _ ((mem_graphOrdering G).2 (.inr (.inl ⟨j, i, hlt, rfl⟩))))
        simp_all
    refine ⟨fun v => (eval_graphOrderingNoMinClause G σ v).1
        (h _ ((mem_graphOrdering G).2 (.inl ⟨v, rfl⟩))), hasym, fun i j hne => ?_,
      fun i j k hij hjk hik h₁ h₂ => ?_⟩
    · rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact (eval_orderingTotalClause σ i j).1
          (h _ ((mem_graphOrdering G).2 (.inr (.inr (.inl ⟨i, j, hlt, rfl⟩)))))
      · exact (eval_orderingTotalClause σ j i).1
          (h _ ((mem_graphOrdering G).2 (.inr (.inr (.inl ⟨j, i, hlt, rfl⟩))))) |>.symm
    · exact (eval_orderingTransClause σ i j k).1
        (h _ ((mem_graphOrdering G).2 (.inr (.inr (.inr ⟨i, j, k, hij, hjk, hik, rfl⟩))))) h₁ h₂
  · rintro ⟨hmin, hasym, htot, htrans⟩ c hc
    rcases (mem_graphOrdering G).1 hc with ⟨j, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ |
      ⟨i, j, k, hij, hjk, hik, rfl⟩
    · exact (eval_graphOrderingNoMinClause G σ j).2 (hmin j)
    · rw [eval_orderingAsymClause]
      cases hi : σ (i, j)
      · exact Or.inl rfl
      · exact Or.inr (hasym i j hij.ne hi)
    · exact (eval_orderingTotalClause σ i j).2 (htot i j hij.ne)
    · exact (eval_orderingTransClause σ i j k).2 (htrans i j k hij hjk hik)

/-- **`GOP(G)` is unsatisfiable** for `n ≥ 1`: a strict total order on a nonempty finite set has a
minimal vertex, and that vertex has no smaller neighbour (a vertex with no neighbour at all has an
empty non-minimality clause). -/
theorem not_satisfiable_graphOrdering (hn : 1 ≤ n) :
    ¬ (graphOrdering G).Satisfiable := by
  rintro ⟨σ, hσ⟩
  obtain ⟨hmin, hasym, -, htrans⟩ := (eval_graphOrdering_eq_true_iff G σ).1 hσ
  obtain ⟨m, hm⟩ := exists_forall_ne_not_precedes hn σ hasym htrans
  obtain ⟨i, hadj, hi⟩ := hmin m
  exact absurd (hm i hadj.ne.symm) (by simp [hi])

/-- Every clause of `GOP(G)` has no repeated literal. -/
theorem nodup_of_mem_graphOrdering {c : Clause (Fin n × Fin n)} (hc : c ∈ graphOrdering G) :
    c.Nodup := by
  rcases (mem_graphOrdering G).1 hc with ⟨v, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ |
    ⟨i, j, k, hij, hjk, hik, rfl⟩
  · refine (List.nodup_finRange n).filter _ |>.map ?_
    intro a b hab
    simpa using hab
  · simp [orderingAsymClause, hij.ne]
  · simp [orderingTotalClause, hij.ne]
  · simp [orderingTransClause, hij]

end CNF

end Cslib.Logic.PL
