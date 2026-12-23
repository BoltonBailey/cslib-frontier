/-
Copyright (c) 2026 Vincent Palma, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Pigeonhole.Graph
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.List.Sublists
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Subset cardinality formulas

For a bipartite graph `G : Fin m → Fin n → Bool`, the **subset cardinality formula** `SC(G)`
(`Cslib.Logic.PL.CNF.subsetCardinality G`) has a variable for every edge of `G`. It says that at
every left vertex at least half of the edges are true, and that at every right vertex at least half
of the edges are false: for a left vertex of degree `d` it has the clause `x_{e_1} ∨ … ∨ x_{e_k}`
for every choice of `k = ⌊d / 2⌋ + 1` of its edges, and for a right vertex the clauses
`¬x_{e_1} ∨ … ∨ ¬x_{e_k}`.

This is Definition 5.5 of Mikša and Nordström [MiksaNordstrom2024], stated there for a `4`-regular
bipartite graph with one extra edge, where every clause has three literals.

## Main definitions

* `Cslib.Logic.PL.CNF.subsetCardinality`: the formula `SC(G)`.
* `Cslib.Logic.PL.CNF.addEdge`: a bipartite graph with one more edge.

## Main results

* `Cslib.Logic.PL.CNF.mem_subsetCardinality`: the clauses of `SC(G)`.
* `Cslib.Logic.PL.CNF.not_satisfiable_subsetCardinality`: `SC(G)` is unsatisfiable when the sum of
  `⌊d / 2⌋` over the right degrees is less than the sum of `⌈d / 2⌉` over the left degrees, in
  particular for a regular graph of even degree with one extra edge
  (`Cslib.Logic.PL.CNF.not_satisfiable_subsetCardinality_addEdge`).

## References

* [M. Mikša, J. Nordström, *A generalized method for proving polynomial calculus degree lower
  bounds*][MiksaNordstrom2024], Section 5, Definition 5.5
-/

public section

namespace Cslib.Logic.PL.CNF

open Finset

variable {m n : ℕ}

/-- The right vertices adjacent to the left vertex `u`, in increasing order. -/
@[expose] def leftNeighbors (G : Fin m → Fin n → Bool) (u : Fin m) : List (Fin n) :=
  (List.finRange n).filter (G u ·)

/-- The left vertices adjacent to the right vertex `v`, in increasing order. -/
@[expose] def rightNeighbors (G : Fin m → Fin n → Bool) (v : Fin n) : List (Fin m) :=
  (List.finRange m).filter (G · v)

/-- The clause with a negative literal for every edge of `G` among the pairs of `l`. -/
@[expose] def negativeEdgeClause (G : Fin m → Fin n → Bool) (l : List (Fin m × Fin n)) :
    Clause {e : Fin m × Fin n // G e.1 e.2 = true} :=
  l.filterMap fun e => if h : G e.1 e.2 = true then some (⟨e, h⟩, false) else none

/-- The **subset cardinality formula** `SC(G)`
[Mikša and Nordström, Definition 5.5][MiksaNordstrom2024]: at every left vertex of degree `d` some
edge is true among any `⌊d / 2⌋ + 1` of them, and at every right vertex of degree `d` some edge is
false among any `⌊d / 2⌋ + 1` of them. -/
@[expose] def subsetCardinality (G : Fin m → Fin n → Bool) :
    CNF {e : Fin m × Fin n // G e.1 e.2 = true} :=
  ((List.finRange m).flatMap fun u =>
      (List.sublistsLen ((leftNeighbors G u).length / 2 + 1) (leftNeighbors G u)).map fun S =>
        edgeClause G (S.map fun v => (u, v))) ++
    (List.finRange n).flatMap fun v =>
      (List.sublistsLen ((rightNeighbors G v).length / 2 + 1) (rightNeighbors G v)).map fun T =>
        negativeEdgeClause G (T.map fun u => (u, v))

variable {G : Fin m → Fin n → Bool}

@[simp] theorem mem_leftNeighbors {u : Fin m} {v : Fin n} :
    v ∈ leftNeighbors G u ↔ G u v = true := by
  simp [leftNeighbors]

@[simp] theorem mem_rightNeighbors {u : Fin m} {v : Fin n} :
    u ∈ rightNeighbors G v ↔ G u v = true := by
  simp [rightNeighbors]

theorem nodup_leftNeighbors (u : Fin m) : (leftNeighbors G u).Nodup :=
  (List.nodup_finRange n).filter _

theorem nodup_rightNeighbors (v : Fin n) : (rightNeighbors G v).Nodup :=
  (List.nodup_finRange m).filter _

/-- The number of neighbours of a left vertex is its degree. -/
theorem length_leftNeighbors (u : Fin m) : (leftNeighbors G u).length = #{v | G u v = true} := by
  rw [← List.toFinset_card_of_nodup (nodup_leftNeighbors u)]
  congr 1
  ext v
  simp

/-- The number of neighbours of a right vertex is its degree. -/
theorem length_rightNeighbors (v : Fin n) :
    (rightNeighbors G v).length = #{u | G u v = true} := by
  rw [← List.toFinset_card_of_nodup (nodup_rightNeighbors v)]
  congr 1
  ext u
  simp

/-- The clauses of `SC(G)`: a positive clause on `⌊d / 2⌋ + 1` edges of a left vertex of degree
`d`, or a negative clause on `⌊d / 2⌋ + 1` edges of a right vertex of degree `d`. -/
theorem mem_subsetCardinality {c : Clause {e : Fin m × Fin n // G e.1 e.2 = true}} :
    c ∈ subsetCardinality G ↔
      (∃ u, ∃ S : List (Fin n), S.Sublist (leftNeighbors G u) ∧
        S.length = (leftNeighbors G u).length / 2 + 1 ∧
        c = edgeClause G (S.map fun v => (u, v))) ∨
      ∃ v, ∃ T : List (Fin m), T.Sublist (rightNeighbors G v) ∧
        T.length = (rightNeighbors G v).length / 2 + 1 ∧
        c = negativeEdgeClause G (T.map fun u => (u, v)) := by
  simp only [subsetCardinality, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_map, List.mem_sublistsLen, and_assoc, eq_comm (a := c)]

/-- `negativeEdgeClause G l` holds under `σ` iff some edge of `G` among the pairs of `l` is
`false`. -/
theorem eval_negativeEdgeClause (σ : {e : Fin m × Fin n // G e.1 e.2 = true} → Bool)
    (l : List (Fin m × Fin n)) :
    (negativeEdgeClause G l).eval σ = true ↔
      ∃ e ∈ l, ∃ h : G e.1 e.2 = true, σ ⟨e, h⟩ = false := by
  simp only [negativeEdgeClause, Clause.eval_eq_true_iff, List.mem_filterMap]
  constructor
  · rintro ⟨lit, ⟨e, he, hlit⟩, hl⟩
    split_ifs at hlit with hG
    obtain rfl := Option.some.inj hlit
    exact ⟨e, he, hG, hl⟩
  · rintro ⟨e, he, hG, hσ⟩
    exact ⟨(⟨e, hG⟩, false), ⟨e, he, by simp [hG]⟩, hσ⟩

/-- A list of `d` vertices of which every `⌊d / 2⌋ + 1` contain one with property `p` has at least
`⌈d / 2⌉` vertices with property `p`. -/
private theorem le_length_filter_of_forall_sublistsLen {α : Type*} {l : List α} {p : α → Bool}
    (h : ∀ S : List α, S.Sublist l → S.length = l.length / 2 + 1 → ∃ a ∈ S, p a = true) :
    (l.length + 1) / 2 ≤ (l.filter p).length := by
  by_contra hlt
  rw [not_le] at hlt
  have hsplit := List.length_eq_length_filter_add (l := l) p
  have hbad : l.length / 2 + 1 ≤ (l.filter fun a => !p a).length := by omega
  have hsub : ((l.filter fun a => !p a).take (l.length / 2 + 1)).Sublist l :=
    (List.take_sublist _ _).trans List.filter_sublist
  obtain ⟨a, ha, hpa⟩ := h _ hsub (List.length_take_of_le hbad)
  have := (List.mem_filter.1 (List.mem_of_mem_take ha)).2
  simp [hpa] at this

/-- **`SC(G)` is unsatisfiable by counting** when the right vertices allow fewer true edges than
the left vertices require: `∑_v ⌊d_v / 2⌋ < ∑_u ⌈d_u / 2⌉`. -/
theorem not_satisfiable_subsetCardinality
    (h : ∑ v, #{u | G u v = true} / 2 < ∑ u, (#{v | G u v = true} + 1) / 2) :
    ¬ (subsetCardinality G).Satisfiable := by
  rintro ⟨σ, hσ⟩
  rw [eval_eq_true_iff] at hσ
  -- the true edges, as a set of pairs
  set τ := extendByFalse G σ with hτ
  have hleft : ∀ u, (#{v | G u v = true} + 1) / 2 ≤ #{v | τ (u, v) = true} := by
    intro u
    have key := le_length_filter_of_forall_sublistsLen (l := leftNeighbors G u)
      (p := fun v => τ (u, v)) fun S hS hlen => by
      have := hσ _ (mem_subsetCardinality.2 (.inl ⟨u, S, hS, hlen, rfl⟩))
      obtain ⟨e, he, hG, hval⟩ := (eval_edgeClause G σ _).1 this
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 he
      exact ⟨v, hv, by simp [hτ, extendByFalse, hG, hval]⟩
    rw [length_leftNeighbors] at key
    refine key.trans ((List.toFinset_card_of_nodup
      ((nodup_leftNeighbors u).filter _)).symm.trans_le (card_le_card fun v hv => ?_))
    simpa using (List.mem_filter.1 (List.mem_toFinset.1 hv)).2
  have hright : ∀ v, #{u | τ (u, v) = true} ≤ #{u | G u v = true} / 2 := by
    intro v
    have key := le_length_filter_of_forall_sublistsLen (l := rightNeighbors G v)
      (p := fun u => !τ (u, v)) fun T hT hlen => by
      have := hσ _ (mem_subsetCardinality.2 (.inr ⟨v, T, hT, hlen, rfl⟩))
      obtain ⟨e, he, hG, hval⟩ := (eval_negativeEdgeClause σ _).1 this
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
      exact ⟨u, hu, by simp [hτ, extendByFalse, hG, hval]⟩
    rw [length_rightNeighbors] at key
    set F := ((rightNeighbors G v).filter fun u => !τ (u, v)).toFinset with hF
    have hFcard : #F = ((rightNeighbors G v).filter fun u => !τ (u, v)).length :=
      List.toFinset_card_of_nodup ((nodup_rightNeighbors v).filter _)
    set T := (univ.filter fun u => τ (u, v) = true) with hTdef
    have hdisj : Disjoint F T := by
      refine Finset.disjoint_left.2 fun u hu hu' => ?_
      have h1 := (List.mem_filter.1 (List.mem_toFinset.1 hu)).2
      simp [(mem_filter.1 hu').2] at h1
    have hsub : F ∪ T ⊆ univ.filter fun u => G u v = true := by
      intro u hu
      rcases mem_union.1 hu with hu | hu
      · simpa using (List.mem_filter.1 (List.mem_toFinset.1 hu)).1
      · have hval := (mem_filter.1 hu).2
        simp only [hτ, extendByFalse] at hval
        split_ifs at hval with hG
        simpa using hG
    have := card_le_card hsub
    rw [card_union_of_disjoint hdisj, hFcard] at this
    omega
  have hcount : ∑ u, #{v | τ (u, v) = true} = ∑ v, #{u | τ (u, v) = true} := by
    simp only [card_filter]
    exact sum_comm
  have h1 := sum_le_sum fun u (_ : u ∈ (univ : Finset (Fin m))) => hleft u
  have h2 := sum_le_sum fun v (_ : v ∈ (univ : Finset (Fin n))) => hright v
  omega

/-- `negativeEdgeClause G l` has no repeated literal when `l` has no repeated pair. -/
theorem nodup_negativeEdgeClause {l : List (Fin m × Fin n)} (hl : l.Nodup) :
    (negativeEdgeClause G l).Nodup := by
  refine hl.filterMap ?_
  intro e e' lit he he'
  by_cases h : G e.1 e.2 = true <;> by_cases h' : G e'.1 e'.2 = true
  · simp only [h, h', dite_true, Option.mem_def, Option.some.injEq] at he he'
    simpa using he.trans he'.symm
  all_goals simp_all [Option.mem_def]

/-- No clause of `SC(G)` repeats a literal. -/
theorem nodup_of_mem_subsetCardinality {c : Clause {e : Fin m × Fin n // G e.1 e.2 = true}}
    (hc : c ∈ subsetCardinality G) : c.Nodup := by
  rcases mem_subsetCardinality.1 hc with ⟨u, S, hS, -, rfl⟩ | ⟨v, T, hT, -, rfl⟩
  · exact nodup_edgeClause G (((nodup_leftNeighbors u).sublist hS).map fun a b h => by
      simpa using h)
  · exact nodup_negativeEdgeClause (((nodup_rightNeighbors v).sublist hT).map fun a b h => by
      simpa using h)

/-- The graph `G` with the edge `(u₀, v₀)` added. -/
@[expose] def addEdge (G : Fin m → Fin n → Bool) (u₀ : Fin m) (v₀ : Fin n) :
    Fin m → Fin n → Bool :=
  fun u v => G u v || decide (u = u₀ ∧ v = v₀)

theorem addEdge_eq_true {u₀ u : Fin m} {v₀ v : Fin n} :
    addEdge G u₀ v₀ u v = true ↔ G u v = true ∨ u = u₀ ∧ v = v₀ := by
  simp [addEdge]

/-- Adding a missing edge raises the degree of its left end by one and no other left degree. -/
theorem card_addEdge_left {u₀ : Fin m} {v₀ : Fin n} (h₀ : G u₀ v₀ = false) (u : Fin m) :
    #{v | addEdge G u₀ v₀ u v = true} = #{v | G u v = true} + if u = u₀ then 1 else 0 := by
  split_ifs with h
  · subst h
    rw [show (univ.filter fun v => addEdge G u v₀ u v = true) =
        insert v₀ (univ.filter fun v => G u v = true) by
      ext v
      simp [addEdge_eq_true, or_comm],
      card_insert_of_notMem (by simp [h₀])]
  · simp [addEdge, h]

/-- Adding a missing edge raises the degree of its right end by one and no other right degree. -/
theorem card_addEdge_right {u₀ : Fin m} {v₀ : Fin n} (h₀ : G u₀ v₀ = false) (v : Fin n) :
    #{u | addEdge G u₀ v₀ u v = true} = #{u | G u v = true} + if v = v₀ then 1 else 0 := by
  split_ifs with h
  · subst h
    rw [show (univ.filter fun u => addEdge G u₀ v u v = true) =
        insert u₀ (univ.filter fun u => G u v = true) by
      ext u
      simp [addEdge_eq_true, or_comm],
      card_insert_of_notMem (by simp [h₀])]
  · simp [addEdge, h]

/-- **`SC(G')` is unsatisfiable** for a `2 k`-regular bipartite graph `G` with one extra edge
[Mikša and Nordström, Section 5][MiksaNordstrom2024]: the left vertices require `n k + 1` true
edges and the right vertices allow only `n k`. -/
theorem not_satisfiable_subsetCardinality_addEdge {G : Fin n → Fin n → Bool} {k : ℕ}
    (hleft : ∀ u, #{v | G u v = true} = 2 * k) (hright : ∀ v, #{u | G u v = true} = 2 * k)
    {u₀ v₀ : Fin n} (h₀ : G u₀ v₀ = false) :
    ¬ (subsetCardinality (addEdge G u₀ v₀)).Satisfiable := by
  refine not_satisfiable_subsetCardinality ?_
  have hR : ∀ v, #{u | addEdge G u₀ v₀ u v = true} / 2 = k := fun v => by
    rw [card_addEdge_right h₀, hright]
    split_ifs <;> omega
  have hL : ∀ u, (#{v | addEdge G u₀ v₀ u v = true} + 1) / 2 = k + if u = u₀ then 1 else 0 :=
    fun u => by
      rw [card_addEdge_left h₀, hleft]
      split_ifs <;> omega
  simp only [hR, hL, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
  omega

end Cslib.Logic.PL.CNF
