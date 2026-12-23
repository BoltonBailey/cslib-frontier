/-
Copyright (c) 2026 Vincent Palma, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Pigeonhole.Graph

/-!
# The graph onto pigeonhole formula

For a bipartite graph `G : Fin m → Fin n → Bool` between `m` pigeons and `n` holes, the **graph
onto pigeonhole formula** `Onto-PHP(G)` (`Cslib.Logic.PL.CNF.graphOntoPigeonhole G`) is the graph
pigeonhole formula `PHP(G)` (`Cslib.Logic.PL.CNF.graphPigeonhole`) together with, for every hole
`v`, the **onto clause** saying that some pigeon adjacent to `v` sits in it. It has one variable
for each edge of `G`. For the complete graph it is the onto pigeonhole principle of [Mikša and
Nordström, §3.3, equations (3.7a), (3.7b), (3.7d)][MiksaNordstrom2024], and for a general graph it
is `Onto-PHP(G)` of their Section 5.

## Main definitions

* `Cslib.Logic.PL.CNF.graphOntoClause`: the onto clause of a hole.
* `Cslib.Logic.PL.CNF.graphOntoPigeonhole`: the formula `Onto-PHP(G)`.

## Main results

* `Cslib.Logic.PL.CNF.mem_graphOntoPigeonhole`: clause characterization of `Onto-PHP(G)`.
* `Cslib.Logic.PL.CNF.eval_graphOntoClause`: semantics of the onto clause.
* `Cslib.Logic.PL.CNF.not_satisfiable_graphOntoPigeonhole`: `Onto-PHP(G)` is unsatisfiable
  whenever there are more pigeons than holes.
* `Cslib.Logic.PL.CNF.nodup_of_mem_graphOntoPigeonhole`: the clauses of `Onto-PHP(G)` have no
  repeated literal.

## References

* [M. Mikša, J. Nordström, *A generalized method for proving polynomial calculus degree lower
  bounds*][MiksaNordstrom2024], Section 3.3 and Section 5
-/

@[expose] public section

namespace Cslib.Logic.PL.CNF

variable {m n : ℕ}

/-- The **onto clause** of hole `v` in `Onto-PHP(G)`: some pigeon adjacent to `v` sits in `v`. -/
def graphOntoClause (G : Fin m → Fin n → Bool) (v : Fin n) :
    Clause {e : Fin m × Fin n // G e.1 e.2 = true} :=
  edgeClause G ((List.finRange m).map fun u => (u, v))

/-- The **graph onto pigeonhole formula** `Onto-PHP(G)`: `PHP(G)` and the onto clause of every
hole. -/
def graphOntoPigeonhole (G : Fin m → Fin n → Bool) :
    CNF {e : Fin m × Fin n // G e.1 e.2 = true} :=
  graphPigeonhole G ++ (List.finRange n).map (graphOntoClause G)

/-- The clauses of `Onto-PHP(G)` are those of `PHP(G)` and the onto clauses. -/
theorem mem_graphOntoPigeonhole {G : Fin m → Fin n → Bool}
    {c : Clause {e : Fin m × Fin n // G e.1 e.2 = true}} :
    c ∈ graphOntoPigeonhole G ↔ c ∈ graphPigeonhole G ∨ ∃ v, c = graphOntoClause G v := by
  simp [graphOntoPigeonhole, eq_comm]

/-- `graphOntoClause G v` holds under `σ` iff some pigeon adjacent to `v` sits in `v`. -/
@[simp] theorem eval_graphOntoClause (G : Fin m → Fin n → Bool)
    (σ : {e : Fin m × Fin n // G e.1 e.2 = true} → Bool) (v : Fin n) :
    (graphOntoClause G v).eval σ = true ↔ ∃ u, ∃ h : G u v = true, σ ⟨(u, v), h⟩ = true := by
  rw [graphOntoClause, eval_edgeClause]
  simp only [List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨e, ⟨u, rfl⟩, hG, hσ⟩
    exact ⟨u, hG, hσ⟩
  · rintro ⟨u, hG, hσ⟩
    exact ⟨(u, v), ⟨u, rfl⟩, hG, hσ⟩

/-- `Onto-PHP(G)` is unsatisfiable whenever there are more pigeons than holes. -/
theorem not_satisfiable_graphOntoPigeonhole (G : Fin m → Fin n → Bool) (h : n < m) :
    ¬ (graphOntoPigeonhole G).Satisfiable := by
  rintro ⟨σ, hσ⟩
  refine not_satisfiable_graphPigeonhole G h ⟨σ, ?_⟩
  rw [CNF.eval_eq_true_iff] at hσ ⊢
  exact fun c hc => hσ c (mem_graphOntoPigeonhole.2 (.inl hc))

/-- The onto clause of `v` has no repeated literal. -/
theorem nodup_graphOntoClause (G : Fin m → Fin n → Bool) (v : Fin n) :
    (graphOntoClause G v).Nodup :=
  nodup_edgeClause G ((List.nodup_finRange m).map fun _ _ h => (Prod.mk.inj h).1)

/-- Every clause of `Onto-PHP(G)` has no repeated literal. -/
theorem nodup_of_mem_graphOntoPigeonhole {G : Fin m → Fin n → Bool}
    {c : Clause {e : Fin m × Fin n // G e.1 e.2 = true}} (hc : c ∈ graphOntoPigeonhole G) :
    c.Nodup := by
  rcases mem_graphOntoPigeonhole.1 hc with h | ⟨v, rfl⟩
  · exact nodup_of_mem_graphPigeonhole h
  · exact nodup_graphOntoClause G v

end Cslib.Logic.PL.CNF
