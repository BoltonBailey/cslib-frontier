/-
Copyright (c) 2026 Vincent Palma, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Pigeonhole.Graph

/-!
# The graph functional pigeonhole formula

For a bipartite graph `G : Fin m → Fin n → Bool` between `m` pigeons and `n` holes, the **graph
functional pigeonhole formula** `FPHP(G)` (`Cslib.Logic.PL.CNF.graphFunctionalPigeonhole G`) is the
graph pigeonhole formula `PHP(G)` (`Cslib.Logic.PL.CNF.graphPigeonhole`) together with the
functionality clauses `¬x_{u,v} ∨ ¬x_{u,v'}` for every pigeon `u` and every two distinct holes
`v`, `v'` adjacent to it. It has one variable for each edge of `G`. For the complete graph it is
the functional pigeonhole principle `FPHP^m_n` of [Mikša and Nordström, §3.3, equations
(3.7a–c)][MiksaNordstrom2024], and for a general graph it is `FPHP(G)` of their Section 5.

## Main definitions

* `Cslib.Logic.PL.CNF.graphFunctionalClause`: the functionality clause of a pigeon and two holes.
* `Cslib.Logic.PL.CNF.graphFunctionalPigeonhole`: the formula `FPHP(G)`.

## Main results

* `Cslib.Logic.PL.CNF.mem_graphFunctionalPigeonhole`: clause characterization of `FPHP(G)`.
* `Cslib.Logic.PL.CNF.eval_graphFunctionalPigeonhole_eq_true_iff`: semantics of `FPHP(G)`: a
  satisfying assignment sends each pigeon to exactly one neighbouring hole, injectively.
* `Cslib.Logic.PL.CNF.not_satisfiable_graphFunctionalPigeonhole`: `FPHP(G)` is unsatisfiable
  whenever there are more pigeons than holes.
* `Cslib.Logic.PL.CNF.length_le_of_mem_graphFunctionalPigeonhole`,
  `Cslib.Logic.PL.CNF.nodup_of_mem_graphFunctionalPigeonhole`: its clauses have at most
  `max d 2` literals, `d` being the largest number of neighbours of a pigeon, and no repeated
  literal.

## References

* [M. Mikša, J. Nordström, *A generalized method for proving polynomial calculus degree lower
  bounds*][MiksaNordstrom2024], Section 3.3 and Section 5
-/

@[expose] public section

namespace Cslib.Logic.PL.CNF

open Finset

variable {m n : ℕ}

/-- The **functionality clause** of pigeon `u` and holes `v`, `v'` in `FPHP(G)`: `u` does not sit
in both `v` and `v'`. -/
def graphFunctionalClause (G : Fin m → Fin n → Bool) (u : Fin m) (v v' : Fin n)
    (hv : G u v = true) (hv' : G u v' = true) :
    Clause {e : Fin m × Fin n // G e.1 e.2 = true} :=
  [(⟨(u, v), hv⟩, false), (⟨(u, v'), hv'⟩, false)]

/-- The **graph functional pigeonhole formula** `FPHP(G)` on the edges of
`G : Fin m → Fin n → Bool`: the clauses of `PHP(G)`, and for every pigeon `u` and holes `v < v'`
adjacent to it, a clause saying that `u` does not sit in both. -/
def graphFunctionalPigeonhole (G : Fin m → Fin n → Bool) :
    CNF {e : Fin m × Fin n // G e.1 e.2 = true} :=
  graphPigeonhole G ++ (List.finRange m).flatMap fun u => (List.finRange n).flatMap fun v =>
    ((List.finRange n).filter (v < ·)).filterMap fun v' =>
      if h : G u v = true ∧ G u v' = true then some (graphFunctionalClause G u v v' h.1 h.2)
      else none

/-- The clauses of `FPHP(G)` are those of `PHP(G)` and the functionality clauses of increasing
pairs of neighbouring holes. -/
theorem mem_graphFunctionalPigeonhole {G : Fin m → Fin n → Bool}
    {c : Clause {e : Fin m × Fin n // G e.1 e.2 = true}} :
    c ∈ graphFunctionalPigeonhole G ↔ c ∈ graphPigeonhole G ∨
      ∃ (u : Fin m) (v v' : Fin n) (hv : G u v = true) (hv' : G u v' = true),
        v < v' ∧ c = graphFunctionalClause G u v v' hv hv' := by
  simp only [graphFunctionalPigeonhole, List.mem_append, List.mem_flatMap, List.mem_finRange,
    true_and, List.mem_filterMap, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨u, v, v', hlt, h⟩)
    · exact Or.inl h
    · split_ifs at h with hG
      exact Or.inr ⟨u, v, v', hG.1, hG.2, hlt, (Option.some.inj h).symm⟩
  · rintro (h | ⟨u, v, v', hv, hv', hlt, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨u, v, v', hlt, by simp [hv, hv']⟩

/-- `graphFunctionalClause G u v v' hv hv'` holds under `σ` iff `u` is not in both `v` and `v'`. -/
@[simp] theorem eval_graphFunctionalClause (G : Fin m → Fin n → Bool)
    (σ : {e : Fin m × Fin n // G e.1 e.2 = true} → Bool) (u : Fin m) (v v' : Fin n)
    (hv : G u v = true) (hv' : G u v' = true) :
    (graphFunctionalClause G u v v' hv hv').eval σ = true ↔
      σ ⟨(u, v), hv⟩ = false ∨ σ ⟨(u, v'), hv'⟩ = false := by
  simp [graphFunctionalClause]

/-- **Semantics of the graph functional pigeonhole formula**: `σ` satisfies `FPHP(G)` iff it
satisfies `PHP(G)` and no pigeon sits in two holes. -/
theorem eval_graphFunctionalPigeonhole_eq_true_iff (G : Fin m → Fin n → Bool)
    (σ : {e : Fin m × Fin n // G e.1 e.2 = true} → Bool) :
    (graphFunctionalPigeonhole G).eval σ = true ↔
      (graphPigeonhole G).eval σ = true ∧
        ∀ u v v' (hv : G u v = true) (hv' : G u v' = true),
          σ ⟨(u, v), hv⟩ = true → σ ⟨(u, v'), hv'⟩ = true → v = v' := by
  rw [eval_eq_true_iff, eval_eq_true_iff]
  refine ⟨fun h => ⟨fun c hc => h c (mem_graphFunctionalPigeonhole.2 (.inl hc)),
    fun u v v' hv hv' h1 h2 => by_contra fun hne => ?_⟩, ?_⟩
  · rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := (eval_graphFunctionalClause G σ u v v' hv hv').1
        (h _ (mem_graphFunctionalPigeonhole.2 (.inr ⟨u, v, v', hv, hv', hlt, rfl⟩)))
      simp_all
    · have := (eval_graphFunctionalClause G σ u v' v hv' hv).1
        (h _ (mem_graphFunctionalPigeonhole.2 (.inr ⟨u, v', v, hv', hv, hlt, rfl⟩)))
      simp_all
  · rintro ⟨hp, hf⟩ c hc
    rcases mem_graphFunctionalPigeonhole.1 hc with h | ⟨u, v, v', hv, hv', hlt, rfl⟩
    · exact hp c h
    · rw [eval_graphFunctionalClause]
      by_contra! h
      exact hlt.ne (hf u v v' hv hv' (by simpa using h.1) (by simpa using h.2))

/-- `FPHP(G)` is unsatisfiable whenever there are more pigeons than holes. -/
theorem not_satisfiable_graphFunctionalPigeonhole (G : Fin m → Fin n → Bool) (h : n < m) :
    ¬ (graphFunctionalPigeonhole G).Satisfiable := by
  rintro ⟨σ, hσ⟩
  exact not_satisfiable_graphPigeonhole G h
    ⟨σ, ((eval_graphFunctionalPigeonhole_eq_true_iff G σ).1 hσ).1⟩

/-! ### Clause lengths and duplicates -/

/-- The pigeon clause of `u` has one literal for each neighbouring hole. -/
theorem length_graphPigeonClause (G : Fin m → Fin n → Bool) (u : Fin m) :
    (graphPigeonClause G u).length = #{v | G u v = true} := by
  rw [graphPigeonClause, List.length_filterMap_eq_countP, List.countP_eq_length_filter,
    Finset.card_def, Finset.filter_val, Fin.univ_def]
  simp only [Multiset.filter_coe, Multiset.coe_card]
  congr 1
  refine List.filter_congr fun v _ => ?_
  by_cases h : G u v = true <;> simp [h]

/-- The pigeon clause of `u` has no repeated literal. -/
theorem nodup_graphPigeonClause (G : Fin m → Fin n → Bool) (u : Fin m) :
    (graphPigeonClause G u).Nodup := by
  refine (List.nodup_finRange n).filterMap ?_
  intro v v' l hv hv'
  by_cases h : G u v = true <;> by_cases h' : G u v' = true
  · simp only [h, h', dite_true, Option.mem_def, Option.some.injEq] at hv hv'
    simpa using hv.trans hv'.symm
  all_goals simp_all [Option.mem_def]

/-- Every clause of `FPHP(G)` has no repeated literal. -/
theorem nodup_of_mem_graphFunctionalPigeonhole {G : Fin m → Fin n → Bool}
    {c : Clause {e : Fin m × Fin n // G e.1 e.2 = true}} (hc : c ∈ graphFunctionalPigeonhole G) :
    c.Nodup := by
  rcases mem_graphFunctionalPigeonhole.1 hc with h | ⟨u, v, v', hv, hv', hlt, rfl⟩
  · rcases mem_graphPigeonhole.1 h with ⟨u, rfl⟩ | ⟨u, u', v, hu, hu', hlt, rfl⟩
    · exact nodup_graphPigeonClause G u
    · simp [graphHoleClause, hlt.ne]
  · simp [graphFunctionalClause, hlt.ne]

/-- The clauses of `FPHP(G)` have at most `max d 2` literals when every pigeon has at most `d`
neighbouring holes. -/
theorem length_le_of_mem_graphFunctionalPigeonhole {G : Fin m → Fin n → Bool} {d : ℕ}
    (hdeg : ∀ u, #{v | G u v = true} ≤ d)
    {c : Clause {e : Fin m × Fin n // G e.1 e.2 = true}} (hc : c ∈ graphFunctionalPigeonhole G) :
    c.length ≤ max d 2 := by
  rcases mem_graphFunctionalPigeonhole.1 hc with h | ⟨u, v, v', hv, hv', hlt, rfl⟩
  · rcases mem_graphPigeonhole.1 h with ⟨u, rfl⟩ | ⟨u, u', v, hu, hu', hlt, rfl⟩
    · rw [length_graphPigeonClause]
      exact (hdeg u).trans (le_max_left _ _)
    · simp [graphHoleClause]
  · simp [graphFunctionalClause]

/-! ### Non-vacuity witness -/

/-- `FPHP(I_2)` (a 2-matching between 2 pigeons and 2 holes) is satisfiable by the all-`true`
edge assignment. -/
private example :
    (graphFunctionalPigeonhole (fun (u v : Fin 2) => decide (u = v))).Satisfiable := by
  refine ⟨fun _ => true, (eval_graphFunctionalPigeonhole_eq_true_iff _ _).2
    ⟨(eval_graphPigeonhole_eq_true_iff _ _).2 ⟨fun u => ⟨u, by simp, rfl⟩, ?_⟩, ?_⟩⟩
  · intro u u' v hu hu' _ _
    simp only [decide_eq_true_eq] at hu hu'
    exact hu.trans hu'.symm
  · intro u v v' hv hv' _ _
    simp only [decide_eq_true_eq] at hv hv'
    exact hv.symm.trans hv'

end Cslib.Logic.PL.CNF
