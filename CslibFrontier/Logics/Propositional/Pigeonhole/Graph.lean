/-
Copyright (c) 2026 Olivia Daniels, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Pigeonhole
import Mathlib.Data.Fintype.Pigeonhole

/-!
# The graph pigeonhole formula

For a bipartite graph `G : Fin m → Fin n → Bool` between `m` pigeons and `n` holes, the
**graph pigeonhole formula** `PHP(G)` (`Cslib.Logic.PL.CNF.graphPigeonhole G`) has one variable for
each edge `e : {e : Fin m × Fin n // G e.1 e.2 = true}`. Its pigeon clauses say that every pigeon
sits in one of its neighbouring holes (`Cslib.Logic.PL.CNF.graphPigeonClause`), and its hole
clauses say that no two pigeons adjacent to the same hole both sit in it
(`Cslib.Logic.PL.CNF.graphHoleClause`).

Setting every non-edge variable of `PHP^m_n` (`Cslib.Logic.PL.CNF.pigeonhole`) to `false`
(`Cslib.Logic.PL.CNF.extendByFalse`) restricts `PHP^m_n` to `PHP(G)`: each pigeon clause becomes
the corresponding graph pigeon clause, each hole clause between two edges becomes the corresponding
graph hole clause, and every other hole clause becomes a tautology. This is the graph pigeonhole
formula of Section 7.2 of the ECCC preprint TR26-316
[AlekseevGryaznovItsyksonPitassiRobereTzameret2026].

## Main definitions

* `Cslib.Logic.PL.CNF.graphPigeonClause`, `Cslib.Logic.PL.CNF.graphHoleClause`: the pigeon and
  hole clauses of `PHP(G)`.
* `Cslib.Logic.PL.CNF.graphPigeonhole`: the graph pigeonhole formula `PHP(G)`.
* `Cslib.Logic.PL.CNF.extendByFalse`: extending an edge assignment by `false` on non-edges.

## Main results

* `Cslib.Logic.PL.CNF.mem_graphPigeonhole`: clause characterization of `PHP(G)`.
* `Cslib.Logic.PL.CNF.eval_graphPigeonhole_eq_true_iff`: semantics of `PHP(G)`.
* `Cslib.Logic.PL.CNF.not_satisfiable_graphPigeonhole`: `PHP(G)` is unsatisfiable whenever
  `n < m`.
* `Cslib.Logic.PL.CNF.eval_pigeonClause_extendByFalse`,
  `Cslib.Logic.PL.CNF.eval_holeClause_extendByFalse`,
  `Cslib.Logic.PL.CNF.eval_pigeonhole_extendByFalse`: restriction of `PHP^m_n` to `PHP(G)`.

## References

* [Y. Alekseev, S. Gryaznov, D. Itsykson, T. Pitassi, R. Robere, I. Tzameret, *Hard instances for
  strong semantic proof systems: CNFs for depth-four PC and deep instances for
  AC⁰[2]-Frege*][AlekseevGryaznovItsyksonPitassiRobereTzameret2026], Section 7.2
-/

@[expose] public section

namespace Cslib.Logic.PL.CNF

variable {m n : ℕ}

/-- The clause with a positive literal for every edge of `G` among the pairs of `l`, in the order
of `l` (the pairs that are not edges are skipped). The pigeon clauses and the onto clauses are
the cases of the pairs of one pigeon and of the pairs of one hole. -/
def edgeClause (G : Fin m → Fin n → Bool) (l : List (Fin m × Fin n)) :
    Clause {e : Fin m × Fin n // G e.1 e.2 = true} :=
  l.filterMap fun e => if h : G e.1 e.2 = true then some (⟨e, h⟩, true) else none

/-- `edgeClause G l` holds under `σ` iff some edge of `G` among the pairs of `l` is `true`. -/
theorem eval_edgeClause (G : Fin m → Fin n → Bool)
    (σ : {e : Fin m × Fin n // G e.1 e.2 = true} → Bool) (l : List (Fin m × Fin n)) :
    (edgeClause G l).eval σ = true ↔ ∃ e ∈ l, ∃ h : G e.1 e.2 = true, σ ⟨e, h⟩ = true := by
  simp only [edgeClause, Clause.eval_eq_true_iff, List.mem_filterMap]
  constructor
  · rintro ⟨lit, ⟨e, he, hlit⟩, hl⟩
    split_ifs at hlit with hG
    obtain rfl := Option.some.inj hlit
    exact ⟨e, he, hG, hl⟩
  · rintro ⟨e, he, hG, hσ⟩
    exact ⟨(⟨e, hG⟩, true), ⟨e, he, by simp [hG]⟩, hσ⟩

/-- `edgeClause G l` has no repeated literal when `l` has no repeated pair. -/
theorem nodup_edgeClause (G : Fin m → Fin n → Bool) {l : List (Fin m × Fin n)} (hl : l.Nodup) :
    (edgeClause G l).Nodup := by
  refine hl.filterMap ?_
  intro e e' lit he he'
  by_cases h : G e.1 e.2 = true <;> by_cases h' : G e'.1 e'.2 = true
  · simp only [h, h', dite_true, Option.mem_def, Option.some.injEq] at he he'
    simpa using he.trans he'.symm
  all_goals simp_all [Option.mem_def]

/-- The **pigeon clause** of pigeon `u` in `PHP(G)`: `u` sits in one of its neighbouring holes. -/
def graphPigeonClause (G : Fin m → Fin n → Bool) (u : Fin m) :
    Clause {e : Fin m × Fin n // G e.1 e.2 = true} :=
  edgeClause G ((List.finRange n).map fun v => (u, v))

/-- The pigeon clause of `u` lists the neighbouring holes of `u` in increasing order. -/
theorem graphPigeonClause_eq (G : Fin m → Fin n → Bool) (u : Fin m) :
    graphPigeonClause G u = (List.finRange n).filterMap fun v =>
      if h : G u v = true then some (⟨(u, v), h⟩, true) else none := by
  rw [graphPigeonClause, edgeClause, List.filterMap_map]
  rfl

/-- The **hole clause** of pigeons `u`, `u'` and hole `v` in `PHP(G)`: `u` and `u'` do not both
sit in `v`. -/
def graphHoleClause (G : Fin m → Fin n → Bool) (u u' : Fin m) (v : Fin n)
    (hu : G u v = true) (hu' : G u' v = true) :
    Clause {e : Fin m × Fin n // G e.1 e.2 = true} :=
  [(⟨(u, v), hu⟩, false), (⟨(u', v), hu'⟩, false)]

/-- The **graph pigeonhole formula** `PHP(G)` on the edges of `G : Fin m → Fin n → Bool`: every
pigeon sits in one of its neighbouring holes, and no two pigeons `u < u'` adjacent to a hole `v`
both sit in `v`. -/
def graphPigeonhole (G : Fin m → Fin n → Bool) :
    CNF {e : Fin m × Fin n // G e.1 e.2 = true} :=
  (List.finRange m).map (graphPigeonClause G) ++
    (List.finRange n).flatMap fun v => (List.finRange m).flatMap fun u =>
      ((List.finRange m).filter (u < ·)).filterMap fun u' =>
        if h : G u v = true ∧ G u' v = true then some (graphHoleClause G u u' v h.1 h.2)
        else none

/-- Extend an assignment on the edges of `G` to all pigeon–hole pairs by setting non-edges to
`false`. -/
def extendByFalse (G : Fin m → Fin n → Bool)
    (σ : {e : Fin m × Fin n // G e.1 e.2 = true} → Bool) (e : Fin m × Fin n) : Bool :=
  if h : G e.1 e.2 = true then σ ⟨e, h⟩ else false

/-- The clauses of `PHP(G)` are its pigeon clauses and its hole clauses on adjacent pairs. -/
theorem mem_graphPigeonhole {G : Fin m → Fin n → Bool}
    {c : Clause {e : Fin m × Fin n // G e.1 e.2 = true}} :
    c ∈ graphPigeonhole G ↔
      (∃ u, c = graphPigeonClause G u) ∨
        ∃ (u u' : Fin m) (v : Fin n) (hu : G u v = true) (hu' : G u' v = true),
          u < u' ∧ c = graphHoleClause G u u' v hu hu' := by
  simp only [graphPigeonhole, List.mem_append, List.mem_map, List.mem_finRange, true_and,
    List.mem_flatMap, List.mem_filterMap, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro (⟨u, rfl⟩ | ⟨v, u, u', huu', h⟩)
    · exact Or.inl ⟨u, rfl⟩
    · split_ifs at h with hG
      exact Or.inr ⟨u, u', v, hG.1, hG.2, huu', (Option.some.inj h).symm⟩
  · rintro (⟨u, rfl⟩ | ⟨u, u', v, hu, hu', huu', rfl⟩)
    · exact Or.inl ⟨u, rfl⟩
    · exact Or.inr ⟨v, u, u', huu', by simp [hu, hu']⟩

/-- `graphPigeonClause G u` holds under `σ` iff `u` sits in some neighbouring hole `v`. -/
@[simp] theorem eval_graphPigeonClause (G : Fin m → Fin n → Bool)
    (σ : {e : Fin m × Fin n // G e.1 e.2 = true} → Bool) (u : Fin m) :
    (graphPigeonClause G u).eval σ = true ↔ ∃ v, ∃ h : G u v = true, σ ⟨(u, v), h⟩ = true := by
  rw [graphPigeonClause, eval_edgeClause]
  simp only [List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨e, ⟨v, rfl⟩, hG, hσ⟩
    exact ⟨v, hG, hσ⟩
  · rintro ⟨v, hG, hσ⟩
    exact ⟨(u, v), ⟨v, rfl⟩, hG, hσ⟩

/-- The pigeon clause of `u` has no repeated literal. -/
theorem nodup_graphPigeonClause (G : Fin m → Fin n → Bool) (u : Fin m) :
    (graphPigeonClause G u).Nodup :=
  nodup_edgeClause G ((List.nodup_finRange n).map fun _ _ h => (Prod.mk.inj h).2)

/-- `graphHoleClause G u u' v hu hu'` holds under `σ` iff not both `(u, v)` and `(u', v)` are
`true`. -/
@[simp] theorem eval_graphHoleClause (G : Fin m → Fin n → Bool)
    (σ : {e : Fin m × Fin n // G e.1 e.2 = true} → Bool)
    (u u' : Fin m) (v : Fin n) (hu : G u v = true) (hu' : G u' v = true) :
    (graphHoleClause G u u' v hu hu').eval σ = true ↔
      σ ⟨(u, v), hu⟩ = false ∨ σ ⟨(u', v), hu'⟩ = false := by
  simp [graphHoleClause]

/-- Every clause of `PHP(G)` has no repeated literal. -/
theorem nodup_of_mem_graphPigeonhole {G : Fin m → Fin n → Bool}
    {c : Clause {e : Fin m × Fin n // G e.1 e.2 = true}} (hc : c ∈ graphPigeonhole G) :
    c.Nodup := by
  rcases mem_graphPigeonhole.1 hc with ⟨u, rfl⟩ | ⟨u, u', v, hu, hu', hlt, rfl⟩
  · exact nodup_graphPigeonClause G u
  · simp [graphHoleClause, hlt.ne]

/-- **Semantics of the graph pigeonhole formula**: `σ` satisfies `PHP(G)` iff every pigeon sits in
some neighbouring hole and no two pigeons share a hole. -/
theorem eval_graphPigeonhole_eq_true_iff (G : Fin m → Fin n → Bool)
    (σ : {e : Fin m × Fin n // G e.1 e.2 = true} → Bool) :
    (graphPigeonhole G).eval σ = true ↔
      (∀ u, ∃ v, ∃ h : G u v = true, σ ⟨(u, v), h⟩ = true) ∧
        ∀ u u' v (hu : G u v = true) (hu' : G u' v = true),
          σ ⟨(u, v), hu⟩ = true → σ ⟨(u', v), hu'⟩ = true → u = u' := by
  rw [eval_eq_true_iff]
  refine ⟨fun h => ⟨fun u => (eval_graphPigeonClause G σ u).1
      (h _ (mem_graphPigeonhole.2 (.inl ⟨u, rfl⟩))),
    fun u u' v hu hu' h1 h2 => by_contra fun hne => ?_⟩, ?_⟩
  · rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := (eval_graphHoleClause G σ u u' v hu hu').1
        (h _ (mem_graphPigeonhole.2 (.inr ⟨u, u', v, hu, hu', hlt, rfl⟩)))
      simp_all
    · have := (eval_graphHoleClause G σ u' u v hu' hu).1
        (h _ (mem_graphPigeonhole.2 (.inr ⟨u', u, v, hu', hu, hlt, rfl⟩)))
      simp_all
  · rintro ⟨hp, hh⟩ _ hc
    rcases mem_graphPigeonhole.1 hc with ⟨u, rfl⟩ | ⟨u, u', v, hu, hu', hlt, rfl⟩
    · exact (eval_graphPigeonClause G σ u).2 (hp u)
    · rw [eval_graphHoleClause]
      by_contra! h
      exact hlt.ne (hh u u' v hu hu' (by simpa using h.1) (by simpa using h.2))

/-- `PHP(G)` is unsatisfiable whenever there are more pigeons than holes. -/
theorem not_satisfiable_graphPigeonhole (G : Fin m → Fin n → Bool) (h : n < m) :
    ¬ (graphPigeonhole G).Satisfiable := by
  rintro ⟨σ, hσ⟩
  obtain ⟨hp, hh⟩ := (eval_graphPigeonhole_eq_true_iff G σ).1 hσ
  choose g hG hσg using hp
  obtain ⟨u, u', hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simpa using h)
  have hgu' : G u' (g u) = true := heq ▸ hG u'
  have hσu' : σ ⟨(u', g u), hgu'⟩ = true := by
    convert hσg u' using 2
    exact Subtype.ext (Prod.ext rfl heq)
  exact hne (hh u u' (g u) (hG u) hgu' (hσg u) hσu')

/-- Restricting the complete pigeon clause of `u` along `extendByFalse G` gives the graph pigeon
clause of `u`. -/
theorem eval_pigeonClause_extendByFalse (G : Fin m → Fin n → Bool)
    (σ : {e : Fin m × Fin n // G e.1 e.2 = true} → Bool) (u : Fin m) :
    (pigeonClause n u).eval (extendByFalse G σ) = (graphPigeonClause G u).eval σ := by
  rw [Bool.eq_iff_iff, eval_pigeonClause, eval_graphPigeonClause]
  constructor
  · rintro ⟨v, hv⟩
    simp only [extendByFalse] at hv
    split_ifs at hv with hG
    exact ⟨v, hG, hv⟩
  · rintro ⟨v, hG, hv⟩
    exact ⟨v, by simp [extendByFalse, hG, hv]⟩

/-- Restricting a complete hole clause along `extendByFalse G` gives the graph hole clause when
both edges are present, and `true` otherwise. -/
theorem eval_holeClause_extendByFalse (G : Fin m → Fin n → Bool)
    (σ : {e : Fin m × Fin n // G e.1 e.2 = true} → Bool) (u u' : Fin m) (v : Fin n) :
    (holeClause u u' v).eval (extendByFalse G σ) =
      if h : G u v = true ∧ G u' v = true then (graphHoleClause G u u' v h.1 h.2).eval σ
      else true := by
  split_ifs with h
  · rw [Bool.eq_iff_iff, eval_holeClause, eval_graphHoleClause]
    simp [extendByFalse, h.1, h.2]
  · rw [eval_holeClause]
    by_cases hu : G u v = true
    · have hu' : ¬ G u' v = true := fun h' => h ⟨hu, h'⟩
      simp [extendByFalse, hu']
    · simp [extendByFalse, hu]

/-- Restricting `PHP^m_n` along `extendByFalse G` has the same truth value as `PHP(G)`. -/
theorem eval_pigeonhole_extendByFalse (G : Fin m → Fin n → Bool)
    (σ : {e : Fin m × Fin n // G e.1 e.2 = true} → Bool) :
    (pigeonhole m n).eval (extendByFalse G σ) = (graphPigeonhole G).eval σ := by
  rw [Bool.eq_iff_iff, eval_pigeonhole_eq_true_iff, eval_graphPigeonhole_eq_true_iff]
  constructor
  · rintro ⟨hp, hh⟩
    refine ⟨fun u => ?_, fun u u' v hu hu' h1 h2 =>
      hh u u' v (by simp [extendByFalse, hu, h1]) (by simp [extendByFalse, hu', h2])⟩
    obtain ⟨v, hv⟩ := hp u
    simp only [extendByFalse] at hv
    split_ifs at hv with hG
    exact ⟨v, hG, hv⟩
  · rintro ⟨hp, hh⟩
    refine ⟨fun u => ?_, fun u u' v h1 h2 => ?_⟩
    · obtain ⟨v, hG, hv⟩ := hp u
      exact ⟨v, by simp [extendByFalse, hG, hv]⟩
    · simp only [extendByFalse] at h1 h2
      split_ifs at h1 with hu
      split_ifs at h2 with hu'
      exact hh u u' v hu hu' h1 h2

/-! ### Non-vacuity witness -/

/-- `PHP(I_2)` (a 2-matching between 2 pigeons and 2 holes) is satisfiable by the all-`true`
edge assignment. -/
private example : (graphPigeonhole (fun (u v : Fin 2) => decide (u = v))).Satisfiable := by
  refine ⟨fun _ => true, (eval_graphPigeonhole_eq_true_iff _ _).2 ⟨fun u => ⟨u, by simp, rfl⟩, ?_⟩⟩
  intro u u' v hu hu' _ _
  simp only [decide_eq_true_eq] at hu hu'
  exact hu.trans hu'.symm

end Cslib.Logic.PL.CNF
