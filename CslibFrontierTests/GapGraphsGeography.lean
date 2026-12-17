/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module

import CslibFrontier.Computability.Complexity.Classes.Space.GeneralizedGeography
import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.AnyEndpoints
import CslibFrontier.Computability.PCP.Approximation.GapLin
import CslibFrontier.Computability.PCP.Approximation.IndependentSet
import CslibFrontier.Computability.PCP.Approximation.MaxCSP.UpperBounds

/-!
# Tests: inapproximability of graph problems, and Generalized Geography

Minimization gap problems on a concrete objective; the values of small graphs; yes- and
no-instances of the gap problems of MAX-E3SAT, maximum independent set, maximum clique and minimum
vertex cover at the constants of the hardness theorems, so that their NP-hardness statements are not
vacuous. Small instances of Generalized Geography won and lost by the first player, including
undeclared targets and revisits; members and non-members of `TQBFCNF`, including a formula with a
free variable, and their images under the reduction to Generalized Geography.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.GapGraphsGeography

open Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Minimization gap problems -/

/-- The gap problem of the identity objective on natural numbers, between `1` and `3`. -/
private noncomputable def gapNat : PromiseProblem ℕ :=
  PromiseProblem.gapMin (fun n => (n : ℝ)) (fun _ => 1) (fun _ => 3)

/-- Yes-, no-, and out-of-promise instances of `gapNat` and threshold-equality boundary. -/
example :
    (0 : ℕ) ∈ gapNat.yes ∧
    (5 : ℕ) ∈ gapNat.no ∧
    (2 : ℕ) ∉ gapNat.yes ∧
    (2 : ℕ) ∉ gapNat.no ∧
    (0 : ℕ) ∉ (PromiseProblem.gapMin (fun _ => (7 : ℝ)) (fun n : ℕ => (n : ℝ))
      (fun n : ℕ => 2 * (n : ℝ))).no := by
  norm_num [gapNat]

/-! ### Values of graphs -/

/-- Independence number, vertex cover number, and complement clique number on small graphs. -/
example :
    1 ≤ Graph.indepNum ⟨[0], []⟩ ∧
    Graph.indepNum ⟨[], []⟩ = 0 ∧
    Graph.vertexCoverNum ⟨[], []⟩ = 0 ∧
    (Graph.compl ⟨[0], []⟩).cliqueNum = Graph.indepNum ⟨[0], []⟩ := by
  have h := Graph.indepNum_le_card ⟨[], []⟩
  simp only [List.toFinset_nil, Finset.card_empty, Nat.le_zero] at h
  exact ⟨Graph.le_indepNum_iff.2 ⟨{⟨0, by simp⟩}, by simp, rfl⟩,
    h, by rw [Graph.vertexCoverNum_eq_card_sub_indepNum, h]; rfl,
    Graph.cliqueNum_compl ⟨[0], []⟩⟩

/-! ### Yes- and no-instances at the constants of the hardness theorems -/

private noncomputable abbrev s₀ : ℝ := 1 - 1 / (3 * 2 ^ 77)

/-- A satisfiable formula with three literals in its clause. -/
private def satFormula : CNF ℕ := [[(0, true), (0, true), (0, true)]]

private theorem satFormula_mem_yes : satFormula ∈ (GapExactThreeSAT s₀).yes := by
  rw [yes_GapExactThreeSAT]
  refine ⟨fun c hc => by simp [satFormula] at hc; simp [hc], fun _ => true, ?_⟩
  simp [satFormula]

private theorem contradiction_mem_no :
    GapExactThreeSAT.contradiction ∈ (GapExactThreeSAT s₀).no := by
  rw [mem_no_GapExactThreeSAT (by norm_num), GapExactThreeSAT.unsatVal_contradiction]
  refine ⟨fun c hc => ?_, by norm_num⟩
  simp only [GapExactThreeSAT.contradiction, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> rfl

/-- A reduction of promise problems carries yes- and no-instances. -/
private theorem nonempty_of_polyTimeReducible {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {X : PromiseProblem α} {Y : PromiseProblem β}
    (h : PromiseProblem.PolyTimeReducible encA encB X Y) {a b : α} (ha : a ∈ X.yes)
    (hb : b ∈ X.no) : (∃ y, y ∈ Y.yes) ∧ ∃ y, y ∈ Y.no :=
  let ⟨f, _, hyes, hno⟩ := h
  ⟨⟨f a, hyes ha⟩, ⟨f b, hno hb⟩⟩

/-- Yes- and no-instances for `GapThreeSAT`, `GapIndependentSet`, `GapClique`, and
`GapVertexCover`. -/
example :
    satFormula ∈ (GapThreeSAT s₀).yes ∧
    GapExactThreeSAT.contradiction ∈ (GapThreeSAT s₀).no ∧
    ((∃ x, x ∈ (GapIndependentSet s₀).yes) ∧ ∃ x, x ∈ (GapIndependentSet s₀).no) ∧
    ((∃ x, x ∈ (GapClique s₀).yes) ∧ ∃ x, x ∈ (GapClique s₀).no) ∧
    ((∃ x, x ∈ (GapVertexCover (1 + 1 / (3 * 2 ^ 78))).yes) ∧
      ∃ x, x ∈ (GapVertexCover (1 + 1 / (3 * 2 ^ 78))).no) := by
  refine ⟨satFormula_mem_yes.1, contradiction_mem_no.1,
    nonempty_of_polyTimeReducible (polyTimeReducible_GapThreeSAT_GapIndependentSet (by norm_num))
      satFormula_mem_yes.1 contradiction_mem_no.1,
    nonempty_of_polyTimeReducible ((polyTimeReducible_GapThreeSAT_GapIndependentSet
      (by norm_num)).trans polyTimeReducible_GapIndependentSet_GapClique)
      satFormula_mem_yes.1 contradiction_mem_no.1, ?_⟩
  have h := polyTimeReducible_GapExactThreeSAT_GapVertexCover (s := s₀) (by norm_num)
  rw [show (1 + (1 - s₀) / 2 : ℝ) = 1 + 1 / (3 * 2 ^ 78) by norm_num] at h
  exact nonempty_of_polyTimeReducible h satFormula_mem_yes contradiction_mem_no

-- A budget exceeding the vertex count is legal for the gap yes-case.
example : (⟨⟨[], []⟩, 1⟩ : VertexCoverInstance) ∈ (GapVertexCover 2).yes ∧
    (⟨⟨[], []⟩, 1⟩ : VertexCoverInstance) ∉ VertexCover := by
  constructor
  · rw [mem_yes_GapVertexCover_iff, mem_VertexCover_iff_mk]
    exact ⟨∅, by simp, by simp, by simp⟩
  · intro h
    have := (mem_VertexCover_iff_exists_card_le_mk.mp h).1
    simp at this

-- A positive optimum at budget zero is neither yes nor no.
example : (⟨⟨[0, 1], [(0, 1)]⟩, 0⟩ : VertexCoverInstance) ∉ (GapVertexCover 2).yes ∧
    (⟨⟨[0, 1], [(0, 1)]⟩, 0⟩ : VertexCoverInstance) ∉ (GapVertexCover 2).no := by
  constructor
  · intro h
    rw [mem_yes_GapVertexCover_iff, mem_VertexCover_iff_mk] at h
    obtain ⟨S, _, hcover, hsize⟩ := h
    have hzero : S = ∅ := Finset.card_eq_zero.mp (by simpa using hsize)
    have := hcover 0 (by simp) 1 (by simp) (Graph.toSimpleGraph_adj.mpr (by simp))
    simp [hzero] at this
  · norm_num [GapVertexCover, PromiseProblem.mem_no_gapMin]

/-! ### Generalized Geography -/

/-- With one arc from the start, the first player moves and the second player is stuck. -/
example : (⟨⟨[0, 1], [(0, 1)]⟩, 0⟩ : GeneralizedGeographyInstance) ∈ GeneralizedGeography := by
  rw [mem_GeneralizedGeography, Graph.geographyWins_iff]
  refine ⟨1, by simp, by simp, by simp, ?_⟩
  rw [Graph.geographyWins_iff]
  simp

-- Declaring an omitted start preserves a winning game.
example : (⟨⟨[1], [(0, 1)]⟩, 0⟩ : GeneralizedGeographyInstance) ∈ GeneralizedGeography := by
  rw [mem_GeneralizedGeography, Graph.geographyWins_cons_visited _ 0 (vis := [0]) (by simp),
    Graph.geographyWins_iff]
  refine ⟨1, by simp, by simp, by simp, ?_⟩
  rw [Graph.geographyWins_iff]
  simp

/-- On a path of two arcs, the second player makes the last move. -/
example :
    (⟨⟨[0, 1, 2], [(0, 1), (1, 2)]⟩, 0⟩ : GeneralizedGeographyInstance) ∉
      GeneralizedGeography := by
  rw [mem_GeneralizedGeography, Graph.not_geographyWins_iff]
  intro w hw _ _
  obtain rfl : w = 1 := by simpa using hw
  rw [Graph.geographyWins_iff]
  refine ⟨2, by simp, by simp, by simp, ?_⟩
  rw [Graph.geographyWins_iff]
  simp

/-- An arc to an undeclared vertex is not a move. -/
example : (⟨⟨[0], [(0, 1)]⟩, 0⟩ : GeneralizedGeographyInstance) ∉ GeneralizedGeography := by
  rw [mem_GeneralizedGeography, Graph.geographyWins_iff]
  simp

/-- On a cycle of two arcs, the second player cannot return to the visited start. -/
example :
    (⟨⟨[0, 1], [(0, 1), (1, 0)]⟩, 0⟩ : GeneralizedGeographyInstance) ∈ GeneralizedGeography := by
  rw [mem_GeneralizedGeography, Graph.geographyWins_iff]
  refine ⟨1, by simp, by simp, by simp, ?_⟩
  rw [Graph.geographyWins_iff]
  simp

-- `encPrenexCNF` preserves the exact encoded words of the former pair encoding.
example (ps : List (ℕ × ℕ)) (ψ : CNF ℕ) :
    encPrenexCNF ⟨ps, ψ⟩ = encProd (encList (encProd encNat encNat)) encCNF (ps, ψ) :=
  rfl

-- `encPrenexCNF` exposes scoped `fun_prop` rules for projections and constructor.
example :
    ComputableInPolyTime (fun x : PrenexCNF => (⟨x.rounds, x.matrix⟩ : PrenexCNF))
      encPrenexCNF encPrenexCNF := by
  fun_prop

/-- `∃ x₀, ∀ x₁, x₀` is true. -/
private theorem mem_TQBFCNF_ex :
    (⟨[(0, 1)], [[(0, true)]]⟩ : PrenexCNF) ∈ TQBFCNF := by
  rw [mk_mem_TQBFCNF, mem_TQBF]
  decide

/-- `∃ x₀, ∀ x₁, x₁` is false. -/
private theorem notMem_TQBFCNF_all :
    (⟨[(0, 1)], [[(1, true)]]⟩ : PrenexCNF) ∉ TQBFCNF := by
  rw [mk_mem_TQBFCNF, mem_TQBF]
  decide

/-- `∃ x₀, ∀ x₁, x₂` has a free variable. -/
private theorem notMem_TQBFCNF_free :
    (⟨[(0, 1)], [[(2, false)]]⟩ : PrenexCNF) ∉ TQBFCNF := by
  rw [mk_mem_TQBFCNF, mem_TQBF]
  decide

example :
    GeneralizedGeography.reduce ⟨[(0, 1)], [[(0, true)]]⟩ ∈ GeneralizedGeography ∧
    GeneralizedGeography.reduce ⟨[(0, 1)], [[(1, true)]]⟩ ∉ GeneralizedGeography ∧
    GeneralizedGeography.reduce ⟨[(0, 1)], [[(2, false)]]⟩ ∉ GeneralizedGeography :=
  ⟨(GeneralizedGeography.reduce_mem_iff _).2 mem_TQBFCNF_ex,
    fun h => notMem_TQBFCNF_all ((GeneralizedGeography.reduce_mem_iff _).1 h),
    fun h => notMem_TQBFCNF_free ((GeneralizedGeography.reduce_mem_iff _).1 h)⟩

/-- `encGeneralizedGeography` exposes global `fun_prop` lemmas for projections and constructor. -/
example : ComputableInPolyTime (fun x : GeneralizedGeographyInstance => x.graph)
    encGeneralizedGeography encGraph := by
  fun_prop

example : ComputableInPolyTime (fun x : GeneralizedGeographyInstance => x.start)
    encGeneralizedGeography encNat := by
  fun_prop

example : ComputableInPolyTime
    (fun p : Graph × ℕ => (⟨p.1, p.2⟩ : GeneralizedGeographyInstance))
    (encProd encGraph encNat) encGeneralizedGeography := by
  fun_prop

example : (default : GeneralizedGeographyInstance) = ⟨default, default⟩ := rfl

-- `encPlay` preserves the exact encoded words of the former tuple encoding.
example (st : GeneralizedGeography.Play) :
    GeneralizedGeography.encPlay st =
      encProd (encSilentOption encBool) (encProd encBool (encProd (encList encNat) encNat))
        (st.outcome, st.first, st.visited, st.current) :=
  rfl

end CslibFrontierTests.GapGraphsGeography

/-! ### GapLin, GapTwoCSP, GapVertexCoverFraction, and HamPathAny witnesses -/

namespace CslibFrontierTests.GapLin

open Cslib.Complexity Cslib.Logic.PL

/-- The clause `x₀ ∨ ¬x₀ ∨ x₁` is satisfied by every assignment, so four of its seven equations
hold, even though a variable repeats. -/
example (σ : ℕ → Bool) :
    (GapLin.clauseEquations [(0, true), (0, false), (1, true)]).countSat σ = 4 := by
  rw [GapLin.countSat_clauseEquations]
  cases h : σ 0 <;> simp [Clause.eval, Literal.eval, h]

/-- The all-false assignment falsifies `x₀ ∨ x₁ ∨ x₂`, and none of its seven equations hold. -/
example :
    (GapLin.clauseEquations [(0, true), (1, true), (2, true)]).countSat (fun _ => false) = 0 := by
  rw [GapLin.countSat_clauseEquations]
  simp [Clause.eval, Literal.eval]

end CslibFrontierTests.GapLin

namespace CslibFrontierTests.GapTwoCSPUpperBounds

open Cslib Cslib.Complexity Cslib.PCP Cslib.PCP.Encoded

/-- A well-formed loop forbidding every pair of labels: every labelling violates it. -/
private def unsatGraph : Graph (Bool → Bool → Bool) := ⟨1, [⟨0, 0, fun _ _ => false⟩]⟩

example : unsatGraph ∈ ((GapTwoCSP Bool (1 - 1 / 2)).restrict {g | g.WellFormed}).no := by
  refine ⟨(mem_no_GapTwoCSP (by norm_num)).2 ?_, (Graph.isWellFormed_eq_true _).1 rfl⟩
  have h := (unsatGraph.toGraph id).inv_card_le_unsatVal fun ⟨σ, hσ⟩ => by
    simpa [ConstraintGraph.Satisfies, Graph.toGraph, unsatGraph] using hσ ⟨0, by decide⟩
  have h1 : (1 : ℝ) ≤ (unsatGraph.toGraph id).unsatVal := by simpa [unsatGraph] using h
  linarith

example : (⟨1, [⟨0, 0, fun a b => a == b⟩]⟩ : Graph (Bool → Bool → Bool)) ∈
    ((GapTwoCSP Bool (1 - 1 / 2)).restrict {g | g.WellFormed}).yes :=
  ⟨mem_yes_GapTwoCSP.2 ⟨fun _ => true, fun i => by
    simp [ConstraintGraph.Satisfies, Graph.toGraph]⟩, (Graph.isWellFormed_eq_true _).1 rfl⟩

end CslibFrontierTests.GapTwoCSPUpperBounds

namespace CslibFrontierTests.GapVertexCoverFraction

open Cslib.Complexity

-- A yes-instance: a cover of no vertices suffices without edges.
example : (⟨[0], []⟩ : Graph) ∈ (GapVertexCoverFraction (2 / 3) (3 / 4)).yes := by
  have h := Graph.vertexCoverNum_le_of_mem_VertexCover (G := ⟨[0], []⟩) (k := 0)
    (mem_VertexCover_iff.2 ⟨∅, by simp, by simp [Graph.toSimpleGraph_adj], by simp⟩)
  change ((Graph.vertexCoverNum ⟨[0], []⟩ : ℕ) : ℝ) ≤ _
  rw [Nat.le_zero.1 h]
  norm_num

end CslibFrontierTests.GapVertexCoverFraction

namespace CslibFrontierTests.HamPathAny

open Cslib.Complexity

/-- The path `0 - 1 - 2` is a Hamiltonian path, although its edges are listed as `(1, 0)` and
`(2, 1)`: the problem is undirected. -/
example : (⟨[0, 1, 2], [(1, 0), (2, 1)]⟩ : Graph) ∈ HamPathAny :=
  mem_HamPathAny_iff.2
    ⟨[0, 1, 2], by decide, by simp, by simp, by simp [Graph.toSimpleGraph_adj]⟩

/-- Empty-graph convention: a graph without declared vertices has no Hamiltonian path. -/
example : (⟨[], []⟩ : Graph) ∉ HamPathAny :=
  HamPathAny.notMem_of_vertices_eq_nil rfl

/-- A single vertex has a Hamiltonian path of length zero. -/
example : (⟨[7], []⟩ : Graph) ∈ HamPathAny :=
  HamPathAny.mem_of_vertices_eq_singleton rfl

/-- Two vertices without edges have no Hamiltonian path. A self-loop does not help: simple graphs
have no loops. -/
example : (⟨[0, 1], [(0, 0)]⟩ : Graph) ∉ HamPathAny := by
  rw [mem_HamPathAny_iff]
  rintro ⟨p, hnd, hcov, -, hch⟩
  match p, hnd, hcov, hch with
  | [], _, hcov, _ => simpa using (hcov 0).2 (by simp)
  | [a], _, hcov, _ =>
    have h0 := (hcov 0).2 (by simp)
    have h1 := (hcov 1).2 (by simp)
    simp only [List.mem_singleton] at h0 h1
    omega
  | _ :: _ :: _, _, _, hch =>
    simp only [List.isChain_cons_cons, Graph.toSimpleGraph_adj] at hch
    simp at hch
    omega

end CslibFrontierTests.HamPathAny
