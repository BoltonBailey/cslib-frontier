/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module

import CslibFrontier.Computability.PCP.Approximation.MaxCut

/-!
# Unweighted maximum cut: tests

Clients of `SimpleMaxCut_npComplete` (Arora–Barak 2007, Exercise 2 §15): cuts of a triangle and
a four-cycle counted through `SimpleMaxCut.card_interedges_eq_crossCount`, the reduction from
NAE EU3SAT on an NAE-satisfiable and an NAE-unsatisfiable formula, and its output size. Clients of
`GapSimpleMaxCut_npHard`: exact maximum cuts of the graphs of small 2-CNF formulas, including an
empty clause, and a yes- and a no-instance at thresholds where the gap problem is NP-hard.
-/

-- This regression module checks ordinary imports and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.SimpleMaxCut

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Cuts of small graphs -/

/-- The triangle on `0, 1, 2`. -/
def triangle : Graph := ⟨[0, 1, 2], [(0, 1), (1, 2), (0, 2)]⟩

/-- The cut of the triangle at `S` counts the triangle's edges with one endpoint in `S`. -/
theorem card_interedges_triangle (S : Finset ℕ) :
    (triangle.induced.interedges (S.subtype (· ∈ triangle.vertices))
      (S.subtype (· ∈ triangle.vertices))ᶜ).card =
      SimpleMaxCut.crossCount triangle.edges fun v => decide (v ∈ S) :=
  SimpleMaxCut.card_interedges_eq_crossCount triangle S (by decide) (by decide)

/-- Cutting off one vertex of the triangle cuts two edges. -/
theorem triangle_two_mem : (⟨triangle, 2⟩ : SimpleMaxCutInstance) ∈ SimpleMaxCut := by
  refine SimpleMaxCut.mem_SimpleMaxCut_iff.2 ⟨{0}, by decide, ?_⟩
  rw [card_interedges_triangle]
  decide

/-- No cut of the triangle has three edges. -/
theorem triangle_three_notMem : (⟨triangle, 3⟩ : SimpleMaxCutInstance) ∉ SimpleMaxCut := by
  rintro h
  obtain ⟨S, -, hS⟩ := SimpleMaxCut.mem_SimpleMaxCut_iff.1 h
  rw [card_interedges_triangle] at hS
  revert hS
  simp only [SimpleMaxCut.crossCount, triangle, List.countP_cons, List.countP_nil]
  by_cases h0 : 0 ∈ S <;> by_cases h1 : 1 ∈ S <;> by_cases h2 : 2 ∈ S <;> simp [h0, h1, h2]

/-- The four-cycle is bipartite: the cut `{0, 2}` cuts all four edges. -/
example : (⟨⟨[0, 1, 2, 3], [(0, 1), (1, 2), (2, 3), (3, 0)]⟩, 4⟩ : SimpleMaxCutInstance) ∈
    SimpleMaxCut := by
  refine SimpleMaxCut.mem_SimpleMaxCut_iff.2 ⟨{0, 2}, by decide, ?_⟩
  rw [SimpleMaxCut.card_interedges_eq_crossCount _ _ (by decide) (by decide)]
  decide

/-- The graph has no declared vertices, so no cut reaches `1`. -/
example : (⟨⟨[], []⟩, 1⟩ : SimpleMaxCutInstance) ∉ SimpleMaxCut :=
  empty_not_mem_SimpleMaxCut

/-! ### The reduction -/

/-- `x₀ ∨ x₁ ∨ x₂` is NAE-satisfied by setting only `x₀`. -/
example : toSimpleMaxCut [[(0, true), (1, true), (2, true)]] ∈ SimpleMaxCut :=
  (toSimpleMaxCut_mem_iff (by decide)).2 ⟨fun i => i == 0, by decide⟩

/-- The four sign patterns `+++`, `++-`, `+-+`, `-++` on `x₀, x₁, x₂` contain, for every
assignment, one that is all true or all false, so the formula is not NAE-satisfiable. -/
def naeUnsat : CNF ℕ :=
  [[(0, true), (1, true), (2, true)], [(0, true), (1, true), (2, false)],
    [(0, true), (1, false), (2, true)], [(0, false), (1, true), (2, true)]]

example : toSimpleMaxCut naeUnsat ∉ SimpleMaxCut := by
  rw [toSimpleMaxCut_mem_iff (by decide)]
  rintro ⟨σ, hσ⟩
  revert hσ
  simp only [naeUnsat, CNF.evalNAE, CNF.eval, Clause.eval, Literal.eval, List.all_cons,
    List.any_cons, List.all_nil, List.any_nil]
  cases σ 0 <;> cases σ 1 <;> cases σ 2 <;> decide

/-- Four clauses give a graph of `72` edges. -/
example : (toSimpleMaxCut naeUnsat).graph.edges.length = 72 :=
  length_edges_toSimpleMaxCut naeUnsat

example : ComputableInPolyTime toSimpleMaxCut encCNF encSimpleMaxCut := by fun_prop

/-! ### The gap problem -/

example : SimpleMaxCut.maxCut triangle = 2 :=
  le_antisymm (Nat.le_of_lt_succ (not_le.1 fun h =>
    triangle_three_notMem (SimpleMaxCut.le_maxCut_iff.1 h)))
    (SimpleMaxCut.le_maxCut_iff.2 triangle_two_mem)

example : triangle.induced.edgeFinset.card = 3 :=
  SimpleMaxCut.card_edgeFinset_eq_length triangle (by decide) (by decide)

/-- `x₀ ∧ ¬x₀`: every assignment falsifies one of the two clauses. -/
def contra : CNF ℕ := [[(0, true)], [(0, false)]]

theorem unsatVal_contra : contra.unsatVal = 1 / 2 := by
  have hcount (σ : ℕ → Bool) : contra.countUnsat σ = 1 := by
    cases h : σ 0 <;> simp [contra, CNF.countUnsat, h]
  obtain ⟨σ, hσ⟩ := contra.exists_countUnsat_div_eq_unsatVal
  rw [← hσ, hcount]
  norm_num [contra]

/-- The graph of `x₀ ∧ ¬x₀` has `42` edges, and its maximum cut has `38`. -/
theorem maxCut_contra : (SimpleMaxCut.maxCut (SimpleMaxCut.twoSATGraph contra) : ℝ) = 38 := by
  rw [SimpleMaxCut.maxCut_twoSATGraph (by decide), unsatVal_contra]
  norm_num [contra]

/-- An empty clause has the maximum cut `18` of a falsified clause. -/
example : (SimpleMaxCut.maxCut (SimpleMaxCut.twoSATGraph [[]]) : ℝ) = 18 := by
  obtain ⟨σ, hσ⟩ := CNF.exists_countUnsat_div_eq_unsatVal ([[]] : CNF ℕ)
  rw [SimpleMaxCut.maxCut_twoSATGraph (by decide), ← hσ]
  norm_num [CNF.countUnsat]

/-- Completeness `97 / 105` and soundness `923 / 1000`. -/
example : PromiseProblem.NPHard encGraph (GapSimpleMaxCut (97 / 105) (923 / 1000)) :=
  GapSimpleMaxCut_npHard le_rfl (by norm_num) (by norm_num)

/-- The graph of the satisfiable formula `x₀` is a yes-instance: its maximum cut has `20` of its
`21` edges. -/
example : SimpleMaxCut.twoSATGraph [[(0, true)]] ∈
    (GapSimpleMaxCut (97 / 105) (923 / 1000)).yes := by
  rw [GapSimpleMaxCut, PromiseProblem.mem_yes_gapMax, SimpleMaxCut.maxCut_twoSATGraph (by decide),
    SimpleMaxCut.card_edgeFinset_twoSATGraph,
    (CNF.unsatVal_eq_zero_iff _).2 ⟨fun _ => true, by decide⟩]
  norm_num

/-- The graph of `x₀ ∧ ¬x₀` is a no-instance. -/
example : SimpleMaxCut.twoSATGraph contra ∈ (GapSimpleMaxCut (97 / 105) (923 / 1000)).no := by
  rw [GapSimpleMaxCut, PromiseProblem.mem_no_gapMax, maxCut_contra,
    SimpleMaxCut.card_edgeFinset_twoSATGraph]
  norm_num [contra]

/-- The empty graph has no edges, so it is a yes-instance and not a no-instance. -/
example : (⟨[], []⟩ : Graph) ∉ (GapSimpleMaxCut (97 / 105) (923 / 1000)).no := by
  have h : (⟨[], []⟩ : Graph).induced.edgeFinset.card = 0 :=
    SimpleMaxCut.card_edgeFinset_eq_length ⟨[], []⟩ (by decide) (by decide)
  simp [GapSimpleMaxCut, h]

-- `GapSimpleMaxCut_mem_PromiseP_of_approx` handles `s < 0` and `ρ ≤ 0` without sign hypotheses.
example : GapSimpleMaxCut 1 (-1) ∈ PromiseP encGraph :=
  GapSimpleMaxCut_mem_PromiseP_of_approx (cut := fun _ => 0) (ρ := 0) (by norm_num)
    (ComputableInPolyTime.const 0) (fun _ => Nat.zero_le _) (fun _ => by simp)

example : GapSimpleMaxCut (-1) 0 ∈ PromiseP encGraph :=
  GapSimpleMaxCut_mem_PromiseP_of_approx (cut := fun _ => 0) (ρ := -1) (by norm_num)
    (ComputableInPolyTime.const 0) (fun _ => Nat.zero_le _)
    (fun G => by linarith [Nat.cast_nonneg (α := ℝ) (SimpleMaxCut.maxCut G)])

end CslibFrontierTests.SimpleMaxCut
