/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.PCP.Encoded.Amplification.Arithmetic
import CslibFrontier.Computability.PCP.Approximation.MaxThreeSAT
import CslibFrontier.Tactic.PolyTime

/-! Concrete complete amplification certificates and nonvacuous semantic clients.
The fixed complete tables are impractical to materialize. The zero-round evaluations below
exercise the program's boundary cases; the semantic tests use its checked whole-program contract.
-/

namespace CslibFrontierTests.PCPEncodedArithmeticAmplification

open Cslib Cslib.PCP Cslib.PCP.Encoded Cslib.PCP.HadamardTester Turing.MultiTapeTM
open Cslib.PCP.ConstraintGraph.Amplification.Arithmetic

local notation "Alphabet" => (Bool × (Fin 6 → Bool))
local notation "Constraint" => (Alphabet → Alphabet → Bool)

variable {Input : Type} {input : Input ↪ List Bool} {graph : Input → Graph Constraint}
  (hgraph : ComputableInPolyTime graph input (Graph.encoding (encPi (encPi encBool))))
  (hwellFormed : ∀ x, (graph x).WellFormed)

example : ComputableInPolyTime (fun x => (graph x).arithmeticAmplify)
    input (Graph.encoding (encPi (encPi encBool))) := by
  fail_if_success (clear hgraph; fun_prop)
  fail_if_success (clear hwellFormed; fun_prop)
  fun_prop

example : ComputableInPolyTime (fun x =>
    let initial := graph x
    initial.arithmeticAmplify) input (Graph.encoding (encPi (encPi encBool))) := by
  fail_if_success (clear hgraph; polytime)
  fail_if_success (clear hwellFormed; polytime)
  polytime

private def emptyGraph : Graph Constraint := ⟨0, []⟩

private def rejectingEdge : Graph Constraint := ⟨1, [⟨0, 0, fun _ _ => false⟩]⟩

example : emptyGraph.arithmeticAmplify = emptyGraph := by
  unfold Graph.arithmeticAmplify Graph.amplifyIter
  rfl

example : rejectingEdge.arithmeticAmplify = rejectingEdge := by
  unfold Graph.arithmeticAmplify Graph.amplifyIter
  rfl

private theorem rejectingEdge_unsat : ¬ (rejectingEdge.toGraph id).Satisfiable := by
  rintro ⟨σ, hσ⟩
  exact Bool.false_ne_true (hσ ⟨0, by decide⟩)

example : gap ≤ (rejectingEdge.arithmeticAmplify.toGraph id).unsatVal :=
  Graph.gap_le_unsatVal_arithmeticAmplify rejectingEdge_unsat

example : (rejectingEdge.arithmeticAmplify.toGraph id).unsatVal = 1 := by
  have h : rejectingEdge.arithmeticAmplify = rejectingEdge := by
    unfold Graph.arithmeticAmplify Graph.amplifyIter
    rfl
  rw [h]
  apply le_antisymm (ConstraintGraph.unsatVal_le_one _)
  simpa [rejectingEdge] using
    (rejectingEdge.toGraph id).one_le_card_mul_unsatVal rejectingEdge_unsat

example : (emptyGraph.arithmeticAmplify.toGraph id).Satisfiable := by
  rw [Graph.satisfiable_arithmeticAmplify_iff]
  exact ⟨fun _ => (false, fun _ => false), fun i => Fin.elim0 i⟩

example : (rejectingEdge.arithmeticAmplify).WellFormed :=
  Graph.wellFormed_arithmeticAmplify (by
    intro edge hedge
    simp only [rejectingEdge, List.mem_singleton] at hedge
    subst edge
    exact ⟨by decide, by decide⟩)

example : 0 < gap ∧ gap = 1 / (2 : ℝ) ^ 61 := ⟨by norm_num [gap], rfl⟩

-- Two parallel rejecting constraints force a complete round, beyond the zero-round clients.
-- We instantiate its semantic contract without attempting to materialize its enormous tables.
private def rejectingPair : Graph Constraint :=
  ⟨1, [⟨0, 0, fun _ _ => false⟩, ⟨0, 0, fun _ _ => false⟩]⟩

private theorem rejectingPair_unsat : ¬ (rejectingPair.toGraph id).Satisfiable := by
  rintro ⟨σ, hσ⟩
  exact Bool.false_ne_true (hσ ⟨0, by decide⟩)

example : Nat.clog 2 rejectingPair.edges.length = 1 := by decide

example : 1 / (2 : ℝ) ^ 61 ≤ (rejectingPair.arithmeticAmplify.toGraph id).unsatVal :=
  Graph.gap_le_unsatVal_arithmeticAmplify rejectingPair_unsat

example : ¬ (rejectingPair.arithmeticAmplify.toGraph id).Satisfiable :=
  mt (Graph.satisfiable_arithmeticAmplify_iff rejectingPair).mp rejectingPair_unsat

-- A budget of one achieves the gap without edge growth when the initial value is high enough.
example : ∃ g : Graph Constraint, gap ≤ (g.toGraph id).unsatVal ∧
    g.edges.length ≤ rejectingPair.edges.length := by
  have hg : rejectingPair.WellFormed := by
    intro edge hedge
    simp only [rejectingPair, List.mem_cons, List.not_mem_nil, or_false, or_self] at hedge
    subst edge
    exact ⟨by decide, by decide⟩
  obtain ⟨f, a, -, -, hgap, hsize⟩ := Graph.exists_arithmeticAmplification_of_gap_budget
    (input := encBool) (graph := fun _ => rejectingPair) (budget := fun _ => 1)
    (.const _) (fun _ => hg) (.const _)
  refine ⟨f true, hgap true ?_, ?_⟩
  · have hv : (1 : ℝ) ≤ 2 * (rejectingPair.toGraph id).unsatVal := by
      simpa [rejectingPair] using
        (rejectingPair.toGraph id).one_le_card_mul_unsatVal rejectingPair_unsat
    have hh : gap ≤ (1 : ℝ) / 2 := by norm_num [gap]
    simpa only [Nat.cast_one, one_mul] using (show gap ≤ (rejectingPair.toGraph id).unsatVal by
      linarith)
  · simpa only [Nat.clog_one_right, pow_zero, one_mul] using hsize true

-- Even at size zero, the budget covers a rejecting edge and preserves an empty yes-graph.
example : ∃ φ ψ : Cslib.Logic.PL.CNF ℕ,
    φ ∈ (Complexity.GapThreeSAT (1 - 1 / (3 * 2 ^ 77))).yes ∧
    ψ ∈ (Complexity.GapThreeSAT (1 - 1 / (3 * 2 ^ 77))).no := by
  let graph (x : Bool) := if x then emptyGraph else rejectingEdge
  have hgraph : ComputableInPolyTime graph encBool (Graph.encoding (encPi (encPi encBool))) :=
    ComputableInPolyTime.ite' (encC := encBool) .id' (.const _) (.const _)
  have hwell : ∀ x, (graph x).WellFormed := by
    intro x edge hedge
    cases x with
    | false =>
      have he : edge = ⟨0, 0, fun _ _ => false⟩ := by simpa [graph, rejectingEdge] using hedge
      subst edge
      exact ⟨by decide, by decide⟩
    | true => simp [graph, emptyGraph] at hedge
  have hlen : ∀ x, (graph x).edges.length ≤ 1 := by
    intro x
    cases x <;> decide
  obtain ⟨f, -, -, -, hyes, hno, -⟩ :=
    Complexity.exists_nearLinear_clause_reduction_GapThreeSAT_of_initial_graph
      (Q := .ofSet {true}) (size := fun _ => 0) (A := 1) (B := 1) (a := 0) (b := 1)
      hgraph hwell (.const _) (fun x => by simpa using hlen x)
      (fun x hx => by
        have hx' : x = true := hx
        subst x
        exact ⟨fun _ => (false, fun _ => false), fun i => Fin.elim0 i⟩)
      (fun x hx => by
        cases x with
        | true => exact (hx rfl).elim
        | false =>
          simpa [graph, rejectingEdge] using
            (rejectingEdge.toGraph id).one_le_card_mul_unsatVal rejectingEdge_unsat)
  exact ⟨f true, f false, hyes rfl, hno (by decide : false ≠ true)⟩

end CslibFrontierTests.PCPEncodedArithmeticAmplification
