/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PCP.Amplification.Arithmetic
import CslibFrontier.Computability.PCP.Approximation.LabelCover
import CslibFrontier.Computability.PCP.Approximation.MaxThreeSAT
import CslibFrontier.Computability.PCP.Composition
import CslibFrontier.Computability.PCP.LocalTest.DecisionTree
import Mathlib.Tactic.NormNum.Prime

/-!
# PCP gap problems, local tests, generic composition, and amplification tests

Non-vacuity witnesses for `GapTwoCSP`, `GapThreeSAT`, and `GapUniqueGames`; concrete `LocalTest`
padding, decision-tree, mixing, and repetition checks; independent `AssignmentTester` instances and
definitional compatibility with `HadamardTester`; and non-vacuity of the arithmetic `Amplifier`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.PCPApproximation

open Cslib Cslib.Complexity Cslib.Logic.PL Cslib.PCP Cslib.PCP.Encoded Cslib.RotationMap
open ConstraintGraph Finset HadamardTester Turing.MultiTapeTM

/-! ### Gap problems and hardness of approximation -/

private noncomputable def gapNat : PromiseProblem ℕ :=
  PromiseProblem.gapMax (fun n => (n : ℝ)) (fun _ => 3) (fun _ => 1)

example : (5 : ℕ) ∈ gapNat.yes ∧ (0 : ℕ) ∈ gapNat.no ∧
    (2 : ℕ) ∉ gapNat.yes ∧ (2 : ℕ) ∉ gapNat.no := by norm_num [gapNat]

-- With instance-dependent thresholds `c n = n`, `s n = n / 2`, `c 0 ≤ s 0` gives no no-instance.
example : (0 : ℕ) ∉ (PromiseProblem.gapMax (fun _ => (0 : ℝ)) (fun n : ℕ => (n : ℝ))
    (fun n : ℕ => (n : ℝ) / 2)).no := by
  norm_num

private abbrev Label := Bool × (Fin 6 → Bool)

private def unsatGraph : Graph (Label → Label → Bool) := ⟨1, [⟨0, 0, fun _ _ => false⟩]⟩

private theorem one_le_unsatVal_unsatGraph : 1 ≤ (unsatGraph.toGraph id).unsatVal := by
  have h := (unsatGraph.toGraph id).inv_card_le_unsatVal fun ⟨σ, hσ⟩ => by
    simpa [ConstraintGraph.Satisfies, Graph.toGraph, unsatGraph] using hσ ⟨0, by decide⟩
  simpa [unsatGraph] using h

example : unsatGraph ∈ (GapTwoCSP Label (1 - 1 / 2 ^ 61)).no := by
  rw [mem_no_GapTwoCSP (by norm_num)]
  linarith [one_le_unsatVal_unsatGraph]

example : (⟨1, [⟨0, 0, fun a b => decide (a = b)⟩]⟩ : Graph (Label → Label → Bool)) ∈
    (GapTwoCSP Label (1 - 1 / 2 ^ 61)).yes :=
  mem_yes_GapTwoCSP.2 ⟨fun _ => default, fun i => by
    simp [ConstraintGraph.Satisfies, Graph.toGraph]⟩

private def bit : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm

private def bitPairs : List (Bool × Bool) :=
  [(false, false), (false, true), (true, false), (true, true)]

private def neGraph : Graph (Bool → Bool → Bool) := ⟨2, [⟨0, 1, fun a b => a != b⟩]⟩

example : Graph.toCNF bit bitPairs neGraph =
    [[(Nat.pair 0 0, true), (Nat.pair 1 0, true)],
      [(Nat.pair 0 0, false), (Nat.pair 1 0, false)]] := by
  decide

example : (Graph.toCNF bit bitPairs neGraph).Satisfiable :=
  Graph.satisfiable_toCNF bit bitPairs ⟨fun v => decide (v = 0), fun i => by
    fin_cases i
    simp [ConstraintGraph.Satisfies, Graph.toGraph, neGraph]⟩

private def contradiction : CNF ℕ := [[(0, true)], [(0, false)]]

private theorem unsatVal_contradiction : contradiction.unsatVal = 1 / 2 := by
  have h1 : contradiction.countUnsat (fun _ => true) = 1 := by decide
  refine le_antisymm ((contradiction.unsatVal_le fun _ => true).trans_eq ?_) ?_
  · rw [h1]
    norm_num [contradiction]
  refine contradiction.le_unsatVal_iff.2 fun σ => ?_
  cases h : σ 0 <;> simp [contradiction, CNF.countUnsat, h]

example : contradiction ∈ (GapThreeSAT (1 - 1 / (3 * 2 ^ 77))).no := by
  refine (mem_no_GapThreeSAT (by norm_num)).2 ⟨by decide, ?_⟩
  rw [unsatVal_contradiction]
  norm_num

example : ([[(0, true), (1, false), (2, true)]] : CNF ℕ) ∈
    (GapThreeSAT (1 - 1 / (3 * 2 ^ 77))).yes := by
  rw [yes_GapThreeSAT]
  exact ⟨by decide, fun _ => true, rfl⟩

-- A satisfiable formula with a wide clause is outside the promise.
example : ([[(0, true), (1, true), (2, true), (3, true)]] : CNF ℕ) ∉
    (GapThreeSAT (1 - 1 / (3 * 2 ^ 77))).yes := by
  rw [yes_GapThreeSAT]
  exact fun h => absurd (h.1 _ List.mem_cons_self) (by decide)

private def negationLoop : Graph (Bool → Bool) := ⟨1, [⟨0, 0, not⟩]⟩

private theorem isUniqueGame_negationLoop : IsUniqueGame negationLoop := by
  simp only [IsUniqueGame, negationLoop, List.mem_singleton, forall_eq]
  exact ⟨fun a b h => by simpa using h, fun b => ⟨!b, by simp⟩⟩

private theorem one_le_unsatVal_negationLoop :
    1 ≤ (negationLoop.toGraph permutationEval).unsatVal := by
  have h := (negationLoop.toGraph permutationEval).inv_card_le_unsatVal fun ⟨σ, hσ⟩ => by
    have := hσ ⟨0, by decide⟩
    cases hσ0 : σ 0 <;>
      simp [ConstraintGraph.Satisfies, Graph.toGraph, negationLoop, permutationEval, hσ0] at this
  simpa [negationLoop] using h

example {ε δ : ℝ} (hδ : 0 ≤ δ) (hεδ : δ < 1 - ε) :
    negationLoop ∈ (GapUniqueGames Bool (1 - ε) δ).no :=
  ⟨⟨by linarith [one_le_unsatVal_negationLoop], hεδ⟩, isUniqueGame_negationLoop⟩

example {c s : ℝ} (hc : c ≤ 1) :
    (⟨1, [⟨0, 0, id⟩]⟩ : Graph (Bool → Bool)) ∈ (GapUniqueGames Bool c s).yes := by
  refine ⟨?_, by simp [IsUniqueGame]⟩
  have : ((⟨1, [⟨0, 0, id⟩]⟩ : Graph (Bool → Bool)).toGraph permutationEval).unsatVal = 0 :=
    (ConstraintGraph.unsatVal_eq_zero_iff _).2 ⟨fun _ => true, fun i => by
      simp [ConstraintGraph.Satisfies, Graph.toGraph, permutationEval]⟩
  simp only [PromiseProblem.mem_yes_gapMax, this, sub_zero]
  exact hc

/-! ### Local tests, decision-tree bridge, and repetition -/

private def firstBitTest : LocalTest (Fin 2) Unit (Fin 1) Bool where
  query _ _ := 0
  Accepts _ answers := answers 0 = true

private instance (r : Unit) (a : Fin 1 → Bool) : Decidable (firstBitTest.Accepts r a) :=
  inferInstanceAs (Decidable (a 0 = true))

private def honestProof : Fin 2 → Bool := fun _ => true

private def paddedTest := firstBitTest.padQueries (n := 0) (m := 3) (by decide)

example : paddedTest.Passes honestProof () ∧ ¬ paddedTest.Passes (fun _ => false) () ∧
    paddedTest.Accepts () (fun i : Fin 3 => if i = 0 then true else false) ∧
    ¬ paddedTest.Accepts () (fun i : Fin 3 => if i = 0 then false else true) := by
  simp [paddedTest, LocalTest.Passes, LocalTest.padQueries, LocalTest.reindexQueries,
    firstBitTest, honestProof]

example : paddedTest.query () 2 = 0 ∧
    (firstBitTest.decisionTree ()).eval honestProof = true ∧
    (firstBitTest.decisionTree ()).eval (fun _ => false) = false ∧
    (firstBitTest.decisionTree ()).depth = 1 ∧
    ((firstBitTest.repeatAll 0).decisionTree (fun i => i.elim0)).depth = 0 ∧
    ((firstBitTest.repeatAll 0).decisionTree (fun i => i.elim0)).eval (fun _ => false) = true := by
  decide

private def bothBitsTest : LocalTest (Fin 2) Unit (Fin 2) Bool where
  query _ i := i
  Accepts _ answers := answers 0 = true ∧ answers 1 = true

private def selectedBitTest (e : Bool) : LocalTest (Fin 2) Unit (Fin 1) Bool where
  query _ _ := if e then 0 else 1
  Accepts _ answers := answers 0 = true

private instance (r : Bool × Unit) (a : Fin 1 → Bool) :
    Decidable ((LocalTest.mix selectedBitTest).Accepts r a) :=
  inferInstanceAs (Decidable (a 0 = true))

private def counterexampleProof : Fin 2 → Bool := fun i => if i = 0 then true else false

private theorem trueBranchCard :
    #{r : Bool × Unit | r.1 = true} = 1 := by
  rw [show ({r : Bool × Unit | r.1 = true} : Finset (Bool × Unit)) = {(true, ())} by
    ext ⟨b, u⟩
    cases b <;> simp]
  simp

example : bothBitsTest.acceptProb counterexampleProof = 0 ∧
    (LocalTest.mix selectedBitTest).acceptProb counterexampleProof = 1 / 2 := by
  norm_num [LocalTest.acceptProb_eq_card_div, LocalTest.Passes, bothBitsTest, LocalTest.mix,
    selectedBitTest, counterexampleProof, trueBranchCard]

example : ((LocalTest.mix selectedBitTest).repeatAll 3).acceptProb counterexampleProof = 1 / 8 := by
  rw [LocalTest.acceptProb_repeatAll]
  have h : (LocalTest.mix selectedBitTest).acceptProb counterexampleProof = 1 / 2 := by
    norm_num [LocalTest.acceptProb_eq_card_div, LocalTest.Passes, LocalTest.mix,
      selectedBitTest, counterexampleProof, trueBranchCard]
  rw [h]
  norm_num

example :
    (((LocalTest.mix selectedBitTest).repeatAll 3).decisionTree
      (fun _ => (true, ()))).depth = 3 ∧
    (((LocalTest.mix selectedBitTest).repeatAll 3).decisionTree
      (fun i => (decide (i.val = 0), ()))).eval counterexampleProof = false := by decide

/-! ### Generic assignment-tester composition -/

private def directTester (α : Type) : AssignmentTester α Unit Empty Unit (Fin 2) α where
  test C := {
    query _ i := .inl (i, ())
    Accepts _ a := C (a 0) (a 1) }
  encode a _ := a
  auxiliary _ _ p := p.elim

private theorem direct_sound (α : Type) :
    (directTester α).Sound (fun table => table ()) 1 := by
  refine ⟨inferInstance, ?_⟩
  intro C π h
  simp [directTester, LocalTest.acceptProb, LocalTest.Passes, h]

-- Deterministic testing uses one coin. An empty sample space cannot certify soundness
-- even for a vacuous bound.
example (T : AssignmentTester Bool Unit Empty Empty (Fin 2) Bool) :
    ¬ T.Sound (fun table => table ()) 0 := by
  intro h
  obtain ⟨r⟩ := h.1
  exact r.elim

private def rejecting : ConstraintGraph Unit Unit Bool :=
  ⟨fun _ => (), fun _ => (), fun _ _ _ => False⟩

example : 1 / 2 ≤ ((directTester Bool).compose rejecting).unsatVal := by
  have h := AssignmentTester.le_unsatVal_compose (direct_sound Bool) (by norm_num) rejecting
  have hreject : rejecting.unsatVal = 1 := by
    apply le_antisymm rejecting.unsatVal_le_one
    apply rejecting.le_unsatVal_iff.mpr
    intro σ
    simp [ConstraintGraph.unsatFrac, ConstraintGraph.unsatEdges, ConstraintGraph.Satisfies,
      rejecting]
  simpa [hreject] using h

-- Concrete graph definitions remain definitionally identical to generic composition.
example {V E α : Type} [Fintype α] [DecidableEq α] (G : ConstraintGraph V E α) :
    HadamardTester.assignmentTester.compose G = G.compose := rfl

example {V E α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (π : ConstraintGraph.ComposePos V E α → Bool) :
    AssignmentTester.decodeLabelling ConstraintGraph.decodeLabel π =
      ConstraintGraph.decodeLabelling π := rfl

open Classical in
private noncomputable def constraintAware : AssignmentTester Bool Unit Unit Unit (Fin 3) Bool where
  test C := {
    query _ := ![.inl (0, ()), .inl (1, ()), .inr ()]
    Accepts _ a := C (a 0) (a 1) ∧ a 2 = true }
  encode a _ := a
  auxiliary C σ _ := decide (C (σ 0) (σ 1))

example : constraintAware.IsComplete ∧ constraintAware.Sound (fun table => table ()) 1 := by
  constructor
  · intro C σ h r
    simp [constraintAware, AssignmentTester.honestProof, LocalTest.Passes, h]
  · refine ⟨inferInstance, ?_⟩
    intro C π h
    simp [constraintAware, LocalTest.acceptProb, LocalTest.Passes, h]

/-! ### Arithmetic amplifier non-vacuity -/

private abbrev ExpanderLabel := AffinePlaneFamilyLabel (ZMod 257) 257

private noncomputable def spectralBound : ℝ := 1 - 3 / (10 * (257 : ℝ) ^ 8)

private noncomputable def arithmeticInputs
    (G : FinConstraintGraph.{0} Label) :
    letI := Classical.decEq G.V
    G.graph.PreprocessExpanders ExpanderLabel spectralBound :=
  letI := Classical.decEq G.V
  .ofFamily G.graph arithmeticExpanderFamily

open Amplification.Arithmetic in
example : Nonempty (Amplifier.{0} Label) :=
  ⟨Amplification.amplifier arithmeticInputs walkLength killRate
    (by norm_num [spectralBound]) two_le_killRate walkLength_eq (by norm_num [gap]) gap_le_one
    gain⟩

example : Amplification.retention 120 (1 - 1 / 360000) = 1 / 1452000 := by
  norm_num [Amplification.retention]

/-! ### Empty-alphabet boundary witnesses -/

/-- An empty-alphabet (`Fin 0`) constraint graph with nonempty vertices and edges has
unsatisfiability value `1` (satisfaction value `0`, not `1`) and is not a yes-instance of
`GapUniqueGames`, `GapLabelCover`, or `GapTwoCSP` for any positive completeness threshold. -/
example {c s : ℝ} (hc : 0 < c) :
    let gUG : Graph (Fin 0 → Fin 0) := ⟨1, [⟨0, 0, id⟩]⟩
    let gLC : Graph (Fin 0 → Bool) := ⟨1, [⟨0, 0, Fin.elim0⟩]⟩
    let gCSP : Graph (Fin 0 → Fin 0 → Bool) := ⟨1, [⟨0, 0, fun a _ => Fin.elim0 a⟩]⟩
    (gUG.toGraph permutationEval).unsatVal = 1 ∧
      1 - (gUG.toGraph permutationEval).unsatVal = 0 ∧
      gUG ∉ (GapUniqueGames (Fin 0) c s).yes ∧
      1 - (gLC.toGraph projectionEval).unsatVal = 0 ∧
      gLC ∉ (GapLabelCover (Fin 0) Bool c s).yes ∧
      1 - (gCSP.toGraph id).unsatVal = 0 ∧
      gCSP ∉ (GapTwoCSP (Fin 0) s).yes := by
  refine ⟨ConstraintGraph.unsatVal_eq_one_of_isEmpty _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [ConstraintGraph.unsatVal_eq_one_of_isEmpty]
  · simp only [GapUniqueGames, PromiseProblem.yes_restrict, PromiseProblem.mem_yes_gapMax,
      ConstraintGraph.unsatVal_eq_one_of_isEmpty, sub_self, Set.mem_inter_iff, Set.mem_ofPred_eq,
      not_and]
    intro h
    linarith
  · simp [ConstraintGraph.unsatVal_eq_one_of_isEmpty]
  · simp only [GapLabelCover, PromiseProblem.mem_yes_gapMax,
      ConstraintGraph.unsatVal_eq_one_of_isEmpty, sub_self]
    linarith
  · simp [ConstraintGraph.unsatVal_eq_one_of_isEmpty]
  · simp only [mem_yes_GapTwoCSP]
    rintro ⟨σ, _⟩
    exact Fin.elim0 (σ 0)

/-- When both the vertex set and alphabet are empty, a unique empty labelling exists, so
`exists_unsatFrac_eq_unsatVal` applies with `unsatVal = 0`; when vertices are nonempty and edges
and alphabet are empty, `inv_card_le_unsatVal` holds unconditionally without `[Nonempty α]`. -/
example :
    let gEmpty : ConstraintGraph Empty Empty Empty := ⟨Empty.elim, Empty.elim, Empty.elim⟩
    let gNoEdge : ConstraintGraph Unit Empty Empty := ⟨Empty.elim, Empty.elim, Empty.elim⟩
    (∃ σ, gEmpty.unsatFrac σ = gEmpty.unsatVal) ∧ gEmpty.unsatVal = 0 ∧
      ((Fintype.card Empty : ℝ)⁻¹ ≤ gNoEdge.unsatVal) :=
  ⟨ConstraintGraph.exists_unsatFrac_eq_unsatVal _, ConstraintGraph.unsatVal_of_isEmpty _,
    ConstraintGraph.inv_card_le_unsatVal _ fun ⟨σ, _⟩ => (σ ()).elim⟩

end CslibFrontierTests.PCPApproximation
