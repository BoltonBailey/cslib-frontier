/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Frontier.Basis.PairAtlas
import CslibFrontier.Computability.Circuit.Frontier.BranchingProgram
import CslibFrontier.Computability.Circuit.Frontier.Compiler.Hypergraph.Gaussian.DualCert
import CslibFrontier.Computability.Circuit.Frontier.Layouts.Basic
import CslibFrontier.Computability.Circuit.Frontier.Layouts.Gaussian.PairBound.CertChecker
import CslibFrontier.Computability.Circuit.Frontier.Layouts.WeightedMatching
import CslibFrontier.Computability.Circuit.Frontier.MultiPass
import CslibFrontier.Computability.Circuit.Frontier.ThresholdTop

/-!
# Frontier circuit boundary and executable tests

Consolidated boundary, negative-guard, executable `decide`, and choice-free axiom tests for the
circuit-frontier modules:
* Infinite parallel edges (`fail_if_success` guards on `MaxDegreeLE` / `width` and choice-free
  `#print axioms` guards for `Cslib.Multigraph.toGraph_isLink` and `incidenceSet_toGraph`).
* Infinite-cardinality `ReadOnceNBP` regressions (`#1717`: `ncard = 0` vs `encard = ⊤` on
  `SmallSides`).
* Executable `Gaussian.PairBound.Cert` boundary checks (`cdiv`, `splitBox`, `runSteps`, `axisMid`,
  `floorSqrt`, `ceilSqrt`), `PairAtlas` matrix evaluation, and `Hypergraph` rational certificates.
* Concrete `K₄` and parallel-edge theta-multigraph matching-cost checks.
* Irrational-weight (`-√2`) `ThresholdTop.eval` passing and failing witnesses.
* Concrete deterministic 2-pass `SameOrderPassNBP` (`eqSame2Pass`) witness on `Fin 2 → Bool`.
-/

set_option linter.privateModule false

open Cslib.Circuits Cslib.Circuits.Frontier Set

namespace CslibFrontierTests.FrontierBoundaries

/-! ### 1. Infinite parallel edges and choice-free Multigraph-to-Graph axioms -/

section FiniteEdges

private def parallelEdges (E : Type*) : Multigraph Bool E where
  src _ := false
  tgt _ := true

example : (parallelEdges ℕ).incidenceSet false = univ := by
  ext e
  simp [Multigraph.incidenceSet, parallelEdges]

example : ((parallelEdges ℕ).edgeCut {false}).Infinite := by
  have h : (parallelEdges ℕ).edgeCut {false} = univ := by
    ext e
    simp [Multigraph.edgeCut, parallelEdges]
  rw [h]
  exact infinite_univ

example : ((parallelEdges ℕ).edgeCut {false}).ncard = 0 :=
  Set.Infinite.ncard (by
    have h : (parallelEdges ℕ).edgeCut {false} = univ := by
      ext e
      simp [Multigraph.edgeCut, parallelEdges]
    rw [h]
    exact infinite_univ)

-- Neither public natural-valued API may silently accept that infinite edge type.
example (_π : Layout Bool) : True := by
  fail_if_success have : Prop := (parallelEdges ℕ).MaxDegreeLE 0
  fail_if_success have : ℕ := (parallelEdges ℕ).width _π
  trivial

example : (parallelEdges (Fin 3)).MaxDegreeLE 3 := by
  intro v
  cases v <;> simp [Multigraph.incidenceSet, parallelEdges]

example (π : Layout Bool) : (parallelEdges (Fin 3)).width π ≤ 3 := by
  simpa using (parallelEdges (Fin 3)).width_le_card π

/--
info: 'Cslib.Multigraph.toGraph_isLink' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Multigraph.toGraph_isLink

/--
info: 'Cslib.Multigraph.incidenceSet_toGraph' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Multigraph.incidenceSet_toGraph

end FiniteEdges

/-! ### 2. Infinite-cardinality ReadOnceNBP regressions (#1717) -/

section BranchingProgramCard

private def oneStep (U M : Type) (s : M) (edge : M → M → Prop) : ReadOnceNBP Unit U M where
  length := 1
  revealed t := if t = 0 then ∅ else univ
  revealed_zero := by simp
  revealed_length := by simp
  revealed_mono := by
    intro a b hab
    by_cases ha : a = 0
    · simp [ha]
    · have hb : b ≠ 0 := by omega
      simp [ha, hb]
  start := s
  accept := s
  Edge _ m _ m' := edge m m'

private theorem oneStep_accepted (U M : Type) (s : M) (edge : M → M → Prop)
    (h : edge s s) : (oneStep U M s edge).accepted = univ := by
  ext x
  constructor
  · intro _
    trivial
  · intro _
    exact ⟨fun _ => s, rfl, rfl, fun _ _ => h⟩

private theorem oneStep_unambiguous (U M : Type) (s : M) (edge : M → M → Prop) :
    (oneStep U M s edge).Unambiguous := by
  intro x γ δ hγ hδ t ht
  have h : t = 0 ∨ t = 1 := by
    change t ≤ 1 at ht
    omega
  rcases h with rfl | rfl
  · exact hγ.start.trans hδ.start.symm
  · exact hγ.accept.trans hδ.accept.symm

-- An infinite relation at a used step violates every finite capacity.
private def completePass : SameOrderPassNBP Unit Bool ℕ where
  passes := 1
  passes_pos := Nat.zero_lt_one
  length := 1
  revealed := (oneStep Bool ℕ 0 fun _ _ => True).revealed
  revealed_zero := by simp [oneStep]
  revealed_length := by simp [oneStep]
  revealed_mono := (oneStep Bool ℕ 0 fun _ _ => True).revealed_mono
  start := 0
  accept := 0
  Edge _ _ _ _ _ := True

example (C : ℕ) : ¬completePass.HasFiberBound C := by
  intro h
  have hfin : (univ : Set (ℕ × ℕ)).Finite :=
    (h 0 Nat.zero_lt_one 0 Nat.zero_lt_one (fun _ => false)).1
  exact infinite_univ hfin

private def allEdges : ReadOnceNBP Unit Bool ℕ :=
  oneStep Bool ℕ 0 fun _ _ => True

private theorem allEdges_infinite : (allEdges.edges 0).Infinite := by
  have h : allEdges.edges 0 = univ := by ext e; rfl
  rw [h]
  exact infinite_univ

example : (allEdges.edges 0).ncard = 0 := allEdges_infinite.ncard

example : True := by
  fail_if_success have : ℕ := allEdges.size
  trivial

private def twoLoops : ReadOnceNBP Unit Bool ℕ :=
  oneStep Bool ℕ 0 fun m m' => m = 0 ∧ m' = 0

private def loopCoordinate : twoLoops.newly 0 :=
  ⟨(), by simp [ReadOnceNBP.newly, twoLoops, oneStep]⟩

private def loopEdge (b : Bool) : ℕ × (twoLoops.newly 0 → Bool) × ℕ :=
  (0, fun _ => b, 0)

private theorem loopEdge_injective : Function.Injective loopEdge := by
  intro a b h
  exact congrArg (fun e => e.2.1 loopCoordinate) h

private theorem twoLoops_edges : twoLoops.edges 0 = range loopEdge := by
  ext ⟨m, a, m'⟩
  change (m = 0 ∧ m' = 0) ↔ ∃ b, loopEdge b = (m, a, m')
  constructor
  · rintro ⟨rfl, rfl⟩
    refine ⟨a loopCoordinate, Prod.ext rfl (Prod.ext ?_ rfl)⟩
    funext i
    exact congrArg a (Subsingleton.elim loopCoordinate i)
  · rintro ⟨b, h⟩
    exact ⟨(congrArg Prod.fst h).symm, (congrArg (fun e => e.2.2) h).symm⟩

private instance twoLoops_finite (t : Fin twoLoops.length) : Finite (twoLoops.edges t.val) := by
  have ht : t.val = 0 := by
    have := t.isLt
    change t.val < 1 at this
    omega
  have h : (twoLoops.edges t.val).Finite := by
    rw [ht, twoLoops_edges]
    exact finite_range loopEdge
  exact h.to_subtype

example : twoLoops.accepted = univ ∧ twoLoops.Unambiguous ∧ twoLoops.size = 2 := by
  refine ⟨oneStep_accepted _ _ _ _ ⟨rfl, rfl⟩, oneStep_unambiguous _ _ _ _, ?_⟩
  rw [ReadOnceNBP.size]
  change ∑ t ∈ Finset.range 1, (twoLoops.edges t).ncard = 2
  rw [Finset.sum_range_one, twoLoops_edges, ncard_range_of_injective loopEdge_injective]
  simp [Nat.card_eq_fintype_card]

private def natInputs : ReadOnceNBP Unit ℕ Unit :=
  oneStep ℕ Unit () fun _ _ => True

private theorem natInputs_accepted : natInputs.accepted = univ :=
  oneStep_accepted _ _ _ _ trivial

private theorem natInputs_peers (t : ℕ) (x : Unit → ℕ) : natInputs.sweep.peers t x = univ := by
  ext y
  rw [ReadOnceNBP.mem_peers_sweep, natInputs_accepted]
  simp

private theorem natInputs_future_infinite (x : Unit → ℕ) :
    (natInputs.sweep.futureSide 0 x).Infinite := by
  let i₀ : ↥(natInputs.revealed 0)ᶜ := ⟨(), by simp [natInputs, oneStep]⟩
  refine infinite_of_injective_forall_mem
    (f := fun n : ℕ => fun _ : ↥(natInputs.revealed 0)ᶜ => n) ?_ ?_
  · intro m n h
    exact congrFun h i₀
  · intro n
    exact ⟨fun _ => n, by rw [natInputs_peers]; trivial, rfl⟩

private theorem natInputs_past_infinite (x : Unit → ℕ) :
    (natInputs.sweep.pastSide 1 x).Infinite := by
  let i₁ : natInputs.revealed 1 := ⟨(), by simp [natInputs, oneStep]⟩
  refine infinite_of_injective_forall_mem
    (f := fun n : ℕ => fun _ : natInputs.revealed 1 => n) ?_ ?_
  · intro m n h
    exact congrFun h i₁
  · intro n
    exact ⟨fun _ => n, by rw [natInputs_peers]; trivial, rfl⟩

private theorem natInputs_past_zero (x : Unit → ℕ) :
    natInputs.sweep.pastSide 0 x = {fun _ => 0} := by
  ext a
  constructor
  · intro _
    refine mem_singleton_iff.mpr (funext fun i => ?_)
    exact False.elim (by simpa [ReadOnceNBP.sweep, natInputs, oneStep] using i.property)
  · intro ha
    obtain rfl := mem_singleton_iff.mp ha
    exact ⟨fun _ => 0, by rw [natInputs_peers]; trivial, rfl⟩

private theorem natInputs_future_one (x : Unit → ℕ) :
    natInputs.sweep.futureSide 1 x = {fun _ => 0} := by
  ext a
  constructor
  · intro _
    refine mem_singleton_iff.mpr (funext fun i => ?_)
    exact False.elim (by simpa [ReadOnceNBP.sweep, natInputs, oneStep] using i.property)
  · intro ha
    obtain rfl := mem_singleton_iff.mp ha
    exact ⟨fun _ => 0, by rw [natInputs_peers]; trivial, rfl⟩

example : ¬natInputs.SmallSides 1 := by
  intro h
  have hx : (fun _ => 0) ∈ natInputs.accepted := by rw [natInputs_accepted]; trivial
  rcases h 0 (Nat.zero_le _) _ hx with hpast | hfuture
  · rw [natInputs_past_zero, encard_singleton] at hpast
    norm_num at hpast
  · rw [encard_eq_top_iff.mpr (natInputs_future_infinite _)] at hfuture
    exact (not_lt_of_ge le_top) hfuture

example : natInputs.SmallSides 2 := by
  intro t ht x _
  have h : t = 0 ∨ t = 1 := by
    change t ≤ 1 at ht
    omega
  rcases h with rfl | rfl
  · left
    rw [natInputs_past_zero, encard_singleton]
    norm_num
  · right
    rw [natInputs_future_one, encard_singleton]
    norm_num

end BranchingProgramCard

/-! ### 3. Executable PairBound.Cert, PairAtlas, and Hypergraph checks -/

section ExecutableCerts

open Gaussian.PairBound.Cert in
example :
    cdiv (-4) 3 = -1 ∧ cdiv 7 0 = 0 ∧ cdiv (-4) (-3) = 3 ∧
    (let (left, right) := splitBox rootBoxI 0 97000000
     let check (i j : Nat) :=
       runSteps [left, right] [.splitAt 0 97000000, .sub i, .sub j] [rootBoxI]
     check 0 1 = true ∧ check 0 0 = false ∧ check 1 1 = false) ∧
    runSteps [] [.split 0] [rootBoxI] = false ∧ runSteps [] [.empty] [] = false ∧
    runSteps [] [] [] = true ∧
    axisMid rootBoxI 0 = 97140000 ∧ axisMid rootBoxI 5 = 0 ∧
    floorSqrt 99 = 9 ∧ ceilSqrt 99 = 10 ∧ ceilSqrt 100 = 10 ∧ floorSqrt 0 = 0 := by
  decide

example : Basis.pairCount Basis.copyRel Basis.copyRel (true, true) (true, true) = 1 ∧
    Basis.pairMatrix Basis.copyRel Basis.copyRel (true, true) (true, true) = true ∧
    Basis.andXorMatrix (true, false) (true, true) = true := by
  decide

open Cslib.Circuits.Frontier.Hypergraph Cslib.ForMathlib.ProbabilityTheory in
example :
    hyperCoeff 3 (18389141 / 100000000) (-19757453 / 100000000) = 26308698 / 5977679 ∧
    (4 : ℚ) < hyperCoeff 3 (17970677 / 100000000) (-18502061 / 100000000) ∧
    (6 : ℚ) < hyperCoeff 64 (2318347 / 50000000) (16272637 / 25000000) ∧
    qPolyPow [1, -1 / 2] 2 = [1, -1, 1 / 4] := by
  norm_num [hyperCoeff, qPolyPow, qPolyMul, qPolyAdd, qPolyScale]

end ExecutableCerts

/-! ### 4. Matched-edge pair-insertion layout on `K₄` and parallel-edge theta multigraph -/

section Matching

example : pairKey (1 : ℝ) 5 2 8 = 2 ∧ pairKey (2 : ℝ) 8 1 5 = 2 := by
  unfold pairKey
  norm_num

example : twoVertexCost true false false false = 1 ∧
    starCost true false true + starCost false false true = 2 := by
  decide

private def k4Src : Fin 6 → Fin 4
  | 0 => 0
  | 1 => 2
  | 2 => 0
  | 3 => 0
  | 4 => 1
  | 5 => 1

private def k4Tgt : Fin 6 → Fin 4
  | 0 => 1
  | 1 => 3
  | 2 => 2
  | 3 => 3
  | 4 => 2
  | 5 => 3

private def k4Graph : Multigraph (Fin 4) (Fin 6) := ⟨k4Src, k4Tgt⟩
private def k4Matching : Set (Fin 6) := {0, 1}

private def k4Score : Fin 6 → ℝ
  | 0 => -1
  | 1 => -1
  | 2 => -1
  | 3 => 1
  | 4 => 1
  | 5 => 1

private theorem k4Graph_edgeStraddles_all :
    ∀ v : Fin 4, k4Graph.EdgeStraddles k4Score 0 v := by
  intro v
  fin_cases v
  · exact ⟨⟨0, Or.inl rfl, by norm_num [k4Score]⟩, ⟨3, Or.inl rfl, by norm_num [k4Score]⟩⟩
  · exact ⟨⟨0, Or.inr rfl, by norm_num [k4Score]⟩, ⟨4, Or.inl rfl, by norm_num [k4Score]⟩⟩
  · exact ⟨⟨1, Or.inl rfl, by norm_num [k4Score]⟩, ⟨4, Or.inr rfl, by norm_num [k4Score]⟩⟩
  · exact ⟨⟨1, Or.inr rfl, by norm_num [k4Score]⟩, ⟨3, Or.inr rfl, by norm_num [k4Score]⟩⟩

example : k4Graph.matchingCost k4Matching k4Score 0 = 2 ∧
    {v | k4Graph.EdgeStraddles k4Score 0 v}.ncard = 4 := by
  have hall : {v | k4Graph.EdgeStraddles k4Score 0 v} = Set.univ :=
    Set.eq_univ_iff_forall.mpr k4Graph_edgeStraddles_all
  have hmat : k4Graph.matchedVertices k4Matching = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro v
    fin_cases v
    · exact ⟨0, Or.inl rfl, Or.inl rfl⟩
    · exact ⟨0, Or.inl rfl, Or.inr rfl⟩
    · exact ⟨1, Or.inr rfl, Or.inl rfl⟩
    · exact ⟨1, Or.inr rfl, Or.inr rfl⟩
  have hsingle : {v | v ∉ k4Graph.matchedVertices k4Matching ∧
      k4Graph.EdgeStraddles k4Score 0 v} = ∅ := by
    ext v; simp [hmat]
  have hany0 : k4Graph.PairStraddlesAny k4Score 0 0 :=
    ⟨⟨2, Or.inl ⟨Or.inl rfl, by decide⟩, by norm_num [k4Score]⟩,
      ⟨3, Or.inl ⟨Or.inl rfl, by decide⟩, by norm_num [k4Score]⟩⟩
  have hany1 : k4Graph.PairStraddlesAny k4Score 0 1 :=
    ⟨⟨2, Or.inl ⟨Or.inr rfl, by decide⟩, by norm_num [k4Score]⟩,
      ⟨4, Or.inl ⟨Or.inr rfl, by decide⟩, by norm_num [k4Score]⟩⟩
  have hnotboth0 : ¬k4Graph.PairStraddlesBoth k4Score 0 0 := by
    rintro ⟨-, ⟨f, hf, hlt⟩, -⟩
    fin_cases f <;> simp_all [k4Graph, Multigraph.incidenceSet, k4Src, k4Tgt, k4Score] <;>
      norm_num at hlt
  have hnotboth1 : ¬k4Graph.PairStraddlesBoth k4Score 0 1 := by
    rintro ⟨-, ⟨f, hf, hlt⟩, -⟩
    fin_cases f <;> simp_all [k4Graph, Multigraph.incidenceSet, k4Src, k4Tgt, k4Score] <;>
      norm_num at hlt
  have hA : {e | e ∈ k4Matching ∧ k4Graph.PairStraddlesAny k4Score 0 e} = k4Matching := by
    ext e
    constructor
    · exact And.left
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, hany0⟩
      · exact ⟨Or.inr rfl, hany1⟩
  have hB : {e | e ∈ k4Matching ∧ k4Graph.PairStraddlesBoth k4Score 0 e} = ∅ := by
    ext e
    simp only [Set.mem_empty_iff_false, iff_false, Set.mem_ofPred_eq, not_and]
    rintro (rfl | rfl)
    · exact hnotboth0
    · exact hnotboth1
  constructor
  · rw [Multigraph.matchingCost, hsingle, hA, hB, Set.ncard_empty]
    simp [k4Matching]
  · rw [hall, Set.ncard_univ, Nat.card_fin]

private def thetaGraph : Multigraph Bool (Fin 3) := ⟨fun _ => false, fun _ => true⟩

private def thetaScore : Fin 3 → ℝ
  | 0 => 0
  | 1 => -1
  | 2 => 1

example : thetaGraph.IsMatching ({0} : Set (Fin 3)) ∧
    (thetaGraph.edgeCut {v | thetaGraph.matchingKey {0} thetaScore v < 0}).ncard ≤
      thetaGraph.matchingCost {0} thetaScore 0 := by
  have hloop : thetaGraph.Loopless := fun _ => Bool.false_ne_true
  have h3 : ∀ v : Bool, (thetaGraph.incidenceSet v).ncard = 3 := by
    intro v
    have : thetaGraph.incidenceSet v = Set.univ := by
      ext e; cases v <;> simp [thetaGraph, Multigraph.incidenceSet]
    rw [this, Set.ncard_univ, Nat.card_fin]
  have hM : thetaGraph.IsMatching ({0} : Set (Fin 3)) := Set.pairwise_singleton _ _
  exact ⟨hM, thetaGraph.ncard_edgeCut_threshold_le_matchingCost hloop h3 hM thetaScore 0⟩

-- Both edges 0 and 2 straddle on both ends. Only edge 0 is selected, so marking
-- edge 2 clean must leave the full dirty cost unchanged.
example : thetaGraph.PairStraddlesBoth thetaScore 0 2 ∧
    thetaGraph.weightedMatchingCost {0} {0} (1 / 2) thetaScore 0 = 3 / 2 ∧
    thetaGraph.weightedMatchingCost {0} ∅ (1 / 2) thetaScore 0 = 2 ∧
    thetaGraph.weightedMatchingCost {0} {2} (1 / 2) thetaScore 0 = 2 := by
  have hinc (e : Fin 3) (v : Bool) : e ∈ thetaGraph.incidenceSet v := by
    cases v <;> simp [Multigraph.incidenceSet, thetaGraph]
  have hmat : thetaGraph.matchedVertices {0} = univ :=
    Set.eq_univ_iff_forall.mpr fun v => ⟨0, rfl, hinc 0 v⟩
  have hany : thetaGraph.PairStraddlesAny thetaScore 0 0 :=
    ⟨⟨1, Or.inl ⟨hinc _ _, by decide⟩, by norm_num [thetaScore]⟩,
      ⟨2, Or.inl ⟨hinc _ _, by decide⟩, by norm_num [thetaScore]⟩⟩
  have hboth : thetaGraph.PairStraddlesBoth thetaScore 0 0 := by
    constructor <;> exact ⟨⟨1, ⟨hinc _ _, by decide⟩, by norm_num [thetaScore]⟩,
      ⟨2, ⟨hinc _ _, by decide⟩, by norm_num [thetaScore]⟩⟩
  constructor
  · constructor <;> exact ⟨⟨1, ⟨hinc _ _, by decide⟩, by norm_num [thetaScore]⟩,
      ⟨0, ⟨hinc _ _, by decide⟩, by norm_num [thetaScore]⟩⟩
  have hsingle (P : Fin 3 → Prop) (h : P 0) : {e | e ∈ ({0} : Set (Fin 3)) ∧ P e} = {0} :=
    Set.Subset.antisymm (fun _ he => he.1) (Set.singleton_subset_iff.mpr ⟨rfl, h⟩)
  have hd : ({0} : Set (Fin 3)) \ {2} = {0} := by ext e; simp
  have hi : ({2} : Set (Fin 3)) ∩ {0} = ∅ := by simp
  simp only [Multigraph.weightedMatchingCost, hd, hi, inter_self, empty_inter, Set.sdiff_self,
    Set.sdiff_empty, hsingle _ hany, hsingle _ hboth, hmat]
  norm_num

end Matching

/-! ### 5. Irrational-weight ThresholdTop concrete evaluation -/

section ThresholdTop

example :
    let σ : Signature.{0} := { Op := PUnit, Arity := fun _ => 2 }
    let I : Interpretation σ Bool := fun _ f => f 0 && f 1
    let p : Program σ 2 1 := Program.empty.gate ⟨PUnit.unit, fun j => .input j⟩
    let T : ThresholdTop Bool 2 1 1 :=
      { weight := fun _ w b => if b then Wire.elim (fun _ => -1) (fun _ => -√2) w else 0
        bias := fun _ => 3
        combine := fun v => v 0 }
    T.eval p I ![true, true] = true ∧ T.eval p I ![true, false] = false := by
  intro σ I p T
  have heval (x : Fin 2 → Bool) :
      T.eval p I x = decide (3 + ((if x 0 then (-1 : ℝ) else 0) +
        (if x 1 then (-1 : ℝ) else 0) + (if (x 0 && x 1) then -√2 else 0)) < 0) := by
    dsimp only [ThresholdTop.eval, T]
    congr 1
    congr 1
    have hsum : (∑ w : Wire 2 1,
        (if p.trace I x w then Wire.elim (fun _ => (-1 : ℝ)) (fun _ => -√2) w else 0)) =
        ∑ s : Fin 2 ⊕ Fin 1,
          (if p.trace I x ((Wire.equiv 2 1).symm s) then
            Wire.elim (fun _ => (-1 : ℝ)) (fun _ => -√2) ((Wire.equiv 2 1).symm s) else 0) :=
      rfl
    rw [hsum, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one]
    change (3 : ℝ) + (((if x 0 then -1 else 0) + (if x 1 then -1 else 0)) +
      (if (x 0 && x 1) then -√2 else 0)) = _
    ring
  have hsqrt2 : (1 : ℝ) < √2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  constructor
  · rw [heval, decide_eq_true_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Bool.and_self,
      ↓reduceIte]
    linarith
  · rw [heval, decide_eq_false_iff_not, not_lt]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Bool.and_false,
      ↓reduceIte, Bool.false_eq_true]
    linarith

end ThresholdTop

section SameOrderPassNBPWitness

open Cslib.Circuits.Frontier

/-- Concrete 2-pass same-order deterministic BP on `Fin 2 → Bool` accepting `{x | x 0 = x 1}`
with 2-element state space `Bool` (concrete instance of `SameOrderPassNBP`). -/
private def eqSame2Pass : SameOrderPassNBP (Fin 2) Bool Bool where
  passes := 2
  passes_pos := by decide
  length := 2
  revealed t := {i : Fin 2 | i.val < t}
  revealed_zero := by
    ext i
    simp
  revealed_length := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact i.isLt
  revealed_mono _ _ hab _ hi := lt_of_lt_of_le hi hab
  start := false
  accept := true
  Edge p s m a m' :=
    if p = 0 then
      if hs0 : s = 0 then
        m' = a ⟨0, by
          subst hs0
          simp⟩
      else m' = m
    else if p = 1 then
      if hs1 : s = 1 then
        m' = (m == a ⟨1, by
          subst hs1
          simp⟩)
      else m' = m
    else m' = m

example : eqSame2Pass.Deterministic ∧ eqSame2Pass.accepted.Nonempty := by
  refine ⟨?_, ?_⟩
  · intro p _ s _ m a m₁ m₂ h₁ h₂
    dsimp only [eqSame2Pass] at h₁ h₂
    split_ifs at h₁ h₂ <;> exact h₁.trans h₂.symm
  · refine ⟨fun _ => false, fun p s =>
      match p, s with
      | 0, _ => false
      | _, 0 | _, 1 => false
      | _, _ => true, rfl, rfl, ?_, ?_⟩
    · intro p hp
      have hp0 : p = 0 := by
        change p + 1 < 2 at hp
        omega
      subst hp0
      rfl
    · intro p hp s hs
      have hp2 : p = 0 ∨ p = 1 := by
        change p < 2 at hp
        omega
      have hs2 : s = 0 ∨ s = 1 := by
        change s < 2 at hs
        omega
      rcases hp2 with rfl | rfl <;> rcases hs2 with rfl | rfl <;>
        simp [eqSame2Pass, SameOrderPassNBP.newly, domRestrict]

end SameOrderPassNBPWitness

end CslibFrontierTests.FrontierBoundaries
