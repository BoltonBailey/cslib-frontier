/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Problems.CSP.Unique
import CslibFrontier.Computability.Complexity.Problems.CircleOneTwoDomination.NPComplete
import CslibFrontier.Computability.Complexity.Problems.CircleOneTwoDomination.Proofs
import CslibFrontier.Computability.Complexity.Problems.Graph.Decoder
import CslibFrontier.Computability.Complexity.Problems.SuccinctCircuitValue
import CslibFrontier.Computability.Complexity.Problems.SuccinctGraph
import CslibFrontier.Computability.Complexity.Problems.ThreeDimensionalMatching
import CslibFrontier.Computability.Complexity.Problems.ThreePartition
import CslibFrontier.Computability.Complexity.Problems.USTCON.UniversalTraversal
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.DominatingSet
import CslibFrontier.Init

/-!
# Graph, CSP, 3DM, 3-Partition, Succinct Circuit/Graph, and USTCON Concrete Witnesses

Consolidated concrete witnesses for Unique CSP, Circle 1-2 Domination, `Graph.decoder`, 3DM,
3-Partition, Succinct Circuit Value, Succinct Graph Connectivity / `st`-Connectivity, and
USTCON UTS.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.Computability.Complexity.Problems.CSP.Unique

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-- Concrete 3-element domain `Fin 3` with a binary equality relation and an empty unary relation:
preserved by the unary constant polymorphism `0` (empty relations impose no condition), so `UCSP`
reduces to `USAT`, its complement reduces to `SAT`, and `UCSP` lies in `US`, `DP`, and `coNP`. -/
theorem witness_fin3_const_poly_with_empty_rel :
    let arity : Bool → ℕ := fun b => if b then 2 else 1
    let sem : Bool → List (Fin 3) → Bool
      | true, [a, b] => a == b
      | _, _ => false
    PolyTimeReducible (encCSP encBool encNat) encCNF (UCSP arity sem) USAT ∧
      PolyTimeReducible (encCSP encBool encNat) encCNF (UCSP arity sem)ᶜ SAT ∧
      UCSP arity sem ∈ US (encCSP encBool encNat) ∧
      UCSP arity sem ∈ DP (encCSP encBool encNat) ∧
      UCSP arity sem ∈ coNP (encCSP encBool encNat) := by
  intro arity sem
  have hpoly : CSP.HasPolymorphism arity sem (fun _ : Fin 1 → Fin 3 => 0) :=
    (CSP.hasPolymorphism_const_iff arity sem 0).mpr fun R hne => by
      cases R with
      | false =>
        obtain ⟨a, ha⟩ := hne
        simp [CSP.mem_relation_iff, arity, sem] at ha
      | true => rfl
  exact ⟨UCSP.polyTimeReducible_USAT _ _ _,
    UCSP.polyTimeReducible_compl_SAT_of_const _ _ _ 0 hpoly,
    UCSP.mem_US _ _ _, UCSP.mem_DP _ _ _, UCSP.mem_coNP_of_const _ _ _ 0 hpoly⟩

/-- Non-vacuity of `UCSP` on a 3-element domain: a binary equality constraint has 3 solutions
(hence not in `UCSP`), while pinning variable 0 to `1 : Fin 3` makes the solution unique. -/
theorem witness_fin3_unique_vs_nonunique :
    let arity : Bool → ℕ := fun b => if b then 2 else 1
    let sem : Bool → List (Fin 3) → Bool
      | true, [a, b] => a == b
      | false, [a] => a == 1
      | _, _ => false
    ([⟨true, [0, 1]⟩] : CSP Bool ℕ) ∉ UCSP arity sem ∧
      ([⟨true, [0, 1]⟩, ⟨false, [0]⟩] : CSP Bool ℕ) ∈ UCSP arity sem := by
  refine ⟨?_, ?_⟩
  · intro h
    obtain ⟨_, σ, _, huniq⟩ := UCSP.mem_iff.mp h
    have h0 := huniq (fun _ => 0) rfl 0 (by simp [CSP.vars])
    have h1 := huniq (fun _ => 1) rfl 0 (by simp [CSP.vars])
    exact absurd (h0.trans h1.symm) (by decide)
  · refine UCSP.mem_iff.mpr ⟨by simp [CSP.WellFormed], fun _ => 1, rfl, fun τ hτ v hv => ?_⟩
    simp only [CSP.eval, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      Constraint.eval, List.map_cons, List.map_nil, beq_iff_eq] at hτ
    simp only [CSP.vars, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact hτ.2
    · exact hτ.1.symm.trans hτ.2
    · exact hτ.2

/-- Unconditional `UCSP.mem_US` also covers the empty domain `Empty`. -/
theorem witness_empty_domain_mem_US :
    let encUnit : Unit ↪ List Bool := ⟨fun _ => [], fun _ _ _ => rfl⟩
    UCSP (D := Empty) (fun () => 1) (fun () _ => true) ∈ US (encCSP encUnit encNat) :=
  UCSP.mem_US _ _ _

end CslibFrontierTests.Computability.Complexity.Problems.CSP.Unique

namespace Cslib.Complexity.CircleOneTwoDominationTests

open Cslib.Logic.PL Cslib.Complexity Cslib.Complexity.CircleOneTwoDomination
open Cslib.ForMathlib.SimpleGraph (IsDominatingSet isDominatingSet_iff)

/-! ### `[1, 2]`-domination upper- and lower-bound witnesses on the claw `K_{1,3}` -/

/-- The claw graph `K_{1,3}` with center `0` and leaves `1, 2, 3`. -/
private def claw : Graph :=
  ⟨[0, 1, 2, 3], [(0, 1), (0, 2), (0, 3)]⟩

-- Choosing the center `{0}` gives every leaf exactly one selected neighbor.
example : IsOneTwoDominatingSet claw {0} := by decide

-- Choosing all three leaves `{1, 2, 3}` dominates every vertex in `claw`, yet fails
-- `IsOneTwoDominatingSet` because the unselected center `0` has 3 selected neighbors (> 2).
example : IsDominatingSet claw.induced ({⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} :
    Finset {v // v ∈ claw.vertices}) := by
  rw [isDominatingSet_iff]
  intro ⟨v, hv⟩
  have hv' : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by simpa [claw] using hv
  rcases hv' with rfl | rfl | rfl | rfl
  · exact Or.inr ⟨⟨1, by decide⟩, by simp, by simp [claw, Graph.toSimpleGraph_adj]⟩
  · exact Or.inl (by simp)
  · exact Or.inl (by simp)
  · exact Or.inl (by simp)

example : ¬ IsOneTwoDominatingSet claw {1, 2, 3} := by decide

-- Choosing `{1, 2}` leaves vertex `3` with zero selected neighbors (lower bound `1 ≤` fails).
example : ¬ IsOneTwoDominatingSet claw {1, 2} := by decide

-- The full vertex set is vacuously `[1, 2]`-dominating.
example : IsOneTwoDominatingSet claw {0, 1, 2, 3} := by decide

-- Selecting an undeclared vertex is rejected.
example : ¬ IsOneTwoDominatingSet claw {0, 99} := by decide

/-- Explicit circle-chord placement of `K_{1,3}` in `[0, 8)`: chord `0 ↦ (0, 4)` crosses the
three pairwise-nested chords `1 ↦ (1, 7)`, `2 ↦ (2, 6)`, `3 ↦ (3, 5)`. -/
private theorem claw_isCircleChordGraph : IsCircleChordGraph claw.induced := by
  refine ⟨8, fun v => v.val, fun v => if v.val = 0 then 4 else 8 - v.val,
    fun ⟨v, hv⟩ => ?_, fun ⟨u, hu⟩ ⟨v, hv⟩ huv => ?_, fun ⟨u, hu⟩ ⟨v, hv⟩ huv => ?_⟩
  · have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by simpa [claw] using hv
    rcases this with rfl | rfl | rfl | rfl <;> simp
  · have hu' : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by simpa [claw] using hu
    have hv' : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by simpa [claw] using hv
    have hne : u ≠ v := fun h => huv (Subtype.ext h)
    rcases hu' with rfl | rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hne | simp
  · have hu' : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by simpa [claw] using hu
    have hv' : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by simpa [claw] using hv
    have hne : u ≠ v := fun h => huv (Subtype.ext h)
    rw [Graph.induced_adj, ← Graph.adjBool_eq_true_iff]
    rcases hu' with rfl | rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hne | simp [claw, Graph.adjBool, ChordsAlternate]

/-- Positive decision-problem instance: `K_{1,3}` is a circle graph with `[1, 2]`-dominating set
`{0}` of size `1`. -/
theorem witness_claw_mem :
    (⟨claw, 1⟩ : CircleOneTwoDominationInstance) ∈ CircleOneTwoDomination :=
  ⟨claw_isCircleChordGraph, {0}, by decide, by decide⟩

/-- Negative decision-problem instance: `K_{1,3}` has no `[1, 2]`-dominating set of size `0`. -/
theorem witness_claw_zero_notMem :
    (⟨claw, 0⟩ : CircleOneTwoDominationInstance) ∉ CircleOneTwoDomination := by
  rintro ⟨-, D, hD, hcard⟩
  have hD0 : D = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
  subst hD0
  have h1 := (hD.2 0 (by simp [claw]) (by simp)).1
  simp at h1

/-! ### Encoding boundary witness: self-loops, duplicate/reversed edges, undeclared endpoints -/

/-- `K_{1,2}` on `{0, 1, 2}` polluted with a self-loop `(0, 0)`, a duplicate reversed edge `(1, 0)`,
a repeated vertex entry `0`, and an edge `(0, 99)` to an undeclared vertex. -/
private def noisyPath : Graph :=
  ⟨[0, 0, 1, 2], [(0, 1), (1, 0), (0, 2), (0, 0), (0, 99)]⟩

-- Vertex `0` still has exactly two neighbors in `{1, 2}` despite the self-loop and duplicate edge.
example : IsOneTwoDominatingSet noisyPath {1, 2} := by decide

/-! ### Non-vacuous reduction witness on an `IsExactThreeDistinct` formula with repetition -/

/-- `(x₀ ∨ x₁ ∨ x₂) ∧ (¬x₀ ∨ x₃ ∨ x₄)`: two exact-three distinct clauses, one repetition. -/
private def sampleFormula : CNF ℕ :=
  [[(0, true), (1, true), (2, true)], [(0, false), (3, true), (4, true)]]

private theorem sampleFormula_exact : sampleFormula.IsExactThreeDistinct := by
  intro c hc
  simp only [sampleFormula, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> decide

private theorem sampleFormula_sat : sampleFormula.Satisfiable :=
  ⟨fun v ↦ v = 0 ∨ v = 3, by decide⟩

-- `repetitionCount = 1`, so `reductionBound = 7 * 2 + 2 * 1 = 16`.
example : repetitionCount sampleFormula = 1 := by decide
example : reductionBound sampleFormula = 16 := by decide

-- Non-vacuous circle-graph and gadget correctness instantiation.
example : IsCircleChordGraph (reductionGraph sampleFormula).induced :=
  reductionGraph_isCircleChordGraph sampleFormula_exact

example : ∃ D : Finset ℕ, IsOneTwoDominatingSet (reductionGraph sampleFormula) D ∧ D.card = 16 :=
  sat_imp_dom sampleFormula_exact sampleFormula_sat

example : sampleFormula.Satisfiable :=
  let ⟨_, hD, hcard⟩ := sat_imp_dom sampleFormula_exact sampleFormula_sat
  dom_imp_sat sampleFormula_exact hD hcard.le

/-- Positive reduction witness: `toInstance sampleFormula` lies in `CircleOneTwoDomination` with
target bound `16`. -/
theorem witness_toInstance_sat_mem : toInstance sampleFormula ∈ CircleOneTwoDomination :=
  (toInstance_mem_iff sampleFormula).mpr ⟨sampleFormula_exact, sampleFormula_sat⟩

example : (toInstance sampleFormula).bound = 16 := by decide

/-- Unsatisfiable exact-three distinct-variable formula: all 8 clauses over `{x₀, x₁, x₂}`. -/
private def unsatFormula : CNF ℕ :=
  [[(0, true), (1, true), (2, true)], [(0, true), (1, true), (2, false)],
   [(0, true), (1, false), (2, true)], [(0, true), (1, false), (2, false)],
   [(0, false), (1, true), (2, true)], [(0, false), (1, true), (2, false)],
   [(0, false), (1, false), (2, true)], [(0, false), (1, false), (2, false)]]

private theorem unsatFormula_notMem_EUThreeSAT : unsatFormula ∉ EUThreeSAT := by
  rintro ⟨_, τ, hτ⟩
  cases h0 : τ 0 <;> cases h1 : τ 1 <;> cases h2 : τ 2 <;>
    simp [unsatFormula, CNF.eval, Clause.eval, Literal.eval, h0, h1, h2] at hτ

/-- Negative reduction witness: an unsatisfiable `EUThreeSAT` formula maps outside
`CircleOneTwoDomination`. -/
theorem witness_toInstance_unsat_notMem :
    toInstance unsatFormula ∉ CircleOneTwoDomination := by
  rw [toInstance_mem_iff]
  exact unsatFormula_notMem_EUThreeSAT

/-- Malformed CNF input: satisfiable as raw CNF, but violates distinct variables inside a
clause. -/
private def malformedFormula : CNF ℕ :=
  [[(0, true), (0, false), (1, true)]]

/-- Syntax-guard witness: `toInstance` maps malformed formulas to the rejection instance
`⟨⟨[0], []⟩, 0⟩ ∉ CircleOneTwoDomination`. -/
theorem witness_toInstance_malformed_notMem :
    toInstance malformedFormula ∉ CircleOneTwoDomination := by
  rw [toInstance_mem_iff]
  rintro ⟨hexact, -⟩
  have h := hexact [(0, true), (0, false), (1, true)] (by simp [malformedFormula])
  exact absurd h (by decide)

example : toInstance malformedFormula = ⟨⟨[0], []⟩, 0⟩ := by
  have h : EUThreeSAT.syntaxCheck malformedFormula = false := by decide
  simp [toInstance, h]

end Cslib.Complexity.CircleOneTwoDominationTests

namespace CslibFrontierTests.ThreeDimensionalMatching

open Cslib.Complexity

namespace CslibFrontierTests.Computability.Complexity.Problems.ThreeDimensionalMatching

/-- End-to-end check verifying `NP`-completeness of `ThreeDM` under unary encoding `encThreeDM`,
membership of a satisfiable size-`2` instance and the empty `size = 0` instance, non-membership of
an unsatisfiable size-`2` instance and an out-of-range instance, and `isThreeDM_iff_nodup`. -/
example :
    NPComplete encThreeDM ThreeDM ∧
      (⟨2, [⟨0, 1, 0⟩, ⟨1, 0, 1⟩]⟩ : ThreeDMInstance) ∈ ThreeDM ∧
      (⟨0, []⟩ : ThreeDMInstance) ∈ ThreeDM ∧
      (⟨2, [⟨0, 0, 0⟩, ⟨0, 1, 1⟩]⟩ : ThreeDMInstance) ∉ ThreeDM ∧
      (⟨1, [⟨0, 0, 0⟩, ⟨1, 0, 0⟩]⟩ : ThreeDMInstance) ∉ ThreeDM ∧
      IsThreeDM ⟨2, [⟨0, 1, 0⟩, ⟨1, 0, 1⟩]⟩ [⟨0, 1, 0⟩, ⟨1, 0, 1⟩] := by
  have hyes : IsThreeDM ⟨2, [⟨0, 1, 0⟩, ⟨1, 0, 1⟩]⟩ [⟨0, 1, 0⟩, ⟨1, 0, 1⟩] :=
    isThreeDM_iff_nodup.mpr ⟨by decide, fun _ h => h, rfl, by decide, by decide, by decide,
      by decide⟩
  refine ⟨ThreeDM_npComplete, ⟨by decide, _, hyes⟩,
    ⟨by decide, [], fun _ h => h, .refl _, .refl _, .refl _⟩, ?_, ?_, hyes⟩
  · rintro ⟨_, M, hM⟩
    have hmem : 1 ∈ M.map ThreeDMTriple.w := hM.perm_w.symm.subset (by decide)
    obtain ⟨t, ht, htw⟩ := List.mem_map.mp hmem
    rcases List.mem_cons.mp (hM.subset_triples t ht) with rfl | h
    · simp at htw
    · rcases List.mem_singleton.mp h with rfl
      simp at htw
  · rintro ⟨hbounds, -⟩
    have hlt := (hbounds ⟨1, 0, 0⟩ (by decide)).1
    exact Nat.lt_irrefl 1 hlt

/-- Client witness for `ThreeDM.reduce_mem_iff` on a concrete positive 1-in-3 SAT formula. -/
example :
    ThreeDM.reduce [[(0, true), (1, true), (2, true)]] ∈ ThreeDM := by
  rw [ThreeDM.reduce_mem_iff, PositiveOneInExactThreeSATThree.mem_iff_syntaxCheck]
  exact ⟨by decide, fun v => decide (v = 0), by decide⟩

end CslibFrontierTests.Computability.Complexity.Problems.ThreeDimensionalMatching

end CslibFrontierTests.ThreeDimensionalMatching

namespace CslibFrontierTests.Computability.Complexity.Problems.ThreePartition

open Cslib.Complexity

/-- Concrete positive instance: `[4, 5, 6, 4, 5, 6]` partitions into two triples summing to `15`. -/
def yesInst : ThreePartitionInstance := ⟨[4, 5, 6, 4, 5, 6], 2, 15⟩

/-- Concrete valid negative instance: `[5, 5, 5, 5, 6, 8]` satisfies `Valid` (`17 < 4 * s` and
`2 * s < 17`, total `34 = 2 * 17`), yet no triple sums to `17`. -/
def noInst : ThreePartitionInstance := ⟨[5, 5, 5, 5, 6, 8], 2, 17⟩

/-- Concrete boundary invalid instance: `[1, 2, 3]` sums to `6` with `3` items, but violates the
strict size bounds `6 < 4 * s` and `2 * s < 6`. -/
def invalidInst : ThreePartitionInstance := ⟨[1, 2, 3], 1, 6⟩

/-- `yesInst` belongs to `ThreePartition`. -/
theorem yesInst_mem : yesInst ∈ ThreePartition :=
  ⟨⟨by decide, by decide, by decide, by decide⟩,
    fun i => if i.val < 3 then ⟨0, by decide⟩ else ⟨1, by decide⟩, by
      dsimp only [IsThreePartition]
      decide⟩

/-- Every group of a valid 3-partition of `yesInst` has size `3`. -/
example (assign : Fin yesInst.numbers.length → Fin yesInst.numGroups)
    (h : IsThreePartition yesInst assign) (j : Fin yesInst.numGroups) :
    (Finset.univ.filter fun i => assign i = j).card = 3 :=
  fiber_card_eq_three ⟨by decide, by decide, by decide, by decide⟩ h j

/-- `noInst` is a valid instance not in `ThreePartition`. -/
theorem noInst_valid_and_notMem : noInst.Valid ∧ noInst ∉ ThreePartition := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, ?_⟩
  rintro ⟨hvalid, assign, hpart⟩
  have hno : ∀ F : Finset (Fin 6), F.card = 3 →
      F.sum (fun i => noInst.numbers[i]) ≠ 17 := by decide
  exact hno _ (fiber_card_eq_three hvalid hpart ⟨0, by decide⟩) (hpart ⟨0, by decide⟩)

/-- `invalidInst` fails validity and is not in `ThreePartition`. -/
example : ¬ invalidInst.Valid ∧ invalidInst ∉ ThreePartition := by
  have hnv : ¬ invalidInst.Valid := fun hv => by
    have hlt := (hv.bounds 1 (by decide)).1
    dsimp only [invalidInst] at hlt
    omega
  exact ⟨hnv, fun h => hnv h.1⟩

/-- End-to-end reduction and completeness witnesses exercising `ThreePartition.toThreePartition`,
`ThreePartition_npComplete_unary`, and `ThreePartition_npComplete`. -/
example :
    NPComplete encThreePartitionUnary ThreePartition ∧
      NPComplete encThreePartition ThreePartition ∧
      ThreePartition.toThreePartition ⟨2, [⟨0, 1, 0⟩, ⟨1, 0, 1⟩]⟩ ∈ ThreePartition ∧
      ThreePartition.toThreePartition ⟨0, []⟩ ∈ ThreePartition ∧
      ThreePartition.toThreePartition ⟨2, [⟨0, 0, 0⟩, ⟨0, 1, 1⟩]⟩ ∉ ThreePartition := by
  have hyes3dm : (⟨2, [⟨0, 1, 0⟩, ⟨1, 0, 1⟩]⟩ : ThreeDMInstance) ∈ ThreeDM :=
    ⟨by decide, [⟨0, 1, 0⟩, ⟨1, 0, 1⟩],
      isThreeDM_iff_nodup.mpr ⟨by decide, fun _ h => h, rfl, by decide, by decide, by decide,
        by decide⟩⟩
  have hempty3dm : (⟨0, []⟩ : ThreeDMInstance) ∈ ThreeDM :=
    ⟨by decide, [], fun _ h => h, .refl _, .refl _, .refl _⟩
  have hno3dm : (⟨2, [⟨0, 0, 0⟩, ⟨0, 1, 1⟩]⟩ : ThreeDMInstance) ∉ ThreeDM := by
    rintro ⟨_, M, hM⟩
    have hmem : 1 ∈ M.map ThreeDMTriple.w := hM.perm_w.symm.subset (by decide)
    obtain ⟨t, ht, htw⟩ := List.mem_map.mp hmem
    rcases List.mem_cons.mp (hM.subset_triples t ht) with rfl | h
    · simp at htw
    · rcases List.mem_singleton.mp h with rfl
      simp at htw
  exact ⟨ThreePartition_npComplete_unary, ThreePartition_npComplete,
    (ThreePartition.toThreePartition_mem_iff _).mpr hyes3dm,
    (ThreePartition.toThreePartition_mem_iff _).mpr hempty3dm,
    fun h => hno3dm ((ThreePartition.toThreePartition_mem_iff _).mp h)⟩

end CslibFrontierTests.Computability.Complexity.Problems.ThreePartition

namespace CslibFrontierTests.USTCON.UniversalTraversal

open Cslib.Complexity Cslib.RotationMap

/-- `[0]` is a concrete `(2, 1)`-universal traversal sequence: in any connected `1`-regular
`RotationMap (Fin 2) (Fin 1)`, port `0` swaps the two vertices. -/
example : IsUniversalTraversalSequence 2 1 [(0 : Fin 1)] := by
  intro G hconn s t
  by_cases hst : s = t
  · exact ⟨0, Nat.zero_le _, hst⟩
  · refine ⟨1, le_rfl, ?_⟩
    rw [G.walkAt_succ_of_lt _ (by decide), G.walkAt_zero]
    change G.neighbor s 0 = t
    have hne : G.neighbor s 0 ≠ s := by
      intro hself
      obtain ⟨w⟩ := hconn s t
      cases w with
      | nil => exact hst rfl
      | @cons _ y _ hsy _ =>
        obtain ⟨hne', p, hp⟩ := G.toSimpleGraph_adj.mp hsy
        have hp0 : p = 0 := Subsingleton.elim p 0
        rw [hp0, hself] at hp
        exact hne' hp
    refine Fin.ext ?_
    have h1 := (G.neighbor s 0).isLt
    have h2 := s.isLt
    have h3 := t.isLt
    have hne' : (G.neighbor s 0).val ≠ s.val := fun h => hne (Fin.ext h)
    have hst' : s.val ≠ t.val := fun h => hst (Fin.ext h)
    omega

/-- Degenerate boundary checks (`n = 0`, `n = 1`, `d = 0`) require no lower-bound hypotheses. -/
example :
    (∃ σ : List (Fin 2), σ.length ≤ 0 ∧ IsComponentUniversalTraversalSequence 0 2 σ) ∧
    (∃ σ : List (Fin 0), σ.length ≤ 0 ∧ IsUniversalTraversalSequence 3 0 σ) :=
  ⟨exists_componentUniversalTraversalSequence 0 2, exists_universalTraversalSequence 3 0⟩

/-- Non-vacuous instantiation of the AKLLR UTS existence theorem at `(n, d) = (3, 2)`. -/
example :
    ∃ σ : List (Fin 2),
      σ.length ≤ 8 * 2 ^ 2 * 3 ^ 3 * (Nat.clog 2 (3 * 2 + 2) + 1) ∧
      IsUniversalTraversalSequence 3 2 σ :=
  exists_universalTraversalSequence 3 2

/-- Concrete rotation-map transitions and `USTCON` polarity witnesses on `edgeTwo` (connected) and
`emptyTwo` (disconnected). -/
example :
    (USTCONInstance.edgeTwo.toRotationMap 2 le_rfl).neighbor
      USTCONInstance.edgeTwo.s 1 = USTCONInstance.edgeTwo.t ∧
    (USTCONInstance.emptyTwo.toRotationMap 2 le_rfl).neighbor
      USTCONInstance.emptyTwo.s 1 = USTCONInstance.emptyTwo.s ∧
    ∀ {σ : List (Fin 2)}, IsComponentUniversalTraversalSequence 2 2 σ →
      (∃ i ≤ σ.length,
        (USTCONInstance.edgeTwo.toRotationMap 2 le_rfl).walkAt
          (USTCONInstance.edgeTwo.s, fun j : Fin σ.length => σ[j.val]) i =
          USTCONInstance.edgeTwo.t) ∧
      ¬ (∃ i ≤ σ.length,
        (USTCONInstance.emptyTwo.toRotationMap 2 le_rfl).walkAt
          (USTCONInstance.emptyTwo.s, fun j : Fin σ.length => σ[j.val]) i =
          USTCONInstance.emptyTwo.t) := by
  refine ⟨by decide, by decide, fun hσ => ⟨?_, ?_⟩⟩
  · exact (USTCONInstance.edgeTwo.mem_USTCON_iff_exists_walkAt_of_componentUTS le_rfl hσ).mp
      USTCONInstance.edgeTwo_mem_USTCON
  · intro hwalk
    exact USTCONInstance.emptyTwo_notMem_USTCON
      ((USTCONInstance.emptyTwo.mem_USTCON_iff_exists_walkAt_of_componentUTS le_rfl hσ).mpr hwalk)

end CslibFrontierTests.USTCON.UniversalTraversal

namespace CslibFrontierTests.Computability.Complexity.Problems.SuccinctGraph

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity

private def trueCirc2 : Circuit signature 2 1 :=
  ⟨((Program.empty (σ := signature)).gate ⟨Op.not, ![.input 0]⟩).gate
      ⟨Op.or, ![.input 0, .gate 0]⟩,
    ![.gate 1]⟩

private def falseCirc2 : Circuit signature 2 1 :=
  ⟨((Program.empty (σ := signature)).gate ⟨Op.not, ![.input 0]⟩).gate
      ⟨Op.and, ![.input 0, .gate 0]⟩,
    ![.gate 1]⟩

private def asymCirc2 : Circuit signature 2 1 :=
  ⟨((Program.empty (σ := signature)).gate ⟨Op.not, ![.input 0]⟩).gate
      ⟨Op.and, ![.gate 0, .input 1]⟩,
    ![.gate 1]⟩

private def completeGraph1 : SuccinctGraphInstance := ⟨1, ⟨2, trueCirc2⟩⟩
private def emptyGraph1 : SuccinctGraphInstance := ⟨1, ⟨2, falseCirc2⟩⟩
private def asymGraph1 : SuccinctGraphInstance := ⟨1, ⟨2, asymCirc2⟩⟩

private def singletonGraph0 : SuccinctGraphInstance :=
  ⟨0, ⟨0, ⟨(Program.empty (σ := signature)).gate ⟨Op.const false, Fin.elim0⟩, ![.gate 0]⟩⟩⟩

private def illFormedGraph : SuccinctGraphInstance :=
  ⟨1, ⟨1, ⟨Program.empty (σ := signature), ![.input 0]⟩⟩⟩

private theorem bit1_cases (u : Fin 1 → Bool) : u = ![false] ∨ u = ![true] := by
  cases h : u 0
  · left
    funext i
    fin_cases i
    exact h
  · right
    funext i
    fin_cases i
    exact h

private theorem ofList1_eq (b : Bool) : BitString.ofList 1 [b] = ![b] := by
  funext i
  fin_cases i
  rfl

/-- `K₂` lies in `SuccinctConn`, `([false], [true])` lies in `SuccinctSTConn`, `toSimpleGraph`
remains loopless despite `rawAdj [false] [false] = true`, and endpoint-length mismatch excludes a
well-formed graph from `SuccinctSTConn`. -/
example :
    completeGraph1 ∈ SuccinctConn ∧
    (⟨completeGraph1, [false], [true]⟩ : SuccinctSTGraphInstance) ∈ SuccinctSTConn ∧
    completeGraph1.rawAdj [false] [false] = true ∧
    ¬completeGraph1.toSimpleGraph.Adj ![false] ![false] ∧
    (⟨completeGraph1, [], [true]⟩ : SuccinctSTGraphInstance) ∉ SuccinctSTConn := by
  have hne : (![false] : Fin 1 → Bool) ≠ ![true] := fun h => by
    have := congrFun h 0
    cases this
  have hadj01 : completeGraph1.toSimpleGraph.Adj ![false] ![true] := ⟨hne, by decide⟩
  have hconn : completeGraph1.toSimpleGraph.Connected := by
    refine ⟨fun u v => ?_⟩
    rcases bit1_cases u with rfl | rfl <;> rcases bit1_cases v with rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact hadj01.reachable
    · exact hadj01.reachable.symm
    · exact SimpleGraph.Reachable.refl _
  refine ⟨⟨rfl, hconn⟩, ⟨⟨rfl, rfl, rfl⟩, ?_⟩, by decide, fun h => h.1 rfl,
    fun ⟨⟨_, hlen, _⟩, _⟩ => by cases hlen⟩
  change completeGraph1.toSimpleGraph.Reachable (BitString.ofList 1 [false])
    (BitString.ofList 1 [true])
  rw [ofList1_eq, ofList1_eq]
  exact hadj01.reachable

/-- `E₂` is neither connected nor `(0, 1)`-reachable, while reflexive `src = dst` still lies in
`SuccinctSTConn`. -/
example :
    emptyGraph1 ∉ SuccinctConn ∧
    (⟨emptyGraph1, [false], [true]⟩ : SuccinctSTGraphInstance) ∉ SuccinctSTConn ∧
    (⟨emptyGraph1, [false], [false]⟩ : SuccinctSTGraphInstance) ∈ SuccinctSTConn := by
  have hnoAdj : ∀ u v : Fin 1 → Bool, ¬emptyGraph1.toSimpleGraph.Adj u v := by
    intro u v ⟨_, h⟩
    rcases bit1_cases u with rfl | rfl <;> rcases bit1_cases v with rfl | rfl <;>
      exact absurd h (by decide)
  have hnoReach : ¬emptyGraph1.toSimpleGraph.Reachable ![false] ![true] := by
    have hwalk : ∀ {u v : Fin 1 → Bool}, emptyGraph1.toSimpleGraph.Walk u v → u = v := by
      intro u v w
      induction w with
      | nil => rfl
      | cons hadj _ _ => exact absurd hadj (hnoAdj _ _)
    rintro ⟨w⟩
    have := congrFun (hwalk w) 0
    cases this
  refine ⟨fun ⟨_, hc⟩ => hnoReach (hc.preconnected ![false] ![true]), fun ⟨_, hr⟩ => ?_,
    ⟨⟨rfl, rfl, rfl⟩, SimpleGraph.Reachable.refl _⟩⟩
  change emptyGraph1.toSimpleGraph.Reachable (BitString.ofList 1 [false])
    (BitString.ofList 1 [true]) at hr
  rw [ofList1_eq, ofList1_eq] at hr
  exact hnoReach hr

/-- Asymmetric raw circuit (`rawAdj [false] [true] = true`, `rawAdj [true] [false] = false`)
symmetrizes to an undirected edge in both directions, yields a connected `SuccinctConn` instance,
and independently right-pads short `u` with `false` rather than shifting `v` left. -/
example :
    asymGraph1.rawAdj [false] [true] = true ∧
    asymGraph1.rawAdj [true] [false] = false ∧
    asymGraph1.rawAdj [] [true] = true ∧
    asymGraph1.rawAdj [] [] = false ∧
    asymGraph1.toSimpleGraph.Adj ![true] ![false] ∧
    asymGraph1 ∈ SuccinctConn := by
  have hne : (![true] : Fin 1 → Bool) ≠ ![false] := fun h => by
    have := congrFun h 0
    cases this
  have hadj10 : asymGraph1.toSimpleGraph.Adj ![true] ![false] := ⟨hne, by decide⟩
  have hconn : asymGraph1.toSimpleGraph.Connected := by
    refine ⟨fun u v => ?_⟩
    rcases bit1_cases u with rfl | rfl <;> rcases bit1_cases v with rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact hadj10.reachable.symm
    · exact hadj10.reachable
    · exact SimpleGraph.Reachable.refl _
  exact ⟨by decide, by decide, by decide, by decide, hadj10, ⟨rfl, hconn⟩⟩

/-- Boundary witnesses: `numBits = 0` (`1`-vertex graph) is connected and `([], [])`-reachable,
whereas ill-formed arity (`1 ≠ 2 * 1`) excludes an instance from both problems. -/
example :
    singletonGraph0 ∈ SuccinctConn ∧
    (⟨singletonGraph0, [], []⟩ : SuccinctSTGraphInstance) ∈ SuccinctSTConn ∧
    illFormedGraph ∉ SuccinctConn ∧
    (⟨illFormedGraph, [false], [false]⟩ : SuccinctSTGraphInstance) ∉ SuccinctSTConn := by
  refine ⟨⟨rfl, ⟨fun u v => ?_⟩⟩, ⟨⟨rfl, rfl, rfl⟩, SimpleGraph.Reachable.refl _⟩,
    fun ⟨hwf, _⟩ => (by cases hwf), fun ⟨⟨hwf, _, _⟩, _⟩ => (by cases hwf)⟩
  have huv : u = v := funext fun i : Fin 0 => i.elim0
  rw [huv]

end CslibFrontierTests.Computability.Complexity.Problems.SuccinctGraph

namespace CslibFrontierTests.Computability.Complexity.Problems.SuccinctCVP

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity

private def inst0True : SuccinctCVPInstance :=
  ⟨0, ([(.const false, []), (.const true, [])], [1, 0, 0])⟩

private def inst0False : SuccinctCVPInstance :=
  ⟨0, ([(.const false, [])], [0, 0, 0])⟩

private def inst0NotCycle : SuccinctCVPInstance :=
  ⟨0, ([(.const false, []), (.const true, [])], [0, 1, 0])⟩

private def inst0BadTag : SuccinctCVPInstance :=
  ⟨0, ([(.const false, []), (.const true, [])], [1, 0, 1])⟩

private def inst1Not : SuccinctCVPInstance :=
  ⟨1, ([(.const false, [])], [1, 0, 1, 1, 1])⟩

private def inst1SelfLoop : SuccinctCVPInstance :=
  ⟨1, ([(.const false, [])], [1, 0, 1, 0, 1])⟩

private def inst2Accept : SuccinctCVPInstance :=
  ⟨2, ([(.const false, []), (.not, [0]), (.and, [0, 1]), (.and, [3, 1])],
    [0, 4, 5, 4, 2, 5, 4])⟩

private def inst2Reject : SuccinctCVPInstance :=
  ⟨2, ([(.const false, []), (.not, [0]), (.and, [0, 1]), (.and, [3, 1])],
    [0, 4, 5, 2, 2, 5, 4])⟩

private def instBadOutLen : SuccinctCVPInstance :=
  ⟨0, ([(.const true, [])], [0, 0])⟩

private def instBadOutWire : SuccinctCVPInstance :=
  ⟨0, ([(.const true, [])], [0, 0, 2])⟩

/-- Executable accept witnesses for `SuccinctCVP` (`numBits = 0`, `numBits = 1`, and
`numBits = 2`). -/
example : inst0True ∈ SuccinctCVP ∧ inst1Not ∈ SuccinctCVP ∧ inst2Accept ∈ SuccinctCVP := by
  decide

/-- Executable reject witnesses for `SuccinctCVP` (`numBits = 0` and `numBits = 2`). -/
example : inst0False ∉ SuccinctCVP ∧ inst2Reject ∉ SuccinctCVP := by
  decide

/-- Malformed-input rejection examples (acyclic self-loops, bad operation tags, invalid code
arity/wire indices). -/
example :
    inst0NotCycle ∉ SuccinctCVP ∧
    inst0BadTag ∉ SuccinctCVP ∧
    inst1SelfLoop ∉ SuccinctCVP ∧
    instBadOutLen ∉ SuccinctCVP ∧
    instBadOutWire ∉ SuccinctCVP := by
  decide

/-- Expanded typed-circuit agreement for `inst2Accept` via `SuccinctCVPInstance.toCircuit_eval`. -/
example : ∃ h : inst2Accept.WellFormed,
    (inst2Accept.toCircuit h).eval Boolean.interpretation Fin.elim0 0 = true := by
  refine ⟨by decide, ?_⟩
  rw [SuccinctCVPInstance.toCircuit_eval]
  decide

end CslibFrontierTests.Computability.Complexity.Problems.SuccinctCVP

namespace CslibFrontierTests.Computability.Complexity.Problems.Graph.Decoder

open Cslib.Complexity Turing.MultiTapeTM

/-- Canonical round-trip decoding on empty, simple, and noisy (duplicate vertices, self-loop,
undeclared endpoint) encoded graphs. -/
example :
    let gEmpty : Graph := ⟨[], []⟩
    let gEdge : Graph := ⟨[0, 1], [(0, 1)]⟩
    let gNoisy : Graph := ⟨[0, 0, 1], [(0, 1), (0, 0), (1, 99)]⟩
    Graph.decoder.decode (encGraph gEmpty) = gEmpty ∧
      Graph.decoder.decode (encGraph gEdge) = gEdge ∧
      Graph.decoder.decode (encGraph gNoisy) = gNoisy :=
  ⟨Graph.decoder.decode_enc _, Graph.decoder.decode_enc _, Graph.decoder.decode_enc _⟩

/-- `Graph.decoder` integrates with `fun_prop` for direct decoding and downstream graph
operations. -/
example :
    ComputableInPolyTime Graph.decoder.decode encBits encGraph ∧
      ComputableInPolyTime (fun w : List Bool => (Graph.decoder.decode w).vertices)
        encBits (encList encNat) ∧
      ComputableInPolyTime (fun p : List Bool × ℕ => (Graph.decoder.decode p.1).adjBool p.2 0)
        (encProd encBits encNat) encBool := by
  refine ⟨?_, ?_, ?_⟩ <;> fun_prop

end CslibFrontierTests.Computability.Complexity.Problems.Graph.Decoder
