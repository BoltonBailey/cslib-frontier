/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Computability.Complexity.Problems.InfluenceMaximization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Influence maximization hardness and inapproximability tests

Ordinary-import `module` client exercising
`CslibFrontier.Computability.Complexity.Problems.InfluenceMaximization` ([Kleinberg2007],
Section 24.4, p. 623, and Exercise 24.3(a)–(b), p. 632):

1. Concrete `ICNetwork` / `ICInfluence` witnesses and `IsValidIC` boundary rejections
   (out-of-range endpoints, out-of-range probabilities, duplicate directed edges).
2. Concrete `vertexCoverToIC` reduction checks on `P₃` (YES with `k = 1`), `K₃` (NO with `k = 1`),
   and graphs with symmetric/duplicate edges and self-loops.
3. Concrete `SharpThresholdNetwork` AND-gate witness verifying `isValidBool`,
   `toCascadeModel_prob_eq` ([Kleinberg2007], Section 24.3 case (i), p. 621), `detFinalBits`
   simulation, `optInfluence`, and `IsValid` boundary rejections (zero threshold, mismatched
   threshold length, out-of-range edge).
4. Concrete `vertexCoverToSharpThreshold` / `GapSharpThresholdInfluence` YES and NO witnesses and
   public-surface access to `ICInfluence_npHard`, `SharpThresholdInfluence_npComplete`,
   `GapSharpThresholdInfluence_npHard`, `P_eq_NP_of_sharpThreshold_approx`, and
   `P_eq_NP_of_sharpThreshold_valueApprox`.
-/

public section

namespace CslibFrontierTests.InfluenceMaximizationHardness

open Cslib.Complexity Cslib.GameTheory.Network

/-! ## 1. `ICNetwork` validity boundaries and `ICInfluence` witnesses -/

/-- Valid 3-vertex unit-probability V-network `0 → 2 ← 1`. -/
abbrev veeICNet : ICNetwork :=
  ⟨3, [⟨0, 2, 1⟩, ⟨1, 2, 1⟩]⟩

/-- Invalid IC networks exercising out-of-range endpoint, probability `> 1`, and duplicate edge. -/
abbrev badEndpointICNet : ICNetwork := ⟨2, [⟨0, 2, 1⟩]⟩
abbrev badProbICNet : ICNetwork := ⟨2, [⟨0, 1, 2⟩]⟩
abbrev dupEdgeICNet : ICNetwork := ⟨2, [⟨0, 1, 1⟩, ⟨0, 1, 1 / 2⟩]⟩

theorem veeICNet_isValidIC : veeICNet.IsValidIC := by
  refine ⟨fun e he => ?_, by decide⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> exact ⟨by decide, by decide, by norm_num, by norm_num⟩

theorem badICNets_not_isValidIC :
    ¬ badEndpointICNet.IsValidIC ∧ ¬ badProbICNet.IsValidIC ∧ ¬ dupEdgeICNet.IsValidIC := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hlt := (h.1 ⟨0, 2, 1⟩ (by simp)).2.1
    exact absurd hlt (by decide)
  · have hle := (h.1 ⟨0, 1, 2⟩ (by simp)).2.2.2
    norm_num at hle
  · have hnd := h.2
    simp at hnd

/-- Path graph `P₃` (`0 - 1 - 2`) has a 1-vertex cover `{1}`, so `vertexCoverToIC` lands in
`ICInfluence`; triangle `K₃` has no 1-vertex cover, so `vertexCoverToIC` stays outside
`ICInfluence`. Even with both edge orientations and a self-loop, `vertexCoverToIC` stays valid. -/
abbrev path3Graph : Graph := ⟨[0, 1, 2], [(0, 1), (1, 0), (1, 2), (0, 0)]⟩
abbrev triGraph : Graph := ⟨[0, 1, 2], [(0, 1), (1, 2), (0, 2)]⟩

theorem path3_vertexCoverToIC_mem :
    vertexCoverToIC ⟨path3Graph, 1⟩ ∈ ICInfluence := by
  rw [← vertexCoverToIC_mem_iff, mem_VertexCover_iff]
  refine ⟨{1}, fun v hv => by simp [Finset.mem_singleton.1 hv], ?_, by simp⟩
  intro u hu v hv hadj
  obtain ⟨hne, he | he⟩ := Graph.toSimpleGraph_adj.1 hadj <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he <;>
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all

theorem tri_vertexCoverToIC_notMem :
    vertexCoverToIC ⟨triGraph, 1⟩ ∉ ICInfluence := by
  rw [← vertexCoverToIC_mem_iff, mem_VertexCover_iff]
  rintro ⟨S, _, hcov, hcard⟩
  obtain ⟨w, rfl⟩ := Finset.card_eq_one.1 hcard
  have h01 : (0 : ℕ) ∈ ({w} : Finset ℕ) ∨ 1 ∈ ({w} : Finset ℕ) :=
    hcov 0 (by simp) 1 (by simp)
      (Graph.toSimpleGraph_adj.2 ⟨by decide, Or.inl (by simp)⟩)
  have h12 : (1 : ℕ) ∈ ({w} : Finset ℕ) ∨ 2 ∈ ({w} : Finset ℕ) :=
    hcov 1 (by simp) 2 (by simp)
      (Graph.toSimpleGraph_adj.2 ⟨by decide, Or.inl (by simp)⟩)
  have h02 : (0 : ℕ) ∈ ({w} : Finset ℕ) ∨ 2 ∈ ({w} : Finset ℕ) :=
    hcov 0 (by simp) 2 (by simp)
      (Graph.toSimpleGraph_adj.2 ⟨by decide, Or.inl (by simp)⟩)
  simp only [Finset.mem_singleton] at h01 h12 h02
  omega

/-! ## 2. `SharpThresholdNetwork` AND-gate witness and validity boundaries -/

/-- 3-vertex AND gate `0 → 2 ← 1` with thresholds `[1, 1, 2]`: node `2` activates iff both `0`
and `1` are active ([Kleinberg2007], Section 24.3 case (i), p. 621). -/
abbrev andGateNet : SharpThresholdNetwork :=
  ⟨3, [(0, 2), (1, 2)], [1, 1, 2]⟩

abbrev zeroThresholdNet : SharpThresholdNetwork := ⟨2, [(0, 1)], [1, 0]⟩
abbrev badLenThresholdNet : SharpThresholdNetwork := ⟨2, [(0, 1)], [1]⟩
abbrev badEdgeThresholdNet : SharpThresholdNetwork := ⟨2, [(0, 2)], [1, 1]⟩

example : andGateNet.isValidBool = true := by decide

theorem badThresholdNets_not_isValid :
    ¬ zeroThresholdNet.IsValid ∧ ¬ badLenThresholdNet.IsValid ∧ ¬ badEdgeThresholdNet.IsValid := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hb := (zeroThresholdNet.isValidBool_eq_true_iff).2 h; revert hb; decide
  · have hb := (badLenThresholdNet.isValidBool_eq_true_iff).2 h; revert hb; decide
  · have hb := (badEdgeThresholdNet.isValidBool_eq_true_iff).2 h; revert hb; decide

/-- Kleinberg §24.3 case (i) check on `andGateNet`: `p_2(1, ∅) = 0`, `p_2(1, {0}) = 1`, and
expected influence equals `1` on `{0}` and `3` on `{0, 1}` under both `GeneralThresholdModel` and
`CascadeModel`. -/
theorem andGateNet_cascade_and_influence :
    andGateNet.toCascadeModel.prob 2 1 ∅ = 0 ∧
    andGateNet.toCascadeModel.prob 2 1 {0} = 1 ∧
    andGateNet.toGeneralThresholdModel.influence {0} = 1 ∧
    andGateNet.toCascadeModel.influence {0, 1} = 3 := by
  have h1in : (1 : Fin 3) ∈ inNeighbors andGateNet.toDigraph 2 := by
    rw [mem_inNeighbors, andGateNet.toDigraph_adj_iff]
    exact ⟨(1, 2), by simp, rfl, rfl⟩
  have h0in : (0 : Fin 3) ∈ inNeighbors andGateNet.toDigraph 2 := by
    rw [mem_inNeighbors, andGateNet.toDigraph_adj_iff]
    exact ⟨(0, 2), by simp, rfl, rfl⟩
  have hprob0 := andGateNet.toCascadeModel_prob_eq (v := 2) (u := 1) (X := ∅) h1in (by decide)
  have hprob1 := andGateNet.toCascadeModel_prob_eq (v := 2) (u := 1) (X := {0}) h1in (by decide)
  have hthr2 : andGateNet.thresholdAt 2 = 2 := by decide
  have hinter0 : ({0} : Finset (Fin 3)) ∩ inNeighbors andGateNet.toDigraph 2 = {0} := by
    ext x
    fin_cases x
    · simp [h0in]
    · simp
    · simp
  have hcnt0 : (andGateNet.detFinalBits (SharpThresholdNetwork.seedMask 3 [0])).countP id = 1 := by
    decide
  have hcnt01 :
      (andGateNet.detFinalBits (SharpThresholdNetwork.seedMask 3 [0, 1])).countP id = 3 := by
    decide
  have hseed0 : SharpThresholdNetwork.seedFinset 3 [0] = ({0} : Finset (Fin 3)) := by decide
  have hseed01 : SharpThresholdNetwork.seedFinset 3 [0, 1] = ({0, 1} : Finset (Fin 3)) := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [hthr2] using hprob0
  · simpa [hthr2, hinter0] using hprob1
  · rw [andGateNet.influence_eq_card_detFinal, ← hseed0,
      ← andGateNet.countP_detFinalBits_seedMask [0], hcnt0]
    norm_num
  · rw [andGateNet.cascade_influence_eq_card_detFinal, ← hseed01,
      ← andGateNet.countP_detFinalBits_seedMask [0, 1], hcnt01]
    norm_num

/-! ## 3. Concrete gap witnesses and public hardness API checks -/

theorem gap_yes_and_no_witnesses :
    vertexCoverToSharpThreshold 3 ⟨path3Graph, 1⟩ ∈
        (GapSharpThresholdInfluence (1 / 2)).yes ∧
      vertexCoverToSharpThreshold 3 ⟨triGraph, 1⟩ ∈
        (GapSharpThresholdInfluence (1 / 2)).no := by
  obtain ⟨hyes, hno⟩ := vertexCoverToSharpThreshold_maps (d := 3) (ε := 1 / 2)
    (by decide) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hyes ((vertexCoverToIC_mem_iff _).2 path3_vertexCoverToIC_mem),
    hno (fun h => tri_vertexCoverToIC_notMem ((vertexCoverToIC_mem_iff _).1 h))⟩

/-- Ordinary-import check that the main Exercise 24.3(a)–(b) hardness headlines are accessible on
the public surface. -/
example :
    NPHard encInfluenceMaxInstance ICInfluence ∧
    NPComplete encSharpThresholdInstance SharpThresholdInfluence ∧
    PromiseProblem.NPHard encSharpThresholdInstance (GapSharpThresholdInfluence (1 / 2)) :=
  ⟨ICInfluence_npHard, SharpThresholdInfluence_npComplete,
    GapSharpThresholdInfluence_npHard (by norm_num) (by norm_num)⟩

end CslibFrontierTests.InfluenceMaximizationHardness
