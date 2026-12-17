/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Problems.MinCC.EdgeGadget
import CslibFrontier.Computability.Complexity.Problems.MinCC.NP
import CslibFrontier.Computability.Complexity.Problems.MinCC.Reduction
import CslibFrontier.Init
import Mathlib.Tactic.FinCases

/-!
# MinCC Edge Gadget, NP Membership, and Reduction Concrete Tests

Consolidated concrete MinCC matrix/gadget/protocol boundary witnesses.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.Computability.Complexity.Problems.MinCC.EdgeGadget

open Cslib.Communication Cslib.Complexity.MinCC

/-- Concrete witness checking `edgeCoreEntry`, `edgeFullEntry`, and the depth-`3` protocols
`edgeProtocolU` and `edgeProtocolV` on `Fin 5 → Fin 5`. -/
example :
    edgeCoreEntry 0 0 = true ∧
    edgeCoreEntry 3 4 = false ∧
    (edgeProtocolU (X := Fin 5) (Y := Fin 5)
      (fun r => decide (r = 0)) (fun r => decide (r = 1))
      (fun r => decide (r = 2)) (fun r => decide (r = 3))
      (fun r => decide (r = 4)) id).depth = 3 ∧
    (edgeProtocolV (X := Fin 5) (Y := Fin 5)
      (fun r => decide (r = 0)) (fun r => decide (r = 1))
      (fun r => decide (r = 2)) (fun r => decide (r = 3))
      (fun r => decide (r = 4)) id).depth = 3 :=
  ⟨rfl, rfl, depth_edgeProtocolU .., depth_edgeProtocolV ..⟩

/-- Concrete witness exercising `four_le_card_of_cover_edgeCore` and
`five_le_card_of_cover_edgeFull` directly on `edgeCoreEntry` and `edgeFullEntry`. -/
example {ι : Type} {S : Finset ι} {A : ι → Set (Fin 6)} {B : ι → Set (Fin 5)}
    (hmono : ∀ t ∈ S, ∀ x ∈ A t, ∀ y ∈ B t, edgeFullEntry x y = true)
    (hcov : ∀ i j, edgeFullEntry i j = true → ∃ t ∈ S, i ∈ A t ∧ j ∈ B t) :
    5 ≤ S.card :=
  five_le_card_of_cover_edgeFull (rx := id) (cy := id) (fun _ _ => rfl) hmono hcov

end CslibFrontierTests.Computability.Complexity.Problems.MinCC.EdgeGadget

namespace CslibFrontierTests.Computability.Complexity.Problems.MinCC.NP

open Cslib.Communication Cslib.Complexity

/-- Asymmetric `2 × 3` matrix with a single `true` entry at `(0, 2)`: checks row/column orientation,
rectangularity, exact complexity `2`, and membership in `NP`. -/
example :
    let M : Fin 2 → Fin 3 → Bool := fun i j => decide (i.val = 0 ∧ j.val = 2)
    (MinCCInstance.ofMatrix M 2).numRows = 2 ∧
      (MinCCInstance.ofMatrix M 2).numCols = 3 ∧
      (MinCCInstance.ofMatrix M 2).matrix ⟨0, by decide⟩ ⟨2, by decide⟩ = true ∧
      (MinCCInstance.ofMatrix M 2).matrix ⟨1, by decide⟩ ⟨2, by decide⟩ = false ∧
      MinCCInstance.ofMatrix M 2 ∈ MinCC ∧
      MinCCInstance.ofMatrix M 1 ∉ MinCC ∧
      MinCC ∈ NP encMinCCInstance := by
  intro M
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, MinCC.mem_NP⟩
  · refine (ofMatrix_mem_MinCC_iff M 2).2 (Protocol.ecomplexityFun_le_iff.2 ?_)
    refine ⟨.alice (fun i => decide (i.val = 0)) (.output false)
      (.bob (fun j => decide (j.val = 2)) (.output false) (.output true)), ?_, by decide⟩
    funext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro hmem
    obtain ⟨p, hrun, hdepth⟩ :=
      Protocol.ecomplexityFun_le_iff.1 ((ofMatrix_mem_MinCC_iff M 1).1 hmem)
    cases p with
    | output _ =>
      have h0 := congrFun (congrFun hrun 0) 2
      have h1 := congrFun (congrFun hrun 0) 0
      simp only [Protocol.run_output, M] at h0 h1
      exact Bool.false_ne_true (h1.symm.trans h0)
    | alice _ p₀ p₁ =>
      cases p₀ <;> cases p₁ <;>
        simp only [Protocol.depth_alice, Protocol.depth_bob, Protocol.depth_output] at hdepth
      · have h0 := congrFun (congrFun hrun 0) 2
        have h1 := congrFun (congrFun hrun 0) 0
        simp only [Protocol.run_alice, Protocol.run_output, M] at h0 h1
        exact Bool.false_ne_true (h1.symm.trans h0)
      all_goals omega
    | bob _ p₀ p₁ =>
      cases p₀ <;> cases p₁ <;>
        simp only [Protocol.depth_alice, Protocol.depth_bob, Protocol.depth_output] at hdepth
      · have h0 := congrFun (congrFun hrun 0) 2
        have h1 := congrFun (congrFun hrun 1) 2
        simp only [Protocol.run_bob, Protocol.run_output, M] at h0 h1
        exact Bool.false_ne_true (h1.symm.trans h0)
      all_goals omega

/-- Constant and empty matrices lie in `MinCC` at depth `0`, whereas ragged matrices are rejected
regardless of `k`. -/
example :
    MinCCInstance.ofMatrix (fun (_ : Fin 2) (_ : Fin 3) => true) 0 ∈ MinCC ∧
      MinCCInstance.ofMatrix (m := 0) (n := 3) (fun i => i.elim0) 0 ∈ MinCC ∧
      (⟨[[true], [false, true]], 5⟩ : MinCCInstance) ∉ MinCC := by
  refine ⟨?_, ?_, ?_⟩
  · exact (ofMatrix_mem_MinCC_iff _ 0).2
      (Protocol.ecomplexityFun_le_iff.2 ⟨.output true, funext₂ fun _ _ => rfl, le_rfl⟩)
  · exact (ofMatrix_mem_MinCC_iff _ 0).2
      (Protocol.ecomplexityFun_le_iff.2 ⟨.output false, funext₂ fun i _ => i.elim0, le_rfl⟩)
  · intro hmem
    have hlen := hmem.1 [false, true] (by simp)
    simp [MinCCInstance.numCols] at hlen

end CslibFrontierTests.Computability.Complexity.Problems.MinCC.NP

namespace CslibFrontierTests.Computability.Complexity.Problems.MinCC.Reduction

open Cslib.Communication Cslib.Complexity.MinCC

/-- Concrete YES and NO witnesses for the single-edge graph `K₂` (`n = 2`, `E = [(0, 1)]`):
vertex cover budget `k = 1` gives `ecomplexityFun (reducedMatrix 2 [(0, 1)] 1) ≤ reducedDepth 2 1`,
whereas `k = 0` strictly exceeds `reducedDepth 2 1`. -/
example :
    reducedMatrix 1 [] 0 ⟨0, by decide⟩ ⟨0, by decide⟩ = true ∧
    Protocol.ecomplexityFun (reducedMatrix 2 [(0, 1)] 1) ≤ reducedDepth 2 1 ∧
    ¬ Protocol.ecomplexityFun (reducedMatrix 2 [(0, 1)] 0) ≤ reducedDepth 2 1 := by
  have hE : ValidEdgeList 2 [(0, 1)] := ⟨by decide, fun e he => by
    simp only [List.mem_singleton] at he
    subst he
    exact ⟨by decide, by decide⟩⟩
  refine ⟨rfl, ?_, ?_⟩
  · exact (ecomplexityFun_reducedMatrix_le_iff (by decide) hE).2
      ⟨{0}, fun v hv => by simp at hv; omega, by decide, fun e he => by simp at he; simp [he]⟩
  · intro hle
    obtain ⟨C, _, hcard, hcov⟩ :=
      (ecomplexityFun_reducedMatrix_le_iff (by decide) hE).1 hle
    have hCe : C = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hcard)
    have h := hcov (0, 1) (by simp)
    simp [hCe] at h

end CslibFrontierTests.Computability.Complexity.Problems.MinCC.Reduction
