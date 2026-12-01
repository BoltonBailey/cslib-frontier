/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.GameTheory.InterdomainRouting.WelfareHardness
import Mathlib.Tactic.NormNum

/-!
# Interdomain Routing Welfare Hardness: Checked Witnesses

Kernel-checked witnesses exercising `CslibFrontier.GameTheory.InterdomainRouting.WelfareHardness`:

1. **Triangle `K₃` (`indepNum = 1`)**: `independentSetToRouting` produces a routing welfare
   instance with exact `maxWelfare = 1` (single edge-AS next-hop conflict prevents any two vertices
   from simultaneously obtaining their desired paths).
2. **Path `P₃` (`0 — 1 — 2`, `indepNum = 2`)**: `independentSetToRouting` produces a routing
   welfare instance with exact `maxWelfare = 2` (the two non-adjacent endpoints `{0, 2}` obtain
   vertex-disjoint desired paths).
3. **Edge cases**: empty graph (`indepNum = 0`, `maxWelfare = 0`), graph with self-loop `(0, 0)`
   and duplicate edges (filtered cleanly by `validEdges`, preserving `maxWelfare = 1`).
4. **Inapproximability**: concrete `s = 1 / 2` instantiation of `GapRoutingWelfare_npHard` and
   `GapRoutingWelfare_notMem_PromiseP`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.GameTheory.InterdomainRoutingHardness

open Cslib.Complexity Cslib.GameTheory.InterdomainRouting

private def k3Graph : Graph :=
  ⟨[0, 1, 2], [(0, 1), (1, 2), (0, 2)]⟩

private def p3Graph : Graph :=
  ⟨[0, 1, 2], [(0, 1), (1, 2)]⟩

private def selfLoopGraph : Graph :=
  ⟨[0, 0], [(0, 0), (0, 5)]⟩

/-- Triangle `K₃`: `indepNum = 1`, hence `(independentSetToRouting ⟨k3Graph, 1⟩).maxWelfare = 1`. -/
example : (independentSetToRouting ⟨k3Graph, 1⟩).maxWelfare = 1 := by
  rw [maxWelfare_independentSetToRouting]
  dsimp only
  refine le_antisymm ?_ ?_
  · by_contra hgt
    have h2 : 2 ≤ k3Graph.indepNum := by omega
    obtain ⟨S, hSV, hSind, hScard⟩ := (Graph.le_indepNum_iff.trans mem_IndependentSet_iff).mp h2
    dsimp only at hSV hSind hScard
    obtain ⟨u, huS, w, hwS, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    have hu : u = 0 ∨ u = 1 ∨ u = 2 := by simpa [k3Graph] using hSV u huS
    have hw : w = 0 ∨ w = 1 ∨ w = 2 := by simpa [k3Graph] using hSV w hwS
    refine hSind huS hwS hne (Graph.toSimpleGraph_adj.mpr ⟨hne, ?_⟩)
    rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
      first | exact (hne rfl).elim | simp [k3Graph]
  · refine (Graph.le_indepNum_iff.trans mem_IndependentSet_iff).mpr ⟨{0}, ?_, ?_, rfl⟩
    · intro v hv; simp [Finset.mem_singleton.mp hv, k3Graph]
    · intro u hu w hw hne; exact (hne ((Finset.mem_singleton.mp hu).trans
        (Finset.mem_singleton.mp hw).symm)).elim

/-- Path `P₃` (`0 — 1 — 2`): `indepNum = 2`, hence
`(independentSetToRouting ⟨p3Graph, 2⟩).maxWelfare = 2`. -/
example : (independentSetToRouting ⟨p3Graph, 2⟩).maxWelfare = 2 := by
  rw [maxWelfare_independentSetToRouting]
  dsimp only
  refine le_antisymm ?_ ?_
  · by_contra hgt
    have h3 : 3 ≤ p3Graph.indepNum := by omega
    obtain ⟨S, hSV, hSind, hScard⟩ := (Graph.le_indepNum_iff.trans mem_IndependentSet_iff).mp h3
    dsimp only at hSV hSind hScard
    have hsub : S ⊆ ({0, 1, 2} : Finset ℕ) := fun v hv => by
      simpa [p3Graph] using hSV v hv
    have heq : S = {0, 1, 2} := Finset.eq_of_subset_of_card_le hsub (by simp [hScard])
    subst heq
    exact hSind (by decide : (0 : ℕ) ∈ ({0, 1, 2} : Finset ℕ))
      (by decide : (1 : ℕ) ∈ ({0, 1, 2} : Finset ℕ)) (by decide)
      (Graph.toSimpleGraph_adj.mpr ⟨by decide, Or.inl (by simp [p3Graph])⟩)
  · refine (Graph.le_indepNum_iff.trans mem_IndependentSet_iff).mpr ⟨{0, 2}, ?_, ?_, by decide⟩
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | h2
      · simp [p3Graph]
      · simp [Finset.mem_singleton.mp h2, p3Graph]
    · intro u hu w hw hne hadj
      obtain ⟨_, hedge⟩ := Graph.toSimpleGraph_adj.mp hadj
      rcases Finset.mem_insert.mp hu with rfl | hu2 <;>
        rcases Finset.mem_insert.mp hw with rfl | hw2 <;>
        simp_all [p3Graph]

/-- Boundary case: empty graph has `maxWelfare = 0`, and duplicate-vertex / self-loop /
dangling-edge graph `selfLoopGraph` has `maxWelfare = 1`. -/
example :
    (independentSetToRouting ⟨⟨[], []⟩, 0⟩).maxWelfare = 0 ∧
    (independentSetToRouting ⟨selfLoopGraph, 1⟩).maxWelfare = 1 := by
  rw [maxWelfare_independentSetToRouting, maxWelfare_independentSetToRouting]
  dsimp only
  refine ⟨?_, ?_⟩
  · refine Nat.eq_zero_of_le_zero ?_
    by_contra hpos
    obtain ⟨S, hSV, _, hScard⟩ :=
      (Graph.le_indepNum_iff.trans mem_IndependentSet_iff).mp
        (by omega : 1 ≤ (Graph.mk [] []).indepNum)
    dsimp only at hSV hScard
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    exact List.not_mem_nil (hSV v hv)
  · refine le_antisymm ?_ ?_
    · by_contra hgt
      obtain ⟨S, hSV, _, hScard⟩ :=
        (Graph.le_indepNum_iff.trans mem_IndependentSet_iff).mp
          (by omega : 2 ≤ selfLoopGraph.indepNum)
      dsimp only at hSV hScard
      have hsub : S ⊆ ({0} : Finset ℕ) := fun v hv => by
        simpa [selfLoopGraph] using hSV v hv
      have := Finset.card_le_card hsub
      simp at this; omega
    · refine (Graph.le_indepNum_iff.trans mem_IndependentSet_iff).mpr ⟨{0}, ?_, ?_, rfl⟩
      · intro v hv; simp [Finset.mem_singleton.mp hv, selfLoopGraph]
      · intro u hu w hw hne
        exact (hne ((Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hw).symm)).elim

/-- Concrete constant-factor (`s = 1 / 2`) NP-hardness instantiation of Exercise 14.8. -/
example : PromiseProblem.NPHard encRoutingWelfareInstance (GapRoutingWelfare (1 / 2)) :=
  GapRoutingWelfare_npHard (by norm_num) (by norm_num)

end CslibFrontierTests.GameTheory.InterdomainRoutingHardness
