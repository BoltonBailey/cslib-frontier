/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.WordRAM.HeldKarp
meta import CslibFrontier.Algorithms.Lean.TSP.HeldKarp
import CslibFrontier.Computability.Complexity.Problems.TSP.Christofides
import CslibFrontier.Computability.Complexity.Problems.TSP.HeldKarp

/-! Worked TSP tests: MST 2-approximation (metric and non-metric counterexample), Christofides
`3/2`-approximation, and Bellman–Held–Karp (pure Lean, Word-RAM, and `TSP`/`HamCycle`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.TSP

section Approximation

open Cslib.Complexity Cslib.Complexity.TSP Cslib.Algorithms.Lean.TSP Cslib.Algorithms.Lean.Kruskal
open Turing.MultiTapeTM

-- A ragged two-city matrix admits a free tour, while filling the missing entries may
-- change the cost of the same tour.
example : (⟨[[], []], 0⟩ : TSPInstance) ∈ Cslib.Complexity.TSP ∧
    tourLength [[0, 1], [1, 0]] [0, 1] = 2 :=
  ⟨⟨[0, 1], List.Perm.refl _, by decide +kernel⟩, by decide +kernel⟩

private def line4 : List (List ℕ) := [[0, 1, 2, 3], [1, 0, 1, 2], [2, 1, 0, 1], [3, 2, 1, 0]]
private def δLine (i j : Fin 4) : ℕ := dist line4 i j
private def nonMetric : List (List ℕ) :=
  [[0, 1, 100, 1], [1, 0, 1, 100], [100, 1, 0, 1], [1, 100, 1, 0]]
private def δNonMetric (i j : Fin 4) : ℕ := dist nonMetric i j

private theorem sortEdges_line4 : sortEdges (completeEdges δLine) =
    [⟨0, 0, 0⟩, ⟨1, 1, 0⟩, ⟨2, 2, 0⟩, ⟨3, 3, 0⟩, ⟨0, 1, 1⟩, ⟨1, 0, 1⟩, ⟨1, 2, 1⟩, ⟨2, 1, 1⟩,
      ⟨2, 3, 1⟩, ⟨3, 2, 1⟩, ⟨0, 2, 2⟩, ⟨1, 3, 2⟩, ⟨2, 0, 2⟩, ⟨3, 1, 2⟩, ⟨0, 3, 3⟩, ⟨3, 0, 3⟩] := by
  rw [show completeEdges δLine =
      [⟨0, 0, 0⟩, ⟨0, 1, 1⟩, ⟨0, 2, 2⟩, ⟨0, 3, 3⟩, ⟨1, 0, 1⟩, ⟨1, 1, 0⟩, ⟨1, 2, 1⟩, ⟨1, 3, 2⟩,
        ⟨2, 0, 2⟩, ⟨2, 1, 1⟩, ⟨2, 2, 0⟩, ⟨2, 3, 1⟩, ⟨3, 0, 3⟩, ⟨3, 1, 2⟩, ⟨3, 2, 1⟩, ⟨3, 3, 0⟩]
      by decide +kernel]
  simp [sortEdges_cons_cons]

private theorem approxTour_line4 : approxTour line4 = [0, 1, 2, 3] := by
  change (mstTour δLine).map Fin.val = _
  rw [mstTour_of_pos _ (by decide), kruskalEdges, sortEdges_line4]
  decide +kernel

private theorem sortEdges_nonMetric : sortEdges (completeEdges δNonMetric) =
    [⟨0, 0, 0⟩, ⟨1, 1, 0⟩, ⟨2, 2, 0⟩, ⟨3, 3, 0⟩, ⟨0, 1, 1⟩, ⟨0, 3, 1⟩, ⟨1, 0, 1⟩, ⟨1, 2, 1⟩,
      ⟨2, 1, 1⟩, ⟨2, 3, 1⟩, ⟨3, 0, 1⟩, ⟨3, 2, 1⟩, ⟨0, 2, 100⟩, ⟨1, 3, 100⟩, ⟨2, 0, 100⟩,
      ⟨3, 1, 100⟩] := by
  rw [show completeEdges δNonMetric =
      [⟨0, 0, 0⟩, ⟨0, 1, 1⟩, ⟨0, 2, 100⟩, ⟨0, 3, 1⟩, ⟨1, 0, 1⟩, ⟨1, 1, 0⟩, ⟨1, 2, 1⟩,
        ⟨1, 3, 100⟩, ⟨2, 0, 100⟩, ⟨2, 1, 1⟩, ⟨2, 2, 0⟩, ⟨2, 3, 1⟩, ⟨3, 0, 1⟩, ⟨3, 1, 100⟩,
        ⟨3, 2, 1⟩, ⟨3, 3, 0⟩]
      by decide +kernel]
  simp [sortEdges_cons_cons]

private theorem approxTour_nonMetric : approxTour nonMetric = [0, 3, 1, 2] := by
  change (mstTour δNonMetric).map Fin.val = _
  rw [mstTour_of_pos _ (by decide), kruskalEdges, sortEdges_nonMetric]
  decide +kernel

example : tourLength line4 (approxTour line4) = 6 ∧
    2 * tourLength nonMetric [0, 1, 2, 3] < tourLength nonMetric (approxTour nonMetric) ∧
    approxTour [] = [] := by
  rw [approxTour_line4, approxTour_nonMetric]
  decide +kernel

example : ¬IsMetric nonMetric := fun h => by
  have := h.triangle 0 (by decide) 1 (by decide) 2 (by decide)
  revert this; decide +kernel

example : approxTour [[5]] = [0] ∧ tourLength [[5]] (approxTour [[5]]) = 5 := by
  have h : approxTour [[5]] = [0] := by
    change (mstTour (finDist [[5]])).map Fin.val = _
    rw [mstTour_of_pos _ (by decide), kruskalEdges,
      show completeEdges (finDist [[5]]) = [⟨0, 0, 5⟩] by decide +kernel, sortEdges_singleton]
    decide +kernel
  rw [h]
  exact ⟨rfl, by decide +kernel⟩

example : ComputableInPolyTime approxTour (encList (encList encNat)) (encList encNat) ∧
    ComputableInPolyTime (fun x : TSPInstance => tourLength x.dist (approxTour x.dist))
      encTSP encNat :=
  ⟨by fun_prop, by fun_prop⟩

end Approximation

section Christofides

open Cslib.Complexity Cslib.Complexity.TSP Cslib.Algorithms.Lean.TSP Cslib.Algorithms.Lean.Kruskal
  Cslib.Algorithms.Lean.Euler Cslib.Algorithms.Lean.Matching

private def star : List (List ℕ) :=
  [[0, 2, 2, 2], [2, 0, 3, 4], [2, 3, 0, 4], [2, 4, 4, 0]]
private def δStar (i j : Fin 4) : ℕ := dist star i j

private theorem sortEdges_star : sortEdges (completeEdges δStar) =
    [⟨0, 0, 0⟩, ⟨1, 1, 0⟩, ⟨2, 2, 0⟩, ⟨3, 3, 0⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨0, 3, 2⟩, ⟨1, 0, 2⟩,
      ⟨2, 0, 2⟩, ⟨3, 0, 2⟩, ⟨1, 2, 3⟩, ⟨2, 1, 3⟩, ⟨1, 3, 4⟩, ⟨2, 3, 4⟩, ⟨3, 1, 4⟩, ⟨3, 2, 4⟩] := by
  rw [show completeEdges δStar =
      [⟨0, 0, 0⟩, ⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨0, 3, 2⟩, ⟨1, 0, 2⟩, ⟨1, 1, 0⟩, ⟨1, 2, 3⟩, ⟨1, 3, 4⟩,
        ⟨2, 0, 2⟩, ⟨2, 1, 3⟩, ⟨2, 2, 0⟩, ⟨2, 3, 4⟩, ⟨3, 0, 2⟩, ⟨3, 1, 4⟩, ⟨3, 2, 4⟩, ⟨3, 3, 0⟩]
      by decide +kernel]
  simp [sortEdges_cons_cons]

private theorem kruskalEdges_star :
    kruskalEdges (completeEdges δStar) = [⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨0, 3, 2⟩] := by
  rw [kruskalEdges, sortEdges_star]; decide +kernel

private theorem christofides_star_tourLength :
    tourLength star (christofidesTour star) ≤ 11 := by
  have hsym : ∀ x y, δStar x y = δStar y x := by decide
  have htri : ∀ x y z, δStar x z ≤ δStar x y + δStar y z := by decide
  have hmst := kruskalEdges_isMinSpanningTree
    (numComponents_edgePartition_completeEdges δStar (by decide))
  have hle : cycleCost δStar (christofides δStar) ≤
      totalWeight (kruskalEdges (completeEdges δStar)) +
        ((edmondsMinPerfectMatchingOn δStar (oddVertices (kruskalEdges (completeEdges δStar)))).map
          fun e => δStar e.1 e.2).sum :=
    cycleCost_shortcutTour_le hsym htri (by decide)
      (fun _ he => mem_completeEdges.1 (hmst.1.1.subset he))
      (eqvGen_kruskalEdges_completeEdges δStar)
      (endpoints_edmondsMinPerfectMatchingOn_perm (even_length_oddVertices _))
  have hm : ((edmondsMinPerfectMatchingOn δStar
      (oddVertices (kruskalEdges (completeEdges δStar)))).map fun e => δStar e.1 e.2).sum ≤ 5 := by
    rw [kruskalEdges_star]
    exact (sum_edmondsMinPerfectMatchingOn_le hsym
      (M' := [(0, 3), (1, 2)]) (by decide)).trans (by decide)
  have ht : totalWeight (kruskalEdges (completeEdges δStar)) = 6 := by
    rw [kruskalEdges_star]; decide
  rw [christofidesTour, tourLength_map_val]
  change cycleCost δStar (christofides δStar) ≤ 11
  omega

example : oddVertices [⟨0, 1, 2⟩, ⟨0, 2, 2⟩, ⟨0, 3, 2⟩] = ([0, 1, 2, 3] : List (Fin 4)) ∧
    eulerCircuit ([(0, 1), (0, 2), (0, 3)] ++ [(0, 3), (1, 2)] : List (Fin 4 × Fin 4)) 0 =
      [0, 1, 2, 0, 3, 0] ∧
    [[0, 1, 2, 3], [0, 1, 3, 2], [0, 2, 1, 3]].map (tourLength star) = [11, 12, 11] ∧
    christofidesTour [] = [] := by decide +kernel

example : (christofidesTour star).Perm [0, 1, 2, 3] ∧
    tourLength star (christofidesTour star) = 11 := by
  have hperm : (christofidesTour star).Perm [0, 1, 2, 3] := christofidesTour_perm star
  have hle := christofides_star_tourLength
  have hge : 11 ≤ tourLength star (christofidesTour star) := by
    obtain ⟨q, hq_map, hq_nd, _⟩ := exists_map_val_eq_of_perm_range (christofidesTour_perm star)
    have hq_len : q.length = 4 := by
      have := congrArg List.length hq_map
      simpa [hperm.length_eq] using this
    match q, hq_len, hq_map, hq_nd with
    | [a, b, c, d], _, hq_map, hq_nd =>
      rw [← hq_map, tourLength_map_val]
      have hall : ∀ x y z w : Fin 4, ([x, y, z, w] : List (Fin 4)).Nodup →
          11 ≤ cycleCost δStar [x, y, z, w] := by decide +kernel
      exact hall a b c d hq_nd
  exact ⟨hperm, by omega⟩

example : 2 * cycleCost δStar (christofides δStar) ≤ 3 * cycleCost δStar [0, 1, 2, 3] :=
  two_mul_cycleCost_christofides_le_three_mul (by decide) (by decide) (by decide) (by decide)

example : christofidesTour [[5]] = [0] ∧
    tourLength [[5]] (christofidesTour [[5]]) = 5 := by
  have h : christofidesTour [[5]] = [0] := by
    have hperm : (christofidesTour [[5]]).Perm [0] := christofidesTour_perm [[5]]
    exact List.Perm.eq_singleton hperm
  rw [h]; exact ⟨rfl, by decide +kernel⟩

example : Turing.MultiTapeTM.ComputableInPolyTime christofidesTour
    encDistMatrix (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat) := by
  fun_prop

end Christofides

section HeldKarp

open Cslib.Algorithms.Lean.TSP Cslib.Complexity
open Cslib.Algorithms.WordRAM.HeldKarp (Instance program executes_program)

private def d3 : Fin 3 → Fin 3 → ℕ := ![![0, 1, 5], ![5, 0, 1], ![1, 5, 0]]
private def d4 : Fin 4 → Fin 4 → ℕ :=
  ![![0, 2, 9, 10], ![1, 0, 6, 4], ![15, 7, 0, 8], ![6, 3, 12, 0]]
private def dZ : Fin 3 → Fin 3 → ℤ := ![![0, 4, -2], ![-3, 0, 1], ![2, -1, 0]]
private def D3 : List (List ℕ) := [[0, 1, 5], [5, 0, 1], [1, 5, 0]]

example : heldKarp d3 = 3 ∧ walkCost d3 0 [1, 2] 0 = 3 ∧ walkCost d3 0 [2, 1] 0 = 15 ∧
    heldKarp d4 = 21 ∧ walkCost d4 0 [2, 3, 1] 0 = 21 ∧
    ([[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]] :
      List (List (Fin 3))).map (fun L => walkCost d4 0 (L.map Fin.succ) 0) =
      [22, 33, 26, 21, 34, 30] ∧
    heldKarp dZ = -6 ∧ walkCost dZ 0 [1, 2] 0 = 7 ∧
    heldKarp (n := 0) (fun _ _ => (7 : ℕ)) = 7 ∧ TSP.heldKarpDecide ⟨[], 0⟩ = true := by decide

example :
    (∃ m ≤ 80 * (2 ^ 2 * 2 ^ 2 + 1),
      Cslib.WordRAM.Executes 5 program (.init (Instance.mk 2 d3).encode) 3 m) ∧
    (∃ m ≤ 80 * (3 ^ 2 * 2 ^ 3 + 1),
      Cslib.WordRAM.Executes 6 program (.init (Instance.mk 3 d4).encode) 21 m) ∧
    (∃ m ≤ 80,
      Cslib.WordRAM.Executes 3 program
        (.init (Instance.mk 0 (fun _ _ => 7)).encode) 7 m) :=
  ⟨by simpa [show heldKarp d3 = 3 from by decide] using
      executes_program (I := ⟨2, d3⟩) (w := 5) ⟨by decide, by decide⟩,
    by simpa [show heldKarp d4 = 21 from by decide] using
      executes_program (I := ⟨3, d4⟩) (w := 6) ⟨by decide, by decide⟩,
    by simpa [show heldKarp (n := 0) (fun _ _ => (7 : ℕ)) = 7 from by decide] using
      executes_program (I := ⟨0, fun _ _ => 7⟩) (w := 3) ⟨by decide, by decide⟩⟩

example : (⟨D3, 3⟩ : TSPInstance) ∈ TSP ∧ (⟨D3, 2⟩ : TSPInstance) ∉ TSP ∧
    (⟨[0, 1, 2], [(0, 1), (1, 2), (2, 0)]⟩ : Graph) ∈ HamCycle ∧
    (⟨[0, 1, 2], [(0, 1), (1, 2)]⟩ : Graph) ∉ HamCycle :=
  ⟨(TSP.heldKarpDecide_eq_true_iff _).1 (by decide),
    fun h => by have := (TSP.heldKarpDecide_eq_true_iff _).2 h; revert this; decide,
    (HamCycle.heldKarpDecide_toTSP_eq_true_iff _).1 (by decide),
    fun h => by have := (HamCycle.heldKarpDecide_toTSP_eq_true_iff _).2 h; revert this; decide⟩

-- Executable polynomial-in-`2^n` regression checks (`n = 4` = 5 cities, `n = 8` = 9 cities).
private meta def modDist (n : ℕ) (i j : Fin (n + 1)) : ℕ :=
  (i.val + 2 * j.val) % 7 + 1

/-- info: (14, 12) -/
#guard_msgs in
#eval (heldKarp (modDist 4), heldKarp (modDist 8))

end HeldKarp

end CslibFrontierTests.TSP
