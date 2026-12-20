/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Ramsey.Interval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open _root_.SimpleGraph
open Cslib.ForMathlib.SimpleGraph
open Cslib.Combinatorics.ChordalAndPerfectGraphs (IsIntervalGraph)

namespace CslibFrontierTests.Foundations.Combinatorics.SimpleGraph.Ramsey.Interval

/-- Separation `IsClusterGraph ⊊ IsUnitIntervalGraph`: the path `P₃` (`0 - 1 - 2`) is a
unit-interval graph (hence an integer interval graph) and not a cluster graph. -/
example :
    let pathThree : SimpleGraph (Fin 3) :=
      { Adj := fun u v =>
          (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
        symm := ⟨fun _ _ h => by
          rcases h with h | h | h | h
          · exact Or.inr (Or.inl h.symm)
          · exact Or.inl h.symm
          · exact Or.inr (Or.inr (Or.inr h.symm))
          · exact Or.inr (Or.inr (Or.inl h.symm))⟩
        loopless := ⟨fun x h => by fin_cases x <;> simp at h⟩ }
    IsUnitIntervalGraph pathThree ∧ IsIntervalGraph pathThree ∧ ¬ IsClusterGraph pathThree := by
  intro pathThree
  have hunit : IsUnitIntervalGraph pathThree := by
    refine ⟨![0, 1, 2], fun u v => ?_⟩
    fin_cases u <;> fin_cases v <;> simp [pathThree] <;> norm_num
  refine ⟨hunit, hunit.isIntervalGraph, fun h => ?_⟩
  have h02 : pathThree.Adj 0 2 := h (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    (by decide)
  simp [pathThree] at h02

/-- Separation `IsUnitIntervalGraph ⊊ IsIntervalGraph`: the claw `K_{1,3}` is an integer interval
graph (`0 ↦ [0,2]`, leaves `↦ [0,0], [1,1], [2,2]`) and not a unit-interval graph. -/
example :
    let clawGraph : SimpleGraph (Fin 4) :=
      { Adj := fun u v => (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
        symm := ⟨fun _ _ h => Or.symm h⟩
        loopless := ⟨fun _ h => by rcases h with ⟨hx, hne⟩ | ⟨hx, hne⟩ <;> exact hne hx⟩ }
    IsIntervalGraph clawGraph ∧ ¬ IsUnitIntervalGraph clawGraph := by
  intro clawGraph
  refine ⟨?_, ?_⟩
  · refine ⟨![0, 0, 1, 2], ![2, 0, 1, 2], fun v => by fin_cases v <;> decide, fun u v huv => ?_⟩
    fin_cases u <;> fin_cases v <;> simp [clawGraph] at huv ⊢
  · rintro ⟨c, hc⟩
    have h1 : |c 0 - c 1| ≤ 1 := ((hc 0 1).mp (Or.inl ⟨rfl, by decide⟩)).right
    have h2 : |c 0 - c 2| ≤ 1 := ((hc 0 2).mp (Or.inl ⟨rfl, by decide⟩)).right
    have h3 : |c 0 - c 3| ≤ 1 := ((hc 0 3).mp (Or.inl ⟨rfl, by decide⟩)).right
    have h12 : ¬ |c 1 - c 2| ≤ 1 := fun h => by
      have hadj := (hc 1 2).mpr ⟨by decide, h⟩
      simp [clawGraph] at hadj
    have h13 : ¬ |c 1 - c 3| ≤ 1 := fun h => by
      have hadj := (hc 1 3).mpr ⟨by decide, h⟩
      simp [clawGraph] at hadj
    have h23 : ¬ |c 2 - c 3| ≤ 1 := fun h => by
      have hadj := (hc 2 3).mpr ⟨by decide, h⟩
      simp [clawGraph] at hadj
    rw [abs_le] at h1 h2 h3 h12 h13 h23
    by_cases s1 : c 1 ≤ c 0 <;> by_cases s2 : c 2 ≤ c 0 <;> by_cases s3 : c 3 ≤ c 0 <;>
      (first
        | exact h12 ⟨by linarith, by linarith⟩
        | exact h13 ⟨by linarith, by linarith⟩
        | exact h23 ⟨by linarith, by linarith⟩)

/-- Boundary check at `M = 0`: `HasNoHomogeneous G 0` is infeasible for every family `G`, so
`intervalRamsey t 0 = 0` via `sSup ∅ = 0`. -/
example {t N : ℕ} (G : Fin t → SimpleGraph (Fin N)) : ¬ HasNoHomogeneous G 0 := fun hH =>
  hH ∅ Finset.card_empty fun _ =>
    Or.inl (by simp only [Finset.coe_empty, SimpleGraph.isClique_empty])

example (t : ℕ) : intervalRamsey t 0 = 0 := by
  unfold intervalRamsey
  have hempty : {N : ℕ | ∃ G : Fin t → SimpleGraph (Fin N),
      (∀ i, IsIntervalGraph (G i)) ∧ HasNoHomogeneous G 0} = ∅ := by
    ext N
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro G _ hH
    exact hH ∅ Finset.card_empty fun _ =>
      Or.inl (by simp only [Finset.coe_empty, SimpleGraph.isClique_empty])
  rw [hempty, sSup_empty]
  rfl

/-- Boundary check at `M = 1`: genuinely attained by a `Fin 0` cluster-graph family (`N = 0`),
contrasting with `M = 0` infeasibility above. -/
example (t : ℕ) :
    (∃ G : Fin t → SimpleGraph (Fin 0),
      (∀ i, IsClusterGraph (G i)) ∧ HasNoHomogeneous G 1) ∧
    intervalRamsey 1 1 = 0 ∧ clusterRamsey 2 1 = 0 := by
  refine ⟨⟨fun _ => ⊥, fun _ u _ _ _ _ => u.elim0, fun U hU _ => ?_⟩,
    by simpa using intervalRamsey_one 1 le_rfl,
    by simpa using clusterRamsey_two (M := 1) le_rfl⟩
  obtain ⟨v, _⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
  exact v.elim0

/-- Lower and upper bounds at `t = 2, M = 3`; they do not meet. -/
example : 8 ≤ clusterIntervalRamsey 3 ∧ clusterIntervalRamsey 3 ≤ 18 := by
  refine ⟨?_, clusterIntervalRamsey_three_le⟩
  obtain ⟨G, hG, hH⟩ := exists_clusterRamsey_witness (t := 2) (M := 3) (by decide)
  have h8 : clusterRamsey 2 3 = 8 := by simpa using clusterRamsey_two (M := 3) (by decide)
  have hle : Fintype.card (Fin (clusterRamsey 2 3)) ≤ clusterIntervalRamsey 3 :=
    card_le_clusterIntervalRamsey (hG 0) (hG 1).isIntervalGraph
      (by convert hH using 1; ext i; fin_cases i <;> rfl)
  simpa only [Fintype.card_fin, h8] using hle

example : 8 ≤ intervalRamsey 2 3 ∧ intervalRamsey 2 3 ≤ 24 := by
  refine ⟨?_, intervalRamsey_two_three_le⟩
  have h1 : clusterRamsey 2 3 ≤ unitIntervalRamsey 2 3 :=
    clusterRamsey_le_unitIntervalRamsey (by decide)
  have h2 : unitIntervalRamsey 2 3 ≤ intervalRamsey 2 3 :=
    unitIntervalRamsey_le_intervalRamsey (by decide)
  have h8 : clusterRamsey 2 3 = 8 := by simpa using clusterRamsey_two (M := 3) (by decide)
  omega

end CslibFrontierTests.Foundations.Combinatorics.SimpleGraph.Ramsey.Interval
