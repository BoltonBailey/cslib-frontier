/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Algorithms.Lean.Query.Submodular.ApproxMatroidGreedy
import CslibFrontier.Algorithms.Lean.Query.Submodular.LowerBound
import CslibFrontier.Algorithms.Lean.Query.Submodular.MatroidGreedy
import CslibFrontier.Algorithms.Lean.Submodular.ContinuousGreedy
import CslibFrontier.Algorithms.Lean.Submodular.DoubleGreedy
import CslibFrontier.Algorithms.Lean.Submodular.KnapsackGreedy
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum

/-!
# Tests for submodular maximization: cardinality, matroid/`p`-system, continuous, knapsack greedy

Executable `#guard` checks and boundary witnesses across:
- Cardinality greedy (`IsSubmodular` non-example, query counts, Nemhauser–Wolsey tightness)
- Matroid & `p`-system greedy (tight partition matroid, non-matroid `2`-system path matchings,
  non-empty `∅` failure)
- Non-monotone Double Greedy, Khuller–Moss–Naor, and Sviridenko knapsack greedy (`xs = []`,
  `B = 0`, `|OPT| = 2` separation, `|OPT| = 4` exact marginal-gain filter boundary)
- Approximate marginal-gain greedy, `matroidPolytope` non-membership, `pipageRound` on non-monotone
  cut & loop matroid, and 2-step `continuousGreedy` beating `1/2`-tight greedy
-/

namespace CslibFrontierTests.SubmodularGreedy

section CardinalityGreedy

open Cslib Cslib.Query Cslib.Algorithms.Lean.Submodular

-- Supermodular non-example `|S|^2`.
example : ¬ IsSubmodular (fun S : Finset (Fin 2) => S.card * S.card) := by
  intro h
  have h01 := h {0} {1}
  dsimp only at h01
  have hu : (({0} : Finset (Fin 2)) ∪ {1}).card = 2 := by decide
  have hi : (({0} : Finset (Fin 2)) ∩ {1}).card = 0 := by decide
  have h0 : ({0} : Finset (Fin 2)).card = 1 := by decide
  have h1 : ({1} : Finset (Fin 2)).card = 1 := by decide
  rw [hu, hi, h0, h1] at h01
  omega

private def demoCover : Fin 4 → Finset (Fin 5)
  | 0 => {0, 1, 2} | 1 => {2, 3} | 2 => {3, 4} | 3 => {0, 4}

private def demoWeight : Fin 5 → ℕ
  | 0 => 4 | 1 => 3 | 2 => 3 | 3 => 5 | 4 => 4

private def demoObj : Finset (Fin 4) → ℕ := weightedCoverage demoCover demoWeight
private def demoOracle : {ι : Type} → ValueQuery (Fin 4) ℕ ι → ι := ValueQuery.oracleOf demoObj

section Checks
set_option linter.hashCommand false
#guard submodularGreedy demoObj [0, 1, 2, 3] 2 == ({0, 2} : Finset (Fin 4))
#guard demoObj (submodularGreedy demoObj [0, 1, 2, 3] 2) == 19
#guard (submodularGreedyQuery [0, 1, 2, 3] 2).eval demoOracle == ({0, 2} : Finset (Fin 4))
#guard (submodularGreedyQuery [0, 1, 2, 3] 2).countQueries demoOracle == 7
#guard (submodularGreedyQuery [0, 1, 0, 2, 3, 2, 1] 2).countQueries demoOracle == 7
#guard (submodularGreedyQuery [0, 1, 0, 2, 3] 1).countQueries demoOracle == 4
#guard (submodularGreedyQuery [0, 1, 2, 3] 6).countQueries demoOracle == 10
end Checks

-- Exact Nemhauser–Wolsey tightness at `k = 1, 2, 3`.
example :
    tightObjective (β := ℚ) 1
      (submodularGreedy (tightObjective (β := ℚ) 1) (tightCandidates 1) 1) = 1 ∧
    tightObjective (β := ℚ) 2
      (submodularGreedy (tightObjective (β := ℚ) 2) (tightCandidates 2) 2) = 3 / 4 ∧
    tightObjective (β := ℚ) 3
      (submodularGreedy (tightObjective (β := ℚ) 3) (tightCandidates 3) 3) = 19 / 27 := by
  rw [submodularGreedy_tightObjective_eq (by decide),
    submodularGreedy_tightObjective_eq (by decide),
    submodularGreedy_tightObjective_eq (by decide)]
  norm_num

end CardinalityGreedy

section MatroidAndPSystem

open Cslib Cslib.Query Cslib.Algorithms.Lean.Submodular Cslib.Algorithms.Lean.Matroid

private def tightOracle : {ι : Type} → ValueIndepQuery (Fin 3) ℤ ι → ι :=
  SumQuery.combine (ValueQuery.oracleOf matroidTightObjective)
    (IndepQuery.oracleOf matroidTightIndep)

private def pathIndep (S : Finset (Fin 3)) : Bool :=
  !(decide ((1 : Fin 3) ∈ S) && (decide ((0 : Fin 3) ∈ S) || decide ((2 : Fin 3) ∈ S)))

private def unitWeight : Fin 3 → ℤ := fun _ => 1

section Checks
set_option linter.hashCommand false
#guard submodularMatroidGreedy matroidTightObjective matroidTightIndep [0, 1, 2] == {0, 2}
#guard matroidTightObjective {0, 2} == 1
#guard matroidTightObjective {1, 2} == 2
#guard (submodularMatroidGreedyQuery [0, 1, 2]).eval tightOracle == ({0, 2} : Finset (Fin 3))
#guard SumQuery.countInr tightOracle (submodularMatroidGreedyQuery [0, 1, 2]) == 6
#guard SumQuery.countInl tightOracle (submodularMatroidGreedyQuery [0, 1, 2]) == 4
#guard (submodularMatroidGreedyQuery [0, 1, 0, 2, 1]).eval tightOracle == ({0, 2} : Finset (Fin 3))
#guard SumQuery.countInr tightOracle (submodularMatroidGreedyQuery [0, 1, 0, 2, 1]) == 6
#guard SumQuery.countInl tightOracle (submodularMatroidGreedyQuery [0, 1, 0, 2, 1]) == 4
#guard (submodularMatroidGreedyQuery ([] : List (Fin 3))).countQueries tightOracle == 0
#guard submodularMatroidGreedy (modularSum unitWeight) pathIndep [1, 0, 2] == {1}
end Checks

-- Path matchings form a `2`-system, not a matroid (`¬ IsPSystem _ 1`), attaining Jenkyns `1/2`.
example :
    ¬ ∃ M : Matroid (Fin 3), ∀ S : Finset (Fin 3), pathIndep S = true ↔ M.Indep (S : Set _) := by
  rintro ⟨M, hM⟩
  have h1 : IsPSystem (fun S => pathIndep S = true) 1 := (isPSystem_matroid M).of_iff hM
  exact absurd (h1.card_le_mul_card_of_blocked (S := {1}) (T := {0, 2}) (by decide) (by decide)
    (by decide)) (by decide)

private def rightIndep (S : Finset (Fin 3)) : Bool :=
  !(decide ((1 : Fin 3) ∈ S) && decide ((2 : Fin 3) ∈ S))

private noncomputable def rightMatroid : Matroid (Fin 3) :=
  (IndepMatroid.ofFinset Set.univ (fun S => rightIndep S = true) (by decide) (by decide)
    (by decide) (fun _ _ => Set.subset_univ _)).matroid

private noncomputable def pathMatroids : Fin 2 → Matroid (Fin 3)
  | 0 => matroidTightMatroid
  | 1 => rightMatroid

example : IsPSystem (fun S => pathIndep S = true) 2 := by
  refine (isPSystem_iInter_matroid pathMatroids).of_iff fun S => ?_
  have h : pathIndep S = true ↔ matroidTightIndep S = true ∧ rightIndep S = true := by
    revert S; decide
  rw [h, matroidTightIndep_iff, show rightIndep S = true ↔ rightMatroid.Indep (S : Set (Fin 3)) by
    simp [rightMatroid], Fin.forall_fin_two]
  rfl

example : ∑ x ∈ ({0, 2} : Finset (Fin 3)), unitWeight x =
    2 • ∑ x ∈ submodularMatroidGreedy (modularSum unitWeight) pathIndep [1, 0, 2],
      unitWeight x := by
  decide

example (p : ℕ) : ¬ IsPSystem (fun _ : Finset (Fin 3) => False) p := fun h => h.indep_empty

end MatroidAndPSystem

section NonMonotoneAndKnapsack

open Cslib.Query Cslib.Algorithms.Lean.Submodular

private def nonMonoCut (S : Finset (Fin 3)) : ℤ :=
  (if (0 : Fin 3) ∈ S ∧ (1 : Fin 3) ∉ S then 2 else 0) +
  (if (1 : Fin 3) ∈ S ∧ (0 : Fin 3) ∉ S then 2 else 0) +
  (if (1 : Fin 3) ∈ S ∧ (2 : Fin 3) ∉ S then 3 else 0)

private def cutOracle : {ι : Type} → ValueQuery (Fin 3) ℤ ι → ι := ValueQuery.oracleOf nonMonoCut

private def sepVal : Fin 3 → ℚ | 0 => 2 | 1 => 10 | 2 => 10
private def sepWeight : Fin 3 → ℚ | 0 => 1 | 1 => 10 | 2 => 10
private def sepObj : Finset (Fin 3) → ℚ := modularSum sepVal
private def sepOracle : {ι : Type} → ValueWeightQuery (Fin 3) ℚ ι → ι :=
  SumQuery.combine (ValueQuery.oracleOf sepObj) (WeightQuery.oracleOf sepWeight)

private def boundaryVal : Fin 5 → ℚ | 4 => 5 | _ => 2
private def boundaryWeight : Fin 5 → ℚ | 4 => 4 | _ => 1
private def boundaryObj : Finset (Fin 5) → ℚ := modularSum boundaryVal
private def boundaryOracle : {ι : Type} → ValueWeightQuery (Fin 5) ℚ ι → ι :=
  SumQuery.combine (ValueQuery.oracleOf boundaryObj) (WeightQuery.oracleOf boundaryWeight)

section Checks
set_option linter.hashCommand false
#guard doubleGreedyDet nonMonoCut ([] : List (Fin 3)) == ∅
#guard (doubleGreedyDetQuery (α := Fin 3) (β := ℤ) []).countQueries cutOracle == 0
#guard knapsackGreedy sepObj sepWeight 20 ([] : List (Fin 3)) == ∅
#guard (knapsackGreedyQuery (α := Fin 3) (β := ℚ) [] 20).countQueries sepOracle == 0
#guard sviridenkoGreedy sepObj sepWeight 20 ([] : List (Fin 3)) == ∅
#guard (sviridenkoGreedyQuery (α := Fin 3) (β := ℚ) [] 20).countQueries sepOracle == 0
#guard doubleGreedyDet nonMonoCut [0, 1, 2] == ({0, 2} : Finset (Fin 3))
#guard (doubleGreedyDetQuery [0, 1, 2]).eval cutOracle == ({0, 2} : Finset (Fin 3))
#guard (doubleGreedyDetQuery [0, 1, 2]).countQueries cutOracle == 6
#guard (doubleGreedyDetQuery [0, 1, 0, 2, 1]).eval cutOracle == ({0, 2} : Finset (Fin 3))
#guard (doubleGreedyDetQuery [0, 1, 0, 2, 1]).countQueries cutOracle == 6
#guard knapsackGreedy sepObj sepWeight 0 [0, 1, 2] == ∅
#guard SumQuery.countInl sepOracle (knapsackGreedyQuery [0, 1, 2] 0) == 0
#guard SumQuery.countInr sepOracle (knapsackGreedyQuery [0, 1, 2] 0) == 3
#guard sviridenkoGreedy sepObj sepWeight 0 [0, 1, 2] == ∅
#guard SumQuery.countInl sepOracle (sviridenkoGreedyQuery [0, 1, 2] 0) == 0
#guard SumQuery.countInr sepOracle (sviridenkoGreedyQuery [0, 1, 2] 0) == 3
#guard knapsackGreedy sepObj sepWeight 20 [0, 1, 2] == ({0, 1} : Finset (Fin 3))
#guard (knapsackGreedyQuery [0, 1, 2] 20).eval sepOracle == ({0, 1} : Finset (Fin 3))
#guard SumQuery.countInl sepOracle (knapsackGreedyQuery [0, 1, 2] 20) == 10
#guard SumQuery.countInr sepOracle (knapsackGreedyQuery [0, 1, 2] 20) == 3
#guard (knapsackGreedyQuery [0, 1, 0, 2, 1, 2] 20).eval sepOracle == ({0, 1} : Finset (Fin 3))
#guard SumQuery.countInl sepOracle (knapsackGreedyQuery [0, 1, 0, 2, 1, 2] 20) == 10
#guard SumQuery.countInr sepOracle (knapsackGreedyQuery [0, 1, 0, 2, 1, 2] 20) == 3
#guard sviridenkoGreedy sepObj sepWeight 20 [0, 1, 2] == ({1, 2} : Finset (Fin 3))
#guard (sviridenkoGreedyQuery [0, 1, 2] 20).eval sepOracle == ({1, 2} : Finset (Fin 3))
#guard SumQuery.countInr sepOracle (sviridenkoGreedyQuery [0, 1, 2] 20) == 3
#guard (sviridenkoGreedyQuery [0, 1, 0, 2, 1, 2] 20).eval sepOracle == ({1, 2} : Finset (Fin 3))
#guard SumQuery.countInr sepOracle (sviridenkoGreedyQuery [0, 1, 0, 2, 1, 2] 20) == 3
#guard SumQuery.countInl sepOracle (sviridenkoGreedyQuery [0, 1, 2] 20) ==
  SumQuery.countInl sepOracle (sviridenkoGreedyQuery [0, 1, 0, 2, 1, 2] 20)
#guard sviridenkoGreedy boundaryObj boundaryWeight 4 [0, 1, 2, 3, 4] ==
  ({0, 1, 2, 3} : Finset (Fin 5))
#guard (sviridenkoGreedyQuery [0, 1, 2, 3, 4] 4).eval boundaryOracle ==
  ({0, 1, 2, 3} : Finset (Fin 5))
#guard SumQuery.countInr boundaryOracle (sviridenkoGreedyQuery [0, 1, 2, 3, 4] 4) == 5
end Checks

/-- Sample-path and distributional independence witness for element-indexed `CoinQuery (Fin 4)` on
two disjoint undirected `K₂` edges `0 — 2` and `1 — 3` (`Fin 4`), where steps `0` and `1` both face
exact flip bias `1/2`:
1. Sample-path independence: `CoinQuery.oracleOf` realizes all four combinations of `(b₀, b₁)` —
   including opposite outcomes `(true, false)` yielding `{0, 3}` and `(false, true)` yielding
   `{1, 2}` at identical flip bias `1/2` — with exact `8` value queries and `4` coin flips along
   every path.
2. Distributional independence: interpreting `doubleGreedyRandQuery [0, 1, 2, 3]` into `PMF` via
   `doubleGreedyRandHandler` draws independent Bernoulli coins at indices `0` and `1`, assigning
   exact probability `1/4 = (1/2) * (1/2)` to each of `{0, 1}`, `{0, 3}`, `{1, 2}`, and `{2, 3}`. -/
example :
    let twoEdgeCut : Finset (Fin 4) → ℝ := fun S =>
      (if ((0 : Fin 4) ∈ S ↔ (2 : Fin 4) ∉ S) then 1 else 0) +
      (if ((1 : Fin 4) ∈ S ↔ (3 : Fin 4) ∉ S) then 1 else 0)
    let xs : List (Fin 4) := [0, 1, 2, 3]
    let oTT : {ι : Type} → SumQuery (ValueQuery (Fin 4) ℝ) (CoinQuery (Fin 4)) ι → ι :=
      SumQuery.combine (ValueQuery.oracleOf twoEdgeCut)
        (CoinQuery.oracleOf (![true, true, false, false] : Fin 4 → Bool))
    let oTF : {ι : Type} → SumQuery (ValueQuery (Fin 4) ℝ) (CoinQuery (Fin 4)) ι → ι :=
      SumQuery.combine (ValueQuery.oracleOf twoEdgeCut)
        (CoinQuery.oracleOf (![true, false, false, true] : Fin 4 → Bool))
    let oFT : {ι : Type} → SumQuery (ValueQuery (Fin 4) ℝ) (CoinQuery (Fin 4)) ι → ι :=
      SumQuery.combine (ValueQuery.oracleOf twoEdgeCut)
        (CoinQuery.oracleOf (![false, true, true, false] : Fin 4 → Bool))
    let oFF : {ι : Type} → SumQuery (ValueQuery (Fin 4) ℝ) (CoinQuery (Fin 4)) ι → ι :=
      SumQuery.combine (ValueQuery.oracleOf twoEdgeCut)
        (CoinQuery.oracleOf (![false, false, true, true] : Fin 4 → Bool))
    let μ := (doubleGreedyRandQuery xs).liftM (doubleGreedyRandHandler twoEdgeCut)
    (doubleGreedyRandQuery xs).eval oTT = {0, 1} ∧
    (doubleGreedyRandQuery xs).eval oTF = {0, 3} ∧
    (doubleGreedyRandQuery xs).eval oFT = {1, 2} ∧
    (doubleGreedyRandQuery xs).eval oFF = {2, 3} ∧
    SumQuery.countInl oTF (doubleGreedyRandQuery xs) = 8 ∧
    SumQuery.countInr oTF (doubleGreedyRandQuery xs) = 4 ∧
    (μ {0, 1}).toReal = 1 / 4 ∧
    (μ {0, 3}).toReal = 1 / 4 ∧
    (μ {1, 2}).toReal = 1 / 4 ∧
    (μ {2, 3}).toReal = 1 / 4 := by
  intro twoEdgeCut xs oTT oTF oFT oFF μ
  have hμ : μ = doubleGreedyRand twoEdgeCut xs := liftM_doubleGreedyRandQuery twoEdgeCut xs
  have hto : xs.toFinset = {0, 1, 2, 3} := by decide
  have hed : xs.eraseDups = [0, 1, 2, 3] := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eval_doubleGreedyRandQuery_combine]
    decide
  · rw [eval_doubleGreedyRandQuery_combine]
    decide
  · rw [eval_doubleGreedyRandQuery_combine]
    decide
  · rw [eval_doubleGreedyRandQuery_combine]
    decide
  · rw [countInl_doubleGreedyRandQuery_eq]
    decide
  · rw [countInr_doubleGreedyRandQuery_eq]
    decide
  · rw [hμ, doubleGreedyRand_apply_toReal twoEdgeCut xs (by decide), hto, hed]
    norm_num [doubleGreedyPathProb, doubleGreedyProb, twoEdgeCut]
  · rw [hμ, doubleGreedyRand_apply_toReal twoEdgeCut xs (by decide), hto, hed]
    norm_num [doubleGreedyPathProb, doubleGreedyProb, twoEdgeCut]
  · rw [hμ, doubleGreedyRand_apply_toReal twoEdgeCut xs (by decide), hto, hed]
    norm_num [doubleGreedyPathProb, doubleGreedyProb, twoEdgeCut]
  · rw [hμ, doubleGreedyRand_apply_toReal twoEdgeCut xs (by decide), hto, hed]
    norm_num [doubleGreedyPathProb, doubleGreedyProb, twoEdgeCut]

end NonMonotoneAndKnapsack

section ContinuousGreedy

open Cslib Cslib.Query Cslib.Algorithms.Lean.Submodular Cslib.Algorithms.Lean.Matroid

private def tightObjQ : Finset (Fin 3) → ℚ := weightedCoverage matroidTightCover fun _ => 1
private def halfGain (S : Finset (Fin 3)) (c : Fin 3) : ℚ :=
  if c = 1 then (1 / 2 : ℚ) * marginalGain tightObjQ S c else marginalGain tightObjQ S c
private def approxOracle : {ι : Type} → MarginalGainIndepQuery (Fin 3) ℚ ι → ι :=
  SumQuery.combine (MarginalGainQuery.oracleOf halfGain) (IndepQuery.oracleOf matroidTightIndep)

section Checks
set_option linter.hashCommand false
#guard marginalGainMatroidGreedy halfGain matroidTightIndep [1, 0, 2] == {0, 2}
#guard marginalGainMatroidGreedy (marginalGain tightObjQ) matroidTightIndep [1, 0, 2] == {1, 2}
#guard (marginalGainMatroidGreedyQuery [1, 0, 2]).eval approxOracle == ({0, 2} : Finset (Fin 3))
#guard SumQuery.countInr approxOracle (marginalGainMatroidGreedyQuery [1, 0, 2]) == 6
#guard SumQuery.countInl approxOracle (marginalGainMatroidGreedyQuery [1, 0, 2]) == 4
#guard SumQuery.countInr approxOracle (marginalGainMatroidGreedyQuery [1, 0, 1, 2, 0]) == 6
#guard SumQuery.countInl approxOracle (marginalGainMatroidGreedyQuery [1, 0, 1, 2, 0]) == 4
#guard (marginalGainMatroidGreedyQuery ([] : List (Fin 3))).countQueries approxOracle == 0
#guard (continuousGreedy tightObjQ matroidTightIndep [0, 1, 2] 2 0,
    continuousGreedy tightObjQ matroidTightIndep [0, 1, 2] 2 1,
    continuousGreedy tightObjQ matroidTightIndep [0, 1, 2] 2 2) == (1 / 2, 1 / 2, 1)
#guard multilinearExt tightObjQ (continuousGreedy tightObjQ matroidTightIndep [0, 1, 2] 2) == 3 / 2
end Checks

-- `![1, 1, 0]` is outside `matroidPolytope matroidTightMatroid` (rank `{0, 1}` is `1 < 2`).
example : (![1, 1, 0] : Fin 3 → ℚ) ∉ matroidPolytope (β := ℚ) matroidTightMatroid := by
  intro hmem
  have hsum := hmem.2 {0, 1}
  have hrk : matroidRk matroidTightMatroid ({0, 1} : Finset (Fin 3)) ≤ 1 := by
    have hbasis : matroidTightMatroid.IsBasis' (({0} : Finset (Fin 3)) : Set (Fin 3))
        (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) := by
      refine ⟨⟨(matroidTightIndep_iff {0}).mp (by decide),
          Finset.coe_subset.mpr (by decide)⟩,
        fun J ⟨hJ_ind, hJ_sub⟩ h0J e heJ => ?_⟩
      have he01 : e = 0 ∨ e = 1 := by simpa using hJ_sub heJ
      rcases he01 with rfl | rfl
      · simp
      · have h01 : matroidTightMatroid.Indep (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) :=
          hJ_ind.subset (by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx1
            · exact h0J (by simp)
            · exact (Finset.mem_singleton.mp hx1) ▸ heJ)
        exact absurd ((matroidTightIndep_iff {0, 1}).mpr h01) (by decide)
    have hcast : ((matroidRk matroidTightMatroid {0, 1} : ℕ) : ℕ∞) = 1 := by
      rw [matroidRk_cast, ← hbasis.encard_eq_eRk]; simp
    exact le_of_eq (Nat.cast_injective hcast)
  have hsum_val : ∑ i ∈ ({0, 1} : Finset (Fin 3)), (![1, 1, 0] : Fin 3 → ℚ) i = 2 := by
    rw [Finset.sum_pair (by decide)]; norm_num
  rw [hsum_val] at hsum
  have hrkQ : (matroidRk matroidTightMatroid {0, 1} : ℚ) ≤ 1 := by exact_mod_cast hrk
  linarith

-- Boundary witnesses for `pipageRound`: non-monotone `cutObj` and matroid with loop `0`.
private def cutObj (S : Finset (Fin 2)) : ℚ := if S.card = 1 then 1 else 0

private theorem isSubmodular_cutObj : IsSubmodular cutObj := by
  intro A B
  have hcard : (A ∪ B).card + (A ∩ B).card = A.card + B.card := Finset.card_union_add_card_inter A B
  have hA : A.card ≤ 2 := (Finset.card_le_univ A).trans_eq (Fintype.card_fin 2)
  have hB : B.card ≤ 2 := (Finset.card_le_univ B).trans_eq (Fintype.card_fin 2)
  have hU : (A ∪ B).card ≤ 2 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin 2)
  have hI : (A ∩ B).card ≤ 2 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin 2)
  have hIA : (A ∩ B).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
  have hIB : (A ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
  simp only [cutObj]
  split_ifs <;> norm_num <;> omega

private theorem multilinearExt_cutObj_formula (x : Fin 2 → ℚ) :
    multilinearExt cutObj x = x 0 * (1 - x 1) + x 1 * (1 - x 0) := by
  have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  unfold multilinearExt subsetWeight
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [show (∅ : Finset (Fin 2))ᶜ = {0, 1} by decide,
    show ({0} : Finset (Fin 2))ᶜ = {1} by decide, show ({1} : Finset (Fin 2))ᶜ = {0} by decide,
    show ({0, 1} : Finset (Fin 2))ᶜ = ∅ by decide, show cutObj ∅ = 0 by decide,
    show cutObj {0} = 1 by decide, show cutObj {1} = 1 by decide,
    show cutObj {0, 1} = 0 by decide, Finset.prod_empty, Finset.prod_singleton]
  ring

example :
    let M : Matroid (Fin 2) := Matroid.freeOn Set.univ
    let I := pipageRound cutObj M ![1 / 2, 1 / 2]
    ¬ Monotone cutObj ∧ M.Indep (I : Set (Fin 2)) ∧ (1 / 2 : ℚ) ≤ cutObj I := by
  dsimp only
  set M : Matroid (Fin 2) := Matroid.freeOn Set.univ
  have h01 : Set.indicator (({0, 1} : Finset (Fin 2)) : Set (Fin 2)) (1 : Fin 2 → ℚ) ∈
      matroidPolytope (β := ℚ) M :=
    indicator_mem_matroidPolytope (Matroid.freeOn_indep_iff.mpr (Set.subset_univ _))
  have hmid := convex_matroidPolytope (β := ℚ) M (zero_mem_matroidPolytope M) h01
    (a := (1 / 2 : ℚ)) (b := (1 / 2 : ℚ)) (by norm_num) (by norm_num) (by norm_num)
  have heq : ((1 / 2 : ℚ) • (0 : Fin 2 → ℚ) +
      (1 / 2 : ℚ) • Set.indicator (({0, 1} : Finset (Fin 2)) : Set (Fin 2)) 1) =
        ![1 / 2, 1 / 2] := by
    ext i; fin_cases i <;> norm_num [Set.indicator_apply]
  rw [heq] at hmid
  refine ⟨fun hm => by
      have := hm (show ({0} : Finset (Fin 2)) ⊆ {0, 1} by decide)
      norm_num [cutObj] at this,
    pipageRound_indep cutObj hmid, ?_⟩
  have hval : multilinearExt cutObj ![1 / 2, 1 / 2] = 1 / 2 := by
    rw [multilinearExt_cutObj_formula]; norm_num
  exact le_of_eq_of_le hval.symm (multilinearExt_le_pipageRound isSubmodular_cutObj hmid)

example :
    let M : Matroid (Fin 2) := Matroid.freeOn {1}
    let I := pipageRound cutObj M ![0, 1 / 2]
    (![1 / 2, 0] : Fin 2 → ℚ) ∉ matroidPolytope (β := ℚ) M ∧
      M.Indep (I : Set (Fin 2)) ∧ (0 : Fin 2) ∉ I ∧ (1 / 2 : ℚ) ≤ cutObj I := by
  dsimp only
  set M : Matroid (Fin 2) := Matroid.freeOn {1}
  have hnotmem : (![1 / 2, 0] : Fin 2 → ℚ) ∉ matroidPolytope (β := ℚ) M := by
    intro hmem
    have hsum := hmem.2 {0}
    have hbasis : M.IsBasis' (∅ : Set (Fin 2)) (({0} : Finset (Fin 2)) : Set (Fin 2)) := by
      refine ⟨⟨M.empty_indep, Set.empty_subset _⟩, fun J ⟨hJ_ind, hJ_sub⟩ _ e heJ => ?_⟩
      have he0 : e = 0 := by simpa using hJ_sub heJ
      have he1 : e = 1 := by simpa [M] using Matroid.freeOn_indep_iff.mp hJ_ind heJ
      exact absurd (he0.symm.trans he1) (by decide)
    have hrk : matroidRk M ({0} : Finset (Fin 2)) = 0 :=
      Nat.cast_injective (by rw [matroidRk_cast, ← hbasis.encard_eq_eRk]; simp)
    simp [hrk] at hsum; norm_num at hsum
  have h1 : Set.indicator (({1} : Finset (Fin 2)) : Set (Fin 2)) (1 : Fin 2 → ℚ) ∈
      matroidPolytope (β := ℚ) M :=
    indicator_mem_matroidPolytope (Matroid.freeOn_indep_iff.mpr (by simp))
  have hmid := convex_matroidPolytope (β := ℚ) M (zero_mem_matroidPolytope M) h1
    (a := (1 / 2 : ℚ)) (b := (1 / 2 : ℚ)) (by norm_num) (by norm_num) (by norm_num)
  have heq : ((1 / 2 : ℚ) • (0 : Fin 2 → ℚ) +
      (1 / 2 : ℚ) • Set.indicator (({1} : Finset (Fin 2)) : Set (Fin 2)) 1) = ![0, 1 / 2] := by
    ext i; fin_cases i <;> norm_num [Set.indicator_apply]
  rw [heq] at hmid
  have hind : M.Indep ((pipageRound cutObj M ![0, 1 / 2] : Finset (Fin 2)) : Set (Fin 2)) :=
    pipageRound_indep cutObj hmid
  have h0not : (0 : Fin 2) ∉ pipageRound cutObj M ![0, 1 / 2] := fun h0 =>
    absurd (by simpa [M] using Matroid.freeOn_indep_iff.mp hind h0 : (0 : Fin 2) = 1) (by decide)
  have hval : multilinearExt cutObj ![0, 1 / 2] = 1 / 2 := by
    rw [multilinearExt_cutObj_formula]; norm_num
  refine ⟨hnotmem, hind, h0not,
    le_of_eq_of_le hval.symm (multilinearExt_le_pipageRound isSubmodular_cutObj hmid)⟩

end ContinuousGreedy

end CslibFrontierTests.SubmodularGreedy
