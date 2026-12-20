/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Computability.Circuit.Boolean.Khrapchenko
import CslibFrontier.Foundations.LinearAlgebra.Matrix.CutRankSubmodularity
import CslibFrontier.Foundations.LinearAlgebra.Matrix.DisjMod2RankSeparation
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum

/-!
# Concrete witnesses for cut-rank submodularity, `DISJ_k` doubling, and `MOD_2` rank separation

Exercises `Matrix.CutRankSubmodularity` and `Matrix.DisjMod2RankSeparation` as an ordinary `module`
client with concrete witnesses, counterexamples, and sharp boundary checks:

* **Asymmetric DAG witness (`p3Dir`):** directed path `0 → 1 → 2` over `ZMod 2` has
  `cutRank {0, 1} = 1 ≠ 0 = cutRank {0, 1}ᶜ` and `¬ p3Dir.IsSymm`, confirming `cutRank_submodular`
  genuinely covers asymmetric DAGs where `IsSymm.cutRank_compl` fails.
* **Internal-cut `> N` witness (`fanin2Dag6`):** strict topological fan-in-2 DAG with `N = 2`
  inputs `{0, 1}` and `S = 4` gates `{2, 3, 4, 5}` (`V = 6`) achieves `cutRank {0, 2, 4} = 3 > 2`,
  refuting global `≤ N` caps on `(N + S)`-vertex DAGs while `sum_cutRank_le_card_of_subset` caps
  every input-set partition at `≤ 2`.
* **Tree tightness (`path4`):** path `P_4` tightly saturates `2 * cutRank = N` (`2 * 2 = 4`).
* **Bipartite matroid connectivity (`c6Biadj`):** 6-cycle bipartite graph over `ZMod 2` confirms
  `colConnectivity (fromCols 1 B) A = (fromBlocks 0 B Bᵀ 0).cutRank A = 3` ([Oum2022, §1, p. 3]).
* **Unsound `Φ_sq(X) = cutRank(X)²` rejection (`match4`):** matching `{(0, 2), (1, 3)}` breaks
  submodularity (`1² + 1² = 2 < 2² + 0² = 4`) and 1-step rank increment (`8² - 7² = 15 > 1`).
* **CHOPRS20 sharpness & `DISJ_3` non-subadditivity:** `k = 1` equality (`2 = 2`), `k = 2`
  boundary (`2 = 2 < 4`), `k = 3` strict chain (`2 < 3 < 8`), `DISJ_3` sum-subadditivity break
  (`4 + 2 = 6 < 8`), and Sylvester–Hadamard char-`2` collapse (`1` over `ZMod 2` vs `8` over `ℚ`
  and `ZMod 3`).
* **Khrapchenko non-submodularity control:** exact `hammingEdges` calculation on `BitString 3`
  certifying `K_full(1_{000}) + K_full(1_{011}) = 18/7 < 3 = K_full(1_{000} ∨ 1_{011})`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.CutRankSubmodularity

open Finset Matrix Cslib.ForMathlib.Matrix Set

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-! ### 1. Asymmetric DAG non-vacuity witness (`p3Dir`) -/

/-- Directed 3-vertex path `0 → 1 → 2` over `ZMod 2`. -/
private def p3Dir : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of fun i j => if i.val + 1 = j.val then 1 else 0

/-- `p3Dir` is asymmetric (`cutRank {0, 1} = 1 ≠ 0 = cutRank {0, 1}ᶜ`), while `cutRank_submodular`
still applies to it. -/
example :
    p3Dir.cutRank ({0, 1} : Set (Fin 3)) = 1 ∧
    p3Dir.cutRank (({0, 1} : Set (Fin 3))ᶜ) = 0 ∧
    ¬ p3Dir.IsSymm ∧
    p3Dir.cutRank (({0} : Set (Fin 3)) ∪ {1}) + p3Dir.cutRank (({0} : Set (Fin 3)) ∩ {1}) ≤
      p3Dir.cutRank {0} + p3Dir.cutRank {1} := by
  have h1 : p3Dir.cutRank ({0, 1} : Set (Fin 3)) = 1 := by
    rw [Matrix.cutRank_eq_rank]
    have hle : (p3Dir.submatrix ((↑) : ({0, 1} : Set (Fin 3)) → Fin 3)
        ((↑) : ↥({0, 1} : Set (Fin 3))ᶜ → Fin 3)).rank ≤ 1 := by
      have hcard : Fintype.card ↥({0, 1} : Set (Fin 3))ᶜ = 1 := by decide
      exact (Matrix.rank_le_card_width _).trans hcard.le
    have hne : (p3Dir.submatrix ((↑) : ({0, 1} : Set (Fin 3)) → Fin 3)
        ((↑) : ↥({0, 1} : Set (Fin 3))ᶜ → Fin 3)) ≠ 0 := by
      intro hz
      have h0 := congrFun (congrFun hz ⟨1, by decide⟩) ⟨2, by decide⟩
      simp [p3Dir] at h0
    have hpos : 0 < (p3Dir.submatrix ((↑) : ({0, 1} : Set (Fin 3)) → Fin 3)
        ((↑) : ↥({0, 1} : Set (Fin 3))ᶜ → Fin 3)).rank :=
      Nat.pos_of_ne_zero fun hr => hne (Matrix.rank_eq_zero_iff.mp hr)
    omega
  have h2 : p3Dir.cutRank (({0, 1} : Set (Fin 3))ᶜ) = 0 := by
    rw [Matrix.cutRank_eq_rank, Matrix.rank_eq_zero_iff]
    ext ⟨i, hi⟩ ⟨j, hj⟩
    fin_cases i <;> fin_cases j <;> simp [p3Dir] at hi hj ⊢
  have hns : ¬ p3Dir.IsSymm := fun hs => by
    have h01 := congrFun (congrFun hs.eq 1) 0
    simp [p3Dir] at h01
  exact ⟨h1, h2, hns, p3Dir.cutRank_submodular {0} {1}⟩

/-- `Matrix.blockRank_le_add_ncard_sdiff` holds without `S' ⊆ S`: on `p3Dir` with `S = {0, 1}`
and `S' = {1, 2}`, both `¬ (S' ⊆ S)` and `2 = blockRank S T ≤ blockRank S' T + |S \ S'| = 1 + 1`. -/
example :
    ¬ (({1, 2} : Set (Fin 3)) ⊆ {0, 1}) ∧
    p3Dir.blockRank ({0, 1} : Set (Fin 3)) {1, 2} = 2 ∧
    p3Dir.blockRank ({1, 2} : Set (Fin 3)) {1, 2} = 1 ∧
    p3Dir.blockRank ({0, 1} : Set (Fin 3)) {1, 2} ≤
      p3Dir.blockRank ({1, 2} : Set (Fin 3)) {1, 2} +
        (({0, 1} : Set (Fin 3)) \ {1, 2}).ncard := by
  have hnonsub : ¬ (({1, 2} : Set (Fin 3)) ⊆ {0, 1}) := fun h => by
    have hmem : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := h (by decide)
    revert hmem
    decide
  have hS : p3Dir.blockRank ({0, 1} : Set (Fin 3)) {1, 2} = 2 := by
    have hle : p3Dir.blockRank ({0, 1} : Set (Fin 3)) {1, 2} ≤ 2 := by
      have hcard : (({0, 1} : Set (Fin 3))).ncard = 2 := Set.ncard_pair (by decide)
      exact (p3Dir.blockRank_le_ncard _ _).trans hcard.le
    have hli : LinearIndependent (ZMod 2)
        (p3Dir.submatrix ((↑) : ({0, 1} : Set (Fin 3)) → Fin 3)
          ((↑) : ({1, 2} : Set (Fin 3)) → Fin 3)).row := by
      rw [Fintype.linearIndependent_iff]
      intro g hg ⟨i, hi⟩
      have h1 := congrFun hg ⟨1, by decide⟩
      have h2 := congrFun hg ⟨2, by decide⟩
      have huniv : (Finset.univ : Finset ({0, 1} : Set (Fin 3))) =
          {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
      have hg0 : g ⟨0, by decide⟩ = 0 := by
        rw [Finset.sum_apply, huniv] at h1
        simpa [p3Dir] using h1
      have hg1 : g ⟨1, by decide⟩ = 0 := by
        rw [Finset.sum_apply, huniv] at h2
        simpa [p3Dir] using h2
      fin_cases i
      · exact hg0
      · exact hg1
      · exact absurd hi (by decide)
    have hge : 2 ≤ p3Dir.blockRank ({0, 1} : Set (Fin 3)) {1, 2} := by
      rw [Matrix.blockRank_eq_rank]
      have hc : Fintype.card ({0, 1} : Set (Fin 3)) = 2 := by decide
      exact hc.symm.trans_le hli.rank_matrix.ge
    omega
  have hS' : p3Dir.blockRank ({1, 2} : Set (Fin 3)) {1, 2} = 1 := by
    have hne : p3Dir.submatrix ((↑) : ({1, 2} : Set (Fin 3)) → Fin 3)
        ((↑) : ({1, 2} : Set (Fin 3)) → Fin 3) ≠ 0 := fun hz => by
      have h := congrFun (congrFun hz ⟨1, by decide⟩) ⟨2, by decide⟩
      simp [p3Dir] at h
    have hpos : 0 < p3Dir.blockRank ({1, 2} : Set (Fin 3)) {1, 2} := by
      rw [Matrix.blockRank_eq_rank]
      exact Nat.pos_of_ne_zero fun hr => hne (Matrix.rank_eq_zero_iff.mp hr)
    have hle : p3Dir.blockRank ({1, 2} : Set (Fin 3)) {1, 2} ≤ 1 := by
      have h2 : p3Dir.blockRank ({2} : Set (Fin 3)) {1, 2} = 0 := by
        rw [Matrix.blockRank_eq_rank, Matrix.rank_eq_zero_iff]
        ext ⟨i, hi⟩ ⟨j, hj⟩
        fin_cases i <;> fin_cases j <;> simp [p3Dir] at hi hj ⊢
      have h1 := Matrix.blockRank_le_add_ncard_sdiff p3Dir
        (S := ({1, 2} : Set (Fin 3))) (S' := {2}) {1, 2}
      have hsdiff : ({1, 2} : Set (Fin 3)) \ {2} = {1} := by
        ext x
        fin_cases x <;> decide
      have hc : (({1, 2} : Set (Fin 3)) \ {2}).ncard = 1 := by
        rw [hsdiff, Set.ncard_singleton]
      omega
    omega
  exact ⟨hnonsub, hS, hS', p3Dir.blockRank_le_add_ncard_sdiff _⟩

/-! ### 2. `(N + S)`-vertex fan-in-2 DAG internal cut `> N` vs input-set cap `≤ N` -/

/-- Directed edges of a strict fan-in-2 DAG with `N = 2` inputs `{0, 1}` and `S = 4` gates
`{2, 3, 4, 5}`: gate `2` reads `(0, 1)`, `3` reads `(0, 2)`, `4` reads `(1, 3)`, `5` reads
`(1, 4)`. -/
private def fanin2Edges (u v : Fin 6) : Bool :=
  (u == 0 && v == 2) || (u == 1 && v == 2) ||
  (u == 0 && v == 3) || (u == 2 && v == 3) ||
  (u == 1 && v == 4) || (u == 3 && v == 4) ||
  (u == 1 && v == 5) || (u == 4 && v == 5)

/-- Symmetrized adjacency matrix of `fanin2Edges` over any field `K`. -/
private def fanin2Dag6 (K : Type*) [Field K] : Matrix (Fin 6) (Fin 6) K :=
  Matrix.of fun i j => if fanin2Edges i j || fanin2Edges j i then 1 else 0

/-- `fanin2Dag6` is a strict topologically ordered fan-in-2 DAG (`N = 2` inputs of in-degree 0,
`S = 4` gates of in-degree 2) whose internal cut `{0, 2, 4}` has exact cut-rank `3 > 2 = N` over
every field `K`, while every partition of the inputs `I = {0, 1}` has cut-rank sum `≤ 2`. -/
example (K : Type*) [Field K] :
    (∀ u v : Fin 6, fanin2Edges u v = true → u < v) ∧
    (∀ i : Fin 6, #{u : Fin 6 | fanin2Edges u i = true} = if i.val < 2 then 0 else 2) ∧
    (fanin2Dag6 K).IsSymm ∧
    (fanin2Dag6 K).cutRank ({0, 2, 4} : Set (Fin 6)) = 3 ∧
    (fanin2Dag6 K).cutRank ({0} : Set (Fin 6)) +
      (fanin2Dag6 K).cutRank ({1} : Set (Fin 6)) ≤ 2 := by
  have htopo : ∀ u v : Fin 6, fanin2Edges u v = true → u < v := by decide
  have hindeg : ∀ i : Fin 6,
      #{u : Fin 6 | fanin2Edges u i = true} = if i.val < 2 then 0 else 2 := by decide
  have hsym : (fanin2Dag6 K).IsSymm := by
    ext i j
    simp only [transpose_apply, fanin2Dag6, of_apply, Bool.or_comm]
  have hcut : (fanin2Dag6 K).cutRank ({0, 2, 4} : Set (Fin 6)) = 3 := by
    rw [Matrix.cutRank_eq_rank]
    have hle : ((fanin2Dag6 K).submatrix ((↑) : ({0, 2, 4} : Set (Fin 6)) → Fin 6)
        ((↑) : ↥({0, 2, 4} : Set (Fin 6))ᶜ → Fin 6)).rank ≤ 3 := by
      have hc : Fintype.card ↥({0, 2, 4} : Set (Fin 6))ᶜ = 3 := by decide
      exact (Matrix.rank_le_card_width _).trans hc.le
    have hli : LinearIndependent K
        ((fanin2Dag6 K).submatrix ((↑) : ({0, 2, 4} : Set (Fin 6)) → Fin 6)
          ((↑) : ↥({0, 2, 4} : Set (Fin 6))ᶜ → Fin 6)).row := by
      rw [Fintype.linearIndependent_iff]
      intro g hg ⟨i, hi⟩
      have h1 := congrFun hg ⟨1, by decide⟩
      have h3 := congrFun hg ⟨3, by decide⟩
      have h5 := congrFun hg ⟨5, by decide⟩
      have hsum : ∀ j : ↥({0, 2, 4} : Set (Fin 6))ᶜ,
          (∑ x : ({0, 2, 4} : Set (Fin 6)), g x •
            ((fanin2Dag6 K).submatrix (↑) (↑)).row x) j =
          g ⟨0, by decide⟩ * fanin2Dag6 K 0 j.val +
          g ⟨2, by decide⟩ * fanin2Dag6 K 2 j.val +
          g ⟨4, by decide⟩ * fanin2Dag6 K 4 j.val := fun j => by
        have huniv : (Finset.univ : Finset ({0, 2, 4} : Set (Fin 6))) =
            {⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩} := by decide
        rw [Finset.sum_apply, huniv]
        simp [add_assoc]
      have hg4 : g ⟨4, by decide⟩ = 0 := by
        rw [hsum] at h5
        simpa [fanin2Dag6, fanin2Edges] using h5
      have hg2 : g ⟨2, by decide⟩ = 0 := by
        rw [hsum] at h1
        have h1' : g ⟨2, by decide⟩ + g ⟨4, by decide⟩ = 0 := by
          simpa [fanin2Dag6, fanin2Edges] using h1
        rw [hg4, add_zero] at h1'
        exact h1'
      have hg0 : g ⟨0, by decide⟩ = 0 := by
        rw [hsum] at h3
        have h3' : g ⟨0, by decide⟩ + g ⟨2, by decide⟩ + g ⟨4, by decide⟩ = 0 := by
          simpa [fanin2Dag6, fanin2Edges] using h3
        rw [hg2, hg4, add_zero, add_zero] at h3'
        exact h3'
      fin_cases i
      · exact hg0
      · exact absurd hi (by decide)
      · exact hg2
      · exact absurd hi (by decide)
      · exact hg4
      · exact absurd hi (by decide)
    have hge : 3 ≤ ((fanin2Dag6 K).submatrix ((↑) : ({0, 2, 4} : Set (Fin 6)) → Fin 6)
        ((↑) : ↥({0, 2, 4} : Set (Fin 6))ᶜ → Fin 6)).rank := by
      have hc : Fintype.card ({0, 2, 4} : Set (Fin 6)) = 3 := by decide
      exact hc.symm.trans_le hli.rank_matrix.ge
    omega
  have hpart : (fanin2Dag6 K).cutRank ({0} : Set (Fin 6)) +
      (fanin2Dag6 K).cutRank ({1} : Set (Fin 6)) ≤ 2 := by
    let P : ℕ → Finset (Fin 6) := fun j => if j = 0 then {0} else {1}
    have hsum := (fanin2Dag6 K).sum_cutRank_le_card_of_subset ({0, 1} : Finset ℕ) P {0, 1}
      (by
        intro a ha b hb hab
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [P, Function.onFun] at hab ⊢)
      (by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> simp [P])
    simpa [P] using hsum
  exact ⟨htopo, hindeg, hsym, hcut, hpart⟩

/-! ### 3. Tree tightness (`P_4`), bipartite connectivity (`C_6`), and unsound `Φ_sq` matching -/

/-- Path graph `P_4` adjacency matrix over `ZMod 2`. -/
private def path4 : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.of fun i j => if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0

/-- `P_4` tightly saturates `2 * cutRank ≤ |ι|` (`2 * 2 = 4`). -/
example : path4.cutRank ({0, 2} : Set (Fin 4)) = 2 ∧
    2 * path4.cutRank ({0, 2} : Set (Fin 4)) = Fintype.card (Fin 4) := by
  have hle : path4.cutRank ({0, 2} : Set (Fin 4)) ≤ 2 := by
    have h2 := path4.two_mul_cutRank_le_card ({0, 2} : Set (Fin 4))
    simp only [Fintype.card_fin] at h2
    omega
  have hli : LinearIndependent (ZMod 2)
      (path4.submatrix ((↑) : ({0, 2} : Set (Fin 4)) → Fin 4)
        ((↑) : ↥({0, 2} : Set (Fin 4))ᶜ → Fin 4)).row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg ⟨i, hi⟩
    have h1 := congrFun hg ⟨1, by decide⟩
    have h3 := congrFun hg ⟨3, by decide⟩
    have huniv : (Finset.univ : Finset ({0, 2} : Set (Fin 4))) =
        {⟨0, by decide⟩, ⟨2, by decide⟩} := by decide
    have hg2 : g ⟨2, by decide⟩ = 0 := by
      rw [Finset.sum_apply, huniv] at h3
      simpa [path4] using h3
    have hg0 : g ⟨0, by decide⟩ = 0 := by
      rw [Finset.sum_apply, huniv] at h1
      have h1' : g ⟨0, by decide⟩ + g ⟨2, by decide⟩ = 0 := by simpa [path4] using h1
      rw [hg2, add_zero] at h1'
      exact h1'
    fin_cases i
    · exact hg0
    · exact absurd hi (by decide)
    · exact hg2
    · exact absurd hi (by decide)
  have hge : 2 ≤ path4.cutRank ({0, 2} : Set (Fin 4)) := by
    rw [Matrix.cutRank_eq_rank]
    have hc : Fintype.card ({0, 2} : Set (Fin 4)) = 2 := by decide
    exact hc.symm.trans_le hli.rank_matrix.ge
  exact ⟨by omega, by simp [Fintype.card_fin]; omega⟩

/-- Biadjacency matrix of the 6-cycle `C_6` (`3 × 3` over `ZMod 2`). -/
private def c6Biadj : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  !![1, 1, 0; 0, 1, 1; 1, 0, 1]

/-- Concrete witness on `C_6` ([Oum2022, §1, p. 3]): systematic column-matroid connectivity equals
bipartite cut-rank (`= 3`) on `A = {inl 0, inl 1, inr 0}`. -/
example :
    (fromCols (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) c6Biadj).colConnectivity
      ({Sum.inl 0, Sum.inl 1, Sum.inr 0} : Set (Fin 3 ⊕ Fin 3)) =
    (fromBlocks (0 : Matrix (Fin 3) (Fin 3) (ZMod 2)) c6Biadj c6Biadjᵀ 0).cutRank
      ({Sum.inl 0, Sum.inl 1, Sum.inr 0} : Set (Fin 3 ⊕ Fin 3)) ∧
    (fromBlocks (0 : Matrix (Fin 3) (Fin 3) (ZMod 2)) c6Biadj c6Biadjᵀ 0).cutRank
      ({Sum.inl 0, Sum.inl 1, Sum.inr 0} : Set (Fin 3 ⊕ Fin 3)) = 3 := by
  set A : Set (Fin 3 ⊕ Fin 3) := {Sum.inl 0, Sum.inl 1, Sum.inr 0}
  refine ⟨Matrix.colConnectivity_fromCols_one_eq_cutRank c6Biadj A, ?_⟩
  rw [Matrix.cutRank_fromBlocks_zero]
  have hS1 : Sum.inl ⁻¹' A = ({0, 1} : Set (Fin 3)) := by
    ext x; fin_cases x <;> simp [A]
  have hT2 : Sum.inr ⁻¹' Aᶜ = ({1, 2} : Set (Fin 3)) := by
    ext x; fin_cases x <;> simp [A]
  have hS2 : Sum.inr ⁻¹' A = ({0} : Set (Fin 3)) := by
    ext x; fin_cases x <;> simp [A]
  have hT1 : Sum.inl ⁻¹' Aᶜ = ({2} : Set (Fin 3)) := by
    ext x; fin_cases x <;> simp [A]
  rw [hS1, hT2, hS2, hT1]
  have h1 : c6Biadj.blockRank ({0, 1} : Set (Fin 3)) ({1, 2} : Set (Fin 3)) = 2 := by
    rw [Matrix.blockRank_eq_rank]
    have hle : (c6Biadj.submatrix ((↑) : ({0, 1} : Set (Fin 3)) → Fin 3)
        ((↑) : ({1, 2} : Set (Fin 3)) → Fin 3)).rank ≤ 2 := by
      have hc : Fintype.card ({1, 2} : Set (Fin 3)) = 2 := by decide
      exact (Matrix.rank_le_card_width _).trans hc.le
    have hli : LinearIndependent (ZMod 2)
        (c6Biadj.submatrix ((↑) : ({0, 1} : Set (Fin 3)) → Fin 3)
          ((↑) : ({1, 2} : Set (Fin 3)) → Fin 3)).row := by
      rw [Fintype.linearIndependent_iff]
      intro g hg ⟨i, hi⟩
      have hcol1 := congrFun hg ⟨1, by decide⟩
      have hcol2 := congrFun hg ⟨2, by decide⟩
      have huniv : (Finset.univ : Finset ({0, 1} : Set (Fin 3))) =
          {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
      have hg1 : g ⟨1, by decide⟩ = 0 := by
        rw [Finset.sum_apply, huniv] at hcol2
        simpa [c6Biadj] using hcol2
      have hg0 : g ⟨0, by decide⟩ = 0 := by
        rw [Finset.sum_apply, huniv] at hcol1
        have h1' : g ⟨0, by decide⟩ + g ⟨1, by decide⟩ = 0 := by simpa [c6Biadj] using hcol1
        rw [hg1, add_zero] at h1'
        exact h1'
      fin_cases i
      · exact hg0
      · exact hg1
      · exact absurd hi (by decide)
    have hge : 2 ≤ (c6Biadj.submatrix ((↑) : ({0, 1} : Set (Fin 3)) → Fin 3)
        ((↑) : ({1, 2} : Set (Fin 3)) → Fin 3)).rank := by
      have hc : Fintype.card ({0, 1} : Set (Fin 3)) = 2 := by decide
      exact hc.symm.trans_le hli.rank_matrix.ge
    omega
  have h2 : c6Biadjᵀ.blockRank ({0} : Set (Fin 3)) ({2} : Set (Fin 3)) = 1 := by
    rw [Matrix.blockRank_eq_rank]
    have hle : (c6Biadjᵀ.submatrix ((↑) : ({0} : Set (Fin 3)) → Fin 3)
        ((↑) : ({2} : Set (Fin 3)) → Fin 3)).rank ≤ 1 := by
      have hc : Fintype.card ({2} : Set (Fin 3)) = 1 := by decide
      exact (Matrix.rank_le_card_width _).trans hc.le
    have hne : c6Biadjᵀ.submatrix ((↑) : ({0} : Set (Fin 3)) → Fin 3)
        ((↑) : ({2} : Set (Fin 3)) → Fin 3) ≠ 0 := fun hz => by
      have h0 := congrFun (congrFun hz ⟨0, by decide⟩) ⟨2, by decide⟩
      simp [c6Biadj] at h0
    have hpos : 0 < (c6Biadjᵀ.submatrix ((↑) : ({0} : Set (Fin 3)) → Fin 3)
        ((↑) : ({2} : Set (Fin 3)) → Fin 3)).rank :=
      Nat.pos_of_ne_zero fun hr => hne (Matrix.rank_eq_zero_iff.mp hr)
    omega
  omega

/-- 4-vertex matching `{(0, 2), (1, 3)}` over `ZMod 2`. -/
private def match4 : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.of fun i j => if (i == 0 && j == 2) || (i == 2 && j == 0) ||
      (i == 1 && j == 3) || (i == 3 && j == 1) then 1 else 0

/-- Unsound `Φ_sq(X) = cutRank(X)²` breaks submodularity on `match4` (`1² + 1² < 2² + 0²`) and
breaks 1-step soundness (`8² - 7² = 15 > 1`). -/
example :
    match4.cutRank ({0} : Set (Fin 4)) ^ 2 + match4.cutRank ({1} : Set (Fin 4)) ^ 2 <
      match4.cutRank (({0} : Set (Fin 4)) ∪ {1}) ^ 2 +
        match4.cutRank (({0} : Set (Fin 4)) ∩ {1}) ^ 2 ∧
    8 ^ 2 - 7 ^ 2 = 15 := by
  have h0 : match4.cutRank ({0} : Set (Fin 4)) = 1 := by
    have hle : match4.cutRank ({0} : Set (Fin 4)) ≤ 1 := by
      simpa using match4.cutRank_le_ncard ({0} : Set (Fin 4))
    have hne : match4.submatrix ((↑) : ({0} : Set (Fin 4)) → Fin 4)
        ((↑) : ↥({0} : Set (Fin 4))ᶜ → Fin 4) ≠ 0 := fun hz => by
      have h := congrFun (congrFun hz ⟨0, by decide⟩) ⟨2, by decide⟩
      simp [match4] at h
    have hpos : 0 < match4.cutRank ({0} : Set (Fin 4)) := by
      rw [Matrix.cutRank_eq_rank]
      exact Nat.pos_of_ne_zero fun hr => hne (Matrix.rank_eq_zero_iff.mp hr)
    omega
  have h1 : match4.cutRank ({1} : Set (Fin 4)) = 1 := by
    have hle : match4.cutRank ({1} : Set (Fin 4)) ≤ 1 := by
      simpa using match4.cutRank_le_ncard ({1} : Set (Fin 4))
    have hne : match4.submatrix ((↑) : ({1} : Set (Fin 4)) → Fin 4)
        ((↑) : ↥({1} : Set (Fin 4))ᶜ → Fin 4) ≠ 0 := fun hz => by
      have h := congrFun (congrFun hz ⟨1, by decide⟩) ⟨3, by decide⟩
      simp [match4] at h
    have hpos : 0 < match4.cutRank ({1} : Set (Fin 4)) := by
      rw [Matrix.cutRank_eq_rank]
      exact Nat.pos_of_ne_zero fun hr => hne (Matrix.rank_eq_zero_iff.mp hr)
    omega
  have hunion : ({0} : Set (Fin 4)) ∪ {1} = ({0, 1} : Set (Fin 4)) := rfl
  have h01 : match4.cutRank ({0, 1} : Set (Fin 4)) = 2 := by
    have hle : match4.cutRank ({0, 1} : Set (Fin 4)) ≤ 2 := by
      have h := match4.two_mul_cutRank_le_card ({0, 1} : Set (Fin 4))
      simp only [Fintype.card_fin] at h
      omega
    have hli : LinearIndependent (ZMod 2)
        (match4.submatrix ((↑) : ({0, 1} : Set (Fin 4)) → Fin 4)
          ((↑) : ↥({0, 1} : Set (Fin 4))ᶜ → Fin 4)).row := by
      rw [Fintype.linearIndependent_iff]
      intro g hg ⟨i, hi⟩
      have h2 := congrFun hg ⟨2, by decide⟩
      have h3 := congrFun hg ⟨3, by decide⟩
      have huniv : (Finset.univ : Finset ({0, 1} : Set (Fin 4))) =
          {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
      have hg0 : g ⟨0, by decide⟩ = 0 := by
        rw [Finset.sum_apply, huniv] at h2
        simpa [match4] using h2
      have hg1 : g ⟨1, by decide⟩ = 0 := by
        rw [Finset.sum_apply, huniv] at h3
        simpa [match4] using h3
      fin_cases i
      · exact hg0
      · exact hg1
      · exact absurd hi (by decide)
      · exact absurd hi (by decide)
    have hge : 2 ≤ match4.cutRank ({0, 1} : Set (Fin 4)) := by
      rw [Matrix.cutRank_eq_rank]
      have hc : Fintype.card ({0, 1} : Set (Fin 4)) = 2 := by decide
      exact hc.symm.trans_le hli.rank_matrix.ge
    omega
  have hinter : ({0} : Set (Fin 4)) ∩ {1} = ∅ := by
    ext x
    fin_cases x <;> decide
  rw [hunion, h0, h1, h01, hinter, Matrix.cutRank_empty]
  decide

/-! ### 4. CHOPRS20 sharpness (`k = 1, 2, 3`), `DISJ_3` doubling, & Sylvester–Hadamard -/

/-- `k = 1` sharpness (`2 = 2`), `k = 2` boundary (`2 = 2 < 4`), `k = 3` strict chain (`2 < 3 < 8`),
`DISJ_3` breaks sum-subadditivity (`6 < 8`) over any field `K`, and Sylvester–Hadamard separates
char `≠ 2` (`ℚ`, `ZMod 3`: rank `8`, `H₃ᵀ H₃ = 8 • I`) from char `2` (`ZMod 2`: rank `1`). -/
example (K : Type*) [Field K] :
    ¬ ((mod2Matrix 1).rank < (disjPrefix (ZMod 2) 1 1).rank) ∧
    (mod2Matrix 2).rank = (ipMatrix 2).rank ∧
    (ipMatrix 2).rank < (disjPrefix (ZMod 2) 2 2).rank ∧
    (mod2Matrix 3).rank < (ipMatrix 3).rank ∧
    (ipMatrix 3).rank < (disjPrefix (ZMod 2) 3 3).rank ∧
    (disjPrefix K 3 2).rank + (nandCoord K 3 ⟨2, by decide⟩).rank <
      (disjPrefix K 3 3).rank ∧
    (mod2SignedMatrix ℚ 3).rank = 1 ∧
    (ipSignedMatrix ℚ 3).rank = 8 ∧
    (ipSignedMatrix (ZMod 3) 3).rank = 8 ∧
    (ipSignedMatrix (ZMod 2) 3).rank = 1 ∧
    (ipSignedMatrix ℚ 3)ᵀ * ipSignedMatrix ℚ 3 = (8 : ℚ) • 1 := by
  have h1 : ¬ ((mod2Matrix 1).rank < (disjPrefix (ZMod 2) 1 1).rank) := by
    rw [rank_mod2Matrix_eq_two le_rfl, rank_disjPrefix (ZMod 2) le_rfl]
    decide
  have h2eq : (mod2Matrix 2).rank = (ipMatrix 2).rank := by
    rw [rank_mod2Matrix_eq_two (by decide), rank_ipMatrix]
  have h2lt : (ipMatrix 2).rank < (disjPrefix (ZMod 2) 2 2).rank := by
    rw [rank_ipMatrix, rank_disjPrefix (ZMod 2) le_rfl]
    decide
  have h3 := rank_mod2_lt_ip_lt_disj (k := 3) le_rfl
  have hdisj := rank_disjPrefix_succ_gt_add K (k := 3) (m := 2) le_rfl (by decide)
  have hq : (ipSignedMatrix ℚ 3).rank = 8 := by
    simpa using rank_ipSignedMatrix_of_two_ne_zero ℚ (by norm_num) 3
  have hf3 : (ipSignedMatrix (ZMod 3) 3).rank = 8 := by
    simpa using rank_ipSignedMatrix_of_two_ne_zero (ZMod 3) (by decide) 3
  have hgram : (ipSignedMatrix ℚ 3)ᵀ * ipSignedMatrix ℚ 3 = (8 : ℚ) • 1 := by
    rw [ipSignedMatrix_transpose_mul_self]
    norm_num
  exact ⟨h1, h2eq, h2lt, h3.1, h3.2, hdisj, rank_mod2SignedMatrix ℚ 3, hq, hf3,
    rank_ipSignedMatrix_of_two_eq_zero (ZMod 2) (by decide) 3, hgram⟩

/-! ### 5. Khrapchenko non-submodularity control (`18/7 < 3`) -/

/-- Exact `hammingEdges` count on `BitString 3` certifying `K_full(1_{000}) + K_full(1_{011}) =
18/7 < 3 = K_full(1_{000} ∨ 1_{011})`, contrasting valid non-submodular Khrapchenko against
Razborov's submodular `O(n)` barrier. -/
example :
    let a0 : Fin 3 → Bool := ![false, false, false]
    let a1 : Fin 3 → Bool := ![false, true, true]
    let Af : Finset (Fin 3 → Bool) := {a0}
    let Ag : Finset (Fin 3 → Bool) := {a1}
    let Aor : Finset (Fin 3 → Bool) := {a0, a1}
    (#(hammingEdges Af Afᶜ) ^ 2 : ℚ) / (#Af * #Afᶜ) +
      (#(hammingEdges Ag Agᶜ) ^ 2 : ℚ) / (#Ag * #Agᶜ) <
      (#(hammingEdges Aor Aorᶜ) ^ 2 : ℚ) / (#Aor * #Aorᶜ) := by
  intro a0 a1 Af Ag Aor
  have hef : #(hammingEdges Af Afᶜ) = 3 := by decide
  have heg : #(hammingEdges Ag Agᶜ) = 3 := by decide
  have heor : #(hammingEdges Aor Aorᶜ) = 6 := by decide
  have hcf : #Af = 1 ∧ #Afᶜ = 7 := by decide
  have hcg : #Ag = 1 ∧ #Agᶜ = 7 := by decide
  have hcor : #Aor = 2 ∧ #Aorᶜ = 6 := by decide
  rw [hef, heg, heor, hcf.1, hcf.2, hcg.1, hcg.2, hcor.1, hcor.2]
  norm_num

end CslibFrontierTests.CutRankSubmodularity
