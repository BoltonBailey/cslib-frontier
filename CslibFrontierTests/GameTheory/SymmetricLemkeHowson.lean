/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.GameTheory.Bimatrix.SymmetricLemkeHowson
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Client tests for `CslibFrontier.GameTheory.Bimatrix.SymmetricLemkeHowson`

Exercises the single-polytope symmetric Lemke–Howson API on:
1. **Example 2.2 / Figure 2.1** ([Papadimitriou2007], pp. 30–31 and 35–36): the `3 × 3` symmetric
   game `A = !![0, 3, 0; 0, 0, 3; 2, 2, 2]`, verifying boundedness (despite zero entries),
   complete representation of `z* = (0, 1/6, 1/3)`, symmetric Nash equilibrium `(0, 1/3, 2/3)`,
   and nondegeneracy of `P`.
2. **Diagonal identity boundary test** (`A = I₂`): exercises the subtle boundary where `VertexAdj`
   holds between `(0, 0)` and `(1, 0)` (both completely represented), yet dropping label `0`
   immediately re-enters label `0`, so `(0, 0)` and `(1, 0)` are *not* adjacent in
   `symLHGraph G 1`, preserving degree `1` at the origin.
-/

public section

namespace CslibFrontierTests.GameTheory.SymmetricLemkeHowson

open Cslib.GameTheory Cslib.GameTheory.BimatrixGame Finset Matrix

/-! ### Example 2.2 / Figure 2.1 (`A = [[0, 3, 0], [0, 0, 3], [2, 2, 2]]`) -/

/-- The `3 × 3` symmetric game of [Papadimitriou2007], Example 2.2 (p. 30) and Figure 2.1 (p. 35).
-/
def example22Game : BimatrixGame (Fin 3) (Fin 3) :=
  ofSymmetric !![(0 : ℝ), 3, 0; 0, 0, 3; 2, 2, 2]

theorem example22Game_isSymmetric : example22Game.IsSymmetric :=
  isSymmetric_ofSymmetric _

theorem example22Game_nonneg (i j : Fin 3) : 0 ≤ example22Game.A i j := by
  fin_cases i <;> fin_cases j <;> norm_num [example22Game]

theorem example22Game_noZeroCol (j : Fin 3) : ∃ i : Fin 3, 0 < example22Game.A i j := by
  exact ⟨2, by fin_cases j <;> norm_num [example22Game]⟩

/-- The completely represented vertex `z* = (0, 1/6, 1/3)` of Figure 2.1 (p. 35). -/
noncomputable def example22Vertex : Fin 3 → ℝ := ![0, 1 / 6, 1 / 3]

theorem example22Vertex_feasible :
    example22Game.matP *ᵥ example22Vertex ≤ rhsP (Fin 3) (Fin 3) := by
  rw [example22Game_isSymmetric.matP_mulVec_le_iff]
  refine ⟨fun i => by fin_cases i <;> norm_num [example22Vertex], fun i => ?_⟩
  fin_cases i <;>
    simp [example22Game, example22Vertex, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    norm_num

theorem example22Vertex_symCompletelyLabeled :
    SymCompletelyLabeled example22Game example22Vertex := by
  intro i
  rw [symRepresented_iff_of_isSymmetric example22Game_isSymmetric]
  fin_cases i
  · exact .inl (by simp [example22Vertex])
  · exact .inr (by
      simp [example22Game, example22Vertex, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
  · exact .inr (by
      simp [example22Game, example22Vertex, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      norm_num)

theorem example22_symNash :
    example22Game.IsSymmetricNash ![0, 1 / 3, 2 / 3] := by
  have hne : example22Vertex ≠ 0 := fun h => by
    have := congrFun h 2
    norm_num [example22Vertex] at this
  have h := example22Game_isSymmetric.isSymmetricNash_of_symCompletelyLabeled
    example22Vertex_feasible hne example22Vertex_symCompletelyLabeled
  convert h using 1
  funext i
  fin_cases i <;>
    simp [example22Vertex, Fin.sum_univ_three] <;>
    norm_num

/-! ### Boundary witness: diagonal `2 × 2` identity game -/

/-- The `2 × 2` diagonal symmetric game `A = I₂`, whose polytope `P = [0, 1]²` has four
completely represented vertices `(0, 0), (1, 0), (0, 1), (1, 1)`. -/
def diag2Game : BimatrixGame (Fin 2) (Fin 2) :=
  ofSymmetric !![(1 : ℝ), 0; 0, 1]

theorem diag2Game_isSymmetric : diag2Game.IsSymmetric :=
  isSymmetric_ofSymmetric _

theorem diag2Game_isNondegenerateSystem :
    IsNondegenerateSystem diag2Game.matP (rhsP (Fin 2) (Fin 2)) := by
  rw [isNondegenerateSystem_iff]
  intro z hz
  obtain ⟨hnn, hAz⟩ := diag2Game_isSymmetric.matP_mulVec_le_iff.1 hz
  have hcard : ∀ i : Fin 2, ¬ (.inl i ∈ tightRows diag2Game.matP (rhsP (Fin 2) (Fin 2)) z ∧
      .inr i ∈ tightRows diag2Game.matP (rhsP (Fin 2) (Fin 2)) z) := by
    intro i ⟨hL, hR⟩
    rw [inl_mem_tightRows_matP] at hL
    rw [diag2Game_isSymmetric.inr_mem_tightRows_matP] at hR
    fin_cases i <;>
      simp [diag2Game, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hL hR <;>
      linarith
  have hdisj : Disjoint (tightRows diag2Game.matP (rhsP (Fin 2) (Fin 2)) z).toLeft
      (tightRows diag2Game.matP (rhsP (Fin 2) (Fin 2)) z).toRight := by
    rw [Finset.disjoint_left]
    intro i hL hR
    exact hcard i ⟨Finset.mem_toLeft.1 hL, Finset.mem_toRight.1 hR⟩
  rw [← Finset.card_toLeft_add_card_toRight, ← Finset.card_union_of_disjoint hdisj]
  exact Finset.card_le_univ _

theorem diag2Game_odd_symNash :
    Odd {x : Fin 2 → ℝ | diag2Game.IsSymmetricNash x}.ncard :=
  diag2Game_isSymmetric.odd_ncard_isSymmetricNash diag2Game_isNondegenerateSystem
    (fun i j => by fin_cases i <;> fin_cases j <;> norm_num [diag2Game])
    (fun j => ⟨j, by fin_cases j <;> norm_num [diag2Game]⟩)

/-- Boundary test: `(0, 0)` and `(1, 0)` are adjacent vertices of `P = [0, 1]²`, yet are *not*
adjacent in `symLHGraph diag2Game 1` because their shared tight row `{.inl 1}` omits strategy `0`.
-/
theorem diag2Game_origin_not_adj_e0 :
    let v0 : SymLHNode diag2Game 1 := symLHOrigin diag2Game 1
    let e0 : Fin 2 → ℝ := ![1, 0]
    ∃ hv : IsVertex diag2Game.matP (rhsP (Fin 2) (Fin 2)) e0,
      let v1 : SymLHNode diag2Game 1 := ⟨e0, hv, fun i _ => by
        rw [symRepresented_iff_of_isSymmetric diag2Game_isSymmetric]
        fin_cases i
        · exact .inr (by simp [diag2Game, e0, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
        · exact .inl (by simp [e0])⟩
      VertexAdj diag2Game.matP (rhsP (Fin 2) (Fin 2)) v0.z v1.z ∧
        ¬ (symLHGraph diag2Game 1).Adj v0 v1 := by
  have hrec : ∀ v, diag2Game.matP *ᵥ v ≤ 0 → v = 0 := fun _ hv =>
    diag2Game_isSymmetric.eq_zero_of_matP_mulVec_nonpos
      (fun i j => by fin_cases i <;> fin_cases j <;> norm_num [diag2Game])
      (fun j => ⟨j, by fin_cases j <;> norm_num [diag2Game]⟩) hv
  let e0 : Fin 2 → ℝ := ![1, 0]
  have hfeas : diag2Game.matP *ᵥ e0 ≤ rhsP (Fin 2) (Fin 2) := by
    rw [diag2Game_isSymmetric.matP_mulVec_le_iff]
    refine ⟨fun i => by fin_cases i <;> norm_num [e0], fun i => ?_⟩
    fin_cases i <;> simp [diag2Game, e0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hcl : SymCompletelyLabeled diag2Game e0 := fun i => by
    rw [symRepresented_iff_of_isSymmetric diag2Game_isSymmetric]
    fin_cases i
    · exact .inr (by simp [diag2Game, e0, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    · exact .inl (by simp [e0])
  have hv : IsVertex diag2Game.matP (rhsP (Fin 2) (Fin 2)) e0 :=
    isVertex_of_symCompletelyLabeled diag2Game_isNondegenerateSystem hrec hfeas hcl
  refine ⟨hv, ?_, ?_⟩
  · simp only [symLHOrigin_z]
    refine vertexAdj_iff.2 ⟨diag2Game.isVertex_matP_zero, hv, ?_, ?_⟩
    · intro h0
      have := congrFun h0 0
      norm_num [e0] at this
    · have hmem : .inl (1 : Fin 2) ∈
          tightRows diag2Game.matP (rhsP (Fin 2) (Fin 2)) 0 ∩
          tightRows diag2Game.matP (rhsP (Fin 2) (Fin 2)) e0 := by
        rw [Finset.mem_inter, inl_mem_tightRows_matP, inl_mem_tightRows_matP]
        exact ⟨rfl, rfl⟩
      have hpos : 0 < #(tightRows diag2Game.matP (rhsP (Fin 2) (Fin 2)) 0 ∩
          tightRows diag2Game.matP (rhsP (Fin 2) (Fin 2)) e0) :=
        Finset.card_pos.2 ⟨_, hmem⟩
      simpa only [Fintype.card_fin] using Nat.succ_le_of_lt (Nat.succ_lt_succ hpos)
  · intro hadj
    have h0 := (symLHGraph_adj.1 hadj).2 0 (by decide)
    rcases h0 with hL | hR
    · have h1 := inl_mem_tightRows_matP.1 (Finset.mem_inter.1 hL).2
      norm_num [e0] at h1
    · have h1 := diag2Game_isSymmetric.inr_mem_tightRows_matP.1 (Finset.mem_inter.1 hR).1
      rw [symLHOrigin_z] at h1
      simp [diag2Game, Matrix.mulVec, dotProduct] at h1

end CslibFrontierTests.GameTheory.SymmetricLemkeHowson
