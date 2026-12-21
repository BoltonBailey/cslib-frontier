/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Init
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation.Cut
import CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation.FacetExtension
import CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation.TSP
import CslibFrontier.Foundations.Combinatorics.Convexity.OrderedFieldTverbergAndZonotopeEhrhart
import Mathlib.Tactic.IntervalCases

/-!
# Extended formulation and extension complexity lower-bound tests

Consolidated tests for extended formulations, nonnegative rank, facet-count polytope extensions,
and correlation/cut/stable-set/TSP extension complexity lower bounds.
-/

set_option linter.privateModule false

/-! ## Tests for extended formulations and Yannakakis's factorization theorem -/
namespace Cslib.LinearAlgebra.ExtendedFormulationTests

open Matrix Cslib.Communication Cslib.Communication.Nondeterministic
open Cslib.ForMathlib (convexHull_range_subset_setOf_mulVec_le extensionComplexity
  extensionComplexity_eq_nonnegRank_slackMatrix extensionComplexity_setOf_mulVec_le_le)
open Cslib.ForMathlib.IsExtendedFormulation (extensionComplexity_le)
open Cslib.ForMathlib.Matrix (slackMatrix slackMatrix_nonneg)

/-! ### The triangle -/

/-- The inequalities `-x₀ ≤ 0`, `-x₁ ≤ 0`, `x₀ + x₁ ≤ 1` of the triangle. -/
abbrev triA : Matrix (Fin 3) (Fin 2) ℚ := !![-1, 0; 0, -1; 1, 1]

/-- The right-hand side of the triangle's inequalities. -/
abbrev trib : Fin 3 → ℚ := ![0, 0, 1]

/-- The vertices `0`, `e₀`, `e₁` of the triangle. -/
abbrev triV : Fin 3 → Fin 2 → ℚ := ![![0, 0], ![1, 0], ![0, 1]]

/-- The triangle. -/
abbrev triangle : Set (Fin 2 → ℚ) := {x | triA *ᵥ x ≤ trib}

theorem triangle_eq_convexHull : triangle = convexHull ℚ (Set.range triV) := by
  refine subset_antisymm (fun x hx => ?_) (convexHull_range_subset_setOf_mulVec_le fun j i => ?_)
  · have h0 : -x 0 ≤ 0 := by simpa [mulVec, dotProduct, Fin.sum_univ_two] using hx 0
    have h1 : -x 1 ≤ 0 := by simpa [mulVec, dotProduct, Fin.sum_univ_two] using hx 1
    have h2 : x 0 + x 1 ≤ 1 := by simpa [mulVec, dotProduct, Fin.sum_univ_two] using hx 2
    have hx' : x = ∑ j, ![1 - x 0 - x 1, x 0, x 1] j • triV j := by
      funext i
      fin_cases i <;> simp [Fin.sum_univ_three]
    rw [hx']
    refine Convex.sum_mem (convex_convexHull ℚ _) (fun j _ => ?_) ?_ fun j _ =>
      subset_convexHull ℚ _ ⟨j, rfl⟩
    · fin_cases j
      · change 0 ≤ 1 - x 0 - x 1
        linarith
      · change 0 ≤ x 0
        linarith
      · change 0 ≤ x 1
        linarith
    · simp only [Fin.sum_univ_three, cons_val_zero, cons_val_one, cons_val_two, Nat.succ_eq_add_one,
        Nat.reduceAdd, tail_cons, head_cons]
      ring
  · fin_cases j <;> fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

theorem triangle_nontrivial : triangle.Nontrivial := by
  rw [triangle_eq_convexHull]
  exact ⟨triV 0, subset_convexHull ℚ _ ⟨0, rfl⟩, triV 1, subset_convexHull ℚ _ ⟨1, rfl⟩,
    fun h => by simpa using congrFun h 0⟩

/-- The slack matrix of the triangle is a permutation matrix. -/
theorem slackMatrix_triangle : slackMatrix triA trib triV = !![0, 1, 0; 0, 0, 1; 1, 0, 0] :=
  Matrix.ext fun i j => by
    fin_cases i <;> fin_cases j <;> simp [dotProduct, Fin.sum_univ_two]

/-- **The triangle has extension complexity `3`**: three inequalities suffice, and the three
`1`-entries of its slack matrix form a fooling set. -/
theorem extensionComplexity_triangle : extensionComplexity triangle = 3 := by
  refine le_antisymm (by simpa only [Fintype.card_fin, Nat.cast_ofNat] using
    extensionComplexity_setOf_mulVec_le_le triA trib) ?_
  have hS : IsFoolingSet (fun i j => decide (slackMatrix triA trib triV i j ≠ 0)) true
      {(0, 1), (1, 2), (2, 0)} := by
    rw [slackMatrix_triangle]
    refine ⟨?_, ?_⟩ <;> decide
  have h := card_le_extensionComplexity_of_isFoolingSet rfl triangle_eq_convexHull
    triangle_nontrivial hS
  rwa [show ({(0, 1), (1, 2), (2, 0)} : Finset (Fin 3 × Fin 3)).card = 3 by decide,
    Nat.cast_ofNat] at h

/-- Yannakakis's theorem for the triangle: the slack matrix has nonnegative rank `3`. -/
example : (slackMatrix triA trib triV).nonnegRank = 3 := by
  rw [← extensionComplexity_eq_nonnegRank_slackMatrix rfl triangle_eq_convexHull
    triangle_nontrivial, extensionComplexity_triangle]

/-! ### The square -/

/-- The inequalities `-x₀ ≤ 0`, `x₀ ≤ 1`, `-x₁ ≤ 0`, `x₁ ≤ 1` of the unit square. -/
abbrev sqA : Matrix (Fin 4) (Fin 2) ℚ := !![-1, 0; 1, 0; 0, -1; 0, 1]

/-- The right-hand side of the square's inequalities. -/
abbrev sqb : Fin 4 → ℚ := ![0, 1, 0, 1]

/-- The vertices `0`, `e₀`, `e₁`, `e₀ + e₁` of the square. -/
abbrev sqV : Fin 4 → Fin 2 → ℚ := ![![0, 0], ![1, 0], ![0, 1], ![1, 1]]

/-- The unit square. -/
abbrev square : Set (Fin 2 → ℚ) := {x | sqA *ᵥ x ≤ sqb}

theorem square_eq_convexHull : square = convexHull ℚ (Set.range sqV) := by
  refine subset_antisymm (fun x hx => ?_) (convexHull_range_subset_setOf_mulVec_le fun j i => ?_)
  · have h0 : -x 0 ≤ 0 := by simpa [mulVec, dotProduct, Fin.sum_univ_two] using hx 0
    have h1 : x 0 ≤ 1 := by simpa [mulVec, dotProduct, Fin.sum_univ_two] using hx 1
    have h2 : -x 1 ≤ 0 := by simpa [mulVec, dotProduct, Fin.sum_univ_two] using hx 2
    have h3 : x 1 ≤ 1 := by simpa [mulVec, dotProduct, Fin.sum_univ_two] using hx 3
    have hx' : x = ∑ j, ![(1 - x 0) * (1 - x 1), x 0 * (1 - x 1), (1 - x 0) * x 1, x 0 * x 1] j •
        sqV j := by
      funext i
      fin_cases i <;> simp [Fin.sum_univ_four] <;> ring
    rw [hx']
    refine Convex.sum_mem (convex_convexHull ℚ _) (fun j _ => ?_) ?_ fun j _ =>
      subset_convexHull ℚ _ ⟨j, rfl⟩
    · fin_cases j
      · exact mul_nonneg (by change 0 ≤ 1 - x 0; linarith) (by change 0 ≤ 1 - x 1; linarith)
      · exact mul_nonneg (by change 0 ≤ x 0; linarith) (by change 0 ≤ 1 - x 1; linarith)
      · exact mul_nonneg (by change 0 ≤ 1 - x 0; linarith) (by change 0 ≤ x 1; linarith)
      · exact mul_nonneg (by change 0 ≤ x 0; linarith) (by change 0 ≤ x 1; linarith)
    · simp only [Fin.sum_univ_four, cons_val_zero, cons_val_one, cons_val_two, cons_val_three,
        Nat.succ_eq_add_one, Nat.reduceAdd, tail_cons, head_cons]
      ring
  · fin_cases j <;> fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

theorem square_nontrivial : square.Nontrivial := by
  rw [square_eq_convexHull]
  exact ⟨sqV 0, subset_convexHull ℚ _ ⟨0, rfl⟩, sqV 1, subset_convexHull ℚ _ ⟨1, rfl⟩,
    fun h => by simpa using congrFun h 0⟩

/-- The slack matrix of the square. -/
theorem slackMatrix_square :
    slackMatrix sqA sqb sqV = !![0, 1, 0, 1; 1, 0, 1, 0; 0, 0, 1, 1; 1, 1, 0, 0] :=
  Matrix.ext fun i j => by
    fin_cases i <;> fin_cases j <;> simp [dotProduct, Fin.sum_univ_two]

/-- The slack matrix of the square has rank at most `3`: its last row is the sum of the first two
minus the third. -/
theorem rank_slackMatrix_square_le : (slackMatrix sqA sqb sqV).rank ≤ 3 := by
  have h : slackMatrix sqA sqb sqV =
      !![(1 : ℚ), 0, 0; 0, 1, 0; 0, 0, 1; 1, 1, -1] *
        !![(0 : ℚ), 1, 0, 1; 1, 0, 1, 0; 0, 0, 1, 1] := by
    rw [slackMatrix_square]
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  rw [h]
  exact (rank_mul_le_right _ _).trans (rank_le_card_height _ |>.trans_eq (Fintype.card_fin 3))

/-- The slack matrix of the square has rank at least `3`: rows `0, 1, 2` and columns `0, 1, 2` form
an invertible submatrix, so `1 = P * S * C` for suitable `P` and `C`. -/
theorem three_le_rank_slackMatrix_square : 3 ≤ (slackMatrix sqA sqb sqV).rank := by
  have h : (1 : Matrix (Fin 3) (Fin 3) ℚ) =
      !![(1 : ℚ), 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0] * slackMatrix sqA sqb sqV *
        !![(0 : ℚ), 1, -1; 1, 0, 0; 0, 0, 1; 0, 0, 0] := by
    rw [slackMatrix_square]
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  calc 3 = (1 : Matrix (Fin 3) (Fin 3) ℚ).rank := by rw [rank_one, Fintype.card_fin]
    _ ≤ _ := by rw [h]; exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

/-- The slack matrix of the square has rank exactly `3`. -/
theorem rank_slackMatrix_square : (slackMatrix sqA sqb sqV).rank = 3 :=
  le_antisymm rank_slackMatrix_square_le three_le_rank_slackMatrix_square

/-- **The square has extension complexity `4`**: four inequalities suffice, and the slack matrix
has a fooling set of four `1`-entries. So the slack matrix has nonnegative rank `4` but rank `3`.
-/
theorem extensionComplexity_square : extensionComplexity square = 4 := by
  refine le_antisymm (by simpa only [Fintype.card_fin, Nat.cast_ofNat] using
    extensionComplexity_setOf_mulVec_le_le sqA sqb) ?_
  have hS : IsFoolingSet (fun i j => decide (slackMatrix sqA sqb sqV i j ≠ 0)) true
      {(0, 3), (1, 0), (2, 2), (3, 1)} := by
    rw [slackMatrix_square]
    refine ⟨?_, ?_⟩ <;> decide
  have h := card_le_extensionComplexity_of_isFoolingSet rfl square_eq_convexHull square_nontrivial
    hS
  rwa [show ({(0, 3), (1, 0), (2, 2), (3, 1)} : Finset (Fin 4 × Fin 4)).card = 4 by decide,
    Nat.cast_ofNat] at h

/-- Nonnegative rank exceeds rank for the slack matrix of the square. -/
example : ((slackMatrix sqA sqb sqV).rank : ℕ∞) < (slackMatrix sqA sqb sqV).nonnegRank := by
  rw [← extensionComplexity_eq_nonnegRank_slackMatrix rfl square_eq_convexHull square_nontrivial,
    extensionComplexity_square]
  rw [rank_slackMatrix_square]
  norm_num

/-! ### The hexagon: fewer inequalities than facets -/

/-- The six facet inequalities `x₀ + x₁ ≤ 2`, `x₁ ≤ 1`, `-x₀ + x₁ ≤ 2`, `-x₀ - x₁ ≤ 2`, `-x₁ ≤ 1`,
`x₀ - x₁ ≤ 2` of the hexagon with vertices `(2, 0)`, `(1, 1)`, `(-1, 1)`, `(-2, 0)`, `(-1, -1)`,
`(1, -1)`, an affine image of the regular hexagon. -/
abbrev hexA : Matrix (Fin 6) (Fin 2) ℚ := !![1, 1; 0, 1; -1, 1; -1, -1; 0, -1; 1, -1]

/-- The right-hand side of the hexagon's inequalities. -/
abbrev hexb : Fin 6 → ℚ := ![2, 1, 2, 2, 1, 2]

/-- The vertices of the hexagon, in cyclic order. -/
abbrev hexV : Fin 6 → Fin 2 → ℚ := ![![2, 0], ![1, 1], ![-1, 1], ![-2, 0], ![-1, -1], ![1, -1]]

/-- The hexagon `|x₁| + max (-x₀ - 1) 0 (x₀ - 1) ≤ 1`. -/
abbrev hexagon : Set (Fin 2 → ℚ) := {x | hexA *ᵥ x ≤ hexb}

/-- The slack matrix of the hexagon. -/
theorem slackMatrix_hexagon :
    slackMatrix hexA hexb hexV =
      !![0, 0, 2, 4, 4, 2; 1, 0, 0, 1, 2, 2; 4, 2, 0, 0, 2, 4;
        4, 4, 2, 0, 0, 2; 1, 2, 2, 1, 0, 0; 0, 2, 4, 4, 2, 0] :=
  Matrix.ext fun i j => by
    fin_cases i <;> fin_cases j <;> norm_num [dotProduct, Fin.sum_univ_two]

/-- **A nonnegative factorization of inner dimension `5`** of the hexagon's slack matrix, which has
six rows: each facet slack is the sum of two of the five slacks of the extended formulation
`hexEF`, evaluated at lifts of the vertices. -/
theorem slackMatrix_hexagon_eq_mul :
    slackMatrix hexA hexb hexV =
      !![(1 : ℚ), 0, 0, 0, 1; 1, 0, 0, 1, 0; 1, 0, 1, 0, 0;
        0, 1, 1, 0, 0; 0, 1, 0, 1, 0; 0, 1, 0, 0, 1] *
      !![(0 : ℚ), 0, 0, 0, 2, 2; 0, 2, 2, 0, 0, 0; 4, 2, 0, 0, 0, 2;
        1, 0, 0, 1, 0, 0; 0, 0, 2, 4, 2, 0] := by
  rw [slackMatrix_hexagon]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_five]

/-- So the slack matrix of the hexagon has nonnegative rank at most `5`, below its six rows. -/
theorem nonnegRank_slackMatrix_hexagon_le : (slackMatrix hexA hexb hexV).nonnegRank ≤ 5 := by
  have h := HasNonnegFactorization.nonnegRank_le (M := slackMatrix hexA hexb hexV)
    ⟨_, _, fun i k => by fin_cases i <;> fin_cases k <;> norm_num,
      fun k j => by fin_cases k <;> fin_cases j <;> norm_num, slackMatrix_hexagon_eq_mul.symm⟩
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using h

/-- The inequalities `x₁ + z ≤ 1`, `-x₁ + z ≤ 1`, `-x₀ - z ≤ 1`, `-z ≤ 0`, `x₀ - z ≤ 1` in the
variables `x` and one extra variable `z`: the hexagon is `|x₁| + z ≤ 1` with
`z ≥ max (-x₀ - 1) 0 (x₀ - 1)`. -/
abbrev hexE : Matrix (Fin 5) (Fin 2) ℚ := !![0, 1; 0, -1; -1, 0; 0, 0; 1, 0]

/-- The coefficients of the extra variable `z` in `hexE`. -/
abbrev hexF : Matrix (Fin 5) (Fin 1) ℚ := !![1; 1; -1; -1; -1]

/-- The right-hand side of the extended formulation of the hexagon. -/
abbrev hexg : Fin 5 → ℚ := ![1, 1, 1, 0, 1]

/-- **The hexagon has an extended formulation with five inequalities** and one extra variable,
although it has six facets. -/
theorem isExtendedFormulation_hexagon :
    IsExtendedFormulation hexagon hexE hexF hexg (0 : Matrix (Fin 0) (Fin 2) ℚ)
      (0 : Matrix (Fin 0) (Fin 1) ℚ) 0 := by
  intro x
  constructor
  · intro hx
    have h0 : x 0 + x 1 ≤ 2 := by simpa [mulVec, dotProduct, Fin.sum_univ_two] using hx 0
    have h1 : x 1 ≤ 1 := by simpa [mulVec, dotProduct, Fin.sum_univ_two] using hx 1
    have h2 : -x 0 + x 1 ≤ 2 := by simpa [mulVec, dotProduct, Fin.sum_univ_two] using hx 2
    have h3 : -x 0 - x 1 ≤ 2 := by simpa [mulVec, dotProduct, Fin.sum_univ_two] using hx 3
    have h4 : -x 1 ≤ 1 := by simpa [mulVec, dotProduct, Fin.sum_univ_two] using hx 4
    have h5 : x 0 - x 1 ≤ 2 := by simpa [mulVec, dotProduct, Fin.sum_univ_two] using hx 5
    have ha : -x 0 - 1 ≤ max (-x 0 - 1) (max 0 (x 0 - 1)) := le_max_left _ _
    have hb : 0 ≤ max (-x 0 - 1) (max 0 (x 0 - 1)) := le_max_of_le_right (le_max_left _ _)
    have hc : x 0 - 1 ≤ max (-x 0 - 1) (max 0 (x 0 - 1)) :=
      le_max_of_le_right (le_max_right _ _)
    have hd : x 1 + max (-x 0 - 1) (max 0 (x 0 - 1)) ≤ 1 := by
      rcases le_total (-x 0 - 1) (max 0 (x 0 - 1)) with h | h
      · rw [max_eq_right h]
        rcases le_total 0 (x 0 - 1) with h' | h'
        · rw [max_eq_right h']
          linarith
        · rw [max_eq_left h']
          linarith
      · rw [max_eq_left h]
        linarith
    have he : -x 1 + max (-x 0 - 1) (max 0 (x 0 - 1)) ≤ 1 := by
      rcases le_total (-x 0 - 1) (max 0 (x 0 - 1)) with h | h
      · rw [max_eq_right h]
        rcases le_total 0 (x 0 - 1) with h' | h'
        · rw [max_eq_right h']
          linarith
        · rw [max_eq_left h']
          linarith
      · rw [max_eq_left h]
        linarith
    generalize max (-x 0 - 1) (max 0 (x 0 - 1)) = z at ha hb hc hd he
    refine ⟨fun _ => z, fun i => ?_, Subsingleton.elim _ _⟩
    fin_cases i <;> simp [dotProduct, Fin.sum_univ_two] <;> linarith
  · rintro ⟨y, hy, -⟩
    have r0 : x 1 + y 0 ≤ 1 := by simpa [mulVec, dotProduct, Fin.sum_univ_two] using hy 0
    have r1 : -x 1 + y 0 ≤ 1 := by simpa [mulVec, dotProduct, Fin.sum_univ_two] using hy 1
    have r2 : -x 0 - y 0 ≤ 1 := by simpa [mulVec, dotProduct, Fin.sum_univ_two] using hy 2
    have r3 : -y 0 ≤ 0 := by simpa [mulVec, dotProduct, Fin.sum_univ_two] using hy 3
    have r4 : x 0 - y 0 ≤ 1 := by simpa [mulVec, dotProduct, Fin.sum_univ_two] using hy 4
    intro i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> linarith

/-- So the hexagon has extension complexity at most `5`, one less than its number of facets. -/
theorem extensionComplexity_hexagon_le : extensionComplexity hexagon ≤ 5 := by
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using
    extensionComplexity_le isExtendedFormulation_hexagon

/-! ### The point: why `P.Nontrivial` is needed -/

/-- The inequalities `x ≤ 0`, `-x ≤ 0` and the redundant `x ≤ 1`. -/
abbrev ptA : Matrix (Fin 3) (Fin 1) ℚ := !![1; -1; 1]

/-- The right-hand side of the point's inequalities. -/
abbrev ptb : Fin 3 → ℚ := ![0, 0, 1]

/-- The single point `0`. -/
abbrev ptV : Fin 1 → Fin 1 → ℚ := ![0]

theorem setOf_ptA_eq_convexHull : {x | ptA *ᵥ x ≤ ptb} = convexHull ℚ (Set.range ptV) := by
  rw [show Set.range ptV = {0} from Set.range_unique.trans (by rfl), convexHull_singleton]
  refine Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · have h0 : x 0 ≤ 0 := by simpa [mulVec, dotProduct] using hx 0
    have h1 : -x 0 ≤ 0 := by simpa [mulVec, dotProduct] using hx 1
    exact funext fun i => by rw [Subsingleton.elim i 0]; exact le_antisymm h0 (neg_nonpos.1 h1)
  · rw [Set.mem_singleton_iff.1 hx]
    intro i
    fin_cases i <;> simp

/-- The point has extension complexity `0`: the equation `x = 0` is an extended formulation with no
inequalities. -/
theorem extensionComplexity_pt : extensionComplexity {x | ptA *ᵥ x ≤ ptb} = 0 := by
  refine nonpos_iff_eq_zero.1 ?_
  have h : IsExtendedFormulation {x | ptA *ᵥ x ≤ ptb} (0 : Matrix (Fin 0) (Fin 1) ℚ)
      (0 : Matrix (Fin 0) (Fin 0) ℚ) 0 (1 : Matrix (Fin 1) (Fin 1) ℚ)
      (0 : Matrix (Fin 1) (Fin 0) ℚ) 0 := by
    intro x
    rw [setOf_ptA_eq_convexHull, show Set.range ptV = {0} from Set.range_unique.trans (by rfl),
      convexHull_singleton, Set.mem_singleton_iff]
    exact ⟨fun hx => ⟨0, fun i => i.elim0, by simp [hx]⟩, fun ⟨_, _, hy⟩ => by simpa using hy⟩
  simpa using extensionComplexity_le h

/-- But its slack matrix `(0, 0, 1)ᵀ` has nonnegative rank `1`, so Yannakakis's theorem fails
without `P.Nontrivial`. -/
theorem nonnegRank_slackMatrix_pt : (slackMatrix ptA ptb ptV).nonnegRank = 1 := by
  refine le_antisymm ?_ ?_
  · simpa using nonnegRank_le_card_width (M := slackMatrix ptA ptb ptV)
      (slackMatrix_nonneg fun j => (setOf_ptA_eq_convexHull ▸ subset_convexHull ℚ _ ⟨j, rfl⟩ :
        ptV j ∈ {x | ptA *ᵥ x ≤ ptb}))
  · refine Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 fun h => ?_)
    have := congrFun (congrFun (nonnegRank_eq_zero_iff.1 h) 2) 0
    norm_num [dotProduct] at this

/-- The extension complexity of the point is strictly below the nonnegative rank of this slack
matrix. -/
example : extensionComplexity {x | ptA *ᵥ x ≤ ptb} < (slackMatrix ptA ptb ptV).nonnegRank := by
  rw [extensionComplexity_pt, nonnegRank_slackMatrix_pt]
  exact zero_lt_one

end Cslib.LinearAlgebra.ExtendedFormulationTests

/-! ## Tests for exponential extension-complexity lower bounds -/
namespace Cslib.Foundations.Analysis.Convex.ExtensionComplexityLowerBoundsTests

open Cslib.Communication Cslib.Communication.Nondeterministic
open Cslib.ForMathlib (CorrDigraphV card_corrDigraphV_le corrDigraphAdj
  exists_dirTour_of_assignment extensionComplexity three_le_card_corrDigraphV
  two_le_card_corrDigraphV two_le_chainLen)

/-! ### Unique disjointness -/

example : (disjointPairs (Finset.univ : Finset (Fin 1))).card = 3 := by
  rw [card_disjointPairs, Finset.card_univ, Fintype.card_fin]
  norm_num

example : IsValidDisjointSet (Finset.univ : Finset (Fin 1)) {(∅, ∅), ({0}, ∅)} := by
  refine ⟨fun p hp => ?_, fun p hp q hq => ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> exact mem_disjointPairs.2 (by decide)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> decide

/-- A crossing pair with intersection cardinality `1` violates Kaibel–Weltge validity. -/
example : ¬ IsValidDisjointSet (Finset.univ : Finset (Fin 1)) {(∅, {0}), ({0}, ∅)} := by
  intro h
  exact h.2 ({0}, ∅) (by decide) (∅, {0}) (by decide) (by decide)

theorem udisj_fin2_cover_ge_three {r : ℕ}
    (hr : coverNumber true (uniqueDisjointnessRel (Fin 2)) Set.univ Set.univ ≤ r) :
    3 ≤ r := by
  have hq : (3 / 2 : ℚ) ^ Fintype.card (Fin 2) ≤ (r : ℚ) :=
    three_div_two_pow_le_of_coverNumber_uniqueDisjointnessRel_le hr
  rw [Fintype.card_fin] at hq
  exact_mod_cast lt_of_lt_of_le (by norm_num : (2 : ℚ) < (3 / 2) ^ 2) hq

example : (3 : ℕ∞) ≤ ecomplexity true (uniqueDisjointnessRel (Fin 4)) Set.univ Set.univ := by
  have h := clog_ceil_div_le_ecomplexity_uniqueDisjointnessRel (α := Fin 4)
  have hc : Nat.clog 2 ((3 ^ Fintype.card (Fin 4) + 2 ^ Fintype.card (Fin 4) - 1) /
      2 ^ Fintype.card (Fin 4)) = 3 := by decide
  simpa only [hc, Nat.cast_ofNat] using h

/-! ### Correlation polytope -/

example :
    corrValidVec ℚ ({0, 1} : Finset (Fin 2)) ⬝ᵥ corrVertex ℚ ({0, 1} : Finset (Fin 2)) = 0 := by
  rw [corrValidVec_dotProduct_corrVertex]
  have hc : (({0, 1} : Finset (Fin 2)) ∩ {0, 1}).card = 2 := by decide
  rw [hc]
  norm_num

/-- Vertices intersecting `a` in a single element saturate `corrValidVec ℚ a ⬝ᵥ x ≤ 1`. -/
example :
    corrValidVec ℚ ({0, 1} : Finset (Fin 2)) ⬝ᵥ corrVertex ℚ ({0} : Finset (Fin 2)) = 1 := by
  rw [corrValidVec_dotProduct_corrVertex]
  have hc : (({0, 1} : Finset (Fin 2)) ∩ {0}).card = 1 := by decide
  rw [hc]
  norm_num

example : (corrPolytope ℚ (Fin 2)).Nontrivial :=
  corrPolytope_nontrivial ℚ

theorem two_not_mem_corrPolytope :
    (2 : ℚ) • corrVertex ℚ ({0} : Finset (Fin 2)) ∉ corrPolytope ℚ (Fin 2) := by
  intro hx
  have hsub : corrPolytope ℚ (Fin 2) ⊆
      {y : Fin 2 × Fin 2 → ℚ | corrValidVec ℚ ({0} : Finset (Fin 2)) ⬝ᵥ y ≤ 1} := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨b, rfl⟩
      simp only [Set.mem_ofPred_eq, corrValidVec_dotProduct_corrVertex]
      have hk : (({0} : Finset (Fin 2)) ∩ b).card ≤ 1 :=
        (Finset.card_le_card Finset.inter_subset_left).trans_eq (Finset.card_singleton 0)
      interval_cases (({0} : Finset (Fin 2)) ∩ b).card <;> norm_num
    · intro y hy z hz a b ha hb _
      simp only [Set.mem_ofPred_eq, smul_eq_mul, dotProduct_add, dotProduct_smul] at hy hz ⊢
      nlinarith
  have hle : corrValidVec ℚ ({0} : Finset (Fin 2)) ⬝ᵥ
      ((2 : ℚ) • corrVertex ℚ ({0} : Finset (Fin 2))) ≤ 1 := hsub hx
  have hc : (({0} : Finset (Fin 2)) ∩ ({0} : Finset (Fin 2))).card = 1 := by decide
  have heval : corrValidVec ℚ ({0} : Finset (Fin 2)) ⬝ᵥ
      ((2 : ℚ) • corrVertex ℚ ({0} : Finset (Fin 2))) = 2 := by
    simp only [dotProduct_smul, smul_eq_mul, corrValidVec_dotProduct_corrVertex, hc, Nat.cast_one]
    norm_num
  linarith

theorem corr_fin3_ef_ge_four {r : ℕ}
    (hr : HasExtendedFormulation (corrPolytope ℚ (Fin 3)) r) : 4 ≤ r := by
  have hq : (3 / 2 : ℚ) ^ Fintype.card (Fin 3) ≤ r := hr.three_div_two_pow_le_of_corrPolytope
  rw [Fintype.card_fin] at hq
  exact_mod_cast lt_of_lt_of_le (by norm_num : (3 : ℚ) < (3 / 2) ^ 3) hq

/-! ### Cut polytope -/

example : extensionComplexity (cutPolytope ℚ (Option (Fin 3))) =
    extensionComplexity (corrPolytope ℚ (Fin 3)) :=
  extensionComplexity_cutPolytope_option_eq (Fin 3)

/-- `cutPolytope ℚ (Fin 1)` lies in a zero-dimensional space, so it is not nontrivial. -/
example : ¬ (cutPolytope ℚ (Fin 1)).Nontrivial := by
  rintro ⟨x, _, y, _, hne⟩
  apply hne
  ext ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at hs
      exact False.elim (hs (Subsingleton.elim u v))

theorem cut_fin4_ef_ge_four {r : ℕ}
    (hr : HasExtendedFormulation (cutPolytope ℚ (Fin 4)) r) : 4 ≤ r := by
  have hq : (3 / 2 : ℚ) ^ (Fintype.card (Fin 4) - 1) ≤ r :=
    hr.three_div_two_pow_le_of_cutPolytope (by decide)
  rw [Fintype.card_fin] at hq
  exact_mod_cast lt_of_lt_of_le (by norm_num : (3 : ℚ) < (3 / 2) ^ (4 - 1)) hq

/-! ### Stable set polytope -/

example : Fintype.card (CorrGadgetV 1) = 2 := by
  rw [card_corrGadgetV]
  norm_num

example : (3 : ℕ∞) ≤ extensionComplexity (stabPolytope ℚ (corrGadgetGraph 2)) := by
  have h1 : (3 : ℕ∞) ≤ extensionComplexity (corrPolytope ℚ (Fin 2)) := by
    have := ceil_three_div_two_pow_le_extensionComplexity_corrPolytope (K := ℚ) (α := Fin 2)
    rw [Fintype.card_fin] at this
    simpa only [Nat.reducePow, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.cast_ofNat]
      using this
  exact h1.trans (extensionComplexity_corrPolytope_le_corrGadgetGraph 2)

private theorem sqrt_eq_of_sq_le {n s : ℕ} (h1 : s * s ≤ n) (h2 : n < (s + 1) ^ 2) :
    Nat.sqrt n = s :=
  le_antisymm (Nat.lt_succ_iff.1 (Nat.sqrt_lt'.2 h2)) (Nat.le_sqrt.2 h1)

theorem stab_fin8_ef_ge_three {r : ℕ}
    (hr : HasExtendedFormulation (stabPolytope ℚ (stabHardGraph 8)) r) : 3 ≤ r := by
  have hq : (3 / 2 : ℚ) ^ Nat.sqrt (8 / 2) ≤ r :=
    hr.three_div_two_pow_le_of_stabPolytope (by decide)
  rw [sqrt_eq_of_sq_le (n := 8 / 2) (s := 2) (by decide) (by decide)] at hq
  exact_mod_cast lt_of_lt_of_le (by norm_num : (2 : ℚ) < (3 / 2) ^ 2) hq

theorem stab_fin18_ef_ge_four {r : ℕ}
    (hr : HasExtendedFormulation (stabPolytope ℚ (stabHardGraph 18)) r) : 4 ≤ r := by
  have hq : (3 / 2 : ℚ) ^ Nat.sqrt (18 / 2) ≤ r :=
    hr.three_div_two_pow_le_of_stabPolytope (by decide)
  rw [sqrt_eq_of_sq_le (n := 18 / 2) (s := 3) (by decide) (by decide)] at hq
  exact_mod_cast lt_of_lt_of_le (by norm_num : (3 : ℚ) < (3 / 2) ^ 3) hq

/-! ### Tour splits and correlation digraphs -/

private def fin3IdEquiv : Fin (Fintype.card (Fin 3)) ≃ Fin 3 :=
  finCongr (Fintype.card_fin 3)

example : IsTourEdgeSet (tourEdgeSet fin3IdEquiv (by decide)) ∧
    ⟨s((0 : Fin 3), (1 : Fin 3)), by decide⟩ ∈ tourEdgeSet fin3IdEquiv (by decide) := by
  refine ⟨⟨by decide, fin3IdEquiv, rfl⟩, ?_⟩
  rw [tourEdgeSet, Finset.mem_image]
  exact ⟨⟨0, by rw [Fintype.card_fin]; omega⟩, Finset.mem_univ _, rfl⟩

private def path3Graph : SimpleGraph (Fin 3) where
  Adj i j := i ≠ j ∧ ¬ (i = 0 ∧ j = 2) ∧ ¬ (i = 2 ∧ j = 0)
  symm := ⟨fun _ _ ⟨hne, h1, h2⟩ =>
    ⟨hne.symm, fun h => h2 ⟨h.2, h.1⟩, fun h => h1 ⟨h.2, h.1⟩⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

private local instance : DecidableRel path3Graph.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ ¬ (i = 0 ∧ j = 2) ∧ ¬ (i = 2 ∧ j = 0)))

/-- A `Fin 3` path missing edge `{0, 2}` has no Hamiltonian tour, so `tspPolytope_inter_subgraph_eq`
gives the empty face. -/
example :
    let c : ↥(⊤ : SimpleGraph (Fin 3)).edgeSet → ℚ :=
      fun e => if ↑e ∈ path3Graph.edgeSet then 0 else -1
    tspPolytope ℚ (Fin 3) ∩ {x | c ⬝ᵥ x = 0} = ∅ := by
  intro c
  rw [tspPolytope_inter_subgraph_eq (K := ℚ) path3Graph]
  have hempty :
      IsEmpty {F : Finset ↥(⊤ : SimpleGraph (Fin 3)).edgeSet // IsSubgraphTour path3Graph F} := by
    refine ⟨fun ⟨F, ⟨hV, σ, hF⟩, hsub⟩ => ?_⟩
    subst hF
    obtain ⟨i0, hi0⟩ := σ.surjective (0 : Fin 3)
    have hlt : i0.val < 3 := by simpa only [Fintype.card_fin] using i0.isLt
    let step1 : Fin (Fintype.card (Fin 3)) := ⟨1, by rw [Fintype.card_fin]; omega⟩
    let j0 : Fin (Fintype.card (Fin 3)) := i0 + step1
    let k0 : Fin (Fintype.card (Fin 3)) := j0 + step1
    have hij : i0 ≠ j0 := fun h => by
      have hv : i0.val = j0.val := congrArg Fin.val h
      simp only [j0, step1, Fin.val_add, Fintype.card_fin] at hv
      omega
    have hik : i0 ≠ k0 := fun h => by
      have hv : i0.val = k0.val := congrArg Fin.val h
      simp only [k0, j0, step1, Fin.val_add, Fintype.card_fin] at hv
      omega
    have hjk : j0 ≠ k0 := fun h => by
      have hv : j0.val = k0.val := congrArg Fin.val h
      simp only [k0, j0, step1, Fin.val_add, Fintype.card_fin] at hv
      omega
    have h02 : σ j0 = 2 ∨ σ k0 = 2 := by
      have hne1 : (σ j0).val ≠ 0 := fun h => hij (σ.injective (hi0.trans (Fin.ext h).symm))
      have hne2 : (σ k0).val ≠ 0 := fun h => hik (σ.injective (hi0.trans (Fin.ext h).symm))
      have hne3 : (σ j0).val ≠ (σ k0).val := fun h => hjk (σ.injective (Fin.ext h))
      by_contra hnot
      have hj2 : (σ j0).val ≠ 2 := fun h => hnot (Or.inl (Fin.ext h))
      have hk2 : (σ k0).val ≠ 2 := fun h => hnot (Or.inr (Fin.ext h))
      have hjb := (σ j0).isLt
      have hkb := (σ k0).isLt
      omega
    have hmem : ⟨s(0, 2), by decide⟩ ∈ tourEdgeSet σ hV := by
      rw [tourEdgeSet, Finset.mem_image]
      rcases h02 with hj | hk
      · refine ⟨i0, Finset.mem_univ _, Subtype.ext ?_⟩
        dsimp only
        have hj' : i0 + ⟨1, by rw [Fintype.card_fin]; omega⟩ = j0 := rfl
        rw [hi0, hj', hj]
      · refine ⟨k0, Finset.mem_univ _, Subtype.ext ?_⟩
        dsimp only
        have hk' : k0 + ⟨1, by rw [Fintype.card_fin]; omega⟩ = i0 := Fin.ext (by
          simp only [k0, j0, step1, Fin.val_add, Fintype.card_fin]
          omega)
        rw [hk', hi0, hk, Sym2.eq_swap]
    have hadj := hsub ⟨s(0, 2), by decide⟩ hmem
    simp only [path3Graph, SimpleGraph.mem_edgeSet] at hadj
    exact hadj.2.1 (by decide)
  rw [Set.range_eq_empty, convexHull_empty]

example : 3 ≤ Fintype.card (CorrDigraphV 1) ∧ Fintype.card (CorrDigraphV 1) ≤ 23 :=
  ⟨three_le_card_corrDigraphV (by decide), by
    simpa only [one_pow, mul_one] using card_corrDigraphV_le (p := 1) (by decide)⟩

/-- For `p = 1`, `{0}` lifts to an undirected tour of `paddedSplitGraph` whose inter-gadget
edge recovers `0 ∈ b`, while `∅` lifts to a tour with no reverse diagonal edge. -/
example :
    let v₀ : CorrDigraphV 1 := .gate (.diag ⟨0, by decide⟩)
    let c1 : CorrDigraphV 1 := .chain (.diag 0) ⟨1, by
      have := two_le_chainLen (by decide : 1 ≤ 1) (.diag 0); omega⟩
    let c0 : CorrDigraphV 1 := .chain (.diag 0) ⟨0, by
      have := two_le_chainLen (by decide : 1 ≤ 1) (.diag 0); omega⟩
    (∃ F, IsSubgraphTour (paddedSplitGraph v₀ 0 (corrDigraphAdj 1 (by decide))) F ∧
      ⟨s(SplitV.vOut c1, SplitV.vIn c0), splitV_top_edge_vOut_vIn v₀ 0 c1 c0⟩ ∈ F) ∧
    (∃ F, IsSubgraphTour (paddedSplitGraph v₀ 0 (corrDigraphAdj 1 (by decide))) F ∧
      ⟨s(SplitV.vOut c1, SplitV.vIn c0), splitV_top_edge_vOut_vIn v₀ 0 c1 c0⟩ ∉ F) := by
  intro v₀ c1 c0
  have hp : 1 ≤ 1 := by decide
  have h2 : 2 ≤ Fintype.card (CorrDigraphV 1) := two_le_card_corrDigraphV hp
  constructor
  · obtain ⟨τ, hτ, hdiag, _⟩ := exists_dirTour_of_assignment (p := 1) hp ({0} : Finset (Fin 1))
    obtain ⟨F, hF, hinter⟩ := paddedSplitTour_of_dirTour v₀ 0 (corrDigraphAdj 1 hp) h2 τ hτ
    refine ⟨F, hF, (hinter c1 c0).2 ?_⟩
    exact (hdiag 0).2 (Finset.mem_singleton_self 0)
  · obtain ⟨τ, hτ, hdiag, _⟩ := exists_dirTour_of_assignment (p := 1) hp ∅
    obtain ⟨F, hF, hinter⟩ := paddedSplitTour_of_dirTour v₀ 0 (corrDigraphAdj 1 hp) h2 τ hτ
    refine ⟨F, hF, fun hmem => ?_⟩
    have hmem' := (hinter c1 c0).1 hmem
    have h0 := (hdiag 0).1 hmem'
    simp only [Finset.notMem_empty] at h0

/-! ### TSP polytope lower bounds -/

theorem tsp_fin69_ef_ge_two {r : ℕ}
    (hr : HasExtendedFormulation (tspPolytope ℚ (Fin 69)) r) : 2 ≤ r := by
  have hq : (3 / 2 : ℚ) ^ Nat.sqrt (69 / 69) ≤ r := hr.three_div_two_pow_le_of_tspPolytope_fin
    (by decide)
  rw [show Nat.sqrt (69 / 69) = 1 by decide] at hq
  exact_mod_cast lt_of_lt_of_le (by norm_num : (1 : ℚ) < (3 / 2) ^ 1) hq

theorem tsp_fin276_ef_ge_three {r : ℕ}
    (hr : HasExtendedFormulation (tspPolytope ℚ (Fin 276)) r) : 3 ≤ r := by
  have hq : (3 / 2 : ℚ) ^ Nat.sqrt (276 / 69) ≤ r := hr.three_div_two_pow_le_of_tspPolytope_fin
    (by decide)
  rw [sqrt_eq_of_sq_le (n := 276 / 69) (s := 2) (by decide) (by decide)] at hq
  exact_mod_cast lt_of_lt_of_le (by norm_num : (2 : ℚ) < (3 / 2) ^ 2) hq

theorem tsp_fin621_ef_ge_four {r : ℕ}
    (hr : HasExtendedFormulation (tspPolytope ℚ (Fin 621)) r) : 4 ≤ r := by
  have hq : (3 / 2 : ℚ) ^ Nat.sqrt (621 / 69) ≤ r := hr.three_div_two_pow_le_of_tspPolytope_fin
    (by decide)
  rw [sqrt_eq_of_sq_le (n := 621 / 69) (s := 3) (by decide) (by decide)] at hq
  exact_mod_cast lt_of_lt_of_le (by norm_num : (3 : ℚ) < (3 / 2) ^ 3) hq

theorem tsp_prod_ef_ge_two {r : ℕ}
    (hr : HasExtendedFormulation (tspPolytope ℚ (Fin 3 × Fin 23)) r) : 2 ≤ r := by
  have hq : (3 / 2 : ℚ) ^ Nat.sqrt (Fintype.card (Fin 3 × Fin 23) / 69) ≤ r :=
    hr.three_div_two_pow_le_of_tspPolytope (by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin])
  rw [show Nat.sqrt (Fintype.card (Fin 3 × Fin 23) / 69) = 1 by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; decide] at hq
  exact_mod_cast lt_of_lt_of_le (by norm_num : (1 : ℚ) < (3 / 2) ^ 1) hq

example : (3 : ℕ∞) ≤ extensionComplexity (tspPolytope ℚ (Fin 276)) := by
  have h := ceil_three_div_two_pow_le_extensionComplexity_tspPolytope (K := ℚ) (Fin 276)
    (by rw [Fintype.card_fin]; decide)
  have hc : (3 ^ Nat.sqrt (Fintype.card (Fin 276) / 69) +
      2 ^ Nat.sqrt (Fintype.card (Fin 276) / 69) - 1) /
      2 ^ Nat.sqrt (Fintype.card (Fin 276) / 69) = 3 := by
    rw [Fintype.card_fin, sqrt_eq_of_sq_le (n := 276 / 69) (s := 2) (by decide) (by decide)]
    decide
  simpa only [hc, Nat.cast_ofNat] using h

example :
    let _ : DecidableRel (tspHardGraph 276).Adj := Classical.decRel _
    let c : ↥(⊤ : SimpleGraph (Fin 276)).edgeSet → ℚ :=
      fun e => if e.val ∈ (tspHardGraph 276).edgeSet then 0 else -1
    (3 : ℕ∞) ≤ extensionComplexity (tspPolytope ℚ (Fin 276) ∩ {x | c ⬝ᵥ x = 0}) := by
  classical
  intro c
  have : Nonempty (Fin (Nat.sqrt (276 / 69))) := ⟨⟨0, Nat.sqrt_pos.2 (by decide)⟩⟩
  have h1 : (3 : ℕ∞) ≤ extensionComplexity (corrPolytope ℚ (Fin (Nat.sqrt (276 / 69)))) := by
    have hc : (3 ^ Nat.sqrt (276 / 69) + 2 ^ Nat.sqrt (276 / 69) - 1) /
        2 ^ Nat.sqrt (276 / 69) = 3 := by
      rw [sqrt_eq_of_sq_le (n := 276 / 69) (s := 2) (by decide) (by decide)]
      decide
    simpa only [Fintype.card_fin, hc, Nat.cast_ofNat] using
      ceil_three_div_two_pow_le_extensionComplexity_corrPolytope
        (K := ℚ) (α := Fin (Nat.sqrt (276 / 69)))
  exact h1.trans (extensionComplexity_corrPolytope_le_tspHardGraph_face (K := ℚ) 276 (by decide))

/- Cross-module kernel reduction via the default-exposed `public` instances
`instDecidableInZonotope` and `instDecidableInZonotopeRelInt`, together with the `t = 0` boundary of
`InZonotopeRelInt`. -/
example :
    Cslib.Combinatorics.OrderedFieldConvexity.InZonotope
      (![ ![1, 0], ![0, 1] ] : Fin 2 → Fin 2 → ℤ) 1 ![1, 0] := by
  decide +kernel

example :
    Cslib.Combinatorics.OrderedFieldConvexity.InZonotopeRelInt
      (![ ![1, 0], ![0, 1] ] : Fin 2 → Fin 2 → ℤ) 2 ![1, 1] := by
  decide +kernel

example :
    ¬ Cslib.Combinatorics.OrderedFieldConvexity.InZonotopeRelInt
      (![ ![0] ] : Fin 1 → Fin 1 → ℤ) 0 ![0] := by
  decide +kernel

example :
    (Cslib.Combinatorics.OrderedFieldConvexity.zonotopeLatticePts
      (![ ![1, 0], ![0, 1] ] : Fin 2 → Fin 2 → ℤ) 1).card = 4 := by
  decide +kernel

example :
    (Cslib.Combinatorics.OrderedFieldConvexity.zonotopeRelIntLatticePts
      (![ ![1, 0], ![0, 1] ] : Fin 2 → Fin 2 → ℤ) 2).card = 1 := by
  decide +kernel

end Cslib.Foundations.Analysis.Convex.ExtensionComplexityLowerBoundsTests

/-! ## Tests for facet-count polytope extensions and Yannakakis's theorem -/
namespace CslibFrontierTests.ExtendedFormulationFacet

open Matrix Set Cslib.Polyhedra
open Cslib.ForMathlib (HasPolytopeExtension extensionComplexity_le_iff_hasExtendedFormulation
  hasPolytopeExtension_of_affineImage hasPolytopeExtension_of_linearImage
  hasPolytopeExtension_iff_exists_linearImage hasPolytopeExtension_of_nonnegRank_slackMatrix_le
  hasExtendedFormulation_iff_hasPolytopeExtension_of_isPolytope
  hasExtendedFormulation_iff_hasPolytopeExtension_iff_nonnegRank_le
  hasExtendedFormulation_iff_hasPolytopeExtension_iff_nonnegRank_le_of_nontrivial
  isExtendedFormulation_setOf_mulVec_le)
open Cslib.ForMathlib.IsExtendedFormulation (extensionComplexity_le)
open Cslib.ForMathlib.Matrix (slackMatrix slackMatrix_apply)

private abbrev unitA : Matrix (Fin 2) (Fin 1) ℝ := !![1; -1]
private abbrev unitb : Fin 2 → ℝ := ![1, 0]
private abbrev unitV : Fin 2 → Fin 1 → ℝ := ![fun _ => 0, fun _ => 1]
private abbrev unitInterval : Set (Fin 1 → ℝ) := {x | unitA *ᵥ x ≤ unitb}

private lemma mem_unitInterval_iff (x : Fin 1 → ℝ) :
    x ∈ unitInterval ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 := by
  simp only [unitInterval, Set.mem_ofPred_eq, Pi.le_def, Fin.forall_fin_two, mulVec, dotProduct,
    Fin.sum_univ_one, unitA, unitb, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_mul, neg_mul, neg_nonpos, and_comm]

private lemma unitInterval_eq_convexHull :
    unitInterval = convexHull ℝ (Set.range unitV) := by
  apply Subset.antisymm
  · intro x hx
    rw [mem_unitInterval_iff] at hx
    have hmem : ∀ i : Fin 2, unitV i ∈ Set.range unitV := fun i => ⟨i, rfl⟩
    have hx_eq : x = (1 - x 0) • unitV 0 + x 0 • unitV 1 := by
      ext j
      fin_cases j
      norm_num [unitV]
    rw [hx_eq]
    exact convex_convexHull ℝ (Set.range unitV)
      (subset_convexHull ℝ _ (hmem 0)) (subset_convexHull ℝ _ (hmem 1))
      (sub_nonneg.2 hx.2) hx.1 (sub_add_cancel 1 (x 0))
  · refine convexHull_min (fun _ ⟨i, hi⟩ => ?_) ?_
    · subst hi
      rw [mem_unitInterval_iff]
      fin_cases i <;> norm_num [unitV]
    · intro x hx y hy a b ha hb hab
      rw [mem_unitInterval_iff] at hx hy ⊢
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1), ?_⟩
      nlinarith

private lemma unitInterval_nontrivial : unitInterval.Nontrivial :=
  ⟨fun _ => 0, (mem_unitInterval_iff _).2 ⟨le_rfl, zero_le_one⟩,
   fun _ => 1, (mem_unitInterval_iff _).2 ⟨zero_le_one, le_rfl⟩,
   fun h => by simpa only [zero_ne_one] using congrFun h 0⟩

private theorem unitInterval_affineDim_pos : 1 ≤ affineDim unitInterval :=
  affineDim_pos_iff_nontrivial.2 unitInterval_nontrivial

private lemma slackMatrix_unitInterval :
    slackMatrix unitA unitb unitV = !![(1 : ℝ), 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [slackMatrix_apply, unitA, unitb, unitV, dotProduct, Fin.sum_univ_one]

/-- Positive non-vacuity instance: `[0, 1]` satisfies all three equivalent Theorem 3 conditions
at `r = 2`, giving `HasPolytopeExtension unitInterval 2`. -/
private theorem unitInterval_theorem3_two :
    HasExtendedFormulation unitInterval 2 ∧ HasPolytopeExtension unitInterval 2 ∧
      (slackMatrix unitA unitb unitV).nonnegRank ≤ 2 := by
  have heq := hasExtendedFormulation_iff_hasPolytopeExtension_iff_nonnegRank_le_of_nontrivial
    (P := unitInterval) rfl unitInterval_eq_convexHull unitInterval_nontrivial (r := 2)
  have hEF : HasExtendedFormulation unitInterval 2 :=
    extensionComplexity_le_iff_hasExtendedFormulation.1 (by
      simpa only [Fintype.card_fin] using
        extensionComplexity_le (isExtendedFormulation_setOf_mulVec_le unitA unitb))
  have hPE : HasPolytopeExtension unitInterval 2 := heq.1.1 hEF
  exact ⟨hEF, hPE, heq.2.1 hPE⟩

/-- Negative / sharpness witness: `[0, 1]` has `nonnegRank = 2 > 1`, so neither an extended
formulation nor a polytope extension with at most `1` facet exists. -/
private theorem unitInterval_not_one :
    ¬ HasExtendedFormulation unitInterval 1 ∧ ¬ HasPolytopeExtension unitInterval 1 := by
  have heq := hasExtendedFormulation_iff_hasPolytopeExtension_iff_nonnegRank_le_of_nontrivial
    (P := unitInterval) rfl unitInterval_eq_convexHull unitInterval_nontrivial (r := 1)
  have hnot_rk : ¬ (slackMatrix unitA unitb unitV).nonnegRank ≤ 1 := by
    intro hrk
    obtain ⟨T, U, _, _, hTU⟩ := (Matrix.nonnegRank_le_iff).1 hrk
    rw [slackMatrix_unitInterval] at hTU
    have h00 : T 0 0 * U 0 0 = 1 := by
      have h := congrFun (congrFun hTU 0) 0
      norm_num [Matrix.mul_apply, Fin.sum_univ_one] at h
      exact h
    have h11 : T 1 0 * U 0 1 = 1 := by
      have h := congrFun (congrFun hTU 1) 1
      norm_num [Matrix.mul_apply, Fin.sum_univ_one] at h
      exact h
    have h01 : T 0 0 = 0 ∨ U 0 1 = 0 := by
      have h := congrFun (congrFun hTU 0) 1
      norm_num [Matrix.mul_apply, Fin.sum_univ_one] at h
      exact h
    rcases h01 with hT0 | hU1
    · rw [hT0, zero_mul] at h00
      exact zero_ne_one h00
    · rw [hU1, mul_zero] at h11
      exact zero_ne_one h11
  have hnotPE : ¬ HasPolytopeExtension unitInterval 1 := fun h => hnot_rk (heq.2.1 h)
  exact ⟨fun h => hnotPE (heq.1.1 h), hnotPE⟩

private abbrev hexA : Matrix (Fin 6) (Fin 2) ℝ :=
  !![1, 1; 0, 1; -1, 1; -1, -1; 0, -1; 1, -1]
private abbrev hexb : Fin 6 → ℝ := ![2, 1, 2, 2, 1, 2]
private abbrev hexagon : Set (Fin 2 → ℝ) := {x | hexA *ᵥ x ≤ hexb}

private lemma hexagon_coords_le {x : Fin 2 → ℝ} (hx : x ∈ hexagon) :
    x 0 + x 1 ≤ 2 ∧ x 1 ≤ 1 ∧ -x 0 + x 1 ≤ 2 ∧
      -x 0 - x 1 ≤ 2 ∧ -x 1 ≤ 1 ∧ x 0 - x 1 ≤ 2 := by
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  have h3 := hx 3
  have h4 := hx 4
  have h5 := hx 5
  norm_num [mulVec, dotProduct, Fin.sum_univ_two, hexA, hexb] at h0 h1 h2 h3 h4 h5
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma hexagon_isPolytope : IsPolytope hexagon := by
  refine isPolytope_iff_isHPolytope.2 ⟨?_, ?_⟩
  · refine isBounded_iff_forall_norm_le.2 ⟨2, fun x hx => ?_⟩
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hexagon_coords_le hx
    intro i
    fin_cases i <;>
      simp only [Real.norm_eq_abs, abs_le] <;>
      norm_num <;>
      constructor <;>
      linarith
  · let ℓ : Fin 6 → (Fin 2 → ℝ) →ᵃ[ℝ] ℝ := fun i =>
      { toFun := fun x => (hexA *ᵥ x) i - hexb i
        linear :=
          { toFun := fun x => (hexA *ᵥ x) i
            map_add' := fun u v => by simp only [mulVec_add, Pi.add_apply]
            map_smul' := fun c x => by
              simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul]
              rfl }
        map_vadd' := fun p v => by
          simp only [vadd_eq_add, mulVec_add, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
          ring }
    refine ⟨Set.range ℓ, Set.finite_range ℓ, ?_⟩
    ext x
    simp only [hexagon, Set.mem_ofPred_eq, Pi.le_def, Set.mem_range, forall_exists_index,
      forall_apply_eq_imp_iff, sub_nonpos, ℓ, AffineMap.coe_mk]

/-- The 6-facet hexagon admits a polytope extension with at most `5` facets, produced by applying
`(iii) ⇒ (ii)` to its `5`-inequality extended formulation. -/
private theorem hexagon_hasPolytopeExtension_five : HasPolytopeExtension hexagon 5 := by
  let E : Matrix (Fin 5) (Fin 2) ℝ := !![0, 1; 0, -1; -1, 0; 0, 0; 1, 0]
  let F : Matrix (Fin 5) (Fin 1) ℝ := !![1; 1; -1; -1; -1]
  let g : Fin 5 → ℝ := ![1, 1, 1, 0, 1]
  have hEF : IsExtendedFormulation hexagon E F g (0 : Matrix (Fin 0) (Fin 2) ℝ)
      (0 : Matrix (Fin 0) (Fin 1) ℝ) 0 := by
    intro x
    constructor
    · intro hx
      obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hexagon_coords_le hx
      let z : ℝ := max (-x 0 - 1) (max 0 (x 0 - 1))
      refine ⟨fun _ => z, fun i => ?_, Subsingleton.elim _ _⟩
      have ha : -x 0 - 1 ≤ z := le_max_left _ _
      have hb : 0 ≤ z := le_max_of_le_right (le_max_left _ _)
      have hc : x 0 - 1 ≤ z := le_max_of_le_right (le_max_right _ _)
      have hd : x 1 + z ≤ 1 := by
        dsimp only [z]
        rcases le_total (-x 0 - 1) (max 0 (x 0 - 1)) with h | h
        · rw [max_eq_right h]
          rcases le_total 0 (x 0 - 1) with h' | h' <;>
            simp only [max_eq_right, max_eq_left, h'] <;> linarith
        · rw [max_eq_left h]
          linarith
      have he : -x 1 + z ≤ 1 := by
        dsimp only [z]
        rcases le_total (-x 0 - 1) (max 0 (x 0 - 1)) with h | h
        · rw [max_eq_right h]
          rcases le_total 0 (x 0 - 1) with h' | h' <;>
            simp only [max_eq_right, max_eq_left, h'] <;> linarith
        · rw [max_eq_left h]
          linarith
      fin_cases i <;>
        norm_num [Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one,
          E, F, g] <;>
        linarith
    · rintro ⟨y, hy, -⟩ i
      have r0 := hy 0
      have r1 := hy 1
      have r2 := hy 2
      have r3 := hy 3
      have r4 := hy 4
      norm_num [Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one,
        E, F, g] at r0 r1 r2 r3 r4
      fin_cases i <;>
        norm_num [mulVec, dotProduct, Fin.sum_univ_two, hexA, hexb] <;> linarith
  exact Cslib.ForMathlib.HasExtendedFormulation.hasPolytopeExtension_of_isPolytope
    hexagon_isPolytope ⟨1, 0, E, F, g, 0, 0, 0, hEF⟩

/-- Boundary `dim = 0` and empty witnesses: both `{0}` and `∅` violate `1 ≤ affineDim` and
`Nontrivial`, while still satisfying `(iii) ⇔ (ii)` at `r = 0`. -/
private theorem boundary_zero_dim :
    affineDim ({(0 : Fin 1 → ℝ)} : Set (Fin 1 → ℝ)) = 0 ∧
      ¬ 1 ≤ affineDim ({(0 : Fin 1 → ℝ)} : Set (Fin 1 → ℝ)) ∧
      HasPolytopeExtension ({(0 : Fin 1 → ℝ)} : Set (Fin 1 → ℝ)) 0 ∧
      HasExtendedFormulation ({(0 : Fin 1 → ℝ)} : Set (Fin 1 → ℝ)) 0 ∧
      HasPolytopeExtension (∅ : Set (Fin 1 → ℝ)) 0 := by
  have hdim0 : affineDim ({(0 : Fin 1 → ℝ)} : Set (Fin 1 → ℝ)) = 0 := by
    rw [affineDim, vectorSpan_singleton, finrank_bot]
  have hsingP : IsPolytope ({(0 : Fin 1 → ℝ)} : Set (Fin 1 → ℝ)) := isPolytope_singleton 0
  have hempP : IsPolytope (∅ : Set (Fin 1 → ℝ)) := isPolytope_empty
  have hsingEF : HasExtendedFormulation ({(0 : Fin 1 → ℝ)} : Set (Fin 1 → ℝ)) 0 :=
    ⟨0, 1, 0, 0, 0, 1, 0, 0, fun x => by
      simp only [Set.mem_singleton_iff, zero_mulVec, add_zero, le_rfl, true_and, one_mulVec,
        exists_const]⟩
  have hempEF : HasExtendedFormulation (∅ : Set (Fin 1 → ℝ)) 0 :=
    ⟨0, 1, 0, 0, 0, 0, 0, 1, fun x => by
      simp only [Set.mem_empty_iff_false, zero_mulVec, add_zero, le_rfl, true_and, false_iff,
        not_exists]
      intro _ h
      have h0 : (0 : ℝ) = 1 := by
        simpa only [Pi.zero_apply, Pi.one_apply] using congrFun h 0
      exact zero_ne_one h0⟩
  exact ⟨hdim0, by omega,
    Cslib.ForMathlib.HasExtendedFormulation.hasPolytopeExtension_of_isPolytope hsingP hsingEF,
    hsingEF,
    Cslib.ForMathlib.HasExtendedFormulation.hasPolytopeExtension_of_isPolytope hempP hempEF⟩

/-- Linear-projection witness: projecting `[0, 1]` via negation preserves its `2`-facet polytope
extension via `hasPolytopeExtension_of_linearImage`. -/
private theorem linearImage_unitInterval_extension :
    HasPolytopeExtension ((- ·) '' unitInterval) 2 := by
  have h2 := unitInterval_theorem3_two.2.1
  rcases hasPolytopeExtension_iff_exists_linearImage.1 h2 with ⟨d, Q, π, hQ, hπ, hr⟩
  let negProj : (Fin d → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) := (-LinearMap.id).comp π
  refine hasPolytopeExtension_of_linearImage hQ negProj ?_ hr
  ext x
  simp only [negProj, LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply,
    Set.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨π z, hπ ▸ ⟨z, hz, rfl⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hπ ▸ hy
    exact ⟨z, hz, rfl⟩

/-- Direct checks for the irredundant-H-rep, facet-count, padding, affine-image, injective-image,
and `r > 0` slack-rank APIs on concrete polytopes. -/
private theorem concrete_facet_api_checks :
    (facets unitInterval).Finite ∧
      (facets unitInterval).ncard ≤ 2 ∧
      (∃ Lmin : Finset ((Fin 1 → ℝ) →ᵃ[ℝ] ℝ),
        unitInterval = {z ∈ (affineSpan ℝ unitInterval : Set _) | ∀ ℓ ∈ Lmin, ℓ z ≤ 0} ∧
        Lmin.card ≤ (facets unitInterval).ncard) ∧
      (∃ Lsing : Finset ((Fin 1 → ℝ) →ᵃ[ℝ] ℝ),
        ({(0 : Fin 1 → ℝ)} : Set (Fin 1 → ℝ)) =
          {z ∈ (affineSpan ℝ {(0 : Fin 1 → ℝ)} : Set _) | ∀ ℓ ∈ Lsing, ℓ z ≤ 0} ∧
        Lsing.card ≤ (facets ({(0 : Fin 1 → ℝ)} : Set (Fin 1 → ℝ))).ncard) ∧
      HasExtendedFormulation unitInterval 3 ∧
      HasPolytopeExtension unitInterval 3 ∧
      HasPolytopeExtension unitInterval 2 ∧
      HasExtendedFormulation unitInterval 2 ∧
      (facets (AffineMap.id ℝ (Fin 1 → ℝ) '' unitInterval)).ncard = (facets unitInterval).ncard ∧
      HasPolytopeExtension ((- ·) '' unitInterval) 2 := by
  classical
  have hunitP : IsPolytope unitInterval :=
    ⟨Set.range unitV, Set.finite_range unitV, unitInterval_eq_convexHull⟩
  have hsingP : IsPolytope ({(0 : Fin 1 → ℝ)} : Set (Fin 1 → ℝ)) := isPolytope_singleton 0
  let unitℓ : Fin 2 → (Fin 1 → ℝ) →ᵃ[ℝ] ℝ := fun i =>
    ((LinearMap.proj i).comp unitA.mulVecLin).toAffineMap - AffineMap.const ℝ _ (unitb i)
  let L_ineq : Finset ((Fin 1 → ℝ) →ᵃ[ℝ] ℝ) := Finset.univ.image unitℓ
  have hunitEq :
      unitInterval =
        {z | (∀ ℓ ∈ L_ineq, ℓ z ≤ 0) ∧
          ∀ ℓ ∈ (∅ : Set ((Fin 1 → ℝ) →ᵃ[ℝ] ℝ)), ℓ z = 0} := by
    ext x
    have hℓ (i : Fin 2) : unitℓ i x = (unitA *ᵥ x) i - unitb i := rfl
    simp only [unitInterval, L_ineq, Finset.mem_image, Finset.mem_univ, true_and,
      forall_exists_index, forall_apply_eq_imp_iff, hℓ, sub_nonpos, Set.mem_empty_iff_false,
      IsEmpty.forall_iff, implies_true, and_true, Set.mem_ofPred_eq, Pi.le_def]
  have hncard : (facets unitInterval).ncard ≤ 2 :=
    (IsPolytope.ncard_facets_le_of_ineq_eq hunitP L_ineq Set.finite_empty hunitEq).trans
      ((Finset.card_image_le).trans_eq (Finset.card_fin 2))
  have hEF3 : HasExtendedFormulation unitInterval 3 :=
    Cslib.ForMathlib.HasExtendedFormulation.of_le (by decide) unitInterval_theorem3_two.1
  have hPE_aff : HasPolytopeExtension ((- ·) '' unitInterval) 2 :=
    hasPolytopeExtension_of_affineImage hunitP (-LinearMap.id : _ →ₗ[ℝ] _).toAffineMap rfl hncard
  have hPE3 : HasPolytopeExtension unitInterval 3 := by
    have hnonneg : (slackMatrix unitA unitb unitV).nonnegRank ≤ 3 :=
      unitInterval_theorem3_two.2.2.trans (by decide)
    exact (hasExtendedFormulation_iff_hasPolytopeExtension_iff_nonnegRank_le
      (P := unitInterval) rfl unitInterval_eq_convexHull (r := 3) (by decide)).2.2 hnonneg
  have hPE2 : HasPolytopeExtension unitInterval 2 :=
    hasPolytopeExtension_of_nonnegRank_slackMatrix_le rfl unitInterval_eq_convexHull
      unitInterval_theorem3_two.2.2
  have hiff := hasExtendedFormulation_iff_hasPolytopeExtension_of_isPolytope hunitP (r := 2)
  exact ⟨IsPolytope.finite_facets hunitP, hncard,
    IsPolytope.exists_irredundant_facets_le hunitP,
    IsPolytope.exists_irredundant_facets_le hsingP,
    hEF3, hPE3, hiff.1 unitInterval_theorem3_two.1,
    HasPolytopeExtension.hasExtendedFormulation hPE2,
    ncard_facets_image_of_injective Function.injective_id unitInterval, hPE_aff⟩

end CslibFrontierTests.ExtendedFormulationFacet
