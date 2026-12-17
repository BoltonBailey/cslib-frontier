/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

import CslibFrontier.Computability.Automata.Weighted.Hankel
import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.GeneralABP
import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.Nisan
import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.Palindrome
import Mathlib.Tactic.NoncommRing

/-!
# General non-commutative ABPs

* A four-vertex program over two variables with the edge labels `1 + x₀` and `-1` computes the
  homogeneous polynomial `x₀ x₀ + x₁ x₁`, the palindrome `Pal_2`. Some homogeneous layered ABP of
  size at most `4` computes it, and `4` is the least number of vertices.
* A four-vertex program with an edge labelled `1` computes `Pal_2 + 1`, which is not homogeneous.
  Its linear representation keeps the constant term, and by the rank of the Hankel matrix every
  general ABP computing `Pal_2 + 1` has at least `4` vertices.
* A four-vertex program computes `x₀ x₁`. Its linear representation has coefficient `1` at the word
  `x₀ x₁` and `0` at `x₁ x₀`, so it keeps the order of the labels on a path.
* The bound on a single Nisan matrix applies to values that are not homogeneous: a general ABP
  computing `1 + Pal_4` over three variables has at least `9` vertices.
-/

namespace CslibFrontierTests.ArithmeticNoncommutativeGeneralABP

open Cslib.Circuits.Arithmetic FreeAlgebra Cslib.BranchingPrograms Cslib.Automata.Weighted

/-- The label `x i`. -/
private def var (i : Fin 2) : NoncommAffineForm ℚ (Fin 2) := ⟨0, Pi.single i 1⟩

private theorem value_var (i : Fin 2) : (var i).value = ι ℚ i := by
  fin_cases i <;> simp [var, NoncommAffineForm.value, Pi.single_apply, ite_smul]

/-- The programs below share the target, a vertex computing `x₀` and a vertex computing `x₁`. -/
private def letters : LabelledBP (NoncommAffineForm ℚ (Fin 2)) 3 :=
  (LabelledBP.target.node [(var 0, 0)]).node [(var 1, (0 : Fin 1).castSucc)]

private theorem sums_letters_zero :
    letters.sums NoncommAffineForm.value (0 : Fin 1).castSucc.castSucc = 1 := by
  rw [letters, LabelledBP.sums_node_castSucc, LabelledBP.sums_node_castSucc,
    LabelledBP.sums_target]

private theorem sums_letters_one :
    letters.sums NoncommAffineForm.value (Fin.last 1).castSucc = ι ℚ 0 := by
  rw [letters, LabelledBP.sums_node_castSucc, LabelledBP.sums_node_last]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [LabelledBP.sums_target, mul_one, value_var]

private theorem sums_letters_two :
    letters.sums NoncommAffineForm.value (Fin.last 2) = ι ℚ 1 := by
  rw [letters, LabelledBP.sums_node_last]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [LabelledBP.sums_node_castSucc, LabelledBP.sums_target, mul_one, value_var]

/-- The source reads `1 + x₀` or `-1` into the vertex computing `x₀`, and `x₁` into the vertex
computing `x₁`. -/
private def square : LabelledBP (NoncommAffineForm ℚ (Fin 2)) 4 :=
  letters.node [(⟨1, Pi.single 0 1⟩, (Fin.last 1).castSucc), (var 1, Fin.last 2),
    (⟨-1, 0⟩, (Fin.last 1).castSucc)]

/-- The program computes `x₀ x₀ + x₁ x₁`: the constant parts cancel. -/
private theorem value_square :
    square.value NoncommAffineForm.value = palindrome ℚ (Fin 2) 1 := by
  have h1 : (⟨1, Pi.single 0 1⟩ : NoncommAffineForm ℚ (Fin 2)).value = 1 + ι ℚ 0 := by
    simp [NoncommAffineForm.value, Pi.single_apply, ite_smul]
  have h2 : (⟨-1, 0⟩ : NoncommAffineForm ℚ (Fin 2)).value = -1 := by
    simp [NoncommAffineForm.value]
  rw [palindrome_succ, palindrome_zero, Fin.sum_univ_two, mul_one, mul_one, square,
    LabelledBP.value, LabelledBP.source, LabelledBP.sums_node_last]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    sums_letters_one, sums_letters_two, value_var, h1, h2]
  noncomm_ring

/-- Homogenization: some homogeneous layered ABP with at most `4` vertices computes the same
polynomial. -/
example : ∃ A : NoncommABP ℚ (Fin 2) (1 + 1), A.polynomial = palindrome ℚ (Fin 2) 1 ∧
    A.size ≤ 4 := by
  have h := square.exists_noncommABP_size_le (d := 1 + 1) (value_square ▸ isHomogeneous_palindrome)
    (value_square ▸ palindrome_ne_zero) two_ne_zero
  rwa [value_square] at h

/-- The program has the least number of vertices among general ABPs computing `x₀ x₀ + x₁ x₁`. -/
example : IsLeast {s | ∃ P : LabelledBP (NoncommAffineForm ℚ (Fin 2)) s,
    P.value NoncommAffineForm.value = palindrome ℚ (Fin 2) 1} 4 := by
  have hf := isHomogeneous_palindrome (K := ℚ) (X := Fin 2) (m := 1)
  have hf0 := palindrome_ne_zero (K := ℚ) (X := Fin 2) (m := 1)
  have h := LabelledBP.isLeast_nodes_value_eq hf hf0 two_ne_zero
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  rw [rank_nisanMatrix_zero_left hf hf0, rank_nisanMatrix_zero_right hf hf0] at h
  have h1 := rank_nisanMatrix_palindrome (K := ℚ) (X := Fin 2) (m := 1)
  rw [Fintype.card_fin] at h1
  rwa [show 1 + 1 - 1 = 1 from rfl, h1] at h

/-- As `square`, with the source reading the constant `1` into the target. -/
private def shifted : LabelledBP (NoncommAffineForm ℚ (Fin 2)) 4 :=
  letters.node [(var 0, (Fin.last 1).castSucc), (var 1, Fin.last 2),
    (⟨1, 0⟩, (0 : Fin 1).castSucc.castSucc)]

/-- The program computes `x₀ x₀ + x₁ x₁ + 1`, which is not homogeneous. -/
private theorem value_shifted :
    shifted.value NoncommAffineForm.value = palindrome ℚ (Fin 2) 1 + 1 := by
  have h1 : (⟨1, 0⟩ : NoncommAffineForm ℚ (Fin 2)).value = 1 := by
    simp [NoncommAffineForm.value]
  rw [palindrome_succ, palindrome_zero, Fin.sum_univ_two, mul_one, mul_one, shifted,
    LabelledBP.value, LabelledBP.source, LabelledBP.sums_node_last]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    sums_letters_zero, sums_letters_one, sums_letters_two, value_var, h1, mul_one, add_assoc]

/-- The linear representation of a general ABP keeps the constant term. -/
example : ∃ r : Rep ℚ (Fin 2) (Fin 4), r.series [] = 1 ∧ r.series [0, 0] = 1 := by
  obtain ⟨r, h⟩ := shifted.exists_rep
  have h00 : FreeMonoid.ofList [(0 : Fin 2), 0] = FreeMonoid.ofFn ![0] * FreeMonoid.ofFn ![0] := rfl
  refine ⟨r, ?_, ?_⟩
  · rw [h]
    simp only [FreeMonoid.ofList_nil, value_shifted, map_add]
    rw [isHomogeneous_palindrome.coeff_eq_zero (by simp), coeff_one, Finsupp.single_eq_same,
      zero_add]
  · rw [h]
    simp only [h00, value_shifted, map_add, coeff_palindrome]
    rw [coeff_one, Finsupp.single_eq_of_ne fun h => by
      simpa using congrArg (fun u => u.toList.length) h, add_zero, ite_eq_left_iff.mpr]
    exact fun hne => absurd (funext fun i => by fin_cases i; rfl) hne

/-- The source reads `x₀` into the vertex computing `x₁`. -/
private def crossed : LabelledBP (NoncommAffineForm ℚ (Fin 2)) 4 :=
  letters.node [(var 0, Fin.last 2)]

/-- Labels are multiplied in path order, and the linear representation keeps that order: `crossed`
computes `x₀ x₁`, with coefficient `1` at `[0, 1]` and `0` at `[1, 0]`. -/
example : ∃ r : Rep ℚ (Fin 2) (Fin 4), r.series [0, 1] = 1 ∧ r.series [1, 0] = 0 := by
  have hv : crossed.value NoncommAffineForm.value =
      FreeMonoid.lift (ι ℚ) (FreeMonoid.of (0 : Fin 2) * FreeMonoid.of 1) := by
    rw [crossed, LabelledBP.value, LabelledBP.source, LabelledBP.sums_node_last]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      sums_letters_two, value_var, map_mul, FreeMonoid.lift_eval_of]
  obtain ⟨r, h⟩ := crossed.exists_rep
  refine ⟨r, ?_, ?_⟩ <;> rw [h] <;> simp only [hv, coeff_lift_ι]
  · exact Finsupp.single_eq_same
  · exact Finsupp.single_eq_of_ne fun e => by simpa using congrArg FreeMonoid.toList e

/-- The Hankel bound counts words of all lengths together: no Nisan matrix of `Pal_2 + 1` over two
variables has rank above `2`, but a general ABP computing it has at least `4` vertices, as `shifted`
has. -/
example {s : ℕ} (P : LabelledBP (NoncommAffineForm ℚ (Fin 2)) s)
    (hP : P.value NoncommAffineForm.value = palindrome ℚ (Fin 2) 1 + 1) : 4 ≤ s := by
  obtain ⟨r, h⟩ := P.exists_rep
  have hx (x : Fin 2) :
      ι ℚ x * ι ℚ x = FreeMonoid.lift (ι ℚ) (FreeMonoid.of x * FreeMonoid.of x) := by
    rw [map_mul, FreeMonoid.lift_eval_of]
  have hr (o : List (Fin 2)) : r.series o =
      if o = [] ∨ o = [0, 0] ∨ o = [1, 1] then 1 else 0 := by
    have hw (u : FreeMonoid (Fin 2)) : FreeMonoid.ofList o = u ↔ o = u.toList :=
      ⟨fun e => by subst e; rfl, fun e => by subst e; rfl⟩
    classical
    rw [h]
    simp only [hP, palindrome_succ, palindrome_zero, Fin.sum_univ_two, mul_one, hx, map_add,
      coeff_lift_ι, coeff_one, Finsupp.single_apply, hw, FreeMonoid.toList_mul,
      FreeMonoid.toList_of, FreeMonoid.toList_one, List.cons_append, List.nil_append]
    split_ifs <;> simp_all
  let w : Fin 4 → List (Fin 2) := ![[], [0], [1], [0, 0]]
  have hM : (Matrix.of fun u v => r.series (u ++ v)).submatrix w w =
      !![1, 0, 0, 1; 0, 1, 0, 0; 0, 0, 1, 0; 1, 0, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [w, hr]
  have hdet : (!![1, 0, 0, 1; 0, 1, 0, 0; 0, 0, 1, 0; 1, 0, 0, 0] :
      Matrix (Fin 4) (Fin 4) ℚ).det ≠ 0 := by
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  have hle := Cardinal.toNat_le_toNat
    ((Matrix.cRank_submatrix_le _ w w).trans r.cRank_hankel_le) (Cardinal.natCast_lt_aleph0)
  rwa [Matrix.cRank_toNat_eq_rank, Cardinal.toNat_natCast, hM, Matrix.rank_of_det_ne_zero hdet,
    Fintype.card_fin, Fintype.card_fin] at hle

/-- A block bound for a value that is not homogeneous: every general ABP computing `1 + Pal_4` over
three variables has at least `9` vertices. -/
example {s : ℕ} (P : LabelledBP (NoncommAffineForm ℚ (Fin 3)) s)
    (hP : P.value NoncommAffineForm.value = 1 + palindrome ℚ (Fin 3) 2) : 9 ≤ s := by
  have hM : nisanMatrix 2 2 (1 + palindrome ℚ (Fin 3) 2) =
      nisanMatrix 2 2 (palindrome ℚ (Fin 3) 2) := by
    ext u v
    rw [nisanMatrix_apply, nisanMatrix_apply, map_add, isHomogeneous_one.coeff_eq_zero (by simp),
      zero_add]
  have h := P.rank_nisanMatrix_value_le 2 2
  rwa [hP, hM, rank_nisanMatrix_palindrome, Fintype.card_fin] at h

end CslibFrontierTests.ArithmeticNoncommutativeGeneralABP
