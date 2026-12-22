/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Algebra.HurwitzRadonCompositionAndPfisterForms
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
# Checked Witnesses for `HurwitzRadonCompositionAndPfisterForms`

Exercises every public theorem in `Cslib.Algebra.HurwitzRadonPfister`:
1. Exact Radon–Hurwitz values `ρ(1..32)` and higher powers of `2`, plus `radonHurwitzNum_spec`.
2. Constructive integer realizations (Brahmagupta–Fibonacci `2`, Euler–Hamilton `4`,
   Degen–Graves–Cayley `8`, Bott `(9, 16)` and `(10, 32)`).
3. Complete odd-characteristic Radon–Hurwitz and Hurwitz `1, 2, 4, 8` equivalences over `ZMod 5`,
   `ZMod 3`, and `ℚ`, contrasted with characteristic-`2` universal composition and `(3, 2)`
   detection over `ZMod 2`.
4. Pfister `2 ^ m`-square orthogonal similitude, product closure, sharp `16`-square rational vs.
   bilinear separation, general `m`-fold Pfister multiplicativity / inversion / universality, and
   exact Stufe classifications for finite fields (`1` and `2`), `ℚ` (`∞`), and `ℚ(√(-7))` (`4`).
-/

assert_not_exists Real
assert_not_exists Complex

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.Algebra.HurwitzRadonCompositionAndPfisterForms

open Cslib.Algebra.HurwitzRadonPfister
open scoped BigOperators

private local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
private local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
private local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-! ### 1. Radon–Hurwitz function values and integer realizations -/

example : (List.range 32).map (fun k => radonHurwitzNum (k + 1)) =
    [1, 2, 1, 4, 1, 2, 1, 8, 1, 2, 1, 4, 1, 2, 1, 9,
     1, 2, 1, 4, 1, 2, 1, 8, 1, 2, 1, 4, 1, 2, 1, 10] := by decide

example : radonHurwitzNum 0 = 0 ∧ radonHurwitzNum 16 = 9 ∧ radonHurwitzNum 32 = 10 ∧
    radonHurwitzNum 64 = 12 ∧ radonHurwitzNum 128 = 16 ∧ radonHurwitzNum 256 = 17 := by decide

example : radonHurwitzNum (16 * 3) = radonHurwitzNum 3 + 8 ∧
    radonHurwitzNum (8 * 5) = radonHurwitzNum 8 ∧
    (9 ≤ radonHurwitzNum 16 ↔ 2 ^ hurwitzMinExp 8 ∣ 16) :=
  ⟨radonHurwitzNum_spec.right.right.right.left (by decide),
   radonHurwitzNum_spec.right.right.right.right.left ⟨2, by decide⟩,
   radonHurwitzNum_spec.right.right.right.right.right.left (by decide)⟩

example : HasSumSqComposition ℤ 2 2 ∧ HasSumSqComposition ℤ 4 4 ∧
    HasSumSqComposition ℤ 8 8 ∧ HasSumSqComposition ℤ 9 16 ∧ HasSumSqComposition ℤ 10 32 :=
  ⟨hasSumSqComposition_of_le_radonHurwitzNum ℤ (by decide) (by decide),
   hasSumSqComposition_of_le_radonHurwitzNum ℤ (by decide) (by decide),
   hasSumSqComposition_of_le_radonHurwitzNum ℤ (by decide) (by decide),
   hasSumSqComposition_of_le_radonHurwitzNum ℤ (by decide) (by decide),
   hasSumSqComposition_of_le_radonHurwitzNum ℤ (by decide) (by decide)⟩

example : HasSumSqComposition ℤ 8 8 := by
  obtain ⟨A, hA⟩ := exists_int_isHurwitzSystem (n := 8) (by decide)
  exact hasSumSqComposition_of_isHurwitzSystem hA

/-! ### 2. Odd-characteristic `iff`, Hurwitz `1, 2, 4, 8`, and characteristic-`2` contrast -/

example : HasSumSqComposition (ZMod 5) 2 2 ↔
    ∃ A : Fin 1 → Matrix (Fin 2) (Fin 2) (ZMod 5), IsHurwitzSystem A :=
  hasSumSqComposition_iff_isHurwitzSystem (by decide) (by decide)

example : HasSumSqComposition (ZMod 5) 2 2 ∧ ¬ HasSumSqComposition (ZMod 5) 3 2 ∧
    ¬ HasSumSqComposition (ZMod 5) 5 4 := by
  refine ⟨(radon_hurwitz_composition_iff (by decide) (by decide)).mpr (by decide), ?_, ?_⟩
  · rw [radon_hurwitz_composition_iff (by decide) (by decide)]; decide
  · rw [radon_hurwitz_composition_iff (by decide) (by decide)]; decide

example : HasSumSqComposition ℚ 8 8 ∧ ¬ HasSumSqComposition ℚ 16 16 ∧
    HasSumSqComposition (ZMod 5) 4 4 ∧ ¬ HasSumSqComposition (ZMod 5) 6 6 := by
  refine ⟨(hurwitz_sum_of_squares_iff (by norm_num) (by decide)).mpr
      (by norm_num [Set.mem_insert_iff, Set.mem_singleton_iff]),
    fun h => by
      have hm := (hurwitz_sum_of_squares_iff (by norm_num) (by decide)).mp h
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      omega,
    (hurwitz_sum_of_squares_iff (by decide) (by decide)).mpr
      (by norm_num [Set.mem_insert_iff, Set.mem_singleton_iff]),
    fun h => by
      have hm := (hurwitz_sum_of_squares_iff (by decide) (by decide)).mp h
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      omega⟩

example : HasSumSqComposition (ZMod 2) 16 16 ∧ HasSumSqComposition (ZMod 2) 3 2 ∧
    ¬ HasSumSqComposition ℚ 3 2 :=
  ⟨hasSumSqComposition_charTwo_and_detector.{0}.right.left (by decide),
   hasSumSqComposition_charTwo_and_detector.{0}.right.right.mpr (by decide),
   fun h => by
     have h2 : (2 : ℚ) = 0 := hasSumSqComposition_charTwo_and_detector.{0}.right.right.mp h
     norm_num at h2⟩

/-! ### 3. Pfister `2 ^ m`-square similitude, `16`-square separation, `m`-fold forms, & Stufe -/

example :
    ∃ M : Matrix (Fin 16) (Fin 16) ℚ,
      M.transpose * M = (∑ i : Fin 16, ((i.val + 1 : ℚ)) ^ 2) • 1 ∧
      M * M.transpose = (∑ i : Fin 16, ((i.val + 1 : ℚ)) ^ 2) • 1 :=
  pfister_orthogonal_similitude 4 (fun i => (i.val + 1 : ℚ))

example :
    ∃ c : Fin 16 → ZMod 5,
      (∑ i : Fin 16, ((i.val + 1 : ZMod 5)) ^ 2) *
          (∑ j : Fin 16, ((2 * j.val + 1 : ZMod 5)) ^ 2) =
        ∑ k : Fin 16, c k ^ 2 :=
  pfister_two_pow_sum_sq_mul 4 (fun i => (i.val + 1 : ZMod 5)) (fun j => (2 * j.val + 1 : ZMod 5))

example :
    (∃ c : Fin 16 → ℚ,
      (∑ i : Fin 16, ((i.val + 1 : ℚ)) ^ 2) * (∑ j : Fin 16, ((2 * j.val + 1 : ℚ)) ^ 2) =
        ∑ k : Fin 16, c k ^ 2) ∧
    HasSumSqComposition ℚ 9 16 ∧ ¬ HasSumSqComposition ℚ 10 16 ∧ ¬ HasSumSqComposition ℚ 16 16 :=
  let h := sixteen_squares_rational_not_bilinear (K := ℚ) (by norm_num)
  ⟨h.left (fun i => (i.val + 1 : ℚ)) (fun j => (2 * j.val + 1 : ℚ)), h.right⟩

example : ∀ y : ZMod 5, ∃ z : Fin (2 ^ 1) → ZMod 5, pfisterEval (![(1 : ZMod 5)]) z = y := by
  have hform := pfister_form_mul_and_universal (K := ZMod 5) (m := 1) ![1]
  refine hform.right.right (by decide) (fun r => by fin_cases r; decide) ⟨![1, 2], ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    simp only [Matrix.cons_val_zero, Pi.zero_apply] at h0
    exact (by decide : (1 : ZMod 5) ≠ 0) h0
  · decide

example : IsNegOneSumOfSquares (ZMod 2) 1 ∧ ¬ IsNegOneSumOfSquares (ZMod 2) 0 :=
  stufe_finiteField_classification.right.left
    (Or.inl (by simp only [ZMod.ringChar_zmod_n]))

example : IsNegOneSumOfSquares (ZMod 5) 1 ∧ ¬ IsNegOneSumOfSquares (ZMod 5) 0 :=
  stufe_finiteField_classification.right.left
    (Or.inr (by norm_num [ZMod.card]))

example : IsNegOneSumOfSquares (ZMod 3) 2 ∧ ¬ IsNegOneSumOfSquares (ZMod 3) 1 ∧
    (1 ≤ 2 ∧ ∃ m : ℕ, 2 = 2 ^ m) := by
  have h3 := stufe_finiteField_classification (F := ZMod 3) |>.right.right
    (by norm_num [ZMod.card])
  exact ⟨h3.left, h3.right 1 (by decide), pfister_stufe_eq_two_pow h3.left h3.right⟩

example : ¬ ∃ s : ℕ, IsNegOneSumOfSquares ℚ s :=
  not_exists_isNegOneSumOfSquares_ordered_and_rat.{0}.right

example : (⟨0, 1⟩ : RatSqrtNegSeven) ^ 2 = -7 ∧
    IsNegOneSumOfSquares RatSqrtNegSeven 4 ∧
    ¬ IsNegOneSumOfSquares RatSqrtNegSeven 3 ∧
    ¬ IsNegOneSumOfSquares RatSqrtNegSeven 2 ∧
    (1 ≤ 4 ∧ ∃ m : ℕ, 4 = 2 ^ m) :=
  ⟨(ratSqrtNegSeven_field_laws 0 0).right.right.right.right,
   stufe_ratSqrtNegSeven_eq_four.left,
   stufe_ratSqrtNegSeven_eq_four.right 3 (by decide),
   stufe_ratSqrtNegSeven_eq_four.right 2 (by decide),
   pfister_stufe_eq_two_pow stufe_ratSqrtNegSeven_eq_four.left stufe_ratSqrtNegSeven_eq_four.right⟩

end CslibFrontierTests.Foundations.Algebra.HurwitzRadonCompositionAndPfisterForms
