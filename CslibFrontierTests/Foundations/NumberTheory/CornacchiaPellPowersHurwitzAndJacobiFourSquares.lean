/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.NumberTheory.CornacchiaPellPowersHurwitzAndJacobiFourSquares
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Witness, Non-Vacuity, and Axiom Tests for `CornacchiaPellPowersHurwitzAndJacobiFourSquares`

Ordinary-`import` strict-`module` client checks (`assert_not_exists Real`,
`assert_not_exists Complex`) exercising every public definition, instance, and theorem of
`CslibFrontier.Foundations.NumberTheory.CornacchiaPellPowersHurwitzAndJacobiFourSquares`:

1. Cornacchia's Euclidean solver (`d = 1, 2, 3` concrete outputs, `(7, 5)` class-number-`2`
   counterexample, complete prime `iff`, and exact congruence/uniqueness for `x² + d y²`);
2. Pure-`ℤ` Pell's equation (`D = 2, 3, 5, 61`, `pellPow`, and positive-square obstruction at
   `D = 1, 4, 9`);
3. Hurwitz integer quaternions (`instRingHurwitzQuat`, `hurwitzQuat_ring_spec`, norm
   multiplicativity, left division, `24` units), and Jacobi's exact `r₄(n)` for odd, even, and
   coprime values (`n = 0, 1, 4, 8, 15`);
4. Constructive (choice-free) `#print axioms` guard on `cornacchia_sound`.
-/

assert_not_exists Real
assert_not_exists Complex

namespace CslibFrontierTests.CornacchiaPellPowersHurwitzAndJacobiFourSquares

open Cslib.NumberTheory.QuadraticFormsAndFourSquares
open scoped BigOperators

/-! ### 1. Cornacchia's Euclidean algorithm and `x² + d y² = p` -/

example : cornacchia 5 1 2 = some (2, 1) := by
  have hstep : cornacchiaStep 5 2 = (2, 1) := by
    unfold cornacchiaStep
    rw [cornacchiaLoop.eq_def, dite_eq_right (by decide)]
  unfold cornacchia
  rw [hstep]
  exact ite_eq_left (by decide)

example : cornacchia 11 2 3 = some (3, 1) := by
  have hstep : cornacchiaStep 11 3 = (3, 1) := by
    unfold cornacchiaStep
    rw [cornacchiaLoop.eq_def, dite_eq_right (by decide)]
  unfold cornacchia
  rw [hstep]
  exact ite_eq_left (by decide)

example : cornacchia 7 3 2 = some (2, 1) := by
  have hstep : cornacchiaStep 7 2 = (2, 1) := by
    unfold cornacchiaStep
    rw [cornacchiaLoop.eq_def, dite_eq_right (by decide)]
  unfold cornacchia
  rw [hstep]
  exact ite_eq_left (by decide)

example : 2 ^ 2 + 1 * 1 ^ 2 = 5 := by
  have h : cornacchia 5 1 2 = some (2, 1) := by
    unfold cornacchia cornacchiaStep
    rw [cornacchiaLoop.eq_def, dite_eq_right (by decide)]
    exact ite_eq_left (by decide)
  exact cornacchia_sound h

example : ∃ r : ℕ, 1 ≤ r ∧ r < 11 ∧ 11 ∣ r ^ 2 + 2 ∧ (cornacchia 11 2 r).isSome = true :=
  (cornacchia_iff (by decide) (by decide) (by decide)).mp ⟨3, 1, by norm_num⟩

example : (cornacchiaStep 13 5).fst ^ 2 + 1 * (cornacchiaStep 13 5).snd ^ 2 = 13 :=
  cornacchiaStep_spec_of_le_three (by decide) le_rfl (by decide) (by decide) (by decide)
    (by decide)

example : (cornacchiaStep 11 3).fst ^ 2 + 2 * (cornacchiaStep 11 3).snd ^ 2 = 11 :=
  cornacchiaStep_spec_of_le_three (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

example : (cornacchiaStep 13 6).fst ^ 2 + 3 * (cornacchiaStep 13 6).snd ^ 2 = 13 :=
  cornacchiaStep_spec_of_le_three (by decide) (by decide) le_rfl (by decide) (by decide)
    (by decide)

example : 7 ∣ 3 ^ 2 + 5 ∧ cornacchia 7 5 3 = none ∧ ¬ ∃ x y : ℕ, x ^ 2 + 5 * y ^ 2 = 7 :=
  cornacchia_seven_five_counterexample

example :
    (∃ x y : ℕ, x ^ 2 + y ^ 2 = 2) ∧
    (¬ ∃ x y : ℕ, x ^ 2 + y ^ 2 = 3) ∧
    (∃ x y : ℕ, x ^ 2 + y ^ 2 = 5) ∧
    (∃ x y : ℕ, x ^ 2 + y ^ 2 = 13) := by
  refine ⟨(prime_eq_sq_add_sq_iff_and_unique (by decide)).left.mpr (Or.inl rfl), ?_,
    (prime_eq_sq_add_sq_iff_and_unique (by decide)).left.mpr (Or.inr rfl),
    (prime_eq_sq_add_sq_iff_and_unique (by decide)).left.mpr (Or.inr rfl)⟩
  intro h
  rcases (prime_eq_sq_add_sq_iff_and_unique (by decide)).left.mp h with h2 | h4 <;> omega

example :
    (∃ x y : ℕ, x ^ 2 + 2 * y ^ 2 = 2) ∧
    (∃ x y : ℕ, x ^ 2 + 2 * y ^ 2 = 3) ∧
    (¬ ∃ x y : ℕ, x ^ 2 + 2 * y ^ 2 = 5) ∧
    (∃ x y : ℕ, x ^ 2 + 2 * y ^ 2 = 11) := by
  refine ⟨(prime_eq_sq_add_two_mul_sq_iff_and_unique (by decide)).left.mpr (Or.inl rfl),
    (prime_eq_sq_add_two_mul_sq_iff_and_unique (by decide)).left.mpr (Or.inr (Or.inr rfl)), ?_,
    (prime_eq_sq_add_two_mul_sq_iff_and_unique (by decide)).left.mpr (Or.inr (Or.inr rfl))⟩
  intro h
  rcases (prime_eq_sq_add_two_mul_sq_iff_and_unique (by decide)).left.mp h with
    h2 | h1 | h3 <;> omega

example :
    (¬ ∃ x y : ℕ, x ^ 2 + 3 * y ^ 2 = 2) ∧
    (∃ x y : ℕ, x ^ 2 + 3 * y ^ 2 = 3) ∧
    (∃ x y : ℕ, x ^ 2 + 3 * y ^ 2 = 7) ∧
    (∃ x y : ℕ, x ^ 2 + 3 * y ^ 2 = 13) := by
  refine ⟨?_,
    (prime_eq_sq_add_three_mul_sq_iff_and_unique (by decide)).left.mpr (Or.inl rfl),
    (prime_eq_sq_add_three_mul_sq_iff_and_unique (by decide)).left.mpr (Or.inr rfl),
    (prime_eq_sq_add_three_mul_sq_iff_and_unique (by decide)).left.mpr (Or.inr rfl)⟩
  intro h
  rcases (prime_eq_sq_add_three_mul_sq_iff_and_unique (by decide)).left.mp h with h3 | h1 <;> omega

/-! ### 2. Pure-`ℤ` Pell's equation (`D = 2, 3, 5, 61` and square obstructions `D = 1, 4, 9`) -/

example : pellPow 2 3 2 2 = (17, 12) := rfl

example : ∃ x₁ y₁ : ℕ, 1 ≤ x₁ ∧ 1 ≤ y₁ ∧ (x₁ : ℤ) ^ 2 - 2 * (y₁ : ℤ) ^ 2 = 1 := by
  have h2 : ¬ IsSquare (2 : ℕ) := by
    rintro ⟨m, hm⟩
    have : m ≤ 1 := by nlinarith
    interval_cases m <;> omega
  obtain ⟨x₁, y₁, hx₁, hy₁, heq, _, _⟩ := existsUnique_pell_fundamental_and_powers h2
  exact ⟨x₁, y₁, hx₁, hy₁, heq⟩

example : ∃ x₁ y₁ : ℕ, 1 ≤ x₁ ∧ 1 ≤ y₁ ∧ (x₁ : ℤ) ^ 2 - 3 * (y₁ : ℤ) ^ 2 = 1 := by
  have h3 : ¬ IsSquare (3 : ℕ) := by
    rintro ⟨m, hm⟩
    have : m ≤ 1 := by nlinarith
    interval_cases m <;> omega
  obtain ⟨x₁, y₁, hx₁, hy₁, heq, _, _⟩ := existsUnique_pell_fundamental_and_powers h3
  exact ⟨x₁, y₁, hx₁, hy₁, heq⟩

example : ∃ x₁ y₁ : ℕ, 1 ≤ x₁ ∧ 1 ≤ y₁ ∧ (x₁ : ℤ) ^ 2 - 5 * (y₁ : ℤ) ^ 2 = 1 := by
  have h5 : ¬ IsSquare (5 : ℕ) := by
    rintro ⟨m, hm⟩
    have : m ≤ 2 := by nlinarith
    interval_cases m <;> omega
  obtain ⟨x₁, y₁, hx₁, hy₁, heq, _, _⟩ := existsUnique_pell_fundamental_and_powers h5
  exact ⟨x₁, y₁, hx₁, hy₁, heq⟩

example :
    ∃ x₁ y₁ : ℕ, 1 ≤ x₁ ∧ 1 ≤ y₁ ∧ (x₁ : ℤ) ^ 2 - 61 * (y₁ : ℤ) ^ 2 = 1 ∧
      ∃! k : ℕ, 1 ≤ k ∧ pellPow 61 x₁ y₁ k = (1766319049, 226153980) := by
  have h61 : ¬ IsSquare (61 : ℕ) := by
    rintro ⟨m, hm⟩
    have : m ≤ 7 := by nlinarith
    interval_cases m <;> omega
  obtain ⟨x₁, y₁, hx₁, hy₁, heq, _, hpow⟩ := existsUnique_pell_fundamental_and_powers h61
  exact ⟨x₁, y₁, hx₁, hy₁, heq, (hpow 1766319049 226153980).mp ⟨by decide, by decide, by norm_num⟩⟩

example :
    (¬ ∃ x y : ℕ, 1 ≤ y ∧ (x : ℤ) ^ 2 - (1 : ℤ) * (y : ℤ) ^ 2 = 1) ∧
    (¬ ∃ x y : ℕ, 1 ≤ y ∧ (x : ℤ) ^ 2 - (4 : ℤ) * (y : ℤ) ^ 2 = 1) ∧
    (¬ ∃ x y : ℕ, 1 ≤ y ∧ (x : ℤ) ^ 2 - (9 : ℤ) * (y : ℤ) ^ 2 = 1) :=
  ⟨not_exists_pell_pos_of_isSquare (by decide) ⟨1, rfl⟩,
   not_exists_pell_pos_of_isSquare (by decide) ⟨2, rfl⟩,
   not_exists_pell_pos_of_isSquare (by decide) ⟨3, rfl⟩⟩

/-! ### 3. Hurwitz integer quaternions and Jacobi's exact `r₄(n)` -/

example :
    let p : HurwitzQuat := ⟨1, 1, 1, 1, rfl, rfl, rfl⟩
    let q : HurwitzQuat := ⟨2, 2, 0, 0, rfl, rfl, rfl⟩
    hurwitzNorm (p * q) = 2 ∧
    (0 : HurwitzQuat).s = 0 ∧ (1 : HurwitzQuat).s = 2 := by
  let p : HurwitzQuat := ⟨1, 1, 1, 1, rfl, rfl, rfl⟩
  let q : HurwitzQuat := ⟨2, 2, 0, 0, rfl, rfl, rfl⟩
  have hspec := hurwitzQuat_ring_spec p q
  have hnm : hurwitzNorm (p * q) = hurwitzNorm p * hurwitzNorm q := hurwitzNorm_mul p q
  refine ⟨?_, hspec.left, hspec.right.right.right.right.left⟩
  rw [hnm]
  decide

example :
    let a : HurwitzQuat := ⟨3, 1, 1, 1, rfl, rfl, rfl⟩
    let b : HurwitzQuat := ⟨2, 2, 0, 0, rfl, rfl, rfl⟩
    ∃ q r : HurwitzQuat, a = q * b + r ∧ hurwitzNorm r < hurwitzNorm b := by
  let a : HurwitzQuat := ⟨3, 1, 1, 1, rfl, rfl, rfl⟩
  let b : HurwitzQuat := ⟨2, 2, 0, 0, rfl, rfl, rfl⟩
  have hb : b ≠ 0 := by
    intro h0
    have hs : b.s = (0 : HurwitzQuat).s := congrArg HurwitzQuat.s h0
    have h0s : (0 : HurwitzQuat).s = 0 := (hurwitzQuat_ring_spec b b).left
    dsimp only [b] at hs
    omega
  exact hurwitzQuat_left_div a hb

example : hurwitzUnits.card = 24 ∧ (⟨1, -1, 1, -1, rfl, rfl, rfl⟩ : HurwitzQuat) ∈ hurwitzUnits :=
  ⟨card_hurwitzUnits_and_mem.left,
    (card_hurwitzUnits_and_mem.right ⟨1, -1, 1, -1, rfl, rfl, rfl⟩).mpr (by decide)⟩

example : (1, 1, 1, 1) ∈ fourSquareReps 4 :=
  mem_fourSquareReps_iff.mpr (by norm_num)

example :
    fourSquareCount 0 = 1 ∧
    fourSquareCount 1 = 8 ∧
    fourSquareCount 4 = 24 ∧
    fourSquareCount 8 = 24 ∧
    fourSquareCount 15 = 192 := by
  refine ⟨fourSquareCount_zero, ?_, ?_, ?_, ?_⟩
  · rw [fourSquareCount_odd ⟨0, by norm_num⟩]; decide
  · have h := fourSquareCount_two_pow_mul_odd (k := 2) (u := 1) (by decide) ⟨0, by norm_num⟩
    rw [show 2 ^ 2 * 1 = 4 by norm_num] at h
    rw [h]; decide
  · have h := fourSquareCount_two_pow_mul_odd (k := 3) (u := 1) (by decide) ⟨0, by norm_num⟩
    rw [show 2 ^ 3 * 1 = 8 by norm_num] at h
    rw [h]; decide
  · rw [jacobi_fourSquareCount (by decide : 1 ≤ 15)]; decide

example : fourSquareCount (3 * 5) * 8 = fourSquareCount 3 * fourSquareCount 5 :=
  fourSquareCount_coprime_mul (m := 3) (n := 5) (by decide) (by decide) (by decide)

/-! ### Constructive (choice-free) `#print axioms` guards -/

/--
info: 'Cslib.NumberTheory.QuadraticFormsAndFourSquares.cornacchia_sound' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms cornacchia_sound

end CslibFrontierTests.CornacchiaPellPowersHurwitzAndJacobiFourSquares
