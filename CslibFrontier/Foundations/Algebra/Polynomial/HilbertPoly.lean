/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Archimedean.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.RingTheory.Polynomial.HilbertPoly

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.Linarith

/-!
# Auxiliary Lemmas for Polynomial Leading Coefficients and `Polynomial.hilbertPoly`

Pure-algebraic (`assert_not_exists Real`, `assert_not_exists Complex`) supplementary lemmas for
univariate polynomials used in Hilbert–Serre and Hilbert–Samuel polynomial arguments:

* `Cslib.ForMathlib.Polynomial.poly_eval_nonneg_leadingCoeff_pos`: a nonzero polynomial over an
  Archimedean linearly ordered field that is eventually nonnegative on `ℕ` has positive leading
  coefficient.
* `Cslib.ForMathlib.Polynomial.coeff_hilbertPoly_sub_one`: the degree-`k` coefficient of
  `Polynomial.hilbertPoly p (k + 1)` over a characteristic-zero field `F` is `p.eval 1 * (k!)⁻¹`.
* `Cslib.ForMathlib.Polynomial.natDegree_le_of_comp_le`: degree bound `P₂.natDegree ≤ P₁.natDegree`
  from an asymptotic linear-argument bound `P₂(n) ≤ P₁(k * n + n₀)` with `P₂` eventually
  nonnegative on `ℕ`.
-/

assert_not_exists Real
assert_not_exists Complex

public section

open scoped Polynomial

namespace Cslib.ForMathlib.Polynomial

/-- A nonzero polynomial over an Archimedean linearly ordered field `F` that is eventually
nonnegative on `ℕ` has positive leading coefficient. -/
theorem poly_eval_nonneg_leadingCoeff_pos {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] [Archimedean F] {H : F[X]} (hH : H ≠ 0)
    (hnonneg : ∃ N : ℕ, ∀ n ≥ N, 0 ≤ H.eval (n : F)) :
    0 < H.leadingCoeff := by
  by_contra hle
  obtain ⟨N, hN⟩ := hnonneg
  set P : F[X] := -H
  have hP_lc : 0 < P.leadingCoeff := Polynomial.leadingCoeff_neg H ▸
    neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hle) (Polynomial.leadingCoeff_ne_zero.mpr hH))
  set d : ℕ := P.natDegree
  set S : F := ∑ i ∈ Finset.range d, |P.coeff i|
  obtain ⟨M, hM⟩ := exists_nat_gt (S / P.leadingCoeff)
  set n : ℕ := max N (max 1 M)
  have hn1 : (1 : F) ≤ n := by exact_mod_cast (le_max_left 1 M).trans (le_max_right N _)
  have htail : -(S * (n : F) ^ (d - 1)) ≤ ∑ i ∈ Finset.range d, P.coeff i * (n : F) ^ i := by
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i hi => by
      linarith [mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hn1 (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)))
        (abs_nonneg (P.coeff i)),
        mul_le_mul_of_nonneg_right (neg_abs_le (P.coeff i)) (pow_nonneg (zero_le_one.trans hn1) i)]
  have hlead : S * (n : F) ^ (d - 1) < P.leadingCoeff * (n : F) ^ d := by
    rcases Nat.eq_zero_or_pos d with hd0 | hdpos
    · simp [S, hd0, hP_lc]
    · have hnM : S / P.leadingCoeff < n :=
        hM.trans_le (by exact_mod_cast (le_max_right 1 M).trans (le_max_right N _))
      have hmul := mul_lt_mul_of_pos_right (mul_comm (n : F) _ ▸ (div_lt_iff₀ hP_lc).mp hnM)
        (pow_pos (zero_lt_one.trans_le hn1) (d - 1))
      rwa [mul_assoc, ← pow_succ', Nat.sub_add_cancel hdpos] at hmul
  have heval := Polynomial.eval_eq_sum_range' (p := P) (x := (n : F)) (Nat.lt_succ_self d)
  rw [Finset.sum_range_succ, Polynomial.coeff_natDegree] at heval
  linarith [hN n (le_max_left _ _), Polynomial.eval_neg H (n : F)]

/-- The degree-`k` coefficient of `Polynomial.hilbertPoly p (k + 1)` over a characteristic-zero
field `F` is `p.eval 1 * (k!)⁻¹`. -/
theorem coeff_hilbertPoly_sub_one {F : Type*} [Field F] [CharZero F] (p : F[X]) (k : ℕ) :
    (Polynomial.hilbertPoly p (k + 1)).coeff k = p.eval 1 * ((k.factorial : F)⁻¹) := by
  simp only [Polynomial.hilbertPoly_succ, Polynomial.finsetSum_coeff,
    AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Polynomial.coeff_preHilbertPoly_self,
    ← Finset.sum_mul, Polynomial.eval_eq_sum, one_pow, mul_one, Polynomial.sum_def]

/-- Degree comparison for polynomials over an Archimedean linearly ordered field `F` from an
asymptotic linear-argument bound `P₂(n) ≤ P₁(k * n + n₀)` with `P₂` eventually nonnegative on
`ℕ`. -/
theorem natDegree_le_of_comp_le {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] [Archimedean F] {P₁ P₂ : F[X]} {k n₀ : ℕ}
    (h2 : ∃ N : ℕ, ∀ n ≥ N, P₂.eval (n : F) ≤ P₁.eval ((k * n + n₀ : ℕ) : F))
    (hnn₂ : ∃ N : ℕ, ∀ n ≥ N, 0 ≤ P₂.eval (n : F)) :
    P₂.natDegree ≤ P₁.natDegree := by
  rcases eq_or_ne P₂ 0 with rfl | hP₂
  · simp
  obtain ⟨N₂, hN₂⟩ := h2
  let Q₁ : F[X] := P₁.comp (Polynomial.C (k : F) * Polynomial.X + Polynomial.C (n₀ : F))
  by_contra! hlt
  have hQ₁_lt : Q₁.natDegree < P₂.natDegree := (Polynomial.natDegree_comp_le.trans <|
    (Nat.mul_le_mul_left _ <| (Polynomial.natDegree_add_le _ _).trans <|
      max_le (Polynomial.natDegree_mul_le.trans (by simp)) (by simp)).trans_eq
      (mul_one _)).trans_lt hlt
  have hpos := poly_eval_nonneg_leadingCoeff_pos
    (sub_ne_zero.2 (ne_of_apply_ne Polynomial.natDegree hQ₁_lt.ne)) ⟨N₂, fun n hn => by
      simpa only [Q₁, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, sub_nonneg,
        Nat.cast_add, Nat.cast_mul] using hN₂ n hn⟩
  rw [Polynomial.leadingCoeff, Polynomial.natDegree_sub_eq_right_of_natDegree_lt hQ₁_lt,
    Polynomial.coeff_sub, Polynomial.coeff_eq_zero_of_natDegree_lt hQ₁_lt, zero_sub,
    ← Polynomial.leadingCoeff] at hpos
  linarith [poly_eval_nonneg_leadingCoeff_pos hP₂ hnn₂]

end Cslib.ForMathlib.Polynomial
