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
  have hP_lc : 0 < P.leadingCoeff := by
    rw [Polynomial.leadingCoeff_neg]
    exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hle) (Polynomial.leadingCoeff_ne_zero.mpr hH))
  set d : ℕ := P.natDegree
  set S : F := ∑ i ∈ Finset.range d, |P.coeff i|
  obtain ⟨M, hM⟩ := exists_nat_gt (S / P.leadingCoeff)
  set n : ℕ := max N (max 1 M)
  have hnN : N ≤ n := le_max_left _ _
  have hn1 : (1 : F) ≤ (n : F) := by
    simpa only [Nat.cast_one] using
      (Nat.cast_le (α := F)).mpr ((le_max_left 1 M).trans (le_max_right N _))
  have hnM : S / P.leadingCoeff < (n : F) :=
    hM.trans_le ((Nat.cast_le (α := F)).mpr ((le_max_right 1 M).trans (le_max_right N _)))
  have hx0 : 0 < (n : F) := lt_of_lt_of_le zero_lt_one hn1
  have htail : -(S * (n : F) ^ (d - 1)) ≤ ∑ i ∈ Finset.range d, P.coeff i * (n : F) ^ i := by
    calc -(S * (n : F) ^ (d - 1))
        = ∑ i ∈ Finset.range d, -(|P.coeff i| * (n : F) ^ (d - 1)) := by
          rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
      _ ≤ ∑ i ∈ Finset.range d, P.coeff i * (n : F) ^ i := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hid : i ≤ d - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)
          have hpow : (n : F) ^ i ≤ (n : F) ^ (d - 1) := pow_le_pow_right₀ hn1 hid
          have habs : |P.coeff i| * (n : F) ^ i ≤ |P.coeff i| * (n : F) ^ (d - 1) :=
            mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
          have hneg : -(|P.coeff i| * (n : F) ^ i) ≤ P.coeff i * (n : F) ^ i := by
            rw [← neg_mul]
            exact mul_le_mul_of_nonneg_right (neg_abs_le _) (pow_nonneg hx0.le _)
          exact (neg_le_neg habs).trans hneg
  have hlead : S * (n : F) ^ (d - 1) < P.leadingCoeff * (n : F) ^ d := by
    rcases Nat.eq_zero_or_pos d with hd0 | hdpos
    · have hS0 : S = 0 := by simp [S, hd0]
      simp [hd0, hS0, hP_lc]
    · have hS_lt : S < P.leadingCoeff * (n : F) := by
        rw [mul_comm]
        exact (div_lt_iff₀ hP_lc).mp hnM
      have hmul : S * (n : F) ^ (d - 1) < (P.leadingCoeff * (n : F)) * (n : F) ^ (d - 1) :=
        mul_lt_mul_of_pos_right hS_lt (pow_pos hx0 _)
      rwa [mul_assoc, ← pow_succ', Nat.sub_add_cancel hdpos] at hmul
  have heval_pos : 0 < P.eval (n : F) := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_self d), Finset.sum_range_succ]
    change 0 < (∑ i ∈ Finset.range d, P.coeff i * (n : F) ^ i) + P.leadingCoeff * (n : F) ^ d
    linarith
  have h0 : 0 ≤ H.eval (n : F) := hN n hnN
  have h1 : P.eval (n : F) = -H.eval (n : F) := Polynomial.eval_neg H (n : F)
  linarith

/-- The degree-`k` coefficient of `Polynomial.hilbertPoly p (k + 1)` over a characteristic-zero
field `F` is `p.eval 1 * (k!)⁻¹`. -/
theorem coeff_hilbertPoly_sub_one {F : Type*} [Field F] [CharZero F] (p : F[X]) (k : ℕ) :
    (Polynomial.hilbertPoly p (k + 1)).coeff k = p.eval 1 * ((k.factorial : F)⁻¹) := by
  rw [Polynomial.hilbertPoly_succ, Polynomial.finsetSum_coeff]
  calc ∑ i ∈ p.support, (p.coeff i • Polynomial.preHilbertPoly F k i).coeff k
      = ∑ i ∈ p.support, p.coeff i * ((k.factorial : F)⁻¹) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Polynomial.coeff_preHilbertPoly_self]
    _ = (∑ i ∈ p.support, p.coeff i) * ((k.factorial : F)⁻¹) := (Finset.sum_mul _ _ _).symm
    _ = p.eval 1 * ((k.factorial : F)⁻¹) := by
        rw [Polynomial.eval_eq_sum]
        simp only [one_pow, mul_one, Polynomial.sum_def]

/-- Degree comparison for polynomials over an Archimedean linearly ordered field `F` from an
asymptotic linear-argument bound `P₂(n) ≤ P₁(k * n + n₀)` with `P₂` eventually nonnegative on
`ℕ`. -/
theorem natDegree_le_of_comp_le {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] [Archimedean F] {P₁ P₂ : F[X]} {k n₀ : ℕ}
    (h2 : ∃ N : ℕ, ∀ n ≥ N, P₂.eval (n : F) ≤ P₁.eval ((k * n + n₀ : ℕ) : F))
    (hnn₂ : ∃ N : ℕ, ∀ n ≥ N, 0 ≤ P₂.eval (n : F)) :
    P₂.natDegree ≤ P₁.natDegree := by
  by_cases hP₂ : P₂ = 0
  · subst hP₂; simp
  obtain ⟨N₂, hN₂⟩ := h2
  let lin : F[X] := Polynomial.C (k : F) * Polynomial.X + Polynomial.C (n₀ : F)
  let Q₁ : F[X] := P₁.comp lin
  have hlin_le : lin.natDegree ≤ 1 := by
    dsimp only [lin]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_mul_le).trans (by simp)) (by simp))
  have hQ₁_le : Q₁.natDegree ≤ P₁.natDegree :=
    Polynomial.natDegree_comp_le.trans
      ((Nat.mul_le_mul_left P₁.natDegree hlin_le).trans_eq (mul_one _))
  have hdiff : ∃ N : ℕ, ∀ n ≥ N, 0 ≤ (Q₁ - P₂).eval (n : F) :=
    ⟨N₂, fun n hn => by
      simp only [Polynomial.eval_sub, Q₁, lin, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      have hn' := hN₂ n hn
      push_cast at hn'
      linarith⟩
  have hlc2 : 0 < P₂.leadingCoeff := poly_eval_nonneg_leadingCoeff_pos hP₂ hnn₂
  by_contra hlt
  push Not at hlt
  have hQ₁_lt : Q₁.natDegree < P₂.natDegree := lt_of_le_of_lt hQ₁_le hlt
  have hdeg : (Q₁ - P₂).natDegree = P₂.natDegree := by
    rw [sub_eq_neg_add, Polynomial.natDegree_add_eq_left_of_natDegree_lt
      (by rw [Polynomial.natDegree_neg]; exact hQ₁_lt), Polynomial.natDegree_neg]
  have hne : Q₁ - P₂ ≠ 0 := fun h0 => by
    have := congrArg Polynomial.natDegree h0
    rw [hdeg, Polynomial.natDegree_zero] at this; omega
  have hpos := poly_eval_nonneg_leadingCoeff_pos hne hdiff
  have hlc_eq : (Q₁ - P₂).leadingCoeff = -P₂.leadingCoeff := by
    rw [Polynomial.leadingCoeff, hdeg, Polynomial.coeff_sub,
      Polynomial.coeff_eq_zero_of_natDegree_lt hQ₁_lt, zero_sub, ← Polynomial.leadingCoeff]
  linarith

end Cslib.ForMathlib.Polynomial
