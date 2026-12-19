/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Defs

import CslibFrontier.Foundations.Combinatorics.StirlingBellTouchardBernoulliAndVonStaudtClausen.StirlingAlgebra
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# Zero-`Real` Bernoulli numbers, Appell polynomials, Faulhaber's formula, and Stirling–Bernoulli

Defines computable rational Bernoulli numbers `bernoulliQ` and Bernoulli polynomials
`bernoulliPolyQ` with zero `Real`, `Complex`, or `p`-adic imports, and establishes:

* `bernoulliQ_zero_one_and_recurrence`: `B_0 = 1`, `B_1 = -1 / 2`, and the Pascal–Bernoulli
  recurrence `∑_{j=0}^n C(n + 1, j) B_j = 0`.
* `bernoulliPolyQ_appell_diff_and_refl`: values at `0` and `1`, Appell derivative, forward
  difference, and reflection symmetry `B_n(1 - X) = (-1)^n B_n(X)`.
* `bernoulliQ_odd_eq_zero`: `B_{2k+1} = 0` for `k ≥ 1`.
* `faulhaber_sum_pow`: Faulhaber's (1631) power-sum identity.
* `bernoulliQ_eq_sum_stirlingSecond`: explicit Stirling-of-the-second-kind formula for `B_n`.
* `bernoulliQ_small_and_ramanujan_691`: exact values `B_2` through `B_{12} = -691 / 2730`.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.StirlingBellBernoulli

open scoped BigOperators

/-- Computable zero-`Real` / zero-`p`-adic Jakob Bernoulli numbers `B_n : ℚ` via the
Pascal–Bernoulli recurrence (`B_0 = 1`, `B_1 = -1 / 2`, `B_2 = 1 / 6`, …). -/
@[expose] def bernoulliQ (n : ℕ) : ℚ :=
  ((List.range n).foldl (fun (bs : List ℚ) _ =>
    let m := bs.length
    let next : ℚ :=
      -(((List.range m).map fun j => ((m + 1).choose j : ℚ) * bs.getD j 0).sum) /
        ((m + 1 : ℕ) : ℚ)
    bs ++ [next]) [1]).getD n 0

private def bernoulliStep (bs : List ℚ) : List ℚ :=
  let m := bs.length
  let next : ℚ :=
    -(((List.range m).map fun j => ((m + 1).choose j : ℚ) * bs.getD j 0).sum) /
      ((m + 1 : ℕ) : ℚ)
  bs ++ [next]

private def bernoulliPref (n : ℕ) : List ℚ :=
  (List.range n).foldl (fun bs _ => bernoulliStep bs) [1]

private theorem bernoulliPref_succ (n : ℕ) :
    bernoulliPref (n + 1) = bernoulliStep (bernoulliPref n) := by
  simp [bernoulliPref, List.range_succ, List.foldl_append]

private theorem bernoulliPref_length (n : ℕ) : (bernoulliPref n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bernoulliPref_succ]
    simp [bernoulliStep, ih]

private theorem bernoulliPref_getD_eq {j n : ℕ} (hjn : j ≤ n) :
    (bernoulliPref n).getD j 0 = bernoulliQ j := by
  induction n with
  | zero =>
    obtain rfl : j = 0 := by omega
    rfl
  | succ n ih =>
    rcases eq_or_lt_of_le hjn with rfl | hlt
    · rfl
    · rw [bernoulliPref_succ]
      unfold bernoulliStep
      have hlen : j < (bernoulliPref n).length := by
        rw [bernoulliPref_length]
        omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlen]
      rw [← List.getD_eq_getElem?_getD]
      exact ih (Nat.lt_succ_iff.mp hlt)

private theorem bernoulliQ_succ_eq (m : ℕ) :
    bernoulliQ (m + 1) =
      -(∑ j ∈ Finset.range (m + 1), ((m + 2).choose j : ℚ) * bernoulliQ j) /
        ((m + 2 : ℕ) : ℚ) := by
  change (bernoulliPref (m + 1)).getD (m + 1) 0 = _
  rw [bernoulliPref_succ]
  unfold bernoulliStep
  have hlen : (bernoulliPref m).length = m + 1 := bernoulliPref_length m
  simp only [List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega : (bernoulliPref m).length ≤ m + 1),
    hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  rw [List.sum_map_range_eq_sum_range]
  congr 2
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← List.getD_eq_getElem?_getD,
    bernoulliPref_getD_eq (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]

/-- Defining Pascal–Bernoulli recurrence `∑_{j=0}^n C(n + 1, j) B_j = 0` (`∀ n ≥ 1`) together
with initial values `B_0 = 1` and `B_1 = -1 / 2`. -/
theorem bernoulliQ_zero_one_and_recurrence :
    bernoulliQ 0 = 1 ∧
    bernoulliQ 1 = -1 / 2 ∧
    ∀ {n : ℕ}, 1 ≤ n →
      ∑ j ∈ Finset.range (n + 1), ((n + 1).choose j : ℚ) * bernoulliQ j = 0 := by
  have hb1 : bernoulliQ 1 = -1 / 2 := by
    unfold bernoulliQ
    norm_num [List.range_succ]
  refine ⟨rfl, hb1, fun {n} hn => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Finset.sum_range_succ, Nat.choose_succ_self_right, bernoulliQ_succ_eq]
  have hne : ((m + 2 : ℕ) : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp [hne]
  ring

/-- Bernoulli polynomial `B_n(X) = ∑_{j=0}^n C(n, j) B_j X^{n - j} ∈ ℚ[X]`. -/
@[expose] noncomputable def bernoulliPolyQ (n : ℕ) : Polynomial ℚ :=
  ∑ j ∈ Finset.range (n + 1),
    Polynomial.C ((n.choose j : ℚ) * bernoulliQ j) * Polynomial.X ^ (n - j)

private theorem poly_eval_sum {R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → Polynomial R) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

@[local simp]
private theorem bernoulliPolyQ_eval_zero (m : ℕ) : (bernoulliPolyQ m).eval 0 = bernoulliQ m := by
  unfold bernoulliPolyQ
  rw [poly_eval_sum, Finset.sum_eq_single m
    (fun j hj hjm => by
      have hpos : m - j ≠ 0 := by
        have := Finset.mem_range.mp hj
        omega
      simp [zero_pow hpos])
    (fun h => absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) h)]
  simp

@[local simp]
private theorem bernoulliPolyQ_eval_one (m : ℕ) :
    (bernoulliPolyQ m).eval 1 = if m = 1 then 1 / 2 else bernoulliQ m := by
  unfold bernoulliPolyQ
  rw [poly_eval_sum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    one_pow, mul_one]
  match m with
  | 0 => simp [bernoulliQ_zero_one_and_recurrence.left]
  | 1 =>
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [bernoulliQ_zero_one_and_recurrence.left,
      bernoulliQ_zero_one_and_recurrence.right.left]
  | k + 2 =>
    rw [ite_eq_right (fun h => by omega), Finset.sum_range_succ, Nat.choose_self, Nat.cast_one,
      one_mul, bernoulliQ_zero_one_and_recurrence.right.right (by omega : 1 ≤ k + 1), zero_add]

private theorem bernoulliPolyQ_derivative (m : ℕ) :
    Polynomial.derivative (bernoulliPolyQ (m + 1)) =
      Polynomial.C ((m + 1 : ℕ) : ℚ) * bernoulliPolyQ m := by
  unfold bernoulliPolyQ
  rw [map_sum, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Polynomial.derivative_C,
    add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hch : ((m + 1).choose j : ℚ) * ((m + 1 - j : ℕ) : ℚ) =
      ((m + 1 : ℕ) : ℚ) * (m.choose j : ℚ) := by
    have h := congrArg (Nat.cast (R := ℚ)) (Nat.choose_mul_succ_eq m j).symm
    simpa only [Nat.cast_mul, mul_comm] using h
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow,
    show m + 1 - j - 1 = m - j by omega, ← mul_assoc, ← Polynomial.C_mul,
    ← mul_assoc (Polynomial.C ((m + 1 : ℕ) : ℚ)), ← Polynomial.C_mul]
  congr 2
  linear_combination bernoulliQ j * hch

private theorem bernoulliPolyQ_diff (m : ℕ) :
    (bernoulliPolyQ (m + 1)).comp (Polynomial.X + 1) - bernoulliPolyQ (m + 1) =
      Polynomial.C ((m + 1 : ℕ) : ℚ) * Polynomial.X ^ m := by
  induction m with
  | zero =>
    unfold bernoulliPolyQ
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [bernoulliQ_zero_one_and_recurrence.left, bernoulliQ_zero_one_and_recurrence.right.left]
  | succ m ih =>
    set D := (bernoulliPolyQ (m + 2)).comp (Polynomial.X + 1) - bernoulliPolyQ (m + 2) -
      Polynomial.C ((m + 2 : ℕ) : ℚ) * Polynomial.X ^ (m + 1)
    have hdD : Polynomial.derivative D = 0 := by
      dsimp only [D]
      rw [map_sub, map_sub, Polynomial.derivative_comp, Polynomial.derivative_add,
        Polynomial.derivative_X, Polynomial.derivative_one, add_zero, one_mul,
        bernoulliPolyQ_derivative (m + 1), Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, Nat.add_sub_cancel,
        ← mul_sub, ih]
      ring
    have hD_const := Polynomial.eq_C_of_derivative_eq_zero hdD
    have hD0 : D.coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      simp [D]
    rw [hD0, map_zero] at hD_const
    exact sub_eq_zero.mp hD_const

private theorem bernoulliPolyQ_refl (m : ℕ) :
    (bernoulliPolyQ m).comp (1 - Polynomial.X) =
      Polynomial.C ((-1 : ℚ) ^ m) * bernoulliPolyQ m := by
  induction m with
  | zero =>
    unfold bernoulliPolyQ
    simp [bernoulliQ_zero_one_and_recurrence.left]
  | succ m ih =>
    set G := (bernoulliPolyQ (m + 1)).comp (1 - Polynomial.X) -
      Polynomial.C ((-1 : ℚ) ^ (m + 1)) * bernoulliPolyQ (m + 1)
    have hdG : Polynomial.derivative G = 0 := by
      dsimp only [G]
      rw [map_sub, Polynomial.derivative_comp_one_sub_X, bernoulliPolyQ_derivative m,
        Polynomial.mul_comp, Polynomial.C_comp, ih, Polynomial.derivative_C_mul,
        bernoulliPolyQ_derivative m, pow_succ, map_mul, map_neg, map_one]
      ring
    have hGc := Polynomial.eq_C_of_derivative_eq_zero hdG
    set c := G.coeff 0
    set H := (bernoulliPolyQ (m + 2)).comp (1 - Polynomial.X) -
      Polynomial.C ((-1 : ℚ) ^ (m + 2)) * bernoulliPolyQ (m + 2) +
      Polynomial.C (((m + 2 : ℕ) : ℚ) * c) * Polynomial.X
    have hdH : Polynomial.derivative H = 0 := by
      have hneg : (-1 : ℚ) ^ (m + 2) = -((-1 : ℚ) ^ (m + 1)) := by
        rw [pow_succ]
        ring
      dsimp only [H]
      rw [map_add, map_sub, Polynomial.derivative_comp_one_sub_X, bernoulliPolyQ_derivative (m + 1),
        Polynomial.mul_comp, Polynomial.C_comp, Polynomial.derivative_C_mul,
        bernoulliPolyQ_derivative (m + 1), Polynomial.derivative_C_mul, Polynomial.derivative_X,
        mul_one, eq_add_of_sub_eq' hGc, hneg, map_neg, Polynomial.C_mul]
      ring
    have hH01 : H.eval 1 = H.eval 0 := by
      rw [Polynomial.eq_C_of_derivative_eq_zero hdH, Polynomial.eval_C, Polynomial.eval_C]
    have hc0 : c = 0 := by
      simp only [H, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_comp,
        Polynomial.eval_one, Polynomial.eval_X, sub_self, sub_zero, bernoulliPolyQ_eval_zero,
        bernoulliPolyQ_eval_one, Polynomial.eval_mul, Polynomial.eval_C, mul_one, mul_zero,
        add_zero, show m + 2 ≠ 1 by omega, ↓reduceIte] at hH01
      exact (mul_eq_zero.mp (by linarith : ((m + 2 : ℕ) : ℚ) * c = 0)).resolve_left (by positivity)
    rw [hc0, map_zero] at hGc
    exact sub_eq_zero.mp hGc

/-- Evaluation at `0` and `1`, Appell derivative `B_{n+1}' = (n + 1) B_n`, forward difference
`B_{n+1}(X + 1) - B_{n+1}(X) = (n + 1) X ^ n`, and reflection `B_n(1 - X) = (-1)^n B_n(X)`. -/
theorem bernoulliPolyQ_appell_diff_and_refl (n : ℕ) :
    (bernoulliPolyQ n).eval 0 = bernoulliQ n ∧
    (bernoulliPolyQ n).eval 1 = (if n = 1 then 1 / 2 else bernoulliQ n) ∧
    Polynomial.derivative (bernoulliPolyQ (n + 1)) =
      Polynomial.C ((n + 1 : ℕ) : ℚ) * bernoulliPolyQ n ∧
    (bernoulliPolyQ (n + 1)).comp (Polynomial.X + 1) - bernoulliPolyQ (n + 1) =
      Polynomial.C ((n + 1 : ℕ) : ℚ) * Polynomial.X ^ n ∧
    (bernoulliPolyQ n).comp (1 - Polynomial.X) =
      Polynomial.C ((-1 : ℚ) ^ n) * bernoulliPolyQ n :=
  ⟨bernoulliPolyQ_eval_zero n, bernoulliPolyQ_eval_one n, bernoulliPolyQ_derivative n,
    bernoulliPolyQ_diff n, bernoulliPolyQ_refl n⟩

/-- Odd vanishing of Bernoulli numbers: `bernoulliQ (2 * k + 1) = 0` for all `k ≥ 1`. -/
theorem bernoulliQ_odd_eq_zero {k : ℕ} (hk : 1 ≤ k) :
    bernoulliQ (2 * k + 1) = 0 := by
  have hev := congrArg (Polynomial.eval (0 : ℚ)) (bernoulliPolyQ_refl (2 * k + 1))
  rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, sub_zero,
    bernoulliPolyQ_eval_one, Polynomial.eval_mul, Polynomial.eval_C, bernoulliPolyQ_eval_zero,
    ite_eq_right (fun h => by omega), pow_succ, pow_mul, neg_one_sq, one_pow, one_mul] at hev
  linarith

private theorem bernoulliPolyQ_eval_nat_sub (m N : ℕ) :
    (bernoulliPolyQ (m + 1)).eval (N : ℚ) - bernoulliQ (m + 1) =
      ((m + 1 : ℕ) : ℚ) * (∑ k ∈ Finset.range N, (k : ℚ) ^ m) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih, Nat.cast_succ]
    have hd := congrArg (Polynomial.eval (N : ℚ)) (bernoulliPolyQ_diff m)
    simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow] at hd
    cast_linarith

/-- **J. Faulhaber's power-sum formula (1631):** for all `m, N : ℕ` (with `0 ^ 0 = 1`),
`(m + 1) * ∑_{k < N} k ^ m = ∑_{j ≤ m} C(m + 1, j) * B_j * N ^ (m + 1 - j)`. -/
theorem faulhaber_sum_pow (m N : ℕ) :
    ((m + 1 : ℕ) : ℚ) * (∑ k ∈ Finset.range N, (k : ℚ) ^ m) =
      ∑ j ∈ Finset.range (m + 1),
        ((m + 1).choose j : ℚ) * bernoulliQ j * (N : ℚ) ^ (m + 1 - j) := by
  rw [← bernoulliPolyQ_eval_nat_sub]
  unfold bernoulliPolyQ
  rw [poly_eval_sum, Finset.sum_range_succ]
  simp

private theorem descPochhammer_coeff_one (k : ℕ) :
    (descPochhammer ℚ (k + 1)).coeff 1 = (-1 : ℚ) ^ k * (k.factorial : ℚ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right, mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X,
      Polynomial.coeff_zero_eq_eval_zero,
      descPochhammer_ne_zero_eval_zero (R := ℚ) (Nat.succ_ne_zero k), zero_sub,
      ← Polynomial.C_eq_natCast, Polynomial.coeff_mul_C, ih, pow_succ, Nat.factorial_succ]
    push_cast
    ring

private theorem descPochhammer_eval_sum (k M : ℕ) :
    (descPochhammer ℚ (k + 1)).eval (M : ℚ) =
      ((k + 1 : ℕ) : ℚ) * ∑ m ∈ Finset.range M, (descPochhammer ℚ k).eval (m : ℚ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih, Nat.cast_succ]
    have hL := congrArg (Polynomial.eval ((M : ℚ) + 1)) (descPochhammer_succ_left ℚ k)
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_sub,
      Polynomial.eval_one, add_sub_cancel_right] at hL
    have hR := descPochhammer_succ_eval k (M : ℚ)
    cast_linarith

/-- Explicit Stirling-of-the-second-kind formula for `bernoulliQ n` (`∀ n : ℕ`). -/
theorem bernoulliQ_eq_sum_stirlingSecond (n : ℕ) :
    bernoulliQ n =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ k * (k.factorial : ℚ) * (Nat.stirlingSecond n k : ℚ) /
          ((k + 1 : ℕ) : ℚ) := by
  set P : Polynomial ℚ := bernoulliPolyQ (n + 1) - Polynomial.C (bernoulliQ (n + 1))
  set Q : Polynomial ℚ := Polynomial.C ((n + 1 : ℕ) : ℚ) *
    ∑ k ∈ Finset.range (n + 1),
      Polynomial.C ((Nat.stirlingSecond n k : ℚ) / ((k + 1 : ℕ) : ℚ)) *
        descPochhammer ℚ (k + 1)
  have hPQ : P = Q := P.eq_of_infinite_eval_eq Q <|
      (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono fun _ hx => by
    obtain ⟨N, rfl⟩ := hx
    have hP : P.eval (N : ℚ) = ((n + 1 : ℕ) : ℚ) * ∑ m ∈ Finset.range N, (m : ℚ) ^ n := by
      rw [Polynomial.eval_sub, Polynomial.eval_C, bernoulliPolyQ_eval_nat_sub]
    have hQ : Q.eval (N : ℚ) = ((n + 1 : ℕ) : ℚ) * ∑ m ∈ Finset.range N, (m : ℚ) ^ n := by
      dsimp only [Q]
      rw [Polynomial.eval_mul, Polynomial.eval_C, poly_eval_sum]
      congr 1
      have hterm (k : ℕ) :
          (Polynomial.C ((Nat.stirlingSecond n k : ℚ) / ((k + 1 : ℕ) : ℚ)) *
            descPochhammer ℚ (k + 1)).eval (N : ℚ) =
          ∑ m ∈ Finset.range N,
            (Nat.stirlingSecond n k : ℚ) * (descPochhammer ℚ k).eval (m : ℚ) := by
        rw [Polynomial.eval_mul, Polynomial.eval_C, descPochhammer_eval_sum k N, ← mul_assoc,
          div_mul_cancel₀ _ (by positivity : ((k + 1 : ℕ) : ℚ) ≠ 0), Finset.mul_sum]
      have hexp (m : ℕ) : (m : ℚ) ^ n = ∑ k ∈ Finset.range (n + 1),
          (Nat.stirlingSecond n k : ℚ) * (descPochhammer ℚ k).eval (m : ℚ) := by
        simpa [poly_eval_sum] using
          congrArg (Polynomial.eval (m : ℚ)) (stirling_pochhammer_expansions ℚ n).right.right
      sum_ring [hterm, hexp]
    exact hP.trans hQ.symm
  have hcoeff := congrArg (fun p : Polynomial ℚ => p.coeff 1) hPQ
  have hP1 : P.coeff 1 = ((n + 1 : ℕ) : ℚ) * bernoulliQ n := by
    dsimp only [P]
    rw [Polynomial.coeff_sub, Polynomial.coeff_C, ite_eq_right (fun h => by omega), sub_zero]
    unfold bernoulliPolyQ
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single n
      (fun j hj hjn => by
        have hne : n + 1 - j ≠ 1 := by
          have := Finset.mem_range.mp hj
          omega
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        simp [hne.symm])
      (fun h => absurd (Finset.mem_range.mpr (by omega)) h),
      Nat.choose_succ_self_right, show n + 1 - n = 1 by omega, pow_one,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one]
  have hQ1 : Q.coeff 1 = ((n + 1 : ℕ) : ℚ) *
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ k * (k.factorial : ℚ) * (Nat.stirlingSecond n k : ℚ) /
          ((k + 1 : ℕ) : ℚ) := by
    dsimp only [Q]
    rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.coeff_C_mul, descPochhammer_coeff_one]
    ring
  rw [hP1, hQ1] at hcoeff
  exact mul_left_cancel₀ (by positivity : ((n + 1 : ℕ) : ℚ) ≠ 0) hcoeff

/-- Exact values `B_2` through `B_{12}`, including Ramanujan's `B_{12} = -691 / 2730`
(`2730 = 2 · 3 · 5 · 7 · 13`, numerator `-691`, with `691` prime). -/
theorem bernoulliQ_small_and_ramanujan_691 :
    bernoulliQ 2 = 1 / 6 ∧
    bernoulliQ 4 = -1 / 30 ∧
    bernoulliQ 6 = 1 / 42 ∧
    bernoulliQ 8 = -1 / 30 ∧
    bernoulliQ 10 = 5 / 66 ∧
    bernoulliQ 12 = -691 / 2730 ∧
    Nat.Prime 691 ∧
    (bernoulliQ 12).num = -691 ∧
    (bernoulliQ 12).den = 2 * 3 * 5 * 7 * 13 := by
  have hb0 : bernoulliQ 0 = 1 := bernoulliQ_zero_one_and_recurrence.left
  have hb1 : bernoulliQ 1 = -1 / 2 := bernoulliQ_zero_one_and_recurrence.right.left
  have hb3 : bernoulliQ 3 = 0 := bernoulliQ_odd_eq_zero (k := 1) (by omega)
  have hb5 : bernoulliQ 5 = 0 := bernoulliQ_odd_eq_zero (k := 2) (by omega)
  have hb7 : bernoulliQ 7 = 0 := bernoulliQ_odd_eq_zero (k := 3) (by omega)
  have hb9 : bernoulliQ 9 = 0 := bernoulliQ_odd_eq_zero (k := 4) (by omega)
  have hb11 : bernoulliQ 11 = 0 := bernoulliQ_odd_eq_zero (k := 5) (by omega)
  have hb2 : bernoulliQ 2 = 1 / 6 := by
    rw [bernoulliQ_succ_eq]
    norm_num [Finset.sum_range_succ, Nat.choose, hb0, hb1]
  have hb4 : bernoulliQ 4 = -1 / 30 := by
    rw [bernoulliQ_succ_eq]
    norm_num [Finset.sum_range_succ, Nat.choose, hb0, hb1, hb2, hb3]
  have hb6 : bernoulliQ 6 = 1 / 42 := by
    rw [bernoulliQ_succ_eq]
    norm_num [Finset.sum_range_succ, Nat.choose, hb0, hb1, hb2, hb3, hb4, hb5]
  have hb8 : bernoulliQ 8 = -1 / 30 := by
    rw [bernoulliQ_succ_eq]
    norm_num [Finset.sum_range_succ, Nat.choose, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  have hb10 : bernoulliQ 10 = 5 / 66 := by
    rw [bernoulliQ_succ_eq]
    norm_num [Finset.sum_range_succ, Nat.choose, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9]
  have hb12 : bernoulliQ 12 = -691 / 2730 := by
    rw [bernoulliQ_succ_eq]
    norm_num [Finset.sum_range_succ, Nat.choose, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9,
      hb10, hb11]
  refine ⟨hb2, hb4, hb6, hb8, hb10, hb12, by norm_num, by norm_num [hb12], by norm_num [hb12]⟩

end Cslib.Combinatorics.StirlingBellBernoulli
