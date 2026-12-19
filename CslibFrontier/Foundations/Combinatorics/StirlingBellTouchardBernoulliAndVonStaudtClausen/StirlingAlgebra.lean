/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer

import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify

/-!
# Algebraic identities, inversion, and strict log-concavity for Stirling numbers

Establishes algebraic and structural theorems for `Nat.stirlingFirst`, `signedStirlingFirst`, and
`Nat.stirlingSecond` without `Real` or `Complex`:

* `signedStirlingFirst`: signed Stirling numbers of the first kind `(-1)^{n - k} s_u(n, k)`.
* `stirling_pos_and_rowSum`: positivity on `1 ≤ k ≤ n` and factorial row sum of `stirlingFirst`.
* `factorial_mul_stirlingSecond_eq_alternating_sum`: explicit inclusion–exclusion alternating sum.
* `stirling_pochhammer_expansions`: all-`CommRing` basis expansions between monomials and
  `ascPochhammer` / `descPochhammer`.
* `stirling_matrix_inversion`: exact two-sided inverse-matrix duality.
* `stirling_strict_logConcave`: Lieb's (1968) strict log-concavity of both Stirling rows.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.StirlingBellBernoulli

open scoped BigOperators

universe u

/-- Signed Stirling numbers of the first kind `s(n, k) = (-1)^{n - k} Nat.stirlingFirst n k`. -/
@[expose] def signedStirlingFirst (n k : ℕ) : ℤ :=
  (-1 : ℤ) ^ (n - k) * (Nat.stirlingFirst n k : ℤ)

private theorem sum_range_pad {M : Type*} [AddCommMonoid M] {f : ℕ → M} {k N : ℕ}
    (hk : k ≤ N) (h0 : ∀ j, k < j → f j = 0) :
    ∑ j ∈ Finset.range (k + 1), f j = ∑ j ∈ Finset.range (N + 1), f j :=
  Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj =>
    h0 j (by
      rw [Finset.mem_range] at hj
      omega)

private theorem sum_range_shift_of_zero_endpoints {M : Type*} [AddCommMonoid M]
    (f : ℕ → M) (n : ℕ) (h0 : f 0 = 0) (hn : f (n + 1) = 0) :
    ∑ k ∈ Finset.range (n + 1), f k = ∑ k ∈ Finset.range (n + 1), f (k + 1) := by
  have ha := Finset.sum_range_succ' f (n + 1)
  have hb := Finset.sum_range_succ f (n + 1)
  rw [h0, add_zero] at ha
  rw [hn, add_zero] at hb
  rw [← ha, hb]

/-- Positivity of `Nat.stirlingFirst` and `Nat.stirlingSecond` on `1 ≤ k ≤ n`, and the factorial
row sum `∑_{k ≤ n} Nat.stirlingFirst n k = n!`. -/
theorem stirling_pos_and_rowSum :
    (∀ {n k : ℕ}, 1 ≤ k → k ≤ n →
      1 ≤ Nat.stirlingFirst n k ∧ 1 ≤ Nat.stirlingSecond n k) ∧
    (∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), Nat.stirlingFirst n k = n.factorial) := by
  constructor
  · intro n
    induction n with
    | zero =>
      intro k hk1 hkn
      omega
    | succ n ih =>
      intro k hk1 hkn
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [Nat.stirlingFirst_succ_succ, Nat.stirlingSecond_succ_succ]
      rcases eq_or_lt_of_le hkn with heq | hlt
      · obtain rfl : k' = n := by omega
        rw [Nat.stirlingFirst_self, Nat.stirlingSecond_self]
        omega
      · obtain ⟨h1, h2⟩ := ih hk1 (by omega)
        exact ⟨by nlinarith, by nlinarith⟩
  · intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ', Nat.stirlingFirst_succ_zero, add_zero]
      simp_rw [Nat.stirlingFirst_succ_succ]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ih]
      cases n with
      | zero => simp
      | succ m =>
        rw [← sum_range_shift_of_zero_endpoints (Nat.stirlingFirst (m + 1)) (m + 1)
            (Nat.stirlingFirst_succ_zero m)
            (Nat.stirlingFirst_eq_zero_of_lt (Nat.lt_succ_self (m + 1))),
          ih, Nat.factorial_succ (m + 1)]
        ring

/-- Explicit alternating inclusion–exclusion formula for `k! · Nat.stirlingSecond n k`. -/
theorem factorial_mul_stirlingSecond_eq_alternating_sum (n k : ℕ) :
    ((k.factorial * Nat.stirlingSecond n k : ℕ) : ℤ) =
      ∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - j) * (k.choose j : ℤ) * (j : ℤ) ^ n := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.stirlingSecond_zero_succ, mul_zero, Nat.cast_zero]
      have hbin := add_pow (1 : ℤ) (-1 : ℤ) (k + 1)
      simp only [add_neg_cancel, zero_pow (Nat.succ_ne_zero k), one_pow, one_mul] at hbin
      rw [hbin]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_zero, mul_one, mul_comm]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hrec : ((k + 1).factorial * Nat.stirlingSecond (n + 1) (k + 1) : ℕ) =
          (k + 1) * (k.factorial * Nat.stirlingSecond n k) +
          (k + 1) * ((k + 1).factorial * Nat.stirlingSecond n (k + 1)) := by
        rw [Nat.stirlingSecond_succ_succ, Nat.factorial_succ]
        ring
      rw [hrec, Nat.cast_add, Nat.cast_mul (k + 1), Nat.cast_mul (k + 1), ih k, ih (k + 1),
        Nat.cast_add, Nat.cast_one, Finset.mul_sum, Finset.mul_sum,
        sum_range_pad (Nat.le_succ k) fun j hj => by
          rw [Nat.choose_eq_zero_of_lt hj, Nat.cast_zero, mul_zero, zero_mul, mul_zero],
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjle : j ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rcases eq_or_lt_of_le hjle with rfl | hjlt
      · simp only [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k), Nat.choose_self, Nat.sub_self,
          pow_zero, Nat.cast_zero, Nat.cast_one, mul_zero, zero_mul, zero_add, one_mul, pow_succ]
        push_cast
        ring
      · have hchZ : ((k + 1).choose j : ℤ) * ((k : ℤ) + 1 - j) =
            (k.choose j : ℤ) * ((k : ℤ) + 1) := by
          have h := congrArg (Nat.cast (R := ℤ)) (Nat.choose_mul_succ_eq k j)
          push_cast [Nat.cast_sub hjle] at h
          exact h.symm
        rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ, pow_succ]
        linear_combination (-1 : ℤ) ^ (k - j) * (j : ℤ) ^ n * (-hchZ)

private theorem pochhammer_monomial_expansion {R : Type u} [CommRing R]
    (P : ℕ → Polynomial R) (c : ℕ → ℕ → R) (s : R)
    (hP0 : P 0 = 1) (hPsucc : ∀ m, P (m + 1) = P m * (Polynomial.X + Polynomial.C (s * m)))
    (hc00 : c 0 0 = 1) (hc_zero : ∀ m, c (m + 1) 0 = 0)
    (hc_lt : ∀ m k, m < k → c m k = 0)
    (hc_succ : ∀ m k, k ≤ m → c (m + 1) (k + 1) = c m k + s * (m : R) * c m (k + 1)) (n : ℕ) :
    P n = ∑ k ∈ Finset.range (n + 1), Polynomial.C (c n k) * Polynomial.X ^ k := by
  induction n with
  | zero => simp [hP0, hc00]
  | succ m ih =>
    rw [hPsucc, ih, mul_add, Finset.sum_mul, Finset.sum_mul]
    have h1 : ∑ k ∈ Finset.range (m + 1),
        Polynomial.C (c m k) * Polynomial.X ^ k * Polynomial.X =
        ∑ k ∈ Finset.range (m + 1), Polynomial.C (c m k) * Polynomial.X ^ (k + 1) :=
      Finset.sum_congr rfl fun _ _ => by rw [pow_succ, mul_assoc]
    have h2 : ∑ k ∈ Finset.range (m + 1),
        Polynomial.C (c m k) * Polynomial.X ^ k * Polynomial.C (s * m) =
        ∑ k ∈ Finset.range (m + 1),
          Polynomial.C (s * m) * Polynomial.C (c m (k + 1)) * Polynomial.X ^ (k + 1) := by
      cases m with
      | zero => simp
      | succ r =>
        exact (Finset.sum_congr rfl fun _ _ => by ring : _ =
            ∑ k ∈ Finset.range (r + 2),
              Polynomial.C (s * ((r + 1 : ℕ) : R)) * Polynomial.C (c (r + 1) k) *
                Polynomial.X ^ k).trans
          (sum_range_shift_of_zero_endpoints _ (r + 1)
            (by rw [hc_zero, map_zero, mul_zero, zero_mul])
            (by rw [hc_lt _ _ (Nat.lt_succ_self (r + 1)), map_zero, mul_zero, zero_mul]))
    rw [h1, h2]
    conv_rhs => rw [Finset.sum_range_succ', hc_zero, map_zero, zero_mul, add_zero]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [hc_succ m k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), map_add, map_mul]
    ring

private theorem signedStirlingFirst_succ_succ {m k : ℕ} (hkm : k ≤ m) :
    signedStirlingFirst (m + 1) (k + 1) =
      signedStirlingFirst m k - (m : ℤ) * signedStirlingFirst m (k + 1) := by
  unfold signedStirlingFirst
  rw [Nat.stirlingFirst_succ_succ, Nat.succ_sub_succ]
  rcases eq_or_lt_of_le hkm with rfl | hlt
  · rw [Nat.stirlingFirst_eq_zero_of_lt (Nat.lt_succ_self k)]
    simp
  · rw [show m - k = (m - (k + 1)) + 1 by omega, pow_succ]
    push_cast
    ring

private theorem X_pow_eq_sum_stirlingSecond_descPochhammer (R : Type u) [CommRing R] (n : ℕ) :
    (Polynomial.X : Polynomial R) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (Nat.stirlingSecond n k : R) * descPochhammer R k := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, Finset.sum_mul]
    have hrew : ∑ k ∈ Finset.range (m + 1),
          Polynomial.C (Nat.stirlingSecond m k : R) * descPochhammer R k * Polynomial.X =
        (∑ k ∈ Finset.range (m + 1),
          Polynomial.C (Nat.stirlingSecond m k : R) * descPochhammer R (k + 1)) +
        ∑ k ∈ Finset.range (m + 1),
          Polynomial.C ((k * Nat.stirlingSecond m k : ℕ) : R) * descPochhammer R k := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hX : descPochhammer R k * Polynomial.X =
          descPochhammer R (k + 1) + Polynomial.C (k : R) * descPochhammer R k := by
        rw [descPochhammer_succ_right, mul_sub, ← Polynomial.C_eq_natCast]
        ring
      rw [mul_assoc, hX, mul_add, Nat.cast_mul, map_mul]
      ring
    have hshift : ∑ k ∈ Finset.range (m + 1),
        Polynomial.C ((k * Nat.stirlingSecond m k : ℕ) : R) * descPochhammer R k =
        ∑ k ∈ Finset.range (m + 1),
          Polynomial.C (((k + 1) * Nat.stirlingSecond m (k + 1) : ℕ) : R) *
            descPochhammer R (k + 1) :=
      sum_range_shift_of_zero_endpoints _ m (by simp)
        (by simp [Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self m)])
    rw [hrew, hshift, ← Finset.sum_add_distrib]
    conv_rhs =>
      rw [Finset.sum_range_succ', Nat.stirlingSecond_succ_zero, Nat.cast_zero, map_zero,
        zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.stirlingSecond_succ_succ, Nat.cast_add, map_add]
    ring

/-- All-`CommRing` Stirling polynomial basis identities directly on Mathlib's `ascPochhammer` and
`descPochhammer`: rising factorial in the monomial basis, falling factorial in the monomial basis,
and `X ^ n` in the falling factorial basis. -/
theorem stirling_pochhammer_expansions (R : Type u) [CommRing R] (n : ℕ) :
    ascPochhammer R n =
      (∑ k ∈ Finset.range (n + 1),
        Polynomial.C (Nat.stirlingFirst n k : R) * Polynomial.X ^ k) ∧
    descPochhammer R n =
      (∑ k ∈ Finset.range (n + 1),
        Polynomial.C (signedStirlingFirst n k : R) * Polynomial.X ^ k) ∧
    (Polynomial.X : Polynomial R) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (Nat.stirlingSecond n k : R) * descPochhammer R k := by
  refine ⟨?_, ?_, X_pow_eq_sum_stirlingSecond_descPochhammer R n⟩
  · exact pochhammer_monomial_expansion (ascPochhammer R) (fun m k => (Nat.stirlingFirst m k : R))
      1 (by simp) (fun m => by rw [ascPochhammer_succ_right, one_mul, Polynomial.C_eq_natCast])
      (by simp) (fun m => by simp [Nat.stirlingFirst_succ_zero])
      (fun m k hlt => by simp [Nat.stirlingFirst_eq_zero_of_lt hlt])
      (fun m k _ => by
        rw [Nat.stirlingFirst_succ_succ, Nat.cast_add, Nat.cast_mul]
        ring) n
  · exact pochhammer_monomial_expansion (descPochhammer R)
      (fun m k => (signedStirlingFirst m k : R)) (-1) (by simp)
      (fun m => by
        rw [descPochhammer_succ_right, neg_one_mul, map_neg, Polynomial.C_eq_natCast,
          sub_eq_add_neg])
      (by simp [signedStirlingFirst]) (fun m => by simp [signedStirlingFirst])
      (fun m k hlt => by simp [signedStirlingFirst, Nat.stirlingFirst_eq_zero_of_lt hlt])
      (fun m k hkm => by
        rw [signedStirlingFirst_succ_succ hkm, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
        ring) n

private theorem descPochhammer_linear_indep_int :
    ∀ (N : ℕ) (c : ℕ → ℤ),
      (∑ m ∈ Finset.range (N + 1), Polynomial.C (c m) * descPochhammer ℤ m = 0) →
      ∀ m ≤ N, c m = 0 := by
  intro N
  induction N with
  | zero =>
    intro c hc m hm
    obtain rfl : m = 0 := by omega
    simpa using congrArg (fun p : Polynomial ℤ => p.coeff 0) hc
  | succ N ih =>
    intro c hc m hm
    have htop : c (N + 1) = 0 := by
      have hcoeff := congrArg (fun p : Polynomial ℤ => p.coeff (N + 1)) hc
      rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff, Finset.sum_range_succ] at hcoeff
      have hrest : ∑ x ∈ Finset.range (N + 1),
          (Polynomial.C (c x) * descPochhammer ℤ x).coeff (N + 1) = 0 :=
        Finset.sum_eq_zero fun x hx => by
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt (by
            rw [descPochhammer_natDegree]
            exact Finset.mem_range.mp hx), mul_zero]
      have hlead : (descPochhammer ℤ (N + 1)).coeff (N + 1) = 1 := by
        simpa only [Polynomial.Monic.def, Polynomial.leadingCoeff, descPochhammer_natDegree] using
          monic_descPochhammer ℤ (N + 1)
      rw [hrest, zero_add, Polynomial.coeff_C_mul, hlead, mul_one] at hcoeff
      exact hcoeff
    rcases eq_or_lt_of_le hm with rfl | hlt
    · exact htop
    · rw [Finset.sum_range_succ, htop, map_zero, zero_mul, add_zero] at hc
      exact ih c hc m (Nat.lt_succ_iff.mp hlt)

/-- Exact two-sided inverse-matrix duality between `signedStirlingFirst` and
`Nat.stirlingSecond`. -/
theorem stirling_matrix_inversion {n m N : ℕ} (hn : n ≤ N) (hm : m ≤ N) :
    (∑ k ∈ Finset.range (N + 1), signedStirlingFirst n k * (Nat.stirlingSecond k m : ℤ) =
      if n = m then 1 else 0) ∧
    (∑ k ∈ Finset.range (N + 1), (Nat.stirlingSecond n k : ℤ) * signedStirlingFirst k m =
      if n = m then 1 else 0) := by
  have hdesc {k : ℕ} (hk : k ≤ N) : descPochhammer ℤ k =
      ∑ j ∈ Finset.range (N + 1), Polynomial.C (signedStirlingFirst k j) * Polynomial.X ^ j :=
    (stirling_pochhammer_expansions ℤ k).2.1.trans (sum_range_pad hk fun j hj => by
      simp [signedStirlingFirst, Nat.stirlingFirst_eq_zero_of_lt hj])
  have hpow {k : ℕ} (hk : k ≤ N) : (Polynomial.X : Polynomial ℤ) ^ k =
      ∑ j ∈ Finset.range (N + 1), Polynomial.C (Nat.stirlingSecond k j : ℤ) * descPochhammer ℤ j :=
    (stirling_pochhammer_expansions ℤ k).2.2.trans (sum_range_pad hk fun j hj => by
      simp [Nat.stirlingSecond_eq_zero_of_lt hj])
  constructor
  · have hsub : descPochhammer ℤ n =
        ∑ j ∈ Finset.range (N + 1),
          Polynomial.C (∑ k ∈ Finset.range (N + 1),
            signedStirlingFirst n k * (Nat.stirlingSecond k j : ℤ)) * descPochhammer ℤ j := by
      rw [hdesc hn, Finset.sum_congr rfl fun k hk => by
        rw [hpow (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]]
      sum_ring [map_sum, map_mul]
    have hdelta : descPochhammer ℤ n =
        ∑ j ∈ Finset.range (N + 1),
          Polynomial.C (if n = j then (1 : ℤ) else 0) * descPochhammer ℤ j := by
      rw [Finset.sum_eq_single n (fun j _ hjn => by simp [Ne.symm hjn])
        (fun h => absurd (Finset.mem_range.mpr (by omega)) h)]
      simp
    have hdiff : ∑ j ∈ Finset.range (N + 1),
        Polynomial.C ((∑ k ∈ Finset.range (N + 1),
            signedStirlingFirst n k * (Nat.stirlingSecond k j : ℤ)) -
          (if n = j then (1 : ℤ) else 0)) * descPochhammer ℤ j = 0 := by
      simp_rw [map_sub, sub_mul, Finset.sum_sub_distrib]
      rw [← hsub, ← hdelta, sub_self]
    exact sub_eq_zero.mp (descPochhammer_linear_indep_int N _ hdiff m hm)
  · have hsub : (Polynomial.X : Polynomial ℤ) ^ n =
        ∑ j ∈ Finset.range (N + 1),
          Polynomial.C (∑ k ∈ Finset.range (N + 1),
            (Nat.stirlingSecond n k : ℤ) * signedStirlingFirst k j) * Polynomial.X ^ j := by
      rw [hpow hn, Finset.sum_congr rfl fun k hk => by
        rw [hdesc (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]]
      sum_ring [map_sum, map_mul]
    have hcoeff := congrArg (fun p : Polynomial ℤ => p.coeff m) hsub
    rw [Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff, Finset.sum_eq_single m
      (fun j _ hjm => by
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (fun h => hjm h.symm),
          mul_zero])
      (fun h => absurd (Finset.mem_range.mpr (by omega)) h),
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one] at hcoeff
    rw [← hcoeff]
    by_cases hnm : n = m <;> simp [hnm, eq_comm]

private theorem logConcave_cross_le {a : ℕ → ℕ} {n : ℕ}
    (h0 : a 0 = 0) (hgt : ∀ j, n < j → a j = 0)
    (hlc : ∀ j, 1 ≤ j → j ≤ n → a (j - 1) * a (j + 1) < a j ^ 2)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n + 1) :
    a (k - 2) * a (k + 1) ≤ a (k - 1) * a k := by
  by_cases hk2 : k ≤ 1
  · obtain rfl : k = 1 := by omega
    simp [h0]
  · by_cases hkn1 : k = n + 1
    · subst hkn1
      rw [hgt (n + 2) (by omega), mul_zero]
      exact Nat.zero_le _
    · have h1 := hlc (k - 1) (by omega) (by omega)
      have h2 := hlc k (by omega) (by omega)
      rw [show k - 1 - 1 = k - 2 by omega, show k - 1 + 1 = k by omega] at h1
      have hmul : a (k - 2) * a (k + 1) * (a (k - 1) * a k) <
          (a (k - 1) * a k) * (a (k - 1) * a k) := by
        calc a (k - 2) * a (k + 1) * (a (k - 1) * a k)
            = (a (k - 2) * a k) * (a (k - 1) * a (k + 1)) := by ring
          _ < a (k - 1) ^ 2 * a k ^ 2 := Nat.mul_lt_mul_of_lt_of_lt h1 h2
          _ = (a (k - 1) * a k) * (a (k - 1) * a k) := by ring
      exact le_of_lt (Nat.lt_of_mul_lt_mul_right hmul)

private theorem logConcave_rec_step {a b w : ℕ → ℕ} {N k : ℕ} {c2 c3 extra : ℤ}
    (h0 : a 0 = 0) (hb0 : b 0 = 0) (hgt : ∀ j, N < j → a j = 0)
    (hlc : ∀ j, 1 ≤ j → j ≤ N → a (j - 1) * a (j + 1) < a j ^ 2)
    (hrec : ∀ j, 1 ≤ j → b j = a (j - 1) + w j * a j)
    (hN1 : 1 ≤ N) (hk1 : 1 ≤ k) (hkn : k ≤ N + 1)
    (hc2 : 0 < c2) (hc3 : 0 ≤ c3) (he : 0 ≤ extra)
    (hdiff :
      ((a (k - 1) : ℤ) + (w k : ℤ) * (a k : ℤ)) ^ 2 -
        ((a (k - 2) : ℤ) + (w (k - 1) : ℤ) * (a (k - 1) : ℤ)) *
          ((a k : ℤ) + (w (k + 1) : ℤ) * (a (k + 1) : ℤ)) =
      ((a (k - 1) : ℤ) ^ 2 - (a (k - 2) : ℤ) * (a k : ℤ)) +
      c2 * ((a k : ℤ) ^ 2 - (a (k - 1) : ℤ) * (a (k + 1) : ℤ)) + extra +
      c3 * ((a (k - 1) : ℤ) * (a k : ℤ) - (a (k - 2) : ℤ) * (a (k + 1) : ℤ))) :
    b (k - 1) * b (k + 1) < b k ^ 2 := by
  have hprev_b : b (k - 1) = a (k - 2) + w (k - 1) * a (k - 1) := by
    by_cases hk : k = 1
    · subst hk
      simp [h0, hb0]
    · rw [hrec (k - 1) (by omega), show k - 1 - 1 = k - 2 by omega]
  rw [hprev_b, hrec k hk1, hrec (k + 1) (by omega), Nat.succ_sub_one]
  have hcross := logConcave_cross_le h0 hgt hlc k hk1 hkn
  have hprev : a (k - 2) * a k ≤ a (k - 1) ^ 2 := by
    by_cases hk : k = 1
    · subst hk
      simp [h0]
    · have h := hlc (k - 1) (by omega) (by omega)
      rw [show k - 1 - 1 = k - 2 by omega, show k - 1 + 1 = k by omega] at h
      exact h.le
  have hcur : a (k - 1) * a (k + 1) ≤ a k ^ 2 := by
    by_cases hkn1 : k = N + 1
    · subst hkn1
      rw [hgt (N + 2) (by omega), mul_zero]
      exact Nat.zero_le _
    · exact (hlc k hk1 (by omega)).le
  have hstrict : a (k - 2) * a k < a (k - 1) ^ 2 ∨ a (k - 1) * a (k + 1) < a k ^ 2 := by
    by_cases hkn1 : k = N + 1
    · subst hkn1
      exact Or.inl (by
        simpa [show N + 1 - 2 = N - 1 by omega, show N + 1 - 1 = N by omega] using hlc N hN1 le_rfl)
    · exact Or.inr (hlc k hk1 (by omega))
  zify at hcross hprev hcur hstrict ⊢
  have hmul3 : 0 ≤ c3 * ((a (k - 1) : ℤ) * (a k : ℤ) - (a (k - 2) : ℤ) * (a (k + 1) : ℤ)) :=
    mul_nonneg hc3 (by linarith)
  rcases hstrict with h | h
  · have hmul2 : 0 ≤ c2 * ((a k : ℤ) ^ 2 - (a (k - 1) : ℤ) * (a (k + 1) : ℤ)) :=
      mul_nonneg hc2.le (by linarith)
    linarith
  · have hmul2 : 0 < c2 * ((a k : ℤ) ^ 2 - (a (k - 1) : ℤ) * (a (k + 1) : ℤ)) :=
      mul_pos hc2 (by linarith)
    linarith

/-- **Lieb's strict log-concavity theorem (1968):** both `Nat.stirlingFirst n` and
`Nat.stirlingSecond n` are strictly log-concave across all `1 ≤ k ≤ n` (elementary `ℕ`/`ℤ` proof,
zero `Real` and zero Rolle's theorem). -/
theorem stirling_strict_logConcave {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    Nat.stirlingFirst n (k - 1) * Nat.stirlingFirst n (k + 1) < Nat.stirlingFirst n k ^ 2 ∧
    Nat.stirlingSecond n (k - 1) * Nat.stirlingSecond n (k + 1) < Nat.stirlingSecond n k ^ 2 := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      obtain rfl : k = 1 := by omega
      decide
    | succ m =>
      set N := m + 1
      refine ⟨logConcave_rec_step (w := fun _ => N) (c2 := (N : ℤ) ^ 2) (c3 := (N : ℤ)) (extra := 0)
        (Nat.stirlingFirst_succ_zero m) (Nat.stirlingFirst_succ_zero N)
        (fun _ hj => Nat.stirlingFirst_eq_zero_of_lt hj) (fun _ h1 hN => (ih h1 hN).left)
        (fun j hj => by rw [Nat.stirlingFirst_succ_left N j (by omega), add_comm])
        (by omega) hk1 hkn (by positivity) (by omega) le_rfl (by ring),
        logConcave_rec_step (w := fun j => j) (c2 := (k : ℤ) ^ 2) (c3 := (k : ℤ) + 1)
          (extra := (Nat.stirlingSecond N (k - 1) : ℤ) * (Nat.stirlingSecond N (k + 1) : ℤ))
          (Nat.stirlingSecond_succ_zero m) (Nat.stirlingSecond_succ_zero N)
          (fun _ hj => Nat.stirlingSecond_eq_zero_of_lt hj) (fun _ h1 hN => (ih h1 hN).right)
          (fun j hj => by rw [Nat.stirlingSecond_succ_left N j (by omega), add_comm])
          (by omega) hk1 hkn (by positivity) (by omega)
          (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by
            zify [hk1]
            ring)⟩

end Cslib.Combinatorics.StirlingBellBernoulli
