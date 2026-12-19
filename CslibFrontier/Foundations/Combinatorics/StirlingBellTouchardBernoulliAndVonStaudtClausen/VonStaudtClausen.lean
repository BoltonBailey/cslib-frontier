/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.StirlingBellTouchardBernoulliAndVonStaudtClausen.Bernoulli
public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Defs
public import Mathlib.Order.Interval.Finset.Nat

import CslibFrontier.Foundations.Combinatorics.StirlingBellTouchardBernoulliAndVonStaudtClausen.StirlingAlgebra
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The von Staudt–Clausen theorem (1840)

Proves the von Staudt–Clausen theorem for `bernoulliQ (2 * k)` (`k ≥ 1`) with zero `Real`,
`Complex`, or `p`-adic imports:

* `vonStaudtPrimes`: the finite set `{p ∈ [2, m + 1] | p.Prime ∧ (p - 1) ∣ m}`.
* `von_staudt_clausen`: `bernoulliQ (2 * k) + ∑ p ∈ vonStaudtPrimes (2 * k), (p : ℚ)⁻¹ ∈ ℤ`, and
  `(bernoulliQ (2 * k)).den = ∏ p ∈ vonStaudtPrimes (2 * k), p` (squarefree and divisible by `6`).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.StirlingBellBernoulli

open scoped BigOperators

/-- The von Staudt–Clausen prime set `{p ∈ [2, m + 1] | p prime ∧ (p - 1) ∣ m}`. -/
@[expose] def vonStaudtPrimes (m : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (m + 1)).filter fun p => p.Prime ∧ (p - 1) ∣ m

private theorem mul_dvd_factorial_of_lt {x y N : ℕ} (hx : 1 ≤ x) (hxy : x < y) (hy : y ≤ N) :
    x * y ∣ N.factorial := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [Nat.factorial_succ]
    rcases eq_or_lt_of_le hy with rfl | hlt
    · rw [mul_comm]
      exact mul_dvd_mul_left (N + 1) (Nat.dvd_factorial hx (by omega))
    · exact dvd_mul_of_dvd_right (ih (Nat.lt_succ_iff.mp hlt)) _

private theorem composite_dvd_factorial_pred {m : ℕ} (hm2 : 2 ≤ m) (hcomp : ¬ m.Prime)
    (hm4 : m ≠ 4) : m ∣ (m - 1).factorial := by
  set a := m.minFac
  have ha_prime : a.Prime := Nat.minFac_prime (by omega)
  have ha_dvd : a ∣ m := Nat.minFac_dvd m
  set b := m / a
  have hab : a * b = m := Nat.mul_div_cancel' ha_dvd
  have ha_ge2 : 2 ≤ a := ha_prime.two_le
  have hb_ge2 : 2 ≤ b := by
    have hbpos : 0 < b := Nat.div_pos (Nat.le_of_dvd (by omega) ha_dvd) ha_prime.pos
    by_contra hlt
    rw [show b = 1 by omega, mul_one] at hab
    exact hcomp (hab ▸ ha_prime)
  have ha_le_b : a ≤ b := by
    have hsq : a ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hcomp
    nlinarith
  rcases eq_or_lt_of_le ha_le_b with heq | hlt
  · have hm_eq : m = a * a := by rw [← hab, ← heq]
    have ha3 : 3 ≤ a := by
      by_contra hlt3
      have ha2 : a = 2 := by omega
      rw [ha2] at hm_eq
      omega
    have h2a_le : 2 * a ≤ a * a - 1 := by
      have : 2 * a + 1 ≤ a * a := by nlinarith
      omega
    exact hm_eq ▸ dvd_trans ⟨2, by ring⟩
      (mul_dvd_factorial_of_lt (by omega : 1 ≤ a) (by omega : a < 2 * a) h2a_le)
  · have hb_le : b ≤ a * b - 1 := by
      have : b + 1 ≤ a * b := by nlinarith
      omega
    exact hab ▸ mul_dvd_factorial_of_lt (by omega : 1 ≤ a) hlt hb_le

private theorem choose_prime_sub_one_zmod {p : ℕ} [hp : Fact p.Prime] (j : ℕ) (hj : j ≤ p - 1) :
    ((p - 1).choose j : ZMod p) = (-1 : ZMod p) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hZ := congrArg (Nat.cast (R := ZMod p)) (Nat.choose_succ_right_eq (p - 1) j)
    push_cast at hZ
    rw [ih (by omega)] at hZ
    have hsubZ : ((p - 1 - j : ℕ) : ZMod p) = -((j : ZMod p) + 1) := by
      have hcast := congrArg (Nat.cast (R := ZMod p)) (show (p - 1 - j) + (j + 1) = p by omega)
      push_cast at hcast
      rw [ZMod.natCast_self] at hcast
      exact eq_neg_of_add_eq_zero_left hcast
    have hne : ((j : ZMod p) + 1) ≠ 0 := by
      rw [← Nat.cast_succ]
      intro h0
      have := Nat.le_of_dvd (Nat.succ_pos j) ((ZMod.natCast_eq_zero_iff (j + 1) p).mp h0)
      omega
    refine mul_right_cancel₀ hne ?_
    rw [hsubZ] at hZ
    rw [hZ, pow_succ]
    ring

private theorem prime_dvd_prod_primes_mem {q : ℕ} {S : Finset ℕ} (hq : q.Prime)
    (hS : ∀ p ∈ S, p.Prime) (h : q ∣ ∏ p ∈ S, p) : q ∈ S := by
  obtain ⟨p, hpS, hp⟩ := hq.prime.exists_mem_finset_dvd h
  rwa [(Nat.prime_dvd_prime_iff_eq hq (hS p hpS)).mp hp]

private theorem vsc_prime_term_mod {k r : ℕ} (hk : 1 ≤ k) (hp : (r + 1).Prime) :
    (((-1 : ℤ) ^ r * ((r.factorial * Nat.stirlingSecond (2 * k) r : ℕ) : ℤ) : ℤ) : ZMod (r + 1)) =
      if r ∣ 2 * k then (-1 : ZMod (r + 1)) else 0 := by
  have : Fact (r + 1).Prime := ⟨hp⟩
  set p := r + 1
  have hr_eq : r = p - 1 := by omega
  rw [factorial_mul_stirlingSecond_eq_alternating_sum (2 * k) r]
  push_cast
  rw [Finset.mul_sum]
  have hcongr : ∑ j ∈ Finset.range p,
      (-1 : ZMod p) ^ r *
        ((-1 : ZMod p) ^ (r - j) * (r.choose j : ZMod p) * (j : ZMod p) ^ (2 * k)) =
      ∑ j ∈ Finset.range p, (j : ZMod p) ^ (2 * k) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjr : j ≤ p - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [hr_eq, choose_prime_sub_one_zmod j hjr]
    have hpow : (-1 : ZMod p) ^ (p - 1) * (-1 : ZMod p) ^ (p - 1 - j) * (-1 : ZMod p) ^ j = 1 := by
      rw [← pow_add, ← pow_add, show p - 1 + (p - 1 - j) + j = 2 * (p - 1) by omega,
        pow_mul, neg_one_sq, one_pow]
    linear_combination (j : ZMod p) ^ (2 * k) * hpow
  have hsum_zmod : ∑ j ∈ Finset.range p, (j : ZMod p) ^ (2 * k) = ∑ x : ZMod p, x ^ (2 * k) := by
    have h1 : ∑ j ∈ Finset.range (r + 1), (j : ZMod (r + 1)) ^ (2 * k) =
        ∑ x : ZMod (r + 1), (x.val : ZMod (r + 1)) ^ (2 * k) :=
      (Fin.sum_univ_eq_sum_range (fun j => (j : ZMod (r + 1)) ^ (2 * k)) (r + 1)).symm
    exact h1.trans (Finset.sum_congr rfl fun x _ => by rw [ZMod.natCast_zmod_val])
  rw [hcongr, hsum_zmod, FiniteField.sum_pow_of_ne_zero (ZMod p) (2 * k) (by omega), ZMod.card,
    ← hr_eq]

private theorem four_dvd_six_mul_stirlingSecond_even {k : ℕ} (hk : 1 ≤ k) :
    (4 : ℤ) ∣ ((Nat.factorial 3 * Nat.stirlingSecond (2 * k) 3 : ℕ) : ℤ) := by
  rw [factorial_mul_stirlingSecond_eq_alternating_sum (2 * k) 3,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h9mod : (4 : ℤ) ∣ (9 : ℤ) ^ k - 1 :=
    dvd_trans (by decide : (4 : ℤ) ∣ 9 - 1)
      (by simpa [one_pow] using sub_dvd_pow_sub_pow (9 : ℤ) 1 k)
  have hval : (-1 : ℤ) ^ (3 - 0) * (Nat.choose 3 0 : ℤ) * ((0 : ℕ) : ℤ) ^ (2 * k) +
      (-1 : ℤ) ^ (3 - 1) * (Nat.choose 3 1 : ℤ) * ((1 : ℕ) : ℤ) ^ (2 * k) +
      (-1 : ℤ) ^ (3 - 2) * (Nat.choose 3 2 : ℤ) * ((2 : ℕ) : ℤ) ^ (2 * k) +
      (-1 : ℤ) ^ (3 - 3) * (Nat.choose 3 3 : ℤ) * ((3 : ℕ) : ℤ) ^ (2 * k) =
      ((9 : ℤ) ^ k - 1) - 3 * (4 : ℤ) ^ k + 4 := by
    push_cast
    rw [zero_pow (by omega), one_pow, pow_mul, pow_mul]
    norm_num
    ring
  rw [hval]
  exact dvd_add
    (dvd_sub h9mod (dvd_mul_of_dvd_right (dvd_pow_self (4 : ℤ) (by omega)) 3)) (dvd_refl 4)

private theorem exists_int_of_zmod_eq_zero {p : ℕ} (hp : p.Prime) {m : ℤ} (hm : (m : ZMod p) = 0) :
    ∃ z : ℤ, (m : ℚ) / (p : ℚ) = (z : ℚ) := by
  obtain ⟨z, hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd m p).mp hm
  have hpne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hzQ : (m : ℚ) = (p : ℚ) * (z : ℚ) := by exact_mod_cast hz
  exact ⟨z, by rw [hzQ, mul_div_cancel_left₀ _ hpne]⟩

private theorem vsc_term_int {k r : ℕ} (hk : 1 ≤ k) (hr : r ∈ Finset.range (2 * k + 1)) :
    ∃ z : ℤ,
      (-1 : ℚ) ^ r * (r.factorial : ℚ) * (Nat.stirlingSecond (2 * k) r : ℚ) /
          ((r + 1 : ℕ) : ℚ) +
        (if r + 1 ∈ vonStaudtPrimes (2 * k) then ((r + 1 : ℕ) : ℚ)⁻¹ else 0) = (z : ℚ) := by
  have hr_le : r ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  by_cases hr0 : r = 0
  · subst hr0
    have hnot : (1 : ℕ) ∉ vonStaudtPrimes (2 * k) := by simp [vonStaudtPrimes]
    have hs0 : Nat.stirlingSecond (2 * k) 0 = 0 := by
      rw [show 2 * k = (2 * k - 1) + 1 by omega, Nat.stirlingSecond_succ_zero]
    exact ⟨0, by simp [hnot, hs0]⟩
  · by_cases hp : (r + 1).Prime
    · have hmem_iff : r + 1 ∈ vonStaudtPrimes (2 * k) ↔ r ∣ 2 * k := by
        simp only [vonStaudtPrimes, Finset.mem_filter, Finset.mem_Icc, Nat.add_sub_cancel]
        exact ⟨fun h => h.right.right, fun hd => ⟨⟨hp.two_le, by omega⟩, hp, hd⟩⟩
      set c : ℤ := if r ∣ 2 * k then 1 else 0
      have hmod0 :
          (((-1 : ℤ) ^ r * ((r.factorial * Nat.stirlingSecond (2 * k) r : ℕ) : ℤ) + c : ℤ) :
            ZMod (r + 1)) = 0 := by
        rw [Int.cast_add, vsc_prime_term_mod hk hp]
        dsimp only [c]
        split_ifs <;> simp
      obtain ⟨z, hz⟩ := exists_int_of_zmod_eq_zero hp hmod0
      refine ⟨z, ?_⟩
      simp only [hmem_iff]
      dsimp only [c] at hz
      split_ifs at hz ⊢
      · push_cast at hz ⊢
        rw [← hz]
        ring
      · push_cast at hz ⊢
        rw [← hz]
        ring
    · have hnot : r + 1 ∉ vonStaudtPrimes (2 * k) := fun h => hp (Finset.mem_filter.mp h).right.left
      simp only [hnot, ↓reduceIte, add_zero]
      by_cases hr3 : r = 3
      · subst hr3
        obtain ⟨q, hq⟩ := four_dvd_six_mul_stirlingSecond_even hk
        have hqQ : ((Nat.factorial 3 * Nat.stirlingSecond (2 * k) 3 : ℕ) : ℚ) = 4 * (q : ℚ) := by
          exact_mod_cast hq
        push_cast at hqQ
        refine ⟨-q, ?_⟩
        norm_num
        linarith
      · obtain ⟨q, hq⟩ := composite_dvd_factorial_pred (by omega) hp (by omega)
        have hqQ : (r.factorial : ℚ) = ((r + 1 : ℕ) : ℚ) * (q : ℚ) := by exact_mod_cast hq
        have hne : ((r + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        refine ⟨(-1 : ℤ) ^ r * (q : ℤ) * (Nat.stirlingSecond (2 * k) r : ℤ), ?_⟩
        rw [hqQ]
        push_cast
        field_simp [hne]

private theorem vsc_den_eq_prod {S : Finset ℕ} {q : ℚ} {Z : ℤ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hP_sqf : Squarefree (∏ p ∈ S, p))
    (hsum : q + ∑ p ∈ S, (p : ℚ)⁻¹ = (Z : ℚ)) :
    q.den = ∏ p ∈ S, p := by
  set P := ∏ p ∈ S, p
  have hP_pos : 0 < P := Finset.prod_pos fun p hp => (hS_prime p hp).pos
  set N : ℤ := (P : ℤ) * Z - ∑ p ∈ S, ((P / p : ℕ) : ℤ)
  have hq : q = (N : ℚ) / (P : ℚ) := by
    have hPne : (P : ℚ) ≠ 0 := by positivity
    have h2 : (P : ℚ) * ∑ p ∈ S, (p : ℚ)⁻¹ = ∑ p ∈ S, ((P / p : ℕ) : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hS_prime p hp).ne_zero
      rw [mul_inv_eq_iff_eq_mul₀ hpne, ← Nat.cast_mul,
        Nat.div_mul_cancel (Finset.dvd_prod_of_mem (fun x => x) hp)]
    rw [eq_div_iff hPne, show q = (Z : ℚ) - ∑ p ∈ S, (p : ℚ)⁻¹ by linarith, sub_mul,
      mul_comm (∑ p ∈ S, (p : ℚ)⁻¹), h2]
    dsimp only [N]
    rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_sum]
    simp only [Int.cast_natCast]
    ring
  have hcop : Nat.Coprime N.natAbs P := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    set r := (Nat.gcd N.natAbs P).minFac
    have hr_prime : r.Prime := Nat.minFac_prime hne1
    have hr_dvd_N : (r : ℤ) ∣ N :=
      Int.natCast_dvd.mpr ((Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _))
    have hr_dvd_P : r ∣ P := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
    have hrS : r ∈ S := prime_dvd_prod_primes_mem hr_prime hS_prime hr_dvd_P
    have hr_dvd_sum : (r : ℤ) ∣ ∑ p ∈ S, ((P / p : ℕ) : ℤ) := by
      have h := dvd_sub (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hr_dvd_P) Z) hr_dvd_N
      simpa [N] using h
    rw [← Finset.add_sum_erase S (fun p => ((P / p : ℕ) : ℤ)) hrS] at hr_dvd_sum
    have hr_dvd_rest : (r : ℤ) ∣ ∑ p ∈ S.erase r, ((P / p : ℕ) : ℤ) :=
      Finset.dvd_sum fun p hpEr => by
        obtain ⟨hp_ne, hpS'⟩ := Finset.mem_erase.mp hpEr
        have hP_eq : P / p = ∏ t ∈ S.erase p, t :=
          Nat.div_eq_of_eq_mul_left (hS_prime p hpS').pos (Finset.prod_erase_mul S id hpS').symm
        exact Int.natCast_dvd_natCast.mpr
          (hP_eq ▸ Finset.dvd_prod_of_mem id (Finset.mem_erase.mpr ⟨hp_ne.symm, hrS⟩))
    have hr_dvd_self : r ∣ P / r :=
      Int.natCast_dvd_natCast.mp ((dvd_add_left hr_dvd_rest).mp hr_dvd_sum)
    have hrr : r * r ∣ P := by
      have := mul_dvd_mul_left r hr_dvd_self
      rwa [Nat.mul_div_cancel' hr_dvd_P] at this
    exact (Nat.squarefree_iff_prime_squarefree.mp hP_sqf) r hr_prime hrr
  exact_mod_cast (by
    rw [hq, ← Int.cast_natCast P]
    exact Rat.den_div_eq_of_coprime (Int.natCast_pos.mpr hP_pos) (by simpa using hcop) :
    (q.den : ℤ) = (P : ℤ))

/-- **C. von Staudt and T. Clausen's theorem (1840):** for every `k ≥ 1`,
`bernoulliQ (2 * k) + ∑_{p prime, (p - 1) ∣ 2 k} 1 / p ∈ ℤ`, and `(bernoulliQ (2 * k)).den`
equals `∏ p ∈ vonStaudtPrimes (2 * k), p` (squarefree and divisible by `6`). -/
theorem von_staudt_clausen {k : ℕ} (hk : 1 ≤ k) :
    (∃ z : ℤ,
      bernoulliQ (2 * k) + (∑ p ∈ vonStaudtPrimes (2 * k), (p : ℚ)⁻¹) = (z : ℚ)) ∧
    (bernoulliQ (2 * k)).den = ∏ p ∈ vonStaudtPrimes (2 * k), p ∧
    Squarefree (bernoulliQ (2 * k)).den ∧
    6 ∣ (bernoulliQ (2 * k)).den := by
  choose zf hzf using (fun r hr => vsc_term_int hk hr :
    ∀ r ∈ Finset.range (2 * k + 1), _)
  set Z : ℤ := ∑ r ∈ (Finset.range (2 * k + 1)).attach, zf r.val r.property
  have hsum_vsc : bernoulliQ (2 * k) + (∑ p ∈ vonStaudtPrimes (2 * k), (p : ℚ)⁻¹) = (Z : ℚ) := by
    have hsum_eq : ∑ r ∈ Finset.range (2 * k + 1),
        (if r + 1 ∈ vonStaudtPrimes (2 * k) then ((r + 1 : ℕ) : ℚ)⁻¹ else 0) =
        ∑ p ∈ vonStaudtPrimes (2 * k), (p : ℚ)⁻¹ := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun r _ => r + 1) (fun _ hr => (Finset.mem_filter.mp hr).right)
        (fun _ _ _ _ h => by omega) (fun p hp => ?_) (fun _ _ => rfl)
      have hp_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).left
      refine ⟨p - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
      rwa [Nat.sub_add_cancel (by omega)]
    rw [bernoulliQ_eq_sum_stirlingSecond (2 * k), ← hsum_eq, ← Finset.sum_add_distrib,
      ← Finset.sum_attach (s := Finset.range (2 * k + 1))]
    dsimp only [Z]
    rw [Int.cast_sum]
    exact Finset.sum_congr rfl fun r _ => hzf r.val r.property
  set S := vonStaudtPrimes (2 * k)
  set P := ∏ p ∈ S, p
  have hS_prime : ∀ p ∈ S, p.Prime := fun _ hp => (Finset.mem_filter.mp hp).right.left
  have hP_sqf : Squarefree P := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hqp hqq
    have hq_mem : q ∈ S :=
      prime_dvd_prod_primes_mem hqp hS_prime (dvd_trans (dvd_mul_right q q) hqq)
    rw [show P = q * ∏ p ∈ S.erase q, p from (Finset.mul_prod_erase S id hq_mem).symm] at hqq
    exact Finset.notMem_erase q S (prime_dvd_prod_primes_mem hqp
      (fun p hp => hS_prime p (Finset.mem_erase.mp hp).right)
      ((Nat.mul_dvd_mul_iff_left hqp.pos).mp hqq))
  have h6_dvd : 6 ∣ P :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3)
      (Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, Nat.prime_two, one_dvd _⟩))
      (Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.prime_three, ⟨k, rfl⟩⟩))
  have hden_eq : (bernoulliQ (2 * k)).den = P := vsc_den_eq_prod hS_prime hP_sqf hsum_vsc
  exact ⟨⟨Z, hsum_vsc⟩, hden_eq, hden_eq ▸ hP_sqf, hden_eq ▸ h6_dvd⟩

end Cslib.Combinatorics.StirlingBellBernoulli
