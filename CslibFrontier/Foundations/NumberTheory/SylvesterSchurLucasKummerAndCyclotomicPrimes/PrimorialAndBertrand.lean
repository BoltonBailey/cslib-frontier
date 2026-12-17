/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.NumberTheory.Primorial

import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Three-Term Primorial Bounds, Zero-`Real` Bertrand–Chebyshev, and Ramanujan Primes

Strictly computable (`0` `noncomputable` public declarations), zero-`Real` and zero-`Complex`
(`assert_not_exists Real`, `assert_not_exists Complex`) formalization of elementary prime-counting
and Chebyshev-type bounds built directly atop Mathlib's `primorial`, `Nat.centralBinom`, and
`Nat.factorization_factorial`:

* `primorial_pow_five_lt_and_lt_four_pow`: zero-`Real` three-term Hanson-style
  (`1 / 2 + 1 / 3 + 1 / 6`) primorial bound `primorial n ^ 5 < 432 ^ n`
  (`432 ^ (1 / 5) ≈ 3.366 < 4`) and strict `primorial n < 4 ^ n`, strengthening Mathlib's
  `primorial_le_four_pow` (strictly weaker than D. Hanson's (1972) `primorial n < 3 ^ n`, which is
  not proved here).
* `ramanujan_two_primes_Ioc_iff` and `bertrand_chebyshev_exists_prime`: strictly zero-`Real`
  proof of Bertrand–Chebyshev (1845/1852; Mathlib's `Mathlib.NumberTheory.Bertrand` imports
  `Real`) and S. Ramanujan's (1919) exact two-primes-in-`(n, 2 n]` equivalence (`n = 4 ∨ 6 ≤ n`),
  complementing `CentralBinomPrimes.lean` and `PrimeCounting.lean`.

## Main results

* `Cslib.NumberTheory.SylvesterSchurAndKummer.primorial_pow_five_lt_and_lt_four_pow`:
  three-term Hanson-style `primorial n ^ 5 < 432 ^ n` and strict `primorial n < 4 ^ n` bounds.
* `Cslib.NumberTheory.SylvesterSchurAndKummer.ramanujan_two_primes_Ioc_iff`,
  `Cslib.NumberTheory.SylvesterSchurAndKummer.bertrand_chebyshev_exists_prime`: zero-`Real`
  Ramanujan two-primes equivalence and Bertrand–Chebyshev theorem.

## Implementation notes

The primorial bound uses the three-term factorial quotient
`hansonH n = n! / ((n / 2)! * (n / 3)! * (n / 6)!)`, which is an integer divisible by every prime
in `(n / 6, n]` and grows by at most a factor of `432` per step of `6`. The prime-counting
estimates `card_primes_le_div_three_add_two` and `card_primes_le_four_fifteenths_add_four`,
together with `four_pow_le_four_mul_centralBinom_sq` and the prime-ladder helper
`exists_mem_of_ladder`, are marked `protected` so `SylvesterSchur` can reuse them without
polluting open namespaces.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.NumberTheory.SylvesterSchurAndKummer

open scoped BigOperators

/-! ### Three-term Hanson-style primorial bounds -/

private def hansonH (n : ℕ) : ℕ :=
  n.factorial / ((n / 2).factorial * (n / 3).factorial * (n / 6).factorial)

private theorem hansonH_denom_ne_zero (n : ℕ) :
    (n / 2).factorial * (n / 3).factorial * (n / 6).factorial ≠ 0 :=
  mul_ne_zero (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
    (Nat.factorial_ne_zero _)

private theorem hansonH_denom_factorization {n p : ℕ} (hp : p.Prime) :
    ((n / 2).factorial * (n / 3).factorial * (n / 6).factorial).factorization p =
      ∑ j ∈ Finset.Ico 1 (n + 1), (n / 2 / p ^ j + n / 3 / p ^ j + n / 6 / p ^ j) := by
  have hb : Nat.log p n < n + 1 := Nat.lt_succ_of_le (Nat.log_le_self p n)
  have hlog_le : ∀ d : ℕ, Nat.log p (n / d) < n + 1 := fun d =>
    lt_of_le_of_lt (Nat.log_mono_right (Nat.div_le_self n d)) hb
  rw [Nat.factorization_mul (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero _),
    Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)]
  simp only [add_apply]
  rw [Nat.factorization_factorial hp (hlog_le 2), Nat.factorization_factorial hp (hlog_le 3),
    Nat.factorization_factorial hp (hlog_le 6), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]

private theorem div_two_add_div_three_add_div_six_le (n m : ℕ) :
    n / 2 / m + n / 3 / m + n / 6 / m ≤ n / m := by
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
    mul_comm 2, mul_comm 3, mul_comm 6,
    ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  omega

private theorem hansonH_dvd_factorial (n : ℕ) :
    (n / 2).factorial * (n / 3).factorial * (n / 6).factorial ∣ n.factorial := by
  rw [← Nat.factorization_le_iff_dvd (hansonH_denom_ne_zero n) (Nat.factorial_ne_zero n)]
  intro p
  by_cases hp : p.Prime
  · have hb : Nat.log p n < n + 1 := Nat.lt_succ_of_le (Nat.log_le_self p n)
    rw [hansonH_denom_factorization hp, Nat.factorization_factorial hp hb]
    exact Finset.sum_le_sum fun j _ => div_two_add_div_three_add_div_six_le n (p ^ j)
  · simp only [Nat.factorization_eq_zero_of_not_prime _ hp, le_rfl]

private theorem hansonH_mul_denom (n : ℕ) :
    hansonH n * ((n / 2).factorial * (n / 3).factorial * (n / 6).factorial) = n.factorial :=
  Nat.div_mul_cancel (hansonH_dvd_factorial n)

private theorem hansonH_pos (n : ℕ) : 0 < hansonH n := by
  refine Nat.pos_of_ne_zero fun h0 => ?_
  have hmul := hansonH_mul_denom n
  rw [h0, zero_mul] at hmul
  exact Nat.factorial_ne_zero n hmul.symm

private theorem prime_dvd_hansonH {n p : ℕ} (hp : p.Prime) (h1 : n / 6 < p) (h2 : p ≤ n) :
    p ∣ hansonH n := by
  have hH_ne : hansonH n ≠ 0 := (hansonH_pos n).ne'
  rw [Nat.Prime.dvd_iff_one_le_factorization hp hH_ne]
  have hmul_fac : (hansonH n).factorization p +
      ((n / 2).factorial * (n / 3).factorial * (n / 6).factorial).factorization p =
      n.factorial.factorization p := by
    have := congrArg (fun x : ℕ => x.factorization p) (hansonH_mul_denom n)
    rwa [Nat.factorization_mul hH_ne (hansonH_denom_ne_zero n), add_apply] at this
  have hb : Nat.log p n < n + 1 := Nat.lt_succ_of_le (Nat.log_le_self p n)
  have hlt : ((n / 2).factorial * (n / 3).factorial * (n / 6).factorial).factorization p <
      n.factorial.factorization p := by
    rw [hansonH_denom_factorization hp, Nat.factorization_factorial hp hb]
    refine Finset.sum_lt_sum (fun j _ => div_two_add_div_three_add_div_six_le n (p ^ j))
      ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, ?_⟩
    simp only [pow_one]
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
      mul_comm 2 p, mul_comm 3 p, mul_comm 6 p,
      ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    set q := n / p
    have hq1 : 1 ≤ q := Nat.div_pos h2 hp.pos
    have hq5 : q ≤ 5 := by
      by_contra hgt
      have h6 : p * 6 ≤ n :=
        (Nat.mul_le_mul_left p (show 6 ≤ q by omega)).trans (Nat.mul_div_le n p)
      have := (Nat.le_div_iff_mul_le (by decide : 0 < 6)).mpr h6
      omega
    omega
  omega

private theorem primorial_le_mul_hansonH (n : ℕ) :
    primorial n ≤ primorial (n / 6) * hansonH n := by
  let S := (Finset.range (n + 1)).filter Nat.Prime
  let S₁ := S.filter (fun p => p ≤ n / 6)
  let S₂ := S.filter (fun p => ¬ p ≤ n / 6)
  have hS₁ : S₁ = (Finset.range (n / 6 + 1)).filter Nat.Prime := by
    ext p
    simp only [S₁, S, Finset.mem_filter, Finset.mem_range]
    have hle : n / 6 ≤ n := Nat.div_le_self n 6
    constructor
    · rintro ⟨⟨_, hp⟩, h1⟩
      exact ⟨by omega, hp⟩
    · rintro ⟨h1, hp⟩
      exact ⟨⟨by omega, hp⟩, by omega⟩
  have hsplit : primorial n = primorial (n / 6) * ∏ p ∈ S₂, p := by
    change ∏ p ∈ S, p = (∏ p ∈ (Finset.range (n / 6 + 1)).filter Nat.Prime, p) * ∏ p ∈ S₂, p
    rw [← hS₁, Finset.prod_filter_mul_prod_filter_not S (fun p => p ≤ n / 6)]
  have hdvd_prod : (∏ p ∈ S₂, p) ∣ hansonH n := by
    have haux : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p ∣ hansonH n) → (∏ p ∈ T, p) ∣ hansonH n := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro _
        exact one_dvd _
      | insert a s ha ih =>
        intro hT
        rw [Finset.prod_insert ha]
        have ha' := hT a (Finset.mem_insert_self a s)
        have hs' := ih fun p hp => hT p (Finset.mem_insert_of_mem hp)
        have hcop : Nat.Coprime a (∏ p ∈ s, p) :=
          Nat.Coprime.prod_right fun p hp =>
            (Nat.coprime_primes ha'.left (hT p (Finset.mem_insert_of_mem hp)).left).mpr
              fun heq => ha (heq ▸ hp)
        exact hcop.mul_dvd_of_dvd_of_dvd ha'.right hs'
    refine haux S₂ fun p hp => ?_
    have hp1 := Finset.mem_filter.mp hp
    have hp2 := Finset.mem_filter.mp hp1.left
    have hlt := Finset.mem_range.mp hp2.left
    exact ⟨hp2.right, prime_dvd_hansonH hp2.right (by omega) (by omega)⟩
  rw [hsplit]
  exact Nat.mul_le_mul_left _ (Nat.le_of_dvd (hansonH_pos n) hdvd_prod)

private theorem hansonH_step_le {n c₁ c₂ : ℕ}
    (hpoly : c₁ * ((n + 6) * (n + 5) * (n + 4) * (n + 3) * (n + 2) * (n + 1)) ≤
      432 * c₂ * ((n / 2 + 3) * (n / 2 + 2) * (n / 2 + 1) *
        ((n / 3 + 2) * (n / 3 + 1) * (n / 6 + 1)))) :
    c₁ * hansonH (n + 6) ≤ 432 * c₂ * hansonH n := by
  set a := n / 2
  set b := n / 3
  set t := n / 6
  have ha6 : (n + 6) / 2 = a + 3 := by omega
  have hb6 : (n + 6) / 3 = b + 2 := by omega
  have ht6 : (n + 6) / 6 = t + 1 := by omega
  have hmul1 : hansonH (n + 6) * ((a + 3).factorial * (b + 2).factorial * (t + 1).factorial) =
      (n + 6).factorial := by
    simpa only [ha6, hb6, ht6] using hansonH_mul_denom (n + 6)
  have hmul0 : hansonH n * (a.factorial * b.factorial * t.factorial) = n.factorial :=
    hansonH_mul_denom n
  have hpos : 0 < (a + 3).factorial * (b + 2).factorial * (t + 1).factorial *
      (a.factorial * b.factorial * t.factorial) :=
    mul_pos (mul_pos (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _))
      (mul_pos (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _))
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  have hf6 : (n + 6).factorial =
      (n + 6) * (n + 5) * (n + 4) * (n + 3) * (n + 2) * (n + 1) * n.factorial := by
    simp only [Nat.factorial_succ]
    ring
  have hf3 : (a + 3).factorial = (a + 3) * (a + 2) * (a + 1) * a.factorial := by
    simp only [Nat.factorial_succ]
    ring
  have hf2 : (b + 2).factorial = (b + 2) * (b + 1) * b.factorial := by
    simp only [Nat.factorial_succ]
    ring
  have hf1 : (t + 1).factorial = (t + 1) * t.factorial := Nat.factorial_succ t
  calc
    c₁ * hansonH (n + 6) * ((a + 3).factorial * (b + 2).factorial * (t + 1).factorial *
        (a.factorial * b.factorial * t.factorial))
      = c₁ * (hansonH (n + 6) * ((a + 3).factorial * (b + 2).factorial * (t + 1).factorial)) *
          (a.factorial * b.factorial * t.factorial) := by ac_rfl
    _ = c₁ * ((n + 6) * (n + 5) * (n + 4) * (n + 3) * (n + 2) * (n + 1)) *
          (n.factorial * (a.factorial * b.factorial * t.factorial)) := by
        rw [hmul1, hf6]
        ac_rfl
    _ ≤ 432 * c₂ * ((a + 3) * (a + 2) * (a + 1) * ((b + 2) * (b + 1) * (t + 1))) *
          (n.factorial * (a.factorial * b.factorial * t.factorial)) := Nat.mul_le_mul_right _ hpoly
    _ = 432 * c₂ * (hansonH n * (a.factorial * b.factorial * t.factorial)) *
          ((a + 3).factorial * (b + 2).factorial * (t + 1).factorial) := by
        rw [hf3, hf2, hf1, ← hmul0]
        ac_rfl
    _ = _ := by ac_rfl

private theorem hansonH_six_mul_bound (q : ℕ) : (6 * q + 1) * hansonH (6 * q) ≤ 432 ^ q := by
  induction q with
  | zero => decide
  | succ q ih =>
    have hsq : (6 * q + 7) * (6 * q + 5) ≤ (6 * q + 6) * (6 * q + 6) :=
      le_trans (Nat.le_add_right _ 1) (le_of_eq (by ring))
    have hstep : (6 * q + 7) * hansonH (6 * q + 6) ≤ 432 * (6 * q + 1) * hansonH (6 * q) := by
      refine hansonH_step_le ?_
      have hd2 : (6 * q) / 2 = 3 * q := by omega
      have hd3 : (6 * q) / 3 = 2 * q := by omega
      have hd6 : (6 * q) / 6 = q := by omega
      rw [hd2, hd3, hd6]
      exact (le_of_eq (by ring)).trans ((Nat.mul_le_mul_right
        ((6 * q + 1) * (6 * q + 6) * (6 * q + 4) * (6 * q + 3) * (6 * q + 2)) hsq).trans
        (le_of_eq (by ring)))
    have h6q : 6 * (q + 1) = 6 * q + 6 := by omega
    calc
      (6 * (q + 1) + 1) * hansonH (6 * (q + 1))
        = (6 * q + 7) * hansonH (6 * q + 6) := by rw [h6q]
      _ ≤ 432 * ((6 * q + 1) * hansonH (6 * q)) := by
          rw [← mul_assoc]
          exact hstep
      _ ≤ 432 * 432 ^ q := Nat.mul_le_mul_left 432 ih
      _ = 432 ^ (q + 1) := (pow_succ' 432 q).symm

private theorem hansonH_rem_pow_six_lt {q r : ℕ} (hr1 : 1 ≤ r) (hr4 : r ≤ 4) :
    hansonH (6 * q + r) ^ 6 < 432 ^ (6 * q + r) := by
  have hstep : ∀ t : ℕ, hansonH (6 * t + r + 6) ≤ 432 * hansonH (6 * t + r) := by
    intro t
    have hsq : (6 * t + 7) * (6 * t + 5) ≤ (6 * t + 6) * (6 * t + 6) :=
      le_trans (Nat.le_add_right _ 1) (le_of_eq (by ring))
    have h := hansonH_step_le (n := 6 * t + r) (c₁ := 1) (c₂ := 1) ?_
    · simpa only [one_mul, mul_one] using h
    · have hd2 : (6 * t + r) / 2 = 3 * t + r / 2 := by omega
      have hd3 : (6 * t + r) / 3 = 2 * t + r / 3 := by omega
      have hd6 : (6 * t + r) / 6 = t := by omega
      rw [hd2, hd3, hd6]
      interval_cases r
      · exact (le_of_eq (by ring)).trans ((Nat.mul_le_mul_right
          ((6 * t + 6) * (6 * t + 4) * (6 * t + 3) * (6 * t + 2)) hsq).trans (le_of_eq (by ring)))
      · exact (le_of_eq (by ring)).trans ((Nat.mul_le_mul_right
          ((6 * t + 8) * (6 * t + 6) * (6 * t + 4) * (6 * t + 3)) hsq).trans (le_of_eq (by ring)))
      · exact (le_of_eq (by ring)).trans ((Nat.mul_le_mul_right
          ((6 * t + 9) * (6 * t + 8) * (6 * t + 6) * (6 * t + 4)) hsq).trans (le_of_eq (by ring)))
      · exact (le_of_eq (by ring)).trans ((Nat.mul_le_mul_right
          ((6 * t + 10) * (6 * t + 9) * (6 * t + 8) * (6 * t + 6)) hsq).trans (le_of_eq (by ring)))
  have hrec : ∀ t : ℕ, hansonH (6 * t + r) ≤ hansonH r * 432 ^ t := by
    intro t
    induction t with
    | zero => simp only [mul_zero, zero_add, pow_zero, mul_one, le_rfl]
    | succ t ih =>
      have harg : 6 * (t + 1) + r = 6 * t + r + 6 := by omega
      calc
        hansonH (6 * (t + 1) + r) = hansonH (6 * t + r + 6) := by rw [harg]
        _ ≤ 432 * hansonH (6 * t + r) := hstep t
        _ ≤ 432 * (hansonH r * 432 ^ t) := Nat.mul_le_mul_left 432 ih
        _ = hansonH r * 432 ^ (t + 1) := by
            rw [pow_succ']
            ring
  have hbase : hansonH r ^ 6 < 432 ^ r := by interval_cases r <;> decide
  calc
    hansonH (6 * q + r) ^ 6
      ≤ (hansonH r * 432 ^ q) ^ 6 := Nat.pow_le_pow_left (hrec q) 6
    _ = hansonH r ^ 6 * 432 ^ (6 * q) := by rw [mul_pow, ← pow_mul, mul_comm q 6]
    _ < 432 ^ r * 432 ^ (6 * q) := Nat.mul_lt_mul_of_pos_right hbase (pow_pos (by decide) _)
    _ = 432 ^ (6 * q + r) := by rw [← pow_add, add_comm]

private theorem primorial_pow_five_lt {m : ℕ} (hm : 1 ≤ m) :
    primorial m ^ 5 < 432 ^ m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm5 : m ≤ 5
    · interval_cases m <;> decide
    · set q := m / 6
      set r := m % 6
      have hih_q := ih q (by omega) (by omega)
      have hmq : m = 6 * q + r := (Nat.div_add_mod m 6).symm
      by_cases hr0 : r = 0
      · -- Case `m = 6 * q`: combine `primorial (6 * q) ≤ primorial q * hansonH (6 * q)`.
        have hm_eq : m = 6 * q := by omega
        have hH_le : hansonH (6 * q) ≤ 432 ^ q :=
          le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < 6 * q + 1)) (hansonH_six_mul_bound q)
        have hdiv6 : (6 * q) / 6 = q := by omega
        have hP : primorial (6 * q) ≤ primorial q * hansonH (6 * q) := by
          simpa only [hdiv6] using primorial_le_mul_hansonH (6 * q)
        rw [hm_eq]
        calc
          primorial (6 * q) ^ 5
            ≤ (primorial q * hansonH (6 * q)) ^ 5 := Nat.pow_le_pow_left hP 5
          _ = primorial q ^ 5 * hansonH (6 * q) ^ 5 := mul_pow _ _ 5
          _ < 432 ^ q * (432 ^ q) ^ 5 :=
              lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hih_q (pow_pos (hansonH_pos _) 5))
                (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hH_le 5))
          _ = 432 ^ (6 * q) := by
              rw [← pow_mul, ← pow_add]
              congr 1
              omega
      · by_cases hr5 : r = 5
        · -- Case `m = 6 * q + 5`: step up to the composite `6 * q + 6` where `primorial` agrees.
          have hm_eq : m = 6 * q + 5 := by omega
          have hih_q1 := ih (q + 1) (by omega) (by omega)
          have hcomp : ¬ (6 * q + 6).Prime := fun hpr => by
            rcases hpr.eq_one_or_self_of_dvd 2 ⟨3 * q + 3, by omega⟩ with h | h <;> omega
          have hP_eq : primorial (6 * q + 5) = primorial (6 * q + 6) := by
            symm
            unfold primorial
            rw [Finset.range_add_one, Finset.filter_insert, ite_eq_right hcomp]
          have hdiv6 : (6 * q + 6) / 6 = q + 1 := by omega
          have hP : primorial (6 * q + 6) ≤ primorial (q + 1) * hansonH (6 * q + 6) := by
            simpa only [hdiv6] using primorial_le_mul_hansonH (6 * q + 6)
          have h6q1 : 6 * (q + 1) = 6 * q + 6 := by omega
          have hH5 : 432 * hansonH (6 * q + 6) ^ 5 < (432 ^ (q + 1)) ^ 5 := by
            have h13 : 432 < (6 * (q + 1) + 1) ^ 5 :=
              lt_of_lt_of_le (by decide : 432 < 13 ^ 5) (Nat.pow_le_pow_left (by omega) 5)
            calc
              432 * hansonH (6 * q + 6) ^ 5
                < (6 * (q + 1) + 1) ^ 5 * hansonH (6 * q + 6) ^ 5 :=
                  Nat.mul_lt_mul_of_pos_right h13 (pow_pos (hansonH_pos _) 5)
              _ = ((6 * (q + 1) + 1) * hansonH (6 * (q + 1))) ^ 5 := by
                  rw [← mul_pow, h6q1]
              _ ≤ (432 ^ (q + 1)) ^ 5 := Nat.pow_le_pow_left (hansonH_six_mul_bound (q + 1)) 5
          rw [hm_eq, hP_eq]
          refine Nat.lt_of_mul_lt_mul_left (a := 432) ?_
          calc
            432 * primorial (6 * q + 6) ^ 5
              ≤ 432 * (primorial (q + 1) * hansonH (6 * q + 6)) ^ 5 :=
                Nat.mul_le_mul_left 432 (Nat.pow_le_pow_left hP 5)
            _ = primorial (q + 1) ^ 5 * (432 * hansonH (6 * q + 6) ^ 5) := by
                rw [mul_pow]
                ring
            _ < 432 ^ (q + 1) * (432 ^ (q + 1)) ^ 5 :=
                lt_trans (Nat.mul_lt_mul_of_pos_left hH5 (pow_pos (primorial_pos _) 5))
                  (Nat.mul_lt_mul_of_pos_right hih_q1 (pow_pos (pow_pos (by decide) _) 5))
            _ = 432 * 432 ^ (6 * q + 5) := by
                rw [← pow_mul, ← pow_add, ← pow_succ']
                congr 1
                omega
        · -- Remaining cases `1 ≤ r ≤ 4`: raise to the 6th power and apply `hansonH_rem_pow_six_lt`.
          have hH6 := hansonH_rem_pow_six_lt (q := q) (by omega : 1 ≤ r) (by omega : r ≤ 4)
          have hP : primorial m ≤ primorial q * hansonH m := primorial_le_mul_hansonH m
          have h30 : (primorial m ^ 5) ^ 6 < (432 ^ m) ^ 6 := by
            calc
              (primorial m ^ 5) ^ 6 = primorial m ^ 30 := by rw [← pow_mul]
              _ ≤ (primorial q * hansonH m) ^ 30 := Nat.pow_le_pow_left hP 30
              _ = (primorial q ^ 5) ^ 6 * (hansonH m ^ 6) ^ 5 := by
                  rw [mul_pow, ← pow_mul, ← pow_mul]
              _ < (432 ^ q) ^ 6 * (432 ^ m) ^ 5 :=
                  lt_trans
                    (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (hmq ▸ hH6) (by decide))
                      (pow_pos (pow_pos (primorial_pos q) 5) 6))
                    (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hih_q (by decide))
                      (pow_pos (pow_pos (by decide) m) 5))
              _ = 432 ^ (6 * q + 5 * m) := by
                  rw [← pow_mul, ← pow_mul, ← pow_add]
                  congr 1
                  omega
              _ < 432 ^ (6 * m) := Nat.pow_lt_pow_right (by decide) (by omega)
              _ = (432 ^ m) ^ 6 := by rw [← pow_mul, mul_comm]
          by_contra hge
          have := Nat.pow_le_pow_left (show 432 ^ m ≤ primorial m ^ 5 by omega) 6
          omega

/-- Zero-`Real` three-term Hanson-style (`1 / 2 + 1 / 3 + 1 / 6`) primorial bounds: for every
`n ≥ 1`, `primorial n ^ 5 < 432 ^ n` (`432 ^ (1 / 5) ≈ 3.366 < 4`) and strictly
`primorial n < 4 ^ n` (strengthening Mathlib's `primorial_le_four_pow`). This 3-term truncation is
strictly weaker than D. Hanson's (1972) bound `primorial n < 3 ^ n`, which is not proved here. -/
theorem primorial_pow_five_lt_and_lt_four_pow {n : ℕ} (hn : 1 ≤ n) :
    primorial n ^ 5 < 432 ^ n ∧ primorial n < 4 ^ n := by
  have h5 := primorial_pow_five_lt hn
  refine ⟨h5, ?_⟩
  by_contra hge
  have h1 : (4 ^ n) ^ 5 ≤ primorial n ^ 5 := Nat.pow_le_pow_left (by omega) 5
  have h2 : 432 ^ n < (4 ^ 5) ^ n := Nat.pow_lt_pow_left (by decide) (by omega)
  rw [← pow_mul, mul_comm n 5, pow_mul] at h1
  omega

/-! ### Elementary `π(x)` bounds, Ramanujan's two-primes `iff`, and Bertrand–Chebyshev -/

/-- Sieving modulo `6` bounds the prime-counting function by `π(x) ≤ x / 3 + 2`. -/
protected theorem card_primes_le_div_three_add_two (x : ℕ) :
    ((Finset.range (x + 1)).filter Nat.Prime).card ≤ x / 3 + 2 := by
  let S := (Finset.range (x + 1)).filter Nat.Prime
  have hmod6 : ∀ p ∈ S, p = 2 ∨ p = 3 ∨ (p ≠ 1 ∧ (p % 6 = 1 ∨ p % 6 = 5)) := by
    intro p hp
    have hpr := (Finset.mem_filter.mp hp).right
    by_cases h2 : p = 2
    · exact Or.inl h2
    · by_cases h3 : p = 3
      · exact Or.inr (Or.inl h3)
      · have hm2 : p % 2 = 1 := by
          have := hpr.eq_two_or_odd
          omega
        have hm3 : p % 3 ≠ 0 :=
          mt Nat.dvd_of_mod_eq_zero
            ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpr).not.mpr (Ne.symm h3))
        exact Or.inr (Or.inr ⟨hpr.ne_one, by omega⟩)
  let A1 := (Finset.Icc 1 (x / 6)).image (fun k => 6 * k + 1)
  let A5 := (Finset.range (if x % 6 = 5 then x / 6 + 1 else x / 6)).image (fun k => 6 * k + 5)
  have hsub : S ⊆ ({2, 3} : Finset ℕ) ∪ A1 ∪ A5 := by
    intro p hp
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hp).left
    rcases hmod6 p hp with h2 | h3 | ⟨hne1, hm1 | hm5⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [h2]))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [h3]))
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      exact Finset.mem_image.mpr ⟨p / 6, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p / 6, Finset.mem_range.mpr ?_,
        by omega⟩)
      split_ifs <;> omega
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (({2, 3} : Finset ℕ) ∪ A1) A5
  have h3 := Finset.card_union_le ({2, 3} : Finset ℕ) A1
  have h4 : ({2, 3} : Finset ℕ).card = 2 := by decide
  have hA1 : A1.card ≤ x / 6 :=
    Finset.card_image_le.trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])
  have hA5 : A5.card ≤ if x % 6 = 5 then x / 6 + 1 else x / 6 :=
    Finset.card_image_le.trans (by rw [Finset.card_range])
  change S.card ≤ x / 3 + 2
  split_ifs at hA5 <;> omega

/-- Sieving modulo `30` bounds the prime-counting function by `π(x) ≤ 4 * x / 15 + 4`. -/
protected theorem card_primes_le_four_fifteenths_add_four (x : ℕ) :
    ((Finset.range (x + 1)).filter Nat.Prime).card ≤ 4 * x / 15 + 4 := by
  let S := (Finset.range (x + 1)).filter Nat.Prime
  let R : Finset ℕ := {1, 7, 11, 13, 17, 19, 23, 29}
  have h30_mem : ∀ r ∈ Finset.range 30, r % 2 = 1 → r % 3 ≠ 0 → r % 5 ≠ 0 → r ∈ R := by decide
  have hmod30 : ∀ p ∈ S, p = 2 ∨ p = 3 ∨ p = 5 ∨ (p ≠ 1 ∧ p % 30 ∈ R) := by
    intro p hp
    have hpr := (Finset.mem_filter.mp hp).right
    by_cases h2 : p = 2
    · exact Or.inl h2
    · by_cases h3 : p = 3
      · exact Or.inr (Or.inl h3)
      · by_cases h5 : p = 5
        · exact Or.inr (Or.inr (Or.inl h5))
        · have hm2 : p % 2 = 1 := by
            have := hpr.eq_two_or_odd
            omega
          have hm3 : p % 3 ≠ 0 :=
            mt Nat.dvd_of_mod_eq_zero
              ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpr).not.mpr (Ne.symm h3))
          have hm5 : p % 5 ≠ 0 :=
            mt Nat.dvd_of_mod_eq_zero
              ((Nat.prime_dvd_prime_iff_eq (by decide) hpr).not.mpr (Ne.symm h5))
          refine Or.inr (Or.inr (Or.inr ⟨hpr.ne_one,
            h30_mem (p % 30) (Finset.mem_range.mpr (Nat.mod_lt p (by decide))) ?_ ?_ ?_⟩))
          · rw [Nat.mod_mod_of_dvd p (by decide)]
            exact hm2
          · rw [Nat.mod_mod_of_dvd p (by decide)]
            exact hm3
          · rw [Nat.mod_mod_of_dvd p (by decide)]
            exact hm5
  let B := (Finset.range (x / 30)).biUnion (fun k => R.image (fun r => 30 * k + r))
  have hB_card : B.card ≤ 8 * (x / 30) := by
    refine Finset.card_biUnion_le.trans ?_
    have hR : R.card = 8 := by decide
    calc
      ∑ k ∈ Finset.range (x / 30), (R.image (fun r => 30 * k + r)).card
        ≤ ∑ _k ∈ Finset.range (x / 30), 8 :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans_eq hR
      _ = 8 * (x / 30) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
  have h3card : ({2, 3, 5} : Finset ℕ).card = 3 := by decide
  have h4x_div : 4 * x / 15 = 8 * (x / 30) + 4 * (x % 30) / 15 := by
    have hdm : 4 * x = 4 * (x % 30) + 15 * (8 * (x / 30)) := by omega
    rw [hdm, Nat.add_mul_div_left _ _ (by decide), add_comm]
  change S.card ≤ 4 * x / 15 + 4
  let R' : Finset ℕ := insert 1 (R.filter (fun r => r ≤ x % 30))
  let T : Finset ℕ := ({2, 3, 5} : Finset ℕ) ∪ B ∪ R'.image (fun r => 30 * (x / 30) + r)
  have hsub : S ⊆ T \ {1} := by
    intro p hp
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hp).left
    have hpr := (Finset.mem_filter.mp hp).right
    refine Finset.mem_sdiff.mpr ⟨?_, Finset.notMem_singleton.mpr hpr.ne_one⟩
    rcases hmod30 p hp with h2 | h3 | h5 | ⟨_, hRmem⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [h2]))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [h3]))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [h5]))
    · by_cases hdiv : p / 30 < x / 30
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        exact Finset.mem_biUnion.mpr ⟨p / 30, Finset.mem_range.mpr hdiv,
          Finset.mem_image.mpr ⟨p % 30, hRmem, by omega⟩⟩
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p % 30, ?_, by omega⟩)
        exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hRmem, by omega⟩)
  have h1T : (1 : ℕ) ∈ T := by
    by_cases hq0 : x / 30 = 0
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨1, Finset.mem_insert_self _ _, ?_⟩)
      omega
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (by omega),
        Finset.mem_image.mpr ⟨1, by decide, rfl⟩⟩
  have h1 := (Finset.card_le_card hsub).trans_eq
    (Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr h1T))
  rw [Finset.card_singleton] at h1
  dsimp only [T] at h1
  have h2 := Finset.card_union_le (({2, 3, 5} : Finset ℕ) ∪ B)
    (R'.image (fun r => 30 * (x / 30) + r))
  have h3 := Finset.card_union_le ({2, 3, 5} : Finset ℕ) B
  have h4 : (R'.image (fun r => 30 * (x / 30) + r)).card ≤ R'.card := Finset.card_image_le
  have hrem : ∀ m ∈ Finset.range 30,
      (insert 1 (R.filter (fun r => r ≤ m))).card ≤ 4 * m / 15 + 2 := by decide
  have hR' : R'.card ≤ 4 * (x % 30) / 15 + 2 :=
    hrem (x % 30) (Finset.mem_range.mpr (Nat.mod_lt x (by decide)))
  omega

/-- Elementary Wallis-type lower bound `4 ^ (2 * n) ≤ 4 * n * C(2 * n, n) ^ 2` for all `n ≥ 1`. -/
protected theorem four_pow_le_four_mul_centralBinom_sq {n : ℕ} (hn : 1 ≤ n) :
    4 ^ (2 * n) ≤ 4 * n * (n.centralBinom) ^ 2 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hstep : (k + 1) * (k + 1).centralBinom = 2 * (2 * k + 1) * k.centralBinom :=
      Nat.succ_mul_centralBinom_succ k
    have hsq : (k + 1) ^ 2 * (k + 1).centralBinom ^ 2 =
        4 * (2 * k + 1) ^ 2 * k.centralBinom ^ 2 := by
      calc
        (k + 1) ^ 2 * (k + 1).centralBinom ^ 2
          = ((k + 1) * (k + 1).centralBinom) ^ 2 := (mul_pow _ _ 2).symm
        _ = (2 * (2 * k + 1) * k.centralBinom) ^ 2 := by rw [hstep]
        _ = 4 * (2 * k + 1) ^ 2 * k.centralBinom ^ 2 := by ring
    have hge : 4 * k * (k + 1) ≤ (2 * k + 1) ^ 2 :=
      le_trans (Nat.le_add_right _ 1) (le_of_eq (by ring))
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos k)
    calc
      (k + 1) * 4 ^ (2 * (k + 1))
        = 16 * (k + 1) * 4 ^ (2 * k) := by
          rw [Nat.mul_add, pow_add]
          ring
      _ ≤ 16 * (k + 1) * (4 * k * k.centralBinom ^ 2) := Nat.mul_le_mul_left _ ih
      _ = 16 * (4 * k * (k + 1)) * k.centralBinom ^ 2 := by ring
      _ ≤ 16 * (2 * k + 1) ^ 2 * k.centralBinom ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hge)
      _ = 4 * (4 * (2 * k + 1) ^ 2 * k.centralBinom ^ 2) := by ring
      _ = 4 * ((k + 1) ^ 2 * (k + 1).centralBinom ^ 2) := by rw [← hsq]
      _ = (k + 1) * (4 * (k + 1) * (k + 1).centralBinom ^ 2) := by ring

private theorem centralBinom_le_of_card_primes_Ioc {n : ℕ} (hn : 3 ≤ n) :
    n.centralBinom ≤
      (2 * n) ^ (((Finset.range (Nat.sqrt (2 * n) + 1)).filter Nat.Prime).card +
        ((Finset.Ioc n (2 * n)).filter Nat.Prime).card) * 4 ^ (2 * n / 3) := by
  rw [← Nat.prod_pow_factorization_centralBinom n]
  let f : ℕ → ℕ := fun p => p ^ n.centralBinom.factorization p
  let A := (Finset.range (2 * n + 1)).filter Nat.Prime
  have hA : ∏ p ∈ A, f p = ∏ p ∈ Finset.range (2 * n + 1), f p :=
    Finset.prod_filter_of_ne fun p _ h => by_contra fun hp =>
      h (by simp only [f, Nat.factorization_eq_zero_of_not_prime _ hp, pow_zero])
  rw [← hA]
  let P1 := A.filter (fun p => p ≤ Nat.sqrt (2 * n))
  let P2 := A.filter (fun p => Nat.sqrt (2 * n) < p ∧ p ≤ 2 * n / 3)
  let P3 := A.filter (fun p => 2 * n / 3 < p ∧ p ≤ n)
  let P4 := A.filter (fun p => n < p)
  have hsq_lt : Nat.sqrt (2 * n) < 2 * n / 3 + 1 :=
    Nat.sqrt_lt.mpr (by
      have := Nat.mul_le_mul_right (2 * n / 3 + 1) (show 3 ≤ 2 * n / 3 + 1 by omega)
      omega)
  have hA_split : ∏ p ∈ A, f p =
      (∏ p ∈ P1, f p) * (∏ p ∈ P2, f p) * (∏ p ∈ P3, f p) * (∏ p ∈ P4, f p) := by
    have h1 := Finset.prod_filter_mul_prod_filter_not A (fun p => p ≤ Nat.sqrt (2 * n)) f
    have h2 := Finset.prod_filter_mul_prod_filter_not (A.filter (fun p => ¬ p ≤ Nat.sqrt (2 * n)))
      (fun p => p ≤ 2 * n / 3) f
    have h3 := Finset.prod_filter_mul_prod_filter_not
      ((A.filter (fun p => ¬ p ≤ Nat.sqrt (2 * n))).filter (fun p => ¬ p ≤ 2 * n / 3))
      (fun p => p ≤ n) f
    have hP2 : (A.filter (fun p => ¬ p ≤ Nat.sqrt (2 * n))).filter (fun p => p ≤ 2 * n / 3) =
        P2 := by
      ext p
      simp only [P2, Finset.mem_filter, and_assoc]
      exact and_congr_right fun _ => by omega
    have hP3 : ((A.filter (fun p => ¬ p ≤ Nat.sqrt (2 * n))).filter
        (fun p => ¬ p ≤ 2 * n / 3)).filter (fun p => p ≤ n) = P3 := by
      ext p
      simp only [P3, Finset.mem_filter, and_assoc]
      exact and_congr_right fun _ => by omega
    have hP4 : ((A.filter (fun p => ¬ p ≤ Nat.sqrt (2 * n))).filter
        (fun p => ¬ p ≤ 2 * n / 3)).filter (fun p => ¬ p ≤ n) = P4 := by
      ext p
      simp only [P4, Finset.mem_filter, and_assoc]
      exact and_congr_right fun _ => by omega
    rw [hP2] at h2
    rw [hP3, hP4] at h3
    rw [← h1, ← h2, ← h3]
    ring
  -- Bound each of the four prime ranges `P1`, `P2`, `P3`, `P4` separately.
  have hP1_le : ∏ p ∈ P1, f p ≤
      (2 * n) ^ ((Finset.range (Nat.sqrt (2 * n) + 1)).filter Nat.Prime).card := by
    have hsub : P1 ⊆ (Finset.range (Nat.sqrt (2 * n) + 1)).filter Nat.Prime := fun p hp => by
      have hp1 := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), (Finset.mem_filter.mp hp1.left).right⟩
    calc
      ∏ p ∈ P1, f p
        ≤ ∏ _p ∈ P1, (2 * n) := Finset.prod_le_prod fun p _ =>
          Nat.pow_factorization_choose_le (by omega)
      _ = (2 * n) ^ P1.card := Finset.prod_const (2 * n)
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (Finset.card_le_card hsub)
  have hP2_le : ∏ p ∈ P2, f p ≤ 4 ^ (2 * n / 3) := by
    have hsub : P2 ⊆ (Finset.range (2 * n / 3 + 1)).filter Nat.Prime := fun p hp => by
      have hp1 := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), (Finset.mem_filter.mp hp1.left).right⟩
    calc
      ∏ p ∈ P2, f p
        ≤ ∏ p ∈ P2, p := Finset.prod_le_prod fun p hp => by
          have hp1 := Finset.mem_filter.mp hp
          have hpA := Finset.mem_filter.mp hp1.left
          exact (Nat.pow_le_pow_right hpA.right.pos
            (Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp hp1.right.left))).trans_eq (pow_one p)
      _ ≤ primorial (2 * n / 3) :=
          Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ =>
            (Finset.mem_filter.mp hp).right.one_le
      _ ≤ 4 ^ (2 * n / 3) := primorial_le_four_pow (2 * n / 3)
  have hP3_eq : ∏ p ∈ P3, f p = 1 := Finset.prod_eq_one fun p hp => by
    have hp1 := Finset.mem_filter.mp hp
    dsimp only [f]
    rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul (by omega) hp1.right.right
      (by omega), pow_zero]
  have hP4_le : ∏ p ∈ P4, f p ≤ (2 * n) ^ ((Finset.Ioc n (2 * n)).filter Nat.Prime).card := by
    have hsub : P4 ⊆ (Finset.Ioc n (2 * n)).filter Nat.Prime := fun p hp => by
      have hp1 := Finset.mem_filter.mp hp
      have hpA := Finset.mem_filter.mp hp1.left
      have hlt := Finset.mem_range.mp hpA.left
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp1.right, by omega⟩, hpA.right⟩
    calc
      ∏ p ∈ P4, f p
        ≤ ∏ _p ∈ P4, (2 * n) := Finset.prod_le_prod fun p _ =>
          Nat.pow_factorization_choose_le (by omega)
      _ = (2 * n) ^ P4.card := Finset.prod_const (2 * n)
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (Finset.card_le_card hsub)
  rw [hA_split, hP3_eq, mul_one]
  calc
    (∏ p ∈ P1, f p) * (∏ p ∈ P2, f p) * (∏ p ∈ P4, f p)
      = ((∏ p ∈ P1, f p) * (∏ p ∈ P4, f p)) * (∏ p ∈ P2, f p) := by ring
    _ ≤ ((2 * n) ^ ((Finset.range (Nat.sqrt (2 * n) + 1)).filter Nat.Prime).card *
          (2 * n) ^ ((Finset.Ioc n (2 * n)).filter Nat.Prime).card) * 4 ^ (2 * n / 3) :=
        Nat.mul_le_mul (Nat.mul_le_mul hP1_le hP4_le) hP2_le
    _ = _ := by rw [← pow_add]

/-- Inductive propagation of `a * (m + 1) ^ 3 ≤ b * 2 ^ m` for `3 ≤ m₀ ≤ m`. -/
protected theorem mul_succ_cube_le_mul_two_pow {a b m₀ m : ℕ} (hm₀ : 3 ≤ m₀) (hm : m₀ ≤ m)
    (hbase : a * (m₀ + 1) ^ 3 ≤ b * 2 ^ m₀) : a * (m + 1) ^ 3 ≤ b * 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => exact hbase
  | succ k hk ih =>
    have hratio : (k + 2) ^ 3 ≤ 2 * (k + 1) ^ 3 := by
      obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (hm₀.trans hk)
      exact le_trans (Nat.le_add_right _ (u ^ 3 + 9 * u ^ 2 + 21 * u + 3)) (le_of_eq (by ring))
    calc
      a * (k + 2) ^ 3 ≤ a * (2 * (k + 1) ^ 3) := Nat.mul_le_mul_left a hratio
      _ = 2 * (a * (k + 1) ^ 3) := by ring
      _ ≤ 2 * (b * 2 ^ k) := Nat.mul_le_mul_left 2 ih
      _ = b * 2 ^ (k + 1) := by
          rw [pow_succ']
          ring

private theorem ramanujan_asymp_contradiction {s : ℕ} (hs : 17 ≤ s) :
    2 * (s + 1) ^ 2 * (s + 1) ^ (4 * (s / 3 + 3)) ≤ 4 ^ (2 * (s ^ 2 / 6)) := by
  have h3 : (s + 1) ^ 3 ≤ 2 ^ (s - 3) := by
    have h8 :=
      SylvesterSchurAndKummer.mul_succ_cube_le_mul_two_pow (a := 8) (b := 1) (m₀ := 17)
        (by decide) hs (by decide)
    have hpow : 2 ^ s = 8 * 2 ^ (s - 3) := by
      calc
        2 ^ s = 2 ^ (3 + (s - 3)) := by rw [Nat.add_sub_of_le (by omega)]
        _ = 8 * 2 ^ (s - 3) := by
            rw [pow_add]
            rfl
    rw [one_mul, hpow] at h8
    exact Nat.le_of_mul_le_mul_left h8 (by decide)
  have hexp : 3 + (4 * (s / 3 + 3) + 2) * (s - 3) ≤ 12 * (s ^ 2 / 6) := by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hs
    have hsq : (17 + u) ^ 2 ≤ 6 * ((17 + u) ^ 2 / 6) + 5 := by omega
    have h3s : 3 * (4 * ((17 + u) / 3 + 3) + 2) ≤ 4 * (17 + u) + 42 := by omega
    have hmul : 3 * ((4 * ((17 + u) / 3 + 3) + 2) * (14 + u)) ≤
        (4 * (17 + u) + 42) * (14 + u) := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right (14 + u) h3s
    have hpoly : 9 + (4 * (17 + u) + 42) * (14 + u) + 30 ≤ 6 * (17 + u) ^ 2 :=
      le_trans (Nat.le_add_right _ (2 * u ^ 2 + 38 * u + 155)) (le_of_eq (by ring))
    have hsub : 17 + u - 3 = 14 + u := by omega
    rw [hsub]
    omega
  have hpow3 :
      (2 * (s + 1) ^ 2 * (s + 1) ^ (4 * (s / 3 + 3))) ^ 3 ≤ (4 ^ (2 * (s ^ 2 / 6))) ^ 3 := by
    calc
      (2 * (s + 1) ^ 2 * (s + 1) ^ (4 * (s / 3 + 3))) ^ 3
        = 2 ^ 3 * ((s + 1) ^ 3) ^ (4 * (s / 3 + 3) + 2) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add, ← pow_mul]
          congr 2
          ring
      _ ≤ 2 ^ 3 * (2 ^ (s - 3)) ^ (4 * (s / 3 + 3) + 2) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 _)
      _ = 2 ^ (3 + (4 * (s / 3 + 3) + 2) * (s - 3)) := by
          rw [← pow_mul, ← pow_add]
          congr 1
          ring
      _ ≤ 2 ^ (12 * (s ^ 2 / 6)) := Nat.pow_le_pow_right (by decide) hexp
      _ = (4 ^ (2 * (s ^ 2 / 6))) ^ 3 := by
          have h4 : (4 : ℕ) = 2 ^ 2 := rfl
          rw [h4, ← pow_mul, ← pow_mul]
          congr 1
          ring
  by_contra hgt
  have := Nat.pow_lt_pow_left (show 4 ^ (2 * (s ^ 2 / 6)) <
      2 * (s + 1) ^ 2 * (s + 1) ^ (4 * (s / 3 + 3)) by omega) (by decide : 3 ≠ 0)
  omega

/-- Generic finite-ladder extractor: if a list `l` chains `step a x = true` from `lo` past `hi`,
then any `n ∈ [lo, hi)` falls inside some step `(lo', val x]` with `x ∈ l`. -/
protected theorem exists_mem_of_ladder {α : Type*} (val : α → ℕ) (step : ℕ → α → Bool)
    (hi : ℕ) {n : ℕ} (hhi : n < hi) :
    ∀ (lo : ℕ) (l : List α), lo ≤ n →
      l.foldr (fun x acc => fun a => step a x && acc (val x)) (fun a => decide (hi ≤ a)) lo = true →
      ∃ lo' x, lo' ≤ n ∧ x ∈ l ∧ n < val x ∧ step lo' x = true := by
  intro lo l
  induction l generalizing lo with
  | nil =>
    intro hlo hge
    exact absurd (lt_of_lt_of_le hhi (of_decide_eq_true hge)) (not_lt.mpr hlo)
  | cons x t ih =>
    intro hlo h
    rw [List.foldr_cons, Bool.and_eq_true] at h
    by_cases hlt : n < val x
    · exact ⟨lo, x, hlo, List.mem_cons_self, hlt, h.left⟩
    · obtain ⟨lo', y, hlo', hy, hy1, hy2⟩ := ih (val x) (by omega) h.right
      exact ⟨lo', y, hlo', List.mem_cons_of_mem x hy, hy1, hy2⟩

/-- S. Ramanujan's (1919) strengthened Bertrand theorem in exact `iff` form: the interval `(n, 2 n]`
contains at least two distinct primes iff `n = 4` or `6 ≤ n`. -/
theorem ramanujan_two_primes_Ioc_iff (n : ℕ) :
    (∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ n < p₁ ∧ p₁ < p₂ ∧ p₂ ≤ 2 * n) ↔
      n = 4 ∨ 6 ≤ n := by
  constructor
  · rintro ⟨p₁, p₂, hp₁, hp₂, h1, h2, h3⟩
    by_contra hnot
    have hcard : 2 ≤ ((Finset.Ioc n (2 * n)).filter Nat.Prime).card := by
      have hsub : ({p₁, p₂} : Finset ℕ) ⊆ (Finset.Ioc n (2 * n)).filter Nat.Prime := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_filter.mpr
            ⟨Finset.mem_Ioc.mpr ⟨h1, le_of_lt (lt_of_lt_of_le h2 h3)⟩, hp₁⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨lt_trans h1 h2, h3⟩, hp₂⟩
      exact (Finset.card_pair (ne_of_lt h2)).symm.trans_le (Finset.card_le_card hsub)
    have hsmall : ∀ m ∈ ({0, 1, 2, 3, 5} : Finset ℕ),
        ((Finset.Ioc m (2 * m)).filter Nat.Prime).card ≤ 1 := by decide
    have hmem : n ∈ ({0, 1, 2, 3, 5} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have := hsmall n hmem
    omega
  · intro hn
    by_cases h4 : n = 4
    · subst h4
      exact ⟨5, 7, by norm_num, by norm_num, by decide, by decide, by decide⟩
    · by_cases h144 : n ≤ 144
      · -- Finite Landau-style ladder of overlapping prime pairs covering `6 ≤ n ≤ 144`.
        let pairs : List (ℕ × ℕ) :=
          [(7, 11), (11, 13), (13, 19), (19, 23), (23, 37), (37, 43), (43, 73), (73, 83),
           (83, 139), (139, 163), (163, 193)]
        have hch : pairs.foldr (fun (ab : ℕ × ℕ) acc => fun a => decide (ab.2 ≤ 2 * a) && acc ab.1)
            (fun a => decide (145 ≤ a)) 6 = true := rfl
        have hpr : ∀ ab ∈ pairs, ab.1.Prime ∧ ab.2.Prime ∧ ab.1 < ab.2 := by
          repeat (first | exact List.forall_mem_nil _ |
            refine List.forall_mem_cons.mpr ⟨by norm_num, ?_⟩)
        obtain ⟨lo, ab, hlo, hab, h1, h2⟩ :=
          SylvesterSchurAndKummer.exists_mem_of_ladder Prod.fst
            (fun a (ab : ℕ × ℕ) => decide (ab.2 ≤ 2 * a)) 145 (n := n) (by omega) 6 pairs
            (by omega) hch
        obtain ⟨hp1, hp2, hlt⟩ := hpr ab hab
        have h2' : ab.2 ≤ 2 * lo := of_decide_eq_true h2
        exact ⟨ab.1, ab.2, hp1, hp2, h1, hlt, by omega⟩
      · -- Asymptotic regime `n ≥ 145`: compare Wallis's lower bound against `centralBinom_le`.
        have hn145 : 145 ≤ n := by omega
        by_contra hno
        have hcard_le : ((Finset.Ioc n (2 * n)).filter Nat.Prime).card ≤ 1 := by
          by_contra hgt
          obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp
            (show 1 < ((Finset.Ioc n (2 * n)).filter Nat.Prime).card by omega)
          have ha' := Finset.mem_filter.mp ha
          have hb' := Finset.mem_filter.mp hb
          have haI := Finset.mem_Ioc.mp ha'.left
          have hbI := Finset.mem_Ioc.mp hb'.left
          rcases lt_or_gt_of_ne hab with hlt | hgt'
          · exact hno ⟨a, b, ha'.right, hb'.right, haI.left, hlt, hbI.right⟩
          · exact hno ⟨b, a, hb'.right, ha'.right, hbI.left, hgt', haI.right⟩
        set s := Nat.sqrt (2 * n)
        have hs17 : 17 ≤ s := Nat.le_sqrt.mpr (by omega)
        have h2n_lt : 2 * n < (s + 1) ^ 2 := by simpa only [sq] using Nat.lt_succ_sqrt (2 * n)
        have hpi := SylvesterSchurAndKummer.card_primes_le_div_three_add_two (Nat.sqrt (2 * n))
        have hpi_s : ((Finset.range (Nat.sqrt (2 * n) + 1)).filter Nat.Prime).card +
            ((Finset.Ioc n (2 * n)).filter Nat.Prime).card ≤ s / 3 + 3 := by
          dsimp only [s] at hpi ⊢
          omega
        have hcb_ub' : n.centralBinom ≤ (2 * n) ^ (s / 3 + 3) * 4 ^ (2 * n / 3) :=
          (centralBinom_le_of_card_primes_Ioc (by omega : 3 ≤ n)).trans
            (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hpi_s))
        have hcomb : 4 ^ (2 * n) ≤ 4 * n * ((2 * n) ^ (s / 3 + 3) * 4 ^ (2 * n / 3)) ^ 2 :=
          (SylvesterSchurAndKummer.four_pow_le_four_mul_centralBinom_sq (by omega : 1 ≤ n)).trans
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcb_ub' 2))
        have hcancel : 4 ^ (2 * (n - 2 * n / 3)) ≤ 4 * n * (2 * n) ^ (2 * (s / 3 + 3)) := by
          refine Nat.le_of_mul_le_mul_right ?_ (pow_pos (by decide : 0 < 4) (2 * (2 * n / 3)))
          calc
            4 ^ (2 * (n - 2 * n / 3)) * 4 ^ (2 * (2 * n / 3))
              = 4 ^ (2 * n) := by
                rw [← pow_add]
                congr 1
                omega
            _ ≤ 4 * n * ((2 * n) ^ (s / 3 + 3) * 4 ^ (2 * n / 3)) ^ 2 := hcomb
            _ = 4 * n * (2 * n) ^ (2 * (s / 3 + 3)) * 4 ^ (2 * (2 * n / 3)) := by
                rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (s / 3 + 3) 2, mul_comm (2 * n / 3) 2]
                ring
        have hns : s ^ 2 / 6 ≤ n - 2 * n / 3 := by
          have hs2 : s ^ 2 ≤ 2 * n := by simpa only [sq] using Nat.sqrt_le (2 * n)
          have hdiv6 : s ^ 2 / 6 ≤ 2 * n / 6 := Nat.div_le_div_right hs2
          omega
        have hlhs : 4 ^ (2 * (s ^ 2 / 6)) ≤ 4 ^ (2 * (n - 2 * n / 3)) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have hrhs : 4 * n * (2 * n) ^ (2 * (s / 3 + 3)) <
            2 * (s + 1) ^ 2 * (s + 1) ^ (4 * (s / 3 + 3)) := by
          have h2 : (2 * n) ^ (2 * (s / 3 + 3)) ≤ (s + 1) ^ (4 * (s / 3 + 3)) := by
            calc
              (2 * n) ^ (2 * (s / 3 + 3))
                ≤ ((s + 1) ^ 2) ^ (2 * (s / 3 + 3)) := Nat.pow_le_pow_left (by omega) _
              _ = (s + 1) ^ (4 * (s / 3 + 3)) := by
                  rw [← pow_mul]
                  congr 1
                  ring
          exact lt_of_lt_of_le
            (Nat.mul_lt_mul_of_pos_right (show 4 * n < 2 * (s + 1) ^ 2 by omega)
              (pow_pos (by omega) _))
            (Nat.mul_le_mul_left _ h2)
        have hasymp := ramanujan_asymp_contradiction hs17
        omega

/-- J. Bertrand (1845) and P. L. Chebyshev's (1852) theorem (strictly zero-`Real`, without
importing `Mathlib.NumberTheory.Bertrand`): for every `n ≥ 1`, there exists a prime `p`
satisfying `n < p ≤ 2 * n`. -/
theorem bertrand_chebyshev_exists_prime {n : ℕ} (hn : 1 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ 2 * n := by
  by_cases hn6 : 6 ≤ n
  · obtain ⟨p₁, _, hp₁, _, h1, h2, h3⟩ := (ramanujan_two_primes_Ioc_iff n).mpr (Or.inr hn6)
    exact ⟨p₁, hp₁, h1, le_of_lt (lt_of_lt_of_le h2 h3)⟩
  · interval_cases n
    · exact ⟨2, by norm_num, by omega, by omega⟩
    · exact ⟨3, by norm_num, by omega, by omega⟩
    · exact ⟨5, by norm_num, by omega, by omega⟩
    · exact ⟨5, by norm_num, by omega, by omega⟩
    · exact ⟨7, by norm_num, by omega, by omega⟩

end Cslib.NumberTheory.SylvesterSchurAndKummer
