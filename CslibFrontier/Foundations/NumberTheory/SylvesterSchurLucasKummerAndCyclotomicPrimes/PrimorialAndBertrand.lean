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
  rw [Nat.div_right_comm n 2 m, Nat.div_right_comm n 3 m, Nat.div_right_comm n 6 m]
  omega

private theorem hansonH_dvd_factorial (n : ℕ) :
    (n / 2).factorial * (n / 3).factorial * (n / 6).factorial ∣ n.factorial := by
  rw [← Nat.factorization_le_iff_dvd (hansonH_denom_ne_zero n) (Nat.factorial_ne_zero n)]
  intro p
  by_cases hp : p.Prime
  · rw [hansonH_denom_factorization hp,
      Nat.factorization_factorial hp (Nat.lt_succ_of_le (Nat.log_le_self p n))]
    exact Finset.sum_le_sum fun j _ => div_two_add_div_three_add_div_six_le n (p ^ j)
  · simp only [Nat.factorization_eq_zero_of_not_prime _ hp, le_rfl]

private theorem hansonH_mul_denom (n : ℕ) :
    hansonH n * ((n / 2).factorial * (n / 3).factorial * (n / 6).factorial) = n.factorial :=
  Nat.div_mul_cancel (hansonH_dvd_factorial n)

private theorem hansonH_pos (n : ℕ) : 0 < hansonH n :=
  Nat.pos_of_ne_zero fun h0 =>
    Nat.factorial_ne_zero n (by simpa only [h0, zero_mul] using (hansonH_mul_denom n).symm)

private theorem prime_dvd_hansonH {n p : ℕ} (hp : p.Prime) (h1 : n / 6 < p) (h2 : p ≤ n) :
    p ∣ hansonH n := by
  have hH_ne : hansonH n ≠ 0 := (hansonH_pos n).ne'
  rw [Nat.Prime.dvd_iff_one_le_factorization hp hH_ne]
  have hmul_fac := congrArg (fun x : ℕ => x.factorization p) (hansonH_mul_denom n)
  rw [Nat.factorization_mul hH_ne (hansonH_denom_ne_zero n), add_apply] at hmul_fac
  have hlt : ((n / 2).factorial * (n / 3).factorial * (n / 6).factorial).factorization p <
      n.factorial.factorization p := by
    rw [hansonH_denom_factorization hp,
      Nat.factorization_factorial hp (Nat.lt_succ_of_le (Nat.log_le_self p n))]
    refine Finset.sum_lt_sum (fun j _ => div_two_add_div_three_add_div_six_le n (p ^ j))
      ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, ?_⟩
    rw [pow_one, Nat.div_right_comm n 2 p, Nat.div_right_comm n 3 p, Nat.div_right_comm n 6 p]
    have hq1 : 1 ≤ n / p := Nat.div_pos h2 hp.pos
    have hq6 : n / p < 6 := Nat.div_lt_of_lt_mul (by omega)
    omega
  omega

private theorem primorial_le_mul_hansonH (n : ℕ) :
    primorial n ≤ primorial (n / 6) * hansonH n := by
  have hadd : n / 6 + (n - n / 6) = n := Nat.add_sub_of_le (Nat.div_le_self n 6)
  rw [← hadd, primorial_add, hadd]
  refine Nat.mul_le_mul_left _ (Nat.le_of_dvd (hansonH_pos n) ?_)
  refine Finset.prod_primes_dvd (hansonH n) (fun _ hp => (Finset.mem_filter.mp hp).2.prime)
    fun p hp => ?_
  simp only [Finset.mem_filter, Finset.mem_Ico] at hp
  exact prime_dvd_hansonH hp.2 (by omega) (by omega)

private theorem hansonH_step_le {n c₁ c₂ : ℕ}
    (hpoly : c₁ * ((n + 6) * (n + 5) * (n + 4) * (n + 3) * (n + 2) * (n + 1)) ≤
      432 * c₂ * ((n / 2 + 3) * (n / 2 + 2) * (n / 2 + 1) *
        ((n / 3 + 2) * (n / 3 + 1) * (n / 6 + 1)))) :
    c₁ * hansonH (n + 6) ≤ 432 * c₂ * hansonH n := by
  set P := (n + 6) * (n + 5) * (n + 4) * (n + 3) * (n + 2) * (n + 1)
  set Q := (n / 2 + 3) * (n / 2 + 2) * (n / 2 + 1) * ((n / 3 + 2) * (n / 3 + 1) * (n / 6 + 1))
  have hstep : hansonH (n + 6) * Q = hansonH n * P := by
    refine Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (hansonH_denom_ne_zero n)) ?_
    have h1 : Q * ((n / 2).factorial * (n / 3).factorial * (n / 6).factorial) =
        ((n + 6) / 2).factorial * ((n + 6) / 3).factorial * ((n + 6) / 6).factorial := by
      rw [show (n + 6) / 2 = n / 2 + 3 by omega, show (n + 6) / 3 = n / 3 + 2 by omega,
        show (n + 6) / 6 = n / 6 + 1 by omega]
      simp only [Nat.factorial_succ, Q]
      ring
    have h2 : P * n.factorial = (n + 6).factorial := by
      simp only [Nat.factorial_succ, P]
      ring
    calc
      hansonH (n + 6) * Q * ((n / 2).factorial * (n / 3).factorial * (n / 6).factorial)
        = hansonH (n + 6) * (((n + 6) / 2).factorial * ((n + 6) / 3).factorial *
            ((n + 6) / 6).factorial) := by rw [mul_assoc, h1]
      _ = P * (hansonH n * ((n / 2).factorial * (n / 3).factorial * (n / 6).factorial)) := by
          rw [hansonH_mul_denom, ← h2, hansonH_mul_denom]
      _ = hansonH n * P * ((n / 2).factorial * (n / 3).factorial * (n / 6).factorial) := by ring
  refine Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < Q)
  calc
    c₁ * hansonH (n + 6) * Q = c₁ * P * hansonH n := by
      rw [mul_assoc, hstep]
      ring
    _ ≤ 432 * c₂ * Q * hansonH n := Nat.mul_le_mul_right _ hpoly
    _ = 432 * c₂ * hansonH n * Q := by ring

private theorem le_mul_pow_of_step {f : ℕ → ℕ} {c : ℕ}
    (h : ∀ t, f (t + 1) ≤ c * f t) (q : ℕ) : f q ≤ f 0 * c ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    calc
      f (q + 1) ≤ c * f q := h q
      _ ≤ c * (f 0 * c ^ q) := Nat.mul_le_mul_left c ih
      _ = f 0 * c ^ (q + 1) := by rw [pow_succ', mul_left_comm]

private theorem hansonH_six_mul_bound (q : ℕ) : (6 * q + 1) * hansonH (6 * q) ≤ 432 ^ q := by
  have h := le_mul_pow_of_step (f := fun t => (6 * t + 1) * hansonH (6 * t)) (c := 432) ?_ q
  · simpa only [show (6 * 0 + 1) * hansonH (6 * 0) = 1 by decide, one_mul] using h
  · intro t
    rw [show 6 * (t + 1) = 6 * t + 6 by omega, ← mul_assoc]
    refine hansonH_step_le ?_
    rw [show 6 * t / 2 = 3 * t by omega, show 6 * t / 3 = 2 * t by omega,
      show 6 * t / 6 = t by omega]
    exact le_trans (Nat.le_add_right _
      ((6 * t + 1) * (6 * t + 6) * (6 * t + 4) * (6 * t + 3) * (6 * t + 2))) (le_of_eq (by ring))

private theorem hansonH_rem_pow_six_lt {q r : ℕ} (hr1 : 1 ≤ r) (hr4 : r ≤ 4) :
    hansonH (6 * q + r) ^ 6 < 432 ^ (6 * q + r) := by
  have hrec := le_mul_pow_of_step (f := fun t => hansonH (6 * t + r)) (c := 432) (fun t => by
    have h := hansonH_step_le (n := 6 * t + r) (c₁ := 1) (c₂ := 1) ?_
    · simpa only [show 6 * (t + 1) + r = 6 * t + r + 6 by omega, one_mul, mul_one] using h
    · rw [show (6 * t + r) / 2 = 3 * t + r / 2 by omega,
        show (6 * t + r) / 3 = 2 * t + r / 3 by omega, show (6 * t + r) / 6 = t by omega]
      interval_cases r
      · exact le_trans (Nat.le_add_right _
          ((6 * t + 6) * (6 * t + 4) * (6 * t + 3) * (6 * t + 2))) (le_of_eq (by ring))
      · exact le_trans (Nat.le_add_right _
          ((6 * t + 8) * (6 * t + 6) * (6 * t + 4) * (6 * t + 3))) (le_of_eq (by ring))
      · exact le_trans (Nat.le_add_right _
          ((6 * t + 9) * (6 * t + 8) * (6 * t + 6) * (6 * t + 4))) (le_of_eq (by ring))
      · exact le_trans (Nat.le_add_right _
          ((6 * t + 10) * (6 * t + 9) * (6 * t + 8) * (6 * t + 6))) (le_of_eq (by ring))) q
  have hbase : hansonH r ^ 6 < 432 ^ r := by interval_cases r <;> decide
  calc
    hansonH (6 * q + r) ^ 6
      ≤ (hansonH r * 432 ^ q) ^ 6 :=
        Nat.pow_le_pow_left (by simpa only [mul_zero, zero_add] using hrec) 6
    _ = hansonH r ^ 6 * 432 ^ (6 * q) := by rw [mul_pow, ← pow_mul, mul_comm q 6]
    _ < 432 ^ r * 432 ^ (6 * q) := Nat.mul_lt_mul_of_pos_right hbase (by positivity)
    _ = 432 ^ (6 * q + r) := by rw [← pow_add, add_comm]

private theorem primorial_pow_five_lt {m : ℕ} (hm : 1 ≤ m) :
    primorial m ^ 5 < 432 ^ m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm5 : m ≤ 5
    · interval_cases m <;> decide
    · set q := m / 6
      set r := m % 6
      have hmq : m = 6 * q + r := (Nat.div_add_mod m 6).symm
      by_cases hr5 : r = 5
      · have hP : primorial m ≤ primorial (q + 1) * hansonH (6 * (q + 1)) := by
          have hP_eq : primorial (6 * q + 6) = primorial (6 * q + 5) :=
            primorial_succ (by omega) ⟨3 * q + 2, by omega⟩
          simpa only [show m = 6 * q + 5 by omega, ← hP_eq, show 6 * (q + 1) = 6 * q + 6 by omega,
            show (6 * q + 6) / 6 = q + 1 by omega] using primorial_le_mul_hansonH (6 * q + 6)
        have hH5 : 432 * hansonH (6 * (q + 1)) ^ 5 < (432 ^ (q + 1)) ^ 5 :=
          calc
            432 * hansonH (6 * (q + 1)) ^ 5
              < ((6 * (q + 1) + 1) * hansonH (6 * (q + 1))) ^ 5 := by
                rw [mul_pow]
                exact Nat.mul_lt_mul_of_pos_right
                  (lt_of_lt_of_le (by decide : 432 < 13 ^ 5) (Nat.pow_le_pow_left (by omega) 5))
                  (pow_pos (hansonH_pos _) 5)
            _ ≤ (432 ^ (q + 1)) ^ 5 := Nat.pow_le_pow_left (hansonH_six_mul_bound (q + 1)) 5
        refine Nat.lt_of_mul_lt_mul_left (a := 432) ?_
        calc
          432 * primorial m ^ 5
            ≤ primorial (q + 1) ^ 5 * (432 * hansonH (6 * (q + 1)) ^ 5) := by
              rw [mul_left_comm, ← mul_pow]
              exact Nat.mul_le_mul_left 432 (Nat.pow_le_pow_left hP 5)
          _ < 432 ^ (q + 1) * (432 ^ (q + 1)) ^ 5 :=
              Nat.mul_lt_mul_of_lt_of_lt (ih (q + 1) (by omega) (by omega)) hH5
          _ = 432 * 432 ^ m := by
              rw [← pow_mul, ← pow_add, ← pow_succ', show q + 1 + (q + 1) * 5 = m + 1 by omega]
      · have hH6 : hansonH m ^ 6 < 432 ^ m := by
          rcases Nat.eq_zero_or_pos r with hr0 | hr1
          · have hlt : hansonH (6 * q) < 432 ^ q := by
              have h1 := hansonH_six_mul_bound q
              have hpos := hansonH_pos (6 * q)
              nlinarith
            rw [show m = 6 * q by omega, pow_mul']
            exact Nat.pow_lt_pow_left hlt (by decide)
          · exact hmq ▸ hansonH_rem_pow_six_lt hr1 (by omega)
        refine lt_of_pow_lt_pow_left₀ 6 (Nat.zero_le _) ?_
        calc
          (primorial m ^ 5) ^ 6
            ≤ (primorial q ^ 5) ^ 6 * (hansonH m ^ 6) ^ 5 := by
              rw [← pow_mul, ← pow_mul, ← pow_mul, ← mul_pow]
              exact Nat.pow_le_pow_left (primorial_le_mul_hansonH m) 30
          _ < (432 ^ q) ^ 6 * (432 ^ m) ^ 5 :=
              Nat.mul_lt_mul_of_lt_of_lt
                (Nat.pow_lt_pow_left (ih q (by omega) (by omega)) (by decide))
                (Nat.pow_lt_pow_left hH6 (by decide))
          _ ≤ (432 ^ m) ^ 6 := by
              rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_mul]
              exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Zero-`Real` three-term Hanson-style (`1 / 2 + 1 / 3 + 1 / 6`) primorial bounds: for every
`n ≥ 1`, `primorial n ^ 5 < 432 ^ n` (`432 ^ (1 / 5) ≈ 3.366 < 4`) and strictly
`primorial n < 4 ^ n` (strengthening Mathlib's `primorial_le_four_pow`). This 3-term truncation is
strictly weaker than D. Hanson's (1972) bound `primorial n < 3 ^ n`, which is not proved here. -/
theorem primorial_pow_five_lt_and_lt_four_pow {n : ℕ} (hn : 1 ≤ n) :
    primorial n ^ 5 < 432 ^ n ∧ primorial n < 4 ^ n :=
  ⟨primorial_pow_five_lt hn, primorial_lt_four_pow n (by omega)⟩

/-! ### Elementary `π(x)` bounds, Ramanujan's two-primes `iff`, and Bertrand–Chebyshev -/

private theorem card_primes_wheel_sieve {M x : ℕ} (hM : 2 ≤ M) (hx : 1 ≤ x) :
    ((Finset.range (x + 1)).filter Nat.Prime).card + 1 ≤
      ((Finset.range (M + 1)).filter (fun q => q.Prime ∧ q ∣ M)).card +
        ((Finset.range M).filter (Nat.Coprime · M)).card * (x / M) +
        (((Finset.range M).filter (Nat.Coprime · M)).filter (· ≤ x % M)).card := by
  let P := (Finset.range (M + 1)).filter (fun q => q.Prime ∧ q ∣ M)
  let R := (Finset.range M).filter (Nat.Coprime · M)
  let B := (Finset.range (x / M)).biUnion (fun k => R.image (fun r => M * k + r))
  let C := (R.filter (· ≤ x % M)).image (fun r => M * (x / M) + r)
  let T := P ∪ B ∪ C
  have hsub : (Finset.range (x + 1)).filter Nat.Prime ⊆ T \ {1} := by
    intro p hp
    simp only [T, P, B, C, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_union,
      Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hp ⊢
    refine ⟨?_, hp.2.ne_one⟩
    by_cases hpM : p ∣ M
    · exact Or.inl (Or.inl ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) hpM), hp.2, hpM⟩)
    · have hR : p % M ∈ R := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.mod_lt p (by omega)),
          (Nat.gcd_rec M p).symm.trans (hp.2.coprime_iff_not_dvd.mpr hpM).symm⟩
      by_cases hdiv : p / M < x / M
      · exact Or.inl (Or.inr ⟨p / M, hdiv, p % M, hR, Nat.div_add_mod p M⟩)
      · have hq : p / M = x / M := le_antisymm (Nat.div_le_div_right (by omega)) (by omega)
        have h1 := Nat.div_add_mod p M
        have h2 := Nat.div_add_mod x M
        rw [hq] at h1
        exact Or.inr ⟨p % M, ⟨hR, by omega⟩, h1⟩
  have h1R : 1 ∈ R :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.coprime_one_left M⟩
  have h1T : 1 ∈ T := by
    simp only [T, B, C, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
      Finset.mem_range]
    rcases Nat.eq_zero_or_pos (x / M) with hq0 | hqpos
    · have hdm := Nat.div_add_mod x M
      rw [hq0, mul_zero, zero_add] at hdm
      exact Or.inr ⟨1, ⟨h1R, by omega⟩, by rw [hq0, mul_zero, zero_add]⟩
    · exact Or.inl (Or.inr ⟨0, hqpos, 1, h1R, by omega⟩)
  have hcard : ((Finset.range (x + 1)).filter Nat.Prime).card ≤ T.card - 1 := by
    simpa only [Finset.card_singleton] using (Finset.card_le_card hsub).trans_eq
      (Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr h1T))
  have hB : B.card ≤ R.card * (x / M) :=
    Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun _ _ => Finset.card_image_le).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]))
  have hT : T.card ≤ P.card + B.card + C.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have hC : C.card ≤ (R.filter (· ≤ x % M)).card := Finset.card_image_le
  have hTpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨1, h1T⟩
  change ((Finset.range (x + 1)).filter Nat.Prime).card + 1 ≤
    P.card + R.card * (x / M) + (R.filter (· ≤ x % M)).card
  omega

private theorem card_primes_le_linear_of_wheel {M num den cP cR cRem : ℕ}
    (hM : 2 ≤ M) (hden : 0 < den) (hratio : cR * den = num * M)
    (hP : ((Finset.range (M + 1)).filter (fun q => q.Prime ∧ q ∣ M)).card = cP)
    (hR : ((Finset.range M).filter (Nat.Coprime · M)).card = cR)
    (hrem : ∀ r ∈ Finset.range M,
      (((Finset.range M).filter (Nat.Coprime · M)).filter (· ≤ r)).card ≤ num * r / den + cRem)
    (x : ℕ) :
    ((Finset.range (x + 1)).filter Nat.Prime).card ≤ num * x / den + (cP + cRem - 1) := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · rw [show ((Finset.range 1).filter Nat.Prime).card = 0 by decide]
    exact Nat.zero_le _
  · have h := card_primes_wheel_sieve (M := M) hM hx
    have hr := hrem (x % M) (Finset.mem_range.mpr (Nat.mod_lt x (by omega)))
    have hdiv : num * x / den = cR * (x / M) + num * (x % M) / den := by
      have hmul : num * x = den * (cR * (x / M)) + num * (x % M) := by
        calc num * x = num * (M * (x / M) + x % M) := by rw [Nat.div_add_mod]
          _ = (num * M) * (x / M) + num * (x % M) := by ring
          _ = den * (cR * (x / M)) + num * (x % M) := by
                rw [← hratio]
                ring
      rw [hmul, Nat.mul_add_div hden]
    rw [hP, hR] at h
    omega

/-- Sieving modulo `6` bounds the prime-counting function by `π(x) ≤ x / 3 + 2`. -/
protected theorem card_primes_le_div_three_add_two (x : ℕ) :
    ((Finset.range (x + 1)).filter Nat.Prime).card ≤ x / 3 + 2 := by
  simpa only [one_mul] using card_primes_le_linear_of_wheel (M := 6) (num := 1) (den := 3)
    (cP := 2) (cR := 2) (cRem := 1) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) x

/-- Sieving modulo `30` bounds the prime-counting function by `π(x) ≤ 4 * x / 15 + 4`. -/
protected theorem card_primes_le_four_fifteenths_add_four (x : ℕ) :
    ((Finset.range (x + 1)).filter Nat.Prime).card ≤ 4 * x / 15 + 4 :=
  card_primes_le_linear_of_wheel (M := 30) (num := 4) (den := 15) (cP := 3) (cR := 8) (cRem := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) x

/-- Elementary Wallis-type lower bound `4 ^ (2 * n) ≤ 4 * n * C(2 * n, n) ^ 2` for all `n ≥ 1`. -/
protected theorem four_pow_le_four_mul_centralBinom_sq {n : ℕ} (hn : 1 ≤ n) :
    4 ^ (2 * n) ≤ 4 * n * (n.centralBinom) ^ 2 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hsq : (k + 1) ^ 2 * (k + 1).centralBinom ^ 2 =
        4 * (2 * k + 1) ^ 2 * k.centralBinom ^ 2 := by
      rw [← mul_pow, Nat.succ_mul_centralBinom_succ]
      ring
    have hge : 4 * k * (k + 1) ≤ (2 * k + 1) ^ 2 :=
      le_trans (Nat.le_add_right _ 1) (le_of_eq (by ring))
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos k)
    calc
      (k + 1) * 4 ^ (2 * (k + 1))
        = 16 * (k + 1) * 4 ^ (2 * k) := by
          rw [Nat.mul_add, pow_add]
          ring
      _ ≤ 16 * (4 * k * (k + 1)) * k.centralBinom ^ 2 := by
          simpa only [mul_assoc, mul_left_comm] using Nat.mul_le_mul_left (16 * (k + 1)) ih
      _ ≤ 16 * (2 * k + 1) ^ 2 * k.centralBinom ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hge)
      _ = 4 * ((k + 1) ^ 2 * (k + 1).centralBinom ^ 2) := by
          rw [hsq]
          ring
      _ = (k + 1) * (4 * (k + 1) * (k + 1).centralBinom ^ 2) := by ring

private theorem centralBinom_le_of_card_primes_Ioc {n : ℕ} (hn : 3 ≤ n) :
    n.centralBinom ≤
      (2 * n) ^ (Nat.sqrt (2 * n) / 3 + 2 +
        ((Finset.Ioc n (2 * n)).filter Nat.Prime).card) * 4 ^ (2 * n / 3) := by
  rw [← Nat.prod_pow_factorization_centralBinom n]
  let f : ℕ → ℕ := fun p => p ^ n.centralBinom.factorization p
  let A := (Finset.range (2 * n + 1)).filter Nat.Prime
  have hA : ∏ p ∈ A, f p = ∏ p ∈ Finset.range (2 * n + 1), f p :=
    Finset.prod_filter_of_ne fun p _ h => by_contra fun hp =>
      h (by simp only [f, Nat.factorization_eq_zero_of_not_prime _ hp, pow_zero])
  rw [← hA, ← Finset.prod_filter_mul_prod_filter_not A (fun p => p ≤ Nat.sqrt (2 * n) ∨ n < p) f]
  refine Nat.mul_le_mul ?_ ?_
  · let Q1 := A.filter (fun p => p ≤ Nat.sqrt (2 * n) ∨ n < p)
    have hsub : Q1 ⊆ (Finset.range (Nat.sqrt (2 * n) + 1)).filter Nat.Prime ∪
        (Finset.Ioc n (2 * n)).filter Nat.Prime := fun p hp => by
      simp only [Q1, A, Finset.mem_filter, Finset.mem_range, Finset.mem_union,
        Finset.mem_Ioc] at hp ⊢
      rcases hp.2 with h | h
      · exact Or.inl ⟨by omega, hp.1.2⟩
      · exact Or.inr ⟨⟨h, by omega⟩, hp.1.2⟩
    have hpi := SylvesterSchurAndKummer.card_primes_le_div_three_add_two (Nat.sqrt (2 * n))
    calc
      ∏ p ∈ Q1, f p ≤ ∏ _p ∈ Q1, (2 * n) :=
        Finset.prod_le_prod fun p _ => Nat.pow_factorization_choose_le (by omega)
      _ = (2 * n) ^ Q1.card := Finset.prod_const (2 * n)
      _ ≤ _ := Nat.pow_le_pow_right (by omega)
          (((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans
            (Nat.add_le_add_right hpi _))
  · let Q2 := A.filter (fun p => ¬ (p ≤ Nat.sqrt (2 * n) ∨ n < p))
    have hQ2_eq : ∏ p ∈ Q2.filter (· ≤ 2 * n / 3), f p = ∏ p ∈ Q2, f p :=
      Finset.prod_filter_of_ne fun p hp hne => by_contra fun hgt => by
        simp only [Q2, A, Finset.mem_filter, Finset.mem_range, not_or, not_le, not_lt] at hp
        exact hne (by
          simp only [f, Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul (by omega)
            hp.2.2 (by omega), pow_zero])
    have hsub : Q2.filter (· ≤ 2 * n / 3) ⊆ (Finset.range (2 * n / 3 + 1)).filter Nat.Prime :=
      fun p hp => by
        simp only [Q2, A, Finset.mem_filter, Finset.mem_range] at hp ⊢
        exact ⟨by omega, hp.1.1.2⟩
    calc
      ∏ p ∈ Q2, f p = ∏ p ∈ Q2.filter (· ≤ 2 * n / 3), f p := hQ2_eq.symm
      _ ≤ ∏ p ∈ Q2.filter (· ≤ 2 * n / 3), p := Finset.prod_le_prod fun p hp => by
          simp only [Q2, A, Finset.mem_filter, Finset.mem_range, not_or, not_le] at hp
          exact (Nat.pow_le_pow_right hp.1.1.2.pos
            (Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp hp.1.2.1))).trans_eq (pow_one p)
      _ ≤ primorial (2 * n / 3) :=
          Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ =>
            (Finset.mem_filter.mp hp).2.one_le
      _ ≤ 4 ^ (2 * n / 3) := primorial_le_four_pow (2 * n / 3)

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
      a * (k + 2) ^ 3 ≤ 2 * (a * (k + 1) ^ 3) := by
        simpa only [mul_left_comm] using Nat.mul_le_mul_left a hratio
      _ ≤ 2 * (b * 2 ^ k) := Nat.mul_le_mul_left 2 ih
      _ = b * 2 ^ (k + 1) := by rw [pow_succ', mul_left_comm]

private theorem ramanujan_asymp_contradiction {s : ℕ} (hs : 17 ≤ s) :
    2 * (s + 1) ^ (4 * (s / 3 + 3) + 2) ≤ 4 ^ (2 * (s ^ 2 / 6)) := by
  have h3 : (s + 1) ^ 3 ≤ 2 ^ (s - 3) := by
    have h8 := SylvesterSchurAndKummer.mul_succ_cube_le_mul_two_pow (a := 8) (b := 1) (m₀ := 17)
      (by decide) hs (by decide)
    have hpow : 2 ^ s = 8 * 2 ^ (s - 3) := by
      rw [show (8 : ℕ) = 2 ^ 3 by rfl, ← pow_add, Nat.add_sub_of_le (by omega)]
    rw [one_mul, hpow] at h8
    exact Nat.le_of_mul_le_mul_left h8 (by decide)
  have hexp : 3 + (4 * (s / 3 + 3) + 2) * (s - 3) ≤ 12 * (s ^ 2 / 6) := by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hs
    rw [show 17 + u - 3 = 14 + u by omega]
    have hmul := Nat.mul_le_mul_right (14 + u)
      (show 3 * (4 * ((17 + u) / 3 + 3) + 2) ≤ 4 * (17 + u) + 42 by omega)
    nlinarith only [hmul, Nat.div_add_mod ((17 + u) ^ 2) 6,
      Nat.mod_lt ((17 + u) ^ 2) (by decide : 0 < 6)]
  refine le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (Nat.zero_le _) ?_
  calc
    (2 * (s + 1) ^ (4 * (s / 3 + 3) + 2)) ^ 3
      = 2 ^ 3 * ((s + 1) ^ 3) ^ (4 * (s / 3 + 3) + 2) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 3]
    _ ≤ 2 ^ 3 * (2 ^ (s - 3)) ^ (4 * (s / 3 + 3) + 2) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 _)
    _ ≤ 2 ^ (12 * (s ^ 2 / 6)) := by
        rw [← pow_mul, ← pow_add, mul_comm (s - 3)]
        exact Nat.pow_le_pow_right (by decide) hexp
    _ = (4 ^ (2 * (s ^ 2 / 6))) ^ 3 := by
        rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, ← pow_mul,
          show 2 * (2 * (s ^ 2 / 6) * 3) = 12 * (s ^ 2 / 6) by ring]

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
    have hsmall : ∀ m < 6, m ≠ 4 → ∀ a ∈ Finset.Ioc m (2 * m),
        ∀ b ∈ Finset.Ioc a (2 * m), ¬ (a.Prime ∧ b.Prime) := by decide
    exact hsmall n (by omega) (by omega) p₁ (Finset.mem_Ioc.mpr ⟨h1, by omega⟩) p₂
      (Finset.mem_Ioc.mpr ⟨h2, h3⟩) ⟨hp₁, hp₂⟩
  · rintro (rfl | hn6)
    · exact ⟨5, 7, by norm_num, by norm_num, by omega, by omega, by omega⟩
    · by_cases h144 : n ≤ 144
      · let pairs : List (ℕ × ℕ) :=
          [(7, 11), (11, 13), (13, 19), (19, 23), (23, 37), (37, 43), (43, 73), (73, 83),
           (83, 139), (139, 163), (163, 193)]
        have hch : pairs.foldr (fun (ab : ℕ × ℕ) acc => fun a => decide (ab.2 ≤ 2 * a) && acc ab.1)
            (fun a => decide (145 ≤ a)) 6 = true := rfl
        have hpr : ∀ ab ∈ pairs, ab.1.Prime ∧ ab.2.Prime ∧ ab.1 < ab.2 := by
          repeat (first | exact List.forall_mem_nil _ |
            refine List.forall_mem_cons.mpr ⟨by norm_num, ?_⟩)
        obtain ⟨lo, ab, hlo, hab, h1, h2⟩ :=
          SylvesterSchurAndKummer.exists_mem_of_ladder Prod.fst
            (fun a (ab : ℕ × ℕ) => decide (ab.2 ≤ 2 * a)) 145 (n := n) (by omega) 6 pairs hn6 hch
        obtain ⟨hp1, hp2, hlt⟩ := hpr ab hab
        exact ⟨ab.1, ab.2, hp1, hp2, h1, hlt, (of_decide_eq_true h2).trans (by omega)⟩
      · by_contra hno
        have hcard_le : ((Finset.Ioc n (2 * n)).filter Nat.Prime).card ≤ 1 := by
          by_contra hgt
          obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp
            (show 1 < ((Finset.Ioc n (2 * n)).filter Nat.Prime).card by omega)
          simp only [Finset.mem_filter, Finset.mem_Ioc] at ha hb
          rcases lt_or_gt_of_ne hab with h | h
          · exact hno ⟨a, b, ha.2, hb.2, ha.1.1, h, hb.1.2⟩
          · exact hno ⟨b, a, hb.2, ha.2, hb.1.1, h, ha.1.2⟩
        set s := Nat.sqrt (2 * n)
        have h2n_lt : 2 * n < (s + 1) ^ 2 := by simpa only [sq] using Nat.lt_succ_sqrt (2 * n)
        have hcb_ub : n.centralBinom ≤ (2 * n) ^ (s / 3 + 3) * 4 ^ (2 * n / 3) :=
          (centralBinom_le_of_card_primes_Ioc (by omega)).trans
            (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))
        have hdiv6 : s ^ 2 / 6 ≤ 2 * n / 6 :=
          Nat.div_le_div_right (by simpa only [sq] using Nat.sqrt_le (2 * n))
        have hlt : 4 ^ (2 * (s ^ 2 / 6)) < 2 * (s + 1) ^ (4 * (s / 3 + 3) + 2) := by
          refine Nat.lt_of_mul_lt_mul_right (a := 4 ^ (2 * (2 * n / 3))) ?_
          calc
            4 ^ (2 * (s ^ 2 / 6)) * 4 ^ (2 * (2 * n / 3))
              ≤ 4 ^ (2 * n) := by
                rw [← pow_add]
                exact Nat.pow_le_pow_right (by decide) (by omega)
            _ ≤ 4 * n * ((2 * n) ^ (s / 3 + 3) * 4 ^ (2 * n / 3)) ^ 2 :=
                (SylvesterSchurAndKummer.four_pow_le_four_mul_centralBinom_sq (by omega)).trans
                  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcb_ub 2))
            _ = (4 * n * (2 * n) ^ (2 * (s / 3 + 3))) * 4 ^ (2 * (2 * n / 3)) := by
                rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (s / 3 + 3) 2, mul_comm (2 * n / 3) 2,
                  ← mul_assoc]
            _ < (2 * (s + 1) ^ 2 * ((s + 1) ^ 2) ^ (2 * (s / 3 + 3))) * 4 ^ (2 * (2 * n / 3)) :=
                Nat.mul_lt_mul_of_pos_right
                  (Nat.mul_lt_mul_of_lt_of_le (by omega) (Nat.pow_le_pow_left h2n_lt.le _)
                    (by positivity)) (by positivity)
            _ = (2 * (s + 1) ^ (4 * (s / 3 + 3) + 2)) * 4 ^ (2 * (2 * n / 3)) := by
                rw [← pow_mul, mul_assoc 2, ← pow_add,
                  show 2 + 2 * (2 * (s / 3 + 3)) = 4 * (s / 3 + 3) + 2 by ring]
        exact absurd hlt (not_lt.mpr (ramanujan_asymp_contradiction (Nat.le_sqrt.mpr (by omega))))

/-- J. Bertrand (1845) and P. L. Chebyshev's (1852) theorem (strictly zero-`Real`, without
importing `Mathlib.NumberTheory.Bertrand`): for every `n ≥ 1`, there exists a prime `p`
satisfying `n < p ≤ 2 * n`. -/
theorem bertrand_chebyshev_exists_prime {n : ℕ} (hn : 1 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ 2 * n := by
  by_cases hn6 : 6 ≤ n
  · obtain ⟨p₁, _, hp₁, _, h1, h2, h3⟩ := (ramanujan_two_primes_Ioc_iff n).mpr (Or.inr hn6)
    exact ⟨p₁, hp₁, h1, by omega⟩
  · interval_cases n
    · exact ⟨2, by norm_num, by omega, by omega⟩
    · exact ⟨3, by norm_num, by omega, by omega⟩
    · exact ⟨5, by norm_num, by omega, by omega⟩
    · exact ⟨5, by norm_num, by omega, by omega⟩
    · exact ⟨7, by norm_num, by omega, by omega⟩

end Cslib.NumberTheory.SylvesterSchurAndKummer
