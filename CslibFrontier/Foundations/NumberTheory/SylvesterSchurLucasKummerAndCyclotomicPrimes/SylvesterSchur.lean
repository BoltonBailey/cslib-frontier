/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Interval.Finset.Nat

import CslibFrontier.Foundations.NumberTheory.SylvesterSchurLucasKummerAndCyclotomicPrimes.JacobsthalKazandzidis
import CslibFrontier.Foundations.NumberTheory.SylvesterSchurLucasKummerAndCyclotomicPrimes.PrimorialAndBertrand
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Sylvester–Schur Theorem via Erdős's Binomial Method

Strictly computable (`0` `noncomputable` public declarations), zero-`Real` and zero-`Complex`
(`assert_not_exists Real`, `assert_not_exists Complex`) formalization of J. J. Sylvester (1892) and
I. Schur's (1929) theorem following P. Erdős's (1934) elementary binomial-coefficient method:

* For all `1 ≤ k ≤ n`, both `∏ j ∈ Finset.Icc 1 k, (n + j)` and `(n + k).choose k` possess a
  prime divisor strictly exceeding `k`.

## Main results

* `Cslib.NumberTheory.SylvesterSchurAndKummer.sylvester_schur_theorem`: Sylvester–Schur prime
  divisor `> k` of `k` consecutive integers exceeding `k` and of `(n + k).choose k`.

## Implementation notes

Assuming for contradiction that every prime divisor of `m.choose k` (`m = n + k ≥ 2 k`) is at most
`k`, `choose_bound_A_and_B` gives two complementary upper bounds:
* **Bound A:** `m.choose k ≤ m ^ π(k)`.
* **Bound B:** `m.choose k ≤ m ^ π(√m) * primorial k`.

Small values of `k` and moderate ranges are discharged by direct witnesses and a prime ladder
(`ss_prime_ladder`). The remaining infinite `(k, m)` plane splits into four Erdős analytic
regimes, each proved in a dedicated helper lemma (`sylvester_schur_large_m_le_2000`,
`sylvester_schur_large_k_m_ge_8k`, `sylvester_schur_mid_region`, `sylvester_schur_low_region`),
using the three-term primorial bound `primorial_pow_five_lt_and_lt_four_pow` and the sieve bounds
from `PrimorialAndBertrand`.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.NumberTheory.SylvesterSchurAndKummer

open scoped BigOperators

/-! ### Binomial upper and lower bounds -/

private theorem choose_bound_A_and_B {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m)
    (hno : ∀ p : ℕ, p.Prime → k < p → ¬ p ∣ m.choose k) :
    m.choose k ≤ m ^ ((Finset.range (k + 1)).filter Nat.Prime).card ∧
      m.choose k ≤ m ^ ((Finset.range (Nat.sqrt m + 1)).filter Nat.Prime).card * primorial k := by
  have hm_pos : 0 < m := by omega
  rw [← Nat.prod_pow_factorization_choose m k hkm]
  let f : ℕ → ℕ := fun p => p ^ (m.choose k).factorization p
  let A := (Finset.range (k + 1)).filter Nat.Prime
  have hsupp : ∏ p ∈ Finset.range (m + 1), f p = ∏ p ∈ A, f p := by
    refine (Finset.prod_subset (fun p hp => Finset.mem_range.mpr ?_) fun p _ hpA => ?_).symm
    · have := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
      omega
    · by_cases hpr : p.Prime
      · have hgt : k < p := by
          by_contra hle
          exact hpA (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpr⟩)
        simp only [f, Nat.factorization_eq_zero_of_not_dvd (hno p hpr hgt), pow_zero]
      · simp only [f, Nat.factorization_eq_zero_of_not_prime _ hpr, pow_zero]
  have hpow_le : ∀ {S T : Finset ℕ}, S ⊆ T → ∏ p ∈ S, f p ≤ m ^ T.card := fun hST =>
    (Finset.prod_le_prod fun p _ => Nat.pow_factorization_choose_le hm_pos).trans
      ((Finset.prod_const m).le.trans (Nat.pow_le_pow_right hm_pos (Finset.card_le_card hST)))
  rw [hsupp]
  refine ⟨hpow_le (Finset.Subset.refl A), ?_⟩
  rw [← Finset.prod_filter_mul_prod_filter_not A (fun p => p ≤ Nat.sqrt m) f]
  refine Nat.mul_le_mul (hpow_le fun p hp => ?_) ?_
  · simp only [A, Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨by omega, hp.1.2⟩
  · calc
      ∏ p ∈ A.filter (fun p => ¬ p ≤ Nat.sqrt m), f p
        ≤ ∏ p ∈ A.filter (fun p => ¬ p ≤ Nat.sqrt m), p := Finset.prod_le_prod fun p hp => by
          simp only [A, Finset.mem_filter, Finset.mem_range] at hp
          exact (Nat.pow_le_pow_right hp.1.2.pos
            (Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (by omega)))).trans_eq (pow_one p)
      _ ≤ primorial k := Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ A)
          fun p hp _ => (Finset.mem_filter.mp hp).2.one_le

private theorem choose_div_pow_mono {k r : ℕ} (hr : r ≤ k) :
    ∀ {m₁ m₂ : ℕ}, k ≤ m₁ → m₁ ≤ m₂ →
      m₁.choose k * m₂ ^ r ≤ m₂.choose k * m₁ ^ r := by
  intro m₁ m₂ _ hle
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos k)
  rw [← mul_assoc, ← mul_assoc, ← Nat.descFactorial_eq_factorial_mul_choose,
    ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range,
    Nat.descFactorial_eq_prod_range, ← Finset.prod_range_mul_prod_Ico _ hr,
    ← Finset.prod_range_mul_prod_Ico _ hr, mul_right_comm,
    mul_right_comm _ (∏ j ∈ Finset.Ico r k, _)]
  refine Nat.mul_le_mul ?_ (Finset.prod_le_prod fun j _ => Nat.sub_le_sub_right hle j)
  have hpow : ∀ n : ℕ, n ^ r = ∏ _j ∈ Finset.range r, n := fun n => by
    rw [Finset.prod_const, Finset.card_range]
  rw [hpow m₂, hpow m₁, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun j _ => ?_
  rw [Nat.sub_mul, Nat.sub_mul, mul_comm m₁ m₂]
  exact Nat.sub_le_sub_left (Nat.mul_le_mul_left j hle) (m₂ * m₁)

private theorem choose_gt_pow_of_le {k r m₁ m₂ : ℕ} (hr : r ≤ k) (hk : 1 ≤ k) (hkm : k ≤ m₁)
    (hle : m₁ ≤ m₂) (hgt : m₁ ^ r < m₁.choose k) : m₂ ^ r < m₂.choose k := by
  have hmono := choose_div_pow_mono hr hkm hle
  have hlt : m₂ ^ r * m₁ ^ r < m₁.choose k * m₂ ^ r := by
    rw [mul_comm (m₂ ^ r)]
    exact Nat.mul_lt_mul_of_pos_right hgt (pow_pos (by omega) r)
  exact Nat.lt_of_mul_lt_mul_right (a := m₁ ^ r) (hlt.trans_le hmono)

private theorem choose_ge_pow_of_mul_le {m k t : ℕ} (ht : t * k ≤ m) :
    t ^ k ≤ m.choose k := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp
  · rcases Nat.eq_zero_or_pos t with rfl | htpos
    · simp [zero_pow hkpos.ne']
    · have h1 : m ^ k ≤ m.choose k * k ^ k := by
        simpa only [Nat.choose_self, one_mul] using
          choose_div_pow_mono le_rfl le_rfl (le_trans (Nat.le_mul_of_pos_left k htpos) ht)
      exact Nat.le_of_mul_le_mul_right
        ((mul_pow t k k ▸ Nat.pow_le_pow_left ht k).trans h1) (pow_pos hkpos k)

private theorem choose_mul_ge_pow_of_ratio {a C m k₀ : ℕ} (hm : 2 ≤ m)
    (hbase : ∀ k ≤ k₀, a ^ k ≤ C * (m * k).choose k)
    (hratio : a * ∏ j ∈ Finset.Icc 1 (m - 1), ((m - 1) * k₀ + j) ≤
      m * ∏ j ∈ Finset.Icc 1 (m - 1), (m * k₀ + j)) (k : ℕ) :
    a ^ k ≤ C * (m * k).choose k := by
  rcases le_or_gt k k₀ with hk | hlt
  · exact hbase k hk
  · set d := m - 1
    let P (x : ℕ) := ∏ j ∈ Finset.Icc 1 d, (x + j)
    have hmd : m = d + 1 := by omega
    have hfac_add : ∀ x r : ℕ, (x + r).factorial = (∏ j ∈ Finset.Icc 1 r, (x + j)) * x.factorial :=
      fun x r => by
        rw [← SylvesterSchurAndKummer.choose_add_mul_factorial]
        simpa only [Nat.add_sub_cancel] using
          (Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left r x)).symm
    have hch : ∀ s : ℕ, (m * s).choose s * (s.factorial * (d * s).factorial) = (m * s).factorial :=
      fun s => by
        have h := Nat.choose_mul_factorial_mul_factorial
          (Nat.le_mul_of_pos_left s (by omega : 0 < m))
        rwa [show m * s - s = d * s by rw [hmd, Nat.add_mul, one_mul, Nat.add_sub_cancel],
          mul_assoc] at h
    have hge : k₀ ≤ k := le_of_lt hlt
    clear hlt
    induction k, hge using Nat.le_induction with
    | base => exact hbase k₀ le_rfl
    | succ t ht ih =>
      have hprod_mono : P (m * k₀) * P (d * t) ≤ P (d * k₀) * P (m * t) := by
        dsimp only [P]
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_le_prod fun j _ => ?_
        obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht
        refine le_trans (Nat.le_add_right _ (j * u)) (le_of_eq ?_)
        rw [hmd]
        ring
      have hid : P (d * t) * (m * (t + 1)).choose (t + 1) = (m * P (m * t)) * (m * t).choose t := by
        refine Nat.eq_of_mul_eq_mul_right
          (by positivity : 0 < (t + 1) * (t.factorial * (d * t).factorial)) ?_
        calc
          P (d * t) * (m * (t + 1)).choose (t + 1) * ((t + 1) * (t.factorial * (d * t).factorial))
            = (m * (t + 1)).choose (t + 1) * ((t + 1).factorial * (d * (t + 1)).factorial) := by
              rw [Nat.factorial_succ t, Nat.mul_succ d t, hfac_add]
              ring
          _ = (∏ j ∈ Finset.Icc 1 m, (m * t + j)) * (m * t).factorial := by
              rw [hch (t + 1), Nat.mul_succ, hfac_add]
          _ = m * P (m * t) * (m * t).choose t * ((t + 1) * (t.factorial * (d * t).factorial)) := by
              rw [hmd, Finset.prod_Icc_succ_top (by omega), ← hmd, ← hch t]
              ring
      have hpos : ∀ x : ℕ, 0 < P x := fun x => Finset.prod_pos fun j hj => by grind
      have hstep : a * (m * t).choose t ≤ (m * (t + 1)).choose (t + 1) := by
        refine Nat.le_of_mul_le_mul_left (c := P (m * k₀) * P (d * t)) ?_
          (mul_pos (hpos (m * k₀)) (hpos (d * t)))
        calc
          P (m * k₀) * P (d * t) * (a * (m * t).choose t)
            ≤ (a * P (d * k₀)) * (P (m * t) * (m * t).choose t) := by
              simpa only [mul_assoc, mul_left_comm] using
                Nat.mul_le_mul_right (a * (m * t).choose t) hprod_mono
          _ ≤ (m * P (m * k₀)) * (P (m * t) * (m * t).choose t) :=
              Nat.mul_le_mul_right _ hratio
          _ = P (m * k₀) * P (d * t) * (m * (t + 1)).choose (t + 1) := by
              rw [show m * P (m * k₀) * (P (m * t) * (m * t).choose t) =
                P (m * k₀) * (m * P (m * t) * (m * t).choose t) by ring, ← hid]
              ring
      calc
        a ^ (t + 1) = a * a ^ t := pow_succ' a t
        _ ≤ C * (a * (m * t).choose t) :=
            (Nat.mul_le_mul_left a ih).trans (le_of_eq (mul_left_comm _ _ _))
        _ ≤ C * (m * (t + 1)).choose (t + 1) := Nat.mul_le_mul_left C hstep

private theorem ten_mul_choose_eight_ge (k : ℕ) : 18 ^ k ≤ 10 * (8 * k).choose k :=
  choose_mul_ge_pow_of_ratio (m := 8) (k₀ := 4) (by decide)
    (fun j hj => by interval_cases j <;> decide) (by decide) k

private theorem six_pow_four_mul_choose_three_ge (k : ℕ) :
    6 ^ k ≤ 6 ^ 4 * (3 * k).choose k :=
  choose_mul_ge_pow_of_ratio (m := 3) (k₀ := 4) (by decide)
    (fun j hj => by interval_cases j <;> decide) (by decide) k

/-! ### Asymptotic inequalities and prime ladder -/

private theorem sqrt_mul_bounds {a k m b : ℕ} (ha : 0 < a) (hb : b ^ 2 ≤ a * k)
    (hm : m < a * k) :
    b ≤ Nat.sqrt (a * k) ∧
      Nat.sqrt (a * k) ^ 2 / a ≤ k ∧
      m < (Nat.sqrt (a * k) + 1) ^ 2 ∧
      Nat.sqrt m ≤ Nat.sqrt (a * k) := by
  set u := Nat.sqrt (a * k)
  have h1 : u ^ 2 ≤ a * k := by simpa only [sq] using Nat.sqrt_le (a * k)
  have h2 : a * k < (u + 1) ^ 2 := by simpa only [sq] using Nat.lt_succ_sqrt (a * k)
  refine ⟨Nat.le_sqrt.mpr (by simpa only [sq] using hb),
    (Nat.div_le_iff_le_mul_add_pred ha).mpr (by omega), by omega, Nat.sqrt_le_sqrt (by omega)⟩

private theorem succ_cube_le_two_pow_div {d e m₀ u : ℕ} (hd : 0 < d) (hm₀ : 3 ≤ m₀)
    (hu : d * m₀ ≤ u) (hbase : d ^ 3 * (m₀ + 1) ^ 3 ≤ 2 ^ e * 2 ^ m₀) :
    (u + 1) ^ 3 ≤ 2 ^ (u / d + e) := by
  have hm : m₀ ≤ u / d := (Nat.le_div_iff_mul_le hd).mpr (mul_comm d m₀ ▸ hu)
  have hlt : u < d * (u / d + 1) := Nat.lt_mul_div_succ u hd
  calc
    (u + 1) ^ 3 ≤ (d * (u / d + 1)) ^ 3 := Nat.pow_le_pow_left hlt 3
    _ = d ^ 3 * (u / d + 1) ^ 3 := mul_pow _ _ 3
    _ ≤ 2 ^ e * 2 ^ (u / d) := SylvesterSchurAndKummer.mul_succ_cube_le_mul_two_pow hm₀ hm hbase
    _ = 2 ^ (u / d + e) := by rw [← pow_add, add_comm]

private theorem choose_pow_five_lt_of_bound_B {k m u : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hmu : m < (u + 1) ^ 2) (hsu : Nat.sqrt m ≤ u)
    (hB : m.choose k ≤ m ^ ((Finset.range (Nat.sqrt m + 1)).filter Nat.Prime).card * primorial k) :
    m.choose k ^ 5 < (u + 1) ^ (10 * (u / 3 + 2)) * 432 ^ k := by
  have hpi := SylvesterSchurAndKummer.card_primes_le_div_three_add_two (Nat.sqrt m)
  have hprim := (primorial_pow_five_lt_and_lt_four_pow hk).1
  have hm_le : m ^ (Nat.sqrt m / 3 + 2) ≤ (u + 1) ^ (2 * (u / 3 + 2)) :=
    calc
      m ^ (Nat.sqrt m / 3 + 2) ≤ m ^ (u / 3 + 2) := Nat.pow_le_pow_right hm (by omega)
      _ ≤ ((u + 1) ^ 2) ^ (u / 3 + 2) := Nat.pow_le_pow_left hmu.le _
      _ = (u + 1) ^ (2 * (u / 3 + 2)) := (pow_mul _ _ _).symm
  calc
    m.choose k ^ 5
      ≤ (m ^ (Nat.sqrt m / 3 + 2) * primorial k) ^ 5 :=
        Nat.pow_le_pow_left
          (hB.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hm hpi))) 5
    _ = (m ^ (Nat.sqrt m / 3 + 2)) ^ 5 * primorial k ^ 5 := mul_pow _ _ 5
    _ ≤ ((u + 1) ^ (2 * (u / 3 + 2))) ^ 5 * primorial k ^ 5 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm_le 5)
    _ < ((u + 1) ^ (2 * (u / 3 + 2))) ^ 5 * 432 ^ k :=
        Nat.mul_lt_mul_of_pos_left hprim (by positivity)
    _ = (u + 1) ^ (10 * (u / 3 + 2)) * 432 ^ k := by
        rw [← pow_mul, show 2 * (u / 3 + 2) * 5 = 10 * (u / 3 + 2) by ring]

private theorem ss_r3_asymp {u : ℕ} (hu : 45 ≤ u) :
    6 ^ 20 * (u + 1) ^ (10 * (u / 3 + 2)) < 18 ^ (u ^ 2 / 8) := by
  have h3 : (u + 1) ^ 3 ≤ 2 ^ (u / 4 + 6) :=
    succ_cube_le_two_pow_div (d := 4) (e := 6) (m₀ := 11) (by decide) (by decide) (by omega)
      (by norm_num)
  have hexp : 312 + 20 * ((u / 3 + 2) * (u / 4 + 6)) ≤ 25 * (u ^ 2 / 8) := by
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hu
    have hmul := Nat.mul_le_mul (show 3 * ((45 + v) / 3 + 2) ≤ 45 + v + 6 by omega)
      (show 4 * ((45 + v) / 4 + 6) ≤ 45 + v + 24 by omega)
    nlinarith only [hmul, Nat.div_add_mod ((45 + v) ^ 2) 8,
      Nat.mod_lt ((45 + v) ^ 2) (by decide : 0 < 8)]
  refine lt_of_pow_lt_pow_left₀ 6 (Nat.zero_le _) ?_
  calc
    (6 ^ 20 * (u + 1) ^ (10 * (u / 3 + 2))) ^ 6
      = (6 ^ 5) ^ 24 * ((u + 1) ^ 3) ^ (20 * (u / 3 + 2)) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
        congr 2
        ring
    _ < (2 ^ 13) ^ 24 * (2 ^ (u / 4 + 6)) ^ (20 * (u / 3 + 2)) :=
        Nat.mul_lt_mul_of_lt_of_le (Nat.pow_lt_pow_left (by norm_num) (by decide))
          (Nat.pow_le_pow_left h3 _) (by positivity)
    _ ≤ (2 ^ 25) ^ (u ^ 2 / 8) := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_mul,
          show 13 * 24 + (u / 4 + 6) * (20 * (u / 3 + 2)) =
            312 + 20 * ((u / 3 + 2) * (u / 4 + 6)) by ring]
        exact Nat.pow_le_pow_right (by decide) hexp
    _ ≤ (18 ^ 6) ^ (u ^ 2 / 8) := Nat.pow_le_pow_left (by norm_num) _
    _ = (18 ^ (u ^ 2 / 8)) ^ 6 := by rw [← pow_mul, ← pow_mul, mul_comm]

private theorem ss_r4_asymp {u : ℕ} (hu : 53 ≤ u) :
    32 * 729 ^ (u ^ 2 / 3) * (u + 1) ^ (20 * (u / 3 + 2) + 10) < 4096 ^ (u ^ 2 / 3) := by
  by_cases hu55 : u ≤ 55
  · set E := 20 * (u / 3 + 2) + 10
    set c := (E + 2) / 3
    have hc1 : 3 + 7 * c ≤ u ^ 2 / 3 := by
      dsimp only [c, E]
      interval_cases u <;> norm_num
    obtain ⟨r, hr⟩ : ∃ r, u ^ 2 / 3 = 3 + 7 * c + r := ⟨u ^ 2 / 3 - (3 + 7 * c), by omega⟩
    have h32 : 32 * 729 ^ 3 < 4096 ^ 3 := by norm_num
    have h56 : 56 ^ 3 * 729 ^ 7 < 4096 ^ 7 := by norm_num
    calc
      32 * 729 ^ (u ^ 2 / 3) * (u + 1) ^ E
        ≤ 32 * 729 ^ (u ^ 2 / 3) * 56 ^ (3 * c) :=
          Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega) _).trans
            (Nat.pow_le_pow_right (by decide) (by omega)))
      _ = (32 * 729 ^ 3) * (56 ^ 3 * 729 ^ 7) ^ c * 729 ^ r := by
          rw [hr, pow_add, pow_add, mul_pow, ← pow_mul, ← pow_mul]
          ac_rfl
      _ < 4096 ^ 3 * (4096 ^ 7) ^ c * 4096 ^ r :=
          Nat.mul_lt_mul_of_lt_of_le
            (Nat.mul_lt_mul_of_lt_of_le h32 (Nat.pow_le_pow_left h56.le c) (by positivity))
            (Nat.pow_le_pow_left (by decide) _) (by positivity)
      _ = 4096 ^ (u ^ 2 / 3) := by rw [hr, pow_add, pow_add, ← pow_mul]
  · have h3 : (u + 1) ^ 3 ≤ 2 ^ (u / 6 + 9) :=
      succ_cube_le_two_pow_div (d := 6) (e := 9) (m₀ := 9) (by decide) (by decide) (by omega)
        (by norm_num)
    have hexp : 5 * (15 + (20 * (u / 3 + 2) + 10) * (u / 6 + 9)) ≤ 36 * (u ^ 2 / 3) := by
      by_cases hu59 : u ≤ 59
      · interval_cases u <;> norm_num
      · obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le (show 60 ≤ u by omega)
        have hmul := Nat.mul_le_mul
          (show 3 * (20 * ((60 + v) / 3 + 2) + 10) ≤ 20 * (60 + v) + 150 by omega)
          (show 6 * ((60 + v) / 6 + 9) ≤ 60 + v + 54 by omega)
        nlinarith only [hmul, Nat.div_add_mod ((60 + v) ^ 2) 3,
          Nat.mod_lt ((60 + v) ^ 2) (by decide : 0 < 3)]
    have hpow3 : (32 * (u + 1) ^ (20 * (u / 3 + 2) + 10)) ^ 3 ≤
        2 ^ (15 + (20 * (u / 3 + 2) + 10) * (u / 6 + 9)) := by
      rw [show (32 : ℕ) = 2 ^ 5 by rfl, mul_pow, ← pow_mul 2 5 3, show 5 * 3 = 15 by rfl,
        ← pow_mul (u + 1), mul_comm (20 * (u / 3 + 2) + 10) 3, pow_mul (u + 1) 3, pow_add 2 15,
        mul_comm (20 * (u / 3 + 2) + 10) (u / 6 + 9), pow_mul 2]
      exact Nat.mul_le_mul_left (2 ^ 15) (Nat.pow_le_pow_left h3 _)
    refine lt_of_pow_lt_pow_left₀ 15 (Nat.zero_le _) ?_
    calc
      (32 * 729 ^ (u ^ 2 / 3) * (u + 1) ^ (20 * (u / 3 + 2) + 10)) ^ 15
        = (729 ^ 5) ^ (3 * (u ^ 2 / 3)) * ((32 * (u + 1) ^ (20 * (u / 3 + 2) + 10)) ^ 3) ^ 5 := by
          rw [mul_right_comm 32, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
            show 3 * 5 = 15 by rfl, show 5 * (3 * (u ^ 2 / 3)) = u ^ 2 / 3 * 15 by ring,
            mul_comm]
      _ ≤ (729 ^ 5 * 2 ^ 12) ^ (3 * (u ^ 2 / 3)) := by
          rw [mul_pow (729 ^ 5)]
          refine Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hpow3 5).trans ?_)
          rw [← pow_mul, ← pow_mul, mul_comm _ 5,
            show 12 * (3 * (u ^ 2 / 3)) = 36 * (u ^ 2 / 3) by ring]
          exact Nat.pow_le_pow_right (by decide) hexp
      _ < (4096 ^ (u ^ 2 / 3)) ^ 15 := by
          rw [← pow_mul 4096, show u ^ 2 / 3 * 15 = 5 * (3 * (u ^ 2 / 3)) by ring, pow_mul 4096]
          have : 56 ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left (by omega) 2
          exact Nat.pow_lt_pow_left (by norm_num) (by omega)

private theorem ss_r2_large_k {k s : ℕ} (hk : 2001 ≤ k) (hsk : s ^ 4 < k ^ 3) :
    (s + 1) ^ (10 * (s / 3 + 2)) < 75 ^ k := by
  have hpow_6k : ∀ d : ℕ, s + 1 ≤ 2 ^ d → d * (10 * (s / 3 + 2)) ≤ 6 * k →
      (s + 1) ^ (10 * (s / 3 + 2)) < 75 ^ k := fun d h1 h2 =>
    calc
      (s + 1) ^ (10 * (s / 3 + 2))
        ≤ (2 ^ d) ^ (10 * (s / 3 + 2)) := Nat.pow_le_pow_left h1 _
      _ ≤ 2 ^ (6 * k) := by
          rw [← pow_mul]
          exact Nat.pow_le_pow_right (by decide) h2
      _ < 75 ^ k := by
          rw [pow_mul]
          exact Nat.pow_lt_pow_left (by decide) (by omega)
  by_cases hs144 : s ≤ 144
  · exact hpow_6k 8 (by omega) (by omega)
  · by_cases hs511 : s ≤ 511
    · have h5k : 5 * s + 30 < k := by
        refine lt_of_pow_lt_pow_left₀ 3 (Nat.zero_le _) ?_
        refine lt_of_le_of_lt ?_ hsk
        refine Nat.le_of_mul_le_mul_left ?_ (by norm_num : 0 < 20 ^ 3)
        calc
          20 ^ 3 * (5 * s + 30) ^ 3 = (20 * (5 * s + 30)) ^ 3 := (mul_pow _ _ 3).symm
          _ ≤ (105 * s) ^ 3 := Nat.pow_le_pow_left (by omega) 3
          _ = 105 ^ 3 * s ^ 3 := mul_pow _ _ 3
          _ ≤ 20 ^ 3 * 145 * s ^ 3 := Nat.mul_le_mul_right _ (by norm_num)
          _ ≤ 20 ^ 3 * s ^ 4 := by
              rw [show s ^ 4 = s * s ^ 3 by ring, mul_assoc]
              exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      exact hpow_6k 9 (by omega) (by omega)
    · set b := Nat.log 2 s
      have hb9 : 9 ≤ b := Nat.le_log_of_pow_le (by decide) (by omega)
      have hbs : 2 ^ b ≤ s := Nat.pow_log_le_self 2 (by omega)
      have h8 := SylvesterSchurAndKummer.mul_succ_cube_le_mul_two_pow (a := 8) (b := 27) (m₀ := 9)
        (by decide) hb9 (by decide)
      have h6k : 4 * (b + 1) * s ≤ 6 * k := by
        refine le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (Nat.zero_le _) ?_
        calc
          (4 * (b + 1) * s) ^ 3 = 8 * (8 * (b + 1) ^ 3) * s ^ 3 := by ring
          _ ≤ 8 * (27 * 2 ^ b) * s ^ 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 h8)
          _ ≤ 8 * (27 * s) * s ^ 3 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left 27 hbs))
          _ = 216 * s ^ 4 := by ring
          _ ≤ (6 * k) ^ 3 := by
              rw [show (6 * k) ^ 3 = 216 * k ^ 3 by ring]
              exact Nat.mul_le_mul_left 216 hsk.le
      refine hpow_6k (b + 1) (Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (by decide) s)) ?_
      have h10 : (b + 1) * (10 * (s / 3 + 2)) ≤ (b + 1) * (4 * s) :=
        Nat.mul_le_mul_left (b + 1) (by omega)
      have heq : (b + 1) * (4 * s) = 4 * (b + 1) * s := by ring
      omega

private theorem ss_prime_ladder {k n : ℕ}
    (hreg : (8 ≤ k ∧ k ≤ 253 ∧ k ≤ n ∧ n < 7 * k) ∨ (254 ≤ k ∧ k ≤ 936 ∧ k ≤ n ∧ n < 2 * k)) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ n + k := by
  let ps : List ℕ :=
    [11, 19, 23, 31, 37, 43, 47, 53, 61, 67, 73, 83, 89, 101, 113, 127, 139, 157, 179, 199,
     227, 257, 293, 331, 379, 433, 491, 557, 631, 719, 821, 937, 1069, 1217, 1381, 1579,
     1783, 1987]
  let step (a : ℕ) : ℕ := a + if a < 1771 then max 8 (a / 7 + 1) else max 254 (a / 2 + 1)
  have hstep_le : ∀ a : ℕ, a ≤ n → step a ≤ n + k := by
    intro a ha
    dsimp only [step]
    split_ifs <;> rcases hreg with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
  have hch : ps.foldr (fun p acc => fun a => decide (p ≤ step a) && acc p)
      (fun a => decide (1872 ≤ a)) 8 = true := rfl
  have hpr : ∀ p ∈ ps, p.Prime := by
    repeat (first | exact List.forall_mem_nil _ | refine List.forall_mem_cons.mpr ⟨by norm_num, ?_⟩)
  obtain ⟨lo, p, hlo, hp, hnp, hple⟩ :=
    SylvesterSchurAndKummer.exists_mem_of_ladder id
      (fun a p => decide (p ≤ step a)) 1872 (n := n)
      (by rcases hreg with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega) 8 ps
      (by rcases hreg with ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega) hch
  exact ⟨p, hpr p hp, hnp, (of_decide_eq_true hple).trans (hstep_le lo hlo)⟩

/-! ### Erdős's four analytic contradiction regimes and main theorem -/

private theorem sylvester_schur_large_m_le_2000 {k m : ℕ} (hk8 : 8 ≤ k) (hk2000 : k ≤ 2000)
    (hm8k : 8 * k ≤ m)
    (hA : m.choose k ≤ m ^ ((Finset.range (k + 1)).filter Nat.Prime).card) : False := by
  have hbound : ∃ r : ℕ, r ≤ k ∧ ((Finset.range (k + 1)).filter Nat.Prime).card ≤ r ∧
      10 * (8 * k) ^ r < 18 ^ k := by
    by_cases hk12 : k ≤ 12
    · have htab : ∀ j ∈ Finset.Icc 8 12,
          ((Finset.range (j + 1)).filter Nat.Prime).card ≤ 5 ∧ 10 * (8 * j) ^ 5 < 18 ^ j := by
        decide
      obtain ⟨hpi5, h18⟩ := htab k (Finset.mem_Icc.mpr ⟨hk8, hk12⟩)
      exact ⟨5, by omega, hpi5, h18⟩
    · refine ⟨4 * k / 15 + 4, by omega,
        SylvesterSchurAndKummer.card_primes_le_four_fifteenths_add_four k, ?_⟩
      have hrat_lem : ∀ (lo B ratio : ℕ), 1 ≤ lo → lo ≤ k → 8 * k ≤ B →
          ratio * B ^ 4 ≤ 18 ^ 15 → 10 ^ 15 * B ^ 60 < ratio ^ lo →
          10 * (8 * k) ^ (4 * k / 15 + 4) < 18 ^ k := by
        intro lo B ratio hlo1 hlo hB hmul hbase
        have hBpos : 0 < B := by omega
        have hrpos : 0 < ratio := Nat.pos_of_ne_zero fun h0 => by
          rw [h0, zero_pow (by omega)] at hbase
          omega
        refine lt_of_pow_lt_pow_left₀ 15 (Nat.zero_le _) ?_
        calc
          (10 * (8 * k) ^ (4 * k / 15 + 4)) ^ 15
            ≤ 10 ^ 15 * B ^ (4 * k + 60) := by
              rw [mul_pow, ← pow_mul, mul_comm _ 15]
              exact Nat.mul_le_mul_left _
                ((Nat.pow_le_pow_left hB _).trans (Nat.pow_le_pow_right hBpos (by omega)))
          _ = (10 ^ 15 * B ^ 60) * (B ^ 4) ^ k := by
              rw [pow_add, ← pow_mul]
              ac_rfl
          _ < ratio ^ k * (B ^ 4) ^ k :=
              Nat.mul_lt_mul_of_pos_right
                (hbase.trans_le (Nat.pow_le_pow_right hrpos hlo)) (by positivity)
          _ ≤ (18 ^ k) ^ 15 := by
              rw [← mul_pow, ← pow_mul, mul_comm k 15, pow_mul]
              exact Nat.pow_le_pow_left hmul k
      by_cases hk18 : k ≤ 18
      · interval_cases k <;> norm_num
      · by_cases hk30 : k ≤ 30
        · exact hrat_lem 19 240 2033492662 (by decide) (by omega) (by omega)
            (by norm_num) (by norm_num)
        · by_cases hk64 : k ≤ 64
          · exact hrat_lem 31 512 98176542 (by decide) (by omega) (by omega)
              (by norm_num) (by norm_num)
          · by_cases hk250 : k ≤ 250
            · exact hrat_lem 65 2000 421665 (by decide) (by omega) (by omega)
                (by norm_num) (by norm_num)
            · exact hrat_lem 251 16000 102 (by decide) (by omega) (by omega)
                (by norm_num) (by norm_num)
  obtain ⟨r, hrk, hpi, h18⟩ := hbound
  have h10 := ten_mul_choose_eight_ge k
  have hgt := choose_gt_pow_of_le (k := k) (r := r) (m₁ := 8 * k) (m₂ := m) hrk (by omega)
    (by omega) hm8k (by omega)
  have hA' : m.choose k ≤ m ^ r := hA.trans (Nat.pow_le_pow_right (by omega) hpi)
  omega

private theorem sylvester_schur_large_k_m_ge_8k {k m : ℕ} (hk2001 : 2001 ≤ k) (hm8k : 8 * k ≤ m)
    (hA : m.choose k ≤ m ^ ((Finset.range (k + 1)).filter Nat.Prime).card)
    (hB : m.choose k ≤ m ^ ((Finset.range (Nat.sqrt m + 1)).filter Nat.Prime).card * primorial k) :
    False := by
  by_cases hm3 : k ^ 3 ≤ m ^ 2
  · have hmk : m ^ k ≤ k ^ k * m ^ (4 * k / 15 + 4) := by
      have h1 : m ^ k ≤ k ^ k * m.choose k := by
        simpa only [Nat.choose_self, one_mul, mul_comm (m.choose k)] using
          choose_div_pow_mono le_rfl le_rfl (show k ≤ m by omega)
      exact h1.trans (Nat.mul_le_mul_left _ (hA.trans (Nat.pow_le_pow_right (by omega)
        (SylvesterSchurAndKummer.card_primes_le_four_fifteenths_add_four k))))
    have hsub : m ^ (k - (4 * k / 15 + 4)) ≤ k ^ k := by
      refine Nat.le_of_mul_le_mul_right ?_ (pow_pos (by omega : 0 < m) (4 * k / 15 + 4))
      rwa [← pow_add, Nat.sub_add_cancel (by omega)]
    have hgt : k ^ (2 * k) < (m ^ 2) ^ (k - (4 * k / 15 + 4)) :=
      calc
        k ^ (2 * k) < (k ^ 3) ^ (k - (4 * k / 15 + 4)) := by
          rw [← pow_mul]
          exact Nat.pow_lt_pow_right (by omega) (by omega)
        _ ≤ (m ^ 2) ^ (k - (4 * k / 15 + 4)) := Nat.pow_le_pow_left hm3 _
    have hsq : (m ^ 2) ^ (k - (4 * k / 15 + 4)) ≤ k ^ (2 * k) := by
      simpa only [← pow_mul, mul_comm 2] using Nat.pow_le_pow_left hsub 2
    omega
  · have hsk : Nat.sqrt m ^ 4 < k ^ 3 := by
      have hsq : Nat.sqrt m ^ 2 ≤ m := by simpa only [sq] using Nat.sqrt_le m
      have h4 : Nat.sqrt m ^ 4 ≤ m ^ 2 := by
        simpa only [show (4 : ℕ) = 2 * 2 by rfl, pow_mul] using Nat.pow_le_pow_left hsq 2
      omega
    have hB5 := choose_pow_five_lt_of_bound_B (by omega) (by omega)
      (by simpa only [sq] using Nat.lt_succ_sqrt m) le_rfl hB
    have h75_lt : 75 ^ k < (Nat.sqrt m + 1) ^ (10 * (Nat.sqrt m / 3 + 2)) := by
      refine Nat.lt_of_mul_lt_mul_right (a := 432 ^ k) ?_
      calc
        75 ^ k * 432 ^ k ≤ (8 ^ k) ^ 5 := by
          rw [← mul_pow, ← pow_mul, mul_comm k 5, pow_mul]
          exact Nat.pow_le_pow_left (by decide) k
        _ ≤ m.choose k ^ 5 := Nat.pow_le_pow_left (choose_ge_pow_of_mul_le hm8k) 5
        _ < (Nat.sqrt m + 1) ^ (10 * (Nat.sqrt m / 3 + 2)) * 432 ^ k := hB5
    exact lt_asymm h75_lt (ss_r2_large_k hk2001 hsk)

private theorem sylvester_schur_mid_region {k m : ℕ} (hk254 : 254 ≤ k) (hm3k : 3 * k ≤ m)
    (hm8k : m < 8 * k)
    (hB : m.choose k ≤ m ^ ((Finset.range (Nat.sqrt m + 1)).filter Nat.Prime).card * primorial k) :
    False := by
  set u := Nat.sqrt (8 * k)
  obtain ⟨hu45, hu_k, hm_lt, hsq_le⟩ :=
    sqrt_mul_bounds (a := 8) (k := k) (m := m) (b := 45) (by decide) (by omega) hm8k
  have h6k : 6 ^ k ≤ 6 ^ 4 * m.choose k :=
    (six_pow_four_mul_choose_three_ge k).trans (Nat.mul_le_mul_left _ (Nat.choose_le_choose k hm3k))
  have hB5 := choose_pow_five_lt_of_bound_B (by omega) (by omega) hm_lt hsq_le hB
  have h18_lt : 18 ^ (u ^ 2 / 8) < 6 ^ 20 * (u + 1) ^ (10 * (u / 3 + 2)) := by
    refine Nat.lt_of_mul_lt_mul_right (a := 432 ^ k) ?_
    calc
      18 ^ (u ^ 2 / 8) * 432 ^ k
        ≤ 18 ^ k * 432 ^ k := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hu_k)
      _ = (6 ^ k) ^ 5 := by
          rw [← mul_pow, show (18 * 432 : ℕ) = 6 ^ 5 by decide, ← pow_mul, ← pow_mul, mul_comm]
      _ ≤ 6 ^ 20 * m.choose k ^ 5 := by
          simpa only [mul_pow, ← pow_mul] using Nat.pow_le_pow_left h6k 5
      _ < 6 ^ 20 * (u + 1) ^ (10 * (u / 3 + 2)) * 432 ^ k := by
          rw [mul_assoc]
          exact Nat.mul_lt_mul_of_pos_left hB5 (by positivity)
  exact lt_asymm h18_lt (ss_r3_asymp hu45)

private theorem sylvester_schur_low_region {k m : ℕ} (hk937 : 937 ≤ k) (hm2k : 2 * k ≤ m)
    (hm3k : m < 3 * k)
    (hB : m.choose k ≤ m ^ ((Finset.range (Nat.sqrt m + 1)).filter Nat.Prime).card * primorial k) :
    False := by
  set u := Nat.sqrt (3 * k)
  obtain ⟨hu53, hu_k, hm_lt, hsq_le⟩ :=
    sqrt_mul_bounds (a := 3) (k := k) (m := m) (b := 53) (by decide) (by omega) hm3k
  have h4k_le : 4 * k ≤ 2 * (u + 1) ^ 2 := by
    have : 3 * k < (u + 1) ^ 2 := by simpa only [sq] using Nat.lt_succ_sqrt (3 * k)
    omega
  have h4k' : 4 ^ (2 * k) ≤ 4 * k * m.choose k ^ 2 :=
    (SylvesterSchurAndKummer.four_pow_le_four_mul_centralBinom_sq (by omega)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.centralBinom_eq_two_mul_choose k ▸ Nat.choose_le_choose k hm2k) 2))
  have hB5 := choose_pow_five_lt_of_bound_B (by omega) (by omega) hm_lt hsq_le hB
  have h4096_k : 4096 ^ k < 32 * 729 ^ k * (u + 1) ^ (20 * (u / 3 + 2) + 10) := by
    refine Nat.lt_of_mul_lt_mul_left (a := 256 ^ k) ?_
    calc
      256 ^ k * 4096 ^ k = (4 ^ (2 * k)) ^ 5 := by
        rw [← mul_pow, show (256 * 4096 : ℕ) = 4 ^ 10 by decide, ← pow_mul, ← pow_mul,
          show 10 * k = 2 * k * 5 by omega]
      _ ≤ (4 * k) ^ 5 * (m.choose k ^ 5) ^ 2 := by
          simpa only [mul_pow, ← pow_mul, mul_comm 2 5] using Nat.pow_le_pow_left h4k' 5
      _ < (2 * (u + 1) ^ 2) ^ 5 * ((u + 1) ^ (10 * (u / 3 + 2)) * 432 ^ k) ^ 2 :=
          Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_left h4k_le 5)
            (Nat.pow_lt_pow_left hB5 (by decide)) (by positivity)
      _ = 256 ^ k * (32 * 729 ^ k * (u + 1) ^ (20 * (u / 3 + 2) + 10)) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm k 2, pow_mul 432 2 k,
            show (432 ^ 2 : ℕ) = 256 * 729 by decide, mul_pow, show (2 ^ 5 : ℕ) = 32 by rfl,
            show 2 * 5 = 10 by rfl, show 10 * (u / 3 + 2) * 2 = 20 * (u / 3 + 2) by ring,
            pow_add (u + 1)]
          ring
  have h4096_lt : 4096 ^ (u ^ 2 / 3) <
      32 * 729 ^ (u ^ 2 / 3) * (u + 1) ^ (20 * (u / 3 + 2) + 10) := by
    refine Nat.lt_of_mul_lt_mul_right (a := 729 ^ (k - u ^ 2 / 3)) ?_
    have hsplit : ∀ b : ℕ, b ^ k = b ^ (u ^ 2 / 3) * b ^ (k - u ^ 2 / 3) := fun b => by
      rw [← pow_add, Nat.add_sub_of_le hu_k]
    calc
      4096 ^ (u ^ 2 / 3) * 729 ^ (k - u ^ 2 / 3)
        ≤ 4096 ^ k := by
          rw [hsplit 4096]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 729 ≤ 4096) _)
      _ < 32 * 729 ^ k * (u + 1) ^ (20 * (u / 3 + 2) + 10) := h4096_k
      _ = 32 * 729 ^ (u ^ 2 / 3) * (u + 1) ^ (20 * (u / 3 + 2) + 10) * 729 ^ (k - u ^ 2 / 3) := by
          rw [hsplit 729]
          ring
  exact lt_asymm h4096_lt (ss_r4_asymp hu53)

/-- J. J. Sylvester (1892) and I. Schur's (1929) theorem: for every `1 ≤ k ≤ n`, the product of `k`
consecutive integers `(n + 1)(n + 2) ⋯ (n + k)` — and equivalently the binomial coefficient
`(n + k).choose k` — possesses a prime divisor strictly greater than `k`. -/
theorem sylvester_schur_theorem {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ ∏ j ∈ Finset.Icc 1 k, (n + j)) ∧
      (∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ (n + k).choose k) := by
  have hiff_dvd : ∀ p : ℕ, p.Prime → k < p →
      (p ∣ ∏ j ∈ Finset.Icc 1 k, (n + j) ↔ p ∣ (n + k).choose k) := fun p hp hkp => by
    rw [← SylvesterSchurAndKummer.choose_add_mul_factorial n k]
    have hcop : Nat.Coprime p k.factorial :=
      hp.coprime_iff_not_dvd.mpr fun hd => not_le.mpr hkp ((Nat.Prime.dvd_factorial hp).mp hd)
    exact ⟨hcop.dvd_of_dvd_mul_right, fun hd => dvd_mul_of_dvd_left hd _⟩
  suffices hex : ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ (n + k).choose k by
    obtain ⟨p, hp, hkp, hd⟩ := hex
    exact ⟨⟨p, hp, hkp, (hiff_dvd p hp hkp).mpr hd⟩, ⟨p, hp, hkp, hd⟩⟩
  have hfrom_mem : ∀ p : ℕ, p.Prime → k < p → (∃ j ∈ Finset.Icc 1 k, p ∣ n + j) →
      ∃ q : ℕ, q.Prime ∧ k < q ∧ q ∣ (n + k).choose k := fun p hp hkp ⟨j, hj, hpd⟩ =>
    ⟨p, hp, hkp, (hiff_dvd p hp hkp).mp (hpd.trans (Finset.dvd_prod_of_mem _ hj))⟩
  set m := n + k
  by_cases hk2 : k ≤ 2
  · set j := if k = 2 ∧ n % 2 = 1 then 2 else 1
    have hj : j ∈ Finset.Icc 1 k ∧ (k = 2 → (n + j) % 2 = 1) := by
      dsimp only [j]
      split_ifs <;> exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, fun _ => by omega⟩
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj.1).1
    have hmf := Nat.minFac_prime (by omega : n + j ≠ 1)
    have hgt : k < (n + j).minFac := by
      by_contra hle
      have h2 := hmf.two_le
      have hne : (n + j).minFac = 2 ∧ k = 2 := by omega
      have := hne.1 ▸ Nat.minFac_dvd (n + j)
      have := hj.2 hne.2
      omega
    exact hfrom_mem _ hmf hgt ⟨j, hj.1, Nat.minFac_dvd (n + j)⟩
  · by_cases hsmall : k ≤ 7 ∧ n ≤ 16
    · have htab : ∀ j ∈ Finset.Icc 3 7, ∀ a ∈ Finset.Icc j 16,
          ∃ p ∈ ({5, 7, 11, 13, 17} : Finset ℕ), j < p ∧ ∃ i ∈ Finset.Icc 1 j, p ∣ a + i := by
        decide
      have hpr5 : ∀ p ∈ ({5, 7, 11, 13, 17} : Finset ℕ), p.Prime := by decide
      obtain ⟨p, hp, hkp, hj⟩ := htab k (Finset.mem_Icc.mpr ⟨by omega, hsmall.1⟩)
        n (Finset.mem_Icc.mpr ⟨hkn, hsmall.2⟩)
      exact hfrom_mem p (hpr5 p hp) hkp hj
    · by_cases hlad : (8 ≤ k ∧ k ≤ 253 ∧ k ≤ n ∧ n < 7 * k) ∨
          (254 ≤ k ∧ k ≤ 936 ∧ k ≤ n ∧ n < 2 * k)
      · obtain ⟨p, hp, h1, h2⟩ := ss_prime_ladder hlad
        exact hfrom_mem p hp (by omega)
          ⟨p - n, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by rw [Nat.add_sub_of_le h1.le]⟩
      · by_contra hno
        push Not at hno
        obtain ⟨hA, hB⟩ := choose_bound_A_and_B hk (by omega : k ≤ m) hno
        by_cases hk7 : k ≤ 7
        · have htab : ∀ j ∈ Finset.Icc 3 7,
              ((Finset.range (j + 1)).filter Nat.Prime).card ≤ j ∧
              (17 + j) ^ ((Finset.range (j + 1)).filter Nat.Prime).card < (17 + j).choose j := by
            decide
          obtain ⟨hr, hlt⟩ := htab k (Finset.mem_Icc.mpr ⟨by omega, hk7⟩)
          have hgt := choose_gt_pow_of_le (m₁ := 17 + k) (m₂ := m) hr hk (by omega) (by omega) hlt
          omega
        · by_cases hm8k : 8 * k ≤ m
          · by_cases hk2000 : k ≤ 2000
            · exact sylvester_schur_large_m_le_2000 (by omega) hk2000 hm8k hA
            · exact sylvester_schur_large_k_m_ge_8k (by omega) hm8k hA hB
          · by_cases hm3k : 3 * k ≤ m
            · exact sylvester_schur_mid_region (by omega) hm3k (by omega) hB
            · exact sylvester_schur_low_region (by omega) (by omega) (by omega) hB

end Cslib.NumberTheory.SylvesterSchurAndKummer
