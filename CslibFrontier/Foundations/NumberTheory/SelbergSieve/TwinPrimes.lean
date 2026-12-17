/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import CslibFrontier.Foundations.NumberTheory.SelbergSieve.DenominatorBounds
import CslibFrontier.Foundations.NumberTheory.ModCount
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Twin-Prime Sieve Bounds and Lower-Member Reciprocal Summability

This module applies the 2-dimensional Selberg upper-bound sieve to the sequence `n * (n + 2)` for
`n ∈ Ioc M (M + N)` (foundational step infrastructure after [Brun1919], [Selberg1947],
[IwaniecKowalski2004], and [MontgomeryVaughan2007]; not registered endpoints — downstream consumers
and `CslibFrontierResults/` registration are tracked in `#17942`).

## Main results

* `Cslib.NumberTheory.SelbergSieve.card_twinPrimes_Ioc_le_of_level`: intermediate level-`y` sieve
  bound `#{p ∈ (M, M + N] | p.Prime ∧ (p + 2).Prime} ≤ 64 * N / (log y) ^ 2 + y ^ 2 + √y`.
* `Cslib.NumberTheory.SelbergSieve.card_twinPrimes_Ioc_le_const_div_log_sq`: intermediate step
  setting `y = √(√N)` to obtain the uniform non-optimal `1056 * N / (log N) ^ 2` bound for all
  `M : ℕ` and `N ≥ 2`.
* `Cslib.NumberTheory.SelbergSieve.summable_inv_lowerTwinPrimes`: intermediate lower-member step
  proving `Summable` for `(p : ℝ)⁻¹` over the lower member `p` of each twin-prime pair `(p, p + 2)`
  (not the registered `[Brun1919]` endpoint; covering both finite and infinite twin-prime sets, and
  implying convergence for upper members via `((p + 2 : ℕ) : ℝ)⁻¹ ≤ (p : ℝ)⁻¹`).

## References

* [V. Brun, *La série $1/5 + 1/7 + \dots$*][Brun1919]
* [H. Iwaniec and E. Kowalski, *Analytic Number Theory*][IwaniecKowalski2004]
* [H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I*][MontgomeryVaughan2007]
* [A. Selberg, *On an elementary method in the theory of primes*][Selberg1947]
-/

public section

namespace Cslib.NumberTheory.SelbergSieve

open scoped BigOperators Function
open ArithmeticFunction BoundingSieve Finset

private lemma dvd_mul_add_two_iff_of_modEq {m a b : ℕ} (hab : a ≡ b [MOD m]) :
    m ∣ a * (a + 2) ↔ m ∣ b * (b + 2) := by
  simp only [Nat.dvd_iff_mod_eq_zero]
  rw [hab.mul (hab.add_right 2)]

private lemma card_sols_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p) :
    ((range (∏ p ∈ S, p)).filter (fun r => (∏ p ∈ S, p) ∣ r * (r + 2))).card = 2 ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    have hp3 := hS p (mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime ∧ 3 ≤ q := fun q hq => hS q (mem_insert_of_mem hq)
    let P := ∏ q ∈ S, q
    have hP0 : 0 < P := prod_pos fun q hq => (hS' q hq).1.pos
    have hcop : p.Coprime P := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes hp3.1 (hS' q hq).1).mpr (ne_of_mem_of_not_mem hq hp).symm
    have hp2 : ((range p).filter (fun r => p ∣ r * (r + 2))).card = 2 := by
      rw [show (range p).filter (fun r => p ∣ r * (r + 2)) = {0, p - 2} by
          ext r; simp only [mem_filter, mem_range, mem_insert, mem_singleton]
          refine ⟨fun ⟨hr, h⟩ => (hp3.1.dvd_mul.mp h).imp (Nat.eq_zero_of_dvd_of_lt · hr)
              fun ⟨k, hk⟩ => Nat.eq_sub_of_add_eq (hk.trans <| by
                (rcases k with _ | _ | k <;> simp_all); nlinarith [hp3.2]),
            fun h => h.elim (by rintro rfl; exact ⟨hp3.1.pos, dvd_zero _⟩)
              fun hr => ⟨by omega, hr ▸ ⟨p - 2, by rw [Nat.sub_add_cancel (by omega), mul_comm]⟩⟩⟩,
        card_pair (by omega)]
    rw [prod_insert hp, card_insert_of_notMem hp, pow_succ',
      congr (congrArg (· * ·) hp2.symm) (ih hS').symm, ← card_product]
    refine card_bij (fun r _ => (r % p, r % P))
      (fun r hr => mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp3.1.pos),
          (dvd_mul_add_two_iff_of_modEq (Nat.mod_modEq r p)).mpr ((dvd_mul_right p P).trans
            (mem_filter.mp hr).2)⟩,
        mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hP0), (dvd_mul_add_two_iff_of_modEq
          (Nat.mod_modEq r P)).mpr ((dvd_mul_left P p).trans (mem_filter.mp hr).2)⟩⟩)
      (fun r₁ hr₁ r₂ hr₂ h => ((Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
          ⟨(Prod.ext_iff.mp h).1, (Prod.ext_iff.mp h).2⟩).eq_of_lt_of_lt
        (mem_range.mp (mem_filter.mp hr₁).1) (mem_range.mp (mem_filter.mp hr₂).1))
      fun ⟨a, b⟩ hab => by
        simp only [mem_product, mem_filter, mem_range] at hab
        let k := Nat.chineseRemainder hcop a b
        exact ⟨k.val, mem_filter.mpr ⟨mem_range.mpr (Nat.chineseRemainder_lt_mul hcop a b
            hp3.1.ne_zero hP0.ne'), hcop.mul_dvd_of_dvd_of_dvd
          ((dvd_mul_add_two_iff_of_modEq k.property.1).mpr hab.1.2)
          ((dvd_mul_add_two_iff_of_modEq k.property.2).mpr hab.2.2)⟩,
          Prod.ext (Eq.trans k.property.1 (Nat.mod_eq_of_lt hab.1.1))
            (Eq.trans k.property.2 (Nat.mod_eq_of_lt hab.2.1))⟩

private lemma strictMono_mul_add_two : StrictMono (fun n : ℕ => n * (n + 2)) := by
  intro a b hab
  nlinarith

private noncomputable def twinSieve (M N : ℕ) {y : ℝ} (hy : 1 < y) : SelbergSieve where
  support := (Ioc M (M + N)).image (fun n => n * (n + 2))
  prodPrimes := ∏ p ∈ (Icc 3 ⌊√y⌋₊).filter Nat.Prime, p
  prodPrimes_squarefree := squarefree_prod_of_pairwise_isCoprime
    (fun _ hp _ hq hne => Nat.coprime_iff_isRelPrime.mp <|
      (Nat.coprime_primes (mem_filter.mp hp).2 (mem_filter.mp hq).2).mpr hne)
    (fun _ hp => (mem_filter.mp hp).2.prime.squarefree)
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := N
  nu := ArithmeticFunction.prodPrimeFactors (fun p : ℕ => (2 : ℝ) / p)
  nu_mult := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _
  nu_pos_of_prime := fun p hp _ => by
    rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors, prod_singleton]
    exact div_pos (by positivity) (by exact_mod_cast hp.pos)
  nu_lt_one_of_prime := fun p hp hpP => by
    have hP0 : (∏ q ∈ (Icc 3 ⌊√y⌋₊).filter Nat.Prime, q) ≠ 0 :=
      prod_ne_zero_iff.mpr fun q hq => (mem_filter.mp hq).2.ne_zero
    have hpf : p ∈ (Icc 3 ⌊√y⌋₊).filter Nat.Prime := by
      rw [← Nat.primeFactors_prod (fun q hq => (mem_filter.mp hq).2)]
      exact Nat.primeFactors_mono hpP hP0 hp.mem_primeFactors_self
    have hp3r : (3 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hpf).1).1
    rw [ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors, prod_singleton,
      div_lt_one (by linarith)]
    linarith
  level := y
  one_le_level := hy.le

private lemma twinSieve_nu_apply (M N : ℕ) {y : ℝ} (hy : 1 < y) {d : ℕ}
    (hd : d ∣ (twinSieve M N hy).prodPrimes) :
    (twinSieve M N hy).nu d = (2 : ℝ) ^ d.primeFactors.card / d := by
  let s := twinSieve M N hy
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hd
  dsimp only [s, twinSieve]
  rw [ArithmeticFunction.prodPrimeFactors_apply hd0, prod_div_distrib, prod_const,
    ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree
      ((twinSieve M N hy).squarefree_of_dvd_prodPrimes hd)]

private lemma twinSieve_multSum_eq (M N : ℕ) {y : ℝ} (hy : 1 < y) (d : ℕ) :
    (twinSieve M N hy).multSum d =
      (((Ioc M (M + N)).filter (fun n => d ∣ n * (n + 2))).card : ℝ) := by
  dsimp only [multSum, twinSieve]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_image,
    card_image_of_injective _ strictMono_mul_add_two.injective]

private lemma twinSieve_rem_le (M N : ℕ) {y : ℝ} (hy : 1 < y) {d : ℕ}
    (hd : d ∣ (twinSieve M N hy).prodPrimes) (hdy : (d : ℝ) ≤ y) :
    |(twinSieve M N hy).rem d| ≤ y := by
  let s := twinSieve M N hy
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hd)
  let sols := (range d).filter (fun r => d ∣ r * (r + 2))
  have hsols_card : sols.card = 2 ^ d.primeFactors.card := by
    simpa [sols, Nat.prod_primeFactors_of_squarefree (s.squarefree_of_dvd_prodPrimes hd)] using
      card_sols_prod_primes fun p hp => ⟨Nat.prime_of_mem_primeFactors hp,
        (mem_Icc.mp (mem_filter.mp (((Nat.primeFactors_mono hd s.prodPrimes_ne_zero).trans <| by
          dsimp only [s, twinSieve]; exact (Nat.primeFactors_prod fun q hq =>
            (mem_filter.mp hq).2).le) hp)).1).1⟩
  have hpart : ((Ioc M (M + N)).filter (fun n => d ∣ n * (n + 2))).card =
      ∑ r ∈ sols, ((Ioc M (M + N)).filter (fun n => n % d = r % d)).card := by
    rw [card_eq_sum_card_fiberwise (t := sols) fun n hn => mem_filter.mpr
      ⟨mem_range.mpr (Nat.mod_lt n hd_pos),
       (dvd_mul_add_two_iff_of_modEq (Nat.mod_modEq n d)).mpr (mem_filter.mp hn).2⟩]
    refine sum_congr rfl fun r hr => congrArg card <| (filter_filter ..).trans <|
      filter_congr fun n _ => ⟨fun h => (Nat.mod_eq_of_lt (mem_range.mp
          (mem_filter.mp hr).1)).symm ▸ h.2, fun h => ⟨(dvd_mul_add_two_iff_of_modEq h).mpr
          (mem_filter.mp hr).2, Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hr).1) ▸ h⟩⟩
  rw [rem, twinSieve_multSum_eq, twinSieve_nu_apply M N hy hd, hpart, Nat.cast_sum,
    show (twinSieve M N hy).totalMass = N from rfl,
    show ((2 : ℝ) ^ d.primeFactors.card / d) * N = ∑ _ ∈ sols, (N : ℝ) / d by
      rw [sum_const, nsmul_eq_mul, hsols_card]; push_cast; ring, ← sum_sub_distrib]
  exact ((abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun r _ =>
    card_Ioc_mod_eq_abs_sub_le M N r hd_pos).trans <| by
      simpa using (Nat.cast_le.mpr ((card_filter_le _ _).trans_eq (card_range d)) :
        (sols.card : ℝ) ≤ d).trans hdy

private lemma card_twinPrimes_Ioc_split (M N : ℕ) {y : ℝ} (hy : 1 < y) :
    (((Ioc M (M + N)).filter (fun p => p.Prime ∧ (p + 2).Prime)).card : ℝ) ≤
      (twinSieve M N hy).siftedSum + √y := by
  let s := twinSieve M N hy
  let P_all := (Ioc M (M + N)).filter (fun p => p.Prime ∧ (p + 2).Prime)
  let P_big := P_all.filter (fun (p : ℕ) => √y < (p : ℝ))
  have hcop_gt {q : ℕ} (hq : q.Prime) (hgt : √y < q) : s.prodPrimes.Coprime q := by
    dsimp only [s, twinSieve]
    exact Nat.Coprime.prod_left fun r hr => (mem_filter.mp hr).2.coprime_iff_not_dvd.mpr
      fun hrq => by linarith [(by exact_mod_cast (mem_Icc.mp
          (mem_filter.mp hr).1).2 : (r : ℝ) ≤ ⌊√y⌋₊).trans (Nat.floor_le (Real.sqrt_nonneg _)),
        (Nat.prime_dvd_prime_iff_eq (mem_filter.mp hr).2 hq).mp hrq ▸ hgt]
  have hbig_le : (P_big.card : ℝ) ≤ s.siftedSum := by
    rw [show s.siftedSum = ((s.support.filter (s.prodPrimes.Coprime ·)).card : ℝ) by
        dsimp only [siftedSum, s, twinSieve]; rw [← sum_filter]; simp; rfl,
      ← card_image_of_injective P_big strictMono_mul_add_two.injective]
    exact_mod_cast card_le_card <| image_subset_iff.mpr fun p hp => by
      obtain ⟨hp_ioc, hp_p, hp2_p⟩ := mem_filter.mp (mem_filter.mp hp).1
      exact mem_filter.mpr ⟨mem_image_of_mem _ hp_ioc,
        (hcop_gt hp_p (mem_filter.mp hp).2).mul_right
          (hcop_gt hp2_p (by cast_linarith [(mem_filter.mp hp).2]))⟩
  cast_linarith [(card_le_card (fun p hp => if hle : (p : ℝ) ≤ √y then
      mem_union_left _ (mem_Icc.mpr ⟨(mem_filter.mp hp).2.1.pos, Nat.le_floor hle⟩)
    else mem_union_right _ (mem_filter.mpr ⟨hp, lt_of_not_ge hle⟩) :
      P_all ⊆ Icc 1 ⌊√y⌋₊ ∪ P_big)).trans (card_union_le _ _),
    show ((Icc 1 ⌊√y⌋₊).card : ℝ) ≤ √y by simpa using Nat.floor_le (Real.sqrt_nonneg y), hbig_le]

/-- Intermediate step (not a registered cited-result endpoint; tracked in `#17942`), after
[Brun1919] and [Selberg1947]: explicit level-`y` twin-prime sieve bound, giving
`#{p ∈ (M, M + N] | p.Prime ∧ (p + 2).Prime} ≤ 64 * N / (log y) ^ 2 + y ^ 2 + √y`
for all `M N : ℕ` and `y > 1`. -/
theorem card_twinPrimes_Ioc_le_of_level (M N : ℕ) {y : ℝ} (hy : 1 < y) :
    (((Ioc M (M + N)).filter (fun p => p.Prime ∧ (p + 2).Prime)).card : ℝ) ≤
      (64 : ℝ) * N / (Real.log y) ^ 2 + y ^ 2 + √y := by
  let s := twinSieve M N hy
  have hs_le : s.siftedSum ≤ (N : ℝ) / selbergSum s + y * y :=
    siftedSum_le_totalMass_div_selbergSum_add_mul_level s
      (fun _ hd hdy => twinSieve_rem_le M N hy hd hdy)
  have hG_le := selbergSum_two_div_odd_ge_log_sq s (fun p hp hp3 hle => dvd_prod_of_mem id
      (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp3, Nat.le_floor hle⟩, hp⟩))
    (fun p hp _ _ hpP => by rw [twinSieve_nu_apply M N hy hpP, hp.primeFactors]; simp)
  linarith [card_twinPrimes_Ioc_split M N hy, show y * y = y ^ 2 from (sq y).symm,
    (div_le_div_of_nonneg_left (Nat.cast_nonneg N)
      (mul_pos (by norm_num) (sq_pos_of_pos (Real.log_pos hy))) hG_le).trans_eq
      (by ring : (N : ℝ) / ((1 / 64 : ℝ) * (Real.log y) ^ 2) = (64 : ℝ) * N / (Real.log y) ^ 2)]

/-- Intermediate step (not a registered cited-result endpoint; tracked in `#17942`), after
[Brun1919] and [IwaniecKowalski2004]: uniform non-optimal `1056 * N / (log N) ^ 2` twin-prime
upper bound in intervals `(M, M + N]` for `N ≥ 2`. -/
theorem card_twinPrimes_Ioc_le_const_div_log_sq (M : ℕ) {N : ℕ} (hN : 2 ≤ N) :
    (((Ioc M (M + N)).filter (fun p => p.Prime ∧ (p + 2).Prime)).card : ℝ) ≤
      (1056 : ℝ) * N / (Real.log N) ^ 2 := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN_nonneg : (0 : ℝ) ≤ N := by linarith
  set z := √N
  set y := √z
  have hz_gt1 : 1 < z := Real.lt_sqrt_of_sq_lt (by linarith)
  have hy1 : 1 < y := Real.lt_sqrt_of_sq_lt (by linarith)
  have hlog_eq : Real.log N = 4 * Real.log y := by
    dsimp only [y, z]
    rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hN_nonneg]; ring
  have hlog_pos : 0 < Real.log N := Real.log_pos (by linarith)
  have hlog_le_4y : Real.log N ≤ 4 * y := by
    have hly := Real.log_le_self (Real.sqrt_nonneg z)
    linarith
  have hlog_sq_le : (Real.log N) ^ 2 ≤ 16 * z := by
    calc (Real.log N) ^ 2 ≤ (4 * y) ^ 2 := sq_le_sq' (by linarith) hlog_le_4y
      _ = 16 * (√z * √z) := by dsimp only [y]; ring
      _ = 16 * z := by rw [Real.mul_self_sqrt (Real.sqrt_nonneg _)]
  have hz_div : z ≤ 16 * N / (Real.log N) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hlog_pos)]
    calc z * (Real.log N) ^ 2 ≤ z * (16 * z) :=
          mul_le_mul_of_nonneg_left hlog_sq_le (Real.sqrt_nonneg _)
      _ = 16 * (√N * √N) := by dsimp only [z]; ring
      _ = 16 * N := by rw [Real.mul_self_sqrt hN_nonneg]
  have hy2_eq : y ^ 2 = z := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hy_le_z : y ≤ z := Real.sqrt_le_self_iff.mpr (Or.inr hz_gt1.le)
  have hsqy_le : √y ≤ z := (Real.sqrt_le_self_iff.mpr (Or.inr hy1.le)).trans hy_le_z
  have hbase := card_twinPrimes_Ioc_le_of_level M N hy1
  have hmain : (64 : ℝ) * N / (Real.log y) ^ 2 = 1024 * N / (Real.log N) ^ 2 := by
    have hly_eq : Real.log y = Real.log N / 4 := by linarith
    rw [hly_eq]; ring
  rw [hmain, hy2_eq] at hbase
  calc (((Ioc M (M + N)).filter (fun p => p.Prime ∧ (p + 2).Prime)).card : ℝ)
      ≤ 1024 * N / (Real.log N) ^ 2 + z + √y := hbase
    _ ≤ 1024 * N / (Real.log N) ^ 2 + 16 * N / (Real.log N) ^ 2 +
          16 * N / (Real.log N) ^ 2 := by linarith [hsqy_le, hz_div]
    _ = (1056 : ℝ) * N / (Real.log N) ^ 2 := by ring

private lemma dyadic_twinPrimes_shell_sum_le {k : ℕ} (hk : 1 ≤ k) :
    ∑ n ∈ Ico (2 ^ k : ℕ) (2 ^ (k + 1)),
        (if n.Prime ∧ (n + 2).Prime then (n : ℝ)⁻¹ else 0) ≤
      ((1056 : ℝ) / (Real.log 2) ^ 2) * (1 / (k : ℝ) ^ 2) := by
  let a : ℕ := 2 ^ k
  have hk_pos : 0 < a := pow_pos (by norm_num) k
  have h2 : 2 ≤ a := by simpa [a] using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hk
  have hsub : (Ico a (2 ^ (k + 1))).filter (fun p => p.Prime ∧ (p + 2).Prime) ⊆
      (Ioc (a - 1) ((a - 1) + a)).filter (fun p => p.Prime ∧ (p + 2).Prime) := fun p hp => by
    obtain ⟨hp_ico, hp_tw⟩ := mem_filter.mp hp
    obtain ⟨_, _⟩ := mem_Ico.mp hp_ico
    have hpow : (2 ^ (k + 1) : ℕ) = a + a := by dsimp only [a]; ring
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hp_tw⟩
  have hcard_sub : (((Ico a (2 ^ (k + 1))).filter (fun p => p.Prime ∧ (p + 2).Prime)).card : ℝ) ≤
      (1056 : ℝ) * (a : ℝ) / (Real.log (a : ℝ)) ^ 2 :=
    (Nat.cast_le.mpr (card_le_card hsub)).trans (card_twinPrimes_Ioc_le_const_div_log_sq (a - 1) h2)
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog_eq : Real.log (a : ℝ) = k * Real.log 2 := by
    dsimp only [a]; rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  calc ∑ n ∈ Ico a (2 ^ (k + 1)), (if n.Prime ∧ (n + 2).Prime then (n : ℝ)⁻¹ else 0)
      = ∑ n ∈ (Ico a (2 ^ (k + 1))).filter (fun p => p.Prime ∧ (p + 2).Prime), (n : ℝ)⁻¹ := by
        rw [← sum_filter]
    _ ≤ (((Ico a (2 ^ (k + 1))).filter (fun p => p.Prime ∧ (p + 2).Prime)).card : ℝ) *
          (a : ℝ)⁻¹ := by
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum fun n hn => inv_anti₀ (by exact_mod_cast hk_pos)
          (by exact_mod_cast (mem_Ico.mp (mem_filter.mp hn).1).1)
    _ ≤ ((1056 : ℝ) * (a : ℝ) / (Real.log (a : ℝ)) ^ 2) * (a : ℝ)⁻¹ := by gcongr
    _ = ((1056 : ℝ) / (Real.log 2) ^ 2) * (1 / (k : ℝ) ^ 2) := by rw [hlog_eq]; field_simp

/-- Intermediate lower-member step (not the registered `[Brun1919]` endpoint; tracked in `#17942`),
a step of [Brun1919]: reciprocals of lower members of twin-prime pairs `(p, p + 2)` are `Summable`.
Indexes `p` with `p.Prime ∧ (p + 2).Prime` (covering `3` and excluding upper-only members
`7, 13, 19, …`; `Summable` covers both finite and infinite twin-prime sets, and implies convergence
for upper members since `((p + 2 : ℕ) : ℝ)⁻¹ ≤ (p : ℝ)⁻¹`). -/
theorem summable_inv_lowerTwinPrimes :
    Summable (fun p : {p : ℕ // p.Prime ∧ (p + 2).Prime} => (p.val : ℝ)⁻¹) := by
  let f : ℕ → ℝ := fun n => if n.Prime ∧ (n + 2).Prime then (n : ℝ)⁻¹ else 0
  have hf_nonneg : ∀ n, 0 ≤ f n := fun n => by dsimp only [f]; split_ifs <;> positivity
  have hp2 : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  let C : ℝ := ((1056 : ℝ) / (Real.log 2) ^ 2) * ∑' k : ℕ, (1 : ℝ) / (k : ℝ) ^ 2
  have hf_sum : Summable f := by
    refine summable_of_sum_range_le (c := C) hf_nonneg fun m => ?_
    let S := (range m).filter (2 ≤ ·)
    have hmaps : (S : Set ℕ).MapsTo (Nat.log 2) (Ico 1 (m + 1)) := fun n hn => by
      have hnm := mem_range.mp (mem_filter.mp hn).1
      have hn2 : 2 ≤ n := (mem_filter.mp hn).2
      exact mem_Ico.mpr ⟨Nat.le_log_of_pow_le one_lt_two (by simpa using hn2),
        Nat.log_lt_of_lt_pow (by omega)
          (hnm.trans (lt_of_lt_of_le Nat.lt_two_pow_self
            (Nat.pow_le_pow_right (by norm_num) (by omega))))⟩
    have hrange_eq : ∑ n ∈ range m, f n = ∑ n ∈ S, f n :=
      (sum_subset (filter_subset _ _) fun n hn hnS => by
        simp only [mem_filter, hn, true_and, not_le] at hnS
        have hnp : ¬ n.Prime := by rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> decide
        simp [f, hnp]).symm
    rw [hrange_eq, ← sum_fiberwise_of_maps_to hmaps f]
    calc ∑ k ∈ Ico 1 (m + 1), ∑ n ∈ S with Nat.log 2 n = k, f n
        ≤ ∑ k ∈ Ico 1 (m + 1), ∑ n ∈ Ico (2 ^ k : ℕ) (2 ^ (k + 1)), f n :=
          sum_le_sum fun k _ => sum_le_sum_of_subset_of_nonneg (fun n hn => by
            obtain ⟨hnS, hlog⟩ := mem_filter.mp hn
            have hn2 : 2 ≤ n := (mem_filter.mp hnS).2
            exact mem_Ico.mpr ⟨hlog ▸ Nat.pow_log_le_self 2 (by omega),
              hlog ▸ Nat.lt_pow_succ_log_self one_lt_two n⟩) fun _ _ _ => hf_nonneg _
      _ ≤ ∑ k ∈ Ico 1 (m + 1), ((1056 : ℝ) / (Real.log 2) ^ 2) * (1 / (k : ℝ) ^ 2) :=
          sum_le_sum fun k hk => dyadic_twinPrimes_shell_sum_le (mem_Ico.mp hk).1
      _ ≤ C := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left
            (hp2.sum_le_tsum (Ico 1 (m + 1)) fun _ _ => by positivity) (by positivity)
  exact (hf_sum.subtype _).congr fun p => ite_eq_left p.property

end Cslib.NumberTheory.SelbergSieve
