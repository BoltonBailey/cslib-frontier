/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic

import CslibFrontier.Foundations.Data.ZMod.CRTUnits
import CslibFrontier.Foundations.NumberTheory.LargeSieve.Additive
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arithmetic Large Sieve and Classical Sieve Applications

This module provides foundational step infrastructure (toward downstream consumers and
`CslibFrontierResults/` registration tracked in `#17923`) for Montgomery's arithmetic large sieve
over squarefree moduli together with classical sieve applications (after [Montgomery1968];
[IwaniecKowalski2004]; [Linnik1941]):

## Main results

* `Cslib.NumberTheory.LargeSieve.sum_coprime_fourierChar_sq_ge_of_squarefree`: foundational step
  toward `#17923` for Montgomery's multiplicative lower bound
  `(∏ p ∣ q, (Ω p).card / (p - (Ω p).card)) * ‖∑ a_n‖^2 ≤ ∑_{r coprime q} |S(r/q)|^2` for
  squarefree `q`.
* `Cslib.NumberTheory.LargeSieve.arithmetic_largeSieve` and
  `Cslib.NumberTheory.LargeSieve.arithmetic_largeSieve_div`: foundational steps toward `#17923`
  for Montgomery's arithmetic large sieve bound for sets avoiding `Ω p` modulo primes `p ≤ Q`.
* `Cslib.NumberTheory.LargeSieve.harmonic_le_sum_squarefree_inv_totient` and
  `Cslib.NumberTheory.LargeSieve.card_primes_Ioc_le_largeSieve`: foundational steps toward
  `#17923` for the comparison `∑_{m ≤ Q} 1 / m ≤ ∑_{q ≤ Q} μ²(q) / φ(q)` and the large-sieve
  upper bound for primes in short intervals.
* `Cslib.NumberTheory.LargeSieve.linnik_quadResidue_primes_card_le`: foundational step toward
  `#17923` for the prime-level large-sieve inequality `|S| * (1 + |P| / 2) ≤ N + Q ^ 2` on sets
  `S ⊆ Ioc M (M + N)` whose elements are squares modulo every prime `p ∈ P` (`2 < p ≤ Q`,
  permitting `p ∣ n`).

## References

* [H. Iwaniec and E. Kowalski, *Analytic Number Theory*][IwaniecKowalski2004]
* [Yu. V. Linnik, *The large sieve*][Linnik1941]
* [H. L. Montgomery, *A note on the large sieve*][Montgomery1968]
-/

public section

namespace Cslib.NumberTheory.LargeSieve

open scoped BigOperators
open Finset
open Cslib.ForMathlib.ZMod

/-! ### Per-modulus Parseval identity and CRT product reduction -/

private lemma fourierChar_div_mul_eq_stdAddChar {q : ℕ} [NeZero q] (r : ZMod q) (n : ℤ) :
    (Real.fourierChar ((r.val : ℝ) / q * n) : ℂ) = ZMod.stdAddChar (r * (n : ZMod q)) := by
  rw [show r * (n : ZMod q) = (((r.val : ℤ) * n : ℤ) : ZMod q) by simp,
    ZMod.stdAddChar_coe, Real.fourierChar_apply]
  congr 1
  push_cast
  ring

private lemma sum_range_fourierChar_norm_sq_eq {q : ℕ} [NeZero q] (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    ∑ r ∈ Finset.range q,
        ‖∑ n ∈ Finset.Ioc M (M + N), a n * (Real.fourierChar ((r : ℝ) / q * n) : ℂ)‖ ^ 2 =
      (q : ℝ) * ∑ c : ZMod q,
        ‖∑ n ∈ (Finset.Ioc M (M + N)).filter (fun n : ℤ => (n : ZMod q) = c), a n‖ ^ 2 := by
  classical
  let B : ZMod q → ℂ := fun c =>
    ∑ n ∈ (Finset.Ioc M (M + N)).filter (fun n : ℤ => (n : ZMod q) = c), a n
  have hfib (r : ZMod q) :
      ∑ n ∈ Finset.Ioc M (M + N), a n * (Real.fourierChar ((r.val : ℝ) / q * n) : ℂ) =
        ∑ c : ZMod q, B c * ZMod.stdAddChar (r * c) :=
    (Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := fun n : ℤ => (n : ZMod q))
      (fun _ _ => Finset.mem_univ _) _).symm.trans <| Finset.sum_congr rfl fun c _ =>
      (Finset.sum_congr rfl fun n hn => by
        rw [fourierChar_div_mul_eq_stdAddChar, (Finset.mem_filter.mp hn).2]).trans
        (Finset.sum_mul ..).symm
  rw [Finset.sum_nbij' (s := Finset.range q) (t := Finset.univ)
    (g := fun r : ZMod q => ‖∑ c : ZMod q, B c * ZMod.stdAddChar (r * c)‖ ^ 2)
    (fun r => (r : ZMod q)) ZMod.val (fun _ _ => Finset.mem_univ _)
    (fun r _ => Finset.mem_range.mpr (ZMod.val_lt r))
    (fun r hr => ZMod.val_natCast_of_lt (Finset.mem_range.mp hr))
    (fun r _ => ZMod.natCast_zmod_val r)
    fun r hr => by rw [← hfib (r : ZMod q), ZMod.val_natCast_of_lt (Finset.mem_range.mp hr)]]
  change _ = (q : ℝ) * ∑ c : ZMod q, ‖B c‖ ^ 2
  refine Complex.ofReal_injective ?_
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum]
  simp_rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, Finset.sum_mul, star_sum,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  calc ∑ c₁ : ZMod q, ∑ r : ZMod q, ∑ c₂ : ZMod q,
        B c₁ * ZMod.stdAddChar (r * c₁) * star (B c₂ * ZMod.stdAddChar (r * c₂))
      = ∑ c₁ : ZMod q, ∑ c₂ : ZMod q,
          B c₁ * star (B c₂) * ∑ r : ZMod q, ZMod.stdAddChar (r * (c₁ - c₂)) :=
        Finset.sum_congr rfl fun c₁ _ => Finset.sum_comm.trans <|
          Finset.sum_congr rfl fun c₂ _ => (Finset.sum_congr rfl fun r _ => by
            rw [star_mul', Complex.star_def, ← AddChar.map_neg_eq_conj, ← Complex.star_def,
              mul_mul_mul_comm, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← mul_sub]).trans
            (Finset.mul_sum ..).symm
    _ = _ := by
        simp_rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q)]
        simp [sub_eq_zero, ZMod.card, mul_comm]

private lemma sum_coprime_fourierChar_sq_ge_of_avoiding {p : ℕ} (hp : p.Prime)
    (Ω : Finset (ZMod p)) (hΩ : Ω.card < p) (a : ℤ → ℂ) (M : ℤ) (N : ℕ)
    (havoid : ∀ n ∈ Finset.Ioc M (M + N), (n : ZMod p) ∈ Ω → a n = 0) :
    (Ω.card : ℝ) / ((p : ℝ) - Ω.card) * ‖∑ n ∈ Finset.Ioc M (M + N), a n‖ ^ 2 ≤
      ∑ r ∈ (Finset.range p).filter (fun r => Nat.Coprime r p),
        ‖∑ n ∈ Finset.Ioc M (M + N), a n * (Real.fourierChar ((r : ℝ) / p * n) : ℂ)‖ ^ 2 := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  let B : ZMod p → ℂ := fun c =>
    ∑ n ∈ (Finset.Ioc M (M + N)).filter (fun n : ℤ => (n : ZMod p) = c), a n
  let U : Finset (ZMod p) := Finset.univ \ Ω
  let S0 : ℝ := ‖∑ n ∈ Finset.Ioc M (M + N), a n‖ ^ 2
  let Scop : ℝ := ∑ r ∈ (Finset.range p).filter (fun r => Nat.Coprime r p),
    ‖∑ n ∈ Finset.Ioc M (M + N), a n * (Real.fourierChar ((r : ℝ) / p * n) : ℂ)‖ ^ 2
  have hsum_eq : ∑ n ∈ Finset.Ioc M (M + N), a n = ∑ c ∈ U, B c := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := fun n : ℤ => (n : ZMod p))
      fun _ _ => Finset.mem_univ _]
    refine (Finset.sum_subset Finset.sdiff_subset fun c _ hc => ?_).symm
    exact Finset.sum_eq_zero fun n hn =>
      havoid n (Finset.mem_filter.mp hn).1 ((Finset.mem_filter.mp hn).2 ▸ by simpa [U] using hc)
  have hCS : S0 ≤ (U.card : ℝ) * ∑ c : ZMod p, ‖B c‖ ^ 2 :=
    (hsum_eq ▸ pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le U B) 2).trans <|
      (show (∑ c ∈ U, ‖B c‖) ^ 2 ≤ (U.card : ℝ) * ∑ c ∈ U, ‖B c‖ ^ 2 by
        simpa using Finset.sum_mul_sq_le_sq_mul_sq U (fun _ => (1 : ℝ)) (fun c => ‖B c‖)).trans <|
        mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _)
          (Nat.cast_nonneg _)
  have hparseval : S0 + Scop = (p : ℝ) * ∑ c : ZMod p, ‖B c‖ ^ 2 := by
    rw [← sum_range_fourierChar_norm_sq_eq (q := p) a M N,
      ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hp.pos)]
    refine congrArg₂ (· + ·) (by simp [S0])
      (Finset.sum_congr (Finset.ext fun r => ?_) fun _ _ => rfl)
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_filter, Nat.coprime_comm,
      hp.coprime_iff_not_dvd]
    exact ⟨fun ⟨hr, hnd⟩ => ⟨fun h0 => hnd (h0 ▸ dvd_zero p), hr⟩,
      fun ⟨h0, hr⟩ => ⟨hr, fun hd => h0 (Nat.eq_zero_of_dvd_of_lt hd hr)⟩⟩
  have hU_card : (U.card : ℝ) = (p : ℝ) - Ω.card := by
    simpa [U, ZMod.card, Nat.cast_sub hΩ.le] using congrArg ((↑) : ℕ → ℝ)
      (Finset.card_sdiff_of_subset (Finset.subset_univ Ω))
  rw [div_mul_eq_mul_div, div_le_iff₀ (sub_pos.mpr (by exact_mod_cast hΩ))]
  have hmul := mul_le_mul_of_nonneg_left hCS (Nat.cast_nonneg p)
  rw [mul_left_comm (p : ℝ), ← hparseval, hU_card] at hmul
  linarith

private lemma sum_coprime_mul_eq_sum_coprime_sum {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hcop : Nat.Coprime p q) (g : ℝ → ℝ) (hg : ∀ x : ℝ, g (x + 1) = g x) :
    ∑ r ∈ (Finset.range (p * q)).filter (fun r => Nat.Coprime r (p * q)), g ((r : ℝ) / (p * q)) =
      ∑ r₁ ∈ (Finset.range p).filter (fun r => Nat.Coprime r p),
        ∑ r₂ ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          g ((r₁ : ℝ) / p + (r₂ : ℝ) / q) := by
  let S (n : ℕ) := (Finset.range n).filter (fun r => Nat.Coprime r n)
  let f : ℕ × ℕ → ℕ := fun x => (x.1 * q + x.2 * p) % (p * q)
  have hrem (x y : ℕ) : f (x, y) % p = (x * q) % p ∧ f (x, y) % q = (y * p) % q :=
    ⟨by simp [f, Nat.mod_mod_of_dvd _ (dvd_mul_right p q), Nat.add_mod],
     by simp [f, Nat.mod_mod_of_dvd _ (dvd_mul_left q p), Nat.add_mod]⟩
  have hsub : Finset.image f (S p ×ˢ S q) ⊆ S (p * q) :=
    Finset.image_subset_iff.mpr fun ⟨r₁, r₂⟩ hx => by
    simp only [S, Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hx ⊢
    refine ⟨Nat.mod_lt _ (Nat.mul_pos hp hq), .mul_right ?_ ?_⟩
    · rw [← ZMod.coprime_mod_iff_coprime, (hrem r₁ r₂).1, ZMod.coprime_mod_iff_coprime]
      exact hx.1.2.mul_left hcop.symm
    · rw [← ZMod.coprime_mod_iff_coprime, (hrem r₁ r₂).2, ZMod.coprime_mod_iff_coprime]
      exact hx.2.2.mul_left hcop
  have hinj : Set.InjOn f ↑(S p ×ˢ S q) := fun ⟨r₁, r₂⟩ h₁ ⟨s₁, s₂⟩ h₂ heq => by
    simp only [S, Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_range] at h₁ h₂
    exact Prod.ext
      ((Nat.ModEq.cancel_right_of_coprime hcop
        ((hrem r₁ r₂).1.symm.trans ((congrArg (· % p) heq).trans (hrem s₁ s₂).1))).eq_of_lt_of_lt
        h₁.1.1 h₂.1.1)
      ((Nat.ModEq.cancel_right_of_coprime hcop.symm
        ((hrem r₁ r₂).2.symm.trans ((congrArg (· % q) heq).trans (hrem s₁ s₂).2))).eq_of_lt_of_lt
        h₁.2.1 h₂.2.1)
  have him : Finset.image f (S p ×ˢ S q) = S (p * q) := Finset.eq_of_subset_of_card_le hsub <| by
    have htot (n : ℕ) : (S n).card = n.totient := by
      simpa only [S, Nat.coprime_comm] using (Nat.totient_eq_card_coprime n).symm
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, htot, htot, htot,
      Nat.totient_mul hcop]
  rw [show (Finset.range (p * q)).filter _ = S (p * q) from rfl, ← him, Finset.sum_image hinj,
    Finset.sum_product]
  refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
  rw [show (r₁ : ℝ) / p + (r₂ : ℝ) / q = (f (r₁, r₂) : ℝ) / (p * q) +
      (((r₁ * q + r₂ * p) / (p * q) : ℕ) : ℝ) by
    have hdiv : (r₁ : ℝ) * q + r₂ * p =
        f (r₁, r₂) + (p * q : ℝ) * ((r₁ * q + r₂ * p) / (p * q) : ℕ) := by
      exact_mod_cast (Nat.div_add_mod (r₁ * q + r₂ * p) (p * q)).symm.trans (by ring)
    field_simp [show (p : ℝ) ≠ 0 by positivity, show (q : ℝ) ≠ 0 by positivity]
    linarith]
  simpa using (Function.Periodic.nat_mul hg ((r₁ * q + r₂ * p) / (p * q)) _).symm

/-! ### Squarefree Montgomery induction and arithmetic large sieve -/

/-- Foundational step toward `#17923` (after [Montgomery1968]; [IwaniecKowalski2004];
primary-source check and `CslibFrontierResults/` registration tracked in `#17923`):
multiplicative large sieve lower bound
`(∏ p ∈ q.primeFactors, (Ω p).card / (p - (Ω p).card)) * ‖∑ a n‖^2 ≤
  ∑ r coprime q, |S(r/q)|^2`
for any squarefree modulus `q` and sequence `a` vanishing on `Ω p` inside `Ioc M (M + N)` for
every prime factor `p ∣ q`. -/
theorem sum_coprime_fourierChar_sq_ge_of_squarefree {q : ℕ} (hsq : Squarefree q)
    (Ω : (p : ℕ) → Finset (ZMod p))
    (hΩ : ∀ p ∈ q.primeFactors, (Ω p).card < p)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ)
    (havoid : ∀ p ∈ q.primeFactors, ∀ n ∈ Finset.Ioc M (M + N), (n : ZMod p) ∈ Ω p → a n = 0) :
    (∏ p ∈ q.primeFactors, ((Ω p).card : ℝ) / ((p : ℝ) - (Ω p).card)) *
        ‖∑ n ∈ Finset.Ioc M (M + N), a n‖ ^ 2 ≤
      ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
        ‖∑ n ∈ Finset.Ioc M (M + N), a n * (Real.fourierChar ((r : ℝ) / q * n) : ℂ)‖ ^ 2 := by
  induction q using Nat.strong_induction_on generalizing a with
  | ind q ih =>
    rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hsq.ne_zero) with rfl | hq_gt
    · simp
    let p := q.minFac
    let q' := q / p
    let F (α : ℝ) : ℝ := ‖∑ n ∈ Finset.Ioc M (M + N), a n * (Real.fourierChar (α * n) : ℂ)‖ ^ 2
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hq_eq : p * q' = q := Nat.mul_div_cancel' (Nat.minFac_dvd q)
    have hcop : Nat.Coprime p q' := Nat.coprime_of_squarefree_mul (hq_eq.symm ▸ hsq)
    have hsq' : Squarefree q' := ((Nat.squarefree_mul hcop).mp (hq_eq.symm ▸ hsq)).2
    have hpf : q.primeFactors = insert p q'.primeFactors := by
      rw [← hq_eq, Nat.primeFactors_mul hp.ne_zero hsq'.ne_zero, hp.primeFactors,
        Finset.singleton_union]
    have hnot : p ∉ q'.primeFactors := fun h =>
      hp.not_dvd_one (hcop ▸ dvd_gcd dvd_rfl (Nat.dvd_of_mem_primeFactors h))
    have hp_mem : p ∈ q.primeFactors := hpf ▸ Finset.mem_insert_self p _
    have hih := ih q' (Nat.div_lt_self (by omega) hp.one_lt) hsq'
      (fun r hr => hΩ r (hpf ▸ Finset.mem_insert_of_mem hr)) a
      fun r hr => havoid r (hpf ▸ Finset.mem_insert_of_mem hr)
    rw [hpf, Finset.prod_insert hnot, mul_assoc]
    refine (mul_le_mul_of_nonneg_left hih (div_nonneg (Nat.cast_nonneg _)
      (sub_nonneg.mpr (by exact_mod_cast (hΩ p hp_mem).le)))).trans ?_
    calc _ ≤ ∑ r₂ ∈ (Finset.range q').filter (fun r => Nat.Coprime r q'),
            ∑ r₁ ∈ (Finset.range p).filter (fun r => Nat.Coprime r p),
              F ((r₁ : ℝ) / p + (r₂ : ℝ) / q') :=
          (Finset.mul_sum ..).trans_le <| Finset.sum_le_sum fun r₂ _ =>
            (sum_coprime_fourierChar_sq_ge_of_avoiding hp (Ω p) (hΩ p hp_mem)
              (fun n => a n * (Real.fourierChar ((r₂ : ℝ) / q' * n) : ℂ)) M N
              fun n hn hm => by simp [havoid p hp_mem n hn hm]).trans_eq <|
              Finset.sum_congr rfl fun r₁ _ =>
                congrArg (‖·‖ ^ 2) <| Finset.sum_congr rfl fun n _ => by
                rw [mul_assoc, ← Circle.coe_mul, ← Real.fourierChar.map_add_eq_mul]
                congr 3
                ring
      _ = _ := by
          rw [Finset.sum_comm]
          simpa only [← hq_eq, Nat.cast_mul] using (sum_coprime_mul_eq_sum_coprime_sum hp.one_le
            (Nat.pos_of_ne_zero hsq'.ne_zero) hcop F fun x => congrArg (‖·‖ ^ 2) <|
              Finset.sum_congr rfl fun n _ => congrArg (a n * ·) <|
                congrArg (Subtype.val : Circle → ℂ) <| by
                  rw [add_mul, one_mul, Real.fourierChar.map_add_eq_mul,
                    Real.fourierChar_apply' (n : ℝ), Circle.exp_two_pi_mul_int, mul_one]).symm

/-- Foundational step toward `#17923` (after [Montgomery1968]; [IwaniecKowalski2004];
primary-source check and `CslibFrontierResults/` registration tracked in `#17923`): Montgomery's
arithmetic large sieve inequality (product form) for sets avoiding `Ω p` modulo primes `p ≤ Q`. -/
theorem arithmetic_largeSieve (Q : ℕ) (Ω : (p : ℕ) → Finset (ZMod p))
    (hΩ : ∀ p, p.Prime → p ≤ Q → (Ω p).card < p)
    (M : ℤ) (N : ℕ) (S : Finset ℤ) (hS : S ⊆ Finset.Ioc M (M + N))
    (havoid : ∀ p, p.Prime → p ≤ Q → ∀ n ∈ S, (n : ZMod p) ∉ Ω p) :
    (S.card : ℝ) *
        ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree,
          ∏ p ∈ q.primeFactors, ((Ω p).card : ℝ) / ((p : ℝ) - (Ω p).card) ≤
      (N : ℝ) + (Q : ℝ) ^ 2 := by
  classical
  rcases Nat.eq_zero_or_pos S.card with hS0 | hS_pos
  · rw [hS0, Nat.cast_zero, zero_mul]
    positivity
  let a : ℤ → ℂ := fun n => if n ∈ S then 1 else 0
  have hsum_a : ∑ n ∈ Finset.Ioc M (M + N), a n = (S.card : ℂ) := by
    simp [a, Finset.inter_eq_right.mpr hS]
  have hsum_norm_sq : ∑ n ∈ Finset.Ioc M (M + N), ‖a n‖ ^ 2 = (S.card : ℝ) := by
    simp [a, apply_ite norm, Finset.inter_eq_right.mpr hS]
  refine le_of_mul_le_mul_right ?_ (Nat.cast_pos.mpr hS_pos)
  calc (S.card : ℝ) * (∑ q ∈ (Finset.Icc 1 Q).filter Squarefree,
          ∏ p ∈ q.primeFactors, ((Ω p).card : ℝ) / ((p : ℝ) - (Ω p).card)) * S.card
      = ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree,
          (∏ p ∈ q.primeFactors, ((Ω p).card : ℝ) / ((p : ℝ) - (Ω p).card)) *
            ‖∑ n ∈ Finset.Ioc M (M + N), a n‖ ^ 2 := by
        rw [hsum_a, Complex.norm_natCast, ← Finset.sum_mul]
        ring
    _ ≤ ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree,
          ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
            ‖∑ n ∈ Finset.Ioc M (M + N), a n * (Real.fourierChar ((r : ℝ) / q * n) : ℂ)‖ ^ 2 := by
        refine Finset.sum_le_sum fun q hq => ?_
        obtain ⟨hqI, hsq⟩ := Finset.mem_filter.mp hq
        have hpQ (p : ℕ) (hp : p ∈ q.primeFactors) :=
          (Nat.le_of_dvd (Finset.mem_Icc.mp hqI).1 (Nat.dvd_of_mem_primeFactors hp)).trans
            (Finset.mem_Icc.mp hqI).2
        exact sum_coprime_fourierChar_sq_ge_of_squarefree hsq Ω
          (fun p hp => hΩ p (Nat.prime_of_mem_primeFactors hp) (hpQ p hp)) a M N
          fun p hp n _ hnΩ => ite_eq_right fun hnS =>
            havoid p (Nat.prime_of_mem_primeFactors hp) (hpQ p hp) n hnS hnΩ
    _ ≤ ∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          ‖∑ n ∈ Finset.Ioc M (M + N), a n * (Real.fourierChar ((r : ℝ) / q * n) : ℂ)‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    _ ≤ ((N : ℝ) + (Q : ℝ) ^ 2) * S.card := hsum_norm_sq ▸ farey_largeSieve Q a M N

private lemma prod_avoid_ratio_nonneg {Q : ℕ} (Ω : (p : ℕ) → Finset (ZMod p))
    (hΩ : ∀ p, p.Prime → p ≤ Q → (Ω p).card < p)
    {q : ℕ} (hq : q ∈ (Finset.Icc 1 Q).filter Squarefree) :
    0 ≤ ∏ p ∈ q.primeFactors, ((Ω p).card : ℝ) / ((p : ℝ) - (Ω p).card) := by
  have hqI := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
  refine Finset.prod_nonneg fun p hp => div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ?_)
  exact_mod_cast (hΩ p (Nat.prime_of_mem_primeFactors hp)
    ((Nat.le_of_dvd hqI.1 (Nat.dvd_of_mem_primeFactors hp)).trans hqI.2)).le

/-- Foundational step toward `#17923` (after [Montgomery1968]; [IwaniecKowalski2004];
primary-source check and `CslibFrontierResults/` registration tracked in `#17923`): division form
of Montgomery's arithmetic large sieve inequality for `1 ≤ Q`. -/
theorem arithmetic_largeSieve_div (Q : ℕ) (hQ : 1 ≤ Q) (Ω : (p : ℕ) → Finset (ZMod p))
    (hΩ : ∀ p, p.Prime → p ≤ Q → (Ω p).card < p)
    (M : ℤ) (N : ℕ) (S : Finset ℤ) (hS : S ⊆ Finset.Ioc M (M + N))
    (havoid : ∀ p, p.Prime → p ≤ Q → ∀ n ∈ S, (n : ZMod p) ∉ Ω p) :
    (S.card : ℝ) ≤ ((N : ℝ) + (Q : ℝ) ^ 2) /
      ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree,
        ∏ p ∈ q.primeFactors, ((Ω p).card : ℝ) / ((p : ℝ) - (Ω p).card) :=
  (le_div_iff₀ <| zero_lt_one.trans_le <| by
    simpa using Finset.single_le_sum (fun q hq => prod_avoid_ratio_nonneg Ω hΩ hq)
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hQ⟩, squarefree_one⟩)).mpr
    (arithmetic_largeSieve Q Ω hΩ M N S hS havoid)

/-! ### Harmonic comparison and interval prime upper bound -/

private lemma totient_eq_prod_sub_one_of_squarefree {q : ℕ} (hsq : Squarefree q) :
    q.totient = ∏ p ∈ q.primeFactors, (p - 1) := by
  have h := Nat.totient_eq_div_primeFactors_mul q
  rwa [Nat.prod_primeFactors_of_squarefree hsq, Nat.div_self (Nat.pos_of_ne_zero hsq.ne_zero),
    one_mul] at h

private lemma sum_inv_radical_eq_le_inv_totient (Q q : ℕ) (hsq : Squarefree q) :
    ∑ m ∈ (Finset.Icc 1 Q).filter (fun m => ∏ p ∈ m.primeFactors, p = q), (m : ℝ)⁻¹ ≤
      (q.totient : ℝ)⁻¹ := by
  let S := (Finset.Icc 1 Q).filter (fun m => ∏ p ∈ m.primeFactors, p = q)
  let φ : ℕ → ∀ p ∈ q.primeFactors, ℕ := fun m p _ => m.factorization p
  have hpf (m : ℕ) (hm : m ∈ S) : m.primeFactors = q.primeFactors := by
    rw [← (Finset.mem_filter.mp hm).2, Nat.primeFactors_prod_primeFactors]
  have hpos (m : ℕ) (hm : m ∈ S) : m ≠ 0 := by
    linarith [(Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1]
  have hinj : Set.InjOn φ ↑S := fun m₁ h₁ m₂ h₂ heq => by
    rw [Nat.prod_primeFactors_pow_factorization (hpos m₁ h₁),
      Nat.prod_primeFactors_pow_factorization (hpos m₂ h₂), hpf m₁ h₁, hpf m₂ h₂]
    exact Finset.prod_congr rfl fun p hp => congrArg (p ^ ·) (congrFun (congrFun heq p) hp)
  let G (g : ∀ p ∈ q.primeFactors, ℕ) : ℝ :=
    ∏ x ∈ q.primeFactors.attach, (x.val : ℝ)⁻¹ ^ g x.val x.property
  calc ∑ m ∈ S, (m : ℝ)⁻¹
      = ∑ g ∈ S.image φ, G g := by
        rw [Finset.sum_image fun _ h₁ _ h₂ => hinj h₁ h₂]
        refine Finset.sum_congr rfl fun m hm => ?_
        conv_lhs =>
          rw [Nat.prod_primeFactors_pow_factorization (hpos m hm), hpf m hm, ← Finset.prod_attach]
        simp only [G, φ, Nat.cast_prod, Nat.cast_pow, ← Finset.prod_inv_distrib, inv_pow]
    _ ≤ ∑ g ∈ q.primeFactors.pi (fun _ => Finset.Icc 1 Q), G g :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr fun m hm =>
          Finset.mem_pi.mpr fun p hp => Finset.mem_Icc.mpr
            ⟨(Nat.prime_of_mem_primeFactors (hpf m hm ▸ hp)).factorization_pos_of_dvd (hpos m hm)
              (Nat.dvd_of_mem_primeFactors (hpf m hm ▸ hp)),
            (Nat.factorization_lt p (hpos m hm)).le.trans
              (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2⟩)
          fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity
    _ = ∏ p ∈ q.primeFactors, ∑ k ∈ Finset.Icc 1 Q, (p : ℝ)⁻¹ ^ k :=
        (Finset.prod_sum q.primeFactors (fun _ => Finset.Icc 1 Q) fun p k => (p : ℝ)⁻¹ ^ k).symm
    _ ≤ ∏ p ∈ q.primeFactors, ((p - 1 : ℕ) : ℝ)⁻¹ :=
        Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) fun p hp => by
          have hpr := Nat.prime_of_mem_primeFactors hp
          rw [show Finset.Icc 1 Q = Finset.Ico 1 (Q + 1) from Finset.ext fun _ => by
              simp only [Finset.mem_Icc, Finset.mem_Ico]; omega,
            Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel,
            Nat.cast_pred hpr.pos, ← one_div ((p : ℝ) - 1),
            le_div_iff₀ (sub_pos.mpr (by exact_mod_cast hpr.one_lt)), Finset.sum_mul,
            Finset.sum_congr rfl fun k _ => show (p : ℝ)⁻¹ ^ (1 + k) * ((p : ℝ) - 1) =
              (p : ℝ)⁻¹ ^ k - (p : ℝ)⁻¹ ^ (k + 1) by
                rw [pow_add, pow_one, pow_succ']
                field_simp [hpr.ne_zero],
            Finset.sum_range_sub' (fun k => (p : ℝ)⁻¹ ^ k) Q, pow_zero]
          linarith [show (0 : ℝ) ≤ (p : ℝ)⁻¹ ^ Q by positivity]
    _ = (q.totient : ℝ)⁻¹ := by
        rw [Finset.prod_inv_distrib, ← Nat.cast_prod, totient_eq_prod_sub_one_of_squarefree hsq]

/-- Foundational step toward `#17923` (after [Montgomery1968]; primary-source check and
`CslibFrontierResults/` registration tracked in `#17923`): comparison between the harmonic sum
`∑ m ∈ Icc 1 Q, 1 / m` and the squarefree inverse-totient sum
`∑ q ∈ (Icc 1 Q).filter Squarefree, 1 / q.totient`. -/
theorem harmonic_le_sum_squarefree_inv_totient (Q : ℕ) :
    ∑ m ∈ Finset.Icc 1 Q, (m : ℝ)⁻¹ ≤
      ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree, (q.totient : ℝ)⁻¹ := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.Icc 1 Q)
    (t := (Finset.Icc 1 Q).filter Squarefree) (g := fun m => ∏ p ∈ m.primeFactors, p)
    fun m hm => Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos,
       (Nat.le_of_dvd (Finset.mem_Icc.mp hm).1 (Nat.prod_primeFactors_dvd m)).trans
         (Finset.mem_Icc.mp hm).2⟩, Nat.squarefree_prod_primeFactors m⟩]
  exact Finset.sum_le_sum fun q hq =>
    sum_inv_radical_eq_le_inv_totient Q q (Finset.mem_filter.mp hq).2

/-- Foundational step toward `#17923` (after [Montgomery1968]; primary-source check and
`CslibFrontierResults/` registration tracked in `#17923`): large-sieve upper bound
`(N + Q ^ 2) / Real.log (Q + 1)` for the number of primes `p > Q` in `Ioc M (M + N)`
(`1 ≤ Q`). -/
theorem card_primes_Ioc_le_largeSieve (Q : ℕ) (hQ : 1 ≤ Q) (M : ℤ) (N : ℕ) :
    (((Finset.Ioc M (M + N)).filter (fun n => n.natAbs.Prime ∧ (Q : ℤ) < n)).card : ℝ) ≤
      ((N : ℝ) + (Q : ℝ) ^ 2) / Real.log ((Q : ℝ) + 1) := by
  let S := (Finset.Ioc M (M + N)).filter (fun n => n.natAbs.Prime ∧ (Q : ℤ) < n)
  let Ω : (p : ℕ) → Finset (ZMod p) := fun _ => {0}
  have hls := arithmetic_largeSieve Q Ω (fun p hp _ => by simpa [Ω] using hp.one_lt) M N S
    (Finset.filter_subset _ _) fun p hp hpQ n hn h0 => by
      have ⟨_, hprime_n, hQn⟩ := Finset.mem_filter.mp hn
      have := (Nat.prime_dvd_prime_iff_eq hp hprime_n).mp
        (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd n p).mp (by simpa [Ω] using h0)))
      omega
  have hsum_eq : ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree,
        ∏ p ∈ q.primeFactors, ((Ω p).card : ℝ) / ((p : ℝ) - (Ω p).card) =
      ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree, (q.totient : ℝ)⁻¹ :=
    Finset.sum_congr rfl fun q hq => by
      rw [totient_eq_prod_sub_one_of_squarefree (Finset.mem_filter.mp hq).2, Nat.cast_prod,
        ← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun p hp => by
        simp only [Ω, Finset.card_singleton, Nat.cast_one, one_div,
          Nat.cast_pred (Nat.prime_of_mem_primeFactors hp).pos]
  have hcmp : Real.log ((Q : ℝ) + 1) ≤
      ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree, (q.totient : ℝ)⁻¹ :=
    (by simpa only [Nat.cast_add, Nat.cast_one, harmonic_eq_sum_Icc, Rat.cast_sum,
        Rat.cast_inv, Rat.cast_natCast] using log_add_one_le_harmonic Q :
      Real.log ((Q : ℝ) + 1) ≤ ∑ m ∈ Finset.Icc 1 Q, (m : ℝ)⁻¹).trans
      (harmonic_le_sum_squarefree_inv_totient Q)
  rw [le_div_iff₀ (Real.log_pos (by exact_mod_cast (by omega : 1 < Q + 1)))]
  exact (mul_le_mul_of_nonneg_left hcmp (Nat.cast_nonneg _)).trans (hsum_eq ▸ hls)

/-! ### Linnik's large sieve bound for quadratic non-residues -/

/-- Foundational step toward `#17923` (after [Linnik1941]; [IwaniecKowalski2004]; primary-source
check and `CslibFrontierResults/` registration tracked in `#17923`): prime-level large-sieve
inequality `S.card * (1 + P.card / 2) ≤ N + Q ^ 2` whenever every element of `S ⊆ Ioc M (M + N)`
is a square modulo every prime `p ∈ P` (`2 < p ≤ Q`, permitting `p ∣ n`, i.e., no quadratic
non-residues modulo `p`). -/
theorem linnik_quadResidue_primes_card_le (Q : ℕ) (M : ℤ) (N : ℕ) (S : Finset ℤ)
    (hS : S ⊆ Finset.Ioc M (M + N)) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 2 < p ∧ p ≤ Q)
    (hqr : ∀ p ∈ P, ∀ n ∈ S, IsSquare (n : ZMod p)) :
    (S.card : ℝ) * (1 + (P.card : ℝ) / 2) ≤ (N : ℝ) + (Q : ℝ) ^ 2 := by
  classical
  rcases Finset.eq_empty_or_nonempty P with rfl | ⟨p₀, hp₀⟩
  · have hleR : (S.card : ℝ) ≤ N := by
      exact_mod_cast (Finset.card_le_card hS).trans_eq (by simp [Int.card_Ioc])
    simpa only [Finset.card_empty, Nat.cast_zero, zero_div, add_zero, mul_one] using
      hleR.trans (le_add_of_nonneg_right (by positivity))
  have h1Q : 1 ≤ Q := (hP p₀ hp₀).1.one_le.trans (hP p₀ hp₀).2.2
  let Ω : (p : ℕ) → Finset (ZMod p) := fun p =>
    if hpP : p ∈ P then
      have : NeZero p := ⟨(hP p hpP).1.ne_zero⟩
      (Finset.univ : Finset (ZMod p)).filter (fun x => ¬IsSquare x)
    else ∅
  have hΩ_card (p : ℕ) (hp : p ∈ P) : (Ω p).card * 2 = p - 1 := by
    have ⟨hp_pr, hp3, _⟩ := hP p hp
    have : Fact p.Prime := ⟨hp_pr⟩
    simp only [Ω, dite_eq_left hp]
    rw [← Finset.card_bij (s := Finset.univ.filter fun u : (ZMod p)ˣ => ¬IsSquare u)
        (t := Finset.univ.filter fun x : ZMod p => ¬IsSquare x)
        (fun u _ => (u : ZMod p)) (fun _ hu => by simpa [Units.isSquare_coe_iff] using hu)
        (fun _ _ _ _ h => Units.ext h) fun x hx =>
          ⟨Units.mk0 x fun h0 => (Finset.mem_filter.mp hx).2 (h0 ▸ ⟨0, by ring⟩),
            by simpa [← Units.isSquare_coe_iff] using hx, Units.val_mk0 _⟩,
      card_nonsquares_units p hp3, mul_comm, two_mul_card_squares_units p hp3,
      ZMod.card_units_eq_totient, Nat.totient_prime hp_pr]
  have hΩ : ∀ p, p.Prime → p ≤ Q → (Ω p).card < p := fun p hp _ => by
    by_cases hpP : p ∈ P
    · exact Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ zero_lt_two)
        (hΩ_card p hpP ▸ Nat.sub_lt hp.pos one_pos)
    · simpa [Ω, hpP] using hp.pos
  have havoid : ∀ p, p.Prime → p ≤ Q → ∀ n ∈ S, (n : ZMod p) ∉ Ω p := fun p _ _ n hn => by
    by_cases hpP : p ∈ P
    · simpa [Ω, hpP] using hqr p hpP n hn
    · simp [Ω, hpP]
  have hsum_ge : 1 + (P.card : ℝ) / 2 ≤ ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree,
      ∏ p ∈ q.primeFactors, ((Ω p).card : ℝ) / ((p : ℝ) - (Ω p).card) :=
    calc 1 + (P.card : ℝ) / 2 = 1 + ∑ p ∈ P, (1 / 2 : ℝ) := by simp [div_eq_mul_inv]
      _ ≤ 1 + ∑ p ∈ P, ∏ r ∈ p.primeFactors, ((Ω r).card : ℝ) / ((r : ℝ) - (Ω r).card) := by
          gcongr with p hp
          have ⟨hp_pr, hp3, _⟩ := hP p hp
          have hc := hΩ_card p hp
          rw [hp_pr.primeFactors, Finset.prod_singleton,
            div_le_div_iff₀ (by norm_num)
              (sub_pos.mpr (by exact_mod_cast (by omega : (Ω p).card < p))),
            one_mul, ← Nat.cast_sub (by omega : (Ω p).card ≤ p)]
          exact_mod_cast (by omega : p - (Ω p).card ≤ (Ω p).card * 2)
      _ = ∑ q ∈ insert 1 P, ∏ r ∈ q.primeFactors, ((Ω r).card : ℝ) / ((r : ℝ) - (Ω r).card) := by
          rw [Finset.sum_insert fun h => by linarith [(hP 1 h).2.1]]
          simp
      _ ≤ ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree,
            ∏ p ∈ q.primeFactors, ((Ω p).card : ℝ) / ((p : ℝ) - (Ω p).card) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_subset
            (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, h1Q⟩, squarefree_one⟩)
            fun q hqP => Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨(hP q hqP).1.one_le, (hP q hqP).2.2⟩, (hP q hqP).1.squarefree⟩)
            fun q hq _ => prod_avoid_ratio_nonneg Ω hΩ hq
  exact (mul_le_mul_of_nonneg_left hsum_ge (Nat.cast_nonneg _)).trans
    (arithmetic_largeSieve Q Ω hΩ M N S hS havoid)

end Cslib.NumberTheory.LargeSieve
