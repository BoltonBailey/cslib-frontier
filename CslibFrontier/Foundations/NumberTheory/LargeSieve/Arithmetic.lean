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

/-! ### Per-modulus Parseval identity and CRT product reduction -/

private lemma fourierChar_div_mul_eq_stdAddChar {q : ℕ} [NeZero q] (r : ZMod q) (n : ℤ) :
    (Real.fourierChar ((r.val : ℝ) / q * n) : ℂ) = ZMod.stdAddChar (r * (n : ZMod q)) := by
  have hcoe := ZMod.stdAddChar_coe (N := q) ((r.val : ℤ) * n)
  push_cast at hcoe
  rw [ZMod.natCast_zmod_val] at hcoe
  rw [hcoe, Real.fourierChar_apply]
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
  have hfib : ∀ r : ZMod q,
      ∑ n ∈ Finset.Ioc M (M + N), a n * (Real.fourierChar ((r.val : ℝ) / q * n) : ℂ) =
        ∑ c : ZMod q, B c * ZMod.stdAddChar (r * c) := fun r => by
    have hpart := Finset.sum_fiberwise_of_maps_to (s := Finset.Ioc M (M + N)) (t := Finset.univ)
      (g := fun n : ℤ => (n : ZMod q)) (fun _ _ => Finset.mem_univ _)
      (f := fun n => a n * ZMod.stdAddChar (r * (n : ZMod q)))
    rw [Finset.sum_congr rfl fun n _ => by rw [fourierChar_div_mul_eq_stdAddChar], ← hpart]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun n hn => by rw [(Finset.mem_filter.mp hn).2]
  have hbij : ∑ r ∈ Finset.range q,
        ‖∑ n ∈ Finset.Ioc M (M + N), a n * (Real.fourierChar ((r : ℝ) / q * n) : ℂ)‖ ^ 2 =
      ∑ r : ZMod q, ‖∑ c : ZMod q, B c * ZMod.stdAddChar (r * c)‖ ^ 2 :=
    Finset.sum_bij (fun r _ => (r : ZMod q)) (fun _ _ => Finset.mem_univ _)
      (fun r₁ hr₁ r₂ hr₂ h => by
        simpa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hr₁),
          ZMod.val_natCast_of_lt (Finset.mem_range.mp hr₂)] using congrArg ZMod.val h)
      (fun r _ => ⟨r.val, Finset.mem_range.mpr (ZMod.val_lt r), ZMod.natCast_zmod_val r⟩)
      (fun r hr => by rw [← hfib (r : ZMod q), ZMod.val_natCast_of_lt (Finset.mem_range.mp hr)])
  have hparseval_c : ((∑ r ∈ Finset.range q,
        ‖∑ n ∈ Finset.Ioc M (M + N),
          a n * (Real.fourierChar ((r : ℝ) / q * n) : ℂ)‖ ^ 2 : ℝ) : ℂ) =
      (((q : ℝ) * ∑ c : ZMod q, ‖B c‖ ^ 2 : ℝ) : ℂ) := by
    rw [hbij, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum]
    simp_rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, Finset.sum_mul,
      star_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap : ∑ c₁ : ZMod q, ∑ r : ZMod q, ∑ c₂ : ZMod q,
          B c₁ * ZMod.stdAddChar (r * c₁) * star (B c₂ * ZMod.stdAddChar (r * c₂)) =
        ∑ c₁ : ZMod q, ∑ c₂ : ZMod q, (B c₁ * star (B c₂)) *
          ∑ r : ZMod q, ZMod.stdAddChar ((c₁ - c₂) * r) := by
      refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_comm.trans
        (Finset.sum_congr rfl fun c₂ _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [star_mul, Complex.star_def, ← AddChar.map_neg_eq_conj, ← Complex.star_def,
        show B c₁ * ZMod.stdAddChar (r * c₁) * (ZMod.stdAddChar (-(r * c₂)) * star (B c₂)) =
          B c₁ * star (B c₂) * (ZMod.stdAddChar (r * c₁) * ZMod.stdAddChar (-(r * c₂))) by ring,
        ← AddChar.map_add_eq_mul, show r * c₁ + -(r * c₂) = (c₁ - c₂) * r by ring]
    rw [hswap]
    have horth : ∀ c₁ c₂ : ZMod q,
        ∑ r : ZMod q, ZMod.stdAddChar ((c₁ - c₂) * r) = if c₁ = c₂ then (q : ℂ) else 0 :=
      fun c₁ c₂ => by
        rw [Finset.sum_congr rfl fun r _ => congrArg ZMod.stdAddChar (mul_comm (c₁ - c₂) r),
          AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q)]
        simp [sub_eq_zero, ZMod.card]
    simp_rw [horth, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  simpa only [Complex.ofReal_re] using congrArg Complex.re hparseval_c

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
  have hB_zero : ∀ c ∈ Ω, B c = 0 := fun c hc => Finset.sum_eq_zero fun n hn =>
    havoid n (Finset.mem_filter.mp hn).1 ((Finset.mem_filter.mp hn).2 ▸ hc)
  have hsum_eq : ∑ n ∈ Finset.Ioc M (M + N), a n = ∑ c ∈ U, B c := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.Ioc M (M + N)) (t := Finset.univ)
      (g := fun n : ℤ => (n : ZMod p)) (fun _ _ => Finset.mem_univ _) (f := a)
    change ∑ c : ZMod p, B c = _ at hfib
    rw [← hfib, show ∑ c ∈ U, B c = ∑ c : ZMod p, B c - ∑ c ∈ Ω, B c from
      Finset.sum_sdiff_eq_sub (Finset.subset_univ Ω), Finset.sum_eq_zero hB_zero, sub_zero]
  have hCS : ‖∑ n ∈ Finset.Ioc M (M + N), a n‖ ^ 2 ≤ (U.card : ℝ) * ∑ c : ZMod p, ‖B c‖ ^ 2 := by
    rw [hsum_eq]
    have h2 : (∑ c ∈ U, ‖B c‖) ^ 2 ≤ (U.card : ℝ) * ∑ c ∈ U, ‖B c‖ ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq U (fun _ => (1 : ℝ)) (fun c => ‖B c‖)
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le U B) 2).trans <|
      h2.trans <| mul_le_mul_of_nonneg_left
        (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _) (Nat.cast_nonneg _)
  have hsplit : ∑ r ∈ Finset.range p,
        ‖∑ n ∈ Finset.Ioc M (M + N), a n * (Real.fourierChar ((r : ℝ) / p * n) : ℂ)‖ ^ 2 =
      ‖∑ n ∈ Finset.Ioc M (M + N), a n‖ ^ 2 +
        ∑ r ∈ (Finset.range p).filter (fun r => Nat.Coprime r p),
          ‖∑ n ∈ Finset.Ioc M (M + N),
            a n * (Real.fourierChar ((r : ℝ) / p * n) : ℂ)‖ ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hp.pos)]
    congr 1
    · simp
    · refine Finset.sum_congr (Finset.ext fun r => ?_) fun _ _ => rfl
      simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_filter, Nat.coprime_comm,
        hp.coprime_iff_not_dvd]
      exact ⟨fun ⟨hr0, hrp⟩ => ⟨hrp, fun hd => hr0 (Nat.eq_zero_of_dvd_of_lt hd hrp)⟩,
        fun ⟨hrp, hnd⟩ => ⟨fun h0 => hnd (h0 ▸ dvd_zero p), hrp⟩⟩
  have hparseval := sum_range_fourierChar_norm_sq_eq (q := p) a M N
  have hU_card : (U.card : ℝ) = (p : ℝ) - Ω.card := by
    have hsub := Finset.card_sdiff_of_subset (Finset.subset_univ Ω)
    rw [Finset.card_univ, ZMod.card] at hsub
    rw [show U.card = p - Ω.card by simp [U, hsub], Nat.cast_sub hΩ.le]
  have hden_pos : (0 : ℝ) < (p : ℝ) - Ω.card := sub_pos.mpr (by exact_mod_cast hΩ)
  rw [hsplit] at hparseval
  rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  have hp_mul : (p : ℝ) * ‖∑ n ∈ Finset.Ioc M (M + N), a n‖ ^ 2 ≤
      ((p : ℝ) - Ω.card) * (‖∑ n ∈ Finset.Ioc M (M + N), a n‖ ^ 2 +
        ∑ r ∈ (Finset.range p).filter (fun r => Nat.Coprime r p),
          ‖∑ n ∈ Finset.Ioc M (M + N),
            a n * (Real.fourierChar ((r : ℝ) / p * n) : ℂ)‖ ^ 2) := by
    calc (p : ℝ) * ‖∑ n ∈ Finset.Ioc M (M + N), a n‖ ^ 2
        ≤ (p : ℝ) * ((U.card : ℝ) * ∑ c : ZMod p, ‖B c‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hCS (Nat.cast_nonneg _)
      _ = ((p : ℝ) - Ω.card) * (‖∑ n ∈ Finset.Ioc M (M + N), a n‖ ^ 2 +
          ∑ r ∈ (Finset.range p).filter (fun r => Nat.Coprime r p),
            ‖∑ n ∈ Finset.Ioc M (M + N),
              a n * (Real.fourierChar ((r : ℝ) / p * n) : ℂ)‖ ^ 2) := by
          rw [← mul_assoc, mul_comm (p : ℝ), mul_assoc, ← hparseval, hU_card]
  linarith

private lemma sum_coprime_mul_eq_sum_coprime_sum {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hcop : Nat.Coprime p q) (g : ℝ → ℝ) (hg : ∀ x : ℝ, g (x + 1) = g x) :
    ∑ r ∈ (Finset.range (p * q)).filter (fun r => Nat.Coprime r (p * q)), g ((r : ℝ) / (p * q)) =
      ∑ r₁ ∈ (Finset.range p).filter (fun r => Nat.Coprime r p),
        ∑ r₂ ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          g ((r₁ : ℝ) / p + (r₂ : ℝ) / q) := by
  let S₁ := (Finset.range p).filter (fun r => Nat.Coprime r p)
  let S₂ := (Finset.range q).filter (fun r => Nat.Coprime r q)
  let S := (Finset.range (p * q)).filter (fun r => Nat.Coprime r (p * q))
  let f : ℕ × ℕ → ℕ := fun x => (x.1 * q + x.2 * p) % (p * q)
  have hpq_pos : 0 < p * q := Nat.mul_pos hp hq
  have hrem : ∀ x y : ℕ, f (x, y) % p = (x * q) % p ∧ f (x, y) % q = (y * p) % q := fun x y =>
    ⟨by simp only [f, Nat.mod_mod_of_dvd _ (dvd_mul_right p q), Nat.add_mod, Nat.mul_mod_left,
        add_zero, Nat.mod_mod],
     by simp only [f, Nat.mod_mod_of_dvd _ (dvd_mul_left q p), Nat.add_mod, Nat.mul_mod_left,
        zero_add, Nat.mod_mod]⟩
  have him_sub : Finset.image f (S₁ ×ˢ S₂) ⊆ S := Finset.image_subset_iff.mpr fun ⟨r₁, r₂⟩ hx => by
    have ⟨hr₁, hr₂⟩ := Finset.mem_product.mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hpq_pos), .mul_right ?_ ?_⟩
    · rw [← ZMod.coprime_mod_iff_coprime, (hrem r₁ r₂).1, ZMod.coprime_mod_iff_coprime]
      exact (Finset.mem_filter.mp hr₁).2.mul_left hcop.symm
    · rw [← ZMod.coprime_mod_iff_coprime, (hrem r₁ r₂).2, ZMod.coprime_mod_iff_coprime]
      exact (Finset.mem_filter.mp hr₂).2.mul_left hcop
  have hinj : Set.InjOn f ↑(S₁ ×ˢ S₂) := fun ⟨r₁, r₂⟩ h₁ ⟨s₁, s₂⟩ h₂ heq => by
    have h₁' := Finset.mem_product.mp (Finset.mem_coe.mp h₁)
    have h₂' := Finset.mem_product.mp (Finset.mem_coe.mp h₂)
    exact Prod.ext
      (Nat.ModEq.eq_of_lt_of_lt
        (Nat.ModEq.cancel_right_of_coprime hcop
          ((hrem r₁ r₂).1.symm.trans ((congrArg (· % p) heq).trans (hrem s₁ s₂).1)))
        (Finset.mem_range.mp (Finset.mem_filter.mp h₁'.1).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp h₂'.1).1))
      (Nat.ModEq.eq_of_lt_of_lt
        (Nat.ModEq.cancel_right_of_coprime hcop.symm
          ((hrem r₁ r₂).2.symm.trans ((congrArg (· % q) heq).trans (hrem s₁ s₂).2)))
        (Finset.mem_range.mp (Finset.mem_filter.mp h₁'.2).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp h₂'.2).1))
  have hcard : S.card ≤ (Finset.image f (S₁ ×ˢ S₂)).card := by
    have htot : ∀ n : ℕ, ((Finset.range n).filter (fun r => Nat.Coprime r n)).card = n.totient :=
      fun n => by
        simp only [Nat.totient_eq_card_coprime]
        congr 1
        ext r
        simp [Nat.coprime_comm]
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, htot, htot, htot,
      Nat.totient_mul hcop]
  have him_eq : Finset.image f (S₁ ×ˢ S₂) = S := Finset.eq_of_subset_of_card_le him_sub hcard
  dsimp only [S] at him_eq
  rw [← him_eq, Finset.sum_image hinj, Finset.sum_product]
  refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
  have heq_r : ((r₁ * q + r₂ * p : ℕ) : ℝ) = (f (r₁, r₂) : ℝ) +
      ((p * q : ℕ) : ℝ) * (((r₁ * q + r₂ * p) / (p * q) : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod (r₁ * q + r₂ * p) (p * q)).symm.trans (by ring)
  rw [show (r₁ : ℝ) / p + (r₂ : ℝ) / q =
      ((f (r₁, r₂) : ℝ) / (p * q)) + (((r₁ * q + r₂ * p) / (p * q) : ℕ) : ℝ) by
    push_cast at heq_r ⊢
    field_simp [show (p : ℝ) ≠ 0 by positivity, show (q : ℝ) ≠ 0 by positivity]
    linarith]
  simpa using (Function.Periodic.nat_mul hg ((r₁ * q + r₂ * p) / (p * q))
    ((f (r₁, r₂) : ℝ) / (p * q))).symm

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
    have hq : 1 ≤ q := Nat.pos_of_ne_zero hsq.ne_zero
    rcases eq_or_lt_of_le hq with rfl | hq_gt
    · simp
    let p := q.minFac
    have hp_prime : p.Prime := Nat.minFac_prime (by omega)
    let q' := q / p
    have hq_eq : p * q' = q := Nat.mul_div_cancel' (Nat.minFac_dvd q)
    have hq'_pos : 1 ≤ q' := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.minFac_dvd q)) hp_prime.pos
    have hq'_lt : q' < q := Nat.div_lt_self (by omega) hp_prime.one_lt
    have hcop_pq' : Nat.Coprime p q' := Nat.coprime_of_squarefree_mul (hq_eq.symm ▸ hsq)
    have hsq_mul := (Nat.squarefree_mul hcop_pq').mp (hq_eq.symm ▸ hsq)
    have hp_mem : p ∈ q.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp_prime, Nat.minFac_dvd q, by omega⟩
    have hpf_eq : q.primeFactors = insert p q'.primeFactors := by
      rw [← hq_eq, Nat.primeFactors_mul hp_prime.ne_zero (by omega), hp_prime.primeFactors,
        Finset.singleton_union]
    have hnot_mem : p ∉ q'.primeFactors := fun h =>
      hp_prime.not_dvd_one (hcop_pq' ▸ dvd_gcd dvd_rfl (Nat.dvd_of_mem_primeFactors h))
    have hih := ih q' hq'_lt hsq_mul.2
      (fun r hr => hΩ r (hpf_eq ▸ Finset.mem_insert_of_mem hr)) a
      (fun r hr => havoid r (hpf_eq ▸ Finset.mem_insert_of_mem hr))
    have hstep_p : ∀ r₂ ∈ (Finset.range q').filter (fun r => Nat.Coprime r q'),
        ((Ω p).card : ℝ) / ((p : ℝ) - (Ω p).card) *
          ‖∑ n ∈ Finset.Ioc M (M + N), a n * (Real.fourierChar ((r₂ : ℝ) / q' * n) : ℂ)‖ ^ 2 ≤
        ∑ r₁ ∈ (Finset.range p).filter (fun r => Nat.Coprime r p),
          ‖∑ n ∈ Finset.Ioc M (M + N), a n *
            (Real.fourierChar (((r₁ : ℝ) / p + (r₂ : ℝ) / q') * n) : ℂ)‖ ^ 2 := fun r₂ _ => by
      have hp_b := sum_coprime_fourierChar_sq_ge_of_avoiding hp_prime (Ω p) (hΩ p hp_mem)
        (fun n => a n * (Real.fourierChar ((r₂ : ℝ) / q' * n) : ℂ)) M N
        (fun n hn hm => by simp [havoid p hp_mem n hn hm])
      refine hp_b.trans_eq (Finset.sum_congr rfl fun r₁ _ => ?_)
      congr 2
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [mul_assoc, ← Circle.coe_mul, ← Real.fourierChar.map_add_eq_mul]
      congr 3
      ring
    have hcrt := sum_coprime_mul_eq_sum_coprime_sum hp_prime.one_le hq'_pos hcop_pq'
      (fun α => ‖∑ n ∈ Finset.Ioc M (M + N), a n * (Real.fourierChar (α * n) : ℂ)‖ ^ 2)
      (fun x => by
        congr 2
        refine Finset.sum_congr rfl fun n _ => ?_
        congr 2
        rw [add_mul, one_mul, Real.fourierChar.map_add_eq_mul, Real.fourierChar_apply' (n : ℝ),
          Circle.exp_two_pi_mul_int, mul_one])
    have hprod_pos : 0 ≤ ((Ω p).card : ℝ) / ((p : ℝ) - (Ω p).card) :=
      div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast (hΩ p hp_mem).le))
    rw [hpf_eq, Finset.prod_insert hnot_mem, mul_assoc]
    calc ((Ω p).card : ℝ) / ((p : ℝ) - (Ω p).card) * _
        ≤ ((Ω p).card : ℝ) / ((p : ℝ) - (Ω p).card) *
            ∑ r₂ ∈ (Finset.range q').filter (fun r => Nat.Coprime r q'),
              ‖∑ n ∈ Finset.Ioc M (M + N),
                a n * (Real.fourierChar ((r₂ : ℝ) / q' * n) : ℂ)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hih hprod_pos
      _ ≤ ∑ r₂ ∈ (Finset.range q').filter (fun r => Nat.Coprime r q'),
            ∑ r₁ ∈ (Finset.range p).filter (fun r => Nat.Coprime r p),
              ‖∑ n ∈ Finset.Ioc M (M + N), a n *
                (Real.fourierChar (((r₁ : ℝ) / p + (r₂ : ℝ) / q') * n) : ℂ)‖ ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum hstep_p
      _ = ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
            ‖∑ n ∈ Finset.Ioc M (M + N), a n * (Real.fourierChar ((r : ℝ) / q * n) : ℂ)‖ ^ 2 := by
          rw [Finset.sum_comm]
          simpa only [← hq_eq, Nat.cast_mul] using hcrt.symm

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
    simp only [a, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext n
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hn => hS hn
  have hnorm_sq_sum : ‖∑ n ∈ Finset.Ioc M (M + N), a n‖ ^ 2 = (S.card : ℝ) ^ 2 := by
    rw [hsum_a, Complex.norm_natCast]
  have hsum_norm_sq : ∑ n ∈ Finset.Ioc M (M + N), ‖a n‖ ^ 2 = (S.card : ℝ) := by
    rw [show ∑ n ∈ Finset.Ioc M (M + N), ‖a n‖ ^ 2 =
        ∑ n ∈ Finset.Ioc M (M + N), if n ∈ S then (1 : ℝ) else 0 from
      Finset.sum_congr rfl fun n _ => by
        simp only [a]
        split_ifs
        · simp
        · simp]
    simp only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have hfarey := farey_largeSieve Q a M N
  rw [hsum_norm_sq] at hfarey
  have hlower : ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree,
        (∏ p ∈ q.primeFactors, ((Ω p).card : ℝ) / ((p : ℝ) - (Ω p).card)) * (S.card : ℝ) ^ 2 ≤
      ((N : ℝ) + (Q : ℝ) ^ 2) * (S.card : ℝ) := by
    calc ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree,
            (∏ p ∈ q.primeFactors, ((Ω p).card : ℝ) / ((p : ℝ) - (Ω p).card)) * (S.card : ℝ) ^ 2
        ≤ ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree,
            ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
              ‖∑ n ∈ Finset.Ioc M (M + N),
                a n * (Real.fourierChar ((r : ℝ) / q * n) : ℂ)‖ ^ 2 := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hq' := Finset.mem_filter.mp hq
          have hq_mem := Finset.mem_Icc.mp hq'.1
          rw [← hnorm_sq_sum]
          refine sum_coprime_fourierChar_sq_ge_of_squarefree hq'.2 Ω (fun p hp => hΩ p
            (Nat.prime_of_mem_primeFactors hp)
            ((Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans hq_mem.2)) a M N
            (fun p hp n _ hnΩ => by
              simp only [a]
              split_ifs with hnS
              · exact False.elim (havoid p (Nat.prime_of_mem_primeFactors hp)
                  ((Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans hq_mem.2)
                  n hnS hnΩ)
              · rfl)
      _ ≤ ∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
            ‖∑ n ∈ Finset.Ioc M (M + N), a n * (Real.fourierChar ((r : ℝ) / q * n) : ℂ)‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ ≤ ((N : ℝ) + (Q : ℝ) ^ 2) * (S.card : ℝ) := hfarey
  rw [← Finset.sum_mul, mul_comm _ ((S.card : ℝ) ^ 2), sq, mul_assoc,
    mul_comm ((N : ℝ) + (Q : ℝ) ^ 2) (S.card : ℝ)] at hlower
  exact le_of_mul_le_mul_left hlower (Nat.cast_pos.mpr hS_pos)

private lemma prod_avoid_ratio_nonneg {Q : ℕ} (Ω : (p : ℕ) → Finset (ZMod p))
    (hΩ : ∀ p, p.Prime → p ≤ Q → (Ω p).card < p)
    {q : ℕ} (hq : q ∈ (Finset.Icc 1 Q).filter Squarefree) :
    0 ≤ ∏ p ∈ q.primeFactors, ((Ω p).card : ℝ) / ((p : ℝ) - (Ω p).card) := by
  have hq' := Finset.mem_filter.mp hq
  refine Finset.prod_nonneg fun p hp => div_nonneg (Nat.cast_nonneg _) ?_
  have hp_pr := Nat.prime_of_mem_primeFactors hp
  have hp_le : p ≤ Q := (Nat.le_of_dvd (Finset.mem_Icc.mp hq'.1).1
    (Nat.dvd_of_mem_primeFactors hp)).trans (Finset.mem_Icc.mp hq'.1).2
  exact sub_nonneg.mpr (by exact_mod_cast (hΩ p hp_pr hp_le).le)

/-- Foundational step toward `#17923` (after [Montgomery1968]; [IwaniecKowalski2004];
primary-source check and `CslibFrontierResults/` registration tracked in `#17923`): division form
of Montgomery's arithmetic large sieve inequality for `1 ≤ Q`. -/
theorem arithmetic_largeSieve_div (Q : ℕ) (hQ : 1 ≤ Q) (Ω : (p : ℕ) → Finset (ZMod p))
    (hΩ : ∀ p, p.Prime → p ≤ Q → (Ω p).card < p)
    (M : ℤ) (N : ℕ) (S : Finset ℤ) (hS : S ⊆ Finset.Ioc M (M + N))
    (havoid : ∀ p, p.Prime → p ≤ Q → ∀ n ∈ S, (n : ZMod p) ∉ Ω p) :
    (S.card : ℝ) ≤ ((N : ℝ) + (Q : ℝ) ^ 2) /
      ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree,
        ∏ p ∈ q.primeFactors, ((Ω p).card : ℝ) / ((p : ℝ) - (Ω p).card) := by
  have hL_pos : 0 < ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree,
      ∏ p ∈ q.primeFactors, ((Ω p).card : ℝ) / ((p : ℝ) - (Ω p).card) := by
    have h1_mem : (1 : ℕ) ∈ (Finset.Icc 1 Q).filter Squarefree :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hQ⟩, squarefree_one⟩
    have hge1 : (1 : ℝ) ≤ ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree,
        ∏ p ∈ q.primeFactors, ((Ω p).card : ℝ) / ((p : ℝ) - (Ω p).card) := by
      simpa using Finset.single_le_sum (fun q hq => prod_avoid_ratio_nonneg Ω hΩ hq) h1_mem
    linarith
  exact (le_div_iff₀ hL_pos).mpr (arithmetic_largeSieve Q Ω hΩ M N S hS havoid)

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
  let T := q.primeFactors.pi (fun _ => Finset.range Q)
  let φ : ℕ → ∀ p ∈ q.primeFactors, ℕ := fun m p _ => m.factorization p - 1
  have hpf : ∀ m ∈ S, m.primeFactors = q.primeFactors := fun m hm => by
    rw [← (Finset.mem_filter.mp hm).2, Nat.primeFactors_prod_primeFactors]
  have hfac_pos : ∀ m ∈ S, ∀ p ∈ q.primeFactors, 1 ≤ m.factorization p := fun m hm p hp =>
    Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors (hpf m hm ▸ hp))
      (by linarith [(Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1])
      (Nat.dvd_of_mem_primeFactors (hpf m hm ▸ hp))
  have hmem : ∀ m ∈ S, φ m ∈ T := fun m hm => Finset.mem_pi.mpr fun p hp => by
    have hm' := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
    have hlt : m.factorization p < m := Nat.factorization_lt p (by omega)
    have h1 := hfac_pos m hm p hp
    exact Finset.mem_range.mpr (by dsimp only [φ]; omega)
  have hinj : Set.InjOn φ ↑S := fun m₁ hm₁ m₂ hm₂ heq => by
    have hm₁' := Finset.mem_coe.mp hm₁
    have hm₂' := Finset.mem_coe.mp hm₂
    have hm₁_pos : m₁ ≠ 0 := by linarith [(Finset.mem_Icc.mp (Finset.mem_filter.mp hm₁').1).1]
    have hm₂_pos : m₂ ≠ 0 := by linarith [(Finset.mem_Icc.mp (Finset.mem_filter.mp hm₂').1).1]
    rw [Nat.prod_primeFactors_pow_factorization hm₁_pos,
      Nat.prod_primeFactors_pow_factorization hm₂_pos, hpf m₁ hm₁', hpf m₂ hm₂']
    refine Finset.prod_congr rfl fun p hp => ?_
    have h1 := hfac_pos m₁ hm₁' p hp
    have h2 := hfac_pos m₂ hm₂' p hp
    have hfeq : φ m₁ p hp = φ m₂ p hp := congrFun (congrFun heq p) hp
    dsimp only [φ] at hfeq
    rw [show m₁.factorization p = m₂.factorization p by omega]
  let G : (∀ p ∈ q.primeFactors, ℕ) → ℝ := fun g =>
    ∏ x ∈ q.primeFactors.attach, (x.val : ℝ)⁻¹ ^ (g x.val x.property + 1)
  have hterm : ∀ m ∈ S, (m : ℝ)⁻¹ = G (φ m) := fun m hm => by
    have hm_pos : m ≠ 0 := by linarith [(Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1]
    (conv_lhs =>
      rw [Nat.prod_primeFactors_pow_factorization hm_pos, hpf m hm, ← Finset.prod_attach])
    push_cast
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun x _ => by
      simp only [φ, Nat.sub_add_cancel (hfac_pos m hm x.val x.property), inv_pow]
  have hgeom : ∀ p ∈ q.primeFactors,
      ∑ k ∈ Finset.range Q, (p : ℝ)⁻¹ ^ (k + 1) ≤ ((p - 1 : ℕ) : ℝ)⁻¹ := fun p hp => by
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp_pr.one_lt
    have hle1 : (∑ k ∈ Finset.range Q, (p : ℝ)⁻¹ ^ k) * (1 - (p : ℝ)⁻¹) ≤ 1 := by
      rw [geom_sum_mul_neg]
      linarith [show (0 : ℝ) ≤ (p : ℝ)⁻¹ ^ Q by positivity]
    rw [show ∑ k ∈ Finset.range Q, (p : ℝ)⁻¹ ^ (k + 1) =
        (p : ℝ)⁻¹ * ∑ k ∈ Finset.range Q, (p : ℝ)⁻¹ ^ k from by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => pow_succ' _ _]
    rw [Nat.cast_pred hp_pr.pos, ← one_div ((p : ℝ) - 1), le_div_iff₀ (sub_pos.mpr hp1),
      mul_right_comm, mul_sub, inv_mul_cancel₀ (by linarith), mul_one]
    exact (mul_comm _ _).trans_le hle1
  calc ∑ m ∈ S, (m : ℝ)⁻¹
      = ∑ g ∈ Finset.image φ S, G g := by
        rw [Finset.sum_congr rfl hterm, Finset.sum_image fun _ ha _ hb => hinj ha hb]
    _ ≤ ∑ g ∈ T, G g := Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmem)
        (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
    _ = ∏ p ∈ q.primeFactors, ∑ k ∈ Finset.range Q, (p : ℝ)⁻¹ ^ (k + 1) := by
        simpa only [T, G] using (Finset.prod_sum q.primeFactors (fun _ => Finset.range Q)
          (fun p k => (p : ℝ)⁻¹ ^ (k + 1))).symm
    _ ≤ ∏ p ∈ q.primeFactors, ((p - 1 : ℕ) : ℝ)⁻¹ :=
        Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) hgeom
    _ = (q.totient : ℝ)⁻¹ := by
        rw [Finset.prod_inv_distrib, ← Nat.cast_prod, totient_eq_prod_sub_one_of_squarefree hsq]

/-- Foundational step toward `#17923` (after [Montgomery1968]; primary-source check and
`CslibFrontierResults/` registration tracked in `#17923`): comparison between the harmonic sum
`∑ m ∈ Icc 1 Q, 1 / m` and the squarefree inverse-totient sum
`∑ q ∈ (Icc 1 Q).filter Squarefree, 1 / q.totient`. -/
theorem harmonic_le_sum_squarefree_inv_totient (Q : ℕ) :
    ∑ m ∈ Finset.Icc 1 Q, (m : ℝ)⁻¹ ≤
      ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree, (q.totient : ℝ)⁻¹ := by
  have hmaps : ∀ m ∈ Finset.Icc 1 Q,
      ∏ p ∈ m.primeFactors, p ∈ (Finset.Icc 1 Q).filter Squarefree := by
    intro m hm
    have hm' := Finset.mem_Icc.mp hm
    have hpos : 1 ≤ ∏ p ∈ m.primeFactors, p :=
      Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
    have hle : ∏ p ∈ m.primeFactors, p ≤ Q :=
      (Nat.le_of_dvd hm'.1 (Nat.prod_primeFactors_dvd m)).trans hm'.2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hpos, hle⟩, Nat.squarefree_prod_primeFactors m⟩
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.Icc 1 Q)
    (t := (Finset.Icc 1 Q).filter Squarefree) (g := fun m => ∏ p ∈ m.primeFactors, p)
    hmaps (f := fun m : ℕ => (m : ℝ)⁻¹)
  rw [← hfib]
  refine Finset.sum_le_sum fun q hq => ?_
  exact sum_inv_radical_eq_le_inv_totient Q q (Finset.mem_filter.mp hq).2

/-- Foundational step toward `#17923` (after [Montgomery1968]; primary-source check and
`CslibFrontierResults/` registration tracked in `#17923`): large-sieve upper bound
`(N + Q ^ 2) / Real.log (Q + 1)` for the number of primes `p > Q` in `Ioc M (M + N)`
(`1 ≤ Q`). -/
theorem card_primes_Ioc_le_largeSieve (Q : ℕ) (hQ : 1 ≤ Q) (M : ℤ) (N : ℕ) :
    (((Finset.Ioc M (M + N)).filter (fun n => n.natAbs.Prime ∧ (Q : ℤ) < n)).card : ℝ) ≤
      ((N : ℝ) + (Q : ℝ) ^ 2) / Real.log ((Q : ℝ) + 1) := by
  let S := (Finset.Ioc M (M + N)).filter (fun n => n.natAbs.Prime ∧ (Q : ℤ) < n)
  let Ω : (p : ℕ) → Finset (ZMod p) := fun _ => {0}
  have hΩ : ∀ p, p.Prime → p ≤ Q → (Ω p).card < p := fun p hp _ => by
    simp only [Ω, Finset.card_singleton]
    exact hp.one_lt
  have havoid : ∀ p, p.Prime → p ≤ Q → ∀ n ∈ S, (n : ZMod p) ∉ Ω p := by
    intro p hp hpQ n hn
    simp only [Ω, Finset.mem_singleton]
    have hn' := Finset.mem_filter.mp hn
    have hnpos : (0 : ℤ) < n := by omega
    have hprime_n : n.natAbs.Prime := hn'.2.1
    intro h0
    have hdvd_z : (p : ℤ) ∣ n := (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mp h0
    have hdvd : p ∣ n.natAbs := Int.natCast_dvd.mp hdvd_z
    have hpeq : p = n.natAbs := (Nat.prime_dvd_prime_iff_eq hp hprime_n).mp hdvd
    omega
  have hls := arithmetic_largeSieve Q Ω hΩ M N S (Finset.filter_subset _ _) havoid
  have hsum_eq : ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree,
        ∏ p ∈ q.primeFactors, ((Ω p).card : ℝ) / ((p : ℝ) - (Ω p).card) =
      ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree, (q.totient : ℝ)⁻¹ := by
    refine Finset.sum_congr rfl fun q hq => ?_
    have hsq := (Finset.mem_filter.mp hq).2
    rw [totient_eq_prod_sub_one_of_squarefree hsq, Nat.cast_prod, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    simp only [Ω, Finset.card_singleton, Nat.cast_one, one_div]
    rw [Nat.cast_pred hp_pr.pos]
  rw [hsum_eq] at hls
  have hlog_pos : 0 < Real.log ((Q : ℝ) + 1) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Q + 1))
  have hlog_harm : Real.log ((Q : ℝ) + 1) ≤ ∑ m ∈ Finset.Icc 1 Q, (m : ℝ)⁻¹ := by
    simpa only [Nat.cast_add, Nat.cast_one] using (log_add_one_le_harmonic Q).trans_eq
      (by simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast])
  have hcmp : Real.log ((Q : ℝ) + 1) ≤
      ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree, (q.totient : ℝ)⁻¹ :=
    hlog_harm.trans (harmonic_le_sum_squarefree_inv_totient Q)
  rw [le_div_iff₀ hlog_pos]
  calc (S.card : ℝ) * Real.log ((Q : ℝ) + 1)
      ≤ (S.card : ℝ) * ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree, (q.totient : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left hcmp (Nat.cast_nonneg _)
    _ ≤ (N : ℝ) + (Q : ℝ) ^ 2 := hls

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
  have h1Q : 1 ≤ Q := by
    have hp0_gt := (hP p₀ hp₀).2.1
    have hp0_le := (hP p₀ hp₀).2.2
    omega
  let Ω : (p : ℕ) → Finset (ZMod p) := fun p =>
    if hpP : p ∈ P then
      have : NeZero p := ⟨(hP p hpP).1.ne_zero⟩
      (Finset.univ : Finset (ZMod p)).filter (fun x => ¬IsSquare x)
    else ∅
  have hΩ_card : ∀ p ∈ P, (Ω p).card * 2 = p - 1 := fun p hp => by
    have hp_meta := hP p hp
    have : Fact p.Prime := ⟨hp_meta.1⟩
    have hp3 : 2 < p := hp_meta.2.1
    dsimp only [Ω]
    rw [dite_eq_left hp]
    have hbij : ((Finset.univ : Finset (ZMod p)).filter fun x => ¬IsSquare x).card =
        ((Finset.univ : Finset (ZMod p)ˣ).filter fun u => ¬IsSquare u).card := by
      refine Finset.card_bij (fun x hx => Units.mk0 x (fun h0 => by
        rw [h0] at hx; exact (Finset.mem_filter.mp hx).2 ⟨0, by ring⟩)) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rwa [← Units.isSquare_coe_iff, Units.val_mk0]
      · intro x₁ _ x₂ _ h
        simpa using congrArg Units.val h
      · intro u hu
        refine ⟨(u : ZMod p), ?_, Units.mk0_val u _⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        rwa [Units.isSquare_coe_iff]
    rw [hbij, ZMod.card_nonsquares_units p hp3, mul_comm, ZMod.two_mul_card_squares_units p hp3,
      ZMod.card_units_eq_totient, Nat.totient_prime hp_meta.1]
  have hΩ : ∀ p, p.Prime → p ≤ Q → (Ω p).card < p := fun p hp _ => by
    by_cases hpP : p ∈ P
    · have hc := hΩ_card p hpP
      have hpos := hp.pos
      omega
    · dsimp only [Ω]
      rw [dite_eq_right hpP]
      exact hp.pos
  have havoid : ∀ p, p.Prime → p ≤ Q → ∀ n ∈ S, (n : ZMod p) ∉ Ω p := fun p _ _ n hn => by
    by_cases hpP : p ∈ P
    · simp only [Ω, dite_eq_left hpP, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
      exact hqr p hpP n hn
    · simp [Ω, hpP]
  have h1notP : 1 ∉ P := fun h => by
    have hgt := (hP 1 h).2.1
    omega
  have hterm_ge : ∀ p ∈ P, (1 / 2 : ℝ) ≤
      ∏ r ∈ p.primeFactors, ((Ω r).card : ℝ) / ((r : ℝ) - (Ω r).card) := fun p hp => by
    have hp_meta := hP p hp
    rw [hp_meta.1.primeFactors, Finset.prod_singleton]
    have hc : (Ω p).card * 2 = p - 1 := hΩ_card p hp
    have hp3 : 2 < p := hp_meta.2.1
    have hlt : (Ω p).card < p := by omega
    have hsub : p - (Ω p).card ≤ (Ω p).card * 2 := by omega
    rw [div_le_div_iff₀ (by norm_num) (sub_pos.mpr (by exact_mod_cast hlt)), one_mul,
      ← Nat.cast_sub hlt.le]
    exact_mod_cast hsub
  have hsum_ge : 1 + (P.card : ℝ) / 2 ≤ ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree,
      ∏ p ∈ q.primeFactors, ((Ω p).card : ℝ) / ((p : ℝ) - (Ω p).card) := by
    calc 1 + (P.card : ℝ) / 2 = 1 + ∑ p ∈ P, (1 / 2 : ℝ) := by simp [div_eq_mul_inv]
      _ ≤ 1 + ∑ p ∈ P, ∏ r ∈ p.primeFactors, ((Ω r).card : ℝ) / ((r : ℝ) - (Ω r).card) := by
          gcongr with p hp
          exact hterm_ge p hp
      _ = ∑ q ∈ insert 1 P, ∏ r ∈ q.primeFactors, ((Ω r).card : ℝ) / ((r : ℝ) - (Ω r).card) := by
          rw [Finset.sum_insert h1notP]
          simp
      _ ≤ ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree,
            ∏ p ∈ q.primeFactors, ((Ω p).card : ℝ) / ((p : ℝ) - (Ω p).card) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => ?_)
            (fun q hq _ => prod_avoid_ratio_nonneg Ω hΩ hq)
          rcases Finset.mem_insert.mp hq with rfl | hqP
          · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, h1Q⟩, squarefree_one⟩
          · exact Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨(hP q hqP).1.one_le, (hP q hqP).2.2⟩, (hP q hqP).1.squarefree⟩
  exact (mul_le_mul_of_nonneg_left hsum_ge (Nat.cast_nonneg _)).trans
    (arithmetic_largeSieve Q Ω hΩ M N S hS havoid)

end Cslib.NumberTheory.LargeSieve
