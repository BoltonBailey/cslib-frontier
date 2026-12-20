/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.NumberTheory.PrimePowerBooleanAxKatz.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Nat.Prime.Defs

import CslibFrontier.Foundations.Data.Fin.CardFilter
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Foundations.NumberTheory.PrimePowerBooleanAxKatz.CyclotomicQuotient
import CslibFrontier.Foundations.NumberTheory.PrimePowerBooleanAxKatz.LucasCarry
import CslibFrontier.Foundations.NumberTheory.PrimePowerBooleanAxKatz.SignedAxKatz
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fleck–Weisman Unit-Exactness and Block-`OR` Optimality

This module establishes the matching upper bounds (non-divisibility by the next prime power) for
both the Fleck–Weisman congruence and the signed Boolean Ax–Katz theorem, strictly without `Real`
or analytic imports:

* An explicit integer-valued trace functional `cycTrace p e : CycPow p (p ^ (e - 1)) →+ ℤ` on the
  prime-power cyclotomic quotient `ℤ[T] / (Φ_{p^e}(T))`, with closed-form evaluation on powers
  `ζ ^ s`.
* Unit-exactness of Fleck–Weisman's congruence (`exists_fleckSum_not_prime_pow_succ_dvd`) for
  every prime `p`, every `e ≥ 1`, and every `m : ℕ`.
* Disjoint block-`OR` lifting (`sum_sign_block_or_fiber`) certifying exact `p`-adic valuation
  attainment in `prime_pow_dvd_signedBoolZeroSum` for every `(p, e ≥ 1, d ≥ 1, n)`
  (`exists_signedBoolZeroSum_exact_valuation`).

## Main results

* `Cslib.NumberTheory.BooleanAxKatz.exists_fleckSum_not_prime_pow_succ_dvd`: for every `(p, e ≥ 1,
  m)`, some residue `c < p ^ e` attains the exact Fleck–Weisman `p`-adic valuation.
* `Cslib.NumberTheory.BooleanAxKatz.exists_signedBoolZeroSum_exact_valuation`: for every
  `(p, e ≥ 1, d ≥ 1, n)`, a disjoint block-`OR` polynomial of total degree `≤ d` attains exact
  `p`-adic valuation in `signedBoolZeroSum`.

## Implementation notes

The cyclotomic trace `cycTrace p e` is defined directly on normal-form polynomial remainders
`cycToPoly` without passing through field extensions or embeddings into `ℂ`. Exact valuation
attainment for `exists_fleckSum_not_prime_pow_succ_dvd` compares `cycTrace p e (α * (1 - ζ) ^ m)`
computed directly via ramification against its expansion in terms of `fleckSum (p ^ e) m c` and
lower-level `fleckSum (p ^ (e - 1)) m r`.

## References

* A. Fleck, *Sitzungsber. Berliner Math. Ges.* **13** (1913), 2–6.
* C. S. Weisman, *Some congruences for binomial coefficients*, *Michigan Math. J.* **24**(2) (1977),
  141–151.
* Z.-W. Sun and D. Wan, *On Fleck quotients*, *Acta Arith.* **127**(4) (2007), 337–363
  (DOI `10.4064/aa127-4-3`).
-/

assert_not_exists Real

public section

namespace Cslib.NumberTheory.BooleanAxKatz

open Finset MvPolynomial

/-! ### Cyclotomic trace on `ℤ[T] / (Φ_{p^e}(T))` and Fleck–Weisman exactness -/

private noncomputable def cycTrace (p e : ℕ) [hp : Fact p.Prime] :
    CycPow p (p ^ (e - 1)) →+ ℤ where
  toFun x :=
    let f := cycToPoly p (p ^ (e - 1)) hp.out.two_le (pow_pos hp.out.pos _) x
    (((p - 1) * p ^ (e - 1) : ℕ) : ℤ) * f.coeff 0 -
      ((p ^ (e - 1) : ℕ) : ℤ) * ∑ j ∈ Ico 1 (p - 1), f.coeff (j * p ^ (e - 1))
  map_zero' := by simp
  map_add' x y := by
    simp only [map_add, Polynomial.coeff_add, sum_add_distrib]
    ring

private theorem cycZeta_pow_mod_prime_pow {p e : ℕ} (he : 1 ≤ e) (s : ℕ) :
    cycZeta p (p ^ (e - 1)) ^ s = cycZeta p (p ^ (e - 1)) ^ (s % p ^ e) := by
  have h1 : cycZeta p (p ^ (e - 1)) ^ p ^ e = 1 :=
    mul_pow_sub_one (by omega : e ≠ 0) p ▸ cycZeta_pow_mul_eq_one p (p ^ (e - 1))
  conv_lhs => rw [← Nat.div_add_mod s (p ^ e)]
  rw [pow_add, pow_mul, h1, one_pow, one_mul]

private theorem fleckSum_one_eq_zero {m : ℕ} (hm : 1 ≤ m) (c : ℕ) :
    fleckSum 1 m c = 0 := by
  have hbin : ((1 : ℤ) + (-1)) ^ m = fleckSum 1 m c := by
    rw [add_comm, add_pow, fleckSum]
    simp only [Nat.mod_one, filter_true]
    exact sum_congr rfl fun w _ => by rw [one_pow, mul_one, neg_one_pow_eq_ite]
  rw [← hbin, add_neg_cancel, zero_pow (by omega)]

section CyclotomicTrace

variable {p e : ℕ} [hp : Fact p.Prime]

private theorem cycTrace_zsmul (c : ℤ) (x : CycPow p (p ^ (e - 1))) :
    cycTrace p e ((c : CycPow p (p ^ (e - 1))) * x) = c * cycTrace p e x := by
  have h := map_zsmul (cycTrace p e) c x
  simpa only [zsmul_eq_mul, Int.cast_id] using h

private theorem cycToPoly_cycZeta_pow_of_lt {m : ℕ} (hm : m < (p - 1) * p ^ (e - 1)) :
    cycToPoly p (p ^ (e - 1)) hp.out.two_le (pow_pos hp.out.pos _)
      (cycZeta p (p ^ (e - 1)) ^ m) = Polynomial.X ^ m := by
  have hmon := monic_cycPowPoly p (p ^ (e - 1)) hp.out.two_le (pow_pos hp.out.pos _)
  change cycToPoly _ _ _ _ (Ideal.Quotient.mk _ (Polynomial.X ^ m)) = _
  rw [cycToPoly_mk, Polynomial.modByMonic_eq_self_iff hmon, Polynomial.degree_X_pow,
    Polynomial.degree_eq_natDegree hmon.ne_zero,
    natDegree_cycPowPoly _ _ hp.out.two_le (pow_pos hp.out.pos _)]
  exact WithBot.coe_lt_coe.mpr hm

private theorem cycTrace_cycZeta_pow (he : 1 ≤ e) (s : ℕ) :
    cycTrace p e (cycZeta p (p ^ (e - 1)) ^ s) =
      (if p ^ e ∣ s then (p ^ e : ℤ) else 0) -
        (if p ^ (e - 1) ∣ s then (p ^ (e - 1) : ℤ) else 0) := by
  let q := p ^ (e - 1)
  let φ := (p - 1) * q
  have hqpos : 1 ≤ q := pow_pos hp.out.pos _
  have hpe : p * q = p ^ e := mul_pow_sub_one (by omega) p
  have hφZ : (φ : ℤ) = (p ^ e : ℤ) - (q : ℤ) := by
    have hpeZ : (p ^ e : ℤ) = (p : ℤ) * (q : ℤ) := by exact_mod_cast hpe.symm
    simp only [φ, Nat.cast_mul, Nat.cast_sub hp.out.one_le, Nat.cast_one]
    linarith
  have hsmall : ∀ m < φ, cycTrace p e (cycZeta p q ^ m) =
      (if m = 0 then (p ^ e : ℤ) else 0) - (if q ∣ m then (q : ℤ) else 0) := by
    intro m hm
    dsimp only [cycTrace, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [cycToPoly_cycZeta_pow_of_lt hm]
    simp only [Polynomial.coeff_X_pow]
    have hsum : ∑ j ∈ Ico 1 (p - 1), (if j * q = m then (1 : ℤ) else 0) =
        if m ≠ 0 ∧ q ∣ m then 1 else 0 := by
      by_cases hqm : m ≠ 0 ∧ q ∣ m
      · obtain ⟨j₀, hj₀⟩ := hqm.2
        have hj₀_mem : j₀ ∈ Ico 1 (p - 1) := mem_Ico.mpr
          ⟨Nat.pos_of_ne_zero fun h0 => hqm.1 (by rw [hj₀, h0, mul_zero]),
            Nat.lt_of_mul_lt_mul_right (by rwa [mul_comm, ← hj₀])⟩
        have heq (j : ℕ) : j * q = m ↔ j = j₀ :=
          ⟨fun h => Nat.eq_of_mul_eq_mul_right hqpos (by rw [h, hj₀, mul_comm]),
            fun h => by rw [h, hj₀, mul_comm]⟩
        simp [hqm, heq, hj₀_mem]
      · rw [ite_eq_right hqm]
        exact sum_eq_zero fun j hj => ite_eq_right fun (h : j * q = m) =>
          hqm ⟨h ▸ (Nat.mul_pos (mem_Ico.mp hj).1 hqpos).ne', ⟨j, by rw [← h, mul_comm]⟩⟩
    change (φ : ℤ) * (if 0 = m then 1 else 0) -
        (q : ℤ) * ∑ j ∈ Ico 1 (p - 1), (if j * q = m then (1 : ℤ) else 0) = _
    rw [hsum]
    by_cases hm0 : m = 0
    · simp [hm0, hφZ]
    · by_cases hqm : q ∣ m <;> simp [hm0, Ne.symm hm0, hqm]
  let r := s % p ^ e
  have hr_lt : r < p ^ e := Nat.mod_lt s (pow_pos hp.out.pos e)
  have hdvd_pe : p ^ e ∣ s ↔ r = 0 := Nat.dvd_iff_mod_eq_zero
  have hdvd_q : q ∣ s ↔ q ∣ r := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
      Nat.mod_mod_of_dvd s ⟨p, by rw [mul_comm, hpe]⟩]
  rw [cycZeta_pow_mod_prime_pow he s, if_congr hdvd_pe rfl rfl, if_congr hdvd_q rfl rfl]
  change cycTrace p e (cycZeta p q ^ r) =
    (if r = 0 then (p ^ e : ℤ) else 0) - (if q ∣ r then (q : ℤ) else 0)
  by_cases hr_small : r < φ
  · exact hsmall r hr_small
  · push Not at hr_small
    have hφ_add : φ + q = p ^ e := by
      rw [← hpe, ← add_one_mul, Nat.sub_add_cancel hp.out.one_le]
    let t := r - φ
    have ht_lt : t < q := by omega
    have hred : cycZeta p q ^ r = -∑ j ∈ range (p - 1), cycZeta p q ^ (j * q + t) := by
      have h0 : ∑ j ∈ range (p - 1), cycZeta p q ^ (j * q) + cycZeta p q ^ φ = 0 := by
        rw [← sum_range_succ, Nat.sub_add_cancel hp.out.one_le]
        exact cycZeta_sum_eq_zero p q
      calc cycZeta p q ^ r
          = -(∑ j ∈ range (p - 1), cycZeta p q ^ (j * q)) * cycZeta p q ^ t := by
              rw [← Nat.add_sub_of_le hr_small, pow_add, eq_neg_of_add_eq_zero_right h0]
        _ = -((∑ j ∈ range (p - 1), cycZeta p q ^ (j * q)) * cycZeta p q ^ t) := by ring
        _ = -∑ j ∈ range (p - 1), cycZeta p q ^ (j * q + t) := by
            rw [sum_mul]
            congr 1
            exact sum_congr rfl fun j _ => (pow_add _ _ _).symm
    rw [hred, map_neg, map_sum,
      sum_congr rfl fun j hj => hsmall (j * q + t) (by
        have := Nat.mul_le_mul_right q (mem_range.mp hj)
        rw [Nat.succ_mul] at this
        omega)]
    have hr0 : r ≠ 0 :=
      (lt_of_lt_of_le (Nat.mul_pos (Nat.sub_pos_of_lt hp.out.one_lt) hqpos) hr_small).ne'
    rw [ite_eq_right hr0, zero_sub, sum_sub_distrib]
    by_cases ht0 : t = 0
    · rw [ht0, ite_eq_left ⟨p - 1, (show r = φ by omega).trans (mul_comm _ _)⟩,
        show ∑ j ∈ range (p - 1), (if j * q + 0 = 0 then (p ^ e : ℤ) else 0) = p ^ e by
          simp [Nat.pos_iff_ne_zero.mp hqpos, Nat.sub_pos_of_lt hp.out.one_lt],
        show ∑ j ∈ range (p - 1), (if q ∣ j * q + 0 then (q : ℤ) else 0) = φ by
          simp [φ, dvd_mul_left], hφZ]
      ring
    · have hndvd : ∀ j, ¬ q ∣ j * q + t := fun j h =>
        absurd (Nat.le_of_dvd (by omega) ((Nat.dvd_add_right (dvd_mul_left q j)).mp h))
          (not_le.mpr ht_lt)
      have hqr : ¬ q ∣ r := (Nat.add_sub_of_le hr_small) ▸ hndvd (p - 1)
      rw [ite_eq_right hqr, neg_zero, sum_eq_zero fun j _ => ite_eq_right (by omega),
        sum_eq_zero fun j _ => ite_eq_right (hndvd j), sub_self, neg_zero]

private theorem one_sub_cycZeta_pow_eq_sum_fleckSum (he : 1 ≤ e) (m : ℕ) :
    (1 - cycZeta p (p ^ (e - 1))) ^ m =
      ∑ c ∈ range (p ^ e), (fleckSum (p ^ e) m c : CycPow p (p ^ (e - 1))) *
        cycZeta p (p ^ (e - 1)) ^ c := by
  let q := p ^ (e - 1)
  let ζ := cycZeta p q
  have hbin : (1 - ζ) ^ m =
      ∑ w ∈ range (m + 1),
        (((if w % 2 = 0 then (1 : ℤ) else -1) * (m.choose w : ℤ) : ℤ) : CycPow p q) * ζ ^ w := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine sum_congr rfl fun w _ => ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul ζ, mul_pow, neg_one_pow_eq_ite,
      Int.cast_mul, Int.cast_natCast]
    split_ifs <;> simp <;> ring
  rw [hbin, ← sum_fiberwise_of_maps_to (t := range (p ^ e)) (g := (· % p ^ e))
    (fun w _ => mem_range.mpr (Nat.mod_lt w (pow_pos hp.out.pos e)))]
  refine sum_congr rfl fun c hc => ?_
  simp only [fleckSum, Nat.mod_eq_of_lt (mem_range.mp hc), Int.cast_sum, sum_mul]
  exact sum_congr rfl fun w hw => by rw [cycZeta_pow_mod_prime_pow he w, (mem_filter.mp hw).2]

private theorem cycTrace_witness_eval (he : 1 ≤ e) :
    cycTrace p e (cycZeta p (p ^ (e - 1)) ^ (p ^ e - p ^ (e - 1)) *
      (1 - cycZeta p (p ^ (e - 1))) ^ (p ^ (e - 1) - 1)) = -(p ^ (e - 1) : ℤ) := by
  let q := p ^ (e - 1)
  let ζ := cycZeta p q
  have hqpos : 1 ≤ q := pow_pos hp.out.pos _
  have hpe_sub_q : p ^ e - q = (p - 1) * q := by
    rw [← mul_pow_sub_one (by omega) p, Nat.sub_mul, one_mul]
  have hphi_pos : 1 ≤ (p - 1) * q := Nat.mul_pos (Nat.sub_pos_of_lt hp.out.one_lt) hqpos
  have hbin : ζ ^ (p ^ e - q) * (1 - ζ) ^ (q - 1) =
      ∑ j ∈ range q,
        (((-1 : ℤ) ^ j * ((q - 1).choose j : ℤ) : ℤ) : CycPow p q) * ζ ^ (p ^ e - q + j) := by
    rw [sub_eq_add_neg, add_comm, add_pow, mul_sum, Nat.sub_add_cancel hqpos]
    refine sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul ζ, mul_pow, Int.cast_mul, Int.cast_pow,
      Int.cast_neg, Int.cast_one, Int.cast_natCast, pow_add]
    ring
  rw [hbin, map_sum]
  have hterm : ∀ j ∈ range q,
      cycTrace p e
        ((((-1 : ℤ) ^ j * ((q - 1).choose j : ℤ) : ℤ) : CycPow p q) * ζ ^ (p ^ e - q + j)) =
        if j = 0 then -(q : ℤ) else 0 := fun j hj => by
    have hjlt : j < q := mem_range.mp hj
    rw [cycTrace_zsmul, cycTrace_cycZeta_pow he]
    have hnot_pe : ¬ p ^ e ∣ p ^ e - q + j := fun h => by
      have := Nat.le_of_dvd (by omega) h
      omega
    have hqd : q ∣ p ^ e - q + j ↔ j = 0 := by
      rw [Nat.dvd_add_right (hpe_sub_q ▸ dvd_mul_left q (p - 1))]
      exact ⟨fun h => Nat.eq_zero_of_dvd_of_lt h hjlt, fun h => h ▸ dvd_zero q⟩
    change _ * ((if p ^ e ∣ p ^ e - q + j then (p ^ e : ℤ) else 0) -
        (if q ∣ p ^ e - q + j then (q : ℤ) else 0)) = _
    rw [ite_eq_right hnot_pe, if_congr hqd rfl rfl]
    split_ifs with h0
    · simp [h0]
    · simp
  rw [sum_congr rfl hterm, sum_ite_eq' (range q) 0, ite_eq_left (mem_range.mpr hqpos)]
  simp [q]

private theorem sum_fleckSum_of_dvd_add (he : 1 ≤ e) (m a : ℕ) :
    ∑ c ∈ (range (p ^ e)).filter (fun c => p ^ (e - 1) ∣ a + c), fleckSum (p ^ e) m c =
      fleckSum (p ^ (e - 1)) m ((p ^ (e - 1) - a % p ^ (e - 1)) % p ^ (e - 1)) := by
  let q := p ^ (e - 1)
  let ra := (q - a % q) % q
  have hqpos : 1 ≤ q := pow_pos hp.out.pos _
  have hpe_pos : 0 < p ^ e := pow_pos hp.out.pos e
  have hqd : q ∣ p ^ e := ⟨p, by rw [mul_comm, mul_pow_sub_one (by omega) p]⟩
  have hcond (c : ℕ) : q ∣ a + c ↔ c % q = ra % q := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_mod]
    have ha := Nat.mod_lt a hqpos
    have hc := Nat.mod_lt c hqpos
    rcases eq_or_ne (a % q) 0 with ha0 | ha0
    · simp [ha0, Nat.mod_eq_of_lt hc]
    · rw [Nat.mod_eq_of_lt (by omega : q - a % q < q)]
      refine ⟨fun h => ?_, fun h => by rw [h, Nat.add_sub_of_le (by omega), Nat.mod_self]⟩
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h
      rcases k with _ | _ | k
      · omega
      · simp only [zero_add, mul_one] at hk
        omega
      · have : q * (k + 1 + 1) = q * k + 2 * q := by ring
        omega
  simp only [fleckSum]
  rw [← sum_fiberwise_of_maps_to (s := (range (m + 1)).filter (fun w => w % q = ra % q))
    (t := (range (p ^ e)).filter (fun c => q ∣ a + c)) (g := (· % p ^ e))
    (fun w hw => mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt w hpe_pos),
      (hcond _).mpr ((Nat.mod_mod_of_dvd w hqd).trans (mem_filter.mp hw).2)⟩)]
  refine sum_congr rfl fun c hc => ?_
  congr 1
  ext w
  simp only [mem_filter, Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hc).1)]
  exact ⟨fun ⟨hw, hwm⟩ => ⟨⟨hw, by rw [← Nat.mod_mod_of_dvd w hqd, hwm,
      (hcond c).mp (mem_filter.mp hc).2]⟩, hwm⟩,
    fun ⟨⟨hw, _⟩, hwm⟩ => ⟨hw, hwm⟩⟩

/-- **Unit-exactness of Fleck–Weisman's congruence:** for every prime `p`, every `e ≥ 1`, and every
`m : ℕ`, there exists a residue `c < p ^ e` for which `fleckSum (p ^ e) m c` is not divisible by
`(p : ℤ) ^ ((m - (p ^ e - 1) + (p - 1) * p ^ (e - 1) - 1) / ((p - 1) * p ^ (e - 1)) + 1)`. -/
theorem exists_fleckSum_not_prime_pow_succ_dvd (he : 1 ≤ e) (m : ℕ) :
    ∃ c < p ^ e,
      ¬ (p : ℤ) ^ ((m - (p ^ e - 1) + (p - 1) * p ^ (e - 1) - 1) /
          ((p - 1) * p ^ (e - 1)) + 1) ∣ fleckSum (p ^ e) m c := by
  let q := p ^ (e - 1)
  let φ := (p - 1) * q
  let μ := (m - (p ^ e - 1) + φ - 1) / φ
  change ∃ c < p ^ e, ¬ (p : ℤ) ^ (μ + 1) ∣ fleckSum (p ^ e) m c
  have hp2 : 2 ≤ p := hp.out.two_le
  have hpe_pos : 0 < p ^ e := pow_pos hp.out.pos e
  have hqpos : 1 ≤ q := pow_pos hp.out.pos (e - 1)
  have hφ_pos : 1 ≤ φ := Nat.mul_pos (Nat.sub_pos_of_lt hp.out.one_lt) hqpos
  by_cases hsmall : m < p ^ e
  · refine ⟨0, hpe_pos, ?_⟩
    have hμ0 : μ = 0 := by
      simp only [μ, Nat.sub_eq_zero_of_le (by omega : m ≤ p ^ e - 1), zero_add]
      exact Nat.div_eq_of_lt (by omega)
    have hfilt : (range (m + 1)).filter (fun w => w % p ^ e = 0) = {0} := by
      ext w
      simp only [mem_filter, mem_range, mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ => (Nat.mod_eq_of_lt (by omega)).symm.trans h2,
        fun h => h.symm ▸ ⟨Nat.zero_lt_succ m, Nat.zero_mod _⟩⟩
    rw [hμ0, zero_add, pow_one, fleckSum, Nat.zero_mod, hfilt, sum_singleton]
    intro hdvd
    have := Int.le_of_dvd zero_lt_one (by simpa using hdvd)
    omega
  · push Not at hsmall
    by_contra hall
    push Not at hall
    let ζ := cycZeta p q
    have hφ_add : φ + q = p ^ e := by
      rw [← mul_pow_sub_one (by omega) p, ← add_one_mul, Nat.sub_add_cancel hp.out.one_le]
    have hμ_eq : μ = (m - q) / φ := congr_arg (· / φ) (by omega)
    have hμ_pos : 1 ≤ μ := hμ_eq ▸ (Nat.le_div_iff_mul_le hφ_pos).mpr (by omega)
    have hmq_lt : m - q < (μ + 1) * φ := by
      nlinarith [hμ_eq ▸ Nat.div_add_mod (m - q) φ, Nat.mod_lt (m - q) hφ_pos]
    have hm_le : m ≤ (μ + 1) * φ + (q - 1) := by omega
    obtain ⟨u, _, hpu⟩ := prime_eq_one_sub_cycZeta_pow_mul_unit (p := p) (e := e) he
    let α : CycPow p q := u ^ (μ + 1) * ζ ^ (p ^ e - q) * (1 - ζ) ^ ((μ + 1) * φ + (q - 1) - m)
    have hlhs : cycTrace p e (α * (1 - ζ) ^ m) = -(p : ℤ) ^ (μ + e) := by
      have hprod : α * (1 - ζ) ^ m =
          (((p : ℤ) ^ (μ + 1) : ℤ) : CycPow p q) * (ζ ^ (p ^ e - q) * (1 - ζ) ^ (q - 1)) := by
        rw [show α * (1 - ζ) ^ m =
            ((1 - ζ) ^ φ * u) ^ (μ + 1) * (ζ ^ (p ^ e - q) * (1 - ζ) ^ (q - 1)) by
          dsimp only [α]
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hm_le, pow_add, mul_pow, pow_mul]
          ring, ← hpu]
        simp
      rw [hprod, cycTrace_zsmul, cycTrace_witness_eval he, mul_neg, ← pow_add,
        show μ + 1 + (e - 1) = μ + e by omega]
    have hrhs_dvd : (p : ℤ) ^ (μ + e + 1) ∣ cycTrace p e (α * (1 - ζ) ^ m) := by
      let f := cycToPoly p q hp2 hqpos α
      have hα : α = ∑ a ∈ range (f.natDegree + 1), (f.coeff a : CycPow p q) * ζ ^ a := by
        have hmk : Ideal.Quotient.mk (Ideal.span ({cycPowPoly p q} : Set (Polynomial ℤ))) f = α :=
          cycToPoly_mk_self p q hp2 hqpos α
        conv_lhs => rw [← hmk, f.as_sum_range]
        rw [map_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
        rfl
      rw [hα, sum_mul, map_sum]
      refine Finset.dvd_sum fun a _ => ?_
      rw [mul_assoc, cycTrace_zsmul]
      refine dvd_mul_of_dvd_right ?_ _
      rw [one_sub_cycZeta_pow_eq_sum_fleckSum he m, mul_sum, map_sum]
      have hterm (c : ℕ) : cycTrace p e (ζ ^ a * ((fleckSum (p ^ e) m c : CycPow p q) * ζ ^ c)) =
          (if p ^ e ∣ a + c then (p ^ e : ℤ) * fleckSum (p ^ e) m c else 0) -
            (if q ∣ a + c then (q : ℤ) * fleckSum (p ^ e) m c else 0) := by
        rw [mul_left_comm, ← pow_add, cycTrace_zsmul, cycTrace_cycZeta_pow he]
        simp only [q, Nat.cast_pow]
        split_ifs <;> ring
      rw [sum_congr rfl fun c _ => hterm c, sum_sub_distrib, ← sum_filter, ← sum_filter,
        ← mul_sum, ← mul_sum]
      refine dvd_sub ?_ ?_
      · rw [show (p : ℤ) ^ (μ + e + 1) = (p ^ e : ℤ) * (p : ℤ) ^ (μ + 1) by
          rw [← pow_add, show e + (μ + 1) = μ + e + 1 by omega]]
        exact mul_dvd_mul_left _
          (Finset.dvd_sum fun c hc => hall c (mem_range.mp (mem_filter.mp hc).left))
      · rw [sum_fleckSum_of_dvd_add he m a]
        rcases eq_or_ne e 1 with rfl | he1
        · simp only [q, Nat.sub_self, pow_zero, Nat.cast_one, one_mul]
          rw [fleckSum_one_eq_zero (by omega)]
          exact dvd_zero _
        · let φ' := (p - 1) * p ^ (e - 1 - 1)
          have hφ_rel : φ = p * φ' := by
            calc φ = (p - 1) * (p * p ^ (e - 1 - 1)) := by rw [mul_pow_sub_one (by omega) p]
              _ = p * φ' := by ring
          have hμ'_ge : μ + 2 ≤ (m - (q - 1) + φ' - 1) / φ' :=
            (Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.sub_pos_of_lt hp.out.one_lt)
              (pow_pos hp.out.pos _))).mpr (by
                have : μ * (p * φ') ≤ m - q := hφ_rel ▸ hμ_eq ▸ Nat.div_mul_le_self (m - q) φ
                have : m - (q - 1) + φ' - 1 = (m - q) + φ' := by omega
                change (μ + 2) * φ' ≤ _
                nlinarith)
          rw [show (p : ℤ) ^ (μ + e + 1) = (q : ℤ) * (p : ℤ) ^ (μ + 2) by
            rw [Nat.cast_pow, ← pow_add, show e - 1 + (μ + 2) = μ + e + 1 by omega]]
          exact mul_dvd_mul_left _
            ((pow_dvd_pow (p : ℤ) hμ'_ge).trans (prime_pow_dvd_fleckSum (by omega) m _))
    rw [hlhs, dvd_neg] at hrhs_dvd
    have := Nat.le_of_dvd (pow_pos hp.out.pos (μ + e)) (by exact_mod_cast hrhs_dvd)
    exact absurd this (not_le.mpr (Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_add_one (μ + e))))

end CyclotomicTrace

/-! ### Disjoint block-`OR` lifting and exact valuation attainment -/

private theorem sum_sign_block_or_fiber {n m : ℕ}
    (B : Fin m → Finset (Fin n))
    (hdisj : ∀ t₁ t₂ : Fin m, t₁ ≠ t₂ → Disjoint (B t₁) (B t₂))
    (hcov : ∀ v : Fin n, ∃ t : Fin m, v ∈ B t)
    (hne : ∀ t : Fin m, (B t).Nonempty)
    (y : Fin m → Bool) :
    ∑ x ∈ univ.filter (fun x : Fin n → Bool =>
      ∀ t : Fin m, decide (∃ v ∈ B t, x v = true) = y t),
      (if boolCubeWeight x % 2 = 0 then (1 : ℤ) else -1) =
    if boolCubeWeight y % 2 = 0 then (1 : ℤ) else -1 := by
  let F : (t : Fin m) → ({v : Fin n // v ∈ B t} → Bool) → ℤ := fun t g =>
    if decide (∃ v, g v = true) = y t then
      (-1 : ℤ) ^ (univ.filter fun v => g v = true).card else 0
  have hwt (x : Fin n → Bool) :
      boolCubeWeight x = ∑ t : Fin m, ((B t).filter fun v => x v = true).card := by
    simp only [boolCubeWeight]
    have huniv : (univ : Finset (Fin n)) = univ.biUnion B := by
      ext v
      simpa using hcov v
    conv_lhs => rw [huniv, filter_biUnion]
    exact card_biUnion fun t₁ _ t₂ _ h =>
      Disjoint.mono (filter_subset _ _) (filter_subset _ _) (hdisj t₁ t₂ h)
  have hcard (x : Fin n → Bool) (t : Fin m) :
      ((B t).filter fun v => x v = true).card =
        (univ.filter fun v : {v : Fin n // v ∈ B t} => x v.val = true).card := by
    rw [card_filter, card_filter, ← sum_attach (B t)]
    rfl
  have hpt (x : Fin n → Bool) (t : Fin m) :
      decide (∃ v ∈ B t, x v = true) =
        decide (∃ v : {v : Fin n // v ∈ B t}, partitionBoolEquiv B hdisj hcov x t v = true) :=
    decide_eq_decide.mpr ⟨fun ⟨v, hv, h⟩ => ⟨⟨v, hv⟩, h⟩, fun ⟨⟨v, hv⟩, h⟩ => ⟨v, hv, h⟩⟩
  have hterm (x : Fin n → Bool) :
      (if ∀ t : Fin m, decide (∃ v ∈ B t, x v = true) = y t then
        (if boolCubeWeight x % 2 = 0 then (1 : ℤ) else -1) else 0) =
      ∏ t : Fin m, F t (partitionBoolEquiv B hdisj hcov x t) := by
    simp only [F, ← hpt]
    by_cases h : ∀ t : Fin m, decide (∃ v ∈ B t, x v = true) = y t
    · rw [ite_eq_left h, ← neg_one_pow_eq_ite, hwt x, ← prod_pow_eq_pow_sum]
      refine prod_congr rfl fun t _ => ?_
      rw [ite_eq_left (h t), hcard]
      congr 1
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨t₀, ht₀⟩ := h
      exact (prod_eq_zero (mem_univ t₀) (ite_eq_right ht₀)).symm
  rw [sum_filter, sum_congr rfl fun x _ => hterm x,
    Fintype.sum_equiv (partitionBoolEquiv B hdisj hcov) _ (fun f => ∏ t, F t (f t)) (fun _ => rfl)]
  have hps := Finset.prod_univ_sum
    (fun t : Fin m => (univ : Finset ({v : Fin n // v ∈ B t} → Bool))) F
  rw [Fintype.piFinset_univ] at hps
  rw [← hps]
  have hfac (t : Fin m) :
      ∑ g : {v : Fin n // v ∈ B t} → Bool, F t g = (-1 : ℤ) ^ (if y t = true then 1 else 0) := by
    classical
    simp only [F]
    have hiff (g : {v : Fin n // v ∈ B t} → Bool) :
        (∃ v, g v = true) ↔ g ≠ fun _ => false := by
      refine ⟨fun ⟨v, hv⟩ h => by simp [h] at hv, fun hne_f => ?_⟩
      by_contra hnone
      push Not at hnone
      exact hne_f (funext fun v => Bool.eq_false_iff.mpr (hnone v))
    cases hyt : y t
    · simp_rw [decide_eq_false_iff_not, hiff, not_ne_iff]
      simp
    · simp_rw [decide_eq_true_eq, hiff]
      have hadd := add_sum_erase (univ : Finset ({v : Fin n // v ∈ B t} → Bool))
        (fun g => (-1 : ℤ) ^ (univ.filter fun v => g v = true).card) (mem_univ (fun _ => false))
      rw [← add_sum_erase _ _ (mem_univ (fun _ => false)),
        sum_congr rfl fun g hg => ite_eq_left (ne_of_mem_erase hg)]
      rw [sum_neg_one_pow_card_eq_zero (hne t)] at hadd
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add, pow_one]
      simp only [reduceCtorEq, filter_false, card_empty, pow_zero] at hadd
      linarith
  rw [prod_congr rfl fun t _ => hfac t, prod_pow_eq_pow_sum, ← card_filter, ← boolCubeWeight,
    neg_one_pow_eq_ite]

/-- **Unit-exact block-`OR` optimality of signed Boolean Ax–Katz:** for every prime `p`, every
`e ≥ 1`, every `d ≥ 1`, and every `n : ℕ`, there exists `P : MvPolynomial (Fin n) (ZMod (p ^ e))`
with `P.totalDegree ≤ d` attaining exact `p`-adic valuation
`μ = (n - (p ^ e - 1) * d + (p - 1) * p ^ (e - 1) * d - 1) / ((p - 1) * p ^ (e - 1) * d)`
of `signedBoolZeroSum`. -/
theorem exists_signedBoolZeroSum_exact_valuation {p e d : ℕ} [hp : Fact p.Prime]
    (he : 1 ≤ e) (hd : 1 ≤ d) (n : ℕ) :
    ∃ P : MvPolynomial (Fin n) (ZMod (p ^ e)),
      P.totalDegree ≤ d ∧
      (p : ℤ) ^ ((n - (p ^ e - 1) * d + (p - 1) * p ^ (e - 1) * d - 1) /
          ((p - 1) * p ^ (e - 1) * d)) ∣
        signedBoolZeroSum (m := fun _ : Fin 1 => p ^ e) (fun _ => P) ∧
      ¬ (p : ℤ) ^ ((n - (p ^ e - 1) * d + (p - 1) * p ^ (e - 1) * d - 1) /
          ((p - 1) * p ^ (e - 1) * d) + 1) ∣
        signedBoolZeroSum (m := fun _ : Fin 1 => p ^ e) (fun _ => P) := by
  let φ := (p - 1) * p ^ (e - 1)
  let μ := (n - (p ^ e - 1) * d + φ * d - 1) / (φ * d)
  change ∃ P : MvPolynomial (Fin n) (ZMod (p ^ e)),
    P.totalDegree ≤ d ∧
    (p : ℤ) ^ μ ∣ signedBoolZeroSum (m := fun _ : Fin 1 => p ^ e) (fun _ => P) ∧
    ¬ (p : ℤ) ^ (μ + 1) ∣ signedBoolZeroSum (m := fun _ : Fin 1 => p ^ e) (fun _ => P)
  have : Fact (1 < p ^ e) := ⟨one_lt_pow₀ hp.out.one_lt (by omega)⟩
  let m := (n + d - 1) / d
  have hμ_eq : (m - (p ^ e - 1) + φ - 1) / φ = μ :=
    ceil_div_block_eq n d (p ^ e - 1) φ hd
      (Nat.mul_pos (Nat.sub_pos_of_lt hp.out.one_lt) (pow_pos hp.out.pos _))
  obtain ⟨c, _, hc_ndvd⟩ := exists_fleckSum_not_prime_pow_succ_dvd (p := p) (e := e) he m
  rw [hμ_eq] at hc_ndvd
  let B : Fin m → Finset (Fin n) := fun t => univ.filter (fun v : Fin n => v.val / d = t.val)
  let P : MvPolynomial (Fin n) (ZMod (p ^ e)) :=
    -C (c : ZMod (p ^ e)) + ∑ t : Fin m, (1 - ∏ v ∈ B t, (1 - X v))
  have hPdeg : P.totalDegree ≤ d := by
    refine (totalDegree_add _ _).trans (max_le ?_ (totalDegree_finsetSum_le fun t _ =>
      (totalDegree_block_or_le (B t)).trans (Fin.card_filter_div_eq_le (by omega) t.val)))
    rw [totalDegree_neg, totalDegree_C]
    exact Nat.zero_le d
  have hPsum : signedBoolZeroSum (m := fun _ : Fin 1 => p ^ e) (fun _ => P) =
      fleckSum (p ^ e) m c := by
    let proj : (Fin n → Bool) → (Fin m → Bool) := fun x t => decide (∃ v ∈ B t, x v = true)
    have hev (x : Fin n → Bool) :
        evalOnBool P x = 0 ↔ boolCubeWeight (proj x) % p ^ e = c % p ^ e := by
      have hPev : evalOnBool P x =
          ((boolCubeWeight (proj x) : ℕ) : ZMod (p ^ e)) - (c : ZMod (p ^ e)) := by
        simp only [P, evalOnBool, map_add, map_neg, eval_C, map_sum]
        rw [sub_eq_neg_add, sum_congr rfl fun t _ => eval_block_or (B t) x, boolCubeWeight,
          card_filter, Nat.cast_sum]
        congr 1
        exact sum_congr rfl fun t _ => by by_cases h : ∃ v ∈ B t, x v = true <;> simp [proj, h]
      rw [hPev, sub_eq_zero, ZMod.natCast_eq_natCast_iff']
    rw [signedBoolZeroSum_single_eq P hev, ← sum_fiberwise (g := proj) univ,
      ← sum_ite_boolCubeWeight_mod_eq_fleckSum (p ^ e) m c]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]]
    by_cases hy : boolCubeWeight y % p ^ e = c % p ^ e
    · simp only [hy, ↓reduceIte]
      rw [filter_congr fun x _ => funext_iff]
      exact sum_sign_block_or_fiber B (fun _ _ h => disjoint_filter_div_eq h)
        (fun v => ⟨⟨v.val / d, Nat.div_lt_add_sub_one_div v.isLt (by omega)⟩,
          mem_filter.mpr ⟨mem_univ v, rfl⟩⟩)
        (fun t => nonempty_filter_div_eq hd t) y
    · simp only [hy, ↓reduceIte, sum_const_zero]
  exact ⟨P, hPdeg, hPsum.symm ▸ (hμ_eq ▸ prime_pow_dvd_fleckSum he m c), hPsum.symm ▸ hc_ndvd⟩

end Cslib.NumberTheory.BooleanAxKatz
