/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic

import CslibFrontier.Tactic.NatLog
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pocklington–Lehmer, Proth, and Pépin's Fermat Primality Test

Strictly computable (`0` `noncomputable` public declarations), zero-`Real`, and zero-`Complex`
formalization of factored-`(n - 1)` primality criteria and Fermat-number primality:

* `pocklington_primality`: Pocklington–Lehmer factored-`(n - 1)` primality criterion.
* `proth_primality`: Proth's primality test for `k * 2 ^ m + 1` with `1 ≤ k < 2 ^ m`.
* `pepin_fermat_prime_iff`: Pépin's exact `iff` Fermat primality test for `F_m = 2 ^ (2 ^ m) + 1`,
  proved via Frobenius in the Eisenstein quadratic algebra `QuadraticAlgebra (ZMod p) (-1) (-1)`.
* `fermatNum_small_and_euler_five`: primality of `F_1..F_4` and Euler's factorization `641 ∣ F_5`.

## Main definitions

* `Cslib.NumberTheory.ZsigmondyAndWolstenholme.fermatNum`: the `m`-th Fermat number
  `2 ^ (2 ^ m) + 1`.

## Main results

* `Cslib.NumberTheory.ZsigmondyAndWolstenholme.pocklington_primality`: Pocklington–Lehmer
  primality criterion.
* `Cslib.NumberTheory.ZsigmondyAndWolstenholme.proth_primality`: Proth's primality test.
* `Cslib.NumberTheory.ZsigmondyAndWolstenholme.pepin_fermat_prime_iff`: Pépin's exact Fermat
  primality `iff`.
* `Cslib.NumberTheory.ZsigmondyAndWolstenholme.fermatNum_small_and_euler_five`: primality of
  `F_1..F_4` and `641 ∣ F_5`.
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.NumberTheory.ZsigmondyAndWolstenholme

open scoped QuadraticAlgebra

private theorem factorization_le_of_dvd_not_dvd_div {d N q : ℕ} (hq : q.Prime) (hN : N ≠ 0)
    (hd : d ∣ N) (hnd : ¬ d ∣ N / q) : N.factorization q ≤ d.factorization q := by
  obtain ⟨t, rfl⟩ := hd
  have hd0 : d ≠ 0 := left_ne_zero_of_mul hN
  have ht0 : t ≠ 0 := right_ne_zero_of_mul hN
  have hqt : ¬ q ∣ t := by
    rintro ⟨t', rfl⟩
    refine hnd ⟨t', ?_⟩
    rw [← mul_assoc, mul_comm d q, mul_assoc, Nat.mul_div_cancel_left _ hq.pos]
  rw [Nat.factorization_mul hd0 ht0, add_apply,
    Nat.factorization_eq_zero_of_not_dvd hqt, add_zero]

/-- **Pocklington–Lehmer Factored-`(n - 1)` Primality Criterion** (1914/1927). -/
theorem pocklington_primality {n F : ℕ} (hn : 2 ≤ n) (hdvd : F ∣ n - 1) (hlt : n < F ^ 2)
    (hwit : ∀ q : ℕ, q.Prime → q ∣ F →
      ∃ a : ZMod n, a ^ (n - 1) = 1 ∧ Nat.Coprime ((a ^ ((n - 1) / q) - 1).val) n) :
    n.Prime := by
  have hF_pos : 0 < F := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hlt
  by_contra hnot_prime
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ n := Nat.minFac_dvd n
  have hp_sq : p ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnot_prime
  have hp_lt_F : p < F := by nlinarith
  have : Fact p.Prime := ⟨hp⟩
  have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hF_dvd_p1 : F ∣ p - 1 := by
    rw [← Nat.factorization_le_iff_dvd hF_pos.ne' hp1_pos.ne']
    intro q
    by_cases hq : q.Prime
    · by_cases hqF : q ∣ F
      · obtain ⟨a, ha1, hacop⟩ := hwit q hq hqF
        let f : ZMod n →+* ZMod p := ZMod.castHom hp_dvd (ZMod p)
        let b : ZMod p := f a
        have hb1 : b ^ (n - 1) = 1 := by
          dsimp only [b]
          rw [← map_pow, ha1, map_one]
        have hb_ne0 : b ≠ 0 := fun h0 => by
          simp [h0, zero_pow (by omega : n - 1 ≠ 0)] at hb1
        have hord_dvd_n1 : orderOf b ∣ n - 1 := orderOf_dvd_of_pow_eq_one hb1
        have hord_dvd_p1 : orderOf b ∣ p - 1 :=
          orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hb_ne0)
        have hord_not_dvd : ¬ orderOf b ∣ (n - 1) / q := fun hd => by
          have : NeZero n := ⟨by omega⟩
          have hsub0 : (((a ^ ((n - 1) / q) - 1).val : ℕ) : ZMod p) = 0 := by
            rw [← map_natCast f, ZMod.natCast_zmod_val, map_sub, map_pow, map_one,
              orderOf_dvd_iff_pow_eq_one.mp hd, sub_self]
          exact hp.not_dvd_one
            (hacop.gcd_eq_one ▸ Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff _ p).mp hsub0) hp_dvd)
        have hord_pos : 0 < orderOf b :=
          orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨n - 1, by omega, hb1⟩)
        exact le_trans
          ((Nat.factorization_le_iff_dvd hF_pos.ne' (by omega)).mpr hdvd q)
          (le_trans (factorization_le_of_dvd_not_dvd_div hq (by omega) hord_dvd_n1 hord_not_dvd)
            ((Nat.factorization_le_iff_dvd hord_pos.ne' hp1_pos.ne').mpr hord_dvd_p1 q))
      · rw [Nat.factorization_eq_zero_of_not_dvd hqF]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hq]
      exact Nat.zero_le _
  have hle := Nat.le_of_dvd hp1_pos hF_dvd_p1
  omega

/-- **Proth's Primality Theorem** (1878): holds for all `1 ≤ m` and `1 ≤ k < 2 ^ m`. -/
theorem proth_primality {k m : ℕ} (hm : 1 ≤ m) (hk1 : 1 ≤ k) (hk2 : k < 2 ^ m)
    (hwit : ∃ a : ZMod (k * 2 ^ m + 1), a ^ (k * 2 ^ (m - 1)) = -1) :
    (k * 2 ^ m + 1).Prime := by
  let n := k * 2 ^ m + 1
  have h2m_ge2 : 2 ≤ 2 ^ m := by nat_log
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ, mul_comm]
  have hn3 : 3 ≤ n := Nat.succ_le_succ (Nat.mul_le_mul hk1 h2m_ge2)
  have h2m_dvd : 2 ^ m ∣ n - 1 := ⟨k, (Nat.add_sub_cancel _ 1).trans (mul_comm k _)⟩
  have hlt : n < (2 ^ m) ^ 2 := by
    dsimp only [n]
    nlinarith
  refine pocklington_primality (n := n) (F := 2 ^ m) (by omega) h2m_dvd hlt fun q hq hq2m => ?_
  have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hq2m)
  subst hq2
  obtain ⟨a, ha⟩ := hwit
  have hn1 : n - 1 = 2 * (k * 2 ^ (m - 1)) := by
    dsimp only [n]
    rw [Nat.add_sub_cancel, hpow]
    ring
  refine ⟨a, by rw [hn1, mul_comm, pow_mul, ha, neg_one_sq], ?_⟩
  rw [hn1, Nat.mul_div_cancel_left _ (by decide), ha]
  have : NeZero n := ⟨by omega⟩
  have hneg2 : (-1 - 1 : ZMod n) = ((n - 2 : ℕ) : ZMod n) := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self]
    ring
  rw [hneg2, ZMod.val_natCast_of_lt (by omega), Nat.coprime_self_sub_left (by omega)]
  exact Nat.prime_two.coprime_iff_not_dvd.mpr fun h2n =>
    Nat.prime_two.not_dvd_one
      ((Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) k)).mp h2n)

/-- The `m`-th Fermat number `F_m = 2 ^ (2 ^ m) + 1` (kept local rather than importing
`Mathlib.NumberTheory.Fermat` to preserve `assert_not_exists Real`). -/
@[expose] def fermatNum (m : ℕ) : ℕ := 2 ^ (2 ^ m) + 1

private abbrev Eis (p : ℕ) := QuadraticAlgebra (ZMod p) (-1) (-1)

private theorem charP_eis (p : ℕ) : CharP (Eis p) p :=
  ⟨fun n => ⟨fun h => (ZMod.natCast_eq_zero_iff n p).mp (congrArg QuadraticAlgebra.re h),
    fun h => QuadraticAlgebra.ext ((ZMod.natCast_eq_zero_iff n p).mpr h) rfl⟩⟩

private theorem two_pow_two_pow_mod_three {k : ℕ} (hk : 1 ≤ k) : 2 ^ (2 ^ k) % 3 = 1 := by
  match k with
  | 1 => decide
  | j + 2 =>
    rw [pow_succ, mul_two, pow_add, Nat.mul_mod, two_pow_two_pow_mod_three (by omega)]

private theorem pepin_three_pow_eq_neg_one {m : ℕ} (hm : 1 ≤ m) (hp : (fermatNum m).Prime) :
    (3 : ZMod (fermatNum m)) ^ (2 ^ (2 ^ m - 1)) = -1 := by
  let p := fermatNum m
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (Eis p) p := charP_eis p
  have h2m_ge2 : 2 ≤ 2 ^ m := by nat_log
  have hp_mod3 : p % 3 = 2 := by
    have := two_pow_two_pow_mod_three hm
    dsimp only [p, fermatNum]
    omega
  let ω : Eis p := ⟨0, 1⟩
  let g : Eis p := ⟨1, 2⟩
  have hω2 : ω ^ 2 = ⟨-1, -1⟩ := by
    rw [sq]
    ext <;> simp [ω]
  have hω3 : ω ^ 3 = 1 := by
    rw [pow_succ, hω2]
    ext <;> simp [ω]
  have hω_p : ω ^ p = ω ^ 2 := by
    calc ω ^ p = ω ^ (3 * (p / 3) + 2) := congrArg (ω ^ ·) (by omega)
      _ = (ω ^ 3) ^ (p / 3) * ω ^ 2 := by rw [pow_add, pow_mul]
      _ = ω ^ 2 := by rw [hω3, one_pow, one_mul]
  have hg_sq : g ^ 2 = QuadraticAlgebra.C (-3 : ZMod p) := by
    rw [sq]
    ext <;> simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_C, QuadraticAlgebra.im_C, g] <;> ring
  have hg_split : g = 1 + QuadraticAlgebra.C (2 : ZMod p) * ω := by
    ext <;> simp [g, ω]
  have hg_frob : g ^ p = -g := by
    rw [hg_split, add_pow_char, one_pow, mul_pow, ← QuadraticAlgebra.C_pow,
      ZMod.pow_card (2 : ZMod p), hω_p, hω2]
    ext <;> simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_C,
      QuadraticAlgebra.im_C, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
      QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg] <;> ring
  have hp_exp : p = 2 * 2 ^ (2 ^ m - 1) + 1 := by
    have hpow : 2 ^ (2 ^ m) = 2 * 2 ^ (2 ^ m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ m), pow_succ, mul_comm]
    dsimp only [p, fermatNum]
    omega
  have hg_p_sq : g ^ p = g * QuadraticAlgebra.C ((-3 : ZMod p) ^ (2 ^ (2 ^ m - 1))) := by
    calc g ^ p = g ^ (2 * 2 ^ (2 ^ m - 1) + 1) := congrArg (g ^ ·) hp_exp
      _ = (g ^ 2) ^ (2 ^ (2 ^ m - 1)) * g := by rw [pow_succ, pow_mul]
      _ = g * QuadraticAlgebra.C ((-3 : ZMod p) ^ (2 ^ (2 ^ m - 1))) := by
          rw [hg_sq, ← QuadraticAlgebra.C_pow, mul_comm]
  have hneg3 : (-3 : ZMod p) ^ (2 ^ (2 ^ m - 1)) = -1 := by
    simpa only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_C, QuadraticAlgebra.im_C,
      QuadraticAlgebra.re_neg, g, mul_zero, one_mul, add_zero] using
      congrArg QuadraticAlgebra.re (hg_p_sq.symm.trans hg_frob)
  have hev : Even (2 ^ (2 ^ m - 1)) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
  rwa [show (-3 : ZMod p) = -(3 : ZMod p) by ring, hev.neg_pow] at hneg3

/-- **Pépin's Exact Fermat Primality Test (`iff`)** (1877): for every `m ≥ 1`, `F_m` is prime iff
`(3 : ZMod F_m) ^ (2 ^ (2 ^ m - 1)) = -1`. -/
theorem pepin_fermat_prime_iff {m : ℕ} (hm : 1 ≤ m) :
    (fermatNum m).Prime ↔ (3 : ZMod (fermatNum m)) ^ (2 ^ (2 ^ m - 1)) = -1 := by
  refine ⟨pepin_three_pow_eq_neg_one hm, fun h3 => ?_⟩
  have h2m_ge2 : 2 ≤ 2 ^ m := by nat_log
  have h1lt : 1 < 2 ^ (2 ^ m) := by nat_log
  have h1eq : 1 * 2 ^ (2 ^ m) + 1 = fermatNum m := by simp [fermatNum]
  have hproth := proth_primality (k := 1) (m := 2 ^ m) (by omega) le_rfl h1lt
    ⟨(3 : ZMod (1 * 2 ^ (2 ^ m) + 1)), by
      rw [h1eq, one_mul]
      exact h3⟩
  rwa [h1eq] at hproth

private def powTwoPowMod (b m : ℕ) : ℕ → ℕ
  | 0 => b % m
  | k + 1 =>
    let r := powTwoPowMod b m k
    (r * r) % m

private theorem zmod_pow_two_pow_eq_of {b m k r : ℕ} (h : powTwoPowMod b m k = r) :
    (b : ZMod m) ^ (2 ^ k) = (r : ZMod m) := by
  subst h
  induction k with
  | zero => simp [powTwoPowMod]
  | succ j ih =>
    rw [pow_succ, pow_mul, ih, sq, powTwoPowMod]
    simp only [ZMod.natCast_mod, Nat.cast_mul]

/-- Primality of `F_1..F_4` and Euler's factorization `641 ∣ F_5`
(via Pépin repeated squaring and `norm_num`). -/
theorem fermatNum_small_and_euler_five :
    (fermatNum 1).Prime ∧ (fermatNum 2).Prime ∧ (fermatNum 3).Prime ∧ (fermatNum 4).Prime ∧
      641 ∣ fermatNum 5 ∧ ¬ (fermatNum 5).Prime := by
  have hF3 : (fermatNum 3).Prime := by
    rw [pepin_fermat_prime_iff (by decide), show fermatNum 3 = 257 by rfl,
      show 2 ^ 3 - 1 = 7 by rfl,
      show (3 : ZMod 257) ^ (2 ^ 7) = (256 : ZMod 257) by
        simpa using zmod_pow_two_pow_eq_of (by decide : powTwoPowMod 3 257 7 = 256)]
    decide
  have hF4 : (fermatNum 4).Prime := by
    rw [pepin_fermat_prime_iff (by decide), show fermatNum 4 = 65537 by rfl,
      show 2 ^ 4 - 1 = 15 by rfl,
      show (3 : ZMod 65537) ^ (2 ^ 15) = (65536 : ZMod 65537) by
        simpa using zmod_pow_two_pow_eq_of (by decide : powTwoPowMod 3 65537 15 = 65536)]
    decide
  have h641 : 641 ∣ fermatNum 5 := by
    rw [← ZMod.natCast_eq_zero_iff]
    change (2 : ZMod 641) ^ (2 ^ 5) + 1 = 0
    rw [show (2 : ZMod 641) ^ (2 ^ 5) = (640 : ZMod 641) by
      simpa using zmod_pow_two_pow_eq_of (by decide : powTwoPowMod 2 641 5 = 640)]
    decide
  have hF5_not : ¬ (fermatNum 5).Prime := fun hp5 => by
    rcases hp5.eq_one_or_self_of_dvd 641 h641 with h1 | h2
    · omega
    · norm_num [fermatNum] at h2
  exact ⟨by decide, by decide, hF3, hF4, h641, hF5_not⟩

end Cslib.NumberTheory.ZsigmondyAndWolstenholme
