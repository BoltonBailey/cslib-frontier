/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth, OpenAI, Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth, OpenAI, Matthew Doty
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Data/Rat/Lemmas.lean`)

public import CslibFrontier.Init
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Ring.Unbundled.Rat

/-!
# Properties of integer quotients `Rat.divInt` and rational heights

Elementary properties of `Rat.divInt a b` (the reduced numerator magnitude in terms of
`Nat.gcd a.natAbs b.natAbs`, the numerator sign bit, and magnitude bounds on numerator and
denominator), together with the multiplicative rational height `Rat.height`.

`Rat.roundDown` and `Rat.roundUp` round a rational to an integer multiple of `1 / c` for a
positive rational scale `c`. The rounded values bracket the input (`Rat.roundDown_le` and
`Rat.le_roundUp`).

## Main definitions

* `Rat.height`: multiplicative rational height `max q.num.natAbs q.den`.

## Main results

* `Rat.natAbs_num_divInt_of_ne_zero`: numerator magnitude for `b ≠ 0`.
* `Rat.natAbs_num_divInt`: unconditional numerator magnitude.
* `Rat.natAbs_num_divInt_le`: numerator magnitude bound `|num| ≤ |a|`.
* `Rat.den_divInt_le`: denominator bound `den ≤ |b|`.
* `Rat.decide_num_divInt_lt_zero_of_ne_zero`: numerator sign bit for `b ≠ 0`.
* `Rat.decide_num_divInt_lt_zero`: unconditional numerator sign bit.
* `Rat.natAbs_num_add_le`, `Rat.den_add_le`, `Rat.natAbs_num_sub_le`, `Rat.den_sub_le`,
  `Rat.natAbs_num_mul_le`, `Rat.den_mul_le`, `Rat.natAbs_num_inv_le`, `Rat.den_inv_le`,
  `Rat.natAbs_num_div_le`, `Rat.den_div_le`, `Rat.natAbs_num_intCast_div_le`,
  `Rat.den_intCast_div_le`: numerator magnitude and denominator bounds for rational arithmetic
  operations.
* `Cslib.ForMathlib.Rat.abs_le_natAbs_num`: magnitude bound `|q| ≤ q.num.natAbs`.
* `Rat.height_inv`, `Rat.height_divInt_le`, `Rat.height_mul_le`, `Rat.height_div_le`,
  `Rat.height_add_le`: arithmetic height bounds.
-/

public section

namespace Rat

/-- Reduced numerator magnitude of `Rat.divInt a b` for `b ≠ 0`. -/
theorem natAbs_num_divInt_of_ne_zero (a b : ℤ) (hb : b ≠ 0) :
    (Rat.divInt a b).num.natAbs = a.natAbs / Nat.gcd a.natAbs b.natAbs := by
  rw [Rat.num_divInt,
    Int.natAbs_ediv_of_dvd (dvd_mul_of_dvd_right (Int.gcd_dvd_right b a) b.sign),
    Int.natAbs_mul, Int.natAbs_sign_of_ne_zero hb, Int.natAbs_natCast, one_mul]
  simp only [Int.gcd, Nat.gcd_comm]

/-- Reduced numerator magnitude of `Rat.divInt a b` for arbitrary integers `a, b`. -/
theorem natAbs_num_divInt (a b : ℤ) :
    (Rat.divInt a b).num.natAbs =
      if b = 0 then 0 else a.natAbs / Nat.gcd a.natAbs b.natAbs := by
  by_cases hb : b = 0
  · subst hb; simp
  · simp [hb, natAbs_num_divInt_of_ne_zero a b hb]

/-- Reduced numerator magnitude of `Rat.divInt a b` is bounded by `|a|`. -/
theorem natAbs_num_divInt_le (a b : ℤ) (hb : b ≠ 0) :
    (Rat.divInt a b).num.natAbs ≤ a.natAbs := by
  by_cases ha : a = 0
  · simp [ha]
  · exact Int.natAbs_le_of_dvd_ne_zero (Rat.num_dvd a hb) ha

/-- Reduced denominator of `Rat.divInt a b` is bounded by `|b|`. -/
theorem den_divInt_le (a b : ℤ) (hb : b ≠ 0) :
    (Rat.divInt a b).den ≤ b.natAbs := by
  simpa only [Int.natAbs_natCast] using Int.natAbs_le_of_dvd_ne_zero (Rat.den_dvd a b) hb

/-- Sign bit of `Rat.divInt a b` for `b ≠ 0`. -/
theorem decide_num_divInt_lt_zero_of_ne_zero (a b : ℤ) (hb : b ≠ 0) :
    decide ((Rat.divInt a b).num < 0) =
      if a = 0 then false else (decide (a < 0) ^^ decide (b < 0)) := by
  simp only [Rat.num_neg, Rat.divInt_eq_div, div_neg_iff, Int.cast_lt_zero, Int.cast_pos]
  split_ifs <;> grind

/-- Sign bit of `Rat.divInt a b` for arbitrary integers `a, b`. -/
theorem decide_num_divInt_lt_zero (a b : ℤ) :
    decide ((Rat.divInt a b).num < 0) =
      if a = 0 then false else if b = 0 then false else (decide (a < 0) ^^ decide (b < 0)) := by
  by_cases hb : b = 0
  · subst hb; simp
  · simp only [hb, ↓reduceIte, decide_num_divInt_lt_zero_of_ne_zero a b hb]

/-- Reduced numerator magnitude of `a + b` is bounded by `|a.num| * b.den + |b.num| * a.den`. -/
theorem natAbs_num_add_le (a b : ℚ) :
    (a + b).num.natAbs ≤ a.num.natAbs * b.den + b.num.natAbs * a.den := by
  rw [Rat.add_def', Rat.mkRat_eq_divInt]
  have hd : ((a.den * b.den : ℕ) : ℤ) ≠ 0 :=
    Int.ofNat_ne_zero.mpr (Nat.mul_ne_zero a.den_nz b.den_nz)
  refine (Rat.natAbs_num_divInt_le _ _ hd).trans ?_
  calc (a.num * (b.den : ℤ) + b.num * (a.den : ℤ)).natAbs
      ≤ (a.num * (b.den : ℤ)).natAbs + (b.num * (a.den : ℤ)).natAbs := Int.natAbs_add_le _ _
    _ = a.num.natAbs * b.den + b.num.natAbs * a.den := by
        simp [Int.natAbs_mul]

/-- Reduced denominator of `a + b` is bounded by `a.den * b.den`. -/
theorem den_add_le (a b : ℚ) : (a + b).den ≤ a.den * b.den := by
  rw [Rat.add_def', Rat.mkRat_eq_divInt]
  simpa only [Int.natAbs_natCast] using
    Rat.den_divInt_le _ _ (Nat.cast_ne_zero.mpr (mul_ne_zero a.den_nz b.den_nz))

/-- Reduced numerator magnitude of `a - b` is bounded by `|a.num| * b.den + |b.num| * a.den`. -/
theorem natAbs_num_sub_le (a b : ℚ) :
    (a - b).num.natAbs ≤ a.num.natAbs * b.den + b.num.natAbs * a.den := by
  simpa [sub_eq_add_neg] using natAbs_num_add_le a (-b)

/-- Reduced denominator of `a - b` is bounded by `a.den * b.den`. -/
theorem den_sub_le (a b : ℚ) : (a - b).den ≤ a.den * b.den := by
  simpa [sub_eq_add_neg] using den_add_le a (-b)

/-- Reduced numerator magnitude of `a * b` is bounded by `|a.num| * |b.num|`. -/
theorem natAbs_num_mul_le (a b : ℚ) : (a * b).num.natAbs ≤ a.num.natAbs * b.num.natAbs := by
  rw [Rat.mul_def', Rat.mkRat_eq_divInt]
  simpa only [Int.natAbs_mul] using Rat.natAbs_num_divInt_le (a.num * b.num) _
    (Nat.cast_ne_zero.mpr (mul_ne_zero a.den_nz b.den_nz))

/-- Reduced denominator of `a * b` is bounded by `a.den * b.den`. -/
theorem den_mul_le (a b : ℚ) : (a * b).den ≤ a.den * b.den := by
  rw [Rat.mul_def', Rat.mkRat_eq_divInt]
  simpa only [Int.natAbs_natCast] using
    Rat.den_divInt_le (a.num * b.num) _ (Nat.cast_ne_zero.mpr (mul_ne_zero a.den_nz b.den_nz))

/-- Reduced numerator magnitude of `a⁻¹` is bounded by `a.den`. -/
theorem natAbs_num_inv_le (a : ℚ) : a⁻¹.num.natAbs ≤ a.den := by
  rw [Rat.inv_def]
  by_cases ha : a.num = 0
  · simp [ha]
  · simpa only [Int.natAbs_natCast] using Rat.natAbs_num_divInt_le (a.den : ℤ) a.num ha

/-- Reduced denominator of `a⁻¹` is bounded by `max |a.num| 1`. -/
theorem den_inv_le (a : ℚ) : a⁻¹.den ≤ max a.num.natAbs 1 := by
  rw [Rat.inv_def]
  by_cases ha : a.num = 0
  · simp [ha]
  · exact (Rat.den_divInt_le _ _ ha).trans (le_max_left _ _)

/-- Reduced numerator magnitude of `a / b` is bounded by `|a.num| * b.den`. -/
theorem natAbs_num_div_le (a b : ℚ) : (a / b).num.natAbs ≤ a.num.natAbs * b.den := by
  rw [div_eq_mul_inv]
  exact (natAbs_num_mul_le a b⁻¹).trans (Nat.mul_le_mul_left _ (natAbs_num_inv_le b))

/-- Reduced denominator of `a / b` is bounded by `a.den * max |b.num| 1`. -/
theorem den_div_le (a b : ℚ) : (a / b).den ≤ a.den * max b.num.natAbs 1 := by
  rw [div_eq_mul_inv]
  exact (den_mul_le a b⁻¹).trans (Nat.mul_le_mul_left _ (den_inv_le b))

/-- Reduced numerator magnitude of `(m : ℚ) / n` is bounded by `|m|`. -/
theorem natAbs_num_intCast_div_le (m n : ℤ) : ((m : ℚ) / n).num.natAbs ≤ m.natAbs := by
  simpa only [Rat.num_intCast, Rat.den_intCast, mul_one] using natAbs_num_div_le (m : ℚ) (n : ℚ)

/-- Reduced denominator of `(m : ℚ) / n` is bounded by `|n|` for `n ≠ 0`. -/
theorem den_intCast_div_le (m : ℤ) {n : ℤ} (hn : n ≠ 0) : ((m : ℚ) / n).den ≤ n.natAbs := by
  rw [← Rat.divInt_eq_div]
  exact den_divInt_le m n hn

/-- Multiplicative height `max |num| den` of a rational number `q`. -/
@[expose] def height (q : ℚ) : ℕ :=
  max q.num.natAbs q.den

theorem height_def (q : ℚ) : q.height = max q.num.natAbs q.den :=
  rfl

theorem natAbs_num_le_height (q : ℚ) : q.num.natAbs ≤ height q :=
  le_max_left _ _

theorem den_le_height (q : ℚ) : q.den ≤ height q :=
  le_max_right _ _

theorem one_le_height (q : ℚ) : 1 ≤ height q :=
  le_trans q.den_nz.bot_lt (den_le_height q)

@[simp]
theorem height_zero : height 0 = 1 := by
  simp [height]

@[simp]
theorem height_one : height 1 = 1 := by
  simp [height]

@[simp]
theorem height_neg (q : ℚ) : height (-q) = height q := by
  simp [height]

theorem height_inv {q : ℚ} (hq : q ≠ 0) : height q⁻¹ = height q := by
  rw [height, height, Rat.num_inv, Int.natAbs_mul,
    Int.natAbs_sign_of_ne_zero (Rat.num_ne_zero.mpr hq), Int.natAbs_natCast, one_mul,
    Rat.den_inv_of_ne_zero hq, max_comm]

theorem height_divInt_le (a b : ℤ) (hb : b ≠ 0) :
    height (Rat.divInt a b) ≤ max a.natAbs b.natAbs :=
  max_le (le_trans (Rat.natAbs_num_divInt_le a b hb) (le_max_left _ _))
    (le_trans (Rat.den_divInt_le a b hb) (le_max_right _ _))

theorem height_mul_le (p q : ℚ) : height (p * q) ≤ height p * height q :=
  max_le
    ((natAbs_num_mul_le p q).trans
      (Nat.mul_le_mul (natAbs_num_le_height p) (natAbs_num_le_height q)))
    ((den_mul_le p q).trans (Nat.mul_le_mul (den_le_height p) (den_le_height q)))

/-- Multiplicative height of `p / q` is bounded by `height p * height q`. -/
theorem height_div_le (p q : ℚ) : height (p / q) ≤ height p * height q :=
  max_le
    ((natAbs_num_div_le p q).trans
      (Nat.mul_le_mul (natAbs_num_le_height p) (den_le_height q)))
    ((den_div_le p q).trans
      (Nat.mul_le_mul (den_le_height p) (max_le (natAbs_num_le_height q) (one_le_height q))))

theorem height_add_le (p q : ℚ) : height (p + q) ≤ 2 * height p * height q := by
  have h1 := Nat.mul_le_mul (natAbs_num_le_height p) (den_le_height q)
  have h2 := (Nat.mul_le_mul (natAbs_num_le_height q) (den_le_height p)).trans_eq (mul_comm _ _)
  have h3 := Nat.mul_le_mul (den_le_height p) (den_le_height q)
  have hnum := natAbs_num_add_le p q
  have hden := den_add_le p q
  rw [height, max_le_iff, mul_assoc]
  omega

end Rat

namespace Rat

/-- For `0 < c`, the greatest integer multiple of `1 / c` at most `q`, computed as `⌊q * c⌋ / c`.
The formula gives `0` when `c = 0`. -/
@[expose] def roundDown (c q : ℚ) : ℚ := ⌊q * c⌋ / c

/-- For `0 < c`, the least integer multiple of `1 / c` at least `q`, computed as `⌈q * c⌉ / c`.
The formula gives `0` when `c = 0`. -/
@[expose] def roundUp (c q : ℚ) : ℚ := ⌈q * c⌉ / c

/-- Rounding down at a positive scale gives a lower bound on the input. -/
theorem roundDown_le {c : ℚ} (hc : 0 < c) (q : ℚ) : roundDown c q ≤ q :=
  (div_le_iff₀ hc).2 (Int.floor_le _)

/-- Rounding up at a positive scale gives an upper bound on the input. -/
theorem le_roundUp {c : ℚ} (hc : 0 < c) (q : ℚ) : q ≤ roundUp c q :=
  (le_div_iff₀ hc).2 (Int.le_ceil _)

end Rat

namespace Cslib.ForMathlib.Rat

/-- The absolute value of a rational number is at most its reduced numerator magnitude. -/
theorem abs_le_natAbs_num (q : ℚ) : |q| ≤ (q.num.natAbs : ℚ) := by
  have hden0 : (0 : ℚ) ≤ q.den := Nat.cast_nonneg q.den
  have hden1 : (1 : ℚ) ≤ q.den := by exact_mod_cast q.den_pos
  calc
    |q| = (q.num.natAbs : ℚ) / q.den := by
      rw [Nat.cast_natAbs, Int.cast_abs, ← abs_of_nonneg hden0, ← abs_div, Rat.num_div_den]
    _ ≤ (q.num.natAbs : ℚ) := div_le_self (Nat.cast_nonneg _) hden1

end Cslib.ForMathlib.Rat
