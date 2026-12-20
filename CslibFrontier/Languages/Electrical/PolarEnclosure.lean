/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.GaussianRational
public import CslibFrontier.Foundations.Data.Rat.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Trigonometric.Bounds
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Certified rational enclosures of magnitude/angle and dB/angle values

Touchstone files list each complex entry either as real and imaginary parts (`RI`, exact decimal
rationals), as magnitude and angle in degrees (`MA`), or as `20 log₁₀` of the magnitude and angle
(`DB`). The exact values of the last two,

* `MA`: `a e^{i b π / 180}`,
* `DB`: `10^{a / 20} e^{i b π / 180}`,

are irrational for almost all rational `a` and `b`. This file computes, in the kernel, a disk in
the Gaussian rationals `ℚ(i)` (Mathlib's `QuadraticAlgebra ℚ (-1) 0`) that provably contains
the exact value: a center `c` and a rational radius `r` with `‖z - c‖ ≤ r`
(`Cslib.Electrical.RatDisk.Contains`).

## The enclosures

* **Angle.** `b` degrees is reduced exactly to `b = r + 90 k` with `|r| ≤ 45`, so that
  `e^{i b π/180} = i^(k mod 4) e^{i r π/180}`. The angle `r π / 180` is replaced by the rational
  `t = r π₀ / 180` (rounded), where `π₀` is Mathlib's 20-decimal lower bound on `π`
  (`Real.pi_gt_d20`, `Real.pi_lt_d20`); the change costs at most `|r π/180 - t|`, since
  `|e^{ix} - e^{iy}| ≤ |x - y|` (`Complex.norm_exp_ofReal_mul_I_sub_le`). Since `|r| ≤ 45`, the
  rounded `t` always has `|t| ≤ 1`, the range of the remainder bound. Then `e^{it}` is the Taylor
  sum of `terms` terms, with Mathlib's remainder bound `Complex.exp_bound`
  (`Cslib.Electrical.angleDisk`, `Cslib.Electrical.angleDisk_contains`). Its real and imaginary
  parts give `cos` and `sin` of `b` degrees (`Cslib.Electrical.abs_cos_sub_le`,
  `Cslib.Electrical.abs_sin_sub_le`).
* **`log 10`** from the identity `10 = (16/15)^23 (25/24)^17 (81/80)^10` and the series
  `-log (1 - x) = Σ x^(i+1)/(i+1)` with Mathlib's remainder `Real.abs_log_sub_add_sum_range_le`
  (`Cslib.Electrical.abs_log_ten_sub_le`).
* **`10^{a/20}`.** `a / 20 = n + f` with `n = ⌊a / 20⌋` and `0 ≤ f < 1`, so
  `10^{a/20} = 10^n (e^{u})^4` with `u = f log 10 / 4 ∈ [0, 0.58]`. The Taylor sum of `N` terms
  is a lower bound for `e^u` and, for `N > 0` and `u ≤ 1`, `Cslib.Electrical.expUpper` is an upper
  bound by `Real.exp_bound'` (`Cslib.Electrical.dbMagnitude`,
  `Cslib.Electrical.dbMagnitude_mem`; `Cslib.Electrical.Precision` has at least one term).
* **Entries.** `Cslib.Electrical.maDisk` and `Cslib.Electrical.dbDisk` combine them
  (`Cslib.Electrical.maDisk_contains`, `Cslib.Electrical.dbDisk_contains`).

Every intermediate result is rounded outward to the grid `1 / scale` (`Rat.roundDown`,
`Rat.roundUp`) to keep the rationals small. Every result is sound at every precision.

**Accuracy.** At the default precision (`20` terms, grid `10⁻²⁴`) the angle disk has radius about
`10⁻²⁰`, set by the 20 decimals of `π`, so an `MA` disk has radius about `|a| 10⁻²⁰`. The rounding
also costs up to `10⁻²⁴` in absolute terms, so the `DB` magnitude `10^{a/20}` is enclosed within
about `10⁻²⁰` times itself only while it is well above `10⁻²⁴`: for `a = -1000` the magnitude is
`10⁻⁵⁰` and its enclosure is `[0, 10⁻²⁴]`. These are observations about the default precision, not
theorems.

`dbMagnitude` keeps one guard: the Taylor upper bound needs `u ≤ 1`, and if the rounded upper bound
on `u` exceeds `1` it uses `10^n ≤ 10^{a/20} ≤ 10^{n+1}` instead. Since `u < 0.58`, only very
coarse precisions can reach it; it keeps `dbMagnitude_mem` free of a precision hypothesis.

## Main definitions

* `Cslib.Electrical.Precision`: Taylor terms and rounding grid.
* `Cslib.Electrical.RatDisk`: a disk with Gaussian-rational center and rational radius.
* `Cslib.Electrical.angleDisk`, `Cslib.Electrical.dbMagnitude` (a
  `Cslib.Electrical.RatInterval`), `Cslib.Electrical.maDisk`, `Cslib.Electrical.dbDisk`.

## Main results

* `Cslib.Electrical.angleDisk_contains`, with `Cslib.Electrical.abs_cos_sub_le` and
  `Cslib.Electrical.abs_sin_sub_le`.
* `Cslib.Electrical.abs_log_ten_sub_le`.
* `Cslib.Electrical.dbMagnitude_mem`.
* `Cslib.Electrical.maDisk_contains`, `Cslib.Electrical.dbDisk_contains`.

## References

The data formats are those of [IBIS Open Forum, *Touchstone File Format Specification*, Version
2.0, 2009][IBIS2009], which defines version 1.0 too: all angles are in degrees (p. 4, rule 5, and
p. 6), the option-line format `DB` is decibel-angle with decibel `= 20 log₁₀ |magnitude|` and `MA`
is magnitude-angle (p. 6), and the network data are pairs in that format (p. 14). The meanings
above are the ones `Cslib.Electrical.Touchstone.Format.value` gives these formats. The
enclosures are original; the analytic inputs are Mathlib's `Complex.exp_bound`,
`Real.exp_bound'`, `Real.sum_le_exp_of_nonneg`, `Real.abs_log_sub_add_sum_range_le` and
`Real.pi_gt_d20` / `Real.pi_lt_d20`.
-/

public section

open Complex Finset
open Cslib.LinearAlgebra (toComplex toComplex_apply)

namespace Cslib.Electrical

local notation "ℚi" => QuadraticAlgebra ℚ (-1) 0

/-! ### Precision and rounding -/

/-- The precision of an enclosure: the number of Taylor (and logarithm-series) terms, and the
grid `1 / scale` to which intermediate results are rounded outward. -/
structure Precision where
  /-- Number of series terms. -/
  terms : ℕ
  /-- Intermediate results are rounded to multiples of `1 / scale`. -/
  scale : ℕ
  terms_pos : 0 < terms := by decide
  scale_pos : 0 < scale := by decide

/-- The default precision: 20 terms and the grid `10⁻²⁴`. Its angle disks have radius about
`10⁻²⁰`, set by the 20 decimals of `π` in Mathlib; see the module docstring for magnitudes near the
grid. -/
@[expose] def Precision.default : Precision := ⟨20, 10 ^ 24, by decide, by decide⟩

private theorem scale_pos' (p : Precision) : (0 : ℚ) < p.scale := Nat.cast_pos.mpr p.scale_pos

private theorem sub_roundDown_le {d : ℕ} (hd : 0 < d) (q : ℚ) :
    q - Rat.roundDown d q ≤ 1 / d := by
  rw [Rat.roundDown, sub_le_iff_le_add, ← add_div, le_div_iff₀ (Nat.cast_pos.mpr hd)]
  linarith [Int.lt_floor_add_one (q * d)]

private theorem roundDown_nonneg {d : ℕ} {q : ℚ} (hq : 0 ≤ q) : 0 ≤ Rat.roundDown d q :=
  div_nonneg (Int.cast_nonneg (Int.floor_nonneg.2 (mul_nonneg hq (Nat.cast_nonneg _))))
    (Nat.cast_nonneg _)

/-! ### Disks -/

/-- A disk in `ℂ` with a Gaussian-rational center and a rational radius. -/
structure RatDisk where
  /-- The center. -/
  center : ℚi
  /-- The radius. -/
  radius : ℚ

@[expose] section

deriving instance DecidableEq for RatDisk

end

/-- `E` contains `z`: `‖z - c‖ ≤ r`. -/
def RatDisk.Contains (E : RatDisk) (z : ℂ) : Prop :=
  ‖z - toComplex E.center‖ ≤ E.radius

/-- Characterization of `RatDisk.Contains`. -/
theorem RatDisk.contains_iff {E : RatDisk} {z : ℂ} :
    E.Contains z ↔ ‖z - toComplex E.center‖ ≤ E.radius :=
  Iff.rfl

/-- A disk is a nonnegative radius once it contains a point. -/
theorem RatDisk.Contains.radius_nonneg {E : RatDisk} {z : ℂ} (h : E.Contains z) :
    (0 : ℝ) ≤ E.radius :=
  (norm_nonneg _).trans h

/-- Both parts of `z` rounded down to the grid `1 / d`. -/
@[expose] def roundGauss (d : ℕ) (z : ℚi) : ℚi := ⟨Rat.roundDown d z.re, Rat.roundDown d z.im⟩

private theorem norm_sub_roundGauss_le {d : ℕ} (hd : 0 < d) (z : ℚi) :
    ‖toComplex z - toComplex (roundGauss d z)‖ ≤ ((2 / d : ℚ) : ℝ) := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have hd' : (0 : ℚ) < d := Nat.cast_pos.mpr hd
  simp only [toComplex_apply, roundGauss, sub_re, sub_im, add_re, add_im, mul_re, mul_im,
    ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
  rw [abs_of_nonneg (by cast_linarith only [Rat.roundDown_le hd' z.re]),
    abs_of_nonneg (by cast_linarith only [Rat.roundDown_le hd' z.im])]
  have e : (2 / d : ℚ) = 1 / d + 1 / d := by ring
  cast_linarith only [sub_roundDown_le hd z.re, sub_roundDown_le hd z.im, e]

/-! ### Exponential partial sums -/

/-- The Taylor sum `Σ_{m < n} z^m / m!`, in any `ℚ`-algebra. -/
@[expose] def expSum {A : Type*} [Ring A] [Algebra ℚ A] (z : A) : ℕ → A
  | 0 => 0
  | m + 1 => expSum z m + ((m.factorial : ℚ)⁻¹) • z ^ m

private theorem map_expSum {A B : Type*} [Ring A] [Algebra ℚ A] [Ring B] [Algebra ℚ B]
    (f : A →ₐ[ℚ] B) (z : A) (n : ℕ) : f (expSum z n) = expSum (f z) n := by
  induction n with
  | zero => simp [expSum]
  | succ m ih => simp [expSum, ih, map_add, map_smul, map_pow]

private theorem expSum_eq {K : Type*} [Field K] [CharZero K] (z : K) (n : ℕ) :
    expSum z n = ∑ m ∈ range n, z ^ m / m.factorial := by
  induction n with
  | zero => simp [expSum]
  | succ m ih =>
    rw [expSum, ih, sum_range_succ, Rat.smul_def]
    push_cast
    ring

private theorem cast_expSum (q : ℚ) (n : ℕ) :
    ((expSum q n : ℚ) : ℝ) = ∑ m ∈ range n, (q : ℝ) ^ m / m.factorial := by
  simp only [expSum_eq, Rat.cast_sum, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast]

/-! ### `π` -/

/-- Mathlib's 20-decimal lower bound on `π`. -/
@[expose] def piLo : ℚ := 314159265358979323846 / 10 ^ 20

private theorem piLo_lt_pi : (piLo : ℝ) < Real.pi :=
  lt_of_eq_of_lt (by norm_num [piLo]) Real.pi_gt_d20

private theorem pi_lt_piLo_add : Real.pi < piLo + 1 / 10 ^ 20 :=
  lt_of_lt_of_eq Real.pi_lt_d20 (by norm_num [piLo])

/-! ### The angle -/

/-- The radius of `angleDisk` before outward rounding: the Taylor remainder at `t`, the error of
`π₀` scaled by the reduced angle `r`, and the rounding of `t`. -/
@[expose] def angleRadius (p : Precision) (r t : ℚ) : ℚ :=
  |t| ^ p.terms * (p.terms + 1) / (p.terms.factorial * p.terms) + |r| / (180 * 10 ^ 20) +
    1 / p.scale

/-- **The angle disk** of `b` degrees: a disk containing `e^{i b π / 180}`. With `b = r + 90 k`
and `|r| ≤ 45`, its center is `i^(k mod 4)` times the Taylor sum at `t`, the angle `r π₀ / 180`
rounded down, and the center is rounded down too. -/
@[expose] def angleDisk (p : Precision) (b : ℚ) : RatDisk :=
  let k : ℤ := round (b / 90)
  let r : ℚ := b - 90 * k
  let t : ℚ := Rat.roundDown p.scale (r * piLo / 180)
  ⟨roundGauss p.scale ((⟨0, 1⟩ : ℚi) ^ (k % 4).toNat * expSum (⟨0, t⟩ : ℚi) p.terms),
    Rat.roundUp p.scale (angleRadius p r t) + 2 / p.scale⟩

/-- `e^{iθ} = e^{iθ_r} i^(k mod 4)` for `θ = (r + 90 k) π / 180`. -/
private theorem exp_angle_eq (b : ℚ) (k : ℤ) :
    cexp ((((b : ℝ) * Real.pi / 180 : ℝ)) * I) =
      cexp (((((b - 90 * k : ℚ) : ℝ) * Real.pi / 180 : ℝ)) * I) * I ^ (k % 4).toNat := by
  have e : ((((b : ℝ) * Real.pi / 180 : ℝ)) : ℂ) * I =
      (((((b - 90 * k : ℚ) : ℝ) * Real.pi / 180 : ℝ)) : ℂ) * I +
        (k : ℂ) * ((Real.pi : ℂ) / 2 * I) := by
    push_cast
    ring
  rw [e, Complex.exp_add, Complex.exp_intCast_mul, Complex.exp_pi_div_two_mul_I,
    Complex.I_zpow_eq_zpow_mod, ← zpow_natCast,
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]

/-- **The reduced angle stays in the Taylor range**: `|r| ≤ 45` for `r = b - 90 round (b / 90)`
(`abs_sub_round`), so `|r π₀ / 180| < 1`, and rounding down keeps it in `[-1, 1]`. -/
private theorem abs_angleArg_le_one (p : Precision) (b : ℚ) :
    |Rat.roundDown p.scale ((b - 90 * round (b / 90)) * piLo / 180)| ≤ 1 := by
  have hd := scale_pos' p
  have hr := abs_le.1 (abs_sub_round (b / 90))
  have hq : -1 ≤ (b - 90 * round (b / 90)) * piLo / 180 ∧
      (b - 90 * round (b / 90)) * piLo / 180 ≤ 1 := by
    rw [piLo]
    constructor <;> linarith
  refine abs_le.2 ⟨?_, (Rat.roundDown_le hd _).trans hq.2⟩
  rw [Rat.roundDown, le_div_iff₀ hd]
  have hf : ((-(p.scale : ℤ) : ℤ) : ℚ) ≤ (b - 90 * round (b / 90)) * piLo / 180 * p.scale := by
    cast_nlinarith only [hq.1, hd]
  cast_linarith only [Int.le_floor.2 hf]

/-- Replacing `π` by `π₀` and rounding down to the grid `1 / d`:
`|r π / 180 - t| ≤ |r| / (180 · 10²⁰) + 1 / d`. -/
private theorem abs_angle_sub_le {d : ℕ} (hd : 0 < d) (r : ℚ) :
    |(r : ℝ) * Real.pi / 180 - (Rat.roundDown d (r * piLo / 180) : ℚ)| ≤
      |(r : ℝ)| / (180 * 10 ^ 20) + 1 / d := by
  have h1 := Rat.roundDown_le (Nat.cast_pos.mpr hd) (r * piLo / 180)
  have h2 := sub_roundDown_le hd (r * piLo / 180)
  rw [abs_le]
  rcases abs_cases (r : ℝ) with ⟨habs, hr⟩ | ⟨habs, hr⟩ <;>
    rw [habs] <;>
    constructor <;>
    cast_nlinarith only [h1, h2, hr, piLo_lt_pi, pi_lt_piLo_add]

/-- **The angle disk contains `e^{i b π / 180}`.** -/
theorem angleDisk_contains (p : Precision) (b : ℚ) :
    (angleDisk p b).Contains (cexp ((((b : ℝ) * Real.pi / 180 : ℝ)) * I)) := by
  have ht : |(Rat.roundDown p.scale ((b - 90 * round (b / 90)) * piLo / 180) : ℝ)| ≤ 1 := by
    exact_mod_cast abs_angleArg_le_one p b
  simp only [angleDisk, RatDisk.Contains]
  rw [exp_angle_eq b (round (b / 90))]
  set k : ℤ := round (b / 90)
  set r : ℚ := b - 90 * k
  set t : ℚ := Rat.roundDown p.scale (r * piLo / 180)
  set c : ℚi := (⟨0, 1⟩ : ℚi) ^ (k % 4).toNat * expSum (⟨0, t⟩ : ℚi) p.terms
  have hx : ‖((t : ℝ) : ℂ) * I‖ = |(t : ℝ)| := by simp
  have hT := Complex.exp_bound (x := ((t : ℝ) : ℂ) * I) (hx.symm ▸ ht) p.terms_pos
  rw [hx, Nat.succ_eq_add_one, ← div_eq_mul_inv, ← mul_div_assoc] at hT
  have hshift := (Complex.norm_exp_ofReal_mul_I_sub_le ((r : ℝ) * Real.pi / 180) t).trans
    (abs_angle_sub_le p.scale_pos r)
  have hmain : ‖cexp ((((r : ℝ) * Real.pi / 180 : ℝ) : ℂ) * I) * I ^ (k % 4).toNat -
      toComplex c‖ ≤ (angleRadius p r t : ℝ) := by
    have hcC : toComplex c =
        I ^ (k % 4).toNat * ∑ m ∈ range p.terms, (((t : ℝ) : ℂ) * I) ^ m / m.factorial := by
      simp only [c, map_mul, map_pow, map_expSum, expSum_eq, toComplex_apply, Rat.cast_zero,
        Rat.cast_one, ofReal_zero, ofReal_one, zero_add, one_mul]
    rw [hcC, mul_comm (I ^ _), ← sub_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (cexp (((t : ℝ) : ℂ) * I)) _).trans ?_
    rw [angleRadius]
    cast_linarith only [hshift, hT]
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (cexp ((((r : ℝ) * Real.pi / 180 : ℝ) : ℂ) * I) * I ^ (k % 4).toNat)
    (toComplex c) (toComplex (roundGauss p.scale c))
  cast_linarith only [htri, hmain, norm_sub_roundGauss_le p.scale_pos c,
    Rat.le_roundUp (scale_pos' p) (angleRadius p r t)]

/-- **Cosine of `b` degrees**: within the radius of the real part of the angle disk's center. -/
theorem abs_cos_sub_le (p : Precision) (b : ℚ) :
    |Real.cos (b * Real.pi / 180) - (angleDisk p b).center.re| ≤ (angleDisk p b).radius := by
  simpa only [sub_re, Complex.exp_ofReal_mul_I_re, toComplex_apply, add_re, ofReal_re, mul_re,
    I_re, ofReal_im, I_im, mul_zero, mul_one, sub_zero, add_zero] using
    (Complex.abs_re_le_norm _).trans (angleDisk_contains p b)

/-- **Sine of `b` degrees**: within the radius of the imaginary part of the angle disk's
center. -/
theorem abs_sin_sub_le (p : Precision) (b : ℚ) :
    |Real.sin (b * Real.pi / 180) - (angleDisk p b).center.im| ≤ (angleDisk p b).radius := by
  simpa only [sub_im, Complex.exp_ofReal_mul_I_im, toComplex_apply, add_im, ofReal_im, mul_im,
    ofReal_re, I_im, I_re, mul_zero, mul_one, zero_add, add_zero] using
    (Complex.abs_im_le_norm _).trans (angleDisk_contains p b)

/-! ### `log 10` -/

/-- The series `Σ_{i < n} x^(i+1) / (i+1)`, which approximates `-log (1 - x)` for `|x| < 1`. -/
@[expose] def logSeries (x : ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => logSeries x n + x ^ (n + 1) / (n + 1)

private theorem cast_logSeries (x : ℚ) (n : ℕ) :
    ((logSeries x n : ℚ) : ℝ) = ∑ i ∈ range n, (x : ℝ) ^ (i + 1) / (i + 1) := by
  induction n with
  | zero => simp [logSeries]
  | succ m ih =>
    rw [logSeries, sum_range_succ, ← ih]
    push_cast
    ring

/-- `|-log (1 - x) - logSeries x n| ≤ x^(n+1) / (1 - x)` for `0 ≤ x < 1`. -/
private theorem abs_neg_log_sub_logSeries {x : ℚ} (h0 : 0 ≤ x) (h1 : x < 1) (n : ℕ) :
    |-Real.log (1 - x) - logSeries x n| ≤ (x : ℝ) ^ (n + 1) / (1 - x) := by
  have h0' : (0 : ℝ) ≤ x := by exact_mod_cast h0
  have h := Real.abs_log_sub_add_sum_range_le (abs_lt.2 ⟨by cast_linarith, by cast_linarith⟩) n
  rw [abs_of_nonneg h0'] at h
  rw [cast_logSeries, ← abs_neg]
  simpa only [neg_sub, sub_neg_eq_add, add_comm] using h

/-- The approximation `23 s(1/16) + 17 s(1/25) + 10 s(1/81)` of `log 10`, where
`s(x) = logSeries x n` approximates `-log (1 - x)`. -/
@[expose] def log10Mid (n : ℕ) : ℚ :=
  23 * logSeries (1 / 16) n + 17 * logSeries (1 / 25) n + 10 * logSeries (1 / 81) n

/-- The error bound of `log10Mid n`. -/
@[expose] def log10Err (n : ℕ) : ℚ :=
  23 * (1 / 16) ^ (n + 1) / (15 / 16) + 17 * (1 / 25) ^ (n + 1) / (24 / 25) +
    10 * (1 / 81) ^ (n + 1) / (80 / 81)

/-- **`log 10` enclosure**: `|log 10 - log10Mid n| ≤ log10Err n`, from
`10 = (16/15)^23 (25/24)^17 (81/80)^10`. -/
theorem abs_log_ten_sub_le (n : ℕ) : |Real.log 10 - log10Mid n| ≤ log10Err n := by
  have hid : Real.log 10 =
      23 * -Real.log (15 / 16) + 17 * -Real.log (24 / 25) + 10 * -Real.log (80 / 81) := by
    have e : (10 : ℝ) = (((15 / 16 : ℝ) ^ 23)⁻¹ * ((24 / 25 : ℝ) ^ 17)⁻¹) *
        ((80 / 81 : ℝ) ^ 10)⁻¹ := by norm_num
    real_log [e]
  have h1 := abs_neg_log_sub_logSeries (x := 1 / 16) (by norm_num) (by norm_num) n
  have h2 := abs_neg_log_sub_logSeries (x := 1 / 25) (by norm_num) (by norm_num) n
  have h3 := abs_neg_log_sub_logSeries (x := 1 / 81) (by norm_num) (by norm_num) n
  rw [hid, log10Mid, log10Err]
  push_cast at h1 h2 h3 ⊢
  norm_num at h1 h2 h3
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith

/-! ### `10^{a/20}` -/

/-- The upper Taylor bound `Σ_{m < N} u^m/m! + u^N (N+1)/(N! N)` on `e^u`, valid for `0 < N` and
`0 ≤ u ≤ 1` (Mathlib's `Real.exp_bound'`). -/
@[expose] def expUpper (N : ℕ) (u : ℚ) : ℚ :=
  expSum u N + u ^ N * (N + 1) / (N.factorial * N)

/-- A closed interval `[lo, hi]` with rational ends. -/
structure RatInterval where
  /-- The lower end. -/
  lo : ℚ
  /-- The upper end. -/
  hi : ℚ

@[expose] section

deriving instance DecidableEq for RatInterval

end

/-- **The magnitude enclosure** of `10^{a/20}`. -/
@[expose] def dbMagnitude (p : Precision) (a : ℚ) : RatInterval :=
  let n : ℤ := ⌊a / 20⌋
  let f : ℚ := a / 20 - n
  let ul : ℚ := max 0 (Rat.roundDown p.scale (f * (log10Mid p.terms - log10Err p.terms) / 4))
  let uh : ℚ := Rat.roundUp p.scale (f * (log10Mid p.terms + log10Err p.terms) / 4)
  if uh ≤ 1 then
    ⟨Rat.roundDown p.scale ((10 : ℚ) ^ n * Rat.roundDown p.scale (expSum ul p.terms) ^ 4),
      Rat.roundUp p.scale ((10 : ℚ) ^ n * Rat.roundUp p.scale (expUpper p.terms uh) ^ 4)⟩
  else ⟨(10 : ℚ) ^ n, (10 : ℚ) ^ (n + 1)⟩

/-- The rounded bounds on `u = f log 10 / 4` used by `dbMagnitude`. -/
private theorem log_ten_quarter_mem {d N : ℕ} (hd : 0 < d) {f : ℚ} (hf0 : 0 ≤ f) :
    ((max 0 (Rat.roundDown d (f * (log10Mid N - log10Err N) / 4)) : ℚ) : ℝ) ≤
        f * Real.log 10 / 4 ∧
      (f : ℝ) * Real.log 10 / 4 ≤ (Rat.roundUp d (f * (log10Mid N + log10Err N) / 4) : ℚ) := by
  have hd' : (0 : ℚ) < d := Nat.cast_pos.mpr hd
  have hL := abs_le.1 (abs_log_ten_sub_le N)
  have hlog : 0 < Real.log 10 := Real.log_pos (by norm_num)
  refine ⟨?_, by cast_nlinarith only [hf0, hL.2,
    Rat.le_roundUp hd' (f * (log10Mid N + log10Err N) / 4)]⟩
  push_cast
  exact max_le (by cast_nlinarith only [hf0, hlog])
    (by cast_nlinarith only [hf0, hL.1, Rat.roundDown_le hd' (f * (log10Mid N - log10Err N) / 4)])

/-- The lower end of `dbMagnitude`: the Taylor sum at `ul ≤ u` is below `e^u`, and rounding
down, the fourth power and the factor `10^n` keep the order. -/
private theorem lower_le_exp {d N : ℕ} (hd : 0 < d) {n : ℤ} {ul : ℚ} {u : ℝ} (hul0 : 0 ≤ ul)
    (hul : (ul : ℝ) ≤ u) :
    ((Rat.roundDown d ((10 : ℚ) ^ n * Rat.roundDown d (expSum ul N) ^ 4) : ℚ) : ℝ) ≤
      (10 : ℝ) ^ n * Real.exp u ^ 4 := by
  have hd' : (0 : ℚ) < d := Nat.cast_pos.mpr hd
  have hsum0 : (0 : ℚ) ≤ expSum ul N := by
    rw [← Rat.cast_nonneg (K := ℝ), cast_expSum]
    exact Finset.sum_nonneg fun _ _ => div_nonneg (pow_nonneg (by exact_mod_cast hul0) _)
      (by positivity)
  have hlo : ((Rat.roundDown d (expSum ul N) : ℚ) : ℝ) ≤ Real.exp u :=
    (by exact_mod_cast Rat.roundDown_le hd' _ : _ ≤ ((expSum ul N : ℚ) : ℝ)).trans <|
      cast_expSum ul N ▸ (Real.sum_le_exp_of_nonneg (by exact_mod_cast hul0) _).trans
        (Real.exp_le_exp.2 hul)
  refine le_trans ((Rat.cast_le (K := ℝ)).2 (Rat.roundDown_le hd' _)) ?_
  push_cast
  gcongr
  exact_mod_cast roundDown_nonneg (d := d) hsum0

/-- The upper end of `dbMagnitude`: `e^u ≤ e^{uh} ≤ expUpper N uh` for `u ≤ uh ≤ 1` and `N > 0`,
and rounding up, the fourth power and the factor `10^n` keep the order. -/
private theorem exp_le_upper {d N : ℕ} (hd : 0 < d) (hN : 0 < N) {n : ℤ} {uh : ℚ} {u : ℝ}
    (hu0 : 0 ≤ u) (huh : u ≤ uh) (hu1 : uh ≤ 1) :
    (10 : ℝ) ^ n * Real.exp u ^ 4 ≤
      ((Rat.roundUp d ((10 : ℚ) ^ n * Rat.roundUp d (expUpper N uh) ^ 4) : ℚ) : ℝ) := by
  have hd' : (0 : ℚ) < d := Nat.cast_pos.mpr hd
  have hup : Real.exp u ≤ ((Rat.roundUp d (expUpper N uh) : ℚ) : ℝ) := by
    refine (Real.exp_le_exp.2 huh).trans ((Real.exp_bound' (hu0.trans huh)
      (by exact_mod_cast hu1) hN).trans ?_)
    simpa only [expUpper, Rat.cast_add, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast,
      Rat.cast_one, cast_expSum] using (Rat.cast_le (K := ℝ)).2 (Rat.le_roundUp hd' (expUpper N uh))
  refine le_trans ?_ ((Rat.cast_le (K := ℝ)).2 (Rat.le_roundUp hd' _))
  push_cast
  gcongr

/-- **`10^{a/20}` lies in its magnitude enclosure.** With `a / 20 = n + f`,
`10^{a/20} = 10^n (e^u)^4` for `u = f log 10 / 4`; the ends are `lower_le_exp` and
`exp_le_upper`, or `10^n ≤ 10^{a/20} ≤ 10^{n+1}` under the guard. -/
theorem dbMagnitude_mem (p : Precision) (a : ℚ) :
    ((dbMagnitude p a).lo : ℝ) ≤ (10 : ℝ) ^ ((a : ℝ) / 20) ∧
      (10 : ℝ) ^ ((a : ℝ) / 20) ≤ (dbMagnitude p a).hi := by
  simp only [dbMagnitude]
  split_ifs with hu
  · have hf0 : (0 : ℚ) ≤ a / 20 - ⌊a / 20⌋ := sub_nonneg.2 (Int.floor_le _)
    obtain ⟨hul, huh⟩ := log_ten_quarter_mem (N := p.terms) p.scale_pos hf0
    have hexp : (10 : ℝ) ^ ((a : ℝ) / 20) = (10 : ℝ) ^ (⌊a / 20⌋ : ℤ) *
        Real.exp (((a / 20 - ⌊a / 20⌋ : ℚ) : ℝ) * Real.log 10 / 4) ^ 4 := by real_log
    have hu0 : (0 : ℝ) ≤ ((a / 20 - ⌊a / 20⌋ : ℚ) : ℝ) * Real.log 10 / 4 :=
      div_nonneg (mul_nonneg (by exact_mod_cast hf0) (Real.log_pos (by norm_num)).le)
        (by norm_num)
    rw [hexp]
    exact ⟨lower_le_exp p.scale_pos (le_max_left _ _) hul,
      exp_le_upper p.scale_pos p.terms_pos hu0 huh hu⟩
  · push_cast
    simp only [← Real.rpow_intCast]
    exact ⟨Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by cast_linarith only [Int.floor_le (a / 20)]),
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by cast_linarith only [Int.lt_floor_add_one (a / 20)])⟩

/-! ### Entries -/

/-- **The `MA` disk** of magnitude `a` and angle `b` degrees. -/
@[expose] def maDisk (p : Precision) (a b : ℚ) : RatDisk :=
  ⟨a • (angleDisk p b).center, |a| * (angleDisk p b).radius⟩

/-- **The `MA` disk contains `a e^{i b π / 180}`.** -/
theorem maDisk_contains (p : Precision) (a b : ℚ) :
    (maDisk p a b).Contains ((a : ℂ) * cexp ((((b : ℝ) * Real.pi / 180 : ℝ)) * I)) := by
  simpa only [RatDisk.Contains, maDisk, map_smul, Rat.smul_def, ← mul_sub, norm_mul,
    Complex.norm_ratCast, Rat.cast_mul, Rat.cast_abs] using
    mul_le_mul_of_nonneg_left (angleDisk_contains p b) (abs_nonneg (a : ℝ))

/-- **The `DB` disk** of `a` dB and angle `b` degrees. -/
@[expose] def dbDisk (p : Precision) (a b : ℚ) : RatDisk :=
  let m := dbMagnitude p a
  ⟨((m.lo + m.hi) / 2) • (angleDisk p b).center,
    (m.hi - m.lo) / 2 + |(m.lo + m.hi) / 2| * (angleDisk p b).radius⟩

/-- **The `DB` disk contains `10^{a/20} e^{i b π / 180}`.** -/
theorem dbDisk_contains (p : Precision) (a b : ℚ) :
    (dbDisk p a b).Contains
      ((((10 : ℝ) ^ ((a : ℝ) / 20) : ℝ) : ℂ) * cexp ((((b : ℝ) * Real.pi / 180 : ℝ)) * I)) := by
  have hm := dbMagnitude_mem p a
  set e := cexp ((((b : ℝ) * Real.pi / 180 : ℝ)) * I)
  simp only [RatDisk.Contains, dbDisk]
  rw [map_smul, Rat.smul_def]
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (((((dbMagnitude p a).lo + (dbMagnitude p a).hi) / 2 : ℚ) : ℂ) * e) _).trans ?_
  rw [← sub_mul, ← mul_sub, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    ← Complex.ofReal_ratCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_real, Real.norm_eq_abs]
  have h1 : |(10 : ℝ) ^ ((a : ℝ) / 20) - (((dbMagnitude p a).lo + (dbMagnitude p a).hi) / 2 : ℚ)| ≤
      (((dbMagnitude p a).hi - (dbMagnitude p a).lo) / 2 : ℚ) :=
    abs_le.2 ⟨by cast_linarith only [hm.1, hm.2], by cast_linarith only [hm.1, hm.2]⟩
  have h2 := mul_le_mul_of_nonneg_left (angleDisk_contains p b)
    (abs_nonneg ((((dbMagnitude p a).lo + (dbMagnitude p a).hi) / 2 : ℚ) : ℝ))
  dsimp only [e]
  cast_linarith only [h1, h2]

end Cslib.Electrical
