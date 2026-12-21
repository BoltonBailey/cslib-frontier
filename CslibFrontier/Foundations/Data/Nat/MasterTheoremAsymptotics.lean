/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Nat.MasterTheorem
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Data.Nat.LogTwoRpow
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# The master theorem in asymptotic form

This module converts the explicit bounds of `CslibFrontier.Foundations.Data.Nat.MasterTheorem` into
real powers and Mathlib's `Asymptotics.IsBigO` and `Asymptotics.IsTheta`.

For upper bounds `Cslib.ForMathlib.Nat.DivideConquerBound T a b n₀ T₀ f` with `b ≥ 2`:

* `a > b ^ d` with `f n = c n ^ d`:
  `T n ≤ (T₀ + c n₀ ^ d b ^ d / (a - b ^ d)) a n ^ log_b a` for `n₀ ≥ 1` and `n ≠ 0`, and
  `T = O(n ^ log_b a)` for any `n₀`.
* `a = b ^ d` with `f n = c n ^ d`: `T = O(n ^ d log n)`.
* `a < b ^ d` with `f n = c n ^ d`: `T = O(n ^ d)`.
* General case 3 (regularity condition): if `f` is monotone, not identically zero, and satisfies
  `a f(⌊n/b⌋) ≤ c f(n)` for some `c < 1` and all sufficiently large `n`, then `T = O(f)`
  (`Cslib.ForMathlib.Nat.DivideConquerBound.isBigO_of_regular`). Under monotonicity and
  `∃ N, 0 < f N`, regularity already implies `f(n) = Ω(n ^ (log_b a + log_b (1 / c)))`, so no
  separate polynomial-growth hypothesis is needed.

For lower bounds `Cslib.ForMathlib.Nat.DivideConquerLower` and matching recurrences
`Cslib.ForMathlib.Nat.DivideConquerEq`, this module proves the dual `Ω` bounds (`rpow_isBigO`,
`pow_mul_log_isBigO`, `isBigO_self`) and matching `Θ` bounds across all three cases:

* Case 1 (`a > b ^ d`, `1 ≤ Tmin`, `b ≤ n₀ + 1`): `T = Θ(n ^ log_b a)` (`isTheta_rpow`).
* Case 2 (`a = b ^ d`, `1 ≤ c`): `T = Θ(n ^ d log n)` (`isTheta_pow_mul_log`).
* Case 3 (general regularity): `T = Θ(f)` (`isTheta_of_regular`), with polynomial specialization
  `T = Θ(n ^ d)` (`isTheta_pow`).

This complements Mathlib's `Mathlib.Computability.AkraBazzi`: Akra–Bazzi proves a more general `Θ`
bound for real-valued recurrences with smooth, polynomially growing driving functions, whereas the
statements here work directly on integer recurrences `T : ℕ → ℕ` with floor/ceiling division
`n / b` and cover non-polynomial regular driving functions (such as `n log n`, `n ^ 2 log n`, or
`2 ^ n`) as well as one-sided upper and lower inequalities.

The conversions to real powers and logarithms are `Nat.pow_clog_le_mul_rpow_logb` and
`Nat.clog_le_two_mul_logb` (`CslibFrontier.Foundations.Data.Nat.LogTwoRpow`).

## Main results

* `Cslib.ForMathlib.Nat.DivideConquerBound.le_mul_rpow`: case 1 with a real power and an explicit
  constant.
* `Cslib.ForMathlib.Nat.DivideConquerBound.isBigO_rpow`,
  `Cslib.ForMathlib.Nat.DivideConquerBound.isBigO_pow_mul_log`,
  `Cslib.ForMathlib.Nat.DivideConquerBound.isBigO_pow`,
  `Cslib.ForMathlib.Nat.DivideConquerBound.isBigO_of_regular`: the three cases (including general
  regularity) as `IsBigO` statements.
* `Cslib.ForMathlib.Nat.DivideConquerLower.rpow_le_mul`,
  `Cslib.ForMathlib.Nat.DivideConquerLower.rpow_isBigO`,
  `Cslib.ForMathlib.Nat.DivideConquerLower.pow_mul_log_isBigO`,
  `Cslib.ForMathlib.Nat.DivideConquerLower.isBigO_self`: matching lower bounds across all three
  cases.
* `Cslib.ForMathlib.Nat.DivideConquerEq.isTheta_rpow`,
  `Cslib.ForMathlib.Nat.DivideConquerEq.isTheta_pow_mul_log`,
  `Cslib.ForMathlib.Nat.DivideConquerEq.isTheta_of_regular`,
  `Cslib.ForMathlib.Nat.DivideConquerEq.isTheta_pow`: matching `IsTheta` bounds across all three
  cases.

## References

* [Cormen, Leiserson, Rivest and Stein, *Introduction to Algorithms*][CLRS2009], Theorem 4.1
  (Section 4.5) and Section 4.6.2.
-/

public section

open Asymptotics Filter _root_.Nat

namespace Cslib.ForMathlib.Nat

private theorem isBigO_of_eventually_mul_le {f g : ℕ → ℝ} (D K : ℝ) (hD : 0 < D)
    (hf : ∀ᶠ n in atTop, 0 ≤ f n) (hg : ∀ᶠ n in atTop, 0 ≤ g n)
    (h : ∀ᶠ n in atTop, D * f n ≤ K * g n) : f =O[atTop] g := by
  refine IsBigO.of_bound (K / D) ?_
  filter_upwards [hf, hg, h] with n hf0 hg0 hle
  rw [Real.norm_of_nonneg hf0, Real.norm_of_nonneg hg0, div_mul_eq_mul_div, le_div_iff₀ hD]
  linarith

private theorem lt_mul_pow_log_succ {b n₀ n : ℕ} (hb : 1 < b) (hn₀ : 1 ≤ n₀) :
    n < n₀ * b ^ (Nat.log b (n / n₀) + 1) := by
  have hq : n / n₀ < b ^ (Nat.log b (n / n₀) + 1) := Nat.lt_pow_succ_log_self hb (n / n₀)
  nlinarith [Nat.mod_lt n (by omega : 0 < n₀), Nat.div_add_mod n n₀]

namespace DivideConquerBound

variable {T : ℕ → ℕ} {a b n₀ T₀ c d : ℕ}

private theorem le_of_zero {f : ℕ → ℕ} (h : DivideConquerBound T 0 b n₀ T₀ f)
    {n : ℕ} (hn : n₀ < n) : T n ≤ f n := by
  obtain ⟨S, hS⟩ := h.exists_mono_threshold (n₁ := max n₀ ((n + b - 1) / b)) (le_max_left _ _)
  simpa only [zero_mul, zero_add] using
    h.step n hn S fun r hr => hS.base r (hr.trans (le_max_right _ _))

/-- **Master theorem, case 1**, with a real power: if `b ^ d < a` and `n ≠ 0`, then
`T n ≤ (T₀ + c n₀ ^ d b ^ d / (a - b ^ d)) a n ^ log_b a`. -/
theorem le_mul_rpow (h : DivideConquerBound T a b n₀ T₀ fun n => c * n ^ d)
    (hb : 1 < b) (hn₀ : 1 ≤ n₀) (hlt : b ^ d < a) {n : ℕ} (hn : n ≠ 0) :
    (T n : ℝ) ≤ (T₀ + c * n₀ ^ d * b ^ d / (a - b ^ d)) * a * (n : ℝ) ^ Real.logb b a := by
  have ha : 1 ≤ a := (Nat.one_le_pow d b (by omega)).trans hlt.le
  have hpos : (0 : ℝ) < (a : ℝ) - b ^ d := sub_pos.2 (by exact_mod_cast hlt)
  have hmain : ((a : ℝ) - b ^ d) * T n ≤
      (((a : ℝ) - b ^ d) * T₀ + c * n₀ ^ d * b ^ d) * ((a ^ clog b n : ℕ) : ℝ) := by
    simpa [Nat.cast_sub hlt.le] using
      (Nat.cast_le (α := ℝ)).mpr (h.sub_mul_le_pow_clog ha hb hn₀ n)
  have hT : (T n : ℝ) ≤ (T₀ + c * n₀ ^ d * b ^ d / (a - b ^ d)) * ((a ^ clog b n : ℕ) : ℝ) := by
    refine (le_div_iff₀' hpos).mpr hmain |>.trans_eq ?_
    field_simp
  exact hT.trans <| (mul_le_mul_of_nonneg_left (pow_clog_le_mul_rpow_logb hb ha hn)
    (by positivity)).trans_eq (by ring)

/-- **Master theorem, case 1**: if `b ^ d < a`, then `T = O(n ^ log_b a)`. -/
theorem isBigO_rpow (h : DivideConquerBound T a b n₀ T₀ fun n => c * n ^ d)
    (hb : 1 < b) (hlt : b ^ d < a) :
    (fun n => (T n : ℝ)) =O[atTop] fun n => (n : ℝ) ^ Real.logb b a := by
  obtain ⟨T₁, h₁⟩ := h.exists_mono_threshold (n₁ := max n₀ 1) (le_max_left _ _)
  refine isBigO_of_eventually_mul_le 1 ((T₁ + c * (max n₀ 1) ^ d * b ^ d / (a - b ^ d)) * a)
    one_pos (Eventually.of_forall fun _ => Nat.cast_nonneg _)
    (Eventually.of_forall fun _ => by positivity) ((eventually_ge_atTop 1).mono fun n hn => ?_)
  simpa only [one_mul] using le_mul_rpow h₁ hb (le_max_right _ _) hlt (by omega)

/-- **Master theorem, case 2**: if `a = b ^ d`, then `T = O(n ^ d log n)`. -/
theorem isBigO_pow_mul_log (h : DivideConquerBound T a b n₀ T₀ fun n => c * n ^ d)
    (hb : 1 < b) (had : a = b ^ d) :
    (fun n => (T n : ℝ)) =O[atTop] fun n => (n : ℝ) ^ d * Real.log n := by
  obtain ⟨T₁, h₁⟩ := h.exists_mono_threshold (n₁ := max n₀ 1) (le_max_left _ _)
  set n₁ := max n₀ 1
  have hlogb : 0 < Real.log b := Real.log_pos (by exact_mod_cast hb)
  refine isBigO_of_eventually_mul_le (Real.log b) ((b : ℝ) ^ d * (T₁ + 2 * c * n₁ ^ d)) hlogb
    (Eventually.of_forall fun _ => Nat.cast_nonneg _)
    (Eventually.of_forall fun n => mul_nonneg (by positivity) (Real.log_natCast_nonneg n))
    ((eventually_ge_atTop b).mono fun n hn => ?_)
  have hmain : (T n : ℝ) ≤ ((b : ℝ) * n) ^ d * (T₁ + c * n₁ ^ d * (clog b n : ℝ)) := by
    exact_mod_cast h₁.le_mul_pow_mul_clog (had ▸ Nat.one_le_pow d b (by omega)) hb
      (le_max_right _ _) had (by omega : n ≠ 0)
  have hlog_le : Real.log b ≤ Real.log n := Real.log_le_log (by positivity) (by exact_mod_cast hn)
  have hclog : Real.log b * (clog b n : ℝ) ≤ 2 * Real.log n := by
    have := mul_le_mul_of_nonneg_left (clog_le_two_mul_logb hb hn) hlogb.le
    rwa [Real.logb, mul_left_comm, mul_div_cancel₀ _ hlogb.ne'] at this
  have hinner : Real.log b * (T₁ + c * n₁ ^ d * (clog b n : ℝ)) ≤
      (T₁ + 2 * c * n₁ ^ d) * Real.log n := by
    nlinarith [mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg T₁),
      mul_le_mul_of_nonneg_left hclog (by positivity : (0 : ℝ) ≤ c * n₁ ^ d)]
  have hmul := mul_le_mul_of_nonneg_left hmain hlogb.le
  calc Real.log b * (T n : ℝ)
      ≤ ((b : ℝ) * n) ^ d * (Real.log b * (T₁ + c * n₁ ^ d * (clog b n : ℝ))) := by linarith
    _ ≤ ((b : ℝ) * n) ^ d * ((T₁ + 2 * c * n₁ ^ d) * Real.log n) := by gcongr
    _ = ((b : ℝ) ^ d * (T₁ + 2 * c * n₁ ^ d)) * ((n : ℝ) ^ d * Real.log n) := by rw [mul_pow]; ring

/-- **Master theorem, case 3**: if `a < b ^ d`, then `T = O(n ^ d)`. -/
theorem isBigO_pow (h : DivideConquerBound T a b n₀ T₀ fun n => c * n ^ d)
    (hb : 1 < b) (hlt : a < b ^ d) :
    (fun n => (T n : ℝ)) =O[atTop] fun n => (n : ℝ) ^ d := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · refine isBigO_of_eventually_mul_le 1 c one_pos (Eventually.of_forall fun _ => Nat.cast_nonneg _)
      (Eventually.of_forall fun _ => by positivity) ((eventually_gt_atTop n₀).mono fun n hn => ?_)
    simpa only [one_mul, Nat.cast_mul, Nat.cast_pow] using
      (Nat.cast_le (α := ℝ)).mpr (le_of_zero h hn)
  · obtain ⟨T₁, h₁⟩ := h.exists_mono_threshold (n₁ := max n₀ 1) (le_max_left _ _)
    refine isBigO_of_eventually_mul_le ((b ^ d - a : ℕ) : ℝ)
      ((((b ^ d - a) * T₁ + c * (max n₀ 1) ^ d * b ^ d : ℕ) : ℝ) * (b : ℝ) ^ d)
      (by exact_mod_cast Nat.sub_pos_of_lt hlt)
      (Eventually.of_forall fun _ => Nat.cast_nonneg _)
      (Eventually.of_forall fun _ => by positivity) ((eventually_ge_atTop 1).mono fun n hn => ?_)
    cast_linarith [show (b ^ d - a) * T n ≤
      (((b ^ d - a) * T₁ + c * (max n₀ 1) ^ d * b ^ d) * b ^ d) * n ^ d from by
      simpa only [mul_pow, mul_assoc] using
        h₁.pow_sub_mul_le_mul_pow ha hb (le_max_right _ _) (by omega : n ≠ 0)]

/-- **Master theorem, case 3 (general regularity condition)**: if `f` is monotone, not identically
zero, and satisfies `a * f (n / b) ≤ c * f n` for some `c < 1` and all sufficiently large `n`,
then `T = O(f)`. -/
theorem isBigO_of_regular {f : ℕ → ℕ} (h : DivideConquerBound T a b n₀ T₀ f)
    (hb : 1 < b) (hf : Monotone f) (hpos : ∃ N, 0 < f N) {c : ℝ} (hc : c < 1)
    (hreg : ∀ᶠ n in atTop, (a : ℝ) * (f (n / b) : ℝ) ≤ c * (f n : ℝ)) :
    (fun n => (T n : ℝ)) =O[atTop] fun n => (f n : ℝ) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact Filter.Eventually.isBigO <| (eventually_gt_atTop n₀).mono fun n hn => by
      rw [Real.norm_natCast]
      exact_mod_cast le_of_zero h hn
  · obtain ⟨N, hN⟩ := hpos
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hreg
    set M := max (max n₀ 1) (max N N₁)
    obtain ⟨T₁, h₁⟩ := h.exists_mono_threshold (n₁ := M) (by omega)
    obtain ⟨r, hcr, hr1⟩ := exists_rat_btwn (max_lt hc zero_lt_one)
    have hr0 : (0 : ℚ) < r := by exact_mod_cast (le_max_right c 0).trans_lt hcr
    have hq0 : (0 : ℝ) < r.den := Nat.cast_pos.mpr r.pos
    have hr_eq : (r : ℝ) = (r.num.natAbs : ℝ) / r.den := by
      rw [Rat.cast_def, ← Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hr0.le), Int.cast_natCast,
        Int.natAbs_natCast]
    have hpq : r.num.natAbs < r.den := by exact_mod_cast (div_lt_one hq0).mp (hr_eq ▸ hr1)
    have hreg_nat : RegularityCondition f a b M r.num.natAbs r.den := ⟨hpq, hf, fun n hn => by
      have hreal : (a : ℝ) * (f (n / b) : ℝ) ≤ ((r.num.natAbs : ℝ) / r.den) * (f n : ℝ) :=
        (hN₁ n (by omega)).trans <| hr_eq ▸ mul_le_mul_of_nonneg_right
          ((le_max_left c 0).trans hcr.le) (Nat.cast_nonneg _)
      have hmul := mul_le_mul_of_nonneg_left hreal hq0.le
      rw [← mul_assoc (r.den : ℝ) ((r.num.natAbs : ℝ) / r.den), mul_div_cancel₀ _ hq0.ne'] at hmul
      exact Nat.cast_le (α := ℝ).mp (by cast_linarith)⟩
    refine isBigO_of_eventually_mul_le (((r.den - r.num.natAbs) * f (M + 1) : ℕ) : ℝ)
      (((r.den - r.num.natAbs) * a ^ 2 * T₁ +
        (r.den - r.num.natAbs + a * r.den) * f (M + 1) : ℕ) : ℝ)
      (by exact_mod_cast Nat.mul_pos (Nat.sub_pos_of_lt hpq) (hN.trans_le (hf (by omega))))
      (Eventually.of_forall fun _ => Nat.cast_nonneg _)
      (Eventually.of_forall fun _ => Nat.cast_nonneg _)
      ((eventually_gt_atTop M).mono fun n hn => ?_)
    exact_mod_cast h₁.sub_mul_le_of_regular hreg_nat ha hb (by omega) hn

end DivideConquerBound

namespace DivideConquerLower

variable {T f : ℕ → ℕ} {a b n₀ T₀ c d : ℕ}

/-- **Master theorem lower bound, case 1**, with a real power: for `n₀ ≤ n`,
`T₀ * n ^ log_b a ≤ n₀ ^ log_b a * a * T n`. -/
theorem rpow_le_mul (h : DivideConquerLower T a b n₀ T₀ f)
    (ha : 1 ≤ a) (hb : 1 < b) (hnb : b ≤ n₀ + 1) {n : ℕ} (hn : n₀ ≤ n) :
    (T₀ : ℝ) * (n : ℝ) ^ Real.logb b a ≤ (n₀ : ℝ) ^ Real.logb b a * a * (T n : ℝ) := by
  have hn₀ : 1 ≤ n₀ := by omega
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hn0 : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
  have hn' : (0 : ℝ) < n := by exact_mod_cast (hn₀.trans hn)
  have hrpow : (n : ℝ) ^ Real.logb b a ≤
      (n₀ : ℝ) ^ Real.logb b a * (a * (a : ℝ) ^ Nat.log b (n / n₀)) := by
    real_log [Real.logb,
      show (n : ℝ) ≤ (n₀ : ℝ) * (b : ℝ) ^ (Nat.log b (n / n₀) + 1) by
        exact_mod_cast (lt_mul_pow_log_succ hb hn₀).le]
  have hT : (a : ℝ) ^ Nat.log b (n / n₀) * T₀ ≤ (T n : ℝ) := by
    exact_mod_cast h.pow_log_mul_le ha hb hnb hn
  calc (T₀ : ℝ) * (n : ℝ) ^ Real.logb b a
      ≤ (T₀ : ℝ) * ((n₀ : ℝ) ^ Real.logb b a * (a * (a : ℝ) ^ Nat.log b (n / n₀))) := by gcongr
    _ = (n₀ : ℝ) ^ Real.logb b a * a * ((a : ℝ) ^ Nat.log b (n / n₀) * T₀) := by ring
    _ ≤ (n₀ : ℝ) ^ Real.logb b a * a * (T n : ℝ) := by gcongr

/-- **Master theorem lower bound, case 1**: `T = Ω(n ^ log_b a)`. -/
theorem rpow_isBigO (h : DivideConquerLower T a b n₀ T₀ f)
    (ha : 1 ≤ a) (hb : 1 < b) (hnb : b ≤ n₀ + 1) (hT₀ : 1 ≤ T₀) :
    (fun n : ℕ => (n : ℝ) ^ Real.logb b a) =O[atTop] fun n => (T n : ℝ) :=
  isBigO_of_eventually_mul_le T₀ ((n₀ : ℝ) ^ Real.logb b a * a) (by positivity)
    (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall fun _ => Nat.cast_nonneg _)
    ((eventually_ge_atTop n₀).mono fun _ hn => rpow_le_mul h ha hb hnb hn)

/-- **Master theorem lower bound, case 2**: if `a = b ^ d` and `1 ≤ c`, then
`T = Ω(n ^ d log n)`. -/
theorem pow_mul_log_isBigO (h : DivideConquerLower T a b n₀ T₀ fun n => c * n ^ d)
    (hb : 1 < b) (hn₀ : 1 ≤ n₀) (hc : 1 ≤ c) (had : a = b ^ d) :
    (fun n : ℕ => (n : ℝ) ^ d * Real.log n) =O[atTop] fun n => (T n : ℝ) := by
  have hlogb : 0 < Real.log b := Real.log_pos (by exact_mod_cast hb)
  refine isBigO_of_eventually_mul_le c (3 * (b : ℝ) ^ d * Real.log b) (by positivity)
    (Eventually.of_forall fun n => mul_nonneg (by positivity) (Real.log_natCast_nonneg n))
    (Eventually.of_forall fun _ => Nat.cast_nonneg _)
    ((eventually_ge_atTop (n₀ ^ 2 * b)).mono fun n hn => ?_)
  set k := Nat.log b (n / n₀)
  have hdiv_ge : n₀ * b ≤ n / n₀ := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
  have hn₀_lt_bk : n₀ < b ^ k := Nat.lt_of_mul_lt_mul_right
    (hdiv_ge.trans_lt (pow_succ b k ▸ Nat.lt_pow_succ_log_self hb (n / n₀)))
  have hk_pos : 1 ≤ k := Nat.log_pos hb ((Nat.le_mul_of_pos_left b hn₀).trans hdiv_ge)
  have hn_lt_step : n < n₀ * b ^ (k + 1) := lt_mul_pow_log_succ hb hn₀
  have hn_le_b3k : n ≤ b ^ (3 * k) :=
    calc n ≤ b ^ k * b ^ (k + 1) := hn_lt_step.le.trans (Nat.mul_le_mul_right _ hn₀_lt_bk.le)
      _ = b ^ (2 * k + 1) := by rw [← pow_add, show k + (k + 1) = 2 * k + 1 by omega]
      _ ≤ b ^ (3 * k) := Nat.pow_le_pow_right (by omega) (by omega)
  have hlog_le : Real.log n ≤ 3 * Real.log b * k := by
    have hnpos : (0 : ℝ) < n := by
      exact_mod_cast (Nat.mul_pos (Nat.pow_pos hn₀) (by omega)).trans_le hn
    simpa [Real.log_pow, mul_assoc, mul_comm, mul_left_comm] using
      Real.log_le_log hnpos (by exact_mod_cast hn_le_b3k : (n : ℝ) ≤ (b : ℝ) ^ (3 * k))
  have hT : (c : ℝ) * k * ((n₀ * b ^ k : ℕ) : ℝ) ^ d ≤ (T n : ℝ) := by
    exact_mod_cast h.mul_pow_mul_le hb hn₀ had k n <|
      (Nat.mul_le_mul_left n₀ (Nat.pow_log_le_self b
        ((Nat.mul_pos hn₀ (by omega)).trans_le hdiv_ge).ne')).trans (Nat.mul_div_le n n₀)
  have hnd : (n : ℝ) ^ d ≤ (b : ℝ) ^ d * ((n₀ * b ^ k : ℕ) : ℝ) ^ d := by
    exact_mod_cast (Nat.pow_le_pow_left
      (hn_lt_step.le.trans_eq (by ring)) d).trans_eq (mul_pow b _ d)
  calc (c : ℝ) * ((n : ℝ) ^ d * Real.log n)
      ≤ (c : ℝ) * (((b : ℝ) ^ d * ((n₀ * b ^ k : ℕ) : ℝ) ^ d) * (3 * Real.log b * k)) := by gcongr
    _ = 3 * (b : ℝ) ^ d * Real.log b * ((c : ℝ) * k * ((n₀ * b ^ k : ℕ) : ℝ) ^ d) := by ring
    _ ≤ 3 * (b : ℝ) ^ d * Real.log b * (T n : ℝ) := by gcongr

/-- **Master theorem lower bound, case 3**: `T = Ω(f)`. -/
theorem isBigO_self (h : DivideConquerLower T a b n₀ T₀ f) :
    (fun n => (f n : ℝ)) =O[atTop] fun n => (T n : ℝ) :=
  Filter.Eventually.isBigO <| (eventually_gt_atTop n₀).mono fun n hn => by
    rw [Real.norm_natCast]; exact_mod_cast h.le_of_lt hn

end DivideConquerLower

namespace DivideConquerEq

open DivideConquerBound DivideConquerLower

variable {T f : ℕ → ℕ} {a b n₀ Tmin Tmax c d : ℕ}

/-- **Master theorem, case 1 (`Θ` form)**: if `b ^ d < a`, `b ≤ n₀ + 1`, and `1 ≤ Tmin`, then
`T = Θ(n ^ log_b a)`. -/
theorem isTheta_rpow (h : DivideConquerEq T a b n₀ Tmin Tmax fun n => c * n ^ d)
    (hb : 1 < b) (hnb : b ≤ n₀ + 1) (hTmin : 1 ≤ Tmin) (hlt : b ^ d < a) :
    (fun n => (T n : ℝ)) =Θ[atTop] fun n => (n : ℝ) ^ Real.logb b a :=
  ⟨isBigO_rpow h.upper hb hlt,
    rpow_isBigO h.lower ((Nat.one_le_pow d b (by omega)).trans hlt.le) hb hnb hTmin⟩

/-- **Master theorem, case 2 (`Θ` form)**: if `a = b ^ d` and `1 ≤ c`, then
`T = Θ(n ^ d log n)`. -/
theorem isTheta_pow_mul_log (h : DivideConquerEq T a b n₀ Tmin Tmax fun n => c * n ^ d)
    (hb : 1 < b) (hn₀ : 1 ≤ n₀) (hc : 1 ≤ c) (had : a = b ^ d) :
    (fun n => (T n : ℝ)) =Θ[atTop] fun n => (n : ℝ) ^ d * Real.log n :=
  ⟨isBigO_pow_mul_log h.upper hb had, pow_mul_log_isBigO h.lower hb hn₀ hc had⟩

/-- **Master theorem, case 3 (`Θ` form, general regularity condition)**: if `f` is monotone, not
identically zero, and satisfies `a * f (n / b) ≤ c * f n` for some `c < 1` and all sufficiently
large `n`, then `T = Θ(f)`. -/
theorem isTheta_of_regular (h : DivideConquerEq T a b n₀ Tmin Tmax f)
    (hb : 1 < b) (hf : Monotone f) (hpos : ∃ N, 0 < f N) {c : ℝ} (hc : c < 1)
    (hreg : ∀ᶠ n in atTop, (a : ℝ) * (f (n / b) : ℝ) ≤ c * (f n : ℝ)) :
    (fun n => (T n : ℝ)) =Θ[atTop] fun n => (f n : ℝ) :=
  ⟨isBigO_of_regular h.upper hb hf hpos hc hreg, isBigO_self h.lower⟩

/-- **Master theorem, case 3 (`Θ` form, polynomial driving term)**: if `a < b ^ d` and `1 ≤ c`,
then `T = Θ(n ^ d)`. -/
theorem isTheta_pow (h : DivideConquerEq T a b n₀ Tmin Tmax fun n => c * n ^ d)
    (hb : 1 < b) (hc : 1 ≤ c) (hlt : a < b ^ d) :
    (fun n => (T n : ℝ)) =Θ[atTop] fun n => (n : ℝ) ^ d :=
  ⟨isBigO_pow h.upper hb hlt,
    (isBigO_const_mul_left_iff (by positivity : (c : ℝ) ≠ 0)).mp
      (by simpa only [Nat.cast_mul, Nat.cast_pow] using isBigO_self h.lower)⟩

end DivideConquerEq

end Cslib.ForMathlib.Nat
