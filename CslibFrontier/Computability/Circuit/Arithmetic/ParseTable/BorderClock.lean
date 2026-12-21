/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.Nat.PolynomialBound
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Foundations.Analysis.Asymptotics.PowerAbsorption
import CslibFrontier.Foundations.Data.Nat.LogRpow
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Rpow

/-!
# The input reservation and clock for the border program

Section 19 of [OpenAI2026HamiltonianPermanent] uses the auxiliary size
`M = floor(2^(n^σ)) + n + w` and reserves `R = 2^ceil(n^ρ)` words with `σ < ρ`.
Every fixed polynomial in `M` fits in an arbitrarily small fraction of this reservation.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open Filter Real

/-- Rounding down the shorter clock stays within the input reservation volume. -/
theorem short_clock_le {n R : ℕ} (hn : 1 ≤ n) {b : ℝ} (hb : 0 ≤ b) :
    ⌊(R : ℝ) * (n : ℝ) ^ (1 - b)⌋₊ ≤ n * R := by
  apply Nat.floor_le_of_le
  rw [Nat.cast_mul, mul_comm (n : ℝ)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_self_of_one_le (Nat.one_le_cast.mpr hn) (sub_le_self 1 hb)) (by positivity)

/-- The square of the input reservation volume is an integer upper bound even
after rounding the larger clock up. -/
theorem large_clock_le_sq {n R : ℕ} (hn : 1 ≤ n) {b : ℝ} (hb : b ≤ 1) :
    ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊ ≤ (n * R) ^ 2 := by
  obtain rfl | hR := Nat.eq_zero_or_pos R
  · simp
  apply Nat.ceil_le.mpr
  rw [Nat.cast_pow, Nat.cast_mul, mul_comm (n : ℝ), mul_pow]
  refine mul_le_mul (le_self_pow₀ (Nat.one_le_cast.mpr hR) (by decide)) ?_
    (by positivity) (by positivity)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) (by norm_num; linarith)

/-- Each polynomial resource of the border program, including the stored advice and entry
clock, occupies at most `1/C` of the reservation for every fixed positive integer `C`. -/
theorem eventually_border_resource_le {σ ρ : ℝ} (hσ : 0 < σ) (hσρ : σ < ρ)
    {w p : ℕ → ℕ} (hw : PolynomiallyBounded w) (hp : PolynomiallyBounded p) (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * p (⌊(2 : ℝ) ^ ((n : ℝ) ^ σ)⌋₊ + n + w n) ≤
      2 ^ ⌈(n : ℝ) ^ ρ⌉₊ := by
  obtain ⟨d, hd⟩ : PolynomiallyBounded (fun M => C * p M) := by fun_prop
  obtain ⟨N, hN⟩ := eventually_atTop.1 hd
  have hsmall :=
    (show PolynomiallyBounded (fun n => n + w n) by fun_prop).eventually_le_two_pow_ceil_rpow hσ
  filter_upwards [hsmall, eventually_ge_atTop N, eventually_ge_atTop 1,
    eventually_mul_rpow_le_rpow hσρ (3 * (d : ℝ))] with n hn hnN hn1 hcomp
  let x := (n : ℝ) ^ σ
  let k := ⌈x⌉₊
  let M := ⌊(2 : ℝ) ^ x⌋₊ + n + w n
  have hx : 1 ≤ x := Real.one_le_rpow (by exact_mod_cast hn1) hσ.le
  have hfloor : ⌊(2 : ℝ) ^ x⌋₊ ≤ 2 ^ k := by
    apply (Nat.floor_le (by positivity : 0 ≤ (2 : ℝ) ^ x)).trans ?_ |> Nat.cast_le.mp
    push_cast
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
  change n + w n ≤ 2 ^ k at hn
  have hM : M ≤ 2 ^ (k + 1) := by dsimp [M]; rw [pow_succ]; omega
  apply (hN M (by dsimp [M]; omega)).trans
  apply (Nat.pow_le_pow_left hM d).trans
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have hk : (k : ℝ) < x + 1 := Nat.ceil_lt_add_one (by positivity)
  have hmul : ((k : ℝ) + 1) * d ≤ 3 * (d : ℝ) * x := by
    have := mul_le_mul_of_nonneg_right (by linarith : (k : ℝ) + 1 ≤ 3 * x)
      (Nat.cast_nonneg (α := ℝ) d)
    linarith
  exact_mod_cast (hmul.trans (hcomp.trans (Nat.le_ceil ((n : ℝ) ^ ρ))))

/-- The literal word width of the public machine is polynomial in `n` for the Section 19
reservation `R = 2^ceil(n^ρ)`. -/
theorem polynomiallyBounded_border_wordWidth {ρ : ℝ} (hρ : ρ ≤ 1) :
    PolynomiallyBounded (fun n : ℕ =>
      ⌈20 * logb 2 ((n : ℝ) * (2 : ℝ) ^ ⌈(n : ℝ) ^ ρ⌉₊)⌉₊) := by
  refine ⟨2, ?_⟩
  filter_upwards [eventually_ge_atTop 61] with n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog : logb 2 (n : ℝ) ≤ n := by
    apply (logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hn0).2
    rw [rpow_natCast]
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have hceil : ⌈(n : ℝ) ^ ρ⌉₊ ≤ n := Nat.ceil_le.mpr
    ((rpow_le_rpow_of_exponent_le hn1 hρ).trans_eq (rpow_one _))
  apply Nat.ceil_le.mpr
  rw [logb_mul hn0.ne' (by positivity), logb_pow, logb_self_eq_one (by norm_num)]
  push_cast
  have hn61 : (61 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : (⌈(n : ℝ) ^ ρ⌉₊ : ℝ) ≤ n := by exact_mod_cast hceil
  nlinarith [mul_nonneg (sub_nonneg.mpr hn61) hn0.le]

/-- Copying `O(R)` active words costs an arbitrarily small fraction of the smaller public clock
`floor(R n^(1-b))`, uniformly in the reservation. -/
theorem eventually_copy_le_short_clock {b : ℝ} (hb : b < 1) (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ R : ℕ, C * R ≤ ⌊(R : ℝ) * (n : ℝ) ^ (1 - b)⌋₊ := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hb)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (C : ℝ)] with n hn
  intro R
  apply Nat.le_floor
  push_cast
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)

/-- A polynomial description and the live ticks of a shorter-clock execution together
occupy at most twice that clock, using the actual border word width. -/
theorem eventually_short_rows_le {b σ ρ : ℝ} (hb : b < 1) (hσ : 0 < σ)
    (hσρ : σ < ρ) (hρ : ρ ≤ 1) {description : ℕ → ℕ} (hd : PolynomiallyBounded description) :
    ∀ᶠ n : ℕ in atTop,
      let R : ℕ := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
      let w := ⌈20 * logb 2 ((n : ℝ) * R)⌉₊
      let M := ⌊(2 : ℝ) ^ ((n : ℝ) ^ σ)⌋₊ + n + w
      let clock := ⌊(R : ℝ) * (n : ℝ) ^ (1 - b)⌋₊
      ∀ t ≤ clock, t + description M + 1 ≤ 2 * clock := by
  have h := eventually_border_resource_le hσ hσρ (polynomiallyBounded_border_wordWidth hρ)
    (show PolynomiallyBounded (fun x => description x + 1) by fun_prop) 1
  filter_upwards [h, eventually_copy_le_short_clock hb 1] with n hmem ht
  let R : ℕ := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
  let w := ⌈20 * logb 2 ((n : ℝ) * R)⌉₊
  let M := ⌊(2 : ℝ) ^ ((n : ℝ) ^ σ)⌋₊ + n + w
  let clock := ⌊(R : ℝ) * (n : ℝ) ^ (1 - b)⌋₊
  change ∀ t ≤ clock, t + description M + 1 ≤ 2 * clock
  have hd' : description M + 1 ≤ R := by simpa [M, w, R] using hmem
  have hc : R ≤ clock := by simpa only [one_mul] using ht R
  omega

private theorem eventually_wordWidth_le_rpow {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ n : ℕ in atTop,
      (⌈20 * logb 2 ((n : ℝ) * (2 : ℝ) ^ ⌈(n : ℝ) ^ ρ⌉₊)⌉₊ : ℝ) ≤ 61 * (n : ℝ) ^ ρ := by
  filter_upwards [Nat.eventually_mul_log_add_pow_le_rpow Nat.one_lt_two 0 1 1
    zero_lt_one hρ, eventually_ge_atTop 1] with n h hn
  let x := (n : ℝ) ^ ρ
  have hx : 1 ≤ x := one_le_rpow (by exact_mod_cast hn) hρ.le
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog : logb 2 (n : ℝ) ≤ x := by
    apply le_trans _ (by simpa [x] using h : (Nat.log 2 n : ℝ) + 1 ≤ x)
    apply (logb_le_iff_le_rpow (by norm_num) hn0).2
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, rpow_natCast]
    exact_mod_cast (Nat.lt_pow_succ_log_self Nat.one_lt_two n).le
  have hc := Nat.ceil_lt_add_one (by linarith : 0 ≤ x)
  have hl0 : 0 ≤ logb 2 (n : ℝ) := logb_nonneg (by norm_num) (by exact_mod_cast hn)
  rw [logb_mul hn0.ne' (by positivity), logb_pow, logb_self_eq_one (by norm_num), mul_one]
  change (⌈20 * (logb 2 (n : ℝ) + ⌈x⌉₊)⌉₊ : ℝ) ≤ 61 * x
  have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 20 * (logb 2 (n : ℝ) + (⌈x⌉₊ : ℝ)))
  linarith

/-- Every sufficiently small reservation exponent makes a fixed polynomial of the actual
word width fit below the chosen positive power of the input length. -/
theorem exists_word_cost_threshold {b : ℝ} (hb : 0 < b) {cost : ℕ → ℕ}
    (hcost : PolynomiallyBounded cost) : ∃ η : ℝ, 0 < η ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < η → ∀ᶠ n : ℕ in atTop,
        let R : ℕ := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
        let w := ⌈20 * logb 2 ((n : ℝ) * R)⌉₊
        (cost w : ℝ) ≤ (n : ℝ) ^ b := by
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hcost
  refine ⟨b / (d + 1 : ℝ), by positivity, fun ρ hρ hη => ?_⟩
  have hdb : ρ * d < b := by
    have := (lt_div_iff₀ (by positivity : 0 < (d + 1 : ℝ))).mp hη
    linarith
  filter_upwards [eventually_wordWidth_le_rpow hρ, eventually_ge_atTop 1,
    eventually_mul_rpow_le_rpow hdb ((c : ℝ) * 62 ^ d)] with n hw hn hcost'
  let w := ⌈20 * logb 2 ((n : ℝ) * (2 : ℝ) ^ ⌈(n : ℝ) ^ ρ⌉₊)⌉₊
  have hx : 1 ≤ (n : ℝ) ^ ρ := one_le_rpow (by exact_mod_cast hn) hρ.le
  have hw' : (w : ℝ) + 1 ≤ 62 * (n : ℝ) ^ ρ := by dsimp [w]; linarith only [hw, hx]
  have hc : (cost w : ℝ) ≤ c * (62 * (n : ℝ) ^ ρ) ^ d :=
    (by exact_mod_cast hcd w : (cost w : ℝ) ≤ c * ((w : ℝ) + 1) ^ d).trans (by gcongr)
  rw [mul_pow, ← rpow_natCast ((n : ℝ) ^ ρ), ← rpow_mul (Nat.cast_nonneg n)] at hc
  simpa only [Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc] using hc.trans (by
    simpa only [mul_assoc] using hcost')

/-- A packed graph whose bit volume grows linearly with at most twice the short clock
fits in the processor reservation, including a fixed number of extra processors. -/
theorem processors_le_of_short_volume {b : ℝ} {R n p rows cost extra : ℕ}
    (hn : 0 < n) (ht : rows ≤ 2 * ⌊(R : ℝ) * (n : ℝ) ^ (1 - b)⌋₊)
    (hc : (4 * cost : ℝ) ≤ (n : ℝ) ^ b) (he : 2 * extra ≤ R)
    (hvol : p * n ≤ rows * cost + extra * n) : p ≤ R := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : (rows : ℝ) ≤ 2 * ((R : ℝ) * (n : ℝ) ^ (1 - b)) :=
    (by exact_mod_cast ht : (rows : ℝ) ≤ 2 * (⌊(R : ℝ) * (n : ℝ) ^ (1 - b)⌋₊ : ℝ)).trans
      (by gcongr; exact Nat.floor_le (by positivity))
  have hprod := mul_le_mul hr hc (by positivity) (by positivity)
  have hpow : (n : ℝ) ^ (1 - b) * (n : ℝ) ^ b = n := by
    rw [← rpow_add hn', sub_add_cancel, rpow_one]
  have hrun : 2 * (rows : ℝ) * cost ≤ (R : ℝ) * n := by
    nlinarith only [hprod, congrArg (fun v : ℝ => (2 * R : ℝ) * v) hpow]
  have hrest := mul_le_mul_of_nonneg_right (by exact_mod_cast he : 2 * (extra : ℝ) ≤ R) hn'.le
  have hwords : (p : ℝ) * n ≤ R * n := by
    nlinarith only [hrun, hrest,
      (by exact_mod_cast hvol : (p : ℝ) * n ≤ rows * cost + extra * n)]
  exact_mod_cast (le_of_mul_le_mul_right hwords hn')

/-- Scanning `R n` records at a polynomial cost in the actual word width fits the larger
clock, together with any polynomial auxiliary work in `M`. One `ρ` works for every smaller
positive border exponent `σ` and every such auxiliary polynomial. -/
theorem exists_border_scan_large_clock {b : ℝ} (hb : 0 < b) {cost : ℕ → ℕ}
    (hcost : PolynomiallyBounded cost) : ∃ ρ : ℝ, 0 < ρ ∧ ρ < b ∧ ∀ σ : ℝ, 0 < σ → σ < ρ →
      ∀ p : ℕ → ℕ, PolynomiallyBounded p → ∀ᶠ n : ℕ in atTop,
        let R : ℕ := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
        let w := ⌈20 * logb 2 ((n : ℝ) * R)⌉₊
        let M := ⌊(2 : ℝ) ^ ((n : ℝ) ^ σ)⌋₊ + n + w
        R * n * cost w + p M ≤ ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊ := by
  obtain ⟨η, hη, cap⟩ := exists_word_cost_threshold hb
    (show PolynomiallyBounded (fun n => cost n + 1) by fun_prop)
  let ρ := min 1 (min b η) / 2
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hsmall : ρ < min 1 (min b η) := half_lt_self (by positivity)
  have hρle : ρ ≤ 1 := hsmall.le.trans (min_le_left _ _)
  have hρb : ρ < b := hsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hρη : ρ < η := hsmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ρ, hρ, hρb, fun σ hσ hs p hp => ?_⟩
  let w (n : ℕ) := ⌈20 * logb 2 ((n : ℝ) * (2 : ℝ) ^ ⌈(n : ℝ) ^ ρ⌉₊)⌉₊
  have hw : PolynomiallyBounded w := polynomiallyBounded_border_wordWidth hρle
  filter_upwards [eventually_border_resource_le hσ hs hw hp 1, eventually_ge_atTop 1,
    cap ρ hρ hρη] with n haux hn hbudget
  let R : ℕ := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
  let M := ⌊(2 : ℝ) ^ ((n : ℝ) ^ σ)⌋₊ + n + w n
  have hc : p M ≤ R := by simpa only [one_mul] using haux
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsum : (cost (w n) : ℝ) + 1 ≤ (n : ℝ) ^ b := by
    simpa only [w, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] using hbudget
  have htotal : (R * n * cost (w n) + p M : ℕ) ≤ ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊ := by
    apply (Nat.cast_le (α := ℝ)).mp
    apply le_trans _ (Nat.le_ceil _)
    push_cast
    rw [rpow_add (by linarith : 0 < (n : ℝ)), rpow_one]
    have haux' : (p M : ℝ) ≤ R := by exact_mod_cast hc
    have hRN : (R : ℝ) ≤ R * (n : ℝ) := le_mul_of_one_le_right (Nat.cast_nonneg _) hn1
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (R : ℝ) * n)
    linarith only [haux', hRN, hmul]
  simpa only [Nat.cast_pow, Nat.cast_ofNat, w, R, M] using htotal

end Cslib.Circuits.Arithmetic.ParseTable
