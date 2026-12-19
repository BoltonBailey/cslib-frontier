/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Stages

/-!
# Exponential growth scales and asymptotic order calculus

Provides a lightweight asymptotic calculus on base-`2` exponential scales
`Cslib.Polyhedra.Hirsch.Layer.Growth.E r x = exp (r * log 2 * x)` used to calibrate the parameter
dials of [OpenAI2026Hirsch]. Defines the eventual dominance predicate
`Cslib.Polyhedra.Hirsch.Layer.Growth.Order`, proves algebraic closure rules under sums, products,
powers, and polynomial factors, and builds exponentially spaced screening thresholds
`Cslib.Polyhedra.Hirsch.Layer.Growth.thresholds`.

## Main definitions

* `Cslib.Polyhedra.Hirsch.Layer.Growth.E`: exponential scale `exp ((r : ℝ) * Real.log 2 * x)`.
* `Cslib.Polyhedra.Hirsch.Layer.Growth.Order`: eventual bound `|f r| ≤ c * E r x` as `r → ∞`.
* `Cslib.Polyhedra.Hirsch.Layer.Growth.thresholds`: `Thresholds K` with triply-spaced exponents
  `E r (-F * 3 ^ (K - j))`.

## Main results

* `Cslib.Polyhedra.Hirsch.Layer.Growth.pos`, `Cslib.Polyhedra.Hirsch.Layer.Growth.zero`,
  `Cslib.Polyhedra.Hirsch.Layer.Growth.one`, `Cslib.Polyhedra.Hirsch.Layer.Growth.mul`,
  `Cslib.Polyhedra.Hirsch.Layer.Growth.pow`, `Cslib.Polyhedra.Hirsch.Layer.Growth.nat`,
  `Cslib.Polyhedra.Hirsch.Layer.Growth.mono`, `Cslib.Polyhedra.Hirsch.Layer.Growth.le_one`,
  `Cslib.Polyhedra.Hirsch.Layer.Growth.dominates`: algebraic identities, monotonicity, and eventual
  dominance for `E`.
* `Cslib.Polyhedra.Hirsch.Layer.Growth.Order.base`,
  `Cslib.Polyhedra.Hirsch.Layer.Growth.Order.const`,
  `Cslib.Polyhedra.Hirsch.Layer.Growth.Order.up`,
  `Cslib.Polyhedra.Hirsch.Layer.Growth.Order.prod`,
  `Cslib.Polyhedra.Hirsch.Layer.Growth.Order.scale`,
  `Cslib.Polyhedra.Hirsch.Layer.Growth.Order.add`,
  `Cslib.Polyhedra.Hirsch.Layer.Growth.Order.power`,
  `Cslib.Polyhedra.Hirsch.Layer.Growth.Order.lt`,
  `Cslib.Polyhedra.Hirsch.Layer.Growth.Order.identity`: closure properties and strict asymptotic
  comparison for `Order`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Growth` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Filter

namespace Cslib.Polyhedra.Hirsch.Layer.Growth

/-- Exponential scale `exp ((r : ℝ) * Real.log 2 * x)` representing `2 ^ (r * x)`. -/
def E (r : ℕ) (x : ℝ) := Real.exp ((r : ℝ) * Real.log 2 * x)

/-- The exponential scale `E r x` is strictly positive. -/
theorem pos (r : ℕ) (x : ℝ) : 0 < E r x := Real.exp_pos _

/-- Evaluating `E r` at exponent `0` yields `1`. -/
theorem zero (r : ℕ) : E r 0 = 1 := by simp [E]

/-- Evaluating `E r` at exponent `1` yields `(2 : ℝ) ^ r`. -/
theorem one (r : ℕ) : E r 1 = (2 : ℝ) ^ r := by
  rw [E, mul_one, Real.exp_natCast_mul, Real.exp_log (by norm_num)]

/-- Product law `E r x * E r y = E r (x + y)`. -/
theorem mul (r : ℕ) (x y : ℝ) : E r x * E r y = E r (x + y) := by
  unfold E
  rw [← Real.exp_add, mul_add]

/-- Power law `E r x ^ k = E r (x * k)`. -/
theorem pow (r : ℕ) (x : ℝ) (k : ℕ) : E r x ^ k = E r (x * k) := by
  unfold E
  rw [← Real.exp_natCast_mul]
  congr 1
  ring

/-- Real cast of `((2 ^ r) ^ k : ℕ)` equals `E r k`. -/
theorem nat (r k : ℕ) : (((2 ^ r) ^ k : ℕ) : ℝ) = E r k := by
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← one, pow, one_mul]

/-- `E r x` is monotone in the exponent `x`. -/
theorem mono (r : ℕ) {x y : ℝ} (h : x ≤ y) : E r x ≤ E r y := by
  unfold E
  gcongr

/-- For nonpositive exponent `x ≤ 0`, `E r x ≤ 1`. -/
theorem le_one (r : ℕ) {x : ℝ} (h : x ≤ 0) : E r x ≤ 1 := (mono r h).trans_eq (zero r)

/-- Whenever `x < y`, `E r y` eventually exceeds `c * E r x` for any constant `c`. -/
theorem dominates {x y : ℝ} (h : x < y) (c : ℝ) :
    ∀ᶠ r : ℕ in atTop, c * E r x < E r y := by
  have logpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have gt : 1 < Real.exp (Real.log 2 * (y - x)) :=
    Real.one_lt_exp_iff.mpr (mul_pos logpos (sub_pos.mpr h))
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt gt).eventually (eventually_gt_atTop c)] with r
    hr
  rw [← Real.exp_natCast_mul, ← mul_assoc] at hr
  exact (mul_lt_mul_of_pos_right hr (pos r x)).trans_eq
    ((mul r (y - x) x).trans (by rw [sub_add_cancel]))

/-- Big-O growth bound: there exists `c > 0` with `|f r| ≤ c * E r x` eventually as `r → ∞`. -/
def Order (f : ℕ → ℝ) (x : ℝ) := ∃ c : ℝ, 0 < c ∧ ∀ᶠ r in atTop, |f r| ≤ c * E r x

namespace Order

variable {f g : ℕ → ℝ} {x y : ℝ}

/-- The exponential scale `fun r => E r x` has growth order `x`. -/
theorem base (x : ℝ) : Order (fun r => E r x) x :=
  ⟨1, one_pos, Eventually.of_forall (fun r => by simp [abs_of_pos (pos r x)])⟩

/-- Every constant sequence has growth order `0`. -/
theorem const (c : ℝ) : Order (fun _ => c) 0 :=
  ⟨|c|+1, by positivity, Eventually.of_forall (fun r => by simp [zero])⟩

/-- Weakens a growth order from `x` to any larger exponent `y ≥ x`. -/
theorem up (h : Order f x) (hh : x ≤ y) : Order f y := by
  obtain ⟨c, hc, h⟩ := h
  exact ⟨c, hc, h.mono fun r hr => hr.trans (mul_le_mul_of_nonneg_left (mono r hh) hc.le)⟩

/-- Pointwise product of sequences of orders `x` and `y` has growth order `x + y`. -/
theorem prod (h : Order f x) (hh : Order g y) : Order (fun r => f r * g r) (x + y) := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨d, hd, hh⟩ := hh
  refine ⟨c * d, mul_pos hc hd, ?_⟩
  filter_upwards [h, hh] with r hr hr'
  rw [abs_mul, ← mul, mul_mul_mul_comm]
  exact mul_le_mul hr hr' (abs_nonneg _) (mul_nonneg hc.le (pos r x).le)

/-- Multiplying a sequence of order `x` by a constant preserves order `x`. -/
theorem scale (h : Order f x) (c : ℝ) : Order (fun r => c * f r) x :=
  ((const c).prod h).up (by simp)

/-- Pointwise sum of two sequences of order `x` has growth order `x`. -/
theorem add (h : Order f x) (hh : Order g x) : Order (fun r => f r + g r) x := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨d, hd, hh⟩ := hh
  refine ⟨c + d, add_pos hc hd, ?_⟩
  filter_upwards [h, hh] with r hr hr'
  rw [add_mul]
  exact (abs_add_le ..).trans (add_le_add hr hr')

/-- Taking the `k`-th power of a sequence of order `x` gives growth order `x * k`. -/
theorem power (h : Order f x) (k : ℕ) : Order (fun r => f r ^ k) (x * k) := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c ^ k, pow_pos hc _, ?_⟩
  filter_upwards [h] with r hr
  rw [abs_pow, ← pow, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hr _

/-- Any sequence of order `x` is eventually strictly smaller than `E r y` whenever `x < y`. -/
theorem lt (h : Order f x) (hh : x < y) : ∀ᶠ r : ℕ in atTop, f r < E r y := by
  obtain ⟨c, _, h⟩ := h
  filter_upwards [h, dominates hh c] with r hr hr'
  exact ((le_abs_self _).trans hr).trans_lt hr'

/-- The linear sequence `fun r => (r : ℝ)` has order `x` for every `x > 0`. -/
theorem identity (x : ℝ) (hx : 0 < x) : Order (fun r => (r : ℝ)) x := by
  have h : 0 < Real.log 2 * x := mul_pos (Real.log_pos (by norm_num)) hx
  refine ⟨(Real.log 2 * x)⁻¹, inv_pos.mpr h, Eventually.of_forall fun r => ?_⟩
  rw [abs_of_nonneg (Nat.cast_nonneg _), inv_mul_eq_div, le_div_iff₀ h]
  unfold E
  rw [mul_assoc]
  linarith [Real.add_one_le_exp ((r : ℝ) * (Real.log 2 * x))]

end Order

/-- Constructs `Thresholds K` with exponentially spaced values `E r (-F * 3 ^ (K - j))`. -/
def thresholds (K r : ℕ) (F : ℝ) (hF : 0 ≤ F) : Thresholds K where
  value j := E r (-F * 3 ^ (K - j))
  positive _ := pos ..
  mono := by
    intro i j hij
    apply mono
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hF)
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  ratio := by
    intro j hj
    rw [pow, mul]
    apply mono
    rw [show K - j = K - (j + 1) + 1 by omega, pow_succ, Nat.sub_self, pow_zero]
    have :=
      mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3) (n := K - (j + 1))) hF
    push_cast
    linarith

end Cslib.Polyhedra.Hirsch.Layer.Growth
