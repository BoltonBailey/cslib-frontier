/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.SignedDigitStream.NumExpr
public import CslibFrontier.Foundations.Analysis.SpecialFunctions.PolynomialSwitch
public import CslibFrontier.Foundations.Analysis.SpecialFunctions.RationalRamp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Functions as normalized expressions

Clipping, polynomial switches and the rational ramp, as normalized expressions with rational
constants. The argument `t` of a function is given by an expression with the value `2 ^ (-s) * t`.

## Main definitions

* `Cslib.SignedDigitStream.NumExpr.scale`: the product with a rational constant.
* `Cslib.SignedDigitStream.NumExpr.compl`: the complement `1 - x`.
* `Cslib.SignedDigitStream.NumExpr.clip`: clipping of an affine function to `[0, 1]`.
* `Cslib.SignedDigitStream.NumExpr.switch`, `Cslib.SignedDigitStream.NumExpr.coSwitch`: polynomial
  switches and their complements.
* `Cslib.SignedDigitStream.NumExpr.ramp`: the rational ramp.

## Main results

* `Cslib.SignedDigitStream.NumExpr.plain_switch`,
  `Cslib.SignedDigitStream.NumExpr.plain_coSwitch`: the switches are plain expressions.
* `Cslib.SignedDigitStream.NumExpr.valid_clip`, `Cslib.SignedDigitStream.NumExpr.eval_clip`,
  `Cslib.SignedDigitStream.NumExpr.valid_switch`, `Cslib.SignedDigitStream.NumExpr.eval_switch`,
  `Cslib.SignedDigitStream.NumExpr.valid_coSwitch`,
  `Cslib.SignedDigitStream.NumExpr.eval_coSwitch`, `Cslib.SignedDigitStream.NumExpr.valid_ramp`,
  `Cslib.SignedDigitStream.NumExpr.eval_ramp`: they are normalized, and their values.

The reciprocal in the ramp has arguments in a long interval `[c, 1]`. It is computed as a product of
the reciprocals of `octaves c` factors `max (1 / 2) (min 1 (2 ^ j * x))`, each in `[1 / 2, 1]`.
Every octave costs one clipping and one reciprocal, and the product needs no sum. A dyadic partition
of unity (a sum over the octaves of reciprocals of arguments clamped to `[1 / 4, 1]`, weighted by
differences of polynomial switches) would also be normalized, but it costs a degree-seven switch per
octave and a normalized sum over all octaves. The product has depth linear in `octaves c`, which is
`s + 14` for the correction ramp of the hierarchy.
-/

public section

namespace Cslib.SignedDigitStream.NumExpr

variable {ι : Type*} {a : ι → ℝ}

/-! ### Constants, scaling and complements -/

/-- The constant `r`. -/
private def rat (r : ℚ) : NumExpr ι :=
  if 0 ≤ r then const r.num.natAbs r.den else neg (const r.num.natAbs r.den)

private theorem eval_rat (r : ℚ) : (rat r : NumExpr ι).eval a = r := by
  have h : ((r.num.natAbs : ℕ) : ℝ) / (r.den : ℝ) = |(r : ℝ)| := by
    rw [Rat.cast_def, abs_div, Nat.abs_cast, Nat.cast_natAbs, Int.cast_abs]
  rw [rat]
  split_ifs with hr
  · rw [eval, h, abs_of_nonneg (by exact_mod_cast hr)]
  · rw [eval, eval, h, abs_of_neg (by exact_mod_cast not_le.1 hr), neg_neg]

private theorem valid_rat {r : ℚ} (hr : |r| ≤ 1) : (rat r : NumExpr ι).Valid a := by
  have h : r.num.natAbs ≤ r.den := by
    have hd : (0 : ℚ) < r.den := by exact_mod_cast r.den_pos
    have h₁ : ((r.num.natAbs : ℕ) : ℚ) ≤ r.den := by
      rw [Nat.cast_natAbs, Int.cast_abs, ← Rat.mul_den_eq_num, abs_mul, abs_of_pos hd]
      exact mul_le_of_le_one_left hd.le hr
    exact_mod_cast h₁
  rw [rat]
  split_ifs <;> exact ⟨h, r.den_pos⟩

/-- The exponent of a power of two that is at least `|c|`. -/
private def scaleExp (c : ℚ) : ℕ := Nat.clog 2 ⌈|c|⌉₊

/-- The product with a rational constant `c`. It is normalized if `x` is and the value is in
`[-1, 1]` (`valid_scale`). -/
def scale (c : ℚ) (x : NumExpr ι) : NumExpr ι :=
  add (scaleExp c + 1) 1 (mul (rat (c / 2 ^ scaleExp c)) x) (rat 0)

theorem eval_scale (c : ℚ) (x : NumExpr ι) : (scale c x).eval a = c * x.eval a := by
  simp only [scale, eval, eval_rat]
  push_cast
  field_simp
  ring

theorem valid_scale {c : ℚ} {x : NumExpr ι} (hx : x.Valid a) (h : |c * x.eval a| ≤ 1) :
    (scale c x).Valid a := by
  refine ⟨⟨valid_rat ?_, hx⟩, valid_rat (by norm_num), le_rfl, ?_⟩
  · rw [abs_div, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ scaleExp c), div_le_one (by positivity)]
    exact (Nat.le_ceil |c|).trans (mod_cast Nat.le_pow_clog (b := 2) one_lt_two ⌈|c|⌉₊)
  · change |(scale c x).eval a| ≤ 1
    rwa [eval_scale]

/-- Rescaling from the unit `2 ^ s` to the unit `2 ^ c`: if `2 ^ s` times the value of `x` is a
number `v` with `2 * |v| ≤ 2 ^ c`, then `x` scaled by `2 ^ s / 2 ^ c` is normalized, at most `1 / 2`
in absolute value, and `2 ^ c` times its value is `v`. -/
theorem scale_two_pow_spec {x : NumExpr ι} (hx : x.Valid a) {s c : ℕ} {v : ℝ}
    (hv : (2 : ℝ) ^ s * x.eval a = v) (hc : 2 * |v| ≤ 2 ^ c) :
    (scale (2 ^ s / 2 ^ c) x).Valid a ∧ |(scale (2 ^ s / 2 ^ c) x).eval a| ≤ 1 / 2 ∧
      (2 : ℝ) ^ c * (scale (2 ^ s / 2 ^ c) x).eval a = v := by
  have hcalc : ((2 ^ s / 2 ^ c : ℚ) : ℝ) * x.eval a = v / 2 ^ c := by
    rw [← hv]
    push_cast
    field_simp
  have hnorm : |((2 ^ s / 2 ^ c : ℚ) : ℝ) * x.eval a| ≤ 1 / 2 := by
    rw [hcalc, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ c), div_le_iff₀ (by positivity)]
    linarith
  rw [eval_scale]
  exact ⟨valid_scale hx (hnorm.trans (by norm_num)), hnorm,
    by rw [hcalc, mul_div_cancel₀ _ (by positivity)]⟩

/-- The complement `1 - x`. -/
def compl (x : NumExpr ι) : NumExpr ι := add 1 1 (rat 1) (neg x)

theorem eval_compl (x : NumExpr ι) : (compl x).eval a = 1 - x.eval a := by
  simp only [compl, eval, eval_rat]
  push_cast
  ring

theorem valid_compl {x : NumExpr ι} (hx : x.Valid a) (h : 0 ≤ x.eval a) : (compl x).Valid a := by
  refine ⟨valid_rat (by norm_num), hx, le_rfl, ?_⟩
  change |(compl x).eval a| ≤ 1
  rw [eval_compl, abs_le]
  have := (abs_le.1 (abs_eval_le_one hx)).2
  constructor <;> linarith

/-! ### Clipping -/

/-- Half of the difference to a constant. -/
private def halfSub (p : ℚ) (x : NumExpr ι) : NumExpr ι := add 0 1 x (neg (rat p))

private theorem eval_halfSub (p : ℚ) (x : NumExpr ι) :
    (halfSub p x).eval a = (x.eval a - p) / 2 := by
  simp only [halfSub, eval, eval_rat]
  ring

private theorem valid_halfSub {p : ℚ} {x : NumExpr ι} (hx : x.Valid a) (hp : |p| ≤ 1) :
    (halfSub p x).Valid a := by
  refine ⟨hx, valid_rat hp, le_rfl, ?_⟩
  change |(halfSub p x).eval a| ≤ 1
  rw [eval_halfSub, abs_le]
  have := abs_le.1 (abs_eval_le_one hx)
  have := abs_le.1 (mod_cast hp : |(p : ℝ)| ≤ 1)
  constructor <;> linarith

/-- **The affine function `c * (x - p)`, clipped** to `[0, 1]`, for `0 < c` (`eval_clip`); it is
normalized for `1 / 2 ≤ c` (`valid_clip`). -/
def clip (p c : ℚ) (x : NumExpr ι) : NumExpr ι :=
  scale (2 * c) (maximum (rat 0) (minimum (rat (1 / (2 * c))) (halfSub p x)))

theorem eval_clip {p c : ℚ} (hc : 0 < c) (x : NumExpr ι) :
    (clip p c x).eval a = max 0 (min 1 (c * (x.eval a - p))) := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  rw [clip, eval_scale, eval, eval, eval_rat, eval_rat, eval_halfSub]
  push_cast
  rw [mul_max_of_nonneg _ _ (by positivity), mul_min_of_nonneg _ _ (by positivity), mul_zero,
    mul_one_div_cancel (by positivity)]
  congr 2
  ring

private theorem eval_clip_mem {p c : ℚ} (hc : 0 < c) (x : NumExpr ι) :
    (clip p c x).eval a ∈ Set.Icc (0 : ℝ) 1 := by
  rw [eval_clip hc]
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem valid_clip {p c : ℚ} {x : NumExpr ι} (hx : x.Valid a) (hp : |p| ≤ 1) (hc : 1 / 2 ≤ c) :
    (clip p c x).Valid a := by
  have hc' : 0 < c := by linarith
  refine valid_scale ⟨valid_rat (by norm_num), valid_rat ?_, valid_halfSub hx hp⟩ ?_
  · rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
    linarith
  · have h := eval_clip_mem (a := a) (p := p) hc' x
    rw [← eval_scale, ← clip, abs_of_nonneg h.1]
    exact h.2

/-! ### Polynomial switches -/

/-- The normalized factor `(1 + 4 w + 10 w ^ 2 + 20 w ^ 3) / 64`. -/
private def transitionFactor (w : NumExpr ι) : NumExpr ι :=
  add 1 1 (mul (add 0 1 (mul (add 1 1 (mul (rat (5 / 8)) w) (rat (5 / 16))) w) (rat (1 / 8))) w)
    (rat (1 / 64))

private theorem eval_transitionFactor (w : NumExpr ι) : (transitionFactor w).eval a =
    (1 + 4 * w.eval a + 10 * w.eval a ^ 2 + 20 * w.eval a ^ 3) / 64 := by
  simp only [transitionFactor, eval, eval_rat]
  push_cast
  ring

private theorem valid_transitionFactor {w : NumExpr ι} (hw : w.Valid a) (h : 0 ≤ w.eval a) :
    (transitionFactor w).Valid a := by
  have h₁ := (abs_le.1 (abs_eval_le_one hw)).2
  have h₂ : w.eval a ^ 2 ≤ 1 := pow_le_one₀ h h₁
  have h₃ : w.eval a ^ 3 ≤ 1 := pow_le_one₀ h h₁
  refine ⟨⟨⟨⟨⟨⟨valid_rat (by norm_num), hw⟩, valid_rat (by norm_num), le_rfl, ?_⟩, hw⟩,
    valid_rat (by norm_num), le_rfl, ?_⟩, hw⟩, valid_rat (by norm_num), le_rfl, ?_⟩ <;>
  · simp only [eval, eval_rat]
    push_cast
    rw [abs_of_nonneg (by positivity)]
    nlinarith

/-- The transition polynomial of an expression with a value in `[0, 1]`. -/
private def transition (u : NumExpr ι) : NumExpr ι :=
  scale 64 (mul (mul (mul u u) (mul u u)) (transitionFactor (compl u)))

private theorem eval_transition (u : NumExpr ι) :
    (transition u).eval a = transitionPolynomial4 (u.eval a) := by
  simp only [transition, eval_scale, eval, eval_transitionFactor, eval_compl,
    transitionPolynomial4]
  push_cast
  ring

private theorem valid_transition {u : NumExpr ι} (hu : u.Valid a)
    (h : u.eval a ∈ Set.Icc (0 : ℝ) 1) : (transition u).Valid a := by
  refine valid_scale ⟨⟨⟨hu, hu⟩, hu, hu⟩,
    valid_transitionFactor (valid_compl hu h.1) (eval_compl u ▸ sub_nonneg.2 h.2)⟩ ?_
  rw [← eval_scale, ← transition, eval_transition, ← polynomialTransition4_of_mem h,
    abs_of_nonneg (polynomialTransition4_nonneg _)]
  exact polynomialTransition4_le_one _

/-- **The polynomial switch** of `2 ^ s * x`, with rational thresholds. -/
def switch (α β : ℚ) (s : ℕ) (x : NumExpr ι) : NumExpr ι :=
  transition (clip (α / 2 ^ s) (2 ^ s / (β - α)) x)

theorem eval_switch {α β : ℚ} (h : α < β) (s : ℕ) (x : NumExpr ι) :
    (switch α β s x).eval a = polynomialSwitch4 (α : ℝ) β (2 ^ s * x.eval a) := by
  have hc : (0 : ℚ) < 2 ^ s / (β - α) := div_pos (by positivity) (sub_pos.2 h)
  have hd : (0 : ℝ) < β - α := sub_pos.2 (by exact_mod_cast h)
  rw [switch, eval_transition, eval_clip hc, polynomialSwitch4, polynomialTransition4]
  congr 3
  push_cast
  field_simp

theorem valid_switch {α β : ℚ} {s : ℕ} {x : NumExpr ι} (hx : x.Valid a) (h : α < β)
    (hα : |α| ≤ 2 ^ s) (hβ : β - α ≤ 2 ^ (s + 1)) : (switch α β s x).Valid a := by
  have hd : 0 < β - α := sub_pos.2 h
  refine valid_transition (valid_clip hx ?_ ?_) (eval_clip_mem (by positivity) x)
  · rwa [abs_div, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ s), div_le_one (by positivity)]
  · rw [div_le_div_iff₀ (by norm_num) hd]
    linarith [pow_succ (2 : ℚ) s]

/-- **The complement of the polynomial switch** of `2 ^ s * x`. -/
def coSwitch (α β : ℚ) (s : ℕ) (x : NumExpr ι) : NumExpr ι := compl (switch α β s x)

theorem eval_coSwitch {α β : ℚ} (h : α < β) (s : ℕ) (x : NumExpr ι) :
    (coSwitch α β s x).eval a = 1 - polynomialSwitch4 (α : ℝ) β (2 ^ s * x.eval a) := by
  rw [coSwitch, eval_compl, eval_switch h]

theorem valid_coSwitch {α β : ℚ} {s : ℕ} {x : NumExpr ι} (hx : x.Valid a) (h : α < β)
    (hα : |α| ≤ 2 ^ s) (hβ : β - α ≤ 2 ^ (s + 1)) : (coSwitch α β s x).Valid a :=
  valid_compl (valid_switch hx h hα hβ) (eval_switch h s x ▸ polynomialSwitch4_nonneg _ _ _)

/-! ### Plain expressions

Clipping and the polynomial switches have no reciprocal, and their scaled sums never halve the
average of their summands, so they are plain for the leaves of their argument. -/

section Plain

variable {p : ι → Prop} {x : NumExpr ι}

private theorem plain_rat (r : ℚ) : (rat r : NumExpr ι).Plain p := by
  unfold rat
  split_ifs <;> trivial

private theorem plain_scale (c : ℚ) (hx : x.Plain p) : (scale c x).Plain p := by
  rw [scale]
  exact ⟨by omega, ⟨plain_rat _, hx⟩, plain_rat _⟩

private theorem plain_compl (hx : x.Plain p) : (compl x).Plain p := by
  rw [compl]
  exact ⟨by omega, plain_rat _, hx⟩

private theorem plain_clip (q c : ℚ) (hx : x.Plain p) : (clip q c x).Plain p := by
  rw [clip]
  exact plain_scale _ ⟨plain_rat _, plain_rat _, by omega, hx, plain_rat _⟩

private theorem plain_transition (hx : x.Plain p) : (transition x).Plain p := by
  have hw := plain_compl hx
  rw [transition]
  refine plain_scale _ ⟨⟨⟨hx, hx⟩, hx, hx⟩, ?_⟩
  rw [transitionFactor]
  exact ⟨by omega, ⟨⟨by omega, ⟨⟨by omega, ⟨plain_rat _, hw⟩, plain_rat _⟩, hw⟩, plain_rat _⟩, hw⟩,
    plain_rat _⟩

theorem plain_switch (α β : ℚ) (s : ℕ) (hx : x.Plain p) : (switch α β s x).Plain p := by
  rw [switch]
  exact plain_transition (plain_clip _ _ hx)

theorem plain_coSwitch (α β : ℚ) (s : ℕ) (hx : x.Plain p) : (coSwitch α β s x).Plain p := by
  rw [coSwitch]
  exact plain_compl (plain_switch α β s hx)

end Plain

/-! ### Reciprocals on long intervals -/

/-- The factor `max (1 / 2) (min 1 (2 ^ j * x))`. -/
private def octave (j : ℕ) (x : NumExpr ι) : NumExpr ι := maximum (rat (1 / 2)) (clip 0 (2 ^ j) x)

private theorem eval_octave (j : ℕ) {x : NumExpr ι} (hx : 0 ≤ x.eval a) :
    (octave j x).eval a = max (1 / 2) (min 1 (2 ^ j * x.eval a)) := by
  rw [octave, eval, eval_rat, eval_clip (by positivity)]
  push_cast
  rw [sub_zero, max_eq_right (le_min zero_le_one (by positivity))]

private theorem octave_mem (j : ℕ) {x : NumExpr ι} (hx : 0 ≤ x.eval a) :
    (octave j x).eval a ∈ Set.Icc (1 / 2 : ℝ) 1 := by
  rw [eval_octave j hx]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem valid_octave (j : ℕ) {x : NumExpr ι} (hx : x.Valid a) : (octave j x).Valid a :=
  ⟨valid_rat (by norm_num), valid_clip hx (by norm_num)
    ((by norm_num : (1 / 2 : ℚ) ≤ 1).trans (one_le_pow₀ (by norm_num)))⟩

/-- The product of the reciprocals of the factors, each divided by two. -/
private def invProd (x : NumExpr ι) : ℕ → NumExpr ι
  | 0 => rat 1
  | j + 1 => mul (invProd x j) (scale 32 (recip (octave j x)))

private theorem eval_invFactor (j : ℕ) (x : NumExpr ι) :
    (scale 32 (recip (octave j x))).eval a = 1 / (2 * (octave j x).eval a) := by
  simp only [eval_scale, eval, Rat.cast_ofNat, div_eq_mul_inv, mul_inv]
  ring

private theorem eval_invProd (K : ℕ) {x : NumExpr ι} (hx : x.eval a ∈ Set.Icc (0 : ℝ) 1) :
    (invProd x K).eval a = 1 / (2 ^ K * max (1 / 2 ^ K) (x.eval a)) := by
  induction K with
  | zero =>
    simp only [invProd, eval_rat, Rat.cast_one, pow_zero, div_one, one_mul, max_eq_left hx.2]
  | succ j ih =>
    rw [invProd, eval, ih, eval_invFactor, eval_octave j hx.1, div_mul_div_comm, mul_one]
    congr 1
    have hp : (0 : ℝ) < 2 ^ j := by positivity
    have hhalf : (1 : ℝ) / 2 ^ (j + 1) = 1 / 2 ^ j * (1 / 2) := by
      rw [pow_succ]
      ring
    have hstep : max (1 / (2 : ℝ) ^ j) (x.eval a) * max (1 / 2) (min 1 (2 ^ j * x.eval a)) =
        max (1 / 2 ^ (j + 1)) (x.eval a) := by
      rcases le_total (1 / (2 : ℝ) ^ j) (x.eval a) with h | h
      · have h₁ : 1 ≤ (2 : ℝ) ^ j * x.eval a := by rwa [div_le_iff₀ hp, mul_comm] at h
        rw [max_eq_right h, min_eq_left h₁, max_eq_right (by norm_num), mul_one,
          max_eq_right (by linarith [hhalf, (by positivity : (0 : ℝ) < 1 / 2 ^ j)])]
      · have h₁ : (2 : ℝ) ^ j * x.eval a ≤ 1 := by rwa [le_div_iff₀ hp, mul_comm] at h
        rw [max_eq_left h, min_eq_right h₁, mul_max_of_nonneg _ _ (by positivity), hhalf,
          ← mul_assoc, one_div_mul_cancel hp.ne', one_mul]
    rw [← hstep, pow_succ]
    ring

private theorem valid_invProd (K : ℕ) {x : NumExpr ι} (hx : x.Valid a) (h : 0 ≤ x.eval a) :
    (invProd x K).Valid a := by
  induction K with
  | zero => exact valid_rat (by norm_num)
  | succ j ih =>
    have hm := octave_mem (a := a) j h
    have hpos : (0 : ℝ) < 2 * (octave j x).eval a := by linarith [hm.1]
    refine ⟨ih, valid_scale ⟨valid_octave j hx, by linarith [hm.1], hm.2⟩ ?_⟩
    rw [← eval_scale, eval_invFactor, abs_of_nonneg (by positivity), div_le_one hpos]
    linarith [hm.1]

/-- The number of octaves from a rational number up to one. -/
private def octaves (c : ℚ) : ℕ := Nat.clog 2 c.den

/-- The fraction `c / x`, for a rational number `c` with `0 < c ≤ x`. -/
private def frac (c : ℚ) (x : NumExpr ι) : NumExpr ι :=
  scale (c * 2 ^ octaves c) (invProd x (octaves c))

private theorem eval_frac {c : ℚ} (hc : 0 < c) {x : NumExpr ι} (hx : x.eval a ∈ Set.Icc (c : ℝ) 1) :
    (frac c x).eval a = c / x.eval a := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hpos : 0 < x.eval a := hc'.trans_le hx.1
  have hoct : (1 : ℝ) / 2 ^ octaves c ≤ c := by
    have hd : (0 : ℚ) < c.den := by exact_mod_cast c.den_pos
    have hq : (1 : ℚ) / 2 ^ octaves c ≤ c :=
      (one_div_le_one_div_of_le hd (mod_cast Nat.le_pow_clog (b := 2) one_lt_two c.den)).trans <|
        (div_le_iff₀ hd).2 (Rat.mul_den_eq_num c ▸ mod_cast Rat.num_pos.2 hc)
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).2 hq
  rw [frac, eval_scale, eval_invProd _ ⟨hpos.le, hx.2⟩, max_eq_right (hoct.trans hx.1)]
  push_cast
  field_simp

private theorem valid_frac {c : ℚ} (hc : 0 < c) {x : NumExpr ι} (hv : x.Valid a)
    (hx : x.eval a ∈ Set.Icc (c : ℝ) 1) : (frac c x).Valid a := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hpos : 0 < x.eval a := hc'.trans_le hx.1
  refine valid_scale (valid_invProd _ hv hpos.le) ?_
  rw [← eval_scale, ← frac, eval_frac hc hx, abs_of_nonneg (by positivity), div_le_one hpos]
  exact hx.1

/-! ### The rational ramp -/

/-- Half of the positive part of a difference. -/
private def halfPos (p : ℚ) (x : NumExpr ι) : NumExpr ι := maximum (rat 0) (halfSub p x)

private theorem eval_halfPos (p : ℚ) (x : NumExpr ι) :
    (halfPos p x).eval a = max 0 (x.eval a - p) / 2 := by
  rw [halfPos, eval, eval_rat, eval_halfSub, ← max_div_div_right (by norm_num)]
  simp

private theorem halfPos_mem {p : ℚ} {x : NumExpr ι} (hx : x.Valid a) (hp : 0 ≤ p) :
    (halfPos p x).eval a ∈ Set.Icc (0 : ℝ) (1 / 2) := by
  have : (0 : ℝ) ≤ p := by exact_mod_cast hp
  have := (abs_le.1 (abs_eval_le_one hx)).2
  rw [eval_halfPos]
  exact ⟨div_nonneg (le_max_left _ _) (by norm_num),
    div_le_div_of_nonneg_right (max_le (by norm_num) (by linarith)) (by norm_num)⟩

/-- The fraction `b / (b + max 0 (x - p))`. -/
private def rampFrac (p b : ℚ) (x : NumExpr ι) : NumExpr ι :=
  frac (b / 2) (add 1 1 (halfPos p x) (rat (b / 2)))

/-- **The rational ramp** of `2 ^ s * x`, divided by `2 ^ s`. -/
def ramp (θ w : ℚ) (s : ℕ) (x : NumExpr ι) : NumExpr ι :=
  let y := halfPos (θ / 2 ^ s) x
  let r := compl (rampFrac (θ / 2 ^ s) (w / 2 ^ s) x)
  scale 2 (mul y (mul r (mul r r)))

section Ramp

private theorem eval_rampDen (p b : ℚ) (x : NumExpr ι) :
    (add 1 1 (halfPos p x) (rat (b / 2))).eval a = (b + max 0 (x.eval a - p)) / 2 := by
  rw [eval, eval_halfPos, eval_rat]
  push_cast
  ring

variable {p b : ℚ} {x : NumExpr ι} (hx : x.Valid a) (hp : 0 ≤ p) (hp' : p ≤ 1) (hb : 0 < b)
  (hb' : b ≤ 1)
include hx hp hb hb'

private theorem rampDen_mem : (add 1 1 (halfPos p x) (rat (b / 2))).eval a ∈
    Set.Icc (((b / 2 : ℚ)) : ℝ) 1 := by
  have : (0 : ℝ) < b := by exact_mod_cast hb
  have : (b : ℝ) ≤ 1 := by exact_mod_cast hb'
  have hm := halfPos_mem hx hp
  rw [eval_halfPos] at hm
  rw [eval_rampDen]
  push_cast
  exact ⟨by linarith [hm.1], by linarith [hm.2]⟩

private theorem eval_compl_rampFrac : (compl (rampFrac p b x)).eval a =
    max 0 (x.eval a - p) / (b + max 0 (x.eval a - p)) := by
  have hb₁ : (0 : ℝ) < b := by exact_mod_cast hb
  have hy : 0 ≤ max 0 (x.eval a - p) := le_max_left _ _
  rw [eval_compl, rampFrac, eval_frac (by linarith) (rampDen_mem hx hp hb hb'), eval_rampDen]
  push_cast
  field_simp
  ring

include hp' in
omit hb hb' in
private theorem valid_halfPos : (halfPos p x).Valid a :=
  ⟨valid_rat (by norm_num), valid_halfSub hx (by rwa [abs_of_nonneg hp])⟩

include hp' in
private theorem valid_compl_rampFrac : (compl (rampFrac p b x)).Valid a := by
  have hm := rampDen_mem hx hp hb hb'
  have hb₁ : (0 : ℝ) < b := by exact_mod_cast hb
  have hb2 : (0 : ℝ) < ((b / 2 : ℚ) : ℝ) := by
    push_cast
    positivity
  have hden : (add 1 1 (halfPos p x) (rat (b / 2))).Valid a := by
    refine ⟨valid_halfPos hx hp hp', valid_rat ?_, le_rfl, ?_⟩
    · rw [abs_of_nonneg (by positivity)]
      linarith
    · change |(add 1 1 (halfPos p x) (rat (b / 2))).eval a| ≤ 1
      rw [abs_of_nonneg (hb2.le.trans hm.1)]
      exact hm.2
  refine valid_compl (valid_frac (by linarith) hden hm) ?_
  rw [rampFrac, eval_frac (by linarith) hm]
  have hpos : (0 : ℝ) < (add 1 1 (halfPos p x) (rat (b / 2))).eval a := hb2.trans_le hm.1
  push_cast
  positivity

end Ramp

theorem eval_ramp {θ w : ℚ} {s : ℕ} {x : NumExpr ι} (hx : x.Valid a) (hθ : 0 ≤ θ) (hw : 0 < w)
    (hw' : w ≤ 2 ^ s) : (ramp θ w s x).eval a =
      rationalRamp4 (θ : ℝ) w (2 ^ s * x.eval a) / 2 ^ s := by
  have hs : (0 : ℚ) < 2 ^ s := by positivity
  have hw₁ : (0 : ℝ) < w := by exact_mod_cast hw
  have h := eval_compl_rampFrac hx (p := θ / 2 ^ s) (b := w / 2 ^ s) (by positivity)
    (by positivity) ((div_le_one hs).2 hw')
  have hy : 0 ≤ max 0 (x.eval a - ((θ / 2 ^ s : ℚ) : ℝ)) := le_max_left _ _
  simp only [ramp, eval_scale, eval, eval_halfPos, h, rationalRamp4, rationalRamp4Unit]
  have hτ : max 0 ((2 ^ s * x.eval a - θ) / w) =
      2 ^ s / w * max 0 (x.eval a - ((θ / 2 ^ s : ℚ) : ℝ)) := by
    rw [mul_max_of_nonneg _ _ (by positivity), mul_zero]
    congr 1
    push_cast
    field_simp
  rw [hτ]
  generalize max 0 (x.eval a - ((θ / 2 ^ s : ℚ) : ℝ)) = y at hy ⊢
  push_cast
  field_simp

theorem valid_ramp {θ w : ℚ} {s : ℕ} {x : NumExpr ι} (hx : x.Valid a) (hθ : 0 ≤ θ)
    (hθ' : θ ≤ 2 ^ s) (hw : 0 < w) (hw' : w ≤ 2 ^ s) : (ramp θ w s x).Valid a := by
  have hs : (0 : ℚ) < 2 ^ s := by positivity
  have hp : 0 ≤ θ / 2 ^ s := by positivity
  have hp' : θ / 2 ^ s ≤ 1 := (div_le_one hs).2 hθ'
  have hr := valid_compl_rampFrac hx hp hp' (by positivity) ((div_le_one hs).2 hw')
  have hm := halfPos_mem hx hp
  refine valid_scale ⟨valid_halfPos hx hp hp', hr, hr, hr⟩ ?_
  have h := abs_eval_le_one (a := a) (e := mul (compl (rampFrac (θ / 2 ^ s) (w / 2 ^ s) x))
    (mul (compl (rampFrac (θ / 2 ^ s) (w / 2 ^ s) x))
      (compl (rampFrac (θ / 2 ^ s) (w / 2 ^ s) x)))) ⟨hr, hr, hr⟩
  rw [eval, ← mul_assoc, abs_mul, Rat.cast_ofNat, abs_of_nonneg (by linarith [hm.1])]
  exact (mul_le_mul (by linarith [hm.2]) h (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

end Cslib.SignedDigitStream.NumExpr
