/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Polynomial error functions

Robustness theorems for nonlocal games, low-degree tests and property testing are stated with an
error function: a strategy that wins with probability `1 - ε` is `δ(ε)`-close to an ideal one,
where `δ(ε) = poly(ε)`; the convention `poly(a) ≤ C a^C` is fixed in
[Ji, Natarajan, Vidick, Wright and Yuen, §3, p. 25][JNVWY2020]. The papers never track the
polynomial; they only use that such functions are closed under the operations their proofs
perform. `Cslib.PolyErr δ` is that notion: `|δ x| ≤ C (|x|^lo + |x|^hi)` for some constant `C` and
exponents `0 < lo ≤ hi`. The lower exponent makes `δ` small near `0`, the upper exponent keeps it
polynomially bounded for large arguments, which is what makes the class closed under composition
across fractional powers. This two-exponent formulation is introduced here; it is not taken from
the source.

`PolyErr` is a `fun_prop` predicate. The identity, `√`, `|·|` and positive powers are polynomial
errors, and the class is closed under sums, differences, products, scalar multiples, negation,
`max` and composition, so `fun_prop` proves goals such as
`PolyErr fun ε => 3 * √ε + (ε + √(2 * ε)) ^ 2`. Nonconstant bounds are compared with
`Cslib.PolyErr.mono`, and `Cslib.PolyErr.exists_le` turns a polynomial error back into an explicit
bound `δ ε ≤ C ε^c` on `[0, 1]`.

## Main definitions

* `Cslib.PolyErr`: polynomial error functions.

## Main results

* `Cslib.PolyErr.add`, `Cslib.PolyErr.mul`, `Cslib.PolyErr.comp`, ...: the closure properties,
  registered with `fun_prop`.
* `Cslib.PolyErr.exists_le`: an explicit bound `|δ ε| ≤ C ε^c` on `[0, 1]`.
* `Cslib.PolyErr.tendsto_zero`: a polynomial error tends to `0` at `0`.

## References

* [Z. Ji, A. Natarajan, T. Vidick, J. Wright and H. Yuen, *MIP* = RE*][JNVWY2020]
-/

@[expose] public section

namespace Cslib

open Real

/-- `t ^ b ≤ t ^ a` on `[0, 1]` for `0 < a ≤ b` (including `t = 0`). -/
private theorem rpow_le_rpow_of_le_one {t a b : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : 0 < a) (hab : a ≤ b) : t ^ b ≤ t ^ a := by
  rcases ht0.eq_or_lt with rfl | ht
  · rw [zero_rpow (ha.trans_le hab).ne', zero_rpow ha.ne']
  · exact rpow_le_rpow_of_exponent_ge ht ht1 hab

/-- `f` is bounded by `C (|x|^lo + |x|^hi)` with `0 ≤ C` and `0 < lo ≤ hi`. -/
def PolyErrBound (f : ℝ → ℝ) (C lo hi : ℝ) : Prop :=
  0 ≤ C ∧ 0 < lo ∧ lo ≤ hi ∧ ∀ x, |f x| ≤ C * (|x| ^ lo + |x| ^ hi)

/-- A **polynomial error function**: `|f x| ≤ C (|x|^lo + |x|^hi)` for a constant `C` and
exponents `0 < lo ≤ hi`, the `δ = poly(ε)` of robustness theorems. -/
@[fun_prop]
def PolyErr (f : ℝ → ℝ) : Prop :=
  ∃ C lo hi, PolyErrBound f C lo hi

namespace PolyErrBound

variable {f g : ℝ → ℝ} {C D lo hi lo' hi' : ℝ}

theorem polyErr (h : PolyErrBound f C lo hi) : PolyErr f :=
  ⟨C, lo, hi, h⟩

private theorem le_two_mul_of_le_one (h : PolyErrBound f C lo hi) {x : ℝ} (hx : |x| ≤ 1) :
    |f x| ≤ 2 * C * |x| ^ lo := by
  have h1 : |x| ^ lo + |x| ^ hi ≤ 2 * |x| ^ lo := by
    linarith [rpow_le_rpow_of_le_one (abs_nonneg x) hx h.2.1 h.2.2.1]
  exact (h.2.2.2 x).trans ((mul_le_mul_of_nonneg_left h1 h.1).trans_eq (by ring))

private theorem le_two_mul_of_one_le (h : PolyErrBound f C lo hi) {x : ℝ} (hx : 1 ≤ |x|) :
    |f x| ≤ 2 * C * |x| ^ hi := by
  have h1 : |x| ^ lo + |x| ^ hi ≤ 2 * |x| ^ hi := by
    linarith [rpow_le_rpow_of_exponent_le hx h.2.2.1]
  exact (h.2.2.2 x).trans ((mul_le_mul_of_nonneg_left h1 h.1).trans_eq (by ring))

/-- A bound holds with any wider range of exponents, at twice the constant. -/
theorem widen (h : PolyErrBound f C lo hi) (hlo' : 0 < lo') (hl : lo' ≤ lo) (hh : hi ≤ hi') :
    PolyErrBound f (2 * C) lo' hi' := by
  refine ⟨by linarith [h.1], hlo', hl.trans (h.2.2.1.trans hh), fun x => ?_⟩
  rcases le_total |x| 1 with hx | hx
  · exact (h.le_two_mul_of_le_one hx).trans <| mul_le_mul_of_nonneg_left
      ((rpow_le_rpow_of_le_one (abs_nonneg x) hx hlo' hl).trans
        (le_add_of_nonneg_right (rpow_nonneg (abs_nonneg x) hi'))) (by linarith [h.1])
  · exact (h.le_two_mul_of_one_le hx).trans <| mul_le_mul_of_nonneg_left
      ((rpow_le_rpow_of_exponent_le hx hh).trans
        (le_add_of_nonneg_left (rpow_nonneg (abs_nonneg x) lo'))) (by linarith [h.1])

theorem mono (h : PolyErrBound f C lo hi) (hg : ∀ x, |g x| ≤ |f x|) : PolyErrBound g C lo hi :=
  ⟨h.1, h.2.1, h.2.2.1, fun x => (hg x).trans (h.2.2.2 x)⟩

end PolyErrBound

namespace PolyErr

variable {f g : ℝ → ℝ}

/-- A function dominated by a polynomial error is a polynomial error. -/
theorem mono (hf : PolyErr f) (hg : ∀ x, |g x| ≤ |f x|) : PolyErr g := by
  obtain ⟨_, _, _, h⟩ := hf
  exact (h.mono hg).polyErr

/-- A nonnegative function below a polynomial error is a polynomial error. -/
theorem of_le (hf : PolyErr f) (hg₀ : ∀ x, 0 ≤ g x) (hg : ∀ x, g x ≤ f x) : PolyErr g :=
  hf.mono fun x => by rw [abs_of_nonneg (hg₀ x)]; exact (hg x).trans (le_abs_self _)

@[fun_prop]
theorem zero : PolyErr fun _ => 0 :=
  ⟨0, 1, 1, le_rfl, one_pos, le_rfl, fun x => by simp⟩

@[fun_prop]
theorem id' : PolyErr fun x => x :=
  ⟨1, 1, 1, zero_le_one, one_pos, le_rfl, fun x => by
    simp only [rpow_one, one_mul]; linarith [abs_nonneg x]⟩

theorem id : PolyErr id :=
  id'

@[fun_prop]
theorem abs (hf : PolyErr f) : PolyErr fun x => |f x| :=
  hf.mono fun x => by rw [abs_abs]

@[fun_prop]
theorem neg (hf : PolyErr f) : PolyErr fun x => -f x :=
  hf.mono fun x => by rw [abs_neg]

@[fun_prop]
theorem const_mul (c : ℝ) (hf : PolyErr f) : PolyErr fun x => c * f x := by
  obtain ⟨C, lo, hi, hC, hlo, hle, h⟩ := hf
  refine ⟨|c| * C, lo, hi, by positivity, hlo, hle, fun x => ?_⟩
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h x) (abs_nonneg c)

@[fun_prop]
theorem mul_const (c : ℝ) (hf : PolyErr f) : PolyErr fun x => f x * c := by
  simpa only [mul_comm] using hf.const_mul c

@[fun_prop]
theorem div_const (c : ℝ) (hf : PolyErr f) : PolyErr fun x => f x / c := by
  simpa only [div_eq_mul_inv] using hf.mul_const c⁻¹

@[fun_prop]
theorem add (hf : PolyErr f) (hg : PolyErr g) : PolyErr fun x => f x + g x := by
  obtain ⟨C, lo, hi, hf⟩ := hf
  obtain ⟨D, lo', hi', hg⟩ := hg
  have hl : 0 < min lo lo' := lt_min hf.2.1 hg.2.1
  have hf' := hf.widen hl (min_le_left _ _) (le_max_left hi hi')
  have hg' := hg.widen hl (min_le_right _ _) (le_max_right hi hi')
  exact ⟨2 * C + 2 * D, min lo lo', max hi hi', by linarith [hf'.1, hg'.1], hl, hf'.2.2.1,
    fun x => (abs_add_le _ _).trans (by linarith [hf'.2.2.2 x, hg'.2.2.2 x])⟩

@[fun_prop]
theorem sub (hf : PolyErr f) (hg : PolyErr g) : PolyErr fun x => f x - g x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

@[fun_prop]
theorem max (hf : PolyErr f) (hg : PolyErr g) : PolyErr fun x => max (f x) (g x) :=
  (hf.abs.add hg.abs).mono fun x => by
    rw [abs_of_nonneg (add_nonneg (abs_nonneg (f x)) (abs_nonneg (g x)))]
    exact abs_max_le_max_abs_abs.trans
      (max_le (by linarith [abs_nonneg (g x)]) (by linarith [abs_nonneg (f x)]))

@[fun_prop]
theorem mul (hf : PolyErr f) (hg : PolyErr g) : PolyErr fun x => f x * g x := by
  obtain ⟨C, a, b, hf⟩ := hf
  obtain ⟨D, c, d, hg⟩ := hg
  have hCD : 0 ≤ 4 * (C * D) := mul_nonneg (by norm_num) (mul_nonneg hf.1 hg.1)
  refine ⟨4 * (C * D), a + c, b + d, hCD, add_pos hf.2.1 hg.2.1, add_le_add hf.2.2.1 hg.2.2.1,
    fun x => ?_⟩
  have hpair {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (h1 : |f x| ≤ 2 * C * |x| ^ r)
      (h2 : |g x| ≤ 2 * D * |x| ^ s) : |f x * g x| ≤ 4 * (C * D) * |x| ^ (r + s) := by
    rw [abs_mul, rpow_add' (abs_nonneg x) (add_pos hr hs).ne']
    exact (mul_le_mul h1 h2 (abs_nonneg _)
      (mul_nonneg (mul_nonneg zero_le_two hf.1) (rpow_nonneg (abs_nonneg x) _))).trans_eq (by ring)
  rcases le_total |x| 1 with hx | hx
  · exact (hpair hf.2.1 hg.2.1 (hf.le_two_mul_of_le_one hx) (hg.le_two_mul_of_le_one hx)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (rpow_nonneg (abs_nonneg x) _)) hCD)
  · exact (hpair (hf.2.1.trans_le hf.2.2.1) (hg.2.1.trans_le hg.2.2.1)
      (hf.le_two_mul_of_one_le hx) (hg.le_two_mul_of_one_le hx)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (rpow_nonneg (abs_nonneg x) _)) hCD)

@[fun_prop]
theorem pow (hf : PolyErr f) (n : ℕ) [NeZero n] : PolyErr fun x => f x ^ n := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  induction n with
  | zero => simpa using hf
  | succ n ih => simpa only [pow_succ] using ih.mul hf

/-- The composition of polynomial errors is a polynomial error. -/
@[fun_prop]
theorem comp {f g : ℝ → ℝ} (hf : PolyErr f) (hg : PolyErr g) : PolyErr fun x => f (g x) := by
  obtain ⟨C, a, b, hC, ha, hab, hf⟩ := hf
  obtain ⟨D, c, d, hg⟩ := hg
  have h2D : 0 ≤ 2 * D := by linarith [hg.1]
  have hb : 0 < b := ha.trans_le hab
  have hK : 0 ≤ C * ((2 * D) ^ a + (2 * D) ^ b) := by positivity
  refine ⟨C * ((2 * D) ^ a + (2 * D) ^ b), c * a, d * b, hK,
    mul_pos hg.2.1 ha, mul_le_mul hg.2.2.1 hab ha.le (hg.2.1.trans_le hg.2.2.1).le, fun x => ?_⟩
  have hpow {e r : ℝ} (he : 0 < e) (hbound : |g x| ≤ 2 * D * |x| ^ r) :
      |g x| ^ e ≤ (2 * D) ^ e * |x| ^ (r * e) :=
    (rpow_le_rpow (abs_nonneg _) hbound he.le).trans_eq
      (by rw [mul_rpow h2D (by positivity), ← rpow_mul (abs_nonneg x)])
  have hcomb {r : ℝ} (ha' : |g x| ^ a ≤ (2 * D) ^ a * |x| ^ r)
      (hb' : |g x| ^ b ≤ (2 * D) ^ b * |x| ^ r)
      (hsum : |x| ^ r ≤ |x| ^ (c * a) + |x| ^ (d * b)) :
      |f (g x)| ≤ C * ((2 * D) ^ a + (2 * D) ^ b) * (|x| ^ (c * a) + |x| ^ (d * b)) :=
    (hf (g x)).trans <| (mul_le_mul_of_nonneg_left (by linarith :
      |g x| ^ a + |g x| ^ b ≤ ((2 * D) ^ a + (2 * D) ^ b) * |x| ^ r) hC).trans <| by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hsum hK
  rcases le_total |x| 1 with hx | hx
  · exact hcomb (hpow ha (hg.le_two_mul_of_le_one hx))
      ((hpow hb (hg.le_two_mul_of_le_one hx)).trans <| mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_le_one (abs_nonneg x) hx (mul_pos hg.2.1 ha)
          (mul_le_mul_of_nonneg_left hab hg.2.1.le)) (by positivity))
      (le_add_of_nonneg_right (rpow_nonneg (abs_nonneg x) _))
  · exact hcomb ((hpow ha (hg.le_two_mul_of_one_le hx)).trans <| mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_exponent_le hx
          (mul_le_mul_of_nonneg_left hab (hg.2.1.trans_le hg.2.2.1).le)) (by positivity))
      (hpow hb (hg.le_two_mul_of_one_le hx))
      (le_add_of_nonneg_left (rpow_nonneg (abs_nonneg x) _))

/-- `x ↦ |x|^r` is a polynomial error for `r > 0`. -/
theorem abs_rpow {r : ℝ} (hr : 0 < r) : PolyErr fun x => |x| ^ r :=
  ⟨1, r, r, zero_le_one, hr, le_rfl, fun x => by
    rw [abs_of_nonneg (rpow_nonneg (abs_nonneg x) r)]
    linarith [rpow_nonneg (abs_nonneg x) r]⟩

@[fun_prop]
theorem sqrt' : PolyErr Real.sqrt :=
  (abs_rpow (by norm_num : (0 : ℝ) < 1 / 2)).mono fun x => by
    rw [abs_of_nonneg (Real.sqrt_nonneg x), abs_of_nonneg (rpow_nonneg (abs_nonneg x) _),
      ← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt (le_abs_self x)

@[fun_prop]
theorem sqrt (hf : PolyErr f) : PolyErr fun x => √(f x) :=
  sqrt'.comp hf

/-- An explicit bound on `[0, 1]`: `|f ε| ≤ C ε^c` with `c > 0`. -/
theorem exists_le (hf : PolyErr f) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ ε, 0 ≤ ε → ε ≤ 1 → |f ε| ≤ C * ε ^ c := by
  obtain ⟨C, lo, hi, h⟩ := hf
  refine ⟨2 * C, lo, by linarith [h.1], h.2.1, fun ε h0 h1 => ?_⟩
  have h' := h.le_two_mul_of_le_one (x := ε) (by rwa [abs_of_nonneg h0])
  rwa [abs_of_nonneg h0] at h'

/-- A polynomial error vanishes at `0`. -/
theorem apply_zero (hf : PolyErr f) : f 0 = 0 := by
  obtain ⟨_, _, _, h⟩ := hf
  have h0 := h.le_two_mul_of_le_one (x := 0) (by simp)
  rw [abs_zero, zero_rpow h.2.1.ne', mul_zero] at h0
  exact abs_nonpos_iff.mp h0

/-- A polynomial error tends to `0` at `0`. -/
theorem tendsto_zero (hf : PolyErr f) : Filter.Tendsto f (nhds 0) (nhds 0) := by
  obtain ⟨C, lo, hi, _, hlo, hle, h⟩ := hf
  have hc : Continuous fun x : ℝ => C * (|x| ^ lo + |x| ^ hi) :=
    continuous_const.mul ((continuous_abs.rpow_const fun _ => Or.inr hlo.le).add
      (continuous_abs.rpow_const fun _ => Or.inr (hlo.trans_le hle).le))
  exact squeeze_zero_norm h (by
    simpa [zero_rpow hlo.ne', zero_rpow (hlo.trans_le hle).ne'] using hc.tendsto 0)

end PolyErr

end Cslib
