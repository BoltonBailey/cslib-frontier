/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import CslibFrontier.Foundations.Analysis.Complex.PhragmenLindelofConvexity
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Gamma.StripBounds

/-!
# Rademacher's Gamma-ratio bounds on vertical strips

Convexity bounds for ratios of Gamma functions on the strip `-1 / 2 ≤ Re s ≤ 1 / 2`, proved from
the Phragmen-Lindelof convexity principle
(`Cslib.ForMathlib.Complex.norm_le_on_closed_strip_of_convex_rpow_of_quadratic_exp_growth`).

## Main results

* `Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.norm_gamma_one_sub_div_two_le`:
  `‖Γ((Q + 1 - s) / 2) / Γ((Q + s) / 2)‖ ≤ ((1 / 2) * ‖Q + 1 + s‖) ^ (1 / 2 - s.re)` for `Q ≥ 0`
  ([Rademacher1959], §5, Lemma 1, eq. (5.1)).
* `Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.norm_gamma_one_sub_div_two_le_of_half_le`:
  `‖Γ((Q + 1 - s) / 2) / Γ((Q + s) / 2)‖ ≤ ((1 / 2) * ‖Q + s‖) ^ (1 / 2 - s.re)` for `1 / 2 ≤ Q`
  ([Rademacher1959], §5, Lemma 2, eq. (5.3); printed p. 198 misprints its display as `(5.4)`,
  while its proof and remark refer to it as `(5.3)`).
* `Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.norm_gamma_one_sub_div_le`:
  `‖Γ(Q + 1 - s) / Γ(Q + s)‖ ≤ ‖Q + 1 + s‖ ^ (1 - 2 * s.re)` for `Q ≥ 0`
  ([Rademacher1959], §5, Lemma 3, eq. (5.4); also labeled `(5.4)` on p. 198).

At any denominator pole (for instance `Q = 0, s = 0` in Lemmas 1 and 3, or `Q = 1/2, s = -1/2`
in Lemma 2 where both sides are `0`), the numerator argument has positive real part throughout
`-1 / 2 ≤ Re s ≤ 1 / 2`, so Lean's `x / 0 = 0` convention agrees with reciprocal-Gamma analytic
continuation `Γ(num) * (1 / Γ(den)) = 0`.

## References

* [Rademacher1959], §5, Lemmas 1–3, Eqs. (5.1), (5.3) (misprinted `(5.4)` on p. 198), and (5.4).
-/

public section

open Complex Real

namespace Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma

private lemma norm_sin_le_exp (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  have h1 : ‖Complex.exp (-z * I)‖ ≤ Real.exp |z.im| := by
    simpa [Complex.norm_exp] using Real.exp_le_exp.mpr (le_abs_self z.im)
  have h2 : ‖Complex.exp (z * I)‖ ≤ Real.exp |z.im| := by
    simpa [Complex.norm_exp] using Real.exp_le_exp.mpr (neg_le_abs z.im)
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
  linarith [norm_sub_le (Complex.exp (-z * I)) (Complex.exp (z * I))]

private lemma norm_Gamma_affine_le_quadratic_exp {a₀ c₀ a : ℝ} (ha : 0 < a) {s : ℂ}
    (hlo : -1 / 2 ≤ s.re) (hhi : s.re ≤ 1 / 2) (hw : a ≤ ((a₀ : ℂ) + (c₀ : ℂ) * s).re) :
    ‖Complex.Gamma ((a₀ : ℂ) + (c₀ : ℂ) * s)‖ ≤
      (1 / a + Real.exp (-1) + 1) *
        Real.exp ((max (1 + |a₀| + |c₀| / 2) |c₀| + 1) ^ 2 * (1 + |s.im|) ^ 2) := by
  let w : ℂ := (a₀ : ℂ) + (c₀ : ℂ) * s
  let D : ℝ := max (1 + |a₀| + |c₀| / 2) |c₀| + 1
  have hs_re : |s.re| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hs_norm : ‖s‖ ≤ 1 / 2 + |s.im| := by linarith [Complex.norm_le_abs_re_add_abs_im s]
  have hbase : 1 + ‖w‖ ≤ (1 + |a₀| + |c₀| / 2) + |c₀| * |s.im| := by
    have ha₀ : ‖(a₀ : ℂ)‖ = |a₀| := by simp
    have hc₀ : ‖(c₀ : ℂ)‖ = |c₀| := by simp
    calc 1 + ‖w‖ ≤ 1 + (‖(a₀ : ℂ)‖ + ‖(c₀ : ℂ) * s‖) := by gcongr; exact norm_add_le _ _
      _ = 1 + |a₀| + |c₀| * ‖s‖ := by rw [ha₀, norm_mul, hc₀]; ring
      _ ≤ 1 + |a₀| + |c₀| * (1 / 2 + |s.im|) := by gcongr
      _ = (1 + |a₀| + |c₀| / 2) + |c₀| * |s.im| := by ring
  have hD1 : 1 + |a₀| + |c₀| / 2 ≤ D := by
    dsimp [D]; linarith [le_max_left (1 + |a₀| + |c₀| / 2) |c₀|]
  have hD2 : |c₀| ≤ D := by
    dsimp [D]; linarith [le_max_right (1 + |a₀| + |c₀| / 2) |c₀|]
  have hwD : 1 + ‖w‖ ≤ D * (1 + |s.im|) := by nlinarith [abs_nonneg s.im]
  have hsq : (1 + ‖w‖) ^ 2 ≤ D ^ 2 * (1 + |s.im|) ^ 2 := by
    calc (1 + ‖w‖) ^ 2 ≤ (D * (1 + |s.im|)) ^ 2 := pow_le_pow_left₀ (by positivity) hwD 2
      _ = D ^ 2 * (1 + |s.im|) ^ 2 := by ring
  by_cases hnorm : ‖w‖ < 1
  · have hle : ‖Complex.Gamma w‖ ≤ 1 / a + Real.exp (-1) :=
      norm_le_strip ha hw ((Complex.re_le_norm w).trans hnorm.le)
    have hexp : 1 ≤ Real.exp (D ^ 2 * (1 + |s.im|) ^ 2) := Real.one_le_exp (by positivity)
    nlinarith [show (0 : ℝ) < 1 / a + Real.exp (-1) + 1 by positivity]
  · push Not at hnorm
    have hlog : Real.log (1 + ‖w‖) ≤ ‖w‖ := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + ‖w‖)]
    have hpow : ‖w‖ * Real.log (1 + ‖w‖) ≤ D ^ 2 * (1 + |s.im|) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hlog (norm_nonneg w)
      nlinarith [norm_nonneg w]
    have hle : ‖Complex.Gamma w‖ ≤ Real.exp (D ^ 2 * (1 + |s.im|) ^ 2) :=
      (stirling_bound_re_ge_zero (ha.le.trans hw) hnorm).trans (Real.exp_le_exp.mpr hpow)
    have hC : 1 ≤ 1 / a + Real.exp (-1) + 1 := by
      linarith [show (0 : ℝ) < 1 / a by positivity, Real.exp_pos (-1)]
    exact hle.trans (le_mul_of_one_le_left (Real.exp_pos _).le hC)

private lemma norm_inv_ascPochhammer_le {c : ℝ} (hc : 0 < c) (w : ℂ) (k : ℕ) (him : c ≤ |w.im|) :
    ‖((ascPochhammer ℂ k).eval w)⁻¹‖ ≤ (c⁻¹) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_natCast, mul_inv, norm_mul, pow_succ]
    have hwk : c ≤ ‖w + k‖ := him.trans (by simpa using Complex.abs_im_le_norm (w + k))
    exact mul_le_mul ih (by rw [norm_inv]; exact inv_anti₀ hc hwk) (norm_nonneg _) (by positivity)

private lemma gamma_inv_reflection_eq {b c : ℝ} (hc : 0 < c) {s : ℂ}
    (hs : s.re ≤ 1 / 2) (him : s.im ≠ 0) :
    let k := Nat.ceil (b + c / 2)
    let w : ℂ := (b : ℂ) + (c : ℂ) * s - k
    (Complex.Gamma ((b : ℂ) + (c : ℂ) * s))⁻¹ =
      ((ascPochhammer ℂ k).eval w)⁻¹ * (Complex.sin (Real.pi * w) / Real.pi) *
        Complex.Gamma (1 - w) := by
  intro k w
  have hwj : ∀ j : ℕ, w ≠ -j := fun j h =>
    mul_ne_zero hc.ne' him (by simpa [w] using congr_arg Complex.im h)
  have href := congrArg (· * Complex.Gamma (1 - w))
    (congrArg (·⁻¹) (Complex.Gamma_mul_Gamma_one_sub w))
  rw [inv_div, mul_inv_rev, mul_comm (Complex.Gamma (1 - w))⁻¹, mul_assoc,
    inv_mul_cancel₀ (Complex.Gamma_ne_zero_of_re_pos (by
      simp only [w, Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.natCast_re]
      linarith [Nat.le_ceil (b + c / 2), mul_le_mul_of_nonneg_left hs hc.le])), mul_one] at href
  rw [show (b : ℂ) + (c : ℂ) * s = w + k by dsimp [w]; ring,
    ← div_mul_cancel₀ (Complex.Gamma (w + (k : ℂ))) (Complex.Gamma_ne_zero hwj),
    Complex.Gamma_add_nat_div_Gamma_eq w hwj, mul_inv, href]; ring

private lemma norm_inv_Gamma_linear_shift_quadratic_exp (b c : ℝ) (hc : 0 < c) :
    ∃ M B₀ : ℝ, 0 ≤ M ∧ 0 ≤ B₀ ∧ ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 1 / 2 →
      ‖(Complex.Gamma ((b : ℂ) + (c : ℂ) * s))⁻¹‖ ≤ M * Real.exp (B₀ * (1 + |s.im|) ^ 2) := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_bound_of_continuousOn
    (Complex.differentiable_one_div_Gamma.continuous.comp
      (continuous_const.add (continuous_const.mul continuous_id))).continuousOn
  let k := Nat.ceil (b + c / 2)
  let D : ℝ := max (1 + |1 + k - b| + |-c| / 2) |-c| + 1
  let M₁ : ℝ := (c⁻¹) ^ k * (1 / Real.pi) * (1 + Real.exp (-1) + 1)
  refine ⟨max M₀ M₁ + 1, Real.pi * c + D ^ 2, by positivity, by positivity, fun s hlo hhi => ?_⟩
  by_cases him : |s.im| ≤ 1
  · exact (hM₀ s ⟨⟨hlo, hhi⟩, abs_le.mp him⟩).trans
      ((le_trans (le_max_left M₀ M₁) (by linarith)).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))))
  · push Not at him
    let w : ℂ := (b : ℂ) + (c : ℂ) * s - k
    have hprod_bound : ‖((ascPochhammer ℂ k).eval w)⁻¹‖ ≤ (c⁻¹) ^ k :=
      norm_inv_ascPochhammer_le hc w k
        (by simpa [w, abs_mul, abs_of_pos hc] using le_mul_of_one_le_right hc.le him.le)
    have hsin_bound : ‖Complex.sin (Real.pi * w) / Real.pi‖ ≤
        (1 / Real.pi) * Real.exp (Real.pi * c * |s.im|) := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, one_div, div_eq_mul_inv,
        mul_comm _ (Real.pi⁻¹)]
      exact mul_le_mul_of_nonneg_left ((norm_sin_le_exp _).trans_eq (by
        simp [w, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hc, mul_assoc])) (by positivity)
    have hg_bound : ‖Complex.Gamma (1 - w)‖ ≤
        (1 + Real.exp (-1) + 1) * Real.exp (D ^ 2 * (1 + |s.im|) ^ 2) := by
      simpa only [show (1 - w) = ((1 + k - b : ℝ) : ℂ) + ((-c : ℝ) : ℂ) * s by
        dsimp [w]; push_cast; ring, div_one] using norm_Gamma_affine_le_quadratic_exp
        (a₀ := 1 + k - b) (c₀ := -c) zero_lt_one hlo hhi (by
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
            zero_mul, sub_zero]
          linarith [Nat.le_ceil (b + c / 2), mul_le_mul_of_nonneg_left hhi hc.le])
    rw [gamma_inv_reflection_eq (b := b) hc hhi (fun h => by simp [h] at him; linarith),
      norm_mul, norm_mul]
    have hmul : ‖((ascPochhammer ℂ k).eval w)⁻¹‖ * ‖Complex.sin (Real.pi * w) / Real.pi‖ *
          ‖Complex.Gamma (1 - w)‖ ≤
        M₁ * Real.exp (Real.pi * c * |s.im| + D ^ 2 * (1 + |s.im|) ^ 2) :=
      (mul_le_mul (mul_le_mul hprod_bound hsin_bound (norm_nonneg _) (by positivity)) hg_bound
        (norm_nonneg _) (by positivity)).trans_eq (by dsimp [M₁]; rw [Real.exp_add]; ring)
    exact hmul.trans (mul_le_mul (by linarith [le_max_right M₀ M₁]) (Real.exp_le_exp.mpr (by
      linarith [mul_le_mul_of_nonneg_left (by nlinarith [abs_nonneg s.im] :
        |s.im| ≤ (1 + |s.im|) ^ 2) (by positivity : 0 ≤ Real.pi * c)]))
      (by positivity) (by positivity))

private lemma gamma_ratio_convex_bound
    {b₁ b₂ c Q' α A : ℝ} (hc : 0 < c) (hb₁ : 0 < b₁ - c / 2) (hbc : b₁ - b₂ = c)
    (hQ' : 0 < Q' - 1 / 2) (hα : 0 ≤ α)
    (hleft : ∀ s : ℂ, s.re = -1 / 2 →
      ‖Complex.Gamma ((b₁ : ℂ) - (c : ℂ) * s) /
          Complex.Gamma ((b₂ : ℂ) + (c : ℂ) * s)‖ ≤ A * ‖(Q' : ℂ) + s‖ ^ α)
    {s : ℂ} (hlo : -1 / 2 ≤ s.re) (hhi : s.re ≤ 1 / 2) :
    ‖Complex.Gamma ((b₁ : ℂ) - (c : ℂ) * s) / Complex.Gamma ((b₂ : ℂ) + (c : ℂ) * s)‖ ≤
      A ^ (1 / 2 - s.re) * ‖(Q' : ℂ) + s‖ ^ (α * (1 / 2 - s.re)) := by
  let f : ℂ → ℂ := fun z =>
    Complex.Gamma ((b₁ : ℂ) - (c : ℂ) * z) / Complex.Gamma ((b₂ : ℂ) + (c : ℂ) * z)
  have hdiff_all : ∀ z : ℂ, z.re ≤ 1 / 2 → DifferentiableAt ℂ f z := fun z hz => by
    have hg1 : DifferentiableAt ℂ (fun w : ℂ => Complex.Gamma ((b₁ : ℂ) - (c : ℂ) * w)) z :=
      (Complex.differentiableAt_Gamma _ fun m hm => by
        have hmre := congr_arg Complex.re hm
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
          zero_mul, sub_zero, Complex.neg_re, Complex.natCast_re] at hmre
        linarith [mul_le_mul_of_nonneg_left hz hc.le, Nat.cast_nonneg (α := ℝ) m]).comp z
        (differentiableAt_const _ |>.sub (differentiableAt_const _ |>.mul differentiableAt_id))
    have hg2 : DifferentiableAt ℂ (fun w : ℂ => (Complex.Gamma ((b₂ : ℂ) + (c : ℂ) * w))⁻¹) z :=
      (Complex.differentiable_one_div_Gamma _).comp z
        ((differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id))
    simpa only [f, div_eq_mul_inv] using hg1.fun_mul hg2
  have hhol : DiffContOnCl ℂ f {z : ℂ | -1 / 2 < z.re ∧ z.re < 1 / 2} :=
    ⟨fun z hz => (hdiff_all z hz.2.le).differentiableWithinAt,
      ContinuousOn.mono (s := {z : ℂ | -1 / 2 ≤ z.re ∧ z.re ≤ 1 / 2})
        (fun z hz => (hdiff_all z hz.2).continuousAt.continuousWithinAt)
        (((isClosed_le continuous_const Complex.continuous_re).inter
          (isClosed_le Complex.continuous_re continuous_const)).closure_subset_iff.mpr
          fun z hz => ⟨hz.1.le, hz.2.le⟩)⟩
  have hgrowth : ∃ M B₀ : ℝ, ∀ z : ℂ, -1 / 2 < z.re ∧ z.re < 1 / 2 →
      ‖f z‖ ≤ M * Real.exp (B₀ * (1 + |z.im|) ^ 2) := by
    obtain ⟨M₂, B₂, hM₂, hB₂, hinv⟩ := norm_inv_Gamma_linear_shift_quadratic_exp b₂ c hc
    refine ⟨(1 / (b₁ - c / 2) + Real.exp (-1) + 1) * M₂,
      (max (1 + |b₁| + |-c| / 2) |-c| + 1) ^ 2 + B₂, fun z hz => ?_⟩
    have hmul := mul_le_mul (by simpa only [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] using
        norm_Gamma_affine_le_quadratic_exp (a₀ := b₁) (c₀ := -c) hb₁ hz.1.le hz.2.le (by
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
            zero_mul, sub_zero]
          linarith [mul_le_mul_of_nonneg_left hz.2.le hc.le]))
      (hinv z hz.1.le hz.2.le) (norm_nonneg _) (by positivity)
    rw [← norm_mul, ← div_eq_mul_inv] at hmul
    exact hmul.trans_eq (by rw [mul_mul_mul_comm, ← Real.exp_add, ← add_mul])
  have hright : ∀ z : ℂ, z.re = 1 / 2 → ‖f z‖ ≤ 1 * ‖(Q' : ℂ) + z‖ ^ (0 : ℝ) := fun z hz => by
    have hconj : starRingEnd ℂ ((b₁ : ℂ) - (c : ℂ) * z) = (b₂ : ℂ) + (c : ℂ) * z :=
      Complex.ext (by simp [hz]; linarith) (by simp)
    simp only [f, norm_div, Real.rpow_zero, mul_one]
    rw [← Complex.norm_conj, ← Complex.Gamma_conj, hconj]
    exact div_le_one_of_le₀ le_rfl (norm_nonneg _)
  simpa only [f, show ((1 / 2 - s.re) / (1 / 2 - -1 / 2) : ℝ) = 1 / 2 - s.re by ring,
    Real.one_rpow, mul_one, zero_mul, add_zero] using
    Cslib.ForMathlib.Complex.norm_le_on_closed_strip_of_convex_rpow_of_quadratic_exp_growth
      (by norm_num : (-1 / 2 : ℝ) < 1 / 2) (by linarith : 0 < Q' + (-1 / 2)) hα
      hhol hgrowth hleft hright s hlo hhi

private lemma norm_gamma_half_ratio_left_bound (Q : ℝ) {z : ℂ} (hz : z.re = -1 / 2) :
    ‖Complex.Gamma ((((Q + 1) / 2 : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) * z) /
        Complex.Gamma (((Q / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * z)‖ ≤
      (1 / 2 : ℝ) * ‖(Q : ℂ) + z‖ := by
  let w : ℂ := ((Q / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * z
  have hconj :
      starRingEnd ℂ ((((Q + 1) / 2 : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) * z) = w + 1 := by
    apply Complex.ext
    · simp [w, hz, map_ofNat]; ring
    · simp [w, map_ofNat]
  have hnorm : ‖Complex.Gamma (w + 1) / Complex.Gamma w‖ ≤ ‖w‖ := by
    by_cases hw : w = 0
    · simp [hw]
    · rw [Complex.Gamma_add_one w hw, norm_div, norm_mul]
      by_cases hgw : ‖Complex.Gamma w‖ = 0
      · simp [hgw]
      · rw [mul_div_cancel_right₀ _ hgw]
  have hnum : ‖Complex.Gamma ((((Q + 1) / 2 : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) * z)‖ =
      ‖Complex.Gamma (w + 1)‖ := by
    rw [← Complex.norm_conj, ← Complex.Gamma_conj, hconj]
  have hw_norm : ‖w‖ = (1 / 2 : ℝ) * ‖(Q : ℂ) + z‖ := by
    have hw_eq : w = ((1 / 2 : ℝ) : ℂ) * ((Q : ℂ) + z) := by dsimp [w]; push_cast; ring
    rw [hw_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc ‖Complex.Gamma ((((Q + 1) / 2 : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) * z) /
          Complex.Gamma (((Q / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * z)‖
      = ‖Complex.Gamma (w + 1) / Complex.Gamma w‖ := by rw [norm_div, norm_div, hnum]
    _ ≤ ‖w‖ := hnorm
    _ = (1 / 2 : ℝ) * ‖(Q : ℂ) + z‖ := hw_norm

private lemma norm_gamma_one_sub_div_two_le_of_left {Q Q' : ℝ} (hQ : 0 ≤ Q)
    (hQ' : 0 < Q' - 1 / 2)
    (hleft : ∀ z : ℂ, z.re = -1 / 2 →
      ‖Complex.Gamma ((((Q + 1) / 2 : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) * z) /
          Complex.Gamma (((Q / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * z)‖ ≤
        (1 / 2 : ℝ) * ‖(Q' : ℂ) + z‖ ^ (1 : ℝ))
    {s : ℂ} (hlo : -1 / 2 ≤ s.re) (hhi : s.re ≤ 1 / 2) :
    ‖Complex.Gamma (((Q : ℂ) + 1 - s) / 2) / Complex.Gamma (((Q : ℂ) + s) / 2)‖ ≤
      ((1 / 2 : ℝ) * ‖(Q' : ℂ) + s‖) ^ (1 / 2 - s.re) := by
  have hmain := gamma_ratio_convex_bound (b₁ := (Q + 1) / 2) (b₂ := Q / 2) (c := 1 / 2)
    (Q' := Q') (α := 1) (A := 1 / 2) (by norm_num) (by linarith) (by ring) hQ'
    zero_le_one hleft hlo hhi
  have harg1 : (((Q : ℂ) + 1 - s) / 2) = (((Q + 1) / 2 : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) * s := by
    push_cast; ring
  have harg2 : (((Q : ℂ) + s) / 2) = ((Q / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * s := by
    push_cast; ring
  have hrhs : (1 / 2 : ℝ) ^ (1 / 2 - s.re) * ‖(Q' : ℂ) + s‖ ^ (1 * (1 / 2 - s.re)) =
      ((1 / 2 : ℝ) * ‖(Q' : ℂ) + s‖) ^ (1 / 2 - s.re) := by
    rw [one_mul, ← Real.mul_rpow (by norm_num) (norm_nonneg _)]
  rw [harg1, harg2]
  exact hmain.trans_eq hrhs

/-- **Rademacher's Gamma-ratio bound (Lemma 1)** ([Rademacher1959], §5, Lemma 1, eq. (5.1)):
for real `Q ≥ 0` and `s : ℂ` in the closed strip `-1 / 2 ≤ s.re ≤ 1 / 2`,
`‖Γ((Q + 1 - s) / 2) / Γ((Q + s) / 2)‖ ≤ ((1 / 2) * ‖Q + 1 + s‖) ^ (1 / 2 - s.re)`.
Since `0 < ((Q + 1 - s) / 2).re`, at the denominator pole `Q = 0, s = 0` Lean's `x / 0 = 0`
agrees with reciprocal-Gamma continuation `1 / Γ = 0`. -/
theorem norm_gamma_one_sub_div_two_le {Q : ℝ} (hQ : 0 ≤ Q) {s : ℂ}
    (hlo : -1 / 2 ≤ s.re) (hhi : s.re ≤ 1 / 2) :
    ‖Complex.Gamma (((Q : ℂ) + 1 - s) / 2) / Complex.Gamma (((Q : ℂ) + s) / 2)‖ ≤
      ((1 / 2 : ℝ) * ‖(Q : ℂ) + 1 + s‖) ^ (1 / 2 - s.re) := by
  have hleft : ∀ z : ℂ, z.re = -1 / 2 →
      ‖Complex.Gamma ((((Q + 1) / 2 : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) * z) /
          Complex.Gamma (((Q / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * z)‖ ≤
        (1 / 2 : ℝ) * ‖((Q + 1 : ℝ) : ℂ) + z‖ ^ (1 : ℝ) := by
    intro z hz
    have hsq : ‖(Q : ℂ) + z‖ ≤ ‖((Q + 1 : ℝ) : ℂ) + z‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply]
      simp [hz]
      nlinarith [hQ]
    calc _ ≤ (1 / 2 : ℝ) * ‖(Q : ℂ) + z‖ := norm_gamma_half_ratio_left_bound Q hz
      _ ≤ (1 / 2 : ℝ) * ‖((Q + 1 : ℝ) : ℂ) + z‖ ^ (1 : ℝ) := by
          rw [Real.rpow_one]; gcongr
  simpa [Complex.ofReal_add, Complex.ofReal_one, add_assoc] using
    norm_gamma_one_sub_div_two_le_of_left hQ (by linarith) hleft hlo hhi

/-- **Rademacher's sharpened Gamma-ratio bound (Lemma 2)** ([Rademacher1959], §5, Lemma 2,
eq. (5.3), misprinted as `(5.4)` on p. 198 though its proof and remark cite `(5.3)`):
for real `1 / 2 ≤ Q` and `s : ℂ` in the closed strip `-1 / 2 ≤ s.re ≤ 1 / 2`,
`‖Γ((Q + 1 - s) / 2) / Γ((Q + s) / 2)‖ ≤ ((1 / 2) * ‖Q + s‖) ^ (1 / 2 - s.re)`.
Since `0 < ((Q + 1 - s) / 2).re`, at the denominator pole `Q = 1 / 2, s = -1 / 2` both sides
equal `0`, matching reciprocal-Gamma continuation `1 / Γ = 0`. -/
theorem norm_gamma_one_sub_div_two_le_of_half_le {Q : ℝ} (hQ : 1 / 2 ≤ Q) {s : ℂ}
    (hlo : -1 / 2 ≤ s.re) (hhi : s.re ≤ 1 / 2) :
    ‖Complex.Gamma (((Q : ℂ) + 1 - s) / 2) / Complex.Gamma (((Q : ℂ) + s) / 2)‖ ≤
      ((1 / 2 : ℝ) * ‖(Q : ℂ) + s‖) ^ (1 / 2 - s.re) := by
  have hstrict : ∀ Q₀ : ℝ, 1 / 2 < Q₀ →
      ‖Complex.Gamma (((Q₀ : ℂ) + 1 - s) / 2) / Complex.Gamma (((Q₀ : ℂ) + s) / 2)‖ ≤
        ((1 / 2 : ℝ) * ‖(Q₀ : ℂ) + s‖) ^ (1 / 2 - s.re) := fun Q₀ hQ₀ =>
    norm_gamma_one_sub_div_two_le_of_left (by linarith) (by linarith)
      (fun z hz => by simpa only [Real.rpow_one] using norm_gamma_half_ratio_left_bound Q₀ hz)
      hlo hhi
  rcases eq_or_lt_of_le hQ with rfl | hQ_gt
  · let fL : ℝ → ℝ := fun ε =>
      ‖Complex.Gamma (((((1 / 2 + ε : ℝ) : ℂ) + 1 - s) / 2)) *
        (Complex.Gamma (((((1 / 2 + ε : ℝ) : ℂ) + s) / 2)))⁻¹‖
    let fR : ℝ → ℝ := fun ε => ((1 / 2 : ℝ) * ‖((1 / 2 + ε : ℝ) : ℂ) + s‖) ^ (1 / 2 - s.re)
    have htL : Filter.Tendsto fL (nhdsWithin 0 (Set.Ioi 0)) (nhds (fL 0)) := by
      refine (ContinuousAt.tendsto (ContinuousAt.norm ?_)).mono_left nhdsWithin_le_nhds
      refine ContinuousAt.mul ?_ ?_
      · refine (Complex.continuousAt_Gamma _ fun m hm => ?_).comp (by fun_prop)
        have hre : 0 < (((1 / 2 + (0 : ℝ) : ℝ) : ℂ) + 1 - s).re / 2 := by
          simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.sub_re]
          linarith
        have hmre := congr_arg Complex.re hm
        simp only [Complex.div_ofNat_re, Complex.neg_re, Complex.natCast_re] at hmre
        linarith [Nat.cast_nonneg (α := ℝ) m]
      · exact (Complex.differentiable_one_div_Gamma.continuous.continuousAt).comp (by fun_prop)
    have htR : Filter.Tendsto fR (nhdsWithin 0 (Set.Ioi 0)) (nhds (fR 0)) := by
      refine (ContinuousAt.tendsto ?_).mono_left nhdsWithin_le_nhds
      exact ((Real.continuousAt_rpow_const _ _ (Or.inr (by linarith))).comp (by fun_prop))
    have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), fL ε ≤ fR ε := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      simpa only [fL, fR, div_eq_mul_inv] using
        hstrict (1 / 2 + ε) (by linarith [Set.mem_Ioi.mp hε])
    simpa only [fL, fR, add_zero, div_eq_mul_inv] using le_of_tendsto_of_tendsto htL htR hev
  · exact hstrict Q hQ_gt

/-- **Rademacher's Gamma-ratio bound (Lemma 3)** ([Rademacher1959], §5, Lemma 3, eq. (5.4)):
for real `Q ≥ 0` and `s : ℂ` in the closed strip `-1 / 2 ≤ s.re ≤ 1 / 2`,
`‖Γ(Q + 1 - s) / Γ(Q + s)‖ ≤ ‖Q + 1 + s‖ ^ (1 - 2 * s.re)`.
Since `0 < (Q + 1 - s).re`, at the denominator pole `Q = 0, s = 0` Lean's `x / 0 = 0`
agrees with reciprocal-Gamma continuation `1 / Γ = 0`. -/
theorem norm_gamma_one_sub_div_le {Q : ℝ} (hQ : 0 ≤ Q) {s : ℂ}
    (hlo : -1 / 2 ≤ s.re) (hhi : s.re ≤ 1 / 2) :
    ‖Complex.Gamma ((Q : ℂ) + 1 - s) / Complex.Gamma ((Q : ℂ) + s)‖ ≤
      ‖(Q : ℂ) + 1 + s‖ ^ (1 - 2 * s.re) := by
  have hleft : ∀ z : ℂ, z.re = -1 / 2 →
      ‖Complex.Gamma (((Q + 1 : ℝ) : ℂ) - ((1 : ℝ) : ℂ) * z) /
          Complex.Gamma ((Q : ℂ) + ((1 : ℝ) : ℂ) * z)‖ ≤
        1 * ‖((Q + 1 : ℝ) : ℂ) + z‖ ^ (2 : ℝ) := by
    intro z hz
    let w : ℂ := (Q : ℂ) + z
    have hconj : starRingEnd ℂ (((Q + 1 : ℝ) : ℂ) - ((1 : ℝ) : ℂ) * z) = w + 1 + 1 := by
      apply Complex.ext
      · simp [w, hz]; ring
      · simp [w]
    have hw1 : w + 1 ≠ 0 := fun h => by
      have := congr_arg Complex.re h
      simp [w, hz] at this
      linarith
    have hnum : ‖Complex.Gamma (((Q + 1 : ℝ) : ℂ) - ((1 : ℝ) : ℂ) * z)‖ =
        ‖Complex.Gamma (w + 1 + 1)‖ := by
      rw [← Complex.norm_conj, ← Complex.Gamma_conj, hconj]
    have hden : Complex.Gamma ((Q : ℂ) + ((1 : ℝ) : ℂ) * z) = Complex.Gamma w := by simp [w]
    have hnorm : ‖Complex.Gamma (w + 1 + 1) / Complex.Gamma w‖ ≤ ‖w + 1‖ * ‖w‖ := by
      by_cases hw : w = 0
      · simp [hw]
      · rw [Complex.Gamma_add_one (w + 1) hw1, Complex.Gamma_add_one w hw, norm_div, norm_mul,
          norm_mul, ← mul_assoc]
        have hgw : Complex.Gamma w ≠ 0 := fun h => by
          obtain ⟨m, hm⟩ := (Complex.Gamma_eq_zero_iff _).mp h
          cases m with
          | zero => exact hw (by simpa using hm)
          | succ k =>
            have hre : w.re = -((k : ℝ) + 1) := by simp [hm]
            have hw_re : -1 / 2 ≤ w.re := by simp [w, hz]; linarith
            linarith
        exact (mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hgw)).le
    have hw_le : ‖w‖ ≤ ‖((Q + 1 : ℝ) : ℂ) + z‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply]
      simp [w, hz]
      nlinarith [hQ]
    have hw1_eq : w + 1 = ((Q + 1 : ℝ) : ℂ) + z := by dsimp [w]; push_cast; ring
    calc ‖Complex.Gamma (((Q + 1 : ℝ) : ℂ) - ((1 : ℝ) : ℂ) * z) /
            Complex.Gamma ((Q : ℂ) + ((1 : ℝ) : ℂ) * z)‖
        = ‖Complex.Gamma (w + 1 + 1) / Complex.Gamma w‖ := by rw [norm_div, norm_div, hnum, hden]
      _ ≤ ‖w + 1‖ * ‖w‖ := hnorm
      _ ≤ ‖((Q + 1 : ℝ) : ℂ) + z‖ * ‖((Q + 1 : ℝ) : ℂ) + z‖ := by rw [hw1_eq]; gcongr
      _ = 1 * ‖((Q + 1 : ℝ) : ℂ) + z‖ ^ (2 : ℝ) := by
          rw [one_mul, ← sq, ← Real.rpow_natCast]; norm_num
  have hmain := gamma_ratio_convex_bound (b₁ := Q + 1) (b₂ := Q) (c := 1) (Q' := Q + 1)
    (α := 2) (A := 1) zero_lt_one (by linarith) (by ring) (by linarith) (by norm_num)
    hleft hlo hhi
  have harg1 : (Q : ℂ) + 1 - s = ((Q + 1 : ℝ) : ℂ) - ((1 : ℝ) : ℂ) * s := by push_cast; ring
  have harg2 : (Q : ℂ) + s = (Q : ℂ) + ((1 : ℝ) : ℂ) * s := by push_cast; ring
  have hexp : 2 * (1 / 2 - s.re) = 1 - 2 * s.re := by ring
  rw [harg1, harg2]
  simpa only [Real.one_rpow, one_mul, hexp, Complex.ofReal_add, Complex.ofReal_one] using hmain

end Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma
