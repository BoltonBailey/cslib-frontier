/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, `Mathlib.Analysis.Complex.PhragmenLindelof`)

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Defs.Basic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Hyperbolic
import CslibFrontier.Foundations.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Sided Harmonic Extension Helper on the Unit Strip

Constructs the one-sided Poisson-integral holomorphic strip extension helper used by
`Cslib.ForMathlib.Complex.rademacher_strip_interpolant` on `{z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1}`
(specializing [Rademacher1959], §2, eqs. (2.4)–(2.7) and (2.51)–(2.53), pp. 192–194, to zero
right-boundary datum on `Re z = 1`):

## Main results

* `Cslib.ForMathlib.Complex.exists_strip_harmonic_holomorphic_extension`: given real left-boundary
  data `f` on `Re z = 0` with continuous bounded derivative `f'` and logarithmic vertical growth
  `O(1 + Real.log (1 + |y|))`, constructs a continuous function `h : ℂ → ℂ` holomorphic on
  `{0 < z.re ∧ z.re < 1}` with `(h (t * I)).re = f t`, `(h (1 + t * I)).re = 0`, and uniform
  logarithmic real-part growth `O(1 + Real.log (1 + |z.im|))` on the closed strip `0 ≤ z.re ≤ 1`.
  (The general two-sided extension in [Rademacher1959] eqs. (2.51)–(2.53) allows nonzero
  continuous right-boundary data under exponential-weighted integrability and is not formalized.)

## References

* [Rademacher1959], §2, eqs. (2.4)–(2.7) and (2.51)–(2.53) (pp. 192–194).
-/

public section

open Complex Filter MeasureTheory Real Set
open scoped Asymptotics Real Topology

namespace Cslib.ForMathlib.Complex

/-! ### Elementary strip-geometry and hyperbolic helpers -/

private lemma cos_pi_mul_lt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Real.cos (π * x) < 1 := by
  rw [← Real.cos_zero]
  exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
    ⟨(mul_pos Real.pi_pos hx0).le, by nlinarith [Real.pi_pos]⟩ (mul_pos Real.pi_pos hx0)

private lemma neg_one_lt_cos_pi_mul {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    -1 < Real.cos (π * x) := by
  rw [← Real.cos_pi]
  exact Real.strictAntiOn_cos ⟨(mul_pos Real.pi_pos hx0).le, by nlinarith [Real.pi_pos]⟩
    ⟨Real.pi_pos.le, le_rfl⟩ (by nlinarith [Real.pi_pos])

private lemma exp_pi_abs_div_two_le_cosh (y : ℝ) :
    Real.exp (π * |y|) / 2 ≤ Real.cosh (π * y) := by
  simpa [abs_mul, abs_of_pos Real.pi_pos] using
    Cslib.ForMathlib.Real.exp_abs_div_two_le_cosh (π * y)

private lemma cosh_sub_cos_ge {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (y : ℝ) :
    ((1 - Real.cos (π * x)) / 4) * Real.exp (π * |y|) ≤
      Real.cosh (π * y) - Real.cos (π * x) := by
  have hcos_lt := cos_pi_mul_lt_one hx0 hx1
  have hcos_gt := neg_one_lt_cos_pi_mul hx0 hx1
  have hu : 1 ≤ Real.cosh (π * y) := Real.one_le_cosh _
  have hcosh_lb := exp_pi_abs_div_two_le_cosh y
  have h1 : ((1 - Real.cos (π * x)) / 2) * Real.cosh (π * y) ≤
      Real.cosh (π * y) - Real.cos (π * x) := by
    by_cases hnonneg : 0 ≤ Real.cos (π * x) <;> nlinarith
  have : 0 < 1 - Real.cos (π * x) := sub_pos.mpr hcos_lt
  nlinarith

private lemma integrable_exp_neg_pi_abs : Integrable (fun y : ℝ => Real.exp (-π * |y|)) :=
  Cslib.ForMathlib.MeasureTheory.integrable_exp_neg_mul_abs Real.pi_pos

/-! ### Strip Poisson kernel and holomorphic extension -/

/-- Rademacher's Poisson kernel `ω(x, y) = sin(π x) / (2 * (cosh(π y) - cos(π x)))`
([Rademacher1959], eq. (2.51), p. 193). -/
private noncomputable def stripPoissonRealKernel (x y : ℝ) : ℝ :=
  Real.sin (π * x) / (2 * (Real.cosh (π * y) - Real.cos (π * x)))

/-- Holomorphic kernel on `{z : ℂ | 0 < z.re ∧ z.re < 1}` whose real part equals
`stripPoissonRealKernel z.re (z.im - y)` and which decays like `exp (-π |y|)` as `|y| → ∞`. -/
private noncomputable def stripPoissonHolomKernel (z : ℂ) (y : ℝ) : ℂ :=
  (I / 2) * ((Complex.exp (I * π * z + π * y) + 1) / (Complex.exp (I * π * z + π * y) - 1)) -
    (I / 2) * (Real.tanh (π * y) : ℂ)

private lemma stripPoisson_denom_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (y : ℝ) :
    0 < Real.cosh (π * y) - Real.cos (π * x) := by
  linarith [Real.one_le_cosh (π * y), cos_pi_mul_lt_one hx0 hx1]

private lemma stripPoissonRealKernel_nonneg {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (y : ℝ) :
    0 ≤ stripPoissonRealKernel x y := by
  have hsin : 0 < Real.sin (π * x) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx0) (by nlinarith [Real.pi_pos])
  exact div_nonneg hsin.le (mul_pos two_pos (stripPoisson_denom_pos hx0 hx1 y)).le

private lemma normSq_cexp_strip_sub_one (z : ℂ) (y : ℝ) :
    Complex.normSq (Complex.exp (I * π * z + π * y) - 1) =
      Real.exp (π * (y - z.im)) ^ 2 -
        2 * Real.exp (π * (y - z.im)) * Real.cos (π * z.re) + 1 := by
  have hre : (I * π * z + π * y).re = π * (y - z.im) := by simp; ring
  have him : (I * π * z + π * y).im = π * z.re := by simp
  rw [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
    Complex.exp_re, Complex.exp_im, hre, him, sub_zero]
  nlinarith [Real.sin_sq_add_cos_sq (π * z.re)]

private lemma cexp_strip_im_pos {z : ℂ} (hz0 : 0 < z.re) (hz1 : z.re < 1) (y : ℝ) :
    0 < (Complex.exp (I * π * z + π * y)).im := by
  have him : (I * π * z + π * y).im = π * z.re := by simp
  rw [Complex.exp_im, him]
  have hsin : 0 < Real.sin (π * z.re) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hz0) (by nlinarith [Real.pi_pos])
  exact mul_pos (Real.exp_pos _) hsin

private lemma cexp_strip_sub_one_ne_zero {z : ℂ} (hz0 : 0 < z.re) (hz1 : z.re < 1) (y : ℝ) :
    Complex.exp (I * π * z + π * y) - 1 ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.one_im, Complex.zero_im, sub_zero] at him
  exact (cexp_strip_im_pos hz0 hz1 y).ne' him

private lemma stripPoissonHolomKernel_re {z : ℂ} (hz0 : 0 < z.re) (hz1 : z.re < 1) (y : ℝ) :
    (stripPoissonHolomKernel z y).re = stripPoissonRealKernel z.re (z.im - y) := by
  set r : ℝ := Real.exp (π * (y - z.im))
  set θ : ℝ := π * z.re
  have hr : 0 < r := Real.exp_pos _
  set w : ℂ := Complex.exp (I * π * z + π * y)
  have hnormSq : Complex.normSq (w - 1) = 2 * r * (Real.cosh (π * (z.im - y)) - Real.cos θ) := by
    have hcosh : Real.cosh (π * (z.im - y)) = (r⁻¹ + r) / 2 := by
      rw [Real.cosh_eq, show π * (z.im - y) = -(π * (y - z.im)) by ring, Real.exp_neg, neg_neg]
    rw [normSq_cexp_strip_sub_one, hcosh]
    field_simp [hr.ne']
    ring
  have hquot_im : ((w + 1) / (w - 1)).im = (-2 * r * Real.sin θ) / Complex.normSq (w - 1) := by
    have hre : (I * π * z + π * y).re = π * (y - z.im) := by simp; ring
    have him : (I * π * z + π * y).im = π * z.re := by simp
    have hw_re : w.re = r * Real.cos θ := by rw [show w = Complex.exp (I * π * z + π * y) from rfl,
      Complex.exp_re, hre, him]
    have hw_im : w.im = r * Real.sin θ := by rw [show w = Complex.exp (I * π * z + π * y) from rfl,
      Complex.exp_im, hre, him]
    rw [Complex.div_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, hw_re, hw_im]
    ring_nf
  have htanh : ((I / 2) * (Real.tanh (π * y) : ℂ)).re = 0 := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    simp
  have hre : (stripPoissonHolomKernel z y).re = -((w + 1) / (w - 1)).im / 2 := by
    rw [stripPoissonHolomKernel, Complex.sub_re, htanh, sub_zero, Complex.mul_re]
    simp [w]
    ring
  rw [hre, hquot_im, hnormSq, stripPoissonRealKernel]
  have hden := (stripPoisson_denom_pos hz0 hz1 (z.im - y)).ne'
  rw [show θ = π * z.re from rfl] at *
  field_simp [hr.ne', hden]

private lemma hasDerivAt_stripPoissonRealKernel_antideriv {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (y : ℝ) :
    HasDerivAt
      (fun u : ℝ => (1 / π) * Real.arctan (Real.tan (π * (1 - x) / 2) * Real.tanh (π * u / 2)))
      (stripPoissonRealKernel x y) y := by
  set α : ℝ := π * x / 2
  have hsin_α : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by dsimp [α]; nlinarith [Real.pi_pos])
  have htan : Real.tan (π * (1 - x) / 2) = Real.cos α / Real.sin α := by
    rw [show π * (1 - x) / 2 = π / 2 - α by dsimp [α]; ring, Real.tan_pi_div_two_sub,
      Real.tan_eq_sin_div_cos, inv_div]
  have htanh : HasDerivAt (fun u : ℝ => Real.tanh (π * u / 2))
      ((π / 2) / Real.cosh (π * y / 2) ^ 2) y := by
    have hd := ((Real.hasDerivAt_sinh (π * y / 2)).div (Real.hasDerivAt_cosh (π * y / 2))
      (Real.cosh_pos _).ne').comp y (((hasDerivAt_id y).const_mul π).div_const 2)
    rw [show (Real.sinh / Real.cosh : ℝ → ℝ) = Real.tanh from
      funext fun u => (Real.tanh_eq_sinh_div_cosh u).symm] at hd
    refine hd.congr_deriv ?_
    field_simp [(Real.cosh_pos (π * y / 2)).ne']
    nlinarith [Real.cosh_sq_sub_sinh_sq (π * y / 2)]
  refine (((Real.hasDerivAt_arctan _).comp y
    (htanh.const_mul (Real.tan (π * (1 - x) / 2)))).const_mul (1 / π)).congr_deriv ?_
  rw [htan, Real.tanh_eq_sinh_div_cosh, stripPoissonRealKernel,
    show Real.sin (π * x) = 2 * Real.sin α * Real.cos α by
      simpa [α, show 2 * α = π * x by dsimp [α]; ring] using Real.sin_two_mul α,
    show Real.cosh (π * y) - Real.cos (π * x) =
        2 * (Real.sin α ^ 2 * Real.cosh (π * y / 2) ^ 2 +
          Real.cos α ^ 2 * Real.sinh (π * y / 2) ^ 2) by
      have h1 := Real.cosh_two_mul (π * y / 2)
      have h2 := Real.cos_two_mul α
      rw [show 2 * (π * y / 2) = π * y by ring] at h1
      rw [show 2 * α = π * x by dsimp [α]; ring] at h2
      nlinarith [Real.cosh_sq_sub_sinh_sq (π * y / 2), Real.sin_sq_add_cos_sq α]]
  have hden : 0 < Real.sin α ^ 2 * Real.cosh (π * y / 2) ^ 2 +
      Real.cos α ^ 2 * Real.sinh (π * y / 2) ^ 2 := by positivity
  field_simp [Real.pi_ne_zero, hsin_α.ne', (Real.cosh_pos (π * y / 2)).ne', hden.ne']

private lemma integrable_stripPoissonRealKernel {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Integrable (stripPoissonRealKernel x) := by
  have hcont : Continuous (stripPoissonRealKernel x) :=
    continuous_const.div (continuous_const.mul ((Real.continuous_cosh.comp
      (continuous_const.mul continuous_id)).sub continuous_const))
      fun y => (mul_pos two_pos (stripPoisson_denom_pos hx0 hx1 y)).ne'
  have hden_pos : 0 < 1 - Real.cos (π * x) := sub_pos.mpr (cos_pi_mul_lt_one hx0 hx1)
  have hsin : 0 < Real.sin (π * x) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx0) (by nlinarith [Real.pi_pos])
  refine (integrable_exp_neg_pi_abs.const_mul
    (Real.sin (π * x) / ((1 - Real.cos (π * x)) / 2))).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (stripPoissonRealKernel_nonneg hx0 hx1 y)]
  have hlb := cosh_sub_cos_ge hx0 hx1 y
  calc Real.sin (π * x) / (2 * (Real.cosh (π * y) - Real.cos (π * x)))
      ≤ Real.sin (π * x) / (2 * (((1 - Real.cos (π * x)) / 4) * Real.exp (π * |y|))) := by
        gcongr
    _ = (Real.sin (π * x) / ((1 - Real.cos (π * x)) / 2)) * Real.exp (-π * |y|) := by
        rw [neg_mul, Real.exp_neg]
        field_simp [hden_pos.ne', (Real.exp_pos (π * |y|)).ne']
        norm_num

private lemma integral_stripPoissonRealKernel {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ∫ y : ℝ, stripPoissonRealKernel x y = 1 - x := by
  let F : ℝ → ℝ := fun u =>
    (1 / π) * Real.arctan (Real.tan (π * (1 - x) / 2) * Real.tanh (π * u / 2))
  have htop : Tendsto F atTop (𝓝 ((1 - x) / 2 : ℝ)) := by
    have ht : Tendsto (fun u : ℝ => Real.tanh (π * u / 2)) atTop (𝓝 (1 : ℝ)) :=
      Cslib.ForMathlib.Real.tendsto_tanh_atTop.comp
        ((tendsto_id.const_mul_atTop (half_pos Real.pi_pos)).congr fun _ => by
          simp only [id_eq]; ring)
    have hval : (1 / π) * Real.arctan (Real.tan (π * (1 - x) / 2) * 1) = (1 - x) / 2 := by
      rw [mul_one, Real.arctan_tan (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])]
      field_simp [Real.pi_ne_zero]
    exact hval ▸ ((Real.continuous_arctan.tendsto _).comp
      (ht.const_mul (Real.tan (π * (1 - x) / 2)))).const_mul (1 / π)
  have hbot : Tendsto F atBot (𝓝 (-(1 - x) / 2 : ℝ)) := by
    have hneg : (fun u : ℝ => -F (-u)) = F := funext fun u => by
      dsimp [F]
      rw [show π * (-u) / 2 = -(π * u / 2) by ring, Real.tanh_neg, mul_neg, Real.arctan_neg]
      ring
    rw [← hneg, show -(1 - x) / 2 = -((1 - x) / 2) by ring]
    exact (htop.comp tendsto_neg_atBot_atTop).neg
  linarith [integral_of_hasDerivAt_of_tendsto
    (hasDerivAt_stripPoissonRealKernel_antideriv hx0 hx1)
    (integrable_stripPoissonRealKernel hx0 hx1) hbot htop]

private lemma stripPoissonHolomKernel_eq_sub {z : ℂ} (hz0 : 0 < z.re) (hz1 : z.re < 1) (y : ℝ) :
    stripPoissonHolomKernel z y =
      I * (Complex.exp (I * π * z + π * y) / (Complex.exp (I * π * z + π * y) - 1) -
        ((Real.exp (2 * π * y) / (Real.exp (2 * π * y) + 1) : ℝ) : ℂ)) := by
  have htanh :
      Real.tanh (π * y) = 2 * (Real.exp (2 * π * y) / (Real.exp (2 * π * y) + 1)) - 1 := by
    have h := Real.tanh_half_eq_exp_sub_one_div (2 * π * y)
    rw [show 2 * π * y / 2 = π * y by ring] at h
    rw [h]
    have hpos : 0 < Real.exp (2 * π * y) + 1 := by positivity
    field_simp [hpos.ne']
    ring
  rw [stripPoissonHolomKernel, htanh]
  set w : ℂ := Complex.exp (I * π * z + π * y)
  set e : ℂ := ((Real.exp (2 * π * y) : ℝ) : ℂ)
  have hw : w - 1 ≠ 0 := cexp_strip_sub_one_ne_zero hz0 hz1 y
  have he : e + 1 ≠ 0 := by dsimp [e]; norm_cast; positivity
  have hcast : ((2 * (Real.exp (2 * π * y) / (Real.exp (2 * π * y) + 1)) - 1 : ℝ) : ℂ) =
      2 * (e / (e + 1)) - 1 := by simp [e]
  have hcast2 : ((Real.exp (2 * π * y) / (Real.exp (2 * π * y) + 1) : ℝ) : ℂ) = e / (e + 1) := by
    simp [e]
  rw [hcast, hcast2]
  field_simp [hw, he]
  ring

private lemma abs_cos_pi_mul_le {x₀ x₁ x : ℝ} (hx₀ : 0 < x₀) (hx₁ : x₁ < 1)
    (hx_lo : x₀ ≤ x) (hx_hi : x ≤ x₁) :
    |Real.cos (π * x)| ≤ max |Real.cos (π * x₀)| |Real.cos (π * x₁)| := by
  have hx₀1 : x₀ ≤ 1 := hx_lo.trans (hx_hi.trans hx₁.le)
  have hanti : AntitoneOn Real.cos (Icc 0 π) := Real.strictAntiOn_cos.antitoneOn
  have hle1 : Real.cos (π * x) ≤ Real.cos (π * x₀) :=
    hanti ⟨mul_nonneg Real.pi_pos.le hx₀.le, mul_le_of_le_one_right Real.pi_pos.le hx₀1⟩
      ⟨mul_nonneg Real.pi_pos.le (hx₀.le.trans hx_lo),
        mul_le_of_le_one_right Real.pi_pos.le (hx_hi.trans hx₁.le)⟩
      (mul_le_mul_of_nonneg_left hx_lo Real.pi_pos.le)
  have hle2 : Real.cos (π * x₁) ≤ Real.cos (π * x) :=
    hanti ⟨mul_nonneg Real.pi_pos.le (hx₀.le.trans hx_lo),
        mul_le_of_le_one_right Real.pi_pos.le (hx_hi.trans hx₁.le)⟩
      ⟨mul_nonneg Real.pi_pos.le (hx₀.le.trans (hx_lo.trans hx_hi)),
        mul_le_of_le_one_right Real.pi_pos.le hx₁.le⟩
      (mul_le_mul_of_nonneg_left hx_hi Real.pi_pos.le)
  rw [abs_le]
  exact ⟨(neg_le_neg (le_max_right _ _)).trans ((neg_abs_le (Real.cos (π * x₁))).trans hle2),
    hle1.trans ((le_abs_self _).trans (le_max_left _ _))⟩

private lemma max_abs_cos_pi_mul_lt_one {x₀ x₁ : ℝ} (hx₀ : 0 < x₀) (hx₀₁ : x₀ ≤ x₁)
    (hx₁ : x₁ < 1) : max |Real.cos (π * x₀)| |Real.cos (π * x₁)| < 1 :=
  max_lt
    (abs_lt.mpr ⟨neg_one_lt_cos_pi_mul hx₀ (hx₀₁.trans_lt hx₁),
      cos_pi_mul_lt_one hx₀ (hx₀₁.trans_lt hx₁)⟩)
    (abs_lt.mpr ⟨neg_one_lt_cos_pi_mul (hx₀.trans_le hx₀₁) hx₁,
      cos_pi_mul_lt_one (hx₀.trans_le hx₀₁) hx₁⟩)

private lemma norm_cexp_strip_sub_one_sq_ge {x₀ x₁ : ℝ} (hx₀ : 0 < x₀) (hx₁ : x₁ < 1)
    {z : ℂ} (hz_lo : x₀ ≤ z.re) (hz_hi : z.re ≤ x₁) (y : ℝ) :
    (1 - max |Real.cos (π * x₀)| |Real.cos (π * x₁)|) *
        (Real.exp (π * (y - z.im)) ^ 2 + 1) ≤
      ‖Complex.exp (I * π * z + π * y) - 1‖ ^ 2 := by
  set r : ℝ := Real.exp (π * (y - z.im))
  set c₀ : ℝ := max |Real.cos (π * x₀)| |Real.cos (π * x₁)|
  have hcos : Real.cos (π * z.re) ≤ c₀ :=
    (le_abs_self _).trans (abs_cos_pi_mul_le hx₀ hx₁ hz_lo hz_hi)
  have hc₀ : 0 ≤ c₀ := le_trans (abs_nonneg _) (le_max_left _ _)
  rw [← Complex.normSq_eq_norm_sq, normSq_cexp_strip_sub_one]
  nlinarith [sq_nonneg (r - 1), (Real.exp_pos (π * (y - z.im))).le]

private lemma exp_pi_sub_le_of_nonpos {T y : ℝ} {z : ℂ} (hz : |z.im| ≤ T) (hy : y ≤ 0) :
    Real.exp (π * (y - z.im)) ≤ Real.exp (π * max T 0) * Real.exp (-π * |y|) := by
  rw [abs_of_nonpos hy, ← Real.exp_add]
  exact Real.exp_le_exp.mpr
    (by nlinarith [Real.pi_pos, (abs_le.mp (hz.trans (le_max_left T 0))).1])

private lemma exp_pi_sub_inv_le_of_pos {T y : ℝ} {z : ℂ} (hz : |z.im| ≤ T) (hy : 0 < y) :
    (Real.exp (π * (y - z.im)))⁻¹ ≤ Real.exp (π * max T 0) * Real.exp (-π * |y|) := by
  rw [← Real.exp_neg, abs_of_pos hy, ← Real.exp_add]
  exact Real.exp_le_exp.mpr
    (by nlinarith [Real.pi_pos, (abs_le.mp (hz.trans (le_max_left T 0))).2])

private lemma norm_stripPoissonHolomKernel_le {x₀ x₁ T : ℝ} (hx₀ : 0 < x₀) (hx₀₁ : x₀ ≤ x₁)
    (hx₁ : x₁ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, x₀ ≤ z.re → z.re ≤ x₁ → |z.im| ≤ T → ∀ y : ℝ,
      ‖stripPoissonHolomKernel z y‖ ≤ C * Real.exp (-π * |y|) := by
  set c₀ : ℝ := max |Real.cos (π * x₀)| |Real.cos (π * x₁)|
  have hm : 0 < 1 - c₀ := sub_pos.mpr (max_abs_cos_pi_mul_lt_one hx₀ hx₀₁ hx₁)
  let C : ℝ := ((Real.sqrt (1 - c₀))⁻¹ + 1) * Real.exp (π * max T 0)
  refine ⟨C, by positivity, fun z hz_lo hz_hi hz_im y => ?_⟩
  set r : ℝ := Real.exp (π * (y - z.im))
  set w : ℂ := Complex.exp (I * π * z + π * y)
  have hr_norm : ‖w‖ = r := (Complex.norm_exp _).trans (congrArg Real.exp (by
    simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring))
  have hsqrt_le : Real.sqrt (1 - c₀) * Real.sqrt (r ^ 2 + 1) ≤ ‖w - 1‖ :=
    (Real.sqrt_mul hm.le _).symm.trans_le ((Real.sqrt_le_sqrt
      (norm_cexp_strip_sub_one_sq_ge hx₀ hx₁ hz_lo hz_hi y)).trans_eq
      (Real.sqrt_sq (norm_nonneg _)))
  have hC_ge : (Real.sqrt (1 - c₀))⁻¹ * Real.exp (π * max T 0) + 1 ≤ C := by
    dsimp [C]; nlinarith [Real.one_le_exp (mul_nonneg Real.pi_pos.le (le_max_right T 0))]
  rw [stripPoissonHolomKernel_eq_sub (hx₀.trans_le hz_lo) (hz_hi.trans_lt hx₁), norm_mul, norm_I,
    one_mul]
  by_cases hy : y ≤ 0
  · have h1 : ‖w / (w - 1)‖ ≤ (Real.sqrt (1 - c₀))⁻¹ * r := by
      rw [norm_div, hr_norm, div_eq_mul_inv, mul_comm r]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (Real.sqrt_pos.mpr hm)
        ((le_mul_of_one_le_right (Real.sqrt_nonneg _) (Real.sqrt_one.symm.trans_le
          (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg r])))).trans hsqrt_le)) (Real.exp_pos _).le
    have h2 : ‖((Real.exp (2 * π * y) / (Real.exp (2 * π * y) + 1) : ℝ) : ℂ)‖ ≤
        Real.exp (-π * |y|) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), abs_of_nonpos hy]
      exact (div_le_self (Real.exp_pos _).le (by linarith [Real.exp_pos (2 * π * y)])).trans
        (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos]))
    have hmul := mul_le_mul_of_nonneg_left (exp_pi_sub_le_of_nonpos hz_im hy)
      (by positivity : 0 ≤ (Real.sqrt (1 - c₀))⁻¹)
    exact ((norm_sub_le _ _).trans (add_le_add h1 h2)).trans
      (by nlinarith [Real.exp_pos (-π * |y|)])
  · push Not at hy
    let e : ℝ := Real.exp (2 * π * y)
    have hrew : w / (w - 1) - ((e / (e + 1) : ℝ) : ℂ) = (w - 1)⁻¹ + (((e + 1)⁻¹ : ℝ) : ℂ) := by
      have hw1 : w - 1 ≠ 0 := cexp_strip_sub_one_ne_zero (hx₀.trans_le hz_lo) (hz_hi.trans_lt hx₁) y
      have he1 : (e : ℂ) + 1 ≠ 0 := by exact_mod_cast (by positivity : e + 1 ≠ 0)
      push_cast
      field_simp [hw1, he1]
      ring
    have h1 : ‖(w - 1)⁻¹‖ ≤ (Real.sqrt (1 - c₀))⁻¹ * r⁻¹ := by
      rw [norm_inv]
      exact (inv_anti₀ (by positivity) ((mul_le_mul_of_nonneg_left ((Real.sqrt_sq
        (Real.exp_pos _).le).symm.trans_le (Real.sqrt_le_sqrt (by linarith)))
        (Real.sqrt_nonneg _)).trans hsqrt_le)).trans_eq (mul_inv _ _)
    have h2 : ‖(((e + 1)⁻¹ : ℝ) : ℂ)‖ ≤ Real.exp (-π * |y|) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), abs_of_pos hy]
      exact (inv_anti₀ (Real.exp_pos _) (by linarith)).trans
        ((Real.exp_neg _).symm.trans_le (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])))
    have hmul := mul_le_mul_of_nonneg_left (exp_pi_sub_inv_le_of_pos hz_im hy)
      (by positivity : 0 ≤ (Real.sqrt (1 - c₀))⁻¹)
    rw [hrew]
    exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans
      (by nlinarith [Real.exp_pos (-π * |y|)])

private noncomputable def stripPoissonIntegral (f : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ y : ℝ, stripPoissonHolomKernel z y * (f y : ℂ)

private lemma integrable_one_add_abs_mul_exp_neg_pi_abs :
    Integrable (fun y : ℝ => (1 + |y|) * Real.exp (-π * |y|)) := by
  have hcont : Continuous (fun y : ℝ => (1 + |y|) * Real.exp (-π * |y|)) := by fun_prop
  have hexp : Integrable (fun y : ℝ => Real.exp (-(π - 1) * |y|)) :=
    Cslib.ForMathlib.MeasureTheory.integrable_exp_neg_mul_abs
      (by linarith [Real.pi_gt_three] : 0 < π - 1)
  refine (hexp.const_mul 2).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : 1 + |y| ≤ 2 * Real.exp |y| := by
    linarith [Real.add_one_le_exp |y|, Real.one_le_exp (abs_nonneg y)]
  calc (1 + |y|) * Real.exp (-π * |y|) ≤ (2 * Real.exp |y|) * Real.exp (-π * |y|) := by gcongr
    _ = 2 * Real.exp (-(π - 1) * |y|) := by rw [mul_assoc, ← Real.exp_add]; ring_nf

private lemma abs_le_mul_one_add_abs {f : ℝ → ℝ} {C : ℝ}
    (hf : ∀ y : ℝ, |f y| ≤ C * (1 + Real.log (1 + |y|))) (y : ℝ) (hC : 0 ≤ C) :
    |f y| ≤ C * (1 + |y|) :=
  (hf y).trans (mul_le_mul_of_nonneg_left
    (by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + |y|)]) hC)

private lemma continuous_tanh_mul : Continuous (fun y : ℝ => Real.tanh (π * y)) := by
  simp_rw [Real.tanh_eq_sinh_div_cosh]
  exact Continuous.div (by fun_prop) (by fun_prop) fun y => (Real.cosh_pos _).ne'

private lemma integrable_stripPoissonHolomKernel_mul {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf_cont : Continuous f) (hf_bound : ∀ y : ℝ, |f y| ≤ C * (1 + Real.log (1 + |y|)))
    {z : ℂ} (hz0 : 0 < z.re) (hz1 : z.re < 1) :
    Integrable (fun y : ℝ => stripPoissonHolomKernel z y * (f y : ℂ)) := by
  rcases norm_stripPoissonHolomKernel_le hz0 le_rfl hz1 (T := |z.im|) with ⟨K, hK, hK_bd⟩
  have hcont : Continuous (fun y : ℝ => stripPoissonHolomKernel z y * (f y : ℂ)) := by
    refine Continuous.mul (Continuous.sub ?_
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_tanh_mul)))
      (Complex.continuous_ofReal.comp hf_cont)
    exact continuous_const.mul (Continuous.div (by fun_prop) (by fun_prop) fun y =>
      cexp_strip_sub_one_ne_zero hz0 hz1 y)
  refine (integrable_one_add_abs_mul_exp_neg_pi_abs.const_mul (K * C)).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc ‖stripPoissonHolomKernel z y‖ * |f y|
      ≤ (K * Real.exp (-π * |y|)) * (C * (1 + |y|)) :=
        mul_le_mul (hK_bd z le_rfl le_rfl le_rfl y) (abs_le_mul_one_add_abs hf_bound y hC)
          (abs_nonneg _) (mul_nonneg hK (Real.exp_pos _).le)
    _ = K * C * ((1 + |y|) * Real.exp (-π * |y|)) := by ring

private lemma hasDerivAt_stripPoissonHolomKernel {z : ℂ} (hz0 : 0 < z.re) (hz1 : z.re < 1)
    (y : ℝ) :
    HasDerivAt (fun w : ℂ => stripPoissonHolomKernel w y)
      ((π : ℂ) * Complex.exp (I * π * z + π * y) /
        (Complex.exp (I * π * z + π * y) - 1) ^ 2) z := by
  have he : HasDerivAt (fun w : ℂ => Complex.exp (I * π * w + π * y))
      ((I * π) * Complex.exp (I * π * z + π * y)) z := by
    have hlin : HasDerivAt (fun w : ℂ => I * π * w + π * y) (I * π) z := by
      simpa using ((hasDerivAt_id z).const_mul (I * (π : ℂ))).add_const ((π : ℂ) * (y : ℂ))
    simpa [mul_comm] using hlin.cexp
  refine ((((he.add_const 1).div (he.sub_const 1)
    (cexp_strip_sub_one_ne_zero hz0 hz1 y)).const_mul (I / 2)).sub_const
    ((I / 2) * (Real.tanh (π * y) : ℂ))).congr_deriv ?_
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma norm_deriv_stripPoissonHolomKernel_le {x₀ x₁ T : ℝ} (hx₀ : 0 < x₀) (hx₀₁ : x₀ ≤ x₁)
    (hx₁ : x₁ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, x₀ ≤ z.re → z.re ≤ x₁ → |z.im| ≤ T → ∀ y : ℝ,
      ‖(π : ℂ) * Complex.exp (I * π * z + π * y) / (Complex.exp (I * π * z + π * y) - 1) ^ 2‖ ≤
        C * Real.exp (-π * |y|) := by
  set c₀ := max |Real.cos (π * x₀)| |Real.cos (π * x₁)|
  have hm : 0 < 1 - c₀ := sub_pos.mpr (max_abs_cos_pi_mul_lt_one hx₀ hx₀₁ hx₁)
  refine ⟨(π / (1 - c₀)) * Real.exp (π * max T 0), by positivity, fun z hz_lo hz_hi hz_im y => ?_⟩
  set r := Real.exp (π * (y - z.im))
  have hr : ‖Complex.exp (I * π * z + π * y)‖ = r :=
    Complex.norm_exp _ ▸ congrArg Real.exp (by simp; ring)
  have hratio : r / (r ^ 2 + 1) ≤ Real.exp (π * max T 0) * Real.exp (-π * |y|) := by
    rcases le_or_gt y 0 with hy | hy
    · exact (div_le_self (Real.exp_pos _).le (by nlinarith [sq_nonneg r])).trans
        (exp_pi_sub_le_of_nonpos hz_im hy)
    · exact ((div_le_div_iff₀ (by positivity) (Real.exp_pos _)).mpr
          (by nlinarith) : r / (r ^ 2 + 1) ≤ 1 / r).trans
        (by rw [one_div]; exact exp_pi_sub_inv_le_of_pos hz_im hy)
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, norm_pow, hr]
  exact (((div_le_div_of_nonneg_left (by positivity) (by positivity)
      (norm_cexp_strip_sub_one_sq_ge hx₀ hx₁ hz_lo hz_hi y)).trans_eq
      (by dsimp [c₀, r]; field_simp)).trans
    ((mul_le_mul_of_nonneg_left hratio (by positivity)).trans_eq (mul_assoc _ _ _).symm))

private lemma differentiableOn_stripPoissonIntegral {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf_cont : Continuous f) (hf_bound : ∀ y : ℝ, |f y| ≤ C * (1 + Real.log (1 + |y|))) :
    DifferentiableOn ℂ (stripPoissonIntegral f) {z : ℂ | 0 < z.re ∧ z.re < 1} := by
  intro z hz
  set r := min (z.re / 2) ((1 - z.re) / 2)
  have hr : 0 < r := lt_min (by linarith [hz.1]) (by linarith [hz.2])
  rcases norm_deriv_stripPoissonHolomKernel_le (half_pos hz.1) (by linarith [hz.1, hz.2])
    (by linarith [hz.2] : (1 + z.re) / 2 < 1) (T := |z.im| + r) with ⟨K, hK, hK_bd⟩
  have hbox : ∀ w ∈ Metric.ball z r,
      0 < w.re ∧ w.re < 1 ∧ z.re / 2 ≤ w.re ∧ w.re ≤ (1 + z.re) / 2 ∧ |w.im| ≤ |z.im| + r := by
    intro w hw
    have hd : ‖w - z‖ < r := dist_eq_norm w z ▸ Metric.mem_ball.mp hw
    have hre := abs_lt.mp ((Complex.sub_re w z ▸ Complex.abs_re_le_norm (w - z)).trans_lt hd)
    have him := (Complex.sub_im w z ▸ Complex.abs_im_le_norm (w - z)).trans_lt hd
    have hle : r ≤ z.re / 2 ∧ r ≤ (1 - z.re) / 2 := ⟨min_le_left _ _, min_le_right _ _⟩
    exact ⟨by linarith [hz.1], by linarith [hz.2], by linarith [hle.1], by linarith [hle.2],
      by linarith [abs_sub_abs_le_abs_sub w.im z.im]⟩
  have hI := @integrable_stripPoissonHolomKernel_mul f C hC hf_cont hf_bound
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w y => stripPoissonHolomKernel w y * (f y : ℂ)) (Metric.ball_mem_nhds z hr)
    (eventually_of_mem (Metric.ball_mem_nhds z hr) fun w hw =>
      (hI (hbox w hw).1 (hbox w hw).2.1).aestronglyMeasurable)
    (hI hz.1 hz.2)
    (((Continuous.div (by fun_prop) (by fun_prop) fun y => pow_ne_zero 2
      (cexp_strip_sub_one_ne_zero hz.1 hz.2 y)).mul (Complex.continuous_ofReal.comp
        hf_cont)).aestronglyMeasurable)
    (Eventually.of_forall fun y w hw => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul (hK_bd w (hbox w hw).2.2.1 (hbox w hw).2.2.2.1 (hbox w hw).2.2.2.2 y)
        (abs_le_mul_one_add_abs hf_bound y hC) (abs_nonneg _) (by positivity)).trans_eq (by ring))
    (integrable_one_add_abs_mul_exp_neg_pi_abs.const_mul (K * C))
    (Eventually.of_forall fun y w hw => (hasDerivAt_stripPoissonHolomKernel (hbox w hw).1
      (hbox w hw).2.1 y).mul_const (f y : ℂ))).2.differentiableAt.differentiableWithinAt

private lemma re_stripPoissonIntegral {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf_cont : Continuous f)
    (hf_bound : ∀ y : ℝ, |f y| ≤ C * (1 + Real.log (1 + |y|)))
    {z : ℂ} (hz0 : 0 < z.re) (hz1 : z.re < 1) :
    (stripPoissonIntegral f z).re =
      ∫ y : ℝ, stripPoissonRealKernel z.re (z.im - y) * f y := by
  have hint := integrable_stripPoissonHolomKernel_mul hC hf_cont hf_bound hz0 hz1
  rw [stripPoissonIntegral, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, stripPoissonHolomKernel_re hz0 hz1]

private lemma integrable_abs_mul_exp_neg_pi_abs :
    Integrable (fun u : ℝ => |u| * Real.exp (-π * |u|)) :=
  integrable_one_add_abs_mul_exp_neg_pi_abs.mono'
    (by fun_prop : Continuous fun u : ℝ => |u| * Real.exp (-π * |u|)).aestronglyMeasurable
    (Eventually.of_forall fun u => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)

private lemma stripPoissonRealKernel_mul_log_le {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (u : ℝ) :
    stripPoissonRealKernel x u * Real.log (1 + |u|) ≤
      stripPoissonRealKernel x u * Real.log 2 + 2 * (|u| * Real.exp (-π * |u|)) := by
  have hK := stripPoissonRealKernel_nonneg hx0 hx1 u
  rcases le_or_gt |u| 1 with hu | hu
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) (by linarith)) hK) (by positivity)
  · have hK_bd : stripPoissonRealKernel x u ≤ 2 * Real.exp (-π * |u|) := by
      rw [stripPoissonRealKernel, neg_mul, Real.exp_neg]
      exact (div_le_div₀ zero_le_one (Real.sin_le_one _)
        (by positivity : (0 : ℝ) < Real.exp (π * |u|) / 2)
        (by nlinarith [exp_pi_abs_div_two_le_cosh u, Real.cos_le_one (π * x),
          Real.add_one_le_exp (π * |u|), Real.pi_gt_three])).trans_eq (by ring)
    linarith [mul_le_mul hK_bd
        ((Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + |u|)).trans_eq (by ring))
        (Real.log_nonneg (by linarith [abs_nonneg u])) (by positivity),
      mul_nonneg hK (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]

private lemma abs_re_stripPoissonIntegral_le {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf_cont : Continuous f) (hf_bound : ∀ y : ℝ, |f y| ≤ C * (1 + Real.log (1 + |y|))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, 0 < z.re → z.re < 1 →
      |(stripPoissonIntegral f z).re| ≤ K * (1 + Real.log (1 + |z.im|)) := by
  refine ⟨C * (1 + Real.log 2 + 2 * ∫ u : ℝ, |u| * Real.exp (-π * |u|)),
    mul_nonneg hC (by positivity), fun z hz0 hz1 => ?_⟩
  rw [re_stripPoissonIntegral hC hf_cont hf_bound hz0 hz1,
    show ∫ y : ℝ, stripPoissonRealKernel z.re (z.im - y) * f y =
        ∫ u : ℝ, stripPoissonRealKernel z.re u * f (z.im - u) from by
      simpa [sub_sub_cancel] using integral_sub_left_eq_self
        (fun u => stripPoissonRealKernel z.re u * f (z.im - u)) volume z.im]
  have hint_f : Integrable (fun u : ℝ => stripPoissonRealKernel z.re u * f (z.im - u)) := by
    simpa [Complex.mul_re, stripPoissonHolomKernel_re hz0 hz1] using
      ((integrable_stripPoissonHolomKernel_mul hC hf_cont hf_bound hz0 hz1).re).comp_sub_left z.im
  have hg₁ := (integrable_stripPoissonRealKernel hz0 hz1).mul_const
    (1 + Real.log (1 + |z.im|) + Real.log 2)
  have hg₂ := integrable_abs_mul_exp_neg_pi_abs.const_mul 2
  refine (norm_integral_le_integral_norm _ |>.trans (integral_mono hint_f.norm
    (by simpa only [Pi.add_apply] using (hg₁.add hg₂).const_mul C) fun u => ?_)).trans ?_
  · have hK := stripPoissonRealKernel_nonneg hz0 hz1 u
    have hlog : Real.log (1 + |z.im - u|) ≤ Real.log (1 + |z.im|) + Real.log (1 + |u|) :=
      (Real.log_le_log (by positivity) (by
          nlinarith [abs_sub z.im u, abs_nonneg z.im, abs_nonneg u])).trans_eq
        (Real.log_mul (by positivity) (by positivity))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK]
    linarith [mul_le_mul_of_nonneg_left ((hf_bound _).trans (mul_le_mul_of_nonneg_left
        (by linarith : 1 + Real.log (1 + |z.im - u|) ≤ 1 + Real.log (1 + |z.im|) +
          Real.log (1 + |u|)) hC)) hK,
      mul_le_mul_of_nonneg_left (stripPoissonRealKernel_mul_log_le hz0 hz1 u) hC]
  · rw [integral_const_mul, integral_add hg₁ hg₂, integral_mul_const,
      integral_stripPoissonRealKernel hz0 hz1, integral_const_mul, mul_assoc]
    have hI₀ : 0 ≤ ∫ u : ℝ, |u| * Real.exp (-π * |u|) := integral_nonneg fun _ => by positivity
    exact mul_le_mul_of_nonneg_left (by
      nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2),
        Real.log_nonneg (by linarith [abs_nonneg z.im] : (1 : ℝ) ≤ 1 + |z.im|)]) hC

/-! ### Closed-strip continuous extension via integration by parts -/

private noncomputable def stripPoissonAntideriv (x u : ℝ) : ℂ :=
  (I / π) * (Complex.log (1 - Complex.exp (I * π * x + π * u)) -
    ((Real.log (1 + Real.exp (2 * π * u)) / 2 : ℝ) : ℂ))

private noncomputable def antiderivDom (u : ℝ) : ℝ :=
  if u ≤ -1 then (2 / π) * Real.exp (π * u)
  else (1 / π) * (Real.log 2 + Real.log ((1 + π) / π) - Real.log (-u) + π / 2 + Real.log 2 / 2)

private lemma one_sub_cexp_strip_re_ge (x u : ℝ) :
    1 - Real.exp (π * u) ≤ (1 - Complex.exp (I * π * x + π * u)).re := by
  have hre : (I * π * (x : ℂ) + π * (u : ℂ)).re = π * u := by simp
  have him : (I * π * (x : ℂ) + π * (u : ℂ)).im = π * x := by simp
  rw [Complex.sub_re, Complex.one_re, Complex.exp_re, hre, him]
  nlinarith [Real.cos_le_one (π * x), (Real.exp_pos (π * u)).le]

private lemma one_sub_cexp_strip_re_pos (x : ℝ) {u : ℝ} (hu : u < 0) :
    0 < (1 - Complex.exp (I * π * x + π * u)).re :=
  lt_of_lt_of_le
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg Real.pi_pos hu)))
    (one_sub_cexp_strip_re_ge x u)

private lemma one_sub_cexp_strip_re_pos_of_mem {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {u : ℝ}
    (hu : u ≤ 0) : 0 < (1 - Complex.exp (I * π * x + π * u)).re := by
  rcases hu.lt_or_eq with hlt | rfl
  · exact one_sub_cexp_strip_re_pos x hlt
  · have hre : (I * π * (x : ℂ) + π * ((0 : ℝ) : ℂ)).re = 0 := by simp
    have him : (I * π * (x : ℂ) + π * ((0 : ℝ) : ℂ)).im = π * x := by simp
    rw [Complex.sub_re, Complex.one_re, Complex.exp_re, hre, him, Real.exp_zero, one_mul]
    linarith [cos_pi_mul_lt_one hx0 hx1]

private lemma hasDerivAt_stripPoissonAntideriv {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {u : ℝ}
    (hu : u < 0) :
    HasDerivAt (stripPoissonAntideriv x) (stripPoissonHolomKernel (x : ℂ) u) u := by
  have hlin : HasDerivAt (fun v : ℝ => I * π * (x : ℂ) + π * (v : ℂ)) (π : ℂ) u := by
    simpa using (((hasDerivAt_id u).ofReal_comp).const_mul (π : ℂ)).const_add (I * π * (x : ℂ))
  have hexp : HasDerivAt (fun v : ℝ => 1 - Complex.exp (I * π * (x : ℂ) + π * (v : ℂ)))
      (-((π : ℂ) * Complex.exp (I * π * (x : ℂ) + π * (u : ℂ)))) u := by
    simpa [mul_comm] using (hlin.cexp).const_sub (1 : ℂ)
  have hslit : 1 - Complex.exp (I * π * (x : ℂ) + π * (u : ℂ)) ∈ Complex.slitPlane :=
    Or.inl (one_sub_cexp_strip_re_pos x hu)
  have hlog1 : HasDerivAt
      (fun v : ℝ => Complex.log (1 - Complex.exp (I * π * (x : ℂ) + π * (v : ℂ))))
      (-((π : ℂ) * Complex.exp (I * π * (x : ℂ) + π * (u : ℂ))) /
        (1 - Complex.exp (I * π * (x : ℂ) + π * (u : ℂ)))) u :=
    hexp.clog_real hslit
  have hden_pos : 0 < 1 + Real.exp (2 * π * u) := by positivity
  have hlog2r : HasDerivAt (fun v : ℝ => Real.log (1 + Real.exp (2 * π * v)) / 2)
      ((π * Real.exp (2 * π * u)) / (1 + Real.exp (2 * π * u))) u := by
    have hinner : HasDerivAt (fun v : ℝ => 1 + Real.exp (2 * π * v))
        (2 * π * Real.exp (2 * π * u)) u := by
      simpa [mul_comm] using ((((hasDerivAt_id u).const_mul (2 * π)).exp)).const_add 1
    refine ((hinner.log hden_pos.ne').div_const 2).congr_deriv ?_
    ring
  have hlog2 := hlog2r.ofReal_comp
  refine ((hlog1.sub hlog2).const_mul (I / π)).congr_deriv ?_
  rw [stripPoissonHolomKernel_eq_sub (by simpa using hx0) (by simpa using hx1) u]
  set w : ℂ := Complex.exp (I * π * (x : ℂ) + π * (u : ℂ))
  set e : ℂ := ((Real.exp (2 * π * u) : ℝ) : ℂ)
  have hw : w - 1 ≠ 0 := cexp_strip_sub_one_ne_zero (by simpa using hx0) (by simpa using hx1) u
  have h1w : 1 - w ≠ 0 := fun h => hw (by rw [show w - 1 = -(1 - w) by ring, h, neg_zero])
  have he : 1 + e ≠ 0 := by dsimp [e]; norm_cast; positivity
  have he' : e + 1 ≠ 0 := by rwa [add_comm]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [show ((Real.exp (2 * π * u) / (Real.exp (2 * π * u) + 1) : ℝ) : ℂ) = e / (e + 1) by simp [e]]
  rw [show ((π * Real.exp (2 * π * u) / (1 + Real.exp (2 * π * u)) : ℝ) : ℂ) =
    (π : ℂ) * e / (1 + e) by simp [e]]
  field_simp [hw, h1w, he, he', hpi]
  ring

private lemma stripPoissonHolomKernel_neg {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (u : ℝ) :
    stripPoissonHolomKernel (x : ℂ) (-u) = star (stripPoissonHolomKernel (x : ℂ) u) := by
  let w : ℂ := Complex.exp (I * π * (x : ℂ) + π * (u : ℂ))
  let wn : ℂ := Complex.exp (I * π * (x : ℂ) + π * ((-u : ℝ) : ℂ))
  let sw : ℂ := starRingEnd ℂ w
  have hconj : sw = Complex.exp (-I * π * (x : ℂ) + π * (u : ℂ)) := by
    dsimp [sw, w]
    rw [← Complex.exp_conj]
    congr 1
    apply Complex.ext <;> simp [mul_comm]
  have hwn_mul : wn * sw = 1 := by
    dsimp [wn]; rw [hconj, ← Complex.exp_add]
    convert Complex.exp_zero using 2
    push_cast; ring
  have hw_nz : sw ≠ 0 := by dsimp [sw, w]; exact star_ne_zero.mpr (Complex.exp_ne_zero _)
  have hwn_eq : wn = sw⁻¹ := eq_inv_of_mul_eq_one_left hwn_mul
  have hw0 : w - 1 ≠ 0 := cexp_strip_sub_one_ne_zero (by simpa using hx0) (by simpa using hx1) u
  have hsw0 : sw - 1 ≠ 0 := fun h => hw0 (by
    have h' := congrArg (starRingEnd ℂ) h
    simpa [sw] using h')
  have h1sw0 : 1 - sw ≠ 0 := fun h => hsw0 (by rw [show sw - 1 = -(1 - sw) by ring, h, neg_zero])
  have hwn0 : wn - 1 ≠ 0 :=
    cexp_strip_sub_one_ne_zero (by simpa using hx0) (by simpa using hx1) (-u)
  change (I / 2) * ((wn + 1) / (wn - 1)) - (I / 2) * (Real.tanh (π * (-u)) : ℂ) =
    starRingEnd ℂ ((I / 2) * ((w + 1) / (w - 1)) - (I / 2) * (Real.tanh (π * u) : ℂ))
  rw [show Real.tanh (π * (-u)) = -Real.tanh (π * u) by rw [mul_neg, Real.tanh_neg]]
  simp only [map_sub, map_mul, map_div₀, map_add, map_one, Complex.conj_I,
    Complex.conj_ofReal, Complex.conj_ofNat, Complex.ofReal_neg]
  change (I / 2) * ((wn + 1) / (wn - 1)) - (I / 2) * (-(Real.tanh (π * u) : ℂ)) =
    (-I / 2) * ((sw + 1) / (sw - 1)) - (-I / 2) * (Real.tanh (π * u) : ℂ)
  rw [hwn_eq]
  have hwn0' : sw⁻¹ - 1 ≠ 0 := by rwa [← hwn_eq]
  field_simp [hw_nz, hsw0, h1sw0, hwn0']
  ring

private lemma integrable_stripPoissonHolomKernel {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Integrable (fun u : ℝ => stripPoissonHolomKernel (x : ℂ) u) := by
  simpa using integrable_stripPoissonHolomKernel_mul (z := (x : ℂ)) (C := 1)
    (f := fun _ : ℝ => (1 : ℝ)) zero_le_one continuous_const
    (fun y => by
      simp only [abs_one, one_mul, le_add_iff_nonneg_right]
      exact Real.log_nonneg (by linarith [abs_nonneg y]))
    (by simpa using hx0) (by simpa using hx1)

private lemma integral_stripPoissonHolomKernel_real {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ∫ u : ℝ, stripPoissonHolomKernel (x : ℂ) u = ((1 - x : ℝ) : ℂ) := by
  have hint := integrable_stripPoissonHolomKernel hx0 hx1
  have hre : (∫ u : ℝ, stripPoissonHolomKernel (x : ℂ) u).re = 1 - x := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
    have hcongr : (fun u : ℝ => Complex.reCLM (stripPoissonHolomKernel (x : ℂ) u)) =
        fun u : ℝ => stripPoissonRealKernel x (-u) := funext fun u => by
      simpa [Complex.reCLM_apply] using stripPoissonHolomKernel_re (z := (x : ℂ)) hx0 hx1 u
    rw [hcongr, integral_neg_eq_self (stripPoissonRealKernel x),
      integral_stripPoissonRealKernel hx0 hx1]
  have him : (∫ u : ℝ, stripPoissonHolomKernel (x : ℂ) u).im = 0 := by
    rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint]
    have hodd : ∀ u : ℝ, (stripPoissonHolomKernel (x : ℂ) (-u)).im =
        -(stripPoissonHolomKernel (x : ℂ) u).im := fun u => by
      rw [stripPoissonHolomKernel_neg hx0 hx1 u, RCLike.star_def, Complex.conj_im]
    have hneg : ∫ u : ℝ, Complex.imCLM (stripPoissonHolomKernel (x : ℂ) u) =
        -∫ u : ℝ, Complex.imCLM (stripPoissonHolomKernel (x : ℂ) u) := by
      conv_lhs =>
        rw [← integral_neg_eq_self (fun u => Complex.imCLM (stripPoissonHolomKernel (x : ℂ) u))]
      simp only [Complex.imCLM_apply, hodd, integral_neg]
    linarith
  exact Complex.ext hre him


private lemma norm_one_sub_cexp_strip_ge (x : ℝ) {u : ℝ} (hu1 : -1 < u) (hu : u < 0) :
    (-u) * π / (1 + π) ≤ ‖1 - Complex.exp (I * π * (x : ℂ) + π * (u : ℂ))‖ := by
  have hpi := Real.pi_pos
  have hr_ub : Real.exp (π * u) ≤ (1 + π * (-u))⁻¹ := by
    rw [show Real.exp (π * u) = (Real.exp (π * (-u)))⁻¹ by rw [← Real.exp_neg]; ring_nf]
    exact inv_anti₀ (by linarith [mul_pos hpi (neg_pos.mpr hu)])
      (by linarith [Real.add_one_le_exp (π * (-u))])
  have hfrac : (1 + π * (-u))⁻¹ ≤ 1 - (-u) * π / (1 + π) := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith [mul_pos hpi (neg_pos.mpr hu)])]
    field_simp [(by linarith : 0 < 1 + π).ne']
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg π) (neg_pos.mpr hu).le) (by linarith : 0 ≤ 1 + u)]
  exact (le_trans (by linarith) (one_sub_cexp_strip_re_ge x u)).trans
    ((abs_of_pos (one_sub_cexp_strip_re_pos x hu)) ▸ Complex.abs_re_le_norm _)

private lemma norm_stripPoissonAntideriv_le (x : ℝ) {u : ℝ} (hu : u < 0) :
    ‖stripPoissonAntideriv x u‖ ≤ antiderivDom u := by
  have hpi : 0 < π := Real.pi_pos
  have hpre : ‖I / (π : ℂ)‖ = 1 / π := by
    rw [norm_div, norm_I, Complex.norm_real, Real.norm_of_nonneg hpi.le]
  set r : ℝ := Real.exp (π * u)
  set e : ℝ := Real.exp (2 * π * u)
  set w : ℂ := Complex.exp (I * π * (x : ℂ) + π * (u : ℂ))
  have hw_norm : ‖-w‖ = r := by
    rw [norm_neg]; dsimp [w, r]; rw [Complex.norm_exp]; simp [mul_comm]
  have hnorm_e : ‖((Real.log (1 + e) / 2 : ℝ) : ℂ)‖ = Real.log (1 + e) / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg
      (div_nonneg (Real.log_nonneg (by linarith [Real.exp_pos (2 * π * u)])) two_pos.le)]
  rw [stripPoissonAntideriv, norm_mul, hpre, antiderivDom]
  by_cases hu1 : u ≤ -1
  · simp only [hu1, ↓reduceIte]
    have hexp : (4 : ℝ) ≤ Real.exp π := by linarith [Real.add_one_le_exp π, Real.pi_gt_three]
    have hr_le : r ≤ 1 / 2 := (Real.exp_le_exp.mpr (by nlinarith)).trans
      ((Real.exp_neg π).symm ▸ (inv_anti₀ (by norm_num) hexp).trans (by norm_num))
    have hlog1 : ‖Complex.log (1 - w)‖ ≤ (3 / 2) * r := by
      rw [sub_eq_add_neg]
      exact (Complex.norm_log_one_add_half_le_self (by rwa [hw_norm])).trans_eq (by rw [hw_norm])
    have hlog2 : ‖((Real.log (1 + e) / 2 : ℝ) : ℂ)‖ ≤ (1 / 2) * r := by
      rw [hnorm_e]
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + e),
        Real.exp_le_exp.mpr (by nlinarith : 2 * π * u ≤ π * u)]
    exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hlog1 hlog2))
      (by positivity)).trans_eq (by ring)
  · push Not at hu1
    simp only [not_le.mpr hu1, ↓reduceIte]
    have hneg_u_pos : 0 < -u := neg_pos.mpr hu
    have hnorm_lb : (-u) * π / (1 + π) ≤ ‖1 - w‖ := norm_one_sub_cexp_strip_ge x hu1 hu
    have hnorm_ub : ‖1 - w‖ ≤ 2 := (norm_sub_le _ _).trans (by
      rw [norm_one, ← norm_neg, hw_norm]
      linarith [Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hpi hu)])
    have hre_log : |Real.log ‖1 - w‖| ≤ Real.log 2 + Real.log ((1 + π) / π) - Real.log (-u) := by
      have h1 : Real.log (-u) - Real.log ((1 + π) / π) ≤ Real.log ‖1 - w‖ := by
        rw [← Real.log_div hneg_u_pos.ne' (by positivity),
          show (-u) / ((1 + π) / π) = (-u) * π / (1 + π) by field_simp [hpi.ne']]
        exact Real.log_le_log (by positivity) hnorm_lb
      exact abs_le.mpr ⟨by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)], by
        linarith [Real.log_le_log (lt_of_lt_of_le (by positivity) hnorm_lb) hnorm_ub,
          Real.log_nonneg (by rw [le_div_iff₀ hpi]; linarith : 1 ≤ (1 + π) / π),
          Real.log_nonpos hneg_u_pos.le (by linarith)]⟩
    have hlog1 : ‖Complex.log (1 - w)‖ ≤
        Real.log 2 + Real.log ((1 + π) / π) - Real.log (-u) + π / 2 :=
      (Complex.norm_le_abs_re_add_abs_im _).trans (by
        simp only [Complex.log_re, Complex.log_im]
        exact add_le_add hre_log (Complex.abs_arg_le_pi_div_two_iff.mpr
          (one_sub_cexp_strip_re_pos x hu).le))
    have hlog2 : ‖((Real.log (1 + e) / 2 : ℝ) : ℂ)‖ ≤ Real.log 2 / 2 := by
      rw [hnorm_e]
      exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity)
        (by linarith [Real.exp_le_one_iff.mpr (by nlinarith : 2 * π * u ≤ 0)])) two_pos.le
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (by positivity)
    linarith

private lemma integrableOn_antiderivDom : IntegrableOn antiderivDom (Iio 0) := by
  have hsub : Iio (0 : ℝ) ⊆ Iic (-1 : ℝ) ∪ Ioc (-1 : ℝ) 0 := fun u hu => by
    by_cases h : u ≤ -1
    · exact Or.inl h
    · exact Or.inr ⟨not_le.mp h, hu.le⟩
  have h1_base : IntegrableOn (fun u : ℝ => (2 / π) * Real.exp (π * u)) (Iic (-1 : ℝ)) :=
    (integrableOn_exp_mul_Iic Real.pi_pos (-1)).const_mul (2 / π)
  have h1 : IntegrableOn antiderivDom (Iic (-1 : ℝ)) :=
    h1_base.congr_fun (fun u hu => by simp [antiderivDom, mem_Iic.mp hu]) measurableSet_Iic
  have hlog_ioc : IntegrableOn (fun u : ℝ => Real.log (-u)) (Ioc (-1) 0) := by
    have h := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 0)).mp
      (intervalIntegral.intervalIntegrable_log' (a := -1) (b := 0))
    exact h.congr_fun (fun u _ => (Real.log_neg_eq_log u).symm) measurableSet_Ioc
  have hconst_ioc : IntegrableOn (fun _ : ℝ =>
      Real.log 2 + Real.log ((1 + π) / π) + π / 2 + Real.log 2 / 2) (Ioc (-1) 0) :=
    integrableOn_const
  have h2_base : IntegrableOn (fun u : ℝ =>
      (1 / π) * ((Real.log 2 + Real.log ((1 + π) / π) + π / 2 + Real.log 2 / 2) - Real.log (-u)))
      (Ioc (-1 : ℝ) 0) :=
    (hconst_ioc.sub hlog_ioc).const_mul (1 / π)
  have h2 : IntegrableOn antiderivDom (Ioc (-1 : ℝ) 0) :=
    h2_base.congr_fun (fun u hu => by
      simp only [antiderivDom, not_le.mpr (mem_Ioc.mp hu).1, ↓reduceIte]
      ring) measurableSet_Ioc
  exact (h1.union h2).mono_set hsub

private lemma abs_tanh_sub_tanh_shift_le (t u : ℝ) :
    |Real.tanh (π * u) - Real.tanh (π * (t + u))| ≤
      4 * Real.exp (2 * π * |t|) * Real.exp (-2 * π * |u|) := by
  have hc1 : 0 < Real.cosh (π * u) := Real.cosh_pos _
  have hc2 : 0 < Real.cosh (π * (t + u)) := Real.cosh_pos _
  have hdiff : Real.tanh (π * u) - Real.tanh (π * (t + u)) =
      Real.sinh (-(π * t)) / (Real.cosh (π * u) * Real.cosh (π * (t + u))) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
      show -(π * t) = π * u - π * (t + u) by ring, Real.sinh_sub]
    field_simp [hc1.ne', hc2.ne']
  have hsinh : |Real.sinh (-(π * t))| ≤ Real.exp (π * |t|) := by
    rw [Real.sinh_neg, abs_neg, Real.sinh_eq, abs_div, (abs_of_pos two_pos : |(2 : ℝ)| = 2)]
    have h1 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self t) Real.pi_pos.le)
    have h2 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (neg_le_abs t) Real.pi_pos.le)
    rw [mul_neg] at h2
    rw [div_le_iff₀ two_pos, abs_le]
    exact ⟨by linarith [Real.exp_pos (π * t)], by linarith [Real.exp_pos (-(π * t))]⟩
  have hcosh2 : Real.exp (-π * |t|) * Real.exp (π * |u|) / 2 ≤ Real.cosh (π * (t + u)) := by
    have htri : -|t| + |u| ≤ |t + u| := by
      have := abs_add_le (-t) (t + u)
      rw [show (-t) + (t + u) = u by ring, abs_neg] at this
      linarith
    have hexp : Real.exp (-π * |t|) * Real.exp (π * |u|) ≤ Real.exp (π * |t + u|) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    linarith [exp_pi_abs_div_two_le_cosh (t + u)]
  have hden_lb : (Real.exp (-π * |t|) * Real.exp (2 * π * |u|)) / 4 ≤
      Real.cosh (π * u) * Real.cosh (π * (t + u)) := by
    calc (Real.exp (-π * |t|) * Real.exp (2 * π * |u|)) / 4
        = (Real.exp (π * |u|) / 2) * (Real.exp (-π * |t|) * Real.exp (π * |u|) / 2) := by
          rw [show 2 * π * |u| = π * |u| + π * |u| by ring, Real.exp_add]
          ring
      _ ≤ Real.cosh (π * u) * Real.cosh (π * (t + u)) :=
          mul_le_mul (exp_pi_abs_div_two_le_cosh u) hcosh2 (by positivity) (by positivity)
  rw [hdiff, abs_div, abs_of_pos (mul_pos hc1 hc2)]
  calc |Real.sinh (-(π * t))| / (Real.cosh (π * u) * Real.cosh (π * (t + u)))
      ≤ Real.exp (π * |t|) / ((Real.exp (-π * |t|) * Real.exp (2 * π * |u|)) / 4) := by gcongr
    _ = 4 * Real.exp (2 * π * |t|) * Real.exp (-2 * π * |u|) := by
        rw [show 2 * π * |t| = π * |t| + π * |t| by ring, Real.exp_add,
          show -π * |t| = -(π * |t|) by ring, Real.exp_neg,
          show -2 * π * |u| = -(2 * π * |u|) by ring, Real.exp_neg]
        field_simp [(Real.exp_pos (π * |t|)).ne', (Real.exp_pos (2 * π * |u|)).ne']

private noncomputable def poissonStripExt (f f' : ℝ → ℝ) (z : ℂ) : ℂ :=
  ((1 - z.re) * f z.im : ℂ)
    + (I / 2) * (∫ u : ℝ, ((Real.tanh (π * u) - Real.tanh (π * (z.im + u))) * f (z.im + u) : ℂ))
    - (∫ u in Iio (0 : ℝ), stripPoissonAntideriv z.re u * (f' (z.im + u) : ℂ))
    + (∫ u in Ioi (0 : ℝ), star (stripPoissonAntideriv z.re (-u)) * (f' (z.im + u) : ℂ))

private lemma stripPoissonAntideriv_re_zero_or_one {x u : ℝ} (hx : x = 0 ∨ x = 1) (hu : u < 0) :
    (stripPoissonAntideriv x u).re = 0 := by
  have him : (1 - Complex.exp (I * π * (x : ℂ) + π * (u : ℂ))).im = 0 := by
    have harg : (I * π * (x : ℂ) + π * (u : ℂ)).im = π * x := by simp
    rw [Complex.sub_im, Complex.one_im, Complex.exp_im, harg]
    rcases hx with rfl | rfl <;> simp
  have hre : 0 < (1 - Complex.exp (I * π * (x : ℂ) + π * (u : ℂ))).re :=
    one_sub_cexp_strip_re_pos x hu
  have hlog_im : (Complex.log (1 - Complex.exp (I * π * (x : ℂ) + π * (u : ℂ)))).im = 0 := by
    rw [Complex.log_im]; exact Complex.arg_eq_zero_iff.mpr ⟨hre.le, him⟩
  rw [stripPoissonAntideriv, Complex.mul_re, Complex.sub_im, hlog_im]
  simp

private lemma poissonStripExt_re_zero_or_one (f f' : ℝ → ℝ) {x : ℝ} (hx : x = 0 ∨ x = 1) (t : ℝ) :
    (poissonStripExt f f' ((x : ℂ) + (t : ℂ) * I)).re = (1 - x) * f t := by
  have hre_z : ((x : ℂ) + (t : ℂ) * I).re = x := by simp
  have him_z : ((x : ℂ) + (t : ℂ) * I).im = t := by simp
  rw [poissonStripExt, hre_z, him_z]
  have h1 : (((I / 2) * ∫ u : ℝ,
      ((Real.tanh (π * u) - Real.tanh (π * (t + u))) * f (t + u) : ℂ)).re) = 0 := by
    have hcomm :
        (∫ u : ℝ, ((Real.tanh (π * u) - Real.tanh (π * (t + u))) * f (t + u) : ℂ)).im = 0 := by
      by_cases hi : Integrable (fun u : ℝ =>
          ((Real.tanh (π * u) - Real.tanh (π * (t + u))) * f (t + u) : ℂ))
      · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hi]
        refine integral_eq_zero_of_ae (Eventually.of_forall fun u => ?_)
        dsimp only
        rw [Complex.imCLM_apply]
        simp only [Complex.mul_im, Complex.sub_im, Complex.ofReal_im, Complex.ofReal_re,
          sub_self, zero_mul, mul_zero, add_zero, Pi.zero_apply]
      · rw [integral_undef hi, Complex.zero_im]
    rw [Complex.mul_re, hcomm]
    simp
  have h2 : (∫ u in Iio (0 : ℝ), stripPoissonAntideriv x u * (f' (t + u) : ℂ)).re = 0 := by
    by_cases hi : IntegrableOn (fun u : ℝ => stripPoissonAntideriv x u * (f' (t + u) : ℂ)) (Iio 0)
    · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hi]
      refine integral_eq_zero_of_ae (ae_restrict_of_forall_mem measurableSet_Iio fun u hu => ?_)
      simp [Complex.reCLM_apply, stripPoissonAntideriv_re_zero_or_one hx hu]
    · rw [integral_undef hi, Complex.zero_re]
  have h3 :
      (∫ u in Ioi (0 : ℝ), star (stripPoissonAntideriv x (-u)) * (f' (t + u) : ℂ)).re = 0 := by
    by_cases hi : IntegrableOn
        (fun u : ℝ => star (stripPoissonAntideriv x (-u)) * (f' (t + u) : ℂ)) (Ioi 0)
    · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hi]
      refine integral_eq_zero_of_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_)
      simp [Complex.reCLM_apply, stripPoissonAntideriv_re_zero_or_one hx (neg_lt_zero.mpr hu)]
    · rw [integral_undef hi, Complex.zero_re]
  rw [Complex.add_re, Complex.sub_re, Complex.add_re, h1, h2, h3,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

private lemma poissonStripExt_re_zero (f f' : ℝ → ℝ) (t : ℝ) :
    (poissonStripExt f f' ((t : ℂ) * I)).re = f t := by
  simpa using poissonStripExt_re_zero_or_one f f' (Or.inl rfl) t

private lemma poissonStripExt_re_one (f f' : ℝ → ℝ) (t : ℝ) :
    (poissonStripExt f f' (1 + (t : ℂ) * I)).re = 0 := by
  simpa using poissonStripExt_re_zero_or_one f f' (Or.inr rfl) t

private lemma antiderivDom_nonneg {u : ℝ} (hu : u < 0) : 0 ≤ antiderivDom u :=
  (norm_nonneg _).trans (norm_stripPoissonAntideriv_le 0 hu)

private lemma continuous_log_one_add_exp_half :
    Continuous (fun v : ℝ => ((Real.log (1 + Real.exp (2 * π * v)) / 2 : ℝ) : ℂ)) :=
  Complex.continuous_ofReal.comp
    (((Continuous.log (by fun_prop) fun v => by positivity)).div_const 2)

private lemma continuousAt_clog_one_sub_cexp (x : ℝ) {u₀ : ℝ}
    (hpos : 0 < (1 - Complex.exp (I * π * (x : ℂ) + π * (u₀ : ℂ))).re) :
    ContinuousAt (fun v : ℝ => Complex.log (1 - Complex.exp (I * π * (x : ℂ) + π * (v : ℂ)))) u₀ :=
  ContinuousAt.comp (f := fun v : ℝ => 1 - Complex.exp (I * π * (x : ℂ) + π * (v : ℂ)))
    (continuousAt_clog (Or.inl hpos))
    ((by fun_prop : Continuous fun v : ℝ =>
      1 - Complex.exp (I * π * (x : ℂ) + π * (v : ℂ))).continuousAt (x := u₀))

private lemma continuous_stripPoissonAntideriv_re {u : ℝ} (hu : u < 0) :
    Continuous (fun z : ℂ => stripPoissonAntideriv z.re u) := by
  refine continuous_iff_continuousAt.mpr fun z₀ => ContinuousAt.mul continuousAt_const ?_
  refine ContinuousAt.sub ?_ continuousAt_const
  exact ContinuousAt.comp (f := fun z : ℂ => 1 - Complex.exp (I * π * (z.re : ℂ) + π * (u : ℂ)))
    (continuousAt_clog (Or.inl (one_sub_cexp_strip_re_pos z₀.re hu)))
    ((by fun_prop : Continuous fun z : ℂ =>
      1 - Complex.exp (I * π * (z.re : ℂ) + π * (u : ℂ))).continuousAt (x := z₀))

private lemma abs_shift_sub_le {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf_bound : ∀ y : ℝ, |f y| ≤ C * (1 + Real.log (1 + |y|))) (t u : ℝ) :
    |f (t + u) - f t| ≤ (C * (1 + |t|) + |f t|) * (1 + |u|) := by
  have hlog := abs_le_mul_one_add_abs hf_bound (t + u) hC
  have htri : 1 + |t + u| ≤ (1 + |t|) * (1 + |u|) := by
    have := abs_add_le t u; nlinarith [abs_nonneg t, abs_nonneg u]
  have hfu : |f (t + u)| ≤ C * ((1 + |t|) * (1 + |u|)) :=
    hlog.trans (mul_le_mul_of_nonneg_left htri hC)
  have hft : |f t| ≤ |f t| * (1 + |u|) :=
    le_mul_of_one_le_right (abs_nonneg _) (by linarith [abs_nonneg u])
  calc |f (t + u) - f t| ≤ |f (t + u)| + |f t| := abs_sub _ _
    _ ≤ C * ((1 + |t|) * (1 + |u|)) + |f t| * (1 + |u|) := add_le_add hfu hft
    _ = (C * (1 + |t|) + |f t|) * (1 + |u|) := by ring

private lemma norm_tanh_shift_mul_le {f : ℝ → ℝ} {C T : ℝ} (hC : 0 ≤ C) (hT : 0 ≤ T)
    (hf_bound : ∀ y : ℝ, |f y| ≤ C * (1 + Real.log (1 + |y|)))
    {t : ℝ} (ht : |t| ≤ T) (u : ℝ) :
    ‖((Real.tanh (π * u) - Real.tanh (π * (t + u))) * f (t + u) : ℂ)‖ ≤
      4 * Real.exp (2 * π * T) * C * (1 + T) * ((1 + |u|) * Real.exp (-π * |u|)) := by
  have h1 : |Real.tanh (π * u) - Real.tanh (π * (t + u))| ≤
      4 * Real.exp (2 * π * T) * Real.exp (-π * |u|) := by
    have he1 : Real.exp (2 * π * |t|) ≤ Real.exp (2 * π * T) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    have he2 : Real.exp (-2 * π * |u|) ≤ Real.exp (-π * |u|) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, abs_nonneg u])
    exact (abs_tanh_sub_tanh_shift_le t u).trans (by gcongr)
  have h2 : |f (t + u)| ≤ C * (1 + T) * (1 + |u|) := by
    have htri : 1 + |t + u| ≤ (1 + T) * (1 + |u|) := by
      have := abs_add_le t u
      nlinarith [abs_nonneg u]
    exact ((abs_le_mul_one_add_abs hf_bound (t + u) hC).trans
      (mul_le_mul_of_nonneg_left htri hC)).trans_eq (by ring)
  rw [← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq (by ring)

private lemma integrable_tanh_shift_mul {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf_cont : Continuous f)
    (hf_bound : ∀ y : ℝ, |f y| ≤ C * (1 + Real.log (1 + |y|))) (t : ℝ) :
    Integrable (fun u : ℝ => ((Real.tanh (π * u) - Real.tanh (π * (t + u))) * f (t + u) : ℂ)) := by
  have hcont : Continuous (fun u : ℝ =>
      ((Real.tanh (π * u) - Real.tanh (π * (t + u))) * f (t + u) : ℂ)) :=
    ((Complex.continuous_ofReal.comp continuous_tanh_mul).sub
      (Complex.continuous_ofReal.comp
        (continuous_tanh_mul.comp (continuous_const.add continuous_id)))).mul
      (Complex.continuous_ofReal.comp (hf_cont.comp (continuous_const.add continuous_id)))
  refine (integrable_one_add_abs_mul_exp_neg_pi_abs.const_mul
      (4 * Real.exp (2 * π * |t|) * C * (1 + |t|))).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun u =>
      norm_tanh_shift_mul_le hC (abs_nonneg t) hf_bound le_rfl u)

private lemma continuous_poissonStripExt_shift {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf_cont : Continuous f) (hf_bound : ∀ y : ℝ, |f y| ≤ C * (1 + Real.log (1 + |y|))) :
    Continuous (fun z : ℂ =>
      ∫ u : ℝ, ((Real.tanh (π * u) - Real.tanh (π * (z.im + u))) * f (z.im + u) : ℂ)) := by
  refine continuous_iff_continuousAt.mpr fun z₀ => ?_
  set T : ℝ := |z₀.im| + 1
  refine tendsto_integral_filter_of_dominated_convergence
    (fun u : ℝ => 4 * Real.exp (2 * π * T) * C * (1 + T) * ((1 + |u|) * Real.exp (-π * |u|)))
    (Eventually.of_forall fun z =>
      (integrable_tanh_shift_mul hC hf_cont hf_bound z.im).aestronglyMeasurable)
    (eventually_of_mem (Metric.ball_mem_nhds z₀ one_pos) fun z hz =>
      Eventually.of_forall fun u => by
      have him := (Complex.abs_im_le_norm (z - z₀)).trans_lt
        (by simpa [Complex.dist_eq] using Metric.mem_ball.mp hz)
      rw [Complex.sub_im] at him
      exact norm_tanh_shift_mul_le hC (by positivity) hf_bound
        (by linarith [abs_sub_abs_le_abs_sub z.im z₀.im]) u)
    (integrable_one_add_abs_mul_exp_neg_pi_abs.const_mul _)
    (Eventually.of_forall fun u => (((continuous_const.sub (Complex.continuous_ofReal.comp
      (continuous_tanh_mul.comp (Complex.continuous_im.add continuous_const)))).mul
      (Complex.continuous_ofReal.comp
        (hf_cont.comp (Complex.continuous_im.add continuous_const))))).tendsto z₀)

private lemma continuousOn_stripPoissonAntideriv (x : ℝ) :
    ContinuousOn (stripPoissonAntideriv x) (Iio 0) := fun u hu => by
  refine ContinuousAt.continuousWithinAt (ContinuousAt.mul continuousAt_const ?_)
  exact ContinuousAt.sub
    (continuousAt_clog_one_sub_cexp x (one_sub_cexp_strip_re_pos x (mem_Iio.mp hu)))
    continuous_log_one_add_exp_half.continuousAt

private lemma aestronglyMeasurable_stripPoissonAntideriv_mul {f' : ℝ → ℝ}
    (hf'_cont : Continuous f') (x t : ℝ) :
    AEStronglyMeasurable (fun u : ℝ => stripPoissonAntideriv x u * (f' (t + u) : ℂ))
      (volume.restrict (Iio (0 : ℝ))) :=
  ((continuousOn_stripPoissonAntideriv x).mul (Complex.continuous_ofReal.comp
    (hf'_cont.comp (continuous_const.add continuous_id))).continuousOn).aestronglyMeasurable
    measurableSet_Iio

private lemma norm_stripPoissonAntideriv_mul_le {f' : ℝ → ℝ} {M : ℝ}
    (hf'_bound : ∀ y : ℝ, |f' y| ≤ M) (x t : ℝ) {u : ℝ} (hu : u < 0) :
    ‖stripPoissonAntideriv x u * (f' (t + u) : ℂ)‖ ≤ antiderivDom u * M := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul (norm_stripPoissonAntideriv_le x hu) (hf'_bound _)
    (abs_nonneg _) (antiderivDom_nonneg hu)

private lemma continuous_poissonStripExt_Iio {f' : ℝ → ℝ} {M : ℝ}
    (hf'_cont : Continuous f') (hf'_bound : ∀ y : ℝ, |f' y| ≤ M) :
    Continuous (fun z : ℂ =>
      ∫ u in Iio (0 : ℝ), stripPoissonAntideriv z.re u * (f' (z.im + u) : ℂ)) := by
  refine continuous_iff_continuousAt.mpr fun z₀ => ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun u : ℝ => antiderivDom u * M)
    (Eventually.of_forall fun z =>
      aestronglyMeasurable_stripPoissonAntideriv_mul hf'_cont z.re z.im)
    (Eventually.of_forall fun z => ae_restrict_of_forall_mem measurableSet_Iio fun u hu =>
      norm_stripPoissonAntideriv_mul_le hf'_bound z.re z.im (mem_Iio.mp hu))
    (integrableOn_antiderivDom.mul_const M)
    (ae_restrict_of_forall_mem measurableSet_Iio fun u hu =>
      ((continuous_stripPoissonAntideriv_re (mem_Iio.mp hu)).tendsto z₀).mul
        ((Complex.continuous_ofReal.comp
          (hf'_cont.comp (Complex.continuous_im.add continuous_const))).tendsto z₀))

private lemma continuous_poissonStripExt_Ioi {f' : ℝ → ℝ} {M : ℝ}
    (hf'_cont : Continuous f') (hf'_bound : ∀ y : ℝ, |f' y| ≤ M) :
    Continuous (fun z : ℂ =>
      ∫ u in Ioi (0 : ℝ), star (stripPoissonAntideriv z.re (-u)) * (f' (z.im + u) : ℂ)) := by
  have hbase := (continuous_poissonStripExt_Iio (hf'_cont.comp continuous_neg)
    fun y => hf'_bound (-y)).comp Complex.conjCLE.continuous
  refine (continuous_star.comp hbase).congr fun z => ?_
  dsimp only [Function.comp_apply]
  have hcomp := integral_comp_neg_Ioi (0 : ℝ) (fun v =>
    stripPoissonAntideriv (Complex.conjCLE z).re v * (f' (-((Complex.conjCLE z).im + v)) : ℂ))
  rw [neg_zero] at hcomp
  rw [Measure.restrict_congr_set Iio_ae_eq_Iic, ← hcomp, RCLike.star_def, ← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  simp only [map_mul, Complex.conj_ofReal, Complex.conjCLE_apply, Complex.conj_re, Complex.conj_im]
  congr 2
  ring_nf

private lemma continuous_poissonStripExt {f f' : ℝ → ℝ} {C M : ℝ} (hC : 0 ≤ C)
    (hf_cont : Continuous f) (hf'_cont : Continuous f')
    (hf_bound : ∀ y : ℝ, |f y| ≤ C * (1 + Real.log (1 + |y|)))
    (hf'_bound : ∀ y : ℝ, |f' y| ≤ M) :
    Continuous (poissonStripExt f f') := by
  have h0 : Continuous (fun z : ℂ => ((1 - z.re) * f z.im : ℂ)) :=
    (continuous_const.sub (Complex.continuous_ofReal.comp Complex.continuous_re)).mul
      (Complex.continuous_ofReal.comp (hf_cont.comp Complex.continuous_im))
  have h1 := (continuous_poissonStripExt_shift hC hf_cont hf_bound).const_mul (I / 2)
  have h2 := continuous_poissonStripExt_Iio hf'_cont hf'_bound
  have h3 := continuous_poissonStripExt_Ioi hf'_cont hf'_bound
  exact ((h0.add h1).sub h2).add h3

private lemma stripPoissonHolomKernel_shift (z : ℂ) (u : ℝ) :
    stripPoissonHolomKernel z (z.im + u) = stripPoissonHolomKernel (z.re : ℂ) u +
      (I / 2) * ((Real.tanh (π * u) - Real.tanh (π * (z.im + u)) : ℝ) : ℂ) := by
  have harg : I * π * z + π * ((z.im + u : ℝ) : ℂ) = I * π * (z.re : ℂ) + π * (u : ℂ) := by
    apply Complex.ext
    · simp [Complex.add_re, Complex.mul_re]; ring
    · simp [Complex.add_im, Complex.mul_im]
  rw [stripPoissonHolomKernel, stripPoissonHolomKernel, harg]
  push_cast
  ring

private lemma integrable_stripPoissonHolomKernel_shift_sub {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf_cont : Continuous f) (hf_bound : ∀ y : ℝ, |f y| ≤ C * (1 + Real.log (1 + |y|)))
    {z : ℂ} (hz0 : 0 < z.re) (hz1 : z.re < 1) :
    Integrable (fun u : ℝ =>
      stripPoissonHolomKernel (z.re : ℂ) u * ((f (z.im + u) - f z.im : ℝ) : ℂ)) := by
  rcases norm_stripPoissonHolomKernel_le hz0 le_rfl hz1 (T := 0) with ⟨K, hK, hK_bd⟩
  have hcont : Continuous (fun u : ℝ =>
      stripPoissonHolomKernel (z.re : ℂ) u * ((f (z.im + u) - f z.im : ℝ) : ℂ)) := by
    refine Continuous.mul (Continuous.sub (continuous_const.mul (Continuous.div (by fun_prop)
      (by fun_prop) fun u => cexp_strip_sub_one_ne_zero (by simpa using hz0)
        (by simpa using hz1) u))
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_tanh_mul)))
      (Complex.continuous_ofReal.comp ((hf_cont.comp (continuous_const.add continuous_id)).sub
        continuous_const))
  refine (integrable_one_add_abs_mul_exp_neg_pi_abs.const_mul
      (K * (C * (1 + |z.im|) + |f z.im|))).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun u => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc ‖stripPoissonHolomKernel (z.re : ℂ) u‖ * |f (z.im + u) - f z.im|
      ≤ (K * Real.exp (-π * |u|)) * ((C * (1 + |z.im|) + |f z.im|) * (1 + |u|)) :=
        mul_le_mul (hK_bd (z.re : ℂ) le_rfl le_rfl (by simp) u)
          (abs_shift_sub_le hC hf_bound z.im u) (abs_nonneg _) (mul_nonneg hK (Real.exp_pos _).le)
    _ = K * (C * (1 + |z.im|) + |f z.im|) * ((1 + |u|) * Real.exp (-π * |u|)) := by ring

private lemma tendsto_stripPoissonAntideriv_mul_atBot {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf_bound : ∀ y : ℝ, |f y| ≤ C * (1 + Real.log (1 + |y|))) (x t : ℝ) :
    Tendsto (fun u : ℝ => stripPoissonAntideriv x u * ((f (t + u) - f t : ℝ) : ℂ)) atBot (𝓝 0) := by
  let A : ℝ := (2 / π) * (C * (1 + |t|) + |f t|)
  have hA : 0 ≤ A := by positivity
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (g := fun u : ℝ => (2 * A) * ((-u) * Real.exp (-(π * (-u)))))
    (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_)
  · filter_upwards [eventually_le_atBot (-1 : ℝ)] with u hu
    have hdom := norm_stripPoissonAntideriv_le x (lt_of_le_of_lt hu (by norm_num))
    simp only [antiderivDom, hu, ↓reduceIte] at hdom
    have h2 := abs_shift_sub_le hC hf_bound t u
    rw [abs_of_nonpos (le_trans hu (by norm_num))] at h2
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ ((2 / π) * Real.exp (π * u)) * ((C * (1 + |t|) + |f t|) * (1 + (-u))) :=
          mul_le_mul hdom h2 (abs_nonneg _) (by positivity)
      _ ≤ ((2 / π) * Real.exp (π * u)) * ((C * (1 + |t|) + |f t|) * (2 * (-u))) := by
          gcongr; linarith
      _ = (2 * A) * ((-u) * Real.exp (-(π * (-u)))) := by dsimp [A]; ring_nf
  · have ht1 : Tendsto (fun v : ℝ => v * Real.exp (-(π * v))) atTop (𝓝 0) := by
      have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_id.const_mul_atTop Real.pi_pos)).const_mul π⁻¹
      simpa [Real.pi_ne_zero, mul_left_comm, mul_assoc] using h1
    simpa [Function.comp_def, mul_zero] using (ht1.const_mul (2 * A)).comp tendsto_neg_atBot_atTop

private lemma integral_Iic_stripPoissonHolomKernel_mul_sub {f f' : ℝ → ℝ} {C M : ℝ}
    (hC : 0 ≤ C) (hf_deriv : ∀ y, HasDerivAt f (f' y) y)
    (hf'_cont : Continuous f') (hf_bound : ∀ y : ℝ, |f y| ≤ C * (1 + Real.log (1 + |y|)))
    (hf'_bound : ∀ y : ℝ, |f' y| ≤ M) {z : ℂ} (hz0 : 0 < z.re) (hz1 : z.re < 1) :
    ∫ u in Iic (0 : ℝ), stripPoissonHolomKernel (z.re : ℂ) u * ((f (z.im + u) - f z.im : ℝ) : ℂ) =
      -∫ u in Iio (0 : ℝ), stripPoissonAntideriv z.re u * (f' (z.im + u) : ℂ) := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun y => (hf_deriv y).continuousAt
  have hv_deriv : ∀ u ∈ Iio (0 : ℝ),
      HasDerivAt (fun r : ℝ => ((f (z.im + r) - f z.im : ℝ) : ℂ)) (f' (z.im + u) : ℂ) u :=
    fun u _ => by
      simpa using (((hf_deriv (z.im + u)).comp u ((hasDerivAt_id u).const_add z.im)).sub_const
        (f z.im)).ofReal_comp
  have huv' : IntegrableOn (fun u : ℝ => stripPoissonAntideriv z.re u * (f' (z.im + u) : ℂ))
      (Iic 0) := by
    dsimp [IntegrableOn]
    rw [Measure.restrict_congr_set Iio_ae_eq_Iic.symm]
    exact (integrableOn_antiderivDom.mul_const M).mono'
      (aestronglyMeasurable_stripPoissonAntideriv_mul hf'_cont z.re z.im)
      (ae_restrict_of_forall_mem measurableSet_Iio fun u hu =>
        norm_stripPoissonAntideriv_mul_le hf'_bound z.re z.im (mem_Iio.mp hu))
  have hu'v : IntegrableOn (fun u : ℝ => stripPoissonHolomKernel (z.re : ℂ) u *
      ((f (z.im + u) - f z.im : ℝ) : ℂ)) (Iic 0) :=
    (integrable_stripPoissonHolomKernel_shift_sub hC hf_cont hf_bound hz0 hz1).integrableOn
  have hzero : Tendsto (fun u : ℝ => stripPoissonAntideriv z.re u *
      ((f (z.im + u) - f z.im : ℝ) : ℂ)) (𝓝[<] 0) (𝓝 0) := by
    have hca : ContinuousAt (stripPoissonAntideriv z.re) 0 := ContinuousAt.mul continuousAt_const
      (ContinuousAt.sub (continuousAt_clog_one_sub_cexp z.re
        (one_sub_cexp_strip_re_pos_of_mem hz0 hz1 le_rfl))
        continuous_log_one_add_exp_half.continuousAt)
    have hv0 : Tendsto (fun u : ℝ => ((f (z.im + u) - f z.im : ℝ) : ℂ)) (𝓝 0) (𝓝 0) := by
      have hcont_v : Continuous (fun u : ℝ => ((f (z.im + u) - f z.im : ℝ) : ℂ)) := by fun_prop
      simpa using hcont_v.tendsto 0
    simpa using (hca.tendsto.mul hv0).mono_left nhdsWithin_le_nhds
  have hibp := integral_Iic_mul_deriv_eq_deriv_mul
    (fun _ hu => hasDerivAt_stripPoissonAntideriv hz0 hz1 (mem_Iio.mp hu))
    hv_deriv huv' hu'v hzero
    (by simpa [Pi.mul_def] using tendsto_stripPoissonAntideriv_mul_atBot hC hf_bound z.re z.im)
  rw [sub_zero, zero_sub] at hibp
  rw [← Measure.restrict_congr_set Iio_ae_eq_Iic.symm, hibp, neg_neg]

private lemma integral_Ioi_stripPoissonHolomKernel_mul_sub {f f' : ℝ → ℝ} {C M : ℝ}
    (hC : 0 ≤ C) (hf_deriv : ∀ y, HasDerivAt f (f' y) y)
    (hf'_cont : Continuous f') (hf_bound : ∀ y : ℝ, |f y| ≤ C * (1 + Real.log (1 + |y|)))
    (hf'_bound : ∀ y : ℝ, |f' y| ≤ M) {z : ℂ} (hz0 : 0 < z.re) (hz1 : z.re < 1) :
    ∫ u in Ioi (0 : ℝ), stripPoissonHolomKernel (z.re : ℂ) u * ((f (z.im + u) - f z.im : ℝ) : ℂ) =
      ∫ u in Ioi (0 : ℝ), star (stripPoissonAntideriv z.re (-u)) * (f' (z.im + u) : ℂ) := by
  have hibp := integral_Iic_stripPoissonHolomKernel_mul_sub (z := star z) hC
    (fun y => by simpa using (hf_deriv (-y)).comp y (hasDerivAt_neg y))
    (hf'_cont.comp continuous_neg).neg (fun y => by simpa [abs_neg] using hf_bound (-y))
    (fun y => by simpa [abs_neg] using hf'_bound (-y))
    (by simpa [RCLike.star_def] using hz0) (by simpa [RCLike.star_def] using hz1)
  simp only [RCLike.star_def, Complex.conj_re, Complex.conj_im, Function.comp_apply,
    neg_neg] at hibp
  have hlhs : ∫ u in Iic (0 : ℝ), stripPoissonHolomKernel (z.re : ℂ) u *
        ((f (-(-z.im + u)) - f z.im : ℝ) : ℂ) =
      starRingEnd ℂ (∫ u in Ioi (0 : ℝ), stripPoissonHolomKernel (z.re : ℂ) u *
        ((f (z.im + u) - f z.im : ℝ) : ℂ)) := by
    have hcomp := integral_comp_neg_Ioi (0 : ℝ) (fun u => stripPoissonHolomKernel (z.re : ℂ) u *
      ((f (-(-z.im + u)) - f z.im : ℝ) : ℂ))
    rw [neg_zero] at hcomp
    rw [← integral_conj, ← hcomp]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    simp [stripPoissonHolomKernel_neg hz0 hz1 u, RCLike.star_def, sub_eq_add_neg, add_comm]
  have hrhs : -∫ u in Iio (0 : ℝ), stripPoissonAntideriv z.re u * ((-f' (-(-z.im + u)) : ℝ) : ℂ) =
      ∫ u in Ioi (0 : ℝ), stripPoissonAntideriv z.re (-u) * (f' (z.im + u) : ℂ) := by
    have hcomp := integral_comp_neg_Ioi (0 : ℝ) (fun u =>
      stripPoissonAntideriv z.re u * (f' (-(-z.im + u)) : ℂ))
    rw [neg_zero] at hcomp
    simp_rw [Complex.ofReal_neg, mul_neg, integral_neg, neg_neg]
    rw [Measure.restrict_congr_set Iio_ae_eq_Iic, ← hcomp]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    ring_nf
  have hconj := congrArg (starRingEnd ℂ) (hlhs.symm.trans (hibp.trans hrhs))
  simpa only [RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.conj_conj, ← integral_conj,
    map_mul, Complex.conj_ofReal, RCLike.star_def] using hconj

private lemma poissonStripExt_eq_stripPoissonIntegral {f f' : ℝ → ℝ} {C M : ℝ}
    (hC : 0 ≤ C) (hf_deriv : ∀ y, HasDerivAt f (f' y) y)
    (hf'_cont : Continuous f') (hf_bound : ∀ y : ℝ, |f y| ≤ C * (1 + Real.log (1 + |y|)))
    (hf'_bound : ∀ y : ℝ, |f' y| ≤ M) {z : ℂ} (hz0 : 0 < z.re) (hz1 : z.re < 1) :
    poissonStripExt f f' z = stripPoissonIntegral f z := by
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun y => (hf_deriv y).continuousAt
  let fk : ℝ → ℂ := fun u => stripPoissonHolomKernel (z.re : ℂ) u * (f z.im : ℂ)
  let fsub : ℝ → ℂ :=
    fun u => stripPoissonHolomKernel (z.re : ℂ) u * ((f (z.im + u) - f z.im : ℝ) : ℂ)
  let fsh : ℝ → ℂ := fun u =>
    (I / 2) * (((Real.tanh (π * u) - Real.tanh (π * (z.im + u))) * f (z.im + u) : ℝ) : ℂ)
  have hint_sub : Integrable fsub :=
    integrable_stripPoissonHolomKernel_shift_sub hC hf_cont hf_bound hz0 hz1
  have hint_shift : Integrable fsh := by
    simpa [fsh, Complex.ofReal_mul] using
      (integrable_tanh_shift_mul hC hf_cont hf_bound z.im).const_mul (I / 2)
  have hint_k0 : Integrable fk :=
    (integrable_stripPoissonHolomKernel hz0 hz1).mul_const (f z.im : ℂ)
  have hsub_split :
      ∫ u : ℝ, fsub u = (∫ u in Iic (0 : ℝ), fsub u) + (∫ u in Ioi (0 : ℝ), fsub u) := by
    rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint_sub.integrableOn hint_sub.integrableOn]
  have hshift_eq : stripPoissonIntegral f z = ∫ u : ℝ, (fk + fsub + fsh) u := by
    rw [stripPoissonIntegral, ← integral_add_left_eq_self (fun y =>
      stripPoissonHolomKernel z y * (f y : ℂ)) z.im]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp [fk, fsub, fsh]
    rw [stripPoissonHolomKernel_shift z u]
    push_cast
    ring
  rw [hshift_eq, show ∫ u : ℝ, (fk + fsub + fsh) u = (∫ u, fk u) + (∫ u, fsub u) + ∫ u, fsh u from
      (integral_add (hint_k0.add hint_sub) hint_shift).trans
        (congrArg (· + ∫ u, fsh u) (integral_add hint_k0 hint_sub)),
    integral_mul_const, integral_stripPoissonHolomKernel_real hz0 hz1, integral_const_mul,
    hsub_split,
    integral_Iic_stripPoissonHolomKernel_mul_sub hC hf_deriv hf'_cont hf_bound hf'_bound hz0 hz1,
    integral_Ioi_stripPoissonHolomKernel_mul_sub hC hf_deriv hf'_cont hf_bound hf'_bound hz0 hz1,
    poissonStripExt]
  push_cast
  ring

/-- **One-Sided Poisson Strip Extension Helper** (used by `rademacher_strip_interpolant`;
specializes [Rademacher1959], §2, pp. 192–194, eqs. (2.4)–(2.7) and (2.51)–(2.53) to zero
right-boundary datum on `Re z = 1` under extra regularity).

Given left-boundary data `f : ℝ → ℝ` with continuous bounded derivative `f'` and logarithmic growth
`O(1 + Real.log (1 + |y|))`, there exists a continuous function `h : ℂ → ℂ` analytic on
`{z : ℂ | 0 < z.re ∧ z.re < 1}` satisfying `(h (t * I)).re = f t`, `(h (1 + t * I)).re = 0`, and
`|(h z).re| ≤ K * (1 + Real.log (1 + |z.im|))` uniformly on the closed strip `0 ≤ z.re ≤ 1`. -/
public theorem exists_strip_harmonic_holomorphic_extension
    {f f' : ℝ → ℝ} {C M : ℝ}
    (hf_deriv : ∀ y : ℝ, HasDerivAt f (f' y) y) (hf'_cont : Continuous f')
    (hf_bound : ∀ y : ℝ, |f y| ≤ C * (1 + Real.log (1 + |y|)))
    (hf'_bound : ∀ y : ℝ, |f' y| ≤ M) :
    ∃ h : ℂ → ℂ,
      Continuous h ∧
      DifferentiableOn ℂ h {z : ℂ | 0 < z.re ∧ z.re < 1} ∧
      (∀ t : ℝ, (h ((t : ℂ) * I)).re = f t) ∧
      (∀ t : ℝ, (h (1 + (t : ℂ) * I)).re = 0) ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 →
        |(h z).re| ≤ K * (1 + Real.log (1 + |z.im|)) := by
  have hC : 0 ≤ C := by simpa using (abs_nonneg (f 0)).trans (hf_bound 0)
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun y => (hf_deriv y).continuousAt
  rcases abs_re_stripPoissonIntegral_le hC hf_cont hf_bound with ⟨K, hK, hK_bd⟩
  refine ⟨poissonStripExt f f', continuous_poissonStripExt hC hf_cont hf'_cont hf_bound hf'_bound,
    (differentiableOn_stripPoissonIntegral hC hf_cont hf_bound).congr fun z hz =>
      poissonStripExt_eq_stripPoissonIntegral hC hf_deriv hf'_cont hf_bound hf'_bound hz.1 hz.2,
    poissonStripExt_re_zero f f', poissonStripExt_re_one f f', max C K, le_max_of_le_left hC,
    fun z hz0 hz1 => ?_⟩
  have hlog : 0 ≤ 1 + Real.log (1 + |z.im|) :=
    add_nonneg zero_le_one (Real.log_nonneg (by linarith [abs_nonneg z.im]))
  rcases eq_or_lt_of_le hz0 with h0 | h0
  · nth_rw 1 [show z = (z.im : ℂ) * I from Complex.ext (by simp [← h0]) (by simp)]
    rw [poissonStripExt_re_zero]
    exact (hf_bound z.im).trans (mul_le_mul_of_nonneg_right (le_max_left C K) hlog)
  rcases eq_or_lt_of_le hz1 with h1 | h1
  · nth_rw 1 [show z = 1 + (z.im : ℂ) * I from Complex.ext (by simp [h1]) (by simp)]
    rw [poissonStripExt_re_one, abs_zero]
    exact mul_nonneg (le_max_of_le_left hC) hlog
  rw [poissonStripExt_eq_stripPoissonIntegral hC hf_deriv hf'_cont hf_bound hf'_bound h0 h1]
  exact (hK_bd z h0 h1).trans (mul_le_mul_of_nonneg_right (le_max_right C K) hlog)

end Cslib.ForMathlib.Complex
