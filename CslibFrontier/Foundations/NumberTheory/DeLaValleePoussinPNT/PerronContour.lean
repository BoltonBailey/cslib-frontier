/-
Copyright (c) 2026 Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davide Paglieri
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogDivLogLog
import CslibFrontier.Foundations.NumberTheory.DeLaValleePoussinPNT.EulerMaclaurin
import CslibFrontier.Foundations.NumberTheory.DeLaValleePoussinPNT.ZeroFreeRegion
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.MellinInversion

/-!
# Smoothed Perron Formula and Contour Shift for `ψ₁(x)`

This module defines the integrated (smoothed) Chebyshev function
`chebyshevPsi1 x = ∑_{1 ≤ n ≤ ⌊x⌋₊} (x - n) Λ(n)`, establishes its exact vertical-line
Perron/Mellin representation, and shifts the contour into the power-log zero-free region from
`CslibFrontier/Foundations/NumberTheory/DeLaValleePoussinPNT/ZeroFreeRegion.lean` to obtain a
stretched-exponential error term `O(x ^ 2 * exp(-c * (log x) ^ (1 / 10)))` (an intermediate step
toward the classical `O(x ^ 2 * exp(-c * √(log x)))` de la Vallée Poussin bound; #13863).

## Main definitions

* `Cslib.NumberTheory.DeLaValleePoussinPNT.chebyshevPsi1`: the integrated Chebyshev function
  `ψ₁(x) = ∑_{1 ≤ n ≤ ⌊x⌋₊} (x - n) Λ(n)`.

## Main results

* `Cslib.NumberTheory.DeLaValleePoussinPNT.chebyshevPsi1_sub_eq_vertical_integral`: exact
  Perron/Mellin representation of `chebyshevPsi1 x - (x - 1) ^ 2 / 2` as a vertical integral on
  `Re(s) = c > 1`.
* `Cslib.NumberTheory.DeLaValleePoussinPNT.poly_mul_exp_neg_le`: elementary decay bound
  `u ^ k * exp(-a * u) ≤ (k / a) ^ k` for `k : ℕ`, `a > 0`, `u ≥ 0`.
* `Cslib.NumberTheory.DeLaValleePoussinPNT.exists_chebyshevPsi1_exp_log_tenth_bound`: contour-shift
  estimate `|chebyshevPsi1 x - x ^ 2 / 2| ≤ C * x ^ 2 * exp(-c * (log x) ^ (1 / 10))`.

## Implementation notes

We obtain the smoothed Perron formula directly from Mathlib's `mellinInv_mellin_eq` applied to the
compactly supported kernels `max (1 - u) 0` and `max (1 - u) 0 ^ 2 / (2 * u)`, swapping the
von Mangoldt series with the vertical integral via `integral_tsum_of_summable_integral_norm`.
Expressing the subtracted pole via `LFunctionTrivChar₁ 1` yields an integrand holomorphic on the
rectangle `[σ, c] × [-T, T]`, allowing a direct application of Cauchy's theorem
(`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`) with `T = exp((log x) ^ (1 / 10))`,
`c = 1 + 1 / log x`, and `σ = 1 - η / (log T) ^ 9`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Cslib.NumberTheory.DeLaValleePoussinPNT

open scoped BigOperators ArithmeticFunction
open Complex MeasureTheory Filter Topology Set Finset
open DirichletCharacter (LFunctionTrivChar₁)

/-! ### Smoothed Chebyshev Function `ψ₁` -/

/-- The integrated (smoothed) Chebyshev function `ψ₁(x) = ∑_{1 ≤ n ≤ ⌊x⌋₊} (x - n) Λ(n)`. -/
@[expose] public noncomputable def chebyshevPsi1 (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, (x - (n : ℝ)) * ArithmeticFunction.vonMangoldt n

/-! ### Exact Smoothed Perron/Mellin Representation for `ψ₁(x)` -/

section PerronFormula

private noncomputable def perronKernel1 (u : ℝ) : ℂ := ((max (1 - u) 0 : ℝ) : ℂ)

private noncomputable def perronKernel2 (u : ℝ) : ℂ := ((max (1 - u) 0 ^ 2 / (2 * u) : ℝ) : ℂ)

private noncomputable def perronIntegrand (x : ℝ) (s : ℂ) : ℂ :=
  (-deriv (LFunctionTrivChar₁ 1) s / LFunctionTrivChar₁ 1 s) *
    ((x : ℂ) ^ (s + 1) / (s * (s + 1)))

private lemma add_mul_I_re (a b : ℝ) : ((a : ℂ) + (b : ℂ) * I).re = a := by
  simp

private lemma add_mul_I_im (a b : ℝ) : ((a : ℂ) + (b : ℂ) * I).im = b := by
  simp

private lemma norm_s_mul_s_add_one_ge {s : ℂ} (hs : (1 / 2 : ℝ) ≤ s.re) :
    (1 / 2 : ℝ) * (1 + s.im ^ 2) ≤ ‖s * (s + 1)‖ := by
  rw [norm_mul]
  have h1 : (1 / 4 : ℝ) + s.im ^ 2 ≤ ‖s‖ ^ 2 :=
    (Complex.sq_norm s).symm ▸ (Complex.normSq_apply s).symm ▸ by nlinarith
  have h2 : (9 / 4 : ℝ) + s.im ^ 2 ≤ ‖s + 1‖ ^ 2 :=
    (Complex.sq_norm (s + 1)).symm ▸ (Complex.normSq_apply (s + 1)).symm ▸ by
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
      nlinarith
  nlinarith [mul_pow ‖s‖ ‖s + 1‖ 2,
    mul_nonneg (norm_nonneg s) (norm_nonneg (s + 1)), sq_nonneg s.im]

private lemma mul_add_one_ne_zero {s : ℂ} (hs : (1 / 2 : ℝ) ≤ s.re) : s * (s + 1) ≠ 0 :=
  mul_ne_zero (Complex.ne_zero_of_re_pos (by linarith))
    (Complex.ne_zero_of_re_pos (by linarith [Complex.add_re s 1, Complex.one_re]))

private lemma inv_norm_s_mul_s_add_one_le {s : ℂ} (hs : (1 / 2 : ℝ) ≤ s.re) :
    1 / ‖s * (s + 1)‖ ≤ 2 * (1 + s.im ^ 2)⁻¹ :=
  (div_le_div_of_nonneg_left zero_le_one (by positivity) (norm_s_mul_s_add_one_ge hs)).trans_eq
    (by field_simp [show (1 : ℝ) + s.im ^ 2 ≠ 0 by positivity])

private lemma ofReal_div_cpow_neg_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : ℂ) :
    (((a / b : ℝ) : ℂ) ^ (-s)) * (b : ℂ) = (b : ℂ) ^ (s + 1) / (a : ℂ) ^ s := by
  have hb0 : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  rw [Complex.cpow_add _ _ hb0, Complex.cpow_one, mul_div_right_comm]
  congr 1
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos ha hb).ne'),
    Complex.cpow_def_of_ne_zero hb0,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'), ← Complex.exp_sub,
    ← Complex.ofReal_log (div_pos ha hb).le, Real.log_div ha.ne' hb.ne', Complex.ofReal_sub,
    Complex.ofReal_log ha.le, Complex.ofReal_log hb.le]
  congr 1
  ring

private lemma integral_Ioc_zero_one_cpow {r : ℂ} (hr : -1 < r.re) :
    ∫ t in Ioc (0 : ℝ) 1, (t : ℂ) ^ r = 1 / (r + 1) := by
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_cpow (Or.inl hr), Complex.ofReal_one,
    Complex.ofReal_zero, Complex.one_cpow,
    Complex.zero_cpow (Complex.ne_zero_of_re_pos
      (by linarith [Complex.add_re r 1, Complex.one_re])),
    sub_zero]

private lemma integrableOn_Ioc_zero_one_cpow {r : ℂ} (hr : -1 < r.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ r) (Ioc 0 1) volume :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (intervalIntegral.intervalIntegrable_cpow' hr)

private lemma continuous_add_mul_I (c : ℝ) :
    Continuous fun t : ℝ => (c : ℂ) + (t : ℂ) * I :=
  continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

private lemma continuous_inv_sub_one {c : ℝ} (hc : 1 < c) :
    Continuous fun t : ℝ => (1 : ℂ) / (((c : ℂ) + (t : ℂ) * I) - 1) :=
  continuous_const.div ((continuous_add_mul_I c).sub continuous_const) fun t =>
    Complex.ne_zero_of_re_pos (s := (c : ℂ) + (t : ℂ) * I - 1)
      (by linarith [Complex.sub_re ((c : ℂ) + (t : ℂ) * I) 1, add_mul_I_re c t, Complex.one_re])

private lemma norm_inv_sub_one_le {c : ℝ} (hc : 1 < c) (t : ℝ) :
    ‖(1 : ℂ) / (((c : ℂ) + (t : ℂ) * I) - 1)‖ ≤ 1 / (c - 1) := by
  have h := Complex.abs_re_le_norm ((c : ℂ) + (t : ℂ) * I - 1)
  rw [Complex.sub_re, add_mul_I_re, Complex.one_re, abs_of_pos (sub_pos.mpr hc)] at h
  rw [norm_div, norm_one]
  exact div_le_div_of_nonneg_left zero_le_one (sub_pos.mpr hc) h

private lemma cpow_sub_one_mul {z s : ℂ} (hz : z ≠ 0) : z ^ (s - 1) * z = z ^ s := by
  simpa only [Complex.cpow_one, sub_add_cancel] using (Complex.cpow_add (s - 1) 1 hz).symm

private lemma mellin_eq_setIntegral_Ioc_of_eqOn_Ioi_zero {f g : ℝ → ℂ} {s : ℂ}
    (hzero : EqOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • f t) (fun _ => 0) (Ioi 1))
    (hIoc : EqOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • f t) g (Ioc 0 1))
    (hg : IntegrableOn g (Ioc 0 1) volume) :
    MellinConvergent f s ∧ mellin f s = ∫ t in Ioc 0 1, g t := by
  have hIoc_int := hg.congr_fun hIoc.symm measurableSet_Ioc
  have hIoi1_int := (integrableOn_zero (μ := volume)).congr_fun hzero.symm measurableSet_Ioi
  exact ⟨by simpa only [MellinConvergent, ← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one (α := ℝ))] using
      hIoc_int.union hIoi1_int, by
    rw [mellin, ← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
      MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        hIoc_int hIoi1_int,
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hzero,
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hIoc,
      MeasureTheory.integral_zero, add_zero]⟩

private lemma mellin_perronKernel1 {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent perronKernel1 s ∧ mellin perronKernel1 s = 1 / (s * (s + 1)) := by
  have hs1 : -1 < (s - 1).re := by linarith [Complex.sub_re s 1, Complex.one_re]
  have hi1 := integrableOn_Ioc_zero_one_cpow hs1
  have hi2 := integrableOn_Ioc_zero_one_cpow (r := s) (by linarith)
  obtain ⟨hconv, hval⟩ := mellin_eq_setIntegral_Ioc_of_eqOn_Ioi_zero (f := perronKernel1) (s := s)
    (fun t ht => by
      simp [perronKernel1, max_eq_right (show 1 - t ≤ 0 by linarith [Set.mem_Ioi.mp ht])])
    (fun t ht => by
      simp only [perronKernel1, Pi.sub_apply, smul_eq_mul,
        max_eq_left (show 0 ≤ 1 - t by linarith [ht.2]), Complex.ofReal_sub, Complex.ofReal_one]
      linear_combination -cpow_sub_one_mul (s := s) (Complex.ofReal_ne_zero.mpr ht.1.ne'))
    (hi1.sub hi2)
  refine ⟨hconv, ?_⟩
  simp only [hval, Pi.sub_apply]
  rw [MeasureTheory.integral_sub hi1 hi2, integral_Ioc_zero_one_cpow hs1,
    integral_Ioc_zero_one_cpow (by linarith), sub_add_cancel]
  field_simp [Complex.ne_zero_of_re_pos hs,
    Complex.ne_zero_of_re_pos (s := s + 1) (by linarith [Complex.add_re s 1, Complex.one_re])]
  ring

private lemma mellin_perronKernel2 {s : ℂ} (hs : 1 < s.re) :
    MellinConvergent perronKernel2 s ∧ mellin perronKernel2 s = 1 / ((s - 1) * s * (s + 1)) := by
  have hs2 : -1 < (s - 2).re := by linarith [Complex.sub_re s 2, Complex.re_ofNat 2]
  have hs1 : -1 < (s - 1).re := by linarith [Complex.sub_re s 1, Complex.one_re]
  have hi0 := integrableOn_Ioc_zero_one_cpow hs2
  have hi1 := integrableOn_Ioc_zero_one_cpow hs1
  have hi2 := integrableOn_Ioc_zero_one_cpow (r := s) (by linarith)
  have hi01 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 2) - 2 * (t : ℂ) ^ (s - 1))
      (Ioc 0 1) volume := hi0.sub (hi1.const_mul 2)
  obtain ⟨hconv, hval⟩ := mellin_eq_setIntegral_Ioc_of_eqOn_Ioi_zero (f := perronKernel2) (s := s)
    (fun t ht => by
      simp [perronKernel2, max_eq_right (show 1 - t ≤ 0 by linarith [Set.mem_Ioi.mp ht])])
    (fun t ht => by
      have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
      simp only [perronKernel2, Pi.add_apply, smul_eq_mul,
        max_eq_left (show 0 ≤ 1 - t by linarith [ht.2]),
        Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one,
        Complex.ofReal_mul, Complex.ofReal_ofNat]
      rw [← cpow_sub_one_mul (s := s) htc,
        ← (show (t : ℂ) ^ (s - 2) * (t : ℂ) = (t : ℂ) ^ (s - 1) by
          simpa only [show s - 1 - 1 = s - 2 by ring] using cpow_sub_one_mul (s := s - 1) htc)]
      field_simp [htc]
      ring)
    ((hi01.add hi2).const_mul (1 / 2 : ℂ))
  refine ⟨hconv, ?_⟩
  simp only [hval, Pi.add_apply]
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add hi01 hi2,
    MeasureTheory.integral_sub hi0 (hi1.const_mul 2), MeasureTheory.integral_const_mul,
    integral_Ioc_zero_one_cpow hs2, integral_Ioc_zero_one_cpow hs1,
    integral_Ioc_zero_one_cpow (by linarith), show s - 2 + 1 = s - 1 by ring, sub_add_cancel]
  field_simp [Complex.ne_zero_of_re_pos (s := s - 1)
      (by linarith [Complex.sub_re s 1, Complex.one_re]),
    Complex.ne_zero_of_re_pos (s := s) (by linarith),
    Complex.ne_zero_of_re_pos (s := s + 1) (by linarith [Complex.add_re s 1, Complex.one_re])]
  ring

private lemma mul_eq_vertical_integral_of_mellinInv {f : ℝ → ℂ} {x y c : ℝ} (hy : 0 < y)
    (hconv : MellinConvergent f (c : ℂ)) (hvint : Complex.VerticalIntegrable (mellin f) c volume)
    (hcont : ContinuousAt f y) :
    (x : ℂ) * f y = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ t : ℝ, (x : ℂ) * ((y : ℂ) ^ (-((c : ℂ) + (t : ℂ) * I)) *
        mellin f ((c : ℂ) + (t : ℂ) * I)) := by
  rw [← mellinInv_mellin_eq c f hy hconv hvint hcont, mellinInv, Complex.real_smul, ← mul_assoc,
    mul_comm (x : ℂ) _, mul_assoc, ← MeasureTheory.integral_const_mul (x : ℂ)]
  simp only [smul_eq_mul]

variable {x c : ℝ}

private lemma norm_perronKernel_vertical_le (hx0 : 0 < x) (hc : (1 / 2 : ℝ) ≤ c) (t : ℝ) :
    ‖(x : ℂ) ^ (((c : ℂ) + (t : ℂ) * I) + 1) /
        (((c : ℂ) + (t : ℂ) * I) * (((c : ℂ) + (t : ℂ) * I) + 1))‖ ≤
      2 * x ^ (c + 1) * (1 + t ^ 2)⁻¹ := by
  rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.add_re, add_mul_I_re,
    Complex.one_re, div_eq_mul_one_div]
  simpa only [add_mul_I_im, mul_left_comm, mul_assoc] using mul_le_mul_of_nonneg_left
    (inv_norm_s_mul_s_add_one_le (s := (c : ℂ) + (t : ℂ) * I) ((add_mul_I_re c t).symm ▸ hc))
    (Real.rpow_nonneg hx0.le (c + 1))

private lemma continuous_perronKernel_vertical (hx0 : 0 < x) (hc : (1 / 2 : ℝ) ≤ c) :
    Continuous fun t : ℝ => (x : ℂ) ^ (((c : ℂ) + (t : ℂ) * I) + 1) /
      (((c : ℂ) + (t : ℂ) * I) * (((c : ℂ) + (t : ℂ) * I) + 1)) := by
  have hlin := continuous_add_mul_I c
  have hnum : Continuous fun t : ℝ => (x : ℂ) ^ (((c : ℂ) + (t : ℂ) * I) + 1) :=
    (Complex.continuous_exp.comp (continuous_const.mul (hlin.add continuous_const))).congr
      fun t => (Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx0.ne') _).symm
  exact hnum.div (hlin.mul (hlin.add continuous_const))
    fun t => mul_add_one_ne_zero ((add_mul_I_re c t).symm ▸ hc)

private lemma integrable_mul_perronKernel_vertical {g : ℝ → ℂ} {M : ℝ} (hx0 : 0 < x)
    (hc : (1 / 2 : ℝ) ≤ c) (hM : 0 ≤ M) (hg : AEStronglyMeasurable g volume)
    (hbd : ∀ t, ‖g t‖ ≤ M) :
    Integrable (fun t : ℝ => g t * ((x : ℂ) ^ (((c : ℂ) + (t : ℂ) * I) + 1) /
      (((c : ℂ) + (t : ℂ) * I) * (((c : ℂ) + (t : ℂ) * I) + 1)))) volume :=
  (integrable_inv_one_add_sq.const_mul (M * (2 * x ^ (c + 1)))).mono'
    (hg.mul (continuous_perronKernel_vertical hx0 hc).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t => by
      rw [norm_mul]
      simpa only [mul_assoc] using mul_le_mul (hbd t)
        (norm_perronKernel_vertical_le hx0 hc t) (norm_nonneg _) hM)

private lemma perronKernel1_eq_vertical_integral (hx : 1 ≤ x) (hc : 1 < c) {n : ℕ}
    (hn : 1 ≤ n) :
    (x : ℂ) * perronKernel1 ((n : ℝ) / x) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
          ((n : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) *
            (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1))) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hvint : Complex.VerticalIntegrable (mellin perronKernel1) c volume := by
    have h := integrable_mul_perronKernel_vertical (x := 1) (c := c) (g := fun _ => 1) (M := 1)
      zero_lt_one (by linarith) zero_le_one aestronglyMeasurable_const (fun _ => by simp)
    refine h.congr (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [Complex.ofReal_one, Complex.one_cpow, one_mul,
      (mellin_perronKernel1 (by linarith [add_mul_I_re c t])).2]
  rw [mul_eq_vertical_integral_of_mellinInv (div_pos hn0 hx0)
    (mellin_perronKernel1 (by linarith [Complex.ofReal_re c])).1 hvint
    (Complex.continuous_ofReal.comp
      ((continuous_const.sub continuous_id).max continuous_const)).continuousAt]
  refine congrArg _ (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_))
  have hpow := ofReal_div_cpow_neg_mul hn0 hx0 ((c : ℂ) + (t : ℂ) * I)
  simp only [Complex.ofReal_natCast] at hpow
  dsimp only
  rw [(mellin_perronKernel1 (by linarith [add_mul_I_re c t])).2, ← mul_assoc,
    mul_comm (x : ℂ), hpow, div_mul_div_comm, mul_one]

private lemma sq_sub_one_div_two_eq_vertical_integral (hx : 1 ≤ x) (hc : 1 < c) :
    (((x - 1) ^ 2 / 2 : ℝ) : ℂ) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, (1 / (((c : ℂ) + (t : ℂ) * I) - 1)) *
          ((x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
            (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1))) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hvint : Complex.VerticalIntegrable (mellin perronKernel2) c volume :=
    (integrable_mul_perronKernel_vertical (x := 1) (c := c)
      (g := fun t => (1 : ℂ) / (((c : ℂ) + (t : ℂ) * I) - 1)) (M := 1 / (c - 1))
      zero_lt_one (by linarith) (by positivity) (continuous_inv_sub_one hc).aestronglyMeasurable
      (norm_inv_sub_one_le hc)).congr (Filter.Eventually.of_forall fun t => by
        dsimp only
        rw [Complex.ofReal_one, Complex.one_cpow, div_mul_div_comm, mul_one, ← mul_assoc,
          (mellin_perronKernel2 ((add_mul_I_re c t).symm ▸ hc)).2])
  rw [show (((x - 1) ^ 2 / 2 : ℝ) : ℂ) = (x : ℂ) * perronKernel2 (1 / x) by
      rw [perronKernel2, max_eq_left (by linarith [div_le_one_of_le₀ hx hx0.le]),
        ← Complex.ofReal_mul]
      exact congrArg Complex.ofReal (by field_simp [hx0.ne']),
    mul_eq_vertical_integral_of_mellinInv (div_pos zero_lt_one hx0)
      (mellin_perronKernel2 ((Complex.ofReal_re c).symm ▸ hc)).1 hvint
      (Complex.continuous_ofReal.continuousAt.comp
        ((((continuous_const.sub continuous_id).max continuous_const).pow 2).continuousAt.div
          (continuous_const.mul continuous_id).continuousAt (by positivity)))]
  refine congrArg _ (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_))
  have hpow := ofReal_div_cpow_neg_mul zero_lt_one hx0 ((c : ℂ) + (t : ℂ) * I)
  rw [Complex.ofReal_one, Complex.one_cpow, div_one] at hpow
  dsimp only
  rw [(mellin_perronKernel2 ((add_mul_I_re c t).symm ▸ hc)).2, ← mul_assoc, mul_comm (x : ℂ),
    hpow, mul_assoc, div_mul_div_comm, one_mul, mul_one_div]

private lemma continuous_neg_logDeriv_zetaOne_vertical (hc : 1 ≤ c) :
    Continuous fun t : ℝ =>
      -deriv (LFunctionTrivChar₁ 1) ((c : ℂ) + (t : ℂ) * I) /
        LFunctionTrivChar₁ 1 ((c : ℂ) + (t : ℂ) * I) :=
  (DirichletCharacter.continuousOn_neg_logDeriv_LFunctionTrivChar₁ 1).comp_continuous
    (continuous_add_mul_I c) fun t => Or.inr (by
      simpa only [DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
        using riemannZeta_ne_zero_of_one_le_re ((add_mul_I_re c t).symm ▸ hc))

private lemma norm_vonMangoldt_term_vertical_eq (c : ℝ) (n : ℕ) (t : ℝ) :
    ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) ((c : ℂ) + (t : ℂ) * I) n‖ =
      ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (c : ℂ) n‖ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, norm_div, norm_div,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), add_mul_I_re, Complex.ofReal_re]

private lemma integrable_vonMangoldt_term_mul_perronKernel (hx0 : 0 < x) (hc : 1 < c) (n : ℕ) :
    Integrable (fun t : ℝ => LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ))
      ((c : ℂ) + (t : ℂ) * I) n * ((x : ℂ) ^ (((c : ℂ) + (t : ℂ) * I) + 1) /
        (((c : ℂ) + (t : ℂ) * I) * (((c : ℂ) + (t : ℂ) * I) + 1)))) volume := by
  refine integrable_mul_perronKernel_vertical hx0 (by linarith) (norm_nonneg _) ?_
    (fun t => (norm_vonMangoldt_term_vertical_eq c n t).le)
  rcases eq_or_ne n 0 with rfl | hn
  · simpa only [LSeries.term_zero] using aestronglyMeasurable_const
  · have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hpow : Continuous fun t : ℝ => (n : ℂ) ^ ((c : ℂ) + (t : ℂ) * I) :=
      (Complex.continuous_exp.comp (continuous_const.mul (continuous_add_mul_I c))).congr
        fun t => (Complex.cpow_def_of_ne_zero hnc _).symm
    refine (continuous_const.div hpow fun t => by
      rw [Complex.cpow_def_of_ne_zero hnc]
      exact Complex.exp_ne_zero _).aestronglyMeasurable.congr
      (Filter.Eventually.of_forall fun t => (LSeries.term_of_ne_zero hn _ _).symm)

private lemma chebyshevPsi1_eq_vertical_integral (hx : 1 ≤ x) (hc : 1 < c) :
    (chebyshevPsi1 x : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ t : ℝ, (-deriv riemannZeta ((c : ℂ) + (t : ℂ) * I) /
          riemannZeta ((c : ℂ) + (t : ℂ) * I)) *
        ((x : ℂ) ^ (((c : ℂ) + (t : ℂ) * I) + 1) /
          (((c : ℂ) + (t : ℂ) * I) * (((c : ℂ) + (t : ℂ) * I) + 1))) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  let s : ℝ → ℂ := fun t => (c : ℂ) + (t : ℂ) * I
  let K : ℝ → ℂ := fun t => (x : ℂ) ^ (s t + 1) / (s t * (s t + 1))
  let Λc : ℕ → ℂ := fun k => (ArithmeticFunction.vonMangoldt k : ℂ)
  let F : ℕ → ℝ → ℂ := fun n t => LSeries.term Λc (s t) n * K t
  have hsum_lhs : ∑' n, ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, F n t = (chebyshevPsi1 x : ℂ) := by
    rw [tsum_congr (fun n => by
      rcases eq_or_ne n 0 with rfl | hn
      · simp [F, Λc]
      · rw [perronKernel1_eq_vertical_integral hx hc (Nat.pos_of_ne_zero hn),
          show F n = fun t =>
              Λc n * ((x : ℂ) ^ (s t + 1) / ((n : ℂ) ^ s t * (s t * (s t + 1)))) from
            funext fun t => by
              simp only [F, K, LSeries.term_of_ne_zero hn, div_mul_div_comm, mul_div_assoc],
          MeasureTheory.integral_const_mul]
        ring : ∀ n, _ = Λc n * ((x : ℂ) * perronKernel1 ((n : ℝ) / x))),
      tsum_eq_sum (s := Finset.Ioc 0 ⌊x⌋₊)]
    · rw [chebyshevPsi1, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [perronKernel1, max_eq_left (by
        linarith [(div_le_one hx0).mpr ((Nat.le_floor_iff hx0.le).mp (Finset.mem_Ioc.mp hn).2)]),
        ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      exact congrArg Complex.ofReal (by field_simp [hx0.ne'])
    · intro n hn
      rcases not_and_or.mp (Finset.mem_Ioc.not.mp hn) with hn0 | hngt
      · simp [show n = 0 by omega, Λc]
      · simp [perronKernel1, max_eq_right (show 1 - (n : ℝ) / x ≤ 0 by
          linarith [(one_lt_div hx0).mpr ((Nat.floor_lt hx0.le).mp (not_le.mp hngt))])]
  rw [← hsum_lhs, tsum_mul_left, MeasureTheory.integral_tsum_of_summable_integral_norm
    (integrable_vonMangoldt_term_mul_perronKernel hx0 hc)
    (Summable.of_nonneg_of_le (fun _ => MeasureTheory.integral_nonneg fun _ => norm_nonneg _)
      (fun n => (MeasureTheory.integral_const_mul ‖LSeries.term Λc (c : ℂ) n‖ _).symm ▸
        MeasureTheory.integral_mono (integrable_vonMangoldt_term_mul_perronKernel hx0 hc n).norm
          ((integrable_inv_one_add_sq.const_mul (2 * x ^ (c + 1))).const_mul _) fun t => by
          simpa only [F, s, K, Λc, norm_mul, norm_vonMangoldt_term_vertical_eq, mul_assoc] using
            mul_le_mul_of_nonneg_left (norm_perronKernel_vertical_le (c := c) hx0 (by linarith) t)
              (norm_nonneg (LSeries.term Λc (c : ℂ) n)))
      ((ArithmeticFunction.LSeriesSummable_vonMangoldt
        ((Complex.ofReal_re c).symm ▸ hc)).norm.mul_right _))]
  exact congrArg _ (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => by
    simpa only [F, LSeries, Λc, tsum_mul_right] using congrArg (· * K t)
      (ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
        ((add_mul_I_re c t).symm ▸ hc))))

private lemma neg_logDeriv_zetaOne_vertical_eq (hc : 1 < c) (t : ℝ) :
    -deriv (LFunctionTrivChar₁ 1) ((c : ℂ) + (t : ℂ) * I) /
        LFunctionTrivChar₁ 1 ((c : ℂ) + (t : ℂ) * I) =
      -deriv riemannZeta ((c : ℂ) + (t : ℂ) * I) / riemannZeta ((c : ℂ) + (t : ℂ) * I) -
        1 / (((c : ℂ) + (t : ℂ) * I) - 1) :=
  neg_logDeriv_LFunctionTrivChar₁_eq
    (ne_of_apply_ne Complex.re (by linarith [add_mul_I_re c t, Complex.one_re]))
    (riemannZeta_ne_zero_of_one_le_re (by linarith [add_mul_I_re c t]))

private lemma chebyshevPsi1_sub_eq_vertical_integral_zetaOne (hx : 1 ≤ x) (hc : 1 < c) :
    ((chebyshevPsi1 x - (x - 1) ^ 2 / 2 : ℝ) : ℂ) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, perronIntegrand x ((c : ℂ) + (t : ℂ) * I) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hint_main : Integrable (fun t : ℝ =>
      (-deriv riemannZeta ((c : ℂ) + (t : ℂ) * I) / riemannZeta ((c : ℂ) + (t : ℂ) * I)) *
        ((x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
          (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1)))) volume :=
    integrable_mul_perronKernel_vertical hx0 (by linarith)
      (M := ∑' n, ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (c : ℂ) n‖)
      (tsum_nonneg fun _ => norm_nonneg _)
      (((continuous_neg_logDeriv_zetaOne_vertical hc.le).add
        (continuous_inv_sub_one hc)).aestronglyMeasurable.congr
        (Filter.Eventually.of_forall fun t => by
          dsimp only [Pi.add_apply]
          rw [neg_logDeriv_zetaOne_vertical_eq hc t]
          ring))
      (fun t => by
        rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
          ((add_mul_I_re c t).symm ▸ hc)]
        exact (norm_tsum_le_tsum_norm (ArithmeticFunction.LSeriesSummable_vonMangoldt
          ((add_mul_I_re c t).symm ▸ hc)).norm).trans_eq
          (tsum_congr fun n => norm_vonMangoldt_term_vertical_eq c n t))
  rw [Complex.ofReal_sub, chebyshevPsi1_eq_vertical_integral hx hc,
    sq_sub_one_div_two_eq_vertical_integral hx hc, ← mul_sub,
    ← MeasureTheory.integral_sub hint_main
      (integrable_mul_perronKernel_vertical hx0 (by linarith) (by positivity)
        (continuous_inv_sub_one hc).aestronglyMeasurable (norm_inv_sub_one_le hc))]
  refine congrArg _ (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_))
  dsimp only [perronIntegrand]
  rw [neg_logDeriv_zetaOne_vertical_eq hc t]
  ring

/-- **Exact Smoothed Perron/Mellin Representation for `ψ₁(x)`**: for all `x ≥ 1` and `c > 1`,
`chebyshevPsi1 x - (x - 1) ^ 2 / 2` equals the vertical line integral of
`(-ζ'/ζ(s) - 1/(s - 1)) * x^(s + 1) / (s * (s + 1))` on `Re(s) = c`. -/
public theorem chebyshevPsi1_sub_eq_vertical_integral (hx : 1 ≤ x) (hc : 1 < c) :
    ((chebyshevPsi1 x - (x - 1) ^ 2 / 2 : ℝ) : ℂ) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, (-deriv riemannZeta ((c : ℂ) + (t : ℂ) * I) /
            riemannZeta ((c : ℂ) + (t : ℂ) * I) - 1 / (((c : ℂ) + (t : ℂ) * I) - 1)) *
          ((x : ℂ) ^ ((c : ℂ) + (t : ℂ) * I + 1) /
            (((c : ℂ) + (t : ℂ) * I) * ((c : ℂ) + (t : ℂ) * I + 1))) := by
  rw [chebyshevPsi1_sub_eq_vertical_integral_zetaOne hx hc]
  exact congrArg _ (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => by
    simp only [perronIntegrand, neg_logDeriv_zetaOne_vertical_eq hc t]))

end PerronFormula

/-! ### Rectangle Contour Shift for `ψ₁(x)` -/

section ContourShift

/-- Elementary polynomial-versus-exponential bound: for `k : ℕ`, `a > 0`, and `u ≥ 0`,
`u ^ k * exp(-a * u) ≤ (k / a) ^ k`. -/
public theorem poly_mul_exp_neg_le {k : ℕ} {a u : ℝ} (ha : 0 < a) (hu : 0 ≤ u) :
    u ^ k * Real.exp (-a * u) ≤ ((k : ℝ) / a) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa only [pow_zero, one_mul] using Real.exp_le_one_iff.mpr (by nlinarith)
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hpow : (a * u / k) ^ k ≤ Real.exp (a * u) :=
    (pow_le_pow_left₀ (b := Real.exp (a * u / k)) (by positivity)
      (by linarith [Real.add_one_le_exp (a * u / k)]) k).trans_eq <| by
      rw [← Real.exp_natCast_mul, mul_div_cancel₀ _ hk0.ne']
  rw [show -a * u = -(a * u) by ring, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  exact (show u ^ k = ((k : ℝ) / a) ^ k * (a * u / k) ^ k by
    rw [← mul_pow, show (k : ℝ) / a * (a * u / k) = u by field_simp [ha.ne', hk0.ne']]).trans_le
    (mul_le_mul_of_nonneg_left hpow (by positivity))

private lemma integral_compl_Ioc_inv_one_add_sq_le {T : ℝ} (hT : 0 < T) :
    ∫ t in (Ioc (-T) T)ᶜ, (1 + t ^ 2)⁻¹ ≤ 2 / T := by
  have hioi : ∫ t in Ioi T, (1 + t ^ 2)⁻¹ ≤ 1 / T :=
    (MeasureTheory.setIntegral_mono_on integrable_inv_one_add_sq.integrableOn
      (integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) hT)
      measurableSet_Ioi fun t ht => by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (hT.trans ht).le,
          Real.rpow_natCast]
        exact inv_anti₀ (pow_pos (hT.trans ht) 2) (by linarith)).trans_eq <| by
      rw [integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hT,
        show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
      ring
  have hiic : ∫ t in Iic (-T), (1 + t ^ 2)⁻¹ = ∫ t in Ioi T, (1 + t ^ 2)⁻¹ := by
    rw [MeasureTheory.integral_Iic_eq_integral_Iio,
      show Iio (-T) = Neg.neg ⁻¹' Ioi T from Set.ext fun _ => lt_neg.symm]
    have hmp := (MeasureTheory.Measure.measurePreserving_neg
      (volume : Measure ℝ)).setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun t : ℝ => (1 + t ^ 2)⁻¹) (Ioi T)
    simpa only [neg_sq] using hmp
  rw [Set.compl_Ioc, MeasureTheory.setIntegral_union
    (disjoint_left.mpr fun t h1 h2 => by linarith [Set.mem_Iic.mp h1, Set.mem_Ioi.mp h2])
    measurableSet_Ioi integrable_inv_one_add_sq.integrableOn integrable_inv_one_add_sq.integrableOn,
    hiic]
  linarith [show 1 / T + 1 / T = 2 / T by ring]

private lemma log_max_three_pow_le {y T η : ℝ} (hη0 : 0 < η) (hT : 3 ≤ T) (hy : |y| ≤ T) :
    (Real.log (max 3 |y|)) ^ 9 ≤ (Real.log T) ^ 9 ∧
      η / (Real.log T) ^ 9 ≤ η / (Real.log (max 3 |y|)) ^ 9 := by
  have hlog_pos : 0 < Real.log (max 3 |y|) :=
    zero_lt_one.trans (Cslib.ForMathlib.Real.one_lt_log_of_three_le (le_max_left 3 |y|))
  have hpow_le : (Real.log (max 3 |y|)) ^ 9 ≤ (Real.log T) ^ 9 :=
    pow_le_pow_left₀ hlog_pos.le (Real.log_le_log (by positivity) (max_le hT hy)) 9
  exact ⟨hpow_le, div_le_div_of_nonneg_left hη0.le (pow_pos hlog_pos 9) hpow_le⟩

private lemma poly_mul_exp_neg_split_le {k : ℕ} {a c η u : ℝ} (ha : 0 < a)
    (hc : a + η / 2 ≤ c) (hu : 0 ≤ u) :
    u ^ k * Real.exp (-c * u) ≤ ((k : ℝ) / a) ^ k * Real.exp (-(η / 2) * u) := by
  refine ((mul_le_mul_of_nonneg_left ((Real.exp_le_exp (y := -a * u + -(η / 2) * u)).mpr
    (by nlinarith)) (by positivity)).trans_eq ?_).trans
    (mul_le_mul_of_nonneg_right (poly_mul_exp_neg_le ha hu) (Real.exp_pos _).le)
  rw [Real.exp_add, ← mul_assoc]

private lemma norm_setIntegral_le_mul_integral_inv_one_add_sq {g : ℝ → ℂ} {s : Set ℝ} {M : ℝ}
    (hs : MeasurableSet s) (hg : IntegrableOn g s volume)
    (hdom : ∀ t ∈ s, ‖g t‖ ≤ M * (1 + t ^ 2)⁻¹) :
    ‖∫ t in s, g t‖ ≤ M * ∫ t in s, (1 + t ^ 2)⁻¹ := by
  rw [← MeasureTheory.integral_const_mul]
  exact (MeasureTheory.norm_integral_le_integral_norm _).trans
    (MeasureTheory.setIntegral_mono_on hg.norm
      (integrable_inv_one_add_sq.const_mul M).integrableOn hs hdom)

private lemma norm_perronIntegrand_le {x w : ℝ} (hx0 : 0 < x) (hw : (1 / 2 : ℝ) ≤ w) (t : ℝ) :
    ‖perronIntegrand x ((w : ℂ) + (t : ℂ) * I)‖ ≤
      ‖-deriv (LFunctionTrivChar₁ 1) ((w : ℂ) + (t : ℂ) * I) /
          LFunctionTrivChar₁ 1 ((w : ℂ) + (t : ℂ) * I)‖ *
        (2 * x ^ (w + 1) * (1 + t ^ 2)⁻¹) := by
  rw [perronIntegrand, norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_perronKernel_vertical_le hx0 hw t) (norm_nonneg _)

private lemma three_le_exp_of_two_le {u : ℝ} (hu : 2 ≤ u) : 3 ≤ Real.exp u :=
  (by linarith [Real.add_one_le_exp (2 : ℝ)] : (3 : ℝ) ≤ Real.exp 2).trans (Real.exp_le_exp.mpr hu)

section WithStripBound

variable {η C : ℝ} (hB : ZetaOneLogDerivBound η C)
include hB

private lemma norm_perronIntegrand_vertical_le_dom {x c : ℝ} (hx0 : 0 < x)
    (hc1 : 1 < c) (hc2 : c ≤ 2) (t : ℝ) :
    ‖perronIntegrand x ((c : ℂ) + (t : ℂ) * I)‖ ≤
      ((2 / (c - 1) + C) * (2 * x ^ (c + 1))) * (1 + t ^ 2)⁻¹ := by
  have hz_le := hB.norm_le_right ((c : ℂ) + (t : ℂ) * I)
    ((add_mul_I_re c t).symm ▸ hc1) ((add_mul_I_re c t).symm ▸ hc2)
  rw [add_mul_I_re] at hz_le
  exact ((norm_perronIntegrand_le hx0 (by linarith) t).trans
    (mul_le_mul_of_nonneg_right hz_le (by positivity))).trans_eq (by ring)

private lemma integrable_perronIntegrand_vertical {x c : ℝ} (hx0 : 0 < x)
    (hc1 : 1 < c) (hc2 : c ≤ 2) :
    Integrable (fun t : ℝ => perronIntegrand x ((c : ℂ) + (t : ℂ) * I)) volume :=
  (integrable_inv_one_add_sq.const_mul _).mono'
    ((continuous_neg_logDeriv_zetaOne_vertical hc1.le).mul
      (continuous_perronKernel_vertical hx0 (by linarith))).aestronglyMeasurable
    (Filter.Eventually.of_forall (norm_perronIntegrand_vertical_le_dom hB hx0 hc1 hc2))

private lemma differentiableOn_perronIntegrand {x σ c T : ℝ} (hx : 0 < x)
    (hT : 3 ≤ T) (hσ : σ = 1 - η / (Real.log T) ^ 9) (hσc : σ ≤ c) (hc : c ≤ 2) :
    DifferentiableOn ℂ (perronIntegrand x) (Set.uIcc σ c ×ℂ Set.uIcc (-T) T) := by
  have hσ_ge_half : (1 / 2 : ℝ) ≤ σ := hσ.symm ▸ by
    linarith [hB.eta_le_half, div_le_self hB.eta_pos.le
      (one_le_pow₀ (Cslib.ForMathlib.Real.one_lt_log_of_three_le hT).le (n := 9))]
  intro s ⟨h1, h2⟩
  rw [Set.uIcc_of_le hσc] at h1
  rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at h2
  have hdiv_le := (log_max_three_pow_le hB.eta_pos hT (abs_le.mpr h2)).2
  have hzs : LFunctionTrivChar₁ 1 s ≠ 0 :=
    hB.ne_zero s (by linarith [h1.1]) (by linarith [h1.2])
  have hd_pow : DifferentiableAt ℂ (fun z : ℂ => (x : ℂ) ^ (z + 1)) s :=
    (((hasDerivAt_id s).add_const 1).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))).differentiableAt
  exact ((((DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).deriv.differentiableAt.neg.div
    (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).differentiableAt hzs).mul
    (hd_pow.div (differentiableAt_id.mul (differentiableAt_id.add_const 1))
      (mul_add_one_ne_zero (s := s) (by linarith [h1.1]))))).differentiableWithinAt

private lemma norm_perronIntegrand_rect_pt_le {x w t u : ℝ} (hx0 : 0 < x) (hu_ge2 : 2 ≤ u)
    (hw_lo : 1 - η / u ^ 9 ≤ w) (hw_hi : w ≤ 2) (ht : |t| ≤ Real.exp u) :
    ‖perronIntegrand x ((w : ℂ) + (t : ℂ) * I)‖ ≤
      2 * C * u ^ 9 * x ^ (w + 1) * (1 + t ^ 2)⁻¹ := by
  have hw_half : (1 / 2 : ℝ) ≤ w := by
    linarith [div_le_self hB.eta_pos.le (one_le_pow₀ (by linarith : (1 : ℝ) ≤ u) (n := 9)),
      hB.eta_le_half]
  obtain ⟨hpow_le, hdiv_le⟩ := log_max_three_pow_le hB.eta_pos (three_le_exp_of_two_le hu_ge2) ht
  rw [Real.log_exp] at hpow_le hdiv_le
  have hz := hB.norm_le_region ((w : ℂ) + (t : ℂ) * I)
    (by simpa only [add_mul_I_re, add_mul_I_im] using (sub_le_sub_left hdiv_le 1).trans hw_lo)
    (by simpa only [add_mul_I_re] using hw_hi)
  rw [add_mul_I_im] at hz
  exact ((norm_perronIntegrand_le hx0 hw_half t).trans
    (mul_le_mul_of_nonneg_right
      (hz.trans (mul_le_mul_of_nonneg_left hpow_le hB.const_pos.le))
      (by positivity))).trans_eq (by ring)

private lemma norm_perronIntegrand_tail_le {x c u : ℝ} (hx0 : 0 < x)
    (hu_ge2 : 2 ≤ u) (hu10 : u ^ 10 = Real.log x)
    (hc_eq : c = 1 + 1 / Real.log x) (hx_c1 : x ^ (c + 1) = Real.exp 1 * x ^ 2)
    (hc1 : 1 < c) (hc2 : c ≤ 2) :
    ‖∫ t in (Ioc (-Real.exp u) (Real.exp u))ᶜ, perronIntegrand x ((c : ℂ) + (t : ℂ) * I)‖ ≤
      (4 * Real.exp 1 * (2 + C) * ((10 : ℕ) / (1 / 2 : ℝ)) ^ 10) * x ^ 2 *
        Real.exp (-(η / 2) * u) := by
  have hC0 := hB.const_pos
  have hcoeff : 2 / (c - 1) + C ≤ (2 + C) * u ^ 10 := by
    have h2c : 2 / (c - 1) = 2 * u ^ 10 := by
      rw [hc_eq, add_sub_cancel_left, one_div, div_inv_eq_mul, hu10]
    nlinarith [one_le_pow₀ (by linarith : (1 : ℝ) ≤ u) (n := 10)]
  have h1 := norm_setIntegral_le_mul_integral_inv_one_add_sq
    (s := (Ioc (-Real.exp u) (Real.exp u))ᶜ) measurableSet_Ioc.compl
    (integrable_perronIntegrand_vertical hB hx0 hc1 hc2).integrableOn
    (fun t _ => norm_perronIntegrand_vertical_le_dom hB hx0 hc1 hc2 t)
  have h2 := h1.trans (mul_le_mul
    (mul_le_mul_of_nonneg_right hcoeff (show (0 : ℝ) ≤ 2 * x ^ (c + 1) by positivity))
    (Real.exp_neg u ▸ div_eq_mul_inv 2 (Real.exp u) ▸
      integral_compl_Ioc_inv_one_add_sq_le (Real.exp_pos u))
    (MeasureTheory.integral_nonneg fun _ => by positivity) (by positivity))
  rw [hx_c1] at h2
  have hu10_exp := poly_mul_exp_neg_split_le (k := 10) (a := 1 / 2) (c := 1) (η := η) (u := u)
    (by norm_num) (by linarith [hB.eta_le_half]) (by linarith)
  rw [neg_one_mul] at hu10_exp
  exact (h2.trans_eq (by ring)).trans <|
    (mul_le_mul_of_nonneg_left hu10_exp
      (show (0 : ℝ) ≤ 4 * Real.exp 1 * (2 + C) * x ^ 2 by positivity)).trans_eq (by ring)

private lemma norm_perronIntegrand_horiz_le {x σ c u sgn : ℝ} (hx1 : 1 ≤ x)
    (hu_ge2 : 2 ≤ u) (hσ_eq : σ = 1 - η / u ^ 9)
    (hσc : σ < c) (hc2 : c ≤ 2) (hx_c1 : x ^ (c + 1) = Real.exp 1 * x ^ 2)
    (hsgn : |sgn| = Real.exp u) :
    ‖∫ w in σ..c, perronIntegrand x ((w : ℂ) + (sgn : ℂ) * I)‖ ≤
      (4 * Real.exp 1 * C * ((9 : ℕ) / (1 : ℝ)) ^ 9) * x ^ 2 * Real.exp (-(η / 2) * u) := by
  have hC0 := hB.const_pos
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  have hinv_t : (1 + sgn ^ 2)⁻¹ ≤ Real.exp (-2 * u) := by
    rw [← sq_abs sgn, hsgn, ← Real.exp_natCast_mul, Nat.cast_ofNat,
      show (-2 : ℝ) * u = -(2 * u) by ring, Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) (by linarith)
  have hint_le := (intervalIntegral.norm_integral_le_of_norm_le_const (fun w hw => by
    rw [Set.uIoc_of_le hσc.le] at hw
    have hxw : x ^ (w + 1) ≤ Real.exp 1 * x ^ 2 :=
      hx_c1 ▸ Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hw.2])
    exact ((norm_perronIntegrand_rect_pt_le hB hx0 hu_ge2 (by linarith [hw.1]) (by linarith [hw.2])
      hsgn.le).trans (mul_le_mul (mul_le_mul_of_nonneg_left hxw (by positivity)) hinv_t
        (by positivity) (by positivity))).trans_eq (by ring) :
    ∀ w ∈ Set.uIoc σ c, ‖perronIntegrand x ((w : ℂ) + (sgn : ℂ) * I)‖ ≤
      2 * Real.exp 1 * C * x ^ 2 * (u ^ 9 * Real.exp (-2 * u)))).trans
    (mul_le_mul_of_nonneg_left ((abs_of_pos (sub_pos.mpr hσc)).symm ▸ by
      linarith [hB.eta_le_half,
        div_le_self hB.eta_pos.le (one_le_pow₀ (by linarith : (1 : ℝ) ≤ u) (n := 9))] : |c - σ| ≤ 2)
      (by positivity))
  have hu9_exp := poly_mul_exp_neg_split_le (k := 9) (a := 1) (c := 2) (η := η) (u := u)
    zero_lt_one (by linarith [hB.eta_le_half]) (by linarith)
  nlinarith [hint_le, hu9_exp, show (0 : ℝ) ≤ 4 * Real.exp 1 * C * x ^ 2 by positivity]

private lemma norm_perronIntegrand_left_le {x σ c u : ℝ} (hx0 : 0 < x)
    (hu_ge2 : 2 ≤ u) (hσ_eq : σ = 1 - η / u ^ 9)
    (hσc : σ < c) (hc2 : c ≤ 2) (hx_s1 : x ^ (σ + 1) = x ^ 2 * Real.exp (-η * u))
    (hdiff : DifferentiableOn ℂ (perronIntegrand x)
      (Set.uIcc σ c ×ℂ Set.uIcc (-Real.exp u) (Real.exp u))) :
    ‖∫ t in (-Real.exp u)..(Real.exp u), perronIntegrand x ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      (2 * Real.pi * C * ((9 : ℕ) / (η / 2)) ^ 9) * x ^ 2 * Real.exp (-(η / 2) * u) := by
  have hη0 := hB.eta_pos
  have hC0 := hB.const_pos
  set T : ℝ := Real.exp u
  rw [intervalIntegral.integral_of_le (by linarith [Real.exp_pos u] : -T ≤ T)]
  have hcont_l : ContinuousOn (fun t : ℝ => perronIntegrand x ((σ : ℂ) + (t : ℂ) * I))
      (Icc (-T) T) :=
    hdiff.continuousOn.comp (continuous_add_mul_I σ).continuousOn fun t ht =>
      ⟨by simpa only [Set.mem_preimage, Set.uIcc_of_le hσc.le, add_mul_I_re, Set.mem_Icc] using
        ⟨le_refl σ, hσc.le⟩,
       by simpa only [Set.mem_preimage, Set.uIcc_of_le (by linarith [Real.exp_pos u] : -T ≤ T),
        add_mul_I_im] using ht⟩
  have h1 := (norm_setIntegral_le_mul_integral_inv_one_add_sq measurableSet_Ioc
    (hcont_l.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    (M := 2 * C * u ^ 9 * (x ^ 2 * Real.exp (-η * u))) fun t ht =>
      (norm_perronIntegrand_rect_pt_le hB hx0 hu_ge2 hσ_eq.ge (by linarith)
        (abs_le.mpr ⟨ht.1.le, ht.2⟩)).trans_eq (by rw [hx_s1])).trans
    (mul_le_mul_of_nonneg_left (integral_univ_inv_one_add_sq ▸ MeasureTheory.setIntegral_le_integral
      integrable_inv_one_add_sq
        (Filter.Eventually.of_forall fun _ => by positivity)) (by positivity))
  have hu9_exp := poly_mul_exp_neg_split_le (k := 9) (a := η / 2) (c := η) (η := η) (u := u)
    (half_pos hη0) (by linarith) (by linarith)
  nlinarith [h1, hu9_exp, show (0 : ℝ) ≤ 2 * Real.pi * C * x ^ 2 by positivity]

private lemma norm_perronIntegrand_rect_le {x σ c u : ℝ} (hx1 : 1 ≤ x)
    (hu_ge2 : 2 ≤ u) (hσ_eq : σ = 1 - η / u ^ 9)
    (hσc : σ < c) (hc2 : c ≤ 2) (hx_c1 : x ^ (c + 1) = Real.exp 1 * x ^ 2)
    (hx_s1 : x ^ (σ + 1) = x ^ 2 * Real.exp (-η * u)) :
    ‖∫ t in (-Real.exp u)..(Real.exp u), perronIntegrand x ((c : ℂ) + (t : ℂ) * I)‖ ≤
      (2 * Real.pi * C * ((9 : ℕ) / (η / 2)) ^ 9 +
          8 * Real.exp 1 * C * ((9 : ℕ) / (1 : ℝ)) ^ 9) *
        x ^ 2 * Real.exp (-(η / 2) * u) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  set T : ℝ := Real.exp u
  have hdiff := differentiableOn_perronIntegrand hB hx0 (three_le_exp_of_two_le hu_ge2)
    ((Real.log_exp u).symm ▸ hσ_eq) hσc.le hc2
  let z (w t : ℝ) : ℂ := (w : ℂ) + (t : ℂ) * I
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (perronIntegrand x) (z σ (-T)) (z c T)
    (by simpa only [z, add_mul_I_re, add_mul_I_im] using hdiff)
  simp only [z, add_mul_I_re, add_mul_I_im, smul_eq_mul] at hcauchy
  rw [show (∫ t in (-T)..T, perronIntegrand x (z c t)) =
      (∫ t in (-T)..T, perronIntegrand x (z σ t)) +
        (-I) * (∫ w in σ..c, perronIntegrand x (z w T)) +
        I * (∫ w in σ..c, perronIntegrand x (z w (-T))) by
      linear_combination (-I) * hcauchy +
        ((∫ t in (-T)..T, perronIntegrand x (z c t)) -
          ∫ t in (-T)..T, perronIntegrand x (z σ t)) * Complex.I_sq]
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  simp only [norm_mul, norm_neg, Complex.norm_I, one_mul]
  linarith [norm_perronIntegrand_left_le hB hx0 hu_ge2 hσ_eq hσc hc2 hx_s1 hdiff,
    norm_perronIntegrand_horiz_le hB hx1 hu_ge2 hσ_eq hσc hc2 hx_c1 (abs_of_pos (Real.exp_pos u)),
    norm_perronIntegrand_horiz_le hB hx1 hu_ge2 hσ_eq hσc hc2 hx_c1
      (by rw [abs_neg, abs_of_pos (Real.exp_pos u)])]

end WithStripBound

private lemma abs_sq_sub_one_div_two_err_le {x u η : ℝ} (hx1 : 1 ≤ x) (hη_half : η ≤ 1 / 2)
    (hu_ge2 : 2 ≤ u) (hu10 : u ^ 10 = Real.log x) :
    |(x - 1) ^ 2 / 2 - x ^ 2 / 2| ≤ x ^ 2 * Real.exp (-(η / 2) * u) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx1
  refine ((show |(x - 1) ^ 2 / 2 - x ^ 2 / 2| ≤ x by
      rw [show (x - 1) ^ 2 / 2 - x ^ 2 / 2 = -(x - 1 / 2) by ring, abs_neg,
        abs_of_nonneg (by linarith)]
      linarith).trans_eq (show x = x ^ 2 * Real.exp (-Real.log x) by
      rw [Real.exp_neg, Real.exp_log hx0]
      field_simp [hx0.ne'])).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hu10 ▸ by
      nlinarith [le_self_pow₀ (by linarith : (1 : ℝ) ≤ u) (by norm_num : 10 ≠ 0)])) (sq_nonneg x))

private lemma contour_rpow_identities {x u η : ℝ} (hx0 : 0 < x) (hu0 : 0 < u)
    (hu10 : u ^ 10 = Real.log x) :
    x ^ (1 + 1 / Real.log x + 1) = Real.exp 1 * x ^ 2 ∧
      x ^ (1 - η / u ^ 9 + 1) = x ^ 2 * Real.exp (-η * u) := by
  have hlogx0 : 0 < Real.log x := hu10 ▸ by positivity
  have hx2 : x ^ (2 : ℝ) = x ^ 2 := by exact_mod_cast Real.rpow_natCast x 2
  refine ⟨?_, ?_⟩
  · rw [show (1 + 1 / Real.log x + 1 : ℝ) = 2 + 1 / Real.log x by ring, Real.rpow_add hx0, hx2,
      Real.rpow_def_of_pos hx0, mul_one_div_cancel hlogx0.ne', mul_comm]
  · rw [show (1 - η / u ^ 9 + 1 : ℝ) = 2 + -(η / u ^ 9) by ring, Real.rpow_add hx0, hx2,
      Real.rpow_def_of_pos hx0, ← hu10, show u ^ 10 * -(η / u ^ 9) = -η * u by field_simp [hu0.ne']]

/-- Step toward the classical de la Vallée Poussin bound for `ψ₁(x)` (proving the weaker
stretched-exponential error `exp(-c * (log x) ^ (1 / 10))`, not the classical
`exp(-c * √(log x))` bound; #13863): there exist `C, c > 0` and `x₀ ≥ 2` such that for all
`x ≥ x₀`, `|chebyshevPsi1 x - x ^ 2 / 2| ≤ C * x ^ 2 * exp(-c * (log x) ^ (1 / 10))`. -/
public theorem exists_chebyshevPsi1_exp_log_tenth_bound :
    ∃ C c x₀ : ℝ, 0 < C ∧ 0 < c ∧ 2 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x →
        |chebyshevPsi1 x - x ^ 2 / 2| ≤
          C * x ^ 2 * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 10)) := by
  obtain ⟨η, C, hB⟩ := exists_zetaOneLogDerivBound
  have hη0 := hB.eta_pos
  have hC0 := hB.const_pos
  set B_tail : ℝ := 4 * Real.exp 1 * (2 + C) * ((10 : ℕ) / (1 / 2 : ℝ)) ^ 10
  set B_hor : ℝ := 8 * Real.exp 1 * C * ((9 : ℕ) / (1 : ℝ)) ^ 9
  set B_left : ℝ := 2 * Real.pi * C * ((9 : ℕ) / (η / 2)) ^ 9
  refine ⟨(B_tail + B_hor + B_left) / (2 * Real.pi) + 1, η / 2, Real.exp 1024, by positivity,
    half_pos hη0, by linarith [Real.add_one_le_exp (1024 : ℝ)], fun x hx => ?_⟩
  have hx1 : 1 ≤ x := by linarith [Real.add_one_le_exp (1024 : ℝ)]
  have hx0 : 0 < x := by linarith
  have hlogx_ge : (1024 : ℝ) ≤ Real.log x :=
    Real.log_exp 1024 ▸ Real.log_le_log (Real.exp_pos 1024) hx
  set u : ℝ := (Real.log x) ^ ((1 : ℝ) / 10)
  have hu10 : u ^ 10 = Real.log x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have hu_ge2 : (2 : ℝ) ≤ u :=
    le_of_pow_le_pow_left₀ (by norm_num : 10 ≠ 0) (by positivity)
      (by linarith [hu10, show (2 : ℝ) ^ 10 = 1024 by norm_num])
  set c : ℝ := 1 + 1 / Real.log x
  have hc1 : 1 < c := by linarith [div_pos zero_lt_one (by linarith : 0 < Real.log x)]
  have hc2 : c ≤ 2 := by
    linarith [div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ Real.log x) (by linarith)]
  obtain ⟨hx_c1, hx_s1⟩ := contour_rpow_identities (η := η) hx0 (by linarith) hu10
  refine ((abs_sub_le (chebyshevPsi1 x) ((x - 1) ^ 2 / 2) (x ^ 2 / 2)).trans <| add_le_add (by
    rw [← Real.norm_eq_abs, ← Complex.norm_real,
      chebyshevPsi1_sub_eq_vertical_integral_zetaOne hx1 hc1,
      ← MeasureTheory.integral_add_compl (s := Ioc (-Real.exp u) (Real.exp u)) measurableSet_Ioc
        (integrable_perronIntegrand_vertical hB hx0 hc1 hc2),
      ← intervalIntegral.integral_of_le (by linarith [Real.exp_pos u] : -Real.exp u ≤ Real.exp u),
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans <| add_le_add
      (norm_perronIntegrand_rect_le hB hx1 hu_ge2 rfl
        (by linarith [div_pos hη0 (pow_pos (by linarith : 0 < u) 9)]) hc2 hx_c1 hx_s1)
      (norm_perronIntegrand_tail_le hB hx0 hu_ge2 hu10 rfl hx_c1 hc1 hc2))
      (by positivity)).trans_eq (by ring) :
    |chebyshevPsi1 x - (x - 1) ^ 2 / 2| ≤
      ((B_tail + B_hor + B_left) / (2 * Real.pi)) * x ^ 2 * Real.exp (-(η / 2) * u))
    (abs_sq_sub_one_div_two_err_le hx1 hB.eta_le_half hu_ge2 hu10)).trans_eq (by ring)

end ContourShift

end Cslib.NumberTheory.DeLaValleePoussinPNT
