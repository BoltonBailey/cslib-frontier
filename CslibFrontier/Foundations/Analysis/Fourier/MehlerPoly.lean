/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.RingTheory.Polynomial.Hermite.Basic

import CslibFrontier.Foundations.Analysis.Fourier.BecknerTwoPoint
import CslibFrontier.Foundations.BooleanAnalysis.CentralLimit
import CslibFrontier.Foundations.Data.BitString.Sign
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.ExpectPi
import CslibFrontier.Foundations.MeasureTheory.Integral.MinkowskiIntegral
import CslibFrontier.Foundations.MeasureTheory.Measure.WeakConvergenceMoments
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Moments.IntegrableExpMul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Polynomial Mehler Kernel Contraction via the Rademacher CLT

This module proves the polynomial case of Beckner's Theorem 2 ([Beckner1975], eqs. `[7]`–`[8]`,
p. 638) via the central limit theorem applied to the tensorized complex two-point contraction
on the discrete Rademacher cube:

* **Mehler kernel and Hermite eigenfunctions** (`mehlerKernel`, `mehlerOp`, `mehlerOp_hermite`):
  for `ω = I * √(p - 1)` and standard Gaussian measure `gaussianReal 0 1`, the
  Mehler kernel operator `mehlerOp ω` diagonalizes the probabilists' Hermite polynomials with
  `mehlerOp ω (fun y => (Polynomial.hermite m).eval y) x = ω ^ m * (Polynomial.hermite m).eval x`.
* **Rademacher cube contraction**: inductive application of Beckner's Lemma 1
  (`eLpNorm_twoPointOp_le`) and Lemma 2 (`eLpNorm_kernelOp_prod_le`) gives
  `‖T_ω^{(N)}‖_{L^p → L^q} ≤ 1` on `(Fin N → Bool)` with `T_ω^{(N)}(φ_{N,m}) = ω^m φ_{N,m}`.
* **Krawtchouk-to-Hermite CLT** (`eLpNorm_mehlerOp_poly_le`): uniform subgaussian moment bounds
  on normalized Rademacher sums transfer the cube contraction to Beckner's polynomial contraction
  `‖mehlerOp ω P‖_{L^q(gaussianReal 0 1)} ≤ ‖P‖_{L^p(gaussianReal 0 1)}` for `1 < p ≤ 2`. The full
  `L^p` continuous extension `mehlerCLM` and the restricted `L^2` pointwise identification
  `eLpNorm_mehlerOp_le` live in `MehlerHermite`.

## Main results

* `Cslib.ForMathlib.Analysis.Fourier.mehlerOp_hermite` and `mehlerOp_hermite_sum`: Hermite
  polynomials are eigenfunctions of `mehlerOp (I * r)` for every `r : ℝ`.
* `Cslib.ForMathlib.Analysis.Fourier.memLp_poly_gaussianReal`: polynomials lie in every
  `L^r(gaussianReal 0 1)`.
* `Cslib.ForMathlib.Analysis.Fourier.eLpNorm_mehlerOp_poly_le`: Beckner's Theorem 2 on
  polynomials.

## References

* [W. Beckner, *Inequalities in Fourier Analysis on $R^n$*][Beckner1975], Theorem 2,
  eqs. `[7]`–`[8]`, pp. 638–641.
-/

public section

open MeasureTheory Complex Real ProbabilityTheory Filter Cslib.BitString
  Cslib.ForMathlib.MeasureTheory
open Cslib.ForMathlib.Fintype (prod_expect)
open scoped ENNReal Finset NNReal Polynomial Topology

namespace Cslib.ForMathlib.Analysis.Fourier

/-! ### Standard Gaussian measure and the Mehler kernel operator -/

section MehlerKernel

/-- The Mehler kernel `K_ω(x, y)` ([Beckner1975], eq. `[7]`). -/
noncomputable def mehlerKernel (ω : ℂ) (x y : ℝ) : ℂ :=
  (1 - ω ^ 2) ^ (-(1 / 2 : ℂ)) *
    cexp (-(ω ^ 2 * ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) - 2 * ω * x * y) / (2 * (1 - ω ^ 2)))

/-- The Mehler kernel integral operator `T_ω f(x) = ∫ y, K_ω(x, y) f(y) dμ(y)` with respect to
`gaussianReal 0 1` ([Beckner1975], eq. `[7]`). -/
noncomputable def mehlerOp (ω : ℂ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  kernelOp (gaussianReal 0 1) (mehlerKernel ω) f x

/-- Unfolding lemma for `mehlerOp`. -/
theorem mehlerOp_apply (ω : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    mehlerOp ω f x = ∫ y, mehlerKernel ω x y * f y ∂gaussianReal 0 1 := by
  rw [mehlerOp, kernelOp_apply]

/-- Completing the square for `mehlerKernel (I * r) x y * exp (-y^2 / 2)`. -/
private lemma mehlerKernel_mul_gaussian_eq (r x y : ℝ) :
    mehlerKernel (I * ↑r) x y * ↑(gaussianPDFReal 0 1 y) =
      ↑((√(2 * π) * √(1 + r ^ 2))⁻¹) *
        cexp (-((2 * (1 + r ^ 2) : ℝ)⁻¹ : ℂ) * (y : ℂ) ^ 2 +
          ((I * ↑r * ↑x / ((1 + r ^ 2 : ℝ) : ℂ)) * (y : ℂ)) +
          (-((I * ↑r) ^ 2 * (x : ℂ) ^ 2 / (2 * ((1 + r ^ 2 : ℝ) : ℂ))))) := by
  have h1r : (0 : ℝ) < 1 + r ^ 2 := by positivity
  have h1w : (1 - (I * (r : ℂ)) ^ 2 : ℂ) = ((1 + r ^ 2 : ℝ) : ℂ) := by
    simp only [mul_pow, I_sq, ofReal_add, ofReal_one, ofReal_pow]
    ring
  have hcpow : (1 - (I * (r : ℂ)) ^ 2) ^ (-(1 / 2 : ℂ)) = ↑((√(1 + r ^ 2))⁻¹) := by
    rw [h1w, show -(1 / 2 : ℂ) = ↑(-(1 / 2 : ℝ)) by norm_num, ← ofReal_cpow h1r.le,
      rpow_neg h1r.le, Real.sqrt_eq_rpow, one_div]
  simp only [mehlerKernel, hcpow, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  rw [Complex.ofReal_mul, Complex.ofReal_exp, mul_mul_mul_comm, ← Complex.ofReal_mul, ← mul_inv,
    mul_comm (√(1 + r ^ 2)), ← Complex.exp_add]
  congr 2
  have hne : (1 + (r : ℂ) ^ 2) ≠ 0 := by exact_mod_cast h1r.ne'
  rw [h1w]
  simp only [mul_pow, I_sq]
  push_cast
  field_simp
  ring

/-- Norm of the complex Mehler kernel `mehlerKernel (I * r) x y` weighted by the standard
Gaussian density `gaussianPDFReal 0 1 y`. -/
theorem norm_mehlerKernel_mul_gaussian (r x y : ℝ) :
    ‖mehlerKernel (I * ↑r) x y * ↑(gaussianPDFReal 0 1 y)‖ =
      (√(2 * π) * √(1 + r ^ 2))⁻¹ *
        rexp (r ^ 2 * x ^ 2 / (2 * (1 + r ^ 2))) * rexp (-(2 * (1 + r ^ 2))⁻¹ * y ^ 2) := by
  rw [mehlerKernel_mul_gaussian_eq, Complex.norm_mul, Complex.norm_real, Complex.norm_exp,
    Real.norm_of_nonneg (by positivity), mul_assoc _ (rexp _), ← Real.exp_add]
  congr 2
  simp only [← Complex.ofReal_inv, ← Complex.ofReal_pow, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_mul, mul_pow, I_sq, Complex.add_re, Complex.neg_re, Complex.mul_re,
    Complex.div_ofReal_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.one_re]
  ring

private lemma integrable_pow_mul_mehlerKernel_gaussian (r x : ℝ) (k : ℕ) :
    Integrable (fun y : ℝ => (y : ℂ) ^ k * (mehlerKernel (I * ↑r) x y * ↑(gaussianPDFReal 0 1 y)))
      volume := by
  have hk : (-1 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg k)
  refine ((integrable_rpow_mul_exp_neg_mul_sq (by positivity : 0 < (2 * (1 + r ^ 2))⁻¹)
    hk).norm.const_mul
    ((√(2 * π) * √(1 + r ^ 2))⁻¹ * rexp (r ^ 2 * x ^ 2 / (2 * (1 + r ^ 2))))).mono' ?_
    (.of_forall fun y => ?_)
  · unfold mehlerKernel gaussianPDFReal
    fun_prop
  · rw [Complex.norm_mul, Complex.norm_pow, Complex.norm_real, norm_mehlerKernel_mul_gaussian,
      Real.rpow_natCast, norm_mul, norm_pow, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact le_of_eq (by ring)

private lemma integrable_poly_mul_mehlerKernel_gaussian (r x : ℝ) (Q : ℂ[X]) :
    Integrable
      (fun y : ℝ => Q.eval (y : ℂ) * (mehlerKernel (I * ↑r) x y * ↑(gaussianPDFReal 0 1 y)))
      volume := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
      exact (hp.add hq).congr (.of_forall fun y => by simp [Polynomial.eval_add, add_mul])
  | monomial n a =>
      simpa only [Polynomial.eval_monomial, mul_assoc] using
        (integrable_pow_mul_mehlerKernel_gaussian r x n).const_mul a

private lemma mehlerOp_eq_integral_volume (r x : ℝ) (f : ℝ → ℂ) :
    mehlerOp (I * ↑r) f x =
      ∫ y : ℝ, f y * (mehlerKernel (I * ↑r) x y * ↑(gaussianPDFReal 0 1 y)) := by
  rw [mehlerOp_apply, integral_gaussianReal_eq_integral_smul one_ne_zero]
  exact integral_congr_ae <| .of_forall fun y => by
    simp only [real_smul]
    ring

/-- For `ω = I * r`, `mehlerOp ω 1 x = 1`. -/
private lemma mehlerOp_one (r x : ℝ) :
    mehlerOp (I * ↑r) (fun _ => 1) x = 1 := by
  have h1r : 0 < 1 + r ^ 2 := by positivity
  rw [mehlerOp_eq_integral_volume]
  simp_rw [one_mul, mehlerKernel_mul_gaussian_eq, integral_const_mul]
  rw [integral_cexp_quadratic (by
    simpa only [Complex.neg_re, ← Complex.ofReal_inv, Complex.ofReal_re] using
      neg_lt_zero.mpr (by positivity : (0 : ℝ) < (2 * (1 + r ^ 2))⁻¹))]
  have hexp0 : -((I * ↑r) ^ 2 * (x : ℂ) ^ 2 / (2 * ((1 + r ^ 2 : ℝ) : ℂ))) -
      (I * ↑r * ↑x / ((1 + r ^ 2 : ℝ) : ℂ)) ^ 2 /
        (4 * -((2 * (1 + r ^ 2) : ℝ)⁻¹ : ℂ)) = 0 := by
    have hne : (1 + (r : ℂ) ^ 2) ≠ 0 := by exact_mod_cast h1r.ne'
    push_cast
    field_simp
    simp only [I_sq]
    ring
  have hsqrt : (π / -(-((2 * (1 + r ^ 2) : ℝ)⁻¹ : ℂ))) ^ (1 / 2 : ℂ) =
      ↑(√(2 * π) * √(1 + r ^ 2)) := by
    rw [neg_neg, div_inv_eq_mul, show (1 / 2 : ℂ) = ↑(1 / 2 : ℝ) by norm_num, ← ofReal_mul,
      ← ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow,
      show π * (2 * (1 + r ^ 2)) = (2 * π) * (1 + r ^ 2) by ring, Real.sqrt_mul (by positivity)]
  rw [hexp0, Complex.exp_zero, mul_one, hsqrt, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (by positivity), Complex.ofReal_one]

private lemma mehlerOp_X_mul_eval (r x : ℝ) (Q : ℂ[X]) :
    mehlerOp (I * ↑r) (fun y => (Polynomial.X * Q).eval (y : ℂ)) x =
      (I * ↑r * ↑x) * mehlerOp (I * ↑r) (fun y => Q.eval (y : ℂ)) x +
        (1 - (I * ↑r) ^ 2) *
          mehlerOp (I * ↑r) (fun y => (Polynomial.derivative Q).eval (y : ℂ)) x := by
  have h1r : (1 - (I * (r : ℂ)) ^ 2 : ℂ) = ((1 + r ^ 2 : ℝ) : ℂ) := by
    push_cast
    rw [mul_pow, I_sq]
    ring
  have hne : ((1 + r ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 1 + r ^ 2).ne'
  set K : ℝ → ℂ := fun y => mehlerKernel (I * ↑r) x y * ↑(gaussianPDFReal 0 1 y)
  set K' : ℝ → ℂ := fun y => -(((y : ℂ) - I * ↑r * ↑x) / ((1 + r ^ 2 : ℝ) : ℂ)) * K y
  have hK' (y : ℝ) : HasDerivAt K (K' y) y := by
    have hid : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
    refine (show K = fun t : ℝ => _ from funext (mehlerKernel_mul_gaussian_eq r x)) ▸
      (((((hid.pow 2).const_mul _).add (hid.const_mul _)).add_const _).cexp.const_mul
        _).congr_deriv ?_
    simp only [K', K, mehlerKernel_mul_gaussian_eq r x y, Nat.cast_ofNat, Nat.reduceSub, pow_one,
      Pi.add_apply, Pi.pow_apply]
    push_cast
    field_simp
    ring
  have hint_prod : Integrable (fun y : ℝ => Q.eval (y : ℂ) * K' y) volume :=
    (((integrable_poly_mul_mehlerKernel_gaussian r x (Polynomial.X * Q)).add
      ((integrable_poly_mul_mehlerKernel_gaussian r x Q).const_mul (-(I * ↑r * ↑x)))).div_const
      (-((1 + r ^ 2 : ℝ) : ℂ))).congr <| .of_forall fun y => by
        simp only [K', Pi.add_apply, Polynomial.eval_mul, Polynomial.eval_X]
        ring
  have h_ibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun y _ => by simpa using (Q.hasDerivAt (y : ℂ)).comp_ofReal) (fun y _ => hK' y) hint_prod
    (integrable_poly_mul_mehlerKernel_gaussian r x (Polynomial.derivative Q))
    (integrable_poly_mul_mehlerKernel_gaussian r x Q)
  have h_pt (y : ℝ) : (Polynomial.X * Q).eval (y : ℂ) * K y =
      (I * ↑r * ↑x) * (Q.eval (y : ℂ) * K y) - (1 - (I * ↑r) ^ 2) * (Q.eval (y : ℂ) * K' y) := by
    simp only [K', h1r, Polynomial.eval_mul, Polynomial.eval_X]
    field_simp
    ring
  simp_rw [mehlerOp_eq_integral_volume,
    show ∀ y, mehlerKernel (I * ↑r) x y * ↑(gaussianPDFReal 0 1 y) = K y from fun _ => rfl]
  rw [integral_congr_ae (.of_forall h_pt),
    integral_sub ((integrable_poly_mul_mehlerKernel_gaussian r x Q).const_mul _)
      (hint_prod.const_mul _),
    integral_const_mul, integral_const_mul, h_ibp, mul_neg, sub_neg_eq_add]

/-- Additivity of `mehlerOp (I * ↑r)` on complex polynomials. -/
theorem mehlerOp_add_poly (r x : ℝ) (P Q : ℂ[X]) :
    mehlerOp (I * ↑r) (fun y => (P + Q).eval (y : ℂ)) x =
      mehlerOp (I * ↑r) (fun y => P.eval (y : ℂ)) x +
        mehlerOp (I * ↑r) (fun y => Q.eval (y : ℂ)) x := by
  simp_rw [mehlerOp_eq_integral_volume, Polynomial.eval_add, add_mul]
  exact integral_add (integrable_poly_mul_mehlerKernel_gaussian r x P)
    (integrable_poly_mul_mehlerKernel_gaussian r x Q)

/-- Complex scalar homogeneity of `mehlerOp (I * ↑r)` on polynomials. -/
theorem mehlerOp_smul_poly (r x : ℝ) (c : ℂ) (P : ℂ[X]) :
    mehlerOp (I * ↑r) (fun y => (c • P).eval (y : ℂ)) x =
      c * mehlerOp (I * ↑r) (fun y => P.eval (y : ℂ)) x := by
  simp_rw [mehlerOp_apply, Polynomial.eval_smul, smul_eq_mul, mul_left_comm _ c,
    integral_const_mul]

/-- **Hermite eigenfunctions of the Mehler operator**: for every `r : ℝ` and `m : ℕ`,
`mehlerOp (I * ↑r) (fun y => ↑((Polynomial.hermite m).eval y)) x =`
`(I * ↑r) ^ m * ↑((Polynomial.hermite m).eval x)`. -/
theorem mehlerOp_hermite (r x : ℝ) (m : ℕ) :
    mehlerOp (I * ↑r) (fun y => ((Polynomial.hermite m).map (Int.castRingHom ℂ)).eval (y : ℂ)) x =
      (I * ↑r) ^ m * ((Polynomial.hermite m).map (Int.castRingHom ℂ)).eval (x : ℂ) := by
  match m with
  | 0 => simp [Polynomial.hermite_zero, mehlerOp_one]
  | 1 =>
      rw [show (Polynomial.hermite 1).map (Int.castRingHom ℂ) = Polynomial.X * 1 by
        simp [Polynomial.hermite_succ, Polynomial.hermite_zero], mehlerOp_X_mul_eval]
      simp only [Polynomial.eval_one, mehlerOp_one, Polynomial.derivative_one, Polynomial.eval_zero]
      simp [mehlerOp_apply]
  | k + 2 =>
      set H : ℕ → ℂ[X] := fun n => (Polynomial.hermite n).map (Int.castRingHom ℂ)
      have hsucc :
          H (k + 2) = Polynomial.X * H (k + 1) + (-1 : ℂ) • Polynomial.derivative (H (k + 1)) := by
        dsimp only [H]
        rw [Polynomial.hermite_succ, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X,
          ← Polynomial.derivative_map, sub_eq_add_neg, neg_one_smul]
      have hderiv : Polynomial.derivative (H (k + 1)) = ((k + 1 : ℕ) : ℂ) • H k := by
        dsimp only [H]
        rw [Polynomial.derivative_map, Polynomial.derivative_hermite]
        simp [Polynomial.smul_eq_C_mul]
      rw [show (Polynomial.hermite (k + 2)).map (Int.castRingHom ℂ) = H (k + 2) from rfl,
        hsucc, mehlerOp_add_poly, mehlerOp_smul_poly, mehlerOp_X_mul_eval,
        mehlerOp_hermite r x (k + 1), hderiv, mehlerOp_smul_poly, mehlerOp_hermite r x k]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_smul, smul_eq_mul]
      ring

/-- Every complex polynomial expands as a finite linear combination of complexified Hermite
polynomials. -/
theorem exists_hermite_coeff (P : ℂ[X]) :
    ∃ c : ℕ → ℂ, ∀ z : ℂ, P.eval z = ∑ m ∈ Finset.range (P.natDegree + 1),
      c m * ((Polynomial.hermite m).map (Int.castRingHom ℂ)).eval z := by
  let seq : Polynomial.Sequence ℂ :=
    ⟨fun k => (Polynomial.hermite k).map (Int.castRingHom ℂ),
      fun k => by rw [(Polynomial.hermite_monic k).degree_map, Polynomial.degree_hermite]⟩
  have hspan : P ∈ Submodule.span ℂ (seq '' ↑(Finset.range (P.natDegree + 1))) := by
    rw [Finset.coe_range, seq.span_degreeLT fun i _ =>
      ((Polynomial.hermite_monic i).map (Int.castRingHom ℂ)).leadingCoeff.symm ▸ isUnit_one]
    exact Polynomial.mem_degreeLT.2
      (Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.2 (Nat.lt_succ_self _)))
  obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℂ).1 hspan
  refine ⟨c, fun z => ?_⟩
  conv_lhs => rw [← hc, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun m _ => by simp [seq]

end MehlerKernel

/-! ### Rademacher cube contraction via Beckner's Lemmas 1 and 2 -/

section RademacherCube

/-- Product uniform Bernoulli probability measure on `Fin N → Bool`. -/
private noncomputable def bernoulliPi (N : ℕ) : Measure (Fin N → Bool) :=
  Measure.pi fun _ => ProbabilityTheory.uniformOn (Set.univ : Set Bool)

private instance (N : ℕ) : IsProbabilityMeasure (bernoulliPi N) :=
  Measure.pi.instIsProbabilityMeasure _

/-- Tensorized two-point kernel `∏ i, (1 + ω * signVal (x i) * signVal (y i))` on `Fin N → Bool`.
-/
private noncomputable def rademacherKernel (ω : ℂ) (N : ℕ) (x y : Fin N → Bool) : ℂ :=
  ∏ i : Fin N, twoPointKernel ω (x i) (y i)

/-- Relation between real Bochner integrals over `bernoulliPi N` and `Finset.univ.expect`. -/
private lemma integral_bernoulliPi_eq_expect (N : ℕ) (f : (Fin N → Bool) → ℝ) :
    ∫ x, f x ∂(bernoulliPi N) = Finset.univ.expect f := by
  rw [integral_fintype .of_finite, Finset.expect_eq_sum_div_card, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [bernoulliPi, Measure.real_def, Measure.pi_singleton,
    ProbabilityTheory.uniformOn_univ, Measure.count_singleton, Fintype.card_bool,
    Nat.cast_ofNat, one_div, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul,
    div_eq_inv_mul, Fintype.card_fun, Nat.cast_pow, inv_pow]

/-- **Rademacher cube contraction**: for `1 < p ≤ 2` with Hölder conjugate `q` and
`ω = I * √(p - 1)`, `kernelOp (bernoulliPi N) (rademacherKernel ω N)` maps `L^p` to `L^q` with
norm at most `1`. -/
private lemma eLpNorm_rademacherOp_le {p q : ℝ} (hpq : Real.HolderConjugate p q) (hp2 : p ≤ 2)
    (N : ℕ) (f : (Fin N → Bool) → ℂ) :
    eLpNorm (kernelOp (bernoulliPi N) (rademacherKernel (I * ↑(√(p - 1))) N) f)
        (ENNReal.ofReal q) (bernoulliPi N) ≤
      eLpNorm f (ENNReal.ofReal p) (bernoulliPi N) := by
  have hpq_le : p ≤ q := hp2.trans (by nlinarith [hpq.mul_eq_add, hpq.lt])
  set ω : ℂ := I * ↑(√(p - 1))
  induction N with
  | zero =>
      rw [show f = fun _ => f default from funext fun x => congrArg f (Subsingleton.elim x default),
        show kernelOp (bernoulliPi 0) (rademacherKernel ω 0) (fun _ => f default) =
            fun _ => f default from
          funext fun _ => by simp [kernelOp_apply, rademacherKernel]]
      simp [eLpNorm_const, (ENNReal.ofReal_pos.2 hpq.symm.pos).ne',
        (ENNReal.ofReal_pos.2 hpq.pos).ne', IsProbabilityMeasure.ne_zero]
  | succ N ih =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => Bool) 0
      have he : MeasurePreserving e (bernoulliPi (N + 1))
          ((ProbabilityTheory.uniformOn (Set.univ : Set Bool)).prod (bernoulliPi N)) :=
        measurePreserving_piFinSuccAbove
          (fun _ => ProbabilityTheory.uniformOn (Set.univ : Set Bool)) 0
      rw [show kernelOp (bernoulliPi (N + 1)) (rademacherKernel ω (N + 1)) f =
          kernelOp ((ProbabilityTheory.uniformOn (Set.univ : Set Bool)).prod (bernoulliPi N))
            (fun a b => twoPointKernel ω a.1 b.1 * rademacherKernel ω N a.2 b.2)
            (f ∘ e.symm) ∘ e from funext fun x => by
            rw [Function.comp_apply, kernelOp_apply, ← he.symm.integral_comp', kernelOp_apply]
            exact integral_congr_ae <| .of_forall fun ⟨b, u⟩ => by
              simp [rademacherKernel, Fin.prod_univ_succ, e, Fin.tail],
        eLpNorm_comp_measurePreserving Measurable.of_discrete.aestronglyMeasurable he,
        ← eLpNorm_comp_measurePreserving Measurable.of_discrete.aestronglyMeasurable he.symm]
      simpa using eLpNorm_kernelOp_prod_le hpq.pos hpq_le (C₁ := 1) (C₂ := 1)
        Measurable.of_discrete.aestronglyMeasurable Measurable.of_discrete.aestronglyMeasurable
        (fun g₁ _ => by simpa [ω] using eLpNorm_twoPointOp_le hpq hp2 g₁)
        (fun g₂ _ => by simpa using ih g₂)
        Measurable.of_discrete.aestronglyMeasurable (.of_forall fun _ => Integrable.of_finite)
        (.of_forall fun _ => Integrable.of_finite) (.of_forall fun _ => Integrable.of_finite)

end RademacherCube

/-! ### Krawtchouk polynomials and their Hermite limit -/

section RademacherKrawtchouk

private def elemSymm (N m : ℕ) (x : Fin N → Bool) : ℝ :=
  ∑ s ∈ Finset.powersetCard m (Finset.univ : Finset (Fin N)), ∏ i ∈ s, signVal (x i)

private noncomputable def normSymm (N m : ℕ) (x : Fin N → Bool) : ℝ :=
  (m.factorial : ℝ) * (√(N : ℝ))⁻¹ ^ m * elemSymm N m x

private noncomputable def normRadSum (N : ℕ) (x : Fin N → Bool) : ℝ :=
  (√(N : ℝ))⁻¹ * ∑ i : Fin N, signVal (x i)

private lemma rademacherOp_elemSymm (ω : ℂ) (N m : ℕ) (x : Fin N → Bool) :
    kernelOp (bernoulliPi N) (rademacherKernel ω N) (fun y => (elemSymm N m y : ℂ)) x =
      ω ^ m * (elemSymm N m x : ℂ) := by
  have hfac (i : Fin N) (c : Bool) :
      (∫ b, twoPointKernel ω (x i) b * (if c then (signVal b : ℂ) else 1)
        ∂ProbabilityTheory.uniformOn (Set.univ : Set Bool)) =
        if c then ω * (signVal (x i) : ℂ) else 1 := by
    rw [integral_fintype .of_finite, Fintype.univ_bool]
    simp only [Measure.real_def, ProbabilityTheory.uniformOn_univ, Measure.count_singleton,
      Fintype.card_bool, Nat.cast_ofNat, one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      Finset.sum_pair (by decide : true ≠ false)]
    cases c <;> cases x i <;> simp [twoPointKernel_apply, signVal, Complex.real_smul] <;> ring
  rw [kernelOp_apply]
  simp_rw [elemSymm, Complex.ofReal_sum, Complex.ofReal_prod, Finset.mul_sum]
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [show (fun y => rademacherKernel ω N x y * ∏ i ∈ s, (signVal (y i) : ℂ)) =
      fun y => ∏ i : Fin N, twoPointKernel ω (x i) (y i) *
        if decide (i ∈ s) then (signVal (y i) : ℂ) else 1 from funext fun y => by
    rw [rademacherKernel, Finset.prod_mul_distrib]
    simp [Finset.prod_ite_mem],
    bernoulliPi, integral_fintype_prod_eq_prod (fun i b => twoPointKernel ω (x i) b *
      if decide (i ∈ s) then (signVal b : ℂ) else 1)]
  simp_rw [hfac]
  simp only [decide_eq_true_eq, Finset.prod_ite_mem, Finset.univ_inter,
    Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.1 hs).2]

private lemma sum_powersetCard_filter_mem {N m : ℕ} (i : Fin N) (f : Finset (Fin N) → ℝ) :
    ∑ t ∈ (Finset.powersetCard (m + 1) Finset.univ).filter (i ∈ ·), f t =
      ∑ s ∈ (Finset.powersetCard m Finset.univ).filter (i ∉ ·), f (insert i s) :=
  Finset.sum_nbij' (·.erase i) (insert i)
    (fun t ht => by
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at ht ⊢
      exact ⟨by rw [Finset.card_erase_of_mem ht.2, ht.1, Nat.add_sub_cancel],
        Finset.notMem_erase i t⟩)
    (fun s hs => by
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hs ⊢
      exact ⟨by rw [Finset.card_insert_of_notMem hs.2, hs.1], Finset.mem_insert_self i s⟩)
    (fun t ht => Finset.insert_erase (Finset.mem_filter.1 ht).2)
    (fun s hs => Finset.erase_insert (Finset.mem_filter.1 hs).2)
    (fun t ht => by rw [Finset.insert_erase (Finset.mem_filter.1 ht).2])

private noncomputable def krawPoly (N : ℕ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => Polynomial.X
  | m + 2 => Polynomial.X * krawPoly N (m + 1) -
      Polynomial.C (((m + 1 : ℕ) : ℝ) * (1 - (m : ℝ) / N)) * krawPoly N m

private lemma eval_krawPoly_normRadSum {N : ℕ} (hN : 1 ≤ N) (x : Fin N → Bool) :
    ∀ m : ℕ, (krawPoly N m).eval (normRadSum N x) = normSymm N m x
  | 0 => by simp [krawPoly, normSymm, elemSymm]
  | 1 => by simp [krawPoly, normSymm, normRadSum, elemSymm, Finset.powersetCard_one]
  | k + 2 => by
      simp only [krawPoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C, eval_krawPoly_normRadSum hN x (k + 1), eval_krawPoly_normRadSum hN x k,
        sub_eq_iff_eq_add]
      rcases le_or_gt k N with hkN | hgt
      · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        have hcard_sum (m : ℕ) (P : Fin N → Finset (Fin N) → Prop) [∀ i, DecidablePred (P i)]
            (c : ℕ) (hc : ∀ s ∈ Finset.powersetCard m (Finset.univ : Finset (Fin N)),
              (Finset.univ.filter fun i => P i s).card = c) :
            (∑ i : Fin N, ∑ s ∈ (Finset.powersetCard m Finset.univ).filter (P i),
              ∏ j ∈ s, signVal (x j)) = (c : ℝ) * elemSymm N m x := by
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm, elemSymm, Finset.mul_sum]
          exact Finset.sum_congr rfl fun s hs => by
            rw [← Finset.sum_filter, Finset.sum_const, hc s hs, nsmul_eq_mul]
        have hsplit : (∑ i : Fin N, signVal (x i)) * elemSymm N (k + 1) x =
            ((N - k : ℕ) : ℝ) * elemSymm N k x + ((k + 2 : ℕ) : ℝ) * elemSymm N (k + 2) x := by
          rw [elemSymm, Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_congr rfl fun i _ => (Finset.sum_filter_add_sum_filter_not
              (Finset.powersetCard (k + 1) Finset.univ) (i ∈ ·) _).symm, Finset.sum_add_distrib]
          congr 1
          · rw [← hcard_sum k (· ∉ ·) (N - k) fun s hs => by
              rw [show (Finset.univ.filter fun i : Fin N => i ∉ s) = sᶜ from
                  Finset.ext fun _ => by simp,
                Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.1 hs).2]]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [sum_powersetCard_filter_mem]
            refine Finset.sum_congr rfl fun s hs => ?_
            rw [Finset.prod_insert (Finset.mem_filter.1 hs).2, ← mul_assoc,
              show signVal (x i) * signVal (x i) = 1 by cases x i <;> simp [signVal], one_mul]
          · rw [← hcard_sum (k + 2) (· ∈ ·) (k + 2) fun t ht => by
              rw [Finset.filter_mem_eq_inter, Finset.univ_inter, (Finset.mem_powersetCard.1 ht).2]]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [sum_powersetCard_filter_mem]
            exact Finset.sum_congr rfl fun s hs =>
              (Finset.prod_insert (f := fun j => signVal (x j)) (Finset.mem_filter.1 hs).2).symm
        rw [show normRadSum N x * normSymm N (k + 1) x = ((k + 1).factorial : ℝ) *
            (√(N : ℝ))⁻¹ ^ (k + 2) * ((∑ i : Fin N, signVal (x i)) * elemSymm N (k + 1) x) by
            simp only [normRadSum, normSymm]
            ring, hsplit, Nat.cast_sub hkN]
        simp only [normSymm, Nat.factorial_succ, pow_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
          Nat.cast_ofNat]
        field_simp
        rw [Real.sq_sqrt (Nat.cast_nonneg N)]
        ring
      · have hz (m : ℕ) (hm : N < m) : elemSymm N m x = 0 := by
          rw [elemSymm, Finset.powersetCard_eq_empty.2 (by simpa), Finset.sum_empty]
        simp [normSymm, hz k hgt, hz (k + 1) (by omega), hz (k + 2) (by omega)]

private lemma krawPoly_natDegree_le (N : ℕ) : ∀ m : ℕ, (krawPoly N m).natDegree ≤ m
  | 0 => by simp [krawPoly]
  | 1 => by simp [krawPoly]
  | m + 2 => by
      have ih1 := krawPoly_natDegree_le N (m + 1)
      have ih0 := krawPoly_natDegree_le N m
      dsimp only [krawPoly]
      compute_degree
      omega

private lemma krawPoly_coeff_tendsto :
    ∀ (m k : ℕ), Tendsto (fun N : ℕ => (krawPoly N m).coeff k) atTop
      (𝓝 (((Polynomial.hermite m).map (Int.castRingHom ℝ)).coeff k))
  | 0, k => by simp [krawPoly, Polynomial.hermite_zero]
  | 1, k => by simp [krawPoly, Polynomial.hermite_succ, Polynomial.hermite_zero]
  | m + 2, k => by
      have hH : (Polynomial.hermite (m + 2)).map (Int.castRingHom ℝ) =
          Polynomial.X * (Polynomial.hermite (m + 1)).map (Int.castRingHom ℝ) -
            Polynomial.C ((m + 1 : ℕ) : ℝ) * (Polynomial.hermite m).map (Int.castRingHom ℝ) := by
        rw [Polynomial.hermite_succ, Polynomial.derivative_hermite]
        simp
      rw [hH]
      simp only [krawPoly, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      have ht : Tendsto (fun N : ℕ => (((m + 1 : ℕ) : ℝ) * (1 - (m : ℝ) / N))) atTop
          (𝓝 ((m + 1 : ℕ) : ℝ)) := by
        simpa using (tendsto_const_nhds (x := ((m + 1 : ℕ) : ℝ))).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).sub
            ((tendsto_const_nhds (x := (m : ℝ))).div_atTop tendsto_natCast_atTop_atTop))
      have hx : Tendsto (fun N : ℕ => (Polynomial.X * krawPoly N (m + 1)).coeff k) atTop
          (𝓝 ((Polynomial.X * (Polynomial.hermite (m + 1)).map (Int.castRingHom ℝ)).coeff k)) := by
        cases k with
        | zero => simp
        | succ k' => simpa only [Polynomial.coeff_X_mul] using krawPoly_coeff_tendsto (m + 1) k'
      exact hx.sub (ht.mul (krawPoly_coeff_tendsto m k))

private noncomputable def krawApprox (d : ℕ) (c : ℕ → ℂ) (N : ℕ) : ℂ[X] :=
  ∑ m ∈ Finset.range (d + 1), Polynomial.C (c m) * (krawPoly N m).map Complex.ofRealHom

private lemma rademacherOp_krawApprox (ω : ℂ) (d : ℕ) (c : ℕ → ℂ) {N : ℕ} (hN : 1 ≤ N)
    (x : Fin N → Bool) :
    kernelOp (bernoulliPi N) (rademacherKernel ω N)
        (fun y => (krawApprox d c N).eval (normRadSum N y : ℂ)) x =
      (krawApprox d (fun m => ω ^ m * c m) N).eval (normRadSum N x : ℂ) := by
  have heval (a : ℕ → ℂ) (y : Fin N → Bool) :
      (krawApprox d a N).eval (normRadSum N y : ℂ) =
        ∑ m ∈ Finset.range (d + 1), a m * (normSymm N m y : ℂ) := by
    simp only [krawApprox, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      show (normRadSum N y : ℂ) = Complex.ofRealHom (normRadSum N y) from rfl,
      Polynomial.eval_map_apply, eval_krawPoly_normRadSum hN]
    rfl
  simp_rw [heval, kernelOp_apply, Finset.mul_sum]
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp_rw [normSymm, Complex.ofReal_mul, mul_left_comm (rademacherKernel ω N x _),
    integral_const_mul, ← kernelOp_apply, rademacherOp_elemSymm]
  ring

private lemma krawApprox_natDegree_le (d : ℕ) (c : ℕ → ℂ) (N : ℕ) :
    (krawApprox d c N).natDegree ≤ d := by
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun m hm => ?_)
  exact (Polynomial.natDegree_C_mul_le _ _).trans <|
    Polynomial.natDegree_map_le.trans ((krawPoly_natDegree_le N m).trans
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)))

private lemma krawApprox_coeff_tendsto (d : ℕ) (c : ℕ → ℂ) (k : ℕ) :
    Tendsto (fun N : ℕ => (krawApprox d c N).coeff k) atTop
      (𝓝 ((∑ m ∈ Finset.range (d + 1),
        Polynomial.C (c m) * (Polynomial.hermite m).map (Int.castRingHom ℂ)).coeff k)) := by
  simp only [krawApprox, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_map]
  refine tendsto_finsetSum _ fun m _ => tendsto_const_nhds.mul ?_
  rw [show (Int.castRingHom ℂ) ((Polynomial.hermite m).coeff k) =
    (((Polynomial.hermite m).map (Int.castRingHom ℝ)).coeff k : ℂ) by simp [Polynomial.coeff_map]]
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp (krawPoly_coeff_tendsto m k)

end RademacherKrawtchouk

/-! ### Central limit theorem on polynomials and Beckner's Theorem 2 on polynomials -/

section GaussianCLT

private lemma expect_exp_mul_normRadSum_le (s : ℝ) (N : ℕ) :
    Finset.univ.expect (fun x : Fin N → Bool => Real.exp (s * normRadSum N x)) ≤
      Real.exp (s ^ 2 / 2) := by
  rcases N with _ | n
  · simp only [normRadSum, Nat.cast_zero, Real.sqrt_zero, inv_zero, Finset.univ_eq_empty,
      Finset.sum_empty, mul_zero, Real.exp_zero, Finset.expect_const Finset.univ_nonempty]
    exact Real.one_le_exp (by positivity)
  have hprod (x : Fin (n + 1) → Bool) :
      Real.exp (s * normRadSum (n + 1) x) =
        ∏ i : Fin (n + 1), Real.exp (s * (√(n + 1 : ℝ))⁻¹ * signVal (x i)) := by
    simp only [normRadSum, Finset.mul_sum, Real.exp_sum, Nat.cast_add, Nat.cast_one, mul_assoc]
  simp_rw [hprod]
  rw [← prod_expect (fun (_ : Fin (n + 1)) (b : Bool) =>
    Real.exp (s * (√(n + 1 : ℝ))⁻¹ * signVal b))]
  refine (Finset.prod_le_prod₀
    (g := fun _ : Fin (n + 1) => Real.exp ((s * (√(n + 1 : ℝ))⁻¹) ^ 2 / 2))
    (fun _ _ => Finset.expect_nonneg fun _ _ => (Real.exp_pos _).le) fun _ _ => by
      rw [Fintype.expect_bool, signVal_false, signVal_true, mul_one, mul_neg_one, ← Real.cosh_eq]
      exact Real.cosh_le_exp_half_sq _).trans_eq ?_
  rw [Finset.prod_const, Finset.card_fin, ← Real.exp_nsmul, nsmul_eq_mul, mul_pow, inv_pow,
    Real.sq_sqrt (by positivity)]
  congr 1
  push_cast
  field_simp

private lemma expect_normRadSum_pow_le (M N : ℕ) :
    Finset.univ.expect (fun x : Fin N → Bool => normRadSum N x ^ (2 * M)) ≤
      2 * ((2 * M).factorial : ℝ) * Real.exp (1 / 2) := by
  have hpt (x : Fin N → Bool) : normRadSum N x ^ (2 * M) ≤ ((2 * M).factorial : ℝ) *
      (Real.exp (normRadSum N x) + Real.exp (-normRadSum N x)) := by
    have hfac := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 * M).factorial)).1
      (Real.pow_div_factorial_le_exp |normRadSum N x| (abs_nonneg _) (2 * M))
    rw [pow_mul, sq_abs, ← pow_mul] at hfac
    refine (hfac.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))).trans_eq (mul_comm _ _)
    rcases abs_choice (normRadSum N x) with h | h <;> rw [h]
    · linarith [Real.exp_pos (-normRadSum N x)]
    · linarith [Real.exp_pos (normRadSum N x)]
  have h1 : Finset.univ.expect (fun x : Fin N → Bool => Real.exp (normRadSum N x)) ≤
      Real.exp (1 / 2) := by simpa using expect_exp_mul_normRadSum_le 1 N
  have h2 : Finset.univ.expect (fun x : Fin N → Bool => Real.exp (-normRadSum N x)) ≤
      Real.exp (1 / 2) := by simpa using expect_exp_mul_normRadSum_le (-1) N
  refine (Finset.expect_le_expect fun x _ => hpt x).trans ?_
  rw [← Finset.mul_expect, Finset.expect_add_distrib]
  nlinarith [Nat.cast_nonneg (α := ℝ) (2 * M).factorial]

private lemma poly_norm_rpow_le (R : ℂ[X]) {r : ℝ} (hr : 0 ≤ r) :
    ∃ C : ℝ, ∃ M : ℕ, 0 ≤ C ∧ ∀ z : ℝ, ‖R.eval (z : ℂ)‖ ^ r ≤ C * (1 + z ^ (2 * M)) := by
  set B := ∑ k ∈ Finset.range (R.natDegree + 1), ‖R.coeff k‖
  set m := Nat.ceil r
  refine ⟨B ^ r, R.natDegree * m, by positivity, fun z => ?_⟩
  set u := max 1 |z|
  have hu : 1 ≤ u := le_max_left 1 |z|
  have h1 : ‖R.eval (z : ℂ)‖ ≤ B * u ^ R.natDegree := by
    rw [Polynomial.eval_eq_sum_range]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (abs_nonneg z) (le_max_right 1 |z|) k).trans
        (pow_le_pow_right₀ hu (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))) (norm_nonneg _)
  refine (Real.rpow_le_rpow (norm_nonneg _) h1 hr).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc (u ^ R.natDegree) ^ r
      ≤ (u ^ R.natDegree) ^ (m : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hu) (Nat.le_ceil r)
    _ = u ^ (R.natDegree * m) := by rw [Real.rpow_natCast, ← pow_mul]
    _ ≤ u ^ (2 * (R.natDegree * m)) := pow_le_pow_right₀ hu (by omega)
    _ ≤ 1 + z ^ (2 * (R.natDegree * m)) := by
        rcases le_total 1 |z| with h | h
        · rw [show u = |z| from max_eq_right h, pow_mul, sq_abs, ← pow_mul]
          linarith
        · rw [show u = 1 from max_eq_left h, one_pow]
          linarith [(even_two_mul (R.natDegree * m)).pow_nonneg z]

private lemma integrable_poly_norm_rpow_gaussianReal (R : ℂ[X]) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun z : ℝ => ‖R.eval (z : ℂ)‖ ^ r) (gaussianReal 0 1) := by
  obtain ⟨C, M, _, hbound⟩ := poly_norm_rpow_le R hr
  have hint : Integrable (fun z : ℝ => C * (1 + z ^ (2 * M))) (gaussianReal 0 1) :=
    ((integrable_const 1).add (integrable_pow_of_mem_interior_integrableExpSet
      (X := fun x : ℝ => x) (μ := gaussianReal 0 1) (by simp) (2 * M))).const_mul C
  refine hint.mono'
    ((R.continuous.comp Complex.continuous_ofReal).norm.rpow_const
      fun _ => Or.inr hr).aestronglyMeasurable
    (.of_forall fun z => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact hbound z)

/-- Every complex polynomial belongs to `L^r(gaussianReal 0 1)` for all `0 < r`. -/
theorem memLp_poly_gaussianReal (R : ℂ[X]) {r : ℝ} (hr : 0 < r) :
    MemLp (fun z : ℝ => R.eval (z : ℂ)) (ENNReal.ofReal r) (gaussianReal 0 1) :=
  (integrable_norm_rpow_iff (R.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable
    (ENNReal.ofReal_pos.2 hr).ne' ENNReal.ofReal_ne_top).1
    (by simpa [ENNReal.toReal_ofReal hr.le] using integrable_poly_norm_rpow_gaussianReal R hr.le)

private lemma tendsto_expect_rpow_poly (R : ℂ[X]) {r : ℝ} (hr0 : 0 < r) :
    Tendsto (fun N : ℕ => Finset.univ.expect fun x : Fin N → Bool =>
        ‖R.eval (normRadSum N x : ℂ)‖ ^ r)
      atTop (𝓝 (∫ z : ℝ, ‖R.eval (z : ℂ)‖ ^ r ∂gaussianReal 0 1)) := by
  set f : ℝ → ℝ := fun z => ‖R.eval (z : ℂ)‖ ^ r
  have hf_cont : Continuous f :=
    (R.continuous.comp Complex.continuous_ofReal).norm.rpow_const fun _ => Or.inr hr0.le
  have hf0 (z : ℝ) : 0 ≤ f z := rpow_nonneg (norm_nonneg _) _
  obtain ⟨K, M, hK, hbd⟩ := poly_norm_rpow_le R (by linarith : 0 ≤ 2 * r)
  have hsq (z : ℝ) : f z ^ 2 ≤ K * (1 + z ^ (2 * M)) + 0 := by
    simpa [f, ← rpow_natCast (n := 2), ← rpow_mul (norm_nonneg _), mul_comm] using hbd z
  rw [Metric.tendsto_atTop]
  intro ε hε
  set C := max (1 + 2 * ((2 * M).factorial : ℝ) * Real.exp (1 / 2))
    (∫ z, (1 + z ^ (2 * M)) ∂gaussianReal 0 1)
  have hC0 : 0 ≤ C := le_trans (by positivity) (le_max_left _ _)
  set B := 3 * (K * C + 1) / ε
  have hB : 0 < B := by positivity
  have hCB : K * C / B < ε / 3 := by
    rw [div_lt_iff₀ hB]
    dsimp only [B]
    field_simp
    linarith
  let gB : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun z => min (f z) B, hf_cont.min continuous_const⟩ B fun x y => by
      simp only [ContinuousMap.coe_mk, Real.dist_eq, abs_sub_le_iff]
      constructor <;> linarith [le_min (hf0 x) hB.le, min_le_right (f x) B,
        le_min (hf0 y) hB.le, min_le_right (f y) B]
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.1
    (tendsto_expect_inv_sqrt_mul_sum_signVal gB) (ε / 3) (by positivity)
  refine ⟨N0, fun N hN => ?_⟩
  have hclamp (y : ℝ) : max (-B) (min (f y) B) = min (f y) B :=
    max_eq_right (le_trans (by linarith) (le_min (hf0 y) hB.le))
  have hΦ_nonneg (y : ℝ) : 0 ≤ 1 + y ^ (2 * M) :=
    add_nonneg zero_le_one ((even_two_mul M).pow_nonneg y)
  have h1 := MeasureTheory.abs_integral_sub_integral_max_neg_min_le (ν := bernoulliPi N)
    (Φ := fun x => 1 + normRadSum N x ^ (2 * M)) (C := C) (fun x => hΦ_nonneg _)
    Integrable.of_finite (by
      rw [integral_bernoulliPi_eq_expect, Finset.expect_add_distrib,
        Finset.expect_const Finset.univ_nonempty]
      exact (add_le_add le_rfl (expect_normRadSum_pow_le M N)).trans (le_max_left _ _))
    (h := fun x => f (normRadSum N x)) Measurable.of_discrete.aestronglyMeasurable
    (fun x => hsq _) hB
  have h2 := MeasureTheory.abs_integral_sub_integral_max_neg_min_le (ν := gaussianReal 0 1)
    (Φ := fun z => 1 + z ^ (2 * M)) (C := C) hΦ_nonneg
    ((integrable_const 1).add (integrable_pow_of_mem_interior_integrableExpSet
      (X := fun x : ℝ => x) (μ := gaussianReal 0 1) (by simp) (2 * M)))
    (le_max_right _ _) (h := f) hf_cont.aestronglyMeasurable hsq hB
  simp_rw [hclamp, integral_bernoulliPi_eq_expect, max_eq_left hK, add_zero] at h1
  simp_rw [hclamp, max_eq_left hK, add_zero] at h2
  have h3 := hN0 N hN
  change |(Finset.univ.expect fun x => min (f (normRadSum N x)) B) -
    ∫ z, min (f z) B ∂gaussianReal 0 1| < ε / 3 at h3
  change |(Finset.univ.expect fun x => f (normRadSum N x)) - ∫ z, f z ∂gaussianReal 0 1| < ε
  rw [abs_le] at h1 h2
  rw [abs_lt] at h3 ⊢
  constructor <;> linarith

private lemma tendsto_eLpNorm_poly_fixed (R : ℂ[X]) {r : ℝ} (hr0 : 0 < r) :
    Tendsto (fun N : ℕ => (eLpNorm (fun x : Fin N → Bool => R.eval (normRadSum N x : ℂ))
        (ENNReal.ofReal r) (bernoulliPi N)).toReal)
      atTop
      (𝓝 ((eLpNorm (fun z : ℝ => R.eval (z : ℂ)) (ENNReal.ofReal r)
        (gaussianReal 0 1)).toReal)) := by
  simp_rw [toReal_eLpNorm]
  rw [show (fun N : ℕ => lpNorm (fun x : Fin N → Bool => R.eval (normRadSum N x : ℂ))
        (ENNReal.ofReal r) (bernoulliPi N)) =
      fun N =>
        (Finset.univ.expect fun x : Fin N → Bool => ‖R.eval (normRadSum N x : ℂ)‖ ^ r) ^ r⁻¹ from
      funext fun N => by
        rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.2 hr0).ne'
          ENNReal.ofReal_ne_top Measurable.of_discrete.aestronglyMeasurable,
          ENNReal.toReal_ofReal hr0.le, integral_bernoulliPi_eq_expect],
    lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.2 hr0).ne' ENNReal.ofReal_ne_top
      (show AEStronglyMeasurable (fun z : ℝ => R.eval (z : ℂ)) (gaussianReal 0 1) from
        (R.continuous.comp Complex.continuous_ofReal).aestronglyMeasurable),
    ENNReal.toReal_ofReal hr0.le]
  exact (tendsto_expect_rpow_poly R hr0).rpow_const (Or.inr (by positivity))

private lemma tendsto_eLpNorm_poly_coeff (R : ℂ[X]) (R_N : ℕ → ℂ[X]) (d : ℕ)
    (hR : R.natDegree ≤ d) (hRN : ∀ N, (R_N N).natDegree ≤ d)
    (ht : ∀ k ∈ Finset.range (d + 1), Tendsto (fun N => (R_N N).coeff k) atTop (𝓝 (R.coeff k)))
    {r : ℝ} (hr : 1 ≤ r) :
    Tendsto (fun N : ℕ => (eLpNorm (fun x : Fin N → Bool => (R_N N).eval (normRadSum N x : ℂ))
        (ENNReal.ofReal r) (bernoulliPi N)).toReal)
      atTop
      (𝓝 ((eLpNorm (fun z : ℝ => R.eval (z : ℂ)) (ENNReal.ofReal r)
        (gaussianReal 0 1)).toReal)) := by
  have hr0 : 0 < r := by linarith
  have hr1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by simpa using ENNReal.ofReal_le_ofReal hr
  have hmem (N : ℕ) (g : (Fin N → Bool) → ℂ) : MemLp g (ENNReal.ofReal r) (bernoulliPi N) :=
    (memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_pos.2 hr0).ne').2
      (eLpNorm_lt_top_of_finite Measurable.of_discrete.aestronglyMeasurable)
  let ev (N : ℕ) (P : ℂ[X]) : (Fin N → Bool) → ℂ := fun x => P.eval (normRadSum N x : ℂ)
  simp_rw [toReal_eLpNorm]
  have hdiff_tendsto : Tendsto (fun N => ∑ k ∈ Finset.range (d + 1),
      ‖(R_N N).coeff k - R.coeff k‖ *
        lpNorm (ev N (Polynomial.X ^ k)) (ENNReal.ofReal r) (bernoulliPi N)) atTop (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := Finset.range (d + 1))]
    refine tendsto_finsetSum _ fun k hk => ?_
    simpa only [ev, sub_self, norm_zero, zero_mul, toReal_eLpNorm] using
      ((ht k hk).sub_const (R.coeff k)).norm.mul (tendsto_eLpNorm_poly_fixed (Polynomial.X ^ k) hr0)
  have hdiff (N : ℕ) :
      lpNorm (ev N (R_N N) - ev N R) (ENNReal.ofReal r) (bernoulliPi N) ≤
        ∑ k ∈ Finset.range (d + 1), ‖(R_N N).coeff k - R.coeff k‖ *
          lpNorm (ev N (Polynomial.X ^ k)) (ENNReal.ofReal r) (bernoulliPi N) := by
    rw [show ev N (R_N N) - ev N R =
        ∑ k ∈ Finset.range (d + 1), ((R_N N).coeff k - R.coeff k) • ev N (Polynomial.X ^ k) from
      funext fun x => by
        simp only [ev, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hRN N)),
          Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hR), ← Finset.sum_sub_distrib,
          Polynomial.eval_pow, Polynomial.eval_X, sub_mul]]
    refine (lpNorm_sum_le (fun _ _ => hmem N _) hr1).trans_eq <|
      Finset.sum_congr rfl fun k _ => by rw [lpNorm_const_smul, coe_nnNorm]
  have hfix := by simpa only [toReal_eLpNorm] using tendsto_eLpNorm_poly_fixed R hr0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hfix.sub hdiff_tendsto)
    (by simpa using hfix.add hdiff_tendsto)
    (.of_forall fun N => by
      linarith [lpNorm_le_lpNorm_add_lpNorm_sub (f := ev N R) (hmem N (ev N (R_N N))) hr1, hdiff N])
    (.of_forall fun N => by
      linarith [lpNorm_le_lpNorm_add_lpNorm_sub' (f := ev N (R_N N)) (hmem N (ev N R)) hr1,
        hdiff N])

/-- Action of `mehlerOp (I * ↑r)` on finite linear combinations of Hermite polynomials. -/
theorem mehlerOp_hermite_sum (r x : ℝ) (d : ℕ) (c : ℕ → ℂ) :
    mehlerOp (I * ↑r) (fun y => (∑ m ∈ Finset.range (d + 1),
        Polynomial.C (c m) * (Polynomial.hermite m).map (Int.castRingHom ℂ)).eval (y : ℂ)) x =
      (∑ m ∈ Finset.range (d + 1), Polynomial.C ((I * ↑r) ^ m * c m) *
        (Polynomial.hermite m).map (Int.castRingHom ℂ)).eval (x : ℂ) := by
  simp_rw [mehlerOp_eq_integral_volume, Polynomial.eval_finsetSum, Finset.sum_mul]
  rw [integral_finsetSum _ fun m _ => integrable_poly_mul_mehlerKernel_gaussian r x _]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← mehlerOp_eq_integral_volume, ← Polynomial.smul_eq_C_mul, mehlerOp_smul_poly,
    mehlerOp_hermite]
  simp only [Polynomial.eval_mul, Polynomial.eval_C]
  ring

/-- **Beckner's Theorem 2 on polynomials** ([Beckner1975], eqs. `[7]`–`[8]`): for `1 < p ≤ 2`
with Hölder conjugate `q` and `ω = I * √(p - 1)`, the Mehler operator `mehlerOp ω` is a
contraction from `L^p(gaussianReal 0 1)` to `L^q(gaussianReal 0 1)` on complex polynomials. -/
theorem eLpNorm_mehlerOp_poly_le {p q : ℝ} (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q) (P : ℂ[X]) :
    eLpNorm (mehlerOp (I * ↑(√(p - 1))) (fun y => P.eval (y : ℂ)))
        (ENNReal.ofReal q) (gaussianReal 0 1) ≤
      eLpNorm (fun y : ℝ => P.eval (y : ℂ)) (ENNReal.ofReal p) (gaussianReal 0 1) := by
  obtain ⟨c, hc⟩ := exists_hermite_coeff P
  set d := P.natDegree
  set ω := I * (√(p - 1) : ℂ)
  set H_sum : (ℕ → ℂ) → ℂ[X] := fun a => ∑ m ∈ Finset.range (d + 1),
    Polynomial.C (a m) * (Polynomial.hermite m).map (Int.castRingHom ℂ)
  have hP_eval : (fun y : ℝ => P.eval (y : ℂ)) = fun y : ℝ => (H_sum c).eval (y : ℂ) :=
    funext fun y => by simp [H_sum, Polynomial.eval_finsetSum, hc]
  have hQ_eval : mehlerOp ω (fun y => P.eval (y : ℂ)) =
      fun x : ℝ => (H_sum (fun m => ω ^ m * c m)).eval (x : ℂ) :=
    funext fun x => by
      rw [hP_eval]
      exact mehlerOp_hermite_sum (√(p - 1)) x d c
  have hdeg (a : ℕ → ℂ) : (H_sum a).natDegree ≤ d :=
    (Polynomial.natDegree_sum_le _ _).trans <| Finset.sup_le fun m hm =>
      (Polynomial.natDegree_C_mul_le _ _).trans <| by
        rw [(Polynomial.hermite_monic m).natDegree_map, Polynomial.natDegree_hermite]
        exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
  rw [hQ_eval, hP_eval]
  refine (ENNReal.toReal_le_toReal
    (memLp_poly_gaussianReal _ hpq.symm.pos).eLpNorm_lt_top.ne
    (memLp_poly_gaussianReal _ hpq.pos).eLpNorm_lt_top.ne).1 <|
    le_of_tendsto_of_tendsto
      (tendsto_eLpNorm_poly_coeff (H_sum (fun m => ω ^ m * c m))
        (krawApprox d (fun m => ω ^ m * c m)) d (hdeg _) (krawApprox_natDegree_le d _)
        (fun k _ => krawApprox_coeff_tendsto d _ k) hpq.symm.lt.le)
      (tendsto_eLpNorm_poly_coeff (H_sum c) (krawApprox d c) d (hdeg c)
        (krawApprox_natDegree_le d c) (fun k _ => krawApprox_coeff_tendsto d c k) hpq.lt.le)
      (eventually_atTop.2 ⟨1, fun N hN =>
        ENNReal.toReal_mono
          (eLpNorm_lt_top_of_finite Measurable.of_discrete.aestronglyMeasurable).ne <|
          (show _ = kernelOp (bernoulliPi N) (rademacherKernel ω N) _ from
            funext fun x => (rademacherOp_krawApprox ω d c hN x).symm) ▸
          eLpNorm_rademacherOp_le hpq hp2 N _⟩)

end GaussianCLT

/-- Unfolding lemma for `mehlerKernel`. -/
theorem mehlerKernel_apply (ω : ℂ) (x y : ℝ) :
    mehlerKernel ω x y = (1 - ω ^ 2) ^ (-(1 / 2 : ℂ)) *
      cexp (-(ω ^ 2 * ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) - 2 * ω * x * y) / (2 * (1 - ω ^ 2))) := by
  rw [mehlerKernel]

end Cslib.ForMathlib.Analysis.Fourier

end
