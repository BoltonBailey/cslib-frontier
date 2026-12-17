/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Probability.Gaussian.Real
public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.PDeriv
import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Foundations.Data.MvPolynomial.PDerivDegree
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Circular Gaussian rotation invariance and 1D polynomial variation bounds

This module provides the circular Ornstein–Uhlenbeck rotation machinery and the 1D total-variation
bound along great circles used in the rotation-induction proof of multivariate Gaussian
Carbery–Wright anticoncentration ([CarberyWright2001]; [O'Donnell, §11.6][ODonnell2014]):

1. **Circular rotation maps and Gaussian invariance:** `rotU θ x y = x cos θ + y sin θ` and
   `rotV θ x y = -x sin θ + y cos θ` preserve the product of two independent standard Gaussians
   `gaussMeasure n` (`measurePreserving_rotPair`).
2. **Complex trigonometric polynomial lift:** restricting a degree-`d` multivariate polynomial
   (or its circular derivative) to `θ ↦ rotU θ x y` lifts via `z = exp (i θ)` to a univariate
   complex polynomial of degree at most `2 d`, bounding its zeros on a period `[θ₀, θ₀ + 2π)`.
3. **1D circle variation bound:** for any degree-`≤ d` polynomial family `P` and linear
   combination `h(θ) = ∑ j, z j * P j (rotU θ x y)`, the integral of `|h'(θ)|` over the sublevel
   region `{θ ∈ [0, 2π] | |h(θ)| ≤ ε}` is at most `4 d ε` (`lintegral_abs_deriv_rotU_le`).

## Main definitions

* `ProbabilityTheory.CarberyWright.rotU`, `ProbabilityTheory.CarberyWright.rotV`: circular rotation
  coordinate maps `(x cos θ + y sin θ, -x sin θ + y cos θ)`.
* `ProbabilityTheory.CarberyWright.CircleLinCombSmooth`: smoothness specification (derivative and
  continuity) for a linear combination of polynomial evaluations along a rotated circle.

## Main results

* `ProbabilityTheory.CarberyWright.measurePreserving_rotPair`: simultaneous 2D rotation preserves
  the product of two independent standard `n`-dimensional Gaussian measures.
* `ProbabilityTheory.CarberyWright.hasDerivAt_eval_rotU`: chain rule along `θ ↦ rotU θ x y`.
* `ProbabilityTheory.CarberyWright.lintegral_abs_deriv_rotU_le`: 1D circle variation bound
  `≤ 4 d ε` in `lintegral` form over `Set.Icc 0 (2 * π)`.

## Implementation notes

* `ZerosCoverOn` bundles the zero-set inclusion and coverage invariants for induction on the number
  of critical points in an interval, avoiding nested conjunction hypotheses.
* `CircleLinCombSmooth` replaces a pair of bundled conjunctions so callers access `.hasDerivAt` and
  `.continuous_deriv` by name.

## References

* [A. Carbery and J. Wright, *Distributional and $L^q$ Norm Inequalities for Polynomials over
  Convex Bodies in $\mathbb{R}^n$*, *Math. Res. Lett.* 8(3):233–248, 2001][CarberyWright2001]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Section 11.6.
-/

public section

namespace ProbabilityTheory.CarberyWright

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

noncomputable section

/-- First rotated vector `x * cos θ + y * sin θ`. -/
@[expose] def rotU {n : ℕ} (θ : ℝ) (x y : Fin n → ℝ) : Fin n → ℝ :=
  fun i => x i * Real.cos θ + y i * Real.sin θ

/-- Second rotated vector `-x * sin θ + y * cos θ`. -/
@[expose] def rotV {n : ℕ} (θ : ℝ) (x y : Fin n → ℝ) : Fin n → ℝ :=
  fun i => -x i * Real.sin θ + y i * Real.cos θ

/-- Continuity of `p ↦ rotU (θ p) (x p) (y p)`. -/
@[fun_prop]
theorem continuous_rotU_comp {X : Type*} [TopologicalSpace X] {n : ℕ}
    {θ : X → ℝ} {x y : X → Fin n → ℝ} (hθ : Continuous θ) (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun p => rotU (θ p) (x p) (y p)) := by
  refine continuous_pi fun i => ?_
  dsimp only [rotU]
  fun_prop

/-- Continuity of `p ↦ rotV (θ p) (x p) (y p)`. -/
@[fun_prop]
theorem continuous_rotV_comp {X : Type*} [TopologicalSpace X] {n : ℕ}
    {θ : X → ℝ} {x y : X → Fin n → ℝ} (hθ : Continuous θ) (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun p => rotV (θ p) (x p) (y p)) := by
  refine continuous_pi fun i => ?_
  dsimp only [rotV]
  fun_prop

/-! ### 2D and paired Gaussian rotation invariance -/

section RotationInvariance

private theorem measurePreserving_rot2D (θ : ℝ) :
    MeasurePreserving
      (fun p : ℝ × ℝ =>
        (p.1 * Real.cos θ + p.2 * Real.sin θ, -p.1 * Real.sin θ + p.2 * Real.cos θ))
      ((gaussianReal 0 1).prod (gaussianReal 0 1))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  -- Express the 2D rotation via inner products with an orthonormal frame `(u, v)`.
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.cos θ, Real.sin θ]
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-Real.sin θ, Real.cos θ]
  have huv : ⟪u, v⟫ = 0 := by
    rw [EuclideanSpace.inner_toLp_toLp]
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  have hu_sq : ‖u‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq (x := u), EuclideanSpace.inner_toLp_toLp]
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    nlinarith [Real.cos_sq_add_sin_sq θ]
  have hu_norm : ‖u‖₊ ^ 2 = 1 := NNReal.eq (by simpa using hu_sq)
  have hv_sq : ‖v‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq (x := v), EuclideanSpace.inner_toLp_toLp]
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hv_norm : ‖v‖₊ ^ 2 = 1 := NNReal.eq (by simpa using hv_sq)
  -- Compose the measure-preserving equivalences `ℝ × ℝ → (Fin 2 → ℝ) → ℓ₂² → ℝ × ℝ`.
  have mp1 : MeasurePreserving (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)).symm
      ((gaussianReal 0 1).prod (gaussianReal 0 1))
      (Measure.pi fun _ : Fin 2 => gaussianReal 0 1) :=
    (measurePreserving_piFinTwo (fun _ : Fin 2 => gaussianReal 0 1)).symm
  have mp2 : MeasurePreserving (WithLp.toLp 2)
      (Measure.pi fun _ : Fin 2 => gaussianReal 0 1)
      (stdGaussian (EuclideanSpace ℝ (Fin 2))) :=
    measurePreserving_toLp_pi_gaussianReal (Fin 2)
  have mp3 : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 2) => (⟪u, x⟫, ⟪v, x⟫))
      (stdGaussian (EuclideanSpace ℝ (Fin 2)))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    ⟨by fun_prop, by rw [stdGaussian_map_inner_prod huv, hu_norm, hv_norm]⟩
  have hcomp : (fun x : EuclideanSpace ℝ (Fin 2) => (⟪u, x⟫, ⟪v, x⟫)) ∘
      (WithLp.toLp 2) ∘ (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)).symm =
      fun p : ℝ × ℝ =>
        (p.1 * Real.cos θ + p.2 * Real.sin θ, -p.1 * Real.sin θ + p.2 * Real.cos θ) := by
    funext p
    ext <;>
      simp [u, v, EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_two,
        MeasurableEquiv.piFinTwo]
  rw [← hcomp]
  exact mp3.comp (mp2.comp mp1)

/-- Simultaneous 2D rotation `(x, y) ↦ (rotU θ x y, rotV θ x y)` preserves the product of two
independent `n`-dimensional standard Gaussian measures. -/
theorem measurePreserving_rotPair {n : ℕ} (θ : ℝ) :
    MeasurePreserving
      (fun xy : (Fin n → ℝ) × (Fin n → ℝ) => (rotU θ xy.1 xy.2, rotV θ xy.1 xy.2))
      ((Measure.pi fun _ : Fin n => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin n => gaussianReal 0 1))
      ((Measure.pi fun _ : Fin n => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin n => gaussianReal 0 1)) := by
  let rot2D : ℝ × ℝ → ℝ × ℝ := fun p =>
    (p.1 * Real.cos θ + p.2 * Real.sin θ, -p.1 * Real.sin θ + p.2 * Real.cos θ)
  have mpA : MeasurePreserving
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)).symm
      ((Measure.pi fun _ : Fin n => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin n => gaussianReal 0 1))
      (Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
      (fun _ => gaussianReal 0 1) (fun _ => gaussianReal 0 1)).symm
  have mpB : MeasurePreserving (fun f (i : Fin n) => rot2D (f i))
      (Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))
      (Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    refine ⟨by fun_prop, ?_⟩
    rw [Measure.pi_map_pi fun _ => (measurePreserving_rot2D θ).measurable.aemeasurable]
    simp only [(measurePreserving_rot2D θ).map_eq]
  have mpC : MeasurePreserving
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n))
      (Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))
      ((Measure.pi fun _ : Fin n => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin n => gaussianReal 0 1)) :=
    measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
      (fun _ => gaussianReal 0 1) (fun _ => gaussianReal 0 1)
  have hcomp : (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)) ∘
      (fun f (i : Fin n) => rot2D (f i)) ∘
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)).symm =
      fun xy : (Fin n → ℝ) × (Fin n → ℝ) => (rotU θ xy.1 xy.2, rotV θ xy.1 xy.2) := by
    funext ⟨x, y⟩
    rfl
  rw [← hcomp]
  exact mpC.comp (mpB.comp mpA)

end RotationInvariance

/-! ### Derivatives, continuity, and periodicity along circular rotations -/

section CircleCalculus

variable {n m : ℕ}

private theorem hasDerivAt_rotU (x y : Fin n → ℝ) (i : Fin n) (θ : ℝ) :
    HasDerivAt (fun t => rotU t x y i) (rotV θ x y i) θ := by
  have hcos : HasDerivAt (fun t => x i * Real.cos t) (-x i * Real.sin θ) θ := by
    simpa [mul_neg, neg_mul] using (Real.hasDerivAt_cos θ).const_mul (x i)
  have hsin : HasDerivAt (fun t => y i * Real.sin t) (y i * Real.cos θ) θ :=
    (Real.hasDerivAt_sin θ).const_mul (y i)
  simpa only [rotU, rotV] using hcos.fun_add hsin

/-- Derivative of `θ ↦ MvPolynomial.eval (rotU θ x y) p` along a great circle. -/
theorem hasDerivAt_eval_rotU (x y : Fin n → ℝ) (p : MvPolynomial (Fin n) ℝ) (θ : ℝ) :
    HasDerivAt (fun t => MvPolynomial.eval (rotU t x y) p)
      (∑ i : Fin n,
        MvPolynomial.eval (rotU θ x y) (MvPolynomial.pderiv i p) * rotV θ x y i) θ := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa only [MvPolynomial.eval_C, MvPolynomial.pderiv_C, map_zero, zero_mul,
      Finset.sum_const_zero] using hasDerivAt_const θ a
  | add p q hp hq =>
    simpa only [map_add, MvPolynomial.eval_add, add_mul, Finset.sum_add_distrib] using
      hp.fun_add hq
  | mul_X p j hp =>
    have hprod (t : ℝ) : MvPolynomial.eval (rotU t x y) (p * MvPolynomial.X j) =
        MvPolynomial.eval (rotU t x y) p * rotU t x y j := by
      simp [map_mul]
    simp_rw [hprod]
    convert hp.fun_mul (hasDerivAt_rotU x y j θ) using 1
    simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul,
      MvPolynomial.eval_X, add_mul, Finset.sum_add_distrib]
    congr 1
    · simp_rw [mul_assoc, mul_comm (rotU θ x y j) (rotV θ x y _), ← mul_assoc, ← Finset.sum_mul]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [Pi.single_eq_of_ne hij.symm]
      · intro hj
        exact absurd (Finset.mem_univ j) hj

/-- `rotU` is `2π`-periodic in the rotation angle. -/
theorem rotU_add_two_pi (θ : ℝ) (x y : Fin n → ℝ) :
    rotU (θ + 2 * π) x y = rotU θ x y := by
  funext i
  simp [rotU, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- `rotV` is `2π`-periodic in the rotation angle. -/
theorem rotV_add_two_pi (θ : ℝ) (x y : Fin n → ℝ) :
    rotV (θ + 2 * π) x y = rotV θ x y := by
  funext i
  simp [rotV, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Smoothness specification for `θ ↦ ∑ j, z j * P j (rotU θ x y)`: its exact derivative along the
circle and continuity of that derivative. -/
structure CircleLinCombSmooth (x y : Fin n → ℝ) (z : Fin m → ℝ)
    (P : Fin m → MvPolynomial (Fin n) ℝ) : Prop where
  /-- Exact circular derivative at every angle `θ`. -/
  hasDerivAt : ∀ θ, HasDerivAt
    (fun θ => ∑ j : Fin m, z j * MvPolynomial.eval (rotU θ x y) (P j))
    (∑ j : Fin m, z j * ∑ i : Fin n,
      MvPolynomial.eval (rotU θ x y) (MvPolynomial.pderiv i (P j)) * rotV θ x y i) θ
  /-- Continuity of the circular derivative. -/
  continuous_deriv : Continuous (fun θ => ∑ j : Fin m, z j * ∑ i : Fin n,
    MvPolynomial.eval (rotU θ x y) (MvPolynomial.pderiv i (P j)) * rotV θ x y i)

/-- Every linear combination of polynomials evaluated along `θ ↦ rotU θ x y` is `C¹` with the
explicit chain-rule derivative. -/
theorem circleLinCombSmooth (x y : Fin n → ℝ) (z : Fin m → ℝ)
    (P : Fin m → MvPolynomial (Fin n) ℝ) :
    CircleLinCombSmooth x y z P where
  hasDerivAt θ := HasDerivAt.fun_sum fun j _ => (hasDerivAt_eval_rotU x y (P j) θ).const_mul (z j)
  continuous_deriv := by
    refine continuous_finsetSum (Finset.univ : Finset (Fin m)) fun j _ =>
      continuous_const.mul (continuous_finsetSum (Finset.univ : Finset (Fin n)) fun i _ => ?_)
    have hv : Continuous fun θ => rotV θ x y i := by
      unfold rotV
      fun_prop
    exact ((MvPolynomial.continuous_eval (MvPolynomial.pderiv i (P j))).comp
      (continuous_rotU_comp continuous_id continuous_const continuous_const)).fun_mul hv

end CircleCalculus

/-! ### Complex trigonometric polynomial lift and zero counting -/

section TrigLift

variable {n m : ℕ}

private def rotTrigPoly (a b : ℝ) : Polynomial ℂ :=
  Polynomial.C (a : ℂ) * (Polynomial.X ^ 2 + 1) +
    Polynomial.C (b : ℂ) * (-Polynomial.C Complex.I * (Polynomial.X ^ 2 - 1))

private theorem rotTrigPoly_natDegree_le (a b : ℝ) : (rotTrigPoly a b).natDegree ≤ 2 := by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    compute_degree!
  · refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_neg, Polynomial.natDegree_C, zero_add]
    compute_degree!

private theorem rotTrigPoly_eval_exp (a b θ : ℝ) :
    (rotTrigPoly a b).eval (Complex.exp (θ * Complex.I)) =
      2 * Complex.exp (θ * Complex.I) * ((a * Real.cos θ + b * Real.sin θ : ℝ) : ℂ) := by
  have hne : Complex.exp (θ * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hcos : 2 * Complex.exp (θ * Complex.I) * (Real.cos θ : ℂ) =
      Complex.exp (θ * Complex.I) ^ 2 + 1 := by
    rw [Complex.ofReal_cos, Complex.cos, neg_mul, Complex.exp_neg]
    field_simp
  have hsin : 2 * Complex.exp (θ * Complex.I) * (Real.sin θ : ℂ) =
      -Complex.I * (Complex.exp (θ * Complex.I) ^ 2 - 1) := by
    rw [Complex.ofReal_sin, Complex.sin, neg_mul, Complex.exp_neg]
    field_simp
    ring
  simp only [rotTrigPoly, Complex.ofReal_add, Complex.ofReal_mul, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_neg, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
  rw [← hcos, ← hsin]
  ring

private theorem exists_poly_mul_eq_eval_rotU {k : ℕ} (x y : Fin n → ℝ)
    (p : MvPolynomial (Fin n) ℝ) (hpk : p.totalDegree ≤ k) :
    ∃ Q : Polynomial ℂ, Q.natDegree ≤ 2 * k ∧
      ∀ θ : ℝ, Q.eval (Complex.exp (θ * Complex.I)) =
        (2 * Complex.exp (θ * Complex.I)) ^ k * (MvPolynomial.eval (rotU θ x y) p : ℂ) := by
  classical
  let uPoly : Fin n → Polynomial ℂ := fun i => rotTrigPoly (x i) (y i)
  let Q : Polynomial ℂ :=
    ∑ e ∈ p.support, Polynomial.C (p.coeff e : ℂ) *
      ((2 * Polynomial.X) ^ (k - ∑ i : Fin n, e i) * ∏ i : Fin n, uPoly i ^ (e i))
  refine ⟨Q, ?_, fun θ => ?_⟩
  · -- Degree bound: each monomial term has degree at most `(k - |e|) + 2 |e| ≤ 2 k`.
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun e he => ?_
    have he_le : ∑ i : Fin n, e i ≤ k := by
      simpa [Finsupp.sum_fintype] using (MvPolynomial.le_totalDegree he).trans hpk
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    refine Polynomial.natDegree_mul_le.trans ?_
    have hdeg1 : ((2 * Polynomial.X : Polynomial ℂ) ^ (k - ∑ i : Fin n, e i)).natDegree ≤
        k - ∑ i : Fin n, e i := by
      have hx : (2 * Polynomial.X : Polynomial ℂ).natDegree ≤ 1 := by compute_degree!
      nlinarith [Polynomial.natDegree_pow_le (p := (2 * Polynomial.X : Polynomial ℂ))
        (n := k - ∑ i : Fin n, e i)]
    have hdeg2 : (∏ i : Fin n, uPoly i ^ (e i)).natDegree ≤ 2 * ∑ i : Fin n, e i := by
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      calc ∑ i : Fin n, (uPoly i ^ (e i)).natDegree
          ≤ ∑ i : Fin n, e i * (uPoly i).natDegree :=
            Finset.sum_le_sum fun i _ => Polynomial.natDegree_pow_le
        _ ≤ ∑ i : Fin n, e i * 2 :=
            Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (rotTrigPoly_natDegree_le _ _)
        _ = 2 * ∑ i : Fin n, e i := by
            rw [← Finset.sum_mul, mul_comm]
    omega
  · -- Evaluation identity at `z = exp (i θ)`.
    rw [MvPolynomial.eval_eq]
    push_cast
    dsimp only [Q]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [map_mul, map_pow, map_prod, map_ofNat, Polynomial.coe_evalRingHom,
      Polynomial.eval_C, Polynomial.eval_X]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have he_le : ∑ i : Fin n, e i ≤ k := by
      simpa [Finsupp.sum_fintype] using (MvPolynomial.le_totalDegree he).trans hpk
    have hprod_eq : (∏ i : Fin n, (uPoly i).eval (Complex.exp (θ * Complex.I)) ^ (e i)) =
        (2 * Complex.exp (θ * Complex.I)) ^ (∑ i : Fin n, e i) *
          ∏ i ∈ e.support, (rotU θ x y i : ℂ) ^ (e i) := by
      simp_rw [uPoly, rotTrigPoly_eval_exp, mul_pow, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum]
      congr 1
      symm
      exact Finset.prod_subset (Finset.subset_univ _) fun i _ hi => by
        simp [Finsupp.notMem_support_iff.mp hi]
    rw [hprod_eq]
    calc (p.coeff e : ℂ) * ((2 * Complex.exp (θ * Complex.I)) ^ (k - ∑ i : Fin n, e i) *
          ((2 * Complex.exp (θ * Complex.I)) ^ (∑ i : Fin n, e i) *
            ∏ i ∈ e.support, (rotU θ x y i : ℂ) ^ (e i)))
        = ((2 * Complex.exp (θ * Complex.I)) ^ (k - ∑ i : Fin n, e i) *
            (2 * Complex.exp (θ * Complex.I)) ^ (∑ i : Fin n, e i)) *
            ((p.coeff e : ℂ) * ∏ i ∈ e.support, (rotU θ x y i : ℂ) ^ (e i)) := by ring
      _ = (2 * Complex.exp (θ * Complex.I)) ^ k *
            ((p.coeff e : ℂ) * ∏ i ∈ e.support, (rotU θ x y i : ℂ) ^ (e i)) := by
          rw [← pow_add, Nat.sub_add_cancel he_le]

private theorem exists_poly_mul_eq_deriv_rotU {d : ℕ}
    (x y : Fin n → ℝ) (z : Fin m → ℝ) (P : Fin m → MvPolynomial (Fin n) ℝ)
    (hdeg : ∀ j, (P j).totalDegree ≤ d) :
    ∃ R : Polynomial ℂ, R.natDegree ≤ 2 * d ∧
      ∀ θ : ℝ, R.eval (Complex.exp (θ * Complex.I)) =
        (2 * Complex.exp (θ * Complex.I)) ^ d *
          ((∑ j : Fin m, z j * ∑ i : Fin n,
            MvPolynomial.eval (rotU θ x y) (MvPolynomial.pderiv i (P j)) *
              rotV θ x y i : ℝ) : ℂ) := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨0, by simp, fun θ => ?_⟩
    have hp0 (j : Fin m) (i : Fin n) : MvPolynomial.pderiv i (P j) = 0 := by
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 (hdeg j)),
        MvPolynomial.pderiv_C]
    simp [hp0]
  · have hQ (j : Fin m) (i : Fin n) :=
      exists_poly_mul_eq_eval_rotU x y (MvPolynomial.pderiv i (P j))
        ((Cslib.ForMathlib.MvPolynomial.totalDegree_pderiv_le (P j) i).trans
          (Nat.sub_le_sub_right (hdeg j) 1))
    choose Q hQdeg hQeval using hQ
    let vPoly : Fin n → Polynomial ℂ := fun i => rotTrigPoly (y i) (-x i)
    have hv_eval (i : Fin n) (θ : ℝ) :
        (vPoly i).eval (Complex.exp (θ * Complex.I)) =
          2 * Complex.exp (θ * Complex.I) * (rotV θ x y i : ℂ) := by
      rw [rotTrigPoly_eval_exp]
      congr 1
      simp only [rotV]
      push_cast
      ring
    let R : Polynomial ℂ := ∑ j : Fin m, Polynomial.C (z j : ℂ) *
      ∑ i : Fin n, Q j i * vPoly i
    refine ⟨R, ?_, fun θ => ?_⟩
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      refine Polynomial.natDegree_mul_le.trans ?_
      have h1 := hQdeg j i
      have h2 : (vPoly i).natDegree ≤ 2 := rotTrigPoly_natDegree_le (y i) (-x i)
      omega
    · dsimp only [R]
      rw [← Polynomial.coe_evalRingHom, map_sum]
      have hd_eq : d = (d - 1) + 1 := (Nat.sub_add_cancel hd).symm
      conv_rhs => rw [hd_eq, pow_succ]
      sum_ring [map_sum, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C,
        Complex.ofReal_sum, Complex.ofReal_mul, hQeval, hv_eval]

end TrigLift

/-! ### 1D total-variation bound via zero splitting -/

section CircleVariationBound

variable {n m : ℕ}

/-- A finite set `Z` captures every zero of `f` in the open interval `(a, b)`. -/
private structure ZerosCoverOn (f : ℝ → ℝ) (a b : ℝ) (Z : Finset ℝ) : Prop where
  subset_Ioo : ∀ t ∈ Z, t ∈ Set.Ioo a b
  mem_of_eq_zero : ∀ t ∈ Set.Ioo a b, f t = 0 → t ∈ Z

private theorem intervalIntegral_single_no_zero {h h' : ℝ → ℝ} {a b ε : ℝ}
    (hab : a ≤ b) (hε : 0 ≤ ε) (hderiv : ∀ θ, HasDerivAt h (h' θ) θ) (h'cont : Continuous h')
    (hnozero : ∀ θ ∈ Set.Ioo a b, h' θ ≠ 0) :
    ∫ θ in a..b, (if |h θ| ≤ ε then |h' θ| else 0) ≤ 2 * ε := by
  let F : ℝ → ℝ := fun θ => if |h θ| ≤ ε then |h' θ| else 0
  change ∫ θ in a..b, F θ ≤ 2 * ε
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [intervalIntegral.integral_same]
    positivity
  -- WLOG `h' > 0` at the midpoint (otherwise negate `h` and `h'`).
  set mid : ℝ := (a + b) / 2 with hmid_def
  have hmid : mid ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  wlog hmid_pos : 0 < h' mid generalizing h h'
  · have hneg_pos : 0 < (-h') mid :=
      neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hmid_pos) (hnozero mid hmid))
    simpa only [Pi.neg_apply, abs_neg] using this (fun θ => (hderiv θ).neg) h'cont.neg
      (fun θ hθ => neg_ne_zero.mpr (hnozero θ hθ)) hneg_pos
  have hcont : Continuous h := continuous_iff_continuousAt.mpr fun θ => (hderiv θ).continuousAt
  have hIoo : ∀ θ ∈ Set.Ioo a b, 0 ≤ h' θ := fun θ hθ => by
    by_contra hlt_zero
    push Not at hlt_zero
    obtain ⟨ξ, hξ, hξ0⟩ := intermediate_value_uIcc h'cont.continuousOn
      (Set.mem_uIcc.mpr (Or.inl ⟨hlt_zero.le, hmid_pos.le⟩))
    rcases Set.mem_uIcc.mp hξ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hnozero ξ ⟨hθ.1.trans_le h1, h2.trans_lt hmid.2⟩ hξ0
    · exact hnozero ξ ⟨hmid.1.trans_le h1, h2.trans_lt hθ.2⟩ hξ0
  have hpos : ∀ θ ∈ Set.Icc a b, 0 ≤ h' θ := fun θ hθ =>
    (isClosed_le continuous_const h'cont).closure_subset_iff.mpr hIoo
      ((closure_Ioo hlt.ne).symm.subset hθ)
  -- Restrict to `[a₀, b₀]`, the minimal closed interval enclosing `{θ ∈ [a, b] | |h θ| ≤ ε}`.
  let A : Set ℝ := {θ ∈ Set.Icc a b | |h θ| ≤ ε}
  by_cases hAne : A.Nonempty
  · have hAclosed : IsClosed A :=
      isClosed_Icc.inter (isClosed_le (continuous_abs.comp hcont) continuous_const)
    have hAbdd_below : BddBelow A := ⟨a, fun _ hθ => (Set.mem_Icc.mp hθ.1).1⟩
    have hAbdd_above : BddAbove A := ⟨b, fun _ hθ => (Set.mem_Icc.mp hθ.1).2⟩
    let a₀ := sInf A
    let b₀ := sSup A
    have ha₀A : a₀ ∈ A := hAclosed.csInf_mem hAne hAbdd_below
    have hb₀A : b₀ ∈ A := hAclosed.csSup_mem hAne hAbdd_above
    obtain ⟨⟨ha₀_ge, _⟩, ha₀_le_ε⟩ := ha₀A
    obtain ⟨⟨_, hb₀_le⟩, hb₀_le_ε⟩ := hb₀A
    have ha₀_le : a₀ ≤ b₀ := le_csSup hAbdd_above ⟨⟨ha₀_ge, by
      exact (Set.mem_Icc.mp (hAclosed.csInf_mem hAne hAbdd_below).1).2⟩, ha₀_le_ε⟩
    have hsub_ab : Set.Icc a₀ b₀ ⊆ Set.Icc a b := Set.Icc_subset_Icc ha₀_ge hb₀_le
    have hF_le : ∀ θ ∈ Set.Icc a b, F θ ≤ (Set.Icc a₀ b₀).indicator (fun t => |h' t|) θ := by
      intro θ hθ
      by_cases hA : |h θ| ≤ ε
      · have hsub : θ ∈ Set.Icc a₀ b₀ := ⟨csInf_le hAbdd_below ⟨hθ, hA⟩,
          le_csSup hAbdd_above ⟨hθ, hA⟩⟩
        simp [F, hA, hsub]
      · simp only [F, hA, ↓reduceIte]
        exact Set.indicator_nonneg (fun _ _ => abs_nonneg _) _
    have hF_meas : Measurable F :=
      Measurable.ite (isClosed_le (continuous_abs.comp hcont) continuous_const).measurableSet
        h'cont.abs.measurable measurable_const
    have hF_int : IntegrableOn F (Set.Icc a b) volume :=
      (h'cont.abs.continuousOn.integrableOn_Icc).mono' hF_meas.aestronglyMeasurable
        (ae_of_all _ fun θ => by
          by_cases hA : |h θ| ≤ ε <;> simp [F, hA, Real.norm_of_nonneg (abs_nonneg _)])
    have hle1 : ∫ θ in a..b, F θ ≤ ∫ θ in a₀..b₀, |h' θ| := by
      rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
      calc ∫ θ in Set.Icc a b, F θ
          ≤ ∫ θ in Set.Icc a b, (Set.Icc a₀ b₀).indicator (fun t => |h' t|) θ :=
            setIntegral_mono_on hF_int
              ((h'cont.abs.continuousOn.integrableOn_Icc).indicator measurableSet_Icc)
              measurableSet_Icc hF_le
        _ = ∫ θ in Set.Icc a₀ b₀, |h' θ| := by
            rw [setIntegral_indicator measurableSet_Icc, Set.inter_eq_self_of_subset_right hsub_ab]
        _ = ∫ θ in a₀..b₀, |h' θ| := by
            rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha₀_le]
    -- Apply FTC on `[a₀, b₀]` where `h' ≥ 0` so `|h'| = h'`.
    have hcongr : Set.EqOn (fun θ => |h' θ|) h' (Set.uIcc a₀ b₀) := fun θ hθ =>
      abs_of_nonneg (hpos θ (hsub_ab (Set.uIcc_of_le ha₀_le ▸ hθ)))
    calc ∫ θ in a..b, F θ ≤ ∫ θ in a₀..b₀, |h' θ| := hle1
      _ = ∫ θ in a₀..b₀, h' θ := intervalIntegral.integral_congr hcongr
      _ = h b₀ - h a₀ :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hderiv θ)
            (h'cont.intervalIntegrable a₀ b₀)
      _ ≤ |h b₀| + |h a₀| := by linarith [le_abs_self (h b₀), neg_le_abs (h a₀)]
      _ ≤ ε + ε := add_le_add hb₀_le_ε ha₀_le_ε
      _ = 2 * ε := by ring
  · have hzero : ∀ θ ∈ Set.uIcc a b, F θ = 0 := fun θ hθ => by
      have hnot : ¬(|h θ| ≤ ε) := fun hA => hAne ⟨θ, Set.uIcc_of_le hab ▸ hθ, hA⟩
      simp [F, hnot]
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
    positivity

private theorem intervalIntegral_split_zeros {h h' : ℝ → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (hderiv : ∀ θ, HasDerivAt h (h' θ) θ) (h'cont : Continuous h') :
    ∀ (k : ℕ) (Z : Finset ℝ) (a b : ℝ), Z.card = k → a ≤ b → ZerosCoverOn h' a b Z →
      ∫ θ in a..b, (if |h θ| ≤ ε then |h' θ| else 0) ≤ ((k : ℝ) + 1) * (2 * ε) := by
  intro k
  induction k with
  | zero =>
    intro Z a b hk hab hZ
    have hZempty : Z = ∅ := Finset.card_eq_zero.mp hk
    subst hZempty
    have hnozero : ∀ t ∈ Set.Ioo a b, h' t ≠ 0 := fun t ht h0 => by
      simpa using hZ.mem_of_eq_zero t ht h0
    simpa using intervalIntegral_single_no_zero hab hε hderiv h'cont hnozero
  | succ k ih =>
    intro Z a b hk hab hZ
    have hZne : Z.Nonempty := Finset.card_pos.mp (by omega)
    let c := Z.min' hZne
    have hcZ : c ∈ Z := Z.min'_mem hZne
    have hcIoo : c ∈ Set.Ioo a b := hZ.subset_Ioo c hcZ
    let Z' := Z.erase c
    have hZ'card : Z'.card = k := by
      change (Z.erase c).card = k
      have := Finset.card_erase_add_one hcZ
      omega
    have hZ'cover : ZerosCoverOn h' c b Z' :=
      { subset_Ioo := fun t ht => by
          have htZ : t ∈ Z := Finset.mem_of_mem_erase ht
          have hne : t ≠ c := Finset.ne_of_mem_erase ht
          have hle : c ≤ t := Z.min'_le t htZ
          exact ⟨lt_of_le_of_ne hle hne.symm, (hZ.subset_Ioo t htZ).2⟩
        mem_of_eq_zero := fun t ht h0 =>
          Finset.mem_erase.mpr ⟨ht.1.ne', hZ.mem_of_eq_zero t ⟨hcIoo.1.trans ht.1, ht.2⟩ h0⟩ }
    have hleft_nozero : ∀ t ∈ Set.Ioo a c, h' t ≠ 0 := by
      intro t ht h0
      have htIoo : t ∈ Set.Ioo a b := ⟨ht.1, ht.2.trans hcIoo.2⟩
      have hc_le : c ≤ t := Z.min'_le t (hZ.mem_of_eq_zero t htIoo h0)
      linarith [ht.2]
    let F : ℝ → ℝ := fun θ => if |h θ| ≤ ε then |h' θ| else 0
    have hcont : Continuous h := continuous_iff_continuousAt.mpr fun θ => (hderiv θ).continuousAt
    have hF_meas : Measurable F := by
      have hs : MeasurableSet {θ : ℝ | |h θ| ≤ ε} :=
        (isClosed_le (continuous_abs.comp hcont) continuous_const).measurableSet
      exact Measurable.ite hs h'cont.abs.measurable measurable_const
    have hF_ii (u v : ℝ) : IntervalIntegrable F volume u v :=
      (h'cont.abs.intervalIntegrable u v).mono_fun hF_meas.aestronglyMeasurable
        (ae_of_all _ fun θ => by
          by_cases hA : |h θ| ≤ ε <;> simp [F, hA, Real.norm_of_nonneg (abs_nonneg _)])
    have hadd : ∫ θ in a..b, F θ = (∫ θ in a..c, F θ) + ∫ θ in c..b, F θ :=
      (intervalIntegral.integral_add_adjacent_intervals (hF_ii a c) (hF_ii c b)).symm
    have hleft := intervalIntegral_single_no_zero hcIoo.1.le hε hderiv h'cont hleft_nozero
    have hright := ih Z' c b hZ'card hcIoo.2.le hZ'cover
    change ∫ θ in a..b, F θ ≤ (((k + 1 : ℕ) : ℝ) + 1) * (2 * ε)
    rw [hadd]
    cast_linarith

/-- **1D circle variation bound** (`intervalIntegral` form): on `[0, 2π]`, the total variation of
`θ ↦ ∑ j, z j * P j (x cos θ + y sin θ)` restricted to `|h θ| ≤ ε` is at most `4 d ε`. -/
private theorem intervalIntegral_abs_deriv_rotU_le {d : ℕ}
    (x y : Fin n → ℝ) (z : Fin m → ℝ) (P : Fin m → MvPolynomial (Fin n) ℝ)
    (hdeg : ∀ j, (P j).totalDegree ≤ d) {ε : ℝ} (hε : 0 ≤ ε) :
    ∫ θ in (0 : ℝ)..(2 * π),
      (if |∑ j : Fin m, z j * MvPolynomial.eval (rotU θ x y) (P j)| ≤ ε then
        |∑ j : Fin m, z j * ∑ i : Fin n,
          MvPolynomial.eval (rotU θ x y) (MvPolynomial.pderiv i (P j)) * rotV θ x y i|
       else 0) ≤ 4 * (d : ℝ) * ε := by
  let h : ℝ → ℝ := fun θ => ∑ j : Fin m, z j * MvPolynomial.eval (rotU θ x y) (P j)
  let h' : ℝ → ℝ := fun θ => ∑ j : Fin m, z j * ∑ i : Fin n,
    MvPolynomial.eval (rotU θ x y) (MvPolynomial.pderiv i (P j)) * rotV θ x y i
  let F : ℝ → ℝ := fun θ => if |h θ| ≤ ε then |h' θ| else 0
  change ∫ θ in (0 : ℝ)..(2 * π), F θ ≤ 4 * (d : ℝ) * ε
  have hsmooth := circleLinCombSmooth x y z P
  have hderiv : ∀ θ, HasDerivAt h (h' θ) θ := hsmooth.hasDerivAt
  have h'cont : Continuous h' := hsmooth.continuous_deriv
  have hcont : Continuous h := continuous_iff_continuousAt.mpr fun θ => (hderiv θ).continuousAt
  have hper : Function.Periodic h (2 * π) := fun θ => by simp [h, rotU_add_two_pi]
  have Fper : Function.Periodic F (2 * π) := fun θ => by
    simp [F, hper θ, h', rotU_add_two_pi, rotV_add_two_pi]
  -- Lift `h'` to a complex polynomial `R` of degree at most `2 d`.
  obtain ⟨R, hRdeg, hReval⟩ := exists_poly_mul_eq_deriv_rotU x y z P hdeg
  by_cases hR0 : R = 0
  · have hh'0 (θ : ℝ) : h' θ = 0 := by
      have hev : R.eval (Complex.exp (θ * Complex.I)) =
          (2 * Complex.exp (θ * Complex.I)) ^ d * ((h' θ : ℝ) : ℂ) := hReval θ
      rw [hR0, Polynomial.eval_zero] at hev
      exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hev.symm).resolve_left
        (pow_ne_zero d (mul_ne_zero two_ne_zero (Complex.exp_ne_zero _))))
    have hF0 (θ : ℝ) : F θ = 0 := by simp [F, hh'0 θ]
    simp_rw [hF0, intervalIntegral.integral_zero]
    positivity
  · -- By Rolle's theorem, shift the period to start at a critical point `θ₀` of `h`.
    obtain ⟨θ₀, _, hθ₀⟩ := exists_hasDerivAt_eq_zero Real.two_pi_pos hcont.continuousOn
      (by simpa using (hper 0).symm) (fun θ _ => hderiv θ)
    have hshift : ∫ θ in (0 : ℝ)..(2 * π), F θ = ∫ θ in θ₀..(θ₀ + 2 * π), F θ := by
      simpa using Fper.intervalIntegral_add_eq 0 θ₀
    rw [hshift]
    -- Count the remaining zeros of `h'` in `(θ₀, θ₀ + 2π)` via roots of `R`.
    let S₀ : Set ℝ := {θ ∈ Set.Ico θ₀ (θ₀ + 2 * π) | h' θ = 0}
    have hinj : Set.InjOn (fun θ : ℝ => Complex.exp (θ * Complex.I)) (Set.Ico θ₀ (θ₀ + 2 * π)) :=
      fun θ₁ h₁ θ₂ h₂ heq =>
        Circle.exp_injOn_Ico (by linarith) h₁ h₂
          (Subtype.ext (by simpa [Circle.coe_exp] using heq))
    have hS0_img : (fun θ : ℝ => Complex.exp (θ * Complex.I)) '' S₀ ⊆
        (R.roots.toFinset : Set ℂ) := by
      rintro w ⟨θ, ⟨_, h0⟩, rfl⟩
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hR0, Polynomial.IsRoot]
      have hev : R.eval (Complex.exp (θ * Complex.I)) =
          (2 * Complex.exp (θ * Complex.I)) ^ d * ((h' θ : ℝ) : ℂ) := hReval θ
      rw [hev, h0, Complex.ofReal_zero, mul_zero]
    have hS0_fin : S₀.Finite :=
      ((R.roots.toFinset.finite_toSet).subset hS0_img).of_finite_image (hinj.mono fun _ h => h.1)
    let Z₀ : Finset ℝ := hS0_fin.toFinset
    have hZ0_card : Z₀.card ≤ 2 * d :=
      (Polynomial.card_le_natDegree_of_injOn_eval_eq_zero hR0
        (hinj.mono fun _ hθ => (hS0_fin.mem_toFinset.mp hθ).1) fun θ hθ =>
          (Polynomial.mem_roots hR0).mp (Multiset.mem_toFinset.mp
            (hS0_img ⟨θ, hS0_fin.mem_toFinset.mp hθ, rfl⟩))).trans hRdeg
    let Z : Finset ℝ := Z₀.erase θ₀
    have hZ_card : Z.card + 1 ≤ 2 * d := by
      rw [Finset.card_erase_add_one (hS0_fin.mem_toFinset.mpr
        ⟨⟨le_rfl, by linarith [Real.two_pi_pos]⟩, hθ₀⟩)]
      exact hZ0_card
    have hZ_cover : ZerosCoverOn h' θ₀ (θ₀ + 2 * π) Z :=
      { subset_Ioo := fun t ht => by
          have htIco := (hS0_fin.mem_toFinset.mp (Finset.mem_of_mem_erase ht)).1
          exact ⟨lt_of_le_of_ne htIco.1 (Finset.ne_of_mem_erase ht).symm, htIco.2⟩
        mem_of_eq_zero := fun t ht h0 => Finset.mem_erase.mpr
          ⟨ht.1.ne', hS0_fin.mem_toFinset.mpr ⟨⟨ht.1.le, ht.2⟩, h0⟩⟩ }
    have hbound := intervalIntegral_split_zeros hε hderiv h'cont Z.card Z θ₀ (θ₀ + 2 * π) rfl
      (by linarith [Real.two_pi_pos]) hZ_cover
    have hcard_le_real : ((Z.card : ℝ) + 1) ≤ 2 * (d : ℝ) := by exact_mod_cast hZ_card
    calc ∫ θ in θ₀..(θ₀ + 2 * π), F θ
        ≤ ((Z.card : ℝ) + 1) * (2 * ε) := hbound
      _ ≤ (2 * (d : ℝ)) * (2 * ε) := mul_le_mul_of_nonneg_right hcard_le_real (by positivity)
      _ = 4 * (d : ℝ) * ε := by ring

/-- **1D circle variation bound** (`lintegral` form over `Set.Icc 0 (2 * π)`). -/
theorem lintegral_abs_deriv_rotU_le {d : ℕ}
    (x y : Fin n → ℝ) (z : Fin m → ℝ) (P : Fin m → MvPolynomial (Fin n) ℝ)
    (hdeg : ∀ j, (P j).totalDegree ≤ d) (ε : ℝ) :
    ∫⁻ θ in Set.Icc 0 (2 * π), ENNReal.ofReal
      (if |∑ j : Fin m, z j * MvPolynomial.eval (rotU θ x y) (P j)| ≤ ε then
        |∑ j : Fin m, z j * ∑ i : Fin n,
          MvPolynomial.eval (rotU θ x y) (MvPolynomial.pderiv i (P j)) * rotV θ x y i|
       else 0) ≤ ENNReal.ofReal (4 * (d : ℝ) * ε) := by
  by_cases hε : 0 ≤ ε
  · have hsmooth := circleLinCombSmooth x y z P
    let F : ℝ → ℝ := fun θ =>
      if |∑ j : Fin m, z j * MvPolynomial.eval (rotU θ x y) (P j)| ≤ ε then
        |∑ j : Fin m, z j * ∑ i : Fin n,
          MvPolynomial.eval (rotU θ x y) (MvPolynomial.pderiv i (P j)) * rotV θ x y i|
      else 0
    have hcont : Continuous
        (fun θ => ∑ j : Fin m, z j * MvPolynomial.eval (rotU θ x y) (P j)) :=
      continuous_iff_continuousAt.mpr fun θ => (hsmooth.hasDerivAt θ).continuousAt
    have hF_meas : Measurable F :=
      Measurable.ite (isClosed_le hcont.abs continuous_const).measurableSet
        hsmooth.continuous_deriv.abs.measurable measurable_const
    have hF_int : IntegrableOn F (Set.Icc 0 (2 * π)) volume :=
      (hsmooth.continuous_deriv.abs.continuousOn.integrableOn_Icc).mono'
        hF_meas.aestronglyMeasurable
        (ae_of_all _ fun θ => by
          dsimp only [F]
          split_ifs
          · rw [Real.norm_of_nonneg (abs_nonneg _)]
          · simp)
    change ∫⁻ θ in Set.Icc 0 (2 * π), ENNReal.ofReal (F θ) ≤ ENNReal.ofReal (4 * (d : ℝ) * ε)
    rw [← ofReal_integral_eq_lintegral_ofReal hF_int (ae_of_all _ fun θ => by
      dsimp only [F]
      split_ifs <;> positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
    exact intervalIntegral_abs_deriv_rotU_le x y z P hdeg hε
  · simp [not_le.mpr (lt_of_lt_of_le (not_le.mp hε) (abs_nonneg _))]

end CircleVariationBound

end

end ProbabilityTheory.CarberyWright
