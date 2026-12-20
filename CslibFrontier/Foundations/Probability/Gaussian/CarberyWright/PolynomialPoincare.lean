/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Probability.Gaussian.CarberyWright.GaussianDecoupling
public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.PDeriv
import CslibFrontier.Foundations.MeasureTheory.Integral.CauchySchwarz
import CslibFrontier.Foundations.MeasureTheory.Integral.PiUpdate
import CslibFrontier.Foundations.Probability.Gaussian.Hermite
import CslibFrontier.Foundations.Probability.Gaussian.PolynomialDense
import CslibFrontier.Foundations.Probability.Gaussian.Stein
import CslibFrontier.Foundations.RingTheory.Polynomial.Hermite
import CslibFrontier.Tactic.SumRing

/-!
# Gaussian Poincaré inequality for multivariate polynomials

This module proves the univariate and multivariate Gaussian Poincaré inequalities for real
polynomials, together with basic Gaussian `L²` integrability and bias-variance identities used in
the Carbery–Wright anticoncentration proof ([CarberyWright2001]; [O'Donnell, §11.6][ODonnell2014]):

1. **Univariate polynomial Gaussian Poincaré inequality (`poincare_gaussian_univ`):** expanding
   `p : ℝ[X]` in the orthonormal Hermite basis (`normalizedHermite`) yields
   `Var[p(G)] = ∑_{k ≥ 1} c_k² ≤ ∑_{k ≥ 1} k c_k² = E[p'(G)²]` for `G ~ N(0, 1)`.
2. **Multivariate polynomial Gaussian Poincaré inequality (`poincare_gaussian_mv`):** tensorizing
   over coordinates via the explicit conditional expectation polynomial `condExpZeroPoly` (which
   integrates out coordinate `0` under `N(0, 1)`) and Cauchy–Schwarz yields
   `Var[p(G)] ≤ ∑ i, E[(∂ᵢ p)(G)²]` for `G ~ N(0, Iₙ)`.
3. **Bias–variance decomposition (`integral_sq_sub_mean_add_sq`):** for any multivariate polynomial
   `p` over a finite index type `ι` and shift `t : ℝ`,
   `E[(p(G) - t)²] = Var[p(G)] + (E[p(G)] - t)²`.

## Main results

* `Cslib.ForMathlib.ProbabilityTheory.CarberyWright.poincare_gaussian_mv`: multivariate Gaussian
  Poincaré inequality for real polynomials `Var[p(G)] ≤ ∑ i, E[(∂ᵢ p)(G)²]`.
* `Cslib.ForMathlib.ProbabilityTheory.CarberyWright.integral_sq_sub_mean_add_sq`: Gaussian
  bias–variance identity `E[(p(G) - t)²] = Var[p(G)] + (E[p(G)] - t)²`.

## Implementation notes

* The univariate proof works directly with real-cast Hermite polynomials `hermiteR` and converts
  to `normalizedHermite` for orthonormality, avoiding a full Hilbert-basis detour.
* In the multivariate induction step, `condExpZeroPoly` realizes the conditional expectation
  `s ↦ E_t[p(t, s)]` as an explicit polynomial in `Fin n`, so `∂ᵢ (condExpZeroPoly p)` commutes
  with integration over coordinate `0`.

## References

* [A. Carbery and J. Wright, *Distributional and $L^q$ Norm Inequalities for Polynomials over
  Convex Bodies in $\mathbb{R}^n$*, *Math. Res. Lett.* 8(3):233–248, 2001][CarberyWright2001]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014], Sections 11.2 and 11.6.
-/

public section

open MeasureTheory ProbabilityTheory Real Polynomial
open scoped BigOperators ENNReal NNReal Nat

namespace Cslib.ForMathlib.ProbabilityTheory.CarberyWright

noncomputable section

/-! ### Univariate Hermite expansion and Gaussian Poincaré inequality -/

section UnivariateHermitePoincare

private abbrev hermiteR (k : ℕ) : ℝ[X] :=
  (Polynomial.hermite k).map (algebraMap ℤ ℝ)

private theorem exists_eq_sum_hermiteR :
    ∀ (d : ℕ) (p : ℝ[X]), p.natDegree ≤ d →
      ∃ a : ℕ → ℝ, p = ∑ k ∈ Finset.range (d + 1), C (a k) * hermiteR k
  | 0, p, hp => by
    refine ⟨fun _ => p.coeff 0, ?_⟩
    rw [Finset.range_one, Finset.sum_singleton, hermiteR, Polynomial.hermite_zero, Polynomial.C_1,
      Polynomial.map_one, mul_one]
    exact Polynomial.eq_C_of_natDegree_le_zero hp
  | d + 1, p, hp => by
    set c : ℝ := p.coeff (d + 1)
    set q : ℝ[X] := p - C c * hermiteR (d + 1)
    have hmonic : (hermiteR (d + 1)).Monic :=
      (Polynomial.hermite_monic (d + 1)).map (algebraMap ℤ ℝ)
    have hdeg : (hermiteR (d + 1)).natDegree = d + 1 := by
      rw [hermiteR, (Polynomial.hermite_monic (d + 1)).natDegree_map, Polynomial.natDegree_hermite]
    have hq_deg : q.natDegree ≤ d := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hgt
      · have hlead : (hermiteR (d + 1)).coeff (d + 1) = 1 := by
          nth_rw 2 [← hdeg]
          exact hmonic.leadingCoeff
        rw [hlead, mul_one, sub_self]
      · have hp0 : p.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt hgt)
        have hh0 : (hermiteR (d + 1)).coeff k = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.symm ▸ hgt)
        rw [hp0, hh0, mul_zero, sub_zero]
    obtain ⟨a, ha⟩ := exists_eq_sum_hermiteR d q hq_deg
    refine ⟨fun k => if k = d + 1 then c else a k, ?_⟩
    rw [Finset.sum_range_succ]
    simp only [↓reduceIte]
    have hsum : ∑ k ∈ Finset.range (d + 1),
        C (if k = d + 1 then c else a k) * hermiteR k = q := by
      rw [ha]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hne : k ≠ d + 1 := (Finset.mem_range.1 hk).ne
      simp only [hne, ↓reduceIte]
    rw [hsum]
    ring

private theorem hermiteR_eval_eq_normalizedHermite (k : ℕ) (x : ℝ) :
    (hermiteR k).eval x = √(k ! : ℝ) * normalizedHermite k x := by
  have hpos : (0 : ℝ) < √(k ! : ℝ) := sqrt_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos k))
  rw [normalizedHermite_def, mul_div_cancel₀ _ hpos.ne', hermiteR, eval_map_algebraMap]

private theorem derivative_sum_hermiteR (d : ℕ) (a : ℕ → ℝ) :
    Polynomial.derivative (∑ k ∈ Finset.range (d + 1), C (a k) * hermiteR k) =
      ∑ k ∈ Finset.range d, C (a (k + 1) * ((k : ℝ) + 1)) * hermiteR k := by
  rw [Finset.sum_range_succ', derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
    hermiteR, Polynomial.hermite_zero, Polynomial.C_1, Polynomial.map_one, derivative_one,
    mul_zero, add_zero, derivative_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [derivative_mul, derivative_C, zero_mul, zero_add, hermiteR, Polynomial.derivative_map,
    Cslib.ForMathlib.Polynomial.derivative_hermite_succ]
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_natCast,
    Polynomial.map_one, map_add, map_natCast, map_one, C_mul]
  ring

private theorem integral_sum_mul_normalizedHermite_sq (s : Finset ℕ) (b : ℕ → ℝ)
    {f : ℕ → ℕ} (hf : Function.Injective f) :
    ∫ x, (∑ k ∈ s, b k * normalizedHermite (f k) x) ^ 2 ∂gaussianReal 0 1 =
      ∑ k ∈ s, b k ^ 2 := by
  have hpt (x : ℝ) : (∑ k ∈ s, b k * normalizedHermite (f k) x) ^ 2 =
      ∑ j ∈ s, ∑ k ∈ s, (b j * b k) * (normalizedHermite (f j) x * normalizedHermite (f k) x) := by
    sum_ring
  simp_rw [hpt]
  have hint_jk (j k : ℕ) : Integrable
      (fun x => (b j * b k) * (normalizedHermite (f j) x * normalizedHermite (f k) x))
      (gaussianReal 0 1) := by
    simpa only [Pi.mul_apply] using
      ((memLp_normalizedHermite (f j)).integrable_mul (memLp_normalizedHermite (f k))).const_mul _
  have hint_inner (j : ℕ) : Integrable (fun x => ∑ k ∈ s,
      (b j * b k) * (normalizedHermite (f j) x * normalizedHermite (f k) x))
      (gaussianReal 0 1) :=
    integrable_finsetSum s fun k _ => hint_jk j k
  rw [integral_finsetSum s fun j _ => hint_inner j]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [integral_finsetSum s fun k _ => hint_jk j k]
  have hterm (k : ℕ) :
      ∫ x, (b j * b k) * (normalizedHermite (f j) x * normalizedHermite (f k) x) ∂gaussianReal 0 1 =
        if j = k then b j ^ 2 else 0 := by
    rw [integral_const_mul, integral_normalizedHermite_mul_normalizedHermite]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte, mul_one, sq]
    · have hfj : f j ≠ f k := fun h => hjk (hf h)
      simp only [hfj, hjk, ↓reduceIte, mul_zero]
  simp_rw [hterm, Finset.sum_ite_eq, hj, ite_true]

/-- **Univariate Gaussian Poincaré inequality**: for any real polynomial `p`,
`Var[p(G)] ≤ E[p'(G)²]` for `G ~ N(0, 1)`. -/
private theorem poincare_gaussian_univ (p : ℝ[X]) :
    ∫ x, (p.eval x - ∫ y, p.eval y ∂gaussianReal 0 1) ^ 2 ∂gaussianReal 0 1 ≤
      ∫ x, (p.derivative.eval x) ^ 2 ∂gaussianReal 0 1 := by
  -- Expand `p` in the orthonormal Hermite basis with coefficients `c k = a k * √(k!)`.
  obtain ⟨a, ha⟩ := exists_eq_sum_hermiteR p.natDegree p le_rfl
  set d : ℕ := p.natDegree
  set c : ℕ → ℝ := fun k => a k * √(k ! : ℝ)
  have hp_eval (x : ℝ) : p.eval x =
      c 0 + ∑ k ∈ Finset.range d, c (k + 1) * normalizedHermite (k + 1) x := by
    have ha' := congrArg (eval x) ha
    rw [eval_finsetSum, Finset.sum_range_succ'] at ha'
    simp only [eval_mul, eval_C, hermiteR_eval_eq_normalizedHermite, normalizedHermite_zero,
      mul_one, ← mul_assoc] at ha'
    rw [ha', add_comm]
  have hmean : ∫ y, p.eval y ∂gaussianReal 0 1 = c 0 := by
    simp_rw [hp_eval]
    have hint_tail : Integrable
        (fun y => ∑ k ∈ Finset.range d, c (k + 1) * normalizedHermite (k + 1) y)
        (gaussianReal 0 1) :=
      integrable_finsetSum _ fun k _ =>
        ((memLp_normalizedHermite (k + 1)).integrable one_le_two).const_mul _
    rw [integral_add (integrable_const _) hint_tail, integral_const, probReal_univ, one_smul]
    have hzero (k : ℕ) : ∫ y, c (k + 1) * normalizedHermite (k + 1) y ∂gaussianReal 0 1 = 0 := by
      have := integral_normalizedHermite_mul_normalizedHermite (k + 1) 0
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
        normalizedHermite_zero, mul_one] at this
      rw [integral_const_mul, this, mul_zero]
    rw [integral_finsetSum _ fun k _ =>
      ((memLp_normalizedHermite (k + 1)).integrable one_le_two).const_mul _]
    simp_rw [hzero, Finset.sum_const_zero, add_zero]
  have hsub (x : ℝ) : p.eval x - ∫ y, p.eval y ∂gaussianReal 0 1 =
      ∑ k ∈ Finset.range d, c (k + 1) * normalizedHermite (k + 1) x := by
    rw [hmean, hp_eval, add_sub_cancel_left]
  -- Differentiate termwise and compare Parseval sums `∑ c_{k+1}² ≤ ∑ (k + 1) c_{k+1}²`.
  have hderiv_eval (x : ℝ) : p.derivative.eval x =
      ∑ k ∈ Finset.range d, (√((k : ℝ) + 1) * c (k + 1)) * normalizedHermite k x := by
    rw [ha, derivative_sum_hermiteR, eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eval_mul, eval_C, hermiteR_eval_eq_normalizedHermite]
    have hfac : √(((k + 1)! : ℕ) : ℝ) = √((k : ℝ) + 1) * √(k ! : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, sqrt_mul (by positivity)]
    dsimp only [c]
    rw [hfac]
    have hsq : √((k : ℝ) + 1) * √((k : ℝ) + 1) = (k : ℝ) + 1 := mul_self_sqrt (by positivity)
    calc a (k + 1) * ((k : ℝ) + 1) * (√(k ! : ℝ) * normalizedHermite k x)
        = a (k + 1) * (√((k : ℝ) + 1) * √((k : ℝ) + 1)) *
            (√(k ! : ℝ) * normalizedHermite k x) := by rw [hsq]
      _ = √((k : ℝ) + 1) * (a (k + 1) * (√((k : ℝ) + 1) * √(k ! : ℝ))) *
            normalizedHermite k x := by ring
  simp_rw [hsub, hderiv_eval]
  rw [integral_sum_mul_normalizedHermite_sq (Finset.range d)
    (fun k => c (k + 1)) Nat.succ_injective]
  have hRHS := integral_sum_mul_normalizedHermite_sq (Finset.range d)
    (fun k => √((k : ℝ) + 1) * c (k + 1)) Function.injective_id
  simp only [id_eq] at hRHS
  rw [hRHS]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [mul_pow (√((k : ℝ) + 1)), sq_sqrt (by positivity)]
  nlinarith [sq_nonneg (c (k + 1)), Nat.cast_nonneg (α := ℝ) k]

end UnivariateHermitePoincare

/-! ### Multivariate Gaussian Poincaré inequality via tensorization -/

section MultivariatePoincare

private theorem finSuccEquiv_pderiv_zero {n : ℕ} (p : MvPolynomial (Fin (n + 1)) ℝ) :
    MvPolynomial.finSuccEquiv ℝ n (MvPolynomial.pderiv 0 p) =
      Polynomial.derivative (MvPolynomial.finSuccEquiv ℝ n p) := by
  ext k m
  rw [MvPolynomial.finSuccEquiv_coeff_coeff, MvPolynomial.coeff_pderiv,
    Polynomial.coeff_derivative]
  have hcons : m.cons k + Finsupp.single (0 : Fin (n + 1)) 1 = m.cons (k + 1) := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j
      simp [Finsupp.single_eq_of_ne (Fin.succ_ne_zero j)]
  have hC : ((k : MvPolynomial (Fin n) ℝ) + 1) = MvPolynomial.C ((k : ℝ) + 1) := by simp
  rw [hcons, Finsupp.cons_zero, mul_comm ((MvPolynomial.finSuccEquiv ℝ n p).coeff (k + 1)),
    hC, MvPolynomial.coeff_C_mul, MvPolynomial.finSuccEquiv_coeff_coeff]
  ring

private theorem finSuccEquiv_coeff_pderiv_succ {n : ℕ} (p : MvPolynomial (Fin (n + 1)) ℝ)
    (i : Fin n) (k : ℕ) :
    (MvPolynomial.finSuccEquiv ℝ n (MvPolynomial.pderiv i.succ p)).coeff k =
      MvPolynomial.pderiv i ((MvPolynomial.finSuccEquiv ℝ n p).coeff k) := by
  ext m
  rw [MvPolynomial.finSuccEquiv_coeff_coeff, MvPolynomial.coeff_pderiv,
    MvPolynomial.coeff_pderiv, MvPolynomial.finSuccEquiv_coeff_coeff]
  have hcons : m.cons k + Finsupp.single i.succ 1 = (m + Finsupp.single i 1).cons k := by
    ext j
    refine Fin.cases ?_ ?_ j
    · simp [Finsupp.single_eq_of_ne (Fin.succ_ne_zero i).symm]
    · intro r
      simp [Finsupp.single_apply, Fin.succ_inj]
  rw [hcons, Finsupp.cons_succ]

private theorem integral_update_zero_pi_gaussianReal {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : Integrable f (gaussMeasure (n + 1))) :
    ∫ x, (∫ t, f (Fin.cons t (Fin.tail x)) ∂gaussianReal 0 1) ∂gaussMeasure (n + 1) =
      ∫ x, f x ∂gaussMeasure (n + 1) := by
  have h := integral_integral_update (fun _ : Fin (n + 1) => gaussianReal 0 1) hf 0
  refine Eq.trans ?_ h
  congr 1 with x
  congr 1 with t
  rw [← Fin.cons_self_tail x, Fin.update_cons_zero, Fin.tail_cons]

private theorem integrable_integral_update_zero_pi_gaussianReal {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : Integrable f (gaussMeasure (n + 1))) :
    Integrable (fun x => ∫ t, f (Fin.cons t (Fin.tail x)) ∂gaussianReal 0 1)
      (gaussMeasure (n + 1)) := by
  have h := ((measurePreserving_update (fun _ : Fin (n + 1) => gaussianReal 0 1)
    0).integrable_comp_of_integrable hf).integral_prod_left
  refine h.congr (ae_of_all _ fun x => ?_)
  dsimp only [Function.comp_apply]
  congr 1 with t
  rw [← Fin.cons_self_tail x, Fin.update_cons_zero, Fin.tail_cons]

private theorem integral_tail_pi_gaussianReal {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : AEStronglyMeasurable g (gaussMeasure n)) :
    ∫ x, g (Fin.tail x) ∂gaussMeasure (n + 1) = ∫ y, g y ∂gaussMeasure n := by
  have hmp := measurePreserving_tail_pi_gaussianReal n
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hg)]

/-- Explicit conditional expectation polynomial obtained by integrating out coordinate `0`
under the standard Gaussian. -/
private def condExpZeroPoly {n : ℕ} (p : MvPolynomial (Fin (n + 1)) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ k ∈ (MvPolynomial.finSuccEquiv ℝ n p).support,
    MvPolynomial.C (∫ t : ℝ, t ^ k ∂gaussianReal 0 1) *
      (MvPolynomial.finSuccEquiv ℝ n p).coeff k

private theorem eval_condExpZeroPoly {n : ℕ} (p : MvPolynomial (Fin (n + 1)) ℝ) (s : Fin n → ℝ) :
    MvPolynomial.eval s (condExpZeroPoly p) =
      ∫ t : ℝ, MvPolynomial.eval (Fin.cons t s) p ∂gaussianReal 0 1 := by
  let P := MvPolynomial.finSuccEquiv ℝ n p
  have hpt (t : ℝ) : MvPolynomial.eval (Fin.cons t s) p =
      ∑ k ∈ P.support, MvPolynomial.eval s (P.coeff k) * t ^ k := by
    rw [MvPolynomial.eval_eq_eval_mv_eval' s t p]
    conv_lhs =>
      rw [← (MvPolynomial.finSuccEquiv ℝ n p).sum_monomial_eq, Polynomial.sum_def,
        Polynomial.map_sum, eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.map_monomial, eval_monomial]
  simp_rw [hpt]
  rw [integral_finsetSum P.support fun k _ =>
    (integrable_eval_gaussianReal (C (MvPolynomial.eval s (P.coeff k)) * X ^ k)).congr
      (ae_of_all _ fun t => by simp)]
  rw [condExpZeroPoly, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, MvPolynomial.eval_C, integral_const_mul, mul_comm]

private theorem eval_pderiv_condExpZeroPoly {n : ℕ} (p : MvPolynomial (Fin (n + 1)) ℝ)
    (i : Fin n) (s : Fin n → ℝ) :
    MvPolynomial.eval s (MvPolynomial.pderiv i (condExpZeroPoly p)) =
      ∫ t : ℝ, MvPolynomial.eval (Fin.cons t s) (MvPolynomial.pderiv i.succ p)
        ∂gaussianReal 0 1 := by
  let P := MvPolynomial.finSuccEquiv ℝ n p
  let Q := MvPolynomial.finSuccEquiv ℝ n (MvPolynomial.pderiv i.succ p)
  have hsub : Q.support ⊆ P.support := by
    intro k hk
    rw [Polynomial.mem_support_iff] at hk ⊢
    rw [finSuccEquiv_coeff_pderiv_succ] at hk
    intro h0
    rw [h0, map_zero] at hk
    exact hk rfl
  have hpt (t : ℝ) : MvPolynomial.eval (Fin.cons t s) (MvPolynomial.pderiv i.succ p) =
      ∑ k ∈ P.support, MvPolynomial.eval s (MvPolynomial.pderiv i (P.coeff k)) * t ^ k := by
    rw [MvPolynomial.eval_eq_eval_mv_eval' s t]
    conv_lhs =>
      rw [← (MvPolynomial.finSuccEquiv ℝ n (MvPolynomial.pderiv i.succ p)).sum_monomial_eq,
        Polynomial.sum_def, Polynomial.map_sum, eval_finsetSum]
    refine (Finset.sum_subset hsub fun k _ hk => ?_).trans (Finset.sum_congr rfl fun k _ => ?_)
    · rw [Polynomial.notMem_support_iff.1 hk, Polynomial.monomial_zero_right,
        Polynomial.map_zero, eval_zero]
    · rw [Polynomial.map_monomial, eval_monomial, finSuccEquiv_coeff_pderiv_succ]
  simp_rw [hpt]
  rw [integral_finsetSum P.support fun k _ =>
    (integrable_eval_gaussianReal
      (C (MvPolynomial.eval s (MvPolynomial.pderiv i (P.coeff k))) * X ^ k)).congr
      (ae_of_all _ fun t => by simp)]
  rw [condExpZeroPoly, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPolynomial.pderiv_C_mul, map_mul, MvPolynomial.eval_C, integral_const_mul, mul_comm]

private theorem integral_sq_sub_eq_var_add_sq_gaussianReal (ps : ℝ[X]) (μ : ℝ) :
    ∫ t, (ps.eval t - μ) ^ 2 ∂gaussianReal 0 1 =
      ∫ t, (ps.eval t - ∫ u, ps.eval u ∂gaussianReal 0 1) ^ 2 ∂gaussianReal 0 1 +
        ((∫ u, ps.eval u ∂gaussianReal 0 1) - μ) ^ 2 := by
  let c := ∫ u, ps.eval u ∂gaussianReal 0 1
  have hsq (t : ℝ) : (ps.eval t - μ) ^ 2 =
      (ps.eval t - c) ^ 2 + 2 * (c - μ) * (ps.eval t - c) + (c - μ) ^ 2 := by ring
  have hint1 : Integrable (fun t => (ps.eval t - c) ^ 2) (gaussianReal 0 1) :=
    (integrable_eval_gaussianReal ((ps - C c) ^ 2)).congr (ae_of_all _ fun _ => by simp)
  have hint2 : Integrable (fun t => 2 * (c - μ) * (ps.eval t - c)) (gaussianReal 0 1) :=
    ((integrable_eval_gaussianReal (ps - C c)).const_mul (2 * (c - μ))).congr
      (ae_of_all _ fun _ => by simp)
  have hint12 : Integrable (fun t => (ps.eval t - c) ^ 2 + 2 * (c - μ) * (ps.eval t - c))
      (gaussianReal 0 1) := hint1.add hint2
  have hzero : ∫ t, 2 * (c - μ) * (ps.eval t - c) ∂gaussianReal 0 1 = 0 := by
    rw [integral_const_mul, integral_sub (integrable_eval_gaussianReal ps) (integrable_const c),
      integral_const, probReal_univ, one_smul, sub_self, mul_zero]
  simp_rw [hsq]
  rw [integral_add hint12 (integrable_const _), integral_add hint1 hint2,
    hzero, add_zero, integral_const, probReal_univ, one_smul]

private theorem integral_sq_pderiv_condExpZeroPoly_le {n : ℕ} (p : MvPolynomial (Fin (n + 1)) ℝ)
    (i : Fin n) :
    ∫ y, (MvPolynomial.eval y (MvPolynomial.pderiv i (condExpZeroPoly p))) ^ 2 ∂gaussMeasure n ≤
      ∫ x, (MvPolynomial.eval x (MvPolynomial.pderiv i.succ p)) ^ 2 ∂gaussMeasure (n + 1) := by
  let q := condExpZeroPoly p
  have hmp := measurePreserving_tail_pi_gaussianReal n
  have hqi_tail : Integrable
      (fun x => (MvPolynomial.eval (Fin.tail x) (MvPolynomial.pderiv i q)) ^ 2)
      (gaussMeasure (n + 1)) :=
    ((memLp_eval_pi_gaussianReal _).comp_measurePreserving hmp).integrable_sq
  have hpi_sq : Integrable (fun x => (MvPolynomial.eval x (MvPolynomial.pderiv i.succ p)) ^ 2)
      (gaussMeasure (n + 1)) :=
    (memLp_eval_pi_gaussianReal _).integrable_sq
  have hqi_sm : AEStronglyMeasurable
      (fun y => (MvPolynomial.eval y (MvPolynomial.pderiv i q)) ^ 2) (gaussMeasure n) :=
    (memLp_eval_pi_gaussianReal _).integrable_sq.aestronglyMeasurable
  rw [← integral_tail_pi_gaussianReal hqi_sm]
  calc ∫ x, (MvPolynomial.eval (Fin.tail x) (MvPolynomial.pderiv i q)) ^ 2 ∂gaussMeasure (n + 1)
      ≤ ∫ x, (∫ t, (MvPolynomial.eval (Fin.cons t (Fin.tail x))
          (MvPolynomial.pderiv i.succ p)) ^ 2 ∂gaussianReal 0 1) ∂gaussMeasure (n + 1) := by
        refine integral_mono hqi_tail (integrable_integral_update_zero_pi_gaussianReal hpi_sq)
          fun x => ?_
        let Qi : ℝ[X] := Polynomial.map (MvPolynomial.eval (Fin.tail x))
          (MvPolynomial.finSuccEquiv ℝ n (MvPolynomial.pderiv i.succ p))
        have hQi (t : ℝ) : Qi.eval t =
            MvPolynomial.eval (Fin.cons t (Fin.tail x)) (MvPolynomial.pderiv i.succ p) :=
          (MvPolynomial.eval_eq_eval_mv_eval' (Fin.tail x) t _).symm
        have hCS := sq_integral_mul_le (P := gaussianReal 0 1)
          (f := fun t => MvPolynomial.eval (Fin.cons t (Fin.tail x)) (MvPolynomial.pderiv i.succ p))
          (g := fun _ => (1 : ℝ))
          ((integrable_eval_gaussianReal (Qi ^ 2)).congr (ae_of_all _ fun _ => by simp [hQi]))
          (integrable_const _)
          ((integrable_eval_gaussianReal Qi).congr (ae_of_all _ fun _ => by simp [hQi]))
        simp only [mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul] at hCS
        rw [eval_pderiv_condExpZeroPoly]
        exact hCS
    _ = ∫ x, (MvPolynomial.eval x (MvPolynomial.pderiv i.succ p)) ^ 2 ∂gaussMeasure (n + 1) :=
        integral_update_zero_pi_gaussianReal hpi_sq

/-- **Multivariate Gaussian Poincaré inequality**: for any `p : MvPolynomial (Fin n) ℝ`,
`Var[p(G)] ≤ ∑ i, E[(∂ᵢ p)(G)²]` under `G ~ N(0, Iₙ)`. -/
theorem poincare_gaussian_mv : ∀ {n : ℕ} (p : MvPolynomial (Fin n) ℝ),
    ∫ x, (MvPolynomial.eval x p -
        ∫ y, MvPolynomial.eval y p ∂gaussMeasure n) ^ 2 ∂gaussMeasure n ≤
      ∑ i : Fin n, ∫ x, (MvPolynomial.eval x (MvPolynomial.pderiv i p)) ^ 2 ∂gaussMeasure n
  | 0, p => by
    have hconst (x : Fin 0 → ℝ) :
        MvPolynomial.eval x p - ∫ y, MvPolynomial.eval y p ∂gaussMeasure 0 = 0 := by
      have heq (y : Fin 0 → ℝ) : MvPolynomial.eval y p = MvPolynomial.eval x p := by
        rw [Subsingleton.elim y x]
      simp_rw [heq, integral_const, probReal_univ, one_smul, sub_self]
    simp only [hconst, zero_pow two_ne_zero, integral_zero, Fin.sum_univ_zero, le_refl]
  | n + 1, p => by
    -- Split `Var[p]` into conditional variance along coordinate `0` plus variance of `E₀[p]`.
    let μ : ℝ := ∫ y, MvPolynomial.eval y p ∂gaussMeasure (n + 1)
    let q : MvPolynomial (Fin n) ℝ := condExpZeroPoly p
    let P := MvPolynomial.finSuccEquiv ℝ n p
    have hp_lp : MemLp (fun x => MvPolynomial.eval x p) 2 (gaussMeasure (n + 1)) :=
      memLp_eval_pi_gaussianReal p
    have hvar_int : Integrable (fun x => (MvPolynomial.eval x p - μ) ^ 2) (gaussMeasure (n + 1)) :=
      (hp_lp.sub (memLp_const μ)).integrable_sq
    have hq_lp : MemLp (fun y => MvPolynomial.eval y q) 2 (gaussMeasure n) :=
      memLp_eval_pi_gaussianReal q
    have hμ_eq : μ = ∫ y, MvPolynomial.eval y q ∂gaussMeasure n := by
      change ∫ x, MvPolynomial.eval x p ∂gaussMeasure (n + 1) = _
      rw [← integral_update_zero_pi_gaussianReal (hp_lp.integrable one_le_two)]
      simp_rw [← eval_condExpZeroPoly]
      exact integral_tail_pi_gaussianReal hq_lp.aestronglyMeasurable
    have hslice (x : Fin (n + 1) → ℝ) :
        ∫ t, (MvPolynomial.eval (Fin.cons t (Fin.tail x)) p - μ) ^ 2 ∂gaussianReal 0 1 =
          ∫ t, ((Polynomial.map (MvPolynomial.eval (Fin.tail x)) P).eval t -
            ∫ u, (Polynomial.map (MvPolynomial.eval (Fin.tail x)) P).eval u ∂gaussianReal 0 1) ^ 2
            ∂gaussianReal 0 1 + (MvPolynomial.eval (Fin.tail x) q - μ) ^ 2 := by
      have hps (t : ℝ) : (Polynomial.map (MvPolynomial.eval (Fin.tail x)) P).eval t =
          MvPolynomial.eval (Fin.cons t (Fin.tail x)) p :=
        (MvPolynomial.eval_eq_eval_mv_eval' (Fin.tail x) t p).symm
      have hmean : ∫ u, (Polynomial.map (MvPolynomial.eval (Fin.tail x)) P).eval u
          ∂gaussianReal 0 1 = MvPolynomial.eval (Fin.tail x) q := by
        simp_rw [hps]
        exact (eval_condExpZeroPoly p (Fin.tail x)).symm
      simp_rw [← hps]
      rw [integral_sq_sub_eq_var_add_sq_gaussianReal _ μ, hmean]
    have hq_var_int :
        Integrable (fun x => (MvPolynomial.eval (Fin.tail x) q - μ) ^ 2) (gaussMeasure (n + 1)) :=
      ((hq_lp.comp_measurePreserving (measurePreserving_tail_pi_gaussianReal n)).sub
        (memLp_const μ)).integrable_sq
    have hslice_int1 : Integrable (fun x => ∫ t,
        ((Polynomial.map (MvPolynomial.eval (Fin.tail x)) P).eval t -
          ∫ u, (Polynomial.map (MvPolynomial.eval (Fin.tail x)) P).eval u ∂gaussianReal 0 1) ^ 2
        ∂gaussianReal 0 1) (gaussMeasure (n + 1)) :=
      ((integrable_integral_update_zero_pi_gaussianReal hvar_int).sub hq_var_int).congr
        (ae_of_all _ fun x => by
          simp only [Pi.sub_apply]
          linarith [hslice x])
    have hp0_sq_int :
        Integrable (fun x => (MvPolynomial.eval x (MvPolynomial.pderiv 0 p)) ^ 2)
          (gaussMeasure (n + 1)) :=
      (memLp_eval_pi_gaussianReal _).integrable_sq
    -- Bound the coordinate-0 term by univariate Poincaré and the tail term by IH + Cauchy–Schwarz.
    have hterm1_le : ∫ x, (∫ t,
        ((Polynomial.map (MvPolynomial.eval (Fin.tail x)) P).eval t -
          ∫ u, (Polynomial.map (MvPolynomial.eval (Fin.tail x)) P).eval u ∂gaussianReal 0 1) ^ 2
        ∂gaussianReal 0 1) ∂gaussMeasure (n + 1) ≤
        ∫ x, (MvPolynomial.eval x (MvPolynomial.pderiv 0 p)) ^ 2 ∂gaussMeasure (n + 1) :=
      (integral_mono hslice_int1 (integrable_integral_update_zero_pi_gaussianReal hp0_sq_int)
        fun x => (poincare_gaussian_univ _).trans_eq (integral_congr_ae (ae_of_all _ fun t => by
          dsimp only
          rw [Polynomial.derivative_map, ← finSuccEquiv_pderiv_zero,
            ← MvPolynomial.eval_eq_eval_mv_eval' (Fin.tail x) t
              (MvPolynomial.pderiv 0 p)]))).trans_eq
        (integral_update_zero_pi_gaussianReal hp0_sq_int)
    have hterm2_le : ∫ x, (MvPolynomial.eval (Fin.tail x) q - μ) ^ 2 ∂gaussMeasure (n + 1) ≤
        ∑ i : Fin n,
          ∫ x, (MvPolynomial.eval x (MvPolynomial.pderiv i.succ p)) ^ 2 ∂gaussMeasure (n + 1) := by
      have htail_eq : ∫ x, (MvPolynomial.eval (Fin.tail x) q - μ) ^ 2 ∂gaussMeasure (n + 1) =
          ∫ y, (MvPolynomial.eval y q - ∫ z, MvPolynomial.eval z q ∂gaussMeasure n) ^ 2
            ∂gaussMeasure n := by
        rw [← hμ_eq]
        exact integral_tail_pi_gaussianReal
          ((hq_lp.sub (memLp_const μ)).integrable_sq.aestronglyMeasurable)
      exact htail_eq.trans_le ((poincare_gaussian_mv q).trans
        (Finset.sum_le_sum fun i _ => integral_sq_pderiv_condExpZeroPoly_le p i))
    calc ∫ x, (MvPolynomial.eval x p - μ) ^ 2 ∂gaussMeasure (n + 1)
        = ∫ x, (∫ t, (MvPolynomial.eval (Fin.cons t (Fin.tail x)) p - μ) ^ 2
            ∂gaussianReal 0 1) ∂gaussMeasure (n + 1) :=
          (integral_update_zero_pi_gaussianReal hvar_int).symm
      _ = (∫ x, (∫ t,
            ((Polynomial.map (MvPolynomial.eval (Fin.tail x)) P).eval t -
              ∫ u, (Polynomial.map (MvPolynomial.eval (Fin.tail x)) P).eval u
                ∂gaussianReal 0 1) ^ 2 ∂gaussianReal 0 1) ∂gaussMeasure (n + 1)) +
            ∫ x, (MvPolynomial.eval (Fin.tail x) q - μ) ^ 2 ∂gaussMeasure (n + 1) := by
          simp_rw [hslice]
          exact integral_add hslice_int1 hq_var_int
      _ ≤ ∫ x, (MvPolynomial.eval x (MvPolynomial.pderiv 0 p)) ^ 2 ∂gaussMeasure (n + 1) +
            ∑ i : Fin n, ∫ x, (MvPolynomial.eval x (MvPolynomial.pderiv i.succ p)) ^ 2
              ∂gaussMeasure (n + 1) :=
          add_le_add hterm1_le hterm2_le
      _ = ∑ i : Fin (n + 1), ∫ x, (MvPolynomial.eval x (MvPolynomial.pderiv i p)) ^ 2
            ∂gaussMeasure (n + 1) :=
          (Fin.sum_univ_succ fun i : Fin (n + 1) =>
            ∫ x, (MvPolynomial.eval x (MvPolynomial.pderiv i p)) ^ 2 ∂gaussMeasure (n + 1)).symm

end MultivariatePoincare

/-! ### Gaussian bias–variance decomposition -/

section BiasVariance

variable {ι : Type*} [Fintype ι]

/-- Gaussian bias–variance decomposition for multivariate polynomials:
`E[(p(G) - t)²] = Var[p(G)] + (E[p(G)] - t)²`. -/
theorem integral_sq_sub_mean_add_sq (p : MvPolynomial ι ℝ) (t : ℝ) :
    ∫ x, (MvPolynomial.eval x p - t) ^ 2 ∂Measure.pi (fun _ : ι => gaussianReal 0 1) =
      ∫ x, (MvPolynomial.eval x p -
        ∫ y, MvPolynomial.eval y p ∂Measure.pi fun _ : ι => gaussianReal 0 1) ^ 2
        ∂Measure.pi (fun _ : ι => gaussianReal 0 1) +
      ((∫ y, MvPolynomial.eval y p ∂Measure.pi fun _ : ι => gaussianReal 0 1) - t) ^ 2 := by
  let γ := Measure.pi fun _ : ι => gaussianReal 0 1
  let μ := ∫ y, MvPolynomial.eval y p ∂γ
  have hp1 : Integrable (fun x => MvPolynomial.eval x p) γ :=
    (memLp_eval_pi_gaussianReal p).integrable one_le_two
  have hp2 : Integrable (fun x => MvPolynomial.eval x p ^ 2) γ :=
    (memLp_eval_pi_gaussianReal p).integrable_sq
  have hexp (c : ℝ) : ∫ x, (MvPolynomial.eval x p - c) ^ 2 ∂γ =
      (∫ x, MvPolynomial.eval x p ^ 2 ∂γ) - (2 * c) * μ + c ^ 2 := by
    have hpt (x : ι → ℝ) : (MvPolynomial.eval x p - c) ^ 2 =
        (MvPolynomial.eval x p ^ 2 - (2 * c) * MvPolynomial.eval x p) + c ^ 2 := by ring
    simp_rw [hpt]
    rw [integral_add (f := fun x => MvPolynomial.eval x p ^ 2 - (2 * c) * MvPolynomial.eval x p)
      (g := fun _ => c ^ 2) (hp2.sub (hp1.const_mul (2 * c))) (integrable_const (c ^ 2)),
      integral_sub hp2 (hp1.const_mul (2 * c)), integral_const_mul, integral_const, probReal_univ,
      smul_eq_mul, one_mul]
  rw [hexp t, hexp μ]
  ring

end BiasVariance

end

end Cslib.ForMathlib.ProbabilityTheory.CarberyWright
