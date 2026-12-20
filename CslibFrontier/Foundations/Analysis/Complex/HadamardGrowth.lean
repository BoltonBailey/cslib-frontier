/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Complex.HadamardQuotient
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Set.Defs

import CslibFrontier.Foundations.Analysis.Complex.CartanInverseFactorBound
import CslibFrontier.Foundations.Analysis.Complex.CartanProductBound
import CslibFrontier.Foundations.Analysis.Complex.ExpPolyGrowth
import CslibFrontier.Foundations.Analysis.Complex.HadamardSummability
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Log.ExpGrowth
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hadamard factorization from an exponential growth bound

This file proves the Cartan radial-circle bounds on the Hadamard canonical-product denominator and
quotient and assembles them into `Cslib.ForMathlib.Complex.hadamard_factorization_of_growth`.

Following [Hadamard1893] (Part II, §§28–32, pp. 202–209, and §1 eq. (1) p. 171, §14 eq. (18)
pp. 187–188), after factoring out the origin zero order and the genus-`⌊ρ⌋` divisor canonical
product `Φ` into a zero-free entire quotient `H = F / (z^k · Φ)` (`HadamardQuotient`), one bounds
`‖(z^k · Φ(z))⁻¹‖` and hence `‖H(z)‖` on good circles of radius `r ∈ (R, 2 * R]` avoiding all
zeros, transfers the bound inside the disk by the maximum-modulus principle, and concludes
`H = exp ∘ P.eval` with `P.degree ≤ Nat.floor ρ` via `zero_free_exp_rpow_growth_is_exp_poly`.
Here the good-circle minimum-modulus estimate uses the 1D dyadic radial averaging lemma from
`CartanBound`, `CartanInverseFactorBound`, and `CartanProductBound` in place of Hadamard's
§29–§31 root-gap product split.

Adapted from `AlexKontorovich/PrimeNumberTheoremAnd` (commit
`471f10c8164d59ed782680c5cd5d884e632e43c9`, Apache-2.0; source modules
`PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.HadamardFactorization.Growth`,
`PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.AbsMax`, and
`PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.CartanMajorantBound`), replacing the 622-line
`tsum` majorant module by a direct `Finset` majorant bound, inlining the disk maximum-modulus
helper via `Complex.norm_le_of_forall_mem_frontier_norm_le`, adopting the uniform exponential growth
hypothesis `‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ)` (`0 ≤ ρ`), and stating the Cartan circle
bounds directly without `smallSet` plumbing.

## Main results

* `Cslib.ForMathlib.Complex.exists_cartan_circle_norm_inv_hadamardDenom_le_exp`: uniform
  exponential bound on `‖(hadamardDenom m f u)⁻¹‖` on good radii `r ∈ Set.Ioc R (2 * R)` avoiding
  all nonzero zero norms.
* `Cslib.ForMathlib.Complex.hadamard_factorization_of_growth`: Hadamard factorization for nontrivial
  entire functions satisfying `‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ)` (`0 ≤ ρ`).

## References

* [J. Hadamard, *Étude sur les propriétés des fonctions entières et en particulier d'une fonction
  considérée par Riemann*, J. Math. Pures Appl. (4) 9 (1893), 171–215][Hadamard1893]
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped BigOperators

namespace Cslib.ForMathlib.Complex

private lemma norm_le_of_mem_ball_of_forall_sphere_norm_le {f : ℂ → ℂ} {r C : ℝ} {z : ℂ}
    (hd : Differentiable ℂ f) (hrpos : 0 < r) (hz : z ∈ Metric.ball (0 : ℂ) r)
    (hsphere : ∀ u : ℂ, ‖u‖ = r → ‖f u‖ ≤ C) : ‖f z‖ ≤ C := by
  refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
    hd.diffContOnCl (fun u hu => hsphere u ?_) (subset_closure hz)
  have hmem : u ∈ Metric.sphere (0 : ℂ) r := by
    simpa only [frontier_ball (0 : ℂ) hrpos.ne'] using hu
  simpa only [Metric.mem_sphere, dist_zero_right] using hmem

private lemma summable_inv_pow_of_summable_inv_rpow {f : ℂ → ℂ} {m : ℕ} {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτm : τ ≤ (m + 1 : ℝ))
    (hsumτ : Summable (fun p : DivisorZeroIndex₀ f Set.univ => ‖p.val‖⁻¹ ^ τ)) :
    Summable (fun p : DivisorZeroIndex₀ f Set.univ => ‖p.val‖⁻¹ ^ (m + 1)) := by
  rcases hτ0.eq_or_lt with rfl | hτpos
  · have hfin : ({p : DivisorZeroIndex₀ f Set.univ | ¬‖p.val‖⁻¹ ^ (0 : ℝ) < 1}).Finite :=
      hsumτ.tendsto_cofinite_zero.eventually (eventually_lt_nhds one_pos)
    have : Finite (DivisorZeroIndex₀ f Set.univ) := Set.finite_univ_iff.mp (by simpa using hfin)
    exact Summable.of_finite
  · refine hsumτ.of_norm_bounded_eventually ?_
    filter_upwards [hsumτ.tendsto_cofinite_zero.eventually (eventually_lt_nhds one_pos)] with p hp
    have hle1 : ‖p.val‖⁻¹ ≤ 1 := by
      by_contra! hgt
      linarith [Real.one_lt_rpow hgt hτpos]
    rw [Real.norm_of_nonneg (by positivity), ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (inv_pos.mpr (norm_pos_iff.mpr p.ne_zero)) hle1
      (by exact_mod_cast hτm)

open Classical in
private lemma cartan_sum_majorant_le {f : ℂ → ℂ} {m : ℕ} {τ R r : ℝ}
    (hRpos : 0 < R) (hRr : R ≤ r) (hτ0 : 0 ≤ τ)
    {small : Finset (DivisorZeroIndex₀ f Set.univ)}
    (hsmall_le : ∀ p ∈ small, ‖p.val‖ ≤ 4 * R)
    (hsumτ : Summable (fun p : DivisorZeroIndex₀ f Set.univ => ‖p.val‖⁻¹ ^ τ))
    (hphi : ∑ p ∈ small, CartanBound.φ (r / ‖p.val‖) ≤ 4 * (small.card : ℝ))
    (s : Finset (DivisorZeroIndex₀ f Set.univ)) :
    ∑ p ∈ s, (if p ∈ small then CartanBound.φ (r / ‖p.val‖) + (m : ℝ) * (1 + (r / ‖p.val‖) ^ τ)
      else 2 * (r / ‖p.val‖) ^ τ) ≤
      ((4 + (m : ℝ)) * (4 : ℝ) ^ τ + (m : ℝ) + 2) *
        (∑' p : DivisorZeroIndex₀ f Set.univ, ‖p.val‖⁻¹ ^ τ) * (1 + r) ^ τ := by
  set Sτ : ℝ := ∑' p : DivisorZeroIndex₀ f Set.univ, ‖p.val‖⁻¹ ^ τ
  have hr0 : 0 ≤ r := (hRpos.trans_le hRr).le
  have hSτ0 : 0 ≤ Sτ := tsum_nonneg fun _ => by positivity
  have hterm : ∀ p, (if p ∈ small then CartanBound.φ (r / ‖p.val‖) +
        (m : ℝ) * (1 + (r / ‖p.val‖) ^ τ) else 2 * (r / ‖p.val‖) ^ τ) ≤
      (if p ∈ small then CartanBound.φ (r / ‖p.val‖) + m else 0) +
        ((m : ℝ) + 2) * (r / ‖p.val‖) ^ τ := fun p => by
    by_cases hp : p ∈ small <;> simp only [hp, ↓reduceIte, zero_add] <;>
      nlinarith [show (0 : ℝ) ≤ (r / ‖p.val‖) ^ τ by positivity,
        show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m]
  have htsum : ∀ t : Finset (DivisorZeroIndex₀ f Set.univ), ∑ p ∈ t, ‖p.val‖⁻¹ ^ τ ≤ Sτ :=
    fun t => hsumτ.sum_le_tsum t fun _ _ => by positivity
  have hcard : (small.card : ℝ) ≤ (4 : ℝ) ^ τ * (1 + r) ^ τ * Sτ := by
    have h1 : (small.card : ℝ) ≤ (4 * R) ^ τ * ∑ p ∈ small, ‖p.val‖⁻¹ ^ τ := by
      have hterm1 : ∀ p ∈ small, (1 : ℝ) ≤ (4 * R) ^ τ * ‖p.val‖⁻¹ ^ τ := fun p hp => by
        have hap : 0 < ‖p.val‖ := norm_pos_iff.mpr p.ne_zero
        simpa only [div_eq_mul_inv, Real.mul_rpow (by linarith : 0 ≤ 4 * R)
          (inv_nonneg.mpr hap.le)] using
          Real.one_le_rpow ((one_le_div hap).mpr (hsmall_le p hp)) hτ0
      simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum] using
        Finset.sum_le_sum hterm1
    have h4R : (4 * R) ^ τ ≤ (4 : ℝ) ^ τ * (1 + r) ^ τ :=
      (Real.rpow_le_rpow (by linarith) (by linarith) hτ0).trans_eq
        (Real.mul_rpow (by norm_num) (by linarith))
    exact h1.trans (mul_le_mul h4R (htsum small) (by positivity) (by positivity))
  have hnear : ∑ p ∈ s.filter (· ∈ small), (CartanBound.φ (r / ‖p.val‖) + m) ≤
      (4 + (m : ℝ)) * (4 : ℝ) ^ τ * (1 + r) ^ τ * Sτ := by
    have hsub : ∑ p ∈ s.filter (· ∈ small), (CartanBound.φ (r / ‖p.val‖) + (m : ℝ)) ≤
        ∑ p ∈ small, (CartanBound.φ (r / ‖p.val‖) + (m : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => (Finset.mem_filter.mp hp).2)
        fun p _ _ => add_nonneg (CartanBound.φ_nonneg _) (Nat.cast_nonneg m)
    have hsmall : ∑ p ∈ small, (CartanBound.φ (r / ‖p.val‖) + (m : ℝ)) ≤ (4 + m) * small.card := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; linarith
    exact (hsub.trans hsmall).trans <|
      (mul_le_mul_of_nonneg_left hcard (by positivity)).trans_eq (by ring)
  have hfar : ∑ p ∈ s, ((m : ℝ) + 2) * (r / ‖p.val‖) ^ τ ≤ ((m : ℝ) + 2) * (1 + r) ^ τ * Sτ := by
    calc ∑ p ∈ s, ((m : ℝ) + 2) * (r / ‖p.val‖) ^ τ
        = ((m : ℝ) + 2) * r ^ τ * ∑ p ∈ s, ‖p.val‖⁻¹ ^ τ := by
            simp only [div_eq_mul_inv, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
            rw [Real.mul_rpow hr0 (inv_nonneg.mpr (norm_nonneg _)), mul_assoc]
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr0 (by linarith) hτ0)
            (by positivity)) (htsum s) (by positivity) (by positivity)
  refine (Finset.sum_le_sum (s := s) fun p _ => hterm p).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_filter]
  exact (add_le_add hnear hfar).trans_eq (by ring)

/-- **Cartan circle lower bound on the Hadamard denominator** ([Hadamard1893], Part II, §§29–31,
pp. 204–208, proved here via 1D dyadic radial averaging from `CartanBound`): for `m ≤ τ ≤ m + 1`
and `Summable (fun p => ‖p.val‖⁻¹ ^ τ)`, there exists a uniform constant `C > 0` such that every
dyadic annulus `(R, 2 * R]` (`1 ≤ R`) contains a radius `r` avoiding all nonzero zero norms of `f`
on which `‖(hadamardDenom m f u)⁻¹‖ ≤ Real.exp (C * (1 + r) ^ τ)`. -/
theorem exists_cartan_circle_norm_inv_hadamardDenom_le_exp
    {f : ℂ → ℂ} {m : ℕ} {τ : ℝ} (hmτ : (m : ℝ) ≤ τ) (hτm : τ ≤ (m + 1 : ℝ))
    (hsumτ : Summable (fun p : DivisorZeroIndex₀ f Set.univ => ‖p.val‖⁻¹ ^ τ)) :
    ∃ C > 0, ∀ {R : ℝ}, 1 ≤ R →
      ∃ r ∈ Set.Ioc R (2 * R),
        (∀ p : DivisorZeroIndex₀ f Set.univ, r ≠ ‖p.val‖) ∧
        ∀ u : ℂ, ‖u‖ = r → ‖(hadamardDenom m f u)⁻¹‖ ≤ Real.exp (C * (1 + r) ^ τ) := by
  classical
  have hτ0 : 0 ≤ τ := (Nat.cast_nonneg m).trans hmτ
  have h_sum := summable_inv_pow_of_summable_inv_rpow hτ0 hτm hsumτ
  set Sτ : ℝ := ∑' p : DivisorZeroIndex₀ f Set.univ, ‖p.val‖⁻¹ ^ τ
  set Cprod : ℝ := ((4 + (m : ℝ)) * (4 : ℝ) ^ τ + (m : ℝ) + 2) * Sτ + 1
  have hSτ0 : 0 ≤ Sτ := tsum_nonneg fun _ => by positivity
  refine ⟨Cprod, by positivity, fun {R} hR => ?_⟩
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  let smallFin := DivisorZeroIndex₀.finite_norm_le f (B := 4 * R) (Set.subset_univ _)
  let small : Finset (DivisorZeroIndex₀ f Set.univ) := smallFin.toFinset
  have := DivisorZeroIndex₀.countable f Set.univ
  have hbad : volume (Set.range fun p : DivisorZeroIndex₀ f Set.univ => ‖p.val‖) = 0 :=
    (Set.countable_range _).measure_zero volume
  obtain ⟨r, hr_mem, hr_nbad, hr_phi⟩ := CartanBound.exists_radius_Ioc_sum_mul_φ_div_le
    small (fun _ => (1 : ℝ)) (fun p => ‖p.val‖) (fun _ _ => zero_le_one)
    (fun p _ => norm_pos_iff.mpr p.ne_zero) hbad hRpos
  have havoid : ∀ p : DivisorZeroIndex₀ f Set.univ, r ≠ ‖p.val‖ :=
    fun p hp => hr_nbad ⟨p, hp.symm⟩
  refine ⟨r, hr_mem, havoid, fun u hur => ?_⟩
  have hprod : HasProd (fun p : DivisorZeroIndex₀ f Set.univ => weierstrassFactor m (u / p.val))
      (divisorCanonicalProduct m f Set.univ u) :=
    (hasProdLocallyUniformlyOn_divisorCanonicalProduct (U := Set.univ) h_sum).hasProd (mem_univ u)
  have hfac_ne : ∀ p : DivisorZeroIndex₀ f Set.univ, weierstrassFactor m (u / p.val) ≠ 0 :=
    fun p => (weierstrassFactor_div_eq_zero_iff m p.ne_zero).not.mpr fun h =>
      havoid p (hur ▸ congrArg norm h)
  let b : DivisorZeroIndex₀ f Set.univ → ℝ := fun p =>
    if p ∈ small then CartanBound.φ (r / ‖p.val‖) + (m : ℝ) * (1 + (r / ‖p.val‖) ^ τ)
    else 2 * (r / ‖p.val‖) ^ τ
  have hterm : ∀ p, ‖(weierstrassFactor m (u / p.val))⁻¹‖ ≤ Real.exp (b p) := fun p => by
    have hap : 0 < ‖p.val‖ := norm_pos_iff.mpr p.ne_zero
    by_cases hp : p ∈ small
    · have hne1 : ‖u / p.val‖ ≠ 1 := by
        rw [norm_div, hur]
        exact (div_eq_one_iff_eq hap.ne').not.mpr (havoid p)
      simpa only [b, hp, ↓reduceIte, norm_div, hur] using
        norm_inv_weierstrassFactor_le_exp_near hne1 hmτ
    · have hgt : 4 * R < ‖p.val‖ := lt_of_not_ge fun hle => hp (smallFin.mem_toFinset.mpr hle)
      have hhalf : ‖u / p.val‖ ≤ 1 / 2 := by
        rw [norm_div, hur]; exact (div_le_iff₀ hap).mpr (by linarith [hr_mem.2])
      simpa only [b, hp, ↓reduceIte, norm_div, hur] using
        norm_inv_weierstrassFactor_le_exp_far hhalf hτm
  have hphi' : ∑ p ∈ small, CartanBound.φ (r / ‖p.val‖) ≤ 4 * (small.card : ℝ) := by
    simpa only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] using hr_phi
  have hsum_b : ∀ s, ∑ p ∈ s, b p ≤ Cprod * (1 + r) ^ τ := fun s =>
    (cartan_sum_majorant_le hRpos hr_mem.1.le hτ0 (fun p hp => smallFin.mem_toFinset.mp hp)
      hsumτ hphi' s).trans
      (mul_le_mul_of_nonneg_right (by dsimp only [Cprod]; linarith)
        (Real.rpow_nonneg (by linarith [hr_mem.1]) _))
  have hpow : ‖(u ^ analyticOrderNatAt f 0)⁻¹‖ ≤ 1 := by
    rw [norm_inv, norm_pow]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [hur, hr_mem.1]))
  rw [hadamardDenom_def, mul_inv, norm_mul]
  simpa only [one_mul] using mul_le_mul hpow
    (hasProd_norm_inv_le_exp_of_pointwise_le_exp hprod hfac_ne hterm hsum_b)
    (norm_nonneg _) zero_le_one

private lemma hadamardQuotient_norm_le_exp_rpow
    {f H : ℂ → ℂ} {m : ℕ} {τ Cf : ℝ} (hmτ : (m : ℝ) ≤ τ) (hτm : τ ≤ (m + 1 : ℝ))
    (hH_entire : Differentiable ℂ H)
    (hsumτ : Summable (fun p : DivisorZeroIndex₀ f Set.univ => ‖p.val‖⁻¹ ^ τ))
    (hf_bound : ∀ z : ℂ, ‖f z‖ ≤ Real.exp (Cf * (1 + ‖z‖) ^ τ))
    (hfactor : ∀ z : ℂ,
      f z = H z * z ^ analyticOrderNatAt f 0 * divisorCanonicalProduct m f Set.univ z) :
    ∃ C' > 0, ∀ z : ℂ, ‖H z‖ ≤ Real.exp (C' * (1 + ‖z‖) ^ τ) := by
  have hτ0 : 0 ≤ τ := (Nat.cast_nonneg m).trans hmτ
  have h_sum := summable_inv_pow_of_summable_inv_rpow hτ0 hτm hsumτ
  obtain ⟨C₁, hC₁pos, hcircle⟩ := exists_cartan_circle_norm_inv_hadamardDenom_le_exp hmτ hτm hsumτ
  refine ⟨(max Cf 0 + C₁) * (3 : ℝ) ^ τ, by positivity, fun z => ?_⟩
  obtain ⟨r, hr_mem, havoid, hden_inv⟩ := hcircle (le_max_right ‖z‖ 1)
  have hrpos : 0 < r := by linarith [hr_mem.1, le_max_right ‖z‖ 1]
  have hz_ball : z ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (le_max_left ‖z‖ 1).trans_lt hr_mem.1
  have hH_circle : ∀ u : ℂ, ‖u‖ = r → ‖H u‖ ≤ Real.exp ((max Cf 0 + C₁) * (1 + r) ^ τ) :=
    fun u hur => by
      have hu_ne : u ≠ 0 := norm_pos_iff.mp (hur ▸ hrpos)
      have hden_ne : hadamardDenom m f u ≠ 0 := by
        rw [hadamardDenom_def]
        exact mul_ne_zero (pow_ne_zero _ hu_ne)
          ((divisorCanonicalProduct_eq_zero_iff h_sum).not.mpr fun ⟨p, hp⟩ =>
            havoid p (hur ▸ hp ▸ rfl))
      have hHu : H u = f u * (hadamardDenom m f u)⁻¹ :=
        (eq_mul_inv_iff_mul_eq₀ hden_ne).mpr
          (by simpa only [hadamardDenom_def, mul_assoc] using (hfactor u).symm)
      have hfu_le : ‖f u‖ ≤ Real.exp (max Cf 0 * (1 + r) ^ τ) := by
        simpa only [hur] using (hf_bound u).trans (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (le_max_left Cf 0) (by positivity)))
      calc ‖H u‖ = ‖f u‖ * ‖(hadamardDenom m f u)⁻¹‖ := by rw [hHu, norm_mul]
        _ ≤ Real.exp (max Cf 0 * (1 + r) ^ τ) * Real.exp (C₁ * (1 + r) ^ τ) :=
            mul_le_mul hfu_le (hden_inv u hur) (norm_nonneg _) (by positivity)
        _ = Real.exp ((max Cf 0 + C₁) * (1 + r) ^ τ) := by rw [← Real.exp_add, add_mul]
  have hmax_le : max ‖z‖ 1 ≤ 1 + ‖z‖ := max_le (by linarith) (by linarith [norm_nonneg z])
  exact (norm_le_of_mem_ball_of_forall_sphere_norm_le hH_entire hrpos hz_ball hH_circle).trans
    (Real.exp_mul_rpow_le_exp_mul_rpow_of_le_mul (by positivity) (by norm_num)
      (by linarith) (by positivity) hτ0 (by linarith [hr_mem.2, hmax_le, norm_nonneg z]))

/-- **Hadamard factorization from an exponential radial-power growth bound** ([Hadamard1893], §1
eq. (1) p. 171, §14 eq. (18) pp. 187–188, and Part II §§28–32 pp. 202–209): any nontrivial entire
function `f : ℂ → ℂ` satisfying `‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ)` (`0 ≤ ρ`) admits a
polynomial `P : Polynomial ℂ` with `P.degree ≤ Nat.floor ρ` such that for all `z : ℂ`,
`f z = Complex.exp (P.eval z) * z ^ analyticOrderNatAt f 0 *`
`divisorCanonicalProduct ⌊ρ⌋₊ f Set.univ z`. -/
theorem hadamard_factorization_of_growth {f : ℂ → ℂ} {ρ C : ℝ} (hρ : 0 ≤ ρ)
    (hf : Differentiable ℂ f) (hnot : ∃ z : ℂ, f z ≠ 0)
    (hC : ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ ρ)) :
    ∃ P : Polynomial ℂ,
      P.degree ≤ Nat.floor ρ ∧
      ∀ z : ℂ,
        f z =
          Complex.exp (Polynomial.eval z P) *
            z ^ analyticOrderNatAt f 0 *
            divisorCanonicalProduct (Nat.floor ρ) f Set.univ z := by
  set m : ℕ := Nat.floor ρ
  obtain ⟨τ, hτ, hfloorτ⟩ := Real.exists_between_self_and_floor_add_one_same_floor hρ
  have hτ0 : 0 ≤ τ := hρ.trans hτ.le
  have hmτ : (m : ℝ) ≤ τ := (Nat.floor_le hρ).trans hτ.le
  have hτm : τ ≤ (m + 1 : ℝ) := by
    have : τ < ((Nat.floor τ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one τ
    rw [hfloorτ] at this
    exact this.le
  have h_sum : Summable (fun p : DivisorZeroIndex₀ f Set.univ => ‖p.val‖⁻¹ ^ (m + 1)) :=
    summable_norm_inv_pow_divisorZeroIndex₀_of_exp_growth
      (by exact_mod_cast Nat.lt_floor_add_one ρ) hf hC
  have hsumτ : Summable (fun p : DivisorZeroIndex₀ f Set.univ => ‖p.val‖⁻¹ ^ τ) :=
    summable_norm_inv_rpow_divisorZeroIndex₀_of_exp_growth hτ hf hC
  obtain ⟨H, hH_entire, hH_ne, hfactor⟩ := exists_entire_nonzero_hadamardQuotient m hf hnot h_sum
  have hfτ : ∀ z : ℂ, ‖f z‖ ≤ Real.exp (max C 0 * (1 + ‖z‖) ^ τ) := fun z =>
    Real.norm_le_exp_mul_rpow_of_exponent_le (le_max_right C 0)
      (by linarith [norm_nonneg z]) hτ.le <|
      (hC z).trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)))
  obtain ⟨C', -, hH_bound⟩ := hadamardQuotient_norm_le_exp_rpow hmτ hτm hH_entire
    hsumτ hfτ hfactor
  obtain ⟨P, hPnat, hHP⟩ := zero_free_exp_rpow_growth_is_exp_poly hH_entire hH_ne hτ0 hH_bound
  refine ⟨P, Polynomial.degree_le_of_natDegree_le ?_, fun z => ?_⟩
  · simpa only [m, hfloorτ] using hPnat
  · simpa only [hHP z, m, mul_assoc] using hfactor z

private example :
    ∃ P : Polynomial ℂ, P.degree ≤ Nat.floor (1 : ℝ) ∧ ∀ z : ℂ,
      Complex.exp z = Complex.exp (Polynomial.eval z P) *
        z ^ analyticOrderNatAt Complex.exp 0 *
        divisorCanonicalProduct (Nat.floor (1 : ℝ)) Complex.exp Set.univ z :=
  hadamard_factorization_of_growth (ρ := 1) (C := 1) zero_le_one Complex.differentiable_exp
    ⟨0, Complex.exp_ne_zero 0⟩ fun z => by
      rw [Complex.norm_exp, Real.exp_le_exp, one_mul, Real.rpow_one]
      exact (Complex.re_le_norm z).trans (by linarith)

private example :
    (∀ z : ℂ, ‖(0 : ℂ)‖ ≤ Real.exp ((0 : ℝ) * (1 + ‖z‖) ^ (0 : ℝ))) ∧
    ¬ ∃ P : Polynomial ℂ, ∀ z : ℂ, (0 : ℂ) =
      Complex.exp (Polynomial.eval z P) * z ^ analyticOrderNatAt (0 : ℂ → ℂ) 0 *
        divisorCanonicalProduct 0 (0 : ℂ → ℂ) Set.univ z := by
  refine ⟨fun _ => by simp, fun ⟨P, hP⟩ => ?_⟩
  have h1 := hP 1
  have : IsEmpty (DivisorZeroIndex₀ (0 : ℂ → ℂ) Set.univ) :=
    ⟨fun p => p.divisor_ne_zero (by simp)⟩
  simp only [divisorCanonicalProduct_def, tprod_empty, one_pow, mul_one] at h1
  exact Complex.exp_ne_zero _ h1.symm

end Cslib.ForMathlib.Complex
