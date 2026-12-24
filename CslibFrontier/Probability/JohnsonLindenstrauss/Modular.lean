/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.JohnsonLindenstrauss.ModularCore
public import Mathlib.Probability.Distributions.Gaussian.Real
import CslibFrontier.Foundations.Analysis.SpecialFunctions.RationalExpLog
import CslibFrontier.Foundations.Probability.Gaussian.ExpSq
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.SubGaussian
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Worst-Case Modular Johnson–Lindenstrauss Lower-Tail Bounds

Proves the Case 2 zero-wraparound integer Johnson–Lindenstrauss (`JL`) lower-tail bound over all
unit vectors `u ∈ ℝ^N` via the Hubbard–Stratonovich Gaussian Fourier identity
`E_π[exp(-t ⟨π, u⟩²)] = E_{g ~ N(0,1)}[∏_j cos²(√(t/2) g u_j)]` and worst-case Chernoff factor
`rhoHS`, combines it with Case 1 (`CslibFrontier.Probability.JohnsonLindenstrauss.ModularCore`) to
obtain the unconditional worst-case modular JL lower-tail theorem over all centered vectors
`s ∈ (-q/2, q/2]^N`, and instantiates the concrete `m = 512, γ = 5/2` (`< 2^{-180}`) bound.

## Main definitions

* `Cslib.Probability.ModularJL.rhoHS`: worst-case per-row Hubbard–Stratonovich Chernoff base factor.

## Main results

* `Cslib.Probability.ModularJL.jl_no_wraparound_of_linf`: zero-wraparound criterion `4 N B₀ < q`
  for `ZMod.valMinAbs`.
* `Cslib.Probability.ModularJL.exp_neg_sq_eq_gaussian_cos`,
  `Cslib.Probability.ModularJL.jl_row_mgf_eq_gaussian_prod_cos_sq`,
  `Cslib.Probability.ModularJL.cos_sq_le_exp_neg_sq`: Gaussian Fourier representation and cosine
  bound.
* `Cslib.Probability.ModularJL.jl_row_mgf_le_of_exists_ge`,
  `Cslib.Probability.ModularJL.jl_row_mgf_le_of_forall_le`,
  `Cslib.Probability.ModularJL.jl_integer_worst_case_lower_tail`: worst-case per-row MGF and
  `m`-row integer JL lower-tail bounds.
* `Cslib.Probability.ModularJL.modular_jl_lower_tail_all_centered`: combined worst-case modular JL
  lower-tail theorem over all centered vectors `s ∈ (-q/2, q/2]^N`.
* `Cslib.Probability.ModularJL.rhoHS_5_2_le`,
  `Cslib.Probability.ModularJL.modular_jl_m512_gamma_5_2_bound_lt`,
  `Cslib.Probability.ModularJL.modular_jl_m512_gamma_5_2_lt`: concrete `< 2^{-180}` instantiation at
  `m = 512, γ = 5/2`.

## References

* [W. Beullens and G. Seiler, *LaBRADOR: Compact Proofs for R1CS from
  Module-SIS*][BeullensSeiler2023], CRYPTO 2023 (locator not verified).
* [V. Lyubashevsky, N. K. Nguyen, and M. Plançon, *Lattice-Based Zero-Knowledge Proofs and
  Applications: Shorter, Simpler, and More General*][LyubashevskyNguyenPlancon2022], CRYPTO 2022
  (locator not verified).
* [V. Lyubashevsky and G. Seiler, *Short, Invertible Elements in Partially Splitting Cyclotomic
  Rings and Applications to Lattice-Based Zero-Knowledge Proofs*][LyubashevskySeiler2018],
  EUROCRYPT 2018 (locator not verified).
-/

public section

namespace Cslib.Probability.ModularJL

open MeasureTheory ProbabilityTheory Finset
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply)
open scoped BigOperators ENNReal NNReal

/-! ### 1. Zero-Wraparound Transfer and Gaussian Fourier MGF -/

/-- **Zero-wraparound transfer**: if `∀ j, |s j| ≤ 2 * B₀` and `4 * N * B₀ < q`, then for every
`π : Fin N → ℤ` with `∀ j, |π j| ≤ 1`,
`((∑ j, π j * s j : ℤ) : ZMod q).valMinAbs = ∑ j, π j * s j`. -/
theorem jl_no_wraparound_of_linf {q N B₀ : ℕ} {s π : Fin N → ℤ}
    (hs : ∀ j, |s j| ≤ 2 * (B₀ : ℤ)) (hπ : ∀ j, |π j| ≤ 1) (hq : 4 * N * B₀ < q) :
    ((∑ j, π j * s j : ℤ) : ZMod q).valMinAbs = ∑ j, π j * s j := by
  have hsum : |∑ j : Fin N, π j * s j| ≤ (N : ℤ) * (2 * B₀) :=
    (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum (g := fun _ => 2 * (B₀ : ℤ)) fun j _ => by
        rw [abs_mul]
        nlinarith [hπ j, hs j, abs_nonneg (s j)]).trans_eq (by simp)
  have hqZ : (4 : ℤ) * N * B₀ < q := by exact_mod_cast hq
  have hlt : 2 * |∑ j : Fin N, π j * s j| < q := by linarith
  have : NeZero q := ⟨by omega⟩
  refine (ZMod.valMinAbs_spec _ _).mpr ⟨rfl, Set.mem_Ioc.mpr ?_⟩
  grind

/-- **Hubbard–Stratonovich Gaussian identity**: for all `a : ℝ`,
`exp (-(a^2) / 2) = ∫ g, cos (a * g) ∂(gaussianReal 0 1)`. -/
theorem exp_neg_sq_eq_gaussian_cos (a : ℝ) :
    Real.exp (-(a ^ 2) / 2) = ∫ g, Real.cos (a * g) ∂(gaussianReal 0 1) := by
  have hint : Integrable (fun g : ℝ => Complex.exp ((a : ℂ) * g * Complex.I)) (gaussianReal 0 1) :=
    .of_bound (by fun_prop) 1 (ae_of_all _ fun g => by
      rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
  have hcf := congrArg Complex.re (charFun_gaussianReal (μ := 0) (v := 1) a)
  rw [charFun_apply_real, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint] at hcf
  have harg : (a : ℂ) * (0 : ℝ) * Complex.I - ((1 : ℝ≥0) : ℝ) * a ^ 2 / 2 =
      (((-(a ^ 2) / 2 : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [harg, ← Complex.ofReal_exp, Complex.ofReal_re] at hcf
  exact hcf.symm.trans (integral_congr_ae (ae_of_all _ fun g => by
    simp only [Complex.reCLM_apply, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]))

/-- Shared square-root scaling identity `2 * √(t / 2) = √(2 * t)` for `t ≥ 0`. -/
private theorem two_mul_sqrt_half {t : ℝ} (ht : 0 ≤ t) :
    2 * Real.sqrt (t / 2) = Real.sqrt (2 * t) := by
  rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt (t / 2)), mul_pow,
    Real.sq_sqrt (by positivity)]
  congr 1
  ring

/-- Helper evaluating an integral over `(jlRowPMF N).toMeasure` as a finite normalized sum over
`Fin N → Bool × Bool`. -/
private theorem jlRowPMF_integral_eq {N : ℕ} (f : (Fin N → ℤ) → ℝ)
    (hf : Integrable f (jlRowPMF N).toMeasure) :
    ∫ π, f π ∂(jlRowPMF N).toMeasure =
      ((4 : ℝ) ^ N)⁻¹ * ∑ ω : Fin N → Bool × Bool, f (fun j => cbd1OfBoolPair (ω j)) := by
  have hg : Measurable fun ω : Fin N → Bool × Bool => fun j => cbd1OfBoolPair (ω j) :=
    measurable_of_countable _
  rw [jlRowPMF, ← PMF.toMeasure_map _ _ hg,
    integral_map hg.aemeasurable (PMF.toMeasure_map _ _ hg ▸ hf.1), PMF.integral_eq_sum]
  simp only [uniformOfFintype_apply, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin, Nat.reduceMul, smul_eq_mul, ← Finset.mul_sum]
  ennreal_to_real
  norm_cast

/-- Integrability of `exp (-t * ⟨π, u⟩²)` under `(jlRowPMF N).toMeasure` for `t ≥ 0`. -/
private theorem integrable_exp_neg_mul_sq_jlRow {N : ℕ} (u : Fin N → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun π : Fin N → ℤ => Real.exp (-t * (∑ j : Fin N, (π j : ℝ) * u j) ^ 2))
      (jlRowPMF N).toMeasure :=
  .of_bound (measurable_of_countable _).aestronglyMeasurable 1 (ae_of_all _ fun π => by
    rw [Real.norm_of_nonneg (by positivity), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (sq_nonneg _))

/-- Single-coordinate Fourier factor for `CBD_1` expressed as `cos²(√(t/2) * g * w)`. -/
private theorem jl_row_mgf_coord_char {t : ℝ} (ht : 0 ≤ t) (g w : ℝ) :
    (4 : ℂ)⁻¹ * ∑ p : Bool × Bool,
        Complex.exp (((Real.sqrt (2 * t) * g * w * (cbd1OfBoolPair p : ℝ) : ℝ) : ℂ) *
          Complex.I) =
      ((Real.cos (Real.sqrt (t / 2) * g * w) ^ 2 : ℝ) : ℂ) := by
  set θ : ℝ := Real.sqrt (t / 2) * g * w
  have h2θ : Real.sqrt (2 * t) * g * w = 2 * θ := by
    dsimp only [θ]
    rw [← two_mul_sqrt_half ht]
    ring
  rw [h2θ, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [cbd1OfBoolPair, Bool.false_eq_true, ↓reduceIte, sub_zero, zero_sub, sub_self,
    Int.cast_zero, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    Int.cast_neg, Int.cast_one, mul_neg, mul_one,
    Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, Real.cos_two_mul]
  push_cast
  ring

/-- Pointwise Fourier factorization of the row average over `{0,1} × {0,1}` pairs. -/
private theorem jl_row_mgf_integrand_eq {N : ℕ} (u : Fin N → ℝ) {t : ℝ} (ht : 0 ≤ t) (g : ℝ) :
    ((4 : ℝ) ^ N)⁻¹ * ∑ ω : Fin N → Bool × Bool,
        Real.cos (Real.sqrt (2 * t) * (∑ j, (cbd1OfBoolPair (ω j) : ℝ) * u j) * g) =
      ∏ j : Fin N, Real.cos (Real.sqrt (t / 2) * g * u j) ^ 2 := by
  let f (j : Fin N) (p : Bool × Bool) : ℂ :=
    Complex.exp (((Real.sqrt (2 * t) * g * u j * (cbd1OfBoolPair p : ℝ) : ℝ) : ℂ) * Complex.I)
  have hcos_re (ω : Fin N → Bool × Bool) :
      Real.cos (Real.sqrt (2 * t) * (∑ j, (cbd1OfBoolPair (ω j) : ℝ) * u j) * g) =
        (∏ j : Fin N, f j (ω j)).re := by
    rw [← Complex.exp_sum, ← Complex.exp_ofReal_mul_I_re]
    congr 2
    rw [← Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [hcos_re, ← Complex.re_sum, ← Complex.re_ofReal_mul]
  rw [Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat, ← Fintype.prod_sum f,
    show ((4 : ℂ) ^ N)⁻¹ = ∏ _j : Fin N, (4 : ℂ)⁻¹ by simp,
    ← Finset.prod_mul_distrib]
  simp_rw [f, jl_row_mgf_coord_char ht g, ← Complex.ofReal_prod, Complex.ofReal_re]

/-- **Exact row Laplace transform**: for any `u : Fin N → ℝ` and `t ≥ 0`,
`E_{π ~ jlRowPMF N}[exp (-t * ⟨π, u⟩²)] = E_g[∏ j, cos²(√(t/2) * g * u j)]`. -/
theorem jl_row_mgf_eq_gaussian_prod_cos_sq {N : ℕ} (u : Fin N → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ π, Real.exp (-t * (∑ j : Fin N, (π j : ℝ) * u j) ^ 2) ∂(jlRowPMF N).toMeasure =
      ∫ g, (∏ j : Fin N, Real.cos (Real.sqrt (t / 2) * g * u j) ^ 2) ∂(gaussianReal 0 1) := by
  rw [jlRowPMF_integral_eq _ (integrable_exp_neg_mul_sq_jlRow u ht)]
  have hstep (ω : Fin N → Bool × Bool) :
      Real.exp (-t * (∑ j : Fin N, (cbd1OfBoolPair (ω j) : ℝ) * u j) ^ 2) =
        ∫ g, Real.cos (Real.sqrt (2 * t) * (∑ j, (cbd1OfBoolPair (ω j) : ℝ) * u j) * g)
          ∂(gaussianReal 0 1) := by
    rw [← exp_neg_sq_eq_gaussian_cos, mul_pow, Real.sq_sqrt (by linarith)]
    congr 1
    ring
  simp_rw [hstep]
  rw [← integral_finsetSum Finset.univ (fun ω _ => Integrable.of_bound (by fun_prop) 1
      (ae_of_all _ fun _ => by simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one _)),
    ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun g => jl_row_mgf_integrand_eq u ht g)

/-! ### 2. Case 2 — Worst-Case Row MGF and Exact Integer JL Lower-Tail -/

/-- Elementary trigonometric Gaussian bound: `cos x ^ 2 ≤ exp (-(x ^ 2))` for `|x| ≤ π / 2`. -/
theorem cos_sq_le_exp_neg_sq {x : ℝ} (hx : |x| ≤ Real.pi / 2) :
    Real.cos x ^ 2 ≤ Real.exp (-(x ^ 2)) := by
  suffices hpos : ∀ y : ℝ, 0 ≤ y → y ≤ Real.pi / 2 → Real.cos y ^ 2 ≤ Real.exp (-(y ^ 2)) by
    simpa only [Real.cos_abs, sq_abs] using hpos |x| (abs_nonneg x) hx
  intro y hy0 hypi
  let h : ℝ → ℝ := fun s => Real.cos s * Real.exp (s ^ 2 / 2)
  have hdh (s : ℝ) : HasDerivAt h ((s * Real.cos s - Real.sin s) * Real.exp (s ^ 2 / 2)) s := by
    refine ((Real.hasDerivAt_cos s).mul (((hasDerivAt_pow 2 s).div_const 2).exp)).congr_deriv ?_
    ring
  have hh_anti : AntitoneOn h (Set.Icc 0 (Real.pi / 2)) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 (Real.pi / 2))
      (fun s _ => (hdh s).continuousAt.continuousWithinAt) (fun s _ => (hdh s).hasDerivWithinAt)
      (fun s hs => by
        rw [interior_Icc] at hs
        have hcos : 0 < Real.cos s :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hs.1], hs.2⟩
        have htan : s * Real.cos s ≤ Real.sin s := by
          simpa only [Real.tan_eq_sin_div_cos, le_div_iff₀ hcos] using Real.le_tan hs.1.le hs.2
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr htan) (by positivity))
  have hhy : h y ≤ 1 := by
    simpa only [h, Real.cos_zero, zero_pow two_ne_zero, zero_div, Real.exp_zero, mul_one] using
      hh_anti ⟨le_rfl, Real.pi_div_two_pos.le⟩ ⟨hy0, hypi⟩ hy0
  have hcos_nn : 0 ≤ Real.cos y := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hypi⟩
  have hsq : Real.cos y ^ 2 * Real.exp (y ^ 2) ≤ 1 := by
    have h1 : h y ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (mul_nonneg hcos_nn (by positivity)) hhy 2
    simpa only [h, mul_pow, ← Real.exp_natCast_mul, Nat.cast_ofNat,
      mul_div_cancel₀ (y ^ 2) (by norm_num : (2 : ℝ) ≠ 0), one_pow] using h1
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (by positivity)]
  exact hsq

/-- Integrability of `∏ j, cos²(√(t/2) * g * u j)` under `gaussianReal 0 1`. -/
private theorem integrable_prod_cos_sq_gaussianReal {N : ℕ} (u : Fin N → ℝ) (t : ℝ) :
    Integrable (fun g => ∏ j : Fin N, Real.cos (Real.sqrt (t / 2) * g * u j) ^ 2)
      (gaussianReal 0 1) :=
  .of_bound (by fun_prop) 1 (ae_of_all _ fun g => by
    rw [Real.norm_of_nonneg (by positivity)]
    exact Finset.prod_le_one₀ (fun _ _ => sq_nonneg _) fun _ _ => Real.cos_sq_le_one _)

/-- Exact Gaussian expectation of a single `cos²(√(t/2) * g * w)` factor for `t ≥ 0`. -/
private theorem integral_cos_sq_gaussianReal {t : ℝ} (ht : 0 ≤ t) (w : ℝ) :
    ∫ g, Real.cos (Real.sqrt (t / 2) * g * w) ^ 2 ∂(gaussianReal 0 1) =
      1 / 2 + (1 / 2) * Real.exp (-t * w ^ 2) := by
  have hcos_eq (g : ℝ) :
      Real.cos (Real.sqrt (t / 2) * g * w) ^ 2 =
        1 / 2 + (1 / 2) * Real.cos (Real.sqrt (2 * t) * w * g) := by
    have h2 : 2 * (Real.sqrt (t / 2) * g * w) = Real.sqrt (2 * t) * w * g := by
      rw [← two_mul_sqrt_half ht]
      ring
    rw [Real.cos_sq, h2]
    ring
  have hint_c : Integrable (fun g => Real.cos (Real.sqrt (2 * t) * w * g)) (gaussianReal 0 1) :=
    .of_bound (by fun_prop) 1 (ae_of_all _ fun _ => by
      simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one _)
  simp_rw [hcos_eq]
  rw [integral_add (integrable_const _) (hint_c.const_mul _),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
    ← exp_neg_sq_eq_gaussian_cos, mul_pow, Real.sq_sqrt (by linarith)]
  congr 3
  ring

/-- **Case A Worst-Case Row MGF Bound**: when some coordinate satisfies `δ ≤ |u j*|`,
`E[exp (-tA ⟨π, u⟩²)] ≤ 1/2 + (1/2) exp (-tA δ²)`. -/
theorem jl_row_mgf_le_of_exists_ge {N : ℕ} {δ tA : ℝ} (htA : 0 ≤ tA) (u : Fin N → ℝ)
    (h_large : ∃ j_star : Fin N, δ ≤ |u j_star|) (hδ : 0 ≤ δ) :
    ∫ π, Real.exp (-tA * (∑ j, (π j : ℝ) * u j) ^ 2) ∂(jlRowPMF N).toMeasure ≤
      1 / 2 + (1 / 2) * Real.exp (-tA * δ ^ 2) := by
  obtain ⟨j_star, hj_star⟩ := h_large
  rw [jl_row_mgf_eq_gaussian_prod_cos_sq u htA]
  have hprod_le (g : ℝ) :
      (∏ j : Fin N, Real.cos (Real.sqrt (tA / 2) * g * u j) ^ 2) ≤
        Real.cos (Real.sqrt (tA / 2) * g * u j_star) ^ 2 := by
    simpa only [Finset.prod_singleton] using Finset.prod_le_prod_of_subset_of_le_one₀
      (f := fun j : Fin N => Real.cos (Real.sqrt (tA / 2) * g * u j) ^ 2)
      (Finset.subset_univ {j_star}) (fun _ _ => sq_nonneg _)
      (fun j _ _ => Real.cos_sq_le_one _)
  have hint_rhs : Integrable
      (fun g => Real.cos (Real.sqrt (tA / 2) * g * u j_star) ^ 2) (gaussianReal 0 1) :=
    .of_bound (by fun_prop) 1 (ae_of_all _ fun _ => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact Real.cos_sq_le_one _)
  calc ∫ g, (∏ j : Fin N, Real.cos (Real.sqrt (tA / 2) * g * u j) ^ 2) ∂(gaussianReal 0 1)
      ≤ ∫ g, Real.cos (Real.sqrt (tA / 2) * g * u j_star) ^ 2 ∂(gaussianReal 0 1) :=
        integral_mono (integrable_prod_cos_sq_gaussianReal u tA) hint_rhs hprod_le
    _ = 1 / 2 + (1 / 2) * Real.exp (-tA * u j_star ^ 2) :=
        integral_cos_sq_gaussianReal htA (u j_star)
    _ ≤ 1 / 2 + (1 / 2) * Real.exp (-tA * δ ^ 2) := by
        have hsq : δ ^ 2 ≤ u j_star ^ 2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ hδ hj_star 2
        linarith [Real.exp_le_exp.mpr (show -tA * u j_star ^ 2 ≤ -tA * δ ^ 2 by nlinarith)]

/-- Pointwise bound in Case B (`∀ j, |u j| ≤ δ`, `1 ≤ ‖u‖₂²`) inside vs outside `[-G₀, G₀]`. -/
private theorem jl_row_mgf_caseB_pointwise {N : ℕ} {δ tB : ℝ} (hδ : 0 < δ) (htB : 0 < tB)
    (u : Fin N → ℝ) (hu : 1 ≤ ∑ j : Fin N, u j ^ 2) (hall : ∀ j : Fin N, |u j| ≤ δ) (g : ℝ) :
    (∏ j : Fin N, Real.cos (Real.sqrt (tB / 2) * g * u j) ^ 2) ≤
      Real.exp (-(tB / 2) * g ^ 2) +
        (Set.Icc (-(Real.pi / (δ * Real.sqrt (2 * tB))))
          (Real.pi / (δ * Real.sqrt (2 * tB))))ᶜ.indicator (fun _ => (1 : ℝ)) g := by
  let G₀ : ℝ := Real.pi / (δ * Real.sqrt (2 * tB))
  have hG₀ : 0 < G₀ := by positivity
  by_cases hg : g ∈ Set.Icc (-G₀) G₀
  · have hg_abs : |g| ≤ G₀ := abs_le.mpr hg
    have hfactor (j : Fin N) :
        Real.cos (Real.sqrt (tB / 2) * g * u j) ^ 2 ≤
          Real.exp (-(tB / 2) * g ^ 2 * u j ^ 2) := by
      have harg : |Real.sqrt (tB / 2) * g * u j| ≤ Real.pi / 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        calc Real.sqrt (tB / 2) * |g| * |u j|
            ≤ Real.sqrt (tB / 2) * G₀ * δ := by
              gcongr
              exact hall j
          _ = Real.pi / 2 := by
              dsimp only [G₀]
              rw [← two_mul_sqrt_half htB.le]
              have : 0 < Real.sqrt (tB / 2) := by positivity
              field_simp
      refine (cos_sq_le_exp_neg_sq harg).trans_eq (congrArg Real.exp ?_)
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
      ring
    refine le_add_of_le_of_nonneg ?_ (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    calc ∏ j : Fin N, Real.cos (Real.sqrt (tB / 2) * g * u j) ^ 2
        ≤ ∏ j : Fin N, Real.exp (-(tB / 2) * g ^ 2 * u j ^ 2) :=
          Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun j _ => hfactor j
      _ = Real.exp (-(tB / 2) * g ^ 2 * ∑ j : Fin N, u j ^ 2) := by
          rw [← Real.exp_sum, Finset.mul_sum]
      _ ≤ Real.exp (-(tB / 2) * g ^ 2) :=
          Real.exp_le_exp.mpr (by nlinarith [mul_nonneg htB.le (sq_nonneg g)])
  · have hprod1 : (∏ j : Fin N, Real.cos (Real.sqrt (tB / 2) * g * u j) ^ 2) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => sq_nonneg _) fun _ _ => Real.cos_sq_le_one _
    rw [Set.indicator_of_mem hg]
    linarith [Real.exp_pos (-(tB / 2) * g ^ 2)]

/-- **Case B Worst-Case Row MGF Bound**: when `1 ≤ ∑ j, u j ^ 2` and all coordinates satisfy
`|u j| ≤ δ`, `E[exp (-tB ⟨π, u⟩²)] ≤ (√(1 + tB))⁻¹ + 2 exp (-π² / (4 δ² tB))`. -/
theorem jl_row_mgf_le_of_forall_le {N : ℕ} {δ tB : ℝ} (hδ : 0 < δ) (htB : 0 < tB)
    (u : Fin N → ℝ) (hu : 1 ≤ ∑ j : Fin N, u j ^ 2) (hall : ∀ j : Fin N, |u j| ≤ δ) :
    ∫ π, Real.exp (-tB * (∑ j, (π j : ℝ) * u j) ^ 2) ∂(jlRowPMF N).toMeasure ≤
      (Real.sqrt (1 + tB))⁻¹ + 2 * Real.exp (-(Real.pi ^ 2) / (4 * δ ^ 2 * tB)) := by
  rw [jl_row_mgf_eq_gaussian_prod_cos_sq u htB.le]
  let G₀ : ℝ := Real.pi / (δ * Real.sqrt (2 * tB))
  have hG₀ : 0 < G₀ := by positivity
  let S : Set ℝ := Set.Icc (-G₀) G₀
  have hc : -(tB / 2) * ((1 : ℝ≥0) : ℝ) < 1 / 2 := by
    rw [NNReal.coe_one, mul_one]
    linarith
  have hint_exp : Integrable (fun g => Real.exp (-(tB / 2) * g ^ 2)) (gaussianReal 0 1) :=
    integrable_exp_mul_sq_gaussianReal hc
  have hint_ind : Integrable (Sᶜ.indicator (fun _ => (1 : ℝ))) (gaussianReal 0 1) :=
    (integrableOn_const (C := (1 : ℝ))).integrable_indicator measurableSet_Icc.compl
  have htail : ∫ g, Sᶜ.indicator (fun _ => (1 : ℝ)) g ∂(gaussianReal 0 1) ≤
      2 * Real.exp (-(Real.pi ^ 2) / (4 * δ ^ 2 * tB)) := by
    rw [integral_indicator measurableSet_Icc.compl, setIntegral_const, smul_eq_mul, mul_one]
    have hsubG : HasSubgaussianMGF (fun g : ℝ => g) 1 (gaussianReal 0 1) :=
      ⟨integrable_exp_mul_gaussianReal, fun t => by simp [mgf_fun_id_gaussianReal]⟩
    have hsub : Sᶜ ⊆ {g : ℝ | G₀ ≤ |g|} := fun g hg => by
      simp only [S, Set.mem_compl_iff, Set.mem_Icc, ← abs_le, not_le] at hg
      exact hg.le
    refine (measureReal_mono hsub).trans ((hsubG.measure_abs_ge_le hG₀.le).trans_eq ?_)
    congr 2
    dsimp only [G₀]
    rw [div_pow, mul_pow, Real.sq_sqrt (by linarith), NNReal.coe_one]
    ring
  calc ∫ g, (∏ j : Fin N, Real.cos (Real.sqrt (tB / 2) * g * u j) ^ 2) ∂(gaussianReal 0 1)
      ≤ ∫ g, (Real.exp (-(tB / 2) * g ^ 2) + Sᶜ.indicator (fun _ => (1 : ℝ)) g)
          ∂(gaussianReal 0 1) :=
        integral_mono (integrable_prod_cos_sq_gaussianReal u tB) (hint_exp.add hint_ind)
          (jl_row_mgf_caseB_pointwise hδ htB u hu hall)
    _ = ∫ g, Real.exp (-(tB / 2) * g ^ 2) ∂(gaussianReal 0 1) +
          ∫ g, Sᶜ.indicator (fun _ => (1 : ℝ)) g ∂(gaussianReal 0 1) :=
        integral_add hint_exp hint_ind
    _ ≤ (Real.sqrt (1 + tB))⁻¹ + 2 * Real.exp (-(Real.pi ^ 2) / (4 * δ ^ 2 * tB)) := by
        rw [integral_exp_mul_sq_gaussianReal hc, NNReal.coe_one, mul_one,
          show (1 : ℝ) - 2 * -(tB / 2) = 1 + tB by ring]
        gcongr

/-- Per-row worst-case Hubbard–Stratonovich Chernoff base factor `ρ_HS(γ, δ, tA, tB)` combining
the `‖u‖_∞ ≥ δ` and `‖u‖_∞ < δ` regimes. -/
@[expose] noncomputable def rhoHS (γ δ tA tB : ℝ) : ℝ :=
  max
    (Real.exp (tA / (2 * γ ^ 2)) * (1 / 2 + (1 / 2) * Real.exp (-tA * δ ^ 2)))
    (Real.exp (tB / (2 * γ ^ 2)) *
      ((Real.sqrt (1 + tB))⁻¹ + 2 * Real.exp (-(Real.pi ^ 2) / (4 * δ ^ 2 * tB))))

/-- Pointwise exponential Markov inequality inside `jl_integer_markov_bound`. -/
private theorem jl_integer_markov_pointwise {m N : ℕ} {γ B_target B_p norm2 t : ℝ}
    (ht : 0 ≤ t) (s : Fin N → ℤ)
    (hs : B_target ^ 2 ≤ ∑ j : Fin N, (s j : ℝ) ^ 2)
    (hnorm2_pos : 0 < norm2) (hnorm2_sq : norm2 ^ 2 = ∑ j : Fin N, (s j : ℝ) ^ 2)
    (hBp_sq : B_p ^ 2 = (m : ℝ) / (2 * γ ^ 2) * B_target ^ 2)
    (Ω : Fin m → Fin N → Bool × Bool) :
    (if (fun Ω' i j => cbd1OfBoolPair (Ω' i j)) Ω ∈
        {M : Fin m → Fin N → ℤ | ∑ i : Fin m, (∑ j : Fin N, (M i j : ℝ) * (s j : ℝ)) ^ 2 ≤ B_p ^ 2}
      then (1 : ℝ) else 0) ≤
      Real.exp (t * (m : ℝ) / (2 * γ ^ 2)) *
        ∏ i : Fin m,
          Real.exp (-t * (∑ j, (cbd1OfBoolPair (Ω i j) : ℝ) * ((s j : ℝ) / norm2)) ^ 2) := by
  classical
  split_ifs with hΩ
  · simp only [Set.mem_ofPred_eq] at hΩ
    have hnormSq : 0 < ∑ j : Fin N, (s j : ℝ) ^ 2 := hnorm2_sq ▸ sq_pos_of_pos hnorm2_pos
    have hscale :
        ∑ i : Fin m, (∑ j, (cbd1OfBoolPair (Ω i j) : ℝ) * (s j : ℝ)) ^ 2 =
          (∑ j : Fin N, (s j : ℝ) ^ 2) *
            ∑ i : Fin m, (∑ j, (cbd1OfBoolPair (Ω i j) : ℝ) * ((s j : ℝ) / norm2)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hnorm2_sq, ← mul_pow, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp
    have hu_sum :
        ∑ i : Fin m, (∑ j, (cbd1OfBoolPair (Ω i j) : ℝ) * ((s j : ℝ) / norm2)) ^ 2 ≤
          (m : ℝ) / (2 * γ ^ 2) := by
      refine le_of_mul_le_mul_left ?_ hnormSq
      rw [← hscale]
      calc ∑ i : Fin m, (∑ j, (cbd1OfBoolPair (Ω i j) : ℝ) * (s j : ℝ)) ^ 2
          ≤ (m : ℝ) / (2 * γ ^ 2) * B_target ^ 2 := hBp_sq ▸ hΩ
        _ ≤ (m : ℝ) / (2 * γ ^ 2) * ∑ j : Fin N, (s j : ℝ) ^ 2 := by gcongr
        _ = _ := mul_comm _ _
    rw [← Real.exp_sum, ← Real.exp_add, Real.one_le_exp_iff, ← Finset.mul_sum]
    have hmul : t * ∑ i : Fin m, (∑ j, (cbd1OfBoolPair (Ω i j) : ℝ) * ((s j : ℝ) / norm2)) ^ 2 ≤
        t * ((m : ℝ) / (2 * γ ^ 2)) := by gcongr
    linarith [show t * (m : ℝ) / (2 * γ ^ 2) = t * ((m : ℝ) / (2 * γ ^ 2)) by ring]
  · positivity

/-- Product Chernoff Markov step factorized across `m` independent rows of `jlMatrixPMF m N`. -/
private theorem jl_integer_markov_bound {m N : ℕ} {γ B_target : ℝ} (hB : 0 < B_target)
    (s : Fin N → ℤ) (hs : B_target ^ 2 ≤ ∑ j : Fin N, (s j : ℝ) ^ 2)
    (t : ℝ) (ht : 0 ≤ t) :
    let B_p := Real.sqrt (m / 2) * B_target / γ
    let norm2 := Real.sqrt (∑ j : Fin N, (s j : ℝ) ^ 2)
    let u : Fin N → ℝ := fun j => (s j : ℝ) / norm2
    ((jlMatrixPMF m N).toOuterMeasure
      {M | ∑ i : Fin m, (∑ j : Fin N, (M i j : ℝ) * (s j : ℝ)) ^ 2 ≤ B_p ^ 2}).toReal ≤
      (Real.exp (t / (2 * γ ^ 2)) *
        ∫ π, Real.exp (-t * (∑ j, (π j : ℝ) * u j) ^ 2) ∂(jlRowPMF N).toMeasure) ^ m := by
  intro B_p norm2 u
  have hnormSq : 0 < ∑ j : Fin N, (s j : ℝ) ^ 2 := lt_of_lt_of_le (sq_pos_of_pos hB) hs
  have hnorm2_pos : 0 < norm2 := Real.sqrt_pos.mpr hnormSq
  have hnorm2_sq : norm2 ^ 2 = ∑ j : Fin N, (s j : ℝ) ^ 2 := Real.sq_sqrt hnormSq.le
  have hBp_sq : B_p ^ 2 = (m : ℝ) / (2 * γ ^ 2) * B_target ^ 2 := by
    dsimp only [B_p]
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  classical
  rw [jlMatrixPMF, PMF.toOuterMeasure_map_apply,
    Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
  let Umat := uniformOfFintype (Fin m → Fin N → Bool × Bool)
  have hsum_le :
      ∑ Ω : Fin m → Fin N → Bool × Bool, (Umat Ω).toReal *
          (if (fun Ω' i j => cbd1OfBoolPair (Ω' i j)) Ω ∈
            {M | ∑ i : Fin m, (∑ j : Fin N, (M i j : ℝ) * (s j : ℝ)) ^ 2 ≤ B_p ^ 2}
          then (1 : ℝ) else 0) ≤
        Real.exp (t * (m : ℝ) / (2 * γ ^ 2)) *
          ∑ Ω : Fin m → Fin N → Bool × Bool,
            (Umat Ω).toReal * ∏ i : Fin m,
              Real.exp (-t * (∑ j, (cbd1OfBoolPair (Ω i j) : ℝ) * u j) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun Ω _ => ?_
    have hpt := jl_integer_markov_pointwise ht s hs hnorm2_pos hnorm2_sq hBp_sq Ω
    dsimp only [u]
    exact (mul_le_mul_of_nonneg_left hpt ENNReal.toReal_nonneg).trans_eq (by ring)
  have hfactor :
      ∑ Ω : Fin m → Fin N → Bool × Bool,
          (Umat Ω).toReal * ∏ i : Fin m,
            Real.exp (-t * (∑ j, (cbd1OfBoolPair (Ω i j) : ℝ) * u j) ^ 2) =
        (∫ π, Real.exp (-t * (∑ j, (π j : ℝ) * u j) ^ 2) ∂(jlRowPMF N).toMeasure) ^ m := by
    rw [jlRowPMF_integral_eq _ (integrable_exp_neg_mul_sq_jlRow u ht)]
    have hU_apply (Ω : Fin m → Fin N → Bool × Bool) : (Umat Ω).toReal = ((4 : ℝ) ^ N)⁻¹ ^ m := by
      simp only [Umat, uniformOfFintype_apply, Fintype.card_fun, Fintype.card_prod,
        Fintype.card_bool, Fintype.card_fin, Nat.reduceMul]
      ennreal_to_real
      rw [inv_pow]
      norm_cast
    simp_rw [hU_apply, ← Finset.mul_sum]
    rw [← Fintype.prod_sum fun (_ : Fin m) (ω : Fin N → Bool × Bool) =>
        Real.exp (-t * (∑ j, (cbd1OfBoolPair (ω j) : ℝ) * u j) ^ 2),
      Finset.prod_const, Finset.card_fin, mul_pow]
  have hexp_pow : Real.exp (t * (m : ℝ) / (2 * γ ^ 2)) = (Real.exp (t / (2 * γ ^ 2))) ^ m := by
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  exact hsum_le.trans_eq (by rw [hfactor, hexp_pow, mul_pow])

/-- **Case 2 (Exact Integer Worst-Case JL Lower-Tail)**:
For every `s : Fin N → ℤ` with `B_target ^ 2 ≤ ∑ j, (s j : ℝ) ^ 2` (`B_target > 0`) and
`B_p = √(m / 2) * B_target / γ`:
`Pr_M[ ∑ i, ⟨m_i, s⟩^2 ≤ B_p^2 ] ≤ rhoHS γ δ tA tB ^ m`. -/
theorem jl_integer_worst_case_lower_tail {m N : ℕ} {γ δ tA tB B_target : ℝ}
    (hδ : 0 < δ) (htA : 0 < tA) (htB : 0 < tB) (hB : 0 < B_target)
    (s : Fin N → ℤ) (hs : B_target ^ 2 ≤ ∑ j : Fin N, (s j : ℝ) ^ 2) :
    let B_p := Real.sqrt (m / 2) * B_target / γ
    ((jlMatrixPMF m N).toOuterMeasure
      {M | ∑ i : Fin m, (∑ j : Fin N, (M i j : ℝ) * (s j : ℝ)) ^ 2 ≤ B_p ^ 2}).toReal ≤
      rhoHS γ δ tA tB ^ m := by
  intro B_p
  set normSq : ℝ := ∑ j : Fin N, (s j : ℝ) ^ 2
  have hnormSq : 0 < normSq := lt_of_lt_of_le (sq_pos_of_pos hB) hs
  let u : Fin N → ℝ := fun j => (s j : ℝ) / Real.sqrt normSq
  have hu : ∑ j : Fin N, u j ^ 2 = 1 := by
    simp only [u, div_pow, ← Finset.sum_div, Real.sq_sqrt hnormSq.le]
    exact div_self hnormSq.ne'
  by_cases h_large : ∃ j_star : Fin N, δ ≤ |u j_star|
  · refine (jl_integer_markov_bound hB s hs tA htA.le).trans ?_
    gcongr
    exact (mul_le_mul_of_nonneg_left (jl_row_mgf_le_of_exists_ge htA.le u h_large hδ.le)
      (by positivity)).trans (le_max_left _ _)
  · push Not at h_large
    refine (jl_integer_markov_bound hB s hs tB htB.le).trans ?_
    gcongr
    exact (mul_le_mul_of_nonneg_left
      (jl_row_mgf_le_of_forall_le hδ htB u hu.ge fun j => (h_large j).le)
      (by positivity)).trans (le_max_right _ _)

/-! ### 3. Headline Worst-Case Modular JL Theorem and `m = 512, γ = 5/2` Instantiation -/

/-- **Headline Worst-Case Modular JL Lower-Tail Theorem**:
For every centered vector `s : Fin N → ℤ` (`∀ j, 2 * |s j| ≤ q`) with `‖s‖₂ ≥ B_target`,
if `4 * N * B₀ < q` and `B_p^2 ≤ (k + 1) * B₀^2` (where `B_p = √(m / 2) * B_target / γ`), then
`Pr_M[ ∑ i, ((∑ j, M i j * s j : ℤ) : ZMod q).valMinAbs ^ 2 ≤ B_p^2 ]` is at most
`max ((∑ j ∈ range (k + 1), C(m, j)) / 2^m) (rhoHS γ δ tA tB ^ m)`. -/
theorem modular_jl_lower_tail_all_centered {q m N k B₀ : ℕ} {γ δ tA tB B_target : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (htA : 0 < tA) (htB : 0 < tB) (hB : 0 < B_target)
    (hnowrap : 4 * N * B₀ < q)
    (hBp : (Real.sqrt (m / 2) * B_target / γ) ^ 2 ≤ ((k : ℝ) + 1) * (B₀ : ℝ) ^ 2)
    (s : Fin N → ℤ) (hs_center : ∀ j, 2 * |s j| ≤ (q : ℤ))
    (hs_norm : B_target ^ 2 ≤ ∑ j : Fin N, (s j : ℝ) ^ 2) :
    let B_p := Real.sqrt (m / 2) * B_target / γ
    ((jlMatrixPMF m N).toOuterMeasure
      {M | ∑ i : Fin m, (((∑ j, M i j * s j : ℤ) : ZMod q).valMinAbs : ℝ) ^ 2 ≤ B_p ^ 2}).toReal ≤
      max ((∑ j ∈ Finset.range (k + 1), (Nat.choose m j : ℝ)) / (2 : ℝ) ^ m)
        (rhoHS γ δ tA tB ^ m) := by
  intro B_p
  by_cases h_inf : ∃ j_star : Fin N, 2 * (B₀ : ℤ) < |s j_star|
  · obtain ⟨j_star, hj⟩ := h_inf
    exact (jl_modular_large_coord_tail s ⟨j_star, hj, hs_center j_star⟩ hBp).trans (le_max_left _ _)
  · push Not at h_inf
    have _ := hγ
    have hcase2 := jl_integer_worst_case_lower_tail (m := m) (γ := γ) hδ htA htB hB s hs_norm
    change ((jlMatrixPMF m N).toOuterMeasure _).toReal ≤ _ at hcase2
    rw [jlMatrixPMF, PMF.toOuterMeasure_map_apply] at hcase2 ⊢
    refine le_trans ?_ (hcase2.trans (le_max_right _ _))
    refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono fun Ω hΩ => ?_)
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hΩ ⊢
    refine hΩ.trans_eq' (Finset.sum_congr rfl fun i _ => ?_)
    rw [jl_no_wraparound_of_linf h_inf (fun j => abs_cbd1OfBoolPair_le_one (Ω i j)) hnowrap]
    push_cast
    rfl

/-- Shared helper converting a positive rational lower bound `Real.expLower` into an upper bound on
`Real.exp (-x)`. -/
private theorem exp_neg_le_inv_expLower {N : ℕ} {q : ℚ} {x : ℝ}
    (hq : 0 ≤ q) (hpos : (0 : ℚ) < Real.expLower N q) (hx : (q : ℝ) ≤ x) :
    Real.exp (-x) ≤ ((Real.expLower N q : ℝ))⁻¹ := by
  have hlo := Real.expLower_le_exp N hq
  have hposR : (0 : ℝ) < (Real.expLower N q : ℝ) := by exact_mod_cast hpos
  have hinv := inv_anti₀ hposR hlo
  rw [← Real.exp_neg] at hinv
  exact (Real.exp_le_exp.mpr (neg_le_neg hx)).trans hinv

/-- Fast `O(k)` Pascal-ratio accumulator returning `(∑_{j ≤ k} C(m, j), C(m, k))`. -/
private def binomPartial (m : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | k + 1 =>
    let (s, c) := binomPartial m k
    let c' := c * (m - k) / (k + 1)
    (s + c', c')

private theorem binomPartial_eq (m k : ℕ) :
    (binomPartial m k).1 = ∑ j ∈ Finset.range (k + 1), Nat.choose m j ∧
      (binomPartial m k).2 = Nat.choose m k := by
  induction k with
  | zero =>
    simp only [binomPartial, zero_add, Finset.range_one, Finset.sum_singleton,
      Nat.choose_zero_right, and_self]
  | succ k ih =>
    have hc' : (binomPartial m k).2 * (m - k) / (k + 1) = Nat.choose m (k + 1) := by
      rw [ih.2, ← Nat.choose_succ_right_eq m k]
      exact Nat.mul_div_cancel _ (Nat.succ_pos k)
    refine ⟨?_, hc'⟩
    dsimp only [binomPartial]
    rw [Finset.sum_range_succ _ (k + 1), ← ih.1, ← hc']

/-- Shared helper turning a 1-step `Real.expTaylorUpper` bound into `Real.exp x ≤ q_hi`. -/
private theorem exp_le_expTaylorUpper_one {N : ℕ} {q : ℚ} {x : ℝ}
    (hN : 1 ≤ N) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hx : x = (q : ℝ)) :
    Real.exp x ≤ (Real.expTaylorUpper N 1 q : ℝ) := by
  simpa only [hx, Nat.cast_one, one_mul] using
    Real.exp_le_expTaylorUpper (N := N) hN 1 (y := q) hq0 hq1

/-- Explicit kernel-verified bound `rhoHS (5/2) (71/100) (33/10) (11/10) ≤ 39 / 50`. -/
theorem rhoHS_5_2_le :
    rhoHS (5 / 2 : ℝ) (71 / 100 : ℝ) (33 / 10 : ℝ) (11 / 10 : ℝ) ≤ (39 / 50 : ℝ) := by
  refine max_le ?_ ?_
  · have hexp1 := exp_le_expTaylorUpper_one (N := 6) (q := 33 / 125) (by norm_num) (by norm_num)
      (by norm_num) (show (33 / 10 : ℝ) / (2 * (5 / 2 : ℝ) ^ 2) = ((33 / 125 : ℚ) : ℝ) by norm_num)
    have hexp2 : Real.exp (-(33 / 10 : ℝ) * (71 / 100 : ℝ) ^ 2) ≤
        ((Real.expLower 10 (166353 / 100000 : ℚ) : ℝ))⁻¹ := by
      simpa only [show -(33 / 10 : ℝ) * (71 / 100 : ℝ) ^ 2 = -((166353 / 100000 : ℚ) : ℝ) by
        norm_num] using exp_neg_le_inv_expLower (N := 10) (q := 166353 / 100000)
          (by norm_num) (by norm_num [Real.expLower]) le_rfl
    have h1nn : 0 ≤ (Real.expTaylorUpper 6 1 (33 / 125 : ℚ) : ℝ) :=
      (Real.exp_pos _).le.trans hexp1
    refine le_trans (b := (Real.expTaylorUpper 6 1 (33 / 125 : ℚ) : ℝ) *
        (1 / 2 + (1 / 2) * ((Real.expLower 10 (166353 / 100000 : ℚ) : ℝ))⁻¹))
      (by gcongr) (by norm_num [Real.expTaylorUpper, Real.expLower])
  · have hexp1 := exp_le_expTaylorUpper_one (N := 5) (q := 11 / 125) (by norm_num) (by norm_num)
      (by norm_num) (show (11 / 10 : ℝ) / (2 * (5 / 2 : ℝ) ^ 2) = ((11 / 125 : ℚ) : ℝ) by norm_num)
    have hsqrt : (Real.sqrt (1 + (11 / 10 : ℝ)))⁻¹ ≤ (1000 / 1449 : ℝ) :=
      (inv_anti₀ (by norm_num)
        (Real.le_sqrt_of_sq_le (x := (1449 / 1000 : ℝ)) (by norm_num))).trans_eq (by norm_num)
    have hpi : ((889 / 200 : ℚ) : ℝ) ≤ Real.pi ^ 2 / (4 * (71 / 100 : ℝ) ^ 2 * (11 / 10 : ℝ)) :=
      (show ((889 / 200 : ℚ) : ℝ) ≤ (3.14 : ℝ) ^ 2 / (4 * (71 / 100 : ℝ) ^ 2 * (11 / 10 : ℝ)) by
        norm_num).trans <| by
          gcongr
          exact Real.pi_gt_d2.le
    have hexp2 : Real.exp (-(Real.pi ^ 2) / (4 * (71 / 100 : ℝ) ^ 2 * (11 / 10 : ℝ))) ≤
        ((Real.expLower 14 (889 / 200 : ℚ) : ℝ))⁻¹ := by
      rw [neg_div]
      exact exp_neg_le_inv_expLower (N := 14) (q := 889 / 200) (by norm_num)
        (by norm_num [Real.expLower]) hpi
    have h1nn : 0 ≤ (Real.expTaylorUpper 5 1 (11 / 125 : ℚ) : ℝ) :=
      (Real.exp_pos _).le.trans hexp1
    refine le_trans (b := (Real.expTaylorUpper 5 1 (11 / 125 : ℚ) : ℝ) *
        ((1000 / 1449 : ℝ) + 2 * ((Real.expLower 14 (889 / 200 : ℚ) : ℝ))⁻¹))
      (by gcongr) (by norm_num [Real.expTaylorUpper, Real.expLower])

/-- Numerical tail bound for `m = 512, k = 40, γ = 5/2, δ = 71/100, tA = 33/10, tB = 11/10`:
both the Case 1 binomial tail and the Case 2 `rhoHS ^ 512` tail are strictly below `2^{-180}`. -/
theorem modular_jl_m512_gamma_5_2_bound_lt :
    max ((∑ j ∈ Finset.range (40 + 1), (Nat.choose 512 j : ℝ)) / (2 : ℝ) ^ 512)
      (rhoHS (5 / 2 : ℝ) (71 / 100 : ℝ) (33 / 10 : ℝ) (11 / 10 : ℝ) ^ 512) <
      1 / (2 : ℝ) ^ 180 := by
  refine max_lt ?_ ?_
  · have hnat : (binomPartial 512 40).1 * ((2 ^ 90) ^ 2) < (2 ^ 128) ^ 4 := by decide
    rw [(binomPartial_eq 512 40).1, show (40 + 1 : ℕ) = 41 by rfl] at hnat
    have hreal : (∑ j ∈ Finset.range 41, (Nat.choose 512 j : ℝ)) * (2 : ℝ) ^ 180 <
        (2 : ℝ) ^ 512 := by
      have hr : ((∑ j ∈ Finset.range 41, Nat.choose 512 j : ℕ) : ℝ) * (((2 ^ 90) ^ 2 : ℕ) : ℝ) <
          (((2 ^ 128) ^ 4 : ℕ) : ℝ) := by exact_mod_cast hnat
      simpa only [Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul] using hr
    rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
    exact hreal
  · have hrho_nn : 0 ≤ rhoHS (5 / 2 : ℝ) (71 / 100 : ℝ) (33 / 10 : ℝ) (11 / 10 : ℝ) :=
      le_trans (by positivity) (le_max_left _ _)
    have hq128 : (39 / 50 : ℝ) ^ 128 < 1 / (2 : ℝ) ^ 45 := by
      rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
      exact_mod_cast (show (39 : ℕ) ^ 128 * 2 ^ 45 < 50 ^ 128 by norm_num)
    calc rhoHS (5 / 2 : ℝ) (71 / 100 : ℝ) (33 / 10 : ℝ) (11 / 10 : ℝ) ^ 512
        ≤ (39 / 50 : ℝ) ^ 512 := by
          gcongr
          exact rhoHS_5_2_le
      _ = ((39 / 50 : ℝ) ^ 128) ^ 4 := by rw [← pow_mul]
      _ < (1 / (2 : ℝ) ^ 45) ^ 4 := by gcongr
      _ = 1 / (2 : ℝ) ^ 180 := by rw [div_pow, one_pow, ← pow_mul]

/-- **Concrete Worst-Case Modular JL Security Corollary (`m = 512, γ = 5/2`)**:
For any modulus `q`, dimension `N`, threshold `B₀` with `4 * N * B₀ < q`, and any centered
vector `s : Fin N → ℤ` with `‖s‖₂ ≥ B_target` (`B_p² ≤ 41 B₀²`), the projection lower-tail
probability is strictly below `2^{-180}`. -/
theorem modular_jl_m512_gamma_5_2_lt {q N B₀ : ℕ} {B_target : ℝ}
    (hB : 0 < B_target) (hnowrap : 4 * N * B₀ < q)
    (hBp : (Real.sqrt (512 / 2 : ℝ) * B_target / (5 / 2 : ℝ)) ^ 2 ≤ 41 * (B₀ : ℝ) ^ 2)
    (s : Fin N → ℤ) (hs_center : ∀ j, 2 * |s j| ≤ (q : ℤ))
    (hs_norm : B_target ^ 2 ≤ ∑ j : Fin N, (s j : ℝ) ^ 2) :
    let B_p := Real.sqrt (512 / 2 : ℝ) * B_target / (5 / 2 : ℝ)
    ((jlMatrixPMF 512 N).toOuterMeasure
      {M | ∑ i : Fin 512, (((∑ j, M i j * s j : ℤ) : ZMod q).valMinAbs : ℝ) ^ 2 ≤
        B_p ^ 2}).toReal < 1 / (2 : ℝ) ^ 180 := by
  intro B_p
  have hBp' : (Real.sqrt ((512 : ℕ) / 2 : ℝ) * B_target / (5 / 2 : ℝ)) ^ 2 ≤
      ((40 : ℕ) + 1 : ℝ) * (B₀ : ℝ) ^ 2 := by
    convert hBp using 2
    norm_num
  exact (modular_jl_lower_tail_all_centered (q := q) (m := 512) (N := N) (k := 40) (B₀ := B₀)
    (γ := 5 / 2) (δ := 71 / 100) (tA := 33 / 10) (tB := 11 / 10) (B_target := B_target)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hB hnowrap hBp' s hs_center
    hs_norm).trans_lt modular_jl_m512_gamma_5_2_bound_lt

-- Concrete non-vacuity witness exercising `modular_jl_m512_gamma_5_2_lt` at `N = 1, q = 401`.
private example :
    let B_p := Real.sqrt (512 / 2 : ℝ) * (50 : ℝ) / (5 / 2 : ℝ)
    ((jlMatrixPMF 512 1).toOuterMeasure
      {M | ∑ i : Fin 512, (((∑ j : Fin 1, M i j * (50 : ℤ) : ℤ) : ZMod 401).valMinAbs : ℝ) ^ 2 ≤
        B_p ^ 2}).toReal < 1 / (2 : ℝ) ^ 180 := by
  refine modular_jl_m512_gamma_5_2_lt (q := 401) (N := 1) (B₀ := 100) (B_target := 50)
    (by norm_num) (by decide) ?_ (fun _ => 50) (fun _ => by norm_num) (by norm_num)
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num

end Cslib.Probability.ModularJL
