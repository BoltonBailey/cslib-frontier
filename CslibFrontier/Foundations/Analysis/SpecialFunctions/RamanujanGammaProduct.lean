/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd

/-!
# Ramanujan's Gamma Product Identity

For every $k \in \mathbb{N}$ and $x \in \mathbb{C} \setminus \{0, \pm i, \pm 2i, \dots, \pm ki\}$,
$$
\frac{\Gamma(k+1)^2}{\Gamma(k + ix + 1)\,\Gamma(k - ix + 1)}
= \frac{\sinh(\pi x)}{\pi x} \prod_{j=1}^{k} \left(1 + \frac{x^2}{j^2}\right)^{-1}.
$$
For real $x \neq 0$, the right-hand side is strictly positive, antitone in $k$, and converges to
$1$ as $k \to \infty$ via Euler's infinite sine product.

## Main declarations

* `Cslib.Analysis.SpecialFunctions.ramanujan_gamma_prod`: complex identity.
* `Cslib.Analysis.SpecialFunctions.ramanujan_gamma_prod_real_eq_complex`:
  complex-valued real specialization for nonzero real $x$.
* `Cslib.Analysis.SpecialFunctions.ramanujan_gamma_prod_real`: real part and
  strict positivity for nonzero real $x$.
* `Cslib.Analysis.SpecialFunctions.ramanujan_prod_antitone`: antitonicity in
  the truncation index $k$.
* `Cslib.Analysis.SpecialFunctions.tendsto_ramanujan_prod_one`: convergence to
  $1$ as $k \to \infty$.

## Provenance and Scope

The finite `k`-factor Gamma product identity is obtained by applying the Gamma recurrence
`Γ(z + 1) = z Γ(z)` (DLMF 5.5.1) `k` times to the reflection identity (DLMF 5.5.3), which
explains the denominator exclusions at `x = 0` and `x = ± i, ..., ± k i`. The real
specialization, antitonicity, and `k → ∞` limit at nonzero real inputs connect this finite
product to the infinite hyperbolic-sine product (DLMF 4.36.1).
-/

public section

namespace Cslib.Analysis.SpecialFunctions

open scoped BigOperators Real Topology
open Complex Filter

private lemma prod_Icc_natCast_eq_factorial (k : ℕ) :
    ∏ j ∈ Finset.Icc 1 k, (j : ℂ) = (k.factorial : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_pos k), ih, Nat.factorial_succ, Nat.cast_mul]
    ring

private lemma gamma_mul_gamma_conj_rec (k : ℕ) (x : ℂ) (hx0 : x ≠ 0)
    (hx : ∀ j ∈ Finset.Icc 1 k, (j : ℂ) ^ 2 + x ^ 2 ≠ 0) :
    Complex.Gamma (k + 1 + I * x) * Complex.Gamma (k + 1 - I * x) =
      (∏ j ∈ Finset.Icc 1 k, ((j : ℂ) ^ 2 + x ^ 2)) *
        (I * x * Complex.Gamma (I * x) * Complex.Gamma (1 - I * x)) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, zero_add, show Finset.Icc 1 0 = ∅ from by decide,
      Finset.prod_empty, one_mul]
    have hix : I * x ≠ 0 := mul_ne_zero I_ne_zero hx0
    rw [show (1 : ℂ) + I * x = I * x + 1 by ring, Complex.Gamma_add_one (I * x) hix]
  | succ k ih =>
    have hmem : k + 1 ∈ Finset.Icc 1 (k + 1) := Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 k, le_rfl⟩
    have hne : ((k + 1 : ℕ) : ℂ) ^ 2 + x ^ 2 ≠ 0 := hx (k + 1) hmem
    have hfac : ((k + 1 : ℂ) + I * x) * ((k + 1 : ℂ) - I * x) =
        ((k + 1 : ℕ) : ℂ) ^ 2 + x ^ 2 := by
      push_cast
      ring_nf
      rw [I_sq]
      ring
    have h1 : (k + 1 : ℂ) + I * x ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hfac
      exact hne hfac.symm
    have h2 : (k + 1 : ℂ) - I * x ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hfac
      exact hne hfac.symm
    have hk : ∀ j ∈ Finset.Icc 1 k, (j : ℂ) ^ 2 + x ^ 2 ≠ 0 :=
      fun j hj => hx j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
        (Finset.mem_Icc.mp hj).2.trans (Nat.le_succ k)⟩)
    rw [Nat.cast_succ]
    rw [show (k : ℂ) + 1 + 1 + I * x = ((k : ℂ) + 1 + I * x) + 1 by ring,
      show (k : ℂ) + 1 + 1 - I * x = ((k : ℂ) + 1 - I * x) + 1 by ring,
      Complex.Gamma_add_one _ h1, Complex.Gamma_add_one _ h2]
    have ihk := ih hk
    rw [Finset.prod_Icc_succ_top (Nat.succ_pos k)]
    calc (((k : ℂ) + 1 + I * x) * Complex.Gamma (↑k + 1 + I * x)) *
          (((k : ℂ) + 1 - I * x) * Complex.Gamma (↑k + 1 - I * x))
        = (((k : ℂ) + 1 + I * x) * ((k : ℂ) + 1 - I * x)) *
            (Complex.Gamma (↑k + 1 + I * x) * Complex.Gamma (↑k + 1 - I * x)) := by ring
      _ = ((↑(k + 1) : ℂ) ^ 2 + x ^ 2) *
            ((∏ j ∈ Finset.Icc 1 k, ((j : ℂ) ^ 2 + x ^ 2)) *
              (I * x * Complex.Gamma (I * x) * Complex.Gamma (1 - I * x))) := by
            rw [hfac, ihk]
      _ = _ := by ring

/-- Ramanujan's Gamma product identity for any `k : ℕ` and `x ∈ ℂ` away from
`{0, ±i, ±2i, ..., ±ki}`. -/
theorem ramanujan_gamma_prod (k : ℕ) (x : ℂ) (hx0 : x ≠ 0)
    (hx : ∀ j ∈ Finset.Icc 1 k, (j : ℂ) ^ 2 + x ^ 2 ≠ 0) :
    Complex.Gamma (k + 1) ^ 2 /
        (Complex.Gamma (k + I * x + 1) * Complex.Gamma (k - I * x + 1)) =
      Complex.sinh (π * x) / (π * x) *
        ∏ j ∈ Finset.Icc 1 k, (1 + x ^ 2 / (j : ℂ) ^ 2)⁻¹ := by
  have hrec := gamma_mul_gamma_conj_rec k x hx0 hx
  have hrefl : Complex.Gamma (I * x) * Complex.Gamma (1 - I * x) =
      (π : ℂ) / (Complex.sinh (π * x) * I) := by
    rw [Complex.Gamma_mul_Gamma_one_sub (I * x)]
    have harg : (π : ℂ) * (I * x) = ((π : ℂ) * x) * I := by ring
    rw [harg, Complex.sin_mul_I]
  have hgk : Complex.Gamma (k + 1) = (k.factorial : ℂ) := by
    simpa [Nat.cast_add] using Complex.Gamma_nat_eq_factorial k
  have hfac_prod : (k.factorial : ℂ) ^ 2 = ∏ j ∈ Finset.Icc 1 k, (j : ℂ) ^ 2 := by
    rw [← prod_Icc_natCast_eq_factorial k, Finset.prod_pow]
  have hprod_split :
      (∏ j ∈ Finset.Icc 1 k, ((j : ℂ) ^ 2 + x ^ 2)) =
        (∏ j ∈ Finset.Icc 1 k, (j : ℂ) ^ 2) *
          ∏ j ∈ Finset.Icc 1 k, (1 + x ^ 2 / (j : ℂ) ^ 2) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj0 : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hj).1; omega)
    field_simp
  have hprod_ne : ∏ j ∈ Finset.Icc 1 k, (1 + x ^ 2 / (j : ℂ) ^ 2) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    have hj0 : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hj).1; omega)
    have hne := hx j hj
    intro h0
    apply hne
    have hmul : (1 + x ^ 2 / (j : ℂ) ^ 2) * (j : ℂ) ^ 2 = 0 := by rw [h0, zero_mul]
    field_simp at hmul
    exact hmul
  have hk_ne : (k.factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hfac_ne : (k.factorial : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hk_ne
  have hden1 : Complex.Gamma (k + I * x + 1) * Complex.Gamma (k - I * x + 1) =
      Complex.Gamma (k + 1 + I * x) * Complex.Gamma (k + 1 - I * x) := by ring_nf
  rw [hden1, hrec, mul_assoc (I * x), hrefl, hgk, hprod_split, ← hfac_prod]
  by_cases hsinh : Complex.sinh (π * x) = 0
  · simp [hsinh]
  · have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hix_simp : I * x * ((π : ℂ) / (Complex.sinh (π * x) * I)) =
        (π * x) / Complex.sinh (π * x) := by
      field_simp [hsinh, I_ne_zero]
    rw [hix_simp, Finset.prod_inv_distrib]
    field_simp [hk_ne, hfac_ne, hprod_ne, hsinh, hpi, hx0]

private lemma ramanujan_sinh_div_pos {x : ℝ} (hx : x ≠ 0) :
    0 < Real.sinh (π * x) / (π * x) := by
  rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
  · have hmul : π * x < 0 := mul_neg_of_pos_of_neg Real.pi_pos hx_neg
    exact div_pos_of_neg_of_neg (Real.sinh_neg_iff.mpr hmul) hmul
  · have hmul : 0 < π * x := mul_pos Real.pi_pos hx_pos
    exact div_pos (Real.sinh_pos_iff.mpr hmul) hmul

/-- Real specialization of Ramanujan's Gamma product identity for `x : ℝ`, `x ≠ 0`. -/
theorem ramanujan_gamma_prod_real_eq_complex (k : ℕ) {x : ℝ} (hx : x ≠ 0) :
    Complex.Gamma (k + 1) ^ 2 /
        (Complex.Gamma (k + I * x + 1) * Complex.Gamma (k - I * x + 1)) =
      ((Real.sinh (π * x) / (π * x) *
        ∏ j ∈ Finset.Icc 1 k, (1 + x ^ 2 / (j : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have hsq : ∀ j ∈ Finset.Icc 1 k, (j : ℂ) ^ 2 + (x : ℂ) ^ 2 ≠ 0 := by
    intro j hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hj).1
    exact_mod_cast (by positivity : (0 : ℝ) < (j : ℝ) ^ 2 + x ^ 2).ne'
  rw [ramanujan_gamma_prod k x hxC hsq]
  push_cast
  rfl

/-- Real part and strict positivity of Ramanujan's Gamma product for nonzero real `x`. -/
theorem ramanujan_gamma_prod_real (k : ℕ) {x : ℝ} (hx : x ≠ 0) :
    ((Complex.Gamma (k + 1) ^ 2 /
        (Complex.Gamma (k + I * x + 1) * Complex.Gamma (k - I * x + 1)))).re =
      Real.sinh (π * x) / (π * x) *
        ∏ j ∈ Finset.Icc 1 k, (1 + x ^ 2 / (j : ℝ) ^ 2)⁻¹ ∧
    0 < Real.sinh (π * x) / (π * x) *
        ∏ j ∈ Finset.Icc 1 k, (1 + x ^ 2 / (j : ℝ) ^ 2)⁻¹ := by
  rw [ramanujan_gamma_prod_real_eq_complex k hx, Complex.ofReal_re]
  refine ⟨rfl, ?_⟩
  have hprod_pos : 0 < ∏ j ∈ Finset.Icc 1 k, (1 + x ^ 2 / (j : ℝ) ^ 2)⁻¹ :=
    Finset.prod_pos fun j _ => inv_pos.mpr (by positivity)
  exact mul_pos (ramanujan_sinh_div_pos hx) hprod_pos

/-- The partial products in Ramanujan's Gamma identity decrease monotonically in `k`. -/
theorem ramanujan_prod_antitone {x : ℝ} (hx : x ≠ 0) :
    Antitone (fun k : ℕ => Real.sinh (π * x) / (π * x) *
      ∏ j ∈ Finset.Icc 1 k, (1 + x ^ 2 / (j : ℝ) ^ 2)⁻¹) := by
  refine antitone_nat_of_succ_le fun k => ?_
  have hsinh_nonneg : 0 ≤ Real.sinh (π * x) / (π * x) :=
    (ramanujan_sinh_div_pos hx).le
  rw [Finset.prod_Icc_succ_top (Nat.succ_pos k)]
  have hprod_nonneg : 0 ≤ ∏ j ∈ Finset.Icc 1 k, (1 + x ^ 2 / (j : ℝ) ^ 2)⁻¹ :=
    Finset.prod_nonneg fun _ _ => inv_nonneg.mpr (by positivity)
  have hfac_le : (1 + x ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [div_nonneg (sq_nonneg x) (sq_nonneg ((k + 1 : ℕ) : ℝ))])
  calc Real.sinh (π * x) / (π * x) *
        ((∏ j ∈ Finset.Icc 1 k, (1 + x ^ 2 / (j : ℝ) ^ 2)⁻¹) *
          (1 + x ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2)⁻¹)
      = (Real.sinh (π * x) / (π * x) *
          ∏ j ∈ Finset.Icc 1 k, (1 + x ^ 2 / (j : ℝ) ^ 2)⁻¹) *
          (1 + x ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by ring
    _ ≤ (Real.sinh (π * x) / (π * x) *
          ∏ j ∈ Finset.Icc 1 k, (1 + x ^ 2 / (j : ℝ) ^ 2)⁻¹) * 1 :=
          mul_le_mul_of_nonneg_left hfac_le (mul_nonneg hsinh_nonneg hprod_nonneg)
    _ = _ := mul_one _

/-- For every nonzero real `x`, the Ramanujan Gamma partial products converge to `1`. -/
theorem tendsto_ramanujan_prod_one {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun k : ℕ => Real.sinh (π * x) / (π * x) *
        ∏ j ∈ Finset.Icc 1 k, (1 + x ^ 2 / (j : ℝ) ^ 2)⁻¹)
      atTop (𝓝 1) := by
  have heuler : Tendsto (fun k : ℕ =>
      (π : ℂ) * (I * x) *
        ∏ j ∈ Finset.range k, ((1 : ℂ) - (I * x) ^ 2 / ((j : ℂ) + 1) ^ 2))
      atTop (𝓝 (Complex.sin (π * (I * x)))) :=
    Complex.tendsto_euler_sin_prod (I * x)
  have hIcc_range : ∀ (k : ℕ) (f : ℕ → ℝ),
      (∏ j ∈ Finset.Icc 1 k, f j) = ∏ j ∈ Finset.range k, f (j + 1) := by
    intro k f
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_Icc_succ_top (Nat.succ_pos k), Finset.prod_range_succ, ih]
  have hrew : ∀ k : ℕ,
      (π : ℂ) * (I * x) *
        ∏ j ∈ Finset.range k, ((1 : ℂ) - (I * x) ^ 2 / ((j : ℂ) + 1) ^ 2) =
      ((π * x * ∏ j ∈ Finset.Icc 1 k, (1 + x ^ 2 / (j : ℝ) ^ 2) : ℝ) : ℂ) * I := by
    intro k
    have hprod : ∏ j ∈ Finset.range k, ((1 : ℂ) - (I * x) ^ 2 / ((j : ℂ) + 1) ^ 2) =
        ((∏ j ∈ Finset.Icc 1 k, (1 + x ^ 2 / (j : ℝ) ^ 2) : ℝ) : ℂ) := by
      rw [hIcc_range]
      push_cast
      refine Finset.prod_congr rfl fun j _ => ?_
      have hI : (I * (x : ℂ)) ^ 2 = -((x : ℂ) ^ 2) := by
        rw [mul_pow, I_sq]; ring
      rw [hI]
      ring
    rw [hprod]
    simp only [Complex.ofReal_mul]
    ring
  have hsin : Complex.sin (π * (I * x)) = ((Real.sinh (π * x) : ℝ) : ℂ) * I := by
    rw [show (π : ℂ) * (I * x) = ((π * x : ℝ) : ℂ) * I by push_cast; ring,
      Complex.sin_mul_I, Complex.ofReal_sinh]
  have hC_lim : Tendsto (fun k : ℕ =>
      ((π * x * ∏ j ∈ Finset.Icc 1 k, (1 + x ^ 2 / (j : ℝ) ^ 2) : ℝ) : ℂ))
      atTop (𝓝 ((Real.sinh (π * x) : ℝ) : ℂ)) := by
    have h1 := heuler.congr hrew
    rw [hsin] at h1
    exact (tendsto_mul_iff_of_ne_zero tendsto_const_nhds I_ne_zero).mp h1
  have hR_lim : Tendsto (fun k : ℕ =>
      π * x * ∏ j ∈ Finset.Icc 1 k, (1 + x ^ 2 / (j : ℝ) ^ 2))
      atTop (𝓝 (Real.sinh (π * x))) := by
    have hre := (Complex.continuous_re.tendsto ((Real.sinh (π * x) : ℝ) : ℂ)).comp hC_lim
    simpa only [Function.comp_def, Complex.ofReal_re] using hre
  have hsinh0 : Real.sinh (π * x) ≠ 0 :=
    Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hx)
  have hinv := hR_lim.inv₀ hsinh0
  have hmul := hinv.const_mul (Real.sinh (π * x))
  rw [mul_inv_cancel₀ hsinh0] at hmul
  refine hmul.congr fun k => ?_
  rw [Finset.prod_inv_distrib]
  field_simp [Real.pi_ne_zero, hx]

end Cslib.Analysis.SpecialFunctions
