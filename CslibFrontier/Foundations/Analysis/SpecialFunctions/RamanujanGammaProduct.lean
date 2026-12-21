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
    rw [Finset.prod_Icc_succ_top (Nat.succ_pos k), ih, Nat.factorial_succ, Nat.cast_mul, mul_comm]

private lemma gamma_mul_gamma_conj_rec (k : ℕ) (x : ℂ) (hx0 : x ≠ 0)
    (hx : ∀ j ∈ Finset.Icc 1 k, (j : ℂ) ^ 2 + x ^ 2 ≠ 0) :
    Complex.Gamma (k + 1 + I * x) * Complex.Gamma (k + 1 - I * x) =
      (∏ j ∈ Finset.Icc 1 k, ((j : ℂ) ^ 2 + x ^ 2)) *
        (I * x * Complex.Gamma (I * x) * Complex.Gamma (1 - I * x)) := by
  induction k with
  | zero =>
    simp [add_comm (1 : ℂ), Complex.Gamma_add_one _ (mul_ne_zero I_ne_zero hx0)]
  | succ k ih =>
    have hfac : ((k + 1 : ℂ) + I * x) * ((k + 1 : ℂ) - I * x) = ((k + 1 : ℕ) : ℂ) ^ 2 + x ^ 2 := by
      push_cast
      linear_combination -x ^ 2 * I_sq
    have ⟨h1, h2⟩ := mul_ne_zero_iff.mp <|
      hfac.trans_ne (hx (k + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos k, le_rfl⟩))
    have ihk := ih fun j hj => hx j (Finset.Icc_subset_Icc_right (Nat.le_succ k) hj)
    rw [Nat.cast_succ, show (k : ℂ) + 1 + 1 + I * x = ((k : ℂ) + 1 + I * x) + 1 by ring,
      show (k : ℂ) + 1 + 1 - I * x = ((k : ℂ) + 1 - I * x) + 1 by ring,
      Complex.Gamma_add_one _ h1, Complex.Gamma_add_one _ h2,
      Finset.prod_Icc_succ_top (Nat.succ_pos k)]
    linear_combination (Complex.Gamma (k + 1 + I * x) * Complex.Gamma (k + 1 - I * x)) * hfac +
      (((k + 1 : ℕ) : ℂ) ^ 2 + x ^ 2) * ihk

/-- Ramanujan's Gamma product identity for any `k : ℕ` and `x ∈ ℂ` away from
`{0, ±i, ±2i, ..., ±ki}`. -/
theorem ramanujan_gamma_prod (k : ℕ) (x : ℂ) (hx0 : x ≠ 0)
    (hx : ∀ j ∈ Finset.Icc 1 k, (j : ℂ) ^ 2 + x ^ 2 ≠ 0) :
    Complex.Gamma (k + 1) ^ 2 /
        (Complex.Gamma (k + I * x + 1) * Complex.Gamma (k - I * x + 1)) =
      Complex.sinh (π * x) / (π * x) *
        ∏ j ∈ Finset.Icc 1 k, (1 + x ^ 2 / (j : ℂ) ^ 2)⁻¹ := by
  have hrefl : Complex.Gamma (I * x) * Complex.Gamma (1 - I * x) =
      (π : ℂ) / (Complex.sinh (π * x) * I) := by
    rw [Complex.Gamma_mul_Gamma_one_sub (I * x),
      show (π : ℂ) * (I * x) = ((π : ℂ) * x) * I by ring, Complex.sin_mul_I]
  have hprod_split : ∏ j ∈ Finset.Icc 1 k, ((j : ℂ) ^ 2 + x ^ 2) =
      (k.factorial : ℂ) ^ 2 * ∏ j ∈ Finset.Icc 1 k, (1 + x ^ 2 / (j : ℂ) ^ 2) := by
    rw [← prod_Icc_natCast_eq_factorial, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj0 : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hj).1; omega)
    field_simp
  have ⟨hfac_ne, hprod_ne⟩ := mul_ne_zero_iff.mp (hprod_split ▸ Finset.prod_ne_zero_iff.mpr hx)
  rw [show Complex.Gamma (k + I * x + 1) * Complex.Gamma (k - I * x + 1) =
        Complex.Gamma (k + 1 + I * x) * Complex.Gamma (k + 1 - I * x) by ring_nf,
    gamma_mul_gamma_conj_rec k x hx0 hx, mul_assoc (I * x), hrefl, Complex.Gamma_nat_eq_factorial,
    hprod_split]
  by_cases hsinh : Complex.sinh (π * x) = 0
  · simp [hsinh]
  · rw [Finset.prod_inv_distrib]
    field_simp [hfac_ne, hprod_ne, hsinh, I_ne_zero,
      Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, hx0]

private lemma ramanujan_sinh_div_pos {x : ℝ} (hx : x ≠ 0) :
    0 < Real.sinh (π * x) / (π * x) := by
  rcases lt_or_gt_of_ne hx with h | h
  · exact div_pos_of_neg_of_neg (Real.sinh_neg_iff.mpr (mul_neg_of_pos_of_neg Real.pi_pos h))
      (mul_neg_of_pos_of_neg Real.pi_pos h)
  · exact div_pos (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos h)) (mul_pos Real.pi_pos h)

/-- Real specialization of Ramanujan's Gamma product identity for `x : ℝ`, `x ≠ 0`. -/
theorem ramanujan_gamma_prod_real_eq_complex (k : ℕ) {x : ℝ} (hx : x ≠ 0) :
    Complex.Gamma (k + 1) ^ 2 /
        (Complex.Gamma (k + I * x + 1) * Complex.Gamma (k - I * x + 1)) =
      ((Real.sinh (π * x) / (π * x) *
        ∏ j ∈ Finset.Icc 1 k, (1 + x ^ 2 / (j : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
  rw [ramanujan_gamma_prod k x (Complex.ofReal_ne_zero.mpr hx) fun j hj => by
    have : (0 : ℝ) < j := Nat.cast_pos.mpr (Finset.mem_Icc.mp hj).1
    exact_mod_cast (by positivity : (0 : ℝ) < (j : ℝ) ^ 2 + x ^ 2).ne']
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
  exact ⟨rfl, mul_pos (ramanujan_sinh_div_pos hx) (Finset.prod_pos fun _ _ => by positivity)⟩

/-- The partial products in Ramanujan's Gamma identity decrease monotonically in `k`. -/
theorem ramanujan_prod_antitone {x : ℝ} (hx : x ≠ 0) :
    Antitone (fun k : ℕ => Real.sinh (π * x) / (π * x) *
      ∏ j ∈ Finset.Icc 1 k, (1 + x ^ 2 / (j : ℝ) ^ 2)⁻¹) := by
  refine antitone_nat_of_succ_le fun k => ?_
  rw [Finset.prod_Icc_succ_top (Nat.succ_pos k), ← mul_assoc]
  exact mul_le_of_le_one_right
    (mul_nonneg (ramanujan_sinh_div_pos hx).le (Finset.prod_nonneg fun _ _ => by positivity))
    (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity)))

/-- For every nonzero real `x`, the Ramanujan Gamma partial products converge to `1`. -/
theorem tendsto_ramanujan_prod_one {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun k : ℕ => Real.sinh (π * x) / (π * x) *
        ∏ j ∈ Finset.Icc 1 k, (1 + x ^ 2 / (j : ℝ) ^ 2)⁻¹)
      atTop (𝓝 1) := by
  have hC : Tendsto (fun k : ℕ =>
      ((π * x * ∏ j ∈ Finset.Icc 1 k, (1 + x ^ 2 / (j : ℝ) ^ 2) : ℝ) : ℂ) * I)
      atTop (𝓝 (((Real.sinh (π * x) : ℝ) : ℂ) * I)) := by
    rw [Complex.ofReal_sinh, ← Complex.sin_mul_I,
      show ((π * x : ℝ) : ℂ) * I = π * (I * x) by push_cast; ring]
    refine (Complex.tendsto_euler_sin_prod (I * x)).congr fun k => ?_
    rw [show Finset.Icc 1 k = Finset.Ico 1 (k + 1) from rfl,
      Finset.prod_Ico_eq_prod_range (fun j : ℕ => 1 + x ^ 2 / (j : ℝ) ^ 2), Nat.add_sub_cancel]
    push_cast
    rw [show (π : ℂ) * (I * x) = (π : ℂ) * x * I by ring, mul_right_comm]
    refine congrArg (fun p => (π : ℂ) * x * p * I) (Finset.prod_congr rfl fun j _ => ?_)
    rw [add_comm (1 : ℂ) (j : ℂ)]
    linear_combination -(x : ℂ) ^ 2 / ((j : ℂ) + 1) ^ 2 * I_sq
  have hR : Tendsto (fun k : ℕ => π * x * ∏ j ∈ Finset.Icc 1 k, (1 + x ^ 2 / (j : ℝ) ^ 2))
      atTop (𝓝 (Real.sinh (π * x))) := by
    simpa only [Function.comp_def, Complex.ofReal_re] using
      (Complex.continuous_re.tendsto _).comp
        ((tendsto_mul_iff_of_ne_zero tendsto_const_nhds I_ne_zero).mp hC)
  have hsinh0 : Real.sinh (π * x) ≠ 0 := Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hx)
  refine (mul_inv_cancel₀ hsinh0 ▸ (hR.inv₀ hsinh0).const_mul (Real.sinh (π * x))).congr fun k => ?_
  rw [Finset.prod_inv_distrib]
  field_simp [Real.pi_ne_zero, hx]

end Cslib.Analysis.SpecialFunctions
