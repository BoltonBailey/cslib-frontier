/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

import CslibFrontier.Foundations.Analysis.Complex.LandauLogDeriv
import CslibFrontier.Foundations.NumberTheory.DeLaValleePoussinPNT.EulerMaclaurin
import CslibFrontier.Foundations.NumberTheory.DirichletL.StripBounds
import CslibFrontier.Foundations.NumberTheory.DirichletL.TrigonometricPositivity
import CslibFrontier.Foundations.NumberTheory.PolyaVinogradov
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Zero-Free Region for Dirichlet `L`-Functions and Exceptional-Zero Uniqueness

This module combines trigonometric positivity (`TrigonometricPositivity`), strip convexity
bounds (`StripBounds`), Landau's local logarithmic-derivative lemma
(`Cslib.ForMathlib.Complex.LandauLogDeriv`), and the first-order Euler–Maclaurin continuation
(`DeLaValleePoussinPNT.EulerMaclaurin`) to establish classical effective zero-free regions and
exceptional-zero results for `DirichletCharacter.LFunction`.

Unlike `DeLaValleePoussinPNT.ZeroFreeRegion` (`#13863`, which proves a `(log |t|) ^ (-9)` region
together with `‖-ζ'/ζ‖` upper and `‖ζ‖` lower bounds used by `PerronContour`), this module
achieves the classical `1 - c / log (N * (|t| + 2))` zero-free width across all `N ≥ 1` and
characters `χ`, while leaving `‖ζ‖` lower bounds and sharp numerical constants such as Kadiri's
`R = 5.60` (`3 ≤ q ≤ 400000`, `[Kadiri2005LFunctions]`) open.

## Main results

* `Cslib.ForMathlib.NumberTheory.DirichletL.riemannZeta_re_neg_of_mem_Ioo_zero_one`:
  `(riemannZeta σ).re < 0` on `(0, 1)`.
* `Cslib.ForMathlib.NumberTheory.DirichletL.LFunction_conj_eq`:
  `LFunction χ (starRingEnd ℂ s) = starRingEnd ℂ (LFunction χ s)` for quadratic `χ`
  (`χ ≠ 1 ∨ s ≠ 1`).
* `Cslib.ForMathlib.NumberTheory.DirichletL.LFunction_triv_ne_zero_of_zeroFreeRegion`:
  `LFunction 1 s ≠ 0` for `s ≠ 1` with `1 - (1 / 1500000) / Real.log (|s.im| + 2) ≤ s.re`.
* `Cslib.ForMathlib.NumberTheory.DirichletL.LFunction_ne_zero_of_zeroFreeRegion`:
  `LFunction χ s ≠ 0` when `χ ^ 2 ≠ 1 ∨ s.im ≠ 0` and
  `1 - (1 / 1500000) / Real.log (N * (|s.im| + 2)) ≤ s.re`.
* `Cslib.ForMathlib.NumberTheory.DirichletL.exceptional_zero_unique_and_simple`:
  uniqueness, reality, quadraticity, and simplicity of any exceptional zero modulo `N` in
  `1 - (1 / 1500000) / Real.log (N * (|ρ.im| + 2)) ≤ ρ.re`.
* `Cslib.ForMathlib.NumberTheory.DirichletL.two_primitive_quad_exceptional_zero_free`:
  **Landau–Page theorem**, ruling out simultaneous real zeros in
  `[1 - (1 / 3000000) / Real.log (q₁ * q₂), 1)` for distinct nontrivial primitive characters
  `χ₁ mod q₁` and `χ₂ mod q₂`.
* `Cslib.ForMathlib.NumberTheory.DirichletL.norm_neg_logDeriv_LFunction_le`:
  explicit `10854000000 * (Real.log (N * (|s.im| + 2))) ^ 2` bound on `‖-deriv (LFunction χ) s /
  LFunction χ s‖` for `χ ≠ 1` in `1 - (1 / 6000000) / Real.log (N * (|s.im| + 2)) ≤ s.re` away
  from real exceptional zeros.

## References

* H. Davenport, *Multiplicative Number Theory* [Davenport2000] (topic-level background on
  classical effective zero-free regions, exceptional-zero uniqueness, Landau–Page theorem, and
  `-L'/L` bounds; full text not locally inspected).
* H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory*
  [MontgomeryVaughan2007] (topic-level background on Dirichlet `L`-function zero-free regions; full
  text not locally inspected).
* H. Kadiri, *An Explicit Zero-Free Region for the Dirichlet L-Functions* [Kadiri2005LFunctions]
  (sharp `R = 5.60` open comparison target for `3 ≤ q ≤ 400000`).
-/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Cslib.ForMathlib.NumberTheory.DirichletL

open _root_.Complex DirichletCharacter Finset Metric
open scoped BigOperators Topology ComplexConjugate

/-! ### Elementary logarithmic helpers and right-of-1 `-Re(L'/L)` bounds -/

section RightOfOneBounds

private lemma two_le_mod_mul_add (N : ℕ) [NeZero N] (t : ℝ) :
    (2 : ℝ) ≤ (N : ℝ) * (|t| + 2) := by
  have hN : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (NeZero.pos N)
  nlinarith [abs_nonneg t]

private lemma half_le_log_mod_mul_add (N : ℕ) [NeZero N] (t : ℝ) :
    (1 / 2 : ℝ) ≤ Real.log ((N : ℝ) * (|t| + 2)) := by
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [one_div, Real.log_inv] at h2
  exact (by linarith : (1 / 2 : ℝ) ≤ Real.log 2).trans
    (Real.log_le_log (by norm_num) (two_le_mod_mul_add N t))

private lemma log_mod_mul_add_le_two_mul (N : ℕ) [NeZero N] {t u : ℝ}
    (hu : |u| + 2 ≤ 2 * (|t| + 2)) :
    Real.log ((N : ℝ) * (|u| + 2)) ≤ 2 * Real.log ((N : ℝ) * (|t| + 2)) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hX := two_le_mod_mul_add N t
  have h1 : (N : ℝ) * (|u| + 2) ≤ ((N : ℝ) * (|t| + 2)) ^ 2 := by
    calc (N : ℝ) * (|u| + 2) ≤ 2 * ((N : ℝ) * (|t| + 2)) := by nlinarith
      _ ≤ ((N : ℝ) * (|t| + 2)) ^ 2 := by
        rw [sq]
        nlinarith
  calc Real.log ((N : ℝ) * (|u| + 2))
      ≤ Real.log (((N : ℝ) * (|t| + 2)) ^ 2) := Real.log_le_log (by positivity) h1
    _ = 2 * Real.log ((N : ℝ) * (|t| + 2)) := by
      rw [Real.log_pow]
      norm_num

private lemma log_div_le_mul_log {X M₀ m₀ m : ℝ} {k : ℕ}
    (hX : 2 ≤ X) (hm0 : 0 < m₀) (hm_ge : m₀ ≤ m) (hM0 : 0 < M₀) (hC : M₀ / m₀ ≤ 2 ^ k) :
    Real.log (M₀ * X ^ 2 / m) ≤ (k + 2 : ℝ) * Real.log X := by
  have hm : 0 < m := hm0.trans_le hm_ge
  have hX0 : 0 < X := by linarith
  have hdiv : M₀ * X ^ 2 / m ≤ X ^ (k + 2) := by
    calc M₀ * X ^ 2 / m = (M₀ / m) * X ^ 2 := by ring
      _ ≤ (M₀ / m₀) * X ^ 2 := by gcongr
      _ ≤ 2 ^ k * X ^ 2 := by gcongr
      _ ≤ X ^ k * X ^ 2 := by gcongr
      _ = X ^ (k + 2) := by rw [pow_add]
  calc Real.log (M₀ * X ^ 2 / m) ≤ Real.log (X ^ (k + 2)) := Real.log_le_log (by positivity) hdiv
    _ = (k + 2 : ℝ) * Real.log X := by
      rw [Real.log_pow]
      norm_num

private lemma shifted_strip_norm_le {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    (t : ℝ) {z : ℂ} (hz : z ∈ ball ((3 / 2 : ℝ) + (t : ℂ) * I) 1) :
    ‖LFunction χ z‖ ≤ 41 * ((N : ℝ) * (|t| + 2)) ^ 2 := by
  rw [mem_ball, dist_eq_norm] at hz
  have hz_re : (1 / 4 : ℝ) ≤ z.re := by
    have hre := (Complex.abs_re_le_norm (z - ((3 / 2 : ℝ) + (t : ℂ) * I))).trans_lt hz
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero] at hre
    linarith [(abs_lt.mp hre).1]
  have hNim : |z.im| + 2 ≤ 3 / 2 * (|t| + 2) := by
    have him := (Complex.abs_im_le_norm (z - ((3 / 2 : ℝ) + (t : ℂ) * I))).trans_lt hz
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at him
    have htri : |z.im| ≤ |z.im - t| + |t| := by simpa using abs_add_le (z.im - t) t
    linarith [abs_nonneg t, (abs_lt.mp him).2]
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (NeZero.pos N)
  have hsqrtN : Real.sqrt N ≤ N := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hpow_le : (Real.sqrt N * (|z.im| + 2)) ^ max (1 - z.re) 0 ≤
      3 / 2 * ((N : ℝ) * (|t| + 2)) := by
    have hbase : 1 ≤ Real.sqrt N * (|z.im| + 2) := by
      nlinarith [Real.one_le_sqrt.mpr hN1, abs_nonneg z.im]
    calc (Real.sqrt N * (|z.im| + 2)) ^ max (1 - z.re) 0
        ≤ (Real.sqrt N * (|z.im| + 2)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hbase (max_le (by linarith) zero_le_one)
      _ = Real.sqrt N * (|z.im| + 2) := Real.rpow_one _
      _ ≤ N * (3 / 2 * (|t| + 2)) := by gcongr
      _ = 3 / 2 * ((N : ℝ) * (|t| + 2)) := by ring
  have hlog_le : Real.log ((N : ℝ) * (|z.im| + 2)) ≤ 3 / 2 * ((N : ℝ) * (|t| + 2)) := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < (N : ℝ) * (|z.im| + 2))
    have h2 : (N : ℝ) * (|z.im| + 2) ≤ N * (3 / 2 * (|t| + 2)) := by gcongr
    linarith
  have hlog_nn : 0 ≤ Real.log ((N : ℝ) * (|z.im| + 2)) :=
    Real.log_nonneg (by nlinarith [abs_nonneg z.im])
  calc ‖LFunction χ z‖
      ≤ 18 * (Real.sqrt N * (|z.im| + 2)) ^ max (1 - z.re) 0 *
          Real.log ((N : ℝ) * (|z.im| + 2)) := norm_LFunction_le_strip hχ hz_re
    _ ≤ 18 * (3 / 2 * ((N : ℝ) * (|t| + 2))) * (3 / 2 * ((N : ℝ) * (|t| + 2))) := by
        gcongr
    _ ≤ 41 * ((N : ℝ) * (|t| + 2)) ^ 2 := by
        nlinarith [sq_nonneg ((N : ℝ) * (|t| + 2))]

private lemma shifted_trivChar1_norm_le (N : ℕ) [NeZero N] (t : ℝ) {z : ℂ}
    (hz : z ∈ ball ((3 / 2 : ℝ) + (t : ℂ) * I) 1) :
    ‖LFunctionTrivChar₁ N z‖ ≤ 7 * ((N : ℝ) * (|t| + 2)) ^ 2 := by
  rw [mem_ball, dist_eq_norm] at hz
  have hz_pos : (1 / 2 : ℝ) < z.re := by
    have hre := (Complex.abs_re_le_norm (z - ((3 / 2 : ℝ) + (t : ℂ) * I))).trans_lt hz
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero] at hre
    linarith [(abs_lt.mp hre).1]
  have hs0_norm : ‖((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I‖ ≤ 3 / 2 + |t| := by
    refine (norm_add_le _ _).trans_eq ?_
    simp [Complex.norm_real]
  have hs01_norm : ‖((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I - 1‖ ≤ 1 / 2 + |t| := by
    rw [show ((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I - 1 = ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I by
      push_cast
      ring]
    refine (norm_add_le _ _).trans_eq ?_
    simp [Complex.norm_real]
  have hz_norm : ‖z‖ ≤ |t| + 5 / 2 := by
    have := norm_add_le (z - ((3 / 2 : ℝ) + (t : ℂ) * I)) ((3 / 2 : ℝ) + (t : ℂ) * I)
    rw [sub_add_cancel] at this
    linarith
  have hz1_norm : ‖z - 1‖ ≤ |t| + 3 / 2 := by
    have := norm_add_le (z - ((3 / 2 : ℝ) + (t : ℂ) * I)) ((3 / 2 : ℝ) + (t : ℂ) * I - 1)
    rw [show (z - ((3 / 2 : ℝ) + (t : ℂ) * I)) + ((3 / 2 : ℝ) + (t : ℂ) * I - 1) = z - 1 by
      ring] at this
    linarith
  have hdiv : ‖z‖ / z.re ≤ 2 * |t| + 5 :=
    (div_le_div₀ (by positivity) hz_norm (by norm_num) hz_pos.le).trans_eq (by ring)
  have hbr : 1 + ‖z - 1‖ * (1 + ‖z‖ / z.re) ≤ 7 * (|t| + 2) ^ 2 := by
    have hmul : ‖z - 1‖ * (1 + ‖z‖ / z.re) ≤ (|t| + 3 / 2) * (1 + (2 * |t| + 5)) := by gcongr
    nlinarith [abs_nonneg t]
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (NeZero.pos N)
  calc ‖LFunctionTrivChar₁ N z‖
      ≤ N * (1 + ‖z - 1‖ * (1 + ‖z‖ / z.re)) :=
        norm_LFunctionTrivChar₁_le_of_re_pos N (by linarith)
    _ ≤ (N : ℝ) * (7 * (|t| + 2) ^ 2) := by gcongr
    _ ≤ (N : ℝ) * ((N : ℝ) * (7 * (|t| + 2) ^ 2)) :=
        le_mul_of_one_le_left (by positivity) hN1
    _ = 7 * ((N : ℝ) * (|t| + 2)) ^ 2 := by ring

private lemma re_neg_logDeriv_right_of_one_aux {f : ℂ → ℂ} {σ t X M₀ m₀ : ℝ} {k : ℕ}
    (hσ1 : 1 < σ) (hσ2 : σ ≤ 3 / 2) (hX : 2 ≤ X) (hm0 : 0 < m₀) (hM0 : 0 < M₀)
    (hC : M₀ / m₀ ≤ 2 ^ k)
    (hf_diff : DifferentiableOn ℂ f (ball ((3 / 2 : ℝ) + (t : ℂ) * I) 1))
    (hf_nz : ∀ z : ℂ, 1 ≤ z.re → f z ≠ 0)
    (hf_bd : ∀ z ∈ ball ((3 / 2 : ℝ) + (t : ℂ) * I) 1, ‖f z‖ ≤ M₀ * X ^ 2)
    (hf0 : m₀ ≤ ‖f ((3 / 2 : ℝ) + (t : ℂ) * I)‖)
    (S : Finset ℂ) (hS : ∀ ρ ∈ S, ρ ∈ ball ((3 / 2 : ℝ) + (t : ℂ) * I) (3 / 4) ∧ f ρ = 0) :
    (-deriv f ((σ : ℂ) + (t : ℂ) * I) / f ((σ : ℂ) + (t : ℂ) * I)).re ≤
      194 * (k + 2 : ℝ) * Real.log X -
        ∑ ρ ∈ S, (analyticOrderNatAt f ρ : ℝ) * (((σ : ℂ) + (t : ℂ) * I - ρ)⁻¹).re := by
  set s₀ : ℂ := (3 / 2 : ℝ) + (t : ℂ) * I
  set w : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hw_sub : w - s₀ = ((σ - 3 / 2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [w, s₀]
  have hw_ball : w ∈ closedBall s₀ (5 / 8 * 1) := by
    rw [mem_closedBall, dist_eq_norm, hw_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hw_re : ∀ z ∈ ball s₀ (3 / 4 * 1), f z = 0 → z.re < w.re := fun z _ hfz => by
    by_contra hge
    have hz1 : 1 ≤ z.re := by
      have hle : w.re ≤ z.re := not_lt.mp hge
      have hwre : w.re = σ := by simp [w]
      linarith
    exact hf_nz z hz1 hfz
  have hld := Cslib.ForMathlib.Complex.re_neg_logDeriv_le_of_ball hf_diff one_pos
    (norm_pos_iff.mp (hm0.trans_le hf0)) hf_bd hw_ball hw_re S (by simpa using hS)
  have hlog_bd := log_div_le_mul_log hX hm0 hf0 hM0 hC
  rw [div_one] at hld
  linarith

private lemma re_neg_logDeriv_LFunction_le_of_one_lt_re {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {σ : ℝ} (hσ1 : 1 < σ) (hσ2 : σ ≤ 3 / 2)
    (t : ℝ) (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, ρ ∈ ball ((3 / 2 : ℝ) + (t : ℂ) * I) (3 / 4) ∧ LFunction χ ρ = 0) :
    (-deriv (LFunction χ) ((σ : ℂ) + (t : ℂ) * I) /
        LFunction χ ((σ : ℂ) + (t : ℂ) * I)).re ≤
      1746 * Real.log ((N : ℝ) * (|t| + 2)) -
        ∑ ρ ∈ S, (analyticOrderNatAt (LFunction χ) ρ : ℝ) *
          (((σ : ℂ) + (t : ℂ) * I - ρ)⁻¹).re := by
  have h := re_neg_logDeriv_right_of_one_aux (k := 7) hσ1 hσ2 (two_le_mod_mul_add N t)
    (by norm_num) (by norm_num) (by norm_num)
    (fun z _ => (differentiableAt_LFunction χ z (.inr hχ)).differentiableWithinAt)
    (fun z hz => LFunction_ne_zero_of_one_le_re χ (.inl hχ) hz)
    (fun z hz => shifted_strip_norm_le hχ t hz) (norm_LFunction_three_halves_ge χ t) S hS
  linarith

private lemma re_neg_logDeriv_LFunctionTrivChar₁_le_of_one_lt_re (N : ℕ) [NeZero N]
    {σ : ℝ} (hσ1 : 1 < σ) (hσ2 : σ ≤ 3 / 2) (t : ℝ) (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, ρ ∈ ball ((3 / 2 : ℝ) + (t : ℂ) * I) (3 / 4) ∧
      LFunctionTrivChar₁ N ρ = 0) :
    (-deriv (LFunctionTrivChar₁ N) ((σ : ℂ) + (t : ℂ) * I) /
        LFunctionTrivChar₁ N ((σ : ℂ) + (t : ℂ) * I)).re ≤
      1552 * Real.log ((N : ℝ) * (|t| + 2)) -
        ∑ ρ ∈ S, (analyticOrderNatAt (LFunctionTrivChar₁ N) ρ : ℝ) *
          (((σ : ℂ) + (t : ℂ) * I - ρ)⁻¹).re := by
  have hnz : ∀ z : ℂ, 1 ≤ z.re → LFunctionTrivChar₁ N z ≠ 0 := fun z hz => by
    rcases eq_or_ne z 1 with rfl | hz1
    · exact LFunctionTrivChar₁_apply_one_ne_zero N
    · rw [LFunctionTrivChar₁, Function.update_of_ne hz1]
      exact mul_ne_zero (sub_ne_zero.mpr hz1) (LFunction_ne_zero_of_one_le_re 1 (.inr hz1) hz)
  have h := re_neg_logDeriv_right_of_one_aux (k := 6) hσ1 hσ2 (two_le_mod_mul_add N t)
    (by norm_num) (by norm_num) (by norm_num)
    (fun z _ => (differentiable_LFunctionTrivChar₁ N z).differentiableWithinAt)
    hnz (fun z hz => shifted_trivChar1_norm_le N t hz)
    (norm_LFunctionTrivChar₁_three_halves_ge N t) S hS
  linarith

private lemma re_neg_logDeriv_LFunction_triv_le_of_one_lt_re (N : ℕ) [NeZero N]
    {σ : ℝ} (hσ1 : 1 < σ) (hσ2 : σ ≤ 3 / 2) (t : ℝ) :
    (-deriv (LFunction (1 : DirichletCharacter ℂ N)) ((σ : ℂ) + (t : ℂ) * I) /
        LFunction (1 : DirichletCharacter ℂ N) ((σ : ℂ) + (t : ℂ) * I)).re ≤
      (((σ - 1 : ℝ) + (t : ℂ) * I)⁻¹).re + 1552 * Real.log ((N : ℝ) * (|t| + 2)) := by
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hs_re : 1 < s.re := by simp [s, hσ1]
  have hs1 : s ≠ 1 := ne_of_apply_ne Complex.re (by simpa using hs_re.ne')
  have hnz : LFunction (1 : DirichletCharacter ℂ N) s ≠ 0 :=
    LFunction_ne_zero_of_one_le_re 1 (.inr hs1) hs_re.le
  have hrel : -deriv (LFunction (1 : DirichletCharacter ℂ N)) s /
        LFunction (1 : DirichletCharacter ℂ N) s =
      (s - 1)⁻¹ + (-deriv (LFunctionTrivChar₁ N) s / LFunctionTrivChar₁ N s) := by
    rw [deriv_LFunctionTrivChar₁_apply_of_ne_one N hs1, LFunctionTrivChar₁,
      Function.update_of_ne hs1]
    change _ = (s - 1)⁻¹ + -((s - 1) * deriv (LFunction (1 : DirichletCharacter ℂ N)) s +
      LFunction (1 : DirichletCharacter ℂ N) s) /
      ((s - 1) * LFunction (1 : DirichletCharacter ℂ N) s)
    field_simp [sub_ne_zero.mpr hs1, hnz]
    ring
  have hbd := re_neg_logDeriv_LFunctionTrivChar₁_le_of_one_lt_re N hσ1 hσ2 t ∅ (by simp)
  simp only [Finset.sum_empty, sub_zero] at hbd
  have hsub : s - 1 = ((σ - 1 : ℝ) : ℂ) + (t : ℂ) * I := by
    simp only [s]
    push_cast
    ring
  rw [hrel, Complex.add_re, hsub]
  linarith

private lemma re_neg_logDeriv_LFunction_triv_real_le (N : ℕ) [NeZero N]
    {σ : ℝ} (hσ1 : 1 < σ) (hσ2 : σ ≤ 3 / 2) :
    (-deriv (LFunction (1 : DirichletCharacter ℂ N)) σ /
        LFunction (1 : DirichletCharacter ℂ N) σ).re ≤
      (σ - 1)⁻¹ + 1552 * Real.log 2 := by
  have hcomp := re_neg_logDeriv_LFunction_triv_le_riemannZeta N hσ1
  have hmod1 := re_neg_logDeriv_LFunction_triv_le_of_one_lt_re 1 hσ1 hσ2 0
  rw [DirichletCharacter.LFunction_modOne_eq] at hmod1
  simp only [Complex.ofReal_zero, zero_mul, add_zero, abs_zero, Nat.cast_one, one_mul,
    show (0 : ℝ) + 2 = 2 by norm_num, ← Complex.ofReal_inv, Complex.ofReal_re] at hmod1
  exact hcomp.trans hmod1

end RightOfOneBounds

/-! ### Negativity of `ζ(σ)` on `(0, 1)` and conjugate symmetry of quadratic `L(s, χ)` -/

section RealNegAndConjSymm

/-- **`riemannZeta σ` has strictly negative real part on `(0, 1)`**, proved via the
first-order Euler–Maclaurin representation. -/
theorem riemannZeta_re_neg_of_mem_Ioo_zero_one {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    (riemannZeta σ).re < 0 := by
  have hne1 : (σ : ℂ) ≠ 1 := ne_of_apply_ne Complex.re (by simpa using h1.ne)
  have hem := Cslib.NumberTheory.DeLaValleePoussinPNT.riemannZeta_eq_eulerMaclaurin (N := 1)
    le_rfl (by simpa using h0) hne1
  have hint_eq : ∫ u in Set.Ioi (1 : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(σ : ℂ) - 1) =
      ((∫ u in Set.Ioi (1 : ℝ), Int.fract u * u ^ (-σ - 1) : ℝ) : ℂ) := by
    rw [show ∫ u in Set.Ioi (1 : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(σ : ℂ) - 1) =
        ∫ u in Set.Ioi (1 : ℝ), ((Int.fract u * u ^ (-σ - 1) : ℝ) : ℂ) from
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u hu => by
        have hcp : (u : ℂ) ^ (-(σ : ℂ) - 1) = ((u ^ (-σ - 1) : ℝ) : ℂ) := by
          rw [show -(σ : ℂ) - 1 = ((-σ - 1 : ℝ) : ℂ) by
              push_cast
              ring,
            ← Complex.ofReal_cpow (by linarith [Set.mem_Ioi.mp hu] : 0 ≤ u)]
        rw [hcp, ← Complex.ofReal_mul]]
    simpa using integral_ofReal (𝕜 := ℂ)
      (μ := MeasureTheory.volume.restrict (Set.Ioi (1 : ℝ)))
      (f := fun u => Int.fract u * u ^ (-σ - 1))
  have hI_nn : 0 ≤ ∫ u in Set.Ioi (1 : ℝ), Int.fract u * u ^ (-σ - 1) :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun u hu =>
      mul_nonneg (Int.fract_nonneg u) (Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp hu]) _)
  have hσ_sub : ((σ : ℂ) - 1) = ((σ - 1 : ℝ) : ℂ) := by
    push_cast
    ring
  simp only [Nat.cast_one, Finset.Icc_self, Finset.sum_singleton, Complex.one_cpow] at hem
  rw [hem, hint_eq, ← Complex.ofReal_mul, Complex.sub_re, Complex.add_re, Complex.one_re,
    hσ_sub, one_div, ← Complex.ofReal_inv, Complex.ofReal_re, Complex.ofReal_re]
  have hterm : 1 + (σ - 1)⁻¹ = σ / (σ - 1) := by
    field_simp [sub_ne_zero.mpr h1.ne]
    ring
  nlinarith [div_neg_of_pos_of_neg h0 (sub_neg.mpr h1), mul_nonneg h0.le hI_nn]

private lemma conj_natCast_cpow (n : ℕ) (z : ℂ) :
    starRingEnd ℂ ((n : ℂ) ^ z) = (n : ℂ) ^ starRingEnd ℂ z := by
  have harg : (n : ℂ).arg ≠ Real.pi := by
    rw [← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg n)]
    exact Real.pi_ne_zero.symm
  have h := Complex.conj_cpow (n : ℂ) (starRingEnd ℂ z) harg
  rw [← Complex.ofReal_natCast, Complex.conj_ofReal, Complex.ofReal_natCast,
    Complex.conj_conj] at h
  exact h.symm

/-- **Schwarz reflection / conjugate symmetry for real quadratic characters**:
if `χ ^ 2 = 1` and `χ ≠ 1 ∨ s ≠ 1`, then
`LFunction χ (starRingEnd ℂ s) = starRingEnd ℂ (LFunction χ s)`. -/
theorem LFunction_conj_eq {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} {s : ℂ}
    (hχs : χ ≠ 1 ∨ s ≠ 1) (hχ2 : χ ^ 2 = 1) :
    LFunction χ (starRingEnd ℂ s) = starRingEnd ℂ (LFunction χ s) := by
  rcases eq_or_ne χ 1 with rfl | hχ
  · have hs1 : s ≠ 1 := hχs.resolve_left (not_not.mpr rfl)
    have hcs1 : starRingEnd ℂ s ≠ 1 := fun h => hs1 (by simpa using congrArg (starRingEnd ℂ) h)
    rw [show LFunction (1 : DirichletCharacter ℂ N) (starRingEnd ℂ s) =
        LFunctionTrivChar N (starRingEnd ℂ s) from rfl,
      show LFunction (1 : DirichletCharacter ℂ N) s = LFunctionTrivChar N s from rfl,
      LFunctionTrivChar_eq_mul_riemannZeta hcs1, LFunctionTrivChar_eq_mul_riemannZeta hs1,
      map_mul, riemannZeta_conj, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [map_sub, map_one, conj_natCast_cpow p (-s), map_neg]
  · let g : ℂ → ℂ := fun z => starRingEnd ℂ (LFunction χ (starRingEnd ℂ z))
    have hf_diff : Differentiable ℂ (LFunction χ) := fun z =>
      differentiableAt_LFunction χ z (.inr hχ)
    have hg_diff : Differentiable ℂ g := fun z => by
      simpa only [Function.comp_def, Complex.conj_conj] using
        (hf_diff (starRingEnd ℂ z)).conj_conj
    have heq_half : ∀ z : ℂ, 1 < z.re → LFunction χ z = g z := fun z hz => by
      have hz' : 1 < (starRingEnd ℂ z).re := by simpa using hz
      dsimp only [g]
      rw [LFunction_eq_LSeries χ hz, LSeries, LFunction_eq_LSeries χ hz', LSeries,
        Complex.conj_tsum]
      refine tsum_congr fun n => ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · have hconj_χ : starRingEnd ℂ (χ n) = χ n := by
          rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ2 (n : ZMod N) with h | h | h <;> simp [h]
        simp only [LSeries.term_of_ne_zero hn, map_div₀, hconj_χ]
        rw [conj_natCast_cpow n (starRingEnd ℂ z), Complex.conj_conj]
    have hev : LFunction χ =ᶠ[𝓝 (2 : ℂ)] g := by
      filter_upwards [(continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds
        (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz using heq_half z hz
    have hall := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (hf_diff.differentiableOn.analyticOnNhd isOpen_univ)
      (hg_diff.differentiableOn.analyticOnNhd isOpen_univ)
      convex_univ.isPreconnected (Set.mem_univ (2 : ℂ)) hev (Set.mem_univ (starRingEnd ℂ s))
    calc LFunction χ (starRingEnd ℂ s) = g (starRingEnd ℂ s) := hall
      _ = starRingEnd ℂ (LFunction χ s) := by simp [g]

end RealNegAndConjSymm

/-! ### Explicit zero-free region for `L(s, χ)` -/

section ZeroFree

private lemma re_inv_add_real_imag_ge {a t : ℝ} (ha : 0 < a) (ht : |t| ≤ a / 2) :
    (4 / 5 : ℝ) / a ≤ (((a : ℂ) + (t : ℂ) * I)⁻¹).re := by
  have hns : Complex.normSq ((a : ℂ) + (t : ℂ) * I) = a ^ 2 + t ^ 2 := by
    simp [Complex.normSq_apply]
    ring
  rw [Complex.inv_re, show ((a : ℂ) + (t : ℂ) * I).re = a by simp, hns]
  have htsq : t ^ 2 ≤ a ^ 2 / 4 := by nlinarith [abs_nonneg t, sq_abs t]
  calc (4 / 5 : ℝ) / a = a / (5 / 4 * a ^ 2) := by field_simp [ha.ne']
    _ ≤ a / (a ^ 2 + t ^ 2) := div_le_div_of_nonneg_left ha.le (by positivity) (by linarith)

private lemma re_inv_add_real_imag_le6 {a t : ℝ} (ha : 0 < a) (ht : 6 * a ≤ |t|) :
    (((a : ℂ) + (t : ℂ) * I)⁻¹).re ≤ 1 / (37 * a) := by
  have hns : Complex.normSq ((a : ℂ) + (t : ℂ) * I) = a ^ 2 + t ^ 2 := by
    simp [Complex.normSq_apply]
    ring
  rw [Complex.inv_re, show ((a : ℂ) + (t : ℂ) * I).re = a by simp, hns]
  have htsq : 36 * a ^ 2 ≤ t ^ 2 := by nlinarith [sq_abs t]
  calc a / (a ^ 2 + t ^ 2) ≤ a / (37 * a ^ 2) :=
        div_le_div_of_nonneg_left ha.le (by positivity) (by linarith)
    _ = 1 / (37 * a) := by field_simp [ha.ne']

private lemma one_le_analyticOrderNatAt_of_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {w₀ ρ : ℂ} (hw₀ : f w₀ ≠ 0) (hρ : f ρ = 0) :
    (1 : ℝ) ≤ (analyticOrderNatAt f ρ : ℝ) := by
  have hf_an : AnalyticOnNhd ℂ f Set.univ := hf.differentiableOn.analyticOnNhd isOpen_univ
  have hnt : analyticOrderAt f ρ ≠ ⊤ :=
    hf_an.analyticOrderAt_ne_top_of_isPreconnected convex_univ.isPreconnected
      (Set.mem_univ w₀) (Set.mem_univ ρ)
      (by
        rw [(hf_an w₀ (Set.mem_univ w₀)).analyticOrderAt_eq_zero.mpr hw₀]
        exact WithTop.coe_ne_top)
  have hne0 : analyticOrderAt f ρ ≠ 0 := (hf_an ρ (Set.mem_univ ρ)).analyticOrderAt_ne_zero.mpr hρ
  exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h =>
    (not_or.mpr ⟨hne0, hnt⟩) (ENat.toNat_eq_zero.mp h))

private lemma neg_logDeriv_riemannZeta_re_nonneg {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ (-deriv riemannZeta σ / riemannZeta σ).re := by
  have h := re_sum_neg_logDeriv_LFunction_nonneg (1 : DirichletCharacter ℂ 1) hσ 0
    (S := {0}) (a := fun _ => 1) (fun _ => by simp)
  simpa [DirichletCharacter.LFunction_modOne_eq] using h

private lemma mem_ball_three_halves_of_near_one {L β t t₀ : ℝ} (hL : (1 / 2 : ℝ) ≤ L)
    (hβ_lo : 1 - (1 / 1500000 : ℝ) / L ≤ β) (hβ_lt : β < 1) (ht : |t - t₀| < 1 / 8) :
    (β : ℂ) + (t : ℂ) * I ∈ ball ((3 / 2 : ℝ) + (t₀ : ℂ) * I) (3 / 4) := by
  have hdiv : (1 / 1500000 : ℝ) / L ≤ 1 / 750000 :=
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL).trans (by norm_num)
  have hdiff : (β : ℂ) + (t : ℂ) * I - ((3 / 2 : ℝ) + (t₀ : ℂ) * I) =
      ((β - 3 / 2 : ℝ) : ℂ) + ((t - t₀ : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [mem_ball, dist_eq_norm, hdiff]
  calc ‖((β - 3 / 2 : ℝ) : ℂ) + ((t - t₀ : ℝ) : ℂ) * I‖
      ≤ ‖((β - 3 / 2 : ℝ) : ℂ)‖ + ‖((t - t₀ : ℝ) : ℂ) * I‖ := norm_add_le _ _
    _ = |β - 3 / 2| + |t - t₀| := by
        rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs]
    _ < 3 / 4 := by
        rw [abs_of_neg (by linarith)]
        linarith

private lemma re_neg_logDeriv_triv_scaled_le (N : ℕ) [NeZero N] {δ L : ℝ}
    (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hlog2 : Real.log 2 ≤ L) :
    (-deriv (LFunction (1 : DirichletCharacter ℂ N)) ((1 + δ : ℝ) : ℂ) /
        LFunction (1 : DirichletCharacter ℂ N) ((1 + δ : ℝ) : ℂ)).re ≤
      1 / δ + 1552 * L := by
  have h1 := re_neg_logDeriv_LFunction_triv_real_le N (by linarith : 1 < 1 + δ)
    (by linarith : 1 + δ ≤ 3 / 2)
  rw [show (1 + δ) - 1 = δ by ring, ← one_div] at h1
  linarith

private lemma single_pole_ge {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hf1 : f 1 ≠ 0)
    {β t δ : ℝ} (hβ_lo : 1 - δ / 10 ≤ β) (hβ_hi : β < 1)
    (hz : f ((β : ℂ) + (t : ℂ) * I) = 0) :
    (10 / 11 : ℝ) / δ ≤ (analyticOrderNatAt f ((β : ℂ) + (t : ℂ) * I) : ℝ) *
      ((((1 + δ : ℝ) : ℂ) + (t : ℂ) * I - ((β : ℂ) + (t : ℂ) * I))⁻¹).re := by
  have hm := one_le_analyticOrderNatAt_of_entire hf hf1 hz
  have hsub : ((1 + δ : ℝ) : ℂ) + (t : ℂ) * I - ((β : ℂ) + (t : ℂ) * I) =
      ((1 + δ - β : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hsub, ← Complex.ofReal_inv, Complex.ofReal_re]
  have hgap : 1 + δ - β ≤ (11 / 10) * δ := by linarith
  have hinv : (10 / 11 : ℝ) / δ ≤ (1 + δ - β)⁻¹ := by
    rw [show (10 / 11 : ℝ) / δ = ((11 / 10 : ℝ) * δ)⁻¹ by ring]
    exact inv_anti₀ (by linarith) hgap
  exact hinv.trans (le_mul_of_one_le_left (inv_nonneg.mpr (by linarith)) hm)

private lemma small_imag_pair_contra {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hf1 : f 1 ≠ 0)
    {β t δ A B : ℝ} (hβ_lo : 1 - δ / 150 ≤ β) (hβ_hi : β < 1)
    (ht0 : t ≠ 0) (ht_half : |t| ≤ δ / 2)
    (hz₁ : f ((β : ℂ) + (t : ℂ) * I) = 0) (hz₂ : f ((β : ℂ) - (t : ℂ) * I) = 0)
    (hlhs : -(1 / δ + A) ≤ (-deriv f ((1 + δ : ℝ) : ℂ) / f ((1 + δ : ℝ) : ℂ)).re)
    (hS : (-deriv f ((1 + δ : ℝ) : ℂ) / f ((1 + δ : ℝ) : ℂ)).re ≤
      B - ∑ ρ ∈ ({(β : ℂ) + (t : ℂ) * I, (β : ℂ) - (t : ℂ) * I} : Finset ℂ),
        (analyticOrderNatAt f ρ : ℝ) * ((((1 + δ : ℝ) : ℂ) - ρ)⁻¹).re)
    (hAB : A + B < (89 / 151 : ℝ) / δ) : False := by
  set ρ₁ : ℂ := (β : ℂ) + (t : ℂ) * I
  set ρ₂ : ℂ := (β : ℂ) - (t : ℂ) * I
  have hρ₁2 : ρ₁ ≠ ρ₂ := fun h => by
    have := congrArg Complex.im h
    simp only [ρ₁, ρ₂, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, Complex.sub_im, zero_sub] at this
    exact ht0 (by linarith)
  set σ : ℝ := 1 + δ
  have hδ : 0 < δ := by linarith
  have hgap : σ - β ≤ (151 / 150) * δ := by
    dsimp [σ]
    linarith
  have hsb_pos : 0 < σ - β := by
    dsimp [σ]
    linarith
  have hp1 := re_inv_add_real_imag_ge (t := -t) hsb_pos (by
    simpa [abs_neg] using (by linarith : |t| ≤ (σ - β) / 2))
  have hp2 := re_inv_add_real_imag_ge (t := t) hsb_pos (by linarith : |t| ≤ (σ - β) / 2)
  have hsub1 : (σ : ℂ) - ρ₁ = ((σ - β : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I := by
    simp only [ρ₁, σ]
    push_cast
    ring
  have hsub2 : (σ : ℂ) - ρ₂ = ((σ - β : ℝ) : ℂ) + (t : ℂ) * I := by
    simp only [ρ₂, σ]
    push_cast
    ring
  have hdiv : (120 / 151 : ℝ) / δ ≤ (4 / 5 : ℝ) / (σ - β) := by
    calc (120 / 151 : ℝ) / δ = (4 / 5 : ℝ) / ((151 / 150) * δ) := by ring
      _ ≤ (4 / 5 : ℝ) / (σ - β) := div_le_div_of_nonneg_left (by norm_num) hsb_pos hgap
  have h1_nn : (0 : ℝ) ≤ ((((σ : ℂ) - ρ₁)⁻¹).re) :=
    le_trans (by positivity) (hdiv.trans (hsub1 ▸ hp1))
  have h2_nn : (0 : ℝ) ≤ ((((σ : ℂ) - ρ₂)⁻¹).re) :=
    le_trans (by positivity) (hdiv.trans (hsub2 ▸ hp2))
  have h1 := (hdiv.trans (hsub1 ▸ hp1)).trans (le_mul_of_one_le_left h1_nn
    (one_le_analyticOrderNatAt_of_entire hf hf1 hz₁))
  have h2 := (hdiv.trans (hsub2 ▸ hp2)).trans (le_mul_of_one_le_left h2_nn
    (one_le_analyticOrderNatAt_of_entire hf hf1 hz₂))
  have h89 : (89 / 151 : ℝ) / δ = 2 * ((120 / 151 : ℝ) / δ) - 1 / δ := by ring
  rw [Finset.sum_pair hρ₁2] at hS
  linarith

private lemma three_four_one_triv_bound (N : ℕ) [NeZero N] {δ t L : ℝ}
    (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) (ht6 : 6 * δ ≤ |t|)
    (hlog : Real.log ((N : ℝ) * (|2 * t| + 2)) ≤ 2 * L) :
    (-deriv (LFunction (1 : DirichletCharacter ℂ N)) ((1 + δ : ℝ) + ((2 * t : ℝ) : ℂ) * I) /
        LFunction (1 : DirichletCharacter ℂ N) ((1 + δ : ℝ) + ((2 * t : ℝ) : ℂ) * I)).re ≤
      1 / (37 * δ) + 3104 * L := by
  have h3 := re_neg_logDeriv_LFunction_triv_le_of_one_lt_re N (by linarith : 1 < 1 + δ)
    (by linarith : 1 + δ ≤ 3 / 2) (2 * t)
  have h2t6 : 6 * δ ≤ |2 * t| := by
    rw [abs_mul, abs_of_pos zero_lt_two]
    linarith
  have hinv := re_inv_add_real_imag_le6 hδ h2t6
  rw [show (1 + δ) - 1 = δ by ring] at h3
  linarith [mul_le_mul_of_nonneg_left hlog (by norm_num : (0 : ℝ) ≤ 1552)]

private lemma small_imag_ball_pair {L β t : ℝ} (hL : (1 / 2 : ℝ) ≤ L)
    (hβ_lo : 1 - (1 / 1500000 : ℝ) / L ≤ β) (hβ_hi : β < 1) (ht_small : |t| < 1 / (25000 * L))
    {f : ℂ → ℂ} (hz₁ : f ((β : ℂ) + (t : ℂ) * I) = 0)
    (hz₂ : f ((β : ℂ) - (t : ℂ) * I) = 0) :
    ∀ ρ ∈ ({(β : ℂ) + (t : ℂ) * I, (β : ℂ) - (t : ℂ) * I} : Finset ℂ),
      ρ ∈ ball ((3 / 2 : ℝ) + (0 : ℝ) * I) (3 / 4) ∧ f ρ = 0 := by
  have ht_lt : |t| < 1 / 8 := ht_small.trans_le (by
    rw [div_le_iff₀ (by positivity)]
    linarith)
  intro ρ hρ
  rcases Finset.mem_insert.mp hρ with rfl | hρ'
  · exact ⟨mem_ball_three_halves_of_near_one hL hβ_lo hβ_hi (by simpa using ht_lt), hz₁⟩
  · obtain rfl := Finset.mem_singleton.mp hρ'
    refine ⟨?_, hz₂⟩
    simpa [sub_eq_add_neg] using mem_ball_three_halves_of_near_one (t := -t) (t₀ := 0)
      hL hβ_lo hβ_hi (by simpa [abs_neg] using ht_lt)

private lemma small_imag_pair_contra_L {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hf1 : f 1 ≠ 0)
    {L β t a b : ℝ} (hL : (1 / 2 : ℝ) ≤ L) (hβ_lo : 1 - (1 / 1500000 : ℝ) / L ≤ β)
    (hβ_hi : β < 1) (ht0 : t ≠ 0) (ht_small : |t| < 1 / (25000 * L))
    (hz₁ : f ((β : ℂ) + (t : ℂ) * I) = 0) (hz₂ : f ((β : ℂ) - (t : ℂ) * I) = 0)
    (hlhs : -(1 / (1 / (10000 * L)) + a * L) ≤
      (-deriv f ((1 + 1 / (10000 * L) : ℝ) : ℂ) / f ((1 + 1 / (10000 * L) : ℝ) : ℂ)).re)
    (hS : (-deriv f ((1 + 1 / (10000 * L) : ℝ) : ℂ) / f ((1 + 1 / (10000 * L) : ℝ) : ℂ)).re ≤
      b * L - ∑ ρ ∈ ({(β : ℂ) + (t : ℂ) * I, (β : ℂ) - (t : ℂ) * I} : Finset ℂ),
        (analyticOrderNatAt f ρ : ℝ) * ((((1 + 1 / (10000 * L) : ℝ) : ℂ) - ρ)⁻¹).re)
    (hab : a + b < (890000 / 151 : ℝ)) : False := by
  set δ : ℝ := 1 / (10000 * L)
  have hδ : 0 < δ := by positivity
  have hAB : a * L + b * L < (89 / 151 : ℝ) / δ := by
    have h89 : (89 / 151 : ℝ) / δ = (890000 / 151 : ℝ) * L := by
      simp only [δ]
      field_simp [(by linarith : 0 < L).ne']
      norm_num
    nlinarith
  refine small_imag_pair_contra hf hf1 ?_ hβ_hi ht0 ?_ hz₁ hz₂ hlhs hS hAB
  · calc 1 - δ / 150 = 1 - (1 / 1500000 : ℝ) / L := by
          simp only [δ]
          ring
      _ ≤ β := hβ_lo
  · calc |t| ≤ 1 / (25000 * L) := ht_small.le
      _ ≤ 1 / (20000 * L) := div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
      _ = δ / 2 := by
        simp only [δ]
        ring

private lemma re_neg_logDeriv_LFunctionTrivChar₁_eq_add {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    (-deriv (LFunctionTrivChar₁ 1) ((σ : ℂ) + (t : ℂ) * I) /
      LFunctionTrivChar₁ 1 ((σ : ℂ) + (t : ℂ) * I)).re =
      (-deriv riemannZeta ((σ : ℂ) + (t : ℂ) * I) /
        riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re -
        ((((σ - 1 : ℝ) : ℂ) + (t : ℂ) * I)⁻¹).re := by
  have hne : (σ : ℂ) + (t : ℂ) * I ≠ 1 := ne_of_apply_ne Complex.re (by simpa using hσ.ne')
  have hrel := congrArg Complex.re
    (Cslib.NumberTheory.DeLaValleePoussinPNT.neg_logDeriv_LFunctionTrivChar₁_eq hne
      (riemannZeta_ne_zero_of_one_le_re (by simpa using hσ.le)))
  have hsub : (σ : ℂ) + (t : ℂ) * I - 1 = ((σ - 1 : ℝ) : ℂ) + (t : ℂ) * I := by
    push_cast
    ring
  rwa [Complex.sub_re, hsub, one_div] at hrel

private lemma trivChar₁_eq_zero_of_riemannZeta {z : ℂ} (hz1 : z.re < 1)
    (hz : riemannZeta z = 0) : LFunctionTrivChar₁ 1 z = 0 := by
  have hne : z ≠ 1 := fun h => hz1.ne (by simpa using congrArg Complex.re h)
  rw [Cslib.NumberTheory.DeLaValleePoussinPNT.LFunctionTrivChar₁_apply_of_ne_one hne, hz, mul_zero]

private lemma riemannZeta_triv_small_imag_contra {β t : ℝ}
    (hβ_lo : 1 - (1 / 1500000 : ℝ) / Real.log (|t| + 2) ≤ β) (hβ_hi : β < 1)
    (ht0 : t ≠ 0) (ht_small : |t| < 1 / (25000 * Real.log (|t| + 2)))
    (hz : riemannZeta ((β : ℂ) + (t : ℂ) * I) = 0) : False := by
  set L : ℝ := Real.log (|t| + 2)
  have hL_half : (1 / 2 : ℝ) ≤ L := by simpa using half_le_log_mod_mul_add 1 t
  set δ : ℝ := 1 / (10000 * L)
  have hδ : 0 < δ := by positivity
  have hσ1 : 1 < 1 + δ := by linarith
  have hδ_le : 1 + δ ≤ 3 / 2 := by
    linarith [(div_le_iff₀ (by positivity)).mpr (by linarith : (1 : ℝ) ≤ 1 / 2 * (10000 * L))]
  set ρ₁ : ℂ := (β : ℂ) + (t : ℂ) * I
  set ρ₂ : ℂ := (β : ℂ) - (t : ℂ) * I
  have hz₁ := trivChar₁_eq_zero_of_riemannZeta (z := ρ₁) (by simpa [ρ₁] using hβ_hi) hz
  have hz₂ := trivChar₁_eq_zero_of_riemannZeta (z := ρ₂) (by simpa [ρ₂] using hβ_hi) (by
    rw [show ρ₂ = starRingEnd ℂ ρ₁ by simp [ρ₁, ρ₂, sub_eq_add_neg],
      riemannZeta_conj, hz, map_zero])
  have hS := re_neg_logDeriv_LFunctionTrivChar₁_le_of_one_lt_re 1 hσ1 hδ_le 0 {ρ₁, ρ₂}
    (small_imag_ball_pair hL_half hβ_lo hβ_hi ht_small hz₁ hz₂)
  have hlhs : -(1 / δ + 0 * L) ≤ (-deriv (LFunctionTrivChar₁ 1) ((1 + δ : ℝ) : ℂ) /
      LFunctionTrivChar₁ 1 ((1 + δ : ℝ) : ℂ)).re := by
    have hrel := re_neg_logDeriv_LFunctionTrivChar₁_eq_add hσ1 0
    simp only [Complex.ofReal_zero, zero_mul, add_zero, add_sub_cancel_left] at hrel
    rw [← Complex.ofReal_inv, Complex.ofReal_re, ← one_div] at hrel
    linarith [neg_logDeriv_riemannZeta_re_nonneg hσ1]
  have hS' : (-deriv (LFunctionTrivChar₁ 1) ((1 + δ : ℝ) : ℂ) /
      LFunctionTrivChar₁ 1 ((1 + δ : ℝ) : ℂ)).re ≤
      1552 * L - ∑ ρ ∈ ({ρ₁, ρ₂} : Finset ℂ),
        (analyticOrderNatAt (LFunctionTrivChar₁ 1) ρ : ℝ) * ((((1 + δ : ℝ) : ℂ) - ρ)⁻¹).re := by
    have hlog2 : 1552 * Real.log 2 ≤ 1552 * L := mul_le_mul_of_nonneg_left
      (Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])) (by norm_num : (0 : ℝ) ≤ 1552)
    simp only [Complex.ofReal_zero, zero_mul, add_zero, zero_add, Nat.cast_one, one_mul,
      abs_zero] at hS
    linarith
  exact small_imag_pair_contra_L (differentiable_LFunctionTrivChar₁ 1)
    (LFunctionTrivChar₁_apply_one_ne_zero 1) hL_half hβ_lo hβ_hi ht0 ht_small hz₁ hz₂ hlhs hS'
    (by norm_num)

private lemma three_four_one_contra_of_bounds {L x₁ x₂ x₃ A₁ A₂ A₃ : ℝ} (hL : (1 / 2 : ℝ) ≤ L)
    (h341 : 0 ≤ 3 * x₁ + 4 * x₂ + x₃)
    (hx₁ : x₁ ≤ 1 / (1 / (150000 * L)) + A₁ * L)
    (hx₂ : x₂ ≤ 1 / (37 * (1 / (150000 * L))) + A₂ * L - (10 / 11 : ℝ) / (1 / (150000 * L)))
    (hx₃ : x₃ ≤ 1 / (37 * (1 / (150000 * L))) + A₃ * L)
    (hlin : 3 * A₁ + 4 * A₂ + A₃ < (204 * 150000 / 407 : ℝ)) : False := by
  set δ : ℝ := 1 / (150000 * L)
  have hinv_δ : (1 / δ : ℝ) = 150000 * L := by
    simp only [δ]
    rw [one_div_one_div]
  have h37_δ : (1 / (37 * δ) : ℝ) = (150000 / 37 : ℝ) * L := by
    rw [one_div, mul_inv, mul_comm (37 : ℝ)⁻¹, ← one_div, hinv_δ]
    ring
  have h10_δ : (10 / 11 : ℝ) / δ = (1500000 / 11 : ℝ) * L := by
    rw [div_eq_mul_one_div, hinv_δ]
    ring
  have hlinL := mul_lt_mul_of_pos_right hlin (by linarith : 0 < L)
  linarith

private lemma riemannZeta_triv_three_four_one_contra {β t : ℝ}
    (hβ_lo : 1 - (1 / 1500000 : ℝ) / Real.log (|t| + 2) ≤ β) (hβ_hi : β < 1)
    (ht_ge : 1 / (25000 * Real.log (|t| + 2)) ≤ |t|)
    (hz : riemannZeta ((β : ℂ) + (t : ℂ) * I) = 0) : False := by
  set L : ℝ := Real.log (|t| + 2)
  have hL_half : (1 / 2 : ℝ) ≤ L := by simpa using half_le_log_mod_mul_add 1 t
  set δ : ℝ := 1 / (150000 * L)
  set σ : ℝ := 1 + δ
  have hδ : 0 < δ := by positivity
  have hδ2 : δ ≤ 1 / 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hσ1 : 1 < σ := by linarith
  have h341 := re_sum_neg_logDeriv_LFunction_three_four_one (1 : DirichletCharacter ℂ 1) hσ1 t
  simp only [one_pow, DirichletCharacter.LFunction_modOne_eq] at h341
  have hb1 : (-deriv riemannZeta σ / riemannZeta σ).re ≤ 1 / δ + 1552 * L := by
    simpa [DirichletCharacter.LFunction_modOne_eq, σ] using re_neg_logDeriv_triv_scaled_le 1
      hδ hδ2 (Real.log_le_log (by norm_num) (by linarith [abs_nonneg t]))
  set ρ : ℂ := (β : ℂ) + (t : ℂ) * I
  have htriv1_0 := trivChar₁_eq_zero_of_riemannZeta (z := ρ) (by simpa [ρ] using hβ_hi) hz
  have hS := re_neg_logDeriv_LFunctionTrivChar₁_le_of_one_lt_re 1 hσ1 (by linarith) t {ρ}
    fun z hzm => by
      obtain rfl := Finset.mem_singleton.mp hzm
      exact ⟨mem_ball_three_halves_of_near_one hL_half hβ_lo hβ_hi (by simp), htriv1_0⟩
  simp only [Nat.cast_one, one_mul, Finset.sum_singleton] at hS
  have hrel := re_neg_logDeriv_LFunctionTrivChar₁_eq_add hσ1 t
  rw [show σ - 1 = δ from add_sub_cancel_left 1 δ] at hrel
  have ht6 : 6 * δ ≤ |t| :=
    le_of_eq_of_le (by ring : 6 * (1 / (150000 * L)) = 1 / (25000 * L)) ht_ge
  have hpole := single_pole_ge (δ := δ) (differentiable_LFunctionTrivChar₁ 1)
    (LFunctionTrivChar₁_apply_one_ne_zero 1)
    (by linarith [show (1 / (150000 * L)) / 10 = (1 / 1500000 : ℝ) / L by ring]) hβ_hi htriv1_0
  have hb2 : (-deriv riemannZeta ((σ : ℂ) + (t : ℂ) * I) /
      riemannZeta ((σ : ℂ) + (t : ℂ) * I)).re ≤ 1 / (37 * δ) + 1552 * L - (10 / 11 : ℝ) / δ := by
    linarith [re_inv_add_real_imag_le6 hδ ht6]
  have hb3 : (-deriv riemannZeta ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I) /
      riemannZeta ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I)).re ≤ 1 / (37 * δ) + 3104 * L := by
    have hlog2t : Real.log (((1 : ℕ) : ℝ) * (|2 * t| + 2)) ≤ 2 * L := by
      simpa using log_mod_mul_add_le_two_mul 1 (t := t) (u := 2 * t)
        (by
          rw [abs_mul, abs_of_pos zero_lt_two]
          linarith [abs_nonneg t])
    simpa [DirichletCharacter.LFunction_modOne_eq, σ] using
      three_four_one_triv_bound 1 hδ hδ2 ht6 hlog2t
  exact three_four_one_contra_of_bounds hL_half h341 hb1 hb2 hb3 (by norm_num)

/-- **Explicit zero-free region for the trivial character `LFunction 1`** (and `riemannZeta`):
for `N ≥ 1` and `s ≠ 1` with `1 - (1 / 1500000) / Real.log (|s.im| + 2) ≤ s.re`,
`LFunction (1 : DirichletCharacter ℂ N) s ≠ 0`. -/
theorem LFunction_triv_ne_zero_of_zeroFreeRegion (N : ℕ) [NeZero N] {s : ℂ} (hs1 : s ≠ 1)
    (hs : 1 - (1 / 1500000 : ℝ) / Real.log (|s.im| + 2) ≤ s.re) :
    LFunction (1 : DirichletCharacter ℂ N) s ≠ 0 := by
  rcases le_or_gt 1 s.re with hge1 | hlt1
  · exact LFunction_ne_zero_of_one_le_re 1 (.inr hs1) hge1
  have hL_half : (1 / 2 : ℝ) ≤ Real.log (|s.im| + 2) := by
    simpa using half_le_log_mod_mul_add 1 s.im
  have hdiv_le : (1 / 1500000 : ℝ) / Real.log (|s.im| + 2) ≤ 1 / 750000 :=
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL_half).trans (by norm_num)
  have hs_pos : 0 < s.re := by linarith
  rw [show LFunction (1 : DirichletCharacter ℂ N) s =
      DirichletCharacter.LFunctionTrivChar N s from rfl,
    DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hs1]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp => sub_ne_zero.mpr fun heq => ?_) ?_
  · have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    have hnorm := congrArg norm heq.symm
    rw [norm_one, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), Complex.neg_re] at hnorm
    linarith [Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 (by linarith : -s.re < 0)]
  · intro hzeta
    rcases eq_or_ne s.im 0 with him0 | him0
    · rw [show s = (s.re : ℂ) from Complex.ext rfl (by simp [him0])] at hzeta
      exact (riemannZeta_re_neg_of_mem_Ioo_zero_one hs_pos hlt1).ne
        (by rw [hzeta, Complex.zero_re])
    · rw [← Complex.re_add_im s] at hzeta
      rcases lt_or_ge |s.im| (1 / (25000 * Real.log (|s.im| + 2))) with hlt | hge
      · exact riemannZeta_triv_small_imag_contra hs hlt1 him0 hlt hzeta
      · exact riemannZeta_triv_three_four_one_contra hs hlt1 hge hzeta

private lemma LFunction_triv_ne_zero_of_mod_zeroFreeRegion (N : ℕ) [NeZero N] {s : ℂ} (hs1 : s ≠ 1)
    (hs : 1 - (1 / 1500000 : ℝ) / Real.log ((N : ℝ) * (|s.im| + 2)) ≤ s.re) :
    LFunction (1 : DirichletCharacter ℂ N) s ≠ 0 := by
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (NeZero.pos N)
  have hlog_le : Real.log (|s.im| + 2) ≤ Real.log ((N : ℝ) * (|s.im| + 2)) :=
    Real.log_le_log (by positivity) (by nlinarith [abs_nonneg s.im])
  have hL1 : 0 < Real.log (|s.im| + 2) := by
    have h1 : (1 / 2 : ℝ) ≤ Real.log (|s.im| + 2) := by
      simpa using half_le_log_mod_mul_add 1 s.im
    linarith
  have hs' : 1 - (1 / 1500000 : ℝ) / Real.log (|s.im| + 2) ≤ s.re := by
    linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1 / 1500000) hL1 hlog_le]
  exact LFunction_triv_ne_zero_of_zeroFreeRegion N hs1 hs'

private lemma nontriv_three_four_one_contra {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) {β t : ℝ}
    (hβ_lo : 1 - (1 / 1500000 : ℝ) / Real.log ((N : ℝ) * (|t| + 2)) ≤ β) (hβ_hi : β < 1)
    (hcase : χ ^ 2 ≠ 1 ∨ 1 / (25000 * Real.log ((N : ℝ) * (|t| + 2))) ≤ |t|)
    (hz : LFunction χ ((β : ℂ) + (t : ℂ) * I) = 0) : False := by
  set L : ℝ := Real.log ((N : ℝ) * (|t| + 2))
  have hL_half : (1 / 2 : ℝ) ≤ L := half_le_log_mod_mul_add N t
  set δ : ℝ := 1 / (150000 * L)
  set σ : ℝ := 1 + δ
  have hδ : 0 < δ := by positivity
  have hδ2 : δ ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hσ1 : 1 < σ := by linarith
  have hσ2 : σ ≤ 3 / 2 := by linarith
  have h341 := re_sum_neg_logDeriv_LFunction_three_four_one χ hσ1 t
  have hb1 := re_neg_logDeriv_triv_scaled_le (L := L) N hδ hδ2
    (Real.log_le_log (by norm_num) (two_le_mod_mul_add N t))
  set ρ : ℂ := (β : ℂ) + (t : ℂ) * I
  have hS := re_neg_logDeriv_LFunction_le_of_one_lt_re hχ hσ1 hσ2 t {ρ} fun z hzm => by
    obtain rfl := Finset.mem_singleton.mp hzm
    exact ⟨mem_ball_three_halves_of_near_one hL_half hβ_lo hβ_hi (by simp), hz⟩
  simp only [Finset.sum_singleton] at hS
  have hpole := single_pole_ge (fun z => differentiableAt_LFunction χ z (.inr hχ))
    (LFunction_apply_one_ne_zero hχ)
    (by
      calc 1 - δ / 10 = 1 - (1 / 1500000 : ℝ) / L := by
            simp only [δ]
            ring
        _ ≤ β := hβ_lo) hβ_hi hz
  have hb2 : (-deriv (LFunction χ) ((σ : ℂ) + (t : ℂ) * I) /
      LFunction χ ((σ : ℂ) + (t : ℂ) * I)).re ≤
      1 / (37 * δ) + 1746 * L - (10 / 11 : ℝ) / δ := by
    have hpos : (0 : ℝ) ≤ 1 / (37 * δ) := by positivity
    linarith
  have hb3 : (-deriv (LFunction (χ ^ 2)) ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I) /
      LFunction (χ ^ 2) ((σ : ℂ) + ((2 * t : ℝ) : ℂ) * I)).re ≤
      1 / (37 * δ) + 3492 * L := by
    have hlog2t : Real.log ((N : ℝ) * (|2 * t| + 2)) ≤ 2 * L :=
      log_mod_mul_add_le_two_mul N (by
        rw [abs_mul, abs_of_pos zero_lt_two]
        linarith [abs_nonneg t])
    by_cases hsq : χ ^ 2 = 1
    · have ht_ge := hcase.resolve_left (not_not.mpr hsq)
      have ht6 : 6 * δ ≤ |t| := by
        rw [show 6 * δ = 1 / (25000 * L) by
          simp only [δ]
          ring]
        exact ht_ge
      rw [hsq]
      linarith [three_four_one_triv_bound N hδ hδ2 ht6 hlog2t, (by linarith : 0 ≤ L)]
    · have h3 := re_neg_logDeriv_LFunction_le_of_one_lt_re hsq hσ1 hσ2 (2 * t) ∅ (by simp)
      simp only [Finset.sum_empty, sub_zero] at h3
      have h3492 : 1746 * Real.log ((N : ℝ) * (|2 * t| + 2)) ≤ 3492 * L := by
        linarith [mul_le_mul_of_nonneg_left hlog2t (by norm_num : (0 : ℝ) ≤ 1746)]
      have hpos : (0 : ℝ) ≤ 1 / (37 * δ) := by positivity
      linarith
  exact three_four_one_contra_of_bounds hL_half h341 hb1 hb2 hb3 (by norm_num)

private lemma quad_small_imag_contra {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1) {β t : ℝ}
    (hβ_lo : 1 - (1 / 1500000 : ℝ) / Real.log ((N : ℝ) * (|t| + 2)) ≤ β) (hβ_hi : β < 1)
    (ht0 : t ≠ 0) (ht_small : |t| < 1 / (25000 * Real.log ((N : ℝ) * (|t| + 2))))
    (hz : LFunction χ ((β : ℂ) + (t : ℂ) * I) = 0) : False := by
  set L : ℝ := Real.log ((N : ℝ) * (|t| + 2))
  have hL_half : (1 / 2 : ℝ) ≤ L := half_le_log_mod_mul_add N t
  set δ : ℝ := 1 / (10000 * L)
  have hδ : 0 < δ := by positivity
  have hδ2 : δ ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hσ1 : 1 < 1 + δ := by linarith
  have hb1 := re_neg_logDeriv_triv_scaled_le (L := L) N hδ hδ2
    (Real.log_le_log (by norm_num) (two_le_mod_mul_add N t))
  have hlhs : -(1 / δ + 1552 * L) ≤ (-deriv (LFunction χ) ((1 + δ : ℝ) : ℂ) /
      LFunction χ ((1 + δ : ℝ) : ℂ)).re := by
    linarith [re_neg_logDeriv_LFunction_one_add_char_nonneg χ hσ1]
  set ρ₁ : ℂ := (β : ℂ) + (t : ℂ) * I
  set ρ₂ : ℂ := (β : ℂ) - (t : ℂ) * I
  have hz₂ : LFunction χ ρ₂ = 0 := by
    rw [show ρ₂ = starRingEnd ℂ ρ₁ by simp [ρ₁, ρ₂, sub_eq_add_neg],
      LFunction_conj_eq (.inl hχ) hχ2, hz, map_zero]
  have hS := re_neg_logDeriv_LFunction_le_of_one_lt_re hχ hσ1 (by linarith) 0 {ρ₁, ρ₂}
    (small_imag_ball_pair hL_half hβ_lo hβ_hi ht_small hz hz₂)
  have hlogN2 : Real.log ((N : ℝ) * (0 + 2)) ≤ L := by
    have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    exact Real.log_le_log (by positivity) (by nlinarith [abs_nonneg t])
  have hS' : (-deriv (LFunction χ) ((1 + δ : ℝ) : ℂ) / LFunction χ ((1 + δ : ℝ) : ℂ)).re ≤
      1746 * L - ∑ ρ ∈ ({ρ₁, ρ₂} : Finset ℂ),
        (analyticOrderNatAt (LFunction χ) ρ : ℝ) * ((((1 + δ : ℝ) : ℂ) - ρ)⁻¹).re := by
    simp only [Complex.ofReal_zero, zero_mul, add_zero, abs_zero] at hS
    exact hS.trans (sub_le_sub (by gcongr) le_rfl)
  exact small_imag_pair_contra_L (fun z => differentiableAt_LFunction χ z (.inr hχ))
    (LFunction_apply_one_ne_zero hχ) hL_half hβ_lo hβ_hi ht0 ht_small hz hz₂ hlhs hS'
    (by norm_num)

/-- **Classical Zero-Free Region for `DirichletCharacter.LFunction`**: for any character `χ` mod `N`
satisfying `χ ^ 2 ≠ 1 ∨ s.im ≠ 0`, `LFunction χ s ≠ 0` whenever
`1 - (1 / 1500000) / Real.log (N * (|s.im| + 2)) ≤ s.re`. -/
theorem LFunction_ne_zero_of_zeroFreeRegion {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} {s : ℂ} (hχ2 : χ ^ 2 ≠ 1 ∨ s.im ≠ 0)
    (hs : 1 - (1 / 1500000 : ℝ) / Real.log ((N : ℝ) * (|s.im| + 2)) ≤ s.re) :
    LFunction χ s ≠ 0 := by
  rcases eq_or_ne χ 1 with rfl | hχ
  · have him0 : s.im ≠ 0 := hχ2.resolve_left (by simp)
    exact LFunction_triv_ne_zero_of_mod_zeroFreeRegion N
      (ne_of_apply_ne Complex.im (by simpa using him0)) hs
  · intro hz
    have hlt1 : s.re < 1 := by
      by_contra hge
      exact LFunction_ne_zero_of_one_le_re χ (.inl hχ) (not_lt.mp hge) hz
    rw [← Complex.re_add_im s] at hz
    by_cases hsq : χ ^ 2 = 1
    · have him0 : s.im ≠ 0 := hχ2.resolve_left (not_not.mpr hsq)
      rcases lt_or_ge |s.im| (1 / (25000 * Real.log ((N : ℝ) * (|s.im| + 2)))) with hlt | hge
      · exact quad_small_imag_contra hχ hsq hs hlt1 him0 hlt hz
      · exact nontriv_three_four_one_contra hχ hs hlt1 (Or.inr hge) hz
    · exact nontriv_three_four_one_contra hχ hs hlt1 (Or.inl hsq) hz

end ZeroFree

/-! ### Landau exceptional-zero uniqueness, simplicity, and Landau–Page theorem -/

section ExceptionalZero

private lemma exceptional_zero_basics {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} {ρ : ℂ} (hχs : χ ≠ 1 ∨ ρ ≠ 1) (hz : LFunction χ ρ = 0)
    (hre : 1 - (1 / 1500000 : ℝ) / Real.log ((N : ℝ) * (|ρ.im| + 2)) ≤ ρ.re) :
    χ ≠ 1 ∧ χ ^ 2 = 1 ∧ ρ.im = 0 ∧ ρ.re < 1 := by
  have hχ : χ ≠ 1 := by
    rintro rfl
    exact LFunction_triv_ne_zero_of_mod_zeroFreeRegion N (hχs.resolve_left (not_not.mpr rfl)) hre hz
  have hlt1 : ρ.re < 1 := by
    by_contra hge
    exact LFunction_ne_zero_of_one_le_re χ (.inl hχ) (not_lt.mp hge) hz
  have hpair : χ ^ 2 = 1 ∧ ρ.im = 0 := by
    by_contra hnot
    rw [not_and_or] at hnot
    exact LFunction_ne_zero_of_zeroFreeRegion hnot hre hz
  exact ⟨hχ, hpair.1, hpair.2, hlt1⟩

private lemma real_zero_pole_sum_le {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) (S : Finset ℝ)
    (hS : ∀ β ∈ S, 1 - (1 / 1500000 : ℝ) / Real.log ((N : ℝ) * 2) ≤ β ∧ β < 1 ∧
      LFunction χ β = 0) :
    (75 * 20000 / 76 : ℝ) * Real.log ((N : ℝ) * 2) *
        ∑ β ∈ S, (analyticOrderNatAt (LFunction χ) (β : ℂ) : ℝ) ≤
      1746 * Real.log ((N : ℝ) * 2) -
        (-deriv (LFunction χ) ((1 + 1 / (20000 * Real.log ((N : ℝ) * 2)) : ℝ) : ℂ) /
          LFunction χ ((1 + 1 / (20000 * Real.log ((N : ℝ) * 2)) : ℝ) : ℂ)).re := by
  set L₀ : ℝ := Real.log ((N : ℝ) * 2)
  set δ : ℝ := 1 / (20000 * L₀)
  have hL₀ : (1 / 2 : ℝ) ≤ L₀ := by simpa using half_le_log_mod_mul_add N 0
  have hδ : 0 < δ := by positivity
  have hσ2 : 1 + δ ≤ 3 / 2 := by
    have hδ_half : δ ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  set S' : Finset ℂ := S.image Complex.ofReal
  have hball : ∀ ρ ∈ S', ρ ∈ ball ((3 / 2 : ℝ) + (0 : ℝ) * I) (3 / 4) ∧ LFunction χ ρ = 0 := by
    intro ρ hρ
    obtain ⟨β, hβS, rfl⟩ := Finset.mem_image.mp hρ
    obtain ⟨hlo, hhi, hz⟩ := hS β hβS
    have hmb := mem_ball_three_halves_of_near_one (t := 0) (t₀ := 0) hL₀ hlo hhi (by norm_num)
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at hmb ⊢
    exact ⟨hmb, hz⟩
  have hbd := re_neg_logDeriv_LFunction_le_of_one_lt_re hχ (by linarith : 1 < 1 + δ) hσ2 0 S'
    hball
  have hsum_ge : (75 / 76 : ℝ) / δ * ∑ β ∈ S, (analyticOrderNatAt (LFunction χ) (β : ℂ) : ℝ) ≤
      ∑ ρ ∈ S', (analyticOrderNatAt (LFunction χ) ρ : ℝ) *
        ((((1 + δ : ℝ) : ℂ) + (0 : ℂ) * I - ρ)⁻¹).re := by
    rw [Finset.sum_image (fun a _ b _ h => Complex.ofReal_injective h), Finset.mul_sum]
    refine Finset.sum_le_sum fun β hβS => ?_
    obtain ⟨hlo, hhi, _⟩ := hS β hβS
    have hgap : 1 + δ - β ≤ (76 / 75) * δ := by
      calc 1 + δ - β ≤ δ + (1 / 1500000 : ℝ) / L₀ := by linarith
        _ = (76 / 75) * δ := by
          simp only [δ]
          ring
    have hsub_β : ((1 + δ : ℝ) : ℂ) + (0 : ℂ) * I - (β : ℂ) = ((1 + δ - β : ℝ) : ℂ) := by
      push_cast
      ring
    have hinv : (75 / 76 : ℝ) / δ ≤ ((((1 + δ : ℝ) : ℂ) + (0 : ℂ) * I - (β : ℂ))⁻¹).re := by
      rw [hsub_β, ← Complex.ofReal_inv, Complex.ofReal_re,
        show (75 / 76 : ℝ) / δ = ((76 / 75 : ℝ) * δ)⁻¹ by ring]
      exact inv_anti₀ (by linarith) hgap
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg _)
  have h75 : (75 / 76 : ℝ) / δ = (75 * 20000 / 76 : ℝ) * L₀ := by
    simp only [δ]
    rw [div_eq_mul_one_div, one_div_one_div]
    ring
  simp only [Complex.ofReal_zero, zero_mul, add_zero, zero_add, abs_zero] at hbd hsum_ge
  rw [h75] at hsum_ge
  rw [show Real.log ((N : ℝ) * 2) = L₀ from rfl] at hbd
  linarith

private lemma exceptional_zero_triv_setup (N : ℕ) [NeZero N] :
    (1 / 2 : ℝ) ≤ Real.log ((N : ℝ) * 2) ∧
      1 < 1 + 1 / (20000 * Real.log ((N : ℝ) * 2)) ∧
      1 + 1 / (20000 * Real.log ((N : ℝ) * 2)) ≤ 3 / 2 ∧
      (-deriv (LFunction (1 : DirichletCharacter ℂ N))
          ((1 + 1 / (20000 * Real.log ((N : ℝ) * 2)) : ℝ) : ℂ) /
        LFunction (1 : DirichletCharacter ℂ N)
          ((1 + 1 / (20000 * Real.log ((N : ℝ) * 2)) : ℝ) : ℂ)).re ≤
        21552 * Real.log ((N : ℝ) * 2) := by
  set L₀ : ℝ := Real.log ((N : ℝ) * 2)
  have hL₀ : (1 / 2 : ℝ) ≤ L₀ := by simpa using half_le_log_mod_mul_add N 0
  set δ : ℝ := 1 / (20000 * L₀)
  have hδ : 0 < δ := by positivity
  have hδ2 : δ ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hb1 := re_neg_logDeriv_triv_scaled_le (L := L₀) N hδ hδ2
    (Real.log_le_log (by norm_num) (by simpa using two_le_mod_mul_add N 0))
  have hinv : (1 / δ : ℝ) = 20000 * L₀ := by
    simp only [δ]
    rw [one_div_one_div]
  exact ⟨hL₀, by linarith, by linarith, by linarith⟩

private lemma exceptional_zero_same_char_unique {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {β₁ β₂ : ℝ}
    (hβ₁ : 1 - (1 / 1500000 : ℝ) / Real.log ((N : ℝ) * 2) ≤ β₁) (hβ₁_lt : β₁ < 1)
    (hβ₂ : 1 - (1 / 1500000 : ℝ) / Real.log ((N : ℝ) * 2) ≤ β₂) (hβ₂_lt : β₂ < 1)
    (hz₁ : LFunction χ β₁ = 0) (hz₂ : LFunction χ β₂ = 0) :
    β₁ = β₂ ∧ analyticOrderNatAt (LFunction χ) β₁ = 1 := by
  obtain ⟨hL₀, hσ1, _, hb1⟩ := exceptional_zero_triv_setup N
  set L₀ : ℝ := Real.log ((N : ℝ) * 2)
  have h1c := re_neg_logDeriv_LFunction_one_add_char_nonneg χ hσ1
  have hcontra_of_two : ∀ S : Finset ℝ,
      (∀ β ∈ S, 1 - (1 / 1500000 : ℝ) / L₀ ≤ β ∧ β < 1 ∧ LFunction χ β = 0) →
      (2 : ℝ) ≤ ∑ β ∈ S, (analyticOrderNatAt (LFunction χ) (β : ℂ) : ℝ) → False := by
    intro S hS hge2
    have hpole := real_zero_pole_sum_le hχ S hS
    have h150 : (150 * 20000 / 76 : ℝ) * L₀ ≤ (75 * 20000 / 76 : ℝ) * L₀ *
        ∑ β ∈ S, (analyticOrderNatAt (LFunction χ) (β : ℂ) : ℝ) := by
      calc (150 * 20000 / 76 : ℝ) * L₀ = (75 * 20000 / 76 : ℝ) * L₀ * 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hge2 (by positivity)
    linarith
  have hm1 := one_le_analyticOrderNatAt_of_entire
    (fun z => differentiableAt_LFunction χ z (.inr hχ)) (LFunction_apply_one_ne_zero hχ) hz₁
  have heq : β₁ = β₂ := by
    by_contra hne
    have hm2 := one_le_analyticOrderNatAt_of_entire
      (fun z => differentiableAt_LFunction χ z (.inr hχ)) (LFunction_apply_one_ne_zero hχ) hz₂
    refine hcontra_of_two {β₁, β₂} (fun β hβ => ?_) ?_
    · rcases Finset.mem_insert.mp hβ with rfl | hβ'
      · exact ⟨hβ₁, hβ₁_lt, hz₁⟩
      · obtain rfl := Finset.mem_singleton.mp hβ'
        exact ⟨hβ₂, hβ₂_lt, hz₂⟩
    · rw [Finset.sum_pair hne]
      linarith
  refine ⟨heq, ?_⟩
  have hlt2 : analyticOrderNatAt (LFunction χ) β₁ < 2 := by
    by_contra hge2
    refine hcontra_of_two {β₁} (fun β hβ => ?_) ?_
    · obtain rfl := Finset.mem_singleton.mp hβ
      exact ⟨hβ₁, hβ₁_lt, hz₁⟩
    · rw [Finset.sum_singleton]
      exact_mod_cast not_lt.mp hge2
  have hm1_nat : 1 ≤ analyticOrderNatAt (LFunction χ) β₁ := by exact_mod_cast hm1
  omega

private lemma exceptional_zero_distinct_char_contra {N : ℕ} [NeZero N]
    {χ₁ χ₂ : DirichletCharacter ℂ N} (hχ₁ : χ₁ ≠ 1) (hχ₂ : χ₂ ≠ 1)
    (hq₁ : χ₁ ^ 2 = 1) (hq₂ : χ₂ ^ 2 = 1) (hne : χ₁ ≠ χ₂) {β₁ β₂ : ℝ}
    (hβ₁ : 1 - (1 / 1500000 : ℝ) / Real.log ((N : ℝ) * 2) ≤ β₁) (hβ₁_lt : β₁ < 1)
    (hβ₂ : 1 - (1 / 1500000 : ℝ) / Real.log ((N : ℝ) * 2) ≤ β₂) (hβ₂_lt : β₂ < 1)
    (hz₁ : LFunction χ₁ β₁ = 0) (hz₂ : LFunction χ₂ β₂ = 0) : False := by
  obtain ⟨hL₀, hσ1, hσ2, hb1⟩ := exceptional_zero_triv_setup N
  set L₀ : ℝ := Real.log ((N : ℝ) * 2)
  set δ : ℝ := 1 / (20000 * L₀)
  have hprod_ne : χ₁ * χ₂ ≠ 1 := fun h => hne (by
    calc χ₁ = χ₁ * 1 := (mul_one χ₁).symm
      _ = χ₁ * (χ₂ * χ₂) := by rw [← sq, hq₂]
      _ = (χ₁ * χ₂) * χ₂ := (mul_assoc _ _ _).symm
      _ = χ₂ := by rw [h, one_mul])
  have h2q := re_neg_logDeriv_LFunction_two_quad_nonneg (χ₂ := χ₂) hq₁ hσ1
  have hb_each : ∀ {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {β : ℝ},
      1 - (1 / 1500000 : ℝ) / L₀ ≤ β → β < 1 → LFunction χ β = 0 →
      (-deriv (LFunction χ) ((1 + δ : ℝ) : ℂ) / LFunction χ ((1 + δ : ℝ) : ℂ)).re ≤
        (1746 - 75 * 20000 / 76) * L₀ := fun {χ} hχ {β} hlo hhi hz => by
    have hp := real_zero_pole_sum_le hχ ({β} : Finset ℝ) fun b hb => by
      obtain rfl := Finset.mem_singleton.mp hb
      exact ⟨hlo, hhi, hz⟩
    rw [Finset.sum_singleton] at hp
    have hm := one_le_analyticOrderNatAt_of_entire
      (fun z => differentiableAt_LFunction χ z (.inr hχ)) (LFunction_apply_one_ne_zero hχ) hz
    have h75 : (75 * 20000 / 76 : ℝ) * L₀ ≤
        (75 * 20000 / 76 : ℝ) * L₀ * (analyticOrderNatAt (LFunction χ) (β : ℂ) : ℝ) :=
      le_mul_of_one_le_right (by positivity) hm
    linarith
  have hb2 := hb_each hχ₁ hβ₁ hβ₁_lt hz₁
  have hb3 := hb_each hχ₂ hβ₂ hβ₂_lt hz₂
  have hb4 := re_neg_logDeriv_LFunction_le_of_one_lt_re hprod_ne hσ1 hσ2 0 ∅ (by simp)
  simp only [Finset.sum_empty, sub_zero, Complex.ofReal_zero, zero_mul, add_zero, zero_add,
    abs_zero] at hb4
  linarith

/-- **Landau's Exceptional-Zero Uniqueness and Simplicity Theorem**: across all Dirichlet
characters `χ` modulo `N`, there is at most one pair `(χ, ρ)` (with `χ ≠ 1 ∨ ρ ≠ 1`) satisfying
`LFunction χ ρ = 0` and `1 - (1 / 1500000) / Real.log (N * (|ρ.im| + 2)) ≤ ρ.re`; any such
pair has `χ ≠ 1`, `χ ^ 2 = 1`, `ρ.im = 0`, `ρ.re < 1`, and simple zero `analyticOrderNatAt = 1`. -/
theorem exceptional_zero_unique_and_simple (N : ℕ) [NeZero N] :
    ∀ (χ₁ χ₂ : DirichletCharacter ℂ N) (ρ₁ ρ₂ : ℂ),
      (χ₁ ≠ 1 ∨ ρ₁ ≠ 1) → (χ₂ ≠ 1 ∨ ρ₂ ≠ 1) →
      LFunction χ₁ ρ₁ = 0 → LFunction χ₂ ρ₂ = 0 →
      1 - (1 / 1500000 : ℝ) / Real.log ((N : ℝ) * (|ρ₁.im| + 2)) ≤ ρ₁.re →
      1 - (1 / 1500000 : ℝ) / Real.log ((N : ℝ) * (|ρ₂.im| + 2)) ≤ ρ₂.re →
      χ₁ = χ₂ ∧ ρ₁ = ρ₂ ∧ χ₁ ≠ 1 ∧ χ₁ ^ 2 = 1 ∧ ρ₁.im = 0 ∧ ρ₁.re < 1 ∧
        analyticOrderNatAt (LFunction χ₁) ρ₁ = 1 := by
  intro χ₁ χ₂ ρ₁ ρ₂ hχs₁ hχs₂ hz₁ hz₂ hre₁ hre₂
  obtain ⟨hχ₁, hq₁, him₁, hlt₁⟩ := exceptional_zero_basics hχs₁ hz₁ hre₁
  obtain ⟨hχ₂, hq₂, him₂, hlt₂⟩ := exceptional_zero_basics hχs₂ hz₂ hre₂
  have hρ₁_eq : ρ₁ = (ρ₁.re : ℂ) := Complex.ext rfl (by simp [him₁])
  have hρ₂_eq : ρ₂ = (ρ₂.re : ℂ) := Complex.ext rfl (by simp [him₂])
  rw [him₁, abs_zero, zero_add] at hre₁
  rw [him₂, abs_zero, zero_add] at hre₂
  rw [hρ₁_eq] at hz₁
  rw [hρ₂_eq] at hz₂
  have hχ_eq : χ₁ = χ₂ := by
    by_contra hne
    exact exceptional_zero_distinct_char_contra hχ₁ hχ₂ hq₁ hq₂ hne hre₁ hlt₁ hre₂ hlt₂ hz₁ hz₂
  subst hχ_eq
  obtain ⟨hβ_eq, hord⟩ := exceptional_zero_same_char_unique hχ₁ hre₁ hlt₁ hre₂ hlt₂ hz₁ hz₂
  exact ⟨rfl, by rw [hρ₁_eq, hρ₂_eq, hβ_eq], hχ₁, hq₁, him₁, hlt₁, by simpa [← hρ₁_eq] using hord⟩

/-- **Landau–Page Two-Primitive-Characters Theorem**: two distinct nontrivial primitive
characters `χ₁ mod q₁` and `χ₂ mod q₂` cannot both have real zeros in
`[1 - (1 / 3000000) / Real.log (q₁ * q₂), 1)` (and any such zero forces the character to be
quadratic). -/
theorem two_primitive_quad_exceptional_zero_free {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂}
    (hp₁ : χ₁.IsPrimitive) (hp₂ : χ₂.IsPrimitive)
    (hne₁ : χ₁ ≠ 1) (hne₂ : χ₂ ≠ 1)
    (hdiff : (⟨q₁, χ₁⟩ : Σ q : ℕ, DirichletCharacter ℂ q) ≠ ⟨q₂, χ₂⟩)
    {β₁ β₂ : ℝ} (hβ₁ : LFunction χ₁ β₁ = 0) (hβ₂ : LFunction χ₂ β₂ = 0) :
    min β₁ β₂ < 1 - (1 / 3000000 : ℝ) / Real.log ((q₁ : ℝ) * q₂) := by
  by_contra hnot
  have hge := le_min_iff.mp (not_lt.mp hnot)
  set ψ₁ : DirichletCharacter ℂ (q₁ * q₂) := changeLevel (q₁.dvd_mul_right q₂) χ₁
  set ψ₂ : DirichletCharacter ℂ (q₁ * q₂) := changeLevel (q₂.dvd_mul_left q₁) χ₂
  have hψ_ne : ψ₁ ≠ ψ₂ := fun heq => by
    have hq_eq : q₁ = q₂ := by
      have hcond := congrArg conductor heq
      rw [conductor_changeLevel, conductor_changeLevel, hp₁, hp₂] at hcond
      exact hcond
    subst hq_eq
    exact hdiff (congrArg (Sigma.mk q₁) (changeLevel_injective (q₁.dvd_mul_right q₁) heq))
  have hq₁_ge3 :=
    Cslib.ForMathlib.NumberTheory.PolyaVinogradov.three_le_of_dirichletCharacter_ne_one hne₁
  have hq₂_ge3 :=
    Cslib.ForMathlib.NumberTheory.PolyaVinogradov.three_le_of_dirichletCharacter_ne_one hne₂
  have hlog_le : Real.log (((q₁ * q₂ : ℕ) : ℝ) * 2) ≤ 2 * Real.log ((q₁ : ℝ) * q₂) := by
    have hq1 : (3 : ℝ) ≤ q₁ := by exact_mod_cast hq₁_ge3
    have hq2 : (3 : ℝ) ≤ q₂ := by exact_mod_cast hq₂_ge3
    have hab : (9 : ℝ) ≤ (q₁ : ℝ) * q₂ := by nlinarith
    have hmul : (((q₁ * q₂ : ℕ) : ℝ) * 2) ≤ ((q₁ : ℝ) * q₂) ^ 2 := by
      rw [Nat.cast_mul]
      nlinarith
    calc Real.log (((q₁ * q₂ : ℕ) : ℝ) * 2)
        ≤ Real.log (((q₁ : ℝ) * q₂) ^ 2) := Real.log_le_log (by positivity) hmul
      _ = 2 * Real.log ((q₁ : ℝ) * q₂) := by
        rw [Real.log_pow]
        norm_num
  have hre_from : ∀ β : ℝ, 1 - (1 / 3000000 : ℝ) / Real.log ((q₁ : ℝ) * q₂) ≤ β →
      1 - (1 / 1500000 : ℝ) / Real.log (((q₁ * q₂ : ℕ) : ℝ) * (|(β : ℂ).im| + 2)) ≤
        (β : ℂ).re := fun β hβ => by
    have hL2 : (1 / 2 : ℝ) ≤ Real.log (((q₁ * q₂ : ℕ) : ℝ) * 2) := by
      simpa using half_le_log_mod_mul_add (q₁ * q₂) 0
    have hd : (1 / 3000000 : ℝ) / Real.log ((q₁ : ℝ) * q₂) ≤
        (1 / 1500000 : ℝ) / Real.log (((q₁ * q₂ : ℕ) : ℝ) * 2) := by
      rw [show (1 / 3000000 : ℝ) / Real.log ((q₁ : ℝ) * q₂) =
        (1 / 1500000 : ℝ) / (2 * Real.log ((q₁ : ℝ) * q₂)) by ring]
      exact div_le_div_of_nonneg_left (by norm_num) (by linarith) hlog_le
    simpa only [Complex.ofReal_re, Complex.ofReal_im, abs_zero, zero_add] using by linarith
  have hψ₁_nz : ψ₁ ≠ 1 := fun h => hne₁ ((changeLevel_eq_one_iff (q₁.dvd_mul_right q₂)).mp h)
  have hψ₂_nz : ψ₂ ≠ 1 := fun h => hne₂ ((changeLevel_eq_one_iff (q₂.dvd_mul_left q₁)).mp h)
  have hz₁' : LFunction ψ₁ β₁ = 0 := by
    rw [LFunction_changeLevel (q₁.dvd_mul_right q₂) χ₁ (.inl hne₁), hβ₁, zero_mul]
  have hz₂' : LFunction ψ₂ β₂ = 0 := by
    rw [LFunction_changeLevel (q₂.dvd_mul_left q₁) χ₂ (.inl hne₂), hβ₂, zero_mul]
  exact hψ_ne (exceptional_zero_unique_and_simple (q₁ * q₂) ψ₁ ψ₂ β₁ β₂
    (.inl hψ₁_nz) (.inl hψ₂_nz) hz₁' hz₂' (hre_from β₁ hge.1) (hre_from β₂ hge.2)).1

end ExceptionalZero

/-! ### Explicit `‖-L'/L(s, χ)‖` upper bounds in the zero-free region -/

section LogDerivNormThreeHalves
open scoped LSeries.notation

private lemma norm_neg_logDeriv_LFunction_three_halves_le {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 3 / 2 ≤ s.re) :
    ‖-deriv (LFunction χ) s / LFunction χ s‖ ≤ 1554 := by
  have hs1 : 1 < s.re := by linarith
  rw [neg_logDeriv_LFunction_eq_LSeries χ hs1]
  have h32 : (1 : ℝ) < ((3 / 2 : ℝ) : ℂ).re := by norm_num
  have hsum_bd := re_neg_logDeriv_LFunction_triv_real_le 1 (by norm_num : (1 : ℝ) < 3 / 2) le_rfl
  rw [DirichletCharacter.LFunction_modOne_eq] at hsum_bd
  have hts_z := Complex.reCLM.summable (ArithmeticFunction.LSeriesSummable_vonMangoldt h32)
  have hser : (-deriv riemannZeta (3 / 2 : ℝ) / riemannZeta (3 / 2 : ℝ)).re =
      ∑' n : ℕ, (LSeries.term ↗ArithmeticFunction.vonMangoldt (3 / 2 : ℝ) n).re := by
    rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div h32, LSeries,
      Complex.re_tsum (ArithmeticFunction.LSeriesSummable_vonMangoldt h32)]
  have hts := (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs1).norm
  have hle_tsum : ‖LSeries (↗χ * ↗ArithmeticFunction.vonMangoldt) s‖ ≤
      ∑' n : ℕ, (LSeries.term ↗ArithmeticFunction.vonMangoldt (3 / 2 : ℝ) n).re := by
    refine (norm_tsum_le_tsum_norm hts).trans (hts.tsum_le_tsum (fun n => ?_) hts_z)
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
      rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, Pi.mul_apply, norm_div, norm_mul,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
        Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hpos.le, ← Complex.ofReal_div,
        Complex.ofReal_re]
      calc ‖χ (n : ZMod N)‖ * ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s.re
          ≤ 1 * ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (3 / 2 : ℝ) := by
            gcongr
            exact χ.norm_le_one (n : ZMod N)
        _ = ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (3 / 2 : ℝ) := by simp
  have hlog2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  linarith [hle_tsum, hser, hsum_bd, hlog2, show (3 / 2 - 1 : ℝ)⁻¹ = 2 by norm_num]

end LogDerivNormThreeHalves

section LogDerivNormBounds

private lemma norm_neg_logDeriv_LFunction_le_of_zeroFree {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {s : ℂ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    (hs : 1 - ε / 2 ≤ s.re)
    (hzeros : ∀ z ∈ ball ((3 / 2 : ℝ) + (s.im : ℂ) * I) (3 / 4), LFunction χ z = 0 → z.re ≤ 1 - ε) :
    ‖-deriv (LFunction χ) s / LFunction χ s‖ ≤
      3618 * Real.log ((N : ℝ) * (|s.im| + 2)) / ε := by
  set L : ℝ := Real.log ((N : ℝ) * (|s.im| + 2))
  have hL_half : (1 / 2 : ℝ) ≤ L := half_le_log_mod_mul_add N s.im
  rcases le_or_gt (3 / 2 : ℝ) s.re with hs_ge | hs_lt
  · have h1554 := norm_neg_logDeriv_LFunction_three_halves_le χ hs_ge
    have hLε : (1 : ℝ) ≤ L / ε := (one_le_div hε0).mpr (by linarith)
    exact h1554.trans (by nlinarith [show 3618 * L / ε = 3618 * (L / ε) by ring])
  · set s₀ : ℂ := (3 / 2 : ℝ) + (s.im : ℂ) * I
    set X : ℝ := (N : ℝ) * (|s.im| + 2)
    have hX : 2 ≤ X := two_le_mod_mul_add N s.im
    have hg0_ge := norm_LFunction_three_halves_ge χ s.im
    have hg0 : LFunction χ s₀ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hw_ball : s ∈ closedBall s₀ (5 / 8 * 1) := by
      have hs_sub : s - s₀ = ((s.re - 3 / 2 : ℝ) : ℂ) := by apply Complex.ext <;> simp [s₀]
      rw [mem_closedBall, dist_eq_norm, hs_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    have hsep : ∀ z ∈ ball s₀ (3 / 4 * 1), LFunction χ z = 0 → ε / 2 ≤ ‖s - z‖ := fun z hz hgz => by
      have hre : ε / 2 ≤ s.re - z.re := by linarith [hzeros z (by simpa using hz) hgz]
      exact hre.trans (by
        simpa [Complex.sub_re] using (Complex.abs_re_le_norm (s - z)).trans' (le_abs_self _))
    have hld := Cslib.ForMathlib.Complex.norm_neg_logDeriv_le_of_ball
      (fun z _ => (differentiableAt_LFunction χ z (.inr hχ)).differentiableWithinAt) hg0
      (fun z hz => shifted_strip_norm_le hχ s.im hz) hw_ball (half_pos hε0) (by linarith) hsep
    have hlog_bd := log_div_le_mul_log (M₀ := 41) (k := 7) hX (by norm_num) hg0_ge (by norm_num)
      (by norm_num)
    change Real.log (41 * X ^ 2 / ‖LFunction χ s₀‖) ≤ (7 + 2 : ℝ) * L at hlog_bd
    calc ‖-deriv (LFunction χ) s / LFunction χ s‖
        ≤ 201 * Real.log (41 * X ^ 2 / ‖LFunction χ s₀‖) / (ε / 2) := hld
      _ ≤ 201 * ((7 + 2 : ℝ) * L) / (ε / 2) := by gcongr
      _ = 3618 * L / ε := by ring

/-- **Explicit `O((log (N * (|s.im| + 2)))^2)` upper bound for `‖-L'/L(s, χ)‖`**:
if `χ ≠ 1`, either `χ ^ 2 ≠ 1`, `3 / 4 ≤ |s.im|`, or `LFunction χ` has no real zero in
`(1 - (1 / 3000000) / log (N * (|s.im| + 2)), 1)`, and
`1 - (1 / 6000000) / log (N * (|s.im| + 2)) ≤ s.re`, then
`‖-deriv (LFunction χ) s / LFunction χ s‖ ≤ 10854000000 * (Real.log (N * (|s.im| + 2))) ^ 2`. -/
theorem norm_neg_logDeriv_LFunction_le {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {s : ℂ}
    (hno_ex : χ ^ 2 ≠ 1 ∨ 3 / 4 ≤ |s.im| ∨ ∀ β : ℝ,
      1 - (1 / 3000000 : ℝ) / Real.log ((N : ℝ) * (|s.im| + 2)) < β → β < 1 →
        LFunction χ β ≠ 0)
    (hs : 1 - (1 / 6000000 : ℝ) / Real.log ((N : ℝ) * (|s.im| + 2)) ≤ s.re) :
    ‖-deriv (LFunction χ) s / LFunction χ s‖ ≤
      10854000000 * (Real.log ((N : ℝ) * (|s.im| + 2))) ^ 2 := by
  set L : ℝ := Real.log ((N : ℝ) * (|s.im| + 2))
  have hL_half : (1 / 2 : ℝ) ≤ L := half_le_log_mod_mul_add N s.im
  set ε : ℝ := (1 / 3000000 : ℝ) / L
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 4 := (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL_half).trans
    (by norm_num)
  have hzeros : ∀ z ∈ ball ((3 / 2 : ℝ) + (s.im : ℂ) * I) (3 / 4), LFunction χ z = 0 →
      z.re ≤ 1 - ε := fun z hz hgz => by
    by_contra hgt
    have hz_gt : 1 - ε < z.re := not_le.mp hgt
    have hz_lt1 : z.re < 1 := by
      by_contra hge
      exact LFunction_ne_zero_of_one_le_re χ (.inl hχ) (not_lt.mp hge) hgz
    have him : |z.im - s.im| < 3 / 4 := by
      rw [mem_ball, dist_eq_norm] at hz
      simpa using (Complex.abs_im_le_norm (z - ((3 / 2 : ℝ) + (s.im : ℂ) * I))).trans_lt
        (by simpa using hz)
    have hlogz := log_mod_mul_add_le_two_mul N (t := s.im) (u := z.im) (by
      have htri : |z.im| ≤ |z.im - s.im| + |s.im| := by simpa using abs_add_le (z.im - s.im) s.im
      linarith [abs_nonneg s.im])
    have hd : ε ≤ (1 / 1500000 : ℝ) / Real.log ((N : ℝ) * (|z.im| + 2)) := by
      rw [show ε = (1 / 1500000 : ℝ) / (2 * L) from (by ring : (1 / 3000000 : ℝ) / L = _)]
      exact div_le_div_of_nonneg_left (by norm_num) (by linarith [half_le_log_mod_mul_add N z.im])
        hlogz
    have hz_zf : 1 - (1 / 1500000 : ℝ) / Real.log ((N : ℝ) * (|z.im| + 2)) ≤ z.re := by linarith
    by_cases him0 : z.im = 0
    · rcases hno_ex with hsq | him_ge | hno
      · exact LFunction_ne_zero_of_zeroFreeRegion (.inl hsq) hz_zf hgz
      · simp only [him0, zero_sub, abs_neg] at him
        linarith
      · rw [show z = (z.re : ℂ) from Complex.ext rfl (by simp [him0])] at hgz
        exact hno z.re hz_gt hz_lt1 hgz
    · exact LFunction_ne_zero_of_zeroFreeRegion (.inr him0) hz_zf hgz
  have hbd := norm_neg_logDeriv_LFunction_le_of_zeroFree hχ hε0 hε1
    (by linarith [show ((1 / 3000000 : ℝ) / L) / 2 = (1 / 6000000 : ℝ) / L by ring]) hzeros
  calc ‖-deriv (LFunction χ) s / LFunction χ s‖ ≤ 3618 * L / ε := hbd
    _ = 10854000000 * L ^ 2 := by
      simp only [ε]
      field_simp [(by linarith : 0 < L).ne']
      ring

end LogDerivNormBounds

/-! ### Non-vacuity check with `ZMod.χ₄` -/

private example :
    let χ₄ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
    χ₄ ≠ 1 ∧ χ₄ ^ 2 = 1 ∧
      LFunction χ₄ (Complex.ofReal (1 - (1 / 1500000 : ℝ) / Real.log 12) + (1 : ℂ) * I) ≠ 0 := by
  let χ₄ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  have hne : χ₄ ≠ 1 := fun h1 => by
    have hval := congrArg (fun (f : DirichletCharacter ℂ 4) => f (3 : ZMod 4)) h1
    simp [χ₄, ZMod.χ₄, MulChar.one_apply (by decide : IsUnit (3 : ZMod 4))] at hval
    norm_num at hval
  have hsq : χ₄ ^ 2 = 1 := MulChar.isQuadratic_iff_sq_eq_one.mp fun x => by
    rcases ZMod.isQuadratic_χ₄ (x : ZMod 4) with h | h | h <;>
      simp [χ₄, MulChar.ringHomComp_apply, h]
  refine ⟨hne, hsq, LFunction_ne_zero_of_zeroFreeRegion (.inr ?_) ?_⟩
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.one_re, Complex.I_im,
      mul_one, Complex.one_im, Complex.I_re, mul_zero, add_zero, zero_add]
    exact one_ne_zero
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.one_re, Complex.I_re,
      mul_zero, Complex.one_im, Complex.I_im, mul_one, sub_self, add_zero,
      Complex.add_im, Complex.ofReal_im, Complex.mul_im, zero_add, abs_one]
    norm_num

end Cslib.ForMathlib.NumberTheory.DirichletL
