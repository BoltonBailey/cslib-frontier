/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/
module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.PortImmittance
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ImaginaryAxisLogIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.Order.Polynomial

/-!
# The Bode–Fano integral

Bode's limit on broadband matching (#11354, milestone 2). Let `W(s) = a s + G(s)` with `a > 0` and
`G = n / d` a rational function with real coefficients that is **positive real**: `d(s) ≠ 0` and
`Re G(s) ≥ 0` for `Re s > 0`. Then the reflection coefficient `ρ = (W - 1) / (W + 1)` satisfies

  `∫₀^∞ log (1 / |ρ(iω)|) dω ≤ π / a`,

and the integrand is integrable on `(0, ∞)` (`BodeFano.integral_returnLoss_le`).

* **Parallel `R–C` load** (`Immittance.PositiveReal.integral_returnLoss_parallelRC_le`): a
  resistor `R` in parallel with a capacitor `C`, driven through the rest of the circuit with
  positive-real admittance `Y'`. With `Z = 1 / (sC + Y')` and `ρ = (R - Z) / (R + Z)`, the bound
  is `π / (RC)` ([Bode 1945, §16.3, pp. 363–367][Bode1945], where `ρ` is this reflection
  coefficient between `R` and `Z`). Here `W = R (sC + Y')`. [Pozar 2012, §5.9, Eq.
  (5.79)][Pozar2012] states the same bound for the reflection coefficient `Γ` at the source of a
  lossless matching network; the link `|ρ(iω)| = |Γ(iω)|` (Bode's Eq. (16-8)) is #11354 milestone 1
  and is not proved here.
* **Series `R–L` load** (`Immittance.PositiveReal.integral_returnLoss_seriesRL_le`):
  `Z = sL + Z'` with `Z'` positive real and `ρ = (Z - R) / (Z + R)` give `π R / L`. Here
  `W = Z / R`.
* **Flat-band corollaries** (`BodeFano.mul_log_le_of_norm_le`,
  `Immittance.PositiveReal.parallelRC_band_le`, `Immittance.PositiveReal.seriesRL_band_le`):
  bounding `|ρ| ≤ Γ₀` away from denominator zeros on `[ω₁, ω₂] ⊆ [0, ∞)` gives
  `(ω₂ - ω₁) log (1 / Γ₀) ≤ π / a`, and in hertz `2 (f₂ - f₁) R C log (1 / Γ₀) ≤ 1` and
  `2 (f₂ - f₁) L log (1 / Γ₀) ≤ R`.

## Proof

Write `W = x / d` with `x = a X d + n`, so `ρ = Q / P` with `P = x + d` and `Q = x - d`. On the
imaginary axis `log (1 / |ρ|) = log |P| - log |Q|` away from finitely many points. `P` and `Q` have
the same degree and leading coefficient, so `Polynomial.tendsto_integral_log_norm_sub` gives the
symmetric integral over `ℝ` as `π (Σ_P |Re p| - Σ_Q |Re q|)`. Every root of `P` lies in
`Re s ≤ 0`, because `W(s) = -1` is impossible where `Re W(s) ≥ a Re s > 0`. Vieta's formula
(`Polynomial.sum_abs_re_roots_sub_le`) then bounds the limit by `2π d_{m-1} / x_m`, where `m` is
the degree of `x`, and `d_{m-1} / x_m ≤ 1 / a` because the leading coefficient of `G` at a pole at
infinity is nonnegative. The integrand is even (real coefficients) and nonnegative
(`|Q(iω)| ≤ |P(iω)|`, since `Re G ≥ 0` extends to the axis by continuity), which gives
integrability on `(0, ∞)` and halves the symmetric integral.

The equality form of Bode (the integral equals `π / a` minus `π Σ Re zⱼ` over the zeros `zⱼ` of `ρ`
in `Re s > 0`, when `G` has no pole at infinity) is the slack in
`Polynomial.sum_abs_re_roots_sub_le` and is not stated here (#11354).

## Representations

`G` is given by a numerator and denominator, and positive realness is asked of that
representation: `d(s) ≠ 0` on `Re s > 0`. A positive-real function written with a common factor
that vanishes in `Re s > 0` must be reduced first. Common factors elsewhere are allowed. An open
circuit for the rest of the circuit is the admittance `Y' = 0`.
-/

public section

open Real Filter Topology MeasureTheory Polynomial Set intervalIntegral
open Complex (I)

namespace Cslib.Electrical

namespace BodeFano

variable {a : ℝ} {n d : ℝ[X]}

/-- Positive realness of `n / d`, asked of this representation: `d` has no zero and `Re (n / d)`
is nonnegative in the open right half-plane. -/
@[expose] def PositiveRealPair (n d : ℝ[X]) : Prop :=
  ∀ s : ℂ, 0 < s.re → aeval s d ≠ 0 ∧ 0 ≤ (aeval s n / aeval s d).re

private theorem ne_zero_of_pr (hpr : PositiveRealPair n d) : d ≠ 0 := fun h =>
  (hpr 1 (by simp)).1 (by simp [h])

private theorem re_mul_conj_nonneg (hpr : PositiveRealPair n d) {s : ℂ} (hs : 0 < s.re) :
    0 ≤ (aeval s n * (starRingEnd ℂ) (aeval s d)).re := by
  obtain ⟨hd, hre⟩ := hpr s hs
  have h : aeval s n * (starRingEnd ℂ) (aeval s d) =
      aeval s n / aeval s d * (aeval s d * (starRingEnd ℂ) (aeval s d)) := by field_simp
  simpa [h, Complex.mul_conj, Complex.mul_re] using
    mul_nonneg hre (Complex.normSq_nonneg (aeval s d))

/-- `Re (n conj d) ≥ 0` extends from `Re s > 0` to the imaginary axis by continuity. -/
private theorem re_mul_conj_nonneg_axis (hpr : PositiveRealPair n d) (ω : ℝ) :
    0 ≤ (aeval ((ω : ℂ) * I) n * (starRingEnd ℂ) (aeval ((ω : ℂ) * I) d)).re := by
  have hc : Continuous fun ε : ℝ =>
      (aeval ((ε : ℂ) + ω * I) n * (starRingEnd ℂ) (aeval ((ε : ℂ) + ω * I) d)).re := by
    fun_prop
  simpa using ge_of_tendsto (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
    (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) =>
      re_mul_conj_nonneg hpr (by simpa using hε))

/-- If `G = n / d` has a simple pole at infinity, its residue there has the sign of a
positive-real function: `n_{k+1} d_k ≥ 0` with `k = deg d`. -/
private theorem coeff_mul_leadingCoeff_nonneg (hpr : PositiveRealPair n d)
    (hn : n.natDegree ≤ d.natDegree + 1) : 0 ≤ n.coeff (d.natDegree + 1) * d.leadingCoeff := by
  by_contra! hneg
  have hd0 := ne_zero_of_pr hpr
  have hc : n.coeff (d.natDegree + 1) ≠ 0 := fun h => by simp [h] at hneg
  have hdeg : n.natDegree = d.natDegree + 1 := le_antisymm hn (le_natDegree_of_ne_zero hc)
  have hn0 : n ≠ 0 := fun h => hc (by simp [h])
  have hlc : (n * d).leadingCoeff ≤ 0 := by
    rw [leadingCoeff_mul, leadingCoeff, hdeg]
    exact hneg.le
  have hpos : 0 < (n * d).degree := by
    rw [degree_eq_natDegree (mul_ne_zero hn0 hd0), natDegree_mul hn0 hd0, hdeg]
    exact_mod_cast Nat.add_pos_left (Nat.succ_pos _) d.natDegree
  obtain ⟨t, ht1, ht2⟩ := (((tendsto_atBot_of_leadingCoeff_nonpos hpos hlc).eventually
    (eventually_lt_atBot 0)).and (eventually_gt_atTop 0)).exists
  have hre := re_mul_conj_nonneg hpr (s := algebraMap ℝ ℂ t) (by simpa using ht2)
  rw [aeval_algebraMap_apply_eq_algebraMap_eval, aeval_algebraMap_apply_eq_algebraMap_eval] at hre
  simp only [Complex.coe_algebraMap, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re,
    ← eval_mul] at hre
  linarith

/-- The numerator `x = a X d + n` of `W = a s + n / d`. -/
private noncomputable def numW (a : ℝ) (n d : ℝ[X]) : ℝ[X] := C a * X * d + n

/-- The degree bookkeeping behind Bode's constant: `deg d < deg x` and `d_{m-1} / x_m ≤ 1 / a`
with `m = deg x`. -/
private theorem coeff_div_leadingCoeff_le (ha : 0 < a) (hpr : PositiveRealPair n d) :
    d.natDegree < (numW a n d).natDegree ∧
      d.coeff ((numW a n d).natDegree - 1) / (numW a n d).leadingCoeff ≤ 1 / a := by
  have hd0 := ne_zero_of_pr hpr
  have hdeg1 : (C a * X * d).natDegree = d.natDegree + 1 := by
    rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr ha.ne') X_ne_zero) hd0,
      natDegree_C_mul_X a ha.ne', add_comm]
  rcases le_or_gt n.natDegree (d.natDegree + 1) with hn | hn
  · set u := d.leadingCoeff
    set c := n.coeff (d.natDegree + 1)
    have hc : 0 ≤ c * u := coeff_mul_leadingCoeff_nonneg hpr hn
    have hxk : (numW a n d).coeff (d.natDegree + 1) = a * u + c := by
      simp only [numW, coeff_add, mul_assoc, coeff_C_mul, coeff_X_mul, leadingCoeff, u, c]
    have hv0 : a * u + c ≠ 0 :=
      left_ne_zero_of_mul (by nlinarith [sq_pos_of_ne_zero (leadingCoeff_ne_zero.mpr hd0)] :
        0 < (a * u + c) * u).ne'
    have hm : (numW a n d).natDegree = d.natDegree + 1 :=
      natDegree_eq_of_le_of_coeff_ne_zero ((natDegree_add_le _ _).trans (max_le hdeg1.le hn))
        (hxk.symm ▸ hv0)
    refine ⟨by omega, ?_⟩
    rw [leadingCoeff, hm, hxk, Nat.add_sub_cancel, ← leadingCoeff,
      ← mul_div_mul_right u (a * u + c) hv0, div_le_div_iff₀ (mul_self_pos.mpr hv0) ha]
    nlinarith [mul_nonneg ha.le hc, sq_nonneg c]
  · have hm : (numW a n d).natDegree = n.natDegree :=
      natDegree_add_eq_right_of_natDegree_lt (hdeg1.trans_lt hn)
    refine ⟨by omega, ?_⟩
    rw [hm, coeff_eq_zero_of_natDegree_lt (by omega), zero_div]
    positivity

/-- `P = x + d`, the numerator of `W + 1`, over `ℂ`. -/
private noncomputable abbrev polyP (a : ℝ) (n d : ℝ[X]) : ℂ[X] :=
  (numW a n d + d).map (algebraMap ℝ ℂ)

/-- `Q = x - d`, the numerator of `W - 1`, over `ℂ`. -/
private noncomputable abbrev polyQ (a : ℝ) (n d : ℝ[X]) : ℂ[X] :=
  (numW a n d - d).map (algebraMap ℝ ℂ)

/-- `log |P(iω)| - log |Q(iω)|`, equal to `log (1 / |ρ(iω)|)` away from finitely many `ω`. -/
private noncomputable def axisLog (a : ℝ) (n d : ℝ[X]) (ω : ℝ) : ℝ :=
  Real.log ‖(polyP a n d).eval ((ω : ℂ) * I)‖ - Real.log ‖(polyQ a n d).eval ((ω : ℂ) * I)‖

private theorem aeval_numW (z : ℂ) :
    aeval z (numW a n d) = (a : ℂ) * z * aeval z d + aeval z n := by
  simp [numW]

private theorem polys_facts (ha : 0 < a) (hpr : PositiveRealPair n d) :
    (numW a n d + d).natDegree = (numW a n d).natDegree ∧
      (numW a n d - d).natDegree = (numW a n d).natDegree ∧
      (numW a n d + d).leadingCoeff = (numW a n d).leadingCoeff ∧
      (numW a n d - d).leadingCoeff = (numW a n d).leadingCoeff := by
  have hk := (coeff_div_leadingCoeff_le ha hpr).1
  have hk' := degree_lt_degree hk
  exact ⟨natDegree_add_eq_left_of_natDegree_lt hk, natDegree_sub_eq_left_of_natDegree_lt hk,
    leadingCoeff_add_of_degree_lt' hk', leadingCoeff_sub_of_degree_lt hk'⟩

private theorem polys_ne_zero (ha : 0 < a) (hpr : PositiveRealPair n d) :
    polyP a n d ≠ 0 ∧ polyQ a n d ≠ 0 ∧ d.map (algebraMap ℝ ℂ) ≠ 0 := by
  have hk := (coeff_div_leadingCoeff_le ha hpr).1
  obtain ⟨h1, h2, -, -⟩ := polys_facts ha hpr
  exact ⟨Polynomial.map_ne_zero (ne_zero_of_natDegree_gt (n := 0) (by omega)),
    Polynomial.map_ne_zero (ne_zero_of_natDegree_gt (n := 0) (by omega)),
    Polynomial.map_ne_zero (ne_zero_of_pr hpr)⟩

/-- The roots of `P = x + d` lie in the closed left half-plane: `W(s) = -1` is impossible where
`Re W(s) ≥ a Re s > 0`. -/
private theorem roots_re_nonpos (ha : 0 < a) (hpr : PositiveRealPair n d) :
    ∀ p ∈ (polyP a n d).roots, p.re ≤ 0 := fun p hp => by
  by_contra! h
  obtain ⟨hd, hre⟩ := hpr p h
  have h0 : (a : ℂ) * p * aeval p d + aeval p n + aeval p d = 0 := by
    simpa only [IsRoot, eval_map_algebraMap, map_add, aeval_numW] using (mem_roots'.mp hp).2
  have heq : aeval p n / aeval p d = -1 - (a : ℂ) * p :=
    (div_eq_iff hd).2 (by linear_combination h0)
  simp only [heq, Complex.sub_re, Complex.neg_re, Complex.one_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
  nlinarith

private theorem norm_Q_le_P (hpr : PositiveRealPair n d) (ω : ℝ) :
    ‖aeval ((ω : ℂ) * I) (numW a n d - d)‖ ≤ ‖aeval ((ω : ℂ) * I) (numW a n d + d)‖ := by
  have h := re_mul_conj_nonneg_axis hpr ω
  have hx : (aeval ((ω : ℂ) * I) (numW a n d) * (starRingEnd ℂ) (aeval ((ω : ℂ) * I) d)).re
      = (aeval ((ω : ℂ) * I) n * (starRingEnd ℂ) (aeval ((ω : ℂ) * I) d)).re := by
    simp [aeval_numW, add_mul, mul_assoc, Complex.mul_conj, Complex.mul_re]
  rw [map_add, map_sub, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub, Complex.normSq_add]
  linarith

private theorem norm_aeval_neg (P : ℝ[X]) (ω : ℝ) :
    ‖aeval (((-ω : ℝ) : ℂ) * I) P‖ = ‖aeval ((ω : ℂ) * I) P‖ := by
  rw [show ((-ω : ℝ) : ℂ) * I = Complex.conjAe ((ω : ℂ) * I) by simp, aeval_algHom_apply,
    Complex.conjAe_coe, Complex.norm_conj]

/-- The symmetric limit of `∫ axisLog` exists and is at most `2π / a`. -/
private theorem tendsto_axisLog (ha : 0 < a) (hpr : PositiveRealPair n d) :
    ∃ L, L ≤ 2 * (π / a) ∧
      Tendsto (fun T => ∫ ω in -T..T, axisLog a n d ω) atTop (𝓝 L) := by
  obtain ⟨hk, hb⟩ := coeff_div_leadingCoeff_le ha hpr
  obtain ⟨h1, h2, h3, h4⟩ := polys_facts ha hpr
  obtain ⟨hP0, -, -⟩ := polys_ne_zero ha hpr
  have hlc : (polyP a n d).leadingCoeff = (polyQ a n d).leadingCoeff := by
    simp only [polyP, polyQ, leadingCoeff_map, h3, h4]
  refine ⟨_, (mul_le_mul_of_nonneg_left (sum_abs_re_roots_sub_le hP0 hlc (roots_re_nonpos ha hpr))
    pi_pos.le).trans ?_, tendsto_integral_log_norm_sub hP0
      (by simp only [polyP, polyQ, natDegree_map, h1, h2]) hlc⟩
  have hnext : (((polyP a n d).nextCoeff - (polyQ a n d).nextCoeff) /
      (polyP a n d).leadingCoeff).re =
      2 * (d.coeff ((numW a n d).natDegree - 1) / (numW a n d).leadingCoeff) := by
    simp only [polyP, polyQ, nextCoeff_map_eq, leadingCoeff_map, Complex.coe_algebraMap,
      ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_re,
      nextCoeff_of_natDegree_pos (h1 ▸ Nat.zero_lt_of_lt hk),
      nextCoeff_of_natDegree_pos (h2 ▸ Nat.zero_lt_of_lt hk), h1, h2, h3, coeff_add, coeff_sub]
    ring
  rw [hnext]
  linarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ 2 * π by positivity),
    show 2 * π * (1 / a) = 2 * (π / a) by ring]

private theorem integral_symm (ha : 0 < a) (hpr : PositiveRealPair n d) (T : ℝ) :
    ∫ ω in -T..T, axisLog a n d ω = 2 * ∫ ω in 0..T, axisLog a n d ω := by
  obtain ⟨hP0, hQ0, -⟩ := polys_ne_zero ha hpr
  have hi : ∀ u v : ℝ, IntervalIntegrable (axisLog a n d) volume u v := fun u v =>
    (intervalIntegrable_log_norm_eval_mul_I hP0 u v).sub
      (intervalIntegrable_log_norm_eval_mul_I hQ0 u v)
  have h : ∫ ω in -T..0, axisLog a n d ω = ∫ ω in 0..T, axisLog a n d ω := by
    simpa only [neg_zero, axisLog, eval_map_algebraMap, norm_aeval_neg] using
      (integral_comp_neg (a := 0) (b := T) (f := axisLog a n d)).symm
  rw [← integral_add_adjacent_intervals (hi (-T) 0) (hi 0 T), h, two_mul]

/-- `log (1 / |ρ(iω)|)`, the return loss in nepers of a reflection coefficient `ρ` at the angular
frequency `ω`. -/
@[expose] noncomputable def returnLoss (ρ : ℂ → ℂ) (ω : ℝ) : ℝ :=
  Real.log (1 / ‖ρ ((ω : ℂ) * I)‖)

/-- Away from the finitely many imaginary-axis zeros of `P`, `Q`, and `d`, the return loss agrees
with `axisLog` and is nonnegative, `d(iω) ≠ 0`, and `ρ(iω) ≠ 0`. -/
private theorem ae_returnLoss (ha : 0 < a) (hpr : PositiveRealPair n d) :
    ∀ᵐ ω : ℝ,
      returnLoss (fun s => ((a : ℂ) * s + aeval s n / aeval s d - 1)
        / ((a : ℂ) * s + aeval s n / aeval s d + 1)) ω = axisLog a n d ω ∧
      0 ≤ axisLog a n d ω ∧
      aeval ((ω : ℂ) * I) d ≠ 0 ∧
      ((a : ℂ) * ((ω : ℂ) * I) + aeval ((ω : ℂ) * I) n / aeval ((ω : ℂ) * I) d - 1)
        / ((a : ℂ) * ((ω : ℂ) * I) + aeval ((ω : ℂ) * I) n / aeval ((ω : ℂ) * I) d + 1) ≠ 0 := by
  obtain ⟨hP0, hQ0, hD0⟩ := polys_ne_zero ha hpr
  filter_upwards [ae_eval_mul_I_ne_zero hP0, ae_eval_mul_I_ne_zero hQ0,
    ae_eval_mul_I_ne_zero hD0] with ω hP hQ hD
  simp only [polyP, polyQ, eval_map_algebraMap] at hP hQ hD
  have hρ : ((a : ℂ) * ((ω : ℂ) * I) + aeval ((ω : ℂ) * I) n / aeval ((ω : ℂ) * I) d - 1)
      / ((a : ℂ) * ((ω : ℂ) * I) + aeval ((ω : ℂ) * I) n / aeval ((ω : ℂ) * I) d + 1)
      = aeval ((ω : ℂ) * I) (numW a n d - d) / aeval ((ω : ℂ) * I) (numW a n d + d) := by
    rw [← mul_div_cancel_right₀ ((a : ℂ) * ((ω : ℂ) * I)) hD, ← add_div, ← aeval_numW,
      div_sub_one hD, div_add_one hD, div_div_div_cancel_right₀ hD, map_sub, map_add]
  simp only [returnLoss, axisLog, polyP, polyQ, eval_map_algebraMap, hρ]
  exact ⟨by rw [norm_div, one_div_div,
      Real.log_div (norm_ne_zero_iff.mpr hP) (norm_ne_zero_iff.mpr hQ)],
    sub_nonneg.mpr (Real.log_le_log (norm_pos_iff.mpr hQ) (norm_Q_le_P hpr ω)),
    hD, div_ne_zero hQ hP⟩

/-- **The Bode–Fano integral.** For `a > 0` and a positive-real `n / d` with real coefficients,
the reflection coefficient `ρ = (W - 1) / (W + 1)` of `W(s) = a s + n(s) / d(s)` satisfies
`∫₀^∞ log (1 / |ρ(iω)|) dω ≤ π / a`, with the integrand integrable on `(0, ∞)`. -/
theorem integral_returnLoss_le (ha : 0 < a) (hpr : PositiveRealPair n d) :
    IntegrableOn (returnLoss fun s => ((a : ℂ) * s + aeval s n / aeval s d - 1)
      / ((a : ℂ) * s + aeval s n / aeval s d + 1)) (Ioi 0) ∧
    ∫ ω in Ioi 0, returnLoss (fun s => ((a : ℂ) * s + aeval s n / aeval s d - 1)
      / ((a : ℂ) * s + aeval s n / aeval s d + 1)) ω ≤ π / a := by
  set g := returnLoss fun s => ((a : ℂ) * s + aeval s n / aeval s d - 1)
      / ((a : ℂ) * s + aeval s n / aeval s d + 1)
  obtain ⟨L, hL, hlim⟩ := tendsto_axisLog ha hpr
  obtain ⟨hP0, hQ0, -⟩ := polys_ne_zero ha hpr
  have hae := ae_returnLoss ha hpr
  have hhalf : Tendsto (fun T => ∫ ω in (0 : ℝ)..T, g ω) atTop (𝓝 (L / 2)) :=
    (hlim.div_const 2).congr fun T => by
      rw [integral_symm ha hpr, mul_div_cancel_left₀ _ two_ne_zero]
      exact integral_congr_ae (hae.mono fun _ h _ => h.1.symm)
  have hint : IntegrableOn g (Ioi 0) :=
    integrableOn_Ioi_of_intervalIntegral_norm_tendsto (L / 2) 0
      (fun T => (((intervalIntegrable_log_norm_eval_mul_I hP0 0 T).sub
        (intervalIntegrable_log_norm_eval_mul_I hQ0 0 T)).congr_ae
          (ae_restrict_of_ae (hae.mono fun _ h => h.1.symm))).1)
      tendsto_id
      (hhalf.congr fun T => integral_congr_ae
        (hae.mono fun _ h _ => by simp only [g, h.1, Real.norm_of_nonneg h.2.1]))
  refine ⟨hint, ?_⟩
  rw [tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id) hhalf]
  linarith

/-- **Band form of the Bode–Fano limit.** If `|ρ(iω)| ≤ Γ₀` at every `ω ∈ [ω₁, ω₂] ⊆ [0, ∞)`
where `d(iω) ≠ 0`, then `(ω₂ - ω₁) log (1 / Γ₀) ≤ π / a`. -/
theorem mul_log_le_of_norm_le (ha : 0 < a) (hpr : PositiveRealPair n d) {ω₁ ω₂ Γ₀ : ℝ}
    (h₀ : 0 ≤ ω₁) (h₁₂ : ω₁ ≤ ω₂) (hΓ : 0 < Γ₀)
    (hspec : ∀ ω ∈ Icc ω₁ ω₂, aeval ((ω : ℂ) * I) d ≠ 0 →
      ‖((a : ℂ) * ((ω : ℂ) * I) + aeval ((ω : ℂ) * I) n / aeval ((ω : ℂ) * I) d - 1)
        / ((a : ℂ) * ((ω : ℂ) * I) + aeval ((ω : ℂ) * I) n / aeval ((ω : ℂ) * I) d + 1)‖ ≤ Γ₀) :
    (ω₂ - ω₁) * Real.log (1 / Γ₀) ≤ π / a := by
  set g := returnLoss fun s => ((a : ℂ) * s + aeval s n / aeval s d - 1)
      / ((a : ℂ) * s + aeval s n / aeval s d + 1)
  obtain ⟨hint, hle⟩ := integral_returnLoss_le ha hpr
  have hae := ae_returnLoss ha hpr
  have hsub : Ioc ω₁ ω₂ ⊆ Ioi 0 := fun _ hx => h₀.trans_lt hx.1
  calc (ω₂ - ω₁) * Real.log (1 / Γ₀) = ∫ _ in ω₁..ω₂, Real.log (1 / Γ₀) := by simp
    _ ≤ ∫ ω in ω₁..ω₂, g ω := integral_mono_ae_restrict h₁₂ intervalIntegrable_const
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le h₁₂).mpr (hint.mono_set hsub)) <| by
          filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hae]
            with ω hω ⟨_, _, hD, hne⟩
          exact Real.log_le_log (one_div_pos.mpr hΓ)
            (one_div_le_one_div_of_le (norm_pos_iff.mpr hne) (hspec ω hω hD))
    _ = ∫ ω in Ioc ω₁ ω₂, g ω := integral_of_le h₁₂
    _ ≤ ∫ ω in Ioi 0, g ω := setIntegral_mono_set hint
        (ae_restrict_of_ae (hae.mono fun _ h => by simpa only [g, Pi.zero_apply, h.1] using h.2.1))
        hsub.eventuallySubset
    _ ≤ π / a := hle

end BodeFano

/-- A one-port immittance is **positive real** in this representation: its denominator has no
zero and its real part is nonnegative in the open right half-plane `Re s > 0`. -/
@[expose] def Immittance.PositiveReal (F : Immittance) : Prop :=
  ∀ s : ℂ, 0 < s.re → aeval s (ofCoeffList F.den) ≠ 0 ∧ 0 ≤ (F.eval s).re

namespace Immittance

private theorem aeval_ratio (Y : Immittance) (k : ℝ) (s : ℂ) :
    aeval s (C k * (ofCoeffList Y.num).map (algebraMap ℚ ℝ))
      / aeval s ((ofCoeffList Y.den).map (algebraMap ℚ ℝ)) = k * Y.eval s := by
  rw [map_mul, aeval_C, aeval_map_algebraMap, aeval_map_algebraMap, eval_def, mul_div_assoc]
  rfl

private theorem positiveRealPair_of {Y : Immittance} (hY : Y.PositiveReal) {k : ℝ} (hk : 0 < k) :
    BodeFano.PositiveRealPair (C k * (ofCoeffList Y.num).map (algebraMap ℚ ℝ))
      ((ofCoeffList Y.den).map (algebraMap ℚ ℝ)) := fun s hs =>
  ⟨by rw [aeval_map_algebraMap]; exact (hY s hs).1, by
    rw [aeval_ratio]
    simpa [Complex.mul_re] using mul_nonneg hk.le (hY s hs).2⟩

private theorem norm_parallelRC_eq (Y : Immittance) {R : ℝ} (hR : R ≠ 0) (C : ℝ) (s : ℂ) :
    ‖((R : ℂ) - (s * C + Y.eval s)⁻¹) / ((R : ℂ) + (s * C + Y.eval s)⁻¹)‖ =
      ‖(((R * C : ℝ) : ℂ) * s
          + aeval s (Polynomial.C R * (ofCoeffList Y.num).map (algebraMap ℚ ℝ))
            / aeval s ((ofCoeffList Y.den).map (algebraMap ℚ ℝ)) - 1)
        / (((R * C : ℝ) : ℂ) * s
          + aeval s (Polynomial.C R * (ofCoeffList Y.num).map (algebraMap ℚ ℝ))
            / aeval s ((ofCoeffList Y.den).map (algebraMap ℚ ℝ)) + 1)‖ := by
  set y := s * C + Y.eval s
  have hw : ((R * C : ℝ) : ℂ) * s + R * Y.eval s = R * y := by
    simp only [y, Complex.ofReal_mul]
    ring
  rw [aeval_ratio, hw]
  rcases eq_or_ne y 0 with hy | hy
  · simp [hy, Complex.ofReal_ne_zero.mpr hR]
  · conv_lhs =>
      rw [← one_div, ← mul_div_cancel_right₀ (R : ℂ) hy, ← sub_div, ← add_div,
        div_div_div_cancel_right₀ hy]

private theorem seriesRL_reflection_eq (Z : Immittance) {R : ℝ} (hR : R ≠ 0) (L : ℝ) (s : ℂ) :
    (s * L + Z.eval s - R) / (s * L + Z.eval s + R) =
      (((L / R : ℝ) : ℂ) * s
        + aeval s (Polynomial.C R⁻¹ * (ofCoeffList Z.num).map (algebraMap ℚ ℝ))
          / aeval s ((ofCoeffList Z.den).map (algebraMap ℚ ℝ)) - 1)
      / (((L / R : ℝ) : ℂ) * s
        + aeval s (Polynomial.C R⁻¹ * (ofCoeffList Z.num).map (algebraMap ℚ ℝ))
          / aeval s ((ofCoeffList Z.den).map (algebraMap ℚ ℝ)) + 1) := by
  have hR' : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR
  have hw : ((L / R : ℝ) : ℂ) * s + ((R⁻¹ : ℝ) : ℂ) * Z.eval s = (s * L + Z.eval s) / R := by
    push_cast
    field_simp
  rw [aeval_ratio, hw, div_sub_one hR', div_add_one hR', div_div_div_cancel_right₀ hR']

/-- **Bode–Fano limit for a parallel `R–C` load.** A resistor `R` in parallel with a capacitor `C`,
connected to the rest of the circuit, whose admittance `Y'` is positive real (`Y' = 0` is an open
circuit). With `Z = 1 / (sC + Y')` the impedance seen by `R` and `ρ = (R - Z) / (R + Z)`,

  `∫₀^∞ log (1 / |ρ(iω)|) dω ≤ π / (RC)`,

and the integrand is integrable ([Bode 1945, §16.3, Eqs. (16-12)–(16-13)][Bode1945], for this `ρ`).
This is milestone 2 of #11354 for the parallel load. -/
theorem PositiveReal.integral_returnLoss_parallelRC_le {Y : Immittance} (hY : Y.PositiveReal)
    {R C : ℝ} (hR : 0 < R) (hC : 0 < C) :
    IntegrableOn (BodeFano.returnLoss fun s =>
      ((R : ℂ) - (s * C + Y.eval s)⁻¹) / ((R : ℂ) + (s * C + Y.eval s)⁻¹)) (Ioi 0) ∧
    ∫ ω in Ioi 0, BodeFano.returnLoss (fun s =>
      ((R : ℂ) - (s * C + Y.eval s)⁻¹) / ((R : ℂ) + (s * C + Y.eval s)⁻¹)) ω ≤ π / (R * C) := by
  have h := BodeFano.integral_returnLoss_le (mul_pos hR hC) (positiveRealPair_of hY hR)
  unfold BodeFano.returnLoss at h ⊢
  simpa only [norm_parallelRC_eq Y hR.ne' C] using h

/-- **Bode–Fano limit for a series `R–L` load**, the dual form: an inductor `L` in series with the
positive-real impedance `Z'` of the rest of the circuit, seen from a resistor `R`. With
`Z = sL + Z'` and `ρ = (Z - R) / (Z + R)`, `∫₀^∞ log (1 / |ρ(iω)|) dω ≤ π R / L`
([Pozar 2012, Fig. 5.22][Pozar2012] states the lossless-two-port form; see the module docstring). -/
theorem PositiveReal.integral_returnLoss_seriesRL_le {Z : Immittance} (hZ : Z.PositiveReal)
    {R L : ℝ} (hR : 0 < R) (hL : 0 < L) :
    IntegrableOn (BodeFano.returnLoss fun s =>
      (s * L + Z.eval s - R) / (s * L + Z.eval s + R)) (Ioi 0) ∧
    ∫ ω in Ioi 0, BodeFano.returnLoss (fun s =>
      (s * L + Z.eval s - R) / (s * L + Z.eval s + R)) ω ≤ π * R / L := by
  simpa only [seriesRL_reflection_eq Z hR.ne' L, div_div_eq_mul_div] using
    BodeFano.integral_returnLoss_le (div_pos hL hR) (positiveRealPair_of hZ (inv_pos.mpr hR))

/-- Hertz-band form of the Bode–Fano limit for a positive-real immittance. -/
private theorem PositiveReal.band_hertz_le {F : Immittance} (hF : F.PositiveReal) {a k : ℝ}
    (ha : 0 < a) (hk : 0 < k) {f₁ f₂ Γ₀ : ℝ} (h₀ : 0 ≤ f₁) (h₁₂ : f₁ ≤ f₂) (hΓ : 0 < Γ₀)
    (hspec : ∀ f ∈ Icc f₁ f₂, aeval (((2 * π * f : ℝ) : ℂ) * I) (ofCoeffList F.den) ≠ 0 →
      ‖((a : ℂ) * (((2 * π * f : ℝ) : ℂ) * I)
          + aeval (((2 * π * f : ℝ) : ℂ) * I) (C k * (ofCoeffList F.num).map (algebraMap ℚ ℝ))
            / aeval (((2 * π * f : ℝ) : ℂ) * I) ((ofCoeffList F.den).map (algebraMap ℚ ℝ)) - 1)
        / ((a : ℂ) * (((2 * π * f : ℝ) : ℂ) * I)
          + aeval (((2 * π * f : ℝ) : ℂ) * I) (C k * (ofCoeffList F.num).map (algebraMap ℚ ℝ))
            / aeval (((2 * π * f : ℝ) : ℂ) * I) ((ofCoeffList F.den).map (algebraMap ℚ ℝ)) + 1)‖
        ≤ Γ₀) :
    2 * (f₂ - f₁) * a * Real.log (1 / Γ₀) ≤ 1 := by
  have hπ : 0 < 2 * π := by positivity
  have h := BodeFano.mul_log_le_of_norm_le ha (positiveRealPair_of hF hk)
    (by positivity : 0 ≤ 2 * π * f₁) (by nlinarith : 2 * π * f₁ ≤ 2 * π * f₂) hΓ
    fun ω hω hD => by
      have h' := hspec (ω / (2 * π)) ⟨(le_div_iff₀ hπ).mpr (by linarith [hω.1]),
        (div_le_iff₀ hπ).mpr (by linarith [hω.2])⟩
      rw [mul_div_cancel₀ _ hπ.ne'] at h'
      exact h' (by rwa [aeval_map_algebraMap] at hD)
  rw [le_div_iff₀ ha] at h
  exact le_of_mul_le_mul_left (by
    linarith [show (2 * π * f₂ - 2 * π * f₁) * Real.log (1 / Γ₀) * a =
      π * (2 * (f₂ - f₁) * a * Real.log (1 / Γ₀)) by ring]) pi_pos

/-- **Band form for a parallel `R–C` load, in hertz.** If `|ρ(i 2πf)| ≤ Γ₀` at every `f ∈ [f₁, f₂]`
where the denominator of `Y` does not vanish, then `2 (f₂ - f₁) R C log (1 / Γ₀) ≤ 1`: the
integrand is almost everywhere at least `log (1 / Γ₀)` on the band and nonnegative outside it.
[Pozar 2012, §5.9, Eq. (5.80)][Pozar2012] states the corresponding angular-bandwidth form for the
reflection coefficient at the source of a lossless matching network (not cited as a source here;
see the module docstring). -/
theorem PositiveReal.parallelRC_band_le {Y : Immittance} (hY : Y.PositiveReal) {R C : ℝ}
    (hR : 0 < R) (hC : 0 < C) {f₁ f₂ Γ₀ : ℝ} (h₀ : 0 ≤ f₁) (h₁₂ : f₁ ≤ f₂) (hΓ : 0 < Γ₀)
    (hspec : ∀ f ∈ Icc f₁ f₂, aeval (((2 * π * f : ℝ) : ℂ) * I) (ofCoeffList Y.den) ≠ 0 →
      ‖((R : ℂ) - ((((2 * π * f : ℝ) : ℂ) * I) * C + Y.eval (((2 * π * f : ℝ) : ℂ) * I))⁻¹)
        / ((R : ℂ) + ((((2 * π * f : ℝ) : ℂ) * I) * C
          + Y.eval (((2 * π * f : ℝ) : ℂ) * I))⁻¹)‖ ≤ Γ₀) :
    2 * (f₂ - f₁) * R * C * Real.log (1 / Γ₀) ≤ 1 := by
  simpa only [mul_assoc] using hY.band_hertz_le (mul_pos hR hC) hR h₀ h₁₂ hΓ fun f hf hD => by
    simpa only [← norm_parallelRC_eq Y hR.ne' C] using hspec f hf hD

/-- **Band form for a series `R–L` load, in hertz.** If `|ρ(i 2πf)| ≤ Γ₀` at every `f ∈ [f₁, f₂]`
where the denominator of `Z` does not vanish, then `2 (f₂ - f₁) L log (1 / Γ₀) ≤ R`. -/
theorem PositiveReal.seriesRL_band_le {Z : Immittance} (hZ : Z.PositiveReal) {R L : ℝ}
    (hR : 0 < R) (hL : 0 < L) {f₁ f₂ Γ₀ : ℝ} (h₀ : 0 ≤ f₁) (h₁₂ : f₁ ≤ f₂) (hΓ : 0 < Γ₀)
    (hspec : ∀ f ∈ Icc f₁ f₂, aeval (((2 * π * f : ℝ) : ℂ) * I) (ofCoeffList Z.den) ≠ 0 →
      ‖((((2 * π * f : ℝ) : ℂ) * I) * L + Z.eval (((2 * π * f : ℝ) : ℂ) * I) - R)
        / ((((2 * π * f : ℝ) : ℂ) * I) * L + Z.eval (((2 * π * f : ℝ) : ℂ) * I) + R)‖ ≤ Γ₀) :
    2 * (f₂ - f₁) * L * Real.log (1 / Γ₀) ≤ R := by
  have h := mul_le_mul_of_nonneg_right
    (hZ.band_hertz_le (div_pos hL hR) (inv_pos.mpr hR) h₀ h₁₂ hΓ fun f hf hD => by
      simpa only [← seriesRL_reflection_eq Z hR.ne' L] using hspec f hf hD) hR.le
  rwa [one_mul, show 2 * (f₂ - f₁) * (L / R) * Real.log (1 / Γ₀) * R =
    2 * (f₂ - f₁) * L * Real.log (1 / Γ₀) by field_simp] at h

/-- An open circuit, `Y' = 0`, is positive real. -/
private example : (⟨[], [1]⟩ : Immittance).PositiveReal := fun s _ => by
  simp [eval_def, ofCoeffList_cons, ofCoeffList_nil]

/-- A negative conductance, `Y' = -1`, is not positive real. -/
private example : ¬ (⟨[-1], [1]⟩ : Immittance).PositiveReal := fun h => by
  have := (h 1 (by simp)).2
  simp [eval_def, ofCoeffList_cons, ofCoeffList_nil] at this
  norm_num at this

/-- The conductance `Y' = 1` (a matched resistive source behind the load) is positive real, and
the parallel `R–C` bound applies to it. -/
private example : ∫ ω in Ioi 0, BodeFano.returnLoss (fun s =>
    ((1 : ℂ) - (s * (1 : ℝ) + (⟨[1], [1]⟩ : Immittance).eval s)⁻¹)
      / ((1 : ℂ) + (s * (1 : ℝ) + (⟨[1], [1]⟩ : Immittance).eval s)⁻¹)) ω ≤ π / (1 * 1) := by
  have hY : (⟨[1], [1]⟩ : Immittance).PositiveReal := fun s _ => by
    simp [eval_def, ofCoeffList_cons, ofCoeffList_nil]
  exact_mod_cast (hY.integral_returnLoss_parallelRC_le one_pos one_pos).2

end Immittance

end Cslib.Electrical
