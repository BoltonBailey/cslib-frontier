/-
Copyright (c) 2026 Matteo Cipollina, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/SpecialFunctions/Gamma/`)

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Gamma bounds in strips and right half-planes

Euler-integral, vertical-strip, elementary explicit-constant right-half-plane growth, and
finite-order bounds for `Real.Gamma`, `Complex.Gamma`, and Deligne's archimedean factor
`Complex.Gammaℝ`.

## Main results

* `Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.le_one_of_mem_Icc`:
  `Real.Gamma x ≤ 1` for `x ∈ Set.Icc 1 2`.
* `Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.norm_le_Gamma_re`:
  `‖Complex.Gamma z‖ ≤ Real.Gamma z.re` for `0 < z.re` ([DLMF], §5.6(ii) Eq. 5.6.6 restricted
  to `0 < z.re`, via §5.2(i) Eq. 5.2.1).
* `Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.norm_le_one`,
  `Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.norm_sq_le_Gamma_re_sq`,
  `Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.norm_sq_le_norm_sq_Gamma_re`:
  unit-strip and squared comparison bounds for `Complex.Gamma`.
* `Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.norm_le_strip`:
  `‖Complex.Gamma w‖ ≤ 1 / a + Real.exp (-1)` for `0 < a ≤ w.re ≤ 1`.
* `Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.stirling_bound_re_ge_zero`,
  `Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.half_bound_re_ge_zero`,
  `Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.gammaReal_bound_re_ge_zero`:
  elementary explicit-constant (`C = 1`) right-half-plane growth bounds
  `≤ Real.exp (‖s‖ * Real.log (1 + ‖s‖))` for `0 ≤ s.re` and `1 ≤ ‖s‖` (proved by iterating
  `Complex.Gamma_add_one` into `[1, 2]`, omitting Stirling's `e^{-Re s}`, `s^{-1/2}`,
  vertical-decay, and `√(2π)` factors).
* `Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.gammaReal_finite_order`:
  `‖Complex.Gammaℝ s‖ ≤ Real.exp (‖s‖ ^ 2)` (`A = 1`, `B = 2`) for `0 ≤ s.re` and `1 ≤ ‖s‖`.

## References

* [DLMF], §5.6(ii) Eq. 5.6.6 (`|Γ(x + i y)| ≤ |Γ(x)|`, proved here on `0 < x` in
  `norm_le_Gamma_re`), using Mathlib's Euler integral (§5.2(i) Eq. 5.2.1) and recurrence
  `Γ(z + 1) = z Γ(z)` (§5.5(i) Eq. 5.5.1) as proof inputs. The right-half-plane upper bounds
  `≤ Real.exp (‖s‖ * Real.log (1 + ‖s‖))` below are elementary recurrence bounds rather than
  Stirling's asymptotic expansion or remainder bounds ([DLMF], §5.11).
* Ported, consolidated, and adapted from `GammaBounds.lean` and the `Gamma` submodule
  (`IntegralBounds.lean`, `GammaStirlingAux.lean`, `StripBounds.lean`) in
  [`AlexKontorovich/PrimeNumberTheoremAnd`](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/471f10c8164d59ed782680c5cd5d884e632e43c9)
  (Apache-2.0, commit `471f10c8164d59ed782680c5cd5d884e632e43c9`).
-/

public section

namespace Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma

open Complex Real Set MeasureTheory
open scoped Real

/-! ## Euler-integral and convexity bounds on `[1, 2]` and `(0, 1]` -/

/-- For `x ∈ [1, 2]`, `Real.Gamma x ≤ 1` since `Γ(1) = Γ(2) = 1` and `Γ` is convex on `(0, ∞)`. -/
theorem le_one_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc 1 2) : Real.Gamma x ≤ 1 := by
  have hconv := Real.convexOn_Gamma.2 zero_lt_one zero_lt_two
    (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hx.1) (by ring)
  simp only [smul_eq_mul, Real.Gamma_one, Real.Gamma_two, mul_one] at hconv
  simpa only [show 2 - x + (x - 1) * 2 = x by ring, show 2 - x + (x - 1) = 1 by ring] using hconv

/-- The Euler integral gives `‖Γ z‖ ≤ Γ (re z)` for `0 < re z` ([DLMF], §5.6(ii) Eq. 5.6.6 on
`0 < re z`, via §5.2(i) Eq. 5.2.1). -/
theorem norm_le_Gamma_re {z : ℂ} (hz : 0 < z.re) : ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz, Real.Gamma_eq_integral hz]
  refine (norm_integral_le_integral_norm _).trans_eq
    (setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_)
  simp [Complex.norm_exp, Complex.norm_cpow_eq_rpow_re_of_pos ht]

/-- For `1 ≤ re z ≤ 2`, `‖Γ z‖ ≤ 1`. -/
theorem norm_le_one {z : ℂ} (hlo : 1 ≤ z.re) (hhi : z.re ≤ 2) : ‖Complex.Gamma z‖ ≤ 1 :=
  (norm_le_Gamma_re (by linarith)).trans (le_one_of_mem_Icc ⟨hlo, hhi⟩)

/-- Squared form of `norm_le_Gamma_re`. -/
theorem norm_sq_le_Gamma_re_sq {z : ℂ} (hz : 0 < z.re) :
    ‖Complex.Gamma z‖ ^ 2 ≤ (Real.Gamma z.re) ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (norm_le_Gamma_re hz) 2

/-- Squared comparison against the real-axis value at `re z` for `0 < re z`. -/
theorem norm_sq_le_norm_sq_Gamma_re {z : ℂ} (hz : 0 < z.re) :
    ‖Complex.Gamma z‖ ^ 2 ≤ ‖Complex.Gamma z.re‖ ^ 2 := by
  simpa [Complex.Gamma_ofReal, abs_of_pos (Real.Gamma_pos_of_pos hz)] using
    norm_sq_le_Gamma_re_sq hz

private lemma integrableOn_GammaIntegrand_Ioc_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (a - 1)) (Ioc 0 1) ∧
      IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (a - 1)) (Ioi 1) :=
  ⟨(Real.GammaIntegral_convergent ha).mono_set Ioc_subset_Ioi_self,
    (Real.GammaIntegral_convergent ha).mono_set (Ioi_subset_Ioi zero_le_one)⟩

private lemma integral_exp_neg_rpow_Ioi_one_le {a : ℝ} (ha_pos : 0 < a) (ha_hi : a ≤ 1) :
    ∫ t in Ioi (1 : ℝ), Real.exp (-t) * t ^ (a - 1) ≤ Real.exp (-1) :=
  (setIntegral_mono_on (integrableOn_GammaIntegrand_Ioc_Ioi ha_pos).2 (integrableOn_exp_neg_Ioi 1)
    measurableSet_Ioi fun _ ht => mul_le_of_le_one_right (Real.exp_pos _).le
      (Real.rpow_le_one_of_one_le_of_nonpos ht.out.le (by linarith))).trans_eq
    (integral_exp_neg_Ioi 1)

private lemma integral_GammaIntegrand_Ioc_le {a : ℝ} (ha : 0 < a) :
    ∫ t in Ioc (0 : ℝ) 1, Real.exp (-t) * t ^ (a - 1) ≤ 1 / a := by
  have hIoc2 : IntegrableOn (fun t : ℝ => t ^ (a - 1)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 <| by
      simpa using intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < a - 1)
  have hrpow := integral_rpow (a := (0 : ℝ)) (b := (1 : ℝ)) (Or.inl (by linarith : -1 < a - 1))
  rw [intervalIntegral.integral_of_le zero_le_one] at hrpow
  refine (setIntegral_mono_on (integrableOn_GammaIntegrand_Ioc_Ioi ha).1 hIoc2 measurableSet_Ioc
    fun _ ht => mul_le_of_le_one_left (Real.rpow_nonneg ht.1.le _)
      (Real.exp_le_one_iff.mpr (by linarith [ht.1]))).trans_eq ?_
  simpa [one_rpow, zero_rpow ha.ne', one_div] using hrpow

/-- Vertical-strip bound: when `0 < a ≤ w.re ≤ 1`, we have `‖Γ(w)‖ ≤ 1 / a + exp (-1)`. -/
theorem norm_le_strip {w : ℂ} {a : ℝ} (ha : 0 < a) (hw_lo : a ≤ w.re) (hw_hi : w.re ≤ 1) :
    ‖Complex.Gamma w‖ ≤ 1 / a + Real.exp (-1) := by
  have hw_pos : 0 < w.re := ha.trans_le hw_lo
  obtain ⟨hIoc, hIoi⟩ := integrableOn_GammaIntegrand_Ioc_Ioi hw_pos
  refine (norm_le_Gamma_re hw_pos).trans ?_
  rw [Real.Gamma_eq_integral hw_pos, ← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union (Ioc_disjoint_Ioi_same (a := 0) (b := 1)) measurableSet_Ioi hIoc hIoi]
  exact add_le_add ((integral_GammaIntegrand_Ioc_le hw_pos).trans
    (one_div_le_one_div_of_le ha hw_lo)) (integral_exp_neg_rpow_Ioi_one_le hw_pos hw_hi)

/-! ## Right-half-plane shifting and elementary explicit-constant growth bounds -/

private lemma norm_Gamma_le_norm_Gamma_sub_mul_pow :
    ∀ {n : ℕ} {s : ℂ}, (n : ℝ) + 1 ≤ s.re →
      ‖Complex.Gamma s‖ ≤ ‖Complex.Gamma (s - n)‖ * ‖s‖ ^ n
  | 0, s, _ => by simp
  | n + 1, s, hs => by
    have hs_ge2 : (2 : ℝ) ≤ s.re := by
      push_cast at hs
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hs1_ne : s - 1 ≠ 0 := fun h => by
      have hre := congrArg Complex.re h
      simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at hre
      linarith
    have hnorm_sub : ‖s - 1‖ ≤ ‖s‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
        Complex.one_im, sub_zero]
      nlinarith
    have hih := norm_Gamma_le_norm_Gamma_sub_mul_pow (n := n) (s := s - 1) (by
      simp only [Complex.sub_re, Complex.one_re]
      push_cast at hs
      linarith)
    rw [show s - ↑(n + 1) = s - 1 - n by push_cast; ring,
      show Complex.Gamma s = (s - 1) * Complex.Gamma (s - 1) by
        simpa only [sub_add_cancel] using Complex.Gamma_add_one (s - 1) hs1_ne,
      norm_mul, pow_succ', mul_left_comm]
    exact mul_le_mul hnorm_sub (hih.trans (by gcongr)) (norm_nonneg _) (norm_nonneg _)

private lemma norm_Gamma_le_rpow_of_re_ge_one {s : ℂ} (hs : 1 ≤ s.re) :
    ‖Complex.Gamma s‖ ≤ (1 + ‖s‖) ^ ‖s‖ := by
  let m : ℕ := ⌊s.re⌋₊ - 1
  have hfl : (⌊s.re⌋₊ : ℝ) ≤ s.re := Nat.floor_le (by linarith)
  have hm_eq : (m : ℝ) = (⌊s.re⌋₊ : ℝ) - 1 := by
    simp [m, Nat.cast_sub (Nat.le_floor (by simpa using hs : ((1 : ℕ) : ℝ) ≤ s.re))]
  have h_base : ‖Complex.Gamma (s - m)‖ ≤ 1 := norm_le_one
    (by simp only [Complex.sub_re, Complex.natCast_re, hm_eq]; linarith)
    (by simp only [Complex.sub_re, Complex.natCast_re, hm_eq]; linarith [Nat.lt_floor_add_one s.re])
  have hΓ : ‖Complex.Gamma s‖ ≤ ‖s‖ ^ (m : ℝ) := by
    rw [Real.rpow_natCast]
    exact (norm_Gamma_le_norm_Gamma_sub_mul_pow (n := m) (s := s) (by linarith)).trans
      (mul_le_of_le_one_left (by positivity) h_base)
  exact hΓ.trans <| (Real.rpow_le_rpow (norm_nonneg _) (by linarith) (Nat.cast_nonneg m)).trans <|
    Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg s])
      (by linarith [Complex.re_le_norm s])

/-- **Elementary explicit-constant right-half-plane growth bound for `Re(s) ≥ 0` and `‖s‖ ≥ 1`**:
`‖Γ(s)‖ ≤ exp (‖s‖ · log (1 + ‖s‖))`. Proved by iterating `Complex.Gamma_add_one` into `[1, 2]`
rather than Stirling's asymptotic expansion; omits the `e^{-Re s}`, `s^{-1/2}`, vertical-decay,
and `√(2π)` factors. -/
theorem stirling_bound_re_ge_zero {s : ℂ} (hs_re : 0 ≤ s.re) (hs_norm : 1 ≤ ‖s‖) :
    ‖Complex.Gamma s‖ ≤ Real.exp (‖s‖ * Real.log (1 + ‖s‖)) := by
  by_cases hs_ge_one : 1 ≤ s.re
  · exact (norm_Gamma_le_rpow_of_re_ge_one hs_ge_one).trans_eq <| by
      rw [Real.rpow_def_of_pos (by linarith [norm_nonneg s]), mul_comm]
  · exact ((Complex.norm_Gamma_le_norm_Gamma_add_one hs_norm).trans
      (norm_le_one (by simp only [Complex.add_re, Complex.one_re]; linarith)
        (by simp only [Complex.add_re, Complex.one_re]; linarith))).trans
      (Real.one_le_exp (mul_nonneg (norm_nonneg _) (Real.log_nonneg (by linarith [norm_nonneg s]))))

private lemma norm_Gamma_le_two_mul_norm_Gamma_add_one {z : ℂ} (hz_lb : (1 / 2 : ℝ) ≤ ‖z‖) :
    ‖Complex.Gamma z‖ ≤ 2 * ‖Complex.Gamma (z + 1)‖ := by
  have hz_pos : 0 < ‖z‖ := by linarith
  rw [← inv_mul_cancel_left₀ hz_pos.ne' ‖Complex.Gamma z‖, ← norm_mul,
    ← Complex.Gamma_add_one z (norm_pos_iff.mp hz_pos)]
  exact mul_le_mul_of_nonneg_right
    (by simpa [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) hz_lb)
    (norm_nonneg _)

/-- Elementary explicit-constant right-half-plane growth bound specialized to `Γ(s / 2)` for
`0 ≤ s.re` and `1 ≤ ‖s‖`. -/
theorem half_bound_re_ge_zero {s : ℂ} (hs_re : 0 ≤ s.re) (hs_norm : 1 ≤ ‖s‖) :
    ‖Complex.Gamma (s / 2)‖ ≤ Real.exp (‖s‖ * Real.log (1 + ‖s‖)) := by
  by_cases hs2 : 2 ≤ s.re
  · have hs2_norm : 1 ≤ ‖s / 2‖ := by
      simpa [norm_div, Complex.norm_ofNat] using (by linarith [Complex.re_le_norm s] : 1 ≤ ‖s‖ / 2)
    have hnorm_half : ‖s / 2‖ ≤ ‖s‖ := by
      rw [norm_div, Complex.norm_ofNat]
      exact half_le_self (norm_nonneg s)
    refine (stirling_bound_re_ge_zero (by simp only [Complex.div_ofNat_re]; linarith)
      hs2_norm).trans (Real.exp_le_exp.mpr ?_)
    exact mul_le_mul hnorm_half
      (Real.log_le_log (by linarith [norm_nonneg (s / 2)]) (by linarith))
      (Real.log_nonneg (by linarith [norm_nonneg (s / 2)])) (norm_nonneg s)
  · have hs2_lb : (1 / 2 : ℝ) ≤ ‖s / 2‖ := by
      simpa [norm_div, Complex.norm_ofNat] using (by linarith : (1 / 2 : ℝ) ≤ ‖s‖ / 2)
    have h1 : ‖Complex.Gamma (s / 2 + 1)‖ ≤ 1 := norm_le_one
      (by simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re]; linarith)
      (by simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re]; linarith)
    have hlog2 : Real.log 2 ≤ ‖s‖ * Real.log (1 + ‖s‖) :=
      (one_mul _).symm.trans_le <| mul_le_mul hs_norm (Real.log_le_log zero_lt_two (by linarith))
        (Real.log_pos one_lt_two).le (by linarith)
    exact (by linarith [norm_Gamma_le_two_mul_norm_Gamma_add_one hs2_lb] :
      ‖Complex.Gamma (s / 2)‖ ≤ 2).trans
      (by simpa [Real.exp_log zero_lt_two] using Real.exp_le_exp.mpr hlog2)

/-- Elementary explicit-constant right-half-plane growth bound for Deligne's archimedean factor
`Complex.Gammaℝ s = π ^ (-s / 2) * Γ(s / 2)` on `0 ≤ s.re` and `1 ≤ ‖s‖`. -/
theorem gammaReal_bound_re_ge_zero {s : ℂ} (hs_re : 0 ≤ s.re) (hs_norm : 1 ≤ ‖s‖) :
    ‖Complex.Gammaℝ s‖ ≤ Real.exp (‖s‖ * Real.log (1 + ‖s‖)) := by
  have hpi : ‖(Real.pi : ℂ) ^ (-s / 2)‖ ≤ 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three])
      (by simp only [Complex.div_ofNat_re, Complex.neg_re]; linarith)
  rw [Complex.Gammaℝ_def, norm_mul]
  exact (mul_le_mul hpi (half_bound_re_ge_zero hs_re hs_norm) (norm_nonneg _) zero_le_one).trans_eq
    (one_mul _)

/-- Finite-order bound for `Complex.Gammaℝ` in the right half-plane `0 ≤ s.re`, `1 ≤ ‖s‖`:
`‖Complex.Gammaℝ s‖ ≤ Real.exp (‖s‖ ^ 2)` (`A = 1`, `B = 2`). -/
theorem gammaReal_finite_order {s : ℂ} (hs_re : 0 ≤ s.re) (hs_norm : 1 ≤ ‖s‖) :
    ‖Complex.Gammaℝ s‖ ≤ Real.exp (‖s‖ ^ 2) := by
  refine (gammaReal_bound_re_ge_zero hs_re hs_norm).trans (Real.exp_le_exp.mpr ?_)
  rw [sq]
  exact mul_le_mul_of_nonneg_left
    ((Real.log_le_iff_le_exp (by positivity)).mpr (by linarith [Real.add_one_le_exp ‖s‖]))
    (norm_nonneg s)

-- Positive witness: strip comparison on `1 / 2 + I` and boundary right-half-plane bounds at `I`.
private example :
    ‖Complex.Gamma ((1 / 2 : ℂ) + I)‖ ≤ Real.Gamma (1 / 2) ∧
    ‖Complex.Gamma ((1 / 2 : ℂ) + I)‖ ≤ 2 + Real.exp (-1) ∧
    ‖Complex.Gamma I‖ ≤ Real.exp (‖(I : ℂ)‖ * Real.log (1 + ‖(I : ℂ)‖)) ∧
    ‖Complex.Gamma (I / 2)‖ ≤ Real.exp (‖(I : ℂ)‖ * Real.log (1 + ‖(I : ℂ)‖)) ∧
    ‖Complex.Gammaℝ I‖ ≤ Real.exp (‖(I : ℂ)‖ * Real.log (1 + ‖(I : ℂ)‖)) ∧
    ‖Complex.Gammaℝ I‖ ≤ Real.exp (‖(I : ℂ)‖ ^ 2) := by
  have hre : ((1 / 2 : ℂ) + I).re = 1 / 2 := by simp
  refine ⟨?_, ?_,
    stirling_bound_re_ge_zero (by simp) (by simp),
    half_bound_re_ge_zero (by simp) (by simp),
    gammaReal_bound_re_ge_zero (by simp) (by simp),
    gammaReal_finite_order (by simp) (by simp)⟩
  · simpa only [hre] using norm_le_Gamma_re (z := (1 / 2 : ℂ) + I) (by linarith)
  · simpa only [one_div_one_div] using
      norm_le_strip (w := (1 / 2 : ℂ) + I) (a := 1 / 2) (by norm_num) (by linarith) (by linarith)

-- Negative/boundary witness: (1) `0 < z.re` cannot be dropped from `norm_le_Gamma_re` (at
-- `z = -1 / 2`, `Real.Gamma (-1 / 2) < 0`); (2) `1 ≤ ‖s‖` cannot be dropped from
-- `stirling_bound_re_ge_zero` (at `s = 1 / 2`, `√π > √(3 / 2)`); (3) the proved RHS omits
-- Stirling's `e^{-Re s}` factor at `s = 5` and vertical decay at `s = 100 * I`.
private example :
    ¬ (‖Complex.Gamma (-1 / 2 : ℂ)‖ ≤ Real.Gamma (-1 / 2 : ℂ).re) ∧
    ¬ (‖Complex.Gamma (1 / 2 : ℂ)‖ ≤
      Real.exp (‖(1 / 2 : ℂ)‖ * Real.log (1 + ‖(1 / 2 : ℂ)‖))) ∧
    Real.exp (5 : ℝ) * ‖Complex.Gamma (5 : ℂ)‖ <
      Real.exp (‖(5 : ℂ)‖ * Real.log (1 + ‖(5 : ℂ)‖)) ∧
    (‖Complex.Gamma (100 * I : ℂ)‖ ≤ 1 / 100 ∧
      Real.exp (‖(100 * I : ℂ)‖ * Real.log (1 + ‖(100 * I : ℂ)‖)) = (101 : ℝ) ^ 100) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hpos : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
    have hrec : Real.Gamma (1 / 2) = (-1 / 2) * Real.Gamma (-1 / 2) := by
      simpa only [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using
        Real.Gamma_add_one (by norm_num : (-1 / 2 : ℝ) ≠ 0)
    have hre : (-1 / 2 : ℂ).re = -1 / 2 := by simp
    rw [hre]
    linarith [norm_nonneg (Complex.Gamma (-1 / 2 : ℂ))]
  · have hnorm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have hlhs : ‖Complex.Gamma (1 / 2 : ℂ)‖ = Real.sqrt Real.pi := by
      rw [Complex.Gamma_one_half_eq, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
        Real.sqrt_eq_rpow]
      norm_num
    have hrhs : Real.exp (‖(1 / 2 : ℂ)‖ * Real.log (1 + ‖(1 / 2 : ℂ)‖)) = Real.sqrt (3 / 2) := by
      rw [hnorm, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num, mul_comm,
        ← Real.rpow_def_of_pos (by norm_num), Real.sqrt_eq_rpow]
    rw [hlhs, hrhs]
    exact not_le.mpr (Real.sqrt_lt_sqrt (by norm_num) (by linarith [Real.pi_gt_three]))
  · have hΓ5 : ‖Complex.Gamma (5 : ℂ)‖ = 24 := by
      rw [show (5 : ℂ) = ((4 : ℕ) : ℂ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial 4]
      norm_num [Nat.factorial]
    have hnorm5 : ‖(5 : ℂ)‖ = 5 := by norm_num
    have hrhs5 : Real.exp (‖(5 : ℂ)‖ * Real.log (1 + ‖(5 : ℂ)‖)) = (6 : ℝ) ^ 5 := by
      rw [hnorm5, show (1 : ℝ) + 5 = 6 by norm_num, mul_comm,
        ← Real.rpow_def_of_pos (by norm_num), show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    have hexp_q : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
      have h1 : (3 / 4 : ℝ) ≤ Real.exp (-1 / 4) := by
        simpa only [show (-1 / 4 : ℝ) + 1 = 3 / 4 by norm_num] using
          Real.add_one_le_exp (-1 / 4 : ℝ)
      rw [neg_div, Real.exp_neg] at h1
      have h2 := inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 4) h1
      simpa only [inv_inv, inv_div] using h2
    have hexp5 : Real.exp (5 : ℝ) ≤ (4 / 3 : ℝ) ^ 20 := by
      rw [show (5 : ℝ) = ((20 : ℕ) : ℝ) * (1 / 4 : ℝ) by norm_num, Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hexp_q 20
    rw [hΓ5, hrhs5]
    nlinarith [show ((4 / 3 : ℝ) ^ 20) * 24 < (6 : ℝ) ^ 5 by norm_num]
  · have hne : (100 * I : ℂ) ≠ 0 := by simp
    have hrec := congrArg norm (Complex.Gamma_add_one (100 * I : ℂ) hne)
    rw [norm_mul, show ‖(100 * I : ℂ)‖ = 100 by simp] at hrec
    have h1 : ‖Complex.Gamma ((100 * I : ℂ) + 1)‖ ≤ 1 := norm_le_one (by simp) (by simp)
    linarith
  · have hnorm : ‖(100 * I : ℂ)‖ = 100 := by simp
    rw [hnorm, show (1 : ℝ) + 100 = 101 by norm_num, mul_comm,
      ← Real.rpow_def_of_pos (by norm_num), show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]

end Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma
