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

Euler-integral, vertical-strip, explicit-constant Stirling-type right-half-plane, and
finite-order bounds for `Real.Gamma`, `Complex.Gamma`, and Deligne's archimedean factor
`Complex.Gammaℝ`.

## Main results

* `Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.le_one_of_mem_Icc`:
  `Real.Gamma x ≤ 1` for `x ∈ Set.Icc 1 2`.
* `Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.norm_le_Gamma_re`:
  `‖Complex.Gamma z‖ ≤ Real.Gamma z.re` for `0 < z.re` ([DLMF], §5.2.1, §5.6.6).
* `Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.norm_le_one`,
  `Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.norm_sq_le_Gamma_re_sq`,
  `Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.norm_sq_le_norm_sq_Gamma_re`:
  unit-strip and squared comparison bounds for `Complex.Gamma`.
* `Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.norm_le_strip`:
  `‖Complex.Gamma w‖ ≤ 1 / a + Real.exp (-1)` for `0 < a ≤ w.re ≤ 1`.
* `Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.stirling_bound_re_ge_zero`,
  `Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.half_bound_re_ge_zero`,
  `Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.gammaReal_bound_re_ge_zero`:
  explicit-constant (`C = 1`) Stirling-type bounds `≤ Real.exp (‖s‖ * Real.log (1 + ‖s‖))` for
  `0 ≤ s.re` and `1 ≤ ‖s‖`.
* `Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma.gammaReal_finite_order`:
  `‖Complex.Gammaℝ s‖ ≤ Real.exp (‖s‖ ^ 2)` (`A = 1`, `B = 2`) for `0 ≤ s.re` and `1 ≤ ‖s‖`.

## References

* [DLMF], §5.2(i) Eq. 5.2.1, §5.5(i) Eq. 5.5.1, §5.6(ii) Eq. 5.6.6, and §5.11(i)–(ii) for
  Stirling bounds in the right half-plane.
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

private lemma realGamma_le_max_of_mem_Icc {a b x : ℝ} (ha : 0 < a) (hab : a < b)
    (hlo : a ≤ x) (hhi : x ≤ b) : Real.Gamma x ≤ max (Real.Gamma a) (Real.Gamma b) := by
  let t : ℝ := (b - x) / (b - a)
  have hb : 0 < b := ha.trans hab
  have hba : 0 < b - a := sub_pos.mpr hab
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hhi) hba.le
  have ht1 : t ≤ 1 := (div_le_one hba).mpr (sub_le_sub_left hlo b)
  have hx : x = t * a + (1 - t) * b := by
    dsimp [t]
    field_simp
    ring
  have hconv := Real.convexOn_Gamma.2 ha hb ht0 (sub_nonneg.mpr ht1) (by ring)
  rw [smul_eq_mul, smul_eq_mul, ← hx] at hconv
  calc
    Real.Gamma x ≤ t * Real.Gamma a + (1 - t) * Real.Gamma b := hconv
    _ ≤ t * max (Real.Gamma a) (Real.Gamma b) + (1 - t) * max (Real.Gamma a) (Real.Gamma b) := by
      gcongr
      · exact le_max_left _ _
      · exact le_max_right _ _
    _ = max (Real.Gamma a) (Real.Gamma b) := by ring

/-- For `x ∈ [1, 2]`, `Real.Gamma x ≤ 1` since `Γ(1) = Γ(2) = 1` and `Γ` is convex on `(0, ∞)`. -/
theorem le_one_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc 1 2) : Real.Gamma x ≤ 1 := by
  have h := realGamma_le_max_of_mem_Icc zero_lt_one one_lt_two hx.1 hx.2
  simpa [Real.Gamma_one, Real.Gamma_two] using h

/-- The Euler integral gives `‖Γ z‖ ≤ Γ (re z)` for `0 < re z` ([DLMF], §5.2.1, §5.6.6). -/
theorem norm_le_Gamma_re {z : ℂ} (hz : 0 < z.re) : ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz, Real.Gamma_eq_integral hz]
  have h_norm_eq : ∀ t ∈ Set.Ioi (0 : ℝ),
      ‖((-t).exp : ℂ) * (t : ℂ) ^ (z - 1)‖ = Real.exp (-t) * t ^ (z.re - 1) := by
    intro t ht
    have hcpow : ‖(t : ℂ) ^ (z - 1)‖ = t ^ (z.re - 1) := by
      simpa using Complex.norm_cpow_eq_rpow_re_of_pos ht (z - 1)
    simp [Complex.norm_exp, hcpow]
  calc
    ‖Complex.GammaIntegral z‖
        ≤ ∫ t in Set.Ioi (0 : ℝ), ‖((-t).exp : ℂ) * (t : ℂ) ^ (z - 1)‖ := by
          unfold Complex.GammaIntegral
          exact norm_integral_le_integral_norm _
    _ = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ (z.re - 1) :=
          setIntegral_congr_fun measurableSet_Ioi h_norm_eq

/-- For `1 ≤ re z ≤ 2`, `‖Γ z‖ ≤ 1`. -/
theorem norm_le_one {z : ℂ} (hlo : 1 ≤ z.re) (hhi : z.re ≤ 2) : ‖Complex.Gamma z‖ ≤ 1 :=
  (norm_le_Gamma_re (by linarith)).trans (le_one_of_mem_Icc ⟨hlo, hhi⟩)

/-- Squared form of `norm_le_Gamma_re`. -/
theorem norm_sq_le_Gamma_re_sq {z : ℂ} (hz : 0 < z.re) :
    ‖Complex.Gamma z‖ ^ 2 ≤ (Real.Gamma z.re) ^ 2 := by
  have h := norm_le_Gamma_re hz
  have hΓ : 0 ≤ Real.Gamma z.re := (Real.Gamma_pos_of_pos hz).le
  simpa [pow_two] using mul_le_mul h h (norm_nonneg _) hΓ

/-- Squared comparison against the real-axis value at `re z` for `0 < re z`. -/
theorem norm_sq_le_norm_sq_Gamma_re {z : ℂ} (hz : 0 < z.re) :
    ‖Complex.Gamma z‖ ^ 2 ≤ ‖Complex.Gamma z.re‖ ^ 2 := by
  have h := norm_sq_le_Gamma_re_sq hz
  have habs : ‖Complex.Gamma (z.re : ℂ)‖ = Real.Gamma z.re := by
    rw [Complex.Gamma_ofReal z.re, norm_real]
    exact abs_of_pos (Real.Gamma_pos_of_pos hz)
  rwa [habs]

private lemma integrableOn_GammaIntegrand_Ioc_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (a - 1)) (Ioc 0 1) ∧
      IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (a - 1)) (Ioi 1) :=
  ⟨(Real.GammaIntegral_convergent ha).mono_set Ioc_subset_Ioi_self,
    (Real.GammaIntegral_convergent ha).mono_set fun _ hx =>
      mem_Ioi.mpr (lt_trans zero_lt_one (mem_Ioi.mp hx))⟩

private lemma integral_GammaIntegrand_eq_Ioc_add_Ioi {a : ℝ} (ha : 0 < a) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (a - 1)) =
      (∫ t in Ioc (0 : ℝ) 1, Real.exp (-t) * t ^ (a - 1)) +
        (∫ t in Ioi (1 : ℝ), Real.exp (-t) * t ^ (a - 1)) := by
  obtain ⟨hIoc, hIoi⟩ := integrableOn_GammaIntegrand_Ioc_Ioi ha
  simpa [Ioc_union_Ioi_eq_Ioi zero_le_one] using
    MeasureTheory.setIntegral_union (Ioc_disjoint_Ioi_same (a := 0) (b := 1))
      measurableSet_Ioi hIoc hIoi

private lemma integral_exp_neg_rpow_Ioi_one_le {a : ℝ} (ha_pos : 0 < a) (ha_hi : a ≤ 1) :
    ∫ t in Ioi (1 : ℝ), Real.exp (-t) * t ^ (a - 1) ≤ Real.exp (-1) := by
  have h_ae : (fun t : ℝ => Real.exp (-t) * t ^ (a - 1)) ≤ᵐ[volume.restrict (Ioi 1)]
      (fun t : ℝ => Real.exp (-t)) := by
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
    have hpow : t ^ (a - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (le_of_lt (mem_Ioi.mp ht)) (by linarith)
    exact mul_le_of_le_one_right (Real.exp_pos _).le hpow
  exact (MeasureTheory.setIntegral_mono_ae_restrict (integrableOn_GammaIntegrand_Ioc_Ioi ha_pos).2
    (integrableOn_exp_neg_Ioi 1) h_ae).trans_eq (integral_exp_neg_Ioi 1)

private lemma integral_GammaIntegrand_Ioc_le {a : ℝ} (ha : 0 < a) :
    ∫ t in Ioc (0 : ℝ) 1, Real.exp (-t) * t ^ (a - 1) ≤ 1 / a := by
  have h_ae : (fun t : ℝ => Real.exp (-t) * t ^ (a - 1)) ≤ᵐ[volume.restrict (Ioc 0 1)]
      (fun t : ℝ => t ^ (a - 1)) := by
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun t ht => ?_)
    exact mul_le_of_le_one_left (Real.rpow_nonneg ht.1.le _)
      (Real.exp_le_one_iff.mpr (by linarith [ht.1]))
  have hIoc2 : IntegrableOn (fun t : ℝ => t ^ (a - 1)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 <| by
      simpa using intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < a - 1)
  have hmono := MeasureTheory.setIntegral_mono_ae_restrict
    (integrableOn_GammaIntegrand_Ioc_Ioi ha).1 hIoc2 h_ae
  have hrpow := integral_rpow (a := (0 : ℝ)) (b := (1 : ℝ)) (Or.inl (by linarith : -1 < a - 1))
  rw [intervalIntegral.integral_of_le zero_le_one] at hrpow
  exact hmono.trans_eq (by simpa [one_rpow, zero_rpow ha.ne', one_div] using hrpow)

/-- Vertical-strip bound: when `0 < a ≤ w.re ≤ 1`, we have `‖Γ(w)‖ ≤ 1 / a + exp (-1)`. -/
theorem norm_le_strip {w : ℂ} {a : ℝ} (ha : 0 < a) (hw_lo : a ≤ w.re) (hw_hi : w.re ≤ 1) :
    ‖Complex.Gamma w‖ ≤ 1 / a + Real.exp (-1) := by
  have hw_pos : 0 < w.re := ha.trans_le hw_lo
  have h_main : ‖Complex.Gamma w‖ ≤ 1 / w.re + Real.exp (-1) := by
    calc
      ‖Complex.Gamma w‖ ≤ Real.Gamma w.re := norm_le_Gamma_re hw_pos
      _ = (∫ t in Ioc (0 : ℝ) 1, Real.exp (-t) * t ^ (w.re - 1)) +
            (∫ t in Ioi (1 : ℝ), Real.exp (-t) * t ^ (w.re - 1)) := by
          rw [Real.Gamma_eq_integral hw_pos, integral_GammaIntegrand_eq_Ioc_add_Ioi hw_pos]
      _ ≤ 1 / w.re + Real.exp (-1) :=
          add_le_add (integral_GammaIntegrand_Ioc_le hw_pos)
            (integral_exp_neg_rpow_Ioi_one_le hw_pos hw_hi)
  exact h_main.trans (add_le_add_left (one_div_le_one_div_of_le ha hw_lo) _)

/-! ## Right-half-plane shifting and explicit-constant Stirling bounds -/

private lemma norm_Gamma_le_norm_Gamma_sub_mul_pow :
    ∀ {n : ℕ} {s : ℂ}, (n : ℝ) + 1 ≤ s.re →
      ‖Complex.Gamma s‖ ≤ ‖Complex.Gamma (s - n)‖ * ‖s‖ ^ n
  | 0, s, _ => by simp
  | n + 1, s, hs => by
    have hs_cast : (n : ℝ) + 1 + 1 ≤ s.re := by
      simpa only [Nat.cast_add, Nat.cast_one] using hs
    have hs_ge2 : (2 : ℝ) ≤ s.re := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hs1_ne : s - 1 ≠ 0 := fun h => by
      have hre : (s - 1).re = 0 := by simp [h]
      simp only [Complex.sub_re, Complex.one_re] at hre; linarith
    have hnorm_sub : ‖s - 1‖ ≤ ‖s‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
        Complex.one_im, sub_zero]
      nlinarith [sq_nonneg s.im]
    have hih := norm_Gamma_le_norm_Gamma_sub_mul_pow (n := n) (s := s - 1) (by
      simp only [Complex.sub_re, Complex.one_re]; linarith)
    have hstep : Complex.Gamma s = (s - 1) * Complex.Gamma (s - 1) := by
      simpa only [sub_add_cancel] using Complex.Gamma_add_one (s - 1) hs1_ne
    have hpow : ‖s - 1‖ ^ n ≤ ‖s‖ ^ n := pow_le_pow_left₀ (norm_nonneg _) hnorm_sub n
    calc
      ‖Complex.Gamma s‖ = ‖s - 1‖ * ‖Complex.Gamma (s - 1)‖ := by rw [hstep, norm_mul]
      _ ≤ ‖s‖ * (‖Complex.Gamma (s - ↑(n + 1))‖ * ‖s‖ ^ n) := by
          rw [show s - ↑(n + 1) = s - 1 - n by push_cast; ring]
          exact mul_le_mul hnorm_sub (hih.trans (mul_le_mul_of_nonneg_left hpow (norm_nonneg _)))
            (norm_nonneg _) (norm_nonneg _)
      _ = ‖Complex.Gamma (s - ↑(n + 1))‖ * ‖s‖ ^ (n + 1) := by ring

private lemma norm_Gamma_le_rpow_of_re_ge_one {s : ℂ} (hs : 1 ≤ s.re) :
    ‖Complex.Gamma s‖ ≤ (1 + ‖s‖) ^ ‖s‖ := by
  let m : ℕ := ⌊s.re⌋₊ - 1
  have h_floor_ge1 : 1 ≤ ⌊s.re⌋₊ := Nat.le_floor (by exact_mod_cast hs)
  have h_floor_le : (⌊s.re⌋₊ : ℝ) ≤ s.re := Nat.floor_le (by linarith)
  have h_floor_gt : s.re < (⌊s.re⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one s.re
  have hm_eq : (m : ℝ) = (⌊s.re⌋₊ : ℝ) - 1 := by
    simp [m, Nat.cast_sub h_floor_ge1, Nat.cast_one]
  have h_base : ‖Complex.Gamma (s - m)‖ ≤ 1 := by
    refine norm_le_one ?_ ?_ <;> simp only [Complex.sub_re, Complex.natCast_re, hm_eq] <;> linarith
  have hΓ_le_pow : ‖Complex.Gamma s‖ ≤ ‖s‖ ^ m := by
    have hshift := norm_Gamma_le_norm_Gamma_sub_mul_pow (n := m) (s := s) (by linarith)
    calc
      ‖Complex.Gamma s‖ ≤ ‖Complex.Gamma (s - m)‖ * ‖s‖ ^ m := hshift
      _ ≤ 1 * ‖s‖ ^ m := mul_le_mul_of_nonneg_right h_base (pow_nonneg (norm_nonneg _) _)
      _ = ‖s‖ ^ m := one_mul _
  have hm_le : (m : ℝ) ≤ ‖s‖ := by
    have : (m : ℝ) ≤ s.re := by linarith
    exact this.trans (Complex.re_le_norm s)
  rw [← Real.rpow_natCast] at hΓ_le_pow
  calc
    ‖Complex.Gamma s‖ ≤ ‖s‖ ^ (m : ℝ) := hΓ_le_pow
    _ ≤ (1 + ‖s‖) ^ (m : ℝ) :=
        Real.rpow_le_rpow (norm_nonneg _) (by linarith) (Nat.cast_nonneg m)
    _ ≤ (1 + ‖s‖) ^ ‖s‖ :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg s]) hm_le

/-- **Explicit-constant Stirling-type upper bound for `Re(s) ≥ 0` and `‖s‖ ≥ 1`** ([DLMF], §5.11):
`‖Γ(s)‖ ≤ exp (‖s‖ · log (1 + ‖s‖))`. -/
theorem stirling_bound_re_ge_zero {s : ℂ} (hs_re : 0 ≤ s.re) (hs_norm : 1 ≤ ‖s‖) :
    ‖Complex.Gamma s‖ ≤ Real.exp (‖s‖ * Real.log (1 + ‖s‖)) := by
  by_cases hs_ge_one : 1 ≤ s.re
  · calc
      ‖Complex.Gamma s‖ ≤ (1 + ‖s‖) ^ ‖s‖ := norm_Gamma_le_rpow_of_re_ge_one hs_ge_one
      _ = Real.exp (‖s‖ * Real.log (1 + ‖s‖)) := by
          rw [Real.rpow_def_of_pos (by linarith [norm_nonneg s]), mul_comm]
  · have h_le_one : ‖Complex.Gamma s‖ ≤ 1 := by
      refine (Complex.norm_Gamma_le_norm_Gamma_add_one hs_norm).trans (norm_le_one ?_ ?_)
      · simp only [Complex.add_re, Complex.one_re]; linarith
      · simp only [Complex.add_re, Complex.one_re]; linarith
    have hexp_ge : 1 ≤ Real.exp (‖s‖ * Real.log (1 + ‖s‖)) :=
      Real.one_le_exp (mul_nonneg (norm_nonneg _) (Real.log_nonneg (by linarith [norm_nonneg s])))
    exact h_le_one.trans hexp_ge

private lemma norm_Gamma_le_two_mul_norm_Gamma_add_one {z : ℂ} (hz_lb : (1 / 2 : ℝ) ≤ ‖z‖) :
    ‖Complex.Gamma z‖ ≤ 2 * ‖Complex.Gamma (z + 1)‖ := by
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le (by norm_num) hz_lb
  have hz : z ≠ 0 := norm_pos_iff.mp hz_pos
  have hinv : (‖z‖)⁻¹ ≤ (2 : ℝ) := by
    simpa [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) hz_lb
  have hnorm_eq : ‖Complex.Gamma z‖ = ‖Complex.Gamma (z + 1)‖ * ‖z‖⁻¹ := by
    rw [Complex.Gamma_add_one z hz, norm_mul, mul_comm ‖z‖ _, mul_inv_cancel_right₀ hz_pos.ne']
  rw [hnorm_eq, mul_comm 2 _]
  exact mul_le_mul_of_nonneg_left hinv (norm_nonneg _)

/-- Explicit-constant Stirling-type bound specialized to `Γ(s / 2)` for `re s ≥ 0` and
`1 ≤ ‖s‖`. -/
theorem half_bound_re_ge_zero {s : ℂ} (hs_re : 0 ≤ s.re) (hs_norm : 1 ≤ ‖s‖) :
    ‖Complex.Gamma (s / 2)‖ ≤ Real.exp (‖s‖ * Real.log (1 + ‖s‖)) := by
  by_cases hs2 : 2 ≤ s.re
  · have hs2_re : 0 ≤ (s / 2).re := by simp; linarith
    have hs2_norm : 1 ≤ ‖s / 2‖ := by
      simpa [norm_div, Complex.norm_ofNat] using (by linarith [Complex.re_le_norm s] : 1 ≤ ‖s‖ / 2)
    have hnorm_half : ‖s / 2‖ ≤ ‖s‖ := by
      rw [norm_div, Complex.norm_ofNat]
      exact half_le_self (norm_nonneg s)
    refine (stirling_bound_re_ge_zero hs2_re hs2_norm).trans (Real.exp_le_exp.mpr ?_)
    exact mul_le_mul hnorm_half
      (Real.log_le_log (by linarith [norm_nonneg (s / 2)]) (by linarith))
      (Real.log_nonneg (by linarith [norm_nonneg (s / 2)])) (norm_nonneg s)
  · have hs2_lb : (1 / 2 : ℝ) ≤ ‖s / 2‖ := by
      simpa [norm_div, Complex.norm_ofNat] using (by linarith : (1 / 2 : ℝ) ≤ ‖s‖ / 2)
    have hle2 : ‖Complex.Gamma (s / 2)‖ ≤ 2 := by
      have h1 : ‖Complex.Gamma (s / 2 + 1)‖ ≤ 1 :=
        norm_le_one (by simp; linarith) (by simp; linarith)
      linarith [norm_Gamma_le_two_mul_norm_Gamma_add_one hs2_lb]
    have hlog2 : Real.log 2 ≤ ‖s‖ * Real.log (1 + ‖s‖) := by
      have hlog : Real.log 2 ≤ Real.log (1 + ‖s‖) := Real.log_le_log zero_lt_two (by linarith)
      calc
        Real.log 2 = 1 * Real.log 2 := (one_mul _).symm
        _ ≤ ‖s‖ * Real.log 2 := mul_le_mul_of_nonneg_right hs_norm (Real.log_pos one_lt_two).le
        _ ≤ ‖s‖ * Real.log (1 + ‖s‖) := mul_le_mul_of_nonneg_left hlog (by linarith)
    exact hle2.trans (by simpa [Real.exp_log zero_lt_two] using Real.exp_le_exp.mpr hlog2)

private lemma norm_cpow_pi_neg_half_le_one {s : ℂ} (hs : 0 ≤ s.re) :
    ‖(Real.pi : ℂ) ^ (-s / 2)‖ ≤ 1 := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  have hpi_ge : (1 : ℝ) ≤ Real.pi := le_of_lt (by linarith [Real.pi_gt_three])
  have h_re : (-s / 2).re ≤ 0 := by simp; linarith
  exact Real.rpow_le_one_of_one_le_of_nonpos hpi_ge h_re

/-- Explicit-constant Stirling-type bound for Deligne's archimedean factor
`Complex.Gammaℝ s = π ^ (-s / 2) * Γ(s / 2)` on `0 ≤ s.re` and `1 ≤ ‖s‖`. -/
theorem gammaReal_bound_re_ge_zero {s : ℂ} (hs_re : 0 ≤ s.re) (hs_norm : 1 ≤ ‖s‖) :
    ‖Complex.Gammaℝ s‖ ≤ Real.exp (‖s‖ * Real.log (1 + ‖s‖)) := by
  rw [Complex.Gammaℝ_def]
  calc
    ‖(Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2)‖
        ≤ ‖(Real.pi : ℂ) ^ (-s / 2)‖ * ‖Complex.Gamma (s / 2)‖ := norm_mul_le _ _
    _ ≤ 1 * Real.exp (‖s‖ * Real.log (1 + ‖s‖)) :=
        mul_le_mul (norm_cpow_pi_neg_half_le_one hs_re)
          (half_bound_re_ge_zero hs_re hs_norm) (norm_nonneg _) zero_le_one
    _ = Real.exp (‖s‖ * Real.log (1 + ‖s‖)) := one_mul _

/-- Finite-order bound for `Complex.Gammaℝ` in the right half-plane `0 ≤ s.re`, `1 ≤ ‖s‖`:
`‖Complex.Gammaℝ s‖ ≤ Real.exp (‖s‖ ^ 2)` (`A = 1`, `B = 2`). -/
theorem gammaReal_finite_order {s : ℂ} (hs_re : 0 ≤ s.re) (hs_norm : 1 ≤ ‖s‖) :
    ‖Complex.Gammaℝ s‖ ≤ Real.exp (‖s‖ ^ 2) := by
  refine (gammaReal_bound_re_ge_zero hs_re hs_norm).trans (Real.exp_le_exp.mpr ?_)
  have h_log : Real.log (1 + ‖s‖) ≤ ‖s‖ :=
    (Real.log_le_iff_le_exp (by linarith [norm_nonneg s])).mpr
      (by linarith [Real.add_one_le_exp ‖s‖])
  calc
    ‖s‖ * Real.log (1 + ‖s‖) ≤ ‖s‖ * ‖s‖ := mul_le_mul_of_nonneg_left h_log (norm_nonneg s)
    _ = ‖s‖ ^ 2 := (sq ‖s‖).symm

end Cslib.ForMathlib.Analysis.SpecialFunctions.Gamma
