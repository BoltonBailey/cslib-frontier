/-
Copyright (c) 2026 Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davide Paglieri
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogDivLogLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# First-Order Euler–Maclaurin Continuation and Strip Bounds for `ζ(s)` and `ζ'(s)`

This module establishes the first-order Euler–Maclaurin analytic continuation of `riemannZeta` and
`deriv riemannZeta` to the half-plane `{s : ℂ | 0 < s.re}` and derives explicit polynomial-in-`log`
upper bounds in the vertical strip `1 - 1 / (2 * log |t|) ≤ σ ≤ 2`, `|t| ≥ 3`.

## Main results

* `Cslib.NumberTheory.DeLaValleePoussinPNT.riemannZeta_eq_eulerMaclaurin`: exact first-order
  Euler–Maclaurin identity for `riemannZeta s` on `{s | 0 < s.re}` (`s ≠ 1`) with cutoff `N ≥ 1`.
* `Cslib.NumberTheory.DeLaValleePoussinPNT.deriv_riemannZeta_eq_eulerMaclaurin`: exact first-order
  Euler–Maclaurin identity for `deriv riemannZeta s` on `{s | 0 < s.re}` (`s ≠ 1`).
* `Cslib.NumberTheory.DeLaValleePoussinPNT.norm_riemannZeta_le_of_re_ge`: explicit bound
  `‖riemannZeta s‖ ≤ 15 * Real.log |s.im|` for `|s.im| ≥ 3` and
  `1 - 1 / (2 * Real.log |s.im|) ≤ s.re ≤ 2`.
* `Cslib.NumberTheory.DeLaValleePoussinPNT.norm_deriv_riemannZeta_le_of_re_ge`: explicit bound
  `‖deriv riemannZeta s‖ ≤ 68 * (Real.log |s.im|) ^ 2` on the same strip.
* `Cslib.NumberTheory.DeLaValleePoussinPNT.norm_riemannZeta_one_add_le`: real-axis pole bound
  `‖riemannZeta (1 + δ)‖ ≤ 3 / δ` for `0 < δ ≤ 1`.

## Implementation notes

We prove the Euler–Maclaurin identity for `1 < s.re` by summing `eulerMaclaurin_step` from `N` to
`M` and passing to the limit `M → ∞`, then extend to `0 < s.re` via the identity theorem on the
entire normalization `ζ₁(s) = (s - 1) ζ(s)` (`DirichletCharacter.LFunctionTrivChar₁ 1`). The
derivative formula follows by differentiating the tail integral under the integral sign via
`hasDerivAt_integral_of_dominated_loc_of_deriv_le`. Choosing `N = ⌊|s.im|⌋₊` balances the finite
Dirichlet polynomial against the fractional-part tail integral, while `N = 1` yields the real-axis
pole bound `3 / δ`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Cslib.NumberTheory.DeLaValleePoussinPNT

open scoped BigOperators
open Complex MeasureTheory Filter Topology Set Finset
open DirichletCharacter (LFunctionTrivChar₁)

/-! ### Entire Normalization `ζ₁(s) = (s - 1) ζ(s)` -/

section ZetaOne

/-- Away from `s = 1`, `LFunctionTrivChar₁ 1 s = (s - 1) * riemannZeta s`. -/
public theorem LFunctionTrivChar₁_apply_of_ne_one {s : ℂ} (hs : s ≠ 1) :
    LFunctionTrivChar₁ 1 s = (s - 1) * riemannZeta s := by
  simp [DirichletCharacter.LFunctionTrivChar₁, DirichletCharacter.LFunctionTrivChar,
    DirichletCharacter.LFunction_modOne_eq, Function.update_of_ne hs]

/-- Logarithmic derivative of `ζ₁(s) = (s - 1) ζ(s)` away from `s = 1` where `ζ(s) ≠ 0`. -/
public theorem neg_logDeriv_LFunctionTrivChar₁_eq {s : ℂ} (hs : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    -deriv (LFunctionTrivChar₁ 1) s / LFunctionTrivChar₁ 1 s =
      -deriv riemannZeta s / riemannZeta s - 1 / (s - 1) := by
  have hderiv := DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one 1 hs
  simp only [DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq] at hderiv
  rw [hderiv, LFunctionTrivChar₁_apply_of_ne_one hs]
  field_simp [sub_ne_zero.mpr hs, hz]
  ring

end ZetaOne

/-! ### Fractional-Part Tail Integrals -/

section FractionalIntegrals

private lemma aesm_ofReal_cpow {a : ℝ} (ha : 0 < a) (z : ℂ) {S : Set ℝ}
    (hS : MeasurableSet S) (hsub : S ⊆ Ioi a) :
    AEStronglyMeasurable (fun u : ℝ => (u : ℂ) ^ z) (volume.restrict S) :=
  ContinuousOn.aestronglyMeasurable (fun u hu =>
    (Complex.continuousAt_ofReal_cpow_const u z
      (Or.inr (ha.trans (hsub hu)).ne')).continuousWithinAt)
    hS

private lemma norm_fract_cpow_le {u : ℝ} (hu : 0 < u) (s : ℂ) :
    ‖((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)‖ ≤ u ^ (-s.re - 1) := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Int.fract_nonneg u),
    Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.sub_re, Complex.neg_re, Complex.one_re]
  exact mul_le_of_le_one_left (by positivity) (Int.fract_lt_one u).le

private lemma norm_fract_log_cpow_le {u : ℝ} (hu : 1 < u) (s : ℂ) :
    ‖((Int.fract u : ℝ) : ℂ) * (Real.log u : ℂ) * (u : ℂ) ^ (-s - 1)‖ ≤
      Real.log u * u ^ (-s.re - 1) := by
  rw [mul_right_comm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hu.le),
    mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_fract_cpow_le (zero_lt_one.trans hu) s)
    (Real.log_nonneg hu.le)

private lemma integrableOn_Ioi_log_mul_rpow {a δ : ℝ} (ha : 1 ≤ a) (hδ : 0 < δ) :
    IntegrableOn (fun u : ℝ => Real.log u * u ^ (-δ - 1)) (Ioi a) volume := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  refine ((integrableOn_Ioi_rpow_of_lt (a := -(δ / 2) - 1)
      (by linarith) ha0).const_mul (2 / δ)).mono'
    (Real.measurable_log.mul (measurable_id.pow_const _)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu1 : 1 < u := ha.trans_lt hu
  have hu0 : 0 < u := zero_lt_one.trans hu1
  rw [Real.norm_of_nonneg (mul_nonneg (Real.log_nonneg hu1.le) (by positivity))]
  have hlog : Real.log u ≤ (2 / δ) * u ^ (δ / 2) := by
    have h1 : (δ / 2) * Real.log u ≤ u ^ (δ / 2) := by
      rw [Real.rpow_def_of_pos hu0]
      linarith [Real.add_one_le_exp (Real.log u * (δ / 2))]
    exact ((le_div_iff₀' (half_pos hδ)).mpr h1).trans_eq (by ring)
  rw [show -(δ / 2) - 1 = δ / 2 + (-δ - 1) by ring, Real.rpow_add hu0, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hlog (by positivity)

private lemma integral_Ioi_log_mul_rpow {a σ : ℝ} (ha : 1 ≤ a) (hσ : 0 < σ) :
    ∫ u in Ioi a, Real.log u * u ^ (-σ - 1) = (σ * Real.log a + 1) / (σ ^ 2 * a ^ σ) := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  let F : ℝ → ℝ := fun u => -(σ * Real.log u + 1) / σ ^ 2 * u ^ (-σ)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (f := F)
    (fun u hu => by
      have hu0 : 0 < u := ha0.trans_le hu
      refine (((((Real.hasDerivAt_log hu0.ne').const_mul σ).add_const 1).neg.div_const (σ ^ 2)).mul
        (Real.hasDerivAt_rpow_const (Or.inl hu0.ne'))).congr_deriv ?_
      dsimp only [Pi.neg_apply]
      rw [show -(σ * u⁻¹) / σ ^ 2 * u ^ (-σ) = -(σ * (u⁻¹ * u ^ (-σ))) / σ ^ 2 by ring,
        ← Real.rpow_neg_one u, ← Real.rpow_add hu0, sub_eq_add_neg, add_comm (-1 : ℝ)]
      field_simp [hσ.ne']
      ring)
    (integrableOn_Ioi_log_mul_rpow ha hσ)
    (Tendsto.congr' (f₁ := fun u => -1 / σ * (Real.log u / u ^ σ) + -1 / σ ^ 2 * u ^ (-σ))
      (l₂ := nhds (0 : ℝ))
      (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
        dsimp only [F]
        rw [Real.rpow_neg hu.le]
        field_simp [hσ.ne']
        ring)
      (by
        simpa only [mul_zero, add_zero] using
          ((isLittleO_log_rpow_atTop hσ).tendsto_div_nhds_zero.const_mul (-1 / σ)).add
            ((tendsto_rpow_neg_atTop hσ).const_mul (-1 / σ ^ 2))))]
  dsimp only [F]
  rw [Real.rpow_neg ha0.le]
  ring

variable {N : ℕ} {s : ℂ}

private lemma integrableOn_fract_cpow (hN : 1 ≤ N) (hs : 0 < s.re) :
    IntegrableOn (fun u : ℝ => ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1))
      (Ioi (N : ℝ)) volume := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  refine (integrableOn_Ioi_rpow_of_lt (a := -s.re - 1) (by linarith) hN0).mono'
    ((Complex.continuous_ofReal.measurable.comp measurable_fract).aestronglyMeasurable.mul
      (aesm_ofReal_cpow hN0 (-s - 1) measurableSet_Ioi subset_rfl)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact norm_fract_cpow_le (hN0.trans hu) s

private lemma integrableOn_fract_log_cpow (hN : 1 ≤ N) (hs : 0 < s.re) :
    IntegrableOn (fun u : ℝ => ((Int.fract u : ℝ) : ℂ) * (Real.log u : ℂ) * (u : ℂ) ^ (-s - 1))
      (Ioi (N : ℝ)) volume := by
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  refine (integrableOn_Ioi_log_mul_rpow hN1 hs).mono'
    ((((Complex.continuous_ofReal.measurable.comp measurable_fract).mul
      (Complex.continuous_ofReal.measurable.comp Real.measurable_log)).aestronglyMeasurable).mul
      (aesm_ofReal_cpow (zero_lt_one.trans_le hN1) (-s - 1) measurableSet_Ioi subset_rfl)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact norm_fract_log_cpow_le (hN1.trans_lt hu) s

private lemma norm_integral_fract_cpow_le (hN : 1 ≤ N) (hs : 0 < s.re) :
    ‖∫ u in Ioi (N : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)‖ ≤
      1 / (s.re * (N : ℝ) ^ s.re) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans <|
    (MeasureTheory.setIntegral_mono_on (integrableOn_fract_cpow hN hs).norm
      (integrableOn_Ioi_rpow_of_lt (by linarith) hN0) measurableSet_Ioi
      fun u hu => norm_fract_cpow_le (hN0.trans hu) s).trans_eq ?_
  rw [integral_Ioi_rpow_of_lt (by linarith) hN0, sub_add_cancel, Real.rpow_neg hN0.le]
  field_simp [hs.ne', (Real.rpow_pos_of_pos hN0 s.re).ne']

private lemma norm_integral_fract_log_cpow_le (hN : 1 ≤ N) (hs : 0 < s.re) :
    ‖∫ u in Ioi (N : ℝ), ((Int.fract u : ℝ) : ℂ) * (Real.log u : ℂ) * (u : ℂ) ^ (-s - 1)‖ ≤
      (s.re * Real.log (N : ℝ) + 1) / (s.re ^ 2 * (N : ℝ) ^ s.re) := by
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  exact (MeasureTheory.norm_integral_le_integral_norm _).trans <|
    (MeasureTheory.setIntegral_mono_on (integrableOn_fract_log_cpow hN hs).norm
      (integrableOn_Ioi_log_mul_rpow hN1 hs) measurableSet_Ioi
      fun u hu => norm_fract_log_cpow_le (hN1.trans_lt hu) s).trans_eq
      (integral_Ioi_log_mul_rpow hN1 hs)

private lemma intervalIntegrable_fract_cpow {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (s : ℂ) :
    IntervalIntegrable (fun u : ℝ => ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)) volume a b := by
  have hdom : IntegrableOn (fun u : ℝ => u ^ (-s.re - 1)) (Ioc a b) volume :=
    (continuousOn_id.rpow_const fun u (hu : u ∈ Icc a b) =>
      Or.inl (ha.trans_le hu.1).ne').integrableOn_Icc.mono_set Ioc_subset_Icc_self
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr <| hdom.mono'
    ((Complex.continuous_ofReal.measurable.comp measurable_fract).aestronglyMeasurable.mul
      (aesm_ofReal_cpow ha (-s - 1) measurableSet_Ioc fun _ hu => hu.1)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  exact norm_fract_cpow_le (ha.trans hu.1) s

end FractionalIntegrals

/-! ### Euler–Maclaurin Continuation for `ζ(s)` and `ζ'(s)` -/

section EulerMaclaurinContinuation

private lemma hasDerivAt_eulerMaclaurin_antideriv {n : ℕ} {s : ℂ} (hs : s ≠ 1) {u : ℝ}
    (hu0 : 0 < u) :
    HasDerivAt
      (fun x : ℝ => ((x : ℂ) - (n : ℂ)) * (x : ℂ) ^ (-s) + (x : ℂ) ^ (1 - s) / (s - 1))
      (-s * ((((u : ℝ) - (n : ℝ) : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1))) u := by
  have hslit : (u : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hu0)
  refine (((Complex.ofRealCLM.hasDerivAt.sub_const (n : ℂ)).mul
    ((hasDerivAt_id (u : ℂ)).cpow_const hslit |>.comp_ofReal)).add
    (((hasDerivAt_id (u : ℂ)).cpow_const hslit |>.comp_ofReal).div_const (s - 1))).congr_deriv ?_
  simp only [Complex.ofRealCLM_apply, id_eq, Complex.ofReal_one, Complex.ofReal_sub,
    Complex.ofReal_natCast, show (1 : ℂ) - s - 1 = -s by ring]
  field_simp [sub_ne_zero.mpr hs]
  ring

private lemma eulerMaclaurin_step {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : s ≠ 1) :
    ((n + 1 : ℕ) : ℂ) ^ (-s) =
      (((n : ℂ) ^ (1 - s) - ((n + 1 : ℕ) : ℂ) ^ (1 - s)) / (s - 1)) -
        s * ∫ u in (n : ℝ)..((n + 1 : ℕ) : ℝ),
          ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => hasDerivAt_eulerMaclaurin_antideriv (n := n) hs
      (hn0.trans_le (Set.uIcc_of_le hle ▸ hu).1))
    (ContinuousOn.intervalIntegrable fun u hu => (continuousAt_const.mul
      ((Complex.continuous_ofReal.continuousAt.comp (continuousAt_id.sub continuousAt_const)).mul
        (Complex.continuousAt_ofReal_cpow_const u (-s - 1)
          (Or.inr (hn0.trans_le (Set.uIcc_of_le hle ▸ hu).1).ne')))).continuousWithinAt)
  rw [intervalIntegral.integral_const_mul] at hftc
  simp only [Complex.ofReal_natCast, show (((n + 1 : ℕ) : ℂ) - n) = 1 by simp, one_mul, sub_self,
    zero_mul, zero_add] at hftc
  rw [show ∫ u in (n : ℝ)..((n + 1 : ℕ) : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1) =
      ∫ u in (n : ℝ)..((n + 1 : ℕ) : ℝ), (((u : ℝ) - (n : ℝ) : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1) by
    simp_rw [intervalIntegral.integral_of_le hle, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u ⟨h1, h2⟩ => ?_
    rw [Int.fract, Int.floor_eq_iff.mpr ⟨by exact_mod_cast h1.le, by simpa using h2⟩,
      Int.cast_natCast],
    sub_div]
  linear_combination -hftc

private lemma eulerMaclaurin_partial_sum {N M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M)
    {s : ℂ} (hs : s ≠ 1) :
    ∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s) =
      ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) +
        ((N : ℂ) ^ (1 - s) - (M : ℂ) ^ (1 - s)) / (s - 1) -
        s * ∫ u in (N : ℝ)..(M : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1) := by
  induction M, hNM using Nat.le_induction with
  | base =>
    simp only [sub_self, zero_div, add_zero, intervalIntegral.integral_same, mul_zero, sub_zero]
  | succ k hk ih =>
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_fract_cpow (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hk) s)
      (intervalIntegrable_fract_cpow (Nat.cast_pos.mpr (by omega))
        (Nat.cast_le.mpr (Nat.le_succ k) : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ)) s)
    rw [Finset.sum_Icc_succ_top (by omega), ih, eulerMaclaurin_step (hN.trans hk) hs]
    linear_combination -s * hadd

private lemma eulerMaclaurin_zeta_of_one_lt_re {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s =
      ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) + (N : ℂ) ^ (1 - s) / (s - 1) -
        s * ∫ u in Ioi (N : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1) := by
  have hspos : 0 < s.re := zero_lt_one.trans hs
  have hszero : s ≠ 0 := Complex.ne_zero_of_re_pos hspos
  have hlhs : Tendsto (fun M : ℕ => ∑ n ∈ Finset.Icc 1 M, (n : ℂ) ^ (-s))
      atTop (nhds (riemannZeta s)) := by
    refine ((zeta_eq_tsum_one_div_nat_cpow hs ▸ (Summable.of_norm <|
      (Real.summable_one_div_nat_rpow.mpr hs).congr fun n => by
        rcases eq_or_ne n 0 with rfl | hn
        · simp [hspos.ne', hszero]
        · rw [norm_div, norm_one, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]).hasSum
      ).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr fun M => ?_
    simp only [Function.comp_apply,
      Finset.sum_range_eq_add_Ico _ (Nat.succ_le_succ (Nat.zero_le M)),
      Nat.cast_zero, Complex.zero_cpow hszero, div_zero, zero_add]
    refine Finset.sum_congr ?_ fun n _ => by rw [one_div, Complex.cpow_neg]
    ext n
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  have hpow : Tendsto (fun M : ℕ => (M : ℂ) ^ (1 - s)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine ((tendsto_rpow_neg_atTop (sub_pos.mpr hs)).comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    simp [Complex.norm_natCast_cpow_of_pos (by omega : 0 < M), neg_sub]
  refine tendsto_nhds_unique (hlhs.congr' (by
    filter_upwards [eventually_ge_atTop N] with M hM
    exact eulerMaclaurin_partial_sum hN hM (ne_of_apply_ne Complex.re hs.ne')))
    (by
      simpa only [sub_zero] using
        (tendsto_const_nhds (x := ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)).add
          ((tendsto_const_nhds (x := (N : ℂ) ^ (1 - s)).sub hpow).div_const (s - 1))).sub
          ((MeasureTheory.intervalIntegral_tendsto_integral_Ioi (N : ℝ)
            (integrableOn_fract_cpow hN hspos) tendsto_natCast_atTop_atTop).const_mul s))

private lemma hasDerivAt_fract_integral {N : ℕ} (hN : 1 ≤ N) {s₀ : ℂ} (hs₀ : 0 < s₀.re) :
    HasDerivAt
      (fun s : ℂ => ∫ u in Ioi (N : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1))
      (-∫ u in Ioi (N : ℝ), ((Int.fract u : ℝ) : ℂ) * (Real.log u : ℂ) * (u : ℂ) ^ (-s₀ - 1))
      s₀ := by
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  set δ : ℝ := s₀.re / 2 with hδ_def
  have hδ : 0 < δ := half_pos hs₀
  have hball : Metric.ball s₀ δ ∈ nhds s₀ := Metric.ball_mem_nhds s₀ hδ
  have hre_ball : ∀ s ∈ Metric.ball s₀ δ, δ < s.re := fun s hs => by
    linarith [(abs_sub_le_iff.mp (Complex.sub_re s s₀ ▸ Complex.abs_re_le_norm (s - s₀))).2,
      Metric.mem_ball.mp hs, dist_eq_norm s s₀, hδ_def]
  rw [← MeasureTheory.integral_neg]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun s u => -(((Int.fract u : ℝ) : ℂ) * (Real.log u : ℂ) * (u : ℂ) ^ (-s - 1))) hball
    (Filter.Eventually.mono hball fun s hs =>
      (integrableOn_fract_cpow hN (hδ.trans (hre_ball s hs))).aestronglyMeasurable)
    (integrableOn_fract_cpow hN hs₀)
    (integrableOn_fract_log_cpow hN hs₀).aestronglyMeasurable.neg ?_
    (integrableOn_Ioi_log_mul_rpow hN1 hδ) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu s hs
    rw [norm_neg]
    exact (norm_fract_log_cpow_le (hN1.trans_lt hu) s).trans <| mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (hN1.trans_lt hu).le (by linarith [hre_ball s hs]))
      (Real.log_nonneg (hN1.trans_lt hu).le)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu s _
    have hu0 : 0 < u := zero_lt_one.trans (hN1.trans_lt hu)
    refine ((((hasDerivAt_id s).neg.sub_const 1).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr hu0.ne'))).const_mul _).congr_deriv ?_
    simp only [Pi.neg_apply, id_eq, ← Complex.ofReal_log hu0.le]
    ring

/-- **1st-Order Euler–Maclaurin Continuation of `ζ(s)`**: exact identity on `{s | 0 < s.re}`
with `s ≠ 1` for every cutoff `N ≥ 1`. -/
public theorem riemannZeta_eq_eulerMaclaurin {N : ℕ} (hN : 1 ≤ N) {s : ℂ}
    (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s =
      ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) + (N : ℂ) ^ (1 - s) / (s - 1) -
        s * ∫ u in Ioi (N : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1) := by
  let G : ℂ → ℂ := fun z =>
    (z - 1) * ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-z) + (N : ℂ) ^ (1 - z) -
      z * (z - 1) * ∫ u in Ioi (N : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-z - 1)
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hEq := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (DifferentiableOn.analyticOnNhd (f := G) (fun z hz =>
      (((differentiableAt_id.sub_const 1).mul (DifferentiableAt.fun_sum fun n hn =>
        ((hasDerivAt_id z).neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr
          (by have := (Finset.mem_Icc.mp hn).1; omega)))).differentiableAt)).add
        (((hasDerivAt_id z).const_sub 1).const_cpow
          (Or.inl (Nat.cast_ne_zero.mpr (by omega)))).differentiableAt |>.sub
        ((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).mul
          (hasDerivAt_fract_integral hN hz).differentiableAt)).differentiableWithinAt) hU)
    ((DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).differentiableOn.analyticOnNhd hU)
    (convex_halfSpace_gt Complex.reCLM.isLinear 0).isPreconnected
    (show (0 : ℝ) < (2 : ℂ).re by norm_num) (by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
      have hz1 : z ≠ 1 := ne_of_apply_ne Complex.re hz.ne'
      rw [LFunctionTrivChar₁_apply_of_ne_one hz1, eulerMaclaurin_zeta_of_one_lt_re hN hz]
      dsimp only [G]
      field_simp [sub_ne_zero.mpr hz1]) hs
  apply mul_left_cancel₀ (sub_ne_zero.mpr hs1)
  rw [← LFunctionTrivChar₁_apply_of_ne_one hs1, ← hEq]
  dsimp only [G]
  field_simp [sub_ne_zero.mpr hs1]

/-- **1st-Order Euler–Maclaurin Formula for `ζ'(s)`**: exact derivative identity on
`{s | 0 < s.re}` with `s ≠ 1` for every cutoff `N ≥ 1`. -/
public theorem deriv_riemannZeta_eq_eulerMaclaurin {N : ℕ} (hN : 1 ≤ N) {s : ℂ}
    (hs : 0 < s.re) (hs1 : s ≠ 1) :
    deriv riemannZeta s =
      -(∑ n ∈ Finset.Icc 1 N, (Real.log n : ℂ) * (n : ℂ) ^ (-s)) -
        (N : ℂ) ^ (1 - s) * (Real.log N : ℂ) / (s - 1) -
        (N : ℂ) ^ (1 - s) / (s - 1) ^ 2 -
        (∫ u in Ioi (N : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)) +
        s * ∫ u in Ioi (N : ℝ),
          ((Int.fract u : ℝ) : ℂ) * (Real.log u : ℂ) * (u : ℂ) ^ (-s - 1) := by
  rw [Filter.EventuallyEq.deriv_eq (Filter.Eventually.mono
    (((isOpen_lt continuous_const Complex.continuous_re).inter
      isOpen_compl_singleton).mem_nhds ⟨hs, hs1⟩)
    fun z hz => riemannZeta_eq_eulerMaclaurin hN hz.1 hz.2)]
  refine ((((HasDerivAt.fun_sum fun n hn =>
      (hasDerivAt_id s).neg.const_cpow
        (Or.inl (Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)))).add
    ((((hasDerivAt_id s).const_sub 1).const_cpow
      (Or.inl (Nat.cast_ne_zero.mpr (by omega)))).div
      ((hasDerivAt_id s).sub_const 1) (sub_ne_zero.mpr hs1))).sub
    ((hasDerivAt_id s).mul (hasDerivAt_fract_integral hN hs))).congr_deriv ?_).deriv
  simp only [Pi.neg_apply, id_eq, ← Complex.natCast_log, mul_neg, mul_one, one_mul,
    Finset.sum_neg_distrib]
  rw [Finset.sum_congr rfl fun _ _ => mul_comm _ _]
  field_simp [sub_ne_zero.mpr hs1]
  ring

end EulerMaclaurinContinuation

/-! ### Explicit Strip Bounds for `ζ(s)` and `ζ'(s)` -/

section StripBounds

private lemma rpow_one_sub_div {a σ : ℝ} (ha : 0 < a) :
    a ^ (1 - σ) / a = a ^ (-σ) := by
  rw [sub_eq_add_neg, Real.rpow_add ha, Real.rpow_one, mul_div_cancel_left₀ _ ha.ne']

private lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  nlinarith [Real.exp_pos (1 / 2 : ℝ), Real.exp_one_lt_d9,
    show Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 by
      rw [← Real.exp_natCast_mul, show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num]]

private lemma rpow_one_sub_re_le_two {N : ℕ} (hN : 1 ≤ N) {t σ : ℝ}
    (ht : 3 ≤ |t|) (hN_le : (N : ℝ) ≤ |t|) (hσ_lo : 1 - 1 / (2 * Real.log |t|) ≤ σ) :
    (N : ℝ) ^ (1 - σ) ≤ 2 := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hlogt : 1 < Real.log |t| := Cslib.ForMathlib.Real.one_lt_log_of_three_le ht
  rw [Real.rpow_def_of_pos hN0]
  refine (Real.exp_le_exp.mpr ?_).trans exp_half_le_two
  by_cases h1 : σ ≤ 1
  · exact (mul_le_mul (Real.log_le_log hN0 hN_le) (show 1 - σ ≤ 1 / (2 * Real.log |t|) by linarith)
      (by linarith) (by linarith)).trans_eq (by field_simp [(zero_lt_one.trans hlogt).ne'])
  · linarith [mul_nonpos_of_nonneg_of_nonpos (Real.log_nonneg (Nat.one_le_cast.mpr hN))
      (show 1 - σ ≤ 0 by linarith)]

/-- Elementary geometric inequalities for a point `s` in the strip `|s.im| ≥ 3`,
`1 - 1 / (2 * log |s.im|) ≤ s.re ≤ 2`. -/
private structure StripGeomBounds (s : ℂ) : Prop where
  log_gt_one : 1 < Real.log |s.im|
  re_gt_half : (1 / 2 : ℝ) < s.re
  ne_one : s ≠ 1
  im_le_norm_sub_one : |s.im| ≤ ‖s - 1‖
  norm_le : ‖s‖ ≤ (5 / 3 : ℝ) * |s.im|

private lemma strip_geom_bounds {s : ℂ} (ht : 3 ≤ |s.im|)
    (hlo : 1 - 1 / (2 * Real.log |s.im|) ≤ s.re) (hhi : s.re ≤ 2) :
    StripGeomBounds s := by
  have hlogt : 1 < Real.log |s.im| := Cslib.ForMathlib.Real.one_lt_log_of_three_le ht
  have hdiv : 1 / (2 * Real.log |s.im|) < 1 / 2 :=
    (div_lt_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
  refine ⟨hlogt, by linarith, fun h => by linarith [show (3 : ℝ) ≤ 0 by simpa [h] using ht],
    by simpa only [Complex.sub_im, Complex.one_im, sub_zero] using Complex.abs_im_le_norm (s - 1),
    by linarith [Complex.norm_le_abs_re_add_abs_im s, abs_of_pos (show 0 < s.re by linarith)]⟩

/-- Bounds for the Euler–Maclaurin cutoff `N = ⌊|s.im|⌋₊` in the strip `|s.im| ≥ 3`,
`1 - 1 / (2 * log |s.im|) ≤ s.re`. -/
private structure StripCutoffBounds (s : ℂ) : Prop where
  one_le : 1 ≤ ⌊|s.im|⌋₊
  pos : (0 : ℝ) < (⌊|s.im|⌋₊ : ℝ)
  two_thirds_le : (2 / 3 : ℝ) * |s.im| ≤ (⌊|s.im|⌋₊ : ℝ)
  le_abs_im : (⌊|s.im|⌋₊ : ℝ) ≤ |s.im|
  rpow_le_two : (⌊|s.im|⌋₊ : ℝ) ^ (1 - s.re) ≤ 2
  norm_cpow_le_two : ‖(⌊|s.im|⌋₊ : ℂ) ^ (1 - s)‖ ≤ 2

private lemma strip_cutoff_bounds {s : ℂ} (ht : 3 ≤ |s.im|)
    (hlo : 1 - 1 / (2 * Real.log |s.im|) ≤ s.re) :
    StripCutoffBounds s := by
  have hN1 : 1 ≤ ⌊|s.im|⌋₊ := le_trans (b := 3) (by norm_num) (Nat.le_floor (by exact_mod_cast ht))
  have hN_le : (⌊|s.im|⌋₊ : ℝ) ≤ |s.im| := Nat.floor_le (abs_nonneg s.im)
  have hrpow := rpow_one_sub_re_le_two hN1 ht hN_le hlo
  exact ⟨hN1, Nat.cast_pos.mpr (by omega), by linarith [Nat.sub_one_lt_floor |s.im|], hN_le, hrpow,
    by simpa only [Complex.norm_natCast_cpow_of_pos (by omega : 0 < ⌊|s.im|⌋₊), Complex.sub_re,
      Complex.one_re] using hrpow⟩

private lemma sum_norm_cpow_strip_le {s : ℂ} (hg : StripGeomBounds s) (hc : StripCutoffBounds s) :
    ∑ n ∈ Finset.Icc 1 ⌊|s.im|⌋₊, ‖(n : ℂ) ^ (-s)‖ ≤ 4 * Real.log |s.im| := by
  have hle : ∑ n ∈ Finset.Icc 1 ⌊|s.im|⌋₊, ‖(n : ℂ) ^ (-s)‖ ≤
      2 * ∑ n ∈ Finset.Icc 1 ⌊|s.im|⌋₊, (1 : ℝ) / n := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
    have hn1_r : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
    have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hn1_r
    rw [Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re, ← rpow_one_sub_div hn0,
      div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    by_cases h1 : s.re ≤ 1
    · exact (Real.rpow_le_rpow hn0.le (Nat.cast_le.mpr hnN) (by linarith)).trans hc.rpow_le_two
    · exact (Real.rpow_le_one_of_one_le_of_nonpos hn1_r (by linarith)).trans (by norm_num)
  have hharm : ∑ n ∈ Finset.Icc 1 ⌊|s.im|⌋₊, (1 : ℝ) / n ≤ 1 + Real.log (⌊|s.im|⌋₊ : ℝ) := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div] using
      harmonic_le_one_add_log ⌊|s.im|⌋₊
  linarith [hharm, Real.log_le_log hc.pos hc.le_abs_im, hg.log_gt_one]

private lemma norm_s_div_re_rpow_le {s : ℂ} (ht : 3 ≤ |s.im|) (hg : StripGeomBounds s)
    (hc : StripCutoffBounds s) :
    ‖s‖ / (s.re * (⌊|s.im|⌋₊ : ℝ) ^ s.re) ≤ 10 := by
  have hN0 : (0 : ℝ) < ⌊|s.im|⌋₊ := hc.pos
  rw [div_mul_eq_div_div, div_eq_mul_inv (‖s‖ / _), ← Real.rpow_neg hN0.le,
    ← rpow_one_sub_div hN0, div_mul_div_comm, mul_comm s.re]
  refine (div_le_div₀ (by positivity)
    (mul_le_mul hg.norm_le hc.rpow_le_two (by positivity) (by linarith)) (by linarith)
    (by nlinarith [hg.re_gt_half, hc.two_thirds_le] :
      (1 / 3 : ℝ) * |s.im| ≤ ⌊|s.im|⌋₊ * s.re)).trans_eq ?_
  field_simp [show |s.im| ≠ 0 by linarith]
  norm_num

/-- **Explicit Euler–Maclaurin Bound for `ζ(s)`**:
`‖riemannZeta s‖ ≤ 15 * Real.log |s.im|` for `|s.im| ≥ 3` and
`1 - 1 / (2 * Real.log |s.im|) ≤ s.re ≤ 2`. -/
public theorem norm_riemannZeta_le_of_re_ge {s : ℂ} (ht : 3 ≤ |s.im|)
    (hlo : 1 - 1 / (2 * Real.log |s.im|) ≤ s.re) (hhi : s.re ≤ 2) :
    ‖riemannZeta s‖ ≤ 15 * Real.log |s.im| := by
  have hg := strip_geom_bounds ht hlo hhi
  have hs_pos : 0 < s.re := by linarith [hg.re_gt_half]
  have hc := strip_cutoff_bounds ht hlo
  rw [riemannZeta_eq_eulerMaclaurin hc.one_le hs_pos hg.ne_one]
  have hsum_bd := (norm_sum_le _ _).trans (sum_norm_cpow_strip_le hg hc)
  have hmid_bd : ‖(⌊|s.im|⌋₊ : ℂ) ^ (1 - s) / (s - 1)‖ ≤ 2 / 3 := by
    rw [norm_div]
    exact (div_le_div₀ (by norm_num) hc.norm_cpow_le_two (by linarith) hg.im_le_norm_sub_one).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht)
  have hint_bd : ‖s * ∫ u in Ioi (⌊|s.im|⌋₊ : ℝ),
      ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)‖ ≤ 10 := by
    rw [norm_mul]
    exact ((mul_le_mul_of_nonneg_left (norm_integral_fract_cpow_le hc.one_le hs_pos)
      (norm_nonneg s)).trans_eq (mul_one_div _ _)).trans (norm_s_div_re_rpow_le ht hg hc)
  refine ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  linarith [hg.log_gt_one]

private lemma norm_s_mul_integral_fract_log_cpow_le {s : ℂ} (ht : 3 ≤ |s.im|) (hhi : s.re ≤ 2)
    (hg : StripGeomBounds s) (hc : StripCutoffBounds s) :
    ‖s * ∫ u in Ioi (⌊|s.im|⌋₊ : ℝ),
        ((Int.fract u : ℝ) : ℂ) * (Real.log u : ℂ) * (u : ℂ) ^ (-s - 1)‖ ≤
      60 * (Real.log |s.im|) ^ 2 := by
  have hs_pos : 0 < s.re := by linarith [hg.re_gt_half]
  have hlogt0 : 0 < Real.log |s.im| := zero_lt_one.trans hg.log_gt_one
  have hlogN_le := Real.log_le_log hc.pos hc.le_abs_im
  rw [norm_mul]
  have hfac : (s.re * Real.log (⌊|s.im|⌋₊ : ℝ) + 1) / s.re ≤ 6 * Real.log |s.im| :=
    (div_le_div₀ (c := 3 * Real.log |s.im|) (by positivity) (by nlinarith [hg.log_gt_one])
      (by norm_num) hg.re_gt_half.le).trans_eq (by ring)
  have h1 := ((mul_le_mul_of_nonneg_left (norm_integral_fract_log_cpow_le hc.one_le hs_pos)
    (norm_nonneg s)).trans_eq (by ring : ‖s‖ * ((s.re * Real.log (⌊|s.im|⌋₊ : ℝ) + 1) /
      (s.re ^ 2 * (⌊|s.im|⌋₊ : ℝ) ^ s.re)) =
      (‖s‖ / (s.re * (⌊|s.im|⌋₊ : ℝ) ^ s.re)) *
        ((s.re * Real.log (⌊|s.im|⌋₊ : ℝ) + 1) / s.re))).trans
    (mul_le_mul (norm_s_div_re_rpow_le ht hg hc) hfac (by positivity) (by norm_num))
  nlinarith [hg.log_gt_one]

/-- **Explicit Euler–Maclaurin Bound for `ζ'(s)`**:
`‖deriv riemannZeta s‖ ≤ 68 * (Real.log |s.im|) ^ 2` for `|s.im| ≥ 3` and
`1 - 1 / (2 * Real.log |s.im|) ≤ s.re ≤ 2`. -/
public theorem norm_deriv_riemannZeta_le_of_re_ge {s : ℂ} (ht : 3 ≤ |s.im|)
    (hlo : 1 - 1 / (2 * Real.log |s.im|) ≤ s.re) (hhi : s.re ≤ 2) :
    ‖deriv riemannZeta s‖ ≤ 68 * (Real.log |s.im|) ^ 2 := by
  have hg := strip_geom_bounds ht hlo hhi
  have hlogt0 : 0 < Real.log |s.im| := zero_lt_one.trans hg.log_gt_one
  have hc := strip_cutoff_bounds ht hlo
  set N : ℕ := ⌊|s.im|⌋₊
  have hs_pos : 0 < s.re := by linarith [hg.re_gt_half]
  have hN1_r : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hc.one_le
  have hlogN_le : Real.log (N : ℝ) ≤ Real.log |s.im| := Real.log_le_log hc.pos hc.le_abs_im
  rw [deriv_riemannZeta_eq_eulerMaclaurin hc.one_le hs_pos hg.ne_one]
  have hb1 : ‖-(∑ n ∈ Finset.Icc 1 N, (Real.log n : ℂ) * (n : ℂ) ^ (-s))‖ ≤
      4 * (Real.log |s.im|) ^ 2 := by
    rw [norm_neg]
    refine (norm_sum_le _ _).trans <|
      (Finset.sum_le_sum (g := fun n : ℕ => Real.log |s.im| * ‖(n : ℂ) ^ (-s)‖) fun n hn => by
        have ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
        rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hn1))]
        exact mul_le_mul_of_nonneg_right
          ((Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hnN)).trans hlogN_le)
          (norm_nonneg _)).trans ?_
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (sum_norm_cpow_strip_le hg hc) hlogt0.le).trans_eq (by ring)
  have hb2 : ‖(N : ℂ) ^ (1 - s) * (Real.log N : ℂ) / (s - 1)‖ ≤ 2 * Real.log |s.im| / 3 := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hN1_r)]
    exact (div_le_div₀ (by positivity)
      (mul_le_mul hc.norm_cpow_le_two hlogN_le (Real.log_nonneg hN1_r) (by norm_num)) (by linarith)
      hg.im_le_norm_sub_one).trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) ht)
  have hb3 : ‖(N : ℂ) ^ (1 - s) / (s - 1) ^ 2‖ ≤ 2 / 9 := by
    rw [norm_div, norm_pow]
    exact div_le_div₀ (by norm_num) hc.norm_cpow_le_two (by norm_num)
      (show (9 : ℝ) ≤ ‖s - 1‖ ^ 2 by nlinarith [hg.im_le_norm_sub_one])
  have hb4 : ‖∫ u in Ioi (N : ℝ), ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)‖ ≤ 2 :=
    (norm_integral_fract_cpow_le hc.one_le hs_pos).trans
      ((div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        (show (1 / 2 : ℝ) ≤ s.re * (N : ℝ) ^ s.re by
          nlinarith [Real.one_le_rpow hN1_r hs_pos.le, hg.re_gt_half])).trans_eq (by norm_num))
  refine ((norm_add_le _ _).trans <| add_le_add ((norm_sub_le _ _).trans <|
    add_le_add ((norm_sub_le _ _).trans <|
      add_le_add (norm_sub_le _ _) le_rfl) le_rfl) le_rfl).trans ?_
  linarith [norm_s_mul_integral_fract_log_cpow_le ht hhi hg hc,
    le_self_pow₀ hg.log_gt_one.le (by norm_num : 2 ≠ 0), hg.log_gt_one]

/-- Explicit real-axis pole bound `‖riemannZeta (1 + δ)‖ ≤ 3 / δ` for `0 < δ ≤ 1`, obtained from
the `N = 1` Euler–Maclaurin formula. -/
public theorem norm_riemannZeta_one_add_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ‖riemannZeta (1 + δ)‖ ≤ 3 / δ := by
  have hre : 0 < (1 + (δ : ℂ)).re := by
    linarith [Complex.add_re 1 δ, Complex.one_re, Complex.ofReal_re δ]
  rw [riemannZeta_eq_eulerMaclaurin (N := 1) le_rfl hre (by simp [hδ.ne'])]
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Complex.one_cpow,
    add_sub_cancel_left]
  refine ((norm_sub_le _ _).trans <| (add_le_add (norm_add_le _ _) le_rfl).trans <|
    add_le_add (add_le_add (norm_one (α := ℂ)).le (by
      rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hδ.le] :
      ‖(1 : ℂ) / δ‖ ≤ 1 / δ)) (by
      rw [norm_mul, show ‖(1 : ℂ) + δ‖ = 1 + δ by
        rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]]
      exact (mul_le_mul_of_nonneg_left (by
        simpa only [Nat.cast_one, Real.one_rpow, mul_one, Complex.add_re, Complex.one_re,
          Complex.ofReal_re] using norm_integral_fract_cpow_le (N := 1) le_rfl hre)
        (by linarith)).trans_eq (mul_one_div_cancel (by linarith)) :
      ‖(1 + (δ : ℂ)) * ∫ u in Ioi (1 : ℝ),
        ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-(1 + (δ : ℂ)) - 1)‖ ≤ 1)).trans
    ((le_div_iff₀ hδ).mpr ?_)
  rw [add_mul, add_mul, one_div_mul_cancel hδ.ne']
  linarith

end StripBounds

end Cslib.NumberTheory.DeLaValleePoussinPNT
