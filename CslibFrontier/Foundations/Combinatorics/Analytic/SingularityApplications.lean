/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

import CslibFrontier.Foundations.Combinatorics.Analytic.SingularityAnalysis
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial Applications of Singularity Analysis

This leaf module applies the Flajolet–Odlyzko dominant-singularity transfer theorem from
`CslibFrontier.Foundations.Combinatorics.Analytic.SingularityAnalysis` to two flagship algebraic
generating functions (`[FlajoletSedgewick2009, Chapter I, Section I.5, Example I.13 (p. 67);
Chapter VI, Section VI.1, Eq. (1) (p. 377), Section VI.2, Figure VI.3 (p. 384) and Figure VI.5
(p. 388)]`):

* **Central binomial coefficients** `(2 * n).choose n`: proves the analytic generating function
  `(1 - 4 * z) ^ (-1 / 2) = ∑ (2 * n).choose n * z ^ n` on `Metric.eball 0 (1 / 4)`
  (`hasFPowerSeriesOnBall_centralBinom`) and transfers the square-root singularity at `ρ = 1 / 4`
  to obtain `((2 * n).choose n : ℝ) ~ 4 ^ n / √(π * n)` (`centralBinom_isEquivalent`).
* **Catalan numbers** `catalan n`: proves the analytic generating function
  `(1 - (1 - 4 * z) ^ (1 / 2)) / (2 * z) = ∑ catalan n * z ^ n` on `Metric.eball 0 (1 / 4)`
  (`hasFPowerSeriesOnBall_catalan`) and transfers the singular part `-2 * (1 - 4 * z) ^ (1 / 2)`
  at `ρ = 1 / 4` to obtain `(catalan n : ℝ) ~ 4 ^ n / (√π * n ^ (3 / 2))` (`catalan_isEquivalent`).

## Main results

* `Cslib.Combinatorics.Analytic.hasFPowerSeriesOnBall_centralBinom`: analytic OGF
  `(1 - 4 * z) ^ (-1 / 2)` for central binomial coefficients on `eball 0 (1 / 4)`.
* `Cslib.Combinatorics.Analytic.centralBinom_isEquivalent`: asymptotic equivalence
  `((2 * n).choose n : ℝ) ~ 4 ^ n / √(π * n)` via `singularity_transfer_isEquivalent`.
* `Cslib.Combinatorics.Analytic.hasFPowerSeriesOnBall_catalan`: analytic OGF
  `(1 - (1 - 4 * z) ^ (1 / 2)) / (2 * z)` for Catalan numbers on `eball 0 (1 / 4)`.
* `Cslib.Combinatorics.Analytic.catalan_isEquivalent`: asymptotic equivalence
  `(catalan n : ℝ) ~ 4 ^ n / (√π * n ^ (3 / 2))` via `singularity_transfer_isEquivalent`.

## References

* `[FlajoletSedgewick2009]`, Chapter I: Section I.5, Example I.13 (p. 67); Chapter VI: Section VI.1,
  Eq. (1) (p. 377), Section VI.2, Figure VI.3 (p. 384) and Figure VI.5 (p. 388).
-/

public section

open Complex Metric Set Filter Asymptotics
open scoped Topology NNReal ENNReal

namespace Cslib.Combinatorics.Analytic

private lemma half_ne_neg_nat (k : ℕ) : (1 / 2 : ℂ) ≠ -(k : ℂ) := by
  intro h
  have hre := congrArg Complex.re h
  simp only [div_ofNat_re, one_re, neg_re, natCast_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma neg_half_ne_neg_nat (k : ℕ) : (-(1 / 2 : ℂ)) ≠ -(k : ℂ) := by
  intro h
  have hre := congrArg Complex.re h
  simp only [neg_re, div_ofNat_re, one_re, natCast_re] at hre
  have h2 : (2 * k : ℕ) = 1 := by exact_mod_cast (show (2 * (k : ℝ)) = 1 by linarith)
  omega

private lemma gamma_one_half_eq_sqrt_pi : Complex.Gamma (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
  rw [Complex.Gamma_one_half_eq, Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
  norm_num

private lemma gamma_neg_one_half_eq :
    Complex.Gamma (-(1 / 2 : ℂ)) = -(2 : ℂ) * (Real.sqrt Real.pi : ℂ) := by
  have h1 := Complex.Gamma_add_one (-(1 / 2 : ℂ)) (by norm_num)
  rw [show -(1 / 2 : ℂ) + 1 = 1 / 2 by norm_num, gamma_one_half_eq_sqrt_pi] at h1
  linear_combination 2 * h1

private lemma enorm_quarter : ‖(1 / 4 : ℂ)‖ₑ = ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  rw [eNorm_eq_nnNorm, nnNorm_div, nnNorm_one, Complex.nnNorm_ofNat]

/-- Exact identity `Ring.choose (1 / 2 + n - 1) n * 4 ^ n = (2 * n).choose n` by induction via
`Nat.succ_mul_centralBinom_succ`. -/
private lemma choose_half_mul_four_pow (n : ℕ) :
    Ring.choose ((1 / 2 : ℂ) + n - 1) n * (4 : ℂ) ^ n = ((2 * n).choose n : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := Ring.choose_add_smul_choose ((1 / 2 : ℂ) + n - 1) n 1
    rw [Nat.choose_one_right, Ring.choose_one_right, nsmul_eq_mul, Nat.cast_one, sub_add_cancel]
      at hstep
    have hrec : ((n + 1 : ℕ) : ℂ) * Ring.choose ((1 / 2 : ℂ) + (n + 1 : ℕ) - 1) (n + 1) =
        ((1 / 2 : ℂ) + n) * Ring.choose ((1 / 2 : ℂ) + n - 1) n := by
      rw [show (1 / 2 : ℂ) + (n + 1 : ℕ) - 1 = (1 / 2 : ℂ) + n by push_cast; ring, hstep]
    have hcb : ((n + 1 : ℕ) : ℂ) * ((2 * (n + 1)).choose (n + 1) : ℂ) =
        2 * (2 * (n : ℂ) + 1) * ((2 * n).choose n : ℂ) := by
      have h := Nat.succ_mul_centralBinom_succ n
      simp only [Nat.centralBinom_eq_two_mul_choose] at h
      exact_mod_cast h
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n) : ((n + 1 : ℕ) : ℂ) ≠ 0)
    rw [hcb, ← ih, ← mul_assoc, hrec, pow_succ]
    ring

/-- Holomorphicity of `(1 - 4 * z) ^ s` on the scaled `Δ`-domain `(1 / 4) * Δ(2, π / 4)`. -/
private lemma differentiableOn_one_sub_four_mul_cpow (s : ℂ) :
    DifferentiableOn ℂ (fun z : ℂ => (1 - 4 * z) ^ s)
      (((1 / 4 : ℂ) * ·) '' deltaDomain 2 (Real.pi / 4)) :=
  (differentiableOn_one_sub_cpow_deltaDomain (R := 2) (φ := Real.pi / 4)
    (by positivity) s).comp (differentiableOn_id.const_mul (4 : ℂ)) fun _ ⟨w, hw, hz⟩ => by
      subst hz
      simpa only [id_eq, ← mul_assoc, (show (4 : ℂ) * (1 / 4) = 1 by norm_num), one_mul] using hw

/-- **Analytic OGF of central binomial coefficients**:
`(1 - 4 * z) ^ (-1 / 2) = ∑ (2 * n).choose n * z ^ n` on `Metric.eball 0 (1 / 4)`. -/
theorem hasFPowerSeriesOnBall_centralBinom :
    HasFPowerSeriesOnBall (fun z : ℂ => (1 - 4 * z) ^ (-(1 / 2 : ℂ)))
      (FormalMultilinearSeries.ofScalars ℂ fun n => ((2 * n).choose n : ℂ))
      0 ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  have hbase := hasFPowerSeriesOnBall_one_sub_div_neg_cpow (1 / 2 : ℂ)
    (ρ := (1 / 4 : ℂ)) (by norm_num)
  rw [enorm_quarter] at hbase
  convert hbase.congr fun z _ => ?_ using 1
  · congr 1
    ext n
    rw [show ((1 / 4 : ℂ)⁻¹) = (4 : ℂ) by norm_num, choose_half_mul_four_pow]
  · dsimp only
    congr 1
    ring

/-- **Central binomial asymptotic equivalence**
(`[FlajoletSedgewick2009, Section VI.1, Eq. (1), p. 377]` and
`[FlajoletSedgewick2009, Section VI.2, Figure VI.5, p. 388]`):
`((2 * n).choose n : ℝ) ~ 4 ^ n / √(π * n)` as `n → ∞`, proved via the Flajolet–Odlyzko
dominant-singularity transfer theorem `singularity_transfer_isEquivalent`. -/
theorem centralBinom_isEquivalent :
    (fun n : ℕ => ((2 * n).choose n : ℝ)) ~[atTop]
      fun n : ℕ => (4 : ℝ) ^ n / Real.sqrt (Real.pi * n) := by
  have hasymp : (fun z : ℂ => (1 - 4 * z) ^ (-(1 / 2 : ℂ))) ~[nhdsWithin (1 / 4)
      (((1 / 4 : ℂ) * ·) '' deltaDomain 2 (Real.pi / 4))]
      fun z : ℂ => (1 : ℂ) * (1 - z / (1 / 4 : ℂ)) ^ (-(1 / 2 : ℂ)) :=
    Filter.EventuallyEq.isEquivalent <| Eventually.of_forall fun z => by
      dsimp only; rw [one_mul]; congr 1; ring
  have htrans := singularity_transfer_isEquivalent (R := 2) (φ := Real.pi / 4)
    (ρ := (1 / 4 : ℂ)) (c := 1) (α := (1 / 2 : ℂ))
    (by norm_num) (by linarith [Real.pi_pos]) (by norm_num) half_ne_neg_nat
    (differentiableOn_one_sub_four_mul_cpow _) hasFPowerSeriesOnBall_centralBinom.hasFPowerSeriesAt
    hasymp
  have hleft : (fun n : ℕ => (((2 * n).choose n : ℝ) : ℂ)) =ᶠ[atTop]
      fun n => (FormalMultilinearSeries.ofScalars ℂ fun m => ((2 * m).choose m : ℂ)).coeff n :=
    Eventually.of_forall fun n => by
      simp only [FormalMultilinearSeries.coeff_ofScalars, Complex.ofReal_natCast]
  have hright : (fun n : ℕ => (1 : ℂ) * (1 / 4 : ℂ)⁻¹ ^ n *
        ((n : ℂ) ^ ((1 / 2 : ℂ) - 1) / Complex.Gamma (1 / 2 : ℂ))) =ᶠ[atTop]
      fun n : ℕ => (((4 : ℝ) ^ n / Real.sqrt (Real.pi * n) : ℝ) : ℂ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hpow : (n : ℂ) ^ ((1 / 2 : ℂ) - 1) = ((Real.sqrt n)⁻¹ : ℝ) := by
      rw [show (1 / 2 : ℂ) - 1 = -((1 / 2 : ℝ) : ℂ) by push_cast; norm_num, Complex.cpow_neg,
        ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hn_pos.le, ← Real.sqrt_eq_rpow,
        Complex.ofReal_inv]
    rw [one_mul, show ((1 / 4 : ℂ)⁻¹) = (4 : ℂ) by norm_num, gamma_one_half_eq_sqrt_pi, hpow,
      Real.sqrt_mul Real.pi_pos.le]
    push_cast
    ring
  have hC := (hleft.trans_isEquivalent (htrans.trans hright.isEquivalent)).isLittleO
  exact Complex.isLittleO_ofReal_right.mp <| Complex.isLittleO_ofReal_left.mp <|
    hC.congr' (.of_forall fun _ => by simp only [Pi.sub_apply, Complex.ofReal_sub]) .rfl

/-- The complex generating function of the Catalan numbers, with the removable singularity at `0`
filled by its limit `1`. -/
private noncomputable def catalanGF (z : ℂ) : ℂ :=
  if z = 0 then 1 else (1 - (1 - 4 * z) ^ ((1 / 2 : ℂ))) / (2 * z)

/-- Exact coefficient identity linking the `(n + 1)`-th Taylor coefficient of
`(1 - (1 - 4 * z) ^ (1 / 2)) / 2` to `catalan n`. -/
private lemma catalan_coeff_eq (n : ℕ) :
    -(1 / 2 : ℂ) * (Ring.choose (-(1 / 2 : ℂ) + (n + 1 : ℕ) - 1) (n + 1) * (4 : ℂ) ^ (n + 1)) =
      (catalan n : ℂ) := by
  have hstep := Ring.choose_smul_choose ((1 / 2 : ℂ) + n - 1) (show n ≤ n + 1 by omega)
  rw [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
    nsmul_eq_mul] at hstep
  have hrec : ((n + 1 : ℕ) : ℂ) * Ring.choose (-(1 / 2 : ℂ) + (n + 1 : ℕ) - 1) (n + 1) =
      Ring.choose ((1 / 2 : ℂ) + n - 1) n * (-(1 / 2 : ℂ)) := by
    rw [show -(1 / 2 : ℂ) + (n + 1 : ℕ) - 1 = (1 / 2 : ℂ) + n - 1 by push_cast; ring, hstep]
    congr 1; ring
  have hcat : ((n + 1 : ℕ) : ℂ) * (catalan n : ℂ) = ((2 * n).choose n : ℂ) := by
    exact_mod_cast (Nat.centralBinom_eq_two_mul_choose n ▸ succ_mul_catalan_eq_centralBinom n)
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n) : ((n + 1 : ℕ) : ℂ) ≠ 0)
  rw [hcat, ← choose_half_mul_four_pow n, pow_succ]
  linear_combination -(1 / 2 : ℂ) * (4 : ℂ) ^ n * 4 * hrec

/-- **Analytic OGF of Catalan numbers**
(`[FlajoletSedgewick2009, Section I.5, Example I.13, p. 67]`):
`(1 - (1 - 4 * z) ^ (1 / 2)) / (2 * z) = ∑ catalan n * z ^ n` on `Metric.eball 0 (1 / 4)`
(with the removable singularity at `z = 0` taking value `1`). -/
theorem hasFPowerSeriesOnBall_catalan :
    HasFPowerSeriesOnBall
      (fun z : ℂ => if z = 0 then 1 else (1 - (1 - 4 * z) ^ ((1 / 2 : ℂ))) / (2 * z))
      (FormalMultilinearSeries.ofScalars ℂ fun n => (catalan n : ℂ))
      0 ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  have hbase := hasFPowerSeriesOnBall_one_sub_div_neg_cpow (-(1 / 2 : ℂ))
    (ρ := (1 / 4 : ℂ)) (by norm_num)
  rw [enorm_quarter] at hbase
  let pcat := FormalMultilinearSeries.ofScalars ℂ fun n => (catalan n : ℂ)
  have hsum_all : ∀ z ∈ eball (0 : ℂ) ((1 / 4 : ℝ≥0) : ℝ≥0∞),
      HasSum (fun n => (catalan n : ℂ) * z ^ n)
        (if z = 0 then 1 else (1 - (1 - 4 * z) ^ ((1 / 2 : ℂ))) / (2 * z)) := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      simp only [ite_true]
      convert hasSum_ite_eq (0 : ℕ) (1 : ℂ) using 1
      ext (_ | n) <;> simp
    · simp only [hz0, ite_false]
      have h2 : HasSum (fun n : ℕ => Ring.choose (-(1 / 2 : ℂ) + n - 1) n * (4 : ℂ) ^ n * z ^ n)
          ((1 - 4 * z) ^ (1 / 2 : ℂ)) := by
        convert hbase.hasSum hz using 1
        · ext n
          rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
            show ((1 / 4 : ℂ)⁻¹) = (4 : ℂ) by norm_num]
        · rw [zero_add, neg_neg]
          congr 1
          ring
      have h3 := (hasSum_nat_add_iff' (f := fun n : ℕ =>
          Ring.choose (-(1 / 2 : ℂ) + n - 1) n * (4 : ℂ) ^ n * z ^ n) 1).mpr h2
      simp only [Finset.sum_range_one, Nat.cast_zero, add_zero, Ring.choose_zero_right, pow_zero,
        mul_one] at h3
      convert h3.mul_left (-(1 / 2 : ℂ) * z⁻¹) using 1
      · ext n
        rw [pow_succ, ← catalan_coeff_eq n]
        field_simp [hz0]
        ring
      · field_simp [hz0]
        ring
  have hrad_le : ((1 / 4 : ℝ≥0) : ℝ≥0∞) ≤ pcat.radius := by
    refine pcat.le_radius_of_bound 1 (r := 1 / 4) fun n => ?_
    have hcat_le : (catalan n : ℝ) ≤ (4 : ℝ) ^ n := by
      exact_mod_cast (catalan_eq_centralBinom_div n ▸ Nat.div_le_self _ _).trans
        (Nat.centralBinom_le_four_pow n)
    rw [FormalMultilinearSeries.ofScalars_norm, Complex.norm_natCast]
    calc (catalan n : ℝ) * (((1 / 4 : ℝ≥0) : ℝ)) ^ n ≤ (4 : ℝ) ^ n * (1 / 4 : ℝ) ^ n := by
          push_cast; gcongr
      _ = 1 := by rw [← mul_pow]; norm_num
  refine ⟨hrad_le, by norm_num, fun {z} hz => ?_⟩
  convert hsum_all z hz using 1
  · ext n
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  · rw [zero_add]

/-- Holomorphicity of `catalanGF` on `(1 / 4) * Δ(2, π / 4)`, handling the removable singularity at
`z = 0` via `Complex.differentiableOn_dslope`. -/
private lemma differentiableOn_catalanGF :
    DifferentiableOn ℂ catalanGF (((1 / 4 : ℂ) * ·) '' deltaDomain 2 (Real.pi / 4)) := by
  set D : Set ℂ := ((1 / 4 : ℂ) * ·) '' deltaDomain 2 (Real.pi / 4)
  have hD_open : IsOpen D :=
    (Homeomorph.mulLeft₀ (1 / 4 : ℂ) (by norm_num)).isOpenMap _ (isOpen_deltaDomain 2 (Real.pi / 4))
  have h0D : (0 : ℂ) ∈ D :=
    ⟨0, ball_subset_deltaDomain (by norm_num) (by linarith [Real.pi_pos]) (by simp), mul_zero _⟩
  let g : ℂ → ℂ := fun z => (1 - (1 - 4 * z) ^ ((1 / 2 : ℂ))) / 2
  have hg_diff : DifferentiableOn ℂ g D :=
    ((differentiableOn_const 1).sub (differentiableOn_one_sub_four_mul_cpow _)).div_const 2
  have hdslope_eq : dslope g 0 = catalanGF := by
    ext z
    by_cases hz : z = 0
    · subst hz
      simp only [dslope_same, catalanGF, ↓reduceIte]
      have h1 : HasDerivAt (fun w : ℂ => 1 - 4 * w) (-4) 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (4 : ℂ)).const_sub 1
      have h2 := ((h1.cpow_const (c := (1 / 2 : ℂ)) (by simp [Complex.mem_slitPlane_iff])).const_sub
        1).div_const 2
      exact (h2.congr_deriv (by norm_num)).deriv
    · simp only [dslope_of_ne _ hz, slope_def_field, catalanGF, hz, ↓reduceIte, g, mul_zero,
        sub_zero, Complex.one_cpow, sub_self, zero_div]
      ring
  exact hdslope_eq ▸ (Complex.differentiableOn_dslope (hD_open.mem_nhds h0D)).mpr hg_diff

/-- Singular expansion `catalanGF z - 2 ~ -2 * (1 - 4 * z) ^ (1 / 2)` as `z → 1 / 4` within the
scaled `Δ`-domain `(1 / 4) * Δ(2, π / 4)`. -/
private lemma catalanGF_sub_two_isEquivalent :
    (fun z => catalanGF z - 2) ~[nhdsWithin (1 / 4)
      (((1 / 4 : ℂ) * ·) '' deltaDomain 2 (Real.pi / 4))]
      fun z => (-2 : ℂ) * (1 - z / (1 / 4 : ℂ)) ^ (-(-(1 / 2 : ℂ))) := by
  set D : Set ℂ := ((1 / 4 : ℂ) * ·) '' deltaDomain 2 (Real.pi / 4)
  have hρ : (1 / 4 : ℂ) ≠ 0 := by norm_num
  have hne : ∀ᶠ z in nhdsWithin (1 / 4) D,
      (-2 : ℂ) * (1 - z / (1 / 4 : ℂ)) ^ (-(-(1 / 2 : ℂ))) ≠ 0 :=
    eventually_nhdsWithin_of_forall fun _ ⟨w, hw, hz⟩ => by
      subst hz; rw [mul_div_cancel_left₀ _ hρ, neg_neg]
      exact mul_ne_zero (by norm_num) (cpow_ne_zero_iff.mpr (Or.inl (sub_ne_zero.mpr hw.2.1.symm)))
  rw [Asymptotics.isEquivalent_iff_tendsto_one hne]
  have h4z : Tendsto (fun z : ℂ => 4 * z) (nhdsWithin (1 / 4) D) (𝓝 1) := by
    simpa only [show (4 : ℂ) * (1 / 4) = 1 by norm_num] using
      ((continuous_const_mul (4 : ℂ)).continuousAt (x := (1 / 4 : ℂ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := D))
  have hsqrt : Tendsto (fun z : ℂ => (1 - 4 * z) ^ ((1 / 2 : ℂ))) (nhdsWithin (1 / 4) D) (𝓝 0) := by
    simpa only [Function.comp_def, Complex.zero_cpow (by norm_num : (1 / 2 : ℂ) ≠ 0)] using
      (Complex.continuousAt_cpow_const_of_re_pos (z := (0 : ℂ)) (w := (1 / 2 : ℂ))
        (Or.inl le_rfl) (by norm_num)).tendsto.comp
        (sub_self (1 : ℂ) ▸ (tendsto_const_nhds (x := (1 : ℂ))).sub h4z)
  have hlim : Tendsto (fun z : ℂ => (1 - (1 - 4 * z) ^ ((1 / 2 : ℂ))) / (4 * z))
      (nhdsWithin (1 / 4) D) (𝓝 1) := by
    have ht := (tendsto_const_nhds (x := (1 : ℂ)).sub hsqrt).div h4z one_ne_zero
    rwa [sub_zero, div_one] at ht
  refine hlim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hρ), self_mem_nhdsWithin] with z hz0 hzD
  rcases hzD with ⟨w, hw, rfl⟩
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw.2.1.symm
  have hsq : ((1 - w) ^ ((1 / 2 : ℂ))) ^ 2 = 1 - w := by
    rw [sq, ← Complex.cpow_add _ _ h1w]; norm_num
  have hs_ne : (1 - w) ^ ((1 / 2 : ℂ)) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl h1w)
  dsimp only [Pi.div_apply]
  rw [catalanGF, ite_eq_right_iff.mpr fun h => absurd h hz0, neg_neg, mul_div_cancel_left₀ _ hρ,
    show (4 : ℂ) * ((1 / 4 : ℂ) * w) = w by ring]
  field_simp [hz0, right_ne_zero_of_mul hz0, hs_ne]
  linear_combination -4 * hsq

/-- **Catalan number asymptotic equivalence**
(`[FlajoletSedgewick2009, Section I.5, Example I.13, p. 67]`,
`[FlajoletSedgewick2009, Section VI.2, Figure VI.3, p. 384]` and
`[FlajoletSedgewick2009, Section VI.2, Figure VI.5, p. 388]`):
`(catalan n : ℝ) ~ 4 ^ n / (√π * n ^ (3 / 2))` as `n → ∞`, proved by applying
`singularity_transfer_isEquivalent` to `catalanGF z - 2`. -/
theorem catalan_isEquivalent :
    (fun n : ℕ => (catalan n : ℝ)) ~[atTop]
      fun n : ℕ => (4 : ℝ) ^ n / (Real.sqrt Real.pi * (n : ℝ) ^ (3 / 2 : ℝ)) := by
  have hp_sub : HasFPowerSeriesAt (fun z => catalanGF z - 2)
      (FormalMultilinearSeries.ofScalars ℂ (fun n => (catalan n : ℂ)) -
        constFormalMultilinearSeries ℂ ℂ (2 : ℂ)) 0 :=
    hasFPowerSeriesOnBall_catalan.hasFPowerSeriesAt.sub (hasFPowerSeriesAt_const (c := (2 : ℂ)))
  have htrans := singularity_transfer_isEquivalent (R := 2) (φ := Real.pi / 4)
    (ρ := (1 / 4 : ℂ)) (c := -2) (α := -(1 / 2 : ℂ))
    (by norm_num) (by linarith [Real.pi_pos]) (by norm_num) neg_half_ne_neg_nat
    (differentiableOn_catalanGF.sub (differentiableOn_const 2)) hp_sub
    catalanGF_sub_two_isEquivalent
  have hleft : (fun n : ℕ => ((catalan n : ℝ) : ℂ)) =ᶠ[atTop] fun n =>
      (FormalMultilinearSeries.ofScalars ℂ (fun m => (catalan m : ℂ)) -
        constFormalMultilinearSeries ℂ ℂ (2 : ℂ)).coeff n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    change ((catalan n : ℝ) : ℂ) =
      (FormalMultilinearSeries.ofScalars ℂ (fun m => (catalan m : ℂ))).coeff n -
        (constFormalMultilinearSeries ℂ ℂ (2 : ℂ)).coeff n
    rw [FormalMultilinearSeries.coeff_ofScalars, FormalMultilinearSeries.coeff,
      constFormalMultilinearSeries_apply_of_ne_zero (by omega)]
    simp
  have hright : (fun n : ℕ => (-2 : ℂ) * (1 / 4 : ℂ)⁻¹ ^ n *
        ((n : ℂ) ^ (-(1 / 2 : ℂ) - 1) / Complex.Gamma (-(1 / 2 : ℂ)))) =ᶠ[atTop]
      fun n : ℕ => (((4 : ℝ) ^ n / (Real.sqrt Real.pi * (n : ℝ) ^ (3 / 2 : ℝ)) : ℝ) : ℂ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hpow : (n : ℂ) ^ (-(1 / 2 : ℂ) - 1) = (((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ : ℝ) := by
      rw [show -(1 / 2 : ℂ) - 1 = -((3 / 2 : ℝ) : ℂ) by push_cast; norm_num, Complex.cpow_neg,
        ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hn_pos.le, Complex.ofReal_inv]
    rw [show ((1 / 4 : ℂ)⁻¹) = (4 : ℂ) by norm_num, gamma_neg_one_half_eq, hpow]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne',
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hn_pos _).ne']
  have hC := (hleft.trans_isEquivalent (htrans.trans hright.isEquivalent)).isLittleO
  exact Complex.isLittleO_ofReal_right.mp <| Complex.isLittleO_ofReal_left.mp <|
    hC.congr' (.of_forall fun _ => by simp only [Pi.sub_apply, Complex.ofReal_sub]) .rfl

end Cslib.Combinatorics.Analytic
