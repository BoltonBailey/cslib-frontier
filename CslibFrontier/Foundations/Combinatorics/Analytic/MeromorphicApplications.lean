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
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.Derangements.Finite
public import Mathlib.Combinatorics.Enumerative.Stirling

import CslibFrontier.Foundations.Combinatorics.Analytic.MeromorphicTransfer
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial Applications of Meromorphic Transfer

This leaf module applies the meromorphic dominant-pole and supercritical sequence transfer theorems
from `CslibFrontier.Foundations.Combinatorics.Analytic.MeromorphicTransfer` to two classical
combinatorial exponential generating functions (`[FlajoletSedgewick2009, Section II.3.1 (p. 110),
Section IV.5.2, Examples IV.7 & IV.9 (pp. 259–261), and Section V.2.3, Example V.1 (p. 296)]`):

* **Ordered Bell / surjection numbers** `∑ k ∈ Finset.range (n + 1), k! * Nat.stirlingSecond n k`
  (`[FlajoletSedgewick2009, Section II.3.1, p. 110; Section IV.5.2, Example IV.7 & Eq. (32),
  pp. 259–260; Section V.2.3, Example V.1, p. 296]`): proves the Dobinski-type series identity
  `∑' m, m ^ n / 2 ^ (m + 1) = ∑ k ≤ n, k! * Nat.stirlingSecond n k` (`R_n = (1/2) ∑ l^n / 2^l`,
  Section II.3.1, p. 110), the analytic EGF `(2 - exp z)⁻¹` on `Metric.ball 0 (Real.log 2)`, the
  sharp error bound `O(r⁻¹ ^ n)` for every `0 < r < √((log 2) ^ 2 + (2 * π) ^ 2)` via
  `supercritical_seq_isBigO_of_ne_one`, and the `r`-free asymptotic equivalence
  `~ (2 * log 2)⁻¹ * (log 2)⁻¹ ^ n` via `supercritical_seq_isEquivalent`.
* **Derangements** `numDerangements n` (`[FlajoletSedgewick2009, Section IV.5.2, Example IV.9
  (k = 1 case of Eq. (33)), p. 261]`): proves the analytic EGF identity `exp (-z) / (1 - z)` on
  `Metric.ball 0 1` and super-exponential convergence
  `numDerangements n / n! - exp (-1) = O(r⁻¹ ^ n)` for every `0 < r` via
  `meromorphic_div_simple_pole_isBigO`.

## Main results

* `Cslib.Combinatorics.Analytic.hasSum_pow_div_two_pow_eq_orderedBell`: Dobinski-type identity
  `∑' m, m ^ n / 2 ^ (m + 1) = ∑ k ≤ n, k! * Nat.stirlingSecond n k`.
* `Cslib.Combinatorics.Analytic.hasFPowerSeriesOnBall_orderedBell`: analytic EGF
  `(2 - Complex.exp z)⁻¹ = ∑ (∑ k ≤ n, k! * Nat.stirlingSecond n k) / n! * z ^ n` on
  `Metric.ball 0 (Real.log 2)`.
* `Cslib.Combinatorics.Analytic.orderedBell_div_factorial_isBigO`: for every
  `0 < r < √((Real.log 2) ^ 2 + (2 * Real.pi) ^ 2)`,
  `(∑ k ≤ n, k! * Nat.stirlingSecond n k) / n! - (2 * log 2)⁻¹ * (log 2)⁻¹ ^ n = O(r⁻¹ ^ n)`.
* `Cslib.Combinatorics.Analytic.orderedBell_div_factorial_isEquivalent`: `r`-free asymptotic
  equivalence `(∑ k ≤ n, k! * Nat.stirlingSecond n k) / n! ~ (2 * log 2)⁻¹ * (log 2)⁻¹ ^ n`.
* `Cslib.Combinatorics.Analytic.hasFPowerSeriesOnBall_derangements`: analytic EGF
  `Complex.exp (-z) / (1 - z) = ∑ (numDerangements n / n!) * z ^ n` on `Metric.ball 0 1`.
* `Cslib.Combinatorics.Analytic.derangement_egf_asymptotics`: super-exponential convergence
  `numDerangements n / n! - Real.exp (-1) = O(r⁻¹ ^ n)` for every `0 < r`.

## References

* `[FlajoletSedgewick2009, Section II.3.1 (p. 110); Section IV.5.2, Example IV.7 (pp. 259–260) &
  Example IV.9 (p. 261); Section V.2.3, Example V.1 (p. 296)]`
-/

public section

open Complex Metric Set Filter Asymptotics
open scoped Topology NNReal ENNReal Real Nat

namespace Cslib.Combinatorics.Analytic

section OrderedBell

private lemma hasSum_choose_div_two_pow (k : ℕ) :
    HasSum (fun m : ℕ => (m.choose k : ℂ) / (2 : ℂ) ^ (m + 1)) 1 := by
  have hps := hasFPowerSeriesOnBall_one_div_one_sub_div_pow k (ρ := (1 : ℂ)) one_ne_zero
  have hhalf : (1 / 2 : ℂ) ∈ eball (0 : ℂ) ‖(1 : ℂ)‖ₑ := by
    rw [eNorm_one, ← ENNReal.ofReal_one, Metric.eball_ofReal, mem_ball_zero_iff]
    norm_num
  have hsum := (hps.hasSum hhalf).div_const ((2 : ℂ) ^ (k + 1))
  have hval : (1 / (1 - (0 + 1 / 2 : ℂ) / 1) ^ (k + 1)) / (2 : ℂ) ^ (k + 1) = 1 := by
    rw [zero_add, div_one, show (1 : ℂ) - 1 / 2 = (2 : ℂ)⁻¹ by norm_num, one_div, inv_pow, inv_inv]
    exact div_self (pow_ne_zero _ (by norm_num))
  rw [hval] at hsum
  refine (hasSum_nat_add_iff' k).mp ?_
  have hzero : ∑ i ∈ Finset.range k, (i.choose k : ℂ) / (2 : ℂ) ^ (i + 1) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi), Nat.cast_zero, zero_div]
  rw [hzero, sub_zero]
  refine hsum.congr_fun fun j => ?_
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, inv_one, one_pow, mul_one,
    div_eq_mul_inv, one_mul, pow_add, pow_succ, mul_inv, inv_pow]
  ring

/-- Dobinski-type series identity for the ordered Bell / surjection numbers
(`[FlajoletSedgewick2009, Section II.3.1, p. 110]`, `R_n = (1/2) ∑ l^n / 2^l`):
`∑' m, m ^ n / 2 ^ (m + 1) = ∑ k ∈ Finset.range (n + 1), k! * Nat.stirlingSecond n k`. -/
theorem hasSum_pow_div_two_pow_eq_orderedBell (n : ℕ) :
    HasSum (fun m : ℕ => (m : ℂ) ^ n / (2 : ℂ) ^ (m + 1))
      (∑ k ∈ Finset.range (n + 1), (k.factorial * Nat.stirlingSecond n k : ℂ)) := by
  have hsum : HasSum (fun m : ℕ => ∑ k ∈ Finset.range (n + 1),
      (k.factorial * Nat.stirlingSecond n k : ℂ) * ((m.choose k : ℂ) / (2 : ℂ) ^ (m + 1)))
      (∑ k ∈ Finset.range (n + 1), (k.factorial * Nat.stirlingSecond n k : ℂ)) := by
    simpa only [mul_one] using
      hasSum_sum fun k _ => (hasSum_choose_div_two_pow k).mul_left
        (k.factorial * Nat.stirlingSecond n k : ℂ)
  refine hsum.congr_fun fun m => ?_
  have hpow : (m : ℂ) ^ n = ∑ k ∈ Finset.range (n + 1),
      (k.factorial * Nat.stirlingSecond n k : ℂ) * (m.choose k : ℂ) := by
    have hnat : m ^ n = ∑ k ∈ Finset.range (n + 1),
        k.factorial * Nat.stirlingSecond n k * m.choose k := by
      rw [Nat.pow_eq_sum_stirlingSecond_mul_descFactorial]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      ring
    exact_mod_cast hnat
  rw [hpow, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma hasSum_orderedBell_of_norm_lt_log_two {z : ℂ} (hz : ‖z‖ < Real.log 2) :
    HasSum (fun n : ℕ =>
      ((∑ k ∈ Finset.range (n + 1), (k.factorial * Nat.stirlingSecond n k : ℂ)) /
        (n.factorial : ℂ)) * z ^ n) ((2 - Complex.exp z)⁻¹) := by
  let F : ℕ × ℕ → ℂ := fun p =>
    ((p.1 : ℂ) ^ p.2 / (2 : ℂ) ^ (p.1 + 1)) * (z ^ p.2 / (p.2.factorial : ℂ))
  have hratio : Real.exp ‖z‖ / 2 < 1 :=
    (div_lt_one two_pos).mpr (Real.exp_log two_pos ▸ Real.exp_lt_exp.mpr hz)
  have hrow_norm : ∀ m : ℕ, HasSum (fun n : ℕ => ‖F (m, n)‖)
      (Real.exp ((m : ℝ) * ‖z‖) / 2 ^ (m + 1)) := fun m =>
    ((Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp ((m : ℝ) * ‖z‖)).div_const
      ((2 : ℝ) ^ (m + 1))).congr_fun fun n => by
      simp only [F, norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_ofNat, mul_pow]
      ring
  have houter_norm : Summable fun m : ℕ => Real.exp ((m : ℝ) * ‖z‖) / 2 ^ (m + 1) :=
    ((summable_geometric_of_lt_one (by positivity) hratio).mul_left (1 / 2 : ℝ)).congr fun m => by
      rw [Real.exp_natCast_mul, div_pow, pow_succ', one_div]
      ring
  have hF : Summable F :=
    ((summable_prod_of_nonneg fun _ => norm_nonneg _).mpr ⟨fun m => (hrow_norm m).summable,
      by simpa only [fun m => (hrow_norm m).tsum_eq] using houter_norm⟩).of_norm
  have hrow : ∀ m : ℕ, HasSum (fun n : ℕ => F (m, n))
      (Complex.exp ((m : ℂ) * z) / (2 : ℂ) ^ (m + 1)) := fun m =>
    ((Complex.exp_eq_exp_ℂ ▸ NormedSpace.expSeries_div_hasSum_exp ((m : ℂ) * z)).div_const
      ((2 : ℂ) ^ (m + 1))).congr_fun fun n => by
      simp only [F, mul_pow]
      ring
  have hcol : ∀ n : ℕ, HasSum (fun m : ℕ => F (m, n))
      (((∑ k ∈ Finset.range (n + 1), (k.factorial * Nat.stirlingSecond n k : ℂ)) /
        (n.factorial : ℂ)) * z ^ n) := fun n => by
    simpa only [F, div_mul_eq_mul_div, mul_div_assoc] using
      (hasSum_pow_div_two_pow_eq_orderedBell n).mul_right (z ^ n / (n.factorial : ℂ))
  have hsum_rows : HasSum (fun m : ℕ => ∑' n : ℕ, F (m, n)) ((2 - Complex.exp z)⁻¹) := by
    have hnorm_ez : ‖Complex.exp z / 2‖ < 1 := by
      rw [norm_div, Complex.norm_exp, Complex.norm_ofNat]
      exact (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (Complex.re_le_norm z))
        two_pos.le).trans_lt hratio
    have hgeom := (hasSum_geometric_of_norm_lt_one hnorm_ez).mul_left ((2 : ℂ)⁻¹)
    rw [← mul_inv, show (2 : ℂ) * (1 - Complex.exp z / 2) = 2 - Complex.exp z by ring] at hgeom
    refine hgeom.congr_fun fun m => ?_
    rw [(hrow m).tsum_eq, Complex.exp_natCast_mul, div_pow, pow_succ']
    ring
  rw [← hsum_rows.tsum_eq,
    ← hF.tsum_comm' (fun m => (hrow m).summable) (fun n => (hcol n).summable)]
  exact hF.prod_symm.prod.hasSum.congr_fun fun n => (hcol n).tsum_eq.symm

/-- Analytic exponential generating function of the ordered Bell / surjection numbers
`a n = ∑ k ≤ n, k! * Nat.stirlingSecond n k`: `(2 - exp z)⁻¹ = ∑ (a n / n!) * z ^ n` on
`Metric.ball 0 (Real.log 2)`. -/
theorem hasFPowerSeriesOnBall_orderedBell :
    HasFPowerSeriesOnBall (fun z : ℂ => (2 - Complex.exp z)⁻¹)
      (FormalMultilinearSeries.ofScalars ℂ fun n =>
        (∑ k ∈ Finset.range (n + 1), (k.factorial * Nat.stirlingSecond n k : ℂ)) / n.factorial)
      0 (ENNReal.ofReal (Real.log 2)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨?_, ENNReal.ofReal_pos.mpr hlog2, fun {z} hz => ?_⟩
  · refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
    have hsum := (hasSum_orderedBell_of_norm_lt_log_two (z := (r : ℂ)) <| by
      rw [ENNReal.ofReal_eq_coe_nnreal hlog2.le, ENNReal.coe_lt_coe] at hr
      simpa [Real.norm_eq_abs, abs_of_nonneg r.coe_nonneg] using NNReal.coe_lt_coe.mpr hr).summable
    refine FormalMultilinearSeries.le_radius_of_summable_norm _ <|
      (Complex.reCLM.summable hsum).congr fun n => ?_
    have hre : ∀ a : ℝ, 0 ≤ a → ((a : ℂ) * (r : ℂ) ^ n).re = ‖(a : ℂ)‖ * (r : ℝ) ^ n := fun a ha =>
      by rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg ha]
    simpa only [FormalMultilinearSeries.norm_apply_eq_norm_coef,
      FormalMultilinearSeries.coeff_ofScalars, Complex.reCLM_apply, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul, ← Complex.ofReal_sum, ← Complex.ofReal_div] using hre _ (by positivity)
  · simpa only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using
      hasSum_orderedBell_of_norm_lt_log_two
        (mem_ball_zero_iff.mp (Metric.eball_ofReal (x := (0 : ℂ)) ▸ hz))

private lemma hasFPowerSeriesOnBall_exp_sub_one {R' : ℝ} (hR' : 0 < R') :
    HasFPowerSeriesOnBall (fun z : ℂ => Complex.exp z - 1)
      (FormalMultilinearSeries.ofScalars ℂ fun n =>
        ((if n = 0 then (0 : ℝ) else (n.factorial : ℝ)⁻¹ : ℝ) : ℂ)) 0 (ENNReal.ofReal R') := by
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal R' := ENNReal.ofReal_pos.mpr hR'
  have hsub := ((NormedSpace.exp_hasFPowerSeriesOnBall (𝕂 := ℂ) (𝔸 := ℂ)).mono hpos le_top).sub
    ((hasFPowerSeriesOnBall_const (e := (0 : ℂ)) (c := (1 : ℂ))).mono hpos le_top)
  convert hsub using 1
  · ext z
    exact congrArg (· - 1) (congrFun Complex.exp_eq_exp_ℂ z)
  · ext n
    rcases n with _ | m <;>
      simp [NormedSpace.expSeries, FormalMultilinearSeries.ofScalars,
        constFormalMultilinearSeries, smul_eq_mul]

private lemma exp_log_two : Complex.exp (Real.log 2 : ℂ) = 2 := by
  rw [← Complex.ofReal_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

private lemma exp_sub_one_log_two : Complex.exp (Real.log 2 : ℂ) - 1 = 1 := by
  rw [exp_log_two]
  norm_num

private lemma orderedBell_base_nonneg (n : ℕ) :
    0 ≤ (if n = 0 then (0 : ℝ) else (n.factorial : ℝ)⁻¹) :=
  Nat.rec le_rfl (fun _ _ => by positivity) n

private lemma hasFPowerSeriesAt_orderedBell_seq :
    HasFPowerSeriesAt (fun z : ℂ => (1 - (Complex.exp z - 1))⁻¹)
      (FormalMultilinearSeries.ofScalars ℂ fun n =>
        (∑ k ∈ Finset.range (n + 1), (k.factorial * Nat.stirlingSecond n k : ℂ)) / n.factorial)
      0 :=
  hasFPowerSeriesOnBall_orderedBell.hasFPowerSeriesAt.congr (.of_forall fun z =>
    congrArg Inv.inv (by ring : 2 - Complex.exp z = 1 - (Complex.exp z - 1)))

private lemma deriv_exp_sub_one_log_two :
    deriv (fun z : ℂ => Complex.exp z - 1) (Real.log 2 : ℂ) = 2 := by
  have hd : HasDerivAt (fun z : ℂ => Complex.exp z - 1) (Complex.exp (Real.log 2 : ℂ))
      (Real.log 2 : ℂ) := by
    simpa only [sub_zero] using
      (Complex.hasDerivAt_exp (Real.log 2 : ℂ)).fun_sub (hasDerivAt_const _ (1 : ℂ))
  rw [hd.deriv, exp_log_two]

/-- **Ordered Bell / surjection EGF asymptotics (`IsBigO` form)**: for every
`0 < r < √((Real.log 2) ^ 2 + (2 * Real.pi) ^ 2)`, the ordered Bell / surjection numbers
`a n = ∑ k ≤ n, k! * Nat.stirlingSecond n k` satisfy
`a n / n! - (2 * Real.log 2)⁻¹ * (Real.log 2)⁻¹ ^ n = O(r⁻¹ ^ n)`. -/
theorem orderedBell_div_factorial_isBigO {r : ℝ} (hr : 0 < r)
    (hhi : r < Real.sqrt ((Real.log 2) ^ 2 + (2 * Real.pi) ^ 2)) :
    (fun n : ℕ =>
      (∑ k ∈ Finset.range (n + 1), (k.factorial * Nat.stirlingSecond n k : ℝ)) / (n.factorial : ℝ) -
        (2 * Real.log 2)⁻¹ * (Real.log 2)⁻¹ ^ n) =O[atTop] fun n : ℕ => (r⁻¹ : ℝ) ^ n := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set R' : ℝ := max r (Real.log 2) + 1
  have hG := hasFPowerSeriesOnBall_exp_sub_one (R' := R') (by positivity)
  have hne : ∀ z ∈ closedBall (0 : ℂ) r, z ≠ (Real.log 2 : ℂ) → Complex.exp z - 1 ≠ 1 :=
      fun z hz hzρ hGz => by
    have hexp_eq : Complex.exp z = Complex.exp (Real.log 2 : ℂ) :=
      (sub_eq_zero.mp (by linear_combination hGz)).trans exp_log_two.symm
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
    have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
      exact_mod_cast
        (sq_abs k ▸ one_le_pow₀ (n := 2) (Int.one_le_abs fun h0 => hzρ (by simp [hk, h0])))
    have hnorm_sq : (Real.log 2) ^ 2 + (2 * Real.pi) ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, hk, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.intCast_re,
        Complex.intCast_im, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.add_im, Complex.mul_im, mul_zero, zero_mul, sub_zero, add_zero, zero_add,
        mul_one, Complex.re_ofNat, Complex.im_ofNat]
      nlinarith [mul_pow (k : ℝ) (2 * Real.pi) 2, sq_nonneg (2 * Real.pi)]
    have hlt : r ^ 2 < (Real.log 2) ^ 2 + (2 * Real.pi) ^ 2 :=
      (pow_lt_pow_left₀ hhi hr.le (by norm_num)).trans_eq (Real.sq_sqrt (by positivity))
    nlinarith [mem_closedBall_zero_iff.mp hz, norm_nonneg z]
  have hbig := supercritical_seq_isBigO_of_ne_one orderedBell_base_nonneg hlog2 hr
    ((le_max_right r _).trans_lt (lt_add_one _)) ((le_max_left r _).trans_lt (lt_add_one _))
    hG exp_sub_one_log_two hne hasFPowerSeriesAt_orderedBell_seq
  simp only [FormalMultilinearSeries.coeff_ofScalars, deriv_exp_sub_one_log_two,
    mul_comm (Real.log 2 : ℂ) (2 : ℂ)] at hbig
  have hbig_re : (fun n : ℕ =>
      (((∑ k ∈ Finset.range (n + 1), (k.factorial * Nat.stirlingSecond n k : ℝ)) /
          (n.factorial : ℝ) - (2 * Real.log 2)⁻¹ * (Real.log 2)⁻¹ ^ n : ℝ) : ℂ)) =O[atTop]
      fun n : ℕ => (r⁻¹ : ℝ) ^ n := by
    simpa only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_natCast, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat] using
      hbig
  simpa only [isBigO_norm_left, Complex.norm_real] using hbig_re.norm_left

/-- **Ordered Bell / surjection EGF asymptotic equivalence** (`r`-free, via the aperiodic
supercritical sequence schema):
`(∑ k ≤ n, k! * Nat.stirlingSecond n k) / n! ~ (2 * Real.log 2)⁻¹ * (Real.log 2)⁻¹ ^ n`. -/
theorem orderedBell_div_factorial_isEquivalent :
    (fun n : ℕ =>
      (∑ k ∈ Finset.range (n + 1), (k.factorial * Nat.stirlingSecond n k : ℝ)) / (n.factorial : ℝ))
      ~[atTop] fun n : ℕ => (2 * Real.log 2)⁻¹ * (Real.log 2)⁻¹ ^ n := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hG := hasFPowerSeriesOnBall_exp_sub_one (R' := Real.log 2 + 1) (by positivity)
  have haper : ∀ ζ : ℂ, ‖ζ‖ = 1 →
      (∀ n, (if n = 0 then (0 : ℝ) else (n.factorial : ℝ)⁻¹) ≠ 0 → ζ ^ n = 1) → ζ = 1 :=
    fun ζ _ h => by simpa only [pow_one] using h 1 (by simp)
  have hequiv := supercritical_seq_isEquivalent orderedBell_base_nonneg hlog2 (lt_add_one _) hG
    exp_sub_one_log_two haper hasFPowerSeriesAt_orderedBell_seq
  simp only [FormalMultilinearSeries.coeff_ofScalars, deriv_exp_sub_one_log_two,
    mul_comm (Real.log 2 : ℂ) (2 : ℂ)] at hequiv
  have hlo := hequiv.isLittleO.norm_left.norm_right
  have hcast : ∀ n : ℕ,
      (∑ k ∈ Finset.range (n + 1), (k.factorial * Nat.stirlingSecond n k : ℂ)) / (n.factorial : ℂ) -
        (2 * (Real.log 2 : ℂ))⁻¹ * (Real.log 2 : ℂ)⁻¹ ^ n =
      (((∑ k ∈ Finset.range (n + 1), (k.factorial * Nat.stirlingSecond n k : ℝ)) /
        (n.factorial : ℝ) - (2 * Real.log 2)⁻¹ * (Real.log 2)⁻¹ ^ n : ℝ) : ℂ) := by
    intro n
    push_cast
    rfl
  have hcast2 : ∀ n : ℕ,
      (2 * (Real.log 2 : ℂ))⁻¹ * (Real.log 2 : ℂ)⁻¹ ^ n =
      (((2 * Real.log 2)⁻¹ * (Real.log 2)⁻¹ ^ n : ℝ) : ℂ) := fun n => by
    push_cast
    rfl
  simp only [Pi.sub_def, hcast] at hlo
  simpa only [Asymptotics.IsEquivalent, Pi.sub_def, hcast2, Complex.norm_real,
    isLittleO_norm_left, isLittleO_norm_right] using hlo

end OrderedBell

section Derangements

/-- Analytic exponential generating function of the derangement numbers:
`exp (-z) / (1 - z) = ∑ (numDerangements n / n!) * z ^ n` on `Metric.ball 0 1`. -/
theorem hasFPowerSeriesOnBall_derangements :
    HasFPowerSeriesOnBall (fun z : ℂ => Complex.exp (-z) / (1 - z))
      (FormalMultilinearSeries.ofScalars ℂ fun n => (numDerangements n : ℂ) / n.factorial) 0 1 := by
  refine ⟨?_, zero_lt_one, fun {z} hz => ?_⟩
  · refine (FormalMultilinearSeries.ofScalars ℂ
      fun n => (numDerangements n : ℂ) / (n.factorial : ℂ)).le_radius_of_bound 1 (r := 1)
      fun n => ?_
    rw [FormalMultilinearSeries.norm_apply_eq_norm_coef, FormalMultilinearSeries.coeff_ofScalars,
      NNReal.coe_one, one_pow, mul_one, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    have hle : numDerangements n ≤ n.factorial := by
      calc numDerangements n = Fintype.card (derangements (Fin n)) :=
            card_derangements_fin_eq_numDerangements.symm
        _ ≤ Fintype.card (Equiv.Perm (Fin n)) := Fintype.card_subtype_le _
        _ = n.factorial := by rw [Fintype.card_perm, Fintype.card_fin]
    exact (div_le_one (Nat.cast_pos.mpr (Nat.factorial_pos n))).mpr (Nat.cast_le.mpr hle)
  · rw [zero_add]
    have hz_lt : ‖z‖ < 1 := by
      rw [← ENNReal.ofReal_one, Metric.eball_ofReal, mem_ball_zero_iff] at hz
      exact hz
    have hexp_sum : HasSum (fun k : ℕ => (-z) ^ k / (k.factorial : ℂ)) (Complex.exp (-z)) :=
      Complex.exp_eq_exp_ℂ ▸ NormedSpace.expSeries_div_hasSum_exp (-z)
    have hexp_norm : Summable fun k : ℕ => ‖(-z) ^ k / (k.factorial : ℂ)‖ := by
      simpa [norm_div, norm_pow, norm_neg, Complex.norm_natCast] using
        Real.summable_pow_div_factorial ‖z‖
    have hgeom_sum := hasSum_geometric_of_norm_lt_one hz_lt
    have hgeom_norm : Summable fun k : ℕ => ‖z ^ k‖ := by
      simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg z) hz_lt
    have hprod := hasSum_sum_range_mul_of_summable_norm hexp_norm hgeom_norm
    rw [hexp_sum.tsum_eq, hgeom_sum.tsum_eq, ← div_eq_mul_inv] at hprod
    refine hprod.congr_fun fun n => ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    have hder_sum : (numDerangements n : ℂ) / (n.factorial : ℂ) =
        ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k / (k.factorial : ℂ) := by
      rw [← Int.cast_natCast, numDerangements_sum]
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := Finset.mem_range_succ_iff.mp hk
      rw [Nat.ascFactorial_eq_div, add_tsub_cancel_of_le hkn]
      push_cast [Nat.factorial_dvd_factorial hkn]
      field_simp
    rw [hder_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    symm
    rw [neg_eq_neg_one_mul, mul_pow, div_mul_eq_mul_div, mul_assoc, ← pow_add,
      Nat.add_sub_of_le (Finset.mem_range_succ_iff.mp hk), div_mul_eq_mul_div]

/-- **Derangement asymptotics via meromorphic transfer**: for every `0 < r`, the derangement
probability `numDerangements n / n!` converges super-exponentially to `Real.exp (-1)` with error
`O(r⁻¹ ^ n)`. -/
theorem derangement_egf_asymptotics {r : ℝ} (hr : 0 < r) :
    (fun n : ℕ => (numDerangements n : ℝ) / (n.factorial : ℝ) - Real.exp (-1)) =O[atTop]
      fun n : ℕ => (r⁻¹ : ℝ) ^ n := by
  set R' : ℝ := max r 1 + 1
  have hA : DifferentiableOn ℂ (fun z : ℂ => Complex.exp (-z)) (ball 0 R') :=
    (Complex.differentiable_exp.comp differentiable_neg).differentiableOn
  have hB : DifferentiableOn ℂ (fun z : ℂ => 1 - z) (ball 0 R') :=
    (differentiableOn_const 1).sub differentiableOn_id
  have hB' : deriv (fun z : ℂ => 1 - z) (1 : ℂ) = -1 := by simp
  have hbig := meromorphic_div_simple_pole_isBigO (ρ := (1 : ℂ)) one_ne_zero hr
    (by simp) ((le_max_left r 1).trans_lt (lt_add_one _)) hA hB (sub_self 1)
    (hB' ▸ by norm_num) (fun z _ hne => sub_ne_zero.mpr hne.symm)
    hasFPowerSeriesOnBall_derangements.hasFPowerSeriesAt
  have hsimp : (-Complex.exp (-1) / ((1 : ℂ) * deriv (fun z : ℂ => 1 - z) (1 : ℂ))) =
      ((Real.exp (-1) : ℝ) : ℂ) := by
    rw [hB', show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_exp]
    simp
  simp only [FormalMultilinearSeries.coeff_ofScalars, hsimp, inv_one, one_pow, mul_one,
    ← Complex.ofReal_natCast, ← Complex.ofReal_div, ← Complex.ofReal_sub] at hbig
  simpa only [isBigO_norm_left, Complex.norm_real] using hbig.norm_left

end Derangements

end Cslib.Combinatorics.Analytic
