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
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.RingTheory.Binomial

import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpOneSubInvPow
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Singularity Analysis and Flajolet–Odlyzko Transfer Theorems

This module formalizes `Δ`-domains, the standard algebraic singularity scale `(1 - z) ^ (-α)`,
and the Flajolet–Odlyzko `O`, `o`, and dominant-singularity transfer theorems via indented Hankel
contour integration (`[FlajoletSedgewick2009, Chapter VI]`):

* **`Δ`-domains** (`Cslib.Combinatorics.Analytic.deltaDomain`, Section VI.3, Definition VI.1,
  p. 389): open indented disks `Δ(R, φ) = {z ∈ ℂ | ‖z‖ < R ∧ z ≠ 1 ∧ φ < |Complex.arg (z - 1)|}`,
  together with openness (`isOpen_deltaDomain`), inclusion of the open unit disk
  (`ball_subset_deltaDomain`), slit-plane membership of `1 - z`
  (`one_sub_mem_slitPlane_of_mem_deltaDomain`), and holomorphicity of `(1 - z) ^ s` on `Δ(R, φ)`
  (`differentiableOn_one_sub_cpow_deltaDomain`).
* **Standard algebraic scale** (Section VI.2, Theorem VI.1, p. 381): exact Taylor expansion of
  `(1 - z / ρ) ^ (-α)` on `eball 0 ‖ρ‖ₑ` (`hasFPowerSeriesOnBall_one_sub_div_neg_cpow`), exact
  Gamma-ratio formula for the generalized binomial coefficients
  (`choose_add_sub_one_eq_gamma_div`), and the leading-term asymptotic equivalence
  `Ring.choose (α + n - 1) n ~ (n : ℂ) ^ (α - 1) / Complex.Gamma α` for `α ∉ {0, -1, -2, …}`
  (`standardScale_isEquivalent`).
* **Flajolet–Odlyzko transfer theorems** (Section VI.3, Theorem VI.3, p. 390; Corollary VI.1,
  p. 392; Section VI.4, Theorem VI.4, p. 393): Big-`O` (`singularity_transfer_isBigO`) and
  little-`o` (`singularity_transfer_isLittleO`) transfer on the algebraic scale (`β = 0`), and
  scaled dominant-singularity asymptotic transfer (`singularity_transfer_isEquivalent`), proved by
  deforming the Cauchy circle integral onto an indented Hankel contour inside `Δ(R, φ)`.

Concrete combinatorial applications (central binomial coefficients and Catalan numbers) live in
the leaf module `CslibFrontier.Foundations.Combinatorics.Analytic.SingularityApplications`.

## Main definitions

* `Cslib.Combinatorics.Analytic.deltaDomain`: the open indented `Δ`-domain `Δ(R, φ)`.

## Main results

* `Cslib.Combinatorics.Analytic.isOpen_deltaDomain`: `deltaDomain R φ` is open for all `R, φ`.
* `Cslib.Combinatorics.Analytic.ball_subset_deltaDomain`: `Metric.ball 0 1 ⊆ deltaDomain R φ` for
  `1 ≤ R` and `φ ≤ π / 2`.
* `Cslib.Combinatorics.Analytic.one_sub_mem_slitPlane_of_mem_deltaDomain`: `1 - z ∈ slitPlane` on
  `deltaDomain R φ` for `0 ≤ φ`.
* `Cslib.Combinatorics.Analytic.differentiableOn_one_sub_cpow_deltaDomain`: `z ↦ (1 - z) ^ s` is
  holomorphic on `deltaDomain R φ` for `0 ≤ φ`.
* `Cslib.Combinatorics.Analytic.hasFPowerSeriesOnBall_one_sub_div_neg_cpow`: Taylor series of
  `(1 - z / ρ) ^ (-α)` centered at `0`.
* `Cslib.Combinatorics.Analytic.choose_add_sub_one_eq_gamma_div`:
  `Ring.choose (α + n - 1) n = Complex.Gamma (α + n) / (Complex.Gamma α * n!)`.
* `Cslib.Combinatorics.Analytic.standardScale_isEquivalent`: leading-term standard algebraic scale
  asymptotic `Ring.choose (α + n - 1) n ~ (n : ℂ) ^ (α - 1) / Complex.Gamma α`.
* `Cslib.Combinatorics.Analytic.singularity_transfer_isBigO`: `O(‖1 - z‖ ^ (-α))` transfer on
  `Δ(R, φ)` to `O(n ^ (α - 1))`.
* `Cslib.Combinatorics.Analytic.singularity_transfer_isLittleO`: `o(‖1 - z‖ ^ (-α))` transfer on
  `Δ(R, φ)` to `o(n ^ (α - 1))`.
* `Cslib.Combinatorics.Analytic.singularity_transfer_isEquivalent`: scaled dominant-singularity
  transfer `f z ~ c * (1 - z / ρ) ^ (-α)` on `ρ • Δ(R, φ)` to
  `p.coeff n ~ c * ρ⁻¹ ^ n * (n : ℂ) ^ (α - 1) / Complex.Gamma α`.

## References

* `[FlajoletSedgewick2009]`, Chapter VI: Section VI.2, Theorem VI.1 (p. 381); Section VI.3,
  Definition VI.1 (p. 389), Theorem VI.3 (p. 390), Corollary VI.1 (p. 392); Section VI.4,
  Theorem VI.4 (p. 393).
-/

public section

open Complex Metric Set Filter Asymptotics MeasureTheory
open scoped Topology NNReal ENNReal Interval

namespace Cslib.Combinatorics.Analytic

section DeltaDomain

/-- The open indented `Δ`-domain
`Δ(R, φ) = {z ∈ ℂ | ‖z‖ < R ∧ z ≠ 1 ∧ φ < |Complex.arg (z - 1)|}`
(`[FlajoletSedgewick2009, Section VI.3, Definition VI.1, p. 389]`; note that the parameters are
ordered `(R, φ)` rather than the book's `Δ(φ, R)`). -/
@[expose] def deltaDomain (R φ : ℝ) : Set ℂ :=
  {z : ℂ | ‖z‖ < R ∧ z ≠ 1 ∧ φ < |Complex.arg (z - 1)|}

/-- Membership characterization for `deltaDomain R φ`. -/
@[simp, scoped grind =]
theorem mem_deltaDomain {R φ : ℝ} {z : ℂ} :
    z ∈ deltaDomain R φ ↔ ‖z‖ < R ∧ z ≠ 1 ∧ φ < |Complex.arg (z - 1)| :=
  Iff.rfl

/-- `deltaDomain R φ` is monotone in the outer radius `R` and antitone in the wedge half-angle
`φ`. -/
theorem deltaDomain_mono {R₁ R₂ φ₁ φ₂ : ℝ} (hR : R₁ ≤ R₂) (hφ : φ₂ ≤ φ₁) :
    deltaDomain R₁ φ₁ ⊆ deltaDomain R₂ φ₂ := fun _ ⟨h1, h2, h3⟩ =>
  ⟨h1.trans_le hR, h2, hφ.trans_lt h3⟩

/-- Characterization of `z ≠ 1 ∧ φ < |arg (z - 1)|` via a continuous real-part inequality for
`φ ∈ [0, π]`. -/
private lemma ne_one_and_lt_abs_arg_iff {φ : ℝ} (hφ₀ : 0 ≤ φ) (hφpi : φ ≤ Real.pi) {z : ℂ} :
    (z ≠ 1 ∧ φ < |Complex.arg (z - 1)|) ↔ (z - 1).re < ‖z - 1‖ * Real.cos φ := by
  constructor
  · rintro ⟨hne, harg⟩
    have hw : z - 1 ≠ 0 := sub_ne_zero.mpr hne
    have hcos : Real.cos (Complex.arg (z - 1)) < Real.cos φ := by
      rw [← Real.cos_abs]
      exact Real.strictAntiOn_cos ⟨hφ₀, hφpi⟩ ⟨abs_nonneg _, abs_arg_le_pi _⟩ harg
    have hpos : 0 < ‖z - 1‖ := norm_pos_iff.mpr hw
    calc (z - 1).re = ‖z - 1‖ * Real.cos (Complex.arg (z - 1)) := (norm_mul_cos_arg _).symm
      _ < ‖z - 1‖ * Real.cos φ := mul_lt_mul_of_pos_left hcos hpos
  · intro hlt
    have hw : z - 1 ≠ 0 := by
      intro h0
      simp only [h0, zero_re, norm_zero, zero_mul, lt_self_iff_false] at hlt
    refine ⟨sub_ne_zero.mp hw, ?_⟩
    have hpos : 0 < ‖z - 1‖ := norm_pos_iff.mpr hw
    have hcos : Real.cos |Complex.arg (z - 1)| < Real.cos φ := by
      rw [Real.cos_abs, cos_arg hw, div_lt_iff₀ hpos]
      simpa only [mul_comm] using hlt
    by_contra hle
    exact (Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, abs_arg_le_pi _⟩
      ⟨hφ₀, hφpi⟩ (not_lt.mp hle)).not_gt hcos

/-- Every `Δ`-domain `deltaDomain R φ` is open in `ℂ`. -/
theorem isOpen_deltaDomain (R φ : ℝ) : IsOpen (deltaDomain R φ) := by
  by_cases hneg : φ < 0
  · have heq : deltaDomain R φ = ball (0 : ℂ) R ∩ ({(1 : ℂ)}ᶜ) := by
      ext z
      simp only [mem_deltaDomain, mem_inter_iff, mem_ball_zero_iff, mem_compl_iff,
        mem_singleton_iff]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩,
        fun ⟨h1, h2⟩ => ⟨h1, h2, hneg.trans_le (abs_nonneg _)⟩⟩
    rw [heq]
    exact isOpen_ball.inter isClosed_singleton.isOpen_compl
  · by_cases hpi : φ ≤ Real.pi
    · have heq : deltaDomain R φ =
          {z : ℂ | ‖z‖ < R} ∩ {z : ℂ | (z - 1).re < ‖z - 1‖ * Real.cos φ} := by
        ext z
        simp only [mem_deltaDomain, mem_inter_iff, mem_ofPred_eq,
          ne_one_and_lt_abs_arg_iff (not_lt.mp hneg) hpi]
      rw [heq]
      refine (isOpen_lt continuous_norm continuous_const).inter ?_
      exact isOpen_lt (by fun_prop) (by fun_prop)
    · have hemp : deltaDomain R φ = ∅ := by
        ext z
        simp only [mem_deltaDomain, mem_empty_iff_false, iff_false, not_and, not_lt]
        exact fun _ _ => (abs_arg_le_pi _).trans (not_le.mp hpi).le
      rw [hemp]
      exact isOpen_empty

/-- For `1 ≤ R` and `φ ≤ π / 2`, the open unit disk `Metric.ball 0 1` is contained in
`deltaDomain R φ`. -/
theorem ball_subset_deltaDomain {R φ : ℝ} (hR : 1 ≤ R) (hφ : φ ≤ Real.pi / 2) :
    ball (0 : ℂ) 1 ⊆ deltaDomain R φ := by
  intro z hz
  rw [mem_ball_zero_iff] at hz
  have hre : (z - 1).re < 0 := by
    have : z.re ≤ ‖z‖ := re_le_norm z
    simp only [sub_re, one_re]
    linarith
  have hne : z ≠ 1 := by
    intro h
    rw [h, norm_one] at hz
    exact lt_irrefl 1 hz
  refine ⟨hz.trans_le hR, hne, ?_⟩
  have hhalf : Real.pi / 2 < |Complex.arg (z - 1)| :=
    ((ne_one_and_lt_abs_arg_iff (by positivity) (by linarith [Real.pi_pos])).mpr
      (by simpa only [Real.cos_pi_div_two, mul_zero] using hre)).2
  exact hφ.trans_lt hhalf

/-- For `0 ≤ φ` and `z ∈ deltaDomain R φ`, the shifted point `1 - z` lies in `Complex.slitPlane`,
so principal complex powers `(1 - z) ^ s` are analytic on `deltaDomain R φ`. -/
theorem one_sub_mem_slitPlane_of_mem_deltaDomain {R φ : ℝ} (hφ : 0 ≤ φ) {z : ℂ}
    (hz : z ∈ deltaDomain R φ) : 1 - z ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_contra h
  push Not at h
  have hre : 0 ≤ (z - 1).re := by
    simp only [sub_re, one_re] at h ⊢
    linarith
  have him : (z - 1).im = 0 := by
    simp only [sub_im, one_im, zero_sub, neg_eq_zero] at h
    simp only [sub_im, one_im, sub_zero, h]
  have harg : Complex.arg (z - 1) = 0 := arg_eq_zero_iff.mpr ⟨hre, him⟩
  have := hz.2.2
  rw [harg, abs_zero] at this
  linarith

/-- For `0 ≤ φ` and any complex exponent `s`, `z ↦ (1 - z) ^ s` is holomorphic on
`deltaDomain R φ`. -/
theorem differentiableOn_one_sub_cpow_deltaDomain {R φ : ℝ} (hφ : 0 ≤ φ) (s : ℂ) :
    DifferentiableOn ℂ (fun z : ℂ => (1 - z) ^ s) (deltaDomain R φ) := fun _ hz =>
  ((differentiableAt_id.const_sub 1).cpow_const
    (one_sub_mem_slitPlane_of_mem_deltaDomain hφ hz)).differentiableWithinAt

/-! Non-vacuity and boundary witnesses for `deltaDomain`. -/

private example : (0 : ℂ) ∈ deltaDomain 2 (Real.pi / 4) :=
  ball_subset_deltaDomain (by norm_num) (by linarith [Real.pi_pos]) (by simp)

private example : ((3 / 2 : ℝ) : ℂ) * I ∈ deltaDomain 2 (Real.pi / 4) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro h
    have := congrArg Complex.re h
    norm_num at this
  · refine ((ne_one_and_lt_abs_arg_iff (by positivity) (by linarith [Real.pi_pos])).mpr ?_).2
    have hre : ((((3 / 2 : ℝ) : ℂ) * I - 1).re) = -1 := by norm_num
    have hcos : 0 < Real.cos (Real.pi / 4) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rw [hre]
    have : 0 ≤ ‖((3 / 2 : ℝ) : ℂ) * I - 1‖ * Real.cos (Real.pi / 4) := by positivity
    linarith

private example : ((3 / 2 : ℝ) : ℂ) ∉ deltaDomain 2 (Real.pi / 4) := by
  intro ⟨_, _, harg⟩
  have hval : Complex.arg (((3 / 2 : ℝ) : ℂ) - 1) = 0 :=
    arg_eq_zero_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [hval, abs_zero] at harg
  linarith [Real.pi_pos]

private example : (1 : ℂ) + (1 / 4 : ℂ) + (1 / 2 : ℂ) * I ∈ deltaDomain 2 (Real.pi / 4) := by
  set z : ℂ := 1 + (1 / 4 : ℂ) + (1 / 2 : ℂ) * I
  have hz_norm : ‖z‖ < 2 := by
    have hsq : ‖z‖ ^ 2 < 2 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      norm_num [z]
    nlinarith [norm_nonneg z]
  have hne : z ≠ 1 := by
    intro h; have := congrArg Complex.re h; norm_num [z] at this
  refine ⟨hz_norm, hne,
    ((ne_one_and_lt_abs_arg_iff (by positivity) (by linarith [Real.pi_pos])).mpr ?_).2⟩
  have hre : (z - 1).re = 1 / 4 := by norm_num [z]
  have hz1_sq : ‖z - 1‖ ^ 2 = 5 / 16 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num [z]
  have hcos : 0 < Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; positivity
  have hsq : ((z - 1).re) ^ 2 < (‖z - 1‖ * Real.cos (Real.pi / 4)) ^ 2 := by
    rw [hre, mul_pow, hz1_sq, Real.cos_pi_div_four, div_pow, div_pow,
      Real.sq_sqrt (by norm_num)]; norm_num
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq

private example : (1 : ℂ) ∉ deltaDomain 2 (Real.pi / 4) := fun h => h.2.1 rfl

end DeltaDomain

section StandardScale

/-- Exact power-series expansion of the scaled algebraic singularity `(1 - z / ρ) ^ (-α)` centered
at `0` on the open disk `Metric.eball 0 ‖ρ‖ₑ` for `ρ ≠ 0`. -/
theorem hasFPowerSeriesOnBall_one_sub_div_neg_cpow (α : ℂ) {ρ : ℂ} (hρ : ρ ≠ 0) :
    HasFPowerSeriesOnBall (fun z : ℂ => (1 - z / ρ) ^ (-α))
      (FormalMultilinearSeries.ofScalars ℂ fun n => Ring.choose (α + n - 1) n * ρ⁻¹ ^ n)
      0 ‖ρ‖ₑ := by
  have hbase := Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero α
  rw [← map_zero (ρ⁻¹ • 1 : ℂ →L[ℂ] ℂ)] at hbase
  have hcomp := hbase.compContinuousLinearMap (u := (ρ⁻¹ • 1 : ℂ →L[ℂ] ℂ)) (x := (0 : ℂ))
  have hrad : (1 : ℝ≥0∞) / ‖(ρ⁻¹ • 1 : ℂ →L[ℂ] ℂ)‖ₑ = ‖ρ‖ₑ := by
    simp [eNorm_smul, eNorm_inv, hρ]
  rw [hrad] at hcomp
  convert hcomp.congr ?_ using 1
  · ext n
    have harg : (⇑(ρ⁻¹ • (1 : ℂ →L[ℂ] ℂ)) ∘ fun _ : Fin n => (1 : ℂ)) = fun _ => ρ⁻¹ := by
      ext; simp
    rw [FormalMultilinearSeries.compContinuousLinearMap_apply,
      FormalMultilinearSeries.ofScalars_apply_eq, harg, FormalMultilinearSeries.ofScalars_apply_eq]
    simp only [smul_eq_mul, one_pow, mul_one]
  · intro z _
    simp [cpow_neg, div_eq_mul_inv, mul_comm z]

/-- Links `n! * Ring.choose (α + n - 1) n` to the ascending Pochhammer polynomial at `α`. -/
private lemma factorial_mul_choose_add_sub_one (α : ℂ) (n : ℕ) :
    (n.factorial : ℂ) * Ring.choose (α + n - 1) n = (ascPochhammer ℂ n).eval α := by
  rw [← Ring.multichoose_eq, ← nsmul_eq_mul, Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval]

/-- Exact Gamma-function representation of the generalized binomial coefficient
`Ring.choose (α + n - 1) n = Complex.Gamma (α + n) / (Complex.Gamma α * n!)` for `α ∉ ℤ≤0`. -/
theorem choose_add_sub_one_eq_gamma_div {α : ℂ} (hα : ∀ k : ℕ, α ≠ -(k : ℂ)) (n : ℕ) :
    Ring.choose (α + n - 1) n = Complex.Gamma (α + n) / (Complex.Gamma α * (n.factorial : ℂ)) := by
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hmult := factorial_mul_choose_add_sub_one α n
  rw [← Complex.Gamma_add_nat_div_Gamma_eq α hα] at hmult
  rw [eq_div_iff (mul_ne_zero (Complex.Gamma_ne_zero hα) hfac)]
  have hmul : Ring.choose (α + n - 1) n * (Complex.Gamma α * (n.factorial : ℂ)) =
      Complex.Gamma α * ((n.factorial : ℂ) * Ring.choose (α + n - 1) n) := by ring
  rw [hmul, hmult, mul_div_cancel₀ _ (Complex.Gamma_ne_zero hα)]

/-- **Standard Algebraic Scale Asymptotics**
(`[FlajoletSedgewick2009, Section VI.2, Theorem VI.1, p. 381]`, leading term):
for any `α : ℂ` with `α ∉ {0, -1, -2, …}`, the `n`-th Taylor coefficient of `(1 - z) ^ (-α)`
satisfies `Ring.choose (α + n - 1) n ~ (n : ℂ) ^ (α - 1) / Complex.Gamma α` as `n → ∞`. -/
theorem standardScale_isEquivalent {α : ℂ} (hα : ∀ k : ℕ, α ≠ -(k : ℂ)) :
    (fun n : ℕ => Ring.choose (α + n - 1) n) ~[atTop]
      fun n : ℕ => (n : ℂ) ^ (α - 1) / Complex.Gamma α := by
  have hΓ : Complex.Gamma α ≠ 0 := Complex.Gamma_ne_zero hα
  have hne : ∀ᶠ n : ℕ in atTop, (n : ℂ) ^ (α - 1) / Complex.Gamma α ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_ne_zero (cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr (by omega)))) hΓ
  rw [Asymptotics.isEquivalent_iff_tendsto_one hne]
  have hratio : ∀ᶠ n : ℕ in atTop,
      Ring.choose (α + n - 1) n / ((n : ℂ) ^ (α - 1) / Complex.Gamma α) =
        Complex.Gamma α * ((n : ℂ) / (α + n)) * (Complex.GammaSeq α n)⁻¹ := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hαn : α + n ≠ 0 := fun h => hα n (eq_neg_of_add_eq_zero_left h)
    have hprod_ne : (∏ j ∈ Finset.range n, (α + j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ h => hα j (eq_neg_of_add_eq_zero_left h)
    have hch : Ring.choose (α + n - 1) n = (∏ j ∈ Finset.range n, (α + j)) / (n.factorial : ℂ) := by
      have hm := factorial_mul_choose_add_sub_one α n
      have hpoch : ∀ m : ℕ, (ascPochhammer ℂ m).eval α =
          ∏ j ∈ Finset.range m, (α + j) := fun m => by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
            Polynomial.eval_natCast, ih, Finset.prod_range_succ]
      rw [hpoch n] at hm
      exact eq_div_of_mul_eq hfac (by rw [mul_comm]; exact hm)
    have hpow : (n : ℂ) ^ (α - 1) = (n : ℂ) ^ α / (n : ℂ) := by
      rw [cpow_sub _ _ hn0, cpow_one]
    have hseq : Complex.GammaSeq α n =
        (n : ℂ) ^ α * (n.factorial : ℂ) / ((∏ j ∈ Finset.range n, (α + j)) * (α + n)) := by
      simp only [Complex.GammaSeq, Finset.prod_range_succ]
    have hcpow_ne : (n : ℂ) ^ α ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hn0)
    rw [hch, hpow, hseq]
    field_simp [hΓ, hn0, hfac, hαn, hprod_ne, hcpow_ne]
  have hdiv : Tendsto (fun n : ℕ => (n : ℂ) / (α + n)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ => α / (n : ℂ)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa only [norm_div, Complex.norm_natCast] using
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ => (1 + α / (n : ℂ))⁻¹) atTop (𝓝 1) := by
      simpa only [add_zero, inv_one] using
        ((tendsto_const_nhds (x := (1 : ℂ))).add hinv).inv₀ (by norm_num)
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show (1 : ℂ) + α / (n : ℂ) = (α + n) / (n : ℂ) by rw [add_div, div_self hn0, add_comm],
      inv_div]
  have hlim : Tendsto
      (fun n : ℕ => Complex.Gamma α * ((n : ℂ) / (α + n)) * (Complex.GammaSeq α n)⁻¹)
      atTop (𝓝 1) := by
    have h3 := ((tendsto_const_nhds (x := Complex.Gamma α)).mul hdiv).mul
      ((Complex.GammaSeq_tendsto_Gamma α).inv₀ hΓ)
    simpa only [mul_one, mul_inv_cancel₀ hΓ] using h3
  exact hlim.congr' (hratio.mono fun _ h => h.symm)

end StandardScale

section HankelContour

/-- Polar exponential rewrite `exp (log r + i ψ) = r * exp (i ψ)` for `r > 0`. -/
private lemma exp_log_add_mul_I {r : ℝ} (hr : 0 < r) (ψ : ℝ) :
    Complex.exp ((Real.log r : ℂ) + (ψ : ℂ) * I) = (r : ℂ) * Complex.exp (ψ * I) := by
  rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr]

/-- Signed angle-difference identity for `sgn ∈ {1, -1}`. -/
private lemma sgn_sin_cos_sub_cos_sin {r t φ : ℝ} {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) :
    sgn * (r * Real.sin (sgn * t)) * Real.cos φ - r * Real.cos (sgn * t) * Real.sin φ =
      r * Real.sin (t - φ) := by
  rw [Real.sin_sub]
  rcases hsgn with rfl | rfl <;> simp only [one_mul, neg_mul, Real.sin_neg, Real.cos_neg] <;> ring

/-- Squared modulus identity `‖1 + t * e^{i α}‖ ^ 2 = 1 + 2 * t * cos α + t ^ 2`. -/
private lemma norm_sq_one_add_mul_exp_I (t α : ℝ) :
    ‖1 + (t : ℂ) * Complex.exp ((α : ℝ) * I)‖ ^ 2 = 1 + 2 * t * Real.cos α + t ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [add_re, one_re, add_im, one_im, zero_add, mul_re, mul_im, ofReal_re, ofReal_im,
    zero_mul, sub_zero, add_zero, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
  nlinarith [Real.sin_sq_add_cos_sq α]

/-- Monotonicity of `‖1 + t * e^{i (sgn * θ)}‖` along a Hankel ray `0 ≤ t ≤ δ`. -/
private lemma norm_one_add_ray_le {θ δ t sgn : ℝ} (hθ₀ : 0 < θ) (hθ : θ < Real.pi / 2)
    (hsgn : sgn = 1 ∨ sgn = -1) (ht₀ : 0 ≤ t) (htδ : t ≤ δ) :
    ‖1 + (t : ℂ) * Complex.exp ((sgn * θ : ℝ) * I)‖ ≤
      ‖1 + (δ : ℂ) * Complex.exp ((θ : ℝ) * I)‖ := by
  have hcos_θ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ⟩
  have hcs : Real.cos (sgn * θ) = Real.cos θ := by
    rcases hsgn with rfl | rfl <;> simp [Real.cos_neg]
  have hsq : ‖1 + (t : ℂ) * Complex.exp ((sgn * θ : ℝ) * I)‖ ^ 2 ≤
      ‖1 + (δ : ℂ) * Complex.exp ((θ : ℝ) * I)‖ ^ 2 := by
    rw [norm_sq_one_add_mul_exp_I, norm_sq_one_add_mul_exp_I, hcs]
    nlinarith
  nlinarith [norm_nonneg (1 + (t : ℂ) * Complex.exp ((sgn * θ : ℝ) * I)),
    norm_nonneg (1 + (δ : ℂ) * Complex.exp ((θ : ℝ) * I))]

/-- Converts the half-space inequality `z.re * sin φ < |z.im| * cos φ` (with `z.re > 0` and
`0 < φ < π / 2`) into the cosine characterization `z.re < ‖z‖ * cos φ`. -/
private lemma re_lt_norm_mul_cos_of_re_sin_lt_abs_im_cos {z : ℂ} {φ : ℝ}
    (hφ₀ : 0 < φ) (hφ : φ < Real.pi / 2) (hre : 0 < z.re)
    (h : z.re * Real.sin φ < |z.im| * Real.cos φ) : z.re < ‖z‖ * Real.cos φ := by
  have hcos_φ : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ⟩
  have hsin_φ : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ₀ (by linarith [Real.pi_pos])
  have hns : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have htrig := Real.sin_sq_add_cos_sq φ
  have hsq1 : (z.re * Real.sin φ) ^ 2 < (|z.im| * Real.cos φ) ^ 2 :=
    sq_lt_sq' (by nlinarith [abs_nonneg z.im]) h
  rw [mul_pow, mul_pow, sq_abs] at hsq1
  have hsq2 : z.re ^ 2 < (‖z‖ * Real.cos φ) ^ 2 := by
    rw [mul_pow, hns]
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (norm_nonneg _) hcos_φ.le) hsq2

/-- Fundamental theorem of calculus along a continuously differentiable curve `γ : ℝ → ℂ`
lying inside a domain `V` on which `F` is a holomorphic primitive of `h`. -/
private lemma intervalIntegral_comp_deriv_eq_sub {V : Set ℂ} {F h : ℂ → ℂ} {γ γ' : ℝ → ℂ}
    {a b : ℝ} (hF : ∀ z ∈ V, HasDerivAt F (h z) z) (hh : ContinuousOn h V)
    (hγV : ∀ t ∈ uIcc a b, γ t ∈ V)
    (hγd : ∀ t ∈ uIcc a b, HasDerivAt γ (γ' t) t)
    (hγ'c : ContinuousOn γ' (uIcc a b)) :
    (∫ t in a..b, γ' t * h (γ t)) = F (γ b) - F (γ a) := by
  have hcomp : ∀ t ∈ uIcc a b, HasDerivAt (fun t => F (γ t)) (γ' t * h (γ t)) t := fun t ht => by
    have h1 : HasDerivAt (F ∘ γ) (γ' t • h (γ t)) t :=
      (hF (γ t) (hγV t ht)).scomp t (hγd t ht)
    simpa only [Function.comp_def, smul_eq_mul] using h1
  have hγc : ContinuousOn γ (uIcc a b) := fun t ht =>
    (hγd t ht).continuousAt.continuousWithinAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp
    (hγ'c.mul (hh.comp hγc hγV)).intervalIntegrable

/-- Bundled geometric parameters of an indented Hankel contour inside `deltaDomain R φ`:
ray angle `θ ∈ (φ, π / 2)`, ray length `δ > 0`, inner circle radius `r₀ = 1 - δ`, polar coordinates
`(R₁, ψ₀)` of the upper ray endpoint `1 + δ * exp (θ * I)`, and tangent-disk radius `a > 0`
allowing each half-contour to sit inside an open disk in `deltaDomain R φ \ {0}`. -/
private structure HankelContourGeom where
  R : ℝ
  R₁ : ℝ
  φ : ℝ
  θ : ℝ
  δ : ℝ
  ψ₀ : ℝ
  r₀ : ℝ
  a : ℝ
  hR₁ : 1 < R₁
  hR₁R : R₁ < R
  hφ₀ : 0 < φ
  hφθ : φ < θ
  hθ : θ < Real.pi / 2
  hδ : 0 < δ
  hδR : 1 + δ < R
  hψ₀_pos : 0 < ψ₀
  hψ₀_lt : ψ₀ < Real.pi / 2
  hP_re : R₁ * Real.cos ψ₀ = 1 + δ * Real.cos θ
  hP_im : R₁ * Real.sin ψ₀ = δ * Real.sin θ
  ha : 0 < a
  h2aR : 1 + 2 * a < R
  h2a_half : 2 * a ≤ 1 / 2
  hr₀ : r₀ = 1 - δ
  hδ_half : δ < 1 / 2
  hδ_ball : 3 * δ < 2 * a * min (Real.sin (θ - φ)) (Real.sin φ)

private lemma HankelContourGeom.hR (g : HankelContourGeom) : 1 < g.R := g.hR₁.trans g.hR₁R

private lemma HankelContourGeom.hφ (g : HankelContourGeom) : g.φ < Real.pi / 2 :=
  g.hφθ.trans g.hθ

private lemma HankelContourGeom.hr₀_pos (g : HankelContourGeom) : 0 < g.r₀ := by
  linarith [g.hr₀, g.hδ_half]

private lemma HankelContourGeom.hr₀_lt (g : HankelContourGeom) : g.r₀ < 1 := by
  linarith [g.hr₀, g.hδ]

private lemma HankelContourGeom.hP_eq (g : HankelContourGeom) {sgn : ℝ}
    (hsgn : sgn = 1 ∨ sgn = -1) :
    (g.R₁ : ℂ) * Complex.exp ((sgn * g.ψ₀ : ℝ) * I) =
      1 + (g.δ : ℂ) * Complex.exp ((sgn * g.θ : ℝ) * I) := by
  apply Complex.ext
  · rcases hsgn with rfl | rfl <;>
      simp only [one_mul, neg_one_mul, mul_re, ofReal_re, ofReal_im, add_re, one_re,
        exp_ofReal_mul_I_re, Real.cos_neg, zero_mul, sub_zero, g.hP_re]
  · rcases hsgn with rfl | rfl <;>
      simp only [one_mul, neg_one_mul, mul_im, ofReal_re, ofReal_im, add_im, one_im,
        exp_ofReal_mul_I_im, Real.sin_neg, zero_mul, add_zero, zero_add, mul_neg, g.hP_im]

private lemma HankelContourGeom.hP_norm (g : HankelContourGeom) :
    ‖1 + (g.δ : ℂ) * Complex.exp ((g.θ : ℝ) * I)‖ = g.R₁ := by
  have h1 : 1 + (g.δ : ℂ) * Complex.exp ((g.θ : ℝ) * I) = (g.R₁ : ℂ) * Complex.exp (g.ψ₀ * I) := by
    simpa only [one_mul] using (g.hP_eq (Or.inl rfl)).symm
  rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_lt_one.trans g.hR₁).le,
    norm_exp_ofReal_mul_I, mul_one]

/-- Center `1 + a * (-sin φ + i * sgn * cos φ)` of the open tangent disk of radius `a` inside the
upper (`sgn = 1`) or lower (`sgn = -1`) side of `deltaDomain R φ \ {0}`. -/
private noncomputable def wedgeBallCenter (φ a sgn : ℝ) : ℂ :=
  1 + (a : ℂ) * ((-Real.sin φ : ℝ) + (sgn * Real.cos φ : ℝ) * I)

/-- Algebraic characterization of membership in `ball (wedgeBallCenter φ a sgn) a`. -/
private lemma mem_wedgeBall_iff {φ a sgn : ℝ} (ha : 0 < a) (hsgn : sgn = 1 ∨ sgn = -1) {z : ℂ} :
    z ∈ ball (wedgeBallCenter φ a sgn) a ↔
      ‖z - 1‖ ^ 2 < 2 * a * (sgn * (z - 1).im * Real.cos φ - (z - 1).re * Real.sin φ) := by
  have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hnorm : ‖z - wedgeBallCenter φ a sgn‖ ^ 2 =
      ‖z - 1‖ ^ 2 - 2 * a * (sgn * (z - 1).im * Real.cos φ - (z - 1).re * Real.sin φ) + a ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [wedgeBallCenter, sub_re, sub_im, add_re, add_im, one_re, one_im, mul_re, mul_im,
      ofReal_re, ofReal_im, I_re, I_im, zero_mul, mul_zero, mul_one, sub_zero, add_zero]
    linear_combination a ^ 2 * Real.sin_sq_add_cos_sq φ + a ^ 2 * Real.cos φ ^ 2 * hsgn2
  rw [mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) ha.le, hnorm]
  constructor <;> intro h <;> linarith

/-- The open tangent disk `ball (wedgeBallCenter g.φ g.a sgn) g.a` lies inside
`deltaDomain g.R g.φ \ {0}` for `sgn ∈ {1, -1}`. -/
private lemma HankelContourGeom.wedgeBall_subset_deltaDomain (g : HankelContourGeom) {sgn : ℝ}
    (hsgn : sgn = 1 ∨ sgn = -1) :
    ball (wedgeBallCenter g.φ g.a sgn) g.a ⊆ deltaDomain g.R g.φ \ {0} := by
  intro z hz
  have hc1 : ‖wedgeBallCenter g.φ g.a sgn - 1‖ = g.a := by
    have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have hsq : ‖wedgeBallCenter g.φ g.a sgn - 1‖ ^ 2 = g.a ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [wedgeBallCenter, add_sub_cancel_left, mul_re, mul_im, add_re, add_im, ofReal_re,
        ofReal_im, I_re, I_im, zero_mul, mul_zero, mul_one, sub_zero, add_zero]
      linear_combination g.a ^ 2 * Real.sin_sq_add_cos_sq g.φ +
        g.a ^ 2 * Real.cos g.φ ^ 2 * hsgn2
    nlinarith [norm_nonneg (wedgeBallCenter g.φ g.a sgn - 1), g.ha]
  have hz1_lt : ‖z - 1‖ < 2 * g.a := by
    have := norm_add_le (z - wedgeBallCenter g.φ g.a sgn) (wedgeBallCenter g.φ g.a sgn - 1)
    rw [sub_add_sub_cancel, hc1] at this
    linarith [mem_ball_iff_norm.mp hz]
  have hz_norm : ‖z‖ < g.R := by
    have := norm_add_le (1 : ℂ) (z - 1)
    rw [add_sub_cancel, norm_one] at this
    linarith [g.h2aR]
  have hz0 : z ≠ 0 := fun h => by
    rw [h, zero_sub, norm_neg, norm_one] at hz1_lt
    linarith [g.h2a_half]
  have hball := (mem_wedgeBall_iff g.ha hsgn).mp hz
  have hlin : (z - 1).re * Real.sin g.φ < sgn * (z - 1).im * Real.cos g.φ := by
    nlinarith [sq_nonneg ‖z - 1‖, g.ha]
  have hw0 : z - 1 ≠ 0 := fun h => by
    simp only [h, zero_re, zero_im, zero_mul, mul_zero, lt_self_iff_false] at hlin
  have hcos_φ : 0 < Real.cos g.φ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, g.hφ₀], g.hφ⟩
  refine ⟨⟨hz_norm, (ne_one_and_lt_abs_arg_iff g.hφ₀.le (by linarith [Real.pi_pos, g.hφ])).mpr ?_⟩,
    hz0⟩
  by_cases hre : 0 < (z - 1).re
  · refine re_lt_norm_mul_cos_of_re_sin_lt_abs_im_cos g.hφ₀ g.hφ hre (hlin.trans_le ?_)
    have habs : sgn * (z - 1).im ≤ |(z - 1).im| := by
      rcases hsgn with rfl | rfl
      · simpa only [one_mul] using le_abs_self _
      · simpa only [neg_one_mul] using neg_le_abs _
    exact mul_le_mul_of_nonneg_right habs hcos_φ.le
  · nlinarith [not_lt.mp hre, norm_pos_iff.mpr hw0]

/-- Polar points `1 + r * e^{i (sgn * α)}` with `0 < r ≤ g.δ` and `g.θ ≤ α ≤ π` lie inside the
open tangent disk `ball (wedgeBallCenter g.φ g.a sgn) g.a`. -/
private lemma HankelContourGeom.mem_wedgeBall_polar (g : HankelContourGeom) {sgn r α : ℝ}
    (hsgn : sgn = 1 ∨ sgn = -1) (hr₀ : 0 < r) (hrδ : r ≤ g.δ) (hα₁ : g.θ ≤ α) (hα₂ : α ≤ Real.pi) :
    1 + (r : ℂ) * Complex.exp ((sgn * α : ℝ) * I) ∈ ball (wedgeBallCenter g.φ g.a sgn) g.a := by
  rw [mem_wedgeBall_iff g.ha hsgn]
  have hnorm : ‖(1 + (r : ℂ) * Complex.exp ((sgn * α : ℝ) * I)) - 1‖ = r := by
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀.le,
      norm_exp_ofReal_mul_I, mul_one]
  have hsin_ge : min (Real.sin (g.θ - g.φ)) (Real.sin g.φ) ≤ Real.sin (α - g.φ) := by
    by_cases hle : α - g.φ ≤ Real.pi / 2
    · exact (min_le_left _ _).trans <| Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos, g.hφθ], by linarith [g.hθ, g.hφ₀]⟩
        ⟨by linarith [Real.pi_pos, g.hφθ], hle⟩ (by linarith)
    · rw [← Real.sin_pi_sub (α - g.φ)]
      exact (min_le_right _ _).trans <| Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos, g.hφ₀], g.hφ.le⟩
        ⟨by linarith [Real.pi_pos, g.hφ₀, hα₂], by linarith [not_le.mp hle]⟩ (by linarith [hα₂])
  rw [hnorm]
  simp only [add_sub_cancel_left, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero,
    add_zero, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
  rw [sgn_sin_cos_sub_cos_sin hsgn]
  have hmin_lt : g.δ < 2 * g.a * Real.sin (α - g.φ) := by nlinarith [g.hδ_ball, g.ha, g.hδ, hsin_ge]
  nlinarith

/-- The inner circular arc `g.r₀ * e^{i (sgn * ψ)}` (`0 ≤ ψ ≤ g.ψ₀`) lies inside
`ball (wedgeBallCenter g.φ g.a sgn) g.a`. -/
private lemma HankelContourGeom.mem_wedgeBall_circle_arc (g : HankelContourGeom) {sgn : ℝ}
    (hsgn : sgn = 1 ∨ sgn = -1) :
    ∀ ψ ∈ uIcc (0 : ℝ) g.ψ₀,
      (g.r₀ : ℂ) * Complex.exp ((sgn * ψ : ℝ) * I) ∈ ball (wedgeBallCenter g.φ g.a sgn) g.a := by
  intro ψ hψ
  rw [uIcc_of_le g.hψ₀_pos.le] at hψ
  have htrig : Real.cos (sgn * ψ) = Real.cos ψ ∧ sgn * Real.sin (sgn * ψ) = Real.sin ψ ∧
      Real.sin (sgn * ψ) ^ 2 = Real.sin ψ ^ 2 := by
    rcases hsgn with rfl | rfl <;> simp [Real.cos_neg, Real.sin_neg]
  have hsin_nn : 0 ≤ Real.sin ψ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hψ.1 (by linarith [hψ.2, g.hψ₀_lt, Real.pi_pos])
  have hcos_nn : 0 ≤ Real.cos ψ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hψ.1, Real.pi_pos], hψ.2.trans g.hψ₀_lt.le⟩
  have hsin_le : Real.sin ψ ≤ g.δ := by
    have h1 : Real.sin ψ ≤ Real.sin g.ψ₀ := Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos, hψ.1], hψ.2.trans g.hψ₀_lt.le⟩
      ⟨by linarith [Real.pi_pos, g.hψ₀_pos], g.hψ₀_lt.le⟩ hψ.2
    nlinarith [g.hR₁, g.hP_im, Real.sin_le_one g.θ, g.hδ]
  have h1sub : 1 - Real.cos ψ ≤ g.δ ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq ψ]
  have hcos_φ : 0 < Real.cos g.φ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, g.hφ₀], g.hφ⟩
  have hsin_φ : 0 < Real.sin g.φ :=
    Real.sin_pos_of_pos_of_lt_pi g.hφ₀ (by linarith [Real.pi_pos, g.hφ])
  rw [mem_wedgeBall_iff g.ha hsgn, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [sub_re, sub_im, one_re, one_im, sub_zero, mul_re, mul_im, ofReal_re, ofReal_im,
    zero_mul, add_zero, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, htrig.1]
  have hsq : (g.r₀ * Real.cos ψ - 1) ^ 2 + (g.r₀ * Real.sin (sgn * ψ)) ^ 2 =
      (1 - g.r₀) ^ 2 + 2 * g.r₀ * (1 - Real.cos ψ) := by
    linear_combination g.r₀ ^ 2 * Real.sin_sq_add_cos_sq ψ + g.r₀ ^ 2 * htrig.2.2
  rw [← sq, ← sq, hsq, (show sgn * (g.r₀ * Real.sin (sgn * ψ)) = g.r₀ * Real.sin ψ by
    rw [← mul_assoc, mul_comm sgn g.r₀, mul_assoc, htrig.2.1])]
  have hlhs : (1 - g.r₀) ^ 2 + 2 * g.r₀ * (1 - Real.cos ψ) ≤ 3 * g.δ ^ 2 := by
    nlinarith [g.hr₀, g.hr₀_pos, g.hr₀_lt, h1sub]
  have hrhs : g.δ * min (Real.sin (g.θ - g.φ)) (Real.sin g.φ) ≤
      g.r₀ * Real.sin ψ * Real.cos g.φ - (g.r₀ * Real.cos ψ - 1) * Real.sin g.φ := by
    have h1 : g.δ ≤ 1 - g.r₀ * Real.cos ψ := by nlinarith [g.hr₀, g.hr₀_pos, Real.cos_le_one ψ]
    have h2 : 0 ≤ g.r₀ * Real.sin ψ * Real.cos g.φ :=
      mul_nonneg (mul_nonneg g.hr₀_pos.le hsin_nn) hcos_φ.le
    nlinarith [g.hδ, hsin_φ, min_le_right (Real.sin (g.θ - g.φ)) (Real.sin g.φ)]
  nlinarith [g.hδ, g.ha, g.hδ_ball]

/-- Any radial bridge `exp (u + i * sgn * ψ₀)` (`log r₀ ≤ u ≤ log R₁`) connecting two points of an
open ball stays inside that ball by convexity. -/
private lemma mem_ball_radial_bridge {c : ℂ} {a R₁ ψ₀ r₀ sgn : ℝ}
    (hr₀ : 0 < r₀) (hr₀_lt : r₀ < R₁)
    (hA : (r₀ : ℂ) * Complex.exp ((sgn * ψ₀ : ℝ) * I) ∈ ball c a)
    (hP : (R₁ : ℂ) * Complex.exp ((sgn * ψ₀ : ℝ) * I) ∈ ball c a) :
    ∀ u ∈ uIcc (Real.log r₀) (Real.log R₁),
      Complex.exp ((u : ℂ) + (sgn * ψ₀ : ℝ) * I) ∈ ball c a := by
  intro u hu
  rw [uIcc_of_le (Real.log_le_log hr₀ hr₀_lt.le)] at hu
  have hden : 0 < R₁ - r₀ := sub_pos.mpr hr₀_lt
  set μ : ℝ := (Real.exp u - r₀) / (R₁ - r₀)
  have hr_lo : r₀ ≤ Real.exp u := Real.exp_log hr₀ ▸ Real.exp_le_exp.mpr hu.1
  have hr_hi : Real.exp u ≤ R₁ := Real.exp_log (hr₀.trans hr₀_lt) ▸ Real.exp_le_exp.mpr hu.2
  convert convex_ball c a hA hP (sub_nonneg.mpr ((div_le_one hden).mpr (by linarith)))
      (div_nonneg (by linarith) hden.le) (sub_add_cancel 1 μ) using 1
  rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.real_smul, Complex.real_smul, ← mul_assoc,
    ← mul_assoc, ← add_mul]
  refine congrArg (· * _) ?_
  exact_mod_cast show Real.exp u = (1 - μ) * r₀ + μ * R₁ by
    simp only [μ]
    field_simp [hden.ne']
    ring

/-- Half-contour identity inside the open tangent disk `ball (wedgeBallCenter g.φ g.a sgn) g.a`
(`sgn = ±1`), using Mathlib's `DifferentiableOn.isExactOn_ball`. -/
private lemma hankel_half_identity (g : HankelContourGeom) {h : ℂ → ℂ} {ε sgn : ℝ}
    (hε : 0 < ε) (hε_lt : ε < g.δ) (hsgn : sgn = 1 ∨ sgn = -1)
    (hh : DifferentiableOn ℂ h (deltaDomain g.R g.φ \ {0})) :
    (∫ ψ in (0 : ℝ)..g.ψ₀,
      ((sgn : ℂ) * I * g.r₀ * Complex.exp ((sgn * ψ : ℝ) * I)) *
        h (g.r₀ * Complex.exp ((sgn * ψ : ℝ) * I))) =
      (∫ x in g.r₀..(1 - ε), h (x : ℂ)) +
      (∫ t in Real.pi..g.θ, ((sgn : ℂ) * I * ε * Complex.exp ((sgn * t : ℝ) * I)) *
        h (1 + ε * Complex.exp ((sgn * t : ℝ) * I))) +
      (∫ t in ε..g.δ,
        Complex.exp ((sgn * g.θ : ℝ) * I) * h (1 + t * Complex.exp ((sgn * g.θ : ℝ) * I))) -
      (∫ u in Real.log g.r₀..Real.log g.R₁,
        Complex.exp ((u : ℂ) + (sgn * g.ψ₀ : ℝ) * I) *
          h (Complex.exp ((u : ℂ) + (sgn * g.ψ₀ : ℝ) * I))) := by
  have hhV : DifferentiableOn ℂ h (ball (wedgeBallCenter g.φ g.a sgn) g.a) :=
    hh.mono (g.wedgeBall_subset_deltaDomain hsgn)
  obtain ⟨F, hF⟩ := hhV.isExactOn_ball
  have hpi_exp : Complex.exp ((sgn * Real.pi : ℝ) * I) = -1 := by
    rcases hsgn with rfl | rfl <;> simp [Complex.exp_neg, Complex.exp_pi_mul_I]
  have hmem_real : ∀ x ∈ uIcc g.r₀ (1 - ε), (x : ℂ) ∈ ball (wedgeBallCenter g.φ g.a sgn) g.a := by
    intro x hx
    rw [uIcc_of_le (by linarith [g.hr₀])] at hx
    convert g.mem_wedgeBall_polar (r := 1 - x) hsgn (by linarith [hx.2])
      (by linarith [hx.1, g.hr₀]) (by linarith [g.hθ, Real.pi_pos]) le_rfl using 1
    rw [hpi_exp]; push_cast; ring
  have hmem_circle := g.mem_wedgeBall_circle_arc hsgn
  have hmem_arc : ∀ t ∈ uIcc Real.pi g.θ,
      1 + (ε : ℂ) * Complex.exp ((sgn * t : ℝ) * I) ∈ ball (wedgeBallCenter g.φ g.a sgn) g.a :=
    fun t ht => by
      rw [uIcc_of_ge (by linarith [g.hθ, Real.pi_pos])] at ht
      exact g.mem_wedgeBall_polar hsgn hε hε_lt.le ht.1 ht.2
  have hmem_ray : ∀ t ∈ uIcc ε g.δ,
      1 + (t : ℂ) * Complex.exp ((sgn * g.θ : ℝ) * I) ∈ ball (wedgeBallCenter g.φ g.a sgn) g.a :=
    fun t ht => by
      rw [uIcc_of_le hε_lt.le] at ht
      exact g.mem_wedgeBall_polar hsgn (hε.trans_le ht.1) ht.2 le_rfl
        (by linarith [g.hθ, Real.pi_pos])
  have hmem_rad := mem_ball_radial_bridge g.hr₀_pos (g.hr₀_lt.trans g.hR₁)
    (hmem_circle g.ψ₀ right_mem_uIcc) ((g.hP_eq hsgn) ▸ hmem_ray g.δ right_mem_uIcc)
  have hof : ∀ x : ℝ, HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := fun x =>
    (hasDerivAt_id (x : ℂ)).comp_ofReal
  have hdexp : ∀ x : ℝ, HasDerivAt (fun t : ℝ => (sgn * t : ℝ) * I) ((sgn : ℂ) * I) x := fun x => by
    simpa only [mul_one, Complex.ofReal_mul] using ((hof x).const_mul (sgn : ℂ)).mul_const I
  let hftc {γ γ' a b} := @intervalIntegral_comp_deriv_eq_sub _ _ _ γ γ' a b hF hhV.continuousOn
  have h1 := hftc (γ' := fun ψ => (sgn : ℂ) * I * g.r₀ * Complex.exp ((sgn * ψ : ℝ) * I))
    hmem_circle (fun ψ _ => ((hdexp ψ).cexp.const_mul (g.r₀ : ℂ)).congr_deriv (by ring))
    (by fun_prop)
  have h2 := hftc hmem_real (fun x _ => hof x) (by fun_prop)
  have h3 := hftc (γ' := fun t => (sgn : ℂ) * I * ε * Complex.exp ((sgn * t : ℝ) * I)) hmem_arc
    (fun t _ => (((hdexp t).cexp.const_mul (ε : ℂ)).const_add 1).congr_deriv (by ring))
    (by fun_prop)
  have h4 := hftc hmem_ray (fun t _ => by
    simpa only [one_mul] using
      ((hof t).mul_const (Complex.exp ((sgn * g.θ : ℝ) * I))).const_add 1) (by fun_prop)
  have h5 := hftc hmem_rad (fun u _ => by
    simpa only [mul_one] using ((hof u).add_const ((sgn * g.ψ₀ : ℝ) * I)).cexp) (by fun_prop)
  simp only [mul_zero, ofReal_zero, zero_mul, Complex.exp_zero, mul_one, one_mul,
    exp_log_add_mul_I (zero_lt_one.trans g.hR₁), exp_log_add_mul_I g.hr₀_pos] at h1 h2 h5
  rw [show 1 + (ε : ℂ) * Complex.exp ((sgn * Real.pi : ℝ) * I) = ((1 - ε : ℝ) : ℂ) by
    rw [hpi_exp]; push_cast; ring] at h3
  rw [h1, h2, h3, h4, h5, g.hP_eq hsgn]
  ring

/-- The outer polar half-strip `w.re ≤ log g.R₁`, `w.im ∈ [g.ψ₀, 2π - g.ψ₀]` maps into
`deltaDomain g.R g.φ \ {0}` under `w ↦ exp w`. -/
private lemma polar_rect_subset_deltaDomain (g : HankelContourGeom) {w : ℂ}
    (hw_re : w.re ≤ Real.log g.R₁) (hw_im : w.im ∈ Icc g.ψ₀ (2 * Real.pi - g.ψ₀)) :
    Complex.exp w ∈ deltaDomain g.R g.φ \ {0} := by
  set r : ℝ := Real.exp w.re with hr_def
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_le : r ≤ g.R₁ := by
    simpa only [r, Real.exp_log (zero_lt_one.trans g.hR₁)] using Real.exp_le_exp.mpr hw_re
  have hnorm : ‖Complex.exp w‖ = r := Complex.norm_exp w
  refine ⟨⟨hnorm.symm ▸ hr_le.trans_lt g.hR₁R, ?_⟩, Complex.exp_ne_zero w⟩
  rw [ne_one_and_lt_abs_arg_iff g.hφ₀.le (by linarith [Real.pi_pos, g.hφ])]
  have hψ₀_Icc : g.ψ₀ ∈ Icc 0 Real.pi := ⟨g.hψ₀_pos.le, by linarith [Real.pi_pos, g.hψ₀_lt]⟩
  have hcos_le : Real.cos w.im ≤ Real.cos g.ψ₀ := by
    rcases le_or_gt w.im Real.pi with hle | hgt
    · exact Real.strictAntiOn_cos.antitoneOn hψ₀_Icc
        ⟨by linarith [hw_im.1, g.hψ₀_pos], hle⟩ hw_im.1
    · rw [← Real.cos_two_pi_sub]
      exact Real.strictAntiOn_cos.antitoneOn hψ₀_Icc
        ⟨by linarith [hw_im.2, g.hψ₀_pos], by linarith⟩ (by linarith [hw_im.2])
  have hcos_ψ₀_lt : Real.cos g.ψ₀ < 1 := by
    simpa only [Real.cos_zero] using
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ hψ₀_Icc g.hψ₀_pos
  have hsin_φ : 0 < Real.sin g.φ :=
    Real.sin_pos_of_pos_of_lt_pi g.hφ₀ (by linarith [Real.pi_pos, g.hφ])
  have hcos_φ : 0 < Real.cos g.φ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, g.hφ₀], g.hφ⟩
  by_cases hre_pos : 0 < (Complex.exp w - 1).re
  · refine re_lt_norm_mul_cos_of_re_sin_lt_abs_im_cos g.hφ₀ g.hφ hre_pos ?_
    have hcos_pos : 0 < Real.cos w.im := by
      simp only [sub_re, one_re, Complex.exp_re] at hre_pos
      nlinarith
    have hcos_ψ₀_pos : 0 < Real.cos g.ψ₀ := hcos_pos.trans_le hcos_le
    have hsin_ψ₀_pos : 0 < Real.sin g.ψ₀ :=
      Real.sin_pos_of_pos_of_lt_pi g.hψ₀_pos (by linarith [Real.pi_pos, g.hψ₀_lt])
    have habs_sin : Real.sin g.ψ₀ ≤ |Real.sin w.im| := by
      nlinarith [Real.sin_sq_add_cos_sq g.ψ₀, Real.sin_sq_add_cos_sq w.im,
        sq_abs (Real.sin w.im), abs_nonneg (Real.sin w.im)]
    have hdiff : 0 < Real.sin (g.θ - g.φ) :=
      Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr g.hφθ) (by linarith [Real.pi_pos, g.hφ₀, g.hθ])
    rw [Real.sin_sub] at hdiff
    simp only [sub_re, one_re, sub_im, one_im, sub_zero, Complex.exp_re, Complex.exp_im,
      ← hr_def, abs_mul, abs_of_pos hr_pos]
    have hR₁_pos : 0 < g.R₁ := zero_lt_one.trans g.hR₁
    have hstep : g.R₁ * (r * Real.cos w.im - 1) ≤ r * (g.δ * Real.cos g.θ) := by
      nlinarith [g.hR₁, g.hP_re, mul_le_mul_of_nonneg_left hcos_le hR₁_pos.le]
    have hstep4 : r * g.δ * Real.sin g.θ * Real.cos g.φ ≤
        g.R₁ * (r * |Real.sin w.im| * Real.cos g.φ) := by
      nlinarith [mul_pos hr_pos hcos_φ, g.hP_im, mul_le_mul_of_nonneg_left habs_sin hR₁_pos.le]
    nlinarith [mul_pos hr_pos g.hδ]
  · have hne1 : Complex.exp w ≠ 1 := fun h1 => by
      have hre1 : r * Real.cos w.im = 1 := by rw [← Complex.exp_re w, h1, one_re]
      have hnorm1 : r = 1 := by rw [← hnorm, h1, norm_one]
      nlinarith
    have hpos : 0 < ‖Complex.exp w - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne1)
    nlinarith [not_lt.mp hre_pos]

/-- Cauchy-Goursat rectangle identity on `[log g.r₀, log g.R₁] × [g.ψ₀, 2π - g.ψ₀]` under
`w ↦ exp w`. -/
private lemma polar_rect_integral_identity (g : HankelContourGeom) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (deltaDomain g.R g.φ \ {0})) :
    (∫ ψ in g.ψ₀..(2 * Real.pi - g.ψ₀),
      I * g.r₀ * Complex.exp (ψ * I) * h (g.r₀ * Complex.exp (ψ * I))) =
      (∫ ψ in g.ψ₀..(2 * Real.pi - g.ψ₀),
        I * g.R₁ * Complex.exp (ψ * I) * h (g.R₁ * Complex.exp (ψ * I))) +
      (∫ u in Real.log g.r₀..Real.log g.R₁,
        Complex.exp ((u : ℂ) + ((1 * g.ψ₀ : ℝ) : ℂ) * I) *
          h (Complex.exp ((u : ℂ) + ((1 * g.ψ₀ : ℝ) : ℂ) * I))) -
      (∫ u in Real.log g.r₀..Real.log g.R₁,
        Complex.exp ((u : ℂ) + (((-1) * g.ψ₀ : ℝ) : ℂ) * I) *
          h (Complex.exp ((u : ℂ) + (((-1) * g.ψ₀ : ℝ) : ℂ) * I))) := by
  have hg_diff : DifferentiableOn ℂ (fun w : ℂ => Complex.exp w * h (Complex.exp w))
      ([[Real.log g.r₀, Real.log g.R₁]] ×ℂ [[g.ψ₀, 2 * Real.pi - g.ψ₀]]) :=
    Complex.differentiable_exp.differentiableOn.mul
      (hh.comp Complex.differentiable_exp.differentiableOn fun w ⟨hu, hψ⟩ => by
        rw [uIcc_of_le (Real.log_le_log g.hr₀_pos (g.hr₀_lt.trans g.hR₁).le)] at hu
        rw [uIcc_of_le (by linarith [Real.pi_pos, g.hψ₀_lt])] at hψ
        exact polar_rect_subset_deltaDomain g hu.2 hψ)
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (fun w => Complex.exp w * h (Complex.exp w))
    ⟨Real.log g.r₀, g.ψ₀⟩ ⟨Real.log g.R₁, 2 * Real.pi - g.ψ₀⟩ hg_diff
  have hExp_2pi : ∀ u : ℝ, Complex.exp ((u : ℂ) + ((2 * Real.pi - g.ψ₀ : ℝ) : ℂ) * I) =
      Complex.exp ((u : ℂ) + (((-1) * g.ψ₀ : ℝ) : ℂ) * I) := fun u => by
    rw [show (u : ℂ) + ((2 * Real.pi - g.ψ₀ : ℝ) : ℂ) * I =
        ((u : ℂ) + (((-1) * g.ψ₀ : ℝ) : ℂ) * I) + 2 * Real.pi * I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  dsimp only at hrect
  simp only [smul_eq_mul, ← intervalIntegral.integral_const_mul, hExp_2pi,
    exp_log_add_mul_I (zero_lt_one.trans g.hR₁), exp_log_add_mul_I g.hr₀_pos, one_mul,
    ← mul_assoc] at hrect ⊢
  linear_combination -hrect

/-- Splits the circle integral `∮ z in C(0, g.r₀), h z` via `2π`-periodicity
(`Function.Periodic.intervalIntegral_add_eq`) into `[0, g.ψ₀]`, `[g.ψ₀, 2π - g.ψ₀]`, and the
conjugate-mirrored lower arc `[0, g.ψ₀]`. -/
private lemma circleIntegral_split_symm (g : HankelContourGeom) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (deltaDomain g.R g.φ \ {0})) :
    (∮ z in C(0, g.r₀), h z) =
      (∫ ψ in (0 : ℝ)..g.ψ₀,
        ((1 : ℝ) : ℂ) * I * g.r₀ * Complex.exp ((1 * ψ : ℝ) * I) *
          h (g.r₀ * Complex.exp ((1 * ψ : ℝ) * I))) +
      (∫ ψ in g.ψ₀..(2 * Real.pi - g.ψ₀),
        I * g.r₀ * Complex.exp (ψ * I) * h (g.r₀ * Complex.exp (ψ * I))) -
      (∫ ψ in (0 : ℝ)..g.ψ₀,
        ((-1 : ℝ) : ℂ) * I * g.r₀ * Complex.exp (((-1) * ψ : ℝ) * I) *
          h (g.r₀ * Complex.exp (((-1) * ψ : ℝ) * I))) := by
  let F : ℝ → ℂ := fun ψ => I * g.r₀ * Complex.exp (ψ * I) * h (g.r₀ * Complex.exp (ψ * I))
  have hc_cont : Continuous F := Continuous.mul (by fun_prop) <|
    hh.continuousOn.comp_continuous (by fun_prop) fun ψ => by
      have hnorm : ‖(g.r₀ : ℂ) * Complex.exp (ψ * I)‖ = g.r₀ := by
        simp [abs_of_pos g.hr₀_pos]
      exact ⟨ball_subset_deltaDomain g.hR.le g.hφ.le
          (by rw [mem_ball_zero_iff, hnorm]; exact g.hr₀_lt),
        by rw [mem_singleton_iff, ← norm_eq_zero, hnorm]; exact g.hr₀_pos.ne'⟩
  have hper : Function.Periodic F (2 * Real.pi) := fun ψ => by
    simp only [F, ofReal_add, ofReal_mul, ofReal_ofNat, add_mul, Complex.exp_add,
      Complex.exp_two_pi_mul_I, mul_one]
  have hrew : (∮ z in C(0, g.r₀), h z) = ∫ ψ in (-g.ψ₀)..(2 * Real.pi - g.ψ₀), F ψ := by
    simpa only [neg_add_eq_sub] using
      (show (∮ z in C(0, g.r₀), h z) = ∫ ψ in (0 : ℝ)..(0 + 2 * Real.pi), F ψ by
        simp only [zero_add, circleIntegral, circleMap, deriv_circleMap, smul_eq_mul, F]
        exact intervalIntegral.integral_congr fun _ _ => by ring).trans
      (hper.intervalIntegral_add_eq 0 (-g.ψ₀))
  have hbot : (∫ ψ in (-g.ψ₀)..0, F ψ) = -(∫ ψ in (0 : ℝ)..g.ψ₀,
      ((-1 : ℝ) : ℂ) * I * g.r₀ * Complex.exp (((-1) * ψ : ℝ) * I) *
        h (g.r₀ * Complex.exp (((-1) * ψ : ℝ) * I))) := by
    have hneg := intervalIntegral.integral_comp_neg F (a := 0) (b := g.ψ₀)
    rw [neg_zero] at hneg
    rw [← hneg, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun ψ _ => by
      simp only [F, neg_one_mul, ofReal_neg, ofReal_one]
      ring
  rw [hrew, ← intervalIntegral.integral_add_adjacent_intervals
      (hc_cont.intervalIntegrable (-g.ψ₀) 0) (hc_cont.intervalIntegrable 0 (2 * Real.pi - g.ψ₀)),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc_cont.intervalIntegrable 0 g.ψ₀) (hc_cont.intervalIntegrable g.ψ₀ (2 * Real.pi - g.ψ₀)),
    hbot]
  simp only [F, one_mul, ofReal_one]
  ring

/-- Indented Hankel contour identity: deforms the circle integral `∮ z in C(0, g.r₀), h z` onto the
five-piece Hankel contour (outer arc at radius `g.R₁`, upper and lower rays at angles `±g.θ`, and
upper and lower indentation arcs at radius `ε` around `1`). -/
private lemma circleIntegral_eq_hankelContour (g : HankelContourGeom) {h : ℂ → ℂ} {ε : ℝ}
    (hε : 0 < ε) (hε_lt : ε < g.δ) (hh : DifferentiableOn ℂ h (deltaDomain g.R g.φ \ {0})) :
    (∮ z in C(0, g.r₀), h z) =
      (∫ ψ in g.ψ₀..(2 * Real.pi - g.ψ₀),
        I * g.R₁ * Complex.exp (ψ * I) * h (g.R₁ * Complex.exp (ψ * I))) +
      (∫ t in ε..g.δ, Complex.exp (g.θ * I) * h (1 + t * Complex.exp (g.θ * I))) -
      (∫ t in ε..g.δ, Complex.exp ((-g.θ : ℝ) * I) * h (1 + t * Complex.exp ((-g.θ : ℝ) * I))) -
      (∫ t in g.θ..Real.pi, I * ε * Complex.exp (t * I) * h (1 + ε * Complex.exp (t * I))) -
      (∫ t in (-Real.pi)..(-g.θ),
        I * ε * Complex.exp (t * I) * h (1 + ε * Complex.exp (t * I))) := by
  have harc_top :
      (∫ t in Real.pi..g.θ, ((1 : ℝ) : ℂ) * I * ε * Complex.exp ((1 * t : ℝ) * I) *
        h (1 + ε * Complex.exp ((1 * t : ℝ) * I))) =
      -(∫ t in g.θ..Real.pi, I * ε * Complex.exp (t * I) * h (1 + ε * Complex.exp (t * I))) := by
    rw [intervalIntegral.integral_symm g.θ Real.pi]
    simp only [one_mul, ofReal_one]
  have harc_bot :
      (∫ t in Real.pi..g.θ, (((-1 : ℝ) : ℂ) * I * ε * Complex.exp (((-1) * t : ℝ) * I)) *
        h (1 + ε * Complex.exp (((-1) * t : ℝ) * I))) =
      (∫ t in (-Real.pi)..(-g.θ),
        I * ε * Complex.exp (t * I) * h (1 + ε * Complex.exp (t * I))) := by
    have hneg := intervalIntegral.integral_comp_neg
      (fun t : ℝ => I * ε * Complex.exp (t * I) * h (1 + ε * Complex.exp (t * I)))
      (a := g.θ) (b := Real.pi)
    rw [← hneg, intervalIntegral.integral_symm g.θ Real.pi, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ => by
      simp only [neg_one_mul, ofReal_neg, ofReal_one]
      ring
  rw [circleIntegral_split_symm g hh, polar_rect_integral_identity g hh,
    hankel_half_identity g hε hε_lt (Or.inl rfl) hh,
    hankel_half_identity g hε hε_lt (Or.inr rfl) hh, harc_top, harc_bot]
  simp only [one_mul, neg_one_mul]
  ring

/-- Elementary exponential bound `((1 - 1 / n) ^ (n + 1))⁻¹ ≤ exp 3` for `n ≥ 2`, derived from
`Real.exp_neg_one_le_one_sub_inv_pow`. -/
private lemma inv_one_sub_inv_pow_le_exp_three {n : ℕ} (hn : 2 ≤ n) :
    ((1 - (n : ℝ)⁻¹) ^ (n + 1))⁻¹ ≤ Real.exp 3 := by
  have h1 : Real.exp (-1) ≤ (1 - (n : ℝ)⁻¹) ^ (n - 1) :=
    Real.exp_neg_one_le_one_sub_inv_pow (by rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num)
  have hhalf : (1 / 2 : ℝ) ≤ 1 - (n : ℝ)⁻¹ := by
    have : (n : ℝ)⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by norm_num; exact_mod_cast hn)
    linarith
  have h2 : Real.exp (-2) ≤ (1 - (n : ℝ)⁻¹) ^ 2 := by
    have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
      linarith [Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    calc Real.exp (-2) = (Real.exp 2)⁻¹ := Real.exp_neg 2
      _ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hexp2
      _ = (1 / 2 : ℝ) ^ 2 := by norm_num
      _ ≤ (1 - (n : ℝ)⁻¹) ^ 2 := pow_le_pow_left₀ (by norm_num) hhalf 2
  have h3 : Real.exp (-3) ≤ (1 - (n : ℝ)⁻¹) ^ (n + 1) := by
    rw [show n + 1 = (n - 1) + 2 by omega, pow_add,
      show (-3 : ℝ) = -1 + -2 by norm_num, Real.exp_add]
    exact mul_le_mul h1 h2 (Real.exp_pos _).le (pow_nonneg (by linarith) _)
  simpa only [Real.exp_neg, inv_inv] using inv_anti₀ (Real.exp_pos (-3)) h3

/-- Uniform bound on the upper and lower indentation arcs `|z - 1| = 1 / n` of the Hankel
contour. -/
private lemma hankel_arc_norm_le (g : HankelContourGeom) {f : ℂ → ℂ} {α C η : ℝ} {n : ℕ}
    (hC : 0 ≤ C) (hn : 2 ≤ n) (hε_δ : (n : ℝ)⁻¹ ≤ g.δ) (hε_η : (n : ℝ)⁻¹ < η)
    (hf : ∀ z ∈ deltaDomain g.R g.φ, ‖z - 1‖ < η → ‖f z‖ ≤ C * ‖1 - z‖ ^ (-α))
    (a b : ℝ) (hab : a ≤ b) (hlen : b - a ≤ Real.pi)
    (hangle : ∀ t ∈ Ioc a b, g.θ ≤ |t| ∧ |t| ≤ Real.pi) :
    ‖∫ t in a..b,
        I * ((n : ℝ)⁻¹ : ℂ) * Complex.exp (t * I) *
          (f (1 + ((n : ℝ)⁻¹ : ℂ) * Complex.exp (t * I)) /
            (1 + ((n : ℝ)⁻¹ : ℂ) * Complex.exp (t * I)) ^ (n + 1))‖ ≤
      Real.pi * Real.exp 3 * C * (n : ℝ) ^ (α - 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hε_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
  have hbound : ∀ t ∈ Ι a b,
      ‖I * ((n : ℝ)⁻¹ : ℂ) * Complex.exp (t * I) *
        (f (1 + ((n : ℝ)⁻¹ : ℂ) * Complex.exp (t * I)) /
          (1 + ((n : ℝ)⁻¹ : ℂ) * Complex.exp (t * I)) ^ (n + 1))‖ ≤
        Real.exp 3 * C * (n : ℝ) ^ (α - 1) := by
    intro t ht
    rw [uIoc_of_le hab] at ht
    set z : ℂ := 1 + ((n : ℝ)⁻¹ : ℂ) * Complex.exp (t * I)
    have hε_norm : ‖((n : ℝ)⁻¹ : ℂ)‖ = (n : ℝ)⁻¹ := by
      rw [← Complex.ofReal_inv, Complex.norm_real, Real.norm_of_nonneg hε_pos.le]
    have hz1 : ‖z - 1‖ = (n : ℝ)⁻¹ := by
      simp only [z, add_sub_cancel_left, norm_mul, hε_norm, norm_exp_ofReal_mul_I, mul_one]
    have hz_mem : z ∈ deltaDomain g.R g.φ := by
      set sgn : ℝ := if 0 ≤ t then 1 else -1
      have hsgn : sgn = 1 ∨ sgn = -1 := by by_cases h : 0 ≤ t <;> simp [sgn, h]
      have ht_eq : sgn * |t| = t := by
        by_cases h : 0 ≤ t
        · simp [sgn, h, abs_of_nonneg h]
        · simp [sgn, h, abs_of_neg (not_le.mp h)]
      have hz_eq : z = 1 + (((n : ℝ)⁻¹ : ℝ) : ℂ) * Complex.exp ((sgn * |t| : ℝ) * I) := by
        simp only [z, ht_eq, Complex.ofReal_inv]
      exact (g.wedgeBall_subset_deltaDomain hsgn
        (hz_eq ▸ g.mem_wedgeBall_polar hsgn hε_pos hε_δ (hangle t ht).1 (hangle t ht).2)).1
    have h1z : ‖1 - z‖ = (n : ℝ)⁻¹ := by rw [norm_sub_rev, hz1]
    have hfz : ‖f z‖ ≤ C * (n : ℝ) ^ α := by
      have h := hf z hz_mem (hz1.symm ▸ hε_η)
      rwa [h1z, Real.inv_rpow hn_pos.le, Real.rpow_neg hn_pos.le, inv_inv] at h
    have hz_lo : 1 - (n : ℝ)⁻¹ ≤ ‖z‖ := by
      simpa only [sub_sub_cancel, norm_one, h1z] using norm_sub_norm_le (1 : ℂ) (1 - z)
    have h1sub_pos : (0 : ℝ) < 1 - (n : ℝ)⁻¹ := by
      have : (n : ℝ)⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by norm_num; exact_mod_cast hn)
      linarith
    have hinv_pow : (‖z‖ ^ (n + 1))⁻¹ ≤ Real.exp 3 :=
      (inv_anti₀ (pow_pos h1sub_pos _) (pow_le_pow_left₀ h1sub_pos.le hz_lo _)).trans
        (inv_one_sub_inv_pow_le_exp_three hn)
    simp only [norm_mul, norm_div, Complex.norm_I, one_mul, hε_norm,
      norm_exp_ofReal_mul_I, mul_one, norm_pow]
    rw [div_eq_mul_inv]
    calc (n : ℝ)⁻¹ * (‖f z‖ * (‖z‖ ^ (n + 1))⁻¹)
        ≤ (n : ℝ)⁻¹ * (C * (n : ℝ) ^ α * Real.exp 3) := by gcongr
      _ = Real.exp 3 * C * (n : ℝ) ^ (α - 1) := by
          rw [Real.rpow_sub hn_pos, Real.rpow_one, div_eq_inv_mul]
          ring
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hle
  calc _ ≤ Real.exp 3 * C * (n : ℝ) ^ (α - 1) * (b - a) := hle
    _ ≤ Real.exp 3 * C * (n : ℝ) ^ (α - 1) * Real.pi := by gcongr
    _ = Real.pi * Real.exp 3 * C * (n : ℝ) ^ (α - 1) := by ring

/-- Improper tail integral `∫_{1}^{∞} s ^ (-α) * exp (-c * s) ds` converges for every `α : ℝ` and
`c > 0`. -/
private lemma integrableOn_rpow_mul_exp_neg_Ioi (α : ℝ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun s : ℝ => s ^ (-α) * Real.exp (-c * s)) (Ioi 1) := by
  have hcont : ContinuousOn (fun s : ℝ => s ^ (-α) * Real.exp (-c * s)) (Ici 1) :=
    (continuousOn_id.rpow_const fun s hs =>
      Or.inl (by simp only [id_eq]; linarith [mem_Ici.mp hs])).mul
      (continuousOn_id.const_mul (-c)).rexp
  exact integrable_of_isBigO_exp_neg (half_pos hc) hcont <|
    (isLittleO_exp_mul_rpow_of_lt (-α) (by linarith : -c < -(c / 2))).isBigO.congr_left
      fun _ => mul_comm _ _

/-- Elementary convexity bound `exp ((a / R) * t) ≤ 1 + t * a` for `0 ≤ t`, `0 ≤ a`,
`1 + t * a ≤ R`. -/
private lemma exp_div_mul_le_one_add {t a R : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (hle : 1 + t * a ≤ R) :
    Real.exp (a / R * t) ≤ 1 + t * a := by
  have hu : 0 < 1 + t * a := by positivity
  have h1 : (1 + t * a)⁻¹ ≤ Real.exp (-(t * a / (1 + t * a))) := by
    rw [show (1 + t * a)⁻¹ = -(t * a / (1 + t * a)) + 1 by field_simp [hu.ne']; ring]
    exact Real.add_one_le_exp _
  have h2 : Real.exp (t * a / (1 + t * a)) ≤ 1 + t * a := by
    rw [Real.exp_neg] at h1
    exact (inv_le_inv₀ hu (Real.exp_pos _)).mp h1
  have h3 : a / R * t ≤ t * a / (1 + t * a) := by
    rw [div_mul_eq_mul_div, mul_comm a]
    exact div_le_div_of_nonneg_left (by positivity) hu hle
  exact (Real.exp_le_exp.mpr h3).trans h2

/-- Rescaling identity `∫_{1/n}^δ t^(-α) exp(-c n t) dt = n^(α-1) ∫_1^{n δ} s^(-α) exp(-c s) ds`. -/
private lemma integral_rpow_mul_exp_rescale {α c δ : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hε_lt : (n : ℝ)⁻¹ ≤ δ) :
    (∫ t in (n : ℝ)⁻¹..δ, t ^ (-α) * Real.exp (-c * (n : ℝ) * t)) =
      (n : ℝ) ^ (α - 1) * ∫ s in (1 : ℝ)..((n : ℝ) * δ), s ^ (-α) * Real.exp (-c * s) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun s : ℝ => s ^ (-α) * Real.exp (-c * s)) (a := (n : ℝ)⁻¹) (b := δ) (c := (n : ℝ)) hn_pos.ne'
  rw [mul_inv_cancel₀ hn_pos.ne', smul_eq_mul] at hsub
  have hfun : (∫ t in (n : ℝ)⁻¹..δ, t ^ (-α) * Real.exp (-c * (n : ℝ) * t)) =
      (n : ℝ) ^ α *
        ∫ t in (n : ℝ)⁻¹..δ, ((n : ℝ) * t) ^ (-α) * Real.exp (-c * ((n : ℝ) * t)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hε_lt] at ht
    rw [Real.mul_rpow hn_pos.le ((inv_pos.mpr hn_pos).trans_le ht.1).le, ← mul_assoc,
      ← mul_assoc ((n : ℝ) ^ α), ← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero, one_mul,
      show -c * ((n : ℝ) * t) = -c * (n : ℝ) * t by ring]
  rw [hfun, hsub, ← mul_assoc, Real.rpow_sub hn_pos, Real.rpow_one, div_eq_mul_inv]

/-- Pointwise integrand bound along a Hankel ray `z = 1 + t e^{i (sgn * g.θ)}`. -/
private lemma hankel_ray_integrand_norm_le (g : HankelContourGeom) {f : ℂ → ℂ} {α C η sgn t : ℝ}
    {n : ℕ} (hC : 0 ≤ C) (ht_pos : 0 < t) (ht_δ : t ≤ g.δ) (ht_η : t < η)
    (hsgn : sgn = 1 ∨ sgn = -1)
    (hf : ∀ z ∈ deltaDomain g.R g.φ, ‖z - 1‖ < η → ‖f z‖ ≤ C * ‖1 - z‖ ^ (-α)) :
    ‖Complex.exp ((sgn * g.θ : ℝ) * I) *
      (f (1 + (t : ℂ) * Complex.exp ((sgn * g.θ : ℝ) * I)) /
        (1 + (t : ℂ) * Complex.exp ((sgn * g.θ : ℝ) * I)) ^ (n + 1))‖ ≤
      C * (t ^ (-α) * Real.exp (-(Real.cos g.θ / g.R) * (n : ℝ) * t)) := by
  have hcos_θ : 0 < Real.cos g.θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, g.hφ₀, g.hφθ], g.hθ⟩
  set z : ℂ := 1 + (t : ℂ) * Complex.exp ((sgn * g.θ : ℝ) * I)
  have hz1 : ‖z - 1‖ = t := by
    simp only [z, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le,
      norm_exp_ofReal_mul_I, mul_one]
  have hz_re : z.re = 1 + t * Real.cos g.θ := by
    have hcs : Real.cos (sgn * g.θ) = Real.cos g.θ := by
      rcases hsgn with rfl | rfl <;> simp [Real.cos_neg]
    simp only [z, add_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
      exp_ofReal_mul_I_re, hcs]
  have hz_mem : z ∈ deltaDomain g.R g.φ :=
    (g.wedgeBall_subset_deltaDomain hsgn
      (g.mem_wedgeBall_polar hsgn ht_pos ht_δ le_rfl (by linarith [g.hθ, Real.pi_pos]))).1
  have hfz : ‖f z‖ ≤ C * t ^ (-α) := (norm_sub_rev 1 z ▸ hz1) ▸ hf z hz_mem (hz1.symm ▸ ht_η)
  have hz_norm : ‖z‖ ≤ g.R₁ :=
    g.hP_norm ▸ norm_one_add_ray_le (g.hφ₀.trans g.hφθ) g.hθ hsgn ht_pos.le ht_δ
  have hexp_le := exp_div_mul_le_one_add ht_pos.le hcos_θ.le
    ((hz_re ▸ re_le_norm z).trans (hz_norm.trans g.hR₁R.le))
  have hz_pow : Real.exp (Real.cos g.θ / g.R * (n : ℝ) * t) ≤ ‖z‖ ^ (n + 1) := by
    have h1z : 1 ≤ ‖z‖ := (by linarith [mul_pos ht_pos hcos_θ] : 1 ≤ 1 + t * Real.cos g.θ).trans
      (hz_re ▸ re_le_norm z)
    calc Real.exp (Real.cos g.θ / g.R * (n : ℝ) * t)
        = (Real.exp (Real.cos g.θ / g.R * t)) ^ n := by rw [← Real.exp_natCast_mul]; congr 1; ring
      _ ≤ ‖z‖ ^ n := pow_le_pow_left₀ (Real.exp_pos _).le (hexp_le.trans (hz_re ▸ re_le_norm z)) n
      _ ≤ ‖z‖ ^ (n + 1) := by rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) h1z
  simp only [norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_div, norm_pow]
  calc ‖f z‖ / ‖z‖ ^ (n + 1)
      ≤ (C * t ^ (-α)) / Real.exp (Real.cos g.θ / g.R * (n : ℝ) * t) :=
        div_le_div₀ (by positivity) hfz (Real.exp_pos _) hz_pow
    _ = C * (t ^ (-α) * Real.exp (-(Real.cos g.θ / g.R) * (n : ℝ) * t)) := by
        rw [div_eq_mul_inv, ← Real.exp_neg, mul_assoc,
          show -(Real.cos g.θ / g.R * (n : ℝ) * t) = -(Real.cos g.θ / g.R) * (n : ℝ) * t by ring]

/-- Uniform bound on the upper and lower Hankel rays `z = 1 + t e^{±i g.θ}` for
`t ∈ [1 / n, g.δ]`. -/
private lemma hankel_ray_norm_le (g : HankelContourGeom) {f : ℂ → ℂ} {α C η sgn : ℝ} {n : ℕ}
    (hC : 0 ≤ C) (hn : 1 ≤ n) (hε_lt : (n : ℝ)⁻¹ ≤ g.δ) (hδη : g.δ < η)
    (hsgn : sgn = 1 ∨ sgn = -1)
    (hf : ∀ z ∈ deltaDomain g.R g.φ, ‖z - 1‖ < η → ‖f z‖ ≤ C * ‖1 - z‖ ^ (-α)) :
    ‖∫ t in (n : ℝ)⁻¹..g.δ,
        Complex.exp ((sgn * g.θ : ℝ) * I) *
          (f (1 + (t : ℂ) * Complex.exp ((sgn * g.θ : ℝ) * I)) /
            (1 + (t : ℂ) * Complex.exp ((sgn * g.θ : ℝ) * I)) ^ (n + 1))‖ ≤
      C * (∫ s in Ioi (1 : ℝ), s ^ (-α) * Real.exp (-(Real.cos g.θ / g.R) * s)) *
        (n : ℝ) ^ (α - 1) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hcos_θ : 0 < Real.cos g.θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, g.hφ₀, g.hφθ], g.hθ⟩
  set c : ℝ := Real.cos g.θ / g.R
  have hc : 0 < c := div_pos hcos_θ (zero_lt_one.trans g.hR)
  have hcont_rhs : ContinuousOn (fun t : ℝ => C * (t ^ (-α) * Real.exp (-c * (n : ℝ) * t)))
      (Icc (n : ℝ)⁻¹ g.δ) :=
    continuousOn_const.mul <|
      (continuousOn_id.rpow_const fun t ht =>
        Or.inl (by simp only [id_eq]; exact ((inv_pos.mpr hn_pos).trans_le ht.1).ne')).mul
        (continuousOn_id.const_mul (-c * (n : ℝ))).rexp
  have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le hε_lt
    (Eventually.of_forall fun t ht => hankel_ray_integrand_norm_le g hC
      ((inv_pos.mpr hn_pos).trans ht.1) ht.2 (ht.2.trans_lt hδη) hsgn hf)
    (hcont_rhs.intervalIntegrable_of_Icc (μ := volume) hε_lt)
  have h1_le : (1 : ℝ) ≤ (n : ℝ) * g.δ := by
    simpa only [mul_inv_cancel₀ hn_pos.ne'] using mul_le_mul_of_nonneg_left hε_lt hn_pos.le
  have htail : (∫ s in (1 : ℝ)..((n : ℝ) * g.δ), s ^ (-α) * Real.exp (-c * s)) ≤
      ∫ s in Ioi (1 : ℝ), s ^ (-α) * Real.exp (-c * s) := by
    rw [intervalIntegral.integral_of_le h1_le]
    exact setIntegral_mono_set (integrableOn_rpow_mul_exp_neg_Ioi α hc)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => by
        have hs0 : 0 < s := zero_lt_one.trans hs
        positivity)
      (Eventually.of_forall fun s hs => hs.1)
  calc _ ≤ ∫ t in (n : ℝ)⁻¹..g.δ, C * (t ^ (-α) * Real.exp (-c * (n : ℝ) * t)) := hnorm_le
    _ = C * ∫ t in (n : ℝ)⁻¹..g.δ, t ^ (-α) * Real.exp (-c * (n : ℝ) * t) :=
        intervalIntegral.integral_const_mul _ _
    _ = C * ((n : ℝ) ^ (α - 1) *
          ∫ s in (1 : ℝ)..((n : ℝ) * g.δ), s ^ (-α) * Real.exp (-c * s)) := by
        rw [integral_rpow_mul_exp_rescale hn hε_lt]
    _ ≤ C * ((n : ℝ) ^ (α - 1) * ∫ s in Ioi (1 : ℝ), s ^ (-α) * Real.exp (-c * s)) := by gcongr
    _ = C * (∫ s in Ioi (1 : ℝ), s ^ (-α) * Real.exp (-c * s)) * (n : ℝ) ^ (α - 1) := by ring

/-- Exponential decay `R₁ ^ (-n) = o(n ^ (α - 1))` for `1 < R₁` and any `α : ℝ`. -/
private lemma inv_pow_isLittleO_rpow {R₁ : ℝ} (hR₁ : 1 < R₁) (α : ℝ) :
    (fun n : ℕ => (R₁ ^ n)⁻¹) =o[atTop] fun n : ℕ => (n : ℝ) ^ (α - 1) := by
  refine ((isLittleO_exp_neg_mul_rpow_atTop (Real.log_pos hR₁) (α - 1)).comp_tendsto
    tendsto_natCast_atTop_atTop).congr_left fun n => ?_
  rw [Function.comp_apply, neg_mul, Real.exp_neg, Real.exp_mul,
    Real.exp_log (zero_lt_one.trans hR₁), Real.rpow_natCast]

/-- Cauchy coefficient formula on the circle `|z| = r₀` (`0 < r₀ < 1`) inside `deltaDomain R φ`. -/
private lemma coeff_eq_circleIntegral {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    {R φ r₀ : ℝ} (hR : 1 < R) (hφ : φ < Real.pi / 2) (hr₀ : 0 < r₀) (hr₀1 : r₀ < 1)
    (hf : DifferentiableOn ℂ f (deltaDomain R φ)) (hp : HasFPowerSeriesAt f p 0) (n : ℕ) :
    p.coeff n = (2 * Real.pi * I : ℂ)⁻¹ * ∮ z in C(0, r₀), f z / z ^ (n + 1) := by
  let r : ℝ≥0 := ⟨r₀, hr₀.le⟩
  have hdiff_ball : DifferentiableOn ℂ f (closedBall (0 : ℂ) r) :=
    hf.mono ((closedBall_subset_ball hr₀1).trans (ball_subset_deltaDomain hR.le hφ.le))
  have hpeq : p = cauchyPowerSeries f 0 r :=
    hp.eq_formalMultilinearSeries (hdiff_ball.hasFPowerSeriesOnBall hr₀).hasFPowerSeriesAt
  rw [hpeq, FormalMultilinearSeries.coeff]
  change (cauchyPowerSeries f 0 r n fun _ => 1) = _
  rw [cauchyPowerSeries_apply]
  simp only [smul_eq_mul, sub_zero, one_div, inv_pow, ← mul_assoc]
  congr 2
  funext z
  rw [pow_succ, div_eq_mul_inv, mul_inv]
  ring

/-- Uniform bound on the outer circular arc `|z| = g.R₁`, `ψ ∈ [g.ψ₀, 2π - g.ψ₀]`. -/
private lemma hankel_outer_arc_norm_le (g : HankelContourGeom) {f : ℂ → ℂ} {M : ℝ}
    (hM_nn : 0 ≤ M)
    (hM : ∀ ψ ∈ Icc g.ψ₀ (2 * Real.pi - g.ψ₀), ‖f ((g.R₁ : ℂ) * Complex.exp (ψ * I))‖ ≤ M)
    (n : ℕ) :
    ‖∫ ψ in g.ψ₀..(2 * Real.pi - g.ψ₀),
      I * g.R₁ * Complex.exp (ψ * I) *
        (f (g.R₁ * Complex.exp (ψ * I)) / (g.R₁ * Complex.exp (ψ * I)) ^ (n + 1))‖ ≤
      2 * Real.pi * (M * (g.R₁ ^ n)⁻¹) := by
  have hR₁_pos : 0 < g.R₁ := zero_lt_one.trans g.hR₁
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := g.ψ₀)
    (b := 2 * Real.pi - g.ψ₀) (C := M * (g.R₁ ^ n)⁻¹)
    (f := fun ψ : ℝ => I * g.R₁ * Complex.exp (ψ * I) *
      (f (g.R₁ * Complex.exp (ψ * I)) / (g.R₁ * Complex.exp (ψ * I)) ^ (n + 1))) fun ψ hψ => by
      rw [uIoc_of_le (by linarith [Real.pi_pos, g.hψ₀_lt])] at hψ
      have hfm : ‖f ((g.R₁ : ℂ) * Complex.exp (ψ * I))‖ ≤ M := hM ψ (Ioc_subset_Icc_self hψ)
      simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hR₁_pos.le, norm_exp_ofReal_mul_I, mul_one, norm_div, norm_pow,
        pow_succ]
      have hsimp : g.R₁ * (‖f ((g.R₁ : ℂ) * Complex.exp (ψ * I))‖ / (g.R₁ ^ n * g.R₁)) =
          ‖f ((g.R₁ : ℂ) * Complex.exp (ψ * I))‖ * (g.R₁ ^ n)⁻¹ := by field_simp [hR₁_pos.ne']
      rw [hsimp]
      gcongr
  rw [abs_of_nonneg (by linarith [Real.pi_pos, g.hψ₀_lt])] at hle
  calc _ ≤ M * (g.R₁ ^ n)⁻¹ * (2 * Real.pi - g.ψ₀ - g.ψ₀) := hle
    _ ≤ M * (g.R₁ ^ n)⁻¹ * (2 * Real.pi) := by gcongr; linarith [g.hψ₀_pos]
    _ = 2 * Real.pi * (M * (g.R₁ ^ n)⁻¹) := by ring

/-- Constructs a bundled `HankelContourGeom` from `1 < R`, `0 < φ < θ < π / 2`, and small enough
`δ > 0` (together with tangent-disk radius `a > 0` and inner circle radius `r₀ = 1 - δ`). -/
private noncomputable def hankel_endpoint_geometry {R φ θ δ a : ℝ} (hφ₀ : 0 < φ) (hφθ : φ < θ)
    (hθ : θ < Real.pi / 2) (hδ : 0 < δ) (hδR : 1 + δ < R) (ha : 0 < a) (h2aR : 1 + 2 * a < R)
    (h2a_half : 2 * a ≤ 1 / 2) (hδ_half : δ < 1 / 2)
    (hδ_ball : 3 * δ < 2 * a * min (Real.sin (θ - φ)) (Real.sin φ)) : HankelContourGeom :=
  let P : ℂ := 1 + (δ : ℂ) * Complex.exp (θ * I)
  have hcos_θ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ⟩
  have hsin_θ : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi (hφ₀.trans hφθ) (by linarith [Real.pi_pos])
  have hP_re_eq : P.re = 1 + δ * Real.cos θ := by
    simp only [P, add_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
      exp_ofReal_mul_I_re]
  have hP_im_eq : P.im = δ * Real.sin θ := by
    simp only [P, add_im, one_im, zero_add, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
      exp_ofReal_mul_I_im]
  have hP_im_pos : 0 < P.im := hP_im_eq ▸ mul_pos hδ hsin_θ
  { R := R
    R₁ := ‖P‖
    φ := φ
    θ := θ
    δ := δ
    ψ₀ := Complex.arg P
    r₀ := 1 - δ
    a := a
    hR₁ := (by linarith [mul_pos hδ hcos_θ] : 1 < 1 + δ * Real.cos θ).trans_le
      (hP_re_eq ▸ re_le_norm P)
    hR₁R := by
      calc ‖P‖ ≤ ‖(1 : ℂ)‖ + ‖(δ : ℂ) * Complex.exp (θ * I)‖ := norm_add_le _ _
        _ = 1 + δ := by
            rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le,
              norm_exp_ofReal_mul_I, mul_one]
        _ < R := hδR
    hφ₀ := hφ₀
    hφθ := hφθ
    hθ := hθ
    hδ := hδ
    hδR := hδR
    hψ₀_pos := lt_of_le_of_ne (arg_nonneg_iff.mpr hP_im_pos.le)
      (fun h => hP_im_pos.ne' (arg_eq_zero_iff.mp h.symm).2)
    hψ₀_lt := arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith [hP_re_eq, mul_pos hδ hcos_θ]))
    hP_re := hP_re_eq ▸ norm_mul_cos_arg P
    hP_im := hP_im_eq ▸ norm_mul_sin_arg P
    ha := ha
    h2aR := h2aR
    h2a_half := h2a_half
    hr₀ := rfl
    hδ_half := hδ_half
    hδ_ball := hδ_ball }

/-- The outer circular arc `|z| = g.R₁`, `ψ ∈ [g.ψ₀, 2π - g.ψ₀]` lies inside
`deltaDomain g.R g.φ`. -/
private lemma HankelContourGeom.outer_arc_subset_deltaDomain (g : HankelContourGeom) :
    (fun ψ : ℝ => (g.R₁ : ℂ) * Complex.exp (ψ * I)) '' Icc g.ψ₀ (2 * Real.pi - g.ψ₀) ⊆
      deltaDomain g.R g.φ := by
  rintro _ ⟨ψ, hψ, rfl⟩
  have hmem := (polar_rect_subset_deltaDomain g (w := (Real.log g.R₁ : ℂ) + (ψ : ℂ) * I)
    (by simp) (by simpa using hψ)).1
  rwa [exp_log_add_mul_I (zero_lt_one.trans g.hR₁)] at hmem

/-- Five-term triangle inequality `‖a + b - c - d - e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖`. -/
private lemma norm_add_sub_sub_sub_le (a b c d e : ℂ) :
    ‖a + b - c - d - e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ :=
  calc ‖a + b - c - d - e‖
      ≤ ‖a + b - c - d‖ + ‖e‖ := norm_sub_le _ _
    _ ≤ ‖a + b - c‖ + ‖d‖ + ‖e‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ ‖a + b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by gcongr; exact norm_add_le _ _

/-- Deterministic per-`n` Hankel contour estimate bounding `‖p.coeff n‖` by the sum of the
exponentially decaying outer-arc term and the universal algebraic-scale Hankel constant. -/
private lemma hankel_contour_coeff_bound (g : HankelContourGeom)
    {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ} {α C η M : ℝ} {n : ℕ}
    (hδη : g.δ < η) (hC : 0 ≤ C) (hM_nn : 0 ≤ M) (hn2 : 2 ≤ n) (hε_δ : (n : ℝ)⁻¹ < g.δ)
    (hf : DifferentiableOn ℂ f (deltaDomain g.R g.φ)) (hp : HasFPowerSeriesAt f p 0)
    (hbound : ∀ z ∈ deltaDomain g.R g.φ, ‖z - 1‖ < η → ‖f z‖ ≤ C * ‖1 - z‖ ^ (-α))
    (hM : ∀ ψ ∈ Icc g.ψ₀ (2 * Real.pi - g.ψ₀), ‖f ((g.R₁ : ℂ) * Complex.exp (ψ * I))‖ ≤ M) :
    ‖p.coeff n‖ ≤ M * (g.R₁ ^ n)⁻¹ +
      ((2 * Real.pi)⁻¹ * (2 * (Real.pi * Real.exp 3) +
        2 * ∫ s in Ioi (1 : ℝ), s ^ (-α) * Real.exp (-(Real.cos g.θ / g.R) * s))) *
        C * (n : ℝ) ^ (α - 1) := by
  set I_tail : ℝ := ∫ s in Ioi (1 : ℝ), s ^ (-α) * Real.exp (-(Real.cos g.θ / g.R) * s)
  have hε_pos : 0 < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hh_diff : DifferentiableOn ℂ (fun z : ℂ => f z / z ^ (n + 1)) (deltaDomain g.R g.φ \ {0}) :=
    (hf.mono Set.sdiff_subset).div (differentiableOn_id.pow _) fun z hz => pow_ne_zero _ hz.2
  have hI_outer := hankel_outer_arc_norm_le g hM_nn hM n
  have hI_ray_pos := hankel_ray_norm_le g hC (by omega) hε_δ.le hδη (Or.inl rfl) hbound
  have hI_ray_neg := hankel_ray_norm_le g hC (by omega) hε_δ.le hδη (Or.inr rfl) hbound
  simp only [one_mul, neg_one_mul] at hI_ray_pos hI_ray_neg
  have harc := hankel_arc_norm_le g hC hn2 hε_δ.le (hε_δ.trans hδη) hbound
  have hI_arc_pos := harc g.θ Real.pi (by linarith [Real.pi_pos, g.hθ]) (by linarith [g.hφ₀, g.hφθ])
    fun t ht => ⟨(le_abs_self t).trans' ht.1.le,
      by rw [abs_of_pos ((g.hφ₀.trans g.hφθ).trans ht.1)]; exact ht.2⟩
  have hI_arc_neg := harc (-Real.pi) (-g.θ) (by linarith [Real.pi_pos, g.hθ])
    (by linarith [g.hφ₀, g.hφθ]) fun t ht => by
      rw [abs_of_neg (ht.2.trans_lt (neg_lt_zero.mpr (g.hφ₀.trans g.hφθ)))]
      exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [coeff_eq_circleIntegral g.hR g.hφ g.hr₀_pos g.hr₀_lt hf hp n, norm_mul,
    show ‖(2 * Real.pi * I : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ by simp [norm_inv, abs_of_pos Real.pi_pos],
    circleIntegral_eq_hankelContour g hε_pos hε_δ hh_diff]
  simp only [Complex.ofReal_inv]
  calc _ ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * (M * (g.R₁ ^ n)⁻¹) +
        2 * (C * I_tail * (n : ℝ) ^ (α - 1)) +
        2 * (Real.pi * Real.exp 3 * C * (n : ℝ) ^ (α - 1))) :=
      mul_le_mul_of_nonneg_left ((norm_add_sub_sub_sub_le _ _ _ _ _).trans
        (by linarith [hI_outer, hI_ray_pos, hI_ray_neg, hI_arc_pos, hI_arc_neg])) (by positivity)
    _ = _ := by
      field_simp [Real.pi_pos.ne']
      ring

/-- Master Flajolet–Odlyzko Hankel-contour bound: for fixed `1 < R`, `0 < φ < π / 2`, and `α : ℝ`,
there is a universal constant `K₀ > 0` (independent of `f`, `C`, and `η`) such that any function
holomorphic on `deltaDomain R φ` satisfying `‖f z‖ ≤ C * ‖1 - z‖ ^ (-α)` on
`deltaDomain R φ ∩ ball 1 η` satisfies `‖p.coeff n‖ ≤ (K₀ * C + δ') * n ^ (α - 1)` eventually for
every `δ' > 0`. -/
private lemma singularity_transfer_master {R φ α : ℝ} (hR : 1 < R) (hφ₀ : 0 < φ)
    (hφ : φ < Real.pi / 2) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ} {C η δ' : ℝ},
      0 ≤ C → 0 < η → 0 < δ' →
      DifferentiableOn ℂ f (deltaDomain R φ) →
      HasFPowerSeriesAt f p 0 →
      (∀ z ∈ deltaDomain R φ, ‖z - 1‖ < η → ‖f z‖ ≤ C * ‖1 - z‖ ^ (-α)) →
      ∀ᶠ n : ℕ in atTop, ‖p.coeff n‖ ≤ (K₀ * C + δ') * (n : ℝ) ^ (α - 1) := by
  set θ : ℝ := (φ + Real.pi / 2) / 2 with hθ_def
  have hφθ : φ < θ := by linarith
  have hθ : θ < Real.pi / 2 := by linarith
  set I_tail : ℝ := ∫ s in Ioi (1 : ℝ), s ^ (-α) * Real.exp (-(Real.cos θ / R) * s)
  have hItail_nn : 0 ≤ I_tail := setIntegral_nonneg measurableSet_Ioi fun s hs => by
    have : 0 < s := zero_lt_one.trans (mem_Ioi.mp hs)
    positivity
  set K₀ : ℝ := (2 * Real.pi)⁻¹ * (2 * (Real.pi * Real.exp 3) + 2 * I_tail)
  refine ⟨K₀, by positivity, fun {f p C η δ'} hC hη hδ' hf hp hbound => ?_⟩
  set a : ℝ := min ((R - 1) / 4) (1 / 4)
  have ha : 0 < a := lt_min (by linarith) (by norm_num)
  set m : ℝ := min (Real.sin (θ - φ)) (Real.sin φ)
  have hm : 0 < m := lt_min (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos]))
    (Real.sin_pos_of_pos_of_lt_pi hφ₀ (by linarith [Real.pi_pos]))
  set δ : ℝ := min (min (η / 2) ((R - 1) / 2)) (min (1 / 4) (a * m / 4))
  have hδ : 0 < δ :=
    lt_min (lt_min (half_pos hη) (by linarith)) (lt_min (by norm_num) (by positivity))
  have hδη : δ < η := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hη)
  have hδR : 1 + δ < R := by
    have : δ ≤ (R - 1) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hδ_half : δ < 1 / 2 := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by norm_num)
  have hδ_ball : 3 * δ < 2 * a * m := by
    have : δ ≤ a * m / 4 := (min_le_right _ _).trans (min_le_right _ _)
    linarith [mul_pos ha hm]
  let g := hankel_endpoint_geometry (R := R) hφ₀ hφθ hθ hδ hδR ha
    (by linarith [min_le_left ((R - 1) / 4) (1 / 4)])
    (by linarith [min_le_right ((R - 1) / 4) (1 / 4)]) hδ_half hδ_ball
  obtain ⟨M, hM⟩ := (isCompact_Icc.image (by fun_prop :
      Continuous fun ψ : ℝ => (g.R₁ : ℂ) * Complex.exp (ψ * I))).exists_bound_of_continuousOn
    (hf.continuousOn.mono g.outer_arc_subset_deltaDomain)
  have hR₁_pos : 0 < g.R₁ := zero_lt_one.trans g.hR₁
  have houter_small : ∀ᶠ n : ℕ in atTop, max M 0 * (g.R₁ ^ n)⁻¹ ≤ δ' * (n : ℝ) ^ (α - 1) := by
    filter_upwards [((inv_pow_isLittleO_rpow g.hR₁ α).const_mul_left (max M 0)).bound hδ',
      eventually_ge_atTop 1] with n hn h1
    have hpos : 0 < (n : ℝ) ^ (α - 1) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _
    have hnn : 0 ≤ max M 0 * (g.R₁ ^ n)⁻¹ := mul_nonneg (le_max_right _ _) (by positivity)
    simpa only [Real.norm_of_nonneg hnn, Real.norm_of_nonneg hpos.le] using hn
  have hN : ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ (n : ℝ)⁻¹ < δ :=
    (eventually_ge_atTop 2).and
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds hδ))
  filter_upwards [hN, houter_small] with n ⟨hn2, hε_δ⟩ houter_n
  have hstep : ‖p.coeff n‖ ≤ max M 0 * (g.R₁ ^ n)⁻¹ + K₀ * C * (n : ℝ) ^ (α - 1) :=
    hankel_contour_coeff_bound g hδη hC (le_max_right _ _) hn2 hε_δ hf hp hbound
      fun ψ hψ => (hM _ ⟨ψ, hψ, rfl⟩).trans (le_max_left _ _)
  exact hstep.trans (by linarith)

end HankelContour

section Transfer

/-- Any `Δ`-domain `deltaDomain R φ` with `φ < π / 2` contains a positive-angle sub-domain
`deltaDomain R φ₁` with `0 < φ₁ < π / 2`. -/
private lemma exists_pos_sub_deltaDomain (R : ℝ) {φ : ℝ} (hφ : φ < Real.pi / 2) :
    ∃ φ₁ : ℝ, 0 < φ₁ ∧ φ₁ < Real.pi / 2 ∧ deltaDomain R φ₁ ⊆ deltaDomain R φ :=
  ⟨max φ (Real.pi / 4), lt_max_of_lt_right (by positivity), max_lt hφ (by linarith [Real.pi_pos]),
    deltaDomain_mono le_rfl (le_max_left _ _)⟩

/-- **Flajolet–Odlyzko Big-`O` Transfer Theorem**
(`[FlajoletSedgewick2009, Section VI.3, Theorem VI.3 (i), p. 390]`, algebraic scale `β = 0`):
if `f` is holomorphic on `deltaDomain R φ` (`1 < R`, `φ < π / 2`) with Taylor series `p` at `0`,
and `f z = O(‖1 - z‖ ^ (-α))` as `z → 1` within `deltaDomain R φ`, then
`p.coeff n = O(n ^ (α - 1))` as `n → ∞`. -/
theorem singularity_transfer_isBigO {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    {R φ α : ℝ} (hR : 1 < R) (hφ : φ < Real.pi / 2)
    (hf : DifferentiableOn ℂ f (deltaDomain R φ))
    (hp : HasFPowerSeriesAt f p 0)
    (hO : f =O[nhdsWithin 1 (deltaDomain R φ)] fun z : ℂ => ‖1 - z‖ ^ (-α)) :
    (fun n : ℕ => p.coeff n) =O[atTop] fun n : ℕ => (n : ℝ) ^ (α - 1) := by
  obtain ⟨φ₁, hφ₁₀, hφ₁, hsub⟩ := exists_pos_sub_deltaDomain R hφ
  obtain ⟨K₀, _, hmaster⟩ := singularity_transfer_master (α := α) hR hφ₁₀ hφ₁
  obtain ⟨C, hCev⟩ := hO.bound
  set C' : ℝ := max C 0
  have hC' : 0 ≤ C' := le_max_right _ _
  have hball : ∃ η > 0, ∀ z ∈ deltaDomain R φ₁, ‖z - 1‖ < η → ‖f z‖ ≤ C' * ‖1 - z‖ ^ (-α) := by
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hCev
    obtain ⟨η, hη, hη_le⟩ := hCev
    refine ⟨η, hη, fun z hz hdist => ?_⟩
    have h1 := hη_le (dist_eq_norm z 1 ▸ hdist) (hsub hz)
    have hrpow_nn : 0 ≤ ‖1 - z‖ ^ (-α) := Real.rpow_nonneg (norm_nonneg _) _
    rw [Real.norm_of_nonneg hrpow_nn] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hrpow_nn)
  obtain ⟨η, hη, hbound⟩ := hball
  refine Asymptotics.IsBigO.of_bound (K₀ * C' + 1) ?_
  filter_upwards [hmaster hC' hη one_pos (hf.mono hsub) hp hbound, eventually_ge_atTop 1]
    with n hn h1
  rwa [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]

/-- **Flajolet–Odlyzko Little-`o` Transfer Theorem**
(`[FlajoletSedgewick2009, Section VI.3, Theorem VI.3 (ii), p. 390]`, algebraic scale `β = 0`):
if `f` is holomorphic on `deltaDomain R φ` (`1 < R`, `φ < π / 2`) with Taylor series `p` at `0`,
and `f z = o(‖1 - z‖ ^ (-α))` as `z → 1` within `deltaDomain R φ`, then
`p.coeff n = o(n ^ (α - 1))` as `n → ∞`. -/
theorem singularity_transfer_isLittleO {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    {R φ α : ℝ} (hR : 1 < R) (hφ : φ < Real.pi / 2)
    (hf : DifferentiableOn ℂ f (deltaDomain R φ))
    (hp : HasFPowerSeriesAt f p 0)
    (ho : f =o[nhdsWithin 1 (deltaDomain R φ)] fun z : ℂ => ‖1 - z‖ ^ (-α)) :
    (fun n : ℕ => p.coeff n) =o[atTop] fun n : ℕ => (n : ℝ) ^ (α - 1) := by
  obtain ⟨φ₁, hφ₁₀, hφ₁, hsub⟩ := exists_pos_sub_deltaDomain R hφ
  obtain ⟨K₀, hK₀, hmaster⟩ := singularity_transfer_master (α := α) hR hφ₁₀ hφ₁
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  set C : ℝ := ε / (2 * K₀)
  have hC : 0 < C := by positivity
  have hCev := ho.bound hC
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hCev
  obtain ⟨η, hη, hη_le⟩ := hCev
  have hbound : ∀ z ∈ deltaDomain R φ₁, ‖z - 1‖ < η → ‖f z‖ ≤ C * ‖1 - z‖ ^ (-α) := by
    intro z hz hdist
    have h1 := hη_le (dist_eq_norm z 1 ▸ hdist) (hsub hz)
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] at h1
  filter_upwards [hmaster hC.le hη (half_pos hε) (hf.mono hsub) hp hbound] with n hn
  have hKeq : K₀ * C + ε / 2 = ε := by simp only [C]; field_simp [hK₀.ne']; ring
  rw [hKeq] at hn
  rwa [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]

/-- Real-exponent magnitude comparison `n ^ (α.re - 1) = O(c * (n ^ (α - 1) / Γ(α)))`. -/
private lemma rpow_re_isBigO_standardScale {c α : ℂ} (hc : c ≠ 0) (hα : ∀ k : ℕ, α ≠ -(k : ℂ)) :
    (fun n : ℕ => (n : ℝ) ^ (α.re - 1)) =O[atTop]
      fun n : ℕ => c * ((n : ℂ) ^ (α - 1) / Complex.Gamma α) := by
  refine Asymptotics.IsBigO.of_bound (‖Complex.Gamma α‖ / ‖c‖) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnorm_pow : ‖(n : ℂ) ^ (α - 1)‖ = (n : ℝ) ^ (α.re - 1) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, sub_re, one_re]
  rw [norm_mul, norm_div, hnorm_pow, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hΓ_pos : 0 < ‖Complex.Gamma α‖ := norm_pos_iff.mpr (Complex.Gamma_ne_zero hα)
  field_simp [hc_pos.ne', hΓ_pos.ne']
  exact le_rfl

/-- Taylor coefficient of the scaled difference `f (ρ * w) - c * (1 - w) ^ (-α)`. -/
private lemma scaled_sub_series_coeff (p : FormalMultilinearSeries ℂ ℂ ℂ) (ρ c α : ℂ) (n : ℕ) :
    (p.compContinuousLinearMap (ρ • (1 : ℂ →L[ℂ] ℂ)) -
      c • FormalMultilinearSeries.ofScalars ℂ (fun m => Ring.choose (α + m - 1) m)).coeff n =
      p.coeff n * ρ ^ n - c * Ring.choose (α + n - 1) n := by
  have h1 : (p.compContinuousLinearMap (ρ • (1 : ℂ →L[ℂ] ℂ))).coeff n = p.coeff n * ρ ^ n := by
    simp only [FormalMultilinearSeries.coeff,
      FormalMultilinearSeries.compContinuousLinearMap_apply]
    have harg : (⇑(ρ • (1 : ℂ →L[ℂ] ℂ)) ∘ (1 : Fin n → ℂ)) = fun _ : Fin n => ρ • (1 : ℂ) := by
      ext i; simp
    rw [harg, (p n).map_smul_univ (fun _ : Fin n => ρ) (fun _ : Fin n => (1 : ℂ))]
    simp only [smul_eq_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
    rfl
  have h2 : (c • FormalMultilinearSeries.ofScalars ℂ
      fun m => Ring.choose (α + m - 1) m).coeff n = c * Ring.choose (α + n - 1) n := by
    change c * (FormalMultilinearSeries.ofScalars ℂ (fun m => Ring.choose (α + m - 1) m) n
      fun _ => 1) = _
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, one_pow, mul_one]
  change (p.compContinuousLinearMap (ρ • (1 : ℂ →L[ℂ] ℂ))).coeff n -
    (c • FormalMultilinearSeries.ofScalars ℂ fun m => Ring.choose (α + m - 1) m).coeff n = _
  rw [h1, h2]

/-- Power series at `0` for the scaled remainder `w ↦ f (ρ * w) - c * (1 - w) ^ (-α)`. -/
private lemma hasFPowerSeriesAt_scaled_sub {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) (ρ c α : ℂ) :
    HasFPowerSeriesAt (fun w => f (ρ * w) - c * (1 - w) ^ (-α))
      (p.compContinuousLinearMap (ρ • (1 : ℂ →L[ℂ] ℂ)) -
        c • FormalMultilinearSeries.ofScalars ℂ (fun n => Ring.choose (α + n - 1) n)) 0 := by
  let u : ℂ →L[ℂ] ℂ := ρ • 1
  have hp1 : HasFPowerSeriesAt (fun w => f (ρ * w)) (p.compContinuousLinearMap u) 0 := by
    have hp0 : HasFPowerSeriesAt f p (u 0) := by rwa [map_zero]
    convert hp0.compContinuousLinearMap (u := u) (x := (0 : ℂ)) using 1
    ext w
    simp [u]
  have hp2 : HasFPowerSeriesAt (fun w => c * (1 - w) ^ (-α))
      (c • FormalMultilinearSeries.ofScalars ℂ fun n => Ring.choose (α + n - 1) n) 0 := by
    have h :=
      (hasFPowerSeriesOnBall_one_sub_div_neg_cpow α one_ne_zero).hasFPowerSeriesAt.const_smul
        (c := c)
    convert h using 1 <;> ext <;> simp
  exact hp1.sub hp2

/-- Identity-principle reduction for the `c = 0` case of `singularity_transfer_isEquivalent`:
a holomorphic function on `(ρ * ·) '' deltaDomain R φ` that vanishes eventually near `ρ`
within that domain has identically zero power series at `0`. -/
private lemma series_eq_zero_of_eventuallyEq_zero_scaled_deltaDomain
    {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ} {R φ : ℝ} {ρ : ℂ}
    (hR : 1 < R) (hφ : φ < Real.pi / 2) (hρ : ρ ≠ 0)
    (hf : DifferentiableOn ℂ f ((ρ * ·) '' deltaDomain R φ))
    (hp : HasFPowerSeriesAt f p 0)
    (hf0 : f =ᶠ[nhdsWithin ρ ((ρ * ·) '' deltaDomain R φ)] 0) : p = 0 := by
  have hρ_pos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ
  have hU_sub : ball (0 : ℂ) ‖ρ‖ ⊆ (ρ * ·) '' deltaDomain R φ := fun z hz => by
    refine ⟨ρ⁻¹ * z, ball_subset_deltaDomain hR.le hφ.le ?_, mul_inv_cancel_left₀ hρ z⟩
    rw [mem_ball_zero_iff, norm_mul, norm_inv, inv_mul_lt_iff₀ hρ_pos, mul_one]
    exact mem_ball_zero_iff.mp hz
  obtain ⟨δ, hδ, hδ_eq⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hf0)
  set t : ℝ := min (1 / 2) (δ / (2 * ‖ρ‖))
  have ht₀ : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  set z₀ : ℂ := ((1 - t : ℝ) : ℂ) * ρ
  have hz₀U : z₀ ∈ ball (0 : ℂ) ‖ρ‖ := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    nlinarith
  have hz₀_ball : z₀ ∈ ball ρ δ := by
    rw [mem_ball, dist_eq_norm, show z₀ - ρ = (-(t : ℂ)) * ρ by simp only [z₀]; push_cast; ring,
      norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht₀.le]
    have htδ : t * ‖ρ‖ ≤ δ / 2 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hρ_pos.le).trans_eq
        (by field_simp [hρ_pos.ne'])
    linarith
  have hfz₀ : f =ᶠ[𝓝 z₀] 0 :=
    eventually_of_mem ((isOpen_ball.inter isOpen_ball).mem_nhds ⟨hz₀U, hz₀_ball⟩)
      fun z ⟨hzU, hzb⟩ => hδ_eq hzb (hU_sub hzU)
  have hEqU : EqOn f 0 (ball (0 : ℂ) ‖ρ‖) :=
    ((Complex.analyticOnNhd_iff_differentiableOn isOpen_ball).mpr
      (hf.mono hU_sub)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball _ _).isPreconnected hz₀U hfz₀
  exact hp.eq_zero_of_eventually
    (eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hρ_pos)) hEqU)

/-- **Flajolet–Odlyzko Dominant-Singularity Transfer Theorem**
(`[FlajoletSedgewick2009, Section VI.3, Corollary VI.1, p. 392]` and
`[FlajoletSedgewick2009, Section VI.4, Theorem VI.4, p. 393]`,
single algebraic singularity with `o`-remainder):
if `f` is holomorphic on the scaled `Δ`-domain `(ρ * ·) '' deltaDomain R φ` (`1 < R`,
`φ < π / 2`, `ρ ≠ 0`) with Taylor series `p` at `0`, and `f z ~ c * (1 - z / ρ) ^ (-α)` as
`z → ρ` within `(ρ * ·) '' deltaDomain R φ` with `α ∉ {0, -1, -2, …}` (for any `c ∈ ℂ`), then
`p.coeff n ~ c * ρ⁻¹ ^ n * ((n : ℂ) ^ (α - 1) / Complex.Gamma α)` as `n → ∞`. -/
theorem singularity_transfer_isEquivalent {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    {R φ : ℝ} {ρ c α : ℂ} (hR : 1 < R) (hφ : φ < Real.pi / 2)
    (hρ : ρ ≠ 0) (hα : ∀ k : ℕ, α ≠ -(k : ℂ))
    (hf : DifferentiableOn ℂ f ((ρ * ·) '' deltaDomain R φ))
    (hp : HasFPowerSeriesAt f p 0)
    (hasymp : f ~[nhdsWithin ρ ((ρ * ·) '' deltaDomain R φ)]
      fun z => c * (1 - z / ρ) ^ (-α)) :
    (fun n : ℕ => p.coeff n) ~[atTop]
      fun n : ℕ => c * ρ⁻¹ ^ n * ((n : ℂ) ^ (α - 1) / Complex.Gamma α) := by
  by_cases hc : c = 0
  · subst hc
    have hasymp0 : f ~[nhdsWithin ρ ((ρ * ·) '' deltaDomain R φ)] 0 := by
      convert hasymp using 1; ext; simp
    have hp0 := series_eq_zero_of_eventuallyEq_zero_scaled_deltaDomain hR hφ hρ hf hp
      (Asymptotics.isEquivalent_zero_iff_eventually_zero.mp hasymp0)
    have hcoeff : ∀ n : ℕ, p.coeff n = 0 := fun n => by rw [hp0]; rfl
    simp only [hcoeff, zero_mul]
    exact Asymptotics.IsEquivalent.refl
  obtain ⟨φ₁, hφ₁₀, hφ₁, hsub⟩ := exists_pos_sub_deltaDomain R hφ
  let g : ℂ → ℂ := fun w => f (ρ * w) - c * (1 - w) ^ (-α)
  have hg_diff : DifferentiableOn ℂ g (deltaDomain R φ₁) :=
    (hf.comp (differentiableOn_id.const_mul ρ) fun w hw => ⟨w, hsub hw, rfl⟩).sub
      ((differentiableOn_one_sub_cpow_deltaDomain hφ₁₀.le (-α)).const_mul c)
  let q : FormalMultilinearSeries ℂ ℂ ℂ :=
    p.compContinuousLinearMap (ρ • (1 : ℂ →L[ℂ] ℂ)) -
      c • FormalMultilinearSeries.ofScalars ℂ (fun n => Ring.choose (α + n - 1) n)
  have htend : Tendsto (fun w : ℂ => ρ * w) (nhdsWithin 1 (deltaDomain R φ₁))
      (nhdsWithin ρ ((ρ * ·) '' deltaDomain R φ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa only [mul_one] using
          ((continuous_const_mul ρ).continuousAt (x := (1 : ℂ))).tendsto.mono_left
            nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun w hw => ⟨w, hsub hw, rfl⟩⟩
  have hg_o1 : g =o[nhdsWithin 1 (deltaDomain R φ₁)] fun w : ℂ => c * (1 - w) ^ (-α) :=
    (hasymp.isLittleO.comp_tendsto htend).congr'
      (Eventually.of_forall fun w => by
        simp only [Function.comp_apply, Pi.sub_apply, g, mul_div_cancel_left₀ _ hρ])
      (Eventually.of_forall fun w => by simp only [Function.comp_apply, mul_div_cancel_left₀ _ hρ])
  have hcpow_O : (fun w : ℂ => c * (1 - w) ^ (-α)) =O[nhdsWithin 1 (deltaDomain R φ₁)]
      fun w : ℂ => ‖1 - w‖ ^ (-α.re) :=
    (Complex.isBigO_cpow_rpow (f := fun w : ℂ => 1 - w) (g := fun _ => -α)
      isBoundedUnder_const).const_mul_left c
  have hq_o : (fun n : ℕ => q.coeff n) =o[atTop] fun n : ℕ => (n : ℝ) ^ (α.re - 1) :=
    singularity_transfer_isLittleO hR hφ₁ hg_diff (hasFPowerSeriesAt_scaled_sub hp ρ c α)
      (hg_o1.trans_isBigO hcpow_O)
  have hdiff_o : (fun n : ℕ => p.coeff n * ρ ^ n - c * Ring.choose (α + n - 1) n) =o[atTop]
      fun n : ℕ => c * ((n : ℂ) ^ (α - 1) / Complex.Gamma α) := by
    simpa only [q, scaled_sub_series_coeff] using
      hq_o.trans_isBigO (rpow_re_isBigO_standardScale hc hα)
  have hmain_eq : (fun n : ℕ => p.coeff n * ρ ^ n) ~[atTop]
      fun n : ℕ => c * ((n : ℂ) ^ (α - 1) / Complex.Gamma α) := by
    have h1 : (fun n : ℕ => c * Ring.choose (α + n - 1) n -
        c * ((n : ℂ) ^ (α - 1) / Complex.Gamma α)) =o[atTop]
        fun n : ℕ => c * ((n : ℂ) ^ (α - 1) / Complex.Gamma α) :=
      (Asymptotics.IsEquivalent.refl.mul (standardScale_isEquivalent hα)).isLittleO
    refine (hdiff_o.add h1).congr_left fun n => ?_
    simp only [Pi.sub_apply]; ring
  refine (hmain_eq.mul (Asymptotics.IsEquivalent.refl (u := fun n : ℕ => ρ⁻¹ ^ n))).congr'
    (Eventually.of_forall fun n => ?_)
    (Eventually.of_forall fun n => by simp only [Pi.mul_apply]; ring)
  simp only [Pi.sub_apply, Pi.mul_apply]
  rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hρ, one_pow, mul_one]
  ring

end Transfer

end Cslib.Combinatorics.Analytic
