/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.StableInfluence
public import CslibFrontier.Foundations.Probability.Gaussian.QuadrantFourthDeriv
import CslibFrontier.Foundations.BooleanAnalysis.Hypercontractivity
import CslibFrontier.Foundations.BooleanAnalysis.Variance
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.Variance
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Direct discrete proof of Majority is Stablest with polynomial influence dependence

This module proves **original** direct discrete **Two-Function Borell** and
**Majority is Stablest** theorems on the Boolean hypercube `ι → Bool` for all correlations
`ρ ∈ (-1, 1) \ {0}`, eliminating both the Gaussian invariance principle and the exponential-in-`1/ε`
(logarithmic-in-`τ`) smoothing loss of [MosselODonnellOleszkiewicz2010] and [ODonnell2014, §11.7].

## Proof mechanism

Given `f, g : (ι → Bool) → [0, 1]` and `ρ ∈ (0, 1)`, regularize to
`f_η = (1 - 2η) f + η ∈ [η, 1 - η]` and `g_η = (1 - 2η) g + η ∈ [η, 1 - η]` for `η ∈ (0, 1 / 8]`,
and peel coordinates one at a time via the Doob martingale averages
`f₀(x') = (f(false :: x') + f(true :: x')) / 2` and `d₀(x') = (f(false :: x') - f(true :: x')) / 2`.
Each peeling step contributes the correlated expectation of the 2-point discrete Borell defect
`Δ_ρ(f₀, g₀; d₀, e₀)` (`ProbabilityTheory.twoPointBorellDefect`), whose variance decomposes
orthogonally as `Var[f] = Var[f₀] + 𝔼[d₀²]` with `𝔼[d₀²] = Inf_0[f]` and
`Inf_j[f₀] ≤ Inf_{j+1}[f]`.

Applying the mixed-exponent pointwise bounds of
`CslibFrontier.Foundations.Probability.Gaussian.QuadrantFourthDeriv`
(`twoPointBorellDefect_le_mixed_rpow` at `p_* = 2 / (1 + ρ)`, or
`twoPointBorellDefect_le_mixed_zeroKappa` at `θ₁ = (1 - ρ²) / (3 (1 + ρ²))`) lets the
**Weak Two-Function Hypercontractivity Theorem**
(`Cslib.BitString.expect_mul_noiseOp_le_lpNorm_mul_lpNorm`) consume the correlation `ρ` directly on
the discrete cube, collapsing the `L^{1 + ρ}` norm of `|d₀|^{p_*}` identically to
`(𝔼[d₀²])^{1/(1+ρ)}`.
Optimizing `η ∈ (0, 1 / 8]` yields explicit polynomial dependence `O_ρ(τ^{(1 - ρ)/(6 - 2ρ)})` with
polynomial `(1 - ρ)^{-1/4}` prefactor as `ρ → 1⁻` (Theorem 1), a vanishing `O(ρ^{3/8})` prefactor
as `ρ → 0⁺` (Theorem 2), the matching negative-correlation MAX-CUT lower bounds (Corollary 3), and
explicit polynomial `τ(ρ, ε) = poly_ρ(ε)` for `(1 - δ)`-stable influences (Corollary 4).

## Main definitions

* `Cslib.BitString.discreteMajorityIsStablestDelta`,
  `Cslib.BitString.discreteMajorityIsStablestTau`: explicit positive parameters `δ` and polynomial
  `τ = Θ_ρ(ε^{(6 - 2ρ)/(1 - ρ)})` for noisy-influence Majority is Stablest on `0 < ρ < 1`, `ε > 0`.

## Main results

* `Cslib.BitString.discreteTwoFunctionBorell_poly`: direct discrete two-function Borell bound
  with polynomial dependence on the common influence `τ_{f, g} = max_i √(Inf_i[f] Inf_i[g])`.
* `Cslib.BitString.discreteMajorityIsStablest_poly`,
  `Cslib.BitString.discreteMajorityIsStablest_balanced_poly`: single-function `[0, 1]` and balanced
  `[-1, 1]` polynomial Majority is Stablest bounds for `0 < ρ < 1`.
* `Cslib.BitString.discreteMajorityIsStablest_zeroKappa`: zero-`κ` bound with vanishing
  `O(ρ^{3/8})` prefactor as `ρ → 0⁺`.
* `Cslib.BitString.discreteMajorityIsStablest_neg_rho_poly`,
  `Cslib.BitString.discreteMajorityIsStablest_neg_rho_zeroKappa`: negative-correlation MAX-CUT
  lower bounds for `-1 < ρ < 0`.
* `Cslib.BitString.discreteMajorityIsStablest_stableInfluence_poly`,
  `Cslib.BitString.discreteMajorityIsStablest_neg_rho_stableInfluence_poly`: explicit
  polynomial-in-`ε` Majority is Stablest for `(1 - δ)`-stable influences on `0 < |ρ| < 1`.

## References

* [E. Mossel, R. O'Donnell, and K. Oleszkiewicz, *Noise stability of functions with low influences:
  Invariance and optimality*][MosselODonnellOleszkiewicz2010]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset ProbabilityTheory Real Set
open Cslib.ForMathlib.ProbabilityTheory (discreteBorellConst discreteBorellConst_pos
  twoPointBorellDefect_le_mixed_rpow twoPointBorellDefect_le_mixed_zeroKappa)
open scoped BigOperators

/-! ### Elementary inequalities and `η`-optimization -/

private theorem expect_mem_Icc {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → Bool) → ℝ}
    (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) : 𝔼 x, f x ∈ Icc (0 : ℝ) 1 :=
  ⟨Finset.expect_nonneg fun x _ => (hf x).1,
    (Finset.expect_le_expect fun x _ => (hf x).2).trans_eq (Fintype.expect_const 1)⟩

private theorem variance_le_quarter_of_mem_Icc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → ℝ} (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    𝔼 x, (f x - 𝔼 y, f y) ^ 2 ≤ 1 / 4 := by
  rw [Fintype.expect_sub_expect_sq]
  have hsq : 𝔼 x, f x ^ 2 ≤ 𝔼 x, f x :=
    Finset.expect_le_expect fun x _ => by nlinarith [(hf x).1, (hf x).2]
  nlinarith [sq_nonneg ((𝔼 x, f x) - 1 / 2)]

/-- Trivial upper bound `𝔼_{(x,y)~_ρ}[Λ_ρ(f x, g y)] - Λ_ρ(𝔼 f, 𝔼 g) ≤ 1 / 4` for `[0, 1]`-valued
functions and `0 ≤ ρ ≤ 1`. -/
private theorem correlated_gaussianQuadrant_sub_le_quarter {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {f g : (ι → Bool) → ℝ}
    (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hg : ∀ x, g x ∈ Icc (0 : ℝ) 1) :
    (𝔼 x, bernoulliAverage ((1 - ρ) / 2) fun P => gaussianQuadrant ρ (f x) (g (x + P))) -
      gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, g x) ≤ 1 / 4 := by
  have hρa : |ρ| ≤ 1 := abs_le.2 ⟨by linarith, hρ1⟩
  have hpt (x P : ι → Bool) :=
    gaussianQuadrant_le_min hρa (hf x).1 (hf x).2 (hg (x + P)).1 (hg (x + P)).2
  have hle_f : (𝔼 x, bernoulliAverage ((1 - ρ) / 2) fun P =>
      gaussianQuadrant ρ (f x) (g (x + P))) ≤ 𝔼 x, f x :=
    Finset.expect_le_expect fun x _ =>
      (bernoulliAverage_mono (by linarith) (by linarith) fun P =>
        (hpt x P).trans (min_le_left _ _)).trans_eq (bernoulliAverage_const _ _)
  have hle_g : (𝔼 x, bernoulliAverage ((1 - ρ) / 2) fun P =>
      gaussianQuadrant ρ (f x) (g (x + P))) ≤ 𝔼 x, g x :=
    (Finset.expect_le_expect fun x _ =>
      bernoulliAverage_mono (by linarith) (by linarith) fun P =>
        (hpt x P).trans (min_le_right _ _)).trans_eq (expect_noiseOp ρ g)
  have hmf := expect_mem_Icc hf
  have hmg := expect_mem_Icc hg
  have hmul := mul_le_gaussianQuadrant hρ0 hρ1 hmf.1 hmf.2 hmg.1 hmg.2
  rcases le_total (𝔼 x, f x) (𝔼 x, g x) with h | h <;>
    nlinarith [hmf.1, hmg.1, sq_nonneg ((𝔼 x, f x) - 1 / 2), sq_nonneg ((𝔼 x, g x) - 1 / 2)]

/-- Optimizing `E ≤ c η + A t^β η^{-α}` over `η ∈ (0, 1 / 8]` when `E ≤ 1 / 4`, `2 ≤ c`,
`0 < α`, `0 ≤ A`, `0 ≤ t`: yields `E ≤ 2 c (A / c)^{1 / (1 + α)} t^{β / (1 + α)}`. -/
private theorem optimize_eta_bound {E c A t β α : ℝ} (hc : 2 ≤ c) (hα : 0 < α) (hA : 0 ≤ A)
    (ht : 0 ≤ t) (hE_triv : E ≤ 1 / 4)
    (hbound : ∀ η : ℝ, 0 < η → η ≤ 1 / 8 → E ≤ c * η + A * t ^ β * η ^ (-α)) :
    E ≤ 2 * c * (A / c) ^ (1 / (1 + α)) * t ^ (β / (1 + α)) := by
  have hc_pos : 0 < c := by linarith
  have h1α : 0 < 1 + α := by linarith
  set B := A * t ^ β
  have hB : 0 ≤ B := mul_nonneg hA (Real.rpow_nonneg ht β)
  suffices h : E ≤ 2 * c * (B / c) ^ (1 / (1 + α)) by
    rwa [mul_div_right_comm, Real.mul_rpow (by positivity) (Real.rpow_nonneg ht β),
      ← Real.rpow_mul ht, mul_one_div, ← mul_assoc] at h
  rcases hB.eq_or_lt with hB0 | hB_pos
  · rw [← hB0, zero_div, Real.zero_rpow (by positivity), mul_zero]
    by_contra hgt
    set η := min (1 / 8) (E / (2 * c))
    have h1 := hbound η (lt_min (by norm_num) (div_pos (by linarith) (by positivity)))
      (min_le_left _ _)
    rw [← hB0, zero_mul, add_zero] at h1
    have h2 : c * η ≤ E / 2 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hc_pos.le).trans_eq (by field_simp [hc_pos.ne'])
    linarith
  · set η := (B / c) ^ (1 / (1 + α))
    have hη_pos : 0 < η := Real.rpow_pos_of_pos (div_pos hB_pos hc_pos) _
    by_cases hη8 : η ≤ 1 / 8
    · have h1 := hbound η hη_pos hη8
      have hterm : B * η ^ (-α) = c * η := by
        rw [Real.rpow_neg hη_pos.le, ← div_eq_mul_inv,
          div_eq_iff (Real.rpow_pos_of_pos hη_pos α).ne', mul_assoc,
          ← Real.rpow_one_add' hη_pos.le h1α.ne', ← Real.rpow_mul (div_pos hB_pos hc_pos).le,
          one_div_mul_cancel h1α.ne', Real.rpow_one, mul_div_cancel₀ B hc_pos.ne']
      linarith
    · nlinarith

/-- Pointwise comparison `𝔼_x f x T_ρ g x ≤ 𝔼_{(x,y)~_ρ}[Λ_ρ(f x, g y)]` for `0 ≤ ρ ≤ 1` and
`f, g ∈ [0, 1]`. -/
private theorem expect_mul_noiseOp_le_correlated_gaussianQuadrant {ι : Type*} [Fintype ι]
    [DecidableEq ι] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {f g : (ι → Bool) → ℝ}
    (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hg : ∀ x, g x ∈ Icc (0 : ℝ) 1) :
    𝔼 x, f x * noiseOp ρ g x ≤
      𝔼 x, bernoulliAverage ((1 - ρ) / 2) fun P => gaussianQuadrant ρ (f x) (g (x + P)) := by
  refine Finset.expect_le_expect fun x _ => ?_
  rw [noiseOp, ← bernoulliAverage_const_mul]
  exact bernoulliAverage_mono (by linarith) (by linarith) fun P =>
    mul_le_gaussianQuadrant hρ0 hρ1 (hf x).1 (hf x).2 (hg (x + P)).1 (hg (x + P)).2

/-- Boundary regularization shift: for `η ∈ (0, 1 / 8]` and `f, g ∈ [0, 1]`, setting
`f_η = (1 - 2η) f + η` and `g_η = (1 - 2η) g + η` costs at most `4η` (or `2η` when
`𝔼 f = 𝔼 g = 1 / 2`). -/
private theorem boundary_reg_shift {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ η : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hη0 : 0 ≤ η) (hη2 : η ≤ 1 / 2)
    {f g : (ι → Bool) → ℝ} (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hg : ∀ x, g x ∈ Icc (0 : ℝ) 1) :
    let fη : (ι → Bool) → ℝ := fun x => (1 - 2 * η) * f x + η
    let gη : (ι → Bool) → ℝ := fun x => (1 - 2 * η) * g x + η
    (∀ x, fη x ∈ Icc η (1 - η)) ∧ (∀ x, gη x ∈ Icc η (1 - η)) ∧
      (𝔼 x, (fη x - 𝔼 y, fη y) ^ 2) = (1 - 2 * η) ^ 2 * (𝔼 x, (f x - 𝔼 y, f y) ^ 2) ∧
      (𝔼 x, (gη x - 𝔼 y, gη y) ^ 2) = (1 - 2 * η) ^ 2 * (𝔼 x, (g x - 𝔼 y, g y) ^ 2) ∧
      (∀ i, influence i fη = (1 - 2 * η) ^ 2 * influence i f) ∧
      (∀ i, influence i gη = (1 - 2 * η) ^ 2 * influence i g) ∧
      ((𝔼 x, bernoulliAverage ((1 - ρ) / 2) fun P => gaussianQuadrant ρ (f x) (g (x + P))) -
        gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, g x) ≤
        (if (𝔼 x, f x) = 1 / 2 ∧ (𝔼 x, g x) = 1 / 2 then 2 * η else 4 * η) +
        ((𝔼 x, bernoulliAverage ((1 - ρ) / 2) fun P => gaussianQuadrant ρ (fη x) (gη (x + P))) -
          gaussianQuadrant ρ (𝔼 x, fη x) (𝔼 x, gη x))) := by
  intro fη gη
  have hρa : |ρ| ≤ 1 := abs_le.2 ⟨by linarith, hρ1⟩
  have hmem (h : (ι → Bool) → ℝ) (hh : ∀ x, h x ∈ Icc (0 : ℝ) 1) (x : ι → Bool) :
      (1 - 2 * η) * h x + η ∈ Icc η (1 - η) :=
    ⟨by nlinarith [(hh x).1], by nlinarith [(hh x).2]⟩
  have hmean (h : (ι → Bool) → ℝ) :
      𝔼 x, ((1 - 2 * η) * h x + η) = (1 - 2 * η) * (𝔼 x, h x) + η := by
    rw [expect_add_distrib, ← mul_expect, Fintype.expect_const]
  have hvar (h : (ι → Bool) → ℝ) :
      𝔼 x, (((1 - 2 * η) * h x + η) - 𝔼 y, ((1 - 2 * η) * h y + η)) ^ 2 =
        (1 - 2 * η) ^ 2 * 𝔼 x, (h x - 𝔼 y, h y) ^ 2 := by
    rw [hmean h]
    conv_rhs => rw [mul_expect]
    exact Finset.expect_congr rfl fun x _ => by ring
  have hinf (h : (ι → Bool) → ℝ) (i : ι) :
      influence i (fun x => (1 - 2 * η) * h x + η) = (1 - 2 * η) ^ 2 * influence i h := by
    simp only [influence, derivative, mul_expect]
    exact Finset.expect_congr rfl fun x _ => by ring
  have hlip {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
      |gaussianQuadrant ρ a b - gaussianQuadrant ρ ((1 - 2 * η) * a + η) ((1 - 2 * η) * b + η)| ≤
        2 * η :=
    (abs_gaussianQuadrant_sub_le hρa _ _ _ _).trans <| by
      have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |t - ((1 - 2 * η) * t + η)| ≤ η :=
        abs_le.2 ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
      linarith [hd a ha, hd b hb]
  have hexp_diff :
      (𝔼 x, bernoulliAverage ((1 - ρ) / 2) fun P => gaussianQuadrant ρ (f x) (g (x + P))) -
        (𝔼 x, bernoulliAverage ((1 - ρ) / 2) fun P => gaussianQuadrant ρ (fη x) (gη (x + P))) ≤
      2 * η :=
    (expect_sub_distrib _ _ _).symm.trans_le <|
      (Finset.expect_le_expect fun x _ => (bernoulliAverage_sub _ _ _).symm.trans_le <|
        (bernoulliAverage_mono (by linarith) (by linarith) fun P =>
          (abs_le.1 (hlip (hf x) (hg (x + P)))).2).trans_eq (bernoulliAverage_const _ _)).trans_eq
        (Fintype.expect_const _)
  refine ⟨hmem f hf, hmem g hg, hvar f, hvar g, hinf f, hinf g, ?_⟩
  rw [hmean f, hmean g]
  split_ifs with hbal
  · rw [hbal.1, hbal.2, show (1 - 2 * η) * (1 / 2) + η = 1 / 2 by ring]
    linarith
  · linarith [(abs_le.1 (hlip (expect_mem_Icc hf) (expect_mem_Icc hg))).1]

/-! ### Coordinate peeling and Doob martingale telescoping on `Fin n → Bool` -/

private theorem fin_cons_add_fin_cons {n : ℕ} (b p : Bool) (x P : Fin n → Bool) :
    (Fin.cons (α := fun _ => Bool) b x) + (Fin.cons (α := fun _ => Bool) p P) =
      Fin.cons (α := fun _ => Bool) (b ^^ p) (x + P) := by
  funext i
  cases i using Fin.cases <;> simp [Pi.add_apply, Bool.add_eq_xor]

private theorem update_fin_cons_succ {n : ℕ} (b b' : Bool) (j : Fin n) (x : Fin n → Bool) :
    Function.update (Fin.cons (α := fun _ => Bool) b x) j.succ b' =
      Fin.cons (α := fun _ => Bool) b (Function.update x j b') := by
  funext i
  cases i using Fin.cases <;> simp [Function.update_apply, (Fin.succ_ne_zero j).symm]

private noncomputable def peelAvg {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) : (Fin n → Bool) → ℝ :=
  fun x' => (f (Fin.cons false x') + f (Fin.cons true x')) / 2

private noncomputable def peelDiff {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) : (Fin n → Bool) → ℝ :=
  fun x' => (f (Fin.cons false x') - f (Fin.cons true x')) / 2

private theorem peelAvg_add_peelDiff {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) (x' : Fin n → Bool) :
    peelAvg f x' + peelDiff f x' = f (Fin.cons false x') := by
  simp only [peelAvg, peelDiff]
  ring

private theorem peelAvg_sub_peelDiff {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) (x' : Fin n → Bool) :
    peelAvg f x' - peelDiff f x' = f (Fin.cons true x') := by
  simp only [peelAvg, peelDiff]
  ring

/-- **One-step Doob peeling identity**: peeling coordinate `0` of `Fin (n + 1) → Bool` decomposes
the correlated quadrant expectation into the `Fin n` expectation of `(peelAvg f, peelAvg g)` plus
the correlated expectation of the 2-point Borell defect `Δ_ρ(peelAvg f, peelAvg g; peelDiff f,
peelDiff g)`. -/
private theorem correlated_gaussianQuadrant_peel {n : ℕ} (ρ : ℝ)
    (f g : (Fin (n + 1) → Bool) → ℝ) :
    (𝔼 x, bernoulliAverage ((1 - ρ) / 2) fun P => gaussianQuadrant ρ (f x) (g (x + P))) -
      (𝔼 x', bernoulliAverage ((1 - ρ) / 2) fun P' =>
        gaussianQuadrant ρ (peelAvg f x') (peelAvg g (x' + P'))) =
    𝔼 x', bernoulliAverage ((1 - ρ) / 2) fun P' =>
      twoPointBorellDefect ρ (peelAvg f x') (peelAvg g (x' + P'))
        (peelDiff f x') (peelDiff g (x' + P')) := by
  rw [Fin.expect_univ_cons_bool]
  simp_rw [bernoulliAverage_cons, fin_cons_add_fin_cons, Bool.false_xor, Bool.true_xor,
    Bool.not_false, Bool.not_true]
  rw [← expect_add_distrib, expect_div, ← expect_sub_distrib]
  refine Finset.expect_congr rfl fun x' _ => ?_
  simp only [← bernoulliAverage_const_mul, ← bernoulliAverage_add, div_eq_inv_mul,
    ← bernoulliAverage_sub]
  congr 1
  funext P'
  simp only [twoPointBorellDefect, peelAvg_add_peelDiff, peelAvg_sub_peelDiff]
  ring

private theorem expect_peelAvg {n : ℕ} (h : (Fin (n + 1) → Bool) → ℝ) :
    (𝔼 x', peelAvg h x') = 𝔼 x, h x :=
  (expect_div Finset.univ _ 2).symm.trans <|
    (congrArg (· / 2) (expect_add_distrib Finset.univ _ _)).trans (Fin.expect_univ_cons_bool h).symm

private theorem correlated_gaussianQuadrant_sub_peel {n : ℕ} (ρ : ℝ)
    (f g : (Fin (n + 1) → Bool) → ℝ) :
    (𝔼 x, bernoulliAverage ((1 - ρ) / 2) fun P => gaussianQuadrant ρ (f x) (g (x + P))) -
      gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, g x) =
    (𝔼 x', bernoulliAverage ((1 - ρ) / 2) fun P' =>
      twoPointBorellDefect ρ (peelAvg f x') (peelAvg g (x' + P'))
        (peelDiff f x') (peelDiff g (x' + P'))) +
    ((𝔼 x', bernoulliAverage ((1 - ρ) / 2) fun P' =>
      gaussianQuadrant ρ (peelAvg f x') (peelAvg g (x' + P'))) -
      gaussianQuadrant ρ (𝔼 x', peelAvg f x') (𝔼 x', peelAvg g x')) := by
  rw [← expect_peelAvg f, ← expect_peelAvg g, ← correlated_gaussianQuadrant_peel ρ f g]
  ring

/-- Peeling coordinate `0` preserves range, preserves mean, splits variance orthogonally as
`Var[f] = Var[peelAvg f] + 𝔼[(peelDiff f)²]` with `𝔼[(peelDiff f)²] = Inf_0[f]`, and decreases
remaining influences `Inf_j[peelAvg f] ≤ Inf_{j+1}[f]`. -/
private theorem peel_stats {n : ℕ} {a b : ℝ} {f : (Fin (n + 1) → Bool) → ℝ}
    (hf : ∀ x, f x ∈ Icc a b) :
    (∀ x', peelAvg f x' ∈ Icc a b) ∧
      (∀ x', peelAvg f x' + peelDiff f x' ∈ Icc a b ∧ peelAvg f x' - peelDiff f x' ∈ Icc a b) ∧
      (𝔼 x', peelAvg f x') = (𝔼 x, f x) ∧
      (𝔼 x', peelDiff f x' ^ 2) = influence 0 f ∧
      (𝔼 x, (f x - 𝔼 y, f y) ^ 2) =
        (𝔼 x', (peelAvg f x' - 𝔼 y', peelAvg f y') ^ 2) + 𝔼 x', peelDiff f x' ^ 2 ∧
      (∀ j : Fin n, influence j (peelAvg f) ≤ influence j.succ f) := by
  have hinf0 : (𝔼 x', peelDiff f x' ^ 2) = influence 0 f := by
    rw [influence, Fin.expect_univ_cons_bool]
    simp only [derivative, Fin.update_cons_zero, peelDiff]
    ring
  have hvar : (𝔼 x, (f x - 𝔼 y, f y) ^ 2) =
      (𝔼 x', (peelAvg f x' - 𝔼 y', peelAvg f y') ^ 2) + 𝔼 x', peelDiff f x' ^ 2 := by
    rw [← expect_peelAvg f, Fin.expect_univ_cons_bool, ← expect_add_distrib, expect_div,
      ← expect_add_distrib]
    refine Finset.expect_congr rfl fun x' _ => ?_
    rw [← peelAvg_add_peelDiff f x', ← peelAvg_sub_peelDiff f x']
    ring
  have hinf_succ (j : Fin n) : influence j (peelAvg f) ≤ influence j.succ f := by
    rw [influence, influence, Fin.expect_univ_cons_bool, ← expect_add_distrib, expect_div]
    refine Finset.expect_le_expect fun x' _ => ?_
    have hsq := sq_nonneg (derivative j.succ f (Fin.cons false x') -
      derivative j.succ f (Fin.cons true x'))
    simp only [derivative, peelAvg, update_fin_cons_succ] at hsq ⊢
    nlinarith
  refine ⟨fun x' => ?_,
    fun x' => ⟨peelAvg_add_peelDiff f x' ▸ hf _, peelAvg_sub_peelDiff f x' ▸ hf _⟩,
    expect_peelAvg f, hinf0, hvar, hinf_succ⟩
  simp only [peelAvg, Set.mem_Icc]
  constructor <;> linarith [(hf (Fin.cons false x')).1, (hf (Fin.cons false x')).2,
    (hf (Fin.cons true x')).1, (hf (Fin.cons true x')).2]

/-- Power-mean reduction `‖|h|^p‖_q ≤ (𝔼 h²)^{p/2}` whenever `p, q > 0` and `p * q ≤ 2`. -/
private theorem lpNorm_abs_rpow_le_expect_sq {ι : Type*} [Fintype ι] [DecidableEq ι] {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hpq : p * q ≤ 2) (h : (ι → Bool) → ℝ) :
    lpNorm q (fun x => |h x| ^ p) ≤ (𝔼 x, h x ^ 2) ^ (p / 2) := by
  have heq : lpNorm q (fun x => |h x| ^ p) = lpNorm (p * q) h ^ p := by
    rw [lpNorm_of_nonneg _ fun x => Real.rpow_nonneg (abs_nonneg _) _, lpNorm,
      ← Real.rpow_mul (expect_abs_rpow_nonneg _ h)]
    simp only [← Real.rpow_mul (abs_nonneg _), mul_inv, mul_right_comm, inv_mul_cancel₀ hp.ne',
      one_mul]
  rw [heq]
  refine (Real.rpow_le_rpow (lpNorm_nonneg _ h)
    (lpNorm_le_lpNorm_of_exponent_le (mul_pos hp hq) hpq h) hp.le).trans_eq ?_
  rw [lpNorm_two, Real.sqrt_eq_rpow, ← Real.rpow_mul (expect_nonneg fun _ _ => sq_nonneg _),
    one_div, inv_mul_eq_div]

/-- Exact `L²` hypercontractive collapse at `p_* = 2 / (1 + ρ)`:
`𝔼_x |d x|^{p_*} T_ρ(|e|^{p_*})(x) ≤ (𝔼 d²)^{1/(1+ρ)} (𝔼 e²)^{1/(1+ρ)}`. -/
private theorem expect_rpow_noiseOp_rpow_le_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (d e : (ι → Bool) → ℝ) :
    𝔼 x, |d x| ^ (2 / (1 + ρ)) * noiseOp ρ (fun y => |e y| ^ (2 / (1 + ρ))) x ≤
      (𝔼 x, d x ^ 2) ^ (1 / (1 + ρ)) * (𝔼 y, e y ^ 2) ^ (1 / (1 + ρ)) := by
  have h1p : 0 < 1 + ρ := by linarith
  have hp : 0 < 2 / (1 + ρ) := by positivity
  have hpq : 2 / (1 + ρ) * (1 + ρ) ≤ 2 := (div_mul_cancel₀ 2 h1p.ne').le
  refine (expect_mul_noiseOp_le_lpNorm_mul_lpNorm hρ0.le hρ1.le hρ0.le hρ1.le hρ0.le
    (Real.sqrt_mul_self hρ0.le).ge _ _).trans ?_
  rw [show 1 / (1 + ρ) = (2 / (1 + ρ)) / 2 by ring]
  exact mul_le_mul (lpNorm_abs_rpow_le_expect_sq hp h1p hpq d)
    (lpNorm_abs_rpow_le_expect_sq hp h1p hpq e) (lpNorm_nonneg _ _) (by positivity)

/-- Asymmetric hypercontractive collapse for the zero-`κ` theorem (`θ₁ = (1 - ρ²) / (3 (1 + ρ²))`):
`𝔼_x |d x|^{1+3θ₁} T_ρ(|e|^{1-θ₁})(x) ≤ (𝔼 d²)^{(1+3θ₁)/2} (𝔼 e²)^{(1-θ₁)/2}`. -/
private theorem expect_rpow_noiseOp_rpow_le_sq_zeroKappa {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (d e : (ι → Bool) → ℝ) :
    let θ₁ := (1 - ρ ^ 2) / (3 * (1 + ρ ^ 2))
    𝔼 x, |d x| ^ (1 + 3 * θ₁) * noiseOp ρ (fun y => |e y| ^ (1 - θ₁)) x ≤
      (𝔼 x, d x ^ 2) ^ ((1 + 3 * θ₁) / 2) * (𝔼 y, e y ^ 2) ^ ((1 - θ₁) / 2) := by
  intro θ₁
  have h1ρ2 : 0 < 1 + ρ ^ 2 := by positivity
  have hθ0 : 0 < θ₁ := div_pos (by nlinarith) (by positivity)
  have hprod : (1 + 3 * θ₁) * (1 + ρ ^ 2) = 2 := by
    simp only [θ₁]
    field_simp [h1ρ2.ne']
    ring
  refine (expect_mul_noiseOp_le_lpNorm_mul_lpNorm (r := ρ ^ 2) (s := 1) (ρ := ρ)
    (sq_nonneg ρ) (by nlinarith) zero_le_one le_rfl hρ0.le
    (by rw [mul_one, Real.sqrt_sq hρ0.le]) _ _).trans ?_
  exact mul_le_mul
    (lpNorm_abs_rpow_le_expect_sq (by linarith) h1ρ2 hprod.le d)
    (lpNorm_abs_rpow_le_expect_sq (by nlinarith) (by norm_num) (by linarith) e)
    (lpNorm_nonneg _ _) (by positivity)

private theorem variance_fin_zero (f : (Fin 0 → Bool) → ℝ) :
    (𝔼 x, (f x - 𝔼 y, f y) ^ 2) = 0 := by
  simp only [Fintype.expect_unique, sub_self, zero_pow two_ne_zero]

private theorem correlated_gaussianQuadrant_fin_zero (ρ : ℝ) (f g : (Fin 0 → Bool) → ℝ) :
    (𝔼 x, bernoulliAverage ((1 - ρ) / 2) fun P => gaussianQuadrant ρ (f x) (g (x + P))) -
      gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, g x) = 0 := by
  simp only [Fintype.expect_unique,
    show ∀ x y : Fin 0 → Bool, x + y = x from fun _ _ => Subsingleton.elim _ _,
    bernoulliAverage_const, sub_self]

/-- Inductive Doob martingale bound for Theorem 1 on `Fin n → Bool` with values in `[η, 1 - η]`. -/
private theorem discreteTwoFunctionBorell_eta_fin {ρ η : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hη0 : 0 < η) (hη8 : η ≤ 1 / 8) :
    ∀ (n : ℕ) (f g : (Fin n → Bool) → ℝ),
      (∀ x, f x ∈ Icc η (1 - η)) → (∀ x, g x ∈ Icc η (1 - η)) →
      ∃ (vf vg : Fin n → ℝ),
        (∀ i, 0 ≤ vf i ∧ vf i ≤ influence i f) ∧
        (∀ i, 0 ≤ vg i ∧ vg i ≤ influence i g) ∧
        (∑ i, vf i = 𝔼 x, (f x - 𝔼 y, f y) ^ 2) ∧
        (∑ i, vg i = 𝔼 x, (g x - 𝔼 y, g y) ^ 2) ∧
        (𝔼 x, bernoulliAverage ((1 - ρ) / 2) fun P => gaussianQuadrant ρ (f x) (g (x + P))) -
          gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, g x) ≤
          discreteBorellConst ρ * η ^ (-((5 - 3 * ρ) / (1 + ρ))) *
            ∑ i, vf i ^ (1 / (1 + ρ)) * vg i ^ (1 / (1 + ρ)) := by
  intro n
  induction n with
  | zero =>
    intro f g _ _
    exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
      by simp only [Fin.sum_univ_zero, variance_fin_zero],
      by simp only [Fin.sum_univ_zero, variance_fin_zero],
      by simp only [Fin.sum_univ_zero, mul_zero, correlated_gaussianQuadrant_fin_zero, le_rfl]⟩
  | succ n ih =>
    intro f g hf hg
    obtain ⟨hf₀, hfd, _, hinf0_f, hvar_f, hinf_f⟩ := peel_stats hf
    obtain ⟨hg₀, hge, _, hinf0_g, hvar_g, hinf_g⟩ := peel_stats hg
    obtain ⟨vf', vg', hvf', hvg', hsum_f', hsum_g', hstep_ih⟩ := ih (peelAvg f) (peelAvg g) hf₀ hg₀
    set C := discreteBorellConst ρ * η ^ (-((5 - 3 * ρ) / (1 + ρ)))
    have hC_nonneg : 0 ≤ C := mul_nonneg (discreteBorellConst_pos hρ0 hρ1).le (by positivity)
    refine ⟨Fin.cons (𝔼 x', peelDiff f x' ^ 2) vf', Fin.cons (𝔼 y', peelDiff g y' ^ 2) vg',
      Fin.cases ⟨expect_nonneg fun _ _ => sq_nonneg _, hinf0_f.le⟩
        fun j => ⟨(hvf' j).1, (hvf' j).2.trans (hinf_f j)⟩,
      Fin.cases ⟨expect_nonneg fun _ _ => sq_nonneg _, hinf0_g.le⟩
        fun j => ⟨(hvg' j).1, (hvg' j).2.trans (hinf_g j)⟩,
      by simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hsum_f', hvar_f, add_comm],
      by simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hsum_g', hvar_g, add_comm], ?_⟩
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [correlated_gaussianQuadrant_sub_peel ρ f g, mul_add]
    refine add_le_add ?_ hstep_ih
    refine ((Finset.expect_le_expect fun x' _ =>
      (bernoulliAverage_mono (by linarith) (by linarith) fun P' =>
        twoPointBorellDefect_le_mixed_rpow hρ0 hρ1 hη0 hη8
          (hfd x').1 (hfd x').2 (hge (x' + P')).1 (hge (x' + P')).2).trans_eq <| by
        rw [bernoulliAverage_const_mul, mul_assoc]
        rfl).trans_eq (mul_expect _ _ _).symm).trans <|
      mul_le_mul_of_nonneg_left
        (expect_rpow_noiseOp_rpow_le_sq hρ0 hρ1 (peelDiff f) (peelDiff g)) hC_nonneg

/-- One-step hypercontractive defect bound for Theorem 2 (zero-`κ`) when `g = f` or
`g(y) = 1 - f(!y)`. -/
private theorem zeroKappa_peel_one_step {n : ℕ} {ρ η : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hη0 : 0 < η) (hη8 : η ≤ 1 / 8) {f g : (Fin (n + 1) → Bool) → ℝ}
    (hf : ∀ x, f x ∈ Icc η (1 - η)) (hg : ∀ x, g x ∈ Icc η (1 - η))
    (he_sq_eq : (𝔼 y', peelDiff g y' ^ 2) = 𝔼 x', peelDiff f x' ^ 2) :
    let θ₁ := (1 - ρ ^ 2) / (3 * (1 + ρ ^ 2))
    (𝔼 x', bernoulliAverage ((1 - ρ) / 2) fun P' =>
        twoPointBorellDefect ρ (peelAvg f x') (peelAvg g (x' + P'))
          (peelDiff f x') (peelDiff g (x' + P'))) ≤
      (2 : ℝ) ^ θ₁ * (ρ / (√(1 - ρ ^ 2) ^ (1 + 4 * θ₁) * η ^ (1 + 2 * θ₁))) *
        (𝔼 x', peelDiff f x' ^ 2) ^ (1 + θ₁) := by
  intro θ₁
  have hfd := (peel_stats hf).2.1
  have hge := (peel_stats hg).2.1
  have hθ0 : 0 < θ₁ := div_pos (by nlinarith) (by positivity)
  have hs : 0 < √(1 - ρ ^ 2) := sqrt_pos.2 (by nlinarith)
  set C0 := (2 : ℝ) ^ (-(1 - θ₁)) * (ρ / (√(1 - ρ ^ 2) ^ (1 + 4 * θ₁) * η ^ (1 + 2 * θ₁)))
  have hpow_comb : (𝔼 x', peelDiff f x' ^ 2) ^ ((1 + 3 * θ₁) / 2) *
      (𝔼 x', peelDiff f x' ^ 2) ^ ((1 - θ₁) / 2) = (𝔼 x', peelDiff f x' ^ 2) ^ (1 + θ₁) := by
    rw [← Real.rpow_add' (expect_nonneg fun _ _ => sq_nonneg _) (by linarith)]
    congr 1
    ring
  calc _ ≤ C0 * ((𝔼 x', |peelDiff f x'| ^ (1 + 3 * θ₁) *
            noiseOp ρ (fun y' => |peelDiff g y'| ^ (1 - θ₁)) x') +
          𝔼 x', |peelDiff f x'| ^ (1 - θ₁) *
            noiseOp ρ (fun y' => |peelDiff g y'| ^ (1 + 3 * θ₁)) x') :=
        (Finset.expect_le_expect fun x' _ =>
          (bernoulliAverage_mono (by linarith) (by linarith) fun P' =>
            twoPointBorellDefect_le_mixed_zeroKappa hρ0 hρ1 hη0 hη8
              (hfd x').1 (hfd x').2 (hge (x' + P')).1 (hge (x' + P')).2).trans_eq <| by
            simp only [bernoulliAverage_const_mul, bernoulliAverage_add]
            rfl).trans_eq <| by
          rw [← mul_expect, expect_add_distrib]
          rfl
    _ ≤ C0 * (2 * (𝔼 x', peelDiff f x' ^ 2) ^ (1 + θ₁)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 := expect_rpow_noiseOp_rpow_le_sq_zeroKappa hρ0 hρ1 (peelDiff f) (peelDiff g)
        have h2 := expect_rpow_noiseOp_rpow_le_sq_zeroKappa hρ0 hρ1 (peelDiff g) (peelDiff f)
        dsimp only at h1 h2
        rw [expect_mul_noiseOp_comm] at h2
        simp only [mul_comm (noiseOp ρ _ _), he_sq_eq] at h1 h2
        linarith
    _ = _ := by
        rw [show (2 : ℝ) ^ θ₁ = (2 : ℝ) ^ (-(1 - θ₁)) * 2 by
          rw [← Real.rpow_add_one two_pos.ne', show -(1 - θ₁) + 1 = θ₁ by ring]]
        simp only [C0]
        ring

/-- Inductive Doob martingale bound for Theorem 2 (zero-`κ`) on `Fin n → Bool` with values in
`[η, 1 - η]`, for any pair `(f, g)` (specialized to both `g = f` and `g(y) = 1 - f(!y)`). -/
private theorem discreteZeroKappa_eta_fin {ρ η : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hη0 : 0 < η) (hη8 : η ≤ 1 / 8) :
    let θ₁ := (1 - ρ ^ 2) / (3 * (1 + ρ ^ 2))
    ∀ (n : ℕ) (f g : (Fin n → Bool) → ℝ),
      (∀ x, f x ∈ Icc η (1 - η)) → (∀ x, g x ∈ Icc η (1 - η)) →
      ((g = f) ∨ (g = fun y => 1 - f (fun i => !y i))) →
      ∃ vf : Fin n → ℝ,
        (∀ i, 0 ≤ vf i ∧ vf i ≤ influence i f) ∧
        (∑ i, vf i = 𝔼 x, (f x - 𝔼 y, f y) ^ 2) ∧
        (𝔼 x, bernoulliAverage ((1 - ρ) / 2) fun P => gaussianQuadrant ρ (f x) (g (x + P))) -
          gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, g x) ≤
          (2 : ℝ) ^ θ₁ * (ρ / (√(1 - ρ ^ 2) ^ (1 + 4 * θ₁) * η ^ (1 + 2 * θ₁))) *
            ∑ i, vf i ^ (1 + θ₁) := by
  intro θ₁ n
  induction n with
  | zero =>
    intro f g _ _ _
    exact ⟨Fin.elim0, fun i => i.elim0, by simp only [Fin.sum_univ_zero, variance_fin_zero],
      by simp only [Fin.sum_univ_zero, mul_zero, correlated_gaussianQuadrant_fin_zero, le_rfl]⟩
  | succ n ih =>
    intro f g hf hg hrel
    obtain ⟨hf₀, _, _, hinf0_f, hvar_f, hinf_f⟩ := peel_stats hf
    have hcons_not (b : Bool) (y' : Fin n → Bool) :
        (fun i : Fin (n + 1) => !(Fin.cons (α := fun _ => Bool) b y' i)) =
          Fin.cons (α := fun _ => Bool) (!b) (fun i => !y' i) := by
      funext i
      cases i using Fin.cases <;> simp
    have hrel₀ : peelAvg g = peelAvg f ∨
        peelAvg g = fun y' => 1 - peelAvg f (fun i => !y' i) :=
      hrel.imp (congrArg peelAvg) fun h => funext fun y' => by
        simp only [h, peelAvg, hcons_not, Bool.not_false, Bool.not_true]
        ring
    have he_sq_eq : (𝔼 y', peelDiff g y' ^ 2) = 𝔼 x', peelDiff f x' ^ 2 := by
      rcases hrel with rfl | rfl
      · rfl
      · exact (Finset.expect_congr rfl fun y' _ => by
          simp only [peelDiff, hcons_not, Bool.not_false, Bool.not_true]
          ring).trans (Fintype.expect_comp_not fun x' => peelDiff f x' ^ 2)
    obtain ⟨vf', hvf', hsum_f', hstep_ih⟩ := ih (peelAvg f) (peelAvg g) hf₀ (peel_stats hg).1 hrel₀
    refine ⟨Fin.cons (𝔼 x', peelDiff f x' ^ 2) vf',
      Fin.cases ⟨expect_nonneg fun _ _ => sq_nonneg _, hinf0_f.le⟩
        fun j => ⟨(hvf' j).1, (hvf' j).2.trans (hinf_f j)⟩,
      by simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hsum_f', hvar_f, add_comm], ?_⟩
    rw [Fin.sum_univ_succ, Fin.cons_zero, correlated_gaussianQuadrant_sub_peel ρ f g, mul_add]
    simpa only [Fin.cons_succ] using
      add_le_add (zeroKappa_peel_one_step hρ0 hρ1 hη0 hη8 hf hg he_sq_eq) hstep_ih

/-- Transporting the correlated quadrant expectation along a coordinate equivalence `ι ≃ κ`. -/
private theorem correlated_gaussianQuadrant_comp_arrowCongr {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (ρ : ℝ)
    (f g : (κ → Bool) → ℝ) :
    (𝔼 x : ι → Bool, bernoulliAverage ((1 - ρ) / 2) fun P : ι → Bool =>
        gaussianQuadrant ρ (f fun j => x (e.symm j)) (g fun j => (x + P) (e.symm j))) =
      𝔼 x : κ → Bool, bernoulliAverage ((1 - ρ) / 2) fun P =>
        gaussianQuadrant ρ (f x) (g (x + P)) :=
  (Finset.expect_congr rfl fun x _ => bernoulliAverage_reindex e _ fun Q =>
      gaussianQuadrant ρ (f fun j => x (e.symm j)) (g ((fun j => x (e.symm j)) + Q))).trans <|
    Fintype.expect_comp_arrowCongr e fun y =>
      bernoulliAverage ((1 - ρ) / 2) fun Q => gaussianQuadrant ρ (f y) (g (y + Q))

/-- Boundary regularization transferred to `Fin (Fintype.card ι) → Bool`. -/
private theorem boundary_reg_shift_fin {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ η : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hη0 : 0 ≤ η) (hη2 : η ≤ 1 / 2)
    {f g : (ι → Bool) → ℝ} (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hg : ∀ x, g x ∈ Icc (0 : ℝ) 1) :
    let e := (Fintype.equivFin ι).symm
    let f' : (Fin (Fintype.card ι) → Bool) → ℝ :=
      fun x => (1 - 2 * η) * f (fun j => x (e.symm j)) + η
    let g' : (Fin (Fintype.card ι) → Bool) → ℝ :=
      fun x => (1 - 2 * η) * g (fun j => x (e.symm j)) + η
    (∀ x, f' x ∈ Icc η (1 - η)) ∧ (∀ x, g' x ∈ Icc η (1 - η)) ∧
      (𝔼 x, (f' x - 𝔼 y, f' y) ^ 2) = (1 - 2 * η) ^ 2 * (𝔼 x, (f x - 𝔼 y, f y) ^ 2) ∧
      (𝔼 x, (g' x - 𝔼 y, g' y) ^ 2) = (1 - 2 * η) ^ 2 * (𝔼 x, (g x - 𝔼 y, g y) ^ 2) ∧
      (∀ i, influence i f' = (1 - 2 * η) ^ 2 * influence (e i) f) ∧
      (∀ i, influence i g' = (1 - 2 * η) ^ 2 * influence (e i) g) ∧
      ((𝔼 x, bernoulliAverage ((1 - ρ) / 2) fun P => gaussianQuadrant ρ (f x) (g (x + P))) -
        gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, g x) ≤
        (if (𝔼 x, f x) = 1 / 2 ∧ (𝔼 x, g x) = 1 / 2 then 2 * η else 4 * η) +
        ((𝔼 x, bernoulliAverage ((1 - ρ) / 2) fun P => gaussianQuadrant ρ (f' x) (g' (x + P))) -
          gaussianQuadrant ρ (𝔼 x, f' x) (𝔼 x, g' x))) := by
  intro e f' g'
  obtain ⟨hfη, hgη, hvfη, hvgη, hinf_fη, hinf_gη, hshift⟩ :=
    boundary_reg_shift hρ0 hρ1 hη0 hη2 hf hg
  set fη : (ι → Bool) → ℝ := fun x => (1 - 2 * η) * f x + η
  set gη : (ι → Bool) → ℝ := fun x => (1 - 2 * η) * g x + η
  have hv (h : (ι → Bool) → ℝ) :
      (𝔼 x : Fin (Fintype.card ι) → Bool,
          (h (fun j => x (e.symm j)) -
            𝔼 y : Fin (Fintype.card ι) → Bool, h (fun j => y (e.symm j))) ^ 2) =
        𝔼 x, (h x - 𝔼 y, h y) ^ 2 := by
    rw [Fintype.expect_comp_arrowCongr e h]
    exact Fintype.expect_comp_arrowCongr e fun y => (h y - 𝔼 z, h z) ^ 2
  refine ⟨fun x => hfη _, fun x => hgη _, (hv fη).trans hvfη, (hv gη).trans hvgη,
    fun i => (influence_comp_arrowCongr e i fη).trans (hinf_fη (e i)),
    fun i => (influence_comp_arrowCongr e i gη).trans (hinf_gη (e i)), ?_⟩
  rwa [correlated_gaussianQuadrant_comp_arrowCongr e ρ fη gη,
    Fintype.expect_comp_arrowCongr e fη, Fintype.expect_comp_arrowCongr e gη]

/-! ### Theorem 1: Direct Discrete Two-Function Borell & Majority is Stablest -/

/-- Fixed-`η` two-function Borell bound prior to optimizing over `η ∈ (0, 1 / 8]`, retaining the
sharpened `2η` boundary shift when `𝔼 f = 𝔼 g = 1 / 2`. -/
private theorem discreteTwoFunctionBorell_eta_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ τ η : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hτ0 : 0 ≤ τ) (hη0 : 0 < η) (hη8 : η ≤ 1 / 8)
    {f g : (ι → Bool) → ℝ} (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hg : ∀ x, g x ∈ Icc (0 : ℝ) 1)
    (hinf : ∀ i, √(influence i f * influence i g) ≤ τ) :
    (𝔼 x, bernoulliAverage ((1 - ρ) / 2) fun P => gaussianQuadrant ρ (f x) (g (x + P))) -
      gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, g x) ≤
    (if (𝔼 x, f x) = 1 / 2 ∧ (𝔼 x, g x) = 1 / 2 then 2 * η else 4 * η) +
      discreteBorellConst ρ *
        √((𝔼 x, (f x - 𝔼 y, f y) ^ 2) * (𝔼 x, (g x - 𝔼 y, g y) ^ 2)) *
        τ ^ ((1 - ρ) / (1 + ρ)) * η ^ (-((5 - 3 * ρ) / (1 + ρ))) := by
  have h1p : 0 < 1 + ρ := by linarith
  have h1m : 0 < 1 - ρ := sub_pos.2 hρ1
  set Vf := 𝔼 x, (f x - 𝔼 y, f y) ^ 2
  set Vg := 𝔼 x, (g x - 𝔼 y, g y) ^ 2
  have hVf : 0 ≤ Vf := expect_nonneg fun _ _ => sq_nonneg _
  have hVg : 0 ≤ Vg := expect_nonneg fun _ _ => sq_nonneg _
  obtain ⟨hf', hg', hvar_f', hvar_g', hinf_f', hinf_g', hshift⟩ :=
    boundary_reg_shift_fin hρ0.le hρ1.le hη0.le (by linarith) hf hg
  set e := (Fintype.equivFin ι).symm
  obtain ⟨vf, vg, hvf, hvg, hsum_f, hsum_g, hfin⟩ :=
    discreteTwoFunctionBorell_eta_fin hρ0 hρ1 hη0 hη8 (Fintype.card ι) _ _ hf' hg'
  have hle1 : (1 - 2 * η) ^ 2 ≤ 1 := by nlinarith
  have hsum_le : ∑ i, vf i ^ (1 / (1 + ρ)) * vg i ^ (1 / (1 + ρ)) ≤
      τ ^ ((1 - ρ) / (1 + ρ)) * √(Vf * Vg) := by
    refine ((Finset.sum_le_sum fun i _ => ?_).trans_eq
      (mul_sum univ (fun i => √(vf i) * √(vg i)) _).symm).trans
      (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hτ0 _))
    · have hprod0 := mul_nonneg (hvf i).1 (hvg i).1
      have hsqrt_le : √(vf i * vg i) ≤ τ :=
        (Real.sqrt_le_sqrt <| mul_le_mul
          (((hvf i).2.trans_eq (hinf_f' i)).trans
            (mul_le_of_le_one_left (influence_nonneg _ _) hle1))
          (((hvg i).2.trans_eq (hinf_g' i)).trans
            (mul_le_of_le_one_left (influence_nonneg _ _) hle1))
          (hvg i).1 (influence_nonneg _ _)).trans (hinf (e i))
      have hrew : vf i ^ (1 / (1 + ρ)) * vg i ^ (1 / (1 + ρ)) =
          √(vf i * vg i) ^ ((1 - ρ) / (1 + ρ)) * (√(vf i) * √(vg i)) := by
        rw [← Real.mul_rpow (hvf i).1 (hvg i).1, ← Real.sqrt_mul (hvf i).1,
          Real.sqrt_eq_rpow, ← Real.rpow_mul hprod0, ← Real.rpow_add' hprod0 (by positivity)]
        congr 1
        field_simp [h1p.ne']
        ring
      rw [hrew]
      gcongr
    · refine Real.le_sqrt_of_sq_le <| (Finset.sum_mul_sq_le_sq_mul_sq univ _ _).trans ?_
      simp_rw [Real.sq_sqrt (hvf _).1, Real.sq_sqrt (hvg _).1]
      rw [hsum_f, hsum_g, hvar_f', hvar_g']
      exact mul_le_mul (mul_le_of_le_one_left hVf hle1) (mul_le_of_le_one_left hVg hle1)
        (by positivity) hVf
  have hfin' := hfin.trans (mul_le_mul_of_nonneg_left hsum_le
    (mul_nonneg (discreteBorellConst_pos hρ0 hρ1).le (by positivity)))
  linarith

/-- Specialization of `optimize_eta_bound` to the Theorem 1 Borell exponents
`β = (1 - ρ) / (1 + ρ)`, `α = (5 - 3 ρ) / (1 + ρ)`. -/
private theorem optimize_eta_borell {E c A t ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hc : 2 ≤ c) (hA : 0 ≤ A) (ht : 0 ≤ t) (hE_triv : E ≤ 1 / 4)
    (hbound : ∀ η : ℝ, 0 < η → η ≤ 1 / 8 →
      E ≤ c * η + A * t ^ ((1 - ρ) / (1 + ρ)) * η ^ (-((5 - 3 * ρ) / (1 + ρ)))) :
    E ≤ 2 * c * (A / c) ^ ((1 + ρ) / (6 - 2 * ρ)) * t ^ ((1 - ρ) / (6 - 2 * ρ)) := by
  have h1p : (1 + ρ : ℝ) ≠ 0 := by linarith
  have h6 : (6 - 2 * ρ : ℝ) ≠ 0 := by linarith
  have hopt := optimize_eta_bound hc (div_pos (by linarith) (by linarith)) hA ht hE_triv hbound
  have he1 : 1 / (1 + (5 - 3 * ρ) / (1 + ρ)) = (1 + ρ) / (6 - 2 * ρ) := by
    field_simp [h1p, h6]
    ring
  have he2 : (1 - ρ) / (1 + ρ) / (1 + (5 - 3 * ρ) / (1 + ρ)) = (1 - ρ) / (6 - 2 * ρ) := by
    field_simp [h1p, h6]
    ring
  rwa [he1, he2] at hopt

/-- **Theorem 1 (Direct Discrete Two-Function Borell — Polynomial in Common Influence `τ`)**:
for every `0 < ρ < 1`, every finite cube `ι → Bool`, and all `f, g : (ι → Bool) → [0, 1]` with
common influence `√(Inf_i[f] Inf_i[g]) ≤ τ`,
`𝔼_x f x · T_ρ g x ≤ 𝔼_{(x, y) ~_ρ}[Λ_ρ(f x, g y)] ≤ Λ_ρ(𝔼 f, 𝔼 g) +`
`8 (A₂*(ρ) √(Var[f] Var[g]) / 4)^{(1+ρ)/(6-2ρ)} τ^{(1-ρ)/(6-2ρ)}`
with zero invariance smoothing loss. -/
theorem discreteTwoFunctionBorell_poly {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ τ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hτ0 : 0 ≤ τ)
    {f g : (ι → Bool) → ℝ} (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hg : ∀ x, g x ∈ Icc (0 : ℝ) 1)
    (hinf : ∀ i, √(influence i f * influence i g) ≤ τ) :
    𝔼 x, f x * noiseOp ρ g x ≤
      (𝔼 x, bernoulliAverage ((1 - ρ) / 2) fun P => gaussianQuadrant ρ (f x) (g (x + P))) ∧
    (𝔼 x, bernoulliAverage ((1 - ρ) / 2) fun P => gaussianQuadrant ρ (f x) (g (x + P))) ≤
      gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, g x) +
        8 * (discreteBorellConst ρ *
            √((𝔼 x, (f x - 𝔼 y, f y) ^ 2) * (𝔼 x, (g x - 𝔼 y, g y) ^ 2)) / 4) ^
          ((1 + ρ) / (6 - 2 * ρ)) * τ ^ ((1 - ρ) / (6 - 2 * ρ)) := by
  refine ⟨expect_mul_noiseOp_le_correlated_gaussianQuadrant hρ0.le hρ1.le hf hg, ?_⟩
  have hopt := optimize_eta_borell hρ0 hρ1 (c := 4) (by norm_num)
    (mul_nonneg (discreteBorellConst_pos hρ0 hρ1).le (sqrt_nonneg _)) hτ0
    (correlated_gaussianQuadrant_sub_le_quarter hρ0.le hρ1.le hf hg) fun η hη0 hη8 =>
      (discreteTwoFunctionBorell_eta_bound hρ0 hρ1 hτ0 hη0 hη8 hf hg hinf).trans <|
        add_le_add_left (by split_ifs <;> linarith) _
  rw [show (2 : ℝ) * 4 = 8 by norm_num] at hopt
  exact sub_le_iff_le_add'.1 hopt

/-- **Theorem 1 (Single-function `[0, 1]`-valued Majority is Stablest — Polynomial in `τ`)**:
for `0 < ρ < 1`, `0 ≤ τ`, and `f : (ι → Bool) → [0, 1]` with `∀ i, Inf_i[f] ≤ τ`,
`Stab_ρ[f] ≤ Λ_ρ(𝔼 f, 𝔼 f) + 8 (A₂*(ρ) / 16)^{(1+ρ)/(6-2ρ)} τ^{(1-ρ)/(6-2ρ)}`. -/
theorem discreteMajorityIsStablest_poly {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ τ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hτ0 : 0 ≤ τ)
    {f : (ι → Bool) → ℝ} (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (hinf : ∀ i, influence i f ≤ τ) :
    noiseStability ρ f ≤
      gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, f x) +
        8 * (discreteBorellConst ρ / 16) ^ ((1 + ρ) / (6 - 2 * ρ)) *
          τ ^ ((1 - ρ) / (6 - 2 * ρ)) := by
  have htwo := discreteTwoFunctionBorell_poly hρ0 hρ1 hτ0 hf hf fun i =>
    (Real.sqrt_mul_self (influence_nonneg i f)).le.trans (hinf i)
  have hvar : √((𝔼 x, (f x - 𝔼 y, f y) ^ 2) * (𝔼 x, (f x - 𝔼 y, f y) ^ 2)) ≤ 1 / 4 :=
    (Real.sqrt_mul_self (expect_nonneg fun _ _ => sq_nonneg _)).le.trans
      (variance_le_quarter_of_mem_Icc hf)
  have hA := (discreteBorellConst_pos hρ0 hρ1).le
  have hle : discreteBorellConst ρ *
      √((𝔼 x, (f x - 𝔼 y, f y) ^ 2) * (𝔼 x, (f x - 𝔼 y, f y) ^ 2)) / 4 ≤
      discreteBorellConst ρ / 16 := by
    linarith [mul_le_mul_of_nonneg_left hvar hA]
  refine (htwo.1.trans htwo.2).trans ?_
  gcongr
  exact div_nonneg (by linarith) (by linarith)

/-- **Theorem 1 (Balanced `[-1, 1]`-valued Majority is Stablest with sharpened balanced constant)**:
for `0 < ρ < 1`, `0 ≤ τ`, and balanced `F : (ι → Bool) → [-1, 1]` (`𝔼 F = 0`) with
`∀ i, Inf_i[F] ≤ τ`,
`Stab_ρ[F] ≤ (2 / π) arcsin ρ + 16 (A₂*(ρ) / 8)^{(1+ρ)/(6-2ρ)} (τ / 4)^{(1-ρ)/(6-2ρ)}`. -/
theorem discreteMajorityIsStablest_balanced_poly {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ τ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hτ0 : 0 ≤ τ)
    {F : (ι → Bool) → ℝ} (hF : ∀ x, F x ∈ Icc (-1 : ℝ) 1) (hmean : (𝔼 x, F x) = 0)
    (hinf : ∀ i, influence i F ≤ τ) :
    noiseStability ρ F ≤
      2 / π * arcsin ρ +
        16 * (discreteBorellConst ρ / 8) ^ ((1 + ρ) / (6 - 2 * ρ)) *
          (τ / 4) ^ ((1 - ρ) / (6 - 2 * ρ)) := by
  set f : (ι → Bool) → ℝ := fun x => (1 + F x) / 2
  have hf (x : ι → Bool) : (1 + F x) / 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [(hF x).1], by linarith [(hF x).2]⟩
  have hmean_f : (𝔼 x, f x) = 1 / 2 := by
    simp only [f]
    rw [← expect_div, expect_add_distrib, Fintype.expect_const, hmean, add_zero]
  have hinf_f (i : ι) : influence i f ≤ τ / 4 := by
    have heq : influence i f = influence i F / 4 := by
      simp only [influence, derivative, f, expect_div]
      exact Finset.expect_congr rfl fun x _ => by ring
    linarith [hinf i]
  have hstab_eq : noiseStability ρ F = 4 * noiseStability ρ f - 1 := by
    have hF_eq : F = fun x => 2 * f x - 1 :=
      funext fun x => (by ring : F x = 2 * ((1 + F x) / 2) - 1)
    rw [hF_eq, noiseStability, noiseStability]
    simp_rw [noiseOp_sub, noiseOp_const_mul, noiseOp_const]
    have hstep (x : ι → Bool) : (2 * f x - 1) * (2 * noiseOp ρ f x - 1) =
        4 * (f x * noiseOp ρ f x) - 2 * f x - 2 * noiseOp ρ f x + 1 := by ring
    simp only [hstep, expect_add_distrib, expect_sub_distrib, ← mul_expect,
      Fintype.expect_const, expect_noiseOp, hmean_f]
    ring
  have hA := (discreteBorellConst_pos hρ0 hρ1).le
  have hopt := optimize_eta_borell hρ0 hρ1 (c := 2) le_rfl
    (by positivity : 0 ≤ discreteBorellConst ρ * (1 / 4))
    (by linarith : 0 ≤ τ / 4) (correlated_gaussianQuadrant_sub_le_quarter hρ0.le hρ1.le hf hf)
    fun η hη0 hη8 => by
      have hb := discreteTwoFunctionBorell_eta_bound hρ0 hρ1 (by linarith : 0 ≤ τ / 4) hη0 hη8
        hf hf fun i => (Real.sqrt_mul_self (influence_nonneg i f)).le.trans (hinf_f i)
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hmean_f, hmean_f⟩)] at hb
      refine hb.trans ?_
      gcongr
      exact (Real.sqrt_mul_self (expect_nonneg fun _ _ => sq_nonneg _)).le.trans
        (variance_le_quarter_of_mem_Icc hf)
  rw [show discreteBorellConst ρ * (1 / 4) / 2 = discreteBorellConst ρ / 8 by ring, hmean_f] at hopt
  have hle := expect_mul_noiseOp_le_correlated_gaussianQuadrant hρ0.le hρ1.le hf hf
  have hquad_half : 4 * gaussianQuadrant ρ (1 / 2) (1 / 2) - 1 = 2 / π * arcsin ρ := by
    rw [gaussianQuadrant_half_half (abs_le.2 ⟨by linarith, hρ1.le⟩),
      arccos_eq_pi_div_two_sub_arcsin]
    field_simp [pi_ne_zero]
    ring
  change noiseStability ρ f ≤ _ at hle
  linarith

/-! ### Theorem 2: Zero-`κ` Direct Discrete Bound (Clean `ρ → 0⁺` Behavior) -/

/-- Fixed-`η` zero-`κ` bound prior to optimizing over `η ∈ (0, 1 / 8]`. -/
private theorem discreteZeroKappa_eta_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ τ η : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hτ0 : 0 ≤ τ) (hη0 : 0 < η) (hη8 : η ≤ 1 / 8)
    {f g : (ι → Bool) → ℝ} (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hg : ∀ x, g x ∈ Icc (0 : ℝ) 1)
    (hrel : g = f ∨ g = fun y => 1 - f (fun i => !y i)) (hinf : ∀ i, influence i f ≤ τ) :
    let θ₁ := (1 - ρ ^ 2) / (3 * (1 + ρ ^ 2))
    (𝔼 x, bernoulliAverage ((1 - ρ) / 2) fun P => gaussianQuadrant ρ (f x) (g (x + P))) -
      gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, g x) ≤
    4 * η + ((2 : ℝ) ^ θ₁ * ρ * (𝔼 x, (f x - 𝔼 y, f y) ^ 2) /
      (1 - ρ ^ 2) ^ ((1 + 4 * θ₁) / 2) * τ ^ θ₁) * η ^ (-(1 + 2 * θ₁)) := by
  intro θ₁
  have h1ρ2 : 0 < 1 - ρ ^ 2 := by nlinarith
  have hθ0 : 0 < θ₁ := div_pos h1ρ2 (by positivity)
  set Vf := 𝔼 x, (f x - 𝔼 y, f y) ^ 2
  have hVf : 0 ≤ Vf := expect_nonneg fun _ _ => sq_nonneg _
  obtain ⟨hf', hg', hvar_f', _, hinf_f', _, hshift⟩ :=
    boundary_reg_shift_fin hρ0.le hρ1.le hη0.le (by linarith) hf hg
  set e := (Fintype.equivFin ι).symm
  obtain ⟨vf, hvf, hsum_f, hfin⟩ :=
    discreteZeroKappa_eta_fin hρ0 hρ1 hη0 hη8 (Fintype.card ι) _ _ hf' hg' <| by
      rcases hrel with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (funext fun y => by ring)
  have hsum_le : ∑ i, vf i ^ (1 + θ₁) ≤ Vf * τ ^ θ₁ := by
    refine ((Finset.sum_le_sum fun i _ => ?_).trans_eq (by rw [← sum_mul, hsum_f, hvar_f'])).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hVf (by nlinarith))
        (Real.rpow_nonneg hτ0 _))
    have hvi0 := (hvf i).1
    have hle : vf i ≤ τ :=
      (((hvf i).2.trans_eq (hinf_f' i)).trans
        (mul_le_of_le_one_left (influence_nonneg _ _) (by nlinarith))).trans (hinf (e i))
    rw [Real.rpow_add' hvi0 (by linarith), Real.rpow_one]
    gcongr
  have hfin' : _ ≤ ((2 : ℝ) ^ θ₁ * ρ * Vf / (1 - ρ ^ 2) ^ ((1 + 4 * θ₁) / 2) * τ ^ θ₁) *
      η ^ (-(1 + 2 * θ₁)) :=
    hfin.trans <| (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq <| by
      change (2 : ℝ) ^ θ₁ * (ρ / (√(1 - ρ ^ 2) ^ (1 + 4 * θ₁) * η ^ (1 + 2 * θ₁))) *
          (Vf * τ ^ θ₁) = _
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h1ρ2.le, Real.rpow_neg hη0.le,
        show (1 / 2 : ℝ) * (1 + 4 * θ₁) = (1 + 4 * θ₁) / 2 by ring]
      field_simp
  dsimp only at hshift
  split_ifs at hshift <;> linarith

/-- Internal shared proof of Theorem 2 for both `g = f` and `g(y) = 1 - f(!y)`. -/
private theorem discreteZeroKappa_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ τ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hτ0 : 0 ≤ τ)
    {f g : (ι → Bool) → ℝ} (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hg : ∀ x, g x ∈ Icc (0 : ℝ) 1)
    (hrel : g = f ∨ g = fun y => 1 - f (fun i => !y i))
    (hinf : ∀ i, influence i f ≤ τ) :
    let θ₁ := (1 - ρ ^ 2) / (3 * (1 + ρ ^ 2))
    (𝔼 x, bernoulliAverage ((1 - ρ) / 2) fun P => gaussianQuadrant ρ (f x) (g (x + P))) ≤
      gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, g x) +
        8 * ((2 : ℝ) ^ (θ₁ - 2) * ρ * (𝔼 x, (f x - 𝔼 y, f y) ^ 2) /
            (1 - ρ ^ 2) ^ ((1 + 4 * θ₁) / 2)) ^ (1 / (2 * (1 + θ₁))) *
          τ ^ ((1 - ρ ^ 2) / (4 * (2 + ρ ^ 2))) := by
  intro θ₁
  have h1ρ2 : 0 < 1 - ρ ^ 2 := by nlinarith
  have hθ0 : 0 < θ₁ := div_pos h1ρ2 (by positivity)
  set Vf := 𝔼 x, (f x - 𝔼 y, f y) ^ 2
  have hVf : 0 ≤ Vf := expect_nonneg fun _ _ => sq_nonneg _
  have hopt := optimize_eta_bound (c := 4)
    (A := (2 : ℝ) ^ θ₁ * ρ * Vf / (1 - ρ ^ 2) ^ ((1 + 4 * θ₁) / 2))
    (t := τ) (β := θ₁) (α := 1 + 2 * θ₁) (by norm_num) (by linarith) (by positivity) hτ0
    (correlated_gaussianQuadrant_sub_le_quarter hρ0.le hρ1.le hf hg)
    fun η hη0 hη8 => discreteZeroKappa_eta_bound hρ0 hρ1 hτ0 hη0 hη8 hf hg hrel hinf
  have he1 : 1 / (1 + (1 + 2 * θ₁)) = 1 / (2 * (1 + θ₁)) := congrArg (1 / ·) (by ring)
  have he2 : θ₁ / (1 + (1 + 2 * θ₁)) = (1 - ρ ^ 2) / (4 * (2 + ρ ^ 2)) := by
    have hden : (1 + (1 + 2 * θ₁) : ℝ) ≠ 0 := by linarith
    simp only [θ₁] at hden ⊢
    field_simp [hden]
    ring
  have hA4 : (2 : ℝ) ^ θ₁ * ρ * Vf / (1 - ρ ^ 2) ^ ((1 + 4 * θ₁) / 2) / 4 =
      (2 : ℝ) ^ (θ₁ - 2) * ρ * Vf / (1 - ρ ^ 2) ^ ((1 + 4 * θ₁) / 2) := by
    rw [Real.rpow_sub two_pos, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
    ring
  rw [he1, he2, hA4] at hopt
  linarith

/-- **Theorem 2 (4-Line Zero-`κ` Direct Discrete Majority is Stablest — Clean `ρ → 0⁺` Behavior)**:
for `0 < ρ < 1`, `0 ≤ τ`, and `f : (ι → Bool) → [0, 1]` with `∀ i, Inf_i[f] ≤ τ`, setting
`θ₁ = (1 - ρ²) / (3 (1 + ρ²))`,
`Stab_ρ[f] ≤ 𝔼_{(x,y)~_ρ}[Λ_ρ(f x, f y)] ≤ Λ_ρ(𝔼 f, 𝔼 f) +`
`8 (2^{θ₁ - 2} ρ Var[f] / (1 - ρ²)^{(1 + 4θ₁)/2})^{1 / (2(1 + θ₁))} τ^{(1 - ρ²)/(4(2 + ρ²))}`.
As `ρ → 0⁺`, the prefactor vanishes as `O(ρ^{3/8})` and the exponent approaches `1 / 8`. -/
theorem discreteMajorityIsStablest_zeroKappa {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ τ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hτ0 : 0 ≤ τ)
    {f : (ι → Bool) → ℝ} (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (hinf : ∀ i, influence i f ≤ τ) :
    let θ₁ := (1 - ρ ^ 2) / (3 * (1 + ρ ^ 2))
    noiseStability ρ f ≤
      (𝔼 x, bernoulliAverage ((1 - ρ) / 2) fun P => gaussianQuadrant ρ (f x) (f (x + P))) ∧
    (𝔼 x, bernoulliAverage ((1 - ρ) / 2) fun P => gaussianQuadrant ρ (f x) (f (x + P))) ≤
      gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, f x) +
        8 * ((2 : ℝ) ^ (θ₁ - 2) * ρ * (𝔼 x, (f x - 𝔼 y, f y) ^ 2) /
            (1 - ρ ^ 2) ^ ((1 + 4 * θ₁) / 2)) ^ (1 / (2 * (1 + θ₁))) *
          τ ^ ((1 - ρ ^ 2) / (4 * (2 + ρ ^ 2))) :=
  ⟨expect_mul_noiseOp_le_correlated_gaussianQuadrant hρ0.le hρ1.le hf hf,
    discreteZeroKappa_aux hρ0 hρ1 hτ0 hf hf (Or.inl rfl) hinf⟩

/-! ### Corollary 3: Negative Correlation `ρ ∈ (-1, 0)` (MAX-CUT Regime) -/

/-- Negating the correlation flips `g(y) = 1 - f(!y)`:
`Stab_{-r}[f] = 𝔼 f - 𝔼_x f x · T_r g x`, with `𝔼 g = 1 - 𝔼 f`, `Var[g] = Var[f]`, and
`Inf_i[g] = Inf_i[f]`. -/
private theorem neg_rho_reduction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ℝ) (f : (ι → Bool) → ℝ) :
    let g : (ι → Bool) → ℝ := fun y => 1 - f (fun i => !y i)
    noiseStability (-r) f = (𝔼 x, f x) - 𝔼 x, f x * noiseOp r g x ∧
      (𝔼 x, g x) = 1 - (𝔼 x, f x) ∧
      (𝔼 x, (g x - 𝔼 y, g y) ^ 2) = 𝔼 x, (f x - 𝔼 y, f y) ^ 2 ∧
      (∀ i, influence i g = influence i f) := by
  intro g
  have hT (x : ι → Bool) : noiseOp (-r) f x = 1 - noiseOp r g x := by
    rw [noiseOp, show (1 - -r) / 2 = 1 - (1 - r) / 2 by ring, bernoulliAverage_one_sub]
    have hpt : (fun P : ι → Bool => f (x + fun i => !P i)) = fun P => 1 - g (x + P) :=
      funext fun P => by
        have hnot : (x + fun i => !P i) = fun i => !(x + P) i := funext fun i => by
          simp only [Pi.add_apply, Bool.add_eq_xor]
          cases x i <;> cases P i <;> rfl
        simp only [g, hnot, sub_sub_cancel]
    rw [hpt, bernoulliAverage_sub, bernoulliAverage_const, noiseOp]
  have hmean : (𝔼 x, g x) = 1 - 𝔼 x, f x := by
    simp only [g, expect_sub_distrib, Fintype.expect_const, Fintype.expect_comp_not]
  refine ⟨by simp only [noiseStability, hT, mul_sub, mul_one, expect_sub_distrib], hmean,
    (Finset.expect_congr rfl fun x _ => by
      rw [hmean]
      dsimp only [g]
      ring).trans (Fintype.expect_comp_not fun x => (f x - 𝔼 y, f y) ^ 2),
    fun i => ?_⟩
  have hd (x : ι → Bool) : derivative i g x = derivative i f (fun j => !x j) := by
    have hu (b : Bool) : (fun j => !(Function.update x i b j)) =
        Function.update (fun j => !x j) i (!b) :=
      funext fun j => by simp [Function.update_apply, apply_ite Bool.not]
    simp only [derivative, g, hu, Bool.not_false, Bool.not_true]
    ring
  simp only [influence, hd]
  exact Fintype.expect_comp_not fun x => derivative i f x ^ 2

private theorem one_sub_comp_not_mem_Icc {ι : Type*} {f : (ι → Bool) → ℝ}
    (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) (y : ι → Bool) :
    1 - f (fun i => !y i) ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (hf (fun i => !y i)).2, by linarith [(hf (fun i => !y i)).1]⟩

private theorem neg_rho_lower_of_upper {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ B : ℝ} (hρm : -1 < ρ) (hρ0 : ρ < 0) {f : (ι → Bool) → ℝ}
    (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (hle : (𝔼 x, f x * noiseOp (-ρ) (fun y => 1 - f (fun i => !y i)) x) ≤
      gaussianQuadrant (-ρ) (𝔼 x, f x) (1 - 𝔼 x, f x) + B) :
    gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, f x) - B ≤ noiseStability ρ f := by
  have hmf := expect_mem_Icc hf
  have hstab := (neg_rho_reduction (-ρ) f).1
  have hrefl := gaussianQuadrant_neg (ρ := -ρ) (abs_le.2 ⟨by linarith, by linarith⟩) hmf.1 hmf.2
    (𝔼 x, f x)
  rw [neg_neg] at hstab hrefl
  linarith

/-- **Corollary 3a (Negative Correlation `-1 < ρ < 0` — Theorem 1 MAX-CUT Bound)**:
writing `r = -ρ ∈ (0, 1)`, for every `f : (ι → Bool) → [0, 1]` with `∀ i, Inf_i[f] ≤ τ`,
`Stab_ρ[f] ≥ Λ_ρ(𝔼 f, 𝔼 f) - 8 (A₂*(r) Var[f] / 4)^{(1+r)/(6-2r)} τ^{(1-r)/(6-2r)}`. -/
theorem discreteMajorityIsStablest_neg_rho_poly {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ τ : ℝ} (hρm : -1 < ρ) (hρ0 : ρ < 0) (hτ0 : 0 ≤ τ)
    {f : (ι → Bool) → ℝ} (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (hinf : ∀ i, influence i f ≤ τ) :
    let r := -ρ
    gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, f x) -
        8 * (discreteBorellConst r * (𝔼 x, (f x - 𝔼 y, f y) ^ 2) / 4) ^
          ((1 + r) / (6 - 2 * r)) * τ ^ ((1 - r) / (6 - 2 * r)) ≤
      noiseStability ρ f := by
  intro r
  obtain ⟨_, hmean, hvar, hinf_g⟩ := neg_rho_reduction r f
  have htwo := discreteTwoFunctionBorell_poly (neg_pos.2 hρ0) (by linarith : r < 1) hτ0 hf
    (one_sub_comp_not_mem_Icc hf) fun i => by
      simpa only [hinf_g i, Real.sqrt_mul_self (influence_nonneg i f)] using hinf i
  have hle := htwo.1.trans htwo.2
  rw [hvar, hmean, Real.sqrt_mul_self (expect_nonneg fun _ _ => sq_nonneg _)] at hle
  exact neg_rho_lower_of_upper hρm hρ0 hf hle

/-- **Corollary 3b (Negative Correlation `-1 < ρ < 0` — Theorem 2 Zero-`κ` Bound)**:
writing `r = -ρ ∈ (0, 1)` and `θ₁ = (1 - r²) / (3 (1 + r²))`, the matching zero-`κ` lower bound
holds for negative `ρ` (using the two-function zero-`κ` bound on `(f, 1 - f ∘ !)`). -/
theorem discreteMajorityIsStablest_neg_rho_zeroKappa {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ τ : ℝ} (hρm : -1 < ρ) (hρ0 : ρ < 0) (hτ0 : 0 ≤ τ)
    {f : (ι → Bool) → ℝ} (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (hinf : ∀ i, influence i f ≤ τ) :
    let r := -ρ
    let θ₁ := (1 - r ^ 2) / (3 * (1 + r ^ 2))
    gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, f x) -
        8 * ((2 : ℝ) ^ (θ₁ - 2) * r * (𝔼 x, (f x - 𝔼 y, f y) ^ 2) /
            (1 - r ^ 2) ^ ((1 + 4 * θ₁) / 2)) ^ (1 / (2 * (1 + θ₁))) *
          τ ^ ((1 - r ^ 2) / (4 * (2 + r ^ 2))) ≤
      noiseStability ρ f := by
  intro r θ₁
  have hr0 : 0 < r := neg_pos.2 hρ0
  have hr1 : r < 1 := show -ρ < 1 by linarith
  set g : (ι → Bool) → ℝ := fun y => 1 - f (fun i => !y i)
  have hg : ∀ y, g y ∈ Icc (0 : ℝ) 1 := one_sub_comp_not_mem_Icc hf
  obtain ⟨_, hmean, _, _⟩ := neg_rho_reduction r f
  have hle := (expect_mul_noiseOp_le_correlated_gaussianQuadrant hr0.le hr1.le hf hg).trans
    (discreteZeroKappa_aux hr0 hr1 hτ0 hf hg (Or.inr rfl) hinf)
  rw [hmean] at hle
  exact neg_rho_lower_of_upper hρm hρ0 hf hle

/-! ### Corollary 4: Explicit Polynomial-in-`ε` Noisy-Influence Majority is Stablest -/

/-- Explicit smoothing parameter `δ(ρ, ε) = min (1 / 2) (2 e (1 - ρ) ε)` for the polynomial-in-`ε`
noisy-influence Majority is Stablest theorem. -/
@[expose] noncomputable def discreteMajorityIsStablestDelta (ρ ε : ℝ) : ℝ :=
  min (1 / 2) (2 * Real.exp 1 * (1 - ρ) * ε)

/-- Explicit **polynomial-in-`ε`** stable-influence threshold
`τ(ρ, ε) = (ε / 16)^{(6 - 2ρ)/(1 - ρ)} (16 / A₂*(ρ))^{(1 + ρ)/(1 - ρ)}` for `0 < ρ < 1`, `ε > 0`.
-/
@[expose] noncomputable def discreteMajorityIsStablestTau (ρ ε : ℝ) : ℝ :=
  (ε / 16) ^ ((6 - 2 * ρ) / (1 - ρ)) * (16 / discreteBorellConst ρ) ^ ((1 + ρ) / (1 - ρ))

theorem discreteMajorityIsStablestDelta_pos {ρ ε : ℝ} (hρ1 : ρ < 1) (hε : 0 < ε) :
    0 < discreteMajorityIsStablestDelta ρ ε := by
  unfold discreteMajorityIsStablestDelta
  have : 0 < 1 - ρ := sub_pos.2 hρ1
  exact lt_min (by norm_num) (by positivity)

theorem discreteMajorityIsStablestDelta_le_half (ρ ε : ℝ) :
    discreteMajorityIsStablestDelta ρ ε ≤ 1 / 2 :=
  min_le_left _ _

theorem discreteMajorityIsStablestTau_pos {ρ ε : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε : 0 < ε) :
    0 < discreteMajorityIsStablestTau ρ ε := by
  unfold discreteMajorityIsStablestTau
  have hA := discreteBorellConst_pos hρ0 hρ1
  positivity

/-- Elementary bound `k r^k ≤ 1 / (e (1 - r))` for `0 < r < 1` and `k : ℕ`. -/
private theorem natCast_mul_pow_le_inv_exp_one_sub {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (k : ℕ) :
    (k : ℝ) * r ^ k ≤ 1 / (Real.exp 1 * (1 - r)) := by
  have h1r : 0 < 1 - r := sub_pos.2 hr1
  rw [le_div_iff₀ (by positivity)]
  calc (k : ℝ) * r ^ k * (rexp 1 * (1 - r))
      = ((k : ℝ) * (1 - r)) * rexp 1 * r ^ k := by ring
    _ ≤ rexp ((k : ℝ) * (1 - r) - 1) * rexp 1 * rexp (-(1 - r)) ^ k := by
        gcongr
        · linarith [add_one_le_exp ((k : ℝ) * (1 - r) - 1)]
        · linarith [add_one_le_exp (-(1 - r))]
    _ = 1 := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
        convert Real.exp_zero
        ring

/-- Smoothing loss bound `|Stab_ρ[f] - Stab_ρ[T_{√(1 - δ)} f]| ≤ δ / (4 e (1 - |ρ|))` for
`0 < |ρ| < 1`, `0 ≤ δ ≤ 1`, and `f ∈ [0, 1]`. -/
private theorem abs_noiseStability_sub_sqrt_noiseOp_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ δ : ℝ} (hρ0 : ρ ≠ 0) (hρ1 : |ρ| < 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {f : (ι → Bool) → ℝ} (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    |noiseStability ρ f - noiseStability ρ (noiseOp (√(1 - δ)) f)| ≤
      δ / (4 * Real.exp 1 * (1 - |ρ|)) := by
  have h1δ : 0 ≤ 1 - δ := sub_nonneg.2 hδ1
  have hr0 : 0 < |ρ| := abs_pos.2 hρ0
  have h1r : 0 < 1 - |ρ| := sub_pos.2 hρ1
  have hdiff : noiseStability ρ f - noiseStability ρ (noiseOp (√(1 - δ)) f) =
      ∑ S with S ≠ ∅, ρ ^ #S * (1 - (1 - δ) ^ #S) * fourierCoeff f S ^ 2 := by
    rw [noiseStability_eq_sum, noiseStability_eq_sum, ← sum_sub_distrib,
      ← sum_subset (filter_subset (· ≠ ∅) univ)]
    · refine sum_congr rfl fun S _ => ?_
      rw [fourierCoeff_noiseOp, mul_pow, ← pow_mul, mul_comm #S 2, pow_mul, Real.sq_sqrt h1δ]
      ring
    · intro S _ hS
      obtain rfl : S = ∅ := by simpa using hS
      simp [expect_noiseOp]
  rw [hdiff]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ S with S ≠ ∅, |ρ ^ #S * (1 - (1 - δ) ^ #S) * fourierCoeff f S ^ 2|
      ≤ ∑ S with S ≠ ∅, (δ / (rexp 1 * (1 - |ρ|))) * fourierCoeff f S ^ 2 := by
        refine sum_le_sum fun S _ => ?_
        rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (sq_nonneg (fourierCoeff f S)),
          abs_of_nonneg (sub_nonneg.2 (pow_le_one₀ h1δ (by linarith)))]
        gcongr
        have h1 : 1 - (1 - δ) ^ #S ≤ (#S : ℝ) * δ := by
          linarith [one_add_mul_sub_le_pow (by linarith : (-1 : ℝ) ≤ 1 - δ) #S]
        calc |ρ| ^ #S * (1 - (1 - δ) ^ #S)
            ≤ |ρ| ^ #S * ((#S : ℝ) * δ) := mul_le_mul_of_nonneg_left h1 (pow_nonneg hr0.le #S)
          _ = δ * ((#S : ℝ) * |ρ| ^ #S) := by ring
          _ ≤ δ * (1 / (rexp 1 * (1 - |ρ|))) :=
              mul_le_mul_of_nonneg_left (natCast_mul_pow_le_inv_exp_one_sub hr0 hρ1 #S) hδ0
          _ = δ / (rexp 1 * (1 - |ρ|)) := by ring
    _ = (δ / (rexp 1 * (1 - |ρ|))) * ∑ S with S ≠ ∅, fourierCoeff f S ^ 2 := (mul_sum _ _ _).symm
    _ ≤ (δ / (rexp 1 * (1 - |ρ|))) * (1 / 4) := by
        gcongr
        rw [← expect_sub_expect_sq_eq_sum_fourierCoeff_sq]
        exact variance_le_quarter_of_mem_Icc hf
    _ = δ / (4 * rexp 1 * (1 - |ρ|)) := by rw [div_mul_div_comm, mul_one, mul_comm _ 4, mul_assoc]

private theorem noiseOp_mem_Icc {ι : Type*} [Fintype ι] [DecidableEq ι] {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσ1 : σ ≤ 1) {f : (ι → Bool) → ℝ} (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1) (x : ι → Bool) :
    noiseOp σ f x ∈ Icc (0 : ℝ) 1 :=
  ⟨noiseOp_nonneg (by linarith) hσ1 (fun y => (hf y).1) x, by
    linarith [noiseOp_nonneg (by linarith : -1 ≤ σ) hσ1 (fun y => sub_nonneg.2 (hf y).2) x,
      noiseOp_sub σ (fun _ => (1 : ℝ)) f x, noiseOp_const σ (1 : ℝ) x]⟩

private theorem influence_sqrt_noiseOp_le_stableInfluence {ι : Type*} [Fintype ι] [DecidableEq ι]
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (i : ι) (f : (ι → Bool) → ℝ) :
    influence i (noiseOp (√(1 - δ)) f) ≤ stableInfluence (1 - δ) i f := by
  have h1δ : 0 ≤ 1 - δ := sub_nonneg.2 hδ1
  rw [influence_eq_sum_fourierCoeff_sq, stableInfluence_eq_sum]
  refine sum_le_sum fun S _ => ?_
  rw [fourierCoeff_noiseOp, mul_pow, ← pow_mul, mul_comm #S 2, pow_mul, Real.sq_sqrt h1δ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h1δ (by linarith) (Nat.sub_le #S 1))
    (sq_nonneg _)

private theorem discreteTau_eval_eq_half {ρ ε : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε : 0 < ε) :
    8 * (discreteBorellConst ρ / 16) ^ ((1 + ρ) / (6 - 2 * ρ)) *
      (discreteMajorityIsStablestTau ρ ε) ^ ((1 - ρ) / (6 - 2 * ρ)) = ε / 2 := by
  have h1m : 0 < 1 - ρ := sub_pos.2 hρ1
  have h6 : 0 < 6 - 2 * ρ := by linarith
  have hA := discreteBorellConst_pos hρ0 hρ1
  unfold discreteMajorityIsStablestTau
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
    ← Real.rpow_mul (by positivity),
    show (6 - 2 * ρ) / (1 - ρ) * ((1 - ρ) / (6 - 2 * ρ)) = 1 by field_simp [h1m.ne', h6.ne'],
    show (1 + ρ) / (1 - ρ) * ((1 - ρ) / (6 - 2 * ρ)) = (1 + ρ) / (6 - 2 * ρ) by
      field_simp [h1m.ne', h6.ne'],
    Real.rpow_one, mul_comm (ε / 16), ← mul_assoc, mul_assoc 8,
    ← Real.mul_rpow (by positivity) (by positivity),
    show discreteBorellConst ρ / 16 * (16 / discreteBorellConst ρ) = 1 by field_simp [hA.ne'],
    Real.one_rpow]
  ring

private theorem stableInfluence_smoothing_data {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ ε : ℝ} (hρ0 : ρ ≠ 0) (hρ1 : |ρ| < 1) (hε : 0 < ε)
    {f : (ι → Bool) → ℝ} (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (hinf : ∀ i, stableInfluence (1 - discreteMajorityIsStablestDelta |ρ| ε) i f ≤
      discreteMajorityIsStablestTau |ρ| ε) :
    let g := noiseOp (√(1 - discreteMajorityIsStablestDelta |ρ| ε)) f
    (∀ x, g x ∈ Icc (0 : ℝ) 1) ∧
      (𝔼 x, g x) = (𝔼 x, f x) ∧
      |noiseStability ρ f - noiseStability ρ g| ≤ ε / 2 ∧
      (∀ i, influence i g ≤ discreteMajorityIsStablestTau |ρ| ε) := by
  intro g
  set δ := discreteMajorityIsStablestDelta |ρ| ε
  have hδ0 : 0 < δ := discreteMajorityIsStablestDelta_pos hρ1 hε
  have hδ1 : δ ≤ 1 := (discreteMajorityIsStablestDelta_le_half |ρ| ε).trans (by norm_num)
  have hδ_le : δ ≤ 2 * rexp 1 * (1 - |ρ|) * ε := min_le_right _ _
  have hloss := abs_noiseStability_sub_sqrt_noiseOp_le hρ0 hρ1 hδ0.le hδ1 hf
  refine ⟨noiseOp_mem_Icc (sqrt_nonneg _) (Real.sqrt_le_one.2 (by linarith)) hf,
    expect_noiseOp _ f,
    hloss.trans <| (div_le_iff₀ (mul_pos (mul_pos (by norm_num) (exp_pos 1)) (sub_pos.2 hρ1))).2
      (by linarith),
    fun i => (influence_sqrt_noiseOp_le_stableInfluence hδ0.le hδ1 i f).trans (hinf i)⟩

/-- **Corollary 4a (Polynomial-in-`ε` Noisy-Influence Majority is Stablest, `0 < ρ < 1`)**:
with `δ = min (1 / 2) (2 e (1 - ρ) ε)` and explicit polynomial
`τ(ρ, ε) = (ε / 16)^{(6 - 2ρ)/(1 - ρ)} (16 / A₂*(ρ))^{(1 + ρ)/(1 - ρ)}`,
every `f : (ι → Bool) → [0, 1]` with `∀ i, Inf_i^{(1 - δ)}[f] ≤ τ(ρ, ε)` satisfies
`Stab_ρ[f] ≤ Λ_ρ(𝔼 f, 𝔼 f) + ε`. -/
theorem discreteMajorityIsStablest_stableInfluence_poly {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ ε : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε : 0 < ε)
    {f : (ι → Bool) → ℝ} (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (hinf : ∀ i, stableInfluence (1 - discreteMajorityIsStablestDelta ρ ε) i f ≤
      discreteMajorityIsStablestTau ρ ε) :
    noiseStability ρ f ≤ gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, f x) + ε := by
  have habs : |ρ| = ρ := abs_of_pos hρ0
  obtain ⟨hg, hmean_g, hloss, hinf_g⟩ := stableInfluence_smoothing_data hρ0.ne'
    (by rwa [habs]) hε hf (by simpa only [habs] using hinf)
  simp only [habs] at hg hmean_g hloss hinf_g
  have hmain := discreteMajorityIsStablest_poly hρ0 hρ1
    (discreteMajorityIsStablestTau_pos hρ0 hρ1 hε).le hg hinf_g
  rw [hmean_g, discreteTau_eval_eq_half hρ0 hρ1 hε] at hmain
  linarith [(abs_le.1 hloss).2]

/-- **Corollary 4b (Polynomial-in-`ε` Noisy-Influence Majority is Stablest, `-1 < ρ < 0`)**:
writing `r = -ρ ∈ (0, 1)`, every `f : (ι → Bool) → [0, 1]` with
`∀ i, Inf_i^{(1 - δ(r, ε))}[f] ≤ τ(r, ε)` satisfies `Stab_ρ[f] ≥ Λ_ρ(𝔼 f, 𝔼 f) - ε`. -/
theorem discreteMajorityIsStablest_neg_rho_stableInfluence_poly {ι : Type*} [Fintype ι]
    [DecidableEq ι] {ρ ε : ℝ} (hρm : -1 < ρ) (hρ0 : ρ < 0) (hε : 0 < ε)
    {f : (ι → Bool) → ℝ} (hf : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (hinf : ∀ i, stableInfluence (1 - discreteMajorityIsStablestDelta (-ρ) ε) i f ≤
      discreteMajorityIsStablestTau (-ρ) ε) :
    gaussianQuadrant ρ (𝔼 x, f x) (𝔼 x, f x) - ε ≤ noiseStability ρ f := by
  set r := -ρ
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by linarith
  have habs : |ρ| = r := abs_of_neg hρ0
  obtain ⟨hg, hmean_g, hloss, hinf_g⟩ := stableInfluence_smoothing_data hρ0.ne
    (by rwa [habs]) hε hf (by simpa only [habs] using hinf)
  simp only [habs] at hg hmean_g hloss hinf_g
  have hneg := discreteMajorityIsStablest_neg_rho_poly hρm hρ0
    (discreteMajorityIsStablestTau_pos hr0 hr1 hε).le hg hinf_g
  set g := noiseOp (√(1 - discreteMajorityIsStablestDelta r ε)) f
  have hvar_bound :
      8 * (discreteBorellConst r * (𝔼 x, (g x - 𝔼 y, g y) ^ 2) / 4) ^ ((1 + r) / (6 - 2 * r)) *
        discreteMajorityIsStablestTau r ε ^ ((1 - r) / (6 - 2 * r)) ≤ ε / 2 := by
    rw [← discreteTau_eval_eq_half hr0 hr1 hε]
    have hA := (discreteBorellConst_pos hr0 hr1).le
    have hτ := (discreteMajorityIsStablestTau_pos hr0 hr1 hε).le
    have hle : discreteBorellConst r * (𝔼 x, (g x - 𝔼 y, g y) ^ 2) / 4 ≤
        discreteBorellConst r / 16 := by nlinarith [variance_le_quarter_of_mem_Icc hg]
    gcongr
    exact div_nonneg (by linarith) (by linarith)
  dsimp only at hneg
  rw [hmean_g] at hneg hvar_bound
  linarith [(abs_le.1 hloss).1]

end Cslib.BitString
