/-
Copyright (c) 2026 Alex Kontorovich, Terence Tao, PrimeNumberTheoremAnd Contributors,
  Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Kontorovich, Terence Tao, PrimeNumberTheoremAnd Contributors, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import CslibFrontier.Foundations.Analysis.LaplaceTransform.BilateralInversion
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Pointwise Truncated Vertical-Line Inversion for Kadiri Test Functions

This module provides the concrete downstream consumer of
`Cslib.ForMathlib.LaplaceTransform.laplaceInvCpowTrunc_tendsto_of_integrable_local_quotient`
from `CslibFrontier/Foundations/Analysis/LaplaceTransform/BilateralInversion.lean`: the
single-point truncated vertical-line inverse Laplace identity
`Cslib.NumberTheory.Kadiri.kadiri_thm_3_1_q1_pointwise_inversion` at `y = Real.log n` (`1 ≤ n`)
along the negative contour line `σ = -(1 + a)` (`0 < 1 + a + b`, `a < b`), for differentiable
test functions `φ : ℝ → ℂ` whose strip shift `x ↦ φ x * Complex.exp (x / 2)` decays as
`O(Real.exp (-(1 / 2 + b) * |x|))` at `cocompact ℝ`.

Adapted from `KadiriEq11Reduction.lean`, `KadiriSupport.lean`, and `KadiriEq12Foundations.lean`
in the `IEANTN` directory of `AlexKontorovich/PrimeNumberTheoremAnd` (commit
`471f10c8164d59ed782680c5cd5d884e632e43c9`, Apache-2.0) as unregistered intermediate
infrastructure (`-- upstream: candidate`): the over-strong `ContDiff ℝ 1 φ` and `0 < a`
hypotheses from the outer contour setup are weakened to `Differentiable ℝ φ` and
`0 < 1 + a + b` (`-(1 + b) < a < b`), and the quantitative finite-window Eq. (11) estimate,
full contour reduction, broader Mellin-inversion consumers, and source-checked result
registration are tracked in `#18552`.

## Main results

* `Cslib.NumberTheory.Kadiri.kadiri_thm_3_1_q1_pointwise_inversion`: pointwise `T → ∞`
  convergence of the symmetric truncated Mellin-line integral
  `(2π)⁻¹ ∫_{-T}^T Φ(-(1 + a) + t * I) * n ^ (-(1 + a) + t * I) dt` to `φ (Real.log n)` for
  every integer `1 ≤ n` when `φ` is differentiable with exponential strip decay (`0 < 1 + a + b`,
  `a < b`).
-/

public section

namespace Cslib.NumberTheory.Kadiri

open Complex Filter MeasureTheory
open Cslib.ForMathlib.LaplaceTransform
open scoped Topology

private lemma integrable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun y : ℝ => Real.exp (-c * |y|)) := by
  have hloc : LocallyIntegrable (fun y : ℝ => Real.exp (-c * |y|)) volume :=
    (by fun_prop : Continuous fun y : ℝ => Real.exp (-c * |y|)).locallyIntegrable
  have hsymm : (norm ∘ fun y : ℝ => Real.exp (-c * |y|)) =ᵐ[volume]
      (norm ∘ (fun y : ℝ => Real.exp (-c * |y|)) ∘ Neg.neg) :=
    Filter.Eventually.of_forall fun y => by simp [abs_neg]
  have ho : (fun y : ℝ => Real.exp (-c * |y|)) =O[Filter.atTop] fun y : ℝ => Real.exp (-c * y) :=
    Asymptotics.IsBigO.of_bound 1 (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun y hy => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le,
        abs_of_nonneg hy, one_mul])
  exact hloc.integrable_of_isBigO_atTop_of_norm_isNegInvariant hsymm ho
    ⟨Set.Ioi 0, Filter.Ioi_mem_atTop 0, exp_neg_integrableOn_Ioi 0 hc⟩

private lemma kadiri_laplace_source_integrable_of_decay {φ : ℝ → ℂ} (hφ : Differentiable ℝ φ)
    {b : ℝ}
    (hφ_decay : (fun x : ℝ => φ x * Complex.exp ((x : ℂ) / 2))
      =O[Filter.cocompact ℝ] fun x : ℝ => Real.exp (-(1 / 2 + b) * |x|))
    {a : ℝ} (hab' : 0 < 1 + a + b) (hab : a < b) :
    Integrable (fun y : ℝ => Complex.exp (-((-(1 + a) : ℝ) : ℂ) * (y : ℂ)) * φ y) := by
  let g : ℝ → ℂ := fun y => Complex.exp (-((-(1 + a) : ℝ) : ℂ) * (y : ℂ)) * φ y
  have hg_loc : LocallyIntegrable g volume :=
    ((Complex.continuous_exp.comp (by fun_prop)).mul hφ.continuous).locallyIntegrable
  let c : ℝ := min (b - a) (1 + a + b)
  have hc : 0 < c := lt_min (sub_pos.mpr hab) hab'
  obtain ⟨C, hC⟩ := hφ_decay.bound
  have hbig : g =O[Filter.cocompact ℝ] fun y : ℝ => Real.exp (-c * |y|) :=
    Asymptotics.IsBigO.of_bound (max C 0) (hC.mono fun y hy => by
      have hre₁ : (-((-(1 + a) : ℝ) : ℂ) * (y : ℂ)).re = (1 / 2 + a) * y + y / 2 := by
        simp [Complex.mul_re]; ring
      have hre₂ : ((y : ℂ) / 2).re = y / 2 := by simp
      have hexp : (1 / 2 + a) * y + -(1 / 2 + b) * |y| ≤ -c * |y| := by
        have hc₁ : c ≤ b - a := min_le_left _ _
        have hc₂ : c ≤ 1 + a + b := min_le_right _ _
        rcases le_total 0 y with hy0 | hy0
        · rw [abs_of_nonneg hy0]; nlinarith
        · rw [abs_of_nonpos hy0]; nlinarith
      calc
        ‖g y‖ = Real.exp ((1 / 2 + a) * y) * ‖φ y * Complex.exp ((y : ℂ) / 2)‖ := by
          dsimp [g]
          rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, hre₁, hre₂, Real.exp_add]
          ring
        _ ≤ Real.exp ((1 / 2 + a) * y) * (max C 0 * ‖Real.exp (-(1 / 2 + b) * |y|)‖) := by
          refine mul_le_mul_of_nonneg_left (hy.trans ?_) (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _)
        _ = max C 0 * Real.exp ((1 / 2 + a) * y + -(1 / 2 + b) * |y|) := by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_add]; ring
        _ ≤ max C 0 * ‖Real.exp (-c * |y|)‖ := by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (le_max_right C 0))
  exact hg_loc.integrable_of_isBigO_cocompact hbig
    ((integrable_exp_neg_mul_abs hc).integrableAtFilter _)

private lemma kadiri_weighted_source_differentiable {φ : ℝ → ℂ} (hφ : Differentiable ℝ φ)
    {a : ℝ} :
    Differentiable ℝ (fun y : ℝ => Complex.exp (-((-(1 + a) : ℝ) : ℂ) * (y : ℂ)) * φ y) :=
  ((Complex.ofRealCLM.differentiable.const_mul (-((-(1 + a) : ℝ) : ℂ))).cexp).mul hφ

/-- Single-point truncated vertical-line inverse Laplace identity at `y = Real.log n` for
`1 ≤ n` along `σ = -(1 + a)` (`0 < 1 + a + b`, `a < b`), for differentiable functions `φ` with
exponential strip decay. Discharges the pointwise inversion input for Kadiri's eq. (11) contour
reduction (tracked in `#18552`). -/
theorem kadiri_thm_3_1_q1_pointwise_inversion {φ : ℝ → ℂ} (hφ : Differentiable ℝ φ)
    {b : ℝ}
    (hφ_decay : (fun x : ℝ => φ x * Complex.exp ((x : ℂ) / 2))
      =O[Filter.cocompact ℝ] fun x : ℝ => Real.exp (-(1 / 2 + b) * |x|))
    {a : ℝ} (hab' : 0 < 1 + a + b) (hab : a < b) :
    ∀ n : ℕ, 1 ≤ n →
      let Φ : ℂ → ℂ := fun s => ∫ y, φ y * Complex.exp (-s * (y : ℂ)) ∂volume
      Tendsto
        (fun T : ℝ =>
          (1 / (2 * (Real.pi : ℂ))) *
            ∫ t in (-T)..T,
              Φ ((-(1 + a : ℝ) : ℂ) + (t : ℂ) * I) *
                (n : ℂ) ^ ((-(1 + a : ℝ) : ℂ) + (t : ℂ) * I))
        atTop (𝓝 (φ (Real.log n))) := by
  intro n hn Φ
  have hx : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let g : ℝ → ℂ := fun y => Complex.exp (-((-(1 + a) : ℝ) : ℂ) * (y : ℂ)) * φ y
  have hg_int : Integrable g := kadiri_laplace_source_integrable_of_decay hφ hφ_decay hab' hab
  have hgdiff : Differentiable ℝ g := kadiri_weighted_source_differentiable hφ
  have hq : IntervalIntegrable
      (fun u : ℝ => u⁻¹ • (g (Real.log (n : ℝ) - u) - g (Real.log (n : ℝ))))
      volume (-1 : ℝ) 1 :=
    intervalIntegrable_local_quotient_of_differentiableAt (E := ℂ) zero_le_one
      hgdiff.continuous.continuousOn hgdiff.differentiableAt
  have hmaster := laplaceInvCpowTrunc_tendsto_of_integrable_local_quotient (E := ℂ)
    (-(1 + a)) φ hx zero_lt_one
    (by simpa [g, smul_eq_mul] using hg_int)
    (by simpa [g, smul_eq_mul] using hq)
  refine hmaster.congr fun T => ?_
  simp only [Φ, laplaceInvCpowTrunc, laplaceTransformBilateral, Complex.real_smul,
    Complex.ofReal_natCast, smul_eq_mul]
  push_cast
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [mul_comm ((n : ℂ) ^ _)]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun (y : ℝ) => ?_)
  dsimp only
  rw [mul_comm]

-- Non-vacuity check on `φ y = Complex.exp (-(y : ℂ) ^ 2)` with `a = 1 / 2`, `b = 1`, `n = 2`.
private example :
    let φ : ℝ → ℂ := fun y => Complex.exp (-(y : ℂ) ^ 2)
    let Φ : ℂ → ℂ := fun s => ∫ y, φ y * Complex.exp (-s * (y : ℂ)) ∂volume
    Tendsto
      (fun T : ℝ =>
        (1 / (2 * (Real.pi : ℂ))) *
          ∫ t in (-T)..T,
            Φ ((-(1 + (1 / 2 : ℝ) : ℝ) : ℂ) + (t : ℂ) * I) *
              ((2 : ℕ) : ℂ) ^ ((-(1 + (1 / 2 : ℝ) : ℝ) : ℂ) + (t : ℂ) * I))
      atTop (𝓝 (φ (Real.log (2 : ℕ)))) := by
  intro φ Φ
  have hφ : Differentiable ℝ φ := by fun_prop
  have hφ_decay : (fun x : ℝ => φ x * Complex.exp ((x : ℂ) / 2))
      =O[Filter.cocompact ℝ] fun x : ℝ => Real.exp (-(1 / 2 + 1) * |x|) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    have hcocomp : ∀ᶠ x : ℝ in Filter.cocompact ℝ, x < -2 ∨ 2 < x :=
      Filter.mem_cocompact.mpr ⟨Set.Icc (-2) 2, isCompact_Icc, fun x hx => by
        rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, not_le] at hx
        exact hx⟩
    filter_upwards [hcocomp] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, one_mul, norm_mul, Complex.norm_exp,
      Complex.norm_exp]
    have hre₁ : (-(x : ℂ) ^ 2).re = -(x ^ 2) := by simp [sq, Complex.mul_re]
    have hre₂ : ((x : ℂ) / 2).re = x / 2 := by simp
    rw [hre₁, hre₂, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    rcases hx with hx | hx <;>
      [rw [abs_of_nonpos (by linarith)]; rw [abs_of_nonneg (by linarith)]] <;> nlinarith
  exact kadiri_thm_3_1_q1_pointwise_inversion hφ hφ_decay
    (by norm_num) (by norm_num) 2 (by norm_num)

end Cslib.NumberTheory.Kadiri
