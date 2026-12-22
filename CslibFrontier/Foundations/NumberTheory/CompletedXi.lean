/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/SpecialFunctions/CompletedXi.lean`)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Complex.DivisorCanonicalProduct
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The entire Riemann xi function

This module defines the classical entire Riemann xi function
`Cslib.ForMathlib.NumberTheory.riemannXi` via Mathlib's entire additive pole-removal
`completedRiemannZeta₀` (`Λ₀`):

`riemannXi s = (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2`.

Away from `0` and `1`, `riemannXi s = s * (s - 1) * completedRiemannZeta s / 2`. Under the
substitution `s = 1 / 2 + I * x` (so `x ^ 2 + 1 / 4 = s * (1 - s)`), this agrees everywhere on `ℂ`
with Riemann's entire function `ξ(x)` studied in [Hadamard1893], Part III, §34, eq. (45) (p. 210).

Adapted from `AlexKontorovich/PrimeNumberTheoremAnd` (commit
`471f10c8164d59ed782680c5cd5d884e632e43c9`, Apache-2.0; source module
`PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.CompletedXi`), placing declarations in
`Cslib.ForMathlib.NumberTheory`, replacing blanket `@[expose]` with `riemannXi_def`, adding
`@[fun_prop]` on `differentiable_riemannXi` and the closed-form origin logarithmic derivative
`logDeriv_riemannXi_zero`, and dropping the unused `ZetaFunctionalEquation` import and
`riemannXi_nontrivial` wrapper.

## Main definitions

* `Cslib.ForMathlib.NumberTheory.riemannXi`: the entire function
  `(s * (s - 1) * completedRiemannZeta₀ s + 1) / 2`.

## Main results

* `Cslib.ForMathlib.NumberTheory.riemannXi_def`: defining formula for `riemannXi`.
* `Cslib.ForMathlib.NumberTheory.riemannXi_zero`: `riemannXi 0 = 1 / 2`.
* `Cslib.ForMathlib.NumberTheory.differentiable_riemannXi`: `riemannXi` is entire.
* `Cslib.ForMathlib.NumberTheory.riemannXi_eq_mul_completedRiemannZeta`:
  `riemannXi s = s * (s - 1) * completedRiemannZeta s / 2` for `s ≠ 0` and `s ≠ 1`.
* `Cslib.ForMathlib.NumberTheory.riemannXi_one_sub`: functional equation
  `riemannXi (1 - s) = riemannXi s`.
* `Cslib.ForMathlib.NumberTheory.logDeriv_riemannXi_zero`:
  `logDeriv riemannXi 0 = -completedRiemannZeta₀ 0`.
* `Cslib.ForMathlib.NumberTheory.analyticOnNhd_riemannZeta_strip`,
  `Cslib.ForMathlib.NumberTheory.divisorZeroIndex_zeta_mem_strip`, and
  `Cslib.ForMathlib.NumberTheory.divisorZeroIndex_zeta_eq_zero`: analyticity of `riemannZeta`
  and strip/zero properties of `DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1}`.

## References

* [J. Hadamard, *Étude sur les propriétés des fonctions entières et en particulier d'une fonction
  considérée par Riemann*, J. Math. Pures Appl. (4) 9 (1893), 171–215][Hadamard1893]
-/

public section

noncomputable section

open Complex Cslib.ForMathlib.Complex

namespace Cslib.ForMathlib.NumberTheory

/-- The classical entire Riemann xi function, defined using Mathlib's pole-removed completed
zeta function `completedRiemannZeta₀` (`Λ₀`). Away from `0` and `1`, this agrees with
`s * (s - 1) * completedRiemannZeta s / 2` (`riemannXi_eq_mul_completedRiemannZeta`). -/
def riemannXi (s : ℂ) : ℂ :=
  (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2

/-- Defining formula for `riemannXi`. -/
theorem riemannXi_def (s : ℂ) :
    riemannXi s = (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2 := by
  unfold riemannXi
  rfl

/-- The normalization value `ξ(0) = 1 / 2`. -/
@[simp]
theorem riemannXi_zero : riemannXi 0 = 1 / 2 := by
  simp [riemannXi]

/-- The Riemann xi function is entire. -/
@[fun_prop]
theorem differentiable_riemannXi : Differentiable ℂ riemannXi :=
  (((differentiable_id.mul (differentiable_id.sub_const (1 : ℂ))).mul
    differentiable_completedZeta₀).add_const (1 : ℂ)).div_const 2

/-- Away from the poles of `completedRiemannZeta`, `riemannXi` equals
`s * (s - 1) * completedRiemannZeta s / 2`. -/
theorem riemannXi_eq_mul_completedRiemannZeta {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    riemannXi s = s * (s - 1) * completedRiemannZeta s / 2 := by
  rw [riemannXi, completedRiemannZeta_eq]
  have h1ms : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  field_simp [hs0, h1ms]
  ring

/-- Functional equation `ξ(1 - s) = ξ(s)` for the Riemann xi function. -/
theorem riemannXi_one_sub (s : ℂ) : riemannXi (1 - s) = riemannXi s := by
  rw [riemannXi, riemannXi, completedRiemannZeta₀_one_sub]
  ring

/-- The logarithmic derivative of `riemannXi` at `0` equals `-completedRiemannZeta₀ 0`. -/
theorem logDeriv_riemannXi_zero : logDeriv riemannXi 0 = -completedRiemannZeta₀ 0 := by
  have hprod :
      HasDerivAt (fun s : ℂ => s * ((s - 1) * completedRiemannZeta₀ s))
        (-completedRiemannZeta₀ 0) 0 := by
    have h₁ : HasDerivAt (fun s : ℂ => s) 1 0 := hasDerivAt_id 0
    have h₂ : HasDerivAt (fun s : ℂ => (s - 1) * completedRiemannZeta₀ s)
        (deriv (fun s : ℂ => (s - 1) * completedRiemannZeta₀ s) 0) 0 :=
      (((differentiable_id.sub_const (1 : ℂ)).mul
        differentiable_completedZeta₀).differentiableAt).hasDerivAt
    simpa using h₁.fun_mul h₂
  have hxi : HasDerivAt riemannXi (-completedRiemannZeta₀ 0 / 2) 0 := by
    rw [show riemannXi = fun s : ℂ => (s * ((s - 1) * completedRiemannZeta₀ s) + 1) / 2 from
      funext fun s => by rw [riemannXi_def]; ring]
    exact (hprod.add_const (1 : ℂ)).div_const 2
  rw [logDeriv_apply, hxi.deriv, riemannXi_zero]
  ring

private example : riemannXi 1 = 1 / 2 := by
  simpa using riemannXi_one_sub 0

/-- `riemannZeta` is analytic on the open critical strip `0 < w.re < 1`. -/
theorem analyticOnNhd_riemannZeta_strip :
    AnalyticOnNhd ℂ riemannZeta {w : ℂ | 0 < w.re ∧ w.re < 1} :=
  analyticOn_riemannZeta.mono fun _ hw h1 => by
    rw [Set.mem_singleton_iff.mp h1] at hw; norm_num at hw

/-- Every `DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1}` lies strictly inside
the critical strip `0 < z.re < 1`. -/
theorem divisorZeroIndex_zeta_mem_strip
    (p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1}) :
    0 < p.val.re ∧ p.val.re < 1 :=
  (MeromorphicOn.divisor riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1}).supportWithinDomain
    p.val_mem_support

/-- Every `DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1}` is a zero of
`riemannZeta`. -/
theorem divisorZeroIndex_zeta_eq_zero
    (p : DivisorZeroIndex₀ riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1}) :
    riemannZeta p.val = 0 := by
  have hmem := divisorZeroIndex_zeta_mem_strip p
  have hpos : 0 < MeromorphicOn.divisor riemannZeta {z : ℂ | 0 < z.re ∧ z.re < 1} p.val :=
    p.divisor_pos
  rw [divisor_eq_analyticOrderNatAt analyticOnNhd_riemannZeta_strip hmem] at hpos
  exact apply_eq_zero_of_analyticOrderNatAt_ne_zero (by omega)

end Cslib.ForMathlib.NumberTheory
