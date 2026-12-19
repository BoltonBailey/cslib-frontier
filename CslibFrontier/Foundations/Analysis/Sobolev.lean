/-
Copyright (c) 2024 Alex Kontorovich, Terence Tao,
  2026 PrimeNumberTheoremAnd Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Kontorovich, Terence Tao, PrimeNumberTheoremAnd Contributors, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Tactic.Positivity

/-!
# Classical `C^n` integrable-derivative function spaces `W^{n,1}(ℝ, E)`

This module defines the classical `C^n` integrable-derivative function space
`W1 n E := C^n(ℝ, E) ∩ W^{n,1}(ℝ, E)` (`W21 := W1 2 ℂ`), together with its derivative and
integrability interface (`W1.differentiable`, `W1.deriv`, `W1.integrable_fun`,
`W1.integrable_deriv`, `W1.integrable_deriv_deriv`) and the Fourier-weighted expression
`W21.norm`.

Unlike Mathlib's `Mathlib.Analysis.Distribution.Sobolev` (`TemperedDistribution.MemSobolev`),
`W1 n E` and `W21` formalize classical `C^n` functions with ordinary `ContDiff ℝ n` regularity and
integrable classical `iteratedDeriv` up to order `n`—not weak or distributional Sobolev spaces.
Likewise, `W21.norm f = (∫ v, ‖f v‖) + (4 * π ^ 2)⁻¹ * (∫ v, ‖deriv (deriv f) v‖)` is a
Fourier-weighted seminorm/norm expression declared on raw `ℝ → ℂ` that omits the first-derivative
`L¹` term `∫ v, ‖deriv f v‖` (so only `W21.norm_nonneg` holds on raw `ℝ → ℂ`, not strict
positivity).

Ported and adapted from `PrimeNumberTheoremAnd.Sobolev` in
[AlexKontorovich/PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd)
(Apache-2.0, commit `471f10c8164d59ed782680c5cd5d884e632e43c9`). Local adaptations place public
declarations under `Cslib.ForMathlib.Analysis`, generalize `W1` integrability helpers to arbitrary
`n : ℕ` and normed spaces `E`, and omit the upstream compact-cutoff approximation (`CS`, `trunc`,
`W21_approximation`, `ofSchwartz`) which has no current library caller (cf. Mathlib's `ContDiffBump`
and `SchwartzMap.tendsto_smulLeftCLM_comp_smul`).

This module provides definitions and interface lemmas consumed by
`CslibFrontier.Foundations.Analysis.Fourier.SobolevDecay` (`fourierIntegral_self_add_deriv_deriv`
and `norm_fourier_le_const_div_one_add_sq`) and downstream `PrimeNumberTheoremAnd` ports such as
`PrimeNumberTheoremAnd.Wiener` Tauberian/PNT Fourier-decay steps.

## Main definitions

* `Cslib.ForMathlib.Analysis.W1`: classical `C^n` functions `ℝ → E` whose classical iterated
  derivatives `iteratedDeriv k` (`k ≤ n`) are integrable (not weak-derivative Sobolev spaces).
* `Cslib.ForMathlib.Analysis.W21`: classical complex second-order space `W1 2 ℂ`.
* `Cslib.ForMathlib.Analysis.W1.deriv`: classical derivative `W1 (n + 1) E → W1 n E`.
* `Cslib.ForMathlib.Analysis.W21.norm`: Fourier-weighted expression
  `(∫ v, ‖f v‖) + (4 * π ^ 2)⁻¹ * (∫ v, ‖deriv (deriv f) v‖)` on `ℝ → ℂ` (omitting `‖f'‖_{L¹}`).
-/

public section

namespace Cslib.ForMathlib.Analysis

open Real Complex MeasureTheory
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- Classical `C^n` functions `ℝ → E` whose classical iterated derivatives up to order `n` are
integrable (`C^n(ℝ, E) ∩ W^{n,1}(ℝ, E)`). This uses ordinary `ContDiff ℝ n` and `iteratedDeriv`,
not weak or distributional Sobolev derivatives (cf. Mathlib's `TemperedDistribution.MemSobolev`). -/
@[ext]
structure W1 (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The underlying function `ℝ → E`. -/
  toFun : ℝ → E
  /-- Classical `C^n` regularity of `toFun`. -/
  smooth : ContDiff ℝ n toFun
  /-- Integrability of the classical `iteratedDeriv k toFun` for all `k ≤ n`. -/
  integrable : ∀ ⦃k : ℕ⦄, k ≤ n → Integrable (iteratedDeriv k toFun)

/-- Classical complex second-order `L¹` integrable-derivative space `C²(ℝ, ℂ) ∩ W^{2,1}(ℝ, ℂ)`
(not a weak-derivative Sobolev space). -/
abbrev W21 := W1 2 ℂ

namespace W1

instance : CoeFun (W1 n E) (fun _ => ℝ → E) where coe := W1.toFun

lemma differentiable (f : W1 (n + 1) E) : Differentiable ℝ f :=
  f.smooth.differentiable (by simp)

/-- Classical derivative of a `W1 (n + 1) E` function, as an element of `W1 n E`. -/
noncomputable def deriv (f : W1 (n + 1) E) : W1 n E where
  toFun := _root_.deriv f
  smooth := (contDiff_succ_iff_deriv.mp f.smooth).2.2
  integrable k hk := by
    simpa [iteratedDeriv_succ'] using f.integrable (Nat.succ_le_succ hk)

@[simp]
lemma coe_deriv (f : W1 (n + 1) E) : (f.deriv : ℝ → E) = _root_.deriv f := by
  unfold deriv
  rfl

lemma integrable_fun (f : W1 n E) : Integrable f :=
  f.integrable (Nat.zero_le n)

lemma integrable_deriv (f : W1 (n + 1) E) : Integrable (_root_.deriv f) := by
  simpa [iteratedDeriv_succ'] using f.integrable (Nat.succ_le_succ (Nat.zero_le n))

lemma integrable_deriv_deriv (f : W1 (n + 2) E) : Integrable (_root_.deriv (_root_.deriv f)) := by
  simpa [iteratedDeriv_succ'] using
    f.integrable (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n)))

end W1

namespace W21

/-- Fourier-weighted `L¹` expression `(∫ v, ‖f v‖) + (4 * π ^ 2)⁻¹ * (∫ v, ‖deriv (deriv f) v‖)`
declared on raw `ℝ → ℂ`, omitting the first-derivative `L¹` term `∫ v, ‖deriv f v‖`.
Because the domain is raw `ℝ → ℂ`, only nonnegativity (`W21.norm_nonneg`) holds in general, not
positivity on nonzero functions (e.g., a.e.-zero or non-integrable maps). On `W21`, this gives the
uniform Fourier-decay constant in `norm_fourier_le_const_div_one_add_sq`. -/
@[expose]
noncomputable def norm (f : ℝ → ℂ) : ℝ :=
  (∫ v, ‖f v‖) + (4 * π ^ 2)⁻¹ * (∫ v, ‖deriv (deriv f) v‖)

lemma norm_nonneg {f : ℝ → ℂ} : 0 ≤ norm f :=
  add_nonneg (integral_nonneg fun _ => _root_.norm_nonneg _)
    (mul_nonneg (by positivity) (integral_nonneg fun _ => _root_.norm_nonneg _))

noncomputable instance : Norm W21 where norm := norm ∘ W1.toFun

@[simp]
lemma norm_def (f : W21) : ‖f‖ = norm f := rfl

end W21

end Cslib.ForMathlib.Analysis
