/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Probability.PMF
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.Linarith

/-!
# Shared Finite-PMF Expectation and Bernoulli `VSTAT` Tolerance

Provides the shared finite-domain expectation `pmfExpect` and Bernoulli-variance `VSTAT`
tolerance `vstatTol` imported by both
`CslibFrontier.MachineLearning.StatisticalQuery.VStat` and
`CslibFrontier.MachineLearning.StatisticalQuery.DistributionalLowerBound`.

## Main definitions

* `Cslib.MachineLearning.StatisticalQuery.pmfExpect`: finite-PMF expectation
  $\mathbb{E}_{x \sim D}[h(x)]$.
* `Cslib.MachineLearning.StatisticalQuery.vstatTol`: Bernoulli-variance `VSTAT(t)` tolerance
  $\max\{1/t, \sqrt{p(1 - p)/t}\}$.

## Main results

* `Cslib.MachineLearning.StatisticalQuery.pmfExpect_const`: expectation of a constant function.
* `Cslib.MachineLearning.StatisticalQuery.vstatTol_anti`: antitonicity of `vstatTol` in `t`.
-/

public section

namespace Cslib.MachineLearning.StatisticalQuery

open Finset Cslib.Probability.PMF
open scoped BigOperators ENNReal

/-- Expectation $\mathbb{E}_{x \sim D}[h(x)]$ under a finite distribution $D$. -/
@[expose] noncomputable def pmfExpect {X : Type*} [Fintype X] (D : PMF X) (h : X → ℝ) : ℝ :=
  ∑ x : X, (D x).toReal * h x

/-- Expectation of a constant function is that constant. -/
theorem pmfExpect_const {X : Type*} [Fintype X] (D : PMF X) (c : ℝ) :
    pmfExpect D (fun _ ↦ c) = c := by
  simp only [pmfExpect, ← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]

/-- Expectation distributes over pointwise subtraction. -/
theorem pmfExpect_sub {X : Type*} [Fintype X] (D : PMF X) (f g : X → ℝ) :
    pmfExpect D (fun x ↦ f x - g x) = pmfExpect D f - pmfExpect D g := by
  simp only [pmfExpect, mul_sub, Finset.sum_sub_distrib]

/-- The `VSTAT(t)` / `MVSTAT(t, L)` tolerance $\tau(p, t) = \max\{1 / t, \sqrt{p(1 - p) / t}\}$. -/
@[expose] noncomputable def vstatTol (p t : ℝ) : ℝ :=
  max (1 / t) (Real.sqrt (p * (1 - p) / t))

/-- Antitonicity of `vstatTol` in the sample-size parameter `t` for `p ∈ [0, 1]`. -/
theorem vstatTol_anti {p t₁ t₂ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht₁ : 0 < t₁) (hle : t₁ ≤ t₂) :
    vstatTol p t₂ ≤ vstatTol p t₁ := by
  unfold vstatTol
  have h1 : 1 / t₂ ≤ 1 / t₁ := one_div_le_one_div_of_le ht₁ hle
  have h2 : Real.sqrt (p * (1 - p) / t₂) ≤ Real.sqrt (p * (1 - p) / t₁) := by
    apply Real.sqrt_le_sqrt
    have hnn : 0 ≤ p * (1 - p) := mul_nonneg hp0 (by linarith)
    rw [div_eq_mul_inv, div_eq_mul_inv, ← one_div, ← one_div]
    exact mul_le_mul_of_nonneg_left h1 hnn
  exact max_le_max h1 h2

end Cslib.MachineLearning.StatisticalQuery
