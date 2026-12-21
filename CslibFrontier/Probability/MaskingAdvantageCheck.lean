/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.MaskingWholeTrace
public import CslibFrontier.Foundations.Analysis.SpecialFunctions.RationalExpLog

/-!
# Kernel-checked advantage bounds for masked Gaussian traces

`Cslib.Probability.abs_measureReal_pi_gaussianMixture_components_sub_le` bounds the advantage of
every test on `N` independent masked traces by `√(exp (N · residualCost R ε σsq) - 1) / 2`, where
`R` bounds the trace's deviation from its mean (`R ≥ ∑ i, |A i|` over the leakage components) and
`ε` the mean shift between two secrets (`ε ≥ ∑ i, 2 |Z i| τ i`, with `Z i` bounding component `i`'s
distance from a fixed centre and `τ i` the total variation of its marginals; `τ i = 0` for an
exact component). This file turns that bound into a
kernel-decidable check on rational inputs.

* `Cslib.Probability.coshUpper D r y` bounds `cosh y` from above through `Real.expUpper`.
* `Cslib.Probability.residualCostUpper D r R ε σsq` bounds `residualCost R ε σsq` from above
  (`Cslib.Probability.residualCost_le_residualCostUpper`).
* `Cslib.Probability.advantageBoundOk D r R ε σsq N t` checks `0 < D`, `0 < σsq`, `0 ≤ R`,
  `0 ≤ ε`, `0 ≤ t`, that the arguments of `Real.expUpper` are below `2 ^ r`, and
  `expUpper (N · residualCostUpper) - 1 ≤ 4 t²`. Then
  `√(exp (N · residualCost R ε σsq) - 1) / 2 ≤ t`
  (`Cslib.Probability.sqrt_exp_mul_residualCost_le_of_advantageBoundOk`), and every test on `N`
  traces has advantage at most `t`
  (`Cslib.Probability.abs_measureReal_pi_gaussianMixture_components_sub_le_of_advantageBoundOk`).

With `n` components, each within `a` of a fixed centre, and total variations `τ i` summing to `T`,
the inputs are `R = 2 n a` and `ε = 2 a T`. The check is evaluated by `decide +kernel`; the grid
scale `D` (a power of two) and the number `r` of squarings set the precision of `Real.expUpper`.

## Main definitions

* `Cslib.Probability.coshUpper`, `Cslib.Probability.residualCostUpper`,
  `Cslib.Probability.advantageBoundOk`.

## Main results

* `Cslib.Probability.residualCost_le_residualCostUpper`
* `Cslib.Probability.sqrt_exp_mul_residualCost_le_of_advantageBoundOk`
* `Cslib.Probability.abs_measureReal_pi_gaussianMixture_components_sub_le_of_advantageBoundOk`
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory Finset Real
open scoped NNReal ENNReal

/-- A rational upper bound on `cosh y`: the mean of `Real.expUpper` at `y` and `-y`. -/
@[expose] def coshUpper (D r : ℕ) (y : ℚ) : ℚ :=
  (Real.expUpper D r y + Real.expUpper D r (-y)) / 2

/-- `coshUpper` bounds `cosh y` from above for a positive grid scale and `|y| < 2 ^ r`. -/
theorem cosh_le_coshUpper {D : ℕ} (hD : 0 < D) (r : ℕ) {y : ℚ} (hy : y < 2 ^ r)
    (hy' : -y < 2 ^ r) : cosh y ≤ coshUpper D r y := by
  rw [cosh_eq, coshUpper]
  push_cast
  have h1 := exp_le_expUpper hD r hy
  have h2 := exp_le_expUpper hD r hy'
  push_cast at h2
  linarith

/-- A rational upper bound on `residualCost R ε σsq`, through `Real.expUpper` and `coshUpper`. -/
@[expose] def residualCostUpper (D r : ℕ) (R ε σsq : ℚ) : ℚ :=
  Real.expUpper D r (R ^ 2 / (2 * σsq)) *
    (coshUpper D r ((R + ε) ^ 2 / σsq) + ε ^ 2 / σsq * Real.expUpper D r ((R + ε) ^ 2 / σsq) +
      coshUpper D r (R ^ 2 / σsq) - 2)

/-- `residualCostUpper` bounds `residualCost` from above for a positive grid scale, `0 < σsq`,
`0 ≤ R`, `0 ≤ ε` and `(R + ε)² / σsq < 2 ^ r`. -/
theorem residualCost_le_residualCostUpper {D : ℕ} (hD : 0 < D) (r : ℕ) {R ε σsq : ℚ}
    (hσ : 0 < σsq) (hR : 0 ≤ R) (hε : 0 ≤ ε) (hr : (R + ε) ^ 2 / σsq < 2 ^ r) :
    residualCost R ε σsq ≤ residualCostUpper D r R ε σsq := by
  have h2r : (0 : ℚ) < 2 ^ r := by positivity
  have hle : R ^ 2 / σsq ≤ (R + ε) ^ 2 / σsq :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hR (by linarith) 2) hσ.le
  have hle' : R ^ 2 / (2 * σsq) ≤ R ^ 2 / σsq :=
    div_le_div_of_nonneg_left (sq_nonneg R) hσ (by linarith)
  have hnn : 0 ≤ R ^ 2 / (2 * σsq) := by positivity
  have hnn' : 0 ≤ (R + ε) ^ 2 / σsq := by positivity
  have e1 := exp_le_expUpper hD r (y := R ^ 2 / (2 * σsq)) (by linarith)
  have e2 := exp_le_expUpper hD r (y := (R + ε) ^ 2 / σsq) hr
  have c1 := cosh_le_coshUpper hD r (y := (R + ε) ^ 2 / σsq) hr (by linarith)
  have c2 := cosh_le_coshUpper hD r (y := R ^ 2 / σsq) (by linarith) (by linarith)
  have hσr : (0 : ℝ) < σsq := by exact_mod_cast hσ
  have hI : 0 ≤ cosh (((R : ℝ) + ε) ^ 2 / σsq) + (ε : ℝ) ^ 2 / σsq *
      exp (((R : ℝ) + ε) ^ 2 / σsq) + cosh ((R : ℝ) ^ 2 / σsq) - 2 := by
    have hc (x : ℝ) : 1 ≤ cosh x := by
      rw [cosh_eq]
      linarith [add_one_le_exp x, add_one_le_exp (-x)]
    have := hc (((R : ℝ) + ε) ^ 2 / σsq)
    have := hc ((R : ℝ) ^ 2 / σsq)
    have : 0 ≤ (ε : ℝ) ^ 2 / σsq * exp (((R : ℝ) + ε) ^ 2 / σsq) := by positivity
    linarith
  push_cast at e1 e2 c1 c2 ⊢
  rw [residualCost, residualCostUpper]
  push_cast
  refine mul_le_mul e1 ?_ hI ((exp_pos _).le.trans e1)
  have hε2 : 0 ≤ (ε : ℝ) ^ 2 / σsq := by positivity
  have := mul_le_mul_of_nonneg_left e2 hε2
  linarith

/-- **The advantage check.** It accepts when `0 < D`, `0 < σsq`, `0 ≤ R`, `0 ≤ ε`, `0 ≤ t`, the
arguments `(R + ε)² / σsq` and `N · residualCostUpper D r R ε σsq` of `Real.expUpper` are below
`2 ^ r`, and `expUpper (N · residualCostUpper) - 1 ≤ 4 t²`. -/
@[expose] def advantageBoundOk (D r : ℕ) (R ε σsq : ℚ) (N : ℕ) (t : ℚ) : Bool :=
  decide (0 < D) && decide (0 < σsq) && decide (0 ≤ R) && decide (0 ≤ ε) && decide (0 ≤ t) &&
    decide ((R + ε) ^ 2 / σsq < 2 ^ r) && decide (N * residualCostUpper D r R ε σsq < 2 ^ r) &&
    decide (Real.expUpper D r (N * residualCostUpper D r R ε σsq) - 1 ≤ 4 * t ^ 2)

/-- **Soundness of `advantageBoundOk`**: `√(exp (N · residualCost R ε σsq) - 1) / 2 ≤ t`. -/
theorem sqrt_exp_mul_residualCost_le_of_advantageBoundOk {D r : ℕ} {R ε σsq : ℚ} {N : ℕ} {t : ℚ}
    (h : advantageBoundOk D r R ε σsq N t = true) :
    √(exp (N * residualCost R ε σsq) - 1) / 2 ≤ t := by
  simp only [advantageBoundOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hD, hσ⟩, hR⟩, hε⟩, ht⟩, hr⟩, hN⟩, hfin⟩ := h
  have hc := residualCost_le_residualCostUpper hD r hσ hR hε hr
  have he := exp_le_expUpper hD r hN
  have hfin' : ((Real.expUpper D r (N * residualCostUpper D r R ε σsq) : ℚ) : ℝ) - 1 ≤
      4 * (t : ℝ) ^ 2 := by exact_mod_cast hfin
  have ht' : (0 : ℝ) ≤ t := by exact_mod_cast ht
  have hmono : exp (N * residualCost R ε σsq) ≤
      exp (((N * residualCostUpper D r R ε σsq : ℚ) : ℝ)) := by
    push_cast
    exact exp_le_exp.2 (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg N))
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  calc √(exp (N * residualCost R ε σsq) - 1) ≤ √((2 * t) ^ 2) :=
        sqrt_le_sqrt (by linarith)
    _ = t * 2 := by rw [sqrt_sq (by linarith)]; ring

/-- **Kernel-checked advantage of masked traces.** In the setting of
`abs_measureReal_pi_gaussianMixture_components_sub_le` with rational `R`, `ε` and `σsq`, if
`advantageBoundOk D r R ε σsq N t` holds, every test (any set) on the record of `N` traces has
advantage at most `t`. -/
theorem abs_measureReal_pi_gaussianMixture_components_sub_le_of_advantageBoundOk {S ι : Type*}
    [Fintype ι] [DecidableEq ι] {U : ι → Type*} [∀ i, Fintype (U i)] [∀ i, MeasurableSpace (U i)]
    [∀ i, MeasurableSingletonClass (U i)] (μ : S → Measure (∀ i, U i))
    [∀ s, IsProbabilityMeasure (μ s)] (ν : S → ∀ i, U i → ℝ)
    (hμ : ∀ s i (h : U i → ℝ), ∑ x, (μ s).real {x} * h (x i) = ∑ u, ν s i u * h u)
    {N d : ℕ} {ℓ : Fin N → ∀ i, U i → Fin d → ℝ} {A τ : ι → ℝ} {R ε σsq t : ℚ} {v : ℝ≥0}
    {D r : ℕ} (hok : advantageBoundOk D r R ε σsq N t = true) (hv : (σsq : ℝ) ≤ v)
    (hA : ∀ s j i u, ∑ k, (ℓ j i u k - ∑ u', ν s i u' * ℓ j i u' k) ^ 2 ≤ A i ^ 2)
    {Z : ι → ℝ} {z : Fin N → ι → Fin d → ℝ} (hZ : ∀ j i u, ∑ k, (ℓ j i u k - z j i k) ^ 2 ≤ Z i ^ 2)
    (hτ : ∀ s s' i, ∑ u, |ν s i u - ν s' i u| ≤ 2 * τ i) (hR : ∑ i, |A i| ≤ R)
    (hε : ∑ i, 2 * |Z i| * τ i ≤ ε) (s s' : S)
    (B : Set (Fin N → Fin d → ℝ)) :
    |(Measure.pi fun j => gaussianMixture (μ s) (fun x => ∑ i, ℓ j i (x i)) v).real B -
        (Measure.pi fun j => gaussianMixture (μ s') (fun x => ∑ i, ℓ j i (x i)) v).real B| ≤
      t := by
  have hσ : (0 : ℝ) < σsq := by
    simp only [advantageBoundOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact_mod_cast hok.1.1.1.1.1.1.2
  exact (abs_measureReal_pi_gaussianMixture_components_sub_le μ ν hμ hσ hv (fun _ => s)
    (fun _ => s') (hA s) (hA s') hZ (fun _ => hτ s s') hR hε B).trans
    (sqrt_exp_mul_residualCost_le_of_advantageBoundOk hok)

/-! ### Synthetic checks -/

/-- Five components, each within `1 / 10` of a fixed centre (`R = 2 · 5 · (1 / 10) = 1`), with
total variations summing to `1 / 20` (`ε = 2 · (1 / 10) · (1 / 20) = 1 / 100`), and noise variance
`100`: `1000` traces have advantage at most `1 / 2`. -/
private example :
    advantageBoundOk (2 ^ 64) 30 1 (1 / 100) 100 1000 (1 / 2) = true := by
  decide +kernel

/-- The same leakage with noise variance `10000`: `150` traces have advantage at most `2⁻¹⁰`. -/
private example :
    advantageBoundOk (2 ^ 64) 30 1 (1 / 100) 10000 150 (1 / 1024) = true := by
  decide +kernel

/-- The check is not vacuous: at noise variance `1` the bound for `1000` traces exceeds `1 / 2`. -/
private example :
    advantageBoundOk (2 ^ 64) 30 1 (1 / 100) 1 1000 (1 / 2) = false := by
  decide +kernel

end Cslib.Probability
