/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Privacy.DifferentialPrivacy.Masking.WholeTrace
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
* `Cslib.Probability.advantageBoundVarOk D r R V ε σsq N t` is the same check for
  `residualCostVariance R V ε σsq`, whose Jensen factor uses any bound `V` on the variance of every
  trace under its reference secret instead of `R²`
  (`Cslib.Probability.abs_measureReal_pi_gaussianMixture_components_sub_le_of_advantageBoundVarOk`).

With `n` components, each within `a` of a fixed centre, and total variations `τ i` summing to `T`,
the inputs are `R = 2 n a` and `ε = 2 a T`. The check is evaluated by `decide +kernel`; the grid
scale `D` (a power of two) and the number `r` of squarings set the precision of `Real.expUpper`.

## Main definitions

* `Cslib.Probability.coshUpper`, `Cslib.Probability.residualCostUpper`,
  `Cslib.Probability.advantageBoundOk`.
* `Cslib.Probability.residualCostVarianceUpper`, `Cslib.Probability.advantageBoundVarOk`.

## Main results

* `Cslib.Probability.residualCost_le_residualCostUpper`
* `Cslib.Probability.sqrt_exp_mul_residualCost_le_of_advantageBoundOk`
* `Cslib.Probability.abs_measureReal_pi_gaussianMixture_components_sub_le_of_advantageBoundOk`
* `Cslib.Probability.residualCostVariance_le_residualCostVarianceUpper`
* `Cslib.Probability.sqrt_exp_mul_residualCostVariance_le_of_advantageBoundVarOk`
* `Cslib.Probability.abs_measureReal_pi_gaussianMixture_components_sub_le_of_advantageBoundVarOk`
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

/-- A rational upper bound on `residualCostVariance R V ε σsq`, through `Real.expUpper` and
`coshUpper`. -/
@[expose] def residualCostVarianceUpper (D r : ℕ) (R V ε σsq : ℚ) : ℚ :=
  Real.expUpper D r (V / (2 * σsq)) *
    (coshUpper D r ((R + ε) ^ 2 / σsq) + ε ^ 2 / σsq * Real.expUpper D r ((R + ε) ^ 2 / σsq) +
      coshUpper D r (R ^ 2 / σsq) - 2)

/-- `residualCostVarianceUpper` bounds `residualCostVariance` from above for a positive grid
scale, `0 < σsq`, `0 ≤ R`, `0 ≤ ε`, `(R + ε)² / σsq < 2 ^ r` and `V / (2 σsq) < 2 ^ r`. -/
theorem residualCostVariance_le_residualCostVarianceUpper {D : ℕ} (hD : 0 < D) (r : ℕ)
    {R V ε σsq : ℚ} (hσ : 0 < σsq) (hR : 0 ≤ R) (hε : 0 ≤ ε)
    (hr : (R + ε) ^ 2 / σsq < 2 ^ r) (hrV : V / (2 * σsq) < 2 ^ r) :
    residualCostVariance R V ε σsq ≤ residualCostVarianceUpper D r R V ε σsq := by
  have hle : R ^ 2 / σsq ≤ (R + ε) ^ 2 / σsq :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hR (by linarith) 2) hσ.le
  have hnn : 0 ≤ R ^ 2 / σsq := by positivity
  have hnn' : 0 ≤ (R + ε) ^ 2 / σsq := by positivity
  have e1 := exp_le_expUpper hD r (y := V / (2 * σsq)) hrV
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
  rw [residualCostVariance, residualCostVarianceUpper]
  push_cast
  refine mul_le_mul e1 ?_ hI ((exp_pos _).le.trans e1)
  have hε2 : 0 ≤ (ε : ℝ) ^ 2 / σsq := by positivity
  have := mul_le_mul_of_nonneg_left e2 hε2
  linarith

/-- A rational upper bound on `residualCost R ε σsq`: `residualCostVarianceUpper` at `V = R²`. -/
@[expose] def residualCostUpper (D r : ℕ) (R ε σsq : ℚ) : ℚ :=
  residualCostVarianceUpper D r R (R ^ 2) ε σsq

/-- `residualCostUpper` bounds `residualCost` from above for a positive grid scale, `0 < σsq`,
`0 ≤ R`, `0 ≤ ε` and `(R + ε)² / σsq < 2 ^ r`. -/
theorem residualCost_le_residualCostUpper {D : ℕ} (hD : 0 < D) (r : ℕ) {R ε σsq : ℚ}
    (hσ : 0 < σsq) (hR : 0 ≤ R) (hε : 0 ≤ ε) (hr : (R + ε) ^ 2 / σsq < 2 ^ r) :
    residualCost R ε σsq ≤ residualCostUpper D r R ε σsq := by
  have hle : R ^ 2 / σsq ≤ (R + ε) ^ 2 / σsq :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hR (by linarith) 2) hσ.le
  have hle' : R ^ 2 / (2 * σsq) ≤ R ^ 2 / σsq :=
    div_le_div_of_nonneg_left (sq_nonneg R) hσ (by linarith)
  have h := residualCostVariance_le_residualCostVarianceUpper hD r hσ hR hε hr
    (hle'.trans_lt (hle.trans_lt hr))
  rw [Rat.cast_pow] at h
  exact h

/-- **The advantage check.** It accepts when `0 < D`, `0 < σsq`, `0 ≤ R`, `0 ≤ ε`, `0 ≤ t`, the
arguments `(R + ε)² / σsq` and `N · residualCostUpper D r R ε σsq` of `Real.expUpper` are below
`2 ^ r`, and `expUpper (N · residualCostUpper) - 1 ≤ 4 t²`. -/
@[expose] def advantageBoundOk (D r : ℕ) (R ε σsq : ℚ) (N : ℕ) (t : ℚ) : Bool :=
  decide (0 < D) && decide (0 < σsq) && decide (0 ≤ R) && decide (0 ≤ ε) && decide (0 ≤ t) &&
    decide ((R + ε) ^ 2 / σsq < 2 ^ r) && decide (N * residualCostUpper D r R ε σsq < 2 ^ r) &&
    decide (Real.expUpper D r (N * residualCostUpper D r R ε σsq) - 1 ≤ 4 * t ^ 2)

/-- A per-trace cost `c` below a rational `cu` whose `Real.expUpper` test passes gives the
advantage bound `√(exp (N c) - 1) / 2 ≤ t`. -/
private theorem sqrt_exp_mul_le_of_le_expUpper {D r N : ℕ} {c : ℝ} {cu t : ℚ} (hD : 0 < D)
    (hc : c ≤ cu) (hN : N * cu < 2 ^ r) (hfin : Real.expUpper D r (N * cu) - 1 ≤ 4 * t ^ 2)
    (ht : 0 ≤ t) : √(exp (N * c) - 1) / 2 ≤ t := by
  have he := exp_le_expUpper hD r hN
  have hfin' : ((Real.expUpper D r (N * cu) : ℚ) : ℝ) - 1 ≤ 4 * (t : ℝ) ^ 2 := by
    exact_mod_cast hfin
  have ht' : (0 : ℝ) ≤ t := by exact_mod_cast ht
  have hmono : exp (N * c) ≤ exp (((N * cu : ℚ) : ℝ)) := by
    push_cast
    exact exp_le_exp.2 (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg N))
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  calc √(exp (N * c) - 1) ≤ √((2 * t) ^ 2) := sqrt_le_sqrt (by linarith)
    _ = t * 2 := by rw [sqrt_sq (by linarith)]; ring

/-- **Soundness of `advantageBoundOk`**: `√(exp (N · residualCost R ε σsq) - 1) / 2 ≤ t`. -/
theorem sqrt_exp_mul_residualCost_le_of_advantageBoundOk {D r : ℕ} {R ε σsq : ℚ} {N : ℕ} {t : ℚ}
    (h : advantageBoundOk D r R ε σsq N t = true) :
    √(exp (N * residualCost R ε σsq) - 1) / 2 ≤ t := by
  simp only [advantageBoundOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hD, hσ⟩, hR⟩, hε⟩, ht⟩, hr⟩, hN⟩, hfin⟩ := h
  exact sqrt_exp_mul_le_of_le_expUpper hD (residualCost_le_residualCostUpper hD r hσ hR hε hr)
    hN hfin ht

/-- **The advantage check with a variance bound.** As `advantageBoundOk`, with a rational bound
`V` on the variance of every trace in the Jensen factor (`residualCostVarianceUpper`); it also
checks `V / (2 σsq) < 2 ^ r`. -/
@[expose] def advantageBoundVarOk (D r : ℕ) (R V ε σsq : ℚ) (N : ℕ) (t : ℚ) : Bool :=
  decide (0 < D) && decide (0 < σsq) && decide (0 ≤ R) && decide (0 ≤ ε) && decide (0 ≤ t) &&
    decide ((R + ε) ^ 2 / σsq < 2 ^ r) && decide (V / (2 * σsq) < 2 ^ r) &&
    decide (N * residualCostVarianceUpper D r R V ε σsq < 2 ^ r) &&
    decide (Real.expUpper D r (N * residualCostVarianceUpper D r R V ε σsq) - 1 ≤ 4 * t ^ 2)

/-- **Soundness of `advantageBoundVarOk`**:
`√(exp (N · residualCostVariance R V ε σsq) - 1) / 2 ≤ t`. -/
theorem sqrt_exp_mul_residualCostVariance_le_of_advantageBoundVarOk {D r : ℕ}
    {R V ε σsq : ℚ} {N : ℕ} {t : ℚ} (h : advantageBoundVarOk D r R V ε σsq N t = true) :
    √(exp (N * residualCostVariance R V ε σsq) - 1) / 2 ≤ t := by
  simp only [advantageBoundVarOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hD, hσ⟩, hR⟩, hε⟩, ht⟩, hr⟩, hrV⟩, hN⟩, hfin⟩ := h
  exact sqrt_exp_mul_le_of_le_expUpper hD
    (residualCostVariance_le_residualCostVarianceUpper hD r hσ hR hε hr hrV) hN hfin ht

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
    (s s' : Fin N → S)
    (hA : ∀ j i u, ∑ k, (ℓ j i u k - ∑ u', ν (s j) i u' * ℓ j i u' k) ^ 2 ≤ A i ^ 2)
    (hA' : ∀ j i u, ∑ k, (ℓ j i u k - ∑ u', ν (s' j) i u' * ℓ j i u' k) ^ 2 ≤ A i ^ 2)
    {Z : ι → ℝ} {z : Fin N → ι → Fin d → ℝ} (hZ : ∀ j i u, ∑ k, (ℓ j i u k - z j i k) ^ 2 ≤ Z i ^ 2)
    (hτ : ∀ j i, ∑ u, |ν (s j) i u - ν (s' j) i u| ≤ 2 * τ i) (hR : ∑ i, |A i| ≤ R)
    (hε : ∑ i, 2 * |Z i| * τ i ≤ ε) (B : Set (Fin N → Fin d → ℝ)) :
    |(Measure.pi fun j => gaussianMixture (μ (s j)) (fun x => ∑ i, ℓ j i (x i)) v).real B -
        (Measure.pi fun j => gaussianMixture (μ (s' j)) (fun x => ∑ i, ℓ j i (x i)) v).real B| ≤
      t := by
  have hσ : (0 : ℝ) < σsq := by
    simp only [advantageBoundOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨-, hσ⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hok
    exact_mod_cast hσ
  exact (abs_measureReal_pi_gaussianMixture_components_sub_le μ ν hμ hσ hv s s' hA hA' hZ hτ hR hε
    B).trans
    (sqrt_exp_mul_residualCost_le_of_advantageBoundOk hok)

/-- **Kernel-checked advantage of masked traces, variance form.** In the setting of
`abs_measureReal_pi_gaussianMixture_components_sub_le_variance` with rational `R`, `V`, `ε` and
`σsq`, if `advantageBoundVarOk D r R V ε σsq N t` holds, every test (any set) on the record of
`N` traces has advantage at most `t`. -/
theorem abs_measureReal_pi_gaussianMixture_components_sub_le_of_advantageBoundVarOk
    {S ι : Type*} [Fintype ι] [DecidableEq ι] {U : ι → Type*} [∀ i, Fintype (U i)]
    [∀ i, MeasurableSpace (U i)] [∀ i, MeasurableSingletonClass (U i)]
    (μ : S → Measure (∀ i, U i)) [∀ s, IsProbabilityMeasure (μ s)] (ν : S → ∀ i, U i → ℝ)
    (hμ : ∀ s i (h : U i → ℝ), ∑ x, (μ s).real {x} * h (x i) = ∑ u, ν s i u * h u)
    {N d : ℕ} {ℓ : Fin N → ∀ i, U i → Fin d → ℝ} {A τ : ι → ℝ} {R V ε σsq t : ℚ} {v : ℝ≥0}
    {D r : ℕ} (hok : advantageBoundVarOk D r R V ε σsq N t = true) (hv : (σsq : ℝ) ≤ v)
    (s s' : Fin N → S)
    (hA : ∀ j i u, ∑ k, (ℓ j i u k - ∑ u', ν (s j) i u' * ℓ j i u' k) ^ 2 ≤ A i ^ 2)
    (hA' : ∀ j i u, ∑ k, (ℓ j i u k - ∑ u', ν (s' j) i u' * ℓ j i u' k) ^ 2 ≤ A i ^ 2)
    {Z : ι → ℝ} {z : Fin N → ι → Fin d → ℝ} (hZ : ∀ j i u, ∑ k, (ℓ j i u k - z j i k) ^ 2 ≤ Z i ^ 2)
    (hτ : ∀ j i, ∑ u, |ν (s j) i u - ν (s' j) i u| ≤ 2 * τ i) (hR : ∑ i, |A i| ≤ R)
    (hε : ∑ i, 2 * |Z i| * τ i ≤ ε)
    (hV : ∀ j, ∑ x, (μ (s' j)).real {x} *
      ∑ k, (∑ i, ℓ j i (x i) k - ∑ i, ∑ u, ν (s' j) i u * ℓ j i u k) ^ 2 ≤ V)
    (B : Set (Fin N → Fin d → ℝ)) :
    |(Measure.pi fun j => gaussianMixture (μ (s j)) (fun x => ∑ i, ℓ j i (x i)) v).real B -
        (Measure.pi fun j => gaussianMixture (μ (s' j)) (fun x => ∑ i, ℓ j i (x i)) v).real B| ≤
      t := by
  have hσ : (0 : ℝ) < σsq := by
    simp only [advantageBoundVarOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, hσ⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hok
    exact_mod_cast hσ
  exact (abs_measureReal_pi_gaussianMixture_components_sub_le_variance μ ν hμ hσ hv s s' hA hA' hZ
    hτ hR hε hV B).trans (sqrt_exp_mul_residualCostVariance_le_of_advantageBoundVarOk hok)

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

/-- **The variance form is strictly better.** The leakage of the first example (`R = 1`,
`ε = 1 / 100`) at noise variance `4`, with every trace's variance at most `1 / 5` (instead of
`R² = 1`): the radius form cannot certify advantage `1 / 2` for `10` traces
(`√(exp (10 · residualCost) - 1) / 2 ≈ 0.517`), while the variance form does (`≈ 0.482`). -/
private example :
    advantageBoundOk (2 ^ 64) 30 1 (1 / 100) 4 10 (1 / 2) = false ∧
      advantageBoundVarOk (2 ^ 64) 30 1 (1 / 5) (1 / 100) 4 10 (1 / 2) = true := by
  decide +kernel

end Cslib.Probability
