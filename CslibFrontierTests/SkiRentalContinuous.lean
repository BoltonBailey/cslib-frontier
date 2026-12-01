/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Online.SkiRental.Continuous
public import CslibFrontier.DataStructure.Online.SkiRental.Randomized
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tests for continuous-time randomized ski rental and asymptotic discrete lower bound

Boundary witnesses (`x = t`, break-even equality at `x = B`), concrete `B = 1` continuous-time
identities, nonvacuity and tightness of the continuous lower bound via `buyMeasure`, a point-mass
impossibility witness, and a concrete instance of the asymptotic discrete lower bound with a
nonzero finite additive constant.
-/

public section

namespace CslibFrontierTests.SkiRentalContinuous

open Cslib.DataStructure.Online Cslib.DataStructure.Online.SkiRental
open MeasureTheory
open scoped ENNReal

/-! ### Continuous-time boundary and deterministic break-even -/

/-- At the boundary `x = t`, the skier buys and pays `t + B`. -/
example (B t : ℝ) : continuousCost B t t = t + B := by
  simp only [continuousCost, lt_self_iff_false, ↓reduceIte]

/-- Strictly before the buy time (`x < t`), the skier only pays rent `x`. -/
example : continuousCost 1 1 (1 / 2) = 1 / 2 := by
  unfold continuousCost
  norm_num

/-- Break-even (`t = B`) attains exact `2`-competitiveness at the boundary `x = B`. -/
example (B : ℝ) : continuousCost B B B = 2 * continuousOpt B B := by
  simp only [continuousCost, lt_self_iff_false, ↓reduceIte, continuousOpt, min_self]
  ring

/-! ### Concrete `B = 1` continuous-time upper bound -/

example : ∫ t in (0 : ℝ)..1, buyDensity 1 t = 1 :=
  integral_buyDensity one_pos

example : ∫ t in (0 : ℝ)..1, buyDensity 1 t * continuousCost 1 t (1 / 2) =
    (Real.exp 1 / (Real.exp 1 - 1)) * (1 / 2) := by
  rw [integral_buyDensity_mul_continuousCost one_pos (by norm_num), continuousOpt]
  norm_num

example : ∫ t in (0 : ℝ)..1, buyDensity 1 t * continuousCost 1 t 2 =
    Real.exp 1 / (Real.exp 1 - 1) := by
  rw [integral_buyDensity_mul_continuousCost one_pos (by norm_num), continuousOpt]
  norm_num

/-! ### Nonvacuity and tightness of the continuous lower bound -/

/-- `buyMeasure 1` witnesses that the hypotheses of the `lintegral` lower bound are satisfiable
and tight at `e / (e - 1)`. -/
example :
    ENNReal.ofReal (Real.exp 1 / (Real.exp 1 - 1)) ≤
      ENNReal.ofReal (Real.exp 1 / (Real.exp 1 - 1)) := by
  have : IsProbabilityMeasure (buyMeasure 1) := isProbabilityMeasure_buyMeasure one_pos
  refine exp_div_exp_sub_one_le_of_continuous_competitive one_pos (buyMeasure 1)
    (buyMeasure_Iio_zero 1) fun x hx => ?_
  rw [lintegral_buyMeasure_continuousCost one_pos hx,
    ENNReal.ofReal_mul (div_nonneg (Real.exp_pos 1).le
      (sub_nonneg.mpr (Real.one_le_exp zero_le_one)))]

/-- `buyMeasure 1` also witnesses nonvacuity and tightness of the Bochner-integral lower bound. -/
example : Real.exp 1 / (Real.exp 1 - 1) ≤ Real.exp 1 / (Real.exp 1 - 1) := by
  have : IsProbabilityMeasure (buyMeasure 1) := isProbabilityMeasure_buyMeasure one_pos
  exact exp_div_exp_sub_one_le_of_continuous_competitive_real one_pos (buyMeasure 1)
    (buyMeasure_Iio_zero 1)
    (fun x hx => (integral_buyMeasure_continuousCost one_pos hx).le)

/-- No probability measure on `[0, ∞)` (for instance the deterministic point mass at `t = 1`) can
be `(3/2)`-competitive for continuous ski rental with `B = 1`, since `3/2 < e / (e - 1)`. -/
example : ¬ ∀ x ≥ 0,
    ∫⁻ t, ENNReal.ofReal (continuousCost 1 t x) ∂(Measure.dirac (1 : ℝ)) ≤
      ENNReal.ofReal (3 / 2) * ENNReal.ofReal (continuousOpt 1 x) := by
  intro h
  have hsupp : Measure.dirac (1 : ℝ) (Set.Iio 0) = 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Iio,
      Set.indicator_of_notMem (by norm_num : (1 : ℝ) ∉ Set.Iio 0)]
  have hle := exp_div_exp_sub_one_le_of_continuous_competitive one_pos (Measure.dirac 1) hsupp h
  have hreal : Real.exp 1 / (Real.exp 1 - 1) ≤ 3 / 2 :=
    (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hle
  have hlt : 3 / 2 < Real.exp 1 / (Real.exp 1 - 1) := by
    rw [lt_div_iff₀ (by linarith [Real.exp_one_gt_d9])]
    linarith [Real.exp_one_lt_d9]
  linarith

/-! ### Asymptotic discrete lower bound with arbitrary finite additive constant -/

/-- With additive constant `1000`, no randomized discrete ski-rental strategy achieves ratio
`3 / 2 < e / (e - 1)` once the purchase price `B` is sufficiently large. -/
example : ∃ B₀ : ℕ, ∀ B ≥ B₀, ∀ μ : RandStrategy (problem B),
    ¬ RandStrategy.IsCompetitive μ (ENNReal.ofReal (3 / 2)) 1000 := by
  have hlt : 3 / 2 < Real.exp 1 / (Real.exp 1 - 1) := by
    rw [lt_div_iff₀ (by linarith [Real.exp_one_gt_d9])]
    linarith [Real.exp_one_lt_d9]
  have hc : ENNReal.ofReal (3 / 2) < ENNReal.ofReal (Real.exp 1 / (Real.exp 1 - 1)) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hlt
  exact Filter.eventually_atTop.mp
    (not_isCompetitive_eventually_of_lt hc (ENNReal.natCast_ne_top 1000))

/-- Contrast: for a fixed purchase price (`B = 10`), break-even is `(1, 9)`-competitive, showing
why the asymptotic `B → ∞` quantifier is necessary whenever the additive constant is nonzero. -/
example : RandStrategy.IsCompetitive (PMF.pure (breakEven 10)) (1 : ℕ) (9 : ℕ) :=
  (RandStrategy.isCompetitive_pure_iff _ 1 9).mpr (breakEven_isCompetitive_one 10)

end CslibFrontierTests.SkiRentalContinuous
