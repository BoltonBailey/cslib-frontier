/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.TwoProverGame.LowIndividualDegree.BoundedPolynomial
public import CslibFrontier.Foundations.Quantum.Algebra.CompletedMeasurement
public import Mathlib.Algebra.BigOperators.Expect
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Probability.InnerProductResampling
import CslibFrontier.Foundations.Quantum.Algebra.MeasurementMixture

/-!
# Polynomial measurements, averaged point effects, and weighted point variance

Postprocess each successful polynomial outcome by evaluation at a point, define
the uniform averaged point effects that form the self-improvement SDP objective,
and bound the weighted point variance by single-coordinate resampling.

## Main definitions

* `Cslib.PCP.LowIndividualDegree.evaluatePolynomialMeasurement`: point
  evaluation of a polynomial measurement with failure.
* `Cslib.PCP.LowIndividualDegree.averagePolynomialPointEffect`: the effect
  of matching the polynomial at a uniformly sampled point.
* `Cslib.PCP.LowIndividualDegree.weightedPointVariance`: the weighted variation
  at independently sampled points.
* `Cslib.PCP.LowIndividualDegree.weightedPointResampling`: the variation when
  one uniformly chosen coordinate is resampled.
-/

public section

namespace Cslib.PCP.LowIndividualDegree

open Cslib.Quantum Finset MvPolynomial
open scoped BigOperators Real

section OrderedRing

variable {F A : Type*} {m d : ℕ} [Field F] [Fintype F] [DecidableEq F]
  [Ring A] [PartialOrder A] [IsOrderedAddMonoid A]

/-- Evaluate the polynomial outcomes of a measurement at a point, preserving failure. -/
@[expose] noncomputable def evaluatePolynomialMeasurement
    (M : Measurement (Option (BoundedPolynomial F m d)) A) (u : Fin m → F) :
    Measurement (Option F) A :=
  M.map (Option.map fun q => eval u q.val)

@[simp] theorem evaluatePolynomialMeasurement_effect_none
    (M : Measurement (Option (BoundedPolynomial F m d)) A) (u : Fin m → F) :
    (evaluatePolynomialMeasurement M u).effect none = M.effect none := by
  classical
  rw [evaluatePolynomialMeasurement, Measurement.map_effect, sum_filter, Fintype.sum_option]
  simp

/-- The effect of a successful value sums precisely the polynomials evaluating to it. -/
theorem evaluatePolynomialMeasurement_effect_some
    (P : Measurement (Option (BoundedPolynomial F m d)) A) (u : Fin m → F) (b : F) :
    (evaluatePolynomialMeasurement P u).effect (some b) =
      ∑ g with eval u g.val = b, P.effect (some g) :=
  P.map_option_effect_some (fun g => eval u g.val) b

end OrderedRing

section CStarAlgebra

variable {F A : Type*} {m d : ℕ} [Field F] [Fintype F]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Evaluating the polynomial outcome does not change the total successful effect. -/
theorem evaluatePolynomialMeasurement_successfulEffect [DecidableEq F]
    (P : Measurement (Option (BoundedPolynomial F m d)) A) (u : Fin m → F) :
    (evaluatePolynomialMeasurement P u).successfulEffect = P.successfulEffect := by
  have hh := congrArg (fun x : A => 1 - x) (evaluatePolynomialMeasurement_effect_none P u)
  simpa only [Measurement.effect_none_eq_one_sub_successfulEffect, sub_sub_cancel] using hh

/-- Summing any state expectation linear in `(evaluatePolynomialMeasurement P u).effect (some b)`
and `b`-dependent left/right operators factors fiberwise over bounded polynomials. -/
theorem sum_re_mul_evaluatePolynomialMeasurement_some [DecidableEq F] (φ : AlgState A)
    (P : Measurement (Option (BoundedPolynomial F m d)) A) (u : Fin m → F)
    (L R : F → A) :
    (∑ b : F, (φ (L b * ((evaluatePolynomialMeasurement P u).effect (some b) * R b))).re) =
      ∑ g : BoundedPolynomial F m d,
        (φ (L (eval u g.val) * (P.effect (some g) * R (eval u g.val)))).re := by
  simp only [evaluatePolynomialMeasurement_effect_some, mul_sum, sum_mul, map_sum, Complex.re_sum]
  conv_rhs => rw [← sum_fiberwise univ (fun g : BoundedPolynomial F m d => eval u g.val)]
  exact sum_congr rfl fun b _ => sum_congr rfl fun g hg => by rw [(mem_filter.mp hg).2]

/-- The true effect of the uniform mixture of tests for the value of a fixed polynomial. -/
noncomputable def averagePolynomialPointEffect [DecidableEq F]
    (B : (Fin m → F) → Measurement F A) (g : BoundedPolynomial F m d) : A :=
  (Measurement.mixture (Cslib.Probability.PMF.uniformOfFintype (Fin m → F))
    (fun u => (B u).map (fun a => decide (a = eval u g.val)))).effect true

/-- The effect is the uniform average of the corresponding point effects. -/
theorem averagePolynomialPointEffect_eq [DecidableEq F] (B : (Fin m → F) → Measurement F A)
    (g : BoundedPolynomial F m d) : averagePolynomialPointEffect B g =
      (Fintype.card ((Fin m → F)) : ℝ)⁻¹ • ∑ u : (Fin m → F), (B u).effect (eval u g.val) := by
  rw [averagePolynomialPointEffect, Measurement.mixture_uniform_effect]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  simp [Measurement.map_effect, sum_filter]

/-- The uniform average is a positive contraction, so the identity is always a majorant. -/
theorem averagePolynomialPointEffect_mem_Icc [DecidableEq F] (B : (Fin m → F) → Measurement F A)
    (g : BoundedPolynomial F m d) : averagePolynomialPointEffect B g ∈ Set.Icc (0 : A) 1 :=
  ⟨Measurement.nonneg _ true, Measurement.effect_le_one _ true⟩

/-- An operator commuting with all the point effects also commutes with their average. -/
theorem commute_averagePolynomialPointEffect [DecidableEq F]
    (B : (Fin m → F) → Measurement F A) (g : BoundedPolynomial F m d) (C : A)
    (hc : ∀ u b, Commute C ((B u).effect b)) : Commute C (averagePolynomialPointEffect B g) := by
  rw [averagePolynomialPointEffect_eq]
  exact (Commute.sum_left _ _ _ fun u _ => (hc u _).symm).symm.smul_right _

/-- Averaging the left-multiplied point effect recovers `averagePolynomialPointEffect`. -/
theorem expect_re_mul_effect_eq_averagePolynomialPointEffect [DecidableEq F] (φ : AlgState A)
    (B : (Fin m → F) → Measurement F A) (C : A) (g : BoundedPolynomial F m d) :
    (𝔼 u : Fin m → F, (φ (C * (B u).effect (eval u g.val))).re) =
      (φ (C * averagePolynomialPointEffect B g)).re := by
  rw [averagePolynomialPointEffect_eq, mul_smul_comm, mul_sum, AlgState.re_apply_uniformAverage]

/-- Averaging the right-multiplied point effect recovers `averagePolynomialPointEffect`. -/
theorem expect_re_effect_mul_eq_averagePolynomialPointEffect [DecidableEq F] (φ : AlgState A)
    (B : (Fin m → F) → Measurement F A) (C : A) (g : BoundedPolynomial F m d) :
    (𝔼 u : Fin m → F, (φ ((B u).effect (eval u g.val) * C)).re) =
      (φ (averagePolynomialPointEffect B g * C)).re := by
  rw [averagePolynomialPointEffect_eq, smul_mul_assoc, sum_mul, AlgState.re_apply_uniformAverage]

/-- The weighted state distance between point effects selected by the same polynomial
at independent uniform points. This uses the sum over polynomial outcomes. -/
@[expose] noncomputable def weightedPointVariance (φ : AlgState A)
    (L : (Fin m → F) → Measurement F A)
    (T : Measurement (BoundedPolynomial F m d) A) : ℝ :=
  𝔼 u : Fin m → F, 𝔼 v : Fin m → F, ∑ g,
    let D := (L v).effect (eval v g.val) - (L u).effect (eval u g.val)
    (φ (star D * T.effect g * D)).re

/-- The weighted state distance when resampling one uniform coordinate. -/
@[expose] noncomputable def weightedPointResampling
    (φ : AlgState A) (L : (Fin m → F) → Measurement F A)
    (T : Measurement (BoundedPolynomial F m d) A) : ℝ :=
  𝔼 i : Fin m, 𝔼 u : Fin m → F, 𝔼 a : F, ∑ g,
    let v := Function.update u i a
    let D := (L v).effect (eval v g.val) - (L u).effect (eval u g.val)
    (φ (star D * T.effect g * D)).re

/-- A step of the low-degree variance estimate. The global weighted point variance
is at most the dimension times the variance under a uniform coordinate update. -/
theorem weightedPointVariance_le_resampling (φ : AlgState A)
    (L : (Fin m → F) → Measurement F A) (T : Measurement (BoundedPolynomial F m d) A) :
    weightedPointVariance φ L T ≤ m * weightedPointResampling φ L T := by
  classical
  choose K hK using fun g => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (T.nonneg g)
  let : InnerProductSpace ℝ φ.toPositiveLinearMap.GNS := InnerProductSpace.complexToReal
  let V (g : BoundedPolynomial F m d) (u : Fin m → F) : φ.toPositiveLinearMap.GNS :=
    φ.toPreGNS (K g * (L u).effect (eval u g.val))
  have he (g : BoundedPolynomial F m d) (u v : Fin m → F) :
      (φ (star ((L v).effect (eval v g.val) - (L u).effect (eval u g.val)) * T.effect g *
        ((L v).effect (eval v g.val) - (L u).effect (eval u g.val)))).re =
        ‖V g u - V g v‖ ^ 2 := by
    rw [norm_sub_rev, ← UniformSpace.Completion.coe_sub, UniformSpace.Completion.norm_coe,
      ← map_sub, ← mul_sub]
    change _ = φ.norm (K g * _) ^ 2
    rw [AlgState.norm_sq, hK g, star_mul, mul_assoc, mul_assoc, ← mul_assoc]
  simp only [weightedPointVariance, weightedPointResampling, he]
  rw [show (m : ℝ) = Fintype.card (Fin m) by simp, Fintype.card_mul_expect]
  simp only [expect_sum_comm]
  rw [sum_comm]
  exact sum_le_sum fun g _ =>
    Cslib.ForMathlib.Fintype.expect_expect_norm_sub_sq_le_sum_expect_expect_norm_sub_update_sq (V g)

/-- Averaging the pointwise square-root variance over independent points is bounded by
the square root of `weightedPointVariance`. -/
theorem expect_sqrt_le_sqrt_weightedPointVariance (φ : AlgState A)
    (L : (Fin m → F) → Measurement F A) (T : Measurement (BoundedPolynomial F m d) A) :
    (𝔼 u : Fin m → F, 𝔼 v : Fin m → F,
      √(∑ g, let D := (L v).effect (eval v g.val) - (L u).effect (eval u g.val)
        (φ (star D * T.effect g * D)).re)) ≤
      √(weightedPointVariance φ L T) := by
  simpa only [Fintype.expect_prod_type, weightedPointVariance] using
    Fintype.expect_sqrt_le_sqrt_expect
      (fun z : (Fin m → F) × (Fin m → F) => ∑ g,
        let D := (L z.2).effect (eval z.2 g.val) - (L z.1).effect (eval z.1 g.val)
        (φ (star D * T.effect g * D)).re)
      (fun z => sum_nonneg fun g _ => φ.re_apply_nonneg
        (star_left_conjugate_nonneg (T.nonneg g)
          ((L z.2).effect (eval z.2 g.val) - (L z.1).effect (eval z.1 g.val))))

end CStarAlgebra

end Cslib.PCP.LowIndividualDegree
