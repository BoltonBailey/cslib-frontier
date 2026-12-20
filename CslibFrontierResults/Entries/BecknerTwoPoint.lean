/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.MeasureTheory.Integral.MinkowskiIntegral
import CslibFrontier.Foundations.Analysis.Fourier.BecknerTwoPoint

/-! # Beckner's complex two-point inequality and single-input product-kernel estimate -/

register_result "beckner-product-kernel-tensorization" where
  title := "Minkowski integral inequality and single-input product-kernel estimate"
  topic := "probability"
  sources := [
    { paper := Beckner1975,
      theorem := "Lemma 2",
      locator := "PNAS 72(2), Feb 1975, p. 639 (DOI: 10.1073/pnas.72.2.638)" }
  ]
  theorems := [
    Cslib.ForMathlib.MeasureTheory.lintegral_rpow_lintegral_le_lintegral_lintegral_rpow,
    Cslib.ForMathlib.MeasureTheory.lintegral_eLpNorm_rpow_le_lintegral_eLpNorm_rpow,
    Cslib.ForMathlib.MeasureTheory.eLpNorm_kernelOp_prod_le
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check by s622_beckner_source (@edemaine, \
    not human review) at 5b246a5bd2ff against Beckner (1975) PNAS 72(2), p. 639, Lemma 2 and \
    footnote † (https://www.pnas.org/doi/pdf/10.1073/pnas.72.2.638#page=2) in \
    https://github.com/cslib-community/cslib-frontier/pull/18633#pullrequestreview-6426058668 \
    (paired with code approval by schoppmp-rev-18633-r2 at 5b246a5bd2ff in \
    https://github.com/cslib-community/cslib-frontier/pull/18633#pullrequestreview-6425736849). \
    Updated the Lemma 2 entry title, scope, and manual/sources.md attributions afterward \
    without modifying any CslibFrontier/ declarations."
  scope := "Proves Minkowski's integral inequality for ℝ≥0∞-valued functions (1 ≤ r) and the \
    iterated eLpNorm commutation bound (0 < p ≤ q) on s-finite spaces (with footnote † in \
    Beckner 1975, p. 639, citing E. M. Stein 1970, p. 271 for Minkowski's integral \
    inequality). Beckner's Lemma 2 proves the full L^p → L^q product operator contraction for \
    bounded factors, whereas Lean proves the single-input product-kernel estimate \
    (eLpNorm_kernelOp_prod_le) with bound C₁ * C₂ over an RCLike scalar field 𝕜 for an \
    AEStronglyMeasurable input f under joint kernel measurability (hK₁, hK₂), single-factor \
    L^p → L^q bounds on Integrable inputs (hT₁, hT₂), and documented Fubini and iterated \
    integrability assumptions (hFubini, hInt₁, hInt₂), rather than a full L^p(μ₁.prod μ₂) \
    operator extension."

register_result "beckner-two-point" where
  title := "Beckner's complex two-point inequality"
  topic := "probability"
  sources := [
    { paper := Beckner1975,
      theorem := "Lemma 1 (eq. [9])",
      locator := "PNAS 72(2), Feb 1975, p. 639, eq. [9] (DOI: 10.1073/pnas.72.2.638)" }
  ]
  theorems := [
    Cslib.ForMathlib.Analysis.Fourier.norm_add_mul_I_sqrt_twoPoint_le,
    Cslib.ForMathlib.Analysis.Fourier.eLpNorm_twoPointOp_le
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check by s622_beckner_source (@edemaine, \
    not human review) at 5b246a5bd2ff against Beckner (1975) PNAS 72(2), p. 639, Lemma 1 \
    eq. [9] (https://www.pnas.org/doi/pdf/10.1073/pnas.72.2.638#page=2) in \
    https://github.com/cslib-community/cslib-frontier/pull/18633#pullrequestreview-6426058668 \
    (paired with code approval by schoppmp-rev-18633-r2 at 5b246a5bd2ff in \
    https://github.com/cslib-community/cslib-frontier/pull/18633#pullrequestreview-6425736849)."
  scope := "Covers Beckner's complex two-point inequality on uniform Bool space \
    (ProbabilityTheory.uniformOn (Set.univ : Set Bool)) for all 1 < p ≤ 2 with Hölder \
    conjugate q and ω = i √(p - 1), in both scalar form (norm_add_mul_I_sqrt_twoPoint_le) and \
    operator form (eLpNorm_twoPointOp_le), matching Beckner (1975) Lemma 1's complex-valued \
    and balanced binary domain."
