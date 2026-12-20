/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Fourier.BabenkoBeckner

/-! # Babenko–Beckner sharp Hausdorff–Young inequality -/

register_result "babenko-beckner-sharp-hausdorff-young" where
  title := "Babenko–Beckner sharp Hausdorff–Young inequality"
  topic := "probability"
  sources := [
    { paper := Beckner1975,
      theorem := "Theorem 1 (eqs. [5]–[6])",
      locator := "PNAS 72(2), Feb 1975, pp. 638 and 640–641, eqs. [5]–[6] \
        (DOI: 10.1073/pnas.72.2.638)" }
  ]
  theorems := [
    Cslib.ForMathlib.Analysis.Fourier.eLpNorm_fourier_le_beckner,
    Cslib.ForMathlib.Analysis.Fourier.norm_becknerFourierNDCLM_le
  ]
  corollaries := [
    Cslib.ForMathlib.Analysis.Fourier.eLpNorm_fourier_real_le_beckner,
    Cslib.ForMathlib.Analysis.Fourier.eLpNorm_fourier_euclidean_le_beckner
  ]
  review := .recorded
  scope := "Covers all real exponents 1 < p ≤ 2 with Hölder conjugate q (p⁻¹ + q⁻¹ = 1) over \
    any finite-dimensional real inner product space V (via eLpNorm_fourier_le_beckner on \
    integrable functions and the Lp-bounded continuous linear extension becknerFourierNDCLM, \
    proved compatible with L¹ Fourier integrals, L² Plancherel transforms, and tempered \
    distributions), specialized to ℝ and EuclideanSpace ℝ (Fin n). Sharpness on the 1D Gaussian \
    exp(-π x²) and p = 2 Plancherel saturation are checked in private examples; uniqueness of \
    all Gaussian extremizers and Sobolev inequalities are not included."
