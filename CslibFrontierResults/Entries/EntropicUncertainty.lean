/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Fourier.ContinuousEntropicUncertainty

/-! # Białynicki-Birula–Mycielski continuous entropic uncertainty inequality -/

register_result "bbm-entropic-uncertainty" where
  title := "Białynicki-Birula–Mycielski continuous entropic uncertainty inequality"
  topic := "quantum information"
  sources := [
    { paper := BBM1975,
      theorem := "Eq. (1) (n-dimensional normalized continuous entropic uncertainty inequality)",
      locator := "Commun. math. Phys. 44 (1975), Eq. (1), p. 129; derivation via Eqs. (2)–(4), \
        p. 130; Gaussian equality remark, p. 131" },
    { paper := BialynickiBirulaRudnicki2010,
      theorem := "§3.3 Eq. (89) (1D normalized continuous Shannon inequality)",
      locator := "arXiv:1001.4668v2 (2011), §3.3 Eq. (89), p. 23 (under Eq. (90) normalization, \
        p. 23, via Rényi Eqs. (87)–(88) as α, β → 1); §3.3.1 opening Gaussian remark, p. 24" }
  ]
  theorems := [
    Cslib.ForMathlib.Analysis.Fourier.diffEntropy_add_fourier_ge_of_memLp,
    Cslib.ForMathlib.Analysis.Fourier.diffEntropy_add_fourier_ge_of_memLp_fourier
  ]
  corollaries := [
    Cslib.ForMathlib.Analysis.Fourier.diffEntropy_add_fourier_euclidean_ge_of_memLp,
    Cslib.ForMathlib.Analysis.Fourier.diffEntropy_add_fourier_real_ge_of_memLp,
    Cslib.ForMathlib.Analysis.Fourier.diffEntropy_add_fourierIntegral_ge,
    Cslib.ForMathlib.Analysis.Fourier.diffEntropy_add_fourier_schwartz_ge
  ]
  review := .recorded
  scope := "For any finite-dimensional real inner product space V (arbitrary dimension \
    n = Module.finrank ℝ V, including EuclideanSpace ℝ (Fin n) and 1D ℝ) and any \
    L²-normalized wave function f ∈ L²(V) (‖f‖ = 1) whose Shannon entropy densities \
    Real.negMulLog (‖f x‖ ^ 2) and Real.negMulLog (‖(𝓕 f) ξ‖ ^ 2) are integrable and which \
    lies (either in position or in frequency) in L^{p₀}(V) for some 1 < p₀ < 2 (discharged \
    automatically for L¹ ∩ L² and Schwartz functions 𝓢(V, ℂ)), the sum of \
    position and momentum differential entropies is bounded below by \
    n * Real.log (Real.exp 1 / 2) = n * (1 - Real.log 2). Under Mathlib's unitary Fourier \
    transform 𝓕 f ξ = ∫ x, 𝐞 (-inner ℝ x ξ) • f x (versus BBM1975's (2π)^{-n/2} \
    convention), the frequency differential entropy shifts by -n ln (2π), matching \
    n * (1 + ln π) in BBM1975 Eq. (1) and 1 + ln π in BialynickiBirulaRudnicki2010 Eq. (89). \
    Proved by differentiating the sharp Babenko–Beckner Hausdorff–Young inequality at p = 2⁻ via \
    dominated convergence; private centered isotropic Gaussian sharpness witnesses discharge all \
    four hypotheses of diffEntropy_add_fourierIntegral_ge and verify exact attainment in n \
    dimensions and ℝ. Gap vs. the full classical statement: arbitrary L² wave functions without \
    an L^{p₀} (1 < p₀ < 2) assumption in position or frequency, the unnormalized n-dimensional \
    and 1D inequalities (BBM1975 p. 130; BialynickiBirulaRudnicki2010 Eq. (91)), the §3.3.1 \
    variance-constrained maximum-entropy theorem (BialynickiBirulaRudnicki2010 Eqs. (92)–(95)), \
    uniqueness of Gaussian extremizers (conjectured in BBM1975, p. 131), the \
    Heisenberg/Gross–Nelson consequences (Eqs. (6)–(8)), and the angle–angular-momentum \
    analog (Eq. (9)) are not formalized."
