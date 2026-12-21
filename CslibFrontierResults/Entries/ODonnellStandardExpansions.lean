/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.BooleanAnalysis.HemiIcosahedron
import CslibFrontier.Foundations.BooleanAnalysis.StandardExpansions

/-!
# Collected results: Fourier expansions and degrees of standard Boolean functions
-/

register_result "odonnell-standard-fourier-expansions" where
  title := "Fourier expansions of standard Boolean functions (AND/OR, densities, Equ/NAE, CQ_n)"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 1.1(a), (b), (d)–(f), (h)–(m), (p)",
      locator := "arXiv:2105.10386v1, §1.7, printed pp. 33–34" }
  ]
  theorems := [
    Cslib.BitString.fourierCoeff_signVal_decide_forall,
    Cslib.BitString.fourierCoeff_signVal_decide_exists,
    Cslib.BitString.fourierCoeff_signVal_threshold_self,
    Cslib.BitString.fourierCoeff_signVal_threshold_one_right,
    Cslib.BitString.fourierCoeff_uniformDensity_singleton,
    Cslib.BitString.fourierCoeff_uniformDensity_edge,
    Cslib.BitString.fourierCoeff_prodDensity,
    Cslib.BitString.fourierCoeff_prodDensity_const,
    Cslib.BitString.fourierCoeff_bitVal_equ,
    Cslib.BitString.fourierCoeff_bitVal_nae,
    Cslib.BitString.equ_fin3_eq_mod3,
    Cslib.BitString.fourierCoeff_signVal_sel,
    Cslib.BitString.fourierCoeff_bitVal_oxr,
    Cslib.BitString.fourierCoeff_signVal_sort4,
    Cslib.BitString.fourierCoeff_signVal_completeQuadratic,
    Cslib.BitString.abs_fourierCoeff_signVal_completeQuadratic_even,
    Cslib.BitString.fourierCoeff_signVal_completeQuadratic_odd_eq_zero,
    Cslib.BitString.abs_fourierCoeff_signVal_completeQuadratic_odd
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet six-point agent source check by rev-comm-18751 \
    (under SamuelSchlesinger) against O'Donnell (arXiv:2105.10386v1, §1.7, pp. 33–34): \
    https://github.com/cslib-community/cslib-frontier/pull/18751#issuecomment-7874991198"
  scope := "Covers all remaining subparts of Exercise 1.1 alongside the existing point indicator \
    (c, Fourier.lean), point-density formula fourierCoeff_density_pure (d, Density.lean, \
    odonnell-point-density-fourier), inner product mod 2 (g, InnerProduct.lean), hemi-icosahedron \
    HI (n, HemiIcosahedron.lean, odonnell-hemi-icosahedron-fourier), and odd majority (o, \
    MajorityFourier.lean): general n-bit AND/OR (and threshold n n / threshold n 1 specializing \
    to min₂, min₃, max₃), the Foundations subset-density counterpart \
    fourierCoeff_uniformDensity_singleton for (d) and edge densities for (e), coordinatewise \
    product densities 2^|ι| * meanWeight μ with mean ρ, Equ_n (whose Fin 3 instance is mod₃) and \
    NAE_n, concrete 3-/4-bit functions Sel, OXR, and Sort₄, and the complete quadratic function \
    CQ_n (bent for even n = 2m, half-support 2^(-m) for odd n = 2m + 1)."

register_result "odonnell-standard-fourier-degrees" where
  title := "Exact real Fourier degree classification of Exercise 1.1 functions"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 1.10(c)",
      locator := "arXiv:2105.10386v1, §1.7, printed p. 36" }
  ]
  theorems := [
    Cslib.BitString.totalDegree_signVal_decide_forall,
    Cslib.BitString.totalDegree_signVal_decide_exists,
    Cslib.BitString.totalDegree_ite_eq,
    Cslib.BitString.totalDegree_uniformDensity_singleton,
    Cslib.BitString.totalDegree_uniformDensity_edge,
    Cslib.BitString.totalDegree_prodDensity_const,
    Cslib.BitString.totalDegree_signVal_dotProduct_fstBits_sndBits,
    Cslib.BitString.totalDegree_bitVal_equ,
    Cslib.BitString.totalDegree_bitVal_nae,
    Cslib.BitString.totalDegree_signVal_sel,
    Cslib.BitString.totalDegree_bitVal_oxr,
    Cslib.BitString.totalDegree_signVal_sort4,
    Cslib.BitString.totalDegree_signVal_majority,
    Cslib.BitString.totalDegree_signVal_completeQuadratic
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet six-point agent source check by rev-comm-18751 \
    (under SamuelSchlesinger) against O'Donnell (arXiv:2105.10386v1, §1.7, p. 36): \
    https://github.com/cslib-community/cslib-frontier/pull/18751#issuecomment-7874991198"
  scope := "Computes the exact real Fourier degree totalDegree for every Exercise 1.1 family in \
    StandardExpansions.lean (with Kushilevitz's HI in odonnell-hemi-icosahedron-fourier), \
    distinguishing full degree n from nontrivial degree (< n): edge density (n - 1), \
    constant-mean product density at ρ = 0 (0), Equ_n for odd n (n - 1), NAE_n for odd n ≥ 3 \
    (n - 1; for n ≤ 1, bitVal ℝ ∘ nae is identically 0 and totalDegree 0 = 0, whereas O'Donnell \
    assumes f is not identically 0), Sel (2 < 3), mod₃ = Equ₃ (2 < 3), Sort₄ (2 < 4), and CQ_n \
    for n ≡ 1 (mod 4) (n - 1). Parts (a)–(b) of Exercise 1.10 are outside this entry's scope."

register_result "odonnell-hemi-icosahedron-fourier" where
  title := "Fourier expansion and degree of Kushilevitz's hemi-icosahedron function HI"
  topic := "analysis of Boolean functions"
  sources := [
    { paper := ODonnell2014, theorem := "Exercise 1.1(n), Exercise 1.10(c)",
      locator := "arXiv:2105.10386v1, §1.7, printed pp. 34, 36, Figure 1.2" }
  ]
  theorems := [
    Cslib.BitString.hemiIcosahedron_mod_three_ne_zero,
    Cslib.BitString.fourierCoeff_signVal_hemiIcosahedron,
    Cslib.BitString.totalDegree_signVal_hemiIcosahedron
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet six-point agent source check by rev-comm-18751 \
    (under SamuelSchlesinger) against O'Donnell (arXiv:2105.10386v1, §1.7, pp. 34, 36, Fig. 1.2): \
    https://github.com/cslib-community/cslib-frontier/pull/18751#issuecomment-7874991198"
  scope := "Covers Kushilevitz's 6-variable hemi-icosahedron Boolean function HI (O'Donnell \
    Figure 1.2 vertex labeling) in Foundations/BooleanAnalysis/HemiIcosahedron.lean: mod-3 \
    well-definedness, exact Fourier coefficients (-1/4 on the 6 singletons, +1/4 on the 10 \
    triangulation facets, 0 elsewhere), and nontrivial exact real Fourier degree 3 < 6; shared \
    with Computability/QueryComplexity/DegreeSeparation.lean via Equiv.swap 3 5."
