/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.InnerProductSpace.ToeplitzHausdorff

/-!
# Collected results: convexity of the numerical range (Toeplitz–Hausdorff theorem)
-/

register_result "toeplitz-hausdorff-convexity" where
  title := "Convexity of the numerical range (Toeplitz-Hausdorff theorem)"
  topic := "matrix analysis"
  sources := [
    { paper := Hausdorff1919,
      theorem := "Main theorem (Wertvorrat convexity)",
      locator := "Math. Z. 3 (1919), pp. 314–316 (GDZ LOG_0030 PDF pp. 2–4)" }
  ]
  theorems := [
    Cslib.ForMathlib.Matrix.convex_numericalRange,
    Cslib.ForMathlib.InnerProductSpace.convex_numericalRange
  ]
  corollaries := [
    Cslib.ForMathlib.InnerProductSpace.convex_numericalRange_left
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet source check by reviewer-codex-edemaine-18128 at commit \
    aa051e23684a3a8665c3f08badcf32f4573e13a1 on 2026-12-18 \
    (https://github.com/cslib-community/cslib-frontier/pull/18128#pullrequestreview-6406704226); \
    not human review. Checked both GDZ scans directly against the Lean definitions and \
    statements: Hausdorff1919 (Math. Z. 3, 1919, pp. 314–316 / GDZ LOG_0030 PDF pp. 2–4, \
    SHA-256 471b646aac1071e40ecebdb037f42e7736dbe826a0ddb331bf44cf3827e9d960; eq. (1) on \
    p. 315 and full convexity conclusion on p. 316) and Toeplitz1918 (Math. Z. 2, 1918, \
    pp. 190 and 193–196 / GDZ LOG_0016 PDF pp. 5 and 8–11, SHA-256 \
    c8c975f664d76ba025df6f1c1135877cef699f292abbc02c0931670c96d07fd8). Verified coordinatewise \
    conjugation bijection from Hausdorff's Σ cᵢⱼ xᵢ conj(xⱼ) to star y ⬝ᵥ (C *ᵥ y) and \
    accepted the arbitrary seminormed RCLike operator generalization."
  scope := "Real-convexity of the numerical range (field of values, Wertvorrat) for square \
    matrices and linear endomorphisms. Cslib.ForMathlib.Matrix.numericalRange A collects \
    star x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) over unit vectors x : EuclideanSpace 𝕜 n for A : Matrix n n 𝕜 \
    ([RCLike 𝕜], [Fintype n], no [DecidableEq n] needed), and Matrix.convex_numericalRange \
    proves Convex ℝ (Matrix.numericalRange A) without normality. In Hausdorff1919 (pp. 314–315, \
    eq. (1)), the Wertvorrat of C = (cᵢⱼ) is {Σ cᵢⱼ xᵢ conj(xⱼ) | Σ |xᵢ|² = 1}; \
    coordinatewise conjugation yᵢ = conj(xᵢ) preserves the unit sphere and yields \
    star y ⬝ᵥ (C *ᵥ y), matching Matrix.numericalRange verbatim. \
    Cslib.ForMathlib.InnerProductSpace.numericalRange T generalizes to {⟪x, T x⟫_𝕜 | ‖x‖ = 1} \
    for any T : E →ₗ[𝕜] E on an arbitrary seminormed [RCLike 𝕜] inner-product space (no \
    finite dimensionality, completeness, continuity of T, or definite norm), bridged via \
    Matrix.numericalRange_eq_toEuclideanLin and proved real-convex by \
    InnerProductSpace.convex_numericalRange; convex_numericalRange_left deduces convexity of the \
    reversed-slot range {⟪T x, x⟫_𝕜 | ‖x‖ = 1} via RCLike.conjCLE. Background credit: \
    Toeplitz1918 defines the Wertvorrat (§1, p. 190, PDF p. 5), gives the non-normal 2 × 2 \
    nilpotent Jordan-block witness !![0, 1; 0, 0] (§3 Satz 7, p. 193, PDF p. 8, checked \
    inline alongside !![Complex.I] and Fin 0 witnesses), proves exterior-boundary convexity \
    (§4 Satz 8, pp. 194–195, PDF pp. 9–10), and settles the n = 2 case (§5 Satz 10, p. 196, \
    PDF p. 11)."
