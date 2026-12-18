/-
Copyright (c) 2026 The FLT Project, Imperial College London, Axiom Math, Abdulrahman Diaa.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FLT Project, Axiom Math, Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.NumberTheory.DedekindZeta.IdealNormSeries
import CslibFrontier.Foundations.NumberTheory.DedekindZeta.WeightedIdealEulerProducts

/-!
# Collected results: Dedekind zeta and weighted ideal Euler products
-/

register_result "dedekind-zeta-euler-product" where
  title := "Euler products for Dedekind zeta and bounded multiplicative ideal Dirichlet series"
  topic := "number theory"
  sources := [
    { paper := Landau1903,
      theorem := "Part II, Introduction, eqs. (46)–(48)",
      locator := "Math. Ann. 56 (1903), p. 665 (PDF p. 22)" },
    { paper := Hecke1917LFunctions,
      theorem := "Section 4, eqs. (12)–(13)",
      locator := "Nachr. Ges. Wiss. Göttingen (1917), p. 311 \
        (PDF p. 14; ideal characters on p. 303)" }
  ]
  theorems := [
    Cslib.ForMathlib.NumberTheory.DedekindZeta.dedekindZeta_idealEulerProduct_hasProd,
    Cslib.ForMathlib.NumberTheory.DedekindZeta.weightedIdealEulerProduct_hasProd
  ]
  corollaries := [
    Cslib.ForMathlib.NumberTheory.DedekindZeta.dedekindZeta_hasSum_nonzeroIdeals
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet source check by reviewer-codex-edemaine-18135 at commit \
    50625e57ef62e66e4ccb4ae6358c09eab3408e8c on 2026-12-18 \
    (https://github.com/cslib-community/cslib-frontier/pull/18135#pullrequestreview-6408885626); \
    not human review. Checked both GDZ scans at the recorded SHA-256 digests directly against \
    the Lean statements: Landau1903 (Math. Ann. 56, 1903, p. 665 / GDZ LOG_0045 PDF p. 22, \
    SHA-256 d893fa8837a60f9409293cc28372d6e255417ed82e23c5541fd736c2cd7b618d; Part II eqs. \
    (46)–(48)) and Hecke1917LFunctions (Nachr. Ges. Wiss. Göttingen, 1917, pp. 303 and 311 / \
    GDZ LOG_0035 PDF pp. 6 and 14, SHA-256 \
    a9053376317ece1b99a33f03c5746071c82ecfe8313bd9418181d25a95f2e028; §2 ideal characters and \
    §4 eqs. (12)–(13)). Confirmed Mathlib norm-count regrouping and height-one primes give \
    Landau's zeta sum and Euler factors, and bounded multiplicative weights generalize Hecke's \
    characters (Hecke's analyticity and functional equation lie beyond the registered statements)."
  scope := "For any number field K and complex s with 1 < s.re, \
    dedekindZeta_idealEulerProduct_hasProd establishes HasProd over HeightOneSpectrum (𝓞 K) \
    of (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))⁻¹ to NumberField.dedekindZeta K s \
    (Landau1903 eq. (48)), and dedekindZeta_hasSum_nonzeroIdeals establishes HasSum over \
    nonzero integral ideals {I : Ideal (𝓞 K) // I ≠ ⊥} (Landau1903 eq. (46)). \
    weightedIdealEulerProduct_hasProd generalizes Hecke1917LFunctions eqs. (12)–(13) from ray \
    class characters mod f to any ideal weight w : Ideal (𝓞 K) → ℂ satisfying w ⊤ = 1, \
    w (I * J) = w I * w J on nonzero ideals, and ‖w I‖ ≤ 1 on nonzero ideals, proving \
    HasProd over HeightOneSpectrum (𝓞 K) of \
    (1 - w P.asIdeal * (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))⁻¹ \
    to ∑' I : Ideal (𝓞 K), w I * (Ideal.absNorm I : ℂ) ^ (-s)."
