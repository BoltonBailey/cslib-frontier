/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Arithmetic.KalorkotiFormulaLowerBound
import CslibFrontier.Computability.Circuit.Arithmetic.DepthThreeSymmetric

/-!
# Kalorkoti cubic formula lower bound and depth-three symmetric polynomial separation
-/

register_result "kalorkoti-formula-lower-bound" where
  title := "Kalorkoti's cubic arithmetic formula lower bound for determinant and permanent"
  topic := "circuit complexity"
  sources := [
    { paper := Saptharishi2026Survey,
      theorem := "Theorem 6.4",
      locator := "Chapter 6, Section 6.2, pp. 64–68 (v9.0.3 / af95c539)" }
  ]
  theorems := [
    Cslib.Circuits.Arithmetic.kalorkoti_det_leafSize_ge,
    Cslib.Circuits.Arithmetic.kalorkoti_perm_leafSize_ge
  ]
  corollaries := [
    Cslib.Circuits.Arithmetic.kalorkoti_weightedMatrixPoly_leafSize_ge,
    Cslib.Circuits.Arithmetic.kalorkoti_exists_generators
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by up-srccheck-batch-c against \
    Saptharishi2026Survey (SHA-256 fe610965, Sec. 6.2 Thm 6.4); Kalorkoti1985 \
    paywalled/unverified; not human review."
  scope := "Division-free arithmetic formulas over Cslib.Circuits.arithSignature K (binary +, *, \
    and field constants in K), measured by variable-leaf count Cslib.Circuits.Formula.leafSize, \
    over every field K (arbitrary characteristic, including characteristic 2). Formalizes \
    Kalorkoti's (1985) method (as presented in Saptharishi's survey, Theorem 6.4) to prove \
    n * (n - 1) ^ 2 ≤ 2 * F.leafSize for (genericMatrix K n).det, (genericMatrix K n).permanent, \
    and any multiplicative-character-weighted matrix polynomial ∑ σ, χ(σ) ∏ r, X_{r, σ r}. \
    Rational formulas with division gates (the full rational-function model of Kalorkoti 1985) \
    are outside arithSignature K and are not formalized here."

register_result "depth-three-symmetric-separation" where
  title := "All-characteristic homogeneous depth-three lower bound and Ben-Or separation for \
    elementary symmetric polynomials"
  topic := "circuit complexity"
  sources := [
    { paper := NisanWigderson1996,
      theorem := "Theorem 0, Lemma 3, and Lemma 4",
      locator := "Section 2.2 and Section 3 (IAS manuscript pp. 3, 5–6; BRICS RS-95-43 \
        pp. 4, 7–8; CC 6(3) pagination unverified)" },
    { paper := Saptharishi2026Survey,
      theorem := "Theorem 9.2, Claim 9.3, Exercise 5.3, and Exercise 10.1",
      locator := "Chapter 5, p. 46; Chapter 9, Section 9.1, pp. 83–84; Chapter 10, \
        pp. 89–90 (v9.0.3 / af95c539)" }
  ]
  theorems := [
    Cslib.Circuits.DepthThree.choose_sub_le_mul_cost_esymm,
    Cslib.Circuits.DepthThree.two_pow_pred_le_cost_esymm,
    Cslib.Circuits.DepthThree.exists_cost_le_succ_esymm_benOr,
    Cslib.Circuits.DepthThree.esymm_depthThree_separation
  ]
  corollaries := [
    Cslib.ForMathlib.MvPolynomial.esymm_polytabloid_mem_partialDerivatives,
    Cslib.ForMathlib.MvPolynomial.choose_sub_le_rank_partialDerivatives_esymm
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by up-srccheck-batch-c against \
    Saptharishi2026Survey (SHA-256 fe610965) and NW96 IAS/BRICS PDFs (SHA-256 146287d8, \
    ee9ffb9b); ShpilkaWigderson2001 unverified; not human review."
  scope := "Formal-polynomial depth-three (ΣΠΣ) circuits represented as SumOfTerms over \
    Cslib.Circuits.DepthThree.Term K (Fin n) d, with cost counting product gates \
    (SumOfTerms.termCost; additions and wiring free). Over every field K (arbitrary \
    characteristic, including characteristic 2) and 1 ≤ k, 2 * k ≤ n, polytabloids witness \
    n.choose k - n.choose (k - 1) ≤ (partialDerivatives k (esymm (Fin n) K (2 * k))).rank, \
    yielding n.choose k - n.choose (k - 1) ≤ d.choose k * cost and 2 ^ (k - 1) ≤ cost for \
    product fan-in at most 2 * k (covering homogeneous depth-three circuits) on \
    esymm (Fin (4 * k)) K (2 * k). Over any field K with n + 1 distinct elements \
    α : Fin (n + 1) ↪ K, Ben-Or's Lagrange interpolation construction (recorded in \
    Shpilka–Wigderson 2001 and Saptharishi's survey) yields a non-homogeneous depth-three \
    circuit of product fan-in n computing esymm (Fin n) K d (d ≤ n) with at most n + 1 product \
    gates, establishing the 2 ^ (k - 1) vs. 4 * k + 1 separation on \
    esymm (Fin (4 * k)) K (2 * k). General non-homogeneous depth-three lower bounds and fields \
    with |K| ≤ n are not part of this entry."
