/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.NumberTheory.JacobiTripleProduct

/-!
# Collected results: Jacobi triple product identity and theta product factorizations
-/

register_result "jacobi-triple-product" where
  title := "Jacobi's triple product identity"
  topic := "number theory"
  sources := [
    { paper := Jacobi1829,
      theorem := "Triple product identity (§64; background Θ series §63, eq. (1.))",
      locator := "Aycock 2018 English trans. (SHA-256 58f3a203), §63, pp. 203–204; \
        §64, pp. 204–208" }
  ]
  theorems := [
    Cslib.ForMathlib.NumberTheory.jacobiTripleProduct_hasProd,
    Cslib.ForMathlib.NumberTheory.jacobiTripleProduct_tsum
  ]
  corollaries := [
    Cslib.ForMathlib.NumberTheory.summable_pow_sq_mul_zpow,
    Cslib.ForMathlib.NumberTheory.theta3_hasProd,
    Cslib.ForMathlib.NumberTheory.theta4_hasProd,
    Cslib.ForMathlib.NumberTheory.theta3_ne_zero,
    Cslib.ForMathlib.NumberTheory.theta4_ne_zero,
    Cslib.ForMathlib.NumberTheory.jacobiTheta_eq_theta3,
    Cslib.ForMathlib.NumberTheory.jacobiTheta_hasProd,
    Cslib.ForMathlib.NumberTheory.jacobiTheta₂_eq_tsum,
    Cslib.ForMathlib.NumberTheory.jacobiTheta₂_half_eq_theta4,
    Cslib.ForMathlib.NumberTheory.jacobiTheta₂_hasProd
  ]
  review := .agentReviewed
  reviewNote := "Primary source Jacobi1829 (Aycock 2018 English trans., 214 pp., \
    SHA-256 58f3a203d067c02740ad755878230ff3145fde218e73863c3e69ddb9808d187a) inspected directly \
    across pp. 202–208 (§63, pp. 203–204; §64, pp. 204–208; 1829 Latin print bsb10053556 not \
    inspected directly). \
    Independent non-author agent source check (not human review) passed at commit \
    0cfcf2b6b8e8430b11441c588afed562b8b3805d by frontier-source-18144 (@SamuelSchlesinger) on \
    2026-12-19 \
    (https://github.com/cslib-community/cslib-frontier/pull/18144#issuecomment-7862203578): \
    verified the Mainz 214-page Aycock translation PDF (SHA-256 58f3a203..., distinguishing the \
    revised 215-page file SHA-256 1fa412e2...; 1829 print not verified) across §§63–64 against \
    the Lean statements and entry: §63 (p. 203) gives p. 204 Eq. (1.) as the Θ series \
    (Θ(0) = θ₄ at x = 0, Θ(K) = θ₃ at x = π/2); §64 p. 207 first product and coefficient B^(n) \
    determine equal coefficients for z^n and z^(-n), resolving display slips and matching the \
    three factors at 2(n+1), 2n+1, 2n+1 in jacobiTripleProduct_hasProd with k = 0 contributing 1 \
    and ±k pairing to the folded series; p. 208 confirms the cosine specialization; Lean \
    establishes convergence for complex ‖q‖ < 1 and z ≠ 0 (q = 0 gives 1 = 1), \
    summable_pow_sq_mul_zpow allows z = 0 under 0^k = 0, and Mathlib jacobiTheta / jacobiTheta₂ \
    bridges match q = exp(πiτ) and z = exp(2πiw) with 0 < τ.im (no machine/sampling/security \
    assumptions). \
    Separate independent whole-PR review (APPROVED, not human review) at commit \
    0cfcf2b6b8e8430b11441c588afed562b8b3805d by schoppmp-rev-18144-r3 (@schoppmp) on \
    2026-12-19 \
    (https://github.com/cslib-community/cslib-frontier/pull/18144#pullrequestreview-6420921704). \
    Existing hold HOLD owner=schoppmp-rev-18144-r3 \
    (https://github.com/cslib-community/cslib-frontier/pull/18144#issuecomment-7861241913) \
    remains with its owner; CslibFrontier/Foundations/NumberTheory/JacobiTripleProduct.lean \
    remains byte-identical to commit 0cfcf2b6b8e8430b11441c588afed562b8b3805d."
  scope := "Holds for all complex nomes q with ‖q‖ < 1 and nonzero complex parameters z ≠ 0 \
    (and for Mathlib's jacobiTheta / jacobiTheta₂ with 0 < τ.im via q = exp (π * I * τ)); \
    summable_pow_sq_mul_zpow holds for all z : ℂ (at z = 0 via Lean's 0 ^ k = 0 for k < 0). \
    In §64, Jacobi writes the folded Laurent series 1 + ∑_{k ≥ 1} q ^ (k ^ 2) * (z ^ k + z⁻¹ ^ k), \
    which agrees with the bilateral ℤ tsum ∑' k : ℤ, q ^ (k ^ 2) * z ^ k proved here. \
    As corollaries, theta3_hasProd and theta4_hasProd specialize z = 1 and z = -1 \
    (matching Θ(K) and Θ(0) from §63 eq. (1.) once §64 determines the denominator \
    ∏ (1 - q ^ (2n))), and jacobiTheta_hasProd / jacobiTheta₂_hasProd translate the product \
    factorizations to Mathlib's τ-parameterized jacobiTheta and jacobiTheta₂."
