/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.AlmanWilliams

/-! # Asymptotic non-rigidity of Sylvester–Hadamard matrices (Alman–Williams) -/

register_result "sylvester-hadamard-alman-williams-non-rigidity" where
  title := "Asymptotic non-rigidity of Sylvester–Hadamard matrices over every field \
    (Alman–Williams)"
  topic := "algebraic complexity"
  sources := [
    { paper := AlmanWilliams2017,
      theorem := "Theorem 1.1 (qualitative non-rigidity of Walsh–Hadamard matrices)",
      locator := "arXiv:1611.05558v2 (2017-01-07), §1 Def. 1.1 & Thm. 1.1 (p. 2) and §3 \
        (pp. 6–9)" }
  ]
  theorems := [
    Cslib.ForMathlib.Matrix.eventually_exists_rank_le_sylvesterHadamard_row_edits_rpow,
    Cslib.ForMathlib.Matrix.eventually_rigidity_sylvesterHadamard_le_rpow,
    Cslib.ForMathlib.Matrix.eventually_rigidity_sylvesterHadamard_linear_rank_lt_rpow,
    Cslib.ForMathlib.Matrix.eventually_rigidity_sylvesterHadamard_div_lt
  ]
  corollaries := [
    Cslib.ForMathlib.Matrix.exists_rank_le_sylvesterHadamard_row_edits_of_binEntropy_le
  ]
  review := .agentReviewed
  reviewNote := "Independent agent primary-source check by up-srccheck-batch-a against \
    AlmanWilliams2017 arXiv:1611.05558v2 (2017-01-07, SHA-256 8ca83b72, §1 Def. 1.1 & \
    Thm. 1.1 p. 2, §3 pp. 6–9); paywalled STOC 2017 version not cited/unverified; not human \
    review."
  scope := "Over every field K (arbitrary characteristic, including ZMod 2, ZMod p, ℚ, ℝ, and \
    ℂ) and every ε > 0, proves eventually for all n that Matrix.sylvesterHadamard K n admits \
    a matrix B of rank ≤ 2 ^ ((1 - almanWilliamsRankDrop ε) * n) differing in ≤ 2 ^ (ε * n) \
    entries per row (and hence total rigidity ≤ 2 ^ ((1 + ε) * n)). In characteristic 2, \
    Matrix.sylvesterHadamard K n collapses to the rank-1 all-ones matrix (rigidity r = 0 for \
    all r ≥ 1), so non-rigidity is mathematically nontrivial in characteristic ≠ 2 (where \
    Matrix.sylvesterHadamard K n has full rank 2 ^ n) and for 0 < ε < 1; a concrete nontrivial \
    finite-threshold witness for \
    Cslib.ForMathlib.Matrix.exists_rank_le_sylvesterHadamard_row_edits_of_binEntropy_le over ℚ at \
    ε = 1 / 2, \
    η = 1 / 128, n = 524288 is checked in CslibFrontierTests/MatrixRigidityHadamard.lean. The \
    proved rank-drop exponent almanWilliamsRankDrop ε ∈ (0, 1) scales as Θ(ε⁴) as ε → 0⁺ \
    rather than the sharper Θ(ε² / log (1 / ε)) rate in AlmanWilliams2017, while remaining \
    strictly positive and sufficient to refute Valiant's (δ N, N ^ (1 + ε))-rigidity criterion \
    and the rigidity premise of Cslib.Circuits.Circuit.Computes.mul_log_log_lt_size for all \
    k, e > 0."
