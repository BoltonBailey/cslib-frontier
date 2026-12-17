/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.AltFormula.SigmaThree
import CslibFrontier.Logics.Propositional.DepthThree.SatisfiabilityCoding

/-! # Quantitative PPSZ forcing-rate bound and `Σ₃^k` lower bounds for error-correcting codes -/

register_result "ppsz-forcing-rate-bound" where
  title := "Quantitative convergence rate of the PPSZ forcing probability"
  topic := "satisfiability"
  sources := [
    { paper := PaturiPudlakSaksZane2005, theorem := "Lemma 8",
      locator := "Section 3, p. 351, with ε_k^(d) defined in Section 1, p. 343" }
  ]
  theorems := [Cslib.Complexity.PPSZ.mu_div_sub_qbar_le_eps]
  scope := "Proves qbar k d ≥ mu k / (k - 1) - 3 / ((d - 1) (k - 2) + 2) for all k ≥ 3 and d ≥ 1, \
    matching the exact error term ε_k^(d) of the paper, via the sharper intermediate bound \
    3 / (d (k - 1))."

register_result "ppsz-sigma-three-code-lower-bound" where
  title := "PPSZ Σ₃^k lower bound for error-correcting codes and d-isolated inputs"
  topic := "circuit complexity"
  sources := [
    { paper := PaturiPudlakSaksZane2005, theorem := "Theorem 5 and Corollary 16",
      locator := "Section 1, p. 344 and Section 5, pp. 362–363" }
  ]
  theorems := [
    Cslib.Logic.PL.IsSigmaThree.two_rpow_le_length_of_code,
    Cslib.Logic.PL.two_rpow_le_sigmaThreeSize_of_code,
    Cslib.Logic.PL.two_rpow_le_altFormula_size_of_code,
    Cslib.Logic.PL.IsSigmaThree.card_isIsolated_mul_two_rpow_neg_le
  ]
  corollaries := [
    Cslib.Circuits.Boolean.AltFormula.isSigmaThree_iff,
    Cslib.Circuits.Boolean.AltFormula.sigmaThreeSize_le_size
  ]
  scope := "For k ≥ 3, proves Corollary 16 for all n and d ≥ 1, and Theorem 5 for all n ≥ 2 \
    (so log₂ n ≥ 1 > 0) for any code E ⊆ {0, 1}^n of minimum Hamming distance strictly greater \
    than log₂ n with at least 2 ^ (n - n / log₂ n) codewords, giving at least \
    2 ^ ((μ_k / (k - 1)) n - 4 n / log₂ n) CNF formulas in any Σ₃^k formula computing E (exposed \
    directly in ℝ via IsSigmaThree.two_rpow_le_length_of_code as well as on sigmaThreeSize in \
    ℕ∞/ℝ≥0∞) and at least that many AND/OR gates in any depth-3 alternating formula \
    Fs : AltFormula n 3 with disjunction at the root and bottom fan-in ≤ k \
    (two_rpow_le_altFormula_size_of_code, via AltFormula.isSigmaThree_iff and \
    AltFormula.sigmaThreeSize_le_size)."
