/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Privacy.DifferentialPrivacy.InformationBounds

/-!
# Collected results: KL divergence and mutual-information bounds for pure differential privacy
-/

register_result "vadhan2016-kl-and-mutual-info" where
  title := "Pure differential privacy implies quadratic KL divergence and linear mutual information"
  topic := "differential privacy"
  sources := [
    { paper := Vadhan2016,
      theorem := "Section 2.2 Claim 2.5 and Section 9.2 Theorem 9.5",
      locator := "August 9, 2016 tutorial manuscript, §§2.2, 9.2, printed pp. 16–17 and 76–77 \
        (PDF pp. 17–18 and 77–78)" }
  ]
  theorems := [
    Cslib.Privacy.DifferentiallyPrivate.klDiv_le_of_pure,
    Cslib.Privacy.DifferentiallyPrivate.mutualInfo_le_of_pure
  ]
  corollaries := [
    Cslib.Privacy.klDiv_le_of_apply_le,
    Cslib.Privacy.klDiv_add_klDiv_le_of_le_mul,
    Cslib.Privacy.DifferentiallyPrivate.klDiv_add_klDiv_le_of_pure,
    Cslib.Privacy.DifferentiallyPrivate.mutualInfo_le_div_log_two_of_pure
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet primary-source audit (0 human reviews) posted under @edemaine at \
    commit 89301c2dfe4a against Vadhan2016 §2.2 Claim 2.5 (pp. 16–17) and §9.2 Theorem 9.5 \
    (pp. 76–77); https://github.com/cslib-community/cslib-frontier/pull/18190#pullrequestreview-6446110101. \
    Follow-up revision replaced global symmetry with local mutual adjacency witnesses (Adj x y, \
    Adj y x) on the KL statements and qualified the 1 / log 2 bound as unrounded."
  scope := "Discrete mechanisms M : D → PMF R (for Claim 2.5) and M : (ι → X) → PMF Y (for \
    Theorem 9.5) on finite output/input types. Claim 2.5 (klDiv_le_of_pure) generalizes \
    Vadhan2016's ε ≤ 1 restriction to all ε ≥ 0 (taking local mutual adjacency witnesses \
    Adj x y and Adj y x and deriving 0 ≤ ε) via the symmetrized bound \
    D(M x ‖ M y) + D(M y ‖ M x) ≤ 2 ε (1 - exp (-ε)) (klDiv_add_klDiv_le_of_pure). \
    Theorem 9.5 (mutualInfo_le_of_pure) uses bits-valued Cslib.Probability.PMF.mutualInfo \
    and proves both the tighter bound with the unrounded constant 1 / log 2 from the \
    manuscript's proof (mutualInfo_le_div_log_two_of_pure) and the manuscript's rounded \
    1.5 ε n = (3 / 2) * ε * |ι| bound without extra nonnegativity or measurability \
    hypotheses on the public statement."
