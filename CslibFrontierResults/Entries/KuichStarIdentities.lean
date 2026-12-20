/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Automata.Weighted.StarIdentities

/-!
# Collected results: star identities in ω-continuous semirings (Kuich)
-/

register_result "omega-continuous-semiring-quasi-inverse-expansions" where
  title := "Quasi-inverse expansions, ω-continuous case: in ω-continuous semirings, \
    a⁺ = aa* = a*a, a* = 1 + a⁺, and a* = ∑_{j ≤ n} aʲ + aⁿ⁺¹a*"
  topic := "automata theory"
  sources := [
    { paper := Kuich1997,
      theorem := "Theorem 2.2, ω-continuous case (the theorem is stated for complete semirings)",
      locator := "Section 2, p. 612" }
  ]
  theorems := [
    Cslib.Automata.Weighted.scalarPlus_eq_mul_scalarStar,
    Cslib.Automata.Weighted.scalarPlus_eq_scalarStar_mul,
    Cslib.Automata.Weighted.scalarStar_eq_one_add_scalarPlus,
    Cslib.Automata.Weighted.scalarStar_eq_sum_add_pow_mul,
    Cslib.Automata.Weighted.scalarStar_eq_sum_add_mul_pow
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent agent primary-source check by codex-edemaine at commit \
    eeda74e609 against Kuich1997 (first edition, softcover reprint, Vol. 1, Ch. 9, printed \
    pp. 612–613; scan SHA-256 10c9ada5…a83bab); \
    https://github.com/cslib-community/cslib-frontier/pull/18920#issuecomment-7877977656. The \
    check verified the locator and formulas and found that the declarations reach the \
    ω-continuous specialization of Theorem 2.2, not the complete-semiring theorem; the entry was \
    rescoped to that case, and the checker accepted the rescoping and carried the check forward \
    to 07c96ca066 in \
    https://github.com/cslib-community/cslib-frontier/pull/18920#issuecomment-7878698881; agent \
    review, not human review."
  scope := "Only the ω-continuous specialization of Theorem 2.2. Stated for the repository's \
    OmegaContinuousSemiring, with a* = ∑ aʲ (scalarStar) and a⁺ = ∑_{j ≥ 1} aʲ (scalarPlus) as \
    countable sums ωSum, i.e. suprema of finite partial sums. Kuich states Theorem 2.2 for every \
    complete semiring with its given infinite sums, which need not be such suprema: in his \
    Example 2.2(ii) (p. 613) the star of 1/2 is ∞, while the supremum of its partial sums is 2. \
    The complete-semiring statement is not formalized and remains open under #9974."

register_result "omega-continuous-semiring-star-identities" where
  title := "Star identities in ω-continuous semirings: (ab)*a = a(ba)*, (a + b)* = a*(ba*)* = \
    (a*b)*a* and (a + b)* = (a + ba*b)*(1 + ba*)"
  topic := "automata theory"
  sources := [
    { paper := Kuich1997,
      theorem := "Theorem 2.4 (ii)–(iv)",
      locator := "Section 2, pp. 613–614" }
  ]
  theorems := [
    Cslib.Automata.Weighted.scalarStar_mul_mul,
    Cslib.Automata.Weighted.scalarStar_add,
    Cslib.Automata.Weighted.scalarStar_add',
    Cslib.Automata.Weighted.scalarStar_add_eq_mul
  ]
  corollaries := [
    Cslib.Automata.Weighted.scalarStar_eq_scalarStar_mul_self_mul
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent agent primary-source check by codex-edemaine at commit \
    eeda74e609 (carried forward to 07c96ca066 in \
    https://github.com/cslib-community/cslib-frontier/pull/18920#issuecomment-7878698881) \
    against Kuich1997 (first edition, softcover reprint, Vol. 1, Ch. 9, printed pp. 613–614, \
    with pp. 621–622; scan SHA-256 10c9ada5…a83bab); \
    https://github.com/cslib-community/cslib-frontier/pull/18920#issuecomment-7877977656; agent \
    review, not human review."
  scope := "For the full star a* = ∑ aʲ (scalarStar) of the repository's \
    OmegaContinuousSemiring. Item (i) of Theorem 2.4 is the existing \
    scalarStar_mul_le_of_mul_add_le and mul_scalarStar_le_of_add_mul_le of the OmegaContinuous \
    module. The first equality of (iii) is the empty-word coefficient of the series identity \
    Series.fullStar_add, and (ii) gives the other factor order (a*b)*a*. For (iv) the Handbook \
    splits the sum into even and odd powers; we derive c* = (cc)*(1 + c) from (i) and (ii) \
    instead."
