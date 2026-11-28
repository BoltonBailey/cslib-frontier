/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.StatisticalDifference.ArthurMerlin
import CslibFrontier.Computability.Complexity.Problems.StatisticalDifference.CoArthurMerlin

/-!
# Arthur–Merlin protocols for languages reducing to Statistical Difference

The source states its class containments for interactive statistical zero knowledge. These
entries cover the intermediate steps for total languages equipped with a polynomial-time
reduction to `StatisticalDifference (2 / 3) (1 / 3)` (`ReducibleToSD`). The interactive `SZK`
definition and the Sahai–Vadhan completeness equivalence remain open under
[#3205](https://github.com/cslib-community/cslib-frontier/issues/3205).
-/

register_result "statistical-difference-languages-subset-am" where
  title := "Languages reducing to Statistical Difference belong to AM"
  topic := "interactive proofs"
  sources := [
    { paper := SahaiVadhan2003,
      theorem := "Protocol for Statistical Difference (step toward SZK ⊆ AM)",
      locator := "JACM 2003, §3.3, pp. 212–213" }
  ]
  theorems := [Cslib.Complexity.reducibleToSD_subset_AM]
  scope := "For any encoding, a total language reducing to the Statistical Difference promise \
    with thresholds 2/3 and 1/3 has an AM protocol. The verifier uses the guessing game \
    followed by a private-coin to public-coin simulation. This is a step toward interactive \
    SZK ⊆ AM; the interactive SZK definition and completeness equivalence remain open under \
    #3205."

register_result "statistical-difference-languages-subset-coam" where
  title := "Languages reducing to Statistical Difference belong to coAM"
  topic := "interactive proofs"
  sources := [
    { paper := SahaiVadhan2003,
      theorem := "Statistical Difference complement AM protocol (step toward Corollary 4.5)",
      locator := "JACM 2003, §4.2, p. 220" }
  ]
  theorems := [Cslib.Complexity.reducibleToSD_subset_coAM]
  scope := "For any encoding, the complement of a total language reducing to the Statistical \
    Difference promise at thresholds 2/3 and 1/3 has an AM protocol. The formalization \
    uses polarization, weighted affine-hash overlap tests, and the Goldwasser–Sipser set lower \
    bound protocol. This is a step toward Corollary 4.5 for interactive SZK; the interactive SZK \
    definition and completeness equivalence remain open under #3205."
