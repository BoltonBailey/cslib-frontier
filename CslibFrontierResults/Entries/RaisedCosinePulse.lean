/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Fourier.RaisedCosinePulse

/-!
# The raised cosine pulse and its timing errors
-/

register_result "raised-cosine-pulse" where
  title := "The raised cosine pulse, its decay and its sensitivity to timing errors"
  topic := "information theory"
  sources := [
    { paper := ProakisSalehi2008,
      theorem := "The pulse having the raised cosine spectrum, the decay of its tails, and the \
        convergence of the intersymbol interference caused by a timing error",
      locator := "Ch. 9, §9.2-1, (9.2-25)-(9.2-27), pp. 607-608" }
  ]
  theorems := [
    Cslib.Nyquist.fourierInv_raisedCosine,
    Cslib.Nyquist.fourierInv_raisedCosine_of_sq_eq,
    Cslib.Nyquist.norm_fourierInv_raisedCosine_le,
    Cslib.Nyquist.summable_norm_fourierInv_raisedCosine_iff
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-reviewer-60 (Claude Fable 5.2, authoring \
    fleet, not human review) checked all four statements at \
    43274a16e9351cc61d6b04fd3c34b62904cb460a on 2026-12-23, and that they are unchanged at \
    b2d66133279ab9fcec1967fc91d0e72dd2b36726, against Proakis and Salehi, Digital Communications, \
    5th ed., McGraw-Hill 2008, pp. 607-608, read as extracted text. Accepted deviations: the \
    instants where (9.2-27) reads 0/0 are stated separately, the decay bound is explicit, and the \
    timing-error claim is an equivalence about the absolute summability of the pulse samples. See \
    https://github.com/cslib-community/cslib-frontier/pull/21524#issuecomment-8008984707"
  scope := "For a symbol period T > 0 and a roll-off factor beta in [0, 1], the inverse Fourier \
    transform of the raised cosine spectrum (9.2-26) is the pulse (9.2-27) wherever its \
    denominator is not zero; beta = 0 is the sinc pulse (9.2-25). At t = +-T/(2 beta), where \
    (9.2-27) reads 0/0, the pulse is (beta/2) sin(pi/(2 beta)). The source says that the tails \
    decay as 1/t^3 for beta > 0; the explicit bound T^3/(pi |t| (4 beta^2 t^2 - T^2)) beyond \
    |t| = T/(2 beta) is original to this library. The source says that a timing error leads to \
    interference that is not absolutely summable for beta = 0 and that converges for beta > 0. \
    Here the samples of the pulse at spacing T with offset t are absolutely summable iff \
    beta > 0 or t is a multiple of T. The square root raised cosine filters (9.2-28)-(9.2-29) \
    are not included."
