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
# The square root raised cosine pulse
-/

register_result "sqrt-raised-cosine-pulse" where
  title := "The square root raised cosine pulse and its decay"
  topic := "information theory"
  sources := [
    { paper := ProakisSalehi2008,
      theorem := "The impulse response of a filter having a square-root raised cosine spectral \
        characteristic",
      locator := "Ch. 9, Problem 9.5, p. 675; §9.2-1, (9.2-26) and (9.2-29), pp. 607-608" }
  ]
  theorems := [
    Cslib.Nyquist.fourierInv_sqrt_raisedCosine,
    Cslib.Nyquist.fourierInv_sqrt_raisedCosine_of_ne_zero,
    Cslib.Nyquist.fourierInv_sqrt_raisedCosine_of_sq_eq,
    Cslib.Nyquist.norm_fourierInv_sqrt_raisedCosine_le,
    Cslib.Nyquist.coeFn_fourierInv_sqrt_raisedCosine
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-reviewer-67 (Claude Fable 5.2, authoring \
    fleet, not human review) checked all five statements at \
    a1e46be07dd1d0ba233f7015e7148b85002936d4 on 2026-12-23 against Proakis and Salehi, Digital \
    Communications, 5th ed., McGraw-Hill 2008, pp. 607-608 and 675, read as extracted text, and \
    by numerical integration. Accepted deviations: the factor 1/sqrt(T) that the printed formula \
    omits, the instants where it reads 0/0 stated separately, an original decay bound, and the \
    nominal delay t0 not included. See \
    https://github.com/cslib-community/cslib-frontier/pull/21609#issuecomment-8013712483"
  scope := "For a symbol period T > 0 and a roll-off factor beta in [0, 1], the inverse Fourier \
    transform of the square root of the raised cosine spectrum (9.2-26) is 1/sqrt(T) times the \
    formula of Problem 9.5, wherever its denominator is not zero. The source omits the factor \
    1/sqrt(T): its formula is the pulse with spectrum sqrt(T X_rc(f)), not sqrt(X_rc(f)) as in \
    (9.2-29). A second form of the formula, with sinc, also covers t = 0. The value at \
    t = +-T/(4 beta), where the formula reads 0/0, and the bound \
    T^2/(sqrt(T) pi |t| (4 beta |t| - T)) beyond those instants are not in the source and are \
    original to this library. The function agrees almost everywhere with the L2 inverse Fourier \
    transform for which the library proves that the delays by the multiples of T are orthonormal. \
    The nominal delay t0 of (9.2-29) is not included."
