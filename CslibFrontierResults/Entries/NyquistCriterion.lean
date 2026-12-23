/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Fourier.NyquistCriterion

/-!
# Nyquist's criterion for zero intersymbol interference
-/

register_result "nyquist-zero-isi" where
  title := "Nyquist's criterion for zero intersymbol interference"
  topic := "information theory"
  sources := [
    { paper := ProakisSalehi2008,
      theorem := "Theorem (Nyquist), its consequences for a band-limited channel, and the raised \
        cosine spectrum",
      locator := "Ch. 9, §9.2-1, (9.2-11)-(9.2-13) and (9.2-26), pp. 604-607" }
  ]
  theorems := [
    Cslib.Nyquist.isNyquistPulse_iff_forall_sum,
    Cslib.Nyquist.isNyquistPulse_fourierInv_iff,
    Cslib.Nyquist.IsNyquistPulse.one_le_two_mul_mul,
    Cslib.Nyquist.IsNyquistPulse.ae_eq_of_bandLimited,
    Cslib.Nyquist.isNyquistPulse_raisedCosine
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-reviewer-54 (Claude Fable 5.2, authoring \
    fleet, not human review) checked all five statements at \
    15823fd50203db4b90c561c2304ff8ceda19b8fa on 2026-12-22 against Proakis and Salehi, Digital \
    Communications, 5th ed., McGraw-Hill 2008, pp. 603-609, read as extracted text. Accepted \
    deviations: the sum holds at almost every frequency, X is any integrable complex spectrum, \
    messages are finite and noiseless, and the spectrum at the Nyquist rate is determined almost \
    everywhere. See \
    https://github.com/cslib-community/cslib-frontier/pull/21226#issuecomment-7983916194"
  scope := "A pulse has zero interference when it is one at time zero and zero at every other \
    multiple of the symbol period, and this holds iff every finite message is read back exactly. \
    For an integrable spectrum X and a symbol period T > 0, the inverse Fourier transform \
    of X is one at time zero and zero at the other multiples of T iff the translates of X by the \
    multiples of 1/T sum to T at almost every frequency. The source states the sum for every \
    frequency and names no hypothesis on X; for a general integrable X only the almost-everywhere \
    form holds. If X vanishes outside [-W, W], zero interference forces 1 <= 2WT, and at \
    T = 1/(2W) it forces X = T at almost every frequency inside the band. The raised cosine \
    spectrum with roll-off factor in [0, 1] has zero interference. The source's closed form \
    (9.2-27) of the raised cosine pulse, its decay rate, and the noise and error-probability \
    results of the section are not included."
