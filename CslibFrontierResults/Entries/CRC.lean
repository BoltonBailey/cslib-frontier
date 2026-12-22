/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.CRC

/-!
# Cyclic redundancy checks
-/

register_result "crc-burst-detection" where
  title := "Correctness and burst detection of cyclic redundancy checks"
  topic := "coding theory"
  sources := [
    { paper := Blahut2003,
      theorem := "Zero-remainder test and burst detection (unnumbered)",
      locator := "Ch. 5, §5.11, p. 128" }
  ]
  theorems := [
    Cslib.Code.CRC.checksum_eq_iff_dvd,
    Cslib.Code.CRC.eq_of_burst
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author agent fable-reviewer-52 (Claude Fable 5.2, authoring \
    fleet, not human review) checked both statements at b187c70908f6473a567f22633e490e71aa19c983 \
    on 2026-12-22 against Blahut, Algebraic Codes for Data Transmission, Cambridge 2003, §5.11, \
    pp. 127-128, read in full with p. 128 rendered. Accepted deviations are listed in the scope. \
    See https://github.com/cslib-community/cslib-frontier/pull/21000#issuecomment-7970813176"
  scope := "For a binary generator of any degree w, any starting state and any final mask, the \
    shift-and-XOR register accepts a frame iff the generator divides the frame polynomial plus \
    an offset depending only on the length. If the generator has a nonzero constant term, every \
    nonwrapping burst of length at most w between frames of equal length is detected, including \
    bursts that reach the check field. The starting state and mask generalize the source, which \
    treats possibly shortened cyclic codes checked by polynomial division, not by a \
    register. Its general sentence covers length less than n - k, \
    including wrapping bursts, and its example with n - k = 32 covers length at most 32. The \
    code need not be cyclic here, and wrapping bursts are not covered. The minimum distance and \
    random-error claims of the section are not included."
