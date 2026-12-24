/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Analysis.Fourier.MinimaxFilter

/-!
# The best filter at its worst frequency
-/

register_result "minimax-filter" where
  title := "The alternation theorem for filters with finitely many coefficients"
  topic := "signal processing"
  sources := [
    { paper := OppenheimSchafer2026,
      theorem := "Alternation Theorem for type I filters",
      locator := "Ch. 7, §7.7, pp. 557-558, and §7.7.1, pp. 559-560, with (7.87)-(7.96), \
        pp. 554-556" }
  ]
  theorems := [
    Cslib.DiscreteTime.errorAlternates_iff_forall_maxFilterError_lt,
    Cslib.DiscreteTime.exists_errorAlternates
  ]
  corollaries := [
    Cslib.DiscreteTime.ErrorAlternates.apply_neg,
    Cslib.DiscreteTime.ErrorAlternates.eq_of_maxFilterError_le
  ]
  review := .externalAgentReviewed
  reviewNote := "Independent non-author agent fable-source-checker-91 (Claude Fable 5.2, \
    authoring fleet, not human review), in a context separate from the code review, checked the \
    statements at 0e98fe3beff23c6a90737457733f42efd5e8a27d on 2026-12-24 against Oppenheim and \
    Schafer, Discrete-Time Signal Processing, 3rd ed., printed pp. 554-560. Accepted deviations: \
    all real filters are compared, general continuous D and W, at least L + 2 points in F, the \
    added existence, and frequency in cycles per sample. Evidence: \
    https://github.com/cslib-community/cslib-frontier/pull/21855#issuecomment-8028585303. \
    Outside the authoring fleet, reviewer-codex-edemaine (not human review) checked the \
    statements at 2c87e97fb5072d8193e4cc6f564272e4b6377937 on 2026-12-24 against printed pp. \
    554-560 of the MIT OpenCourseWare copy (PDF pp. 577-583), and found that they match, with \
    the extensions stated in the scope. Evidence: \
    https://github.com/cslib-community/cslib-frontier/pull/21855#issuecomment-8028698223"
  scope := "F is a compact set of frequencies between 0 and 1/2, in cycles per sample, with at \
    least L + 2 points. The desired real response D and the positive weight W are continuous on \
    F. A filter is a real sequence h that is 0 outside the times from -L to L. The two theorems \
    together contain the application of the Alternation Theorem to type I filters in the source. \
    The first says that a filter is the unique best one, for the maximum of W |D - H| on F, if \
    and only if the weighted error takes its greatest absolute value at L + 2 increasing \
    frequencies, with opposite values at neighbouring ones. The response H of a filter that is \
    not symmetric can be complex. The greatest error is that of the complex H, while the values \
    that alternate are W (D - Re H). They must reach the greatest error, so H is real at these \
    frequencies. For an exact fit the values are all 0. The source asks for at least L + 2, \
    which is the same. It states this for a lowpass filter and compares symmetric filters only. \
    Here the desired response is general, and all real filters with coefficients at the same \
    times are compared, symmetric or not. That part is not in the source, nor is the first \
    corollary, that a filter with an alternating error is symmetric. The second corollary is the \
    uniqueness, which does not need L + 2 points as a hypothesis. The source does not say that F \
    must have L + 2 points. The second theorem is that a symmetric filter with this property \
    exists, which the source takes for granted. The filter is centred at time 0, as in (7.87); \
    the delay that makes it causal is not included. The maximum number of alternations of a \
    lowpass filter, filters of types II to IV, and the Parks-McClellan algorithm are not \
    included."
