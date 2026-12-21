/-
Copyright (c) 2026 Sam McGuire, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire, Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.GilbertVarshamov

/-!
# Linear Gilbert–Varshamov bounds
-/

register_result "linear-gilbert-varshamov" where
  title := "Finite linear Gilbert–Varshamov bound and inverse entropy form"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Theorems 4.10 and 12.4",
      locator := "Ch. 4, §4.5, p. 107 and Ch. 12, §12.3, p. 372" }
  ]
  theorems := [
    Cslib.Code.exists_linearCode_of_le_entropyRate,
    Cslib.Code.exists_linearCode_invQaryEntropy
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet Codex agent codex-source-20111 checked Roth 4.10 and 12.4 \
    on 2026-12-21 UTC (0 human reviews). \
    https://github.com/cslib-community/cslib-frontier/pull/20111#pullrequestreview-6434549675 \
    Independent source check by gv_primary_recheck on 2026-12-20, following \
    gv_source and gvsrc (0 human reviews). \
    https://github.com/cslib-community/cslib-frontier/pull/20111#issuecomment-7900236270"
  scope := "Over any finite field and for 0 ≤ θ ≤ 1−1/q, every dimension up to the \
    ceiling of n(1−Hq(θ)) admits a linear code of distance strictly above nθ. The inverse \
    form allows every dimension through the ceiling of rn for a parameter r in [0,1]. \
    Roth takes positive integral n and rn. Here a singleton has infinite minimum distance."
