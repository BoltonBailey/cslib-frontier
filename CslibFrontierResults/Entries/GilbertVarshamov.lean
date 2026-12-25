/-
Copyright (c) 2026 Sam McGuire, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire, Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.GilbertVarshamov
import CslibFrontier.Foundations.Data.Code.GilbertVarshamovParityCheck
import CslibFrontier.Foundations.Data.Code.RandomLinear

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

register_result "linear-gilbert-varshamov-parity-check" where
  title := "Gilbert–Varshamov bound for linear codes by parity-check columns"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Theorem 4.4", locator := "Ch. 4, §4.3, p. 97" }
  ]
  theorems := [Cslib.Code.exists_linearCode_of_sum_choose_lt]
  review := .agentReviewed
  reviewNote := "Independent source check by fable-reviewer-104 (Claude Fable 5.2 agent, \
    separate context) on 2026-12-24 (0 human reviews): Theorem 4.4 and its proof on printed \
    pp. 97–98, V_q on p. 95, linear [n, k] codes on pp. 26–27. \
    https://github.com/cslib-community/cslib-frontier/pull/22326#issuecomment-8059026153"
  scope := "Over any finite field, for k ≤ n: if V_q(n−1, d−2) < q^(n−k) then a linear \
    code of dimension exactly k has minimum distance at least d. Roth asks for an [n, k] \
    code with minimum distance at least d. Roth takes n, k, d positive; k ≤ n is implicit \
    there. Here a singleton has infinite minimum distance."

register_result "linear-codes-near-gilbert-varshamov" where
  title := "Most linear codes have minimum distance near the Gilbert–Varshamov bound"
  topic := "coding theory"
  sources := [
    { paper := Roth2006, theorem := "Theorem 4.5", locator := "Ch. 4, §4.3, p. 98" }
  ]
  theorems := [Cslib.Code.card_filter_linearCodes_minDist_lt_le]
  review := .agentReviewed
  reviewNote := "Independent source check by fable-reviewer-104 (Claude Fable 5.2 agent, \
    separate context) on 2026-12-24 (0 human reviews): Theorem 4.5 and its proof on printed \
    p. 98, the remark on p. 99, Problem 2.2 on p. 36, V_q on p. 95, generator matrices on \
    pp. 26–27. \
    https://github.com/cslib-community/cslib-frontier/pull/22326#issuecomment-8059026503"
  scope := "Over any finite field and for all n, k, d: the number of linear [n, k] codes of \
    minimum distance below d, times (q−1)·qⁿ, is at most (q^k−1)·V_q(n, d−1) times the number \
    of linear [n, k] codes. This is Roth's fraction ρ with denominators cleared. Roth takes n, \
    k, d positive. Codes are the k-dimensional subspaces of Fⁿ."
