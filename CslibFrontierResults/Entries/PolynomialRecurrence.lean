/-
Copyright (c) 2026 Sam McGuire, Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire, Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Data.Code.PolynomialRecurrence

/-!
# Minimum polynomial recurrences
-/

register_result "polynomial-recurrence-synthesis" where
  title := "Minimum polynomial recurrences and Berlekamp–Massey synthesis"
  topic := "coding theory"
  sources := [
    { paper := Roth2006,
      theorem := "Proposition 6.6, Lemmas 6.7–6.9, Proposition 6.10 and Corollary 6.11",
      locator := "Ch. 6, §6.7, pp. 197–203, Figure 6.5" }
  ]
  theorems := [
    Cslib.Code.BerlekampMasseyBCHForney.RecurrencePair.IsMinimal.isCoprime,
    Cslib.Code.BerlekampMasseyBCHForney.RecurrencePair.IsMinimal.lt_order_of_ne,
    Cslib.Code.BerlekampMasseyBCHForney.RecurrencePair.minimum_order_lower_bound,
    Cslib.Code.BerlekampMasseyBCHForney.RecurrencePair.run_isMinimal,
    Cslib.Code.BerlekampMasseyBCHForney.RecurrencePair.run_order_succ,
    Cslib.Code.BerlekampMasseyBCHForney.RecurrencePair.IsMinimal.order_eq_length
  ]
  review := .agentReviewed
  reviewNote := "Independent agent source check by roth6_bm_sources on 2026-12-21 \
    (0 human reviews). Checked normalization, the zero evaluator, failing minimizers, the shifted \
    backup including initialization, discrepancy updates and the LFSR length bridge. \
    https://github.com/cslib-community/cslib-frontier/pull/20361"
  scope := "Over any field, least-order normalized pairs are coprime and unique when twice \
    the order fits the prefix. The minimum is monotone and obeys the failure bound. \
    Figure 6.5 returns a minimizing pair at every prefix. Its recurrence property gives \
    Lemma 6.8 and its initial order and exact order update give Lemma 6.9. The LFSR \
    implementation has the same minimum length. Tied minimizers may differ."
