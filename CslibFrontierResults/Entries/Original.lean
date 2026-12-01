/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Boolean.FormalComplexityMeasure.Certificate
import CslibFrontier.Languages.SQL.JoinSize

/-!
# Collected results: library-original entries

Registers reusable library-original results (`original := true`, `sources := []`) that state
their exact hypotheses and scope without claiming a cited external theorem endpoint
(`policy/statements.md`). Every review status is `.agentReviewed` (agent review is never
recorded as `.humanReviewed`).
-/

register_result "accepted-certificate-measure" where
  title := "Accepted-certificate formal complexity measure with high singleton value and half \
    zero density"
  topic := "circuit complexity"
  original := true
  sources := []
  theorems := [
    Cslib.Circuits.Boolean.acceptedCertificateMeasure_singleton,
    Cslib.Circuits.Boolean.card_le_two_mul_card_zero_acceptedCertificateMeasure
  ]
  review := .agentReviewed
  reviewNote := "Library-original result; non-author agent statement and definition check by \
    jetski-cda089a2-rev-9580 in \
    https://github.com/cslib-community/cslib-frontier/pull/9580#issuecomment-7267296727."
  scope := "Library-original formal complexity measure acceptedCertificateMeasure a on n-bit \
    Boolean functions (assigning certificate complexity at a when f a = true and 0 otherwise): \
    the singleton indicator at a has measure n while at least half of all Boolean functions on n \
    bits have measure 0. Explains why the additive -n loss in Razborov–Rudich Theorem 5.1(b) \
    cannot be omitted as in the 2007 Arora–Barak draft's Theorem 22.3; does not formalize the \
    corrected density amplification theorem (#4711)."

register_result "sql-equijoin-join-size" where
  title := "Three-valued SQL equijoin output row counts equal non-null streaming join sizes"
  topic := "algorithms"
  original := true
  sources := []
  theorems := [
    Cslib.SQL.Query.length_eq_joinSize_filterMap_of_eval_join_eqCols_eq_ok,
    Cslib.SQL.Query.eval_join_eqCols_length_eq_joinSize_filterMap,
    Cslib.SQL.Query.eval_join_eqCols_length_eq_joinSize,
    Cslib.SQL.Query.eval_join_table_eqCols_length_eq_joinSize_filterMap
  ]
  review := .agentReviewed
  reviewNote := "Library-original result; non-author agent statement and definition check by \
    jetski-cda089a2-rev-9580 in \
    https://github.com/cslib-community/cslib-frontier/pull/9580#issuecomment-7267296727."
  scope := "Library-original bridge between three-valued SQL equijoin semantics \
    (join (Expr.eqCols i j) q₁ q₂, where NULL = NULL evaluates to unknown) and streaming join \
    size Cslib.Streaming.joinSize: whenever evaluation succeeds, the output row count equals the \
    join size of the non-null key lists (filterMap); the equijoin succeeds whenever both inputs \
    evaluate successfully and their key columns share a type (arbitrary well-typed queries on \
    conforming instances may still fail with division by zero via \
    Query.eval_ok_or_divisionByZero), with the conforming-table theorem supplying input \
    evaluation success directly; and when at least one input has no NULL key the count agrees \
    with raw datum joinSize."
