/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.BooleanSum
import CslibFrontier.Foundations.Data.Matrix.Permanent.TwoEntrySelector

/-! # The three-vertex permanent Boolean-sum gadget -/

register_result "permanent-two-entry-boolean-sum" where
  title := "A simultaneous Boolean sum over two permanent entries costs three dimensions"
  topic := "algebraic complexity"
  sources := [
    { paper := OrzelSrinivasanTavenasYehudayoff2025, theorem := "Claim 8",
      locator := "FSTTCS 2025, §3 p. 47:6 and §3.2 pp. 47:9–47:10" }
  ]
  theorems := [Cslib.Circuits.Arithmetic.isProjection_booleanSum_twoEntries_permanent]
  corollaries := [Cslib.ForMathlib.Matrix.permanent_twoEntrySelector]
  scope := "For two distinct positions in a generic d × d matrix, identify both entries with \
    one Boolean selector and sum its two substitutions. The result is a variable-and-scalar \
    projection of the dimension d + 3 permanent over any commutative ring with 2h = 1. \
    Claim 8 displays two positions in one row. Its proof treats the diagonal pair. The Lean \
    statement covers both and pairs in one column. The construction gives an explicit matrix, \
    while IsProjection records ordinary projection existence."
