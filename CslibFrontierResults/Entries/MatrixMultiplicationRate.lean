/-
Copyright (c) 2026 Dev Pratap Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dev Pratap Singh
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.ConversionRate

/-! # The rate of conversion of a tensor into matrix multiplication -/

register_result "matrix-multiplication-conversion-rate-bounds" where
  title := "The matrix multiplication rate lies between log Q̃ / ω and log R̃ / ω"
  topic := "algebraic complexity"
  sources := [
    { paper := Singh2026WRate, theorem := "Proposition 3.1",
      locator := "Tag w-rate-v1 (7c02a2f5), §3, label prop:general in main.tex" }
  ]
  theorems := [Cslib.Circuits.Arithmetic.MatrixMultiplication.mmRate_le,
    Cslib.Circuits.Arithmetic.MatrixMultiplication.logb_asymptoticSubrank_div_le_mmRate]
  corollaries := [Cslib.Circuits.Arithmetic.MatrixMultiplication.mmRate_le_logb_of_isDegen_unit,
    Cslib.Circuits.Arithmetic.MatrixMultiplication.four_ninths_mul_logb_asymptoticSubrank_le_mmRate,
    Cslib.Circuits.Arithmetic.MatrixMultiplication.mmRate_mm]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check (0 human reviews) by \
    codex-source-tensor-rate-20721 at 9165633951e78c9202b7adedd99e72d4a6e8267f \
    (https://github.com/cslib-community/cslib-frontier/pull/20721#issuecomment-7947621178). \
    Compared Definition 2.1, Proposition 3.1 and Remark 3.2 of tag w-rate-v1 (7c02a2f5) \
    with `mmRate`, `mmRate_le`, `logb_asymptoticSubrank_div_le_mmRate` and `mmRate_mm`, \
    including the Q̃(T) > 1 guard and the zero-tensor conventions."
  scope := "The source defines the rate with asymptotic degenerations; Lean takes the same \
    supremum over single degenerations of tensor powers, which the module docstring shows is \
    equal. The source's exponent is the asymptotic-rank exponent; Lean uses the circuit \
    exponent `omega K`, which equals it by `asymptoticRank_mm`. The source assumes Q̃(T) > 1 \
    for both inequalities; Lean proves both over every field without that hypothesis. The \
    source does not specify the boundary cases, which Lean settles by sSup ∅ = 0 and \
    logb 2 0 = 0: the zero tensor has an empty witness set and rate 0, and both bounds read \
    0 ≤ 0 there."

register_result "matrix-multiplication-conversion-rate-w-state" where
  title := "The W-tensor converts into matrix multiplication at rate at most 1 / ω"
  topic := "algebraic complexity"
  sources := [
    { paper := Singh2026WRate, theorem := "Corollary 4.1 (upper bound)",
      locator := "Tag w-rate-v1 (7c02a2f5), §4, label cor:W in main.tex" }
  ]
  theorems := [Cslib.Circuits.Arithmetic.MatrixMultiplication.mmRate_wState_le]
  corollaries := [Cslib.Circuits.Arithmetic.MatrixMultiplication.mmRate_wState_le_four_ninths]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent source check (0 human reviews) by \
    codex-source-tensor-rate-20721 at 9165633951e78c9202b7adedd99e72d4a6e8267f \
    (https://github.com/cslib-community/cslib-frontier/pull/20721#issuecomment-7947621178). \
    Compared the upper half of Corollary 4.1 of tag w-rate-v1 (7c02a2f5) and its \
    omega = 9/4 premise with `mmRate_wState_le` and `mmRate_wState_le_four_ninths`."
  scope := "The source assumes omega = 9/4 and states both bounds; Lean proves the upper bound \
    r(W) ≤ 1 / omega K unconditionally over every field, and r(W) ≤ 4/9 under the hypothesis \
    9/4 ≤ omega K. The lower bound (4/9) h(1/3) ≤ r(W) needs the asymptotic subrank of W, \
    which is not formalized."
