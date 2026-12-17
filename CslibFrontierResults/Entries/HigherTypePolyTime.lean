/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.HigherType.FunctionOracleMachine
import CslibFrontier.Computability.Complexity.HigherType.Type2PolyTime

/-! # Higher-type polynomial-time computability and function-oracle machines -/

open Cslib.Complexity.HigherType in
register_result "kapron-cook-function-oracle-machine-cost" where
  title := "Deterministic function-oracle machine cost bounds and subroutine multi-tape Turing \
    cost upper bound"
  topic := "computability"
  sources := [
    { paper := KapronCook1996, theorem := unverified, locator := unverified },
    { paper := KawamuraCook2012, theorem := unverified, locator := unverified }
  ]
  theorems := [
    FunctionOracleMachine.computesInCost_iff_run_at_bound,
    FunctionOracleMachine.ComputesInCost.dynamic_bound,
    FunctionOracleMachine.ComputesInCost.exists_turingTime_secondOrderPoly
  ]
  review := .recorded
  scope := "Formalizes deterministic function-oracle machines querying total oracles f : ℕ → ℕ \
    whose initialization, transition, and resumption maps are certified polynomial-time \
    Turing.MultiTapeTM subroutines, with output-length-dependent operational query charges \
    bounded by a second-order polynomial P(|f|, |x|). Proves equivalence with clocked execution \
    at fuel P(|f|, |x|), dynamic first-order polynomial cost bounds in the maximum oracle answer \
    length seen so far, and a second-order polynomial upper bound on the summed macro-step \
    multi-tape Turing subroutine execution time (extracted from M.init_poly, M.step_poly, and \
    M.resume_poly) plus query-writing, inter-subroutine tape-copying, and output-length-dependent \
    oracle answer charges (which dominates the operational cost). A single compiled canonical \
    Turing.MultiTapeMachine and two-way equivalence with arbitrary multi-tape oracle Turing \
    machines are not proved here."

register_result "kapron-cook-type2-polytime-closure" where
  title := "Type-2 polynomial-time computability closure, first-order equivalence, and iteration \
    lower bound"
  topic := "computability"
  sources := [
    { paper := KapronCook1996, theorem := unverified, locator := unverified },
    { paper := KawamuraCook2012, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.HigherType.Type2PolyTime.comp,
    Cslib.Complexity.HigherType.Type2PolyTime.compOracle,
    Cslib.Complexity.HigherType.type2PolyTime_constOracle_iff_computableInPolyTime,
    Cslib.Complexity.HigherType.Type2PolyTime.collapse_boolOracle,
    Cslib.Complexity.HigherType.not_type2PolyTime_iterOracle
  ]
  review := .recorded
  scope := "Establishes closure of Type2PolyTime functionals (ℕ → ℕ) → ℕ → ℕ under first-order \
    composition, pairing, and type-2 oracle substitution (f, x) ↦ Φ (Ψ f) x; exact equivalence \
    with Turing.MultiTapeTM.ComputableInPolyTime on oracle-independent functions; collapse to \
    uniform ordinary polynomial bounds on length-bounded and Boolean oracles; and non-membership \
    of unbounded oracle iteration iterOracle f x = f^[x.size] x. The full Mehlhorn–Kapron–Cook \
    BFF characterization is not included here."
