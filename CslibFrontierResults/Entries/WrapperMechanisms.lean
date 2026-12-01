/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.GameTheory.Mechanism.Approximation.Wrapper

/-!
# Collected results: iterative wrapper mechanisms

Only results whose formalized statements match the cited endpoint without omitted polynomial-time
or strict-weak-dominance clauses are registered here; the intermediate game-theoretic steps toward
[Lavi2007] Theorems 12.45 and 12.51 remain tracked under `#7789`.
-/

register_result "lavi-wrapper-iteration-bound" where
  title := "Iteration bound for proper subprocedures in the iterative ascending wrapper"
  topic := "mechanism design"
  sources := [
    { paper := Lavi2007,
      theorem := "Lemma 12.38",
      locator := "§12.5, p. 323 (Definitions 12.36–12.37 on p. 322)" }
  ]
  theorems := [
    Cslib.GameTheory.Mechanism.Wrapper.WrapperProc.termRound_le_of_isProperOn
  ]
  scope := "Finite player type `[Fintype N] [DecidableEq N]` and arbitrary item type `M` under \
    arbitrary full-history deterministic strategies. Proves that whenever `P` is proper \
    (`IsProperOn`: feasible, Pareto maximal, shrinking-sets) along a profile `σ` and every \
    player's wrapper bid stays at most `v_max`, the wrapper terminates (`Terminates P σ`) in at \
    most `2 * Nat.log 2 ⌊v_max⌋₊ + 1` iterations. Holds for all `v_max ≥ 1` (including the \
    tight boundary `v_max = 1`, where `termRound ≤ 1`). No machine-model running-time claim is \
    made."
