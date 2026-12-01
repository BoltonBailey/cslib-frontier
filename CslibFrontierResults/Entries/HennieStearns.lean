/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Machines.Turing.MultiTape.HennieStearns.Correct

/-! # Collected results: Hennie–Stearns two-tape simulation -/

register_result "hennie-stearns-two-tape-simulation" where
  title := "Hennie–Stearns two-tape simulation of multitape Turing machines in O(t log t) time"
  topic := "time complexity"
  sources := [
    { paper := HennieStearns1966,
      theorem := "Theorem 1",
      locator := "Section 3, printed p. 541 (also Sections 2–3, pp. 534–541)" }
  ]
  theorems := [Turing.MultiTapeTM.hennieStearns_spec]
  review := .recorded
  scope := "Deterministic k-work-tape Turing machine tm : Turing.MultiTapeTM k Symbol State \
    (read-only input tape, k two-way work tapes, write-only output tape) simulated by the \
    two-work-tape machine Turing.MultiTapeTM.hennieStearns tm over alphabet \
    HSym k Symbol = Symbol ⊕ ACell k Symbol ⊕ BCell Symbol and state space HState k State \
    (both with Finite instances independent of t and x when Symbol and State are finite). \
    If tm halts on x within t steps, then hennieStearns tm halts on x.map Sum.inl within \
    (80 * k + 2) * (t + 1) * (Nat.log 2 (t + 1) + 1) steps with output equal to tm's output \
    mapped by Sum.inl. Compared with Hennie–Stearns (1966) Theorem 1 (which bounds simulating \
    n operations by a * n * log₂ n for n > 1 with a constant a independent of n, enlarging only \
    the storage-tape alphabet and setting I/O conventions aside in Sections 2–3, pp. 534–535), \
    this statement gives an explicit constant 80 * k + 2 (covering t ≤ 1), is formulated for a \
    halting run with output equality, and uses the enlarged alphabet HSym on all tapes \
    (encoding inputs and outputs via Sum.inl) because MultiTapeTM shares one alphabet across \
    all tapes."
