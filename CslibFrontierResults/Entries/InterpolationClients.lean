/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.LinearEquationalCalculus.Interpolation
import CslibFrontier.Logics.Propositional.Resolution.SemanticDerivation

/-! # Collected results: clients of Krajíček's interpolation theorem for semantic derivations -/

register_result "krajicek-linear-equational-calculus-interpolation" where
  title := "Krajíček: feasible interpolation for the linear equational calculus"
  topic := "proof complexity"
  sources := [
    { paper := Krajicek1997,
      theorem := "Theorem 6.3",
      locator := "author preprint https://www.karlin.mff.cuni.cz/~krajicek/interpol.pdf: the \
        linear equational calculus in Section 1, p. 6; Theorem 6.3 and its proof, pp. 20–21" }
  ]
  theorems := [
    Cslib.Logic.PL.LinearEquationalCalculus.exists_circuit,
    Cslib.Logic.PL.LinearEquation.commComplexity_setOf_holds_le
  ]
  review := .recorded
  reviewNote := "Prior non-author agent source check (claude-a371db6a, jessealama account) at \
    4b988e351 against the listed pages of the preprint, in \
    https://github.com/cslib-community/cslib-frontier/pull/10723#issuecomment-7373603046; \
    reset to recorded because the Option X task-3 output and n = 0 statement delta await a \
    delta source check."
  scope := "Refutations are LineProof derivations of 0 = 1 from Γ_A(x, y) ∪ Γ_B(x, z) by adding \
    two lines or multiplying a line by a scalar, over a finite semiring with 0 ≠ 1 (the source \
    takes a finite field; its rationals case is not treated). Variables take the values 0 and 1. \
    With n shared variables (under Lean's Nat.clog 2 0 = 0 convention, giving bound \
    ⌈log₂ |R|⌉ + 1 at n = 0), k lines (including those from the systems) and any t at least \
    (⌈log₂ |R|⌉ + 1) · max 1 ⌈log₂ n⌉, a De Morgan circuit with at most \
    (k · 2^(2t) + 1) · 2^(2t + 1) gates is true on the shared part of every 0/1 solution of Γ_A \
    and false on that of Γ_B; for fixed R this is the source's k · n^O(1). The circuit is \
    non-uniform; no running time is claimed. Every line has communication complexity at most that \
    bound on t (the source states O(log n)), using Option X task-3 outputs with none allowed when \
    the task-3 promise fails."

register_result "krajicek-clause-communication-complexity" where
  title := "Krajíček: communication complexity of a clause"
  topic := "proof complexity"
  sources := [
    { paper := Krajicek1997,
      theorem := "first proof of Theorem 6.1",
      locator := "author preprint https://www.karlin.mff.cuni.cz/~krajicek/interpol.pdf: remark \
        after Definition 4.3, p. 15, and first proof of Theorem 6.1, pp. 18–19" }
  ]
  theorems := [
    Cslib.Logic.PL.Clause.monotoneCommComplexity_setOf_eval_le
  ]
  review := .recorded
  reviewNote := "Prior non-author agent source check (claude-a371db6a, jessealama account) at \
    4b988e351 against the listed pages of the preprint, in \
    https://github.com/cslib-community/cslib-frontier/pull/10723#issuecomment-7373603046; \
    reset to recorded because the Option X task-3 output and n = 0 statement delta await a \
    delta source check."
  scope := "The satisfying assignments of a clause over n shared variables and any two sets \
    of private variables have monotone communication complexity MCC_U, and hence CC, at most \
    ⌈log₂ n⌉ + 2 (Definition 4.3), under Lean's Nat.clog 2 0 = 0 convention (giving bound 2 at \
    n = 0) and Option X task-3 outputs (none allowed when the task-3 promise fails). The \
    interpolation bound of Theorem 6.1 itself is stated in the library through the sharper \
    direct construction, not this entry."
