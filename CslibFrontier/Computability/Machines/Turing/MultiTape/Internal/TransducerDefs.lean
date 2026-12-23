/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: vendored crei:crei/tidy-universal @7f7c0696 (unsubmitted)

public import CslibFrontier.Init

/-!
# Finite-state transducer definitions

Pure data definition and word semantics of finite-state transducers (`Turing.MultiTapeTM.Transducer`
and `Turing.MultiTapeTM.Transducer.run`), decoupled from their multi-tape machine compilation in
`CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelTransducer`.

## Main definitions

* `Turing.MultiTapeTM.Transducer`: finite-state transducers emitting at most two symbols per step.
* `Turing.MultiTapeTM.Transducer.run`: the word emitted by a transducer on an input word.

## Main results

* `Turing.MultiTapeTM.Transducer.run_nil`, `Turing.MultiTapeTM.Transducer.run_cons`: unfolding
  equations for `Transducer.run`.
-/

namespace Turing.MultiTapeTM

/-- A transducer with input and output alphabet `Symbol` and states `Q`, which need not be finite.
In state `q` on the symbol `a` it moves to `(step q a).1` and emits `(step q a).2`; at the end of
the input it emits `final q`. -/
public structure Transducer (Symbol Q : Type*) where
  /-- The initial state. -/
  q₀ : Q
  /-- The successor state and the emitted word on reading a symbol. -/
  step : Q → Symbol → Q × List Symbol
  /-- The word emitted at the end of the input. -/
  final : Q → List Symbol
  /-- At most two symbols are emitted per input symbol. -/
  length_step_le : ∀ q a, (step q a).2.length ≤ 2
  /-- At most two symbols are emitted at the end of the input. -/
  length_final_le : ∀ q, (final q).length ≤ 2

namespace Transducer

variable {Symbol Q : Type*} (τ : Transducer Symbol Q)

/-- The word `τ` emits on `w`, started in state `q`. -/
@[expose] public def run : Q → List Symbol → List Symbol
  | q, [] => τ.final q
  | q, a :: w => (τ.step q a).2 ++ run (τ.step q a).1 w

@[simp]
public lemma run_nil (q : Q) : τ.run q [] = τ.final q := rfl

@[simp]
public lemma run_cons (q : Q) (a : Symbol) (w : List Symbol) :
    τ.run q (a :: w) = (τ.step q a).2 ++ τ.run (τ.step q a).1 w := rfl

end Transducer

end Turing.MultiTapeTM
