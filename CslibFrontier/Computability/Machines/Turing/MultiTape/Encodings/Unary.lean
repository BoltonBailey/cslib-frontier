/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Words

/-!
# Unary natural numbers

Definitions and `simp` unfolding interface for the unary encoding of natural numbers on the binary
alphabet: `Turing.MultiTapeTM.encUnary` represents `n : ℕ` as the word `List.replicate n true` of
length `n`.

## Main definitions

* `Turing.MultiTapeTM.encUnary`: unary encoding of `ℕ` into `List Bool`.
-/

namespace Turing.MultiTapeTM

/-- Natural numbers in unary: `n` is encoded by `n` ones. -/
@[expose] public def encUnary : ℕ ↪ List Bool :=
  ⟨fun n => List.replicate n true, fun m n h => by simpa using congrArg List.length h⟩

/-- Unfolding equation for `encUnary`: `n` encodes as `n` copies of `true`. -/
@[simp]
public lemma encUnary_apply (n : ℕ) : encUnary n = List.replicate n true := rfl

end Turing.MultiTapeTM
