/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Computability/ContextFreeGrammar.lean`)

public import CslibFrontier.Foundations.Computability.ContextFreeGrammar
public import Mathlib.Computability.Primrec.Basic

/-!
# Encoding grammar symbols

Grammar symbols `Symbol T N` over encodable terminals and nonterminals are encoded as `T ⊕ N`
through `Cslib.ForMathlib.Symbol.equivSum`.

## Main results

* `Cslib.ForMathlib.Symbol.instPrimcodable`: the encoding of symbols as `T ⊕ N`.
* `Cslib.ForMathlib.Symbol.primrec_terminal`: `Symbol.terminal` is primitive recursive.
-/

@[expose] public section

variable {T N : Type*} [Primcodable T] [Primcodable N]

/-- Symbols are encoded as `T ⊕ N`. -/
instance Cslib.ForMathlib.Symbol.instPrimcodable : Primcodable (Symbol T N) :=
  Primcodable.ofEquiv _ Cslib.ForMathlib.Symbol.equivSum

/-- `Symbol.terminal` is primitive recursive. -/
theorem Cslib.ForMathlib.Symbol.primrec_terminal : Primrec (Symbol.terminal : T → Symbol T N) :=
  Primrec.of_equiv_symm.comp Primrec.sumInl

end
