/-
Copyright (c) 2026 András Z. Salamon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: András Z. Salamon
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.InputAt

/-!
# Reading a mapped input

A simulator often runs on the image `x.map f` of the input `x` of the machine it simulates. With
the input heads at the same position, the two machines read corresponding symbols.

## Main results

* `Turing.InputMap.inputAt_map`: reading a mapped input maps the symbol read.
* `Turing.InputMap.inputSymbol_map_of_inputPos_eq`: the same for configurations.
-/

public section

namespace Turing.InputMap

variable {k k' : ℕ} {Symbol Symbol' State State' : Type*} {x : List Symbol}

/-- Reading a mapped input maps the symbol read. -/
theorem inputAt_map (f : Symbol → Symbol') (x : List Symbol) (j : ℕ) :
    inputAt (x.map f) j = (inputAt x j).map f := by
  cases j <;> simp

/-- Configurations on an input and on its image under `f`, with their input heads at the same
position, read corresponding symbols. -/
theorem inputSymbol_map_of_inputPos_eq (f : Symbol → Symbol') {c : Cfg k Symbol State x}
    {c' : Cfg k' Symbol' State' (x.map f)} (h : c'.inputPos.val = c.inputPos.val) :
    c'.inputSymbol = c.inputSymbol.map f := by
  rw [Cfg.inputSymbol_eq_inputAt, Cfg.inputSymbol_eq_inputAt, h, inputAt_map]

end Turing.InputMap
