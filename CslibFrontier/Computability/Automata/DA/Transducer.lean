/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate (additions to `Cslib/Computability/Automata/DA/Transducer.lean`)

public import CslibFrontier.Init
public import Cslib.Computability.Automata.DA.Transducer

/-!
# Outputs of sequential transducers on concatenated inputs

Additions to `Cslib.Computability.Automata.DA.Transducer`: the output of a sequential transducer
on a concatenation `s ++ t` is its output on `s` followed by its output on `t` from the state
reached after `s`.

## Main results

* `Cslib.Automata.SequentialTransducer.evalFrom_append`: the output on `s ++ t`.
* `Cslib.Automata.SequentialTransducer.evalFrom_singleton`: the output on a one-letter word.
-/

public section

namespace Cslib.Automata.SequentialTransducer

variable {State InSymbol OutSymbol : Type*}
variable (transducer : SequentialTransducer State InSymbol OutSymbol)

/-- The output on `s ++ t` is the output on `s` followed by the output on `t` from the state
reached after `s`. -/
theorem evalFrom_append (q : State) (s t : List InSymbol) :
    transducer.evalFrom q (s ++ t) =
      transducer.evalFrom q s ++ transducer.evalFrom (transducer.mtr q s) t := by
  induction s generalizing q with
  | nil => simp
  | cons a s ih => simp [ih, FLTS.mtr]

/-- The output on a one-letter word is the word emitted by its transition. -/
theorem evalFrom_singleton (q : State) (a : InSymbol) :
    transducer.evalFrom q [a] = transducer.emit q a := by
  simp

end Cslib.Automata.SequentialTransducer
