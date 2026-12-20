/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Init
import CslibFrontier.Computability.Languages.Code.RegularOutfix
import CslibFrontier.Computability.Languages.Code.RegularSemaphore
import CslibFrontier.Computability.Languages.Code.RegularSolid
meta import CslibFrontier.Computability.Languages.Code.RegularOutfix
meta import CslibFrontier.Computability.Languages.Code.RegularSemaphore
meta import CslibFrontier.Computability.Languages.Code.RegularSolid

/-!
# Executable checks for the regular-language code-property decision procedures

Runs the decision procedures of `CslibFrontier.Computability.Languages.Code.RegularOutfix`,
`RegularSemaphore` and `RegularSolid` (Jürgensen–Konstantinidis, Table 9.1) on two small DFAs over
`Bool`: one accepting `0*1`, a right semaphore code that is neither s-infix nor solid; one
accepting `{1}`, which is solid and uniform but not a semaphore code; one accepting `10*`, a left
semaphore code that is not p-infix; one accepting `{0, 01, 10}`, which is neither overlap-free
nor a `4`-ps-code; and one accepting `{01, 10}`, which is infix-free but not comma-free.
-/

set_option linter.privateModule false
set_option linter.hashCommand false

namespace CslibFrontierTests.RegularCodeProperties

open Cslib.Language

/-- A DFA for `0*1`: state `0` reads zeros, `1` accepts, `2` is a sink. -/
def zeroStarOne : DFA Bool (Fin 3) :=
  ⟨fun q b => if q = 0 then (if b then 1 else 0) else 2, 0, {1}⟩

instance : DecidablePred (· ∈ zeroStarOne.accept) :=
  fun q => inferInstanceAs (Decidable (q = 1))

/-- A DFA for the singleton `{1}`. -/
def single : DFA Bool (Fin 3) :=
  ⟨fun q b => if q = 0 ∧ b then 1 else 2, 0, {1}⟩

instance : DecidablePred (· ∈ single.accept) :=
  fun q => inferInstanceAs (Decidable (q = 1))

#guard decide (IsRightSemaphore zeroStarOne.accepts)
#guard !decide (IsLeftSemaphore zeroStarOne.accepts)
#guard decide (IsPInfix zeroStarOne.accepts)
#guard !decide (IsSInfix zeroStarOne.accepts)
#guard !decide (IsCommaFree zeroStarOne.accepts)
#guard !decide (IsSolid zeroStarOne.accepts)
#guard decide (IsOverlapFree zeroStarOne.accepts)
#guard !(decidableExistsForallLengthEqAccepts zeroStarOne).decide
#guard decide (IsNPSCode 4 zeroStarOne.accepts)

#guard !decide (IsRightSemaphore single.accepts)
#guard !decide (IsLeftSemaphore single.accepts)
#guard decide (IsPInfix single.accepts)
#guard decide (IsSInfix single.accepts)
#guard decide (IsCommaFree single.accepts)
#guard decide (IsSolid single.accepts)
#guard (decidableExistsForallLengthEqAccepts single).decide

/-- A DFA for `10*`: state `0` reads the leading one, `1` accepts and reads zeros, `2` is a
sink. -/
def oneZeroStar : DFA Bool (Fin 3) :=
  ⟨fun q b => if q = 0 then (if b then 1 else 2) else if q = 1 ∧ !b then 1 else 2, 0, {1}⟩

instance : DecidablePred (· ∈ oneZeroStar.accept) :=
  fun q => inferInstanceAs (Decidable (q = 1))

/-- A DFA over the words of length at most two: state `1` is `0`, `2` is `1`, `3` is `01`,
`4` is `10` and `5` is a sink. -/
def upToTwo (acc : Set (Fin 6)) : DFA Bool (Fin 6) :=
  ⟨fun q b => match q.val, b with
    | 0, false => 1 | 0, true => 2 | 1, true => 3 | 2, false => 4 | _, _ => 5, 0, acc⟩

/-- A DFA for `{0, 01, 10}`. -/
def zeroOneTen : DFA Bool (Fin 6) := upToTwo {1, 3, 4}

instance : DecidablePred (· ∈ zeroOneTen.accept) :=
  fun q => inferInstanceAs (Decidable (q = 1 ∨ q = 3 ∨ q = 4))

/-- A DFA for `{01, 10}`. -/
def oneTen : DFA Bool (Fin 6) := upToTwo {3, 4}

instance : DecidablePred (· ∈ oneTen.accept) :=
  fun q => inferInstanceAs (Decidable (q = 3 ∨ q = 4))

#guard decide (IsLeftSemaphore oneZeroStar.accepts)
#guard !decide (IsPInfix oneZeroStar.accepts)

#guard !decide (IsOverlapFree zeroOneTen.accepts)
#guard !decide (IsNPSCode 4 zeroOneTen.accepts)
#guard !decide (IsPInfix zeroOneTen.accepts)

#guard decide (IsInfixFree oneTen.accepts)
#guard !decide (IsCommaFree oneTen.accepts)

end CslibFrontierTests.RegularCodeProperties
