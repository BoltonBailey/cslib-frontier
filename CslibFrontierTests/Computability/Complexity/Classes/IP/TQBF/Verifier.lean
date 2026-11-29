/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Computability.Complexity.Classes.IP.TQBF.Verifier

/-!
# Tests for the input of the machine started at a claim

The record encoding `Cslib.Complexity.QBFProtocol.Machine.encClaimInput` writes the same words as
the pair encoding of the loop input and the claim, and the machine
`Cslib.Complexity.QBFProtocol.Machine.loop` is the machine started at the claim that the formula
has value `1` at the origin.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Complexity.Classes.IP.TQBF.Verifier

open Cslib Cslib.Complexity Cslib.Complexity.QBFProtocol Cslib.Complexity.QBFProtocol.Machine
open Turing Turing.MultiTapeTM

/-- The record encoding of a claim input is the pair encoding of its two fields. -/
example (J : ClaimInput) :
    encClaimInput J = encPair encLoopInput encClaim (J.input, J.claim) := by
  rw [encClaimInput_apply]

/-- The machine is the machine started at the claim of value `1` at the origin. -/
example (I : LoopInput) : loop I = loopFrom ⟨I, originClaim I⟩ := rfl

/-- That claim puts every variable of the parameters at `0`. -/
example : originClaim { xs := [3, 5], modulusPred := 6, degree := 2, tokens := [] } =
    ⟨[(3, 0), (5, 0)], 1⟩ := rfl

end CslibFrontierTests.Computability.Complexity.Classes.IP.TQBF.Verifier
