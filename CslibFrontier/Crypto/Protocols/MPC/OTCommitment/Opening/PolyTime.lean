/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.OTCommitment.Opening
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Tactic.RealizePPT

/-!
# Native polynomial-time checking of list openings

## Main results

* `OTCommitment.openPairs_polyTime`: the total checker is polynomial time with raw choice/answer
  bit strings and a framed list of opening pairs. All inputs and the optional result are charged.

The certificate is uniform in the list lengths and rejects malformed lengths without any
well-formedness hypothesis. It is not a certificate for an arbitrary sender or simulator.
-/

public section

namespace Cslib.Crypto.Protocols.MPC.OTCommitment

open Turing.MultiTapeTM

/-- Native polynomial-time verification of explicit openings, including exact-length rejection. -/
theorem openPairs_polyTime :
    ComputableInPolyTime
      (fun input : List Bool × List Bool × Option (Bool × List (Bool × Bool)) =>
        openPairs input.1 input.2.1 input.2.2)
      (encProd encBits (encProd encBits
        (encSilentOption (encProd encBool (encList (encProd encBool encBool))))))
      (encSilentOption encBool) := by
  realize_ppt [openPairs]

end Cslib.Crypto.Protocols.MPC.OTCommitment
