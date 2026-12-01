/-
Copyright (c) 2026 Erik Demaine, Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
# Ranges with binary entries

`List.range n` for a unary `n`, with its entries written in binary: the unary range
`Turing.MultiTapeTM.ComputableInPolyTime.range` followed by the unary-to-binary conversion of each
entry. It sits beside the list API, rather than in it, so that only its clients import it.

## Main results

* `Turing.MultiTapeTM.ComputableInPolyTime.range_binary`: `List.range` from `encUnary` to
  `encList encNat`.
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolyTime

/-- A unary-funded range can be enumerated with binary-encoded entries in polynomial time. -/
theorem range_binary : ComputableInPolyTime List.range encUnary (encList encNat) := by
  simpa [Function.comp_def] using
    (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp ComputableInPolyTime.range

end Turing.MultiTapeTM.ComputableInPolyTime
