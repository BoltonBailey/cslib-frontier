/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamFoldFinal
import CslibFrontier.Tactic.EncLen

/-!
# Writing a block of zero words

A binary count determines the size of the output. Conversion to unary, bit replication
and conversion to natural numbers each take time linear in the count.

## Main results

* `Turing.MultiTapeTM.ComputableInOWithOutput.zeroWords_inO` bounds both time and space.
-/

public section

namespace Turing.MultiTapeTM.ComputableInOWithOutput

/-- `n` zero words from binary `n`, within `O(n)` time and space. -/
theorem zeroWords_inO : ComputableInOWithOutput (fun n => List.replicate n 0)
    encNat (encList encNat) id id := by
  have h := ((ComputableInOWithOutput.bitsToNats.comp
    (ComputableInDegree.bitsReplicate false).inO_one).comp
      ComputableInOWithOutput.natToUnary).of_enc_eq
    (encC := encList encNat) (g := fun n => List.replicate n 0)
    (fun n => by simp [List.map_replicate])
  refine h.mono 3 (fun n => ?_) fun n => ?_
  all_goals enc_len [id_eq]

end Turing.MultiTapeTM.ComputableInOWithOutput
