/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Computability.Encoding.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Foundations.Data.BitString.Counter
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits

/-!
# Polynomial-time little-endian bit-list decoding

## Main results

* `Turing.MultiTapeTM.ComputableInPolyTime.bitsLsbValue`: reading a computed bit string as a
  little-endian binary natural (`Cslib.BitString.lsbValue`) is computable in polynomial time.
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolyTime

/-- Reading a computed bit string as a little-endian binary natural (`Cslib.BitString.lsbValue`) is
computable in polynomial time. -/
@[fun_prop]
theorem bitsLsbValue {α : Type} {input : α ↪ List Bool}
    {w : α → List Bool} (hw : ComputableInPolyTime w input encBits) :
    ComputableInPolyTime (fun x => Cslib.BitString.lsbValue (w x)) input encNat :=
  (ComputableInPolyTime.bitsToNat.comp hw).of_enc_eq fun _ => by
    simp only [Function.comp_apply, ofBits_eq_lsbValue]

end Turing.MultiTapeTM.ComputableInPolyTime
