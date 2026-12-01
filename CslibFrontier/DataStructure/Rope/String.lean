/-
Copyright (c) 2026 Paulo Matos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paulo Matos
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Rope.Basic

/-!
# Ropes: strings

A `Rope Char` is a sequence of characters. Positions are indices into `String.toList`, not
UTF-8 byte offsets. `ofString B s` builds a rope from the characters of `s` with `Rope.ofList`,
and `toString t` collects the characters of `t` into a string. Both go through the list model,
and nothing here concerns `String.Pos`.

## Main definitions

* `Rope.ofString`, `Rope.toString`: conversion from and to `String`.

## Main results

* `Rope.toString_ofString`: a string survives the round trip through a rope.
* `Rope.toList_ofString_toString`: a rope survives the round trip through a string, as a sequence.
  The tree itself can change, since `ofString` rebuilds it in bulk.
-/

public section

namespace Cslib.DataStructure.Rope

/-- The rope of the characters of `s`, in chunks of `B`. -/
@[expose] def ofString (B : ℕ) (s : String) : Rope Char := ofList B s.toList

/-- The string of the characters of `t`. -/
@[expose] def toString (t : Rope Char) : String := String.ofList t.toList

@[simp] theorem toList_ofString (B : ℕ) (s : String) : (ofString B s).toList = s.toList :=
  toList_ofList B s.toList

@[simp] theorem toList_toString (t : Rope Char) : (toString t).toList = t.toList :=
  String.toList_ofList

theorem toString_ofString (B : ℕ) (s : String) : toString (ofString B s) = s := by
  simp [toString]

theorem toList_ofString_toString (B : ℕ) (t : Rope Char) :
    (ofString B (toString t)).toList = t.toList := by
  simp

end Cslib.DataStructure.Rope
