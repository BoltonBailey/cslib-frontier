/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.List.Binary
import Mathlib.Data.Nat.Size

/-!
# Fixed-width finite-index words

`finWord` encodes an index in `Fin N` with `N.size` bits, most significant first.
`decodeFinWord` requires a whole word of that width, and `readFinWord` parses one index
and retains the rest. Both reject values outside the declared range.

`decodeFinWord_eq_some_iff` and `readFinWord_eq_some_iff` characterize successful decoding.
-/

@[expose] public section

namespace Cslib.BitString

variable {N : ℕ}

/-- Encode an index in `Fin N` with exactly `N.size` bits, most significant first.
When `N` is a power of two, the leading bit is zero. -/
def finWord (v : Fin N) : List Bool := binaryWord N.size v.val

/-- Every ID has the declared width. -/
@[simp] theorem length_finWord (v : Fin N) : (finWord v).length = N.size :=
  length_binaryWord (v.isLt.trans (Nat.lt_size_self N))

/-- Decode a whole ID, rejecting wrong widths and out-of-range values. -/
def decodeFinWord (bits : List Bool) : Option (Fin N) :=
  if bits.length = N.size then
    if h : binaryValue bits < N then some ⟨binaryValue bits, h⟩ else none
  else none

/-- Exact canonical ID decoding. -/
theorem decodeFinWord_eq_some_iff (bits : List Bool) (v : Fin N) :
    decodeFinWord bits = some v ↔ bits = finWord v := by
  refine ⟨fun h => ?_, ?_⟩
  · simp only [decodeFinWord, Option.ite_none_right_eq_some, Option.dite_none_right_eq_some,
      Option.some.injEq] at h
    obtain ⟨hlen, _, rfl⟩ := h
    exact binaryValue_injective_of_length_eq (hlen.trans (length_finWord _).symm)
      (by simp [finWord])
  · rintro rfl
    rw [decodeFinWord, ite_eq_left (length_finWord v)]
    simp [finWord]

/-- A value outside the finite range is rejected regardless of the word's length. -/
theorem decodeFinWord_out_of_range (bits : List Bool) (h : N ≤ binaryValue bits) :
    decodeFinWord (N := N) bits = none := by
  simp [decodeFinWord, Nat.not_lt.mpr h]

/-- Read the first index from a word stream, retaining the unused suffix. -/
def readFinWord (bits : List Bool) : Option (Fin N × List Bool) :=
  (decodeFinWord (bits.take N.size)).map (fun v => (v, bits.drop N.size))

/-- Prefix decoding recovers precisely the ID and its suffix. -/
theorem readFinWord_eq_some_iff (bits rest : List Bool) (v : Fin N) :
    readFinWord bits = some (v, rest) ↔ bits = finWord v ++ rest := by
  simp only [readFinWord, Option.map_eq_some_iff, Prod.mk.injEq,
    decodeFinWord_eq_some_iff]
  refine ⟨?_, fun h => ⟨v, by simp [h], rfl, by simp [h]⟩⟩
  rintro ⟨_, ha, rfl, rfl⟩
  exact ha ▸ (List.take_append_drop N.size bits).symm

end Cslib.BitString
