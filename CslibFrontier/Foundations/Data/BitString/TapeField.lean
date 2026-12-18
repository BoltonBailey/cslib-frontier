/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.WordOps

/-!
# Padded fields from two bit tapes

A field reference selects an in-range slice of the exterior tape or the hidden tape.
`readCut_rawCut` proves that the list reader returns exactly those bits followed by
the requested number of zeros. For raw records beyond the tape, `List.take` truncates
the field before the reader adds the explicit padding.
-/

public section

namespace Cslib.BitString.TapeField

/-- A contiguous ordered slice with its declared length verified. -/
structure Slice (extent size : ℕ) where
  /-- The field's local offset in the appropriate bit tape. -/
  start : ℕ
  /-- The complete field is within the selected tape. -/
  endpoint : start + size ≤ extent

/-- A fixed-length slice of either the exterior tape or the hidden tape. -/
inductive FieldRef (exteriorSize hiddenSize size : ℕ) where
  /-- Select a slice of the exterior tape. -/
  | exterior (slice : Slice exteriorSize size)
  /-- Select a slice of the hidden tape. -/
  | hidden (slice : Slice hiddenSize size)

/-- Read the referenced slice of the selected tape. -/
@[expose] def FieldRef.read {exteriorSize hiddenSize size : ℕ} (exterior : BitString exteriorSize)
    (hidden : BitString hiddenSize) : FieldRef exteriorSize hiddenSize size → BitString size
  | .exterior f => sliceBits exterior f.start size
  | .hidden f => sliceBits hidden f.start size

/-- The tape selector, offset, length and padding for a list-based read. -/
structure RawCut where
  /-- Select the hidden tape when true and the exterior tape when false. -/
  hidden : Bool
  /-- Number of preceding bits on the selected tape. -/
  start : ℕ
  /-- Number of literal bits to read. -/
  length : ℕ
  /-- Number of zero bits after the literal bits. -/
  padding : ℕ

/-- Read the field from the selected tape, then append the recorded padding. -/
@[expose] def readCut (cut : RawCut) (exterior hidden : List Bool) : List Bool :=
  let tape := if cut.hidden then hidden else exterior
  ((tape.drop cut.start).take cut.length) ++ List.replicate cut.padding false

/-- Record the selected tape, the verified slice bounds and the requested padding. -/
@[expose] def FieldRef.rawCut {exteriorSize hiddenSize size : ℕ}
    (f : FieldRef exteriorSize hiddenSize size) (padding : ℕ) : RawCut :=
  match f with
  | .exterior s => ⟨false, s.start, size, padding⟩
  | .hidden s => ⟨true, s.start, size, padding⟩

/-- Reading the cut returns the referenced bits followed by the requested zeros. -/
theorem readCut_rawCut {exteriorSize hiddenSize size : ℕ}
    (f : FieldRef exteriorSize hiddenSize size)
    (exterior : BitString exteriorSize) (hidden : BitString hiddenSize) (padding : ℕ) :
    readCut (f.rawCut padding) (List.ofFn exterior) (List.ofFn hidden) =
      List.ofFn (FieldRef.read exterior hidden f) ++ List.replicate padding false := by
  cases f <;> simp [FieldRef.rawCut, readCut, FieldRef.read, ofFn_sliceBits_of_le, Slice.endpoint]

-- The hidden slice ends at the tape boundary. The empty slice emits only padding.
private example :
    let last : FieldRef 2 2 1 := .hidden ⟨1, by decide⟩
    let empty : FieldRef 2 2 0 := .exterior ⟨2, by decide⟩
    readCut (last.rawCut 1) [true, false] [false, true] = [true, false] ∧
      readCut (empty.rawCut 2) [true, false] [false, true] = [false, false] := by
  decide

end Cslib.BitString.TapeField

end
