/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Packing.PrefixSum
public import CslibFrontier.Foundations.Data.BitString.LinearEquiv
public import CslibFrontier.Foundations.Data.BitString.TapeField
import CslibFrontier.Foundations.Data.BitString.Prefix

/-!
# Contiguous slices for a family of bit strings

An ordering of the fields determines how to pack their words onto one tape.
Reading the slice at a field's prefix sum recovers its word, even for empty fields.
A longer tape carries the same fields in its prefix. Requiring the unused bits
to be zero makes this representation unique.
-/

public section

namespace Cslib.BitString

open TapeField

/-- The order and widths of the fields on a tape. -/
structure FieldTape (A : Type*) (n : ℕ) where
  /-- Physical order of the fields. -/
  order : A ≃ Fin n
  /-- Width in bits of each field. -/
  width : A → ℕ

namespace FieldTape

variable {A : Type*} {n : ℕ} (layout : FieldTape A n)

/-- Widths in physical order. -/
@[expose] def lengths (i : Fin n) : ℕ := layout.width (layout.order.symm i)

/-- Total number of bits on the tape. -/
@[expose] def extent : ℕ := ∑ i, layout.lengths i

/-- The interval occupied by a field. -/
def slice (a : A) : Slice layout.extent (layout.width a) where
  start := Packing.offset layout.lengths id (layout.order a)
  endpoint := by
    have h := Packing.offset_add_le_sum layout.lengths id (layout.order a)
    simpa only [extent, lengths, Equiv.symm_apply_apply] using h

/-- A field starts just after all the fields preceding it in physical order. -/
theorem slice_start (a : A) :
    (layout.slice a).start = Packing.offset layout.lengths id (layout.order a) := by rfl

/-- Pack the field words in physical order, or unpack a tape into those same fields. -/
def pack : ((a : A) → BitString (layout.width a)) ≃ BitString layout.extent :=
  (Equiv.piCongrLeft' (fun a => BitString (layout.width a)) layout.order).trans
    (piBlocksLinearEquiv layout.lengths).toEquiv.symm

private theorem sliceBits_offset (b : Fin n → ℕ) (x : BitString (∑ i, b i)) (i : Fin n) :
    sliceBits x (Packing.offset b id i) (b i) = piBlocksLinearEquiv b x i := by
  funext j
  rw [sliceBits_apply_of_lt _ j
    ((Nat.add_lt_add_left j.isLt _).trans_le (Packing.offset_add_le_sum b id i)),
    piBlocksLinearEquiv_apply, ← Packing.pack_id_eq_finSigmaFinEquiv]
  exact congrArg x (Fin.ext (Packing.val_pack_apply _ ⟨i, j⟩)).symm

/-- Reading a packed field at its physical offset recovers its original word. -/
theorem read_slice (words : (a : A) → BitString (layout.width a)) (a : A) :
    sliceBits (layout.pack words) (layout.slice a).start (layout.width a) = words a := by
  obtain ⟨i, rfl⟩ := layout.order.symm.surjective a
  rw [slice_start, Equiv.apply_symm_apply]
  refine (sliceBits_offset layout.lengths (layout.pack words) i).trans ?_
  have h : piBlocksLinearEquiv layout.lengths (layout.pack words) =
      fun k => words (layout.order.symm k) :=
    (piBlocksLinearEquiv layout.lengths).apply_symm_apply _
  exact congrFun h i

/-- Total length is independent of the chosen physical ordering. -/
theorem extent_eq_sum [Fintype A] : layout.extent = ∑ a, layout.width a :=
  layout.order.symm.sum_comp layout.width

variable {size : ℕ} (fits : layout.extent ≤ size)

/-- Read the packed fields from the beginning of a tape, ignoring any suffix. -/
@[expose] def unpackPrefix (received : BitString size) : (a : A) → BitString (layout.width a) :=
  layout.pack.symm fun i => received (Fin.castLE fits i)

/-- The field at a given key is the corresponding slice of the original tape. -/
theorem unpackPrefix_eq_sliceBits (received : BitString size) (a : A) :
    layout.unpackPrefix fits received a =
      sliceBits received (layout.slice a).start (layout.width a) := by
  have h := layout.read_slice (layout.unpackPrefix fits received) a
  rw [unpackPrefix, Equiv.apply_symm_apply] at h
  refine h.symm.trans ?_
  funext j
  have hj := (Nat.add_lt_add_left j.isLt _).trans_le (layout.slice a).endpoint
  rw [sliceBits_apply_of_lt _ j hj, sliceBits_apply_of_lt _ j (hj.trans_le fits)]
  rfl

/-- With zero padding each assignment of field words has exactly one representation. -/
theorem unpackPrefix_bijective :
    Function.Bijective fun received : {v : BitString size // ∀ i : Fin size,
      layout.extent ≤ i.val → v i = false} => layout.unpackPrefix fits received.val :=
  ((zeroExtendEquiv fits).symm.trans layout.pack.symm).bijective

end FieldTape

end Cslib.BitString
