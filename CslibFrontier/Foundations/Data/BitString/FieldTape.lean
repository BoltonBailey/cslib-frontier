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

/-!
# Contiguous slices for a family of bit strings

An ordering of the fields determines how to pack their words onto one tape.
Reading the slice at a field's prefix sum recovers its word, even for empty fields.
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

end FieldTape

end Cslib.BitString
