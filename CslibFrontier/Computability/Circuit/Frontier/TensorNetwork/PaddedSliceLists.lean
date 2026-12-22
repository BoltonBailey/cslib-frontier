/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SixPartySelectors
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SelectorFieldLists
import CslibFrontier.Foundations.Data.BitString.SliceLists

/-!
# Copy blocks of zero-padded fields as lists

A fixed-width copy can contain original bits, padding or both. The list
formula also covers copies lying entirely beyond the input and empty copies.
-/

public section

namespace Cslib.Circuits.Frontier.SixPartyLayout

open Cslib.BitString

/-- The block of copy `i` of a word of `u` equal blocks. -/
theorem drop_take_ofFn_const {u c : ℕ} (g : BitString (∑ _ : Fin u, c)) (i : Fin u) :
    ((List.ofFn g).drop (i.val * c)).take c = List.ofFn (sliceFields (fun _ => c) g i) := by
  simpa [sliceAtWidth, Packing.offset_id_eq_sum] using
    (ofFn_sliceAtWidth (fun _ : Fin u => c) rfl g i).symm

/-- Copy `i` of a padded field: its block of the field, then zero bits. -/
theorem ofFn_sliceFields_zeroExtend {u b a : ℕ} (x : BitString a)
    (i : Fin u) :
    List.ofFn (sliceFields (fun _ : Fin u => b) (BitString.zeroExtend x) i) =
      ((List.ofFn x).drop (i * b)).take b ++ List.replicate (b - (a - i * b)) false := by
  have bound : i.val * b + b ≤ ∑ _ : Fin u, b := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Nat.succ_mul] using Nat.mul_le_mul_right b i.isLt
  rw [← drop_take_ofFn_const, ← ofFn_sliceBits_of_le _ bound, ← sliceBits_zero,
    sliceBits_sliceBits _ bound, Nat.zero_add, ofFn_sliceBits]

end Cslib.Circuits.Frontier.SixPartyLayout
