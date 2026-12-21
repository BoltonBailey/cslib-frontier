/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SixPartySelectors
public import CslibFrontier.Foundations.Data.BitString.Block
import CslibFrontier.Foundations.Data.BitString.WordOps

/-!
# Reading selector fields as lists

The list interpreter reads a fixed-width header for every copy, then cuts the
payload at the cumulative widths determined by those selectors.
-/

public section

namespace Cslib.Circuits.Frontier.SixPartyLayout

open Cslib.BitString

namespace SelectorField

variable {u s p : ℕ} (y : SelectorField u s p)

/-- In physical order the header blocks precede the payload. -/
theorem ofFn_equivBits :
    List.ofFn (equivBits u s p y) = List.ofFn (blocksEquiv.symm y.header) ++ List.ofFn y.bits := by
  rw [List.ofFn_add]
  refine congrArg₂ (· ++ ·) (congrArg List.ofFn (funext fun k => ?_))
    (by simp [equivBits])
  change (finSumFinEquiv.symm (Fin.castAdd p k)).elim _ _ = _
  simp [blocksEquiv]

/-- The header of a particular copy can be read directly from the full bit list. -/
theorem listBlock_equivBits (i : Fin u) :
    listBlock s (List.ofFn (equivBits u s p y)) i = List.ofFn (y.header i) := by
  have hi : i.val * s + s ≤ u * s := by
    simpa only [Nat.succ_mul] using Nat.mul_le_mul_right s i.isLt
  rw [ofFn_equivBits]
  unfold listBlock
  rw [List.drop_append_of_le_length (by simpa using (Nat.le_add_right _ _).trans hi),
    List.take_append_of_le_length (by simp; omega)]
  exact (listBlock_ofFn (blocksEquiv.symm y.header) i).trans
    (congrArg List.ofFn (congrFun (block_blocksEquiv_symm y.header) i))

end SelectorField

/-- With a separate total-width certificate, the slice of copy i is still the list
window starting at its prefix sum. -/
theorem ofFn_sliceAtWidth {u b : ℕ} (width : Fin u → ℕ) (h : ∑ i, width i = b)
    (x : BitString b) (i : Fin u) :
    List.ofFn (sliceAtWidth width h x i) =
      ((List.ofFn x).drop (Packing.offset width id i)).take (width i) := by
  have fit := (Packing.offset_add_le_sum width id i).trans_eq h
  rw [← ofFn_sliceBits_of_le x fit]
  apply congrArg List.ofFn
  funext j
  rw [sliceAtWidth_apply, sliceBits_apply_of_lt _ _ ((Nat.add_lt_add_left j.isLt _).trans_le fit)]

end Cslib.Circuits.Frontier.SixPartyLayout
