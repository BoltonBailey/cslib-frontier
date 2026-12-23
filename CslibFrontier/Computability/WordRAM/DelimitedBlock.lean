/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.ListArray
public import Cslib.Computability.Encoding.Delimit
import CslibFrontier.Foundations.Data.List.Counting

/-!
# Delimited bits in a memory block

Word-RAM writers store `Cslib.Encoding.delimit` as a block of cells: a one and the bit for each
input bit, then a zero. A writer first builds the tagged bits one pair at a time and then stores
the terminator.

## Main results

* `Block.HoldsList.tagged_cons`: a tag and a bit in front of tagged bits add one bit.
* `Block.HoldsList.delimit`: a zero stored after tagged bits completes their delimited code.
-/

public section

namespace Cslib.WordRAM.Block

/-- A tag and a bit stored before tagged bits realize the tagged bits with that bit in front. -/
theorem HoldsList.tagged_cons {base : ℕ} {b : Bool} {bs : List Bool} {mem : ℕ → ℕ}
    (h : HoldsList (base + 2) (bs.flatMap fun b => [1, b.toNat]) mem)
    (tag : mem base = 1) (bit : mem (base + 1) = b.toNat) :
    HoldsList base ((b :: bs).flatMap fun b => [1, b.toNat]) mem := by
  simp only [List.flatMap_cons, List.cons_append, List.nil_append, holdsList_cons_iff]
  exact ⟨tag, bit, h⟩

/-- Tagged bits followed by a stored zero realize the delimited code of the bits. -/
theorem HoldsList.delimit {base : ℕ} {bs : List Bool} {mem : ℕ → ℕ}
    (h : HoldsList base (bs.flatMap fun b => [1, b.toNat]) mem) :
    HoldsList base ((Cslib.Encoding.delimit bs).map Bool.toNat)
      (Function.update mem (base + 2 * bs.length) 0) := by
  have len : (bs.flatMap fun b => [1, b.toNat]).length = 2 * bs.length := by
    rw [List.length_flatMap_of_forall_length_eq (k := 2) (by intros; rfl), Nat.mul_comm]
  simpa only [Cslib.Encoding.delimit, List.map_append, List.map_flatMap, Function.comp_def,
    List.map_cons, List.map_nil, Bool.toNat_true, Bool.toNat_false, len] using h.append_one 0

end Cslib.WordRAM.Block
