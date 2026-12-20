/-
Copyright (c) 2026 Paulo Matos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paulo Matos
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Rope.Basic

/-!
# Ropes: compaction

`join` and `splitAt` never merge leaves, so a rope built by edits can have many small leaves.
`compact B t` rebuilds `t` in bulk from its list model, with `Rope.ofList`. For `1 ≤ B` the result
is well-formed, every leaf except the last holds exactly `B` elements, and the height is
`⌈log₂ ⌈n / B⌉⌉` for `n` elements. The input need not be well-formed.

## Main definitions

* `Rope.compact`: bulk reconstruction from the list model.

## Main results

* `Rope.length_of_mem_dropLast_chunks_compact`: for `1 ≤ B`, every leaf except the last holds
  exactly `B` elements.
* `Rope.length_chunks_compact`: for `1 ≤ B`, there are `⌈n / B⌉` leaves.
* `Rope.height_compact`: for `1 ≤ B`, the height is `⌈log₂ ⌈n / B⌉⌉`.

`Rope.toList_compact` and `Rope.isWF_compact` specialize `Rope.toList_ofList` and
`Rope.isWF_ofList`: compaction keeps the sequence and, for `1 ≤ B`, is well-formed.
-/

public section

universe u

namespace Cslib.DataStructure.Rope

open Cslib.ForMathlib.List (length_of_mem_dropLast_toChunks length_toChunks)

variable {α : Type u}

/-- Rebuild `t` in bulk from its elements, in chunks of `B`. -/
@[expose] def compact (B : ℕ) (t : Rope α) : Rope α := ofList B t.toList

variable {B : ℕ}

@[simp] theorem toList_compact (B : ℕ) (t : Rope α) : (compact B t).toList = t.toList :=
  toList_ofList B t.toList

theorem isWF_compact (hB : 1 ≤ B) (t : Rope α) : IsWF B (compact B t) := isWF_ofList hB t.toList

/-- For `1 ≤ B`, the leaves of the compacted rope are the chunks of `B` elements of the input. -/
theorem chunks_compact (hB : 1 ≤ B) (t : Rope α) : (compact B t).chunks = t.toList.toChunks B := by
  rw [compact, chunks_ofList, max_eq_right hB]

/-- For `1 ≤ B`, every leaf of the compacted rope except the last holds exactly `B` elements. -/
theorem length_of_mem_dropLast_chunks_compact (hB : 1 ≤ B) {t : Rope α} {c : List α}
    (hc : c ∈ (compact B t).chunks.dropLast) : c.length = B := by
  rw [chunks_compact hB] at hc
  exact length_of_mem_dropLast_toChunks hB hc

/-- For `1 ≤ B`, the compacted rope has `⌈n / B⌉` leaves for `n` elements. -/
theorem length_chunks_compact (hB : 1 ≤ B) (t : Rope α) :
    (compact B t).chunks.length = (t.toList.length + B - 1) / B := by
  rw [chunks_compact hB, length_toChunks hB]

/-- For `1 ≤ B`, the compacted rope has height `⌈log₂ ⌈n / B⌉⌉` for `n` elements. -/
theorem height_compact (hB : 1 ≤ B) (t : Rope α) :
    (compact B t).height = Nat.clog 2 ((t.toList.length + B - 1) / B) := by
  rw [compact, height_ofList, max_eq_right hB, length_toChunks hB]

end Cslib.DataStructure.Rope
