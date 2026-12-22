/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.ListArray
import CslibFrontier.Foundations.Data.List.Counting

/-!
# Fixed-width rows in a contiguous memory block

The image of a serialized table splits into one smaller block per row.
For the pair and triple tables used by the native verifier this gives the
two or three field reads directly at their addresses. The converse assembles
an image from these same equations.

## Main results

* `Block.holdsList_flatMap_iff` combines the row images, including empty rows.
* `Block.holdsList_pairs_iff` and `Block.holdsList_triples_iff` expose the
  fields of a table without indexing the flattened word list.
-/

public section

namespace Cslib.WordRAM.Block

variable {base : ℕ} {mem : ℕ → ℕ}

/-- A fixed-width table is represented exactly when each row is represented
at the corresponding multiple of the width. Only rows present need that width. -/
theorem holdsList_flatMap_iff {α : Type*} {width : ℕ} {xs : List α} {row : α → List ℕ}
    (hw : ∀ x ∈ xs, (row x).length = width) :
    HoldsList base (xs.flatMap row) mem ↔
      ∀ i (hi : i < xs.length), HoldsList (base + width * i) (row xs[i]) mem := by
  induction xs generalizing base with
  | nil => simp [holdsList_nil]
  | cons x xs ih =>
    rw [List.flatMap_cons, holdsList_append_iff, hw x (by simp),
      ih (fun y hy => hw y (List.mem_cons_of_mem _ hy))]
    constructor
    · rintro ⟨h, tail⟩ (_ | i) hi
      · simpa using h
      · simpa only [List.getElem_cons_succ, Nat.mul_succ, Nat.add_assoc,
          Nat.add_comm width (width * i)] using tail i (Nat.lt_of_succ_lt_succ hi)
    · intro h
      refine ⟨by simpa using h 0 (Nat.succ_pos _), ?_⟩
      intro i hi
      simpa only [List.getElem_cons_succ, Nat.mul_succ, Nat.add_assoc,
        Nat.add_comm width (width * i)] using h (i + 1) (Nat.succ_lt_succ hi)

/-- Serialize two-word records such as the seed and receiver tables. -/
@[expose] def pairWords (xs : List (ℕ × ℕ)) : List ℕ := xs.flatMap fun p => [p.1, p.2]

/-- The end offset of the pair table. -/
theorem pairWords_length (xs : List (ℕ × ℕ)) : (pairWords xs).length = 2 * xs.length := by
  rw [pairWords, Nat.mul_comm]
  exact List.length_flatMap_of_forall_length_eq fun _ _ => rfl

/-- A pair table stores both fields at the two successive offsets of every row. -/
theorem holdsList_pairs_iff {xs : List (ℕ × ℕ)} :
    HoldsList base (pairWords xs) mem ↔
      ∀ i : Fin xs.length, mem (base + 2 * i.val) = xs[i.val].1 ∧
        mem (base + 2 * i.val + 1) = xs[i.val].2 := by
  rw [pairWords, holdsList_flatMap_iff (width := 2) (fun _ _ => rfl)]
  simp only [holdsList_cons_iff, holdsList_nil, and_true, Fin.forall_iff]

/-- Serialize three-word records such as offset, mask and stride in a halo table. -/
@[expose] def tripleWords (xs : List (ℕ × ℕ × ℕ)) : List ℕ :=
  xs.flatMap fun (a, b, c) => [a, b, c]

/-- The end offset of the triple table. -/
theorem tripleWords_length (xs : List (ℕ × ℕ × ℕ)) : (tripleWords xs).length = 3 * xs.length := by
  rw [tripleWords, Nat.mul_comm]
  exact List.length_flatMap_of_forall_length_eq fun _ _ => rfl

/-- A triple table stores each of the three fields at its specified offset. -/
theorem holdsList_triples_iff {xs : List (ℕ × ℕ × ℕ)} :
    HoldsList base (tripleWords xs) mem ↔
      ∀ i : Fin xs.length,
        let (a, b, c) := xs[i.val]
        mem (base + 3 * i.val) = a ∧
        mem (base + 3 * i.val + 1) = b ∧
        mem (base + 3 * i.val + 2) = c := by
  rw [tripleWords, holdsList_flatMap_iff (width := 3) (fun _ _ => rfl)]
  simp only [holdsList_cons_iff, holdsList_nil, and_true, Fin.forall_iff,
    Nat.add_assoc, Nat.reduceAdd]

end Cslib.WordRAM.Block
