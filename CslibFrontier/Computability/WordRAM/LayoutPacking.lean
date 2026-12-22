/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.ListArray
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Packing address-dependent blocks in memory

A block can contain pointers into its own payload. Its encoder receives the
actual address just after the preceding blocks. Even the length may depend
on this address. Empty blocks are allowed and may share a pointer.

## Main results

* `packLayouts_read` recovers each block from the single packed memory image.
* `packBlocks_read` specializes the result to lists of already encoded words.
-/

public section

namespace Cslib.WordRAM.Block

/-- Pack address-dependent word blocks contiguously starting at `cur`, passing each block its own
start address and returning `(ptrs, flatWords)`. -/
def packLayouts : ℕ → List (ℕ → List ℕ) → List ℕ × List ℕ
  | _, [] => ([], [])
  | cur, f :: fs =>
    let blk := f cur
    let res := packLayouts (cur + blk.length) fs
    (cur :: res.1, blk ++ res.2)

/-- Each encoder receives one starting address. -/
theorem packLayouts_ptrs_length (cur : ℕ) (fs : List (ℕ → List ℕ)) :
    (packLayouts cur fs).1.length = fs.length := by
  induction fs generalizing cur with
  | nil => rfl
  | cons f fs ih => simp only [packLayouts, List.length_cons, ih]

/-- Every block ends within the packed region. -/
theorem packLayouts_ptr_add_le (cur : ℕ) (fs : List (ℕ → List ℕ)) {i : ℕ} (hi : i < fs.length) :
    let p := (packLayouts cur fs).1[i]'(by rw [packLayouts_ptrs_length]; exact hi)
    p + (fs[i] p).length ≤ cur + (packLayouts cur fs).2.length := by
  induction fs generalizing cur i with
  | nil => simp at hi
  | cons f fs ih =>
    cases i with
    | zero => simp only [packLayouts, List.getElem_cons_zero, List.length_append]; omega
    | succ i =>
      simp only [packLayouts, List.getElem_cons_succ, List.length_append]
      have h := ih (cur + (f cur).length) (Nat.lt_of_succ_lt_succ hi)
      dsimp only at h; omega

/-- The total word count is the sum of the individual address-independent lengths. -/
theorem packLayouts_ofFn_words_length {n : ℕ} (cur : ℕ) (f : Fin n → ℕ → List ℕ)
    (len : Fin n → ℕ) (hEq : ∀ i c, (f i c).length = len i) :
    (packLayouts cur (List.ofFn f)).2.length = ∑ i, len i := by
  induction n generalizing cur with
  | zero => rfl
  | succ n ih =>
    simp only [List.ofFn_succ, packLayouts, List.length_append, Fin.sum_univ_succ, hEq 0 cur,
      ih _ _ _ fun i => hEq i.succ]

/-- The packed image contains the block computed at each assigned pointer. -/
theorem packLayouts_read {mem : ℕ → ℕ} {cur : ℕ} {fs : List (ℕ → List ℕ)}
    (image : HoldsList cur (packLayouts cur fs).2 mem) {i : ℕ} (hi : i < fs.length) :
    let p := (packLayouts cur fs).1[i]'(by rw [packLayouts_ptrs_length]; exact hi)
    HoldsList p (fs[i] p) mem := by
  induction fs generalizing cur i with
  | nil => simp at hi
  | cons f fs ih =>
    obtain ⟨head, tail⟩ := holdsList_append_iff.mp image
    cases i with
    | zero => exact head
    | succ i => exact ih tail (Nat.lt_of_succ_lt_succ hi)

/-- Every word comes from an encoder at its assigned address. -/
theorem packLayouts_mem_words {cur : ℕ} {fs : List (ℕ → List ℕ)} {x : ℕ}
    (hx : x ∈ (packLayouts cur fs).2) : ∃ (i : ℕ) (hi : i < fs.length),
      let p := (packLayouts cur fs).1[i]'(by rw [packLayouts_ptrs_length]; exact hi)
      x ∈ fs[i] p := by
  induction fs generalizing cur with
  | nil => simp [packLayouts] at hx
  | cons f fs ih =>
    simp only [packLayouts, List.mem_append] at hx
    rcases hx with h1 | h2
    · exact ⟨0, Nat.succ_pos _, h1⟩
    · obtain ⟨i, hi, hmem⟩ := ih h2
      exact ⟨i + 1, Nat.succ_lt_succ hi, hmem⟩

/-- Address-independent blocks are layouts that ignore their assigned start address. -/
def packBlocks (cur : ℕ) (bs : List (List ℕ)) : List ℕ × List ℕ :=
  packLayouts cur (bs.map fun b _ => b)

/-- There is one pointer per input block, including empty blocks. -/
theorem packBlocks_ptrs_length (cur : ℕ) (bs : List (List ℕ)) :
    (packBlocks cur bs).1.length = bs.length := by
  rw [packBlocks, packLayouts_ptrs_length, List.length_map]

/-- Packing fixed blocks preserves their concatenation. -/
theorem packBlocks_words (cur : ℕ) (bs : List (List ℕ)) :
    (packBlocks cur bs).2 = bs.flatten := by
  induction bs generalizing cur with
  | nil => rfl
  | cons b bs ih => exact congrArg (b ++ ·) (ih (cur + b.length))

/-- The word count adds across blocks. -/
theorem packBlocks_words_length (cur : ℕ) (bs : List (List ℕ)) :
    (packBlocks cur bs).2.length = (bs.map List.length).sum := by
  rw [packBlocks_words, List.length_flatten]

/-- The end of a fixed block is within the packed region. -/
theorem packBlocks_ptr_add_le (cur : ℕ) (bs : List (List ℕ)) {i : ℕ} (hi : i < bs.length) :
    (packBlocks cur bs).1[i]'(by rw [packBlocks_ptrs_length]; exact hi) + bs[i].length ≤
      cur + (packBlocks cur bs).2.length := by
  have h := packLayouts_ptr_add_le cur (bs.map fun b _ => b) (i := i) (by simpa using hi)
  rwa [List.getElem_map] at h

/-- Each fixed block is present at its assigned pointer. -/
theorem packBlocks_read {mem : ℕ → ℕ} {cur : ℕ} {bs : List (List ℕ)}
    (image : HoldsList cur (packBlocks cur bs).2 mem) {i : ℕ} (hi : i < bs.length) :
    HoldsList ((packBlocks cur bs).1[i]'(by rw [packBlocks_ptrs_length]; exact hi)) bs[i] mem := by
  have h := packLayouts_read (fs := bs.map fun b _ => b) image (i := i) (by simpa using hi)
  rwa [List.getElem_map] at h

end Cslib.WordRAM.Block
