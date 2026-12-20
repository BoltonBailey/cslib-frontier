/-
Copyright (c) 2026 Paulo Matos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paulo Matos
-/

module
-- upstream: candidate

public import CslibFrontier.Init
-- `import all` to unfold `List.toChunks` and its loop `List.toChunks.go`, whose bodies Batteries
-- does not expose and about which it states no lemmas.
import all Batteries.Data.List.Basic

/-!
# Chunks of a list

Batteries' `List.toChunks n l` cuts `l` into consecutive chunks of `n` elements, in order; the last
chunk may be shorter, and `n = 0` gives the whole list as one chunk. Batteries states no lemmas
about it. This file proves one recursive equation through the accumulator loop `toChunks.go`,
`Cslib.ForMathlib.List.toChunks_of_ne_nil`, and derives the other contracts from it by induction on
the length.

## Main results

* `Cslib.ForMathlib.List.flatten_toChunks`: the chunks flatten back to the list.
* `Cslib.ForMathlib.List.length_pos_and_le_of_mem_toChunks`: for `0 < n`, every chunk has between
  `1` and `n` elements.
* `Cslib.ForMathlib.List.toChunks_of_ne_nil`: for `0 < n`, a non-empty list chunks as its first
  `n` elements followed by the chunks of the rest.
* `Cslib.ForMathlib.List.length_toChunks`, `Cslib.ForMathlib.List.length_toChunks_le`: for `0 < n`,
  there are `⌈l.length / n⌉` chunks, so at most one per element.
* `Cslib.ForMathlib.List.length_of_mem_dropLast_toChunks`: for `0 < n`, every chunk except the last
  has exactly `n` elements.
* `Cslib.ForMathlib.List.drop_toChunks`, `Cslib.ForMathlib.List.getElem_toChunks`: for `0 < n`,
  dropping `j` chunks drops `j * n` elements, and chunk `j` holds the `n` elements from position
  `j * n`.
-/

public section

namespace Cslib.ForMathlib.List

open _root_.List

variable {α : Type*}

private theorem toChunks_go_eq {n : ℕ} (l : List α) (acc₁ : Array α) (acc₂ : Array (List α))
    (h₁ : 0 < acc₁.size ∧ acc₁.size ≤ n) :
    toChunks.go n l acc₁ acc₂ = acc₂.toList ++
      (acc₁.toList ++ l.take (n - acc₁.size)) :: (l.drop (n - acc₁.size)).toChunks n := by
  induction l generalizing acc₁ acc₂ with
  | nil => simp [toChunks.go, toChunks]
  | cons x xs ih =>
    rw [toChunks.go]
    split_ifs with heq
    · have heq : acc₁.size = n := by simpa using heq
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [ih _ _ (by simp), heq, Nat.sub_self, take_zero, drop_zero]
      simp [toChunks, ih #[x] #[] (by simp)]
    · have heq : acc₁.size ≠ n := by simpa using heq
      rw [ih _ _ (by simp; omega), show n - acc₁.size = n - (acc₁.size + 1) + 1 by omega]
      simp

/-- For `0 < n`, a non-empty list chunks as its first `n` elements followed by the chunks of the
rest. -/
theorem toChunks_of_ne_nil {n : ℕ} (hn : 0 < n) {l : List α} (hl : l ≠ []) :
    l.toChunks n = l.take n :: (l.drop n).toChunks n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨x, xs, rfl⟩ := exists_cons_of_ne_nil hl
  change toChunks.go (k + 1) xs #[x] #[] = _
  simp [toChunks_go_eq (n := k + 1) xs #[x] #[] (by simp)]

/-- The chunks flatten back to the list. -/
@[simp] theorem flatten_toChunks (n : ℕ) (l : List α) : (l.toChunks n).flatten = l := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · cases l <;> simp [toChunks]
  induction h : l.length using Nat.strong_induction_on generalizing l with
  | _ m ih =>
    obtain rfl | hl := eq_or_ne l []
    · simp [toChunks]
    · have := length_pos_iff.2 hl
      rw [toChunks_of_ne_nil hn hl, flatten_cons, ih _ (by simp; omega) _ rfl, take_append_drop]

/-- For `0 < n`, every chunk has between `1` and `n` elements. -/
theorem length_pos_and_le_of_mem_toChunks {n : ℕ} (hn : 0 < n) {l c : List α}
    (hc : c ∈ l.toChunks n) : 0 < c.length ∧ c.length ≤ n := by
  induction h : l.length using Nat.strong_induction_on generalizing l with
  | _ m ih =>
    obtain rfl | hl := eq_or_ne l []
    · simp [toChunks] at hc
    · have := length_pos_iff.2 hl
      rw [toChunks_of_ne_nil hn hl] at hc
      rcases mem_cons.1 hc with rfl | hc
      · simp only [length_take]
        omega
      · exact ih _ (by simp; omega) hc rfl

/-- For `0 < n`, there are `⌈l.length / n⌉` chunks. -/
theorem length_toChunks {n : ℕ} (hn : 0 < n) (l : List α) :
    (l.toChunks n).length = (l.length + n - 1) / n := by
  induction h : l.length using Nat.strong_induction_on generalizing l with
  | _ m ih =>
    obtain rfl | hl := eq_or_ne l []
    · simp [toChunks, ← h, Nat.div_eq_of_lt (show n - 1 < n by omega)]
    · have hm : 0 < m := h ▸ length_pos_iff.2 hl
      rw [toChunks_of_ne_nil hn hl, length_cons, ih (m - n) (by omega) _ (by simp [h])]
      rcases le_or_gt m n with hmn | hmn
      · rw [Nat.sub_eq_zero_of_le hmn, Nat.zero_add, Nat.div_eq_of_lt (by omega)]
        exact (Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)).symm
      · rw [show m + n - 1 = (m - n + n - 1) + n * 1 by omega, Nat.add_mul_div_left _ _ hn]

/-- For `0 < n`, every chunk except the last has exactly `n` elements. -/
theorem length_of_mem_dropLast_toChunks {n : ℕ} (hn : 0 < n) {l c : List α}
    (hc : c ∈ (l.toChunks n).dropLast) : c.length = n := by
  induction h : l.length using Nat.strong_induction_on generalizing l with
  | _ m ih =>
    obtain rfl | hl := eq_or_ne l []
    · simp [toChunks] at hc
    · rw [toChunks_of_ne_nil hn hl] at hc
      obtain hd | hd := eq_or_ne (l.drop n) []
      · simp [hd, toChunks] at hc
      · rw [dropLast_cons_of_ne_nil (by simp [toChunks_of_ne_nil hn hd])] at hc
        rcases mem_cons.1 hc with rfl | hc
        · have : n < l.length := by simpa using hd
          simp; omega
        · exact ih _ (by have := length_pos_iff.2 hl; simp; omega) hc rfl

/-- For `0 < n`, dropping `j` chunks drops `j * n` elements. -/
theorem drop_toChunks {n : ℕ} (hn : 0 < n) (j : ℕ) (l : List α) :
    (l.toChunks n).drop j = (l.drop (j * n)).toChunks n := by
  induction j generalizing l with
  | zero => simp
  | succ j ih =>
    obtain rfl | hl := eq_or_ne l []
    · simp [toChunks]
    · rw [toChunks_of_ne_nil hn hl, drop_succ_cons, ih, drop_drop, Nat.succ_mul, Nat.add_comm]

/-- For `0 < n`, there are at most as many chunks as elements. -/
theorem length_toChunks_le {n : ℕ} (hn : 0 < n) (l : List α) :
    (l.toChunks n).length ≤ l.length := by
  rw [length_toChunks hn]
  generalize l.length = L
  rcases L with _ | L
  · rw [Nat.zero_add, Nat.div_eq_of_lt (by omega)]
  · apply Nat.div_le_of_le_mul
    have := Nat.le_mul_of_pos_left L hn
    rw [Nat.mul_succ]
    omega

/-- For `0 < n`, chunk `j` holds the `n` elements from position `j * n`, or fewer at the end. -/
theorem getElem_toChunks {n : ℕ} (hn : 0 < n) {l : List α} {j : ℕ}
    (hj : j < (l.toChunks n).length) : (l.toChunks n)[j] = (l.drop (j * n)).take n := by
  have hd : l.drop (j * n) ≠ [] := by
    intro h
    have := congrArg (·.length) (drop_toChunks hn j l)
    have hnil : ([] : List α).toChunks n = [] := by simp [toChunks]
    simp only [h, hnil, length_drop, length_nil] at this
    omega
  have := congrArg (·.head?) (drop_toChunks hn j l)
  simp only [head?_drop, toChunks_of_ne_nil hn hd, head?_cons, getElem?_eq_getElem hj,
    Option.some.injEq] at this
  exact this

end Cslib.ForMathlib.List
