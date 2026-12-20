/-
Copyright (c) 2026 Jiahao Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiahao Zhang
-/

module
-- upstream: candidate (Mathlib, beside `Mathlib/Combinatorics/Young/YoungDiagram.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The Durfee square of a Young diagram

The *Durfee square* of a Young diagram `μ` is the largest square of cells in its top-left corner.
Its side `Cslib.ForMathlib.YoungDiagram.durfeeSide μ` is the number of diagonal cells `(i, i)` of
`μ`. Every cell of `μ` lies in one of the first `durfeeSide` rows or one of the first `durfeeSide`
columns, so `μ` is determined by its Durfee side and the lengths of those rows and columns, and the
cells counted twice are exactly those of the square.

Conversely, `Cslib.ForMathlib.YoungDiagram.ofDurfee d r c` is the union of the first `d` rows of
lengths `r i` and the first `d` columns of lengths `c j`. When `r` and `c` are non-increasing below
`d` and at least `d` there, its Durfee side is `d` and its first `d` rows and columns have exactly
these lengths.

## Main definitions

* `Cslib.ForMathlib.YoungDiagram.durfeeSide`: the side of the Durfee square.
* `Cslib.ForMathlib.YoungDiagram.ofDurfee`: the Young diagram with given Durfee side and lengths of
  the first rows and columns.

## Main results

* `Cslib.ForMathlib.YoungDiagram.mem_iff_lt_durfeeSide`: a cell lies in `μ` exactly when it lies in
  one of the first `durfeeSide` rows or columns.
* `Cslib.ForMathlib.YoungDiagram.ext_durfeeSide`: a Young diagram is determined by its Durfee side
  and the lengths of its first `durfeeSide` rows and columns.
* `Cslib.ForMathlib.YoungDiagram.card_add_durfeeSide_mul`:
  `μ.card + d * d = ∑ i < d, (μ.rowLen i + μ.colLen i)`.
* `Cslib.ForMathlib.YoungDiagram.durfeeSide_ofDurfee`,
  `Cslib.ForMathlib.YoungDiagram.rowLen_ofDurfee`, `Cslib.ForMathlib.YoungDiagram.colLen_ofDurfee`:
  the construction has the prescribed Durfee side and lengths.
-/

public section

open Finset _root_.YoungDiagram

namespace Cslib.ForMathlib.YoungDiagram

variable {μ : YoungDiagram}

private theorem exists_notMem_diag (μ : YoungDiagram) : ∃ d, (d, d) ∉ μ :=
  ⟨μ.rowLen 0, fun h => lt_irrefl _ (mem_iff_lt_rowLen.mp (μ.up_left_mem (Nat.zero_le _) le_rfl h))⟩

/-- The side of the Durfee square of `μ`, the largest square of cells in its top-left corner:
the least `d` with `(d, d) ∉ μ`, which is also the number of diagonal cells of `μ`
(`Cslib.ForMathlib.YoungDiagram.mem_diag_iff`). -/
def durfeeSide (μ : YoungDiagram) : ℕ :=
  Nat.find (exists_notMem_diag μ)

theorem mem_diag_iff {i : ℕ} : (i, i) ∈ μ ↔ i < durfeeSide μ := by
  rw [durfeeSide, Nat.lt_find_iff]
  exact ⟨fun h j hj => not_not.mpr (μ.up_left_mem hj hj h), fun h => not_not.mp (h i le_rfl)⟩

/-- The Durfee square lies in `μ`. -/
theorem mem_of_lt_durfeeSide {i j : ℕ} (hi : i < durfeeSide μ) (hj : j < durfeeSide μ) :
    (i, j) ∈ μ :=
  μ.up_left_mem (i2 := durfeeSide μ - 1) (j2 := durfeeSide μ - 1) (by omega) (by omega)
    (mem_diag_iff.mpr (by omega))

theorem durfeeSide_le_rowLen {i : ℕ} (hi : i < durfeeSide μ) : durfeeSide μ ≤ μ.rowLen i := by
  have := mem_iff_lt_rowLen.mp (mem_of_lt_durfeeSide hi (j := durfeeSide μ - 1) (by omega))
  omega

theorem durfeeSide_le_colLen {j : ℕ} (hj : j < durfeeSide μ) : durfeeSide μ ≤ μ.colLen j := by
  have := mem_iff_lt_colLen.mp (mem_of_lt_durfeeSide (i := durfeeSide μ - 1) (by omega) hj)
  omega

/-- Every cell of `μ` lies in one of the first `durfeeSide` rows or columns. -/
theorem lt_durfeeSide_or_lt_durfeeSide {c : ℕ × ℕ} (h : c ∈ μ) :
    c.1 < durfeeSide μ ∨ c.2 < durfeeSide μ := by
  by_contra! hc
  exact lt_irrefl _ (mem_diag_iff.mp (μ.up_left_mem hc.1 hc.2 h))

theorem mem_iff_lt_durfeeSide {i j : ℕ} :
    (i, j) ∈ μ ↔ (i < durfeeSide μ ∧ j < μ.rowLen i) ∨ (j < durfeeSide μ ∧ i < μ.colLen j) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases lt_durfeeSide_or_lt_durfeeSide h with hi | hj
    · exact Or.inl ⟨hi, mem_iff_lt_rowLen.mp h⟩
    · exact Or.inr ⟨hj, mem_iff_lt_colLen.mp h⟩
  · rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · exact mem_iff_lt_rowLen.mpr h
    · exact mem_iff_lt_colLen.mpr h

/-- A Young diagram is determined by its Durfee side and the lengths of its first `durfeeSide`
rows and columns. -/
theorem ext_durfeeSide {μ ν : YoungDiagram} (hd : durfeeSide μ = durfeeSide ν)
    (hr : ∀ i < durfeeSide μ, μ.rowLen i = ν.rowLen i)
    (hc : ∀ j < durfeeSide μ, μ.colLen j = ν.colLen j) : μ = ν := by
  refine SetLike.ext fun ⟨i, j⟩ => ?_
  rw [mem_iff_lt_durfeeSide, mem_iff_lt_durfeeSide, ← hd]
  exact or_congr (and_congr_right fun hi => by rw [hr i hi])
    (and_congr_right fun hj => by rw [hc j hj])

/-- The cells whose coordinate `f c` is below `d`, counted by the value of `f c`. With `f` a
projection, the fibres are the first `d` rows or columns. -/
private theorem card_filter_lt (μ : YoungDiagram) (f : ℕ × ℕ → ℕ) (d : ℕ) :
    #{c ∈ μ.cells | f c < d} = ∑ i ∈ range d, #{c ∈ μ.cells | f c = i} := by
  rw [card_eq_sum_card_fiberwise (f := f) (t := range d)
    fun c hc => mem_range.mpr (mem_filter.mp hc).2]
  refine sum_congr rfl fun i hi => ?_
  rw [filter_filter]
  exact congrArg card (filter_congr fun c _ =>
    ⟨And.right, fun h => ⟨h ▸ mem_range.mp hi, h⟩⟩)

/-- The cells of `μ` are those of its first `d` rows and its first `d` columns, which overlap in
the `d × d` Durfee square. -/
theorem card_add_durfeeSide_mul (μ : YoungDiagram) :
    μ.card + durfeeSide μ * durfeeSide μ =
      ∑ i ∈ range (durfeeSide μ), (μ.rowLen i + μ.colLen i) := by
  set d := durfeeSide μ
  have hU : {c ∈ μ.cells | c.1 < d} ∪ {c ∈ μ.cells | c.2 < d} = μ.cells := by
    rw [← filter_or]
    exact filter_true_of_mem fun c hc => lt_durfeeSide_or_lt_durfeeSide hc
  have hI : {c ∈ μ.cells | c.1 < d} ∩ {c ∈ μ.cells | c.2 < d} = range d ×ˢ range d := by
    ext ⟨i, j⟩
    simp only [mem_inter, mem_filter, mem_product, mem_range, mem_cells]
    exact ⟨fun h => ⟨h.1.2, h.2.2⟩, fun h => ⟨⟨mem_of_lt_durfeeSide h.1 h.2, h.1⟩,
      ⟨mem_of_lt_durfeeSide h.1 h.2, h.2⟩⟩⟩
  have hr : #{c ∈ μ.cells | c.1 < d} = ∑ i ∈ range d, μ.rowLen i := by
    simpa only [rowLen_eq_card, row] using card_filter_lt μ Prod.fst d
  have hc : #{c ∈ μ.cells | c.2 < d} = ∑ j ∈ range d, μ.colLen j := by
    simpa only [colLen_eq_card, col] using card_filter_lt μ Prod.snd d
  rw [sum_add_distrib, ← hr, ← hc, ← card_union_add_card_inter, hU, hI, card_product,
    card_range]

/-- The Durfee square has at most as many cells as `μ`. -/
theorem durfeeSide_mul_self_le_card (μ : YoungDiagram) :
    durfeeSide μ * durfeeSide μ ≤ μ.card := by
  rw [← card_range (durfeeSide μ), ← card_product]
  exact card_le_card fun ⟨i, j⟩ h => by
    simp only [mem_product, mem_range] at h
    exact mem_of_lt_durfeeSide h.1 h.2

section ofDurfee

variable {d : ℕ} {r c : ℕ → ℕ}

private theorem lowerSet_ofDurfee (hr : AntitoneOn r (Set.Iio d))
    (hc : AntitoneOn c (Set.Iio d)) :
    IsLowerSet {x : ℕ × ℕ | (x.1 < d ∧ x.2 < r x.1) ∨ (x.2 < d ∧ x.1 < c x.2)} := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ ⟨hi, hj⟩ (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact Or.inl ⟨hi.trans_lt h1, hj.trans_lt (h2.trans_le (hr (hi.trans_lt h1) h1 hi))⟩
  · exact Or.inr ⟨hj.trans_lt h1, hi.trans_lt (h2.trans_le (hc (hj.trans_lt h1) h1 hj))⟩

/-- The Young diagram made of `d` rows of lengths `r 0, …, r (d - 1)` and `d` columns of lengths
`c 0, …, c (d - 1)`, for `r` and `c` non-increasing below `d`. When `r` and `c` are at least `d`
below `d`, this is the diagram with Durfee side `d` and these row and column lengths
(`Cslib.ForMathlib.YoungDiagram.durfeeSide_ofDurfee`,
`Cslib.ForMathlib.YoungDiagram.rowLen_ofDurfee`,
`Cslib.ForMathlib.YoungDiagram.colLen_ofDurfee`). -/
def ofDurfee (d : ℕ) (r c : ℕ → ℕ) (hr : AntitoneOn r (Set.Iio d))
    (hc : AntitoneOn c (Set.Iio d)) : YoungDiagram where
  cells := {x ∈ range d ×ˢ range (r 0) | x.2 < r x.1} ∪ {x ∈ range (c 0) ×ˢ range d | x.1 < c x.2}
  isLowerSet := by
    convert lowerSet_ofDurfee hr hc using 1
    ext ⟨i, j⟩
    simp only [coe_union, coe_filter, mem_product, mem_range, Set.mem_union, Set.mem_ofPred_eq]
    refine or_congr ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
      ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨?_, h.1⟩, h.2⟩⟩
    · rcases Nat.eq_zero_or_pos i with rfl | hi0
      · exact h.2
      · exact h.2.trans_le (hr (by simp; omega) (by simpa using h.1) (Nat.zero_le i))
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · exact h.2
      · exact h.2.trans_le (hc (by simp; omega) (by simpa using h.1) (Nat.zero_le j))

variable {hr : AntitoneOn r (Set.Iio d)} {hc : AntitoneOn c (Set.Iio d)}

theorem mem_ofDurfee {i j : ℕ} :
    (i, j) ∈ ofDurfee d r c hr hc ↔ (i < d ∧ j < r i) ∨ (j < d ∧ i < c j) := by
  change (i, j) ∈ (ofDurfee d r c hr hc).cells ↔ _
  simp only [ofDurfee, mem_union, mem_filter, mem_product, mem_range]
  refine or_congr ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
    ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨?_, h.1⟩, h.2⟩⟩
  · exact h.2.trans_le (hr (by simp; omega) (by simpa using h.1) (Nat.zero_le i))
  · exact h.2.trans_le (hc (by simp; omega) (by simpa using h.1) (Nat.zero_le j))

theorem durfeeSide_ofDurfee (hrd : ∀ i < d, d ≤ r i) : durfeeSide (ofDurfee d r c hr hc) = d :=
  eq_of_forall_lt_iff fun i => by
    rw [← mem_diag_iff, mem_ofDurfee]
    exact ⟨fun h => h.elim And.left And.left, fun h => Or.inl ⟨h, h.trans_le (hrd i h)⟩⟩

theorem rowLen_ofDurfee {i : ℕ} (hi : i < d) (hrd : d ≤ r i) :
    (ofDurfee d r c hr hc).rowLen i = r i :=
  eq_of_forall_lt_iff fun j => by
    rw [← mem_iff_lt_rowLen, mem_ofDurfee]
    exact ⟨fun h => h.elim And.right fun h => h.1.trans_le hrd, fun h => Or.inl ⟨hi, h⟩⟩

theorem colLen_ofDurfee {j : ℕ} (hj : j < d) (hcd : d ≤ c j) :
    (ofDurfee d r c hr hc).colLen j = c j :=
  eq_of_forall_lt_iff fun i => by
    rw [← mem_iff_lt_colLen, mem_ofDurfee]
    exact ⟨fun h => h.elim (fun h => h.1.trans_le hcd) And.right, fun h => Or.inr ⟨hj, h⟩⟩

end ofDurfee

end Cslib.ForMathlib.YoungDiagram
