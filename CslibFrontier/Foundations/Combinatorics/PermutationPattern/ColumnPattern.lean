/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Hom.Basic
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.NatLog
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Ring

/-!
# Rectangular extremal bounds for single-entry-per-column patterns

A *column pattern* `p : Fin a → Fin h` assigns one required row index to each of `a` pattern
columns. Repeated row values are allowed, and rows outside `Set.range p` remain part of every
containment witness, so restricting host rows never silently discards empty pattern rows.

Splitting the columns of a dyadic-width host matrix `M : α → Finset (Fin (2 ^ j))` in half and
partitioning the ambient row set `R : Finset α` into left-only, right-only, and crossing rows
yields an explicit rectangular weight bound `O_{h,a}(|R| + c (log₂ c + 1) ^ (a - 1))` whose
coefficient on `|R|` is independent of the host width `c`. The degenerate case `a = 0` holds
unconditionally as well, since avoiding an empty-column pattern forces `|R| < h`.

## Main definitions

* `Cslib.PermutationPattern.ContainsColumnPattern`,
  `Cslib.PermutationPattern.AvoidsColumnPattern`: row-indexed binary matrix containment and
  avoidance relative to an explicit ambient row set `R : Finset α`.
* `Cslib.PermutationPattern.columnMatrixWeight`: total number of entries of `M` across `R`.
* `Cslib.PermutationPattern.columnPatternRectangularConstant`: explicit rectangular bound
  coefficient `4 ^ a * (h + 1)`.

## Main results

* `Cslib.PermutationPattern.containsColumnPattern_mono`: monotonicity of column-pattern
  containment in the ambient row set and row supports.
* `Cslib.PermutationPattern.containsColumnPattern_image_iff`: ordered column embeddings preserve
  and reflect column-pattern containment.
* `Cslib.PermutationPattern.columnMatrixWeight_le_rectangular`: unified rectangular weight bound
  for all `a : ℕ`.
-/

public section

namespace Cslib.PermutationPattern

/-! ### Row-indexed column patterns -/

/-- Row-indexed containment of `p : Fin a → Fin h` in `M : α → Finset (Fin c)` over ambient row
set `R : Finset α`, including any empty pattern rows in `Fin h`. -/
@[expose] def ContainsColumnPattern {α : Type*} [Preorder α] {h a c : ℕ}
    (p : Fin a → Fin h) (R : Finset α) (M : α → Finset (Fin c)) : Prop :=
  ∃ (rows : Fin h → α) (cols : Fin a → Fin c),
    StrictMono rows ∧ StrictMono cols ∧ (∀ i, rows i ∈ R) ∧
      ∀ i, cols i ∈ M (rows (p i))

/-- Avoidance of `p : Fin a → Fin h` in `M` over ambient row set `R`. -/
@[expose] def AvoidsColumnPattern {α : Type*} [Preorder α] {h a c : ℕ}
    (p : Fin a → Fin h) (R : Finset α) (M : α → Finset (Fin c)) : Prop :=
  ¬ ContainsColumnPattern p R M

/-- Total number of `1`-entries of `M` across the rows in `R`. -/
@[expose] def columnMatrixWeight {α : Type*} {c : ℕ}
    (R : Finset α) (M : α → Finset (Fin c)) : ℕ :=
  ∑ u ∈ R, (M u).card

/-- Column-pattern containment is monotone in both the ambient row set and row supports. -/
theorem containsColumnPattern_mono {α : Type*} [Preorder α] {h a c : ℕ}
    {p : Fin a → Fin h} {R T : Finset α} {M N : α → Finset (Fin c)}
    (hRT : R ⊆ T) (hMN : ∀ u ∈ R, M u ⊆ N u)
    (hp : ContainsColumnPattern p R M) : ContainsColumnPattern p T N := by
  obtain ⟨rows, cols, hr, hc, hrest⟩ := hp
  exact ⟨rows, cols, hr, hc, fun i => hRT (hrest.1 i), fun i => hMN _ (hrest.1 _) (hrest.2 i)⟩

/-- Restricting the ambient row set preserves column-pattern avoidance. -/
private theorem avoidsColumnPattern_restrict_rows {α : Type*} [Preorder α] {h a c : ℕ}
    {p : Fin a → Fin h} {R T : Finset α} {M : α → Finset (Fin c)}
    (hTR : T ⊆ R) (hp : AvoidsColumnPattern p R M) : AvoidsColumnPattern p T M :=
  fun h => hp (containsColumnPattern_mono hTR (fun _ _ => Finset.Subset.refl _) h)

/-- Ordered column embeddings preserve and reflect column-pattern containment. -/
theorem containsColumnPattern_image_iff {α : Type*} [Preorder α] {h a c d : ℕ}
    (p : Fin a → Fin h) (R : Finset α) (M : α → Finset (Fin c)) (f : Fin c ↪o Fin d) :
    ContainsColumnPattern p R (fun u => (M u).image f) ↔ ContainsColumnPattern p R M := by
  refine ⟨?_, fun ⟨rows, cols, hr, hc, hrest⟩ => ⟨rows, f ∘ cols, hr, f.strictMono.comp hc,
    hrest.1, fun i => Finset.mem_image_of_mem f (hrest.2 i)⟩⟩
  rintro ⟨rows, cols, hr, hc, hrest⟩
  choose col hcol hmap using fun i => Finset.mem_image.mp (hrest.2 i)
  refine ⟨rows, col, hr, fun i j hij => f.lt_iff_lt.mp ?_, hrest.1, hcol⟩
  simpa only [hmap] using hc hij

/-- Injective column embeddings preserve `columnMatrixWeight`. -/
theorem columnMatrixWeight_image {α : Type*} {c d : ℕ}
    (R : Finset α) (M : α → Finset (Fin c)) (f : Fin c ↪ Fin d) :
    columnMatrixWeight R (fun u => (M u).image f) = columnMatrixWeight R M :=
  Finset.sum_congr rfl fun _ _ => Finset.card_image_of_injective _ f.injective

/-- Trivial area upper bound `columnMatrixWeight R M ≤ R.card * c`. -/
theorem columnMatrixWeight_le_rows_mul_columns {α : Type*} {c : ℕ}
    (R : Finset α) (M : α → Finset (Fin c)) :
    columnMatrixWeight R M ≤ R.card * c :=
  (Finset.sum_le_sum fun u _ => (Finset.card_le_univ (M u)).trans_eq (Fintype.card_fin c)).trans_eq
    (by simp)

/-! ### Private dyadic half-splitting helpers -/

private theorem nonempty_rows_lt_of_avoids_single_column {α : Type*} [LinearOrder α]
    {h c : ℕ} (p : Fin 1 → Fin h) (R : Finset α) (M : α → Finset (Fin c))
    (havoid : AvoidsColumnPattern p R M) :
    (R.filter fun u => (M u).Nonempty).card < h := by
  by_contra hnot
  obtain ⟨T, hTR, hT⟩ := Finset.exists_subset_card_eq (le_of_not_gt hnot)
  obtain ⟨x, hx⟩ := (Finset.mem_filter.mp (hTR (T.orderEmbOfFin_mem hT (p 0)))).2
  exact havoid ⟨T.orderEmbOfFin hT, fun _ => x, (T.orderEmbOfFin hT).strictMono,
    fun i j hij => by omega,
    fun i => (Finset.mem_filter.mp (hTR (T.orderEmbOfFin_mem hT i))).1,
    fun i => by simpa only [Subsingleton.elim i 0] using hx⟩

private theorem columnMatrixWeight_le_of_avoids_single_column {α : Type*} [LinearOrder α]
    {h c : ℕ} (p : Fin 1 → Fin h) (R : Finset α) (M : α → Finset (Fin c))
    (havoid : AvoidsColumnPattern p R M) :
    columnMatrixWeight R M ≤ (h - 1) * c := by
  have heq : columnMatrixWeight R M =
      columnMatrixWeight (R.filter fun u => (M u).Nonempty) M :=
    (Finset.sum_filter_of_ne fun _ _ h => Finset.card_pos.mp (Nat.pos_of_ne_zero h)).symm
  have hactive := nonempty_rows_lt_of_avoids_single_column p R M havoid
  exact heq.trans_le <| (columnMatrixWeight_le_rows_mul_columns _ _).trans
    (Nat.mul_le_mul_right c (by omega))

private def columnLeft {α : Type*} {c : ℕ} (M : α → Finset (Fin (c + c)))
    (u : α) : Finset (Fin c) :=
  Finset.univ.filter fun x => Fin.castAdd c x ∈ M u

private def columnRight {α : Type*} {c : ℕ} (M : α → Finset (Fin (c + c)))
    (u : α) : Finset (Fin c) :=
  Finset.univ.filter fun x => Fin.natAdd c x ∈ M u

private theorem mem_columnLeft {α : Type*} {c : ℕ} {M : α → Finset (Fin (c + c))}
    {u : α} {x : Fin c} : x ∈ columnLeft M u ↔ Fin.castAdd c x ∈ M u := by
  simp [columnLeft]

private theorem mem_columnRight {α : Type*} {c : ℕ} {M : α → Finset (Fin (c + c))}
    {u : α} {x : Fin c} : x ∈ columnRight M u ↔ Fin.natAdd c x ∈ M u := by
  simp [columnRight]

private def columnLocalLeft {α : Type*} {c : ℕ}
    (R : Finset α) (M : α → Finset (Fin (c + c))) : Finset α :=
  R.filter fun u => columnRight M u = ∅

private def columnLocalRight {α : Type*} {c : ℕ}
    (R : Finset α) (M : α → Finset (Fin (c + c))) : Finset α :=
  R.filter fun u => (columnRight M u).Nonempty ∧ columnLeft M u = ∅

private def columnGlobalRows {α : Type*} {c : ℕ}
    (R : Finset α) (M : α → Finset (Fin (c + c))) : Finset α :=
  R.filter fun u => (columnLeft M u).Nonempty ∧ (columnRight M u).Nonempty

private theorem card_columnLeft_add_card_columnRight {α : Type*} {c : ℕ}
    (M : α → Finset (Fin (c + c))) (u : α) :
    (columnLeft M u).card + (columnRight M u).card = (M u).card := by
  rw [← Finset.card_filter_add_card_filter_not (s := M u) (p := fun x => x.val < c)]
  congr 1
  · refine Finset.card_bij (fun y _ => Fin.castAdd c y)
      (fun y hy => Finset.mem_filter.mpr ⟨mem_columnLeft.mp hy, by fin_index⟩)
      (fun _ _ _ _ h => (Fin.strictMono_castAdd c).injective h) fun x hx => ?_
    obtain ⟨hM, hlt⟩ := Finset.mem_filter.mp hx
    exact ⟨⟨x.val, hlt⟩, mem_columnLeft.mpr hM, Fin.ext rfl⟩
  · refine Finset.card_bij (fun y _ => Fin.natAdd c y)
      (fun y hy => Finset.mem_filter.mpr ⟨mem_columnRight.mp hy, by fin_index⟩)
      (fun _ _ _ _ h => (Fin.strictMono_natAdd c).injective h) fun x hx => ?_
    obtain ⟨hM, hge⟩ := Finset.mem_filter.mp hx
    have hsub : Fin.natAdd c ⟨x.val - c, by omega⟩ = x := by
      ext
      dsimp only [Fin.val_natAdd]
      omega
    exact ⟨⟨x.val - c, by omega⟩, mem_columnRight.mpr (hsub.symm ▸ hM), hsub⟩

private theorem column_row_partition_card {α : Type*} {c : ℕ}
    (R : Finset α) (M : α → Finset (Fin (c + c))) :
    (columnLocalLeft R M).card + (columnLocalRight R M).card +
      (columnGlobalRows R M).card = R.card := by
  simp only [Finset.card_eq_sum_ones, columnLocalLeft, columnLocalRight,
    columnGlobalRows, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hr : columnRight M u = ∅ <;> by_cases hl : columnLeft M u = ∅ <;>
    simp [hr, hl, ← Finset.ne_empty_iff_nonempty]

private theorem columnMatrixWeight_partition {α : Type*} {c : ℕ}
    (R : Finset α) (M : α → Finset (Fin (c + c))) :
    columnMatrixWeight R M =
      columnMatrixWeight (columnLocalLeft R M) (columnLeft M) +
      columnMatrixWeight (columnLocalRight R M) (columnRight M) +
      columnMatrixWeight (columnGlobalRows R M) (columnLeft M) +
      columnMatrixWeight (columnGlobalRows R M) (columnRight M) := by
  simp only [columnMatrixWeight, columnLocalLeft, columnLocalRight,
    columnGlobalRows, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← card_columnLeft_add_card_columnRight M u]
  by_cases hr : columnRight M u = ∅ <;> by_cases hl : columnLeft M u = ∅ <;>
    simp [hr, hl, ← Finset.ne_empty_iff_nonempty]

private theorem avoidsColumnPattern_dropLast_on_global {α : Type*} [Preorder α]
    {h a c : ℕ} (p : Fin (a + 1) → Fin h) (R : Finset α)
    (M : α → Finset (Fin (c + c))) (havoid : AvoidsColumnPattern p R M) :
    AvoidsColumnPattern (fun i => p i.castSucc) (columnGlobalRows R M) (columnLeft M) := by
  rintro ⟨rows, cols, hr, hc, hrest⟩
  obtain ⟨x, hx⟩ := (Finset.mem_filter.mp (hrest.1 (p (Fin.last a)))).2.2
  refine havoid ⟨rows, Fin.snoc (fun i => Fin.castAdd c (cols i)) (Fin.natAdd c x),
    hr, ?_, fun i => (Finset.mem_filter.mp (hrest.1 i)).1,
    Fin.lastCases (by simpa only [Fin.snoc_last] using mem_columnRight.mp hx)
      (fun i' => by simpa only [Fin.snoc_castSucc] using mem_columnLeft.mp (hrest.2 i'))⟩
  refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
  rw [Fin.snoc_castSucc]
  refine Fin.lastCases (fun _ => ?_) (fun j h => ?_) i.succ i.castSucc_lt_succ
  · rw [Fin.snoc_last]
    fin_index
  · rw [Fin.snoc_castSucc]
    exact Fin.strictMono_castAdd c (hc (Fin.castSucc_lt_castSucc_iff.mp h))

private theorem avoidsColumnPattern_dropFirst_on_global {α : Type*} [Preorder α]
    {h a c : ℕ} (p : Fin (a + 1) → Fin h) (R : Finset α)
    (M : α → Finset (Fin (c + c))) (havoid : AvoidsColumnPattern p R M) :
    AvoidsColumnPattern (fun i => p i.succ) (columnGlobalRows R M) (columnRight M) := by
  rintro ⟨rows, cols, hr, hc, hrest⟩
  obtain ⟨x, hx⟩ := (Finset.mem_filter.mp (hrest.1 (p 0))).2.1
  refine havoid ⟨rows, Fin.cons (Fin.castAdd c x) (fun i => Fin.natAdd c (cols i)),
    hr, ?_, fun i => (Finset.mem_filter.mp (hrest.1 i)).1,
    Fin.cases (by simpa only [Fin.cons_zero] using mem_columnLeft.mp hx)
      (fun i' => by simpa only [Fin.cons_succ] using mem_columnRight.mp (hrest.2 i'))⟩
  refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
  rw [Fin.cons_succ]
  refine Fin.cases (fun _ => ?_) (fun j h => ?_) i.castSucc i.castSucc_lt_succ
  · rw [Fin.cons_zero]
    fin_index
  · rw [Fin.cons_succ]
    exact Fin.strictMono_natAdd c (hc (Fin.succ_lt_succ_iff.mp h))

private def columnDyadicWidth : ℕ → ℕ
  | 0 => 1
  | j + 1 => columnDyadicWidth j + columnDyadicWidth j

private theorem columnDyadicWidth_eq_two_pow (j : ℕ) : columnDyadicWidth j = 2 ^ j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [columnDyadicWidth, ih, pow_succ, Nat.mul_two]

/-! ### Explicit constants and rectangular bounds -/

/-- Explicit dyadic-width coefficient uniform over all column patterns `Fin a → Fin h`. -/
private def columnPatternConstant (h a : ℕ) : ℕ := 2 ^ a * (h + 1)

/-- Explicit rectangular-bound coefficient after padding an arbitrary width to a power of two. -/
@[expose] def columnPatternRectangularConstant (h a : ℕ) : ℕ := 4 ^ a * (h + 1)

private theorem columnMatrixWeight_le_dyadic_step {α : Type*}
    {h a j : ℕ} {R : Finset α}
    {M : α → Finset (Fin (columnDyadicWidth (j + 1)))}
    (hLL : columnMatrixWeight (columnLocalLeft R M) (columnLeft M) ≤
      columnPatternConstant h (a + 2) *
        ((columnLocalLeft R M).card + columnDyadicWidth j * (j + 1) ^ (a + 1)))
    (hQR : columnMatrixWeight (columnLocalRight R M) (columnRight M) ≤
      columnPatternConstant h (a + 2) *
        ((columnLocalRight R M).card + columnDyadicWidth j * (j + 1) ^ (a + 1)))
    (hGL : columnMatrixWeight (columnGlobalRows R M) (columnLeft M) ≤
      columnPatternConstant h (a + 1) *
        ((columnGlobalRows R M).card + columnDyadicWidth j * (j + 1) ^ a))
    (hGR : columnMatrixWeight (columnGlobalRows R M) (columnRight M) ≤
      columnPatternConstant h (a + 1) *
        ((columnGlobalRows R M).card + columnDyadicWidth j * (j + 1) ^ a)) :
    columnMatrixWeight R M ≤
      columnPatternConstant h (a + 2) *
        (R.card + columnDyadicWidth (j + 1) * (j + 2) ^ (a + 1)) := by
  have hcoef : columnPatternConstant h (a + 2) = 2 * columnPatternConstant h (a + 1) := by
    simp only [columnPatternConstant, pow_succ]
    ring
  have hpoly : (j + 1) ^ (a + 1) + (j + 1) ^ a ≤ (j + 2) ^ (a + 1) := calc
    _ = (j + 2) * (j + 1) ^ a := by ring
    _ ≤ (j + 2) * (j + 2) ^ a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) a)
    _ = (j + 2) ^ (a + 1) := by ring
  have hsum : columnMatrixWeight R M ≤ columnPatternConstant h (a + 2) *
      (R.card + (columnDyadicWidth j + columnDyadicWidth j) *
        ((j + 1) ^ (a + 1) + (j + 1) ^ a)) := by
    have hcomb := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hLL hQR) hGL) hGR
    rw [← columnMatrixWeight_partition R M] at hcomb
    rw [← column_row_partition_card R M]
    rw [hcoef] at hcomb ⊢
    exact hcomb.trans <| (Nat.le_add_right _
      (2 * columnPatternConstant h (a + 1) * columnDyadicWidth j * (j + 1) ^ a)).trans_eq (by ring)
  exact hsum.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hpoly) _))

private theorem columnMatrixWeight_le_dyadic {α : Type*} [LinearOrder α] (h a : ℕ) :
    ∀ (j : ℕ) (p : Fin (a + 1) → Fin h) (R : Finset α)
      (M : α → Finset (Fin (columnDyadicWidth j))),
      AvoidsColumnPattern p R M →
        columnMatrixWeight R M ≤ columnPatternConstant h (a + 1) *
          (R.card + columnDyadicWidth j * (j + 1) ^ a) := by
  induction a with
  | zero =>
    intro j p R M havoid
    have hcoef : h - 1 ≤ columnPatternConstant h 1 := by
      simp only [columnPatternConstant, pow_one]
      omega
    simpa only [Nat.pow_zero, Nat.mul_one] using
      (columnMatrixWeight_le_of_avoids_single_column p R M havoid).trans <|
        (Nat.mul_le_mul_right _ hcoef).trans <|
          Nat.mul_le_mul_left _ (Nat.le_add_left _ R.card)
  | succ a iha =>
    intro j
    induction j with
    | zero =>
      intro p R M _
      have hpos : 1 ≤ columnPatternConstant h (a + 2) :=
        Nat.mul_pos (pow_pos (by decide) _) (by omega)
      simpa only [columnDyadicWidth, Nat.mul_one, Nat.zero_add, one_pow] using
        (columnMatrixWeight_le_rows_mul_columns R M).trans <|
          (Nat.le_add_right _ 1).trans (Nat.le_mul_of_pos_left _ hpos)
    | succ j ihj =>
      intro p R M havoid
      have hleft : AvoidsColumnPattern p R (columnLeft M) := fun ⟨rows, cols, hr, hc, hrest⟩ =>
        havoid ⟨rows, fun i => Fin.castAdd _ (cols i), hr, (Fin.strictMono_castAdd _).comp hc,
          hrest.1, fun i => mem_columnLeft.mp (hrest.2 i)⟩
      have hright : AvoidsColumnPattern p R (columnRight M) := fun ⟨rows, cols, hr, hc, hrest⟩ =>
        havoid ⟨rows, fun i => Fin.natAdd _ (cols i), hr, (Fin.strictMono_natAdd _).comp hc,
          hrest.1, fun i => mem_columnRight.mp (hrest.2 i)⟩
      exact columnMatrixWeight_le_dyadic_step
        (ihj p _ _ (avoidsColumnPattern_restrict_rows (Finset.filter_subset _ _) hleft))
        (ihj p _ _ (avoidsColumnPattern_restrict_rows (Finset.filter_subset _ _) hright))
        (iha j _ _ _ (avoidsColumnPattern_dropLast_on_global p R M havoid))
        (iha j _ _ _ (avoidsColumnPattern_dropFirst_on_global p R M havoid))

/-- Rectangular linear-plus-polylogarithmic bound for any `(a + 1)`-column pattern `p`. The
coefficient of `R.card` is independent of the host width `c`. -/
private theorem columnMatrixWeight_le_linear_log {α : Type*} [LinearOrder α]
    (h a : ℕ) (p : Fin (a + 1) → Fin h) (R : Finset α)
    {c : ℕ} (M : α → Finset (Fin c)) (havoid : AvoidsColumnPattern p R M) :
    columnMatrixWeight R M ≤ columnPatternRectangularConstant h (a + 1) *
      (R.card + c * (Nat.log2 c + 1) ^ a) := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · have := columnMatrixWeight_le_rows_mul_columns R M
    omega
  · let j := Nat.log2 c + 1
    have hpad : c ≤ columnDyadicWidth j := by
      rw [columnDyadicWidth_eq_two_pow]
      dsimp only [j]
      nat_log
    have hwidth : columnDyadicWidth j ≤ 2 * c := by
      rw [columnDyadicWidth_eq_two_pow]
      dsimp only [j]
      nat_log
    let f : Fin c ↪o Fin (columnDyadicWidth j) := Fin.castLEOrderEmb hpad
    have hP : columnMatrixWeight R M ≤ columnPatternConstant h (a + 1) *
        (R.card + columnDyadicWidth j * (j + 1) ^ a) :=
      (columnMatrixWeight_image R M f.toEmbedding).symm.trans_le <|
        columnMatrixWeight_le_dyadic h a j p R (fun u => (M u).image f)
          (fun hP => havoid ((containsColumnPattern_image_iff p R M f).mp hP))
    have hpoly : (j + 1) ^ a ≤ 2 ^ a * (Nat.log2 c + 1) ^ a := by
      simpa only [mul_pow] using Nat.pow_le_pow_left (show j + 1 ≤ 2 * (Nat.log2 c + 1) by omega) a
    have herror : columnDyadicWidth j * (j + 1) ^ a ≤
        2 ^ (a + 1) * (c * (Nat.log2 c + 1) ^ a) := by
      calc columnDyadicWidth j * (j + 1) ^ a
          ≤ (2 * c) * (2 ^ a * (Nat.log2 c + 1) ^ a) := Nat.mul_le_mul hwidth hpoly
        _ = _ := by
          rw [pow_succ]
          ring
    have hR : R.card ≤ 2 ^ (a + 1) * R.card :=
      Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by decide))
    have hmul : columnPatternConstant h (a + 1) * 2 ^ (a + 1) =
        columnPatternRectangularConstant h (a + 1) := by
      simp only [columnPatternRectangularConstant, columnPatternConstant]
      rw [show (4 : ℕ) = 2 * 2 by rfl, mul_pow]
      ring
    calc columnMatrixWeight R M
        ≤ columnPatternConstant h (a + 1) *
            (2 ^ (a + 1) * R.card + 2 ^ (a + 1) * (c * (Nat.log2 c + 1) ^ a)) :=
          hP.trans (Nat.mul_le_mul_left _ (Nat.add_le_add hR herror))
      _ = _ := by
        rw [← mul_add, ← mul_assoc, hmul]

/-- Rectangular weight bound for any `a`-column, `h`-row pattern `p` (including `a = 0`, where
avoidance forces `R.card < h`, and `a - 1` denotes truncated `ℕ` subtraction so `0 - 1 = 0`
when `a = 0`). -/
theorem columnMatrixWeight_le_rectangular {α : Type*} [LinearOrder α]
    {h a c : ℕ} (p : Fin a → Fin h) (R : Finset α)
    (M : α → Finset (Fin c)) (havoid : AvoidsColumnPattern p R M) :
    columnMatrixWeight R M ≤ columnPatternRectangularConstant h a *
      (R.card + c * (Nat.log2 c + 1) ^ (a - 1)) := by
  cases a with
  | zero =>
    have hlt : R.card < h := by
      by_contra hnot
      obtain ⟨T, hTR, hT⟩ := Finset.exists_subset_card_eq (le_of_not_gt hnot)
      exact havoid ⟨T.orderEmbOfFin hT, Fin.elim0, (T.orderEmbOfFin hT).strictMono,
        fun i => i.elim0, fun i => hTR (T.orderEmbOfFin_mem hT i), fun i => i.elim0⟩
    simp only [columnPatternRectangularConstant, Nat.zero_sub, pow_zero, one_mul, Nat.mul_one]
    exact (columnMatrixWeight_le_rows_mul_columns R M).trans <|
      (Nat.mul_le_mul_right c (by omega)).trans (Nat.mul_le_mul_left _ (Nat.le_add_left c R.card))
  | succ b =>
    simpa only [Nat.add_sub_cancel] using columnMatrixWeight_le_linear_log h b p R M havoid

end Cslib.PermutationPattern
