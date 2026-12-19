/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.YoungTableaux.Basic
public import Mathlib.Combinatorics.Young.SemistandardTableau
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import Mathlib.GroupTheory.Perm.Sign

/-!
# Bender–Knuth Involution and `S_m`-Symmetry of Schur Polynomials

Develops E. A. Bender and D. E. Knuth's (1972) computable adjacent-letter involution directly on
Mathlib's `SemistandardYoungTableau lam`, swapping the multiplicities of `r` and `r + 1` in each
row's maximal contiguous block of unpaired `{r, r + 1}` entries while fixing every vertically paired
`(r, r + 1)` column and every entry outside `{r, r + 1}`.

## Main definitions

* `benderKnuthSwap`: computable adjacent-letter involution on `SemistandardYoungTableau lam`.

## Main results

* `benderKnuthSwap_involutive`: `benderKnuthSwap r` is an involution.
* `benderKnuthSwap_count`: exact multiplicity swap exchanging `r` and `r + 1`.
* `benderKnuthSwap_lt`: preservation of entry bounds `< m` whenever `r + 1 < m`.
* `benderKnuthSwap_entry_of_ne`: invariance of entries outside `{r, r + 1}`.
* `benderKnuthSwap_paired_fixed`: invariance of vertically paired `(r, r + 1)` columns.
* `benderKnuthSwap_row_free_count`: row-wise swap of unpaired `r` and `r + 1` counts.
* `isSymmetric_schurPoly`: `S_m`-symmetry of `YoungTableaux.schurPoly` over every commutative ring.
-/

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.PieriAndKostkaSchurBasis

open scoped BigOperators
open YoungTableaux

universe u

/-! ### Private Bender–Knuth row-block combinatorics on `SemistandardYoungTableau` -/

section BenderKnuthPrivate

private def bkFreeACols {lam : YoungDiagram} (r : ℕ) (T : SemistandardYoungTableau lam) (i : ℕ) :
    Finset ℕ :=
  (Finset.range (lam.rowLen i)).filter fun j =>
    T i j = r ∧ ¬ ((i + 1, j) ∈ lam.cells ∧ T (i + 1) j = r + 1)

private def bkFreeBCols {lam : YoungDiagram} (r : ℕ) (T : SemistandardYoungTableau lam) (i : ℕ) :
    Finset ℕ :=
  (Finset.range (lam.rowLen i)).filter fun j =>
    T i j = r + 1 ∧ ¬ (0 < i ∧ T (i - 1) j = r)

private def bkFreeCols {lam : YoungDiagram} (r : ℕ) (T : SemistandardYoungTableau lam) (i : ℕ) :
    Finset ℕ :=
  bkFreeACols r T i ∪ bkFreeBCols r T i

private theorem mem_bkFreeACols {lam : YoungDiagram} (r : ℕ) (T : SemistandardYoungTableau lam)
    (i j : ℕ) :
    j ∈ bkFreeACols r T i ↔
      (i, j) ∈ lam ∧ T i j = r ∧ ¬ ((i + 1, j) ∈ lam ∧ T (i + 1) j = r + 1) := by
  simp only [bkFreeACols, Finset.mem_filter, Finset.mem_range, ← YoungDiagram.mem_iff_lt_rowLen,
    YoungDiagram.mem_cells]

private theorem mem_bkFreeBCols {lam : YoungDiagram} (r : ℕ) (T : SemistandardYoungTableau lam)
    (i j : ℕ) :
    j ∈ bkFreeBCols r T i ↔
      (i, j) ∈ lam ∧ T i j = r + 1 ∧ ¬ (0 < i ∧ T (i - 1) j = r) := by
  simp only [bkFreeBCols, Finset.mem_filter, Finset.mem_range, ← YoungDiagram.mem_iff_lt_rowLen]

private theorem mem_bkFreeCols {lam : YoungDiagram} (r : ℕ) (T : SemistandardYoungTableau lam)
    (i j : ℕ) :
    j ∈ bkFreeCols r T i ↔ j ∈ bkFreeACols r T i ∨ j ∈ bkFreeBCols r T i :=
  Finset.mem_union

private theorem bkFreeACols_disjoint_B {lam : YoungDiagram} (r : ℕ)
    (T : SemistandardYoungTableau lam) (i : ℕ) :
    Disjoint (bkFreeACols r T i) (bkFreeBCols r T i) :=
  Finset.disjoint_left.mpr fun _ ha hb => by
    have := (mem_bkFreeACols r T i _).mp ha
    have := (mem_bkFreeBCols r T i _).mp hb
    omega

private theorem bk_mem_of_free {lam : YoungDiagram} {r i j : ℕ}
    {T : SemistandardYoungTableau lam} (hf : j ∈ bkFreeCols r T i) : (i, j) ∈ lam := by
  rcases (mem_bkFreeCols r T i j).mp hf with h | h
  · exact ((mem_bkFreeACols r T i j).mp h).1
  · exact ((mem_bkFreeBCols r T i j).mp h).1

private theorem bk_val_of_free {lam : YoungDiagram} {r i j : ℕ}
    {T : SemistandardYoungTableau lam} (hf : j ∈ bkFreeCols r T i) :
    T i j = r ∨ T i j = r + 1 := by
  rcases (mem_bkFreeCols r T i j).mp hf with h | h
  · exact Or.inl ((mem_bkFreeACols r T i j).mp h).2.1
  · exact Or.inr ((mem_bkFreeBCols r T i j).mp h).2.1

private theorem bk_freeA_lt_freeB {lam : YoungDiagram} {r i j₁ j₂ : ℕ}
    {T : SemistandardYoungTableau lam}
    (h1 : j₁ ∈ bkFreeACols r T i) (h2 : j₂ ∈ bkFreeBCols r T i) : j₁ < j₂ := by
  obtain ⟨hc1, hTa, _⟩ := (mem_bkFreeACols r T i j₁).mp h1
  obtain ⟨_, hTb, _⟩ := (mem_bkFreeBCols r T i j₂).mp h2
  by_contra hge
  have hle := T.row_weak_of_le (not_lt.mp hge) hc1
  omega

private theorem bk_free_up_lt {lam : YoungDiagram} {r i j : ℕ}
    {T : SemistandardYoungTableau lam} (hf : j ∈ bkFreeCols r T i) (hpos : 0 < i) :
    T (i - 1) j < r := by
  have hlt := T.col_strict (Nat.sub_lt hpos Nat.zero_lt_one) (bk_mem_of_free hf)
  rcases (mem_bkFreeCols r T i j).mp hf with ha | hb
  · have := ((mem_bkFreeACols r T i j).mp ha).2.1
    omega
  · obtain ⟨_, hTb, hnp⟩ := (mem_bkFreeBCols r T i j).mp hb
    by_contra hge
    exact hnp ⟨hpos, by omega⟩

private theorem bk_free_down_gt {lam : YoungDiagram} {r i j : ℕ}
    {T : SemistandardYoungTableau lam} (hf : j ∈ bkFreeCols r T i) (hdown : (i + 1, j) ∈ lam) :
    r + 1 < T (i + 1) j := by
  have hlt := T.col_strict (Nat.lt_add_one i) hdown
  rcases (mem_bkFreeCols r T i j).mp hf with ha | hb
  · obtain ⟨_, hTa, hnp⟩ := (mem_bkFreeACols r T i j).mp ha
    by_contra hle
    exact hnp ⟨hdown, by omega⟩
  · have := ((mem_bkFreeBCols r T i j).mp hb).2.1
    omega

private theorem bk_paired_left {lam : YoungDiagram} {r i j₁ j₂ : ℕ}
    {T : SemistandardYoungTableau lam} (hle : j₁ ≤ j₂) (h1 : T i j₁ = r)
    (hdown2 : (i + 1, j₂) ∈ lam) (h2 : T (i + 1) j₂ = r + 1) :
    (i + 1, j₁) ∈ lam ∧ T (i + 1) j₁ = r + 1 := by
  have hdown1 : (i + 1, j₁) ∈ lam := lam.up_left_mem le_rfl hle hdown2
  have hgt := T.col_strict (Nat.lt_add_one i) hdown1
  have hle' := T.row_weak_of_le hle hdown2
  exact ⟨hdown1, by omega⟩

private theorem bk_paired_right {lam : YoungDiagram} {r i j₁ j₂ : ℕ}
    {T : SemistandardYoungTableau lam} (hle : j₁ ≤ j₂) (hc2 : (i, j₂) ∈ lam)
    (h2 : T i j₂ = r + 1) (hpos : 0 < i) (h1 : T (i - 1) j₁ = r) :
    T (i - 1) j₂ = r := by
  have hup2 : (i - 1, j₂) ∈ lam := lam.up_left_mem (Nat.sub_le _ _) le_rfl hc2
  have hle' := T.row_weak_of_le hle hup2
  have hlt := T.col_strict (Nat.sub_lt hpos Nat.zero_lt_one) hc2
  omega

private theorem bk_freeCols_convex {lam : YoungDiagram} {r i j₁ j₂ j : ℕ}
    {T : SemistandardYoungTableau lam}
    (h1 : j₁ ∈ bkFreeCols r T i) (h2 : j₂ ∈ bkFreeCols r T i) (hj1 : j₁ ≤ j) (hj2 : j ≤ j₂) :
    j ∈ bkFreeCols r T i := by
  have hcj : (i, j) ∈ lam := lam.up_left_mem le_rfl hj2 (bk_mem_of_free h2)
  have hle1 := T.row_weak_of_le hj1 hcj
  have hle2 := T.row_weak_of_le hj2 (bk_mem_of_free h2)
  have hge : r ≤ T i j := by rcases bk_val_of_free h1 with h | h <;> omega
  have hle : T i j ≤ r + 1 := by rcases bk_val_of_free h2 with h | h <;> omega
  rcases Nat.eq_or_lt_of_le hge with hEq | hgt
  · refine (mem_bkFreeCols r T i j).mpr (Or.inl ((mem_bkFreeACols r T i j).mpr ⟨hcj, hEq.symm, ?_⟩))
    rintro ⟨hdown, hdB⟩
    have h1A : j₁ ∈ bkFreeACols r T i :=
      ((mem_bkFreeCols r T i j₁).mp h1).resolve_right fun hB => by
        have := ((mem_bkFreeBCols r T i j₁).mp hB).2.1
        omega
    obtain ⟨_, hTa1, hnp1⟩ := (mem_bkFreeACols r T i j₁).mp h1A
    exact hnp1 (bk_paired_left hj1 hTa1 hdown hdB)
  · refine (mem_bkFreeCols r T i j).mpr (Or.inr ((mem_bkFreeBCols r T i j).mpr ⟨hcj, by omega, ?_⟩))
    rintro ⟨hpos, huA⟩
    have h2B : j₂ ∈ bkFreeBCols r T i :=
      ((mem_bkFreeCols r T i j₂).mp h2).resolve_left fun hA => by
        have := ((mem_bkFreeACols r T i j₂).mp hA).2.1
        omega
    obtain ⟨hc2, hTb2, hnp2⟩ := (mem_bkFreeBCols r T i j₂).mp h2B
    exact hnp2 ⟨hpos, bk_paired_right hj2 hc2 hTb2 hpos huA⟩

private theorem bk_freeCols_eq_Ico {lam : YoungDiagram} (r : ℕ) (T : SemistandardYoungTableau lam)
    (i : ℕ) (hne : (bkFreeCols r T i).Nonempty) :
    bkFreeCols r T i =
      Finset.Ico ((bkFreeCols r T i).min' hne)
        ((bkFreeCols r T i).min' hne + (bkFreeCols r T i).card) := by
  let S := bkFreeCols r T i
  let lo := S.min' hne
  let hi := S.max' hne
  have hEq : S = Finset.Icc lo hi := Finset.Subset.antisymm
    (fun j hj => Finset.mem_Icc.mpr ⟨Finset.min'_le S j hj, Finset.le_max' S j hj⟩)
    (fun j hj => by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
      exact bk_freeCols_convex (Finset.min'_mem S hne) (Finset.max'_mem S hne) h1 h2)
  have hlo : lo ≤ hi := Finset.min'_le S hi (Finset.max'_mem S hne)
  ext j
  change j ∈ S ↔ j ∈ Finset.Ico lo (lo + S.card)
  rw [hEq, Finset.mem_Icc, Finset.mem_Ico, Nat.card_Icc]
  omega

private theorem bk_freeACols_eq_Ico {lam : YoungDiagram} (r : ℕ) (T : SemistandardYoungTableau lam)
    (i : ℕ) (hne : (bkFreeCols r T i).Nonempty) :
    bkFreeACols r T i =
      Finset.Ico ((bkFreeCols r T i).min' hne)
        ((bkFreeCols r T i).min' hne + (bkFreeACols r T i).card) := by
  let lo := (bkFreeCols r T i).min' hne
  have hico := bk_freeCols_eq_Ico r T i hne
  have hsub : bkFreeACols r T i ⊆ Finset.Ico lo (lo + (bkFreeACols r T i).card) := by
    intro x hx
    have hxb : lo ≤ x ∧ x < lo + (bkFreeCols r T i).card :=
      Finset.mem_Ico.mp (hico ▸ (mem_bkFreeCols r T i x).mpr (Or.inl hx))
    refine Finset.mem_Ico.mpr ⟨hxb.1, ?_⟩
    have hdown : Finset.Ico lo (x + 1) ⊆ bkFreeACols r T i := fun y hy => by
      have hyb := Finset.mem_Ico.mp hy
      have hyS : y ∈ bkFreeCols r T i := by
        rw [hico]
        exact Finset.mem_Ico.mpr ⟨hyb.1, by omega⟩
      exact ((mem_bkFreeCols r T i y).mp hyS).resolve_right fun hyB => by
        have := bk_freeA_lt_freeB hx hyB
        omega
    have hcard := Finset.card_le_card hdown
    rw [Nat.card_Ico] at hcard
    omega
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [Nat.card_Ico]
  omega

private def bkSwapEntry {lam : YoungDiagram} (r : ℕ) (T : SemistandardYoungTableau lam)
    (i j : ℕ) : ℕ :=
  let S := bkFreeCols r T i
  if hj : j ∈ S then
    if j < S.min' ⟨j, hj⟩ + (bkFreeBCols r T i).card then r else r + 1
  else T i j

private theorem bkSwapEntry_of_not_free {lam : YoungDiagram} {r i j : ℕ}
    {T : SemistandardYoungTableau lam} (hnf : j ∉ bkFreeCols r T i) :
    bkSwapEntry r T i j = T i j := by
  unfold bkSwapEntry
  simp only [hnf, ↓reduceDIte]

private theorem bkSwapEntry_mem_ab {lam : YoungDiagram} {r i j : ℕ}
    {T : SemistandardYoungTableau lam} (hf : j ∈ bkFreeCols r T i) :
    bkSwapEntry r T i j = r ∨ bkSwapEntry r T i j = r + 1 := by
  unfold bkSwapEntry
  simp only [hf, ↓reduceDIte]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem bkSwapEntry_row_weak {lam : YoungDiagram} (r : ℕ)
    (T : SemistandardYoungTableau lam) {i j₁ j₂ : ℕ} (hj : j₁ < j₂) (hc2 : (i, j₂) ∈ lam) :
    bkSwapEntry r T i j₁ ≤ bkSwapEntry r T i j₂ := by
  by_cases h1 : j₁ ∈ bkFreeCols r T i <;> by_cases h2 : j₂ ∈ bkFreeCols r T i
  · unfold bkSwapEntry
    simp only [h1, h2, ↓reduceDIte]
    split_ifs <;> omega
  · rw [bkSwapEntry_of_not_free h2]
    have hle12 := T.row_weak hj hc2
    have hT1_ge : r ≤ T i j₁ := by rcases bk_val_of_free h1 with h | h <;> omega
    have hT2_ge : r + 1 ≤ T i j₂ := by
      by_contra hlt
      have h1A : j₁ ∈ bkFreeACols r T i :=
        ((mem_bkFreeCols r T i j₁).mp h1).resolve_right fun hB => by
          have := ((mem_bkFreeBCols r T i j₁).mp hB).2.1
          omega
      have h2_paired : (i + 1, j₂) ∈ lam ∧ T (i + 1) j₂ = r + 1 := by
        by_contra hnp
        exact h2 ((mem_bkFreeCols r T i j₂).mpr (Or.inl
          ((mem_bkFreeACols r T i j₂).mpr ⟨hc2, by omega, hnp⟩)))
      exact ((mem_bkFreeACols r T i j₁).mp h1A).2.2
        (bk_paired_left hj.le (by omega) h2_paired.1 h2_paired.2)
    rcases bkSwapEntry_mem_ab h1 with h | h <;> omega
  · rw [bkSwapEntry_of_not_free h1]
    have hle12 := T.row_weak hj hc2
    have hT2_le : T i j₂ ≤ r + 1 := by rcases bk_val_of_free h2 with h | h <;> omega
    have hT1_le : T i j₁ ≤ r := by
      by_contra hgt
      have h2B : j₂ ∈ bkFreeBCols r T i :=
        ((mem_bkFreeCols r T i j₂).mp h2).resolve_left fun hA => by
          have := ((mem_bkFreeACols r T i j₂).mp hA).2.1
          omega
      have hc1 : (i, j₁) ∈ lam := lam.up_left_mem le_rfl hj.le hc2
      have h1_paired : 0 < i ∧ T (i - 1) j₁ = r := by
        by_contra hnp
        exact h1 ((mem_bkFreeCols r T i j₁).mpr (Or.inr
          ((mem_bkFreeBCols r T i j₁).mpr ⟨hc1, by omega, hnp⟩)))
      exact ((mem_bkFreeBCols r T i j₂).mp h2B).2.2
        ⟨h1_paired.1, bk_paired_right hj.le hc2 (by omega) h1_paired.1 h1_paired.2⟩
    rcases bkSwapEntry_mem_ab h2 with h | h <;> omega
  · rw [bkSwapEntry_of_not_free h1, bkSwapEntry_of_not_free h2]
    exact T.row_weak hj hc2

private theorem bkSwapEntry_col_strict {lam : YoungDiagram} (r : ℕ)
    (T : SemistandardYoungTableau lam) {i₁ i₂ j : ℕ} (hi : i₁ < i₂) (hc2 : (i₂, j) ∈ lam) :
    bkSwapEntry r T i₁ j < bkSwapEntry r T i₂ j := by
  by_cases h1 : j ∈ bkFreeCols r T i₁
  · have hdown1 : (i₁ + 1, j) ∈ lam := lam.up_left_mem (Nat.succ_le_of_lt hi) le_rfl hc2
    have hgt1 := bk_free_down_gt h1 hdown1
    have hT2_gt : r + 1 < T i₂ j := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi) with rfl | hlt
      · exact hgt1
      · exact lt_trans hgt1 (T.col_strict hlt hc2)
    have h2 : j ∉ bkFreeCols r T i₂ := fun hf => by rcases bk_val_of_free hf with h | h <;> omega
    rw [bkSwapEntry_of_not_free h2]
    rcases bkSwapEntry_mem_ab h1 with h | h <;> omega
  · by_cases h2 : j ∈ bkFreeCols r T i₂
    · have hlt2 := bk_free_up_lt h2 (by omega)
      have hT1_lt : T i₁ j < r := by
        have hup2 : (i₂ - 1, j) ∈ lam := lam.up_left_mem (Nat.sub_le _ _) le_rfl hc2
        rcases eq_or_lt_of_le (show i₁ ≤ i₂ - 1 by omega) with rfl | hlt
        · exact hlt2
        · exact lt_trans (T.col_strict hlt hup2) hlt2
      rw [bkSwapEntry_of_not_free h1]
      rcases bkSwapEntry_mem_ab h2 with h | h <;> omega
    · rw [bkSwapEntry_of_not_free h1, bkSwapEntry_of_not_free h2]
      exact T.col_strict hi hc2

private theorem card_paired_a_eq_paired_b {lam : YoungDiagram} (r : ℕ)
    (T : SemistandardYoungTableau lam) :
    (lam.cells.filter fun c =>
      T c.fst c.snd = r ∧ (c.fst + 1, c.snd) ∈ lam ∧ T (c.fst + 1) c.snd = r + 1).card =
    (lam.cells.filter fun c =>
      T c.fst c.snd = r + 1 ∧ 0 < c.fst ∧ T (c.fst - 1) c.snd = r).card := by
  refine Finset.card_bij (fun c _ => (c.fst + 1, c.snd)) ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, YoungDiagram.mem_cells] at hc ⊢
    exact ⟨hc.2.2.1, hc.2.2.2, Nat.succ_pos _, by simpa only [Nat.add_sub_cancel] using hc.2.1⟩
  · intro c₁ _ c₂ _ hEq
    exact Prod.ext (Nat.succ.inj (Prod.mk.inj hEq).1) (Prod.mk.inj hEq).2
  · intro c hc
    simp only [Finset.mem_filter, YoungDiagram.mem_cells] at hc
    have hup : (c.fst - 1, c.snd) ∈ lam := lam.up_left_mem (Nat.sub_le _ _) le_rfl hc.1
    have hsub : c.fst - 1 + 1 = c.fst := Nat.sub_add_cancel hc.2.2.1
    refine ⟨(c.fst - 1, c.snd), ?_, Prod.ext hsub rfl⟩
    simp only [Finset.mem_filter, YoungDiagram.mem_cells, hsub]
    exact ⟨hup, hc.2.2.2, hc.1, hc.2.1⟩

private theorem card_cells_free_eq_sum_rows {lam : YoungDiagram}
    (P : ℕ → ℕ → Prop) [∀ i j, Decidable (P i j)] (cols : ℕ → Finset ℕ)
    (hcols : ∀ i j, j ∈ cols i ↔ (i, j) ∈ lam ∧ P i j) :
    (lam.cells.filter fun c => P c.fst c.snd).card =
      ∑ i ∈ Finset.range (lam.colLen 0), (cols i).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.range (lam.colLen 0))
    (fun c hc => Finset.mem_range.mpr (YoungDiagram.mem_iff_lt_colLen.mp
      (lam.up_left_mem le_rfl (Nat.zero_le _) (Finset.mem_filter.mp hc).1)))]
  refine Finset.sum_congr rfl fun i _ => Finset.card_bij (fun c _ => c.snd) ?_ ?_ ?_
  · rintro ⟨i', j⟩ hc
    simp only [Finset.mem_filter, YoungDiagram.mem_cells] at hc
    obtain ⟨⟨hmem, hP⟩, rfl⟩ := hc
    exact (hcols i' j).mpr ⟨hmem, hP⟩
  · intro c₁ hc₁ c₂ hc₂ hEq
    exact Prod.ext ((Finset.mem_filter.mp hc₁).2.trans (Finset.mem_filter.mp hc₂).2.symm) hEq
  · intro j hj
    obtain ⟨hmem, hP⟩ := (hcols i j).mp hj
    exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hmem, hP⟩, rfl⟩, rfl⟩

end BenderKnuthPrivate

public section

/-! ### 1. Bender–Knuth involution and `S_m`-symmetry of `YoungTableaux.schurPoly` -/

/-- E. A. Bender and D. E. Knuth's (1972) computable adjacent-letter involution swapping the
multiplicities of `r` and `r + 1` in a semistandard Young tableau. -/
def benderKnuthSwap {lam : YoungDiagram} (r : ℕ) (T : SemistandardYoungTableau lam) :
    SemistandardYoungTableau lam where
  entry := bkSwapEntry r T
  row_weak' := fun hj hc => bkSwapEntry_row_weak r T hj hc
  col_strict' := fun hi hc => bkSwapEntry_col_strict r T hi hc
  zeros' := fun hnot => by
    have hnf : _ ∉ bkFreeCols r T _ := fun hf => hnot (bk_mem_of_free hf)
    rw [bkSwapEntry_of_not_free hnf, T.zeros hnot]

/-- `benderKnuthSwap r` fixes every entry outside `{r, r + 1}`. -/
theorem benderKnuthSwap_entry_of_ne {lam : YoungDiagram} (r : ℕ)
    (T : SemistandardYoungTableau lam) {i j : ℕ} (h1 : T i j ≠ r) (h2 : T i j ≠ r + 1) :
    benderKnuthSwap r T i j = T i j :=
  bkSwapEntry_of_not_free fun hf => (bk_val_of_free hf).elim h1 h2

/-- `benderKnuthSwap r` fixes every vertically paired `(r, r + 1)` column. -/
theorem benderKnuthSwap_paired_fixed {lam : YoungDiagram} (r : ℕ)
    (T : SemistandardYoungTableau lam) {i j : ℕ} (hdown : (i + 1, j) ∈ lam)
    (hr : T i j = r) (hr1 : T (i + 1) j = r + 1) :
    benderKnuthSwap r T i j = r ∧ benderKnuthSwap r T (i + 1) j = r + 1 := by
  have hnf1 : j ∉ bkFreeCols r T i := fun hf => by
    have := bk_free_down_gt hf hdown
    omega
  have hnf2 : j ∉ bkFreeCols r T (i + 1) := fun hf => by
    have := bk_free_up_lt hf (Nat.succ_pos i)
    simp only [Nat.add_sub_cancel] at this
    omega
  exact ⟨(bkSwapEntry_of_not_free hnf1).trans hr, (bkSwapEntry_of_not_free hnf2).trans hr1⟩

private theorem bk_freeCols_eq {lam : YoungDiagram} (r : ℕ)
    (T : SemistandardYoungTableau lam) (i : ℕ) :
    bkFreeCols r (benderKnuthSwap r T) i = bkFreeCols r T i := by
  ext j
  constructor
  · intro hf'
    by_contra hnf
    have hEq : benderKnuthSwap r T i j = T i j := bkSwapEntry_of_not_free hnf
    rcases (mem_bkFreeCols r _ i j).mp hf' with ha | hb
    · obtain ⟨hc, hTa, hnp⟩ := (mem_bkFreeACols r _ i j).mp ha
      have hp : (i + 1, j) ∈ lam ∧ T (i + 1) j = r + 1 := by
        by_contra hnot
        exact hnf ((mem_bkFreeCols r T i j).mpr (Or.inl
          ((mem_bkFreeACols r T i j).mpr ⟨hc, hEq ▸ hTa, hnot⟩)))
      exact hnp ⟨hp.1, (benderKnuthSwap_paired_fixed r T hp.1 (hEq ▸ hTa) hp.2).2⟩
    · obtain ⟨hc, hTb, hnp⟩ := (mem_bkFreeBCols r _ i j).mp hb
      have hp : 0 < i ∧ T (i - 1) j = r := by
        by_contra hnot
        exact hnf ((mem_bkFreeCols r T i j).mpr (Or.inr
          ((mem_bkFreeBCols r T i j).mpr ⟨hc, hEq ▸ hTb, hnot⟩)))
      have hfix := (benderKnuthSwap_paired_fixed r T
        (by rwa [Nat.sub_add_cancel hp.1]) hp.2 (by rwa [Nat.sub_add_cancel hp.1, ← hEq])).1
      exact hnp ⟨hp.1, hfix⟩
  · intro hf
    have hc := bk_mem_of_free hf
    rcases bkSwapEntry_mem_ab hf with hA | hB
    · refine (mem_bkFreeCols r _ i j).mpr (Or.inl ((mem_bkFreeACols r _ i j).mpr ⟨hc, hA, ?_⟩))
      rintro ⟨hd, hB'⟩
      have hgt := bk_free_down_gt hf hd
      have hfix := benderKnuthSwap_entry_of_ne r T (i := i + 1) (j := j) (by omega) (by omega)
      omega
    · refine (mem_bkFreeCols r _ i j).mpr (Or.inr ((mem_bkFreeBCols r _ i j).mpr ⟨hc, hB, ?_⟩))
      rintro ⟨hpos, hA'⟩
      have hlt := bk_free_up_lt hf hpos
      have hfix := benderKnuthSwap_entry_of_ne r T (i := i - 1) (j := j) (by omega) (by omega)
      omega

private theorem bk_freeCols_card_swap {lam : YoungDiagram} (r : ℕ)
    (T : SemistandardYoungTableau lam) (i : ℕ) :
    (bkFreeACols r (benderKnuthSwap r T) i).card = (bkFreeBCols r T i).card ∧
    (bkFreeBCols r (benderKnuthSwap r T) i).card = (bkFreeACols r T i).card := by
  have hcols := bk_freeCols_eq r T i
  have hcardA : (bkFreeACols r (benderKnuthSwap r T) i).card = (bkFreeBCols r T i).card := by
    by_cases hne : (bkFreeCols r T i).Nonempty
    · let lo := (bkFreeCols r T i).min' hne
      have hico := bk_freeCols_eq_Ico r T i hne
      have htot : (bkFreeCols r T i).card =
          (bkFreeACols r T i).card + (bkFreeBCols r T i).card :=
        Finset.card_union_of_disjoint (bkFreeACols_disjoint_B r T i)
      have hAeq : bkFreeACols r (benderKnuthSwap r T) i =
          Finset.Ico lo (lo + (bkFreeBCols r T i).card) := by
        ext j
        rw [Finset.mem_Ico]
        constructor
        · intro hjA
          have hf : j ∈ bkFreeCols r T i :=
            hcols ▸ (mem_bkFreeCols r _ i j).mpr (Or.inl hjA)
          have hlo : lo ≤ j := (Finset.mem_Ico.mp (hico ▸ hf)).1
          have hTa : bkSwapEntry r T i j = r := ((mem_bkFreeACols r _ i j).mp hjA).2.1
          unfold bkSwapEntry at hTa
          rw [dite_eq_left hf] at hTa
          change (if j < lo + (bkFreeBCols r T i).card then r else r + 1) = r at hTa
          refine ⟨hlo, ?_⟩
          by_contra hge
          rw [ite_eq_right hge] at hTa
          omega
        · rintro ⟨h1, h2⟩
          have hf : j ∈ bkFreeCols r T i := hico ▸ Finset.mem_Ico.mpr ⟨h1, by omega⟩
          have hf' : j ∈ bkFreeCols r (benderKnuthSwap r T) i := hcols.symm ▸ hf
          refine ((mem_bkFreeCols r _ i j).mp hf').resolve_right fun hjB => ?_
          have hTb : bkSwapEntry r T i j = r + 1 := ((mem_bkFreeBCols r _ i j).mp hjB).2.1
          unfold bkSwapEntry at hTb
          rw [dite_eq_left hf] at hTb
          change (if j < lo + (bkFreeBCols r T i).card then r else r + 1) = r + 1 at hTb
          rw [ite_eq_left h2] at hTb
          omega
      rw [hAeq, Nat.card_Ico]
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hB0 : bkFreeBCols r T i = ∅ :=
        Finset.subset_empty.mp (hne ▸ Finset.subset_union_right)
      have hA0 : bkFreeACols r (benderKnuthSwap r T) i = ∅ :=
        Finset.subset_empty.mp (hne ▸ hcols ▸ Finset.subset_union_left)
      rw [hA0, hB0]
  have htot1 : (bkFreeACols r (benderKnuthSwap r T) i).card +
      (bkFreeBCols r (benderKnuthSwap r T) i).card = (bkFreeCols r T i).card := by
    rw [← Finset.card_union_of_disjoint (bkFreeACols_disjoint_B r (benderKnuthSwap r T) i),
      ← bkFreeCols, hcols]
  have htot2 : (bkFreeACols r T i).card + (bkFreeBCols r T i).card = (bkFreeCols r T i).card :=
    (Finset.card_union_of_disjoint (bkFreeACols_disjoint_B r T i)).symm
  exact ⟨hcardA, by omega⟩

/-- `benderKnuthSwap r` is an involution on `SemistandardYoungTableau lam`. -/
theorem benderKnuthSwap_involutive (lam : YoungDiagram) (r : ℕ) :
    Function.Involutive (benderKnuthSwap (lam := lam) r) := by
  intro T
  ext i j
  have hcols := bk_freeCols_eq r T i
  have hcardB := (bk_freeCols_card_swap r T i).2
  by_cases hf : j ∈ bkFreeCols r T i
  · have hf' : j ∈ bkFreeCols r (benderKnuthSwap r T) i := hcols.symm ▸ hf
    have hAeq := bk_freeACols_eq_Ico r T i ⟨j, hf⟩
    have hlo : (bkFreeCols r T i).min' ⟨j, hf⟩ ≤ j := Finset.min'_le _ j hf
    change bkSwapEntry r (benderKnuthSwap r T) i j = T i j
    unfold bkSwapEntry
    rw [dite_eq_left hf', hcardB]
    have hmin : (bkFreeCols r (benderKnuthSwap r T) i).min' ⟨j, hf'⟩ =
        (bkFreeCols r T i).min' ⟨j, hf⟩ := by congr 1
    rw [hmin]
    split_ifs with hlt
    · exact ((mem_bkFreeACols r T i j).mp (hAeq ▸ Finset.mem_Ico.mpr ⟨hlo, hlt⟩)).2.1.symm
    · have hjB : j ∈ bkFreeBCols r T i := ((mem_bkFreeCols r T i j).mp hf).resolve_left fun hjA =>
        hlt (Finset.mem_Ico.mp (hAeq ▸ hjA)).2
      exact ((mem_bkFreeBCols r T i j).mp hjB).2.1.symm
  · have hf' : j ∉ bkFreeCols r (benderKnuthSwap r T) i := hcols.symm ▸ hf
    exact (bkSwapEntry_of_not_free hf').trans (bkSwapEntry_of_not_free hf)

/-- `benderKnuthSwap r` preserves the entry bound `< m` whenever `r + 1 < m`. -/
theorem benderKnuthSwap_lt {lam : YoungDiagram} {r m : ℕ} (hr : r + 1 < m)
    {T : SemistandardYoungTableau lam} (hT : ∀ c ∈ lam, T c.fst c.snd < m) :
    ∀ c ∈ lam, benderKnuthSwap r T c.fst c.snd < m := by
  intro c hc
  change bkSwapEntry r T c.fst c.snd < m
  by_cases hf : c.snd ∈ bkFreeCols r T c.fst
  · rcases bkSwapEntry_mem_ab hf with h | h <;> omega
  · rw [bkSwapEntry_of_not_free hf]
    exact hT c hc

/-- Row-wise free-letter count swap for `benderKnuthSwap r`: in each row `i`, the number of
unpaired `r`s in `benderKnuthSwap r T` equals the number of unpaired `r + 1`s in `T`. -/
theorem benderKnuthSwap_row_free_count {lam : YoungDiagram} (r : ℕ)
    (T : SemistandardYoungTableau lam) (i : ℕ) :
    ((lam.row i).filter fun c =>
      benderKnuthSwap r T c.fst c.snd = r ∧
        ¬ ((c.fst + 1, c.snd) ∈ lam ∧ benderKnuthSwap r T (c.fst + 1) c.snd = r + 1)).card =
      ((lam.row i).filter fun c =>
        T c.fst c.snd = r + 1 ∧ ¬ (0 < c.fst ∧ T (c.fst - 1) c.snd = r)).card := by
  have hrow_card : ∀ (P : ℕ × ℕ → Prop) [DecidablePred P] (S : Finset ℕ),
      (∀ j, j ∈ S ↔ (i, j) ∈ lam ∧ P (i, j)) →
      ((lam.row i).filter P).card = S.card := fun P _ S hS =>
    Finset.card_bij (fun c _ => c.snd)
      (fun c hc => by
        obtain ⟨hrow, hP⟩ := Finset.mem_filter.mp hc
        obtain ⟨hmem, hi⟩ := YoungDiagram.mem_row_iff.mp hrow
        rcases c with ⟨i', j⟩
        dsimp only at hi
        subst hi
        exact (hS j).mpr ⟨hmem, hP⟩)
      (fun c₁ hc₁ c₂ hc₂ hEq => Prod.ext
        ((YoungDiagram.mem_row_iff.mp (Finset.mem_filter.mp hc₁).1).2.trans
          (YoungDiagram.mem_row_iff.mp (Finset.mem_filter.mp hc₂).1).2.symm) hEq)
      (fun j hj => ⟨(i, j), Finset.mem_filter.mpr
        ⟨YoungDiagram.mem_row_iff.mpr ⟨((hS j).mp hj).1, rfl⟩, ((hS j).mp hj).2⟩, rfl⟩)
  rw [hrow_card _ (bkFreeACols r (benderKnuthSwap r T) i) (mem_bkFreeACols r _ i),
    hrow_card _ (bkFreeBCols r T i) (mem_bkFreeBCols r T i)]
  exact (bk_freeCols_card_swap r T i).1

/-- Exact letter-multiplicity swap for `benderKnuthSwap`: counts of `r` and `r + 1` are exchanged
while all other letter counts are preserved. -/
theorem benderKnuthSwap_count (lam : YoungDiagram) (r : ℕ) (T : SemistandardYoungTableau lam)
    (a : ℕ) :
    (lam.cells.filter fun c => benderKnuthSwap r T c.fst c.snd = a).card =
      (lam.cells.filter fun c => T c.fst c.snd = Equiv.swap r (r + 1) a).card := by
  have hsplit : ∀ (P Q : ℕ × ℕ → Prop) [DecidablePred P] [DecidablePred Q],
      (lam.cells.filter P).card =
        (lam.cells.filter fun c => P c ∧ Q c).card +
        (lam.cells.filter fun c => P c ∧ ¬ Q c).card := fun P Q _ _ => by
    rw [← Finset.card_filter_add_card_filter_not (s := lam.cells.filter P) Q,
      Finset.filter_filter, Finset.filter_filter]
  have hpaired_a :
      (lam.cells.filter fun c => benderKnuthSwap r T c.fst c.snd = r ∧
        (c.fst + 1, c.snd) ∈ lam ∧ benderKnuthSwap r T (c.fst + 1) c.snd = r + 1) =
      lam.cells.filter fun c => T c.fst c.snd = r ∧
        (c.fst + 1, c.snd) ∈ lam ∧ T (c.fst + 1) c.snd = r + 1 := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, YoungDiagram.mem_cells]
    refine and_congr_right fun _ => ⟨fun ⟨h1, hd, h2⟩ => ?_, fun ⟨h1, hd, h2⟩ => ?_⟩
    · have := benderKnuthSwap_paired_fixed r (benderKnuthSwap r T) hd h1 h2
      rw [benderKnuthSwap_involutive lam r T] at this
      exact ⟨this.1, hd, this.2⟩
    · have := benderKnuthSwap_paired_fixed r T hd h1 h2
      exact ⟨this.1, hd, this.2⟩
  by_cases har : a = r
  · subst har
    rw [Equiv.swap_apply_left,
      hsplit (fun c => benderKnuthSwap a T c.fst c.snd = a)
        (fun c => (c.fst + 1, c.snd) ∈ lam ∧ benderKnuthSwap a T (c.fst + 1) c.snd = a + 1),
      hsplit (fun c => T c.fst c.snd = a + 1)
        (fun c => 0 < c.fst ∧ T (c.fst - 1) c.snd = a),
      hpaired_a, card_paired_a_eq_paired_b a T,
      card_cells_free_eq_sum_rows _ (bkFreeACols a (benderKnuthSwap a T)) (mem_bkFreeACols a _),
      card_cells_free_eq_sum_rows _ (bkFreeBCols a T) (mem_bkFreeBCols a T)]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => (bk_freeCols_card_swap a T i).1)
  · by_cases harp : a = r + 1
    · subst harp
      have hpaired_b :=
        (card_paired_a_eq_paired_b r (benderKnuthSwap r T)).symm.trans
          (congrArg Finset.card hpaired_a)
      rw [Equiv.swap_apply_right,
        hsplit (fun c => benderKnuthSwap r T c.fst c.snd = r + 1)
          (fun c => 0 < c.fst ∧ benderKnuthSwap r T (c.fst - 1) c.snd = r),
        hsplit (fun c => T c.fst c.snd = r)
          (fun c => (c.fst + 1, c.snd) ∈ lam ∧ T (c.fst + 1) c.snd = r + 1),
        hpaired_b,
        card_cells_free_eq_sum_rows _ (bkFreeBCols r (benderKnuthSwap r T)) (mem_bkFreeBCols r _),
        card_cells_free_eq_sum_rows _ (bkFreeACols r T) (mem_bkFreeACols r T)]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => (bk_freeCols_card_swap r T i).2)
    · rw [Equiv.swap_apply_of_ne_of_ne har harp]
      congr 1
      ext c
      simp only [Finset.mem_filter]
      refine and_congr_right fun _ => ?_
      by_cases hf : c.snd ∈ bkFreeCols r T c.fst
      · rcases bkSwapEntry_mem_ab hf with h | h <;> rcases bk_val_of_free hf with h' | h' <;>
          change bkSwapEntry r T c.fst c.snd = a ↔ T c.fst c.snd = a <;>
          exact iff_of_false (by omega) (by omega)
      · rw [show benderKnuthSwap r T c.fst c.snd = T c.fst c.snd from bkSwapEntry_of_not_free hf]

private theorem rename_swap_adj_schurPoly (R : Type u) [CommRing R] (m : ℕ)
    (lam : YoungDiagram) (r : ℕ) (hr : r + 1 < m) :
    MvPolynomial.rename (Equiv.swap (⟨r, Nat.lt_of_succ_lt hr⟩ : Fin m) ⟨r + 1, hr⟩)
      (schurPoly R m lam) = schurPoly R m lam := by
  let a : Fin m := ⟨r, Nat.lt_of_succ_lt hr⟩
  let b : Fin m := ⟨r + 1, hr⟩
  let e := finSSYTEquivBounded lam m
  let swapFin : FinSSYT lam m → FinSSYT lam m := fun T =>
    e.symm ⟨benderKnuthSwap r (e T).val,
      (mem_boundedSSYTFinset_iff lam m _).mpr
        (benderKnuthSwap_lt hr ((mem_boundedSSYTFinset_iff lam m _).mp (e T).prop))⟩
  have hswap_tab : ∀ T : FinSSYT lam m,
      finSSYTToTableau (swapFin T) = benderKnuthSwap r (finSSYTToTableau T) := fun T => by
    change (e (swapFin T)).val = benderKnuthSwap r (e T).val
    simp only [swapFin, Equiv.apply_symm_apply]
  have hinv : Function.Involutive swapFin := fun T =>
    finSSYTToTableau_injective (by
      rw [hswap_tab, hswap_tab]
      exact benderKnuthSwap_involutive lam r (finSSYTToTableau T))
  rw [schurPoly_eq_sum_monomial, map_sum]
  refine Finset.sum_equiv (hinv.toPerm swapFin)
    (fun _ => by simp only [Finset.mem_univ]) fun T _ => ?_
  rw [MvPolynomial.rename_monomial, ← Finsupp.equivMapDomain_eq_mapDomain]
  apply congrArg (fun d => MvPolynomial.monomial d (1 : R))
  ext x
  simp only [Function.Involutive.coe_toPerm, Finsupp.equivMapDomain_apply, Equiv.symm_swap]
  change finSSYTCount T.val (Equiv.swap a b x) = finSSYTCount (swapFin T).val x
  rw [← card_cells_finSSYTToTableau_eq T _ (Equiv.swap a b x).isLt,
    ← card_cells_finSSYTToTableau_eq (swapFin T) _ x.isLt, hswap_tab,
    benderKnuthSwap_count lam r (finSSYTToTableau T) x.val]
  have hval : (Equiv.swap a b x).val = Equiv.swap r (r + 1) x.val := by
    by_cases hxa : x = a
    · subst hxa
      simp [a, b]
    · by_cases hxb : x = b
      · subst hxb
        simp [a, b]
      · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb,
          Equiv.swap_apply_of_ne_of_ne (fun h => hxa (Fin.ext h)) (fun h => hxb (Fin.ext h))]
  rw [hval]

/-- Direct combinatorial `S_m`-symmetry of `YoungTableaux.schurPoly R m lam` (proved via
`benderKnuthSwap` on adjacent transpositions) over every commutative ring `R`. -/
theorem isSymmetric_schurPoly (R : Type u) [CommRing R] (m : ℕ) (lam : YoungDiagram) :
    (schurPoly R m lam).IsSymmetric := by
  intro σ
  cases m with
  | zero =>
    rw [Subsingleton.elim σ 1]
    exact MvPolynomial.rename_id_apply _
  | succ n =>
    have hmem :
        σ ∈ Submonoid.closure (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      trivial
    refine Submonoid.closure_induction ?_ (MvPolynomial.rename_id_apply _) ?_ hmem
    · rintro _ ⟨i, rfl⟩
      exact rename_swap_adj_schurPoly R (n + 1) lam i.val (Nat.succ_lt_succ i.isLt)
    · intro τ₁ τ₂ _ _ ih₁ ih₂
      change MvPolynomial.rename (⇑τ₁ ∘ ⇑τ₂) (schurPoly R (n + 1) lam) = schurPoly R (n + 1) lam
      rw [← MvPolynomial.rename_rename, ih₂, ih₁]

end

end Cslib.Combinatorics.PieriAndKostkaSchurBasis
