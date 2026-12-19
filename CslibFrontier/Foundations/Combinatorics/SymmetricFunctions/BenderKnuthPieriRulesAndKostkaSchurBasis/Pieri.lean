/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.YoungTableaux.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import CslibFrontier.Foundations.Combinatorics.YoungTableaux.Schensted
import CslibFrontier.Foundations.Data.MvPolynomial.MonomialProd

/-!
# All-`CommRing` Horizontal and Vertical Pieri Rules

Proves M. Pieri's (1893) horizontal and vertical multiplication rules for Schur polynomials over
arbitrary commutative rings (strictly zero-`Real` and zero-`Complex`) via a unified `horiz : Bool`
Schensted row-bumping bijection directly on `YoungTableaux.Basic` and `YoungTableaux.Schensted`,
matching Mathlib's `MvPolynomial.hsymm` and `MvPolynomial.esymm`.

## Main definitions

* `IsHorizStrip`: horizontal `d`-strip predicate `μ / λ` (at most one box per column).
* `IsVertStrip`: vertical `d`-strip predicate `μ / λ` (at most one box per row).

## Main results

* `pieri_horizontal_schur`: `s_λ * h_d = ∑_{μ/λ horiz d-strip} s_μ` against `MvPolynomial.hsymm`.
* `pieri_vertical_schur`: `s_λ * e_d = ∑_{μ/λ vert d-strip} s_μ` against `MvPolynomial.esymm`.
-/

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.PieriAndKostkaSchurBasis

open scoped BigOperators
open YoungTableaux

universe u

public section

/-! ### 1. Horizontal and vertical skew strips -/

/-- Skew diagram `mu / lam` is a horizontal `d`-strip: `lam ≤ mu`, at most one box per column,
and `mu.card = lam.card + d`. -/
@[expose] def IsHorizStrip (lam mu : YoungDiagram) (d : ℕ) : Prop :=
  lam ≤ mu ∧ (∀ i : ℕ, mu.rowLen (i + 1) ≤ lam.rowLen i) ∧ mu.card = lam.card + d

instance instDecidableIsHorizStrip (lam mu : YoungDiagram) (d : ℕ) :
    Decidable (IsHorizStrip lam mu d) :=
  decidable_of_iff
    (lam.cells ⊆ mu.cells ∧
      (∀ i : Fin (max (lam.col 0).card (mu.col 0).card),
        (mu.row (i.val + 1)).card ≤ (lam.row i.val).card) ∧
      mu.card = lam.card + d)
    (by
      rw [YoungDiagram.cells_subset_iff]
      have hN : max (lam.col 0).card (mu.col 0).card = max (lam.colLen 0) (mu.colLen 0) := by
        simp only [YoungDiagram.colLen_eq_card]
      refine ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, fun i => ?_, h3⟩, fun ⟨h1, h2, h3⟩ =>
        ⟨h1, fun i => by simpa only [← YoungDiagram.rowLen_eq_card] using h2 i.val, h3⟩⟩
      by_cases hi : i < max (lam.col 0).card (mu.col 0).card
      · simpa only [← YoungDiagram.rowLen_eq_card] using h2 ⟨i, hi⟩
      · rw [rowLen_eq_zero_of_colLen_le mu (by omega)]
        exact Nat.zero_le _)

/-- Skew diagram `mu / lam` is a vertical `d`-strip: `lam ≤ mu`, at most one box per row,
and `mu.card = lam.card + d`. -/
@[expose] def IsVertStrip (lam mu : YoungDiagram) (d : ℕ) : Prop :=
  lam ≤ mu ∧ (∀ i : ℕ, mu.rowLen i ≤ lam.rowLen i + 1) ∧ mu.card = lam.card + d

instance instDecidableIsVertStrip (lam mu : YoungDiagram) (d : ℕ) :
    Decidable (IsVertStrip lam mu d) :=
  decidable_of_iff
    (lam.cells ⊆ mu.cells ∧
      (∀ i : Fin (max (lam.col 0).card (mu.col 0).card),
        (mu.row i.val).card ≤ (lam.row i.val).card + 1) ∧
      mu.card = lam.card + d)
    (by
      rw [YoungDiagram.cells_subset_iff]
      have hN : max (lam.col 0).card (mu.col 0).card = max (lam.colLen 0) (mu.colLen 0) := by
        simp only [YoungDiagram.colLen_eq_card]
      refine ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, fun i => ?_, h3⟩, fun ⟨h1, h2, h3⟩ =>
        ⟨h1, fun i => by simpa only [← YoungDiagram.rowLen_eq_card] using h2 i.val, h3⟩⟩
      by_cases hi : i < max (lam.col 0).card (mu.col 0).card
      · simpa only [← YoungDiagram.rowLen_eq_card] using h2 ⟨i, hi⟩
      · rw [rowLen_eq_zero_of_colLen_le mu (by omega)]
        exact Nat.zero_le _)

end

section PieriPrivate

private abbrev IsPieriStrip (horiz : Bool) (lam mu : YoungDiagram) (d : ℕ) : Prop :=
  if horiz then IsHorizStrip lam mu d else IsVertStrip lam mu d

/-- Diagram `fin` is obtained from `prev` by appending one box to row `r`. -/
private def IsRowStep (prev fin : YoungDiagram) (r : ℕ) : Prop :=
  fin.rowLen r = prev.rowLen r + 1 ∧
  (∀ i, i ≠ r → fin.rowLen i = prev.rowLen i) ∧
  fin.card = prev.card + 1

private theorem isPieriStrip_rowLen_le {horiz : Bool} {lam mu : YoungDiagram} {d : ℕ}
    (h : IsPieriStrip horiz lam mu d) : ∀ i, lam.rowLen i ≤ mu.rowLen i := by
  cases horiz <;> exact le_iff_forall_rowLen_le.mp h.1

private theorem isPieriStrip_card {horiz : Bool} {lam mu : YoungDiagram} {d : ℕ}
    (h : IsPieriStrip horiz lam mu d) : mu.card = lam.card + d := by
  cases horiz <;> exact h.2.2

private theorem rowsToYoungDiagram_eq_of_eq {m : ℕ} {r₁ r₂ : List (List (Fin m))}
    {h₁ : ValidTab true r₁} {h₂ : ValidTab true r₂} (heq : r₁ = r₂) :
    rowsToYoungDiagram r₁ h₁ = rowsToYoungDiagram r₂ h₂ :=
  ext_rowLen fun _ => by simp only [rowsToYoungDiagram_rowLen, heq]

private def pieriRel {m : ℕ} (horiz : Bool) (a b : Fin m) : Prop :=
  if horiz then a ≤ b else b < a

private theorem pieriRel_trans {m : ℕ} {horiz : Bool} {a b c : Fin m}
    (h1 : pieriRel horiz a b) (h2 : pieriRel horiz b c) : pieriRel horiz a c := by
  cases horiz
  · exact lt_trans h2 h1
  · exact le_trans h1 h2

private def pieriInsertList {m : ℕ} (rows : List (List (Fin m))) (l : List (Fin m)) :
    List (List (Fin m)) :=
  l.foldl (insertP true) rows

private theorem pieriInsertList_append {m : ℕ} (rows : List (List (Fin m))) (l₁ l₂ : List (Fin m)) :
    pieriInsertList rows (l₁ ++ l₂) = pieriInsertList (pieriInsertList rows l₁) l₂ :=
  List.foldl_append

private theorem pieriInsertList_eq_dropLast_getLast {m : ℕ} (rows : List (List (Fin m)))
    (l : List (Fin m)) (hne : l ≠ []) :
    pieriInsertList rows l =
      insertP true (pieriInsertList rows l.dropLast) (l.getLast hne) := by
  conv_lhs => rw [← List.dropLast_append_getLast hne]
  rw [pieriInsertList_append]
  rfl

private theorem pieriInsertList_valid {m : ℕ} :
    ∀ (l : List (Fin m)) {rows : List (List (Fin m))}, ValidTab true rows →
      ValidTab true (pieriInsertList rows l)
  | [], _, h => h
  | x :: xs, rows, h => pieriInsertList_valid xs (insertP_spec true rows x h).left

private theorem pieriInsertList_count {m : ℕ} :
    ∀ (l : List (Fin m)) {rows : List (List (Fin m))}, ValidTab true rows → ∀ (a : Fin m),
      (pieriInsertList rows l).flatten.count a = rows.flatten.count a + l.count a
  | [], _, _, a => by simp only [pieriInsertList, List.foldl_nil, List.count_nil, add_zero]
  | x :: xs, rows, h, a => by
    have hstep := insertP_spec true rows x h
    have hcnt : ((insertP true rows x).map (List.count a)).sum =
        (rows.map (List.count a)).sum + if x = a then 1 else 0 :=
      hstep.right.right.right.right a
    change (pieriInsertList (insertP true rows x) xs).flatten.count a = _
    simp only [pieriInsertList_count xs hstep.left a, List.count_flatten, hcnt,
      List.count_cons, beq_iff_eq]
    split_ifs <;> omega

private theorem pieriInsert_shape_inc {m : ℕ} (rows : List (List (Fin m)))
    (h : ValidTab true rows) (x : Fin m) :
    let res := insertP true rows x
    let pos := insertPos true rows x
    let hv := (insertP_spec true rows x h).left
    pos.snd = (rowsToYoungDiagram rows h).rowLen pos.fst ∧
    IsRowStep (rowsToYoungDiagram rows h) (rowsToYoungDiagram res hv) pos.fst := by
  obtain ⟨hv, hr_le, hr_lt, hr_eq, _⟩ := insertP_spec true rows x h
  have hcard : (rowsToYoungDiagram (insertP true rows x) hv).card =
      (rowsToYoungDiagram rows h).card + 1 := by
    rw [rowsToYoungDiagram_card, rowsToYoungDiagram_card, insertP_sum_length]
  by_cases hlt : (insertPos true rows x).fst < rows.length
  · obtain ⟨hc_eq, hmap_eq⟩ := hr_lt hlt
    have hrow : (rowsToYoungDiagram rows h).rowLen (insertPos true rows x).fst =
        (rows[(insertPos true rows x).fst]'hlt).length := by
      rw [rowsToYoungDiagram_rowLen, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hlt, Option.getD_some]
    refine ⟨hc_eq.trans hrow.symm, ?_, fun i hi => ?_, hcard⟩
    · rw [hrow, rowLen_eq_getD_rowLens, rowsToYoungDiagram_rowLens, hmap_eq,
        List.getD_eq_getElem?_getD, List.getElem?_set_self (by simpa using hlt),
        Option.getD_some, hc_eq]
    · rw [rowLen_eq_getD_rowLens, rowLen_eq_getD_rowLens, rowsToYoungDiagram_rowLens,
        rowsToYoungDiagram_rowLens, hmap_eq, List.getD_eq_getElem?_getD,
        List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hi)]
  · have heq := le_antisymm hr_le (not_lt.mp hlt)
    obtain ⟨hc_eq, hmap_eq⟩ := hr_eq heq
    have hrow : (rowsToYoungDiagram rows h).rowLen (insertPos true rows x).fst = 0 := by
      rw [rowsToYoungDiagram_rowLen, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by omega), Option.getD_none, List.length_nil]
    refine ⟨hc_eq.trans hrow.symm, ?_, fun i hi => ?_, hcard⟩
    · rw [hrow, rowLen_eq_getD_rowLens, rowsToYoungDiagram_rowLens, hmap_eq, heq,
        List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp), List.length_map,
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    · rw [rowLen_eq_getD_rowLens, rowLen_eq_getD_rowLens, rowsToYoungDiagram_rowLens,
        rowsToYoungDiagram_rowLens, hmap_eq, List.getD_eq_getElem?_getD,
        List.getD_eq_getElem?_getD]
      by_cases hilt : i < rows.length
      · rw [List.getElem?_append_left (by simpa using hilt)]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

private def skewRows (lam mu : YoungDiagram) : Finset ℕ :=
  (Finset.range (mu.colLen 0)).filter fun i => lam.rowLen i < mu.rowLen i

private theorem skewRows_nonempty_of_card_gt {lam mu : YoungDiagram}
    (hle : ∀ i, lam.rowLen i ≤ mu.rowLen i) (hcard : lam.card < mu.card) :
    (skewRows lam mu).Nonempty := by
  by_contra hno
  rw [Finset.not_nonempty_iff_eq_empty] at hno
  have hall : ∀ i < mu.colLen 0, mu.rowLen i = lam.rowLen i := fun i hi => by
    have hnot : i ∉ skewRows lam mu := by simp only [hno, Finset.notMem_empty, not_false_eq_true]
    simp only [skewRows, Finset.mem_filter, Finset.mem_range, hi, true_and, not_lt] at hnot
    exact le_antisymm hnot (hle i)
  have hcard_le : mu.card ≤ lam.card := by
    rw [card_eq_sum_range_rowLen mu le_rfl,
      card_eq_sum_range_rowLen lam (le_max_left (lam.colLen 0) (mu.colLen 0))]
    calc
      ∑ i ∈ Finset.range (mu.colLen 0), mu.rowLen i
          = ∑ i ∈ Finset.range (mu.colLen 0), lam.rowLen i :=
        Finset.sum_congr rfl fun i hi => hall i (Finset.mem_range.mp hi)
      _ ≤ ∑ i ∈ Finset.range (max (lam.colLen 0) (mu.colLen 0)), lam.rowLen i :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (le_max_right _ _))
  omega

/-- Unified extremal skew row finder: smallest skew row (`horiz = true`, horizontal strip) or
largest skew row (`horiz = false`, vertical strip). -/
private def findSkewRow (horiz : Bool) (lam mu : YoungDiagram) : ℕ :=
  let S := skewRows lam mu
  if h : S.Nonempty then (if horiz then S.min' h else S.max' h) else 0

private theorem findSkewRow_spec (horiz : Bool) {lam mu : YoungDiagram} {d : ℕ}
    (hstrip : IsPieriStrip horiz lam mu (d + 1)) :
    let r := findSkewRow horiz lam mu
    r < mu.colLen 0 ∧
    lam.rowLen r < mu.rowLen r ∧
    (∀ i, (if horiz then i < r else r < i) → lam.rowLen i = mu.rowLen i) ∧
    mu.rowLen (r + 1) < mu.rowLen r := by
  have hle := isPieriStrip_rowLen_le hstrip
  have hne : (skewRows lam mu).Nonempty :=
    skewRows_nonempty_of_card_gt hle (by have := isPieriStrip_card hstrip; omega)
  have hdef : findSkewRow horiz lam mu =
      if horiz then (skewRows lam mu).min' hne else (skewRows lam mu).max' hne := by
    unfold findSkewRow
    rw [dite_eq_left hne]
  have hmem : findSkewRow horiz lam mu ∈ skewRows lam mu := by
    rw [hdef]
    cases horiz
    · exact Finset.max'_mem _ hne
    · exact Finset.min'_mem _ hne
  obtain ⟨hr_lt, hr_pred⟩ := by
    simpa only [skewRows, Finset.mem_filter, Finset.mem_range] using hmem
  have hr_ext : ∀ i,
      (if horiz then i < findSkewRow horiz lam mu else findSkewRow horiz lam mu < i) →
      lam.rowLen i = mu.rowLen i := fun i hi => by
    by_cases hilt : i < mu.colLen 0
    · refine le_antisymm (hle i) (not_lt.mp fun hlt => ?_)
      have hiS : i ∈ skewRows lam mu := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hilt, hlt⟩
      rw [hdef] at hi
      cases horiz
      · exact not_lt_of_ge (Finset.le_max' _ i hiS) hi
      · exact not_lt_of_ge (Finset.min'_le _ i hiS) hi
    · have h0 := rowLen_eq_zero_of_colLen_le mu (not_lt.mp hilt)
      have := hle i
      omega
  have hr_corner : mu.rowLen (findSkewRow horiz lam mu + 1) <
      mu.rowLen (findSkewRow horiz lam mu) := by
    cases horiz
    · rw [← hr_ext (findSkewRow false lam mu + 1) (Nat.lt_succ_self _)]
      exact lt_of_le_of_lt (lam.rowLen_anti _ _ (Nat.le_succ _)) hr_pred
    · exact lt_of_le_of_lt (hstrip.2.1 _) hr_pred
  exact ⟨hr_lt, hr_pred, hr_ext, hr_corner⟩

private theorem isPieriStrip_step_fwd (horiz : Bool) {lam mid fin : YoungDiagram} {d' r : ℕ}
    (hprev : IsPieriStrip horiz lam mid d') (hstep : IsRowStep mid fin r)
    (hunch : ∀ k, (if horiz then k < r else r ≤ k) → lam.rowLen k = mid.rowLen k) :
    IsPieriStrip horiz lam fin (d' + 1) ∧ r = findSkewRow horiz lam fin := by
  obtain ⟨hinc_r, hinc_other, hinc_sz⟩ := hstep
  have hle_prev := isPieriStrip_rowLen_le hprev
  have hle_fin : lam ≤ fin := le_iff_forall_rowLen_le.mpr fun i => by
    by_cases hi : i = r
    · rw [hi, hinc_r]
      exact le_trans (hle_prev _) (Nat.le_succ _)
    · rw [hinc_other i hi]
      exact hle_prev i
  have hstrip_fin : IsPieriStrip horiz lam fin (d' + 1) := by
    cases horiz
    · refine ⟨hle_fin, fun i => ?_, by rw [hinc_sz, hprev.2.2]; omega⟩
      by_cases hi : i = r
      · rw [hi, hinc_r, ← hunch r le_rfl]
      · rw [hinc_other i hi]
        exact hprev.2.1 i
    · refine ⟨hle_fin, fun i => ?_, by rw [hinc_sz, hprev.2.2]; omega⟩
      by_cases hi : i + 1 = r
      · have hfin_le := fin.rowLen_anti _ _ (Nat.le_add_right i 1)
        have hm := hunch i (show i < r by omega)
        rw [hi, hinc_r, hinc_other i (by omega), ← hm] at hfin_le
        rwa [hi, hinc_r]
      · rw [hinc_other (i + 1) hi]
        exact hprev.2.1 i
  refine ⟨hstrip_fin, ?_⟩
  obtain ⟨_, hpred, hf_ext, _⟩ := findSkewRow_spec horiz hstrip_fin
  have hskew : lam.rowLen r < fin.rowLen r := by
    have := hle_prev r
    omega
  cases horiz
  · refine le_antisymm (not_lt.mp fun hgt => by have := hf_ext r hgt; omega)
      (not_lt.mp fun hgt => by
        rw [hinc_other _ (ne_of_gt hgt), ← hunch _ (le_of_lt hgt)] at hpred
        omega)
  · refine le_antisymm (not_lt.mp fun hgt => by
        rw [hinc_other _ (ne_of_lt hgt), ← hunch _ hgt] at hpred
        omega)
      (not_lt.mp fun hgt => by have := hf_ext r hgt; omega)

private theorem pieriInsertList_inj_of_lastRow {m : ℕ} (horiz : Bool) (lam : YoungDiagram)
    (hlast : ∀ (d : ℕ) (rows : List (List (Fin m))) (h : ValidTab true rows)
      (l : List (Fin m)) (hlen : l.length = d) (_hpw : l.Pairwise (pieriRel horiz)) (hd : 0 < d),
      (insertPos true (pieriInsertList rows l.dropLast)
        (l.getLast (List.ne_nil_of_length_pos (hlen ▸ hd)))).fst =
        findSkewRow horiz (rowsToYoungDiagram rows h)
          (rowsToYoungDiagram (pieriInsertList rows l) (pieriInsertList_valid l h))) :
    ∀ (k : ℕ) (r₁ r₂ : List (List (Fin m))) (h₁ : ValidTab true r₁)
      (h₂ : ValidTab true r₂) (l₁ l₂ : List (Fin m)),
      rowsToYoungDiagram r₁ h₁ = lam → rowsToYoungDiagram r₂ h₂ = lam →
      l₁.length = k → l₂.length = k →
      l₁.Pairwise (pieriRel horiz) → l₂.Pairwise (pieriRel horiz) →
      pieriInsertList r₁ l₁ = pieriInsertList r₂ l₂ → r₁ = r₂ ∧ l₁ = l₂ := by
  intro k
  induction k with
  | zero =>
    intro r₁ r₂ _ _ l₁ l₂ _ _ hl1 hl2 _ _ heq
    rw [List.eq_nil_of_length_eq_zero hl1, List.eq_nil_of_length_eq_zero hl2] at heq ⊢
    exact ⟨heq, rfl⟩
  | succ k' ih =>
    intro r₁ r₂ h₁ h₂ l₁ l₂ hs₁ hs₂ hl1 hl2 hpw1 hpw2 heq
    have hne1 : l₁ ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hne2 : l₂ ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hsp1 := (List.dropLast_append_getLast hne1).symm
    have hsp2 := (List.dropLast_append_getLast hne2).symm
    have hf1 := hlast (k' + 1) r₁ h₁ l₁ hl1 hpw1 (Nat.succ_pos k')
    have hf2 := hlast (k' + 1) r₂ h₂ l₂ hl2 hpw2 (Nat.succ_pos k')
    rw [hs₁, rowsToYoungDiagram_eq_of_eq (h₂ := pieriInsertList_valid l₂ h₂) heq] at hf1
    rw [hs₂] at hf2
    have hr_eq := hf1.trans hf2.symm
    have hins_eq : insertP true (pieriInsertList r₁ l₁.dropLast) (l₁.getLast hne1) =
        insertP true (pieriInsertList r₂ l₂.dropLast) (l₂.getLast hne2) := by
      rw [← pieriInsertList_eq_dropLast_getLast r₁ l₁ hne1,
        ← pieriInsertList_eq_dropLast_getLast r₂ l₂ hne2, heq]
    have hun1 := unbumpFromRow_insertP true (pieriInsertList r₁ l₁.dropLast) (l₁.getLast hne1)
      (pieriInsertList_valid _ h₁)
    have hun2 := unbumpFromRow_insertP true (pieriInsertList r₂ l₂.dropLast) (l₂.getLast hne2)
      (pieriInsertList_valid _ h₂)
    rw [hins_eq, hr_eq] at hun1
    have hpair := Option.some.inj (hun1.symm.trans hun2)
    obtain ⟨hr_prev, hinit_eq⟩ := ih r₁ r₂ h₁ h₂ l₁.dropLast l₂.dropLast hs₁ hs₂
      (by simp only [List.length_dropLast, hl1]; omega)
      (by simp only [List.length_dropLast, hl2]; omega)
      (List.pairwise_append.mp (hsp1 ▸ hpw1)).1
      (List.pairwise_append.mp (hsp2 ▸ hpw2)).1
      (Prod.mk.inj hpair).1
    exact ⟨hr_prev, by rw [hsp1, hsp2, hinit_eq, (Prod.mk.inj hpair).2]⟩

private theorem pairwise_append_singleton_of_getLast {α : Type*} {R : α → α → Prop}
    {d' : ℕ} {l' : List α} (hl'_len : l'.length = d') (hl'_pw : l'.Pairwise R) (y : α)
    (hstep : ∀ (d'' : ℕ), d' = d'' + 1 →
      ∀ (hl'_ne : l' ≠ []), R (l'.getLast hl'_ne) y ∧
        (∀ a ∈ l'.dropLast, R a (l'.getLast hl'_ne) → R a y)) :
    (l' ++ [y]).Pairwise R := by
  refine List.pairwise_append.mpr ⟨hl'_pw, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
  rw [List.mem_singleton.mp hb]
  cases d' with
  | zero => exact absurd ha (by rw [List.eq_nil_of_length_eq_zero hl'_len]; exact List.not_mem_nil)
  | succ d'' =>
    have hl'_ne : l' ≠ [] := List.ne_nil_of_length_pos (by omega)
    obtain ⟨hlast, hdrop⟩ := hstep d'' rfl hl'_ne
    have hsp := (List.dropLast_append_getLast hl'_ne).symm
    rcases List.mem_append.mp (hsp ▸ ha) with hd | hs
    · exact hdrop a hd ((List.pairwise_append.mp (hsp ▸ hl'_pw)).2.2 a hd _ List.mem_cons_self)
    · exact List.mem_singleton.mp hs ▸ hlast

/-- Unified forward direction for horizontal (`horiz = true`) and vertical (`horiz = false`) Pieri
insertion. -/
private theorem pieriInsertList_forward {m : ℕ} (horiz : Bool) :
    ∀ (d : ℕ) (rows : List (List (Fin m))) (h : ValidTab true rows)
      (l : List (Fin m)) (hlen : l.length = d), l.Pairwise (pieriRel horiz) →
      let res := pieriInsertList rows l
      let hv := pieriInsertList_valid l h
      IsPieriStrip horiz (rowsToYoungDiagram rows h) (rowsToYoungDiagram res hv) d ∧
        (∀ (hd : 0 < d),
          let init := l.dropLast
          let last := l.getLast (List.ne_nil_of_length_pos (hlen ▸ hd))
          let r_last := (insertPos true (pieriInsertList rows init) last).fst
          r_last = findSkewRow horiz (rowsToYoungDiagram rows h) (rowsToYoungDiagram res hv)) := by
  intro d
  induction d with
  | zero =>
    intro rows h l hlen _
    have hl : l = [] := List.eq_nil_of_length_eq_zero hlen
    subst hl
    refine ⟨?_, fun hd => absurd hd (Nat.not_lt_zero _)⟩
    cases horiz
    · exact ⟨le_rfl, fun _ => Nat.le_succ _, rfl⟩
    · exact ⟨le_rfl, fun i => (rowsToYoungDiagram rows h).rowLen_anti _ _ (Nat.le_succ i), rfl⟩
  | succ d' ih =>
    intro rows h l hlen hpw
    have hl_ne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hl_split := (List.dropLast_append_getLast hl_ne).symm
    have hinit_len : l.dropLast.length = d' := by
      simp only [List.length_dropLast, hlen]
      omega
    obtain ⟨hstrip_prev, hext_prev⟩ :=
      ih rows h l.dropLast hinit_len (List.pairwise_append.mp (hl_split ▸ hpw)).1
    set mid := pieriInsertList rows l.dropLast
    have hmid_v : ValidTab true mid := pieriInsertList_valid l.dropLast h
    set fin := insertP true mid (l.getLast hl_ne)
    set pos := insertPos true mid (l.getLast hl_ne)
    have hfin_v : ValidTab true fin := (insertP_spec true mid (l.getLast hl_ne) hmid_v).left
    have hstep :
        IsRowStep (rowsToYoungDiagram mid hmid_v) (rowsToYoungDiagram fin hfin_v) pos.fst :=
      (pieriInsert_shape_inc mid hmid_v (l.getLast hl_ne)).2
    have hunchanged : ∀ k, (if horiz then k < pos.fst else pos.fst ≤ k) →
        (rowsToYoungDiagram rows h).rowLen k = (rowsToYoungDiagram mid hmid_v).rowLen k := by
      intro k hk
      cases d' with
      | zero =>
        simp only [rowsToYoungDiagram_rowLen, mid, List.eq_nil_of_length_eq_zero hinit_len,
          pieriInsertList, List.foldl_nil]
      | succ d'' =>
        have hinit_ne : l.dropLast ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hmid_eq := pieriInsertList_eq_dropLast_getLast rows l.dropLast hinit_ne
        have hrel := (List.pairwise_append.mp (hl_split ▸ hpw)).2.2 _
          (List.getLast_mem hinit_ne) _ List.mem_cons_self
        have hr_prev_eq := hext_prev (Nat.succ_pos d'')
        cases horiz
        · have hbump := insertPos_colRel_comparison true (pieriInsertList rows l.dropLast.dropLast)
            (l.dropLast.getLast hinit_ne) (l.getLast hl_ne)
            (pieriInsertList_valid _ h).left.left hrel
          have hr_gt : findSkewRow false (rowsToYoungDiagram rows h)
              (rowsToYoungDiagram mid hmid_v) < pos.fst :=
            hr_prev_eq ▸ (by simpa only [pos, mid, hmid_eq] using hbump.1)
          exact (findSkewRow_spec false hstrip_prev).2.2.1 k (lt_of_lt_of_le hr_gt hk)
        · have hbump := insertPos_path_comparison true (pieriInsertList rows l.dropLast.dropLast)
            (l.dropLast.getLast hinit_ne) (l.getLast hl_ne) (pieriInsertList_valid _ h) hrel
          have hr_le : pos.fst ≤ findSkewRow true (rowsToYoungDiagram rows h)
              (rowsToYoungDiagram mid hmid_v) :=
            hr_prev_eq ▸ (by simpa only [pos, mid, hmid_eq] using hbump.1)
          exact (findSkewRow_spec true hstrip_prev).2.2.1 k (lt_of_lt_of_le hk hr_le)
    obtain ⟨hstrip_fin, hfind_fin⟩ := isPieriStrip_step_fwd horiz hstrip_prev hstep hunchanged
    have hshape_eq := rowsToYoungDiagram_eq_of_eq (h₁ := pieriInsertList_valid l h)
      (h₂ := hfin_v) (pieriInsertList_eq_dropLast_getLast rows l hl_ne)
    exact ⟨hshape_eq ▸ hstrip_fin, fun _ => hshape_eq.symm ▸ hfind_fin⟩

private theorem pieriUninsert_corner_step {m : ℕ} (rows : List (List (Fin m)))
    (h : ValidTab true rows) (r : ℕ) (hr_lt : r < (rowsToYoungDiagram rows h).colLen 0)
    (hr_corner : (rowsToYoungDiagram rows h).rowLen (r + 1) <
      (rowsToYoungDiagram rows h).rowLen r) :
    ∃ (prev : List (List (Fin m))) (y : Fin m) (hprev_v : ValidTab true prev),
      insertP true prev y = rows ∧
      insertPos true prev y = (r, (rowsToYoungDiagram rows h).rowLen r - 1) ∧
      IsRowStep (rowsToYoungDiagram prev hprev_v) (rowsToYoungDiagram rows h) r := by
  have hr_rows : r < rows.length := by simpa only [rowsToYoungDiagram_colLen_zero] using hr_lt
  have hrow_r : (rowsToYoungDiagram rows h).rowLen r = rows[r].length := by
    rw [rowsToYoungDiagram_rowLen, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hr_rows, Option.getD_some]
  have hr_corner_rows : ∀ h1 : r + 1 < rows.length, rows[r + 1].length < rows[r].length :=
    fun h1 => by
    rw [rowsToYoungDiagram_rowLen, rowsToYoungDiagram_rowLen] at hr_corner
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_rows,
      List.getElem?_eq_getElem h1, Option.getD_some] using hr_corner
  obtain ⟨prev, y, _, hprev_v, hins_prev, hpos_prev, _⟩ :=
    unbumpFromRow_spec true r rows h hr_rows hr_corner_rows
  have hstep := (pieriInsert_shape_inc prev hprev_v y).2
  rw [rowsToYoungDiagram_eq_of_eq (h₂ := h) hins_prev, congrArg Prod.fst hpos_prev] at hstep
  exact ⟨prev, y, hprev_v, hins_prev, hrow_r.symm ▸ hpos_prev, hstep⟩

private theorem isPieriStrip_peel_prev {horiz : Bool} {lam mu prev : YoungDiagram} {d' r : ℕ}
    (hstrip : IsPieriStrip horiz lam mu (d' + 1)) (hr_eq : r = findSkewRow horiz lam mu)
    (hstep : IsRowStep prev mu r) :
    IsPieriStrip horiz lam prev d' ∧
    ∀ d'' : ℕ, d' = d'' + 1 →
      if horiz then r ≤ findSkewRow true lam prev else findSkewRow false lam prev < r := by
  obtain ⟨hinc_r, hinc_other, hinc_sz⟩ := hstep
  obtain ⟨_, hr_skew, hr_ext, _⟩ := findSkewRow_spec horiz hstrip
  rw [← hr_eq] at hr_skew hr_ext
  have hle_prev : lam ≤ prev := le_iff_forall_rowLen_le.mpr fun i => by
    by_cases hi : i = r
    · subst hi
      omega
    · exact (hinc_other i hi) ▸ isPieriStrip_rowLen_le hstrip i
  have hprev : IsPieriStrip horiz lam prev d' := by
    cases horiz
    · refine ⟨hle_prev, fun i => ?_, by have := hstrip.2.2; omega⟩
      by_cases hi : i = r
      · have := hstrip.2.1 r
        rw [hi]
        omega
      · exact (hinc_other i hi) ▸ hstrip.2.1 i
    · refine ⟨hle_prev, fun i => ?_, by have := hstrip.2.2; omega⟩
      by_cases hi : i + 1 = r
      · have := hstrip.2.1 i
        rw [← hi] at hinc_r
        omega
      · exact (hinc_other (i + 1) hi) ▸ hstrip.2.1 i
  refine ⟨hprev, fun d'' hd => ?_⟩
  subst hd
  cases horiz
  · have hlt_p := (findSkewRow_spec false hprev).2.1
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
    · rw [← heq] at hlt_p
      have := hstrip.2.1 r
      omega
    · rw [← hinc_other _ (ne_of_gt hgt), ← hr_ext _ hgt] at hlt_p
      exact lt_irrefl _ hlt_p
  · have hlt_s := (findSkewRow_spec true hprev).2.1
    by_contra hlt_p
    rw [← hinc_other _ (ne_of_lt (not_le.mp hlt_p)), ← hr_ext _ (not_le.mp hlt_p)] at hlt_s
    exact lt_irrefl _ hlt_s

/-- Unified backward direction for horizontal (`horiz = true`) and vertical (`horiz = false`) Pieri
uninsertion. -/
private theorem pieriUninsert_backward {m : ℕ} (horiz : Bool) (lam : YoungDiagram) :
    ∀ (d : ℕ) (rows : List (List (Fin m))) (h : ValidTab true rows),
      IsPieriStrip horiz lam (rowsToYoungDiagram rows h) d →
      ∃ (base : List (List (Fin m))) (hb : ValidTab true base) (l : List (Fin m)),
        rowsToYoungDiagram base hb = lam ∧
        l.length = d ∧
        l.Pairwise (pieriRel horiz) ∧
        pieriInsertList base l = rows
  | 0, rows, h, hstrip =>
    ⟨rows, h, [], eq_of_rowLen_le_and_card_eq (isPieriStrip_rowLen_le hstrip)
      (isPieriStrip_card hstrip), rfl, List.Pairwise.nil, rfl⟩
  | d' + 1, rows, h, hstrip => by
    set mu := rowsToYoungDiagram rows h
    set r := findSkewRow horiz lam mu
    obtain ⟨hr_lt, hr_skew, _, hr_corner⟩ := findSkewRow_spec horiz hstrip
    obtain ⟨prev, y, hprev_v, hins_prev, hpos_prev, hstep⟩ :=
      pieriUninsert_corner_step rows h r hr_lt hr_corner
    obtain ⟨hstrip_prev, hpeel_ext⟩ := isPieriStrip_peel_prev hstrip rfl hstep
    obtain ⟨base, hbase_v, l', hbase_eq, hl'_len, hl'_pw, hl'_ins⟩ :=
      pieriUninsert_backward horiz lam d' prev hprev_v hstrip_prev
    have hl_pw : (l' ++ [y]).Pairwise (pieriRel horiz) := by
      refine pairwise_append_singleton_of_getLast hl'_len hl'_pw y fun d'' hd' hl'_ne => ?_
      subst hd'
      let base_mid := pieriInsertList base l'.dropLast
      let x := l'.getLast hl'_ne
      have hbm_v : ValidTab true base_mid := pieriInsertList_valid l'.dropLast hbase_v
      have hprev_eq : prev = insertP true base_mid x :=
        hl'_ins ▸ pieriInsertList_eq_dropLast_getLast base l' hl'_ne
      have hr_prev_eq : (insertPos true base_mid x).fst =
          findSkewRow horiz lam (rowsToYoungDiagram prev hprev_v) := by
        have hf := (pieriInsertList_forward horiz (d'' + 1) base hbase_v l' hl'_len hl'_pw).2
          (Nat.succ_pos d'')
        rwa [hbase_eq, rowsToYoungDiagram_eq_of_eq (h₁ := pieriInsertList_valid l' hbase_v)
          (h₂ := hprev_v) hl'_ins] at hf
      have hlast_rel : pieriRel horiz x y := by
        by_contra hnot
        have hext := hpeel_ext d'' rfl
        cases horiz
        · have hhb := (insertPos_path_comparison true base_mid x y hbm_v (not_lt.mp hnot)).1
          have hr_y : (insertPos true prev y).fst = r := congrArg Prod.fst hpos_prev
          have hr_le : r ≤ (insertPos true base_mid x).fst :=
            hr_y ▸ (by simpa only [← hprev_eq] using hhb)
          change findSkewRow false lam (rowsToYoungDiagram prev hprev_v) < r at hext
          omega
        · have hvb := insertPos_colRel_comparison true base_mid x y hbm_v.left.left (not_le.mp hnot)
          obtain ⟨hcol_bm, hinc_bm, _, _⟩ := pieriInsert_shape_inc base_mid hbm_v x
          rw [rowsToYoungDiagram_eq_of_eq (h₂ := hprev_v) hprev_eq.symm] at hinc_bm
          have hcol_y : (insertPos true prev y).snd = mu.rowLen r - 1 := congrArg Prod.snd hpos_prev
          have hc_le : (insertPos true prev y).snd ≤ (insertPos true base_mid x).snd := by
            simpa only [← hprev_eq] using hvb.2
          have hinc_r : mu.rowLen r = (rowsToYoungDiagram prev hprev_v).rowLen r + 1 := hstep.1
          change r ≤ findSkewRow true lam (rowsToYoungDiagram prev hprev_v) at hext
          rcases eq_or_lt_of_le (hr_prev_eq ▸ hext) with heq_r | hgt_r
          · rw [← heq_r] at hinc_bm hcol_bm
            omega
          · have hprev_le : (rowsToYoungDiagram prev hprev_v).rowLen
                (insertPos true base_mid x).fst ≤ mu.rowLen (r + 1) :=
              (hstep.2.1 _ (ne_of_gt hgt_r)) ▸ mu.rowLen_anti _ _ (Nat.succ_le_of_lt hgt_r)
            have hle_lam : mu.rowLen (r + 1) ≤ lam.rowLen r := hstrip.2.1 r
            change lam.rowLen r < mu.rowLen r at hr_skew
            omega
      exact ⟨hlast_rel, fun _ _ ha => pieriRel_trans ha hlast_rel⟩
    exact ⟨base, hbase_v, l' ++ [y], hbase_eq,
      by rw [List.length_append, List.length_singleton, hl'_len], hl_pw,
      (pieriInsertList_append base l' [y]).trans (hl'_ins ▸ hins_prev)⟩

private theorem sigma_rowsToSSYT_eq {m n : ℕ} {rows : List (List (Fin m))}
    (hv : ValidTab true rows) (hcard : (rowsToYoungDiagram rows hv).card = n)
    (q : Σ p : Nat.Partition n, FinSSYT (YoungDiagram.ofPartition p) m)
    (hrows : rows = ssytToRows q.snd) :
    (⟨(rowsToYoungDiagram rows hv).toPartition hcard, rowsToSSYT rows hv (by
      rw [YoungDiagram.ofPartition_toPartition hcard, rowsToYoungDiagram_rowLens])⟩ :
      Σ p : Nat.Partition n, FinSSYT (YoungDiagram.ofPartition p) m) = q := by
  rcases q with ⟨part, U⟩
  have hpart : (rowsToYoungDiagram rows hv).toPartition hcard = part :=
    YoungDiagram.equivPartition.symm.injective (Subtype.ext (by
      change YoungDiagram.ofPartition _ = YoungDiagram.ofPartition part
      rw [YoungDiagram.ofPartition_toPartition]
      exact (rowsToYoungDiagram_eq_of_eq hrows).trans (rowsToYoungDiagram_ssytToRows U)))
  refine Sigma.ext hpart ?_
  have hU : ∀ (p₁ p₂ : Nat.Partition n) (hp : p₁ = p₂)
      (A : FinSSYT (YoungDiagram.ofPartition p₁) m)
      (B : FinSSYT (YoungDiagram.ofPartition p₂) m), ssytToRows A = ssytToRows B → HEq A B := by
    rintro _ _ rfl A B hEq
    exact heq_of_eq (by rw [← rowsToSSYT_ssytToRows A, ← rowsToSSYT_ssytToRows B]; congr 1)
  exact hU _ _ hpart _ U (by rw [ssytToRows_rowsToSSYT, hrows])

private theorem schurPoly_mul_sum_eq_sum_strip {α : Type*} (R : Type u) [CommRing R]
    (m : ℕ) (horiz : Bool) (lam : YoungDiagram) (d : ℕ) (S : Finset α)
    (toList : α → List (Fin m)) (monom : α → MvPolynomial (Fin m) R)
    [DecidablePred fun p : Nat.Partition (lam.card + d) =>
      IsPieriStrip horiz lam (YoungDiagram.ofPartition p) d]
    (hspec : ∀ x ∈ S, (toList x).length = d ∧ (toList x).Pairwise (pieriRel horiz) ∧
      monom x = MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm fun a : Fin m => (toList x).count a) 1)
    (hinj_list : ∀ x₁ ∈ S, ∀ x₂ ∈ S, toList x₁ = toList x₂ → x₁ = x₂)
    (hsurj_list : ∀ l : List (Fin m), l.length = d → l.Pairwise (pieriRel horiz) →
      ∃ x ∈ S, toList x = l) :
    schurPoly R m lam * ∑ x ∈ S, monom x =
      ∑ p ∈ (Finset.univ : Finset (Nat.Partition (lam.card + d))).filter
          (fun p => IsPieriStrip horiz lam (YoungDiagram.ofPartition p) d),
        schurPoly R m (YoungDiagram.ofPartition p) := by
  have hfwd : ∀ (T : FinSSYT lam m) (x : α), x ∈ S →
      IsPieriStrip horiz lam
        (rowsToYoungDiagram (pieriInsertList (ssytToRows T) (toList x))
          (pieriInsertList_valid (toList x) (ssytToRows_valid T))) d := fun T x hx => by
    have hs := (pieriInsertList_forward horiz d (ssytToRows T) (ssytToRows_valid T)
      (toList x) (hspec x hx).1 (hspec x hx).2.1).1
    rwa [rowsToYoungDiagram_ssytToRows] at hs
  simp_rw [schurPoly_eq_sum_finSSYT, Finset.sum_mul, Finset.mul_sum, Finset.sum_sigma']
  refine Finset.sum_bij
    (fun (p : Σ _ : FinSSYT lam m, α) hp =>
      let rows' := pieriInsertList (ssytToRows p.fst) (toList p.snd)
      let hv' := pieriInsertList_valid (toList p.snd) (ssytToRows_valid p.fst)
      let hcard := isPieriStrip_card (hfwd p.fst p.snd (Finset.mem_sigma.mp hp).2)
      ⟨(rowsToYoungDiagram rows' hv').toPartition hcard, rowsToSSYT rows' hv' (by
        rw [YoungDiagram.ofPartition_toPartition hcard, rowsToYoungDiagram_rowLens])⟩)
    (fun p hp => by
      simp only [Finset.mem_sigma, Finset.mem_univ, and_true, Finset.mem_filter, true_and,
        YoungDiagram.ofPartition_toPartition]
      exact hfwd p.fst p.snd (Finset.mem_sigma.mp hp).2) ?_ ?_ ?_
  · intro p₁ hp₁ p₂ hp₂ hEq
    have hrows_eq : pieriInsertList (ssytToRows p₁.fst) (toList p₁.snd) =
        pieriInsertList (ssytToRows p₂.fst) (toList p₂.snd) := by
      simpa only [ssytToRows_rowsToSSYT] using congrArg
        (fun q : Σ part : Nat.Partition (lam.card + d), FinSSYT (YoungDiagram.ofPartition part) m =>
          ssytToRows q.snd) hEq
    have hx₁ := (Finset.mem_sigma.mp hp₁).2
    have hx₂ := (Finset.mem_sigma.mp hp₂).2
    obtain ⟨hr_eq, hl_eq⟩ := pieriInsertList_inj_of_lastRow horiz lam
      (fun k rows h l hlen hpw hk => (pieriInsertList_forward horiz k rows h l hlen hpw).2 hk)
      d (ssytToRows p₁.fst) (ssytToRows p₂.fst)
      (ssytToRows_valid p₁.fst) (ssytToRows_valid p₂.fst) (toList p₁.snd) (toList p₂.snd)
      (rowsToYoungDiagram_ssytToRows p₁.fst) (rowsToYoungDiagram_ssytToRows p₂.fst)
      (hspec p₁.snd hx₁).1 (hspec p₂.snd hx₂).1 (hspec p₁.snd hx₁).2.1
      (hspec p₂.snd hx₂).2.1 hrows_eq
    have hT_eq : p₁.fst = p₂.fst := by
      rw [← rowsToSSYT_ssytToRows p₁.fst, ← rowsToSSYT_ssytToRows p₂.fst]
      congr 1
    exact Sigma.ext hT_eq (heq_of_eq (hinj_list p₁.snd hx₁ p₂.snd hx₂ hl_eq))
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hq
    obtain ⟨base, hbase_v, l, hbase_eq, hl_len, hl_pw, hl_ins⟩ :=
      pieriUninsert_backward horiz lam d (ssytToRows q.snd) (ssytToRows_valid q.snd)
        ((rowsToYoungDiagram_ssytToRows q.snd).symm ▸ hq)
    obtain ⟨x, hxS, hx_eq⟩ := hsurj_list l hl_len hl_pw
    let T : FinSSYT lam m := rowsToSSYT base hbase_v
      ((rowsToYoungDiagram_rowLens _ _).symm.trans (congrArg YoungDiagram.rowLens hbase_eq))
    refine ⟨⟨T, x⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hxS⟩,
      sigma_rowsToSSYT_eq _ _ q (by dsimp only [T]; rw [ssytToRows_rowsToSSYT, hx_eq, hl_ins])⟩
  · intro p hp
    dsimp only
    rw [MvPolynomial.prod_X_eq_monomial_count Finset.univ p.fst.val,
      MvPolynomial.prod_X_eq_monomial_count Finset.univ,
      (hspec p.snd (Finset.mem_sigma.mp hp).2).2.2, MvPolynomial.monomial_mul_monomial, one_mul]
    refine congrArg (fun e => MvPolynomial.monomial e (1 : R)) (Finsupp.ext fun a => ?_)
    change finSSYTCount p.fst.val a + (toList p.snd).count a = finSSYTCount _ a
    rw [finSSYTCount_eq_flatten_count p.fst a, finSSYTCount_eq_flatten_count _ a,
      ssytToRows_rowsToSSYT, pieriInsertList_count (toList p.snd) (ssytToRows_valid p.fst) a]

private theorem exists_monotone_ofFn_of_pairwise {m d : ℕ} {l : List (Fin m)}
    (hlen : l.length = d) (hpw : l.Pairwise (· ≤ ·)) :
    ∃ f : Fin d → Fin m, (∀ a b : Fin d, a ≤ b → f a ≤ f b) ∧ List.ofFn f = l := by
  let f : Fin d → Fin m := fun i => l[i.val]'(hlen.symm ▸ i.isLt)
  refine ⟨f, fun a b hab => ?_, List.ext_getElem (by rw [List.length_ofFn, hlen])
    fun i _ _ => by simp only [f, List.getElem_ofFn]⟩
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hpw a.val b.val _ _ hlt

private theorem hsymm_eq_sum_monotone (R : Type u) [CommRing R] (m d : ℕ) :
    MvPolynomial.hsymm (Fin m) R d =
      ∑ f ∈ (Finset.univ : Finset (Fin d → Fin m)).filter
          (fun f => ∀ a b : Fin d, a ≤ b → f a ≤ f b),
        ∏ r : Fin d, MvPolynomial.X (f r) := by
  unfold MvPolynomial.hsymm
  symm
  refine Finset.sum_bij
    (fun (f : Fin d → Fin m) _ => (⟨Multiset.ofList (List.ofFn f), by simp⟩ : Sym (Fin m) d))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro f₁ hf₁ f₂ hf₂ hEq
    have hperm : (List.ofFn f₁).Perm (List.ofFn f₂) :=
      Multiset.coe_eq_coe.mp (congrArg Subtype.val hEq)
    exact List.ofFn_injective (hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
      (List.pairwise_ofFn.mpr fun _ _ h => (Finset.mem_filter.mp hf₁).2 _ _ h.le)
      (List.pairwise_ofFn.mpr fun _ _ h => (Finset.mem_filter.mp hf₂).2 _ _ h.le))
  · intro s _
    obtain ⟨f, hmono, hofFn⟩ := exists_monotone_ofFn_of_pairwise (d := d)
      (by rw [Multiset.length_sort]; exact s.prop) (Multiset.pairwise_sort s.val (· ≤ ·))
    refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmono⟩, Subtype.ext ?_⟩
    change Multiset.ofList (List.ofFn f) = s.val
    rw [hofFn]
    exact Multiset.sort_eq s.val (· ≤ ·)
  · intro f _
    change (∏ r : Fin d, (MvPolynomial.X (f r) : MvPolynomial (Fin m) R)) =
      ((Multiset.ofList (List.ofFn f)).map MvPolynomial.X).prod
    have hmap : (List.ofFn f).map (MvPolynomial.X (R := R)) =
        List.ofFn (fun r : Fin d => (MvPolynomial.X (f r) : MvPolynomial (Fin m) R)) :=
      List.ext_getElem (by simp only [List.length_map, List.length_ofFn]) fun i _ _ => by
        simp only [List.getElem_map, List.getElem_ofFn]
    rw [Multiset.map_coe, Multiset.prod_coe, hmap, List.prod_ofFn]

end PieriPrivate

public section

/-! ### 2. Horizontal and vertical Pieri rules -/

/-- M. Pieri's (1893) horizontal rule against Mathlib's `MvPolynomial.hsymm` over every
commutative ring `R`. -/
theorem pieri_horizontal_schur (R : Type u) [CommRing R] (m : ℕ) (lam : YoungDiagram) (d : ℕ) :
    schurPoly R m lam * MvPolynomial.hsymm (Fin m) R d =
      ∑ mu ∈ (Finset.univ : Finset (Nat.Partition (lam.card + d))).filter
          (fun p => IsHorizStrip lam (YoungDiagram.ofPartition p) d),
        schurPoly R m (YoungDiagram.ofPartition mu) := by
  rw [hsymm_eq_sum_monotone]
  refine schurPoly_mul_sum_eq_sum_strip R m true lam d _ List.ofFn
    (fun f => ∏ i : Fin d, (MvPolynomial.X (f i) : MvPolynomial (Fin m) R))
    (fun f hf => ?_) (fun _ _ _ _ h => List.ofFn_injective h)
    (fun l hl_len hl_pw => by
      obtain ⟨f, hmono, hofFn⟩ := exists_monotone_ofFn_of_pairwise hl_len hl_pw
      exact ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmono⟩, hofFn⟩)
  refine ⟨List.length_ofFn,
    List.pairwise_ofFn.mpr fun _ _ h => (Finset.mem_filter.mp hf).2 _ _ h.le, ?_⟩
  rw [MvPolynomial.prod_X_eq_monomial_count Finset.univ f]
  apply congrArg (fun e => MvPolynomial.monomial e (1 : R))
  ext a
  exact (List.count_ofFn f a).symm

/-- M. Pieri's (1893) vertical rule against Mathlib's `MvPolynomial.esymm` over every
commutative ring `R`. -/
theorem pieri_vertical_schur (R : Type u) [CommRing R] (m : ℕ) (lam : YoungDiagram) (d : ℕ) :
    schurPoly R m lam * MvPolynomial.esymm (Fin m) R d =
      ∑ mu ∈ (Finset.univ : Finset (Nat.Partition (lam.card + d))).filter
          (fun p => IsVertStrip lam (YoungDiagram.ofPartition p) d),
        schurPoly R m (YoungDiagram.ofPartition mu) := by
  unfold MvPolynomial.esymm
  refine schurPoly_mul_sum_eq_sum_strip R m false lam d _ (fun s => s.sort (· ≥ ·))
    (fun s => ∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin m) R))
    (fun s hs => ?_)
    (fun s₁ _ s₂ _ h => Finset.ext fun a => by
      rw [← Finset.mem_sort (· ≥ ·), ← Finset.mem_sort (· ≥ ·), h])
    (fun l hl_len hl_pw =>
      ⟨l.toFinset,
        Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _,
            (List.toFinset_card_of_nodup hl_pw.sortedGT.nodup).trans hl_len⟩,
        hl_pw.sortedGT.sort_toFinset⟩)
  refine ⟨(Finset.length_sort (· ≥ ·)).trans (Finset.mem_powersetCard.mp hs).2,
    (Finset.sortedGT_sort s).pairwise, ?_⟩
  rw [MvPolynomial.prod_X_eq_monomial_indicator s]
  apply congrArg (fun e => MvPolynomial.monomial e (1 : R))
  ext a
  change (if a ∈ s then 1 else 0) = (s.sort (· ≥ ·)).count a
  rw [(Finset.sort_nodup s (· ≥ ·)).count]
  simp only [Finset.mem_sort]

end

end Cslib.Combinatorics.PieriAndKostkaSchurBasis
