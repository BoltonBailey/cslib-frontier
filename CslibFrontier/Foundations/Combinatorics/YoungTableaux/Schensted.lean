/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.YoungTableaux.Basic
public import Mathlib.Order.Defs.LinearOrder

import Mathlib.Data.List.Basic

/-!
# Parametric Schensted Row-Bumping and Reverse-Bumping Engine

Pure-Mathlib, strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`,
`assert_not_exists Complex`) `strict : Bool`-parameterized Schensted row-bumping and reverse-bumping
engine shared by `YoungTableaux.RSK` (standard and dual RSK) and
`SymmetricFunctions.BenderKnuthPieriRulesAndKostkaSchurBasis` (horizontal and vertical Pieri
bijections).

## Main definitions

* `bumpRow`, `unbumpRow`, `bumpIdx`: single-row Schensted bumping, reverse bumping, and bump index.
* `insertP`, `insertPos`, `rskInsertStep`, `appendAtRow`, `unbumpFromRow`: multi-row tableau
  insertion, terminal box location, `(P, Q)` insertion step, and reverse bumping.

## Main results

* `bumpRow_spec`, `insertP_spec`, `insertP_sum_length`, `unbumpFromRow_insertP`,
  `unbumpFromRow_spec`: shape, validity, length, and inverse specifications.
* `insertPos_path_comparison`, `insertPos_colRel_comparison`: horizontal and vertical bumping-path
  comparison lemmas used for Pieri rules and Q-tableau invariants.

## References

* C. Schensted, *Longest increasing and decreasing subsequences*, Canad. J. Math. 13 (1961),
  179–191.
* [D. E. Knuth, *The Art of Computer Programming*, Vol. 3][Knuth1998]
* [R. P. Stanley, *Enumerative Combinatorics*, Vol. 2][Stanley1999]
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Combinatorics.YoungTableaux

/-! ### 1. Single-row bumping, unbumping, and `rskInsertStep` -/

/-- Single-row Schensted bumping (`strict = true` bumps leftmost `y > x`; `strict = false` bumps
leftmost `y ≥ x`). -/
@[expose] def bumpRow {α : Type*} [LinearOrder α] (strict : Bool) (x : α) :
    List α → List α × Option α
  | [] => ([x], none)
  | y :: ys =>
    if (if strict then decide (x < y) else decide (x ≤ y)) then
      (x :: ys, some y)
    else
      let res := bumpRow strict x ys
      (y :: res.fst, res.snd)

/-- Single-row inverse Schensted unbumping (replaces rightmost `z < y` resp. `z ≤ y`). -/
@[expose] def unbumpRow {α : Type*} [LinearOrder α] (strict : Bool) (y : α) :
    List α → Option (List α × α)
  | [] => none
  | z :: zs =>
    match unbumpRow strict y zs with
    | some res => some (z :: res.fst, res.snd)
    | none =>
      if (if strict then decide (z < y) else decide (z ≤ y)) then
        some (y :: zs, z)
      else
        none

/-- Single RSK insertion step updating the `(P, Q)` list-tableau pair with `(q, p)`. -/
@[expose] def rskInsertStep {α β : Type*} [LinearOrder α] (strict : Bool) :
    List (List α) → List (List β) → β → α → List (List α) × List (List β)
  | [], _, q, p => ([[p]], [[q]])
  | rP :: restP, [], q, p =>
    let b := bumpRow strict p rP
    match b.snd with
    | none => (b.fst :: restP, [[q]])
    | some p' =>
      let recRes := rskInsertStep strict restP [] q p'
      (b.fst :: recRes.fst, [] :: recRes.snd)
  | rP :: restP, rQ :: restQ, q, p =>
    let b := bumpRow strict p rP
    match b.snd with
    | none => (b.fst :: restP, (rQ ++ [q]) :: restQ)
    | some p' =>
      let recRes := rskInsertStep strict restP restQ q p'
      (b.fst :: recRes.fst, rQ :: recRes.snd)

/-- Transitivity of `rowRel strict`. -/
theorem rowRel_trans {α : Type*} [LinearOrder α] {strict : Bool} {a b c : α}
    (h1 : rowRel strict a b) (h2 : rowRel strict b c) : rowRel strict a c :=
  match strict with | false => lt_trans h1 h2 | true => le_trans h1 h2

private theorem decide_colRel_eq {α : Type*} [LinearOrder α] (strict : Bool) (a b : α) :
    (if strict then decide (a < b) else decide (a ≤ b)) = decide (colRel strict a b) := by
  cases strict <;> simp [colRel]

private theorem not_colRel_iff {α : Type*} [LinearOrder α] (strict : Bool) (a b : α) :
    ¬ colRel strict a b ↔ rowRel strict b a := by
  cases strict <;> simp [colRel, rowRel]

private theorem le_of_colRel {α : Type*} [LinearOrder α] {strict : Bool} {a b : α}
    (h : colRel strict a b) : a ≤ b :=
  match strict with | false => h | true => le_of_lt h

private theorem colRel_of_rowRel_colRel {α : Type*} [LinearOrder α] {strict : Bool} {a b c : α}
    (h1 : rowRel strict a b) (h2 : colRel strict b c) : colRel strict a c :=
  match strict with
  | false => le_of_lt (lt_of_lt_of_le h1 h2)
  | true => lt_of_le_of_lt h1 h2

private theorem colRel_of_colRel_rowRel {α : Type*} [LinearOrder α] {strict : Bool} {a b c : α}
    (h1 : colRel strict a b) (h2 : rowRel strict b c) : colRel strict a c :=
  match strict with
  | false => le_of_lt (lt_of_le_of_lt h1 h2)
  | true => lt_of_lt_of_le h1 h2

private theorem colRel_of_le {α : Type*} [LinearOrder α] {strict : Bool} {a' a b b' : α}
    (ha : a' ≤ a) (h : colRel strict a b) (hb : b ≤ b') : colRel strict a' b' :=
  match strict with
  | false => ha.trans (h.trans hb)
  | true => lt_of_le_of_lt ha (lt_of_lt_of_le h hb)

private theorem rowRel_of_le {α : Type*} [LinearOrder α] {strict : Bool} {a' a b b' : α}
    (ha : a' ≤ a) (h : rowRel strict a b) (hb : b ≤ b') : rowRel strict a' b' :=
  match strict with
  | false => lt_of_le_of_lt ha (lt_of_lt_of_le h hb)
  | true => ha.trans (h.trans hb)

private theorem list_getElem_split_ne {α : Type*} {row row' pre suf : List α} {x y : α}
    (h1 : row = pre ++ y :: suf) (h2 : row' = pre ++ x :: suf)
    {c : ℕ} (hc : c < row.length) (hc' : c < row'.length) (hne : c ≠ pre.length) :
    row'[c]'hc' = row[c]'hc := by
  subst h1 h2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simp [List.getElem_append_left hlt]
  · obtain ⟨d, hd⟩ : ∃ d, c - pre.length = d + 1 := ⟨c - pre.length - 1, by omega⟩
    simp [List.getElem_append_right (le_of_lt hgt), hd]

/-- Index at which `bumpRow strict x row` inserts or bumps `x`. -/
@[expose] def bumpIdx {α : Type*} [LinearOrder α] (strict : Bool) (x : α) : List α → ℕ
  | [] => 0
  | y :: ys => if colRel strict x y then 0 else 1 + bumpIdx strict x ys

/-- `bumpIdx strict x row` is bounded by `row.length`. -/
theorem bumpIdx_le_length {α : Type*} [LinearOrder α] (strict : Bool) (x : α)
    (row : List α) : bumpIdx strict x row ≤ row.length := by
  induction row with
  | nil => exact le_rfl
  | cons y ys ih =>
    simp only [bumpIdx, List.length_cons]
    split_ifs <;> omega

private theorem bumpRow_split {α : Type*} [LinearOrder α] (strict : Bool) (x : α) (row : List α) :
    match bumpRow strict x row with
    | (row', none) =>
      row' = row ++ [x] ∧ bumpIdx strict x row = row.length ∧ ∀ z ∈ row, rowRel strict z x
    | (row', some y) =>
      ∃ pre suf : List α, (row = pre ++ y :: suf ∧ row' = pre ++ x :: suf) ∧
        pre.length = bumpIdx strict x row ∧ colRel strict x y ∧ ∀ z ∈ pre, rowRel strict z x := by
  induction row with
  | nil => simp [bumpRow, bumpIdx]
  | cons y ys ih =>
    simp only [bumpRow, bumpIdx, decide_colRel_eq]
    by_cases hxy : colRel strict x y
    · simp only [hxy, decide_true, ↓reduceIte]
      exact ⟨[], ys, ⟨rfl, rfl⟩, rfl, trivial, fun _ h => by simp at h⟩
    · simp only [hxy, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hyx : rowRel strict y x := (not_colRel_iff strict x y).mp hxy
      cases h : bumpRow strict x ys with
      | mk r' out =>
        rw [h] at ih
        cases out with
        | none =>
          obtain ⟨rfl, hidx, hall⟩ := ih
          exact ⟨rfl, by simp [hidx, Nat.add_comm], List.forall_mem_cons.mpr ⟨hyx, hall⟩⟩
        | some b =>
          obtain ⟨pre, suf, heq, hlen, hrest⟩ := ih
          exact ⟨y :: pre, suf, ⟨by simp [heq.1], congrArg (y :: ·) heq.2⟩,
            by simp [hlen, Nat.add_comm], hrest.1, List.forall_mem_cons.mpr ⟨hyx, hrest.2⟩⟩

/-- Length of the updated row after `bumpRow`. -/
theorem bumpRow_fst_length {α : Type*} [LinearOrder α] (strict : Bool) (x : α)
    (row : List α) :
    (bumpRow strict x row).fst.length =
      if (bumpRow strict x row).snd.isNone then row.length + 1 else row.length := by
  induction row with
  | nil => rfl
  | cons y ys ih =>
    simp only [bumpRow, decide_colRel_eq]
    split_ifs <;> simp_all

private theorem bumpRow_count {α : Type*} [LinearOrder α] (strict : Bool) (x : α)
    (row : List α) (a : α) :
    (bumpRow strict x row).fst.count a +
      (match (bumpRow strict x row).snd with | none => 0 | some y => if y = a then 1 else 0) =
      row.count a + (if x = a then 1 else 0) := by
  induction row with
  | nil => by_cases h : x = a <;> simp [bumpRow, h]
  | cons y ys ih =>
    simp only [bumpRow, decide_colRel_eq]
    by_cases h : colRel strict x y
    · simp only [h, decide_true, ↓reduceIte, List.count_cons, beq_iff_eq]
      omega
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, List.count_cons, beq_iff_eq]
      omega

private theorem bumpRow_fst_getElem_bumpIdx {α : Type*} [LinearOrder α] (strict : Bool) (x : α)
    (row : List α) :
    ∃ h : bumpIdx strict x row < (bumpRow strict x row).fst.length,
      (bumpRow strict x row).fst[bumpIdx strict x row]'h = x := by
  have hs := bumpRow_split strict x row
  cases hb : bumpRow strict x row with
  | mk r' out =>
    rw [hb] at hs
    cases out with
    | none => exact ⟨by simp [hs.1, hs.2.1], by simp [hs.1, hs.2.1]⟩
    | some y =>
      obtain ⟨pre, suf, heq, hlen, _⟩ := hs
      exact ⟨by simp [heq.2, ← hlen], by simp [heq.2, ← hlen]⟩

/-- Entries of `(bumpRow strict x row).fst` outside `bumpIdx strict x row` are unchanged. -/
theorem bumpRow_fst_getElem_ne {α : Type*} [LinearOrder α] (strict : Bool) (x : α)
    (row : List α) {c : ℕ} (hc : c < row.length) (hc' : c < (bumpRow strict x row).fst.length)
    (hne : c ≠ bumpIdx strict x row) :
    (bumpRow strict x row).fst[c]'hc' = row[c]'hc := by
  have hs := bumpRow_split strict x row
  revert hc'
  cases hb : bumpRow strict x row with
  | mk r' out =>
    intro hc'
    rw [hb] at hs
    cases out with
    | none => simp [hs.1, List.getElem_append_left hc]
    | some y =>
      obtain ⟨_, _, heq, hlen, _⟩ := hs
      exact list_getElem_split_ne heq.1 heq.2 hc hc' (hlen.symm ▸ hne)

private theorem bumpRow_some_spec {α : Type*} [LinearOrder α] {strict : Bool}
    {x y : α} {row : List α} (h : (bumpRow strict x row).snd = some y) :
    colRel strict x y ∧
      ∃ hlt : bumpIdx strict x row < row.length, row[bumpIdx strict x row]'hlt = y := by
  have hs := bumpRow_split strict x row
  rw [show bumpRow strict x row = ((bumpRow strict x row).fst, some y) from Prod.ext rfl h] at hs
  obtain ⟨_, _, heq, hlen, hrest⟩ := hs
  rw [← hlen]
  exact ⟨hrest.1, by simp [heq.1], by simp [heq.1]⟩

private theorem bumpRow_of_none {α : Type*} [LinearOrder α] {strict : Bool}
    {x : α} {row : List α} (h : (bumpRow strict x row).snd = none) :
    (bumpRow strict x row).fst = row ++ [x] ∧ bumpIdx strict x row = row.length := by
  have hs := bumpRow_split strict x row
  rw [show bumpRow strict x row = ((bumpRow strict x row).fst, none) from Prod.ext rfl h] at hs
  exact ⟨hs.1, hs.2.1⟩

private theorem bumpRow_fst_getElem_le {α : Type*} [LinearOrder α] (strict : Bool) (x : α)
    (row : List α) {c : ℕ} (hc : c < row.length) (hc' : c < (bumpRow strict x row).fst.length) :
    (bumpRow strict x row).fst[c]'hc' ≤ row[c]'hc := by
  by_cases hne : c = bumpIdx strict x row
  · subst hne
    rw [(bumpRow_fst_getElem_bumpIdx strict x row).2]
    cases h : (bumpRow strict x row).snd with
    | none => exact absurd (bumpRow_of_none h).2 (ne_of_lt hc)
    | some y =>
      obtain ⟨hxy, _, hget⟩ := bumpRow_some_spec h
      exact hget.symm ▸ le_of_colRel hxy
  · exact le_of_eq (bumpRow_fst_getElem_ne strict x row hc hc' hne)

private theorem colRel_of_bumpIdx_le {α : Type*} [LinearOrder α] {strict : Bool}
    {x : α} {row : List α} (hrow : row.Pairwise (rowRel strict)) {c : ℕ}
    (hc : c < row.length) (hle : bumpIdx strict x row ≤ c) :
    colRel strict x row[c] := by
  have hs := bumpRow_split strict x row
  cases hb : bumpRow strict x row with
  | mk r' out =>
    rw [hb] at hs
    cases out with
    | none => omega
    | some y =>
      obtain ⟨pre, suf, heq, hlen, hrest⟩ := hs
      rw [← hlen] at hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · simpa [heq.1] using hrest.1
      · have hpw := List.pairwise_iff_getElem.mp hrow pre.length c (by simp [heq.1]) hc hlt
        exact colRel_of_colRel_rowRel hrest.1 (by simpa [heq.1] using hpw)

/-- Complete specification of single-row `bumpRow`: preserves `rowRel`-sortedness, conserves
multiset counts, and characterizes the append vs bump split. -/
theorem bumpRow_spec {α : Type*} [LinearOrder α] (strict : Bool) (x : α) (row : List α)
    (hrow : row.Pairwise (rowRel strict)) :
    let res := bumpRow strict x row
    res.fst.Pairwise (rowRel strict) ∧
    (∀ a : α, res.fst.count a +
      (match res.snd with | none => 0 | some y => if y = a then 1 else 0) =
      row.count a + (if x = a then 1 else 0)) ∧
    (match res.snd with
    | none =>
      res.fst = row ++ [x] ∧ bumpIdx strict x row = row.length ∧ ∀ z ∈ row, rowRel strict z x
    | some y =>
      ∃ pre suf : List α,
        row = pre ++ y :: suf ∧ res.fst = pre ++ x :: suf ∧
        pre.length = bumpIdx strict x row ∧
        colRel strict x y ∧
        (∀ z ∈ pre, rowRel strict z x) ∧
        (∀ w ∈ suf, rowRel strict y w)) := by
  have hs := bumpRow_split strict x row
  have hcnt := bumpRow_count strict x row
  cases hb : bumpRow strict x row with
  | mk r' out =>
    rw [hb] at hs hcnt
    cases out with
    | none =>
      exact ⟨hs.1 ▸ List.pairwise_append.mpr ⟨hrow, List.pairwise_singleton _ _,
        fun z hz _ hw => List.mem_singleton.mp hw ▸ hs.2.2 z hz⟩, hcnt, hs⟩
    | some y =>
      obtain ⟨pre, suf, heq, hlen, hrest⟩ := hs
      have hpw := List.pairwise_append.mp (heq.1 ▸ hrow)
      have hys := List.pairwise_cons.mp hpw.2.1
      exact ⟨heq.2 ▸ List.pairwise_append.mpr ⟨hpw.1, List.pairwise_cons.mpr
          ⟨fun w hw => rowRel_of_le (le_of_colRel hrest.1) (hys.1 w hw) le_rfl, hys.2⟩,
          fun z hz w hw => (List.mem_cons.mp hw).elim (· ▸ hrest.2 z hz)
            fun hw' => hpw.2.2 z hz w (List.mem_cons_of_mem y hw')⟩,
        hcnt, ⟨pre, suf, heq.1, heq.2, hlen, hrest.1, hrest.2, hys.1⟩⟩

private theorem unbumpRow_eq_none_of_forall {α : Type*} [LinearOrder α] (strict : Bool) (y : α)
    (l : List α) (hl : ∀ w ∈ l, ¬ colRel strict w y) :
    unbumpRow strict y l = none := by
  induction l with
  | nil => rfl
  | cons z zs ih =>
    simp only [unbumpRow, decide_colRel_eq,
      ih fun w hw => hl w (List.mem_cons_of_mem z hw), hl z List.mem_cons_self,
      decide_false, Bool.false_eq_true, ↓reduceIte]

private theorem unbumpRow_of_split {α : Type*} [LinearOrder α] (strict : Bool) (y x : α)
    (pre suf : List α) (hxy : colRel strict x y) (hsuf : ∀ w ∈ suf, rowRel strict y w) :
    unbumpRow strict y (pre ++ x :: suf) = some (pre ++ y :: suf, x) := by
  induction pre with
  | nil =>
    simp only [List.nil_append, unbumpRow, decide_colRel_eq, unbumpRow_eq_none_of_forall strict y
      suf fun w hw => (not_colRel_iff strict w y).mpr (hsuf w hw), hxy, decide_true, ↓reduceIte]
  | cons a rest ih => simp only [List.cons_append, unbumpRow, ih]

private theorem unbumpRow_bumpRow {α : Type*} [LinearOrder α] (strict : Bool) (x y : α)
    (row row' : List α) (hrow : row.Pairwise (rowRel strict))
    (hb : bumpRow strict x row = (row', some y)) :
    unbumpRow strict y row' = some (row, x) := by
  have hspec := (bumpRow_spec strict x row hrow).2.2
  rw [hb] at hspec
  obtain ⟨pre, suf, rfl, rfl, hrest⟩ := hspec
  exact unbumpRow_of_split strict y x pre suf hrest.2.1 hrest.2.2.2

private theorem unbumpRow_spec {α : Type*} [LinearOrder α] (strict : Bool) (y : α) (row' : List α)
    (hrow' : row'.Pairwise (rowRel strict)) (hex : ∃ z ∈ row', colRel strict z y) :
    ∃ pre suf x,
      (row' = pre ++ x :: suf ∧ unbumpRow strict y row' = some (pre ++ y :: suf, x)) ∧
      (colRel strict x y ∧ (∀ z ∈ pre, rowRel strict z x) ∧ (∀ w ∈ suf, rowRel strict y w)) ∧
      (pre ++ y :: suf).Pairwise (rowRel strict) ∧
      bumpRow strict x (pre ++ y :: suf) = (row', some y) := by
  induction row' with
  | nil => exact absurd hex (by simp)
  | cons z zs ih =>
    rw [List.pairwise_cons] at hrow'
    by_cases hzs : ∃ w ∈ zs, colRel strict w y
    · obtain ⟨pre, suf, x, heq, hrest⟩ := ih hrow'.2 hzs
      obtain ⟨hrel, hpw_new, hbm⟩ := hrest
      have hzx : rowRel strict z x :=
        hrow'.1 x (heq.1 ▸ List.mem_append_right _ List.mem_cons_self)
      refine ⟨z :: pre, suf, x, ⟨by simp [heq.1], by simp [unbumpRow, heq.2]⟩,
        ⟨hrel.1, fun a ha => (List.mem_cons.mp ha).elim (· ▸ hzx) (hrel.2.1 a), hrel.2.2⟩,
        List.pairwise_cons.mpr ⟨fun a ha => ?_, hpw_new⟩, ?_⟩
      · exact (List.mem_append.mp ha).elim
          (fun ha1 => hrow'.1 a (heq.1 ▸ List.mem_append_left _ ha1))
          fun ha2 => (List.mem_cons.mp ha2).elim
            (· ▸ rowRel_of_le le_rfl hzx (le_of_colRel hrel.1))
            fun ha3 => hrow'.1 a (heq.1 ▸ List.mem_append_right _ (List.mem_cons_of_mem x ha3))
      · have hnot : ¬ colRel strict x z := (not_colRel_iff strict x z).mpr hzx
        simp only [List.cons_append, bumpRow, decide_colRel_eq, hnot, decide_false,
          Bool.false_eq_true, ↓reduceIte, hbm, heq.1]
    · have hz_col : colRel strict z y :=
        let ⟨w, hw, hwy⟩ := hex
        (List.mem_cons.mp hw).elim (· ▸ hwy) fun hw' => absurd ⟨w, hw', hwy⟩ hzs
      have hsuf_rel : ∀ w ∈ zs, rowRel strict y w :=
        fun w hw => (not_colRel_iff strict w y).mp fun h => hzs ⟨w, hw, h⟩
      refine ⟨[], zs, z, ⟨rfl, unbumpRow_of_split strict y z [] zs hz_col hsuf_rel⟩,
        ⟨hz_col, fun _ h => by simp at h, hsuf_rel⟩, List.pairwise_cons.mpr ⟨hsuf_rel, hrow'.2⟩,
        by simp only [List.nil_append, bumpRow, decide_colRel_eq, hz_col, decide_true, ↓reduceIte]⟩

private theorem exists_colRel_of_unbumpRow_eq_some {α : Type*} [LinearOrder α] {strict : Bool}
    {y x : α} {row row' : List α} (hu : unbumpRow strict y row = some (row', x)) :
    ∃ z ∈ row, colRel strict z y := by
  by_contra hnot
  push Not at hnot
  rw [unbumpRow_eq_none_of_forall strict y row hnot] at hu
  cases hu

private theorem bumpRow_col_lt_of_rowRel {α : Type*} [LinearOrder α] (strict : Bool)
    (x₁ x₂ : α) (row : List α) (hrow : row.Pairwise (rowRel strict)) (h12 : rowRel strict x₁ x₂) :
    let r₁ := bumpRow strict x₁ row
    let r₂ := bumpRow strict x₂ r₁.fst
    bumpIdx strict x₁ row < bumpIdx strict x₂ r₁.fst ∧
    (r₁.snd = none → r₂.snd = none) ∧
    (∀ y₁ y₂, r₁.snd = some y₁ → r₂.snd = some y₂ → rowRel strict y₁ y₂) := by
  induction row with
  | nil =>
    have hnot : ¬ colRel strict x₂ x₁ := (not_colRel_iff strict x₂ x₁).mpr h12
    simp [bumpRow, bumpIdx, decide_colRel_eq, hnot]
  | cons y ys ih =>
    rw [List.pairwise_cons] at hrow
    simp only [bumpRow, bumpIdx, decide_colRel_eq]
    by_cases hx1y : colRel strict x₁ y
    · have hnot : ¬ colRel strict x₂ x₁ := (not_colRel_iff strict x₂ x₁).mpr h12
      simp only [hx1y, decide_true, ↓reduceIte, bumpRow, bumpIdx, decide_colRel_eq, hnot,
        decide_false, Bool.false_eq_true]
      refine ⟨by omega, (fun h => by cases h), fun y₁ y₂ h1 h2 => ?_⟩
      cases h1
      obtain ⟨hlt, hget⟩ := (bumpRow_some_spec h2).2
      exact hrow.1 y₂ (hget ▸ List.getElem_mem hlt)
    · have hnot2 : ¬ colRel strict x₂ y :=
        (not_colRel_iff strict x₂ y).mpr (rowRel_trans ((not_colRel_iff strict x₁ y).mp hx1y) h12)
      simp only [hx1y, decide_false, Bool.false_eq_true, ↓reduceIte, bumpRow, bumpIdx,
        decide_colRel_eq, hnot2]
      obtain ⟨hlt, hnone, hsome⟩ := ih hrow.2
      exact ⟨by omega, hnone, hsome⟩

private theorem unbumpRow_rowRel_of_rowRel {α : Type*} [LinearOrder α] (strict : Bool)
    (y₁ y₂ x₁ x₂ : α) (row' row₁ row₀ : List α)
    (hrow' : row'.Pairwise (rowRel strict))
    (h12 : rowRel strict y₁ y₂)
    (hu2 : unbumpRow strict y₂ row' = some (row₁, x₂))
    (hu1 : unbumpRow strict y₁ row₁ = some (row₀, x₁)) :
    rowRel strict x₁ x₂ := by
  obtain ⟨pre2, suf2, x2', heq2, hrest2⟩ :=
    unbumpRow_spec strict y₂ row' hrow' (exists_colRel_of_unbumpRow_eq_some hu2)
  rw [heq2.2] at hu2
  cases hu2
  obtain ⟨pre1, suf1, x1', heq1, hrest1⟩ :=
    unbumpRow_spec strict y₁ (pre2 ++ y₂ :: suf2) hrest2.2.1
      (exists_colRel_of_unbumpRow_eq_some hu1)
  rw [heq1.2] at hu1
  cases hu1
  have hlt_len : pre1.length < (pre2 ++ y₂ :: suf2).length := by simp [heq1.1]
  have hx1_eq : (pre2 ++ y₂ :: suf2)[pre1.length]'hlt_len = x₁ := by simp [heq1.1]
  have hlen_lt : pre1.length < pre2.length := by
    by_contra hge
    rw [List.getElem_append_right (not_lt.mp hge)] at hx1_eq
    rcases List.mem_cons.mp (hx1_eq ▸ List.getElem_mem _) with rfl | hx1_suf
    · exact (not_colRel_iff strict x₁ y₁).mpr h12 hrest1.1.1
    · exact (not_colRel_iff strict x₁ y₁).mpr (rowRel_trans h12 (hrest2.1.2.2 x₁ hx1_suf))
        hrest1.1.1
  rw [List.getElem_append_left hlen_lt] at hx1_eq
  exact hrest2.1.2.1 x₁ (hx1_eq ▸ List.getElem_mem _)

/-! ### 2. Multi-row tableau insertion, path comparisons, and reverse-bumping -/

/-- Row-insertion of an element into the `P`-tableau (list-of-lists form). -/
@[expose] def insertP {α : Type*} [LinearOrder α] (strict : Bool) :
    List (List α) → α → List (List α)
  | [], p => [[p]]
  | rP :: restP, p =>
    let b := bumpRow strict p rP
    match b.snd with
    | none => b.fst :: restP
    | some p' => b.fst :: insertP strict restP p'

/-- New cell coordinates `(row, col)` created by `insertP strict P p`. -/
@[expose] def insertPos {α : Type*} [LinearOrder α] (strict : Bool) :
    List (List α) → α → ℕ × ℕ
  | [], _ => (0, 0)
  | rP :: restP, p =>
    match (bumpRow strict p rP).snd with
    | none => (0, rP.length)
    | some p' =>
      let pos := insertPos strict restP p'
      (pos.fst + 1, pos.snd)

/-- Append an entry `q` to the end of row `r` of a list-of-lists tableau `Q`, creating a new
singleton row when `r = Q.length`. -/
@[expose] def appendAtRow {β : Type*} : ℕ → β → List (List β) → List (List β)
  | 0, q, [] => [[q]]
  | 0, q, r :: rest => (r ++ [q]) :: rest
  | k + 1, q, [] => [] :: appendAtRow k q []
  | k + 1, q, r :: rest => r :: appendAtRow k q rest

/-- When `Q.length = P.length`, `rskInsertStep` splits into `insertP` and `appendAtRow`. -/
theorem rskInsertStep_eq {α β : Type*} [LinearOrder α] (strict : Bool)
    (P : List (List α)) (Q : List (List β)) (hlen : Q.length = P.length) (q : β) (p : α) :
    rskInsertStep strict P Q q p =
      (insertP strict P p, appendAtRow (insertPos strict P p).fst q Q) := by
  induction P generalizing Q p with
  | nil => cases Q with | nil => rfl | cons _ _ => simp at hlen
  | cons rP restP ih =>
    cases Q with
    | nil => simp at hlen
    | cons rQ restQ =>
      simp only [rskInsertStep, insertP, insertPos]
      cases (bumpRow strict p rP).snd with
      | none => rfl
      | some p' => simp only [ih restQ (Nat.succ.inj hlen) p', appendAtRow]

/-- `bumpIdx strict x row ≤ c` whenever `colRel strict x row[c]`. -/
theorem bumpIdx_le_of_colRel {α : Type*} [LinearOrder α] {strict : Bool}
    {x : α} {row : List α} {c : ℕ} (hc : c < row.length) (hrel : colRel strict x row[c]) :
    bumpIdx strict x row ≤ c := by
  induction row generalizing c with
  | nil => simp at hc
  | cons y ys ih =>
    simp only [bumpIdx]
    split_ifs with hxy
    · exact Nat.zero_le _
    · cases c with
      | zero => exact absurd hrel hxy
      | succ _ =>
        have := ih (Nat.lt_of_succ_lt_succ hc) hrel
        omega

private theorem insertP_cons_getElem_zero {α : Type*} [LinearOrder α] (strict : Bool)
    (rP : List α) (restP : List (List α)) (p : α)
    (h0 : 0 < (insertP strict (rP :: restP) p).length) :
    (insertP strict (rP :: restP) p)[0]'h0 = (bumpRow strict p rP).fst := by
  cases h : (bumpRow strict p rP).snd <;> simp only [insertP, h, List.getElem_cons_zero]

private theorem bumpIdx_le_next_row {α : Type*} [LinearOrder α] {strict : Bool}
    {rP r1 : List α} {rest1 : List (List α)} {p p' : α}
    (hP : ValidTab strict (rP :: r1 :: rest1)) (hbm : (bumpRow strict p rP).snd = some p') :
    bumpIdx strict p' r1 ≤ bumpIdx strict p rP := by
  by_cases hlen1 : bumpIdx strict p rP < r1.length
  · obtain ⟨hidx_lt, hrP_at⟩ := (bumpRow_some_spec hbm).2
    exact bumpIdx_le_of_colRel hlen1 (hrP_at ▸ hP.2.2 0 (by simp) (by simp) _ hidx_lt hlen1)
  · exact (bumpIdx_le_length strict p' r1).trans (not_lt.mp hlen1)

private theorem insertPos_snd_le_bumpIdx {α : Type*} [LinearOrder α] (strict : Bool)
    (rP : List α) (restP : List (List α)) (p : α) (hP : ValidTab strict (rP :: restP)) :
    (insertPos strict (rP :: restP) p).snd ≤ bumpIdx strict p rP := by
  induction restP generalizing rP p with
  | nil =>
    simp only [insertPos]
    cases h : (bumpRow strict p rP).snd with
    | none => exact (bumpRow_of_none h).2.symm.le
    | some _ => exact Nat.zero_le _
  | cons r1 rest1 ih =>
    simp only [insertPos]
    cases h : (bumpRow strict p rP).snd with
    | none => exact (bumpRow_of_none h).2.symm.le
    | some p' => exact (ih r1 p' (validTab_tail hP)).trans (bumpIdx_le_next_row hP h)

private theorem insertP_count {α : Type*} [LinearOrder α] (strict : Bool)
    (P : List (List α)) (p a : α) :
    ((insertP strict P p).map (·.count a)).sum =
      (P.map (·.count a)).sum + (if p = a then 1 else 0) := by
  induction P generalizing p with
  | nil => by_cases h : p = a <;> simp [insertP, h]
  | cons rP restP ih =>
    have hc := bumpRow_count strict p rP a
    cases h : (bumpRow strict p rP).snd with
    | none =>
      simp only [insertP, h, List.map_cons, List.sum_cons] at hc ⊢
      omega
    | some p' =>
      simp only [insertP, h, List.map_cons, List.sum_cons, ih p'] at hc ⊢
      omega

private theorem insertP_shape {α : Type*} [LinearOrder α] (strict : Bool) :
    ∀ (P : List (List α)) (p : α),
      (insertPos strict P p).fst ≤ P.length ∧
      (∀ hlt : (insertPos strict P p).fst < P.length,
        (insertPos strict P p).snd = (P[(insertPos strict P p).fst]'hlt).length ∧
        (insertP strict P p).map List.length =
          (P.map List.length).set (insertPos strict P p).fst ((insertPos strict P p).snd + 1)) ∧
      ((insertPos strict P p).fst = P.length →
        (insertPos strict P p).snd = 0 ∧
        (insertP strict P p).map List.length = P.map List.length ++ [1])
  | [], _ => ⟨le_rfl, fun h => by simp [insertPos] at h, fun _ => by simp [insertP, insertPos]⟩
  | rP :: restP, p => by
    cases h : (bumpRow strict p rP).snd with
    | none =>
      simp only [insertP, insertPos, h, (bumpRow_of_none h).1]
      exact ⟨Nat.zero_le _, fun _ => ⟨rfl, by simp⟩, fun h => by simp at h⟩
    | some p' =>
      have hlen : (bumpRow strict p rP).fst.length = rP.length := by
        simpa [h] using bumpRow_fst_length strict p rP
      simp only [insertP, insertPos, h]
      obtain ⟨hle, hlt, heq⟩ := insertP_shape strict restP p'
      refine ⟨Nat.succ_le_succ hle, fun h1 => ?_, fun h1 => ?_⟩
      · simpa [hlen] using hlt (Nat.lt_of_succ_lt_succ h1)
      · simpa [hlen] using heq (Nat.succ.inj h1)

private theorem insertP_valid {α : Type*} [LinearOrder α] (strict : Bool) :
    ∀ (P : List (List α)) (p : α), ValidTab strict P → ValidTab strict (insertP strict P p)
  | [], _, _ => validTab_cons (validTab_nil strict) (by simp) (by simp)
      (fun h => by simp at h) (fun h => by simp at h)
  | rP :: restP, p, hP => by
    have hb_pw := (bumpRow_spec strict p rP (hP.2.1 rP List.mem_cons_self)).1
    cases hbm : (bumpRow strict p rP).snd with
    | none =>
      have hrP'_eq := (bumpRow_of_none hbm).1
      have hge (h0 : 0 < restP.length) : (restP[0]'h0).length ≤ rP.length := by
        simpa using validTab_row_len_ge hP (Nat.zero_le 1) (Nat.succ_lt_succ h0)
      simp only [insertP, hbm, hrP'_eq]
      refine validTab_cons (validTab_tail hP) (by simp) (hrP'_eq ▸ hb_pw)
        (fun h0 => (hge h0).trans (by simp)) fun h0 c hc1 hc2 => ?_
      have hclt : c < rP.length := hc2.trans_le (hge h0)
      rw [List.getElem_append_left hclt]
      exact hP.2.2 0 (by simp) (Nat.succ_lt_succ h0) c hclt hc2
    | some p' =>
      have hlen : (bumpRow strict p rP).fst.length = rP.length := by
        simpa [hbm] using bumpRow_fst_length strict p rP
      simp only [insertP, hbm]
      obtain ⟨hb_lt, hb_get⟩ := bumpRow_fst_getElem_bumpIdx strict p rP
      have hcol_at_p' {c : ℕ} (hc1 : c < (bumpRow strict p rP).fst.length)
          (hle : c ≤ bumpIdx strict p rP) :
          colRel strict ((bumpRow strict p rP).fst[c]'hc1) p' :=
        (eq_or_lt_of_le hle).elim (fun he => he ▸ hb_get.symm ▸ (bumpRow_some_spec hbm).1)
          fun hlt => colRel_of_rowRel_colRel
            (by simpa only [hb_get] using List.pairwise_iff_getElem.mp hb_pw c _ hc1 hb_lt hlt)
            (bumpRow_some_spec hbm).1
      have hrP_pos : 1 ≤ rP.length := hP.1.2 rP.length (by simp)
      cases restP with
      | nil =>
        refine validTab_cons (insertP_valid strict [] p' (validTab_tail hP)) (by omega) hb_pw
          (fun _ => by simp [insertP, hlen, hrP_pos]) fun _ c hc1 hc2 => by
            obtain rfl : c = 0 := Nat.lt_one_iff.mp (by simpa [insertP] using hc2)
            exact hcol_at_p' hc1 (Nat.zero_le _)
      | cons r1 rest1 =>
        have hb1_le := bumpIdx_le_next_row hP hbm
        refine validTab_cons (insertP_valid strict (r1 :: rest1) p' (validTab_tail hP)) (by omega)
          hb_pw (fun h0 => ?_) fun h0 c hc1 hc2 => ?_
        · rw [insertP_cons_getElem_zero, bumpRow_fst_length, hlen]
          split_ifs with hn
          · have := (bumpRow_of_none (Option.isNone_iff_eq_none.mp hn)).2
            have := (bumpRow_some_spec hbm).2.1
            omega
          · exact validTab_row_len_ge hP (Nat.zero_le 1) (by simp)
        · simp only [insertP_cons_getElem_zero strict r1 rest1 p' h0] at hc2 ⊢
          by_cases hceq : c = bumpIdx strict p' r1
          · subst hceq
            exact (bumpRow_fst_getElem_bumpIdx strict p' r1).2.symm ▸ hcol_at_p' hc1 hb1_le
          · have hc_r1 : c < r1.length := by
              rw [bumpRow_fst_length] at hc2
              split_ifs at hc2 with hn
              · have := (bumpRow_of_none (Option.isNone_iff_eq_none.mp hn)).2
                omega
              · exact hc2
            rw [bumpRow_fst_getElem_ne strict p' r1 hc_r1 hc2 hceq]
            exact colRel_of_le (bumpRow_fst_getElem_le strict p rP (hlen ▸ hc1) hc1)
              (hP.2.2 0 (by simp) (by simp) c (hlen ▸ hc1) hc_r1) le_rfl

/-- Specification of `insertP`: preserves `ValidTab`, grows the shape at `insertPos`, and
increments the count of `p` by `1`. -/
theorem insertP_spec {α : Type*} [LinearOrder α] (strict : Bool)
    (P : List (List α)) (p : α) (hP : ValidTab strict P) :
    ValidTab strict (insertP strict P p) ∧
    (insertPos strict P p).fst ≤ P.length ∧
    (∀ hlt : (insertPos strict P p).fst < P.length,
      (insertPos strict P p).snd = (P[(insertPos strict P p).fst]'hlt).length ∧
      (insertP strict P p).map List.length =
        (P.map List.length).set (insertPos strict P p).fst ((insertPos strict P p).snd + 1)) ∧
    ((insertPos strict P p).fst = P.length →
      (insertPos strict P p).snd = 0 ∧
      (insertP strict P p).map List.length = P.map List.length ++ [1]) ∧
    (∀ a : α, ((insertP strict P p).map (·.count a)).sum =
      (P.map (·.count a)).sum + (if p = a then 1 else 0)) :=
  let ⟨hle, hlt, heq⟩ := insertP_shape strict P p
  ⟨insertP_valid strict P p hP, hle, hlt, heq, insertP_count strict P p⟩

/-- Inserting an entry into a list-of-lists tableau increases its total box count by `1`. -/
theorem insertP_sum_length {α : Type*} [LinearOrder α] (strict : Bool)
    (P : List (List α)) (p : α) :
    ((insertP strict P p).map List.length).sum = (P.map List.length).sum + 1 := by
  induction P generalizing p with
  | nil => rfl
  | cons rP restP ih =>
    have hlen := bumpRow_fst_length strict p rP
    cases hbm : (bumpRow strict p rP).snd with
    | none =>
      simp only [insertP, hbm, List.map_cons, List.sum_cons, Option.isNone_none, ↓reduceIte]
        at hlen ⊢
      omega
    | some p' =>
      simp only [insertP, hbm, List.map_cons, List.sum_cons, ih p', Option.isNone_some,
        Bool.false_eq_true, ↓reduceIte] at hlen ⊢
      omega

/-- Horizontal row-bumping comparison: inserting `p₁` then `p₂` with `rowRel strict p₁ p₂`
creates the second new box weakly above and strictly to the right of the first. -/
theorem insertPos_path_comparison {α : Type*} [LinearOrder α] (strict : Bool)
    (P : List (List α)) (p₁ p₂ : α) (hP : ValidTab strict P) (h12 : rowRel strict p₁ p₂) :
    let pos₁ := insertPos strict P p₁
    let pos₂ := insertPos strict (insertP strict P p₁) p₂
    pos₂.fst ≤ pos₁.fst ∧ pos₁.snd < pos₂.snd := by
  induction P generalizing p₁ p₂ with
  | nil =>
    have hnot : ¬ colRel strict p₂ p₁ := (not_colRel_iff strict p₂ p₁).mpr h12
    simp [insertP, insertPos, bumpRow, decide_colRel_eq, hnot]
  | cons rP restP ih =>
    obtain ⟨_, hnone, hsome⟩ :=
      bumpRow_col_lt_of_rowRel strict p₁ p₂ rP (hP.2.1 rP List.mem_cons_self) h12
    have hlen1 := bumpRow_fst_length strict p₁ rP
    cases hbm1 : (bumpRow strict p₁ rP).snd with
    | none =>
      simp only [hbm1, Option.isNone_none, ↓reduceIte] at hlen1
      simp only [insertP, insertPos, hbm1, hnone hbm1, hlen1]
      exact ⟨le_rfl, Nat.lt_succ_self _⟩
    | some y₁ =>
      simp only [hbm1, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hlen1
      simp only [insertP, insertPos, hbm1]
      cases hbm2 : (bumpRow strict p₂ (bumpRow strict p₁ rP).fst).snd with
      | none =>
        have hcol1_le : (insertPos strict restP y₁).snd ≤ bumpIdx strict p₁ rP := by
          simpa [insertPos, hbm1] using insertPos_snd_le_bumpIdx strict rP restP p₁ hP
        have hidx1_lt := (bumpRow_some_spec hbm1).2.1
        dsimp only
        exact ⟨Nat.zero_le _, by omega⟩
      | some y₂ =>
        obtain ⟨hr_le, hc_lt⟩ := ih y₁ y₂ (validTab_tail hP) (hsome y₁ y₂ hbm1 hbm2)
        exact ⟨Nat.succ_le_succ hr_le, hc_lt⟩

private theorem colRel_of_bumpRow_eq_some {α : Type*} [LinearOrder α] {strict : Bool}
    {x y : α} {row : List α} (h : (bumpRow strict x row).snd = some y) : colRel strict x y := by
  induction row with
  | nil => simp [bumpRow] at h
  | cons z zs ih =>
    simp only [bumpRow, decide_colRel_eq] at h
    split_ifs at h with hxz
    · exact Option.some.inj h ▸ of_decide_eq_true hxz
    · exact ih h

private theorem bumpRow_some_of_colRel {α : Type*} [LinearOrder α] (strict : Bool)
    (x₁ x₂ : α) (row : List α) (h21 : colRel strict x₂ x₁) :
    let r₁ := bumpRow strict x₁ row
    ∃ y₂, (bumpRow strict x₂ r₁.fst).snd = some y₂ ∧
      (∀ y₁, r₁.snd = some y₁ → colRel strict y₂ y₁) := by
  induction row with
  | nil =>
    exact ⟨x₁, by simp [bumpRow, decide_colRel_eq, h21], fun _ h => by simp [bumpRow] at h⟩
  | cons y ys ih =>
    simp only [bumpRow, decide_colRel_eq]
    by_cases hx1y : colRel strict x₁ y
    · refine ⟨x₁, by simp [bumpRow, decide_colRel_eq, hx1y, h21], fun y₁ h => ?_⟩
      simp only [hx1y, decide_true, ↓reduceIte, Option.some.injEq] at h
      exact h ▸ hx1y
    · simp only [hx1y, decide_false, Bool.false_eq_true, ↓reduceIte, bumpRow, decide_colRel_eq]
      by_cases hx2y : colRel strict x₂ y
      · exact ⟨y, by simp [hx2y], fun y₁ h =>
          colRel_of_rowRel_colRel ((not_colRel_iff strict x₁ y).mp hx1y)
            (colRel_of_bumpRow_eq_some h)⟩
      · simpa [hx2y] using ih

/-- Vertical row-bumping comparison: on a list of rows with weakly decreasing lengths,
inserting `p₁` then `p₂` with `colRel strict p₂ p₁` creates the second new box strictly
below and weakly to the left of the first. -/
theorem insertPos_colRel_comparison {α : Type*} [LinearOrder α] (strict : Bool)
    (P : List (List α)) (p₁ p₂ : α)
    (hP : (P.map List.length).Pairwise (fun a b => b ≤ a)) (h21 : colRel strict p₂ p₁) :
    let pos₁ := insertPos strict P p₁
    let pos₂ := insertPos strict (insertP strict P p₁) p₂
    pos₁.fst < pos₂.fst ∧ pos₂.snd ≤ pos₁.snd := by
  induction P generalizing p₁ p₂ with
  | nil => simp [insertP, insertPos, bumpRow, decide_colRel_eq, h21]
  | cons rP restP ih =>
    obtain ⟨hrP_ge, hrestP⟩ := List.pairwise_cons.mp hP
    obtain ⟨y₂, hy₂, hsome⟩ := bumpRow_some_of_colRel strict p₁ p₂ rP h21
    cases hbm1 : (bumpRow strict p₁ rP).snd with
    | none =>
      simp only [insertP, insertPos, hbm1, hy₂]
      refine ⟨Nat.zero_lt_succ _, ?_⟩
      clear hP hrestP ih hy₂ hsome hbm1
      induction restP generalizing y₂ with
      | nil => exact Nat.zero_le _
      | cons r1 rest1 ih1 =>
        simp only [insertPos]
        cases (bumpRow strict y₂ r1).snd with
        | none => exact hrP_ge r1.length List.mem_cons_self
        | some y₃ => exact ih1 (fun l hl => hrP_ge l (List.mem_cons_of_mem _ hl)) y₃
    | some y₁ =>
      simp only [insertP, insertPos, hbm1, hy₂]
      obtain ⟨hr_lt, hc_le⟩ := ih y₁ y₂ hrestP (hsome y₁ hbm1)
      exact ⟨Nat.succ_lt_succ hr_lt, hc_le⟩

/-- Reverse-bumps the corner entry at row `r` upwards through `P`, returning the predecessor
tableau and the ejected entry when successful. -/
@[expose] def unbumpFromRow {α : Type*} [LinearOrder α] (strict : Bool) :
    ℕ → List (List α) → Option (List (List α) × α)
  | _, [] => none
  | 0, r :: rest =>
    match r.getLast? with
    | none => none
    | some x => some (if r.length ≤ 1 then rest else r.dropLast :: rest, x)
  | k + 1, r :: rest =>
    match unbumpFromRow strict k rest with
    | none => none
    | some (rest', y) =>
      match unbumpRow strict y r with
      | none => none
      | some (r', x) => some (r' :: rest', x)

/-- Reverse-bumping at the new row created by `insertP` recovers `(P, p)`. -/
theorem unbumpFromRow_insertP {α : Type*} [LinearOrder α] (strict : Bool)
    (P : List (List α)) (p : α) (hP : ValidTab strict P) :
    unbumpFromRow strict (insertPos strict P p).fst (insertP strict P p) = some (P, p) := by
  induction P generalizing p with
  | nil => simp [insertP, insertPos, unbumpFromRow]
  | cons rP restP ih =>
    have hrP_pos : 1 ≤ rP.length := hP.1.2 rP.length (by simp)
    simp only [insertP, insertPos]
    cases hbm : (bumpRow strict p rP).snd with
    | none =>
      simp [unbumpFromRow, (bumpRow_of_none hbm).1, List.ne_nil_of_length_pos hrP_pos]
    | some p' =>
      simp only [unbumpFromRow, ih p' (validTab_tail hP),
        unbumpRow_bumpRow strict p p' rP _ (hP.2.1 rP List.mem_cons_self) (Prod.ext rfl hbm)]

private theorem unbumpFromRow_succ_eq_some {α : Type*} [LinearOrder α] {strict : Bool}
    {r' : ℕ} {r0 : List α} {rest P₁ : List (List α)} {p₁ : α}
    (hu : unbumpFromRow strict (r' + 1) (r0 :: rest) = some (P₁, p₁)) :
    ∃ (rest1' : List (List α)) (y1 : α) (r1' : List α),
      (unbumpFromRow strict r' rest = some (rest1', y1) ∧
       unbumpRow strict y1 r0 = some (r1', p₁)) ∧ P₁ = r1' :: rest1' := by
  simp only [unbumpFromRow] at hu
  cases h1 : unbumpFromRow strict r' rest with
  | none => simp [h1] at hu
  | some q =>
    simp only [h1] at hu
    cases h2 : unbumpRow strict q.2 r0 with
    | none => simp [h2] at hu
    | some res =>
      simp only [h2, Option.some.injEq, Prod.mk.injEq] at hu
      exact ⟨q.1, q.2, res.1, ⟨rfl, hu.2 ▸ h2⟩, hu.1.symm⟩

private theorem mem_head_of_unbumpFromRow_eq_some {α : Type*} [LinearOrder α] {strict : Bool}
    {r : ℕ} {row : List α} {rest P₁ : List (List α)} {x : α}
    (hrow : row.Pairwise (rowRel strict))
    (hu : unbumpFromRow strict r (row :: rest) = some (P₁, x)) : x ∈ row := by
  cases r with
  | zero =>
    simp only [unbumpFromRow] at hu
    cases hgl : row.getLast? with
    | none => simp [hgl] at hu
    | some y =>
      simp only [hgl, Option.some.injEq, Prod.mk.injEq] at hu
      exact hu.2 ▸ List.mem_of_getLast? hgl
  | succ r' =>
    obtain ⟨_, y1, _, h12, _⟩ := unbumpFromRow_succ_eq_some hu
    obtain ⟨_, _, _, heq, _⟩ :=
      unbumpRow_spec strict y1 row hrow (exists_colRel_of_unbumpRow_eq_some h12.2)
    exact heq.1 ▸ (Prod.mk.inj (Option.some.inj (heq.2.symm.trans h12.2))).2 ▸
      List.mem_append_right _ List.mem_cons_self

/-- Reverse-bumping from a valid removable corner row `r` of `P` succeeds, yields a valid
predecessor tableau `P₀` with `insertP strict P₀ p₀ = P` and
`insertPos strict P₀ p₀ = (r, P[r].length - 1)`, and any further reverse-bump from a row `r₁ ≥ r`
ejects an entry `p₁` satisfying `rowRel strict p₁ p₀`. -/
theorem unbumpFromRow_spec {α : Type*} [LinearOrder α] (strict : Bool)
    (r : ℕ) (P : List (List α)) (hP : ValidTab strict P) (hr : r < P.length)
    (hcorn : ∀ h : r + 1 < P.length, P[r + 1].length < P[r].length) :
    ∃ P₀ p₀,
      unbumpFromRow strict r P = some (P₀, p₀) ∧
      ValidTab strict P₀ ∧
      insertP strict P₀ p₀ = P ∧
      insertPos strict P₀ p₀ = (r, P[r].length - 1) ∧
      (∀ (r₁ : ℕ) (P₁ : List (List α)) (p₁ : α),
        r ≤ r₁ → unbumpFromRow strict r₁ P₀ = some (P₁, p₁) → rowRel strict p₁ p₀) := by
  induction r generalizing P with
  | zero =>
    cases P with
    | nil => simp at hr
    | cons rP restP =>
      have hrP_pw : rP.Pairwise (rowRel strict) := hP.2.1 rP List.mem_cons_self
      have hrP_ne : rP ≠ [] := List.ne_nil_of_length_pos (hP.1.2 rP.length (by simp))
      let p₀ := rP.getLast hrP_ne
      have hlast : rP.getLast? = some p₀ := List.getLast?_eq_some_getLast hrP_ne
      have hsplit : rP.dropLast ++ [p₀] = rP := List.dropLast_append_getLast hrP_ne
      by_cases hlen1 : rP.length ≤ 1
      · have hrP_eq : rP = [p₀] := by
          simpa [List.eq_nil_of_length_eq_zero
            (List.length_dropLast.trans (Nat.sub_eq_zero_of_le hlen1))] using hsplit.symm
        have hrest_nil := validTab_tail_eq_nil_of_corner hP hlen1 hcorn
        subst hrest_nil
        exact ⟨[], p₀, by simp [unbumpFromRow, hlast, hlen1], validTab_nil strict,
          by simp [insertP, hrP_eq], by simp [insertPos, hrP_eq],
          fun _ _ _ _ hu => by simp [unbumpFromRow] at hu⟩
      · have hpw := List.pairwise_append.mp (hsplit.symm ▸ hrP_pw)
        have hdl_rel : ∀ z ∈ rP.dropLast, rowRel strict z p₀ := fun z hz =>
          hpw.2.2 z hz p₀ List.mem_cons_self
        have hbm : bumpRow strict p₀ rP.dropLast = (rP, none) := by
          cases h : (bumpRow strict p₀ rP.dropLast).snd with
          | none => exact Prod.ext ((bumpRow_of_none h).1.trans hsplit) h
          | some y =>
            obtain ⟨hxy, hlt, hget⟩ := bumpRow_some_spec h
            exact absurd hxy
              ((not_colRel_iff strict p₀ y).mpr (hdl_rel y (hget ▸ List.getElem_mem hlt)))
        refine ⟨rP.dropLast :: restP, p₀, by simp [unbumpFromRow, hlast, hlen1],
          validTab_cons (validTab_tail hP) (List.length_dropLast.symm ▸ by omega) hpw.1
            (fun h0 => List.length_dropLast.symm ▸
              Nat.le_sub_one_of_lt (hcorn (Nat.succ_lt_succ h0)))
            (fun h0 c hc1 hc2 => by
              rw [List.getElem_dropLast]
              exact hP.2.2 0 (by simp) (Nat.succ_lt_succ h0) c
                (hc1.trans_le (List.length_dropLast ▸ Nat.sub_le _ _)) hc2),
          by simp [insertP, hbm], by simp [insertPos, hbm],
          fun _ _ _ _ hu1 => hdl_rel _ (mem_head_of_unbumpFromRow_eq_some hpw.1 hu1)⟩
  | succ r' ih =>
    cases P with
    | nil => simp at hr
    | cons rP restP =>
      have hr' : r' < restP.length := Nat.lt_of_succ_lt_succ hr
      obtain ⟨restP₀, y₀, hu_rest, hrestP₀_val, hrest_spec⟩ :=
        ih restP (validTab_tail hP) hr' fun h => hcorn (Nat.succ_lt_succ h)
      obtain ⟨hins_rest, hpos_rest, hrel_rest⟩ := hrest_spec
      have hrP_pw : rP.Pairwise (rowRel strict) := hP.2.1 rP List.mem_cons_self
      have h0_lt : 0 < restP.length := Nat.zero_lt_of_lt hr'
      have hle01 : (restP[0]'h0_lt).length ≤ rP.length := by
        simpa using validTab_row_len_ge hP (Nat.zero_le 1) (Nat.succ_lt_succ h0_lt)
      have hrest0_eq (h0 : 0 < restP₀.length) :
          restP[0]'h0_lt = (bumpRow strict y₀ (restP₀[0]'h0)).fst :=
        match restP₀, h0, hins_rest with
        | r1 :: rest1, _, heq => by
          simpa only [heq, List.getElem_cons_zero] using
            insertP_cons_getElem_zero strict r1 rest1 y₀ (heq.symm ▸ h0_lt)
      have hle_rest (h0 : 0 < restP₀.length) : (restP₀[0]'h0).length ≤ (restP[0]'h0_lt).length := by
        rw [hrest0_eq h0, bumpRow_fst_length]
        split_ifs <;> omega
      have hex_y₀ : ∃ z ∈ rP, colRel strict z y₀ := by
        have hy₀_in : y₀ ∈ restP[0]'h0_lt := by
          cases restP₀ with
          | nil => simp [← hins_rest, insertP]
          | cons r1 rest1 =>
            obtain ⟨hb_lt, hb_get⟩ := bumpRow_fst_getElem_bumpIdx strict y₀ r1
            simpa only [hrest0_eq (Nat.zero_lt_succ _), List.getElem_cons_zero, hb_get] using
              List.getElem_mem hb_lt
        obtain ⟨c, hc, hcy⟩ := List.mem_iff_getElem.mp hy₀_in
        exact ⟨rP[c]'(hc.trans_le hle01), List.getElem_mem _,
          hcy ▸ hP.2.2 0 (by simp) (Nat.succ_lt_succ h0_lt) c (hc.trans_le hle01) hc⟩
      obtain ⟨pre, suf, x₀, heq_u, hrest_u⟩ := unbumpRow_spec strict y₀ rP hrP_pw hex_y₀
      obtain ⟨hrP_eq, hub⟩ := heq_u
      obtain ⟨hrel_u, hrP₀_pw, hbm_x₀⟩ := hrest_u
      let rP₀ := pre ++ y₀ :: suf
      have hrP₀_len : rP₀.length = rP.length := by simp [rP₀, hrP_eq]
      refine ⟨rP₀ :: restP₀, x₀, by simp [unbumpFromRow, hu_rest, hub, rP₀], ?_,
        by simp [insertP, hbm_x₀, hins_rest, rP₀], by simp [insertPos, hbm_x₀, hpos_rest, rP₀],
        fun r₁ P₁ p₁ hle_r hu1 => ?_⟩
      · refine validTab_cons hrestP₀_val (hrP₀_len.symm ▸ hP.1.2 rP.length (by simp)) hrP₀_pw
          (fun h0 => (hle_rest h0).trans (hrP₀_len.symm ▸ hle01)) fun h0 c hc1 hc2 => ?_
        have hc_rest0 : c < (restP[0]'h0_lt).length := hc2.trans_le (hle_rest h0)
        have hc_rP : c < rP.length := hrP₀_len ▸ hc1
        by_cases hcp : c = pre.length
        · subst hcp
          simp only [rP₀, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
          by_contra hnot
          let c₁ := bumpIdx strict y₀ (restP₀[0]'h0)
          have hc_lt_c₁ : pre.length < c₁ := not_le.mp fun hle =>
            hnot (colRel_of_bumpIdx_le (hrestP₀_val.2.1 _ (List.getElem_mem _)) hc2 hle)
          obtain ⟨hc₁_lt_bm, hbm_at_c₁⟩ := bumpRow_fst_getElem_bumpIdx strict y₀ (restP₀[0]'h0)
          have hc₁_lt : c₁ < (restP[0]'h0_lt).length := (hrest0_eq h0).symm ▸ hc₁_lt_bm
          have hcol_c₁ : colRel strict (rP[c₁]'(hc₁_lt.trans_le hle01)) y₀ :=
            (by simpa only [hrest0_eq h0] using hbm_at_c₁ : (restP[0]'h0_lt)[c₁]'hc₁_lt = y₀) ▸
              hP.2.2 0 (by simp) (Nat.succ_lt_succ h0_lt) c₁ (hc₁_lt.trans_le hle01) hc₁_lt
          obtain ⟨d, hd⟩ : ∃ d, c₁ - pre.length = d + 1 := ⟨c₁ - pre.length - 1, by omega⟩
          have hin_suf : rP[c₁]'(hc₁_lt.trans_le hle01) ∈ suf := by
            have h1 : (pre ++ x₀ :: suf)[c₁]'(hrP_eq ▸ hc₁_lt.trans_le hle01) ∈ suf := by
              simp only [List.getElem_append_right (le_of_lt hc_lt_c₁), hd, List.getElem_cons_succ]
              exact List.getElem_mem _
            simpa only [hrP_eq] using h1
          exact (not_colRel_iff strict _ y₀).mpr (hrel_u.2.2 _ hin_suf) hcol_c₁
        · have hle_rest0 : (restP[0]'h0_lt)[c]'hc_rest0 ≤ (restP₀[0]'h0)[c]'hc2 := by
            simpa only [hrest0_eq h0] using
              bumpRow_fst_getElem_le strict y₀ (restP₀[0]'h0) hc2 (hrest0_eq h0 ▸ hc_rest0)
          rw [list_getElem_split_ne hrP_eq rfl hc_rP hc1 hcp]
          exact colRel_of_le le_rfl
            (hP.2.2 0 (by simp) (Nat.succ_lt_succ h0_lt) c hc_rP hc_rest0) hle_rest0
      · cases r₁ with
        | zero => omega
        | succ r₁' =>
          obtain ⟨rest1', y1, r1', h12, _⟩ := unbumpFromRow_succ_eq_some hu1
          exact unbumpRow_rowRel_of_rowRel strict y1 y₀ p₁ x₀ rP rP₀ r1' hrP_pw
            (hrel_rest r₁' rest1' y1 (Nat.le_of_succ_le_succ hle_r) h12.1) hub h12.2

end Cslib.Combinatorics.YoungTableaux
