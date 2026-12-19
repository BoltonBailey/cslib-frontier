/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.YoungTableaux.RSK.Internal.Recording
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.List.Basic

import CslibFrontier.Foundations.Combinatorics.YoungTableaux.Basic
import CslibFrontier.Foundations.Combinatorics.YoungTableaux.Schensted
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Range
import Mathlib.Order.Defs.LinearOrder

/-!
# Internal Viennot Shadow-Line Engine for RSK Transpose Symmetry

Private engine imported by `CslibFrontier.Foundations.Combinatorics.YoungTableaux.RSK`. Decomposes
the first row of `foldRsk true` into a `rowPass` characterized by Viennot shadow classes and
predecessors, and proves `foldRsk_transpose` on paired `biwordRel true`-sorted biwords.
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Combinatorics.RSK.Internal

open YoungTableaux

/-! ### 1. First-row pass and shadow-class definitions -/

private structure RowPassState (α β : Type*) where
  pRow : List α
  qRow : List β
  bumped : List (β × α)

private def rowPass {α β : Type*} [LinearOrder α] (bw : List (β × α)) : RowPassState α β :=
  bw.foldl (fun (acc : RowPassState α β) qp =>
    let b := bumpRow true qp.snd acc.pRow
    match b.snd with
    | none => ⟨b.fst, acc.qRow ++ [qp.fst], acc.bumped⟩
    | some p' => ⟨b.fst, acc.qRow, acc.bumped ++ [(qp.fst, p')]⟩) ⟨[], [], []⟩

private theorem rowPass_append_singleton {α β : Type*} [LinearOrder α] (bw : List (β × α))
    (qp : β × α) :
    rowPass (bw ++ [qp]) =
      let st := rowPass bw
      let b := bumpRow true qp.snd st.pRow
      match b.snd with
      | none => ⟨b.fst, st.qRow ++ [qp.fst], st.bumped⟩
      | some p' => ⟨b.fst, st.qRow, st.bumped ++ [(qp.fst, p')]⟩ := by
  simp [rowPass, List.foldl_append]

private theorem foldRsk_eq_rowPass {α β : Type*} [LinearOrder α] (bw : List (β × α))
    (hne : bw ≠ []) :
    let rp := rowPass bw
    foldRsk true bw =
      (rp.pRow :: (foldRsk true rp.bumped).fst, rp.qRow :: (foldRsk true rp.bumped).snd) := by
  induction bw using List.reverseRecOn with
  | nil => exact absurd rfl hne
  | append_singleton bw₀ qp ih =>
    cases bw₀ with
    | nil => simp [foldRsk, rowPass, rskInsertStep, bumpRow]
    | cons x xs =>
      rw [foldRsk_append_singleton, ih (List.cons_ne_nil x xs), rowPass_append_singleton]
      dsimp only
      simp only [rskInsertStep]
      cases bumpRow true qp.snd (rowPass (x :: xs)).pRow with
      | mk _ out =>
        cases out with
        | none => rfl
        | some _ => simp only [foldRsk_append_singleton]

private def shadowClass {m n : ℕ} (bw : List (Fin m × Fin n)) (k : ℕ) : ℕ :=
  if hk : k < bw.length then
    1 + ((Finset.range k).filter fun l =>
      if hl : l < bw.length then (bw[l]'hl).snd ≤ (bw[k]'hk).snd else False).attach.sup
      fun l =>
        have : l.val < k := Finset.mem_range.mp (Finset.mem_filter.mp l.property).left
        shadowClass bw l.val
  else 0
termination_by k

private theorem shadowClass_unfold {m n : ℕ} (bw : List (Fin m × Fin n)) {k : ℕ}
    (hk : k < bw.length) :
    shadowClass bw k = 1 + ((Finset.range k).filter fun l =>
      if hl : l < bw.length then (bw[l]'hl).snd ≤ (bw[k]'hk).snd else False).sup
      (shadowClass bw) := by
  rw [shadowClass, dite_eq_left hk]
  exact congrArg (1 + ·) (Finset.sup_attach _ (shadowClass bw))

private theorem shadowClass_pos {m n : ℕ} (bw : List (Fin m × Fin n)) {k : ℕ}
    (hk : k < bw.length) : 1 ≤ shadowClass bw k := by
  rw [shadowClass_unfold bw hk]
  omega

private theorem shadowClass_gt_of_lt_le {m n : ℕ} (bw : List (Fin m × Fin n)) {l k : ℕ}
    (hlk : l < k) (hk : k < bw.length) (hle : (bw[l]'(lt_trans hlk hk)).snd ≤ bw[k].snd) :
    shadowClass bw l < shadowClass bw k := by
  rw [shadowClass_unfold bw hk]
  have hmem : l ∈ (Finset.range k).filter fun l =>
      if hl : l < bw.length then (bw[l]'hl).snd ≤ (bw[k]'hk).snd else False :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlk, by simp [lt_trans hlk hk, hle]⟩
  have := Finset.le_sup (f := shadowClass bw) hmem
  omega

private theorem shadowClass_eq_succ_iff {m n : ℕ} (bw : List (Fin m × Fin n)) {k c : ℕ}
    (hk : k < bw.length) :
    shadowClass bw k = c + 1 ↔
      (∀ l (hlk : l < k), (bw[l]'(lt_trans hlk hk)).snd ≤ bw[k].snd → shadowClass bw l ≤ c) ∧
      (c = 0 ∨ ∃ l, ∃ hlk : l < k,
        (bw[l]'(lt_trans hlk hk)).snd ≤ bw[k].snd ∧ shadowClass bw l = c) := by
  rw [shadowClass_unfold bw hk]
  set S := (Finset.range k).filter fun l =>
    if hl : l < bw.length then (bw[l]'hl).snd ≤ (bw[k]'hk).snd else False
  have hmem : ∀ l, l ∈ S ↔ ∃ hlk : l < k, (bw[l]'(lt_trans hlk hk)).snd ≤ bw[k].snd := fun l => by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun ⟨hlk, h⟩ => ⟨hlk, by simpa [lt_trans hlk hk] using h⟩,
      fun ⟨hlk, h⟩ => ⟨hlk, by simpa [lt_trans hlk hk] using h⟩⟩
  rw [show (1 + S.sup (shadowClass bw) = c + 1) ↔ S.sup (shadowClass bw) = c by omega]
  constructor
  · intro hsup
    refine ⟨fun l hlk hle => hsup ▸ Finset.le_sup (f := shadowClass bw) ((hmem l).mpr ⟨hlk, hle⟩),
      ?_⟩
    by_cases hc0 : c = 0
    · exact Or.inl hc0
    · have hne : S.Nonempty := by_contra fun hemp => by
        rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sup_empty] at hsup
        exact hc0 hsup.symm
      obtain ⟨l, hlS, hle_max⟩ := Finset.exists_mem_eq_sup S hne (shadowClass bw)
      obtain ⟨hlk, hle⟩ := (hmem l).mp hlS
      exact Or.inr ⟨l, hlk, hle, hle_max.symm.trans hsup⟩
  · rintro ⟨hall, hbot⟩
    have hle : S.sup (shadowClass bw) ≤ c := Finset.sup_le fun l hlS =>
      let ⟨hlk, h⟩ := (hmem l).mp hlS
      hall l hlk h
    rcases hbot with rfl | ⟨l, hlk, hle', hcl⟩
    · exact Nat.eq_zero_of_le_zero hle
    · exact le_antisymm hle (hcl ▸ Finset.le_sup (f := shadowClass bw) ((hmem l).mpr ⟨hlk, hle'⟩))

private def shadowSet {m n : ℕ} (bw : List (Fin m × Fin n)) (k c : ℕ) : Finset ℕ :=
  (Finset.range k).filter fun l => shadowClass bw l = c + 1

private theorem mem_shadowSet {m n : ℕ} {bw : List (Fin m × Fin n)} {k c l : ℕ} :
    l ∈ shadowSet bw k c ↔ l < k ∧ shadowClass bw l = c + 1 := by
  simp [shadowSet]

private theorem shadowSet_mem_lt {m n : ℕ} {bw : List (Fin m × Fin n)} {k c l : ℕ}
    (hl : l ∈ shadowSet bw k c) : l < k :=
  (mem_shadowSet.mp hl).left

private theorem shadowSet_mem_class {m n : ℕ} {bw : List (Fin m × Fin n)} {k c l : ℕ}
    (hl : l ∈ shadowSet bw k c) : shadowClass bw l = c + 1 :=
  (mem_shadowSet.mp hl).right

private theorem shadowSet_max'_lt {m n : ℕ} {bw : List (Fin m × Fin n)} {k c : ℕ}
    (hne : (shadowSet bw k c).Nonempty) : (shadowSet bw k c).max' hne < k :=
  shadowSet_mem_lt (Finset.max'_mem _ hne)

private theorem shadowSet_min'_lt {m n : ℕ} {bw : List (Fin m × Fin n)} {k c : ℕ}
    (hne : (shadowSet bw k c).Nonempty) : (shadowSet bw k c).min' hne < k :=
  shadowSet_mem_lt (Finset.min'_mem _ hne)

private theorem shadowSet_strict_order {m n : ℕ} {bw : List (Fin m × Fin n)}
    (hbw : bw.Pairwise (biwordRel true)) {k c l₁ l₂ : ℕ} (hk : k ≤ bw.length)
    (h1 : l₁ ∈ shadowSet bw k c) (h2 : l₂ ∈ shadowSet bw k c) (hlt : l₁ < l₂) :
    (bw[l₁]'(lt_of_lt_of_le (shadowSet_mem_lt h1) hk)).fst <
      (bw[l₂]'(lt_of_lt_of_le (shadowSet_mem_lt h2) hk)).fst ∧
    (bw[l₂]'(lt_of_lt_of_le (shadowSet_mem_lt h2) hk)).snd <
      (bw[l₁]'(lt_of_lt_of_le (shadowSet_mem_lt h1) hk)).snd := by
  have hl1 : l₁ < bw.length := lt_of_lt_of_le (shadowSet_mem_lt h1) hk
  have hl2 : l₂ < bw.length := lt_of_lt_of_le (shadowSet_mem_lt h2) hk
  have hsnd : bw[l₂].snd < bw[l₁].snd := by_contra fun hle => by
    have := shadowClass_gt_of_lt_le bw hlt hl2 (not_lt.mp hle)
    have := shadowSet_mem_class h1
    have := shadowSet_mem_class h2
    omega
  exact (List.pairwise_iff_getElem.mp hbw l₁ l₂ hl1 hl2 hlt).elim
    (fun hfst => ⟨hfst, hsnd⟩) (fun ⟨_, hle_snd⟩ => absurd hsnd (not_lt_of_ge hle_snd))

private def shadowPred {m n : ℕ} (bw : List (Fin m × Fin n)) (k : ℕ) : Option ℕ :=
  let s := shadowSet bw k (shadowClass bw k - 1)
  if h : s.Nonempty then some (s.max' h) else none

private theorem shadowPred_eq_some_iff {m n : ℕ} (bw : List (Fin m × Fin n)) {a b : ℕ}
    (hb : b < bw.length) :
    shadowPred bw b = some a ↔
      a < b ∧ shadowClass bw a = shadowClass bw b ∧
      ∀ t, a < t → t < b → shadowClass bw t ≠ shadowClass bw b := by
  have hsub : shadowClass bw b - 1 + 1 = shadowClass bw b :=
    Nat.sub_add_cancel (shadowClass_pos bw hb)
  unfold shadowPred
  dsimp only
  set S := shadowSet bw b (shadowClass bw b - 1)
  constructor
  · intro h
    by_cases hne : S.Nonempty
    · simp only [hne, ↓reduceDIte, Option.some.injEq] at h
      have hmem := h ▸ Finset.max'_mem S hne
      refine ⟨shadowSet_mem_lt hmem, (shadowSet_mem_class hmem).trans hsub, fun t hat htb hcl => ?_⟩
      have := Finset.le_max' S t (mem_shadowSet.mpr ⟨htb, by omega⟩)
      omega
    · simp [hne] at h
  · rintro ⟨hab, hcl, hnone⟩
    have hmem : a ∈ S := mem_shadowSet.mpr ⟨hab, by omega⟩
    have hne : S.Nonempty := ⟨a, hmem⟩
    simp only [hne, ↓reduceDIte, Option.some.injEq]
    exact le_antisymm (Finset.max'_le S _ _ fun t ht => by_contra fun hgt =>
      hnone t (not_le.mp hgt) (shadowSet_mem_lt ht) ((shadowSet_mem_class ht).trans hsub))
      (Finset.le_max' S a hmem)

private abbrev IsShadowBump {m n : ℕ} (bw : List (Fin m × Fin n)) (p : Fin m × Fin n)
    (l : ℕ) : Prop :=
  ∃ hl : l < bw.length, ∃ l' : ℕ, ∃ _ : l' < bw.length,
    shadowPred bw l = some l' ∧ (bw[l]'hl).fst = p.fst ∧ bw[l'].snd = p.snd

private theorem shadowSet_succ_eq {m n : ℕ} (bw : List (Fin m × Fin n)) {k c₀ : ℕ}
    (hc₀ : shadowClass bw k = c₀ + 1) (c : ℕ) :
    shadowSet bw (k + 1) c =
      if c = c₀ then insert k (shadowSet bw k c) else shadowSet bw k c := by
  unfold shadowSet
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs <;> first | rfl | omega

private theorem shadowSet_succ_nonempty {m n : ℕ} {bw : List (Fin m × Fin n)} {k c₀ : ℕ}
    (hc₀ : shadowClass bw k = c₀ + 1) : (shadowSet bw (k + 1) c₀).Nonempty :=
  ⟨k, mem_shadowSet.mpr ⟨Nat.lt_succ_self k, hc₀⟩⟩

private theorem shadowSet_succ_max' {m n : ℕ} {bw : List (Fin m × Fin n)} {k c₀ : ℕ}
    (hc₀ : shadowClass bw k = c₀ + 1) (hne : (shadowSet bw (k + 1) c₀).Nonempty) :
    (shadowSet bw (k + 1) c₀).max' hne = k :=
  le_antisymm (Finset.max'_le _ _ _ fun _ hl => Nat.le_of_lt_succ (shadowSet_mem_lt hl))
    (Finset.le_max' _ _ (mem_shadowSet.mpr ⟨Nat.lt_succ_self k, hc₀⟩))

private theorem shadowSet_succ_min' {m n : ℕ} {bw : List (Fin m × Fin n)} {k c₀ : ℕ}
    (hc₀ : shadowClass bw k = c₀ + 1) (hne : (shadowSet bw k c₀).Nonempty)
    (hne' : (shadowSet bw (k + 1) c₀).Nonempty) :
    (shadowSet bw (k + 1) c₀).min' hne' = (shadowSet bw k c₀).min' hne := by
  have hs : shadowSet bw (k + 1) c₀ = insert k (shadowSet bw k c₀) := by
    rw [shadowSet_succ_eq bw hc₀, ite_eq_left rfl]
  exact le_antisymm
    (Finset.min'_le _ _ (hs ▸ Finset.mem_insert_of_mem (Finset.min'_mem _ hne)))
    (Finset.le_min' _ _ _ fun l hl => (Finset.mem_insert.mp (hs ▸ hl)).elim
      (fun h => le_of_lt (lt_of_lt_of_eq (shadowSet_min'_lt hne) h.symm)) (Finset.min'_le _ l))

/-! ### 2. Shadow-line invariant for `rowPass` -/

private structure RowPassInv {m n : ℕ} (bw : List (Fin m × Fin n)) (k : ℕ)
    (hk : k ≤ bw.length) (st : RowPassState (Fin n) (Fin m)) : Prop where
  rowSorted : st.pRow.Pairwise (· ≤ ·)
  lenEq : st.pRow.length = st.qRow.length
  lenSup : st.pRow.length = (Finset.range k).sup (shadowClass bw)
  cells : ∀ (c : ℕ) (hc1 : c < st.pRow.length) (hc2 : c < st.qRow.length),
    ∃ hne : (shadowSet bw k c).Nonempty,
      st.pRow[c]'hc1 = (bw[(shadowSet bw k c).max' hne]'(
        lt_of_lt_of_le (shadowSet_max'_lt hne) hk)).snd ∧
      st.qRow[c]'hc2 = (bw[(shadowSet bw k c).min' hne]'(
        lt_of_lt_of_le (shadowSet_min'_lt hne) hk)).fst
  bumpedSorted : st.bumped.Pairwise (biwordRel true)
  bumpedCount : ∀ p : Fin m × Fin n,
    st.bumped.count p = ((Finset.range k).filter (IsShadowBump bw p)).card

private theorem bumpIdx_true_eq {α : Type*} [LinearOrder α] (x : α) (row : List α) {c : ℕ}
    (hc : c ≤ row.length) (hle : ∀ i (hi : i < row.length), i < c → row[i]'hi ≤ x)
    (hgt : ∀ hc' : c < row.length, x < row[c]'hc') :
    bumpIdx true x row = c := by
  induction row generalizing c with
  | nil =>
    cases Nat.eq_zero_of_le_zero hc
    rfl
  | cons y ys ih =>
    cases c with
    | zero =>
      have : x < y := hgt (by simp)
      simp [bumpIdx, colRel, this]
    | succ c' =>
      have hy : ¬ x < y := not_lt_of_ge (hle 0 (by simp) (Nat.zero_lt_succ c'))
      simp only [bumpIdx, colRel, ↓reduceIte, hy]
      rw [ih (Nat.le_of_succ_le_succ hc)
        (fun i hi hic => hle (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hic))
        fun hc' => hgt (Nat.succ_lt_succ hc')]
      omega

private theorem bumpIdx_eq_shadowClass_pred {m n : ℕ} {bw : List (Fin m × Fin n)}
    (hbw : bw.Pairwise (biwordRel true)) {k c₀ : ℕ} (hk : k < bw.length)
    {st : RowPassState (Fin n) (Fin m)} (hinv : RowPassInv bw k (le_of_lt hk) st)
    (hc₀ : shadowClass bw k = c₀ + 1) :
    bumpIdx true (bw[k]'hk).snd st.pRow = c₀ := by
  set p := bw[k]'hk
  have hck_iff := (shadowClass_eq_succ_iff bw hk).mp hc₀
  have hle_c0 : c₀ ≤ st.pRow.length := by
    by_cases hc0 : c₀ = 0
    · omega
    · obtain ⟨l, hlk, _, hcl⟩ := hck_iff.right.resolve_left hc0
      rw [hinv.lenSup]
      have := Finset.le_sup (f := shadowClass bw) (Finset.mem_range.mpr hlk)
      omega
  have hcol_ge : ∀ c (hc : c < st.pRow.length), c < c₀ → st.pRow[c]'hc ≤ p.snd := fun c hc hlt => by
    obtain ⟨l, hlk, hle_lp, hcl⟩ := hck_iff.right.resolve_left (by omega)
    have hc0_lt : c₀ - 1 < st.pRow.length := by omega
    obtain ⟨hne0, hmax0, _⟩ := hinv.cells (c₀ - 1) hc0_lt (hinv.lenEq ▸ hc0_lt)
    have hl_mem : l ∈ shadowSet bw k (c₀ - 1) := mem_shadowSet.mpr ⟨hlk, by omega⟩
    have hmax_le_l : (bw[(shadowSet bw k (c₀ - 1)).max' hne0]'(
        lt_of_lt_of_le (shadowSet_max'_lt hne0) (le_of_lt hk))).snd ≤
        (bw[l]'(lt_trans hlk hk)).snd :=
      (eq_or_lt_of_le (Finset.le_max' _ l hl_mem)).elim (fun h => by simp [h]) fun hlt_m =>
        le_of_lt (shadowSet_strict_order hbw (le_of_lt hk) hl_mem
          (Finset.max'_mem _ hne0) hlt_m).right
    have hc_le_c0 : st.pRow[c]'hc ≤ st.pRow[c₀ - 1]'hc0_lt :=
      (eq_or_lt_of_le (by omega : c ≤ c₀ - 1)).elim (fun h => h ▸ le_rfl) fun hlt_c =>
        List.pairwise_iff_getElem.mp hinv.rowSorted c (c₀ - 1) hc hc0_lt hlt_c
    exact hc_le_c0.trans (hmax0 ▸ hmax_le_l.trans hle_lp)
  refine bumpIdx_true_eq p.snd st.pRow hle_c0 hcol_ge fun hlt => ?_
  obtain ⟨hne, hmax, _⟩ := hinv.cells c₀ hlt (hinv.lenEq ▸ hlt)
  by_contra hle
  have := hck_iff.left _ (shadowSet_max'_lt hne) (hmax ▸ not_lt.mp hle)
  have := shadowSet_mem_class (Finset.max'_mem _ hne)
  omega

private theorem getElem_append_singleton_ne {α : Type*} (l : List α) (x : α) {c : ℕ}
    (hc : c < (l ++ [x]).length) (hne : c ≠ l.length) :
    ∃ hc' : c < l.length, (l ++ [x])[c]'hc = l[c]'hc' := by
  have hc' : c < l.length := by
    rw [List.length_append, List.length_singleton] at hc
    omega
  exact ⟨hc', List.getElem_append_left hc'⟩

private theorem rowPass_cells_step {m n : ℕ} {bw : List (Fin m × Fin n)} {k c₀ : ℕ}
    (hk : k < bw.length) {st : RowPassState (Fin n) (Fin m)}
    (hinv : RowPassInv bw k (le_of_lt hk) st) (hc₀ : shadowClass bw k = c₀ + 1)
    {pRow' : List (Fin n)} {qRow' : List (Fin m)}
    (hp_ne : ∀ c (hc : c < pRow'.length), c ≠ c₀ →
      ∃ hc' : c < st.pRow.length, pRow'[c]'hc = st.pRow[c]'hc')
    (hq_ne : ∀ c (hc : c < qRow'.length), c ≠ c₀ →
      ∃ hc' : c < st.qRow.length, qRow'[c]'hc = st.qRow[c]'hc')
    (hp_at : ∀ hc : c₀ < pRow'.length, pRow'[c₀]'hc = (bw[k]'hk).snd)
    (hq_at : ∀ hc : c₀ < qRow'.length,
      ∃ hne : (shadowSet bw (k + 1) c₀).Nonempty,
        qRow'[c₀]'hc = (bw[(shadowSet bw (k + 1) c₀).min' hne]'(
          lt_of_lt_of_le (shadowSet_min'_lt hne) hk)).fst) :
    ∀ (c : ℕ) (hc1 : c < pRow'.length) (hc2 : c < qRow'.length),
      ∃ hne : (shadowSet bw (k + 1) c).Nonempty,
        pRow'[c]'hc1 = (bw[(shadowSet bw (k + 1) c).max' hne]'(
          lt_of_lt_of_le (shadowSet_max'_lt hne) hk)).snd ∧
        qRow'[c]'hc2 = (bw[(shadowSet bw (k + 1) c).min' hne]'(
          lt_of_lt_of_le (shadowSet_min'_lt hne) hk)).fst := by
  intro c hc1 hc2
  by_cases hcc : c = c₀
  · subst hcc
    obtain ⟨hne, hq⟩ := hq_at hc2
    exact ⟨hne, by simp only [hp_at hc1, shadowSet_succ_max' hc₀ hne], hq⟩
  · obtain ⟨hc1', hp⟩ := hp_ne c hc1 hcc
    obtain ⟨hc2', hq⟩ := hq_ne c hc2 hcc
    obtain ⟨hne, hmax, hmin⟩ := hinv.cells c hc1' hc2'
    have hs_eq : shadowSet bw (k + 1) c = shadowSet bw k c := by
      rw [shadowSet_succ_eq bw hc₀, ite_eq_right hcc]
    exact ⟨hs_eq ▸ hne, by simpa only [hs_eq, hp] using hmax, by simpa only [hs_eq, hq] using hmin⟩

private theorem rowPass_shadow_step_none {m n : ℕ} {bw : List (Fin m × Fin n)} {k c₀ : ℕ}
    (hk : k < bw.length) {st : RowPassState (Fin n) (Fin m)}
    (hinv : RowPassInv bw k (le_of_lt hk) st) (hc₀ : shadowClass bw k = c₀ + 1)
    {r0' : List (Fin n)} (hbm : bumpRow true (bw[k]'hk).snd st.pRow = (r0', none))
    (hbm_idx : bumpIdx true (bw[k]'hk).snd st.pRow = c₀) :
    RowPassInv bw (k + 1) hk ⟨r0', st.qRow ++ [(bw[k]'hk).fst], st.bumped⟩ := by
  have hspec_bm := bumpRow_spec true (bw[k]'hk).snd st.pRow hinv.rowSorted
  rw [hbm] at hspec_bm
  dsimp only at hspec_bm
  obtain ⟨hr0'_eq, hidx_eq, _⟩ := hspec_bm.right.right
  subst hr0'_eq
  have hc0_eq : c₀ = st.pRow.length := hbm_idx.symm.trans hidx_eq
  have hsh_emp : shadowSet bw k c₀ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun l hl => by
    have := Finset.le_sup (f := shadowClass bw) (Finset.mem_filter.mp hl).left
    have := shadowSet_mem_class hl
    have := hinv.lenSup
    omega
  have hpred_none : shadowPred bw k = none := by simp [shadowPred, hc₀, hsh_emp]
  refine ⟨hspec_bm.left, by simp [hinv.lenEq], ?_, ?_, hinv.bumpedSorted, ?_⟩
  · rw [Finset.range_add_one, Finset.sup_insert, ← hinv.lenSup, hc₀,
      List.length_append, List.length_singleton, hc0_eq]
    omega
  · refine rowPass_cells_step hk hinv hc₀
      (fun _ hc hne => getElem_append_singleton_ne st.pRow _ hc (hc0_eq ▸ hne))
      (fun _ hc hne => getElem_append_singleton_ne st.qRow _ hc (hinv.lenEq ▸ hc0_eq ▸ hne))
      (fun _ => by simp [hc0_eq])
      (fun _ => by
        have hmin_s : (shadowSet bw (k + 1) c₀).min' (shadowSet_succ_nonempty hc₀) = k := by
          simp [shadowSet_succ_eq bw hc₀, hsh_emp]
        refine ⟨shadowSet_succ_nonempty hc₀, ?_⟩
        simp only [hmin_s]
        simp [hinv.lenEq.symm ▸ hc0_eq])
  · intro q
    have hnot : ¬ IsShadowBump bw q k := fun ⟨_, _, _, hp, _, _⟩ => by
      rw [hpred_none] at hp
      cases hp
    simp [hinv.bumpedCount q, Finset.range_add_one, Finset.filter_insert, hnot]

private theorem rowPass_shadow_step_some_sorted {m n : ℕ} {bw : List (Fin m × Fin n)}
    (hbw : bw.Pairwise (biwordRel true)) {k c₀ l₀ : ℕ} (hk : k < bw.length)
    (hinv_all : ∀ j < k + 1, (hj : j ≤ bw.length) → RowPassInv bw j hj (rowPass (bw.take j)))
    (hc₀ : shadowClass bw k = c₀ + 1) (hl₀_mem : l₀ ∈ shadowSet bw k c₀)
    (hl₀_max : ∀ l ∈ shadowSet bw k c₀, l ≤ l₀)
    {p' : Fin n} (hp'_eq : p' = (bw[l₀]'(lt_trans (shadowSet_mem_lt hl₀_mem) hk)).snd) :
    ((rowPass (bw.take k)).bumped ++ [((bw[k]'hk).fst, p')]).Pairwise (biwordRel true) := by
  have hinv := hinv_all k (Nat.lt_succ_self k) (le_of_lt hk)
  have hl₀_lt : l₀ < k := shadowSet_mem_lt hl₀_mem
  rw [List.pairwise_append]
  refine ⟨hinv.bumpedSorted, by simp, fun q₁ hq₁ q₂ hq₂ => ?_⟩
  rw [List.mem_singleton.mp hq₂]
  obtain ⟨l₁, hl₁_mem⟩ := Finset.card_pos.mp (hinv.bumpedCount q₁ ▸ List.count_pos_iff.mpr hq₁)
  obtain ⟨hl₁_k, hl₁_len, l₁', _, hpred₁, hq1_f, hq1_s⟩ := Finset.mem_filter.mp hl₁_mem
  have hl₁_lt : l₁ < k := Finset.mem_range.mp hl₁_k
  rcases List.pairwise_iff_getElem.mp hbw l₁ k hl₁_len hk hl₁_lt with hfst_lt | ⟨hfst_eq, hsnd_le⟩
  · exact Or.inl (hq1_f ▸ hfst_lt)
  · refine Or.inr ⟨hq1_f.symm.trans hfst_eq, ?_⟩
    have := shadowClass_gt_of_lt_le bw hl₁_lt hk hsnd_le
    have := shadowClass_pos bw hl₁_len
    let c₁ := shadowClass bw l₁ - 1
    have hc1_lt_c0 : c₁ < c₀ := by omega
    have hl₀_lt_l₁ : l₀ < l₁ := by_contra fun hge => by
      have hrel_0k := List.pairwise_iff_getElem.mp hbw l₀ k (lt_trans hl₀_lt hk) hk hl₀_lt
      have h1 : (bw[l₁]'hl₁_len).fst ≤ (bw[l₀]'(lt_trans hl₀_lt hk)).fst :=
        (eq_or_lt_of_le (not_lt.mp hge)).elim (fun h => h ▸ le_rfl) fun hlt =>
          biwordRel_fst_le (List.pairwise_iff_getElem.mp hbw l₁ l₀ hl₁_len (lt_trans hl₀_lt hk) hlt)
      have hf_l0 := le_antisymm (biwordRel_fst_le hrel_0k) (hfst_eq ▸ h1)
      have := shadowClass_gt_of_lt_le bw hl₀_lt hk
        (hrel_0k.elim (fun h => absurd hf_l0 (ne_of_lt h)) And.right)
      have := shadowSet_mem_class hl₀_mem
      omega
    have hinv₁ := hinv_all l₁ (Nat.lt_succ_of_lt hl₁_lt) (le_of_lt hl₁_len)
    have hc0_lt₁ : c₀ < (rowPass (bw.take l₁)).pRow.length := by
      rw [hinv₁.lenSup]
      have := Finset.le_sup (f := shadowClass bw) (Finset.mem_range.mpr hl₀_lt_l₁)
      have := shadowSet_mem_class hl₀_mem
      omega
    have hc1_lt₁ : c₁ < (rowPass (bw.take l₁)).pRow.length := lt_trans hc1_lt_c0 hc0_lt₁
    obtain ⟨hne_c1, hmax_c1, _⟩ := hinv₁.cells c₁ hc1_lt₁ (hinv₁.lenEq ▸ hc1_lt₁)
    obtain ⟨hne_c0, hmax_c0, _⟩ := hinv₁.cells c₀ hc0_lt₁ (hinv₁.lenEq ▸ hc0_lt₁)
    have hmax_c1_eq : (shadowSet bw l₁ c₁).max' hne_c1 = l₁' := by
      simpa [shadowPred, c₁, hne_c1] using hpred₁
    have hmax_c0_eq : (shadowSet bw l₁ c₀).max' hne_c0 = l₀ :=
      le_antisymm (Finset.max'_le _ _ _ fun l hl =>
          hl₀_max l (mem_shadowSet.mpr ⟨lt_trans (shadowSet_mem_lt hl) hl₁_lt,
            shadowSet_mem_class hl⟩))
        (Finset.le_max' _ l₀ (mem_shadowSet.mpr ⟨hl₀_lt_l₁, shadowSet_mem_class hl₀_mem⟩))
    have hle_row := List.pairwise_iff_getElem.mp hinv₁.rowSorted c₁ c₀ hc1_lt₁ hc0_lt₁ hc1_lt_c0
    simpa only [rowRel, ↓reduceIte, hmax_c1, hmax_c0, hmax_c1_eq, hmax_c0_eq, hq1_s, ← hp'_eq] using
      hle_row

private theorem rowPass_shadow_inv {m n : ℕ} (bw : List (Fin m × Fin n))
    (hbw : bw.Pairwise (biwordRel true)) (k : ℕ) (hk : k ≤ bw.length) :
    RowPassInv bw k hk (rowPass (bw.take k)) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      exact ⟨by simp [rowPass], rfl, by simp [rowPass], fun _ hc1 _ => by simp [rowPass] at hc1,
        by simp [rowPass], fun _ => by simp [rowPass]⟩
    | succ k =>
      have hk' : k < bw.length := hk
      have hinv := ih k (Nat.lt_succ_self k) (le_of_lt hk')
      have hck_pos := shadowClass_pos bw hk'
      obtain ⟨c₀, hc₀⟩ : ∃ c₀, shadowClass bw k = c₀ + 1 := ⟨shadowClass bw k - 1, by omega⟩
      have hbm_idx := bumpIdx_eq_shadowClass_pred hbw hk' hinv hc₀
      rw [List.take_succ_eq_append_getElem hk', rowPass_append_singleton]
      dsimp only
      cases hbm : bumpRow true (bw[k]'hk').snd (rowPass (bw.take k)).pRow with
      | mk r0' out =>
        cases out with
        | none => exact rowPass_shadow_step_none hk' hinv hc₀ hbm hbm_idx
        | some p' =>
          have hspec_bm := bumpRow_spec true (bw[k]'hk').snd (rowPass (bw.take k)).pRow
            hinv.rowSorted
          rw [hbm] at hspec_bm
          dsimp only at hspec_bm
          obtain ⟨pre, _, hst_eq, hr0'_eq, hplen, _, _, _⟩ := hspec_bm.right.right
          have hr0'_len : r0'.length = (rowPass (bw.take k)).pRow.length := by
            simpa [hbm] using bumpRow_fst_length true (bw[k]'hk').snd (rowPass (bw.take k)).pRow
          have hc0_lt : c₀ < (rowPass (bw.take k)).pRow.length := by
            rw [← hbm_idx, ← hplen, hst_eq]
            simp
          obtain ⟨hne0, hmax0, hmin0⟩ := hinv.cells c₀ hc0_lt (hinv.lenEq ▸ hc0_lt)
          let l₀ := (shadowSet bw k c₀).max' hne0
          have hl₀_lt : l₀ < k := shadowSet_max'_lt hne0
          have hp'_eq : p' = (bw[l₀]'(lt_trans hl₀_lt hk')).snd :=
            Eq.trans (by simp [hst_eq, (hplen.trans hbm_idx).symm]) hmax0
          have hpred_some : shadowPred bw k = some l₀ := by simp [shadowPred, hc₀, hne0, l₀]
          refine ⟨hspec_bm.left, hr0'_len.trans hinv.lenEq, ?_, ?_, ?_, ?_⟩
          · rw [Finset.range_add_one, Finset.sup_insert, ← hinv.lenSup, hc₀, hr0'_len]
            omega
          · exact rowPass_cells_step hk' hinv hc₀
              (fun c hc hne => ⟨hr0'_len ▸ hc, by
                simpa [hbm] using bumpRow_fst_getElem_ne true (bw[k]'hk').snd
                  (rowPass (bw.take k)).pRow (hr0'_len ▸ hc) (by simpa [hbm] using hc)
                  (hbm_idx.symm ▸ hne)⟩)
              (fun _ hc _ => ⟨hc, rfl⟩)
              (fun _ => by simp [hr0'_eq, ← hplen.trans hbm_idx])
              (fun _ => ⟨shadowSet_succ_nonempty hc₀, by
                simpa only [shadowSet_succ_min' hc₀ hne0] using hmin0⟩)
          · exact rowPass_shadow_step_some_sorted hbw hk' ih hc₀ (Finset.max'_mem _ hne0)
              (Finset.le_max' _) hp'_eq
          · intro q
            have hiff : IsShadowBump bw q k ↔ ((bw[k]'hk').fst, p') = q :=
              ⟨fun ⟨_, _, _, hp, hf, hs⟩ => by
                cases Option.some.inj (hpred_some.symm.trans hp)
                exact Prod.ext hf (hp'_eq.trans hs),
               fun hq => ⟨hk', l₀, lt_trans hl₀_lt hk', hpred_some, (Prod.ext_iff.mp hq).left,
                hp'_eq ▸ (Prod.ext_iff.mp hq).right⟩⟩
            by_cases hq : ((bw[k]'hk').fst, p') = q <;>
              simp [List.count_append, hinv.bumpedCount q, Finset.range_add_one,
                Finset.filter_insert, hiff, hq]

private theorem rowPass_shadow_inv_full {m n : ℕ} {bw : List (Fin m × Fin n)}
    (hbw : bw.Pairwise (biwordRel true)) : RowPassInv bw bw.length le_rfl (rowPass bw) := by
  simpa only [List.take_length] using rowPass_shadow_inv bw hbw bw.length le_rfl

/-! ### 3. Biword transpose index bijection (`TransposeMap`) and `foldRsk_transpose` -/

private theorem list_count_take_lt {α : Type*} [DecidableEq α] (l : List α) {k : ℕ}
    (hk : k < l.length) : (l.take k).count (l[k]'hk) < l.count (l[k]'hk) := by
  have hc := congrArg (List.count (l[k]'hk))
    ((List.cons_getElem_drop_succ (h := hk)).symm ▸ List.take_append_drop k l)
  rw [List.count_append, List.count_cons_self] at hc
  omega

private theorem list_count_take_strictMono {α : Type*} [DecidableEq α] (l : List α) {k₁ k₂ : ℕ}
    (hk1 : k₁ < l.length) (hk2 : k₂ < l.length) (hlt : k₁ < k₂) (heq : l[k₁]'hk1 = l[k₂]'hk2) :
    (l.take k₁).count (l[k₁]'hk1) < (l.take k₂).count (l[k₂]'hk2) := by
  have hk1' : k₁ < (l.take k₂).length := by
    rw [List.length_take]
    omega
  simpa [List.take_take, Nat.min_eq_left (le_of_lt hlt), heq] using
    list_count_take_lt (l.take k₂) hk1'

private theorem list_exists_index_of_lt_count {α : Type*} [DecidableEq α] (l : List α) (a : α)
    {t : ℕ} (ht : t < l.count a) :
    ∃ k : Fin l.length, l[k.val] = a ∧ (l.take k.val).count a = t := by
  induction l generalizing t with
  | nil => simp at ht
  | cons x xs ih =>
    by_cases hxa : x = a
    · subst hxa
      cases t with
      | zero => exact ⟨⟨0, by simp⟩, rfl, rfl⟩
      | succ t' =>
        simp only [List.count_cons_self] at ht
        obtain ⟨k, hk_eq, hk_cnt⟩ := ih (by omega : t' < xs.count x)
        exact ⟨⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩, hk_eq, by simp [hk_cnt]⟩
    · simp only [List.count_cons, beq_eq_false_iff_ne.mpr hxa] at ht
      obtain ⟨k, hk_eq, hk_cnt⟩ := ih ht
      exact ⟨⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩, hk_eq, by
        simp [List.count_cons, beq_eq_false_iff_ne.mpr hxa, hk_cnt]⟩

private noncomputable def biwordIdxEquiv {α : Type*} [DecidableEq α] (bw : List α) :
    Fin bw.length ≃ { x : α × ℕ // x.snd < bw.count x.fst } :=
  Equiv.ofBijective
    (fun k => ⟨(bw[k.val], (bw.take k.val).count bw[k.val]), list_count_take_lt bw k.isLt⟩)
    ⟨fun k₁ k₂ h => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp (congrArg Subtype.val h)
      rcases lt_trichotomy k₁.val k₂.val with hlt | heq | hgt
      · exact absurd h2 (ne_of_lt (list_count_take_strictMono bw k₁.isLt k₂.isLt hlt h1))
      · exact Fin.ext heq
      · exact absurd h2.symm (ne_of_lt (list_count_take_strictMono bw k₂.isLt k₁.isLt hgt h1.symm)),
     fun ⟨⟨p, t⟩, ht⟩ => by
      obtain ⟨k, hk1, hk2⟩ := list_exists_index_of_lt_count bw p ht
      exact ⟨k, Subtype.ext (Prod.ext hk1 (by simpa [hk1] using hk2))⟩⟩

private structure TransposeMap {m n : ℕ} (bw : List (Fin m × Fin n))
    (bwT : List (Fin n × Fin m)) where
  hbw : bw.Pairwise (biwordRel true)
  hbwT : bwT.Pairwise (biwordRel true)
  equiv : Fin bw.length ≃ Fin bwT.length
  swap : ∀ k : Fin bw.length, bwT[(equiv k).val] = (bw[k.val].snd, bw[k.val].fst)
  cnt : ∀ k : Fin bw.length,
    (bwT.take (equiv k).val).count bwT[(equiv k).val] = (bw.take k.val).count bw[k.val]

private def TransposeMap.symm {m n : ℕ} {bw : List (Fin m × Fin n)} {bwT : List (Fin n × Fin m)}
    (T : TransposeMap bw bwT) : TransposeMap bwT bw where
  hbw := T.hbwT
  hbwT := T.hbw
  equiv := T.equiv.symm
  swap k' := by
    have h := T.swap (T.equiv.symm k')
    simp only [Equiv.apply_symm_apply] at h
    exact Prod.ext (congrArg Prod.snd h).symm (congrArg Prod.fst h).symm
  cnt k' := by
    have h := T.cnt (T.equiv.symm k')
    simp only [Equiv.apply_symm_apply] at h
    exact h.symm

private noncomputable def TransposeMap.ofCountEq {m n : ℕ}
    {bw : List (Fin m × Fin n)} {bwT : List (Fin n × Fin m)}
    (hbw : bw.Pairwise (biwordRel true)) (hbwT : bwT.Pairwise (biwordRel true))
    (hswap : ∀ i j, bwT.count (j, i) = bw.count (i, j)) :
    TransposeMap bw bwT :=
  let e1 := biwordIdxEquiv bw
  let e2 := biwordIdxEquiv bwT
  let eswap : { x : (Fin m × Fin n) × ℕ // x.snd < bw.count x.fst } ≃
      { x : (Fin n × Fin m) × ℕ // x.snd < bwT.count x.fst } :=
    { toFun := fun ⟨⟨⟨i, j⟩, t⟩, ht⟩ => ⟨((j, i), t), (hswap i j).symm ▸ ht⟩
      invFun := fun ⟨⟨⟨j, i⟩, t⟩, ht⟩ => ⟨((i, j), t), hswap i j ▸ ht⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl }
  { hbw := hbw
    hbwT := hbwT
    equiv := e1.trans (eswap.trans e2.symm)
    swap := fun k =>
      (Prod.ext_iff.mp (congrArg Subtype.val (e2.apply_symm_apply (eswap (e1 k))))).left
    cnt := fun k =>
      (Prod.ext_iff.mp (congrArg Subtype.val (e2.apply_symm_apply (eswap (e1 k))))).right }

private theorem TransposeMap.ord_forward {m n : ℕ} {bw : List (Fin m × Fin n)}
    {bwT : List (Fin n × Fin m)} (T : TransposeMap bw bwT) {l k : Fin bw.length}
    (hlk : l.val < k.val) (hsnd : bw[l.val].snd ≤ bw[k.val].snd) :
    (T.equiv l).val < (T.equiv k).val ∧ bwT[(T.equiv l).val].snd ≤ bwT[(T.equiv k).val].snd := by
  have hfst : bw[l.val].fst ≤ bw[k.val].fst :=
    biwordRel_fst_le (List.pairwise_iff_getElem.mp T.hbw l.val k.val l.isLt k.isLt hlk)
  refine ⟨by_contra fun hge => ?_, ?_⟩
  · rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
    · have := T.equiv.injective (Fin.ext heq.symm)
      omega
    · rcases List.pairwise_iff_getElem.mp T.hbwT (T.equiv k).val (T.equiv l).val
          (T.equiv k).isLt (T.equiv l).isLt hgt with h1 | ⟨h1, h2⟩
      · rw [T.swap k, T.swap l] at h1
        exact not_lt_of_ge hsnd h1
      · rw [T.swap k, T.swap l] at h1 h2
        dsimp only at h1 h2
        have hsame : bw[l.val] = bw[k.val] :=
          Prod.ext (le_antisymm hfst h2) (le_antisymm hsnd (le_of_eq h1))
        have hsameT : bwT[(T.equiv k).val] = bwT[(T.equiv l).val] := by
          rw [T.swap k, T.swap l, hsame]
        have hc1 := list_count_take_strictMono bw l.isLt k.isLt hlk hsame
        have hc2 := list_count_take_strictMono bwT (T.equiv k).isLt (T.equiv l).isLt hgt hsameT
        rw [T.cnt k, T.cnt l] at hc2
        omega
  · rw [T.swap l, T.swap k]
    exact hfst

private theorem TransposeMap.ord_iff {m n : ℕ} {bw : List (Fin m × Fin n)}
    {bwT : List (Fin n × Fin m)} (T : TransposeMap bw bwT) (l k : Fin bw.length) :
    (l.val < k.val ∧ bw[l.val].snd ≤ bw[k.val].snd) ↔
      ((T.equiv l).val < (T.equiv k).val ∧ bwT[(T.equiv l).val].snd ≤ bwT[(T.equiv k).val].snd) :=
  ⟨fun ⟨h1, h2⟩ => T.ord_forward h1 h2, fun ⟨h1, h2⟩ => by
    simpa only [TransposeMap.symm, Equiv.symm_apply_apply] using T.symm.ord_forward h1 h2⟩

private theorem TransposeMap.shadowClass_eq {m n : ℕ} {bw : List (Fin m × Fin n)}
    {bwT : List (Fin n × Fin m)} (T : TransposeMap bw bwT) (k : Fin bw.length) :
    shadowClass bwT (T.equiv k).val = shadowClass bw k.val := by
  induction hr : k.val using Nat.strong_induction_on generalizing k with
  | ind r ihr =>
    subst hr
    obtain ⟨c, hc⟩ : ∃ c, shadowClass bw k.val = c + 1 :=
      ⟨shadowClass bw k.val - 1, (Nat.sub_add_cancel (shadowClass_pos bw k.isLt)).symm⟩
    rw [hc, shadowClass_eq_succ_iff bwT (T.equiv k).isLt]
    obtain ⟨hall, hbot⟩ := (shadowClass_eq_succ_iff bw k.isLt).mp hc
    refine ⟨fun l' hl' hle' => ?_, ?_⟩
    · let l := T.equiv.symm ⟨l', lt_trans hl' (T.equiv k).isLt⟩
      have hπl : T.equiv l = ⟨l', lt_trans hl' (T.equiv k).isLt⟩ := T.equiv.apply_symm_apply _
      have hord := (T.ord_iff l k).mpr ⟨by simpa [hπl] using hl', by simpa [hπl] using hle'⟩
      have hih := ihr l.val hord.left l rfl
      rw [hπl] at hih
      exact hih.symm ▸ hall l.val hord.left hord.right
    · rcases hbot with rfl | ⟨l, hlk, hle, hcl⟩
      · exact Or.inl rfl
      · let lFin : Fin bw.length := ⟨l, lt_trans hlk k.isLt⟩
        have hord := (T.ord_iff lFin k).mp ⟨hlk, hle⟩
        exact Or.inr ⟨(T.equiv lFin).val, hord.left, hord.right, (ihr l hlk lFin rfl).trans hcl⟩

private theorem TransposeMap.shadowSet_mem {m n : ℕ} {bw : List (Fin m × Fin n)}
    {bwT : List (Fin n × Fin m)} (T : TransposeMap bw bwT) {c : ℕ} {k : Fin bw.length}
    (hk : k.val ∈ shadowSet bw bw.length c) : (T.equiv k).val ∈ shadowSet bwT bwT.length c :=
  mem_shadowSet.mpr ⟨(T.equiv k).isLt, (T.shadowClass_eq k).trans (shadowSet_mem_class hk)⟩

private theorem TransposeMap.shadowSet_rev_dir {m n : ℕ} {bw : List (Fin m × Fin n)}
    {bwT : List (Fin n × Fin m)} (T : TransposeMap bw bwT) {c : ℕ} {k₁ k₂ : Fin bw.length}
    (h1 : k₁.val ∈ shadowSet bw bw.length c) (h2 : k₂.val ∈ shadowSet bw bw.length c)
    (hlt : k₁.val < k₂.val) : (T.equiv k₂).val < (T.equiv k₁).val := by
  have hst := shadowSet_strict_order T.hbw le_rfl h1 h2 hlt
  by_contra hge
  rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hltT
  · have := T.equiv.injective (Fin.ext heq)
    omega
  · have hstT := shadowSet_strict_order T.hbwT le_rfl (T.shadowSet_mem h1) (T.shadowSet_mem h2) hltT
    rw [T.swap k₁, T.swap k₂] at hstT
    exact not_lt_of_gt hst.right hstT.left

private theorem TransposeMap.shadowSet_rev {m n : ℕ} {bw : List (Fin m × Fin n)}
    {bwT : List (Fin n × Fin m)} (T : TransposeMap bw bwT) {c : ℕ} {k₁ k₂ : Fin bw.length}
    (h1 : k₁.val ∈ shadowSet bw bw.length c) (h2 : k₂.val ∈ shadowSet bw bw.length c) :
    k₁.val < k₂.val ↔ (T.equiv k₂).val < (T.equiv k₁).val :=
  ⟨T.shadowSet_rev_dir h1 h2, fun hltT => by
    have h := T.symm.shadowSet_rev_dir (T.shadowSet_mem h2) (T.shadowSet_mem h1) hltT
    dsimp only [TransposeMap.symm] at h
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
    exact h⟩

private theorem TransposeMap.sup_le {m n : ℕ} {bw : List (Fin m × Fin n)}
    {bwT : List (Fin n × Fin m)} (T : TransposeMap bw bwT) :
    (Finset.range bw.length).sup (shadowClass bw) ≤
      (Finset.range bwT.length).sup (shadowClass bwT) :=
  Finset.sup_le fun l hl => by
    let k : Fin bw.length := ⟨l, Finset.mem_range.mp hl⟩
    rw [← T.shadowClass_eq k]
    exact Finset.le_sup (f := shadowClass bwT) (Finset.mem_range.mpr (T.equiv k).isLt)

private theorem TransposeMap.rowPass_pRow_eq {m n : ℕ} {bw : List (Fin m × Fin n)}
    {bwT : List (Fin n × Fin m)} (T : TransposeMap bw bwT) :
    (rowPass bwT).pRow = (rowPass bw).qRow := by
  have hinvA := rowPass_shadow_inv_full T.hbw
  have hinvT := rowPass_shadow_inv_full T.hbwT
  have hlen : (rowPass bwT).pRow.length = (rowPass bw).qRow.length := by
    rw [hinvT.lenSup, ← hinvA.lenEq, hinvA.lenSup]
    exact le_antisymm T.symm.sup_le T.sup_le
  refine List.ext_getElem hlen fun c hc1 hc2 => ?_
  obtain ⟨hneT, hmaxT, _⟩ := hinvT.cells c hc1 (hinvT.lenEq ▸ hc1)
  obtain ⟨hneA, _, hminA⟩ := hinvA.cells c (hinvA.lenEq ▸ hc2) hc2
  rw [hmaxT, hminA]
  let kMin : Fin bw.length := ⟨(shadowSet bw bw.length c).min' hneA, shadowSet_min'_lt hneA⟩
  have hmaxT_eq : (shadowSet bwT bwT.length c).max' hneT = (T.equiv kMin).val :=
    le_antisymm (Finset.max'_le _ _ _ fun l' hl' => by
      let k := T.equiv.symm ⟨l', shadowSet_mem_lt hl'⟩
      have hπk : T.equiv k = ⟨l', shadowSet_mem_lt hl'⟩ := T.equiv.apply_symm_apply _
      have hk_in : k.val ∈ shadowSet bw bw.length c := by
        simpa only [TransposeMap.symm, Equiv.symm_apply_apply] using
          T.symm.shadowSet_mem (k := ⟨l', shadowSet_mem_lt hl'⟩) hl'
      have hle : (T.equiv k).val ≤ (T.equiv kMin).val :=
        (eq_or_lt_of_le (Finset.min'_le _ _ hk_in)).elim
          (fun h => by rw [show kMin = k from Fin.ext h])
          fun hlt => le_of_lt ((T.shadowSet_rev (Finset.min'_mem _ hneA) hk_in).mp hlt)
      simpa [hπk] using hle) (Finset.le_max' _ _ (T.shadowSet_mem (Finset.min'_mem _ hneA)))
  simpa only [hmaxT_eq] using congrArg Prod.snd (T.swap kMin)

private theorem TransposeMap.shadowPred_forward {m n : ℕ} {bw : List (Fin m × Fin n)}
    {bwT : List (Fin n × Fin m)} (T : TransposeMap bw bwT) (k₁ k₂ : Fin bw.length)
    (h : shadowPred bw k₂.val = some k₁.val) :
    shadowPred bwT (T.equiv k₁).val = some (T.equiv k₂).val := by
  rw [shadowPred_eq_some_iff bw k₂.isLt] at h
  rw [shadowPred_eq_some_iff bwT (T.equiv k₁).isLt, T.shadowClass_eq k₁, T.shadowClass_eq k₂]
  obtain ⟨hlt, hcl, hnone⟩ := h
  let c := shadowClass bw k₂.val - 1
  have := shadowClass_pos bw k₂.isLt
  have hmem_c : ∀ k : Fin bw.length, shadowClass bw k.val = shadowClass bw k₂.val →
      k.val ∈ shadowSet bw bw.length c := fun k hk => mem_shadowSet.mpr ⟨k.isLt, by omega⟩
  have hc1 := hmem_c k₁ hcl
  have hc2 := hmem_c k₂ rfl
  refine ⟨(T.shadowSet_rev hc1 hc2).mp hlt, hcl.symm, fun t' ht1 ht2 hct => ?_⟩
  let kt := T.equiv.symm ⟨t', lt_trans ht2 (T.equiv k₁).isLt⟩
  have hπkt : T.equiv kt = ⟨t', lt_trans ht2 (T.equiv k₁).isLt⟩ := T.equiv.apply_symm_apply _
  have hckt : shadowClass bw kt.val = shadowClass bw k₂.val := by
    have hclt := T.shadowClass_eq kt
    rw [hπkt] at hclt
    exact hclt.symm.trans (hct.trans hcl)
  have hct_mem := hmem_c kt hckt
  exact hnone kt.val
    ((T.shadowSet_rev hc1 hct_mem).mpr (by simpa [hπkt] using ht2))
    ((T.shadowSet_rev hct_mem hc2).mpr (by simpa [hπkt] using ht1)) hckt

private def TransposeMap.bumpMap {m n : ℕ} {bw : List (Fin m × Fin n)}
    {bwT : List (Fin n × Fin m)} (T : TransposeMap bw bwT) (l : ℕ) : ℕ :=
  match shadowPred bw l with
  | none => 0
  | some l₁ => if hl₁ : l₁ < bw.length then (T.equiv ⟨l₁, hl₁⟩).val else 0

private theorem TransposeMap.bumpMap_mem {m n : ℕ} {bw : List (Fin m × Fin n)}
    {bwT : List (Fin n × Fin m)} (T : TransposeMap bw bwT) {i : Fin m} {j : Fin n} {l : ℕ}
    (hl : l ∈ (Finset.range bw.length).filter (IsShadowBump bw (i, j))) :
    T.bumpMap l ∈ (Finset.range bwT.length).filter (IsShadowBump bwT (j, i)) := by
  obtain ⟨_, hl_len, l₁, hl₁_len, hpred, hf, hs⟩ := Finset.mem_filter.mp hl
  simp only [TransposeMap.bumpMap, hpred, hl₁_len, ↓reduceDIte]
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (T.equiv ⟨l₁, hl₁_len⟩).isLt,
    (T.equiv ⟨l₁, hl₁_len⟩).isLt, (T.equiv ⟨l, hl_len⟩).val, (T.equiv ⟨l, hl_len⟩).isLt,
    T.shadowPred_forward ⟨l₁, hl₁_len⟩ ⟨l, hl_len⟩ hpred,
    (congrArg Prod.fst (T.swap ⟨l₁, hl₁_len⟩)).trans hs,
    (congrArg Prod.snd (T.swap ⟨l, hl_len⟩)).trans hf⟩

private theorem TransposeMap.bumpMap_inv {m n : ℕ} {bw : List (Fin m × Fin n)}
    {bwT : List (Fin n × Fin m)} (T : TransposeMap bw bwT) {p : Fin m × Fin n} {l : ℕ}
    (hl : l ∈ (Finset.range bw.length).filter (IsShadowBump bw p)) :
    T.symm.bumpMap (T.bumpMap l) = l := by
  obtain ⟨_, hl_len, l₁, hl₁_len, hpred, _, _⟩ := Finset.mem_filter.mp hl
  have hpredT := T.shadowPred_forward ⟨l₁, hl₁_len⟩ ⟨l, hl_len⟩ hpred
  simp only [TransposeMap.bumpMap, hpred, hl₁_len, ↓reduceDIte, hpredT,
    (T.equiv ⟨l, hl_len⟩).isLt, TransposeMap.symm, Fin.eta, Equiv.symm_apply_apply]

private theorem TransposeMap.bumped_count_swap {m n : ℕ} {bw : List (Fin m × Fin n)}
    {bwT : List (Fin n × Fin m)} (T : TransposeMap bw bwT) (i : Fin m) (j : Fin n) :
    (rowPass bwT).bumped.count (j, i) = (rowPass bw).bumped.count (i, j) := by
  rw [(rowPass_shadow_inv_full T.hbwT).bumpedCount, (rowPass_shadow_inv_full T.hbw).bumpedCount]
  exact (Finset.card_nbij' T.bumpMap T.symm.bumpMap
    (fun _ => T.bumpMap_mem) (fun _ => T.symm.bumpMap_mem)
    (fun _ => T.bumpMap_inv) (fun _ => T.symm.bumpMap_inv)).symm

/-- **Viennot shadow-line transpose symmetry** on arbitrary paired `biwordRel true`-sorted biwords:
if `bwT` has the coordinate-swapped multiplicities of `bw`, then `foldRsk true bwT` equals
`(foldRsk true bw).swap`. -/
theorem foldRsk_transpose {m n : ℕ}
    (bw : List (Fin m × Fin n)) (bwT : List (Fin n × Fin m))
    (hbw : bw.Pairwise (biwordRel true)) (hbwT : bwT.Pairwise (biwordRel true))
    (hswap : ∀ i j, bwT.count (j, i) = bw.count (i, j)) :
    foldRsk true bwT = (foldRsk true bw).swap := by
  induction hN : bw.length using Nat.strong_induction_on generalizing bw bwT with
  | ind N ih =>
    let T := TransposeMap.ofCountEq hbw hbwT hswap
    have hlen_eq : bwT.length = bw.length := by simpa using Fintype.card_congr T.equiv.symm
    cases N with
    | zero =>
      rw [List.eq_nil_of_length_eq_zero hN, List.eq_nil_of_length_eq_zero (hlen_eq.trans hN)]
      rfl
    | succ N' =>
      have hne_bw : bw ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hne_bwT : bwT ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hinvA := rowPass_shadow_inv_full hbw
      have hinvT := rowPass_shadow_inv_full hbwT
      have hlen_lt : (rowPass bw).bumped.length < N' + 1 := by
        have hsum_fold := (foldRsk_spec true bw hbw).sumLen
        rw [foldRsk_eq_rowPass bw hne_bw, List.map_cons, List.sum_cons] at hsum_fold
        have := (foldRsk_spec true (rowPass bw).bumped hinvA.bumpedSorted).sumLen
        have h0 : 0 < bw.length := by omega
        have := hinvA.lenSup ▸ Finset.le_sup (f := shadowClass bw) (Finset.mem_range.mpr h0)
        have := shadowClass_pos bw h0
        omega
      have hih_tail := ih (rowPass bw).bumped.length hlen_lt (rowPass bw).bumped
        (rowPass bwT).bumped hinvA.bumpedSorted hinvT.bumpedSorted T.bumped_count_swap rfl
      rw [foldRsk_eq_rowPass bw hne_bw, foldRsk_eq_rowPass bwT hne_bwT,
        T.rowPass_pRow_eq, T.symm.rowPass_pRow_eq.symm, hih_tail]
      rfl

end Cslib.Combinatorics.RSK.Internal
