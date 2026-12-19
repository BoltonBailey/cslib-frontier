/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.YoungTableaux.Basic
public import CslibFrontier.Foundations.Combinatorics.YoungTableaux.Schensted
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.List.Basic
public import Mathlib.Order.Defs.LinearOrder

import Mathlib.Data.List.Perm.Basic

/-!
# Internal Recording-Tableau and Biword–Tableau Engine for RSK

Private engine imported by `CslibFrontier.Foundations.Combinatorics.YoungTableaux.RSK` and its
internal submodules. Implements `Q`-tableau recording, `biwordRel`, forward/reverse RSK folds, and
equivalences between sorted biwords and `FinSSYT` pairs.
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Combinatorics.RSK.Internal

open YoungTableaux

/-! ### 1. `Q`-tableau recording helpers (`appendAtRow`, `maxRowIdx`, `popCornerRow`) -/

private def QMaxColLt {β : Type*} [LinearOrder β] (Q : List (List β)) (q : β) (cNew : ℕ) : Prop :=
  (∀ r ∈ Q, ∀ x ∈ r, x ≤ q) ∧
  ∀ (i : ℕ) (hi : i < Q.length) (c : ℕ) (hc : c < Q[i].length), Q[i][c] = q → c < cNew

private theorem appendAtRow_eq_ite {β : Type*} {r : ℕ} (q : β) {Q : List (List β)}
    (hr : r ≤ Q.length) :
    appendAtRow r q Q = if h : r < Q.length then Q.set r (Q[r]'h ++ [q]) else Q ++ [[q]] := by
  induction Q generalizing r with
  | nil =>
    cases Nat.eq_zero_of_le_zero hr
    rfl
  | cons _ _ ih =>
    cases r with
    | zero => rfl
    | succ r' =>
      simp only [appendAtRow, List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ,
        ih (Nat.le_of_succ_le_succ hr)]
      split_ifs <;> rfl

private theorem appendAtRow_map_length {β : Type*} (r : ℕ) (q : β) (Q : List (List β))
    (hr : r ≤ Q.length) :
    (appendAtRow r q Q).map List.length =
      if h : r < Q.length then (Q.map List.length).set r (Q[r].length + 1)
      else Q.map List.length ++ [1] := by
  rw [appendAtRow_eq_ite q hr]
  split_ifs <;> simp [List.map_set]

@[local grind =]
private theorem appendAtRow_length {β : Type*} (r : ℕ) (q : β) (Q : List (List β))
    (hr : r ≤ Q.length) :
    (appendAtRow r q Q).length = if r < Q.length then Q.length else Q.length + 1 := by
  rw [appendAtRow_eq_ite q hr]
  split_ifs <;> simp

private theorem appendAtRow_count {β : Type*} [DecidableEq β] (r : ℕ) (q : β) (Q : List (List β))
    (hr : r ≤ Q.length) (a : β) :
    ((appendAtRow r q Q).map (·.count a)).sum =
      (Q.map (·.count a)).sum + (if q = a then 1 else 0) := by
  induction Q generalizing r with
  | nil =>
    obtain rfl := Nat.eq_zero_of_le_zero hr
    by_cases h : q = a <;> simp [appendAtRow, h]
  | cons _ _ ih =>
    cases r with
    | zero =>
      simp only [appendAtRow, List.map_cons, List.sum_cons, List.count_append,
        List.count_singleton, beq_iff_eq]
      split_ifs <;> omega
    | succ r' =>
      simp only [appendAtRow, List.map_cons, List.sum_cons, ih r' (Nat.le_of_succ_le_succ hr)]
      omega

@[local grind =]
private theorem getD_length_eq {β : Type*} (Q : List (List β)) (r : ℕ) :
    (Q.getD r []).length = if h : r < Q.length then Q[r].length else 0 := by
  by_cases h : r < Q.length <;> simp [List.getD_eq_getElem?_getD, h]

private theorem appendAtRow_getElem {β : Type*} (r : ℕ) (q : β) (Q : List (List β))
    (hr : r ≤ Q.length) {i : ℕ} (hi : i < (appendAtRow r q Q).length) :
    (appendAtRow r q Q)[i]'hi = if hir : i = r then Q.getD r [] ++ [q] else Q[i]'(by grind) := by
  by_cases hlt : r < Q.length <;> simp only [appendAtRow_eq_ite q hr, hlt, ↓reduceDIte]
  · by_cases hir : i = r
    · subst hir
      simp [List.getD_eq_getElem?_getD, hlt]
    · simp [List.getElem_set_ne (Ne.symm hir), hir]
  · by_cases hir : i = r
    · subst hir
      simp [show i = Q.length by omega]
    · simp [List.getElem_append_left (by grind : i < Q.length), hir]

private theorem appendAtRow_getElem_cases {β : Type*} {r : ℕ} {q : β} {Q : List (List β)}
    (hr : r ≤ Q.length) {i : ℕ} (hi : i < (appendAtRow r q Q).length)
    {c : ℕ} (hc : c < (appendAtRow r q Q)[i].length) :
    (i = r ∧ c = (Q.getD r []).length ∧ (appendAtRow r q Q)[i][c] = q) ∨
    ∃ (hiQ : i < Q.length) (hcQ : c < (Q[i]'hiQ).length),
      (appendAtRow r q Q)[i][c] = (Q[i]'hiQ)[c]'hcQ := by
  have hrow := appendAtRow_getElem r q Q hr hi
  by_cases hir : i = r
  · subst hir
    simp only [↓reduceDIte] at hrow
    have hc_le : c ≤ (Q.getD i []).length := by
      rw [hrow, List.length_append, List.length_singleton] at hc
      omega
    rcases eq_or_lt_of_le hc_le with hceq | hclt
    · exact Or.inl ⟨rfl, hceq, by simp [hrow, hceq]⟩
    · have hlt : i < Q.length := by grind
      have hcQ : c < Q[i].length := by grind
      exact Or.inr ⟨hlt, hcQ, by
        simp [hrow, List.getD_eq_getElem?_getD, hlt, List.getElem_append_left hcQ]⟩
  · simp only [hir, ↓reduceDIte] at hrow
    exact Or.inr ⟨by grind, hrow ▸ hc, by simp [hrow]⟩

private theorem mem_appendAtRow {β : Type*} {r : ℕ} {q x : β} {Q : List (List β)}
    (hr : r ≤ Q.length) {row : List β} (hrow : row ∈ appendAtRow r q Q) (hx : x ∈ row) :
    x = q ∨ ∃ row' ∈ Q, x ∈ row' := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrow
  obtain ⟨c, hc, rfl⟩ := List.mem_iff_getElem.mp hx
  rcases appendAtRow_getElem_cases hr hi hc with ⟨_, _, hq⟩ | ⟨hiQ, hcQ, hval⟩
  · exact Or.inl hq
  · exact Or.inr ⟨Q[i], List.getElem_mem hiQ, hval ▸ List.getElem_mem hcQ⟩

private theorem appendAtRow_validTab {β : Type*} [LinearOrder β] {r : ℕ} {q : β}
    {Q : List (List β)} (hQ : ValidTab true Q) (hr : r ≤ Q.length)
    (hsh : IsPartitionList ((appendAtRow r q Q).map List.length))
    (hmax : QMaxColLt Q q (Q.getD r []).length) :
    ValidTab true (appendAtRow r q Q) := by
  refine ⟨hsh, fun row hrow => ?_, fun i hi1 hi2 c hc1 hc2 => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrow
    rw [appendAtRow_getElem r q Q hr hi]
    split_ifs with hir
    · rw [List.pairwise_append]
      by_cases hlt : r < Q.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact ⟨hQ.right.left _ (List.getElem_mem hlt), by simp, fun x hx y hy =>
          List.mem_singleton.mp hy ▸ hmax.left _ (List.getElem_mem hlt) x hx⟩
      · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hlt)]
    · exact hQ.right.left _ (List.getElem_mem _)
  · rcases appendAtRow_getElem_cases hr hi1 hc1 with ⟨rfl, rfl, _⟩ | ⟨hi1Q, hc1Q, hval1⟩
    · rcases appendAtRow_getElem_cases hr hi2 hc2 with ⟨_, _, _⟩ | ⟨hi2Q, _, _⟩
      · omega
      · have := validTab_row_len_ge hQ (by omega : i ≤ i + 1) hi2Q
        grind
    · rcases appendAtRow_getElem_cases hr hi2 hc2 with ⟨_, _, hval2⟩ | ⟨hi2Q, hc2Q, hval2⟩
      · rw [hval1, hval2]
        exact lt_of_le_of_ne (hmax.left _ (List.getElem_mem hi1Q) _ (List.getElem_mem hc1Q))
          fun heq => by
            have := hmax.right i hi1Q c hc1Q heq
            omega
      · exact hval1 ▸ hval2 ▸ hQ.right.right i hi1Q hi2Q c hc1Q hc2Q

private theorem getElem_last_of_getLast? {α : Type*} {l : List α} {x : α}
    (h : l.getLast? = some x) : ∃ hc : l.length - 1 < l.length, l[l.length - 1]'hc = x := by
  cases l with
  | nil => simp at h
  | cons _ _ => exact ⟨by simp, by simpa [List.getLast?_eq_getElem?] using h⟩

private def maxRowIdx {β : Type*} [LinearOrder β] : List (List β) → Option (ℕ × β)
  | [] => none
  | r :: rest =>
    match r.getLast?, maxRowIdx rest with
    | none, m => m.map fun p => (p.fst + 1, p.snd)
    | some x, none => some (0, x)
    | some x, some (idx, y) => if y ≤ x then some (0, x) else some (idx + 1, y)

private structure MaxRowIdxSpec {β : Type*} [LinearOrder β] (Q : List (List β))
    (r : ℕ) (q : β) : Prop where
  eq_some : maxRowIdx Q = some (r, q)
  row_lt : r < Q.length
  last_eq : (Q[r]'row_lt).getLast? = some q
  le_max : ∀ row ∈ Q, ∀ x ∈ row, x ≤ q
  lt_above : ∀ (i : ℕ) (hi : i < r), ∀ x ∈ Q[i]'(lt_trans hi row_lt), x < q
  corner : ∀ h : r + 1 < Q.length, Q[r + 1].length < (Q[r]'row_lt).length

private theorem maxRowIdx_core {β : Type*} [LinearOrder β] (L : List (List β))
    (hall : ∀ row ∈ L, row ≠ [] ∧ row.Pairwise (· ≤ ·)) :
    match maxRowIdx L with
    | none => L = []
    | some (r, q) => ∃ hr : r < L.length, (L[r]'hr).getLast? = some q ∧
        (∀ row ∈ L, ∀ x ∈ row, x ≤ q) ∧
        (∀ (i : ℕ) (hi : i < r), ∀ x ∈ L[i]'(lt_trans hi hr), x < q) := by
  induction L with
  | nil => rfl
  | cons r0 rest ih =>
    obtain ⟨hr0_ne, hr0_pw⟩ := hall r0 List.mem_cons_self
    let x0 := r0.getLast hr0_ne
    have hx0_last : r0.getLast? = some x0 := List.getLast?_eq_some_getLast hr0_ne
    have hr0_le : ∀ x ∈ r0, x ≤ x0 := fun x hx => by
      rw [← List.dropLast_append_getLast hr0_ne] at hr0_pw hx
      exact (List.mem_append.mp hx).elim
        (fun h => (List.pairwise_append.mp hr0_pw).right.right x h x0 List.mem_cons_self)
        (fun h => le_of_eq (List.mem_singleton.mp h))
    have ih' := ih fun row hrow => hall row (List.mem_cons_of_mem _ hrow)
    unfold maxRowIdx
    rw [hx0_last]
    cases hmax : maxRowIdx rest with
    | none =>
      rw [hmax] at ih'
      subst ih'
      exact ⟨by simp, hx0_last, fun _ hrow x hx => hr0_le x (List.mem_singleton.mp hrow ▸ hx),
        fun _ hi => by omega⟩
    | some p =>
      rcases p with ⟨r', q'⟩
      rw [hmax] at ih'
      obtain ⟨hr', hlast', hle', hlt'⟩ := ih'
      dsimp only
      by_cases hqx : q' ≤ x0
      · rw [ite_eq_left hqx]
        exact ⟨by simp, hx0_last, fun row hrow x hx => (List.mem_cons.mp hrow).elim
          (fun h => hr0_le x (h ▸ hx)) fun h => (hle' row h x hx).trans hqx, fun _ hi => by omega⟩
      · have hxq : x0 < q' := lt_of_not_ge hqx
        rw [ite_eq_right hqx]
        refine ⟨Nat.succ_lt_succ hr', hlast', fun row hrow x hx => (List.mem_cons.mp hrow).elim
          (fun h => (hr0_le x (h ▸ hx)).trans (le_of_lt hxq)) (hle' row · x hx),
          fun i hi x hx => ?_⟩
        cases i with
        | zero => exact lt_of_le_of_lt (hr0_le x hx) hxq
        | succ i' => exact hlt' i' (Nat.lt_of_succ_lt_succ hi) x hx

private theorem maxRowIdx_spec {β : Type*} [LinearOrder β] (Q : List (List β))
    (hQ : ValidTab true Q) (hne : Q ≠ []) : ∃ r q, MaxRowIdxSpec Q r q := by
  have hcore := maxRowIdx_core Q fun row hrow =>
    ⟨List.ne_nil_of_length_pos (hQ.left.right _ (List.mem_map_of_mem hrow)), hQ.right.left row hrow⟩
  cases hmax : maxRowIdx Q with
  | none =>
    rw [hmax] at hcore
    exact absurd hcore hne
  | some p =>
    rcases p with ⟨r, q⟩
    rw [hmax] at hcore
    obtain ⟨hr, hlast, hle, hlt⟩ := hcore
    refine ⟨r, q, hmax, hr, hlast, hle, hlt, fun hr1 =>
      (eq_or_lt_of_le (validTab_row_len_ge hQ (Nat.le_succ r) hr1)).elim (fun heq => by
        obtain ⟨hc_r, hqr⟩ := getElem_last_of_getLast? hlast
        have hcol := hQ.right.right r hr hr1 _ hc_r (heq ▸ hc_r)
        rw [hqr] at hcol
        exact absurd hcol (not_lt_of_ge (hle _ (List.getElem_mem hr1) _ (List.getElem_mem _)))) id⟩

private theorem maxRowIdx_appendAtRow {β : Type*} [LinearOrder β] (r : ℕ) (q : β)
    (Q : List (List β)) (hQ : ValidTab true Q) (hr : r ≤ Q.length)
    (hsh : IsPartitionList ((appendAtRow r q Q).map List.length))
    (hmax : QMaxColLt Q q (Q.getD r []).length) :
    maxRowIdx (appendAtRow r q Q) = some (r, q) := by
  have hQ' := appendAtRow_validTab hQ hr hsh hmax
  obtain ⟨r', q', hm⟩ := maxRowIdx_spec (appendAtRow r q Q) hQ'
    (List.ne_nil_of_length_pos (by grind))
  have hr_lt' : r < (appendAtRow r q Q).length := by grind
  have hr_self : (appendAtRow r q Q)[r]'hr_lt' = Q.getD r [] ++ [q] := by
    rw [appendAtRow_getElem r q Q hr hr_lt', dite_eq_left rfl]
  have hq_mem : q ∈ (appendAtRow r q Q)[r]'hr_lt' := by simp [hr_self]
  have hq_eq : q' = q := le_antisymm
    ((mem_appendAtRow hr (List.getElem_mem hm.row_lt) (List.mem_of_getLast? hm.last_eq)).elim
      le_of_eq fun ⟨row', hrow', hq'_in⟩ => hmax.left row' hrow' q' hq'_in)
    (hm.le_max _ (List.getElem_mem hr_lt') q hq_mem)
  subst q'
  have hr_eq : r' = r := by
    rcases lt_trichotomy r' r with hlt1 | heq1 | hgt1
    · have hr'_eq : (appendAtRow r q Q)[r']'hm.row_lt = Q[r']'(by omega) := by
        rw [appendAtRow_getElem r q Q hr hm.row_lt, dite_eq_right (ne_of_lt hlt1)]
      obtain ⟨hc, hlast_val⟩ := getElem_last_of_getLast? (hr'_eq ▸ hm.last_eq)
      have := hmax.right r' (by omega) _ hc hlast_val
      have hle_sh := validTab_row_len_ge hQ' (le_of_lt hlt1) hr_lt'
      rw [hr'_eq, hr_self, List.length_append, List.length_singleton] at hle_sh
      omega
    · exact heq1
    · exact absurd (hm.lt_above r hgt1 q hq_mem) (lt_irrefl q)
  subst r'
  exact hm.eq_some

private def popCornerRow {α : Type*} (r : ℕ) (Q : List (List α)) : List (List α) :=
  if (Q.getD r []).length ≤ 1 then Q.dropLast else Q.set r (Q.getD r []).dropLast

private theorem popCornerRow_appendAtRow {β : Type*} (r : ℕ) (q : β) (Q : List (List β))
    (hpos : ∀ row ∈ Q, 1 ≤ row.length) (hr : r ≤ Q.length) :
    popCornerRow r (appendAtRow r q Q) = Q := by
  have hr_lt : r < (appendAtRow r q Q).length := by grind
  have hget : (appendAtRow r q Q).getD r [] = Q.getD r [] ++ [q] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr_lt, Option.getD_some,
      appendAtRow_getElem r q Q hr hr_lt, dite_eq_left rfl]
  unfold popCornerRow
  rw [hget, appendAtRow_eq_ite q hr]
  by_cases hlt : r < Q.length
  · simp [hlt, List.ne_nil_of_length_pos (hpos Q[r] (List.getElem_mem hlt))]
  · simp [hlt]

private theorem validTab_of_prefix_rows {β : Type*} [LinearOrder β] {Q Q' : List (List β)}
    (hQ : ValidTab true Q) (hsh : IsPartitionList (Q'.map List.length))
    (hlen : Q'.length ≤ Q.length)
    (hpre : ∀ (i : ℕ) (hi : i < Q'.length), Q'[i] <+: Q[i]'(lt_of_lt_of_le hi hlen)) :
    ValidTab true Q' := by
  refine ⟨hsh, fun row hrow => ?_, fun i hi1 hi2 c hc1 hc2 => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hrow
    exact (hQ.right.left _ (List.getElem_mem (lt_of_lt_of_le hi hlen))).sublist (hpre i hi).sublist
  · rw [(hpre i hi1).getElem hc1, (hpre (i + 1) hi2).getElem hc2]
    exact hQ.right.right i (lt_of_lt_of_le hi1 hlen) (lt_of_lt_of_le hi2 hlen) c
      (lt_of_lt_of_le hc1 (hpre i hi1).length_le) (lt_of_lt_of_le hc2 (hpre (i + 1) hi2).length_le)

private structure PopCornerRowSpec {β : Type*} [LinearOrder β] (r : ℕ) (q : β)
    (Q : List (List β)) (hr : r < Q.length) : Prop where
  valid : ValidTab true (popCornerRow r Q)
  append_eq : appendAtRow r q (popCornerRow r Q) = Q
  mem_sub : ∀ row ∈ popCornerRow r Q, ∀ x ∈ row, ∃ row' ∈ Q, x ∈ row'
  getElem_of_lt : ∀ (i : ℕ) (hi : i < r) (hi' : i < (popCornerRow r Q).length),
    (popCornerRow r Q)[i]'hi' = Q[i]'(lt_trans hi hr)

private theorem popCornerRow_spec {β : Type*} [LinearOrder β] (r : ℕ) (Q : List (List β))
    (hQ : ValidTab true Q) (hr : r < Q.length)
    (hcorn : ∀ h : r + 1 < Q.length, Q[r + 1].length < (Q[r]'hr).length)
    {q : β} (hlast : (Q[r]'hr).getLast? = some q) :
    PopCornerRowSpec r q Q hr := by
  have hr_ne : (Q[r]'hr) ≠ [] :=
    List.ne_nil_of_length_pos (hQ.left.right _ (List.mem_map_of_mem (List.getElem_mem hr)))
  have hsplit : (Q[r]'hr).dropLast ++ [q] = Q[r]'hr := by
    rw [List.getLast?_eq_some_getLast hr_ne] at hlast
    exact Option.some.inj hlast ▸ List.dropLast_append_getLast hr_ne
  by_cases hlen1 : (Q[r]'hr).length ≤ 1
  · have hpop : popCornerRow r Q = Q.dropLast := by simp [popCornerRow, hr, hlen1]
    have hr_end : r + 1 = Q.length := by_contra fun hne => by
      have := hcorn (by omega)
      have := hQ.left.right _ (List.mem_map_of_mem (List.getElem_mem (by omega : r + 1 < Q.length)))
      omega
    have hQne : Q ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hgl : Q.getLast hQne = [q] := by
      have hdl : (Q[r]'hr).dropLast = [] :=
        List.eq_nil_of_length_eq_zero (List.length_dropLast.trans (Nat.sub_eq_zero_of_le hlen1))
      rw [List.getLast_eq_getElem]
      simpa [show Q.length - 1 = r by omega, hdl] using hsplit.symm
    have hsh : IsPartitionList (Q.dropLast.map List.length) := by
      rw [List.map_dropLast]
      exact ⟨hQ.left.left.sublist (List.dropLast_prefix _).sublist,
        fun x hx => hQ.left.right x ((List.dropLast_prefix _).subset hx)⟩
    refine ⟨hpop ▸ validTab_of_prefix_rows hQ hsh (by simp) fun _ _ => by simp, ?_,
      fun row hrow x hx => ⟨row, (List.dropLast_prefix Q).subset (hpop ▸ hrow), hx⟩,
      fun _ _ _ => by simp [hpop]⟩
    rw [hpop, appendAtRow_eq_ite q (by grind), dite_eq_right (by grind),
      ← hgl, List.dropLast_append_getLast hQne]
  · have hpop : popCornerRow r Q = Q.set r (Q[r]'hr).dropLast := by simp [popCornerRow, hr, hlen1]
    have hpre : ∀ (i : ℕ) (hi : i < (Q.set r (Q[r]'hr).dropLast).length),
        (Q.set r (Q[r]'hr).dropLast)[i]'hi <+: Q[i]'(by simpa using hi) := fun i hi => by
      by_cases hir : i = r
      · subst hir
        simp [List.dropLast_prefix]
      · simp [List.getElem_set_ne (Ne.symm hir)]
    have hsh : IsPartitionList ((Q.set r (Q[r]'hr).dropLast).map List.length) := by
      rw [List.map_set, List.length_dropLast]
      refine ⟨List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_, fun x hx => ?_⟩
      · have hjQ : j < Q.length := by simpa using hj
        have := validTab_row_len_ge hQ (le_of_lt hij) hjQ
        simp only [List.getElem_set, List.getElem_map]
        split_ifs with h1 h2 h3
        · omega
        · subst j
          omega
        · subst i
          have := validTab_row_len_ge hQ (by omega : r + 1 ≤ j) hjQ
          have := hcorn (by omega)
          omega
        · exact this
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
        have hiQ : i < Q.length := by simpa using hi
        simp only [List.getElem_set, List.getElem_map]
        split_ifs
        · omega
        · exact hQ.left.right _ (List.mem_map_of_mem (List.getElem_mem hiQ))
    refine ⟨hpop ▸ validTab_of_prefix_rows hQ hsh (by simp) hpre, ?_, fun _ hrow x hx => ?_,
      fun i hi _ => by simp [hpop, List.getElem_set_ne (ne_of_gt hi)]⟩
    · rw [hpop, appendAtRow_eq_ite q (by simpa using le_of_lt hr), dite_eq_left (by simpa using hr),
        List.getElem_set_self, hsplit, List.set_set, List.set_getElem_self]
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (hpop ▸ hrow)
      exact ⟨Q[i]'(by simpa using hi), List.getElem_mem _, (hpre i hi).subset hx⟩

/-! ### 2. Biword ordering, forward/reverse RSK folds, and biword ↔ list-tableau bijection -/

/-- Lexicographic biword ordering (`≤` on second coordinate when `strict = true`, `<` when
`strict = false`). -/
@[expose] def biwordRel {α β : Type*} [LinearOrder α] [LinearOrder β] (strict : Bool)
    (x y : β × α) : Prop :=
  x.fst < y.fst ∨ (x.fst = y.fst ∧ rowRel strict x.snd y.snd)

/-- First coordinates are weakly increasing along `biwordRel`. -/
theorem biwordRel_fst_le {α β : Type*} [LinearOrder α] [LinearOrder β] {strict : Bool}
    {x y : β × α} (h : biwordRel strict x y) : x.fst ≤ y.fst :=
  h.elim le_of_lt fun h => le_of_eq h.left

private theorem biwordRel_trans {α β : Type*} [LinearOrder α] [LinearOrder β] {strict : Bool}
    {x y z : β × α} (h1 : biwordRel strict x y) (h2 : biwordRel strict y z) :
    biwordRel strict x z := by
  cases strict <;> simp only [biwordRel, rowRel, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢ <;>
    grind

/-- Two `biwordRel strict`-sorted lists with identical element multiplicities are equal. -/
theorem list_eq_of_pairwise_biwordRel_of_count_eq {α β : Type*} [LinearOrder α] [LinearOrder β]
    {strict : Bool} {l₁ l₂ : List (β × α)}
    (h₁ : l₁.Pairwise (biwordRel strict)) (h₂ : l₂.Pairwise (biwordRel strict))
    (hcnt : ∀ p : β × α, l₁.count p = l₂.count p) : l₁ = l₂ :=
  (List.perm_iff_count.mpr hcnt).eq_of_pairwise (fun _ _ _ _ h12 h21 => by
    cases strict <;> simp only [biwordRel, rowRel, Bool.false_eq_true, ↓reduceIte] at h12 h21 <;>
      grind) h₁ h₂

/-- Forward RSK insertion fold on a biword. -/
@[expose] def foldRsk {α β : Type*} [LinearOrder α] (strict : Bool) (bw : List (β × α)) :
    List (List α) × List (List β) :=
  bw.foldl (fun (acc : List (List α) × List (List β)) qp =>
    rskInsertStep strict acc.fst acc.snd qp.fst qp.snd) ([], [])

private def rskUninsertStep {α β : Type*} [LinearOrder α] [LinearOrder β] (strict : Bool)
    (P : List (List α)) (Q : List (List β)) :
    Option ((List (List α) × List (List β)) × (β × α)) :=
  match maxRowIdx Q with
  | none => none
  | some (r, q) =>
    match unbumpFromRow strict r P with
    | none => none
    | some (P₀, p) => some ((P₀, popCornerRow r Q), (q, p))

private def unfoldRskAux {α β : Type*} [LinearOrder α] [LinearOrder β] (strict : Bool) :
    ℕ → List (List α) → List (List β) → List (β × α)
  | 0, _, _ => []
  | k + 1, P, Q =>
    match rskUninsertStep strict P Q with
    | none => []
    | some ((P₀, Q₀), qp) => unfoldRskAux strict k P₀ Q₀ ++ [qp]

/-- Appending one pair to a biword performs one `rskInsertStep` in `foldRsk`. -/
theorem foldRsk_append_singleton {α β : Type*} [LinearOrder α] (strict : Bool)
    (bw : List (β × α)) (qp : β × α) :
    foldRsk strict (bw ++ [qp]) =
      rskInsertStep strict (foldRsk strict bw).fst (foldRsk strict bw).snd qp.fst qp.snd := by
  simp [foldRsk, List.foldl_append]

private theorem getElem_length_of_map_length_eq {α β : Type*} {Q : List (List β)}
    {P : List (List α)} (hsh : Q.map List.length = P.map List.length)
    {k : ℕ} (hkQ : k < Q.length) (hkP : k < P.length) :
    (Q[k]'hkQ).length = (P[k]'hkP).length := by
  simpa [List.getElem?_eq_getElem hkQ, List.getElem?_eq_getElem hkP] using
    congrArg (fun L => L[k]?) hsh

private theorem appendAtRow_map_length_eq_insertP {α β : Type*} [LinearOrder α] (strict : Bool)
    {P : List (List α)} {Q : List (List β)} (hP : ValidTab strict P)
    (hsh : Q.map List.length = P.map List.length) (q : β) (p : α) :
    (appendAtRow (insertPos strict P p).fst q Q).map List.length =
      (insertP strict P p).map List.length ∧
    (insertPos strict P p).snd = (Q.getD (insertPos strict P p).fst []).length := by
  have hlen_PQ : Q.length = P.length := by simpa using congrArg List.length hsh
  obtain ⟨_, hr_le, hr_lt, hr_eq, _⟩ := insertP_spec strict P p hP
  rw [appendAtRow_map_length _ q Q (by omega), getD_length_eq]
  split_ifs with hltQ
  · obtain ⟨hc_eq, hmap_eq⟩ := hr_lt (by omega)
    rw [hsh, getElem_length_of_map_length_eq hsh hltQ (by omega), hmap_eq, hc_eq]
    exact ⟨rfl, rfl⟩
  · obtain ⟨hc_eq, hmap_eq⟩ := hr_eq (by omega)
    rw [hsh, hmap_eq]
    exact ⟨rfl, hc_eq⟩

private theorem qMaxColLt_appendAtRow {α β : Type*} [LinearOrder α] [LinearOrder β] (strict : Bool)
    {P : List (List α)} {Q : List (List β)} {q q' : β} {p p' : α}
    (hP : ValidTab strict P) (hsh : Q.map List.length = P.map List.length)
    (hmaxQ : QMaxColLt Q q (Q.getD (insertPos strict P p).fst []).length)
    (hrel : biwordRel strict (q, p) (q', p')) :
    QMaxColLt (appendAtRow (insertPos strict P p).fst q Q) q'
      (insertPos strict (insertP strict P p) p').snd := by
  have hlen_PQ : Q.length = P.length := by simpa using congrArg List.length hsh
  obtain ⟨_, hr_le, _, _, _⟩ := insertP_spec strict P p hP
  have hcNew := (appendAtRow_map_length_eq_insertP strict hP hsh q p).right
  have hle_q : ∀ row ∈ appendAtRow (insertPos strict P p).fst q Q, ∀ x ∈ row, x ≤ q :=
    fun row hrow x hx => (mem_appendAtRow (by omega) hrow hx).elim le_of_eq fun ⟨r', hr', hx'⟩ =>
      hmaxQ.left r' hr' x hx'
  refine ⟨fun row hrow x hx => (hle_q row hrow x hx).trans (biwordRel_fst_le hrel),
    fun i hi c hc hval => ?_⟩
  rcases hrel with hq_lt | ⟨rfl, hp_rel⟩
  · exact absurd hq_lt (not_lt_of_ge (hval ▸ hle_q _ (List.getElem_mem hi) _ (List.getElem_mem hc)))
  · have hc_lt_c' := hcNew ▸ (insertPos_path_comparison strict P p p' hP hp_rel).right
    rcases appendAtRow_getElem_cases (by omega) hi hc with ⟨_, rfl, _⟩ | ⟨hiQ, hcQ, heq⟩
    · exact hc_lt_c'
    · exact lt_trans (hmaxQ.right i hiQ c hcQ (heq ▸ hval)) hc_lt_c'

/-- Named invariant package produced by `foldRsk_spec`. -/
structure FoldRskSpec {α β : Type*} [LinearOrder α] [LinearOrder β] (strict : Bool)
    (bw : List (β × α)) : Prop where
  /-- The `P`-tableau is a valid `strict`-tableau. -/
  validP : ValidTab strict (foldRsk strict bw).fst
  /-- The `Q`-tableau is a valid `true`-tableau. -/
  validQ : ValidTab true (foldRsk strict bw).snd
  /-- `P` and `Q` have identical row-length profiles. -/
  shape : (foldRsk strict bw).snd.map List.length = (foldRsk strict bw).fst.map List.length
  /-- Total box count equals `bw.length`. -/
  sumLen : ((foldRsk strict bw).fst.map List.length).sum = bw.length
  /-- Entry multiplicities of `P` match the second coordinates of `bw`. -/
  countP : ∀ a : α, ((foldRsk strict bw).fst.map (·.count a)).sum = (bw.map Prod.snd).count a
  /-- Entry multiplicities of `Q` match the first coordinates of `bw`. -/
  countQ : ∀ b : β, ((foldRsk strict bw).snd.map (·.count b)).sum = (bw.map Prod.fst).count b

private theorem foldRsk_spec_aux {α β : Type*} [LinearOrder α] [LinearOrder β] (strict : Bool)
    (bw : List (β × α)) (hbw : bw.Pairwise (biwordRel strict)) :
    FoldRskSpec strict bw ∧
    (∀ (q : β) (p : α), (∀ qp ∈ bw, biwordRel strict qp (q, p)) →
      QMaxColLt (foldRsk strict bw).snd q (insertPos strict (foldRsk strict bw).fst p).snd) ∧
    unfoldRskAux strict bw.length (foldRsk strict bw).fst (foldRsk strict bw).snd = bw := by
  induction bw using List.reverseRecOn with
  | nil =>
    exact ⟨⟨validTab_nil strict, validTab_nil true, rfl, rfl, fun _ => rfl, fun _ => rfl⟩,
      fun _ _ _ => ⟨fun _ h => by simp [foldRsk] at h, fun _ hi => by simp [foldRsk] at hi⟩, rfl⟩
  | append_singleton bw₀ qp ih =>
    rcases qp with ⟨q, p⟩
    have hbw_split := List.pairwise_append.mp hbw
    obtain ⟨hs, hqmax_ih, hunf_ih⟩ := ih hbw_split.left
    let P := (foldRsk strict bw₀).fst
    let Q := (foldRsk strict bw₀).snd
    have hlen_PQ : Q.length = P.length := by simpa using congrArg List.length hs.shape
    have hstep : foldRsk strict (bw₀ ++ [(q, p)]) =
        (insertP strict P p, appendAtRow (insertPos strict P p).fst q Q) := by
      rw [foldRsk_append_singleton, rskInsertStep_eq strict P Q hlen_PQ q p]
    obtain ⟨hP', hr_le, _, _, hcntP'⟩ := insertP_spec strict P p hs.validP
    obtain ⟨hsh', hcNew⟩ := appendAtRow_map_length_eq_insertP strict hs.validP hs.shape q p
    have hmaxQ : QMaxColLt Q q (Q.getD (insertPos strict P p).fst []).length :=
      hcNew ▸ hqmax_ih q p fun x hx => hbw_split.right.right x hx (q, p) List.mem_cons_self
    have hunstep : rskUninsertStep strict (insertP strict P p)
        (appendAtRow (insertPos strict P p).fst q Q) = some ((P, Q), (q, p)) := by
      simp only [rskUninsertStep,
        maxRowIdx_appendAtRow (insertPos strict P p).fst q Q hs.validQ (by omega)
          (hsh'.symm ▸ hP'.left) hmaxQ,
        unbumpFromRow_insertP strict P p hs.validP,
        popCornerRow_appendAtRow (insertPos strict P p).fst q Q
          (fun r hr => hs.validQ.left.right _ (List.mem_map_of_mem hr)) (by omega)]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> simp only [hstep]
    · exact hP'
    · exact appendAtRow_validTab hs.validQ (by omega) (hsh'.symm ▸ hP'.left) hmaxQ
    · exact hsh'
    · rw [insertP_sum_length strict P p, hs.sumLen, List.length_append, List.length_singleton]
    · intro a
      rw [hcntP' a, hs.countP a]
      simp [List.count_singleton, beq_iff_eq]
    · intro b
      rw [appendAtRow_count _ q Q (by omega) b, hs.countQ b]
      simp [List.count_singleton, beq_iff_eq]
    · exact fun _ _ hall' => qMaxColLt_appendAtRow strict hs.validP hs.shape hmaxQ
        (hall' (q, p) (List.mem_append_right _ List.mem_cons_self))
    · rw [List.length_append, List.length_singleton]
      simp only [unfoldRskAux, hunstep]
      exact congrArg (· ++ [(q, p)]) hunf_ih

/-- Full specification of `foldRsk` on any `biwordRel strict`-sorted biword. -/
theorem foldRsk_spec {α β : Type*} [LinearOrder α] [LinearOrder β] (strict : Bool)
    (bw : List (β × α)) (hbw : bw.Pairwise (biwordRel strict)) :
    FoldRskSpec strict bw :=
  (foldRsk_spec_aux strict bw hbw).left

private theorem popCornerRow_map_length_eq_unbump {α β : Type*} [LinearOrder α]
    {strict : Bool} {P P₀ : List (List α)} {Q : List (List β)} {r : ℕ} {p : α}
    (hP₀ : ValidTab strict P₀) (hsh : Q.map List.length = P.map List.length)
    (hrQ : r < Q.length) (hrP : r < P.length)
    (hins : insertP strict P₀ p = P) (hpos : insertPos strict P₀ p = (r, (P[r]'hrP).length - 1)) :
    (popCornerRow r Q).map List.length = P₀.map List.length := by
  obtain ⟨_, hr_le, hr_lt, hr_eq, _⟩ := insertP_spec strict P₀ p hP₀
  rw [hpos] at hr_le hr_lt hr_eq
  dsimp only at hr_le hr_lt hr_eq
  rw [hins] at hr_lt hr_eq
  have hrP_len := getElem_length_of_map_length_eq hsh hrQ hrP
  unfold popCornerRow
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrQ, Option.getD_some]
  by_cases hlt : r < P₀.length
  · obtain ⟨hc_eq, hmap_P⟩ := hr_lt hlt
    have := hP₀.left.right _ (List.mem_map_of_mem (List.getElem_mem hlt))
    rw [ite_eq_right (by omega), List.map_set, hsh, hmap_P, List.set_set, List.length_dropLast,
      hrP_len]
    have h := List.set_getElem_self (as := P₀.map List.length) (by simpa using hlt)
    simpa [← hc_eq] using h
  · obtain ⟨hc_eq, hmap_P⟩ := hr_eq (by omega)
    rw [ite_eq_left (by omega), List.map_dropLast, hsh, hmap_P]
    simp

private theorem rskUninsertStep_of_valid {α β : Type*} [LinearOrder α] [LinearOrder β]
    (strict : Bool) {N : ℕ} {P : List (List α)} {Q : List (List β)}
    (hP : ValidTab strict P) (hQ : ValidTab true Q)
    (hsh : Q.map List.length = P.map List.length) (hN : (P.map List.length).sum = N + 1) :
    ∃ r q P₀ p, MaxRowIdxSpec Q r q ∧ ∃ hrP : r < P.length,
      unbumpFromRow strict r P = some (P₀, p) ∧ ValidTab strict P₀ ∧
      insertP strict P₀ p = P ∧ insertPos strict P₀ p = (r, (P[r]'hrP).length - 1) ∧
      (∀ r₁ P₁ p₁, r ≤ r₁ → unbumpFromRow strict r₁ P₀ = some (P₁, p₁) → rowRel strict p₁ p) := by
  have hlen : Q.length = P.length := by simpa using congrArg List.length hsh
  have hQ_ne : Q ≠ [] := fun h0 => by
    have : P = [] := List.eq_nil_of_length_eq_zero (by simpa [h0] using hlen.symm)
    subst this
    simp at hN
  obtain ⟨r, q, hm⟩ := maxRowIdx_spec Q hQ hQ_ne
  have hrP : r < P.length := hlen ▸ hm.row_lt
  obtain ⟨P₀, p, h1, h2, h3, h4, h5⟩ := unbumpFromRow_spec strict r P hP hrP fun h => by
    have hlt := hm.corner (by omega)
    rwa [getElem_length_of_map_length_eq hsh (by omega) h,
      getElem_length_of_map_length_eq hsh hm.row_lt hrP] at hlt
  exact ⟨r, q, P₀, p, hm, hrP, h1, h2, h3, h4, h5⟩

private theorem unfoldRsk_pairwise_step {α β : Type*} [LinearOrder α] [LinearOrder β]
    {strict : Bool} {N : ℕ} {P₀ : List (List α)} {Q : List (List β)} {r : ℕ} {q : β} {p : α}
    (hP₀ : ValidTab strict P₀) (hm : MaxRowIdxSpec Q r q) (hpop : PopCornerRowSpec r q Q hm.row_lt)
    (hsh₀ : (popCornerRow r Q).map List.length = P₀.map List.length)
    (hN₀ : (P₀.map List.length).sum = N)
    (hbw₀_pw : (unfoldRskAux strict N P₀ (popCornerRow r Q)).Pairwise (biwordRel strict))
    (hrelP : ∀ (r₁ : ℕ) (P₁ : List (List α)) (p₁ : α),
      r ≤ r₁ → unbumpFromRow strict r₁ P₀ = some (P₁, p₁) → rowRel strict p₁ p) :
    (unfoldRskAux strict N P₀ (popCornerRow r Q) ++ [(q, p)]).Pairwise (biwordRel strict) := by
  let Q₀ := popCornerRow r Q
  rw [List.pairwise_append]
  refine ⟨hbw₀_pw, by simp, fun qp₁ hqp₁ qp₂ hqp₂ => ?_⟩
  rw [List.mem_singleton.mp hqp₂]
  cases N with
  | zero => simp [unfoldRskAux] at hqp₁
  | succ N' =>
    obtain ⟨r₁, q₁, P₁, p₁, hm₁, _, hubP₁, _, _, _, _⟩ :=
      rskUninsertStep_of_valid strict hP₀ hpop.valid hsh₀ hN₀
    have hbw₀_split : unfoldRskAux strict (N' + 1) P₀ Q₀ =
        unfoldRskAux strict N' P₁ (popCornerRow r₁ Q₀) ++ [(q₁, p₁)] := by
      simp [unfoldRskAux, rskUninsertStep, hm₁.eq_some, hubP₁, Q₀]
    have hrel_last : biwordRel strict (q₁, p₁) (q, p) := by
      have hq₁_mem : q₁ ∈ Q₀[r₁]'hm₁.row_lt := List.mem_of_getLast? hm₁.last_eq
      obtain ⟨row', hrow', hq₁_in⟩ := hpop.mem_sub _ (List.getElem_mem hm₁.row_lt) q₁ hq₁_mem
      rcases lt_or_eq_of_le (hm.le_max row' hrow' q₁ hq₁_in) with hlt | rfl
      · exact Or.inl hlt
      · refine Or.inr ⟨rfl, hrelP r₁ P₁ p₁ (by_contra fun hlt_r => ?_) hubP₁⟩
        have hr₁_lt : r₁ < r := not_le.mp hlt_r
        rw [hpop.getElem_of_lt r₁ hr₁_lt hm₁.row_lt] at hq₁_mem
        exact lt_irrefl q₁ (hm.lt_above r₁ hr₁_lt q₁ hq₁_mem)
    rw [hbw₀_split] at hqp₁ hbw₀_pw
    exact (List.mem_append.mp hqp₁).elim
      (fun h1 => biwordRel_trans
        ((List.pairwise_append.mp hbw₀_pw).right.right qp₁ h1 (q₁, p₁) List.mem_cons_self)
        hrel_last)
      (fun h2 => List.mem_singleton.mp h2 ▸ hrel_last)

private theorem unfoldRsk_spec {α β : Type*} [LinearOrder α] [LinearOrder β] (strict : Bool)
    (N : ℕ) (P : List (List α)) (Q : List (List β))
    (hP : ValidTab strict P) (hQ : ValidTab true Q)
    (hsh : Q.map List.length = P.map List.length) (hN : (P.map List.length).sum = N) :
    let bw := unfoldRskAux strict N P Q
    bw.length = N ∧ bw.Pairwise (biwordRel strict) ∧ foldRsk strict bw = (P, Q) := by
  induction N generalizing P Q with
  | zero =>
    obtain rfl : P = [] := by
      cases P with
      | nil => rfl
      | cons rP _ =>
        have := hP.left.right rP.length (by simp)
        simp only [List.map_cons, List.sum_cons] at hN
        omega
    obtain rfl : Q = [] := List.eq_nil_of_length_eq_zero (by simpa using congrArg List.length hsh)
    exact ⟨rfl, List.Pairwise.nil, rfl⟩
  | succ N ih =>
    obtain ⟨r, q, P₀, p, hm, hrP, hubP, hP₀_val, hinsP, hposP, hrelP⟩ :=
      rskUninsertStep_of_valid strict hP hQ hsh hN
    have hpop := popCornerRow_spec r Q hQ hm.row_lt hm.corner hm.last_eq
    let Q₀ := popCornerRow r Q
    have hsh₀ := popCornerRow_map_length_eq_unbump hP₀_val hsh hm.row_lt hrP hinsP hposP
    have hN₀ : (P₀.map List.length).sum = N := by
      have := insertP_sum_length strict P₀ p
      rw [hinsP, hN] at this
      omega
    obtain ⟨hbw₀_len, hbw₀_pw, hbw₀_fold⟩ := ih P₀ Q₀ hP₀_val hpop.valid hsh₀ hN₀
    have hunfold_eq : unfoldRskAux strict (N + 1) P Q =
        unfoldRskAux strict N P₀ Q₀ ++ [(q, p)] := by
      simp [unfoldRskAux, rskUninsertStep, hm.eq_some, hubP, Q₀]
    have hlen_Q₀P₀ : Q₀.length = P₀.length := by simpa using congrArg List.length hsh₀
    refine ⟨by simp [hunfold_eq, hbw₀_len],
      hunfold_eq.symm ▸ unfoldRsk_pairwise_step hP₀_val hm hpop hsh₀ hN₀ hbw₀_pw hrelP,
      by rw [hunfold_eq, foldRsk_append_singleton, hbw₀_fold,
        rskInsertStep_eq strict P₀ Q₀ hlen_Q₀P₀ q p, hinsP, hposP, hpop.append_eq]⟩

/-! ### 3. Sorted biword ↔ `FinSSYT` pair equivalences -/

/-- Two valid row lists whose row-length profile matches `lam.rowLens` build `lam`. -/
theorem rowsToYoungDiagram_eq {α : Type*} [LinearOrder α] {strict : Bool}
    {rows : List (List α)} (hv : ValidTab strict rows) {lam : YoungDiagram}
    (hsh : rows.map List.length = lam.rowLens) : rowsToYoungDiagram rows hv = lam :=
  ext_rowLen fun i => by
    rw [rowLen_eq_getD_rowLens, rowLen_eq_getD_rowLens, rowsToYoungDiagram_rowLens, hsh]

private theorem mkBiwordToSSYT_right_inv {strict : Bool} {m n N : ℕ}
    {f : YoungDiagram → YoungDiagram}
    (toSSYT : ∀ {lam : YoungDiagram} (rows : List (List (Fin n))),
      ValidTab strict rows → rows.map List.length = lam.rowLens → FinSSYT (f lam) n)
    {lam : { lam : YoungDiagram // lam.card = N }}
    {P : FinSSYT (f lam.val) n} {Q : FinSSYT lam.val m}
    {pRows pR : List (List (Fin n))} {qR : List (List (Fin m))}
    (hpR : ValidTab strict pR) (hqR : ValidTab true qR)
    (hc : (rowsToYoungDiagram pR hpR).card = N)
    (hshQ : qR.map List.length = (rowsToYoungDiagram pR hpR).rowLens)
    (hfold : (pR, qR) = (pRows, ssytToRows Q))
    (hlenP : pRows.map List.length = lam.val.rowLens)
    (hright : ∀ (hv : ValidTab strict pRows), toSSYT pRows hv hlenP = P) :
    (⟨⟨rowsToYoungDiagram pR hpR, hc⟩,
      (toSSYT pR hpR (rowsToYoungDiagram_rowLens pR hpR).symm,
       rowsToSSYT qR hqR hshQ)⟩ :
      Σ lam : { lam : YoungDiagram // lam.card = N },
        FinSSYT (f lam.val) n × FinSSYT lam.val m) = ⟨lam, (P, Q)⟩ := by
  cases hfold
  have hstep : ∀ {lam' : YoungDiagram} (hc' : lam'.card = N) (heq : lam' = lam.val)
      (hshP : pRows.map List.length = lam'.rowLens)
      (hshQ' : (ssytToRows Q).map List.length = lam'.rowLens),
      (⟨⟨lam', hc'⟩, (toSSYT pRows hpR hshP, rowsToSSYT (ssytToRows Q) hqR hshQ')⟩ :
        Σ lam : { lam : YoungDiagram // lam.card = N },
          FinSSYT (f lam.val) n × FinSSYT lam.val m) = ⟨lam, (P, Q)⟩ := by
    rintro _ _ rfl _ _
    exact Sigma.ext rfl (heq_of_eq (Prod.ext (hright hpR) (rowsToSSYT_ssytToRows Q)))
  exact hstep _ (rowsToYoungDiagram_eq hpR hlenP) _ _

private def mkBiwordToSSYTEquiv (strict : Bool) (m n N : ℕ) (f : YoungDiagram → YoungDiagram)
    (toSSYT : ∀ {lam : YoungDiagram} (rows : List (List (Fin n))),
      ValidTab strict rows → rows.map List.length = lam.rowLens → FinSSYT (f lam) n)
    (toRows : ∀ {lam : YoungDiagram}, FinSSYT (f lam) n → List (List (Fin n)))
    (toRows_valid : ∀ {lam : YoungDiagram} (T : FinSSYT (f lam) n), ValidTab strict (toRows T))
    (toRows_len : ∀ {lam : YoungDiagram} (T : FinSSYT (f lam) n),
      (toRows T).map List.length = lam.rowLens)
    (left_p : ∀ {lam : YoungDiagram} (rows : List (List (Fin n))) (hv : ValidTab strict rows)
      (hsh : rows.map List.length = lam.rowLens), toRows (toSSYT rows hv hsh) = rows)
    (right_p : ∀ {lam : YoungDiagram} (T : FinSSYT (f lam) n),
      toSSYT (toRows T) (toRows_valid T) (toRows_len T) = T) :
    { bw : List (Fin m × Fin n) // bw.length = N ∧ bw.Pairwise (biwordRel strict) } ≃
      Σ lam : { lam : YoungDiagram // lam.card = N },
        FinSSYT (f lam.val) n × FinSSYT lam.val m where
  toFun bw :=
    let h := foldRsk_spec strict bw.val bw.property.right
    ⟨⟨rowsToYoungDiagram (foldRsk strict bw.val).fst h.validP,
        (rowsToYoungDiagram_card _ _).trans (h.sumLen.trans bw.property.left)⟩,
      (toSSYT (foldRsk strict bw.val).fst h.validP (rowsToYoungDiagram_rowLens _ h.validP).symm,
       rowsToSSYT (foldRsk strict bw.val).snd h.validQ
         (h.shape.trans (rowsToYoungDiagram_rowLens _ h.validP).symm))⟩
  invFun := fun ⟨lam, (P, Q)⟩ =>
    let h := unfoldRsk_spec strict N (toRows P) (ssytToRows Q) (toRows_valid P)
      (ssytToRows_valid Q) (by rw [ssytToRows_map_length, toRows_len])
      (by rw [toRows_len, YoungDiagram.sum_rowLens_eq_card, lam.prop])
    ⟨unfoldRskAux strict N (toRows P) (ssytToRows Q), h.left, h.right.left⟩
  left_inv bw := Subtype.ext (by
    dsimp only
    rw [left_p, ssytToRows_rowsToSSYT]
    simpa [bw.property.left] using (foldRsk_spec_aux strict bw.val bw.property.right).right.right)
  right_inv := fun ⟨lam, (P, Q)⟩ =>
    mkBiwordToSSYT_right_inv toSSYT _ _ _ _
      (unfoldRsk_spec strict N (toRows P) (ssytToRows Q) (toRows_valid P) (ssytToRows_valid Q)
        (by rw [ssytToRows_map_length, toRows_len])
        (by rw [toRows_len, YoungDiagram.sum_rowLens_eq_card, lam.prop])).right.right
      (toRows_len P) (fun _ => right_p P)

/-- Bijection between `biwordRel true`-sorted biwords and same-shape `FinSSYT` pairs. -/
def biwordToSSYTEquiv (m n N : ℕ) :
    { bw : List (Fin m × Fin n) // bw.length = N ∧ bw.Pairwise (biwordRel true) } ≃
      Σ lam : { lam : YoungDiagram // lam.card = N }, FinSSYT lam.val n × FinSSYT lam.val m :=
  mkBiwordToSSYTEquiv true m n N id rowsToSSYT ssytToRows ssytToRows_valid ssytToRows_map_length
    ssytToRows_rowsToSSYT rowsToSSYT_ssytToRows

/-- Evaluation of `biwordToSSYTEquiv` in terms of `foldRsk true`. -/
theorem biwordToSSYTEquiv_apply (m n N : ℕ)
    (bw : { bw : List (Fin m × Fin n) // bw.length = N ∧ bw.Pairwise (biwordRel true) }) :
    let h := foldRsk_spec true bw.val bw.property.right
    biwordToSSYTEquiv m n N bw =
      ⟨⟨rowsToYoungDiagram (foldRsk true bw.val).fst h.validP,
          (rowsToYoungDiagram_card _ _).trans (h.sumLen.trans bw.property.left)⟩,
       (rowsToSSYT (foldRsk true bw.val).fst h.validP
          (rowsToYoungDiagram_rowLens _ h.validP).symm,
        rowsToSSYT (foldRsk true bw.val).snd h.validQ
          (h.shape.trans (rowsToYoungDiagram_rowLens _ h.validP).symm))⟩ := by
  rfl

/-- Bijection between `biwordRel false`-sorted biwords and conjugate-shape `FinSSYT` pairs. -/
def dualBiwordToSSYTEquiv (m n N : ℕ) :
    { bw : List (Fin m × Fin n) // bw.length = N ∧ bw.Pairwise (biwordRel false) } ≃
      Σ lam : { lam : YoungDiagram // lam.card = N },
        FinSSYT lam.val.transpose n × FinSSYT lam.val m :=
  mkBiwordToSSYTEquiv false m n N YoungDiagram.transpose rowsToConjSSYT conjSSYTToRows
    conjSSYTToRows_valid conjSSYTToRows_map_length conjSSYTToRows_rowsToConjSSYT
    rowsToConjSSYT_conjSSYTToRows

/-- Evaluation of `dualBiwordToSSYTEquiv` in terms of `foldRsk false`. -/
theorem dualBiwordToSSYTEquiv_apply (m n N : ℕ)
    (bw : { bw : List (Fin m × Fin n) // bw.length = N ∧ bw.Pairwise (biwordRel false) }) :
    let h := foldRsk_spec false bw.val bw.property.right
    dualBiwordToSSYTEquiv m n N bw =
      ⟨⟨rowsToYoungDiagram (foldRsk false bw.val).fst h.validP,
          (rowsToYoungDiagram_card _ _).trans (h.sumLen.trans bw.property.left)⟩,
       (rowsToConjSSYT (foldRsk false bw.val).fst h.validP
          (rowsToYoungDiagram_rowLens _ h.validP).symm,
        rowsToSSYT (foldRsk false bw.val).snd h.validQ
          (h.shape.trans (rowsToYoungDiagram_rowLens _ h.validP).symm))⟩ := by
  rfl

end Cslib.Combinatorics.RSK.Internal
