/-
Copyright (c) 2026 Christian Reitwiessner et al. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Nick L. Leppelmeier, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.UniformTC
public import CslibFrontier.Computability.Complexity.Classes.ContinuousTime.MaxUniformity.Builder
public import CslibFrontier.Computability.Complexity.Classes.ContinuousTime.MaxUniformity.Core
public import CslibFrontier.Computability.Complexity.Classes.ContinuousTime.MaxUniformity.EvalLow
import CslibFrontier.Computability.Circuit.Boolean.UniformAC0DNF
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Bit
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Tactic.EncLen

/-!
# Circuit semantics versus `MaxInstance` and `BoundedMaxInstance`

Relates `evalL`, `pValidCore`, `pAnyBadB`, and the output-bit predicates of `maxTC` to valid
`MaxInstance` and `BoundedMaxInstance` encodings and their rational parameter lists.
-/

public section

namespace Cslib.Complexity.ContinuousTime

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM

/-! ### Part 5c: Circuit semantics vs. `MaxInstance` and `BoundedMaxInstance` -/

private theorem xBit_eq_uBit_drop {N k : ℕ} (x : BitString N)
    (hx2k : xBit x (2 * k) = false) (j : ℕ) (hj : 2 * k ≤ j) (hjN : j < N) :
    xBit x j = uBit ((List.ofFn x).drop (2 * k + 1)) (j - 2 * k) := by
  by_cases hjk : j = 2 * k
  · subst hjk
    simp [uBit, hx2k]
  · simp [uBit, show j - 2 * k ≠ 0 by omega, List.getD_eq_getElem?_getD, List.getElem?_drop,
      show 2 * k + 1 + (j - 2 * k - 1) = j by omega, xBit, hjN]

private theorem pFirstFalse_unique {N a b : ℕ} (x : BitString N)
    (ha : pFirstFalse x a = true) (hb : pFirstFalse x b = true) : a = b := by
  simp only [pFirstFalse, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at ha hb
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Bool.noConfusion ((hb.2 a hlt).symm.trans ha.1.2)
  · exact Bool.noConfusion ((ha.2 b hgt).symm.trans hb.1.2)

private theorem pIsTerm_iff_isTerm1 {N k : ℕ} (x : BitString N) (h2k : 2 * k + 1 < N)
    (hff : pFirstFalse x (2 * k) = true) :
    let u := (List.ofFn x).drop (2 * k + 1)
    (∀ p ≤ 2 * k, pIsTerm x p = false) ∧
      (∀ p, 2 * k < p → p < N → (pIsTerm x p = true ↔ IsTerm1 u (p - 2 * k))) := by
  have hff' := hff
  simp only [pFirstFalse, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hff'
  rcases hff' with ⟨⟨_, hx2k⟩, hones⟩
  let u := (List.ofFn x).drop (2 * k + 1)
  have hx_uBit := xBit_eq_uBit_drop x hx2k
  refine ⟨fun p hp => ?_, fun p hp2k hpN => ?_⟩
  · simp only [pIsTerm, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_exists, not_and]
    by_cases hpN : p < N
    · right; intro q hq hsp
      simp only [pTermSpan, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hsp
      exact Bool.noConfusion ((hones q (by omega)).symm.trans hsp.1.1.2)
    · exact Or.inl hpN
  · simp only [pIsTerm, hpN, decide_true, Bool.true_and, decide_eq_true_eq, pTermSpan,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    constructor
    · rintro ⟨q, hqp, ⟨⟨⟨hqp', _, hpar⟩, hxq⟩, hxp⟩, hbtw⟩
      have hq2k : 2 * k ≤ q := by
        by_contra hlt; exact Bool.noConfusion ((hones q (by omega)).symm.trans hxq)
      refine ⟨by omega, by
        simp only [List.length_drop, List.length_ofFn]
        omega, by rwa [← hx_uBit p hp2k.le hpN], q - 2 * k,
        by omega, by rwa [← hx_uBit q hq2k (hqp.trans hpN)], fun r hr1 hr2 => ?_, by omega⟩
      simpa [hx_uBit (2 * k + r) (by omega) (by omega)] using hbtw (2 * k + r) (by omega) (by omega)
    · rintro ⟨_, _, hup, q', hq'p, huq', hbtw, hpar⟩
      refine ⟨2 * k + q', by omega, ⟨⟨⟨by omega, trivial, by omega⟩, ?_⟩, ?_⟩,
        fun r hr1 hr2 => ?_⟩
      · rwa [hx_uBit (2 * k + q') (by omega) (by omega), Nat.add_sub_cancel_left]
      · rwa [hx_uBit p hp2k.le hpN]
      · simpa [hx_uBit r (by omega) (hr1.trans hpN)] using hbtw (r - 2 * k) (by omega) (by omega)

private theorem pIsFrame_iff_frame1 {N k : ℕ} (x : BitString N) (h2k : 2 * k + 1 < N)
    (hff : pFirstFalse x (2 * k) = true) :
    let u := (List.ofFn x).drop (2 * k + 1)
    ∀ s p, pIsFrame x s p = true ↔
      2 * k + 1 ≤ s ∧ s < p ∧ p < N ∧
        (s - 2 * k = 1 ∨ IsTerm1 u (s - 2 * k - 1)) ∧ IsTerm1 u (p - 2 * k) ∧
        ∀ r', s - 2 * k ≤ r' → r' < p - 2 * k → ¬ IsTerm1 u r' := by
  obtain ⟨hlow, hshift⟩ := pIsTerm_iff_isTerm1 x h2k hff
  let u := (List.ofFn x).drop (2 * k + 1)
  dsimp only
  intro s p
  simp only [pIsFrame, pIsStart, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨_, hsp, hpN⟩, _, hstart⟩, htp⟩, hnone⟩
    have hst : 2 * k + 1 ≤ s ∧ (s - 2 * k = 1 ∨ IsTerm1 u (s - 2 * k - 1)) := by
      rcases hstart with hsff | hst
      · have := pFirstFalse_unique x hsff hff
        exact ⟨by omega, Or.inl (by omega)⟩
      · have hlt : 2 * k < s - 1 := by
          by_contra hle
          exact Bool.noConfusion ((hlow (s - 1) (by omega)).symm.trans hst)
        exact ⟨by omega, Or.inr (by
          simpa [u, show s - 2 * k - 1 = s - 1 - 2 * k by omega] using
            (hshift (s - 1) hlt (by omega)).mp hst)⟩
    refine ⟨hst.1, hsp, hpN, hst.2, (hshift p (by omega) hpN).mp htp, fun r' hr1 hr2 htr => ?_⟩
    exact Bool.noConfusion (((hshift (2 * k + r') (by omega) (by omega)).mpr
      (by simpa using htr)).symm.trans (hnone (2 * k + r') (by omega) (by omega)))
  · rintro ⟨hs2k, hsp, hpN, hstart, htp, hnone⟩
    have hs_start : pFirstFalse x (s - 1) = true ∨ pIsTerm x (s - 1) = true :=
      hstart.elim (fun h1 => Or.inl (by rw [show s - 1 = 2 * k by omega]; exact hff))
        fun ht => Or.inr (by
          have := ht.1
          exact (hshift (s - 1) (by omega) (by omega)).mpr
            (by simpa [show s - 1 - 2 * k = s - 2 * k - 1 by omega] using ht))
    refine ⟨⟨⟨⟨by omega, hsp, hpN⟩, ⟨by omega, hsp.trans hpN⟩, hs_start⟩,
      (hshift p (by omega) hpN).mpr htp⟩, fun r hsr hrp => ?_⟩
    exact Bool.eq_false_iff.mpr fun htr =>
      hnone (r - 2 * k) (by omega) (by omega) ((hshift r (by omega) (hrp.trans hpN)).mp htr)

private theorem isTerm1_encIntList_iff (entries : List ℤ) (hent : entries ≠ [])
    (hpos : ∀ z ∈ entries, 0 < z) :
    ∀ p, IsTerm1 (encIntList entries) p ↔
      ∃ t : Fin entries.length,
        p = ∑ j ∈ Finset.range (t.val + 1),
          (delimit (encIntBin (entries.getD j 0))).length := by
  induction entries with
  | nil => exact absurd rfl hent
  | cons z rest ih =>
    intro p
    rw [encIntList, encList_cons, isTerm1_delimit_append]
    cases rest with
    | nil =>
      have hno : ∀ q, ¬ IsTerm1 [] q := fun q h => by
        have := h.1; have := h.2.1; simp at *; omega
      simp [hno]
    | cons z2 rest2 =>
      have ih' := ih (List.cons_ne_nil _ _) (fun v hv => hpos v (List.mem_cons_of_mem _ hv))
      refine ⟨fun h => ?_, ?_⟩
      · rcases h with rfl | ⟨hlt, hr⟩
        · exact ⟨0, by simp⟩
        · obtain ⟨t, ht⟩ := (ih' _).mp hr
          refine ⟨t.succ, ?_⟩
          rw [Fin.val_succ, Finset.sum_range_succ']
          simp only [List.getD_cons_zero, List.getD_cons_succ]
          omega
      · rintro ⟨t, rfl⟩
        cases t using Fin.cases with
        | zero => exact Or.inl (by simp)
        | succ t =>
          have hdz : 0 < (delimit (encIntBin z)).length := by enc_len
          have hfirst : 0 < ∑ j ∈ Finset.range (t.val + 1),
              (delimit (encIntBin ((z2 :: rest2).getD j 0))).length :=
            Nat.lt_of_lt_of_le (by enc_len)
              (Finset.single_le_sum (f := fun j =>
                  (delimit (encIntBin ((z2 :: rest2).getD j 0))).length)
                (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.succ_pos _)))
          rw [Fin.val_succ, Finset.sum_range_succ']
          simp only [List.getD_cons_zero, List.getD_cons_succ]
          exact Or.inr ⟨by omega, (ih' _).mpr ⟨t, by rw [Nat.add_sub_cancel]⟩⟩

private def frameLen (z : ℤ) : ℕ := (delimit (encIntBin z)).length

private def start1 (entries : List ℤ) (t : ℕ) : ℕ :=
  ∑ j ∈ Finset.range t, frameLen (entries.getD j 0) + 1

private def end1 (entries : List ℤ) (t : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (t + 1), frameLen (entries.getD j 0)

private theorem frameLen_pos_val (z : ℤ) (hz : 0 < z) :
    frameLen z = 2 * (z.natAbs.size + 1) + 1 ∧ 5 ≤ frameLen z := by
  have h1 : 1 ≤ z.natAbs.size := Nat.size_pos.mpr (by omega)
  have hval : frameLen z = 2 * (z.natAbs.size + 1) + 1 := by
    rw [frameLen, length_delimit, length_encIntBin]
  exact ⟨hval, by rw [hval]; omega⟩

private theorem sum_frameLen_eq_length (entries : List ℤ) :
    ∑ j ∈ Finset.range entries.length, frameLen (entries.getD j 0) =
      (encIntList entries).length := by
  induction entries with
  | nil => rfl
  | cons z rest ih =>
    rw [List.length_cons, Finset.sum_range_succ', encIntList, encList_cons, List.length_append]
    have hfz : (delimit (encIntBin z)).length = frameLen z := rfl
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [hfz]
    simp only [encIntList] at ih
    omega

private theorem encIntList_length_pos (entries : List ℤ) (hent : entries ≠ []) :
    0 < (encIntList entries).length :=
  Nat.lt_of_lt_of_le (List.length_pos_of_ne_nil hent) (length_le_length_encList encIntBin entries)

private theorem start1_pos (entries : List ℤ) (t : ℕ) : 1 ≤ start1 entries t :=
  Nat.le_add_left _ _

private theorem end1_eq_start1_add (entries : List ℤ) (t : Fin entries.length) :
    end1 entries t.val = start1 entries t.val - 1 + frameLen entries[t.val] := by
  simp [end1, start1, Finset.sum_range_succ, List.getD_eq_getElem?_getD, t.isLt]

private theorem end1_le_length (entries : List ℤ) (t : Fin entries.length) :
    end1 entries t.val ≤ (encIntList entries).length := by
  rw [← sum_frameLen_eq_length entries]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_of_lt t.isLt))

private theorem end1_last (entries : List ℤ) (hent : entries ≠ []) :
    end1 entries (entries.length - 1) = (encIntList entries).length := by
  have hpos : 0 < entries.length := List.length_pos_of_ne_nil hent
  rw [← sum_frameLen_eq_length entries, end1, Nat.sub_add_cancel hpos]

private theorem end1_strictMono (entries : List ℤ) (hpos : ∀ z ∈ entries, 0 < z)
    {t₁ t₂ : ℕ} (ht : t₁ < t₂) (ht₂ : t₂ < entries.length) :
    end1 entries t₁ < end1 entries t₂ := by
  have hd : 0 < frameLen entries[t₂] := by
    have := (frameLen_pos_val _ (hpos _ (List.getElem_mem ht₂))).2
    omega
  have hle : end1 entries t₁ ≤ ∑ j ∈ Finset.range t₂, frameLen (entries.getD j 0) :=
    Finset.sum_le_sum_of_subset (Finset.range_mono ht)
  have he := end1_eq_start1_add entries ⟨t₂, ht₂⟩
  simp only [start1, Nat.add_sub_cancel] at he
  omega

private theorem end1_lt_iff (entries : List ℤ) (hpos : ∀ z ∈ entries, 0 < z)
    {u v : Fin entries.length} :
    end1 entries u.val < end1 entries v.val ↔ u.val < v.val := by
  refine ⟨fun hlt => ?_, fun hlt => end1_strictMono entries hpos hlt v.isLt⟩
  by_contra hge
  rcases eq_or_lt_of_le (Nat.le_of_not_lt hge) with heq | hgt
  · rw [heq] at hlt
    exact lt_irrefl _ hlt
  · exact (end1_strictMono entries hpos hgt u.isLt).not_gt hlt

private theorem start1_lt_end1 (entries : List ℤ) (hpos : ∀ z ∈ entries, 0 < z)
    (t : Fin entries.length) : start1 entries t.val < end1 entries t.val := by
  have := (frameLen_pos_val _ (hpos _ (List.getElem_mem t.isLt))).2
  have := end1_eq_start1_add entries t
  have := start1_pos entries t.val
  omega

private theorem isFrame1_encIntList_mp (entries : List ℤ) (hent : entries ≠ [])
    (hpos : ∀ z ∈ entries, 0 < z)
    (hit' : ∀ q, IsTerm1 (encIntList entries) q ↔
      ∃ t : Fin entries.length, q = end1 entries t.val)
    {s' p' : ℕ} (hs'lt : s' < p')
    (hs' : s' = 1 ∨ IsTerm1 (encIntList entries) (s' - 1))
    (hp' : IsTerm1 (encIntList entries) p')
    (hnone : ∀ r', s' ≤ r' → r' < p' → ¬ IsTerm1 (encIntList entries) r') :
    ∃ t : Fin entries.length, s' = start1 entries t.val ∧ p' = end1 entries t.val := by
  obtain ⟨t, rfl⟩ := (hit' p').mp hp'
  rcases hs' with rfl | hs'
  · have ht0 : t.val = 0 := by
      by_contra hne
      have h0len : 0 < entries.length := List.length_pos_of_ne_nil hent
      have hlt := end1_strictMono entries hpos (Nat.pos_of_ne_zero hne) t.isLt
      have h1 : 1 ≤ end1 entries 0 :=
        (start1_pos entries 0).trans (start1_lt_end1 entries hpos ⟨0, h0len⟩).le
      exact hnone (end1 entries 0) h1 hlt ((hit' _).mpr ⟨⟨0, h0len⟩, rfl⟩)
    exact ⟨t, by simp [start1, ht0], rfl⟩
  · obtain ⟨u, hu⟩ := (hit' (s' - 1)).mp hs'
    have hs1 : 1 ≤ s' := by
      have := hs'.1
      omega
    have hsu : s' = start1 entries (u.val + 1) := by
      simp only [start1, end1] at hu ⊢
      omega
    have hut : u.val < t.val := (end1_lt_iff entries hpos).mp (by omega)
    have hu1 : u.val + 1 = t.val := by
      by_contra hne
      have hlt := end1_strictMono entries hpos (show u.val + 1 < t.val by omega) t.isLt
      have hge := (start1_lt_end1 entries hpos ⟨u.val + 1, by omega⟩).le
      exact hnone _ (hsu ▸ hge) hlt ((hit' _).mpr ⟨⟨u.val + 1, by omega⟩, rfl⟩)
    exact ⟨t, by rw [hsu, hu1], rfl⟩

private theorem isFrame1_encIntList_iff (entries : List ℤ) (hent : entries ≠ [])
    (hpos : ∀ z ∈ entries, 0 < z) :
    ∀ s' p', s' < p' ∧ (s' = 1 ∨ IsTerm1 (encIntList entries) (s' - 1)) ∧
        IsTerm1 (encIntList entries) p' ∧
        (∀ r', s' ≤ r' → r' < p' → ¬ IsTerm1 (encIntList entries) r') ↔
      ∃ t : Fin entries.length, s' = start1 entries t.val ∧ p' = end1 entries t.val := by
  have hit' : ∀ q, IsTerm1 (encIntList entries) q ↔
      ∃ t : Fin entries.length, q = end1 entries t.val :=
    fun q => isTerm1_encIntList_iff entries hent hpos q
  intro s' p'
  refine ⟨fun ⟨hs'lt, hs', hp', hnone⟩ =>
      isFrame1_encIntList_mp entries hent hpos hit' hs'lt hs' hp' hnone, ?_⟩
  rintro ⟨t, rfl, rfl⟩
  refine ⟨start1_lt_end1 entries hpos t, ?_, (hit' _).mpr ⟨t, rfl⟩, fun r' hr1 hr2 htr => ?_⟩
  · cases hk : t.val with
    | zero => exact Or.inl (by simp [start1])
    | succ u =>
      exact Or.inr (by
        simp only [start1, Nat.add_sub_cancel]
        exact (hit' _).mpr ⟨⟨u, by omega⟩, rfl⟩)
  · obtain ⟨rIdx, rfl⟩ := (hit' r').mp htr
    have hrt : rIdx.val < t.val := (end1_lt_iff entries hpos).mp hr2
    have hle : end1 entries rIdx.val ≤ end1 entries (t.val - 1) :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    have : start1 entries t.val = end1 entries (t.val - 1) + 1 := by
      cases hk : t.val with
      | zero => omega
      | succ u => simp [start1, end1]
    omega

private theorem encList_map_getElem?_slice {β : Type} (enc : β ↪ List Bool) (f : ℤ → β)
    (entries : List ℤ) (t : Fin entries.length) (r : ℕ)
    (hr : r < (delimit (enc (f entries[t.val]))).length) :
    (encList enc (entries.map f))[(∑ j ∈ Finset.range t.val,
        (delimit (enc (f (entries.getD j 0)))).length) + r]? =
      some ((delimit (enc (f entries[t.val])))[r]'hr) := by
  induction entries with
  | nil => exact t.elim0
  | cons z rest ih =>
    cases t using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, Finset.range_zero, Finset.sum_empty, zero_add,
        List.getElem_cons_zero, List.map_cons, encList_cons] at hr ⊢
      rw [List.getElem?_append_left hr, List.getElem?_eq_getElem hr]
    | succ t =>
      have hstart : (∑ j ∈ Finset.range t.succ.val,
          (delimit (enc (f ((z :: rest).getD j 0)))).length) =
          (delimit (enc (f z))).length +
            ∑ j ∈ Finset.range t.val, (delimit (enc (f (rest.getD j 0)))).length := by
        simp only [Fin.val_succ, Finset.sum_range_succ', List.getD_cons_zero,
          List.getD_cons_succ]
        rw [Nat.add_comm]
      rw [hstart, Nat.add_assoc, List.map_cons, encList_cons,
        List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      simp only [Fin.val_succ, List.getElem_cons_succ] at hr ⊢
      exact ih t hr

private theorem encIntList_getElem?_slice (entries : List ℤ) (t : Fin entries.length)
    (r : ℕ) (hr : r < frameLen entries[t.val]) :
    (encIntList entries)[(start1 entries t.val - 1) + r]? =
      some ((delimit (encIntBin entries[t.val]))[r]'hr) := by
  have hst : start1 entries t.val - 1 =
      ∑ j ∈ Finset.range t.val, (delimit (encIntBin (id (entries.getD j 0)))).length := by
    simp [start1, frameLen]
  rw [hst, show encIntList entries = encList encIntBin (entries.map id) by simp [encIntList]]
  exact encList_map_getElem?_slice encIntBin id entries t r hr

private theorem length_ofFn_encProd_encUnary {α : Type} (enc : α ↪ List Bool)
    {N k : ℕ} (x : BitString N) (a : α) (hx : List.ofFn x = encProd encUnary enc (k, a)) :
    N = 2 * k + 1 + (enc a).length := by
  have h := congrArg List.length hx
  simpa [encProd_apply, length_delimit, encUnary_apply] using h

private theorem xBit_encProd_slice {N k : ℕ} (x : BitString N) (entries : List ℤ)
    (hx : List.ofFn x = encProd encUnary encIntList (k, entries))
    (t : Fin entries.length) (r : ℕ) (hr : r < frameLen entries[t.val]) :
    xBit x (2 * k + start1 entries t.val + r) = (delimit (encIntBin entries[t.val]))[r]'hr := by
  obtain ⟨_, _, _, hdrop⟩ :=
    (ofFn_eq_encProd_encUnary_encBits_iff x k (encIntList entries)).mp hx
  have hN := length_ofFn_encProd_encUnary encIntList x entries hx
  have hle := end1_le_length entries t
  have he := end1_eq_start1_add entries t
  have hs1 := start1_pos entries t.val
  have hidx : 2 * k + 1 + (start1 entries t.val - 1 + r) = 2 * k + start1 entries t.val + r := by
    omega
  have hlt : 2 * k + start1 entries t.val + r < N := by omega
  have hd := congrArg (fun l : List Bool => l[(start1 entries t.val - 1) + r]?) hdrop
  rw [List.getElem?_drop, hidx, List.getElem?_ofFn, dite_eq_left hlt,
    encIntList_getElem?_slice entries t r hr, Option.some.injEq] at hd
  rw [xBit, dite_eq_left hlt]
  exact hd.symm

private theorem xBit_of_encProd_encIntList {N k : ℕ} (x : BitString N) (entries : List ℤ)
    (hx : List.ofFn x = encProd encUnary encIntList (k, entries))
    (t : Fin entries.length) (htpos : 0 < entries[t.val]) :
    let s := 2 * k + start1 entries t.val
    let p := 2 * k + end1 entries t.val
    p - s = 2 * (entries[t.val].natAbs.size + 1) ∧
    xBit x (s + 1) = false ∧ xBit x (p - 1) = true ∧
    ∀ i (_hi : i < entries[t.val].natAbs.size),
      xBit x (s + 3 + 2 * i) = entries[t.val].natAbs.testBit i := by
  have he := end1_eq_start1_add entries t
  have hfl := (frameLen_pos_val _ htpos).1
  have hs1 := start1_pos entries t.val
  refine ⟨by omega, ?_, ?_, ?_⟩
  · have h1 := xBit_encProd_slice x entries hx t 1 (by omega)
    simp only [delimit_eq_ofFn_bits] at h1
    simpa [encIntBin_apply, show ¬ (entries[t.val] < 0) by omega,
      show 1 ≠ 2 * (entries[t.val].natAbs.bits.length + 1) by omega] using h1
  · have hnat : 0 < entries[t.val].natAbs := by omega
    have hs_pos : 0 < entries[t.val].natAbs.size := Nat.size_pos.mpr hnat
    have hidx : 2 * k + end1 entries t.val - 1 =
        2 * k + start1 entries t.val + (2 * entries[t.val].natAbs.size + 1) := by omega
    have hlast := xBit_encProd_slice x entries hx t (2 * entries[t.val].natAbs.size + 1) (by omega)
    rw [← hidx] at hlast
    simp only [delimit_eq_ofFn_bits, List.getElem_ofFn] at hlast
    have hlenb := length_encIntBin entries[t.val]
    simp only [hlenb,
      show 2 * entries[t.val].natAbs.size + 1 ≠ 2 * (entries[t.val].natAbs.size + 1) by omega,
      ↓reduceIte, show (2 * entries[t.val].natAbs.size + 1) % 2 ≠ 0 by omega,
      show (2 * entries[t.val].natAbs.size + 1) / 2 = entries[t.val].natAbs.size by omega] at hlast
    rw [hlast, encIntBin_apply]
    have hcons : (decide (entries[t.val] < 0) :: entries[t.val].natAbs.bits).getD
        entries[t.val].natAbs.size false =
        entries[t.val].natAbs.bits.getD (entries[t.val].natAbs.size - 1) false := by
      cases hs' : entries[t.val].natAbs.size with
      | zero => omega
      | succ m => simp
    rw [hcons, BinarySub.bits_getD, ← Nat.log2_eq_size_sub_one, Nat.testBit_log2 hnat.ne']
  · intro i hi
    have hb := xBit_encProd_slice x entries hx t (3 + 2 * i) (by omega)
    simp only [delimit_eq_ofFn_bits, List.getElem_ofFn, Fin.val_cast, length_encIntBin,
      show 3 + 2 * i ≠ 2 * (entries[t.val].natAbs.size + 1) by omega, ↓reduceIte,
      show (3 + 2 * i) % 2 ≠ 0 by omega, show (3 + 2 * i) / 2 = i + 1 by omega] at hb
    rw [encIntBin_apply, List.getD_cons_succ, BinarySub.bits_getD] at hb
    simpa [Nat.add_assoc] using hb

private theorem pFirstFalse_of_encProd {N k : ℕ} (x : BitString N) (w : List Bool)
    (hw : 0 < w.length) (hx : List.ofFn x = encProd encUnary encBits (k, w)) :
    2 * k + 1 < N ∧ pFirstFalse x (2 * k) = true ∧ pValidPrefix x = true ∧
      ∀ m, pFirstFalse x m = true ↔ m = 2 * k := by
  obtain ⟨h2k, hones, hzero, hdrop⟩ :=
    (ofFn_eq_encProd_encUnary_encBits_iff x k w).mp hx
  have hlen : 2 * k + 1 < N := by have := congrArg List.length hdrop; simp at this; omega
  have hff : pFirstFalse x (2 * k) = true := by
    simp only [pFirstFalse, h2k, decide_true, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq]
    refine ⟨by simp [xBit, h2k, hzero], fun r hr => ?_⟩
    simp [xBit, hr.trans h2k, hones ⟨r, hr.trans h2k⟩ hr]
  have hvp : pValidPrefix x = true := by
    simp only [pValidPrefix, decide_eq_true_eq]
    exact ⟨k, by omega, hlen, hff⟩
  refine ⟨hlen, hff, hvp,
    fun m => ⟨fun hm => pFirstFalse_unique x hm hff, fun h => h ▸ hff⟩⟩

private theorem pIsTerm_of_encProd_iff {N k : ℕ} (x : BitString N) (entries : List ℤ)
    (hent : entries ≠ []) (hpos : ∀ z ∈ entries, 0 < z)
    (hx : List.ofFn x = encProd encUnary encIntList (k, entries)) :
    ∀ j < N, pIsTerm x j = true ↔
      ∃ t : Fin entries.length, j = 2 * k + end1 entries t.val := by
  obtain ⟨h2k, hff, _, _⟩ :=
    pFirstFalse_of_encProd x (encIntList entries) (encIntList_length_pos entries hent) hx
  obtain ⟨_, _, _, hdrop⟩ :=
    (ofFn_eq_encProd_encUnary_encBits_iff x k (encIntList entries)).mp hx
  obtain ⟨hlow, hshift⟩ := pIsTerm_iff_isTerm1 x h2k hff
  intro j hjN
  by_cases hj : 2 * k < j
  · rw [hshift j hj hjN, ← hdrop, isTerm1_encIntList_iff entries hent hpos]
    exact ⟨fun ⟨t, ht⟩ => ⟨t, by simp only [end1, frameLen] at ht ⊢; omega⟩,
      fun ⟨t, hjt⟩ => ⟨t, by simp only [end1, frameLen, hjt, Nat.add_sub_cancel_left]⟩⟩
  · refine ⟨fun h => absurd h (by simp [hlow j (by omega)]), fun ⟨t, hjt⟩ => ?_⟩
    have := (frameLen_pos_val _ (hpos _ (List.getElem_mem t.isLt))).2
    have h0 : 0 < end1 entries t.val := by
      rw [end1, Finset.sum_range_succ, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem t.isLt, Option.getD_some]
      omega
    omega

private theorem start1_strictMono (entries : List ℤ) (hpos : ∀ z ∈ entries, 0 < z)
    {t₁ t₂ : ℕ} (ht : t₁ < t₂) (ht₂ : t₂ < entries.length) :
    start1 entries t₁ < start1 entries t₂ := by
  have h0 : 0 < frameLen (entries.getD t₁ 0) := by
    have hm : entries[t₁]'(ht.trans ht₂) ∈ entries := List.getElem_mem (ht.trans ht₂)
    have := (frameLen_pos_val _ (hpos _ hm)).2
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (ht.trans ht₂),
      Option.getD_some]
    omega
  have hle : ∑ j ∈ Finset.range (t₁ + 1), frameLen (entries.getD j 0) ≤
      ∑ j ∈ Finset.range t₂, frameLen (entries.getD j 0) :=
    Finset.sum_le_sum_of_subset (Finset.range_mono ht)
  simp only [start1, Finset.sum_range_succ] at hle ⊢
  omega

private theorem start1_inj (entries : List ℤ) (hpos : ∀ z ∈ entries, 0 < z)
    {t₁ t₂ : Fin entries.length} (heq : start1 entries t₁.val = start1 entries t₂.val) :
    t₁ = t₂ := by
  ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact absurd heq (start1_strictMono entries hpos hlt t₂.isLt).ne
  · exact absurd heq.symm (start1_strictMono entries hpos hlt t₁.isLt).ne

private theorem sum_pIsTerm_range {N k : ℕ} (x : BitString N) (entries : List ℤ)
    (hent : entries ≠ []) (hpos : ∀ z ∈ entries, 0 < z)
    (hx : List.ofFn x = encProd encUnary encIntList (k, entries))
    (m M : ℕ) (hm : m ≤ entries.length) (hM : M ≤ N)
    (hiff : ∀ u : Fin entries.length, 2 * k + end1 entries u.val < M ↔ u.val < m) :
    ∑ j ∈ Finset.range M, (pIsTerm x j).toNat = m := by
  have hit := pIsTerm_of_encProd_iff x entries hent hpos hx
  have hsum_eq : ∀ n, ∑ j ∈ Finset.range n, (pIsTerm x j).toNat =
      ((Finset.range n).filter fun j => pIsTerm x j = true).card := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Finset.range_add_one, Finset.filter_insert]
      cases hb : pIsTerm x n <;> simp
  rw [hsum_eq]
  have hset : (Finset.range M).filter (fun j => pIsTerm x j = true) =
      (Finset.range m).image (fun u => 2 * k + end1 entries u) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hjM, hjT⟩
      obtain ⟨u, rfl⟩ := (hit j (hjM.trans_le hM)).mp hjT
      exact ⟨u.val, (hiff u).mp hjM, rfl⟩
    · rintro ⟨u, hum, rfl⟩
      have hu : u < entries.length := hum.trans_le hm
      have hlt : 2 * k + end1 entries u < M := (hiff ⟨u, hu⟩).mpr hum
      exact ⟨hlt, (hit _ (hlt.trans_le hM)).mpr ⟨⟨u, hu⟩, rfl⟩⟩
  have hinj : Set.InjOn (fun u => 2 * k + end1 entries u) (Finset.range m) := by
    intro u₁ hu₁ u₂ hu₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hu₁ hu₂
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact absurd heq (Nat.add_lt_add_left
        (end1_strictMono entries hpos hlt (hu₂.trans_le hm)) (2 * k)).ne
    · exact absurd heq.symm (Nat.add_lt_add_left
        (end1_strictMono entries hpos hlt (hu₁.trans_le hm)) (2 * k)).ne
  rw [hset, Finset.card_image_of_injOn hinj, Finset.card_range]

private theorem end1_add_lt_of_encProd {N k : ℕ} (x : BitString N) (entries : List ℤ)
    (hx : List.ofFn x = encProd encUnary encIntList (k, entries)) (u : Fin entries.length) :
    2 * k + end1 entries u.val < N := by
  have hN := length_ofFn_encProd_encUnary encIntList x entries hx
  have := end1_le_length entries u
  omega

private theorem sum_pIsTerm_eq {N k : ℕ} (x : BitString N) (entries : List ℤ)
    (hent : entries ≠ []) (hpos : ∀ z ∈ entries, 0 < z)
    (hx : List.ofFn x = encProd encUnary encIntList (k, entries)) :
    (∑ j ∈ Finset.range N, (pIsTerm x j).toNat = entries.length) ∧
      ∀ t : Fin entries.length,
        ∑ j ∈ Finset.range (2 * k + end1 entries t.val), (pIsTerm x j).toNat = t.val := by
  have he_lt := end1_add_lt_of_encProd x entries hx
  refine ⟨sum_pIsTerm_range x entries hent hpos hx entries.length N le_rfl le_rfl
      (fun u => ⟨fun _ => u.isLt, fun _ => he_lt u⟩), fun t => ?_⟩
  exact sum_pIsTerm_range x entries hent hpos hx t.val (2 * k + end1 entries t.val) t.isLt.le
    (he_lt t).le fun u => by
      rw [Nat.add_lt_add_iff_left, end1_lt_iff entries hpos]

private theorem sum_pIsTerm_start1 {N k : ℕ} (x : BitString N) (entries : List ℤ)
    (hent : entries ≠ []) (hpos : ∀ z ∈ entries, 0 < z)
    (hx : List.ofFn x = encProd encUnary encIntList (k, entries)) (t : Fin entries.length) :
    ∑ j ∈ Finset.range (2 * k + start1 entries t.val), (pIsTerm x j).toNat = t.val := by
  have he_lt := end1_add_lt_of_encProd x entries hx t
  have hfl := (frameLen_pos_val _ (hpos _ (List.getElem_mem t.isLt))).2
  have he := end1_eq_start1_add entries t
  have hs1 := start1_pos entries t.val
  refine sum_pIsTerm_range x entries hent hpos hx t.val (2 * k + start1 entries t.val) t.isLt.le
    (by omega) fun u => ⟨fun hlt => ?_, fun hlt => ?_⟩
  · exact (end1_lt_iff entries hpos).mp (by omega)
  · have hle : end1 entries u.val ≤ start1 entries t.val - 1 :=
      Finset.sum_le_sum_of_subset (Finset.range_mono hlt)
    omega

private theorem pIsFrame_of_encProd_iff {N k : ℕ} (x : BitString N) (entries : List ℤ)
    (hent : entries ≠ []) (hpos : ∀ z ∈ entries, 0 < z)
    (hx : List.ofFn x = encProd encUnary encIntList (k, entries)) :
    ∀ s p, pIsFrame x s p = true ↔
      ∃ t : Fin entries.length,
        s = 2 * k + start1 entries t.val ∧ p = 2 * k + end1 entries t.val := by
  obtain ⟨h2k, hff, _, _⟩ :=
    pFirstFalse_of_encProd x (encIntList entries) (encIntList_length_pos entries hent) hx
  obtain ⟨_, _, _, hdrop⟩ :=
    (ofFn_eq_encProd_encUnary_encBits_iff x k (encIntList entries)).mp hx
  have he_le := end1_add_lt_of_encProd x entries hx
  intro s p
  rw [pIsFrame_iff_frame1 x h2k hff, ← hdrop]
  constructor
  · rintro ⟨hs2k, hsp, _, hs1, hp1, hnone⟩
    obtain ⟨t, ht1, ht2⟩ :=
      (isFrame1_encIntList_iff entries hent hpos (s - 2 * k) (p - 2 * k)).mp
      ⟨by omega, hs1, hp1, hnone⟩
    exact ⟨t, by omega, by omega⟩
  · rintro ⟨t, rfl, rfl⟩
    obtain ⟨hsp', hs1, hp1, hnone⟩ := (isFrame1_encIntList_iff entries hent hpos
      (start1 entries t.val) (end1 entries t.val)).mpr ⟨t, rfl, rfl⟩
    have hs1' := start1_pos entries t.val
    refine ⟨by omega, by omega, he_le t, by simpa using hs1, by simpa using hp1,
      by simpa using hnone⟩

private theorem pIsFrame_encProd_bounds {N k : ℕ} (x : BitString N) (entries : List ℤ)
    (hent : entries ≠ []) (hpos : ∀ z ∈ entries, 0 < z)
    (hx : List.ofFn x = encProd encUnary encIntList (k, entries)) (t : Fin entries.length) :
    let s := 2 * k + start1 entries t.val
    let p := 2 * k + end1 entries t.val
    pIsFrame x s p = true ∧ 1 ≤ s ∧ s < p ∧ p < N := by
  have hf := (pIsFrame_of_encProd_iff x entries hent hpos hx _ _).mpr ⟨t, rfl, rfl⟩
  have hf' := hf
  simp only [pIsFrame, Bool.and_eq_true, decide_eq_true_eq] at hf'
  exact ⟨hf, hf'.1.1.1⟩

private theorem lt_of_size_lt {a b : ℕ} (h : a.size < b.size) : a < b :=
  lt_of_not_ge fun hle => (Nat.size_le_size hle).not_gt h

private theorem pLenGe_of_encProd_iff {N k : ℕ} (x : BitString N) (entries : List ℤ)
    (hent : entries ≠ []) (hpos : ∀ z ∈ entries, 0 < z)
    (hx : List.ofFn x = encProd encUnary encIntList (k, entries)) (d : ℕ) :
    pLenGe x d = true ↔
      ∃ t : Fin entries.length, d ≤ 2 * (entries[t.val].natAbs.size + 1) := by
  have hpf := pIsFrame_of_encProd_iff x entries hent hpos hx
  simp only [pLenGe, pLenExists, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨d', _, hdd', _, s, _, _, _, hf⟩⟩
    obtain ⟨t, rfl, hp⟩ := (hpf s (s + d')).mp hf
    have hxb := xBit_of_encProd_encIntList x entries hx t (hpos _ (List.getElem_mem t.isLt))
    exact ⟨t, by omega⟩
  · rintro ⟨t, hdt⟩
    have hxb := xBit_of_encProd_encIntList x entries hx t (hpos _ (List.getElem_mem t.isLt))
    obtain ⟨hf, hs1, hsp, hpN⟩ := pIsFrame_encProd_bounds x entries hent hpos hx t
    let d' := 2 * k + end1 entries t.val - (2 * k + start1 entries t.val)
    have hadd : 2 * k + start1 entries t.val + d' = 2 * k + end1 entries t.val := by omega
    refine ⟨by omega, d', by omega, hdt.trans hxb.1.symm.le, by omega,
      2 * k + start1 entries t.val, by omega, hs1, by omega, hadd.symm ▸ hf⟩

private theorem pStrictMax_of_encProd_mp {N k : ℕ} (x : BitString N) (entries : List ℤ)
    (hent : entries ≠ []) (hpos : ∀ z ∈ entries, 0 < z)
    (hx : List.ofFn x = encProd encUnary encIntList (k, entries)) {s p : ℕ}
    (hsm : pStrictMax x s p = true) :
    ∃ t : Fin entries.length,
      s = 2 * k + start1 entries t.val ∧ p = 2 * k + end1 entries t.val ∧
      ∀ u : Fin entries.length, u ≠ t → entries[u.val] < entries[t.val] := by
  simp only [pStrictMax, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hsm
  rcases hsm with ⟨⟨⟨_, hf⟩, hnl⟩, hall⟩
  obtain ⟨t, rfl, rfl⟩ := (pIsFrame_of_encProd_iff x entries hent hpos hx s p).mp hf
  have hxt := xBit_of_encProd_encIntList x entries hx t (hpos _ (List.getElem_mem t.isLt))
  have hlen : ∀ u : Fin entries.length,
      entries[u.val].natAbs.size ≤ entries[t.val].natAbs.size := fun u => by
    by_contra hgt
    exact Bool.noConfusion (hnl.symm.trans ((pLenGe_of_encProd_iff x entries hent hpos hx
      (2 * k + end1 entries t.val - (2 * k + start1 entries t.val) + 1)).mpr ⟨u, by omega⟩))
  refine ⟨t, rfl, rfl, fun u hut => ?_⟩
  have hpu := hpos _ (List.getElem_mem u.isLt)
  have hpt := hpos _ (List.getElem_mem t.isLt)
  rcases Nat.lt_or_eq_of_le (hlen u) with hsz_lt | hsz_eq
  · have := lt_of_size_lt hsz_lt
    omega
  · have hxu := xBit_of_encProd_encIntList x entries hx u hpu
    obtain ⟨hfp0, _, hspu, hpuN⟩ := pIsFrame_encProd_bounds x entries hent hpos hx u
    simp only [pAllSameLenBeats, Bool.and_eq_true, decide_eq_true_eq] at hall
    have hb := hall.2 (2 * k + start1 entries u.val) (by omega)
    have hne_s : 2 * k + start1 entries u.val ≠ 2 * k + start1 entries t.val := fun heq =>
      hut (start1_inj entries hpos (by omega))
    simp only [pBeatsOrNotFrame, hne_s, show 2 * k + start1 entries u.val ≠ 0 by omega,
      decide_false, Bool.false_or,
      show 2 * k + start1 entries u.val +
        (2 * k + end1 entries t.val - (2 * k + start1 entries t.val)) =
        2 * k + end1 entries u.val by omega,
      hpuN, ↓reduceIte, hfp0, Bool.not_true, Bool.and_eq_true, decide_eq_true_eq,
      pSameLenBeats, pWinsAt, Bool.not_eq_true'] at hb
    rcases hb.2.2 with ⟨δ, hδ, h3δ, hpar, ⟨⟨_, hx1⟩, hx2⟩, hrest⟩
    have hlt_abs : entries[u.val].natAbs < entries[t.val].natAbs := by
      refine (Nat.lt_iff_exists_testBit _ _).mpr ⟨(δ - 3) / 2, by omega, ?_, ?_, fun j _ _ => ?_⟩
      · have hidx : 2 * k + start1 entries u.val + 3 + 2 * ((δ - 3) / 2) =
            2 * k + start1 entries u.val + δ := by omega
        exact (hxu.2.2.2 _ (by omega)).symm.trans (hidx ▸ hx1)
      · have hidx : 2 * k + start1 entries t.val + 3 + 2 * ((δ - 3) / 2) =
            2 * k + start1 entries t.val + δ := by omega
        exact (hxt.2.2.2 _ (by omega)).symm.trans (hidx ▸ hx2)
      · by_cases hj_sz : j < entries[t.val].natAbs.size
        · have hr' := hrest (3 + 2 * j) (by omega) (by omega) (by omega)
          rw [show 2 * k + start1 entries u.val + (3 + 2 * j) =
                2 * k + start1 entries u.val + 3 + 2 * j by omega,
            show 2 * k + start1 entries t.val + (3 + 2 * j) =
                2 * k + start1 entries t.val + 3 + 2 * j by omega] at hr'
          exact (hxu.2.2.2 j (by omega)).symm.trans (hr'.trans (hxt.2.2.2 j hj_sz))
        · rw [Nat.testBit_eq_false_of_lt (Nat.size_le.mp (by omega)),
            Nat.testBit_eq_false_of_lt (Nat.size_le.mp (by omega))]
    omega

private theorem pStrictMax_of_encProd_mpr {N k : ℕ} (x : BitString N) (entries : List ℤ)
    (hent : entries ≠ []) (hpos : ∀ z ∈ entries, 0 < z)
    (hx : List.ofFn x = encProd encUnary encIntList (k, entries)) (t : Fin entries.length)
    (hmax : ∀ u : Fin entries.length, u ≠ t → entries[u.val] < entries[t.val]) :
    pStrictMax x (2 * k + start1 entries t.val) (2 * k + end1 entries t.val) = true := by
  have hxt := xBit_of_encProd_encIntList x entries hx t (hpos _ (List.getElem_mem t.isLt))
  obtain ⟨hpf, hs1, hsp, hpN⟩ := pIsFrame_encProd_bounds x entries hent hpos hx t
  have hsz_le : ∀ u : Fin entries.length,
      entries[u.val].natAbs.size ≤ entries[t.val].natAbs.size := fun u => by
    by_cases hut : u = t
    · exact hut ▸ le_rfl
    · have := hmax u hut
      have := hpos _ (List.getElem_mem u.isLt)
      have := hpos _ (List.getElem_mem t.isLt)
      exact Nat.size_le_size (by omega)
  have hnl :
      pLenGe x (2 * k + end1 entries t.val - (2 * k + start1 entries t.val) + 1) = false :=
    Bool.eq_false_iff.mpr fun hle => by
      obtain ⟨u, hu⟩ := (pLenGe_of_encProd_iff x entries hent hpos hx _).mp hle
      have := hsz_le u
      omega
  simp only [pStrictMax, hs1, hsp, hpN, and_self, decide_true, Bool.true_and, hpf, hnl,
    Bool.not_false, pAllSameLenBeats, decide_eq_true_eq]
  intro s' hs'N
  simp only [pBeatsOrNotFrame, hs'N, hs1, hsp, hpN, and_self, decide_true, Bool.true_and,
    Bool.or_eq_true]
  by_cases hseq : s' = 2 * k + start1 entries t.val
  · simp [hseq]
  by_cases hs0 : s' = 0
  · simp [hs0]
  right
  split_ifs with hlt
  · rw [Bool.or_eq_true]
    by_cases hfr : pIsFrame x s'
        (s' + (2 * k + end1 entries t.val - (2 * k + start1 entries t.val))) = true
    · right
      obtain ⟨u, rfl, hp'⟩ := (pIsFrame_of_encProd_iff x entries hent hpos hx _ _).mp hfr
      have hut : u ≠ t := fun h => hseq (congrArg (fun x => 2 * k + start1 entries x.val) h)
      have hxu := xBit_of_encProd_encIntList x entries hx u (hpos _ (List.getElem_mem u.isLt))
      have hsz_eq : entries[u.val].natAbs.size = entries[t.val].natAbs.size := by omega
      have := hpos _ (List.getElem_mem u.isLt)
      have := hpos _ (List.getElem_mem t.isLt)
      obtain ⟨i, hi, ha_f, hb_t, hrest⟩ := (Nat.lt_iff_exists_testBit _ _).mp
        (by have := hmax u hut; omega : entries[u.val].natAbs < entries[t.val].natAbs)
      simp only [pSameLenBeats, pWinsAt, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      refine ⟨⟨hs'N, hs1, hsp, hpN, hseq, hlt⟩, 3 + 2 * i, by omega, by omega, by omega,
        ⟨⟨⟨⟨hs'N, hs1, hsp, hpN, by omega, by omega, by omega, hlt⟩,
          by simpa [← Nat.add_assoc, hxu.2.2.2 i (by omega)] using ha_f⟩,
          by simpa [← Nat.add_assoc, hxt.2.2.2 i hi] using hb_t⟩,
          fun δ' hd1 hd2 hp' => ?_⟩⟩
      let j := (δ' - 3) / 2
      simpa [show δ' = 3 + 2 * j by omega, ← Nat.add_assoc, hxu.2.2.2 j (by omega),
        hxt.2.2.2 j (by omega)] using hrest j (by omega) (by omega)
    · exact Or.inl (by simp [hfr])
  · simp

private theorem not_pBadFrame_of_pAnyBad_false {N s p : ℕ} {x : BitString N}
    (hnobad : pAnyBad x = false) (hs : s < N) (hp : p < N) (hbf : pBadFrame x s p = true) :
    False := by
  have hbad : pAnyBad x = true := by
    rw [pAnyBad, decide_eq_true_eq]
    simp only [pBadAtS, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨s, hs, hs, p, hp, hbf⟩
  exact Bool.noConfusion (hnobad.symm.trans hbad)

private theorem pValidCore_parse_good {N k : ℕ} (x : BitString N) (h2k : 2 * k + 1 < N)
    (hff : pFirstFalse x (2 * k) = true) (hnobad : pAnyBad x = false)
    (hux : ∀ j, 2 * k ≤ j → j < N →
      xBit x j = uBit ((List.ofFn x).drop (2 * k + 1)) (j - 2 * k)) :
    let u := (List.ofFn x).drop (2 * k + 1)
    ∀ s' p', s' ≤ p' → (s' = 1 ∨ IsTerm1 u (s' - 1)) → IsTerm1 u p' →
      (∀ r', s' ≤ r' → r' < p' → ¬ IsTerm1 u r') →
      s' + 4 ≤ p' ∧ uBit u (s' + 1) = false ∧ uBit u (p' - 1) = true := by
  obtain ⟨_, hshift⟩ := pIsTerm_iff_isTerm1 x h2k hff
  intro u s' p' hs'p' hs' hp' hnone
  have hu_len : u.length = N - (2 * k + 1) := by simp [u]
  have hs1 : 1 ≤ s' := hs'.elim (fun h => h ▸ le_rfl) fun h => by have := h.1; omega
  have hp_len : p' ≤ u.length := hp'.2.1
  have hne : s' ≠ p' := by
    intro hsp_eq; subst hsp_eq
    have hst : pIsStart x (2 * k + s') = true := by
      simp only [pIsStart, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      refine ⟨⟨by omega, by omega⟩, hs'.elim
        (fun h => Or.inl (by rw [show 2 * k + s' - 1 = 2 * k by omega]; exact hff))
        fun h => Or.inr (by
          have := h.1
          have hsub : 2 * k + s' - 1 - 2 * k = s' - 1 := by omega
          exact (hshift (2 * k + s' - 1) (by omega) (by omega)).mpr (hsub ▸ h))⟩
    have hpt : pIsTerm x (2 * k + s') = true :=
      (hshift (2 * k + s') (by omega) (by omega)).mpr (by simpa using hp')
    have hltN : 2 * k + s' < N := by omega
    exact not_pBadFrame_of_pAnyBad_false hnobad (by omega) hltN
      (by simp [pBadFrame, show 1 ≤ 2 * k + s' by omega, hltN, hst, hpt])
  have hfr := (pIsFrame_iff_frame1 x h2k hff (2 * k + s') (2 * k + p')).mpr
    ⟨by omega, by omega, by omega, by simpa using hs', by simpa using hp',
      fun r' hr1 hr2 => hnone r' (by simpa using hr1) (by simpa using hr2)⟩
  have hnb : pGoodData x (2 * k + s') (2 * k + p') = true := by
    by_contra hng
    exact not_pBadFrame_of_pAnyBad_false (s := 2 * k + s') (p := 2 * k + p')
      hnobad (by omega) (by omega) (by
        rw [pBadFrame, ite_eq_right (by omega)]
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
        exact ⟨⟨⟨by omega, by omega, by omega⟩, hfr⟩, Bool.eq_false_iff.mpr hng⟩)
  simp only [pGoodData, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hnb
  refine ⟨by omega, ?_, ?_⟩
  · simpa [show 2 * k + s' + 1 - 2 * k = s' + 1 by omega] using
      (hux (2 * k + s' + 1) (by omega) (by omega)).symm.trans hnb.1.2
  · simpa [show 2 * k + p' - 1 - 2 * k = p' - 1 by omega] using
      (hux (2 * k + p' - 1) (by omega) (by omega)).symm.trans hnb.2

private theorem pValidCore_parse {N k : ℕ} (x : BitString N) (h2k : 2 * k + 1 < N)
    (hff : pFirstFalse x (2 * k) = true) (hterm_end : pIsTerm x (N - 1) = true)
    (hnobad : pAnyBad x = false) :
    ∃ entries : List ℤ, entries ≠ [] ∧ (∀ z ∈ entries, 0 < z) ∧
      List.ofFn x = encProd encUnary encIntList (k, entries) := by
  let u := (List.ofFn x).drop (2 * k + 1)
  have hff' := hff
  simp only [pFirstFalse, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hff'
  have hx_eq : List.ofFn x = encProd encUnary encBits (k, u) :=
    (ofFn_eq_encProd_encUnary_encBits_iff x k u).mpr
      ⟨by omega, fun r hr => by simpa [xBit, r.isLt] using hff'.2 r.val hr,
       by simpa [xBit, show 2 * k < N by omega] using hff'.1.2, rfl⟩
  have hend : IsTerm1 u u.length := by
    simpa [u, show N - 1 - 2 * k = N - (2 * k + 1) by omega] using
      ((pIsTerm_iff_isTerm1 x h2k hff).2 (N - 1) (by omega) (by omega)).mp hterm_end
  obtain ⟨entries, hent, hpos, hu_eq⟩ := parse_encIntList_of_isTerm1 u.length u rfl
    (List.ne_nil_of_length_pos (by simp [u]; omega)) hend
    (pValidCore_parse_good x h2k hff hnobad (xBit_eq_uBit_drop x hff'.1.2))
  exact ⟨entries, hent, hpos, by simpa [encProd_apply, hu_eq] using hx_eq⟩

/-- Soundness of the core circuit validity predicate `pValidCore`: any accepted bit-string
decodes to a valid `encProd encUnary encMaxInstance (k, a)` query. -/
private theorem pValidCore_mp {N : ℕ} (x : BitString N) (hv : pValidCore x = true) :
    ∃ (a : MaxInstance) (k : ℕ), List.ofFn x = encProd encUnary encMaxInstance (k, a) := by
  simp only [pValidCore, pValidPrefix, pTwoOrMore, pAnyBad, pUniqueMax, pStrictMaxAtS,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hv
  rcases hv with
    ⟨⟨⟨⟨⟨k, _, h2k, hff⟩, _, hterm_end⟩, j0, hj0, hterm_j0⟩, hnobad⟩, _, _, _, _, _, hsm⟩
  obtain ⟨entries, hent, hpos, hx_int⟩ := pValidCore_parse x h2k hff hterm_end hnobad
  obtain ⟨t0, ht0⟩ := (pIsTerm_of_encProd_iff x entries hent hpos hx_int j0 (by omega)).mp hterm_j0
  have he_len := end1_last entries hent
  have hN_eq := length_ofFn_encProd_encUnary encIntList x entries hx_int
  have h2len : 2 ≤ entries.length := by
    have hpos_len : 0 < entries.length := List.length_pos_of_ne_nil hent
    have hlt_idx : t0.val < entries.length - 1 :=
      (end1_lt_iff entries hpos (u := t0) (v := ⟨entries.length - 1, by omega⟩)).mp
        (show end1 entries t0.val < end1 entries (entries.length - 1) by omega)
    omega
  obtain ⟨tmax, _, _, hstrict⟩ := pStrictMax_of_encProd_mp x entries hent hpos hx_int hsm
  exact ⟨⟨entries, h2len, fun i => hpos _ (List.getElem_mem i.isLt), tmax, hstrict⟩, k, hx_int⟩

private theorem pAnyBad_eq_false_of_encProd {N k : ℕ} (x : BitString N) (entries : List ℤ)
    (hent : entries ≠ []) (hpos : ∀ z ∈ entries, 0 < z)
    (hx : List.ofFn x = encProd encUnary encIntList (k, entries)) :
    pAnyBad x = false := by
  have hit := pIsTerm_of_encProd_iff x entries hent hpos hx
  have hpf := pIsFrame_of_encProd_iff x entries hent hpos hx
  obtain ⟨_, _, _, hff_eq⟩ :=
    pFirstFalse_of_encProd x (encIntList entries) (encIntList_length_pos entries hent) hx
  have hN := length_ofFn_encProd_encUnary encIntList x entries hx
  rw [Bool.eq_false_iff]
  intro hbad
  simp only [pAnyBad, pBadAtS, Bool.and_eq_true, decide_eq_true_eq] at hbad
  rcases hbad with ⟨s, hsN, _, p, _, hbf⟩
  by_cases hsp : s = p
  · subst hsp
    simp only [pBadFrame, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hbf
    rcases hbf with ⟨⟨⟨hs1, _⟩, hstart⟩, hterm⟩
    simp only [pIsTerm, pTermSpan, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at hterm
    rcases hterm with ⟨_, _, _, ⟨⟨_, hxs⟩, _⟩⟩
    simp only [pIsStart, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hstart
    have ht_idx : ∃ t : Fin entries.length, s = 2 * k + start1 entries t.val := by
      rcases hstart.2 with hff_s | htm_s
      · have := (hff_eq (s - 1)).mp hff_s
        exact ⟨⟨0, List.length_pos_of_ne_nil hent⟩, by simp [start1]; omega⟩
      · obtain ⟨u, hu⟩ := (hit (s - 1) (by omega)).mp htm_s
        have hu1 : u.val + 1 < entries.length := by
          by_contra hge
          have : end1 entries u.val = (encIntList entries).length :=
            (show u.val = entries.length - 1 by omega) ▸ end1_last entries hent
          omega
        exact ⟨⟨u.val + 1, hu1⟩, by simp only [start1, end1] at hu ⊢; omega⟩
    obtain ⟨t, ht⟩ := ht_idx
    have hfl := (frameLen_pos_val _ (hpos _ (List.getElem_mem t.isLt))).2
    have hxb := xBit_encProd_slice x entries hx t 0 (by omega)
    rw [← ht] at hxb
    simp only [delimit_eq_ofFn_bits, List.getElem_ofFn] at hxb
    have hne0 : 0 ≠ 2 * (encIntBin entries[t.val]).length := by
      rw [length_encIntBin]
      omega
    simp only [hne0, ↓reduceIte] at hxb
    exact Bool.noConfusion (hxs.symm.trans hxb)
  · simp only [pBadFrame, hsp, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at hbf
    rcases hbf with ⟨⟨hs1, hfr⟩, hng⟩
    obtain ⟨t, rfl, rfl⟩ := (hpf s p).mp hfr
    have hxb := xBit_of_encProd_encIntList x entries hx t (hpos _ (List.getElem_mem t.isLt))
    have hsp' : 1 ≤ entries[t.val].natAbs.size :=
      Nat.size_pos.mpr (by have := hpos _ (List.getElem_mem t.isLt); omega)
    have hgd :
        pGoodData x (2 * k + start1 entries t.val) (2 * k + end1 entries t.val) = true := by
      simp only [pGoodData, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      exact ⟨⟨⟨hs1.1, by omega, hs1.2.2, by omega⟩, hxb.2.1⟩, hxb.2.2.1⟩
    exact Bool.noConfusion (hng.symm.trans hgd)

private theorem MaxInstance.entries_ne_nil (a : MaxInstance) : a.entries ≠ [] :=
  List.ne_nil_of_length_pos (by have := a.two_le_length; omega)

private theorem MaxInstance.entries_pos (a : MaxInstance) : ∀ z ∈ a.entries, 0 < z :=
  fun _ hz => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
    exact a.pos ⟨i, hi⟩

private theorem MaxInstance.length_le_encIntList (a : MaxInstance) :
    a.entries.length ≤ (encIntList a.entries).length :=
  length_le_length_encList encIntBin a.entries

/-- Completeness of `pValidCore`: every valid `encProd encUnary encMaxInstance (k, a)` query is
accepted by `pValidCore`. -/
private theorem pValidCore_mpr {N : ℕ} (x : BitString N) (a : MaxInstance) (k : ℕ)
    (hx : List.ofFn x = encProd encUnary encMaxInstance (k, a)) :
    pValidCore x = true := by
  change List.ofFn x = encProd encUnary encIntList (k, a.entries) at hx
  have h2 := a.two_le_length
  have hent := a.entries_ne_nil
  have hpos := a.entries_pos
  obtain ⟨h2k, _, hvp, _⟩ :=
    pFirstFalse_of_encProd x (encIntList a.entries) (encIntList_length_pos a.entries hent) hx
  have hN_eq := length_ofFn_encProd_encUnary encIntList x a.entries hx
  have hit := pIsTerm_of_encProd_iff x a.entries hent hpos hx
  have he_len := end1_last a.entries hent
  have hterm_end : pIsTerm x (N - 1) = true := (hit (N - 1) (by omega)).mpr
    ⟨⟨a.entries.length - 1, by omega⟩, by dsimp only; omega⟩
  have h2m : pTwoOrMore x = true := by
    have hm := end1_strictMono a.entries hpos (show 0 < a.entries.length - 1 by omega) (by omega)
    simp only [pTwoOrMore, decide_eq_true_eq]
    exact ⟨2 * k + end1 a.entries 0, by omega, (hit _ (by omega)).mpr ⟨⟨0, by omega⟩, rfl⟩⟩
  have hnobad : pAnyBad x = false := pAnyBad_eq_false_of_encProd x a.entries hent hpos hx
  have huniq : pUniqueMax x = true := by
    have hsm := pStrictMax_of_encProd_mpr x a.entries hent hpos hx a.maxIdx a.strict_max
    obtain ⟨_, hs1, hsp, hpN⟩ := pIsFrame_encProd_bounds x a.entries hent hpos hx a.maxIdx
    simp only [pUniqueMax, pStrictMaxAtS, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨2 * k + start1 a.entries a.maxIdx.val, by omega, ⟨hs1, by omega⟩,
      2 * k + end1 a.entries a.maxIdx.val, hpN, hsm⟩
  simp [pValidCore, hvp, show 0 < N by omega, hterm_end, h2m, hnobad, huniq]

private theorem pLeB_eq_size_iff (B : ℕ) {N k : ℕ} (x : BitString N) (a : MaxInstance)
    (hx : List.ofFn x = encProd encUnary encIntList (k, a.entries)) (t : Fin a.entries.length)
    (hs1 : 1 ≤ 2 * k + start1 a.entries t.val)
    (hsp : 2 * k + start1 a.entries t.val < 2 * k + end1 a.entries t.val)
    (hpN : 2 * k + end1 a.entries t.val < N) (heq : a.entries[t.val].natAbs.size = B.size) :
    pLeB B x (2 * k + start1 a.entries t.val) (2 * k + end1 a.entries t.val) = true ↔
      a.entries[t.val] ≤ (B : ℤ) := by
  have hxb := xBit_of_encProd_encIntList x a.entries hx t (a.pos t)
  have heq2 : 2 * (a.entries[t.val].natAbs.size + 1) = 2 * (B.size + 1) := by omega
  have heqb : pEqB B x (2 * k + start1 a.entries t.val) (2 * k + end1 a.entries t.val) = true ↔
      a.entries[t.val].natAbs = B := by
    simp only [pEqB, hs1, hsp, hpN, hxb.1, heq2, and_self, decide_true, Bool.true_and,
      decide_eq_true_eq]
    refine ⟨fun h => Nat.eq_of_testBit_eq fun j => ?_,
      fun h j hj => by simp [hxb.2.2.2 j (by omega), h]⟩
    by_cases hjB : j < B.size
    · simpa [← Nat.add_assoc, hxb.2.2.2 j (by omega)] using h j hjB
    · rw [Nat.testBit_eq_false_of_lt (Nat.size_le.mp (by omega)),
        Nat.testBit_eq_false_of_lt (Nat.size_le.mp (by omega))]
  have hltb : (∃ d < B.size, pLtBAt B x (2 * k + start1 a.entries t.val)
      (2 * k + end1 a.entries t.val) d = true) ↔ a.entries[t.val].natAbs < B := by
    rw [Nat.lt_iff_exists_testBit]
    simp only [pLtBAt, hs1, hsp, hpN, hxb.1, heq2, true_and, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_true_eq]
    refine ⟨fun ⟨d, hd, ⟨⟨⟨_, hdb⟩, hfd⟩, hrest⟩⟩ => ⟨d, hd, ?_, hdb, fun j _ hdj => ?_⟩,
        fun ⟨d, hd, hfd, hdb, hrest⟩ => ⟨d, hd, ⟨⟨⟨hd, hdb⟩, ?_⟩, fun j hj1 hj2 => ?_⟩⟩⟩
    · simpa [← Nat.add_assoc, hxb.2.2.2 d (by omega)] using hfd
    · by_cases hjB : j < B.size
      · simpa [show d + (j - d) = j by omega, ← Nat.add_assoc,
          hxb.2.2.2 j (by omega)] using hrest (j - d) (by omega) (by omega)
      · rw [Nat.testBit_eq_false_of_lt (Nat.size_le.mp (by omega)),
          Nat.testBit_eq_false_of_lt (Nat.size_le.mp (by omega))]
    · simpa [← Nat.add_assoc, hxb.2.2.2 d (by omega)] using hfd
    · simpa [← Nat.add_assoc, hxb.2.2.2 (d + j) (by omega)] using
        hrest (d + j) (by omega) (by omega)
  have hres : pLeB B x (2 * k + start1 a.entries t.val)
      (2 * k + end1 a.entries t.val) = true ↔ a.entries[t.val].natAbs ≤ B := by
    simp only [pLeB, hs1, hsp, hpN, hxb.1, heq2, and_self, decide_true, Bool.true_and,
      show ¬ 2 * (B.size + 1) < 2 * (B.size + 1) by omega, decide_false, Bool.false_or,
      Bool.or_eq_true, decide_eq_true_eq, heqb, hltb]
    exact le_iff_eq_or_lt.symm
  rw [hres]
  have hpt : 0 < a.entries[t.val] := a.pos t
  omega

private theorem pLeB_of_encProd_iff (B : ℕ) {N k : ℕ} (x : BitString N) (a : MaxInstance)
    (hx : List.ofFn x = encProd encUnary encMaxInstance (k, a)) (t : Fin a.entries.length) :
    pLeB B x (2 * k + start1 a.entries t.val) (2 * k + end1 a.entries t.val) = true ↔
      a.entries[t.val] ≤ (B : ℤ) := by
  change List.ofFn x = encProd encUnary encIntList (k, a.entries) at hx
  obtain ⟨_, hs1, hsp, hpN⟩ :=
    pIsFrame_encProd_bounds x a.entries a.entries_ne_nil a.entries_pos hx t
  have hxb := xBit_of_encProd_encIntList x a.entries hx t (a.pos t)
  have hpt : 0 < a.entries[t.val] := a.pos t
  rcases lt_trichotomy a.entries[t.val].natAbs.size B.size with hlt | heq | hgt
  · have := lt_of_size_lt hlt
    have hlhs :
        pLeB B x (2 * k + start1 a.entries t.val) (2 * k + end1 a.entries t.val) = true := by
      simp only [pLeB, hs1, hsp, hpN, hxb.1,
        show 2 * (a.entries[t.val].natAbs.size + 1) < 2 * (B.size + 1) by omega,
        and_self, decide_true, Bool.true_and, Bool.true_or]
    exact ⟨fun _ => by omega, fun _ => hlhs⟩
  · exact pLeB_eq_size_iff B x a hx t hs1 hsp hpN heq
  · have := lt_of_size_lt hgt
    have hfalse :
        pLeB B x (2 * k + start1 a.entries t.val) (2 * k + end1 a.entries t.val) = false := by
      simp only [pLeB, hs1, hsp, hpN, hxb.1, and_self, decide_true, Bool.true_and,
        decide_eq_false
          (show ¬ 2 * (a.entries[t.val].natAbs.size + 1) < 2 * (B.size + 1) by omega),
        decide_eq_false
          (show ¬ 2 * (a.entries[t.val].natAbs.size + 1) = 2 * (B.size + 1) by omega),
        Bool.false_and, Bool.or_self]
    exact ⟨fun h => absurd (hfalse.symm.trans h) Bool.noConfusion, fun _ => by omega⟩

/-- Characterization of `pAnyBadB B x = false` as `∀ i, a.entries[i] ≤ B`. -/
private theorem pAnyBadB_of_encProd_iff (B : ℕ) {N k : ℕ} (x : BitString N) (a : MaxInstance)
    (hx : List.ofFn x = encProd encUnary encMaxInstance (k, a)) :
    (!pAnyBadB B x) = true ↔ ∀ i : Fin a.entries.length, a.entries[i] ≤ B := by
  have hx' : List.ofFn x = encProd encUnary encIntList (k, a.entries) := hx
  have hpf := pIsFrame_of_encProd_iff x a.entries a.entries_ne_nil a.entries_pos hx'
  rw [Bool.not_eq_true', Bool.eq_false_iff]
  constructor
  · intro hnobad i
    by_contra hgt
    obtain ⟨hfr, hs1, hsp, hpN⟩ :=
      pIsFrame_encProd_bounds x a.entries a.entries_ne_nil a.entries_pos hx' i
    have hle := Bool.eq_false_iff.mpr fun h => hgt ((pLeB_of_encProd_iff B x a hx i).mp h)
    refine hnobad ?_
    simp only [pAnyBadB, pBadBAtS, pBadFrameB, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq]
    exact ⟨_, by omega, by omega, _, hpN, ⟨⟨hs1, hsp, hpN⟩, hfr⟩, hle⟩
  · intro hle hbad
    simp only [pAnyBadB, pBadBAtS, pBadFrameB, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at hbad
    rcases hbad with ⟨s, _, _, p, _, ⟨⟨_, hfr⟩, hnot⟩⟩
    obtain ⟨i, rfl, rfl⟩ := (hpf s p).mp hfr
    exact Bool.noConfusion (hnot.symm.trans ((pLeB_of_encProd_iff B x a hx i).mpr (hle i)))

private theorem exists_pFirstFalse_iff {N k : ℕ} (x : BitString N) (a : MaxInstance)
    (hx : List.ofFn x = encProd encUnary encIntList (k, a.entries)) (Q : ℕ → Prop) :
    (∃ j < N, 2 * j + 1 < N ∧ pFirstFalse x (2 * j) = true ∧ Q j) ↔ Q k := by
  obtain ⟨h2k, _, _, hff_eq⟩ := pFirstFalse_of_encProd x (encIntList a.entries)
    (encIntList_length_pos a.entries a.entries_ne_nil) hx
  refine ⟨fun ⟨j, _, _, hff, hQ⟩ => ?_, fun hQ => ⟨k, by omega, h2k, (hff_eq (2 * k)).mpr rfl, hQ⟩⟩
  have hjk : j = k := by
    have := (hff_eq (2 * j)).mp hff
    omega
  exact hjk ▸ hQ

private theorem evalL21_unbounded_iff {N : ℕ} (x : BitString N) {pay : Bool}
    {P : MaxInstance → ℕ → Prop}
    (hpay : ∀ (a : MaxInstance) (k : ℕ),
      List.ofFn x = encBitQuery encMaxInstance (k, a) → (pay = true ↔ P a k)) :
    (pValidCore x && pay) = true ↔
      ∃ (a : MaxInstance) (k : ℕ), List.ofFn x = encBitQuery encMaxInstance (k, a) ∧ P a k := by
  rw [Bool.and_eq_true]
  exact ⟨fun ⟨hv, hp⟩ => let ⟨a, k, hx⟩ := pValidCore_mp x hv; ⟨a, k, hx, (hpay a k hx).mp hp⟩,
    fun ⟨a, k, hx, hP⟩ => ⟨pValidCore_mpr x a k hx, (hpay a k hx).mpr hP⟩⟩

private theorem evalL21_bounded_iff (B : ℕ) {N : ℕ} (x : BitString N) {pay : Bool}
    {P : MaxInstance → ℕ → Prop}
    (hpay : ∀ (a : MaxInstance) (k : ℕ),
      List.ofFn x = encBitQuery encMaxInstance (k, a) → (pay = true ↔ P a k)) :
    ((pValidCore x && !pAnyBadB B x) && pay) = true ↔
      ∃ (a : BoundedMaxInstance B) (k : ℕ),
        List.ofFn x = encBitQuery (encBoundedMaxInstance B) (k, a) ∧ P a.toMaxInstance k := by
  simp only [Bool.and_eq_true]
  exact ⟨fun ⟨⟨hv, hb⟩, hp⟩ =>
      let ⟨a, k, hx⟩ := pValidCore_mp x hv
      ⟨⟨a, (pAnyBadB_of_encProd_iff B x a hx).mp hb⟩, k, hx, (hpay a k hx).mp hp⟩,
    fun ⟨a, k, hx, hP⟩ =>
      ⟨⟨pValidCore_mpr x a.toMaxInstance k hx,
        (pAnyBadB_of_encProd_iff B x a.toMaxInstance hx).mpr a.le_bound⟩,
       (hpay a.toMaxInstance k hx).mpr hP⟩⟩

private theorem shape_eval_aux {N : ℕ} (x : BitString N) (a : MaxInstance) (k : ℕ)
    (hx : List.ofFn x = encProd encUnary encMaxInstance (k, a)) :
    decide (∃ j < N, pShapeQ x j = true) = true ↔ k < a.entries.length := by
  have hsum := (sum_pIsTerm_eq x a.entries a.entries_ne_nil a.entries_pos hx).1
  have hN := length_ofFn_encProd_encUnary encIntList x a.entries hx
  have hl := a.length_le_encIntList
  simp only [decide_eq_true_eq, pShapeQ, pCountGe, Bool.and_eq_true, and_assoc]
  rw [exists_pFirstFalse_iff x a hx]
  omega

/-- Semantic evaluation of `evalL .shape 21 N x 0 0 0 0`. -/
theorem shape_eval {N : ℕ} (x : BitString N) :
    evalL .shape 21 N x 0 0 0 0 = true ↔
      ∃ (a : MaxInstance) (k : ℕ),
        List.ofFn x = encBitQuery encMaxInstance (k, a) ∧ k < a.entries.length := by
  simp only [evalL, MaxTCQuery.bound?, ↓reduceIte]
  exact evalL21_unbounded_iff x (shape_eval_aux x)

/-- Semantic evaluation of `evalL (.shapeB B) 21 N x 0 0 0 0`. -/
theorem shapeB_eval (B : ℕ) {N : ℕ} (x : BitString N) :
    evalL (.shapeB B) 21 N x 0 0 0 0 = true ↔
      ∃ (a : BoundedMaxInstance B) (k : ℕ),
        List.ofFn x = encBitQuery (encBoundedMaxInstance B) (k, a) ∧ k < a.entries.length := by
  simp only [evalL, MaxTCQuery.bound?, ↓reduceIte]
  exact evalL21_bounded_iff B x (shape_eval_aux x)

private theorem delimit_encRat_two_three_length (isThree : Bool) :
    (delimit (encRat (if isThree then 3 else 2))).length = 17 := by
  cases isThree
  · change (delimit (encRat 2)).length = 17
    rw [delimit_encRat_two]
    rfl
  · change (delimit (encRat 3)).length = 17
    rw [delimit_encRat_three]
    rfl

private theorem encRat_two_three_len {q : ℚ} (hq : q = 2 ∨ q = 3) : (encRat q).length = 8 := by
  rcases hq with rfl | rfl
  · have hlen := congrArg List.length delimit_encRat_two
    enc_len at hlen
  · have hlen := congrArg List.length delimit_encRat_three
    enc_len at hlen

/-- Exact bit-length of `encRatList (List.ofFn (maxIndicatorParams a))`. -/
theorem encRatList_indicator_length (a : MaxInstance) :
    (encRatList (List.ofFn (maxIndicatorParams a))).length = 17 * a.entries.length := by
  have hlen := length_encList_of_forall encRat (List.ofFn (maxIndicatorParams a))
    (k := 8) fun q hq => by
    simp only [List.mem_ofFn, maxIndicatorParams] at hq
    obtain ⟨i, rfl⟩ := hq
    apply encRat_two_three_len
    by_cases h : i = a.maxIdx <;> simp [h]
  simpa [encRatList, Nat.mul_comm] using hlen

private theorem delimit_encRat_bit (isThree : Bool) (r : ℕ) (hr : r < 17) :
    (delimit (encRat (if isThree then 3 else 2)))[r]'(by
        rw [delimit_encRat_two_three_length]
        exact hr) =
      (if r = 7 then isThree else decide (delimit2BitNat r = 1)) := by
  let tbl : List Bool :=
    [true, true, true, false, true, true, true, isThree,
     true, true, true, true, true, false, true, true, false]
  have hdel : delimit (encRat (if isThree then 3 else 2)) = tbl := by
    cases isThree
    · exact delimit_encRat_two
    · exact delimit_encRat_three
  have ht : ∀ i : Fin 17, tbl[i.val] =
      (if i.val = 7 then isThree else decide (delimit2BitNat i.val = 1)) := fun i => by
    cases isThree <;> fin_cases i <;> rfl
  have hd := congrArg (fun l : List Bool => l[r]?) hdel
  rw [List.getElem?_eq_getElem (hdel ▸ hr), List.getElem?_eq_getElem (by simpa [tbl] using hr),
    Option.some.injEq] at hd
  exact hd.trans (ht ⟨r, hr⟩)

private theorem encRatList_indicator_getElem?_iff (a : MaxInstance) (k : ℕ) :
    (encRatList (List.ofFn (maxIndicatorParams a)))[k]? = some true ↔
      k / 17 < a.entries.length ∧
        if k % 17 = 7 then k / 17 = a.maxIdx.val else delimit2BitNat (k % 17) = 1 := by
  have hget := getElem?_encList_of_forall encRat (List.ofFn (maxIndicatorParams a)) (k := 8)
    (fun q hq => by
      simp only [List.mem_ofFn, maxIndicatorParams] at hq
      obtain ⟨i, rfl⟩ := hq
      apply encRat_two_three_len
      by_cases h : i = a.maxIdx <;> simp [h]) k
  simp only [show 2 * 8 + 1 = 17 by omega] at hget
  rw [hget]
  by_cases hlt : k / 17 < a.entries.length
  · rw [List.getElem?_ofFn, dite_eq_left (by simpa using hlt), Option.bind_some]
    have hr : k % 17 < 17 := Nat.mod_lt _ (by omega)
    let is3 := decide ((⟨k / 17, hlt⟩ : Fin a.entries.length) = a.maxIdx)
    have hq : maxIndicatorParams a ⟨k / 17, hlt⟩ = if is3 then 3 else 2 := by
      simp [maxIndicatorParams, is3]
    rw [hq, List.getElem?_eq_getElem ((delimit_encRat_two_three_length is3).symm ▸ hr),
      Option.some.injEq, delimit_encRat_bit is3 _ hr]
    split_ifs with h7
    · simp [is3, Fin.ext_iff, hlt]
    · simp only [decide_eq_true_eq, hlt, true_and]
  · simp [hlt]

private theorem indicatorMaxHit_iff {N : ℕ} (x : BitString N) (a : MaxInstance) (k : ℕ)
    (hx : List.ofFn x = encProd encUnary encMaxInstance (k, a))
    (t : ℕ) (ht : t < a.entries.length) :
    pIndicatorMaxHit x t = true ↔ t = a.maxIdx.val := by
  have hx' : List.ofFn x = encProd encUnary encIntList (k, a.entries) := hx
  have hN_eq := length_ofFn_encProd_encUnary encIntList x a.entries hx'
  have he_lt := end1_add_lt_of_encProd x a.entries hx'
  have hsum := (sum_pIsTerm_eq x a.entries a.entries_ne_nil a.entries_pos hx').2
  simp only [pIndicatorMaxHit, pMaxTermCountEq, pMaxTerm, pCountEq, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨_, p, _, ⟨⟨_, s, _, _, hsm⟩, _, hcnt⟩⟩
    obtain ⟨u, rfl, rfl, hmax_u⟩ :=
      pStrictMax_of_encProd_mp x a.entries a.entries_ne_nil a.entries_pos hx' hsm
    have hu_eq : u = a.maxIdx := by
      by_contra hne
      have h1 := a.strict_max u hne
      have h2 := hmax_u a.maxIdx (Ne.symm hne)
      change a.entries[u.val] < a.entries[a.maxIdx.val] at h1
      omega
    rw [hsum u, hu_eq] at hcnt
    exact hcnt
  · rintro rfl
    have hsm := pStrictMax_of_encProd_mpr x a.entries a.entries_ne_nil a.entries_pos hx'
      a.maxIdx a.strict_max
    obtain ⟨_, _, hsp, hpN⟩ :=
      pIsFrame_encProd_bounds x a.entries a.entries_ne_nil a.entries_pos hx' a.maxIdx
    have hl := a.length_le_encIntList
    have ht_lt : a.maxIdx.val < N := by omega
    exact ⟨ht_lt, 2 * k + end1 a.entries a.maxIdx.val, hpN,
      ⟨⟨⟨hpN, ht_lt⟩, hpN, 2 * k + start1 a.entries a.maxIdx.val, by omega, hsm⟩,
        ⟨hpN.le, ht_lt⟩, (hsum a.maxIdx).symm⟩⟩

/-- Semantic evaluation of `evalL .indicatorLen 21 N x 0 0 0 0`. -/
theorem indicatorLen_eval {N : ℕ} (x : BitString N) :
    evalL .indicatorLen 21 N x 0 0 0 0 = true ↔
      ∃ (a : MaxInstance) (k : ℕ), List.ofFn x = encBitQuery encMaxInstance (k, a) ∧
        k < (encRatList (List.ofFn (maxIndicatorParams a))).length := by
  simp only [evalL, MaxTCQuery.bound?, ↓reduceIte]
  refine evalL21_unbounded_iff x fun a k hx => ?_
  have hsum := (sum_pIsTerm_eq x a.entries a.entries_ne_nil a.entries_pos hx).1
  have hN := length_ofFn_encProd_encUnary encIntList x a.entries hx
  have hl := a.length_le_encIntList
  simp only [decide_eq_true_eq, pIndicatorLenQ, pCountGe, Bool.and_eq_true, and_assoc]
  rw [exists_pFirstFalse_iff x a hx, encRatList_indicator_length]
  omega

/-- Semantic evaluation of `evalL .indicatorBit 21 N x 0 0 0 0`. -/
theorem indicatorBit_eval {N : ℕ} (x : BitString N) :
    evalL .indicatorBit 21 N x 0 0 0 0 = true ↔
      ∃ (a : MaxInstance) (k : ℕ), List.ofFn x = encBitQuery encMaxInstance (k, a) ∧
        (encRatList (List.ofFn (maxIndicatorParams a)))[k]? = some true := by
  simp only [evalL, MaxTCQuery.bound?, ↓reduceIte]
  refine evalL21_unbounded_iff x fun a k hx => ?_
  have hsum := (sum_pIsTerm_eq x a.entries a.entries_ne_nil a.entries_pos hx).1
  have hN := length_ofFn_encProd_encUnary encIntList x a.entries hx
  have hl := a.length_le_encIntList
  simp only [decide_eq_true_eq, pIndicatorBitQ, pCountGe, Bool.and_eq_true, and_assoc]
  rw [exists_pFirstFalse_iff x a hx, encRatList_indicator_getElem?_iff]
  refine ⟨fun ⟨_, _, hge, hbit⟩ => ⟨by omega, ?_⟩,
    fun ⟨hkt, hbit⟩ => ⟨le_rfl, by omega, by omega, ?_⟩⟩
  · split_ifs with h7
    · exact (indicatorMaxHit_iff x a k hx (k / 17) (by omega)).mp (by simpa [h7] using hbit)
    · simpa [h7] using hbit
  · split_ifs with h7
    · simpa [h7] using (indicatorMaxHit_iff x a k hx (k / 17) hkt).mpr (by simpa [h7] using hbit)
    · simpa [h7] using hbit

private def ratFrameLen (z : ℤ) : ℕ := 2 * frameLen z + 3

private def ratStart (entries : List ℤ) (t : ℕ) : ℕ :=
  ∑ j ∈ Finset.range t, ratFrameLen (entries.getD j 0)

private def ratEnd (entries : List ℤ) (t : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (t + 1), ratFrameLen (entries.getD j 0)

private theorem encRat_intCast_eq (z : ℤ) :
    encRat (z : ℚ) = delimit (encIntBin z) ++ [true] := by
  have hnum : (z : ℚ).num = z := Rat.num_intCast z
  have hden : (z : ℚ).den = 1 := Rat.den_intCast z
  simp only [encRat_apply, encRatData, encProd_apply, hnum, hden, encNat_apply,
    show (1 : ℕ).bits = [true] from rfl]

private theorem length_delimit_encRat_intCast (z : ℤ) :
    (delimit (encRat (z : ℚ))).length = ratFrameLen z := by
  rw [length_delimit, encRat_intCast_eq, List.length_append, List.length_singleton]
  simp [ratFrameLen, frameLen]
  omega

private theorem encRatList_maxParams_eq_map (a : MaxInstance) :
    encRatList (List.ofFn (maxParams a)) = encRatList (a.entries.map fun z : ℤ => (z : ℚ)) := by
  congr 1; exact List.ext_getElem (by simp) fun i _ _ => by simp [maxParams]

private theorem sum_ratFrameLen_eq_length (entries : List ℤ) :
    ∑ j ∈ Finset.range entries.length, ratFrameLen (entries.getD j 0) =
      (encRatList (entries.map fun z : ℤ => (z : ℚ))).length := by
  induction entries with
  | nil => rfl
  | cons z rest ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, encRatList, encList_cons,
      List.length_append, length_delimit_encRat_intCast]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    simp only [encRatList] at ih
    omega

/-- Upper bound on the bit-length of `encRatList (List.ofFn (maxParams a))`. -/
theorem encRatList_maxParams_length (a : MaxInstance) :
    (encRatList (List.ofFn (maxParams a))).length =
      2 * (encIntList a.entries).length + 3 * a.entries.length := by
  rw [encRatList_maxParams_eq_map, ← sum_ratFrameLen_eq_length, ← sum_frameLen_eq_length]
  simp only [ratFrameLen, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, smul_eq_mul]
  rw [← Finset.mul_sum]; ring

private theorem ratStart_eq_start1 (entries : List ℤ) (t : ℕ) :
    ratStart entries t = 2 * (start1 entries t - 1) + 3 * t := by
  simp only [ratStart, start1, Nat.add_sub_cancel, ratFrameLen, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.mul_sum]
  ring

private theorem encRatList_maxParams_getElem?_slice (entries : List ℤ) (t : Fin entries.length)
    (r : ℕ) (hr : r < ratFrameLen entries[t.val]) :
    (encRatList (entries.map fun z : ℤ => (z : ℚ)))[ratStart entries t.val + r]? =
      some ((delimit (encRat (entries[t.val] : ℚ)))[r]'(by
        rw [length_delimit_encRat_intCast]
        exact hr)) := by
  have hst : ratStart entries t.val = ∑ j ∈ Finset.range t.val,
      (delimit (encRat ((entries.getD j 0 : ℤ) : ℚ))).length := by
    simp only [ratStart, length_delimit_encRat_intCast]
  rw [hst]
  exact encList_map_getElem?_slice encRat (fun z : ℤ => (z : ℚ)) entries t r
    (by
      rw [length_delimit_encRat_intCast]
      exact hr)

private theorem ratEnd_eq (entries : List ℤ) (u : Fin entries.length) :
    ratEnd entries u.val = ratStart entries u.val + ratFrameLen entries[u.val] := by
  simp [ratEnd, ratStart, Finset.sum_range_succ, List.getD_eq_getElem?_getD, u.isLt]

private theorem ratStart_find_interval (entries : List ℤ) (hent : entries ≠ [])
    (k : ℕ) (hk : k < (encRatList (entries.map fun z : ℤ => (z : ℚ))).length) :
    ∃ t : Fin entries.length, ratStart entries t.val ≤ k ∧ k < ratEnd entries t.val := by
  have hex : ∃ t, t < entries.length ∧ k < ratEnd entries t := by
    have hlen : 0 < entries.length := List.length_pos_of_ne_nil hent
    refine ⟨entries.length - 1, by omega, ?_⟩
    rw [ratEnd, show entries.length - 1 + 1 = entries.length by omega, sum_ratFrameLen_eq_length]
    exact hk
  classical
  let t := Nat.find hex
  obtain ⟨ht_lt, ht_hi⟩ := Nat.find_spec hex
  refine ⟨⟨t, ht_lt⟩, ?_, ht_hi⟩
  rcases Nat.eq_zero_or_pos t with ht0 | ht_pos
  · simp [ratStart, ht0]
  · have hnot : ¬ k < ratEnd entries (t - 1) := fun h =>
      Nat.find_min hex (Nat.sub_lt ht_pos Nat.one_pos) ⟨by omega, h⟩
    simp only [ratStart, ratEnd, show t - 1 + 1 = t by omega] at hnot ⊢
    omega

private theorem boundedBit_delimit_bit {N k : ℕ} (x : BitString N) (a : MaxInstance)
    (hx : List.ofFn x = encProd encUnary encIntList (k, a.entries))
    (u : Fin a.entries.length) (off : ℕ) (hoff : off < ratFrameLen a.entries[u.val]) :
    (delimit (encRat (a.entries[u.val] : ℚ)))[off]'(by
        rw [length_delimit_encRat_intCast]
        exact hoff) =
      (if off < 2 * frameLen a.entries[u.val] then
        (if off % 2 = 1 then xBit x (2 * k + start1 a.entries u.val + off / 2) else true)
       else if off < 2 * frameLen a.entries[u.val] + 2 then true else false) := by
  have hd := congrArg (fun l : List Bool => l[off]?)
    (delimit_eq_ofFn_bits (w := encRat (a.entries[u.val] : ℚ)))
  rw [List.getElem?_eq_getElem (by rw [length_delimit_encRat_intCast]; exact hoff),
    List.getElem?_eq_getElem (by
      simp only [List.length_ofFn, encRat_intCast_eq, List.length_append, List.length_singleton]
      simp only [ratFrameLen, frameLen] at hoff ⊢
      omega),
    Option.some.injEq] at hd
  rw [hd]
  simp only [List.getElem_ofFn, Fin.val_cast, encRat_intCast_eq, List.length_append,
    List.length_singleton]
  have hfl_len : (delimit (encIntBin a.entries[u.val])).length = frameLen a.entries[u.val] := rfl
  rw [hfl_len]
  simp only [ratFrameLen] at hoff
  by_cases h1 : off = 2 * (frameLen a.entries[u.val] + 1)
  · simp only [h1,
      show ¬ 2 * (frameLen a.entries[u.val] + 1) < 2 * frameLen a.entries[u.val] by omega,
      show ¬ 2 * (frameLen a.entries[u.val] + 1) < 2 * frameLen a.entries[u.val] + 2 by omega,
      ↓reduceIte]
  by_cases h2 : off % 2 = 0
  · simp only [h1, h2, show off < 2 * frameLen a.entries[u.val] + 2 by omega,
      show (0 = 1) ↔ False by decide, ↓reduceIte, ite_self]
  by_cases h3 : off < 2 * frameLen a.entries[u.val]
  · have hq := xBit_encProd_slice x a.entries hx u (off / 2) (by omega)
    simp only [h1, h3, show off % 2 = 1 by omega, show (1 = 0) ↔ False by decide, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_left (hfl_len.symm ▸ (by omega)),
      List.getElem?_eq_getElem (hfl_len.symm ▸ (by omega)), Option.getD_some]
    exact hq.symm
  · simp only [h1, h2, h3, show off < 2 * frameLen a.entries[u.val] + 2 by omega, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD, show off / 2 = frameLen a.entries[u.val] by omega,
      List.getElem?_append_right hfl_len.le, hfl_len, Nat.sub_self]
    rfl

/-- Characterization of `pBoundedBitCell x k s p t` on an encoded `MaxInstance` when `u` is the
frame containing index `k`. -/
private theorem boundedBit_cell_eq {N k : ℕ} (x : BitString N) (a : MaxInstance)
    (hx : List.ofFn x = encProd encUnary encIntList (k, a.entries)) (u : Fin a.entries.length)
    (hlo : ratStart a.entries u.val ≤ k) (hhi : k < ratEnd a.entries u.val) :
    pBoundedBitCell x k (2 * k + start1 a.entries u.val)
        (2 * k + end1 a.entries u.val) u.val = true ↔
      (encRatList (List.ofFn (maxParams a)))[k]? = some true := by
  have hN_eq := length_ofFn_encProd_encUnary encIntList x a.entries hx
  obtain ⟨hfr, _, hsp, hpN⟩ :=
    pIsFrame_encProd_bounds x a.entries a.entries_ne_nil a.entries_pos hx u
  have hfl := (frameLen_pos_val _ (a.entries_pos _ (List.getElem_mem u.isLt))).1
  have hxb := xBit_of_encProd_encIntList x a.entries hx u (a.pos u)
  have hre := ratEnd_eq a.entries u
  have hr_st : 2 * (2 * k + start1 a.entries u.val - (2 * k + 1)) + 3 * u.val =
      ratStart a.entries u.val := by
    rw [ratStart_eq_start1]
    omega
  let off := k - ratStart a.entries u.val
  have hoff_lt : off < ratFrameLen a.entries[u.val] := by omega
  have hslice := encRatList_maxParams_getElem?_slice a.entries u off hoff_lt
  rw [show ratStart a.entries u.val + off = k by omega] at hslice
  have hl := a.length_le_encIntList
  have hu_ltN : u.val < N := by omega
  have hcnt : pCountEq x (2 * k + start1 a.entries u.val) u.val = true := by
    simp [pCountEq, show 2 * k + start1 a.entries u.val ≤ N by omega, hu_ltN,
      sum_pIsTerm_start1 x a.entries a.entries_ne_nil a.entries_pos hx u]
  rw [encRatList_maxParams_eq_map, hslice, Option.some.injEq,
    boundedBit_delimit_bit x a hx u off hoff_lt]
  have hs1 := start1_pos a.entries u.val
  have hfl_eq : 2 * k + end1 a.entries u.val - (2 * k + start1 a.entries u.val) + 1 =
      frameLen a.entries[u.val] := by omega
  have hk_hi : k < ratStart a.entries u.val + 2 * frameLen a.entries[u.val] + 3 := by
    simp only [ratFrameLen] at hoff_lt
    omega
  simp only [pBoundedBitCell, show 2 * k + 1 ≤ 2 * k + start1 a.entries u.val by omega, hsp, hpN,
    hu_ltN, hr_st, hlo, hfl_eq, hk_hi, hfr, hcnt, and_self, decide_true, Bool.true_and]
  rfl

/-- Soundness of the cell-extraction predicate `pBoundedBitCell` for bounded `MAX`
parameters. -/
private theorem boundedBit_cell_mp {N k : ℕ} (x : BitString N) (a : MaxInstance)
    (hx : List.ofFn x = encProd encUnary encMaxInstance (k, a))
    (h : ∃ s < N, ∃ p < N, ∃ t < N, pBoundedBitCell x k s p t = true) :
    (encRatList (List.ofFn (maxParams a)))[k]? = some true := by
  have hx' : List.ofFn x = encProd encUnary encIntList (k, a.entries) := hx
  rcases h with ⟨s, _, p, _, t, _, hcell⟩
  have hcell' := hcell
  simp only [pBoundedBitCell, Bool.and_eq_true, decide_eq_true_eq] at hcell
  rcases hcell with ⟨⟨⟨⟨_, _, _, _, hoff_lo, hoff_hi⟩, hfr⟩, hcnt⟩, htail⟩
  obtain ⟨u, rfl, rfl⟩ :=
    (pIsFrame_of_encProd_iff x a.entries a.entries_ne_nil a.entries_pos hx' s p).mp hfr
  simp only [pCountEq, Bool.and_eq_true, decide_eq_true_eq] at hcnt
  obtain rfl : t = u.val := by
    rw [sum_pIsTerm_start1 x a.entries a.entries_ne_nil a.entries_pos hx' u] at hcnt
    exact hcnt.2
  have hxb := xBit_of_encProd_encIntList x a.entries hx' u (a.pos u)
  have hfl := (frameLen_pos_val _ (a.entries_pos _ (List.getElem_mem u.isLt))).1
  have hr_st := ratStart_eq_start1 a.entries u.val
  have hs1 := start1_pos a.entries u.val
  have hre := ratEnd_eq a.entries u
  have hhi : k < ratEnd a.entries u.val := by
    rw [hre]
    simp only [ratFrameLen]
    by_contra hge
    rw [hr_st] at hge
    have h1 : ¬ (k - (2 * (2 * k + start1 a.entries u.val - (2 * k + 1)) + 3 * u.val) <
        2 * (2 * k + end1 a.entries u.val - (2 * k + start1 a.entries u.val) + 1)) := by omega
    have h2 : ¬ (k - (2 * (2 * k + start1 a.entries u.val - (2 * k + 1)) + 3 * u.val) <
        2 * (2 * k + end1 a.entries u.val - (2 * k + start1 a.entries u.val) + 1) + 2) := by omega
    simp only [h1, h2, ↓reduceIte, Bool.false_eq_true] at htail
  exact (boundedBit_cell_eq x a hx' u (by omega) hhi).mp hcell'

/-- Completeness of `pBoundedBitCell`: any true output bit of `maxParams a` is witnessed by a
matching `(s, p, t)` frame cell. -/
private theorem boundedBit_cell_mpr {N k : ℕ} (x : BitString N) (a : MaxInstance)
    (hx : List.ofFn x = encProd encUnary encMaxInstance (k, a))
    (hk_some : (encRatList (List.ofFn (maxParams a)))[k]? = some true) :
    ∃ s < N, ∃ p < N, ∃ t < N, pBoundedBitCell x k s p t = true := by
  have hx' : List.ofFn x = encProd encUnary encIntList (k, a.entries) := hx
  have hk_lt : k < (encRatList (a.entries.map fun z : ℤ => (z : ℚ))).length := by
    rw [← encRatList_maxParams_eq_map]
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk_some
    exact absurd hk_some (by simp)
  obtain ⟨u, hlo, hhi⟩ := ratStart_find_interval a.entries a.entries_ne_nil k hk_lt
  have hN_eq := length_ofFn_encProd_encUnary encIntList x a.entries hx'
  obtain ⟨_, _, hsp, hpN⟩ :=
    pIsFrame_encProd_bounds x a.entries a.entries_ne_nil a.entries_pos hx' u
  have hl := a.length_le_encIntList
  exact ⟨2 * k + start1 a.entries u.val, by omega, 2 * k + end1 a.entries u.val,
    hpN, u.val, by omega, (boundedBit_cell_eq x a hx' u hlo hhi).mpr hk_some⟩

/-- Semantic evaluation of `evalL (.boundedLen B) 21 N x 0 0 0 0`. -/
theorem boundedLen_eval (B : ℕ) {N : ℕ} (x : BitString N) :
    evalL (.boundedLen B) 21 N x 0 0 0 0 = true ↔
      ∃ (a : BoundedMaxInstance B) (k : ℕ),
        List.ofFn x = encBitQuery (encBoundedMaxInstance B) (k, a) ∧
          k < (encRatList (List.ofFn (maxParams a.toMaxInstance))).length := by
  simp only [evalL, MaxTCQuery.bound?, ↓reduceIte]
  refine evalL21_bounded_iff B x (P := fun a k => k < (encRatList (List.ofFn (maxParams a))).length)
    fun a k hx => ?_
  have hsum := (sum_pIsTerm_eq x a.entries a.entries_ne_nil a.entries_pos hx).1
  have hN := length_ofFn_encProd_encUnary encIntList x a.entries hx
  simp only [decide_eq_true_eq, pBoundedLenQ, Bool.and_eq_true, and_assoc]
  rw [exists_pFirstFalse_iff x a hx, encRatList_maxParams_length, hsum]
  omega

/-- Semantic evaluation of `evalL (.boundedBit B) 21 N x 0 0 0 0`. -/
theorem boundedBit_eval (B : ℕ) {N : ℕ} (x : BitString N) :
    evalL (.boundedBit B) 21 N x 0 0 0 0 = true ↔
      ∃ (a : BoundedMaxInstance B) (k : ℕ),
        List.ofFn x = encBitQuery (encBoundedMaxInstance B) (k, a) ∧
          (encRatList (List.ofFn (maxParams a.toMaxInstance)))[k]? = some true := by
  simp only [evalL, MaxTCQuery.bound?, ↓reduceIte]
  refine evalL21_bounded_iff B x
    (P := fun a k => (encRatList (List.ofFn (maxParams a)))[k]? = some true) fun a k hx => ?_
  simp only [decide_eq_true_eq]
  rw [exists_pFirstFalse_iff x a hx]
  exact ⟨boundedBit_cell_mp x a hx, boundedBit_cell_mpr x a hx⟩

private theorem encRat_inv_eq (m : ℕ) (hm : 0 < m) :
    encRat ((m : ℚ)⁻¹) = [true, false, true, true, false] ++ m.bits := by
  obtain ⟨hnum, hden⟩ := rat_inv_natCast_num_den hm
  simp only [encRat_apply, encRatData, encProd_apply, encIntBin_apply, hnum, hden, encNat_apply,
    show decide ((1 : ℤ) < 0) = false from rfl, show (1 : ℤ).natAbs = 1 from rfl,
    show (1 : ℕ).bits = [true] from rfl, delimit_eq, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.cons_append, List.nil_append]

private theorem encRat_inv_length (m : ℕ) (hm : 0 < m) :
    (encRat ((m : ℚ)⁻¹)).length = 5 + m.size := by
  rw [encRat_inv_eq m hm, List.length_append, ← Nat.size_eq_bits_len]; simp

/-- Exact bit-length of `encRatList (List.ofFn fun _ : Fin m => ((m : ℚ))⁻¹)`. -/
theorem encRatList_inv_length (m : ℕ) (hm : 0 < m) :
    (encRatList (List.ofFn fun _ : Fin m => ((m : ℚ))⁻¹)).length = m * (2 * m.size + 11) := by
  have hlen := length_encList_of_forall encRat (List.ofFn fun _ : Fin m => ((m : ℚ))⁻¹)
    (k := 5 + m.size) fun q hq => by
      simp only [List.mem_ofFn] at hq; obtain ⟨_, rfl⟩ := hq; exact encRat_inv_length m hm
  simpa [encRatList, show 2 * (5 + m.size) + 1 = 2 * m.size + 11 by omega] using hlen

private theorem delimit_encRat_inv_bit (m : ℕ) (hm : 0 < m) (r : ℕ)
    (hr : r < 2 * m.size + 11) :
    (delimit (encRat ((m : ℚ)⁻¹)))[r]'(by enc_len [encRat_inv_length m hm]) =
      invRatBit m r := by
  have hd := congrArg (fun l : List Bool => l[r]?)
    (delimit_eq_ofFn_bits (w := encRat ((m : ℚ)⁻¹)))
  rw [List.getElem?_eq_getElem (by enc_len [encRat_inv_length m hm]),
    List.getElem?_eq_getElem (by enc_len [List.length_ofFn, encRat_inv_length m hm]),
    Option.some.injEq] at hd
  have hlen_inv : ([true, false, true, true, false] ++ m.bits).length = 5 + m.size := by
    rw [← encRat_inv_eq m hm]; exact encRat_inv_length m hm
  rw [hd]
  simp only [List.getElem_ofFn, Fin.val_cast, encRat_inv_eq m hm, hlen_inv, invRatBit,
    show 2 * (5 + m.size) = 2 * m.size + 10 by omega, decide_eq_true_eq, Bool.or_eq_true]
  by_cases h1 : r = 2 * m.size + 10
  · simp [h1]
  by_cases h2 : r % 2 = 0
  · simp [h1, h2]
  simp only [h1, h2, ↓reduceIte]
  rcases r / 2 with _ | _ | _ | _ | _ | u <;> try rfl
  rw [show u + 1 + 1 + 1 + 1 + 1 = 5 + u by omega, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp),
    show ([true, false, true, true, false] : List Bool).length = 5 from rfl,
    Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD, BinarySub.bits_getD]
  simp [show ¬ (5 + u = 2) by omega, show ¬ (5 + u = 3) by omega]

/-- Bit-query characterization for `encRatList (List.ofFn fun _ : Fin m => ((m : ℚ))⁻¹)`. -/
private theorem encRatList_inv_getElem?_iff (m : ℕ) (hm : 0 < m) (k : ℕ) :
    (encRatList (List.ofFn fun _ : Fin m => ((m : ℚ))⁻¹))[k]? = some true ↔
      k < m * (2 * m.size + 11) ∧ invRatBit m (k % (2 * m.size + 11)) = true := by
  have hget := getElem?_encList_of_forall encRat (List.ofFn fun _ : Fin m => ((m : ℚ))⁻¹)
    (k := 5 + m.size) (fun q hq => by
      simp only [List.mem_ofFn] at hq; obtain ⟨_, rfl⟩ := hq; exact encRat_inv_length m hm) k
  simp only [show 2 * (5 + m.size) + 1 = 2 * m.size + 11 by omega] at hget
  rw [hget]
  by_cases hlt : k / (2 * m.size + 11) < m
  · have hk_lt : k < m * (2 * m.size + 11) := (Nat.div_lt_iff_lt_mul (by omega)).mp hlt
    rw [List.getElem?_ofFn, dite_eq_left (by simpa using hlt), Option.bind_some,
      List.getElem?_eq_getElem (by rw [length_delimit, encRat_inv_length m hm]
                                   exact (Nat.mod_lt k (by omega)).trans_eq (by omega)),
      Option.some.injEq,
      delimit_encRat_inv_bit m hm (k % (2 * m.size + 11)) (Nat.mod_lt k (by omega))]
    simp [hk_lt]
  · have hk_ge : ¬ k < m * (2 * m.size + 11) :=
      fun h => hlt ((Nat.div_lt_iff_lt_mul (by omega)).mpr h)
    simp [hlt, hk_ge]

private theorem pCountEq_total_iff {N : ℕ} (x : BitString N) (a : MaxInstance) (k m : ℕ)
    (hx : List.ofFn x = encProd encUnary encMaxInstance (k, a)) :
    (m < N ∧ pCountEq x N m = true) ↔ m = a.entries.length := by
  have hsum := (sum_pIsTerm_eq x a.entries a.entries_ne_nil a.entries_pos hx).1
  have hN := length_ofFn_encProd_encUnary encIntList x a.entries hx
  have hl := a.length_le_encIntList
  simp only [pCountEq, Bool.and_eq_true, decide_eq_true_eq, le_refl, true_and]
  omega

private theorem initCell_eval_aux {N : ℕ} (x : BitString N) (a : MaxInstance) (k : ℕ)
    (hx : List.ofFn x = encProd encUnary encMaxInstance (k, a))
    (P : ℕ → ℕ → Prop) [∀ j m, Decidable (P j m)] :
    decide (∃ j < N, decide (∃ m < N,
      (decide (2 * j + 1 < N ∧ 0 < m ∧ m < N ∧ P j m) &&
        pFirstFalse x (2 * j) && pCountEq x N m) = true) = true) = true ↔
      P k a.entries.length := by
  have hm_pos : 0 < a.entries.length := by have := a.two_le_length; omega
  simp only [decide_eq_true_eq, Bool.and_eq_true]
  have hre : (∃ j < N, ∃ m < N,
      ((2 * j + 1 < N ∧ 0 < m ∧ m < N ∧ P j m) ∧ pFirstFalse x (2 * j) = true) ∧
        pCountEq x N m = true) ↔
      ∃ j < N, 2 * j + 1 < N ∧ pFirstFalse x (2 * j) = true ∧
        ∃ m, (m < N ∧ pCountEq x N m = true) ∧ 0 < m ∧ P j m := by
    constructor
    · rintro ⟨j, hjN, m, hmN, ⟨⟨hj2, hm0, _, hP⟩, hff⟩, hceq⟩
      exact ⟨j, hjN, hj2, hff, m, ⟨hmN, hceq⟩, hm0, hP⟩
    · rintro ⟨j, hjN, hj2, hff, m, ⟨hmN, hceq⟩, hm0, hP⟩
      exact ⟨j, hjN, m, hmN, ⟨⟨hj2, hm0, hmN, hP⟩, hff⟩, hceq⟩
  rw [hre, exists_pFirstFalse_iff x a hx]
  simp_rw [pCountEq_total_iff x a k _ hx]
  simp [hm_pos]

private theorem initBit_eval_aux {N : ℕ} (x : BitString N) (a : MaxInstance) (k : ℕ)
    (hx : List.ofFn x = encProd encUnary encMaxInstance (k, a)) :
    decide (∃ j < N, decide (∃ m < N, pInitBitCell x j m = true) = true) = true ↔
      (encRatList (List.ofFn fun _ : Fin a.entries.length => ((a.entries.length : ℚ))⁻¹))[k]? =
        some true := by
  rw [encRatList_inv_getElem?_iff a.entries.length (by have := a.two_le_length; omega) k]
  exact initCell_eval_aux x a k hx
    (fun j m => j < m * (2 * m.size + 11) ∧ invRatBit m (j % (2 * m.size + 11)) = true)

private theorem initLen_eval_aux {N : ℕ} (x : BitString N) (a : MaxInstance) (k : ℕ)
    (hx : List.ofFn x = encProd encUnary encMaxInstance (k, a)) :
    decide (∃ j < N, decide (∃ m < N, pInitLenCell x j m = true) = true) = true ↔
      k < (encRatList (List.ofFn fun _ : Fin a.entries.length =>
        ((a.entries.length : ℚ))⁻¹)).length := by
  rw [encRatList_inv_length a.entries.length (by have := a.two_le_length; omega)]
  exact initCell_eval_aux x a k hx (fun j m => j < m * (2 * m.size + 11))

/-- Semantic evaluation of `evalL .initBit 21 N x 0 0 0 0`. -/
theorem initBit_eval {N : ℕ} (x : BitString N) :
    evalL .initBit 21 N x 0 0 0 0 = true ↔
      ∃ (a : MaxInstance) (k : ℕ), List.ofFn x = encBitQuery encMaxInstance (k, a) ∧
        (encRatList (List.ofFn fun _ : Fin a.entries.length => ((a.entries.length : ℚ))⁻¹))[k]? =
          some true := by
  simp only [evalL, MaxTCQuery.bound?, ↓reduceIte]
  exact evalL21_unbounded_iff x (initBit_eval_aux x)

/-- Semantic evaluation of `evalL .initLen 21 N x 0 0 0 0`. -/
theorem initLen_eval {N : ℕ} (x : BitString N) :
    evalL .initLen 21 N x 0 0 0 0 = true ↔
      ∃ (a : MaxInstance) (k : ℕ), List.ofFn x = encBitQuery encMaxInstance (k, a) ∧
        k < (encRatList (List.ofFn fun _ : Fin a.entries.length =>
          ((a.entries.length : ℚ))⁻¹)).length := by
  simp only [evalL, MaxTCQuery.bound?, ↓reduceIte]
  exact evalL21_unbounded_iff x (initLen_eval_aux x)

/-- Semantic evaluation of `evalL (.boundedInitBit B) 21 N x 0 0 0 0`. -/
theorem boundedInitBit_eval (B : ℕ) {N : ℕ} (x : BitString N) :
    evalL (.boundedInitBit B) 21 N x 0 0 0 0 = true ↔
      ∃ (a : BoundedMaxInstance B) (k : ℕ),
        List.ofFn x = encBitQuery (encBoundedMaxInstance B) (k, a) ∧
        (encRatList (List.ofFn fun _ : Fin a.entries.length => ((a.entries.length : ℚ))⁻¹))[k]? =
          some true := by
  simp only [evalL, MaxTCQuery.bound?, ↓reduceIte]
  exact evalL21_bounded_iff B x (initBit_eval_aux x)

/-- Semantic evaluation of `evalL (.boundedInitLen B) 21 N x 0 0 0 0`. -/
theorem boundedInitLen_eval (B : ℕ) {N : ℕ} (x : BitString N) :
    evalL (.boundedInitLen B) 21 N x 0 0 0 0 = true ↔
      ∃ (a : BoundedMaxInstance B) (k : ℕ),
        List.ofFn x = encBitQuery (encBoundedMaxInstance B) (k, a) ∧
        k < (encRatList (List.ofFn fun _ : Fin a.entries.length =>
          ((a.entries.length : ℚ))⁻¹)).length := by
  simp only [evalL, MaxTCQuery.bound?, ↓reduceIte]
  exact evalL21_bounded_iff B x (initLen_eval_aux x)

end Cslib.Complexity.ContinuousTime
