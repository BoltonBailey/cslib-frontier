/-
Copyright (c) 2026 Jiahao Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiahao Zhang
-/

module
-- upstream: candidate (Mathlib, beside `Mathlib/Combinatorics/Young/YoungDiagram.lean`)

public import CslibFrontier.Foundations.Combinatorics.Young.Durfee
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Successive ranks and basis diagrams

The *successive ranks* of a Young diagram `μ` with Durfee side `d` are the integers
`μ.rowLen k - μ.colLen k` for `k < d`. In the one-indexed notation of partitions they are
`r_k = π_k - π'_k` for `1 ≤ k ≤ d`, where `π'` is the conjugate partition. The list of these `d`
integers is `Cslib.ForMathlib.YoungDiagram.successiveRanks μ`.

`Cslib.ForMathlib.YoungDiagram.basisDiagram d δ` is the diagram with Durfee side `d` whose row
`i < d` has `d + ∑_{i ≤ j < d} max (δ j) 0` cells and whose column `i < d` has
`d + ∑_{i ≤ j < d} max (-δ j) 0` cells. Its `k`-th successive rank is `∑_{k ≤ j < d} δ j` and it
has `d² + ∑_{j < d} (j + 1) |δ j|` cells. Every other diagram with the same successive ranks has
more cells: the ranks fix the differences between row and column lengths, and the columns of
`basisDiagram d δ` are the shortest compatible with them. So every list `ρ` of integers is the list
of successive ranks of exactly one diagram with the fewest cells,
`Cslib.ForMathlib.YoungDiagram.ofSuccessiveRanks ρ`.

## Main definitions

* `Cslib.ForMathlib.YoungDiagram.successiveRanks`: the list of successive ranks.
* `Cslib.ForMathlib.YoungDiagram.basisDiagram`: the diagram with the fewest cells for the ranks
  given by the differences `δ`.
* `Cslib.ForMathlib.YoungDiagram.ofSuccessiveRanks`: the diagram with the fewest cells for given
  successive ranks.

## Main results

* `Cslib.ForMathlib.YoungDiagram.card_basisDiagram`:
  `(basisDiagram d δ).card = d * d + ∑ j < d, (j + 1) * |δ j|`.
* `Cslib.ForMathlib.YoungDiagram.card_basisDiagram_le`,
  `Cslib.ForMathlib.YoungDiagram.eq_basisDiagram_of_card_le`: a diagram with the same successive
  ranks has at least as many cells, and equally many only if it is equal.
* `Cslib.ForMathlib.YoungDiagram.successiveRanks_ofSuccessiveRanks`: every list of integers occurs.
-/

public section

open Finset

namespace Cslib.ForMathlib.YoungDiagram

variable {μ ν : YoungDiagram}

/-- The successive ranks of `μ`: the list of the integers `μ.rowLen k - μ.colLen k` for
`k < durfeeSide μ`. With rows and columns numbered from `1`, the `k`-th entry is `π_k - π'_k`, the
`k`-th part of the partition with diagram `μ` minus the `k`-th part of its conjugate. -/
def successiveRanks (μ : YoungDiagram) : List ℤ :=
  (List.range (durfeeSide μ)).map fun k => (μ.rowLen k : ℤ) - μ.colLen k

@[simp]
theorem length_successiveRanks : (successiveRanks μ).length = durfeeSide μ := by
  simp [successiveRanks]

theorem getD_successiveRanks_of_lt {k : ℕ} (hk : k < durfeeSide μ) :
    (successiveRanks μ).getD k 0 = (μ.rowLen k : ℤ) - μ.colLen k := by
  rw [List.getD_eq_getElem _ _ (by simpa using hk)]
  simp [successiveRanks]

theorem getD_successiveRanks_of_le {k : ℕ} (hk : durfeeSide μ ≤ k) :
    (successiveRanks μ).getD k 0 = 0 :=
  List.getD_eq_default _ _ (by simpa using hk)

theorem successiveRanks_eq_iff {ρ : List ℤ} :
    successiveRanks μ = ρ ↔ durfeeSide μ = ρ.length ∧
      ∀ k < ρ.length, (μ.rowLen k : ℤ) - μ.colLen k = ρ.getD k 0 := by
  constructor
  · rintro rfl
    exact ⟨length_successiveRanks.symm,
      fun k hk => (getD_successiveRanks_of_lt (by simpa using hk)).symm⟩
  · rintro ⟨hd, h⟩
    refine List.ext_getElem (by simp [hd]) fun k h1 h2 => ?_
    rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2,
      getD_successiveRanks_of_lt (by simpa using h1), h k h2]

section basisDiagram

variable (d : ℕ) (δ : ℕ → ℤ)

private theorem antitoneOn_add_sum (f : ℕ → ℕ) :
    AntitoneOn (fun i => d + ∑ j ∈ Ico i d, f j) (Set.Iio d) :=
  fun _ _ _ _ h => Nat.add_le_add_left (sum_le_sum_of_subset (Ico_subset_Ico_left h)) d

/-- The Young diagram with Durfee side `d` whose row `i < d` has `d + ∑_{i ≤ j < d} max (δ j) 0`
cells and whose column `i < d` has `d + ∑_{i ≤ j < d} max (-δ j) 0` cells. Its successive ranks are
the tail sums `∑_{k ≤ j < d} δ j`
(`Cslib.ForMathlib.YoungDiagram.getD_successiveRanks_basisDiagram`), and every diagram with the
same successive ranks has at least as many cells
(`Cslib.ForMathlib.YoungDiagram.card_basisDiagram_le`). -/
def basisDiagram : YoungDiagram :=
  ofDurfee d (fun i => d + ∑ j ∈ Ico i d, (δ j).toNat) (fun i => d + ∑ j ∈ Ico i d, (-δ j).toNat)
    (antitoneOn_add_sum d _) (antitoneOn_add_sum d _)

@[simp]
theorem durfeeSide_basisDiagram : durfeeSide (basisDiagram d δ) = d :=
  durfeeSide_ofDurfee fun _ _ => Nat.le_add_right _ _

theorem rowLen_basisDiagram {i : ℕ} (hi : i < d) :
    (basisDiagram d δ).rowLen i = d + ∑ j ∈ Ico i d, (δ j).toNat :=
  rowLen_ofDurfee hi (Nat.le_add_right _ _)

theorem colLen_basisDiagram {i : ℕ} (hi : i < d) :
    (basisDiagram d δ).colLen i = d + ∑ j ∈ Ico i d, (-δ j).toNat :=
  colLen_ofDurfee hi (Nat.le_add_right _ _)

theorem rowLen_sub_colLen_basisDiagram {i : ℕ} (hi : i < d) :
    ((basisDiagram d δ).rowLen i : ℤ) - (basisDiagram d δ).colLen i = ∑ j ∈ Ico i d, δ j := by
  rw [rowLen_basisDiagram d δ hi, colLen_basisDiagram d δ hi]
  push_cast
  rw [add_sub_add_left_eq_sub, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => Int.toNat_sub_toNat_neg (δ j)

/-- The `k`-th successive rank of `basisDiagram d δ` is `∑_{k ≤ j < d} δ j`. -/
theorem getD_successiveRanks_basisDiagram (k : ℕ) :
    (successiveRanks (basisDiagram d δ)).getD k 0 = ∑ j ∈ Ico k d, δ j := by
  rcases lt_or_ge k d with hk | hk
  · rw [getD_successiveRanks_of_lt (by simpa using hk), rowLen_sub_colLen_basisDiagram d δ hk]
  · rw [getD_successiveRanks_of_le (by simpa using hk), Ico_eq_empty_of_le hk, sum_empty]

/-- `basisDiagram d δ` depends only on the values `δ j` for `j < d`. -/
theorem basisDiagram_congr {δ' : ℕ → ℤ} (h : ∀ j < d, δ j = δ' j) :
    basisDiagram d δ = basisDiagram d δ' := by
  have hs : ∀ i (f : ℤ → ℕ), ∑ j ∈ Ico i d, f (δ j) = ∑ j ∈ Ico i d, f (δ' j) :=
    fun i f => sum_congr rfl fun j hj => by rw [h j (mem_Ico.mp hj).2]
  refine ext_durfeeSide (by simp) (fun i hi => ?_) fun i hi => ?_
  · rw [durfeeSide_basisDiagram] at hi
    rw [rowLen_basisDiagram d δ hi, rowLen_basisDiagram d δ' hi, hs i Int.toNat]
  · rw [durfeeSide_basisDiagram] at hi
    rw [colLen_basisDiagram d δ hi, colLen_basisDiagram d δ' hi, hs i fun x => (-x).toNat]

private theorem sum_range_sum_Ico (f : ℕ → ℕ) :
    ∑ i ∈ range d, ∑ j ∈ Ico i d, f j = ∑ j ∈ range d, (j + 1) * f j := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_congr rfl fun i hi => sum_Ico_succ_top (Nat.lt_succ_iff.mp (mem_range.mp hi)) f,
      sum_add_distrib, sum_range_succ (fun i => ∑ j ∈ Ico i d, f j), Ico_self, sum_empty,
      add_zero, ih, sum_const, card_range, smul_eq_mul, sum_range_succ (fun j => (j + 1) * f j)]

/-- `basisDiagram d δ` has `d² + ∑_{j < d} (j + 1) |δ j|` cells. -/
theorem card_basisDiagram :
    (basisDiagram d δ).card = d * d + ∑ j ∈ range d, (j + 1) * (δ j).natAbs := by
  have h := card_add_durfeeSide_mul (basisDiagram d δ)
  have h2 : ∀ i ∈ range d, (basisDiagram d δ).rowLen i + (basisDiagram d δ).colLen i =
      d + d + ∑ j ∈ Ico i d, (δ j).natAbs := fun i hi => by
    rw [rowLen_basisDiagram d δ (mem_range.mp hi), colLen_basisDiagram d δ (mem_range.mp hi)]
    simp_rw [← Int.toNat_add_toNat_neg_eq_natAbs, sum_add_distrib]
    omega
  rw [durfeeSide_basisDiagram, sum_congr rfl h2, sum_add_distrib, sum_const, card_range,
    smul_eq_mul, sum_range_sum_Ico, mul_add] at h
  omega

/-- One step of the downward induction in `colLen_le_of_ranks`. -/
private theorem le_colLen_of_next {k a b : ℕ} (hk : k < d)
    (hr : (ν.rowLen k : ℤ) - ν.colLen k = ∑ j ∈ Ico k d, δ j) (ha : a ≤ ν.rowLen k)
    (hb : b ≤ ν.colLen k) (hab : (a : ℤ) - b = ∑ j ∈ Ico (k + 1) d, δ j)
    (hT : d + ∑ j ∈ Ico (k + 1) d, (-δ j).toNat ≤ b) :
    d + ∑ j ∈ Ico k d, (-δ j).toNat ≤ ν.colLen k := by
  rw [sum_eq_sum_Ico_succ_bot hk] at hr ⊢
  omega

/-- A diagram with Durfee side `d` and successive ranks `∑_{k ≤ j < d} δ j` has columns at least as
long as those of `basisDiagram d δ`. -/
private theorem colLen_le_of_ranks (hd : durfeeSide ν = d)
    (hr : ∀ k < d, (ν.rowLen k : ℤ) - ν.colLen k = ∑ j ∈ Ico k d, δ j) {k : ℕ} (hk : k < d) :
    (basisDiagram d δ).colLen k ≤ ν.colLen k := by
  rw [colLen_basisDiagram d δ hk]
  suffices ∀ t k, k + t + 1 = d → d + ∑ j ∈ Ico k d, (-δ j).toNat ≤ ν.colLen k from
    this (d - k - 1) k (by omega)
  intro t
  induction t with
  | zero =>
    intro k hkd
    have hk1 : k + 1 = d := by omega
    refine le_colLen_of_next d δ (a := d) (b := d) (by omega) (hr k (by omega)) ?_ ?_
      (by simp [hk1]) (by simp [hk1])
    · rw [← hd]
      exact durfeeSide_le_rowLen (by omega)
    · rw [← hd]
      exact durfeeSide_le_colLen (by omega)
  | succ t ih =>
    intro k hkd
    exact le_colLen_of_next d δ (by omega) (hr k (by omega)) (ν.rowLen_anti _ _ k.le_succ)
      (ν.colLen_anti _ _ k.le_succ) (hr (k + 1) (by omega)) (ih (k + 1) (by omega))

private theorem card_add_eq_sum (hd : durfeeSide ν = d)
    (hr : ∀ k < d, (ν.rowLen k : ℤ) - ν.colLen k = ∑ j ∈ Ico k d, δ j) :
    (ν.card : ℤ) + d * d = ∑ i ∈ range d, (2 * (ν.colLen i : ℤ) + ∑ j ∈ Ico i d, δ j) := by
  have h : ((ν.card + d * d : ℕ) : ℤ) = ∑ i ∈ range d, ((ν.rowLen i + ν.colLen i : ℕ) : ℤ) := by
    rw [← Nat.cast_sum, ← hd, card_add_durfeeSide_mul]
  push_cast at h
  rw [h]
  exact sum_congr rfl fun i hi => by linarith [hr i (mem_range.mp hi)]

private theorem ranks_of_eq (h : successiveRanks ν = successiveRanks (basisDiagram d δ)) :
    durfeeSide ν = d ∧ ∀ k < d, (ν.rowLen k : ℤ) - ν.colLen k = ∑ j ∈ Ico k d, δ j := by
  obtain ⟨hd, hr⟩ := successiveRanks_eq_iff.mp h
  simp only [length_successiveRanks, durfeeSide_basisDiagram,
    getD_successiveRanks_basisDiagram] at hd hr
  exact ⟨hd, hr⟩

/-- The column-length sums that compare the sizes of `ν` and `basisDiagram d δ`. -/
private theorem sum_colLen_le (hd : durfeeSide ν = d)
    (hr : ∀ k < d, (ν.rowLen k : ℤ) - ν.colLen k = ∑ j ∈ Ico k d, δ j) :
    ∀ i ∈ range d, 2 * ((basisDiagram d δ).colLen i : ℤ) + ∑ j ∈ Ico i d, δ j ≤
      2 * (ν.colLen i : ℤ) + ∑ j ∈ Ico i d, δ j := fun i hi => by
  have := colLen_le_of_ranks d δ hd hr (mem_range.mp hi)
  omega

/-- A diagram with the same successive ranks as `basisDiagram d δ` has at least as many cells. -/
theorem card_basisDiagram_le (h : successiveRanks ν = successiveRanks (basisDiagram d δ)) :
    (basisDiagram d δ).card ≤ ν.card := by
  obtain ⟨hd, hr⟩ := ranks_of_eq d δ h
  have h1 := card_add_eq_sum d δ hd hr
  have h2 := card_add_eq_sum d δ (durfeeSide_basisDiagram d δ)
    fun k hk => rowLen_sub_colLen_basisDiagram d δ hk
  have h3 := sum_le_sum (sum_colLen_le d δ hd hr)
  have : ((basisDiagram d δ).card : ℤ) ≤ ν.card := by linarith
  exact_mod_cast this

/-- A diagram with the same successive ranks as `basisDiagram d δ` and at most as many cells is
`basisDiagram d δ`. -/
theorem eq_basisDiagram_of_card_le (h : successiveRanks ν = successiveRanks (basisDiagram d δ))
    (hc : ν.card ≤ (basisDiagram d δ).card) : ν = basisDiagram d δ := by
  obtain ⟨hd, hr⟩ := ranks_of_eq d δ h
  have h1 := card_add_eq_sum d δ hd hr
  have h2 := card_add_eq_sum d δ (durfeeSide_basisDiagram d δ)
    fun k hk => rowLen_sub_colLen_basisDiagram d δ hk
  have hc' : (ν.card : ℤ) ≤ (basisDiagram d δ).card := by exact_mod_cast hc
  have heq := (sum_eq_sum_iff_of_le (sum_colLen_le d δ hd hr)).mp
    (le_antisymm (sum_le_sum (sum_colLen_le d δ hd hr)) (by linarith))
  have hcol : ∀ i < d, ν.colLen i = (basisDiagram d δ).colLen i := fun i hi => by
    have := heq i (mem_range.mpr hi)
    omega
  refine ext_durfeeSide (by rw [hd, durfeeSide_basisDiagram]) (fun i hi => ?_)
    fun i hi => hcol i (hd ▸ hi)
  rw [hd] at hi
  have := hr i hi
  have := rowLen_sub_colLen_basisDiagram d δ hi
  have := hcol i hi
  omega

end basisDiagram

/-- The Young diagram with successive ranks `ρ` and the fewest cells: `basisDiagram` for the
differences `ρ_k - ρ_{k + 1}` of consecutive entries, with `ρ_{ρ.length} = 0`. -/
def ofSuccessiveRanks (ρ : List ℤ) : YoungDiagram :=
  basisDiagram ρ.length fun k => ρ.getD k 0 - ρ.getD (k + 1) 0

theorem ofSuccessiveRanks_eq (ρ : List ℤ) :
    ofSuccessiveRanks ρ = basisDiagram ρ.length fun k => ρ.getD k 0 - ρ.getD (k + 1) 0 := by
  rw [ofSuccessiveRanks]

private theorem sum_Ico_getD_sub (ρ : List ℤ) {k : ℕ} (hk : k ≤ ρ.length) :
    ∑ j ∈ Ico k ρ.length, (ρ.getD j 0 - ρ.getD (j + 1) 0) = ρ.getD k 0 := by
  rw [sum_Ico_eq_sum_range]
  have := sum_range_sub' (fun i => ρ.getD (k + i) 0) (ρ.length - k)
  simp only [← add_assoc] at this
  rw [this, Nat.add_sub_cancel' hk, List.getD_eq_default _ _ le_rfl, sub_zero, add_zero]

theorem successiveRanks_ofSuccessiveRanks (ρ : List ℤ) :
    successiveRanks (ofSuccessiveRanks ρ) = ρ := by
  refine successiveRanks_eq_iff.mpr ⟨durfeeSide_basisDiagram _ _, fun k hk => ?_⟩
  rw [ofSuccessiveRanks, rowLen_sub_colLen_basisDiagram _ _ hk, sum_Ico_getD_sub ρ hk.le]

/-- A diagram with successive ranks `ρ` has at least as many cells as `ofSuccessiveRanks ρ`. -/
theorem card_ofSuccessiveRanks_le {ρ : List ℤ} (h : successiveRanks ν = ρ) :
    (ofSuccessiveRanks ρ).card ≤ ν.card :=
  card_basisDiagram_le _ _ (h.trans (successiveRanks_ofSuccessiveRanks ρ).symm)

/-- A diagram with successive ranks `ρ` and at most as many cells as `ofSuccessiveRanks ρ` is
`ofSuccessiveRanks ρ`. -/
theorem eq_ofSuccessiveRanks_of_card_le {ρ : List ℤ} (h : successiveRanks ν = ρ)
    (hc : ν.card ≤ (ofSuccessiveRanks ρ).card) : ν = ofSuccessiveRanks ρ :=
  eq_basisDiagram_of_card_le _ _ (h.trans (successiveRanks_ofSuccessiveRanks ρ).symm) hc

theorem ofSuccessiveRanks_successiveRanks_basisDiagram (d : ℕ) (δ : ℕ → ℤ) :
    ofSuccessiveRanks (successiveRanks (basisDiagram d δ)) = basisDiagram d δ := by
  rw [ofSuccessiveRanks, length_successiveRanks, durfeeSide_basisDiagram]
  refine basisDiagram_congr d _ fun j hj => ?_
  rw [getD_successiveRanks_basisDiagram, getD_successiveRanks_basisDiagram,
    sum_eq_sum_Ico_succ_bot hj, add_sub_cancel_right]

end Cslib.ForMathlib.YoungDiagram
