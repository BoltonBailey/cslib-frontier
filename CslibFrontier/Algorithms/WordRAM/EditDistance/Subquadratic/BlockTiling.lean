/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.EditDistance.Basic
public import CslibFrontier.Foundations.Data.Nat.Bitwise.Packing
public import CslibFrontier.Init
import CslibFrontier.Algorithms.Lean.EditDistance.HirschbergSplit
import CslibFrontier.Algorithms.Lean.EditDistance.Unit
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.StrideOmega
import Mathlib.Tactic.Linarith

/-!
# Differential DP Invariant and `t × t` Block-Tiling Equivalence for Edit Distance

Pure combinatorial core of the Masek–Paterson Four-Russians edit-distance algorithm
([MasekPaterson1980]), independent of Word-RAM machine semantics and real logarithms:

1. **Differential `{-1, 0, +1}` DP step-vector invariant:** On the canonical prefix DP table
   `editDistTable x y i j = editDist Costs.unit (x.take i) (y.take j)`, adjacent horizontal and
   vertical entries differ by at most `1`. Shifting each difference by `+1` yields unsigned values
   `horizDiff`, `vertDiff ∈ {0, 1, 2}` satisfying local single-cell update rules `cellHOut` and
   `cellVOut`.
2. **Exact `t × t` block transition and tiling equivalence:** Every `t × t` subgrid's bottom and
   right shifted-difference vectors depend solely on its top/left shifted-difference vectors and
   the two length-`t` substrings (`blockTransition`, `blockTransition_eq_diffs`). Tiling the grid
   into `⌊m / t⌋ × ⌈n / t⌉` blocks (`tileAllBlockRows_eq_diffs`) plus `< t` remainder rows
   (`sweepRemainderRows_eq_diffs`) propagates exact differential rows across the full DP grid.
3. **Radix encoding and decoding bridges:** Flat index arithmetic (`flatBlockIdx`), base-`σ` /
   base-`3` digit extraction (`decodeSym`, `decodeDiff`), and encoded block outputs
   (`encodedBlockHOut`, `encodedBlockVOut`) connecting pure block transitions to flat lookup tables.

## Main definitions

* `Cslib.Algorithms.WordRAM.EditDistance.FourRussiansTiling.tileAllBlockRows`,
  `Cslib.Algorithms.WordRAM.EditDistance.FourRussiansTiling.sweepRemainderRows`: full block-row
  and remainder-row differential DP sweep evaluators.
* `Cslib.Algorithms.WordRAM.EditDistance.horizDiff`, `vertDiff`,
  `FourRussiansTiling.cellDiag`, `FourRussiansTiling.cellHOut`, `FourRussiansTiling.cellVOut`:
  shifted differential step vectors and single-cell update rules.
* `Cslib.Algorithms.WordRAM.EditDistance.FourRussiansTiling.blockTransition`,
  `FourRussiansTiling.colBlocks`, `FourRussiansTiling.padTarget`,
  `encodedBlockHOut`, `encodedBlockVOut`, `flatBlockIdx`: block transition and radix bridges.

## Main results

* `Cslib.Algorithms.WordRAM.EditDistance.tileAllBlockRows_eq_diffs`,
  `Cslib.Algorithms.WordRAM.EditDistance.sweepRemainderRows_eq_diffs`: exact full-grid block-row
  and remainder-row differential invariants.
* `Cslib.Algorithms.WordRAM.EditDistance.blockTransition_eq_diffs`: exact `t × t` subgrid
  differential invariance.

## References

* [R. A. Wagner and M. J. Fischer, *The string-to-string correction problem*][WagnerFischer1974]
* [W. J. Masek and M. S. Paterson, *A faster algorithm computing string edit
  distances*][MasekPaterson1980]
-/

public section

namespace Cslib.Algorithms.WordRAM.EditDistance

open Cslib.Algorithms.Lean.EditDistance
open Cslib.BitString

/-! ## Section 1: Canonical Prefix DP Table and Differential `{-1, 0, +1}` Invariant -/

/-- Prefix-indexed unit-cost Levenshtein DP table
`D(i, j) = editDist Costs.unit (x.take i) (y.take j)`. -/
private def editDistTable {α : Type*} [DecidableEq α] (x y : List α) (i j : ℕ) : ℕ :=
  editDist Costs.unit (x.take i) (y.take j)

private theorem editDistTable_comm {α : Type*} [DecidableEq α] (x y : List α) (i j : ℕ) :
    editDistTable x y i j = editDistTable y x j i :=
  editDist_unit_comm (x.take i) (y.take j)

private theorem editDistTable_zero_left {α : Type*} [DecidableEq α] {x y : List α} {j : ℕ}
    (hj : j ≤ y.length) : editDistTable x y 0 j = j := by
  simp only [editDistTable, List.take_zero, editDist_nil_left, Costs.unit, List.map_const',
    List.sum_replicate_nat, mul_one, List.length_take]; omega

/-- Interior Wagner–Fischer recurrence on prefix-indexed `editDistTable`. -/
private theorem editDistTable_succ_succ {α : Type*} [DecidableEq α] {x y : List α} {i j : ℕ}
    (hi : i < x.length) (hj : j < y.length) :
    editDistTable x y (i + 1) (j + 1) =
      min ((if x[i] = y[j] then 0 else 1) + editDistTable x y i j)
        (min (1 + editDistTable x y i (j + 1)) (1 + editDistTable x y (i + 1) j)) := by
  have htake {l : List α} {k : ℕ} (hk : k < l.length) :
      (l.take (k + 1)).reverse = l[k] :: (l.take k).reverse := by
    simp only [List.take_succ_eq_append_getElem hk, List.reverse_append, List.reverse_singleton,
      List.singleton_append]
  simp only [editDistTable]
  rw [← editDist_reverse Costs.unit, htake hi, htake hj, editDist_cons_cons,
    ← htake hi, ← htake hj, editDist_reverse, editDist_reverse, editDist_reverse]
  rfl

/-- Adjacent horizontal entries of `editDistTable` differ by at most `1`. -/
private theorem editDistTable_horiz_diff {α : Type*} [DecidableEq α] (x y : List α) (i j : ℕ) :
    editDistTable x y i (j + 1) ≤ editDistTable x y i j + 1 ∧
      editDistTable x y i j ≤ editDistTable x y i (j + 1) + 1 := by
  by_cases hj : j < y.length
  · have hstep : editDist Costs.unit (y.take j) (y.take (j + 1)) ≤ 1 := by
      rw [← editDist_reverse Costs.unit, List.take_succ_eq_append_getElem hj, List.reverse_append,
        List.reverse_singleton, List.singleton_append]
      simpa using editDist_cons_right_le Costs.unit y[j] (y.take j).reverse (y.take j).reverse
    have h1 := editDist_unit_triangle (x.take i) (y.take j) (y.take (j + 1))
    have h2 := editDist_unit_triangle (x.take i) (y.take (j + 1)) (y.take j)
    rw [editDist_unit_comm (y.take (j + 1))] at h2
    dsimp only [editDistTable]; omega
  · simp only [editDistTable, List.take_of_length_le (by omega : y.length ≤ j + 1),
      List.take_of_length_le (by omega : y.length ≤ j)]; omega

/-- Shifted horizontal DP step difference `D(i, j + 1) - D(i, j) + 1 ∈ {0, 1, 2}`. -/
def horizDiff {α : Type*} [DecidableEq α] (x y : List α) (i j : ℕ) : ℕ :=
  editDistTable x y i (j + 1) + 1 - editDistTable x y i j

/-- Shifted vertical DP step difference `D(i + 1, j) - D(i, j) + 1 ∈ {0, 1, 2}`. -/
def vertDiff {α : Type*} [DecidableEq α] (x y : List α) (i j : ℕ) : ℕ :=
  editDistTable x y (i + 1) j + 1 - editDistTable x y i j

private theorem vertDiff_eq_horizDiff {α : Type*} [DecidableEq α] (x y : List α) (i j : ℕ) :
    vertDiff x y i j = horizDiff y x j i := by
  simp only [vertDiff, horizDiff, editDistTable, editDist_unit_comm]

/-- Every shifted horizontal step difference lies in `{0, 1, 2}`. -/
theorem horizDiff_le_two {α : Type*} [DecidableEq α] (x y : List α) (i j : ℕ) :
    horizDiff x y i j ≤ 2 := by
  have := editDistTable_horiz_diff x y i j
  dsimp only [horizDiff]; omega

/-- Every shifted vertical step difference lies in `{0, 1, 2}`. -/
theorem vertDiff_le_two {α : Type*} [DecidableEq α] (x y : List α) (i j : ℕ) :
    vertDiff x y i j ≤ 2 :=
  vertDiff_eq_horizDiff x y i j ▸ horizDiff_le_two y x j i

/-- Top-row shifted horizontal differences are identically `2` (representing `+1`). -/
theorem horizDiff_zero_left {α : Type*} [DecidableEq α] {x y : List α} {j : ℕ}
    (hj : j < y.length) : horizDiff x y 0 j = 2 := by
  rw [horizDiff, editDistTable_zero_left (by omega), editDistTable_zero_left (by omega)]
  omega

/-- Left-column shifted vertical differences are identically `2` (representing `+1`). -/
theorem vertDiff_zero_right {α : Type*} [DecidableEq α] {x y : List α} {i : ℕ}
    (hi : i < x.length) : vertDiff x y i 0 = 2 :=
  vertDiff_eq_horizDiff x y i 0 ▸ horizDiff_zero_left hi

namespace FourRussiansTiling

/-- Single-cell diagonal increment `D(i + 1, j + 1) - D(i, j) ∈ {0, 1}` as a function of letter
equality and shifted incoming differences `hIn, vIn ∈ {0, 1, 2}`. -/
@[expose] def cellDiag (eq : Bool) (hIn vIn : ℕ) : ℕ :=
  if eq || decide (hIn = 0) || decide (vIn = 0) then 0 else 1

/-- Single-cell output bottom shifted horizontal difference `D(i + 1, j + 1) - D(i + 1, j) + 1`. -/
@[expose] def cellHOut (eq : Bool) (hIn vIn : ℕ) : ℕ :=
  cellDiag eq hIn vIn + 2 - vIn

/-- Single-cell output right shifted vertical difference `D(i + 1, j + 1) - D(i, j + 1) + 1`. -/
@[expose] def cellVOut (eq : Bool) (hIn vIn : ℕ) : ℕ :=
  cellDiag eq hIn vIn + 2 - hIn

end FourRussiansTiling

open FourRussiansTiling

/-- Exact single-cell bottom horizontal difference update. -/
theorem horizDiff_succ_eq {α : Type*} [DecidableEq α] {x y : List α} {i j : ℕ}
    (hi : i < x.length) (hj : j < y.length) :
    horizDiff x y (i + 1) j =
      cellHOut (decide (x[i] = y[j])) (horizDiff x y i j) (vertDiff x y i j) := by
  have hh := editDistTable_horiz_diff x y i j
  have hv := editDistTable_horiz_diff y x j i
  have hrec := editDistTable_succ_succ hi hj
  simp only [horizDiff, vertDiff, cellHOut, cellDiag, editDistTable_comm y x] at hv ⊢; grind

/-- Exact single-cell right vertical difference update. -/
theorem vertDiff_succ_eq {α : Type*} [DecidableEq α] {x y : List α} {i j : ℕ}
    (hi : i < x.length) (hj : j < y.length) :
    vertDiff x y i (j + 1) =
      cellVOut (decide (x[i] = y[j])) (horizDiff x y i j) (vertDiff x y i j) := by
  rw [vertDiff_eq_horizDiff, horizDiff_succ_eq hj hi]
  simp only [vertDiff_eq_horizDiff, cellVOut, cellHOut, cellDiag, eq_comm (a := y[j])]; grind

/-- Exact recovery of canonical `editDist Costs.unit x y` from the final-row shifted horizontal
differences `horizDiff x y |x| j`. -/
theorem editDist_eq_sum_horizDiff {α : Type*} [DecidableEq α] (x y : List α) :
    editDist Costs.unit x y =
      x.length + (∑ j ∈ Finset.range y.length, horizDiff x y x.length j) - y.length := by
  have h (k : ℕ) : editDistTable x y x.length k + k =
      x.length + ∑ j ∈ Finset.range k, horizDiff x y x.length j := by
    induction k with
    | zero => simpa [editDistTable_comm] using editDistTable_zero_left (x := y) (y := x) le_rfl
    | succ k ih =>
      have := editDistTable_horiz_diff x y x.length k
      rw [Finset.sum_range_succ, horizDiff]
      omega
  have := h y.length
  simp only [editDistTable, List.take_length] at this; omega

/-! ## Section 2: Exact `t × t` Block Transition Function and Tiling Equivalence -/

namespace FourRussiansTiling

/-- Output of advancing one differential row of width `t`. -/
structure RowStepResult (t : ℕ) where
  /-- Updated shifted horizontal differences across the `t` columns. -/
  hRow : Fin t → ℕ
  /-- Shifted vertical difference exiting the right edge of the row. -/
  vRight : ℕ

/-- Output of a `t × t` differential DP block transition. -/
structure BlockOutput (t : ℕ) where
  /-- Shifted horizontal differences along the bottom edge of the block. -/
  hOut : Fin t → ℕ
  /-- Shifted vertical differences along the right edge of the block. -/
  vOut : Fin t → ℕ

/-- Sweep the first `k ≤ t` columns of a single differential DP row. -/
@[expose] def rowStepPrefix {α : Type*} [DecidableEq α] {t : ℕ} (a : α) (v : Fin t → α)
    (hIn : Fin t → ℕ) (vLeft : ℕ) : (k : ℕ) → k ≤ t → RowStepResult t
  | 0, _ => ⟨hIn, vLeft⟩
  | k + 1, hk =>
    let prev := rowStepPrefix a v hIn vLeft k (Nat.le_of_succ_le hk)
    let c : Fin t := ⟨k, hk⟩
    let eq := decide (a = v c)
    let hOld := prev.hRow c
    ⟨Function.update prev.hRow c (cellHOut eq hOld prev.vRight),
      cellVOut eq hOld prev.vRight⟩

/-- Sweep the first `r ≤ t` rows of a `t × t` differential DP block. -/
@[expose] def blockTransitionPrefix {α : Type*} [DecidableEq α] {t : ℕ} (u v : Fin t → α)
    (hIn vIn : Fin t → ℕ) : (r : ℕ) → r ≤ t → BlockOutput t
  | 0, _ => ⟨hIn, fun _ => 0⟩
  | r + 1, hr =>
    let prev := blockTransitionPrefix u v hIn vIn r (Nat.le_of_succ_le hr)
    let rowIdx : Fin t := ⟨r, hr⟩
    let step := rowStepPrefix (u rowIdx) v prev.hOut (vIn rowIdx) t le_rfl
    ⟨step.hRow, Function.update prev.vOut rowIdx step.vRight⟩

/-- Exact Masek–Paterson `t × t` block transition mapping top/left shifted difference vectors
`(hIn, vIn)` and length-`t` substrings `(u, v)` to bottom/right shifted difference vectors
`(hOut, vOut)`. -/
@[expose] def blockTransition {α : Type*} [DecidableEq α] {t : ℕ} (u v : Fin t → α)
    (hIn vIn : Fin t → ℕ) : BlockOutput t :=
  blockTransitionPrefix u v hIn vIn t le_rfl

end FourRussiansTiling

private theorem rowStepPrefix_hRow_le_two {α : Type*} [DecidableEq α] {t : ℕ} (a : α)
    (v : Fin t → α) (hIn : Fin t → ℕ) (vLeft : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ t) (c : Fin t), c.val < k →
      (rowStepPrefix a v hIn vLeft k hk).hRow c ≤ 2
  | 0, _, _, hc => absurd hc (Nat.not_lt_zero _)
  | k + 1, hk, c, hc => by
    by_cases h : c = ⟨k, hk⟩
    · simp only [rowStepPrefix, h, Function.update_self, cellHOut, cellDiag]; grind
    · simpa only [rowStepPrefix, Function.update_of_ne h] using
        rowStepPrefix_hRow_le_two a v hIn vLeft k (Nat.le_of_succ_le hk) c (by grind)

/-- Output right-edge differences of `blockTransitionPrefix` always lie in `{0, 1, 2}`. -/
theorem blockTransitionPrefix_vOut_le_two {α : Type*} [DecidableEq α] {t : ℕ}
    (u v : Fin t → α) (hIn vIn : Fin t → ℕ) :
    ∀ (r : ℕ) (hr : r ≤ t) (i : Fin t),
      (blockTransitionPrefix u v hIn vIn r hr).vOut i ≤ 2
  | 0, _, _ => Nat.zero_le 2
  | r + 1, hr, i => by
    obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    by_cases h : i = ⟨r, hr⟩
    · simp only [blockTransitionPrefix, rowStepPrefix, h, Function.update_self, cellVOut,
        cellDiag]; grind
    · simpa only [blockTransitionPrefix, Function.update_of_ne h] using
        blockTransitionPrefix_vOut_le_two u v hIn vIn r (Nat.le_of_succ_le hr) i

/-- Output bottom differences of `blockTransition` always lie in `{0, 1, 2}`. -/
theorem blockTransition_hOut_le_two {α : Type*} [DecidableEq α] {t : ℕ} (u v : Fin t → α)
    (hIn vIn : Fin t → ℕ) (c : Fin t) :
    (blockTransition u v hIn vIn).hOut c ≤ 2 :=
  match t, c with
  | 0, c => c.elim0
  | t' + 1, c => rowStepPrefix_hRow_le_two _ _ _ _ (t' + 1) le_rfl c c.isLt

private theorem rowStepPrefix_eq_diffs {α : Type*} [DecidableEq α] {x y : List α}
    {i j₀ t : ℕ} (hi : i < x.length) (hj : j₀ + t ≤ y.length)
    (v : Fin t → α) (hv : ∀ c : Fin t, v c = y[j₀ + c.val]'(by omega))
    (hIn : Fin t → ℕ) (hh : ∀ c : Fin t, hIn c = horizDiff x y i (j₀ + c.val)) :
    ∀ (k : ℕ) (hk : k ≤ t),
      (∀ c : Fin t, (rowStepPrefix x[i] v hIn (vertDiff x y i j₀) k hk).hRow c =
        if c.val < k then horizDiff x y (i + 1) (j₀ + c.val)
        else horizDiff x y i (j₀ + c.val)) ∧
      (rowStepPrefix x[i] v hIn (vertDiff x y i j₀) k hk).vRight =
        vertDiff x y i (j₀ + k)
  | 0, _ => ⟨fun c => by simp [rowStepPrefix, hh], by simp [rowStepPrefix]⟩
  | k + 1, hk => by
    obtain ⟨ihH, ihV⟩ := rowStepPrefix_eq_diffs hi hj v hv hIn hh k (Nat.le_of_succ_le hk)
    have hOld := ihH ⟨k, hk⟩
    simp only [Nat.lt_irrefl, ↓reduceIte] at hOld
    refine ⟨fun c => ?_, by simpa only [rowStepPrefix, hOld, ihV, hv, ← Nat.add_assoc] using
        (vertDiff_succ_eq hi (by omega)).symm⟩
    by_cases h1 : c = ⟨k, hk⟩
    · subst h1
      simpa only [rowStepPrefix, Function.update_self, Nat.lt_succ_self, ↓reduceIte, hOld, ihV,
        hv] using (horizDiff_succ_eq hi (by omega)).symm
    · simp only [rowStepPrefix, Function.update_of_ne h1, ihH c]; grind

private theorem blockTransitionPrefix_eq_diffs {α : Type*} [DecidableEq α] {x y : List α}
    {i₀ j₀ t : ℕ} (hi : i₀ + t ≤ x.length) (hj : j₀ + t ≤ y.length)
    (u v : Fin t → α) (hu : ∀ r : Fin t, u r = x[i₀ + r.val]'(by omega))
    (hv : ∀ c : Fin t, v c = y[j₀ + c.val]'(by omega))
    (hIn vIn : Fin t → ℕ)
    (hh : ∀ c : Fin t, hIn c = horizDiff x y i₀ (j₀ + c.val))
    (hvi : ∀ r : Fin t, vIn r = vertDiff x y (i₀ + r.val) j₀) :
    ∀ (r : ℕ) (hr : r ≤ t),
      (∀ c : Fin t, (blockTransitionPrefix u v hIn vIn r hr).hOut c =
        horizDiff x y (i₀ + r) (j₀ + c.val)) ∧
      (∀ idx : Fin t, idx.val < r → (blockTransitionPrefix u v hIn vIn r hr).vOut idx =
        vertDiff x y (i₀ + idx.val) (j₀ + t))
  | 0, _ => ⟨fun c => by simpa only [blockTransitionPrefix, Nat.add_zero] using hh c,
      fun _ hlt => absurd hlt (Nat.not_lt_zero _)⟩
  | r + 1, hr => by
    obtain ⟨ihH, ihV⟩ :=
      blockTransitionPrefix_eq_diffs hi hj u v hu hv hIn vIn hh hvi r (Nat.le_of_succ_le hr)
    have hrow := rowStepPrefix_eq_diffs (i := i₀ + r) (j₀ := j₀) (by omega) hj v hv _ ihH t le_rfl
    refine ⟨fun c => by simpa only [blockTransitionPrefix, hu, hvi, c.isLt, ↓reduceIte,
        Nat.add_assoc] using hrow.1 c, fun idx hidx => ?_⟩
    by_cases hir : idx = ⟨r, hr⟩
    · subst hir
      simpa only [blockTransitionPrefix, Function.update_self, hu, hvi] using hrow.2
    · simpa only [blockTransitionPrefix, Function.update_of_ne hir] using ihV idx (by grind)

/-- **Exact `t × t` block transition theorem:** On any `t × t` subgrid `[i₀, i₀ + t] × [j₀, j₀ + t]`
of the canonical `editDistTable x y`, `blockTransition` recovers the exact bottom horizontal and
right vertical shifted differences from the top/left differences and length-`t` substrings alone. -/
theorem blockTransition_eq_diffs {α : Type*} [DecidableEq α] {x y : List α}
    {i₀ j₀ t : ℕ} (hi : i₀ + t ≤ x.length) (hj : j₀ + t ≤ y.length)
    (u v : Fin t → α) (hu : ∀ r : Fin t, u r = x[i₀ + r.val]'(by omega))
    (hv : ∀ c : Fin t, v c = y[j₀ + c.val]'(by omega))
    (hIn vIn : Fin t → ℕ)
    (hh : ∀ c : Fin t, hIn c = horizDiff x y i₀ (j₀ + c.val))
    (hvi : ∀ r : Fin t, vIn r = vertDiff x y (i₀ + r.val) j₀) :
    (∀ c : Fin t, (blockTransition u v hIn vIn).hOut c =
      horizDiff x y (i₀ + t) (j₀ + c.val)) ∧
    (∀ r : Fin t, (blockTransition u v hIn vIn).vOut r =
      vertDiff x y (i₀ + r.val) (j₀ + t)) := by
  obtain ⟨hH, hV⟩ := blockTransitionPrefix_eq_diffs hi hj u v hu hv hIn vIn hh hvi t le_rfl
  exact ⟨hH, fun r => hV r r.isLt⟩

namespace FourRussiansTiling

/-- Number of `t`-column blocks `⌈n / t⌉ = (n + t - 1) / t` (equals `0` when `n = 0`, `t ≥ 1`). -/
@[expose] def colBlocks (t n : ℕ) : ℕ :=
  (n + t - 1) / t

/-- Padded block columns always cover `n` whenever `t ≥ 1`. -/
theorem le_colBlocks_mul {t n : ℕ} (ht : 1 ≤ t) : n ≤ colBlocks t n * t := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  · simp only [colBlocks, Nat.mul_comm _ t]; stride_omega

/-- Target string padded on the right with `0` to exact block multiple `colBlocks t |y| * t`. -/
@[expose] def padTarget (σ : ℕ) (hσ : 1 ≤ σ) (t : ℕ) (y : List (Fin σ)) : List (Fin σ) :=
  y ++ List.replicate (colBlocks t y.length * t - y.length) ⟨0, hσ⟩

end FourRussiansTiling

/-- Padded block column width exceeds `n` by at most `t`. -/
theorem colBlocks_mul_le {t n : ℕ} : colBlocks t n * t ≤ n + t := by
  unfold colBlocks
  stride_omega

/-- Number of column blocks is bounded by `n` whenever `t ≥ 1`. -/
theorem colBlocks_le {t n : ℕ} (ht : 1 ≤ t) : colBlocks t n ≤ n :=
  Nat.add_sub_one_div_le n ht

/-- Exact length of the block-padded target string `padTarget`. -/
theorem length_padTarget {σ t : ℕ} (hσ : 1 ≤ σ) (ht : 1 ≤ t) (y : List (Fin σ)) :
    (padTarget σ hσ t y).length = colBlocks t y.length * t := by
  have := le_colBlocks_mul (n := y.length) ht
  simp only [padTarget, List.length_append, List.length_replicate]; omega

/-- Indexing into `padTarget` returns `y[j]` for `j < y.length` and `0` in the padding suffix. -/
theorem padTarget_getElem {σ t : ℕ} (hσ : 1 ≤ σ) (y : List (Fin σ))
    {j : ℕ} (hj : j < (padTarget σ hσ t y).length) :
    (padTarget σ hσ t y)[j] = if h : j < y.length then y[j]'h else ⟨0, hσ⟩ := by
  simp only [padTarget] at hj ⊢
  split_ifs with h <;> simp [List.getElem_append, h]

/-- Padding `y` on the right leaves all horizontal differences at columns `j < |y|` unchanged. -/
theorem horizDiff_padTarget {σ t : ℕ} (hσ : 1 ≤ σ) (x y : List (Fin σ))
    {i j : ℕ} (hj : j < y.length) :
    horizDiff x (padTarget σ hσ t y) i j = horizDiff x y i j := by
  simp only [horizDiff, editDistTable, padTarget,
    List.take_append_of_le_length (by omega : j + 1 ≤ y.length),
    List.take_append_of_le_length (by omega : j ≤ y.length)]

namespace FourRussiansTiling

/-- State after sweeping a prefix of `t × t` blocks along one block row. -/
structure TileRowResult (Q t : ℕ) where
  /-- Packed shifted horizontal differences for all `Q` column blocks. -/
  hBlocks : Fin Q → Fin t → ℕ
  /-- Shifted vertical difference vector exiting the right edge of the last swept block. -/
  vRight : Fin t → ℕ

/-- Sweep one block row of `k ≤ Q` adjacent `t × t` blocks across `yPad`, updating the packed row
of horizontal block vectors and threading the vertical boundary vector across blocks. -/
@[expose] def tileBlockRow {α : Type*} [DecidableEq α] {t Q : ℕ} (u : Fin t → α)
    (vBlocks : Fin Q → Fin t → α) (hBlocks : Fin Q → Fin t → ℕ) :
    (k : ℕ) → k ≤ Q → TileRowResult Q t
  | 0, _ => ⟨hBlocks, fun _ => 2⟩
  | k + 1, hk =>
    let prev := tileBlockRow u vBlocks hBlocks k (Nat.le_of_succ_le hk)
    let q : Fin Q := ⟨k, hk⟩
    let out := blockTransition u (vBlocks q) (prev.hBlocks q) prev.vRight
    ⟨Function.update prev.hBlocks q out.hOut, out.vOut⟩

/-- Sweep `p ≤ P` block rows of `Q` blocks each. -/
@[expose] def tileAllBlockRows {α : Type*} [DecidableEq α] {t P Q : ℕ}
    (uBlocks : Fin P → Fin t → α) (vBlocks : Fin Q → Fin t → α) :
    (p : ℕ) → p ≤ P → (Fin Q → Fin t → ℕ)
  | 0, _ => fun _ _ => 2
  | p + 1, hp =>
    let prev := tileAllBlockRows uBlocks vBlocks p (Nat.le_of_succ_le hp)
    (tileBlockRow (uBlocks ⟨p, hp⟩) vBlocks prev Q le_rfl).hBlocks

/-- Sweep `r` remaining single rows starting from row `i₀` across `y`. -/
@[expose] def sweepRemainderRows {α : Type*} [DecidableEq α] (x y : List α) (i₀ : ℕ)
    (hInit : Fin y.length → ℕ) : (r : ℕ) → i₀ + r ≤ x.length → (Fin y.length → ℕ)
  | 0, _ => hInit
  | r + 1, hr =>
    let prev := sweepRemainderRows x y i₀ hInit r (by omega)
    let a := x[i₀ + r]'(by omega)
    let v : Fin y.length → α := fun j => y[j.val]
    (rowStepPrefix a v prev 2 y.length le_rfl).hRow

end FourRussiansTiling

private theorem tileBlockRow_eq_diffs {α : Type*} [DecidableEq α] {x yPad : List α}
    {t Q p : ℕ} (hp : (p + 1) * t ≤ x.length) (hQ : yPad.length = Q * t)
    (u : Fin t → α) (hu : ∀ r : Fin t, u r = x[p * t + r.val]'(by nlinarith [r.isLt]))
    (vBlocks : Fin Q → Fin t → α)
    (hv : ∀ (q : Fin Q) (c : Fin t), vBlocks q c = yPad[q.val * t + c.val]'(by
      have hq : q.val + 1 ≤ Q := q.isLt
      nlinarith [c.isLt]))
    (hBlocks : Fin Q → Fin t → ℕ)
    (hh : ∀ (q : Fin Q) (c : Fin t), hBlocks q c = horizDiff x yPad (p * t) (q.val * t + c.val)) :
    ∀ (k : ℕ) (hk : k ≤ Q),
      (∀ (q : Fin Q) (c : Fin t), (tileBlockRow u vBlocks hBlocks k hk).hBlocks q c =
        if q.val < k then horizDiff x yPad ((p + 1) * t) (q.val * t + c.val)
        else horizDiff x yPad (p * t) (q.val * t + c.val)) ∧
      (∀ r : Fin t, (tileBlockRow u vBlocks hBlocks k hk).vRight r =
        vertDiff x yPad (p * t + r.val) (k * t))
  | 0, _ => ⟨fun q c => by simp [tileBlockRow, hh], fun r => by
      simpa only [tileBlockRow, zero_mul] using (vertDiff_zero_right (by stride_omega)).symm⟩
  | k + 1, hk => by
    obtain ⟨ihH, ihV⟩ :=
      tileBlockRow_eq_diffs hp hQ u hu vBlocks hv hBlocks hh k (Nat.le_of_succ_le hk)
    have hOld (c : Fin t) := ihH ⟨k, hk⟩ c
    simp only [Nat.lt_irrefl, ↓reduceIte] at hOld
    obtain ⟨hblkH, hblkV⟩ := blockTransition_eq_diffs (x := x) (y := yPad) (i₀ := p * t)
      (j₀ := k * t) (by nlinarith) (by nlinarith) u (vBlocks ⟨k, hk⟩) hu (hv ⟨k, hk⟩) _ _ hOld ihV
    refine ⟨fun q c => ?_, fun r => by simpa only [tileBlockRow, add_mul, one_mul] using hblkV r⟩
    by_cases h1 : q = ⟨k, hk⟩
    · subst h1
      simpa only [tileBlockRow, Function.update_self, Nat.lt_succ_self, ↓reduceIte,
        Nat.add_mul, one_mul] using hblkH c
    · simp only [tileBlockRow, Function.update_of_ne h1, ihH q c]; grind

/-- Sweeping `p` block rows of `Q` `t × t` blocks yields the exact shifted horizontal differences on
row `p * t` across `yPad`. -/
theorem tileAllBlockRows_eq_diffs {α : Type*} [DecidableEq α] {x yPad : List α}
    {t P Q : ℕ} (hP : P * t ≤ x.length) (hQ : yPad.length = Q * t)
    (uBlocks : Fin P → Fin t → α)
    (hu : ∀ (p : Fin P) (r : Fin t), uBlocks p r = x[p.val * t + r.val]'(by stride_omega))
    (vBlocks : Fin Q → Fin t → α)
    (hv : ∀ (q : Fin Q) (c : Fin t), vBlocks q c = yPad[q.val * t + c.val]'(by stride_omega)) :
    ∀ (p : ℕ) (hp : p ≤ P) (q : Fin Q) (c : Fin t),
      tileAllBlockRows uBlocks vBlocks p hp q c = horizDiff x yPad (p * t) (q.val * t + c.val)
  | 0, _, q, c => by
    simpa only [tileAllBlockRows, zero_mul] using (horizDiff_zero_left (by stride_omega)).symm
  | p + 1, hp, q, c => by
    obtain ⟨hrowH, _⟩ := tileBlockRow_eq_diffs (p := p) (by nlinarith) hQ (uBlocks ⟨p, hp⟩)
      (hu ⟨p, hp⟩) vBlocks hv _
      (tileAllBlockRows_eq_diffs hP hQ uBlocks hu vBlocks hv p (Nat.le_of_succ_le hp)) Q le_rfl
    simpa only [tileAllBlockRows, q.isLt, ↓reduceIte] using hrowH q c

/-- Sweeping `r` remainder rows from row `i₀` yields the exact shifted horizontal differences on
row `i₀ + r`. -/
theorem sweepRemainderRows_eq_diffs {α : Type*} [DecidableEq α] (x y : List α)
    (i₀ : ℕ) (hInit : Fin y.length → ℕ)
    (hH : ∀ j : Fin y.length, hInit j = horizDiff x y i₀ j.val) :
    ∀ (r : ℕ) (hr : i₀ + r ≤ x.length) (j : Fin y.length),
      sweepRemainderRows x y i₀ hInit r hr j = horizDiff x y (i₀ + r) j.val
  | 0, _, j => by simpa only [sweepRemainderRows, Nat.add_zero] using hH j
  | r + 1, hr, j => by
    obtain ⟨hstepH, _⟩ := rowStepPrefix_eq_diffs (x := x) (y := y) (i := i₀ + r) (j₀ := 0)
      (by omega) (by simp) (fun j' : Fin y.length => y[j'.val]) (fun _ => by simp) _
      (fun j' => by simpa only [Nat.zero_add] using
        sweepRemainderRows_eq_diffs x y i₀ hInit hH r (by omega) j') y.length le_rfl
    simpa only [sweepRemainderRows,
      (vertDiff_zero_right (x := x) (y := y) (i := i₀ + r) (by omega)).symm,
      j.isLt, ↓reduceIte, Nat.zero_add, Nat.add_assoc] using hstepH j

/-! ## Section 3: Radix Encoding and Decoding Bridges for Block Lookup Tables -/

/-- Decode the `i`-th symbol in `Fin σ` from a base-`σ` packed substring word. -/
@[expose] def decodeSym (σ : ℕ) (hσ : 1 ≤ σ) {t : ℕ} (code : ℕ) (i : Fin t) : Fin σ :=
  ⟨code / σ ^ i.val % σ, Nat.mod_lt _ hσ⟩

/-- Decode the `i`-th shifted difference in `{0, 1, 2}` from a base-`3` packed difference word. -/
@[expose] def decodeDiff {t : ℕ} (code : ℕ) (i : Fin t) : ℕ :=
  code / 3 ^ i.val % 3

/-- Packed base-`3` bottom-edge output of `blockTransition` on encoded inputs. -/
@[expose] def encodedBlockHOut (σ : ℕ) (hσ : 1 ≤ σ) (t uCode vCode hInCode vInCode : ℕ) : ℕ :=
  let out := blockTransition (t := t) (decodeSym σ hσ uCode) (decodeSym σ hσ vCode)
    (decodeDiff hInCode) (decodeDiff vInCode)
  packRadix 3 t fun c => if hc : c < t then out.hOut ⟨c, hc⟩ else 0

/-- Packed base-`3` right-edge output of `blockTransition` on encoded inputs. -/
@[expose] def encodedBlockVOut (σ : ℕ) (hσ : 1 ≤ σ) (t uCode vCode hInCode vInCode : ℕ) : ℕ :=
  let out := blockTransition (t := t) (decodeSym σ hσ uCode) (decodeSym σ hσ vCode)
    (decodeDiff hInCode) (decodeDiff vInCode)
  packRadix 3 t fun r => if hr : r < t then out.vOut ⟨r, hr⟩ else 0

/-- Flat lookup-table index for a quadruple `(uCode, vCode, hInCode, vInCode)`. -/
@[expose] def flatBlockIdx (σ t uCode vCode hInCode vInCode : ℕ) : ℕ :=
  ((uCode * σ ^ t + vCode) * 3 ^ t + hInCode) * 3 ^ t + vInCode

/-- Flat block indices lie strictly below `(3 ^ t * σ ^ t)²`. -/
theorem flatBlockIdx_lt {σ t uCode vCode hInCode vInCode : ℕ}
    (hu : uCode < σ ^ t) (hv : vCode < σ ^ t) (hh : hInCode < 3 ^ t) (hvi : vInCode < 3 ^ t) :
    flatBlockIdx σ t uCode vCode hInCode vInCode < (3 ^ t * σ ^ t) * (3 ^ t * σ ^ t) := by
  have h1 : uCode * σ ^ t + vCode < σ ^ t * σ ^ t := by nlinarith
  have h2 : (uCode * σ ^ t + vCode) * 3 ^ t + hInCode < (σ ^ t * σ ^ t) * 3 ^ t := by nlinarith
  dsimp only [flatBlockIdx]; nlinarith

/-- Decoding a flat block index below `(3 ^ t * σ ^ t)²` recovers valid bounded components. -/
theorem flatBlockIdx_decode {σ t idx : ℕ}
    (hidx : idx < (3 ^ t * σ ^ t) * (3 ^ t * σ ^ t)) :
    let p3 := 3 ^ t
    let ps := σ ^ t
    let vInCode := idx % p3
    let q1 := idx / p3
    let hInCode := q1 % p3
    let q2 := q1 / p3
    let vCode := q2 % ps
    let uCode := q2 / ps
    uCode < ps ∧ vCode < ps ∧ hInCode < p3 ∧ vInCode < p3 ∧
      flatBlockIdx σ t uCode vCode hInCode vInCode = idx := by
  have hp3 : 0 < 3 ^ t := Nat.pow_pos (by decide)
  have hps : 0 < σ ^ t := Nat.pos_of_ne_zero fun h => by simp [h] at hidx
  refine ⟨?_, Nat.mod_lt _ hps, Nat.mod_lt _ hp3, Nat.mod_lt _ hp3, ?_⟩
  · rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity)]
    nlinarith
  · simp only [flatBlockIdx, Nat.div_add_mod']

/-- Round-trip decoding of `flatBlockIdx` recovers the four component codes. -/
theorem flatBlockIdx_decode_eq {σ t uC vC hInC vInC : ℕ}
    (hv : vC < σ ^ t) (hh : hInC < 3 ^ t) (hvi : vInC < 3 ^ t) :
    let idx := flatBlockIdx σ t uC vC hInC vInC
    idx % 3 ^ t = vInC ∧ idx / 3 ^ t % 3 ^ t = hInC ∧
      idx / 3 ^ t / 3 ^ t % σ ^ t = vC ∧ idx / 3 ^ t / 3 ^ t / σ ^ t = uC := by
  have hdiv {a b m : ℕ} (hb : b < m) : (a * m + b) / m = a := by stride_omega
  simp only [flatBlockIdx, hdiv hvi, hdiv hh, hdiv hv, Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt hvi, Nat.mod_eq_of_lt hh, Nat.mod_eq_of_lt hv, and_self]

/-- Every Horner prefix of `flatBlockIdx` is bounded by the final flat index. -/
theorem flatBlockIdx_prefix_le (σ t uC vC hInC vInC : ℕ) :
    uC * σ ^ t ≤ flatBlockIdx σ t uC vC hInC vInC ∧
    uC * σ ^ t + vC ≤ flatBlockIdx σ t uC vC hInC vInC ∧
    (uC * σ ^ t + vC) * 3 ^ t ≤ flatBlockIdx σ t uC vC hInC vInC ∧
    (uC * σ ^ t + vC) * 3 ^ t + hInC ≤ flatBlockIdx σ t uC vC hInC vInC ∧
    ((uC * σ ^ t + vC) * 3 ^ t + hInC) * 3 ^ t ≤ flatBlockIdx σ t uC vC hInC vInC := by
  have hp3 : 1 ≤ 3 ^ t := Nat.one_le_pow t 3 (by decide)
  have h5 := Nat.le_add_right (((uC * σ ^ t + vC) * 3 ^ t + hInC) * 3 ^ t) vInC
  have h4 := (Nat.le_mul_of_pos_right _ hp3).trans h5
  have h3 := (Nat.le_add_right _ hInC).trans h4
  have h2 := (Nat.le_mul_of_pos_right _ hp3).trans h3
  exact ⟨(Nat.le_add_right _ vC).trans h2, h2, h3, h4, h5⟩

end Cslib.Algorithms.WordRAM.EditDistance
