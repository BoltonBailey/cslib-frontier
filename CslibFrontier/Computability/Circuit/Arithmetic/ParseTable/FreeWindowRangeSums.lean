/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.FreeWindowRanges
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import CslibFrontier.Foundations.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Total length of the free-window slices over all lanes

`WindowConfig.ranges` gives each lane of `twoLow` literals an advice slice for its links, an
advice slice for its gates, and a part of the query slice. One lane's slices can be long, but
consecutive lanes cover consecutive literals, so their slices mostly follow one another. This
file bounds the sum of each slice length over the first `N` lanes, which is the total work of
copying the windows.

The query bound telescopes the lane's position in the query slice with
`Finset.sum_range_tsub`. The link and gate bounds charge a lane to the advance of a bounded
cursor, plus a constant per lane, with `Cslib.ForMathlib.Fin.sum_le_of_add_le_shift`. The
cursors are the start of the next lane's link slice and the start of the gate slice `nVal` lanes
later. One lane later, the first vertex `vertBound` may have grown by less than the lane's
literal count, since within a row it grows by one per twelve literals. Lane `i + nVal` starts
`twoLow` rows of `nVal` literals after lane `i`, at the same place in its row, so its first
vertex is larger by `twoLow * (nVal / 24)`, which covers the lane's gates.

## Main results

* `WindowConfig.sum_ranges_lenL_le`: the link slices total at most `adviceLen + 4 * N`.
* `WindowConfig.sum_ranges_qLen_le`: the query parts total at most `qSpan`.
* `WindowConfig.sum_ranges_lenG_le`: if `twoLow ≤ gOff`, the gate slices total at most
  `nVal * adviceLen + 2 * N`.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.WindowConfig

open Cslib.WordRAM

section Lanes

variable (c : WindowConfig) (argTbl gateTbl : List (ℕ × ℕ))

private theorem ranges_first_mono : Monotone fun i => (c.ranges argTbl gateTbl i).first :=
  fun _ _ h => min_le_min_left _ (Nat.sub_le_sub_right (Nat.mul_le_mul_right _ h) _)

-- Consecutive lanes partition the literal interval, with empty windows in the padding.
private theorem ranges_first_add_count (i : ℕ) :
    (c.ranges argTbl gateTbl i).first + (c.ranges argTbl gateTbl i).count =
      (c.ranges argTbl gateTbl (i + 1)).first := by
  simp only [ranges, Nat.add_one_mul]
  omega

private theorem ranges_count_le (i : ℕ) : (c.ranges argTbl gateTbl i).count ≤ c.twoLow := by
  simp only [ranges]
  omega

end Lanes

/-- The link slices of the first `N` lanes have total length at most `adviceLen + 4 * N`. -/
theorem sum_ranges_lenL_le (c : WindowConfig) (argTbl gateTbl : List (ℕ × ℕ)) (N : ℕ) :
    ∑ ℓ : Fin N, (c.ranges argTbl gateTbl ℓ).lenL ≤ c.adviceLen + 4 * N := by
  let start (i : ℕ) := (c.ranges argTbl gateTbl i).first / 8 - c.kOff + 1
  let stop (i : ℕ) := (c.ranges argTbl gateTbl i).first / 8 +
    (((c.ranges argTbl gateTbl i).first + (c.ranges argTbl gateTbl i).count + 7) / 8 -
      (c.ranges argTbl gateTbl i).first / 8) - c.kOff
  let cursor (i : ℕ) :=
    min c.adviceLen (2 * (FindLeafLoop.offset argTbl (start i) - 2) - c.zPad)
  let cost (i : ℕ) :=
    min c.adviceLen (2 * FindLeafLoop.offset argTbl (stop i) - c.zPad) - cursor i
  refine (Cslib.ForMathlib.Fin.sum_le_of_add_le_shift cursor cost N (B := c.adviceLen) (K := 1)
    (a := 4) (fun _ _ => min_le_left ..) ?_).trans_eq (by rw [one_mul])
  intro i _
  have mono : (c.ranges argTbl gateTbl i).first ≤ (c.ranges argTbl gateTbl (i + 1)).first :=
    ranges_first_mono c argTbl gateTbl (Nat.le_add_right i 1)
  have lower := FindLeafLoop.offset_mono argTbl
    (show start i ≤ start (i + 1) by dsimp only [start]; omega)
  have upper := FindLeafLoop.offset_mono argTbl (show stop i ≤ start (i + 1) by
    dsimp only [start, stop]
    rw [ranges_first_add_count]
    omega)
  dsimp only [cost, cursor]
  omega

/-- The query parts of the first `N` lanes have total length at most `qSpan`. -/
theorem sum_ranges_qLen_le (c : WindowConfig) (argTbl gateTbl : List (ℕ × ℕ)) (N : ℕ) :
    ∑ ℓ : Fin N, (c.ranges argTbl gateTbl ℓ).qLen ≤ c.qSpan := by
  let pos (i : ℕ) := min (c.ranges argTbl gateTbl i).first (c.qBase + c.qSpan) - c.qBase
  have mono : Monotone pos := fun _ _ h =>
    Nat.sub_le_sub_right (min_le_min_right _ (ranges_first_mono c argTbl gateTbl h)) _
  calc ∑ ℓ : Fin N, (c.ranges argTbl gateTbl ℓ).qLen
      ≤ ∑ i ∈ Finset.range N, (pos (i + 1) - pos i) := by
        rw [Fin.sum_univ_eq_sum_range (fun i => (c.ranges argTbl gateTbl i).qLen)]
        refine Finset.sum_le_sum fun i _ => ?_
        change min ((c.ranges argTbl gateTbl i).first + (c.ranges argTbl gateTbl i).count)
          (c.qBase + c.qSpan) - max (c.ranges argTbl gateTbl i).first c.qBase ≤ _
        rw [ranges_first_add_count]
        dsimp only [pos]
        omega
    _ = pos N - pos 0 := Finset.sum_range_tsub mono N
    _ ≤ c.qSpan := by dsimp only [pos]; omega

/-- If lane `i` starts after `litBase` and lane `i + nVal` starts before `mLit`, then lane
`i + nVal` starts `twoLow` rows of `nVal` literals later, at the same place in its row, so its
first vertex is larger by `twoLow * (nVal / 24)`. -/
private theorem vertBound_ranges_first_add (c : WindowConfig) (argTbl gateTbl : List (ℕ × ℕ))
    (i : ℕ) (hn : 0 < c.nVal) (hpos : c.litBase < (c.ranges argTbl gateTbl i).first)
    (hlast : (c.ranges argTbl gateTbl (i + c.nVal)).first ≠ c.mLit) :
    vertBound c.litBase c.nVal c.headLen (c.ranges argTbl gateTbl (i + c.nVal)).first =
      vertBound c.litBase c.nVal c.headLen (c.ranges argTbl gateTbl i).first +
        c.twoLow * (c.nVal / 24) := by
  have shift : (c.ranges argTbl gateTbl (i + c.nVal)).first - c.litBase =
      (c.ranges argTbl gateTbl i).first - c.litBase + c.nVal * c.twoLow := by
    simp only [ranges, Nat.add_mul] at hlast hpos ⊢
    omega
  unfold vertBound
  dsimp only
  rw [shift, Nat.add_mul_div_left _ _ hn, Nat.add_mul_mod_self_left, Nat.add_mul]
  omega

/-- If `twoLow ≤ gOff`, so that a lane before the first circuit gate has a gate slice of length
at most two, the gate slices of the first `N` lanes have total length at most
`nVal * adviceLen + 2 * N`. -/
theorem sum_ranges_lenG_le (c : WindowConfig) (argTbl gateTbl : List (ℕ × ℕ)) (N : ℕ)
    (hGOff : c.twoLow ≤ c.gOff) :
    ∑ ℓ : Fin N, (c.ranges argTbl gateTbl ℓ).lenG ≤ c.nVal * c.adviceLen + 2 * N := by
  let gate (i : ℕ) :=
    vertBound c.litBase c.nVal c.headLen (c.ranges argTbl gateTbl i).first - c.inputs
  let base (i : ℕ) :=
    min c.adviceLen (2 * (FindLeafLoop.offset gateTbl (gate i - c.gOff + 1) - 1) - c.zPad)
  let stop (i : ℕ) := min c.adviceLen (2 * FindLeafLoop.offset gateTbl
    (gate i + ((c.ranges argTbl gateTbl i).count + 1) - c.gOff) - c.zPad)
  -- The cursor is all of the advice at the final literal, so each lane `i` with lane `i + nVal`
  -- at the final literal is charged to all remaining advice. Before the first circuit gate the
  -- cursor is zero, even when the table begins with empty leaves.
  let cursor (i : ℕ) := if (c.ranges argTbl gateTbl i).first = c.mLit then c.adviceLen
    else if gate i = 0 then 0 else base i
  have slice (i j : ℕ)
      (h : gate i + (c.ranges argTbl gateTbl i).count - c.gOff ≤ gate j - c.gOff) :
      stop i - base i + base i ≤ base j + 2 := by
    have := FindLeafLoop.offset_mono gateTbl
      (show gate i - c.gOff + 1 ≤ gate j - c.gOff + 1 by omega)
    have := FindLeafLoop.offset_mono gateTbl
      (show gate i + ((c.ranges argTbl gateTbl i).count + 1) - c.gOff ≤ gate j - c.gOff + 1 by
        omega)
    dsimp only [stop, base]
    omega
  refine Cslib.ForMathlib.Fin.sum_le_of_add_le_shift cursor (fun i => stop i - base i) N
    (fun i _ => by unfold cursor base; split_ifs <;> omega) fun i _ => ?_
  have hcount := ranges_count_le c argTbl gateTbl i
  by_cases done : (c.ranges argTbl gateTbl i).first = c.mLit
  · have := slice i i (by
      have : (c.ranges argTbl gateTbl i).count = 0 := by simp only [ranges] at done ⊢; omega
      omega)
    have later : (c.ranges argTbl gateTbl (i + c.nVal)).first = c.mLit :=
      le_antisymm (min_le_left ..)
        (done.ge.trans (ranges_first_mono c argTbl gateTbl (Nat.le_add_right ..)))
    simp only [cursor, done, later, ↓reduceIte]
    omega
  by_cases hg : gate i = 0
  · -- Before the first circuit gate, both ends of the slice query at most the first leaf.
    have := slice i i (by omega)
    simp only [cursor, done, hg, ↓reduceIte]
    omega
  by_cases hl : (c.ranges argTbl gateTbl (i + c.nVal)).first = c.mLit
  · simp only [cursor, done, hg, hl, ↓reduceIte, stop, base]
    omega
  -- With no vertex per row, every lane would sit before the first circuit gate.
  have hrow : 0 < c.nVal / 24 := Nat.pos_of_ne_zero fun h => hg (by simp [gate, vertBound, h])
  -- Moving by nVal lanes advances exactly twoLow rows; every full row supplies a vertex.
  have step : gate i + (c.ranges argTbl gateTbl i).count ≤ gate (i + c.nVal) := by
    have firstPos : c.litBase < (c.ranges argTbl gateTbl i).first := by
      by_contra! h
      exact hg (by simp [gate, vertBound, Nat.sub_eq_zero_of_le h])
    have hvb := vertBound_ranges_first_add c argTbl gateTbl i (by omega) firstPos hl
    have hmul := Nat.le_mul_of_pos_right c.twoLow hrow
    dsimp only [gate] at hg ⊢
    omega
  simp only [cursor, done, hg, hl, show gate (i + c.nVal) ≠ 0 by omega, ↓reduceIte]
  exact slice _ _ (by omega)

/-! ### Checked witnesses for the guard of `sum_ranges_lenG_le` -/

/-- Three lanes of one literal, one literal per row, four advice words, and the given `gOff`;
every other word is zero. Use it with `argTbl = []` and `gateTbl = [(1, 0)]`. -/
private def guardConfig (gOff : ℕ) : WindowConfig where
  winConstPtr := 0
  winConstLen := 0
  mLit := 3
  pad := 0
  twoLow := 1
  adviceLen := 4
  litBase := 0
  nVal := 1
  headLen := 0
  inputs := 0
  gOff := gOff
  kOff := 0
  zPad := 0
  dSub1 := 0
  twoPowDSub1 := 0
  gateTblPtr := 0
  argTblPtr := 0
  qBase := 0
  qSpan := 0
  mBase := 0

/-- At the boundary `twoLow = gOff` admitted by the guard, lane zero lies before the first
circuit gate, yet its gate slice has two words. -/
private example : (guardConfig 1).twoLow = (guardConfig 1).gOff ∧
    ((guardConfig 1).ranges [] [(1, 0)] 0).first = 0 ∧
    ((guardConfig 1).ranges [] [(1, 0)] 0).first < (guardConfig 1).mLit ∧
    ((guardConfig 1).ranges [] [(1, 0)] 0).count = 1 ∧
    ((guardConfig 1).ranges [] [(1, 0)] 0).lenG = 2 := by
  decide

/-- Without the guard the bound fails: at `gOff = 0 < twoLow` the gate slices of the three lanes
total twelve words, more than the bound `nVal * adviceLen + 2 * 3 = 10`. -/
private example : ∑ ℓ : Fin 3, ((guardConfig 0).ranges [] [(1, 0)] ℓ).lenG = 12 ∧
    (guardConfig 0).nVal * (guardConfig 0).adviceLen + 2 * 3 = 10 := by
  decide

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.WindowConfig
