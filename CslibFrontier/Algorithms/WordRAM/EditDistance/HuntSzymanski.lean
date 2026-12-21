/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.EditDistance.HuntSzymanski
public import CslibFrontier.Algorithms.WordRAM.EditDistance
public import CslibFrontier.Computability.WordRAM.ListOutput
public import Mathlib.Data.Nat.Log
import CslibFrontier.Algorithms.WordRAM.BinarySearch
import CslibFrontier.Algorithms.WordRAM.MergeSort
import CslibFrontier.Computability.WordRAM.Notation -- shake: keep
import CslibFrontier.Computability.WordRAM.SymbolicExec.ListLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec.StructFrame
import CslibFrontier.Computability.WordRAM.Width
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Tactic.Linarith

/-!
# Hunt–Szymanski Sparse Longest Common Subsequence on the Word RAM

A width-blind, deterministic (`¬ReadsWidth`, `IsRandFree`) `Basis.standard` Word-RAM
implementation of the sparse longest-common-subsequence algorithm of
[Hunt and Szymanski][HuntSzymanski1977] (surveyed in [Apostolico][Apostolico1997]) over
arbitrary word sequences `I : WordSeqPair`, reusing the canonical encoding `WordSeqPair.encode`,
the canonical optimum `Cslib.Algorithms.Lean.EditDistance.lcsLength`, the pure sparse traversal
`Cslib.Algorithms.Lean.EditDistance.huntSzymanskiLCS`, stable key-indexed merge sort
`Cslib.Algorithms.WordRAM.MergeSort.mergeSortPerm`, and bisection
`Cslib.Algorithms.WordRAM.BinarySearch.bisectCode`.

## Algorithm and complexity

Given `x = I.src` (length `m`), `y = I.tgt` (length `n`), and `r = matchPairs x y`:

1. **Preprocess `y`:** Run `MergeSort.mergeSortPerm` on `y` to obtain a permutation `perm` of
   `0 .. n - 1` sorted stably by `y[j]` (ascending key, strictly ascending index within equal
   keys) in `52 · n · ⌈log₂ n⌉ + 5 · n + 7` instructions.
2. **Sparse match traversal:** Reuse the merge scratch buffer as the threshold array `thresh`,
   alongside a `link` array of raw pool addresses and an append-only 2-word linked-node pool
   (`(letter, prevPtr)`). For each `i < m`:
   * Locate the contiguous equal-key slice `[matchLo, matchHi)` of `perm` matching `x[i]` via two
     calls to `BinarySearch.bisectCode` (`y[perm[mid]] < x[i]` and `y[perm[mid]] ≤ x[i]`, tested
     without overflow as `¬(x[i] < y[perm[mid]])`) in `O(log n)` instructions.
   * Scan `matchHi - 1` down to `matchLo`—visiting `matchList x[i] y` in strictly decreasing
     order—and for each match `j`, locate its threshold position `lo` in `thresh[0 .. threshLen)`
     via `BinarySearch.bisectCode`, append a `(x[i], prevPtr)` node to the pool, and update
     `thresh[lo] := j` and `link[lo] := nodePtr`.
3. **Traceback:** Starting from `link[threshLen - 1]`, follow the linked node chain backward to
   write `[threshLen] ++ huntSzymanskiLCS x y` at `out`.

Every memory read/write, comparison, bisection step, sort pass, node allocation, traceback copy,
and final `halt` is charged by the Word-RAM semantics. The end-to-end instruction count is at most
`huntSzymanskiTime I = 66 * (r + m + n + 1) * (Nat.log 2 n + 1)`—matching Hunt–Szymanski's
`O((r + n) log n)` bound when `m = n`—at any word width fitting `m + 5n + 2r + 6` (which holds
at logarithmic word width `w = O(log (m + n + 2))` since `r ≤ m · n`).

## Main definitions

* `Cslib.Algorithms.WordRAM.EditDistance.HuntSzymanskiReg.threshLen`,
  `Cslib.Algorithms.WordRAM.EditDistance.HuntSzymanskiReg.out`: output registers for the LCS
  length and length-prefixed LCS output array.
* `Cslib.Algorithms.WordRAM.EditDistance.huntSzymanskiFitsWidth`: word-width precondition.
* `Cslib.Algorithms.WordRAM.EditDistance.huntSzymanskiTime`: explicit
  `66 * (r + m + n + 1) * (Nat.log 2 n + 1)` instruction bound.
* `Cslib.Algorithms.WordRAM.EditDistance.huntSzymanskiCode`, `huntSzymanskiProgram`,
  `huntSzymanskiLengthProgram`: fixed `Program .standard 24` implementations computing
  `huntSzymanskiLCS I.src I.tgt` and `lcsLength I.src I.tgt`.

## Main results

* `Cslib.Algorithms.WordRAM.EditDistance.huntSzymanskiInputAdmissible`,
  `huntSzymanskiFitsWidth_of_logWidth`: width admissibility and `O(log (m + n))` width sufficiency.
* `Cslib.Algorithms.WordRAM.EditDistance.not_readsWidth_huntSzymanskiCode`,
  `isRandFree_huntSzymanskiCode`, `not_readsWidth_huntSzymanskiProgram`,
  `isRandFree_huntSzymanskiProgram`, `not_readsWidth_huntSzymanskiLengthProgram`,
  `isRandFree_huntSzymanskiLengthProgram`: width-blindness and determinism.
* `Cslib.Algorithms.WordRAM.EditDistance.huntSzymanskiCode_exec`: end-to-end Word-RAM execution
  certificate producing both `huntSzymanskiLCS I.src I.tgt` at `out` and `lcsLength I.src I.tgt`
  in `threshLen`.
* `Cslib.Algorithms.WordRAM.EditDistance.computesListInTime_huntSzymanskiLCS`:
  `O((r + m + n) log n)` Word-RAM LCS reconstruction certificate (`ComputesListInTime`).
* `Cslib.Algorithms.WordRAM.EditDistance.computesInTime_huntSzymanskiLength`,
  `uniformComputableInTime_huntSzymanskiLength`: `O((r + m + n) log n)` Word-RAM LCS length
  certificates (`ComputesInTime`, `UniformComputableInTime`).

## References

* [A. Apostolico, *String Editing and Longest Common Subsequences*][Apostolico1997]
* [J. W. Hunt and T. G. Szymanski, *A Fast Algorithm for Computing Longest Common
  Subsequences*][HuntSzymanski1977]
-/

public section

namespace Cslib.Algorithms.WordRAM.EditDistance

open Cslib.Algorithms.Lean (lowerBound lowerBound_spec)
open Cslib.Algorithms.Lean.EditDistance
open Cslib.Algorithms.WordRAM.BinarySearch (bisectCode bisectCode_exec
  not_readsWidth_bisectCode isRandFree_bisectCode)
open Cslib.Algorithms.WordRAM.MergeSort (StableKeyOrder)
open Cslib.WordRAM

/-! ## Section 1: Pure permutation-slice, threshold, and chain invariants -/

private def keyPred (y perm : List ℕ) (a : ℕ) (isLe : Bool) (k : ℕ) : Bool :=
  if isLe then decide (y.getD (perm.getD k 0) 0 ≤ a)
  else decide (y.getD (perm.getD k 0) 0 < a)

private theorem lowerBound_keyPred_spec (y perm : List ℕ) (a lo : ℕ) (isLe : Bool)
    (hperm : perm.Perm (List.range y.length))
    (hstable : perm.Pairwise (StableKeyOrder y)) (hlo : lo ≤ y.length) :
    let p := lowerBound (keyPred y perm a isLe) lo y.length
    lo ≤ p ∧ p ≤ y.length ∧
      (∀ k, lo ≤ k → k < p → keyPred y perm a isLe k = true) ∧
      (∀ k, p ≤ k → k < y.length → keyPred y perm a isLe k = false) := by
  have hplen : perm.length = y.length := by simpa using hperm.length_eq
  obtain ⟨h1, h2, h3, h4⟩ := lowerBound_spec (keyPred y perm a isLe) (lo := lo) (hi := y.length)
    fun m m' _ hmm' hm' ht => by
      rcases eq_or_lt_of_le hmm' with rfl | hlt
      · exact ht
      · have hst := (List.pairwise_iff_getElem.mp hstable m m' (by omega) (by omega) hlt).le
        have hpm : perm.getD m 0 = perm[m]'(by omega) := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : m < perm.length)]
        have hpm' : perm.getD m' 0 = perm[m']'(by omega) := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : m' < perm.length)]
        cases isLe <;>
          simp only [keyPred, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
            hpm, hpm'] at ht ⊢ <;>
          omega
  exact ⟨h1, by simpa only [Nat.max_eq_right hlo] using h2, h3, h4⟩

private theorem perm_slice_eq_matchList (y perm : List ℕ) (a : ℕ)
    (hperm : perm.Perm (List.range y.length))
    (hstable : perm.Pairwise (StableKeyOrder y)) :
    let lo := lowerBound (keyPred y perm a false) 0 y.length
    let hi := lowerBound (keyPred y perm a true) lo y.length
    lo ≤ hi ∧ hi ≤ y.length ∧
      ((perm.drop lo).take (hi - lo)).reverse = matchList a y ∧
      hi - lo = (matchList a y).length := by
  dsimp only
  have hplen : perm.length = y.length := by simpa using hperm.length_eq
  obtain ⟨_, hlo_le, hlo_lt, hlo_ge⟩ :=
    lowerBound_keyPred_spec y perm a 0 false hperm hstable (Nat.zero_le _)
  set lo := lowerBound (keyPred y perm a false) 0 y.length
  obtain ⟨hhi_ge, hhi_le, hhi_lt, hhi_gt⟩ :=
    lowerBound_keyPred_spec y perm a lo true hperm hstable hlo_le
  set hi := lowerBound (keyPred y perm a true) lo y.length
  let slice := (perm.drop lo).take (hi - lo)
  have hsl_len : slice.length = hi - lo := by simp [slice, hplen]; omega
  have hkey_eq (k : ℕ) (hk : k < perm.length) : lo ≤ k ∧ k < hi ↔ y.getD perm[k] 0 = a := by
    have h := (⟨hlo_lt k (Nat.zero_le _), hlo_ge k, hhi_lt k, hhi_gt k⟩ : _ ∧ _ ∧ _ ∧ _)
    simp only [keyPred, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not,
      decide_eq_true_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
      Option.getD_some] at h
    grind
  have hsl_pw : slice.Pairwise (· < ·) := List.pairwise_iff_getElem.mpr fun i j hi' hj' hij => by
    have hst := List.pairwise_iff_getElem.mp hstable (lo + i) (lo + j)
      (by omega) (by omega) (by omega)
    have hki := (hkey_eq (lo + i) (by omega)).mp ⟨by omega, by omega⟩
    have hkj := (hkey_eq (lo + j) (by omega)).mp ⟨by omega, by omega⟩
    simpa only [slice, List.getElem_take, List.getElem_drop] using hst.elim (by omega) (·.2)
  have hrev_pw : (matchList a y).reverse.Pairwise (· < ·) :=
    List.reverse_reverse _ ▸ List.pairwise_lt_range.filter _
  have hslice_eq : slice = (matchList a y).reverse :=
    ((List.perm_ext_iff_of_nodup (hsl_pw.imp Nat.ne_of_lt)
      (hrev_pw.imp Nat.ne_of_lt)).mpr fun j => by
      rw [List.mem_reverse, mem_matchList_iff]
      refine ⟨fun hj => ?_, fun ⟨hjlt, hyj⟩ => ?_⟩
      · obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hj
        have hlt := List.mem_range.mp (hperm.subset
          (List.getElem_mem (by omega : lo + i < perm.length)))
        have hkey := (hkey_eq (lo + i) (by omega)).mp ⟨by omega, by omega⟩
        simp only [slice, List.getElem_take, List.getElem_drop]
        exact ⟨hlt, by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt] using hkey⟩
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (hperm.symm.subset (List.mem_range.mpr hjlt))
        have ⟨hk_lo, hk_hi⟩ := (hkey_eq k hk).mpr
          (by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt] using hyj)
        exact (by simp [slice, Nat.add_sub_cancel' hk_lo] :
          perm[k] = slice[k - lo]'(by omega)) ▸ List.getElem_mem _).eq_of_pairwise
      (fun _ _ _ _ h₁ h₂ => (lt_asymm h₁ h₂).elim) hsl_pw hrev_pw
  exact ⟨hhi_ge, hhi_le,
    by simpa only [List.reverse_reverse] using congrArg List.reverse hslice_eq,
    by simpa only [hsl_len, List.length_reverse] using congrArg List.length hslice_eq⟩

private theorem le_getElem_of_pairwise_lt {T : List ℕ} (h : T.Pairwise (· < ·))
    {i : ℕ} (hi : i < T.length) : i ≤ T[i] := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt
      (List.pairwise_iff_getElem.mp h i (i + 1) (by omega) hi (Nat.lt_succ_self i)))

private theorem threshStepEntry_bounds {entries : List (ThreshEntry ℕ)} {a j n : ℕ}
    (hsort : (entries.map ThreshEntry.pos).Pairwise (· < ·))
    (hlt : ∀ e ∈ entries, e.pos < n) (hj : j < n) :
    let k := lowerBound (fun i => decide ((entries.getD i ⟨0, []⟩).pos < j)) 0 entries.length
    k ≤ entries.length ∧ k < n ∧
      ((threshStepEntry entries a j).map ThreshEntry.pos).Pairwise (· < ·) ∧
      (∀ e ∈ threshStepEntry entries a j, e.pos < n) ∧
      (threshStepEntry entries a j).length ≤ n := by
  dsimp only
  set k := lowerBound (fun i => decide ((entries.getD i ⟨0, []⟩).pos < j)) 0 entries.length
  obtain ⟨hk_le, hlt_lt, _⟩ := lowerBound_threshEntry_spec (j := j) hsort
  have hout_pw := pairwise_map_pos_threshStepEntry (a := a) (j := j) hsort
  have hout_lt : ∀ e ∈ threshStepEntry entries a j, e.pos < n := fun e he => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    rw [pos_getElem_threshStepEntry entries a j i hi]
    split_ifs <;> [exact hj; exact hlt _ (List.getElem_mem _)]
  refine ⟨hk_le, ?_, hout_pw, hout_lt, ?_⟩
  · cases hkz : k with
    | zero => omega
    | succ k' =>
      have := hlt_lt k' (by omega) (by omega)
      have := le_getElem_of_pairwise_lt hsort (i := k') (by simp; omega)
      simp only [List.getElem_map] at this; omega
  · cases h0 : (threshStepEntry entries a j).length with
    | zero => exact Nat.zero_le _
    | succ l =>
      have := le_getElem_of_pairwise_lt hout_pw (i := l) (by simp [h0])
      have := hout_lt _ (List.getElem_mem (by omega : l < (threshStepEntry entries a j).length))
      simp only [List.getElem_map] at *; omega

/-- Replace slot `k` of `xs` with `v`, or append `v` when `k = xs.length`. -/
private def listPut (xs : List ℕ) (k v : ℕ) : List ℕ :=
  if k = xs.length then xs ++ [v] else xs.set k v

private theorem length_listPut (xs : List ℕ) (k v : ℕ) :
    (listPut xs k v).length = if k = xs.length then xs.length + 1 else xs.length := by
  unfold listPut
  split_ifs <;> simp

private theorem getElem_listPut {xs : List ℕ} {k v i : ℕ} (hi : i < (listPut xs k v).length) :
    (listPut xs k v)[i] =
      if h : i = k then v
      else xs[i]'(by rw [length_listPut] at hi; split_ifs at hi <;> omega) := by
  unfold listPut
  split_ifs <;> grind

private theorem holdsList_listPut {base k v : ℕ} {xs : List ℕ} {mem mem' : ℕ → ℕ}
    (h : Block.HoldsList base xs mem) (hput : mem' (base + k) = v)
    (hframe : ∀ i < xs.length, i ≠ k → mem' (base + i) = mem (base + i)) :
    Block.HoldsList base (listPut xs k v) mem' := fun ⟨i, hi⟩ => by
  have hi' : i < (listPut xs k v).length := hi
  change mem' (base + i) = (listPut xs k v)[i]
  rw [getElem_listPut hi']
  by_cases hik : i = k
  · simp only [hik, ↓reduceDIte]
    exact hik ▸ hput
  · simp only [hik, ↓reduceDIte]
    rw [length_listPut] at hi'
    have hilt : i < xs.length := by split_ifs at hi' <;> omega
    exact (hframe i hilt hik).trans (h.get i hilt)

/-- Linked-node chain in `[poolBase, poolPtr)`: pointer `0` encodes `[]`, and a non-zero address
`ptr` stores `(ch, prev)` at `(ptr, ptr + 1)` representing `w ++ [ch]`. -/
private inductive ChainHolds (poolBase poolPtr : ℕ) (mem : ℕ → ℕ) : ℕ → List ℕ → Prop
  | nil : ChainHolds poolBase poolPtr mem 0 []
  | snoc {ptr prev ch : ℕ} {w : List ℕ} :
      poolBase ≤ ptr → ptr + 2 ≤ poolPtr →
      mem ptr = ch → mem (ptr + 1) = prev →
      ChainHolds poolBase poolPtr mem prev w →
      ChainHolds poolBase poolPtr mem ptr (w ++ [ch])

private theorem ChainHolds.mono {poolBase poolPtr poolPtr' : ℕ} {mem mem' : ℕ → ℕ}
    {ptr : ℕ} {w : List ℕ} (h : ChainHolds poolBase poolPtr mem ptr w)
    (hle : poolPtr ≤ poolPtr')
    (heq : ∀ a, poolBase ≤ a → a < poolPtr → mem' a = mem a) :
    ChainHolds poolBase poolPtr' mem' ptr w := by
  induction h with
  | nil => exact .nil
  | snoc h1 h2 h3 h4 _ ih => exact .snoc h1 (by omega) ((heq _ h1 (by omega)).trans h3)
                              ((heq _ (by omega) (by omega)).trans h4) ih

private theorem ChainHolds.snoc_inv {poolBase poolPtr : ℕ} {mem : ℕ → ℕ}
    {ptr ch : ℕ} {w : List ℕ} (h : ChainHolds poolBase poolPtr mem ptr (w ++ [ch])) :
    poolBase ≤ ptr ∧ ptr + 2 ≤ poolPtr ∧
      mem ptr = ch ∧ ChainHolds poolBase poolPtr mem (mem (ptr + 1)) w := by
  generalize hl : w ++ [ch] = l at h
  cases h with
  | nil => simp at hl
  | snoc h1 h2 h3 h4 hprev =>
    obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa using hl.symm
    exact ⟨h1, h2, h3, h4 ▸ hprev⟩

/-! ## Section 2: Registers, width predicate, and structured program (`Fin 24`) -/

namespace HuntSzymanskiReg

private abbrev regZero : Fin 24 := 0
private abbrev regOne : Fin 24 := 1
private abbrev regM : Fin 24 := 2
private abbrev regN : Fin 24 := 3
private abbrev regXBase : Fin 24 := 4
private abbrev regYBase : Fin 24 := 5
private abbrev regPermBase : Fin 24 := 6
private abbrev regThreshBase : Fin 24 := 7
private abbrev regLinkBase : Fin 24 := 8
private abbrev regPoolBase : Fin 24 := 9
private abbrev regI : Fin 24 := 10
private abbrev regA : Fin 24 := 11
private abbrev regMatchLo : Fin 24 := 12
private abbrev regMatchHi : Fin 24 := 13
private abbrev regJ : Fin 24 := 14
/-- Register holding the final LCS length `lcsLength I.src I.tgt`. -/
abbrev threshLen : Fin 24 := 15
private abbrev regPoolPtr : Fin 24 := 16
private abbrev regLo : Fin 24 := 17
private abbrev regHi : Fin 24 := 18
private abbrev regMid : Fin 24 := 19
private abbrev regRes : Fin 24 := 20
private abbrev regT0 : Fin 24 := 21
private abbrev regT1 : Fin 24 := 22
/-- Register holding the length-prefixed output array address of `huntSzymanskiLCS I.src I.tgt`. -/
abbrev out : Fin 24 := 23

end HuntSzymanskiReg

open HuntSzymanskiReg

/-- Word-width condition for Word-RAM Hunt–Szymanski LCS: all working arrays, linked candidate
nodes (`2 * matchPairs I.src I.tgt` words), and the length-prefixed LCS output array fit in `w`
bits. -/
abbrev huntSzymanskiFitsWidth (I : WordSeqPair) (w : ℕ) : Prop :=
  Fits w (I.src.length + 5 * I.tgt.length + 2 * matchPairs I.src I.tgt + 6)

/-- Every `WordSeqPair` admits a fitting word width for Hunt–Szymanski LCS. -/
theorem huntSzymanskiInputAdmissible :
    InputAdmissible (fun _ => WordSeqPair.encode) huntSzymanskiFitsWidth := fun I =>
  let ⟨w, hw, hfit⟩ := InputFits.exists_width I.encode
    (I.src.length + 5 * I.tgt.length + 2 * matchPairs I.src I.tgt + 6)
  ⟨w, (fits_self _).mono hw, hfit⟩

/-- Logarithmic word width `w ≥ 2 * (⌊log₂(|x| + |y| + 2)⌋ + 4)` suffices for
`huntSzymanskiFitsWidth`, since `matchPairs x y ≤ |x| · |y|`. -/
theorem huntSzymanskiFitsWidth_of_logWidth (I : WordSeqPair) {w : ℕ}
    (hw : 2 * (Nat.log 2 (I.src.length + I.tgt.length + 2) + 4) ≤ w) :
    huntSzymanskiFitsWidth I w := by
  set S := I.src.length + I.tgt.length + 2
  have hlt : S < 2 ^ (Nat.log 2 S + 1) := Nat.lt_pow_succ_log_self (by decide) S
  have hmul := matchPairs_le_mul I.src I.tgt
  have hbound :
      I.src.length + 5 * I.tgt.length + 2 * matchPairs I.src I.tgt + 6 < 64 * (S * S) := by
    dsimp only [S]; nlinarith
  have hpow : 64 * (S * S) ≤ 2 ^ (2 * (Nat.log 2 S + 4)) := by
    rw [show 2 * (Nat.log 2 S + 4) = 6 + ((Nat.log 2 S + 1) + (Nat.log 2 S + 1)) by omega,
      Nat.pow_add, Nat.pow_add]
    exact Nat.mul_le_mul_left 64 (Nat.mul_lt_mul'' hlt hlt).le
  exact Nat.lt_of_lt_of_le (lt_of_lt_of_le hbound hpow) (Nat.pow_le_pow_right (by decide) hw)

/-- Explicit sparse Word-RAM instruction bound for Hunt–Szymanski LCS on `I : WordSeqPair`:
`66 * (matchPairs I.src I.tgt + |I.src| + |I.tgt| + 1) * (⌊log₂ |I.tgt|⌋ + 1)`. -/
@[expose] def huntSzymanskiTime (I : WordSeqPair) : ℕ :=
  66 * (matchPairs I.src I.tgt + I.src.length + I.tgt.length + 1) * (Nat.log 2 I.tgt.length + 1)

private def sortMap : Fin 18 → Fin 24
  | 0 => regN
  | 1 => regYBase
  | 2 => regPermBase
  | 3 => regThreshBase
  | ⟨k + 4, hk⟩ => ⟨k + 10, by omega⟩

private theorem sortMap_injective : Function.Injective sortMap := by decide

private def huntSetup : Code .standard 24 := ram[
  regZero ← #0;
  regOne ← #1;
  regM ← *regOne;
  regT0 ← #2;
  regN ← *regT0;
  regXBase ← #3;
  regYBase ← regXBase + regM;
  regPermBase ← regYBase + regN;
  regThreshBase ← regPermBase + regN;
  regLinkBase ← regThreshBase + regN;
  regPoolBase ← regLinkBase + regN ]

private def huntLoopInit : Code .standard 24 := ram[
  regI ← #0;
  threshLen ← #0;
  regPoolPtr ← regPoolBase ]

private def probeLtA : Code .standard 24 := ram[
  regT0 ← regPermBase + regMid;
  regT0 ← *regT0;
  regT0 ← regYBase + regT0;
  regT0 ← *regT0;
  if regT0 < regA then [ regRes ← regOne ] else [ regRes ← regZero ] ]

private def probeLeA : Code .standard 24 := ram[
  regT0 ← regPermBase + regMid;
  regT0 ← *regT0;
  regT0 ← regYBase + regT0;
  regT0 ← *regT0;
  if regA < regT0 then [ regRes ← regZero ] else [ regRes ← regOne ] ]

private def probeThreshLtJ : Code .standard 24 := ram[
  regT0 ← regThreshBase + regMid;
  regT0 ← *regT0;
  if regT0 < regJ then [ regRes ← regOne ] else [ regRes ← regZero ] ]

private def matchStepPrefix : Code .standard 24 := ram[
  regMatchHi ← regMatchHi - regOne;
  regT0 ← regPermBase + regMatchHi;
  regJ ← *regT0;
  regLo ← regZero;
  regHi ← threshLen ]

private def matchStepTail : Code .standard 24 := ram[
  if regZero < regLo then [
    regT0 ← regLo - regOne;
    regT0 ← regLinkBase + regT0;
    regT1 ← *regT0
  ] else [
    regT1 ← regZero
  ];
  *regPoolPtr ← regA;
  regT0 ← regPoolPtr + regOne;
  *regT0 ← regT1;
  regT0 ← regThreshBase + regLo;
  *regT0 ← regJ;
  regT0 ← regLinkBase + regLo;
  *regT0 ← regPoolPtr;
  regPoolPtr ← regPoolPtr + regOne;
  regPoolPtr ← regPoolPtr + regOne;
  if regLo = threshLen then [
    threshLen ← threshLen + regOne
  ] else [
    ⟪.skip⟫
  ] ]

private def matchStepBody : Code .standard 24 :=
  .seq matchStepPrefix
    (.seq (bisectCode regLo regHi regMid regRes regZero regOne probeThreshLtJ) matchStepTail)

private def rowPrefix : Code .standard 24 := ram[
  regT0 ← regXBase + regI;
  regA ← *regT0;
  regLo ← regZero;
  regHi ← regN ]

private def rowMidInit : Code .standard 24 := ram[
  regMatchLo ← regLo;
  regHi ← regN ]

private def findMatchRange : Code .standard 24 :=
  .seq rowPrefix
    (.seq (bisectCode regLo regHi regMid regRes regZero regOne probeLtA)
      (.seq rowMidInit
        (.seq (bisectCode regLo regHi regMid regRes regZero regOne probeLeA)
          (ram[ regMatchHi ← regLo ]))))

private def rowBody : Code .standard 24 :=
  .seq findMatchRange
    (.seq (.loop (.lt regMatchLo regMatchHi) matchStepBody)
      (ram[ regI ← regI + regOne ]))

private def tracebackHeader : Code .standard 24 := ram[
  out ← regPoolPtr;
  *out ← threshLen ]

private def tracebackPrep : Code .standard 24 := ram[
  regT0 ← threshLen - regOne;
  regT0 ← regLinkBase + regT0;
  regT1 ← *regT0;
  regMid ← threshLen ]

private def tracebackStep : Code .standard 24 := ram[
  regMid ← regMid - regOne;
  regA ← *regT1;
  regT0 ← regT1 + regOne;
  regT1 ← *regT0;
  regT0 ← out + regOne;
  regT0 ← regT0 + regMid;
  *regT0 ← regA ]

private def tracebackCode : Code .standard 24 :=
  .seq tracebackHeader
    (.branch (.lt regZero threshLen)
      (.seq tracebackPrep (.loop (.lt regZero regMid) tracebackStep)) .skip)

/-- Structured 24-register standard-basis Word-RAM Hunt–Szymanski LCS program. -/
def huntSzymanskiCode : Code .standard 24 :=
  .seq huntSetup
    (.seq (MergeSort.mergeSortPerm.rename sortMap)
      (.seq huntLoopInit
        (.seq (.loop (.lt regI regM) rowBody) tracebackCode)))

/-- Fixed standard-basis Word-RAM program outputting `huntSzymanskiLCS I.src I.tgt` as a
length-prefixed array at `HuntSzymanskiReg.out`. -/
def huntSzymanskiProgram : Program .standard 24 :=
  huntSzymanskiCode.program out

/-- Fixed standard-basis Word-RAM program outputting `lcsLength I.src I.tgt` in register
`HuntSzymanskiReg.threshLen`. -/
def huntSzymanskiLengthProgram : Program .standard 24 :=
  huntSzymanskiCode.program threshLen

/-- `huntSzymanskiCode` never reads the physical word width. -/
theorem not_readsWidth_huntSzymanskiCode : ¬huntSzymanskiCode.ReadsWidth := by
  simp [huntSzymanskiCode, huntSetup, huntLoopInit, rowBody, findMatchRange, rowPrefix, rowMidInit,
    matchStepBody, matchStepPrefix, matchStepTail, tracebackCode, tracebackHeader, tracebackPrep,
    tracebackStep, Code.ReadsWidth, Op.ReadsWidth, Op.bin, Code.readsWidth_rename,
    MergeSort.not_readsWidth_mergeSortPerm,
    not_readsWidth_bisectCode (probe := probeLtA) (by decide),
    not_readsWidth_bisectCode (probe := probeLeA) (by decide),
    not_readsWidth_bisectCode (probe := probeThreshLtJ) (by decide)]

/-- `huntSzymanskiCode` is deterministic (randomness-free). -/
theorem isRandFree_huntSzymanskiCode : huntSzymanskiCode.IsRandFree := by
  simp [huntSzymanskiCode, huntSetup, huntLoopInit, rowBody, findMatchRange, rowPrefix, rowMidInit,
    matchStepBody, matchStepPrefix, matchStepTail, tracebackCode, tracebackHeader, tracebackPrep,
    tracebackStep, Code.IsRandFree,
    Code.isRandFree_rename sortMap MergeSort.isRandFree_mergeSortPerm,
    isRandFree_bisectCode (probe := probeLtA) (by decide),
    isRandFree_bisectCode (probe := probeLeA) (by decide),
    isRandFree_bisectCode (probe := probeThreshLtJ) (by decide)]

/-- `huntSzymanskiProgram` never reads the physical word width. -/
theorem not_readsWidth_huntSzymanskiProgram : ¬huntSzymanskiProgram.ReadsWidth :=
  Code.not_readsWidth_program not_readsWidth_huntSzymanskiCode out

/-- `huntSzymanskiProgram` is deterministic (randomness-free). -/
theorem isRandFree_huntSzymanskiProgram : huntSzymanskiProgram.IsRandFree :=
  Code.isRandFree_program.mpr isRandFree_huntSzymanskiCode

/-- `huntSzymanskiLengthProgram` never reads the physical word width. -/
theorem not_readsWidth_huntSzymanskiLengthProgram : ¬huntSzymanskiLengthProgram.ReadsWidth :=
  Code.not_readsWidth_program not_readsWidth_huntSzymanskiCode threshLen

/-- `huntSzymanskiLengthProgram` is deterministic (randomness-free). -/
theorem isRandFree_huntSzymanskiLengthProgram : huntSzymanskiLengthProgram.IsRandFree :=
  Code.isRandFree_program.mpr isRandFree_huntSzymanskiCode

/-! ## Section 3: Modular execution invariants and proofs -/

/-- Fixed base registers and read-only arrays (`x`, `y`, `perm`) preserved throughout the sparse
traversal and traceback. -/
private structure BaseState (I : WordSeqPair) (perm : List ℕ) (s : Data 24) : Prop where
  rZero : s.regs regZero = 0
  rOne : s.regs regOne = 1
  rM : s.regs regM = I.src.length
  rN : s.regs regN = I.tgt.length
  rXBase : s.regs regXBase = 3
  rYBase : s.regs regYBase = 3 + I.src.length
  rPermBase : s.regs regPermBase = 3 + I.src.length + I.tgt.length
  rThreshBase : s.regs regThreshBase = 3 + I.src.length + 2 * I.tgt.length
  rLinkBase : s.regs regLinkBase = 3 + I.src.length + 3 * I.tgt.length
  rPoolBase : s.regs regPoolBase = 3 + I.src.length + 4 * I.tgt.length
  xHolds : Block.HoldsList 3 I.src s.mem
  yHolds : Block.HoldsList (3 + I.src.length) I.tgt s.mem
  permHolds : Block.HoldsList (3 + I.src.length + I.tgt.length) perm s.mem

/-- Mutable Hunt–Szymanski state matching pure `entries : List (ThreshEntry ℕ)` with `numNodes`
allocated linked nodes in `[poolBase, poolBase + 2 * numNodes)`. -/
private structure TraceMem (I : WordSeqPair) (entries : List (ThreshEntry ℕ)) (numNodes : ℕ)
    (s : Data 24) : Prop where
  sorted : (entries.map ThreshEntry.pos).Pairwise (· < ·)
  lt_n : ∀ e ∈ entries, e.pos < I.tgt.length
  len_le : entries.length ≤ I.tgt.length
  rLen : s.regs threshLen = entries.length
  rPtr : s.regs regPoolPtr = 3 + I.src.length + 4 * I.tgt.length + 2 * numNodes
  threshHolds : Block.HoldsList (3 + I.src.length + 2 * I.tgt.length)
    (entries.map ThreshEntry.pos) s.mem
  links : ∃ linkList : List ℕ, ∃ hll : linkList.length = entries.length,
    Block.HoldsList (3 + I.src.length + 3 * I.tgt.length) linkList s.mem ∧
    ∀ k (hk : k < entries.length),
      ChainHolds (3 + I.src.length + 4 * I.tgt.length)
        (3 + I.src.length + 4 * I.tgt.length + 2 * numNodes) s.mem
        (linkList[k]'(hll ▸ hk)) entries[k].word

private theorem TraceMem.of_mem_eq {I : WordSeqPair} {entries : List (ThreshEntry ℕ)} {numNodes : ℕ}
    {s q : Data 24} (h : TraceMem I entries numNodes s)
    (hmem : q.mem = s.mem) (hlen : q.regs threshLen = entries.length)
    (hptr : q.regs regPoolPtr = 3 + I.src.length + 4 * I.tgt.length + 2 * numNodes) :
    TraceMem I entries numNodes q :=
  { sorted := h.sorted, lt_n := h.lt_n, len_le := h.len_le, rLen := hlen, rPtr := hptr,
    threshHolds := hmem ▸ h.threshHolds, links := hmem ▸ h.links }

private theorem bisect_mem_exec {w T_probe R : ℕ} {probe : Code .standard 24} (t : ℕ → Bool)
    (s : Data 24) (h0 : s.regs regZero = 0) (h1 : s.regs regOne = 1)
    (hR : s.regs regHi ≤ R) (hfit : Fits w (s.regs regHi))
    (hpres : ∀ r, r ≠ regT0 → r ≠ regRes → probe.Preserves r)
    (hprobe : ∀ q, q.mem = s.mem →
      (∀ r, r ∉ ([regLo, regHi, regMid, regRes, regT0] : List (Fin 24)) → q.regs r = s.regs r) →
      q.regs regMid < R →
      ∃ q', ExecWithin w probe q q' T_probe ∧ q'.mem = s.mem ∧
        (0 < q'.regs regRes ↔ t (q.regs regMid) = true)) :
    ∃ s', ExecWithin w (bisectCode regLo regHi regMid regRes regZero regOne probe) s s'
        ((T_probe + 8) * (Nat.log 2 R + 1) + 2) ∧
      s'.mem = s.mem ∧
      (∀ r, r ≠ regLo → r ≠ regHi → r ≠ regMid → r ≠ regRes → r ≠ regT0 → s'.regs r = s.regs r) ∧
      s'.regs regLo = lowerBound t (s.regs regLo) (s.regs regHi) := by
  let Inv (q : Data 24) : Prop :=
    q.mem = s.mem ∧
      ∀ r, r ∉ ([regLo, regHi, regMid, regRes, regT0] : List (Fin 24)) → q.regs r = s.regs r
  have hset (d : Fin 24) (hd : d ∈ ([regLo, regHi, regMid] : List (Fin 24))) (q : Data 24) (v : ℕ)
      (hq : Inv q) : Inv (q.set d v) :=
    ⟨hq.1, fun r hr =>
      (Data.set_regs_of_ne (fun h => hr (by simp_all)) v).trans (hq.2 r hr)⟩
  obtain ⟨s', eb, hs', hlo', _⟩ := bisectCode_exec (Inv := Inv) (L := 0) (R := R)
    (T_probe := T_probe)
    (by decide : [regLo, regHi, regMid, regRes, regZero, regOne].Nodup)
    t (fun _ h => (h.2 regZero (by decide)).trans h0)
    (fun _ h => (h.2 regOne (by decide)).trans h1)
    (hset regLo (by decide)) (hset regHi (by decide)) (hset regMid (by decide))
    (fun q hq _ hm => by
      obtain ⟨q', eq', hmq', hres'⟩ := hprobe q hq.1 hq.2 hm
      exact ⟨q', eq', ⟨hmq', fun r hr =>
          (eq'.regs_eq (hpres r (fun h => hr (by simp [h]))
            (fun h => hr (by simp [h])))).trans (hq.2 r hr)⟩,
        eq'.regs_eq (hpres regLo (by decide) (by decide)),
        eq'.regs_eq (hpres regHi (by decide) (by decide)),
        eq'.regs_eq (hpres regMid (by decide) (by decide)), hres'⟩)
    s ⟨rfl, fun _ _ => rfl⟩ (Nat.zero_le _) hR hfit
  have hmul := Nat.mul_le_mul_left (T_probe + 8)
    (Nat.add_le_add_right (Nat.log_mono_right (b := 2)
      (by omega : s.regs regHi - s.regs regLo ≤ R)) 1)
  exact ⟨s', eb.mono (by omega), hs'.1,
    fun r h1 h2 h3 h4 h5 => hs'.2 r (by simp [h1, h2, h3, h4, h5]), hlo'⟩

private theorem bisectKey_exec {I : WordSeqPair} {perm : List ℕ} {w a : ℕ} (isLe : Bool)
    (hw : huntSzymanskiFitsWidth I w) (hperm : perm.Perm (List.range I.tgt.length))
    (s : Data 24) (hbase : BaseState I perm s) (hA : s.regs regA = a)
    (hHi : s.regs regHi = I.tgt.length) :
    ∃ s', ExecWithin w (bisectCode regLo regHi regMid regRes regZero regOne
        (if isLe then probeLeA else probeLtA)) s s' (15 * (Nat.log 2 I.tgt.length + 1) + 2) ∧
      s'.mem = s.mem ∧
      (∀ r, r ≠ regLo → r ≠ regHi → r ≠ regMid → r ≠ regRes → r ≠ regT0 → s'.regs r = s.regs r) ∧
      s'.regs regLo = lowerBound (keyPred I.tgt perm a isLe) (s.regs regLo) I.tgt.length := by
  dsimp only [huntSzymanskiFitsWidth] at hw
  have hplen : perm.length = I.tgt.length := by simpa using hperm.length_eq
  simpa only [hHi] using bisect_mem_exec (T_probe := 7) (R := I.tgt.length)
    (probe := if isLe then probeLeA else probeLtA) (keyPred I.tgt perm a isLe) s
    hbase.rZero hbase.rOne (by omega) (by rw [hHi]; fits)
    (fun r ht0 hres => by
      cases isLe <;>
        simp [probeLeA, probeLtA, Code.Preserves, Op.bin, Op.dest, ht0.symm, hres.symm])
    fun q hqm hqr hm => by
      have hpm : q.mem (3 + I.src.length + I.tgt.length + q.regs regMid) =
          perm[q.regs regMid]'(by omega) :=
        (congrFun hqm _).trans (hbase.permHolds.get _ (by omega))
      have hjlt : perm[q.regs regMid]'(by omega) < I.tgt.length :=
        List.mem_range.mp (hperm.subset (List.getElem_mem _))
      have hym : q.mem (3 + I.src.length + perm[q.regs regMid]'(by omega)) =
          I.tgt[perm[q.regs regMid]'(by omega)] :=
        (congrFun hqm _).trans (hbase.yHolds.get _ hjlt)
      have hgetD : I.tgt.getD (perm.getD (q.regs regMid) 0) 0 =
          I.tgt[perm[q.regs regMid]'(by omega)] := by
        simp [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : q.regs regMid < perm.length),
          List.getElem?_eq_getElem hjlt]
      have hq1 := (hqr regOne (by decide)).trans hbase.rOne
      have hq0 := (hqr regZero (by decide)).trans hbase.rZero
      have hqp := (hqr regPermBase (by decide)).trans hbase.rPermBase
      have hqy := (hqr regYBase (by decide)).trans hbase.rYBase
      have hqa := (hqr regA (by decide)).trans hA
      cases isLe <;>
      · simp only [Bool.false_eq_true, ↓reduceIte]
        first
        | wram_exec * [probeLtA, hqp, hqy, hq1, hq0, hqa, hpm, hym]
        | wram_exec * [probeLeA, hqp, hqy, hq1, hq0, hqa, hpm, hym]
        all_goals
          refine ⟨hqm, ?_⟩
          wram_simp [hq1, hq0]
          simp only [keyPred, Bool.false_eq_true, ↓reduceIte, hgetD, decide_eq_true_eq,
            true_iff, false_iff]; omega

private theorem TraceMem.update_step {I : WordSeqPair}
    {entries : List (ThreshEntry ℕ)} {numNodes a j k prevPtr : ℕ} {s s' : Data 24}
    (hj_lt : j < I.tgt.length)
    (hk : k = lowerBound (fun i => decide ((entries.getD i ⟨0, []⟩).pos < j)) 0 entries.length)
    (htm : TraceMem I entries numNodes s)
    (linkList : List ℕ) (hll_len : linkList.length = entries.length)
    (hll_holds : Block.HoldsList (3 + I.src.length + 3 * I.tgt.length) linkList s.mem)
    (hll_chains : ∀ idx (hidx : idx < entries.length),
      ChainHolds (3 + I.src.length + 4 * I.tgt.length)
        (3 + I.src.length + 4 * I.tgt.length + 2 * numNodes) s.mem
        (linkList[idx]'(hll_len ▸ hidx)) entries[idx].word)
    (hprev0 : k = 0 → prevPtr = 0)
    (hprevS : ∀ _ : 0 < k, prevPtr = linkList[k - 1]'(by
      have := (lowerBound_threshEntry_spec (j := j) htm.sorted).1; omega))
    (hm' : s'.mem =
      Function.update
        (Function.update
          (Function.update
            (Function.update s.mem (3 + I.src.length + 4 * I.tgt.length + 2 * numNodes) a)
            (3 + I.src.length + 4 * I.tgt.length + 2 * numNodes + 1) prevPtr)
          (3 + I.src.length + 2 * I.tgt.length + k) j)
        (3 + I.src.length + 3 * I.tgt.length + k)
        (3 + I.src.length + 4 * I.tgt.length + 2 * numNodes))
    (htl' : s'.regs threshLen =
      if k = entries.length then entries.length + 1 else entries.length)
    (hpp' : s'.regs regPoolPtr =
      3 + I.src.length + 4 * I.tgt.length + 2 * numNodes + 2) :
    TraceMem I (threshStepEntry entries a j) (numNodes + 1) s' := by
  let poolBase := 3 + I.src.length + 4 * I.tgt.length
  let ptr := poolBase + 2 * numNodes
  obtain ⟨hk_le, hk_lt_n, hout_pw, hout_lt, hout_len_le⟩ :=
    threshStepEntry_bounds (a := a) htm.sorted htm.lt_n hj_lt
  rw [← hk] at hk_le hk_lt_n
  have hlen_le := htm.len_le
  have hmem_pool : ∀ addr, poolBase ≤ addr → addr < ptr → s'.mem addr = s.mem addr :=
    fun _ _ _ => by update_simp [hm']
  have hptr_ch : s'.mem ptr = a := by update_simp [hm']
  have hptr_pr : s'.mem (ptr + 1) = prevPtr := by update_simp [hm']
  have hnew_chain : ChainHolds poolBase (ptr + 2) s'.mem ptr
      (if k = 0 then [a] else (entries.getD (k - 1) ⟨0, []⟩).word ++ [a]) := by
    split_ifs with hkz
    · exact .snoc (by omega) le_rfl hptr_ch (hptr_pr.trans (hprev0 hkz)) .nil
    · simp only [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : k - 1 < entries.length), Option.getD_some]
      exact .snoc (by omega) le_rfl hptr_ch (hptr_pr.trans (hprevS (by omega)))
        ((hll_chains (k - 1) (by omega)).mono (by omega) hmem_pool)
  have hth_eq : (threshStepEntry entries a j).map ThreshEntry.pos =
      listPut (entries.map ThreshEntry.pos) k j := by
    unfold threshStepEntry listPut
    simp only [List.length_map, ← hk]
    split_ifs <;> simp [List.map_set]
  have hlen_out : (threshStepEntry entries a j).length =
      if k = entries.length then entries.length + 1 else entries.length := by
    simpa [length_listPut] using congrArg List.length hth_eq
  let linkList' := listPut linkList k ptr
  have hll_len' : linkList'.length = (threshStepEntry entries a j).length := by
    rw [hlen_out, length_listPut, hll_len]
  exact
    { sorted := hout_pw, lt_n := hout_lt, len_le := hout_len_le,
      rLen := htl'.trans hlen_out.symm, rPtr := by rw [hpp']; omega,
      threshHolds := hth_eq ▸ holdsList_listPut htm.threshHolds (by update_simp [hm'])
        fun i hi hne => by simp only [List.length_map] at hi; update_simp [hm'],
      links := ⟨linkList', hll_len',
        holdsList_listPut hll_holds (by update_simp [hm']) fun i hi hne => by update_simp [hm'],
        fun idx hidx => by
          rw [show 3 + I.src.length + 4 * I.tgt.length + 2 * (numNodes + 1) = ptr + 2 by omega,
            getElem_threshStepEntry entries a j idx hidx, getElem_listPut (hll_len' ▸ hidx)]
          simp only [← hk]
          by_cases hik : idx = k
          · simpa only [hik, ↓reduceDIte] using hnew_chain
          · simpa only [hik, ↓reduceDIte] using
              (hll_chains idx (by rw [hlen_out] at hidx; split_ifs at hidx <;> omega)).mono
                (Nat.le_add_right ptr 2) hmem_pool⟩ }

private theorem matchStepTail_exec {I : WordSeqPair} {perm : List ℕ}
    {entries : List (ThreshEntry ℕ)} {numNodes w a j : ℕ}
    (hw : huntSzymanskiFitsWidth I w) (hnodes : numNodes < matchPairs I.src I.tgt)
    (hplen : perm.length = I.tgt.length) (hj_lt : j < I.tgt.length)
    (s : Data 24) (hbase : BaseState I perm s) (htm : TraceMem I entries numNodes s)
    (hA : s.regs regA = a) (hJ : s.regs regJ = j)
    (hLo : s.regs regLo =
      lowerBound (fun i => decide ((entries.getD i ⟨0, []⟩).pos < j)) 0 entries.length) :
    ∃ s', ExecWithin w matchStepTail s s' 17 ∧
      BaseState I perm s' ∧ TraceMem I (threshStepEntry entries a j) (numNodes + 1) s' := by
  dsimp only [huntSzymanskiFitsWidth] at hw
  set k := lowerBound (fun i => decide ((entries.getD i ⟨0, []⟩).pos < j)) 0 entries.length
  obtain ⟨hk_le, hk_lt_n, _, _, _⟩ := threshStepEntry_bounds (a := a) htm.sorted htm.lt_n hj_lt
  obtain ⟨linkList, hll_len, hll_holds, hll_chains⟩ := htm.links
  have hlen_le := htm.len_le
  wram_exec * [matchStepTail, hbase.rZero, hbase.rOne, hbase.rLinkBase, hbase.rThreshBase,
    hLo, htm.rLen, htm.rPtr, hA, hJ]
  all_goals
    exact ⟨by struct_frame hbase,
      TraceMem.update_step (k := k)
        (prevPtr := if 0 < k then s.mem (3 + I.src.length + 3 * I.tgt.length + (k - 1)) else 0)
        hj_lt rfl htm linkList hll_len hll_holds hll_chains
        (fun h0 => by simp [h0])
        (fun hpos => by simp only [hpos, ↓reduceIte]; exact hll_holds.get (k - 1) (by omega))
        (by wram_simp [hLo, htm.rPtr, hA, hJ, hbase.rLinkBase, hbase.rThreshBase,
              hbase.rZero, hbase.rOne]
            split_ifs
            rfl)
        (by wram_simp [htm.rLen, hbase.rOne]
            split_ifs
            omega)
        (by wram_simp [htm.rPtr, hbase.rOne])⟩

private theorem matchStepBody_exec {I : WordSeqPair} {perm : List ℕ}
    {entries : List (ThreshEntry ℕ)} {numNodes w a j hiIdx : ℕ}
    (hw : huntSzymanskiFitsWidth I w) (hnodes : numNodes < matchPairs I.src I.tgt)
    (hperm : perm.Perm (List.range I.tgt.length))
    (hhi_lt : hiIdx < I.tgt.length)
    (hperm_j : perm[hiIdx]'(by have := hperm.length_eq; simp at this; omega) = j)
    (s : Data 24) (hbase : BaseState I perm s) (htm : TraceMem I entries numNodes s)
    (hA : s.regs regA = a) (hMatchHi : s.regs regMatchHi = hiIdx + 1) :
    ∃ s', ExecWithin w matchStepBody s s' (13 * (Nat.log 2 I.tgt.length + 1) + 24) ∧
      BaseState I perm s' ∧ TraceMem I (threshStepEntry entries a j) (numNodes + 1) s' ∧
      s'.regs regMatchHi = hiIdx ∧ s'.regs regMatchLo = s.regs regMatchLo ∧
      s'.regs regA = a ∧ s'.regs regI = s.regs regI := by
  dsimp only [huntSzymanskiFitsWidth] at hw
  have hplen : perm.length = I.tgt.length := by simpa using hperm.length_eq
  have hj_lt : j < I.tgt.length :=
    hperm_j ▸ List.mem_range.mp (hperm.subset (List.getElem_mem (by omega)))
  have hpm : s.mem (3 + I.src.length + I.tgt.length + hiIdx) = j :=
    hperm_j ▸ hbase.permHolds.get hiIdx (by omega)
  have hlen_le := htm.len_le
  refine WP.exists_execWithin ?_
  unfold matchStepBody
  wram_exec * [matchStepPrefix, hbase.rOne, hbase.rZero, hbase.rPermBase, hMatchHi, htm.rLen, hpm]
  wram_call (bisect_mem_exec (T_probe := 5) (R := entries.length) (probe := probeThreshLtJ)
      (fun i => decide ((entries.getD i ⟨0, []⟩).pos < j)) _
      (by wram_simp [hbase.rZero]) (by wram_simp [hbase.rOne])
      (by wram_simp [htm.rLen]; exact le_rfl) (by wram_simp [htm.rLen]; fits)
      (fun r ht0 hres => by
        simp [probeThreshLtJ, Code.Preserves, Op.bin, Op.dest, ht0.symm, hres.symm])
      fun q hqm hqr hm => by
        have hth : q.mem (3 + I.src.length + 2 * I.tgt.length + q.regs regMid) =
            entries[q.regs regMid].pos :=
          (congrFun hqm _).trans
            ((htm.threshHolds.get (q.regs regMid) (by simpa using hm)).trans (List.getElem_map ..))
        have hq_tb : q.regs regThreshBase = 3 + I.src.length + 2 * I.tgt.length :=
          (hqr regThreshBase (by decide)).trans (by wram_simp [hbase.rThreshBase])
        have hq_1 : q.regs regOne = 1 := (hqr regOne (by decide)).trans (by wram_simp [hbase.rOne])
        have hq_0 : q.regs regZero = 0 :=
          (hqr regZero (by decide)).trans (by wram_simp [hbase.rZero])
        have hq_j : q.regs regJ = j := (hqr regJ (by decide)).trans (by wram_simp [hpm])
        wram_exec * [probeThreshLtJ, hq_tb, hq_1, hq_0, hq_j, hth]
        all_goals
          refine ⟨hqm, ?_⟩
          wram_simp [hq_1, hq_0]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some,
            decide_eq_true_eq, true_iff, false_iff]; omega)
    with s₁ ⟨hm₁, hfr₁, hlo₁⟩
  wram_call (matchStepTail_exec hw hnodes hplen hj_lt s₁
      (by struct_frame hbase)
      (htm.of_mem_eq hm₁ (by regs_frame) (by regs_frame))
      (by regs_frame) (by regs_frame)
      (by wram_simp [hbase.rZero, htm.rLen] at hlo₁; exact hlo₁)) framed with v₂ m₂ ⟨hb₂, htm₂⟩
  have hlog_le : Nat.log 2 entries.length ≤ Nat.log 2 I.tgt.length := Nat.log_mono_right hlen_le
  exact ⟨by omega, hb₂, htm₂, by regs_frame, by regs_frame, by regs_frame, by regs_frame⟩

private theorem findMatchRange_exec {I : WordSeqPair} {perm : List ℕ}
    {entries : List (ThreshEntry ℕ)} {numNodes w idx : ℕ}
    (hw : huntSzymanskiFitsWidth I w) (hperm : perm.Perm (List.range I.tgt.length))
    (hidx : idx < I.src.length)
    (s : Data 24) (hbase : BaseState I perm s) (htm : TraceMem I entries numNodes s)
    (hI : s.regs regI = idx) :
    let a := I.src[idx]
    let mLo := lowerBound (keyPred I.tgt perm a false) 0 I.tgt.length
    let mHi := lowerBound (keyPred I.tgt perm a true) mLo I.tgt.length
    ∃ s', ExecWithin w findMatchRange s s' (30 * (Nat.log 2 I.tgt.length + 1) + 11) ∧
      BaseState I perm s' ∧ TraceMem I entries numNodes s' ∧
      s'.regs regA = a ∧ s'.regs regI = idx ∧
      s'.regs regMatchLo = mLo ∧ s'.regs regMatchHi = mHi := by
  dsimp only [huntSzymanskiFitsWidth] at hw
  dsimp only
  have hx_read : s.mem (3 + idx) = I.src[idx] := hbase.xHolds.get idx hidx
  refine WP.exists_execWithin ?_
  unfold findMatchRange
  wram_exec * [rowPrefix, hbase.rXBase, hbase.rZero, hbase.rN, hI, hx_read]
  wram_call (bisectKey_exec (a := I.src[idx]) false hw hperm _ (by struct_frame hbase)
      (by wram_simp [hx_read]) (by wram_simp [hbase.rN])) with s₁ ⟨hm₁, hfr₁, hlo₁⟩
  wram_exec * [rowMidInit]
  wram_call (bisectKey_exec (a := I.src[idx]) true hw hperm _ (by struct_frame hbase)
      (by regs_frame) (by regs_frame)) with s₂ ⟨hm₂, hfr₂, hlo₂⟩
  wram_exec *
  wram_simp [hbase.rZero] at hlo₁ hlo₂
  refine ⟨by struct_frame hbase,
    htm.of_mem_eq (hm₂.trans hm₁) (by regs_frame) (by regs_frame),
    by regs_frame, by regs_frame, by regs_frame, by wram_simp [hlo₂, hlo₁]⟩

private theorem rowInnerLoop_exec {I : WordSeqPair} {perm : List ℕ}
    {entries : List (ThreshEntry ℕ)} {numNodes w a idx mLo mHi : ℕ}
    (hw : huntSzymanskiFitsWidth I w) (hperm : perm.Perm (List.range I.tgt.length))
    (hnodes : numNodes + (matchList a I.tgt).length ≤ matchPairs I.src I.tgt)
    (hlo_le : mLo ≤ mHi) (hhi_le : mHi ≤ I.tgt.length)
    (hslice_rev : ((perm.drop mLo).take (mHi - mLo)).reverse = matchList a I.tgt)
    (hslice_len : mHi - mLo = (matchList a I.tgt).length)
    (s : Data 24) (hbase : BaseState I perm s) (htm : TraceMem I entries numNodes s)
    (hA : s.regs regA = a) (hI : s.regs regI = idx)
    (hML : s.regs regMatchLo = mLo) (hMH : s.regs regMatchHi = mHi) :
    ∃ s', ExecWithin w (.loop (.lt regMatchLo regMatchHi) matchStepBody) s s'
        ((matchList a I.tgt).length * (13 * (Nat.log 2 I.tgt.length + 1) + 26) + 2) ∧
      BaseState I perm s' ∧
      TraceMem I ((matchList a I.tgt).foldl (fun acc j => threshStepEntry acc a j) entries)
        (numNodes + (matchList a I.tgt).length) s' ∧
      s'.regs regI = idx := by
  have hplen : perm.length = I.tgt.length := by simpa using hperm.length_eq
  let LoopInv (rest : List ℕ) (q : Data 24) : Prop :=
    ∃ curE curN, curN + rest.length = numNodes + (matchList a I.tgt).length ∧
      mLo + rest.length ≤ mHi ∧
      rest.foldl (fun acc j => threshStepEntry acc a j) curE =
        (matchList a I.tgt).foldl (fun acc j => threshStepEntry acc a j) entries ∧
      q.regs regMatchLo = mLo ∧ q.regs regMatchHi = mLo + rest.length ∧
      q.regs regA = a ∧ q.regs regI = idx ∧
      rest = ((perm.drop mLo).take rest.length).reverse ∧
      BaseState I perm q ∧ TraceMem I curE curN q
  refine WP.exists_execWithin ?_
  wram_fold LoopInv over (matchList a I.tgt)
    cost (fun _ => 13 * (Nat.log 2 I.tgt.length + 1) + 24)
  case init =>
    exact ⟨entries, numNodes, rfl, by omega, rfl, hML, by omega, hA, hI,
      hslice_len ▸ hslice_rev.symm, hbase, htm⟩
  case exit =>
    rintro v m ⟨_, _, _, _, _, hml, hmh, _, _, _, _, _⟩
    wram_simp [hML, List.length_nil] at hml hmh ⊢; omega
  case step =>
    rintro j rest v m ⟨curE, curN, hsumN, hle_hi, hfold, hml, hmh, hAq, hIq, hrest, hbq, htmq⟩
    simp only [List.length_cons] at hsumN hle_hi hmh
    have hj_eq : perm[mLo + rest.length]'(by omega) = j ∧
        rest = ((perm.drop mLo).take rest.length).reverse := by
      rw [List.length_cons, List.take_succ_eq_append_getElem (by simp [hplen]; omega)] at hrest
      simp only [List.getElem_drop, List.reverse_append, List.reverse_singleton,
        List.singleton_append] at hrest
      exact ⟨(List.cons.inj hrest).1.symm, (List.cons.inj hrest).2⟩
    refine ⟨by wram_simp at hml hmh ⊢; omega, ?_⟩
    wram_call (matchStepBody_exec hw (by omega) hperm (by omega) hj_eq.1 _ hbq htmq hAq hmh)
      with q' ⟨hbq', htmq', hmh', hml', hAq', hIq'⟩
    exact ⟨le_rfl, threshStepEntry curE a j, curN + 1, by omega, by omega,
      by simpa only [List.foldl_cons] using hfold, hml'.trans hml, hmh', hAq', hIq'.trans hIq,
      hj_eq.2, hbq', htmq'⟩
  case post =>
    rintro v m ⟨curE, curN, hsumN, _, hfold, _, _, _, hIq, _, hbq, htmq⟩
    exact ⟨by simp only [List.map_const', List.sum_replicate, smul_eq_mul, Nat.add_assoc,
      Nat.reduceAdd]; omega, hbq, (by simpa only [List.foldl_nil] using hfold) ▸ hsumN ▸ htmq, hIq⟩

private theorem rowBody_exec {I : WordSeqPair} {perm : List ℕ}
    {entries : List (ThreshEntry ℕ)} {numNodes w idx : ℕ}
    (hw : huntSzymanskiFitsWidth I w) (hperm : perm.Perm (List.range I.tgt.length))
    (hstable : perm.Pairwise (StableKeyOrder I.tgt)) (hidx : idx < I.src.length)
    (hnodes : numNodes + (matchList I.src[idx] I.tgt).length ≤ matchPairs I.src I.tgt)
    (s : Data 24) (hbase : BaseState I perm s) (htm : TraceMem I entries numNodes s)
    (hI : s.regs regI = idx) :
    ∃ s', ExecWithin w rowBody s s'
        (30 * (Nat.log 2 I.tgt.length + 1) +
          (matchList I.src[idx] I.tgt).length * (13 * (Nat.log 2 I.tgt.length + 1) + 26) + 14) ∧
      BaseState I perm s' ∧
      TraceMem I ((matchList I.src[idx] I.tgt).foldl (fun acc j => threshStepEntry acc I.src[idx] j)
        entries) (numNodes + (matchList I.src[idx] I.tgt).length) s' ∧
      s'.regs regI = idx + 1 := by
  dsimp only [huntSzymanskiFitsWidth] at hw
  obtain ⟨hlo_le, hhi_le, hslice_rev, hslice_len⟩ :=
    perm_slice_eq_matchList I.tgt perm I.src[idx] hperm hstable
  refine WP.exists_execWithin ?_
  unfold rowBody
  wram_call (findMatchRange_exec hw hperm hidx s hbase htm hI) with s₁
    ⟨hb₁, htm₁, hA₁, hI₁, hML₁, hMH₁⟩
  wram_call (rowInnerLoop_exec (idx := idx) hw hperm hnodes hlo_le hhi_le hslice_rev hslice_len
      s₁ hb₁ htm₁ hA₁ hI₁ hML₁ hMH₁) with s₂ ⟨hb₂, htm₂, hI₂⟩
  wram_exec * [hI₂, hb₂.rOne]
  exact ⟨by struct_frame hb₂,
    htm₂.of_mem_eq rfl (by wram_simp [htm₂.rLen]) (by wram_simp [htm₂.rPtr]),
    by wram_simp [hI₂, hb₂.rOne]⟩

private theorem tracebackLoop_exec {w poolBase outAddr : ℕ} {wLast : List ℕ}
    (hfit : Fits w (outAddr + wLast.length + 1))
    (s : Data 24) (hout : s.regs out = outAddr)
    (h0 : s.regs regZero = 0) (h1 : s.regs regOne = 1) (hmid : s.regs regMid = wLast.length)
    (hhdr : s.mem outAddr = wLast.length)
    (hch : ChainHolds poolBase outAddr s.mem (s.regs regT1) wLast) :
    ∃ s', ExecWithin w (.loop (.lt regZero regMid) tracebackStep) s s' (9 * wLast.length + 2) ∧
      s'.mem outAddr = wLast.length ∧ Block.HoldsList (outAddr + 1) wLast s'.mem := by
  let TBInv (rest : List ℕ) (q : Data 24) : Prop :=
    ∃ pref suff, pref ++ suff = wLast ∧ rest = pref.reverse ∧ q.regs regMid = pref.length ∧
      q.mem outAddr = wLast.length ∧ ChainHolds poolBase outAddr q.mem (q.regs regT1) pref ∧
      Block.HoldsList (outAddr + 1 + pref.length) suff q.mem
  refine WP.exists_execWithin ?_
  wram_fold TBInv over wLast.reverse cost (fun _ => 7)
  case init => exact ⟨wLast, [], List.append_nil _, rfl, hmid, hhdr, hch, Block.holdsList_nil _ _⟩
  case exit =>
    rintro v m ⟨pref, _, _, hrev, hmidq, _, _, _⟩
    wram_simp [tracebackStep, h0, show pref = [] by simpa using hrev.symm,
      List.length_nil] at hmidq ⊢; omega
  case step =>
    rintro c rest v m ⟨pref, suff, hsplit, hrev, hmidq, hhdrq, hchq, hholdq⟩
    wram_simp [tracebackStep] at hmidq hhdrq hchq hholdq
    have hpref : pref = rest.reverse ++ [c] := by
      simpa [List.reverse_cons] using congrArg List.reverse hrev.symm
    have hlen_w : rest.length < wLast.length := by
      have := congrArg List.length hsplit
      simp only [hpref, List.length_append, List.length_reverse,
        List.length_singleton] at this; omega
    obtain ⟨hp1, hp2, hm_ch, hch_prev⟩ := (hpref ▸ hchq).snoc_inv
    have hvmid : v regMid = rest.length + 1 := by simpa [hpref] using hmidq
    refine ⟨by wram_simp [h0, hvmid], ?_⟩
    wram_exec * [tracebackStep, hvmid, h1, hout, hm_ch]
    refine ⟨rest.reverse, c :: suff, by simpa [hpref, List.append_assoc] using hsplit,
      by simp, by wram_simp [hvmid, h1, List.length_reverse], by wram_simp [hout, hvmid, h1, hhdrq],
      by wram_simp [hout, hvmid, h1, hm_ch]
         exact hch_prev.mono le_rfl fun a _ ha => by update_simp,
      by wram_simp [hout, hvmid, h1, hm_ch, List.length_reverse, Block.holdsList_cons_iff]
         exact ⟨by update_simp,
           (show outAddr + 1 + rest.length + 1 = outAddr + 1 + pref.length by
             simp [hpref]; omega) ▸
           hholdq.frame fun a ha1 _ => by
             simp only [hpref, List.length_append, List.length_reverse,
               List.length_singleton] at ha1
             update_simp⟩⟩
  case post =>
    rintro v m ⟨pref, suff, hsplit, hrev, _, hhdrq, _, hholdq⟩
    wram_simp [tracebackStep, show pref = [] by simpa using hrev.symm] at hsplit hhdrq hholdq
    exact ⟨by simp only [List.map_const', List.sum_replicate, smul_eq_mul,
      List.length_reverse]; omega, hhdrq, hsplit ▸ hholdq⟩

private theorem tracebackCode_exec {I : WordSeqPair} {perm : List ℕ}
    {entries : List (ThreshEntry ℕ)} {numNodes w : ℕ}
    (hw : huntSzymanskiFitsWidth I w) (hnodes : numNodes ≤ matchPairs I.src I.tgt)
    (hwords : ∀ k (hk : k < entries.length), entries[k].word.length = k + 1)
    (s : Data 24) (hbase : BaseState I perm s) (htm : TraceMem I entries numNodes s) :
    ∃ s', ExecWithin w tracebackCode s s' (9 * I.tgt.length + 10) ∧
      outputList s'.mem (s'.regs out) = ((entries.getLast?.map ThreshEntry.word).getD []) ∧
      s'.regs threshLen = entries.length ∧
      Fits w (s'.regs out + ((entries.getLast?.map ThreshEntry.word).getD []).length) := by
  dsimp only [huntSzymanskiFitsWidth] at hw
  let poolBase := 3 + I.src.length + 4 * I.tgt.length
  let outAddr := poolBase + 2 * numNodes
  have hlen_le := htm.len_le
  refine WP.exists_execWithin ?_
  unfold tracebackCode
  wram_exec * [tracebackHeader, hbase.rZero, htm.rPtr, htm.rLen]
  · let wLast := entries[entries.length - 1].word
    have hwLast_len : wLast.length = entries.length := by
      have := hwords (entries.length - 1) (by omega)
      dsimp only [wLast]; omega
    have hgetLast : ((entries.getLast?.map ThreshEntry.word).getD []) = wLast := by
      rw [List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (by omega : entries.length - 1 < entries.length)]
      rfl
    obtain ⟨linkList, hll_len, hll_holds, hll_chains⟩ := htm.links
    have hptr0 := hll_holds.get (entries.length - 1) (by omega)
    wram_exec * [tracebackPrep, hbase.rOne, hbase.rLinkBase, htm.rLen, htm.rPtr, hptr0]
    wram_call (tracebackLoop_exec (poolBase := poolBase) (outAddr := outAddr) (wLast := wLast) ..)
      framed [outAddr, poolBase, htm.rPtr, htm.rLen, hbase.rZero, hbase.rOne, hwLast_len, hptr0]
      with v₃ m₃ ⟨hhdr₃, hhold₃⟩
    · refine ⟨by omega, ?_, by rw [hgetLast, hwLast_len]; fits⟩
      rw [hgetLast, outputList_eq_iff]
      exact ⟨hhdr₃.trans hwLast_len.symm, hhold₃⟩
    · exact (hll_chains (entries.length - 1) (by omega)).mono le_rfl fun a _ ha => by update_simp
  · obtain rfl : entries = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨by simp [outputList_eq_iff, Block.holdsList_nil], by wram_simp [htm.rLen],
      by wram_simp [htm.rPtr, List.getLast?_nil, Option.map_none, Option.getD_none,
        List.length_nil]; fits⟩

/-! ## Section 4: End-to-end execution certificate and uniform time bounds -/

private theorem init_holds_src_tgt (I : WordSeqPair) :
    Block.HoldsList 3 I.src (Data.init I.encode : Data 24).mem ∧
    Block.HoldsList (3 + I.src.length) I.tgt (Data.init I.encode : Data 24).mem := by
  have h1 := Block.holdsList_append_iff.mp (Block.holdsList_init (r := 24) I.encode)
  exact ⟨(Block.holdsList_append_iff.mp h1.1).2,
    by simpa [Nat.add_comm, Nat.add_left_comm] using h1.2⟩

private theorem huntOuterLoop_exec {I : WordSeqPair} {perm : List ℕ} {w : ℕ}
    (hw : huntSzymanskiFitsWidth I w) (hperm : perm.Perm (List.range I.tgt.length))
    (hstable : perm.Pairwise (StableKeyOrder I.tgt))
    (s₂ : Data 24) (hb₂ : BaseState I perm s₂) (htm₂ : TraceMem I [] 0 s₂)
    (hI₂ : s₂.regs regI = 0) :
    ∃ s₃, ExecWithin w (.loop (.lt regI regM) rowBody) s₂ s₃
        (I.src.length * (30 * (Nat.log 2 I.tgt.length + 1) + 16) +
          matchPairs I.src I.tgt * (13 * (Nat.log 2 I.tgt.length + 1) + 26) + 2) ∧
      BaseState I perm s₃ ∧
      TraceMem I (huntSzymanskiTrace I.src I.tgt) (matchPairs I.src I.tgt) s₃ := by
  let OutInv (rest : List ℕ) (q : Data 24) : Prop :=
    ∃ done, done ++ rest = I.src ∧ q.regs regI = done.length ∧ BaseState I perm q ∧
      TraceMem I (huntSzymanskiTrace done I.tgt) (matchPairs done I.tgt) q
  refine WP.exists_execWithin ?_
  wram_fold OutInv over I.src
    cost (fun a => 30 * (Nat.log 2 I.tgt.length + 1) +
      (matchList a I.tgt).length * (13 * (Nat.log 2 I.tgt.length + 1) + 26) + 14)
  case init => exact ⟨[], rfl, hI₂, hb₂, by simpa [huntSzymanskiTrace, matchPairs] using htm₂⟩
  case exit =>
    rintro v m ⟨done, hdone, hIq, hbq, _⟩
    have := hbq.rM
    obtain rfl : done = I.src := by simpa using hdone
    omega
  case step =>
    rintro a rest v m ⟨done, hdone, hIq, hbq, htmq⟩
    have hidx_lt : done.length < I.src.length := by
      have := congrArg List.length hdone
      simp only [List.length_append, List.length_cons] at this; omega
    have ha_eq : I.src[done.length] = a := by simp [← hdone]
    have hnodes_le : matchPairs done I.tgt + (matchList I.src[done.length] I.tgt).length ≤
        matchPairs I.src I.tgt := by
      rw [ha_eq, ← hdone, matchPairs_append_left]
      simp only [matchPairs, List.map_cons, List.sum_cons]; omega
    refine ⟨by have := hbq.rM; omega, ?_⟩
    wram_call (rowBody_exec hw hperm hstable hidx_lt hnodes_le _ hbq htmq hIq) framed with v' m'
      ⟨hbq', htmq', hIq'⟩
    exact ⟨by rw [ha_eq], done ++ [a], by simpa [List.append_assoc] using hdone,
      by simpa using hIq', hbq', by
        simpa only [huntSzymanskiTrace, matchPairs, matchPairs_append_left, ha_eq, List.map_append,
          List.sum_append, List.foldl_append, List.foldl_cons, List.foldl_nil, List.map_singleton,
          List.sum_singleton] using htmq'⟩
  case post =>
    rintro v m ⟨done, hdone, _, hbq, htmq⟩
    obtain rfl : done = I.src := by simpa using hdone
    exact ⟨by simp only [matchPairs, Nat.add_assoc, List.sum_map_add, List.sum_map_mul_right,
      List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_add]; omega, hbq, htmq⟩

private theorem huntSzymanskiTime_pos (I : WordSeqPair) : 1 ≤ huntSzymanskiTime I :=
  Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _)

/-- **End-to-end Word-RAM execution of Hunt–Szymanski LCS.** At any fitting word width `w`,
`huntSzymanskiCode` halts within `huntSzymanskiTime I - 1` instructions (so adding `halt` stays
within `huntSzymanskiTime I`), placing `huntSzymanskiLCS I.src I.tgt` as a length-prefixed array
at `HuntSzymanskiReg.out` and `lcsLength I.src I.tgt` in `HuntSzymanskiReg.threshLen`. -/
theorem huntSzymanskiCode_exec {w : ℕ} (I : WordSeqPair) (hw : huntSzymanskiFitsWidth I w) :
    ∃ y, ExecWithin w huntSzymanskiCode (.init I.encode) y (huntSzymanskiTime I - 1) ∧
      outputList y.mem (y.regs out) = huntSzymanskiLCS I.src I.tgt ∧
      y.regs threshLen = lcsLength I.src I.tgt ∧
      Fits w (y.regs out + (huntSzymanskiLCS I.src I.tgt).length) := by
  dsimp only [huntSzymanskiFitsWidth] at hw
  obtain ⟨hx0, hy0⟩ := init_holds_src_tgt I
  refine WP.exists_execWithin ?_
  unfold huntSzymanskiCode
  wram_exec * [huntSetup,
    show (Data.init I.encode : Data 24).mem 1 = I.src.length by simp [WordSeqPair.encode],
    show (Data.init I.encode : Data 24).mem 2 = I.tgt.length by simp [WordSeqPair.encode]]
  wram_call (MergeSort.mergeSortPerm_exec (kb := 3 + I.src.length)
      (pb := 3 + I.src.length + I.tgt.length) (bb := 3 + I.src.length + 2 * I.tgt.length)
      I.tgt ..) renamed sortMap_injective [sortMap, hy0]
    with s₁ ⟨⟨perm, hmod, hph, hperm, hst, _, _, _, _, _⟩, hout_sort⟩
  have hb₁ : BaseState I perm s₁ :=
    { rZero := by regs_frame, rOne := by regs_frame, rM := by regs_frame, rN := by regs_frame,
      rXBase := by regs_frame, rYBase := by regs_frame, rPermBase := by regs_frame,
      rThreshBase := by regs_frame,
      rLinkBase := by
        have : s₁.regs regLinkBase =
            3 + I.src.length + I.tgt.length + I.tgt.length + I.tgt.length := by regs_frame
        omega,
      rPoolBase := by
        have : s₁.regs regPoolBase =
            3 + I.src.length + I.tgt.length + I.tgt.length + I.tgt.length + I.tgt.length := by
          regs_frame
        omega,
      xHolds := hx0.frame fun a _ _ => by mem_frame,
      yHolds := hy0.frame fun a _ _ => by mem_frame,
      permHolds := hph }
  wram_exec * [huntLoopInit, hb₁.rPoolBase]
  wram_call (huntOuterLoop_exec hw hperm hst _ (by struct_frame hb₁)
      { sorted := .nil, lt_n := (fun _ h => nomatch h), len_le := Nat.zero_le _,
        rLen := by wram_simp [List.length_nil], rPtr := by wram_simp [hb₁.rPoolBase],
        threshHolds := Block.holdsList_nil _ _,
        links := ⟨[], rfl, Block.holdsList_nil _ _, fun _ hk => nomatch hk⟩ }
      (by wram_simp)) framed with v₃ m₃ ⟨hb₃, htm₃⟩
  wram_call (tracebackCode_exec hw le_rfl (length_word_huntSzymanskiTrace I.src I.tgt) _ hb₃ htm₃)
    framed with v₄ m₄ ⟨hout₄, htl₄, hfit₄⟩
  have htr_len : (huntSzymanskiTrace I.src I.tgt).length = lcsLength I.src I.tgt := by
    simpa only [List.length_map, (huntSzymanskiThresh_spec I.src I.tgt).2.2.1] using
      congrArg List.length (map_pos_huntSzymanskiTrace I.src I.tgt)
  have hclog : Nat.clog 2 I.tgt.length ≤ Nat.log 2 I.tgt.length + 1 :=
    (Nat.eq_zero_or_pos I.tgt.length).elim (fun h0 => by simp [h0]) fun _ =>
      (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.lt_pow_succ_log_self (by decide) _).le
  refine ⟨?_, hout₄, htl₄.trans htr_len, hfit₄⟩
  rw [Nat.le_sub_iff_add_le (huntSzymanskiTime_pos I)]
  unfold huntSzymanskiTime
  nlinarith [Nat.mul_le_mul_left (52 * I.tgt.length) hclog, Nat.succ_pos (Nat.log 2 I.tgt.length)]

/-- **Word-RAM running time of Hunt–Szymanski LCS reconstruction.** The fixed deterministic,
width-blind program `huntSzymanskiProgram` computes the verified longest common subsequence
`huntSzymanskiLCS I.src I.tgt` (satisfying `huntSzymanskiLCS_spec`) in at most
`66 * (matchPairs I.src I.tgt + |I.src| + |I.tgt| + 1) * (⌊log₂ |I.tgt|⌋ + 1)` instructions at
every fitting word width `w`. -/
theorem computesListInTime_huntSzymanskiLCS :
    huntSzymanskiProgram.ComputesListInTime (fun _ => WordSeqPair.encode)
      (fun I _ => huntSzymanskiTime I) huntSzymanskiFitsWidth
      (fun I => huntSzymanskiLCS I.src I.tgt) :=
  (huntSzymanskiCode.computesListInTime_program out
    (time := fun I _ => huntSzymanskiTime I - 1) fun I _ hw _ =>
      let ⟨y, he, hout, _, hfit⟩ := huntSzymanskiCode_exec I hw
      ⟨y, he, hout, hfit⟩).mono (fun I _ =>
    le_of_eq (Nat.sub_add_cancel (huntSzymanskiTime_pos I))) fun _ _ h => h

/-- **Word-RAM running time of Hunt–Szymanski LCS length.** The fixed deterministic, width-blind
program `huntSzymanskiLengthProgram` computes `lcsLength I.src I.tgt` in at most
`66 * (matchPairs I.src I.tgt + |I.src| + |I.tgt| + 1) * (⌊log₂ |I.tgt|⌋ + 1)` instructions at
every fitting word width `w`. -/
theorem computesInTime_huntSzymanskiLength :
    huntSzymanskiLengthProgram.ComputesInTime (fun _ => WordSeqPair.encode)
      (fun I _ => huntSzymanskiTime I) huntSzymanskiFitsWidth
      (fun I => lcsLength I.src I.tgt) :=
  (huntSzymanskiCode.computesInTime_program threshLen
    (time := fun I _ => huntSzymanskiTime I - 1) fun I _ hw _ =>
      let ⟨y, he, _, hlen, _⟩ := huntSzymanskiCode_exec I hw
      ⟨y, he, hlen⟩).mono (fun I _ => by have := huntSzymanskiTime_pos I; omega) fun _ _ h => h

/-- Uniform Word-RAM computability of `lcsLength I.src I.tgt` in sparse Hunt–Szymanski time
`66 * (matchPairs I.src I.tgt + |I.src| + |I.tgt| + 1) * (⌊log₂ |I.tgt|⌋ + 1)`, bundling width
admissibility (`huntSzymanskiInputAdmissible`). -/
theorem uniformComputableInTime_huntSzymanskiLength :
    UniformComputableInTime .standard (fun I : WordSeqPair => lcsLength I.src I.tgt)
      (fun _ => WordSeqPair.encode)
      (fun I _ => huntSzymanskiTime I)
      huntSzymanskiFitsWidth :=
  ⟨24, huntSzymanskiLengthProgram, computesInTime_huntSzymanskiLength,
    huntSzymanskiInputAdmissible⟩

end Cslib.Algorithms.WordRAM.EditDistance
