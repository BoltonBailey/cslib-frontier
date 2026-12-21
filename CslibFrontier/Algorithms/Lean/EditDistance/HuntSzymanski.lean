/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.EditDistance.LCS
public import CslibFrontier.Algorithms.Lean.Query.BinarySearch
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Fin

/-!
# Hunt–Szymanski sparse longest common subsequence

The sparse match-list and threshold-array longest common subsequence algorithm of
[Hunt and Szymanski][HuntSzymanski1977] (surveyed in [Apostolico][Apostolico1997]),
reusing the canonical subsequence semantics `Cslib.Algorithms.Lean.EditDistance.lcsLength` and
threshold bisection `Cslib.Algorithms.Lean.lowerBound`.

For each letter `a` of `x` read left to right, the algorithm visits only its matching indices in
`y` (`matchList a y`) in strictly decreasing order—a total of `matchPairs x y` match points across
the entire run—and maintains the strictly increasing threshold array `T` (`huntSzymanskiThresh`),
where `T[k]` is the least zero-based index `j < |y|` such that `x` and `y.take (j + 1)` share a
common subsequence of length `k + 1`. Each match point `j` locates the first threshold index `k`
with `j ≤ T[k]` by binary search (`lowerBound`) and lowers `T[k]` to `j` (or appends `j` when
`k = T.length`). Carrying a realizing common subsequence alongside each threshold entry
(`huntSzymanskiTrace`, `huntSzymanskiLCS`) yields an optimal common subsequence directly.

Checked Word-RAM realizations with `O((matchPairs x y + |x| + |y|) · (⌊log₂ |y|⌋ + 1))`
instruction bounds live in `CslibFrontier.Algorithms.WordRAM.EditDistance.HuntSzymanski`.

## Main definitions

* `Cslib.Algorithms.Lean.EditDistance.matchList`: strictly decreasing list of target indices
  matching a letter `a`.
* `Cslib.Algorithms.Lean.EditDistance.matchPairs`: total number `r` of matching index pairs
  `(i, j)` with `x[i] = y[j]`.
* `Cslib.Algorithms.Lean.EditDistance.threshStep`,
  `Cslib.Algorithms.Lean.EditDistance.huntSzymanskiRow`,
  `Cslib.Algorithms.Lean.EditDistance.huntSzymanskiThresh`,
  `Cslib.Algorithms.Lean.EditDistance.huntSzymanskiLength`: threshold-array sparse traversal and
  computed LCS length.
* `Cslib.Algorithms.Lean.EditDistance.ThreshEntry`,
  `Cslib.Algorithms.Lean.EditDistance.threshStepEntry`,
  `Cslib.Algorithms.Lean.EditDistance.huntSzymanskiTrace`,
  `Cslib.Algorithms.Lean.EditDistance.huntSzymanskiLCS`: witness-carrying sparse traversal
  reconstructing an optimal common subsequence.

## Main results

* `Cslib.Algorithms.Lean.EditDistance.matchPairs_eq_card`, `matchPairs_le_mul`, `matchPairs_comm`,
  `lcsLength_le_matchPairs`: combinatorial characterizations of the matching-pairs parameter `r`.
* `Cslib.Algorithms.Lean.EditDistance.huntSzymanskiThresh_spec`: exact threshold characterization
  of `huntSzymanskiThresh x y` against `lcsLength x (y.take j)`.
* `Cslib.Algorithms.Lean.EditDistance.huntSzymanskiLength_eq_lcsLength`:
  `huntSzymanskiLength x y = lcsLength x y`.
* `Cslib.Algorithms.Lean.EditDistance.huntSzymanskiLCS_spec`: `huntSzymanskiLCS x y` is a common
  subsequence of `x` and `y` attaining `lcsLength x y`.

## References

* [A. Apostolico, *String Editing and Longest Common Subsequences*][Apostolico1997]
* [J. W. Hunt and T. G. Szymanski, *A Fast Algorithm for Computing Longest Common
  Subsequences*][HuntSzymanski1977]
-/

public section

namespace Cslib.Algorithms.Lean.EditDistance

open Cslib.Algorithms.Lean (lowerBound lowerBound_bounds lowerBound_spec)
open scoped List

section ThresholdDefs

variable {α : Type*}

/-- Update the strictly increasing threshold list `T` with a target match index `j`, locating the
first entry `≥ j` via `lowerBound` and replacing it (or appending `j` if all entries are `< j`). -/
@[expose] def threshStep (T : List ℕ) (j : ℕ) : List ℕ :=
  let k := lowerBound (fun i => decide (T.getD i 0 < j)) 0 T.length
  if k = T.length then T ++ [j] else T.set k j

/-- One threshold entry carrying the minimal target end-index `pos` together with a realizing
common subsequence `word`. -/
structure ThreshEntry (α : Type*) where
  /-- Zero-based target index in `y` at which `word` ends. -/
  pos : ℕ
  /-- A common subsequence realizing this threshold level. -/
  word : List α
  deriving DecidableEq, Repr

/-- Witness-carrying Hunt–Szymanski threshold update for a match of letter `a` at target index
`j`. -/
@[expose] def threshStepEntry (entries : List (ThreshEntry α)) (a : α) (j : ℕ) :
    List (ThreshEntry α) :=
  let k := lowerBound (fun i => decide ((entries.getD i ⟨0, []⟩).pos < j)) 0 entries.length
  let w := if k = 0 then [a] else (entries.getD (k - 1) ⟨0, []⟩).word ++ [a]
  if k = entries.length then entries ++ [⟨j, w⟩] else entries.set k ⟨j, w⟩

private theorem map_pos_threshStepEntry (entries : List (ThreshEntry α)) (a : α) (j : ℕ) :
    (threshStepEntry entries a j).map ThreshEntry.pos =
      threshStep (entries.map ThreshEntry.pos) j := by
  have hpred : (fun i => decide ((entries.getD i ⟨0, []⟩).pos < j)) =
      (fun i => decide ((entries.map ThreshEntry.pos).getD i 0 < j)) := by
    funext i
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases entries[i]? <;> rfl
  unfold threshStepEntry threshStep
  simp only [List.length_map, hpred]
  split_ifs <;> simp [List.map_set]

/-- Length of `threshStepEntry entries a j`: either `entries.length` (in-place update) or
`entries.length + 1` (append). -/
theorem length_threshStepEntry (entries : List (ThreshEntry α)) (a : α) (j : ℕ) :
    (threshStepEntry entries a j).length =
      max entries.length
        (lowerBound (fun i => decide ((entries.getD i ⟨0, []⟩).pos < j)) 0 entries.length + 1) := by
  set k := lowerBound (fun i => decide ((entries.getD i ⟨0, []⟩).pos < j)) 0 entries.length
  have hle : k ≤ entries.length := by
    simpa only [Nat.max_eq_right (Nat.zero_le _)] using
      (lowerBound_bounds (fun i => decide ((entries.getD i ⟨0, []⟩).pos < j)) 0 entries.length).2
  unfold threshStepEntry
  dsimp only
  by_cases h : k = entries.length
  · rw [ite_eq_left h, List.length_append, List.length_singleton]
    omega
  · rw [ite_eq_right h, List.length_set]
    omega

/-- Entry-wise specification of `threshStepEntry entries a j`. -/
theorem getElem_threshStepEntry (entries : List (ThreshEntry α)) (a : α) (j : ℕ)
    (i : ℕ) (hi : i < (threshStepEntry entries a j).length) :
    let k := lowerBound (fun m => decide ((entries.getD m ⟨0, []⟩).pos < j)) 0 entries.length
    (threshStepEntry entries a j)[i] =
      if h : i = k then ⟨j, if k = 0 then [a] else (entries.getD (k - 1) ⟨0, []⟩).word ++ [a]⟩
      else entries[i]'(by
        have := length_threshStepEntry entries a j
        have := (lowerBound_bounds (fun m => decide ((entries.getD m ⟨0, []⟩).pos < j))
          0 entries.length).2
        omega) := by
  dsimp only
  set k := lowerBound (fun m => decide ((entries.getD m ⟨0, []⟩).pos < j)) 0 entries.length
  have hle : k ≤ entries.length := by
    simpa only [Nat.max_eq_right (Nat.zero_le _)] using
      (lowerBound_bounds (fun m => decide ((entries.getD m ⟨0, []⟩).pos < j)) 0 entries.length).2
  have hlen : (threshStepEntry entries a j).length = max entries.length (k + 1) :=
    length_threshStepEntry entries a j
  set w : List α := if k = 0 then [a] else (entries.getD (k - 1) ⟨0, []⟩).word ++ [a]
  by_cases heq : k = entries.length
  · have hstep : threshStepEntry entries a j = entries ++ [ThreshEntry.mk j w] := ite_eq_left heq
    by_cases hik : i = k
    · rw [dite_eq_left hik]
      simp only [hstep, hik, heq, List.getElem_append_right le_rfl, Nat.sub_self,
        List.getElem_singleton]
    · rw [dite_eq_right hik]
      simp only [hstep]
      exact List.getElem_append_left (by omega)
  · have hstep : threshStepEntry entries a j = entries.set k (ThreshEntry.mk j w) :=
      ite_eq_right heq
    by_cases hik : i = k
    · rw [dite_eq_left hik]
      simp only [hstep, hik, List.getElem_set_self]
    · rw [dite_eq_right hik]
      simp only [hstep]
      exact List.getElem_set_ne (Ne.symm hik) _

/-- Target position stored at index `i` after `threshStepEntry entries a j`. -/
theorem pos_getElem_threshStepEntry (entries : List (ThreshEntry α)) (a : α) (j : ℕ)
    (i : ℕ) (hi : i < (threshStepEntry entries a j).length) :
    let k := lowerBound (fun m => decide ((entries.getD m ⟨0, []⟩).pos < j)) 0 entries.length
    (threshStepEntry entries a j)[i].pos =
      if h : i = k then j
      else (entries[i]'(by
        have := length_threshStepEntry entries a j
        have := (lowerBound_bounds (fun m => decide ((entries.getD m ⟨0, []⟩).pos < j))
          0 entries.length).2
        omega)).pos := by
  dsimp only
  rw [getElem_threshStepEntry entries a j i hi]
  split_ifs <;> rfl

/-- Bisection specification for locating the first threshold position `≥ j` in a strictly
increasing threshold-entry list. -/
theorem lowerBound_threshEntry_spec {entries : List (ThreshEntry α)} {j : ℕ}
    (hsort : (entries.map ThreshEntry.pos).Pairwise (· < ·)) :
    let k := lowerBound (fun i => decide ((entries.getD i ⟨0, []⟩).pos < j)) 0 entries.length
    k ≤ entries.length ∧
    (∀ i (hi : i < entries.length), i < k → entries[i].pos < j) ∧
    (∀ i (hi : i < entries.length), k ≤ i → j ≤ entries[i].pos) := by
  let pred : ℕ → Bool := fun i => decide ((entries.getD i ⟨0, []⟩).pos < j)
  have hpw := List.pairwise_iff_getElem.mp hsort
  simp only [List.length_map, List.getElem_map] at hpw
  have hmono : ∀ m m', 0 ≤ m → m ≤ m' → m' < entries.length →
      pred m' = true → pred m = true := by
    intro m m' _ hmm' hm' ht
    simp only [pred, decide_eq_true_eq, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hm', List.getElem?_eq_getElem (by omega : m < entries.length),
      Option.getD_some] at ht ⊢
    rcases eq_or_lt_of_le hmm' with rfl | hlt
    · exact ht
    · have := hpw m m' (by omega) hm' hlt
      omega
  obtain ⟨_, hk_le, hlt_seg, hge_seg⟩ := lowerBound_spec pred hmono
  refine ⟨by simpa only [Nat.max_eq_right (Nat.zero_le _)] using hk_le, fun i hi hik => ?_,
    fun i hi hki => ?_⟩
  · simpa [pred, List.getD_eq_getElem?_getD, hi] using hlt_seg i (Nat.zero_le _) hik
  · simpa [pred, List.getD_eq_getElem?_getD, hi] using hge_seg i hki hi

/-- `threshStepEntry` preserves strict monotonicity of threshold positions. -/
theorem pairwise_map_pos_threshStepEntry {entries : List (ThreshEntry α)} {a : α} {j : ℕ}
    (hsort : (entries.map ThreshEntry.pos).Pairwise (· < ·)) :
    ((threshStepEntry entries a j).map ThreshEntry.pos).Pairwise (· < ·) := by
  obtain ⟨hk_le, hlt_lt, hge_ge⟩ := lowerBound_threshEntry_spec (j := j) hsort
  set k := lowerBound (fun i => decide ((entries.getD i ⟨0, []⟩).pos < j)) 0 entries.length
  have hlen : (threshStepEntry entries a j).length = max entries.length (k + 1) :=
    length_threshStepEntry entries a j
  have hpw := List.pairwise_iff_getElem.mp hsort
  simp only [List.length_map, List.getElem_map] at hpw
  rw [List.pairwise_iff_getElem]
  intro p q hp hq hpq
  simp only [List.length_map] at hp hq
  simp only [List.getElem_map, pos_getElem_threshStepEntry entries a j p hp,
    pos_getElem_threshStepEntry entries a j q hq]
  split_ifs with h1 h2
  · omega
  · have := hpw k q (by omega) (by omega) (by omega)
    have := hge_ge k (by omega) le_rfl
    omega
  · exact hlt_lt p (by omega) (by omega)
  · exact hpw p q (by omega) (by omega) hpq

private theorem sublist_append_singleton_cases {u z : List α} {a : α} (h : z <+ u ++ [a]) :
    z <+ u ∨ ∃ z', z = z' ++ [a] ∧ z' <+ u := by
  obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := List.sublist_append_iff.mp h
  rcases List.sublist_singleton.mp h₂ with rfl | rfl
  · exact Or.inl (by simpa using h₁)
  · exact Or.inr ⟨l₁, rfl, h₁⟩

private theorem sublist_take_append_singleton {y z : List α} {a : α} {j : ℕ} (hj : j ≤ y.length)
    (h : z ++ [a] <+ y.take j) :
    ∃ p, p < j ∧ ∃ hp : p < y.length, y[p] = a ∧ z <+ y.take p := by
  induction j with
  | zero => simp at h
  | succ j ih =>
    have hjlt : j < y.length := by omega
    rw [List.take_succ_eq_append_getElem hjlt] at h
    rcases sublist_append_singleton_cases h with h1 | ⟨z', hz', hsub⟩
    · obtain ⟨p, hp, hpy, hy, hzp⟩ := ih (by omega) h1
      exact ⟨p, by omega, hpy, hy, hzp⟩
    · obtain ⟨rfl, ha⟩ := List.append_inj hz' (by grind)
      exact ⟨j, Nat.lt_succ_self j, hjlt, (List.singleton_inj.mp ha).symm, hsub⟩

end ThresholdDefs

variable {α : Type*} [DecidableEq α]

/-! ## Match lists and the matching-pairs parameter `r` -/

/-- The zero-based positions `j < y.length` where `y[j] = a`, in strictly decreasing order. -/
@[expose] def matchList (a : α) (y : List α) : List ℕ :=
  ((List.range y.length).filter fun j => decide (y[j]? = some a)).reverse

/-- `j` belongs to `matchList a y` iff `j < y.length` and `y[j] = a`. -/
theorem mem_matchList_iff {a : α} {y : List α} {j : ℕ} :
    j ∈ matchList a y ↔ ∃ hj : j < y.length, y[j] = a := by
  simp [matchList, List.getElem?_eq_some_iff]

/-- `matchList a y` is strictly decreasing. -/
theorem pairwise_gt_matchList (a : α) (y : List α) : (matchList a y).Pairwise (· > ·) := by
  rw [matchList, List.pairwise_reverse]
  exact List.pairwise_lt_range.filter _

/-- Every match list has length at most `y.length`. -/
theorem length_matchList_le (a : α) (y : List α) : (matchList a y).length ≤ y.length := by
  rw [matchList, List.length_reverse]
  exact (List.length_filter_le _ _).trans (by rw [List.length_range])

/-- The number of matching index pairs `(i, j)` with `x[i] = y[j]` (the Hunt–Szymanski sparsity
parameter `r`). -/
@[expose] def matchPairs (x y : List α) : ℕ :=
  (x.map fun a => (matchList a y).length).sum

@[simp] theorem matchPairs_nil_left (y : List α) : matchPairs [] y = 0 := rfl

@[simp] theorem matchPairs_nil_right (x : List α) : matchPairs x [] = 0 := by
  simp [matchPairs, matchList]

theorem matchPairs_append_left (x₁ x₂ y : List α) :
    matchPairs (x₁ ++ x₂) y = matchPairs x₁ y + matchPairs x₂ y := by
  simp [matchPairs, List.map_append, List.sum_append]

private theorem length_matchList_eq_card (a : α) (y : List α) :
    (matchList a y).length =
      ((Finset.univ : Finset (Fin y.length)).filter fun j => y[j] = a).card := by
  rw [← List.toFinset_card_of_nodup ((pairwise_gt_matchList a y).imp ne_of_gt),
    ← Finset.card_image_of_injective _ Fin.val_injective]
  congr 1
  ext j
  simp [mem_matchList_iff, Fin.exists_iff]

/-- `matchPairs x y` equals the cardinality of `{(i, j) | x[i] = y[j]}`. -/
theorem matchPairs_eq_card (x y : List α) :
    matchPairs x y =
      ((Finset.univ : Finset (Fin x.length × Fin y.length)).filter
        fun p => x[p.1] = y[p.2]).card := by
  rw [matchPairs, ← List.ofFn_getElem_eq_map x (fun a => (matchList a y).length), List.sum_ofFn]
  simp_rw [length_matchList_eq_card]
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun p _ => (p.1, p.2))
    (fun _ hp => by simpa [eq_comm] using hp)
    (fun _ _ _ _ h => Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h)))
    (fun p hp => ⟨⟨p.1, p.2⟩, by
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp.symm, rfl⟩)

/-- The number of matching pairs is at most `|x| · |y|`. -/
theorem matchPairs_le_mul (x y : List α) : matchPairs x y ≤ x.length * y.length := by
  rw [matchPairs_eq_card]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- The number of matching pairs is symmetric in `x` and `y`. -/
theorem matchPairs_comm (x y : List α) : matchPairs x y = matchPairs y x := by
  rw [matchPairs_eq_card, matchPairs_eq_card]
  exact Finset.card_bij (fun p _ => (p.2, p.1))
    (fun _ hp => by simpa [eq_comm] using hp)
    (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    (fun p hp => ⟨(p.2, p.1), by simpa [eq_comm] using hp, rfl⟩)

/-- Every common subsequence of `x` and `y` matches each of its letters to a distinct pair, so
`lcsLength x y ≤ matchPairs x y`. -/
theorem lcsLength_le_matchPairs (x y : List α) : lcsLength x y ≤ matchPairs x y := by
  induction x with
  | nil => simp
  | cons a x ih =>
    obtain ⟨hx, hy, hlen⟩ := lcs_spec (a :: x) y
    generalize lcs (a :: x) y = z at hx hy hlen
    simp only [matchPairs, List.map_cons, List.sum_cons] at ih ⊢
    cases hx with
    | cons _ hx' =>
      have := length_le_lcsLength hx' hy
      omega
    | cons_cons _ hx' =>
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hy.subset List.mem_cons_self)
      have := List.length_pos_of_mem (mem_matchList_iff.mpr ⟨hj, rfl⟩)
      have := length_le_lcsLength hx' ((List.sublist_cons_self _ _).trans hy)
      simp only [List.length_cons] at hlen
      omega

/-! ## Row and full sparse traversal definitions -/

/-- Process one source character `a` against all its target match positions in strictly decreasing
order. -/
@[expose] def huntSzymanskiRow (y : List α) (T : List ℕ) (a : α) : List ℕ :=
  (matchList a y).foldl threshStep T

/-- Final Hunt–Szymanski threshold array for `x` and `y`. -/
@[expose] def huntSzymanskiThresh (x y : List α) : List ℕ :=
  x.foldl (huntSzymanskiRow y) []

/-- Length of a longest common subsequence computed by the Hunt–Szymanski threshold traversal. -/
@[expose] def huntSzymanskiLength (x y : List α) : ℕ :=
  (huntSzymanskiThresh x y).length

/-- Witness-carrying Hunt–Szymanski sparse traversal over `x` and `y`. -/
@[expose] def huntSzymanskiTrace (x y : List α) : List (ThreshEntry α) :=
  x.foldl (fun entries a => (matchList a y).foldl (fun acc j => threshStepEntry acc a j) entries) []

/-- A longest common subsequence of `x` and `y` reconstructed by the Hunt–Szymanski sparse
traversal. -/
@[expose] def huntSzymanskiLCS (x y : List α) : List α :=
  ((huntSzymanskiTrace x y).getLast?.map ThreshEntry.word).getD []

/-- Projecting target positions out of `huntSzymanskiTrace` yields `huntSzymanskiThresh`. -/
theorem map_pos_huntSzymanskiTrace (x y : List α) :
    (huntSzymanskiTrace x y).map ThreshEntry.pos = huntSzymanskiThresh x y := by
  have hrow (acc : List (ThreshEntry α)) (b : α) :
      huntSzymanskiRow y (acc.map ThreshEntry.pos) b =
        ((matchList b y).foldl (fun e j => threshStepEntry e b j) acc).map ThreshEntry.pos :=
    List.foldl_hom (l := matchList b y) (List.map ThreshEntry.pos) fun e j =>
      (map_pos_threshStepEntry e b j).symm
  cases x with
  | nil => rfl
  | cons a xs =>
    simp only [huntSzymanskiTrace, huntSzymanskiThresh, List.foldl_cons]
    exact (List.foldl_hom (l := xs) (List.map ThreshEntry.pos) hrow).symm.trans
      (congrArg (xs.foldl (huntSzymanskiRow y)) (hrow [] a).symm)

/-! ## Prefix-LCS characterization and row/match invariants -/

/-- Hybrid prefix LCS value after processing all matches of `a` in `y` at positions `≥ bound`. -/
private def partialLcs (u : List α) (a : α) (y : List α) (bound j : ℕ) : ℕ :=
  max (lcsLength u (y.take j))
    (((Finset.Ico bound j).filter fun p => ∃ hp : p < y.length, y[p] = a).sup
      fun p => lcsLength u (y.take p) + 1)

private theorem partialLcs_of_le (u : List α) (a : α) (y : List α) {bound j : ℕ} (h : j ≤ bound) :
    partialLcs u a y bound j = lcsLength u (y.take j) := by
  simp [partialLcs, Finset.Ico_eq_empty_of_le h]

private theorem partialLcs_mono (u : List α) (a : α) (y : List α) (bound : ℕ) {j₁ j₂ : ℕ}
    (h : j₁ ≤ j₂) : partialLcs u a y bound j₁ ≤ partialLcs u a y bound j₂ :=
  max_le_max (lcsLength_mono_right (List.take_prefix_take_left h).sublist)
    (Finset.sup_mono (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right h)))

private theorem partialLcs_zero (u : List α) (a : α) (y : List α) {j : ℕ} (hj : j ≤ y.length) :
    partialLcs u a y 0 j = lcsLength (u ++ [a]) (y.take j) := by
  apply le_antisymm
  · refine max_le (lcsLength_mono_left (List.sublist_append_left u [a]))
      (Finset.sup_le fun p hp => ?_)
    simp only [Finset.mem_filter, Finset.mem_Ico] at hp
    obtain ⟨⟨_, hpj⟩, hpy, hya⟩ := hp
    have hge := lcsLength_append_ge u [a] (y.take p) [a]
    rw [show lcsLength [a] [a] = 1 by simp [lcsLength_cons_cons],
      show y.take p ++ [a] = y.take (p + 1) by
        rw [List.take_succ_eq_append_getElem hpy, hya]] at hge
    exact hge.trans (lcsLength_mono_right (List.take_prefix_take_left (by omega)).sublist)
  · obtain ⟨hx, hy, hlen⟩ := lcs_spec (u ++ [a]) (y.take j)
    rw [← hlen]
    rcases sublist_append_singleton_cases hx with hzu | ⟨z', hz', hzu⟩
    · exact (length_le_lcsLength hzu hy).trans (le_max_left _ _)
    · rw [hz'] at hy ⊢
      obtain ⟨p, hpj, hpy, hya, hzp⟩ := sublist_take_append_singleton hj hy
      have hle : (z' ++ [a]).length ≤ lcsLength u (y.take p) + 1 := by
        simpa using Nat.add_le_add_right (length_le_lcsLength hzu hzp) 1
      exact hle.trans ((Finset.le_sup (f := fun p => lcsLength u (y.take p) + 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, hpj⟩, hpy, hya⟩)).trans
        (le_max_right _ _))

private theorem partialLcs_congr_no_match (u : List α) (a : α) (y : List α) {b₁ b₂ : ℕ}
    (hb : b₁ ≤ b₂) (hno : ∀ p, b₁ ≤ p → p < b₂ → ∀ hp : p < y.length, y[p] ≠ a) (j : ℕ) :
    partialLcs u a y b₁ j = partialLcs u a y b₂ j := by
  unfold partialLcs
  congr 2
  ext p
  simp only [Finset.mem_filter, Finset.mem_Ico]
  exact ⟨fun ⟨⟨h1, h2⟩, hp, hya⟩ => ⟨⟨not_lt.1 fun hlt => hno p h1 hlt hp hya, h2⟩, hp, hya⟩,
    fun ⟨⟨h1, h2⟩, hp, hya⟩ => ⟨⟨by omega, h2⟩, hp, hya⟩⟩

private theorem partialLcs_match_succ (u : List α) (a : α) (y : List α) {p j : ℕ}
    (hp : p < y.length) (hya : y[p] = a) (hpj : p < j) :
    partialLcs u a y p j = max (partialLcs u a y (p + 1) j) (lcsLength u (y.take p) + 1) := by
  unfold partialLcs
  have hico : (Finset.Ico p j).filter (fun q => ∃ hq : q < y.length, y[q] = a) =
      insert p ((Finset.Ico (p + 1) j).filter (fun q => ∃ hq : q < y.length, y[q] = a)) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert]
    grind
  rw [hico, Finset.sup_insert]
  omega

/-- Combined threshold and witness invariant for the inner loop of row `a` after processing all
matches in `[bound, y.length)`. -/
private structure TraceInv (u : List α) (a : α) (y : List α) (bound : ℕ)
    (entries : List (ThreshEntry α)) : Prop where
  sorted : (entries.map ThreshEntry.pos).Pairwise (· < ·)
  lt_len : ∀ e ∈ entries, e.pos < y.length
  iff_le : ∀ (k : ℕ) (hk : k < entries.length) (j : ℕ), j ≤ y.length →
    (k + 1 ≤ partialLcs u a y bound j ↔ entries[k].pos < j)
  le_len : partialLcs u a y bound y.length ≤ entries.length
  word_spec : ∀ (k : ℕ) (hk : k < entries.length),
    entries[k].word.length = k + 1 ∧
    entries[k].word <+ u ++ [a] ∧
    entries[k].word <+ y.take (entries[k].pos + 1) ∧
    (entries[k].pos < bound → entries[k].word <+ u)

private theorem traceInv_relax_bound {u : List α} {a : α} {y : List α} {b₁ b₂ : ℕ}
    {entries : List (ThreshEntry α)} (hb : b₁ ≤ b₂)
    (hno : ∀ p, b₁ ≤ p → p < b₂ → ∀ hp : p < y.length, y[p] ≠ a)
    (h : TraceInv u a y b₂ entries) : TraceInv u a y b₁ entries where
  sorted := h.sorted
  lt_len := h.lt_len
  iff_le k hk j hj := by simpa [partialLcs_congr_no_match u a y hb hno j] using h.iff_le k hk j hj
  le_len := by simpa [partialLcs_congr_no_match u a y hb hno y.length] using h.le_len
  word_spec k hk :=
    let ⟨h1, h2, h3, h4⟩ := h.word_spec k hk
    ⟨h1, h2, h3, fun hlt => h4 (lt_of_lt_of_le hlt hb)⟩

private theorem lowerBound_thresh_spec {u : List α} {a : α} {y : List α} {p : ℕ}
    {entries : List (ThreshEntry α)} (hp : p < y.length) (hinv : TraceInv u a y (p + 1) entries) :
    let k := lowerBound (fun i => decide ((entries.getD i ⟨0, []⟩).pos < p)) 0 entries.length
    k ≤ entries.length ∧
    k = lcsLength u (y.take p) ∧
    (∀ i (hi : i < entries.length), i < k → entries[i].pos < p) ∧
    (∀ i (hi : i < entries.length), k ≤ i → p ≤ entries[i].pos) := by
  obtain ⟨hk_le', hlt_lt, hge_ge⟩ := lowerBound_threshEntry_spec (j := p) hinv.sorted
  set k := lowerBound (fun i => decide ((entries.getD i ⟨0, []⟩).pos < p)) 0 entries.length
  have hfp := partialLcs_of_le u a y (by omega : p ≤ p + 1)
  refine ⟨hk_le', le_antisymm ?_ ?_, hlt_lt, hge_ge⟩
  · cases hkz : k with
    | zero => exact Nat.zero_le _
    | succ k' =>
      exact hfp ▸ (hinv.iff_le k' (by omega) p (by omega)).mpr (hlt_lt k' (by omega) (by omega))
  · rcases eq_or_lt_of_le hk_le' with hkeq | hklt
    · exact hkeq ▸ hfp ▸ (partialLcs_mono u a y (p + 1) (by omega)).trans hinv.le_len
    · by_contra hgt
      have := (hinv.iff_le k hklt p (by omega)).mp (hfp ▸ (by omega))
      have := hge_ge k hklt le_rfl
      omega

private theorem threshStepEntry_preserves {u : List α} {a : α} {y : List α} {p : ℕ}
    {entries : List (ThreshEntry α)} (hp : p < y.length) (hya : y[p] = a)
    (hinv : TraceInv u a y (p + 1) entries) :
    TraceInv u a y p (threshStepEntry entries a p) := by
  obtain ⟨hk_le, hk_eq, hlt_lt, _⟩ := lowerBound_thresh_spec hp hinv
  set k := lowerBound (fun i => decide ((entries.getD i ⟨0, []⟩).pos < p)) 0 entries.length
  let w : List α := if k = 0 then [a] else (entries.getD (k - 1) ⟨0, []⟩).word ++ [a]
  have hlen : (threshStepEntry entries a p).length = max entries.length (k + 1) :=
    length_threshStepEntry entries a p
  have hget (i : ℕ) (hi : i < (threshStepEntry entries a p).length) :
      (threshStepEntry entries a p)[i] = if h : i = k then ⟨p, w⟩ else entries[i]'(by omega) :=
    getElem_threshStepEntry entries a p i hi
  have hw_spec : w.length = k + 1 ∧ w <+ u ++ [a] ∧ w <+ y.take (p + 1) := by
    dsimp only [w]
    rw [List.take_succ_eq_append_getElem hp, hya]
    split_ifs with hkz
    · exact ⟨by simp [hkz], List.sublist_append_right u [a],
        List.sublist_append_right (y.take p) [a]⟩
    · have hk'lt : k - 1 < entries.length := by omega
      have hpos_lt := hlt_lt (k - 1) hk'lt (by omega)
      obtain ⟨h1, _, h3, h4⟩ := hinv.word_spec (k - 1) hk'lt
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk'lt, Option.getD_some]
      exact ⟨by grind, (h4 (by omega)).append (.refl [a]),
        (h3.trans (List.take_prefix_take_left (by omega)).sublist).append (.refl [a])⟩
  refine ⟨pairwise_map_pos_threshStepEntry hinv.sorted, fun e he => ?_, fun i hi j hj => ?_, ?_,
    fun i hi => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    rw [hget i hi]
    split_ifs
    · exact hp
    · exact hinv.lt_len _ (List.getElem_mem _)
  · rw [hget i hi]
    by_cases hpj : p < j
    · rw [partialLcs_match_succ u a y hp hya hpj, ← hk_eq]
      split_ifs with hik
      · grind
      · by_cases hilt : i < k
        · have := hlt_lt i (by omega) hilt
          grind
        · have := hinv.iff_le i (by omega) j hj
          grind
    · rw [partialLcs_of_le u a y (by omega : j ≤ p)]
      split_ifs with hik
      · have := lcsLength_mono_right (x := u)
          (List.take_prefix_take_left (l := y) (by omega : j ≤ p)).sublist
        grind
      · rw [← partialLcs_of_le u a y (by omega : j ≤ p + 1)]
        exact hinv.iff_le i (by omega) j hj
  · rw [partialLcs_match_succ u a y hp hya hp, ← hk_eq, hlen]
    exact max_le (hinv.le_len.trans (le_max_left _ _)) (le_max_right _ _)
  · rw [hget i hi]
    split_ifs with hik
    · subst hik
      exact ⟨hw_spec.1, hw_spec.2.1, hw_spec.2.2, fun hlt => absurd hlt (Nat.lt_irrefl p)⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hinv.word_spec i (by omega)
      exact ⟨h1, h2, h3, fun hlt => h4 (by omega)⟩

private theorem fold_matchList_preserves {u : List α} {a : α} {y : List α} :
    ∀ (js : List ℕ) (bound : ℕ) (entries : List (ThreshEntry α)),
      js.Pairwise (· > ·) →
      (∀ q ∈ js, q < bound) →
      (∀ q, q < bound → ((∃ hq : q < y.length, y[q] = a) ↔ q ∈ js)) →
      TraceInv u a y bound entries →
      TraceInv u a y 0 (js.foldl (fun acc j => threshStepEntry acc a j) entries)
  | [], bound, entries, _, _, hmem, hinv =>
    traceInv_relax_bound (Nat.zero_le bound)
      (fun p _ hpb hp hya => by simpa using (hmem p hpb).mp ⟨hp, hya⟩) hinv
  | p :: js, bound, entries, hpw, hltb, hmem, hinv => by
    obtain ⟨hgt, hpw'⟩ := List.pairwise_cons.mp hpw
    have hp_lt_bound : p < bound := hltb p List.mem_cons_self
    obtain ⟨hp_lt_y, hya⟩ := (hmem p hp_lt_bound).mpr List.mem_cons_self
    have hno : ∀ q, p + 1 ≤ q → q < bound → ∀ hq : q < y.length, y[q] ≠ a := by
      intro q h1 h2 hq hyq
      rcases List.mem_cons.mp ((hmem q h2).mp ⟨hq, hyq⟩) with rfl | hqjs
      · omega
      · have := hgt q hqjs
        omega
    refine fold_matchList_preserves js p (threshStepEntry entries a p) hpw' hgt (fun q hqp => ?_)
      (threshStepEntry_preserves hp_lt_y hya (traceInv_relax_bound (by omega) hno hinv))
    rw [hmem q (by omega)]
    simp only [List.mem_cons]
    exact ⟨fun h => h.resolve_left (by omega), Or.inr⟩

/-- Outer-loop invariant after processing prefix `u` of `x`. -/
private structure OuterInv (u y : List α) (entries : List (ThreshEntry α)) : Prop where
  sorted : (entries.map ThreshEntry.pos).Pairwise (· < ·)
  lt_len : ∀ e ∈ entries, e.pos < y.length
  iff_le : ∀ (k : ℕ) (hk : k < entries.length) (j : ℕ), j ≤ y.length →
    (k + 1 ≤ lcsLength u (y.take j) ↔ entries[k].pos < j)
  le_len : lcsLength u y ≤ entries.length
  word_spec : ∀ (k : ℕ) (hk : k < entries.length),
    entries[k].word.length = k + 1 ∧
    entries[k].word <+ u ∧
    entries[k].word <+ y.take (entries[k].pos + 1)

private theorem outerInv_step {u y : List α} {a : α} {entries : List (ThreshEntry α)}
    (h : OuterInv u y entries) :
    OuterInv (u ++ [a]) y
      ((matchList a y).foldl (fun acc j => threshStepEntry acc a j) entries) := by
  have hend := fold_matchList_preserves (matchList a y) y.length entries
    (pairwise_gt_matchList a y) (fun _ hq => (mem_matchList_iff.mp hq).1)
    (fun _ _ => mem_matchList_iff.symm)
    ⟨h.sorted, h.lt_len,
      fun k hk j hj => by simpa [partialLcs_of_le u a y hj] using h.iff_le k hk j hj,
      by simpa [partialLcs_of_le u a y le_rfl] using h.le_len,
      fun k hk => let ⟨h1, h2, h3⟩ := h.word_spec k hk
        ⟨h1, h2.trans (List.sublist_append_left u [a]), h3, fun _ => h2⟩⟩
  exact ⟨hend.sorted, hend.lt_len,
    fun k hk j hj => by simpa [partialLcs_zero u a y hj] using hend.iff_le k hk j hj,
    by simpa [partialLcs_zero u a y le_rfl] using hend.le_len,
    fun k hk => let ⟨h1, h2, h3, _⟩ := hend.word_spec k hk
      ⟨h1, h2, h3⟩⟩

private theorem outerInv_huntSzymanskiTrace (x y : List α) :
    OuterInv x y (huntSzymanskiTrace x y) := by
  induction x using List.reverseRecOn with
  | nil =>
    exact ⟨.nil, (fun _ h => nomatch h), (fun _ hk => nomatch hk), by simp,
      (fun _ hk => nomatch hk)⟩
  | append_singleton u a ih =>
    simpa only [huntSzymanskiTrace, List.foldl_append, List.foldl_cons, List.foldl_nil] using
      outerInv_step (a := a) ih

private theorem OuterInv.length_eq {x y : List α} {entries : List (ThreshEntry α)}
    (h : OuterInv x y entries) : entries.length = lcsLength x y := by
  apply le_antisymm _ h.le_len
  cases hlen : entries.length with
  | zero => exact Nat.zero_le _
  | succ k =>
    have hk : k < entries.length := by omega
    simpa only [List.take_length] using
      (h.iff_le k hk y.length le_rfl).mpr (h.lt_len _ (List.getElem_mem hk))

/-! ## Main correctness theorems -/

/-- **Hunt–Szymanski threshold characterization.** `huntSzymanskiThresh x y` is strictly
increasing, lies in `0 .. |y| - 1`, has length `lcsLength x y`, and its `k`-th entry is the least
target index `j` such that `x` and `y.take (j + 1)` share a common subsequence of length `k + 1`. -/
theorem huntSzymanskiThresh_spec (x y : List α) :
    (huntSzymanskiThresh x y).Pairwise (· < ·) ∧
    (∀ j ∈ huntSzymanskiThresh x y, j < y.length) ∧
    (huntSzymanskiThresh x y).length = lcsLength x y ∧
    ∀ (k : ℕ) (hk : k < (huntSzymanskiThresh x y).length) (j : ℕ), j ≤ y.length →
      (k + 1 ≤ lcsLength x (y.take j) ↔ (huntSzymanskiThresh x y)[k] < j) := by
  have h := outerInv_huntSzymanskiTrace x y
  have hmap := map_pos_huntSzymanskiTrace x y
  refine ⟨hmap ▸ h.sorted, ?_, by simpa [← hmap] using h.length_eq, ?_⟩
  · intro j hj
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (hmap ▸ hj)
    exact h.lt_len e he
  · intro k hk j hj
    have hk' : k < (huntSzymanskiTrace x y).length := by rwa [← hmap, List.length_map] at hk
    simpa [← hmap] using h.iff_le k hk' j hj

/-- **Hunt–Szymanski LCS length correctness.** The sparse threshold traversal computes the exact
canonical `lcsLength x y`. -/
theorem huntSzymanskiLength_eq_lcsLength (x y : List α) :
    huntSzymanskiLength x y = lcsLength x y :=
  (huntSzymanskiThresh_spec x y).2.2.1

/-- Every threshold entry at index `k` of `huntSzymanskiTrace x y` carries a common subsequence of
length `k + 1`. -/
theorem length_word_huntSzymanskiTrace (x y : List α) (k : ℕ)
    (hk : k < (huntSzymanskiTrace x y).length) :
    (huntSzymanskiTrace x y)[k].word.length = k + 1 :=
  ((outerInv_huntSzymanskiTrace x y).word_spec k hk).1

/-- **Hunt–Szymanski LCS reconstruction correctness.** `huntSzymanskiLCS x y` is a common
subsequence of `x` and `y` attaining the canonical optimum `lcsLength x y`. -/
theorem huntSzymanskiLCS_spec (x y : List α) :
    huntSzymanskiLCS x y <+ x ∧
    huntSzymanskiLCS x y <+ y ∧
    (huntSzymanskiLCS x y).length = lcsLength x y := by
  have h := outerInv_huntSzymanskiTrace x y
  have hlen := h.length_eq
  unfold huntSzymanskiLCS
  cases htr : huntSzymanskiTrace x y with
  | nil => simp [← hlen, htr]
  | cons e es =>
    have hlast : (huntSzymanskiTrace x y).length - 1 < (huntSzymanskiTrace x y).length := by
      simp [htr]
    obtain ⟨hw1, hw2, hw3⟩ := h.word_spec _ hlast
    rw [← htr, List.getLast?_eq_getElem?, List.getElem?_eq_getElem hlast]
    simp only [Option.map_some, Option.getD_some]
    refine ⟨hw2, hw3.trans (List.take_sublist _ y), ?_⟩
    have : 1 ≤ (huntSzymanskiTrace x y).length := by simp [htr]
    omega

/-! ### Checked boundary and sparsity witnesses -/

-- Repeated target characters: decreasing match order keeps length 1 rather than 2.
private example : huntSzymanskiThresh [1] [1, 1] = [0] ∧ huntSzymanskiLCS [1] [1, 1] = [1] := by
  have hm : matchList 1 [1, 1] = [1, 0] := by decide
  constructor
  · simp only [huntSzymanskiThresh, huntSzymanskiRow, List.foldl_cons, List.foldl_nil, hm,
      threshStep, List.length_nil, lowerBound_of_le _ le_rfl, ↓reduceIte, List.nil_append]
    rw [lowerBound]
    simp [lowerBound_of_le]
  · simp only [huntSzymanskiLCS, huntSzymanskiTrace, List.foldl_cons, List.foldl_nil, hm,
      threshStepEntry, List.length_nil, lowerBound_of_le _ le_rfl, ↓reduceIte, List.nil_append]
    rw [lowerBound]
    simp [lowerBound_of_le]

-- Non-trivial sparse instance with `matchPairs = 7` and `lcsLength = 3`.
private example :
    matchPairs [0, 1, 2, 1, 3] [1, 0, 1, 3, 2] = 7 ∧
    huntSzymanskiLength [0, 1, 2, 1, 3] [1, 0, 1, 3, 2] = 3 := by
  rw [huntSzymanskiLength_eq_lcsLength]
  decide

-- Disjoint alphabets (`matchPairs = 0`): empty LCS.
private example :
    matchPairs [0, 1] [2, 3] = 0 ∧ huntSzymanskiLCS [0, 1] [2, 3] = [] := by
  have h0 : matchList 0 [2, 3] = [] := by decide
  have h1 : matchList 1 [2, 3] = [] := by decide
  exact ⟨by decide, by simp [huntSzymanskiLCS, huntSzymanskiTrace, h0, h1]⟩

end Cslib.Algorithms.Lean.EditDistance
