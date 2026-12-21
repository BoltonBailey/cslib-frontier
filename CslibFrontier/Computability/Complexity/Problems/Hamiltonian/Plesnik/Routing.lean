/-
Copyright (c) 2026 Luka Uljaj, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luka Uljaj, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Batteries.Data.List.Perm
import CslibFrontier.Foundations.Data.List.IdxOf
import CslibFrontier.Foundations.Data.List.Swap

/-!
# Parallel routing of literal occurrences

The insertion schedule is adapted from Luka Uljaj's
[`PlesnikRouting.lean`](https://github.com/luljaj/rolling-die-np/blob/e66bec0db4b21567cfb6b5411a1b718ccc0cec54/DiceReduction/PlesnikRouting.lean).
The swaps moving target item `r` into place receive time `2*r + w - k`, where `w` is
the width and `k` is the lower lane of the swap. Reordering by time only commutes disjoint swaps.
This gives `2*w+1` columns, each consisting of disjoint crossings.

## Main definitions

* `Cslib.Complexity.Plesnik.Layout.route` executes a list of adjacent swaps.
* `Cslib.Complexity.Plesnik.Layout.layers` schedules adjacent swaps in parallel.

## Main results

* `Cslib.Complexity.Plesnik.Layout.route_layers` proves that the layers realize a permutation.
* `Cslib.Complexity.Plesnik.Layout.layer_valid` checks the range and disjointness of each layer.
* `Cslib.Complexity.Plesnik.Layout.length_layers` gives the number of columns.
-/

public section

namespace Cslib.Complexity.Plesnik.Layout

open Cslib.ForMathlib.List (idxOf_map_of_injective map_swap map_sub_add_cancel)

variable {A : Type*}

/-- Execute the adjacent swaps listed by their lower lane, in order. -/
@[expose] def route (word : List Nat) (xs : List A) : List A :=
  word.foldl (fun row k => row.swap k (k + 1)) xs

/-- Renaming the lane labels commutes with executing a schedule. -/
theorem map_route {α β : Type*} (f : α → β) (steps : List ℕ) (row : List α) :
    (route steps row).map f = route steps (row.map f) :=
  (show route steps (row.map f) = (route steps row).map f from
    List.foldl_hom (List.map f) fun xs k => (map_swap f xs k (k + 1)).symm).symm

/-- Executing adjacent swaps preserves the multiset of lanes. -/
theorem route_perm (word : List Nat) (xs : List A) : (route word xs).Perm xs := by
  induction word generalizing xs with
  | nil => exact List.Perm.refl _
  | cons k word ih => exact (ih _).trans (List.swap_perm xs k (k + 1))

/-- Consecutive schedules execute in sequence. -/
theorem route_append (a b : List Nat) (xs : List A) :
    route (a ++ b) xs = route b (route a xs) := by
  simp [route]

private theorem route_keep (word : List Nat) (x : A) (xs : List A) :
    route (word.map (· + 1)) (x :: xs) = x :: route word xs := by
  induction word generalizing xs with
  | nil => rfl
  | cons k word ih => exact ih _

/-- Move the item at position k to the front. -/
private def bubble : Nat → List Nat
  | 0 => []
  | k + 1 => (bubble k).map (· + 1) ++ [0]

private theorem bubble_eq_range (n : ℕ) : bubble n = (List.range n).reverse := by
  induction n with
  | zero => rfl
  | succ n ih => rw [bubble, ih, List.range_succ_eq_map, List.reverse_cons, List.map_reverse]

private theorem bubble_route (before : List A) (a : A) (after : List A) :
    route (bubble before.length) (before ++ a :: after) = a :: (before ++ after) := by
  induction before with
  | nil => rfl
  | cons b before ih =>
    simp only [List.length_cons, bubble, List.cons_append, route_append, route_keep, ih]
    rfl

private def reorder [DecidableEq A] : List A → List A → List Nat
  | _, [] => []
  | xs, target :: rest => bubble (xs.idxOf target) ++ (reorder (xs.erase target) rest).map (· + 1)

private theorem locate [DecidableEq A] (xs : List A) (a : A) (ha : a ∈ xs) :
    ∃ before after, xs = before ++ a :: after ∧
      xs.erase a = before ++ after ∧ xs.idxOf a = before.length := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases h : x = a
    · exact ⟨[], xs, h ▸ rfl, by simp [h], by simp [h]⟩
    · obtain ⟨before, after, hxs, herase, hidx⟩ :=
        ih ((List.mem_cons.mp ha).resolve_left (Ne.symm h))
      exact ⟨x :: before, after, congrArg (x :: ·) hxs,
        by simp [beq_eq_false_iff_ne.mpr h, herase],
        by simp [List.idxOf_cons, beq_eq_false_iff_ne.mpr h, hidx]⟩

private theorem reorder_correct [DecidableEq A] (xs ys : List A) (h : xs.Perm ys) :
    route (reorder xs ys) xs = ys ∧ ∀ i ∈ reorder xs ys, i + 1 < xs.length := by
  induction ys generalizing xs with
  | nil => exact ⟨by simpa [reorder, route] using h, by simp [reorder]⟩
  | cons y ys ih =>
    have hy := h.mem_iff.mpr (List.mem_cons_self (a := y) (l := ys))
    obtain ⟨before, after, hxs, herase, hidx⟩ := locate xs y hy
    have htail : (xs.erase y).Perm ys := ((List.perm_cons_erase hy).symm.trans h).cons_inv
    obtain ⟨hr, hfit⟩ := ih _ htail
    have hlen : xs.length = (xs.erase y).length + 1 :=
      h.length_eq.trans (by rw [List.length_cons, ← htail.length_eq])
    have hfirst : route (bubble (xs.idxOf y)) xs = y :: xs.erase y :=
      hidx ▸ herase ▸ hxs ▸ bubble_route before y after
    refine ⟨by simp [reorder, route_append, hfirst, route_keep, hr], fun i hi => ?_⟩
    rcases List.mem_append.mp hi with hb | ht
    · have : i < xs.idxOf y := by simpa [bubble_eq_range] using hb
      have := List.idxOf_lt_length_of_mem hy
      omega
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
      have := hfit j hj
      omega

/-- An adjacent swap annotated with the target position of the item being moved left. -/
private structure Swap where
  row : Nat
  lane : Nat

private def swaps [DecidableEq A] (r : Nat) (xs : List A) : List A → List Swap
  | [] => []
  | y :: ys =>
    (bubble (xs.idxOf y)).map (fun k => ⟨r, r + k⟩) ++ swaps (r + 1) (xs.erase y) ys

/-- Enumerate the insertion swaps as pairs of an item's target rank and the lower
lane of its swap. Before processing a target item, erase the earlier target items
from the source list to calculate its relative position. -/
@[expose] def rankedSwaps [DecidableEq A] (xs ys : List A) : List (ℕ × ℕ) :=
  ys.zipIdx.flatMap fun (y, i) =>
    let remaining := (ys.take i).foldl (fun rest z => rest.erase z) xs
    (List.range (remaining.idxOf y)).reverse.map fun k => (i, i + k)

private theorem swaps_eq_ranked [DecidableEq A] (r : ℕ) (xs ys : List A) :
    swaps r xs ys = (rankedSwaps xs ys).map (fun s => ⟨r + s.1, r + s.2⟩) := by
  induction ys generalizing r xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [swaps, rankedSwaps, List.zipIdx_cons, List.flatMap_cons, List.map_append,
      List.map_map, List.take_zero, List.foldl_nil, Nat.zero_add, Nat.add_zero,
      bubble_eq_range, Function.comp_def]
    rw [ih]
    simp only [rankedSwaps, List.zipIdx_succ, List.flatMap_map, List.map_flatMap,
      List.map_map, Function.comp_def, List.take_succ_cons, List.foldl_cons,
      Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

private theorem swap_lanes [DecidableEq A] (r : Nat) (xs ys : List A) :
    (swaps r xs ys).map Swap.lane = (reorder xs ys).map (r + ·) := by
  induction ys generalizing xs r with
  | nil => rfl
  | cons y ys ih =>
    simp only [swaps, reorder, List.map_append, List.map_map, ih, Function.comp_def]
    exact congrArg (_ ++ ·) (List.map_congr_left fun _ _ => by omega)

private theorem swaps_row_bounds [DecidableEq A] {r : Nat} {xs ys : List A} {a : Swap}
    (ha : a ∈ swaps r xs ys) : r ≤ a.row ∧ a.row ≤ a.lane := by
  induction ys generalizing r xs with
  | nil => simp [swaps] at ha
  | cons y ys ih =>
    rcases List.mem_append.mp ha with h | h
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
      exact ⟨Nat.le_refl _, Nat.le_add_right ..⟩
    · exact ⟨Nat.le_trans (Nat.le_succ _) (ih h).1, (ih h).2⟩

private theorem swaps_order [DecidableEq A] (r : Nat) (xs ys : List A) :
    (swaps r xs ys).Pairwise
      (fun a b => a.row < b.row ∨ a.row = b.row ∧ b.lane < a.lane) := by
  induction ys generalizing r xs with
  | nil => simp [swaps]
  | cons y ys ih =>
    rw [swaps, List.pairwise_append, List.pairwise_map, bubble_eq_range]
    refine ⟨(List.pairwise_reverse.mpr List.pairwise_lt_range).imp
        fun h => Or.inr ⟨rfl, Nat.add_lt_add_left h _⟩,
      ih _ _, fun _ ha _ hb => ?_⟩
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    exact Or.inl (swaps_row_bounds hb).1

private def Swap.time (w : Nat) (a : Swap) : Nat := 2 * a.row + (w - a.lane)

private theorem swap_disjoint (i j : Nat) (h : i + 1 < j) (xs : List A) :
    (xs.swap j (j + 1)).swap i (i + 1) = (xs.swap i (i + 1)).swap j (j + 1) := by
  match i, j, xs with
  | 0, j, xs =>
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
    rcases xs with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> rfl
  | _ + 1, 0, _ => omega
  | _ + 1, _ + 1, [] => rfl
  | i + 1, j + 1, x :: xs =>
    simp only [List.swap_cons, swap_disjoint i j (by omega) xs]

private theorem route_swap (ks : List Nat) (i : Nat) (h : ∀ k ∈ ks, i + 1 < k)
    (xs : List A) : route ks (xs.swap i (i + 1)) = (route ks xs).swap i (i + 1) := by
  induction ks generalizing xs with
  | nil => rfl
  | cons k ks ih =>
    change route ks ((xs.swap i (i + 1)).swap k (k + 1)) =
      (route ks (xs.swap k (k + 1))).swap i (i + 1)
    rw [← swap_disjoint i k (h k (by simp)), ih (fun j hj => h j (by simp [hj]))]

private theorem swaps_map {A B : Type*} [DecidableEq A] [DecidableEq B]
    (f : A → B) (hf : Function.Injective f) (r : ℕ) (xs ys : List A) :
    swaps r (xs.map f) (ys.map f) = swaps r xs ys := by
  induction ys generalizing xs r with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons, swaps, idxOf_map_of_injective hf, ← List.map_erase hf, ih]

private def bucket (w t : Nat) (es : List Swap) : List Nat :=
  (es.filter fun a => a.time w == t).map Swap.lane

private theorem bucket_cons (w t : Nat) (a : Swap) (es : List Swap) :
    bucket w t (a :: es) =
      if a.time w = t then a.lane :: bucket w t es else bucket w t es := by
  by_cases h : a.time w = t <;> simp [bucket, h]

private theorem collect_cons (w : Nat) (a : Swap) (es : List Swap) (ts : List Nat)
    (hs : ts.Pairwise (· < ·)) (ht : a.time w ∈ ts)
    (hc : ∀ b ∈ es, b.time w < a.time w → a.lane + 1 < b.lane) (xs : List A) :
    route (ts.flatMap fun t => bucket w t (a :: es)) xs =
      route (ts.flatMap fun t => bucket w t es) (xs.swap a.lane (a.lane + 1)) := by
  induction ts generalizing xs with
  | nil => simp at ht
  | cons t ts ih =>
    rw [List.flatMap_cons, List.flatMap_cons, route_append, route_append, bucket_cons w t a es]
    by_cases h : a.time w = t
    · rw [ite_eq_left h, List.flatMap_congr fun j hj => by
        rw [bucket_cons, ite_eq_right fun ha =>
          ((List.pairwise_cons.mp hs).1 j hj).ne (h.symm.trans ha)]]
      rfl
    · rw [ite_eq_right h]
      have hmem := (List.mem_cons.mp ht).resolve_left h
      have hlt := (List.pairwise_cons.mp hs).1 _ hmem
      rw [ih (List.pairwise_cons.mp hs).2 hmem, ← route_swap _ _ fun k hk => ?_]
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hk
      obtain ⟨hb, hbt⟩ := List.mem_filter.mp hb
      exact hc b hb (beq_iff_eq.mp hbt ▸ hlt)

private theorem route_collect (w : Nat) (es : List Swap) (ts : List Nat)
    (hs : ts.Pairwise (· < ·)) (ht : ∀ a ∈ es, a.time w ∈ ts)
    (hc : es.Pairwise (fun a b => b.time w < a.time w → a.lane + 1 < b.lane))
    (xs : List A) :
    route (ts.flatMap fun t => bucket w t es) xs = route (es.map Swap.lane) xs := by
  induction es generalizing xs with
  | nil => exact congrArg (route · xs) (List.flatMap_eq_nil_iff.mpr fun _ _ => rfl)
  | cons a es ih =>
    exact (collect_cons w a es ts hs (ht a (by simp)) (List.pairwise_cons.mp hc).1 xs).trans
      (ih (fun b hb => ht b (by simp [hb])) (List.pairwise_cons.mp hc).2 _)

private theorem swap_lane_lt [DecidableEq A] {xs ys : List A} (h : xs.Perm ys)
    {a : Swap} (ha : a ∈ swaps 0 xs ys) : a.lane + 1 < xs.length := by
  have hm := List.mem_map_of_mem (f := Swap.lane) ha
  simp only [swap_lanes, Nat.zero_add, List.map_id_fun', id_eq] at hm
  exact (reorder_correct xs ys h).2 a.lane hm

private theorem compatible [DecidableEq A] {xs ys : List A} (h : xs.Perm ys) :
    (swaps 0 xs ys).Pairwise
      (fun a b => b.time xs.length ≤ a.time xs.length →
        a.lane + 1 < b.lane) :=
  List.pairwise_iff_getElem.mpr fun i j hi hj hij htime => by
    have order := (List.pairwise_iff_getElem.mp (swaps_order 0 xs ys)) i j hi hj hij
    have := swap_lane_lt h (List.getElem_mem hi)
    have := swap_lane_lt h (List.getElem_mem hj)
    unfold Swap.time at htime
    rcases order with _ | ⟨_, _⟩ <;> omega

/-- A sequence of simultaneous adjacent-swap layers. When `xs.Perm ys`, each layer lists its
lower lane indices in increasing order, and successive indices are at least two apart. -/
def layers [DecidableEq A] (xs ys : List A) : List (List Nat) :=
  (List.range (2 * xs.length + 1)).map fun t => bucket xs.length t (swaps 0 xs ys)

/-- Bucket the ranked swaps by time and retain each swap's lower lane. -/
theorem layers_eq_rankedSwaps [DecidableEq A] (xs ys : List A) :
    layers xs ys = (List.range (2 * xs.length + 1)).map fun t =>
      ((rankedSwaps xs ys).filter
        (fun a => 2 * a.1 + (xs.length - a.2) == t)).map Prod.snd := by
  simp only [layers, swaps_eq_ranked, Nat.zero_add]
  exact List.map_congr_left fun _ _ => by
    simp [bucket, Swap.time, List.filter_map, List.map_map, Function.comp_def]

/-- Injectively renaming the lane labels preserves the schedule. -/
theorem layers_map {A B : Type*} [DecidableEq A] [DecidableEq B]
    (f : A → B) (hf : Function.Injective f) (xs ys : List A) :
    layers (xs.map f) (ys.map f) = layers xs ys := by
  simp only [layers, List.length_map, swaps_map f hf]

/-- Executing the layers from left to right realizes the specified permutation. -/
theorem route_layers [DecidableEq A] {xs ys : List A} (h : xs.Perm ys) :
    route (layers xs ys).flatten xs = ys := by
  change route ((List.range (2 * xs.length + 1)).flatMap fun t =>
    bucket xs.length t (swaps 0 xs ys)) xs = ys
  rw [route_collect _ _ _ List.pairwise_lt_range]
  · simpa [swap_lanes] using (reorder_correct xs ys h).1
  · intro a ha
    have := (swaps_row_bounds ha).2
    have := swap_lane_lt h ha
    rw [List.mem_range, Swap.time]
    omega
  · exact (compatible h).imp fun hab hlt => hab (Nat.le_of_lt hlt)

/-- Every crossing in a layer is in range, and distinct crossings in that layer use
disjoint pairs of lanes. -/
theorem layer_valid [DecidableEq A] {xs ys : List A} (h : xs.Perm ys)
    {ks : List Nat} (hk : ks ∈ layers xs ys) :
    (∀ k ∈ ks, k + 1 < xs.length) ∧ ks.Pairwise (fun k l => k + 1 < l) := by
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hk
  refine ⟨fun _ hk => ?_, ?_⟩
  · obtain ⟨_, ha, rfl⟩ := List.mem_map.mp hk
    exact swap_lane_lt h (List.mem_filter.mp ha).1
  · rw [bucket, List.pairwise_map, List.pairwise_filter]
    exact (compatible h).imp fun hab ha hb =>
      hab (by simp only [beq_iff_eq.mp ha, beq_iff_eq.mp hb, Nat.le_refl])

/-- The schedule has an odd number of columns and uses exactly $2w+1$ columns at width $w$. -/
theorem length_layers [DecidableEq A] (xs ys : List A) :
    (layers xs ys).length = 2 * xs.length + 1 := by
  simp [layers]

private example : [0, 2] ∈ layers ([0, 1, 2, 3] : List Nat) [3, 2, 1, 0] := by
  decide

private example :
    route (layers ([0, 1, 0, 2] : List Nat) [2, 0, 0, 1]).flatten [0, 1, 0, 2] =
      [2, 0, 0, 1] := by
  decide

/-- A piece of a column, consisting of a straight lane or two crossing lanes. -/
inductive ColumnPiece (A : Type*) where
  /-- A straight lane. -/
  | straight (lane : A)
  /-- Cross two lanes in bottom-to-top order. -/
  | crossing (lower upper : A)

/-- The lane order on entry to a piece. -/
@[expose] def ColumnPiece.before : ColumnPiece A → List A
  | .straight lane => [lane]
  | .crossing lower upper => [lower, upper]

/-- Every column piece occupies at least one lane on entry. -/
theorem ColumnPiece.before_length_pos (p : ColumnPiece A) : 0 < p.before.length := by
  cases p <;> simp [ColumnPiece.before]

/-- The lane order on exit from a piece. -/
@[expose] def ColumnPiece.after : ColumnPiece A → List A
  | .straight lane => [lane]
  | .crossing lower upper => [upper, lower]

/-- Partition a column into straight lanes and the indicated pairs of crossing lanes. -/
@[expose] def columnPieces : List Nat → List A → List (ColumnPiece A)
  | 0 :: ks, a :: b :: tail =>
    .crossing a b :: columnPieces (ks.map (· - 2)) tail
  | (k + 1) :: ks, a :: tail =>
    .straight a :: columnPieces (k :: ks.map (· - 1)) tail
  | _, xs => xs.map ColumnPiece.straight

/-- The pieces occupy the lanes of the incoming column in order. -/
theorem columnPieces_before (ks : List Nat) (xs : List A) :
    (columnPieces ks xs).flatMap ColumnPiece.before = xs := by
  match ks, xs with
  | 0 :: ks, a :: b :: tail =>
    simp only [columnPieces, List.flatMap_cons, ColumnPiece.before, List.cons_append,
      List.nil_append, columnPieces_before _ tail]
  | (k + 1) :: ks, a :: tail =>
    simp only [columnPieces, List.flatMap_cons, ColumnPiece.before, List.cons_append,
      List.nil_append, columnPieces_before _ tail]
  | [], _ | 0 :: _, [] | 0 :: _, [_] | (_ + 1) :: _, [] =>
    simp [columnPieces, ColumnPiece.before, List.flatMap_map]

private theorem pairwise_sub_offsets {ks : List Nat} {b : Nat}
    (hpair : ks.Pairwise (fun k l => k + 1 < l)) (hmin : ∀ k ∈ ks, b ≤ k) :
    (ks.map (· - b)).Pairwise (fun k l => k + 1 < l) :=
  List.pairwise_map.mpr <| List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
    have := (List.pairwise_iff_getElem.mp hpair) i j hi hj hij
    have := hmin _ (List.getElem_mem hi)
    have := hmin _ (List.getElem_mem hj)
    omega

/-- Reading the exits of a column's pieces performs the listed disjoint swaps.
A swap past the end of the lane list has no effect. -/
theorem columnPieces_after (ks : List Nat) (xs : List A)
    (hd : ks.Pairwise (fun k l => k + 1 < l)) :
    (columnPieces ks xs).flatMap ColumnPiece.after = route ks xs := by
  match ks, xs with
  | [], xs => simp [columnPieces, ColumnPiece.after, List.flatMap_map, route]
  | k :: ks, [] =>
    rw [List.perm_nil.mp (route_perm (k :: ks) [])]
    cases k <;> rfl
  | 0 :: ks, [a] => exact (List.perm_singleton.mp (route_perm (0 :: ks) [a])).symm
  | 0 :: ks, a :: b :: tail =>
    obtain ⟨hmin, hpair⟩ := List.pairwise_cons.mp hd
    have hs : ((ks.map (· - 2)).map (· + 1)).map (· + 1) = ks := by
      simpa only [List.map_map, Function.comp_def, Nat.add_assoc] using map_sub_add_cancel hmin
    change (columnPieces (0 :: ks) (a :: b :: tail)).flatMap ColumnPiece.after =
      route ks (b :: a :: tail)
    conv_rhs => rw [← hs, route_keep, route_keep]
    simp only [columnPieces, List.flatMap_cons, ColumnPiece.after, List.cons_append,
      List.nil_append, columnPieces_after _ tail (pairwise_sub_offsets hpair hmin)]
  | (k + 1) :: ks, a :: tail =>
    have hmin : ∀ j ∈ (k + 1) :: ks, 1 ≤ j :=
      List.forall_mem_cons.mpr ⟨Nat.le_add_left 1 k, fun j hj =>
        Nat.le_trans (by omega) ((List.pairwise_cons.mp hd).1 j hj).le⟩
    have hd' := pairwise_sub_offsets hd hmin
    simp only [List.map_cons, Nat.add_sub_cancel] at hd'
    conv_rhs => rw [← map_sub_add_cancel hmin, route_keep]
    simp only [columnPieces, List.flatMap_cons, ColumnPiece.after, List.cons_append,
      List.nil_append, List.map_cons, Nat.add_sub_cancel, columnPieces_after _ tail hd']

end Cslib.Complexity.Plesnik.Layout
