/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.ListUpdate.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import CslibFrontier.DataStructure.ListUpdate.MoveToFront
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The `Timestamp(0)` algorithm and pairwise projection for list update

This file formalizes Susanne Albers's deterministic **`Timestamp(0)`** (`TS(0)`) list-update
algorithm ([Albers, *Improved Randomized On-Line Algorithms for the List Update
Problem*][Albers1998]; see also [Borodin and El-Yaniv, *Online Computation and Competitive
Analysis*, Chapter 1][BorodinElYaniv1998]) and develops the pairwise projection framework shared
with `CslibFrontier.DataStructure.ListUpdate.Comb`.

## Algorithm

Controller memory (`TimestampMem α`) stores the current list arrangement together with the past
request sequence in reverse chronological order (`history`). On request `r`:

* If `r` has never been requested before (`r ∉ history`), leave the list unchanged.
* Otherwise, let `recent = history.take (history.idxOf r)` be the requests strictly after the last
  access to `r`, and insert `r` immediately before the first item preceding `r` that appears at
  most once in `recent` (`moveBeforeFirst`).

Because `moveBeforeFirst` only moves `r` forward without reordering other items, `Timestamp(0)`
pays exactly the 1-based position `l.idxOf r + 1` in `ListUpdate.problem α`
(`stepCost_moveBeforeFirst`, `stepCost_timestampStep`).

## Pairwise invariant and `2`-competitiveness

`Timestamp(0)` maintains the inductive suffix-frequency invariant (`TimestampInv`): for every
length `k` and items `u, v` with `u` ahead of `v` in the list, if `v` was requested at least twice
in the last `k` requests then `u` was also requested at least twice in the last `k` requests.
Consequently, on any second or later access to `r`, an item `x` preceding `r` stays ahead of `r`
iff `x` was requested at least twice since `r`'s last access (`idxOf_timestampStep_lt_self_iff`),
which depends only on the projection of the request sequence onto `{x, r}`.

This pairwise behavior is tracked by the 6-state automaton `PairPhase` (`xx`, `yx`, `xxy`, `yyx`,
`xy`, `yy`), which also tracks the exact bit-averaged state of `BIT` in
`CslibFrontier.DataStructure.ListUpdate.Comb`. Summing a 6-state pairwise potential over all
initially ordered pairs `orderedPairs m₀` yields
`cost_TS0 + |reqs| ≤ 2 * scheduleCost + 2 * inversions m₀ s₀`
(`timestamp0_cost_add_length_le`), establishing `(2, 0)`-competitiveness from a common initial
arrangement (`timestamp0_isCompetitive`) and `(2, n * (n - 1))`-competitiveness across arbitrary
initial arrangements (`timestamp0_isCompetitiveAnyInit`).

The primary journal text of [Albers1998] was not inspected firsthand; no internal theorem or
section numbers are claimed.

## Main definitions

* `Cslib.DataStructure.ListUpdate.moveBeforeFirst`: move `r` immediately before the first earlier
  item satisfying a predicate.
* `Cslib.DataStructure.ListUpdate.TimestampMem`, `Cslib.DataStructure.ListUpdate.timestampStep`,
  `Cslib.DataStructure.ListUpdate.TimestampInv`, `Cslib.DataStructure.ListUpdate.timestamp0`:
  controller memory, transition, invariant, and deterministic strategy for `Timestamp(0)`.
* `Cslib.DataStructure.ListUpdate.orderedPairs`, `Cslib.DataStructure.ListUpdate.pairOffCost`:
  pairwise decomposition of list-update access and exchange costs.
* `Cslib.DataStructure.ListUpdate.PairPhase`, `Cslib.DataStructure.ListUpdate.TimestampPairRel`:
  the 6-state pairwise phase automaton and its invariant relation for `Timestamp(0)`.

## Main results

* `stepCost_moveBeforeFirst`, `stepCost_timestampStep`: `Timestamp(0)` pays `l.idxOf r + 1`.
* `TimestampInv.step`, `idxOf_timestampStep_lt_self_iff`: suffix-frequency invariant and pairwise
  move characterization.
* `sum_orderedPairs_idxOf`, `sum_orderedPairs_pairOffCost`: exact pairwise cost decomposition.
* `TimestampPairRel.step`: `PairPhase` tracks `Timestamp(0)` on every pair of distinct items.
* `timestamp0_cost_add_length_le`, `timestamp0_isCompetitive`, `timestamp0_isCompetitiveAnyInit`:
  `Timestamp(0)` is `(2, 0)`-competitive from a common initial arrangement and `(2, n (n - 1))`-
  competitive from arbitrary arrangements.

## References

* [S. Albers, *Improved Randomized On-Line Algorithms for the List Update Problem*][Albers1998]
* [A. Borodin and R. El-Yaniv, *Online Computation and Competitive Analysis*][BorodinElYaniv1998]
-/

public section

namespace Cslib.DataStructure.ListUpdate

open Cslib.DataStructure.Online

variable {α : Type} [DecidableEq α]

/-! ### Moving an item forward before the first matching item -/

/-- Move `r` immediately before the first item preceding `r` in `l` that satisfies `p`, preserving
the relative order of all other items. If no earlier item satisfies `p`, `l` is unchanged. -/
@[expose]
def moveBeforeFirst (r : α) (p : α → Bool) : List α → List α
  | [] => []
  | a :: t =>
    if a = r then a :: t
    else if p a then r :: a :: t.erase r
    else a :: moveBeforeFirst r p t

private theorem mem_moveBeforeFirst {l : List α} (hl : l.Nodup) {r : α} (hr : r ∈ l)
    (p : α → Bool) (x : α) : x ∈ moveBeforeFirst r p l ↔ x ∈ l := by
  induction l with
  | nil => cases hr
  | cons a t ih =>
    obtain ⟨hat, ht⟩ := List.nodup_cons.1 hl
    simp only [moveBeforeFirst]
    split_ifs with har hpa
    · exact Iff.rfl
    · have hrt : r ∈ t := (List.mem_cons.1 hr).resolve_left (Ne.symm har)
      simp only [List.mem_cons, ht.mem_erase_iff]
      by_cases hxr : x = r
      · subst hxr; simp [hrt]
      · simp [hxr]
    · have hrt : r ∈ t := (List.mem_cons.1 hr).resolve_left (Ne.symm har)
      simp only [List.mem_cons, ih ht hrt]

private theorem nodup_moveBeforeFirst {l : List α} (hl : l.Nodup) {r : α} (hr : r ∈ l)
    (p : α → Bool) : (moveBeforeFirst r p l).Nodup := by
  induction l with
  | nil => cases hr
  | cons a t ih =>
    obtain ⟨hat, ht⟩ := List.nodup_cons.1 hl
    simp only [moveBeforeFirst]
    split_ifs with har hpa
    · exact hl
    · refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, ht.erase r⟩⟩
      · simp [Ne.symm har, ht.mem_erase_iff]
      · intro ha
        exact hat (ht.mem_erase_iff.1 ha).2
    · have hrt : r ∈ t := (List.mem_cons.1 hr).resolve_left (Ne.symm har)
      exact List.nodup_cons.2 ⟨fun h => hat ((mem_moveBeforeFirst ht hrt p a).1 h), ih ht hrt⟩

/-- `moveBeforeFirst` preserves `IsArrangement`. -/
theorem isArrangement_moveBeforeFirst {l : List α} (hl : IsArrangement l) (r : α)
    (p : α → Bool) : IsArrangement (moveBeforeFirst r p l) :=
  ⟨nodup_moveBeforeFirst hl.1 (hl.2 r) p,
    fun x => (mem_moveBeforeFirst hl.1 (hl.2 r) p x).2 (hl.2 x)⟩

/-- `moveBeforeFirst r p` preserves the relative order of every pair of items distinct from `r`. -/
theorem idxOf_moveBeforeFirst_lt_iff_of_ne {l : List α} (hl : l.Nodup) {r : α} (hr : r ∈ l)
    (p : α → Bool) {x y : α} (hx : x ≠ r) (hy : y ≠ r) :
    (moveBeforeFirst r p l).idxOf x < (moveBeforeFirst r p l).idxOf y ↔
      l.idxOf x < l.idxOf y := by
  induction l with
  | nil => cases hr
  | cons a t ih =>
    obtain ⟨_, ht⟩ := List.nodup_cons.1 hl
    simp only [moveBeforeFirst]
    split_ifs with har hpa
    · exact Iff.rfl
    · rw [List.idxOf_cons_ne _ (Ne.symm hx), List.idxOf_cons_ne _ (Ne.symm hy),
        Nat.succ_lt_succ_iff]
      by_cases hxa : x = a
      · subst hxa
        by_cases hya : y = x
        · subst hya; simp
        · simp [List.idxOf_cons_self, List.idxOf_cons_ne _ (Ne.symm hya)]
      · by_cases hya : y = a
        · subst hya; simp [List.idxOf_cons_self, List.idxOf_cons_ne _ (Ne.symm hxa)]
        · rw [List.idxOf_cons_ne _ (Ne.symm hxa), List.idxOf_cons_ne _ (Ne.symm hya),
            List.idxOf_cons_ne _ (Ne.symm hxa), List.idxOf_cons_ne _ (Ne.symm hya),
            Nat.succ_lt_succ_iff, Nat.succ_lt_succ_iff, idxOf_erase_lt_iff hx hy]
    · have hrt : r ∈ t := (List.mem_cons.1 hr).resolve_left (Ne.symm har)
      by_cases hxa : x = a
      · subst hxa
        by_cases hya : y = x
        · subst hya; simp
        · simp [List.idxOf_cons_self, List.idxOf_cons_ne _ (Ne.symm hya)]
      · by_cases hya : y = a
        · subst hya; simp [List.idxOf_cons_self, List.idxOf_cons_ne _ (Ne.symm hxa)]
        · rw [List.idxOf_cons_ne _ (Ne.symm hxa), List.idxOf_cons_ne _ (Ne.symm hya),
            List.idxOf_cons_ne _ (Ne.symm hxa), List.idxOf_cons_ne _ (Ne.symm hya),
            Nat.succ_lt_succ_iff, Nat.succ_lt_succ_iff, ih ht hrt]

/-- In `moveBeforeFirst r p l`, an item `x ≠ r` stays before `r` iff `x` preceded `r` in `l` and
every item at or before `x` in `l` fails `p`. -/
theorem idxOf_moveBeforeFirst_lt_self_iff {l : List α} (hl : l.Nodup) {r x : α}
    (hr : r ∈ l) (hxmem : x ∈ l) (hx : x ≠ r) (p : α → Bool) :
    (moveBeforeFirst r p l).idxOf x < (moveBeforeFirst r p l).idxOf r ↔
      l.idxOf x < l.idxOf r ∧ ∀ w, l.idxOf w ≤ l.idxOf x → p w = false := by
  induction l with
  | nil => cases hr
  | cons a t ih =>
    obtain ⟨_, ht⟩ := List.nodup_cons.1 hl
    simp only [moveBeforeFirst]
    split_ifs with har hpa
    · subst har
      simp only [List.idxOf_cons_self, Nat.not_lt_zero, false_and]
    · rw [List.idxOf_cons_self]
      constructor
      · intro h; omega
      · rintro ⟨_, hall⟩
        have hfalse := hall a (by rw [List.idxOf_cons_self]; exact Nat.zero_le _)
        rw [hpa] at hfalse
        cases hfalse
    · have hrt : r ∈ t := (List.mem_cons.1 hr).resolve_left (Ne.symm har)
      have hpa_false : p a = false := Bool.eq_false_iff.2 hpa
      rw [List.idxOf_cons_ne _ har, List.idxOf_cons_ne _ har]
      by_cases hxa : x = a
      · subst hxa
        rw [List.idxOf_cons_self, List.idxOf_cons_self]
        refine ⟨fun _ => ⟨Nat.zero_lt_succ _, fun w hw => ?_⟩, fun _ => Nat.zero_lt_succ _⟩
        by_cases hwx : w = x
        · exact hwx ▸ hpa_false
        · rw [List.idxOf_cons_ne _ (Ne.symm hwx)] at hw
          omega
      · have hxt : x ∈ t := (List.mem_cons.1 hxmem).resolve_left hxa
        rw [List.idxOf_cons_ne _ (Ne.symm hxa), List.idxOf_cons_ne _ (Ne.symm hxa),
          Nat.succ_lt_succ_iff, Nat.succ_lt_succ_iff, ih ht hrt hxt]
        refine and_congr_right fun _ => ⟨fun hall w hw => ?_, fun hall w hw => ?_⟩
        · by_cases hwa : w = a
          · exact hwa ▸ hpa_false
          · rw [List.idxOf_cons_ne _ (Ne.symm hwa)] at hw
            exact hall w (Nat.le_of_succ_le_succ hw)
        · by_cases hwa : w = a
          · exact hwa ▸ hpa_false
          · exact hall w (by rw [List.idxOf_cons_ne _ (Ne.symm hwa)]; exact Nat.succ_le_succ hw)

/-- Moving `r` forward with `moveBeforeFirst` costs `l.idxOf r + 1` in `ListUpdate.problem α`. -/
theorem stepCost_moveBeforeFirst [Fintype α] {l : List α} (hl : IsArrangement l) (r : α)
    (p : α → Bool) : stepCost l r (moveBeforeFirst r p l) = l.idxOf r + 1 := by
  let l' := moveBeforeFirst r p l
  have hl' : IsArrangement l' := isArrangement_moveBeforeFirst hl r p
  have hinv : inversions l l' =
      (Finset.univ.filter fun x => l.idxOf x < l.idxOf r ∧ l'.idxOf r < l'.idxOf x).card := by
    rw [inversions, ← Finset.card_map (Function.Embedding.sectL α r)]
    congr 1
    ext ⟨x, y⟩
    simp only [mem_inversionSet, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.sectL_apply, Prod.mk.injEq]
    constructor
    · rintro ⟨hxy, hyx⟩
      obtain rfl : y = r := by
        by_contra hyr
        by_cases hxr : x = r
        · subst hxr
          have := ((idxOf_moveBeforeFirst_lt_self_iff hl.1 (hl.2 x) (hl.2 y) hyr p).1 hyx).1
          omega
        · have := (idxOf_moveBeforeFirst_lt_iff_of_ne hl.1 (hl.2 r) p hxr hyr).1
          have := (idxOf_moveBeforeFirst_lt_iff_of_ne hl.1 (hl.2 r) p hyr hxr).1 hyx
          omega
      exact ⟨x, ⟨hxy, hyx⟩, rfl, rfl⟩
    · rintro ⟨x', ⟨hxy, hyx⟩, rfl, rfl⟩
      exact ⟨hxy, hyx⟩
  have hdisj : Disjoint
      (Finset.univ.filter fun x => l'.idxOf x < l'.idxOf r)
      (Finset.univ.filter fun x => l.idxOf x < l.idxOf r ∧ l'.idxOf r < l'.idxOf x) :=
    Finset.disjoint_left.2 fun x h1 h2 => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
  have hunion :
      (Finset.univ.filter fun x => l'.idxOf x < l'.idxOf r) ∪
          (Finset.univ.filter fun x => l.idxOf x < l.idxOf r ∧ l'.idxOf r < l'.idxOf x) =
        Finset.univ.filter fun x => l.idxOf x < l.idxOf r := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h | ⟨h, _⟩)
      · have hxr : x ≠ r := fun he => by rw [he] at h; omega
        exact ((idxOf_moveBeforeFirst_lt_self_iff hl.1 (hl.2 r) (hl.2 x) hxr p).1 h).1
      · exact h
    · intro h
      have hxr : x ≠ r := fun he => by rw [he] at h; omega
      have hne : l'.idxOf x ≠ l'.idxOf r := fun he => hxr (hl'.idxOf_inj.1 he)
      omega
  have hcard : l'.idxOf r + inversions l l' = l.idxOf r := by
    rw [hinv]
    conv_lhs => arg 1; rw [← card_filter_idxOf_lt hl' r]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, card_filter_idxOf_lt hl r]
  dsimp only [l'] at hcard
  rw [stepCost]
  omega

/-! ### `Timestamp(0)` definition and suffix-frequency invariant -/

/-- Controller memory for `Timestamp(0)`: current list arrangement and past requests in reverse
chronological order (most recent first). -/
structure TimestampMem (α : Type) where
  /-- Current list arrangement. -/
  list : List α
  /-- Past requests in reverse chronological order (head is the most recent request). -/
  history : List α

/-- Single step of `Timestamp(0)` on request `r`: if `r` was previously requested, move `r`
immediately before the first earlier item appearing at most once since `r`'s last request;
otherwise leave the list unchanged. -/
@[expose]
def timestampStep (m : TimestampMem α) (r : α) : TimestampMem α :=
  let list' :=
    if r ∈ m.history then
      let recent := m.history.take (m.history.idxOf r)
      moveBeforeFirst r (fun w => decide (recent.count w ≤ 1)) m.list
    else
      m.list
  ⟨list', r :: m.history⟩

/-- Suffix-frequency invariant of `Timestamp(0)`: for every suffix length `k` and items `u, v` with
`u` preceding `v` in `m.list`, if `v` appears at least twice among the `k` most recent requests
then `u` also appears at least twice among the `k` most recent requests. -/
@[expose]
def TimestampInv (m : TimestampMem α) : Prop :=
  ∀ k u v, m.list.idxOf u < m.list.idxOf v →
    2 ≤ (m.history.take k).count v → 2 ≤ (m.history.take k).count u

private theorem count_take_le_of_le {k₁ k₂ : Nat} (hk : k₁ ≤ k₂) (l : List α) (x : α) :
    (l.take k₁).count x ≤ (l.take k₂).count x :=
  (List.take_prefix_take_left hk).sublist.count_le x

private theorem mem_take_iff_idxOf_lt_of_mem {l : List α} {r : α} (hr : r ∈ l) (k : Nat) :
    r ∈ l.take k ↔ l.idxOf r < k := by
  induction l generalizing k with
  | nil => cases hr
  | cons a t ih =>
    cases k with
    | zero => simp only [List.take_zero, List.not_mem_nil, Nat.not_lt_zero]
    | succ k' =>
      by_cases har : a = r
      · subst har
        simp only [List.take_succ_cons, List.mem_cons, true_or, List.idxOf_cons_self,
          Nat.zero_lt_succ]
      · have hrt : r ∈ t := (List.mem_cons.1 hr).resolve_left (Ne.symm har)
        rw [List.take_succ_cons, List.mem_cons, List.idxOf_cons_ne _ har, Nat.succ_lt_succ_iff,
          ← ih hrt k']
        simp [Ne.symm har]

private theorem count_take_idxOf_self (l : List α) (r : α) :
    (l.take (l.idxOf r)).count r = 0 := by
  rw [List.count_eq_zero]
  intro h
  have hr : r ∈ l := List.mem_of_mem_take h
  have := (mem_take_iff_idxOf_lt_of_mem hr _).1 h
  omega

/-- Under `TimestampInv`, moving `r` on a repeat access leaves `x ≠ r` ahead of `r` iff `x` was
ahead of `r` and appeared at least twice since `r`'s last access. -/
theorem idxOf_timestampStep_lt_self_iff {m : TimestampMem α} (hm : IsArrangement m.list)
    (hinv : TimestampInv m) {r x : α} (hx : x ≠ r) (hr : r ∈ m.history) :
    (timestampStep m r).list.idxOf x < (timestampStep m r).list.idxOf r ↔
      m.list.idxOf x < m.list.idxOf r ∧
        2 ≤ (m.history.take (m.history.idxOf r)).count x := by
  simp only [timestampStep, hr, ↓reduceIte]
  rw [idxOf_moveBeforeFirst_lt_self_iff hm.1 (hm.2 r) (hm.2 x) hx]
  refine and_congr_right fun _ => ⟨fun hall => ?_, fun h2 w hw => ?_⟩
  · have h := hall x le_rfl
    simp only [decide_eq_false_iff_not, Nat.not_le] at h
    omega
  · simp only [decide_eq_false_iff_not, Nat.not_le]
    rcases hw.eq_or_lt with heq | hlt
    · rw [hm.idxOf_inj.1 heq]; omega
    · have := hinv (m.history.idxOf r) w x hlt h2
      omega

/-- `timestampStep` preserves the arrangement invariant. -/
theorem isArrangement_timestampStep {m : TimestampMem α} (hm : IsArrangement m.list) (r : α) :
    IsArrangement (timestampStep m r).list := by
  simp only [timestampStep]
  split_ifs
  · exact isArrangement_moveBeforeFirst hm r _
  · exact hm

/-- `timestampStep` preserves the relative order of any two items distinct from `r`. -/
theorem idxOf_timestampStep_lt_iff_of_ne {m : TimestampMem α} (hm : IsArrangement m.list)
    {r x y : α} (hx : x ≠ r) (hy : y ≠ r) :
    (timestampStep m r).list.idxOf x < (timestampStep m r).list.idxOf y ↔
      m.list.idxOf x < m.list.idxOf y := by
  simp only [timestampStep]
  split_ifs
  · exact idxOf_moveBeforeFirst_lt_iff_of_ne hm.1 (hm.2 r) _ hx hy
  · exact Iff.rfl

/-- `timestampStep` preserves `TimestampInv`. -/
theorem TimestampInv.step {m : TimestampMem α} (hm : IsArrangement m.list)
    (hinv : TimestampInv m) (r : α) : TimestampInv (timestampStep m r) := by
  intro k u v huv hv
  cases k with
  | zero =>
    simp only [List.take_zero, List.count_nil] at hv
    omega
  | succ k' =>
    change 2 ≤ (r :: m.history.take k').count u
    change 2 ≤ (r :: m.history.take k').count v at hv
    by_cases hur : u = r
    · subst hur
      have hvr : v ≠ u := fun h => by rw [h] at huv; omega
      rw [List.count_cons_of_ne (Ne.symm hvr)] at hv
      rw [List.count_cons_self]
      by_cases hord : m.list.idxOf u < m.list.idxOf v
      · have := hinv k' u v hord hv
        omega
      · have hne : m.list.idxOf u ≠ m.list.idxOf v := fun h => hvr (hm.idxOf_inj.1 h).symm
        have hvu : m.list.idxOf v < m.list.idxOf u := by omega
        have hu_mem : u ∈ m.history := by
          by_contra hu_not
          have hlist : (timestampStep m u).list = m.list := by
            simp only [timestampStep, hu_not, ↓reduceIte]
          rw [hlist] at huv
          omega
        have hlt_count : (m.history.take (m.history.idxOf u)).count v ≤ 1 := by
          by_contra hge
          have hstay := (idxOf_timestampStep_lt_self_iff hm hinv hvr hu_mem).2 ⟨hvu, by omega⟩
          omega
        have hidx_lt : m.history.idxOf u < k' := by
          by_contra hk
          have hle := count_take_le_of_le (Nat.le_of_not_lt hk) m.history v
          omega
        have hu_in : u ∈ m.history.take k' := (mem_take_iff_idxOf_lt_of_mem hu_mem k').2 hidx_lt
        have hpos : 1 ≤ (m.history.take k').count u := List.count_pos_iff.2 hu_in
        omega
    · by_cases hvr : v = r
      · subst hvr
        rw [List.count_cons_self] at hv
        rw [List.count_cons_of_ne (Ne.symm hur)]
        have hv_in : v ∈ m.history.take k' := List.count_pos_iff.1 (by omega)
        have hv_mem : v ∈ m.history := List.mem_of_mem_take hv_in
        have hidx_lt : m.history.idxOf v < k' :=
          (mem_take_iff_idxOf_lt_of_mem hv_mem k').1 hv_in
        have h2 := ((idxOf_timestampStep_lt_self_iff hm hinv hur hv_mem).1 huv).2
        exact h2.trans (count_take_le_of_le (Nat.le_of_lt hidx_lt) m.history u)
      · rw [List.count_cons_of_ne (Ne.symm hvr)] at hv
        rw [List.count_cons_of_ne (Ne.symm hur)]
        have hord := (idxOf_timestampStep_lt_iff_of_ne hm hur hvr).1 huv
        exact hinv k' u v hord hv

/-- `Timestamp(0)` pays exactly the 1-based position of the requested item. -/
theorem stepCost_timestampStep [Fintype α] {m : TimestampMem α} (hm : IsArrangement m.list)
    (r : α) : stepCost m.list r (timestampStep m r).list = m.list.idxOf r + 1 := by
  simp only [timestampStep]
  split_ifs
  · exact stepCost_moveBeforeFirst hm r _
  · rw [stepCost, inversions_self, Nat.zero_add]

/-- The deterministic `Timestamp(0)` strategy for list update over `α` ([Albers1998]). -/
abbrev timestamp0 (α : Type) [Fintype α] [DecidableEq α] : DetStrategy (problem α) where
  Mem := TimestampMem α
  ValidMem m := IsArrangement m.list ∧ TimestampInv m
  project m := m.list
  init s₀ := ⟨s₀, []⟩
  step := timestampStep
  valid_init h :=
    ⟨⟨h, fun k _ _ _ hv => by simp only [List.take_nil, List.count_nil] at hv; omega⟩, rfl⟩
  valid_step r h :=
    ⟨⟨isArrangement_timestampStep h.1 r, h.2.step h.1 r⟩, h.1, isArrangement_timestampStep h.1 r⟩

/-! ### Pairwise cost decomposition and the 6-state phase automaton -/

/-- Ordered pairs `(x, y)` with `x` preceding `y` in the reference arrangement `m₀`. Every
unordered pair of distinct items appears in `orderedPairs m₀` with a unique orientation. -/
@[expose]
def orderedPairs [Fintype α] (m₀ : List α) : Finset (α × α) :=
  Finset.univ.filter fun p => m₀.idxOf p.1 < m₀.idxOf p.2

/-- Every pair in `orderedPairs m₀` has distinct components. -/
theorem ne_of_mem_orderedPairs [Fintype α] {m₀ : List α} {p : α × α}
    (hp : p ∈ orderedPairs m₀) : p.1 ≠ p.2 := fun h => by
  have hlt := (Finset.mem_filter.1 hp).2
  rw [h] at hlt
  omega

/-- Partial-cost contribution of an offline transition `s ↦ s'` serving `r` on the unordered pair
`{x, y}`: `1` if `s` and `s'` disagree on `{x, y}`, plus `1` if `r ∈ {x, y}` and the other item
precedes `r` in `s'`. -/
@[expose]
def pairOffCost (x y : α) (s : List α) (r : α) (s' : List α) : Nat :=
  (if (decide (s.idxOf x < s.idxOf y) != decide (s'.idxOf x < s'.idxOf y)) then 1 else 0) +
    (if r = x ∧ s'.idxOf y < s'.idxOf x then 1 else 0) +
    (if r = y ∧ s'.idxOf x < s'.idxOf y then 1 else 0)

/-- Sum of pairwise access indicators over `orderedPairs m₀` equals `l.idxOf r`. -/
theorem sum_orderedPairs_idxOf [Fintype α] {m₀ l : List α} (hm₀ : IsArrangement m₀)
    (hl : IsArrangement l) (r : α) :
    ∑ p ∈ orderedPairs m₀,
      ((if r = p.1 ∧ l.idxOf p.2 < l.idxOf p.1 then 1 else 0) +
        (if r = p.2 ∧ l.idxOf p.1 < l.idxOf p.2 then 1 else 0)) =
      l.idxOf r := by
  rw [Finset.sum_add_distrib]
  have h1 :
      ∑ p ∈ orderedPairs m₀, (if r = p.1 ∧ l.idxOf p.2 < l.idxOf p.1 then 1 else 0) =
        (Finset.univ.filter fun x => m₀.idxOf r < m₀.idxOf x ∧ l.idxOf x < l.idxOf r).card := by
    rw [Finset.sum_boole, Nat.cast_id, ← Finset.card_map (Function.Embedding.sectR r α)]
    congr 1
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, orderedPairs, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.sectR_apply, Prod.mk.injEq]
    constructor
    · rintro ⟨hord, rfl, hlt⟩
      exact ⟨b, ⟨hord, hlt⟩, rfl, rfl⟩
    · rintro ⟨x, ⟨hord, hlt⟩, rfl, rfl⟩
      exact ⟨hord, rfl, hlt⟩
  have h2 :
      ∑ p ∈ orderedPairs m₀, (if r = p.2 ∧ l.idxOf p.1 < l.idxOf p.2 then 1 else 0) =
        (Finset.univ.filter fun x => m₀.idxOf x < m₀.idxOf r ∧ l.idxOf x < l.idxOf r).card := by
    rw [Finset.sum_boole, Nat.cast_id, ← Finset.card_map (Function.Embedding.sectL α r)]
    congr 1
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, orderedPairs, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.sectL_apply, Prod.mk.injEq]
    constructor
    · rintro ⟨hord, rfl, hlt⟩
      exact ⟨a, ⟨hord, hlt⟩, rfl, rfl⟩
    · rintro ⟨x, ⟨hord, hlt⟩, rfl, rfl⟩
      exact ⟨hord, rfl, hlt⟩
  rw [h1, h2, ← Finset.card_union_of_disjoint]
  · conv_rhs => rw [← card_filter_idxOf_lt hl r]
    congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · intro h
      have hxr : x ≠ r := fun he => by rw [he] at h; omega
      have hne : m₀.idxOf x ≠ m₀.idxOf r := fun he => hxr (hm₀.idxOf_inj.1 he)
      omega
  · exact Finset.disjoint_left.2 fun x hx1 hx2 => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      omega

/-- Sum of pairwise disagreement indicators over `orderedPairs m₀` equals `inversions s s'`. -/
theorem sum_orderedPairs_inversions [Fintype α] {m₀ s s' : List α} (hm₀ : IsArrangement m₀)
    (hs : IsArrangement s) (hs' : IsArrangement s') :
    ∑ p ∈ orderedPairs m₀,
      (if (decide (s.idxOf p.1 < s.idxOf p.2) != decide (s'.idxOf p.1 < s'.idxOf p.2))
        then 1 else 0) =
      inversions s s' := by
  rw [Finset.sum_boole, Nat.cast_id, inversions]
  refine Finset.card_bij
    (fun p _ => if s.idxOf p.1 < s.idxOf p.2 then p else (p.2, p.1))
    (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ heq => ?_) (fun q hq => ?_)
  · have hne : p.1 ≠ p.2 := ne_of_mem_orderedPairs (Finset.mem_filter.1 hp).1
    simp only [Finset.mem_filter, orderedPairs, Finset.mem_univ, true_and] at hp
    have hns : s.idxOf p.1 ≠ s.idxOf p.2 := fun h => hne (hs.idxOf_inj.1 h)
    have hns' : s'.idxOf p.1 ≠ s'.idxOf p.2 := fun h => hne (hs'.idxOf_inj.1 h)
    split_ifs with hlt
    · rw [mem_inversionSet]
      have h2 := hp.2
      simp only [hlt, decide_true, Bool.true_bne, Bool.not_eq_true', decide_eq_false_iff_not] at h2
      omega
    · rw [mem_inversionSet]
      have h2 := hp.2
      simp only [hlt, decide_false, Bool.false_bne, decide_eq_true_eq] at h2
      omega
  · simp only [Finset.mem_filter, orderedPairs, Finset.mem_univ, true_and] at hp₁ hp₂
    split_ifs at heq with h₁ h₂ h₂
    · exact heq
    · obtain ⟨h12, h21⟩ := Prod.mk.inj heq
      rw [h12, h21] at hp₁
      omega
    · obtain ⟨h12, h21⟩ := Prod.mk.inj heq
      rw [← h12, ← h21] at hp₂
      omega
    · obtain ⟨h12, h21⟩ := Prod.mk.inj heq
      exact Prod.ext h21 h12
  · rw [mem_inversionSet] at hq
    have hne : q.1 ≠ q.2 := fun h => by rw [h] at hq; omega
    have hnm : m₀.idxOf q.1 ≠ m₀.idxOf q.2 := fun h => hne (hm₀.idxOf_inj.1 h)
    by_cases hlt : m₀.idxOf q.1 < m₀.idxOf q.2
    · refine ⟨q, ?_, ?_⟩
      · simp only [Finset.mem_filter, orderedPairs, Finset.mem_univ, true_and, hlt]
        have h1 : decide (s.idxOf q.1 < s.idxOf q.2) = true := decide_eq_true hq.1
        have h2 : decide (s'.idxOf q.1 < s'.idxOf q.2) = false := decide_eq_false (by omega)
        simp [h1, h2]
      · simp [hq.1]
    · refine ⟨(q.2, q.1), ?_, ?_⟩
      · simp only [Finset.mem_filter, orderedPairs, Finset.mem_univ, true_and]
        refine ⟨by omega, ?_⟩
        have h1 : decide (s.idxOf q.2 < s.idxOf q.1) = false := decide_eq_false (by omega)
        have h2 : decide (s'.idxOf q.2 < s'.idxOf q.1) = true := decide_eq_true hq.2
        simp [h1, h2]
      · simp [show ¬ s.idxOf q.2 < s.idxOf q.1 by omega]

/-- Exact pairwise decomposition of offline partial cost `inversions s s' + s'.idxOf r`. -/
theorem sum_orderedPairs_pairOffCost [Fintype α] {m₀ s s' : List α} (hm₀ : IsArrangement m₀)
    (hs : IsArrangement s) (hs' : IsArrangement s') (r : α) :
    ∑ p ∈ orderedPairs m₀, pairOffCost p.1 p.2 s r s' = inversions s s' + s'.idxOf r := by
  have hrew : ∀ p ∈ orderedPairs m₀,
      pairOffCost p.1 p.2 s r s' =
        (if (decide (s.idxOf p.1 < s.idxOf p.2) != decide (s'.idxOf p.1 < s'.idxOf p.2))
          then 1 else 0) +
        ((if r = p.1 ∧ s'.idxOf p.2 < s'.idxOf p.1 then 1 else 0) +
          (if r = p.2 ∧ s'.idxOf p.1 < s'.idxOf p.2 then 1 else 0)) := fun p _ => by
    simp only [pairOffCost, Nat.add_assoc]
  rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib,
    sum_orderedPairs_inversions hm₀ hs hs', sum_orderedPairs_idxOf hm₀ hs' r]

/-- The 6-state pairwise history automaton for a pair `(x, y)` initially ordered `x` before `y`.
Each state records the recent `{x, y}` access pattern determining both `Timestamp(0)`'s relative
order and `BIT`'s exact 4-bit distribution. -/
inductive PairPhase where
  | xx
  | yx
  | xxy
  | yyx
  | xy
  | yy
  deriving DecidableEq

namespace PairPhase

/-- Transition on a request to the first item `x`. -/
@[expose]
def stepFst : PairPhase → PairPhase
  | .xx  => .xx
  | .yx  => .xx
  | .xxy => .yx
  | .yyx => .xx
  | .xy  => .yx
  | .yy  => .yyx

/-- Transition on a request to the second item `y`. -/
@[expose]
def stepSnd : PairPhase → PairPhase
  | .xx  => .xxy
  | .yx  => .xy
  | .xxy => .yy
  | .yyx => .xy
  | .xy  => .yy
  | .yy  => .yy

/-- Transition on an arbitrary request `r` (requests outside `{x, y}` leave the phase fixed). -/
@[expose]
def step (x y r : α) (ph : PairPhase) : PairPhase :=
  if r = x then ph.stepFst else if r = y then ph.stepSnd else ph

/-- Whether `y` precedes `x` in `Timestamp(0)`'s list at phase `ph`. -/
@[expose]
def tsOrder : PairPhase → Bool
  | .xx | .yx | .xxy => false
  | .yyx | .xy | .yy => true

/-- Partial-cost contribution of `Timestamp(0)` on `{x, y}` at request `r`. -/
@[expose]
def tsCost (x y r : α) (ph : PairPhase) : Nat :=
  (if r = x ∧ ph.tsOrder = true then 1 else 0) +
    (if r = y ∧ ph.tsOrder = false then 1 else 0)

end PairPhase

/-- Invariant linking a `Timestamp(0)` controller state `m` to the pairwise phase `ph`
on `(x, y)`. -/
@[expose]
def TimestampPairRel (x y : α) (m : TimestampMem α) : PairPhase → Prop
  | .xx  => m.list.idxOf x < m.list.idxOf y ∧
              (y ∈ m.history → 2 ≤ (m.history.take (m.history.idxOf y)).count x)
  | .yx  => m.list.idxOf x < m.list.idxOf y ∧ y ∈ m.history ∧
              (m.history.take (m.history.idxOf y)).count x = 1
  | .xxy => m.list.idxOf x < m.list.idxOf y ∧ y ∈ m.history ∧
              (m.history.take (m.history.idxOf y)).count x = 0
  | .yyx => m.list.idxOf y < m.list.idxOf x ∧ x ∈ m.history ∧
              (m.history.take (m.history.idxOf x)).count y = 0
  | .xy  => m.list.idxOf y < m.list.idxOf x ∧ x ∈ m.history ∧
              (m.history.take (m.history.idxOf x)).count y = 1
  | .yy  => m.list.idxOf y < m.list.idxOf x ∧
              (x ∈ m.history → 2 ≤ (m.history.take (m.history.idxOf x)).count y)

theorem TimestampPairRel.init {m₀ : List α} {x y : α} (hord : m₀.idxOf x < m₀.idxOf y) :
    TimestampPairRel x y ⟨m₀, []⟩ .xx :=
  ⟨hord, fun h => absurd h List.not_mem_nil⟩

theorem TimestampPairRel.order_iff {x y : α} {m : TimestampMem α} {ph : PairPhase}
    (hrel : TimestampPairRel x y m ph) :
    m.list.idxOf y < m.list.idxOf x ↔ ph.tsOrder = true := by
  cases ph <;>
    simp only [TimestampPairRel, PairPhase.tsOrder, Bool.false_eq_true, iff_false, iff_true]
      at hrel ⊢ <;>
    omega

private theorem count_take_cons_of_ne {a b r : α} (hbr : b ≠ r) (hist : List α) :
    ((r :: hist).take ((r :: hist).idxOf b)).count a =
      (if a = r then 1 else 0) + (hist.take (hist.idxOf b)).count a := by
  rw [List.idxOf_cons_ne _ (Ne.symm hbr), List.take_succ_cons]
  by_cases har : a = r
  · subst har
    rw [List.count_cons_self]
    simp [Nat.add_comm]
  · rw [List.count_cons_of_ne (Ne.symm har)]
    simp [har]

private theorem count_take_eq_zero_imp {a b : α} (hab : a ≠ b) {hist : List α}
    (ha : a ∈ hist) (hb : b ∈ hist) (h0 : (hist.take (hist.idxOf a)).count b = 0) :
    1 ≤ (hist.take (hist.idxOf b)).count a := by
  have hbnot : b ∉ hist.take (hist.idxOf a) := List.count_eq_zero.1 h0
  have hle : hist.idxOf a ≤ hist.idxOf b := by
    by_contra hlt
    exact hbnot ((mem_take_iff_idxOf_lt_of_mem hb _).2 (Nat.lt_of_not_ge hlt))
  have hne : hist.idxOf a ≠ hist.idxOf b := fun h => by
    have h1 : hist[hist.idxOf a]'(List.idxOf_lt_length_iff.2 ha) = a :=
      List.getElem_idxOf (List.idxOf_lt_length_iff.2 ha)
    have h2 : hist[hist.idxOf b]'(List.idxOf_lt_length_iff.2 hb) = b :=
      List.getElem_idxOf (List.idxOf_lt_length_iff.2 hb)
    simp only [h] at h1
    exact hab (h1.symm.trans h2)
  have hlt : hist.idxOf a < hist.idxOf b := lt_of_le_of_ne hle hne
  exact List.count_pos_iff.2 ((mem_take_iff_idxOf_lt_of_mem ha _).2 hlt)

private theorem count_take_pos_imp_zero {a b : α} {hist : List α}
    (hpos : 1 ≤ (hist.take (hist.idxOf a)).count b) :
    b ∈ hist ∧ (hist.take (hist.idxOf b)).count a = 0 := by
  have hbin : b ∈ hist.take (hist.idxOf a) := List.count_pos_iff.1 (by omega)
  have hb : b ∈ hist := List.mem_of_mem_take hbin
  have hlt : hist.idxOf b < hist.idxOf a := (mem_take_iff_idxOf_lt_of_mem hb _).1 hbin
  refine ⟨hb, List.count_eq_zero.2 fun hain => ?_⟩
  have ha : a ∈ hist := List.mem_of_mem_take hain
  have := (mem_take_iff_idxOf_lt_of_mem ha _).1 hain
  omega

/-- Auxiliary preservation of `TimestampPairRel` on a request to `x` (first item). -/
private theorem timestampPairRel_step_fst {x y : α} (hxy : x ≠ y) {m : TimestampMem α}
    (hm : IsArrangement m.list) (hinv : TimestampInv m) {ph : PairPhase}
    (hrel : TimestampPairRel x y m ph) :
    TimestampPairRel x y (timestampStep m x) ph.stepFst := by
  have hne_ord : ∀ l : List α, IsArrangement l → l.idxOf x ≠ l.idxOf y :=
    fun l hl h => hxy (hl.idxOf_inj.1 h)
  have hm' : IsArrangement (timestampStep m x).list := isArrangement_timestampStep hm x
  have hstay_xy : m.list.idxOf x < m.list.idxOf y →
      (timestampStep m x).list.idxOf x < (timestampStep m x).list.idxOf y := by
    intro hord
    have hnot : ¬ (timestampStep m x).list.idxOf y < (timestampStep m x).list.idxOf x := by
      intro hlt
      by_cases hx : x ∈ m.history
      · have := ((idxOf_timestampStep_lt_self_iff hm hinv hxy.symm hx).1 hlt).1
        omega
      · simp only [timestampStep, hx, ↓reduceIte] at hlt
        omega
    have := hne_ord _ hm'
    omega
  have hmove_xy : x ∈ m.history → (m.history.take (m.history.idxOf x)).count y ≤ 1 →
      (timestampStep m x).list.idxOf x < (timestampStep m x).list.idxOf y := by
    intro hx hle
    have hnot : ¬ (timestampStep m x).list.idxOf y < (timestampStep m x).list.idxOf x := by
      intro hlt
      have := ((idxOf_timestampStep_lt_self_iff hm hinv hxy.symm hx).1 hlt).2
      omega
    have := hne_ord _ hm'
    omega
  cases ph with
  | xx =>
    refine ⟨hstay_xy hrel.1, fun hy => ?_⟩
    have hy' : y ∈ m.history := (List.mem_cons.1 hy).resolve_left hxy.symm
    have h2 := hrel.2 hy'
    change 2 ≤ ((x :: m.history).take ((x :: m.history).idxOf y)).count x
    rw [count_take_cons_of_ne hxy.symm]
    simp only [↓reduceIte]
    omega
  | yx =>
    obtain ⟨hord, hy, h1⟩ := hrel
    refine ⟨hstay_xy hord, fun _ => ?_⟩
    change 2 ≤ ((x :: m.history).take ((x :: m.history).idxOf y)).count x
    rw [count_take_cons_of_ne hxy.symm]
    simp only [↓reduceIte]
    omega
  | xxy =>
    obtain ⟨hord, hy, h0⟩ := hrel
    refine ⟨hstay_xy hord, List.mem_cons_of_mem x hy, ?_⟩
    change ((x :: m.history).take ((x :: m.history).idxOf y)).count x = 1
    rw [count_take_cons_of_ne hxy.symm]
    simp only [↓reduceIte]
    omega
  | yyx =>
    obtain ⟨_, hx, h0⟩ := hrel
    refine ⟨hmove_xy hx (by omega), fun hy => ?_⟩
    have hy' : y ∈ m.history := (List.mem_cons.1 hy).resolve_left hxy.symm
    have hpos := count_take_eq_zero_imp hxy hx hy' h0
    change 2 ≤ ((x :: m.history).take ((x :: m.history).idxOf y)).count x
    rw [count_take_cons_of_ne hxy.symm]
    simp only [↓reduceIte]
    omega
  | xy =>
    obtain ⟨_, hx, h1⟩ := hrel
    obtain ⟨hy, h0⟩ :=
      count_take_pos_imp_zero (by omega : 1 ≤ (m.history.take (m.history.idxOf x)).count y)
    refine ⟨hmove_xy hx (by omega), List.mem_cons_of_mem x hy, ?_⟩
    change ((x :: m.history).take ((x :: m.history).idxOf y)).count x = 1
    rw [count_take_cons_of_ne hxy.symm]
    simp only [↓reduceIte]
    omega
  | yy =>
    obtain ⟨hord, h2⟩ := hrel
    have hstay : (timestampStep m x).list.idxOf y < (timestampStep m x).list.idxOf x := by
      by_cases hx : x ∈ m.history
      · exact (idxOf_timestampStep_lt_self_iff hm hinv hxy.symm hx).2 ⟨hord, h2 hx⟩
      · simp only [timestampStep, hx, ↓reduceIte]
        exact hord
    refine ⟨hstay, List.mem_cons_self, ?_⟩
    change ((x :: m.history).take ((x :: m.history).idxOf x)).count y = 0
    simp only [List.idxOf_cons_self, List.take_zero, List.count_nil]

/-- Auxiliary symmetry swapping `x` and `y` on `PairPhase`. -/
private def PairPhase.swap : PairPhase → PairPhase
  | .xx  => .yy
  | .yx  => .xy
  | .xxy => .yyx
  | .yyx => .xxy
  | .xy  => .yx
  | .yy  => .xx

private theorem timestampPairRel_swap_iff {x y : α} {m : TimestampMem α} {ph : PairPhase} :
    TimestampPairRel y x m ph.swap ↔ TimestampPairRel x y m ph := by
  cases ph <;> rfl

private theorem timestampPairRel_step_other_lt {x y r : α} (hrx : r ≠ x) (hry : r ≠ y)
    {m : TimestampMem α} (hm : IsArrangement m.list) {ph : PairPhase} (hph : ph.tsOrder = false)
    (hrel : TimestampPairRel x y m ph) : TimestampPairRel x y (timestampStep m r) ph := by
  have hord_iff :
      (timestampStep m r).list.idxOf x < (timestampStep m r).list.idxOf y ↔
        m.list.idxOf x < m.list.idxOf y :=
    idxOf_timestampStep_lt_iff_of_ne hm (Ne.symm hrx) (Ne.symm hry)
  have hcx : ((r :: m.history).take ((r :: m.history).idxOf y)).count x =
      (m.history.take (m.history.idxOf y)).count x := by
    rw [count_take_cons_of_ne (Ne.symm hry)]
    simp [Ne.symm hrx]
  cases ph with
  | xx =>
    refine ⟨hord_iff.2 hrel.1, fun hy => ?_⟩
    have hy' : y ∈ m.history := (List.mem_cons.1 hy).resolve_left (Ne.symm hry)
    change 2 ≤ ((r :: m.history).take ((r :: m.history).idxOf y)).count x
    rw [hcx]
    exact hrel.2 hy'
  | yx =>
    exact ⟨hord_iff.2 hrel.1, List.mem_cons_of_mem r hrel.2.1, by
      change ((r :: m.history).take ((r :: m.history).idxOf y)).count x = 1
      rw [hcx]; exact hrel.2.2⟩
  | xxy =>
    exact ⟨hord_iff.2 hrel.1, List.mem_cons_of_mem r hrel.2.1, by
      change ((r :: m.history).take ((r :: m.history).idxOf y)).count x = 0
      rw [hcx]; exact hrel.2.2⟩
  | yyx | xy | yy => cases hph

/-- `PairPhase.step` tracks `timestampStep` on every pair of distinct items. -/
theorem TimestampPairRel.step {x y : α} (hxy : x ≠ y) {m : TimestampMem α}
    (hm : IsArrangement m.list) (hinv : TimestampInv m) {ph : PairPhase}
    (hrel : TimestampPairRel x y m ph) (r : α) :
    TimestampPairRel x y (timestampStep m r) (ph.step x y r) := by
  simp only [PairPhase.step]
  split_ifs with hrx hry
  · subst hrx
    exact timestampPairRel_step_fst hxy hm hinv hrel
  · subst hry
    have hsw := timestampPairRel_step_fst hxy.symm hm hinv (timestampPairRel_swap_iff.2 hrel)
    have hstep_swap : ph.swap.stepFst = ph.stepSnd.swap := by cases ph <;> rfl
    rw [hstep_swap] at hsw
    exact timestampPairRel_swap_iff.1 hsw
  · cases hts : ph.tsOrder with
    | false => exact timestampPairRel_step_other_lt hrx hry hm hts hrel
    | true =>
      have hsw_ts : ph.swap.tsOrder = false := by cases ph <;> cases hts <;> rfl
      exact timestampPairRel_swap_iff.1
        (timestampPairRel_step_other_lt hry hrx hm hsw_ts (timestampPairRel_swap_iff.2 hrel))

/-! ### `2`-competitiveness of `Timestamp(0)` -/

/-- Pairwise potential for `Timestamp(0)` (`2`-competitiveness), indexed by `PairPhase` and whether
`y` precedes `x` in the offline list (`optInv = true`). -/
private def tsPairPotential (ph : PairPhase) (optInv : Bool) : Nat :=
  match ph, optInv with
  | .xx,  false => 0
  | .xx,  true  => 2
  | .yx,  false => 1
  | .yx,  true  => 2
  | .xxy, false => 1
  | .xxy, true  => 1
  | .yyx, false => 1
  | .yyx, true  => 1
  | .xy,  false => 2
  | .xy,  true  => 1
  | .yy,  false => 2
  | .yy,  true  => 0

/-- Reduce a pairwise potential step inequality on arrangements `(s, s')` to finite checks over
`PairPhase × Bool × Bool` for the three request cases (`r = x`, `r = y`, and `r ∉ {x, y}`). -/
theorem pairPhase_step_le_of_cases {x y : α} (hxy : x ≠ y) {s s' : List α}
    (hs : IsArrangement s) (hs' : IsArrangement s') {c : Nat}
    {pot : PairPhase → Bool → Nat} {algCost : PairPhase → α → Nat}
    (hfst : ∀ ph o o',
      algCost ph x + pot ph.stepFst o' ≤
        c * ((if (o != o') then 1 else 0) + if o' = true then 1 else 0) + pot ph o)
    (hsnd : ∀ ph o o',
      algCost ph y + pot ph.stepSnd o' ≤
        c * ((if (o != o') then 1 else 0) + if o' = false then 1 else 0) + pot ph o)
    (hother : ∀ r, r ≠ x → r ≠ y → ∀ ph o o',
      algCost ph r + pot ph o' ≤ c * (if (o != o') then 1 else 0) + pot ph o)
    (ph : PairPhase) (r : α) :
    algCost ph r + pot (ph.step x y r) (decide (s'.idxOf y < s'.idxOf x)) ≤
      c * pairOffCost x y s r s' + pot ph (decide (s.idxOf y < s.idxOf x)) := by
  have hns : s.idxOf x ≠ s.idxOf y := fun h => hxy (hs.idxOf_inj.1 h)
  have hns' : s'.idxOf x ≠ s'.idxOf y := fun h => hxy (hs'.idxOf_inj.1 h)
  have hdec : decide (s.idxOf x < s.idxOf y) = !(decide (s.idxOf y < s.idxOf x)) := by
    by_cases h : s.idxOf y < s.idxOf x <;>
      simp [h, show s.idxOf x < s.idxOf y ↔ ¬ s.idxOf y < s.idxOf x by omega]
  have hlt' : (s'.idxOf x < s'.idxOf y) ↔ decide (s'.idxOf y < s'.idxOf x) = false := by
    simp only [decide_eq_false_iff_not]; omega
  have hgt' : (s'.idxOf y < s'.idxOf x) ↔ decide (s'.idxOf y < s'.idxOf x) = true := by
    simp only [decide_eq_true_eq]
  generalize ho : decide (s.idxOf y < s.idxOf x) = o
  generalize ho' : decide (s'.idxOf y < s'.idxOf x) = o'
  rw [ho] at hdec
  rw [ho'] at hlt' hgt'
  have hbne : ((!o) != decide (o' = false)) = (o != o') := by cases o <;> cases o' <;> rfl
  simp only [pairOffCost, hdec, hlt', hgt', hbne, PairPhase.step]
  by_cases hrx : r = x
  · subst hrx
    simpa only [↓reduceIte, hxy, false_and, Nat.add_zero, true_and] using hfst ph o o'
  · by_cases hry : r = y
    · subst hry
      simpa only [hrx, ↓reduceIte, false_and, Nat.add_zero, true_and] using hsnd ph o o'
    · simpa only [hrx, hry, ↓reduceIte, false_and, Nat.add_zero] using hother r hrx hry ph o o'

private theorem tsPairPotential_step_le {x y : α} (hxy : x ≠ y) {s s' : List α}
    (hs : IsArrangement s) (hs' : IsArrangement s') (ph : PairPhase) (r : α) :
    ph.tsCost x y r + tsPairPotential (ph.step x y r) (decide (s'.idxOf y < s'.idxOf x)) ≤
      2 * pairOffCost x y s r s' + tsPairPotential ph (decide (s.idxOf y < s.idxOf x)) :=
  pairPhase_step_le_of_cases hxy hs hs' (c := 2) (pot := tsPairPotential)
    (algCost := fun ph r => ph.tsCost x y r)
    (fun ph o o' => by
      simp only [PairPhase.tsCost, ↓reduceIte, hxy, false_and, Nat.add_zero, true_and]
      cases ph <;> cases o <;> cases o' <;> decide)
    (fun ph o o' => by
      simp only [PairPhase.tsCost, hxy.symm, ↓reduceIte, false_and, Nat.zero_add, true_and]
      cases ph <;> cases o <;> cases o' <;> decide)
    (fun r hrx hry ph o o' => by
      simp only [PairPhase.tsCost, hrx, hry, false_and, ↓reduceIte, Nat.add_zero]
      cases ph <;> cases o <;> cases o' <;> decide)
    ph r

/-- Advance a pairwise phase along a request list. -/
@[expose]
def PairPhase.run (x y : α) : PairPhase → List α → PairPhase
  | ph, [] => ph
  | ph, r :: rs => PairPhase.run x y (ph.step x y r) rs

/-- Initial inversion count equals the number of pairs in `orderedPairs m₀` inverted in `s₀`. -/
private theorem card_filter_orderedPairs_inv [Fintype α] (m₀ s₀ : List α) :
    ((orderedPairs m₀).filter fun p => s₀.idxOf p.2 < s₀.idxOf p.1).card = inversions m₀ s₀ := by
  rw [inversions]
  congr 1
  ext ⟨x, y⟩
  simp only [Finset.mem_filter, orderedPairs, Finset.mem_univ, true_and, mem_inversionSet]

/-- Summing a pairwise initial potential that vanishes on aligned pairs yields
`f true * inversions`. -/
theorem sum_orderedPairs_init_pot [Fintype α] (m₀ s₀ : List α) (f : Bool → Nat)
    (hf : f false = 0) :
    ∑ p ∈ orderedPairs m₀, f (decide (s₀.idxOf p.2 < s₀.idxOf p.1)) =
      f true * inversions m₀ s₀ := by
  rw [← card_filter_orderedPairs_inv m₀ s₀, Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hlt : s₀.idxOf p.2 < s₀.idxOf p.1 <;> simp [hlt, hf]

/-- Summing a pairwise `Timestamp(0)` cost indicator over `orderedPairs m₀` equals
`m.list.idxOf r`. -/
theorem sum_orderedPairs_tsCost [Fintype α] {m₀ : List α} (hm₀ : IsArrangement m₀)
    {m : TimestampMem α} (hm : IsArrangement m.list) (ph : α × α → PairPhase)
    (hrel : ∀ p ∈ orderedPairs m₀, TimestampPairRel p.1 p.2 m (ph p)) (r : α) :
    ∑ p ∈ orderedPairs m₀, (ph p).tsCost p.1 p.2 r = m.list.idxOf r := by
  rw [← sum_orderedPairs_idxOf hm₀ hm r]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hne : p.1 ≠ p.2 := ne_of_mem_orderedPairs hp
  have hord := (hrel p hp).order_iff
  have hrev : m.list.idxOf p.1 < m.list.idxOf p.2 ↔ (ph p).tsOrder = false := by
    have hneq : m.list.idxOf p.1 ≠ m.list.idxOf p.2 := fun h => hne (hm.idxOf_inj.1 h)
    cases hts : (ph p).tsOrder
    · simp only [hts, Bool.false_eq_true, iff_false] at hord
      simp only [iff_true]
      omega
    · simp only [hts, iff_true] at hord
      simp only [Bool.true_eq_false, iff_false]
      omega
  simp only [PairPhase.tsCost, hord, hrev]

/-- Sum a pairwise step potential inequality over `orderedPairs m₀` and substitute the pairwise
offline cost decomposition `sum_orderedPairs_pairOffCost`. -/
theorem sum_orderedPairs_pairStep_le [Fintype α] {m₀ s₀ s' : List α}
    (hm₀ : IsArrangement m₀) (hs₀ : IsArrangement s₀) (hs' : IsArrangement s')
    (ph : α × α → PairPhase) (r : α)
    (stepCostF : α × α → Nat) (pot : PairPhase → Bool → Nat) (c : Nat)
    (hstep : ∀ p ∈ orderedPairs m₀,
      stepCostF p +
        pot ((ph p).step p.1 p.2 r) (decide (s'.idxOf p.2 < s'.idxOf p.1)) ≤
        c * pairOffCost p.1 p.2 s₀ r s' +
          pot (ph p) (decide (s₀.idxOf p.2 < s₀.idxOf p.1))) :
    (∑ p ∈ orderedPairs m₀, stepCostF p) +
        (∑ p ∈ orderedPairs m₀,
          pot ((ph p).step p.1 p.2 r) (decide (s'.idxOf p.2 < s'.idxOf p.1))) ≤
      c * (inversions s₀ s' + s'.idxOf r) +
        ∑ p ∈ orderedPairs m₀, pot (ph p) (decide (s₀.idxOf p.2 < s₀.idxOf p.1)) := by
  rw [← sum_orderedPairs_pairOffCost hm₀ hs₀ hs' r, ← Finset.sum_add_distrib, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum hstep

private theorem timestamp0_costFrom_add_pot_le [Fintype α] {m₀ s₀ : List α}
    (hm₀ : IsArrangement m₀) (hs₀ : IsArrangement s₀) {reqs : List α} {states : List (List α)}
    (hv : (problem α).ValidSchedule s₀ reqs states) (m : TimestampMem α)
    (hm : IsArrangement m.list) (hinv : TimestampInv m) (ph : α × α → PairPhase)
    (hrel : ∀ p ∈ orderedPairs m₀, TimestampPairRel p.1 p.2 m (ph p)) :
    (timestamp0 α).costFrom m reqs +
        (∑ p ∈ orderedPairs m₀,
          tsPairPotential ((ph p).run p.1 p.2 reqs)
            (decide (((problem α).finalState s₀ states).idxOf p.2 <
              ((problem α).finalState s₀ states).idxOf p.1))) +
        reqs.length ≤
      2 * (problem α).scheduleCost s₀ reqs states +
        ∑ p ∈ orderedPairs m₀,
          tsPairPotential (ph p) (decide (s₀.idxOf p.2 < s₀.idxOf p.1)) := by
  induction hv using Problem.ValidSchedule.induction (P := problem α) generalizing m ph with
  | nil s₀ =>
    exact le_of_eq (by
      change 0 + (∑ p ∈ orderedPairs m₀,
          tsPairPotential (ph p) (decide (s₀.idxOf p.2 < s₀.idxOf p.1))) + 0 =
        2 * 0 + ∑ p ∈ orderedPairs m₀,
          tsPairPotential (ph p) (decide (s₀.idxOf p.2 < s₀.idxOf p.1))
      omega)
  | cons s₀ r rs s' ss hvalid _ ih =>
    let ph' : α × α → PairPhase := fun p => (ph p).step p.1 p.2 r
    have hrel' : ∀ p ∈ orderedPairs m₀, TimestampPairRel p.1 p.2 (timestampStep m r) (ph' p) :=
      fun p hp => (hrel p hp).step (ne_of_mem_orderedPairs hp) hm hinv r
    have hih := ih hvalid.2 (timestampStep m r) (isArrangement_timestampStep hm r)
      (hinv.step hm r) ph' hrel'
    have hstep_sum := sum_orderedPairs_pairStep_le hm₀ hs₀ hvalid.2 ph r
      (fun p => (ph p).tsCost p.1 p.2 r) tsPairPotential 2 fun p hp =>
        tsPairPotential_step_le (ne_of_mem_orderedPairs hp) hs₀ hvalid.2 (ph p) r
    rw [sum_orderedPairs_tsCost hm₀ hm ph hrel r] at hstep_sum
    have hcost_ts := stepCost_timestampStep hm r
    change stepCost m.list r (timestampStep m r).list +
        (timestamp0 α).costFrom (timestampStep m r) rs +
        (∑ p ∈ orderedPairs m₀,
          tsPairPotential ((ph' p).run p.1 p.2 rs)
            (decide (((problem α).finalState s' ss).idxOf p.2 <
              ((problem α).finalState s' ss).idxOf p.1))) +
        (rs.length + 1) ≤
      2 * (stepCost s₀ r s' + (problem α).scheduleCost s' rs ss) +
        ∑ p ∈ orderedPairs m₀,
          tsPairPotential (ph p) (decide (s₀.idxOf p.2 < s₀.idxOf p.1))
    dsimp only [ph'] at hih ⊢
    simp only [stepCost] at hcost_ts ⊢
    omega

/-- **Competitiveness inequality for `Timestamp(0)`** ([Albers1998]): for every valid offline
schedule `states` serving `reqs` from `s₀`, `Timestamp(0)` started from `m₀` satisfies
`cost_TS0 + |reqs| ≤ 2 * scheduleCost + 2 * inversions m₀ s₀`. -/
theorem timestamp0_cost_add_length_le [Fintype α] {m₀ s₀ : List α} (hm₀ : IsArrangement m₀)
    (hs₀ : IsArrangement s₀) {reqs : List α} {states : List (List α)}
    (hv : (problem α).ValidSchedule s₀ reqs states) :
    (timestamp0 α).cost m₀ reqs + reqs.length ≤
      2 * (problem α).scheduleCost s₀ reqs states + 2 * inversions m₀ s₀ := by
  have hrel : ∀ p ∈ orderedPairs m₀, TimestampPairRel p.1 p.2 ⟨m₀, []⟩ .xx :=
    fun p hp => TimestampPairRel.init (Finset.mem_filter.1 hp).2
  have hinv : TimestampInv (α := α) ⟨m₀, []⟩ :=
    fun k _ _ _ hv => by simp only [List.take_nil, List.count_nil] at hv; omega
  have h := timestamp0_costFrom_add_pot_le hm₀ hs₀ hv ⟨m₀, []⟩ hm₀ hinv (fun _ => .xx) hrel
  have hinit := sum_orderedPairs_init_pot m₀ s₀ (tsPairPotential .xx) rfl
  rw [(timestamp0 α).cost_eq_costFrom hm₀]
  change (timestamp0 α).costFrom ⟨m₀, []⟩ reqs + reqs.length ≤ _
  change _ = 2 * inversions m₀ s₀ at hinit
  omega

/-- `Timestamp(0)` is `(2, 0)`-competitive from a common initial arrangement ([Albers1998]). -/
theorem timestamp0_isCompetitive [Fintype α] : (timestamp0 α).IsCompetitive 2 0 := by
  intro s₀ hs₀ reqs states hv
  have h := timestamp0_cost_add_length_le hs₀ hs₀ hv
  rw [inversions_self] at h
  omega

/-- `Timestamp(0)` is `(2, n * (n - 1))`-competitive across arbitrary initial arrangements, where
`n = Fintype.card α`. -/
theorem timestamp0_isCompetitiveAnyInit [Fintype α] :
    (timestamp0 α).IsCompetitiveAnyInit 2 (Fintype.card α * (Fintype.card α - 1)) := by
  intro m₀ s₀ reqs states hm₀ hs₀ hv
  have h := timestamp0_cost_add_length_le hm₀ hs₀ hv
  have hI := two_mul_inversions_le m₀ s₀
  omega

end Cslib.DataStructure.ListUpdate
