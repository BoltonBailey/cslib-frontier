/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Dispatchability
import CslibFrontier.Algorithms.TemporalNetworks.MinimalDispatchability
import CslibFrontier.Foundations.Algebra.Order.WithTop
import Mathlib.Algebra.Order.Group.Int -- shake: keep (`IsOrderedAddMonoid ℤ`, by instance search)
import Mathlib.Data.Fin.VecNotation

/-!
# Dispatchability from a start time-point

[MuscettolaMorrisTsamardinos1998] defines dispatchability by a controller that first executes a
given start time-point. [Morris2016] has no start time-point: a run may begin with any time-point
that is enabled. This file compares the two.

## Main definitions

* `IsDispatchableFrom z D`: the network `D` is dispatchable by runs that begin with `z`.
* `startingAt z D`: the network `D` with an entry for every time-point `i ≠ z` which says that it
  does not come before `z`.

## Main results

* `isDispatchable_startingAt_iff`: a network is dispatchable from `z` exactly when it is
  dispatchable after these entries are added.
* `isDispatchable_iff_isDispatchableFrom`: so the two notions agree if there is already an entry
  `D i z ≤ 0` for every `i ≠ z`.

Without them the two can differ, even if the constraints follow from other entries. In the example
at the end, a network with two entries is dispatchable from its start, but not dispatchable. Every
equivalent dispatchable network has at least three entries (`ncard_removeDominated_le`). So
`MinimalDispatchability` gives the fewest entries for dispatchability in the sense of [Morris2016],
and not always for runs that begin with a given time-point.

This also concerns two claims of [MuscettolaMorrisTsamardinos1998], if its controller is taken
literally: that an edge is not needed only if it is dominated (Theorem 4, p. 447), and that the
filtered network has the fewest edges (p. 449). In the example, the edge from `1` to the start is
not dominated, but it excludes no run that begins with the start.

## Differences from the source

* The source's controller starts at time `0`. Here `z` may be put at any time.
* The source does not say which time windows its controller begins with. Here a time-point has no
  bounds until one of its neighbours is executed, as in [Morris2016].
* The source's controller keeps a time window for each time-point and updates those of the
  neighbours of an executed one. `IsDispatch` states what these windows allow.
* Times lie in any linearly ordered cancellative commutative monoid. The network need not be
  connected, and there may be infinitely many time-points; then no finite run is complete, and
  neither notion holds.

## References

* [Muscettola, Morris and Tsamardinos, *Reformulating Temporal Plans for Efficient
  Execution*][MuscettolaMorrisTsamardinos1998], Figure 3, p. 446.
* [Morris, *The Mathematics of Dispatchability Revisited*][Morris2016], Definition 8.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks

open Cslib.Algorithms.ShortestPaths Cslib.ForMathlib.WithTop

variable {V G : Type*} [LinearOrder G]

/-- `D` with the constraint that no time-point comes before `z`. -/
@[expose] def startingAt [Zero G] [DecidableEq V] (z : V) (D : V → V → WithTop G) :
    V → V → WithTop G :=
  fun i j => if i ≠ z ∧ j = z then min (D i j) 0 else D i j

/-- A network is *dispatchable from `z`* if every dispatch sequence that begins with `z` has a
completion that begins with `z`. The empty sequence is included, so there is a complete one. In
[MuscettolaMorrisTsamardinos1998] (Figure 3, p. 446), `z` is the start time-point. -/
@[expose] def IsDispatchableFrom [AddCommMonoid G] (z : V) (D : V → V → WithTop G) : Prop :=
  ∀ s l, (∀ x ∈ l.head?, x = z) → IsDispatch D s l → ∃ s' r, (∀ i ∈ l, s' i = s i) ∧
    IsExecution D s' (l ++ r) ∧ (∀ v, v ∈ l ++ r) ∧ ∀ x ∈ (l ++ r).head?, x = z

variable [AddCommMonoid G] [DecidableEq V] {z : V} {D : V → V → WithTop G} {s : V → G} {l : List V}

private theorem startingAt_neg_iff {i j : V} : startingAt z D i j < 0 ↔ D i j < 0 := by
  unfold startingAt; split_ifs <;> simp

private theorem startingAt_le (i j : V) : startingAt z D i j ≤ D i j := by
  unfold startingAt; split_ifs <;> simp

private theorem startingAt_of_ne {i j : V} (h : j ≠ z) : startingAt z D i j = D i j := by
  simp [startingAt, h]

private theorem isExecution_startingAt_iff [IsOrderedAddMonoid G] :
    IsExecution (startingAt z D) s (z :: l) ↔ IsExecution D s (z :: l) := by
  refine ⟨fun h => ⟨h.nodup, h.monotone, fun i hi j hj => (h.le_add i hi j hj).trans
      (add_le_add_right (startingAt_le i j) _), fun i hi j hij =>
        h.mem_of_neg i hi j (startingAt_neg_iff.mpr hij)⟩,
    fun h => ⟨h.nodup, h.monotone, fun i hi j hj => ?_, fun i hi j hij =>
        h.mem_of_neg i hi j (startingAt_neg_iff.mp hij)⟩⟩
  have := h.le_add i hi j hj
  unfold startingAt
  split_ifs with hij
  · obtain ⟨hi', rfl⟩ := hij
    rcases min_choice (D i j) 0 with e | e <;> rw [e]
    · exact this
    · simpa using (List.pairwise_cons.mp h.monotone).1 i ((List.mem_cons.mp hi).resolve_left hi')
  · exact this

private theorem isDispatch_startingAt_iff [IsOrderedAddMonoid G] :
    IsDispatch (startingAt z D) s (z :: l) ↔ IsDispatch D s (z :: l) := by
  have key : ∀ l' a, z :: l = l' ++ [a] → ((∀ x ∉ l', (∀ j, startingAt z D x j < 0 → j ∈ l') →
      ∀ i ∈ l', (s a : WithTop G) ≤ s i + startingAt z D i x) ↔
      ∀ x ∉ l', (∀ j, D x j < 0 → j ∈ l') → ∀ i ∈ l', (s a : WithTop G) ≤ s i + D i x) := by
    intro l' a h
    simp only [startingAt_neg_iff]
    refine forall₂_congr fun x hx => forall_congr' fun _ => forall₂_congr fun i hi => ?_
    rw [startingAt_of_ne]
    rintro rfl
    cases l' with
    | nil => simp at hi
    | cons b l' => exact hx (by simp [(List.cons.inj h).1])
  exact ⟨fun h => ⟨isExecution_startingAt_iff.mp h.toIsExecution, fun l' a e =>
      (key l' a e).mp (h.le_deadline l' a e)⟩,
    fun h => ⟨isExecution_startingAt_iff.mpr h.toIsExecution, fun l' a e =>
      (key l' a e).mpr (h.le_deadline l' a e)⟩⟩

omit [DecidableEq V] in
/-- Execution sequences may be put in another order that respects the times. -/
private theorem IsExecution.perm {l' : List V} (h : IsExecution D s l) (hp : l.Perm l')
    (hm : l'.Pairwise fun i j => s i ≤ s j) : IsExecution D s l' :=
  ⟨hp.nodup_iff.mp h.nodup, hm, fun i hi j hj =>
      h.le_add i (hp.mem_iff.mpr hi) j (hp.mem_iff.mpr hj),
    fun i hi j hij => hp.mem_iff.mp (h.mem_of_neg i (hp.mem_iff.mpr hi) j hij)⟩

omit [AddCommMonoid G] [DecidableEq V] [LinearOrder G] in
private theorem cons_of_head {l r : List V} (hr : ∀ v, v ∈ l ++ r)
    (h : ∀ x ∈ (l ++ r).head?, x = z) : ∃ m, l ++ r = z :: m := by
  cases e : l ++ r with
  | nil => simpa [e] using hr z
  | cons a m => exact ⟨m, by rw [h a (by simp [e])]⟩

section MoveFront

variable [IsOrderedCancelAddMonoid G] {E : V → V → WithTop G} {x : V} {m : List V}

omit [DecidableEq V] [IsOrderedCancelAddMonoid G] in
private theorem le_time (hs : IsExecution E s (x :: m)) : ∀ i ∈ x :: m, s x ≤ s i :=
  List.forall_mem_cons.mpr ⟨le_rfl, (List.pairwise_cons.mp hs.monotone).1⟩

omit [DecidableEq V] in
/-- While no time passes, no deadline is missed. -/
private theorem IsExecution.isDispatch_of_eq {t : G} (h : IsExecution E s l)
    (ht : ∀ i ∈ l, s i = t) : IsDispatch E s l := by
  refine ⟨h, fun l' a e y hy _ i hi => ?_⟩
  have hi' : i ∈ l := by simp [e, hi]
  have ha' : a ∈ l := by simp [e]
  by_cases hya : y = a
  · exact hya ▸ h.le_add i hi' a ha'
  · rw [ht a ha', ht i hi']
    refine le_add_of_nonneg_right (not_lt.mp fun hn => ?_)
    have := h.mem_of_neg i hi' y hn
    simp [e, hy, hya] at this

omit [IsOrderedCancelAddMonoid G] in
/-- In an execution sequence, `z` can be moved to the front. -/
private theorem IsExecution.moveFront [IsOrderedAddMonoid G] (hz : ∀ i, i ≠ z → E i z ≤ 0)
    (h : IsExecution E s l) (hzl : z ∈ l) : IsExecution E s (z :: l.erase z) :=
  h.perm (List.perm_cons_erase hzl) (List.pairwise_cons.mpr ⟨fun i hi => by
    by_cases hiz : i = z
    · rw [hiz]
    · simpa using (h.le_add i (List.mem_of_mem_erase hi) z hzl).trans
        (add_le_add_right (hz i hiz) _), h.monotone.sublist List.erase_sublist⟩)

/-- If `z` has been executed, it can be moved to the front. -/
private theorem isDispatch_moveFront (hz : ∀ i, i ≠ z → E i z ≤ 0)
    (hs : IsDispatch E s l) (hzl : z ∈ l) : IsDispatch E s (z :: l.erase z) := by
  have hex := hs.toIsExecution.moveFront hz hzl
  obtain ⟨k, b, rfl⟩ := List.eq_nil_or_concat' l |>.resolve_left (List.ne_nil_of_mem hzl)
  by_cases hk : z ∈ k
  · refine ⟨hex, fun l' a e' y hy hen i hi => ?_⟩
    rw [List.erase_append_left _ hk, ← List.cons_append] at e'
    obtain ⟨rfl, hab⟩ := List.append_inj' e' rfl
    obtain rfl : b = a := by simpa using hab
    have hpk := List.perm_cons_erase hk
    exact hs.le_deadline k b rfl y (fun h => hy (hpk.mem_iff.mp h))
      (fun j hj => hpk.mem_iff.mpr (hen j hj)) i (hpk.mem_iff.mpr hi)
  · obtain rfl : z = b := by simpa [hk] using hzl
    have hm := List.pairwise_append.mp hs.monotone
    refine hex.isDispatch_of_eq (t := s z) (List.forall_mem_cons.mpr ⟨rfl, fun i hi =>
      le_antisymm ?_ ((List.pairwise_cons.mp hex.monotone).1 i hi)⟩)
    rcases List.mem_append.mp (List.mem_of_mem_erase hi) with hi | hi
    · exact hm.2.2 i hi z (by simp)
    · rw [List.mem_singleton.mp hi]

/-- If `z` has not been executed, no time has passed, and `z` can be executed now. -/
private theorem isDispatch_concat (h0 : ∀ j, 0 ≤ E z j) (hz : ∀ i, i ≠ z → E i z ≤ 0)
    (hs : IsDispatch E s (x :: m)) (hzl : z ∉ x :: m) :
    IsDispatch E (Function.update s z (s x)) (x :: m ++ [z]) := by
  have hle := le_time hs.toIsExecution
  obtain ⟨k, b, e⟩ : ∃ k b, x :: m = k ++ [b] :=
    ⟨_, _, (List.dropLast_append_getLast (by simp)).symm⟩
  have hb : s b ≤ s x := by
    cases k with
    | nil => rw [(List.cons.inj e).1]
    | cons c k =>
      obtain rfl : x = c := (List.cons.inj e).1
      have hxz : x ≠ z := by rintro rfl; simp at hzl
      simpa using (hs.le_deadline _ b e z (fun h => hzl (e ▸ List.mem_append_left _ h))
        (fun j hj => absurd hj (h0 j).not_gt) x (by simp)).trans (add_le_add_right (hz x hxz) _)
  have hsame : ∀ i ∈ x :: m, s i = s x := fun i hi => by
    refine le_antisymm (le_trans ?_ hb) (hle i hi)
    have hm := hs.monotone
    rw [e] at hm hi
    rcases List.mem_append.mp hi with hi | hi
    · exact (List.pairwise_append.mp hm).2.2 i hi b (by simp)
    · rw [List.mem_singleton.mp hi]
  exact hs.toIsExecution.concat hzl (fun j hj => absurd hj (h0 j).not_gt)
    (fun i hi => (hsame i hi).le)
    (fun j hj => hsame j hj ▸ le_add_of_nonneg_right (h0 j))
    fun y hy _ i hi => hsame i hi ▸ le_add_of_nonneg_right
      (not_lt.mp fun h => hy (hs.mem_of_neg i hi y h))

end MoveFront

/-- **Dispatchability from a start time-point is dispatchability**, once no time-point may come
before the start. Runs may then begin with another time-point only at the time of the start, and
the start can be moved to the front. -/
theorem isDispatchable_startingAt_iff [IsOrderedCancelAddMonoid G] :
    IsDispatchable (startingAt z D) ↔ IsDispatchableFrom z D := by
  constructor
  · intro h s l hl hs
    cases l with
    | nil =>
      obtain ⟨t, r, -, he, hall⟩ := h s [] ⟨⟨by simp, by simp, by simp, by simp⟩, by simp⟩
      have hp := List.perm_cons_erase (hall z)
      exact ⟨t, z :: r.erase z, by simp, isExecution_startingAt_iff.mp
        (he.moveFront (fun i hi => by simp [startingAt, hi]) (hall z)),
        fun v => hp.mem_iff.mp (hall v), by simp⟩
    | cons a l =>
      obtain rfl : a = z := hl a (by simp)
      obtain ⟨s', r, hs', he, hall⟩ := h s _ (isDispatch_startingAt_iff.mpr hs)
      exact ⟨s', r, hs', isExecution_startingAt_iff.mp he, hall, by simp⟩
  · intro h
    -- there is a complete run, so nothing has to come before `z`
    obtain ⟨t, m₀, ht, hall₀⟩ : ∃ t m, IsExecution (startingAt z D) t (z :: m) ∧
        ∀ v, v ∈ z :: m := by
      obtain ⟨t, r, -, he, hall, hh⟩ := h (fun _ => 0) [] (by simp)
          ⟨⟨by simp, by simp, by simp, by simp⟩, by simp⟩
      obtain ⟨m, hm⟩ := cons_of_head hall hh
      exact ⟨t, m, isExecution_startingAt_iff.mpr (hm ▸ he), hm ▸ hall⟩
    have hz : ∀ i, i ≠ z → startingAt z D i z ≤ 0 := fun i hi => by simp [startingAt, hi]
    have h0 : ∀ j, 0 ≤ startingAt z D z j := fun j => by
      by_contra! hj
      have hmem := ht.mem_of_neg z (by simp) j hj
      refine (nonneg_of_coe_le_coe_add (ht.le_add z (by simp) j hmem) ?_).not_gt hj
      exact le_time ht j hmem
    have complete : ∀ {s l}, IsDispatch (startingAt z D) s (z :: l) → ∃ s' r,
        (∀ i ∈ z :: l, s' i = s i) ∧ IsExecution (startingAt z D) s' (z :: l ++ r) ∧
          ∀ v, v ∈ z :: l ++ r := fun {s l} hs => by
      obtain ⟨s', r, hs', he, hall, -⟩ := h s _ (by simp) (isDispatch_startingAt_iff.mp hs)
      exact ⟨s', r, hs', isExecution_startingAt_iff.mpr he, hall⟩
    intro s l hs
    rcases l with _ | ⟨x, m⟩
    · exact ⟨t, z :: m₀, by simp, ht, hall₀⟩
    have front : ∀ {s x m}, IsDispatch (startingAt z D) s (x :: m) → z ∈ x :: m → ∃ s' r,
        (∀ i ∈ x :: m, s' i = s i) ∧ IsExecution (startingAt z D) s' (x :: m ++ r) ∧
          ∀ v, v ∈ x :: m ++ r := fun {s x m} hs hzl => by
      obtain ⟨s', r, hs', he, hall⟩ := complete (isDispatch_moveFront hz hs hzl)
      have hp := List.perm_cons_erase hzl
      have hs'' : ∀ i ∈ x :: m, s' i = s i := fun i hi => hs' i (hp.mem_iff.mp hi)
      have hm := List.pairwise_append.mp he.monotone
      have hpr := (hp.append_right r).symm
      exact ⟨s', r, hs'', he.perm hpr (List.pairwise_append.mpr
        ⟨hs.monotone.imp_of_mem fun hi hj h => by rwa [hs'' _ hi, hs'' _ hj], hm.2.1,
          fun i hi => hm.2.2 i (hp.mem_iff.mp hi)⟩), fun v => hpr.mem_iff.mp (hall v)⟩
    by_cases hzl : z ∈ x :: m
    · exact front hs hzl
    · obtain ⟨s', r, hs', he, hall⟩ := front (isDispatch_concat h0 hz hs hzl) (by simp)
      refine ⟨s', z :: r, fun i hi => ?_, by simpa using he, by simpa using hall⟩
      rw [hs' i (List.mem_append_left _ hi), Function.update_of_ne (by rintro rfl; exact hzl hi)]

omit [DecidableEq V] in
/-- **The two notions agree** if every other time-point `i` has an entry `D i z ≤ 0`. It is not
enough that this follows from other entries. -/
theorem isDispatchable_iff_isDispatchableFrom [IsOrderedCancelAddMonoid G]
    (h : ∀ i, i ≠ z → D i z ≤ 0) : IsDispatchable D ↔ IsDispatchableFrom z D := by
  classical
  have : startingAt z D = D := funext₂ fun i j => by
    unfold startingAt
    split_ifs with hij
    · exact min_eq_left (hij.2 ▸ h i hij.1)
    · rfl
  rw [← isDispatchable_startingAt_iff, this]

/-! ### Example -/

/-- `2` comes at least 1 after the start `0`, and at most 1 after `1`. So `1` does not come before
`0`, but no entry says so. -/
private def implied : Fin 3 → Fin 3 → WithTop ℤ :=
  ![![⊤, ⊤, ⊤], ![⊤, ⊤, 1], ![(-1 : ℤ), ⊤, ⊤]]

/-- The closed matrix of `implied`. -/
private def impliedClosed : Fin 3 → Fin 3 → WithTop ℤ :=
  ![![⊤, ⊤, ⊤], ![0, ⊤, 1], ![(-1 : ℤ), ⊤, ⊤]]

private theorem close_implied : close implied [0, 1, 2] = .inr impliedClosed :=
  Sum.getRight?_eq_some_iff.mp (by decide +kernel)

private theorem startingAt_implied : startingAt 0 implied = removeDominated impliedClosed := by
  decide +kernel

/-- The two entries of `implied` are enough for runs that begin with `0`. -/
private example : IsDispatchableFrom 0 implied := by
  rw [← isDispatchable_startingAt_iff, startingAt_implied]
  exact isDispatchable_removeDominated (by decide) close_implied (by decide +kernel)

/-- They are not enough for all runs. There an equivalent network needs three, by
`ncard_removeDominated_le`. -/
private example : ¬ IsDispatchable implied ∧
    {e : Fin 3 × Fin 3 | removeDominated impliedClosed e.1 e.2 ≠ ⊤}.ncard = 3 := by
  refine ⟨fun h => ?_, ?_⟩
  · have := eq_removeDominated_of_isDispatchable (by decide) close_implied h
      (fun s => Iff.rfl) (i := 1) (j := 0) (by decide +kernel)
    exact absurd this (by decide +kernel)
  · rw [Set.ncard_eq_toFinset_card']
    decide +kernel

end Cslib.Algorithms.TemporalNetworks
