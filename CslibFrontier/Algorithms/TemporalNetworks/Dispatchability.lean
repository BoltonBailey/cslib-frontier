/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.SimpleTemporalNetwork
import CslibFrontier.Foundations.Algebra.Order.WithTop
import CslibFrontier.Foundations.Data.List.Finset
import Mathlib.Algebra.Order.Group.Int -- shake: keep (`IsOrderedAddMonoid ℤ`, by instance search)
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Dispatchability of simple temporal networks

A schedule of a simple temporal network can be built as time passes, without planning ahead, by
executing one time-point after another and checking only the entries between it and the
time-points already executed. A network is *dispatchable* if this never gets stuck. This file
proves the characterization of [Morris2016], Theorem 2: a network is dispatchable exactly when any
two time-points joined by a path are joined by a *vee-path*, a shortest path whose negative arcs
all come before its non-negative ones (`isDispatchable_iff_hasVeePaths`).

An entry `D i j < 0` says that `j` comes strictly before `i`. So a time-point is *enabled* once
the time-points at its negative entries have been executed (`IsExecution.mem_of_neg`). An executed
`i` gives every other `x` the deadline `s i + D i x`, and a dispatch sequence (`IsDispatch`) never
lets time pass the deadline of an enabled time-point. These checks do not see a constraint between
two executed time-points that comes from a path through one not yet executed. That is how a run
gets stuck: the time-point in between is left with no possible time.

## The proof

*Vee-paths are enough.* In a dispatch sequence, every shortest distance `d x y` from an executed
`x` bounds the time of `y`, or the current time if `y` has not been executed. This part is the
source's argument, by induction on `d x y` along a vee-path: its negative arcs stay among the
executed time-points, and a non-negative arc either is checked, or leads to a time-point that waits
for one closer to `x`. The source then completes the sequence with its Theorem 1; here, the enabled
time-point that can come earliest is executed next, until none is left.

*Vee-paths are needed.* Take `x` and `y` joined by a path but by no vee-path. Moving `x` along
negative arcs of shortest paths, and then taking `y` nearest to `x`, gives a set `H` of
time-points, one of them on every shortest path from `x` to `y`, that may be executed after both.
As in the source's Lemma 2, relaxing only the constraints out of `H` lets `y` come later than
`d x y` allows, and the times up to then are a dispatch sequence that has no completion. The choice
of `x`, `y` and `H` differs from the source's, for the reason given below.

## Differences from the source

* Times lie in any linearly ordered commutative group, so integer times are covered, rather than
  the reals. A group is needed: over the nonpositive integers, the single constraint
  `t 0 ≤ t 1 - 1` has vee-paths, but `t 0 = 0` leaves no time for `t 1`. The source perturbs
  weights by a sufficiently small amount; the least positive gap between finitely many path weights
  is small enough, so nothing has to be divided.
* The source assumes a consistent network. Both sides here fail for an inconsistent one: the empty
  sequence has no completion, and a time-point on a negative cycle has no shortest path to itself.
* A network is a distance matrix, which may have entries on the diagonal. Paths may repeat
  time-points.
* Theorem 2 lists four conditions; this file is about (i) and (iv). Condition (ii), for the
  stronger check that no time-point at all has missed its deadline, is not covered.
* Condition (iii) asks only for a *hook-path* (Definition 12): a shortest path that ends with a
  non-negative arc if its weight is non-negative, and starts with a negative arc otherwise. The
  source's proof goes from (ii) to (iv) through (iii). To get from (iii) to (iv) it contracts the
  cycles of zero-weight arcs, and says that (iii) is preserved (p. 250). With such a cycle it need
  not be, and (iii) need not imply the other conditions: an example at the end of this file
  satisfies it but is not dispatchable. The proof here goes from (i) to (iv) directly.

There is no claim about running time, or about making a network dispatchable. For networks with
uncertain durations, `Uncertainty.DispatchableForm` does the latter.

## Main definitions

* `Cslib.Algorithms.TemporalNetworks.IsExecution`: execution sequences.
* `Cslib.Algorithms.TemporalNetworks.IsDispatch`: dispatch sequences.
* `Cslib.Algorithms.TemporalNetworks.IsDispatchable`: every dispatch sequence can be completed.
* `Cslib.Algorithms.TemporalNetworks.HasVeePaths`: joined time-points are joined by a vee-path.

## Main results

* `Cslib.Algorithms.TemporalNetworks.isDispatchable_iff_hasVeePaths`: a network is dispatchable
  exactly when it has vee-paths.
* `Cslib.Algorithms.TemporalNetworks.hasVeePaths_of_merge`: a local criterion for vee-paths.
* `Cslib.Algorithms.TemporalNetworks.IsDispatchable.exists_isExecution_ge`: in a dispatchable
  network it does no harm to wait until the next deadline.

## References

* [Morris, *The Mathematics of Dispatchability Revisited*][Morris2016], Definitions 1-4, 6, 8, 10
  and 12, Lemma 2, Theorems 1 and 2.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks

/-- Sequences that can always take one more step, without changing the times so far, can be
completed. -/
theorem exists_complete_of_exists_concat {V G : Type*} [Finite V] {P : (V → G) → List V → Prop}
    (hnd : ∀ {s l}, P s l → l.Nodup)
    (hstep : ∀ {s l v}, P s l → v ∉ l → ∃ s' a, (∀ i ∈ l, s' i = s i) ∧ P s' (l ++ [a]))
    {s : V → G} {l : List V} (h : P s l) :
    ∃ s' r, (∀ i ∈ l, s' i = s i) ∧ P s' (l ++ r) ∧ ∀ v, v ∈ l ++ r := by
  have := Fintype.ofFinite V
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card V ≤ l.length + n := ⟨_, Nat.le_add_left _ _⟩
  induction n generalizing s l with
  | zero =>
    exact ⟨s, [], fun _ _ => rfl, by simpa using h, fun v => by
      simpa using (hnd h).mem_of_subset_of_card_le_length (fun _ _ => Finset.mem_univ _) hn
        (Finset.mem_univ v)⟩
  | succ n ih =>
    by_cases hall : ∀ v, v ∈ l
    · exact ⟨s, [], fun _ _ => rfl, by simpa using h, by simpa using hall⟩
    · push Not at hall
      obtain ⟨v, hv⟩ := hall
      obtain ⟨s₁, a, hs₁, h₁⟩ := hstep h hv
      obtain ⟨s', r, hs', hr, hmem⟩ := ih h₁ (by simp; omega)
      exact ⟨s', a :: r, fun i hi => (hs' i (by simp [hi])).trans (hs₁ i hi), by simpa using hr,
        by simpa using hmem⟩

open Cslib.Algorithms.ShortestPaths Cslib.ForMathlib.WithTop

variable {V G : Type*}

section Definitions

variable [AddCommMonoid G] [LinearOrder G]

/-- `l` is an execution sequence at the times `s` ([Morris2016], Definition 3): time does not run
backwards, the executed time-points meet the entries among them, and each comes after those it has
to wait for. Values of `s` outside `l` are ignored.

An entry `D i j < 0` puts `j` strictly before `i`, so `j` is earlier in the list as well. -/
structure IsExecution (D : V → V → WithTop G) (s : V → G) (l : List V) : Prop where
  /-- No time-point is executed twice. -/
  nodup : l.Nodup
  /-- Time does not run backwards. -/
  monotone : l.Pairwise fun i j => s i ≤ s j
  /-- The constraints among the executed time-points hold. -/
  le_add : ∀ i ∈ l, ∀ j ∈ l, (s j : WithTop G) ≤ s i + D i j
  /-- Whatever must come strictly before an executed time-point has been executed. -/
  mem_of_neg : ∀ i ∈ l, ∀ j, D i j < 0 → j ∈ l

/-- `l` is a dispatch sequence at the times `s` ([Morris2016], Definitions 4 and 6, "weakly
dispatching"): an execution sequence whose last time-point `a` was executed by the deadline
`s i + D i x` of every `x` that was enabled just before, from every `i` executed before.

Only the last step is checked, because the property passes to every prefix: a time-point enabled
earlier is still enabled or has been executed. -/
structure IsDispatch (D : V → V → WithTop G) (s : V → G) (l : List V) : Prop
    extends IsExecution D s l where
  /-- The last time-point `a` is executed by the deadline of every time-point enabled before it. -/
  le_deadline : ∀ l' a, l = l' ++ [a] → ∀ x ∉ l', (∀ j, D x j < 0 → j ∈ l') →
    ∀ i ∈ l', (s a : WithTop G) ≤ s i + D i x

/-- A network is dispatchable if every dispatch sequence is a prefix of an execution sequence of
all time-points ([Morris2016], Definition 8). -/
@[expose] def IsDispatchable (D : V → V → WithTop G) : Prop :=
  ∀ s l, IsDispatch D s l → ∃ s' r, (∀ i ∈ l, s' i = s i) ∧ IsExecution D s' (l ++ r) ∧
    ∀ v, v ∈ l ++ r

/-- Time-points joined by a path are joined by a vee-path ([Morris2016], Definition 10 and
Theorem 2 (iv)): a shortest path `p ++ q` with negative arcs in `p` and non-negative arcs in `q`.
Either part may be empty. -/
@[expose] def HasVeePaths (D : V → V → WithTop G) : Prop :=
  ∀ i j, (∃ p, (distanceGraph D).IsWalk (fun _ => True) i j p) →
    ∃ p q, (distanceGraph D).IsWalk (fun _ => True) i j (p ++ q) ∧
      (∀ a ∈ p, (distanceGraph D).weight a < 0) ∧ (∀ a ∈ q, 0 ≤ (distanceGraph D).weight a) ∧
      ∀ r, (distanceGraph D).IsWalk (fun _ => True) i j r →
        (distanceGraph D).walkWeight (p ++ q) ≤ (distanceGraph D).walkWeight r

end Definitions

/-! ### Steps, prefixes and waiting -/

section Steps

variable [AddCommMonoid G] [LinearOrder G] {D : V → V → WithTop G} {s : V → G} {l : List V}

/-- Executing `a` next, at a time `e` that meets all deadlines, turns an execution sequence into a
dispatch sequence. -/
theorem IsExecution.concat [DecidableEq V] [IsOrderedAddMonoid G] (h : IsExecution D s l) {a : V}
    (ha : a ∉ l) (hpred : ∀ j, D a j < 0 → j ∈ l) {e : G}
    (hnow : ∀ i ∈ l, s i ≤ e) (hout : ∀ j ∈ l, (s j : WithTop G) ≤ e + D a j)
    (hin : ∀ x ∉ l, (∀ j, D x j < 0 → j ∈ l) → ∀ i ∈ l, (e : WithTop G) ≤ s i + D i x) :
    IsDispatch D (Function.update s a e) (l ++ [a]) := by
  have hs : ∀ i ∈ l, Function.update s a e i = s i := fun i hi =>
    Function.update_of_ne (fun h : i = a => ha (h ▸ hi)) _ _
  have hse : Function.update s a e a = e := Function.update_self _ _ _
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact List.nodup_append.mpr ⟨h.nodup, List.nodup_singleton a,
      fun i hi j hj hij => ha (List.mem_singleton.mp hj ▸ hij ▸ hi)⟩
  · refine List.pairwise_append.mpr ⟨h.monotone.imp_of_mem fun hi hj hij => ?_,
      List.pairwise_singleton _ _, fun i hi j hj => ?_⟩
    · rwa [hs _ hi, hs _ hj]
    · rw [List.mem_singleton.mp hj, hs i hi, hse]
      exact hnow i hi
  · intro i hi j hj
    rcases List.mem_append.mp hi with hi | hi <;> rcases List.mem_append.mp hj with hj | hj
    · rw [hs i hi, hs j hj]
      exact h.le_add i hi j hj
    · rw [List.mem_singleton.mp hj, hs i hi, hse]
      exact hin a ha hpred i hi
    · rw [List.mem_singleton.mp hi, hs j hj, hse]
      exact hout j hj
    · rw [List.mem_singleton.mp hi, List.mem_singleton.mp hj]
      exact le_add_of_nonneg_right (not_lt.mp fun h => ha (hpred a h))
  · intro i hi j hij
    rcases List.mem_append.mp hi with hi | hi
    · exact List.mem_append_left _ (h.mem_of_neg i hi j hij)
    · exact List.mem_append_left _ (hpred j (List.mem_singleton.mp hi ▸ hij))
  · intro l' b hl x hx hen i hi
    obtain ⟨rfl, hb⟩ := List.append_inj' hl rfl
    obtain rfl : a = b := by simpa using hb
    rw [hs i hi, hse]
    exact hin x hx hen i hi

variable [IsOrderedCancelAddMonoid G]

/-- A dispatch sequence without its last time-point is a dispatch sequence. -/
theorem IsDispatch.of_concat {a : V} (h : IsDispatch D s (l ++ [a])) : IsDispatch D s l := by
  have hm := List.pairwise_append.mp h.monotone
  refine ⟨⟨(List.nodup_append.mp h.nodup).1, hm.1, fun i hi j hj =>
    h.le_add i (List.mem_append_left _ hi) j (List.mem_append_left _ hj), fun i hi j hij => ?_⟩, ?_⟩
  · refine (List.mem_append.mp (h.mem_of_neg i (List.mem_append_left _ hi) j hij)).resolve_right
      fun hj => ?_
    have := h.le_add i (List.mem_append_left _ hi) j (List.mem_append_right _ hj)
    exact (nonneg_of_coe_le_coe_add this (hm.2.2 i hi j hj)).not_gt hij
  · rintro l' b rfl x hx hen i hi
    by_cases hxb : x = b
    · subst hxb
      exact h.le_add i (by simp [hi]) x (by simp)
    · refine le_trans (by exact_mod_cast hm.2.2 b (by simp) a (by simp)) (h.le_deadline _ a rfl x
        (by simp [hx, hxb]) (fun j hj => List.mem_append_left _ (hen j hj)) i (by simp [hi]))

/-- In a dispatchable network it does no harm to wait: a dispatch sequence can be completed from any
time `t` on that is not past the deadline of an enabled time-point. -/
theorem IsDispatchable.exists_isExecution_ge (hD : IsDispatchable D) (h : IsDispatch D s l) {t : G}
    (ht : ∀ x ∉ l, (∀ j, D x j < 0 → j ∈ l) → ∀ i ∈ l, (t : WithTop G) ≤ s i + D i x) :
    ∃ s' r, (∀ i ∈ l, s' i = s i) ∧ IsExecution D s' (l ++ r) ∧ (∀ v, v ∈ l ++ r) ∧
      ∀ v ∈ r, t ≤ s' v := by
  classical
  obtain ⟨s', r, hs', he, hall⟩ := hD s l h
  cases r with
  | nil => exact ⟨s', [], hs', he, hall, by simp⟩
  | cons j r =>
  have hm := List.pairwise_append.mp he.monotone
  have hfirst : ∀ v ∈ j :: r, s' j ≤ s' v := by
    simpa using (List.pairwise_cons.mp hm.2.1).1
  by_cases hj : t ≤ s' j
  · exact ⟨s', _, hs', he, hall, fun v hv => hj.trans (hfirst v hv)⟩
  have hjl : j ∉ l := fun hl => (List.nodup_append.mp he.nodup).2.2 j hl j (by simp) rfl
  have hle : ∀ i k, (s' k : WithTop G) ≤ s' i + D i k := fun i k =>
    he.le_add i (hall i) k (hall k)
  have h₁ := h.toIsExecution.concat hjl (fun p hp => (List.mem_append.mp (hall p)).resolve_right
      fun hpr => (nonneg_of_coe_le_coe_add (hle j p) (hfirst p hpr)).not_gt hp)
    (fun i hi => hs' i hi ▸ (hm.2.2 i hi j (by simp)).trans (not_le.mp hj).le)
    (fun i hi => hs' i hi ▸ (hle j i).trans
      (add_le_add_left (by exact_mod_cast (not_le.mp hj).le) _)) ht
  obtain ⟨s₂, r₂, hs₂, he₂, hall₂⟩ := hD _ _ h₁
  have hj₂ : s₂ j = t := by rw [hs₂ j (by simp), Function.update_self]
  refine ⟨s₂, j :: r₂, fun i hi => ?_, by simpa using he₂, by simpa using hall₂, ?_⟩
  · rw [hs₂ i (by simp [hi]), Function.update_of_ne (fun e : i = j => hjl (e ▸ hi))]
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hj₂.ge
    · exact hj₂ ▸ (List.pairwise_append.mp he₂.monotone).2.2 j (by simp) v hv

end Steps

variable [AddCommGroup G] [LinearOrder G]

/-! ### Shortest distances -/

/-- `d` holds the shortest distances of `D`, with `0` on the diagonal. -/
private structure IsDist (D d : V → V → WithTop G) : Prop where
  self : ∀ i, d i i = 0
  le : ∀ i j, d i j ≤ D i j
  tri : ∀ i j k, d i j ≤ d i k + d k j
  walk : ∀ i j (w : G), d i j = w → ∃ p, (distanceGraph D).IsWalk (fun _ => True) i j p ∧
    (distanceGraph D).walkWeight p = w

/-- `x` and `y` are joined by a vee-path of weight `d x y`. -/
private def Vee (D d : V → V → WithTop G) (x y : V) : Prop :=
  ∃ p q, (distanceGraph D).IsWalk (fun _ => True) x y (p ++ q) ∧
    (∀ a ∈ p, (distanceGraph D).weight a < 0) ∧ (∀ a ∈ q, 0 ≤ (distanceGraph D).weight a) ∧
    ((distanceGraph D).walkWeight (p ++ q) : WithTop G) = d x y

private theorem IsDist.le_walkWeight [IsOrderedAddMonoid G] {D d : V → V → WithTop G}
    (hd : IsDist D d) {y : V} : ∀ {x : V} {p}, (distanceGraph D).IsWalk (fun _ => True) x y p →
      d x y ≤ ((distanceGraph D).walkWeight p : G)
  | _, [], h => by
    obtain rfl : _ = y := h
    simp [hd.self]
  | _, a :: p, ⟨h, _, hp⟩ => by
    subst h
    rw [ArcGraph.walkWeight_cons, WithTop.coe_add, coe_distanceGraph_weight]
    exact (hd.tri _ _ _).trans (add_le_add (hd.le _ _) (hd.le_walkWeight hp))

private theorem exists_isDist [IsOrderedAddMonoid G] [Finite V] {D : V → V → WithTop G}
    {s : V → G} (hs : ∀ i j, (s j : WithTop G) ≤ s i + D i j) : ∃ d, IsDist D d := by
  classical
  have := Fintype.ofFinite V
  have hks : ∀ v : V, v ∈ Finset.univ.toList := by simp
  obtain ⟨D', h⟩ := (exists_isFeasiblePotential_iff_close_eq_inr hks).mp
    ⟨s, isFeasiblePotential_distanceGraph_iff.mpr hs⟩
  have diag : ∀ i, 0 ≤ D' i i := fun i => by
    cases hw : D' i i with
    | top => exact le_top
    | coe w =>
      obtain ⟨p, hp, rfl⟩ := exists_isWalk_walkWeight_eq_of_close_eq_inr h hw
      exact_mod_cast (isFeasiblePotential_distanceGraph_iff.mpr hs).walkWeight_nonneg hp
  have tri : ∀ i j k, D' i j ≤ D' i k + D' k j :=
    fun i j k => le_add_of_close_eq_inr h (hks k) i j
  refine ⟨fun i j => if i = j then 0 else D' i j, by simp, fun i j => ?_, fun i j k => ?_,
    fun i j w hw => ?_⟩
  · split_ifs with e
    · exact e ▸ (diag i).trans (le_of_close_eq_inr h i i)
    · exact le_of_close_eq_inr h i j
  · by_cases hik : i = k
    · simp [hik]
    by_cases hkj : k = j
    · simp [hkj]
    simp only [hik, hkj, ite_false]
    split_ifs with e
    · exact e ▸ (diag i).trans (tri i i k)
    · exact tri i j k
  · split_ifs at hw with e
    · refine ⟨[], e, ?_⟩
      simpa using WithTop.coe_injective hw
    · exact exists_isWalk_walkWeight_eq_of_close_eq_inr h hw

/-! ### Vee-paths are enough -/

section Sufficient

variable [IsOrderedAddMonoid G] {D d : V → V → WithTop G}

/-- The negative part of a vee-path stays among the executed time-points. -/
private theorem exists_mem_of_neg {s : V → G} {l : List V} (h : IsExecution D s l) {y : V} {q} :
    ∀ {p} {u : V}, u ∈ l → (distanceGraph D).IsWalk (fun _ => True) u y (p ++ q) →
      (∀ a ∈ p, (distanceGraph D).weight a < 0) →
      ∃ z ∈ l, (distanceGraph D).IsWalk (fun _ => True) u z p ∧
        (distanceGraph D).IsWalk (fun _ => True) z y q ∧
        s z ≤ s u + (distanceGraph D).walkWeight p
  | [], u, hu, hw, _ => ⟨u, hu, rfl, hw, by simp⟩
  | a :: p, _, hu, ⟨rfl, _, hw⟩, hp => by
    have ha : D a.val.1 a.val.2 < 0 := by
      rw [← coe_distanceGraph_weight D a]
      exact_mod_cast hp a List.mem_cons_self
    have hm := h.mem_of_neg _ hu _ ha
    obtain ⟨z, hz, huz, hzw, hle⟩ := exists_mem_of_neg h hm hw fun b hb => hp b (.tail _ hb)
    refine ⟨z, hz, ⟨rfl, trivial, huz⟩, hzw, hle.trans ?_⟩
    have : (s a.val.2 : WithTop G) ≤ s a.val.1 + D a.val.1 a.val.2 := h.le_add _ hu _ hm
    rw [← coe_distanceGraph_weight D a] at this
    rw [ArcGraph.walkWeight_cons, ← add_assoc]
    exact add_le_add_left (by exact_mod_cast this) _

open Classical in
/-- The time of an executed time-point, and the current time `s a` for the others. -/
private noncomputable def timeOrNow (s : V → G) (l : List V) (a y : V) : G :=
  if y ∈ l then s y else s a

omit [IsOrderedAddMonoid G] in
private theorem timeOrNow_le {s : V → G} {l' : List V} {a : V} (h : IsExecution D s (l' ++ [a]))
    (y : V) : timeOrNow s (l' ++ [a]) a y ≤ s a := by
  unfold timeOrNow
  split_ifs with hy
  · rcases List.mem_append.mp hy with hy | hy
    · exact (List.pairwise_append.mp h.monotone).2.2 y hy a (by simp)
    · rw [List.mem_singleton.mp hy]
  · exact le_rfl

/-- The non-negative part of a vee-path, given the bound at closer time-points. -/
private theorem timeOrNow_le_of_nonneg (hd : IsDist D d) {s : V → G} {l' : List V} {a x y : V}
    (h : IsDispatch D s (l' ++ [a]))
    (ih : ∀ v, d x v < d x y → ((timeOrNow s (l' ++ [a]) a v : G) : WithTop G) ≤ s x + d x v) :
    ∀ {q} {z : V} {c : G}, z ∈ l' ++ [a] → d x z ≤ c → s z ≤ s x + c →
      (distanceGraph D).IsWalk (fun _ => True) z y q →
      (∀ b ∈ q, 0 ≤ (distanceGraph D).weight b) →
      ((c + (distanceGraph D).walkWeight q : G) : WithTop G) = d x y →
      ((timeOrNow s (l' ++ [a]) a y : G) : WithTop G) ≤ s x + d x y
  | [], z, c, hz, _, hs, hw, _, hc => by
    obtain rfl : z = y := hw
    rw [← hc]
    simpa [timeOrNow, hz] using (by exact_mod_cast hs : (s z : WithTop G) ≤ s x + c)
  | b :: q, _, c, hz, hdz, hs, ⟨rfl, _, hw⟩, hq, hc => by
    have hb := coe_distanceGraph_weight D b
    set e := (distanceGraph D).weight b
    have he : 0 ≤ e := hq b List.mem_cons_self
    have hq' : ∀ b ∈ q, 0 ≤ (distanceGraph D).weight b := fun b hb => hq b (.tail _ hb)
    have hdw : d x b.val.2 ≤ ((c + e : G) : WithTop G) := by
      rw [WithTop.coe_add, hb]
      exact (hd.tri _ _ _).trans (add_le_add hdz (hd.le _ _))
    rw [ArcGraph.walkWeight_cons, ← add_assoc] at hc
    by_cases hmem : b.val.2 ∈ l' ++ [a]
    · refine timeOrNow_le_of_nonneg hd h ih hmem hdw ?_ hw hq' hc
      have : (s b.val.2 : WithTop G) ≤ s b.val.1 + D b.val.1 b.val.2 := h.le_add _ hz _ hmem
      rw [← hb] at this
      have : s b.val.2 ≤ s b.val.1 + e := by exact_mod_cast this
      rw [← add_assoc]
      exact this.trans (add_le_add_left hs e)
    · have hrest : 0 ≤ (distanceGraph D).walkWeight q :=
        List.sum_nonneg (by simpa using fun a ha hb => hq' ⟨a, ha⟩ hb)
      suffices hnow : s a ≤ s x + (c + e) by
        rw [← hc]
        have := (timeOrNow_le h.toIsExecution y).trans
          (hnow.trans (add_le_add_right (le_add_of_nonneg_right hrest) (s x)))
        exact_mod_cast this
      rcases List.mem_append.mp hz with hz | hz
      swap
      · rw [← List.mem_singleton.mp hz]
        exact hs.trans (add_le_add_right (le_add_of_nonneg_right he) _)
      by_cases hen : ∀ j, D b.val.2 j < 0 → j ∈ l'
      · have : (s a : WithTop G) ≤ s b.val.1 + D b.val.1 b.val.2 :=
          h.le_deadline l' a rfl _ (fun hm => hmem (List.mem_append_left _ hm)) hen _ hz
        rw [← hb] at this
        have : s a ≤ s b.val.1 + e := by exact_mod_cast this
        rw [← add_assoc]
        exact this.trans (add_le_add_left hs e)
      · push Not at hen
        obtain ⟨v, hv, hvl⟩ := hen
        have hnow : timeOrNow s (l' ++ [a]) a v = s a := by
          unfold timeOrNow
          split_ifs with hm
          · rw [List.mem_singleton.mp ((List.mem_append.mp hm).resolve_left hvl)]
          · rfl
        have hlt : d x v < ((c + e : G) : WithTop G) := by
          obtain ⟨w, hw⟩ := WithTop.ne_top_iff_exists.mp (hv.trans_le le_top).ne
          refine ((hd.tri x v b.val.2).trans (add_le_add hdw (hd.le _ _))).trans_lt ?_
          rw [← hw] at hv ⊢
          exact_mod_cast add_lt_of_neg_right _ (by exact_mod_cast hv)
        have hle : ((c + e : G) : WithTop G) ≤ d x y := by
          rw [← hc]
          exact_mod_cast le_add_of_nonneg_right hrest
        have := (ih v (hlt.trans_le hle)).trans (add_le_add_right hlt.le _)
        rw [hnow] at this
        exact_mod_cast this

/-- In a dispatch sequence, every shortest distance from an executed time-point holds: against the
executed ones, and against the current time for the others. -/
private theorem timeOrNow_le_add [Finite V] (hd : IsDist D d)
    (hv : ∀ i j, d i j ≠ ⊤ → Vee D d i j)
    {s : V → G} {l' : List V} {a x : V} (h : IsDispatch D s (l' ++ [a])) (hx : x ∈ l' ++ [a])
    (y : V) : ((timeOrNow s (l' ++ [a]) a y : G) : WithTop G) ≤ s x + d x y := by
  have wf : WellFounded fun v w => d x v < d x w :=
    @Finite.wellFounded_of_trans_of_irrefl _ _ _ ⟨fun _ _ _ => lt_trans⟩ ⟨fun _ => lt_irrefl _⟩
  induction y using wf.induction with
  | _ y ih =>
  by_cases htop : d x y = ⊤
  · simp [htop]
  obtain ⟨p, q, hw, hp, hq, hpq⟩ := hv x y htop
  obtain ⟨z, hz, hxz, hzw, hle⟩ := exists_mem_of_neg h.toIsExecution hx hw hp
  exact timeOrNow_le_of_nonneg hd h ih hz (hd.le_walkWeight hxz) hle hzw hq
    (by rw [← ArcGraph.walkWeight_append]; exact hpq)

/-- The earliest time from `now` on that meets the entries `E` towards the times `t` on `l`. -/
private theorem exists_earliest (now : G) (t : V → G) (E : V → WithTop G) : ∀ l : List V,
    ∃ e : G, now ≤ e ∧ (∀ j ∈ l, (t j : WithTop G) ≤ e + E j) ∧
      ∀ b : WithTop G, now ≤ b → (∀ j ∈ l, (t j : WithTop G) ≤ b + E j) → e ≤ b
  | [] => ⟨now, le_rfl, by simp, fun _ h _ => h⟩
  | j :: l => by
    obtain ⟨e, hnow, he, hleast⟩ := exists_earliest now t E l
    cases hj : E j with
    | top =>
      refine ⟨e, hnow, ?_, fun b hb hl => hleast b hb fun i hi => hl i (.tail _ hi)⟩
      simpa [hj] using he
    | coe w =>
      refine ⟨max e (t j - w), hnow.trans (le_max_left _ _), ?_, fun b hb hl => ?_⟩
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · rw [hj]
          exact_mod_cast sub_le_iff_le_add.mp (le_max_right e (t i - w))
        · exact (he i hi).trans (add_le_add_left (by exact_mod_cast le_max_left _ _) _)
      · rw [WithTop.coe_max]
        refine max_le (hleast b hb fun i hi => hl i (.tail _ hi)) ?_
        have := hl j List.mem_cons_self
        rw [hj] at this
        cases b with
        | top => exact le_top
        | coe b => exact_mod_cast sub_le_iff_le_add.mpr (by exact_mod_cast this)

/-- With vee-paths, a dispatch sequence that is not complete can go on. -/
private theorem exists_concat [Finite V] (hd : IsDist D d) (hv : ∀ i j, d i j ≠ ⊤ → Vee D d i j)
    {π : V → G} (hπ : ∀ i j, (π j : WithTop G) ≤ π i + D i j) {s : V → G} {l : List V}
    (h : IsDispatch D s l) {v : V} (hvl : v ∉ l) :
    ∃ s' a, (∀ i ∈ l, s' i = s i) ∧ IsDispatch D s' (l ++ [a]) := by
  classical
  have hready : {x | x ∉ l ∧ ∀ j, D x j < 0 → j ∈ l}.Nonempty := by
    obtain ⟨x, hx, hmin⟩ := Set.exists_min_image {x | x ∉ l} π (Set.toFinite _) ⟨v, hvl⟩
    refine ⟨x, hx, fun j hj => by_contra fun hjl => ?_⟩
    have := hπ x j
    obtain ⟨w, hw⟩ := WithTop.ne_top_iff_exists.mp (hj.trans_le le_top).ne
    rw [← hw] at this hj
    have h₁ : π j ≤ π x + w := by exact_mod_cast this
    exact absurd (hmin j hjl) (not_le.mpr (h₁.trans_lt
      (add_lt_of_neg_right _ (by exact_mod_cast hj))))
  have hup : ∀ {a : V} {e : G}, a ∉ l → ∀ i ∈ l, Function.update s a e i = s i :=
    fun {a} _ ha i hi => Function.update_of_ne (fun h : i = a => ha (h ▸ hi)) _ _
  rcases List.eq_nil_or_concat' l with rfl | ⟨l', b, rfl⟩
  · obtain ⟨a, ha, hen⟩ := hready
    exact ⟨_, a, hup ha, h.concat ha hen (e := 0) (by simp) (by simp) (by simp)⟩
  · have key := fun x hx y => timeOrNow_le_add hd hv h (x := x) hx y
    choose e hnow hout hleast using fun x => exists_earliest (s b) s (D x) (l' ++ [b])
    obtain ⟨a, ⟨ha, hen⟩, hmin⟩ := Set.exists_min_image _ e (Set.toFinite _) hready
    refine ⟨_, a, hup ha, h.concat ha hen (e := e a) (fun i hi => ?_) (hout a) ?_⟩
    · refine le_trans ?_ (hnow a)
      simpa [timeOrNow, hi] using timeOrNow_le h.toIsExecution i
    · intro x hx hxen i hi
      refine le_trans (by exact_mod_cast hmin x ⟨hx, hxen⟩) (hleast x _ ?_ fun j hj => ?_)
      · have := key i hi x
        rw [timeOrNow, ite_eq_right hx] at this
        exact this.trans (add_le_add_right (hd.le i x) _)
      · have := key i hi j
        rw [timeOrNow, ite_eq_left hj] at this
        rw [add_assoc]
        exact this.trans (add_le_add_right
          ((hd.tri i j x).trans (add_le_add (hd.le _ _) (hd.le _ _))) _)

end Sufficient

/-! ### Vee-paths are needed -/

section Necessary

variable [IsOrderedAddMonoid G] {D d : V → V → WithTop G}

omit [IsOrderedAddMonoid G] in
private theorem vee_cons {x x' y : V} (hneg : D x x' < 0)
    (hv : Vee D d x' y) (h : D x x' + d x' y = d x y) : Vee D d x y := by
  obtain ⟨p, q, hw, hp, hq, hpq⟩ := hv
  let a : {e : V × V // D e.1 e.2 ≠ ⊤} := ⟨(x, x'), (hneg.trans_le le_top).ne⟩
  have ha := coe_distanceGraph_weight D a
  refine ⟨a :: p, q, ⟨rfl, trivial, hw⟩, ?_, hq, ?_⟩
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact_mod_cast ha.trans_lt hneg
    · exact hp b hb
  · rw [List.cons_append, ArcGraph.walkWeight_cons, WithTop.coe_add, ha, hpq, ← h]

omit [IsOrderedAddMonoid G] in
private theorem vee_concat {x z y : V} (htop : D z y ≠ ⊤)
    (hnonneg : 0 ≤ D z y) (hv : Vee D d x z) (h : d x z + D z y = d x y) : Vee D d x y := by
  obtain ⟨p, q, hw, hp, hq, hpq⟩ := hv
  let a : {e : V × V // D e.1 e.2 ≠ ⊤} := ⟨(z, y), htop⟩
  have ha := coe_distanceGraph_weight D a
  refine ⟨p, q ++ [a], ?_, hp, ?_, ?_⟩
  · rw [← List.append_assoc]
    exact hw.append ⟨rfl, trivial, rfl⟩
  · intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact hq b hb
    · rw [List.mem_singleton.mp hb]
      exact_mod_cast hnonneg.trans_eq ha.symm
  · rw [← List.append_assoc, ArcGraph.walkWeight_append, WithTop.coe_add, hpq, ← h]
    simp [ha, a]

/-- A tight arc `i → j` on the way from `x`, leaving a time-point outside `H`. -/
private def Tight (D d : V → V → WithTop G) (H : Set V) (x i j : V) : Prop :=
  i ∉ H ∧ D i j ≠ ⊤ ∧ d x i + D i j = d x j

/-- What blocks a pair `x`, `y` with no vee-path: every shortest path from `x` to `y` leaves some
time-point of `H`, and those are due no earlier than `x` and strictly later than `y`. -/
private structure Blocks (D d : V → V → WithTop G) (H : Set V) (x y : V) : Prop where
  ne_top : d x y ≠ ⊤
  not_vee : ¬ Vee D d x y
  notMem : x ∉ H
  finite : ∀ h ∈ H, d x h ≠ ⊤
  nonneg : ∀ h ∈ H, 0 ≤ d x h
  lt : ∀ h ∈ H, d x y < d x h
  not_reach : ¬ Relation.ReflTransGen (Tight D d H x) x y

/-- No shortest path from `x` to `y` starts with a negative arc. -/
private def NoNegStart (D d : V → V → WithTop G) (x y : V) : Prop :=
  ∀ x', D x x' < 0 → D x x' + d x' y ≠ d x y

omit [LinearOrder G] [IsOrderedAddMonoid G] in
private theorem ne_top_of_add_eq {a b c : WithTop G} (h : a + b = c) (hc : c ≠ ⊤) :
    a ≠ ⊤ ∧ b ≠ ⊤ :=
  WithTop.add_ne_top.mp (h ▸ hc)

/-- The time-points just after `x` on shortest paths to `y`, by a non-negative arc. -/
private def afterStart (D d : V → V → WithTop G) (x y : V) : Set V :=
  {z | z ≠ x ∧ 0 ≤ D x z ∧ D x z + d z y = d x y}

/-- The time-points just before `y`, or before one that ties with `y`, by a negative arc of a
shortest path from `x`. -/
private def beforeEnd (D d : V → V → WithTop G) (x y : V) : Set V :=
  {z | ∃ b, (d x b = d x y ∧ ¬ Vee D d x b ∧ NoNegStart D d x b) ∧ D z b < 0 ∧
    d x z + D z b = d x y}

/-- A pair at negative distance is blocked by the time-points just after `x`. -/
private theorem IsDist.blocks_of_neg (hd : IsDist D d) {x y : V} (htop : d x y ≠ ⊤)
    (hvee : ¬ Vee D d x y) (hstart : NoNegStart D d x y) (hneg : d x y < 0) :
    Blocks D d (afterStart D d x y) x y := by
  have hnonneg : ∀ h ∈ afterStart D d x y, 0 ≤ d x h := by
    rintro z ⟨-, h0, hz⟩
    refine h0.trans (WithTop.le_of_add_le_add_right (ne_top_of_add_eq hz htop).2 ?_)
    exact hz.trans_le (hd.tri x y z)
  refine ⟨htop, hvee, fun h => h.1 rfl, ?_, hnonneg, fun h hh => hneg.trans_le (hnonneg h hh), ?_⟩
  · rintro z ⟨-, -, hz⟩
    exact ne_top_of_le_ne_top (ne_top_of_add_eq hz htop).1 (hd.le x z)
  · intro hreach
    have tight : ∀ v, Relation.ReflTransGen (Tight D d (afterStart D d x y) x) v y →
        d x v + d v y ≤ d x y := by
      intro v hvy
      induction hvy using Relation.ReflTransGen.head_induction_on with
      | refl => simp [hd.self]
      | head hvz _ ih =>
        rw [← hvz.2.2, add_assoc] at ih
        exact (add_le_add_right ((hd.tri _ _ _).trans (add_le_add_left (hd.le _ _) _)) _).trans ih
    suffices ∀ v, Relation.ReflTransGen (Tight D d (afterStart D d x y) x) v y →
        ¬ (v = x ∨ (v ≠ x ∧ 0 ≤ D x v ∧ D x v + d v y = d x y)) from this x hreach (.inl rfl)
    intro v hvy
    induction hvy using Relation.ReflTransGen.head_induction_on with
    | refl =>
      rintro (rfl | hy)
      · exact hneg.ne (hd.self _)
      · rw [hd.self, add_zero] at hy
        exact absurd (hy.2.1.trans_eq hy.2.2) (not_le.mpr hneg)
    | @head v z hvz hzy ih =>
      rintro (rfl | hvH)
      · refine ih (or_iff_not_imp_left.mpr fun hzx => ⟨hzx, ?_⟩)
        have hvz' := hvz.2.2
        rw [hd.self, zero_add] at hvz'
        have heq : D v z + d z y = d v y :=
          le_antisymm (hvz' ▸ tight z hzy) ((hd.tri v y z).trans (add_le_add_left (hd.le _ _) _))
        exact ⟨not_lt.mp fun hlt => hstart z hlt heq, heq⟩
      · exact hvz.1 hvH

/-- A pair at non-negative distance is blocked by the time-points just before `y`, or before
the time-points that tie with `y`. -/
private theorem IsDist.blocks_of_nonneg (hd : IsDist D d) {x y : V} (htop : d x y ≠ ⊤)
    (hvee : ¬ Vee D d x y) (hstart : NoNegStart D d x y) (hnonneg : 0 ≤ d x y)
    (hmin : ∀ b, d x b ≠ ⊤ → ¬ Vee D d x b → NoNegStart D d x b → d x y ≤ d x b) :
    Blocks D d (beforeEnd D d x y) x y := by
  have hlt : ∀ h ∈ beforeEnd D d x y, d x y < d x h := by
    rintro z ⟨b, -, hneg, hz⟩
    obtain ⟨h₁, h₂⟩ := ne_top_of_add_eq hz htop
    obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp h₁
    obtain ⟨w, hw⟩ := WithTop.ne_top_iff_exists.mp h₂
    rw [← hz, ← hu, ← hw]
    rw [← hw] at hneg
    exact_mod_cast add_lt_of_neg_right u (by exact_mod_cast hneg)
  refine ⟨htop, hvee, fun hx => ?_, ?_, fun h hh => hnonneg.trans (hlt h hh).le, hlt, ?_⟩
  · exact absurd (hd.self x ▸ hlt x hx) (not_lt.mpr hnonneg)
  · rintro z ⟨b, -, -, hz⟩
    exact (ne_top_of_add_eq hz htop).1
  · intro hreach
    suffices ∀ v, Relation.ReflTransGen (Tight D d (beforeEnd D d x y) x) x v →
        ¬ (d x v = d x y ∧ ¬ Vee D d x v ∧ NoNegStart D d x v) from
      this y hreach ⟨rfl, hvee, hstart⟩
    intro v hv
    induction hv with
    | refl => exact fun h => h.2.1 ⟨[], [], rfl, by simp, by simp, by simp [hd.self]⟩
    | @tail z b _ hzb ih =>
      rintro ⟨hb, hbvee, hbstart⟩
      obtain ⟨hzH, hzt, hz⟩ := hzb
      have h0 : 0 ≤ D z b := not_lt.mp fun hlt => hzH ⟨b, ⟨hb, hbvee, hbstart⟩, hlt, hz.trans hb⟩
      have hztop := (ne_top_of_add_eq (hz.trans hb) htop).1
      have hzvee : ¬ Vee D d x z := fun h => hbvee (vee_concat hzt h0 h hz)
      have hzstart : NoNegStart D d x z := fun x' hx' heq => hbstart x' hx' (le_antisymm
        (by
          rw [← hz, ← heq, add_assoc]
          exact add_le_add_right ((hd.tri _ _ _).trans (add_le_add_right (hd.le _ _) _)) _)
        ((hd.tri x b x').trans (add_le_add_left (hd.le _ _) _)))
      exact ih ⟨le_antisymm ((le_add_of_nonneg_right h0).trans_eq (hz.trans hb))
        (hmin z hztop hzvee hzstart), hzvee, hzstart⟩

private theorem IsDist.exists_blocks [Finite V] (hd : IsDist D d) {π : V → G}
    (hπ : ∀ i j, (π j : WithTop G) ≤ π i + D i j) {x₀ y₀ : V} (htop : d x₀ y₀ ≠ ⊤)
    (hvee : ¬ Vee D d x₀ y₀) : ∃ H x y, Blocks D d H x y := by
  obtain ⟨x, ⟨hx, hxv⟩, hxmin⟩ := Set.exists_min_image {x | d x y₀ ≠ ⊤ ∧ ¬ Vee D d x y₀} π
    (Set.toFinite _) ⟨x₀, htop, hvee⟩
  have hstart : NoNegStart D d x y₀ := fun x' hx' heq => by
    have h₁ := hxmin x' ⟨(ne_top_of_add_eq heq hx).2, fun h => hxv (vee_cons hx' h heq)⟩
    have h₂ := hπ x x'
    obtain ⟨w, hw⟩ := WithTop.ne_top_iff_exists.mp (hx'.trans_le le_top).ne
    rw [← hw] at h₂ hx'
    have h₃ : π x' ≤ π x + w := by exact_mod_cast h₂
    exact absurd h₁ (not_le.mpr (h₃.trans_lt (add_lt_of_neg_right _ (by exact_mod_cast hx'))))
  obtain ⟨y, ⟨hy, hyv, hys⟩, hymin⟩ := Set.exists_min_image
    {y | d x y ≠ ⊤ ∧ ¬ Vee D d x y ∧ NoNegStart D d x y} (d x) (Set.toFinite _)
    ⟨y₀, hx, hxv, hstart⟩
  rcases lt_or_ge (d x y) 0 with h | h
  · exact ⟨_, x, y, hd.blocks_of_neg hy hyv hys h⟩
  · exact ⟨_, x, y, hd.blocks_of_nonneg hy hyv hys h fun b h₁ h₂ h₃ => hymin b ⟨h₁, h₂, h₃⟩⟩

omit [IsOrderedAddMonoid G] in
/-- A positive amount below every positive value of `f`. -/
private theorem exists_pos_le {ι : Type*} [Finite ι] (f : ι → G) {δ₀ : G} (h₀ : 0 < δ₀) :
    ∃ δ, 0 < δ ∧ ∀ i, 0 < f i → δ ≤ f i := by
  rcases {i | 0 < f i}.eq_empty_or_nonempty with h | h
  · exact ⟨δ₀, h₀, fun i hi => absurd (show i ∈ {i | 0 < f i} from hi) (by simp [h])⟩
  · obtain ⟨i, hi, hmin⟩ := Set.exists_min_image _ f (Set.toFinite _) h
    exact ⟨f i, hi, hmin⟩

/-- Times that break the bound from `x` to `y` and only constraints out of `H`, whose time-points
come no earlier than `x` and `y`. -/
private theorem Blocks.exists_times [Finite V] (hd : IsDist D d) {π : V → G}
    (hπ : ∀ i j, (π j : WithTop G) ≤ π i + D i j) {H : Set V} {x y : V} (hb : Blocks D d H x y) :
    ∃ s : V → G, (∀ i ∉ H, ∀ j, (s j : WithTop G) ≤ s i + D i j) ∧
      (∀ h ∈ H, s x ≤ s h ∧ s y ≤ s h) ∧ (s x : WithTop G) + d x y < s y := by
  classical
  -- a walk with no negative arc is a vee-path, so there is a positive amount
  obtain ⟨δ₀, h₀⟩ : ∃ δ₀ : G, 0 < δ₀ := by
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hb.ne_top
    obtain ⟨p, hp, hpw⟩ := hd.walk x y m hm.symm
    by_contra! hall
    refine hb.not_vee ⟨[], p, hp, by simp, fun a _ => ?_, by simp [hpw, hm]⟩
    exact neg_nonpos.mp (hall _)
  let e : V → G := fun v => (d x v).untopD 0
  have he : ∀ {v}, d x v ≠ ⊤ → d x v = e v := fun {v} h => by
    obtain ⟨w, hw⟩ := WithTop.ne_top_iff_exists.mp h
    simp [e, ← hw]
  have hex : e x = 0 := by simp [e, hd.self]
  obtain ⟨δ₁, h₁, hgap⟩ := exists_pos_le
    (fun p : V × V => e p.1 + (D p.1 p.2).untopD 0 - e p.2) h₀
  obtain ⟨δ₂, h₂, hH⟩ := exists_pos_le (fun v => e v - e y) h₀
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min h₁ h₂
  obtain ⟨K, hK⟩ := Finite.exists_le fun v => e v + δ - π v
  let R : V → Prop := Relation.ReflTransGen (Tight D d H x) x
  let late : V → G := fun v => if R v then 0 else δ
  have late_nonneg : ∀ v, 0 ≤ late v := fun v => by
    dsimp only [late]; split_ifs; exacts [le_rfl, hδ.le]
  have late_le : ∀ v, late v ≤ δ := fun v => by
    dsimp only [late]; split_ifs; exacts [hδ.le, le_rfl]
  have hey : ∀ h ∈ H, e y + δ ≤ e h := fun h hh => by
    have := hb.lt h hh
    rw [he hb.ne_top, he (hb.finite h hh)] at this
    exact le_sub_iff_add_le'.mp
      ((min_le_right _ _).trans (hH h (sub_pos.mpr (by exact_mod_cast this))))
  let s : V → G := fun v => if d x v = ⊤ then K + π v else e v + late v
  have hsx : s x = 0 := by
    simp [s, hd.self, hex, late, R, Relation.ReflTransGen.refl]
  have hsy : s y = e y + δ := by
    simp only [s, hb.ne_top, ite_false, late, R, hb.not_reach]
  have hsH : ∀ h ∈ H, e h ≤ s h := fun h hh => by
    simpa only [s, hb.finite h hh, ite_false] using le_add_of_nonneg_right (late_nonneg h)
  refine ⟨s, fun i hi j => ?_, fun h hh => ⟨?_, ?_⟩, ?_⟩
  · cases hw : D i j with
    | top => simp
    | coe w =>
    have hij : d i j ≤ w := hw ▸ hd.le i j
    suffices s j ≤ s i + w by exact_mod_cast this
    have hπw : π j ≤ π i + w := by
      have := hπ i j
      rw [hw] at this
      exact_mod_cast this
    by_cases hdi : d x i = ⊤
    · have hsi : s i = K + π i := by simp [s, hdi]
      have hsj : s j ≤ K + π j := by
        by_cases hdj : d x j = ⊤
        · simp [s, hdj]
        · simp only [s, hdj, ite_false]
          exact (add_le_add_right (late_le j) _).trans (sub_le_iff_le_add.mp (hK j))
      rw [hsi, add_assoc]
      exact hsj.trans (add_le_add_right hπw K)
    · have htri : d x j ≤ e i + w := by
        rw [← he hdi]
        exact (hd.tri x j i).trans (add_le_add_right hij _)
      have hdj : d x j ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top htri
      have hle : e j ≤ e i + w := by
        rw [he hdj] at htri
        exact_mod_cast htri
      simp only [s, hdi, hdj, ite_false]
      by_cases hRi : R i
      · rw [show late i = 0 by simp [late, hRi], add_zero]
        rcases hle.eq_or_lt with heq | hlt
        · have hRj : R j := hRi.tail ⟨hi, by simp [hw], by
            rw [he hdi, he hdj, hw, heq, WithTop.coe_add]⟩
          simpa [late, hRj] using hle
        · have := hgap (i, j) (by simpa [hw] using hlt)
          refine (add_le_add_right ((late_le j).trans (min_le_left _ _)) _).trans ?_
          simpa [hw] using le_sub_iff_add_le'.mp this
      · rw [show late i = δ by simp [late, hRi], add_right_comm]
        exact add_le_add hle (late_le j)
  · rw [hsx]
    refine le_trans ?_ (hsH h hh)
    have := hb.nonneg h hh
    rw [he (hb.finite h hh)] at this
    exact_mod_cast this
  · rw [hsy]
    exact (hey h hh).trans (hsH h hh)
  · rw [hsx, hsy, he hb.ne_top]
    exact_mod_cast (by simpa using hδ : (0 : G) + e y < e y + δ)

/-- Running such times up to the later of `x` and `y`, with `H` left out, is a dispatch sequence. -/
private theorem exists_isDispatch [Finite V] {s : V → G} {H : Set V} {x y : V} (hx : x ∉ H)
    (hy : y ∉ H) (hs : ∀ i ∉ H, ∀ j, (s j : WithTop G) ≤ s i + D i j)
    (hH : ∀ h ∈ H, s x ≤ s h ∧ s y ≤ s h) : ∃ l, IsDispatch D s l ∧ x ∈ l ∧ y ∈ l := by
  classical
  have := Fintype.ofFinite V
  let r : V → V → Prop := fun i j => s i ≤ s j
  have : Std.Total r := ⟨fun i j => le_total (s i) (s j)⟩
  have : IsTrans V r := ⟨fun _ _ _ => le_trans⟩
  let l := (Finset.univ.filter fun v => v ∉ H ∧ s v ≤ max (s x) (s y)).toList.insertionSort r
  have hl : ∀ v, v ∈ l ↔ v ∉ H ∧ s v ≤ max (s x) (s y) := by simp [l]
  have hmono : l.Pairwise r := List.pairwise_insertionSort r _
  refine ⟨l, ⟨⟨?_, hmono, fun i hi j _ => hs i ((hl i).mp hi).1 j, fun i hi j hij => ?_⟩, ?_⟩,
    (hl x).mpr ⟨hx, le_max_left _ _⟩, (hl y).mpr ⟨hy, le_max_right _ _⟩⟩
  · exact (List.perm_insertionSort r _).nodup_iff.mpr (Finset.nodup_toList _)
  · obtain ⟨hiH, hi⟩ := (hl i).mp hi
    have hlt : s j < s i := by
      have := hs i hiH j
      obtain ⟨w, hw⟩ := WithTop.ne_top_iff_exists.mp (hij.trans_le le_top).ne
      rw [← hw] at this hij
      have : s j ≤ s i + w := by exact_mod_cast this
      exact this.trans_lt (add_lt_of_neg_right _ (by exact_mod_cast hij))
    refine (hl j).mpr ⟨fun hj => ?_, hlt.le.trans hi⟩
    exact absurd (hi.trans (max_le (hH j hj).1 (hH j hj).2)) (not_le.mpr hlt)
  · intro l' a hla v hv _ i hi
    have hil : i ∈ l := hla ▸ List.mem_append_left _ hi
    have hal : a ∈ l := hla ▸ List.mem_append_right _ (by simp)
    refine le_trans ?_ (hs i ((hl i).mp hil).1 v)
    norm_cast
    by_cases hvl : v ∈ l
    · rw [hla] at hvl
      rw [List.mem_singleton.mp ((List.mem_append.mp hvl).resolve_left hv)]
    · refine ((hl a).mp hal).2.trans ?_
      by_cases hvH : v ∈ H
      · exact max_le (hH v hvH).1 (hH v hvH).2
      · exact le_of_not_ge fun h => hvl ((hl v).mpr ⟨hvH, h⟩)

private theorem IsDist.le_add_dist (hd : IsDist D d) {s : V → G}
    (hs : ∀ i j, (s j : WithTop G) ≤ s i + D i j) (i j : V) : (s j : WithTop G) ≤ s i + d i j := by
  cases hw : d i j with
  | top => simp
  | coe w =>
    obtain ⟨p, hp, rfl⟩ := hd.walk i j w hw
    exact_mod_cast (isFeasiblePotential_distanceGraph_iff.mpr hs).le_add_walkWeight hp

private theorem IsDispatchable.vee [Finite V] (h : IsDispatchable D) (hd : IsDist D d) {π : V → G}
    (hπ : ∀ i j, (π j : WithTop G) ≤ π i + D i j) {x y : V} (htop : d x y ≠ ⊤) : Vee D d x y := by
  by_contra hvee
  obtain ⟨H, x, y, hb⟩ := hd.exists_blocks hπ htop hvee
  obtain ⟨s, hs, hH, hlt⟩ := hb.exists_times hd hπ
  obtain ⟨l, hl, hx, hy⟩ := exists_isDispatch hb.notMem (fun hy => (hb.lt y hy).false) hs hH
  obtain ⟨s', r, hs', hr, hall⟩ := h s l hl
  have := hd.le_add_dist (fun i j => hr.le_add i (hall i) j (hall j)) x y
  rw [hs' x hx, hs' y hy] at this
  exact absurd hlt (not_lt.mpr this)

end Necessary

/-- **Dispatchability is having vee-paths** ([Morris2016], Theorem 2, (i) ↔ (iv)): a simple temporal
network can be executed by local checks alone, without getting stuck, exactly when any two
time-points joined by a path are joined by a shortest path whose negative arcs come first.

Consistency is not assumed: an inconsistent network has neither property. -/
theorem isDispatchable_iff_hasVeePaths [IsOrderedAddMonoid G] [Finite V]
    {D : V → V → WithTop G} : IsDispatchable D ↔ HasVeePaths D := by
  classical
  have := Fintype.ofFinite V
  constructor
  · intro h
    obtain ⟨π, r, -, hr, hall⟩ := h 0 [] ⟨⟨by simp, by simp, by simp, by simp⟩, by simp⟩
    have hπ : ∀ i j, (π j : WithTop G) ≤ π i + D i j :=
      fun i j => hr.le_add i (hall i) j (hall j)
    obtain ⟨d, hd⟩ := exists_isDist hπ
    rintro i j ⟨p, hp⟩
    obtain ⟨p, q, hw, hp, hq, hpq⟩ := h.vee hd hπ
      (ne_top_of_le_ne_top WithTop.coe_ne_top (hd.le_walkWeight hp))
    refine ⟨p, q, hw, hp, hq, fun r hr => ?_⟩
    exact_mod_cast hpq.trans_le (hd.le_walkWeight hr)
  · intro h
    have hks : ∀ v : V, v ∈ Finset.univ.toList := by simp
    obtain ⟨π, hπ⟩ : ∃ π : V → G, ∀ i j, (π j : WithTop G) ≤ π i + D i j := by
      cases hc : close D Finset.univ.toList with
      | inl k =>
        obtain ⟨c, hcw, hneg⟩ := exists_isWalk_walkWeight_neg_of_close_eq_inl hc
        obtain ⟨p, q, hw, -, -, hmin⟩ := h k k ⟨c, hcw⟩
        have := hmin _ (hcw.append hw)
        rw [ArcGraph.walkWeight_append _ c] at this
        exact absurd ((le_add_iff_nonneg_left _).mp this) (not_le.mpr hneg)
      | inr D' =>
        exact ⟨_, isFeasiblePotential_distanceGraph_iff.mp (isFeasiblePotential_schedule hks hc)⟩
    obtain ⟨d, hd⟩ := exists_isDist hπ
    have hv : ∀ i j, d i j ≠ ⊤ → Vee D d i j := fun i j hij => by
      obtain ⟨w, hw⟩ := WithTop.ne_top_iff_exists.mp hij
      obtain ⟨r, hr, hrw⟩ := hd.walk i j w hw.symm
      obtain ⟨p, q, hpq, hp, hq, hmin⟩ := h i j ⟨r, hr⟩
      refine ⟨p, q, hpq, hp, hq, le_antisymm ?_ (hd.le_walkWeight hpq)⟩
      rw [← hw]
      exact_mod_cast (hmin r hr).trans_eq hrw
    intro s l hl
    obtain ⟨s', r, h₁, h₂, h₃⟩ := exists_complete_of_exists_concat (P := IsDispatch D)
      (fun h => h.nodup) (fun h hvl => exists_concat hd hv hπ h hvl) hl
    exact ⟨s', r, h₁, h₂.toIsExecution, h₃⟩

/-! ### Merging arcs -/

section Merge

variable [IsOrderedAddMonoid G] {D : V → V → WithTop G}

/-- A nonnegative arc before a negative one can be replaced by a single arc, or by nothing. -/
private def Merges (D : V → V → WithTop G) : Prop :=
  ∀ a b : {e : V × V // D e.1 e.2 ≠ ⊤}, a.val.2 = b.val.1 → 0 ≤ (distanceGraph D).weight a →
    (distanceGraph D).weight b < 0 → ∃ m,
      (distanceGraph D).IsWalk (fun _ => True) a.val.1 b.val.2 m ∧ m.length ≤ 1 ∧
        (distanceGraph D).walkWeight m ≤
          (distanceGraph D).weight a + (distanceGraph D).weight b

/-- Merging turns a walk into a vee-path that is no longer. -/
private theorem Merges.exists_vee (hD : Merges D) {j : V} :
    ∀ {r : List {e : V × V // D e.1 e.2 ≠ ⊤}} {i : V},
      (distanceGraph D).IsWalk (fun _ => True) i j r →
      ∃ p q, (distanceGraph D).IsWalk (fun _ => True) i j (p ++ q) ∧
        (∀ a ∈ p, (distanceGraph D).weight a < 0) ∧ (∀ a ∈ q, 0 ≤ (distanceGraph D).weight a) ∧
        (p ++ q).length ≤ r.length ∧
        (distanceGraph D).walkWeight (p ++ q) ≤ (distanceGraph D).walkWeight r := by
  have cons : ∀ p q : List {e : V × V // D e.1 e.2 ≠ ⊤}, ∀ a : {e : V × V // D e.1 e.2 ≠ ⊤},
      (distanceGraph D).IsWalk (fun _ => True) a.val.2 j (p ++ q) →
      (∀ a ∈ p, (distanceGraph D).weight a < 0) → (∀ a ∈ q, 0 ≤ (distanceGraph D).weight a) →
      ∃ p' q', (distanceGraph D).IsWalk (fun _ => True) a.val.1 j (p' ++ q') ∧
        (∀ a ∈ p', (distanceGraph D).weight a < 0) ∧ (∀ a ∈ q', 0 ≤ (distanceGraph D).weight a) ∧
        (p' ++ q').length ≤ (p ++ q).length + 1 ∧ (distanceGraph D).walkWeight (p' ++ q') ≤
          (distanceGraph D).weight a + (distanceGraph D).walkWeight (p ++ q) := by
    intro p q
    induction p with
    | nil =>
      intro a hw _ hq
      rcases lt_or_ge ((distanceGraph D).weight a) 0 with ha | ha
      · exact ⟨[a], q, ⟨rfl, trivial, hw⟩, by simpa using ha, hq, by simp, by simp⟩
      · exact ⟨[], a :: q, ⟨rfl, trivial, hw⟩, by simp,
          List.forall_mem_cons.mpr ⟨ha, hq⟩, by simp, by simp⟩
    | cons b p ih =>
      intro a hw hp hq
      rcases lt_or_ge ((distanceGraph D).weight a) 0 with ha | ha
      · exact ⟨a :: b :: p, q, ⟨rfl, trivial, hw⟩, by simpa using ⟨ha, by simpa using hp⟩, hq,
          by simp, by simp⟩
      obtain ⟨hab, -, hw⟩ := hw
      obtain ⟨hb, hp⟩ := List.forall_mem_cons.mp hp
      obtain ⟨m, hm, hl, hle⟩ := hD a b hab.symm ha hb
      match m, hl with
      | [], _ =>
        change a.val.1 = b.val.2 at hm
        refine ⟨p, q, by rw [hm]; exact hw, hp, hq, by simp; omega, ?_⟩
        rw [List.cons_append, ArcGraph.walkWeight_cons, ← add_assoc]
        exact le_add_of_nonneg_left (by simpa using hle)
      | [c], _ =>
        obtain ⟨hc, -, hcb⟩ := hm
        obtain hcb : c.val.2 = b.val.2 := hcb
        obtain hc : c.val.1 = a.val.1 := hc
        obtain ⟨p', q', h₁, h₂, h₃, h₄, h₅⟩ := ih c (by rw [hcb]; exact hw) hp hq
        refine ⟨p', q', hc ▸ h₁, h₂, h₃, h₄.trans (by simp), h₅.trans ?_⟩
        rw [List.cons_append, ArcGraph.walkWeight_cons, ← add_assoc]
        exact add_le_add_left (by simpa using hle) _
  intro r
  induction r with
  | nil => exact fun h => ⟨[], [], h, by simp, by simp, by simp, by simp⟩
  | cons a r ih =>
    rintro i ⟨rfl, -, h⟩
    obtain ⟨p, q, h₁, h₂, h₃, h₄, h₅⟩ := ih h
    obtain ⟨p', q', h₁', h₂', h₃', h₄', h₅'⟩ := cons p q a h₁ h₂ h₃
    refine ⟨p', q', h₁', h₂', h₃', h₄'.trans (by simpa using h₄), h₅'.trans ?_⟩
    rw [ArcGraph.walkWeight_cons]
    gcongr

/-- Merging leaves no negative closed walk if negative arcs lead to a higher rank. -/
private theorem Merges.walkWeight_nonneg (hD : Merges D) {rank : V → ℕ}
    (hr : ∀ u v, D u v < 0 → rank u < rank v) : ∀ (n : ℕ) {i : V}
      {r : List {e : V × V // D e.1 e.2 ≠ ⊤}}, r.length ≤ n →
      (distanceGraph D).IsWalk (fun _ => True) i i r → 0 ≤ (distanceGraph D).walkWeight r := by
  have up : ∀ (p : List {e : V × V // D e.1 e.2 ≠ ⊤}) {i j : V},
      (distanceGraph D).IsWalk (fun _ => True) i j p →
      (∀ a ∈ p, (distanceGraph D).weight a < 0) → rank i ≤ rank j ∧ (p ≠ [] → rank i < rank j) := by
    intro p
    induction p with
    | nil => rintro i _ rfl -; simp
    | cons a p ih =>
      rintro _ j ⟨rfl, -, h⟩ hp
      obtain ⟨ha, hp⟩ := List.forall_mem_cons.mp hp
      have := hr a.val.1 a.val.2 (by rw [← coe_distanceGraph_weight D a]; exact_mod_cast ha)
      have := this.trans_le (ih h hp).1
      exact ⟨this.le, fun _ => this⟩
  intro n
  induction n with
  | zero =>
    intro i r hn _
    simp [List.length_eq_zero_iff.mp (Nat.le_zero.mp hn)]
  | succ n ih =>
    intro i r hn hw
    obtain ⟨p, q, hpq, hp, hq, hl, hle⟩ := hD.exists_vee hw
    refine le_trans ?_ hle
    obtain ⟨k, h₁, h₂⟩ := ArcGraph.isWalk_append.mp hpq
    rcases p with _ | ⟨b, p⟩
    · refine List.sum_nonneg fun w hw => ?_
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hw
      exact hq a ha
    rcases q.eq_nil_or_concat with rfl | ⟨q, a, rfl⟩
    · obtain rfl : k = i := h₂
      exact absurd ((up _ h₁ hp).2 (by simp)) (lt_irrefl _)
    rw [List.concat_eq_append] at *
    obtain ⟨x, h₃, rfl, -, h₄⟩ := ArcGraph.isWalk_append.mp h₂
    obtain ⟨hb, -, h₁⟩ := h₁
    obtain ⟨m, hm, hm', hmw⟩ := hD a b (Eq.trans h₄ hb.symm) (hq a (by simp)) (hp b (.head _))
    have := ih (r := q ++ (m ++ p)) (by simp at hl ⊢; omega) (h₃.append (hm.append h₁))
    simp only [ArcGraph.walkWeight_append, ArcGraph.walkWeight_cons,
      ArcGraph.walkWeight_nil] at this ⊢
    grind

/-- **A local criterion for vee-paths.** A network has vee-paths if a nonnegative entry followed by
a negative one is never shorter than the direct entry, or leads back at a nonnegative length, and
negative entries form no cycle. -/
theorem hasVeePaths_of_merge [Finite V] {rank : V → ℕ} (hr : ∀ u v, D u v < 0 → rank u < rank v)
    (hD : ∀ u v x, ∀ c e : G, D u v = c → D v x = e → 0 ≤ c → e < 0 →
      D u x ≤ (c + e : G) ∨ u = x ∧ 0 ≤ c + e) : HasVeePaths D := by
  classical
  have := Fintype.ofFinite V
  have hM : Merges D := by
    rintro ⟨⟨u, v⟩, ha⟩ ⟨⟨v', x⟩, hb⟩ (rfl : v = v') h₁ h₂
    rcases hD u v x _ _ (WithTop.coe_untop _ ha).symm (WithTop.coe_untop _ hb).symm h₁ h₂ with
      h | ⟨rfl, h⟩
    · have hne := ne_top_of_le_ne_top WithTop.coe_ne_top h
      refine ⟨[⟨(u, x), hne⟩], ⟨rfl, trivial, rfl⟩, by simp, ?_⟩
      simpa [distanceGraph, ArcGraph.walkWeight] using (WithTop.untop_le_iff hne).mpr h
    · exact ⟨[], rfl, by simp, h⟩
  obtain ⟨π, hπ⟩ : ∃ π : V → G, ∀ i j, (π j : WithTop G) ≤ π i + D i j := by
    cases hc : close D Finset.univ.toList with
    | inl k =>
      obtain ⟨c, hcw, hneg⟩ := exists_isWalk_walkWeight_neg_of_close_eq_inl hc
      exact absurd (hM.walkWeight_nonneg hr _ le_rfl hcw) (not_le.mpr hneg)
    | inr D' =>
      exact ⟨_, isFeasiblePotential_distanceGraph_iff.mp
        (isFeasiblePotential_schedule (by simp) hc)⟩
  obtain ⟨d, hd⟩ := exists_isDist hπ
  rintro i j ⟨r, hr⟩
  obtain ⟨w, hw⟩ := WithTop.ne_top_iff_exists.mp
    (ne_top_of_le_ne_top WithTop.coe_ne_top (hd.le_walkWeight hr))
  obtain ⟨r, hr, hrw⟩ := hd.walk i j w hw.symm
  obtain ⟨p, q, hpq, hp, hq, -, hle⟩ := hM.exists_vee hr
  refine ⟨p, q, hpq, hp, hq, fun r' hr' => ?_⟩
  have := hd.le_walkWeight hr'
  rw [← hw] at this
  exact hle.trans (hrw.trans_le (by exact_mod_cast this))

end Merge

/-! ### Boundary cases

An inconsistent network is not dispatchable: the empty dispatch sequence has no completion. -/

private example : ¬ IsDispatchable fun _ _ : Fin 1 => ((-1 : ℤ) : WithTop ℤ) := by
  intro h
  obtain ⟨s, r, -, hr, hall⟩ := h 0 [] ⟨⟨by simp, by simp, by simp, by simp⟩, by simp⟩
  have := hr.le_add 0 (hall 0) 0 (hall 0)
  norm_cast at this
  omega

/-! A dispatchable network with an entry of each kind: `t 1` is between `3` and `5` after `t 0`, one
diagonal entry is positive and the other is `⊤`. -/

private def window : Fin 2 → Fin 2 → WithTop ℤ := ![![1, 5], ![((-3 : ℤ) : WithTop ℤ), ⊤]]

private theorem window_walk : ∀ {p} {i j : Fin 2},
    (distanceGraph window).IsWalk (fun _ => True) i j p →
      ![![0, 5], ![-3, 0]] i j ≤ (distanceGraph window).walkWeight p
  | [], i, j, h => by
    obtain rfl : i = j := h
    fin_cases i <;> simp
  | a :: p, _, j, ⟨rfl, _, hp⟩ => by
    have ha : ∀ (a : {e : Fin 2 × Fin 2 // window e.1 e.2 ≠ ⊤}) (j : Fin 2),
        (![![0, 5], ![-3, 0]] a.val.1 j : ℤ) ≤
          (distanceGraph window).weight a + ![![0, 5], ![-3, 0]] a.val.2 j := by decide
    rw [ArcGraph.walkWeight_cons]
    exact (ha a j).trans (add_le_add_right (window_walk hp) _)

private example : IsDispatchable window := by
  rw [isDispatchable_iff_hasVeePaths]
  intro i j _
  let a₀₁ : {e : Fin 2 × Fin 2 // window e.1 e.2 ≠ ⊤} := ⟨(0, 1), by decide⟩
  let a₁₀ : {e : Fin 2 × Fin 2 // window e.1 e.2 ≠ ⊤} := ⟨(1, 0), by decide⟩
  suffices ∃ p q, (distanceGraph window).IsWalk (fun _ => True) i j (p ++ q) ∧
      (∀ a ∈ p, (distanceGraph window).weight a < 0) ∧
      (∀ a ∈ q, 0 ≤ (distanceGraph window).weight a) ∧
      (distanceGraph window).walkWeight (p ++ q) = ![![0, 5], ![-3, 0]] i j by
    obtain ⟨p, q, hw, hp, hq, hpq⟩ := this
    exact ⟨p, q, hw, hp, hq, fun r hr => hpq ▸ window_walk hr⟩
  fin_cases i <;> fin_cases j
  · exact ⟨[], [], by decide, by decide, by decide, by decide⟩
  · exact ⟨[], [a₀₁], by decide, by decide, by decide, by decide⟩
  · exact ⟨[a₁₀], [], by decide, by decide, by decide, by decide⟩
  · exact ⟨[], [], by decide, by decide, by decide, by decide⟩

/-! Condition (iii) of the source need not give dispatchability when there is a cycle of
zero-weight arcs. Here `t 1 ≤ t 0 + 1`, both `t 2` and `t 3` are at most `t 1 - 1`, and
`t 2 = t 3`. The path `0 → 1 → 3 → 2` is shortest and ends with an arc of weight `0`, and so does
`0 → 1 → 2 → 3`. But after `0` at time `0`, and `2` and `3` at time `1`, there is no time left for
`1`. The empty path joins a time-point to itself. -/

private def tie : Fin 4 → Fin 4 → WithTop ℤ :=
  ![![⊤, 1, ⊤, ⊤], ![⊤, ⊤, ((-1 : ℤ) : WithTop ℤ), ((-1 : ℤ) : WithTop ℤ)], ![⊤, ⊤, ⊤, 0],
    ![⊤, ⊤, 0, ⊤]]

/-- Every walk is shortest, since `0, 1, 0, 0` meets every entry with equality. -/
private theorem tie_walk : ∀ {p} {i j : Fin 4},
    (distanceGraph tie).IsWalk (fun _ => True) i j p →
      (distanceGraph tie).walkWeight p = ![0, 1, 0, 0] j - ![0, 1, 0, 0] i ∧
        ![0, 1, 2, 2] i ≤ ![0, 1, 2, 2] j
  | [], i, j, h => by
    obtain rfl : i = j := h
    simp
  | a :: p, _, j, ⟨rfl, _, hp⟩ => by
    have h := tie_walk hp
    have ha : ∀ a : {e : Fin 4 × Fin 4 // tie e.1 e.2 ≠ ⊤},
        (distanceGraph tie).weight a = ![0, 1, 0, 0] a.val.2 - ![0, 1, 0, 0] a.val.1 ∧
          ![0, 1, 2, 2] a.val.1 ≤ ![0, 1, 2, 2] a.val.2 := by decide
    refine ⟨?_, (ha a).2.trans h.2⟩
    rw [ArcGraph.walkWeight_cons, h.1, (ha a).1]
    exact sub_add_sub_cancel' _ _ _

private example :
    (∀ i j, (∃ p, (distanceGraph tie).IsWalk (fun _ => True) i j p) →
      ∃ p, (distanceGraph tie).IsWalk (fun _ => True) i j p ∧
        (∀ r, (distanceGraph tie).IsWalk (fun _ => True) i j r →
          (distanceGraph tie).walkWeight p ≤ (distanceGraph tie).walkWeight r) ∧
        (0 ≤ (distanceGraph tie).walkWeight p →
          ∀ a ∈ p.getLast?, 0 ≤ (distanceGraph tie).weight a) ∧
        ((distanceGraph tie).walkWeight p < 0 →
          ∀ a ∈ p.head?, (distanceGraph tie).weight a < 0)) ∧
    ¬ IsDispatchable tie := by
  constructor
  · rintro i j ⟨p, hp⟩
    have hij := (tie_walk hp).2
    suffices ∃ p, (distanceGraph tie).IsWalk (fun _ => True) i j p ∧
        (0 ≤ (distanceGraph tie).walkWeight p →
          ∀ a ∈ p.getLast?, 0 ≤ (distanceGraph tie).weight a) ∧
        ((distanceGraph tie).walkWeight p < 0 →
          ∀ a ∈ p.head?, (distanceGraph tie).weight a < 0) from
      this.imp fun q hq => ⟨hq.1, fun r hr => by rw [(tie_walk hq.1).1, (tie_walk hr).1], hq.2⟩
    let a₀₁ : {e : Fin 4 × Fin 4 // tie e.1 e.2 ≠ ⊤} := ⟨(0, 1), by decide⟩
    let a₁₂ : {e : Fin 4 × Fin 4 // tie e.1 e.2 ≠ ⊤} := ⟨(1, 2), by decide⟩
    let a₁₃ : {e : Fin 4 × Fin 4 // tie e.1 e.2 ≠ ⊤} := ⟨(1, 3), by decide⟩
    let a₂₃ : {e : Fin 4 × Fin 4 // tie e.1 e.2 ≠ ⊤} := ⟨(2, 3), by decide⟩
    let a₃₂ : {e : Fin 4 × Fin 4 // tie e.1 e.2 ≠ ⊤} := ⟨(3, 2), by decide⟩
    by_cases h : i = j
    · exact ⟨[], h, by simp, by simp⟩
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl h
      | exact absurd hij (by decide)
      | exact ⟨[a₀₁], by decide, by decide, by decide⟩
      | exact ⟨[a₀₁, a₁₃, a₃₂], by decide, by decide, by decide⟩
      | exact ⟨[a₀₁, a₁₂, a₂₃], by decide, by decide, by decide⟩
      | exact ⟨[a₁₂], by decide, by decide, by decide⟩
      | exact ⟨[a₁₃], by decide, by decide, by decide⟩
      | exact ⟨[a₂₃], by decide, by decide, by decide⟩
      | exact ⟨[a₃₂], by decide, by decide, by decide⟩
  · intro h
    obtain ⟨s, r, hs, hr, hall⟩ := h ![0, 0, 1, 1] [0, 2, 3]
      ⟨⟨by decide, by decide, by decide, by decide⟩, fun l' a hl => by
        obtain ⟨rfl, rfl⟩ : l' = [0, 2] ∧ a = 3 := by
          have := List.append_inj' (show [0, 2] ++ [3] = l' ++ [a] from hl) rfl
          exact ⟨this.1.symm, by simpa using this.2.symm⟩
        decide⟩
    have h₀₁ : (s 1 : WithTop ℤ) ≤ s 0 + ((1 : ℤ) : WithTop ℤ) := hr.le_add 0 (hall 0) 1 (hall 1)
    have h₁₂ : (s 2 : WithTop ℤ) ≤ s 1 + ((-1 : ℤ) : WithTop ℤ) := hr.le_add 1 (hall 1) 2 (hall 2)
    have h₀ : s 0 = 0 := hs 0 (by simp)
    have h₂ : s 2 = 1 := hs 2 (by simp)
    norm_cast at h₀₁ h₁₂
    omega

end Cslib.Algorithms.TemporalNetworks
