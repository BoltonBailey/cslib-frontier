/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.Basic
public import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.EdgeGeneration
import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.Soundness
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.FinCases

/-!
# The fundamental theorem of simple temporal networks with uncertainty

A network with finitely many time-points is dynamically controllable if and only if its labelled
distance graph has no semi-reducible negative loop. One direction is `Soundness`. For the other,
the network is executed step by step (`strategy`): decide on the earliest deadline among the
executable time-points still waiting, execute everything due then, and decide again whenever a
contingent link ends before. The derived bounds of `EdgeGeneration` give the deadlines, and the
invariant `Safe` says that the bounds hold among the time-points executed so far and that no
deadline has passed.

## Main results

* `STNU.isDynamicallyControllable_iff_not_hasSRNLoop`: the fundamental theorem.

## Relation to the source

[Hunsberger2016][Hunsberger2016], Theorem 9, states the equivalence of (1) dynamic controllability,
(2) the absence of semi-reducible negative loops, and two conditions, (3) and (4), on shortest
semi-reducible paths. The theorem here is the equivalence of (1) and (2). See `Basic` for the
definitions and how they differ, and `InstantaneousReaction` for an agent that reacts at once.

The proof that a network without such loops is controllable differs from that of Theorem 8.

* The strategy waits for the earliest deadline. The source executes at the least lower bound, or
  halfway between the present and the earliest deadline, which needs times that can be halved. This
  is why the theorem here holds in every linearly ordered commutative group, such as the integers.
  A strategy that acts as late as possible, and that keeps integer times for the same reason, is
  due to [CairoRizzi2017][CairoRizzi2017] (Definition 8, Lemmas 9 and 10, Corollary 17). Theirs is
  given by an equation, for networks that have a fixed time horizon and are closed under their own
  rules. The one here is run step by step and needs no horizon.
* The derived bounds are among the time-points themselves, without a first time-point `Z` that all
  others follow.
* Cases 1a, 1b and 1d of the proof of Theorem 8 (pp. 132-134) reduce a path within the set `F*` of
  generated edges, and say that `F*` contains the reduced edge. `F*` (Definition 37, p. 124) keeps
  only the shortest edge for each label and endpoints, so the proof here uses an edge that is at
  most as long (`Path.reduce` in `EdgeGeneration`).
* The strategy is shown to be dynamic directly. The source cites the correspondence between
  strategies and real-time execution decisions (its Theorem 2) from earlier work.

## References

* [Hunsberger, *Efficient execution of dynamically controllable simple temporal networks with
  uncertainty*][Hunsberger2016], Section 4: Theorems 7, 8 and 9.
* [Cairo and Rizzi, *Dynamic Controllability Made Simple*][CairoRizzi2017], Section 5, on the
  late execution strategy.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks.STNU

open Cslib.Algorithms.ShortestPaths

variable {V K G : Type*} [AddCommGroup G] [LinearOrder G]

/-! ### Execution states and decisions -/

/-- What has been executed so far, when, and the time of the last execution. -/
private structure State (V G : Type*) where
  done : Set V
  time : V → G
  now : G

/-- The links that have not ended. -/
private def State.pending (s : State V G) (N : STNU V K G) : Set K := {k | N.tgt k ∉ s.done}

/-- An executable time-point that has not been executed. -/
private def State.Waiting (s : State V G) (N : STNU V K G) (x : V) : Prop :=
  x ∉ s.done ∧ ¬ N.IsContingent x

/-- The invariant of execution: the derived bounds hold among executed time-points, and no
deadline has passed. -/
private structure Safe (N : STNU V K G) (B : Set K → V → V → G → Prop) (ω : K → G)
    (s : State V G) : Prop where
  bound {u v w} : u ∈ s.done → v ∈ s.done → B (s.pending N) u v w → s.time v ≤ s.time u + w
  ahead {u x w} : u ∈ s.done → s.Waiting N x → B (s.pending N) u x w → s.now < s.time u + w
  link {k} : N.tgt k ∈ s.done → N.act k ∈ s.done ∧ s.time (N.tgt k) = s.time (N.act k) + ω k
  active {k} : N.tgt k ∉ s.done → N.act k ∈ s.done → s.now < s.time (N.act k) + ω k
  le_now {u} : u ∈ s.done → s.time u ≤ s.now

/-- To execute the time-points `X` at time `t`, unless a link ends before, is a safe decision. -/
private structure IsDecision (N : STNU V K G) (B : Set K → V → V → G → Prop) (s : State V G)
    (t : G) (X : Set V) : Prop where
  lt : s.now < t
  waiting {x} : x ∈ X → s.Waiting N x
  nonempty : X.Nonempty
  le {u x w} : u ∈ s.done → s.Waiting N x → B (s.pending N) u x w → t ≤ s.time u + w
  mem {u x w} : u ∈ s.done → s.Waiting N x → B (s.pending N) u x w → s.time u + w = t → x ∈ X
  ge {x v w} : x ∈ X → v ∈ s.done → B (s.pending N) x v w → s.time v ≤ t + w
  closed {x y w} : x ∈ X → s.Waiting N y → B (s.pending N) x y w → w ≤ 0 → y ∈ X
  nonneg {x y w} : x ∈ X → y ∈ X → B (s.pending N) x y w → 0 ≤ w

variable [IsOrderedAddMonoid G] {N : STNU V K G} {B : Set K → V → V → G → Prop}

/-- With a deadline: decide on the earliest, and execute everything due then. -/
private theorem exists_isDecision_of_deadline [Finite V] (hB : N.IsDerivedBound B) {ω : K → G}
    {s : State V G} (hs : N.Safe B ω s)
    (hd : ∃ u x w, u ∈ s.done ∧ s.Waiting N x ∧ B (s.pending N) u x w) :
    ∃ t X, N.IsDecision B s t X := by
  let P : Set (V × V) :=
    {p | p.1 ∈ s.done ∧ s.Waiting N p.2 ∧ ∃ w, B (s.pending N) p.1 p.2 w}
  have hP : ∀ p ∈ P, ∃ w, IsLeast {w | B (s.pending N) p.1 p.2 w} w := by
    rintro p ⟨_, _, w, h⟩
    exact hB.exists_isLeast h
  choose! m hm using hP
  obtain ⟨u, x, w, hu, hx, h⟩ := hd
  obtain ⟨⟨u₀, x₀⟩, hp₀, hmin⟩ := Set.exists_min_image P (fun p => s.time p.1 + m p)
    (Set.toFinite P) ⟨(u, x), hu, hx, w, h⟩
  have hle : ∀ {u x w}, u ∈ s.done → s.Waiting N x → B (s.pending N) u x w →
      s.time u₀ + m (u₀, x₀) ≤ s.time u + w := fun {u x w} hu hx h =>
    (hmin (u, x) ⟨hu, hx, w, h⟩).trans
      (add_le_add_right ((hm (u, x) ⟨hu, hx, w, h⟩).2 h) _)
  refine ⟨s.time u₀ + m (u₀, x₀), {x | s.Waiting N x ∧ ∃ u ∈ s.done, ∃ w,
    B (s.pending N) u x w ∧ s.time u + w = s.time u₀ + m (u₀, x₀)}, ?_⟩
  exact
    { lt := hs.ahead hp₀.1 hp₀.2.1 (hm _ hp₀).1
      waiting := fun h => h.1
      nonempty := ⟨x₀, hp₀.2.1, u₀, hp₀.1, _, (hm _ hp₀).1, rfl⟩
      le := hle
      mem := fun hu hx h he => ⟨hx, _, hu, _, h, he⟩
      ge := by
        rintro x v w ⟨_, u, hu, w₀, h₀, he⟩ hv h
        have := hs.bound hu hv (hB.trans h₀ h)
        grind
      closed := by
        rintro x y w ⟨_, u, hu, w₀, h₀, he⟩ hy h hw
        have := hle hu hy (hB.trans h₀ h)
        exact ⟨hy, u, hu, _, hB.trans h₀ h, by grind⟩
      nonneg := by
        rintro x y w ⟨_, u, hu, w₀, h₀, he⟩ ⟨hy, _⟩ h
        have := hle hu hy (hB.trans h₀ h)
        grind }

/-- Without a deadline: decide on a time after every lower bound. -/
private theorem exists_isDecision_of_no_deadline [Finite V] [Nontrivial G]
    (hB : N.IsDerivedBound B) {s : State V G} (hW : ∃ x, s.Waiting N x)
    (hd : ∀ u x w, u ∈ s.done → s.Waiting N x → ¬ B (s.pending N) u x w) :
    ∃ t X, N.IsDecision B s t X := by
  -- a class of waiting time-points that no other must precede
  let r : V → V → Prop := fun y x => B (s.pending N) x y 0 ∧ ¬ B (s.pending N) y x 0
  have : IsTrans V r := ⟨fun a b c h h' =>
    ⟨by simpa using hB.trans h'.1 h.1, fun h'' => h.2 (by simpa using hB.trans h'' h'.1)⟩⟩
  have : Std.Irrefl r := ⟨fun a h => h.2 h.1⟩
  obtain ⟨x₀, hx₀, hmin⟩ := (Finite.wellFounded_of_trans_of_irrefl r).has_min
    {x | s.Waiting N x} hW
  have hback : ∀ y, s.Waiting N y → B (s.pending N) x₀ y 0 → B (s.pending N) y x₀ 0 := by
    intro y hy h
    by_contra h'
    exact hmin y hy ⟨h, h'⟩
  -- a time after every lower bound
  let P : Set (V × V) := {p | ∃ w, B (s.pending N) p.1 p.2 w}
  have hP : ∀ p ∈ P, ∃ w, IsLeast {w | B (s.pending N) p.1 p.2 w} w := by
    rintro p ⟨w, h⟩
    exact hB.exists_isLeast h
  choose! m hm using hP
  obtain ⟨M, hM⟩ := ((Set.toFinite P).image fun p => s.time p.2 - m p).bddAbove
  obtain ⟨t, ht⟩ := exists_gt (max M s.now)
  refine ⟨t, {y | s.Waiting N y ∧ B (s.pending N) x₀ y 0}, ?_⟩
  exact
    { lt := (le_max_right _ _).trans_lt ht
      waiting := fun h => h.1
      nonempty := ⟨x₀, hx₀, hB.refl _ _⟩
      le := fun hu hx h => absurd h (hd _ _ _ hu hx)
      mem := fun hu hx h => absurd h (hd _ _ _ hu hx)
      ge := by
        intro x v w _ _ h
        have h₁ : s.time v - m (x, v) ≤ M := hM ⟨(x, v), ⟨w, h⟩, rfl⟩
        have h₂ : m (x, v) ≤ w := (hm (x, v) ⟨w, h⟩).2 h
        have := (le_max_left M s.now).trans_lt ht
        grind
      closed := by
        rintro x y w ⟨_, hx⟩ hy h hw
        exact ⟨hy, hB.weaken (hB.trans hx h) (by simpa using hw)⟩
      nonneg := by
        rintro x y w ⟨_, hx⟩ ⟨hy, hy'⟩ h
        simpa using hB.nonneg (hB.trans (hB.trans hx h) (hback y hy hy')) }

/-- While an executable time-point waits, there is a safe decision. -/
private theorem exists_isDecision [Finite V] [Nontrivial G] (hB : N.IsDerivedBound B) {ω : K → G}
    {s : State V G} (hs : N.Safe B ω s) (hW : ∃ x, s.Waiting N x) :
    ∃ t X, N.IsDecision B s t X := by
  by_cases hd : ∃ u x w, u ∈ s.done ∧ s.Waiting N x ∧ B (s.pending N) u x w
  · exact exists_isDecision_of_deadline hB hs hd
  · push Not at hd
    exact exists_isDecision_of_no_deadline hB hW hd

/-! ### One step of execution -/

open Classical in
/-- The decision in a state. It does not depend on the situation. -/
private noncomputable def decision (N : STNU V K G) (B : Set K → V → V → G → Prop)
    (s : State V G) : G × Set V :=
  if h : ∃ p : G × Set V, N.IsDecision B s p.1 p.2 then h.choose else (0, ∅)

/-- The link `k` ends at time `m` if nothing else happens before. -/
private def EndsAt (N : STNU V K G) (ω : K → G) (s : State V G) (k : K) (m : G) : Prop :=
  N.tgt k ∉ s.done ∧ N.act k ∈ s.done ∧ s.time (N.act k) + ω k = m

/-- The times at which something would happen next. -/
private def events (N : STNU V K G) (B : Set K → V → V → G → Prop) (ω : K → G) (s : State V G) :
    Set G :=
  {m | ((N.decision B s).2.Nonempty ∧ m = (N.decision B s).1) ∨ ∃ k, N.EndsAt ω s k m}

/-- The time-points executed at time `m`. -/
private def fired (N : STNU V K G) (B : Set K → V → V → G → Prop) (ω : K → G) (s : State V G)
    (m : G) : Set V :=
  {v | (m = (N.decision B s).1 ∧ v ∈ (N.decision B s).2) ∨ ∃ k, N.tgt k = v ∧ N.EndsAt ω s k m}

open Classical in
/-- The state after the executions at time `m`. -/
private noncomputable def advance (N : STNU V K G) (B : Set K → V → V → G → Prop) (ω : K → G)
    (s : State V G) (m : G) : State V G :=
  ⟨s.done ∪ N.fired B ω s m, fun v => if v ∈ N.fired B ω s m then m else s.time v, m⟩

open Classical in
/-- Execution up to and including the next event. -/
private noncomputable def step (N : STNU V K G) (B : Set K → V → V → G → Prop) (ω : K → G)
    (s : State V G) : State V G :=
  if h : ∃ m, IsLeast (N.events B ω s) m then N.advance B ω s h.choose else s

omit [IsOrderedAddMonoid G] in
private theorem step_eq {ω : K → G} {s : State V G} {m : G} (h : IsLeast (N.events B ω s) m) :
    N.step B ω s = N.advance B ω s m := by
  have h' : ∃ m, IsLeast (N.events B ω s) m := ⟨m, h⟩
  rw [step, dite_eq_left h', h'.choose_spec.unique h]

omit [IsOrderedAddMonoid G] in
private theorem isDecision_of_mem {s : State V G} {x : V} (hx : x ∈ (N.decision B s).2) :
    N.IsDecision B s (N.decision B s).1 (N.decision B s).2 := by
  unfold decision at hx ⊢
  split at hx
  · rename_i h
    simp only [h, dite_true]
    exact h.choose_spec
  · simp at hx

private theorem isDecision_of_waiting [Finite V] [Nontrivial G] (hB : N.IsDerivedBound B)
    {ω : K → G} {s : State V G} (hs : N.Safe B ω s) {x : V} (hx : s.Waiting N x) :
    N.IsDecision B s (N.decision B s).1 (N.decision B s).2 := by
  obtain ⟨t, X, h⟩ := exists_isDecision hB hs ⟨x, hx⟩
  have h' : ∃ p : G × Set V, N.IsDecision B s p.1 p.2 := ⟨(t, X), h⟩
  unfold decision
  simp only [h', dite_true]
  exact h'.choose_spec

omit [IsOrderedAddMonoid G] in
private theorem notMem_done_of_fired {ω : K → G} {s : State V G} {m : G} {v : V}
    (h : v ∈ N.fired B ω s m) : v ∉ s.done := by
  rcases h with ⟨_, h⟩ | ⟨k, rfl, h⟩
  · exact ((isDecision_of_mem h).waiting h).1
  · exact h.1

omit [IsOrderedAddMonoid G] in
private theorem time_advance_of_done {ω : K → G} {s : State V G} {m : G} {v : V}
    (h : v ∈ s.done) : (N.advance B ω s m).time v = s.time v := by
  have h' : v ∉ N.fired B ω s m := fun h' => notMem_done_of_fired h' h
  simp [advance, h']

omit [IsOrderedAddMonoid G] in
private theorem time_advance_of_fired {ω : K → G} {s : State V G} {m : G} {v : V}
    (h : v ∈ N.fired B ω s m) : (N.advance B ω s m).time v = m := by
  classical
  simp [advance, h]

omit [IsOrderedAddMonoid G] in
private theorem pending_advance_subset {ω : K → G} (s : State V G) (m : G) :
    (N.advance B ω s m).pending N ⊆ s.pending N := fun _ hk h => hk (.inl h)

/-- A link that ends now was activated between its bounds ago. -/
private theorem ends_at {ω : K → G} (hω : N.IsSituation ω) {s : State V G} {m : G} {k : K}
    (hk : N.EndsAt ω s k m) :
    s.time (N.act k) + N.lower k ≤ m ∧ m ≤ s.time (N.act k) + N.upper k := by
  obtain ⟨_, _, h⟩ := hk
  have := hω k
  exact ⟨by grind, by grind⟩

omit [IsOrderedAddMonoid G] in
/-- A nonpositive bound out of a link that ends now, moved to its activation. -/
private theorem back (hB : N.IsDerivedBound B) {ω : K → G} {s : State V G} {m : G} {k : K}
    {v : V} {w : G} (hk : N.EndsAt ω s k m)
    (h : B ((N.advance B ω s m).pending N) (N.tgt k) v w) (hw : w ≤ 0) (hv : N.tgt k ≠ v) :
    B (s.pending N) (N.act k) v (N.lower k + w) :=
  hB.mono (pending_advance_subset s m)
    (hB.reduce h (fun h => h (.inr (.inr ⟨k, rfl, hk⟩))) hw hv)

omit [IsOrderedAddMonoid G] in
/-- A bound into a link that ends now, moved to its activation. -/
private theorem forth (hB : N.IsDerivedBound B) {ω : K → G} {s : State V G} {m : G} {k : K}
    {u : V} {w : G} (hk : N.EndsAt ω s k m) (h : B (s.pending N) u (N.tgt k) w) :
    B (s.pending N) u (N.act k) (w + -N.upper k) :=
  hB.trans h (hB.upper (S := s.pending N) hk.1)

/-- After a step, the derived bounds hold among executed time-points. -/
private theorem Safe.bound_advance (hB : N.IsDerivedBound B) {ω : K → G}
    (hω : N.IsSituation ω) {s : State V G} (hs : N.Safe B ω s) {m : G} (hnow : s.now < m)
    {u v : V} {w : G} (hu : u ∈ (N.advance B ω s m).done) (hv : v ∈ (N.advance B ω s m).done)
    (p : B ((N.advance B ω s m).pending N) u v w) :
    (N.advance B ω s m).time v ≤ (N.advance B ω s m).time u + w := by
  have p' := hB.mono (pending_advance_subset s m) p
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · rw [time_advance_of_done hu, time_advance_of_done hv]
    exact hs.bound hu hv p'
  · rw [time_advance_of_done hu, time_advance_of_fired hv]
    rcases hv with ⟨rfl, hv⟩ | ⟨k, rfl, hk⟩
    · have hd := isDecision_of_mem hv
      exact hd.le hu (hd.waiting hv) p'
    · have := hs.bound hu hk.2.1 (forth hB hk p')
      have := (ends_at hω hk).2
      grind
  · rw [time_advance_of_fired hu, time_advance_of_done hv]
    rcases hu with ⟨rfl, hu⟩ | ⟨k, rfl, hk⟩
    · exact (isDecision_of_mem hu).ge hu hv p'
    · have hle := hs.le_now hv
      rcases le_or_gt w 0 with hw | hw
      · have := hs.bound hk.2.1 hv (back hB hk p hw fun h => hk.1 (h ▸ hv))
        have := (ends_at hω hk).1
        grind
      · grind
  · rw [time_advance_of_fired hu, time_advance_of_fired hv]
    refine le_add_of_nonneg_right (not_lt.mp fun hw => ?_)
    rcases hu with ⟨hmt, hu⟩ | ⟨k, rfl, hk⟩ <;> rcases hv with ⟨hmt', hv⟩ | ⟨j, rfl, hj⟩
    · exact ((isDecision_of_mem hu).nonneg hu hv p').not_gt hw
    · have := (isDecision_of_mem hu).ge hu hj.2.1 (forth hB hj p')
      have := (ends_at hω hj).2
      grind
    · have hd := isDecision_of_mem hv
      have hne : N.tgt k ≠ v := fun h => (hd.waiting hv).2 ⟨k, h⟩
      have := hd.le hk.2.1 (hd.waiting hv) (back hB hk p hw.le hne)
      have := (ends_at hω hk).1
      grind
    · by_cases hkj : N.tgt k = N.tgt j
      · rw [hkj] at p
        exact (hB.nonneg p).not_gt hw
      · have := hs.bound hk.2.1 hj.2.1 (forth hB hj (back hB hk p hw.le hkj))
        have := (ends_at hω hk).1
        have := (ends_at hω hj).2
        grind

/-- After a step, no deadline has passed. -/
private theorem Safe.ahead_advance [Finite V] [Nontrivial G] (hB : N.IsDerivedBound B)
    {ω : K → G} (hω : N.IsSituation ω) {s : State V G} (hs : N.Safe B ω s) {m : G}
    (hm : IsLeast (N.events B ω s) m) {u x : V} {w : G} (hu : u ∈ (N.advance B ω s m).done)
    (hx : (N.advance B ω s m).Waiting N x) (p : B ((N.advance B ω s m).pending N) u x w) :
    (N.advance B ω s m).now < (N.advance B ω s m).time u + w := by
  have p' := hB.mono (pending_advance_subset s m) p
  have hx' : s.Waiting N x := ⟨fun h => hx.1 (.inl h), hx.2⟩
  have hd := isDecision_of_waiting hB hs hx'
  have hmt : m ≤ (N.decision B s).1 := hm.2 (.inl ⟨hd.nonempty, rfl⟩)
  have strict : ∀ {u w}, u ∈ s.done → B (s.pending N) u x w → m < s.time u + w := by
    intro u w hu p
    refine lt_of_le_of_ne (hmt.trans (hd.le hu hx' p)) fun h => hx.1 (.inr (.inl ⟨?_, ?_⟩))
    · exact hmt.antisymm (h ▸ hd.le hu hx' p)
    · exact hd.mem hu hx' p (le_antisymm (h ▸ hmt) (hd.le hu hx' p))
  change m < _
  rcases hu with hu | hu
  · rw [time_advance_of_done hu]
    exact strict hu p'
  · rw [time_advance_of_fired hu]
    refine lt_add_of_pos_right _ (not_le.mp fun hw => ?_)
    rcases hu with ⟨hmt', hu⟩ | ⟨k, rfl, hk⟩
    · exact hx.1 (.inr (.inl ⟨hmt', hd.closed hu hx' p' hw⟩))
    · have := strict hk.2.1 (back hB hk p hw fun h => hx.2 ⟨k, h⟩)
      have := (ends_at hω hk).1
      grind

/-- **A step is safe.** -/
private theorem Safe.advance [Finite V] [Nontrivial G] (hB : N.IsDerivedBound B)
    (hN : N.WellFormed) {ω : K → G} (hω : N.IsSituation ω) {s : State V G} (hs : N.Safe B ω s)
    {m : G} (hm : IsLeast (N.events B ω s) m) : N.Safe B ω (N.advance B ω s m) := by
  have hnow : s.now < m := by
    rcases hm.1 with ⟨⟨x, hx⟩, rfl⟩ | ⟨k, h₁, h₂, rfl⟩
    · exact (isDecision_of_mem hx).lt
    · exact hs.active h₁ h₂
  constructor
  case bound => exact hs.bound_advance hB hω hnow
  case ahead => exact hs.ahead_advance hB hω hm
  case link =>
    rintro k (hk | hk)
    · obtain ⟨h₁, h₂⟩ := hs.link hk
      exact ⟨.inl h₁, by rw [time_advance_of_done hk, time_advance_of_done h₁, h₂]⟩
    · rw [time_advance_of_fired hk]
      rcases hk with ⟨_, hk⟩ | ⟨j, hj, hk⟩
      · exact absurd ⟨k, rfl⟩ ((isDecision_of_mem hk).waiting hk).2
      · obtain rfl := hN.tgt_injective hj
        exact ⟨.inl hk.2.1, by rw [time_advance_of_done hk.2.1, hk.2.2]⟩
  case active =>
    intro k hk ha
    have hk' : N.tgt k ∉ s.done := fun h => hk (.inl h)
    change m < _
    rcases ha with ha | ha
    · rw [time_advance_of_done ha]
      exact lt_of_le_of_ne (hm.2 (.inr ⟨k, hk', ha, rfl⟩)) fun h =>
        hk (.inr (.inr ⟨k, rfl, hk', ha, h.symm⟩))
    · rw [time_advance_of_fired ha]
      exact lt_add_of_pos_right _ ((hN.lower_pos k).trans_le (hω k).1)
  case le_now =>
    rintro u (hu | hu)
    · rw [time_advance_of_done hu]
      exact (hs.le_now hu).trans hnow.le
    · rw [time_advance_of_fired hu]
      exact le_rfl

/-- Something happens next until everything is executed. -/
private theorem exists_isLeast_events [Finite V] [Finite K] [Nontrivial G]
    (hB : N.IsDerivedBound B) (hN : N.WellFormed) {ω : K → G} {s : State V G}
    (hs : N.Safe B ω s) (h : s.done ≠ Set.univ) : ∃ m, IsLeast (N.events B ω s) m := by
  have hfin : (N.events B ω s).Finite := by
    refine ((Set.finite_singleton (N.decision B s).1).union
      (Set.finite_range fun k => s.time (N.act k) + ω k)).subset ?_
    rintro m (⟨_, rfl⟩ | ⟨k, _, _, rfl⟩)
    · exact .inl rfl
    · exact .inr ⟨k, rfl⟩
  suffices hne : (N.events B ω s).Nonempty by
    obtain ⟨m, hm, hmin⟩ := Set.exists_min_image _ id hfin hne
    exact ⟨m, hm, hmin⟩
  by_cases hW : ∃ x, s.Waiting N x
  · obtain ⟨x, hx⟩ := hW
    exact ⟨_, .inl ⟨(isDecision_of_waiting hB hs hx).nonempty, rfl⟩⟩
  · -- some link is active: otherwise the upper-case edges have a negative loop
    let r : V → V → Prop := fun y x => ∃ w < 0, B Set.univ x y w
    have : IsTrans V r := ⟨fun a b c ⟨w, hw, h⟩ ⟨w', hw', h'⟩ =>
      ⟨w' + w, add_neg hw' hw, hB.trans h' h⟩⟩
    have : Std.Irrefl r := ⟨fun a ⟨w, hw, h⟩ => (hB.nonneg h).not_gt hw⟩
    obtain ⟨x, hx, hmin⟩ := (Finite.wellFounded_of_trans_of_irrefl r).has_min s.doneᶜ
      (Set.nonempty_compl.mpr h)
    obtain ⟨k, rfl⟩ : N.IsContingent x := by
      by_contra hc
      exact hW ⟨x, hx, hc⟩
    refine ⟨_, .inr ⟨k, hx, ?_, rfl⟩⟩
    by_contra ha
    exact hmin _ ha ⟨-N.upper k,
      neg_neg_iff_pos.mpr ((hN.lower_pos k).trans_le (hN.lower_le_upper k)),
      hB.upper (Set.mem_univ k)⟩

/-! ### Runs -/

/-- The state after `n` steps. -/
private noncomputable def run (N : STNU V K G) (B : Set K → V → V → G → Prop) (ω : K → G) :
    ℕ → State V G
  | 0 => ⟨∅, 0, 0⟩
  | n + 1 => N.step B ω (run N B ω n)

omit [IsOrderedAddMonoid G] in
private theorem run_succ (ω : K → G) (n : ℕ) :
    N.run B ω (n + 1) = N.step B ω (N.run B ω n) := rfl

omit [IsOrderedAddMonoid G] in
private theorem run_succ_of_done {ω : K → G} {n : ℕ} {v : V} (h : v ∈ (N.run B ω n).done) :
    v ∈ (N.run B ω (n + 1)).done ∧
      (N.run B ω (n + 1)).time v = (N.run B ω n).time v := by
  by_cases h' : ∃ m, IsLeast (N.events B ω (N.run B ω n)) m
  · obtain ⟨m, hm⟩ := h'
    rw [run_succ, step_eq hm]
    exact ⟨.inl h, time_advance_of_done h⟩
  · rw [run_succ, step, dite_eq_right h']
    exact ⟨h, rfl⟩

omit [IsOrderedAddMonoid G] in
private theorem run_of_done {ω : K → G} {n m : ℕ} (hnm : n ≤ m) {v : V}
    (h : v ∈ (N.run B ω n).done) :
    v ∈ (N.run B ω m).done ∧ (N.run B ω m).time v = (N.run B ω n).time v := by
  induction m, hnm using Nat.le_induction with
  | base => exact ⟨h, rfl⟩
  | succ m _ ih =>
    have := run_succ_of_done ih.1
    exact ⟨this.1, this.2.trans ih.2⟩

private theorem safe_run [Finite V] [Nontrivial G]
    (hB : N.IsDerivedBound B) (hN : N.WellFormed) {ω : K → G} (hω : N.IsSituation ω) (n : ℕ) :
    N.Safe B ω (N.run B ω n) := by
  induction n with
  | zero => constructor <;> simp [run]
  | succ n ih =>
    by_cases h : ∃ m, IsLeast (N.events B ω (N.run B ω n)) m
    · obtain ⟨m, hm⟩ := h
      rw [run_succ, step_eq hm]
      exact ih.advance hB hN hω hm
    · rwa [run_succ, step, dite_eq_right h]

private theorem done_run_card [Finite V] [Finite K] [Nontrivial G]
    (hB : N.IsDerivedBound B) (hN : N.WellFormed) {ω : K → G} (hω : N.IsSituation ω) :
    (N.run B ω (Nat.card V)).done = Set.univ := by
  have key : ∀ n, (N.run B ω n).done = Set.univ ∨ n ≤ (N.run B ω n).done.ncard := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      by_cases h : (N.run B ω n).done = Set.univ
      · exact .inl (Set.eq_univ_of_forall fun v => (run_succ_of_done (h ▸ Set.mem_univ v)).1)
      · obtain ⟨m, hm⟩ := exists_isLeast_events hB hN (safe_run hB hN hω n) h
        obtain ⟨v, hv⟩ : (N.fired B ω (N.run B ω n) m).Nonempty := by
          rcases hm.1 with ⟨⟨x, hx⟩, h⟩ | ⟨k, hk⟩
          · exact ⟨x, .inl ⟨h, hx⟩⟩
          · exact ⟨_, .inr ⟨k, rfl, hk⟩⟩
        refine .inr ((ih.resolve_left h).trans_lt (Set.ncard_lt_ncard ?_ (Set.toFinite _)))
        rw [run_succ, step_eq hm]
        exact ⟨Set.subset_union_left, fun h => notMem_done_of_fired hv (h (.inr hv))⟩
  rcases key (Nat.card V) with h | h
  · exact h
  · exact Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by rwa [Set.ncard_univ])

/-- What is not executed by a step is executed after it. -/
private theorem now_lt_of_notMem [Finite V] [Finite K] [Nontrivial G]
    (hB : N.IsDerivedBound B) (hN : N.WellFormed) {ω : K → G} (hω : N.IsSituation ω)
    {n m : ℕ} (hnm : n ≤ m) {v : V} (h : v ∉ (N.run B ω n).done)
    (h' : v ∈ (N.run B ω m).done) : (N.run B ω n).now < (N.run B ω m).time v := by
  have hmono : ∀ n, (N.run B ω n).done ≠ Set.univ → ∃ m, IsLeast (N.events B ω (N.run B ω n)) m ∧
      (N.run B ω n).now < m := by
    intro n hn
    obtain ⟨m, hm⟩ := exists_isLeast_events hB hN (safe_run hB hN hω n) hn
    refine ⟨m, hm, ?_⟩
    rcases hm.1 with ⟨⟨x, hx⟩, rfl⟩ | ⟨k, h₁, h₂, rfl⟩
    · exact (isDecision_of_mem hx).lt
    · exact (safe_run hB hN hω n).active h₁ h₂
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  clear hnm
  induction d generalizing n with
  | zero => exact absurd h' h
  | succ d ih =>
    obtain ⟨m, hm, hlt⟩ := hmono n fun hu => h (hu ▸ Set.mem_univ v)
    have hr : N.run B ω (n + 1) = N.advance B ω (N.run B ω n) m := by rw [run_succ, step_eq hm]
    have hnow : (N.run B ω (n + 1)).now = m := by rw [hr]; rfl
    by_cases hv : v ∈ (N.run B ω (n + 1)).done
    · rw [(run_of_done (m := n + (d + 1)) (by omega) hv).2]
      rw [hr] at hv ⊢
      rcases hv with hv | hv
      · exact absurd hv h
      · rwa [time_advance_of_fired hv]
    · have := ih (n := n + 1) hv (by convert h' using 3; omega)
      rw [hnow] at this
      have e : n + 1 + d = n + (d + 1) := by omega
      rw [e] at this
      exact hlt.trans this

/-! ### The strategy -/

/-- The schedule obtained by executing the network. -/
private noncomputable def strategy (N : STNU V K G) (B : Set K → V → V → G → Prop) (ω : K → G) :
    V → G := (N.run B ω (Nat.card V)).time

private theorem isViable_strategy [Finite V] [Finite K] [Nontrivial G] (hB : N.IsDerivedBound B)
    (hN : N.WellFormed) : N.IsViable (N.strategy B) where
  follows ω hω k := ((safe_run hB hN hω _).link
    (by rw [done_run_card hB hN hω]; exact Set.mem_univ _)).2
  meets ω hω i j := by
    cases h : N.req i j with
    | top => simp
    | coe w =>
      have hu := done_run_card hB hN hω
      exact_mod_cast (safe_run hB hN hω _).bound (hu ▸ Set.mem_univ i) (hu ▸ Set.mem_univ j)
        (hB.requirement _ h)

omit [IsOrderedAddMonoid G] in
private theorem strategy_eq {ω : K → G} {n : ℕ} (hn : n ≤ Nat.card V) {v : V}
    (hv : v ∈ (N.run B ω n).done) : N.strategy B ω v = (N.run B ω n).time v :=
  (run_of_done hn hv).2

/-- Two runs that agree so far, in situations with the same observations before the time of `x`,
agree after one more step, or `x` is executed in it at the same time in both. -/
private theorem run_succ_eq_or [Finite V] [Finite K] [Nontrivial G] (hB : N.IsDerivedBound B)
    (hN : N.WellFormed) {ω₁ ω₂ : K → G} (h₁ : N.IsSituation ω₁) (h₂ : N.IsSituation ω₂) {x : V}
    (hx : ¬ N.IsContingent x)
    (obs : ∀ k, N.strategy B ω₁ (N.tgt k) < N.strategy B ω₁ x ∨
      N.strategy B ω₂ (N.tgt k) < N.strategy B ω₁ x → ω₁ k = ω₂ k)
    {n : ℕ} (hn : n + 1 ≤ Nat.card V) (heq : N.run B ω₁ n = N.run B ω₂ n)
    (hxd : x ∉ (N.run B ω₁ n).done) :
    N.run B ω₁ (n + 1) = N.run B ω₂ (n + 1) ∨
      (x ∈ (N.run B ω₂ (n + 1)).done ∧
        (N.run B ω₂ (n + 1)).time x = N.strategy B ω₁ x) := by
  have hc₁ := done_run_card hB hN h₁
  have hn' : n ≤ Nat.card V := by omega
  set t := N.strategy B ω₁ x with ht
  have hne : (N.run B ω₁ n).done ≠ Set.univ := fun h => hxd (h ▸ Set.mem_univ x)
  obtain ⟨m₁, hm₁⟩ := exists_isLeast_events hB hN (safe_run hB hN h₁ n) hne
  have hlink : ∀ {k}, N.tgt k ∉ (N.run B ω₁ n).done → N.act k ∈ (N.run B ω₁ n).done →
      N.strategy B ω₁ (N.tgt k) = (N.run B ω₁ n).time (N.act k) + ω₁ k ∧
      N.strategy B ω₂ (N.tgt k) = (N.run B ω₁ n).time (N.act k) + ω₂ k := by
    intro k _ ha
    rw [(isViable_strategy hB hN).follows ω₁ h₁, (isViable_strategy hB hN).follows ω₂ h₂,
      strategy_eq hn' ha, strategy_eq hn' (heq ▸ ha), heq]
    exact ⟨rfl, rfl⟩
  have hr₁ : N.run B ω₁ (n + 1) = N.advance B ω₁ (N.run B ω₁ n) m₁ := by
    rw [run_succ, step_eq hm₁]
  by_cases hxd' : x ∈ (N.run B ω₁ (n + 1)).done
  · -- `x` is executed in this step
    have hxf : x ∈ N.fired B ω₁ (N.run B ω₁ n) m₁ := by
      rw [hr₁] at hxd'
      exact hxd'.resolve_left hxd
    have hmt : m₁ = t := by
      rw [ht, strategy_eq hn hxd', hr₁, time_advance_of_fired hxf]
    rcases hxf with ⟨hm, hxX⟩ | ⟨k, hk, _⟩
    · have hm₂ : IsLeast (N.events B ω₂ (N.run B ω₂ n)) m₁ := by
        rw [← heq]
        refine ⟨.inl ⟨⟨x, hxX⟩, hm⟩, ?_⟩
        rintro m (⟨_, rfl⟩ | ⟨k, hk₁, hk₂, rfl⟩)
        · exact hm.le
        · by_contra hlt
          rw [not_le] at hlt
          have e := obs k (.inr (by rw [(hlink hk₁ hk₂).2, ← hmt]; exact hlt))
          rw [← e] at hlt
          exact hlt.not_ge (hm₁.2 (.inr ⟨k, hk₁, hk₂, rfl⟩))
      have hf : x ∈ N.fired B ω₂ (N.run B ω₂ n) m₁ := .inl (heq ▸ ⟨hm, hxX⟩)
      refine .inr ?_
      rw [run_succ, step_eq hm₂]
      exact ⟨.inr hf, by rw [time_advance_of_fired hf, hmt]⟩
    · exact absurd ⟨k, hk⟩ hx
  · -- `x` is executed later, so both runs observe the same
    have hlt : m₁ < t := by
      have := now_lt_of_notMem hB hN h₁ hn hxd' (hc₁ ▸ Set.mem_univ x)
      rwa [hr₁] at this
    have ends : ∀ k m, m ≤ m₁ →
        (N.EndsAt ω₁ (N.run B ω₁ n) k m ↔ N.EndsAt ω₂ (N.run B ω₁ n) k m) := by
      intro k m hm
      refine and_congr_right fun hk₁ => and_congr_right fun hk₂ => ?_
      constructor <;> intro h
      · rw [← obs k (.inl (by rw [(hlink hk₁ hk₂).1, h]; exact hm.trans_lt hlt)), h]
      · rw [obs k (.inr (by rw [(hlink hk₁ hk₂).2, h]; exact hm.trans_lt hlt)), h]
    have hm₂ : IsLeast (N.events B ω₂ (N.run B ω₂ n)) m₁ := by
      rw [← heq]
      constructor
      · exact hm₁.1.imp id fun ⟨k, hk⟩ => ⟨k, (ends k m₁ le_rfl).mp hk⟩
      · rintro m (h | ⟨k, hk⟩)
        · exact hm₁.2 (.inl h)
        · by_contra hlt'
          exact hlt' (hm₁.2 (.inr ⟨k, (ends k m (not_le.mp hlt').le).mpr hk⟩))
    have hf : N.fired B ω₁ (N.run B ω₁ n) m₁ = N.fired B ω₂ (N.run B ω₁ n) m₁ := by
      ext v
      simp only [fired, Set.mem_ofPred_eq, ends _ m₁ le_rfl]
    refine .inl ?_
    rw [hr₁, run_succ, step_eq hm₂, ← heq, advance, advance, hf]

private theorem isDynamic_strategy [Finite V] [Finite K] [Nontrivial G] (hB : N.IsDerivedBound B)
    (hN : N.WellFormed) : N.IsDynamic (N.strategy B) := by
  intro ω₁ ω₂ h₁ h₂ x hx hist
  have hv := isViable_strategy hB hN
  set t := N.strategy B ω₁ x with ht
  -- a link that ends before `t` in one situation has the same duration in the other
  have obs : ∀ k, N.strategy B ω₁ (N.tgt k) < t ∨ N.strategy B ω₂ (N.tgt k) < t →
      ω₁ k = ω₂ k := by
    rintro k (h | h)
    · have := hist ▸ (hv.mem_history h₁).mpr ⟨Reaction.seen_delayed.mpr h, rfl⟩
      exact ((hv.mem_history h₂).mp this).2.symm
    · have := hist.symm ▸ (hv.mem_history h₂).mpr ⟨Reaction.seen_delayed.mpr h, rfl⟩
      exact ((hv.mem_history h₁).mp this).2
  have key : ∀ n ≤ Nat.card V, N.run B ω₁ n = N.run B ω₂ n ∨
      (x ∈ (N.run B ω₂ n).done ∧ (N.run B ω₂ n).time x = t) := by
    intro n hn
    induction n with
    | zero => exact .inl rfl
    | succ n ih =>
      rcases ih (by omega) with heq | ⟨h, h'⟩
      · by_cases hxd : x ∈ (N.run B ω₁ n).done
        · have := run_succ_of_done (heq ▸ hxd)
          exact .inr ⟨this.1, by rw [this.2, ← heq, ← strategy_eq (by omega) hxd]⟩
        · exact run_succ_eq_or hB hN h₁ h₂ hx obs hn heq hxd
      · have := run_succ_of_done h
        exact .inr ⟨this.1, this.2.trans h'⟩
  rcases key _ le_rfl with h | ⟨_, h⟩
  · rw [ht, strategy, strategy, h]
  · exact h.symm

/-- A well-formed network with derived bounds is dynamically controllable. -/
theorem IsDerivedBound.isDynamicallyControllable [Finite V] (hB : N.IsDerivedBound B)
    (hN : N.WellFormed) : N.IsDynamicallyControllable := by
  have := Finite.of_injective N.tgt hN.tgt_injective
  rcases subsingleton_or_nontrivial G with hG | hG
  · refine ⟨fun _ _ => 0, ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ _ i j => ?_⟩,
      fun _ _ _ _ _ _ _ => rfl⟩
    cases h : N.req i j with
    | top => simp
    | coe w => rw [Subsingleton.elim w 0]; simp
  · exact ⟨N.strategy B, isViable_strategy hB hN, isDynamic_strategy hB hN⟩

/-- **The fundamental theorem of simple temporal networks with uncertainty**
([Hunsberger2016][Hunsberger2016], Theorem 9, (1) ⇔ (2)): a well-formed network with finitely
many time-points is dynamically controllable if and only if it has no semi-reducible negative
loop. Times may lie in any linearly ordered commutative group. -/
theorem isDynamicallyControllable_iff_not_hasSRNLoop [Finite V] (hN : N.WellFormed) :
    N.IsDynamicallyControllable ↔ ¬ N.HasSRNLoop := by
  refine ⟨fun h h' => not_isDynamicallyControllable_of_hasSRNLoop hN h' h, fun h => ?_⟩
  obtain ⟨B, hB⟩ := exists_isDerivedBound hN h
  exact hB.isDynamicallyControllable hN

/-! ### Examples

A link from `0` to `1` takes between `1` and `3` units, and `2` is executable. -/

/-- The time-point `2` must come at or after `1`, and at most `w` after it. -/
private def follow (w : ℤ) : STNU (Fin 3) Unit ℤ where
  req i j := if i = 2 ∧ j = 1 then (0 : ℤ) else if i = 1 ∧ j = 2 then w else ⊤
  act _ := 0
  tgt _ := 1
  lower _ := 1
  upper _ := 3

private theorem wellFormed_follow (w : ℤ) : (follow w).WellFormed :=
  ⟨by simp [follow], by simp [follow], fun _ _ _ => rfl⟩

/-- One unit of slack is enough: execute `2` one unit after observing `1`. -/
private example : (follow 1).IsDynamicallyControllable := by
  let σ : (Unit → ℤ) → Fin 3 → ℤ := fun ω i => if i = 1 then ω () else if i = 2 then ω () + 1 else 0
  have hσ : (follow 1).IsViable σ := by
    refine ⟨fun ω _ k => by simp [follow, σ], fun ω _ i j => ?_⟩
    fin_cases i <;> fin_cases j <;> simp [follow, σ]
    norm_cast
    omega
  refine ⟨σ, hσ, fun ω₁ ω₂ h₁ h₂ x hx h => ?_⟩
  fin_cases x
  · rfl
  · exact absurd ⟨(), rfl⟩ hx
  · have h' : ((), ω₁ ()) ∈ (follow 1).history (σ ω₁) (σ ω₁ 2) :=
      (hσ.mem_history h₁).mpr ⟨by simp [follow, σ], rfl⟩
    have h' : ((), ω₁ ()) ∈ (follow 1).history (σ ω₂) (σ ω₁ 2) := h ▸ h'
    simpa [σ] using ((hσ.mem_history h₂).mp h').2.symm

/-- Without slack the agent would have to react at once: the loop `2 → 1 → 0 → 1 → 2` has length
`0 - 3 + 1 + 0`, and its lower-case edge reduces with the last edge. -/
private example : ¬ (follow 0).IsDynamicallyControllable := by
  rw [isDynamicallyControllable_iff_not_hasSRNLoop (wellFormed_follow 0), not_not]
  refine ⟨2, [⟨2, .ordinary, 0, 1⟩, ⟨1, .upper (), -3, 0⟩, ⟨0, .lower (), 1, 1⟩,
    ⟨1, .ordinary, 0, 2⟩], ⟨rfl, .requirement (by simp [follow]), rfl, .upper (N := follow 0) (),
      rfl, .lower (N := follow 0) (), rfl, .requirement (by simp [follow]), rfl⟩,
    ⟨[⟨2, .ordinary, 0, 1⟩, ⟨1, .upper (), -3, 0⟩, ⟨0, .ordinary, 1 + 0, 2⟩],
      .single ⟨[_, _], ⟨[_, _], [_]⟩, [],
        ⟨_, rfl, .lowerCase _ _ _ _ _ _ le_rfl fun _ => by decide⟩, rfl, rfl⟩, by simp⟩, ?_⟩
  simp [ArcGraph.walkWeight, edgeGraph]

/-- A link may start at the end of another, and its bounds may agree: `1` comes one unit after `0`,
`2` comes two units after `1`, and `2` must come three units after `0`. -/
private example : (⟨fun i j => if i = 0 ∧ j = 2 then (3 : ℤ) else if i = 2 ∧ j = 0 then (-3 : ℤ)
    else ⊤, ![0, 1], ![1, 2], ![1, 2], ![1, 2]⟩ : STNU (Fin 3) (Fin 2) ℤ).IsDynamicallyControllable
    := by
  refine ⟨fun ω => ![0, ω 0, ω 0 + ω 1], ⟨fun ω _ k => ?_, fun ω hω i j => ?_⟩,
    fun ω₁ ω₂ _ _ x hx _ => ?_⟩
  · fin_cases k <;> simp
  · have h₀ : ω 0 = 1 := by simpa using le_antisymm (hω 0).2 (hω 0).1
    have h₁ : ω 1 = 2 := by simpa using le_antisymm (hω 1).2 (hω 1).1
    fin_cases i <;> fin_cases j <;> simp [h₀, h₁]
  · fin_cases x
    · rfl
    · exact absurd ⟨0, rfl⟩ hx
    · exact absurd ⟨1, rfl⟩ hx

/-- A link from a time-point to itself cannot be met. -/
private example (hN : N.WellFormed) {k : K} (h : N.act k = N.tgt k) :
    ¬ N.IsDynamicallyControllable := by
  rintro ⟨σ, hv, -⟩
  have := hv.follows N.lower (fun k => ⟨le_rfl, hN.lower_le_upper k⟩) k
  rw [h, left_eq_add] at this
  exact (hN.lower_pos k).ne' this

end Cslib.Algorithms.TemporalNetworks.STNU
