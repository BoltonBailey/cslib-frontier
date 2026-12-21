/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Occurrences

/-!
# Lifting finite-model trips to escape paths on leg-augmented boards

Defines the board round `Decoration.round A v z` on `L.w` whose marks record `Occurs`-witnessed
legs and whose jumps follow strict legs. Lifts moves and final trips from any agreeing finite
`NodeName u` model back to `A.round v z` and proves `Decoration.escape`: from any shore vertex `i`,
there is a budget-`flat (1 + (u.D u.h).step)` trip ending at a dead vertex whose charged vertices
all share a single board place `s ≠ L.w.place i`.

## Main definitions

* `Decoration.round`: `L.w.Round` induced by a decoration `A` and sample `z`, marking vertices
  with an occurring leg and jumping along strict legs.

## Main results

* `Decoration.escape`: for an everywhere-promised decoration `A`, every shore vertex `i` admits a
  trip in `A.round v z` to a dead vertex of budget `flat (1 + (u.D u.h).step)` whose charged
  vertices all lie at a single place `s ≠ L.w.place i`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.LiftTrip` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

namespace Cslib.Polyhedra.Hirsch.Layer.Board.Legs.Decoration

open Naming

variable {u : Dials} {X : Type*} {L : Legs u X} (A : L.Decoration) (v : u.Valid) (z : Sample u)

/-- Board round on `L.w` induced by decoration `A` and sample `z`: marks `(i, d)` whenever a
`d`-leg from `i` hits an occurring vertex, and jumps along strict `L.along` legs. -/
def round : L.w.Round where
  mark i d := ∃ j, L.along i d j ∧ A.Occurs v z j
  middle := by
    rintro i d ⟨j, hj, _⟩
    exact ⟨(L.info _ _ _ hj).1, (L.info _ _ _ hj).2.1⟩
  jump i d j := L.along i d j ∧ j ≠ i
  localJump := by
    rintro i d j ⟨h, hn⟩
    obtain ⟨_, hl, _, he, h'⟩ := L.info _ _ _ h
    exact ⟨hl, he, h'.2.resolve_left hn⟩

variable {A v z} {Q : Network u (NodeName u)} {i : X} {d : Bool}

/-- A mark `(i, d)` in `A.round v z` implies that `L.w.step i d` satisfies `A.Pass v z`. -/
private theorem marked (h : (A.round v z).mark i d) : A.Pass v z (L.w.step i d) :=
  h.elim fun _ ⟨hj, ho⟩ => (L.info _ _ _ hj).2.2.2.2.1 ▸ ho.2.2.2 d

/-- Shorthand for phase-`P u` local agreement between `A.active z.1` and a finite model `Q`
via `A.name z.1`. -/
private def Models (A : L.Decoration) (z : Sample u) (Q : Network u (NodeName u)) :=
  (A.active z.1).Agree Q (A.name z.1) (Naming.P u)

/-- For an everywhere-promised decoration, a mark at `i` in `A.round v z` transfers to a mark at
`A.name z.1 i` in `(Q.done v z.history).round` under radius-`(window u + 2)` agreement. -/
private theorem marks (prom : ∀ i, A.Promised v i) (hq : A.Models z Q (Network.window u + 2) i)
    (h : (A.round v z).mark i d) :
    (Q.done v (Naming.Sample.history z)).round.mark (A.name z.1 i) d := by
  obtain ⟨j, hj, ho⟩ := h
  obtain ⟨hm, hl, _, _, h'⟩ := L.info _ _ _ hj
  apply Q.marks v (show Q.w.Middle (A.name z.1 i) by rwa [Middle, ← hq.1]) (hq.2.1.mp hl)
  intro a ha
  have earn := ho.2.2.1 a ha
  have hp := u.phase_lt a
  unfold Network.accepts
  split
  next eq =>
    subst d
    obtain ⟨eq, hh⟩ := hq.2.2.1 (u.side a) hl
    exact eq ▸ (h'.1 ▸ earn) _ rfl Q (hh.less hp.le (Nat.le_succ _))
  next hn =>
    have eq : d = !(u.side a) := by cases d <;> cases h : u.side a <;> simp_all
    obtain ⟨hl, he⟩ := prom i a z.1 j (eq ▸ hj) earn
    obtain ⟨eq, hh⟩ := hq.2.2.2 a hp
    obtain ⟨eq', hh'⟩ := hh.2.2.1 (u.side a) hl
    exact eq ▸ ⟨hh.2.1.mp hl, eq' ▸ he _ rfl Q (hh'.less hp.le le_rfl)⟩

/-- A single move in `(Q.done v z.history).round` from `A.name z.1 i` lifts to a move in
`A.round v z` from `i` while decreasing the agreement radius by `1`. -/
private theorem lift_move {j : NodeName u} {k : ℕ} (hq : A.Models z Q (k + 1) i)
    (hm : (Q.done v (Naming.Sample.history z)).round.Move (A.name z.1 i) d j) :
    ∃ y, (A.round v z).Move i d y ∧ A.name z.1 y = j ∧ A.Models z Q k y := by
  have hl := hq.2.1.mpr hm.1
  rcases hm.2 with rfl | hj
  · exact ⟨_, (A.round v z).basic hl d, hq.2.2.1 d hl⟩
  obtain ⟨a, ha, hd, he⟩ := Q.final_fits v _ _ _ _ hj
  obtain ⟨hh, ht⟩ := hq.2.2.2 a ha
  have eq : A.name z.1 ((A i).slot a z.1) = j := hh.trans he
  have hn : (A i).slot a z.1 ≠ i := fun h =>
    ((Q.done v z.2.1).round.falls hm).ne (congrArg Q.w.rank (eq.symm.trans (congrArg _ h)))
  exact ⟨_, ⟨hl, .inr ⟨hd.symm ▸ ((A i).valid a z.1).resolve_left hn, hn⟩⟩, eq, ht⟩

/-- A trip in `(Q.done v z.history).round` to a dead vertex whose passing charges stay at place
`s` lifts to a trip in `A.round v z` to a dead vertex with all charges at place `s`. -/
private theorem lift_trip (prom : ∀ i, A.Promised v i) {b : Budget} {x y : NodeName u}
    {path : List (NodeName u)} {s : ℕ}
    (ht : (Q.done v (Naming.Sample.history z)).round.Trip Set.univ x y b path) (dead : ¬Q.w.live y)
    (allow : ∀ g ∈ path, Q.passes v (Naming.Sample.history z) (Naming.Sample.table z) g →
      Q.w.place g = s)
    (he : A.name z.1 i = x) (hq : A.Models z Q (Network.window u + 2 + Network.total u b) i) :
    ∃ j l, ¬L.w.live j ∧ (A.round v z).Trip Set.univ i j b l ∧ ∀ g ∈ l, L.w.place g = s := by
  induction ht generalizing i with
  | nil =>
    exact ⟨i, [], fun hl => dead (he ▸ (hq.cut (show 1 ≤ _ by omega)).2.1.mp hl), .nil, by simp⟩
  | @go x y endpt d b a path hi hm ha ht ih =>
    subst x
    have spend := Network.total_spend (u := u) (Q.w.bound _) ha
    have hh := hq.cut (show Network.window u + 2 + Network.total u a + 1 ≤ _ by omega)
    obtain ⟨j, hj, he, hq'⟩ := lift_move hh hm
    obtain ⟨k, l, hdead, ht, hgood⟩ :=
      ih dead (fun _ h => allow _ (List.mem_append_right _ h)) he hq'
    refine ⟨k, _, hdead, .go (Set.mem_univ _) hj (hh.1.symm ▸ ha) ht, fun g hg => ?_⟩
    rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨hc, rfl⟩ := (A.round v z).charge_mem.mp hg
      obtain ⟨key, hkey⟩ := hh.2.2.1 d hj.1
      exact (hkey.cut (show 1 ≤ _ by omega)).place.trans <| allow _
        (List.mem_append_left _
          ((Q.done v z.2.1).round.charge_mem.mpr ⟨marks prom (hh.cut (by omega)) hc, key⟩))
        ((marked hc).propagate (hkey.cut (by omega)))
    · exact hgood _ hg

open Classical in
/-- Any passing vertex `i` of a promised decoration admits a budget-`flat (u.D u.h).step` trip
in `A.round v z` to a dead vertex whose charged vertices all share `L.w.place i`. -/
private theorem Pass.path (hp : A.Pass v z i) (prom : ∀ i, A.Promised v i) :
    ∃ j l, ¬L.w.live j ∧ (A.round v z).Trip Set.univ i j (flat (u.D u.h).step) l ∧
      ∀ g ∈ l, L.w.place g = L.w.place i := by
  obtain ⟨Q, hq, hh⟩ := hp
  obtain ⟨_, _, hd, ht, ha⟩ :=
    Stage.final_path (Nat.pow_le_pow_right (by linarith [v.base]) (Nat.le_succ _)) hh
  have eq := (hq.cut (show 1 ≤ R u by simp only [R]; omega)).place
  exact lift_trip prom ht hd (fun _ hg hp => (ha _ hg hp).trans eq.symm) rfl
    (hq.cut (Nat.add_le_add_left (Network.total_le u le_rfl) _))

/-- From any shore vertex `i`, a promised decoration yields a budget-`flat (1 + (u.D u.h).step)`
trip in `A.round v z` to a dead vertex whose charged vertices all share a single place
`s ≠ L.w.place i`. -/
theorem escape (prom : ∀ i, A.Promised v i) (z : Sample u) (hi : L.w.Shore d i) :
    ∃ s ≠ L.w.place i, ∃ j l, ¬L.w.live j ∧
      (A.round v z).Trip Set.univ i j (flat (1 + (u.D u.h).step)) l ∧
      ∀ g ∈ l, L.w.place g = s := by
  obtain ⟨l, ⟨j, he, ht⟩, ho⟩ := (A.round v z).spine (Set.mem_univ (L.w.place i)) d
  cases l with
  | nil =>
    exact ⟨L.w.place i + 1, by omega, j, [],
      (he.resolve_right fun h => h.1 (Set.mem_univ _)).2,
      ht.more (fun _ => Nat.le_add_right ..), by simp⟩
  | cons g tail =>
    have hn := ((ho g (by simp)).strict hi).ne'
    obtain ⟨u', _, _, hm, he⟩ := ho g (by simp)
    obtain ⟨k, l, hd, hh, hs⟩ := (he ▸ marked hm).path prom
    exact ⟨L.w.place g, fun e => hn ((L.w.same d _ _).mpr e), k, _, hd,
      (Round.Trip.redirect (pre := []) ht).append hh, by simpa using hs⟩

end Cslib.Polyhedra.Hirsch.Layer.Board.Legs.Decoration
