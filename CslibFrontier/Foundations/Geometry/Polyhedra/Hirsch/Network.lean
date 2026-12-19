/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Stock

/-!
# Ticketed routing networks and the full multi-stage process

Assembles the full `u.h`-stage refinement process on a board of width `u.a ^ u.h` in
[OpenAI2026Hirsch]. Defines `Cslib.Polyhedra.Hirsch.Layer.Board.Network` (a board equipped with
layer-preserving, rank-decreasing ticket slots), one-ticket round refinement `Network.refine`, and
the recursive state `Network.Process` advancing across every history `c : u.History k` up to the
final screened process `Network.done`, proving the same-place pair-passage lower bound
`Cslib.Polyhedra.Hirsch.Layer.Board.Network.pair`.

## Main definitions

* `Cslib.Polyhedra.Hirsch.Layer.Board.Network`: board of width `u.a ^ u.h` together with
  layer-preserving, rank-decreasing ticket routing slots `slot`.
* `Cslib.Polyhedra.Hirsch.Layer.Board.Network.first`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Network.refine`: initial unjumped round and one-ticket
  refinement adding opposite-side slot jumps.
* `Cslib.Polyhedra.Hirsch.Layer.Board.Network.Process`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Network.Process.mid`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Network.Process.last`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Network.Process.succ`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Network.Process.checked`: stage-`k` process bundle and its
  two-ticket advancement and screened rule.
* `Cslib.Polyhedra.Hirsch.Layer.Board.Network.process`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Network.want`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Network.done`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Network.passes`: full recursion to stage `u.h`, per-ticket
  target predicates, final stage-`u.h` process, and final passing predicate.

## Main results

* `Cslib.Polyhedra.Hirsch.Layer.Board.Network.finer`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Network.links`: `Network.refine` produces a finer round
  linked along `u.side a` to `P`.
* `Cslib.Polyhedra.Hirsch.Layer.Board.Network.pair`: any two distinct keys at the same board place
  both pass the final screened rule with probability at least `u.gamma * (u.rate u.h) ^ 2`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Network` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section


namespace Cslib.Polyhedra.Hirsch.Layer.Board

open Classical in
/-- Board of width `u.a ^ u.h` equipped with layer-preserving, rank-decreasing ticket routing
slots. -/
structure Network (u : Dials) (I : Type*) where
  /-- Underlying layered board of width `u.a ^ u.h`. -/
  w : Board I (u.a ^ u.h)
  /-- Routing target `slot a i` assigned to ticket `a` and vertex `i`. -/
  slot : u.Ticket → I → I
  /-- Every ticket slot preserves the board layer of `i`. -/
  same : ∀ a i, w.layer (slot a i) = w.layer i
  /-- Any nontrivial slot jump (`slot a i ≠ i`) occurs at a live vertex `i` and strictly lowers
rank. -/
  jump : ∀ a i, slot a i ≠ i → w.live i ∧ w.rank (slot a i) < w.rank i

namespace Network

variable {u : Dials} {I : Type*} (Q : Network u I)

open Classical in
/-- Initial stage-`0` round marking all live middle vertices with no jumps. -/
def first : Q.w.Round where
  mark i _ := Q.w.Middle i ∧ Q.w.live i
  middle _ _ h := h
  jump _ _ _ := False
  localJump _ _ _ h := h.elim

open Classical in
/-- Refines a round `r` using ticket `a` and predicate `P`, keeping marks consistent with `P` and
adding opposite-side jumps along `Q.slot a`. -/
def refine (r : Q.w.Round) (a : u.Ticket) (P : I → Prop) : Q.w.Round where
  mark i e := r.mark i e ∧ (if e = u.side a then P (Q.w.step i e)
    else Q.w.live (Q.slot a i) ∧ P (Q.w.step (Q.slot a i) (u.side a)))
  middle i e h := r.middle i e h.1
  jump i e j := r.jump i e j ∨ e = !(u.side a) ∧ Q.slot a i = j ∧ j ≠ i
  localJump := by
    rintro i e j (h | ⟨_, rfl, hn⟩)
    · exact r.localJump _ _ _ h
    · exact ⟨(Q.jump a i hn).1, Q.same a i, (Q.jump a i hn).2⟩

open Classical in
/-- One-ticket refinement `Q.refine r a P` is finer than `r`. -/
theorem finer (r : Q.w.Round) (a : u.Ticket) (P : I → Prop) : (Q.refine r a P).Finer r :=
  ⟨fun _ _ h => h.1, fun _ _ _ h => .inl h⟩

open Classical in
/-- One-ticket refinement `Q.refine r a P` links along `u.side a` to predicate `P`. -/
theorem links (r : Q.w.Round) (a : u.Ticket) (P : I → Prop) :
    (Q.refine r a P).Links (u.side a) P := by
  constructor
  · intro i h
    simpa [refine] using h.2
  intro i h
  have hh : Q.w.live (Q.slot a i) ∧ P (Q.w.step (Q.slot a i) (u.side a)) := by simpa using h.2
  have hmid := (r.middle _ _ h.1).1
  refine ⟨Q.slot a i, ?_, by simpa [Board.Middle, Q.same] using hmid, hh⟩
  by_cases he : Q.slot a i = i
  · exact .inl he
  · exact .inr (.inr ⟨rfl, rfl, he⟩)

variable [Fintype I] (v : u.Valid)

open Classical in
/-- Inductive state of the multi-stage construction at stage `k` along history `c : u.History k`,
bundling raw pins, rules, round, and `Board.Stage`. -/
structure Process (k : ℕ) (c : u.History k) where
  /-- Accumulated raw pin family at stage `k`. -/
  raw : (v.coin (I := I)).Raw I
  /-- Current visibility-and-barrier rule at stage `k`. -/
  rule : Coins.Rules raw
  /-- Current refined board round at stage `k`. -/
  round : Q.w.Round
  /-- Stage-`k` invariant in direction `u.east k c`. -/
  stage : Board.Stage u.stamp u k rule round (u.east k c)

namespace Process

variable {Q v} {k : ℕ} {c : u.History k} (g : Q.Process v k c) (hk : k < u.h) (s : u.Scale)
  (b : u.Bin)

open Classical in
/-- Intermediate round refining `g.round` along the scale-color ticket for `s`. -/
def mid := Q.refine g.round (u.ticket hk c s none) (fun i => g.stage.scale v hk i = s)

open Classical in
/-- Final round of the stage-`k` step refining `g.mid` along the dyadic-bin ticket for `b`. -/
def last :=
    Q.refine (g.mid hk s) (u.ticket hk c s (some b)) (fun i => g.stage.pick v hk (g.mid hk s) i = b)

open Classical in
/-- Advances a stage-`k` process `g` to stage `k + 1` along scale color `s` and bin `b`. -/
def succ : Q.Process v (k + 1) ((c, s), b) where
  raw := g.raw.join (v.fresh hk) ((v.fresh_tag hk).separate g.stage.view)
  rule := g.stage.advance v hk (v.foil hk g.stage.rate) (v.fresh_tag hk) (g.mid hk s)
  round := g.last hk s b
  stage := g.stage.next v hk _ _ rfl le_rfl (Q.finer ..) (Q.finer ..) (Q.links ..) (Q.links ..)

open Classical in
/-- Screened stage-`k` rule `Stage.screened u k g.rule g.round (u.east k c)`. -/
def checked := Board.Stage.screened u k g.rule g.round (u.east k c)

end Process

open Classical in
/-- Recursively constructs the `Process` at any stage `k ≤ u.h` and history `c : u.History k`. -/
def process : ∀ k, k ≤ u.h → (c : u.History k) → Q.Process v k c
  | 0, _, _ =>
    ⟨v.atom 0, Coins.Rules.initial _, Q.first, Board.Stage.initial v (v.tagged 0) rfl _ _⟩
  | k + 1, hk, ((prev, sc), b) => (process k (by omega) prev).succ (by omega) sc b

open Classical in
/-- Target vertex predicate associated with each refinement ticket (matching scale color or
dyadic mass bucket). -/
def want : u.Ticket → I → Prop
  | ⟨k, (prev, sc), none⟩, i =>
    let g := Q.process v k.val k.isLt.le prev
    g.stage.scale v k.isLt i = sc
  | ⟨k, (prev, sc), some b⟩, i =>
    let g := Q.process v k.val k.isLt.le prev
    g.stage.pick v k.isLt (g.mid k.isLt sc) i = b

open Classical in
/-- Final stage-`u.h` process along history `c : u.History u.h`. -/
def done (c : u.History u.h) := Q.process v u.h le_rfl c

open Classical in
/-- Predicate that vertex `i` passes the screened rule of the final stage-`u.h` process `done`. -/
def passes (c : u.History u.h) (x : Table (u.Cell I)) (i : I) := i ∈ (Q.done v c).checked.pass x

open Classical in
/-- Two distinct vertices at the same board place simultaneously pass the final screened process
with probability at least `u.gamma * (u.rate u.h) ^ 2`. -/
theorem pair (c : u.History u.h) {i j : I} (hi : Q.w.place i = Q.w.place j) (hne : i ≠ j) :
    u.gamma * (u.rate u.h) ^ 2 ≤ v.coin.law.prob (fun x => Q.passes v c x i ∧ Q.passes v c x j) :=
      by
  let g := Q.done v c
  have card : ({i, j} : Finset I).card = 2 := by simp [hne]
  have hh := (g.stage.checked v).passage (s := {i, j}) (card.le.trans v.keys) (by
    intro k hk
    left
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk hl
    rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;> simp [hi]) (v.reliable _ le_rfl)
  change u.gamma * g.raw.rate ^ ({i, j} : Finset I).card ≤ _ at hh
  rw [g.stage.rate, card] at hh
  exact hh.trans (v.coin.law.mono fun _ h => ⟨h (by simp), h (by simp)⟩)

end Network
end Cslib.Polyhedra.Hirsch.Layer.Board
