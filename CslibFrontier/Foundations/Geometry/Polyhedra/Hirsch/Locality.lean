/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Tracks

/-!
# Global locality window, ticket enrollment, and history coloring

Combines stage-by-stage tracking from `Tracks` into a single uniform locality radius
`Network.window u = radius u (u.h + 1)`. Proves that ticket wants (`Network.local_want`) and final
passing events (`Network.local_pass`) depend only on the radius-`window u` neighborhood, that the
terminal round fits phase `2 * u.h` (`Network.final_fits`), that any pair of shore keys admits an
agreeing history (`Network.color`), and that vertices accepting every enrolled ticket stay marked
(`Network.marks`).

## Main definitions

* `Network.window`: uniform locality radius `radius u (u.h + 1)` covering all stages of a process.
* `Network.Enrolled`: predicate identifying tickets that appear along a given history prefix `c`.
* `Network.accepts`: condition that a vertex satisfies the refinement predicate of ticket `a` in
  direction `d`.

## Main results

* `Network.local_want`, `Network.local_pass`: locality of `Network.want` and `Network.passes`
  within radius `Network.window u`.
* `Network.final_fits`: every jump of the terminal round `(Q.done v c).round` uses a ticket of
  phase `< 2 * u.h`.
* `Network.color`: existence of a stage-`k` history whose enrolled tickets are all wanted at
  `key (u.side a)`.
* `Network.marks`: a live middle vertex accepting every enrolled ticket of `c` remains marked in
  `(Q.process v k hk c).round`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Locality` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section


namespace Cslib.Polyhedra.Hirsch.Layer.Board.Network

variable {u : Dials} {I : Type*} [Fintype I] {Q Q' : Network u I} {e : Equiv.Perm I}
  {p k : ℕ} (v : u.Valid)

open Classical in
/-- By induction on `k`, the stage-`k` processes of `Q` and `Q'` on the same history `c` track
each other under `e` whenever `2 * k ≤ p`. -/
private theorem tracks (hk : k ≤ u.h) (hp : 2 * k ≤ p) (c : u.History k) :
    Tracks e p (Q.process v k hk c) (Q'.process v k hk c) := by
  induction k with
  | zero =>
    refine ⟨⟨rfl, v.invariant e, v.atom_same e 0⟩, Matches.first, ?_⟩
    intro i _ x
    simp only [process, Coins.Rules.mem, Coins.Rules.initial, Coins.All, Finset.notMem_empty,
      IsEmpty.forall_iff,
      implies_true, and_true]
    exact v.atom_same e 0 _ _
  | succ k ih =>
    obtain ⟨⟨c, s⟩, b⟩ := c
    exact (ih (by omega) (by omega) c).succ (by omega) s b (by omega)

open Classical in
/-- Uniform locality radius `radius u (u.h + 1)` covering all `u.h` stages of a network
process. -/
def window (u : Dials) := radius u (u.h + 1)

open Classical in
/-- Ticket demand `Q.want v a i` depends only on the radius-`window u` neighborhood of `i` up
to phase `u.phase a`. -/
theorem local_want (a : u.Ticket) {i : I} (h : Q.Agree Q' e (u.phase a) (window u) i) :
    Q.want v a i ↔ Q'.want v a (e i) := by
  obtain ⟨⟨k, hk⟩, ⟨c, s⟩, b⟩ := a
  have hr : radius u (k + 1) ≤ window u := radius_mono u (by omega)
  rw [radius] at hr
  cases b with
  | none =>
    have g := tracks (Q := Q) (Q' := Q') (e := e) v hk.le (le_refl (2 * k)) c
    have eq :=
      g.scale hk (h.cut (show checkRadius u k + reach u k ≤ window u by unfold checkRadius; omega))
    simp only [want, eq]
  | some b =>
    have g := tracks (Q := Q) (Q' := Q') (e := e) v hk.le (Nat.le_succ (2 * k)) c
    have eq := g.pick hk s (by omega) (h.cut (show midRadius u k + reach u k ≤ window u by
      unfold midRadius checkRadius
      omega))
    simp only [want, eq]

open Classical in
/-- Final passing `Q.passes v c x i` is equivariant under `(e, u.tables e)` whenever `Q` and
`Q'` agree to phase `2 * u.h` and radius `window u` at `i`. -/
theorem local_pass (c : u.History u.h) {i : I} (h : Q.Agree Q' e (2 * u.h) (window u) i)
    (x : Table (u.Cell I)) : Q.passes v c x i ↔ Q'.passes v c (u.tables e x) (e i) :=
  (tracks v le_rfl le_rfl c).checked _ (h.cut (by unfold window checkRadius; rw [radius]; omega)) x

open Classical in
/-- Every jump in the terminal round `(Q.done v c).round` is realized by a ticket of phase
strictly below `2 * u.h`. -/
theorem final_fits (Q : Network u I) (c : u.History u.h) : Q.Fits (2 * u.h) (Q.done v c).round :=
  (tracks (Q := Q) (Q' := Q) (e := Equiv.refl I) v le_rfl le_rfl c).round.fits

open Classical in
/-- Ticket `a` is enrolled in the stage-`k` history `c`, meaning `a` is either the scale or bin
ticket at one of the `k` stages recorded in `c`. -/
def Enrolled (u : Dials) : ∀ k, u.History k → u.Ticket → Prop
  | 0, _, _ => False
  | k + 1, ((prev, sc), b), a =>
    Enrolled u k prev a ∨ ∃ hk : k < u.h,
      a = u.ticket hk prev sc none ∨ a = u.ticket hk prev sc (some b)

open Classical in
/-- Given directional representatives `key : Bool → I`, there exists a stage-`k` history `c` such
that `Q.want v a (key (u.side a))` holds for every ticket `a` enrolled in `c`. -/
theorem color (Q : Network u I) (key : Bool → I) (k : ℕ) (hk : k ≤ u.h) :
    ∃ c : u.History k, ∀ a, Enrolled u k c a → Q.want v a (key (u.side a)) := by
  induction k with
  | zero => exact ⟨(), fun _ h => h.elim⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih (by omega)
    have h : k < u.h := by omega
    let g := Q.process v k h.le c
    let i := key (u.east k c)
    let s := g.stage.scale v h i
    let b := g.stage.pick v h (g.mid h s) i
    refine ⟨((c, s), b), ?_⟩
    rintro a (ha | ⟨_, rfl | rfl⟩)
    · exact hc _ ha
    · rfl
    · rfl

open Classical in
/-- Vertex `i` accepts ticket `a` in direction `d`: it wants `a` at `Q.w.step i d` if `d` matches
`u.side a`, or has a live `Q.slot a i` wanting `a` after stepping along `u.side a` otherwise. -/
def accepts (Q : Network u I) (v : u.Valid) (a : u.Ticket) (i : I) (d : Bool) :=
  if d = u.side a then Q.want v a (Q.w.step i d)
  else Q.w.live (Q.slot a i) ∧ Q.want v a (Q.w.step (Q.slot a i) (u.side a))

open Classical in
/-- A live middle vertex `i` that accepts every ticket enrolled in `c` in direction `d` remains
marked in `(Q.process v k hk c).round`. -/
theorem marks (Q : Network u I) {i : I} {d : Bool} (hi : Q.w.Middle i) (hl : Q.w.live i)
    (k : ℕ) (hk : k ≤ u.h) (c : u.History k)
    (ha : ∀ a, Enrolled u k c a → Q.accepts v a i d) : (Q.process v k hk c).round.mark i d := by
  induction k with
  | zero => exact ⟨hi, hl⟩
  | succ k ih =>
    have h : k < u.h := by omega
    exact ⟨⟨ih h.le c.1.1 (fun a h => ha a (.inl h)), ha _ (.inr ⟨h,.inl rfl⟩)⟩,
      ha _ (.inr ⟨h,.inr rfl⟩)⟩

end Cslib.Polyhedra.Hirsch.Layer.Board.Network
