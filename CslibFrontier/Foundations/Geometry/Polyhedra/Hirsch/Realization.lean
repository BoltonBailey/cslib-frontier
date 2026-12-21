/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Neighborhood

/-!
# Quotient realization of finite-radius network neighborhoods

Packages the board steps and phase-`< p` ticket slots of a `Network` into an `Edges` graph
(`Network.edges`, `Network.ball`) over `Network.Action u := Bool ⊕ u.Ticket`. Proves that any
locally consistent relabeling map `f : X → I` with a strictly descending rank on non-trivial edges
(`Network.Consistent`) can be realized as an actual `Network u I` agreeing with `Q` on every ball
inside `A` (`Consistent.realize`), and provides comparison (`Agree.compare`) and permutation
extension (`Network.permute`) lemmas for transferring local agreement between finite models.

## Main definitions

* `Network.Action`: edge-label alphabet `Bool ⊕ u.Ticket` combining board steps and ticket slots.
* `Network.edges`, `Network.ball`: phase-`< p` transition graph of a network and its balls.
* `Network.Consistent`: fiberwise consistency and rank-descent conditions on a finite domain `A`
  for quotienting a network along `f : X → I`.

## Main results

* `Agree.compare`: comparing two networks agreeing with `Q` along maps `f`, `g` connected by a
  permutation `e` on `Q.ball p R i`.
* `Network.permute`: extending a bijection between fiber-equivalent images on a finite set `A` to
  a global permutation `e : Equiv.Perm I`.
* `Consistent.realize`: constructing a finite model `N : Network u I` agreeing with `Q` via `f` on
  every radius-`R` ball contained in `A`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Realization` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section


namespace Cslib.Polyhedra.Hirsch.Layer.Board.Network

open Classical in
/-- Edge-label alphabet `Bool ⊕ u.Ticket` indexing board steps and ticket slots of a network. -/
abbrev Action (u : Dials) := Bool ⊕ u.Ticket

variable {X I : Type*} {u : Dials} (Q : Network u X) (p : ℕ)

open Classical in
/-- Phase-`< p` transition graph of `Q`, following `Q.w.step` on live vertices and `Q.slot a` for
tickets of phase `< p` (and fixing `i` otherwise). -/
def edges : Edges X (Action u) := fun i a =>
  match a with
  | .inl d => if Q.w.live i then Q.w.step i d else i
  | .inr a => if u.phase a < p then Q.slot a i else i

open Classical in
/-- Radius-`R` forward-reachable ball in the phase-`< p` transition graph `Q.edges p`. -/
def ball := (Q.edges p).ball

variable {Q p} {i : X} {R : ℕ}

open Classical in
/-- For a live vertex `i`, the radius-`R` ball around `Q.w.step i d` lies inside
`Q.ball p (R + 1) i`. -/
private theorem basic_sub (hl : Q.w.live i) (d : Bool) : Q.ball p R (Q.w.step i d) ⊆ Q.ball p
    (R + 1) i :=
    by
  simpa [ball, edges, hl] using (Q.edges p).sub R i (.inl d)

open Classical in
/-- For a ticket `a` of phase `< p`, the radius-`R` ball around `Q.slot a i` lies inside
`Q.ball p (R + 1) i`. -/
private theorem slot_sub {a : u.Ticket} (ha : u.phase a < p) : Q.ball p R (Q.slot a i) ⊆ Q.ball p
    (R + 1) i := by
  simpa [ball, edges, ha] using (Q.edges p).sub R i (.inr a)

open Classical in
/-- If `Q` agrees with `Q₁` via `f` and with `Q₂` via `g` to radius `R`, and a permutation `e`
satisfies `e (f j) = g j` on `Q.ball p R i`, then `Q₁` agrees with `Q₂` via `e` at `f i`. -/
theorem Agree.compare {Q₁ Q₂ : Network u I} {f g : X → I} {e : Equiv.Perm I}
    (h₁ : Q.Agree Q₁ f p R i) (h₂ : Q.Agree Q₂ g p R i)
    (he : ∀ j ∈ Q.ball p R i, e (f j) = g j) : Q₁.Agree Q₂ e p R (f i) := by
  induction R generalizing i with
  | zero => trivial
  | succ R ih =>
    simp only [Agree, he i ((Q.edges p).root _ i)]
    have step {x y₁ y₂} (hsub : Q.ball p R x ⊆ Q.ball p (R + 1) i)
        (p₁ : f x = y₁ ∧ Q.Agree Q₁ f p R x) (p₂ : g x = y₂ ∧ Q.Agree Q₂ g p R x) :
        e y₁ = y₂ ∧ Q₁.Agree Q₂ e p R y₁ :=
      p₁.1 ▸ p₂.1 ▸ ⟨he x (hsub ((Q.edges p).root _ x)), ih p₁.2 p₂.2 fun j hj => he j (hsub hj)⟩
    exact ⟨h₁.1.symm.trans h₂.1, h₁.2.1.symm.trans h₂.2.1,
      fun d hl => step (basic_sub (h₁.2.1.mpr hl) d)
        (h₁.2.2.1 d (h₁.2.1.mpr hl)) (h₂.2.2.1 d (h₁.2.1.mpr hl)),
      fun a ha => step (slot_sub ha) (h₁.2.2.2 a ha) (h₂.2.2.2 a ha)⟩

open Classical in
/-- If `f` and `g` induce the same equivalence relation on a finite set `A`, there is a
permutation `e : Equiv.Perm I` satisfying `e (f i) = g i` for all `i ∈ A`. -/
theorem permute (A : Finset X) (f g : X → I)
    (he : ∀ i ∈ A, ∀ j ∈ A, f i = f j ↔ g i = g j) :
    ∃ e : Equiv.Perm I, ∀ i ∈ A, e (f i) = g i := by
  choose rep hr hf using fun y : ↥(A.image f) => Finset.mem_image.mp y.property
  obtain ⟨e, hh⟩ := Equiv.Perm.exists_extending_pair Subtype.val (g ∘ rep) Subtype.val_injective
    fun x y h => Subtype.ext ((hf x).symm.trans (((he _ (hr x) _ (hr y)).mpr h).trans (hf y)))
  exact ⟨e, fun i hi =>
    (hh ⟨f i, Finset.mem_image_of_mem _ hi⟩).trans ((he _ (hr _) _ hi).mp (hf _))⟩

open Classical in
/-- Consistency conditions enabling `Q` to descend along `f : X → I` on a finite subset `A`:
`f` determines `layer`, `live`, `rank`, and image transitions on `A`, while non-trivial edges in
`A` strictly decrease `rank`. -/
structure Consistent (Q : Network u X) (p : ℕ) (A : Finset X) (f : X → I) (rank : X →
    ℕ) : Prop where
  /-- Vertices with the same `f`-image lie in the same board layer. -/
  layer : ∀ i j, f i = f j → Q.w.layer i = Q.w.layer j
  /-- Vertices with the same `f`-image have the same liveness status. -/
  live : ∀ i j, f i = f j → (Q.w.live i ↔ Q.w.live j)
  /-- Vertices with the same `f`-image have equal `rank`. -/
  height : ∀ i j, f i = f j → rank i = rank j
  /-- On `A`, every phase-`< p` action sends `f`-equivalent vertices to `f`-equivalent targets. -/
  next : ∀ i ∈ A, ∀ j ∈ A, f i = f j → ∀ a, f (Q.edges p i a) = f (Q.edges p j a)
  /-- Every non-trivial phase-`< p` edge out of `A` strictly decreases `rank`. -/
  falls : ∀ i ∈ A, ∀ a, Q.edges p i a ≠ i → rank (Q.edges p i a) < rank i

open Classical in
/-- Any consistent map `f : X → I` on a finite set `A` is realized by a finite network
`N : Network u I` agreeing with `Q` via `f` on every ball `Q.ball p R i ⊆ A`. -/
theorem Consistent.realize {A : Finset X} {f : X → I} {rank : X → ℕ} (h : Q.Consistent p A f rank)
    (x : X) : ∃ N : Network u I, ∀ R i, Q.ball p R i ⊆ A → Q.Agree N f p R i := by
  let B := A.image f
  choose rep mem eq using (fun b =>
    if hb : b ∈ B then (Finset.mem_image.mp hb).imp fun _ h => ⟨fun _ => h.1, fun _ => h.2⟩
    else if hh : b ∈ Set.range f then ⟨hh.choose, fun h => (hb h).elim, fun _ => hh.choose_spec⟩
    else ⟨x, fun h => (hb h).elim, fun h => (hh h).elim⟩ :
      ∀ b, ∃ i, (b ∈ B → i ∈ A) ∧ (b ∈ Set.range f → f i = b))
  have key i : f (rep (f i)) = f i := eq _ ⟨i, rfl⟩
  have layer i := h.layer _ _ (key i)
  have ht i := h.height _ _ (key i)
  let N : Network u I :=
    ⟨⟨fun b => Q.w.layer (rep b), fun _ => Q.w.bound _, fun b => b ∈ B ∧ Q.w.live (rep b),
      fun b d => f (Q.w.step (rep b) d),
      fun _ hb => (congrArg (· + 1) (layer _)).trans (Q.w.west _ hb.2),
      fun _ hb => (layer _).trans (Q.w.east _ hb.2), fun b => rank (rep b),
      fun b hb d => (ht _).trans_lt <| by
        simpa [edges, hb.2] using h.falls _ (mem _ hb.1) (.inl d) (by
          simpa [edges, hb.2] using fun he => (Q.w.decrease _ hb.2 d).ne (congrArg Q.w.rank he))⟩,
    fun a b => if b ∈ B ∧ u.phase a < p then f (Q.slot a (rep b)) else b,
    fun _ _ => by split <;> simp [layer, Q.same], fun a b hn => by
      have hh : b ∈ B ∧ u.phase a < p := of_not_not fun hc => hn (ite_eq_right hc)
      have ne : Q.slot a (rep b) ≠ rep b := fun he => hn (by
        simp [hh, he, eq b ((Finset.mem_image.mp hh.1).imp fun _ => And.right)])
      simp only [ite_eq_left hh, ht]
      exact ⟨⟨hh.1, (Q.jump _ _ ne).1⟩, by
        simpa [edges, hh.2] using
          h.falls _ (mem _ hh.1) (.inr a) (by simpa [edges, hh.2] using ne)⟩⟩
  exact ⟨N, fun R => Nat.rec (fun _ _ => trivial) (fun _ ih i hi =>
    have hm := hi ((Q.edges p).root _ i)
    have hb : f i ∈ B := Finset.mem_image_of_mem _ hm
    have next := h.next i hm _ (mem _ hb) (key i).symm
    ⟨(layer i).symm, by simp [N, hb, h.live _ _ (key i)],
      fun d hl => ⟨by simpa [N, edges, hl, (h.live _ _ (key i)).mpr hl] using next (.inl d),
        ih _ ((basic_sub hl d).trans hi)⟩,
      fun a ha => ⟨by simpa [N, edges, hb, ha] using next (.inr a),
        ih _ ((slot_sub ha).trans hi)⟩⟩) R⟩

end Cslib.Polyhedra.Hirsch.Layer.Board.Network
