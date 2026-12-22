/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.PRAM.Unification.ChildRequests
public import CslibFrontier.Foundations.TermRewriting.RankedTermGraph.Synchronous

/-!
# Packed child requests for a Huet round

A packed slot table represents every ordered constructor argument at its segment
start plus the argument's ordinal. Published anchor IDs select the same vertices
as the term graph's anchors. The flags written by the emitter then select
exactly the cross-class anchor requests, which, with the representative edges,
generate the next Huet partition.

## Main results

* `Packed.round_eq_flagged_components` identifies the next partition with
  the components obtained by adding the enabled pairs to the old links.
* `Packed.round_eq_self_iff` characterizes stability by the absence of enabled pairs.
-/

public section

namespace Cslib.TermRewriting.RankedTermGraph.Parallel

open FirstOrder Relation PRAM
open PRAM.ChildRequests (Inputs Bounds Layout Emitted)

universe u v

variable {L : Language.{u, v}} {n s M w : ℕ}

/-- The active slots represent exactly the ordered children of the term graph. -/
structure Packed (G : RankedTermGraph L (Fin n)) (input : Inputs n s) : Prop where
  /-- An argument is stored at its vertex's segment start plus its ordinal. -/
  slot {a : Fin n} {arity : ℕ} {f : L.Functions arity} {xs : Fin arity → Fin n}
    (ha : G.node a = .app f xs) (i : Fin arity) :
    ∃ j : Fin s, j.val = input.start a + i.val ∧ input.owner j = a ∧
      input.ordinal j = i.val ∧ input.child j = xs i
  /-- Every active slot belongs to a constructor and agrees with its argument. -/
  argument (j : Fin s) (active : input.Active j) :
    ∃ (arity : ℕ) (f : L.Functions arity) (xs : Fin arity → Fin n) (i : Fin arity),
      G.node (input.owner j) = .app f xs ∧ j.val = input.start (input.owner j) + i.val ∧
      input.ordinal j = i.val ∧ input.child j = xs i

/-- The published anchor of every constructor vertex's class is the vertex
selected by the graph's anchor map. Classes without constructors are irrelevant
to emission. -/
@[expose]
def Publishes {G : RankedTermGraph L (Fin n)} (input : Inputs n s)
    (anchor : G.Anchors (Setoid.ker input.label)) : Prop :=
  ∀ {a : Fin n} {arity : ℕ} {f : L.Functions arity} {xs : Fin arity → Fin n},
    G.node a = .app f xs →
    input.anchor (input.label a) = (anchor.vertex (Quotient.mk (Setoid.ker input.label) a)).val

/-- Valid packed constructor arguments and a published anchor table
give in-bounds anchor and corresponding child accesses. -/
theorem Packed.bounds {G : RankedTermGraph L (Fin n)} {input : Inputs n s}
    (packed : Packed G input) {anchor : G.Anchors (Setoid.ker input.label)}
    (published : Publishes input anchor) : Bounds input where
  anchor j active := by
    obtain ⟨_, _, _, _, hsource, _, _, _⟩ := packed.argument j active
    rw [published hsource]
    exact (anchor.vertex (Quotient.mk (Setoid.ker input.label) (input.owner j))).isLt
  slot j active := by
    obtain ⟨arity, f, _, i, hsource, _, hord, _⟩ := packed.argument j active
    obtain ⟨ys, hanchor⟩ := anchor.app hsource
    obtain ⟨k, hk, _, _, _⟩ := packed.slot hanchor i
    have hin : input.anchor (input.label (input.owner j)) < n := by
      rw [published hsource]
      exact (anchor.vertex (Quotient.mk (Setoid.ker input.label) (input.owner j))).isLt
    have heq : (⟨input.anchor (input.label (input.owner j)), hin⟩ : Fin n) =
        anchor.vertex (Quotient.mk (Setoid.ker input.label) (input.owner j)) :=
      Fin.ext (published hsource)
    rw [heq, hord, ← hk]
    exact k.isLt

private theorem Packed.target_child {G : RankedTermGraph L (Fin n)} {input : Inputs n s}
    (packed : Packed G input) {anchor : G.Anchors (Setoid.ker input.label)}
    (published : Publishes input anchor) (bounds : Bounds input)
    {j : Fin s} {arity : ℕ} {f : L.Functions arity} {xs ys : Fin arity → Fin n}
    {i : Fin arity} (hsource : G.node (input.owner j) = .app f xs)
    (hanchor : G.node (anchor.vertex (Quotient.mk (Setoid.ker input.label) (input.owner j))) =
      .app f ys)
    (active : input.Active j) (hord : input.ordinal j = i.val) :
    input.child (bounds.targetSlot j) = ys i := by
  obtain ⟨k, hk, _, _, hchild⟩ := packed.slot hanchor i
  have hvertex : bounds.anchorOf j active =
      anchor.vertex (Quotient.mk (Setoid.ker input.label) (input.owner j)) :=
    Fin.ext (published hsource)
  have hslot : bounds.targetSlot j = k := Fin.ext (by
    rw [Bounds.targetSlot, dite_eq_left active]
    change input.start (bounds.anchorOf j active) + input.ordinal j = k.val
    rw [hvertex, hord, hk])
  rw [hslot, hchild]

private theorem Packed.requestPair_iff {G : RankedTermGraph L (Fin n)} {input : Inputs n s}
    (packed : Packed G input) {anchor : G.Anchors (Setoid.ker input.label)}
    (published : Publishes input anchor) (bounds : Bounds input) {a b : Fin n} :
    (∃ j, input.Active j ∧ input.child j = a ∧ input.child (bounds.targetSlot j) = b) ↔
      anchor.Pair a b := by
  constructor
  · rintro ⟨j, active, rfl, rfl⟩
    obtain ⟨arity, f, xs, i, hsource, _, hord, hchild⟩ := packed.argument j active
    obtain ⟨ys, hanchor⟩ := anchor.app hsource
    exact ⟨input.owner j, arity, f, xs, ys, i, hsource, hanchor, hchild,
      packed.target_child published bounds hsource hanchor active hord⟩
  · rintro ⟨source, arity, f, xs, ys, i, hsource, hanchor, ha, hb⟩
    obtain ⟨j, addr, howner, hord, hchild⟩ := packed.slot hsource i
    have active : input.Active j := by
      unfold Inputs.Active
      have := j.isLt
      omega
    have hsource' : G.node (input.owner j) = .app f xs := howner.symm ▸ hsource
    have hanchor' :
        G.node (anchor.vertex (Quotient.mk (Setoid.ker input.label) (input.owner j))) =
          .app f ys := by rwa [howner]
    exact ⟨j, active, hchild.trans ha.symm,
      (packed.target_child published bounds hsource' hanchor' active hord).trans hb.symm⟩

/-- The round is stationary exactly when every packed request stays within its class. -/
theorem Packed.round_eq_self_iff {G : RankedTermGraph L (Fin n)} {input : Inputs n s}
    (packed : Packed G input) {anchor : G.Anchors (Setoid.ker input.label)}
    (published : Publishes input anchor) :
    G.round (Setoid.ker input.label) = Setoid.ker input.label ↔
      ∀ j, input.label (input.child j) =
        input.label (input.child ((packed.bounds published).targetSlot j)) := by
  let bounds := packed.bounds published
  rw [round_eq_self_iff_anchor anchor]
  constructor
  · intro fixed j
    by_cases active : input.Active j
    · exact fixed ((packed.requestPair_iff published bounds).mp ⟨j, active, rfl, rfl⟩)
    · rw [Bounds.targetSlot, dite_eq_right active]
  · intro same a b pair
    obtain ⟨j, _, rfl, rfl⟩ := (packed.requestPair_iff published bounds).mpr pair
    exact same j

/-- Every flagged request is the corresponding child pair of a constructor
and its class anchor, and every cross-class anchor pair is emitted. -/
private theorem Packed.flaggedPair_iff {G : RankedTermGraph L (Fin n)} {input : Inputs n s}
    (packed : Packed G input) {anchor : G.Anchors (Setoid.ker input.label)}
    (published : Publishes input anchor) {layout : Layout n s M} {bounds : Bounds input}
    {after : Memory M w} (emitted : Emitted layout input bounds after)
    {a b : Fin n} :
    layout.components.EnabledEdge after a b ↔ anchor.Pair a b ∧ input.label a ≠ input.label b := by
  unfold ComponentLabeling.Layout.EnabledEdge
  constructor
  · rintro ⟨j, hflag, ha, hb⟩
    have ha' : input.child j = a := Fin.ext ((emitted.left j).symm.trans ha)
    have hb' : input.child (bounds.targetSlot j) = b := Fin.ext ((emitted.right j).symm.trans hb)
    have active : input.Active j := by
      by_contra off
      simp [emitted.flag, Bounds.targetSlot, off] at hflag
    refine ⟨(packed.requestPair_iff published bounds).mp ⟨j, active, ha', hb'⟩, ?_⟩
    intro hsame
    rw [emitted.flag, ha', hb', ite_eq_left hsame] at hflag
    contradiction
  · rintro ⟨pair, hdiff⟩
    obtain ⟨j, _, ha, hb⟩ := (packed.requestPair_iff published bounds).mpr pair
    refine ⟨j, ?_, ?_, ?_⟩
    · rw [emitted.flag, ha, hb, ite_eq_right hdiff]
    · rw [emitted.left, ha]
    · rw [emitted.right, hb]

/-- Component labeling on the representative edges and the emitted flagged
pairs gives precisely the next all-pairs Huet partition. -/
theorem Packed.round_eq_flagged_components {G : RankedTermGraph L (Fin n)} {input : Inputs n s}
    (packed : Packed G input) {anchor : G.Anchors (Setoid.ker input.label)}
    (published : Publishes input anchor) (flat : ∀ i, input.label (input.label i) = input.label i)
    {layout : Layout n s M} {bounds : Bounds input}
    {after : Memory M w} (emitted : Emitted layout input bounds after) :
    EqvGen.setoid (fun a b => input.label a = b ∨ layout.components.EnabledEdge after a b) =
      G.round (Setoid.ker input.label) := by
  rw [round_eq_components flat anchor]
  congr 1
  funext a b
  exact propext (or_congr_right (packed.flaggedPair_iff published emitted))

end Cslib.TermRewriting.RankedTermGraph.Parallel
