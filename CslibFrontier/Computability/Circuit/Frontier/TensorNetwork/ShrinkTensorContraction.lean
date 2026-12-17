/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkVertexTensors

/-!
# Packed vertex tensors of a shrinking step

A shrinking step moves each old vertex tensor, with its incoming and outgoing half-wires, to a
new position. The packed tensor of a new position sums the half-wires of the old tensors placed
there, multiplies their entries, and multiplies in the local table of that position
(`Geometry.localTable`). Each six-party map in that table is evaluated on the old exterior field
of its own party, computed from the same half-wires. With the physical slot strings fixed, the
sum over all old half-wires of the old entries times all local tables is the product of the
packed tensors over the new positions.

## Main definitions

* `Geometry.partyMaps`: the six-party maps evaluated on the old exterior fields of their own
  parties.
* `Geometry.packedTensor`: the packed tensor of one new position, as a function of the strings
  on its incident physical slots.

## Main results

* `Geometry.sum_eq_prod_packedTensor`: for fixed physical slot strings, the sum over all old
  half-wires of the old entries times all local tables equals the product of the packed tensors.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Geometry

open SixPartyLayout Finset

variable {X T L : Type*} {d : ℕ} [AddGroup T] {G : Geometry X T L d} (O : G.BundleOrder)
    [Fintype X] [Fintype T] [Fintype L] [DecidableEq X] [DecidableEq T] [DecidableEq L]
    {R : Type*} [CommSemiring R]

private theorem localTable_congr {first : Bool} {out : ℕ} (width : G.Motif → Supply → ℕ)
    (pos : ∀ e : Shared first, 0 < keptCount d out first e) (next : Equiv.Perm T)
    (F F' : (m : G.Motif) → (p : Party) → SourceFields (width m) p → R)
    (v : Position X T L) (z : (a : G.IncidentSlots (first := first) (out := out) next v) →
      BitString (G.paddedWidth width a.val))
    (agree : ∀ m p, G.roleSite first m (site first p) = v → F m p = F' m p) :
    G.localTable width pos next F v z = G.localTable width pos next F' v z := by
  apply prod_congr rfl
  rintro ⟨⟨m, s⟩, hs⟩ _
  apply sum_congr rfl
  intro _ _
  apply prod_congr rfl
  rintro ⟨p, hp⟩ _
  exact congrFun (agree m p (hp ▸ hs)) _

variable (w : Dart X T L d → ℕ) {first : Bool} {out : ℕ}
    (width : G.Motif → Supply → ℕ) (pos : ∀ e : Shared first, 0 < keptCount d out first e)
    (next : Equiv.Perm T)
    (original : (u : OldPosition X T L d) → G.OldArgs w u → R)
    (F : (m : G.Motif) → (p : Party) → BitString (targetWidth (O.demandAt w m) p) →
      SourceFields (width m) p → R)

/-- Evaluate the party maps on the old exterior fields belonging to their own party. -/
def partyMaps (x : (u : OldPosition X T L d) → G.OldArgs w u)
    (m : G.Motif) (p : Party) : SourceFields (width m) p → R :=
  F m p (O.fieldsAt w (srcField x) (dstField x) m p)

/-- The packed tensor of a new position `v`: the sum over the half-wires of the old tensors
placed at `v` of their entries times the local table of `v`, as a function of the strings `z` on
the physical slots incident to `v`. -/
def packedTensor (v : Position X T L)
    (z : (a : G.IncidentSlots (first := first) (out := out) next v) →
      BitString (G.paddedWidth width a.val)) : R :=
  letI := fiberEnumeration (G := G) (w := w) first v
  ∑ a : G.FiberArgs w first v,
    (∏ u : {u // G.relocate first u = v}, original u.val (a u)) *
      G.localTable width pos next (partyMaps O w width F (extendArgs a)) v z

/-- For fixed physical slot strings, the sum over all old half-wires of the old entries times
all local tables factors as a product of packed tensors, one per new position. -/
theorem sum_eq_prod_packedTensor
    (bits : (a : G.PaddedSlot first out) → BitString (G.paddedWidth width a)) :
    (∑ x : (u : OldPosition X T L d) → G.OldArgs w u,
      (∏ u, original u (x u)) * ∏ v, G.localTable width pos next
        (partyMaps O w width F x) v (fun a => bits a.val)) =
      ∏ v, packedTensor O w width pos next original F v (fun a => bits a.val) := by
  let loc (v : Position X T L) (a : G.FiberArgs w first v) :=
    G.localTable width pos next (partyMaps O w width F (extendArgs a)) v (fun k => bits k.val)
  refine Eq.trans ?_ (sum_relocate first original loc)
  refine sum_congr rfl fun x _ => congrArg (_ * ·) (prod_congr rfl fun v _ => ?_)
  apply localTable_congr
  intro m p h
  subst v
  exact congrArg (F m p) (fieldsAt_extend O first m p x)

end Cslib.Circuits.Frontier.ShrinkPacking.Geometry
