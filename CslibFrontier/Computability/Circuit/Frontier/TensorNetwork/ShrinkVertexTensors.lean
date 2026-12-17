/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkPhysicalExpansion
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkVertexPlacement
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkExteriorPlacement

/-!
# Contracting the old vertex tensors inside their new positions

A shrinking step moves each old vertex tensor, with all its incoming and outgoing half-wires,
to one new position. A sum over independent half-wire assignments of all old tensors therefore
regroups into one sum per new position, over the half-wires of the old tensors placed there.
The exterior field that a packed six-party map reads at a party is unchanged when every
half-wire away from that party's own position is set to zero.

## Main definitions

* `Geometry.incidentDart`: the dart of an old vertex at a given incidence slot.
* `Geometry.OldArgs`: the outgoing and incoming half-wire fields of one old tensor.
* `Geometry.srcField`, `Geometry.dstField`: the source and destination strings that all old
  tensors give to each dart.
* `Geometry.FiberArgs`: the half-wire fields of the old tensors placed at one new position.
* `Geometry.extendArgs`: extension of such local fields by zero fields elsewhere.
* `Geometry.fiberEnumeration`: the enumeration of the local fields at one position.

## Main results

* `Geometry.sum_relocate`: a sum over all old half-wires of the old tensor entries times local
  weights factors as a product over new positions of local sums.
* `Geometry.fieldsAt_extend`: a party's exterior field is unchanged when the half-wires away
  from its position are replaced by zero fields.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Geometry

open SixPartyLayout Finset

variable {X T L : Type*} {d : ℕ} (G : Geometry X T L d) [AddGroup T]

/-- The dart of an old vertex in its own incoming or outgoing numbering. -/
@[expose] def incidentDart : OldPosition X T L d → Fin d → Dart X T L d
  | (x, lane), i => ((x, i), lane)

/-- Independent outgoing and incoming half-wire fields of one original tensor. -/
abbrev OldArgs (w : Dart X T L d → ℕ) (u : OldPosition X T L d) :=
  ((i : Fin d) → BitString (w (incidentDart u i))) ×
    ((i : Fin d) → BitString (w (G.move.symm (incidentDart u i))))

variable {G} {w : Dart X T L d → ℕ}

/-- Source string read from the old tensor that owns the outgoing dart. -/
@[expose] def srcField (x : (u : OldPosition X T L d) → G.OldArgs w u) :
    (e : Dart X T L d) → BitString (w e)
  | ((v, i), lane) => (x (v, lane)).1 i

/-- Destination string read at the original incoming slot. -/
@[expose] def dstField (x : (u : OldPosition X T L d) → G.OldArgs w u) :
    (z : Dart X T L d) → BitString (w (G.move.symm z))
  | ((v, i), lane) => (x (v, lane)).2 i

/-- The local assignments of all old tensors packed into one vertex. -/
abbrev FiberArgs (G : Geometry X T L d) (w : Dart X T L d → ℕ)
    (first : Bool) (v : Position X T L) :=
  (a : {u // G.relocate first u = v}) → G.OldArgs w a.val

variable [DecidableEq X] [DecidableEq T] [DecidableEq L]

/-- Extend a local assignment by zero fields away from its own vertex. -/
@[expose] def extendArgs {first : Bool} {v : Position X T L} (a : G.FiberArgs w first v)
    (u : OldPosition X T L d) : G.OldArgs w u :=
  if h : G.relocate first u = v then a ⟨u, h⟩ else (fun _ _ => false, fun _ _ => false)

variable [Fintype X] [Fintype T] [Fintype L] {R : Type*} [CommSemiring R]

/-- Enumerate all old half-wire assignments at a specific packed vertex. -/
@[instance_reducible] def fiberEnumeration (first : Bool) (v : Position X T L) :
    Fintype (G.FiberArgs w first v) :=
  letI : DecidableEq {u // G.relocate first u = v} := fun a b =>
    decidable_of_iff (a.val = b.val) Subtype.ext_iff.symm
  inferInstanceAs (Fintype ((a : {u // G.relocate first u = v}) → G.OldArgs w a.val))

/-- Sum every old vertex factor inside its new position. The supplied local weight
can depend on its site's old half-wires as well as fixed external arguments. -/
theorem sum_relocate (first : Bool) (original : (u : OldPosition X T L d) → G.OldArgs w u → R)
    (localWeight : (v : Position X T L) → G.FiberArgs w first v → R) :
    letI (v : Position X T L) := fiberEnumeration (G := G) (w := w) first v
    (∑ x : (u : OldPosition X T L d) → G.OldArgs w u,
      (∏ u, original u (x u)) * ∏ v, localWeight v (fun a => x a.val)) =
    ∏ v, ∑ a : G.FiberArgs w first v,
      (∏ u : {u // G.relocate first u = v}, original u.val (a u)) * localWeight v a := by
  let enum (v : Position X T L) := fiberEnumeration (G := G) (w := w) first v
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv
    (Equiv.piCongrFiberwise (f := G.relocate first) fun _ => Equiv.refl _) _ _ fun x => ?_
  rw [prod_mul_distrib]
  simp only [Equiv.piCongrFiberwise_apply, Equiv.refl_apply]
  rw [Fintype.prod_fiberwise (G.relocate first) (fun u => original u (x u))]

variable (O : G.BundleOrder)

omit [Fintype X] [Fintype T] [Fintype L] in
/-- **Zeroing the other half-wires.** Replacing the old half-wires away from a party's packed
position by zero fields does not change the exterior field that the party reads. -/
theorem fieldsAt_extend (first : Bool) (m : G.Motif) (p : Party)
    (x : (u : OldPosition X T L d) → G.OldArgs w u) :
    let v := G.roleSite first m (site first p)
    let y := extendArgs (fun a : {u // G.relocate first u = v} => x a.val)
    O.fieldsAt w (srcField x) (dstField x) m p =
      O.fieldsAt w (srcField y) (dstField y) m p := by
  let bi := O.motifOrder.symm m
  have hm : (O.motif bi.1 bi.2).val = m := O.motifOrder.apply_symm_apply m
  refine eq_of_heq (O.exterior_heq_at first _ _ _ _ bi.1 bi.2 p (by rw [hm]) ?_ ?_) <;>
    rintro ⟨⟨z, i⟩, lane⟩ h <;>
    change G.relocate first (z, lane) = _ at h <;> simp [srcField, dstField, extendArgs, h] <;> rfl

end Cslib.Circuits.Frontier.ShrinkPacking.Geometry
