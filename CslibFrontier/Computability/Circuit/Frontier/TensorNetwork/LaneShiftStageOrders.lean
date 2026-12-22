/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftRecordComposition

/-!
# Address orders constant along shrinking lanes

Choose one numbering at lane zero. Pull it back along the inverse
translation to number every lane of that base. The resulting orders
agree as equivalences, so they can be rewritten inside recipe data.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)
  (b : Fin (n * 2 ^ tagBits (2 ^ j))) {c : ℕ}

private theorem compatible {X Y Z : Type*} (o : X ≃ Fin c)
    (left : X ≃ Y) (right : X ≃ Z) (shift : Y ≃ Z)
    (h : ∀ x, shift (left x) = right x) :
    right.symm.trans o = shift.symm.trans (left.symm.trans o) := by
  rw [show right = left.trans shift from Equiv.ext fun x => (h x).symm]
  rfl

private theorem fromZero (a : BitString r) :
    shiftNum a (b, 0) = (b, a) := Prod.ext rfl (zero_add a)

/-- Transport the owner numbering at lane zero to the requested lane. -/
def ownerOrderAt
    (o : {u // step.place u = (b, 0)} ≃ Fin c) (a : BitString r) :
    {u // step.place u = (b, a)} ≃ Fin c :=
  ((step.fiberShift a (b, 0)).trans (step.fiberTo (fromZero b a))).symm.trans o

/-- The transported owner orders agree under further translation. -/
theorem ownerOrderAt_add
    (o : {u // step.place u = (b, 0)} ≃ Fin c) (a t : BitString r) :
    step.ownerOrderAt b o (a + t) =
      (step.fiberShift t (b, a)).symm.trans (step.ownerOrderAt b o a) :=
  compatible o _ _ _ (step.fiberShift_add a t (fromZero b a) (fromZero b (a + t)))

/-- Transport the private numbering at lane zero to the requested lane. -/
def privateOrderAt
    (o : ((x : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm (b, 0))) ×
      Private step.layout x.val.2) ≃ Fin c) (a : BitString r) :
    ((x : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm (b, a))) ×
      Private step.layout x.val.2) ≃ Fin c :=
  ((step.privShift a (b, 0)).trans (step.privTo (fromZero b a))).symm.trans o

/-- The transported private orders agree under further translation. -/
theorem privateOrderAt_add
    (o : ((x : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm (b, 0))) ×
      Private step.layout x.val.2) ≃ Fin c) (a t : BitString r) :
    step.privateOrderAt b o (a + t) =
      (step.privShift t (b, a)).symm.trans (step.privateOrderAt b o a) :=
  compatible o _ _ _ (step.privShift_add a t (fromZero b a) (fromZero b (a + t)))

/-- Transport the map numbering at lane zero to the requested lane. -/
def mapOrderAt
    (o : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm (b, 0)) ≃ Fin c)
    (a : BitString r) :
    step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm (b, a)) ≃ Fin c :=
  ((step.localMapShift a (b, 0)).trans (step.mapTo (fromZero b a))).symm.trans o

/-- The transported map orders agree under further translation. -/
theorem mapOrderAt_add
    (o : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm (b, 0)) ≃ Fin c)
    (a t : BitString r) :
    step.mapOrderAt b o (a + t) =
      (step.localMapShift t (b, a)).symm.trans (step.mapOrderAt b o a) :=
  compatible o _ _ _ (step.localMapShift_add a t (fromZero b a) (fromZero b (a + t)))

/-- Transport the record numbering at lane zero to the requested lane. -/
def recordOrderAt
    (o : step.Records (b, 0) ≃ Fin c) (a : BitString r) :
    step.Records (b, a) ≃ Fin c :=
  ((step.recordsShift a (b, 0)).trans (step.recordsTo (fromZero b a))).symm.trans o

/-- The transported record orders agree under further translation. -/
theorem recordOrderAt_add
    (o : step.Records (b, 0) ≃ Fin c) (a t : BitString r) :
    step.recordOrderAt b o (a + t) =
      (step.recordsShift t (b, a)).symm.trans (step.recordOrderAt b o a) :=
  compatible o _ _ _ (step.recordsShift_add a t (fromZero b a) (fromZero b (a + t)))

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
