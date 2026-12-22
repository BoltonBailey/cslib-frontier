/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeWireWords
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedShrinking
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SliceFieldLists

/-!
# The hidden word of a shrinking step

Pack the old tensor arguments in owner order, then append the private words in
their prescribed order. The equivalence preserves every bit. The two read lemmas
recover individual fields by their offsets, including fields of width zero.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Recipe SixPartyLayout Geometry

variable {K : Type} {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B) (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))
  (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
  {oc pc : ℕ} (owners : {u // step.place u = v} ≃ Fin oc)
  (privOrder : ((a : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm v)) ×
    Private step.layout a.val.2) ≃ Fin pc)

/-- The physical old tensor with owner number `o`. -/
@[expose] def ownerAt (o : Fin oc) :
    {u // step.geometry.relocate step.layout u = step.outputNumbering.nodes.symm v} :=
  step.fiberEquiv v (owners.symm o)

/-- The width of half-wire `i` of the owner with number `o`. -/
@[expose] def halfWidth (o : Fin oc) (i : Fin (2 ^ j + 2 ^ j)) : ℕ :=
  step.geometry.slotWidth (step.inputNetwork N).width (step.ownerAt v owners o).val
    (finSumFinEquiv.symm i)

/-- The width of all half-wires of the owner with number `o`. -/
@[expose] def ownerWidth (o : Fin oc) : ℕ := ∑ i, step.halfWidth N v owners o i

/-- The width of the half-wires of the whole fiber. -/
@[expose] def fiberWidth : ℕ := ∑ o, step.ownerWidth N v owners o

/-- The width of the private word with number `i`. -/
@[expose] def privWidth (i : Fin pc) : ℕ :=
  term.width (privOrder.symm i).1.val.1 (privOrder.symm i).2.val

/-- The width of all private words. -/
@[expose] def privateWidth : ℕ := ∑ i, step.privWidth N term v privOrder i

/-- The half-wires of the fiber in owner order, as one word. -/
private def fiberWordEquiv :
    step.geometry.FiberArgs (step.inputNetwork N).width step.layout
      (step.outputNumbering.nodes.symm v) ≃ BitString (step.fiberWidth N v owners) :=
  (Equiv.piCongrLeft (fun a => step.geometry.OldArgs (step.inputNetwork N).width a.val)
    (owners.symm.trans (step.fiberEquiv v))).symm.trans
    ((Equiv.piCongrRight fun o =>
      step.geometry.oldArgsWordEquiv (step.inputNetwork N).width
        (step.ownerAt v owners o).val).trans
      (sliceFields (step.ownerWidth N v owners)).symm)

/-- The private words in the given order, as one word. -/
private def privWordEquiv :
    step.geometry.LocalPrivateFields step.layout term.width (step.outputNumbering.nodes.symm v) ≃
      BitString (step.privateWidth N term v privOrder) :=
  (Equiv.piCurry fun (a : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm v))
    (e : Private step.layout a.val.2) => BitString (term.width a.val.1 e.val)).symm.trans
    ((Equiv.piCongrLeft (fun x : (a : step.geometry.LocalSite step.layout
      (step.outputNumbering.nodes.symm v)) × Private step.layout a.val.2 =>
        BitString (term.width x.1.val.1 x.2.val)) privOrder.symm).symm.trans
      (sliceFields (step.privWidth N term v privOrder)).symm)

/-- The hidden word of a shrinking stage: the half-wires of the fiber in owner order, then the
private words in the given order. -/
def hiddenWord : step.PreparedHidden N term v ≃
    BitString (step.fiberWidth N v owners + step.privateWidth N term v privOrder) :=
  ((step.fiberWordEquiv N v owners).prodCongr (step.privWordEquiv N term v privOrder)).trans
    (Fin.appendEquiv _ _)

variable (z : step.PreparedHidden N term v)

private theorem fiberWordEquiv_apply
    (x : step.geometry.FiberArgs (step.inputNetwork N).width step.layout
      (step.outputNumbering.nodes.symm v)) :
    step.fiberWordEquiv N v owners x = (sliceFields (step.ownerWidth N v owners)).symm
      (fun o => step.geometry.oldArgsWordEquiv (step.inputNetwork N).width
        (step.ownerAt v owners o).val (x (step.ownerAt v owners o))) :=
  rfl

private theorem privWordEquiv_apply (y : step.geometry.LocalPrivateFields step.layout term.width
      (step.outputNumbering.nodes.symm v)) :
    step.privWordEquiv N term v privOrder y = (sliceFields (step.privWidth N term v privOrder)).symm
      (fun i => y (privOrder.symm i).1 (privOrder.symm i).2) :=
  rfl

private theorem ofFn_hiddenWord :
    List.ofFn (step.hiddenWord N term v owners privOrder z) =
      List.ofFn (step.fiberWordEquiv N v owners z.1) ++
        List.ofFn (step.privWordEquiv N term v privOrder z.2) :=
  List.ofFn_fin_append _ _

/-- The hidden offset of half-wire `i` of the owner with number `o`. -/
@[expose] def halfOffset (o : Fin oc) (i : Fin (2 ^ j + 2 ^ j)) : ℕ :=
  Packing.offset (step.ownerWidth N v owners) id o +
    Packing.offset (step.halfWidth N v owners o) id i

/-- The hidden offset of the private word with number `i`. -/
@[expose] def privOffset (i : Fin pc) : ℕ :=
  step.fiberWidth N v owners + Packing.offset (step.privWidth N term v privOrder) id i

/-- Each half-wire ends within the owner portion of the word. -/
theorem halfOffset_end (o : Fin oc) (i : Fin (2 ^ j + 2 ^ j)) :
    step.halfOffset N v owners o i + step.halfWidth N v owners o i ≤
      step.fiberWidth N v owners := by
  have inner := Packing.offset_add_le_sum (step.halfWidth N v owners o) id i
  have outer := Packing.offset_add_le_sum (step.ownerWidth N v owners) id o
  have own : ∑ i, step.halfWidth N v owners o i = step.ownerWidth N v owners o := rfl
  rw [own] at inner
  unfold halfOffset fiberWidth
  omega

/-- Each private word ends within the whole word. -/
theorem privOffset_end (i : Fin pc) :
    step.privOffset N term v owners privOrder i + step.privWidth N term v privOrder i ≤
      step.fiberWidth N v owners + step.privateWidth N term v privOrder := by
  have := Packing.offset_add_le_sum (step.privWidth N term v privOrder) id i
  unfold privOffset privateWidth
  omega

/-- The hidden bits of one half-wire of the owner with number `o`. -/
theorem read_hiddenWord_half (o : Fin oc) (i : Fin (2 ^ j + 2 ^ j)) :
    ((List.ofFn (step.hiddenWord N term v owners privOrder z)).drop
        (step.halfOffset N v owners o i)).take (step.halfWidth N v owners o i) =
      List.ofFn (step.geometry.oldSlot (step.inputNetwork N).width _
        (z.1 (step.ownerAt v owners o)) (finSumFinEquiv.symm i)) := by
  have endAt := step.halfOffset_end N v owners o i
  rw [ofFn_hiddenWord, List.drop_append_of_le_length (by rw [List.length_ofFn]; omega),
    List.take_append_of_le_length (by rw [List.length_drop, List.length_ofFn]; omega)]
  unfold halfOffset
  rw [fiberWordEquiv_apply]
  refine Eq.trans (drop_take_ofFn_sliceFields_symm (step.ownerWidth N v owners)
    (fun o => step.geometry.oldArgsWordEquiv (step.inputNetwork N).width
      (step.ownerAt v owners o).val (z.1 (step.ownerAt v owners o))) o
    (Packing.offset_add_le_sum (step.halfWidth N v owners o) id i)) ?_
  have := step.geometry.read_oldArgsWordEquiv (step.inputNetwork N).width
    (step.ownerAt v owners o).val (z.1 (step.ownerAt v owners o)) (finSumFinEquiv.symm i)
  simp only [Equiv.apply_symm_apply] at this
  exact this

/-- The hidden bits of the private word with number `i`. -/
theorem read_hiddenWord_private (i : Fin pc) :
    ((List.ofFn (step.hiddenWord N term v owners privOrder z)).drop
        (step.privOffset N term v owners privOrder i)).take
        (step.privWidth N term v privOrder i) =
      List.ofFn (z.2 (privOrder.symm i).1 (privOrder.symm i).2) := by
  rw [ofFn_hiddenWord, privOffset, ← List.drop_drop, List.drop_left' List.length_ofFn,
    privWordEquiv_apply]
  exact drop_take_ofFn_sliceFields_symm_block _ _ i

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
