/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryOriginalPortRecords
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyNetwork
import CslibFrontier.Foundations.Data.BitString.Binary
import Mathlib.GroupTheory.Perm.Fin

/-!
# The cyclic butterfly as a padded numbered level

A cyclic butterfly on `h` cursors has positions `(cursor, lane)` and, at each position, a stay
arc and a flip arc to the next cursor. A numbered binary level (`BinaryLane.Level h d h`) has
`d` outgoing slots per base vertex and moves along each slot by a fixed rotation of the base
and a fixed translation of an `h`-bit lane. This file embeds the butterfly in such a level for
any degree `d ≥ 2`: the base is the cursor cycle, the lane is the binary lane number, slots zero
and one carry the stay and flip arcs, and every further slot advances the cursor with zero lane
displacement. A routed butterfly arc keeps its slot number on arrival, so the four half-wires
selected at a position are exactly the outgoing stay, outgoing flip, incoming stay and incoming
flip arcs of the butterfly, in the order of `Butterfly.packetArc`.

## Main definitions

* `BinaryLane.butterflyPortSlot`: the stay and flip slots as slots zero and one.
* `BinaryLane.paddedButterflyLevel`: the padded numbered level of the cyclic butterfly.
* `BinaryLane.numberedButterflyPosition`, `BinaryLane.numberedButterflyArc`: butterfly positions
  and arcs in numbered coordinates.
* `BinaryLane.bucketHalfSlot`: the four half-slots in the order of `Butterfly.packetArc`.

## Main results

* `BinaryLane.paddedButterfly_route_arc`: routing an embedded arc reaches the butterfly target
  in the same slot.
* `BinaryLane.paddedButterfly_bucket_arcs`: the four selected half-arcs of a position are the
  embedded four packet arcs.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  §14.3, proof of Theorem 14.1(2), “Routing the rows” (p. 61)][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Cslib.WordRAM.RegisterTrace.Compiler

/-- The stay and flip slots are numbers zero and one in the padded degree. -/
@[expose] def butterflyPortSlot {d : ℕ} (hd : 2 ≤ d) : Bool ↪ Fin d where
  toFun b := ⟨b.toNat, (Bool.toNat_lt b).trans_le hd⟩
  inj' a b e := by cases a <;> cases b <;> simp_all

/-- The padded numbered level of the cyclic butterfly on at least two cursors. Every slot
advances the cursor. Slot one flips the lane bit of the current cursor, and every other slot
leaves the lane unchanged. -/
def paddedButterflyLevel {h : ℕ} (hh : 2 ≤ h) (d : ℕ) : Level h d h where
  base := (finRotate h).prodCongr (Equiv.refl _)
  loopless a := Equiv.Perm.mem_supportFinset_iff.mp
    ((supportFinset_finRotate_of_le hh).symm ▸ Finset.mem_univ a.1)
  shift := fun (cursor, slot) =>
    if slot.val = 1 then
      (BitString.equivFin h).symm
        ⟨2 ^ cursor.val, Nat.pow_lt_pow_right Nat.one_lt_two cursor.isLt⟩
    else 0

/-- Every slot of the padded level advances the cursor. -/
theorem paddedButterflyLevel_base {h : ℕ} (hh : 2 ≤ h) (d : ℕ) (x : Fin h × Fin d) :
    (paddedButterflyLevel hh d).base x = (finRotate h x.1, x.2) := by
  unfold paddedButterflyLevel
  rfl

/-- Slot one of the padded level flips the lane bit of the current cursor, and every other slot
leaves the lane unchanged. -/
theorem paddedButterflyLevel_shift {h : ℕ} (hh : 2 ≤ h) (d : ℕ) (cursor : Fin h)
    (slot : Fin d) :
    (paddedButterflyLevel hh d).shift (cursor, slot) =
      if slot.val = 1 then
        (BitString.equivFin h).symm
          ⟨2 ^ cursor.val, Nat.pow_lt_pow_right Nat.one_lt_two cursor.isLt⟩
      else 0 := by
  unfold paddedButterflyLevel
  rfl

/-- The lane number of a butterfly position, read as a binary lane. -/
@[expose] def numberedButterflyPosition (h : ℕ) :
    Butterfly.Position h ≃ NumberedPosition h h :=
  (Equiv.refl _).prodCongr (BitString.equivFin h).symm

/-- A butterfly arc leaves its numbered position on its stay or flip slot. -/
@[expose] def numberedButterflyArc {h d : ℕ} (hd : 2 ≤ d) :
    Butterfly.Arc h ↪ Arc h d h where
  toFun := fun ((cursor, lane), side) =>
    ((cursor, butterflyPortSlot hd side), (BitString.equivFin h).symm lane)
  inj' := by
    rintro ⟨⟨c, x⟩, b⟩ ⟨⟨c', x'⟩, b'⟩ equal
    obtain ⟨baseEq, laneEq⟩ := Prod.mk.inj equal
    obtain ⟨rfl, slotEq⟩ := Prod.mk.inj baseEq
    obtain rfl := (BitString.equivFin h).symm.injective laneEq
    obtain rfl := (butterflyPortSlot hd).injective slotEq
    rfl

/-- Routing an embedded butterfly arc reaches the numbered target of the arc, in the same
slot. -/
theorem paddedButterfly_route_arc {h d : ℕ} (hh : 2 ≤ h) (hd : 2 ≤ d)
    (v : Butterfly.Position h) (b : Bool) :
    let dest := numberedButterflyPosition h (Butterfly.target (v, b))
    (paddedButterflyLevel hh d).route (numberedButterflyArc hd (v, b)) =
      ((dest.1, butterflyPortSlot hd b), dest.2) := by
  obtain ⟨c, lane⟩ := v
  cases b
  · exact Prod.ext rfl (add_zero _)
  · refine Prod.ext rfl ?_
    let mask : Fin (2 ^ h) := ⟨2 ^ c.val, Nat.pow_lt_pow_right Nat.one_lt_two c.isLt⟩
    change (BitString.equivFin h).symm lane + (BitString.equivFin h).symm mask =
      (BitString.equivFin h).symm (Butterfly.across c lane true)
    apply (BitString.equivFin h).injective
    apply Fin.ext
    simp only [BitString.val_equivFin_add, Equiv.apply_symm_apply]
    rfl

/-- Inverse routing at an arrival slot reads the embedded incoming butterfly arc. -/
private theorem paddedButterfly_arrival_arc {h d : ℕ} (hh : 2 ≤ h) (hd : 2 ≤ d)
    (v : Butterfly.Position h) (b : Bool) :
    let dest := numberedButterflyPosition h v
    (paddedButterflyLevel hh d).route.symm ((dest.1, butterflyPortSlot hd b), dest.2) =
      numberedButterflyArc hd (Butterfly.incoming v b) := by
  have route := paddedButterfly_route_arc hh hd (Butterfly.incoming v b).1 b
  rw [show ((Butterfly.incoming v b).1, b) = Butterfly.incoming v b from rfl,
    Butterfly.target_incoming] at route
  exact (Equiv.symm_apply_eq _).mpr route.symm

/-- The departure slots and then the arrival slots of the stay and flip ports, in the port
order of `Butterfly.packetArc`. -/
@[expose] def bucketHalfSlot {d : ℕ} (hd : 2 ≤ d) : Fin 4 → Fin d ⊕ Fin d :=
  ![.inl (butterflyPortSlot hd false), .inl (butterflyPortSlot hd true),
    .inr (butterflyPortSlot hd false), .inr (butterflyPortSlot hd true)]

/-- The four selected half-arcs of a numbered butterfly position are its embedded outgoing
stay, outgoing flip, incoming stay and incoming flip arcs. -/
theorem paddedButterfly_bucket_arcs {h d : ℕ} (hh : 2 ≤ h) (hd : 2 ≤ d)
    (v : Butterfly.Position h) (i : Fin 4) :
    (paddedButterflyLevel hh d).halfArc (numberedButterflyPosition h v)
        (bucketHalfSlot hd i) =
      numberedButterflyArc hd (Butterfly.packetArc v i) := by
  fin_cases i
  exacts [rfl, rfl, paddedButterfly_arrival_arc hh hd v false,
    paddedButterfly_arrival_arc hh hd v true]

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
