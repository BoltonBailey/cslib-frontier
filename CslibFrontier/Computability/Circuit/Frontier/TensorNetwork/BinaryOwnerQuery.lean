/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryVertexPlacement
import CslibFrontier.Foundations.Data.BitString.Prefix
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.BitString.ZModTwo.Binary

/-!
# Querying an old position's selected owner

The descriptor scan reads the old vertex color and tag offset. In the thin
destination case it also reads the old base permutation and its displacement at
the lane's slot. These data determine the owner word used by the placement sort.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry BitString

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

private theorem routed_tail (a : Fin n × Fin (2 ^ j)) (t : Fin (tagBits (2 ^ j)) → ZMod 2)
    (g : BitString r) :
    (step.geometry.base a, step.geometry.tags a t, step.geometry.rest a g) =
      (A.base a, t + toZModSpace _ (fstBits (sndBits (sndBits (A.shift a)))),
        g + sndBits (sndBits (sndBits (A.shift a)))) := by
  let read := readShrinkLane j r
  let b := read.symm (0, (0 : Fin (2 ^ j)), t, g)
  have h := (step.inputRoute a b).trans (split_add_eq_oldDartRoute A.base A.shift a b)
  rw [show readShrinkLane j r b = (0, 0, t, g) from read.apply_symm_apply _] at h
  exact congrArg (fun (e, _, _, tag, lane) => (e, tag, lane)) h

/-- Compute the selected destination from the old base's color, offset, route
and displacement. The tag and suffix are unchanged on a thick position. -/
private def layoutQuery (useSource : Bool) (x : Fin n) (b : BitString (shrinkBits j r)) :
    Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r :=
  let (mask, slot, tag, lane) := readShrinkLane j r b
  let packed := GeometryNumbering.positions (r := r) (packedNumbers n (tagBits (2 ^ j)))
  if mask (step.geometry.color x) then packed (x, tag, lane) else
    let t := tag + step.geometry.offset x
    if useSource then packed (x, t, lane) else
      let shift := A.shift (x, slot)
      packed ((A.base (x, slot)).1, t + toZModSpace _ (fstBits (sndBits (sndBits shift))),
        lane + sndBits (sndBits (sndBits shift)))

/-- The same graph query reads either bundle end without selecting a different child. -/
private theorem layoutQuery_eq_relocate (useSource : Bool) (x : Fin n)
    (b : BitString (shrinkBits j r)) :
    step.layoutQuery useSource x b = step.outputNumbering.nodes
      (step.geometry.relocate useSource (x, readShrinkLane j r b)) := by
  unfold layoutQuery
  change _ = GeometryNumbering.positions (packedNumbers n _)
    (step.geometry.relocate useSource (x, readShrinkLane j r b))
  generalize readShrinkLane j r b = u
  obtain ⟨mask, slot, t, lane⟩ := u
  by_cases thick : mask (step.geometry.color x) = true
  · simp [thick, relocate, Geometry.place, representative, isThick, Geometry.packed,
      GeometryNumbering.positions]
  · cases first : useSource
    · have route := step.routed_tail (x, slot) (t + step.geometry.offset x) lane
      have eq := congrArg (fun (a, u, v) => (packedNumbers n _ (a.1, u), v)) route
      simpa [thick, first, relocate, Geometry.place, representative, isThick, thinSite, key,
        atBundle, endSlots, GeometryNumbering.positions] using eq.symm
    · simp [thick, relocate, Geometry.place, representative, isThick, thinSite, key,
        atBundle, endSlots, GeometryNumbering.positions]

/-- Dense position key for either bundle end used by a selected motif. -/
def layoutOwner (useSource : Bool) (v : Fin n × BitString (shrinkBits j r)) :
    Fin (n * 2 ^ tagBits (2 ^ j) * 2 ^ r) :=
  let y := step.outputNumbering.nodes
    (step.geometry.relocate useSource (step.inputNumbering.nodes v))
  finProdFinEquiv (y.1, equivFin r y.2)

/-- Read a little-endian interval of digits as one word. -/
def window (word offset width : ℕ) := word / 2 ^ offset % 2 ^ width

private theorem bits_window {a d s : ℕ} (word : BitString a) (z : BitString d)
    (h : ∀ i : Fin d, ∃ k : Fin a, k.val = s + i.val ∧ z i = word k) :
    (equivFin d z).val = window (equivFin a word) s d := by
  apply val_equivFin_eq_div_mod_of_testBit
  intro i
  obtain ⟨k, hk, hz⟩ := h i
  rw [hz, ← hk, testBit_equivFin]

/-- The old dart's full color mask occupies the low bits of its numeric lane. -/
theorem mask_window (b : BitString (shrinkBits j r)) :
    (equivFin _ (fstBits b)).val = window (equivFin _ b) 0 (2 * 2 ^ j + 1) := by
  apply bits_window
  intro i
  exact ⟨_, (Nat.zero_add _).symm, rfl⟩

private theorem slot_window (b : BitString (shrinkBits j r)) :
    (equivFin j (fstBits (sndBits b))).val =
      window (equivFin _ b) (2 * 2 ^ j + 1) j := by
  apply bits_window
  intro i
  exact ⟨_, rfl, rfl⟩

private theorem tag_window (b : BitString (shrinkBits j r)) :
    (equivFin _ (fstBits (sndBits (sndBits b)))).val =
      window (equivFin _ b) (2 * 2 ^ j + 1 + j) (tagBits (2 ^ j)) := by
  apply bits_window
  intro i
  refine ⟨_, ?_, rfl⟩
  simp only [Fin.val_natAdd, Fin.val_castAdd, Nat.add_assoc]

private theorem lane_window (b : BitString (shrinkBits j r)) :
    (equivFin r (sndBits (sndBits (sndBits b)))).val =
      window (equivFin _ b) (2 * 2 ^ j + 1 + j + tagBits (2 ^ j)) r := by
  apply bits_window
  intro i
  refine ⟨_, ?_, rfl⟩
  simp only [Fin.val_natAdd, Nat.add_assoc]

private theorem tag_encode_bits {k : ℕ} (s : BitString k) :
    zmodEquivFin k (toZModSpace (Fin k) s) = equivFin k s := by
  apply congrArg (equivFin k)
  funext i
  exact bitEquiv.apply_symm_apply _

/-- The stored displacement of an outgoing arc contains its tag at this bit window. -/
theorem tagShift_word (a : Fin n × Fin (2 ^ j)) :
    (zmodEquivFin _ (A.tagShift a)).val =
      window (equivFin _ (A.shift a)).val (2 * 2 ^ j + 1 + j) (tagBits (2 ^ j)) :=
  (congrArg Fin.val (tag_encode_bits _)).trans (tag_window _)

/-- The four coordinates used to assign an old dart's bundle, read from its flat lane. -/
theorem bundle_coordinates (b : BitString (shrinkBits j r)) (c : Fin (2 * 2 ^ j + 1)) :
    let (mask, slot, tag, rest) := readShrinkLane j r b
    let word := (equivFin _ b).val
    mask c = word.testBit c.val ∧ slot.val = window word (2 * 2 ^ j + 1) j ∧
      (zmodEquivFin _ tag).val = window word (2 * 2 ^ j + 1 + j) (tagBits (2 ^ j)) ∧
      (equivFin r rest).val = window word (2 * 2 ^ j + 1 + j + tagBits (2 ^ j)) r :=
  ⟨(testBit_equivFin b (Fin.castAdd _ c)).symm, slot_window b,
    (congrArg Fin.val (tag_encode_bits _)).trans (tag_window b), lane_window b⟩

/-- Slot at which the old arc table is read on the thin destination branch. -/
def slotKey (j lane : ℕ) := window lane (2 * 2 ^ j + 1) j

/-- Arithmetic owner key from one base color and offset and one destination
arc record. All coordinates are extracted before the layout choice. -/
def ownerWord (j r : ℕ) (first : Bool) (x lane color offset dest shift : ℕ) : ℕ :=
  let k := tagBits (2 ^ j)
  let low := 2 * 2 ^ j + 1 + j
  let t := window lane low k
  let g := window lane (low + k) r
  let pack (y u v : ℕ) := v + 2 ^ r * (u + 2 ^ k * y)
  if lane.testBit color then pack x t g else
    if first then pack x (t ^^^ offset) g else
      pack dest ((t ^^^ offset) ^^^ window shift low k) (g ^^^ window shift (low + k) r)

/-- Evaluate the exact identifier sent to counting sort with numeric extracts,
XOR and two mixed-radix coordinates. The supplied arc record is indexed by
the old base and the extracted slot. -/
theorem layoutOwner_eq_word (useSource : Bool) (x : Fin n) (b : BitString (shrinkBits j r)) :
    let val := (equivFin _ b).val
    let slot : Fin (2 ^ j) := ⟨slotKey j val, Nat.mod_lt _ (by positivity)⟩
    let a := (x, slot)
    (step.layoutOwner useSource (x, b)).val =
      ownerWord j r useSource x.val val (step.geometry.color x).val
        (zmodEquivFin _ (step.geometry.offset x)).val (A.base a).1.val
        (equivFin _ (A.shift a)).val := by
  let mask := fstBits (b := j + (tagBits (2 ^ j) + r)) b
  let slot := equivFin j (fstBits (sndBits b))
  let t := fstBits (sndBits (sndBits b))
  let g := sndBits (sndBits (sndBits b))
  have hs : (⟨slotKey j (equivFin _ b), Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ j)) = slot :=
    Fin.ext (slot_window b).symm
  have hc : (equivFin _ b).val.testBit (step.geometry.color x).val =
      mask (step.geometry.color x) := by
    exact testBit_equivFin b (Fin.castAdd _ (step.geometry.color x))
  have hsplit : readShrinkLane j r b = (mask, slot, toZModSpace _ t, g) := rfl
  dsimp only
  let number (y : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r) :=
    finProdFinEquiv (y.1, equivFin r y.2)
  change (number (step.outputNumbering.nodes
    (step.geometry.relocate useSource (x, readShrinkLane j r b)))).val = _
  rw [← step.layoutQuery_eq_relocate useSource x b, layoutQuery, hsplit, hs]
  dsimp only
  have pack (y : Fin n) (u : Fin (tagBits (2 ^ j)) → ZMod 2) (v : BitString r) :
      (number (GeometryNumbering.positions (packedNumbers n _) (y, u, v))).val =
        (equivFin r v).val + 2 ^ r * ((zmodEquivFin _ u).val + 2 ^ tagBits (2 ^ j) * y.val) := rfl
  unfold ownerWord
  rw [hc]
  cases thick : mask (step.geometry.color x) <;> cases first : useSource <;>
    simp only [Bool.false_eq_true, ↓reduceIte, pack, val_equivFin_add, val_zmodEquivFin_add,
      tag_encode_bits, t, g, tag_window, lane_window]

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
