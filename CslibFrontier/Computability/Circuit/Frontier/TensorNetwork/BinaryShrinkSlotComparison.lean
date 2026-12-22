/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryArcComparison
import CslibFrontier.Foundations.Data.BitString.Neg
import CslibFrontier.Foundations.Data.BitString.Binary

/-!
# Compare child slot keys at their reference lane

Each arc is grouped by its actual endpoint in the numbered child level.
Normalize its physical identifier by the endpoint's suffix. A real slot
reuses the old CD source ordinal and the existing binary field replacement.
A padding slot changes just the suffix of its own numbered source position.
For the actual endpoint group, `paddingEndpoint` computes the target via
`paddingTarget`, which advances the tag and keeps the suffix unchanged.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout BitString

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

local notation "d" => 2 ^ j
local notation "k" => tagBits (2 ^ j)
local notation "G" => ShrinkVertexStep.geometry step
local notation "pad" => cyclicTag (zmodEquivFin k)
local notation "Id" => Geometry.PaddedSlot G (ShrinkVertexStep.layout step) out

/-- The compact binary dart range has exactly the number of original numbered darts. -/
private theorem compactDartCapacity_eq (n j r : ℕ) :
    compactDartCapacity n (2 ^ j) (tagBits (2 ^ j)) r = arcCount n j r := by
  unfold compactDartCapacity arcCount shrinkBits
  simp only [pow_add]
  ac_rfl

/-- Both slot tags fit one word whenever nine old-dart times output-degree ranges fit. -/
theorem compactCapacity_le (n j r out : ℕ) :
    compactCapacity n (2 ^ j) (tagBits (2 ^ j)) r out ≤ 9 * arcCount n j r * out := by
  have lane : 2 ^ tagBits (2 ^ j) * 2 ^ r ≤ 2 ^ shrinkBits j r := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold shrinkBits; omega)
  have vertices : n * (2 ^ tagBits (2 ^ j) * 2 ^ r) ≤ arcCount n j r :=
    (Nat.mul_le_mul_left n lane).trans
      (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right n (Nat.two_pow_pos j)))
  unfold compactCapacity
  rw [compactDartCapacity_eq]
  calc
    _ ≤ (8 * arcCount n j r) * out + arcCount n j r * out :=
      Nat.add_le_add_left (Nat.mul_le_mul_right out vertices) _
    _ = 9 * arcCount n j r * out := by ring

/-- The real portion of the key reuses the original CD ordinal, with its suffix moved. -/
private theorem compactDart_relative (a : Dart (Fin n) (Fin k → ZMod 2) (BitString r) d)
    (lane : BitString r) :
    (compactDart (shiftDart lane a)).val = (relativeArcNumber n j r lane a).val := by
  obtain ⟨arc, mask, slot, tag, rest⟩ := a
  rw [shiftDart, compactDart_val, relativeArcNumber_word, relativeWord, BitString.val_equivFin_add]
  simp only [shrinkBits, pow_add]
  ac_rfl

/-- The group of a slot is the storage ordinal of its actual selected endpoint. -/
def slotGroup (outgoing : Bool) (a : Id) : Fin ((n * 2 ^ k) * 2 ^ r) :=
  Fin.cast (Nat.mul_assoc _ _ _).symm (compactPosition ((G).paddedEnd pad step.layout outgoing a))

/-- Move only the endpoint lane to zero before comparing its identifier. -/
def slotReference (outgoing : Bool) (a : Id) : Id :=
  (G).shiftSlot (-laneCoord ((G).paddedEnd pad step.layout outgoing a)) a

/-- The comparison part of the slot record, in the actual binary numbering. -/
def childSlotKey (outgoing : Bool) (a : Id) : Fin (compactCapacity n d k r out) :=
  (G).compactIdentifierKey supplyOrder step.layout out
    (step.slotReference outgoing a)

/-- Numeric form of a real slot's reference key from its actual old CD source ordinal. -/
def realSlotWord (n j r out arc endpoint supply subdivision : ℕ) : ℕ :=
  (supply * arcCount n j r + replaceResidual j r arc endpoint) * out + subdivision

/-- Numeric form of a padding slot's reference key, using its actual source position. -/
def paddingSlotWord (n j r out source endpoint subdivision : ℕ) : ℕ :=
  let lane := source % 2 ^ r
  let moved := source - lane + (lane ^^^ (endpoint % 2 ^ r))
  (8 * arcCount n j r) * out + moved * out + subdivision

/-- The base, tag and lane digits of the compact endpoint number. -/
theorem compactPosition_val (a : Position (Fin n) (Fin k → ZMod 2) (BitString r)) :
    (compactPosition a).val =
      let (base, tag, lane) := a
      (equivFin r lane).val + 2 ^ r * ((zmodEquivFin k tag).val + 2 ^ k * base.val) := by
  change _ + _ + (2 ^ k * 2 ^ r) * a.1.val = _
  dsimp only
  rw [Nat.mul_add, Nat.add_assoc, Nat.mul_comm (2 ^ k), Nat.mul_assoc]
  rfl

private theorem compactPosition_mod (a : Position (Fin n) (Fin k → ZMod 2) (BitString r)) :
    (compactPosition a).val % 2 ^ r = (equivFin r (laneCoord a)).val := by
  rw [compactPosition_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (equivFin r _).isLt]
  rfl

/-- The existing native suffix replacement only needs the low lane word of the endpoint. -/
private theorem replace_slotPosition (a : Dart (Fin n) (Fin k → ZMod 2) (BitString r) d)
    (v : Position (Fin n) (Fin k → ZMod 2) (BitString r)) :
    replaceResidual j r (relativeArcNumber n j r 0 a) (compactPosition v) =
      (relativeArcNumber n j r (laneCoord v) a).val := by
  obtain ⟨base, mask, slot, tag, rest⟩ := a
  let b : Bundle (Fin n) (Fin k → ZMod 2) (BitString r) d := (base, tag, laneCoord v)
  have raw : relativeArcNumber n j r 0 (base, mask, slot, tag, rest) =
      arcNumber n d (shrinkBits j r) (base,
        (readShrinkLane j r).symm (mask, slot, tag, rest)) := by
    exact relativeArcNumber_zero (base, mask, slot, tag, rest)
  have low : (bundleNumber n j r b).val % 2 ^ r = (equivFin r (laneCoord v)).val := by
    change ((equivFin r (laneCoord v)).val + 2 ^ r * _) % 2 ^ r = _
    simp [Nat.mod_eq_of_lt (equivFin r (laneCoord v)).isLt]
  rw [raw, replaceResidual_eq]
  have eq := relativeTicket_eq b base ((readShrinkLane j r).symm (mask, slot, tag, rest))
  rw [Equiv.apply_symm_apply] at eq
  change relativeTicket j r _ _ = (relativeArcNumber n j r (laneCoord v)
    (base, mask, slot, tag, rest)).val at eq
  rw [← eq]
  unfold relativeTicket
  rw [compactPosition_mod, low]

/-- The real reference comparison agrees with the native arithmetic on the physical row. -/
theorem childSlotKey_real (outgoing : Bool) (e : Supply) (a : (G).Motif)
    (i : Fin (keptCount d out step.layout e)) :
    let slot : Id := .inl ⟨e, a, i⟩
    (step.childSlotKey outgoing slot).val =
      realSlotWord n j r out (relativeArcNumber n j r 0 a.val)
        (step.slotGroup outgoing slot) (supplyOrder.symm e) i.val := by
  let slot : Id := .inl ⟨e, a, i⟩
  let v := (G).paddedEnd pad step.layout outgoing slot
  change ((G).compactIdentifierKey supplyOrder step.layout out
    (.inl ⟨e, (G).shiftMotif (-laneCoord v) a, i⟩)).val = _
  rw [compactIdentifierKey_real, BitString.neg_eq_self]
  change ((supplyOrder.symm e).val * compactDartCapacity n d k r +
    (compactDart (shiftDart (laneCoord v) a.val)).val) * out + i.val = _
  rw [compactDart_relative, compactDartCapacity_eq]
  unfold realSlotWord
  change _ = (_ + replaceResidual j r (relativeArcNumber n j r 0 a.val)
    (compactPosition v)) * out + _
  rw [replace_slotPosition]

/-- The padding reference comparison changes only the low lane word of its actual source. -/
theorem childSlotKey_padding (outgoing : Bool)
    (a : Position (Fin n) (Fin k → ZMod 2) (BitString r))
    (i : Fin (out - physicalDegree d out step.layout)) :
    let slot : Id := .inr (a, i)
    (step.childSlotKey outgoing slot).val =
      paddingSlotWord n j r out (compactPosition a)
        (step.slotGroup outgoing slot) i.val := by
  let slot : Id := .inr (a, i)
  let v := (G).paddedEnd pad step.layout outgoing slot
  change ((G).compactIdentifierKey supplyOrder step.layout out
    (.inr (shiftPosition (-laneCoord v) a, i))).val = _
  rw [compactIdentifierKey_padding, compactDartCapacity_eq, BitString.neg_eq_self]
  change _ = paddingSlotWord n j r out (compactPosition a) (compactPosition v) i.val
  unfold paddingSlotWord
  simp only [compactPosition_mod]
  obtain ⟨x, tag, lane⟩ := a
  rw [compactPosition_val, compactPosition_val]
  have added := BitString.val_equivFin_add lane (laneCoord v)
  change (8 * arcCount n j r) * out +
      ((equivFin r (lane + laneCoord v)).val + 2 ^ r *
        ((zmodEquivFin k tag).val + 2 ^ k * x.val)) * out + i.val = _
  rw [added]
  change _ = (8 * arcCount n j r) * out +
    (((equivFin r lane).val + 2 ^ r * ((zmodEquivFin k tag).val + 2 ^ k * x.val)) -
      (equivFin r lane).val + ((equivFin r lane).val ^^^ (equivFin r (laneCoord v)).val)) * out +
    i.val
  rw [Nat.add_sub_cancel_left, Nat.add_comm (2 ^ r * _)]

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout BitString

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

/-- Advance the tag and keep the original base and suffix in a flat padding position. -/
def paddingTarget (k r word : ℕ) : ℕ :=
  let tags := 2 ^ k
  let lanes := 2 ^ r
  let packed := word / lanes
  (packed / tags * tags + (packed + 1) % tags) * lanes + word % lanes

/-- The padding target formula computes the actual cyclic-tag position at the other end. -/
theorem paddingEndpoint (outgoing : Bool) (v : Position (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2)
    (BitString r)) (s : Fin (out - physicalDegree (2 ^ j) out step.layout)) :
    let word := (compactPosition v).val
    (step.slotGroup outgoing (.inr (v, s))).val =
      if outgoing then word else paddingTarget (tagBits (2 ^ j)) r word := by
  cases outgoing with
  | true => rfl
  | false =>
    obtain ⟨x, t, g⟩ := v
    let k := tagBits (2 ^ j)
    let tags := 2 ^ k
    let lanes := 2 ^ r
    let tag := (zmodEquivFin k t).val
    let lane := (BitString.equivFin r g).val
    let packed := tag + tags * x.val
    have gLt : lane < lanes := (BitString.equivFin r g).isLt
    have tLt : tag < tags := (zmodEquivFin k t).isLt
    have gdiv : (lane + lanes * packed) / lanes = packed := by
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt gLt, Nat.zero_add]
    have gmod : (lane + lanes * packed) % lanes = lane := by simp [Nat.mod_eq_of_lt gLt]
    have tdiv : packed / tags = x.val := by
      dsimp [packed]
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt tLt, Nat.zero_add]
    have tmod : (packed + 1) % tags = (tag + 1) % tags := by
      rw [show packed + 1 = tag + 1 + tags * x.val by dsimp [packed]; omega,
        Nat.add_mul_mod_self_left]
    have rotated : (zmodEquivFin k (cyclicTag (zmodEquivFin k) t)).val = (tag + 1) % tags := by
      change (zmodEquivFin k ((zmodEquivFin k).symm (finRotate tags (zmodEquivFin k t)))).val = _
      rw [Equiv.apply_symm_apply, finRotate_apply]
      change (tag + 1 % tags) % tags = _
      exact Nat.add_mod_mod ..
    change (compactPosition (x, cyclicTag (zmodEquivFin k) t, g)).val =
      paddingTarget k r (compactPosition (x, t, g)).val
    rw [compactPosition_val, compactPosition_val]
    change lane + lanes * ((zmodEquivFin k (cyclicTag (zmodEquivFin k) t)).val + tags * x.val) =
      paddingTarget k r (lane + lanes * packed)
    dsimp only [paddingTarget]
    rw [gdiv, gmod, tdiv, tmod, rotated]
    dsimp only [tags, lanes]
    ac_rfl

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
