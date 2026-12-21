/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryVertexPlacement
import CslibFrontier.Foundations.Data.BitString.Binary

/-!
# Bundle order from source-relative arc numbers

Write the dart's residual lane relative to the bundle's source lane before
numbering it. Joint translation preserves this key. Sorting the thick wires
and CD motifs separately by this key fixes both enumerations in the expansion.

## Main results

* `relativeArcNumber_word` gives the numeric key and `relativeArcNumber_shift` proves
  invariance under simultaneous translation of the lane and dart.
* `relativeHeavy_strict` and `relativeMotif_strict` certify the two enumerations of
  `relativeBundleOrder`.
* `PlacementTable.Tables.arcNumber_coordinates` recovers the source, slot and lane.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry

/-- Old arc number, with the original outgoing slot and complete binary lane. -/
@[expose] def arcNumber (n d bits : ℕ) : Arc n d bits ≃ Fin (n * d * 2 ^ bits) :=
  (finProdFinEquiv.prodCongr (BitString.equivFin bits)).trans finProdFinEquiv

/-- Translate the residual lane, reassemble the old lane, and number the old dart. -/
def relativeArcNumber (n j r : ℕ) (lane : BitString r) :
    Dart (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2) (BitString r) (2 ^ j) ≃
      Fin (n * 2 ^ j * 2 ^ shrinkBits j r) :=
  let move := (Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr
    ((Equiv.refl _).prodCongr (Equiv.addRight lane)))
  ((Equiv.refl _).prodCongr (move.trans (readShrinkLane j r).symm)).trans (arcNumber _ _ _)

/-- A zero reference lane recovers the original numbered arc. -/
theorem relativeArcNumber_zero {n j r : ℕ}
    (e : Dart (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2) (BitString r) (2 ^ j)) :
    relativeArcNumber n j r 0 e = arcNumber n _ _ (e.1, (readShrinkLane j r).symm e.2) := by
  obtain ⟨a, mask, slot, tag, rest⟩ := e
  change arcNumber n _ _ (a, (readShrinkLane j r).symm (mask, slot, tag, rest + 0)) = _
  rw [add_zero]

private theorem appendValue {a b : ℕ} (u : BitString a) (v : BitString b) :
    (BitString.equivFin _ (Fin.append u v)).val =
      (BitString.equivFin _ u).val + 2 ^ a * (BitString.equivFin _ v).val := by
  rw [← BitString.lsbValue_ofFn, List.ofFn_fin_append, BitString.lsbValue_append,
    List.length_ofFn, BitString.lsbValue_ofFn, BitString.lsbValue_ofFn]

/-- Numeric comparison key for a class sublist, with XOR on the residual lane. -/
@[expose] def relativeWord (j r arc mask slot tag rest lane : ℕ) : ℕ :=
  let d := 2 ^ j
  mask + 2 ^ (2 * d + 1) * (slot + d * (tag + 2 ^ tagBits d * (rest ^^^ lane))) +
    2 ^ shrinkBits j r * arc

/-- The comparison key on machine words equals the identifier used by the weighted term. -/
theorem relativeArcNumber_word {n j r : ℕ} (lane : BitString r)
    (a : Fin n × Fin (2 ^ j)) (mask slot tag rest) :
    (relativeArcNumber n j r lane (a, mask, slot, tag, rest)).val =
      relativeWord j r (finProdFinEquiv a) (BitString.equivFin _ mask) slot
        (BitString.zmodEquivFin _ tag) (BitString.equivFin _ rest) (BitString.equivFin _ lane) := by
  let sh := (BitString.toZModSpace (Fin (tagBits (2 ^ j)))).symm tag
  change (BitString.equivFin _ (Fin.append mask (Fin.append ((BitString.equivFin j).symm slot)
      (Fin.append sh (rest + lane))))).val + 2 ^ shrinkBits j r * (finProdFinEquiv a).val = _
  simp only [appendValue, Equiv.apply_symm_apply, BitString.val_equivFin_add]
  unfold relativeWord
  rfl

/-- Translating a dart and its bundle by the same residual word preserves the relative ID. -/
theorem relativeArcNumber_shift {n j r : ℕ} (lane t : BitString r) (e) :
    relativeArcNumber n j r (lane + t) (shiftDart t e) = relativeArcNumber n j r lane e := by
  obtain ⟨a, mask, slot, tag, g⟩ := e
  have h : (g + t) + (lane + t) = g + lane := by
    rw [add_add_add_comm, BitString.add_self, add_zero]
  change arcNumber _ _ _ (a, (readShrinkLane j r).symm (mask, slot, tag, (g + t) + (lane + t))) = _
  rw [h]
  rfl

/-- Increasing enumeration of a finite type through an injective numeric key. -/
private def sortedBy {α : Type} [Fintype α] {m size : ℕ} (key : α ↪ Fin m)
    (card : Fintype.card α = size) : Fin size ≃ α :=
  letI := LinearOrder.lift' key key.injective
  (Fintype.orderIsoFinOfCardEq α card).toEquiv

private theorem sortedBy_strict {α : Type} [Fintype α] {m size : ℕ} (key : α ↪ Fin m)
    (card : Fintype.card α = size) : StrictMono (fun i => key (sortedBy key card i)) := by
  let := LinearOrder.lift' key key.injective
  exact (Fintype.orderIsoFinOfCardEq α card).strictMono

variable {n j r : ℕ} (G : Geometry (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2)
  (BitString r) (2 ^ j))

/-- Surviving source lane of a physical bundle. -/
@[expose] def bundleLane {X T L : Type*} {d : ℕ} : Bundle X T L d → L
  | (_, _, lane) => lane

/-- Source-relative numeric key of a thick arc in the specified bundle. -/
private def heavyKey (b) : {a : G.Heavy // G.heavyBundle a = b} ↪
    Fin (n * 2 ^ j * 2 ^ shrinkBits j r) :=
  ⟨fun a => relativeArcNumber n j r (bundleLane b) a.val.val,
    fun _ _ h => Subtype.ext (Subtype.ext ((relativeArcNumber ..).injective h))⟩

/-- Source-relative numeric key of a CD occurrence in the specified bundle. -/
private def motifKey (b) : {a : G.Motif // G.assignedBundle a = b} ↪
    Fin (n * 2 ^ j * 2 ^ shrinkBits j r) :=
  ⟨fun a => relativeArcNumber n j r (bundleLane b) a.val.val,
    fun _ _ h => Subtype.ext (Subtype.ext ((relativeArcNumber ..).injective h))⟩

/-- The physical packing uses increasing relative arc numbers within each class. -/
def relativeBundleOrder : G.BundleOrder where
  heavy b := sortedBy (heavyKey G b) (by
    simpa only [← Nat.card_eq_fintype_card] using G.card_heavyBundle b)
  motif b := sortedBy (motifKey G b) (by
    simpa only [← Nat.card_eq_fintype_card] using G.card_assignedBundle b)

/-- Every thick-wire sublist is strictly increasing in relative ID. -/
theorem relativeHeavy_strict (b : Bundle (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2)
    (BitString r) (2 ^ j)) : StrictMono (fun i =>
    relativeArcNumber n j r (bundleLane b) ((relativeBundleOrder G).abArc b i)) :=
  sortedBy_strict (heavyKey G b) _

/-- Every CD sublist is strictly increasing in relative ID. -/
theorem relativeMotif_strict (b : Bundle (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2)
    (BitString r) (2 ^ j)) : StrictMono (fun i =>
    relativeArcNumber n j r (bundleLane b) ((relativeBundleOrder G).cdArc b i)) :=
  sortedBy_strict (motifKey G b) _

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.Tables

open ShrinkVertexStep

/-- Splitting the arc number first recovers the graph row and lane. Splitting the row
then recovers the source vertex and outgoing slot. -/
theorem arcNumber_coordinates {n d bits : ℕ} (a : Fin n × Fin d) (b : BitString bits) :
    let idx := (arcNumber n d bits (a, b)).val
    let q := a.1.val * d + a.2.val
    idx / 2 ^ bits = q ∧ idx % 2 ^ bits = (BitString.equivFin _ b).val ∧
      q / d = a.1.val ∧ q % d = a.2.val ∧ q < n * d := by
  intro idx q
  have number : q = (finProdFinEquiv a).val := by
    change a.1.val * d + a.2.val = a.2.val + d * a.1.val
    ac_rfl
  have outer := finProdFinEquiv.symm_apply_apply (finProdFinEquiv a, BitString.equivFin _ b)
  have inner := finProdFinEquiv.symm_apply_apply a
  rw [number]
  exact ⟨congrArg (fun x => x.1.val) outer, congrArg (fun x => x.2.val) outer,
    congrArg (fun x => x.1.val) inner, congrArg (fun x => x.2.val) inner,
    (finProdFinEquiv a).isLt⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.Tables
