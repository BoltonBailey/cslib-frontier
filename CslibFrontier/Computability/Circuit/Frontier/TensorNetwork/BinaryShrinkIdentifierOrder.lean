/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkPaddedRouting
public import CslibFrontier.Foundations.Data.BitString.ZModTwo.EquivFin

/-!
# A numeric order on the slot identifiers of a binary shrinking step

Ranking the slots at each endpoint (`Geometry.relativeSlots`) needs a linear order on the
padded slot identifiers. For binary tags and lanes, this file gives each identifier a number
built from its actual coordinates, written in mixed radix, and orders identifiers by that
number. A real slot is numbered by its supply edge, the source dart of its motif and its
subdivision index. A padding slot is numbered by its source position and its index, in a
range above all real slots.

## Main definitions

* `Geometry.compactDart`, `Geometry.compactPosition`: number a dart by its base, mask,
  slot, tag and lane, and a position by its base, tag and lane.
* `Geometry.compactIdentifierKey`: number a real or padding slot identifier.
* `Geometry.compactIdentifierOrder`: order the identifiers by their numbers.
* `Geometry.compactDart_val`, `Geometry.compactIdentifierKey_real` and
  `Geometry.compactIdentifierKey_padding` give these numbers as explicit formulas.

This file contains definitions only. The first property of each definition is built into its
type: `Geometry.compactDart` and `Geometry.compactPosition` are equivalences,
`Geometry.compactIdentifierKey` is an embedding, and the order is the order of its values.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Geometry

open SixPartyLayout

variable {n d k r : ℕ}

/-- The number of darts with base in `Fin n`, `k` tag bits and `r` lane bits. -/
abbrev compactDartCapacity (n d k r : ℕ) :=
  (n * d) * (((2 ^ r * 2 ^ k) * d) * 2 ^ (2 * d + 1))

/-- The size of the range of `compactIdentifierKey`: `out` numbers for each of the eight supply
edges and each dart, then `out` numbers for each position. -/
abbrev compactCapacity (n d k r out : ℕ) :=
  (8 * compactDartCapacity n d k r) * out + (n * (2 ^ k * 2 ^ r)) * out

/-- Number a pair with the first coordinate as the low digit. -/
private def lowCoordinate (a b : ℕ) : Fin a × Fin b ≃ Fin (b * a) :=
  (Equiv.prodComm _ _).trans finProdFinEquiv

/-- Number a dart by its base arc, mask, slot, tag and lane. -/
def compactDart : Dart (Fin n) (Fin k → ZMod 2) (BitString r) d ≃
    Fin (compactDartCapacity n d k r) :=
  (finProdFinEquiv.prodCongr
    (((BitString.equivFin (2 * d + 1)).prodCongr
      (((Equiv.refl (Fin d)).prodCongr
        (((BitString.zmodEquivFin k).prodCongr (BitString.equivFin r)).trans
          (lowCoordinate _ _))).trans (lowCoordinate _ _))).trans (lowCoordinate _ _))).trans
    finProdFinEquiv

/-- The number of a dart: the mask is the lowest digit, then the slot, the tag and the lane,
and the base arc is the highest. -/
theorem compactDart_val (a : Fin n × Fin d) (mask : BitString (2 * d + 1))
    (slot : Fin d) (tag : Fin k → ZMod 2) (lane : BitString r) :
    (compactDart (a, mask, slot, tag, lane)).val =
      (BitString.equivFin _ mask).val + 2 ^ (2 * d + 1) *
        (slot.val + d * ((BitString.zmodEquivFin _ tag).val +
          2 ^ k * (BitString.equivFin _ lane).val)) +
      (((2 ^ r * 2 ^ k) * d) * 2 ^ (2 * d + 1)) * (finProdFinEquiv a).val := by
  rfl

/-- Number a position by its base, tag and lane, with the lane as the lowest digit. -/
@[expose] def compactPosition : Position (Fin n) (Fin k → ZMod 2) (BitString r) ≃
    Fin (n * (2 ^ k * 2 ^ r)) :=
  ((Equiv.refl (Fin n)).prodCongr
    (((BitString.zmodEquivFin k).prodCongr (BitString.equivFin r)).trans finProdFinEquiv)).trans
      finProdFinEquiv

variable (G : Geometry (Fin n) (Fin k → ZMod 2) (BitString r) d)
  (supply : Fin 8 ≃ Supply) (first : Bool) (out : ℕ)

/-- Number a padded slot identifier. A real slot `⟨e, m, i⟩` gets the digits
`(supply.symm e, compactDart m, i)`, from high to low. A padding slot `(v, i)` gets the
digits `(compactPosition v, i)`, offset past all real slots. -/
def compactIdentifierKey : G.PaddedSlot first out ↪ Fin (compactCapacity n d k r out) :=
  let real : G.PhysicalSlot first out ↪ Fin ((8 * compactDartCapacity n d k r) * out) :=
    (Function.Embedding.sigmaMap (β' := fun _ => Fin _ × Fin out) supply.symm.toEmbedding
      fun e => ((Function.Embedding.subtype _).trans compactDart.toEmbedding).prodMap
        (Fin.castLEEmb (keptCount_le_out out first e))).trans
    ((Equiv.sigmaEquivProd _ _).trans ((Equiv.prodAssoc _ _ _).symm.trans
      ((finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv))).toEmbedding
  let padding : Position (Fin n) (Fin k → ZMod 2) (BitString r) ×
      Fin (out - physicalDegree d out first) ↪ Fin ((n * (2 ^ k * 2 ^ r)) * out) :=
    (compactPosition.toEmbedding.prodMap (Fin.castLEEmb (Nat.sub_le _ _))).trans
      finProdFinEquiv.toEmbedding
  (real.sumMap padding).trans finSumFinEquiv.toEmbedding

/-- Order the padded slot identifiers by `compactIdentifierKey`. -/
@[expose, instance_reducible] def compactIdentifierOrder : LinearOrder (G.PaddedSlot first out) :=
  LinearOrder.lift' (compactIdentifierKey G supply first out)
    (compactIdentifierKey G supply first out).injective

/-- The number of a real slot identifier. -/
theorem compactIdentifierKey_real (e : Supply) (a : G.Motif) (i : Fin (keptCount d out first e)) :
    (compactIdentifierKey G supply first out (.inl ⟨e, a, i⟩)).val =
      ((supply.symm e).val * compactDartCapacity n d k r + (compactDart a.val).val) * out +
        i.val := by
  change i.val + out * ((compactDart a.val).val +
    compactDartCapacity n d k r * (supply.symm e).val) = _
  ac_rfl

/-- The number of a padding slot identifier, offset past the
`(8 * compactDartCapacity n d k r) * out` numbers of the real slots. -/
theorem compactIdentifierKey_padding (a : Position (Fin n) (Fin k → ZMod 2) (BitString r))
    (i : Fin (out - physicalDegree d out first)) :
    (compactIdentifierKey G supply first out (.inr (a, i))).val =
      (8 * compactDartCapacity n d k r) * out + (compactPosition a).val * out + i.val := by
  change (8 * compactDartCapacity n d k r) * out + (i.val + out * (compactPosition a).val) = _
  ac_rfl

end Cslib.Circuits.Frontier.ShrinkPacking.Geometry
