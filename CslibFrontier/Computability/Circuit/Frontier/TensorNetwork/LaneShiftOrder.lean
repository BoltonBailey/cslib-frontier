/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftGeometry
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRelativeArcOrder
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedABFields
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkGridLocality

/-!
# Relative bundle order under lane translation

The ordering key subtracts the lane of the bundle. Translating both
the bundle and the dart preserves that key. A strictly increasing map
on the resulting finite list of indices fixes each index.

The translated demand and the thick AB widths consequently require
agreement only on the demand darts of the chosen motif.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout

variable {n j r : ℕ}
  (G : Geometry (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2) (BitString r) (2 ^ j))
  (commutes : ∀ a g t, G.rest a (g + t) = G.rest a g + t) (t : BitString r)

local notation "Bdl" => Bundle (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2) (BitString r) (2 ^ j)
local notation "Drt" => Dart (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2) (BitString r) (2 ^ j)

private theorem bundleLane_laneShift (b : Bdl) :
    bundleLane (shiftPosition t b) = bundleLane b + t := rfl

/-- Translating one class of wires preserves the sorted positions. The induced map
of finite indices is strictly increasing, so it fixes every index. -/
private theorem relativeOrder_laneShift {α : Type} (assign : α → Bdl) (arc : α → Drt) {s : ℕ}
    (order : ∀ b, Fin s ≃ {a // assign a = b})
    (sorted : ∀ b, StrictMono fun i =>
      relativeArcNumber n j r (bundleLane b) (arc (order b i).val))
    (shift : α → α) (dart : ∀ a, arc (shift a) = shiftDart t (arc a))
    (bundle : ∀ a, assign (shift a) = shiftPosition t (assign a))
    (b) (i : Fin s) : (order (shiftPosition t b) i).val = shift (order b i).val := by
  let translated (k : Fin s) : {a // assign a = shiftPosition t b} :=
    ⟨shift (order b k).val, by rw [bundle, (order b k).property]⟩
  have strict : StrictMono ((order (shiftPosition t b)).symm ∘ translated) := by
    intro k l h
    apply (sorted (shiftPosition t b)).lt_iff_lt.mp
    simp only [Function.comp_apply, Equiv.apply_symm_apply, translated, bundleLane_laneShift,
      dart, relativeArcNumber_shift]
    exact sorted b h
  exact congrArg Subtype.val ((order _).eq_symm_apply.mp strict.apply_eq.symm)

private theorem motifOrder_mk (O : G.BundleOrder) (b : Bdl) (i : Fin (3 * quarter (2 ^ j))) :
    O.motifOrder (b, i) = (O.motif b i).val :=
  rfl

/-- **The relative order of the thick wires commutes with translation.** -/
private theorem relativeHeavy_laneShift (b : Bdl) (i : Fin (quarter (2 ^ j))) :
    ((relativeBundleOrder G).heavy (shiftPosition t b) i).val =
      G.shiftHeavy t ((relativeBundleOrder G).heavy b i).val :=
  relativeOrder_laneShift t G.heavyBundle Subtype.val (relativeBundleOrder G).heavy
    (relativeHeavy_strict G) (G.shiftHeavy t) (fun _ => rfl)
    (G.heavyBundle_laneShift t) b i

include commutes

/-- **The relative order of the motifs commutes with translation.** -/
private theorem relativeMotif_laneShift (b : Bdl) (i : Fin (3 * quarter (2 ^ j))) :
    ((relativeBundleOrder G).motif (shiftPosition t b) i).val =
      G.shiftMotif t ((relativeBundleOrder G).motif b i).val :=
  relativeOrder_laneShift t G.assignedBundle Subtype.val (relativeBundleOrder G).motif
    (relativeMotif_strict G) (G.shiftMotif t) (fun _ => rfl)
    (G.assignedBundle_laneShift commutes t) b i

omit commutes in
private theorem abArc_laneShift (b : Bdl) (i : Fin (quarter (2 ^ j))) :
    (relativeBundleOrder G).abArc (shiftPosition t b) i =
      shiftDart t ((relativeBundleOrder G).abArc b i) :=
  congrArg Subtype.val (relativeHeavy_laneShift G t b i)

private theorem cdArc_laneShift (b : Bdl) (i : Fin (3 * quarter (2 ^ j))) :
    (relativeBundleOrder G).cdArc (shiftPosition t b) i =
      shiftDart t ((relativeBundleOrder G).cdArc b i) :=
  congrArg Subtype.val (relativeMotif_laneShift G commutes t b i)

/-- The bundle position of a translated motif: the translated bundle, at the same index. -/
theorem motifOrder_laneShift (m : G.Motif) :
    (relativeBundleOrder G).motifOrder.symm (G.shiftMotif t m) =
      (shiftPosition t ((relativeBundleOrder G).motifOrder.symm m).1,
        ((relativeBundleOrder G).motifOrder.symm m).2) := by
  rw [Equiv.symm_apply_eq, motifOrder_mk, relativeMotif_laneShift G commutes, ← motifOrder_mk,
    Prod.mk.eta, Equiv.apply_symm_apply]

/-- Either oriented AB dart translates with the motif. -/
theorem abDart_laneShift (m : G.Motif) (outgoing : Bool) (i : Fin (quarter (2 ^ j))) :
    (relativeBundleOrder G).abDart (G.shiftMotif t m) outgoing i =
      shiftDart t ((relativeBundleOrder G).abDart m outgoing i) := by
  cases outgoing <;>
    simp [BundleOrder.abDart, motifOrder_laneShift G commutes, abArc_laneShift G,
      G.move_laneShift commutes]

/-- The demand of a translated motif is its demand in the translated widths. -/
private theorem demandAt_laneShift_comp (w : Drt → ℕ) (m : G.Motif) :
    (relativeBundleOrder G).demandAt w (G.shiftMotif t m) =
      (relativeBundleOrder G).demandAt (w ∘ shiftDart t) m := by
  unfold BundleOrder.demandAt BundleOrder.demandWidths
  rw [motifOrder_laneShift G commutes]
  simp only [Function.comp_def, abArc_laneShift G, cdArc_laneShift G commutes]

/-- **The demand of a translated motif**, from the translated widths of its demand darts. -/
theorem demandAt_laneShift {w w' : Drt → ℕ} (m : G.Motif)
    (h : ∀ e, (relativeBundleOrder G).DemandDart m e → w' (shiftDart t e) = w e) :
    (relativeBundleOrder G).demandAt w' (G.shiftMotif t m) =
      (relativeBundleOrder G).demandAt w m := by
  rw [demandAt_laneShift_comp G commutes]
  exact (relativeBundleOrder G).demandAt_congr m h

/-- **The thick AB widths of a translated motif**, from the translated widths of its demand
darts. -/
theorem abWidths_laneShift {w w' : Drt → ℕ} (m : G.Motif)
    (h : ∀ e, (relativeBundleOrder G).DemandDart m e → w' (shiftDart t e) = w e) :
    (relativeBundleOrder G).abWidths w' (G.shiftMotif t m) =
      (relativeBundleOrder G).abWidths w m := by
  funext i
  unfold BundleOrder.abWidths
  rw [motifOrder_laneShift G commutes, abArc_laneShift G]
  exact h _ (Or.inl ⟨i, rfl⟩)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
