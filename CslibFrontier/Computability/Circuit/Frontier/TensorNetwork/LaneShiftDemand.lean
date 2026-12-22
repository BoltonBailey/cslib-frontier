/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftPlacement
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryMotifOrder
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryOwnedShrinking
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftOrder

/-!
# Shrinking demands at numbered input rows

`inputWidth_shiftDart` transports the input widths used by
`demandAt_shiftMotif`. The same-row comparison `demandAt_motifAt_congr`
allows different output levels and degrees.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}

variable {K : Type}

/-- The input widths of translated darts, from translated level widths. -/
theorem inputWidth_shiftDart (step : ShrinkVertexStep A B) (t : BitString r) {N N' : A.Network K}
    (hw : ∀ a, N'.width (shiftNum (shrinkLaneEmbed j r t) a) = N.width a)
    (e : Dart (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2) (BitString r) (2 ^ j)) :
    WidthNetwork.width (step.inputNetwork N') (shiftDart t e) =
      WidthNetwork.width (step.inputNetwork N) e := by
  change N'.width (step.inputNumbering.edges.symm (shiftDart t e)) =
    N.width (step.inputNumbering.edges.symm e)
  rw [step.inputEdges_symm_shiftDart]
  exact hw _

/-- Translating the input widths transports the demand at each motif. -/
theorem demandAt_shiftMotif (step : ShrinkVertexStep A B) (t : BitString r) {N N' : A.Network K}
    (hw : ∀ a, N'.width (shiftNum (shrinkLaneEmbed j r t) a) = N.width a)
    (m : step.geometry.Motif) :
    (relativeBundleOrder step.geometry).demandAt (WidthNetwork.width (step.inputNetwork N'))
        (step.geometry.shiftMotif t m) =
      (relativeBundleOrder step.geometry).demandAt (WidthNetwork.width (step.inputNetwork N)) m :=
  demandAt_laneShift step.geometry step.commute t m fun e _ => step.inputWidth_shiftDart t hw e

/-- Two steps from one level read the same demands at every row. -/
theorem demandAt_motifAt_congr {out₁ out₂ : ℕ} {B₁ : Level (n * 2 ^ tagBits (2 ^ j)) out₁ r}
    {B₂ : Level (n * 2 ^ tagBits (2 ^ j)) out₂ r} (s₁ : ShrinkVertexStep A B₁)
    (s₂ : ShrinkVertexStep A B₂) (N : A.Network K)
    (i : Fin (bundleCount n j r * (3 * quarter (2 ^ j)))) :
    (relativeBundleOrder s₂.geometry).demandAt (WidthNetwork.width (s₂.inputNetwork N))
        (s₂.motifAt i) =
      (relativeBundleOrder s₁.geometry).demandAt (WidthNetwork.width (s₁.inputNetwork N))
        (s₁.motifAt i) := by
  obtain ⟨g₁, c₁, _, _⟩ := s₁
  obtain ⟨g₂, c₂, _, _⟩ := s₂
  subst c₁ c₂
  rfl

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
