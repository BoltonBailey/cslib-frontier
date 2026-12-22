/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePairedDartSize
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChildDartBounds

/-!
# Register bounds for paired dart passes

`initial_bounded` checks the two banks under one word envelope and
supplies the comparison and end-address bounds of the paired builder.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativePairedDarts

open WordRAM Geometry ShrinkVertexStep NativeChildDartTable

/-- The envelope covers both orientations, including the shifted allocation of the second. -/
theorem initial_bounded {w n j r out slotBase descBase base : ℕ} (k₁ k₂ : ℕ)
    (T : Tables) (flag : Bool) (mem : ℕ → ℕ) (hm : ∀ a, Fits w (mem a))
    (alloc : T.Allocated n (2 ^ j) base)
    (slotFit : Fits w slotBase) (descFit : Fits w descBase)
    (envelope : Fits w (wordEnvelope n j r out base)) :
    let nodes := n * 2 ^ tagBits (2 ^ j)
    let v := nodes * 2 ^ r
    let arcs := nodes * out * 2 ^ r
    let second := dartBase base v arcs + arcs
    let x₁ := initial k₁ n j r out v arcs slotBase descBase base T flag mem
    let x₂ := initial k₂ n j r out v arcs slotBase descBase second T flag mem
    (x₁.banks x₂.regs).Bounded w ∧ Fits w (endAddress base v arcs) ∧
      Fits w (9 * arcCount n j r * out) := by
  intro nodes v arcs second x₁ x₂
  dsimp only [wordEnvelope] at envelope
  have parts {a b : ℕ} (h : Fits w (a + b)) : Fits w a ∧ Fits w b :=
    ⟨h.of_le (Nat.le_add_right ..), h.of_le (Nat.le_add_left ..)⟩
  obtain ⟨h, key⟩ := parts envelope
  obtain ⟨h, span⟩ := parts h
  obtain ⟨h, old⟩ := parts h
  obtain ⟨room, degree⟩ := parts h
  have padding : Fits w (8 * arcCount n j r * out) :=
    key.of_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 8 ≤ 9)))
  change Fits w (endAddress base v arcs) at room
  have after : base ≤ second := base_le_dart_end base v arcs
  have left := NativeChildDartTable.initial_bounded k₁ T flag mem hm alloc slotFit descFit
    (room.of_le ((Nat.le_add_right ..).trans (base_le_dart_end second v arcs)))
    degree old span padding
  have right := NativeChildDartTable.initial_bounded k₂ T flag mem hm (alloc.mono after)
    slotFit descFit (room.of_le (Nat.le_add_right ..)) degree old span padding
  exact ⟨⟨(Data.banks_fits_iff x₁ x₂.regs).mpr ⟨left.1, right.1⟩, hm⟩, room, key⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativePairedDarts
