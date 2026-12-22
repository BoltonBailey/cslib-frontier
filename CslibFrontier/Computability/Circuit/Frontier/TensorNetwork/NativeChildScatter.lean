/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.StridedScatter
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRankedChildArc

/-!
# Scattering child widths and full routed darts into outgoing order

The two output columns use the same permutation of physical rows. The width pass
reads field five at stride six. The route pass reads incoming dart numbers at stride one.
See `width_exec` and `route_exec`.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeChildScatter

open WordRAM ShrinkVertexStep Geometry

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

local notation "U" => n * 2 ^ tagBits (2 ^ j)
local notation "S" => (bundleCount n j r * (3 * quarter (2 ^ j)) *
  (∑ c, cutCounts (2 ^ j) out step.layout c) +
  (U * 2 ^ r) * (out - physicalDegree (2 ^ j) out step.layout))
local notation "pad" => cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))

private def destination : Fin S ≃ Fin S :=
  (step.sourceDart.trans (arcNumber _ _ _)).trans
    (finCongr (slotRow_count n j r out step.layout).symm)

/-- The route pass writes the full incoming numbered dart at the outgoing dart's address. -/
theorem route_exec {w keyBase targetBase base : ℕ} (mem : ℕ → ℕ)
    (sources : ∀ i, mem (keyBase + i.val) = (arcNumber _ _ _ (step.sourceDart i)).val)
    (targets : ∀ i, mem (targetBase + i.val) =
      (arcNumber _ _ _ (step.slotDart false (step.slotRow i))).val)
    (keyEnd : keyBase + S ≤ base) (targetEnd : targetBase + S ≤ base)
    (room : Fits w (base + S)) :
    ∃ y, ExecWithin w StridedScatter.code
      (StridedScatter.initial S keyBase targetBase 1 base mem)
      y (10 * S + 2) ∧
      (∀ a : Arc U out r, y.mem (base + (arcNumber _ _ _ a).val) =
        (arcNumber _ _ _ (B.route a)).val) ∧
      ∀ k, k < base ∨ base + S ≤ k → y.mem k = mem k := by
  obtain ⟨y, ex, atDest, frame⟩ := StridedScatter.exec (delta := 1)
    (wordBase := targetBase) (destination step)
    (fun i => (arcNumber _ _ _ (step.slotDart false (step.slotRow i))).val) mem sources
    (fun i => by simpa using targets i) keyEnd (fun i => by omega) room
  refine ⟨y, ex, fun a => ?_, frame⟩
  have h := atDest (step.sourceDart.symm a)
  change y.mem (base + (arcNumber _ _ _ (step.sourceDart (step.sourceDart.symm a))).val) = _ at h
  rwa [Equiv.apply_symm_apply, ← step.route_from_sourceRow] at h

/-- The width pass reads the sixth word of the exact stored physical record. -/
theorem width_exec {K : Type} [CommSemiring K] (N : A.Network K)
    (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out pad)
    {w keyBase slotBase base : ℕ} (mem : ℕ → ℕ)
    (sources : ∀ i, mem (keyBase + i.val) = (arcNumber _ _ _ (step.sourceDart i)).val)
    (widths : ∀ i, mem (slotBase + i.val * 6 + 5) =
      NativeSlotRecord.fields step term.width (step.slotRow i) 5)
    (keyEnd : keyBase + S ≤ base) (slotEnd : slotBase + S * 6 ≤ base)
    (room : Fits w (base + S)) :
    ∃ y, ExecWithin w StridedScatter.code
      (StridedScatter.initial S keyBase (slotBase + 5) 6 base mem)
      y (10 * S + 2) ∧
      (∀ a : Arc U out r, y.mem (base + (arcNumber _ _ _ a).val) =
        (step.outputNumbering.network term.network).width a) ∧
      ∀ k, k < base ∨ base + S ≤ k → y.mem k = mem k := by
  obtain ⟨y, ex, atDest, frame⟩ := StridedScatter.exec (delta := 6)
    (wordBase := slotBase + 5) (destination step)
    (fun i => NativeSlotRecord.fields step term.width (step.slotRow i) 5) mem sources
    (fun i => by simpa only [Nat.add_right_comm slotBase 5] using widths i)
    keyEnd (fun i => by omega) room
  refine ⟨y, ex, fun a => ?_, frame⟩
  have h := atDest (step.sourceDart.symm a)
  change y.mem (base + (arcNumber _ _ _ (step.sourceDart (step.sourceDart.symm a))).val) = _ at h
  rwa [Equiv.apply_symm_apply, step.width_from_sourceRow N term] at h

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeChildScatter
