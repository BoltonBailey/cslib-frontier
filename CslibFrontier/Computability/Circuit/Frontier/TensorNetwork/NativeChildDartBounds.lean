/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChildDartTable
import CslibFrontier.Tactic.Fits

/-!
# Initial register bounds for the child dart table

`initial_bounded` checks the registers of one orientation from bounds on
the public dimensions, the allocated tables and the starting addresses of the arrays.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeChildDartTable

open WordRAM Geometry SixPartyLayout ShrinkVertexStep

private theorem fits_append {R S w : ℕ} {x : Fin R → ℕ} {y : Fin S → ℕ}
    (hx : ∀ i, Fits w (x i)) (hy : ∀ i, Fits w (y i)) :
    ∀ i, Fits w (Fin.append x y i) := by
  rw [Fin.forall_fin_add]
  simpa only [Fin.append_left, Fin.append_right] using And.intro hx hy

private theorem endpoint_initial_bounded {w n j r arcs slotBase descBase base : ℕ} (T : Tables)
    (flag : Bool) (mem : ℕ → ℕ) (hm : ∀ a, Fits w (mem a))
    (alloc : T.Allocated n (2 ^ j) base) (baseFit : Fits w base)
    (slotFit : Fits w slotBase) (descFit : Fits w descBase) (arcsFit : Fits w arcs)
    (span : Fits w (2 ^ shrinkBits j r)) (six : Fits w 6) :
    (NativeEndpointRows.initial T j r flag arcs slotBase descBase base mem).Bounded w := by
  obtain ⟨col, off, dest, shift⟩ := alloc
  have bits : Fits w (shrinkBits j r) := span.of_le Nat.lt_two_pow_self.le
  have pow {a : ℕ} (le : a ≤ shrinkBits j r) : Fits w (2 ^ a) :=
    span.of_le (Nat.pow_le_pow_right (by decide) le)
  have tagFit := pow (a := tagBits (2 ^ j)) (by unfold shrinkBits; omega)
  have laneFit := pow (a := r) (by unfold shrinkBits; omega)
  have degreeFit := pow (a := j) (by unfold shrinkBits; omega)
  have flagFit : Fits w flag.toNat := six.of_le ((Bool.toNat_le flag).trans (by decide))
  unfold shrinkBits at bits
  refine ⟨?_, hm⟩
  simp only [NativeEndpointRows.initial]
  refine fits_append (R := 33) (S := 24) (fun _ => fits_zero _)
    (fits_append (R := 15) (S := 9)
      (fun i => by fin_cases i <;> dsimp [NativeOwner.queryInitial, Function.update] <;> fits)
      (fun i => by fin_cases i <;> dsimp <;> fits))

/-- Either layout bit gives a bounded initial state for one pass of the dart producer. -/
theorem initial_bounded {w n j r out positions arcs slotBase descBase base : ℕ}
    (k : ℕ) (T : Tables) (flag : Bool) (mem : ℕ → ℕ) (hm : ∀ a, Fits w (mem a))
    (alloc : T.Allocated n (2 ^ j) base) (slotFit : Fits w slotBase) (descFit : Fits w descBase)
    (dartFit : Fits w (dartBase base positions arcs))
    (outFit : Fits w out) (oldArcs : Fits w (arcCount n j r))
    (span : Fits w (2 ^ shrinkBits j r))
    (padding : Fits w (8 * arcCount n j r * out)) :
    (NativeChildDartTable.initial k n j r out positions arcs slotBase descBase base T flag
      mem).Bounded w := by
  unfold dartBase NativeChildRankProducer.rankBase at dartFit
  have minBits : 3 ≤ shrinkBits j r := by
    have := Nat.two_pow_pos j
    unfold shrinkBits
    omega
  have six : Fits w 6 :=
    span.of_le ((show 6 ≤ 2 ^ 3 by decide).trans (Nat.pow_le_pow_right (by decide) minBits))
  have hStart :
      (NativeEndpointRows.initial T j r flag arcs slotBase descBase base mem).Bounded w :=
    endpoint_initial_bounded T flag mem hm alloc (by fits) slotFit descFit (by fits) span six
  have laneFit : Fits w (2 ^ r) :=
    span.of_le (Nat.pow_le_pow_right (by decide) (by unfold shrinkBits; omega))
  have high : Fits w (residualStart j) := span.of_le
    ((show residualStart j ≤ shrinkBits j r by unfold residualStart shrinkBits; omega).trans
      Nat.lt_two_pow_self.le)
  have grouped := NativeKeySort.initial_bounded (k := k) (src := arcs) (dst := positions)
    (base := base) _ hStart (by fits) (by fits) (by fits) (by fits)
  refine ⟨(Data.banks_fits_iff _ _).mpr
    ⟨(Data.banks_fits_iff _ _).mpr ⟨grouped.1, ?_⟩, fun i => by
    fin_cases i <;> dsimp [NativeRankedAddresses.initial, dartBase,
      NativeChildRankProducer.rankBase] <;> fits⟩, hm⟩
  simp only [NativeGatheredSlotRanks.initial, NativeChildSlotKeyRows.initial,
    NativeChildSlotKeyRow.initial]
  exact (Data.banks_fits_iff (r := 30) (s := 15) _ _).mpr <| And.intro
    (fits_append (R := 23) (S := 7)
      (fits_append (R := 16) (S := 7)
        (fun i => by fin_cases i <;> dsimp [NativeChildSlotComparison.initial] <;> fits)
        (fun i => by fin_cases i <;> dsimp <;> fits))
      (fun i => by fin_cases i <;> dsimp <;> fits))
    (fun i => by fin_cases i <;> dsimp [GroupedRanks.initial,
      NativeChildRankProducer.rankBase] <;> fits)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeChildDartTable
