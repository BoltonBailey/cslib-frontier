/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeGatheredSlotRanks
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeEndpointRows
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeKeySort

/-!
# Ranks from the numbered child endpoints

Group the actual slot rows by endpoint. The payload of each grouped row
is its scratch ordinal. Use those ordinals to compute local ranks and
write them back in scratch order, retaining the original endpoint keys.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeChildRankProducer

open WordRAM Geometry SixPartyLayout ShrinkVertexStep PlacementTable

/-- Registers for the fixed endpoint gather followed by the fixed rank pass. -/
abbrev Registers (k : ℕ) := NativeKeySort.Registers 57 k + 45

/-- The scratch base of the final rank array. -/
@[expose] def rankBase (base positions arcs : ℕ) :=
  base + 2 * arcs + positions + 2 * arcs + 1 + 2 * arcs

/-- The two fixed phases reserve disjoint memory regions above the physical inputs. -/
@[expose] def initial (k n j r out positions arcs slotBase descBase base : ℕ) (start : Data 57) :
    Data (Registers k) :=
  let group := NativeKeySort.initial k arcs positions base start
  let ordBase := base + 2 * arcs + positions + 1
  let keyBase := base + 2 * arcs + positions + 2 * arcs + 1
  let ranks := NativeGatheredSlotRanks.initial n j r out arcs slotBase descBase ordBase keyBase
    start.mem
  group.banks ranks.regs

/-- For either fixed orientation, one program takes the actual graph, stored slot
rows and motif descriptors and produces one exact numbered local rank per scratch row. -/
theorem exists_builder_with_keys (outgoing : Bool) :
    ∃ (k C : ℕ) (program : Code .exact (Registers k)),
    ∀ {n j r out w slotBase descBase base : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
      {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)
      (T : Tables) (width : step.geometry.Motif → Supply → ℕ) (mem : ℕ → ℕ),
      let m := bundleCount n j r * (3 * quarter (2 ^ j))
      let v := n * 2 ^ tagBits (2 ^ j) * 2 ^ r
      let s := m * (∑ c, cutCounts (2 ^ j) out step.layout c) +
        v * (out - physicalDegree (2 ^ j) out step.layout)
      let start := NativeEndpointRows.initial T j r step.layout s slotBase descBase base mem
      start.Bounded w →
      (∀ (i : Fin s) (c : Fin 4), mem (slotBase + i.val * 6 + c.val) =
        NativeSlotRecord.fields step width (step.slotRow i) (Fin.castAdd 2 c)) →
      (∀ i : Fin m, mem (descBase + i.val * 4 + 2) =
        (arcNumber n _ _ (step.motifArc (step.motifAt i))).val) →
      T.Allocated n (2 ^ j) base → T.Holds step mem →
      slotBase + s * 6 ≤ base → descBase + m * 4 ≤ base →
      Fits w (rankBase base v s + s) →
      Fits w (9 * arcCount n j r * out) →
      ∃ y, ExecWithin w program (initial k n j r out v s slotBase descBase base start) y
          (C * (s + v + 1) + (7 * out + 62) * s + 4) ∧
        (∀ a < base, y.mem a = mem a) ∧
        (∀ i : Fin s, y.mem (base + 2 * i.val) = (step.endpointKey outgoing i).val) ∧
        ∀ a : step.geometry.PaddedSlot step.layout out,
          let ((_, port), _) := step.slotDart outgoing a
          y.mem (rankBase base v s + (step.slotRow.symm a).val) =
            port.val := by
  obtain ⟨k, C, gather, grouping⟩ :=
    NativeKeySort.exists_builder (NativeEndpointRows.scan outgoing) 111
  refine ⟨k, C, gather.followedBy NativeGatheredSlotRanks.code, ?_⟩
  intro n j r out w slotBase descBase base A B step T width mem m v s start bounded
    stored descriptors alloc holds slotEnd descEnd room keyFit
  let ox := base + 2 * s + v + 1
  let ky := base + 2 * s + v + 2 * s + 1
  have card : s = v * out :=
    (slotRow_count n j r out step.layout).trans (Nat.mul_right_comm _ out (2 ^ r))
  have sortedRoom : Fits w (base + 2 * s + v + 2 * s) :=
    room.of_le (by unfold rankBase; omega)
  obtain ⟨u, scan, _, rows, kept⟩ := NativeEndpointRows.scan_exec step T outgoing width mem
    (fun i c => stored i c.castSucc) descriptors alloc holds slotEnd descEnd
    (sortedRoom.of_le ((Nat.le_add_right _ v).trans (Nat.le_add_right ..)))
  obtain ⟨a, gatherRun, dest, _, framed, keys, entries⟩ :=
    grouping _ (step.card_endpointKey outgoing) start bounded (bounded.1 54) sortedRoom
      ⟨u, scan, rows, kept⟩
  rw [dest] at entries
  have frame (i) (h : i < base) : a.mem i = mem i := framed i (.inl h)
  have savedSlots (i : Fin s) (c : Fin 4) : a.mem (slotBase + i.val * 6 + c.val) =
      NativeSlotRecord.fields step width (step.slotRow i) (Fin.castAdd 2 c) :=
    (frame _ (by have := i.isLt; have := c.isLt; omega)).trans (stored i c)
  have savedDesc (i : Fin m) : a.mem (descBase + i.val * 4 + 2) =
      (arcNumber n _ _ (step.motifArc (step.motifAt i))).val :=
    (frame _ (by have := i.isLt; omega)).trans (descriptors i)
  have packed (i : Fin (v * out)) : a.mem (ox + 2 * i.val) =
      (step.slotRow.symm (NativeChildSlotKeyRows.rows step outgoing i)).val := by
    obtain ⟨⟨pos, rank⟩, rfl⟩ := finProdFinEquiv.surjective i
    rw [finProdFinEquiv_apply_val, Nat.add_comm rank.val, Nat.mul_comm out]
    have addr : ox + 2 * (pos.val * out + rank.val) =
        base + 2 * s + v + 2 * (pos.val * out + rank.val) + 1 := by dsimp [ox]; omega
    have atWord : a.mem (base + 2 * s + v + 2 * (pos.val * out + rank.val) + 1) = _ :=
      entries pos rank
    rw [addr, atWord]
    simp only [NativeChildSlotKeyRows.rows, Equiv.trans_apply, Equiv.symm_apply_apply,
      step.groupedSlots_scratch]
  have rankRoom : Fits w (ky + 2 * (v * out) + v * out) := by
    rw [← card]
    exact room
  obtain ⟨b, rankRun, ranks, last⟩ :=
    NativeGatheredSlotRanks.exec step outgoing width a.mem savedSlots savedDesc
      packed (slotEnd.trans (by dsimp [ky]; omega)) (descEnd.trans (by dsimp [ky]; omega))
      (by rw [← card]; dsimp [ox, ky]; omega) rankRoom keyFit
  rw [← card] at rankRun
  obtain ⟨y, both, view⟩ := gatherRun.followedBy rankRun rfl
  have same : y.mem = b.mem := congrArg Data.mem view
  refine ⟨y, both.mono (le_of_eq (Nat.add_assoc ..).symm), ?_⟩
  rw [same]
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    exact (last _ (by dsimp [ky]; omega)).trans (frame _ ha)
  · intro i
    exact (last _ (by dsimp [ky]; have := i.isLt; omega)).trans (keys i)
  · intro h
    have read := ranks h
    change b.mem (ky + 2 * (v * out) + (step.slotRow.symm h).val) = _ at read
    rwa [← card] at read

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.NativeChildRankProducer
