/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketEvents
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketRows
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalRead
import CslibFrontier.Computability.WordRAM.Trace.ButterflyComparatorAddress
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection

/-!
# Check the event suffix against the physical launch row

## Main definitions

* `physical` locates the contiguous layer-zero rows on one outgoing port.

## Main results

* `physical_ready` derives scan bounds from time width and outgoing buffer space.
* `source_read` identifies any bit at the launch cursor.
* `physical_exec` checks the routed event equation for every offset.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketEvents

open Layers SlotDirection Probe

/-- Geometry of the contiguous layer-zero image in the actual four-port packet. -/
@[expose] def physical {h : ℕ} (c : Fin h) (l : Lane h) (low r k w base : ℕ) : Layout :=
  let W := Clock.tickWidth r k w + Clock.memoryWidth h low w
  let L := RelayScan.physical c low W base
  ⟨2 ^ low, L.outBase (decide (low = 0)), l.val * 2 ^ low, Clock.tickWidth r k w,
    (r + 2) * k + (w + 1), w + 1, h + low, w⟩

/-- Physical source and time-range bounds establish all scan initialization conditions. -/
theorem physical_ready {h low r k w m base : ℕ} (v : Position h)
    (hTime : h + low ≤ m)
    (hMem : base + 2 * ((cells h low + h) *
      (Clock.tickWidth r k w + Clock.memoryWidth h low w)) ≤ 2 ^ m) :
    Ready (physical v.1 v.2 low r k w base) m := by
  let L := physical v.1 v.2 low r k w base
  let W := Clock.tickWidth r k w + Clock.memoryWidth h low w
  let slotCount := (cells h low + h) * W
  have hRange : 2 ^ low * W ≤ slotCount := Nat.mul_le_mul_right _ <|
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_add_right ..)
  have hSrc : L.source + L.rows * L.width ≤ 2 ^ m := by
    have hSide := Nat.mul_le_mul_right slotCount (Bool.toNat_le (decide (low = 0)))
    change base + (decide (low = 0)).toNat * slotCount + 2 ^ low * W ≤ 2 ^ m
    change base + 2 * slotCount ≤ 2 ^ m at hMem
    omega
  refine ⟨Nat.add_le_add_left (Nat.le_add_right (EventOutput.probeWidth w) 3) L.raw, hSrc,
    ?_⟩
  change v.2.val * 2 ^ low + 2 ^ low ≤ 2 ^ m
  rw [← Nat.succ_mul]
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) hTime)
  rw [pow_add]
  exact Nat.mul_le_mul_right _ v.2.isLt

/-- Direct physical read of any layer-zero bit from the single occupied port side. -/
theorem source_read {h low r k w base : ℕ} (v : Position h) (hv : v.1.val = 0)
    (mem : ℕ → ℕ) (out : Bool → Clock.Port h low r k w → Bool) (o : Offset low)
    (b : Fin (Clock.tickWidth r k w + Clock.memoryWidth h low w)) :
    let W := Clock.tickWidth r k w + Clock.memoryWidth h low w
    let P := RelayScan.physical v.1 low W base
    let L := physical v.1 v.2 low r k w base
    let selected := Butterfly.selected (Neighbors.mask (Clock.physicalSchedule h low r k w)) v.1 out
    let src := FreeInput.input selected
    (∀ side s, mem (P.outBase side + ordinal s) = (out side s).toNat) →
      mem (L.row o.val + b.val) = (src o b).toNat := by
  intro W P L selected src image
  have hd : 0 < h + low := by have := v.1.isLt; omega
  have addr : L.row o.val =
      BucketCompare.wordBase (Clock.physicalSchedule h low r k w) v.1 P.outBase 0 o := by
    rw [Clock.physicalSchedule, ← ComparatorArguments.Address.word_eq]
    simp only [ComparatorArguments.Address.word, ComparatorArguments.Address.side,
      hv, Fin.val_zero, Nat.zero_div, Nat.zero_mod, Nat.zero_add, Nat.zero_mul, hd,
      true_and, eq_comm (a := (0 : ℕ)) (b := low)]
    rfl
  rw [addr]
  exact BucketCompare.wordBase_read _ _ _ _ _ mem out image b

/-- The bitwise comparison is the exact layer-zero probe/key tie of the clock network. -/
theorem physical_exec {h low r k w m base : ℕ} (v : Position h) (hv : v.1.val = 0)
    (mem : ℕ → ℕ) (out : Bool → Clock.Port h low r k w → Bool) :
    let W := Clock.tickWidth r k w + Clock.memoryWidth h low w
    let P := RelayScan.physical v.1 low W base
    let L := physical v.1 v.2 low r k w base
    let selected := Butterfly.selected (Neighbors.mask (Clock.physicalSchedule h low r k w)) v.1 out
    let src := FreeInput.input selected
    Ready L m →
      (∀ b s, mem (P.outBase b + ordinal s) = (out b s).toNat) →
      ∃ y, ExecWithin m code (initial L mem) y (23 * (L.rows * L.suffix) + 2) ∧
        y.mem = mem ∧ y.regs verdict ≤ 1 ∧
        (y.regs verdict = 1 ↔ ∀ o : Offset low,
          src o ∘ Fin.natAdd (Clock.tickWidth r k w) =
            routedProbe (h + low) (w + 1) w (Batcher.row v.2 o) (sourceProbe src o)) := by
  intro W P L selected src ready image
  have probeBit (o : Offset low) (j : Fin (EventOutput.probeWidth w)) :
      mem (L.row o.val + L.raw + j.val) = (sourceProbe src o j).toNat :=
    (congrArg mem (Nat.add_assoc _ _ _)).trans <|
      source_read v hv mem out o (Fin.castAdd (Clock.memoryWidth h low w)
        (Fin.natAdd ((r + 2) * k + (w + 1)) (Fin.castAdd 3 j))) image
  have suffixBit (o : Offset low) (j : Fin (Clock.memoryWidth h low w)) :
      mem (L.row o.val + L.chron + j.val) =
        (src o (Fin.natAdd (Clock.tickWidth r k w) j)).toNat :=
    (congrArg mem (Nat.add_assoc _ _ _)).trans
      (source_read v hv mem out o (Fin.natAdd (Clock.tickWidth r k w) j) image)
  have field (o : Offset low) (j : Fin (Clock.memoryWidth h low w)) :
      expected L mem o.val j.val =
        (routedProbe (h + low) (w + 1) w (Batcher.row v.2 o) (sourceProbe src o) j).toNat := by
    rw [routedProbe_apply]
    have ht : (Batcher.row v.2 o).val = L.time + o.val := by
      change o.val + 2 ^ low * v.2.val = v.2.val * 2 ^ low + o.val
      rw [Nat.mul_comm (2 ^ low), Nat.add_comm]
    simp only [expected, show L.address = w + 1 from rfl, show L.key = w + 1 + (h + low) from rfl,
      show L.blank = w + 1 + (h + low) + (w + 1 + w + 1) from rfl, ht]
    split_ifs with ha hk hp
    · have hj : j.val + 1 < EventOutput.probeWidth w := by unfold EventOutput.probeWidth; omega
      simpa only [Nat.add_comm 1 j.val, Probe.rawBit, hj, ↓reduceDIte] using
        probeBit o ⟨j.val + 1, hj⟩
    · rfl
    · have hj : j.val - (w + 1 + (h + low)) < EventOutput.probeWidth w := by
        unfold EventOutput.probeWidth; omega
      simpa only [Probe.rawBit, hj, ↓reduceDIte] using
        probeBit o ⟨j.val - (w + 1 + (h + low)), hj⟩
    · rfl
  obtain ⟨y, he, hm, hb, hTest⟩ := exec L ready mem
  refine ⟨y, he, hm, hb, hTest.trans ⟨fun pass o => funext fun j => ?_, fun pass i hi j hj => ?_⟩⟩
  · exact Bool.toNat_inj.mp
      ((suffixBit o j).symm.trans ((pass o.val o.isLt j.val j.isLt).trans (field o j)))
  · exact (suffixBit ⟨i, hi⟩ ⟨j, hj⟩).trans
      ((congrArg Bool.toNat (congrFun (pass ⟨i, hi⟩) ⟨j, hj⟩)).trans (field ⟨i, hi⟩ ⟨j, hj⟩).symm)

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketEvents
