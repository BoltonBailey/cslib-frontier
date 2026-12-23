/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflySortedMemoryBucket
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketRows
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketTerminal
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyComparatorAddress
import CslibFrontier.Computability.WordRAM.Trace.ButterflyTerminalRead
import CslibFrontier.Computability.WordRAM.BankConjunction
import CslibFrontier.Computability.WordRAM.Trace.ButterflyPacketBounds

/-!
# The memory and terminal factor of the physical bucket

## Main definitions

* `code` checks sorted memory and reads the final status and value.

## Main results

* `exec` returns the recovered terminal weight exactly when the memory check passes.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.MemoryTerminal

open Layers Clock RowAdjacency SortedMemoryGeometry

/-- Read the terminal weight after the memory sweep and gate it by the sweep verdict. -/
def code : Code .exact (162 + 18) :=
  SortedMemoryBucket.code.both BucketTerminal.code SortedMemoryBucket.verdict BucketTerminal.verdict

/-- The gated weight is in the terminal bank. -/
abbrev verdict : Fin (162 + 18) := Fin.natAdd 162 BucketTerminal.verdict

/-- The last lane reads the fixed header for an empty clock and the recovered port otherwise.
The other lanes contribute one when their memory checks pass. -/
theorem exec {h low t r k w base m : ℕ} (v : Position h)
    (pre : ℕ) (cap : pre + t = 2 ^ (h + low)) (start : PublicWiring.Row r k) (fixedAt : ℕ)
    (mem : ℕ → ℕ) (scratch : Data 79) (out inc : Bool → Port h low r k w → Bool) :
    let L := layout v low r k w base
    let P := RelayScan.physical v.1 low L.stride base
    let q := Batcher.coordinates h low (finalPos h low)
    let p := physicalSchedule h low r k w
    let src := FreeInput.input (Butterfly.selected (Neighbors.mask p) v.1 out)
    let weight := lastWeight pre cap start BucketTerminal.haltOne v.2
      (recoverTicks pre cap.le v.2 src)
    let atWord := if t = 0 then fixedAt else BucketCompare.wordBase p v.1 P.outBase 0 q.2
    let x := SortedMemoryBucket.initial L h low r k w mem scratch
    let z := BucketTerminal.initial atWord k (decide (v.2 = q.1)) mem
    h + low ≤ m → Fits m (base + 4 * P.slots) → w + 1 ≤ m → (v.2 = q.1 → k ≤ m) →
    (∀ b i, mem (P.outBase b + SlotDirection.ordinal i) = (out b i).toNat) →
    (∀ b i, mem (P.incBase b + SlotDirection.ordinal i) = (inc b i).toNat) →
    (v.2 = q.1 → t = 0 → Fits m (fixedAt + k + k) ∧ ∀ j : Fin ((r + 2) * k),
      j.val < 2 * k → mem (fixedAt + j.val) = (packedRow start j).toNat) →
    ∃ y, ExecWithin m code (x.banks z.regs) y
        (2 ^ low * (22 * (w + 1) + 33 * w + 157) + 22 * k + 12) ∧
      y.mem = mem ∧ y.regs verdict ≤ 1 ∧
      weight ≤ 1 ∧
      (y.regs verdict = 1 ↔
        Memory.bucket (h + low) (w + 1) w (terminal v out) (edge v inc) ∧
        weight = 1) := by
  intro L P q p src weight atWord x z time packet hw hk ho hi fixed
  have one : Fits m 1 := Nat.one_lt_two_pow (by omega)
  have room (last : v.2 = q.1) : Fits m (atWord + k + k) ∧ k ≤ m := by
    refine ⟨?_, hk last⟩
    dsimp only [atWord]
    split
    · exact (fixed last (by assumption)).1
    · apply packet.of_le
      let side := (p.mask 0).val.testBit v.1.val
      have e := RelayScan.terminal_end_le v.1 side q.2 L.stride base
      have width : k + k ≤ L.stride := by
        change k + k ≤ tickWidth r k w + memoryWidth h low w
        unfold tickWidth
        rw [Nat.add_mul]
        omega
      change P.outBase side + (0 * 2 ^ low + q.2.val) * L.stride + k + k ≤ _
      rw [Nat.zero_mul, Nat.zero_add]
      dsimp only [P]
      omega
  obtain ⟨a, ha, ham, hab, hav⟩ :=
    SortedMemoryBucket.exec (base := base) v mem scratch out inc time packet hw ho hi
  obtain ⟨b, hb, hbm, hbb, hbv⟩ :=
    BucketTerminal.physical_exec (base := base) v pre cap start fixedAt mem out one room
      (fun _ _ => ho) (fun l e => (fixed l e).2)
  have hx := SortedMemoryBucket.initial_mem L h low r k w mem scratch
  have hz : z.mem = mem := rfl
  obtain ⟨y, hy, hm, hbit, hv⟩ := ha.both hb SortedMemoryBucket.verdict BucketTerminal.verdict
    one (hz.trans hx.symm) (ham.trans hx.symm) (hbm.trans hz.symm) hab hbb
  refine ⟨y, hy.mono (by omega), hm.trans hx, hbit, hbv.symm.le.trans hbb, hv.trans ?_⟩
  rw [hav, hbv]

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.MemoryTerminal
