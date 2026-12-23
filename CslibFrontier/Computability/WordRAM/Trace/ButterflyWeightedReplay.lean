/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyMemoryTerminal
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyReplayChecks
public import CslibFrontier.Computability.WordRAM.BankConjunction

/-!
# Compute the physical clock tensor at a bucket

## Main results

* `weightedReplay` appends the sorted memory and terminal tests to a replay
  program. The resulting register holds the natural coefficient itself, including
  the final halt test on the last lane.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly

open Layers Clock RowAdjacency SortedMemoryGeometry

/-- A replay checks routing, reconstruction, neighbors and chronological rows.
The memory pass supplies the remaining predicate and the last-lane weight. -/
theorem weightedReplay {h low t r k w base m s T : ℕ}
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (bound : advice.length + t ≤ 2 ^ (h + low))
    (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r)) (start : PublicWiring.Row r k)
    (v : Position h) (hv : v.1.val = 0) (bits : Arc h → Port h low r k w → Bool)
    (fixedAt : ℕ) (scratch : Data 79) (replay : Code .exact s) (ok : Fin s) (x : Data s) :
    let cap := length_literals advice bound
    let pre := (literals h low t advice).length
    let mask := Neighbors.mask (physicalSchedule h low r k w)
    let out := fun b => bits (v, b)
    let inc := fun b => bits (incoming v b)
    let pad := 2 ^ (h + low) - (advice.length + t)
    let origin := v.2.val * 2 ^ low
    let literal := issuedLiteral (low := low) origin pad
      (LiteralSlices.cut pad advice.length origin) (bucketAdvice h low t advice v.2)
    let exit := Butterfly.selected mask v.1 out
    let enter := Butterfly.selected mask ((finRotate _).symm v.1) inc
    let src := FreeInput.input exit
    let L := layout v low r k w base
    let P := RelayScan.physical v.1 low L.stride base
    let q := Batcher.coordinates h low (finalPos h low)
    let atWord := if t = 0 then fixedAt else
      BucketCompare.wordBase (physicalSchedule h low r k w) v.1 P.outBase 0 q.2
    let a := SortedMemoryBucket.initial L h low r k w x.mem scratch
    let b := BucketTerminal.initial atWord k (decide (v.2 = q.1)) x.mem
    h + low ≤ m → Fits m (base + 4 * P.slots) → w + 1 ≤ m → (v.2 = q.1 → k ≤ m) →
    (∀ b i, x.mem (P.outBase b + SlotDirection.ordinal i) = (out b i).toNat) →
    (∀ b i, x.mem (P.incBase b + SlotDirection.ordinal i) = (inc b i).toNat) →
    (v.2 = q.1 → t = 0 → Fits m (fixedAt + k + k) ∧ ∀ j : Fin ((r + 2) * k),
      j.val < 2 * k → x.mem (fixedAt + j.val) = (packedRow start j).toNat) →
    (∃ y, ExecWithin m replay x y T ∧ y.mem = x.mem ∧ y.regs ok ≤ 1 ∧
      (y.regs ok = 1 ↔ Butterfly.checks mask (fun _ _ => true) v out inc ∧
        (localRows pre cap.le start v.2 literal (recoverTicks pre cap.le v.2 src) = src ∧
          Neighbors.checks (physicalSchedule h low r k w) (fun _ => src) v.2 exit enter) ∧
        Chronological.ReplayChecks cmp control alu p v
          (Chronological.physical v low r k w base fixedAt pre t) start out inc)) →
    ∃ y, ExecWithin m (replay.both MemoryTerminal.code ok MemoryTerminal.verdict)
        (x.banks (a.banks b.regs).regs) y
        (T + (2 ^ low * (22 * (w + 1) + 33 * w + 157) + 22 * k + 12) + 1) ∧
      y.mem = x.mem ∧ y.regs (Fin.natAdd s MemoryTerminal.verdict) ≤ 1 ∧
      y.regs (Fin.natAdd s MemoryTerminal.verdict) =
        (physicalNetwork (literals h low t advice) cap cmp control alu p start
          BucketTerminal.haltOne).tensor v bits := by
  classical
  intro cap pre mask out inc pad origin literal exit enter src L P q atWord a b
    time packet hw hk ho hi fixed run
  obtain ⟨u, hu, hum, hub, huv⟩ := run
  obtain ⟨z, hz, hzm, hzb, boundW, hzv⟩ :=
    MemoryTerminal.exec (base := base) v pre cap start fixedAt x.mem scratch out inc
      time packet hw hk ho hi fixed
  have ha := SortedMemoryBucket.initial_mem L h low r k w x.mem scratch
  obtain ⟨y, hy, hm, hb, hyv⟩ := hu.both hz ok MemoryTerminal.verdict
    (Nat.one_lt_two_pow (by omega)) ha hum (hzm.trans ha.symm) hub hzb
  refine ⟨y, hy, hm, hb, ?_⟩
  have split := Chronological.bucketChecks_iff cmp control alu p v base fixedAt pre cap
    start literal out inc
  let enabled := Butterfly.checks mask (fun _ _ => true) v out inc ∧
    BucketChecks pre cap cmp control alu p start v.2 literal exit enter
  let weight := lastWeight pre cap start BucketTerminal.haltOne v.2
    (recoverTicks pre cap.le v.2 src)
  have ht : y.regs (Fin.natAdd s MemoryTerminal.verdict) = 1 ↔ enabled ∧ weight = 1 := by
    dsimp only at split
    unfold enabled
    rw [hyv, huv, hzv, split]
    simp only [and_assoc]
    rfl
  change weight ≤ 1 at boundW
  rw [tensor_eq_issuedBucket advice bound cmp control alu p start BucketTerminal.haltOne v hv bits]
  change _ = if enabled then weight else 0
  split_ifs with he
  · have := ht.trans (and_iff_right he)
    omega
  · have : y.regs (Fin.natAdd s MemoryTerminal.verdict) ≠ 1 := fun h => he (ht.mp h).1
    omega

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly
