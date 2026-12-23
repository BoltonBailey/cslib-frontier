/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyComparatorCheck
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyComparatorAddress
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalRead
import CslibFrontier.Computability.WordRAM.BankConjunction
import CslibFrontier.Computability.WordRAM.Trace.ButterflyStationaryCheck
import CslibFrontier.Computability.WordRAM.Trace.ButterflyPacketBounds
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection

/-!
# Verify a scheduled physical comparator row

## Main definitions

* `rowCode` checks the scheduled memory suffix and the unchanged chronological field.

## Main results

* `physical_exec` checks the memory portion of the next outgoing word against
  the Batcher update on the current word and its selected incoming partner.
* `row_exec` identifies the joint verdict with equality of the entire emitted word
  and the scheduled update.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketCompare.Check

open Layers

private theorem ends {h low c length m base : ℕ}
    (p : Schedule h low (c + length) ((h + low) * (h + low))) (k k' : Fin h)
    (layer : Fin ((h + low) * (h + low) + 1)) (o : Offset low) :
    let P := RelayScan.physical k low (c + length) base
    Fits m (base + 4 * P.slots) →
      Fits m (wordBase p k' P.outBase layer o + c + length) ∧
      Fits m (wordBase p k' P.incBase layer o + c + length) := by
  intro P room
  have row : layer.val * 2 ^ low + o.val < SlotDirection.cells h low :=
    (Nat.add_lt_add_left o.isLt _).trans_le
      ((Nat.succ_mul ..).symm ▸ Nat.mul_le_mul_right _ layer.isLt)
  have bound := row.trans_le (Nat.le_add_right _ h)
  have side : ((p.mask layer).val.testBit k'.val).toNat ≤ 1 := Bool.toNat_le _
  rw [Nat.add_assoc _ c length, Nat.add_assoc _ c length]
  constructor <;> apply room.of_le <;> apply RelayScan.row_end_le k bound
  all_goals
    change base + _ * P.slots + P.slots ≤ base + 4 * P.slots
    rw [Nat.add_assoc, ← Nat.succ_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right P.slots (by omega)) _

private theorem wordBase_add_read {h low c s : ℕ}
    (p : Schedule h low (c + s) ((h + low) * (h + low))) (cur : Fin h)
    (base : Bool → ℕ) (layer : Fin ((h + low) * (h + low) + 1)) (o : Offset low)
    (mem : ℕ → ℕ) (port : Bool → Neighbors.Slot h low (c + s) ((h + low) * (h + low)) → Bool)
    (image : ∀ b sl, mem (base b + SlotDirection.ordinal sl) = (port b sl).toNat)
    (b : Fin s) :
    mem (wordBase p cur base layer o + c + b.val) =
      (Butterfly.selected (Neighbors.mask p) cur port (.inl (layer, o, Fin.natAdd c b))).toNat := by
  rw [Nat.add_assoc]
  exact wordBase_read p cur base layer o mem port image (Fin.natAdd c b)

open Classical in
private theorem words {m d a w own other dst : ℕ} (mem : ℕ → ℕ) (high run up : Bool)
    (u v z : BitString ((a + d) + Memory.fields a w)) :
    let n := a + d
    let len := n + Memory.fields a w
    let key := Memory.sortKey d a w
    let upper := if high then u else v
    let lower := if high then v else u
    let take := run && (up == decide (key upper < key lower))
    Fits m (own + len) → Fits m (other + len) → Fits m (dst + len) →
    (∀ i : Fin len, mem (own + i.val) = (u i).toNat) →
    (∀ i : Fin len, mem (other + i.val) = (v i).toNat) →
    (∀ i : Fin len, mem (dst + i.val) = (z i).toNat) →
    ∃ y, ExecWithin m code
        (initial (Update.initial (if high then own else other) (if high then other else own)
          n own other run up mem) dst len) y (14 * n + 11 * len + 11) ∧
      y.mem = mem ∧ y.regs verdict ≤ 1 ∧
      (y.regs verdict = 1 ↔ z = if take then v else u) := by
  intro n len key upper lower take ho hp hd readOwn readOther readDst
  have ordered (b : Bool) :
      Fits m ((if b then other else own) + len) ∧
      ∀ i : Fin len, mem ((if b then other else own) + i.val) = ((if b then v else u) i).toNat := by
    cases b
    · exact ⟨ho, readOwn⟩
    · exact ⟨hp, readOther⟩
  have hk : n ≤ len := Nat.le_add_right ..
  let left := if high then own else other
  let right := if high then other else own
  have h₁ : Fits m (left + len) ∧
      ∀ i : Fin len, mem (left + i.val) = (upper i).toNat := by
    have aux := ordered (!high)
    cases h : high <;> simpa [left, upper, h] using aux
  have h₂ := ordered high
  have selected := ordered take
  obtain ⟨y, he, hm, hb, hv⟩ := exec (m := m) (own := own) (other := other)
    (dst := dst) (length := len) (left := left) (right := right) mem run up
    (upper ∘ Fin.castAdd (Memory.fields a w)) (lower ∘ Fin.castAdd (Memory.fields a w))
    (fun i hi => h₁.1.of_le (Nat.add_le_add_left (hi.le.trans hk) _))
    (fun i hi => h₂.1.of_le (Nat.add_le_add_left (hi.le.trans hk) _))
    (fun i => h₁.2 (Fin.castAdd _ i)) (fun i => h₂.2 (Fin.castAdd _ i))
    (hd.of_le (Nat.le_add_left ..)) (fun i hi => hd.of_le (Nat.add_le_add_left hi.le _))
    (fun i hi => selected.1.of_le (Nat.add_le_add_left hi.le _))
  refine ⟨y, he, hm, hb, hv.trans ?_⟩
  rw [funext_iff, Fin.forall_iff]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  exact (congrArg₂ (· = ·) (readDst ⟨i, hi⟩) (selected.2 ⟨i, hi⟩)).to_iff.trans Bool.toNat_inj

open Classical in
/-- At one actual stage and row offset, the emitted physical suffix equals the
required Batcher update exactly when the fixed native comparison accepts. -/
theorem physical_exec {h low r k w m base : ℕ} (v : Position h)
    (layer : Fin ((h + low) * (h + low))) (o : Offset low) (mem : ℕ → ℕ)
    (out inc : Bool → Clock.Port h low r k w → Bool) :
    let p := Clock.physicalSchedule h low r k w
    let length := Clock.memoryWidth h low w
    let c := Clock.tickWidth r k w
    let width := c + length
    let P := RelayScan.physical v.1 low width base
    let own := wordBase p v.1 P.outBase layer.castSucc o + c
    let other := wordBase p ((finRotate _).symm v.1) P.incBase layer.castSucc (p.offset layer o) + c
    let dst := wordBase p v.1 P.outBase layer.succ o + c
    let keyWidth := w + 1 + (h + low)
    let d := h + low
    let s := layer.val / d
    let sub := layer.val % d
    let time := (Batcher.row v.2 o).val
    let high := time.testBit (s - sub)
    let run := decide (sub ≤ s ∧ s < d)
    let up := BitonicSort.dirFn d true (s + 1) (BitonicSort.low (s - sub) time)
    let cmp := Update.initial (if high then own else other) (if high then other else own)
      keyWidth own other run up mem
    let outBits := Butterfly.selected (Neighbors.mask p) v.1 out
    let inBits := Butterfly.selected (Neighbors.mask p) ((finRotate _).symm v.1) inc
    let ownWord := fun b => outBits (.inl (layer.castSucc, o, b))
    let otherWord := fun b => inBits (.inl (layer.castSucc, p.offset layer o, b))
    let emitted := fun b => outBits (.inl (layer.succ, o, b))
    Fits m (base + 4 * P.slots) →
      (∀ b s, mem (P.outBase b + SlotDirection.ordinal s) = (out b s).toNat) →
      (∀ b s, mem (P.incBase b + SlotDirection.ordinal s) = (inc b s).toNat) →
      ∃ y, ExecWithin m code (initial cmp dst length) y (14 * keyWidth + 11 * length + 11) ∧
        y.mem = mem ∧ y.regs verdict ≤ 1 ∧
        (y.regs verdict = 1 ↔ emitted ∘ Fin.natAdd c =
          p.update layer v.2 o ownWord otherWord ∘ Fin.natAdd c) := by
  intro p length c width P own other dst keyWidth d s sub time high run up cmp
    outBits inBits ownWord otherWord emitted room ho hi
  have cur := (ends p v.1 v.1 layer.castSucc o room).1
  have peer := (ends p v.1 ((finRotate _).symm v.1) layer.castSucc (p.offset layer o) room).2
  have nextRow := (ends p v.1 v.1 layer.succ o room).1
  let u := ownWord ∘ Fin.natAdd c
  let z := otherWord ∘ Fin.natAdd c
  obtain ⟨y, he, hm, hb, hv⟩ := words (d := d) (a := w + 1) (w := w) mem high run up
    u z (emitted ∘ Fin.natAdd c) cur peer nextRow
    (wordBase_add_read p v.1 P.outBase layer.castSucc o mem out ho)
    (wordBase_add_read p ((finRotate _).symm v.1) P.incBase layer.castSucc (p.offset layer o)
      mem inc hi)
    (wordBase_add_read p v.1 P.outBase layer.succ o mem out ho)
  refine ⟨y, he, hm, hb, hv.trans (iff_of_eq (congrArg (emitted ∘ Fin.natAdd c = ·) ?_))⟩
  funext i
  change _ = Fin.append (ownWord ∘ Fin.castAdd length) _ (Fin.natAdd c i)
  rw [Fin.append_right]
  dsimp only [Batcher.schedule, Schedule.update]
  convert congrFun (Update.choose_eq (Memory.sortKey d (w + 1) w) d layer.val time u z) i

/-- Check the suffix and the stationary field in disjoint register banks. -/
def rowCode : Code .exact 31 :=
  code.both RepeatedWordCheck.code verdict RepeatedWordCheck.verdict

/-- The full row verdict is stored in the second bank. -/
abbrev rowVerdict : Fin 31 := Fin.natAdd 22 RepeatedWordCheck.verdict

/-- A physical row passes precisely when its entire output agrees with the
scheduled update, including the stationary field on idle layers. -/
theorem row_exec {h low r k w m base : ℕ} (v : Position h)
    (layer : Fin ((h + low) * (h + low))) (o : Offset low) (mem : ℕ → ℕ)
    (out inc : Bool → Clock.Port h low r k w → Bool) :
    let p := Clock.physicalSchedule h low r k w
    let length := Clock.memoryWidth h low w
    let c := Clock.tickWidth r k w
    let width := c + length
    let P := RelayScan.physical v.1 low width base
    let own := wordBase p v.1 P.outBase layer.castSucc o + c
    let other := wordBase p ((finRotate _).symm v.1) P.incBase layer.castSucc (p.offset layer o) + c
    let dst := wordBase p v.1 P.outBase layer.succ o + c
    let keyWidth := w + 1 + (h + low)
    let d := h + low
    let s := layer.val / d
    let sub := layer.val % d
    let time := (Batcher.row v.2 o).val
    let high := time.testBit (s - sub)
    let run := decide (sub ≤ s ∧ s < d)
    let up := BitonicSort.dirFn d true (s + 1) (BitonicSort.low (s - sub) time)
    let cmp := Update.initial (if high then own else other) (if high then other else own)
      keyWidth own other run up mem
    let stationary := RepeatedWordCheck.initial c c (wordBase p v.1 P.outBase layer.succ o)
      (wordBase p v.1 P.outBase layer.castSucc o) mem
    let outBits := Butterfly.selected (Neighbors.mask p) v.1 out
    let inBits := Butterfly.selected (Neighbors.mask p) ((finRotate _).symm v.1) inc
    let ownWord := fun b => outBits (.inl (layer.castSucc, o, b))
    let otherWord := fun b => inBits (.inl (layer.castSucc, p.offset layer o, b))
    let emitted := fun b => outBits (.inl (layer.succ, o, b))
    Fits m (base + 4 * P.slots) →
      (∀ b s, mem (P.outBase b + SlotDirection.ordinal s) = (out b s).toNat) →
      (∀ b s, mem (P.incBase b + SlotDirection.ordinal s) = (inc b s).toNat) →
      ∃ y, ExecWithin m rowCode ((initial cmp dst length).banks stationary.regs) y
          (14 * keyWidth + 11 * width + 14) ∧ y.mem = mem ∧ y.regs rowVerdict ≤ 1 ∧
        (y.regs rowVerdict = 1 ↔ emitted = p.update layer v.2 o ownWord otherWord) := by
  intro p length c width P own other dst keyWidth d s sub time high run up cmp stationary
    outBits inBits ownWord otherWord emitted room ho hi
  have cap (l : Fin (d * d + 1)) (i : ℕ) (hi : i < c) :
      Fits m (wordBase p v.1 P.outBase l o + i) :=
    (ends p v.1 v.1 l o room).1.of_le
      ((Nat.add_le_add_left hi.le _).trans (Nat.le_add_right ..))
  have one : Fits m 1 := ((ends p v.1 v.1 layer.succ o room).1).of_le (by
    unfold Clock.tickWidth
    omega)
  obtain ⟨x, hx, hxm, hxb, _, full⟩ := stationary_exec (m := m) (side := c)
    (Batcher.schedule (Memory.sortKey d (w + 1) w) h low) v layer o mem out P.outBase
    (cap layer.succ) (cap layer.castSucc) ho
  obtain ⟨y, hy, hym, hyb, suffix⟩ := physical_exec (base := base) v layer o mem out inc room ho hi
  obtain ⟨z, hz, hm, hb, hv⟩ :=
    hy.both hx verdict RepeatedWordCheck.verdict one rfl hym hxm hyb hxb
  refine ⟨z, hz.mono (by unfold width; omega), hm, hb, hv.trans (and_comm.trans ?_)⟩
  exact (and_congr Iff.rfl suffix).trans (full otherWord).symm

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketCompare.Check
