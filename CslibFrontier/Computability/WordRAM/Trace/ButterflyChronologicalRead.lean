/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalSelector
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyRelayScan
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyClock
public import CslibFrontier.Computability.WordRAM.PackedFieldScan

/-!
# Chronological readback from physical butterfly ports

The final layer stays on the outgoing port. A predecessor may instead come
from an incoming carry or the fixed initial register image. The first active
step always uses the initial image, even in the middle of a bucket.

## Main results

* `current_read` and `edge_read` locate terminal and carry bits.
* `fields_read` recovers the current tick and the predecessor register prefix.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Clock

open Layers WordRAM.Probe

/-- Width of the sorter payload and its chronological key. -/
abbrev memoryWidth (h low w : ℕ) := (w + 1 + (h + low)) + Memory.fields (w + 1) w

/-- Bit indices of the actual vector carried by each physical arc of the clock. -/
abbrev Port (h low r k w : ℕ) :=
  Neighbors.Slot h low (tickWidth r k w + memoryWidth h low w)
    ((h + low) * (h + low))

/-- The event suffix follows the sorting schedule. The chronological fields are stationary. -/
@[expose] noncomputable def physicalSchedule (h low r k w : ℕ) :
    Schedule h low
      (tickWidth r k w + memoryWidth h low w)
      ((h + low) * (h + low)) :=
  Stationary.schedule (tickWidth r k w)
    (Batcher.schedule (Memory.sortKey (h + low) (w + 1) w) h low)

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Clock

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological

open Layers WordRAM.Probe Clock

/-- The terminal word is stationary on the outgoing stay buffer. Carry slots on
the incoming buffers are selected at the cyclic predecessor of the current cursor. -/
@[expose] def physical {h : ℕ} (v : Position h)
    (low r k w base fixedAt pre ticks : ℕ) : Layout :=
  let width := tickWidth r k w + memoryWidth h low w
  let P := RelayScan.physical v.1 low width base
  let edge := if hl : 0 < v.2.val then
    let j := Neighbors.carry v.2 hl
    P.incBase (decide (((finRotate _).symm v.1).val ≤ j.val)) +
      (SlotDirection.cells h low + j.val) * width
    else fixedAt
  ⟨2 ^ low * v.2.val, width, P.outBase false + ((h + low) * (h + low) * 2 ^ low) * width,
    edge, fixedAt, pre, pre + ticks⟩

/-- The actual terminal outgoing bit is at the current row address. -/
theorem current_read {h low r k w base : ℕ} (v : Position h)
    (fixedAt pre ticks : ℕ) (mem : ℕ → ℕ) (out : Bool → Clock.Port h low r k w → Bool) :
    let L := physical v low r k w base fixedAt pre ticks
    let P := RelayScan.physical v.1 low L.stride base
    let mask := Neighbors.mask (physicalSchedule h low r k w)
    let exit := Butterfly.selected mask v.1 out
    (∀ b s, mem (P.outBase b + SlotDirection.ordinal s) = (out b s).toNat) →
      ∀ (o : Offset low) (b : Fin L.stride),
        mem (L.current o.val + b.val) =
          (exit (.inl (Fin.last ((h + low) * (h + low)), o, b))).toNat := by
  intro L P mask exit image o b
  have side : (mask (.inl (Fin.last ((h + low) * (h + low)), o, b))).val.testBit v.1.val =
      false := SlotDirection.terminal_side (low := low) (side := tickWidth r k w)
    (Memory.sortKey (h + low) (w + 1) w) v.1 o b
  change mem (L.current o.val + b.val) = (out _ _).toNat
  rw [side, ← image false]
  simp only [L, Layout.current, physical, P, SlotDirection.ordinal, Fin.val_last, Nat.add_mul,
    Nat.add_assoc]

/-- The selected incoming carry word is exactly the predecessor supplied by the
occupied incoming ports at a nonzero lane. -/
theorem edge_read {h low r k w base : ℕ} (v : Position h) (hl : 0 < v.2.val)
    (fixedAt pre ticks : ℕ) (mem : ℕ → ℕ) (inc : Bool → Clock.Port h low r k w → Bool) :
    let L := physical v low r k w base fixedAt pre ticks
    let P := RelayScan.physical v.1 low L.stride base
    let mask := Neighbors.mask (physicalSchedule h low r k w)
    let enter := Butterfly.selected mask ((finRotate _).symm v.1) inc
    (∀ b s, mem (P.incBase b + SlotDirection.ordinal s) = (inc b s).toNat) →
      ∀ b : Fin L.stride,
        mem (L.edge + b.val) = (enter (.inr (Neighbors.carry v.2 hl, b))).toNat := by
  intro L P mask enter image b
  let j := Neighbors.carry v.2 hl
  have side : (mask (.inr (j, b))).val.testBit ((finRotate _).symm v.1).val =
      decide (((finRotate _).symm v.1).val ≤ j.val) := by
    apply Bool.eq_iff_iff.mpr
    simp only [mask, Neighbors.mask, rowMask, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    omega
  change mem (L.edge + b.val) = (inc _ _).toNat
  rw [side, ← image]
  simp only [L, P, physical, hl, ↓reduceDIte, SlotDirection.ordinal, j, Nat.add_assoc]

/-- Chronological word in the occupied terminal row. -/
@[expose] noncomputable def terminalTick {h low r k w : ℕ} (v : Position h)
    (out : Bool → Clock.Port h low r k w → Bool) (o : Offset low) : BitString (tickWidth r k w) :=
  let mask := Neighbors.mask (physicalSchedule h low r k w)
  let exit := Butterfly.selected mask v.1 out
  fun b => exit (.inl (Fin.last ((h + low) * (h + low)), o, Fin.castAdd (memoryWidth h low w) b))

/-- Chronological predecessor supplied by the fixed start or the occupied ports. -/
@[expose] noncomputable def predecessorTick {h low r k w : ℕ} (v : Position h) (pre : ℕ)
    (start : PublicWiring.Row r k) (out inc : Bool → Clock.Port h low r k w → Bool)
    (o : Offset low) : BitString (tickWidth r k w) :=
  let mask := Neighbors.mask (physicalSchedule h low r k w)
  let enter := Butterfly.selected mask ((finRotate _).symm v.1) inc
  let edge := (Neighbors.predecessor v.2 enter).map (· ∘ Fin.castAdd (memoryWidth h low w))
  let seed := pack start ((false, 0) : BinaryChoice.Slot w) (fun _ => false)
  if (Batcher.row v.2 o).val = pre then seed
  else (Memory.nearby (terminalTick v out) edge o).getD seed

/-- Reading the selected physical addresses recovers exactly the register bits and
current tick used by the local chronological predicate. The fixed source only
needs the register prefix, because the predecessor's choice and event are unread. -/
theorem fields_read {h low r k w base : ℕ} (v : Position h) (fixedAt pre ticks : ℕ)
    (start : PublicWiring.Row r k) (mem : ℕ → ℕ)
    (out inc : Bool → Clock.Port h low r k w → Bool) :
    let L := physical v low r k w base fixedAt pre ticks
    let C := tickWidth r k w
    let D := (r + 2) * k
    let P := RelayScan.physical v.1 low L.stride base
    (∀ b s, mem (P.outBase b + SlotDirection.ordinal s) = (out b s).toNat) →
    (∀ b s, mem (P.incBase b + SlotDirection.ordinal s) = (inc b s).toNat) →
    (∀ j : Fin D, mem (fixedAt + j.val) = (RowAdjacency.packedRow start j).toNat) →
    ∀ o : Offset low,
      PackedFieldScan.bits mem (L.current o.val) C = terminalTick v out o ∧
      PackedFieldScan.bits mem (L.previous o.val) D =
        predecessorTick v pre start out inc o ∘ Fin.castAdd (EventOutput.outputWidth w) ∘
          Fin.castAdd (w + 1) := by
  intro L C D P ho hi hfixed o
  let word := terminalTick v out
  let mask := Neighbors.mask (physicalSchedule h low r k w)
  let enter := Butterfly.selected mask ((finRotate _).symm v.1) inc
  let carried := (Neighbors.predecessor v.2 enter).map (· ∘ Fin.castAdd (memoryWidth h low w))
  let initialWord := pack start ((false, 0) : BinaryChoice.Slot w) (fun _ => false)
  let before := if (Batcher.row v.2 o).val = pre then initialWord
    else (Memory.nearby word carried o).getD initialWord
  have ofNat {m : ℕ} {b : Bool} (h : m = b.toNat) : decide (m = 1) = b := by
    cases b <;> simp [h]
  have hcurrent (o : Offset low) : PackedFieldScan.bits mem (L.current o.val) C = word o :=
    funext fun b => ofNat (current_read (base := base) v fixedAt pre ticks mem out ho o
      (Fin.castAdd (memoryWidth h low w) b))
  refine ⟨hcurrent o, ?_⟩
  change PackedFieldScan.bits mem (L.previous o.val) D =
    before ∘ Fin.castAdd (EventOutput.outputWidth w) ∘ Fin.castAdd (w + 1)
  have hrow : (Batcher.row v.2 o).val = L.origin + o.val := Nat.add_comm ..
  have hf : PackedFieldScan.bits mem fixedAt D = RowAdjacency.packedRow start :=
    funext fun b => ofNat (hfixed b)
  have hinit : initialWord ∘ Fin.castAdd (EventOutput.outputWidth w) ∘ Fin.castAdd (w + 1) =
      RowAdjacency.packedRow start :=
    funext fun b => by simp only [Function.comp_apply, initialWord, pack, Fin.append_left]
  by_cases he : L.origin + o.val = pre
  · have hPrev : L.previous o.val = fixedAt := ite_eq_left he
    simpa only [before, hrow, he, ↓reduceIte, hPrev, hinit] using hf
  · by_cases hn : 0 < o.val
    · let p : Offset low := ⟨o.val - 1, by have := o.isLt; omega⟩
      have ha : L.current o.val - L.stride = L.current p.val := by
        have hsplit : o.val * L.stride = p.val * L.stride + L.stride := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel hn]
        simp only [Layout.current, hsplit, ← Nat.add_assoc, Nat.add_sub_cancel]
      have hPrev : L.previous o.val = L.current p.val := by
        simp only [Layout.previous, show L.origin + o.val ≠ L.first from he,
          Nat.ne_of_gt hn, ↓reduceIte, ha]
      rw [hPrev]
      funext b
      simpa only [before, hrow, he, Memory.nearby, hn, ↓reduceIte, ↓reduceDIte, Option.getD_some,
        p, PackedFieldScan.bits, Function.comp_def, Fin.val_castAdd] using
        congrFun (hcurrent p) (Fin.castAdd _ (Fin.castAdd _ b))
    · have ho0 : o.val = 0 := by omega
      have hPrev : L.previous o.val = L.edge := by
        simp only [Layout.previous, ho0, show L.origin + 0 ≠ L.first from ho0 ▸ he, ↓reduceIte]
      rw [hPrev]
      by_cases hl : 0 < v.2.val
      · funext b
        let i : Fin L.stride := Fin.castAdd (memoryWidth h low w)
          (Fin.castAdd (EventOutput.outputWidth w) (Fin.castAdd (w + 1) b))
        simpa only [before, hrow, he, Memory.nearby, hn, Neighbors.predecessor, carried, hl,
          ↓reduceDIte, ↓reduceIte, Option.map_some, Option.getD_some, PackedFieldScan.bits,
          Function.comp_def, i, Fin.val_castAdd] using
          ofNat (edge_read (base := base) v hl fixedAt pre ticks mem inc hi i)
      · have hs : L.edge = fixedAt := by simp only [L, physical, hl, ↓reduceDIte]
        simpa only [before, hrow, he, Memory.nearby, hn, Neighbors.predecessor, carried, hl,
          ↓reduceDIte, ↓reduceIte, Option.map_none, Option.getD_none, hinit, hs] using hf

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological
