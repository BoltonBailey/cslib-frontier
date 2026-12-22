/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketHistory
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyClock

/-!
# Recovering the clock history of a butterfly bucket

A source word contains a chronological tick and a routed memory record.
Reading the active chronological fields recovers the entire local assignment.
For a grid filled by the prefix and the active interval, only two checks
remain. Inactive chronological rows must match their literals and every
routed suffix must encode the probe from that same row.

## Main results

* `Clock.recoverTicks_localRows` is the left inverse for a local assignment.
* `BucketEvents.launch_iff` splits a full source image into the two fields.
* `BucketEvents.chronological_iff` reduces the first check to the prefix.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

local notation "suffix(" h ", " low ", " w ")" =>
  (w + 1 + (h + low)) + Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Memory.fields (w + 1) w

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Clock

open Layers PublicWiring Probe

variable {h low t r k w : ℕ}

/-- Pack the source row using just the literal words at this bucket's offsets. The
routed memory word uses the same event as the stationary chronological field. -/
@[expose] def localRows (pre : ℕ) (cap : pre + t ≤ 2 ^ (h + low)) (start : Row r k)
    (l : Lane h) (literal : Offset low → BitString (EventOutput.outputWidth w))
    (z : Local pre cap (Tick r k w) l) (o : Offset low) :
    BitString (tickWidth r k w + suffix(h, low, w)) :=
  let row := field pre cap (@Tick.row r k w) (fun _ => start)
  let slot := field pre cap (fun x : Tick r k w => x.1) (fun _ => (false, 0))
  let event := fun q => field pre cap (@Tick.event r k w) (fun _ => literal q) l z q
  let raw := fun q => event q ∘ Fin.castAdd 3
  Fin.append (pack (row l z o) (slot l z o) (event o))
    (Probe.routedProbe (h + low) (w + 1) w (Batcher.row l o) (raw o))

/-- The complete source row with this bucket's literals read in the initial network. -/
@[expose] def physicalRows (pre : List (BitString (EventOutput.outputWidth w)))
    (cap : pre.length + t ≤ 2 ^ (h + low)) (start : Row r k)
    (l : Lane h) :
    Local pre.length cap (Tick r k w) l → Offset low →
      BitString (tickWidth r k w + suffix(h, low, w)) :=
  localRows pre.length cap start l (literalAt pre ∘ Batcher.row l)

/-- Recover all active ticks of a bucket from its full source word array. -/
@[expose] def recoverTicks (pre : ℕ) (cap : pre + t ≤ 2 ^ (h + low)) (l : Lane h)
    (emit : Offset low → BitString (tickWidth r k w + suffix(h, low, w))) :
    Local pre cap (Tick r k w) l := fun j =>
  let o := (Batcher.coordinates h low (position pre cap j.val)).2
  let v := emit o ∘ Fin.castAdd (suffix(h, low, w))
  (slotPart v, rowPart v, eventPart v)

/-- Reading packed active ticks returns the unique local hidden assignment. -/
theorem recoverTicks_localRows (pre : ℕ) (cap : pre + t ≤ 2 ^ (h + low)) (start : Row r k)
    (l : Lane h) (literal : Offset low → BitString (EventOutput.outputWidth w))
    (z : Local pre cap (Tick r k w) l) :
    recoverTicks pre cap l (localRows pre cap start l literal z) = z := by
  funext j
  let o := (Batcher.coordinates h low (position pre cap j.val)).2
  have hrow := field_at_local pre cap (@Tick.row r k w) (fun _ => start) l z j
  have hslot := field_at_local pre cap (fun x : Tick r k w => x.1) (fun _ => (false, 0)) l z j
  have hevent := field_at_local pre cap (@Tick.event r k w) (fun _ => literal o) l z j
  have ha : (localRows pre cap start l literal z o ∘ Fin.castAdd (suffix(h, low, w))) =
      pack (z j).row (z j).1 (z j).event := by
    simp only [localRows, Function.comp_def, Fin.append_left]
    rw [hrow, hslot, hevent]
  unfold recoverTicks
  change (slotPart (localRows pre cap start l literal z o ∘ Fin.castAdd (suffix(h, low, w))),
    rowPart (localRows pre cap start l literal z o ∘ Fin.castAdd (suffix(h, low, w))),
    eventPart (localRows pre cap start l literal z o ∘ Fin.castAdd (suffix(h, low, w)))) = z j
  rw [ha, row_pack, slot_pack, event_pack]
  rfl


end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Clock

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketEvents

open Layers Probe

/-- Read the chronological probe word from a selected layer-zero row. -/
@[expose] def sourceProbe {h low r k w : ℕ}
    (src : Offset low → BitString (Clock.tickWidth r k w + suffix(h, low, w)))
    (o : Offset low) : BitString (EventOutput.probeWidth w) :=
  Clock.eventPart (src o ∘ Fin.castAdd (suffix(h, low, w))) ∘ Fin.castAdd 3

private theorem localRows_tied {h low t r k w : ℕ} (pre : ℕ) (cap : pre + t ≤ 2 ^ (h + low))
    (start : PublicWiring.Row r k) (l : Lane h)
    (literal : Offset low → BitString (EventOutput.outputWidth w))
    (z : Clock.Local pre cap (Clock.Tick r k w) l) (o : Offset low) :
    let src := Clock.localRows pre cap start l literal z
    src o ∘ Fin.natAdd (Clock.tickWidth r k w) =
      routedProbe (h + low) (w + 1) w (Batcher.row l o) (sourceProbe src o) := by
  intro src
  have hSource : sourceProbe src o =
      Clock.field pre cap (@Clock.Tick.event r k w) (fun _ => literal o) l z o ∘
        Fin.castAdd 3 := by
    have hLeft : src o ∘ Fin.castAdd (suffix(h, low, w)) = _ :=
      funext fun _ => Fin.append_left ..
    exact congrArg (· ∘ Fin.castAdd 3)
      ((congrArg Clock.eventPart hLeft).trans (Clock.event_pack ..))
  rw [hSource, show src o ∘ Fin.natAdd (Clock.tickWidth r k w) = _ from
    funext fun _ => Fin.append_right ..]

/-- Split the launch row equation into its chronological literal part and the event ties
verified by the native physical scan. Both parts together imply the original equation. -/
theorem launch_iff {h low t r k w : ℕ} (pre : ℕ) (cap : pre + t ≤ 2 ^ (h + low))
    (start : PublicWiring.Row r k) (l : Lane h)
    (literal : Offset low → BitString (EventOutput.outputWidth w))
    (src : Offset low → BitString (Clock.tickWidth r k w + suffix(h, low, w))) :
    let z := Clock.recoverTicks pre cap l src
    let rows := Clock.localRows pre cap start l literal z
    rows = src ↔
      (∀ o, rows o ∘ Fin.castAdd (suffix(h, low, w)) =
        src o ∘ Fin.castAdd (suffix(h, low, w))) ∧
      (∀ o, src o ∘ Fin.natAdd (Clock.tickWidth r k w) =
        routedProbe (h + low) (w + 1) w (Batcher.row l o) (sourceProbe src o)) := by
  intro z rows
  refine ⟨fun he => ⟨fun o => congrArg (fun f => f o ∘ Fin.castAdd _) he,
      fun o => he ▸ localRows_tied pre cap start l literal z o⟩,
    fun ⟨left, tie⟩ => funext fun o => funext <| Fin.addCases (congrFun (left o)) fun b => ?_⟩
  have hRaw : sourceProbe rows o = sourceProbe src o :=
    congrArg (fun word => Clock.eventPart word ∘ Fin.castAdd 3) (left o)
  have hT := localRows_tied pre cap start l literal z o
  change rows o ∘ _ = routedProbe _ _ _ _ (sourceProbe rows o) at hT
  rw [hRaw] at hT
  exact congrFun (hT.trans (tie o).symm) b

private theorem pack_readback {r k w : ℕ} (src : BitString (Clock.tickWidth r k w)) :
    Clock.pack (Clock.rowPart src) (Clock.slotPart src) (Clock.eventPart src) = src := by
  let regs := src ∘ Fin.castAdd (EventOutput.outputWidth w) ∘ Fin.castAdd (w + 1)
  have hregs : RowAdjacency.packedRow (Clock.rowPart src) = regs := by
    apply BitString.blocksEquiv.injective; funext i
    change BitString.block (RowAdjacency.packedRow (Clock.rowPart src)) i = BitString.block regs i
    rw [RowAdjacency.block_packedRow]
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun b => ?_) j) i <;>
      simp only [RowAdjacency.columnAt, Fin.cases_zero, Fin.cases_succ, Clock.rowPart,
        Equiv.symm_apply_apply, regs]
  let slot := src ∘ Fin.castAdd (EventOutput.outputWidth w) ∘ Fin.natAdd ((r + 2) * k)
  have hslot : Fin.append ((BitString.equivFin w).symm (Clock.slotPart src).2)
      (fun _ : Fin 1 => (Clock.slotPart src).1) = slot :=
    funext <| Fin.addCases
      (fun _ => by simp only [Clock.slotPart, Equiv.symm_apply_apply, Fin.append_left,
        Function.comp_apply, slot])
      (fun j => by
        obtain rfl : j = 0 := Subsingleton.elim ..
        simp only [Fin.append_right, Clock.slotPart, Function.comp_apply, slot]; rfl)
  rw [Clock.pack, hregs, hslot]
  exact funext <| Fin.addCases
    (Fin.addCases (fun _ => by simp [regs]) (fun _ => by simp [slot]))
    (fun _ => by simp [Clock.eventPart])

/-- The active chronological rows impose no additional literal comparison.
At every prefix row the start state, zero slot and issued literal must all match. -/
theorem chronological_iff {h low t r k w : ℕ} (pre : ℕ) (cap : pre + t = 2 ^ (h + low))
    (start : PublicWiring.Row r k) (l : Lane h)
    (literal : Offset low → BitString (EventOutput.outputWidth w))
    (src : Offset low → BitString (Clock.tickWidth r k w + suffix(h, low, w))) :
    let z := Clock.recoverTicks pre cap.le l src
    let rows := Clock.localRows pre cap.le start l literal z
    (∀ o, rows o ∘ Fin.castAdd (suffix(h, low, w)) =
      src o ∘ Fin.castAdd (suffix(h, low, w))) ↔
      ∀ o : Offset low, (Batcher.row l o).val < pre →
        src o ∘ Fin.castAdd (suffix(h, low, w)) =
          Clock.pack start (false, 0) (literal o) := by
  intro z rows
  have chronological (o : Offset low) :
      rows o ∘ Fin.castAdd (suffix(h, low, w)) =
        Clock.pack (Clock.field pre cap.le (@Clock.Tick.row r k w) (fun _ => start) l z o)
          (Clock.field pre cap.le (fun x : Clock.Tick r k w => x.1) (fun _ => (false, 0)) l z o)
          (Clock.field pre cap.le (@Clock.Tick.event r k w) (fun _ => literal o) l z o) :=
    funext fun _ => Fin.append_left ..
  have inactive (o : Offset low) (ho : (Batcher.row l o).val < pre) :
      rows o ∘ Fin.castAdd (suffix(h, low, w)) =
        Clock.pack start (false, 0) (literal o) := by
    rw [chronological]
    simp only [Clock.field, show ¬ (pre ≤ (Batcher.row l o).val ∧
      (Batcher.row l o).val < pre + t) by omega, ↓reduceDIte]
  refine ⟨fun h o ho => (h o).symm.trans (inactive o ho), fun lit o => ?_⟩
  by_cases ho : (Batcher.row l o).val < pre
  · exact (inactive o ho).trans (lit o ho).symm
  · have ha : pre ≤ (Batcher.row l o).val ∧ (Batcher.row l o).val < pre + t :=
      ⟨Nat.le_of_not_gt ho, by have := (Batcher.row l o).isLt; omega⟩
    have hb : (Batcher.coordinates h low (Clock.position pre cap.le
        ⟨(Batcher.row l o).val - pre, by omega⟩)).2 = o := by
      rw [show Clock.position pre cap.le ⟨(Batcher.row l o).val - pre, by omega⟩ = Batcher.row l o
        from Fin.ext (by change pre + ((Batcher.row l o).val - pre) = _; omega),
        Batcher.coordinates_row]
    rw [chronological]
    simp only [Clock.field, ha.1, ha.2, and_self, ↓reduceDIte, z, Clock.recoverTicks, hb,
      Clock.Tick.row, Clock.Tick.event, pack_readback]

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.BucketEvents
