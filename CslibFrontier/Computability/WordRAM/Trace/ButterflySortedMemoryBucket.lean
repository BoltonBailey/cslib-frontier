/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

import CslibFrontier.Computability.WordRAM.Trace.ButterflySortedMemoryCaller
import CslibFrontier.Computability.WordRAM.Trace.ButterflySortedMemoryLocate
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalOffsetSweep
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalBounds

/-!
# A sorted-memory sweep over the physical terminal and carry ports

## Main definitions

* `code` locates and checks the current and predecessor payloads at each offset.

## Main results

* `exec` characterizes the final verdict by `Memory.bucket`, including the first
  global row and the carry across a lane boundary.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.SortedMemoryBucket

open Layers Clock SortedMemoryGeometry

private def step : Code .exact 79 :=
  .seq (SortedMemoryLocate.code.rename (Fin.castAdd 58))
    (SortedMemoryRead.Caller.check SortedMemoryLocate.output)

private abbrev stepVerdict : Fin 79 := Fin.natAdd 21 SortedMemoryRead.verdict

private def stepInitial (L : Chronological.Layout) (h low r k w o : ℕ) (mem : ℕ → ℕ) : Data 79 :=
  (SortedMemoryLocate.initial L o (skip h low r k w) (w + 1) w mem).banks
    (SortedMemoryRead.initial 0 0 (w + 1) w false mem).regs

private theorem set_left {r s : ℕ} (x : Data r) (b : Fin s → ℕ) (i : Fin r) (o : ℕ) :
    (x.banks b).set (Fin.castAdd s i) o = (x.set i o).banks b := by
  refine Data.ext (funext <| Fin.addCases (fun j => ?_) (fun j => ?_)) rfl
  · by_cases he : j = i
    · subst j
      simp [Data.banks]
    · simp [Data.banks, he, (Fin.castAdd_injective r s).ne he]
  · simp [Data.banks, (Fin.castAdd_ne_natAdd i j).symm]

private theorem stepInitial_set_offset (L : Chronological.Layout) (h low r k w old o : ℕ)
    (mem : ℕ → ℕ) :
    (stepInitial L h low r k w old mem).set 0 o = stepInitial L h low r k w o mem := by
  have hh : (Chronological.initial L old mem).set 0 o = Chronological.initial L o mem :=
    Data.ext (funext fun i => by fin_cases i <;> rfl) rfl
  change (stepInitial L h low r k w old mem).set
    (Fin.castAdd 58 (Fin.castAdd 8 (0 : Fin 13))) o = _
  simp only [stepInitial, SortedMemoryLocate.initial, set_left, hh]

private theorem step_exec {h low r k w base m : ℕ} (v : Position h) (o : Offset low) (mem : ℕ → ℕ)
    (out inc : Bool → Port h low r k w → Bool) :
    let L := layout v low r k w base
    let P := RelayScan.physical v.1 low L.stride base
    (∀ b i, mem (P.outBase b + SlotDirection.ordinal i) = (out b i).toNat) →
    (∀ b i, mem (P.incBase b + SlotDirection.ordinal i) = (inc b i).toNat) →
    h + low ≤ m → Fits m (base + 4 * P.slots) → w + 1 ≤ m →
    ∃ z, ExecWithin m step (stepInitial L h low r k w o.val mem) z
        (22 * (w + 1) + 33 * w + 72) ∧
      z.mem = mem ∧ z.regs stepVerdict ≤ 1 ∧ (z.regs stepVerdict = 1 ↔
        Memory.check (w + 1) w (payload v out o) (previous v out inc o)) := by
  intro L P ho hi time room width
  let offset := skip h low r k w
  let prev := L.previous o.val + skip h low r k w
  obtain ⟨active, ha, hc, hp⟩ :=
    address_room (base := base) (r := r) (k := k) (w := w) v o time room
  change Fits m (L.current o.val + offset + Memory.fields (w + 1) w) at hc
  change Fits m (L.previous o.val + offset + Memory.fields (w + 1) w) at hp
  obtain ⟨y, h, hm, hv⟩ :=
    SortedMemoryLocate.exec (skip := offset) (a := w + 1) (w := w) L mem active ha
      (hc.of_le (by unfold Memory.fields; omega))
      (hp.of_le (by unfold Memory.fields; omega))
  have he : decide (0 < L.origin ∨ 0 < o.val) = present v o := by
    change decide (0 < 2 ^ low * v.2.val ∨ 0 < o.val) = _
    simp [present, Nat.pos_iff_ne_zero]
  obtain ⟨now, before⟩ := images (base := base) v mem out inc ho hi o
  rw [previous_eq]
  have read : ∃ z, ExecWithin m (SortedMemoryRead.Caller.check SortedMemoryLocate.output)
        (y.banks (SortedMemoryRead.initial 0 0 (w + 1) w false y.mem).regs) z
        (22 * (w + 1) + 33 * w + 47) ∧ z.comap (Fin.castAdd 58) = y ∧
        z.regs (Fin.natAdd 21 SortedMemoryRead.verdict) ≤ 1 ∧
        (z.regs (Fin.natAdd 21 SortedMemoryRead.verdict) = 1 ↔
          Memory.check (w + 1) w (payload v out o)
            (if present v o then some (previousRead v out inc o) else none)) := by
    refine SortedMemoryRead.Caller.exec y SortedMemoryLocate.output (payload v out o)
      (previousRead v out inc o) (present v o) (fun i => by rw [hv, he])
      hc (prev := prev) (hp.of_le (by unfold Memory.fields; omega)) width (by omega)
      (by rw [hm]; exact now) ?_
    rw [hm]
    intro _
    have read {n : ℕ} {a : Bool} (h : n = a.toNat) : decide (n = 1) = a := by
      cases a <;> simp [h]
    constructor
    · funext j
      simpa only [prev, Memory.addr, PackedFieldScan.bits, Fin.val_succ, Fin.val_castAdd,
        Nat.add_comm j.val 1, Nat.add_assoc] using
          read (before (Fin.succ (Fin.castAdd (w + w) j)))
    · funext j
      simpa only [prev, Memory.value, PackedFieldScan.bits, Fin.val_succ, Fin.val_natAdd,
        Fin.val_castAdd, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          read (before (Fin.succ (Fin.natAdd (w + 1) (Fin.castAdd w j))))
  obtain ⟨z, hz, hzLeft, hb, hvz⟩ := read
  rw [hm] at hz
  exact ⟨z, ((h.banks_left _).seq hz).mono (by omega), (congrArg Data.mem hzLeft).trans hm,
    hb, hvz⟩

/-- Fixed native sorted-memory loop with a reusable payload reader. -/
def code : Code .exact 162 := Chronological.OffsetSweep.code step (0 : Fin 79) stepVerdict

/-- The physical row geometry and one reusable scratch bank for the sorted pass. -/
def initial (L : Chronological.Layout) (h low r k w : ℕ) (mem : ℕ → ℕ) (scratch : Data 79) :
    Data 162 :=
  Chronological.OffsetSweep.initial (2 ^ low) (stepInitial L h low r k w 0 mem) scratch

/-- The caller can share this template's memory with the other bucket passes. -/
theorem initial_mem (L : Chronological.Layout) (h low r k w : ℕ) (mem : ℕ → ℕ)
    (scratch : Data 79) : (initial L h low r k w mem scratch).mem = mem := by
  change (stepInitial L h low r k w 0 mem).mem = mem
  rfl

/-- Final verdict of the sorted-memory bucket. -/
abbrev verdict : Fin 162 := Chronological.OffsetSweep.verdict 79

/-- The native pass checks `Memory.bucket` on the actual selected terminal and carry ports. -/
theorem exec {h low r k w base m : ℕ} (v : Position h) (mem : ℕ → ℕ) (scratch : Data 79)
    (out inc : Bool → Port h low r k w → Bool) :
    let L := layout v low r k w base
    let P := RelayScan.physical v.1 low L.stride base
    h + low ≤ m → Fits m (base + 4 * P.slots) → w + 1 ≤ m →
    (∀ b i, mem (P.outBase b + SlotDirection.ordinal i) = (out b i).toNat) →
    (∀ b i, mem (P.incBase b + SlotDirection.ordinal i) = (inc b i).toNat) →
    ∃ y, ExecWithin m code (initial L h low r k w mem scratch) y
        (2 ^ low * (22 * (w + 1) + 33 * w + 157) + 2) ∧
      y.mem = mem ∧ y.regs verdict ≤ 1 ∧ (y.regs verdict = 1 ↔
        Memory.bucket (h + low) (w + 1) w (terminal v out) (edge v inc)) := by
  intro L P hTime hPacket hw ho hi
  let good (o : Offset low) :=
    Memory.check (w + 1) w (payload v out o) (SortedMemoryGeometry.previous v out inc o)
  let accept (i : ℕ) : Prop := ∀ h : i < 2 ^ low, good ⟨i, h⟩
  let template := stepInitial L h low r k w 0 mem
  have hMem : template.mem = mem := rfl
  have hN : Fits m (2 ^ low) :=
    Nat.pow_lt_pow_right Nat.one_lt_two (by have := v.1.isLt; omega)
  have hStep (i : ℕ) (hi' : i < 2 ^ low) : ∃ b,
      ExecWithin m step (template.set 0 i) b (22 * (w + 1) + 33 * w + 72) ∧
      b.mem = template.mem ∧ b.regs stepVerdict ≤ 1 ∧ (b.regs stepVerdict = 1 ↔ accept i) := by
    let o : Offset low := ⟨i, hi'⟩
    obtain ⟨b, hb, hbm, hbb, hbv⟩ := step_exec (base := base) v o mem out inc ho hi hTime hPacket hw
    refine ⟨b, ?_, hbm.trans hMem.symm, hbb, hbv.trans ⟨fun h _ => h, fun h => h hi'⟩⟩
    rwa [stepInitial_set_offset]
  obtain ⟨y, hy, hm, hbit, hv⟩ := Chronological.OffsetSweep.exec step (0 : Fin 79)
    stepVerdict accept template scratch hN hStep
  refine ⟨y, hy, hm.trans hMem, hbit, hv.trans ?_⟩
  change (∀ i < 2 ^ low, accept i) ↔ ∀ o, good o
  exact ⟨fun h o => h o.val o.isLt o.isLt, fun h i _ hi' => h ⟨i, hi'⟩⟩

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.SortedMemoryBucket
