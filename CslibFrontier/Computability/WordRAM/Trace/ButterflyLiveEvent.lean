/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyEventCaller
public import CslibFrontier.Computability.WordRAM.RegisterBanks
import CslibFrontier.Computability.WordRAM.BankUpdates

/-!
# Checking the event of a live chronological row

## Main definitions

* `live` runs the row computation and checks the event from its output registers.
* `liveInput` appends the event offset and the verifier registers.

## Main results

* `live_exec` gives the verdict and preserves the entire computed row bank.
* `liveInput_set` retargets the row input without rebuilding the event registers.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.EventReplay.Caller

open Layers Clock

variable {s : ℕ}

/-- The event follows the register row and slot. Its offset is independent of the row. -/
@[expose] def liveInput (r k w : ℕ) (x : Data s) : Data (s + 1 + 41) :=
  template w (x.banks (fun _ : Fin 1 => (r + 2) * k + (w + 1)))

/-- In particular, an offset sweep may change the row number in the low bank. -/
theorem liveInput_set (r k w : ℕ) (x : Data s) (i : Fin s) (n : ℕ) :
    (liveInput r k w x).set (Fin.castAdd 41 (Fin.castAdd 1 i)) n =
      liveInput r k w (x.set i n) := by
  simp only [liveInput, template, Data.banks_set_left]
  rfl

/-- Compute the selected row, then use its status, packet and physical address. -/
def live (prepare : Code .exact s) (bank : Fin 51 → Fin s) (row : Fin s) :
    Code .exact (s + 1 + 41) :=
  .seq ((prepare.rename (Fin.castAdd 1)).rename (Fin.castAdd 41))
    (check (Fin.castAdd 1 ∘ bank) (Fin.castAdd 1 row) (Fin.natAdd s (0 : Fin 1)))

/-- On an active row the caller supplies only the current address in addition to
the datapath. The event displacement is already in the template. -/
theorem live_exec {h low r k w base m T : ℕ} (v : Position h) (o : Offset low)
    (fixedAt pre ticks : ℕ) (out : Bool → Clock.Port h low r k w → Bool)
    (prepare : Code .exact s) (bank : Fin 51 → Fin s) (row : Fin s) (x a : Data s)
    (run : ExecWithin m prepare x a T) (mem : a.mem = x.mem) :
    let L := physical v low r k w base fixedAt pre ticks
    let P := RelayScan.physical v.1 low L.stride base
    let start := L.current o.val + ((r + 2) * k + (w + 1))
    let d := a.comap bank
    Fits m (2 ^ w) → Fits m (start + EventOutput.outputWidth w) →
    (∀ b i, x.mem (P.outBase b + SlotDirection.ordinal i) = (out b i).toNat) →
    a.regs row = L.current o.val →
    ∃ y, ExecWithin m (live prepare bank row) (liveInput r k w x) y
        (T + (16 * EventOutput.probeWidth w + 75)) ∧
      y.comap (Fin.castAdd 41 ∘ Fin.castAdd 1) = a ∧
      y.regs (Fin.natAdd (s + 1) verdict) ≤ 1 ∧
      (y.regs (Fin.natAdd (s + 1) verdict) = 1 ↔
        List.ofFn (eventPart (terminalTick v out o)) =
          EventOutput.format w (d.regs Datapath.status) (Datapath.action d)) := by
  intro L P start d wide room ho addr
  let shift := fun _ : Fin 1 => (r + 2) * k + (w + 1)
  let z := a.banks shift
  have prep : ExecWithin m ((prepare.rename (Fin.castAdd 1)).rename (Fin.castAdd 41))
      (liveInput r k w x) (template w z) T := by
    unfold liveInput template z
    rw [show (a.banks shift).mem = x.mem from mem]
    exact (run.banks_left shift).banks_left (initial w 0 0 ⟨0, 0, 0, 0⟩ x.mem).regs
  have view : z.comap (Fin.castAdd 1 ∘ bank) = d :=
    congrArg (Data.comap bank) (a.comap_banks_left shift)
  obtain ⟨y, hy, frame, bit, test⟩ :=
    physical_exec (base := base) (Fin.castAdd 1 ∘ bank) (Fin.castAdd 1 row)
      (Fin.natAdd s (0 : Fin 1)) v o fixedAt pre ticks z out wide room
      (by change ∀ b i, a.mem _ = _; rw [mem]; exact ho)
      (by simp only [z, Data.banks, Fin.addCases_left, Fin.addCases_right, addr, shift, L])
  refine ⟨y, prep.seq hy, ?_, bit, ?_⟩
  · exact (congrArg (Data.comap (Fin.castAdd 1)) frame).trans (a.comap_banks_left shift)
  · rw [view] at test
    exact test

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.EventReplay.Caller
