/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalEventReplay
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalRead
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalDatapath
import CslibFrontier.Computability.WordRAM.CopyBankArgs
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.FinCases

/-!
# Check the event field from the live chronological datapath

## Main definitions

* `check` computes the probe address and command endpoint, fills the inputs of
  the two readers and compares the event in the terminal tick.

## Main results

* `physical_exec` relates the verdict to the entire formatted event and preserves
  the caller bank and its memory.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.EventReplay.Caller

open Layers Clock

private abbrev probeAt : Fin 41 := 15
private abbrev commandEnd : Fin 41 := 25
private abbrev probeLength : Fin 41 := 13
private abbrev commandLength : Fin 41 := 26

private def argument : Fin 7 → Fin 41 := ![0, 1, 2, 3, 4, 33, 34]

variable {s : ℕ} (bank : Fin 51 → Fin s) (row offset : Fin s)

private def source : Fin 7 → Fin s :=
  ![bank Datapath.status, bank 7, bank 8, bank 9, bank 10, bank Datapath.status, bank 7]

private def locate : Code .exact (s + 41) :=
  let left := fun i : Fin s => Fin.castAdd 41 i
  let right := fun i : Fin 41 => Fin.natAdd s i
  .seq (.op (.exactBin .add (right probeAt) (left row) (left offset))) <|
    .seq (.op (.exactBin .add (right commandEnd) (right probeAt) (right probeLength)))
      (.op (.exactBin .add (right commandEnd) (right commandEnd) (right commandLength)))

/-- Locate the event, supply the status and packet to both tests and run the verifier. -/
def check : Code .exact (s + 41) :=
  .seq (locate row offset) <|
    .seq (copyBank (Fin.castAdd 41 ∘ source bank) (Fin.natAdd s ∘ argument)
      (Fin.natAdd s commandEnd)) (code.rename (Fin.natAdd s))

/-- Reuse the event verifier's initial state with the live inputs still blank. -/
@[expose] def template (w : ℕ) (x : Data s) : Data (s + 41) :=
  x.banks (initial w 0 0 ⟨0, 0, 0, 0⟩ x.mem).regs

private theorem locate_exec {m w start : ℕ} (x : Data s)
    (addr : x.regs row + x.regs offset = start)
    (room : Fits m (start + EventOutput.outputWidth w)) :
    ExecWithin m (locate row offset) (template w x)
      (x.banks (initial w start 0 ⟨0, 0, 0, 0⟩ x.mem).regs) 3 := by
  let stop := start + EventOutput.probeWidth w + 3
  have he : Fits m stop := by rwa [show stop = start + EventOutput.outputWidth w by
    unfold stop EventOutput.outputWidth; omega]
  have hp := he.of_le (Nat.le_add_right ..)
  have hs := room.of_le (Nat.le_add_right ..)
  let a := template w x
  have input (i : Fin s) : a.regs (Fin.castAdd 41 i) = x.regs i := by
    simp only [a, template, Data.banks, Fin.addCases_left]
  have length : a.regs (Fin.natAdd s probeLength) = EventOutput.probeWidth w := by
    simp only [a, template, Data.banks, Fin.addCases_right]
    rfl
  have three : a.regs (Fin.natAdd s commandLength) = 3 := by
    simp only [a, template, Data.banks, Fin.addCases_right]
    rfl
  have inj := Fin.natAdd_injective 41 s
  have run : ExecWithin m (locate row offset) a
      ((a.set (Fin.natAdd s probeAt) start).set (Fin.natAdd s commandEnd) stop) 3 := by
    apply WP.execWithin
    wram_exec [locate, input, addr, length, three, hs, hp, he, stop,
      inj.ne (show commandLength ≠ probeAt by decide),
      inj.ne (show commandLength ≠ commandEnd by decide)]
    simp [Data.set_set, stop]
  convert run using 1
  refine Data.ext (funext <| Fin.addCases (fun i => ?_) (fun i => ?_)) rfl
  · simp only [Data.set_regs, Function.update_of_ne (Fin.castAdd_ne_natAdd i commandEnd),
      Function.update_of_ne (Fin.castAdd_ne_natAdd i probeAt), input, Data.banks, Fin.addCases_left]
  · simp only [a, template, Data.set_regs, Function.update_apply, inj.eq_iff,
      Data.banks, Fin.addCases_right]
    fin_cases i <;> rfl

private theorem frame (w start status : ℕ) (p : PublicControl.Packet) (mem : ℕ → ℕ)
    (j : Fin 41) (h : ∀ i, argument i ≠ j) :
    (initial w start status p mem).regs j = (initial w start 0 ⟨0, 0, 0, 0⟩ mem).regs j := by
  fin_cases j <;> first | rfl | exact absurd h (by decide)

/-- Compare the terminal event with the format determined by the live datapath.
The physical row and event offset need only give the correct sum. -/
theorem physical_exec {h low r k w base m : ℕ} (v : Position h) (o : Offset low)
    (fixedAt pre ticks : ℕ) (x : Data s) (out : Bool → Clock.Port h low r k w → Bool) :
    let L := physical v low r k w base fixedAt pre ticks
    let P := RelayScan.physical v.1 low L.stride base
    let start := L.current o.val + ((r + 2) * k + (w + 1))
    let d := x.comap bank
    let status := d.regs Datapath.status
    let p := Datapath.action d
    Fits m (2 ^ w) → Fits m (start + EventOutput.outputWidth w) →
    (∀ b i, x.mem (P.outBase b + SlotDirection.ordinal i) = (out b i).toNat) →
    x.regs row + x.regs offset = start →
    ∃ y, ExecWithin m (check bank row offset) (template w x) y
        (16 * EventOutput.probeWidth w + 75) ∧ y.comap (Fin.castAdd 41) = x ∧
      y.regs (Fin.natAdd s verdict) ≤ 1 ∧ (y.regs (Fin.natAdd s verdict) = 1 ↔
        List.ofFn (eventPart (terminalTick v out o)) = EventOutput.format w status p) := by
  intro L P start d status p wide room ho addr
  have image (i : Fin (EventOutput.outputWidth w)) :
      x.mem (start + i.val) = (eventPart (terminalTick v out o) i).toNat := by
    unfold start
    rw [Nat.add_assoc]
    exact current_read (base := base) v fixedAt pre ticks x.mem out ho o
      (Fin.castAdd (memoryWidth h low w) (Fin.natAdd ((r + 2) * k + (w + 1)) i))
  let input := initial w start status p x.mem
  have load : ExecWithin m (copyBank (B := .exact) (Fin.castAdd 41 ∘ source bank)
      (Fin.natAdd s ∘ argument) (Fin.natAdd s commandEnd))
      (x.banks (initial w start 0 ⟨0, 0, 0, 0⟩ x.mem).regs) (x.banks input.regs) 8 :=
    copyBank_exec_banks commandEnd x _ _ (fun i => by fin_cases i <;> rfl)
      (frame w start status p x.mem)
  obtain ⟨u, run, hm, hb, hv⟩ := exec start status p x.mem _ wide room image
  have scan := ExecWithin.banks_right x input.regs (b := code) (w := m)
    (T := 16 * EventOutput.probeWidth w + 64) (v := u) run
  have bit := Data.extend_regs_of_eq (Fin.natAdd_injective 41 s) u (x.banks input.regs)
    verdict (Fin.natAdd s verdict) rfl
  refine ⟨_, ((locate_exec row offset x addr room).seq (load.seq scan)).mono (by omega),
    Data.ext (funext fun j => ?_) hm, bit ▸ hb, bit ▸ hv⟩
  rw [Data.comap_regs,
    Data.extend_regs_of_forall_ne _ _ _ (fun i => (Fin.castAdd_ne_natAdd j i).symm)]
  simp only [Data.banks, Fin.addCases_left]

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.EventReplay.Caller
