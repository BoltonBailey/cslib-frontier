/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.PublicSlotTape
public import CslibFrontier.Computability.WordRAM.Trace.PublicStreamPipeline
public import CslibFrontier.Computability.WordRAM.Trace.ObservedPath
public import CslibFrontier.Computability.WordRAM.Trace.StreamReadback
import CslibFrontier.Computability.WordRAM.Trace.StreamTapeCorrect

/-!
# Native stream readback after a checked clock run

A successful observation supplies a command list. When those commands decode,
the installer and writer turn the physical command wires into the reserved stream.
The final read loop preserves every bit and loads it into its word register.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PublicCount

open Circuits Circuits.Boolean BinaryChoice Jobs Jobs.Writer PublicControl RowAdjacency
open PublicWiring PublicBuses OutputBuses PublicClock EventOutput

private theorem commands_of_list {w t : ℕ} (events : Fin t → BitString (outputWidth w)) :
    commands events = (List.ofFn (readCommand w ∘ events)).filterMap id := by
  simp only [EventOutput.commands, List.filterMap_eq_flatMap_toList, List.flatMap_def,
    List.map_ofFn,
    Function.comp_def, id_eq]

/-- The observed path's commands are exactly the non-idle entries of the fixed physical tape. -/
theorem observed_commands_of_slots (emit : EventOutput.Family)
    (addr : AddressFamily) (sel : SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w : ℕ) (p : List (Instruction .exact r)) (t : ℕ) (s : Registers r)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (xs : Fin t → Slot w)
    (y : BitString (t * rowWidth r (busWidth r w s.pc t))) (z : JobPath r)
    (hz : observed emit addr sel cmp family alu w p t s advice xs y = some z) :
    z.commands = (physicalSlots emit addr sel cmp family alu w p t s advice xs y).filterMap id := by
  unfold observed exteriorPath at hz
  dsimp only at hz
  split_ifs at hz
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hz
  exact commands_of_list _

/-- One fixed native code installs the checked circuit's command bits, accepts the decoded
completed jobs, and reads the exact reserved private processor input stream. -/
theorem observed_pipeline (emit : EventOutput.Family) (addr : AddressFamily) (sel : SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w : ℕ) (p : List (Instruction .exact r)) (t : ℕ) (s : Registers r)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (xs : Fin t → Slot w)
    (y : BitString (t * rowWidth r (busWidth r w s.pc t))) (z : JobPath r)
    (hz : observed emit addr sel cmp family alu w p t s advice xs y = some z)
    (n output input base : ℕ) (m : ℕ → ℕ) (dst : Fin 23) (js : List (List Bool))
    (hn : 4096 ≤ n)
    (hsep : commandSource r w t output + t * outputWidth w ≤ input)
    (hsep' : input + 2 * t ≤ base)
    (hfit : Fits w (base + max ((t + 2) * (n / 8) + 1) (StreamPipeline.bitCount w n t)))
    (hbits : ∀ (i : Fin t) (j : Fin 3),
      m (output + (physicalCommandIndex r w t i j).val) =
        (physicalOutputs emit addr sel cmp family alu w p t s advice xs y
          (physicalCommandIndex r w t i j)).toNat)
    (hzero : ∀ a, base ≤ a → m a = 0) (ha : Jobs.decode n.sqrt z.commands = some js) :
    ∃ result : Data 40, ExecWithin w (StreamPipeline.code dst)
      (StreamPipeline.initial w n (commandSource r w t output) (outputWidth w) input base t m)
      result ((16 * w + 54) * t + 5 * (n / 8) + 10) ∧
      result.regs (StreamPipeline.writeBank dst) = 1 ∧
      ∀ i : Fin (StreamPipeline.bitCount w n t),
        result.mem (base + i.val) = (writer w n t js i).toNat ∧
        ∃ loaded : Data 5, Exec w (.op (.load FinalRead.ReadReg.word FinalRead.ReadReg.cursor) :
              Code .exact 5)
            (FinalRead.afterReads i.val (FinalRead.initial base (StreamPipeline.bitCount w n t)
              result.mem)) loaded 1 ∧
          loaded.regs FinalRead.ReadReg.word = (writer w n t js i).toNat := by
  have hwidth : Fits w n.sqrt := hfit.of_le (by
    have := maxRecord_half n hn
    have : n / 8 ≤ (t + 2) * (n / 8) := Nat.le_mul_of_pos_left _ (by omega)
    omega)
  obtain ⟨tape, htape, hlit, hframe⟩ := observed_install emit addr sel cmp family alu
    w p t s advice xs y output input m hsep (hfit.of_le (by omega)) hbits
  have hwriter : Fits w (base + (t + 2) * (n / 8) + 1) := hfit.of_le (by
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left (le_max_left ..) _)
  let slots := physicalSlots emit addr sel cmp family alu w p t s advice xs y
  have hlen : slots.length = t :=
    physicalSlots_length emit addr sel cmp family alu w p t s advice xs y
  rw [observed_commands_of_slots emit addr sel cmp family alu w p t s advice xs y z hz] at ha
  have run := writeTapeCode_readback w n base input slots tape.mem dst js hn
    (by simpa only [hlen] using hsep') (by simpa only [hlen] using hwriter)
    (by simpa only [hlen] using hlit)
    (fun a h => (hframe a (Or.inr (hsep'.trans h))).trans (hzero a h)) ha
  rw [hlen] at run
  obtain ⟨written, hwrite, hyes, hout⟩ := run
  obtain ⟨result, hr, hregs, hmem⟩ := StreamPipeline.exec_of_phases w n
    (commandSource r w t output) (outputWidth w) input base t m dst tape written htape hwrite
    (fun _ => hfit.of_le (Nat.add_le_add_left (le_max_right ..) _))
  refine ⟨result, hr.mono (StreamPipeline.clock_le w n t hwidth), hregs.trans hyes, fun i => ?_⟩
  have hbit : result.mem (base + i.val) = (writer w n t js i).toNat := by
    rw [hmem]
    exact hout i
  have hc : Fits w (base + StreamPipeline.bitCount w n t) :=
    hfit.of_le (Nat.add_le_add_left (le_max_right ..) _)
  obtain ⟨loaded, hload, hval, _⟩ := FinalRead.load_at w base _ result.mem i
    (hc.of_le (by omega)) (hc.of_le (by omega)) (by
      rw [hbit]
      exact hwidth.of_le ((Bool.toNat_le _).trans (Nat.le_sqrt.mpr (by omega))))
  exact ⟨hbit, loaded, hload, hval.trans hbit⟩

end Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
