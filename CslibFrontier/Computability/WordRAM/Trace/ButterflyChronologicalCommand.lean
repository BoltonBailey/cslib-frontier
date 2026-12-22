/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.EventOutput
public import CslibFrontier.Computability.WordRAM.PackedFieldScan
public import CslibFrontier.Computability.WordRAM.RegisterBanks
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Native replay of the chronological job command

The native program reads the three command bits in a physical terminal word and
compares the exact encoding with the expected job command selected by the
predecessor status and action mode. Rejected, stopped and ordinary arithmetic
states have the canonical empty command. The two banks share memory. Only the
computed values need to fit, so three host bits suffice for the result even though
the initial registers hold comparison constants up to thirteen.

## Main definitions

* `initial` puts the field address, predecessor status and action mode in the scan bank
  and its companion bank.
* `code` reads the field and writes the comparison result to `verdict`.

## Main results

* `exec` checks the three command cells against the suffix of the formatted event.
  It assumes a binary image only at those cells and preserves all memory.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Command

private abbrev reader : Fin 8 → Fin 16 := Fin.castAdd 8
private abbrev statusRegister : Fin 16 := 8
private abbrev modeRegister : Fin 16 := 9
private abbrev zero : Fin 16 := 10
private abbrev eight : Fin 16 := 11
private abbrev nine : Fin 16 := 12
private abbrev thirteen : Fin 16 := 13
private abbrev required : Fin 16 := 14

/-- The command comparison verdict. -/
abbrev verdict : Fin 16 := 15

private def resolve : Code .exact 16 :=
  .branch (.eq statusRegister zero)
    (.branch (.lt modeRegister nine) (.op (.const required 0)) <|
      .branch (.lt modeRegister thirteen) (.op (.exactBin .sub required modeRegister eight))
        (.op (.const required 0)))
    (.op (.const required 0))

private def compare : Code .exact 16 :=
  .branch (.eq required (reader PackedFieldScan.value))
    (.op (.const verdict 1)) (.op (.const verdict 0))

/-- Fetch and check the actual three command bits. -/
def code : Code .exact 16 := .seq (PackedFieldScan.code.rename reader) (.seq resolve compare)

/-- The terminal word gives the field address, and the evaluated datapath gives
the predecessor status and action tag. -/
@[expose] def initial (atCommand status mode : ℕ) (mem : ℕ → ℕ) : Data 16 :=
  (PackedFieldScan.initial atCommand 3 mem).banks (s := 8) ![status, mode, 0, 8, 9, 13, 0, 0]

private def expected (status mode : ℕ) : ℕ :=
  if status = 0 ∧ 9 ≤ mode ∧ mode ≤ 12 then mode - 8 else 0

private theorem resolve_exec {m status mode : ℕ} (x : Data 16)
    (hst : x.regs statusRegister = status) (hmode : x.regs modeRegister = mode)
    (hz : x.regs zero = 0) (h8 : x.regs eight = 8) (h9 : x.regs nine = 9)
    (h13 : x.regs thirteen = 13) (wide : Fits m 4) :
    ExecWithin m resolve x (x.set required (expected status mode)) 10 := by
  wram_exec (disch := first | decide | omega | apply wide.of_le; omega)
    [resolve, hst, hmode, hz, h8, h9, h13, fits_zero m] <;>
    unfold expected <;> split <;> first | rfl | omega

/-- On the actual binary event cells, this fixed code checks the exact three-bit
suffix within 48 ticks and preserves all memory. -/
private theorem exec_field {m w : ℕ} (atCommand status : ℕ) (packet : PublicControl.Packet)
    (mem : ℕ → ℕ) (command : BitString 3)
    (wide : Fits m 4) (room : Fits m (atCommand + 3))
    (image : ∀ i : Fin 3, mem (atCommand + i.val) = (command i).toNat) :
    ∃ y, ExecWithin m code (initial atCommand status packet.mode mem) y 48 ∧ y.mem = mem ∧
      y.regs verdict ≤ 1 ∧ (y.regs verdict = 1 ↔
        List.ofFn command =
          (EventOutput.format w status packet).drop (EventOutput.probeWidth w)) := by
  let args : Fin 8 → ℕ := ![status, packet.mode, 0, 8, 9, 13, 0, 0]
  obtain ⟨a, runA, hma, hva, _⟩ := PackedFieldScan.exec_encoded atCommand mem command room
    (wide.lt_of_pow_le (k := 2) (by decide)) image
  let b := a.banks args
  have runB : ExecWithin m (PackedFieldScan.code.rename reader)
      (initial atCommand status packet.mode mem) b 35 := runA.banks_left args
  have hValue : b.regs (reader PackedFieldScan.value) = (BitString.equivFin 3 command).val :=
    hva
  let c := b.set required (expected status packet.mode)
  have runC : ExecWithin m resolve b c 10 :=
    resolve_exec b rfl rfl rfl rfl rfl rfl wide
  have hReq : c.regs required = expected status packet.mode := by wram_simp [c]
  have hGot : c.regs (reader PackedFieldScan.value) = (BitString.equivFin 3 command).val := by
    wram_simp [c, hValue]
  let good := decide (expected status packet.mode = (BitString.equivFin 3 command).val)
  let y := c.set verdict good.toNat
  have hOne := wide.of_le (by decide : 1 ≤ 4)
  have runY : ExecWithin m compare c y 3 := by
    wram_exec [compare, hReq, hGot, hOne, fits_zero m] <;>
      wram_simp [y, good, hc, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false]
  refine ⟨y, runB.seq (runC.seq runY), hma, ?_, ?_⟩
  · change good.toNat ≤ 1
    exact Bool.toNat_le _
  · have hExpected : expected status packet.mode < 2 ^ 3 := by unfold expected; split <;> omega
    change good.toNat = 1 ↔ _
    rw [EventOutput.format_drop_probe, ← show expected status packet.mode =
      (if status = 0 ∧ 9 ≤ packet.mode ∧ packet.mode ≤ 12 then packet.mode - 8 else 0) from rfl]
    let ref : Fin (2 ^ 3) := ⟨expected status packet.mode, hExpected⟩
    rw [show expected status packet.mode = ref.val from rfl,
      BitString.lowBits_eq_ofFn_equivFin_symm, List.ofFn_inj]
    simp only [good, Bool.toNat_eq_one, decide_eq_true_eq, Equiv.eq_symm_apply, Fin.ext_iff]
    exact eq_comm

/-- Given the three command cells of an event, decide exactly the suffix condition.
The probe prefix and all other memory cells are unrestricted. -/
theorem exec {m w : ℕ} (atCommand status : ℕ) (packet : PublicControl.Packet)
    (mem : ℕ → ℕ) (event : BitString (EventOutput.outputWidth w))
    (wide : Fits m 4) (room : Fits m (atCommand + 3))
    (image : ∀ i : Fin 3, mem (atCommand + i.val) =
      (event (Fin.natAdd (EventOutput.probeWidth w) i)).toNat) :
    ∃ y, ExecWithin m code (initial atCommand status packet.mode mem) y 48 ∧ y.mem = mem ∧
      y.regs verdict ≤ 1 ∧ (y.regs verdict = 1 ↔
        (List.ofFn event).drop (EventOutput.probeWidth w) =
          (EventOutput.format w status packet).drop (EventOutput.probeWidth w)) := by
  let command := event ∘ Fin.natAdd (EventOutput.probeWidth w)
  have split : Fin.append (event ∘ Fin.castAdd 3) command = event := Fin.append_castAdd_natAdd
  have suffix : (List.ofFn event).drop (EventOutput.probeWidth w) = List.ofFn command := by
    conv_lhs => rw [← split, List.ofFn_fin_append]
    exact List.drop_left' (by simp)
  rw [suffix]
  exact exec_field atCommand status packet mem command wide room image

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Command
