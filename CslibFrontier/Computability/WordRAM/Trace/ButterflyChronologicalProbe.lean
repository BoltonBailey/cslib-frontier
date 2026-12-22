/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.EventDecode
public import CslibFrontier.Computability.WordRAM.Trace.AdviceRecords
public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Tactic.Fits

/-!
# Native formatting of the chronological memory probe

On a running step, load and store modes select different packet fields. Every
other step encodes a zero read at the reserved address. The event starts with a write flag
followed by the address and value in high-bit-first order.

## Main definitions

* `initial` places the status, packet and constants in the register bank.
* `code` computes the probe and `output` reads it from the three result registers.
* `bits` encodes a probe in the same wire order as the event.

## Main results

* `exec_from` computes the expected probe in at most ten steps and preserves memory.
* `expected_bounds` bounds the two fields, including the extra address for idle ticks.
* `format_prefix` identifies the encoded probe with the prefix of the public event.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Probe

open PublicControl

/-- Native probe address register. -/
abbrev address : Fin 12 := 9

/-- Native probe data register. -/
abbrev value : Fin 12 := 10

/-- Native probe write flag. -/
abbrev writeFlag : Fin 12 := 11

private abbrev statusReg : Fin 12 := 0
private abbrev modeReg : Fin 12 := 1
private abbrev argA : Fin 12 := 2
private abbrev argB : Fin 12 := 3
private abbrev argC : Fin 12 := 4
private abbrev span : Fin 12 := 5
private abbrev zero : Fin 12 := 6
private abbrev loadMode : Fin 12 := 7
private abbrev storeMode : Fin 12 := 8

private def readCode : Code .exact 12 :=
  ram_exact[writeFlag ← #0; address ← argB % span; value ← argC % span]

private def writeCode : Code .exact 12 :=
  ram_exact[writeFlag ← #1; address ← argA % span; value ← argB % span]

private def idle : Code .exact 12 :=
  ram_exact[writeFlag ← #0; address ← span; value ← #0]

/-- Form one probe from the preceding status and the four action words. -/
def code : Code .exact 12 :=
  .branch (.eq statusReg zero)
    (.branch (.eq modeReg loadMode) readCode (.branch (.eq modeReg storeMode) writeCode idle)) idle

/-- Initialize the immutable packet words and the simulated address bound. -/
@[expose] def initial (w status : ℕ) (packet : Packet) (mem : ℕ → ℕ) : Data 12 :=
  ⟨![status, packet.mode, packet.a, packet.b, packet.c, 2 ^ w, 0, 6, 8, 0, 0, 0], mem⟩

/-- The result registers may be arbitrary before formatting. -/
@[expose] def Ready (w status : ℕ) (packet : Packet) (x : Data 12) : Prop :=
  ∀ j : Fin 12, j.val < 9 → x.regs j = (initial w status packet x.mem).regs j

/-- Read back the native probe type from the result registers. -/
@[expose] def output (x : Data 12) : WordRAM.Probe :=
  if x.regs writeFlag = 1 then .write (x.regs address) (x.regs value)
  else .read (x.regs address) (x.regs value)

/-- Expected read, write or idle probe, using the public trace's exact word bounds. -/
def expected (w status : ℕ) (packet : Packet) : WordRAM.Probe :=
  let mode := if status = 0 then packet.mode else 0
  if mode = 6 then .read (packet.b % 2 ^ w) (packet.c % 2 ^ w)
  else if mode = 8 then .write (packet.a % 2 ^ w) (packet.b % 2 ^ w)
  else EventOutput.idleProbe w

/-- The program formats the actual probe fields within ten ticks, with the full
memory frame and a canonical Boolean tag on all inputs. -/
theorem exec_from {w m status : ℕ} (packet : Packet) (x : Data 12) (H : Ready w status packet x)
    (wide : Fits m (2 ^ w)) :
    ∃ y, ExecWithin m code x y 10 ∧ y.mem = x.mem ∧ y.regs writeFlag ≤ 1 ∧
      output y = expected w status packet := by
  unfold Ready at H
  have hp := Nat.two_pow_pos w
  have hOne := wide.of_le hp
  have hf (n : ℕ) : Fits m (n % 2 ^ w) := (Nat.mod_lt n hp).trans wide
  wram_exec (disch := first | decide | fits | omega) [code, readCode, writeCode, idle, H,
    initial, Matrix.cons_val, statusReg, modeReg, argA, argB, argC, span, zero, loadMode,
    storeMode, hf, hp, hOne, fits_zero m]
  all_goals
    wram_simp [output]
    clear H hf
    simp_all [expected, EventOutput.idleProbe]

/-- The high-bit-first probe encoding underlying the raw event field. -/
@[expose] def bits (w : ℕ) (p : WordRAM.Probe) : BitString (EventOutput.probeWidth w) :=
  WordRAM.Probe.probeBits p.isWrite (Fin.ofNat (2 ^ (w + 1)) p.address) (Fin.ofNat (2 ^ w) p.value)

private theorem encoded_prefix (w : ℕ) (tag : Bool) (a v cmd : ℕ) :
    (EventOutput.encoded w tag a v cmd).take (EventOutput.probeWidth w) =
      List.ofFn
        (WordRAM.Probe.probeBits tag (Fin.ofNat (2 ^ (w + 1)) a) (Fin.ofNat (2 ^ w) v)) := by
  rw [show (EventOutput.encoded w tag a v cmd).take (EventOutput.probeWidth w) =
      tag :: ((BitString.lowBits (w + 1) a).reverse ++ (BitString.lowBits w v).reverse) from
      List.take_left' (by simp [EventOutput.probeWidth]),
    WordRAM.Probe.probeBits, List.ofFn_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, List.ofFn_fin_append]
  rw [← EventOutput.highBits_list, ← EventOutput.highBits_list]
  simp only [Fin.val_ofNat, BitString.lowBits_mod_two_pow]

/-- The exact prefix of the chronological event is the native-format probe, in
the physical most-significant-bit-first tape order. -/
theorem format_prefix (w status : ℕ) (packet : Packet) :
    (EventOutput.format w status packet).take (EventOutput.probeWidth w) =
      List.ofFn (bits w (expected w status packet)) := by
  have hm (n v : ℕ) : Fin.ofNat (2 ^ n) (v % 2 ^ n) = Fin.ofNat (2 ^ n) v :=
    Fin.ext (by simp only [Fin.val_ofNat, Nat.mod_mod])
  dsimp only [EventOutput.format, expected]
  split_ifs <;>
    simp only [encoded_prefix, bits, WordRAM.Probe.isWrite, WordRAM.Probe.address,
      WordRAM.Probe.value, EventOutput.idleProbe, hm]

/-- The data word fits the simulated width. Only the address can reach the reserved cell. -/
theorem expected_bounds (w status : ℕ) (packet : Packet) :
    (expected w status packet).address ≤ 2 ^ w ∧ (expected w status packet).value < 2 ^ w := by
  have hp := Nat.two_pow_pos w
  dsimp only [expected]
  split_ifs <;> simp [WordRAM.Probe.address, WordRAM.Probe.value, EventOutput.idleProbe,
    hp, Nat.mod_lt _ hp, (Nat.mod_lt _ hp).le]

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Probe
