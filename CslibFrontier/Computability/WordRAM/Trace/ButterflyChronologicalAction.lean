/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyClock
public import CslibFrontier.Computability.WordRAM.RegisterBanks
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Native chronological action packets

The fixed dispatcher takes the fetched instruction fields, selected predecessor
words, and the slot's guessed bit and load word. It computes the same four
action words as the public register-trace datapath. In particular, the read
packet uses the claimed load value. Replay of the distributed literals and of
writes can validate the claim in sorted address order.

An unknown status or a terminal row with a nonempty slot gives the all-zero
rejection packet. For a running row with an empty slot, an opcode outside
the instruction table gives the fault packet.

## Main results

* `Clocked.exec_tick` computes the four packet words in registers 7 through 10.
* `Clocked.retained_inputs` preserves the header and destination for writeback.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Action

open PublicControl Circuits Circuits.Boolean BinaryChoice Jobs

private abbrev tag : Fin 23 := 0
private abbrev dest : Fin 23 := 1
private abbrev target : Fin 23 := 2
private abbrev lhs : Fin 23 := 3
private abbrev rhs : Fin 23 := 4
private abbrev chosen : Fin 23 := 5
private abbrev claim : Fin 23 := 6

/-- Native register holding the action identifier. -/
private abbrev mode : Fin 23 := 7

/-- Native register holding the first packet operand. -/
private abbrev first : Fin 23 := 8

/-- Native register holding the second packet operand. -/
private abbrev second : Fin 23 := 9

/-- Native register holding the third packet operand. -/
private abbrev third : Fin 23 := 10

private abbrev zero : Fin 23 := 11
private abbrev one : Fin 23 := 12
private abbrev readTag : Fin 23 := 13
private abbrev writeTag : Fin 23 := 14
private abbrev jumpTag : Fin 23 := 15
private abbrev eqTag : Fin 23 := 16
private abbrev ltTag : Fin 23 := 17
private abbrev haltTag : Fin 23 := 18
private abbrev randTag : Fin 23 := 19
private abbrev beginTag : Fin 23 := 20
private abbrev bitTag : Fin 23 := 21
private abbrev endTag : Fin 23 := 22

private def emit (m : ℕ) (a b c : Fin 23) : Code .exact 23 :=
  .seq (.op (.const mode m))
    (.seq (.op (.copy first a)) (.seq (.op (.copy second b)) (.op (.copy third c))))

private def nullary (m : ℕ) : Code .exact 23 := emit m zero zero zero

private def selectCommand : Code .exact 23 :=
  .branch (.eq tag beginTag) (nullary 9) <|
  .branch (.eq tag bitTag)
    (.branch (.eq lhs zero) (nullary 10)
      (.branch (.eq lhs one) (nullary 11) (nullary 0))) <|
  .branch (.eq tag endTag) (nullary 12) (nullary 2)

private def selectControl : Code .exact 23 :=
  .branch (.eq tag jumpTag) (emit 5 dest zero zero) <|
  .branch (.eq tag eqTag)
    (.branch (.eq lhs rhs) (emit 5 target zero zero) (nullary 3)) <|
  .branch (.eq tag ltTag)
    (.branch (.lt lhs rhs) (emit 5 target zero zero) (nullary 3)) <|
  .branch (.eq tag haltTag) (emit 4 lhs zero zero) <|
  .branch (.eq tag randTag)
    (.branch (.eq rhs one) (emit 7 dest chosen zero) (nullary 0)) selectCommand

private def selectAction : Code .exact 23 :=
  .branch (.eq tag zero) (nullary 2) <|
  .branch (.lt tag readTag) (nullary 1) <|
  .branch (.eq tag readTag) (emit 6 dest rhs claim) <|
  .branch (.eq tag writeTag) (emit 8 lhs rhs zero) selectControl

private def checkBit : Code .exact 23 :=
  .branch (.eq tag randTag) selectAction
    (.branch (.eq chosen zero) selectAction (nullary 0))

/-- Dispatch all exact native instructions and the three job operations, with canonical
rejection for a slot word or bit on an instruction that does not consume it. -/
private def code : Code .exact 23 :=
  .branch (.eq tag readTag) checkBit (.branch (.eq claim zero) checkBit (nullary 0))

/-- The dispatch arguments, code constants, and clean scratch. -/
@[expose] def initial (f : Uniform.Record) (left right : ℕ) (bit : Bool) (value : ℕ)
    (mem : ℕ → ℕ) : Data 23 :=
  ⟨![f.opcode, f.first, f.third, left, right, bit.toNat, value, 0, 0, 0, 0,
    0, 1, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], mem⟩

/-- The action packet read from the four native result registers. -/
private def output (x : Data 23) : Packet :=
  ⟨x.regs mode, x.regs first, x.regs second, x.regs third⟩

/-- The native dispatcher agrees with the public packet, including malformed slots,
both branch directions, memory actions and job commands. It uses no memory. -/
private theorem exec_from {m : ℕ} (f : Uniform.Record) (left right : ℕ) (bit : Bool) (value : ℕ)
    (mem : ℕ → ℕ) (wide : Fits m 12) :
    ∃ y, ExecWithin m code (initial f left right bit value mem) y 35 ∧ y.mem = mem ∧
      output y = PublicControl.packet f left right bit value := by
  have hf (j : ℕ) (hj : j ≤ 12) : Fits m j := wide.of_le hj
  wram_exec (disch := first | decide | fits | omega) [code, checkBit, selectAction,
    selectControl, selectCommand, emit, nullary, initial, Matrix.cons_val, hf, tag, dest,
    target, lhs, rhs, chosen, claim, zero, one, readTag, writeTag, jumpTag, eqTag, ltTag,
    haltTag, randTag, beginTag, bitTag, endTag]
  all_goals
    wram_simp [output]
    clear hf
    refine ⟨rfl, ?_⟩
    simp_all [PublicControl.packet, PublicControl.dispatch, Bool.toNat_eq_zero]

/-- Prefix truncation of all fetched operands to their physical instruction bus width. -/
@[expose] def boundedFields (w : ℕ) (f : Uniform.Record) : Uniform.Record :=
  ⟨f.opcode, f.first % 2 ^ w, f.second % 2 ^ w, f.third % 2 ^ w⟩

/-- Each physical operand fits its bus, including at zero width. -/
theorem boundedFields_fits (w : ℕ) (f : Uniform.Record) :
    let g := boundedFields w f
    Fits w g.first ∧ Fits w g.second ∧ Fits w g.third := by
  have pos := Nat.two_pow_pos w
  exact ⟨Nat.mod_lt _ pos, Nat.mod_lt _ pos, Nat.mod_lt _ pos⟩

/-- The instruction decoder already truncates each fetched operand. -/
theorem decoded_bounded (w : ℕ) (f : Uniform.Record) :
    decoded w f = decoded w (boundedFields w f) := by
  simp only [decoded_eq, boundedFields, word, Fin.ofNat, Nat.mod_mod]

/-- The public packet decoder selects words from the same truncated predecessor bank
read by the native dispatcher, including at malformed predecessor rows. -/
private theorem signal_action (control : Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w : ℕ) (p : List (Jobs.Instruction .exact r)) (s : Registers r)
    (x : BinaryChoice.Slot w) :
    let f := boundedFields w (fields p[s.pc]?)
    let predecessor : Registers r := ⟨s.pc, fun i => s.regs i % 2 ^ w⟩
    (RowAdjacency.signals control alu w p s x).action =
      packet f (register predecessor f.first) (register predecessor f.second) x.1 x.2.val := by
  intro f predecessor
  obtain ⟨hfitA, hfitB, hfitC⟩ := boundedFields_fits w (fields p[s.pc]?)
  have words : regWords (stateBus w s) = predecessor.regs := stateBus_value w s
  have hd : decoded w (fields p[s.pc]?) = decoded w f := decoded_bounded w _
  simp only [RowAdjacency.signals, RowAdjacency.tap, eval_joint, Fin.append_left]
  rw [hd, control.correct, PublicControl.run_fields s.pc (stateBus w s) f
    (fields_opcode_lt _) x.1 x.2 hfitA hfitB hfitC]
  rw [words]

/-- At a running predecessor, the action calculation uses the actual decoded
chronological bit and load claim. The claim needs no local copy of the advice. -/
private theorem exec_tick {m r k w : ℕ} (control : Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r)) (before now : BitString (Clock.tickWidth r k w))
    (hRun : (Clock.rowPart before .status).val = 0) (mem : ℕ → ℕ) (wide : Fits m 12) :
    let y := Clock.rowPart before
    let s : Registers r := ⟨(y .value).val, fun i => (y (.reg i)).val % 2 ^ w⟩
    let f := boundedFields w (fields p[s.pc]?)
    let x := Clock.slotPart now
    ∃ z, ExecWithin m code (initial f (register s f.first)
      (register s f.second) x.1 x.2.val mem) z 35 ∧
      z.mem = mem ∧
      output z = (RowAdjacency.clockSignals control alu w p (RowAdjacency.readRow y) x).action := by
  intro y s f x
  let full : Registers r := ⟨(y .value).val, fun i => (y (.reg i)).val⟩
  have hs : RowAdjacency.readRow y = some (.next full) := by
    simp only [RowAdjacency.readRow, RowAdjacency.candidate, y, hRun, full]
  obtain ⟨z, hz, hm, ho⟩ := exec_from f (register s f.first) (register s f.second) x.1 x.2.val
    mem wide
  refine ⟨z, hz, hm, ?_⟩
  rw [hs, RowAdjacency.clockSignals]
  exact ho.trans (signal_action control alu w p full x).symm

namespace Clocked

private abbrev route : Fin 23 → Fin 26 := Fin.castAdd 3
/-- Register holding the predecessor status. -/
abbrev status : Fin 26 := 23

/-- Register holding the predecessor value or PC. -/
abbrev returned : Fin 26 := 24

/-- Register holding the decoded destination of the instruction. -/
abbrev destination : Fin 26 := 1

private abbrev two : Fin 26 := 25

private def paddingCode (m : ℕ) (a : Fin 26) : Code .exact 26 :=
  .seq (.op (.const (route mode) m)) <|
  .seq (.op (.copy (route first) a)) <|
  .seq (.op (.const (route second) 0)) (.op (.const (route third) 0))

private def idle : Code .exact 26 := paddingCode 0 (route zero)

private def terminal : Code .exact 26 :=
  .branch (.eq (route chosen) (route zero))
    (.branch (.eq (route claim) (route zero))
      (.branch (.eq status (route one))
        (paddingCode 4 returned)
        (.branch (.eq status two) (paddingCode 2 (route zero)) idle))
      idle)
    idle

/-- Dispatch a running instruction or the terminal/rejected predecessor padding. -/
def code : Code .exact 26 :=
  .branch (.eq status (route zero)) (Action.code.rename route) terminal

/-- Live predecessor status and return value beside the decoded action inputs. -/
@[expose] def initial (state result : ℕ) (f : Uniform.Record) (left right : ℕ) (bit : Bool)
    (value : ℕ) (mem : ℕ → ℕ) : Data 26 :=
  (Action.initial f left right bit value mem).banks ![state, result, 2]

/-- The complete action packet at either a running or terminal tick. -/
@[expose] def output (x : Data 26) : Packet :=
  ⟨x.regs 7, x.regs 8, x.regs 9, x.regs 10⟩

/-- Dispatch output preserves the predecessor header and decoded destination registers. -/
theorem retained_inputs {m T state result left right value : ℕ} {f : Uniform.Record} {bit : Bool}
    {mem : ℕ → ℕ} {y : Data 26}
    (hy : ExecWithin m code (initial state result f left right bit value mem) y T) :
    y.regs status = state ∧ y.regs returned = result ∧ y.regs destination = f.first :=
  ⟨(hy.regs_eq (by decide)).trans rfl, (hy.regs_eq (by decide)).trans rfl,
    (hy.regs_eq (by decide)).trans rfl⟩

private def padding (state result : ℕ) (bit : Bool) (value : ℕ) : Packet :=
  if bit = false ∧ value = 0 then
    if state = 1 then ⟨4, result, 0, 0⟩ else if state = 2 then ⟨2, 0, 0, 0⟩ else ⟨0, 0, 0, 0⟩
  else ⟨0, 0, 0, 0⟩

-- A halted row repeats its result only with an empty slot. An unknown status is invalid.
example : padding 1 7 false 0 = ⟨4, 7, 0, 0⟩ ∧ padding 1 7 false 1 = ⟨0, 0, 0, 0⟩ ∧
    padding 3 7 false 0 = ⟨0, 0, 0, 0⟩ := ⟨rfl, rfl, rfl⟩

private theorem terminal_exec {m state result left right value : ℕ} {f : Uniform.Record}
    {bit : Bool} (mem : ℕ → ℕ) (wide : Fits m 12) :
    ∃ y, ExecWithin m terminal (initial state result f left right bit value mem) y 15 ∧
      y.mem = mem ∧ output y = padding state result bit value := by
  let x := initial state result f left right bit value mem
  have rState : x.regs status = state := rfl
  have rRet : x.regs returned = result := rfl
  have rTwo : x.regs two = 2 := rfl
  have rZero : x.regs (route zero) = 0 := rfl
  have rOne : x.regs (route one) = 1 := rfl
  have rBit : x.regs (route chosen) = bit.toNat := rfl
  have rValue : x.regs (route claim) = value := rfl
  have hfits (n : ℕ) (hn : n ≤ 12) : Fits m n := wide.of_le hn
  change ∃ y, ExecWithin m terminal x y 15 ∧ y.mem = mem ∧ output y = padding state result bit value
  wram_exec [terminal, idle, paddingCode, rState, rRet, rTwo, rZero, rOne, rBit, rValue, hfits]
  all_goals
    wram_simp [output]
    simp_all [padding, Bool.toNat_eq_zero, show x.mem = mem from rfl]

private theorem padding_eq_clock {r k w : ℕ} (control : Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r)) (row : PublicWiring.Row r k) (x : BinaryChoice.Slot w)
    (hs : (row .status).val ≠ 0) :
    padding (row .status).val (row .value).val x.1 x.2.val =
      (RowAdjacency.clockSignals control alu w p (RowAdjacency.readRow row) x).action := by
  have hx : x = (false, 0) ↔ x.1 = false ∧ x.2.val = 0 := by
    cases x with | mk b q => simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_zero]
  match h : (row .status).val with
  | 0 => exact (hs h).elim
  | 1 | 2 =>
    simp only [RowAdjacency.readRow, h, RowAdjacency.clockSignals, hx, padding, ↓reduceIte]
    split <;> rfl
  | _ + 3 =>
    simp only [RowAdjacency.readRow, h, RowAdjacency.clockSignals, padding,
      show ∀ n, n + 3 ≠ 1 by omega, show ∀ n, n + 3 ≠ 2 by omega, ↓reduceIte, ite_self]

/-- Select the action in the complete chronological clock, including canonical
terminal padding. Unknown statuses and nonempty terminal slots give the
all-zero rejection packet. -/
theorem exec_tick {m r k w : ℕ} (control : Family) (alu : ExactArithmetic.Family)
    (p : List (Jobs.Instruction .exact r)) (before now : BitString (Clock.tickWidth r k w))
    (mem : ℕ → ℕ) (wide : Fits m 12) :
    let row := Clock.rowPart before
    let s : Registers r := ⟨(row .value).val, fun i => (row (.reg i)).val % 2 ^ w⟩
    let f := boundedFields w (fields p[s.pc]?)
    let slot := Clock.slotPart now
    ∃ y, ExecWithin m code
        (initial (row .status).val (row .value).val f
          (register s f.first) (register s f.second) slot.1 slot.2.val mem) y 36 ∧
      y.mem = mem ∧
      output y =
        (RowAdjacency.clockSignals control alu w p (RowAdjacency.readRow row) slot).action := by
  intro row s f slot
  let x := initial (row .status).val (row .value).val f
    (register s f.first) (register s f.second) slot.1 slot.2.val mem
  change ∃ y, ExecWithin m code x y 36 ∧ y.mem = mem ∧ _
  have hStatus : x.regs status = (row .status).val := rfl
  have hZero : x.regs (route zero) = 0 := rfl
  by_cases h : (row .status).val = 0
  · obtain ⟨y, run, ham, hav⟩ := Action.exec_tick control alu p before now h mem wide
    let regs := ![(row .status).val, (row .value).val, 2]
    refine ⟨y.banks regs, ExecWithin.branch_pos
      (by simpa only [Cond.Holds, hStatus, hZero] using h) (run.banks_left regs), ham, ?_⟩
    change Action.output ((y.banks regs).comap route) = _
    simpa only [Action.output, Data.comap_regs, Data.banks, route, Fin.addCases_left] using hav
  · obtain ⟨y, hy, hm, hv⟩ := terminal_exec (state := (row .status).val)
      (result := (row .value).val) (f := f) (left := register s f.first)
      (right := register s f.second) (bit := slot.1) (value := slot.2.val) mem wide
    change ExecWithin m terminal x y 15 at hy
    exact ⟨y, (ExecWithin.branch_neg (by simpa only [Cond.Holds, hStatus, hZero] using h) hy).mono
      (by decide), hm, hv.trans (padding_eq_clock control alu p row slot h)⟩

end Clocked

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Action
