/-
Copyright (c) 2026 Samuel Schlesinger, Stefan Langerman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Stefan Langerman
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.FunctionTime.WordRAM
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.WordRAM
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Simulation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.WordRAM.Copy
import CslibFrontier.Computability.WordRAM.Function
import CslibFrontier.Computability.WordRAM.OfTuring
import CslibFrontier.Computability.WordRAM.OfTuring.ListOutput
meta import CslibFrontier.Computability.WordRAM.OfTuring.ListOutput
import CslibFrontier.Computability.WordRAM.PointerMachine.Input
import CslibFrontier.Computability.WordRAM.PointerMachine.Simulation
import CslibFrontier.Computability.WordRAM.RAMInput
import CslibFrontier.Computability.WordRAM.Turing.ListOutput
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

set_option linter.hashCommand false
set_option linter.privateModule false
/-! ## WordRAMListOutput -/

section WordRAMListOutputSection

/-!
# Word-RAM list outputs and their Turing-machine simulation

The length-prefixed output convention and halt parking on concrete programs, then two list-valued
programs transferred to Turing-machine polynomial time. The one-instruction program returning
address `0` outputs its input array, through the headline theorem. A copying program writes the
input to a fresh block after it, with its length in front, and returns that block's address,
through an explicit width schedule.
-/

namespace CslibFrontierTests.WordRAMListOutput

open Cslib.WordRAM Turing.MultiTapeTM

/-! ## The convention -/

/-- The array at address `0` of a memory `[3, 7, 9, 0, …]`: three words, the last one never
written. -/
example : outputList (fun a => [3, 7, 9].getD a 0) 0 = [7, 9, 0] := by decide

/-- The initial memory holds the input as the array at address `0`. -/
example : outputList (Data.init [5, 7] : Data 1).mem 0 = [5, 7] := outputList_init _

/-- Parking: each `halt i` jumps to a self-loop at `p.length + i`; the halt of register `1` is
parked at label `2 + 1`. -/
example : Program.parkHalts ([.op (.const 0 3), .halt 1] : Program .standard 2) =
    [.op (.const 0 3), .jump 3, .jump 2, .jump 3] := rfl

/-! ## The identity: return address `0` -/

/-- Return address `0`, where the input array is stored. -/
def idProgram : Program .standard 1 := [.halt 0]

theorem idProgram_executesList (w : ℕ) (l : List ℕ) (hl : Fits w l.length) :
    ExecutesList w idProgram (.init l) l 1 :=
  ⟨_, 0, 0, .refl _, rfl, outputList_init l, by simpa using hl, rfl⟩

/-- An empty output needs only its header, so it is valid even at width zero. -/
example : ExecutesList 0 idProgram (.init []) [] 1 :=
  idProgram_executesList 0 [] (fits_zero 0)

/-- A one-word output may occupy the final valid cell of a one-bit address space. -/
example : ExecutesList 1 idProgram (.init [0]) [0] 1 :=
  idProgram_executesList 1 [0] (by decide)

/-- Return the final valid address, whose header would put the output cell out of range. -/
def boundaryProgram : Program .standard 1 := [.op (.const 0 1), .halt 0]

theorem boundaryProgram_executes : Executes 1 boundaryProgram (.init [1]) 1 2 := by
  let t : State 1 := ⟨1, (Data.init [1]).set 0 1⟩
  refine ⟨t, 1, .single ?_, ?_, rfl⟩
  · apply step_op rfl
    exact Data.put_of_fits (by decide)
  · exact step_halt (i := (0 : Fin 1)) rfl

/-- Although the total memory function supplies a zero beyond the address space, it cannot be
returned as a native output cell. The initialized input itself fits. -/
example (n : ℕ) : ¬ExecutesList 1 boundaryProgram (.init [1]) [0] n := by
  rintro ⟨t, m, v, hr, hh, _, hfit, hn⟩
  have hv := (Executes.unique (⟨t, m, hr, hh, hn⟩ :
    Executes 1 boundaryProgram (.init [1]) v n) boundaryProgram_executes).1
  simp [hv, Fits] at hfit

example : InputFits 1 [1] := by decide

/-- A parked run of the identity reaches the self-loop and keeps the input array. -/
example (w : ℕ) (l : List ℕ) (hl : Fits w l.length) :
    ∃ (i : Fin 1) (x : Data 1), Runs w idProgram.parkHalts (.init l) ⟨1 + i, x⟩ 5 ∧
      outputList x.mem (x.regs i) = l :=
  (idProgram_executesList w l hl).runs_parkHalts (by lia)

/-- The identity on framed lists of binary words is polynomial-time, through the headline
theorem. -/
example : Turing.MultiTapeTM.ComputableInPolyTime (fun l : List ℕ => l) (encList encNat)
    (encList encNat) :=
  UniformComputableListInPolyTime.turingComputableInPolyTime checkedOp_polyTime
    (size := List.length)
    ⟨fun _ => 1, .const 1, 1, one_pos, 1, idProgram,
      (fun l w _ hi => ⟨1, idProgram_executesList w l hi.1, le_rfl⟩),
      inputAdmissible_of_widthIndependent id (fun l => logWidth 1 l.length)⟩
    (PolyBounded.self.mono fun l => length_le_length_encList encNat l) (.id' (encIn := _))
    (PolyBounded.self.mono fun l => length_le_length_encList encNat l)

/-- A width-dependent encoding whose sole word never fits cannot certify list computation. -/
example : ¬UniformComputableListInPolyTime .standard (fun _ : Unit => [])
    (fun w _ => [2 ^ w]) (fun _ => 0) := by
  rintro ⟨_, _, _, _, _, _, _, hadmit⟩
  obtain ⟨w, _, hfit⟩ := hadmit ()
  have hword := hfit.2 (2 ^ w) (by simp)
  exact (Nat.lt_irrefl (2 ^ w)) hword

/-! ## Copying to a fresh block -/

section Copy

open ArrayCopy

/-- Copy the input array `1, …, n` to `n + 2, …, 2n + 1`, store `n` at `n + 1`, and leave the
address `n + 1` in register `addr`. -/
def copyCode : Code .standard 7 :=
  .seq ram[ addr ← #0; len ← *addr; src ← #1; one ← #1; dst ← src + len; dst ← dst + one ]
    (.seq ArrayCopy.program ram[ addr ← src + len; *addr ← len ])

/-- The copying program returns the address of the copy. -/
def copyProgram : Program .standard 7 := copyCode.program addr

/-- The copy of the input is the array at the returned address, within `7 n + 12` instructions,
whenever `2 n + 2` fits a word. -/
theorem copyCode_exec {w : ℕ} (l : List ℕ) (hw : 2 * l.length + 2 < 2 ^ w) :
    ∃ y, ExecWithin w copyCode (Data.init l) y (7 * l.length + 12) ∧
      outputList y.mem (y.regs addr) = l ∧ Fits w (y.regs addr + l.length) := by
  let x : Data 7 := Data.init l
  have h1 : Fits w 1 := fits_iff.mpr (by omega)
  have hn1 : Fits w (1 + l.length) := fits_iff.mpr (by omega)
  have hn2 : Fits w (1 + l.length + 1) := fits_iff.mpr (by omega)
  have hnn : Fits w (1 + l.length + 1 + l.length) := fits_iff.mpr (by omega)
  let u := (((((x.set addr 0).set len l.length).set src 1).set one 1).set dst
    (1 + l.length)).set dst (1 + l.length + 1)
  have hi : ExecWithin w
      (ram[ addr ← #0; len ← *addr; src ← #1; one ← #1; dst ← src + len; dst ← dst + one ])
      x u 6 := by
    ram_eval [u, x, Data.init_mem_zero, h1, hn1, hn2]
  have hus : u.regs src = 1 := by simp +decide [u]
  have hud : u.regs dst = 1 + l.length + 1 := by simp +decide [u]
  have hul : u.regs len = l.length := by simp +decide [u]
  have hum : u.mem = x.mem := by simp [u]
  obtain ⟨y, hy, hym, hys, -, hyl⟩ := ArrayCopy.exec u h1 (by rw [hus, hul]; exact hn1)
    (by rw [hud, hul]; exact hnn) (by rw [hus, hul, hud]; omega)
  let z := (y.set addr (1 + l.length)).write (1 + l.length) l.length
  have ht : ExecWithin w ram[ addr ← src + len; *addr ← len ] y z 2 := by
    ram_eval [z, hys, hyl, hus, hul, hn1]
  refine ⟨z, (hi.seq (hy.seq ht)).mono (by rw [hul]; omega), ?_⟩
  have hza : z.regs addr = 1 + l.length := by simp [z]
  rw [hza]
  refine ⟨?_, fits_iff.mpr (by lia)⟩
  rw [outputList_eq_iff]
  refine ⟨by simp [z], fun i => ?_⟩
  have hi' : i.val < l.length := i.isLt
  change z.mem (1 + l.length + 1 + i.val) = l[i.val]
  simp only [z, Data.write_mem, Data.set_mem, Function.update_of_ne
    (show 1 + l.length + 1 + i.val ≠ 1 + l.length by omega), hym, hus, hud, hul]
  rw [ArrayCopy.copyPrefix_read hi', hum]
  change (Data.init l : Data 7).mem (1 + i.val) = l[i.val]
  rw [Nat.add_comm, Data.init_mem_succ]
  simp [List.getD_eq_getElem?_getD, hi']

/-- The copying program computes the identity on word lists, within `7 n + 13` instructions at
every width where `2 n + 2` fits. -/
theorem copyProgram_computesListInTime :
    copyProgram.ComputesListInTime (fun _ l => l) (fun l _ => 7 * l.length + 13)
      (fun l w => 2 * l.length + 2 < 2 ^ w) id :=
  copyCode.computesListInTime_program addr fun l _ hw _ => copyCode_exec l hw

/-- The copying program transfers to a polynomial-time Turing machine at the width schedule
`|encList encNat l| + 2`, which admits every input. -/
example : Turing.MultiTapeTM.ComputableInPolyTime (fun l : List ℕ => l) (encList encNat)
    (encList encNat) :=
  copyProgram_computesListInTime.turingComputableInPolyTime_of_width checkedOp_polyTime
    (width := fun l => (encList encNat l).length + 2)
    (Turing.MultiTapeTM.ComputableInPolyTime.unary_add'
      (Turing.MultiTapeTM.ComputableInPolyTime.encoding_length _) (.const 2))
    (fun l => by
      have h1 := length_le_length_encList encNat l
      have h2 := Nat.lt_two_pow_self (n := (encList encNat l).length)
      rw [Nat.pow_add]
      omega)
    (fun l => (inputFits_of_length_encList_le le_rfl).mono (by omega)) (.id' (encIn := _))
    (((PolyBounded.const 7).mul
      (PolyBounded.self.mono fun l => length_le_length_encList encNat l)).add (.const 13))
    (PolyBounded.self.mono fun l => length_le_length_encList encNat l)

end Copy

end CslibFrontierTests.WordRAMListOutput

end WordRAMListOutputSection

/-! ## WordRAMOfTuring -/

section WordRAMOfTuringSection

/-!
# Turing machine ⇒ word-RAM simulation clients

A one-tape machine writes its input, with every bit flipped, leftward from the origin of its work
tape, so it crosses into the negative half-tape; at the end of the input it turns around and emits
the work tape back to the origin and one cell past it, so it crosses back. Its output is the input
flipped and reversed. The compiled simulator is run concretely, by kernel evaluation, and returns
that output read as a binary number within the instruction bound `simTime`. A two-tape machine
copies its input rightward on one tape and leftward on the other, then reads both tapes back
together, so each step dispatches on both work symbols. The headline
theorem applies to the machine on every input it finishes, and the polynomial-time form applies to
the identity on binary numbers.
-/

namespace CslibFrontierTests.WordRAMOfTuring

open Cslib Cslib.WordRAM Cslib.WordRAM.OfTuring Turing

/-! ## The output convention -/

example : BitString.lsbValue [true, false, true] = 5 := by decide
example : BitString.lsbValue [] = 0 := rfl
example : BitString.lsbValue (Nat.bits 6) = 6 := BitString.lsbValue_bits 6

/-! ## A concrete machine -/

/-- In state `0`, write the flipped input bit, move the work head left and the input head right;
at the end of the input, turn the work head around and go to state `1`. In state `1`, emit the work
symbol and move right; halt at a blank. -/
def revFlip (q : Fin 2) (a : Option Bool) (s : Fin 1 → Option Bool) : Action 1 Bool (Fin 2) :=
  if q = 0 then
    match a with
    | some b => ⟨1, fun _ => (some (some !b), -1), none, some 0⟩
    | none => ⟨0, fun _ => (none, 1), none, some 1⟩
  else
    match s 0 with
    | some c => ⟨0, fun _ => (none, 1), some c, some 1⟩
    | none => ⟨0, fun _ => (none, 0), none, none⟩

/-- The machine with transition function `revFlip`, starting in state `0`. -/
noncomputable def revFlipTM : MultiTapeTM 1 Bool (Fin 2) := .ofTr 0 revFlip

/-- The simulator of `revFlip`, with the states numbered by themselves. -/
def revFlipProgram : Program .additive (regs 1) := simProgram revFlip 0 (Equiv.refl _)

/-- On `[true, false, false]` the machine outputs `[true, true, false]`, read as `3`; the run of
`8` machine steps takes `196` instructions. -/
theorem revFlipProgram_run :
    run 16 revFlipProgram 1000 (State.init [1, 0, 0]) = some (3, 196) := by
  decide +kernel

example : Executes 16 revFlipProgram (State.init ([true, false, false].map Bool.toNat)) 3 196 :=
  .of_run revFlipProgram_run

/-- The instruction count is within the bound for a run of `8` steps. -/
example : 196 ≤ simTime 1 2 8 := by decide

/-- On the empty input the machine halts after `2` steps with empty output. -/
example : run 16 revFlipProgram 1000 (State.init []) = some (0, 49) := by decide +kernel

/-- On `[false, true, true, false, true]` the output is `[false, true, false, false, true]`,
read as `18`. -/
example : run 16 revFlipProgram 1000 (State.init [0, 1, 1, 0, 1]) = some (18, 292) := by
  decide +kernel

/-! ## Two work tapes -/

/-- In state `0`, copy the input bit rightward on tape `0` and leftward on tape `1`; at the end of
the input, turn both heads around. In state `1`, emit the conjunction of the two work symbols, which
agree, and move the heads apart again; halt when either reads a blank. The output is the input
reversed. -/
def mirror (q : Fin 2) (a : Option Bool) (s : Fin 2 → Option Bool) : Action 2 Bool (Fin 2) :=
  if q = 0 then
    match a with
    | some b => ⟨1, ![(some (some b), 1), (some (some b), -1)], none, some 0⟩
    | none => ⟨0, ![(none, -1), (none, 1)], none, some 1⟩
  else
    match s 0, s 1 with
    | some x, some y => ⟨0, ![(none, -1), (none, 1)], some (x && y), some 1⟩
    | _, _ => ⟨0, ![(none, 0), (none, 0)], none, none⟩

/-- The simulator of `mirror`. -/
def mirrorProgram : Program .additive (regs 2) := simProgram mirror 0 (Equiv.refl _)

/-- On `[true, false, false]` the output is `[false, false, true]`, read as `4`, after `8` machine
steps. -/
example : run 32 mirrorProgram 2000 (State.init [1, 0, 0]) = some (4, 253) := by decide +kernel

example : 253 ≤ simTime 2 2 8 := by decide

/-- On `[true, true, false, true]` the output is `[true, false, true, true]`, read as `13`. -/
example : run 32 mirrorProgram 2000 (State.init [1, 1, 0, 1]) = some (13, 323) := by
  decide +kernel

/-! ## The headline theorems -/

/-- The simulation theorem for `revFlipTM` on every input it finishes. -/
example {inp : List Bool} {t w : ℕ}
    (ht : (revFlipTM.runFrom (revFlipTM.initCfg inp) t).state = none)
    (hw : simBound 1 2 inp.length t < 2 ^ w)
    (hout : (revFlipTM.runFrom (revFlipTM.initCfg inp) t).output.length < w) :
    ∃ n ≤ simTime 1 2 t, Executes w revFlipProgram (State.init (inp.map Bool.toNat))
      (BitString.lsbValue (revFlipTM.runFrom (revFlipTM.initCfg inp) t).output) n :=
  executes_simProgram (fun q a s => MultiTapeTM.tr_ofTr 0 revFlip q a s) (Equiv.refl _) ht hw hout

/-- The identity on binary numbers, computable in polynomial time by a machine, is computed by a
uniform word-RAM program from the bits of its input. -/
example : ∃ (r : ℕ) (p : Program .additive r) (T W : ℕ → ℕ), PolynomiallyBounded T ∧
    PolynomiallyBounded W ∧
      p.ComputesInTime (fun _ (v : ℕ) => (MultiTapeTM.encNat v).map Bool.toNat)
        (fun v _ => T (MultiTapeTM.encNat v).length)
        (fun v w => W (MultiTapeTM.encNat v).length ≤ w) id :=
  (MultiTapeTM.ComputableInPolyTime.id' (encIn := MultiTapeTM.encNat)).exists_wordRAM_nat

end CslibFrontierTests.WordRAMOfTuring

end WordRAMOfTuringSection

/-! ## WordRAMOfTuringListOutput -/

section WordRAMOfTuringListOutputSection

/-!
# List-valued Turing machine ⇒ word-RAM simulation clients

Concrete evaluated runs of `simListProgram` across all three branches of `polyPowCode`
(`k = 0`, `k > 0 ∧ D = 0`, and `k > 0 ∧ D > 0`), including runs whose output length is at least the
word width `w` (exceeding the `< w` single-register cap of `OfTuring/Space`), together with a
uniform logarithmic-word-width instantiation on `id : List Bool → List Bool`.
-/

namespace CslibFrontierTests.WordRAMOfTuringListOutput

open Cslib Cslib.WordRAM Cslib.WordRAM.OfTuring Turing

/-- Run a word-RAM program and inspect the returned address, length-prefixed output list, and
instruction count upon halting. -/
private meta def runList {B : Basis} {r : ℕ} (w : ℕ) (p : Program B r) :
    ℕ → State r → Option (ℕ × List ℕ × ℕ)
  | 0, _ => none
  | fuel + 1, s =>
    match step w p s with
    | .next t => (runList w p fuel t).map fun x => (x.1, x.2.1, x.2.2 + 1)
    | .halt v => some (v, outputList s.data.mem v, 1)
    | .fault => none

/-- Boundary values of `outBase` across `k = 0`, `D = 0`, and positive `(k, D, e)`. -/
example : outBase 0 3 2 5 = 6 ∧ outBase 2 0 3 5 = 10 ∧ outBase 1 1 1 6 = 23 := by decide

/-- Zero-work-tape bit copier: emits each input bit in order and halts at end of input. -/
private meta def copyBits (_ : Fin 1) (a : Option Bool) (_ : Fin 0 → Option Bool) :
    Action 0 Bool (Fin 1) :=
  match a with
  | some b => ⟨1, Fin.elim0, some b, some 0⟩
  | none => ⟨0, Fin.elim0, none, none⟩

private meta def copyBitsProgram : Program .additive (listRegs 0) :=
  simListProgram 0 0 copyBits 0 (Equiv.refl _)

/-- One-work-tape copier that never touches its work tape, exercising the `k > 0, D = 0` branch. -/
private meta def copyBits1 (_ : Fin 1) (a : Option Bool) (_ : Fin 1 → Option Bool) :
    Action 1 Bool (Fin 1) :=
  match a with
  | some b => ⟨1, fun _ => (none, 0), some b, some 0⟩
  | none => ⟨0, fun _ => (none, 0), none, none⟩

private meta def copyBits1Program : Program .additive (listRegs 1) :=
  simListProgram 0 1 copyBits1 0 (Equiv.refl _)

-- At width `w = 5`, `copyBitsProgram` outputs `6 ≥ w` bits at base address `outBase 0 0 0 6 = 7`
-- within `setupCost 0 0 0 6 + simTime 0 1 7 + 2` instructions, exceeding scalar `< w` output width.
#guard runList 5 copyBitsProgram 400 (State.init [1, 0, 1, 1, 0, 1]) ==
    some (7, [1, 0, 1, 1, 0, 1], 134)

example : 134 ≤ setupCost 0 0 0 6 + simTime 0 1 7 + 2 := by decide

-- The `k = 1, D = 0` branch writes `[1, 0, 1]` at `outBase 1 0 1 3 = 6`.
#guard runList 5 copyBits1Program 400 (State.init [1, 0, 1]) == some (6, [1, 0, 1], 99)

example : 99 ≤ setupCost 1 0 1 3 + simTime 1 1 4 + 2 := by decide

-- The full counting-loop branch (`k = 1, D = 1, e = 1`) simulates `revFlip` on `[1, 0, 0]` at
-- width `w = 5`, writing `[1, 1, 0]` at `outBase 1 1 1 3 = 14`.
#guard runList 5 (simListProgram 1 1 WordRAMOfTuring.revFlip 0 (Equiv.refl _)) 400
    (State.init [1, 0, 0]) == some (14, [1, 1, 0], 229)

example : 229 ≤ setupCost 1 1 1 3 + simTime 1 2 8 + 2 := by decide

-- On a 6-bit input at width `w = 6` (`output.length = 6 ≥ w`), simulating `revFlip` writes all
-- six flipped-reversed bits `[0, 1, 0, 0, 1, 0]` at `outBase 1 1 1 6 = 23`.
#guard runList 6 (simListProgram 1 1 WordRAMOfTuring.revFlip 0 (Equiv.refl _)) 800
    (State.init [1, 0, 1, 1, 0, 1]) == some (23, [0, 1, 0, 0, 1, 0], 388)

example : 388 ≤ setupCost 1 1 1 6 + simTime 1 2 14 + 2 := by decide

/-- The identity on arbitrary-length bit lists lifts through
`computesListInTime_of_computableInO_polySpace` to a single fixed `Basis.additive` program running
in linear time at logarithmic word width. -/
example : ∃ (C k' r : ℕ) (p : Program .additive r), 0 < k' ∧
    p.ComputesListInTime (fun _ (b : List Bool) => b.map Bool.toNat)
      (fun b _ => C * b.length + C * b.length + C)
      (fun b w => logWidth k' b.length ≤ w)
      (fun b => b.map Bool.toNat) :=
  computesListInTime_of_computableInO_polySpace
    (MultiTapeTM.ComputableInOWithOutput.id' (encMid := MultiTapeTM.encBits)) (D := 1) (e := 1)
    fun b => by simp

end CslibFrontierTests.WordRAMOfTuringListOutput

end WordRAMOfTuringListOutputSection

/-! ## WordRAMPointerMachine -/

namespace CslibFrontierTests.WordRAMPointerMachine

/-! Canonical input heaps retain zero cells and satisfy pointer validity. Whole-program
regressions exercise numerical memory addresses, register aliasing, and source control flow. -/


open Cslib.WordRAM
open Cslib.WordRAM.PointerMachine

-- The empty input still has a length cell. An input zero is explicitly represented too.
example : (inputState 8 4 []).heap.length = 1 ∧
    ((inputState 8 4 []).heap[0]?).map (fun n => (n.data 0, n.data 2)) = some (0, 0) := by
  decide +kernel
example : (inputState 8 4 [0, 7]).heap.length = 3 ∧
    ((inputState 8 4 [0, 7]).heap[0]?).map (fun n => (n.data 0, n.data 2)) = some (1, 0) := by
  decide +kernel

-- Load destination aliases its address; arithmetic destination aliases an argument.
-- The missing address 7 is distinct from the inserted/replaced address 6.
private def memoryProgram : Program Basis.standard 4 :=
  [.op (.const 0 6), .op (.const 1 9), .op (.store 0 1), .op (.load 0 0),
   .op (.copy 3 0), .op (.const 0 6), .op (.const 1 11), .op (.store 0 1), .op (.load 1 0),
   .op (.const 2 7), .op (.load 2 2), .op (.bin .add 1 1 2), .op (.bin .add 1 1 3), .halt 1]

private theorem memoryProgram_executes :
    Executes 8 memoryProgram (State.init [0, 7]) 20 14 :=
  Executes.of_run (fuel := 14) (by decide +kernel)

-- A backward jump and both outcomes of equality branching execute three loop iterations.
private def loopProgram : Program Basis.standard 3 :=
  [.op (.const 0 3), .op (.const 1 1), .op (.const 2 0),
   .branch (.eq 0 2) 6, .op (.bin .sub 0 0 1), .jump 3, .halt 0]

private theorem loopProgram_executes : Executes 8 loopProgram (State.init []) 0 14 :=
  Executes.of_run (fuel := 14) (by decide +kernel)

private def targetRunAux {r : ℕ}
    (code : List (Cslib.PointerMachine.Instr (model 8) (layout r))) :
    ℕ → Cslib.PointerMachine.State (model 8) (layout r) →
      Cslib.PointerMachine.State (model 8) (layout r)
  | 0, s => s
  | fuel + 1, s => match Cslib.PointerMachine.step code s with
    | none => s
    | some t => targetRunAux code fuel t

private def targetRun {r : ℕ} (p : Program Basis.standard r) (input : List ℕ) (fuel : ℕ) :
    Cslib.PointerMachine.State (model 8) (layout r) :=
  targetRunAux (compile 8 p) fuel (inputState 8 r input)

private def atHalt {r : ℕ} (p : Program Basis.standard r)
    (s : Cslib.PointerMachine.State (model 8) (layout r)) : Bool :=
  match (compile 8 p)[s.pc]? with
  | some .halt => true
  | _ => false

-- Check the generated finite program itself, including the output register and terminal halt.
example : let t := targetRun loopProgram [] 60
    t.data 3 = 0 ∧ t.heap.length = 1 ∧ atHalt loopProgram t = true := by
  decide +kernel

-- The uniform simulation theorem supplies charged execution and pointer validity, without
-- assuming a dictionary realization or a target execution certificate.
example : ∃ t time,
    Cslib.PointerMachine.Executes (compile 8 memoryProgram) (inputState 8 4 [0, 7]) t time ∧
      t.data 3 = 20 ∧ time ≤ 17248 ∧ t.heap.length ≤ 16 ∧ t.Valid :=
  executes_input memoryProgram_executes

example : ∃ t time,
    Cslib.PointerMachine.Executes (compile 8 loopProgram) (inputState 8 3 []) t time ∧
      t.data 3 = 0 ∧ time ≤ 13132 ∧ t.heap.length ≤ 14 ∧ t.Valid :=
  executes_input loopProgram_executes

end CslibFrontierTests.WordRAMPointerMachine

/-! ## WordRAMRAM -/

section WordRAMRAMSection

/-!
# Word-RAM to RAM compiler boundary clients

Exercise source-register aliasing on indirect accesses, all equality and strict-order outcomes,
explicit halting with zero, and the length information lost by bare RAM input lists. These are
clients of the executable compiler and its proved padded and prepared input cost bounds.
-/

namespace CslibFrontierTests.WordRAMRAM

open Cslib Cslib.WordRAM

private def targetResult {r : ℕ} (p : Program .standard r) (input : List ℕ) : ℕ × Bool :=
  let q := ToRAM.paddedProgram p
  let s := RAM.run q 40 (RAM.State.init (ToRAM.paddedInput r input))
  (s.regs.output, decide (s.isHalted q))

private def selfLoad : Program .standard 1 := [.op (.const 0 1), .op (.load 0 0), .halt 0]

private def selfStore : Program .standard 1 :=
  [.op (.const 0 1), .op (.store 0 0), .op (.load 0 0), .halt 0]

/-- Aliasing load and store clients, plus the quantitative theorem on `selfLoad`. -/
example :
    targetResult selfLoad [7] = (7, true) ∧
    targetResult selfStore [7] = (1, true) ∧
    RAM.HaltsWithResultInTime RAM.logCost (ToRAM.paddedProgram selfLoad)
      (ToRAM.paddedInput 1 [7]) 7 (8 * (RAM.bitLength 6 + 1) * 4 * 4) :=
  ⟨by decide, by decide,
   ToRAM.haltsWithResultInTime_padded (by decide) (w := 3) (by decide)
     (Executes.of_run (fuel := 5) (by decide))⟩

private def compare (c : Cond 2) (a b : ℕ) : Program .standard 2 :=
  [.op (.const 0 a), .op (.const 1 b), .branch c 5, .op (.const 0 0), .halt 0,
    .op (.const 0 1), .halt 0]

/-- Equality, strict order, and explicit halting with zero. -/
example :
    (targetResult (compare (.eq 0 1) 0 1) [] = (0, true) ∧
      targetResult (compare (.eq 0 1) 1 0) [] = (0, true) ∧
      targetResult (compare (.eq 0 1) 1 1) [] = (1, true)) ∧
    (targetResult (compare (.lt 0 1) 0 1) [] = (1, true) ∧
      targetResult (compare (.lt 0 1) 1 0) [] = (0, true) ∧
      targetResult (compare (.lt 0 1) 1 1) [] = (0, true)) ∧
    targetResult [.halt (0 : Fin 1)] [] = (0, true) := by
  decide

/-- Zero-bit words and charged input preparation on `[.halt (0 : Fin 1)]` and `selfLoad`. -/
example :
    RAM.HaltsWithResultInTime RAM.logCost (ToRAM.paddedProgram [.halt (0 : Fin 1)])
      (ToRAM.paddedInput 1 []) 0 (8 * (RAM.bitLength 6 + 1) * 2) ∧
    RAM.HaltsWithResultInTime RAM.logCost (ToRAM.preparedProgram [.halt (0 : Fin 1)])
      (RAM.Input.encode 5 []) 0 (212 * 2) ∧
    RAM.HaltsWithResultInTime RAM.logCost (ToRAM.preparedProgram selfLoad)
      (RAM.Input.encode 5 [7]) 7 (212 * 5 * 4) :=
  ⟨by
     simpa [ToRAM.memoryBase] using
       ToRAM.haltsWithResultInTime_padded (p := [.halt (0 : Fin 1)]) (by decide)
         (input := []) (w := 0) (v := 0) (n := 1) (by decide)
         (Executes.of_run (fuel := 1) (by decide)),
   ToRAM.haltsWithResultInTime_prepared (p := [.halt (0 : Fin 1)]) (by decide)
     (input := []) (w := 0) (v := 0) (n := 1) (by decide)
     (Executes.of_run (fuel := 1) (by decide)),
   ToRAM.haltsWithResultInTime_prepared (by decide) (w := 3) (by decide)
     (Executes.of_run (fuel := 5) (by decide))⟩

/-- Unreflected source faults, empty-program behavior, and trailing-zero input distinction between
bare RAM and WordRAM's length header. -/
example :
    (run (B := .standard) 1 [.op (.const (0 : Fin 1) 2), .halt 0] 4 (.init []) = none ∧
      targetResult [.op (.const (0 : Fin 1) 2), .halt 0] [] = (2, true)) ∧
    (run 0 ([] : Program .standard 1) 1 (.init []) = none ∧
      targetResult ([] : Program .standard 1) [] = (0, true)) ∧
    RAM.State.init [] = RAM.State.init [0] ∧
    (State.init [] : State 1) ≠ State.init [0] := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · apply RAM.State.ext
    · rfl
    · funext i
      cases i <;> rfl
  · intro h
    have := congrArg (fun s : State 1 => s.data.mem 0) h
    simp [State.init] at this

end CslibFrontierTests.WordRAMRAM

end WordRAMRAMSection

/-! ## WordRAMTimeHierarchy -/

section WordRAMTimeHierarchySection

/-!
# Word-RAM time classes and their hierarchy

A two-instruction program puts `Set.univ` in constant word-RAM time. The two simulations and the
hierarchy are instantiated at the quadratic bound `(n + 1) ^ 2`: quadratic word-RAM time over
`Basis.additive` is strictly contained in word-RAM time `(n + 1) ^ 10`.
-/

namespace CslibFrontierTests.WordRAMTimeHierarchy

open Cslib Cslib.WordRAM Cslib.Complexity Turing.MultiTapeTM

/-! ## A member of a word-RAM time class -/

/-- Write `1` and return it. -/
def acceptProgram : Program .additive 1 := [.op (.const 0 1), .halt 0]

/-- **`Set.univ` is in constant word-RAM time**, by a two-instruction program. -/
example : (Set.univ : Set (List Bool)) ∈ RAMTIME .additive encBits fun _ => 1 := by
  refine ⟨2, 1, Nat.one_pos, 1, acceptProgram, ?_,
    inputAdmissible_of_widthIndependent _ _⟩
  intro l w hw _
  have hw1 : 1 ≤ w := le_trans (by simp [logWidth]) hw
  have h1 : Fits w 1 := fits_iff.mpr (Nat.one_lt_two_pow (by omega))
  refine ⟨1, 2, ?_, by norm_num, le_rfl, by simp⟩
  refine .of_run (fuel := 2) ?_
  simp [run, Cslib.WordRAM.step, WordSizeDependentProgram.const, acceptProgram, Op.eval,
    State.init, Data.put, h1]

/-! ## The two simulations at a quadratic bound -/

/-- Quadratic word-RAM time over `Basis.additive` is in deterministic time
`O((n + (n + 1) ^ 2 + 1) ^ 4 * (log n + 1) ^ 3)`. -/
example : RAMTIME .additive encBits (fun n => (n + 1) ^ 2) ⊆
    DTIME encBits fun n => (n + (n + 1) ^ 2 + 1) ^ 4 * (Nat.size n + 1) ^ 3 :=
  RAMTIME_additive_subset_DTIME timeConstructible_succ_sq

/-- Deterministic time `(n + 1) ^ 10` is in word-RAM time `(n + 1) ^ 10` over `Basis.additive`. -/
example : DTIME encBits (fun n => (n + 1) ^ 10) ⊆ RAMTIME .additive encBits fun n => (n + 1) ^ 10 :=
  DTIME_subset_RAMTIME_additive (by fun_prop)

/-! ## The hierarchy at a quadratic bound -/

/-- **Some problem is decided in word-RAM time `((n + 1) ^ 2) ^ 5` and not in quadratic word-RAM
time**, over `Basis.additive`. -/
example : ∃ A : Set (List Bool), A ∈ RAMTIME .additive encBits (fun n => ((n + 1) ^ 2) ^ 5) ∧
    A ∉ RAMTIME .additive encBits fun n => (n + 1) ^ 2 :=
  exists_mem_RAMTIME_pow_five_notMem_RAMTIME timeConstructible_succ_sq (fun n => by nlinarith)
    (by fun_prop)

/-- **Quadratic word-RAM time is strictly contained in word-RAM time `((n + 1) ^ 2) ^ 5`**, over
`Basis.additive`. -/
example : RAMTIME .additive encBits (fun n => (n + 1) ^ 2) ⊂
    RAMTIME .additive encBits fun n => ((n + 1) ^ 2) ^ 5 :=
  RAMTIME_ssubset_RAMTIME_pow_five timeConstructible_succ_sq (fun n => by nlinarith) (by fun_prop)

/-- The separating problem is decided over every basis containing `Basis.additive`, such as
`Basis.standard`. -/
example : ∃ A : Set (List Bool), A ∈ RAMTIME .standard encBits (fun n => ((n + 1) ^ 2) ^ 5) ∧
    A ∉ RAMTIME .additive encBits fun n => (n + 1) ^ 2 := by
  obtain ⟨A, hA, hA'⟩ := exists_mem_RAMTIME_pow_five_notMem_RAMTIME timeConstructible_succ_sq
    (fun n => by nlinarith) (by fun_prop)
  exact ⟨A, RAMTIME_subset_of_hom Basis.additiveHomStandard hA, hA'⟩

end CslibFrontierTests.WordRAMTimeHierarchy

end WordRAMTimeHierarchySection

/-! ## WordRAMTuringOverhead -/

section WordRAMTuringOverheadSection

/-!
# Explicit-overhead word-RAM simulation clients

The additive primitives are quadratic, and the counted initialization fold builds the memory of
`State.init`. A two-instruction additive program returning the input length, on the bits of the
input at logarithmic word size, puts the length function in an explicit `FTIME` class; a
two-branch additive decider puts emptiness in an explicit `DTIME` class. Both go through
`Program.ComputesInTime.computableInO_of_width_additive`, whose hypotheses these clients satisfy.
-/

namespace CslibFrontierTests.WordRAMTuringOverhead

open Cslib.WordRAM Turing.MultiTapeTM Cslib.Complexity

/-! ## Primitives and initialization -/

/-- The counted fold builds the stored cells of `State.init`. -/
example : initEntries [5, 7] = [(0, 2), (1, 5), (2, 7)] := by
  rw [initEntries_eq_foldl]
  rfl

/-- The fits test agrees with `v < 2 ^ w`: `5` fits three bits but not two. -/
example : Fits 3 5 ∧ ¬Fits 2 5 := by decide

/-! ## A constant clock -/

/-- A constant time bound is computable in linear time. -/
theorem const_mem_FTIME (v : ℕ) :
    (fun _ : List Bool => v) ∈ FTIME encBits encNat (fun n => n + 1) := by
  obtain ⟨c, hc, -⟩ := (ComputableInDegree.const (encIn := encBits) (encMid := encNat) v).inO
  exact ⟨c, c, fun n => c * ((n + 1) + 1),
    hc.mono (fun l => by simp [Nat.mul_add]) (fun l => by simp)⟩

/-! ## A function: the input length -/

/-- Load the length from address `0` and return it. -/
def lengthProgram : Program .additive 1 := [.op (.load 0 0), .halt 0]

theorem lengthProgram_executes (w : ℕ) (l : List ℕ) :
    Executes w lengthProgram (.init l) l.length 2 := by
  refine Executes.head (t := ⟨1, (Data.init l).set 0 l.length⟩) ?_ (Executes.halt ?_)
  · simp [Next, Cslib.WordRAM.step, lengthProgram, State.init]
  · simp [Cslib.WordRAM.step, lengthProgram]

theorem lengthProgram_computesInTime :
    lengthProgram.ComputesInTime (fun _ (l : List Bool) => l.map Bool.toNat) (fun _ _ => 2)
      (fun l w => logWidth 1 l.length ≤ w) List.length :=
  fun l w _ _ => ⟨2, by simpa only [List.length_map] using
    lengthProgram_executes w (l.map Bool.toNat), le_rfl⟩

/-- **The length of a bit list is in an explicit function-time class**, through the two-instruction
additive program at logarithmic word size. -/
example : List.length ∈ FTIME encBits encNat
    (fun n => (n + 1) + (n + 2 + 1) ^ 4 * (1 * (Nat.size n + 1) + 1) ^ 3) :=
  lengthProgram_computesInTime.mem_FTIME (encIn := encBits) (T := fun _ => 2) le_rfl
    (const_mem_FTIME 2)

/-! ## A decision problem: emptiness -/

/-- Return `1` exactly when the input is empty, branching on its length. -/
def emptyProgram : Program .additive 2 :=
  [.op (.load 0 0), .branch (.eq 0 1) 3, .halt 1, .op (.const 1 1), .halt 1]

theorem emptyProgram_decidesInTime :
    emptyProgram.DecidesInTime (fun _ (l : List Bool) => l.map Bool.toNat) {l | l = []}
      (fun _ _ => 4) (fun l w => logWidth 1 l.length ≤ w) := by
  intro l w hw _
  have hw1 : 1 ≤ w := le_trans (by simp [logWidth]) hw
  rcases l with _ | ⟨x, l⟩
  · refine ⟨1, 4, ?_, le_rfl, le_rfl, by simp⟩
    refine .of_run (fuel := 4) ?_
    have h1 : Fits w 1 := (fits_iff.mpr (Nat.one_lt_two_pow (by omega)))
    simp [run, Cslib.WordRAM.step, WordSizeDependentProgram.const, emptyProgram, Op.eval,
      State.init, Data.put, h1]
  · refine ⟨0, 3, ?_, by norm_num, by norm_num, by simp⟩
    refine .of_run (fuel := 3) ?_
    simp [run, Cslib.WordRAM.step, WordSizeDependentProgram.const, emptyProgram, Op.eval,
      State.init]

/-- **Emptiness of a bit list is in an explicit `DTIME` class**, through the additive decider at
logarithmic word size. -/
example : {l : List Bool | l = []} ∈ DTIME encBits
    (fun n => (n + 1) + (n + 4 + 1) ^ 4 * (1 * (Nat.size n + 1) + 1) ^ 3) :=
  emptyProgram_decidesInTime.mem_DTIME (encIn := encBits) (T := fun _ => 4) le_rfl
    (const_mem_FTIME 4)

end CslibFrontierTests.WordRAMTuringOverhead

end WordRAMTuringOverheadSection

/-! ## WordRAMFamilies -/

section WordRAMFamiliesSection

/-!
# Width conditions and nonuniform word-RAM families

Exercise code selection, logarithmic upper intervals, squared-logarithmic lower bounds,
width-dependent budgets, schedule asymptotics, and all-input correctness of asymptotic contracts.
-/

namespace CslibFrontierTests.WordRAMFamilies

open Cslib.WordRAM

/-- Width chooses a literal, without a width instruction in the selected program. -/
private def advice : WordSizeDependentProgram .arithmetic 1 := fun w =>
  [.op (.const 0 (if w = 2 then 1 else 0)), .halt 0]

example : advice.BoundedCode ∧ advice 1 ≠ advice 2 := by
  refine ⟨⟨2, fun w => by simp [advice]⟩, ?_⟩
  decide

/-- Both schedule values fit; the family uses its width-specific literal as the answer. -/
example : DecidableInTime .arithmetic {b : Bool | b = true} (fun _ _ => [])
    (fun _ w => w + 2) (fun b w => w = if b then 2 else 1) := by
  refine ⟨1, advice, ⟨2, fun w => by simp [advice]⟩, ?_,
    fun b => ⟨if b then 2 else 1, rfl, fits_zero _, by simp⟩⟩
  intro b w hw _
  subst w
  cases b
  · exact ⟨0, 2, .of_run (fuel := 2) (by decide), by decide, by decide, by decide⟩
  · exact ⟨1, 2, .of_run (fuel := 2) (by decide), by decide, by decide, by decide⟩

private def accept : Program .standard 1 := [.op (.const 0 1), .halt 0]

private theorem accepts : accept.DecidesInTime (fun _ n => [n]) Set.univ
    (fun _ w => w + 2) (fun _ _ => True) := by
  intro n w _ hi
  have h1 : Fits w 1 := hi.1
  refine ⟨1, 2, .of_run (fuel := 2) ?_, by change 2 ≤ w + 2; omega, le_rfl, by simp⟩
  simp [WordSizeDependentProgram.const, run, step, accept, Op.eval, Data.put, h1, Data.set,
    State.init]

/-- Logarithmic upper intervals and squared-logarithmic lower bounds as width conditions, with
concrete fitting witnesses. -/
example :
    UniformDecidableInTime .standard Set.univ (fun _ n => [n]) (fun _ w => w + 2)
      (fun n w => logWidth 1 n ≤ w ∧ w ≤ logWidth 3 n) ∧
    ((logWidth 1 5 ≤ 3 ∧ 3 ≤ logWidth 3 5) ∧ InputFits 3 [5]) ∧
    UniformDecidableInTime .standard Set.univ (fun _ n => [n]) (fun _ w => w + 2)
      (fun n w => logWidth 1 n ^ 2 ≤ w) ∧
    (logWidth 1 3 ^ 2 ≤ 4 ∧ InputFits 4 [3]) :=
  ⟨⟨1, accept, accepts.mono (fun _ _ => le_rfl) (fun _ _ _ => trivial), by
     intro n
     refine ⟨logWidth 1 n, ⟨le_rfl, logWidth_mono (by decide) le_rfl⟩, ?_⟩
     refine ⟨fits_one (by simp [logWidth]), ?_⟩
     intro v hv
     have : v = n := List.mem_singleton.1 hv
     subst v
     exact fits_of_lt_pow (by simp)⟩,
   by decide,
   ⟨1, accept, accepts.mono (fun _ _ => le_rfl) (fun _ _ _ => trivial),
     inputAdmissible_of_widthIndependent _ _⟩,
   by decide⟩

/-- Runtime constants are shared by all widths. -/
example : DecidableInO .standard Set.univ (fun _ n => [n]) id (fun _ w => w + 2)
    (fun _ _ => True) := by
  refine ⟨fun _ w => w + 2, ?_, 1, 0, by decide, ?_⟩
  · exact UniformDecidableInTime.decidableInTime ⟨1, accept, accepts,
      (inputAdmissible_of_widthIndependent (fun n => [n]) (fun _ => 0)).mono
        (fun _ _ _ => trivial)⟩
  · intro n w _ _
    simp

/-- Big-O width schedules yield eventual explicit upper conditions. Reversing the functions
expresses Omega, including fractional lower constants. -/
example (W : ℕ → ℕ)
    (h : Asymptotics.IsBigO Filter.atTop (fun n => (W n : ℝ))
      (fun n => (logWidth 1 n : ℝ))) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ n in Filter.atTop,
      W n ≤ logWidth k n := by
  simpa only [logWidth, Nat.one_mul] using
    (isBigO_natCast_iff_eventually_le_mul W (logWidth 1)).mp h

/-- A squared-logarithmic Omega assumption on a schedule allows a fractional lower constant. -/
example (W : ℕ → ℕ)
    (h : Asymptotics.IsBigO Filter.atTop (fun n => ((logWidth 1 n ^ 2 : ℕ) : ℝ))
      (fun n => (W n : ℝ))) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ n in Filter.atTop, logWidth 1 n ^ 2 ≤ k * W n :=
  (isBigO_natCast_iff_eventually_le_mul (fun n => logWidth 1 n ^ 2) W).mp h

/-- Bounded size does not erase correctness in an asymptotic certificate. -/
example (T : ℕ → ℕ → ℕ) :
    ¬DecidableInO .standard {b : Bool | b = true} (fun _ _ => []) (fun _ => 0) T
      (fun _ _ => True) := by
  rintro ⟨time, ⟨r, P, _, hP, _⟩, _⟩
  have hi : InputFits 1 [] := by decide
  obtain ⟨v₀, _, he₀, _, _, hb₀⟩ := hP false 1 trivial hi
  obtain ⟨v₁, _, he₁, _, _, hb₁⟩ := hP true 1 trivial hi
  have hv := (he₀.unique he₁).1
  have : false = true := hb₀.mp (hv.trans (hb₁.mpr rfl))
  cases this

/-- Empty width conditions cannot certify a function, even with a positive time bound. -/
example (f : Bool → ℕ) :
    ¬ComputableInTime .standard f (fun _ _ => []) (fun _ _ => 10) (fun _ _ => False) := by
  intro h
  obtain ⟨_, hw, _⟩ := h.inputAdmissible false
  exact hw

/-- The adversarial encoding `[2^w]` cannot certify any function. -/
example (f : Bool → ℕ) (time : Bool → ℕ → ℕ) :
    ¬ComputableInTime .standard f (fun w _ => [2 ^ w]) time (fun _ _ => True) := by
  intro h
  obtain ⟨w, _, hi⟩ := h.inputAdmissible false
  exact Nat.lt_irrefl _ (hi.2 (2 ^ w) (by simp))

/-- The same never-fitting encoding is rejected for decision problems. -/
example (A : Set Bool) (time : Bool → ℕ → ℕ) :
    ¬DecidableInTime .standard A (fun w _ => [2 ^ w]) time (fun _ _ => True) := by
  intro h
  obtain ⟨w, _, hi⟩ := h.inputAdmissible false
  exact Nat.lt_irrefl _ (hi.2 (2 ^ w) (by simp))

/-- Every function certificate on a nonempty domain charges at least the final halt. -/
example {α : Type} [Nonempty α] (f : α → ℕ) (encode : ℕ → α → List ℕ)
    (allowed : α → ℕ → Prop) :
    ¬ComputableInTime .standard f encode (fun _ _ => 0) allowed := by
  rintro ⟨r, P, _, hp, hi⟩
  obtain ⟨a⟩ := ‹Nonempty α›
  obtain ⟨w, hw, hfit⟩ := hi a
  obtain ⟨n, he, hn⟩ := hp a w hw hfit
  exact (Nat.not_lt_of_ge hn) he.pos

/-- Every decision certificate on a nonempty domain charges at least the final halt. -/
example {α : Type} [Nonempty α] (A : Set α) (encode : ℕ → α → List ℕ)
    (allowed : α → ℕ → Prop) :
    ¬DecidableInTime .standard A encode (fun _ _ => 0) allowed := by
  rintro ⟨r, P, _, hp, hi⟩
  obtain ⟨a⟩ := ‹Nonempty α›
  obtain ⟨w, hw, hfit⟩ := hi a
  obtain ⟨_, n, he, hn, _⟩ := hp a w hw hfit
  exact (Nat.not_lt_of_ge hn) he.pos

/--
info: 'Cslib.WordRAM.UniformDecidableInTime.decidableInTime' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.WordRAM.UniformDecidableInTime.decidableInTime

/--
info: 'Cslib.WordRAM.UniformDecidableInO.decidableInO' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.WordRAM.UniformDecidableInO.decidableInO

end CslibFrontierTests.WordRAMFamilies

end WordRAMFamiliesSection

/-! ## WordRAMHPVSimulation -/

section WordRAMHPVSimulationSection

/-!
# Hopcroft–Paul–Valiant `RAMTIME ⊆ DSPACE` regression checks

Verifies `Cslib.WordRAM.HPV.evalHPV_inSpace` on the input-reading `lengthProgram` at a non-empty
bit list and transports `emptyProgram` (`{l : List Bool | l = []}`) from
`RAMTIME .additive encBits id` into `DSPACE encBits id` via
`Cslib.WordRAM.HPV.RAMTIME_subset_DSPACE`.
-/

namespace CslibFrontierTests.WordRAMHPVSimulation

open Cslib.WordRAM Cslib.WordRAM.HPV Cslib.Complexity Turing.MultiTapeTM

example :
    ∃ evalTM : List Bool × ℕ → HPVRet,
      ComputableInSpaceWithOutput evalTM (encProd encBits encNat) encHPVRet
        (fun q => hpvBudgetMax q.2 * (logWidth 1 q.1.length + Nat.log2 (q.2 + 2) + 1) + 1) ∧
      (evalTM ([true, false], 2)).ok = true ∧
      (evalTM ([true, false], 2)).endCPU.toCPU 1 = .halted 2 := by
  obtain ⟨evalTM, hs, heq⟩ := evalHPV_inSpace linearSpaceBasis_additive (k := 1) Nat.one_pos
    WordRAMTuringOverhead.lengthProgram
  have hex : Executes (logWidth 1 2) WordRAMTuringOverhead.lengthProgram
      (.init ([true, false].map Bool.toNat)) 2 2 := by
    change Executes (logWidth 1 2) WordRAMTuringOverhead.lengthProgram
      (.init ([true, false].map Bool.toNat)) ([true, false].map Bool.toNat).length 2
    exact WordRAMTuringOverhead.lengthProgram_executes (logWidth 1 2)
      ([true, false].map Bool.toNat)
  have hfit : InputFits (logWidth 1 2) ([true, false].map Bool.toNat) := by
    refine ⟨?_, fun v hv => ?_⟩
    · rw [List.length_map]
      exact (Nat.lt_pow_succ_log_self one_lt_two 2).trans_le
        (Nat.pow_le_pow_right (by norm_num) (by simp [logWidth]))
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hv
      exact (Bool.toNat_le b).trans_lt (Nat.one_lt_two_pow_iff.mpr (by unfold logWidth; simp))
  obtain ⟨hnf, hmemB, hhalt, _⟩ := execTrace_of_executes hex hfit
  have hora : OracleExact WordRAMTuringOverhead.lengthProgram (logWidth 1 2) [true, false] []
      0 2 (initCPU 1) (initMem [true, false]) :=
    fun _ _ _ _ _ => oracleHPV_nil _ _ _ _ _
  have hE : (internalLoads WordRAMTuringOverhead.lengthProgram (logWidth 1 2)
      (execTrace WordRAMTuringOverhead.lengthProgram (logWidth 1 2) (initCPU 1)
        (initMem [true, false])) 0 (2 - 0)).card ≤ 2 :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
  have hok : (evalHPV WordRAMTuringOverhead.lengthProgram (logWidth 1 2) [true, false] [] 0 2 0
      (hpvBudgetMax 2) (initCPU 1)).ok = true :=
    evalHPV_complete _ _ _ _ _ _ _ _ _ _ hora (fun j _ => hnf j) (fun j _ a => hmemB j a)
      (hpvPhi_le_hpvBudgetMax hE)
  have hsnd := evalHPV_sound _ _ _ _ _ _ _ _ _ _ hora hok
  have htm := (heq ([true, false], 2)).1
  exact ⟨evalTM, hs, (congrArg EvalRet.ok htm).trans hok,
    (congrArg EvalRet.endCPU htm).trans (hsnd.2.1.trans (hhalt 2 le_rfl))⟩

example : {l : List Bool | l = []} ∈ DSPACE encBits id := by
  refine RAMTIME_subset_DSPACE linearSpaceBasis_additive (fun _ => le_rfl) ?_
  refine ⟨4, 1, Nat.one_pos, 2, WordRAMTuringOverhead.emptyProgram,
    WordRAMTuringOverhead.emptyProgram_decidesInTime.mono
      (fun l _ => by simp only [encBits_apply]; omega) (fun _ _ h => h), ?_⟩
  intro l
  refine ⟨logWidth 1 l.length, le_rfl, ?_, fun v hv => ?_⟩
  · rw [List.length_map]
    exact (Nat.lt_pow_succ_log_self one_lt_two _).trans_le
      (Nat.pow_le_pow_right (by norm_num) (by simp [logWidth]))
  · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hv
    exact (Bool.toNat_le b).trans_lt (Nat.one_lt_two_pow_iff.mpr (by unfold logWidth; simp))

end CslibFrontierTests.WordRAMHPVSimulation

end WordRAMHPVSimulationSection
