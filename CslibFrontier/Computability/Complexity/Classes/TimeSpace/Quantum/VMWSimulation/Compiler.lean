/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Quantum.VMWSimulation.RandBlock
public import CslibFrontier.Computability.WordRAM.Compile
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Tactic.Ring

/-!
# van Melkebeek–Watson Word-RAM compiler, layout, and simulation invariants

This module constructs the randomized Word-RAM compiler `compileVMW` that simulates a measurement-
oblivious quantum Word-RAM program `Q : QuantumProgram .standard r` in `O(t)` time and `O(s)`
words of space at word width `w ≥ 3`.

At word size `w`, the compiler simulates the classical controller at effective width `w - 2` (so
all controller addresses and qubit indices lie below `2 ^ (w - 2)`) and stores the two qubit
registers `x` and `x'` in the disjoint high memory blocks starting at `2 ^ (w - 1)` and
`2 ^ (w - 1) + 2 ^ (w - 2)`, maintaining `rDiff = |{j < q | x_j ≠ x'_j}|` in `O(1)` time per
operation.

## Main definitions

* `Cslib.Complexity.VMW.regOrig`, `rOne`, `rBase1`, `rBase2`, `rSign`, `rAlive`, `rDiff`,
  `rTmp0`–`rTmp5`: register allocation extending the `r` classical registers with `12` simulator
  registers.
* `Cslib.Complexity.VMW.updateBitCode`, `hadamardBody`, `notBody`, `cnotBody`, `toffoliBody`,
  `measureBody`, `resetBody`, `condNotBody`, `condHadamardBody`, `qopBranch0Code`,
  `branch1FlipCode`, `liftClassicalOp`, `setupCode`, `final0Code`, `final1Code`: structured
  Word-RAM gadgets for the two simulation branches.
* `Cslib.Complexity.VMW.compileVMW`: assembled two-branch randomized Word-RAM simulator program.
* `Cslib.Complexity.VMW.vmwWriteSet`, `Cslib.Complexity.VMW.AlivePairMatch`,
  `Cslib.Complexity.VMW.SimInv0`, `Cslib.Complexity.VMW.SimInv1`: write-footprint envelope and
  simulation invariants for Branch 0 and Branch 1.

## Main results

* `Cslib.Complexity.VMW.compileVMW_contains_setup`, `compileVMW_contains_block0`,
  `compileVMW_contains_fin0`, `compileVMW_contains_block1`, `compileVMW_contains_fin1`:
  fixed-stride code containment lemmas for `compileVMW`.
* `Cslib.Complexity.VMW.card_vmwWriteSet_le`: write-footprint bound
  `(vmwWriteSet w q W).card ≤ W.card + 2 * q`.
* `Cslib.Complexity.VMW.exec_updateBitCode`: `O(1)` simultaneous qubit-pair write and `rDiff`
  maintenance.
* `Cslib.Complexity.VMW.exec_liftClassicalOp_0`, `Cslib.Complexity.VMW.exec_liftClassicalOp_1`:
  simulation of width-`(w - 2)` classical operations under `SimInv0` and `SimInv1`.

## Implementation notes

* `compileVMW` is marked `@[irreducible]` so downstream simulation proofs access its code regions
  exclusively through `compileVMW_contains_*` without unfolding large list concatenations.
* `AlivePairMatch` packages the 7 fields of an active pair-of-paths encoding into a `Prop`-valued
  structure, keeping invariant preservation proofs free of positional `.2.1`/`.2.2` chains.
-/

public section

namespace Cslib.Complexity.VMW

open Cslib.WordRAM Cslib.Quantum Cslib.Probability
open scoped ENNReal

variable {r : ℕ}

/-! ### Register allocation and register-disjointness helpers -/

/-- Embedding of classical controller register `i : Fin r` into the `r + 12` simulator registers. -/
@[expose] def regOrig (i : Fin r) : Fin (r + 12) := Fin.castAdd 12 i
/-- Simulator constant register holding `1`. -/
@[expose] def rOne (r : ℕ) : Fin (r + 12) := ⟨r + 0, by omega⟩
/-- Simulator base-address register holding `2 ^ (w - 1)` for qubit copy `x`. -/
@[expose] def rBase1 (r : ℕ) : Fin (r + 12) := ⟨r + 1, by omega⟩
/-- Simulator base-address register holding `2 ^ (w - 1) + 2 ^ (w - 2)` for qubit copy `x'`. -/
@[expose] def rBase2 (r : ℕ) : Fin (r + 12) := ⟨r + 2, by omega⟩
/-- Simulator register holding the parity sign bit `σ.toNat`. -/
@[expose] def rSign (r : ℕ) : Fin (r + 12) := ⟨r + 3, by omega⟩
/-- Simulator register holding the active flag (`1` for alive, `0` for dead). -/
@[expose] def rAlive (r : ℕ) : Fin (r + 12) := ⟨r + 4, by omega⟩
/-- Simulator register holding the Hamming distance `|{j < q | x_j ≠ x'_j}|`. -/
@[expose] def rDiff (r : ℕ) : Fin (r + 12) := ⟨r + 5, by omega⟩
/-- Scratch register `0` (`r + 6`). -/
@[expose] def rTmp0 (r : ℕ) : Fin (r + 12) := ⟨r + 6, by omega⟩
/-- Scratch register `1` (`r + 7`). -/
@[expose] def rTmp1 (r : ℕ) : Fin (r + 12) := ⟨r + 7, by omega⟩
/-- Scratch register `2` (`r + 8`). -/
@[expose] def rTmp2 (r : ℕ) : Fin (r + 12) := ⟨r + 8, by omega⟩
/-- Scratch register `3` (`r + 9`). -/
@[expose] def rTmp3 (r : ℕ) : Fin (r + 12) := ⟨r + 9, by omega⟩
/-- Scratch register `4` (`r + 10`). -/
@[expose] def rTmp4 (r : ℕ) : Fin (r + 12) := ⟨r + 10, by omega⟩
/-- Scratch register `5` (`r + 11`). -/
@[expose] def rTmp5 (r : ℕ) : Fin (r + 12) := ⟨r + 11, by omega⟩

/-- Two simulator registers with distinct underlying indices are distinct. -/
theorem reg_ne {i j : Fin (r + 12)} (h : i.val ≠ j.val) : i ≠ j :=
  fun heq => h (congrArg Fin.val heq)

/-- Reading a register whose index differs from the written register is unchanged. -/
theorem set_regs_of_val_ne {d : Data (r + 12)} {dst src : Fin (r + 12)} {v : ℕ}
    (h : src.val ≠ dst.val) : (d.set dst v).regs src = d.regs src := by
  simpa [Data.set] using Function.update_of_ne (reg_ne h) v d.regs

/-- Convenience specialization of `set_regs_of_val_ne` that discharges distinct named simulator
registers by `omega`. -/
theorem set_regs_ne (src dst : Fin (r + 12)) {d : Data (r + 12)} {v : ℕ}
    (h : src.val ≠ dst.val := by
      dsimp only [regOrig, rOne, rBase1, rBase2, rSign, rAlive, rDiff,
        rTmp0, rTmp1, rTmp2, rTmp3, rTmp4, rTmp5, Fin.castAdd, Fin.castLE]
      omega) :
    (d.set dst v).regs src = d.regs src :=
  set_regs_of_val_ne h

/-! ### Structured code gadgets and fixed-stride compiler -/

/-- One-instruction no-op (`copy rOne rOne`). -/
@[expose] def noopCode (r : ℕ) : Code .standard (r + 12) :=
  .op (.copy (rOne r) (rOne r))

/-- Right-associated sequential composition of a list of structured blocks. -/
@[expose] def seqCodes (r : ℕ) : List (Code .standard (r + 12)) → Code .standard (r + 12)
  | [] => noopCode r
  | [c] => c
  | c :: cs => .seq c (seqCodes r cs)

/-- Store updated qubit bits `(rTmp2, rTmp3)` at addresses `(rTmp4, rTmp5)` and maintain `rDiff`
from the previous bits `(rTmp0, rTmp1)`. -/
@[expose] def updateBitCode (r : ℕ) : Code .standard (r + 12) :=
  seqCodes r
    [ .op (.store (rTmp4 r) (rTmp2 r)),
      .op (.store (rTmp5 r) (rTmp3 r)),
      .op (.bin .xor (rTmp0 r) (rTmp0 r) (rTmp1 r)),
      .op (.bin .xor (rTmp2 r) (rTmp2 r) (rTmp3 r)),
      .op (.bin .sub (rDiff r) (rDiff r) (rTmp0 r)),
      .op (.bin .add (rDiff r) (rDiff r) (rTmp2 r)) ]

/-- Active-state gadget simulating a Hadamard gate on target register `t`. -/
@[expose] def hadamardBody (t : Fin r) : Code .standard (r + 12) :=
  seqCodes r
    [ .op (.bin .add (rTmp4 r) (rBase1 r) (regOrig t)),
      .op (.bin .add (rTmp5 r) (rBase2 r) (regOrig t)),
      .op (.load (rTmp0 r) (rTmp4 r)),
      .op (.load (rTmp1 r) (rTmp5 r)),
      .rand (rTmp2 r) (rOne r),
      .rand (rTmp3 r) (rOne r),
      .op (.bin .and (rTmp4 r) (rTmp0 r) (rTmp2 r)),
      .op (.bin .xor (rSign r) (rSign r) (rTmp4 r)),
      .op (.bin .and (rTmp4 r) (rTmp1 r) (rTmp3 r)),
      .op (.bin .xor (rSign r) (rSign r) (rTmp4 r)),
      .op (.bin .add (rTmp4 r) (rBase1 r) (regOrig t)),
      updateBitCode r ]

/-- Active-state gadget simulating a `NOT` gate on target register `t`. -/
@[expose] def notBody (t : Fin r) : Code .standard (r + 12) :=
  seqCodes r
    [ .op (.bin .add (rTmp4 r) (rBase1 r) (regOrig t)),
      .op (.bin .add (rTmp5 r) (rBase2 r) (regOrig t)),
      .op (.load (rTmp0 r) (rTmp4 r)),
      .op (.load (rTmp1 r) (rTmp5 r)),
      .op (.bin .xor (rTmp2 r) (rTmp0 r) (rOne r)),
      .op (.bin .xor (rTmp3 r) (rTmp1 r) (rOne r)),
      updateBitCode r ]

/-- Active-state gadget simulating a `CNOT` gate with control `c` and target `t`. -/
@[expose] def cnotBody (c t : Fin r) : Code .standard (r + 12) :=
  seqCodes r
    [ .op (.bin .add (rTmp4 r) (rBase1 r) (regOrig c)),
      .op (.bin .add (rTmp5 r) (rBase2 r) (regOrig c)),
      .op (.load (rTmp2 r) (rTmp4 r)),
      .op (.load (rTmp3 r) (rTmp5 r)),
      .op (.bin .add (rTmp4 r) (rBase1 r) (regOrig t)),
      .op (.bin .add (rTmp5 r) (rBase2 r) (regOrig t)),
      .op (.load (rTmp0 r) (rTmp4 r)),
      .op (.load (rTmp1 r) (rTmp5 r)),
      .op (.bin .xor (rTmp2 r) (rTmp0 r) (rTmp2 r)),
      .op (.bin .xor (rTmp3 r) (rTmp1 r) (rTmp3 r)),
      updateBitCode r ]

/-- Active-state gadget simulating a Toffoli gate with controls `c₁, c₂` and target `t`. -/
@[expose] def toffoliBody (c₁ c₂ t : Fin r) : Code .standard (r + 12) :=
  seqCodes r
    [ .op (.bin .add (rTmp4 r) (rBase1 r) (regOrig c₁)),
      .op (.bin .add (rTmp5 r) (rBase2 r) (regOrig c₁)),
      .op (.load (rTmp2 r) (rTmp4 r)),
      .op (.load (rTmp3 r) (rTmp5 r)),
      .op (.bin .add (rTmp4 r) (rBase1 r) (regOrig c₂)),
      .op (.bin .add (rTmp5 r) (rBase2 r) (regOrig c₂)),
      .op (.load (rTmp0 r) (rTmp4 r)),
      .op (.load (rTmp1 r) (rTmp5 r)),
      .op (.bin .and (rTmp2 r) (rTmp2 r) (rTmp0 r)),
      .op (.bin .and (rTmp3 r) (rTmp3 r) (rTmp1 r)),
      .op (.bin .add (rTmp4 r) (rBase1 r) (regOrig t)),
      .op (.bin .add (rTmp5 r) (rBase2 r) (regOrig t)),
      .op (.load (rTmp0 r) (rTmp4 r)),
      .op (.load (rTmp1 r) (rTmp5 r)),
      .op (.bin .xor (rTmp2 r) (rTmp0 r) (rTmp2 r)),
      .op (.bin .xor (rTmp3 r) (rTmp1 r) (rTmp3 r)),
      updateBitCode r ]

/-- Active-state gadget simulating a mid-circuit computational-basis measurement on `t`. -/
@[expose] def measureBody (t : Fin r) : Code .standard (r + 12) :=
  seqCodes r
    [ .op (.bin .add (rTmp4 r) (rBase1 r) (regOrig t)),
      .op (.bin .add (rTmp5 r) (rBase2 r) (regOrig t)),
      .op (.load (rTmp0 r) (rTmp4 r)),
      .op (.load (rTmp1 r) (rTmp5 r)),
      .branch (.eq (rTmp0 r) (rTmp1 r)) (noopCode r) (.op (.const (rAlive r) 0)) ]

/-- Active-state gadget simulating a qubit reset to `|0⟩` on `t`. -/
@[expose] def resetBody (t : Fin r) : Code .standard (r + 12) :=
  seqCodes r
    [ .op (.bin .add (rTmp4 r) (rBase1 r) (regOrig t)),
      .op (.bin .add (rTmp5 r) (rBase2 r) (regOrig t)),
      .op (.load (rTmp0 r) (rTmp4 r)),
      .op (.load (rTmp1 r) (rTmp5 r)),
      .branch (.eq (rTmp0 r) (rTmp1 r))
        (seqCodes r [.op (.const (rTmp2 r) 0), .op (.const (rTmp3 r) 0), updateBitCode r])
        (.op (.const (rAlive r) 0)) ]

/-- Active-state gadget simulating a classically controlled `NOT` gate `(c, t)`. -/
@[expose] def condNotBody (c t : Fin r) : Code .standard (r + 12) :=
  seqCodes r
    [ .op (.bin .add (rTmp4 r) (rBase1 r) (regOrig c)),
      .op (.bin .add (rTmp5 r) (rBase2 r) (regOrig c)),
      .op (.load (rTmp2 r) (rTmp4 r)),
      .op (.load (rTmp3 r) (rTmp5 r)),
      .branch (.eq (rTmp2 r) (rTmp3 r))
        (seqCodes r
          [ .op (.bin .add (rTmp4 r) (rBase1 r) (regOrig t)),
            .op (.bin .add (rTmp5 r) (rBase2 r) (regOrig t)),
            .op (.load (rTmp0 r) (rTmp4 r)),
            .op (.load (rTmp1 r) (rTmp5 r)),
            .op (.bin .xor (rTmp2 r) (rTmp0 r) (rTmp2 r)),
            .op (.bin .xor (rTmp3 r) (rTmp1 r) (rTmp3 r)),
            updateBitCode r ])
        (.op (.const (rAlive r) 0)) ]

/-- Active-state gadget simulating a classically controlled Hadamard gate `(c, t)`. -/
@[expose] def condHadamardBody (c t : Fin r) : Code .standard (r + 12) :=
  seqCodes r
    [ .op (.bin .add (rTmp4 r) (rBase1 r) (regOrig c)),
      .op (.bin .add (rTmp5 r) (rBase2 r) (regOrig c)),
      .op (.load (rTmp2 r) (rTmp4 r)),
      .op (.load (rTmp3 r) (rTmp5 r)),
      .branch (.eq (rTmp2 r) (rTmp3 r))
        (.branch (.eq (rTmp2 r) (rOne r))
          (hadamardBody t)
          (seqCodes r
            [ .rand (rTmp0 r) (rOne r),
              .branch (.eq (rTmp0 r) (rOne r)) (.op (.const (rAlive r) 0)) (noopCode r) ]))
        (.op (.const (rAlive r) 0)) ]

/-- Branch-0 quantum operation block guarded by `rAlive = rOne`. -/
@[expose] def qopBranch0Code : QuantumRegOp r → Code .standard (r + 12)
  | .hadamard t => .branch (.eq (rAlive r) (rOne r)) (hadamardBody t) (noopCode r)
  | .not t => .branch (.eq (rAlive r) (rOne r)) (notBody t) (noopCode r)
  | .cnot c t => .branch (.eq (rAlive r) (rOne r)) (cnotBody c t) (noopCode r)
  | .toffoli c₁ c₂ t => .branch (.eq (rAlive r) (rOne r)) (toffoliBody c₁ c₂ t) (noopCode r)
  | .measure t => .branch (.eq (rAlive r) (rOne r)) (measureBody t) (noopCode r)
  | .reset t => .branch (.eq (rAlive r) (rOne r)) (resetBody t) (noopCode r)
  | .condNot c t => .branch (.eq (rAlive r) (rOne r)) (condNotBody c t) (noopCode r)
  | .condHadamard c t => .branch (.eq (rAlive r) (rOne r)) (condHadamardBody c t) (noopCode r)

/-- Branch-1 coin-flip block executed at each branching gate (`hadamard`, `condHadamard`). -/
@[expose] def branch1FlipCode (r : ℕ) : Code .standard (r + 12) :=
  .branch (.eq (rAlive r) (rOne r))
    (seqCodes r
      [ .rand (rTmp0 r) (rOne r),
        .branch (.eq (rTmp0 r) (rOne r)) (.op (.const (rAlive r) 0)) (noopCode r) ])
    (noopCode r)

/-- Lift a width-`(w - 2)` classical Word-RAM operation to the width-`w` simulator registers,
returning `w - 2` on `.width`. -/
@[expose] def liftClassicalOp (o : Op .standard r) : Code .standard (r + 12) :=
  match o with
  | .const d v => .op (.const (regOrig d) v)
  | .copy d s => .op (.copy (regOrig d) (regOrig s))
  | .alu (.bin f) d args => .op (.alu (.bin f) (regOrig d) (fun k => regOrig (args k)))
  | .alu .width d _ =>
    seqCodes r
      [ .op (.width (rTmp0 r)),
        .op (.const (rTmp1 r) 2),
        .op (.bin .sub (regOrig d) (rTmp0 r) (rTmp1 r)) ]
  | .load d a => .op (.load (regOrig d) (regOrig a))
  | .store a s => .op (.store (regOrig a) (regOrig s))

/-- Lift a classical branch condition to the simulator register bank. -/
@[expose] def liftCond12 : Cond r → Cond (r + 12)
  | .eq i j => .eq (regOrig i) (regOrig j)
  | .lt i j => .lt (regOrig i) (regOrig j)

/-- Initialization prologue setting `rOne`, `rBase1`, `rBase2`, `rSign`, `rAlive`, `rDiff`, and
sampling the top-level branch coin in `rTmp0`. -/
@[expose] def setupCode (r : ℕ) : Code .standard (r + 12) :=
  seqCodes r
    [ .op (.const (rOne r) 1),
      .op (.width (rTmp0 r)),
      .op (.bin .sub (rTmp1 r) (rTmp0 r) (rOne r)),
      .op (.bin .shiftLeft (rBase1 r) (rOne r) (rTmp1 r)),
      .op (.bin .sub (rTmp1 r) (rTmp1 r) (rOne r)),
      .op (.bin .shiftLeft (rTmp2 r) (rOne r) (rTmp1 r)),
      .op (.bin .add (rBase2 r) (rBase1 r) (rTmp2 r)),
      .op (.const (rSign r) 0),
      .op (.const (rAlive r) 1),
      .op (.const (rDiff r) 0),
      .rand (rTmp0 r) (rOne r) ]

/-- Branch-0 final readout block writing the output bit into `rTmp2`. -/
@[expose] def final0Code (r : ℕ) : Code .standard (r + 12) :=
  seqCodes r
    [ .op (.load (rTmp0 r) (rBase1 r)),
      .op (.const (rTmp1 r) 0),
      .branch (.eq (rAlive r) (rOne r))
        (.branch (.eq (rDiff r) (rTmp1 r))
          (.branch (.eq (rTmp0 r) (rOne r))
            (.op (.bin .xor (rTmp2 r) (rSign r) (rOne r)))
            (.rand (rTmp2 r) (rOne r)))
          (.rand (rTmp2 r) (rOne r)))
        (.rand (rTmp2 r) (rOne r)) ]

/-- Branch-1 final threshold-shift readout block writing the output bit into `rTmp2`. -/
@[expose] def final1Code (r : ℕ) : Code .standard (r + 12) :=
  seqCodes r
    [ .op (.const (rTmp1 r) 0),
      .branch (.eq (rAlive r) (rOne r))
        (seqCodes r
          [ .rand (rTmp0 r) (rOne r),
            .branch (.eq (rTmp0 r) (rTmp1 r))
              (.op (.const (rTmp2 r) 0))
              (.rand (rTmp2 r) (rOne r)) ])
        (.rand (rTmp2 r) (rOne r)) ]

/-- Fixed instruction stride per compiled source instruction in Branch 0. -/
abbrev stride0 : ℕ := 40
/-- Fixed instruction stride per compiled source instruction in Branch 1. -/
abbrev stride1 : ℕ := 12

/-- Every Branch-0 quantum gadget plus its trailing jump fits inside `stride0`. -/
theorem qopBranch0Code_size_le (qo : QuantumRegOp r) :
    (qopBranch0Code qo).size + 1 ≤ stride0 := by
  cases qo <;>
    simp only [qopBranch0Code, hadamardBody, notBody, cnotBody, toffoliBody, measureBody,
      resetBody, condNotBody, condHadamardBody, updateBitCode, seqCodes, noopCode, Code.size,
      Cslib.Program.Code.size, stride0] <;> omega

/-- Every lifted classical operation plus its trailing jump fits inside `stride1`. -/
theorem liftClassicalOp_size_le (o : Op .standard r) :
    (liftClassicalOp o).size + 1 ≤ stride1 := by
  cases o with
  | alu f _ _ =>
    cases f <;> simp only [liftClassicalOp, seqCodes, Code.size, Cslib.Program.Code.size,
      stride1] <;> omega
  | _ =>
    simp only [liftClassicalOp, Code.size, Cslib.Program.Code.size, stride1]
    omega

/-- `branch1FlipCode` plus its trailing jump fits inside `stride1`. -/
theorem branch1FlipCode_size_le : (branch1FlipCode r).size + 1 ≤ stride1 := by
  simp only [branch1FlipCode, seqCodes, noopCode, Code.size, Cslib.Program.Code.size, stride1]
  omega

/-- Exact assembled instruction count of `setupCode`. -/
theorem setupCode_size : (setupCode r).size = 11 := by
  simp [setupCode, seqCodes, Code.size]

/-- Exact assembled instruction count of `final0Code`. -/
theorem final0Code_size : (final0Code r).size = 12 := by
  simp [final0Code, seqCodes, Code.size]

/-- Exact assembled instruction count of `final1Code`. -/
theorem final1Code_size : (final1Code r).size = 9 := by
  simp [final1Code, seqCodes, Code.size]

/-- Pad a compiled instruction block to fixed length `stride` with unreachable `.halt`s. -/
@[expose] def padTo (stride : ℕ) (ins : Program .standard (r + 12)) :
    Program .standard (r + 12) :=
  ins ++ List.replicate (stride - ins.length) (.halt (rTmp2 r))

private theorem length_padTo {stride : ℕ} {ins : Program .standard (r + 12)}
    (h : ins.length ≤ stride) : (padTo stride ins).length = stride := by
  simp [padTo, h]

/-- Extract the assembled code block and trailing jump from a padded block. -/
theorem contains_padTo_code_jump {pc nextPC stride : ℕ}
    {p : Program .standard (r + 12)} {code : Code .standard (r + 12)}
    (hblk : p.Contains pc (padTo stride (code.assemble pc ++ [Instr.jump nextPC]))) :
    p.Contains pc (code.assemble pc) ∧ p[pc + code.size]? = some (.jump nextPC) := by
  unfold padTo at hblk
  refine ⟨hblk.append_left.append_left, ?_⟩
  have h1 := hblk.append_left.append_right
  rw [Code.length_assemble] at h1
  exact h1.head

/-- Compile one source quantum instruction into a fixed-stride `stride0` Branch-0 block. -/
@[expose] def compileBlock0 (base finalPC idx : ℕ) :
    QuantumInstr .standard r → Program .standard (r + 12)
  | .op o =>
    let pc := base + stride0 * idx
    padTo stride0 ((liftClassicalOp o).assemble pc ++ [.jump (base + stride0 * (idx + 1))])
  | .jump target => padTo stride0 [.jump (base + stride0 * target)]
  | .branch cond target =>
    padTo stride0 [.branch (liftCond12 cond) (base + stride0 * target),
      .jump (base + stride0 * (idx + 1))]
  | .halt => padTo stride0 [.jump finalPC]
  | .qop qo =>
    let pc := base + stride0 * idx
    padTo stride0 ((qopBranch0Code qo).assemble pc ++ [.jump (base + stride0 * (idx + 1))])

/-- Compile one source quantum instruction into a fixed-stride `stride1` Branch-1 block. -/
@[expose] def compileBlock1 (base finalPC idx : ℕ) :
    QuantumInstr .standard r → Program .standard (r + 12)
  | .op o =>
    let pc := base + stride1 * idx
    padTo stride1 ((liftClassicalOp o).assemble pc ++ [.jump (base + stride1 * (idx + 1))])
  | .jump target => padTo stride1 [.jump (base + stride1 * target)]
  | .branch cond target =>
    padTo stride1 [.branch (liftCond12 cond) (base + stride1 * target),
      .jump (base + stride1 * (idx + 1))]
  | .halt => padTo stride1 [.jump finalPC]
  | .qop qo =>
    let pc := base + stride1 * idx
    match qo with
    | .hadamard _ | .condHadamard _ _ =>
      padTo stride1 ((branch1FlipCode r).assemble pc ++ [.jump (base + stride1 * (idx + 1))])
    | _ => padTo stride1 [.jump (base + stride1 * (idx + 1))]

@[local simp]
private theorem length_compileBlock0 (base finalPC idx : ℕ) (ins : QuantumInstr .standard r) :
    (compileBlock0 base finalPC idx ins).length = stride0 := by
  cases ins with
  | op o =>
    have hle := liftClassicalOp_size_le o
    exact length_padTo (by
      simp only [List.length_append, Code.length_assemble, List.length_singleton, stride1, stride0]
        at hle ⊢
      omega)
  | jump _ | branch _ _ | halt => exact length_padTo (by simp [stride0])
  | qop qo =>
    exact length_padTo (by
      simpa only [List.length_append, Code.length_assemble, List.length_singleton] using
        qopBranch0Code_size_le qo)

@[local simp]
private theorem length_compileBlock1 (base finalPC idx : ℕ) (ins : QuantumInstr .standard r) :
    (compileBlock1 base finalPC idx ins).length = stride1 := by
  cases ins with
  | op o =>
    exact length_padTo (by
      simpa only [List.length_append, Code.length_assemble, List.length_singleton] using
        liftClassicalOp_size_le o)
  | jump _ | branch _ _ | halt => exact length_padTo (by simp [stride1])
  | qop qo =>
    cases qo <;> exact length_padTo (by
      simp only [List.length_append, Code.length_assemble, List.length_singleton]
      first | exact branch1FlipCode_size_le | simp [stride1])

/-- Entry PC of the compiled Branch-0 region. -/
@[expose] def b0Start : ℕ := 13
/-- Entry PC of the Branch-0 finalization epilogue for a program of length `L`. -/
@[expose] def b0Final (L : ℕ) : ℕ := b0Start + stride0 * L
/-- Entry PC of the compiled Branch-1 region for a program of length `L`. -/
@[expose] def b1Start (L : ℕ) : ℕ := b0Final L + 13
/-- Entry PC of the Branch-1 finalization epilogue for a program of length `L`. -/
@[expose] def b1Final (L : ℕ) : ℕ := b1Start L + stride1 * L

private def compileIndexed (f : ℕ → QuantumInstr .standard r → Program .standard (r + 12)) :
    ℕ → QuantumProgram .standard r → Program .standard (r + 12)
  | _, [] => []
  | idx, ins :: rest => f idx ins ++ compileIndexed f (idx + 1) rest

/-- Assembled setup and branch-dispatch header of `compileVMW`. -/
@[expose] def vmwSetup (r L : ℕ) : Program .standard (r + 12) :=
  (setupCode r).assemble 0 ++
    [Instr.branch (.eq (rTmp0 r) (rOne r)) (b1Start L), Instr.jump b0Start]

/-- Assembled Branch-0 final readout and halt epilogue of `compileVMW`. -/
@[expose] def vmwFin0 (r L : ℕ) : Program .standard (r + 12) :=
  (final0Code r).assemble (b0Final L) ++ [Instr.halt (rTmp2 r)]

/-- Assembled Branch-1 final readout and halt epilogue of `compileVMW`. -/
@[expose] def vmwFin1 (r L : ℕ) : Program .standard (r + 12) :=
  (final1Code r).assemble (b1Final L) ++ [Instr.halt (rTmp2 r)]

/-- Compiled two-branch randomized Word-RAM simulator for `Q : QuantumProgram .standard r`. -/
@[irreducible]
def compileVMW (Q : QuantumProgram .standard r) : Program .standard (r + 12) :=
  let L := Q.length
  vmwSetup r L ++ compileIndexed (compileBlock0 b0Start (b0Final L)) 0 Q ++
    vmwFin0 r L ++ compileIndexed (compileBlock1 (b1Start L) (b1Final L)) 0 Q ++ vmwFin1 r L

@[local simp]
private theorem length_compileIndexed {stride : ℕ}
    {f : ℕ → QuantumInstr .standard r → Program .standard (r + 12)}
    (hf : ∀ idx ins, (f idx ins).length = stride) (start : ℕ) (Q : QuantumProgram .standard r) :
    (compileIndexed f start Q).length = stride * Q.length := by
  induction Q generalizing start with
  | nil => simp [compileIndexed]
  | cons ins rest ih =>
    simp only [compileIndexed, List.length_append, hf, ih, List.length_cons]
    ring

private theorem contains_compileIndexed {stride : ℕ}
    {f : ℕ → QuantumInstr .standard r → Program .standard (r + 12)}
    (hf : ∀ idx ins, (f idx ins).length = stride) (start idx : ℕ)
    (Q : QuantumProgram .standard r) {ins : QuantumInstr .standard r} (hget : Q[idx]? = some ins) :
    (compileIndexed f start Q).Contains (stride * idx) (f (start + idx) ins) := by
  induction Q generalizing start idx with
  | nil => simp at hget
  | cons a rest ih =>
    cases idx with
    | zero =>
      cases Option.some.inj hget
      exact ⟨[], compileIndexed f (start + 1) rest, by simp [compileIndexed], by simp⟩
    | succ idx =>
      obtain ⟨pre, post, hrest, hlen⟩ := ih (start + 1) idx hget
      refine ⟨f start a ++ pre, post, ?_, ?_⟩
      · have hidx : start + 1 + idx = start + (idx + 1) := by omega
        simp only [compileIndexed, hrest, List.append_assoc, hidx]
      · simp only [List.length_append, hf, hlen]
        ring

private theorem contains_prepend {p₁ p₂ q : Program .standard (r + 12)} {base k : ℕ}
    (h : p₂.Contains base q) (hk : p₁.length + base = k) : (p₁ ++ p₂).Contains k q := by
  obtain ⟨pre, post, rfl, rfl⟩ := h
  exact ⟨p₁ ++ pre, post, by simp [List.append_assoc], by simp [← hk]⟩

private theorem contains_append {p₁ p₂ q : Program .standard (r + 12)} {base : ℕ}
    (h : p₁.Contains base q) : (p₁ ++ p₂).Contains base q := by
  obtain ⟨pre, post, rfl, rfl⟩ := h
  exact ⟨pre, post ++ p₂, by simp [List.append_assoc], rfl⟩

@[local simp]
private theorem length_vmwSetup (r L : ℕ) : (vmwSetup r L).length = b0Start := by
  simp [vmwSetup, b0Start, Code.length_assemble, setupCode_size]

@[local simp]
private theorem length_vmwFin0 (r L : ℕ) : (vmwFin0 r L).length = 13 := by
  simp [vmwFin0, Code.length_assemble, final0Code_size]

/-- `compileVMW Q` begins at PC `0` with `vmwSetup`. -/
theorem compileVMW_contains_setup (Q : QuantumProgram .standard r) :
    (compileVMW Q).Contains 0 (vmwSetup r Q.length) := by
  unfold compileVMW
  exact contains_append (contains_append (contains_append (contains_append
    (Program.Contains.self _))))

/-- Instruction `idx` of `Q` is compiled at `b0Start + stride0 * idx` in Branch 0. -/
theorem compileVMW_contains_block0 (Q : QuantumProgram .standard r) {idx : ℕ}
    {ins : QuantumInstr .standard r} (hget : Q[idx]? = some ins) :
    (compileVMW Q).Contains (b0Start + stride0 * idx)
      (compileBlock0 b0Start (b0Final Q.length) idx ins) := by
  unfold compileVMW
  have h := contains_compileIndexed (length_compileBlock0 b0Start (b0Final Q.length)) 0 idx Q hget
  rw [Nat.zero_add] at h
  exact contains_append (contains_append (contains_append (contains_prepend h (by simp))))

/-- `compileVMW Q` places the Branch-0 epilogue at `b0Final Q.length`. -/
theorem compileVMW_contains_fin0 (Q : QuantumProgram .standard r) :
    (compileVMW Q).Contains (b0Final Q.length) (vmwFin0 r Q.length) := by
  unfold compileVMW
  exact contains_append (contains_append
    (contains_prepend (Program.Contains.self _) (by simp [b0Final])))

/-- Instruction `idx` of `Q` is compiled at `b1Start Q.length + stride1 * idx` in Branch 1. -/
theorem compileVMW_contains_block1 (Q : QuantumProgram .standard r) {idx : ℕ}
    {ins : QuantumInstr .standard r} (hget : Q[idx]? = some ins) :
    (compileVMW Q).Contains (b1Start Q.length + stride1 * idx)
      (compileBlock1 (b1Start Q.length) (b1Final Q.length) idx ins) := by
  unfold compileVMW
  have h := contains_compileIndexed
    (length_compileBlock1 (b1Start Q.length) (b1Final Q.length)) 0 idx Q hget
  rw [Nat.zero_add] at h
  exact contains_append (contains_prepend h (by simp [b1Start, b0Final, Nat.add_assoc]))

/-- `compileVMW Q` places the Branch-1 epilogue at `b1Final Q.length`. -/
theorem compileVMW_contains_fin1 (Q : QuantumProgram .standard r) :
    (compileVMW Q).Contains (b1Final Q.length) (vmwFin1 r Q.length) := by
  unfold compileVMW
  exact contains_prepend (Program.Contains.self _)
    (by simp [b1Final, b1Start, b0Final, Nat.add_assoc])

/-! ### Simulation invariants and width arithmetic -/

/-- Total write footprint of the simulator: classical writes `W` plus the two high qubit blocks of
size `q`. -/
@[expose] def vmwWriteSet (w q : ℕ) (W : Finset ℕ) : Finset ℕ :=
  W ∪ (Finset.range q).image (2 ^ (w - 1) + ·) ∪
    (Finset.range q).image (2 ^ (w - 1) + 2 ^ (w - 2) + ·)

/-- The simulator writes at most `W.card + 2 * q` distinct memory words. -/
theorem card_vmwWriteSet_le (w q : ℕ) (W : Finset ℕ) :
    (vmwWriteSet w q W).card ≤ W.card + 2 * q := by
  have h1 := Finset.card_union_le (W ∪ (Finset.range q).image (2 ^ (w - 1) + ·))
    ((Finset.range q).image (2 ^ (w - 1) + 2 ^ (w - 2) + ·))
  have h2 := Finset.card_union_le W ((Finset.range q).image (2 ^ (w - 1) + ·))
  have h3 := Finset.card_image_le (s := Finset.range q) (f := (2 ^ (w - 1) + ·))
  have h4 := Finset.card_image_le (s := Finset.range q) (f := (2 ^ (w - 1) + 2 ^ (w - 2) + ·))
  simp only [Finset.card_range] at h3 h4
  change (W ∪ _ ∪ _).card ≤ _
  omega

/-- Encoding invariant for an active pair-of-paths state `(x, x', σ)` inside simulator data `d`. -/
structure AlivePairMatch (w q : ℕ) (x x' : Fin q → Bool) (σ : Bool)
    (d : Data (r + 12)) : Prop where
  /-- Active flag register holds `1`. -/
  reg_alive : d.regs (rAlive r) = 1
  /-- Parity sign register holds `σ.toNat`. -/
  reg_sign : d.regs (rSign r) = σ.toNat
  /-- First qubit copy `x` is stored at addresses `2 ^ (w - 1) + j`. -/
  mem_x : ∀ j : Fin q, j.val < 2 ^ (w - 2) → d.mem (2 ^ (w - 1) + j.val) = (x j).toNat
  /-- Second qubit copy `x'` is stored at addresses `2 ^ (w - 1) + 2 ^ (w - 2) + j`. -/
  mem_x' : ∀ j : Fin q, j.val < 2 ^ (w - 2) →
    d.mem (2 ^ (w - 1) + 2 ^ (w - 2) + j.val) = (x' j).toNat
  /-- Qubit indices `≥ 2 ^ (w - 2)` in `x` are never addressed and stay `false`. -/
  high_x : ∀ j : Fin q, 2 ^ (w - 2) ≤ j.val → x j = false
  /-- Qubit indices `≥ 2 ^ (w - 2)` in `x'` are never addressed and stay `false`. -/
  high_x' : ∀ j : Fin q, 2 ^ (w - 2) ≤ j.val → x' j = false
  /-- Difference counter register holds `|{j : Fin q | x j ≠ x' j}|`. -/
  reg_diff : d.regs (rDiff r) = (Finset.univ.filter fun j : Fin q => x j ≠ x' j).card

/-- Branch-0 simulation invariant relating classical controller data `d_cl` and pair state `st` to
simulator Word-RAM data `d`. -/
structure SimInv0 (w q : ℕ) (d_cl : Data r) (st : PairState q) (d : Data (r + 12)) :
    Prop where
  /-- Classical registers match `d_cl`. -/
  regs_orig : ∀ i : Fin r, d.regs (regOrig i) = d_cl.regs i
  /-- Low memory `< 2 ^ (w - 2)` matches `d_cl`. -/
  mem_low : ∀ a < 2 ^ (w - 2), d.mem a = d_cl.mem a
  /-- Constant register `rOne` holds `1`. -/
  reg_one : d.regs (rOne r) = 1
  /-- Base register `rBase1` holds `2 ^ (w - 1)`. -/
  reg_base1 : d.regs (rBase1 r) = 2 ^ (w - 1)
  /-- Base register `rBase2` holds `2 ^ (w - 1) + 2 ^ (w - 2)`. -/
  reg_base2 : d.regs (rBase2 r) = 2 ^ (w - 1) + 2 ^ (w - 2)
  /-- Pair-of-paths state `st` is faithfully represented in `d`. -/
  pair_match :
    match st with
    | .dead => d.regs (rAlive r) = 0
    | .alive x x' σ => AlivePairMatch w q x x' σ d

/-- Branch-1 simulation invariant relating classical controller data `d_cl` and alive flag `alive`
to simulator Word-RAM data `d`. -/
structure SimInv1 (w : ℕ) (d_cl : Data r) (alive : Bool) (d : Data (r + 12)) : Prop where
  /-- Classical registers match `d_cl`. -/
  regs_orig : ∀ i : Fin r, d.regs (regOrig i) = d_cl.regs i
  /-- Low memory `< 2 ^ (w - 2)` matches `d_cl`. -/
  mem_low : ∀ a < 2 ^ (w - 2), d.mem a = d_cl.mem a
  /-- Constant register `rOne` holds `1`. -/
  reg_one : d.regs (rOne r) = 1
  /-- Active flag register holds `alive.toNat`. -/
  reg_alive : d.regs (rAlive r) = alive.toNat

private theorem SimInv0.of_regs_eq {w q : ℕ} {d_cl d_cl' : Data r} {st : PairState q}
    {d d' : Data (r + 12)} (hinv : SimInv0 w q d_cl st d)
    (horig : ∀ i : Fin r, d'.regs (regOrig i) = d_cl'.regs i)
    (hlow : ∀ a < 2 ^ (w - 2), d'.mem a = d_cl'.mem a)
    (hhigh : ∀ a, 2 ^ (w - 1) ≤ a → d'.mem a = d.mem a)
    (hctrl : ∀ k : Fin (r + 12), r ≤ k.val → k.val < r + 6 → d'.regs k = d.regs k) :
    SimInv0 w q d_cl' st d' := by
  refine ⟨horig, hlow,
    (hctrl _ (by simp [rOne]) (by simp [rOne])).trans hinv.reg_one,
    (hctrl _ (by simp [rBase1]) (by simp [rBase1])).trans hinv.reg_base1,
    (hctrl _ (by simp [rBase2]) (by simp [rBase2])).trans hinv.reg_base2, ?_⟩
  cases st with
  | dead => exact (hctrl _ (by simp [rAlive]) (by simp [rAlive])).trans hinv.pair_match
  | alive x x' σ =>
    have hm := hinv.pair_match
    exact ⟨(hctrl _ (by simp [rAlive]) (by simp [rAlive])).trans hm.reg_alive,
      (hctrl _ (by simp [rSign]) (by simp [rSign])).trans hm.reg_sign,
      fun j hj => (hhigh _ (Nat.le_add_right _ _)).trans (hm.mem_x j hj),
      fun j hj => (hhigh _ (by omega)).trans (hm.mem_x' j hj),
      hm.high_x, hm.high_x',
      (hctrl _ (by simp [rDiff]) (by simp [rDiff])).trans hm.reg_diff⟩

/-- Writing any scratch register `t` with `r + 6 ≤ t.val` preserves `SimInv0`. -/
theorem SimInv0.set_tmp {w q : ℕ} {d_cl : Data r} {st : PairState q} {d : Data (r + 12)}
    (hinv : SimInv0 w q d_cl st d) {t : Fin (r + 12)} (ht : r + 6 ≤ t.val) (v : ℕ) :
    SimInv0 w q d_cl st (d.set t v) :=
  hinv.of_regs_eq
    (fun i => (set_regs_of_val_ne (by simp only [regOrig, Fin.val_castAdd]; omega)).trans
      (hinv.regs_orig i))
    hinv.mem_low (fun _ _ => rfl) (fun _ _ hk => set_regs_of_val_ne (by omega))

private theorem SimInv0.set_orig {w q : ℕ} {d_cl : Data r} {st : PairState q} {d : Data (r + 12)}
    (hinv : SimInv0 w q d_cl st d) (dst : Fin r) (v : ℕ) :
    SimInv0 w q (d_cl.set dst v) st (d.set (regOrig dst) v) :=
  hinv.of_regs_eq
    (fun i => by
      by_cases hi : i = dst
      · subst hi
        simp [Data.set]
      · rw [set_regs_of_val_ne (fun h => hi (Fin.ext h)), hinv.regs_orig i, Data.set_regs,
          Function.update_of_ne hi])
    hinv.mem_low (fun _ _ => rfl)
    (fun _ hk _ => set_regs_of_val_ne (by simp only [regOrig, Fin.val_castAdd]; omega))

/-- Setting `rAlive` to `0` transitions `SimInv0` to `.dead`. -/
theorem SimInv0.set_dead {w q : ℕ} {d_cl : Data r} {st : PairState q} {d : Data (r + 12)}
    (hinv : SimInv0 w q d_cl st d) : SimInv0 w q d_cl .dead (d.set (rAlive r) 0) :=
  ⟨fun i => by rw [set_regs_ne (regOrig _) (rAlive r), hinv.regs_orig i],
   hinv.mem_low,
   by rw [set_regs_ne (rOne r) (rAlive r), hinv.reg_one],
   by rw [set_regs_ne (rBase1 r) (rAlive r), hinv.reg_base1],
   by rw [set_regs_ne (rBase2 r) (rAlive r), hinv.reg_base2], by simp [Data.set]⟩

/-- Updating `rSign` to `τ.toNat` updates the sign component of an active `SimInv0`. -/
theorem SimInv0.set_sign {w q : ℕ} {d_cl : Data r} {x x' : Fin q → Bool} {σ τ : Bool}
    {d : Data (r + 12)} (hinv : SimInv0 w q d_cl (.alive x x' σ) d) :
    SimInv0 w q d_cl (.alive x x' τ) (d.set (rSign r) τ.toNat) :=
  ⟨fun i => by rw [set_regs_ne (regOrig _) (rSign r), hinv.regs_orig i],
   hinv.mem_low,
   by rw [set_regs_ne (rOne r) (rSign r), hinv.reg_one],
   by rw [set_regs_ne (rBase1 r) (rSign r), hinv.reg_base1],
   by rw [set_regs_ne (rBase2 r) (rSign r), hinv.reg_base2],
   ⟨by rw [set_regs_ne (rAlive r) (rSign r), hinv.pair_match.reg_alive],
    by simp [Data.set], hinv.pair_match.mem_x, hinv.pair_match.mem_x',
    hinv.pair_match.high_x, hinv.pair_match.high_x',
    by rw [set_regs_ne (rDiff r) (rSign r), hinv.pair_match.reg_diff]⟩⟩

/-- Writing any scratch register `t` with `r + 6 ≤ t.val` preserves `SimInv1`. -/
theorem SimInv1.set_tmp {w : ℕ} {d_cl : Data r} {alive : Bool} {d : Data (r + 12)}
    (hinv : SimInv1 w d_cl alive d) {t : Fin (r + 12)} (ht : r + 6 ≤ t.val) (v : ℕ) :
    SimInv1 w d_cl alive (d.set t v) :=
  ⟨fun i => (set_regs_of_val_ne (by simp only [regOrig, Fin.val_castAdd]; omega)).trans
      (hinv.regs_orig i),
   hinv.mem_low,
   (set_regs_of_val_ne (by simp only [rOne]; omega)).trans hinv.reg_one,
   (set_regs_of_val_ne (by simp only [rAlive]; omega)).trans hinv.reg_alive⟩

private theorem SimInv1.set_orig {w : ℕ} {d_cl : Data r} {alive : Bool} {d : Data (r + 12)}
    (hinv : SimInv1 w d_cl alive d) (dst : Fin r) (v : ℕ) :
    SimInv1 w (d_cl.set dst v) alive (d.set (regOrig dst) v) :=
  ⟨fun i => by
     by_cases hi : i = dst
     · subst hi
       simp [Data.set]
     · rw [set_regs_of_val_ne (fun h => hi (Fin.ext h)), hinv.regs_orig i, Data.set_regs,
         Function.update_of_ne hi],
   hinv.mem_low,
   (set_regs_of_val_ne (by simp only [rOne, regOrig, Fin.val_castAdd]; omega)).trans hinv.reg_one,
   (set_regs_of_val_ne (by simp only [rAlive, regOrig, Fin.val_castAdd]; omega)).trans
     hinv.reg_alive⟩

/-- Setting `rAlive` to `0` transitions `SimInv1` to `alive = false`. -/
theorem SimInv1.set_dead {w : ℕ} {d_cl : Data r} {alive : Bool} {d : Data (r + 12)}
    (hinv : SimInv1 w d_cl alive d) : SimInv1 w d_cl false (d.set (rAlive r) 0) :=
  ⟨fun i => by rw [set_regs_ne (regOrig _) (rAlive r), hinv.regs_orig i],
   hinv.mem_low,
   by rw [set_regs_ne (rOne r) (rAlive r), hinv.reg_one], by simp [Data.set]⟩

private theorem diff_update_eq {q : ℕ} (x x' : Fin q → Bool) (idx : Fin q) (a' b' : Bool) :
    ((Finset.univ.filter fun j : Fin q => x j ≠ x' j).card - (x idx ^^ x' idx).toNat) +
      (a' ^^ b').toNat =
    (Finset.univ.filter fun j : Fin q =>
      Function.update x idx a' j ≠ Function.update x' idx b' j).card := by
  have hsplit (f g : Fin q → Bool) :
      (Finset.univ.filter fun j : Fin q => f j ≠ g j).card =
        ((Finset.univ.filter fun j : Fin q => f j ≠ g j).erase idx).card +
          (f idx ^^ g idx).toNat := by
    by_cases h : f idx = g idx
    · simp [h, Finset.erase_eq_of_notMem]
    · have hmem : idx ∈ Finset.univ.filter fun j : Fin q => f j ≠ g j :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      have hxor : (f idx ^^ g idx).toNat = 1 := by
        cases hf : f idx <;> cases hg : g idx <;> simp_all
      rw [hxor, Finset.card_erase_add_one hmem]
  have herase :
      (Finset.univ.filter fun j : Fin q => x j ≠ x' j).erase idx =
      (Finset.univ.filter fun j : Fin q =>
        Function.update x idx a' j ≠ Function.update x' idx b' j).erase idx := by
    ext j
    by_cases hj : j = idx <;> simp [hj, Function.update_of_ne]
  have h1 := hsplit x x'
  have h2 := hsplit (Function.update x idx a') (Function.update x' idx b')
  simp only [Function.update_self, ← herase] at h2
  omega

private theorem card_diff_le_pow {w q : ℕ} (x x' : Fin q → Bool)
    (hhi : ∀ j : Fin q, 2 ^ (w - 2) ≤ j.val → x j = false)
    (hhi' : ∀ j : Fin q, 2 ^ (w - 2) ≤ j.val → x' j = false) :
    (Finset.univ.filter fun j : Fin q => x j ≠ x' j).card ≤ 2 ^ (w - 2) := by
  have hsub : (Finset.univ.filter fun j : Fin q => x j ≠ x' j).image Fin.val ⊆
      Finset.range (2 ^ (w - 2)) := by
    intro n hn
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
    rw [Finset.mem_range]
    by_contra hge
    exact (Finset.mem_filter.mp hj).2 ((hhi j (by omega)).trans (hhi' j (by omega)).symm)
  simpa only [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] using
    Finset.card_le_card hsub

private theorem two_pow_decomp {w : ℕ} (hw : 2 ≤ w) :
    2 ^ (w - 1) + 2 ^ (w - 2) + 2 ^ (w - 2) = 2 ^ w := by
  obtain ⟨k, rfl⟩ : ∃ k, w = k + 2 := ⟨w - 2, by omega⟩
  simp only [Nat.add_sub_cancel, show k + 2 - 1 = k + 1 from by omega, pow_succ]
  ring

/-- Base address `2 ^ (w - 1) + 2 ^ (w - 2)` fits in `w` bits when `w ≥ 2`. -/
theorem two_pow_sub_two_add_lt {w : ℕ} (hw : 2 ≤ w) :
    2 ^ (w - 1) + 2 ^ (w - 2) < 2 ^ w := by
  have hdecomp := two_pow_decomp hw
  have hpos : 0 < 2 ^ (w - 2) := Nat.two_pow_pos _
  omega

/-- Addresses in the first qubit block `2 ^ (w - 1) + j` fit in `w` bits for `j < 2 ^ (w - 2)`. -/
theorem fits_base1_add {w j : ℕ} (hw : 1 ≤ w) (hj : j < 2 ^ (w - 2)) :
    Fits w (2 ^ (w - 1) + j) := by
  have hle : 2 ^ (w - 2) ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right Nat.two_pos (by omega)
  have h2 : 2 ^ (w - 1) + 2 ^ (w - 1) = 2 ^ w := by
    obtain ⟨k, rfl⟩ : ∃ k, w = k + 1 := ⟨w - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ]
    ring
  exact show 2 ^ (w - 1) + j < 2 ^ w by omega

/-- Addresses in the second qubit block `2 ^ (w - 1) + 2 ^ (w - 2) + j` fit in `w` bits for
`j < 2 ^ (w - 2)`. -/
theorem fits_base2_add {w j : ℕ} (hw : 2 ≤ w) (hj : j < 2 ^ (w - 2)) :
    Fits w (2 ^ (w - 1) + 2 ^ (w - 2) + j) :=
  Nat.lt_of_lt_of_eq (Nat.add_lt_add_left hj _) (two_pow_decomp hw)

/-- Bitwise XOR of `Bool.toNat` equals `(a ^^ b).toNat`. -/
theorem bool_xor_toNat (a b : Bool) : a.toNat ^^^ b.toNat = (a ^^ b).toNat := by
  cases a <;> cases b <;> decide

/-- Constant-`0` write executes in `1` step with empty write footprint. -/
theorem exec_const_zero {w : ℕ} {W : Finset ℕ} (dst : Fin r) (d : Data r) :
    ExecRandInW w W (.op (.const dst 0)) d (pure (d.set dst 0, 1)) :=
  .op (by simp [Op.eval, Data.put_of_fits (fits_zero w)]) (by simp [Op.probes, Probe.writes])

/-- `noopCode` preserves `d` in `1` step with empty write footprint. -/
theorem exec_noop {w : ℕ} {W : Finset ℕ} (d : Data (r + 12)) :
    ExecRandInW w W (noopCode r) d (pure (d, 1)) :=
  .op (by simp [Op.eval, Data.set]) (by simp [Op.probes, Probe.writes])

/-! ### Bit-pair update and lifted classical operation execution -/

/-- Execute `updateBitCode` to write `(a', b')` to qubit `idx` in both copies and maintain
`rDiff` under `SimInv0`. -/
theorem exec_updateBitCode {w q : ℕ} (hw : 2 ≤ w) {W : Finset ℕ}
    {d_cl : Data r} {x x' : Fin q → Bool} {σ : Bool} {d : Data (r + 12)}
    (hinv : SimInv0 w q d_cl (.alive x x' σ) d)
    {idx : Fin q} (hidx : idx.val < 2 ^ (w - 2)) (a' b' : Bool)
    (ht0 : d.regs (rTmp0 r) = (x idx).toNat) (ht1 : d.regs (rTmp1 r) = (x' idx).toNat)
    (ht2 : d.regs (rTmp2 r) = a'.toNat) (ht3 : d.regs (rTmp3 r) = b'.toNat)
    (ht4 : d.regs (rTmp4 r) = 2 ^ (w - 1) + idx.val)
    (ht5 : d.regs (rTmp5 r) = 2 ^ (w - 1) + 2 ^ (w - 2) + idx.val) :
    ∃ d', ExecRandInW w (vmwWriteSet w q W) (updateBitCode r) d (pure (d', 6)) ∧
      SimInv0 w q d_cl (.alive (Function.update x idx a') (Function.update x' idx b') σ) d' := by
  have hm := hinv.pair_match
  -- Step through the 6 instructions: two stores, two XORs, and subtract/add on `rDiff`.
  let d1 := d.write (d.regs (rTmp4 r)) (d.regs (rTmp2 r))
  let d2 := d1.write (d1.regs (rTmp5 r)) (d1.regs (rTmp3 r))
  let d3 := d2.set (rTmp0 r) (x idx ^^ x' idx).toNat
  let d4 := d3.set (rTmp2 r) (a' ^^ b').toNat
  let d5 := d4.set (rDiff r) (d.regs (rDiff r) - (x idx ^^ x' idx).toNat)
  let d6 := d5.set (rDiff r) ((d.regs (rDiff r) - (x idx ^^ x' idx).toNat) + (a' ^^ b').toNat)
  have hsub : d.regs (rDiff r) - (x idx ^^ x' idx).toNat ≤ 2 ^ (w - 2) :=
    (Nat.sub_le _ _).trans (hm.reg_diff ▸ card_diff_le_pow x x' hm.high_x hm.high_x')
  have hlt_w : Fits w (2 ^ (w - 1) + 2 ^ (w - 2)) := two_pow_sub_two_add_lt hw
  have hs1 : ExecRandInW w (vmwWriteSet w q W) (.op (.store (rTmp4 r) (rTmp2 r)))
      d (pure (d1, 1)) :=
    .op rfl (by simp [Op.probes, Probe.writes, ht4, vmwWriteSet, idx.isLt])
  have hs2 : ExecRandInW w (vmwWriteSet w q W) (.op (.store (rTmp5 r) (rTmp3 r)))
      d1 (pure (d2, 1)) :=
    .op rfl (by simp [Op.probes, Probe.writes, d1, ht5, vmwWriteSet, idx.isLt])
  have hs3 : ExecRandInW w (vmwWriteSet w q W) (.op (.bin .xor (rTmp0 r) (rTmp0 r) (rTmp1 r)))
      d2 (pure (d3, 1)) :=
    exec_bin (by simp [d2, d1, ht0, ht1, bool_xor_toNat])
      ((fits_one (by omega)).of_le (Bool.toNat_le _))
  have hs4 : ExecRandInW w (vmwWriteSet w q W) (.op (.bin .xor (rTmp2 r) (rTmp2 r) (rTmp3 r)))
      d3 (pure (d4, 1)) :=
    exec_bin (by
      simp only [BinOp.eval, d3, set_regs_ne (rTmp2 r) (rTmp0 r),
        set_regs_ne (rTmp3 r) (rTmp0 r), d2, d1, Data.write_regs, ht2, ht3, bool_xor_toNat])
      ((fits_one (by omega)).of_le (Bool.toNat_le _))
  have hs5 : ExecRandInW w (vmwWriteSet w q W) (.op (.bin .sub (rDiff r) (rDiff r) (rTmp0 r)))
      d4 (pure (d5, 1)) :=
    exec_bin (by update_simp [d4, d3, d2, d1, rDiff, rTmp0, rTmp2])
      (hlt_w.of_le (hsub.trans (Nat.le_add_left _ _)))
  have hs6 : ExecRandInW w (vmwWriteSet w q W) (.op (.bin .add (rDiff r) (rDiff r) (rTmp2 r)))
      d5 (pure (d6, 1)) :=
    exec_bin (by update_simp [d5, d4, rDiff, rTmp2])
      (hlt_w.of_le (by
        have := Bool.toNat_le (a' ^^ b')
        have : 1 ≤ 2 ^ (w - 1) := Nat.one_le_two_pow
        omega))
  refine ⟨d6, by simpa only [updateBitCode, seqCodes] using
    hs1.seq_pure_pure (hs2.seq_pure_pure (hs3.seq_pure_pure (hs4.seq_pure_pure
      (hs5.seq_pure_pure hs6)))), ?_⟩
  -- Re-establish `SimInv0` on `d6`: low memory is untouched, both qubit blocks update at `idx`,
  -- and `rDiff` updates by `diff_update_eq`.
  have hpow : 2 ^ (w - 2) ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right Nat.two_pos (by omega)
  have hmem6 : d6.mem = Function.update
      (Function.update d.mem (2 ^ (w - 1) + idx.val) a'.toNat)
      (2 ^ (w - 1) + 2 ^ (w - 2) + idx.val) b'.toNat := by
    simp [d6, d5, d4, d3, d2, d1, ht2, ht3, ht4, ht5]
  have hreg : ∀ reg : Fin (r + 12), reg.val < r + 5 → d6.regs reg = d.regs reg := fun reg hlt => by
    update_simp [d6, d5, d4, d3, d2, d1, rDiff, rTmp2, rTmp0]
  refine ⟨fun i =>
      (hreg _ (by simp only [regOrig, Fin.val_castAdd]; omega)).trans (hinv.regs_orig i),
    fun a ha => by
      rw [hmem6]
      update_simp using hinv.mem_low a ha,
    (hreg _ (by simp [rOne])).trans hinv.reg_one,
    (hreg _ (by simp [rBase1])).trans hinv.reg_base1,
    (hreg _ (by simp [rBase2])).trans hinv.reg_base2,
    ⟨(hreg _ (by simp [rAlive])).trans hm.reg_alive,
     (hreg _ (by simp [rSign])).trans hm.reg_sign,
     fun j hj => by
       have hpos : 0 < 2 ^ (w - 2) := Nat.two_pow_pos _
       rw [hmem6]
       by_cases hji : j = idx
       · subst hji
         update_simp
       · have : j.val ≠ idx.val := Fin.val_ne_of_ne hji
         update_simp using hm.mem_x j hj,
     fun j hj => by
       rw [hmem6]
       by_cases hji : j = idx
       · subst hji
         update_simp
       · have : j.val ≠ idx.val := Fin.val_ne_of_ne hji
         update_simp using hm.mem_x' j hj,
     fun j hj => by
       have : j ≠ idx := fun h => absurd (h ▸ hj) (not_le.mpr hidx)
       update_simp using hm.high_x j hj,
     fun j hj => by
       have : j ≠ idx := fun h => absurd (h ▸ hj) (not_le.mpr hidx)
       update_simp using hm.high_x' j hj,
     by simp only [d6, Data.set_regs, Function.update_self, hm.reg_diff]
        exact diff_update_eq x x' idx a' b'⟩⟩

private theorem SimInv0.write_low {w q : ℕ} {d_cl : Data r} {st : PairState q}
    {d : Data (r + 12)} (hinv : SimInv0 w q d_cl st d) {addr : ℕ} (hlt : addr < 2 ^ (w - 2))
    (v : ℕ) : SimInv0 w q (d_cl.write addr v) st (d.write addr v) := by
  have hpow : 2 ^ (w - 2) ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right Nat.two_pos (by omega)
  exact hinv.of_regs_eq hinv.regs_orig
    (fun a ha => by by_cases hae : a = addr <;> simp [Data.write_mem, hae, hinv.mem_low a ha])
    (fun a ha => by rw [Data.write_mem, Function.update_of_ne (by omega)])
    (fun _ _ _ => rfl)

private theorem SimInv1.write_low {w : ℕ} {d_cl : Data r} {alive : Bool} {d : Data (r + 12)}
    (hinv : SimInv1 w d_cl alive d) (addr v : ℕ) :
    SimInv1 w (d_cl.write addr v) alive (d.write addr v) :=
  ⟨hinv.regs_orig,
   fun a ha => by by_cases hae : a = addr <;> simp [Data.write_mem, hae, hinv.mem_low a ha],
   hinv.reg_one, hinv.reg_alive⟩

private theorem exec_width_sub_two {w : ℕ} (hw : 2 ≤ w) {W : Finset ℕ}
    (dst : Fin r) (d : Data (r + 12)) (hfit : Fits w (w - 2)) :
    ExecRandInW w W
      (seqCodes r
        [ .op (.width (rTmp0 r)),
          .op (.const (rTmp1 r) 2),
          .op (.bin .sub (regOrig dst) (rTmp0 r) (rTmp1 r)) ]) d
      (pure (((d.set (rTmp0 r) w).set (rTmp1 r) 2).set (regOrig dst) (w - 2), 3)) :=
  have hs1 : ExecRandInW w W (.op (.width (rTmp0 r))) d (pure (d.set (rTmp0 r) w, 1)) :=
    .op (Op.eval_alu_eq_some.mpr ⟨w, rfl, Nat.lt_two_pow_self, rfl⟩)
      (by simp [Op.width, Op.probes, Probe.writes])
  have hs2 : ExecRandInW w W (.op (.const (rTmp1 r) 2)) (d.set (rTmp0 r) w)
      (pure ((d.set (rTmp0 r) w).set (rTmp1 r) 2, 1)) :=
    .op (by simp [Op.eval, Data.put_of_fits (Fits.mono (by decide : Fits 2 2) hw)])
      (by simp [Op.probes, Probe.writes])
  have hs3 : ExecRandInW w W (.op (.bin .sub (regOrig dst) (rTmp0 r) (rTmp1 r)))
      ((d.set (rTmp0 r) w).set (rTmp1 r) 2)
      (pure (((d.set (rTmp0 r) w).set (rTmp1 r) 2).set (regOrig dst) (w - 2), 1)) :=
    exec_bin (by update_simp [rTmp0, rTmp1]) hfit
  by simpa only [seqCodes] using hs1.seq_pure_pure (hs2.seq_pure_pure hs3)

private theorem exec_liftClassicalOp {w : ℕ} (hw : 2 ≤ w) {W : Finset ℕ}
    {Inv : Data r → Data (r + 12) → Prop}
    (hregs : ∀ {dc d}, Inv dc d → ∀ i : Fin r, d.regs (regOrig i) = dc.regs i)
    (hmem : ∀ {dc d}, Inv dc d → ∀ a < 2 ^ (w - 2), d.mem a = dc.mem a)
    (hset_orig : ∀ {dc d}, Inv dc d → ∀ dst v, Inv (dc.set dst v) (d.set (regOrig dst) v))
    (hset_tmp : ∀ {dc d}, Inv dc d → ∀ {t : Fin (r + 12)}, r + 6 ≤ t.val → ∀ v, Inv dc (d.set t v))
    (hwrite : ∀ {dc d}, Inv dc d → ∀ addr v, addr < 2 ^ (w - 2) →
      Inv (dc.write addr v) (d.write addr v))
    {o : Op .standard r} {d_cl d_cl' : Data r} {d : Data (r + 12)}
    (hb : d_cl.Bounded (w - 2)) (ho : o.eval (w - 2) d_cl = some d_cl')
    (hW : Probe.writes (o.probes d_cl) ⊆ W) (hinv : Inv d_cl d) :
    ∃ (d' : Data (r + 12)) (k : ℕ),
      ExecRandInW w W (liftClassicalOp o) d (pure (d', k)) ∧
      Inv d_cl' d' := by
  cases o with
  | const dst v =>
    obtain ⟨hv, rfl⟩ := Data.put_eq_some.mp ho
    exact ⟨_, 1, .op (by simp [Op.eval, Data.put_of_fits (hv.mono (w' := w) (by omega))])
      (by simp [Op.probes, Probe.writes]), hset_orig hinv dst v⟩
  | copy dst src =>
    cases ho
    exact ⟨_, 1, .op rfl (by simp [Op.probes, Probe.writes]),
      hregs hinv src ▸ hset_orig hinv dst (d_cl.regs src)⟩
  | alu f dst args =>
    cases f with
    | bin bop =>
      obtain ⟨v, hv, hfit, rfl⟩ := Op.eval_alu_eq_some.mp ho
      exact ⟨_, 1, .op (Op.eval_alu_eq_some.mpr ⟨v, by
          simp only [StandardOp.eval,
            show (d.regs ∘ fun k => regOrig (args k)) = d_cl.regs ∘ args from
            funext fun k => hregs hinv (args k)] at hv ⊢
          exact hv,
          hfit.mono (by omega), rfl⟩) (by simp [Op.probes, Probe.writes]), hset_orig hinv dst v⟩
    | width =>
      obtain ⟨v, hv, hfit, rfl⟩ := Op.eval_alu_eq_some.mp ho
      cases Option.some.inj hv
      exact ⟨_, 3, exec_width_sub_two hw dst d (hfit.mono (by omega)),
        hset_orig (hset_tmp (hset_tmp hinv (t := rTmp0 r) (by simp [rTmp0]) w)
          (t := rTmp1 r) (by simp [rTmp1]) 2) dst (w - 2)⟩
  | load dst addr =>
    cases ho
    exact ⟨_, 1, .op rfl (by simp [Op.probes, Probe.writes]), by
      rw [hregs hinv addr, hmem hinv _ (hb.1 addr)]
      exact hset_orig hinv dst (d_cl.mem (d_cl.regs addr))⟩
  | store addr src =>
    cases ho
    exact ⟨_, 1, .op rfl (by simpa only [Op.probes, Probe.writes, hregs hinv addr] using hW), by
      rw [hregs hinv addr, hregs hinv src]
      exact hwrite hinv (d_cl.regs addr) (d_cl.regs src) (hb.1 addr)⟩

/-- Simulate a classical controller operation under `SimInv0`. -/
theorem exec_liftClassicalOp_0 {w q : ℕ} (hw : 2 ≤ w) {W : Finset ℕ}
    {o : Op .standard r} {d_cl d_cl' : Data r} {st : PairState q} {d : Data (r + 12)}
    (hb : d_cl.Bounded (w - 2)) (ho : o.eval (w - 2) d_cl = some d_cl')
    (hW : Probe.writes (o.probes d_cl) ⊆ W) (hinv : SimInv0 w q d_cl st d) :
    ∃ (d' : Data (r + 12)) (k : ℕ),
      ExecRandInW w W (liftClassicalOp o) d (pure (d', k)) ∧
      SimInv0 w q d_cl' st d' :=
  exec_liftClassicalOp hw (Inv := fun dc d => SimInv0 w q dc st d)
    (fun h => h.regs_orig) (fun h => h.mem_low) (fun h => h.set_orig)
    SimInv0.set_tmp (fun h _ v hlt => h.write_low hlt v) hb ho hW hinv

/-- Simulate a classical controller operation under `SimInv1`. -/
theorem exec_liftClassicalOp_1 {w : ℕ} (hw : 2 ≤ w) {W : Finset ℕ}
    {o : Op .standard r} {d_cl d_cl' : Data r} {alive : Bool} {d : Data (r + 12)}
    (hb : d_cl.Bounded (w - 2)) (ho : o.eval (w - 2) d_cl = some d_cl')
    (hW : Probe.writes (o.probes d_cl) ⊆ W) (hinv : SimInv1 w d_cl alive d) :
    ∃ (d' : Data (r + 12)) (k : ℕ),
      ExecRandInW w W (liftClassicalOp o) d (pure (d', k)) ∧
      SimInv1 w d_cl' alive d' :=
  exec_liftClassicalOp hw (Inv := fun dc d => SimInv1 w dc alive d)
    (fun h => h.regs_orig) (fun h => h.mem_low) (fun h => h.set_orig)
    SimInv1.set_tmp (fun h addr v _ => h.write_low addr v) hb ho hW hinv

/-- Peel the first `QuantumStep` off a positive-length `QuantumRunsInSpace` derivation. -/
theorem quantumRunsInSpace_head_elim {w q m : ℕ} {Q : QuantumProgram .standard r}
    {W : Finset ℕ} {s t : State r} {ops : List ChannelOp}
    (h : QuantumRunsInSpace w q Q W s t ops (m + 1)) :
    ∃ u opt ops', QuantumStep w q Q W s u opt ∧
      QuantumRunsInSpace w q Q W u t ops' m ∧ ops = opt.toList ++ ops' := by
  induction m generalizing t ops with
  | zero =>
    cases h with
    | tail hr hs =>
      cases hr
      exact ⟨t, _, [], hs, .refl t, by simp⟩
  | succ m ih =>
    cases h with
    | tail hr hs =>
      obtain ⟨u, opt₁, ops₁, hstep₁, hrest₁, rfl⟩ := ih hr
      exact ⟨u, opt₁, ops₁ ++ _, hstep₁, .tail hrest₁ hs, by simp [List.append_assoc]⟩

end Cslib.Complexity.VMW
