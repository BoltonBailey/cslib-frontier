/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Allocation
public import CslibFrontier.Computability.WordRAM.Function
public import CslibFrontier.Computability.WordRAM.RegisterDispatch
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Deterministic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Foundations.Data.BitString.Counter

import CslibFrontier.Computability.WordRAM.SymbolicExec
public import CslibFrontier.Tactic.WramOmega.Init
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.WramOmega
/-!
# Word RAMs simulate multi-tape Turing machines

A multi-tape Turing machine with a binary alphabet and finitely many states that halts within `t`
steps is simulated by one fixed word-RAM program over `Basis.additive` in `O(t)` instructions,
at every word size whose words hold addresses linear in `t` and the input length. Together with
`Cslib.WordRAM.Program.ComputesInTime.turingComputableInPolyTime_of_width`, this links polynomial
time on the two models. The construction is the usual one, tape cells as memory words and the
finite control as branches, written for the word RAM of `Cslib.WordRAM`; it is not transcribed
from a source.

## Conventions

* **Input.** The input bit string `x` is given as the word list `x.map Bool.toNat`, so
  `State.init` places its length at address `0` and its bits at addresses `1, …, |x|`. The
  simulator reads the input there; it is not copied. The input head of a configuration is shifted
  by one (`Turing.Cfg.inputPos`), so it is the address of the symbol it reads, and the two blank
  cells `0` and `|x| + 1` are recognized by comparisons.
* **Work tapes.** Cell `z` of work tape `i` is the memory cell `tapeAddr k |x| i z`, past the
  input. The two half-tapes `z ≥ 0` and `z < 0` of all `k` tapes are interleaved, so the address
  of cell `z` is linear in `|z|`. A cell holds `0` for a blank and `b.toNat + 1` for a bit `b`, so
  the zeroed memory beyond the input is the blank tape. Each tape keeps the sign of its head and the
  address of its head cell in registers.
* **Control.** The state is a register, with `m` for the halting state. A step reads the input and
  work symbols and dispatches through a finite decision tree on the state and the symbols read; its
  leaves apply fixed actions. The tree is built from the transition function, so the program
  depends only on the machine.
* **Output.** The program returns the output tape read as a little-endian binary number,
  `Cslib.BitString.lsbValue`. A decision `b`, written as `[b]`, gives `b.toNat`; a binary number
  `v`, written as `Nat.bits v`, gives `v`. The output must be shorter than the word size.
* **Cost.** Unit cost per instruction, the final `halt` included. A step costs at most
  `stepCost k m = 3m + 13k + 14` instructions and the whole run at most
  `simTime k m t = 2k + 13 + t (3m + 13k + 16)`.

## Main definitions

* `Cslib.WordRAM.OfTuring.tapeAddr`: the memory address of a work-tape cell.
* `Cslib.WordRAM.OfTuring.actionCodeWith`, `Cslib.WordRAM.OfTuring.stepCodeWith`: action and
  one-step compilers parameterized by an output-tape snippet or action compiler.
* `Cslib.WordRAM.OfTuring.simCode`, `Cslib.WordRAM.OfTuring.simProgram`: the simulator of the
  machine with a given transition function, initial state and numbering of its states.
* `Cslib.WordRAM.OfTuring.TapesRelOn`, `Cslib.WordRAM.OfTuring.Sim`: guarded work-tape
  representation and full configuration representation for the simulator.

## Main results

* `Cslib.WordRAM.OfTuring.setupCode_spec`, `Cslib.WordRAM.OfTuring.actionCodeWith_spec`,
  `Cslib.WordRAM.OfTuring.stepCodeWith_spec`, `Cslib.WordRAM.OfTuring.stepCode_spec`,
  `Cslib.WordRAM.OfTuring.loop_spec_of_step`, `Cslib.WordRAM.OfTuring.loop_spec`: the setup
  represents the initial configuration, one step follows one step of the machine (for either the
  default scalar output or a custom output invariant), and the loop follows the run to its halt.
* `Cslib.WordRAM.Code.not_readsWidth_additive`: no structured program over `Basis.additive` reads
  the word size.
* `Cslib.WordRAM.OfTuring.exec_simCode` gives the full representation of the halting
  configuration, including every work-tape cell, before the final `halt`.
* `Cslib.WordRAM.OfTuring.executes_simProgram`: a halting
  run of `t` steps is simulated by `simCode` within `simTime k m t - 1` instructions (and by
  `simProgram` within `simTime k m t` instructions including the final `halt`), returning the value
  `Cslib.BitString.lsbValue` of the output tape.
* `Turing.MultiTapeTM.ComputableInPolyTime.exists_wordRAM`,
  `Turing.MultiTapeTM.ComputableInPolyTime.exists_wordRAM_nat`: a function computable in polynomial
  time by a Turing machine is computed by a uniform word-RAM program in polynomially many
  instructions, at every word size above a polynomial threshold.
-/

@[expose] public section

namespace Cslib.WordRAM.OfTuring

open Turing

variable {k m : ℕ} {Q : Type}

/-! ## Encodings -/

/-- The code of a tape symbol in a memory cell: `0` for a blank and `b.toNat + 1` for a bit. -/
def symCode : Option Bool → ℕ
  | none => 0
  | some b => b.toNat + 1

/-- The code of a control state, `m` for the halting state. -/
def stateCode (e : Q ≃ Fin m) : Option Q → ℕ
  | none => m
  | some q => e q

theorem stateCode_lt_iff (e : Q ≃ Fin m) (q : Option Q) :
    stateCode e q < m ↔ q.isSome := by
  cases q <;> simp [stateCode]

/-- The half-tape of a cell: `1` for a negative position and `0` otherwise. -/
def sgnOf (z : ℤ) : ℕ := if z < 0 then 1 else 0

/-- The index of a cell in its half-tape. -/
def magOf (z : ℤ) : ℕ := if z < 0 then (-z - 1).toNat else z.toNat

/-- The memory address of cell `z` of work tape `i` of a machine with `k` work tapes, on an input
of length `n`: the half-tapes of all tapes are interleaved past the input. -/
@[wram_arith]
def tapeAddr (k n : ℕ) (i : Fin k) (z : ℤ) : ℕ := n + 1 + 2 * k * magOf z + 2 * i + sgnOf z

theorem sgnOf_le_one (z : ℤ) : sgnOf z ≤ 1 := by unfold sgnOf; split <;> omega

theorem lt_tapeAddr (k n : ℕ) (i : Fin k) (z : ℤ) : n < tapeAddr k n i z := by wram_omega

private theorem two_mul_add_sgnOf_lt (i : Fin k) (z : ℤ) : 2 * (i : ℕ) + sgnOf z < 2 * k := by
  have := sgnOf_le_one z; omega

/-- Distinct cells have distinct addresses. -/
theorem tapeAddr_injective {k n : ℕ} {i j : Fin k} {z z' : ℤ}
    (h : tapeAddr k n i z = tapeAddr k n j z') : i = j ∧ z = z' := by
  unfold tapeAddr at h
  have hi := two_mul_add_sgnOf_lt i z
  have hj := two_mul_add_sgnOf_lt j z'
  have hm : magOf z = magOf z' := by stride_omega
  rw [hm] at h
  have hs := sgnOf_le_one z
  have hs' := sgnOf_le_one z'
  have hij : (i : ℕ) = j := by omega
  refine ⟨Fin.ext hij, ?_⟩
  have hsz : sgnOf z = sgnOf z' := by omega
  unfold sgnOf at hsz
  unfold magOf at hm
  split_ifs at hsz hm <;> omega

theorem tapeAddr_ne {k n : ℕ} {i j : Fin k} {z z' : ℤ} (h : (i, z) ≠ (j, z')) :
    tapeAddr k n i z ≠ tapeAddr k n j z' := fun he => by
  obtain ⟨rfl, rfl⟩ := tapeAddr_injective he
  exact h rfl

/-- An address of a cell at distance at most `d` from the origin. -/
theorem tapeAddr_lt {k n : ℕ} (i : Fin k) {z : ℤ} {d : ℕ} (hz : z.natAbs ≤ d) :
    tapeAddr k n i z < n + 1 + 2 * k * (d + 1) := by
  have hm : magOf z ≤ d := by unfold magOf; split <;> omega
  have := two_mul_add_sgnOf_lt i z
  unfold tapeAddr; stride_omega

/-! ### Moving a head -/

section Moves

variable {n : ℕ} {i : Fin k} {z : ℤ}

theorem tapeAddr_succ_of_nonneg (hz : 0 ≤ z) :
    tapeAddr k n i (z + 1) = tapeAddr k n i z + 2 * k := by
  have hm : magOf (z + 1) = magOf z + 1 := by unfold magOf; split_ifs <;> omega
  have hs : sgnOf (z + 1) = sgnOf z := by unfold sgnOf; split_ifs <;> omega
  unfold tapeAddr; rw [hm, hs, Nat.mul_succ]; omega

theorem tapeAddr_succ_of_lt_neg_one (hz : z < -1) :
    tapeAddr k n i (z + 1) + 2 * k = tapeAddr k n i z := by
  have hm : magOf z = magOf (z + 1) + 1 := by unfold magOf; split_ifs <;> omega
  have hs : sgnOf (z + 1) = sgnOf z := by unfold sgnOf; split_ifs <;> omega
  unfold tapeAddr; rw [hm, hs, Nat.mul_succ]; omega

theorem tapeAddr_pred_of_pos (hz : 0 < z) :
    tapeAddr k n i (z - 1) + 2 * k = tapeAddr k n i z := by
  have hm : magOf z = magOf (z - 1) + 1 := by unfold magOf; split_ifs <;> omega
  have hs : sgnOf (z - 1) = sgnOf z := by unfold sgnOf; split_ifs <;> omega
  unfold tapeAddr; rw [hm, hs, Nat.mul_succ]; omega

theorem tapeAddr_pred_of_neg (hz : z < 0) :
    tapeAddr k n i (z - 1) = tapeAddr k n i z + 2 * k := by
  have hm : magOf (z - 1) = magOf z + 1 := by unfold magOf; split_ifs <;> omega
  have hs : sgnOf (z - 1) = sgnOf z := by unfold sgnOf; split_ifs <;> omega
  unfold tapeAddr; rw [hm, hs, Nat.mul_succ]; omega

theorem tapeAddr_neg_one : tapeAddr k n i (-1) = tapeAddr k n i 0 + 1 := by
  simp [tapeAddr, magOf, sgnOf]

/-- A head address is below `n + 1 + 2k` exactly at the cells `0` and `-1`. -/
theorem tapeAddr_lt_iff : tapeAddr k n i z < n + 1 + 2 * k ↔ magOf z = 0 := by
  have := two_mul_add_sgnOf_lt i z
  unfold tapeAddr
  constructor
  · intro h
    by_contra h0
    exact absurd (Nat.le_mul_of_pos_right (2 * k) (Nat.pos_of_ne_zero h0)) (by omega)
  · intro h; rw [h]; omega

theorem magOf_eq_zero_iff : magOf z = 0 ↔ z = 0 ∨ z = -1 := by
  unfold magOf; split_ifs <;> constructor <;> intro h <;> omega

theorem sgnOf_eq_zero_iff : sgnOf z = 0 ↔ 0 ≤ z := by
  unfold sgnOf; by_cases hz : z < 0 <;> simp [hz]; omega

end Moves

/-! ## Registers and instructions -/

/-- The number of registers of the simulator of a machine with `k` work tapes. -/
abbrev regs (k : ℕ) : ℕ := 12 + 2 * k

/-- The register holding `0`. -/
abbrev rZero : Fin (regs k) := ⟨0, by unfold regs; omega⟩
/-- The register holding `1`. -/
abbrev rOne : Fin (regs k) := ⟨1, by unfold regs; omega⟩
/-- The register holding `n + 1`, the address of the right blank of an input of length `n`. -/
abbrev rEnd : Fin (regs k) := ⟨2, by unfold regs; omega⟩
/-- The register holding the code of the control state. -/
abbrev rState : Fin (regs k) := ⟨3, by unfold regs; omega⟩
/-- The register holding the number `m` of states. -/
abbrev rStates : Fin (regs k) := ⟨4, by unfold regs; omega⟩
/-- The register holding the input head. -/
abbrev rHead : Fin (regs k) := ⟨5, by unfold regs; omega⟩
/-- A scratch register for constants. -/
abbrev rTmp : Fin (regs k) := ⟨6, by unfold regs; omega⟩
/-- A scratch register for the symbol read. -/
abbrev rCur : Fin (regs k) := ⟨7, by unfold regs; omega⟩
/-- The register holding the output tape read as a binary number. -/
abbrev rVal : Fin (regs k) := ⟨8, by unfold regs; omega⟩
/-- The register holding `2 ^ ℓ` for the length `ℓ` of the output tape. -/
abbrev rPow : Fin (regs k) := ⟨9, by unfold regs; omega⟩
/-- The register holding `2k`. -/
abbrev rStride : Fin (regs k) := ⟨10, by unfold regs; omega⟩
/-- The register holding `n + 1 + 2k`: head addresses below it are the cells `0` and `-1`. -/
abbrev rLim : Fin (regs k) := ⟨11, by unfold regs; omega⟩
/-- The register holding the half-tape of the head of tape `i`. -/
abbrev rSgn (i : Fin k) : Fin (regs k) := ⟨12 + 2 * i, by unfold regs; omega⟩
/-- The register holding the address of the head cell of tape `i`. -/
abbrev rAdr (i : Fin k) : Fin (regs k) := ⟨13 + 2 * i, by unfold regs; omega⟩

/-- Do nothing, in one instruction. -/
abbrev skip : Code .additive (regs k) := .op (.copy rZero rZero)

/-- `d ← i + j`. -/
abbrev addC (d i j : Fin (regs k)) : Code .additive (regs k) := .op (Op.addAdditive d i j)

/-- `d ← i - j`, truncated. -/
abbrev subC (d i j : Fin (regs k)) : Code .additive (regs k) :=
  .op (.alu ⟨.bin .sub, by decide⟩ d ![i, j])

/-- `d ← #v`. -/
abbrev constC (d : Fin (regs k)) (v : ℕ) : Code .additive (regs k) := .op (.const d v)

section Exec

variable {w : ℕ} {x : Data (regs k)}

private theorem execWithin_skip : ExecWithin w (skip (k := k)) x x 1 :=
  ExecWithin.copy_self

private theorem execWithin_add {d i j : Fin (regs k)} (h : Fits w (x.regs i + x.regs j)) :
    ExecWithin w (addC d i j) x (x.set d (x.regs i + x.regs j)) 1 :=
  ExecWithin.alu rfl h

private theorem execWithin_sub {d i j : Fin (regs k)} (h : Fits w (x.regs i - x.regs j)) :
    ExecWithin w (subC d i j) x (x.set d (x.regs i - x.regs j)) 1 :=
  ExecWithin.alu rfl h

private theorem execWithin_const {d : Fin (regs k)} {v : ℕ} (h : Fits w v) :
    ExecWithin w (constC d v) x (x.set d v) 1 :=
  ExecWithin.const h

end Exec

/-! ## The simulator -/

/-- Dispatch on the contents of register `reg`: run `body j` when it holds `j < N`, comparing it
with the constants `N - 1, …, 0` loaded into `rTmp` (`switch` with `skip` as the default). -/
def dispatch (reg : Fin (regs k)) (body : ℕ → Code .additive (regs k)) (N : ℕ) :
    Code .additive (regs k) :=
  switch reg rTmp skip N fun j => body j

/-- Read the input symbol and continue with `next` of it. -/
def inputTree (next : Option Bool → Code .additive (regs k)) : Code .additive (regs k) :=
  .branch (.eq rHead rZero) (next none) <|
  .branch (.eq rHead rEnd) (next none) <|
  .seq (.op (.load rCur rHead)) <|
  .branch (.eq rCur rZero) (next (some false)) (next (some true))

/-- Read the symbols under the heads of the work tapes `rem - 1, …, 0`, record them in `acc`, and
continue with `next` of the recorded symbols. -/
def tapesTree (next : (Fin k → Option Bool) → Code .additive (regs k)) :
    ℕ → (Fin k → Option Bool) → Code .additive (regs k)
  | 0, acc => next acc
  | rem + 1, acc =>
    if h : rem < k then
      .seq (.op (.load rCur (rAdr ⟨rem, h⟩))) <|
      .branch (.eq rCur rZero) (tapesTree next rem (Function.update acc ⟨rem, h⟩ none)) <|
      .branch (.eq rCur rOne) (tapesTree next rem (Function.update acc ⟨rem, h⟩ (some false)))
        (tapesTree next rem (Function.update acc ⟨rem, h⟩ (some true)))
    else skip

/-- Move the head of tape `i` one cell to the right. -/
def moveRight (i : Fin k) : Code .additive (regs k) :=
  .branch (.eq (rSgn i) rZero) (addC (rAdr i) (rAdr i) rStride) <|
  .branch (.lt (rAdr i) rLim) (.seq (constC (rSgn i) 0) (subC (rAdr i) (rAdr i) rOne))
    (subC (rAdr i) (rAdr i) rStride)

/-- Move the head of tape `i` one cell to the left. -/
def moveLeft (i : Fin k) : Code .additive (regs k) :=
  .branch (.eq (rSgn i) rZero)
    (.branch (.lt (rAdr i) rLim) (.seq (constC (rSgn i) 1) (addC (rAdr i) (rAdr i) rOne))
      (subC (rAdr i) (rAdr i) rStride))
    (addC (rAdr i) (rAdr i) rStride)

/-- Move the head of tape `i`. -/
def moveCode (i : Fin k) : SignType → Code .additive (regs k)
  | .zero => skip
  | .neg => moveLeft i
  | .pos => moveRight i

/-- Write on tape `i`, if the action writes. -/
def writeCode (i : Fin k) : Option (Option Bool) → Code .additive (regs k)
  | none => skip
  | some s => .seq (constC rTmp (symCode s)) (.op (.store (rAdr i) rTmp))

/-- The action on tape `i`: write, then move. -/
def tapeCode (i : Fin k) (a : Option (Option Bool) × SignType) : Code .additive (regs k) :=
  .seq (writeCode i a.1) (moveCode i a.2)

/-- The actions on the work tapes in `l`. -/
def tapesCode (act : Action k Bool Q) : List (Fin k) → Code .additive (regs k)
  | [] => skip
  | i :: l => .seq (tapeCode i (act.workTapes i)) (tapesCode act l)

/-- Move the input head, which stays on the blanks `0` and `n + 1` at the ends. -/
def headCode : SignType → Code .additive (regs k)
  | .zero => skip
  | .neg => subC rHead rHead rOne
  | .pos => .branch (.eq rHead rEnd) skip (addC rHead rHead rOne)

/-- Append a symbol to the output tape. -/
def outCode : Option Bool → Code .additive (regs k)
  | none => skip
  | some false => addC rPow rPow rPow
  | some true => .seq (addC rVal rVal rPow) (addC rPow rPow rPow)

/-- Apply an action using an arbitrary output-tape snippet `outC`. -/
def actionCodeWith (outC : Option Bool → Code .additive (regs k)) (e : Q ≃ Fin m)
    (act : Action k Bool Q) : Code .additive (regs k) :=
  .seq (tapesCode act (List.finRange k)) <|
  .seq (headCode act.inputTape) <|
  .seq (outC act.output) (constC rState (stateCode e act.state))

/-- Apply an action. -/
def actionCode (e : Q ≃ Fin m) (act : Action k Bool Q) : Code .additive (regs k) :=
  actionCodeWith outCode e act

/-- One step of the machine with transition function `δ`, dispatching on the state and the symbols
read, and compiling the selected action via `actCode`. -/
def stepCodeWith (actCode : Action k Bool Q → Code .additive (regs k))
    (δ : Q → Option Bool → (Fin k → Option Bool) → Action k Bool Q)
    (e : Q ≃ Fin m) : Code .additive (regs k) :=
  dispatch rState (fun j => if h : j < m then
      inputTree fun a => tapesTree (fun s => actCode (δ (e.symm ⟨j, h⟩) a s)) k fun _ => none
    else skip) m

/-- One step of the machine with transition function `δ`: dispatch on the state and the symbols
read, and apply the selected action. -/
def stepCode (δ : Q → Option Bool → (Fin k → Option Bool) → Action k Bool Q)
    (e : Q ≃ Fin m) : Code .additive (regs k) :=
  stepCodeWith (actionCode e) δ e

/-- Place the heads of the work tapes in `l` on their cells `0`. -/
def setupTapes : List (Fin k) → Code .additive (regs k)
  | [] => skip
  | i :: l => .seq (constC rTmp (2 * i)) (.seq (addC (rAdr i) rEnd rTmp) (setupTapes l))

/-- Initialize the constants and the initial configuration with state `q₀`. -/
def setupCode (q₀ : Q) (e : Q ≃ Fin m) : Code .additive (regs k) :=
  .seq (.op (.load rEnd rZero)) <|
  .seq (constC rOne 1) <|
  .seq (addC rEnd rEnd rOne) <|
  .seq (constC rHead 1) <|
  .seq (constC rStride (2 * k)) <|
  .seq (addC rLim rEnd rStride) <|
  .seq (constC rStates m) <|
  .seq (constC rState (e q₀)) <|
  .seq (constC rPow 1) (setupTapes (List.finRange k))

/-- The simulator of the machine with transition function `δ` and initial state `q₀`, whose states
are numbered by `e`: set up, then step while the state is not halting. -/
def simCode (δ : Q → Option Bool → (Fin k → Option Bool) → Action k Bool Q) (q₀ : Q)
    (e : Q ≃ Fin m) : Code .additive (regs k) :=
  .seq (setupCode q₀ e) (.loop (.lt rState rStates) (stepCode δ e))

/-- The simulator as a flat program, returning the output tape read as a binary number. -/
def simProgram (δ : Q → Option Bool → (Fin k → Option Bool) → Action k Bool Q)
    (q₀ : Q) (e : Q ≃ Fin m) : Program .additive (regs k) :=
  (simCode δ q₀ e).program rVal

/-- An upper bound on the instructions of one simulated step. -/
@[wram_arith]
def stepCost (k m : ℕ) : ℕ := 3 * m + 13 * k + 14

/-- An upper bound on the instructions of a simulated run of `t` steps, the final `halt`
included. -/
def simTime (k m t : ℕ) : ℕ := 2 * k + 13 + t * (stepCost k m + 2)

/-- Words of the simulator of a run of `t` steps on an input of length `n` stay below this bound,
except for the output. -/
@[wram_arith]
def simBound (k m n t : ℕ) : ℕ := n + 1 + 2 * k * (t + 1) + m + 2

/-! ## The invariant -/

/-- The contents of a tape after an optional write at position `p`. -/
def newTape (t : ℤ → Option Bool) (p : ℤ) : Option (Option Bool) → ℤ → Option Bool
  | none => t
  | some s => Function.update t p s

/-- The registers and memory of the work tapes represent tape contents `T` and head positions `P`,
restricted to cells whose addresses satisfy `guard`, on an input of length `n`. -/
structure TapesRelOn (n : ℕ) (guard : ℕ → Prop) (x : Data (regs k)) (T : Fin k → ℤ → Option Bool)
    (P : Fin k → ℤ) : Prop where
  /-- The half-tape registers hold the half-tapes of the heads. -/
  sgn : ∀ i, x.regs (rSgn i) = sgnOf (P i)
  /-- The address registers hold the addresses of the head cells. -/
  adr : ∀ i, x.regs (rAdr i) = tapeAddr k n i (P i)
  /-- Every guarded cell of every tape holds the code of its symbol. -/
  tape : ∀ i z, guard (tapeAddr k n i z) → x.mem (tapeAddr k n i z) = symCode (T i z)

/-- The registers and memory of the work tapes represent tape contents `T` and head positions `P`,
on an input of length `n`. -/
structure TapesRel (n : ℕ) (x : Data (regs k)) (T : Fin k → ℤ → Option Bool) (P : Fin k → ℤ) :
    Prop where
  /-- The half-tape registers hold the half-tapes of the heads. -/
  sgn : ∀ i, x.regs (rSgn i) = sgnOf (P i)
  /-- The address registers hold the addresses of the head cells. -/
  adr : ∀ i, x.regs (rAdr i) = tapeAddr k n i (P i)
  /-- Every cell of every tape holds the code of its symbol. -/
  tape : ∀ i z, x.mem (tapeAddr k n i z) = symCode (T i z)

/-- The constant registers hold their values, on an input of length `n`. -/
structure Consts (n m : ℕ) (x : Data (regs k)) : Prop where
  /-- `rZero` holds `0`. -/
  zero : x.regs rZero = 0
  /-- `rOne` holds `1`. -/
  one : x.regs rOne = 1
  /-- `rEnd` holds `n + 1`. -/
  fin : x.regs rEnd = n + 1
  /-- `rStates` holds `m`. -/
  states : x.regs rStates = m
  /-- `rStride` holds `2k`. -/
  stride : x.regs rStride = 2 * k
  /-- `rLim` holds `n + 1 + 2k`. -/
  lim : x.regs rLim = n + 1 + 2 * k

/-- The data `x` of the simulator represents the configuration `c`. -/
structure Sim (e : Q ≃ Fin m) {inp : List Bool} (x : Data (regs k))
    (c : Cfg k Bool Q inp) : Prop where
  /-- The constant registers hold their values. -/
  consts : Consts inp.length m x
  /-- `rState` holds the code of the state. -/
  state : x.regs rState = stateCode e c.state
  /-- `rHead` holds the input head, which is the address of the input symbol it reads. -/
  head : x.regs rHead = c.inputPos
  /-- `rVal` holds the output tape read as a binary number. -/
  val : x.regs rVal = BitString.lsbValue c.output
  /-- `rPow` holds `2 ^ ℓ` for the length `ℓ` of the output tape. -/
  pow : x.regs rPow = 2 ^ c.output.length
  /-- The work tapes are represented. -/
  tapes : TapesRel inp.length x c.workTapes c.workTapePos
  /-- The input bits stay at addresses `1, …, n`. -/
  input : ∀ j (h : j < inp.length), x.mem (j + 1) = inp[j].toNat

/-! ## Correctness of the pieces -/

section Pieces

variable {n w : ℕ} {e : Q ≃ Fin m}

/-- Preserving all constant registers preserves `Consts`. -/
theorem Consts.of_eq {x y : Data (regs k)} (h : Consts n m x)
    (hy : ∀ d : Fin (regs k), d.val < 12 → d ≠ rState → d ≠ rHead → d ≠ rTmp → d ≠ rCur →
      d ≠ rVal → d ≠ rPow → y.regs d = x.regs d) : Consts n m y where
  zero := (hy rZero (by simp) (by fin_index) (by fin_index) (by fin_index) (by fin_index)
    (by fin_index) (by fin_index)).trans h.zero
  one := (hy rOne (by simp) (by fin_index) (by fin_index) (by fin_index) (by fin_index)
    (by fin_index) (by fin_index)).trans h.one
  fin := (hy rEnd (by simp) (by fin_index) (by fin_index) (by fin_index) (by fin_index)
    (by fin_index) (by fin_index)).trans h.fin
  states := (hy rStates (by simp) (by fin_index) (by fin_index) (by fin_index) (by fin_index)
    (by fin_index) (by fin_index)).trans h.states
  stride := (hy rStride (by simp) (by fin_index) (by fin_index) (by fin_index) (by fin_index)
    (by fin_index) (by fin_index)).trans h.stride
  lim := (hy rLim (by simp) (by fin_index) (by fin_index) (by fin_index) (by fin_index)
    (by fin_index) (by fin_index)).trans h.lim

private theorem TapesRel.toOn {x : Data (regs k)} {T : Fin k → ℤ → Option Bool} {P : Fin k → ℤ}
    (h : TapesRel n x T P) : TapesRelOn n (fun _ => True) x T P :=
  ⟨h.sgn, h.adr, fun i z _ => h.tape i z⟩

private theorem TapesRelOn.toTapesRel {x : Data (regs k)} {T : Fin k → ℤ → Option Bool}
    {P : Fin k → ℤ} (h : TapesRelOn n (fun _ => True) x T P) : TapesRel n x T P :=
  ⟨h.sgn, h.adr, fun i z => h.tape i z trivial⟩

/-- Setting a non-tape register preserves `TapesRelOn`. -/
theorem TapesRelOn.set {guard : ℕ → Prop} {x : Data (regs k)} {T : Fin k → ℤ → Option Bool}
    {P : Fin k → ℤ} (h : TapesRelOn n guard x T P) {d : Fin (regs k)} (hd : d.val < 12) (v : ℕ) :
    TapesRelOn n guard (x.set d v) T P where
  sgn i := by rw [Data.set_regs, Function.update_of_ne (by fin_index)]; exact h.sgn i
  adr i := by rw [Data.set_regs, Function.update_of_ne (by fin_index)]; exact h.adr i
  tape := h.tape

private theorem TapesRel.set {x : Data (regs k)} {T : Fin k → ℤ → Option Bool} {P : Fin k → ℤ}
    (h : TapesRel n x T P) {d : Fin (regs k)} (hd : d.val < 12) (v : ℕ) :
    TapesRel n (x.set d v) T P :=
  (h.toOn.set hd v).toTapesRel

/-- Setting a scratch register preserves the invariant. -/
private theorem Sim.set_scratch {inp : List Bool} {x : Data (regs k)} {c : Cfg k Bool Q inp}
    (h : Sim e x c) {d : Fin (regs k)} (hd : d = rTmp ∨ d = rCur) (v : ℕ) :
    Sim e (x.set d v) c := by
  rcases hd with rfl | rfl <;>
  exact { consts := h.consts.of_eq fun d _ _ _ h₁ h₂ _ _ => by wram_simp
          state := by wram_simp; exact h.state
          head := by wram_simp; exact h.head
          val := by wram_simp; exact h.val
          pow := by wram_simp; exact h.pow
          tapes := h.tapes.set (by simp) v
          input := h.input }

private theorem symCode_le (s : Option Bool) : symCode s ≤ 2 := by
  rcases s with _ | _ | _ <;> simp [symCode]

/-- Writing on tape `i` preserves `TapesRelOn` and leaves all memory cells other than
`tapeAddr k n i (P i)` unchanged. -/
private theorem writeCode_spec {guard : ℕ → Prop} {x : Data (regs k)}
    {T : Fin k → ℤ → Option Bool} {P : Fin k → ℤ} (hT : TapesRelOn n guard x T P) (i : Fin k)
    (wr : Option (Option Bool)) (h2 : Fits w 2) :
    ∃ y, ExecWithin w (writeCode i wr) x y 2 ∧
      TapesRelOn n guard y (Function.update T i (newTape (T i) (P i) wr)) P ∧
      (∀ d, d ≠ rTmp → y.regs d = x.regs d) ∧
      ∀ a, a ≠ tapeAddr k n i (P i) → y.mem a = x.mem a := by
  cases wr with
  | none =>
    refine ⟨x, execWithin_skip.mono (by omega), ?_, fun _ _ => rfl, fun _ _ => rfl⟩
    simpa only [newTape, Function.update_eq_self]
  | some s =>
    refine ⟨(x.set rTmp (symCode s)).write (tapeAddr k n i (P i)) (symCode s), ?_, ?_, ?_, ?_⟩
    · have h := (execWithin_const (d := rTmp) (x := x)
        (h2.of_le (symCode_le s))).seq (ExecWithin.store (x := x.set rTmp (symCode s))
          (a := rAdr i) (s := rTmp))
      have ha : (x.set rTmp (symCode s)).regs (rAdr i) = tapeAddr k n i (P i) := by
        wram_simp; exact hT.adr i
      have hv : (x.set rTmp (symCode s)).regs rTmp = symCode s := by wram_simp
      rw [ha, hv] at h
      exact h
    · refine ⟨fun j => ?_, fun j => ?_, fun j z hjz_guard => ?_⟩
      · wram_simp; exact hT.sgn j
      · wram_simp; exact hT.adr j
      · simp only [Data.write_mem, Data.set_mem, Function.update_apply]
        by_cases hjz : (j, z) = (i, P i)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hjz
          simp only [↓reduceIte, newTape, Function.update_self]
        · simp only [tapeAddr_ne hjz, ↓reduceIte]
          rw [hT.tape j z hjz_guard]
          by_cases hji : j = i
          · subst hji
            have hz : z ≠ P j := fun hz => hjz (by rw [hz])
            simp only [↓reduceIte, newTape, Function.update_of_ne hz]
          · simp only [hji, ↓reduceIte]
    · intro d hd; wram_simp
    · intro a ha
      simp only [Data.write_mem, Data.set_mem]
      rw [Function.update_of_ne ha]

/-- Changing only the registers of tape `i` moves its head under `TapesRelOn`. -/
private theorem TapesRelOn.update {guard : ℕ → Prop} {x y : Data (regs k)}
    {T : Fin k → ℤ → Option Bool} {P : Fin k → ℤ} (h : TapesRelOn n guard x T P) (i : Fin k)
    (p : ℤ) (hs : y.regs (rSgn i) = sgnOf p) (ha : y.regs (rAdr i) = tapeAddr k n i p)
    (hy : ∀ d, d ≠ rSgn i → d ≠ rAdr i → y.regs d = x.regs d) (hm : y.mem = x.mem) :
    TapesRelOn n guard y T (Function.update P i p) where
  sgn j := by
    by_cases hj : j = i
    · subst hj; simpa only [Function.update_self] using hs
    · rw [Function.update_of_ne hj, hy _ (by fin_index) (by fin_index)]; exact h.sgn j
  adr j := by
    by_cases hj : j = i
    · subst hj; simpa only [Function.update_self] using ha
    · rw [Function.update_of_ne hj, hy _ (by fin_index) (by fin_index)]; exact h.adr j
  tape := hm ▸ h.tape

/-- Moving the head of tape `i` preserves `TapesRelOn`. -/
private theorem moveCode_spec {guard : ℕ → Prop} {x : Data (regs k)}
    {T : Fin k → ℤ → Option Bool} {P : Fin k → ℤ} (hT : TapesRelOn n guard x T P)
    (hc : Consts n m x) (i : Fin k) (d : SignType)
    (hfit : Fits w (tapeAddr k n i (P i + d))) (h1 : Fits w 1) :
    ∃ y, ExecWithin w (moveCode i d) x y 6 ∧
      TapesRelOn n guard y T (Function.update P i (P i + d)) ∧
      (∀ d', d' ≠ rSgn i → d' ≠ rAdr i → y.regs d' = x.regs d') ∧ y.mem = x.mem := by
  have hsi := hT.sgn i
  have hai := hT.adr i
  have hz := hc.zero
  have ho := hc.one
  have hst := hc.stride
  have hl := hc.lim
  cases d with
  | zero =>
    refine ⟨x, execWithin_skip.mono (by omega), ?_, fun _ _ _ => rfl, rfl⟩
    simpa only [SignType.zero_eq_zero, SignType.coe_zero, add_zero, Function.update_eq_self]
      using hT
  | pos =>
    simp only [SignType.pos_eq_one, SignType.coe_one] at hfit ⊢
    unfold moveCode moveRight
    rcases (show 0 ≤ P i ∨ P i = -1 ∨ P i < -1 by omega) with hs | hs | hs
    · have hv := (tapeAddr_succ_of_nonneg (k := k) (n := n) (i := i) hs).symm
      wram_exec [hsi, hai, hz, hst, hl, hv, sgnOf_eq_zero_iff, tapeAddr_lt_iff, magOf_eq_zero_iff]
      exact ⟨hT.update i _ (by wram_simp [hsi]; unfold sgnOf; split_ifs <;> omega) (by wram_simp)
        (fun d _ _ => by wram_simp) rfl, fun d _ _ => by wram_simp, rfl⟩
    · have hv : tapeAddr k n i (P i) - 1 = tapeAddr k n i (P i + 1) := by
        rw [hs, tapeAddr_neg_one]; simp only [neg_add_cancel, add_tsub_cancel_right]
      wram_exec [hsi, hai, hz, ho, hl, hv, sgnOf_eq_zero_iff, tapeAddr_lt_iff, magOf_eq_zero_iff]
      exact ⟨hT.update i _ (by wram_simp; rw [hs]; simp [sgnOf]) (by wram_simp)
        (fun d _ _ => by wram_simp) rfl, fun d _ _ => by wram_simp, rfl⟩
    · have hv : tapeAddr k n i (P i) - 2 * k = tapeAddr k n i (P i + 1) := by
        rw [← tapeAddr_succ_of_lt_neg_one hs]; simp only [add_tsub_cancel_right]
      wram_exec [hsi, hai, hz, hst, hl, hv, sgnOf_eq_zero_iff, tapeAddr_lt_iff, magOf_eq_zero_iff]
      exact ⟨hT.update i _ (by wram_simp [hsi]; unfold sgnOf; split_ifs <;> omega) (by wram_simp)
        (fun d _ _ => by wram_simp) rfl, fun d _ _ => by wram_simp, rfl⟩
  | neg =>
    simp only [SignType.neg_eq_neg_one, SignType.coe_neg_one, ← sub_eq_add_neg] at hfit ⊢
    unfold moveCode moveLeft
    rcases (show P i = 0 ∨ 0 < P i ∨ P i < 0 by omega) with hs | hs | hs
    · have hv : tapeAddr k n i (P i) + 1 = tapeAddr k n i (P i - 1) := by
        rw [hs, zero_sub, tapeAddr_neg_one]
      wram_exec [hsi, hai, hz, ho, hl, hv, sgnOf_eq_zero_iff, tapeAddr_lt_iff, magOf_eq_zero_iff]
      exact ⟨hT.update i _ (by wram_simp; rw [hs]; simp [sgnOf]) (by wram_simp)
        (fun d _ _ => by wram_simp) rfl, fun d _ _ => by wram_simp, rfl⟩
    · have hv : tapeAddr k n i (P i) - 2 * k = tapeAddr k n i (P i - 1) := by
        rw [← tapeAddr_pred_of_pos hs]; simp only [add_tsub_cancel_right]
      wram_exec [hsi, hai, hz, hst, hl, hv, sgnOf_eq_zero_iff, tapeAddr_lt_iff, magOf_eq_zero_iff]
      exact ⟨hT.update i _ (by wram_simp [hsi]; unfold sgnOf; split_ifs <;> omega) (by wram_simp)
        (fun d _ _ => by wram_simp) rfl, fun d _ _ => by wram_simp, rfl⟩
    · have hv := (tapeAddr_pred_of_neg (k := k) (n := n) (i := i) hs).symm
      wram_exec [hsi, hai, hz, hst, hv, sgnOf_eq_zero_iff]
      exact ⟨hT.update i _ (by wram_simp [hsi]; unfold sgnOf; split_ifs <;> omega) (by wram_simp)
        (fun d _ _ => by wram_simp) rfl, fun d _ _ => by wram_simp, rfl⟩

/-- The action on tape `i` (write, then move) preserves `TapesRelOn` and leaves all memory cells
other than `tapeAddr k n i (P i)` unchanged. -/
private theorem tapeCode_spec {guard : ℕ → Prop} {x : Data (regs k)}
    {T : Fin k → ℤ → Option Bool} {P : Fin k → ℤ} (hT : TapesRelOn n guard x T P)
    (hc : Consts n m x) (i : Fin k) (a : Option (Option Bool) × SignType)
    (hfit : Fits w (tapeAddr k n i (P i + a.2))) (h2 : Fits w 2) :
    ∃ y, ExecWithin w (tapeCode i a) x y 8 ∧
      TapesRelOn n guard y (Function.update T i (newTape (T i) (P i) a.1))
        (Function.update P i (P i + a.2)) ∧
      (∀ d, d ≠ rSgn i → d ≠ rAdr i → d ≠ rTmp → y.regs d = x.regs d) ∧
      ∀ b, b ≠ tapeAddr k n i (P i) → y.mem b = x.mem b := by
  obtain ⟨y₁, h₁, hT₁, hr₁, hm₁⟩ := writeCode_spec hT i a.1 h2
  have hc₁ : Consts n m y₁ := hc.of_eq fun d _ _ _ h _ _ _ => hr₁ d h
  obtain ⟨y, h₂, hT₂, hr₂, hm₂⟩ := moveCode_spec hT₁ hc₁ i a.2 hfit (h2.of_le (by norm_num))
  exact ⟨y, h₁.seq h₂, hT₂, fun d hs ha ht => (hr₂ d hs ha).trans (hr₁ d ht),
    fun b hb => by rw [hm₂, hm₁ b hb]⟩

/-- The actions on the work tapes in a list without repetitions preserve `TapesRelOn` and leave
all memory cells outside `{tapeAddr k n i (P i) | i ∈ L}` unchanged. -/
private theorem tapesCode_spec {guard : ℕ → Prop} (act : Action k Bool Q) :
    ∀ (L : List (Fin k)), L.Nodup → ∀ {x : Data (regs k)} {T : Fin k → ℤ → Option Bool}
      {P : Fin k → ℤ}, TapesRelOn n guard x T P → Consts n m x → Fits w 2 →
      (∀ i ∈ L, Fits w (tapeAddr k n i (P i + (act.workTapes i).2))) →
      ∃ y, ExecWithin w (tapesCode act L) x y (8 * L.length + 1) ∧
        TapesRelOn n guard y
          (fun i => if i ∈ L then newTape (T i) (P i) (act.workTapes i).1 else T i)
          (fun i => if i ∈ L then P i + (act.workTapes i).2 else P i) ∧
        (∀ d : Fin (regs k), d.val < 12 → d ≠ rTmp → y.regs d = x.regs d) ∧
        ∀ b, (∀ i ∈ L, b ≠ tapeAddr k n i (P i)) → y.mem b = x.mem b
  | [], _, x, T, P, hT, _, _, _ =>
    ⟨x, execWithin_skip, by simpa only [List.not_mem_nil, ↓reduceIte] using hT,
      fun _ _ _ => rfl, fun _ _ => rfl⟩
  | i :: L, hL, x, T, P, hT, hc, h2, hfit => by
    obtain ⟨hiL, hL⟩ := List.nodup_cons.1 hL
    obtain ⟨y₁, h₁, hT₁, hr₁, hm₁⟩ :=
      tapeCode_spec hT hc i (act.workTapes i) (hfit i List.mem_cons_self) h2
    have hc₁ : Consts n m y₁ :=
      hc.of_eq fun d hd _ _ ht _ _ _ => hr₁ d (by fin_index) (by fin_index) ht
    obtain ⟨y, h₂, hT₂, hr₂, hm₂⟩ := tapesCode_spec act L hL hT₁ hc₁ h2 (fun j hj => by
      have hji : j ≠ i := fun h => hiL (h ▸ hj)
      simpa only [Function.update_of_ne hji] using hfit j (List.mem_cons_of_mem i hj))
    refine ⟨y, (h₁.seq h₂).mono (by simp only [List.length_cons]; omega), ?_, ?_, fun b hb => ?_⟩
    · convert hT₂ using 1 <;>
        (funext j
         by_cases hji : j = i
         · subst hji
           simp only [List.mem_cons, true_or, ↓reduceIte, hiL, Function.update_self]
         · simp only [List.mem_cons, hji, false_or, Function.update_of_ne hji])
    · intro d hd ht
      refine (hr₂ d hd ht).trans (hr₁ d ?_ ?_ ht)
      · fin_index
      · fin_index
    · refine (hm₂ b fun j hj => ?_).trans (hm₁ b (hb i List.mem_cons_self))
      have hji : j ≠ i := fun h => hiL (h ▸ hj)
      simpa only [Function.update_of_ne hji] using hb j (List.mem_cons_of_mem i hj)

private theorem TapesRelOn.of_eq {guard : ℕ → Prop} {x y : Data (regs k)}
    {T : Fin k → ℤ → Option Bool} {P : Fin k → ℤ} (h : TapesRelOn n guard x T P)
    (hr : ∀ d : Fin (regs k), 12 ≤ d.val → y.regs d = x.regs d)
    (hm : ∀ a, guard a → y.mem a = x.mem a) : TapesRelOn n guard y T P where
  sgn i := (hr _ (by simp)).trans (h.sgn i)
  adr i := (hr _ (by simp; omega)).trans (h.adr i)
  tape i z hguard := (hm _ hguard).trans (h.tape i z hguard)

/-- Moving the input head. -/
private theorem headCode_spec {x : Data (regs k)} (hc : Consts n m x) {p : Fin (n + 2)}
    (hp : x.regs rHead = p) (d : SignType) (hfit : Fits w (n + 1)) :
    ∃ y, ExecWithin w (headCode d) x y 3 ∧ y.regs rHead = moveInputPos p d ∧
      (∀ r, r ≠ rHead → y.regs r = x.regs r) ∧ y.mem = x.mem := by
  have hmv := val_moveInputPos_eq p d
  have hpl := p.isLt
  cases d with
  | zero =>
    exact ⟨x, execWithin_skip.mono (by omega), by simpa using hp, fun _ _ => rfl, rfl⟩
  | neg =>
    have hv : x.regs rHead - x.regs rOne = moveInputPos p .neg := by
      simp only [SignType.cast] at hmv; rw [hp, hc.one]; omega
    refine ⟨_, (execWithin_sub (hv ▸ by fits)).mono (by omega), ?_, ?_, rfl⟩
    · wram_simp; exact hv
    · intro r hr; wram_simp
  | pos =>
    simp only [SignType.cast] at hmv
    by_cases he : (p : ℕ) = n + 1
    · refine ⟨x, (ExecWithin.branch_pos ?_ execWithin_skip).mono (by omega), ?_, fun _ _ => rfl,
        rfl⟩
      · simp only [Cond.holds_eq, hp, hc.fin, he]
      · rw [hp]; omega
    · have hv : x.regs rHead + x.regs rOne = moveInputPos p .pos := by
        rw [hp, hc.one]; omega
      refine ⟨_, ExecWithin.branch_neg ?_ (execWithin_add (hv ▸ hfit.of_le (by omega))), ?_, ?_,
        rfl⟩
      · simp only [Cond.holds_eq, hp, hc.fin]; exact he
      · wram_simp; exact hv
      · intro r hr; wram_simp

/-- Appending a symbol to the output tape. -/
private theorem outCode_spec {x : Data (regs k)} {l : List Bool}
    (hv : x.regs rVal = BitString.lsbValue l)
    (hp : x.regs rPow = 2 ^ l.length) (o : Option Bool) (hfit : (l ++ o.toList).length < w) :
    ∃ y, ExecWithin w (outCode o) x y 2 ∧ y.regs rVal = BitString.lsbValue (l ++ o.toList) ∧
      y.regs rPow = 2 ^ (l ++ o.toList).length ∧
      (∀ r, r ≠ rVal → r ≠ rPow → y.regs r = x.regs r) ∧ y.mem = x.mem := by
  have hlt := BitString.lsbValue_lt l
  rcases o with _ | b
  · exact ⟨x, execWithin_skip.mono (by omega), by simpa using hv, by simpa using hp,
      fun _ _ _ => rfl, rfl⟩
  · simp only [Option.toList_some, List.length_append, List.length_singleton] at hfit ⊢
    have hpow : 2 ^ (l.length + 1) < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) hfit
    have hpp : x.regs rPow + x.regs rPow = 2 ^ (l.length + 1) := by rw [hp, pow_succ]; omega
    cases b with
    | false =>
      refine ⟨_, (execWithin_add (hpp ▸ hpow : Fits w _)).mono (by omega), ?_, ?_, ?_, rfl⟩
      · wram_simp; rw [hv, BitString.lsbValue_append]; simp
      · wram_simp; exact hpp
      · intro r h₁ h₂; wram_simp
    | true =>
      have hvp : x.regs rVal + x.regs rPow = BitString.lsbValue (l ++ [true]) := by
        rw [hv, hp, BitString.lsbValue_append]; simp
      have hvf : Fits w (x.regs rVal + x.regs rPow) := by
        unfold Fits; rw [hv, hp]; rw [pow_succ] at hpow; omega
      refine ⟨_, (execWithin_add hvf).seq (execWithin_add ?_), ?_, ?_, ?_, rfl⟩
      · unfold Fits; wram_simp; rw [hpp]; exact hpow
      · wram_simp; exact hvp
      · wram_simp; exact hpp
      · intro r h₁ h₂; wram_simp

private theorem stateCode_le (e : Q ≃ Fin m) (q : Option Q) : stateCode e q ≤ m := by
  cases q <;> simp [stateCode, Nat.le_of_lt]

private theorem apply_workTapes_eq (act : Action k Bool Q) {inp : List Bool}
    (c : Cfg k Bool Q inp) :
    (act.apply c).workTapes =
      fun i => newTape (c.workTapes i) (c.workTapePos i) (act.workTapes i).1 := by
  funext i
  simp only [Action.apply]
  cases (act.workTapes i).1 <;> rfl

/-- Applying an action with a custom output-tape snippet `outC`, preserving work tapes on `guard`
and establishing an output invariant `outInv`. -/
theorem actionCodeWith_spec {guard : ℕ → Prop} {outC : Option Bool → Code .additive (regs k)}
    {outInv : Data (regs k) → Prop} (act : Action k Bool Q) {inp : List Bool}
    {c : Cfg k Bool Q inp} {x : Data (regs k)}
    (hT : TapesRelOn inp.length guard x c.workTapes c.workTapePos)
    (hc : Consts inp.length m x) (hhead : x.regs rHead = c.inputPos)
    (hinput : ∀ j (h : j < inp.length), x.mem (j + 1) = inp[j].toNat)
    (hfit : ∀ i, Fits w (tapeAddr k inp.length i ((act.apply c).workTapePos i)))
    (hbound : inp.length + 2 * k + m + 2 < 2 ^ w)
    (hout : ∀ y₂ : Data (regs k), Consts inp.length m y₂ →
      y₂.regs rVal = x.regs rVal → y₂.regs rPow = x.regs rPow →
      (∀ a, (∀ i, a ≠ tapeAddr k inp.length i (c.workTapePos i)) → y₂.mem a = x.mem a) →
      ∃ y₃, ExecWithin w (outC act.output) y₂ y₃ 2 ∧
        (∀ r, r ≠ rVal → r ≠ rPow → y₃.regs r = y₂.regs r) ∧
        (∀ a, a ≤ inp.length ∨ guard a → y₃.mem a = y₂.mem a) ∧
        outInv (y₃.set rState (stateCode e act.state))) :
    ∃ y, ExecWithin w (actionCodeWith outC e act) x y (8 * k + 7) ∧
      Consts inp.length m y ∧
      y.regs rState = stateCode e (act.apply c).state ∧
      y.regs rHead = (act.apply c).inputPos ∧
      TapesRelOn inp.length guard y (act.apply c).workTapes (act.apply c).workTapePos ∧
      (∀ j (h : j < inp.length), y.mem (j + 1) = inp[j].toNat) ∧
      outInv y := by
  have h2 : Fits w 2 := by fits
  obtain ⟨y₁, h₁, hT₁, hr₁, hm₁⟩ := tapesCode_spec (n := inp.length) act (List.finRange k)
    (List.nodup_finRange k) hT hc h2 (fun i _ => hfit i)
  simp only [List.mem_finRange, ite_true] at hT₁
  have hc₁ : Consts inp.length m y₁ := hc.of_eq fun d hd _ _ ht _ _ _ => hr₁ d hd ht
  obtain ⟨y₂, h₂, hh₂, hr₂, hm₂⟩ := headCode_spec (w := w) hc₁ (p := c.inputPos)
    (by rw [hr₁ _ (by simp) (by fin_index)]; exact hhead) act.inputTape (by fits)
  have hc₂ : Consts inp.length m y₂ := hc₁.of_eq fun d _ _ hh _ _ _ _ => hr₂ d hh
  obtain ⟨y₃, h₃, hr₃, hm₃, hout₃⟩ := hout y₂ hc₂
    (by rw [hr₂ _ (by fin_index), hr₁ _ (by simp) (by fin_index)])
    (by rw [hr₂ _ (by fin_index), hr₁ _ (by simp) (by fin_index)])
    (fun a ha => by rw [hm₂, hm₁ a (fun i _ => ha i)])
  have hc₃ : Consts inp.length m y₃ := hc₂.of_eq fun d _ _ _ _ _ hv hp => hr₃ d hv hp
  have hst : Fits w (stateCode e act.state) := by
    have := stateCode_le e act.state; fits
  refine ⟨y₃.set rState (stateCode e act.state),
    (h₁.seq (h₂.seq (h₃.seq (execWithin_const hst)))).mono
      (by simp only [List.length_finRange]; omega),
    hc₃.of_eq fun d _ hs _ _ _ _ _ => by wram_simp,
    by wram_simp; rfl,
    by wram_simp; rw [hr₃ _ (by fin_index) (by fin_index)]; exact hh₂,
    ?_, fun j hj => ?_, hout₃⟩
  · rw [apply_workTapes_eq]
    exact (((hT₁.of_eq (fun d hd => hr₂ d (by fin_index)) (fun _ _ => by rw [hm₂])).of_eq
      (fun d hd => hr₃ d (by fin_index) (by fin_index))
      (fun a ha => hm₃ a (Or.inr ha))).set (by simp) _)
  · simp only [Data.set_mem]
    rw [hm₃ _ (Or.inl (by omega)), hm₂,
      hm₁ _ (fun i _ => by have := lt_tapeAddr k inp.length i (c.workTapePos i); omega)]
    exact hinput j hj

/-- Applying an action. -/
private theorem actionCode_spec (act : Action k Bool Q) {inp : List Bool} {c : Cfg k Bool Q inp}
    {x : Data (regs k)} (hx : Sim e x c)
    (hfit : ∀ i, Fits w (tapeAddr k inp.length i ((act.apply c).workTapePos i)))
    (hbound : inp.length + 2 * k + m + 2 < 2 ^ w) (hout : (act.apply c).output.length < w) :
    ∃ y, ExecWithin w (actionCode e act) x y (8 * k + 7) ∧ Sim e y (act.apply c) := by
  obtain ⟨y, hy, hc, hst, hh, hT, hin, hv, hp⟩ :=
    actionCodeWith_spec (guard := fun _ => True) (outC := outCode)
      (outInv := fun z => z.regs rVal = BitString.lsbValue (act.apply c).output ∧
        z.regs rPow = 2 ^ (act.apply c).output.length)
      act hx.tapes.toOn hx.consts hx.head hx.input hfit hbound
      (fun y₂ _ hval hpow _ => by
        obtain ⟨y₃, h₃, hv₃, hp₃, hr₃, hm₃⟩ := outCode_spec (x := y₂) (l := c.output)
          (hval.trans hx.val) (hpow.trans hx.pow) act.output hout
        exact ⟨y₃, h₃, hr₃, fun a _ => by rw [hm₃],
          ⟨by wram_simp; exact hv₃, by wram_simp; exact hp₃⟩⟩)
  exact ⟨y, hy, ⟨hc, hst, hh, hv, hp, hT.toTapesRel, hin⟩⟩

/-- Reading the symbols under the work heads under any invariant `inv` that exposes the current
work-tape symbols, `rZero = 0`, `rOne = 1`, and is preserved by setting `rCur`. -/
private theorem tapesTree_spec {inp : List Bool} {c : Cfg k Bool Q inp}
    {inv : Data (regs k) → Prop} (next : (Fin k → Option Bool) → Code .additive (regs k)) {T : ℕ}
    {post : Data (regs k) → Prop}
    (hmem : ∀ x, inv x → ∀ i : Fin k, x.mem (x.regs (rAdr i)) = symCode (c.workTapeSymbols i))
    (hcur : ∀ x u, inv x → inv (x.set rCur u))
    (hzero : ∀ x, inv x → x.regs rZero = 0)
    (hone : ∀ x, inv x → x.regs rOne = 1)
    (hnext : ∀ x, inv x → ∃ y, ExecWithin w (next c.workTapeSymbols) x y T ∧ post y) :
    ∀ rem, rem ≤ k → ∀ acc : Fin k → Option Bool,
      (∀ i : Fin k, rem ≤ i.val → acc i = c.workTapeSymbols i) →
      ∀ x, inv x → ∃ y, ExecWithin w (tapesTree next rem acc) x y (T + 5 * rem) ∧ post y
  | 0, _, acc, hacc, x, hx => by
    have : acc = c.workTapeSymbols := funext fun i => hacc i (Nat.zero_le _)
    subst this
    simpa only [tapesTree, Nat.mul_zero, Nat.add_zero] using hnext x hx
  | rem + 1, hrem, acc, hacc, x, hx => by
    have h : rem < k := by omega
    have hmem' := hmem x hx ⟨rem, h⟩
    have hx₁ : inv (x.set rCur (x.mem (x.regs (rAdr ⟨rem, h⟩)))) := hcur x _ hx
    have hc1 : (x.set rCur (x.mem (x.regs (rAdr ⟨rem, h⟩)))).regs rCur =
        symCode (c.workTapeSymbols ⟨rem, h⟩) := by wram_simp; exact hmem'
    have hz := hzero _ hx₁
    have ho := hone _ hx₁
    have hacc' (s : Option Bool) (hs : c.workTapeSymbols ⟨rem, h⟩ = s) :
        ∀ j : Fin k, rem ≤ j.val → Function.update acc ⟨rem, h⟩ s j = c.workTapeSymbols j := by
      intro j hj
      by_cases hji : j = ⟨rem, h⟩
      · subst hji; simp only [Function.update_self, hs]
      · rw [Function.update_of_ne hji]
        exact hacc j (by have : j.val ≠ rem := fun he => hji (Fin.ext he); omega)
    simp only [tapesTree, h, ↓reduceDIte]
    cases hs : c.workTapeSymbols ⟨rem, h⟩ with
    | none =>
      obtain ⟨y, hy, hQ⟩ := tapesTree_spec next hmem hcur hzero hone hnext rem (by omega) _
        (hacc' none hs) _ hx₁
      refine ⟨y, (ExecWithin.load.seq (ExecWithin.branch_pos ?_ hy)).mono (by omega), hQ⟩
      simp only [Cond.holds_eq, hc1, hz, hs, symCode]
    | some b =>
      cases b with
      | false =>
        obtain ⟨y, hy, hQ⟩ :=
          tapesTree_spec next hmem hcur hzero hone hnext rem (by omega) _
            (hacc' (some false) hs) _ hx₁
        refine ⟨y, (ExecWithin.load.seq (ExecWithin.branch_neg ?_
          (ExecWithin.branch_pos ?_ hy))).mono (by omega), hQ⟩
        · simp only [Cond.holds_eq, hc1, hz, hs, symCode]; decide
        · simp only [Cond.holds_eq, hc1, ho, hs, symCode]; decide
      | true =>
        obtain ⟨y, hy, hQ⟩ :=
          tapesTree_spec next hmem hcur hzero hone hnext rem (by omega) _
            (hacc' (some true) hs) _ hx₁
        refine ⟨y, (ExecWithin.load.seq (ExecWithin.branch_neg ?_
          (ExecWithin.branch_neg ?_ hy))).mono (by omega), hQ⟩
        · simp only [Cond.holds_eq, hc1, hz, hs, symCode]; decide
        · simp only [Cond.holds_eq, hc1, ho, hs, symCode]; decide

/-- Reading the input symbol under any invariant `inv` that exposes `rHead`, `rZero`, `rEnd`, the
input array in memory, and is preserved by setting `rCur`. -/
private theorem inputTree_spec {inp : List Bool} {c : Cfg k Bool Q inp}
    {inv : Data (regs k) → Prop} (next : Option Bool → Code .additive (regs k)) {T : ℕ}
    {post : Data (regs k) → Prop}
    (hhead : ∀ x, inv x → x.regs rHead = c.inputPos)
    (hzero : ∀ x, inv x → x.regs rZero = 0)
    (hfin : ∀ x, inv x → x.regs rEnd = inp.length + 1)
    (hinput : ∀ x, inv x → ∀ j (h : j < inp.length), x.mem (j + 1) = inp[j].toNat)
    (hcur : ∀ x u, inv x → inv (x.set rCur u))
    (hnext : ∀ x, inv x → ∃ y, ExecWithin w (next c.inputSymbol) x y T ∧ post y)
    {x : Data (regs k)} (hx : inv x) :
    ∃ y, ExecWithin w (inputTree next) x y (T + 7) ∧ post y := by
  have hh := hhead x hx
  have hz := hzero x hx
  have hf := hfin x hx
  have hpl := c.inputPos.isLt
  by_cases h0 : (c.inputPos : ℕ) = 0
  · obtain ⟨y, hy, hQ⟩ := hnext x hx
    rw [inputSymbol_eq_none_of_boundary (Or.inl h0)] at hy
    refine ⟨y, (ExecWithin.branch_pos ?_ hy).mono (by omega), hQ⟩
    simp only [Cond.holds_eq, hh, hz, h0]
  · by_cases hn : (c.inputPos : ℕ) = inp.length + 1
    · obtain ⟨y, hy, hQ⟩ := hnext x hx
      rw [inputSymbol_eq_none_of_boundary (Or.inr hn)] at hy
      refine ⟨y, (ExecWithin.branch_neg ?_ (ExecWithin.branch_pos ?_ hy)).mono (by omega), hQ⟩
      · simp only [Cond.holds_eq, hh, hz]; exact h0
      · simp only [Cond.holds_eq, hh, hf, hn]
    · have hj : (c.inputPos : ℕ) - 1 < inp.length := by omega
      have hsym : c.inputSymbol = some inp[(c.inputPos : ℕ) - 1] :=
        inputSymbolInner _ (by omega) hj
      have hmem : x.mem (x.regs rHead) = inp[(c.inputPos : ℕ) - 1].toNat := by
        rw [hh, ← hinput x hx _ hj]; congr 1; omega
      have hx₁ : inv (x.set rCur (x.mem (x.regs rHead))) := hcur x _ hx
      have hc1 : (x.set rCur (x.mem (x.regs rHead))).regs rCur =
          inp[(c.inputPos : ℕ) - 1].toNat := by wram_simp; exact hmem
      have hz₁ := hzero _ hx₁
      obtain ⟨y, hy, hQ⟩ := hnext _ hx₁
      rw [hsym] at hy
      have hn0 : ¬(Cond.eq rHead rZero).Holds x := by simp only [Cond.holds_eq, hh, hz]; exact h0
      have hne : ¬(Cond.eq rHead rEnd).Holds x := by simp only [Cond.holds_eq, hh, hf]; exact hn
      cases hb : inp[(c.inputPos : ℕ) - 1] with
      | false =>
        rw [hb] at hy
        refine ⟨y, (ExecWithin.branch_neg hn0 (ExecWithin.branch_neg hne (ExecWithin.load.seq
          (ExecWithin.branch_pos ?_ hy)))).mono (by omega), hQ⟩
        simp only [Cond.holds_eq, hc1, hz₁, hb]; rfl
      | true =>
        rw [hb] at hy
        refine ⟨y, (ExecWithin.branch_neg hn0 (ExecWithin.branch_neg hne (ExecWithin.load.seq
          (ExecWithin.branch_neg ?_ hy)))).mono (by omega), hQ⟩
        simp only [Cond.holds_eq, hc1, hz₁, hb]; decide

/-- **Generalized one-step simulation.** Dispatches on the state, input symbol, and work-tape
symbols, and runs `actCode` on the selected transition action under any invariant `inv`. -/
theorem stepCodeWith_spec {actCode : Action k Bool Q → Code .additive (regs k)}
    (δ : Q → Option Bool → (Fin k → Option Bool) → Action k Bool Q)
    {inp : List Bool} {c : Cfg k Bool Q inp} {q : Q} (hq : c.state = some q)
    {inv : Data (regs k) → Prop} {post : Data (regs k) → Prop}
    {x : Data (regs k)} (hx : inv x)
    (hstate : ∀ y, inv y → y.regs rState = stateCode e c.state)
    (hhead : ∀ y, inv y → y.regs rHead = c.inputPos)
    (hzero : ∀ y, inv y → y.regs rZero = 0)
    (hone : ∀ y, inv y → y.regs rOne = 1)
    (hfin : ∀ y, inv y → y.regs rEnd = inp.length + 1)
    (hinput : ∀ y, inv y → ∀ j (h : j < inp.length), y.mem (j + 1) = inp[j].toNat)
    (htapes : ∀ y, inv y → ∀ i : Fin k, y.mem (y.regs (rAdr i)) = symCode (c.workTapeSymbols i))
    (htmp : ∀ y u, inv y → inv (y.set rTmp u))
    (hcur : ∀ y u, inv y → inv (y.set rCur u))
    (hm : m ≤ 2 ^ w)
    (hact : ∀ y, inv y →
      ∃ z, ExecWithin w (actCode (δ q c.inputSymbol c.workTapeSymbols)) y z (8 * k + 7) ∧
        post z) :
    ∃ y, ExecWithin w (stepCodeWith actCode δ e) x y (stepCost k m) ∧ post y := by
  have hv : x.regs rState = e q := by rw [hstate x hx, hq]; rfl
  have hlt : (e q : ℕ) < m := (e q).isLt
  have he : e.symm ⟨(e q : ℕ), hlt⟩ = q := by simp only [Fin.eta, Equiv.symm_apply_apply]
  have hx' := htmp x (e q) hx
  obtain ⟨y, hy, hS⟩ := inputTree_spec (c := c) (x := x.set rTmp (e q))
    (fun a => tapesTree (fun s => actCode (δ q a s)) k fun _ => none)
    (post := post) (T := 13 * k + 7) hhead hzero hfin hinput hcur
    (fun x₁ hx₁ => (tapesTree_spec (T := 8 * k + 7) (fun s => actCode (δ q c.inputSymbol s))
      htapes hcur hzero hone hact k le_rfl _
      (fun i hi => absurd i.isLt (by omega)) x₁ hx₁).imp fun y hy => ⟨hy.1.mono (by omega), hy.2⟩)
    hx'
  refine ⟨y, (switch_exec (reg := rState) (T := 13 * k + 14) (by fin_index) _ ⟨e q, hlt⟩ hv hm
    ?_).mono ?_, hS⟩
  · simp only [hlt, ↓reduceDIte, he]; exact hy
  · wram_omega

/-- **One step.** The simulator's step code follows one step of a running configuration. -/
theorem stepCode_spec (δ : Q → Option Bool → (Fin k → Option Bool) → Action k Bool Q)
    {inp : List Bool} {c : Cfg k Bool Q inp} {q : Q} (hq : c.state = some q)
    {x : Data (regs k)} (hx : Sim e x c)
    (hfit : ∀ i, Fits w (tapeAddr k inp.length i
      (((δ q c.inputSymbol c.workTapeSymbols).apply c).workTapePos i)))
    (hbound : inp.length + 2 * k + m + 2 < 2 ^ w)
    (hout : ((δ q c.inputSymbol c.workTapeSymbols).apply c).output.length < w) :
    ∃ y, ExecWithin w (stepCode δ e) x y (stepCost k m) ∧
      Sim e y ((δ q c.inputSymbol c.workTapeSymbols).apply c) :=
  stepCodeWith_spec (actCode := actionCode e) (inv := fun y => Sim e y c)
    (post := fun y => Sim e y ((δ q c.inputSymbol c.workTapeSymbols).apply c))
    δ hq hx (fun _ hy => hy.state) (fun _ hy => hy.head) (fun _ hy => hy.consts.zero)
    (fun _ hy => hy.consts.one) (fun _ hy => hy.consts.fin) (fun _ hy => hy.input)
    (fun _ hy i => by rw [hy.tapes.adr, hy.tapes.tape]; rfl)
    (fun _ u hy => hy.set_scratch (Or.inl rfl) u) (fun _ u hy => hy.set_scratch (Or.inr rfl) u)
    (by omega) (fun _ hy => actionCode_spec _ hy hfit hbound hout)

/-- Placing the heads of the work tapes in a list without repetitions. -/
private theorem setupTapes_spec : ∀ (L : List (Fin k)), L.Nodup → ∀ {x : Data (regs k)},
    x.regs rEnd = n + 1 → n + 1 + 2 * k < 2 ^ w →
    ∃ y, ExecWithin w (setupTapes L) x y (2 * L.length + 1) ∧
      (∀ i, y.regs (rAdr i) = if i ∈ L then n + 1 + 2 * i else x.regs (rAdr i)) ∧
      (∀ d : Fin (regs k), (∀ i, d ≠ rAdr i) → d ≠ rTmp → y.regs d = x.regs d) ∧ y.mem = x.mem
  | [], _, x, _, _ => ⟨x, execWithin_skip, by simp, fun _ _ _ => rfl, rfl⟩
  | i :: L, hL, x, hx, hb => by
    obtain ⟨hiL, hL⟩ := List.nodup_cons.1 hL
    have hi := i.isLt
    have h₁ : Fits w (2 * i) := by fits
    have h₂ : Fits w ((x.set rTmp (2 * i)).regs rEnd + (x.set rTmp (2 * i)).regs rTmp) := by
      unfold Fits; wram_simp; omega
    obtain ⟨y, hy, ha, hr, hm⟩ := setupTapes_spec L hL
      (x := (x.set rTmp (2 * i)).set (rAdr i)
        ((x.set rTmp (2 * i)).regs rEnd + (x.set rTmp (2 * i)).regs rTmp))
      (by wram_simp; exact hx) hb
    refine ⟨y, ((execWithin_const h₁).seq ((execWithin_add h₂).seq hy)).mono
      (by simp only [List.length_cons]; omega), fun j => ?_, fun d hd ht => ?_, ?_⟩
    · rw [ha j]
      by_cases hj : j ∈ L
      · simp [hj]
      · by_cases hji : j = i
        · subst hji; simpa [hj] using hx
        · simp only [hj, ↓reduceIte, List.mem_cons, hji, or_self]; wram_simp
    · rw [hr d hd ht, Data.set_regs, Function.update_of_ne (hd i)]; wram_simp
    · rw [hm]; rfl

/-- **Setup.** The simulator's setup reaches a representation of the initial configuration. -/
theorem setupCode_spec (q₀ : Q) (inp : List Bool) (hbound : inp.length + 2 * k + m + 2 < 2 ^ w) :
    ∃ y, ExecWithin w (setupCode q₀ e) (Data.init (inp.map Bool.toNat)) y (2 * k + 10) ∧
      Sim e y (Cfg.init q₀ inp : Cfg k Bool Q inp) := by
  set n := inp.length
  set x₀ : Data (regs k) := Data.init (inp.map Bool.toNat)
  have hr₀ : ∀ d, x₀.regs d = 0 := fun _ => rfl
  have hm₀ : x₀.mem 0 = n := by simp [x₀, n]
  have hq := (e q₀).isLt
  refine WP.exists_execWithin ?_
  wram_exec [setupCode, hr₀, hm₀, Fits]
  refine WP.name fun x₉ hx₉ => ?_
  have h₉ : x₉.regs rEnd = n + 1 := by rw [hx₉]; wram_simp
  obtain ⟨y, hy', ha, hr, hm⟩ := setupTapes_spec (n := n) (w := w) (List.finRange k)
    (List.nodup_finRange k) h₉ (by omega)
  refine WP.of_execWithin hy' ⟨by simp only [List.length_finRange]; omega, ?_⟩
  have hy : ∀ d : Fin (regs k), (∀ i, d ≠ rAdr i) → d ≠ rTmp → y.regs d = x₉.regs d := hr
  exact
    { consts :=
        { zero := by rw [hy _ (by fin_index) (by fin_index), hx₉]; wram_simp [hr₀]
          one := by rw [hy _ (by fin_index) (by fin_index), hx₉]; wram_simp
          fin := by rw [hy _ (by fin_index) (by fin_index)]; exact h₉
          states := by rw [hy _ (by fin_index) (by fin_index), hx₉]; wram_simp
          stride := by rw [hy _ (by fin_index) (by fin_index), hx₉]; wram_simp
          lim := by rw [hy _ (by fin_index) (by fin_index), hx₉]; wram_simp; rfl }
      state := by rw [hy _ (by fin_index) (by fin_index), hx₉]; wram_simp; rfl
      head := by rw [hy _ (by fin_index) (by fin_index), hx₉]; wram_simp; simp [Cfg.init]
      val := by rw [hy _ (by fin_index) (by fin_index), hx₉]; wram_simp [hr₀]; rfl
      pow := by rw [hy _ (by fin_index) (by fin_index), hx₉]; wram_simp; rfl
      tapes :=
        { sgn := fun i => by
            rw [hy _ (by fin_index) (by fin_index), hx₉]; wram_simp [hr₀]; simp [sgnOf]
          adr := fun i => by
            rw [ha i]; simp [tapeAddr, magOf, sgnOf, n]
          tape := fun i z => by
            rw [hm, hx₉]
            simp only [Data.set_mem, x₀]
            have hlt := lt_tapeAddr k n i z
            rw [show tapeAddr k n i z = (tapeAddr k n i z - 1) + 1 by omega, Data.init_mem_succ,
              List.getD_eq_getElem?_getD,
              List.getElem?_eq_none (by simp only [List.length_map, n] at hlt ⊢; omega)]
            rfl }
      input := fun j hj => by
        rw [hm, hx₉]
        simp only [Data.set_mem, x₀, Data.init_mem_succ]
        simp [hj] }

end Pieces

/-! ## Runs -/

section Run

variable {tm : MultiTapeTM k Bool Q} {inp : List Bool}

/-- The output tape only grows. -/
theorem length_output_runFrom_mono (c : Cfg k Bool Q inp) {j j' : ℕ} (h : j ≤ j') :
    (tm.runFrom c j).output.length ≤ (tm.runFrom c j').output.length := by
  induction h with
  | refl => exact le_rfl
  | @step j' _ ih =>
    rw [MultiTapeTM.runFrom_succ]
    refine ih.trans ?_
    cases hq : (tm.runFrom c j').state with
    | none => rw [MultiTapeTM.step_of_halt hq]
    | some q => rw [MultiTapeTM.step_of_state hq]; simp [Action.apply]

variable {δ : Q → Option Bool → (Fin k → Option Bool) → Action k Bool Q}

/-- **Generalized simulation loop.** If `step` advances an invariant `inv` by one machine step
within `stepCost k m` instructions whenever the machine has not halted, then the simulator loop
reaches the halting configuration at `t₀ = j + d` within `d * (stepCost k m + 2) + 2` instructions.
-/
theorem loop_spec_of_step {step : Code .additive (regs k)}
    {inv : Data (regs k) → Cfg k Bool Q inp → Prop}
    (hδ : ∀ q a s, tm.tr q a s = δ q a s) (e : Q ≃ Fin m) {w t₀ : ℕ}
    (hstate : ∀ x c, inv x c → x.regs rState = stateCode e c.state)
    (hstates : ∀ x c, inv x c → x.regs rStates = m)
    (hrun : ∀ j < t₀, (tm.runFrom (tm.initCfg inp) j).state ≠ none)
    (hhalt : (tm.runFrom (tm.initCfg inp) t₀).state = none)
    (hstep : ∀ j < t₀, ∀ q, (tm.runFrom (tm.initCfg inp) j).state = some q →
      tm.runFrom (tm.initCfg inp) (j + 1) =
        (δ q (tm.runFrom (tm.initCfg inp) j).inputSymbol
          (tm.runFrom (tm.initCfg inp) j).workTapeSymbols).apply
          (tm.runFrom (tm.initCfg inp) j) →
      ∀ x, inv x (tm.runFrom (tm.initCfg inp) j) →
        ∃ y, ExecWithin w step x y (stepCost k m) ∧
          inv y ((δ q (tm.runFrom (tm.initCfg inp) j).inputSymbol
            (tm.runFrom (tm.initCfg inp) j).workTapeSymbols).apply
            (tm.runFrom (tm.initCfg inp) j)))
    (d : ℕ) :
    ∀ j (x : Data (regs k)), j + d = t₀ → inv x (tm.runFrom (tm.initCfg inp) j) →
      ∃ y, ExecWithin w (.loop (.lt rState rStates) step) x y
        (d * (stepCost k m + 2) + 2) ∧ inv y (tm.runFrom (tm.initCfg inp) t₀) := by
  induction d with
  | zero =>
    intro j x hj hx
    simp only [Nat.add_zero] at hj
    subst hj
    refine ⟨x, (ExecWithin.loop_exit ?_).mono (by omega), hx⟩
    simp only [Cond.holds_lt, hstate _ _ hx, hstates _ _ hx, hhalt, stateCode]; omega
  | succ d ih =>
    intro j x hj hx
    have hjt : j < t₀ := by omega
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 (hrun j hjt)
    have hstep_eq : tm.runFrom (tm.initCfg inp) (j + 1) =
        (δ q (tm.runFrom (tm.initCfg inp) j).inputSymbol
          (tm.runFrom (tm.initCfg inp) j).workTapeSymbols).apply
          (tm.runFrom (tm.initCfg inp) j) := by
      rw [MultiTapeTM.runFrom_succ, MultiTapeTM.step_of_state hq, hδ]
    obtain ⟨y₁, h₁, hy₁⟩ := hstep j hjt q hq hstep_eq x hx
    rw [← hstep_eq] at hy₁
    obtain ⟨y, h₂, hy⟩ := ih (j + 1) y₁ (by omega) hy₁
    refine ⟨y, (ExecWithin.loop_iter ?_ h₁ h₂).mono (by rw [Nat.succ_mul]; omega), hy⟩
    simp only [Cond.holds_lt, hstate _ _ hx, hstates _ _ hx, hq, stateCode]
    exact (e q).isLt

/-- **The loop.** From a representation of the configuration after `j` steps, the loop of the
simulator reaches a representation of the halting configuration after `t₀ = j + d` steps, within
`d (stepCost k m + 2) + 2` instructions. -/
theorem loop_spec (hδ : ∀ q a s, tm.tr q a s = δ q a s) (e : Q ≃ Fin m) {w t₀ : ℕ}
    (hrun : ∀ j < t₀, (tm.runFrom (tm.initCfg inp) j).state ≠ none)
    (hhalt : (tm.runFrom (tm.initCfg inp) t₀).state = none)
    (hfit : ∀ j ≤ t₀, ∀ i,
      Fits w (tapeAddr k inp.length i ((tm.runFrom (tm.initCfg inp) j).workTapePos i)))
    (hbound : inp.length + 2 * k + m + 2 < 2 ^ w)
    (hout : ∀ j ≤ t₀, (tm.runFrom (tm.initCfg inp) j).output.length < w) (d : ℕ) :
    ∀ j (x : Data (regs k)), j + d = t₀ → Sim e x (tm.runFrom (tm.initCfg inp) j) →
      ∃ y, ExecWithin w (.loop (.lt rState rStates) (stepCode δ e)) x y
        (d * (stepCost k m + 2) + 2) ∧ Sim e y (tm.runFrom (tm.initCfg inp) t₀) :=
  loop_spec_of_step (inv := Sim e) hδ e (fun _ _ hx => hx.state) (fun _ _ hx => hx.consts.states)
    hrun hhalt (fun j hjt q hq hstep _ hx =>
      stepCode_spec δ hq hx (hstep ▸ hfit (j + 1) (by omega)) hbound
        (hstep ▸ hout (j + 1) (by omega))) d

/-- No structured program over `Basis.additive` reads the word size. -/
theorem _root_.Cslib.WordRAM.Code.not_readsWidth_additive {r : ℕ} (c : Code .additive r) :
    ¬ c.ReadsWidth := by
  induction c with
  | skip => exact id
  | op o =>
    cases o with
    | const | copy | load | store => exact id
    | alu f _ _ =>
      rcases f with ⟨f, hf⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;>
        simp [Code.ReadsWidth, Op.ReadsWidth, Basis.additive, Basis.restrict, Basis.standard]
  | seq _ _ ih₁ ih₂ => exact fun h => h.elim ih₁ ih₂
  | branch _ _ _ ih₁ ih₂ => exact fun h => h.elim ih₁ ih₂
  | loop _ _ ih | loopUntil _ _ ih => exact ih
  | rand => exact id

/-- The simulator reaches a representation of the whole halting configuration before its
final `halt`. In particular, `Sim.tapes` lets a caller read any work-tape symbol from memory
even when the machine halts before the time bound `t`. -/
theorem exec_simCode (hδ : ∀ q a s, tm.tr q a s = δ q a s) (e : Q ≃ Fin m) {t : ℕ}
    (ht : (tm.runFrom (tm.initCfg inp) t).state = none) {w : ℕ}
    (hw : simBound k m inp.length t < 2 ^ w)
    (hout : (tm.runFrom (tm.initCfg inp) t).output.length < w) :
    ∃ y, ExecWithin w (simCode δ tm.q₀ e) (Data.init (inp.map Bool.toNat)) y (simTime k m t - 1) ∧
      Sim e y (tm.runFrom (tm.initCfg inp) t) := by
  obtain ⟨t₀, ht₀, hhalts⟩ := MultiTapeTM.exists_haltsAt ht
  have hk : 2 * k ≤ 2 * k * (t + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hbound : inp.length + 2 * k + m + 2 < 2 ^ w := by wram_omega [hw]
  have hfit : ∀ j ≤ t₀, ∀ i,
      Fits w (tapeAddr k inp.length i ((tm.runFrom (tm.initCfg inp) j).workTapePos i)) := by
    intro j hj i
    have habs := abs_le.1 (MultiTapeTM.abs_workTapePos_runFrom_le (tm := tm) inp j i)
    have h1 := tapeAddr_lt (n := inp.length) i
      (z := (tm.runFrom (tm.initCfg inp) j).workTapePos i) (d := t) (by omega)
    wram_omega [hw]
  have hout' : ∀ j ≤ t₀, (tm.runFrom (tm.initCfg inp) j).output.length < w :=
    fun j hj => lt_of_le_of_lt (length_output_runFrom_mono _ (hj.trans ht₀)) hout
  obtain ⟨x, hx₁, hsx⟩ := setupCode_spec (e := e) (w := w) tm.q₀ inp hbound
  obtain ⟨y, hy₁, hsy⟩ := loop_spec (δ := δ) hδ e (fun _ => hhalts.not_halted) hhalts.halted hfit
    hbound hout' t₀ 0 x (by omega) hsx
  refine ⟨y, (hx₁.seq hy₁).mono ?_, ?_⟩
  · unfold simTime; stride_omega
  · rwa [hhalts.runFrom_eq ht₀]

/-- **Turing machines on the word RAM.** Let `tm` be a machine with `k` work tapes and transition
function `δ`, whose states are numbered by `e`. If `tm` halts on `inp` within `t` steps, then at
every word size `w` whose words hold `simBound k m |inp| t` and the length of the output tape, the
simulator halts on `inp.map Bool.toNat` within `simTime k m t` instructions, returning the output
tape read as a little-endian binary number. -/
theorem executes_simProgram (hδ : ∀ q a s, tm.tr q a s = δ q a s) (e : Q ≃ Fin m) {t : ℕ}
    (ht : (tm.runFrom (tm.initCfg inp) t).state = none) {w : ℕ}
    (hw : simBound k m inp.length t < 2 ^ w)
    (hout : (tm.runFrom (tm.initCfg inp) t).output.length < w) :
    ∃ n ≤ simTime k m t, Executes w (simProgram δ tm.q₀ e) (State.init (inp.map Bool.toNat))
      (BitString.lsbValue (tm.runFrom (tm.initCfg inp) t).output) n := by
  obtain ⟨y, ⟨n, hn, hexec⟩, hsim⟩ := exec_simCode hδ e ht hw hout
  refine ⟨n + 1, by unfold simTime at hn ⊢; omega, ?_⟩
  have h := hexec.executes rVal
  rwa [hsim.val] at h

end Run

/-! ## Polynomial time -/

section PolyTime

variable {α β : Type*}

/-- At word size `logWidth (D + d) n`, words hold numbers below `D (n + 1) ^ d`. -/
theorem lt_two_pow_logWidth (D d n : ℕ) : D * (n + 1) ^ d < 2 ^ logWidth (D + d) n := by
  unfold logWidth
  have : D + (Nat.log 2 n + 1) * d ≤ (D + d) * (Nat.log 2 n + 1) := by nlinarith
  nat_log

/-- `simBound K m n (t n)` is polynomially bounded whenever `t` is. -/
private theorem polynomiallyBounded_simBound (K m : ℕ) {t : ℕ → ℕ} (ht : PolynomiallyBounded t) :
    PolynomiallyBounded fun n => simBound K m n (t n) :=
  ((((PolynomiallyBounded.id.add (PolynomiallyBounded.const 1)).add
    ((PolynomiallyBounded.const (2 * K)).mul (ht.add (PolynomiallyBounded.const 1)))).add
    (PolynomiallyBounded.const m)).add (PolynomiallyBounded.const 2))

/-- Simulating a multi-tape Turing machine at logarithmic word width: if `tm` computes `f` within
polynomially bounded time `t` and every encoded output is shorter than `logWidth cOut |encIn a|`,
then at every word size `w ≥ logWidth c |encIn a|` (for some `c > 0`), `simProgram` executes on
`(encIn a).map Bool.toNat` in at most `simTime K |Q| (t |encIn a|)` steps and returns
`BitString.lsbValue (encOut (f a))`. -/
theorem exists_logWidth_simProgram {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f : α → β} {t : ℕ → ℕ} (ht : PolynomiallyBounded t) {K : ℕ} {Q : Type} [Fintype Q]
    (tm : Turing.MultiTapeTM K Bool Q)
    (htm : ∀ a,
      (tm.runFrom (tm.initCfg (encIn a)) (t (encIn a).length)).state = none ∧
      (tm.runFrom (tm.initCfg (encIn a)) (t (encIn a).length)).output = encOut (f a))
    (cOut : ℕ) (houtLen : ∀ a, (encOut (f a)).length < logWidth cOut (encIn a).length) :
    ∃ c : ℕ, 0 < c ∧
      ∀ a w, logWidth c (encIn a).length ≤ w →
        ∃ n, n ≤ simTime K (Fintype.card Q) (t (encIn a).length) ∧
          Executes w (simProgram tm.tr tm.q₀ (Fintype.equivFin Q))
            (State.init ((encIn a).map Bool.toNat))
            (BitString.lsbValue (encOut (f a))) n := by
  obtain ⟨D, e, hD⟩ :=
    polynomiallyBounded_iff_le.1 (polynomiallyBounded_simBound K (Fintype.card Q) ht)
  refine ⟨D + e + cOut + 1, by omega, fun a w hw => ?_⟩
  obtain ⟨hhalt, hout⟩ := htm a
  have hb : simBound K (Fintype.card Q) (encIn a).length (t (encIn a).length) < 2 ^ w :=
    calc _ ≤ D * ((encIn a).length + 1) ^ e := hD _
      _ < 2 ^ logWidth (D + e) (encIn a).length := lt_two_pow_logWidth _ _ _
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num)
        ((logWidth_mono (by omega) le_rfl).trans hw)
  have hlt : (encOut (f a)).length < w :=
    (houtLen a).trans_le ((logWidth_mono (by omega) le_rfl).trans hw)
  obtain ⟨n, hn, hex⟩ := executes_simProgram (fun _ _ _ => rfl) (Fintype.equivFin Q) hhalt hb
    (hout ▸ hlt)
  exact ⟨n, hn, hout ▸ hex⟩

/-- **Polynomial-time Turing machines on the word RAM.** A function computable in polynomial time
by a multi-tape Turing machine is computed by one fixed word-RAM program over `Basis.additive`, on
the input bits as words, within a polynomial number of instructions, at every word size above a
polynomial threshold. The program returns the encoded output read as a little-endian binary
number. The threshold is polynomial because one word holds the whole output. -/
theorem _root_.Turing.MultiTapeTM.ComputableInPolyTime.exists_wordRAM {f : α → β}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    (h : Turing.MultiTapeTM.ComputableInPolyTime f encIn encOut) :
    ∃ (r : ℕ) (p : Program .additive r) (T W : ℕ → ℕ), PolynomiallyBounded T ∧
      PolynomiallyBounded W ∧ p.ComputesInTime (fun _ a => (encIn a).map Bool.toNat)
        (fun a _ => T (encIn a).length) (fun a w => W (encIn a).length ≤ w)
        (fun a => BitString.lsbValue (encOut (f a))) := by
  obtain ⟨t, s, ht, -, K, Q, hfin, tm, htm⟩ := h
  have := Fintype.ofFinite Q
  refine ⟨regs K, simProgram tm.tr tm.q₀ (Fintype.equivFin Q),
    fun n => simTime K (Fintype.card Q) (t n), fun n => simBound K (Fintype.card Q) n (t n) + t n,
    ?_, (polynomiallyBounded_simBound K (Fintype.card Q) ht).add ht, fun a w hw _ => ?_⟩
  · unfold simTime; exact (PolynomiallyBounded.const _).add (ht.mul (.const _))
  · beta_reduce at hw
    obtain ⟨hhalt, hout⟩ := (htm a).runFrom_of_le le_rfl
    beta_reduce at hhalt hout
    have hlen := MultiTapeTM.length_output_runFrom_le tm (tm.initCfg (encIn a)) (t (encIn a).length)
    have h0 : (tm.initCfg (encIn a)).output.length = 0 := rfl
    have hb : simBound K (Fintype.card Q) (encIn a).length (t (encIn a).length) < 2 ^ w :=
      Nat.lt_two_pow_self.trans_le' (by omega)
    obtain ⟨n, hn, hex⟩ := executes_simProgram (fun _ _ _ => rfl) (Fintype.equivFin Q) hhalt hb
      (by wram_omega [hw])
    rw [hout] at hex
    exact ⟨n, hex, hn⟩

/-- **Polynomial-time Turing machines on the word RAM**, for binary outputs: the program returns
the value itself. -/
theorem _root_.Turing.MultiTapeTM.ComputableInPolyTime.exists_wordRAM_nat {f : α → ℕ}
    {encIn : α ↪ List Bool}
    (h : Turing.MultiTapeTM.ComputableInPolyTime f encIn Turing.MultiTapeTM.encNat) :
    ∃ (r : ℕ) (p : Program .additive r) (T W : ℕ → ℕ), PolynomiallyBounded T ∧
      PolynomiallyBounded W ∧ p.ComputesInTime (fun _ a => (encIn a).map Bool.toNat)
        (fun a _ => T (encIn a).length) (fun a w => W (encIn a).length ≤ w) f := by
  obtain ⟨r, p, T, W, hT, hW, hp⟩ := h.exists_wordRAM
  have hf : (fun a => BitString.lsbValue (Turing.MultiTapeTM.encNat (f a))) = f :=
    funext fun a => by rw [Turing.MultiTapeTM.encNat_apply, BitString.lsbValue_bits]
  exact ⟨r, p, T, W, hT, hW, hf ▸ hp⟩

end PolyTime

end Cslib.WordRAM.OfTuring
