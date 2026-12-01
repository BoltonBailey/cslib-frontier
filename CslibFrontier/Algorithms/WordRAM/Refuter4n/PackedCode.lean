/-
Copyright (c) 2026 Ryan Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan Anderson
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedOps
public import CslibFrontier.Algorithms.WordRAM.Refuter4n.InputLayout
public import CslibFrontier.Algorithms.WordRAM.XORSATDense
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.CountingLoop
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.GetD
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Word-RAM code for the packed state of the `4n - 9d` refuter

Standard-basis Word-RAM routines on the memory image of the packed state `PackedState`, each with
an execution theorem in a caller-given memory window, in the library's Word-RAM cost model
(`Cslib.WordRAM.ExecWithin`: every instruction is charged). This file is the first part of the
step code of issue `#4322` (Milestone 4); it claims no running time for a step or for the refuter.

**Register file.** All routines run in `Code .standard 32`. Registers `0` to `13` form the callee
bank (`calleeBank`, the identity embedding of `Fin 14`) in which the dense elimination routines
`XORSATDense.elimPass` and `XORSATDense.elimCode` run, so every register from `14` on survives a
call (`calleeBank_injective`, `calleeBank_val`, `calleeBank_ne`). The arguments of the routines
live in the registers of `Reg`.

**Memory image.** The packed state lives at the addresses of a `Layout` and is described by the
predicate `Stored` of `InputLayout`, the one that `exec_initCode` establishes. `Stored` does not
relate the sizes of the layout to the table lengths of the state, so the execution theorems take
the lengths they need as separate hypotheses. `Stored.gateRow`, `Stored.eqnRow`, `Stored.phiRow`
and `Stored.pair` read the words of a stored state, row by row; `Stored.of_words` of `InputLayout`
is the other direction. `Stored.of_eq_below` keeps a stored state with at most `L.N` gate rows,
`L.E` equation words, `L.n` parameter rows and `L.N` pair records over a memory that agrees with
it below `L.top`.

**Row substitution.** Substituting the name `v` by the row `u` in a row `r` (`substWord v u r`) is
the elimination step `elimWord v (2 ^ v ^^^ u) r` with pivot word `2 ^ v ^^^ u`
(`substWord_eq_elimWord`). The substitution pass `substPass` over a window of rows is therefore one
call of `XORSATDense.elimPass`, after six instructions that set its arguments.

## Main definitions

* `Cslib.Algorithms.WordRAM.Refuter4n.calleeBank`: the callee bank of the dense elimination
  routines.
* `Cslib.Algorithms.WordRAM.Refuter4n.Reg.passBase`, `Reg.passLen`, `Reg.passVar`,
  `Reg.passWord`: the argument registers of `substPass`; `Reg.argA`, `Reg.argB`, `Reg.argC`,
  `Reg.argD`, `Reg.argN`, `Reg.result`: the argument and result registers of the word primitives;
  `Reg.base`, `Reg.numE`: the base address of the image and the number of equation words;
  `Reg.wT`, `Reg.wQ`, `Reg.wS`: scratch registers below `14` of the word primitives and of the
  routines on the image.
* `Cslib.Algorithms.WordRAM.Refuter4n.substPass`: substitution of a name by a row in every row of
  a window, a fixed `Code .standard 32`.
* `Cslib.Algorithms.WordRAM.Refuter4n.clearBitCode`, `setBitCode`, `argWordCode`, `litWordCode`,
  `substOutCode`: the word primitives `clearBit`, `setBit`, `argWord`, `litWordOf` and
  `substOut` of `PackedOps`, fixed `Code .standard 32`.
* `Cslib.Algorithms.WordRAM.Refuter4n.GateRowAt`: a gate row in memory, as a row of a window;
  `GateRowAt.words` reads its three words at the addresses `G + (J + J + J)`, `+ 1`, `+ 1 + 1`
  that the routines compute.
* `Cslib.Algorithms.WordRAM.Refuter4n.substStateCode`: the packed substitution step
  `PackedState.subst` on the memory image, a fixed `Code .standard 32`.
* `Cslib.Algorithms.WordRAM.Refuter4n.gatePass`: rerouting of a name to a literal in every gate
  row of a window (`substRow`), a fixed `Code .standard 32`.

## Main results

* `Cslib.Algorithms.WordRAM.Refuter4n.substWord_eq_elimWord`: row substitution is an elimination
  step.
* `Cslib.Algorithms.WordRAM.Refuter4n.exec_substPass`: `substPass` replaces every row `r` of a
  caller-given window by `substWord v u r` within `14 m + 9` instructions, and preserves every
  cell outside the window and every register from `14` on.
* `Cslib.Algorithms.WordRAM.Refuter4n.exec_clearBitCode`, `exec_setBitCode`, `exec_argWordCode`,
  `exec_litWordCode`, `exec_substOutCode`: each word primitive computes its `PackedOps` word in a
  constant number of instructions (at most `4`, `3`, `6`, `8`, `9`) under the width hypotheses
  of its theorem, changing no memory and no register from `14` on.
* `Cslib.Algorithms.WordRAM.Refuter4n.Stored.subst`: substitution in the gate and equation tables
  and the output code, keeping every other cell, gives the image of `PackedState.subst`.
* `Cslib.Algorithms.WordRAM.Refuter4n.exec_substStateCode`: `substStateCode` turns the image of
  `P` at a layout `L` into the image of `P.subst L.N v la ln` within `37 L.N + 14 L.E + 49`
  instructions, with its register and memory frame.
* `Cslib.Algorithms.WordRAM.Refuter4n.exec_gatePass`: `gatePass` replaces every gate row `r` of a
  caller-given window of `m` rows by `substRow v la ln r` within `37 m + 7` instructions, and
  preserves every cell outside the window and every register from `14` on.
-/

public section

namespace Cslib.Algorithms.WordRAM.Refuter4n

open Cslib.WordRAM
open Cslib.Algorithms.WordRAM.XORSATDense

/-- The callee bank: registers `0` to `13` of the step code, where the dense elimination routines
run. -/
def calleeBank : Fin 14 → Fin 32 := Fin.castLE (by decide)

/-- The callee bank is an injective embedding. -/
theorem calleeBank_injective : calleeBank.Injective := Fin.castLE_injective _

/-- The callee bank keeps the register number. -/
theorem calleeBank_val (j : Fin 14) : (calleeBank j).val = j.val := by simp [calleeBank]

/-- A register from `14` on is outside the callee bank. -/
theorem calleeBank_ne {i : Fin 32} (hi : 14 ≤ i.val) (j : Fin 14) : calleeBank j ≠ i := by
  intro h
  have := congrArg Fin.val h
  simp only [calleeBank, Fin.val_castLE] at this
  omega

namespace Reg

-- Registers `18` to `22`, `30` and `31` are free here; the later parts of the step code name them
-- where they first use them.

/-- The base address of the window of a pass. -/
abbrev passBase : Fin 32 := 14
/-- The number of rows of the window of a pass. -/
abbrev passLen : Fin 32 := 15
/-- The substituted name of a pass. -/
abbrev passVar : Fin 32 := 16
/-- The substituted row of a pass. -/
abbrev passWord : Fin 32 := 17
/-- First argument of a word primitive. -/
abbrev argA : Fin 32 := 23
/-- Second argument of a word primitive. -/
abbrev argB : Fin 32 := 24
/-- Third argument of a word primitive. -/
abbrev argC : Fin 32 := 25
/-- Fourth argument of a word primitive. -/
abbrev argD : Fin 32 := 26
/-- The name bound `N` of a word primitive. -/
abbrev argN : Fin 32 := 27
/-- The result of a word primitive (a register of the callee bank). -/
abbrev result : Fin 32 := 13
/-- The base address of the image of the packed state. -/
abbrev base : Fin 32 := 28
/-- The number `E` of equation words. -/
abbrev numE : Fin 32 := 29
/-- First scratch register of the word primitives and of the routines on the image (a register of
the callee bank). -/
abbrev wT : Fin 32 := 12
/-- Second scratch register of the word primitives and of the routines on the image (a register of
the callee bank). -/
abbrev wQ : Fin 32 := 11
/-- Third scratch register of the word primitives and of the routines on the image (a register of
the callee bank). -/
abbrev wS : Fin 32 := 10

end Reg

open Reg (wT wQ wS)

/-! ### Row substitution as an elimination step -/

/-- Substituting the name `x` by the row `u` is the elimination step at column `x` with pivot word
`2 ^ x ^^^ u`. -/
theorem substWord_eq_elimWord (x u r : ℕ) : substWord x u r = elimWord x (2 ^ x ^^^ u) r := by
  unfold substWord elimWord
  split_ifs <;> simp only [Nat.xor_assoc]

/-! ### The substitution pass -/

/-- Number of rows in the callee bank. -/
private abbrev cM : Fin 32 := 1
/-- Base address in the callee bank. -/
private abbrev cBase : Fin 32 := 2
/-- Constant one in the callee bank. -/
private abbrev cOne : Fin 32 := 3
/-- Column in the callee bank. -/
private abbrev cC : Fin 32 := 5
/-- Pivot word in the callee bank. -/
private abbrev cPiv : Fin 32 := 10

open Reg in
/-- Set the arguments of `elimPass`: one, rows, base, column `v`, pivot word `2 ^ v ^^^ u`. -/
private def substPrep : Code .standard 32 := ram[
  cOne ← #1; cM ← passLen; cBase ← passBase; cC ← passVar; cPiv ← cOne <<< passVar;
  cPiv ← cPiv ^^^ passWord ]

/-- Substitute the name in register `Reg.passVar` by the row in register `Reg.passWord` in every
row of the window of `Reg.passLen` words at `Reg.passBase` (`exec_substPass`). -/
def substPass : Code .standard 32 := .seq substPrep (elimPass.rename calleeBank)

private theorem exec_substPrep {w n v u : ℕ} (x : Data 32) (hv : x.regs Reg.passVar = v)
    (hu : x.regs Reg.passWord = u) (hvn : v ≤ n) (hun : u < 2 ^ (n + 1))
    (hn : Fits w (2 ^ (n + 1) - 1)) :
    ∃ y, ExecWithin w substPrep x y 6 ∧ y.mem = x.mem ∧
      (∀ i : Fin 32, 14 ≤ i.val → y.regs i = x.regs i) ∧
      y.regs cM = x.regs Reg.passLen ∧ y.regs cBase = x.regs Reg.passBase ∧ y.regs cOne = 1 ∧
      y.regs cC = v ∧ y.regs cPiv = 2 ^ v ^^^ u := by
  have hpw : 2 ^ v < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hfp : Fits w (2 ^ v) := hn.of_le (by omega)
  have hfx : Fits w (2 ^ v ^^^ u) := hn.of_le (by have := Nat.xor_lt_two_pow hpw hun; omega)
  have h1 : Fits w 1 := hfp.of_le Nat.one_le_two_pow
  refine WP.exists_execWithin ?_
  wram_exec [substPrep, hv, hu, h1, hfp, hfx, Nat.shiftLeft_eq, one_mul]
  exact ⟨rfl, fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | wram_simp,
    by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩

/-- **The substitution pass in a caller-given memory window.** Let the caller's state `x` hold a
base address `a`, the number `m` of rows, a name `v ≤ n` and a row `u < 2 ^ (n + 1)` in the
registers `Reg.passBase`, `Reg.passLen`, `Reg.passVar` and `Reg.passWord`, with the row
`W[j] < 2 ^ (n + 1)` at address `a + j` for `j < m`. Memory outside this window and the other
registers are arbitrary. At every width `w` at which `a + m` and `2 ^ (n + 1) - 1` fit,
`substPass` replaces cell `a + j` by `substWord v u W[j]` within `14 m + 9` instructions,
preserves every register from `14` on, and preserves every memory cell outside `[a, a + m)`. -/
theorem exec_substPass {w n a v u : ℕ} (W : List ℕ) (x : Data 32)
    (ha : x.regs Reg.passBase = a) (hm : x.regs Reg.passLen = W.length)
    (hv : x.regs Reg.passVar = v) (hu : x.regs Reg.passWord = u) (hvn : v ≤ n)
    (hun : u < 2 ^ (n + 1)) (hn : Fits w (2 ^ (n + 1) - 1))
    (hmfit : Fits w (a + W.length))
    (hmem : ∀ j < W.length, x.mem (a + j) = W.getD j 0)
    (hWlt : ∀ r ∈ W, r < 2 ^ (n + 1)) :
    ∃ y, ExecWithin w substPass x y (14 * W.length + 9) ∧
      (∀ i : Fin 32, 14 ≤ i.val → y.regs i = x.regs i) ∧
      (∀ j < W.length, y.mem (a + j) = substWord v u (W.getD j 0)) ∧
      ∀ c, (c < a ∨ a + W.length ≤ c) → y.mem c = x.mem c := by
  have hpw : 2 ^ v < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  obtain ⟨y₀, he₀, hm₀, hr₀, h1, h2, h3, h5, h10⟩ := exec_substPrep x hv hu hvn hun hn
  obtain ⟨z, hz, -, hzm, hzf⟩ := exec_elimPass (n := n) W (y₀.comap calleeBank)
    (h1.trans hm) (h2.trans ha) h3 hmfit hn
    (fun j hj => by rw [Data.comap_mem, hm₀]; exact hmem j hj)
    hWlt (by change y₀.regs cPiv < 2 ^ (n + 1); rw [h10]; exact Nat.xor_lt_two_pow hpw hun)
  obtain ⟨y, hy, ⟨hym, hyf⟩, hfr⟩ := ExecWithin.rename_post calleeBank_injective
    (Q := fun z => (∀ j < W.length, z.mem (a + j) = elimWord v (2 ^ v ^^^ u) (W.getD j 0)) ∧
      ∀ c, (c < a ∨ a + W.length ≤ c) → z.mem c = y₀.mem c)
    ⟨z, hz, fun j hj =>
      (hzm j hj).trans (congrArg₂ (fun c pv => elimWord c pv (W.getD j 0)) h5 h10),
      fun c hc => hzf c hc⟩
  refine ⟨y, (he₀.seq hy).mono (by omega), fun i hi => ?_, fun j hj => ?_, fun c hc => ?_⟩
  · rw [hfr i (calleeBank_ne hi), hr₀ i hi]
  · exact (hym j hj).trans (substWord_eq_elimWord _ _ _).symm
  · exact (hyf c hc).trans (congrFun hm₀ c)

/-! ### Word primitives

Straight-line or one-branch routines that compute the word operations of `PackedOps` from
argument registers into `Reg.result`, using only registers below `14`. -/

open Reg in
/-- `clearBit` of `Reg.argA` at the index `Reg.argB`, into `Reg.result` (`exec_clearBitCode`). -/
def clearBitCode : Code .standard 32 := ram[
  result ← #1; result ← result <<< argB; result ← argA &&& result; result ← argA ^^^ result ]

/-- At every width at which `a` and `2 ^ i` fit, `clearBitCode` computes `clearBit a i` in `4`
instructions, changing no memory and no register from `14` on. -/
theorem exec_clearBitCode {w a i : ℕ} (x : Data 32) (ha : x.regs Reg.argA = a)
    (hi : x.regs Reg.argB = i) (hfa : Fits w a) (hfi : Fits w (2 ^ i)) :
    ∃ y, ExecWithin w clearBitCode x y 4 ∧ y.mem = x.mem ∧
      (∀ j : Fin 32, 14 ≤ j.val → y.regs j = x.regs j) ∧ y.regs Reg.result = clearBit a i := by
  have h1 : Fits w 1 := hfi.of_le Nat.one_le_two_pow
  have hand : Fits w (a &&& 2 ^ i) := hfa.of_le Nat.and_le_left
  have hxor : Fits w (a ^^^ (a &&& 2 ^ i)) := Nat.xor_lt_two_pow hfa hand
  refine WP.exists_execWithin ?_
  wram_exec [clearBitCode, ha, hi, h1, hfi, hand, hxor, Nat.shiftLeft_eq, one_mul]
  exact ⟨rfl, fun j hj => by fin_cases j <;> first | exact absurd hj (by decide) | wram_simp,
    by wram_simp [clearBit]⟩

open Reg in
/-- `setBit` of `Reg.argA` at the index `Reg.argB`, into `Reg.result` (`exec_setBitCode`). -/
def setBitCode : Code .standard 32 := ram[
  result ← #1; result ← result <<< argB; result ← argA ||| result ]

/-- At every width at which `a` and `2 ^ i` fit, `setBitCode` computes `setBit a i` in `3`
instructions, changing no memory and no register from `14` on. -/
theorem exec_setBitCode {w a i : ℕ} (x : Data 32) (ha : x.regs Reg.argA = a)
    (hi : x.regs Reg.argB = i) (hfa : Fits w a) (hfi : Fits w (2 ^ i)) :
    ∃ y, ExecWithin w setBitCode x y 3 ∧ y.mem = x.mem ∧
      (∀ j : Fin 32, 14 ≤ j.val → y.regs j = x.regs j) ∧ y.regs Reg.result = setBit a i := by
  have h1 : Fits w 1 := hfi.of_le Nat.one_le_two_pow
  have hor : Fits w (a ||| 2 ^ i) := Nat.or_lt_two_pow hfa hfi
  refine WP.exists_execWithin ?_
  wram_exec [setBitCode, ha, hi, h1, hfi, hor, Nat.shiftLeft_eq, one_mul]
  exact ⟨rfl, fun j hj => by fin_cases j <;> first | exact absurd hj (by decide) | wram_simp,
    by wram_simp [setBit]⟩

open Reg in
/-- `argWord` of the name bound `Reg.argN` and the argument code `Reg.argA`, into
`Reg.result` (`exec_argWordCode`). -/
def argWordCode : Code .standard 32 := ram[
  wT ← #2;
  if argA < wT then [ result ← argA <<< argN ] else [ wT ← argA - wT; result ← #1;
    result ← result <<< wT ] ]

/-- `argWordCode` computes `argWord N a` for an argument code `a < N + 2` in at most `6`
instructions at every width `w ≥ 4` at which `2 ^ (N + 1) - 1` fits, changing no memory and no
register from `14` on. -/
theorem exec_argWordCode {w N a : ℕ} (x : Data 32) (ha : x.regs Reg.argA = a)
    (hN : x.regs Reg.argN = N) (haN : a < N + 2) (h4 : 4 ≤ w) (hn : Fits w (2 ^ (N + 1) - 1)) :
    ∃ y, ExecWithin w argWordCode x y 6 ∧ y.mem = x.mem ∧
      (∀ j : Fin 32, 14 ≤ j.val → y.regs j = x.regs j) ∧
      y.regs Reg.result = argWord N a := by
  have hlt := argWord_lt haN
  have hfw : Fits w (argWord N a) := hn.of_le (by omega)
  have h2 : Fits w 2 := Nat.lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) h4)
  refine WP.exists_execWithin ?_
  unfold argWordCode
  by_cases hc : a < 2
  · have hv : Fits w (a * 2 ^ N) := by simpa only [argWord, hc, ↓reduceIte] using hfw
    wram_exec [ha, hN, h2, hc, hv, Nat.shiftLeft_eq]
    exact ⟨rfl, fun j hj => by fin_cases j <;> first | exact absurd hj (by decide) | wram_simp,
      by wram_simp [argWord, hc]⟩
  · have hv : Fits w (2 ^ (a - 2)) := by simpa only [argWord, hc, ↓reduceIte] using hfw
    have h1 : Fits w 1 := hv.of_le Nat.one_le_two_pow
    have hs : Fits w (a - 2) := hv.of_le (Nat.lt_two_pow_self).le
    wram_exec [ha, hN, h2, hc, hv, h1, hs, Nat.shiftLeft_eq, one_mul]
    exact ⟨rfl, fun j hj => by fin_cases j <;> first | exact absurd hj (by decide) | wram_simp,
      by wram_simp [argWord, hc]⟩

open Reg in
/-- The row `litWordOf` of the literal with argument code `Reg.argA` and negation bit `Reg.argC`,
at the name bound `Reg.argN`, into `Reg.result` (`exec_litWordCode`). -/
def litWordCode : Code .standard 32 :=
  .seq argWordCode (ram[ wT ← argC <<< argN; result ← result ^^^ wT ])

/-- `litWordCode` computes `litWordOf N la ln` for an argument code `la < N + 2` and a negation
bit `ln ≤ 1` in at most `8` instructions at every width `w ≥ 4` at which `2 ^ (N + 1) - 1` fits,
changing no memory and no register from `14` on. -/
theorem exec_litWordCode {w N la ln : ℕ} (x : Data 32) (ha : x.regs Reg.argA = la)
    (hl : x.regs Reg.argC = ln) (hN : x.regs Reg.argN = N) (haN : la < N + 2) (hln : ln ≤ 1)
    (h4 : 4 ≤ w) (hn : Fits w (2 ^ (N + 1) - 1)) :
    ∃ y, ExecWithin w litWordCode x y 8 ∧ y.mem = x.mem ∧
      (∀ j : Fin 32, 14 ≤ j.val → y.regs j = x.regs j) ∧
      y.regs Reg.result = litWordOf N la ln := by
  obtain ⟨y₀, he₀, hm₀, hr₀, hres⟩ := exec_argWordCode x ha hN haN h4 hn
  have hpow : 2 ^ N < 2 ^ (N + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hfl : Fits w (ln * 2 ^ N) := hn.of_le (by interval_cases ln <;> omega)
  have hfx : Fits w (argWord N la ^^^ ln * 2 ^ N) :=
    hn.of_le (by have := litWordOf_lt haN hln; unfold litWordOf at this; omega)
  have ha₀ : y₀.regs Reg.argC = ln := (hr₀ _ (by decide)).trans hl
  have hN₀ : y₀.regs Reg.argN = N := (hr₀ _ (by decide)).trans hN
  have hrest : ∃ y, ExecWithin w
      (ram[ wT ← Reg.argC <<< Reg.argN; Reg.result ← Reg.result ^^^ wT ]) y₀ y 2 ∧
      y.mem = y₀.mem ∧ (∀ j : Fin 32, 14 ≤ j.val → y.regs j = y₀.regs j) ∧
      y.regs Reg.result = litWordOf N la ln := by
    refine WP.exists_execWithin ?_
    wram_exec [ha₀, hN₀, hres, hfl, hfx, Nat.shiftLeft_eq]
    exact ⟨rfl, fun j hj => by fin_cases j <;> first | exact absurd hj (by decide) | wram_simp,
      by wram_simp [litWordOf]⟩
  obtain ⟨y, he, hm, hr, hy⟩ := hrest
  exact ⟨y, (he₀.seq he).mono (by omega), hm.trans hm₀, fun j hj => (hr j hj).trans (hr₀ j hj),
    hy⟩

open Reg in
/-- `substOut` of the name `Reg.argA`, the argument code `Reg.argB`, the negation bit
`Reg.argC` and the output code `Reg.argD`, into `Reg.result` (`exec_substOutCode`). -/
def substOutCode : Code .standard 32 := ram[
  wT ← #2; wQ ← argD / wT; wS ← argA + wT;
  if wQ = wS then [ wQ ← argD % wT; wQ ← wQ ^^^ argC; result ← argB + argB;
    result ← result + wQ ] else [ result ← argD ] ]

/-- `substOutCode` computes `substOut v la ln o` for a negation bit `ln ≤ 1` in at most `9`
instructions, changing no memory and no register from `14` on, at every width at which `o`,
`v + 2` and `2 la + 1` fit. -/
theorem exec_substOutCode {w v la ln o : ℕ} (x : Data 32) (hv : x.regs Reg.argA = v)
    (hla : x.regs Reg.argB = la) (hl : x.regs Reg.argC = ln) (ho : x.regs Reg.argD = o)
    (hln : ln ≤ 1) (hfo : Fits w o) (hfv : Fits w (v + 2)) (hfa : Fits w (2 * la + 1)) :
    ∃ y, ExecWithin w substOutCode x y 9 ∧ y.mem = x.mem ∧
      (∀ j : Fin 32, 14 ≤ j.val → y.regs j = x.regs j) ∧
      y.regs Reg.result = substOut v la ln o := by
  have h2 : Fits w 2 := hfv.of_le (by omega)
  have hdiv : Fits w (o / 2) := hfo.of_le (Nat.div_le_self _ _)
  have hmod : Fits w (o % 2) := h2.of_le (by omega)
  have hbit : o % 2 ^^^ ln < 2 ^ 1 :=
    Nat.xor_lt_two_pow (by rw [pow_one]; omega) (by rw [pow_one]; omega)
  rw [pow_one] at hbit
  have hfx : Fits w (o % 2 ^^^ ln) := h2.of_le (by omega)
  have hfaa : Fits w (la + la) := hfa.of_le (by omega)
  have hfs : Fits w (la + la + (o % 2 ^^^ ln)) := hfa.of_le (by omega)
  refine WP.exists_execWithin ?_
  unfold substOutCode
  by_cases hc : o / 2 = v + 2
  · wram_exec [hv, hla, hl, ho, h2, hdiv, hmod, hfx, hfaa, hfs, hfv, hc]
    exact ⟨rfl, fun j hj => by fin_cases j <;> first | exact absurd hj (by decide) | wram_simp,
      by wram_simp [substOut, hc]; omega⟩
  · wram_exec [hv, hla, hl, ho, h2, hdiv, hfv, hc]
    exact ⟨rfl, fun j hj => by fin_cases j <;> first | exact absurd hj (by decide) | wram_simp,
      by wram_simp [substOut, hc]⟩

/-! ### The gate-row pass

One pass over a window of gate rows (three words each) that reroutes the name `v` to the literal
with argument code `la` and negation bit `ln` in every row (`substRow`): the two arguments are
compared with `v + 2`, the matching ones are overwritten by `la` and contribute `ln` to the
negation mask `m`, and the truth table absorbs the mask by the two conditional swaps `swapLo` and
`swapHi` of `TruthTable` (`absorbNeg`, the operation of the input decoder). -/

/-- Row index. -/
private abbrev gK : Fin 32 := 0
/-- Address of the truth-table word of the row. -/
private abbrev gA : Fin 32 := 1
/-- Address of the left argument. -/
private abbrev gA1 : Fin 32 := 2
/-- Address of the right argument. -/
private abbrev gA2 : Fin 32 := 3
/-- Truth table. -/
private abbrev gTT : Fin 32 := 4
/-- Left argument code. -/
private abbrev gL : Fin 32 := 5
/-- Right argument code. -/
private abbrev gR : Fin 32 := 6
/-- Negation mask. -/
private abbrev gM : Fin 32 := 7
/-- Scratch. -/
private abbrev gS : Fin 32 := 8
/-- Truth table with the negations absorbed. -/
private abbrev gRes : Fin 32 := 9
/-- Scratch. -/
private abbrev gI : Fin 32 := 10
/-- The code `v + 2`. -/
private abbrev gV2 : Fin 32 := 11
/-- Constant one. -/
private abbrev gOne : Fin 32 := 12
/-- A constant. -/
private abbrev gC : Fin 32 := 13


open Reg in
/-- Start of the pass: row `0` at the window base, the constants, the code `v + 2`. -/
private def gatePrep : Code .standard 32 := ram[
  gK ← #0; gOne ← #1; gA ← passBase; gC ← #2; gV2 ← passVar + gC ]

open Reg in
/-- Read a row, reroute its arguments in memory, and leave the negation mask in `gM`. -/
private def gateArgs : Code .standard 32 := ram[
  gA1 ← gA + gOne; gA2 ← gA1 + gOne; gTT ← *gA; gL ← *gA1; gR ← *gA2;
  if gL = gV2 then [ gM ← argC; *gA1 ← argB ] else [ gM ← #0 ];
  gM ← gM + gM;
  if gR = gV2 then [ gM ← gM + argC; *gA2 ← argB ] else [ gS ← gS ] ]

/-- Negate the second input of the truth table when the low bit of the negation mask is set
(`swapLo`). -/
private def gatePermLo : Code .standard 32 := ram[
  gS ← gM &&& gOne;
  if gS = gOne then [ gC ← #5; gS ← gTT &&& gC; gS ← gS <<< gOne; gI ← gTT >>> gOne;
    gI ← gI &&& gC; gRes ← gS ||| gI ] else [ gRes ← gTT ] ]

/-- Negate the first input of the truth table when the high bit of the negation mask is set
(`swapHi`). -/
private def gatePermHi : Code .standard 32 := ram[
  gS ← gM >>> gOne;
  if gS = gOne then [ gC ← #3; gS ← gRes &&& gC; gI ← #2; gS ← gS <<< gI; gI ← gRes >>> gI;
    gI ← gI &&& gC; gRes ← gS ||| gI ] else [ gS ← gS ] ]

/-- Absorb the negation mask into the truth table (`absorbNeg`). -/
private def gatePerm : Code .standard 32 := .seq gatePermLo gatePermHi

/-- Store the new truth table and move to the next row. -/
private def gateNext : Code .standard 32 := ram[ *gA ← gRes; gA ← gA2 + gOne; gK ← gK + gOne ]

/-- One row of the pass. -/
private def gateBody : Code .standard 32 := .seq gateArgs (.seq gatePerm gateNext)

/-- Reroute the name in register `Reg.passVar` to the literal with argument code `Reg.argB` and
negation bit `Reg.argC` in every row of the window of `Reg.passLen` gate rows (three words each) at
`Reg.passBase` (`exec_gatePass`). -/
def gatePass : Code .standard 32 := .seq gatePrep (.loop (.lt gK Reg.passLen) gateBody)

/-- The memory `mem` holds the three words of the gate row `r` as row `J` of the table at `G`. -/
@[expose] def GateRowAt (G J : ℕ) (r : GateRow) (mem : ℕ → ℕ) : Prop :=
  mem (G + 3 * J) = r.tt ∧ mem (G + 3 * J + 1) = r.left ∧ mem (G + 3 * J + 2) = r.right

/-- The three words of a gate row at the addresses `G + (J + J + J)`, `+ 1` and `+ 1 + 1` that the
routines reading a row compute. -/
theorem GateRowAt.words {G J : ℕ} {r : GateRow} {mem : ℕ → ℕ} (h : GateRowAt G J r mem) :
    mem (G + (J + J + J)) = r.tt ∧ mem (G + (J + J + J) + 1) = r.left ∧
      mem (G + (J + J + J) + 1 + 1) = r.right := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [show G + (J + J + J) = G + 3 * J by omega]; exact h₁
  · rw [show G + (J + J + J) + 1 = G + 3 * J + 1 by omega]; exact h₂
  · rw [show G + (J + J + J) + 1 + 1 = G + 3 * J + 2 by omega]; exact h₃

private theorem fits_15 {w : ℕ} (h4 : 4 ≤ w) : Fits w 15 :=
  Nat.lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) h4)

private theorem exec_gatePrep {w G v : ℕ} (x : Data 32) (hG : x.regs Reg.passBase = G)
    (hv : x.regs Reg.passVar = v) (h4 : 4 ≤ w) (hfv : Fits w (v + 2)) :
    ∃ y, ExecWithin w gatePrep x y 5 ∧ y.mem = x.mem ∧
      (∀ i : Fin 32, 14 ≤ i.val → y.regs i = x.regs i) ∧ y.regs gK = 0 ∧ y.regs gOne = 1 ∧
      y.regs gA = G ∧ y.regs gV2 = v + 2 := by
  have h15 := fits_15 h4
  refine WP.exists_execWithin ?_
  wram_exec [gatePrep, hG, hv, hfv]
  exact ⟨rfl, fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | wram_simp,
    by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩

private theorem exec_gateArgs {w v la ln : ℕ} (y : Data 32) (r : GateRow)
    (hone : y.regs gOne = 1) (hv2 : y.regs gV2 = v + 2) (hla : y.regs Reg.argB = la)
    (hln : y.regs Reg.argC = ln) (hln1 : ln ≤ 1) (h4 : 4 ≤ w)
    (htt : y.mem (y.regs gA) = r.tt) (hl : y.mem (y.regs gA + 1) = r.left)
    (hr : y.mem (y.regs gA + 1 + 1) = r.right) (hfa : Fits w (y.regs gA + 1 + 1)) :
    ∃ z, ExecWithin w gateArgs y z 12 ∧
      (∀ c, z.mem c = if c = y.regs gA + 1 then substCode v la r.left
        else if c = y.regs gA + 1 + 1 then substCode v la r.right else y.mem c) ∧
      z.regs gTT = r.tt ∧ z.regs gM = 2 * negBit v ln r.left + negBit v ln r.right ∧
      z.regs gA2 = y.regs gA + 1 + 1 ∧
      (∀ i : Fin 32, (i.val < 2 ∨ 11 ≤ i.val) → z.regs i = y.regs i) := by
  have h15 := fits_15 h4
  refine WP.exists_execWithin ?_
  unfold gateArgs
  by_cases hL : r.left = v + 2 <;> by_cases hR : r.right = v + 2 <;>
    wram_exec [hone, hv2, hla, hln, htt, hl, hr, hfa, hL, hR] <;>
    refine ⟨fun c => ?_, by wram_simp, by wram_simp [negBit, hL, hR, two_mul], by wram_simp,
      fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | wram_simp⟩ <;>
    (try wram_simp) <;>
    simp only [substCode, hL, hR, ↓reduceIte] <;>
    split_ifs <;> subst_vars <;> first | rfl | omega | simp_all

/-- `swapLo` of any word has four bits (`swapLo_lt` of `TruthTable` without its hypothesis). -/
private theorem swapLo_le (t : ℕ) : swapLo t ≤ 15 := by
  have h1 : (t &&& 5) <<< 1 < 2 ^ 4 := by
    rw [Nat.shiftLeft_eq]; have := @Nat.and_le_right t 5; omega
  have h2 : (t >>> 1) &&& 5 < 2 ^ 4 := by
    have := @Nat.and_le_right (t >>> 1) 5; omega
  have := Nat.or_lt_two_pow h1 h2
  unfold swapLo
  omega

/-- `swapHi` of any word has four bits (`swapHi_lt` of `TruthTable` without its hypothesis). -/
private theorem swapHi_le (t : ℕ) : swapHi t ≤ 15 := by
  have h1 : (t &&& 3) <<< 2 < 2 ^ 4 := by
    rw [Nat.shiftLeft_eq]; have := @Nat.and_le_right t 3; omega
  have h2 : (t >>> 2) &&& 3 < 2 ^ 4 := by
    have := @Nat.and_le_right (t >>> 2) 3; omega
  have := Nat.or_lt_two_pow h1 h2
  unfold swapHi
  omega

private theorem exec_gatePermLo {w : ℕ} (y : Data 32) (h4 : 4 ≤ w) (hone : y.regs gOne = 1)
    (hft : Fits w (y.regs gTT)) :
    ∃ z, ExecWithin w gatePermLo y z 9 ∧ z.mem = y.mem ∧
      (∀ i : Fin 32, (i.val < 8 ∨ i.val = 11 ∨ i.val = 12 ∨ 14 ≤ i.val) →
        z.regs i = y.regs i) ∧
      z.regs gRes = if y.regs gM &&& 1 = 1 then swapLo (y.regs gTT) else y.regs gTT := by
  have h15 := fits_15 h4
  have b0 : y.regs gM &&& 1 ≤ 1 := Nat.and_le_right
  have b1 : y.regs gTT &&& 5 ≤ 5 := Nat.and_le_right
  have b2 : (y.regs gTT &&& 5) <<< 1 ≤ 10 := by rw [Nat.shiftLeft_eq]; omega
  have b3 : y.regs gTT >>> 1 ≤ y.regs gTT := Nat.shiftRight_le _ _
  have b4 : (y.regs gTT >>> 1) &&& 5 ≤ 5 := Nat.and_le_right
  have b5 : ((y.regs gTT &&& 5) <<< 1) ||| ((y.regs gTT >>> 1) &&& 5) ≤ 15 := swapLo_le _
  refine WP.exists_execWithin ?_
  unfold gatePermLo
  wram_exec [hone]
  all_goals exact ⟨rfl, fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) |
    wram_simp, by
    wram_simp
    simp only [swapLo, *, ↓reduceIte]⟩

private theorem exec_gatePermHi {w : ℕ} (y : Data 32) (h4 : 4 ≤ w) (hone : y.regs gOne = 1)
    (hfr : Fits w (y.regs gRes)) (hm3 : y.regs gM ≤ 3) :
    ∃ z, ExecWithin w gatePermHi y z 10 ∧ z.mem = y.mem ∧
      (∀ i : Fin 32, (i.val < 8 ∨ i.val = 11 ∨ i.val = 12 ∨ 14 ≤ i.val) →
        z.regs i = y.regs i) ∧
      z.regs gRes = if y.regs gM >>> 1 = 1 then swapHi (y.regs gRes) else y.regs gRes := by
  have h15 := fits_15 h4
  have b0 : y.regs gM >>> 1 ≤ y.regs gM := Nat.shiftRight_le _ _
  have b1 : y.regs gRes &&& 3 ≤ 3 := Nat.and_le_right
  have b2 : (y.regs gRes &&& 3) <<< 2 ≤ 12 := by rw [Nat.shiftLeft_eq]; omega
  have b3 : y.regs gRes >>> 2 ≤ y.regs gRes := Nat.shiftRight_le _ _
  have b4 : (y.regs gRes >>> 2) &&& 3 ≤ 3 := Nat.and_le_right
  have b5 : ((y.regs gRes &&& 3) <<< 2) ||| ((y.regs gRes >>> 2) &&& 3) ≤ 15 := swapHi_le _
  refine WP.exists_execWithin ?_
  unfold gatePermHi
  wram_exec [hone]
  all_goals exact ⟨rfl, fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) |
    wram_simp, by
    wram_simp
    simp only [swapHi, *, ↓reduceIte]⟩

private theorem exec_gatePerm {w t nL nR : ℕ} (y : Data 32) (ht : y.regs gTT = t)
    (hm : y.regs gM = 2 * nL + nR) (hL : nL ≤ 1) (hR : nR ≤ 1) (hone : y.regs gOne = 1)
    (hft : Fits w t) (h4 : 4 ≤ w) :
    ∃ z, ExecWithin w gatePerm y z 20 ∧ z.mem = y.mem ∧
      (∀ i : Fin 32, (i.val < 8 ∨ i.val = 11 ∨ i.val = 12 ∨ 14 ≤ i.val) →
        z.regs i = y.regs i) ∧
      z.regs gRes = absorbNeg t nL nR := by
  obtain ⟨z₁, e₁, m₁, r₁, v₁⟩ := exec_gatePermLo y h4 hone (by rw [ht]; exact hft)
  have hfr : Fits w (z₁.regs gRes) := by
    rw [v₁]
    split_ifs
    · exact (fits_15 h4).of_le (swapLo_le _)
    · rw [ht]; exact hft
  obtain ⟨z₂, e₂, m₂, r₂, v₂⟩ := exec_gatePermHi z₁ h4 ((r₁ gOne (by decide)).trans hone) hfr
    (by rw [r₁ gM (by decide), hm]; omega)
  refine ⟨z₂, (e₁.seq e₂).mono (by omega), m₂.trans m₁, fun i hi => (r₂ i hi).trans (r₁ i hi),
    ?_⟩
  rw [v₂, v₁, r₁ gM (by decide), hm, ht]
  interval_cases nL <;> interval_cases nR <;> simp [absorbNeg]

private theorem exec_gateNext {w : ℕ} (y : Data 32) (hone : y.regs gOne = 1)
    (ha : Fits w (y.regs gA2 + 1)) (hk : Fits w (y.regs gK + 1)) :
    ∃ z, ExecWithin w gateNext y z 3 ∧
      z.mem = Function.update y.mem (y.regs gA) (y.regs gRes) ∧
      z.regs gA = y.regs gA2 + 1 ∧ z.regs gK = y.regs gK + 1 ∧
      (∀ i : Fin 32, 2 ≤ i.val → z.regs i = y.regs i) := by
  refine WP.exists_execWithin ?_
  wram_exec [gateNext, hone, ha, hk]
  exact ⟨by wram_simp, by wram_simp, by wram_simp,
    fun i hi => by fin_cases i <;> first | exact absurd hi (by decide) | wram_simp⟩

/-- One row: rerouted arguments, absorbed negations, next row. -/
private theorem exec_gateBody {w v la ln : ℕ} (y : Data 32) (r : GateRow)
    (hone : y.regs gOne = 1) (hv2 : y.regs gV2 = v + 2) (hla : y.regs Reg.argB = la)
    (hln : y.regs Reg.argC = ln) (hln1 : ln ≤ 1) (h4 : 4 ≤ w)
    (htt : y.mem (y.regs gA) = r.tt) (hl : y.mem (y.regs gA + 1) = r.left)
    (hr : y.mem (y.regs gA + 1 + 1) = r.right) (hfa : Fits w (y.regs gA + 3))
    (hk : Fits w (y.regs gK + 1)) (hft : Fits w r.tt) :
    ∃ z, ExecWithin w gateBody y z 35 ∧
      (∀ c, z.mem c = if c = y.regs gA then (substRow v la ln r).tt
        else if c = y.regs gA + 1 then (substRow v la ln r).left
        else if c = y.regs gA + 1 + 1 then (substRow v la ln r).right else y.mem c) ∧
      z.regs gA = y.regs gA + 3 ∧ z.regs gK = y.regs gK + 1 ∧
      (∀ i : Fin 32, (i.val = 11 ∨ i.val = 12 ∨ 14 ≤ i.val) → z.regs i = y.regs i) := by
  obtain ⟨z₁, he₁, hm₁, ht₁, hM₁, hA₁, hr₁⟩ :=
    exec_gateArgs y r hone hv2 hla hln hln1 h4 htt hl hr (hfa.of_le (by omega))
  have hnb : ∀ c, negBit v ln c ≤ 1 := fun c => by
    unfold negBit; split_ifs <;> omega
  obtain ⟨z₂, he₂, hm₂, hr₂, hres₂⟩ := exec_gatePerm z₁ ht₁ hM₁ (hnb _) (hnb _)
    ((hr₁ gOne (by decide)).trans hone) hft h4
  have hA₂ : z₂.regs gA2 = y.regs gA + 1 + 1 := (hr₂ gA2 (by decide)).trans hA₁
  obtain ⟨z₃, he₃, hm₃, hA₃, hK₃, hr₃⟩ := exec_gateNext z₂
    ((hr₂ gOne (by decide)).trans ((hr₁ gOne (by decide)).trans hone))
    (by rw [hA₂]; exact hfa.of_le (by omega))
    (by rw [hr₂ gK (by decide), hr₁ gK (by decide)]; exact hk)
  have hgA : z₂.regs gA = y.regs gA := (hr₂ gA (by decide)).trans (hr₁ gA (by decide))
  refine ⟨z₃, (he₁.seq (he₂.seq he₃)).mono (by omega), fun c => ?_, ?_, ?_, fun i hi => ?_⟩
  · rw [hm₃, Function.update_apply, hgA, hres₂, hm₂, hm₁]; rfl
  · rw [hA₃, hA₂]
  · rw [hK₃, hr₂ gK (by decide), hr₁ gK (by decide)]
  · rw [hr₃ i (by omega), hr₂ i (by omega), hr₁ i (by omega)]

/-- **The gate-row pass in a caller-given memory window.** Let the caller's state `x` hold a base
address `G`, the number `m` of rows, a name `v`, an argument code `la` and a negation bit `ln ≤ 1`
in the registers `Reg.passBase`, `Reg.passLen`, `Reg.passVar`, `Reg.argB` and `Reg.argC`, with
the words `tt`, `left`, `right` of the gate row `R[J]` at `G + 3 J`, `G + 3 J + 1`, `G + 3 J + 2`
for `J < m`. Memory outside this window and the other registers are arbitrary. At every width
`w ≥ 4` at which `G + 3 m`, `v + 2` and every truth-table word fit, `gatePass` replaces row `J` by
`substRow v la ln R[J]` within `37 m + 7` instructions, preserves every register from `14` on,
and preserves every memory cell outside `[G, G + 3 m)`. -/
theorem exec_gatePass {w G v la ln : ℕ} (R : List GateRow) (x : Data 32)
    (hG : x.regs Reg.passBase = G) (hm : x.regs Reg.passLen = R.length)
    (hv : x.regs Reg.passVar = v) (hla : x.regs Reg.argB = la) (hln : x.regs Reg.argC = ln)
    (hln1 : ln ≤ 1) (h4 : 4 ≤ w) (hfit : Fits w (G + 3 * R.length)) (hfv : Fits w (v + 2))
    (hR : ∀ r ∈ R, Fits w r.tt)
    (hrows : ∀ J < R.length, GateRowAt G J (R.getD J ⟨0, 0, 0⟩) x.mem) :
    ∃ y, ExecWithin w gatePass x y (37 * R.length + 7) ∧
      (∀ i : Fin 32, 14 ≤ i.val → y.regs i = x.regs i) ∧
      (∀ J < R.length, GateRowAt G J (substRow v la ln (R.getD J ⟨0, 0, 0⟩)) y.mem) ∧
      ∀ c, (c < G ∨ G + 3 * R.length ≤ c) → y.mem c = x.mem c := by
  set m := R.length with hmdef
  set d : GateRow := ⟨0, 0, 0⟩
  obtain ⟨y₀, he₀, hm₀, hr₀, hK₀, hO₀, hA₀, hV₀⟩ := exec_gatePrep x hG hv h4 hfv
  let P (k : ℕ) (z : Data 32) : Prop :=
    z.regs gA = G + 3 * k ∧ z.regs gOne = 1 ∧ z.regs gV2 = v + 2 ∧
      (∀ i : Fin 32, 14 ≤ i.val → z.regs i = x.regs i) ∧
      (∀ J < m, (J < k → GateRowAt G J (substRow v la ln (R.getD J d)) z.mem) ∧
        (k ≤ J → GateRowAt G J (R.getD J d) z.mem)) ∧
      ∀ c, (c < G ∨ G + 3 * m ≤ c) → z.mem c = x.mem c
  have hbody (z : Data 32) (hz : P (z.regs gK) z) (hlt : z.regs gK < m) :
      ∃ z', ExecWithin w gateBody z z' 35 ∧ P (z.regs gK + 1) z' ∧
        z'.regs gK = z.regs gK + 1 := by
    obtain ⟨hA, hO, hV, hr, hrow, hfr⟩ := hz
    set k := z.regs gK with hk
    obtain ⟨ot, ol, orr⟩ := (hrow k hlt).2 le_rfl
    have hmem : R.getD k d ∈ R := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      exact List.getElem_mem hlt
    obtain ⟨z', he, hzm, hA', hK', hr'⟩ := exec_gateBody (r := R.getD k d) z hO hV
      ((hr _ (by decide)).trans hla) ((hr _ (by decide)).trans hln) hln1 h4
      (by rw [hA]; exact ot) (by rw [hA]; exact ol)
      (by rw [hA, show G + 3 * k + 1 + 1 = G + 3 * k + 2 by omega]; exact orr)
      (by rw [hA]; exact hfit.of_le (by omega)) (hfit.of_le (by omega)) (hR _ hmem)
    rw [hA] at hzm
    have keep (c : ℕ) (h₁ : c ≠ G + 3 * k) (h₂ : c ≠ G + 3 * k + 1) (h₃ : c ≠ G + 3 * k + 1 + 1) :
        z'.mem c = z.mem c := by
      rw [hzm, ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃]
    have keepRow (J : ℕ) (r : GateRow) (hJk : J ≠ k) (hrw : GateRowAt G J r z.mem) :
        GateRowAt G J r z'.mem := by
      obtain ⟨r₁, r₂, r₃⟩ := hrw
      exact ⟨(keep _ (by omega) (by omega) (by omega)).trans r₁,
        (keep _ (by omega) (by omega) (by omega)).trans r₂,
        (keep _ (by omega) (by omega) (by omega)).trans r₃⟩
    refine ⟨z', he, ⟨by rw [hA', hA]; omega, (hr' gOne (by decide)).trans hO,
      (hr' gV2 (by decide)).trans hV, fun i hi => (hr' i (by omega)).trans (hr i hi),
      fun J hJ => ⟨fun hJk => ?_, fun hkJ => ?_⟩, fun c hc => ?_⟩, hK'⟩
    · by_cases hJe : J = k
      · subst hJe
        refine ⟨?_, ?_, ?_⟩
        · rw [hzm, ite_eq_left rfl]
        · rw [hzm, ite_eq_right (by omega), ite_eq_left rfl]
        · rw [hzm, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      · exact keepRow J _ hJe ((hrow J hJ).1 (by omega))
    · exact keepRow J _ (by omega) ((hrow J hJ).2 (by omega))
    · rw [keep _ (by omega) (by omega) (by omega)]; exact hfr c hc
  obtain ⟨y₁, he₁, ⟨-, -, -, hr₁, hrow₁, hfr₁⟩, -⟩ := ExecWithin.loop_count (body := gateBody)
    (index := gK) (limit := Reg.passLen) P (fun z hz => (hz.2.2.2.1 _ (by decide)).trans hm)
    hbody (by rw [hK₀]; omega)
    ⟨by rw [hA₀, hK₀]; omega, hO₀, hV₀, hr₀, fun J hJ => ⟨fun h => by rw [hK₀] at h; omega,
      fun _ => by rw [hm₀]; exact hrows J hJ⟩, fun c _ => by rw [hm₀]⟩
  refine ⟨y₁, (he₀.seq he₁).mono (by rw [hK₀]; omega), hr₁, fun J hJ => (hrow₁ J hJ).1 hJ,
    hfr₁⟩

/-! ### The memory image of a packed state

The packed state `P` lives at the addresses of a layout `L` (`Layout` and `Stored` of
`InputLayout`): the masks `params`, `aux`, `gates` and the output code at `L.base` to
`L.base + 3`, the number of pair records at `L.base + 4`, the gate table (three words per row)
from `L.rowAddr 0 0`, the equation table from `L.eqnAddr 0`, the parameter rows from `L.phiAddr 0`
and the pair records (two words each) from `L.pairAddr 0 0`. `Stored` is over the full lists of
`P` and carries no list length; the execution theorems take the lengths they need as separate
hypotheses (`Rep` fixes them). The lemmas below read a stored state word by word; `Stored.of_words`
is the other direction. -/

/-- A cell of a record array of the records `f a`, for `a` in a list. -/
private theorem cell_of_holdsRecords {α : Type} {stride base : ℕ} {xs : List α}
    {f : α → Fin stride → ℕ} {mem : ℕ → ℕ}
    (h : Cslib.WordRAM.Realization.HoldsRecords stride base (xs.map f) mem) {i : ℕ}
    (hi : i < xs.length) (d : α) (j : Fin stride) :
    mem (base + stride * i + j.val) = f (xs.getD i d) j := by
  have := h i (by rw [List.length_map]; exact hi) j
  rwa [List.getElem_map, ← List.getD_eq_getElem xs d hi] at this

variable {L : Layout} {P : PackedState} {mem : ℕ → ℕ}

/-- Gate row `J` of a stored state, as row `J` of the window at the first gate row. -/
theorem Stored.gateRow (h : Stored L P mem) {J : ℕ} (hJ : J < P.gateRows.length) :
    GateRowAt (L.rowAddr 0 0) J (P.gateRows.getD J ⟨0, 0, 0⟩) mem :=
  ⟨cell_of_holdsRecords h.gateRows hJ _ 0, cell_of_holdsRecords h.gateRows hJ _ 1,
    cell_of_holdsRecords h.gateRows hJ _ 2⟩

/-- Equation word `e` of a stored state. -/
theorem Stored.eqnRow (h : Stored L P mem) {e : ℕ} (he : e < P.eqnRows.length) :
    mem (L.eqnAddr e) = P.eqnRows.getD e 0 := by
  have key (c : Fin 1) : mem (L.eqnAddr e + c.val) = ![P.eqnRows.getD e 0] c :=
    (congrArg mem (by unfold Layout.eqnAddr; omega)).trans
      (cell_of_holdsRecords h.eqnRows he 0 c)
  exact key 0

/-- Row `i` of the parameter map of a stored state. -/
theorem Stored.phiRow (h : Stored L P mem) {i : ℕ} (hi : i < P.phiRows.length) :
    mem (L.phiAddr i) = P.phiRows.getD i 0 := by
  have key (c : Fin 1) : mem (L.phiAddr i + c.val) = ![P.phiRows.getD i 0] c :=
    (congrArg mem (by unfold Layout.phiAddr; omega)).trans
      (cell_of_holdsRecords h.phiRows hi 0 c)
  exact key 0

/-- Pair record `k` of a stored state. -/
theorem Stored.pair (h : Stored L P mem) {k : ℕ} (hk : k < P.pairs.length) :
    mem (L.pairAddr k 0) = (P.pairs.getD k (0, 0)).1 ∧
      mem (L.pairAddr k 1) = (P.pairs.getD k (0, 0)).2 := by
  have key (c : Fin 2) : mem (L.pairAddr k c.val) =
      ![(P.pairs.getD k (0, 0)).1, (P.pairs.getD k (0, 0)).2] c :=
    (congrArg mem (by unfold Layout.pairAddr; omega)).trans
      (cell_of_holdsRecords h.pairs hk (0, 0) c)
  exact ⟨key 0, key 1⟩

/-- The image of a state with at most `L.N` gate rows, `L.E` equation words, `L.n` parameter rows
and `L.N` pair records reads only the cells below `L.top`. -/
theorem Stored.of_eq_below {mem' : ℕ → ℕ} (h : Stored L P mem) (hgl : P.gateRows.length ≤ L.N)
    (hel : P.eqnRows.length ≤ L.E) (hpl : P.phiRows.length ≤ L.n) (hk : P.pairs.length ≤ L.N)
    (hm : ∀ c < L.top, mem' c = mem c) : Stored L P mem' := by
  have hb : ∀ k < 5, L.base + k < L.top := fun k hk => by unfold Layout.top; omega
  refine ⟨(hm _ (by simpa using hb 0 (by omega))).trans h.params,
    (hm _ (hb 1 (by omega))).trans h.aux, (hm _ (hb 2 (by omega))).trans h.gates,
    (hm _ (hb 3 (by omega))).trans h.out, (hm _ (hb 4 (by omega))).trans h.pairCount,
    h.gateRows.congr fun a _ ha => hm a ?_, h.eqnRows.congr fun a _ ha => hm a ?_,
    h.phiRows.congr fun a _ ha => hm a ?_, h.pairs.congr fun a _ ha => hm a ?_⟩
  · simp only [Layout.rowAddr, List.length_map] at ha; unfold Layout.top; omega
  · simp only [Layout.eqnAddr, List.length_map] at ha; unfold Layout.top; omega
  · simp only [Layout.phiAddr, List.length_map] at ha; unfold Layout.top; omega
  · simp only [Layout.pairAddr, List.length_map] at ha; unfold Layout.top; omega

/-- Substitution in the gate and equation tables and the output code gives the image of
`PackedState.subst`, when every other cell is kept. -/
theorem Stored.subst {v la ln : ℕ} {mem' : ℕ → ℕ} (h : Stored L P mem)
    (hgate : ∀ J < P.gateRows.length,
      GateRowAt (L.rowAddr 0 0) J (substRow v la ln (P.gateRows.getD J ⟨0, 0, 0⟩)) mem')
    (heqn : ∀ e < P.eqnRows.length,
      mem' (L.eqnAddr e) = substWord v (litWordOf L.N la ln) (P.eqnRows.getD e 0))
    (hout : mem' (L.base + 3) = substOut v la ln P.out)
    (hfr : ∀ c, c ≠ L.base + 3 → (c < L.rowAddr 0 0 ∨ L.phiAddr 0 ≤ c) → mem' c = mem c) :
    Stored L (P.subst L.N v la ln) mem' := by
  have hlow : ∀ k < 5, k ≠ 3 → mem' (L.base + k) = mem (L.base + k) := fun k hk h3 =>
    hfr _ (by omega) (.inl (by unfold Layout.rowAddr; omega))
  have hhigh : ∀ c, L.phiAddr 0 ≤ c → mem' c = mem c := fun c hc =>
    hfr c (by unfold Layout.phiAddr at hc; omega) (.inr hc)
  refine Stored.of_words ((hlow 0 (by omega) (by omega)).trans h.params)
    ((hlow 1 (by omega) (by omega)).trans h.aux) ((hlow 2 (by omega) (by omega)).trans h.gates)
    hout ((hlow 4 (by omega) (by omega)).trans h.pairCount) (fun J hJ => ?_) (fun e he => ?_)
    (fun i hi => ?_) (fun k hk => ?_)
  · rw [PackedState.subst, List.length_map] at hJ
    obtain ⟨g₁, g₂, g₃⟩ := hgate J hJ
    rw [PackedState.getD_gateRows_subst]
    exact ⟨(congrArg mem' (by unfold Layout.rowAddr; omega)).trans g₁,
      (congrArg mem' (by unfold Layout.rowAddr; omega)).trans g₂,
      (congrArg mem' (by unfold Layout.rowAddr; omega)).trans g₃⟩
  · rw [PackedState.subst, List.length_map] at he
    rw [PackedState.getD_eqnRows_subst]
    exact heqn e he
  · rw [hhigh _ (by unfold Layout.phiAddr; omega)]
    exact h.phiRow hi
  · obtain ⟨p₁, p₂⟩ := h.pair hk
    exact ⟨(hhigh _ (by unfold Layout.phiAddr Layout.pairAddr; omega)).trans p₁,
      (hhigh _ (by unfold Layout.phiAddr Layout.pairAddr; omega)).trans p₂⟩

/-! ### The packed substitution step -/

open Reg in
/-- The gate table: base `b + 5`, `N` rows. -/
private def ssGates : Code .standard 32 := ram[ result ← #5; passBase ← base + result;
  passLen ← argN ]

open Reg in
/-- The literal row from the argument code. -/
private def ssLit : Code .standard 32 := ram[ argA ← argB ]

open Reg in
/-- The equation table: base `b + 5 + 3 N`, `E` words, the literal row. -/
private def ssEqns : Code .standard 32 := ram[ passWord ← result; wT ← argN + argN;
  wT ← wT + argN; passBase ← passBase + wT; passLen ← numE ]

open Reg in
/-- The output code and the substituted name. -/
private def ssOut : Code .standard 32 := ram[ wT ← #3; wT ← base + wT; argA ← passVar;
  argD ← *wT ]

open Reg in
/-- Store the new output code. -/
private def ssStore : Code .standard 32 := ram[ wT ← #3; wT ← base + wT; *wT ← result ]

/-- The packed substitution step `PackedState.subst` on the image at `Reg.base`: the gate-row
pass, the substitution pass on the equation table with the row `litWordOf` of the literal, and the
output code (`exec_substStateCode`). -/
def substStateCode : Code .standard 32 :=
  .seq ssGates (.seq gatePass (.seq ssLit (.seq litWordCode (.seq ssEqns (.seq substPass
    (.seq ssOut (.seq substOutCode ssStore)))))))

/-- The argument registers of the substitution step are the same in `x` and `y`. -/
private def KeptArgs (x y : Data 32) : Prop :=
  y.regs Reg.base = x.regs Reg.base ∧ y.regs Reg.argN = x.regs Reg.argN ∧
    y.regs Reg.numE = x.regs Reg.numE ∧ y.regs Reg.passVar = x.regs Reg.passVar ∧
    y.regs Reg.argB = x.regs Reg.argB ∧ y.regs Reg.argC = x.regs Reg.argC

private theorem KeptArgs.trans {x y z : Data 32} (h₁ : KeptArgs x y) (h₂ : KeptArgs y z) :
    KeptArgs x z :=
  ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, h₂.2.2.1.trans h₁.2.2.1, h₂.2.2.2.1.trans h₁.2.2.2.1,
    h₂.2.2.2.2.1.trans h₁.2.2.2.2.1, h₂.2.2.2.2.2.trans h₁.2.2.2.2.2⟩

private theorem KeptArgs.of_frame {x y : Data 32}
    (h : ∀ i : Fin 32, 14 ≤ i.val → y.regs i = x.regs i) : KeptArgs x y :=
  ⟨h _ (by decide), h _ (by decide), h _ (by decide), h _ (by decide), h _ (by decide),
    h _ (by decide)⟩

/-- **The packed substitution step on the memory image.** Let the caller's state `x` hold the
base address `L.base`, the name bound `L.N`, the number `L.E` of equation words, a name
`v < L.N`, an argument code `la < L.N + 2` and a negation bit `ln ≤ 1` in the registers
`Reg.base`, `Reg.argN`, `Reg.numE`, `Reg.passVar`, `Reg.argB` and `Reg.argC`, and let the memory
hold the image of `P` at the layout `L` (`Stored`), with `L.N` gate rows, `L.E` equation words
below `2 ^ (L.N + 2)`, word-sized truth tables and output code. At every width
`w ≥ max 4 (L.N + 2)` at which the end `L.phiAddr 0` of the equation table fits, `substStateCode`
leaves the image of `P.subst L.N v la ln` within `37 L.N + 14 L.E + 49` instructions, leaves the
row `litWordOf L.N la ln` of the literal in `Reg.passWord`, changes no register from `14` on
except `Reg.passBase`, `Reg.passLen`, `Reg.passWord`, `Reg.argA` and `Reg.argD`, and changes no
memory cell outside the output code, the gate table and the equation table. -/
theorem exec_substStateCode {w v la ln : ℕ} (x : Data 32)
    (hb : x.regs Reg.base = L.base) (hN : x.regs Reg.argN = L.N) (hE : x.regs Reg.numE = L.E)
    (hv : x.regs Reg.passVar = v) (hla : x.regs Reg.argB = la) (hln : x.regs Reg.argC = ln)
    (hvN : v < L.N) (haN : la < L.N + 2) (hln1 : ln ≤ 1) (h4 : 4 ≤ w) (hw : L.N + 2 ≤ w)
    (haddr : Fits w (L.phiAddr 0)) (hI : Stored L P x.mem)
    (hgl : P.gateRows.length = L.N) (hel : P.eqnRows.length = L.E)
    (htt : ∀ r ∈ P.gateRows, Fits w r.tt) (heq : ∀ e ∈ P.eqnRows, e < 2 ^ (L.N + 2))
    (hout : Fits w P.out) :
    ∃ y, ExecWithin w substStateCode x y (37 * L.N + 14 * L.E + 49) ∧
      Stored L (P.subst L.N v la ln) y.mem ∧ y.regs Reg.passWord = litWordOf L.N la ln ∧
      (∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.passBase → i ≠ Reg.passLen → i ≠ Reg.passWord →
        i ≠ Reg.argA → i ≠ Reg.argD → y.regs i = x.regs i) ∧
      ∀ c, c ≠ L.base + 3 → (c < L.rowAddr 0 0 ∨ L.phiAddr 0 ≤ c) → y.mem c = x.mem c := by
  have hIg : ∀ J < L.N, GateRowAt (L.base + 5) J (P.gateRows.getD J ⟨0, 0, 0⟩) x.mem :=
    fun J hJ => hI.gateRow (hgl ▸ hJ)
  have hIe : ∀ e < L.E, x.mem (L.base + 5 + 3 * L.N + e) = P.eqnRows.getD e 0 :=
    fun e he => hI.eqnRow (hel ▸ he)
  have hIo : x.mem (L.base + 3) = P.out := hI.out
  have hrow₀ : L.rowAddr 0 0 = L.base + 5 := rfl
  have hphi₀ : L.phiAddr 0 = L.base + 5 + 3 * L.N + L.E := rfl
  have hsub : ∀ {mem' : ℕ → ℕ},
      (∀ J < P.gateRows.length,
        GateRowAt (L.base + 5) J (substRow v la ln (P.gateRows.getD J ⟨0, 0, 0⟩)) mem') →
      (∀ e < P.eqnRows.length, mem' (L.base + 5 + 3 * L.N + e) =
        substWord v (litWordOf L.N la ln) (P.eqnRows.getD e 0)) →
      mem' (L.base + 3) = substOut v la ln P.out →
      (∀ c, c ≠ L.base + 3 → (c < L.base + 5 ∨ L.base + 5 + 3 * L.N + L.E ≤ c) →
        mem' c = x.mem c) → Stored L (P.subst L.N v la ln) mem' :=
    fun hgate heqn hout hfr => hI.subst hgate heqn hout hfr
  rw [hrow₀, hphi₀]
  rw [hphi₀] at haddr
  clear hI hrow₀ hphi₀
  obtain ⟨b, N, E, n⟩ := L
  dsimp only at *
  have hpw : 2 ^ (N + 2) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hn1 : Fits w (2 ^ (N + 1) - 1) :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide) (by omega))
  have hn2 : Fits w (2 ^ (N + 1 + 1) - 1) :=
    Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)
      (Nat.pow_le_pow_right (by decide) (by omega))
  have h2N : 2 * N + 4 ≤ 2 ^ (N + 2) := by
    have : N < 2 ^ N := Nat.lt_two_pow_self
    rw [pow_succ, pow_succ]; omega
  have hfv : Fits w (v + 2) := by change _ < 2 ^ w; omega
  have hfa : Fits w (2 * la + 1) := by change _ < 2 ^ w; omega
  -- gate table
  obtain ⟨y₁, he₁, hm₁, hp₁, hl₁, hr₁⟩ : ∃ y, ExecWithin w ssGates x y 3 ∧ y.mem = x.mem ∧
      y.regs Reg.passBase = b + 5 ∧ y.regs Reg.passLen = N ∧
      ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.passBase → i ≠ Reg.passLen → y.regs i = x.regs i := by
    have hf5 : Fits w (b + 5) := haddr.of_le (by omega)
    refine WP.exists_execWithin ?_
    wram_exec [ssGates, hb, hN, hf5]
    exact ⟨rfl, by wram_simp, by wram_simp, fun i hi h₁ h₂ => by
      fin_cases i <;> first | exact absurd hi (by decide) | exact absurd rfl h₁ |
        exact absurd rfl h₂ | wram_simp⟩
  have hk₁ : KeptArgs x y₁ := ⟨hr₁ _ (by decide) (by decide) (by decide),
    hr₁ _ (by decide) (by decide) (by decide), hr₁ _ (by decide) (by decide) (by decide),
    hr₁ _ (by decide) (by decide) (by decide), hr₁ _ (by decide) (by decide) (by decide),
    hr₁ _ (by decide) (by decide) (by decide)⟩
  obtain ⟨y₂, he₂, hr₂, hg₂, hf₂⟩ := exec_gatePass P.gateRows y₁ hp₁ (hl₁.trans hgl.symm)
    (hk₁.2.2.2.1.trans hv) (hk₁.2.2.2.2.1.trans hla) (hk₁.2.2.2.2.2.trans hln) hln1 h4
    (by rw [hgl]; exact haddr.of_le (by omega)) hfv htt
    (fun J hJ => by rw [hm₁]; exact hIg J (hgl ▸ hJ))
  have hk₂ : KeptArgs x y₂ := hk₁.trans (KeptArgs.of_frame hr₂)
  -- literal row
  obtain ⟨y₃, he₃, hm₃, ha₃, hr₃⟩ : ∃ y, ExecWithin w ssLit y₂ y 1 ∧ y.mem = y₂.mem ∧
      y.regs Reg.argA = la ∧
      ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.argA → y.regs i = y₂.regs i := by
    refine WP.exists_execWithin ?_
    wram_exec [ssLit, hk₂.2.2.2.2.1.trans hla]
    exact ⟨rfl, by wram_simp, fun i hi h₁ => by
      fin_cases i <;> first | exact absurd hi (by decide) | exact absurd rfl h₁ | wram_simp⟩
  have hk₃ : KeptArgs x y₃ := hk₂.trans ⟨hr₃ _ (by decide) (by decide),
    hr₃ _ (by decide) (by decide),
    hr₃ _ (by decide) (by decide), hr₃ _ (by decide) (by decide), hr₃ _ (by decide) (by decide),
    hr₃ _ (by decide) (by decide)⟩
  obtain ⟨y₄, he₄, hm₄, hr₄, hu₄⟩ := exec_litWordCode y₃ ha₃ (hk₃.2.2.2.2.2.trans hln)
    (hk₃.2.1.trans hN) haN hln1 h4 hn1
  have hk₄ : KeptArgs x y₄ := hk₃.trans (KeptArgs.of_frame hr₄)
  have hpb₄ : y₄.regs Reg.passBase = b + 5 :=
    (hr₄ _ (by decide)).trans ((hr₃ _ (by decide) (by decide)).trans
      ((hr₂ _ (by decide)).trans hp₁))
  -- equation table
  obtain ⟨y₅, he₅, hm₅, hw₅, hp₅, hl₅, hr₅⟩ : ∃ y, ExecWithin w ssEqns y₄ y 5 ∧ y.mem = y₄.mem ∧
      y.regs Reg.passWord = litWordOf N la ln ∧ y.regs Reg.passBase = b + 5 + 3 * N ∧
      y.regs Reg.passLen = E ∧
      ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.passWord → i ≠ Reg.passBase → i ≠ Reg.passLen →
        y.regs i = y₄.regs i := by
    have hN₄ := hk₄.2.1.trans hN
    have hE₄ := hk₄.2.2.1.trans hE
    have hf : Fits w (b + 5 + 3 * N) := haddr.of_le (by omega)
    refine WP.exists_execWithin ?_
    wram_exec [ssEqns, hu₄, hN₄, hE₄, hpb₄, hf]
    exact ⟨rfl, by wram_simp, by wram_simp; omega, by wram_simp, fun i hi h₁ h₂ h₃ => by
      fin_cases i <;> first | exact absurd hi (by decide) | exact absurd rfl h₁ |
        exact absurd rfl h₂ | exact absurd rfl h₃ | wram_simp⟩
  have hk₅ : KeptArgs x y₅ := hk₄.trans ⟨hr₅ _ (by decide) (by decide) (by decide) (by decide),
    hr₅ _ (by decide) (by decide) (by decide) (by decide),
    hr₅ _ (by decide) (by decide) (by decide) (by decide),
    hr₅ _ (by decide) (by decide) (by decide) (by decide),
    hr₅ _ (by decide) (by decide) (by decide) (by decide),
    hr₅ _ (by decide) (by decide) (by decide) (by decide)⟩
  -- the memory before the equation pass, outside the gate table
  have hmem₅ : ∀ c, (c < b + 5 ∨ b + 5 + 3 * N ≤ c) → y₅.mem c = x.mem c := fun c hc => by
    rw [hm₅, hm₄, hm₃, hf₂ c (by rw [hgl]; omega), hm₁]
  obtain ⟨y₆, he₆, hr₆, he₆', hf₆⟩ := exec_substPass (n := N + 1) P.eqnRows y₅ hp₅
    (hl₅.trans hel.symm) (hk₅.2.2.2.1.trans hv) hw₅ (by omega)
    (litWordOf_lt haN hln1 |>.trans_le (Nat.pow_le_pow_right (by decide) (by omega))) hn2
    (by rw [hel]; exact haddr) (fun j hj => by
      rw [hmem₅ (b + 5 + 3 * N + j) (by omega)]; exact hIe j (hel ▸ hj)) heq
  have hk₆ : KeptArgs x y₆ := hk₅.trans (KeptArgs.of_frame hr₆)
  -- output code
  obtain ⟨y₇, he₇, hm₇, ha₇, hd₇, hr₇⟩ : ∃ y, ExecWithin w ssOut y₆ y 4 ∧ y.mem = y₆.mem ∧
      y.regs Reg.argA = v ∧ y.regs Reg.argD = P.out ∧
      ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.argA → i ≠ Reg.argD → y.regs i = y₆.regs i := by
    have hb₆ := hk₆.1.trans hb
    have hv₆ := hk₆.2.2.2.1.trans hv
    have ho : y₆.mem (b + 3) = P.out := by
      rw [hf₆ (b + 3) (by rw [hel]; omega), hmem₅ (b + 3) (by omega)]; exact hIo
    have hf3 : Fits w (b + 3) := haddr.of_le (by omega)
    refine WP.exists_execWithin ?_
    wram_exec [ssOut, hb₆, hv₆, ho, hf3]
    exact ⟨rfl, by wram_simp, by wram_simp, fun i hi h₁ h₂ => by
      fin_cases i <;> first | exact absurd hi (by decide) | exact absurd rfl h₁ |
        exact absurd rfl h₂ | wram_simp⟩
  have hk₇ : KeptArgs x y₇ := hk₆.trans ⟨hr₇ _ (by decide) (by decide) (by decide),
    hr₇ _ (by decide) (by decide) (by decide), hr₇ _ (by decide) (by decide) (by decide),
    hr₇ _ (by decide) (by decide) (by decide), hr₇ _ (by decide) (by decide) (by decide),
    hr₇ _ (by decide) (by decide) (by decide)⟩
  obtain ⟨y₈, he₈, hm₈, hr₈, ho₈⟩ := exec_substOutCode y₇ ha₇ (hk₇.2.2.2.2.1.trans hla)
    (hk₇.2.2.2.2.2.trans hln) hd₇ hln1 hout hfv hfa
  have hk₈ : KeptArgs x y₈ := hk₇.trans (KeptArgs.of_frame hr₈)
  -- store
  obtain ⟨y₉, he₉, hm₉, hr₉⟩ : ∃ y, ExecWithin w ssStore y₈ y 3 ∧
      y.mem = Function.update y₈.mem (b + 3) (substOut v la ln P.out) ∧
      ∀ i : Fin 32, 14 ≤ i.val → y.regs i = y₈.regs i := by
    have hb₈ := hk₈.1.trans hb
    have hf3 : Fits w (b + 3) := haddr.of_le (by omega)
    refine WP.exists_execWithin ?_
    wram_exec [ssStore, hb₈, ho₈, hf3]
    exact ⟨by wram_simp, fun i hi => by
      fin_cases i <;> first | exact absurd hi (by decide) | wram_simp⟩
  have hlate : ∀ c, c ≠ b + 3 → y₉.mem c = y₆.mem c := fun c hc => by
    rw [hm₉, Function.update_of_ne hc, hm₈, hm₇]
  have hfrm : ∀ c, c ≠ b + 3 → (c < b + 5 ∨ b + 5 + 3 * N + E ≤ c) → y₉.mem c = x.mem c :=
    fun c hc hc' => by
      rw [hlate c hc]
      rcases hc' with h | h
      · rw [hf₆ c (.inl (by omega)), hmem₅ c (.inl h)]
      · rw [hf₆ c (.inr (by rw [hel]; omega)), hmem₅ c (.inr (by omega))]
  have hkeep : ∀ c, c < b + 5 + 3 * N → c ≠ b + 3 → y₉.mem c = y₂.mem c := fun c hc h3 => by
    rw [hlate c h3, hf₆ c (.inl (by omega)), hm₅, hm₄, hm₃]
  have hgate : ∀ J < P.gateRows.length,
      GateRowAt (b + 5) J (substRow v la ln (P.gateRows.getD J ⟨0, 0, 0⟩)) y₉.mem := fun J hJ => by
    obtain ⟨g₁, g₂, g₃⟩ := hg₂ J hJ
    rw [hgl] at hJ
    exact ⟨(hkeep (b + 5 + 3 * J) (by omega) (by omega)).trans g₁,
      (hkeep (b + 5 + 3 * J + 1) (by omega) (by omega)).trans g₂,
      (hkeep (b + 5 + 3 * J + 2) (by omega) (by omega)).trans g₃⟩
  have heqn : ∀ e < P.eqnRows.length, y₉.mem (b + 5 + 3 * N + e) =
      substWord v (litWordOf N la ln) (P.eqnRows.getD e 0) := fun e he => by
    rw [hlate (b + 5 + 3 * N + e) (by omega), he₆' e he]
  refine ⟨y₉, ?_, hsub hgate heqn (by rw [hm₉, Function.update_self]) hfrm, ?_,
    fun i hi h₁ h₂ h₃ h₄ h₅ => ?_, hfrm⟩
  · refine (he₁.seq (he₂.seq (he₃.seq (he₄.seq (he₅.seq (he₆.seq (he₇.seq (he₈.seq
      he₉)))))))).mono ?_
    rw [hgl, hel]; omega
  · rw [hr₉ _ (by decide), hr₈ _ (by decide), hr₇ _ (by decide) (by decide) (by decide),
      hr₆ _ (by decide)]
    exact hw₅
  · rw [hr₉ i hi, hr₈ i hi, hr₇ i hi h₄ h₅, hr₆ i hi, hr₅ i hi h₃ h₁ h₂, hr₄ i hi, hr₃ i hi h₄,
      hr₂ i hi, hr₁ i hi h₁ h₂]

end Cslib.Algorithms.WordRAM.Refuter4n
