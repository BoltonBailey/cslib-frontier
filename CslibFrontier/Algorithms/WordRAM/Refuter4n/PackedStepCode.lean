/-
Copyright (c) 2026 Ryan Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan Anderson
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedAffineRepCode
public import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedApply
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.MemFrame
import Mathlib.Data.List.GetD

/-!
# Word-RAM code for the steps of the packed `4n - 9d` refuter

Standard-basis Word-RAM programs for the steps `pApplyStep` of the packed refuter on the memory
image `Stored` of a packed state, composed from the operation programs of `PackedOpsCode` and the
search programs of `PackedScanCode`, `PackedSearchCode` and `PackedAffineRepCode`, each with an
execution theorem in the library's Word-RAM cost model (`Cslib.WordRAM.ExecWithin`: every
instruction is charged). This file has the deletion steps, the move and unit deletion; it continues
`PackedAffineRepCode` (issue `#4322`, Milestone 4) and claims no running time for the refuter.

**Bounds kept by the operations.** The operation programs need width-free bounds on the packed state
(table lengths, rows within range, words below their bit ranges): `CodeOK` of `PackedState`, which
a valid represented state satisfies (`Rep.codeOK`). The packed operations listed below keep it for
arguments within range (`CodeOK.subst`, `CodeOK.deleteGate`, ...). The step programs take `CodeOK`
instead of a new invariant on `State`; their dispatch is not in this file. The execution
theorems of the steps are stated for the image `Stored L P` at a layout `L`, with the addresses
of `Layout`.

## Main definitions

* `Cslib.Algorithms.WordRAM.Refuter4n.pDeleteEqnCode`, `pDeleteEqnTime`: `pDeleteEqn` on the
  image, a fixed `Code .standard 32`, and its instruction bound.
* `Cslib.Algorithms.WordRAM.Refuter4n.deleteConstraintCode`, `deleteConstraintTime`:
  `pDeleteConstraint` of a child code (`childOfCode`) on the image, a fixed `Code .standard 32`,
  and its instruction bound.
* `Cslib.Algorithms.WordRAM.Refuter4n.deleteDeadGateCode`, `moveAffineStepCode`: the steps
  `.deleteDeadGate J` and `.moveAffine J` on the image, fixed `Code .standard 32`.
* `Cslib.Algorithms.WordRAM.Refuter4n.pUnitDeleteCode`, `pUnitDeleteTime`: the step
  `.deleteUnitParam x e` (`pUnitDelete`) on the image, a fixed `Code .standard 32`, and its
  instruction bound.
* `Cslib.Algorithms.WordRAM.Refuter4n.Reg.dA`, `Reg.dB`, `Reg.dC`: scratch registers `1`, `2`, `3`
  of the step programs.
* `Cslib.Algorithms.WordRAM.Refuter4n.keepCode`, `swapWordCode`: a program of one instruction that
  changes nothing, and the substitution word `swapWord` of an exchange, fixed `Code .standard 32`.

## Main results

* `Cslib.Algorithms.WordRAM.Refuter4n.CodeOK.subst`, `CodeOK.deleteGate`,
  `CodeOK.restrictAvoid`, `CodeOK.deleteEqn`, `CodeOK.dropTrivialEqn`, `CodeOK.swap`,
  `CodeOK.addPair`, `CodeOK.pDeleteEqn`, `CodeOK.pDeleteConstraint`: these packed operations keep
  `CodeOK` for arguments within range.
* `Cslib.Algorithms.WordRAM.Refuter4n.exec_pDeleteEqnCode`: `pDeleteEqnCode` turns the image of
  `P` at `L` into the image of `pDeleteEqn L.N e P` within `pDeleteEqnTime L.N L.E` instructions.
* `Cslib.Algorithms.WordRAM.Refuter4n.exec_deleteConstraintCode`: `deleteConstraintCode` turns
  the image of `P` at `L` into the image of `pDeleteConstraint L.N P (childOfCode L.N K)` for a
  code `K < L.N + L.E` within `deleteConstraintTime L.N L.E` instructions.
* `Cslib.Algorithms.WordRAM.Refuter4n.exec_deleteDeadGateCode`, `exec_moveAffineStepCode`: the
  two step programs turn the image of `P` at `L` into the image of `pApplyStep L.N L.E P c`
  within `37 L.N + 14 L.E + 62` and `13 L.E + 87` instructions.
* `Cslib.Algorithms.WordRAM.Refuter4n.exec_pUnitDeleteCode`: `pUnitDeleteCode` turns the image
  of `P` at `L` into the image of `pApplyStep L.N L.E P (.deleteUnitParam x e)` within
  `pUnitDeleteTime L.N L.E L.n` instructions, writing the scratch window of the oracle.

Supporting lemmas, not results:
`CodeOK.rowLt_getD`, `rowLit_lt`, `swapWord_lt`, `pApplyStep_deleteConstantGate`,
`pApplyStep_deleteShortEqn` (the two steps are `pDeleteConstraint` of the child codes `J` and
`N + e`), `Stored.of_eq_below_of_codeOK` (`Stored.of_eq_below` with the table lengths from
`CodeOK`), `exec_keepCode` and `exec_swapWordCode`.

The dispatch on the step choice is not in this file.
-/

public section

namespace Cslib.Algorithms.WordRAM.Refuter4n

open Cslib.WordRAM
open Cslib.Circuits.Boolean.AffineDisperser4n

/-! ### Bounds kept by the packed operations -/

variable {n : ℕ}

/-- The literal of a gate row within range is within range. -/
theorem rowLit_lt {N : ℕ} {r : GateRow} (hr : RowLt N r) :
    (rowLit r).1 < N + 2 ∧ (rowLit r).2 ≤ 1 := by
  grind [rowLit, RowLt, Bool.toNat_le]

namespace CodeOK

variable {N E : ℕ} {P : PackedState}

/-- The row of any name, junk or not, is within range. -/
theorem rowLt_getD (h : CodeOK N E n P) (J : ℕ) : RowLt N (P.gateRows.getD J ⟨0, 0, 0⟩) :=
  (lt_or_ge J P.gateRows.length).elim
    (fun hJ => List.getD_eq_getElem _ _ hJ ▸ h.gateRow_lt _ (List.getElem_mem hJ))
    (fun hJ => (List.getD_eq_default _ _ hJ).symm ▸
      (⟨by decide, Nat.zero_lt_succ _, Nat.zero_lt_succ _⟩ : RowLt N ⟨0, 0, 0⟩))

/-- Substitution keeps `CodeOK`. -/
theorem subst (h : CodeOK N E n P) {v la ln : ℕ} (hv : v < N) (hla : la < N + 2)
    (hln : ln ≤ 1) : CodeOK N E n (P.subst N v la ln) :=
  { h with
    gateRows_length := (List.length_map _).trans h.gateRows_length
    eqnRows_length := (List.length_map _).trans h.eqnRows_length
    gateRow_lt := fun _ hr => (List.mem_map.1 hr).elim fun _ ⟨hr₀, h'⟩ =>
      h' ▸ rowLt_substRow (h.gateRow_lt _ hr₀) hla
    eqnRow_lt := fun _ hx => (List.mem_map.1 hx).elim fun _ ⟨hr, h'⟩ =>
      h' ▸ substWord_lt (N := N + 1) (by omega)
        ((litWordOf_lt hla hln).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
        (h.eqnRow_lt _ hr)
    out_lt := by
      have : P.out % 2 ^^^ ln < 2 := Nat.xor_lt_two_pow (n := 1) (by omega) (by omega)
      grind [PackedState.subst, substOut, h.out_lt] }

/-- Deleting a gate keeps `CodeOK`. -/
theorem deleteGate (h : CodeOK N E n P) {J la ln : ℕ} (hJ : J < N) (hla : la < N + 2)
    (hln : ln ≤ 1) : CodeOK N E n (P.deleteGate N J la ln) :=
  { h.subst hJ hla hln with gates_lt := clearBit_lt h.gates_lt }

/-- Restriction keeps `CodeOK`. -/
theorem restrictAvoid (h : CodeOK N E n P) {x la ln : ℕ} (hx : x < N) (hla : la < N + 2)
    (hln : ln ≤ 1) : CodeOK N E n (P.restrictAvoid N x la ln) :=
  { h.subst hx hla hln with
    phiRows_length := (List.length_map _).trans h.phiRows_length
    phiRow_lt := fun _ hr => (List.mem_map.1 hr).elim fun _ ⟨hr₀, h'⟩ =>
      h' ▸ substWord_lt hx (litWordOf_lt hla hln) (h.phiRow_lt _ hr₀)
    params_lt := clearBit_lt h.params_lt
    pair_lt := fun c hc => h.pair_lt c (List.mem_of_mem_filter hc) }

/-- Deleting an equation keeps `CodeOK`. -/
theorem deleteEqn (h : CodeOK N E n P) {e v la ln : ℕ} (hv : v < N) (hla : la < N + 2)
    (hln : ln ≤ 1) : CodeOK N E n (P.deleteEqn N e v la ln) :=
  { h.subst hv hla hln with
    eqnRows_length := (List.length_set ..).trans (h.subst hv hla hln).eqnRows_length
    eqnRow_lt := fun _ hx => (List.mem_or_eq_of_mem_set hx).elim
      ((h.subst hv hla hln).eqnRow_lt _) (· ▸ Nat.two_pow_pos _)
    aux_lt := clearBit_lt h.aux_lt }

/-- Dropping an equation keeps `CodeOK`. -/
theorem dropTrivialEqn (h : CodeOK N E n P) (e : ℕ) : CodeOK N E n (P.dropTrivialEqn e) :=
  { h with
    eqnRows_length := (List.length_set ..).trans h.eqnRows_length
    eqnRow_lt := fun _ hx => (List.mem_or_eq_of_mem_set hx).elim
      (h.eqnRow_lt _) (· ▸ Nat.two_pow_pos _) }

/-- An exchange keeps `CodeOK`. -/
theorem swap (h : CodeOK N E n P) {x Q u : ℕ} (hx : x < N) (hQ : Q < N)
    (hu : u < 2 ^ (N + 1)) : CodeOK N E n (P.swap x Q u) :=
  { h with
    phiRows_length := (List.length_map _).trans h.phiRows_length
    phiRow_lt := fun _ hr => (List.mem_map.1 hr).elim fun _ ⟨hr₀, h'⟩ =>
      h' ▸ substWord_lt hx hu (h.phiRow_lt _ hr₀)
    params_lt := Nat.or_lt_two_pow (clearBit_lt h.params_lt) (Nat.pow_lt_pow_right (by decide) hQ)
    aux_lt := Nat.or_lt_two_pow (clearBit_lt h.aux_lt) (Nat.pow_lt_pow_right (by decide) hx) }

/-- A new pair record within range keeps `CodeOK`. -/
theorem addPair (h : CodeOK N E n P) {c : ℕ × ℕ} (hc : c.1 < 2 * N ∧ c.2 < 2 * N) :
    CodeOK N E n (P.addPair c) :=
  { h with
    pair_lt := fun _ hc' =>
      (List.mem_append.1 hc').elim (h.pair_lt _) (List.mem_singleton.1 · ▸ hc) }

/-- `pDeleteEqn` keeps `CodeOK`. -/
theorem pDeleteEqn (h : CodeOK N E n P) (e : ℕ) : CodeOK N E n (Refuter4n.pDeleteEqn N e P) := by
  have hb := Bool.toNat_le ((P.eqnRows.getD e 0).testBit N)
  unfold Refuter4n.pDeleteEqn
  split
  · next v hv =>
    have hvN := List.mem_range.1 (List.mem_of_find?_eq_some hv)
    split
    · next u hu =>
      exact h.deleteEqn hvN
        (Nat.add_lt_add_right (List.mem_range.1 (List.mem_of_find?_eq_some hu)) 2) hb
    · exact h.deleteEqn hvN (by omega) (by omega)
  · exact h.dropTrivialEqn e

/-- `pDeleteConstraint` keeps `CodeOK` for a gate name below `N`. -/
theorem pDeleteConstraint (h : CodeOK N E n P) {c : ℕ ⊕ ℕ}
    (hc : ∀ J, c = .inl J → J < N) : CodeOK N E n (Refuter4n.pDeleteConstraint N P c) := by
  cases c with
  | inl J =>
    exact h.deleteGate (hc J rfl) (rowLit_lt (h.rowLt_getD J)).1 (rowLit_lt (h.rowLt_getD J)).2
  | inr e => exact h.pDeleteEqn e

end CodeOK

/-- `Stored.of_eq_below` with the table lengths from `CodeOK L.N L.E L.n P`. -/
theorem Stored.of_eq_below_of_codeOK {L : Layout} {P : PackedState} {mem mem' : ℕ → ℕ}
    (h : Stored L P mem) (hP : CodeOK L.N L.E L.n P) (hk : P.pairs.length ≤ L.N)
    (hm : ∀ c < L.top, mem' c = mem c) : Stored L P mem' :=
  h.of_eq_below hP.gateRows_length.le hP.eqnRows_length.le hP.phiRows_length.le hk hm

/-! ### Deleting an equation -/

namespace Reg

/-- Scratch register `1` of the step programs (a register of the callee bank), usually an
address. -/
abbrev dA : Fin 32 := 1
/-- Scratch register `2` of the step programs (a register of the callee bank), usually a
constant. -/
abbrev dB : Fin 32 := 2
/-- Scratch register `3` of the step programs (a register of the callee bank). -/
abbrev dC : Fin 32 := 3

end Reg

open Reg (dA dB dC)

open Reg in
/-- The equation word `Reg.eqnIdx` into `Reg.argA`, the auxiliary mask into `Reg.argD`, the bound
`N` into `Reg.passLen`. -/
private def deLoad : Code .standard 32 := ram[
  dA ← argN + argN; dA ← dA + argN; dA ← base + dA; dB ← #5; dA ← dA + dB; dA ← dA + eqnIdx;
  argA ← *dA; dB ← #1; dA ← base + dB; argD ← *dA; passLen ← argN ]

open Reg in
/-- The auxiliary term `Reg.wT` as the deleted name and the excluded name. -/
private def deMid : Code .standard 32 := ram[ passVar ← wT; argB ← wT ]

open Reg in
/-- The literal of the deleted name: the right-hand side when there is no other term
(`Reg.wT = N`), the other term `Reg.wT` negated by it otherwise. -/
private def deArgs : Code .standard 32 := ram[
  dB ← #1; dA ← argA >>> argN; tmp₂ ← dA &&& dB;
  if wT = argN then [ argB ← tmp₂; argC ← #0 ]
  else [ dB ← #2; argB ← wT + dB; argC ← tmp₂ ] ]

open Reg in
/-- `pDeleteEqn` for the equation `Reg.eqnIdx` (`exec_pDeleteEqnCode`): the least auxiliary term
(`bothBitsCode`), then either `dropTrivialEqnCode` or the least other term (`otherBitCode`) and
`deleteEqnCode`. -/
def pDeleteEqnCode : Code .standard 32 :=
  .seq deLoad (.seq bothBitsCode (.branch (.eq wT argN) dropTrivialEqnCode
    (.seq deMid (.seq otherBitCode (.seq deArgs deleteEqnCode)))))

/-- The time bound of `pDeleteEqnCode` in the library's Word-RAM cost model. -/
@[expose] def pDeleteEqnTime (N E : ℕ) : ℕ := 65 * N + 14 * E + 103

attribute [local wram_arith] Layout.eqnAddr Layout.phiAddr Layout.pairAddr Layout.top

/-- **`pDeleteEqn` on the memory image.** With the base address `L.base`, the name bound `L.N`, the
number `L.E` of equation words and an equation name `e < L.E` in `Reg.base`, `Reg.argN`, `Reg.numE`
and `Reg.eqnIdx`, for the image of `P` at the layout `L` with `CodeOK L.N L.E L.n P`,
`pDeleteEqnCode` turns the image of `P` into the image of `pDeleteEqn L.N e P` within
`pDeleteEqnTime L.N L.E` instructions, at every width `w ≥ max 4 (L.N + 2)` at which `L.phiAddr 0`
fits. It changes no register from `14` on except `Reg.passBase`, `Reg.passLen`, `Reg.passVar`,
`Reg.passWord`, `Reg.argA`, `Reg.argB`, `Reg.argC`, `Reg.argD` and `Reg.tmp₂`, and no cell below
`L.base` or from `L.phiAddr 0` on. -/
theorem exec_pDeleteEqnCode {w e : ℕ} {L : Layout} {P : PackedState} (x : Data 32)
    (hb : x.regs Reg.base = L.base) (hN : x.regs Reg.argN = L.N) (hE : x.regs Reg.numE = L.E)
    (he : x.regs Reg.eqnIdx = e) (heE : e < L.E) (h4 : 4 ≤ w) (hw : L.N + 2 ≤ w)
    (haddr : Fits w (L.phiAddr 0)) (hI : Stored L P x.mem) (hP : CodeOK L.N L.E L.n P) :
    ∃ y, ExecWithin w pDeleteEqnCode x y (pDeleteEqnTime L.N L.E) ∧
      Stored L (pDeleteEqn L.N e P) y.mem ∧
      (∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.passBase → i ≠ Reg.passLen → i ≠ Reg.passVar →
        i ≠ Reg.passWord → i ≠ Reg.argA → i ≠ Reg.argB → i ≠ Reg.argC → i ≠ Reg.argD →
        i ≠ Reg.tmp₂ → y.regs i = x.regs i) ∧
      ∀ c, (c < L.base ∨ L.phiAddr 0 ≤ c) → y.mem c = x.mem c := by
  set W := P.eqnRows.getD e 0 with hWdef
  have hfW : Fits w W := hP.fits_eqn hw e heE
  have hfaux : Fits w P.aux := Fits.mono hP.aux_lt (by omega)
  have hrow : x.mem (L.base + (L.N + L.N + L.N) + 5 + e) = W :=
    (congrArg x.mem (by wram_omega)).trans (hI.eqnRow (hP.eqnRows_length.symm ▸ heE))
  wram_exec * [pDeleteEqnCode, deLoad, hrow, hI.aux]
  wram_call (exec_bothBitsCode (N := L.N) (W := W) (A := P.aux)) with x₁ ⟨m₁, r₁, s₁⟩
  rcases hv : (List.range L.N).find? (fun i => W.testBit i && P.aux.testBit i) with _ | v
  case' none =>
    wram_exec * [s₁, hv, Option.getD_none]
    wram_call (exec_dropTrivialEqnCode (L := L) (e := e)) [hP.gateRows_length.le, haddr, hI]
      with y ⟨Iy, ry, my⟩
    simp only [pDeleteEqn, ← hWdef, hv]
  case' some =>
    have hvN : v < L.N := List.mem_range.1 (List.mem_of_find?_eq_some hv)
    wram_exec * [s₁, hv, Option.getD_some, hvN.ne, deMid]
    wram_call (exec_otherBitCode (N := L.N) (W := W) (v := v)) with x₂ ⟨m₂, r₂, s₂⟩
    have hbt := Bool.toNat_le (W.testBit L.N)
    rcases hu' : (List.range L.N).find? (fun i => W.testBit i && i != v) with _ | u'
    case' none => wram_exec * [deArgs, s₂, hu', Option.getD_none, Nat.shiftRight_and_one]
    case' some =>
      have hu'N : u' < L.N := List.mem_range.1 (List.mem_of_find?_eq_some hu')
      wram_exec * [deArgs, s₂, hu', Option.getD_some, hu'N.ne, Nat.shiftRight_and_one]
    all_goals
      wram_call (exec_deleteEqnCode (L := L) (v := v) (e := e))
          [haddr, hI, hP.gateRows_length, hP.eqnRows_length, hP.fits_tt h4, hP.eqnRow_lt,
            hP.fits_out hw, hfaux] with y ⟨Iy, ry, my⟩
      simp only [pDeleteEqn, ← hWdef, hv, hu']
  all_goals
    refine ⟨by dsimp only [pDeleteEqnTime]; omega, Iy,
      fun i hi h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ => ?_, by mem_frame⟩
    have := not_mem_lowRegs hi
    regs_frame

open Reg in
/-- `pDeleteConstraint` of the child code `Reg.tmp₁` (`childOfCode`): a gate below `N` is
deleted as its literal (`rowLitCode`, `deleteGateCode`), an equation `K - N` through
`pDeleteEqnCode` (`exec_deleteConstraintCode`). -/
def deleteConstraintCode : Code .standard 32 :=
  .branch (.lt tmp₁ argN) (.seq (ram[ passVar ← tmp₁ ]) (.seq rowLitCode deleteGateCode))
    (.seq (ram[ eqnIdx ← tmp₁ - argN ]) pDeleteEqnCode)

/-- The time bound of `deleteConstraintCode` in the library's Word-RAM cost model. -/
@[expose] def deleteConstraintTime (N E : ℕ) : ℕ := pDeleteEqnTime N E + 3

/-- Register exceptions in the frame for `exec_deleteConstraintCode`. -/
abbrev deleteConstraintChanged : List (Fin 32) :=
  [Reg.passBase, Reg.passLen, Reg.passVar, Reg.passWord, Reg.argA, Reg.argB, Reg.argC, Reg.argD,
    Reg.tmp₂, Reg.eqnIdx]

/-- **`pDeleteConstraint` on the memory image.** With the base address `L.base`, the name bound
`L.N`, the number `L.E` of equation words and a child code `K < L.N + L.E` in `Reg.base`,
`Reg.argN`, `Reg.numE` and `Reg.tmp₁`, for the image of `P` at the layout `L` with
`CodeOK L.N L.E L.n P`, `deleteConstraintCode` turns the image of `P` into the image of
`pDeleteConstraint L.N P (childOfCode L.N K)` within `deleteConstraintTime L.N L.E` instructions, at
every width `w ≥ max 4 (L.N + 2)` at which `L.phiAddr 0` fits. It changes no register from `14` on
except `Reg.passBase`, `Reg.passLen`, `Reg.passVar`, `Reg.passWord`, `Reg.argA`, `Reg.argB`,
`Reg.argC`, `Reg.argD`, `Reg.tmp₂` and `Reg.eqnIdx`, and no cell below `L.base` or from
`L.phiAddr 0` on. -/
theorem exec_deleteConstraintCode {w K : ℕ} {L : Layout} {P : PackedState} (x : Data 32)
    (hb : x.regs Reg.base = L.base) (hN : x.regs Reg.argN = L.N) (hE : x.regs Reg.numE = L.E)
    (hK : x.regs Reg.tmp₁ = K) (hKlt : K < L.N + L.E) (h4 : 4 ≤ w) (hw : L.N + 2 ≤ w)
    (haddr : Fits w (L.phiAddr 0)) (hI : Stored L P x.mem) (hP : CodeOK L.N L.E L.n P) :
    ∃ y, ExecWithin w deleteConstraintCode x y (deleteConstraintTime L.N L.E) ∧
      Stored L (pDeleteConstraint L.N P (childOfCode L.N K)) y.mem ∧
      Set.EqOn y.regs x.regs (keptRegs deleteConstraintChanged) ∧
      ∀ c, (c < L.base ∨ L.phiAddr 0 ≤ c) → y.mem c = x.mem c := by
  simp only [Set.EqOn, keptRegs, Set.mem_ofPred_eq, deleteConstraintChanged, List.mem_cons,
    List.not_mem_nil, or_false, not_or, ← ne_eq, and_imp]
  by_cases hKN : K < L.N
  case' pos =>
    wram_exec * [deleteConstraintCode, hKN]
    wram_call (exec_rowLitCode (N := L.N) (J := K))
        [show Fits w (L.base + 5 + 3 * L.N) from haddr.of_le (by wram_omega),
          hI, hP.gateRows_length, hP.rowLt_getD K]
      with x₁ ⟨m₁, b₁, c₁, r₁⟩
    wram_call (exec_deleteGateCode_of_codeOK (L := L) (J := K))
      [(rowLit_lt (hP.rowLt_getD K)).1, (rowLit_lt (hP.rowLt_getD K)).2, haddr, hI, hP]
      with y ⟨Iy, ry, my⟩
  case' neg =>
    wram_exec * [deleteConstraintCode, hKN]
    wram_call (exec_pDeleteEqnCode (L := L) (e := K - L.N)) [haddr, hI, hP] with y ⟨Iy, ry, my⟩
  all_goals
    exact ⟨by dsimp only [deleteConstraintTime, pDeleteEqnTime]; omega,
      by simpa only [childOfCode, hKN, ↓reduceIte, pDeleteConstraint] using Iy,
      by regs_frame, by mem_frame⟩

/-! ### The deletion steps and the move -/

/-- The step `.deleteConstantGate J` is `pDeleteConstraint` of the child code `J`, so
`deleteConstraintCode` performs it. -/
theorem pApplyStep_deleteConstantGate {N E J : ℕ} (P : PackedState) (hJ : J < N) :
    pApplyStep N E P (.deleteConstantGate J) = pDeleteConstraint N P (childOfCode N J) := by
  simp only [pApplyStep, childOfCode, hJ, ↓reduceIte]

/-- The step `.deleteShortEqn e` is `pDeleteConstraint` of the child code `N + e`, so
`deleteConstraintCode` performs it. -/
theorem pApplyStep_deleteShortEqn {N E e : ℕ} (P : PackedState) :
    pApplyStep N E P (.deleteShortEqn e) = pDeleteConstraint N P (childOfCode N (N + e)) := by
  simp only [pApplyStep, childOfCode, show ¬ N + e < N by omega, ↓reduceIte,
    Nat.add_sub_cancel_left]

open Reg in
/-- The step `.deleteDeadGate J` for the gate `Reg.passVar`: delete it as the constant `0`
(`exec_deleteDeadGateCode`). -/
def deleteDeadGateCode : Code .standard 32 := .seq (ram[ argB ← #0; argC ← #0 ]) deleteGateCode

/-- **The step `.deleteDeadGate J` on the memory image.** With the base address `L.base`, the name
bound `L.N`, the number `L.E` of equation words and a gate name `J < L.N` in `Reg.base`, `Reg.argN`,
`Reg.numE` and `Reg.passVar`, for the image of `P` at the layout `L` with `CodeOK L.N L.E L.n P`,
`deleteDeadGateCode` turns the image of `P` into the image of
`pApplyStep L.N L.E P (.deleteDeadGate J)` within `37 L.N + 14 L.E + 62` instructions, at every
width `w ≥ max 4 (L.N + 2)` at which `L.phiAddr 0` fits. It changes no register from `14` on except
`Reg.passBase`, `Reg.passLen`, `Reg.passWord`, `Reg.argA`, `Reg.argB`, `Reg.argC` and `Reg.argD`,
and no cell below `L.base` or from `L.phiAddr 0` on. -/
theorem exec_deleteDeadGateCode {w J : ℕ} {L : Layout} {P : PackedState} (x : Data 32)
    (hb : x.regs Reg.base = L.base) (hN : x.regs Reg.argN = L.N) (hE : x.regs Reg.numE = L.E)
    (hv : x.regs Reg.passVar = J) (hJN : J < L.N) (h4 : 4 ≤ w) (hw : L.N + 2 ≤ w)
    (haddr : Fits w (L.phiAddr 0)) (hI : Stored L P x.mem) (hP : CodeOK L.N L.E L.n P) :
    ∃ y, ExecWithin w deleteDeadGateCode x y (37 * L.N + 14 * L.E + 62) ∧
      Stored L (pApplyStep L.N L.E P (.deleteDeadGate J)) y.mem ∧
      (∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.passBase → i ≠ Reg.passLen → i ≠ Reg.passWord →
        i ≠ Reg.argA → i ≠ Reg.argB → i ≠ Reg.argC → i ≠ Reg.argD → y.regs i = x.regs i) ∧
      ∀ c, (c < L.base ∨ L.phiAddr 0 ≤ c) → y.mem c = x.mem c := by
  wram_exec * [deleteDeadGateCode]
  wram_call (exec_deleteGateCode_of_codeOK (L := L) (J := J)) [haddr, hI, hP] with y ⟨Iy, ry, my⟩
  exact ⟨by omega, Iy, by regs_frame, by mem_frame⟩

open Reg in
/-- The step `.moveAffine J` for the gate `Reg.passVar`: the fresh equation name
(`freshEqnCode`), then `moveAffineCode` (`exec_moveAffineStepCode`). -/
def moveAffineStepCode : Code .standard 32 :=
  .seq freshEqnCode (.seq (ram[ eqnIdx ← wQ; argB ← passVar ]) moveAffineCode)

/-- **The step `.moveAffine J` on the memory image.** With the base address `L.base`, the name bound
`L.N`, the number `L.E` of equation words and a gate name `J < L.N` in `Reg.base`, `Reg.argN`,
`Reg.numE` and `Reg.passVar`, for the image of `P` at the layout `L` with `CodeOK L.N L.E L.n P` and
a fresh equation name `pFreshEqn L.N L.E P < L.E`, `moveAffineStepCode` turns the image of `P` into
the image of `pApplyStep L.N L.E P (.moveAffine J)` within `13 L.E + 87` instructions, at every
width `w ≥ max 4 (L.N + 2)` at which `L.phiAddr 1` fits. It changes no register from `14` on except
`Reg.passBase`, `Reg.passLen`, `Reg.passWord`, `Reg.eqnIdx`, `Reg.argA`, `Reg.argB`, `Reg.argD`,
`Reg.tmp₁` and `Reg.tmp₂`, and no cell below `L.base` or from `L.phiAddr 0` on. -/
theorem exec_moveAffineStepCode {w J : ℕ} {L : Layout} {P : PackedState} (x : Data 32)
    (hb : x.regs Reg.base = L.base) (hN : x.regs Reg.argN = L.N) (hE : x.regs Reg.numE = L.E)
    (hv : x.regs Reg.passVar = J) (hJN : J < L.N) (hfresh : pFreshEqn L.N L.E P < L.E)
    (h4 : 4 ≤ w) (hw : L.N + 2 ≤ w) (haddr : Fits w (L.phiAddr 1)) (hI : Stored L P x.mem)
    (hP : CodeOK L.N L.E L.n P) :
    ∃ y, ExecWithin w moveAffineStepCode x y (13 * L.E + 87) ∧
      Stored L (pApplyStep L.N L.E P (.moveAffine J)) y.mem ∧
      (∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.passBase → i ≠ Reg.passLen → i ≠ Reg.passWord →
        i ≠ Reg.eqnIdx → i ≠ Reg.argA → i ≠ Reg.argB → i ≠ Reg.argD → i ≠ Reg.tmp₁ →
        i ≠ Reg.tmp₂ → y.regs i = x.regs i) ∧
      ∀ c, (c < L.base ∨ L.phiAddr 0 ≤ c) → y.mem c = x.mem c := by
  refine WP.exists_execWithin ?_
  unfold moveAffineStepCode
  wram_call (exec_freshEqnCode (N := L.N) (E := L.E) (P := P))
    [haddr, hI, hP.eqnRows_length, hP.fits_eqn hw] with x₁ ⟨m₁, s₁, r₁⟩
  wram_exec *
  wram_call (exec_moveAffineCode (L := L) (J := J) (e := pFreshEqn L.N L.E P))
      [show Fits w (L.phiAddr 0) from haddr.of_le (by wram_omega), hI, hP.gateRows_length,
        hP.rowLt_getD J, Fits.mono (w' := w) hP.gates_lt (by omega),
        Fits.mono (w' := w) hP.aux_lt (by omega)]
    with y ⟨Iy, ry, my⟩
  exact ⟨by omega, Iy, by regs_frame, by mem_frame⟩

/-! ### Unit deletion -/

/-- The substitution word of an exchange with `Q < N` and a mask below `2 ^ N` is below
`2 ^ (N + 1)`. -/
theorem swapWord_lt {N x Q : ℕ} {rep : Bool × ℕ} (hm : rep.2 < 2 ^ N) (hQ : Q < N) :
    swapWord N x Q rep < 2 ^ (N + 1) := by
  have hN1 : 2 ^ N < 2 ^ (N + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  refine Nat.or_lt_two_pow ((Nat.xor_lt_two_pow (clearBit_lt hm)
    (Nat.pow_lt_pow_right (by decide) hQ)).trans hN1) ?_
  split_ifs <;> first | exact hN1 | exact Nat.two_pow_pos _

open Reg in
/-- The search of `pUnitDelete` starts at `Q = 0` with no hit (`Reg.argD = N`). -/
private def udInit : Code .standard 32 := ram[ argQ ← #0; argD ← argN ]

open Reg in
/-- The auxiliary bit `Reg.argQ` into `dA`, and `1` into `dB`. -/
private def udAux : Code .standard 32 := ram[
  dB ← #1; dA ← base + dB; dA ← *dA; dA ← dA >>> argQ; dA ← dA &&& dB ]

open Reg in
/-- Bit `Reg.passVar` of the mask `Reg.tmp₂` into `dA`, and `1` into `dB`. -/
private def udBit : Code .standard 32 := ram[ dB ← #1; dA ← tmp₂ >>> passVar; dA ← dA &&& dB ]

open Reg in
/-- The program of one instruction that changes nothing (the idle arm of a branch). -/
def keepCode : Code .standard 32 := ram[ argD ← argD ]

open Reg in
/-- The test of `Q = Reg.argQ`: if `Q` is auxiliary and the mask of its representation has bit
`Reg.passVar`, record `Q` in `Reg.argD`. -/
private def udTest : Code .standard 32 :=
  .seq udAux (.branch (.eq dA dB) (.seq findAffineRepCode (.seq udBit
    (.branch (.eq dA dB) (ram[ argD ← argQ ]) keepCode))) keepCode)

open Reg in
/-- One step of the search: the test while there is no hit, then the next `Q`. -/
private def udBody : Code .standard 32 :=
  .seq (.branch (.eq argD argN) udTest keepCode) (ram[ dB ← #1; argQ ← argQ + dB ])

open Reg in
/-- The substitution word `swapWord N x Q (c, m)` for the parameter `Reg.passVar`, the auxiliary
variable `Reg.argQ`, the constant `Reg.tmp₁` and the mask `Reg.tmp₂`, into `Reg.passWord`. -/
def swapWordCode : Code .standard 32 := ram[
  dB ← #1; dA ← dB <<< passVar; dA ← tmp₂ &&& dA; dA ← tmp₂ ^^^ dA; dC ← dB <<< argQ;
  dA ← dA ^^^ dC; dC ← tmp₁ <<< argN; passWord ← dA ||| dC ]

open Reg in
/-- The step `.deleteUnitParam x e` for the parameter `Reg.passVar` and the equation
`Reg.eqnIdx` (`exec_pUnitDeleteCode`): the search for the least auxiliary `Q` whose
representation (`findAffineRepCode`) contains the parameter, with the index in `Reg.argQ` and the
hit in `Reg.argD`, querying the representation only while there is no hit; on a hit, the
representation of the hit once more, the substitution word, `swapCode` and `dropEqnCode`. -/
def pUnitDeleteCode : Code .standard 32 :=
  .seq udInit (.seq (.loop (.lt argQ argN) udBody)
    (.branch (.eq argD argN) keepCode
      (.seq (ram[ argQ ← argD ]) (.seq findAffineRepCode (.seq swapWordCode
        (.seq swapCode (.seq (ram[ argB ← passVar ]) dropEqnCode)))))))

/-- The time bound of `pUnitDeleteCode` in the library's Word-RAM cost model: at most `N + 1`
affine representations (`findAffineRepTime`) and `17 (N + 1) + 14 n + 74` further
instructions. -/
@[expose] def pUnitDeleteTime (N E n : ℕ) : ℕ :=
  (N + 1) * (findAffineRepTime N E + 17) + 14 * n + 74

/-- `keepCode` runs in one instruction and leaves the data unchanged. -/
theorem exec_keepCode {w : ℕ} (z : Data 32) : ExecWithin w keepCode z z 1 :=
  ExecWithin.copy_self

/-- With the parameter `x < N` in `Reg.passVar`, the auxiliary variable `Q < N` in `Reg.argQ`, `N`
in `Reg.argN`, and the constant and the mask `rep.2 < 2 ^ N` of `rep` in `Reg.tmp₁` and `Reg.tmp₂`,
at a width `w ≥ N + 2`, `swapWordCode` leaves `swapWord N x Q rep` in `Reg.passWord` within `8`
instructions, changing no memory and no other register from `14` on. -/
theorem exec_swapWordCode {w N x Q : ℕ} {rep : Bool × ℕ} (z : Data 32)
    (hx : z.regs Reg.passVar = x) (hQ : z.regs Reg.argQ = Q) (hN : z.regs Reg.argN = N)
    (hc : z.regs Reg.tmp₁ = rep.1.toNat) (hm : z.regs Reg.tmp₂ = rep.2) (hmN : rep.2 < 2 ^ N)
    (hxN : x < N) (hQN : Q < N) (hw : N + 2 ≤ w) :
    ∃ z', ExecWithin w swapWordCode z z' 8 ∧ z'.mem = z.mem ∧
      z'.regs Reg.passWord = swapWord N x Q rep ∧
      ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.passWord → z'.regs i = z.regs i := by
  rcases rep with ⟨_ | _, m⟩
  all_goals
    have hxq : m ^^^ (m &&& 2 ^ x) ^^^ 2 ^ Q < 2 ^ N :=
      Nat.xor_lt_two_pow (clearBit_lt hmN) (Nat.pow_lt_pow_right (by decide) hQN)
    wram_exec * [swapWordCode, hx, hQ, hN, hc, hm, Nat.one_shiftLeft, Nat.zero_shiftLeft,
      Nat.or_zero, Bool.toNat_false, Bool.toNat_true]
    exact ⟨rfl, by wram_simp [swapWord, clearBit, Bool.false_eq_true, ↓reduceIte, Nat.or_zero],
      fun i hi h₁ => by
        have := not_mem_lowRegs hi
        wram_simp⟩

/-- **The step `.deleteUnitParam x e` on the memory image.** With the base address `L.base`, the
name bound `L.N`, the numbers `L.E` and `L.n` of equation words and parameter rows, a parameter
`x < L.N` and an equation name `e < L.E` in `Reg.base`, `Reg.argN`, `Reg.numE`, `Reg.numIn`,
`Reg.passVar` and `Reg.eqnIdx`, for the image of `P` at the layout `L` with `CodeOK L.N L.E L.n P`
and at most `L.N` pair records, `pUnitDeleteCode` turns the image of `P` into the image of
`pApplyStep L.N L.E P (.deleteUnitParam x e)` within `pUnitDeleteTime L.N L.E L.n` instructions, at
every width `w ≥ L.N + 2` at which the end `Z + L.E + L.N + 1` of the scratch window of the oracle
at `Z = L.top` fits. It changes no register from `14` on except `Reg.passBase`,
`Reg.passLen`, `Reg.passWord`, `Reg.argQ`, `Reg.argA`, `Reg.argB`, `Reg.argC`, `Reg.argD`,
`Reg.tmp₁` and `Reg.tmp₂`, and no cell below `L.base` or from `Z + L.E + L.N + 1` on. -/
theorem exec_pUnitDeleteCode {w x e : ℕ} {L : Layout} {P : PackedState} (y₀ : Data 32)
    (hb : y₀.regs Reg.base = L.base) (hN : y₀.regs Reg.argN = L.N) (hE : y₀.regs Reg.numE = L.E)
    (hn : y₀.regs Reg.numIn = L.n) (hx : y₀.regs Reg.passVar = x) (he : y₀.regs Reg.eqnIdx = e)
    (hxN : x < L.N) (heE : e < L.E) (hw : L.N + 2 ≤ w)
    (haddr : Fits w (L.top + L.E + L.N + 1)) (hI : Stored L P y₀.mem)
    (hP : CodeOK L.N L.E L.n P) (hk : P.pairs.length ≤ L.N) :
    ∃ y, ExecWithin w pUnitDeleteCode y₀ y (pUnitDeleteTime L.N L.E L.n) ∧
      Stored L (pApplyStep L.N L.E P (.deleteUnitParam x e)) y.mem ∧
      (∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.passBase → i ≠ Reg.passLen → i ≠ Reg.passWord →
        i ≠ Reg.argQ → i ≠ Reg.argA → i ≠ Reg.argB → i ≠ Reg.argC → i ≠ Reg.argD →
        i ≠ Reg.tmp₁ → i ≠ Reg.tmp₂ → y.regs i = y₀.regs i) ∧
      ∀ c, (c < L.base ∨ L.top + L.E + L.N + 1 ≤ c) → y.mem c = y₀.mem c := by
  let p (Q : ℕ) := P.aux.testBit Q && (pFindAffineRep L.N L.E Q P).2.testBit x
  have hpar : Fits w P.params := Fits.mono hP.params_lt (by omega)
  have hfaux : Fits w P.aux := Fits.mono hP.aux_lt (by omega)
  have heq := hP.fits_eqn hw
  have hIfr (z : Data 32) (hz : ∀ c, (c < L.top ∨ L.top + L.E + L.N + 1 ≤ c) → z.mem c = y₀.mem c) :
      Stored L P z.mem := hI.of_eq_below_of_codeOK hP hk fun c hc => hz c (.inl hc)
  let Inv (z : Data 32) : Prop :=
    z.regs Reg.argQ ≤ L.N ∧ z.regs Reg.argD = ((List.range (z.regs Reg.argQ)).find? p).getD L.N ∧
      (∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.argQ → i ≠ Reg.argD → i ≠ Reg.argC → i ≠ Reg.tmp₁ →
        i ≠ Reg.tmp₂ → z.regs i = y₀.regs i) ∧
      ∀ c, (c < L.top ∨ L.top + L.E + L.N + 1 ≤ c) → z.mem c = y₀.mem c
  wram_exec * [pUnitDeleteCode, udInit, hN]
  wram_call (ExecWithin.loop_invariant (T := findAffineRepTime L.N L.E + 15) Inv
      (fun z => L.N - z.regs Reg.argQ))
    with x₂ ⟨⟨hle, D₂, k₂, m₂⟩, hstop⟩
  · have kN₂ : x₂.regs Reg.argN = L.N := by regs_frame
    have hQend : x₂.regs Reg.argQ = L.N := by simp only [Cond.holds_lt, kN₂] at hstop; omega
    have hI₂ := hIfr x₂ m₂
    rcases hfind : (List.range L.N).find? p with _ | Q
    · wram_exec * [hQend, D₂, hfind, Option.getD_none, kN₂, keepCode]
      exact ⟨by wram_simp [pUnitDeleteTime, Nat.add_mul, Nat.mul_add]; omega, by
          dsimp only [p] at hfind
          simpa only [pApplyStep, pUnitDelete, hfind, Data.set_mem] using hI₂,
        by regs_frame, fun c hc => m₂ c (by wram_omega)⟩
    · have hQN : Q < L.N := List.mem_range.1 (List.mem_of_find?_eq_some hfind)
      wram_exec * [hQend, D₂, hfind, Option.getD_some, kN₂, hQN.ne]
      wram_call (exec_findAffineRepCode (P := P))
          [haddr, hI₂, hP.gateRows_length.le, hP.eqnRows_length, hP.phiRows_length.le, hk,
            hpar, heq] with y₁ ⟨hconst, hmask, -, r₁, I₁, f₁⟩
      have hmask_lt := pFindAffineRep_snd_lt L.N L.E Q P
      wram_call (exec_swapWordCode (rep := pFindAffineRep L.N L.E Q P)) [hmask_lt]
        with y₂ ⟨m₂', hword, r₂⟩
      have hu := swapWord_lt (x := x) hmask_lt hQN
      wram_call (exec_swapCode (L := L))
          [hu, show Fits w (L.phiAddr L.n) from haddr.of_le (by wram_omega), I₁,
            hP.gateRows_length, hP.eqnRows_length, hP.phiRows_length, hpar, hfaux, hP.phiRow_lt]
        with y₃ ⟨I₃, r₃, f₃⟩
      wram_exec *
      wram_call (exec_dropEqnCode (L := L))
          [hP.gateRows_length.le, show Fits w (L.phiAddr 0) from haddr.of_le (by wram_omega),
            Fits.mono (w' := w) (hP.swap hxN hQN hu).aux_lt (by omega), I₃] with y ⟨Iy, ry, fy⟩
      exact ⟨by wram_simp [pUnitDeleteTime, Nat.add_mul, Nat.mul_add]; omega, by
          dsimp only [p] at hfind
          simpa only [pApplyStep, pUnitDelete, hfind] using Iy,
        by regs_frame, by mem_frame⟩
  · intro z ⟨hle, hF, hr, hm⟩ hlt
    have kN : z.regs Reg.argN = L.N := by regs_frame
    have hQlt : z.regs Reg.argQ < L.N := by rwa [Cond.holds_lt, kN] at hlt
    have hlo {i : Fin 32} (hi : 14 ≤ i.val) : i ≠ dA ∧ i ≠ dB :=
      ⟨Fin.ne_of_val_ne (by simp only [dA, Fin.val_one]; omega),
        Fin.ne_of_val_ne (by simp only [dB]; omega)⟩
    have hIz := hIfr z hm
    wram_exec * [udBody, hF, kN, udTest, udAux, hIz.aux, keepCode, Nat.shiftRight_and_one]
    on_goal 1 =>
      wram_call (exec_findAffineRepCode (P := P))
          [haddr, hIz, hP.gateRows_length.le, hP.eqnRows_length, hP.phiRows_length.le, hk,
            hpar, heq] with z₃ ⟨_, hm₃, _, r₃, _, m₃⟩
      have hfm₃ : Fits w _ :=
        Fits.mono (pFindAffineRep_snd_lt L.N L.E (z.regs Reg.argQ) P) (by omega)
      wram_exec * [udBit, hm₃, keepCode, show z₃.regs Reg.argQ = z.regs Reg.argQ by regs_frame,
        Nat.shiftRight_and_one]
    all_goals
      refine ⟨⟨by wram_simp; omega, by wram_simp [List.find?_range_succ_getD p hQlt, hF]; grind,
        fun i hi _ _ _ _ _ => ?_, by mem_frame⟩, by wram_simp; omega⟩
      obtain ⟨_, _⟩ := hlo hi
      regs_frame
  · exact ⟨by wram_simp [Nat.zero_le],
      by wram_simp [List.range_zero, List.find?_nil, Option.getD_none],
      fun i hi hQ hD _ _ _ => by wram_simp, fun _ _ => rfl⟩

end Cslib.Algorithms.WordRAM.Refuter4n
