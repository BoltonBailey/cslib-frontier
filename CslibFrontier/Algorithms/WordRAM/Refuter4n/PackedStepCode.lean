/-
Copyright (c) 2026 Ryan Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan Anderson
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedAffineRepCode
public import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedApply
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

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
`N + e`), `exec_keepCode`, `exec_swapWordCode` and `deleteConstraintCode_frame` (the frame of
`exec_deleteConstraintCode` against a list of changed registers that contains the ones the
program changes).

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
  obtain ⟨-, hl, hr'⟩ := hr
  dsimp only [rowLit]
  split_ifs <;> refine ⟨?_, ?_⟩ <;> dsimp only <;>
    first | omega | exact Bool.toNat_le _ | exact (Bool.toNat_le _).trans_lt (by omega)

namespace CodeOK

variable {N E : ℕ} {P : PackedState}

/-- The row of any name, junk or not, is within range. -/
theorem rowLt_getD (h : CodeOK N E n P) (J : ℕ) : RowLt N (P.gateRows.getD J ⟨0, 0, 0⟩) := by
  by_cases hJ : J < P.gateRows.length
  · rw [List.getD_eq_getElem _ _ hJ]
    exact h.gateRow_lt _ (List.getElem_mem hJ)
  · rw [List.getD_eq_default _ _ (by omega)]
    change (0 : ℕ) < 16 ∧ 0 < N + 2 ∧ 0 < N + 2
    exact ⟨by decide, by omega, by omega⟩

/-- Substitution keeps `CodeOK`. -/
theorem subst (h : CodeOK N E n P) {v la ln : ℕ} (hv : v < N) (hla : la < N + 2)
    (hln : ln ≤ 1) : CodeOK N E n (P.subst N v la ln) where
  gateRows_length := by simp [PackedState.subst, h.gateRows_length]
  eqnRows_length := by simp [PackedState.subst, h.eqnRows_length]
  phiRows_length := h.phiRows_length
  gateRow_lt := fun r hr => by
    obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.1 hr
    exact rowLt_substRow (h.gateRow_lt r₀ hr₀) hla
  eqnRow_lt := fun x hx => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    exact substWord_lt (N := N + 1) (by omega)
      ((litWordOf_lt hla hln).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
      (h.eqnRow_lt r hr)
  phiRow_lt := h.phiRow_lt
  params_lt := h.params_lt
  aux_lt := h.aux_lt
  gates_lt := h.gates_lt
  out_lt := by
    change substOut v la ln P.out < 2 * N + 4
    unfold substOut
    split_ifs
    · have h2 : P.out % 2 ^^^ ln < 2 ^ 1 :=
        Nat.xor_lt_two_pow (by rw [pow_one]; exact Nat.mod_lt _ (by decide))
          (by rw [pow_one]; omega)
      rw [pow_one] at h2
      omega
    · exact h.out_lt
  pair_lt := h.pair_lt

/-- Deleting a gate keeps `CodeOK`. -/
theorem deleteGate (h : CodeOK N E n P) {J la ln : ℕ} (hJ : J < N) (hla : la < N + 2)
    (hln : ln ≤ 1) : CodeOK N E n (P.deleteGate N J la ln) :=
  { h.subst hJ hla hln with gates_lt := clearBit_lt h.gates_lt }

/-- Restriction keeps `CodeOK`. -/
theorem restrictAvoid (h : CodeOK N E n P) {x la ln : ℕ} (hx : x < N) (hla : la < N + 2)
    (hln : ln ≤ 1) : CodeOK N E n (P.restrictAvoid N x la ln) :=
  { h.subst hx hla hln with
    phiRows_length := by simp [PackedState.restrictAvoid, h.phiRows_length]
    phiRow_lt := fun r hr => by
      obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.1 hr
      exact substWord_lt hx (litWordOf_lt hla hln) (h.phiRow_lt r₀ hr₀)
    params_lt := clearBit_lt h.params_lt
    pair_lt := fun c hc => h.pair_lt c (List.mem_of_mem_filter hc) }

/-- Deleting an equation keeps `CodeOK`. -/
theorem deleteEqn (h : CodeOK N E n P) {e v la ln : ℕ} (hv : v < N) (hla : la < N + 2)
    (hln : ln ≤ 1) : CodeOK N E n (P.deleteEqn N e v la ln) :=
  { h.subst hv hla hln with
    eqnRows_length := by simp [PackedState.deleteEqn, h.eqnRows_length]
    eqnRow_lt := fun x hx => by
      rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact (h.subst hv hla hln).eqnRow_lt x hx
      · exact Nat.two_pow_pos _
    aux_lt := clearBit_lt h.aux_lt }

/-- Dropping an equation keeps `CodeOK`. -/
theorem dropTrivialEqn (h : CodeOK N E n P) (e : ℕ) : CodeOK N E n (P.dropTrivialEqn e) :=
  { h with
    eqnRows_length := by simp [PackedState.dropTrivialEqn, h.eqnRows_length]
    eqnRow_lt := fun x hx => by
      rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact h.eqnRow_lt x hx
      · exact Nat.two_pow_pos _ }

/-- An exchange keeps `CodeOK`. -/
theorem swap (h : CodeOK N E n P) {x Q u : ℕ} (hx : x < N) (hQ : Q < N)
    (hu : u < 2 ^ (N + 1)) : CodeOK N E n (P.swap x Q u) :=
  { h with
    phiRows_length := by simp [PackedState.swap, h.phiRows_length]
    phiRow_lt := fun r hr => by
      obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.1 hr
      exact substWord_lt hx hu (h.phiRow_lt r₀ hr₀)
    params_lt := Nat.or_lt_two_pow (clearBit_lt h.params_lt)
      (Nat.pow_lt_pow_right (by decide) hQ)
    aux_lt := Nat.or_lt_two_pow (clearBit_lt h.aux_lt)
      (Nat.pow_lt_pow_right (by decide) hx) }

/-- A new pair record within range keeps `CodeOK`. -/
theorem addPair (h : CodeOK N E n P) {c : ℕ × ℕ} (hc : c.1 < 2 * N ∧ c.2 < 2 * N) :
    CodeOK N E n (P.addPair c) :=
  { h with
    pair_lt := fun c' hc' => by
      rcases List.mem_append.1 hc' with hc' | hc'
      · exact h.pair_lt c' hc'
      · rw [List.mem_singleton.1 hc']; exact hc }

/-- `pDeleteEqn` keeps `CodeOK`. -/
theorem pDeleteEqn (h : CodeOK N E n P) (e : ℕ) : CodeOK N E n (Refuter4n.pDeleteEqn N e P) := by
  have hb := Bool.toNat_le ((P.eqnRows.getD e 0).testBit N)
  unfold Refuter4n.pDeleteEqn
  split
  · next v hv =>
    have hvN : v < N := List.mem_range.1 (List.mem_of_find?_eq_some hv)
    split
    · next u hu =>
      have huN : u < N := List.mem_range.1 (List.mem_of_find?_eq_some hu)
      exact h.deleteEqn hvN (by omega) hb
    · exact h.deleteEqn hvN (by omega) (by omega)
  · exact h.dropTrivialEqn e

/-- `pDeleteConstraint` keeps `CodeOK` for a gate name below `N`. -/
theorem pDeleteConstraint (h : CodeOK N E n P) {c : ℕ ⊕ ℕ}
    (hc : ∀ J, c = .inl J → J < N) : CodeOK N E n (Refuter4n.pDeleteConstraint N P c) := by
  cases c with
  | inl J =>
    have hJ := hc J rfl
    obtain ⟨h₁, h₂⟩ := rowLit_lt (h.rowLt_getD J)
    exact h.deleteGate hJ h₁ h₂
  | inr e => exact h.pDeleteEqn e

end CodeOK

/-! ### Deleting an equation -/

private theorem ne_of_fourteen_le {i j : Fin 32} (hi : 14 ≤ i.val) (hj : j.val < 14) : i ≠ j :=
  fun h => by subst h; omega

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

/-- Reading bit `i` of a word `W` that fits as `W >>> i &&& 1`: the shifted word and the bit fit,
and the result is the bit. -/
private theorem bitRead {w W i : ℕ} (hW : Fits w W) (h1 : Fits w 1) :
    Fits w (W >>> i) ∧ W >>> i &&& 1 = (W.testBit i).toNat ∧ Fits w (W.testBit i).toNat :=
  ⟨hW.of_le (Nat.shiftRight_le _ _), Nat.shiftRight_and_one _ _, h1.of_le (Bool.toNat_le _)⟩

private theorem exec_deArgs {w N W s : ℕ} (z : Data 32) (hW : z.regs Reg.argA = W)
    (hN : z.regs Reg.argN = N) (hs : z.regs Reg.wT = s) (hsN : s ≤ N) (hw : N + 2 ≤ w)
    (hfW : Fits w W) :
    ∃ z', ExecWithin w deArgs z z' 8 ∧ z'.mem = z.mem ∧
      z'.regs Reg.argB = (if s = N then (W.testBit N).toNat else s + 2) ∧
      z'.regs Reg.argC = (if s = N then 0 else (W.testBit N).toNat) ∧
      ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.argB → i ≠ Reg.argC → i ≠ Reg.tmp₂ →
        z'.regs i = z.regs i := by
  have hNw : Fits w (N + 2) := (fits_self w).of_le hw
  have h1 : Fits w 1 := hNw.of_le (by omega)
  have h2 : Fits w 2 := hNw.of_le (by omega)
  have hs2 : Fits w (s + 2) := hNw.of_le (by omega)
  obtain ⟨hsr, hbit, hbt⟩ := bitRead (i := N) hfW h1
  refine WP.exists_execWithin ?_
  unfold deArgs
  by_cases hsN' : s = N
  · subst hsN'
    wram_exec [hW, hN, hs, hsr, hbit, hbt, h1]
    refine ⟨rfl, by wram_simp, by wram_simp, fun i hi h₁ h₂ h₃ => ?_⟩
    fin_cases i <;> first | exact absurd hi (by decide) | exact absurd rfl h₁ |
      exact absurd rfl h₂ | exact absurd rfl h₃ | wram_simp
  · wram_exec [hW, hN, hs, hsr, hbit, hbt, h1, h2, hs2, hsN']
    refine ⟨rfl, by first | (wram_simp; done) | (wram_simp; simp [hsN']),
      by first | (wram_simp; done) | (wram_simp; simp [hsN']), fun i hi h₁ h₂ h₃ => ?_⟩
    fin_cases i <;> first | exact absurd hi (by decide) | exact absurd rfl h₁ |
      exact absurd rfl h₂ | exact absurd rfl h₃ | wram_simp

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
  obtain ⟨b, N, E, n⟩ := L
  dsimp only [Layout.eqnAddr, Layout.phiAddr, Layout.pairAddr, Nat.add_zero] at *
  obtain ⟨W, hWdef⟩ : ∃ W, P.eqnRows.getD e 0 = W := ⟨_, rfl⟩
  have hfW : Fits w W := hWdef ▸ hP.fits_eqn hw e heE
  have hfaux : Fits w P.aux := Fits.mono hP.aux_lt (by omega)
  have hN1 : Fits w (N + 1) := haddr.of_le (by omega)
  -- the load
  obtain ⟨x₁, e₁, m₁, a₁, d₁, l₁, r₁⟩ : ∃ y, ExecWithin w deLoad x y 11 ∧ y.mem = x.mem ∧
      y.regs Reg.argA = W ∧ y.regs Reg.argD = P.aux ∧ y.regs Reg.passLen = N ∧
      ∀ i : Fin 32, i ≠ Reg.argA → i ≠ Reg.argD → i ≠ Reg.passLen → i ≠ dA → i ≠ dB →
        y.regs i = x.regs i := by
    have hW' : x.mem (b + (N + N + N) + 5 + e) = W := by
      have hw₀ : x.mem (b + 5 + 3 * N + e) = P.eqnRows.getD e 0 :=
        hI.eqnRow (e := e) (by rw [hP.eqnRows_length]; exact heE)
      rw [show b + (N + N + N) + 5 + e = b + 5 + 3 * N + e by omega, hw₀, hWdef]
    have f₁ : Fits w (b + (N + N + N) + 5 + e) := haddr.of_le (by omega)
    have f₂ : Fits w (b + (N + N + N) + 5) := haddr.of_le (by omega)
    have f₃ : Fits w (b + (N + N + N)) := haddr.of_le (by omega)
    have f₄ : Fits w (N + N + N) := haddr.of_le (by omega)
    have f₅ : Fits w (N + N) := haddr.of_le (by omega)
    have f₆ : Fits w (b + 1) := haddr.of_le (by omega)
    have f₇ : Fits w 5 := haddr.of_le (by omega)
    have f₈ : Fits w 1 := haddr.of_le (by omega)
    refine WP.exists_execWithin ?_
    wram_exec [deLoad, hb, hN, he, hW', hI.aux, hfW, hfaux, f₁, f₂, f₃, f₄, f₅, f₆, f₇, f₈]
    exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, fun i h₁ h₂ h₃ h₄ h₅ => by
      fin_cases i <;> first | exact absurd rfl h₁ | exact absurd rfl h₂ | exact absurd rfl h₃ |
        exact absurd rfl h₄ | exact absurd rfl h₅ | wram_simp⟩
  -- the least auxiliary term
  obtain ⟨x₂, e₂, m₂, r₂, s₂⟩ := exec_bothBitsCode x₁ a₁ d₁ l₁ hfW hfaux hN1
  have k₂ : ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.argA → i ≠ Reg.argD → i ≠ Reg.passLen →
      x₂.regs i = x.regs i := fun i hi h₁ h₂ h₃ =>
    (r₂ i hi).trans (r₁ i h₁ h₂ h₃ (ne_of_fourteen_le hi (by decide))
      (ne_of_fourteen_le hi (by decide)))
  have hI₂ : Stored ⟨b, N, E, n⟩ P x₂.mem := by rw [m₂, m₁]; exact hI
  have hb₂ : x₂.regs Reg.base = b :=
    (k₂ _ (by decide) (by decide) (by decide) (by decide)).trans hb
  have hN₂ : x₂.regs Reg.argN = N :=
    (k₂ _ (by decide) (by decide) (by decide) (by decide)).trans hN
  have he₂ : x₂.regs Reg.eqnIdx = e :=
    (k₂ _ (by decide) (by decide) (by decide) (by decide)).trans he
  rcases hv : (List.range N).find? (fun i => W.testBit i && P.aux.testBit i) with _ | v
  · -- no auxiliary term: drop the equation
    have hc : (Cond.eq Reg.wT Reg.argN).Holds x₂ := by
      rw [Cond.holds_eq, s₂, hv, hN₂, Option.getD_none]
    obtain ⟨y, ey, Iy, ry, my⟩ :=
      exec_dropTrivialEqnCode (L := ⟨b, N, E, n⟩) x₂ hb₂ hN₂ he₂ heE hP.gateRows_length.le haddr
        hI₂
    dsimp only [Layout.eqnAddr, Layout.phiAddr, Nat.add_zero] at my
    have hpd : pDeleteEqn N e P = P.dropTrivialEqn e := by simp only [pDeleteEqn, hWdef, hv]
    refine ⟨y, (e₁.seq (e₂.seq (ExecWithin.branch_pos hc ey))).mono ?_, hpd ▸ Iy,
      fun i hi h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ => ?_, fun c hc => ?_⟩
    · unfold pDeleteEqnTime; omega
    · rw [ry i hi h₄, k₂ i hi h₅ h₈ h₂]
    · rw [my c (by omega), m₂, m₁]
  · -- the auxiliary term `v`
    have hvN : v < N := List.mem_range.1 (List.mem_of_find?_eq_some hv)
    have hs₂ : x₂.regs Reg.wT = v := by rw [s₂, hv, Option.getD_some]
    have hc : ¬ (Cond.eq Reg.wT Reg.argN).Holds x₂ := by
      rw [Cond.holds_eq, hs₂, hN₂]; omega
    obtain ⟨x₃, e₃, m₃, p₃, b₃, r₃⟩ : ∃ y, ExecWithin w deMid x₂ y 2 ∧ y.mem = x₂.mem ∧
        y.regs Reg.passVar = v ∧ y.regs Reg.argB = v ∧
        ∀ i : Fin 32, i ≠ Reg.passVar → i ≠ Reg.argB → y.regs i = x₂.regs i := by
      refine WP.exists_execWithin ?_
      wram_exec [deMid, hs₂]
      exact ⟨rfl, by wram_simp, by wram_simp, fun i h₁ h₂ => by
        fin_cases i <;> first | exact absurd rfl h₁ | exact absurd rfl h₂ | wram_simp⟩
    have k₃ : ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.passVar → i ≠ Reg.argB → i ≠ Reg.argA →
        i ≠ Reg.argD → i ≠ Reg.passLen → x₃.regs i = x.regs i := fun i hi h₁ h₂ h₃ h₄ h₅ =>
      (r₃ i h₁ h₂).trans (k₂ i hi h₃ h₄ h₅)
    obtain ⟨x₄, e₄, m₄, r₄, s₄⟩ := exec_otherBitCode x₃
      ((r₃ _ (by decide) (by decide)).trans ((r₂ _ (by decide)).trans a₁)) b₃
      ((r₃ _ (by decide) (by decide)).trans ((r₂ _ (by decide)).trans l₁)) hfW hN1
    obtain ⟨u, hu⟩ : ∃ u, ((List.range N).find? fun i => W.testBit i && i != v).getD N = u :=
      ⟨_, rfl⟩
    have huN : u ≤ N := hu ▸ List.find?_range_getD_le N _
    obtain ⟨x₅, e₅, m₅, b₅, c₅, r₅⟩ := exec_deArgs x₄
      ((r₄ _ (by decide)).trans ((r₃ _ (by decide) (by decide)).trans
        ((r₂ _ (by decide)).trans a₁)))
      ((r₄ _ (by decide)).trans ((r₃ _ (by decide) (by decide)).trans hN₂)) (s₄.trans hu) huN hw
      hfW
    have k₅ : ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.passVar → i ≠ Reg.argB → i ≠ Reg.argA →
        i ≠ Reg.argD → i ≠ Reg.passLen → i ≠ Reg.argC → i ≠ Reg.tmp₂ →
        x₅.regs i = x.regs i := fun i hi h₁ h₂ h₃ h₄ h₅ h₆ h₇ =>
      (r₅ i hi h₂ h₆ h₇).trans ((r₄ i hi).trans (k₃ i hi h₁ h₂ h₃ h₄ h₅))
    have hla : (if u = N then (W.testBit N).toNat else u + 2) < N + 2 := by
      have := Bool.toNat_le (W.testBit N)
      split_ifs <;> omega
    have hln : (if u = N then 0 else (W.testBit N).toNat) ≤ 1 := by
      have := Bool.toNat_le (W.testBit N)
      split_ifs <;> omega
    have hI₅ : Stored ⟨b, N, E, n⟩ P x₅.mem := by rw [m₅, m₄, m₃]; exact hI₂
    obtain ⟨y, ey, Iy, ry, my⟩ := exec_deleteEqnCode (L := ⟨b, N, E, n⟩) x₅
      ((k₅ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hb)
      ((k₅ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hN)
      ((k₅ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hE)
      ((r₅ _ (by decide) (by decide) (by decide) (by decide)).trans ((r₄ _ (by decide)).trans p₃))
      b₅ c₅
      ((k₅ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans he)
      hvN heE hla hln h4 hw haddr hI₅ hP.gateRows_length hP.eqnRows_length (hP.fits_tt h4)
      hP.eqnRow_lt (hP.fits_out hw) hfaux
    dsimp only [Layout.phiAddr, Nat.add_zero] at ey Iy my
    have hpd : pDeleteEqn N e P = P.deleteEqn N e v
        (if u = N then (W.testBit N).toNat else u + 2)
        (if u = N then 0 else (W.testBit N).toNat) := by
      simp only [pDeleteEqn, hWdef, hv]
      rcases hu' : (List.range N).find? (fun i => W.testBit i && i != v) with _ | u'
      · rw [hu', Option.getD_none] at hu
        subst hu
        simp
      · have hu'N : u' < N := List.mem_range.1 (List.mem_of_find?_eq_some hu')
        rw [hu', Option.getD_some] at hu
        subst hu
        simp [hu'N.ne]
    refine ⟨y, (e₁.seq (e₂.seq (ExecWithin.branch_neg hc
      (e₃.seq (e₄.seq (e₅.seq ey)))))).mono ?_, hpd ▸ Iy,
      fun i hi h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ => ?_, fun c hc => ?_⟩
    · unfold pDeleteEqnTime; omega
    · rw [ry i hi h₁ h₂ h₄ h₅ h₆ h₈, k₅ i hi h₃ h₆ h₅ h₈ h₂ h₇ h₉]
    · rw [my c hc, m₅, m₄, m₃, m₂, m₁]

/-! ### Deleting a constraint -/

open Reg in
/-- `pDeleteConstraint` of the child code `Reg.tmp₁` (`childOfCode`): a gate below `N` is
deleted as its literal (`rowLitCode`, `deleteGateCode`), an equation `K - N` through
`pDeleteEqnCode` (`exec_deleteConstraintCode`). -/
def deleteConstraintCode : Code .standard 32 :=
  .branch (.lt tmp₁ argN) (.seq (ram[ passVar ← tmp₁ ]) (.seq rowLitCode deleteGateCode))
    (.seq (ram[ eqnIdx ← tmp₁ - argN ]) pDeleteEqnCode)

/-- The time bound of `deleteConstraintCode` in the library's Word-RAM cost model. -/
@[expose] def deleteConstraintTime (N E : ℕ) : ℕ := pDeleteEqnTime N E + 3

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
      (∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.passBase → i ≠ Reg.passLen → i ≠ Reg.passVar →
        i ≠ Reg.passWord → i ≠ Reg.argA → i ≠ Reg.argB → i ≠ Reg.argC → i ≠ Reg.argD →
        i ≠ Reg.tmp₂ → i ≠ Reg.eqnIdx → y.regs i = x.regs i) ∧
      ∀ c, (c < L.base ∨ L.phiAddr 0 ≤ c) → y.mem c = x.mem c := by
  obtain ⟨b, N, E, n⟩ := L
  dsimp only [Layout.eqnAddr, Layout.phiAddr, Layout.pairAddr, Nat.add_zero] at *
  have hfK : Fits w K := haddr.of_le (by omega)
  by_cases hKN : K < N
  · -- a gate
    have hc : (Cond.lt Reg.tmp₁ Reg.argN).Holds x := by rw [Cond.holds_lt, hK, hN]; exact hKN
    obtain ⟨x₁, e₁, m₁, v₁, r₁⟩ : ∃ y, ExecWithin w (ram[ Reg.passVar ← Reg.tmp₁ ] :
        Code .standard 32) x y 1 ∧ y.mem = x.mem ∧ y.regs Reg.passVar = K ∧
        ∀ i : Fin 32, i ≠ Reg.passVar → y.regs i = x.regs i :=
      ⟨_, ExecWithin.copy, Data.set_mem .., by simp [hK],
        fun i h₁ => by rw [Data.set_regs, Function.update_of_ne h₁]⟩
    have hI₁ : Stored ⟨b, N, E, n⟩ P x₁.mem := by rw [m₁]; exact hI
    have hrow := hP.rowLt_getD K
    obtain ⟨x₂, e₂, m₂, b₂, c₂, r₂⟩ := exec_rowLitCode x₁ ((r₁ _ (by decide)).trans hb) v₁ hKN h4
      hw (haddr.of_le (by omega)) hI₁ hP.gateRows_length hrow
    obtain ⟨hl₁, hl₂⟩ := rowLit_lt hrow
    have k₂ : ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.passVar → i ≠ Reg.argB → i ≠ Reg.argC →
        x₂.regs i = x.regs i := fun i hi h₁ h₂ h₃ => (r₂ i hi h₂ h₃).trans (r₁ i h₁)
    obtain ⟨y, ey, Iy, ry, my⟩ := exec_deleteGateCode (L := ⟨b, N, E, n⟩) x₂
      ((k₂ _ (by decide) (by decide) (by decide) (by decide)).trans hb)
      ((k₂ _ (by decide) (by decide) (by decide) (by decide)).trans hN)
      ((k₂ _ (by decide) (by decide) (by decide) (by decide)).trans hE)
      ((r₂ _ (by decide) (by decide) (by decide)).trans v₁) b₂ c₂ hKN hl₁ hl₂ h4 hw haddr
      (by rw [m₂]; exact hI₁) hP.gateRows_length hP.eqnRows_length (hP.fits_tt h4)
      hP.eqnRow_lt (hP.fits_out hw) (Fits.mono hP.gates_lt (by omega))
    dsimp only [Layout.phiAddr, Nat.add_zero] at ey Iy my
    have hpd : pDeleteConstraint N P (childOfCode N K) = P.deleteGate N K
        (rowLit (P.gateRows.getD K ⟨0, 0, 0⟩)).1 (rowLit (P.gateRows.getD K ⟨0, 0, 0⟩)).2 := by
      simp only [childOfCode, hKN, ↓reduceIte, pDeleteConstraint]
    refine ⟨y, (ExecWithin.branch_pos hc (e₁.seq (e₂.seq ey))).mono ?_, hpd ▸ Iy,
      fun i hi h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ => ?_, fun c hc => ?_⟩
    · unfold deleteConstraintTime pDeleteEqnTime; omega
    · rw [ry i hi h₁ h₂ h₄ h₅ h₆ h₈, k₂ i hi h₃ h₆ h₇]
    · rw [my c hc, m₂, m₁]
  · -- an equation
    have hc : ¬ (Cond.lt Reg.tmp₁ Reg.argN).Holds x := by rw [Cond.holds_lt, hK, hN]; exact hKN
    obtain ⟨x₁, e₁, m₁, q₁, r₁⟩ : ∃ y, ExecWithin w (ram[ Reg.eqnIdx ← Reg.tmp₁ - Reg.argN ] :
        Code .standard 32) x y 1 ∧ y.mem = x.mem ∧ y.regs Reg.eqnIdx = K - N ∧
        ∀ i : Fin 32, i ≠ Reg.eqnIdx → y.regs i = x.regs i := by
      have hf : Fits w (K - N) := hfK.of_le (Nat.sub_le _ _)
      refine WP.exists_execWithin ?_
      wram_exec [hK, hN, hf]
      exact ⟨rfl, by wram_simp, fun i h₁ => by
        fin_cases i <;> first | exact absurd rfl h₁ | wram_simp⟩
    obtain ⟨y, ey, Iy, ry, my⟩ :=
      exec_pDeleteEqnCode (L := ⟨b, N, E, n⟩) x₁ ((r₁ _ (by decide)).trans hb)
      ((r₁ _ (by decide)).trans hN) ((r₁ _ (by decide)).trans hE) q₁ (by dsimp only; omega) h4 hw
      haddr (by rw [m₁]; exact hI) hP
    dsimp only [Layout.eqnAddr, Layout.phiAddr, Layout.pairAddr, Nat.add_zero] at ey Iy ry my
    have hpd : pDeleteConstraint N P (childOfCode N K) = pDeleteEqn N (K - N) P := by
      simp only [childOfCode, hKN, ↓reduceIte, pDeleteConstraint]
    refine ⟨y, (ExecWithin.branch_neg hc (e₁.seq ey)).mono ?_, hpd ▸ Iy,
      fun i hi h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ => ?_, fun c hc => ?_⟩
    · unfold deleteConstraintTime; omega
    · rw [ry i hi h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉, r₁ i h₁₀]
    · rw [my c hc, m₁]

/-- The register frame of `exec_deleteConstraintCode` against a list `C` of changed
registers that contains the registers it may change: every register from `14` on outside `C`
is kept. -/
theorem deleteConstraintCode_frame {x y : Data 32} {C : List (Fin 32)}
    (hC : ∀ j ∈ [Reg.passBase, Reg.passLen, Reg.passVar, Reg.passWord, Reg.argA, Reg.argB, Reg.argC,
      Reg.argD, Reg.tmp₂, Reg.eqnIdx], j ∈ C)
    (h : ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.passBase → i ≠ Reg.passLen → i ≠ Reg.passVar →
      i ≠ Reg.passWord → i ≠ Reg.argA → i ≠ Reg.argB → i ≠ Reg.argC → i ≠ Reg.argD → i ≠ Reg.tmp₂ →
      i ≠ Reg.eqnIdx → y.regs i = x.regs i) :
    ∀ i : Fin 32, 14 ≤ i.val → i ∉ C → y.regs i = x.regs i := by
  intro i hi hL
  apply h i hi <;> rintro rfl <;> exact hL (hC _ (by decide))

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
  obtain ⟨b, N, E, n⟩ := L
  dsimp only [Layout.eqnAddr, Layout.phiAddr, Layout.pairAddr, Nat.add_zero] at *
  obtain ⟨x₁, e₁, m₁, b₁, c₁, r₁⟩ : ∃ y, ExecWithin w (ram[ Reg.argB ← #0; Reg.argC ← #0 ] :
      Code .standard 32) x y 2 ∧ y.mem = x.mem ∧ y.regs Reg.argB = 0 ∧ y.regs Reg.argC = 0 ∧
      ∀ i : Fin 32, i ≠ Reg.argB → i ≠ Reg.argC → y.regs i = x.regs i := by
    have h0 : Fits w 0 := fits_zero w
    refine WP.exists_execWithin ?_
    wram_exec [h0]
    exact ⟨rfl, by wram_simp, by wram_simp, fun i h₁ h₂ => by
      fin_cases i <;> first | exact absurd rfl h₁ | exact absurd rfl h₂ | wram_simp⟩
  obtain ⟨y, ey, Iy, ry, my⟩ :=
    exec_deleteGateCode (L := ⟨b, N, E, n⟩) x₁ ((r₁ _ (by decide) (by decide)).trans hb)
      ((r₁ _ (by decide) (by decide)).trans hN) ((r₁ _ (by decide) (by decide)).trans hE)
      ((r₁ _ (by decide) (by decide)).trans hv) b₁ c₁ hJN (by omega) (by omega) h4 hw haddr
      (by rw [m₁]; exact hI) hP.gateRows_length hP.eqnRows_length (hP.fits_tt h4) hP.eqnRow_lt
      (hP.fits_out hw) (Fits.mono hP.gates_lt (by omega))
  dsimp only [Layout.phiAddr, Nat.add_zero] at ey Iy my
  refine ⟨y, (e₁.seq ey).mono (by omega), Iy, fun i hi h₁ h₂ h₃ h₄ h₅ h₆ h₇ => ?_,
    fun c hc => ?_⟩
  · rw [ry i hi h₁ h₂ h₃ h₄ h₅ h₇, r₁ i h₅ h₆]
  · rw [my c hc, m₁]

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
  obtain ⟨b, N, E, n⟩ := L
  dsimp only [Layout.eqnAddr, Layout.phiAddr, Layout.pairAddr, Nat.add_zero] at *
  obtain ⟨x₁, e₁, m₁, s₁, r₁⟩ := exec_freshEqnCode x hb hN hE hw haddr hI hP.eqnRows_length
    (hP.fits_eqn hw)
  have hv₁ : x₁.regs Reg.passVar = J := (r₁ _ (by decide) (by decide) (by decide)).trans hv
  obtain ⟨x₂, e₂, m₂, q₂, b₂, r₂⟩ : ∃ y, ExecWithin w
      (ram[ Reg.eqnIdx ← Reg.wQ; Reg.argB ← Reg.passVar ] : Code .standard 32) x₁ y 2 ∧
      y.mem = x₁.mem ∧ y.regs Reg.eqnIdx = pFreshEqn N E P ∧ y.regs Reg.argB = J ∧
      ∀ i : Fin 32, i ≠ Reg.eqnIdx → i ≠ Reg.argB → y.regs i = x₁.regs i := by
    refine WP.exists_execWithin ?_
    wram_exec [s₁, hv₁]
    exact ⟨rfl, by wram_simp, by wram_simp, fun i h₁ h₂ => by
      fin_cases i <;> first | exact absurd rfl h₁ | exact absurd rfl h₂ | wram_simp⟩
  have k₂ : ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.passBase → i ≠ Reg.passLen → i ≠ Reg.eqnIdx →
      i ≠ Reg.argB → x₂.regs i = x.regs i := fun i hi h₁ h₂ h₃ h₄ =>
    (r₂ i h₃ h₄).trans (r₁ i hi h₁ h₂)
  have haddrL : Fits w (b + 5 + 3 * N + E) := haddr.of_le (by omega)
  obtain ⟨y, ey, Iy, ry, my⟩ := exec_moveAffineCode (L := ⟨b, N, E, n⟩) x₂
    ((k₂ _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hb)
    ((k₂ _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hN) b₂ q₂ hJN
    hfresh h4 hw haddrL (by rw [m₂, m₁]; exact hI) hP.gateRows_length
    (hP.rowLt_getD J) (Fits.mono hP.gates_lt (by omega))
    (Fits.mono hP.aux_lt (by omega))
  dsimp only [Layout.phiAddr, Nat.add_zero] at Iy my
  refine ⟨y, (e₁.seq (e₂.seq ey)).mono (by omega), Iy,
    fun i hi h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ => ?_, fun c hc => ?_⟩
  · rw [ry i hi h₅ h₇ h₃ h₈ h₉, k₂ i hi h₁ h₂ h₄ h₆]
  · rw [my c hc, m₂, m₁]

/-! ### Unit deletion -/

/-- The substitution word of an exchange with `Q < N` and a mask below `2 ^ N` is below
`2 ^ (N + 1)`. -/
theorem swapWord_lt {N x Q : ℕ} {rep : Bool × ℕ} (hm : rep.2 < 2 ^ N) (hQ : Q < N) :
    swapWord N x Q rep < 2 ^ (N + 1) := by
  have hN1 : 2 ^ N < 2 ^ (N + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  unfold swapWord
  refine Nat.or_lt_two_pow ((Nat.xor_lt_two_pow (clearBit_lt hm)
    (Nat.pow_lt_pow_right (by decide) hQ)).trans hN1) ?_
  split_ifs
  · exact hN1
  · exact Nat.two_pow_pos _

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

private theorem exec_udAux {w b j A : ℕ} (z : Data 32) (hb : z.regs Reg.base = b)
    (hj : z.regs Reg.argQ = j) (hA : z.mem (b + 1) = A) (hfA : Fits w A) (hf1 : Fits w (b + 1)) :
    ∃ z', ExecWithin w udAux z z' 5 ∧ z'.mem = z.mem ∧ z'.regs dA = (A.testBit j).toNat ∧
      z'.regs dB = 1 ∧ ∀ i : Fin 32, 14 ≤ i.val → z'.regs i = z.regs i := by
  have h1 : Fits w 1 := hf1.of_le (by omega)
  obtain ⟨hsr, hbit, hbt⟩ := bitRead (i := j) hfA h1
  refine WP.exists_execWithin ?_
  wram_exec [udAux, hb, hj, hA, hfA, hsr, hbit, hbt, h1, hf1]
  exact ⟨rfl, by wram_simp, by wram_simp, fun i hi => by
    fin_cases i <;> first | exact absurd hi (by decide) | wram_simp⟩

private theorem exec_udBit {w x m : ℕ} (z : Data 32) (hm : z.regs Reg.tmp₂ = m)
    (hx : z.regs Reg.passVar = x) (hfm : Fits w m) (h1 : Fits w 1) :
    ∃ z', ExecWithin w udBit z z' 3 ∧ z'.mem = z.mem ∧ z'.regs dA = (m.testBit x).toNat ∧
      z'.regs dB = 1 ∧ ∀ i : Fin 32, 14 ≤ i.val → z'.regs i = z.regs i := by
  obtain ⟨hsr, hbit, hbt⟩ := bitRead (i := x) hfm h1
  refine WP.exists_execWithin ?_
  wram_exec [udBit, hm, hx, hsr, hbit, hbt, h1]
  exact ⟨rfl, by wram_simp, by wram_simp, fun i hi => by
    fin_cases i <;> first | exact absurd hi (by decide) | wram_simp⟩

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
  obtain ⟨c, m⟩ := rep
  dsimp only at hc hm hmN
  have hW : 2 ^ (N + 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  have hN1 : 2 ^ N < 2 ^ (N + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hfN : Fits w (2 ^ N) := hN1.trans_le hW
  have h1 : Fits w 1 := hfN.of_le Nat.one_le_two_pow
  have h0 : Fits w 0 := fits_zero w
  have hx2 : (2 : ℕ) ^ x < 2 ^ N := Nat.pow_lt_pow_right (by decide) hxN
  have hQ2 : (2 : ℕ) ^ Q < 2 ^ N := Nat.pow_lt_pow_right (by decide) hQN
  have hfx : Fits w (2 ^ x) := hx2.trans hfN
  have hfQ : Fits w (2 ^ Q) := hQ2.trans hfN
  have hfm : Fits w m := hmN.trans hfN
  have hfa : Fits w (m &&& 2 ^ x) := hfm.of_le Nat.and_le_left
  have hcl : m ^^^ (m &&& 2 ^ x) < 2 ^ N := clearBit_lt hmN
  have hfcl : Fits w (m ^^^ (m &&& 2 ^ x)) := hcl.trans hfN
  have hxq : m ^^^ (m &&& 2 ^ x) ^^^ 2 ^ Q < 2 ^ N := Nat.xor_lt_two_pow hcl hQ2
  have hfxq : Fits w (m ^^^ (m &&& 2 ^ x) ^^^ 2 ^ Q) := hxq.trans hfN
  have hor1 : Fits w ((m ^^^ (m &&& 2 ^ x) ^^^ 2 ^ Q) ||| 2 ^ N) :=
    (Nat.or_lt_two_pow (hxq.trans hN1) hN1).trans_le hW
  have hor0 : (m ^^^ (m &&& 2 ^ x) ^^^ 2 ^ Q) ||| 0 = m ^^^ (m &&& 2 ^ x) ^^^ 2 ^ Q :=
    Nat.or_zero _
  have hsx : 1 <<< x = 2 ^ x := Nat.one_shiftLeft _
  have hsQ : 1 <<< Q = 2 ^ Q := Nat.one_shiftLeft _
  have hsN : 1 <<< N = 2 ^ N := Nat.one_shiftLeft _
  have h0N : 0 <<< N = 0 := by simp
  cases c
  · have hsw : swapWord N x Q (false, m) = m ^^^ (m &&& 2 ^ x) ^^^ 2 ^ Q := by
      simp [swapWord, clearBit]
    rw [hsw]
    refine WP.exists_execWithin ?_
    wram_exec [swapWordCode, hx, hQ, hN, hc, hm, h1, h0, hsx, hsQ, h0N, hfx, hfQ, hfa, hfcl, hfxq,
        hor0,
      Bool.toNat_false]
    exact ⟨rfl, by wram_simp, fun i hi h₁ => by
      fin_cases i <;> first | exact absurd hi (by decide) | exact absurd rfl h₁ | wram_simp⟩
  · have hsw : swapWord N x Q (true, m) = (m ^^^ (m &&& 2 ^ x) ^^^ 2 ^ Q) ||| 2 ^ N := by
      simp [swapWord, clearBit]
    rw [hsw]
    refine WP.exists_execWithin ?_
    wram_exec [swapWordCode, hx, hQ, hN, hc, hm, h1, hsx, hsQ, hsN, hfx, hfQ, hfa, hfcl, hfxq, hfN,
        hor1,
      Bool.toNat_true]
    exact ⟨rfl, by wram_simp, fun i hi h₁ => by
      fin_cases i <;> first | exact absurd hi (by decide) | exact absurd rfl h₁ | wram_simp⟩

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
  obtain ⟨b, N, E, n⟩ := L
  have htop : Layout.top ⟨b, N, E, n⟩ = b + 5 + 3 * N + E + n + 2 * N := by
    dsimp only [Layout.top]; omega
  rw [htop] at haddr ⊢
  dsimp only [Layout.eqnAddr, Layout.phiAddr, Layout.pairAddr, Nat.add_zero] at *
  obtain ⟨p, hpdef⟩ : ∃ p : ℕ → Bool,
      p = fun Q => P.aux.testBit Q && (pFindAffineRep N E Q P).2.testBit x := ⟨_, rfl⟩
  have hpar : Fits w P.params := Fits.mono hP.params_lt (by omega)
  have hfaux : Fits w P.aux := Fits.mono hP.aux_lt (by omega)
  have heq := hP.fits_eqn hw
  have hfN : Fits w (N + 1) := haddr.of_le (by omega)
  have hf1 : Fits w (b + 1) := haddr.of_le (by omega)
  have htime : N * (findAffineRepTime N E + 15 + 2) = N * findAffineRepTime N E + 17 * N := by
    ring
  have htime' : (N + 1) * (findAffineRepTime N E + 17) =
      N * findAffineRepTime N E + 17 * N + findAffineRepTime N E + 17 := by ring
  -- the start of the search
  obtain ⟨x₁, e₁, m₁, q₁, d₁, r₁⟩ : ∃ y, ExecWithin w udInit y₀ y 2 ∧ y.mem = y₀.mem ∧
      y.regs Reg.argQ = 0 ∧ y.regs Reg.argD = N ∧
      ∀ i : Fin 32, i ≠ Reg.argQ → i ≠ Reg.argD → y.regs i = y₀.regs i := by
    have h0 : Fits w 0 := fits_zero w
    refine WP.exists_execWithin ?_
    wram_exec [udInit, hN, h0]
    exact ⟨rfl, by wram_simp, by wram_simp, fun i h₁ h₂ => by
      fin_cases i <;> first | exact absurd rfl h₁ | exact absurd rfl h₂ | wram_simp⟩
  -- the image of `P` stays while no cell outside the scratch window changes
  have hIfr (z : Data 32) (hz : ∀ c, (c < b + 5 + 3 * N + E + n + 2 * N ∨
      b + 5 + 3 * N + E + n + 2 * N + E + N + 1 ≤ c) → z.mem c = y₀.mem c) :
      Stored ⟨b, N, E, n⟩ P z.mem :=
    hI.of_eq_below hP.gateRows_length.le hP.eqnRows_length.le hP.phiRows_length.le hk
      fun c hc => hz c (.inl (by dsimp only [Layout.top] at hc; omega))
  -- the search
  let Inv (j : ℕ) (z : Data 32) : Prop :=
    z.regs Reg.argD = ((List.range j).find? p).getD N ∧
      (∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.argQ → i ≠ Reg.argD → i ≠ Reg.argC → i ≠ Reg.tmp₁ →
        i ≠ Reg.tmp₂ → z.regs i = y₀.regs i) ∧
      ∀ c, (c < b + 5 + 3 * N + E + n + 2 * N ∨
        b + 5 + 3 * N + E + n + 2 * N + E + N + 1 ≤ c) → z.mem c = y₀.mem c
  have hbody (z : Data 32) (hz : Inv (z.regs Reg.argQ) z) (hlt : z.regs Reg.argQ < N) :
      ∃ z', ExecWithin w udBody z z' (findAffineRepTime N E + 15) ∧
        Inv (z.regs Reg.argQ + 1) z' ∧ z'.regs Reg.argQ = z.regs Reg.argQ + 1 := by
    obtain ⟨hF, hr, hm⟩ := hz
    obtain ⟨j, hj⟩ : ∃ j, z.regs Reg.argQ = j := ⟨_, rfl⟩
    rw [hj] at hF hlt ⊢
    have hpj : p j = (P.aux.testBit j && (pFindAffineRep N E j P).2.testBit x) := by rw [hpdef]
    have hIz : Stored ⟨b, N, E, n⟩ P z.mem := hIfr z hm
    have kb : z.regs Reg.base = b :=
      (hr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hb
    have kN : z.regs Reg.argN = N :=
      (hr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hN
    have kE : z.regs Reg.numE = E :=
      (hr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hE
    have kn : z.regs Reg.numIn = n :=
      (hr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hn
    have kx : z.regs Reg.passVar = x :=
      (hr _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx
    -- the test, while there is no hit
    obtain ⟨z₁, f₁, m₁', D₁, r₁'⟩ : ∃ z₁, ExecWithin w
        (.branch (.eq Reg.argD Reg.argN) udTest keepCode) z z₁ (findAffineRepTime N E + 13) ∧
        (∀ c, (c < b + 5 + 3 * N + E + n + 2 * N ∨
          b + 5 + 3 * N + E + n + 2 * N + E + N + 1 ≤ c) → z₁.mem c = z.mem c) ∧
        z₁.regs Reg.argD = ((List.range (j + 1)).find? p).getD N ∧
        ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.argD → i ≠ Reg.argC → i ≠ Reg.tmp₁ →
          i ≠ Reg.tmp₂ → z₁.regs i = z.regs i := by
      rw [List.find?_range_succ_getD p hlt]
      by_cases hFN : ((List.range j).find? p).getD N = N
      · have hc : (Cond.eq Reg.argD Reg.argN).Holds z := by rw [Cond.holds_eq, hF, hFN, kN]
        obtain ⟨z₂, f₂, m₂, a₂, b₂, r₂⟩ := exec_udAux z kb hj hIz.aux hfaux hf1
        by_cases ha : P.aux.testBit j = true
        · have hc₂ : (Cond.eq dA dB).Holds z₂ := by
            rw [Cond.holds_eq, a₂, b₂, ha, Bool.toNat_true]
          obtain ⟨z₃, f₃, t₃, u₃, c₃, r₃, I₃, m₃⟩ := exec_findAffineRepCode z₂
            ((r₂ Reg.base (by decide)).trans kb) ((r₂ Reg.argN (by decide)).trans kN)
            ((r₂ Reg.numE (by decide)).trans kE) ((r₂ Reg.numIn (by decide)).trans kn)
            ((r₂ Reg.argQ (by decide)).trans hj) hlt hw
            (haddr.of_le (by dsimp only [Layout.top]; omega)) (by rw [m₂]; exact hIz)
            hP.gateRows_length.le hP.eqnRows_length hP.phiRows_length.le hk hpar heq
          dsimp only [Layout.top] at m₃
          obtain ⟨z₄, f₄, m₄, a₄, b₄, r₄⟩ := exec_udBit z₃ u₃
            ((r₃ Reg.passVar (by decide) (by decide) (by decide) (by decide)).trans
              ((r₂ Reg.passVar (by decide)).trans kx))
            (Fits.mono (pFindAffineRep_snd_lt N E j P) (by omega)) (hfN.of_le (by omega))
          by_cases hb' : (pFindAffineRep N E j P).2.testBit x = true
          · have hc₄ : (Cond.eq dA dB).Holds z₄ := by
              rw [Cond.holds_eq, a₄, b₄, hb', Bool.toNat_true]
            obtain ⟨z₅, f₅, m₅, d₅, r₅⟩ : ∃ y, ExecWithin w (ram[ Reg.argD ← Reg.argQ ] :
                Code .standard 32) z₄ y 1 ∧ y.mem = z₄.mem ∧ y.regs Reg.argD = z₄.regs Reg.argQ ∧
                ∀ i : Fin 32, i ≠ Reg.argD → y.regs i = z₄.regs i :=
              ⟨_, ExecWithin.copy, Data.set_mem .., by simp,
                fun i h₁ => by rw [Data.set_regs, Function.update_of_ne h₁]⟩
            refine ⟨z₅, (ExecWithin.branch_pos hc (f₂.seq (ExecWithin.branch_pos hc₂
              (f₃.seq (f₄.seq (ExecWithin.branch_pos hc₄ f₅)))))).mono (by omega),
              fun c hc' => ?_, ?_, fun i hi h₁ h₂ h₃ h₄ => ?_⟩
            · rw [m₅, m₄, m₃ c (by omega), m₂]
            · rw [d₅, r₄ Reg.argQ (by decide),
                r₃ Reg.argQ (by decide) (by decide) (by decide) (by decide),
                r₂ Reg.argQ (by decide), hj]
              simp [hpj, ha, hb', hFN]
            · rw [r₅ i h₁, r₄ i hi, r₃ i hi h₂ h₃ h₄, r₂ i hi]
          · have hc₄ : ¬ (Cond.eq dA dB).Holds z₄ := by
              rw [Cond.holds_eq, a₄, b₄]
              simp [hb']
            have f₅ := exec_keepCode (w := w) z₄
            refine ⟨z₄, (ExecWithin.branch_pos hc (f₂.seq (ExecWithin.branch_pos hc₂
              (f₃.seq (f₄.seq (ExecWithin.branch_neg hc₄ f₅)))))).mono (by omega),
              fun c hc' => ?_, ?_, fun i hi h₁ h₂ h₃ h₄ => ?_⟩
            · rw [m₄, m₃ c (by omega), m₂]
            · rw [r₄ Reg.argD (by decide),
                r₃ Reg.argD (by decide) (by decide) (by decide) (by decide),
                r₂ Reg.argD (by decide), hF]
              simp [hpj, hb']
            · rw [r₄ i hi, r₃ i hi h₂ h₃ h₄, r₂ i hi]
        · have hc₂ : ¬ (Cond.eq dA dB).Holds z₂ := by
            rw [Cond.holds_eq, a₂, b₂]
            simp [ha]
          have f₃ := exec_keepCode (w := w) z₂
          refine ⟨z₂, (ExecWithin.branch_pos hc (f₂.seq (ExecWithin.branch_neg hc₂ f₃))).mono
            (by omega), fun c _ => by rw [m₂], ?_, fun i hi _ _ _ _ => by rw [r₂ i hi]⟩
          rw [r₂ Reg.argD (by decide), hF]
          simp [hpj, ha]
      · have hc : ¬ (Cond.eq Reg.argD Reg.argN).Holds z := by
          rw [Cond.holds_eq, hF, kN]
          exact hFN
        have f₂ := exec_keepCode (w := w) z
        refine ⟨z, (ExecWithin.branch_neg hc f₂).mono (by omega), fun c _ => rfl, ?_,
          fun i _ _ _ _ _ => rfl⟩
        rw [hF]
        simp [hFN]
    -- the next `Q`
    obtain ⟨z₂, f₂, m₂, q₂, r₂⟩ : ∃ y, ExecWithin w
        (ram[ dB ← #1; Reg.argQ ← Reg.argQ + dB ] : Code .standard 32) z₁ y 2 ∧
        y.mem = z₁.mem ∧ y.regs Reg.argQ = j + 1 ∧
        ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.argQ → y.regs i = z₁.regs i := by
      have hq : z₁.regs Reg.argQ = j :=
        (r₁' Reg.argQ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hj
      have h1 : Fits w 1 := hfN.of_le (by omega)
      have hj1 : Fits w (j + 1) := hfN.of_le (by omega)
      refine WP.exists_execWithin ?_
      wram_exec [hq, h1, hj1]
      exact ⟨rfl, by wram_simp, fun i hi h₁ => by
        fin_cases i <;> first | exact absurd hi (by decide) | exact absurd rfl h₁ | wram_simp⟩
    refine ⟨z₂, (f₁.seq f₂).mono (by omega), ⟨?_, fun i hi h₁ h₂ h₃ h₄ h₅ => ?_,
      fun c hc => ?_⟩, q₂⟩
    · rw [r₂ Reg.argD (by decide) (by decide)]; exact D₁
    · rw [r₂ i hi h₁, r₁' i hi h₂ h₃ h₄ h₅, hr i hi h₁ h₂ h₃ h₄ h₅]
    · rw [m₂, m₁' c hc, hm c hc]
  obtain ⟨x₂, e₂, ⟨D₂, k₂, m₂⟩, -⟩ := ExecWithin.loop_count (index := Reg.argQ)
    (limit := Reg.argN) (body := udBody) Inv
    (fun z hz => (hz.2.1 _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hN) hbody (by rw [q₁]; omega)
    ⟨by rw [q₁, d₁]; rfl, fun i _ h₁ h₂ _ _ _ => r₁ i h₁ h₂, fun c _ => by rw [m₁]⟩
  have hI₂ : Stored ⟨b, N, E, n⟩ P x₂.mem := hIfr x₂ m₂
  have kN₂ : x₂.regs Reg.argN = N :=
    (k₂ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hN
  rcases hfind : (List.range N).find? p with _ | Q
  · -- no hit: the state is unchanged
    have hc : (Cond.eq Reg.argD Reg.argN).Holds x₂ := by
      rw [Cond.holds_eq, D₂, hfind, Option.getD_none, kN₂]
    have ey := exec_keepCode (w := w) x₂
    have hpd : pApplyStep N E P (.deleteUnitParam x e) = P := by
      subst hpdef
      simp only [pApplyStep, pUnitDelete, hfind]
    refine ⟨x₂, (e₁.seq (e₂.seq (ExecWithin.branch_pos hc ey))).mono ?_,
      by rw [hpd]; exact hI₂, fun i hi h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ => ?_,
      fun c hc => ?_⟩
    · rw [q₁, Nat.sub_zero]
      unfold pUnitDeleteTime
      omega
    · rw [k₂ i hi h₄ h₈ h₇ h₉ h₁₀]
    · rw [m₂ c (by omega)]
  · -- the hit `Q`: exchange and drop
    have hQN : Q < N := List.mem_range.1 (List.mem_of_find?_eq_some hfind)
    have hD : x₂.regs Reg.argD = Q := by rw [D₂, hfind, Option.getD_some]
    have hc : ¬ (Cond.eq Reg.argD Reg.argN).Holds x₂ := by
      rw [Cond.holds_eq, hD, kN₂]
      omega
    obtain ⟨x₃, e₃, m₃, q₃, r₃⟩ : ∃ y, ExecWithin w (ram[ Reg.argQ ← Reg.argD ] :
        Code .standard 32) x₂ y 1 ∧ y.mem = x₂.mem ∧ y.regs Reg.argQ = Q ∧
        ∀ i : Fin 32, i ≠ Reg.argQ → y.regs i = x₂.regs i :=
      ⟨_, ExecWithin.copy, Data.set_mem .., by simp [hD],
        fun i h₁ => by rw [Data.set_regs, Function.update_of_ne h₁]⟩
    have k₃ : ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.argQ → i ≠ Reg.argD → i ≠ Reg.argC →
        i ≠ Reg.tmp₁ → i ≠ Reg.tmp₂ → x₃.regs i = y₀.regs i := fun i hi h₁ h₂ h₃ h₄ h₅ =>
      (r₃ i h₁).trans (k₂ i hi h₁ h₂ h₃ h₄ h₅)
    obtain ⟨x₄, e₄, t₄, u₄, -, r₄, I₄, m₄⟩ := exec_findAffineRepCode x₃
      ((k₃ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hb)
      ((k₃ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hN)
      ((k₃ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hE)
      ((k₃ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hn)
      q₃ hQN hw (haddr.of_le (by dsimp only [Layout.top]; omega)) (by rw [m₃]; exact hI₂)
      hP.gateRows_length.le hP.eqnRows_length hP.phiRows_length.le hk hpar heq
    dsimp only [Layout.top] at m₄
    have k₄ : ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.argQ → i ≠ Reg.argD → i ≠ Reg.argC →
        i ≠ Reg.tmp₁ → i ≠ Reg.tmp₂ → x₄.regs i = y₀.regs i := fun i hi h₁ h₂ h₃ h₄ h₅ =>
      (r₄ i hi h₃ h₄ h₅).trans (k₃ i hi h₁ h₂ h₃ h₄ h₅)
    have hq₄ : x₄.regs Reg.argQ = Q :=
      (r₄ Reg.argQ (by decide) (by decide) (by decide) (by decide)).trans q₃
    obtain ⟨x₅, e₅, m₅, w₅, r₅⟩ := exec_swapWordCode (rep := pFindAffineRep N E Q P) x₄
      ((k₄ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx)
      hq₄ ((k₄ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hN)
      t₄ u₄ (pFindAffineRep_snd_lt N E Q P) hxN hQN hw
    have k₅ : ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.passWord → i ≠ Reg.argQ → i ≠ Reg.argD →
        i ≠ Reg.argC → i ≠ Reg.tmp₁ → i ≠ Reg.tmp₂ → x₅.regs i = y₀.regs i :=
      fun i hi h₀ h₁ h₂ h₃ h₄ h₅ => (r₅ i hi h₀).trans (k₄ i hi h₁ h₂ h₃ h₄ h₅)
    have hu := swapWord_lt (x := x) (pFindAffineRep_snd_lt N E Q P) hQN
    have haddrL : Fits w (b + 5 + 3 * N + E + n) := haddr.of_le (by omega)
    obtain ⟨x₆, e₆, I₆, r₆, m₆⟩ := exec_swapCode (L := ⟨b, N, E, n⟩) x₅
      ((k₅ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hb)
      ((k₅ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hN)
      ((k₅ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hE)
      ((k₅ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hn)
      ((k₅ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hx)
      ((r₅ Reg.argQ (by decide) (by decide)).trans hq₄) w₅ hxN hQN hu hw
      haddrL (by rw [m₅]; exact I₄) hP.gateRows_length hP.eqnRows_length
      hP.phiRows_length hpar hfaux hP.phiRow_lt
    dsimp only [Layout.phiAddr, Nat.add_zero] at e₆ m₆
    have hPs := hP.swap hxN hQN hu
    obtain ⟨x₇, e₇, m₇, b₇, r₇⟩ : ∃ y, ExecWithin w (ram[ Reg.argB ← Reg.passVar ] :
        Code .standard 32) x₆ y 1 ∧ y.mem = x₆.mem ∧ y.regs Reg.argB = x ∧
        ∀ i : Fin 32, i ≠ Reg.argB → y.regs i = x₆.regs i := by
      have hx₆ : x₆.regs Reg.passVar = x :=
        (r₆ _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          ((k₅ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)).trans hx)
      exact ⟨_, ExecWithin.copy, Data.set_mem .., by simp [hx₆],
        fun i h₁ => by rw [Data.set_regs, Function.update_of_ne h₁]⟩
    have k₇ : ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.passBase → i ≠ Reg.passLen →
        i ≠ Reg.passWord → i ≠ Reg.argQ → i ≠ Reg.argA → i ≠ Reg.argB → i ≠ Reg.argC →
        i ≠ Reg.argD → i ≠ Reg.tmp₁ → i ≠ Reg.tmp₂ → x₇.regs i = y₀.regs i :=
      fun i hi h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ =>
        (r₇ i h₆).trans ((r₆ i hi h₁ h₂ h₅ h₆).trans (k₅ i hi h₃ h₄ h₈ h₇ h₉ h₁₀))
    have haddrL : Fits w (b + 5 + 3 * N + E) := haddr.of_le (by omega)
    obtain ⟨y, ey, Iy, ry, my⟩ := exec_dropEqnCode (L := ⟨b, N, E, n⟩) x₇
      ((k₇ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans hb)
      ((k₇ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans hN)
      ((k₇ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans he)
      b₇ heE hPs.gateRows_length.le haddrL
      (Nat.pow_lt_pow_right (by decide) (by omega)) (Fits.mono hPs.aux_lt (by omega))
      (by rw [m₇]; exact I₆)
    dsimp only [Layout.phiAddr, Nat.add_zero] at my
    have hpd : pApplyStep N E P (.deleteUnitParam x e) =
        (P.swap x Q (swapWord N x Q (pFindAffineRep N E Q P))).dropEqn e x := by
      subst hpdef
      simp only [pApplyStep, pUnitDelete, hfind]
    refine ⟨y, (e₁.seq (e₂.seq (ExecWithin.branch_neg hc (e₃.seq (e₄.seq (e₅.seq (e₆.seq
      (e₇.seq ey)))))))).mono ?_, hpd ▸ Iy, fun i hi h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ => ?_,
      fun c hc => ?_⟩
    · rw [q₁, Nat.sub_zero]
      unfold pUnitDeleteTime
      omega
    · rw [ry i hi h₅ h₃, k₇ i hi h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀]
    · rw [my c (by omega), m₇, m₆ c (by omega) (by omega) (by omega), m₅, m₄ c (by omega), m₃,
        m₂ c (by omega)]

end Cslib.Algorithms.WordRAM.Refuter4n
