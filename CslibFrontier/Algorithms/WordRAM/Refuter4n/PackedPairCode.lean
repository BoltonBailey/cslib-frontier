/-
Copyright (c) 2026 Ryan Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan Anderson
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedStepCode
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.MemFrame

/-!
# Word-RAM code for pair creation and Cases 2 and 4 of the packed `4n - 9d` refuter

Standard-basis Word-RAM programs for the steps `.pairCreation G`, `.degeneratePair p` (Case 2) and
`.pairInSystem p` (Case 4) of the packed refuter (`pApplyStep`) on the memory image `Stored` of a
packed state with the bounds `CodeOK`, each with an execution theorem in the library's Word-RAM cost
model (`Cslib.WordRAM.ExecWithin`: every instruction is charged). The execution theorems are stated
for the image `Stored L P` at a layout `L`, with the addresses of `Layout`. This file continues
`PackedStepCode` (issue `#4322`, Milestone 4); it claims no running time for the refuter.

## Main definitions

* `Cslib.Algorithms.WordRAM.Refuter4n.pairCreationCode`, `pairCreationTime`: the step
  `.pairCreation G` (`pPairCreation`) on the image, a fixed `Code .standard 32`, and its
  instruction bound.
* `Cslib.Algorithms.WordRAM.Refuter4n.degeneratePairCode`, `degeneratePairTime`: Case 2, the step
  `.degeneratePair p` (`pDegeneratePair`) on the image, a fixed `Code .standard 32`, and its
  instruction bound.
* `Cslib.Algorithms.WordRAM.Refuter4n.pairInSystemCode`, `pairInSystemTime`: Case 4, the step
  `.pairInSystem p` (`pPairInSystem`) on the image, a fixed `Code .standard 32`, and its
  instruction bound.
* `Cslib.Algorithms.WordRAM.Refuter4n.Reg.d4`, `Reg.d5`, `Reg.d6`, `Reg.d7`, `Reg.d8`, `Reg.d9`:
  scratch registers `4` to `9` of the step programs.
* `Cslib.Algorithms.WordRAM.Refuter4n.gateRowLoadCode`, `pairCandSaveCode`, `pairCandArgsCode`,
  `pairCandSelCode`: parts of these programs that later step programs run again (loading a gate
  row, saving the candidate of the pair search, its fields, the selection of the bias bits), fixed
  `Code .standard 32`.
* `Cslib.Algorithms.WordRAM.Refuter4n.pairInSystemChanged`: the list of registers from `14` on
  against which the frame steps of `exec_pairInSystemCode` and of the later step files are proved.
* `Cslib.Algorithms.WordRAM.Refuter4n.pairLookupCode`: the pair search for `Reg.passVar` with its
  first candidate saved, then a given program on a hit and nothing otherwise;
  `degeneratePairCode` and `pairInSystemCode` are lookups.

## Main results

* `Cslib.Algorithms.WordRAM.Refuter4n.exec_pairCreationCode`: `pairCreationCode` turns the image of
  `P` at `L` into the image of `pApplyStep L.N L.E P (.pairCreation G)` within
  `pairCreationTime L.N L.E` instructions.
* `Cslib.Algorithms.WordRAM.Refuter4n.exec_degeneratePairCode`: `degeneratePairCode` turns the image
  of `P` at `L` into the image of `pApplyStep L.N L.E P (.degeneratePair p)` within
  `degeneratePairTime L.N L.E L.n k` instructions, `k` the number of pair records.
* `Cslib.Algorithms.WordRAM.Refuter4n.exec_pairInSystemCode`: `pairInSystemCode` turns the image of
  `P` at `L` into the image of `pApplyStep L.N L.E P (.pairInSystem p)` within
  `pairInSystemTime L.N L.E L.n k` instructions, writing the scratch window of the oracle.

Supporting lemmas, not results: `pairCand_partner` (the
partner of `p` in a candidate of the pair search, its bias and the bias of `p`, from the bits of the
candidate), `lt_of_child_inl`, `pFindReader_lt` (a reader is a name below `N`), and
`exec_gateRowLoadCode`, `exec_pairCandSaveCode`, `exec_pairCandArgsCode`, `exec_pairCandSelCode`,
`exec_pairLookupCode`, `exec_pairLookup_cases` (the shared parts with their instruction counts and
frames), their kept-register sets, `exec_restrictCode_of_codeOK`, `exec_childrenCode_of_codeOK`,
`exec_deleteConstraintCode_of_mem` and `fits_layout_of_pairAddr` (the `CodeOK` and address-fit
specializations), and
`layoutRegs_of_frame` (the four layout registers through a frame against `pairInSystemChanged`).

The dispatch on the step choice is not in this file.
-/

public section

namespace Cslib.Algorithms.WordRAM.Refuter4n

open Cslib.WordRAM
open Cslib.Circuits.Boolean.AffineDisperser4n
open Reg (dA dB dC)

variable {n : ℕ}

/-! ### Pair creation -/

namespace Reg

/-- Scratch register `4` of the step programs (in pair creation, bit `2` of the truth table). -/
abbrev d4 : Fin 32 := 4
/-- Scratch register `5` of the step programs (in pair creation, bit `3` of the truth table). -/
abbrev d5 : Fin 32 := 5
/-- Scratch register `6` of the step programs (in pair creation, bit `1` of the truth table). -/
abbrev d6 : Fin 32 := 6
/-- Scratch register `7` of the step programs (in pair creation, the first bias). -/
abbrev d7 : Fin 32 := 7
/-- Scratch register `8` of the step programs (in pair creation, the second bias). -/
abbrev d8 : Fin 32 := 8
/-- Scratch register `9` of the step programs (in pair creation, a word of the pair arguments). -/
abbrev d9 : Fin 32 := 9

end Reg

open Reg (d4 d5 d6 d7 d8 d9)

open Reg in
/-- The gate row `Reg.passVar`: truth table into `Reg.argD`, arguments into `Reg.tmp₁` and
`Reg.tmp₂`, and `2` into `dB`. -/
def gateRowLoadCode : Code .standard 32 := ram[
  dA ← #5; dA ← base + dA; dB ← passVar + passVar; dB ← dB + passVar; dA ← dA + dB;
  argD ← *dA; dB ← #1; dA ← dA + dB; tmp₁ ← *dA; dA ← dA + dB; tmp₂ ← *dA; dB ← #2 ]

open Reg in
/-- From the truth table `Reg.argD`, the argument codes `Reg.tmp₁`, `Reg.tmp₂` and the reader
`Reg.wT`: the biases `α`, `β`, the pair record into `Reg.pairFst`, `Reg.pairSnd`, the
constant literal into `Reg.argB`, `Reg.argC`, and the reader into `Reg.tmp₁`. -/
private def pcArgs : Code .standard 32 := ram[
  dA ← #1; dB ← #2; dC ← #3;
  d4 ← argD >>> dB; d4 ← d4 &&& dA; d5 ← argD >>> dC; d5 ← d5 &&& dA;
  d6 ← argD >>> dA; d6 ← d6 &&& dA;
  d7 ← d4 ^^^ d5; d7 ← d7 ^^^ dA; d8 ← d6 ^^^ d5; d8 ← d8 ^^^ dA;
  d9 ← d7 + d7; d9 ← d9 + d8; d9 ← argD >>> d9; argB ← d9 &&& dA;
  d9 ← tmp₁ - dB; d9 ← d9 + d9; pairFst ← d9 + d7;
  d9 ← tmp₂ - dB; d9 ← d9 + d9; pairSnd ← d9 + d8;
  argC ← #0; tmp₁ ← wT ]

open Reg in
/-- The pair, the deletion of the gate as its constant and of the reader as its literal. -/
private def pcFound : Code .standard 32 :=
  .seq pcArgs (.seq addPairCode (.seq deleteGateCode
    (.seq (ram[ passVar ← tmp₁ ]) (.seq rowLitCode deleteGateCode))))

open Reg in
/-- The reader of the gate `Reg.passVar`, then `pcFound` if there is one. -/
private def pcRead : Code .standard 32 :=
  .seq (.op (.copy Reg.argB Reg.passVar)) (.seq readerCode
    (.branch (.eq wT argN) keepCode pcFound))

open Reg in
/-- The step `.pairCreation G` for the gate `Reg.passVar` (`exec_pairCreationCode`): unless an
argument of `G` is a constant or no other gate reads `G` (`readerCode`), add the pair record of
its arguments (`addPairCode`), delete `G` as its constant (`deleteGateCode`) and delete the reader
as its literal (`rowLitCode`, `deleteGateCode`). -/
def pairCreationCode : Code .standard 32 :=
  .seq gateRowLoadCode (.branch (.lt tmp₁ dB) keepCode (.branch (.lt tmp₂ dB) keepCode pcRead))

/-- The time bound of `pairCreationCode` in the library's Word-RAM cost model. -/
@[expose, local wram_arith] def pairCreationTime (N E : ℕ) : ℕ := 102 * N + 28 * E + 220

attribute [local wram_arith] Layout.eqnAddr Layout.phiAddr Layout.pairAddr Layout.top
  deleteConstraintTime pDeleteEqnTime

private theorem exec_pcArgs {w N t l r K : ℕ} (z : Data 32) (ht : z.regs Reg.argD = t)
    (hl : z.regs Reg.tmp₁ = l) (hr : z.regs Reg.tmp₂ = r) (hK : z.regs Reg.wT = K)
    (ht16 : t < 16) (hl2 : 2 ≤ l) (hr2 : 2 ≤ r) (hlN : l < N + 2) (hrN : r < N + 2)
    (h4 : 4 ≤ w) (hw : N + 2 ≤ w) :
    ∃ z', ExecWithin w pcArgs z z' 25 ∧ z'.mem = z.mem ∧
      z'.regs Reg.argB = (t.testBit (idx (decide (t.testBit 2 = t.testBit 3))
        (decide (t.testBit 1 = t.testBit 3)))).toNat ∧
      z'.regs Reg.argC = 0 ∧
      z'.regs Reg.pairFst = 2 * (l - 2) + (decide (t.testBit 2 = t.testBit 3)).toNat ∧
      z'.regs Reg.pairSnd = 2 * (r - 2) + (decide (t.testBit 1 = t.testBit 3)).toNat ∧
      z'.regs Reg.tmp₁ = K ∧
      ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.argB → i ≠ Reg.argC → i ≠ Reg.pairFst →
        i ≠ Reg.pairSnd → i ≠ Reg.tmp₁ → z'.regs i = z.regs i := by
  set α := decide (t.testBit 2 = t.testBit 3); set β := decide (t.testBit 1 = t.testBit 3)
  have h15 : Fits w 15 := Fits.mono (by decide : 15 < 2 ^ 4) h4
  have hN2w : Fits w (2 * N + 3) :=
    Fits.mono ((by omega : 2 * N + 3 < 2 * N + 4).trans_le (two_mul_add_four_le N)) hw
  have hbt (k : ℕ) : Fits w (t.testBit k).toNat := h15.of_le ((Bool.toNat_le _).trans (by decide))
  have hb1 := hbt 1; have hb2 := hbt 2; have hb3 := hbt 3
  have hx₂ : Fits w ((t.testBit 1).toNat ^^^ (t.testBit 3).toNat) := Nat.xor_lt_two_pow hb1 hb3
  have hbi := hbt (α.toNat + α.toNat + β.toNat)
  rw [show idx α β = α.toNat + α.toNat + β.toNat by unfold idx; omega]
  wram_exec * [pcArgs, ht, hl, hr, hK, Bool.toNat_xor_toNat_xor_one, hl2, hr2,
    Nat.shiftRight_and_one]
  exact ⟨rfl, by wram_simp [α, β], by wram_simp, by wram_simp [α]; omega,
    by wram_simp [β]; omega, by wram_simp,
    fun i hi h₁ h₂ h₃ h₄ h₅ => by have := not_mem_lowRegs hi; wram_simp⟩

/-- On the image of `P` at the layout `L`, with the base `L.base` in `Reg.base`, with `L.N` gate
rows, for a gate `G < L.N` in `Reg.passVar` whose row `r` is within range (`RowLt L.N r`), at a
width `w ≥ 4`, `w ≥ L.N + 2` that holds the address `L.eqnAddr 0`, `gateRowLoadCode` leaves `r.tt`,
`r.left` and `r.right` in `Reg.argD`, `Reg.tmp₁` and `Reg.tmp₂`, and `2` in `dB`, within `12`
instructions, changing no memory and no other register from `14` on. -/
theorem exec_gateRowLoadCode {w G : ℕ} {L : Layout} {P : PackedState} {r : GateRow} (x : Data 32)
    (hb : x.regs Reg.base = L.base) (hv : x.regs Reg.passVar = G) (hGN : G < L.N) (h4 : 4 ≤ w)
    (hw : L.N + 2 ≤ w) (haddr : Fits w (L.eqnAddr 0)) (hI : Stored L P x.mem)
    (hgl : P.gateRows.length = L.N) (hr : P.gateRows.getD G ⟨0, 0, 0⟩ = r) (hrow : RowLt L.N r) :
    ∃ y, ExecWithin w gateRowLoadCode x y 12 ∧ y.mem = x.mem ∧
      y.regs Reg.argD = r.tt ∧ y.regs Reg.tmp₁ = r.left ∧ y.regs Reg.tmp₂ = r.right ∧
      y.regs dB = 2 ∧
      ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.argD → i ≠ Reg.tmp₁ → i ≠ Reg.tmp₂ →
        y.regs i = x.regs i := by
  obtain ⟨b, N, E, n⟩ := L
  dsimp only [Layout.eqnAddr, Nat.add_zero] at *
  obtain ⟨ht, hl, hrr⟩ := hr ▸ (hI.gateRow (by omega)).words
  dsimp only [Layout.rowAddr, Nat.add_zero] at ht hl hrr
  obtain ⟨rt, rl, rr⟩ := hrow
  have h15 : Fits w 15 := Fits.mono (by decide : 15 < 2 ^ 4) h4
  have hN2 : Fits w (N + 2) := Fits.mono Nat.lt_two_pow_self hw
  wram_exec * [gateRowLoadCode, hb, hv, ht, hl, hrr]
  exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    fun i hi h₁ h₂ h₃ => by have := not_mem_lowRegs hi; wram_simp⟩

/-- A reader of a gate is a name below `N`. -/
theorem pFindReader_lt {N G K : ℕ} {P : PackedState} (h : pFindReader N G P = some K) : K < N := by
  unfold pFindReader at h
  exact List.mem_range.1 (List.mem_of_find?_eq_some h)

/-- **The step `.pairCreation G` on the memory image.** With the base address `L.base`, the name
bound `L.N`, the numbers `L.E` and `L.n` of equation words and parameter rows and a gate name
`G < L.N` in `Reg.base`, `Reg.argN`, `Reg.numE`, `Reg.numIn` and `Reg.passVar`, for the image of `P`
at the layout `L` with `CodeOK L.N L.E L.n P`, `pairCreationCode` turns the image of `P` into the
image of `pApplyStep L.N L.E P (.pairCreation G)` within `pairCreationTime L.N L.E` instructions, at
every width `w ≥ max 4 (L.N + 2)` at which `L.pairAddr k 1` fits, `k` the number of pair
records. It changes no register from `14` on except `Reg.passBase`, `Reg.passLen`, `Reg.passVar`,
`Reg.passWord`, `Reg.pairFst`, `Reg.pairSnd`, `Reg.argA`, `Reg.argB`, `Reg.argC`, `Reg.argD`,
`Reg.tmp₁` and `Reg.tmp₂`, and no cell below `L.base` or after `L.pairAddr k 1`. -/
theorem exec_pairCreationCode {w G : ℕ} {L : Layout} {P : PackedState} (x : Data 32)
    (hb : x.regs Reg.base = L.base) (hN : x.regs Reg.argN = L.N) (hE : x.regs Reg.numE = L.E)
    (hn : x.regs Reg.numIn = L.n) (hv : x.regs Reg.passVar = G) (hGN : G < L.N) (h4 : 4 ≤ w)
    (hw : L.N + 2 ≤ w) (haddr : Fits w (L.pairAddr P.pairs.length 1))
    (hI : Stored L P x.mem) (hP : CodeOK L.N L.E L.n P) :
    ∃ y, ExecWithin w pairCreationCode x y (pairCreationTime L.N L.E) ∧
      Stored L (pApplyStep L.N L.E P (.pairCreation G)) y.mem ∧
      (∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.passBase → i ≠ Reg.passLen → i ≠ Reg.passVar →
        i ≠ Reg.passWord → i ≠ Reg.pairFst → i ≠ Reg.pairSnd → i ≠ Reg.argA → i ≠ Reg.argB →
        i ≠ Reg.argC → i ≠ Reg.argD → i ≠ Reg.tmp₁ → i ≠ Reg.tmp₂ → y.regs i = x.regs i) ∧
      ∀ c, (c < L.base ∨ L.pairAddr P.pairs.length 1 < c) → y.mem c = x.mem c := by
  obtain ⟨b, N, E, n⟩ := L
  set r := P.gateRows.getD G ⟨0, 0, 0⟩ with hr
  have hrow : RowLt N r := hP.rowLt_getD G; have ⟨rt, rl, rr⟩ := hrow
  have haddrE : Fits w (Layout.eqnAddr ⟨b, N, E, n⟩ 0) := haddr.of_le (by wram_omega)
  refine WP.exists_execWithin ?_; unfold pairCreationCode
  wram_call (exec_gateRowLoadCode (L := ⟨b, N, E, n⟩) (r := r) x hb hv hGN h4 hw haddrE hI
      hP.gateRows_length rfl hrow)
    with x₁ ⟨m₁, t₁, l₁, r₁, d₁, k₁⟩
  by_cases hlr : 2 ≤ r.left ∧ 2 ≤ r.right
  swap
  · by_cases hl2 : r.left < 2 <;>
      [wram_exec * [hl2]; wram_exec * [hl2, show r.right < 2 by omega]]
    all_goals
      wram_call (exec_keepCode (w := w) x₁)
      exact ⟨by wram_omega, by
        simp only [pApplyStep, pPairCreation, ← hr, hlr, ↓reduceIte, m₁]; exact hI,
        by regs_frame, by mem_frame⟩
  obtain ⟨hl2, hr2⟩ := hlr
  wram_exec * [pcRead, show ¬ r.left < 2 by omega, show ¬ r.right < 2 by omega]
  wram_call (exec_readerCode (b := b) (N := N) (E := E) (n := n) (P := P))
      [hI, hP.gateRows_length, Fits.mono hP.gates_lt (by omega : N ≤ w)]
    with x₃ ⟨m₃, s₃, r₃⟩
  rcases hK : pFindReader N G P with _ | K
  · wram_exec * [hK, Option.getD_none]; wram_call (exec_keepCode (w := w) x₃)
    exact ⟨by wram_omega, by
      simp only [pApplyStep, pPairCreation, ← hr, hl2, hr2, and_self, ↓reduceIte, hK,
        m₃, Data.set_mem, m₁]; exact hI, by regs_frame, by mem_frame⟩
  · have hKN : K < N := pFindReader_lt hK
    wram_exec * [pcFound, hK, Option.getD_some, show K ≠ N by omega]
    wram_call (exec_pcArgs (N := N) (K := K)) [hK, Option.getD_some]
      with x₄ ⟨m₄, B₄, C₄, F₄, S₄, T₄, r₄⟩
    set α := decide (r.tt.testBit (idx true false) = r.tt.testBit (idx true true))
    set β := decide (r.tt.testBit (idx false true) = r.tt.testBit (idx true true))
    let c := (2 * (r.left - 2) + α.toNat, 2 * (r.right - 2) + β.toNat)
    have := Bool.toNat_le α; have := Bool.toNat_le β
    have hP₅ := hP.addPair (c := c) ⟨by dsimp [c]; omega, by dsimp [c]; omega⟩
    have hbit : (r.tt.testBit (idx α β)).toNat < N + 2 := (Bool.toNat_le _).trans_lt (by omega)
    wram_call (exec_addPairCode (L := ⟨b, N, E, n⟩) (c := c))
        [haddr, hI, hP.gateRows_length, hP.eqnRows_length, hP.phiRows_length]
      with x₅ ⟨I₅, r₅, f₅⟩
    have haddrL : Fits w (Layout.phiAddr ⟨b, N, E, n⟩ 0) := haddr.of_le (by wram_omega)
    wram_call (exec_deleteGateCode_of_codeOK (L := ⟨b, N, E, n⟩)
        (la := (r.tt.testBit (idx α β)).toNat) (ln := 0)) [haddrL, I₅, hP₅]
      with x₆ ⟨I₆, r₆, f₆⟩
    have hP₆ := hP₅.deleteGate hGN hbit (by omega : 0 ≤ 1)
    obtain ⟨hl₁, hl₂⟩ := rowLit_lt (hP₆.rowLt_getD K)
    wram_exec *
    wram_call (exec_rowLitCode (b := b) (N := N) (E := E) (n := n) (J := K) (P := _))
        [haddrE, I₆, hP₆.gateRows_length, hP₆.rowLt_getD K]
      with x₈ ⟨m₈, b₈, c₈, r₈⟩
    wram_call (exec_deleteGateCode_of_codeOK (L := ⟨b, N, E, n⟩) (J := K))
        [haddrL, I₆, hP₆, hl₁, hl₂]
      with y ⟨Iy, ry, my⟩
    exact ⟨by wram_omega, by
      simp only [pApplyStep, pPairCreation, ← hr, hl2, hr2, and_self, ↓reduceIte, hK]; exact Iy,
      by regs_frame, by mem_frame⟩

/-! ### Case 2 -/

/-- The partner of `p` in the candidate `q` of the pair search is `q / 8`; its bias and the bias
of `p` are bits `0` and `1` of `q`, exchanged when `p` is the second member (bit `2` of `q` set and
`q / 8 ≠ p`). -/
theorem pairCand_partner (p q : ℕ) :
    (pairCand p q).partner p = q / 8 ∧
      (pairCand p q).partnerBias p =
        (if q.testBit 2 && q / 8 != p then q.testBit 1 else q.testBit 0) ∧
      (pairCand p q).bias p =
        (if q.testBit 2 && q / 8 != p then q.testBit 0 else q.testBit 1) := by
  unfold pairCand pairCandidate ZeroPair.partner ZeroPair.partnerBias ZeroPair.bias
  rcases Nat.mod_two_eq_zero_or_one (q / 4) with h4 | h4 <;>
    by_cases h8 : q / 8 = p <;> simp [Nat.testBit_eq_decide_div_mod_eq, h4, h8]

/-- A gate child of a name is below `N`. -/
theorem lt_of_child_inl {N E p J : ℕ} {P : PackedState}
    (hc : (.inl J : ℕ ⊕ ℕ) ∈ pGetChildren N E p P) : J < N := by
  have h := childOfCode_childCode hc
  by_contra hJN
  simp [childOfCode, childCode, hJN] at h

/-- `exec_restrictCode` with the bounds of the packed state from `CodeOK L.N L.E L.n P`. -/
theorem exec_restrictCode_of_codeOK {w x la ln : ℕ} {L : Layout} {P : PackedState} (y₀ : Data 32)
    (hb : y₀.regs Reg.base = L.base) (hN : y₀.regs Reg.argN = L.N) (hE : y₀.regs Reg.numE = L.E)
    (hn : y₀.regs Reg.numIn = L.n) (hx : y₀.regs Reg.passVar = x) (hla : y₀.regs Reg.argB = la)
    (hln : y₀.regs Reg.argC = ln) (hxN : x < L.N) (haN : la < L.N + 2) (hln1 : ln ≤ 1)
    (h4 : 4 ≤ w) (hw : L.N + 2 ≤ w) (haddr : Fits w (L.pairAddr P.pairs.length 0))
    (hI : Stored L P y₀.mem) (hP : CodeOK L.N L.E L.n P) :
    ∃ y, ExecWithin w restrictCode y₀ y
        (37 * L.N + 14 * L.E + 14 * L.n + 20 * P.pairs.length + 93) ∧
      Stored L (P.restrictAvoid L.N x la ln) y.mem ∧
      Set.EqOn y.regs y₀.regs (keptRegs restrictChanged) ∧
      ∀ c, (c < L.base ∨ L.pairAddr P.pairs.length 0 ≤ c) → y.mem c = y₀.mem c :=
  exec_restrictCode y₀ hb hN hE hn hx hla hln hxN haN hln1 h4 hw haddr hI hP.gateRows_length
    hP.eqnRows_length hP.phiRows_length (hP.fits_tt h4) hP.eqnRow_lt (hP.fits_out hw)
    (Fits.mono hP.params_lt (by omega)) hP.phiRow_lt (hP.fits_pairs hw)

/-- `exec_childrenCode` with the bounds of the packed state from `CodeOK L.N L.E L.n P`. -/
theorem exec_childrenCode_of_codeOK {w p : ℕ} {L : Layout} {P : PackedState} (x : Data 32)
    (hb : x.regs Reg.base = L.base) (hN : x.regs Reg.argN = L.N) (hE : x.regs Reg.numE = L.E)
    (hp : x.regs Reg.argB = p) (hpN : p < L.N) (hw : L.N + 2 ≤ w)
    (haddr : Fits w (L.phiAddr 0 + 1)) (hI : Stored L P x.mem) (hP : CodeOK L.N L.E L.n P) :
    ∃ y, ExecWithin w childrenCode x y ((L.N + L.E) * 61 + 21) ∧ y.mem = x.mem ∧
      y.regs Reg.argC = (((pGetChildren L.N L.E p P).map (childCode L.N)).head?).getD (L.N + L.E) ∧
      y.regs Reg.wT =
        (((pGetChildren L.N L.E p P).map (childCode L.N)).tail.head?).getD (L.N + L.E) ∧
      ∀ i ∈ keptRegs childrenChanged, y.regs i = x.regs i :=
  exec_childrenCode x hb hN hE hp hpN hw
    (by dsimp only [Layout.phiAddr, Nat.add_zero] at haddr; exact haddr)
    hI hP.gateRows_length hP.eqnRows_length (Fits.mono hP.gates_lt (by omega)) (hP.fits_eqn hw)

/-- `exec_deleteConstraintCode` specialized to a child `c ∈ pGetChildren L.N L.E p₀ P₀`, decoding
`childOfCode L.N (childCode L.N c)` back to `c` and preserving `CodeOK`. -/
theorem exec_deleteConstraintCode_of_mem {w p₀ : ℕ} {L : Layout} {P P₀ : PackedState}
    {c : ℕ ⊕ ℕ} (x : Data 32) (hb : x.regs Reg.base = L.base) (hN : x.regs Reg.argN = L.N)
    (hE : x.regs Reg.numE = L.E) (hc : x.regs Reg.tmp₁ = childCode L.N c)
    (hm : c ∈ pGetChildren L.N L.E p₀ P₀) (h4 : 4 ≤ w) (hw : L.N + 2 ≤ w)
    (haddr : Fits w (L.phiAddr 0)) (hI : Stored L P x.mem) (hP : CodeOK L.N L.E L.n P) :
    ∃ y, ExecWithin w deleteConstraintCode x y (deleteConstraintTime L.N L.E) ∧
      Stored L (pDeleteConstraint L.N P c) y.mem ∧
      CodeOK L.N L.E L.n (pDeleteConstraint L.N P c) ∧
      (∀ i ∈ keptRegs deleteConstraintChanged, y.regs i = x.regs i) ∧
      ∀ a, (a < L.base ∨ L.phiAddr 0 ≤ a) → y.mem a = x.mem a := by
  obtain ⟨y, ey, Iy, ry, my⟩ := exec_deleteConstraintCode x hb hN hE hc (childCode_lt hm) h4 hw
    haddr hI hP
  rw [childOfCode_childCode hm] at Iy
  exact ⟨y, ey, Iy, hP.pDeleteConstraint (fun J hJ => lt_of_child_inl (hJ ▸ hm)), ry, my⟩

/-- From `Fits w (L.pairAddr k 1)`, the earlier layout addresses and `L.N + L.E` also fit. -/
theorem fits_layout_of_pairAddr {w k : ℕ} {L : Layout} (h : Fits w (L.pairAddr k 1)) :
    Fits w (L.eqnAddr 0) ∧ Fits w (L.phiAddr 0) ∧ Fits w (L.phiAddr 0 + 1) ∧
      Fits w (L.pairAddr k 0) ∧ Fits w (L.N + L.E) := by
  dsimp only [Layout.eqnAddr, Layout.phiAddr, Layout.pairAddr] at h ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> fits

open Reg in
/-- The first candidate `Reg.wT` of the pair search into `Reg.tmp₂`, `8 N` into `dA`. -/
def pairCandSaveCode : Code .standard 32 := ram[ tmp₂ ← wT; dB ← #3; dA ← argN <<< dB ]

/-- `pairCandSaveCode`: the candidate `Reg.wT` of the pair search into `Reg.tmp₂`, `8 N` into
`dA`. -/
theorem exec_pairCandSaveCode {w N Q : ℕ} (z : Data 32) (hs : z.regs Reg.wT = Q)
    (hN : z.regs Reg.argN = N) (h4 : 4 ≤ w) (h8 : Fits w (8 * N + 1)) :
    ∃ y, ExecWithin w pairCandSaveCode z y 3 ∧ y.mem = z.mem ∧ y.regs Reg.tmp₂ = Q ∧
      y.regs dA = 8 * N ∧ ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.tmp₂ → y.regs i = z.regs i := by
  have hsl : N <<< 3 = 8 * N := by
    rw [Nat.shiftLeft_eq]
    omega
  have h3 : Fits w 3 := Fits.mono (by decide : 3 < 2 ^ 4) h4
  wram_exec * [pairCandSaveCode, hs, hN, hsl]
  exact ⟨rfl, by wram_simp, by wram_simp, fun i hi h₁ => by
    have := not_mem_lowRegs hi
    wram_simp⟩

open Reg in
/-- The pair lookup for the parameter `Reg.passVar`: the pair search (`pairSearchCode`, with the
parameter in `Reg.argB`), the first candidate saved (`pairCandSaveCode`), then `found` when the
candidate is below `8 N` and nothing otherwise (`keepCode`). -/
def pairLookupCode (found : Code .standard 32) : Code .standard 32 :=
  .seq (.op (.copy Reg.argB Reg.passVar)) (.seq pairSearchCode (.seq pairCandSaveCode
    (.branch (.lt tmp₂ dA) found keepCode)))

/-- Register exceptions in the frame for `exec_pairLookupCode`. -/
abbrev pairLookupChanged : List (Fin 32) :=
  [Reg.argA, Reg.argB, Reg.argD, Reg.passBase, Reg.passLen,
    Reg.pairFst, Reg.pairSnd, Reg.tmp₂]

/-- **The pair lookup.** With the base address `b`, the name bound `N`, the numbers `E` and `n` of
equation words and parameter rows and a parameter `p < N` in `Reg.base`, `Reg.argN`, `Reg.numE`,
`Reg.numIn` and `Reg.passVar`, for the image of `P` at `b` with `k` pair records and a word-sized
parameter mask, at every width `w ≥ 4` at which `8 N + 1` and `b + 5 + 3 N + E + n + 2 k + 1` fit,
the lookup reaches a state `y` with the memory of `x`, `p` in `Reg.argB`, the first candidate
`Q ≤ 8 N` of `pFindPair_eq_getD` in `Reg.tmp₂` (so `pFindPair N p P` is `some (pairCand p Q)` for
`Q < 8 N` and `none` otherwise) and `8 N` in `dA`, changing no register from `14` on except
`Reg.argA`, `Reg.argB`, `Reg.argD`, `Reg.passBase`, `Reg.passLen`, `Reg.pairFst`, `Reg.pairSnd` and
`Reg.tmp₂`. When `Q = 8 N` (no pair), `pairLookupCode found` ends in `y` within
`8 N (12 k + 32) + 46` instructions. When `Q < 8 N`, the partner `Q / 8` is below `N`, `y` holds
the record `pairCode (pairCand p Q)` in `Reg.pairFst` and `Reg.pairSnd`, and every run of `found`
from `y` within `T` instructions is a run of `pairLookupCode found` within
`8 N (12 k + 32) + 44 + T`. -/
theorem exec_pairLookupCode {w b N E n p k : ℕ} {P : PackedState} (found : Code .standard 32)
    (x : Data 32) (hb : x.regs Reg.base = b) (hN : x.regs Reg.argN = N) (hE : x.regs Reg.numE = E)
    (hn : x.regs Reg.numIn = n) (hv : x.regs Reg.passVar = p) (hpN : p < N)
    (hk : P.pairs.length = k) (h4 : 4 ≤ w) (h8 : Fits w (8 * N + 1))
    (haddr : Fits w (b + 5 + 3 * N + E + n + 2 * k + 1)) (hI : Stored ⟨b, N, E, n⟩ P x.mem)
    (hpar : Fits w P.params) :
    ∃ y Q, ((List.range (8 * N)).find? fun q => P.params.testBit (q / 8) &&
        decide (pairCode (pairCand p q) ∈ P.pairs)).getD (8 * N) = Q ∧ Q ≤ 8 * N ∧
      pFindPair N p P = (if Q < 8 * N then some (pairCand p Q) else none) ∧ y.mem = x.mem ∧
      y.regs Reg.argB = p ∧ y.regs Reg.tmp₂ = Q ∧ y.regs dA = 8 * N ∧
      Set.EqOn y.regs x.regs (keptRegs pairLookupChanged) ∧
      (¬ Q < 8 * N → ExecWithin w (pairLookupCode found) x y (8 * N * (12 * k + 32) + 46)) ∧
      (Q < 8 * N → Q / 8 < N ∧ y.regs Reg.pairFst = (pairCode (pairCand p Q)).1 ∧
        y.regs Reg.pairSnd = (pairCode (pairCand p Q)).2 ∧
        ∀ {z : Data 32} {T : ℕ}, ExecWithin w found y z T →
          ExecWithin w (pairLookupCode found) x z (8 * N * (12 * k + 32) + 44 + T)) := by
  obtain ⟨x₁, e₁, m₁, b₁, r₁⟩ := exec_copyReg (w := w) Reg.argB Reg.passVar x hv
  obtain ⟨x₂, e₂, m₂, s₂, f₂, r₂⟩ := exec_pairSearchCode x₁ (by regs_frame) (by regs_frame)
    (by regs_frame) (by regs_frame) b₁ hpN hk h4 h8 haddr (m₁ ▸ hI) hpar
  set Q := ((List.range (8 * N)).find? fun q => P.params.testBit (q / 8) &&
    decide (pairCode (pairCand p q) ∈ P.pairs)).getD (8 * N)
  obtain ⟨x₃, e₃, m₃, q₃, a₃, r₃⟩ := exec_pairCandSaveCode x₂ s₂ (by regs_frame) h4 h8
  refine ⟨x₃, Q, rfl, List.find?_range_getD_le (8 * N) _, pFindPair_eq_getD N p P,
    by rw [m₃, m₂, m₁], by regs_frame, q₃, a₃, fun {i} hm => ?_, fun hQ8 => ?_, fun hQ8 => ?_⟩
  · rcases (show 14 ≤ i.val ∧ i ∉ pairLookupChanged from hm) with ⟨hi, hmem⟩
    simp only [pairLookupChanged, List.mem_cons, List.not_mem_nil, or_false, not_or] at hmem
    rcases hmem with ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩
    rw [r₃ i hi h₈, r₂ i hi h₁ h₃ h₄ h₅ h₆ h₇, r₁ i h₂]
  · exact (e₁.seq (e₂.seq (e₃.seq (ExecWithin.branch_neg
      (by rw [Cond.holds_lt, q₃, a₃]; exact hQ8) (exec_keepCode x₃))))).mono (by omega)
  · obtain ⟨hf, hs⟩ := f₂ (by rw [s₂]; exact hQ8)
    rw [s₂] at hf hs
    exact ⟨by omega, by regs_frame, by regs_frame, fun h =>
      (e₁.seq (e₂.seq (e₃.seq (ExecWithin.branch_pos
        (by rw [Cond.holds_lt, q₃, a₃]; exact hQ8) h)))).mono (by omega)⟩

/-- Case-splitting form of `exec_pairLookupCode` on a `CodeOK` state: splits on whether a pair for
`p` is found (`pFindPair L.N p P = none` vs `some (pairCand p Q)` with `Q < 8 * L.N`). -/
theorem exec_pairLookup_cases {w p T : ℕ} {L : Layout} {P : PackedState}
    {found : Code .standard 32} {x : Data 32} {Qpost : Data 32 → Prop}
    (hb : x.regs Reg.base = L.base) (hN : x.regs Reg.argN = L.N) (hE : x.regs Reg.numE = L.E)
    (hn : x.regs Reg.numIn = L.n) (hv : x.regs Reg.passVar = p) (hpN : p < L.N) (h4 : 4 ≤ w)
    (hw : L.N + 2 ≤ w) (h8 : Fits w (8 * L.N + 1)) (haddr : Fits w (L.pairAddr P.pairs.length 1))
    (hI : Stored L P x.mem) (hP : CodeOK L.N L.E L.n P)
    (hnone : ∀ y, pFindPair L.N p P = none → y.mem = x.mem →
      (∀ i ∈ keptRegs pairLookupChanged, y.regs i = x.regs i) →
      8 * L.N * (12 * P.pairs.length + 32) + 46 ≤ T ∧ Qpost y)
    (hsome : ∀ y Q, Q < 8 * L.N → Q / 8 < L.N →
      pFindPair L.N p P = some (pairCand p Q) → y.mem = x.mem →
      y.regs Reg.argB = p → y.regs Reg.tmp₂ = Q →
      y.regs Reg.pairFst = (pairCode (pairCand p Q)).1 →
      y.regs Reg.pairSnd = (pairCode (pairCand p Q)).2 →
      (∀ i ∈ keptRegs pairLookupChanged, y.regs i = x.regs i) →
      ∃ z t, ExecWithin w found y z t ∧
        8 * L.N * (12 * P.pairs.length + 32) + 44 + t ≤ T ∧ Qpost z) :
    ∃ y, ExecWithin w (pairLookupCode found) x y T ∧ Qpost y := by
  obtain ⟨y, Q, -, -, hpfQ, my, by_, qy, -, ry, hno, hso⟩ :=
    exec_pairLookupCode found x hb hN hE hn hv hpN rfl h4 h8 haddr hI
      (Fits.mono hP.params_lt (by omega))
  by_cases hQ8 : Q < 8 * L.N
  · obtain ⟨hQN, pf, ps, hfound⟩ := hso hQ8
    obtain ⟨z, t, ez, ht, hz⟩ :=
      hsome y Q hQ8 hQN (by rw [hpfQ, ite_eq_left hQ8]) my by_ qy pf ps ry
    exact ⟨z, (hfound ez).mono ht, hz⟩
  · obtain ⟨ht, hy⟩ := hnone y (by rw [hpfQ, ite_eq_right hQ8]) my ry
    exact ⟨y, (hno hQ8).mono ht, hy⟩

open Reg in
/-- From the candidate `q = Reg.tmp₂` and the child codes `Reg.argC`, `Reg.wT`: `q / 8` into
`d4` and `Reg.pairFst`, bits `0`, `1`, `2` of `q` into `Reg.argD`, `Reg.argA`, `d7`, `0` into `d8`,
the child codes into `Reg.tmp₁`, `Reg.pairSnd`, and `N + E` into `dC`. -/
def pairCandArgsCode : Code .standard 32 := ram[
  dA ← #1; dB ← #3; d4 ← tmp₂ >>> dB; pairFst ← d4; argD ← tmp₂ &&& dA; d6 ← tmp₂ >>> dA;
  argA ← d6 &&& dA; dB ← #2; d7 ← tmp₂ >>> dB; d7 ← d7 &&& dA; d8 ← #0; tmp₁ ← argC;
  pairSnd ← wT; dC ← argN + numE ]

open Reg in
/-- Exchange `Reg.argD` and `Reg.argA`. -/
private def dpSwapBits : Code .standard 32 := ram[ dB ← argD; argD ← argA; argA ← dB ]

open Reg in
/-- When `p = Reg.passVar` is the second member of the candidate (bit `2` set, `q / 8 ≠ p`),
exchange the two bias bits: then `Reg.argD` holds the bias of the partner, `Reg.argA` that of
`p`. -/
def pairCandSelCode : Code .standard 32 :=
  .branch (.eq d7 d8) keepCode (.branch (.eq d4 passVar) keepCode dpSwapBits)

open Reg in
/-- No child: fix the partner `Reg.pairFst` to its bias `Reg.argD`. -/
private def dpNone : Code .standard 32 :=
  .seq (ram[ passVar ← pairFst; argB ← argD; argC ← #0 ]) restrictCode

open Reg in
/-- Two children: fix `p` to its bias `Reg.argA`, then delete the children `Reg.tmp₁` and
`Reg.pairSnd`. -/
private def dpTwo : Code .standard 32 :=
  .seq (ram[ argB ← argA; argC ← #0 ]) (.seq restrictCode (.seq deleteConstraintCode
    (.seq (ram[ tmp₁ ← pairSnd ]) deleteConstraintCode)))

open Reg in
/-- A pair was found: the children of `p`, the biases, and the case on the number of children. -/
private def dpFound : Code .standard 32 :=
  .seq childrenCode (.seq pairCandArgsCode (.seq pairCandSelCode
    (.branch (.eq argC dC) dpNone (.branch (.eq wT dC) keepCode dpTwo))))

open Reg in
/-- The step `.degeneratePair p` for the parameter `Reg.passVar` (`exec_degeneratePairCode`): the
pair of `p` (`pairSearchCode`), its first two children (`childrenCode`); with no child, fix the
partner to its bias (`restrictCode`); with at least two, fix `p` to its bias and delete both
children (`deleteConstraintCode`). -/
def degeneratePairCode : Code .standard 32 := pairLookupCode dpFound

/-- The time bound of `degeneratePairCode` in the library's Word-RAM cost model, for `k` pair
records. -/
@[expose, local wram_arith] def degeneratePairTime (N E n k : ℕ) : ℕ :=
  8 * N * (12 * k + 32) + (N + E) * 61 + 167 * N + 42 * E + 14 * n + 20 * k + 420

/-- Register exceptions in the frame for `exec_pairCandArgsCode`. -/
abbrev pairCandArgsChanged : List (Fin 32) :=
  [Reg.pairFst, Reg.argD, Reg.argA, Reg.tmp₁, Reg.pairSnd]

/-- With a candidate `q` in `Reg.tmp₂`, child codes `C₁`, `C₂` in `Reg.argC`, `Reg.wT`, and
`N`, `E` in `Reg.argN`, `Reg.numE`, at a width `w ≥ 4` that holds `q` and `N + E`,
`pairCandArgsCode` leaves
`q / 8` in `d4` and `Reg.pairFst`, bits `0`, `1`, `2` of `q` in `Reg.argD`, `Reg.argA`, `d7`, `0` in
`d8`, `C₁`, `C₂` in `Reg.tmp₁`, `Reg.pairSnd` and `N + E` in `dC`, within `14` instructions. It
changes no memory and, from `14` on, only `Reg.pairFst`, `Reg.argD`, `Reg.argA`, `Reg.tmp₁` and
`Reg.pairSnd`. -/
theorem exec_pairCandArgsCode {w N E q C₁ C₂ : ℕ} (z : Data 32) (hq : z.regs Reg.tmp₂ = q)
    (hC₁ : z.regs Reg.argC = C₁) (hC₂ : z.regs Reg.wT = C₂) (hN : z.regs Reg.argN = N)
    (hE : z.regs Reg.numE = E) (hfq : Fits w q) (hfNE : Fits w (N + E)) (h4 : 4 ≤ w) :
    ∃ z', ExecWithin w pairCandArgsCode z z' 14 ∧ z'.mem = z.mem ∧ z'.regs d4 = q / 8 ∧
      z'.regs Reg.pairFst = q / 8 ∧ z'.regs Reg.argD = (q.testBit 0).toNat ∧
      z'.regs Reg.argA = (q.testBit 1).toNat ∧ z'.regs d7 = (q.testBit 2).toNat ∧
      z'.regs d8 = 0 ∧ z'.regs Reg.tmp₁ = C₁ ∧ z'.regs Reg.pairSnd = C₂ ∧ z'.regs dC = N + E ∧
      z'.regs Reg.wT = C₂ ∧
      Set.EqOn z'.regs z.regs (keptRegs pairCandArgsChanged) := by
  have h15 : Fits w 15 := Fits.mono (by decide : 15 < 2 ^ 4) h4
  have hb (k : ℕ) : Fits w (q.testBit k).toNat := h15.of_le ((Bool.toNat_le _).trans (by decide))
  have hb0 := hb 0; have hb1 := hb 1; have hb2 := hb 2
  wram_exec * [pairCandArgsCode, hq, hC₁, hC₂, hN, hE,
    show q >>> 3 = q / 8 by rw [Nat.shiftRight_eq_div_pow],
    show q &&& 1 = (q.testBit 0).toNat by simpa using Nat.shiftRight_and_one q 0,
    Nat.shiftRight_and_one]
  refine ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp, by wram_simp, by wram_simp, by wram_simp [hC₂], fun {i} hi => ?_⟩
  rcases (show 14 ≤ i.val ∧ i ∉ pairCandArgsChanged from hi) with ⟨hi, hmem⟩
  simp only [pairCandArgsChanged, List.mem_cons, List.not_mem_nil, or_false, not_or] at hmem
  rcases hmem with ⟨_, _, _, _, _⟩; have := not_mem_lowRegs hi; wram_simp

/-- Register exceptions in the frame for `exec_pairCandSelCode`. -/
abbrev pairCandSelChanged : List (Fin 32) := [Reg.argD, Reg.argA, dB]

/-- After `pairCandArgsCode` (`q / 8` in `d4`, bit `2` of `q` in `d7`, `0` in `d8`, bits `0` and `1`
of `q` in
`Reg.argD` and `Reg.argA`) and with `p` in `Reg.passVar`, `pairCandSelCode` exchanges `Reg.argD` and
`Reg.argA` exactly when bit `2` of `q` is set and `q / 8 ≠ p`, within `7` instructions, changing no
memory and no register other than `Reg.argD`, `Reg.argA` and `dB`. -/
theorem exec_pairCandSelCode {w p q : ℕ} (z : Data 32) (h₄ : z.regs d4 = q / 8)
    (h₇ : z.regs d7 = (q.testBit 2).toNat) (h₈ : z.regs d8 = 0) (hv : z.regs Reg.passVar = p)
    (hD : z.regs Reg.argD = (q.testBit 0).toNat) (hA : z.regs Reg.argA = (q.testBit 1).toNat) :
    ∃ z', ExecWithin w pairCandSelCode z z' 7 ∧ z'.mem = z.mem ∧
      z'.regs Reg.argD = (if q.testBit 2 && q / 8 != p then q.testBit 1 else q.testBit 0).toNat ∧
      z'.regs Reg.argA = (if q.testBit 2 && q / 8 != p then q.testBit 0 else q.testBit 1).toNat ∧
      Set.EqOn z'.regs z.regs (keptRegs pairCandSelChanged 0) := by
  unfold pairCandSelCode
  cases hb2 : q.testBit 2
  · wram_exec * [h₇, h₈, hb2]
    wram_call (exec_keepCode (w := w) z)
    exact ⟨by omega, trivial, by simp [hD], by simp [hA], fun _ _ => rfl⟩
  · by_cases hp : q / 8 = p
    · wram_exec * [h₄, h₇, h₈, hv, hb2, hp]
      wram_call (exec_keepCode (w := w) z)
      exact ⟨by omega, trivial, by simp [hD, hp], by simp [hA, hp], fun _ _ => rfl⟩
    · wram_exec * [dpSwapBits, h₄, h₇, h₈, hv, hb2, hp]
      refine ⟨rfl, ?_, ?_, fun {i} hi => ?_⟩
      · wram_simp [hA]
        simp [hp]
      · wram_simp [hD]
        simp [hp]
      · rcases (show 0 ≤ i.val ∧ i ∉ pairCandSelChanged from hi) with ⟨_, hmem⟩
        simp only [pairCandSelChanged, List.mem_cons, List.not_mem_nil, or_false, not_or] at hmem
        rcases hmem with ⟨_, _, _⟩
        wram_simp

/-- Combined `pairCandArgsCode` followed by `pairCandSelCode` in `WP` form: unpacks candidate `q`
for `p` into partner `q / 8` (`Reg.pairFst`), its bias (`Reg.argD`), `p`'s bias (`Reg.argA`),
child codes `C₁`, `C₂` (`Reg.tmp₁`, `Reg.pairSnd`, `Reg.wT`), and `N + E` (`dC`), then continues
into `rest`. -/
private theorem wp_pairCandArgsSelCode {w N E p q C₁ C₂ : ℕ} {rest : Code .standard 32}
    {Qpost : Data 32 → ℕ → Prop} (z : Data 32)
    (hq : z.regs Reg.tmp₂ = q) (hp : z.regs Reg.passVar = p) (hC₁ : z.regs Reg.argC = C₁)
    (hC₂ : z.regs Reg.wT = C₂) (hN : z.regs Reg.argN = N) (hE : z.regs Reg.numE = E)
    (hfq : Fits w q) (hfNE : Fits w (N + E)) (h4 : 4 ≤ w)
    (hcont : ∀ z', z'.mem = z.mem → z'.regs Reg.pairFst = q / 8 →
      z'.regs Reg.argD = ((pairCand p q).partnerBias p).toNat →
      z'.regs Reg.argA = ((pairCand p q).bias p).toNat → z'.regs Reg.tmp₁ = C₁ →
      z'.regs Reg.pairSnd = C₂ → z'.regs dC = N + E → z'.regs Reg.wT = C₂ →
      z'.regs Reg.argC = C₁ →
      (∀ i ∈ keptRegs pairCandArgsChanged, z'.regs i = z.regs i) →
      WP w rest z' fun y T => Qpost y (T + 21)) :
    WP w (.seq pairCandArgsCode (.seq pairCandSelCode rest)) z Qpost := by
  obtain ⟨-, hpb, hbias⟩ := pairCand_partner p q
  wram_call (exec_pairCandArgsCode z hq hC₁ hC₂ hN hE hfq hfNE h4)
    with x₁ ⟨m₁, d₄, f₁, D₁, A₁, d₇, d₈, t₁, p₁, C₁', S₁, r₁⟩
  dsimp only [Set.EqOn] at r₁
  wram_call (exec_pairCandSelCode (w := w) x₁ d₄ d₇ d₈ (by regs_frame) D₁ A₁)
    with x₂ ⟨m₂, D₂, A₂, r₂⟩
  dsimp only [Set.EqOn] at r₂
  refine (hcont x₂ (by mem_frame) (by regs_frame) (hpb.symm ▸ D₂) (hbias.symm ▸ A₂)
    (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) (by regs_frame) fun i hi =>
    (r₂ ((by decide : ∀ j : Fin 32, j ∈ keptRegs pairCandArgsChanged →
      j ∈ keptRegs pairCandSelChanged 0) i hi)).trans (r₁ hi)).mono
    fun y T h => by rwa [show T + 7 + 14 = T + 21 by omega]

/-- **The step `.degeneratePair p` on the memory image.** With the base address `L.base`, the name
bound `L.N`, the numbers `L.E` and `L.n` of equation words and parameter rows and a parameter
`p < L.N` in `Reg.base`, `Reg.argN`, `Reg.numE`, `Reg.numIn` and `Reg.passVar`, for the image of `P`
at the layout `L` with `CodeOK L.N L.E L.n P` and `k` pair records, `degeneratePairCode` turns the
image of `P` into the image of `pApplyStep L.N L.E P (.degeneratePair p)` within
`degeneratePairTime L.N L.E L.n k` instructions, at every width `w ≥ max 4 (L.N + 2)` at which
`8 L.N + 1` and `L.pairAddr k 1` fit. It changes no register from `14` on except `Reg.passBase`,
`Reg.passLen`, `Reg.passVar`, `Reg.passWord`, `Reg.eqnIdx`, `Reg.pairFst`, `Reg.pairSnd`,
`Reg.argA`, `Reg.argB`, `Reg.argC`, `Reg.argD`, `Reg.tmp₁` and `Reg.tmp₂`, and no cell below
`L.base` or from `L.pairAddr k 0` on. -/
theorem exec_degeneratePairCode {w p : ℕ} {L : Layout} {P : PackedState} (x : Data 32)
    (hb : x.regs Reg.base = L.base) (hN : x.regs Reg.argN = L.N) (hE : x.regs Reg.numE = L.E)
    (hn : x.regs Reg.numIn = L.n) (hv : x.regs Reg.passVar = p) (hpN : p < L.N) (h4 : 4 ≤ w)
    (hw : L.N + 2 ≤ w) (h8 : Fits w (8 * L.N + 1))
    (haddr : Fits w (L.pairAddr P.pairs.length 1))
    (hI : Stored L P x.mem) (hP : CodeOK L.N L.E L.n P) :
    ∃ y, ExecWithin w degeneratePairCode x y (degeneratePairTime L.N L.E L.n P.pairs.length) ∧
      Stored L (pApplyStep L.N L.E P (.degeneratePair p)) y.mem ∧
      (∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.passBase → i ≠ Reg.passLen → i ≠ Reg.passVar →
        i ≠ Reg.passWord → i ≠ Reg.eqnIdx → i ≠ Reg.pairFst → i ≠ Reg.pairSnd → i ≠ Reg.argA →
        i ≠ Reg.argB → i ≠ Reg.argC → i ≠ Reg.argD → i ≠ Reg.tmp₁ → i ≠ Reg.tmp₂ →
        y.regs i = x.regs i) ∧
      ∀ c, (c < L.base ∨ L.pairAddr P.pairs.length 0 ≤ c) → y.mem c = x.mem c := by
  obtain ⟨-, haddrL, haddrC, haddrR, hfNE⟩ := fits_layout_of_pairAddr haddr
  obtain ⟨b, N, E, n⟩ := L
  apply exec_pairLookup_cases (L := ⟨b, N, E, n⟩) hb hN hE hn hv hpN h4 hw h8 haddr hI hP
  · intro x₃ hpf m₃ r₃
    exact ⟨by wram_omega, by simpa only [pApplyStep, pDegeneratePair, hpf, m₃] using hI,
      fun i hi h₁ h₂ _ _ _ h₆ h₇ h₈ h₉ _ h₁₁ _ h₁₃ =>
        r₃ i ⟨hi, by simp [pairLookupChanged, h₁, h₂, h₆, h₇, h₈, h₉, h₁₁, h₁₃]⟩, by mem_frame⟩
  · intro x₃ Q hQ8 hQN hpf m₃ b₃ q₃ _ _ r₃
    dsimp only at hQ8 hQN hpf
    change WP w dpFound x₃ _
    obtain ⟨hpart, -, -⟩ := pairCand_partner p Q
    unfold dpFound
    wram_call (exec_childrenCode_of_codeOK (L := ⟨b, N, E, n⟩)) [haddrC, hI, hP]
      with x₄ ⟨m₄, c₄, s₄, r₄⟩
    refine wp_pairCandArgsSelCode x₄ (by regs_frame) (by regs_frame) c₄ s₄ (by regs_frame)
      (by regs_frame) (by fits) hfNE h4
      fun x₆ m₆ hf₆ D₆ A₆ ht₆ hp₆ hdC hS₆ hC₆ r₆ => ?_
    have rx₆ : ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.passBase → i ≠ Reg.passLen → i ≠ Reg.passVar →
        i ≠ Reg.passWord → i ≠ Reg.eqnIdx → i ≠ Reg.pairFst → i ≠ Reg.pairSnd → i ≠ Reg.argA →
        i ≠ Reg.argB → i ≠ Reg.argC → i ≠ Reg.argD → i ≠ Reg.tmp₁ → i ≠ Reg.tmp₂ →
        x₆.regs i = x.regs i := fun i hi h₁ h₂ _ _ _ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ => by
      rw [r₆ i ⟨hi, by simp [pairCandArgsChanged, *]⟩, r₄ i ⟨hi, by simp [childrenChanged, *]⟩,
        r₃ i ⟨hi, by simp [pairLookupChanged, *]⟩]
    rcases hL : pGetChildren N E p P with _ | ⟨c₁, _ | ⟨c₂, L'⟩⟩
    all_goals rw [hL] at ht₆ hp₆ hS₆ hC₆
    all_goals dsimp only [List.map, List.head?, List.tail, Option.getD] at ht₆ hp₆ hS₆ hC₆
    · wram_exec * [dpNone]
      wram_call (exec_restrictCode_of_codeOK (L := ⟨b, N, E, n⟩))
          [haddrR, hI, hP, (Bool.toNat_le _).trans_lt (by omega : 1 < N + 2)]
        with y ⟨Iy, ry, my⟩
      exact ⟨by wram_omega, by
        simpa only [pApplyStep, pDegeneratePair, hpf, hL, List.length_nil, eq_self, ↓reduceIte,
          hpart] using Iy,
        fun i hi h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ => by
          rw [ry ⟨hi, by simp [restrictChanged, *]⟩]
          wram_simp *, by mem_frame⟩
    · have hlt : childCode N c₁ < N + E := childCode_lt (hL ▸ List.mem_cons_self)
      wram_exec * [show childCode N c₁ ≠ N + E by omega]
      wram_call (exec_keepCode (w := w) x₆)
      exact ⟨by wram_omega, by
        simpa only [pApplyStep, pDegeneratePair, hpf, hL, List.length_cons, List.length_nil,
          Nat.add_one_ne_zero, ↓reduceIte, m₆, m₄, m₃] using hI, rx₆, by mem_frame⟩
    · have hm₁ : c₁ ∈ pGetChildren N E p P := hL ▸ List.mem_cons_self
      have hm₂ : c₂ ∈ pGetChildren N E p P := hL ▸ List.mem_cons_of_mem _ List.mem_cons_self
      have hl₁ := childCode_lt hm₁
      have hl₂ := childCode_lt hm₂
      have hbN : ((pairCand p Q).bias p).toNat < N + 2 := (Bool.toNat_le _).trans_lt (by omega)
      wram_exec * [dpTwo, show childCode N c₁ ≠ N + E by omega,
        show childCode N c₂ ≠ N + E by omega]
      wram_call (exec_restrictCode_of_codeOK (L := ⟨b, N, E, n⟩)) [haddrR, hI, hP, hbN]
        with x₈ ⟨I₈, r₈, f₈⟩
      dsimp only [Set.EqOn] at r₈
      have hP₈ := hP.restrictAvoid hpN hbN (by omega : 0 ≤ 1)
      wram_call (exec_deleteConstraintCode_of_mem (L := ⟨b, N, E, n⟩) (hm := hm₁))
          [haddrL, I₈, hP₈]
        with x₉ ⟨I₉, hP₉, r₉, f₉⟩
      wram_exec *
      wram_call (exec_deleteConstraintCode_of_mem (L := ⟨b, N, E, n⟩) (hm := hm₂))
          [haddrL, I₉, hP₉]
        with y ⟨Iy, _, ry, my⟩
      exact ⟨by wram_omega, by
        simpa only [pApplyStep, pDegeneratePair, hpf, hL, List.length_cons, Nat.add_one_ne_zero,
          ↓reduceIte] using Iy,
        fun i hi h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ => by
          have hdc : i ∈ keptRegs deleteConstraintChanged :=
            ⟨hi, by simp [deleteConstraintChanged, *]⟩
          rw [ry i hdc]
          wram_simp *
          rw [r₈ ⟨hi, by simp [restrictChanged, *]⟩]
          wram_simp *, by mem_frame⟩

/-! ### Case 4 -/

/-- Deleting a constraint keeps the pair records. -/
private theorem pairs_pDeleteConstraint (N : ℕ) (P : PackedState) (c : ℕ ⊕ ℕ) :
    (pDeleteConstraint N P c).pairs = P.pairs := by
  cases c with
  | inl _ => rfl
  | inr e =>
    change (pDeleteEqn N e P).pairs = P.pairs
    unfold pDeleteEqn; split <;> [split <;> rfl; rfl]

/-- Registers from `14` on, including every register that the pair steps may change: the list
against which the frame steps of `exec_pairInSystemCode` and of the later step files are proved. -/
abbrev pairInSystemChanged : List (Fin 32) := [Reg.passBase, Reg.passLen, Reg.passVar,
  Reg.passWord, Reg.eqnIdx, Reg.argQ, Reg.pairFst, Reg.pairSnd, Reg.argA, Reg.argB, Reg.argC,
  Reg.argD, Reg.tmp₁, Reg.tmp₂]

/-- The four layout registers of a state whose registers from `14` on outside
`pairInSystemChanged` are those of `x`. -/
theorem layoutRegs_of_frame {x y : Data 32} {b N E n : ℕ}
    (K : ∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged → y.regs i = x.regs i)
    (hb : x.regs Reg.base = b) (hN : x.regs Reg.argN = N) (hE : x.regs Reg.numE = E)
    (hn : x.regs Reg.numIn = n) :
    y.regs Reg.base = b ∧ y.regs Reg.argN = N ∧ y.regs Reg.numE = E ∧ y.regs Reg.numIn = n :=
  ⟨(K _ (by decide) (by decide)).trans hb, (K _ (by decide) (by decide)).trans hN,
    (K _ (by decide) (by decide)).trans hE, (K _ (by decide) (by decide)).trans hn⟩

open Reg in
/-- The first child codes of the partner `Reg.pairFst` (into `Reg.tmp₁`) and of
`p = Reg.passVar` (into `Reg.pairSnd`), after saving the bias `Reg.argD` of the partner in
`Reg.tmp₂`; `N + E` into `dC`. -/
private def c4Kids : Code .standard 32 :=
  .seq (ram[ tmp₂ ← argD; argB ← pairFst ]) (.seq childrenCode (.seq (ram[ tmp₁ ← argC;
    argB ← passVar ]) (.seq childrenCode (ram[ pairSnd ← argC; dC ← argN + numE ]))))

open Reg in
/-- Fix the partner `Reg.pairFst` to its bias `Reg.tmp₂`, delete its first child `Reg.tmp₁`, and
unit-delete `p` through the equation `Reg.pairSnd - N` if `p` still has a child. -/
private def c4Del : Code .standard 32 :=
  .seq (ram[ argQ ← passVar; passVar ← pairFst; argB ← tmp₂; argC ← #0 ]) (.seq restrictCode
    (.seq deleteConstraintCode (.seq (ram[ passVar ← argQ; argB ← argQ ]) (.seq childrenCode
      (.seq (ram[ dC ← argN + numE ]) (.branch (.eq argC dC) keepCode
        (.seq (ram[ eqnIdx ← pairSnd - argN ]) pUnitDeleteCode)))))))

open Reg in
/-- A pair was found: the partner and its bias, the first children, and the case on them. -/
private def c4Found : Code .standard 32 :=
  .seq pairCandArgsCode (.seq pairCandSelCode (.seq c4Kids (.branch (.eq tmp₁ dC) keepCode
    (.branch (.lt pairSnd argN) keepCode (.branch (.eq pairSnd dC) keepCode c4Del)))))

open Reg in
/-- The step `.pairInSystem p` for the parameter `Reg.passVar` (`exec_pairInSystemCode`): the pair
of `p` (`pairSearchCode`), the first children of its partner and of `p` (`childrenCode`); when the
partner has a child and the first child of `p` is an equation, fix the partner to its bias
(`restrictCode`), delete its first child (`deleteConstraintCode`) and, if `p` still has a child,
unit-delete `p` through that equation (`pUnitDeleteCode`). -/
def pairInSystemCode : Code .standard 32 := pairLookupCode c4Found

/-- The time bound of `pairInSystemCode` in the library's Word-RAM cost model, for `k` pair
records. -/
@[expose, local wram_arith] def pairInSystemTime (N E n k : ℕ) : ℕ :=
  8 * N * (12 * k + 32) + 183 * (N + E) + 102 * N + 28 * E + 14 * n + 20 * k +
    pUnitDeleteTime N E n + 400

/-- **The step `.pairInSystem p` on the memory image.** With the base address `L.base`, the name
bound `L.N`, the numbers `L.E` and `L.n` of equation words and parameter rows and a parameter
`p < L.N` in `Reg.base`, `Reg.argN`, `Reg.numE`, `Reg.numIn` and `Reg.passVar`, for the image of `P`
at the layout `L` with `CodeOK L.N L.E L.n P` and `k ≤ L.N` pair records, `pairInSystemCode` turns
the image of `P` into the image of `pApplyStep L.N L.E P (.pairInSystem p)` within
`pairInSystemTime L.N L.E L.n k` instructions, at every width `w ≥ max 4 (L.N + 2)` at which
`8 L.N + 1` and the end `Z + L.E + L.N + 1` of the scratch window of the oracle at
`Z = L.top` fit. It keeps `Reg.base`, `Reg.argN`, `Reg.numE` and `Reg.numIn`, and every
cell below `L.base` or from `Z + L.E + L.N + 1` on. -/
theorem exec_pairInSystemCode {w p : ℕ} {L : Layout} {P : PackedState} (x : Data 32)
    (hb : x.regs Reg.base = L.base) (hN : x.regs Reg.argN = L.N) (hE : x.regs Reg.numE = L.E)
    (hn : x.regs Reg.numIn = L.n) (hv : x.regs Reg.passVar = p) (hpN : p < L.N) (h4 : 4 ≤ w)
    (hw : L.N + 2 ≤ w) (h8 : Fits w (8 * L.N + 1))
    (haddr : Fits w (L.top + L.E + L.N + 1))
    (hI : Stored L P x.mem) (hP : CodeOK L.N L.E L.n P) (hk : P.pairs.length ≤ L.N) :
    ∃ y, ExecWithin w pairInSystemCode x y (pairInSystemTime L.N L.E L.n P.pairs.length) ∧
      Stored L (pApplyStep L.N L.E P (.pairInSystem p)) y.mem ∧
      y.regs Reg.base = L.base ∧ y.regs Reg.argN = L.N ∧ y.regs Reg.numE = L.E ∧
        y.regs Reg.numIn = L.n ∧
      ∀ c, (c < L.base ∨ L.top + L.E + L.N + 1 ≤ c) → y.mem c = x.mem c := by
  have haddrP : Fits w (L.pairAddr P.pairs.length 1) := haddr.of_le (by wram_omega)
  obtain ⟨-, haddrL, haddrC, haddrR, hfNE⟩ := fits_layout_of_pairAddr haddrP
  obtain ⟨b, N, E, n⟩ := L
  dsimp only at *
  apply exec_pairLookup_cases (L := ⟨b, N, E, n⟩) hb hN hE hn hv hpN h4 hw h8 haddrP hI hP
  · intro x₃ hpf m₃ r₃
    exact ⟨by wram_omega, by simp only [pApplyStep, pPairInSystem, hpf, m₃]; exact hI,
      by regs_frame, by regs_frame, by regs_frame, by regs_frame, by mem_frame⟩
  · intro x₃ Q hQ8 hQN hpf m₃ _ q₃ _ _ r₃
    dsimp only at hQ8 hQN hpf
    change WP w c4Found x₃ _
    obtain ⟨hpart, -, -⟩ := pairCand_partner p Q
    unfold c4Found
    refine wp_pairCandArgsSelCode x₃ q₃ (by regs_frame) rfl rfl (by regs_frame)
      (by regs_frame) (by fits) hfNE h4
      fun x₅ m₅ hf₅ D₅ _ _ _ _ _ _ r₅ => ?_
    unfold c4Kids
    wram_exec *
    wram_call (exec_childrenCode_of_codeOK (L := ⟨b, N, E, n⟩)) [haddrC, hI, hP]
      with x₇ ⟨m₇, c₇, -, r₇⟩
    wram_exec *
    wram_call (exec_childrenCode_of_codeOK (L := ⟨b, N, E, n⟩)) [haddrC, hI, hP]
      with x₉ ⟨m₉, c₉, -, r₉⟩
    wram_exec * -split
    by_cases hact : ∃ Hr Lr e Lp,
        pGetChildren N E (Q / 8) P = Hr :: Lr ∧ pGetChildren N E p P = .inr e :: Lp
    swap
    · rcases hLr : pGetChildren N E (Q / 8) P with _ | ⟨Hr, Lr⟩
      on_goal 2 =>
        have hlr := childCode_lt (by rw [hLr]; simp : Hr ∈ _)
        rcases hLp : pGetChildren N E p P with _ | ⟨J | e, Lp⟩
        on_goal 3 => exact absurd ⟨Hr, Lr, e, Lp, hLr, hLp⟩ hact
      all_goals
        rw [hLr] at c₇ m₉ r₉
        try rw [hLp] at c₉ ⊢
        dsimp only [List.map, List.head?, Option.getD] at c₇ c₉ m₉ r₉ ⊢
      on_goal 1 => wram_exec *
      on_goal 2 => wram_exec * [show childCode N Hr ≠ N + E by omega]
      on_goal 3 =>
        have hJN : J < N := lt_of_child_inl (by rw [hLp]; simp)
        wram_exec * [show childCode N (.inl J) = J from rfl, show childCode N Hr ≠ N + E by omega]
      all_goals
        wram_call (exec_keepCode (w := w) _)
        exact ⟨by wram_omega, by
          simp only [pApplyStep, pPairInSystem, *]; convert hI using 1; mem_frame,
          by regs_frame, by regs_frame, by regs_frame, by regs_frame, by mem_frame⟩
    obtain ⟨Hr, Lr, e, Lp, hLr, hLp⟩ := hact
    have hmr : Hr ∈ pGetChildren N E (Q / 8) P := by rw [hLr]; simp
    have hlr := childCode_lt hmr
    have hlp : childCode N (.inr e) < N + E := childCode_lt (by rw [hLp]; simp)
    have heE : e < E := by change N + e < N + E at hlp; omega
    have hbN : ((pairCand p Q).partnerBias p).toNat < N + 2 := (Bool.toNat_le _).trans_lt (by omega)
    rw [hLr] at c₇ m₉ r₉; rw [hLp] at c₉ ⊢
    dsimp only [List.map, List.head?, Option.getD] at c₇ c₉ m₉ r₉ ⊢
    wram_exec * [c4Del, show childCode N (.inr e) = N + e from rfl,
      show childCode N Hr ≠ N + E by omega, show ¬ N + e < N by omega,
      show N + e ≠ N + E by omega]
    wram_call (exec_restrictCode_of_codeOK (L := ⟨b, N, E, n⟩)) [haddrR, hI, hP, hbN]
      with x₁₂ ⟨I₁₂, r₁₂, f₁₂⟩
    dsimp only [Set.EqOn] at r₁₂
    have hPr := hP.restrictAvoid hQN hbN (by omega : 0 ≤ 1)
    wram_call (exec_deleteConstraintCode_of_mem (L := ⟨b, N, E, n⟩) (hm := hmr))
        [haddrL, I₁₂, hPr]
      with x₁₃ ⟨I₁₃, hP₁, r₁₃, f₁₃⟩
    set P₁ := pDeleteConstraint N
      (P.restrictAvoid N (Q / 8) ((pairCand p Q).partnerBias p).toNat 0) Hr
    have hk₁ : P₁.pairs.length ≤ N := by
      rw [pairs_pDeleteConstraint]; exact (List.length_filter_le _ _).trans hk
    wram_exec *
    wram_call (exec_childrenCode_of_codeOK (L := ⟨b, N, E, n⟩)) [haddrC, I₁₃, hP₁]
      with x₁₅ ⟨m₁₅, c₁₅, -, r₁₅⟩
    wram_exec * -split
    rcases hL₁ : pGetChildren N E p P₁ with _ | ⟨K₁, L₁⟩
    all_goals rw [hL₁] at c₁₅; dsimp only [List.map, List.head?, Option.getD] at c₁₅
    · wram_exec *; wram_call (exec_keepCode (w := w) _)
      exact ⟨by wram_omega, by
        simp only [pApplyStep, pPairInSystem, hpf, hpart, hLr, hLp, hL₁, List.length_nil,
          eq_self, ↓reduceIte, P₁]; convert I₁₃ using 1; mem_frame,
        by regs_frame, by regs_frame, by regs_frame, by regs_frame, by mem_frame⟩
    · have hl₁ : childCode N K₁ < N + E := childCode_lt (by rw [hL₁]; simp)
      wram_exec * [show childCode N (.inr e) = N + e from rfl,
        show childCode N K₁ ≠ N + E by omega, show N + e - N = e by omega]
      wram_call (exec_pUnitDeleteCode (L := ⟨b, N, E, n⟩)) [haddr, I₁₃, hP₁, hk₁]
        with y ⟨Iy, ry, my⟩
      exact ⟨by wram_omega, by
        simp only [pApplyStep, pPairInSystem, hpf, hpart, hLr, hLp, hL₁, List.length_cons,
          Nat.add_one_ne_zero, ↓reduceIte, P₁]; exact Iy,
        by regs_frame, by regs_frame, by regs_frame, by regs_frame, by mem_frame⟩

end Cslib.Algorithms.WordRAM.Refuter4n
