/-
Copyright (c) 2026 Ryan Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan Anderson
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedStepCode
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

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
candidate), `lt_of_child_inl`, and `exec_gateRowLoadCode`,
`exec_pairCandSaveCode`, `exec_pairCandArgsCode`, `exec_pairCandSelCode`, `exec_pairLookupCode`
(the shared parts with their instruction counts and frames), and `exec_restrictCode_of_codeOK`
(`exec_restrictCode` with the bounds of the packed state from `CodeOK`).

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

private theorem xor_toNat_one (a b : Bool) :
    (a.toNat ^^^ b.toNat) ^^^ 1 = (decide (a = b)).toNat := by
  cases a <;> cases b <;> decide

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
@[expose] def pairCreationTime (N E : ℕ) : ℕ := 102 * N + 28 * E + 220

private theorem exec_pcArgs {w N t l r K : ℕ} (z : Data 32) (ht : z.regs Reg.argD = t)
    (hl : z.regs Reg.tmp₁ = l) (hr : z.regs Reg.tmp₂ = r) (hK : z.regs Reg.wT = K)
    (ht16 : t < 16) (hl2 : 2 ≤ l) (hr2 : 2 ≤ r) (hlN : l < N + 2) (hrN : r < N + 2) (hKN : K ≤ N)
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
  set α := decide (t.testBit 2 = t.testBit 3) with hα
  set β := decide (t.testBit 1 = t.testBit 3) with hβ
  have hNw : Fits w (N + 2) := (fits_self w).of_le hw
  have h15 : Fits w 15 := Fits.mono (by decide : 15 < 2 ^ 4) h4
  have h0 : Fits w 0 := h15.of_le (by omega)
  have h1 : Fits w 1 := h15.of_le (by omega)
  have h2 : Fits w 2 := h15.of_le (by omega)
  have h3 : Fits w 3 := h15.of_le (by omega)
  have hft : Fits w t := h15.of_le (by omega)
  have hsr : ∀ k, Fits w (t >>> k) := fun k =>
    hft.of_le (Nat.shiftRight_le _ _)
  have hs1 := hsr 1
  have hs2 := hsr 2
  have hs3 := hsr 3
  have hb : ∀ k, Fits w (t.testBit k).toNat := fun k => h1.of_le (Bool.toNat_le _)
  have hb1 := hb 1
  have hb2 := hb 2
  have hb3 := hb 3
  have hx₁ : Fits w ((t.testBit 2).toNat ^^^ (t.testBit 3).toNat) :=
    Nat.xor_lt_two_pow (h1.of_le (Bool.toNat_le _)) (h1.of_le (Bool.toNat_le _))
  have hx₂ : Fits w ((t.testBit 1).toNat ^^^ (t.testBit 3).toNat) :=
    Nat.xor_lt_two_pow (h1.of_le (Bool.toNat_le _)) (h1.of_le (Bool.toNat_le _))
  have hα' : ((t.testBit 2).toNat ^^^ (t.testBit 3).toNat) ^^^ 1 = α.toNat := xor_toNat_one _ _
  have hβ' : ((t.testBit 1).toNat ^^^ (t.testBit 3).toNat) ^^^ 1 = β.toNat := xor_toNat_one _ _
  have hfα : Fits w α.toNat := h1.of_le (Bool.toNat_le _)
  have hfβ : Fits w β.toNat := h1.of_le (Bool.toNat_le _)
  have hfαα : Fits w (α.toNat + α.toNat) := h2.of_le (by have := Bool.toNat_le α; omega)
  have hfi : Fits w (α.toNat + α.toNat + β.toNat) :=
    h3.of_le (by have := Bool.toNat_le α; have := Bool.toNat_le β; omega)
  have hsi := hsr (α.toNat + α.toNat + β.toNat)
  have hbi := hb (α.toNat + α.toNat + β.toNat)
  have hidx : idx α β = α.toNat + α.toNat + β.toNat := by unfold idx; omega
  have hN2w : Fits w (2 * N + 3) := Nat.lt_of_lt_of_le
    ((by omega : 2 * N + 3 < 2 * N + 4).trans_le (two_mul_add_four_le N))
    (Nat.pow_le_pow_right (by decide) hw)
  have hfl : Fits w (l - 2) := hNw.of_le (by omega)
  have hfll : Fits w (l - 2 + (l - 2)) := hN2w.of_le (by omega)
  have hflα : Fits w (l - 2 + (l - 2) + α.toNat) :=
    hN2w.of_le (by have := Bool.toNat_le α; omega)
  have hfr : Fits w (r - 2) := hNw.of_le (by omega)
  have hfrr : Fits w (r - 2 + (r - 2)) := hN2w.of_le (by omega)
  have hfrβ : Fits w (r - 2 + (r - 2) + β.toNat) :=
    hN2w.of_le (by have := Bool.toNat_le β; omega)
  have hfK : Fits w K := hNw.of_le (by omega)
  rw [hidx]
  refine WP.exists_execWithin ?_
  wram_exec [pcArgs, ht, hl, hr, hK, h0, h1, h2, h3, hs1, hs2, hs3, hb1, hb2, hb3, hx₁, hx₂, hα',
    hβ', hfα, hfβ, hfαα, hfi, hsi, hbi, hfl, hfll, hflα, hfr, hfrr, hfrβ, hfK, hl2, hr2,
    Nat.shiftRight_and_one]
  exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp; omega, by wram_simp; omega,
    by wram_simp, fun i hi h₁ h₂ h₃ h₄ h₅ => by
      fin_cases i <;> first | exact absurd hi (by decide) | exact absurd rfl h₁ |
        exact absurd rfl h₂ | exact absurd rfl h₃ | exact absurd rfl h₄ | exact absurd rfl h₅ |
        wram_simp⟩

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
  dsimp only [Layout.eqnAddr, Layout.phiAddr, Layout.pairAddr, Nat.add_zero] at *
  have hg : GateRowAt (b + 5) G (P.gateRows.getD G ⟨0, 0, 0⟩) x.mem := hI.gateRow (by omega)
  obtain ⟨ht, hl, hrr⟩ := hg.words
  rw [hr] at ht hl hrr
  obtain ⟨htt, hfl, hfr, hf₁, hf₂, hf₃, hf₄, hf₅, hf₆, hf₇, hf₈, hf₉⟩ :=
    fits_gateRowLoad (b := b) hrow hGN h4 hw (haddr.of_le (by omega))
  refine WP.exists_execWithin ?_
  wram_exec [gateRowLoadCode, hb, hv, ht, hl, hrr, htt, hfl, hfr, hf₁, hf₂, hf₃, hf₄, hf₅, hf₆, hf₇,
    hf₈, hf₉]
  exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, fun i hi h₁ h₂ h₃ => by
    fin_cases i <;> first | exact absurd hi (by decide) | exact absurd rfl h₁ |
      exact absurd rfl h₂ | exact absurd rfl h₃ | wram_simp⟩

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
  dsimp only [Layout.eqnAddr, Layout.phiAddr, Layout.pairAddr, Nat.add_zero] at *
  obtain ⟨r, hr⟩ : ∃ r, P.gateRows.getD G ⟨0, 0, 0⟩ = r := ⟨_, rfl⟩
  have hrow : RowLt N r := hr ▸ hP.rowLt_getD G
  obtain ⟨rt, rl, rr⟩ := hrow
  have hgates : Fits w P.gates := Fits.mono hP.gates_lt (by omega)
  -- the row
  obtain ⟨x₁, e₁, m₁, t₁, l₁, r₁, d₁, k₁⟩ :=
    exec_gateRowLoadCode (L := ⟨b, N, E, n⟩) x hb hv hGN h4 hw
      (haddr.of_le (by dsimp only [Layout.eqnAddr]; omega)) hI hP.gateRows_length hr
      (hr ▸ hP.rowLt_getD G)
  have kb₁ : x₁.regs Reg.base = b := (k₁ _ (by decide) (by decide) (by decide) (by decide)).trans hb
  have kN₁ : x₁.regs Reg.argN = N :=
    (k₁ _ (by decide) (by decide) (by decide) (by decide)).trans hN
  have kv₁ : x₁.regs Reg.passVar = G :=
    (k₁ _ (by decide) (by decide) (by decide) (by decide)).trans hv
  -- a constant argument: nothing changes
  have hkeep : ∀ (T : ℕ) (code : Code .standard 32),
      (∀ z, ExecWithin w keepCode x₁ z 1 → ExecWithin w code x₁ z T) →
      pApplyStep N E P (.pairCreation G) = P →
      ∃ y, ExecWithin w code x₁ y T ∧
        Stored ⟨b, N, E, n⟩ (pApplyStep N E P (.pairCreation G)) y.mem ∧
        (∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.argD → i ≠ Reg.tmp₁ → i ≠ Reg.tmp₂ →
          y.regs i = x.regs i) ∧ y.mem = x.mem := by
    intro T code hcode hpd
    have ey := exec_keepCode (w := w) x₁
    exact ⟨x₁, hcode x₁ ey, by rw [hpd, m₁]; exact hI,
      fun i hi h₁ h₂ h₃ => by rw [k₁ i hi h₁ h₂ h₃], by rw [m₁]⟩
  by_cases hl2 : 2 ≤ r.left
  swap
  · have hc : (Cond.lt Reg.tmp₁ dB).Holds x₁ := by rw [Cond.holds_lt, l₁, d₁]; omega
    have hpd : pApplyStep N E P (.pairCreation G) = P := by
      simp only [pApplyStep, pPairCreation, hr, hl2, false_and, ↓reduceIte]
    obtain ⟨y, ey, Iy, ry, my⟩ := hkeep 2
      (.branch (.lt Reg.tmp₁ dB) keepCode (.branch (.lt Reg.tmp₂ dB) keepCode pcRead))
      (fun z ez => ExecWithin.branch_pos hc ez) hpd
    refine ⟨y, (e₁.seq ey).mono (by unfold pairCreationTime; omega), Iy,
      fun i hi h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ => ry i hi h₁₀ h₁₁ h₁₂,
      fun c _ => by rw [my]⟩
  have hc₁ : ¬ (Cond.lt Reg.tmp₁ dB).Holds x₁ := by rw [Cond.holds_lt, l₁, d₁]; omega
  by_cases hr2 : 2 ≤ r.right
  swap
  · have hc : (Cond.lt Reg.tmp₂ dB).Holds x₁ := by rw [Cond.holds_lt, r₁, d₁]; omega
    have hpd : pApplyStep N E P (.pairCreation G) = P := by
      simp only [pApplyStep, pPairCreation, hr, hr2, and_false, ↓reduceIte]
    obtain ⟨y, ey, Iy, ry, my⟩ := hkeep 4
      (.branch (.lt Reg.tmp₁ dB) keepCode (.branch (.lt Reg.tmp₂ dB) keepCode pcRead))
      (fun z ez => ExecWithin.branch_neg hc₁ (ExecWithin.branch_pos hc ez)) hpd
    refine ⟨y, (e₁.seq ey).mono (by unfold pairCreationTime; omega), Iy,
      fun i hi h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ => ry i hi h₁₀ h₁₁ h₁₂,
      fun c _ => by rw [my]⟩
  have hc₂ : ¬ (Cond.lt Reg.tmp₂ dB).Holds x₁ := by rw [Cond.holds_lt, r₁, d₁]; omega
  -- the reader
  obtain ⟨x₂, e₂, m₂, b₂, r₂⟩ : ∃ y, ExecWithin w (.op (.copy Reg.argB Reg.passVar) :
      Code .standard 32) x₁ y 1 ∧ y.mem = x₁.mem ∧ y.regs Reg.argB = G ∧
      ∀ i : Fin 32, i ≠ Reg.argB → y.regs i = x₁.regs i :=
    ⟨_, ExecWithin.copy, Data.set_mem .., by simp [kv₁],
      fun i h₁ => by rw [Data.set_regs, Function.update_of_ne h₁]⟩
  have k₂ : ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.argB → i ≠ Reg.argD → i ≠ Reg.tmp₁ →
      i ≠ Reg.tmp₂ → x₂.regs i = x.regs i := fun i hi h₀ h₁ h₂ h₃ =>
    (r₂ i h₀).trans (k₁ i hi h₁ h₂ h₃)
  obtain ⟨x₃, e₃, m₃, s₃, r₃⟩ := exec_readerCode x₂
    ((k₂ _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hb)
    ((k₂ _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hN) b₂ hGN hw
    (haddr.of_le (by omega)) (by rw [m₂, m₁]; exact hI) hP.gateRows_length hgates
  have kN₃ : x₃.regs Reg.argN = N :=
    (r₃ _ (by decide) (by decide) (by decide) (by decide)).trans
      ((k₂ _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hN)
  rcases hK : pFindReader N G P with _ | K
  · -- no other reader: nothing changes
    have hc : (Cond.eq Reg.wT Reg.argN).Holds x₃ := by
      rw [Cond.holds_eq, s₃, hK, Option.getD_none, kN₃]
    have ey := exec_keepCode (w := w) x₃
    have hpd : pApplyStep N E P (.pairCreation G) = P := by
      simp only [pApplyStep, pPairCreation, hr, hl2, hr2, and_self, ↓reduceIte, hK]
    refine ⟨x₃, (e₁.seq (ExecWithin.branch_neg hc₁ (ExecWithin.branch_neg hc₂
      (e₂.seq (e₃.seq (ExecWithin.branch_pos hc ey)))))).mono ?_, ?_,
      fun i hi h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ => ?_, fun c _ => ?_⟩
    · unfold pairCreationTime; omega
    · rw [hpd, m₃, m₂, m₁]; exact hI
    · rw [r₃ i hi h₇ h₁ h₂, k₂ i hi h₈ h₁₀ h₁₁ h₁₂]
    · rw [m₃, m₂, m₁]
  · -- the reader `K`
    have hKN : K < N := by
      unfold pFindReader at hK
      exact List.mem_range.1 (List.mem_of_find?_eq_some hK)
    have hc : ¬ (Cond.eq Reg.wT Reg.argN).Holds x₃ := by
      rw [Cond.holds_eq, s₃, hK, Option.getD_some, kN₃]; omega
    have hk₃ : ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.argA → i ≠ Reg.passBase → i ≠ Reg.passLen →
        i ≠ Reg.argB → x₃.regs i = x₂.regs i := fun i hi h₁ h₂ h₃ _ => r₃ i hi h₁ h₂ h₃
    obtain ⟨x₄, e₄, m₄, B₄, C₄, F₄, S₄, T₄, r₄⟩ := exec_pcArgs (N := N) x₃
      ((hk₃ _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((r₂ _ (by decide)).trans t₁))
      ((hk₃ _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((r₂ _ (by decide)).trans l₁))
      ((hk₃ _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((r₂ _ (by decide)).trans r₁))
      (by rw [s₃, hK, Option.getD_some]) rt hl2 hr2 rl rr hKN.le h4 hw
    obtain ⟨α, hα⟩ : ∃ α,
        decide (r.tt.testBit (idx true false) = r.tt.testBit (idx true true)) = α := ⟨_, rfl⟩
    obtain ⟨β, hβ⟩ : ∃ β,
        decide (r.tt.testBit (idx false true) = r.tt.testBit (idx true true)) = β := ⟨_, rfl⟩
    have B₄' : x₄.regs Reg.argB = (r.tt.testBit (idx α β)).toNat := by
      rw [← hα, ← hβ]; exact B₄
    have F₄' : x₄.regs Reg.pairFst = 2 * (r.left - 2) + α.toNat := by rw [← hα]; exact F₄
    have S₄' : x₄.regs Reg.pairSnd = 2 * (r.right - 2) + β.toNat := by rw [← hβ]; exact S₄
    have hc' : (2 * (r.left - 2) + α.toNat, 2 * (r.right - 2) + β.toNat).1 < 2 * N ∧
        (2 * (r.left - 2) + α.toNat, 2 * (r.right - 2) + β.toNat).2 < 2 * N := by
      have := Bool.toNat_le α
      have := Bool.toNat_le β
      exact ⟨by dsimp only; omega, by dsimp only; omega⟩
    have k₄ : ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.argA → i ≠ Reg.passBase → i ≠ Reg.passLen →
        i ≠ Reg.argB → i ≠ Reg.argC → i ≠ Reg.pairFst → i ≠ Reg.pairSnd → i ≠ Reg.tmp₁ →
        i ≠ Reg.argD → i ≠ Reg.tmp₂ → x₄.regs i = x.regs i :=
      fun i hi h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ =>
        (r₄ i hi h₄ h₅ h₆ h₇ h₈).trans ((r₃ i hi h₁ h₂ h₃).trans (k₂ i hi h₄ h₉ h₈ h₁₀))
    have hI₄ : Stored ⟨b, N, E, n⟩ P x₄.mem := by rw [m₄, m₃, m₂, m₁]; exact hI
    obtain ⟨x₅, e₅, I₅, r₅, f₅⟩ := exec_addPairCode (L := ⟨b, N, E, n⟩)
      (c := (2 * (r.left - 2) + α.toNat, 2 * (r.right - 2) + β.toNat)) x₄
      ((k₄ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans hb)
      ((k₄ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans hN)
      ((k₄ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans hE)
      ((k₄ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans hn) F₄' S₄' haddr hI₄
      hP.gateRows_length hP.eqnRows_length hP.phiRows_length
    dsimp only [Layout.pairAddr, Nat.add_zero] at f₅
    have hP₅ : CodeOK N E n
        (P.addPair (2 * (r.left - 2) + α.toNat, 2 * (r.right - 2) + β.toNat)) := hP.addPair hc'
    have hbit : (r.tt.testBit (idx α β)).toNat < N + 2 :=
      (Bool.toNat_le _).trans_lt (by omega)
    have haddrL : Fits w (b + 5 + 3 * N + E) := haddr.of_le (by omega)
    obtain ⟨x₆, e₆, I₆, r₆, f₆⟩ := exec_deleteGateCode (L := ⟨b, N, E, n⟩) x₅
      ((r₅ _ (by decide)).trans ((k₄ _ (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hb))
      ((r₅ _ (by decide)).trans ((k₄ _ (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hN))
      ((r₅ _ (by decide)).trans ((k₄ _ (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hE))
      ((r₅ _ (by decide)).trans ((k₄ _ (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hv))
      ((r₅ _ (by decide)).trans B₄') ((r₅ _ (by decide)).trans C₄) hGN hbit (by omega) h4 hw
      haddrL I₅ hP₅.gateRows_length hP₅.eqnRows_length (hP₅.fits_tt h4)
      hP₅.eqnRow_lt (hP₅.fits_out hw) (Fits.mono hP₅.gates_lt (by omega))
    dsimp only [Layout.phiAddr, Nat.add_zero] at e₆ I₆ f₆
    have hP₆ : CodeOK N E n ((P.addPair (2 * (r.left - 2) + α.toNat,
        2 * (r.right - 2) + β.toNat)).deleteGate N G (r.tt.testBit (idx α β)).toNat 0) :=
      hP₅.deleteGate hGN hbit (by omega)
    obtain ⟨x₇, e₇, m₇, v₇, r₇⟩ : ∃ y, ExecWithin w (ram[ Reg.passVar ← Reg.tmp₁ ] :
        Code .standard 32) x₆ y 1 ∧ y.mem = x₆.mem ∧ y.regs Reg.passVar = K ∧
        ∀ i : Fin 32, i ≠ Reg.passVar → y.regs i = x₆.regs i := by
      have hT : x₆.regs Reg.tmp₁ = K :=
        (r₆ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans ((r₅ _ (by decide)).trans T₄)
      exact ⟨_, ExecWithin.copy, Data.set_mem .., by simp [hT],
        fun i h₁ => by rw [Data.set_regs, Function.update_of_ne h₁]⟩
    have k₇ : ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.passBase → i ≠ Reg.passLen →
        i ≠ Reg.passVar → i ≠ Reg.passWord → i ≠ Reg.pairFst → i ≠ Reg.pairSnd →
        i ≠ Reg.argA → i ≠ Reg.argB → i ≠ Reg.argC → i ≠ Reg.argD → i ≠ Reg.tmp₁ →
        i ≠ Reg.tmp₂ → x₇.regs i = x.regs i :=
      fun i hi h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ =>
        (r₇ i h₃).trans ((r₆ i hi h₁ h₂ h₄ h₇ h₈ h₁₀).trans ((r₅ i hi).trans
          (k₄ i hi h₇ h₁ h₂ h₈ h₉ h₅ h₆ h₁₁ h₁₀ h₁₂)))
    have hrowK := hP₆.rowLt_getD K
    obtain ⟨x₈, e₈, m₈, b₈, c₈, r₈⟩ := exec_rowLitCode (n := n) x₇
      ((k₇ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hb)
      v₇ hKN h4 hw (haddr.of_le (by omega)) (by rw [m₇]; exact I₆) hP₆.gateRows_length hrowK
    obtain ⟨hl₁, hl₂⟩ := rowLit_lt hrowK
    have k₈ : ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.passBase → i ≠ Reg.passLen →
        i ≠ Reg.passVar → i ≠ Reg.passWord → i ≠ Reg.pairFst → i ≠ Reg.pairSnd →
        i ≠ Reg.argA → i ≠ Reg.argB → i ≠ Reg.argC → i ≠ Reg.argD → i ≠ Reg.tmp₁ →
        i ≠ Reg.tmp₂ → x₈.regs i = x.regs i :=
      fun i hi h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ =>
        (r₈ i hi h₈ h₉).trans (k₇ i hi h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂)
    have haddrL : Fits w (b + 5 + 3 * N + E) := haddr.of_le (by omega)
    obtain ⟨y, ey, Iy, ry, my⟩ := exec_deleteGateCode (L := ⟨b, N, E, n⟩) x₈
      ((k₈ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hb)
      ((k₈ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hN)
      ((k₈ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hE)
      ((r₈ _ (by decide) (by decide) (by decide)).trans v₇) b₈ c₈ hKN hl₁ hl₂ h4 hw
      haddrL (by rw [m₈, m₇]; exact I₆) hP₆.gateRows_length hP₆.eqnRows_length
      (hP₆.fits_tt h4) hP₆.eqnRow_lt (hP₆.fits_out hw) (Fits.mono hP₆.gates_lt (by omega))
    dsimp only [Layout.phiAddr, Nat.add_zero] at ey Iy my
    have hpd : pApplyStep N E P (.pairCreation G) = pDeleteConstraint N
        ((P.addPair (2 * (r.left - 2) + α.toNat, 2 * (r.right - 2) + β.toNat)).deleteGate N G
          (r.tt.testBit (idx α β)).toNat 0) (.inl K) := by
      simp only [pApplyStep, pPairCreation, hr, hl2, hr2, and_self, ↓reduceIte, hK, hα, hβ]
    refine ⟨y, (e₁.seq (ExecWithin.branch_neg hc₁ (ExecWithin.branch_neg hc₂
      (e₂.seq (e₃.seq (ExecWithin.branch_neg hc (e₄.seq (e₅.seq (e₆.seq (e₇.seq
        (e₈.seq ey))))))))))).mono ?_, ?_, fun i hi h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ => ?_,
      fun c' hc' => ?_⟩
    · unfold pairCreationTime; omega
    · rw [hpd]; exact Iy
    · rw [ry i hi h₁ h₂ h₄ h₇ h₈ h₁₀, k₈ i hi h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂]
    · rw [my c' (by omega), m₈, m₇, f₆ c' (by omega),
        f₅ c' (by omega) (by omega), m₄, m₃, m₂, m₁]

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
  by_cases h4 : q / 4 % 2 = 0
  · simp [Nat.testBit_eq_decide_div_mod_eq, h4]
  · have h4' : q / 4 % 2 = 1 := by omega
    by_cases h8 : q / 8 = p
    · simp [Nat.testBit_eq_decide_div_mod_eq, h4', h8]
    · simp [Nat.testBit_eq_decide_div_mod_eq, h4', h8]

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
      (∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.passBase → i ≠ Reg.passLen → i ≠ Reg.passWord →
        i ≠ Reg.argA → i ≠ Reg.argB → i ≠ Reg.argD → y.regs i = y₀.regs i) ∧
      ∀ c, (c < L.base ∨ L.pairAddr P.pairs.length 0 ≤ c) → y.mem c = y₀.mem c :=
  exec_restrictCode y₀ hb hN hE hn hx hla hln hxN haN hln1 h4 hw haddr hI hP.gateRows_length
    hP.eqnRows_length hP.phiRows_length (hP.fits_tt h4) hP.eqnRow_lt (hP.fits_out hw)
    (Fits.mono hP.params_lt (by omega)) hP.phiRow_lt (hP.fits_pairs hw)

/-- The registers from `14` on that `degeneratePairCode` may change. -/
private abbrev dpChanged : List (Fin 32) := [Reg.passBase, Reg.passLen, Reg.passVar,
  Reg.passWord, Reg.eqnIdx, Reg.pairFst, Reg.pairSnd, Reg.argA, Reg.argB, Reg.argC, Reg.argD,
  Reg.tmp₁, Reg.tmp₂]

open Reg in
/-- The first candidate `Reg.wT` of the pair search into `Reg.tmp₂`, `8 N` into `dA`. -/
def pairCandSaveCode : Code .standard 32 := ram[ tmp₂ ← wT; dB ← #3; dA ← argN <<< dB ]

/-- `pairCandSaveCode`: the candidate `Reg.wT` of the pair search into `Reg.tmp₂`, `8 N` into
`dA`. -/
theorem exec_pairCandSaveCode {w N Q : ℕ} (z : Data 32) (hs : z.regs Reg.wT = Q)
    (hN : z.regs Reg.argN = N) (h4 : 4 ≤ w) (h8 : Fits w (8 * N + 1)) :
    ∃ y, ExecWithin w pairCandSaveCode z y 3 ∧ y.mem = z.mem ∧ y.regs Reg.tmp₂ = Q ∧
      y.regs dA = 8 * N ∧ ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.tmp₂ → y.regs i = z.regs i := by
  have hsl : N <<< 3 = 8 * N := by rw [Nat.shiftLeft_eq]; ring
  have h8N : Fits w (8 * N) := h8.of_le (by omega)
  have h3 : Fits w 3 := Fits.mono (by decide : 3 < 2 ^ 4) h4
  refine WP.exists_execWithin ?_
  wram_exec [pairCandSaveCode, hs, hN, hsl, h8N, h3]
  exact ⟨rfl, by wram_simp, by wram_simp, fun i hi h₁ => by
    fin_cases i <;> first | exact absurd hi (by decide) | exact absurd rfl h₁ | wram_simp⟩

open Reg in
/-- The pair lookup for the parameter `Reg.passVar`: the pair search (`pairSearchCode`, with the
parameter in `Reg.argB`), the first candidate saved (`pairCandSaveCode`), then `found` when the
candidate is below `8 N` and nothing otherwise (`keepCode`). -/
def pairLookupCode (found : Code .standard 32) : Code .standard 32 :=
  .seq (.op (.copy Reg.argB Reg.passVar)) (.seq pairSearchCode (.seq pairCandSaveCode
    (.branch (.lt tmp₂ dA) found keepCode)))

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
      (∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.argA → i ≠ Reg.argB → i ≠ Reg.argD →
        i ≠ Reg.passBase → i ≠ Reg.passLen → i ≠ Reg.pairFst → i ≠ Reg.pairSnd →
        i ≠ Reg.tmp₂ → y.regs i = x.regs i) ∧
      (¬ Q < 8 * N → ExecWithin w (pairLookupCode found) x y (8 * N * (12 * k + 32) + 46)) ∧
      (Q < 8 * N → Q / 8 < N ∧ y.regs Reg.pairFst = (pairCode (pairCand p Q)).1 ∧
        y.regs Reg.pairSnd = (pairCode (pairCand p Q)).2 ∧
        ∀ {z : Data 32} {T : ℕ}, ExecWithin w found y z T →
          ExecWithin w (pairLookupCode found) x z (8 * N * (12 * k + 32) + 44 + T)) := by
  obtain ⟨x₁, e₁, m₁, b₁, r₁⟩ : ∃ y, ExecWithin w (.op (.copy Reg.argB Reg.passVar) :
      Code .standard 32) x y 1 ∧ y.mem = x.mem ∧ y.regs Reg.argB = p ∧
      ∀ i : Fin 32, i ≠ Reg.argB → y.regs i = x.regs i :=
    ⟨_, ExecWithin.copy, Data.set_mem .., by simp [hv],
      fun i h₁ => by rw [Data.set_regs, Function.update_of_ne h₁]⟩
  obtain ⟨x₂, e₂, m₂, s₂, f₂, r₂⟩ := exec_pairSearchCode x₁
    ((r₁ _ (by decide)).trans hb) ((r₁ _ (by decide)).trans hN)
    ((r₁ _ (by decide)).trans hE) ((r₁ _ (by decide)).trans hn) b₁ hpN hk h4 h8 haddr
    (by rw [m₁]; exact hI) hpar
  obtain ⟨Q, hQ⟩ : ∃ Q, ((List.range (8 * N)).find? fun q => P.params.testBit (q / 8) &&
      decide (pairCode (pairCand p q) ∈ P.pairs)).getD (8 * N) = Q := ⟨_, rfl⟩
  rw [hQ] at s₂
  have hQle : Q ≤ 8 * N := by rw [← hQ]; exact List.find?_range_getD_le (8 * N) _
  have hpfQ : pFindPair N p P = if Q < 8 * N then some (pairCand p Q) else none := by
    rw [pFindPair_eq_getD, hQ]
  have hN₂ : x₂.regs Reg.argN = N :=
    (r₂ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans ((r₁ _ (by decide)).trans hN)
  obtain ⟨x₃, e₃, m₃, q₃, a₃, r₃⟩ := exec_pairCandSaveCode x₂ s₂ hN₂ h4 h8
  refine ⟨x₃, Q, hQ, hQle, hpfQ, by rw [m₃, m₂, m₁], ?_, q₃, a₃,
    fun i hi h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ => ?_, fun hQ8 => ?_, fun hQ8 => ?_⟩
  · rw [r₃ _ (by decide) (by decide), r₂ _ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]
    exact b₁
  · rw [r₃ i hi h₈, r₂ i hi h₁ h₃ h₄ h₅ h₆ h₇, r₁ i h₂]
  · have hc : ¬ (Cond.lt Reg.tmp₂ dA).Holds x₃ := by rw [Cond.holds_lt, q₃, a₃]; exact hQ8
    exact (e₁.seq (e₂.seq (e₃.seq (ExecWithin.branch_neg hc (exec_keepCode x₃))))).mono
      (by omega)
  · have hc : (Cond.lt Reg.tmp₂ dA).Holds x₃ := by rw [Cond.holds_lt, q₃, a₃]; exact hQ8
    obtain ⟨hf, hs⟩ := f₂ (by rw [s₂]; exact hQ8)
    rw [s₂] at hf hs
    exact ⟨by omega, (r₃ _ (by decide) (by decide)).trans hf,
      (r₃ _ (by decide) (by decide)).trans hs,
      fun h => (e₁.seq (e₂.seq (e₃.seq (ExecWithin.branch_pos hc h)))).mono (by omega)⟩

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
@[expose] def degeneratePairTime (N E n k : ℕ) : ℕ :=
  8 * N * (12 * k + 32) + (N + E) * 61 + 167 * N + 42 * E + 14 * n + 20 * k + 420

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
      ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.pairFst → i ≠ Reg.argD → i ≠ Reg.argA →
        i ≠ Reg.tmp₁ → i ≠ Reg.pairSnd → z'.regs i = z.regs i := by
  have h15 : Fits w 15 := Fits.mono (by decide : 15 < 2 ^ 4) h4
  have h0 : Fits w 0 := h15.of_le (by omega)
  have h1 : Fits w 1 := h15.of_le (by omega)
  have h2 : Fits w 2 := h15.of_le (by omega)
  have h3 : Fits w 3 := h15.of_le (by omega)
  have hsr : ∀ k, Fits w (q >>> k) := fun k =>
    hfq.of_le (Nat.shiftRight_le _ _)
  have hs1 := hsr 1
  have hs2 := hsr 2
  have hq3 : q >>> 3 = q / 8 := by rw [Nat.shiftRight_eq_div_pow]
  have hf8 : Fits w (q / 8) := hfq.of_le (Nat.div_le_self _ _)
  have hq0 : q &&& 1 = (q.testBit 0).toNat := by simpa using Nat.shiftRight_and_one q 0
  have hb : ∀ k, Fits w (q.testBit k).toNat := fun k => h1.of_le (Bool.toNat_le _)
  have hb0 := hb 0
  have hb1 := hb 1
  have hb2 := hb 2
  refine WP.exists_execWithin ?_
  wram_exec [pairCandArgsCode, hq, hC₁, hC₂, hN, hE, h0, h1, h2, h3, hs1, hs2, hq3, hf8, hq0, hb0,
      hb1, hb2,
    hfNE, Nat.shiftRight_and_one]
  exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp, by wram_simp, by wram_simp, by wram_simp [hC₂], fun i hi h₁ h₂ h₃ h₄ h₅ => by
      fin_cases i <;> first | exact absurd hi (by decide) | exact absurd rfl h₁ |
        exact absurd rfl h₂ | exact absurd rfl h₃ | exact absurd rfl h₄ | exact absurd rfl h₅ |
        wram_simp⟩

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
      ∀ i : Fin 32, i ≠ Reg.argD → i ≠ Reg.argA → i ≠ dB → z'.regs i = z.regs i := by
  by_cases hb2 : q.testBit 2 = true
  · have hc : ¬ (Cond.eq d7 d8).Holds z := by
      rw [Cond.holds_eq, h₇, h₈, hb2, Bool.toNat_true]; omega
    by_cases hp : q / 8 = p
    · have hc' : (Cond.eq d4 Reg.passVar).Holds z := by rw [Cond.holds_eq, h₄, hv, hp]
      have e' := exec_keepCode (w := w) z
      refine ⟨z, (ExecWithin.branch_neg hc (ExecWithin.branch_pos hc' e')).mono (by omega), rfl,
        ?_, ?_, fun i _ _ _ => rfl⟩
      · rw [hD]; simp [hb2, hp]
      · rw [hA]; simp [hb2, hp]
    · have hc' : ¬ (Cond.eq d4 Reg.passVar).Holds z := by rw [Cond.holds_eq, h₄, hv]; exact hp
      obtain ⟨z', e', m', D', A', r'⟩ : ∃ y, ExecWithin w dpSwapBits z y 3 ∧ y.mem = z.mem ∧
          y.regs Reg.argD = z.regs Reg.argA ∧ y.regs Reg.argA = z.regs Reg.argD ∧
          ∀ i : Fin 32, i ≠ Reg.argD → i ≠ Reg.argA → i ≠ dB → y.regs i = z.regs i := by
        refine WP.exists_execWithin ?_
        wram_exec [dpSwapBits]
        exact ⟨rfl, by wram_simp, by wram_simp, fun i h₁ h₂ h₃ => by
          fin_cases i <;> first | exact absurd rfl h₁ | exact absurd rfl h₂ |
            exact absurd rfl h₃ | wram_simp⟩
      refine ⟨z', (ExecWithin.branch_neg hc (ExecWithin.branch_neg hc' e')).mono (by omega), m',
        ?_, ?_, r'⟩
      · rw [D', hA]; simp [hb2, hp]
      · rw [A', hD]; simp [hb2, hp]
  · have hb2' : q.testBit 2 = false := by simpa using hb2
    have hc : (Cond.eq d7 d8).Holds z := by rw [Cond.holds_eq, h₇, h₈, hb2', Bool.toNat_false]
    have e' := exec_keepCode (w := w) z
    refine ⟨z, (ExecWithin.branch_pos hc e').mono (by omega), rfl, ?_, ?_, fun i _ _ _ => rfl⟩
    · rw [hD]; simp [hb2']
    · rw [hA]; simp [hb2']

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
  obtain ⟨b, N, E, n⟩ := L
  dsimp only [Layout.eqnAddr, Layout.phiAddr, Layout.pairAddr, Nat.add_zero] at *
  have hpar : Fits w P.params := Fits.mono hP.params_lt (by omega)
  have hgates : Fits w P.gates := Fits.mono hP.gates_lt (by omega)
  have heq := hP.fits_eqn hw
  have hfNE : Fits w (N + E) := haddr.of_le (by omega)
  have hconv : ∀ i : Fin 32, i ≠ Reg.passBase → i ≠ Reg.passLen → i ≠ Reg.passVar →
      i ≠ Reg.passWord → i ≠ Reg.eqnIdx → i ≠ Reg.pairFst → i ≠ Reg.pairSnd → i ≠ Reg.argA →
      i ≠ Reg.argB → i ≠ Reg.argC → i ≠ Reg.argD → i ≠ Reg.tmp₁ → i ≠ Reg.tmp₂ →
      i ∉ dpChanged := fun i h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ => by
    simp [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃]
  -- the pair search
  obtain ⟨x₃, Q, hQ, hQle, hpfQ, m₃, b₃, q₃, -, r₃, hnone, hsome⟩ :=
    exec_pairLookupCode (b := b) (N := N) (E := E) (n := n) (k := P.pairs.length)
      dpFound x hb hN hE hn hv hpN rfl h4 h8 haddr hI hpar
  have K₃ : ∀ i : Fin 32, 14 ≤ i.val → i ∉ dpChanged → x₃.regs i = x.regs i :=
    fun i hi hL => r₃ i hi (ne_of_mem_of_not_mem (by decide) hL).symm
      (ne_of_mem_of_not_mem (by decide) hL).symm
      (ne_of_mem_of_not_mem (by decide) hL).symm (ne_of_mem_of_not_mem (by decide) hL).symm
      (ne_of_mem_of_not_mem (by decide) hL).symm
      (ne_of_mem_of_not_mem (by decide) hL).symm (ne_of_mem_of_not_mem (by decide) hL).symm
      (ne_of_mem_of_not_mem (by decide) hL).symm
  have hI₃ : Stored ⟨b, N, E, n⟩ P x₃.mem := by rw [m₃]; exact hI
  by_cases hQ8 : Q < 8 * N
  swap
  · -- no pair: nothing changes
    have hpf : pFindPair N p P = none := by rw [hpfQ, ite_eq_right hQ8]
    have hpd : pApplyStep N E P (.degeneratePair p) = P := by
      simp only [pApplyStep, pDegeneratePair, hpf]
    refine ⟨x₃, (hnone hQ8).mono (by unfold degeneratePairTime; omega), by rw [hpd]; exact hI₃,
      fun i hi h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ => ?_, fun c _ => by rw [m₃]⟩
    exact K₃ i hi (hconv i h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃)
  -- the pair `pairCand p Q`
  obtain ⟨hQN, -, -, hfound⟩ := hsome hQ8
  have hpf : pFindPair N p P = some (pairCand p Q) := by
    rw [hpfQ, ite_eq_left hQ8]
  obtain ⟨hpart, hpb, hbias⟩ := pairCand_partner p Q
  obtain ⟨x₄, e₄, m₄, c₄, s₄, r₄⟩ := exec_childrenCode x₃
    ((K₃ Reg.base (by decide) (by decide)).trans hb)
    ((K₃ Reg.argN (by decide) (by decide)).trans hN)
    ((K₃ Reg.numE (by decide) (by decide)).trans hE)
    b₃ hpN hw (haddr.of_le (by omega)) hI₃
    hP.gateRows_length hP.eqnRows_length hgates heq
  have K₄ : ∀ i : Fin 32, 14 ≤ i.val → i ∉ dpChanged → x₄.regs i = x.regs i :=
    fun i hi hL => (r₄ i hi (ne_of_mem_of_not_mem (by decide) hL).symm
      (ne_of_mem_of_not_mem (by decide) hL).symm
      (ne_of_mem_of_not_mem (by decide) hL).symm (ne_of_mem_of_not_mem (by decide) hL).symm
      (ne_of_mem_of_not_mem (by decide) hL).symm).trans (K₃ i hi hL)
  have hv₄ : x₄.regs Reg.passVar = p := by
    rw [r₄ Reg.passVar (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      r₃ Reg.passVar (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
        (by decide), hv]
  obtain ⟨x₅, e₅, m₅, d₄₅, f₅, D₅, A₅, d₇₅, d₈₅, t₅, p₅, C₅, S₅, r₅⟩ := exec_pairCandArgsCode x₄
    ((r₄ Reg.tmp₂ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      q₃) c₄ s₄ ((K₄ Reg.argN (by decide) (by decide)).trans hN)
    ((K₄ Reg.numE (by decide) (by decide)).trans hE) (h8.of_le (by omega)) hfNE h4
  obtain ⟨x₆, e₆, m₆, D₆, A₆, r₆⟩ := exec_pairCandSelCode (w := w) x₅ d₄₅ d₇₅ d₈₅
    ((r₅ Reg.passVar (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hv₄) D₅ A₅
  rw [← hpb] at D₆
  rw [← hbias] at A₆
  have K₆ : ∀ i : Fin 32, 14 ≤ i.val → i ∉ dpChanged → x₆.regs i = x.regs i :=
    fun i hi hL => (r₆ i (ne_of_mem_of_not_mem (by decide) hL).symm
      (ne_of_mem_of_not_mem (by decide) hL).symm
      (fun h => by subst h; exact absurd hi (by decide))).trans
      ((r₅ i hi (ne_of_mem_of_not_mem (by decide) hL).symm
        (ne_of_mem_of_not_mem (by decide) hL).symm
        (ne_of_mem_of_not_mem (by decide) hL).symm (ne_of_mem_of_not_mem (by decide) hL).symm
        (ne_of_mem_of_not_mem (by decide) hL).symm).trans (K₄ i hi hL))
  have hdC : x₆.regs dC = N + E := (r₆ dC (by decide) (by decide) (by decide)).trans C₅
  have hS₆ : x₆.regs Reg.wT =
      (((pGetChildren N E p P).map (childCode N)).tail.head?).getD (N + E) :=
    (r₆ Reg.wT (by decide) (by decide) (by decide)).trans S₅
  have hC₆ : x₆.regs Reg.argC =
      (((pGetChildren N E p P).map (childCode N)).head?).getD (N + E) :=
    (r₆ Reg.argC (by decide) (by decide) (by decide)).trans ((r₅ Reg.argC (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)).trans c₄)
  have ht₆ : x₆.regs Reg.tmp₁ =
      (((pGetChildren N E p P).map (childCode N)).head?).getD (N + E) :=
    (r₆ Reg.tmp₁ (by decide) (by decide) (by decide)).trans t₅
  have hp₆ : x₆.regs Reg.pairSnd =
      (((pGetChildren N E p P).map (childCode N)).tail.head?).getD (N + E) :=
    (r₆ Reg.pairSnd (by decide) (by decide) (by decide)).trans p₅
  have hf₆ : x₆.regs Reg.pairFst = Q / 8 :=
    (r₆ Reg.pairFst (by decide) (by decide) (by decide)).trans f₅
  have hv₆ : x₆.regs Reg.passVar = p := (r₆ Reg.passVar (by decide) (by decide) (by decide)).trans
    ((r₅ Reg.passVar (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hv₄)
  have hI₆ : Stored ⟨b, N, E, n⟩ P x₆.mem := by rw [m₆, m₅, m₄]; exact hI₃
  have hgate : ∀ c ∈ pGetChildren N E p P, ∀ J, c = .inl J → J < N := fun c hc J hJ =>
    lt_of_child_inl (hJ ▸ hc)
  have hpre : ∀ {y : Data 32} {T : ℕ}, ExecWithin w (.branch (.eq Reg.argC dC) dpNone
      (.branch (.eq Reg.wT dC) keepCode dpTwo)) x₆ y T →
      ExecWithin w degeneratePairCode x y
        (8 * N * (12 * P.pairs.length + 32) + (N + E) * 61 + T + 100) := fun h =>
    (hfound (e₄.seq (e₅.seq (e₆.seq h)))).mono
      (by omega)
  rcases hL : pGetChildren N E p P with _ | ⟨c₁, _ | ⟨c₂, L'⟩⟩
  · -- no child: fix the partner to its bias
    rw [hL] at hC₆
    simp only [List.map_nil, List.head?_nil, Option.getD_none] at hC₆
    have hc : (Cond.eq Reg.argC dC).Holds x₆ := by rw [Cond.holds_eq, hC₆, hdC]
    obtain ⟨x₇, e₇, m₇, v₇, b₇, c₇, r₇⟩ : ∃ y, ExecWithin w (ram[ Reg.passVar ← Reg.pairFst;
        Reg.argB ← Reg.argD; Reg.argC ← #0 ] : Code .standard 32) x₆ y 3 ∧ y.mem = x₆.mem ∧
        y.regs Reg.passVar = Q / 8 ∧ y.regs Reg.argB = ((pairCand p Q).partnerBias p).toNat ∧
        y.regs Reg.argC = 0 ∧
        ∀ i : Fin 32, i ≠ Reg.passVar → i ≠ Reg.argB → i ≠ Reg.argC → y.regs i = x₆.regs i := by
      have h0 : Fits w 0 := fits_zero w
      refine WP.exists_execWithin ?_
      wram_exec [hf₆, D₆, h0]
      exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, fun i h₁ h₂ h₃ => by
        fin_cases i <;> first | exact absurd rfl h₁ | exact absurd rfl h₂ | exact absurd rfl h₃ |
          wram_simp⟩
    have K₇ : ∀ i : Fin 32, 14 ≤ i.val → i ∉ dpChanged → x₇.regs i = x.regs i :=
      fun i hi hL' => (r₇ i (ne_of_mem_of_not_mem (by decide) hL').symm
        (ne_of_mem_of_not_mem (by decide) hL').symm
        (ne_of_mem_of_not_mem (by decide) hL').symm).trans (K₆ i hi hL')
    have haddrL : Fits w (b + 5 + 3 * N + E + n + 2 * P.pairs.length) := haddr.of_le (by omega)
    obtain ⟨y, ey, Iy, ry, my⟩ := exec_restrictCode_of_codeOK (L := ⟨b, N, E, n⟩) x₇
      ((K₇ Reg.base (by decide) (by decide)).trans hb)
      ((K₇ Reg.argN (by decide) (by decide)).trans hN)
      ((K₇ Reg.numE (by decide) (by decide)).trans hE)
      ((K₇ Reg.numIn (by decide) (by decide)).trans hn) v₇ b₇ c₇ hQN
      ((Bool.toNat_le _).trans_lt (by omega)) (by omega) h4 hw haddrL
      (by rw [m₇]; exact hI₆) hP
    dsimp only [Layout.pairAddr, Nat.add_zero] at ey Iy my
    have hpd : pApplyStep N E P (.degeneratePair p) =
        P.restrictAvoid N (Q / 8) ((pairCand p Q).partnerBias p).toNat 0 := by
      simp only [pApplyStep, pDegeneratePair, hpf, hL, List.length_nil, eq_self, ↓reduceIte,
        hpart]
    refine ⟨y, (hpre (ExecWithin.branch_pos hc (e₇.seq ey))).mono ?_, by rw [hpd]; exact Iy,
      fun i hi h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ => ?_, fun c hc' => ?_⟩
    · unfold degeneratePairTime; omega
    · rw [ry i hi h₁ h₂ h₄ h₈ h₉ h₁₁]
      exact K₇ i hi (hconv i h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃)
    · rw [my c hc', m₇, m₆, m₅, m₄, m₃]
  · -- one child: nothing changes
    have hmem : c₁ ∈ pGetChildren N E p P := by rw [hL]; simp
    have hlt := childCode_lt hmem
    rw [hL] at hC₆ hS₆
    simp only [List.map_cons, List.map_nil, List.head?_cons, Option.getD_some, List.tail_cons,
      List.head?_nil, Option.getD_none] at hC₆ hS₆
    have hc : ¬ (Cond.eq Reg.argC dC).Holds x₆ := by rw [Cond.holds_eq, hC₆, hdC]; omega
    have hc' : (Cond.eq Reg.wT dC).Holds x₆ := by rw [Cond.holds_eq, hS₆, hdC]
    have ey := exec_keepCode (w := w) x₆
    have hpd : pApplyStep N E P (.degeneratePair p) = P := by
      simp only [pApplyStep, pDegeneratePair, hpf, hL, List.length_cons, List.length_nil,
        Nat.add_one_ne_zero, ↓reduceIte]
    refine ⟨x₆, (hpre (ExecWithin.branch_neg hc (ExecWithin.branch_pos hc' ey))).mono
      (by unfold degeneratePairTime; omega), by rw [hpd]; exact hI₆,
      fun i hi h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ => ?_,
      fun c _ => by rw [m₆, m₅, m₄, m₃]⟩
    exact K₆ i hi (hconv i h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃)
  · -- at least two children: fix `p` to its bias and delete both
    have hm₁ : c₁ ∈ pGetChildren N E p P := by rw [hL]; simp
    have hm₂ : c₂ ∈ pGetChildren N E p P := by rw [hL]; simp
    have hl₁ := childCode_lt hm₁
    have hl₂ := childCode_lt hm₂
    rw [hL] at hC₆ hS₆ ht₆ hp₆
    simp only [List.map_cons, List.head?_cons, Option.getD_some,
      List.tail_cons] at hC₆ hS₆ ht₆ hp₆
    have hc : ¬ (Cond.eq Reg.argC dC).Holds x₆ := by rw [Cond.holds_eq, hC₆, hdC]; omega
    have hc' : ¬ (Cond.eq Reg.wT dC).Holds x₆ := by rw [Cond.holds_eq, hS₆, hdC]; omega
    obtain ⟨x₇, e₇, m₇, b₇, c₇, r₇⟩ : ∃ y, ExecWithin w (ram[ Reg.argB ← Reg.argA;
        Reg.argC ← #0 ] : Code .standard 32) x₆ y 2 ∧ y.mem = x₆.mem ∧
        y.regs Reg.argB = ((pairCand p Q).bias p).toNat ∧ y.regs Reg.argC = 0 ∧
        ∀ i : Fin 32, i ≠ Reg.argB → i ≠ Reg.argC → y.regs i = x₆.regs i := by
      have h0 : Fits w 0 := fits_zero w
      refine WP.exists_execWithin ?_
      wram_exec [A₆, h0]
      exact ⟨rfl, by wram_simp, by wram_simp, fun i h₁ h₂ => by
        fin_cases i <;> first | exact absurd rfl h₁ | exact absurd rfl h₂ | wram_simp⟩
    have K₇ : ∀ i : Fin 32, 14 ≤ i.val → i ∉ dpChanged → x₇.regs i = x.regs i :=
      fun i hi hL' => (r₇ i (ne_of_mem_of_not_mem (by decide) hL').symm
        (ne_of_mem_of_not_mem (by decide) hL').symm).trans (K₆ i hi hL')
    have hbN : ((pairCand p Q).bias p).toNat < N + 2 := (Bool.toNat_le _).trans_lt (by omega)
    have haddrL : Fits w (b + 5 + 3 * N + E + n + 2 * P.pairs.length) := haddr.of_le (by omega)
    obtain ⟨x₈, e₈, I₈, r₈, f₈⟩ := exec_restrictCode_of_codeOK (L := ⟨b, N, E, n⟩) x₇
      ((K₇ Reg.base (by decide) (by decide)).trans hb)
      ((K₇ Reg.argN (by decide) (by decide)).trans hN)
      ((K₇ Reg.numE (by decide) (by decide)).trans hE)
      ((K₇ Reg.numIn (by decide) (by decide)).trans hn)
      ((r₇ Reg.passVar (by decide) (by decide)).trans hv₆) b₇ c₇ hpN hbN (by omega) h4 hw
      haddrL (by rw [m₇]; exact hI₆) hP
    dsimp only [Layout.pairAddr, Nat.add_zero] at e₈ I₈ f₈
    have hP₈ := hP.restrictAvoid hpN hbN (by omega : 0 ≤ 1)
    have K₈ : ∀ i : Fin 32, 14 ≤ i.val → i ∉ dpChanged → x₈.regs i = x.regs i :=
      fun i hi hL' => (r₈ i hi (ne_of_mem_of_not_mem (by decide) hL').symm
        (ne_of_mem_of_not_mem (by decide) hL').symm
        (ne_of_mem_of_not_mem (by decide) hL').symm (ne_of_mem_of_not_mem (by decide) hL').symm
        (ne_of_mem_of_not_mem (by decide) hL').symm
        (ne_of_mem_of_not_mem (by decide) hL').symm).trans (K₇ i hi hL')
    have ht₈ : x₈.regs Reg.tmp₁ = childCode N c₁ :=
      (r₈ Reg.tmp₁ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans ((r₇ Reg.tmp₁ (by decide) (by decide)).trans ht₆)
    have hp₈ : x₈.regs Reg.pairSnd = childCode N c₂ :=
      (r₈ Reg.pairSnd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans ((r₇ Reg.pairSnd (by decide) (by decide)).trans hp₆)
    obtain ⟨x₉, e₉, I₉, r₉, f₉⟩ := exec_deleteConstraintCode (L := ⟨b, N, E, n⟩) x₈
      ((K₈ Reg.base (by decide) (by decide)).trans hb)
      ((K₈ Reg.argN (by decide) (by decide)).trans hN)
      ((K₈ Reg.numE (by decide) (by decide)).trans hE) ht₈ hl₁ h4 hw
      (haddr.of_le (by dsimp only [Layout.phiAddr]; omega))
      I₈ hP₈
    dsimp only [Layout.eqnAddr, Layout.phiAddr, Layout.pairAddr, Nat.add_zero] at e₉ I₉ r₉ f₉
    rw [childOfCode_childCode hm₁] at I₉
    have hP₉ := hP₈.pDeleteConstraint (hgate c₁ hm₁)
    have K₉ : ∀ i : Fin 32, 14 ≤ i.val → i ∉ dpChanged → x₉.regs i = x.regs i :=
      fun i hi hL' => (r₉ i hi (ne_of_mem_of_not_mem (by decide) hL').symm
        (ne_of_mem_of_not_mem (by decide) hL').symm
        (ne_of_mem_of_not_mem (by decide) hL').symm (ne_of_mem_of_not_mem (by decide) hL').symm
        (ne_of_mem_of_not_mem (by decide) hL').symm (ne_of_mem_of_not_mem (by decide) hL').symm
        (ne_of_mem_of_not_mem (by decide) hL').symm (ne_of_mem_of_not_mem (by decide) hL').symm
        (ne_of_mem_of_not_mem (by decide) hL').symm
        (ne_of_mem_of_not_mem (by decide) hL').symm).trans (K₈ i hi hL')
    obtain ⟨x₁₀, e₁₀, m₁₀, t₁₀, r₁₀⟩ : ∃ y, ExecWithin w (ram[ Reg.tmp₁ ← Reg.pairSnd ] :
        Code .standard 32) x₉ y 1 ∧ y.mem = x₉.mem ∧ y.regs Reg.tmp₁ = childCode N c₂ ∧
        ∀ i : Fin 32, i ≠ Reg.tmp₁ → y.regs i = x₉.regs i := by
      have h₉ : x₉.regs Reg.pairSnd = childCode N c₂ :=
        (r₉ Reg.pairSnd (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)).trans hp₈
      exact ⟨_, ExecWithin.copy, Data.set_mem .., by simp [h₉],
        fun i h₁ => by rw [Data.set_regs, Function.update_of_ne h₁]⟩
    have K₁₀ : ∀ i : Fin 32, 14 ≤ i.val → i ∉ dpChanged → x₁₀.regs i = x.regs i :=
      fun i hi hL' => (r₁₀ i (ne_of_mem_of_not_mem (by decide) hL').symm).trans (K₉ i hi hL')
    obtain ⟨y, ey, Iy, ry, my⟩ := exec_deleteConstraintCode (L := ⟨b, N, E, n⟩) x₁₀
      ((K₁₀ Reg.base (by decide) (by decide)).trans hb)
      ((K₁₀ Reg.argN (by decide) (by decide)).trans hN)
      ((K₁₀ Reg.numE (by decide) (by decide)).trans hE) t₁₀ hl₂ h4 hw
      (haddr.of_le (by dsimp only [Layout.phiAddr]; omega))
      (by rw [m₁₀]; exact I₉) hP₉
    dsimp only [Layout.eqnAddr, Layout.phiAddr, Layout.pairAddr, Nat.add_zero] at ey Iy ry my
    rw [childOfCode_childCode hm₂] at Iy
    have hpd : pApplyStep N E P (.degeneratePair p) = pDeleteConstraint N (pDeleteConstraint N
        (P.restrictAvoid N p ((pairCand p Q).bias p).toNat 0) c₁) c₂ := by
      simp only [pApplyStep, pDegeneratePair, hpf, hL, List.length_cons, Nat.add_one_ne_zero,
        ↓reduceIte, hbias]
    refine ⟨y, (hpre (ExecWithin.branch_neg hc (ExecWithin.branch_neg hc' (e₇.seq (e₈.seq
      (e₉.seq (e₁₀.seq ey))))))).mono ?_, by rw [hpd]; exact Iy,
      fun i hi h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ => ?_, fun c hc'' => ?_⟩
    · unfold degeneratePairTime deleteConstraintTime pDeleteEqnTime; omega
    · rw [ry i hi h₁ h₂ h₃ h₄ h₈ h₉ h₁₀ h₁₁ h₁₃ h₅]
      exact K₁₀ i hi (hconv i h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃)
    · rw [my c (by omega), m₁₀, f₉ c (by omega), f₈ c hc'', m₇, m₆, m₅, m₄, m₃]

/-! ### Case 4 -/

/-- Deleting a constraint keeps the pair records. -/
private theorem pairs_pDeleteConstraint (N : ℕ) (P : PackedState) (c : ℕ ⊕ ℕ) :
    (pDeleteConstraint N P c).pairs = P.pairs := by
  cases c with
  | inl J => rfl
  | inr e =>
    change (pDeleteEqn N e P).pairs = P.pairs
    unfold pDeleteEqn
    split
    · split <;> rfl
    · rfl

/-- Registers from `14` on, including every register that the pair steps may change: the list
against which the frame steps of `exec_pairInSystemCode` and of the later step files are proved. -/
abbrev pairInSystemChanged : List (Fin 32) := [Reg.passBase, Reg.passLen, Reg.passVar,
  Reg.passWord, Reg.eqnIdx, Reg.argQ, Reg.pairFst, Reg.pairSnd, Reg.argA, Reg.argB, Reg.argC,
  Reg.argD, Reg.tmp₁, Reg.tmp₂]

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
@[expose] def pairInSystemTime (N E n k : ℕ) : ℕ :=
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
  obtain ⟨b, N, E, n⟩ := L
  have htop : Layout.top ⟨b, N, E, n⟩ = b + 5 + 3 * N + E + n + 2 * N := by
    dsimp only [Layout.top]; omega
  rw [htop] at haddr ⊢
  dsimp only [Layout.eqnAddr, Layout.phiAddr, Layout.pairAddr, Nat.add_zero] at *
  have hpar : Fits w P.params := Fits.mono hP.params_lt (by omega)
  have hgates : Fits w P.gates := Fits.mono hP.gates_lt (by omega)
  have heq := hP.fits_eqn hw
  have hfNE : Fits w (N + E) := haddr.of_le (by omega)
  -- the pair search
  obtain ⟨x₃, Q, hQ, hQle, hpfQ, m₃, -, q₃, -, r₃, hnone, hsome⟩ :=
    exec_pairLookupCode (b := b) (N := N) (E := E) (n := n) (k := P.pairs.length)
      c4Found x hb hN hE hn hv hpN rfl h4 h8 (haddr.of_le (by omega)) hI hpar
  have K₃ : ∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged → x₃.regs i = x.regs i :=
    fun i hi hL => r₃ i hi (ne_of_mem_of_not_mem (by decide) hL).symm
      (ne_of_mem_of_not_mem (by decide) hL).symm
      (ne_of_mem_of_not_mem (by decide) hL).symm (ne_of_mem_of_not_mem (by decide) hL).symm
      (ne_of_mem_of_not_mem (by decide) hL).symm
      (ne_of_mem_of_not_mem (by decide) hL).symm (ne_of_mem_of_not_mem (by decide) hL).symm
      (ne_of_mem_of_not_mem (by decide) hL).symm
  have hI₃ : Stored ⟨b, N, E, n⟩ P x₃.mem := by rw [m₃]; exact hI
  -- an unchanged state
  have hkeep : ∀ (y : Data 32), y.mem = x₃.mem → (∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged
      →
      y.regs i = x.regs i) → pApplyStep N E P (.pairInSystem p) = P →
      Stored ⟨b, N, E, n⟩ (pApplyStep N E P (.pairInSystem p)) y.mem ∧
      y.regs Reg.base = b ∧ y.regs Reg.argN = N ∧ y.regs Reg.numE = E ∧ y.regs Reg.numIn = n ∧
      ∀ c, (c < b ∨ b + 5 + 3 * N + E + n + 2 * N + E + N + 1 ≤ c) → y.mem c = x.mem c :=
    fun y my ky hpd => ⟨by rw [hpd, my]; exact hI₃,
      (ky Reg.base (by decide) (by decide)).trans hb,
      (ky Reg.argN (by decide) (by decide)).trans hN,
      (ky Reg.numE (by decide) (by decide)).trans hE,
      (ky Reg.numIn (by decide) (by decide)).trans hn, fun c _ => by rw [my, m₃]⟩
  by_cases hQ8 : Q < 8 * N
  swap
  · -- no pair
    have hpf : pFindPair N p P = none := by rw [hpfQ, ite_eq_right hQ8]
    have hpd : pApplyStep N E P (.pairInSystem p) = P := by
      simp only [pApplyStep, pPairInSystem, hpf]
    exact ⟨x₃, (hnone hQ8).mono (by unfold pairInSystemTime; omega),
      hkeep x₃ rfl (fun i hi hL => K₃ i hi hL) hpd⟩
  -- the pair `pairCand p Q`, its partner `Q / 8` and the bias of the partner
  obtain ⟨hQN, -, -, hfound⟩ := hsome hQ8
  have hpf : pFindPair N p P = some (pairCand p Q) := by
    rw [hpfQ, ite_eq_left hQ8]
  obtain ⟨hpart, hpb, -⟩ := pairCand_partner p Q
  obtain ⟨x₄, e₄, m₄, d₄₄, f₄, D₄, A₄, d₇₄, d₈₄, -, -, -, -, r₄⟩ := exec_pairCandArgsCode x₃ q₃ rfl
      rfl
    ((K₃ Reg.argN (by decide) (by decide)).trans hN)
    ((K₃ Reg.numE (by decide) (by decide)).trans hE) (h8.of_le (by omega)) hfNE h4
  have hv₃ : x₃.regs Reg.passVar = p :=
    (r₃ Reg.passVar (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
      (by decide)).trans hv
  obtain ⟨x₅, e₅, m₅, D₅, -, r₅⟩ := exec_pairCandSelCode (w := w) x₄ d₄₄ d₇₄ d₈₄
    ((r₄ Reg.passVar (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hv₃) D₄ A₄
  rw [← hpb] at D₅
  have K₅ : ∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged → x₅.regs i = x.regs i :=
    fun i hi hL => (r₅ i (ne_of_mem_of_not_mem (by decide) hL).symm
      (ne_of_mem_of_not_mem (by decide) hL).symm
      (fun h => by subst h; exact absurd hi (by decide))).trans
      ((r₄ i hi (ne_of_mem_of_not_mem (by decide) hL).symm
        (ne_of_mem_of_not_mem (by decide) hL).symm
        (ne_of_mem_of_not_mem (by decide) hL).symm (ne_of_mem_of_not_mem (by decide) hL).symm
        (ne_of_mem_of_not_mem (by decide) hL).symm).trans (K₃ i hi hL))
  have hf₅ : x₅.regs Reg.pairFst = Q / 8 :=
    (r₅ Reg.pairFst (by decide) (by decide) (by decide)).trans f₄
  have hv₅ : x₅.regs Reg.passVar = p :=
    (r₅ Reg.passVar (by decide) (by decide) (by decide)).trans
      ((r₄ Reg.passVar (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hv₃)
  have hI₅ : Stored ⟨b, N, E, n⟩ P x₅.mem := by rw [m₅, m₄]; exact hI₃
  -- the first children of the partner and of `p`
  obtain ⟨x₆, e₆, m₆, t₆, b₆, r₆⟩ : ∃ y, ExecWithin w (ram[ Reg.tmp₂ ← Reg.argD;
      Reg.argB ← Reg.pairFst ] : Code .standard 32) x₅ y 2 ∧ y.mem = x₅.mem ∧
      y.regs Reg.tmp₂ = ((pairCand p Q).partnerBias p).toNat ∧ y.regs Reg.argB = Q / 8 ∧
      ∀ i : Fin 32, i ≠ Reg.tmp₂ → i ≠ Reg.argB → y.regs i = x₅.regs i := by
    refine WP.exists_execWithin ?_
    wram_exec [D₅, hf₅]
    exact ⟨rfl, by wram_simp, by wram_simp, fun i h₁ h₂ => by
      fin_cases i <;> first | exact absurd rfl h₁ | exact absurd rfl h₂ | wram_simp⟩
  have K₆ : ∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged → x₆.regs i = x.regs i :=
    fun i hi hL => (r₆ i (ne_of_mem_of_not_mem (by decide) hL).symm
      (ne_of_mem_of_not_mem (by decide) hL).symm).trans (K₅ i hi hL)
  obtain ⟨x₇, e₇, m₇, c₇, -, r₇⟩ := exec_childrenCode x₆
    ((K₆ Reg.base (by decide) (by decide)).trans hb)
    ((K₆ Reg.argN (by decide) (by decide)).trans hN)
    ((K₆ Reg.numE (by decide) (by decide)).trans hE) b₆ hQN hw (haddr.of_le (by omega))
    (by rw [m₆]; exact hI₅) hP.gateRows_length hP.eqnRows_length hgates heq
  have K₇ : ∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged → x₇.regs i = x.regs i :=
    fun i hi hL => (r₇ i hi (ne_of_mem_of_not_mem (by decide) hL).symm
      (ne_of_mem_of_not_mem (by decide) hL).symm
      (ne_of_mem_of_not_mem (by decide) hL).symm (ne_of_mem_of_not_mem (by decide) hL).symm
      (ne_of_mem_of_not_mem (by decide) hL).symm).trans (K₆ i hi hL)
  obtain ⟨x₈, e₈, m₈, t₈, b₈, r₈⟩ : ∃ y, ExecWithin w (ram[ Reg.tmp₁ ← Reg.argC;
      Reg.argB ← Reg.passVar ] : Code .standard 32) x₇ y 2 ∧ y.mem = x₇.mem ∧
      y.regs Reg.tmp₁ =
        (((pGetChildren N E (Q / 8) P).map (childCode N)).head?).getD (N + E) ∧
      y.regs Reg.argB = p ∧ ∀ i : Fin 32, i ≠ Reg.tmp₁ → i ≠ Reg.argB → y.regs i = x₇.regs i := by
    have hv₇ : x₇.regs Reg.passVar = p :=
      (r₇ Reg.passVar (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans ((r₆ Reg.passVar (by decide) (by decide)).trans hv₅)
    refine WP.exists_execWithin ?_
    wram_exec [c₇, hv₇]
    exact ⟨rfl, by wram_simp, by wram_simp, fun i h₁ h₂ => by
      fin_cases i <;> first | exact absurd rfl h₁ | exact absurd rfl h₂ | wram_simp⟩
  have K₈ : ∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged → x₈.regs i = x.regs i :=
    fun i hi hL => (r₈ i (ne_of_mem_of_not_mem (by decide) hL).symm
      (ne_of_mem_of_not_mem (by decide) hL).symm).trans (K₇ i hi hL)
  obtain ⟨x₉, e₉, m₉, c₉, -, r₉⟩ := exec_childrenCode x₈
    ((K₈ Reg.base (by decide) (by decide)).trans hb)
    ((K₈ Reg.argN (by decide) (by decide)).trans hN)
    ((K₈ Reg.numE (by decide) (by decide)).trans hE) b₈ hpN hw (haddr.of_le (by omega))
    (by rw [m₈, m₇, m₆]; exact hI₅) hP.gateRows_length hP.eqnRows_length hgates heq
  obtain ⟨x₁₀, e₁₀, m₁₀, p₁₀, d₁₀, r₁₀⟩ : ∃ y, ExecWithin w (ram[ Reg.pairSnd ← Reg.argC;
      dC ← Reg.argN + Reg.numE ] : Code .standard 32) x₉ y 2 ∧ y.mem = x₉.mem ∧
      y.regs Reg.pairSnd = (((pGetChildren N E p P).map (childCode N)).head?).getD (N + E) ∧
      y.regs dC = N + E ∧
      ∀ i : Fin 32, i ≠ Reg.pairSnd → i ≠ dC → y.regs i = x₉.regs i := by
    have hN₉ : x₉.regs Reg.argN = N :=
      (r₉ Reg.argN (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans ((K₈ Reg.argN (by decide) (by decide)).trans hN)
    have hE₉ : x₉.regs Reg.numE = E :=
      (r₉ Reg.numE (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans ((K₈ Reg.numE (by decide) (by decide)).trans hE)
    refine WP.exists_execWithin ?_
    wram_exec [c₉, hN₉, hE₉, hfNE]
    exact ⟨rfl, by wram_simp, by wram_simp, fun i h₁ h₂ => by
      fin_cases i <;> first | exact absurd rfl h₁ | exact absurd rfl h₂ | wram_simp⟩
  have K₁₀ : ∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged → x₁₀.regs i = x.regs i :=
    fun i hi hL => (r₁₀ i (ne_of_mem_of_not_mem (by decide) hL).symm
      (fun h => by subst h; exact absurd hi (by decide))).trans
      ((r₉ i hi (ne_of_mem_of_not_mem (by decide) hL).symm
        (ne_of_mem_of_not_mem (by decide) hL).symm
        (ne_of_mem_of_not_mem (by decide) hL).symm (ne_of_mem_of_not_mem (by decide) hL).symm
        (ne_of_mem_of_not_mem (by decide) hL).symm).trans (K₈ i hi hL))
  have ht₁₀ : x₁₀.regs Reg.tmp₁ =
      (((pGetChildren N E (Q / 8) P).map (childCode N)).head?).getD (N + E) :=
    (r₁₀ Reg.tmp₁ (by decide) (by decide)).trans ((r₉ Reg.tmp₁ (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).trans t₈)
  have hN₁₀ : x₁₀.regs Reg.argN = N := (K₁₀ Reg.argN (by decide) (by decide)).trans hN
  have hI₁₀ : Stored ⟨b, N, E, n⟩ P x₁₀.mem := by rw [m₁₀, m₉, m₈, m₇, m₆]; exact hI₅
  have hpre : ∀ {y : Data 32} {T : ℕ}, ExecWithin w (.branch (.eq Reg.tmp₁ dC) keepCode
      (.branch (.lt Reg.pairSnd Reg.argN) keepCode (.branch (.eq Reg.pairSnd dC) keepCode c4Del)))
      x₁₀ y T → ExecWithin w pairInSystemCode x y
        (8 * N * (12 * P.pairs.length + 32) + 2 * ((N + E) * 61) + T + 120) := fun h =>
    (hfound (e₄.seq (e₅.seq ((e₆.seq (e₇.seq (e₈.seq (e₉.seq e₁₀)))).seq h)))).mono
      (by omega)
  rcases hLr : pGetChildren N E (Q / 8) P with _ | ⟨Hr, Lr⟩
  · -- the partner has no child
    rw [hLr] at ht₁₀
    simp only [List.map_nil, List.head?_nil, Option.getD_none] at ht₁₀
    have hc : (Cond.eq Reg.tmp₁ dC).Holds x₁₀ := by rw [Cond.holds_eq, ht₁₀, d₁₀]
    have ey := exec_keepCode (w := w) x₁₀
    have hpd : pApplyStep N E P (.pairInSystem p) = P := by
      simp only [pApplyStep, pPairInSystem, hpf, hpart, hLr]
    exact ⟨x₁₀, (hpre (ExecWithin.branch_pos hc ey)).mono (by unfold pairInSystemTime; omega),
      hkeep x₁₀ (by rw [m₁₀, m₉, m₈, m₇, m₆, m₅, m₄])
        (fun i hi hL => K₁₀ i hi hL) hpd⟩
  have hmr : Hr ∈ pGetChildren N E (Q / 8) P := by rw [hLr]; simp
  have hlr := childCode_lt hmr
  rw [hLr] at ht₁₀
  simp only [List.map_cons, List.head?_cons, Option.getD_some] at ht₁₀
  have hc₁ : ¬ (Cond.eq Reg.tmp₁ dC).Holds x₁₀ := by rw [Cond.holds_eq, ht₁₀, d₁₀]; omega
  have hpre₁ : ∀ {y : Data 32} {T : ℕ}, ExecWithin w (.branch (.lt Reg.pairSnd Reg.argN) keepCode
      (.branch (.eq Reg.pairSnd dC) keepCode c4Del)) x₁₀ y T → ExecWithin w pairInSystemCode x y
        (8 * N * (12 * P.pairs.length + 32) + 2 * ((N + E) * 61) + T + 122) := fun h =>
    (hpre (ExecWithin.branch_neg hc₁ h)).mono (by omega)
  have hkeep₁ : pApplyStep N E P (.pairInSystem p) = P → ∀ (T : ℕ),
      (∀ z, ExecWithin w keepCode x₁₀ z 1 → ExecWithin w (.branch
          (.lt Reg.pairSnd Reg.argN) keepCode
        (.branch (.eq Reg.pairSnd dC) keepCode c4Del)) x₁₀ z T) → T ≤ 4 →
      ∃ y, ExecWithin w pairInSystemCode x y (pairInSystemTime N E n P.pairs.length) ∧
        Stored ⟨b, N, E, n⟩ (pApplyStep N E P (.pairInSystem p)) y.mem ∧
        y.regs Reg.base = b ∧ y.regs Reg.argN = N ∧ y.regs Reg.numE = E ∧
        y.regs Reg.numIn = n ∧
        ∀ c, (c < b ∨ b + 5 + 3 * N + E + n + 2 * N + E + N + 1 ≤ c) → y.mem c = x.mem c := by
    intro hpd T hcode hT
    have ey := exec_keepCode (w := w) x₁₀
    exact ⟨x₁₀, (hpre₁ (hcode x₁₀ ey)).mono (by unfold pairInSystemTime; omega),
      hkeep x₁₀ (by rw [m₁₀, m₉, m₈, m₇, m₆, m₅, m₄])
        (fun i hi hL => K₁₀ i hi hL) hpd⟩
  rcases hLp : pGetChildren N E p P with _ | ⟨K, Lp⟩
  · -- `p` has no child
    rw [hLp] at p₁₀
    simp only [List.map_nil, List.head?_nil, Option.getD_none] at p₁₀
    have hc₂ : ¬ (Cond.lt Reg.pairSnd Reg.argN).Holds x₁₀ := by
      rw [Cond.holds_lt, p₁₀, hN₁₀]; omega
    have hc₃ : (Cond.eq Reg.pairSnd dC).Holds x₁₀ := by rw [Cond.holds_eq, p₁₀, d₁₀]
    exact hkeep₁ (by simp only [pApplyStep, pPairInSystem, hpf, hpart, hLr, hLp]) 4
      (fun z ez => ExecWithin.branch_neg hc₂ (ExecWithin.branch_pos hc₃ ez)) le_rfl
  have hmp : K ∈ pGetChildren N E p P := by rw [hLp]; simp
  have hlp := childCode_lt hmp
  rw [hLp] at p₁₀
  simp only [List.map_cons, List.head?_cons, Option.getD_some] at p₁₀
  cases K with
  | inl J =>
    -- the first child of `p` is a gate
    have hJN : J < N := lt_of_child_inl hmp
    have hc₂ : (Cond.lt Reg.pairSnd Reg.argN).Holds x₁₀ := by
      rw [Cond.holds_lt, p₁₀, hN₁₀]; exact hJN
    exact hkeep₁ (by simp only [pApplyStep, pPairInSystem, hpf, hpart, hLr, hLp]) 2
      (fun z ez => ExecWithin.branch_pos hc₂ ez) (by omega)
  | inr e =>
    -- the first child of `p` is the equation `e`
    have heE : e < E := by change N + e < N + E at hlp; omega
    have hc₂ : ¬ (Cond.lt Reg.pairSnd Reg.argN).Holds x₁₀ := by
      rw [Cond.holds_lt, p₁₀, hN₁₀]; change ¬ N + e < N; omega
    have hc₃ : ¬ (Cond.eq Reg.pairSnd dC).Holds x₁₀ := by
      rw [Cond.holds_eq, p₁₀, d₁₀]; change ¬ N + e = N + E; omega
    have hbN : ((pairCand p Q).partnerBias p).toNat < N + 2 :=
      (Bool.toNat_le _).trans_lt (by omega)
    obtain ⟨x₁₁, e₁₁, m₁₁, q₁₁, v₁₁, b₁₁, c₁₁, r₁₁⟩ : ∃ y, ExecWithin w (ram[
        Reg.argQ ← Reg.passVar; Reg.passVar ← Reg.pairFst; Reg.argB ← Reg.tmp₂;
        Reg.argC ← #0 ] : Code .standard 32) x₁₀ y 4 ∧ y.mem = x₁₀.mem ∧
        y.regs Reg.argQ = p ∧ y.regs Reg.passVar = Q / 8 ∧
        y.regs Reg.argB = ((pairCand p Q).partnerBias p).toNat ∧ y.regs Reg.argC = 0 ∧
        ∀ i : Fin 32, i ≠ Reg.argQ → i ≠ Reg.passVar → i ≠ Reg.argB → i ≠ Reg.argC →
          y.regs i = x₁₀.regs i := by
      have hv' : x₁₀.regs Reg.passVar = p :=
        (r₁₀ Reg.passVar (by decide) (by decide)).trans ((r₉ Reg.passVar (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)).trans ((r₈ Reg.passVar (by decide)
            (by decide)).trans ((r₇ Reg.passVar (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide)).trans ((r₆ Reg.passVar (by decide) (by decide)).trans
                hv₅))))
      have hf' : x₁₀.regs Reg.pairFst = Q / 8 :=
        (r₁₀ Reg.pairFst (by decide) (by decide)).trans ((r₉ Reg.pairFst (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)).trans ((r₈ Reg.pairFst (by decide)
            (by decide)).trans ((r₇ Reg.pairFst (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide)).trans ((r₆ Reg.pairFst (by decide) (by decide)).trans
                hf₅))))
      have ht' : x₁₀.regs Reg.tmp₂ = ((pairCand p Q).partnerBias p).toNat :=
        (r₁₀ Reg.tmp₂ (by decide) (by decide)).trans ((r₉ Reg.tmp₂ (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)).trans ((r₈ Reg.tmp₂ (by decide)
            (by decide)).trans ((r₇ Reg.tmp₂ (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide)).trans t₆)))
      have h0 : Fits w 0 := fits_zero w
      refine WP.exists_execWithin ?_
      wram_exec [hv', hf', ht', h0]
      exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
        fun i h₁ h₂ h₃ h₄ => by
          fin_cases i <;> first | exact absurd rfl h₁ | exact absurd rfl h₂ |
            exact absurd rfl h₃ | exact absurd rfl h₄ | wram_simp⟩
    have K₁₁ : ∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged → x₁₁.regs i = x.regs i :=
      fun i hi hL => (r₁₁ i (ne_of_mem_of_not_mem (by decide) hL).symm
        (ne_of_mem_of_not_mem (by decide) hL).symm
        (ne_of_mem_of_not_mem (by decide) hL).symm
        (ne_of_mem_of_not_mem (by decide) hL).symm).trans (K₁₀ i hi hL)
    have haddrL : Fits w (b + 5 + 3 * N + E + n + 2 * P.pairs.length) := haddr.of_le (by omega)
    obtain ⟨x₁₂, e₁₂, I₁₂, r₁₂, f₁₂⟩ := exec_restrictCode_of_codeOK (L := ⟨b, N, E, n⟩) x₁₁
      ((K₁₁ Reg.base (by decide) (by decide)).trans hb)
      ((K₁₁ Reg.argN (by decide) (by decide)).trans hN)
      ((K₁₁ Reg.numE (by decide) (by decide)).trans hE)
      ((K₁₁ Reg.numIn (by decide) (by decide)).trans hn) v₁₁ b₁₁ c₁₁ hQN hbN (by omega) h4 hw
      haddrL (by rw [m₁₁]; exact hI₁₀) hP
    dsimp only [Layout.pairAddr, Nat.add_zero] at e₁₂ I₁₂ f₁₂
    have hPr := hP.restrictAvoid hQN hbN (by omega : 0 ≤ 1)
    have K₁₂ : ∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged → x₁₂.regs i = x.regs i :=
      fun i hi hL => (r₁₂ i hi (ne_of_mem_of_not_mem (by decide) hL).symm
        (ne_of_mem_of_not_mem (by decide) hL).symm
        (ne_of_mem_of_not_mem (by decide) hL).symm (ne_of_mem_of_not_mem (by decide) hL).symm
        (ne_of_mem_of_not_mem (by decide) hL).symm
        (ne_of_mem_of_not_mem (by decide) hL).symm).trans (K₁₁ i hi hL)
    have ht₁₂ : x₁₂.regs Reg.tmp₁ = childCode N Hr :=
      (r₁₂ Reg.tmp₁ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans ((r₁₁ Reg.tmp₁ (by decide) (by decide) (by decide)
          (by decide)).trans ht₁₀)
    obtain ⟨x₁₃, e₁₃, I₁₃, r₁₃, f₁₃⟩ := exec_deleteConstraintCode (L := ⟨b, N, E, n⟩) x₁₂
      ((K₁₂ Reg.base (by decide) (by decide)).trans hb)
      ((K₁₂ Reg.argN (by decide) (by decide)).trans hN)
      ((K₁₂ Reg.numE (by decide) (by decide)).trans hE) ht₁₂ hlr h4 hw
      (haddr.of_le (by dsimp only [Layout.phiAddr]; omega))
      I₁₂ hPr
    dsimp only [Layout.eqnAddr, Layout.phiAddr, Layout.pairAddr, Nat.add_zero] at e₁₃ I₁₃ r₁₃ f₁₃
    rw [childOfCode_childCode hmr] at I₁₃
    have hP₁ := hPr.pDeleteConstraint (fun J (hJ : Hr = .inl J) => lt_of_child_inl (hJ ▸ hmr))
    have hk₁ : (pDeleteConstraint N (P.restrictAvoid N (Q / 8)
        ((pairCand p Q).partnerBias p).toNat 0) Hr).pairs.length ≤ N := by
      rw [pairs_pDeleteConstraint]
      exact (List.length_filter_le _ _).trans hk
    have K₁₃ : ∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged → x₁₃.regs i = x.regs i :=
      fun i hi hL => (r₁₃ i hi (ne_of_mem_of_not_mem (by decide) hL).symm
        (ne_of_mem_of_not_mem (by decide) hL).symm
        (ne_of_mem_of_not_mem (by decide) hL).symm (ne_of_mem_of_not_mem (by decide) hL).symm
        (ne_of_mem_of_not_mem (by decide) hL).symm (ne_of_mem_of_not_mem (by decide) hL).symm
        (ne_of_mem_of_not_mem (by decide) hL).symm (ne_of_mem_of_not_mem (by decide) hL).symm
        (ne_of_mem_of_not_mem (by decide) hL).symm
        (ne_of_mem_of_not_mem (by decide) hL).symm).trans (K₁₂ i hi hL)
    obtain ⟨x₁₄, e₁₄, m₁₄, v₁₄, b₁₄, r₁₄⟩ : ∃ y, ExecWithin w (ram[ Reg.passVar ← Reg.argQ;
        Reg.argB ← Reg.argQ ] : Code .standard 32) x₁₃ y 2 ∧ y.mem = x₁₃.mem ∧
        y.regs Reg.passVar = p ∧ y.regs Reg.argB = p ∧
        ∀ i : Fin 32, i ≠ Reg.passVar → i ≠ Reg.argB → y.regs i = x₁₃.regs i := by
      have hq' : x₁₃.regs Reg.argQ = p :=
        (r₁₃ Reg.argQ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          ((r₁₂ Reg.argQ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)).trans q₁₁)
      refine WP.exists_execWithin ?_
      wram_exec [hq']
      exact ⟨rfl, by wram_simp, by wram_simp, fun i h₁ h₂ => by
        fin_cases i <;> first | exact absurd rfl h₁ | exact absurd rfl h₂ | wram_simp⟩
    have K₁₄ : ∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged → x₁₄.regs i = x.regs i :=
      fun i hi hL => (r₁₄ i (ne_of_mem_of_not_mem (by decide) hL).symm
        (ne_of_mem_of_not_mem (by decide) hL).symm).trans (K₁₃ i hi hL)
    obtain ⟨x₁₅, e₁₅, m₁₅, c₁₅, -, r₁₅⟩ := exec_childrenCode x₁₄
      ((K₁₄ Reg.base (by decide) (by decide)).trans hb)
      ((K₁₄ Reg.argN (by decide) (by decide)).trans hN)
      ((K₁₄ Reg.numE (by decide) (by decide)).trans hE) b₁₄ hpN hw (haddr.of_le (by omega))
      (by rw [m₁₄]; exact I₁₃) hP₁.gateRows_length hP₁.eqnRows_length
      (Fits.mono hP₁.gates_lt (by omega)) (hP₁.fits_eqn hw)
    obtain ⟨x₁₆, e₁₆, m₁₆, d₁₆, r₁₆⟩ : ∃ y, ExecWithin w (ram[ dC ← Reg.argN + Reg.numE ] :
        Code .standard 32) x₁₅ y 1 ∧ y.mem = x₁₅.mem ∧ y.regs dC = N + E ∧
        ∀ i : Fin 32, i ≠ dC → y.regs i = x₁₅.regs i := by
      have hN' : x₁₅.regs Reg.argN = N :=
        (r₁₅ Reg.argN (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans ((K₁₄ Reg.argN (by decide) (by decide)).trans hN)
      have hE' : x₁₅.regs Reg.numE = E :=
        (r₁₅ Reg.numE (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans ((K₁₄ Reg.numE (by decide) (by decide)).trans hE)
      refine WP.exists_execWithin ?_
      wram_exec [hN', hE', hfNE]
      exact ⟨rfl, by wram_simp, fun i h₁ => by
        fin_cases i <;> first | exact absurd rfl h₁ | wram_simp⟩
    have K₁₆ : ∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged → x₁₆.regs i = x.regs i :=
      fun i hi hL => (r₁₆ i (fun h => by subst h; exact absurd hi (by decide))).trans
        ((r₁₅ i hi (ne_of_mem_of_not_mem (by decide) hL).symm
          (ne_of_mem_of_not_mem (by decide) hL).symm
          (ne_of_mem_of_not_mem (by decide) hL).symm (ne_of_mem_of_not_mem (by decide) hL).symm
          (ne_of_mem_of_not_mem (by decide) hL).symm).trans (K₁₄ i hi hL))
    have hC₁₆ := (r₁₆ Reg.argC (by decide)).trans c₁₅
    have hI₁₆ : Stored ⟨b, N, E, n⟩ (pDeleteConstraint N (P.restrictAvoid N (Q / 8)
        ((pairCand p Q).partnerBias p).toNat 0) Hr) x₁₆.mem := by
      rw [m₁₆, m₁₅, m₁₄]; exact I₁₃
    have hmem₁₆ : ∀ c, (c < b ∨ b + 5 + 3 * N + E + n + 2 * N + E + N + 1 ≤ c) →
        x₁₆.mem c = x.mem c := fun c hc => by
      rw [m₁₆, m₁₅, m₁₄, f₁₃ c (by omega), f₁₂ c (by omega), m₁₁, m₁₀, m₉, m₈, m₇, m₆, m₅, m₄,
        m₃]
    have hdel : ∀ {y : Data 32} {T : ℕ}, ExecWithin w (.branch (.eq Reg.argC dC) keepCode
        (.seq (ram[ Reg.eqnIdx ← Reg.pairSnd - Reg.argN ]) pUnitDeleteCode)) x₁₆ y T →
        ExecWithin w pairInSystemCode x y
          (8 * N * (12 * P.pairs.length + 32) + 2 * ((N + E) * 61) + 126 + (4 +
            ((37 * N + 14 * E + 14 * n + 20 * P.pairs.length + 93) + (deleteConstraintTime N E +
              (2 + (((N + E) * 61 + 21) + (1 + T))))))) := fun h =>
      (hpre₁ (ExecWithin.branch_neg hc₂ (ExecWithin.branch_neg hc₃ (e₁₁.seq (e₁₂.seq (e₁₃.seq
        (e₁₄.seq (e₁₅.seq (e₁₆.seq h))))))))).mono (by omega)
    rcases hL₁ : pGetChildren N E p (pDeleteConstraint N (P.restrictAvoid N (Q / 8)
        ((pairCand p Q).partnerBias p).toNat 0) Hr) with _ | ⟨K₁, L₁⟩
    · -- `p` has no child left
      rw [hL₁] at hC₁₆
      simp only [List.map_nil, List.head?_nil, Option.getD_none] at hC₁₆
      have hc₄ : (Cond.eq Reg.argC dC).Holds x₁₆ := by rw [Cond.holds_eq, hC₁₆, d₁₆]
      have ey := exec_keepCode (w := w) x₁₆
      have hpd : pApplyStep N E P (.pairInSystem p) = pDeleteConstraint N
          (P.restrictAvoid N (Q / 8) ((pairCand p Q).partnerBias p).toNat 0) Hr := by
        simp only [pApplyStep, pPairInSystem, hpf, hpart, hLr, hLp, hL₁, List.length_nil,
          eq_self, ↓reduceIte]
      refine ⟨x₁₆, (hdel (ExecWithin.branch_pos hc₄ ey)).mono ?_, by rw [hpd]; exact hI₁₆,
        (K₁₆ Reg.base (by decide) (by decide)).trans hb,
        (K₁₆ Reg.argN (by decide) (by decide)).trans hN,
        (K₁₆ Reg.numE (by decide) (by decide)).trans hE,
        (K₁₆ Reg.numIn (by decide) (by decide)).trans hn,
        fun c hc => hmem₁₆ c hc⟩
      unfold pairInSystemTime deleteConstraintTime pDeleteEqnTime
      omega
    · -- unit deletion of `p` through `e`
      have hm₁ : K₁ ∈ pGetChildren N E p (pDeleteConstraint N (P.restrictAvoid N (Q / 8)
          ((pairCand p Q).partnerBias p).toNat 0) Hr) := by rw [hL₁]; simp
      have hl₁ := childCode_lt hm₁
      rw [hL₁] at hC₁₆
      simp only [List.map_cons, List.head?_cons, Option.getD_some] at hC₁₆
      have hc₄ : ¬ (Cond.eq Reg.argC dC).Holds x₁₆ := by rw [Cond.holds_eq, hC₁₆, d₁₆]; omega
      obtain ⟨x₁₇, e₁₇, m₁₇, q₁₇, r₁₇⟩ : ∃ y, ExecWithin w (ram[
          Reg.eqnIdx ← Reg.pairSnd - Reg.argN ] : Code .standard 32) x₁₆ y 1 ∧
          y.mem = x₁₆.mem ∧ y.regs Reg.eqnIdx = e ∧
          ∀ i : Fin 32, i ≠ Reg.eqnIdx → y.regs i = x₁₆.regs i := by
        have hs' : x₁₆.regs Reg.pairSnd = N + e :=
          (r₁₆ Reg.pairSnd (by decide)).trans ((r₁₅ Reg.pairSnd (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)).trans ((r₁₄ Reg.pairSnd (by decide)
              (by decide)).trans ((r₁₃ Reg.pairSnd (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide)).trans ((r₁₂ Reg.pairSnd (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                  ((r₁₁ Reg.pairSnd (by decide) (by decide) (by decide) (by decide)).trans
                    p₁₀)))))
        have hN' : x₁₆.regs Reg.argN = N := (K₁₆ Reg.argN (by decide) (by decide)).trans hN
        have hfe : Fits w e := hfNE.of_le (by omega)
        have hfs : N + e - N = e := by omega
        refine WP.exists_execWithin ?_
        wram_exec [hs', hN', hfe, hfs]
        exact ⟨rfl, by wram_simp, fun i h₁ => by
          fin_cases i <;> first | exact absurd rfl h₁ | wram_simp⟩
      have K₁₇ : ∀ i : Fin 32, 14 ≤ i.val → i ∉ pairInSystemChanged → x₁₇.regs i = x.regs i :=
        fun i hi hL => (r₁₇ i (ne_of_mem_of_not_mem (by decide) hL).symm).trans (K₁₆ i hi hL)
      obtain ⟨y, ey, Iy, ry, my⟩ := exec_pUnitDeleteCode (L := ⟨b, N, E, n⟩) x₁₇
        ((K₁₇ Reg.base (by decide) (by decide)).trans hb)
        ((K₁₇ Reg.argN (by decide) (by decide)).trans hN)
        ((K₁₇ Reg.numE (by decide) (by decide)).trans hE)
        ((K₁₇ Reg.numIn (by decide) (by decide)).trans hn)
        ((r₁₇ Reg.passVar (by decide)).trans ((r₁₆ Reg.passVar (by decide)).trans
          ((r₁₅ Reg.passVar (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)).trans v₁₄))) q₁₇ hpN heE hw (htop ▸ haddr) (by rw [m₁₇]; exact hI₁₆) hP₁
            hk₁
      dsimp only [Layout.eqnAddr, Layout.phiAddr, Layout.pairAddr, Nat.add_zero] at ey Iy ry my
      rw [htop] at my
      have hpd : pApplyStep N E P (.pairInSystem p) = pApplyStep N E (pDeleteConstraint N
          (P.restrictAvoid N (Q / 8) ((pairCand p Q).partnerBias p).toNat 0) Hr)
          (.deleteUnitParam p e) := by
        simp only [pApplyStep, pPairInSystem, hpf, hpart, hLr, hLp, hL₁, List.length_cons,
          Nat.add_one_ne_zero, ↓reduceIte]
      refine ⟨y, (hdel (ExecWithin.branch_neg hc₄ (e₁₇.seq ey))).mono ?_,
        by rw [hpd]; exact Iy,
        (ry _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)).trans
          ((K₁₇ Reg.base (by decide) (by decide)).trans hb),
        (ry _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)).trans
          ((K₁₇ Reg.argN (by decide) (by decide)).trans hN),
        (ry _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)).trans
          ((K₁₇ Reg.numE (by decide) (by decide)).trans hE),
        (ry _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)).trans
          ((K₁₇ Reg.numIn (by decide) (by decide)).trans hn),
        fun c hc => by rw [my c hc, m₁₇]; exact hmem₁₆ c hc⟩
      unfold pairInSystemTime deleteConstraintTime pDeleteEqnTime
      omega

end Cslib.Algorithms.WordRAM.Refuter4n
