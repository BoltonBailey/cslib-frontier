/-
Copyright (c) 2026 Ryan Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan Anderson
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedChoose
public import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedScanCode
import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedStepCode
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Foundations.Data.List.Range
import Mathlib.Data.List.GetD

/-!
# Word-RAM code for the masks of the step choice of the packed `4n - 9d` refuter

`maskCode` is one fixed standard-basis Word-RAM program that computes, on the memory image
`Stored` of a packed state, the masks from which the step choice `pChooseStep?` of `PackedChoose`
reads every search, and leaves them in registers. Three folds over a range compute them: one over
the gate rows and one over the equation words (the degree masks `pGateDeg` and `pEqnDeg`, hence
`pDegOne`), and one over the pair records (`pPairMasks`), whose item runs two scans (`scanCode`)
for `pSharesGate` and `pSharesEqn`. The program writes no memory cell. Its execution theorem
`exec_maskCode` is stated in the library's Word-RAM cost model (`Cslib.WordRAM.ExecWithin`: every
instruction is charged). This file continues `PackedScanCode` (issue `#4322`, Milestone 4); it
claims no running time for the refuter.

## Main definitions

* `Cslib.Algorithms.WordRAM.Refuter4n.Reg.mRead`, `Reg.mOne`, `Reg.mEq`, `Reg.mPair`,
  `Reg.mShare`: the registers of the masks after `maskCode`.
* `Cslib.Algorithms.WordRAM.Refuter4n.maskCode`: the mask program, a fixed `Code .standard 32`.
* `Cslib.Algorithms.WordRAM.Refuter4n.maskTime`: its instruction bound, for `N` names, `E`
  equation words and `k` pair records.

## Main results

* `Cslib.Algorithms.WordRAM.Refuter4n.exec_maskCode`: on the image of `P` with `CodeOK`, at every
  width `w ≥ N + 2` at which the address past the pair records fits, `maskCode` leaves the masks
  `(pGateDeg N P).1`, `pDegOne N E P`, `(pEqnDeg N E P).1` and `pPairMasks N E P` in their
  registers within `maskTime N E k` instructions, `k` the number of pair records. It keeps the
  memory and the four registers `Reg.base`, `Reg.argN`, `Reg.numE` and `Reg.numIn`.
* `Cslib.Algorithms.WordRAM.Refuter4n.CodeOK.pGateDeg_lt`, `CodeOK.pEqnDeg_lt`: under `CodeOK`,
  the gate degree masks are below `2 ^ N` and the equation degree masks below `2 ^ (N + 2)`.
* `Cslib.Algorithms.WordRAM.Refuter4n.Stored.rowWords`: the three words of a gate row of a stored
  state, at the addresses that the programs compute.
-/

public section

namespace Cslib.Algorithms.WordRAM.Refuter4n

open Cslib.WordRAM
open Cslib.Algorithms.WordRAM.XORSATDense

/-- `N + 1` fits at every width `w ≥ N + 2`. -/
private theorem fits_succ {w N : ℕ} (hw : N + 2 ≤ w) : Fits w (N + 1) :=
  Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (by omega))

/-- The three words of gate row `K < N` of a stored state with `N` gate rows, at the addresses
`b + 5 + (K + K + K)`, `+ 1` and `+ 1 + 1` that the routines reading a row compute. -/
theorem Stored.rowWords {b N E n K : ℕ} {P : PackedState} {mem : ℕ → ℕ}
    (hI : Stored ⟨b, N, E, n⟩ P mem) (hP : CodeOK N E n P) (hK : K < N) :
    mem (b + 5 + (K + K + K)) = (P.gateRows.getD K ⟨0, 0, 0⟩).tt ∧
      mem (b + 5 + (K + K + K) + 1) = (P.gateRows.getD K ⟨0, 0, 0⟩).left ∧
      mem (b + 5 + (K + K + K) + 1 + 1) = (P.gateRows.getD K ⟨0, 0, 0⟩).right :=
  GateRowAt.words (G := b + 5) (hI.gateRow (by rw [hP.gateRows_length]; exact hK))

section Bounds

variable {N E n : ℕ} {P : PackedState}

/-- The degree masks of the first `j` gate rows are below `2 ^ N`. -/
private theorem foldl_gateMask_lt (hP : CodeOK N E n P) (j : ℕ) :
    (((List.range j).map (gateMask P)).foldl degStep (0, 0)).1 < 2 ^ N ∧
      (((List.range j).map (gateMask P)).foldl degStep (0, 0)).2 < 2 ^ N := by
  refine foldl_degStep_lt _ _ (Nat.two_pow_pos N) (Nat.two_pow_pos N) fun m hm => ?_
  obtain ⟨J, -, rfl⟩ := List.mem_map.1 hm
  obtain ⟨-, hl, hr⟩ := hP.rowLt_getD J
  exact gateMask_lt hl hr

/-- The degree masks of the first `j ≤ E` equation words are below `2 ^ (N + 2)`. -/
private theorem foldl_eqnMask_lt (hP : CodeOK N E n P) {j : ℕ} (hj : j ≤ E) :
    (((List.range j).map (eqnMask N P)).foldl degStep (0, 0)).1 < 2 ^ (N + 2) ∧
      (((List.range j).map (eqnMask N P)).foldl degStep (0, 0)).2 < 2 ^ (N + 2) := by
  refine foldl_degStep_lt _ _ (Nat.two_pow_pos _) (Nat.two_pow_pos _) fun m hm => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
  exact (eqnMask_le N P e).trans_lt (hP.fits_eqn le_rfl e ((List.mem_range.1 he).trans_le hj))

/-- Under `CodeOK`, the gate degree masks are below `2 ^ N`. -/
theorem CodeOK.pGateDeg_lt (hP : CodeOK N E n P) :
    (pGateDeg N P).1 < 2 ^ N ∧ (pGateDeg N P).2 < 2 ^ N :=
  foldl_gateMask_lt hP N

/-- Under `CodeOK`, the equation degree masks are below `2 ^ (N + 2)`. -/
theorem CodeOK.pEqnDeg_lt (hP : CodeOK N E n P) :
    (pEqnDeg N E P).1 < 2 ^ (N + 2) ∧ (pEqnDeg N E P).2 < 2 ^ (N + 2) :=
  foldl_eqnMask_lt hP le_rfl

end Bounds

/-! ### Folds over a range

`foldCode item` runs `item` for `j = 0, 1, …` below the bound in `fLim`, with `j` in `fI`. The
item updates two accumulators, in `fA` and `fB`, which start at `0`. The index, the bound and the
accumulators are registers from `14` on, so an item may run scans (`scanCode`). -/

/-- The index of a fold. -/
private abbrev fI : Fin 32 := 16
/-- The bound of a fold. -/
private abbrev fLim : Fin 32 := 20
/-- The first accumulator of a fold. -/
private abbrev fA : Fin 32 := 23
/-- The second accumulator of a fold. -/
private abbrev fB : Fin 32 := 26
/-- Scratch registers. -/
private abbrev c0 : Fin 32 := 0
private abbrev c1 : Fin 32 := 1
private abbrev c2 : Fin 32 := 2
private abbrev c3 : Fin 32 := 3
private abbrev c4 : Fin 32 := 4
private abbrev c5 : Fin 32 := 5
private abbrev c6 : Fin 32 := 6
private abbrev c7 : Fin 32 := 7
private abbrev c8 : Fin 32 := 8

/-- The fold of `item` over `j < fLim` (`exec_foldCode`). -/
private def foldCode (item : Code .standard 32) : Code .standard 32 :=
  .seq (ram[ fI ← #0; fA ← #0; fB ← #0 ])
    (.loop (.lt fI fLim) (.seq item (ram[ c0 ← #1; fI ← fI + c0 ])))

/-- **A fold over a range.** Let `keep` be a set of registers that contains the index `fI` and the
bound `fLim` and neither the scratch register `c0` nor the accumulators. Let the caller's state
`x` hold the bound `K` in `fLim`, and let `item` be a routine that, from any state with the memory
of `x`, its registers of `keep` other than the index, an index `j < K` and the accumulators of the
fold of `step` over `List.range j`, leaves the accumulators after `step` at `j` within `T`
instructions, keeping the memory and the registers of `keep`. Then, at every width at which
`K + 1` fits, `foldCode item` leaves the fold of `step` over `List.range K` within
`K (T + 4) + 5` instructions, keeping the memory and the registers of `keep` other than the
index. -/
private theorem exec_foldCode {w K T : ℕ} (item : Code .standard 32)
    (step : ℕ × ℕ → ℕ → ℕ × ℕ) (keep : Fin 32 → Prop) (hkI : keep fI) (hkL : keep fLim)
    (hk0 : ¬ keep c0) (hkA : ¬ keep fA) (hkB : ¬ keep fB)
    (x : Data 32) (hK : x.regs fLim = K) (hfit : Fits w (K + 1))
    (hitem : ∀ j < K, ∀ z : Data 32, z.mem = x.mem →
      (∀ i : Fin 32, keep i → i ≠ fI → z.regs i = x.regs i) →
      z.regs fI = j → z.regs fA = ((List.range j).foldl step (0, 0)).1 →
      z.regs fB = ((List.range j).foldl step (0, 0)).2 →
      ∃ z', ExecWithin w item z z' T ∧ z'.mem = z.mem ∧
        z'.regs fA = (step ((List.range j).foldl step (0, 0)) j).1 ∧
        z'.regs fB = (step ((List.range j).foldl step (0, 0)) j).2 ∧
        ∀ i : Fin 32, keep i → z'.regs i = z.regs i) :
    ∃ y, ExecWithin w (foldCode item) x y (K * (T + 4) + 5) ∧ y.mem = x.mem ∧
      y.regs fA = ((List.range K).foldl step (0, 0)).1 ∧
      y.regs fB = ((List.range K).foldl step (0, 0)).2 ∧
      ∀ i : Fin 32, keep i → i ≠ fI → y.regs i = x.regs i := by
  let Inv (z : Data 32) : Prop :=
    z.regs fI ≤ K ∧ z.mem = x.mem ∧ (∀ i : Fin 32, keep i → i ≠ fI → z.regs i = x.regs i) ∧
      z.regs fA = ((List.range (z.regs fI)).foldl step (0, 0)).1 ∧
      z.regs fB = ((List.range (z.regs fI)).foldl step (0, 0)).2
  wram_exec * [foldCode]
  refine WP.loop_invariant (T := T + 2) Inv (fun z => K - z.regs fI)
    ⟨by wram_simp [Nat.zero_le], rfl,
      fun i hi h₁ => by
        have hA : i ≠ fA := fun h => hkA (h ▸ hi)
        have hB : i ≠ fB := fun h => hkB (h ▸ hi)
        wram_simp,
      by wram_simp; rfl, by wram_simp; rfl⟩ ?_ ?_
  · intro v mem ⟨hle, hm, hr, hA, hB⟩ hlt
    set z := Data.havoc (.seq item (ram[ c0 ← #1; fI ← fI + c0 ]))
      (((x.set fI 0).set fA 0).set fB 0) v mem
    rw [Cond.holds_lt, hr fLim hkL (by decide), hK] at hlt
    wram_call (hitem _ hlt z hm hr rfl hA hB) with z₁ ⟨m₁, A₁, B₁, r₁⟩
    have hI : z₁.regs fI = z.regs fI := r₁ fI hkI
    wram_exec * [hI]
    refine ⟨⟨by dsimp only [z] at hlt; wram_simp; omega, by wram_simp [m₁, hm],
      fun i hi h₁ => by
        have h0 : i ≠ c0 := fun h => hk0 (h ▸ hi)
        wram_simp [r₁ i hi, hr i hi h₁],
      by wram_simp [A₁, List.range_succ, List.foldl_append]; rfl,
      by wram_simp [B₁, List.range_succ, List.foldl_append]; rfl⟩,
      by dsimp only [z] at hlt ⊢; wram_simp; omega⟩
  · intro v mem ⟨hle, hm, hr, hA, hB⟩ hge
    set z := Data.havoc (.seq item (ram[ c0 ← #1; fI ← fI + c0 ]))
      (((x.set fI 0).set fA 0).set fB 0) v mem
    rw [Cond.holds_lt, hr fLim hkL (by decide), hK] at hge
    have hEq : z.regs fI = K := by omega
    exact ⟨by wram_simp [Nat.add_assoc]; omega, hm, by rw [hA, hEq], by rw [hB, hEq], hr⟩

/-- The registers that the degree folds keep: those from `14` on other than the accumulators. -/
private abbrev keepDeg (i : Fin 32) : Prop :=
  14 ≤ i.val ∧ i ≠ fA ∧ i ≠ fB

/-! ### The degree masks -/

/-- The words of the mask of gate row `K` as the programs compute it (`gateMask_eq_mul`): the two
shifted argument codes and their bits, and the bounds of the codes and of the mask. -/
private theorem rowMask_facts {w N E n K : ℕ} {P : PackedState} (hP : CodeOK N E n P)
    (hw : N + 2 ≤ w) :
    Fits w (1 <<< (P.gateRows.getD K ⟨0, 0, 0⟩).left) ∧
      Fits w (1 <<< (P.gateRows.getD K ⟨0, 0, 0⟩).right) ∧
      (1 <<< (P.gateRows.getD K ⟨0, 0, 0⟩).left) >>> 2 =
        codeBit (P.gateRows.getD K ⟨0, 0, 0⟩).left ∧
      (1 <<< (P.gateRows.getD K ⟨0, 0, 0⟩).right) >>> 2 =
        codeBit (P.gateRows.getD K ⟨0, 0, 0⟩).right ∧
      Fits w (codeBit (P.gateRows.getD K ⟨0, 0, 0⟩).left |||
        codeBit (P.gateRows.getD K ⟨0, 0, 0⟩).right) ∧ Fits w (gateMask P K) := by
  obtain ⟨-, hl, hr⟩ := hP.rowLt_getD K
  have hNw : 2 ^ N ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨?_, ?_, rfl, rfl, (Nat.or_lt_two_pow (codeBit_lt hl) (codeBit_lt hr)).trans_le hNw,
    (gateMask_lt hl hr).trans_le hNw⟩ <;>
  · rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by decide) (by omega)

open Reg in
/-- The gate `fI`: its mask into the degree accumulators. -/
private def gateItem : Code .standard 32 := ram[
  c1 ← #5; c1 ← base + c1; c2 ← fI + fI; c2 ← c2 + fI; c1 ← c1 + c2;
  c3 ← #1; c1 ← c1 + c3; c4 ← *c1; c1 ← c1 + c3; c5 ← *c1;
  c6 ← #2; c7 ← base + c6; c7 ← *c7; c7 ← c7 >>> fI; c7 ← c7 &&& c3;
  c4 ← c3 <<< c4; c4 ← c4 >>> c6; c5 ← c3 <<< c5; c5 ← c5 >>> c6; c4 ← c4 ||| c5; c4 ← c7 * c4;
  c8 ← fA &&& c4; fB ← fB ||| c8; fA ← fA ||| c4 ]

private theorem exec_gateItem {w b N E n j A B : ℕ} {P : PackedState} (z : Data 32)
    (hb : z.regs Reg.base = b) (hj : z.regs fI = j) (hA : z.regs fA = A) (hB : z.regs fB = B)
    (hjN : j < N) (hw : N + 2 ≤ w) (haddr : Fits w (b + 5 + 3 * N))
    (hI : Stored ⟨b, N, E, n⟩ P z.mem) (hP : CodeOK N E n P) (hAw : A < 2 ^ w)
    (hBw : B < 2 ^ w) :
    ∃ z', ExecWithin w gateItem z z' 24 ∧ z'.mem = z.mem ∧
      z'.regs fA = (degStep (A, B) (gateMask P j)).1 ∧
      z'.regs fB = (degStep (A, B) (gateMask P j)).2 ∧
      ∀ i : Fin 32, keepDeg i → z'.regs i = z.regs i := by
  obtain ⟨-, hl', hr'⟩ := hI.rowWords hP hjN
  obtain ⟨f₃, f₄, hcl, hcr, f₅, f₆⟩ := rowMask_facts (K := j) hP hw
  have hNw : 2 ^ N ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  have hg : z.mem (b + 2) = P.gates := hI.gates
  have f₂ : Fits w P.gates := hP.gates_lt.trans_le hNw
  have hmul := gateMask_eq_mul P j
  have f₇ : Fits w (B ||| (A &&& gateMask P j)) :=
    Nat.or_lt_two_pow hBw (Nat.and_lt_two_pow _ f₆)
  have f₈ : Fits w (A ||| gateMask P j) := Nat.or_lt_two_pow hAw f₆
  wram_exec * [gateItem, hb, hj, hA, hB, hl', hr', hg, hcl, hcr, ← hmul, Nat.shiftRight_and_one]
  exact ⟨rfl, by wram_simp; rfl, by wram_simp; rfl,
    fun i ⟨hi, h₁, h₂⟩ => by have := not_mem_lowRegs hi; wram_simp⟩

/-- **The gate fold.** With the base address in `Reg.base` and the bound `N` in `fLim`, on the
image of `P`, the fold of `gateItem` leaves `pGateDeg N P` in the accumulators within `28 N + 5`
instructions. -/
private theorem exec_gateFold {w b N E n : ℕ} {P : PackedState} (x : Data 32)
    (hb : x.regs Reg.base = b) (hK : x.regs fLim = N) (hw : N + 2 ≤ w)
    (haddr : Fits w (b + 5 + 3 * N)) (hI : Stored ⟨b, N, E, n⟩ P x.mem) (hP : CodeOK N E n P) :
    ∃ y, ExecWithin w (foldCode gateItem) x y (N * 28 + 5) ∧ y.mem = x.mem ∧
      y.regs fA = (pGateDeg N P).1 ∧ y.regs fB = (pGateDeg N P).2 ∧
      ∀ i : Fin 32, keepDeg i → i ≠ fI → y.regs i = x.regs i := by
  have hNw : 2 ^ N ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨y, ey, my, Ay, By, ry⟩ := exec_foldCode (T := 24) gateItem
    (fun a J => degStep a (gateMask P J)) keepDeg (by decide) (by decide) (by decide) (by decide)
    (by decide) x hK (fits_succ hw) fun j hj z hm hr hi hA hB => by
      have hlt := foldl_gateMask_lt hP j
      rw [List.foldl_map] at hlt
      exact exec_gateItem z ((hr _ (by decide) (by decide)).trans hb) hi hA hB hj hw haddr
        (hm ▸ hI) hP (hlt.1.trans_le hNw) (hlt.2.trans_le hNw)
  refine ⟨y, ey, my, ?_, ?_, ry⟩
  · rw [Ay, pGateDeg, degFold, List.foldl_map]
  · rw [By, pGateDeg, degFold, List.foldl_map]

open Reg in
/-- The equation `fI`: its word, if alive, into the degree accumulators. -/
private def eqnItem : Code .standard 32 := ram[
  c1 ← argN + argN; c1 ← c1 + argN; c2 ← #5; c1 ← c1 + c2; c1 ← base + c1; c1 ← c1 + fI;
  c4 ← *c1; c3 ← #1; c5 ← argN + c3; c5 ← c4 >>> c5; c5 ← c5 &&& c3; c4 ← c5 * c4;
  c8 ← fA &&& c4; fB ← fB ||| c8; fA ← fA ||| c4 ]

private theorem exec_eqnItem {w b N E n j A B : ℕ} {P : PackedState} (z : Data 32)
    (hb : z.regs Reg.base = b) (hN : z.regs Reg.argN = N) (hj : z.regs fI = j)
    (hA : z.regs fA = A) (hB : z.regs fB = B) (hjE : j < E) (hw : N + 2 ≤ w)
    (haddr : Fits w (b + 5 + 3 * N + E)) (hI : Stored ⟨b, N, E, n⟩ P z.mem)
    (hP : CodeOK N E n P) (hAw : A < 2 ^ w) (hBw : B < 2 ^ w) :
    ∃ z', ExecWithin w eqnItem z z' 15 ∧ z'.mem = z.mem ∧
      z'.regs fA = (degStep (A, B) (eqnMask N P j)).1 ∧
      z'.regs fB = (degStep (A, B) (eqnMask N P j)).2 ∧
      ∀ i : Fin 32, keepDeg i → z'.regs i = z.regs i := by
  have hv : z.mem (b + (N + N + N + 5) + j) = P.eqnRows.getD j 0 :=
    (congrArg z.mem (by simp only [Layout.eqnAddr]; omega)).trans
      (hI.eqnRow (by rw [hP.eqnRows_length]; exact hjE))
  have f₂ : Fits w (P.eqnRows.getD j 0) := hP.fits_eqn hw j hjE
  have f₃ : Fits w (N + 1) := fits_succ hw
  have hmul := eqnMask_eq_mul N P j
  have f₆ : Fits w (eqnMask N P j) := (eqnMask_le N P j).trans_lt f₂
  have f₇ : Fits w (B ||| (A &&& eqnMask N P j)) :=
    Nat.or_lt_two_pow hBw (Nat.and_lt_two_pow _ f₆)
  have f₈ : Fits w (A ||| eqnMask N P j) := Nat.or_lt_two_pow hAw f₆
  wram_exec * [eqnItem, hb, hN, hj, hA, hB, hv, ← hmul, Nat.shiftRight_and_one]
  exact ⟨rfl, by wram_simp; rfl, by wram_simp; rfl,
    fun i ⟨hi, h₁, h₂⟩ => by have := not_mem_lowRegs hi; wram_simp⟩

/-- **The equation fold.** With the base address and the name bound in `Reg.base` and
`Reg.argN` and the bound `E` in `fLim`, on the image of `P`, the fold of `eqnItem` leaves
`pEqnDeg N E P` in the accumulators within `19 E + 5` instructions. -/
private theorem exec_eqnFold {w b N E n : ℕ} {P : PackedState} (x : Data 32)
    (hb : x.regs Reg.base = b) (hN : x.regs Reg.argN = N) (hK : x.regs fLim = E)
    (hw : N + 2 ≤ w) (haddr : Fits w (b + 5 + 3 * N + E))
    (hI : Stored ⟨b, N, E, n⟩ P x.mem) (hP : CodeOK N E n P) :
    ∃ y, ExecWithin w (foldCode eqnItem) x y (E * 19 + 5) ∧ y.mem = x.mem ∧
      y.regs fA = (pEqnDeg N E P).1 ∧ y.regs fB = (pEqnDeg N E P).2 ∧
      ∀ i : Fin 32, keepDeg i → i ≠ fI → y.regs i = x.regs i := by
  have hNw : 2 ^ (N + 2) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  obtain ⟨y, ey, my, Ay, By, ry⟩ := exec_foldCode (w := w) (T := 15) eqnItem
    (fun a e => degStep a (eqnMask N P e)) keepDeg (by decide) (by decide) (by decide) (by decide)
    (by decide) x hK (by fits) fun j hj z hm hr hi hA hB => by
      have hlt := foldl_eqnMask_lt hP hj.le
      rw [List.foldl_map] at hlt
      exact exec_eqnItem z ((hr _ (by decide) (by decide)).trans hb)
        ((hr _ (by decide) (by decide)).trans hN) hi hA hB hj hw haddr (hm ▸ hI) hP
        (hlt.1.trans_le hNw) (hlt.2.trans_le hNw)
  refine ⟨y, ey, my, ?_, ?_, ry⟩
  · rw [Ay, pEqnDeg, degFold, List.foldl_map]
  · rw [By, pEqnDeg, degFold, List.foldl_map]

/-! ### The pair masks -/

/-- The first name of the pair record of the fold. -/
private abbrev pA : Fin 32 := 25
/-- The second name of the pair record of the fold. -/
private abbrev pB : Fin 32 := 30
/-- The result of the gate scan of the pair record of the fold. -/
private abbrev pHit : Fin 32 := 31

/-- The registers that the pair fold keeps. -/
private abbrev keepPair (i : Fin 32) : Prop :=
  i ∈ ([16, 17, 18, 19, 20, 21, 22, 24, 27, 28, 29] : List (Fin 32))

open Reg in
/-- Whether the gate `Reg.scanIdx` reads both names `pA` and `pB`, from the gate table at
`Reg.passBase` and the gate mask. -/
private def shGateTest : Code .standard 32 := ram[
  c1 ← scanIdx + scanIdx; c1 ← c1 + scanIdx; c1 ← passBase + c1; c1 ← c1 + wS; c4 ← *c1;
  c1 ← c1 + wS; c5 ← *c1; c6 ← wS + wS; c7 ← base + c6; c7 ← *c7;
  c7 ← c7 >>> scanIdx; c7 ← c7 &&& wS; c4 ← wS <<< c4; c4 ← c4 >>> c6;
  c5 ← wS <<< c5; c5 ← c5 >>> c6; c4 ← c4 ||| c5; c4 ← c7 * c4;
  c5 ← c4 >>> pA; c5 ← c5 &&& wS; c4 ← c4 >>> pB; c4 ← c4 &&& wS;
  result ← c5 &&& c4 ]

/-- **The shared-gate scan.** With the gate table of the image of `P` in `Reg.passBase`, the
bound `N` in `Reg.passLen` and names `a`, `c` in `pA`, `pB`, the scan of `shGateTest` leaves
`(pSharesGate N P a c).getD N` in `Reg.wT` within `31 N + 6` instructions. -/
private theorem exec_shGateScan {w b N E n a c : ℕ} {P : PackedState} (x : Data 32)
    (hb : x.regs Reg.base = b) (hpb : x.regs Reg.passBase = b + 5)
    (hlen : x.regs Reg.passLen = N) (ha : x.regs pA = a) (hc : x.regs pB = c) (hw : N + 2 ≤ w)
    (haddr : Fits w (b + 5 + 3 * N)) (hI : Stored ⟨b, N, E, n⟩ P x.mem)
    (hP : CodeOK N E n P) :
    ∃ y, ExecWithin w (scanCode shGateTest) x y (N * 31 + 6) ∧ y.mem = x.mem ∧
      (∀ i : Fin 32, 14 ≤ i.val → y.regs i = x.regs i) ∧
      y.regs Reg.wT = (pSharesGate N P a c).getD N := by
  have hNw : 2 ^ N ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨y, ey, my, ry, Fy, -⟩ := exec_scanCode (T := 23) shGateTest
    (fun J => (gateMask P J).testBit a && (gateMask P J).testBit c) x hlen (fits_succ hw)
    (fun z hm hr hlt ho => by
      have hbz : z.regs Reg.base = b := (hr _ (by decide)).trans hb
      have hpz : z.regs Reg.passBase = b + 5 := (hr _ (by decide)).trans hpb
      have haz : z.regs pA = a := (hr _ (by decide)).trans ha
      have hcz : z.regs pB = c := (hr _ (by decide)).trans hc
      generalize hK : z.regs Reg.scanIdx = K at hlt ⊢
      obtain ⟨-, hl', hr''⟩ := (hm ▸ hI : Stored ⟨b, N, E, n⟩ P z.mem).rowWords hP hlt
      obtain ⟨f₃, f₄, hcl, hcr, f₅, f₆⟩ := rowMask_facts (K := K) hP hw
      have hg : z.mem (b + 2) = P.gates := by rw [hm]; exact hI.gates
      have f₂ : Fits w P.gates := hP.gates_lt.trans_le hNw
      have h11 : (1 : ℕ) + 1 = 2 := rfl
      have hmul := gateMask_eq_mul P K
      wram_exec * [shGateTest, hbz, hpz, haz, hcz, hK, ho, hl', hr'', hg, h11, hcl, hcr,
        ← hmul, Nat.shiftRight_and_one, Bool.toNat_and_toNat]
      exact ⟨rfl, by wram_simp, fun i hi => by
        rcases hi with rfl | rfl | rfl | rfl | hi
        all_goals first | wram_simp | (have := not_mem_lowRegs hi; wram_simp)⟩)
  exact ⟨y, ey.mono (by omega), my, ry, Fy⟩

open Reg in
/-- Whether the equation `Reg.scanIdx` is alive and its word has both bits `pA` and `pB`, from
the equation table at `Reg.passBase`. -/
private def shEqnTest : Code .standard 32 := ram[
  c1 ← passBase + scanIdx; c4 ← *c1; c5 ← argN + wS; c5 ← c4 >>> c5; c5 ← c5 &&& wS;
  c4 ← c5 * c4; c5 ← c4 >>> pA; c5 ← c5 &&& wS; c4 ← c4 >>> pB; c4 ← c4 &&& wS;
  result ← c5 &&& c4 ]

/-- **The shared-equation scan.** With the equation table of the image of `P` in `Reg.passBase`,
the bound `E` in `Reg.passLen` and names `a`, `c` in `pA`, `pB`, the scan of `shEqnTest` leaves
`(pSharesEqn N E P a c).getD E` in `Reg.wT` within `19 E + 6` instructions. -/
private theorem exec_shEqnScan {w b N E n a c : ℕ} {P : PackedState} (x : Data 32)
    (hN : x.regs Reg.argN = N) (hpb : x.regs Reg.passBase = b + 5 + 3 * N)
    (hlen : x.regs Reg.passLen = E) (ha : x.regs pA = a) (hc : x.regs pB = c) (hw : N + 2 ≤ w)
    (haddr : Fits w (b + 5 + 3 * N + E)) (hI : Stored ⟨b, N, E, n⟩ P x.mem)
    (hP : CodeOK N E n P) :
    ∃ y, ExecWithin w (scanCode shEqnTest) x y (E * 19 + 6) ∧ y.mem = x.mem ∧
      (∀ i : Fin 32, 14 ≤ i.val → y.regs i = x.regs i) ∧
      y.regs Reg.wT = (pSharesEqn N E P a c).getD E := by
  obtain ⟨y, ey, my, ry, Fy, -⟩ := exec_scanCode (w := w) (T := 11) shEqnTest
    (fun e => (eqnMask N P e).testBit a && (eqnMask N P e).testBit c) x hlen (by fits)
    (fun z hm hr hlt ho => by
      have hNz : z.regs Reg.argN = N := (hr _ (by decide)).trans hN
      have hpz : z.regs Reg.passBase = b + 5 + 3 * N := (hr _ (by decide)).trans hpb
      have haz : z.regs pA = a := (hr _ (by decide)).trans ha
      have hcz : z.regs pB = c := (hr _ (by decide)).trans hc
      generalize hK : z.regs Reg.scanIdx = K at hlt ⊢
      have hv : z.mem (b + 5 + 3 * N + K) = P.eqnRows.getD K 0 := by
        rw [hm]; exact hI.eqnRow (by rw [hP.eqnRows_length]; exact hlt)
      have f₂ : Fits w (P.eqnRows.getD K 0) := hP.fits_eqn hw K hlt
      have f₃ : Fits w (N + 1) := fits_succ hw
      have hmul := eqnMask_eq_mul N P K
      have f₆ : Fits w (eqnMask N P K) := (eqnMask_le N P K).trans_lt f₂
      wram_exec * [shEqnTest, hNz, hpz, haz, hcz, hK, ho, hv, ← hmul,
        Nat.shiftRight_and_one, Bool.toNat_and_toNat]
      exact ⟨rfl, by wram_simp, fun i hi => by
        rcases hi with rfl | rfl | rfl | rfl | hi
        all_goals first | wram_simp | (have := not_mem_lowRegs hi; wram_simp)⟩)
  exact ⟨y, ey.mono (by omega), my, ry, Fy⟩

open Reg in
/-- The pair record `fI`: its names into `pA`, `pB` and into the paired mask `fA`, then the gate
table for the gate scan. -/
private def pairHead : Code .standard 32 := ram[
  c1 ← argN + argN; c1 ← c1 + argN; c2 ← #5; c1 ← c1 + c2; c1 ← base + c1; c1 ← c1 + numE;
  c1 ← c1 + numIn; c2 ← fI + fI; c1 ← c1 + c2; c3 ← #1; c4 ← *c1; c1 ← c1 + c3; c5 ← *c1;
  pA ← c4 >>> c3; pB ← c5 >>> c3; c6 ← c3 <<< pA; fA ← fA ||| c6; c6 ← c3 <<< pB;
  fA ← fA ||| c6; c2 ← #5; passBase ← base + c2; passLen ← argN ]

open Reg in
/-- The result of the gate scan into `pHit`, then the equation table for the equation scan. -/
private def pairMid : Code .standard 32 := ram[
  pHit ← wT; c1 ← argN + argN; c1 ← c1 + argN; c2 ← #5; c1 ← c1 + c2;
  passBase ← base + c1; passLen ← numE ]

open Reg in
/-- The first name of the record into the share mask `fB` if one of the two scans has a hit. -/
private def pairTail : Code .standard 32 := ram[
  c3 ← #1; c6 ← c3 <<< pA; c6 ← fB ||| c6;
  if pHit = argN then [ if wT = numE then [ fB ← fB ] else [ fB ← c6 ] ]
  else [ fB ← c6 ] ]

/-- One pair record of the pair fold. -/
private def pairItem : Code .standard 32 :=
  .seq pairHead (.seq (scanCode shGateTest) (.seq pairMid (.seq (scanCode shEqnTest) pairTail)))

private theorem exec_pairHead {w b N E n j A : ℕ} {P : PackedState} (z : Data 32)
    (hb : z.regs Reg.base = b) (hN : z.regs Reg.argN = N) (hE : z.regs Reg.numE = E)
    (hn : z.regs Reg.numIn = n) (hj : z.regs fI = j) (hA : z.regs fA = A)
    (hjk : j < P.pairs.length) (hw : N + 2 ≤ w)
    (haddr : Fits w (b + 5 + 3 * N + E + n + 2 * P.pairs.length))
    (hI : Stored ⟨b, N, E, n⟩ P z.mem) (hP : CodeOK N E n P) (hAN : A < 2 ^ N) :
    ∃ z', ExecWithin w pairHead z z' 22 ∧ z'.mem = z.mem ∧
      z'.regs pA = (P.pairs.getD j (0, 0)).1 / 2 ∧ z'.regs pB = (P.pairs.getD j (0, 0)).2 / 2 ∧
      z'.regs fA = A ||| 2 ^ ((P.pairs.getD j (0, 0)).1 / 2) |||
        2 ^ ((P.pairs.getD j (0, 0)).2 / 2) ∧
      z'.regs Reg.passBase = b + 5 ∧ z'.regs Reg.passLen = N ∧
      ∀ i : Fin 32, (keepPair i ∨ i = fB) → z'.regs i = z.regs i := by
  have hNw : 2 ^ N ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨c₁, c₂⟩ := hI.pair hjk
  have hmem : P.pairs.getD j (0, 0) ∈ P.pairs := by
    rw [List.getD_eq_getElem _ _ hjk]
    exact List.getElem_mem hjk
  obtain ⟨b₁, b₂⟩ := hP.pair_lt _ hmem
  obtain ⟨g₁, g₂⟩ := hP.fits_pairs hw _ hmem
  generalize P.pairs.getD j (0, 0) = c at c₁ c₂ b₁ b₂ g₁ g₂ ⊢
  have c₁' : z.mem (b + (N + N + N + 5) + E + n + (j + j)) = c.1 :=
    (congrArg z.mem (by simp only [Layout.pairAddr]; omega)).trans c₁
  have c₂' : z.mem (b + (N + N + N + 5) + E + n + (j + j) + 1) = c.2 :=
    (congrArg z.mem (by simp only [Layout.pairAddr]; omega)).trans c₂
  have hp₁ : (2 : ℕ) ^ (c.1 / 2) < 2 ^ N := Nat.pow_lt_pow_right (by decide) (by omega)
  have hp₂ : (2 : ℕ) ^ (c.2 / 2) < 2 ^ N := Nat.pow_lt_pow_right (by decide) (by omega)
  have ho₁ := Nat.or_lt_two_pow hAN hp₁
  have f₅ : Fits w (2 ^ (c.1 / 2)) := hp₁.trans_le hNw
  have f₆ : Fits w (2 ^ (c.2 / 2)) := hp₂.trans_le hNw
  have f₇ : Fits w (A ||| 2 ^ (c.1 / 2)) := ho₁.trans_le hNw
  have f₈ : Fits w (A ||| 2 ^ (c.1 / 2) ||| 2 ^ (c.2 / 2)) :=
    (Nat.or_lt_two_pow ho₁ hp₂).trans_le hNw
  have s₁ : c.1 >>> 1 = c.1 / 2 := by rw [Nat.shiftRight_eq_div_pow, pow_one]
  have s₂ : c.2 >>> 1 = c.2 / 2 := by rw [Nat.shiftRight_eq_div_pow, pow_one]
  have t₁ : 1 <<< (c.1 / 2) = 2 ^ (c.1 / 2) := Nat.one_shiftLeft _
  have t₂ : 1 <<< (c.2 / 2) = 2 ^ (c.2 / 2) := Nat.one_shiftLeft _
  wram_exec * [pairHead, hb, hN, hE, hn, hj, hA, c₁', c₂', s₁, s₂, t₁, t₂]
  exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, fun i hi => by
    fin_cases i <;> first | exact absurd hi (by decide) | wram_simp⟩

private theorem exec_pairMid {w b N E F : ℕ} (z : Data 32) (hb : z.regs Reg.base = b)
    (hN : z.regs Reg.argN = N) (hE : z.regs Reg.numE = E) (hF : z.regs Reg.wT = F)
    (haddr : Fits w (b + 5 + 3 * N)) :
    ∃ z', ExecWithin w pairMid z z' 7 ∧ z'.mem = z.mem ∧ z'.regs pHit = F ∧
      z'.regs Reg.passBase = b + 5 + 3 * N ∧ z'.regs Reg.passLen = E ∧
      ∀ i : Fin 32, (keepPair i ∨ i = fA ∨ i = fB ∨ i = pA ∨ i = pB) →
        z'.regs i = z.regs i := by
  wram_exec * [pairMid, hb, hN, hE, hF]
  exact ⟨rfl, by wram_simp, by wram_simp; omega, by wram_simp, fun i hi => by
    fin_cases i <;> first | exact absurd hi (by decide) | wram_simp⟩

private theorem exec_pairTail {w N E a B H F : ℕ} (z : Data 32) (hN : z.regs Reg.argN = N)
    (hE : z.regs Reg.numE = E) (ha : z.regs pA = a) (hB : z.regs fB = B)
    (hH : z.regs pHit = H) (hF : z.regs Reg.wT = F) (h1 : Fits w 1)
    (hfa : Fits w (2 ^ a)) (hfB : Fits w (B ||| 2 ^ a)) :
    ∃ z', ExecWithin w pairTail z z' 7 ∧ z'.mem = z.mem ∧
      z'.regs fB = (if H = N ∧ F = E then B else B ||| 2 ^ a) ∧
      ∀ i : Fin 32, (keepPair i ∨ i = fA) → z'.regs i = z.regs i := by
  have t₁ : 1 <<< a = 2 ^ a := Nat.one_shiftLeft _
  by_cases h₁ : H = N <;> by_cases h₂ : F = E
  all_goals
    wram_exec * [pairTail, hN, hE, ha, hB, hH, hF, t₁, h₁, h₂]
    exact ⟨rfl, by wram_simp; simp [h₁, h₂], fun i hi => by
      fin_cases i <;> first | exact absurd hi (by decide) | wram_simp⟩

/-- The instruction bound of one item of the pair fold. -/
private abbrev pairItemTime (N E : ℕ) : ℕ :=
  31 * N + 19 * E + 48

private theorem exec_pairItem {w b N E n j A B : ℕ} {P : PackedState} (z : Data 32)
    (hb : z.regs Reg.base = b) (hN : z.regs Reg.argN = N) (hE : z.regs Reg.numE = E)
    (hn : z.regs Reg.numIn = n) (hj : z.regs fI = j) (hA : z.regs fA = A)
    (hB : z.regs fB = B) (hjk : j < P.pairs.length) (hw : N + 2 ≤ w)
    (haddr : Fits w (b + 5 + 3 * N + E + n + 2 * P.pairs.length))
    (hI : Stored ⟨b, N, E, n⟩ P z.mem) (hP : CodeOK N E n P) (hAN : A < 2 ^ N)
    (hBN : B < 2 ^ N) :
    ∃ z', ExecWithin w pairItem z z' (pairItemTime N E) ∧ z'.mem = z.mem ∧
      z'.regs fA = (pairStep N E P (A, B) (P.pairs.getD j (0, 0))).1 ∧
      z'.regs fB = (pairStep N E P (A, B) (P.pairs.getD j (0, 0))).2 ∧
      ∀ i : Fin 32, keepPair i → z'.regs i = z.regs i := by
  have hNw : 2 ^ N ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨b₁, -⟩ := hP.pair_lt (P.pairs.getD j (0, 0)) (by
    rw [List.getD_eq_getElem _ _ hjk]
    exact List.getElem_mem hjk)
  have hp₁ : (2 : ℕ) ^ ((P.pairs.getD j (0, 0)).1 / 2) < 2 ^ N :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  refine WP.exists_execWithin ?_
  unfold pairItem
  wram_call (exec_pairHead z hb hN hE hn hj hA hjk hw haddr hI hP hAN)
    with z₁ ⟨m₁, a₁, c₁, A₁, p₁, l₁, r₁⟩
  wram_call (exec_shGateScan z₁ (by regs_frame) p₁ l₁ a₁ c₁ hw (by fits) (m₁ ▸ hI) hP)
    with z₂ ⟨m₂, r₂, F₂⟩
  wram_call (exec_pairMid (w := w) z₂ (by regs_frame) (by regs_frame) (by regs_frame) F₂ (by fits))
    with z₃ ⟨m₃, H₃, p₃, l₃, r₃⟩
  wram_call (exec_shEqnScan (b := b) z₃ (by regs_frame) p₃ l₃ (by regs_frame) (by regs_frame) hw
      (by fits) (by rw [m₃, m₂, m₁]; exact hI) hP)
    with z₄ ⟨m₄, r₄, F₄⟩
  wram_call (exec_pairTail (w := w) z₄ (by regs_frame) (by regs_frame) (by regs_frame)
      (by regs_frame) (by regs_frame) F₄ (by fits) (hp₁.trans_le hNw)
      ((Nat.or_lt_two_pow hBN hp₁).trans_le hNw))
    with z₅ ⟨m₅, B₅, r₅⟩
  refine ⟨by unfold pairItemTime; omega, by rw [m₅, m₄, m₃, m₂, m₁],
    by rw [r₅ _ (.inr rfl), r₄ _ (by decide), r₃ _ (by decide), r₂ _ (by decide), A₁]; rfl, ?_,
    fun i hi => by
      have hi14 : 14 ≤ i.val := by revert i; decide
      rw [r₅ i (.inl hi), r₄ i hi14, r₃ i (.inl hi), r₂ i hi14, r₁ i (.inl hi)]⟩
  have g₁ : (pSharesGate N P ((P.pairs.getD j (0, 0)).1 / 2)
        ((P.pairs.getD j (0, 0)).2 / 2)).getD N = N ↔
      (pSharesGate N P ((P.pairs.getD j (0, 0)).1 / 2)
        ((P.pairs.getD j (0, 0)).2 / 2)).isSome = false :=
    Cslib.ForMathlib.List.find?_range_getD_eq_self_iff _ N
  have g₂ : (pSharesEqn N E P ((P.pairs.getD j (0, 0)).1 / 2)
        ((P.pairs.getD j (0, 0)).2 / 2)).getD E = E ↔
      (pSharesEqn N E P ((P.pairs.getD j (0, 0)).1 / 2)
        ((P.pairs.getD j (0, 0)).2 / 2)).isSome = false :=
    Cslib.ForMathlib.List.find?_range_getD_eq_self_iff _ E
  rw [B₅]
  simp only [pairStep, g₁, g₂]
  cases (pSharesGate N P ((P.pairs.getD j (0, 0)).1 / 2)
      ((P.pairs.getD j (0, 0)).2 / 2)).isSome <;>
    cases (pSharesEqn N E P ((P.pairs.getD j (0, 0)).1 / 2)
      ((P.pairs.getD j (0, 0)).2 / 2)).isSome <;> simp

/-- **The pair fold.** With the base address, the name bound and the numbers of equation words
and parameter rows in their registers and the number `k` of pair records in `fLim`, on the image
of `P`, the fold of `pairItem` leaves `pPairMasks N E P` in the accumulators within
`k (31 N + 19 E + 52) + 5` instructions. -/
private theorem exec_pairFold {w b N E n : ℕ} {P : PackedState} (x : Data 32)
    (hb : x.regs Reg.base = b) (hN : x.regs Reg.argN = N) (hE : x.regs Reg.numE = E)
    (hn : x.regs Reg.numIn = n) (hK : x.regs fLim = P.pairs.length) (hw : N + 2 ≤ w)
    (haddr : Fits w (b + 5 + 3 * N + E + n + 2 * P.pairs.length))
    (hI : Stored ⟨b, N, E, n⟩ P x.mem) (hP : CodeOK N E n P) :
    ∃ y, ExecWithin w (foldCode pairItem) x y
        (P.pairs.length * (pairItemTime N E + 4) + 5) ∧ y.mem = x.mem ∧
      y.regs fA = (pPairMasks N E P).1 ∧ y.regs fB = (pPairMasks N E P).2 ∧
      ∀ i : Fin 32, keepPair i → i ≠ fI → y.regs i = x.regs i := by
  obtain ⟨y, ey, my, Ay, By, ry⟩ := exec_foldCode (w := w) (T := pairItemTime N E) pairItem
    (fun m j => pairStep N E P m (P.pairs.getD j (0, 0))) keepPair (by decide) (by decide)
    (by decide) (by decide) (by decide) x hK (by fits)
    fun j hj z hm hr hi hA hB => by
      have hlt := foldl_pairStep_lt (N := N) N E P ((List.range j).map (P.pairs.getD · (0, 0)))
        (0, 0) (Nat.two_pow_pos N) (Nat.two_pow_pos N) fun c hc => by
          obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc
          rw [List.getD_eq_getElem _ _ ((List.mem_range.1 hi).trans hj)]
          exact hP.pair_lt _ (List.getElem_mem _)
      rw [List.foldl_map] at hlt
      exact exec_pairItem z ((hr _ (by decide) (by decide)).trans hb)
        ((hr _ (by decide) (by decide)).trans hN) ((hr _ (by decide) (by decide)).trans hE)
        ((hr _ (by decide) (by decide)).trans hn) hi hA hB hj hw haddr (hm ▸ hI) hP hlt.1 hlt.2
  have hmap : (List.range P.pairs.length).map (P.pairs.getD · (0, 0)) = P.pairs :=
    List.ext_getElem (by simp) fun i _ h => by simp [List.getElem?_eq_getElem h]
  have hfold : (List.range P.pairs.length).foldl
      (fun m j => pairStep N E P m (P.pairs.getD j (0, 0))) (0, 0) = pPairMasks N E P := by
    conv_rhs => rw [pPairMasks, ← hmap]
    rw [List.foldl_map]
  exact ⟨y, ey, my, by rw [Ay, hfold], by rw [By, hfold], ry⟩

/-! ### The mask program -/

namespace Reg

/-- The names read by a live gate after `maskCode`: `(pGateDeg N P).1`. -/
abbrev mRead : Fin 32 := 17
/-- The names of degree one after `maskCode`: `pDegOne N E P`. -/
abbrev mOne : Fin 32 := 19
/-- The names in an alive equation after `maskCode`: `(pEqnDeg N E P).1`. -/
abbrev mEq : Fin 32 := 21
/-- The paired names after `maskCode`: `(pPairMasks N E P).1`. -/
abbrev mPair : Fin 32 := 22
/-- The first names of the pair records that share a gate or an equation after `maskCode`:
`(pPairMasks N E P).2`. -/
abbrev mShare : Fin 32 := 24

end Reg

open Reg in
/-- The mask program: the gate fold, the equation fold, the degree-one mask from the two degree
masks (`pDegOne`), and the pair fold (`exec_maskCode`). -/
def maskCode : Code .standard 32 :=
  .seq (ram[ fLim ← argN ]) (.seq (foldCode gateItem)
    (.seq (ram[ mRead ← fA; mOne ← fB; fLim ← numE ]) (.seq (foldCode eqnItem)
      (.seq (ram[ mEq ← fA; c1 ← mRead ||| mEq; c2 ← mOne ||| fB; c3 ← mRead &&& mEq;
          c2 ← c2 ||| c3; c3 ← c1 &&& c2; mOne ← c1 ^^^ c3; c4 ← #4; c4 ← base + c4;
          fLim ← *c4 ])
        (.seq (foldCode pairItem) (ram[ mPair ← fA; mShare ← fB ]))))))

/-- The instruction bound of `maskCode` for `N` names, `E` equation words and `k` pair records,
in the library's Word-RAM cost model. -/
@[expose] def maskTime (N E k : ℕ) : ℕ :=
  28 * N + 19 * E + k * (31 * N + 19 * E + 52) + 31

/-- **The masks on the memory image.** With the base address `b`, the name bound `N` and the
numbers `E` and `n` of equation words and parameter rows in `Reg.base`, `Reg.argN`, `Reg.numE`
and `Reg.numIn`, on the image of a packed state `P` with `CodeOK`, at every width `w ≥ N + 2` at
which `b + 5 + 3 N + E + n + 2 k` fits (the address past the `k` pair records),
`maskCode` leaves `(pGateDeg N P).1` in `Reg.mRead`, `pDegOne N E P` in `Reg.mOne`,
`(pEqnDeg N E P).1` in `Reg.mEq` and the pair masks `pPairMasks N E P` in `Reg.mPair` and
`Reg.mShare`, within `maskTime N E k` instructions. It keeps the memory and the four registers
`Reg.base`, `Reg.argN`, `Reg.numE` and `Reg.numIn`. -/
theorem exec_maskCode {w b N E n : ℕ} {P : PackedState} (x : Data 32)
    (hb : x.regs Reg.base = b) (hN : x.regs Reg.argN = N) (hE : x.regs Reg.numE = E)
    (hn : x.regs Reg.numIn = n) (hw : N + 2 ≤ w)
    (haddr : Fits w (b + 5 + 3 * N + E + n + 2 * P.pairs.length))
    (hI : Stored ⟨b, N, E, n⟩ P x.mem) (hP : CodeOK N E n P) :
    ∃ y, ExecWithin w maskCode x y (maskTime N E P.pairs.length) ∧ y.mem = x.mem ∧
      y.regs Reg.mRead = (pGateDeg N P).1 ∧ y.regs Reg.mOne = pDegOne N E P ∧
      y.regs Reg.mEq = (pEqnDeg N E P).1 ∧ y.regs Reg.mPair = (pPairMasks N E P).1 ∧
      y.regs Reg.mShare = (pPairMasks N E P).2 ∧ y.regs Reg.base = b ∧ y.regs Reg.argN = N ∧
      y.regs Reg.numE = E ∧ y.regs Reg.numIn = n := by
  have hNw : 2 ^ (N + 2) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hNw' : 2 ^ N ≤ 2 ^ (N + 2) := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨hg₁, hg₂⟩ := hP.pGateDeg_lt
  obtain ⟨he₁, he₂⟩ := hP.pEqnDeg_lt
  have fg₁ : Fits w (pGateDeg N P).1 := (hg₁.trans_le hNw').trans_le hNw
  have fg₂ : Fits w (pGateDeg N P).2 := (hg₂.trans_le hNw').trans_le hNw
  have fe₁ : Fits w (pEqnDeg N E P).1 := he₁.trans_le hNw
  have fe₂ : Fits w (pEqnDeg N E P).2 := he₂.trans_le hNw
  unfold maskCode
  wram_exec * [hN]
  wram_call (exec_gateFold (b := b) (N := N) (E := E) (n := n) (P := P)) [hb, hw, hI, hP]
    with x₂ ⟨m₂, A₂, B₂, r₂⟩
  have hE₂ : x₂.regs Reg.numE = E := by regs_frame
  have hb₂ : x₂.regs Reg.base = b := by regs_frame
  have hN₂ : x₂.regs Reg.argN = N := by regs_frame
  have hn₂ : x₂.regs Reg.numIn = n := by regs_frame
  wram_exec * [A₂, B₂, hE₂]
  wram_call (exec_eqnFold (b := b) (N := N) (E := E) (n := n) (P := P)) [hb₂, hN₂, hw, m₂, hI, hP]
    with x₄ ⟨m₄, A₄, B₄, r₄⟩
  have hR₄ : x₄.regs Reg.mRead = (pGateDeg N P).1 := by regs_frame
  have hO₄ : x₄.regs Reg.mOne = (pGateDeg N P).2 := by regs_frame
  have hb₄ : x₄.regs Reg.base = b := by regs_frame
  have hN₄ : x₄.regs Reg.argN = N := by regs_frame
  have hE₄ : x₄.regs Reg.numE = E := by regs_frame
  have hn₄ : x₄.regs Reg.numIn = n := by regs_frame
  have hk₄ : x₄.mem (b + 4) = P.pairs.length := by
    wram_simp [m₄, m₂]
    exact hI.pairCount
  wram_exec * [A₄, B₄, hR₄, hO₄, hb₄, hk₄]
  wram_call (exec_pairFold (b := b) (N := N) (E := E) (n := n) (P := P))
      [hb₄, hN₄, hE₄, hn₄, hw, haddr, m₄, m₂, hI, hP]
    with x₆ ⟨m₆, A₆, B₆, r₆⟩
  wram_exec * [A₆, B₆]
  have hk : P.pairs.length * (pairItemTime N E + 4) =
      P.pairs.length * (31 * N + 19 * E + 52) := rfl
  refine ⟨by unfold maskTime; omega, by wram_simp [m₆, m₄, m₂],
    by regs_frame, ?_, by regs_frame, by wram_simp, by wram_simp,
    by regs_frame, by regs_frame, by regs_frame, by regs_frame⟩
  wram_simp
  rw [r₆ _ (by decide) (by decide)]
  wram_simp
  rfl

end Cslib.Algorithms.WordRAM.Refuter4n
