/-
Copyright (c) 2026 Ryan Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ryan Anderson
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedOpsCode
public import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedStep
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Data.List.GetD
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Word-RAM code for the scans of the packed `4n - 9d` refuter

Standard-basis Word-RAM routines for scans over a range and for the searches built from them on the
memory image `Stored` of a packed state (the fresh equation name, the term searches of the
constraint deletion and the reader search), each with an execution theorem in the library's
Word-RAM cost model (`Cslib.WordRAM.ExecWithin`: every instruction is charged). This file continues
`PackedOpsCode` (issue `#4322`, Milestone 4); it claims no running time for a step or for the
refuter.

## Main definitions

* `Cslib.Algorithms.WordRAM.Refuter4n.Reg.scanIdx`: the index register of a scan (a register of
  the callee bank); a scan keeps the constant `1` in `Reg.wS`, the last hit plus one in `Reg.wQ`
  and the first hit in `Reg.wT`.
* `Cslib.Algorithms.WordRAM.Refuter4n.scanCode`, `freshEqnCode`: a scan over a range with a
  given test, and the fresh equation name `pFreshEqn` as a scan, fixed `Code .standard 32`.
* `Cslib.Algorithms.WordRAM.Refuter4n.bothBitsCode`, `otherBitCode`: the least common bit of two
  words and the least bit of a word other than a given name (the term searches of `pDeleteEqn`),
  fixed `Code .standard 32`.
* `Cslib.Algorithms.WordRAM.Refuter4n.gateReadsCode`: the live-gate reader test of one gate, shared
  by the reader search and the children search.
* `Cslib.Algorithms.WordRAM.Refuter4n.readerCode`: the reader search `pFindReader` on the memory
  image, a fixed `Code .standard 32`.

## Main results

* `Cslib.Algorithms.WordRAM.Refuter4n.exec_scanCode`: a scan leaves the first hit (`List.find?`)
  and the last hit plus one of its test within `N (T + 8) + 6` instructions, for a test of cost
  `T`.
* `Cslib.Algorithms.WordRAM.Refuter4n.exec_freshEqnCode`: `freshEqnCode` leaves `pFreshEqn N E P`
  within `13 E + 12` instructions.
* `Cslib.Algorithms.WordRAM.Refuter4n.exec_bothBitsCode`, `exec_otherBitCode`: the term searches
  leave their `List.find?` results within `13 N + 6` and `15 N + 6` instructions.
* `Cslib.Algorithms.WordRAM.Refuter4n.exec_gateReadsCode`: `gateReadsCode` leaves
  `(gates.testBit K && rowReads r p).toNat` within `18` instructions.
* `Cslib.Algorithms.WordRAM.Refuter4n.exec_readerCode`: `readerCode` leaves
  `(pFindReader N G P).getD N` within `28 N + 12` instructions.
-/

public section

namespace Cslib.Algorithms.WordRAM.Refuter4n

open Cslib.WordRAM
open Cslib.Algorithms.WordRAM.XORSATDense

namespace Reg

/-- The index of a scan (a register of the callee bank). -/
abbrev scanIdx : Fin 32 := 0

end Reg

open Reg (wT wQ wS)

/-! ### Scans over a range

`scanCode test` runs the test `test` for `K = 0, 1, …` below the bound in `Reg.passLen`; the test
leaves `p K` (as `0` or `1`) in `Reg.result`. The scan leaves the first `K` with `p K` (or the
bound if there is none, `List.find?`) in `Reg.wT`, and the last such `K` plus one (or `0`,
a `List.foldl`) in `Reg.wQ`. The searches of the packed step are scans. -/

/-- The first hit below `k + 1` (or the bound `N`) from the first hit below `k`. -/
private theorem find?_range_succ_getD (p : ℕ → Bool) {k N : ℕ} (hk : k < N) :
    ((List.range (k + 1)).find? p).getD N =
      if p k && (((List.range k).find? p).getD N == N) then k
      else ((List.range k).find? p).getD N := by
  rw [List.range_succ, List.find?_append]
  cases h : (List.range k).find? p with
  | none => cases hp : p k <;> simp [hp]
  | some j =>
    have hj : j < k := List.mem_range.1 (List.mem_of_find?_eq_some h)
    simp [show j ≠ N by omega]

private theorem foldl_range_succ (p : ℕ → Bool) (k : ℕ) :
    (List.range (k + 1)).foldl (fun a K => if p K then K + 1 else a) 0 =
      if p k then k + 1 else (List.range k).foldl (fun a K => if p K then K + 1 else a) 0 := by
  rw [List.range_succ, List.foldl_append]
  rfl

open Reg in
/-- The scan of the test `test` over `K < Reg.passLen` (`exec_scanCode`). -/
def scanCode (test : Code .standard 32) : Code .standard 32 :=
  .seq (ram[ scanIdx ← #0; wT ← passLen; wQ ← #0; wS ← #1 ])
    (.loop (.lt scanIdx passLen) (.seq test (ram[
      if result = wS then [
        if wT = passLen then [ wT ← scanIdx ] else [ wQ ← wQ ];
        wQ ← scanIdx + wS ] else [ wQ ← wQ ];
      scanIdx ← scanIdx + wS ])))

private theorem exec_scanTail {w N K F L : ℕ} (b : Bool) (z : Data 32)
    (hres : z.regs Reg.result = b.toNat) (hone : z.regs Reg.wS = 1)
    (hK : z.regs Reg.scanIdx = K) (hF : z.regs Reg.wT = F)
    (hL : z.regs Reg.wQ = L) (hN : z.regs Reg.passLen = N) (hfit : Fits w (K + 1)) :
    ∃ z', ExecWithin w (ram[
      if Reg.result = Reg.wS then [
        if Reg.wT = Reg.passLen then [ Reg.wT ← Reg.scanIdx ]
          else [ Reg.wQ ← Reg.wQ ];
        Reg.wQ ← Reg.scanIdx + Reg.wS ] else [ Reg.wQ ← Reg.wQ ];
      Reg.scanIdx ← Reg.scanIdx + Reg.wS ] : Code .standard 32) z z' 6 ∧
      z'.mem = z.mem ∧ z'.regs Reg.scanIdx = K + 1 ∧
      z'.regs Reg.wT = (if b && (F == N) then K else F) ∧
      z'.regs Reg.wQ = (if b then K + 1 else L) ∧
      ∀ i : Fin 32, (i ≠ Reg.scanIdx ∧ i ≠ Reg.wT ∧ i ≠ Reg.wQ) →
        z'.regs i = z.regs i := by
  refine WP.exists_execWithin ?_
  cases b <;> by_cases hFN : F = N
  all_goals
    wram_exec [hres, hone, hK, hF, hL, hN, hfit, hFN, Bool.toNat_false, Bool.toNat_true]
    refine ⟨rfl, by wram_simp, by wram_simp; simp [hFN, hF],
      by first | (wram_simp; done) | (wram_simp; simp),
      fun i hi => ?_⟩
    obtain ⟨h₁, h₂, h₃⟩ := hi
    fin_cases i <;> first | exact absurd rfl h₁ | exact absurd rfl h₂ | exact absurd rfl h₃ |
      wram_simp

/-- **A scan over a range.** Let the caller's state `x` hold the bound `N` in `Reg.passLen`, and
let `test` be a routine that, from any state with the memory of `x`, the registers from `14` on of
`x`, an index `K < N` in `Reg.scanIdx` and `1` in `Reg.wS`, leaves `(p K).toNat` in
`Reg.result` within `T` instructions, keeps the memory and keeps `Reg.scanIdx`, `Reg.wS`,
`Reg.wQ`, `Reg.wT` and every register from `14` on. At every width at which `N + 1`
fits, `scanCode test` leaves `((List.range N).find? p).getD N` in `Reg.wT` and
`(List.range N).foldl (fun a K => if p K then K + 1 else a) 0` in `Reg.wQ` within
`N (T + 8) + 6` instructions, keeping the memory and every register from `14` on. -/
theorem exec_scanCode {w N T : ℕ} (test : Code .standard 32) (p : ℕ → Bool) (x : Data 32)
    (hN : x.regs Reg.passLen = N) (hfit : Fits w (N + 1))
    (htest : ∀ z : Data 32, z.mem = x.mem → (∀ i : Fin 32, 14 ≤ i.val → z.regs i = x.regs i) →
      z.regs Reg.scanIdx < N → z.regs Reg.wS = 1 →
      ∃ z', ExecWithin w test z z' T ∧ z'.mem = z.mem ∧
        z'.regs Reg.result = (p (z.regs Reg.scanIdx)).toNat ∧
        ∀ i : Fin 32, (i = Reg.scanIdx ∨ i = Reg.wS ∨ i = Reg.wQ ∨
          i = Reg.wT ∨ 14 ≤ i.val) → z'.regs i = z.regs i) :
    ∃ y, ExecWithin w (scanCode test) x y (N * (T + 8) + 6) ∧ y.mem = x.mem ∧
      (∀ i : Fin 32, 14 ≤ i.val → y.regs i = x.regs i) ∧
      y.regs Reg.wT = ((List.range N).find? p).getD N ∧
      y.regs Reg.wQ = (List.range N).foldl (fun a K => if p K then K + 1 else a) 0 := by
  obtain ⟨y₀, e₀, m₀, k₀, f₀, l₀, o₀, r₀⟩ : ∃ y, ExecWithin w
      (ram[ Reg.scanIdx ← #0; Reg.wT ← Reg.passLen; Reg.wQ ← #0;
        Reg.wS ← #1 ] : Code .standard 32) x y 4 ∧ y.mem = x.mem ∧
      y.regs Reg.scanIdx = 0 ∧ y.regs Reg.wT = N ∧ y.regs Reg.wQ = 0 ∧
      y.regs Reg.wS = 1 ∧ ∀ i : Fin 32, 14 ≤ i.val → y.regs i = x.regs i := by
    have h1 : Fits w 1 := hfit.of_le (by omega)
    refine WP.exists_execWithin ?_
    wram_exec [hN, h1]
    exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, fun i hi => by
      fin_cases i <;> first | exact absurd hi (by decide) | wram_simp⟩
  let Inv (k : ℕ) (z : Data 32) : Prop :=
    z.mem = x.mem ∧ (∀ i : Fin 32, 14 ≤ i.val → z.regs i = x.regs i) ∧ z.regs Reg.wS = 1 ∧
      z.regs Reg.wT = ((List.range k).find? p).getD N ∧
      z.regs Reg.wQ = (List.range k).foldl (fun a K => if p K then K + 1 else a) 0
  have hbody (z : Data 32) (hz : Inv (z.regs Reg.scanIdx) z) (hlt : z.regs Reg.scanIdx < N) :
      ∃ z', ExecWithin w (.seq test (ram[
        if Reg.result = Reg.wS then [
          if Reg.wT = Reg.passLen then [ Reg.wT ← Reg.scanIdx ]
            else [ Reg.wQ ← Reg.wQ ];
          Reg.wQ ← Reg.scanIdx + Reg.wS ] else [ Reg.wQ ← Reg.wQ ];
        Reg.scanIdx ← Reg.scanIdx + Reg.wS ])) z z' (T + 6) ∧
        Inv (z.regs Reg.scanIdx + 1) z' ∧ z'.regs Reg.scanIdx = z.regs Reg.scanIdx + 1 := by
    obtain ⟨hm, hr, ho, hF, hL⟩ := hz
    set K := z.regs Reg.scanIdx with hK
    obtain ⟨z₁, e₁, m₁, s₁, r₁⟩ := htest z hm hr hlt ho
    obtain ⟨z₂, e₂, m₂, k₂, F₂, L₂, r₂⟩ := exec_scanTail (p K) z₁ s₁
      ((r₁ _ (by decide)).trans ho) (r₁ _ (by decide)) ((r₁ _ (by decide)).trans hF)
      ((r₁ _ (by decide)).trans hL) ((r₁ _ (by decide)).trans ((hr _ (by decide)).trans hN))
      (hfit.of_le (by omega))
    refine ⟨z₂, (e₁.seq e₂).mono le_rfl, ⟨by rw [m₂, m₁, hm], fun i hi => ?_, ?_, ?_, ?_⟩, k₂⟩
    · rw [r₂ i ⟨fun h => by subst h; exact absurd hi (by decide),
        fun h => by subst h; exact absurd hi (by decide),
        fun h => by subst h; exact absurd hi (by decide)⟩, r₁ i (.inr (.inr (.inr (.inr hi)))),
        hr i hi]
    · rw [r₂ _ ⟨by decide, by decide, by decide⟩, r₁ _ (by decide)]; exact ho
    · rw [F₂, find?_range_succ_getD p hlt]
    · rw [L₂, foldl_range_succ]
  obtain ⟨y₁, e₁, ⟨m₁, r₁, -, F₁, L₁⟩, -⟩ := ExecWithin.loop_count (index := Reg.scanIdx)
    (limit := Reg.passLen) Inv (fun z hz => (hz.2.1 _ (by decide)).trans hN) hbody
    (by rw [k₀]; omega) ⟨m₀, r₀, o₀, by rw [f₀, k₀]; rfl, by rw [l₀, k₀]; rfl⟩
  refine ⟨y₁, (e₀.seq e₁).mono ?_, m₁, r₁, F₁, L₁⟩
  rw [k₀, Nat.sub_zero, show T + 6 + 2 = T + 8 by omega]
  omega

/-! ### The fresh equation name -/

/-- Scratch registers of the tests. -/
private abbrev tA : Fin 32 := 1
private abbrev tV : Fin 32 := 2
private abbrev tS : Fin 32 := 3

open Reg in
/-- Test the alive flag (bit `N + 1`) of the equation word `Reg.scanIdx` of the table at
`Reg.passBase`. -/
private def aliveTest : Code .standard 32 := ram[
  tA ← passBase + scanIdx; tV ← *tA; tS ← argN + wS; tV ← tV >>> tS;
  result ← tV &&& wS ]

open Reg in
/-- `pFreshEqn` on the image: the equation table and its size, then the scan of the alive flags;
the fresh name is left in `Reg.wQ` (`exec_freshEqnCode`). -/
def freshEqnCode : Code .standard 32 :=
  .seq (ram[ wT ← argN + argN; wT ← wT + argN; wT ← base + wT; wQ ← #5;
    passBase ← wT + wQ; passLen ← numE ]) (scanCode aliveTest)

/-- **The fresh equation name on the memory image.** With the base address `b`, the name bound
`N` and the number `E` of equation words in `Reg.base`, `Reg.argN` and `Reg.numE`, for the image
of `P` at `b` with `E` word-sized equation words, `freshEqnCode` leaves `pFreshEqn N E P` in
`Reg.wQ` within `13 E + 12` instructions, at every width `w ≥ N + 2` at which
`b + 5 + 3 N + E + 1` fits. It keeps the memory and every register from `14` on except
`Reg.passBase` and `Reg.passLen`. -/
theorem exec_freshEqnCode {w b N E n : ℕ} {P : PackedState} (x : Data 32)
    (hb : x.regs Reg.base = b) (hN : x.regs Reg.argN = N) (hE : x.regs Reg.numE = E)
    (hw : N + 2 ≤ w) (haddr : Fits w (b + 5 + 3 * N + E + 1)) (hI : Stored ⟨b, N, E, n⟩ P x.mem)
    (hel : P.eqnRows.length = E) (heq : ∀ e < E, Fits w (P.eqnRows.getD e 0)) :
    ∃ y, ExecWithin w freshEqnCode x y (13 * E + 12) ∧ y.mem = x.mem ∧
      y.regs Reg.wQ = pFreshEqn N E P ∧
      ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.passBase → i ≠ Reg.passLen →
        y.regs i = x.regs i := by
  obtain ⟨y₀, e₀, m₀, p₀, l₀, r₀⟩ : ∃ y, ExecWithin w (ram[ wT ← Reg.argN + Reg.argN;
      wT ← wT + Reg.argN; wT ← Reg.base + wT; wQ ← #5; Reg.passBase ← wT + wQ;
      Reg.passLen ← Reg.numE ] : Code .standard 32) x y 6 ∧ y.mem = x.mem ∧
      y.regs Reg.passBase = b + 5 + 3 * N ∧ y.regs Reg.passLen = E ∧
      ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.passBase → i ≠ Reg.passLen →
        y.regs i = x.regs i := by
    have hf : Fits w (b + 5 + 3 * N) := haddr.of_le (by omega)
    refine WP.exists_execWithin ?_
    wram_exec [hb, hN, hE, hf]
    exact ⟨rfl, by wram_simp; omega, by wram_simp, fun i hi h₁ h₂ => by
      fin_cases i <;> first | exact absurd hi (by decide) | exact absurd rfl h₁ |
        exact absurd rfl h₂ | wram_simp⟩
  have hN₀ : y₀.regs Reg.argN = N := (r₀ _ (by decide) (by decide) (by decide)).trans hN
  obtain ⟨y₁, e₁, m₁, r₁, -, L₁⟩ := exec_scanCode (T := 5) aliveTest
    (fun e => (P.eqnRows.getD e 0).testBit (N + 1)) y₀ l₀ (haddr.of_le (by omega))
    (fun z hm hr hlt ho => by
      have hp : z.regs Reg.passBase = b + 5 + 3 * N := (hr _ (by decide)).trans p₀
      have hNz : z.regs Reg.argN = N := (hr _ (by decide)).trans hN₀
      have hv : z.mem (b + 5 + 3 * N + z.regs Reg.scanIdx) =
          P.eqnRows.getD (z.regs Reg.scanIdx) 0 := by
        rw [hm, m₀]; exact hI.eqnRow (e := z.regs Reg.scanIdx) (by omega)
      have hfv := heq _ hlt
      have hbit := Bool.toNat_le ((P.eqnRows.getD (z.regs Reg.scanIdx) 0).testBit (N + 1))
      have h1 : Fits w 1 := haddr.of_le (by omega)
      have hf : Fits w (b + 5 + 3 * N + z.regs Reg.scanIdx) := haddr.of_le (by omega)
      have hfN : Fits w (N + 1) := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
        (Nat.pow_le_pow_right (by decide) (by omega))
      refine WP.exists_execWithin ?_
      wram_exec [aliveTest, hp, hNz, hv, hfv, hf, ho, hfN, Nat.shiftRight_and_one]
      exact ⟨rfl, by wram_simp, fun i hi => by
        rcases hi with rfl | rfl | rfl | rfl | hi
        all_goals first | wram_simp |
          (fin_cases i <;> first | exact absurd hi (by decide) | wram_simp)⟩)
  refine ⟨y₁, (e₀.seq e₁).mono (by omega), by rw [m₁, m₀], ?_, fun i hi h₁ h₂ => ?_⟩
  · rw [L₁]; rfl
  · rw [r₁ i hi, r₀ i hi h₁ h₂]

/-! ### The term searches of the constraint deletion -/

open Reg in
/-- Bit `Reg.scanIdx` of both `Reg.argA` and `Reg.argD`. -/
private def bothBitsTest : Code .standard 32 := ram[
  tA ← argA >>> scanIdx; tA ← tA &&& wS; tV ← argD >>> scanIdx; tV ← tV &&& wS;
  result ← tA &&& tV ]

/-- The least name below `Reg.passLen` that is a bit of both `Reg.argA` and `Reg.argD`, into
`Reg.wT` (`exec_bothBitsCode`). -/
def bothBitsCode : Code .standard 32 := scanCode bothBitsTest

/-- **The least common bit.** With words `W` and `A` in `Reg.argA` and `Reg.argD` and the bound
`N` in `Reg.passLen`, `bothBitsCode` leaves `((List.range N).find? fun i => W.testBit i &&
A.testBit i).getD N` in `Reg.wT` within `13 N + 6` instructions, at every width at which
`W`, `A` and `N + 1` fit, keeping the memory and every register from `14` on. -/
theorem exec_bothBitsCode {w N W A : ℕ} (x : Data 32) (hW : x.regs Reg.argA = W)
    (hA : x.regs Reg.argD = A) (hN : x.regs Reg.passLen = N) (hfW : Fits w W) (hfA : Fits w A)
    (hfit : Fits w (N + 1)) :
    ∃ y, ExecWithin w bothBitsCode x y (13 * N + 6) ∧ y.mem = x.mem ∧
      (∀ i : Fin 32, 14 ≤ i.val → y.regs i = x.regs i) ∧
      y.regs Reg.wT = ((List.range N).find? fun i => W.testBit i && A.testBit i).getD N := by
  obtain ⟨y, hy, hm, hr, hF, -⟩ := exec_scanCode (T := 5) bothBitsTest
    (fun i => W.testBit i && A.testBit i) x hN hfit (fun z _ hr _ ho => by
      have hWz : z.regs Reg.argA = W := (hr _ (by decide)).trans hW
      have hAz : z.regs Reg.argD = A := (hr _ (by decide)).trans hA
      have hb : ∀ b : Bool, Fits w b.toNat := fun b =>
        (hfit.of_le (by omega : 1 ≤ N + 1)).of_le (Bool.toNat_le b)
      refine WP.exists_execWithin ?_
      wram_exec [bothBitsTest, hWz, hAz, ho, hfW, hfA, hb, Nat.shiftRight_and_one,
        Bool.toNat_and_toNat]
      exact ⟨rfl, by wram_simp, fun i hi => by
        rcases hi with rfl | rfl | rfl | rfl | hi
        all_goals first | wram_simp |
          (fin_cases i <;> first | exact absurd hi (by decide) | wram_simp)⟩)
  exact ⟨y, hy.mono (by omega), hm, hr, hF⟩

open Reg in
/-- Bit `Reg.scanIdx` of `Reg.argA`, when `Reg.scanIdx` is not `Reg.argB`. -/
private def otherBitTest : Code .standard 32 := ram[
  tA ← argA >>> scanIdx; tA ← tA &&& wS; tV ← #1;
  if scanIdx = argB then [ tV ← #0 ] else [ tV ← tV ];
  result ← tA &&& tV ]

/-- The least name below `Reg.passLen` other than `Reg.argB` that is a bit of `Reg.argA`, into
`Reg.wT` (`exec_otherBitCode`). -/
def otherBitCode : Code .standard 32 := scanCode otherBitTest

/-- **The least other bit.** With a word `W` in `Reg.argA`, a name `v` in `Reg.argB` and the bound
`N` in `Reg.passLen`, `otherBitCode` leaves `((List.range N).find? fun i => W.testBit i &&
i != v).getD N` in `Reg.wT` within `15 N + 6` instructions, at every width at which `W`
and `N + 1` fit, keeping the memory and every register from `14` on. -/
theorem exec_otherBitCode {w N W v : ℕ} (x : Data 32) (hW : x.regs Reg.argA = W)
    (hv : x.regs Reg.argB = v) (hN : x.regs Reg.passLen = N) (hfW : Fits w W)
    (hfit : Fits w (N + 1)) :
    ∃ y, ExecWithin w otherBitCode x y (15 * N + 6) ∧ y.mem = x.mem ∧
      (∀ i : Fin 32, 14 ≤ i.val → y.regs i = x.regs i) ∧
      y.regs Reg.wT = ((List.range N).find? fun i => W.testBit i && i != v).getD N := by
  obtain ⟨y, hy, hm, hr, hF, -⟩ := exec_scanCode (T := 7) otherBitTest
    (fun i => W.testBit i && i != v) x hN hfit (fun z _ hr _ ho => by
      have hWz : z.regs Reg.argA = W := (hr _ (by decide)).trans hW
      have hvz : z.regs Reg.argB = v := (hr _ (by decide)).trans hv
      have h1 : Fits w 1 := hfit.of_le (by omega)
      have hb : ∀ b : Bool, Fits w b.toNat := fun b => h1.of_le (Bool.toNat_le b)
      refine WP.exists_execWithin ?_
      have hand1 : ∀ a : Bool, a.toNat &&& 1 = a.toNat := fun a => by
        simpa using Bool.toNat_and_toNat a true
      unfold otherBitTest
      by_cases hK : z.regs Reg.scanIdx = v
      all_goals
        wram_exec [hWz, hvz, ho, hfW, h1, hb, hK, Nat.shiftRight_and_one, hand1, Nat.and_zero]
        refine ⟨rfl, ?_, fun i hi => ?_⟩
        · wram_simp
          first
            | (rw [hK, bne_self_eq_false, Bool.and_false]; rfl)
            | rw [bne_iff_ne.mpr hK, Bool.and_true]
        · rcases hi with rfl | rfl | rfl | rfl | hi
          all_goals first | wram_simp |
            (fin_cases i <;> first | exact absurd hi (by decide) | wram_simp))
  exact ⟨y, hy.mono (by omega), hm, hr, hF⟩

/-! ### The reader search -/

/-- Scratch registers of the reader test. -/
private abbrev t₄ : Fin 32 := 4
private abbrev t₅ : Fin 32 := 5

open Reg in
/-- Whether the gate `Reg.scanIdx` is live (its bit of the gate mask in `Reg.argA`) and reads the
name `Reg.argB` (`rowReads` of its row in the gate table at `Reg.passBase`), into `Reg.result`
(`exec_gateReadsCode`). The reader search and the children search share it. -/
def gateReadsCode : Code .standard 32 := ram[
  tA ← argA >>> scanIdx; tA ← tA &&& wS;
  tV ← scanIdx + scanIdx; tV ← tV + scanIdx; tV ← passBase + tV; tV ← tV + wS; tS ← *tV;
  tV ← tV + wS; tV ← *tV;
  t₄ ← wS + wS; t₄ ← argB + t₄;
  t₅ ← #0; if tS = t₄ then [ t₅ ← #1 ] else [ if tV = t₄ then [ t₅ ← #1 ] else [ t₅ ← t₅ ] ];
  result ← tA &&& t₅ ]

/-- **The live-gate reader test.** For the gate `K` in `Reg.scanIdx`, a gate mask in `Reg.argA`,
a gate table at `G` in `Reg.passBase` with the row `r` of `K`, and a name `p` in `Reg.argB`,
`gateReadsCode` leaves `(gates.testBit K && rowReads r p).toNat` in `Reg.result` within `18`
instructions, at every width at which `G + 3 K + 2`, `p + 2` and the mask fit. It keeps the memory
and the registers `Reg.scanIdx`, `Reg.wS`, `Reg.wQ`, `Reg.wT` and every register from `14` on. -/
theorem exec_gateReadsCode {w G K p gates : ℕ} {r : GateRow} (z : Data 32)
    (hK : z.regs Reg.scanIdx = K) (ho : z.regs Reg.wS = 1) (hA : z.regs Reg.argA = gates)
    (hG : z.regs Reg.passBase = G) (hp : z.regs Reg.argB = p) (hrow : GateRowAt G K r z.mem)
    (hf : Fits w (G + 3 * K + 2)) (hfp : Fits w (p + 2)) (hgates : Fits w gates) :
    ∃ z', ExecWithin w gateReadsCode z z' 18 ∧ z'.mem = z.mem ∧
      z'.regs Reg.result = (gates.testBit K && rowReads r p).toNat ∧
      ∀ i : Fin 32, (i = Reg.scanIdx ∨ i = Reg.wS ∨ i = Reg.wQ ∨
        i = Reg.wT ∨ 14 ≤ i.val) → z'.regs i = z.regs i := by
  obtain ⟨-, hl, hr⟩ := hrow.words
  have hf₁ : Fits w (G + (K + K + K) + 1 + 1) := hf.of_le (by omega)
  have hf₂ : Fits w (G + (K + K + K) + 1) := hf.of_le (by omega)
  have hf₃ : Fits w (G + (K + K + K)) := hf.of_le (by omega)
  have hf₄ : Fits w (K + K + K) := hf.of_le (by omega)
  have hf₅ : Fits w (K + K) := hf.of_le (by omega)
  have h1 : Fits w 1 := hfp.of_le (by omega)
  have h2 : Fits w 2 := hfp.of_le (by omega)
  have h11 : (1 : ℕ) + 1 = 2 := rfl
  have hb : ∀ c : Bool, Fits w c.toNat := fun c => h1.of_le (Bool.toNat_le c)
  have hand1 : ∀ a : Bool, a.toNat &&& 1 = a.toNat := fun a => by
    simpa using Bool.toNat_and_toNat a true
  have ht : (gates.testBit K && rowReads r p) =
      (gates.testBit K && (decide (r.left = p + 2) || decide (r.right = p + 2))) := by
    simp only [rowReads]
  rw [ht]
  refine WP.exists_execWithin ?_
  unfold gateReadsCode
  by_cases hL : r.left = p + 2 <;> by_cases hR : r.right = p + 2 <;>
    wram_exec [hK, hA, hG, hp, ho, hl, hr, hf₁, hf₂, hf₃, hf₄, hf₅, hfp, h1, h2, h11, hb, hgates,
      hL, hR, Nat.shiftRight_and_one, Bool.toNat_and_toNat, hand1, Nat.and_zero,
      Bool.toNat_le] <;>
    refine ⟨rfl, ?_, fun i hi => ?_⟩ <;>
    first
      | (rcases hi with rfl | rfl | rfl | rfl | hi
         all_goals first | wram_simp |
           (fin_cases i <;> first | exact absurd hi (by decide) | wram_simp))
      | (wram_simp; simp_all)

open Reg in
/-- Whether the gate `Reg.scanIdx` is a gate other than `Reg.argB` that reads `Reg.argB`: `0` for
the gate `Reg.argB` itself, the live-gate reader test otherwise. -/
private def readerTest : Code .standard 32 :=
  .branch (.eq scanIdx argB) (ram[ result ← #0 ]) gateReadsCode

open Reg in
/-- `pFindReader` on the image: the gate mask, the gate table, then the scan; the reader (or `N`)
is left in `Reg.wT` (`exec_readerCode`). -/
def readerCode : Code .standard 32 :=
  .seq (ram[ wT ← #2; wT ← base + wT; argA ← *wT; wQ ← #5; passBase ← base + wQ;
    passLen ← argN ]) (scanCode readerTest)

/-- **The reader search on the memory image.** With the base address `b`, the name bound `N` and
a gate name `G < N` in `Reg.base`, `Reg.argN` and `Reg.argB`, for the image of `P` at `b` with
`N` gate rows and a word-sized gate mask, `readerCode` leaves `(pFindReader N G P).getD N` in
`Reg.wT` within `28 N + 12` instructions, at every width `w ≥ N + 2` at which `b + 5 + 3 N`
fits. It keeps the memory and every register from `14` on except `Reg.argA`, `Reg.passBase` and
`Reg.passLen`. -/
theorem exec_readerCode {w b N E n G : ℕ} {P : PackedState} (x : Data 32)
    (hb : x.regs Reg.base = b) (hN : x.regs Reg.argN = N) (hG : x.regs Reg.argB = G)
    (hGN : G < N) (hw : N + 2 ≤ w) (haddr : Fits w (b + 5 + 3 * N))
    (hI : Stored ⟨b, N, E, n⟩ P x.mem) (hgl : P.gateRows.length = N) (hgates : Fits w P.gates) :
    ∃ y, ExecWithin w readerCode x y (28 * N + 12) ∧ y.mem = x.mem ∧
      y.regs Reg.wT = (pFindReader N G P).getD N ∧
      ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.argA → i ≠ Reg.passBase → i ≠ Reg.passLen →
        y.regs i = x.regs i := by
  have hg : x.mem (b + 2) = P.gates := hI.gates
  obtain ⟨y₀, e₀, m₀, a₀, p₀, l₀, r₀⟩ : ∃ y, ExecWithin w (ram[ wT ← #2; wT ← Reg.base + wT;
      Reg.argA ← *wT; wQ ← #5; Reg.passBase ← Reg.base + wQ; Reg.passLen ← Reg.argN ] :
      Code .standard 32) x y 6 ∧ y.mem = x.mem ∧ y.regs Reg.argA = P.gates ∧
      y.regs Reg.passBase = b + 5 ∧ y.regs Reg.passLen = N ∧
      ∀ i : Fin 32, 14 ≤ i.val → i ≠ Reg.argA → i ≠ Reg.passBase → i ≠ Reg.passLen →
        y.regs i = x.regs i := by
    have hf : Fits w (b + 5) := haddr.of_le (by omega)
    refine WP.exists_execWithin ?_
    wram_exec [hb, hN, hg, hf]
    exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, fun i hi h₁ h₂ h₃ => by
      fin_cases i <;> first | exact absurd hi (by decide) | exact absurd rfl h₁ |
        exact absurd rfl h₂ | exact absurd rfl h₃ | wram_simp⟩
  have hG₀ : y₀.regs Reg.argB = G := (r₀ _ (by decide) (by decide) (by decide) (by decide)).trans hG
  have hNw : Fits w (N + 1) := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨y₁, e₁, m₁, r₁, F₁, -⟩ := exec_scanCode (T := 20) readerTest
    (fun K => P.gates.testBit K && (decide (K ≠ G) &&
      (decide ((P.gateRows.getD K ⟨0, 0, 0⟩).left = G + 2) ||
        decide ((P.gateRows.getD K ⟨0, 0, 0⟩).right = G + 2)))) y₀ l₀ hNw
    (fun z hm hr hlt ho => by
      have hAz : z.regs Reg.argA = P.gates := (hr _ (by decide)).trans a₀
      have hPz : z.regs Reg.passBase = b + 5 := (hr _ (by decide)).trans p₀
      have hGz : z.regs Reg.argB = G := (hr _ (by decide)).trans hG₀
      have hrow : GateRowAt (b + 5) (z.regs Reg.scanIdx)
          (P.gateRows.getD (z.regs Reg.scanIdx) ⟨0, 0, 0⟩) z.mem := by
        rw [hm, m₀]; exact hI.gateRow (by omega)
      by_cases hKG : z.regs Reg.scanIdx = G
      · have hc : (Cond.eq Reg.scanIdx Reg.argB).Holds z := by rw [Cond.holds_eq, hKG, hGz]
        have h0 : Fits w 0 := fits_zero w
        obtain ⟨z', e, m, t, k⟩ : ∃ y, ExecWithin w (ram[ Reg.result ← #0 ] : Code .standard 32) z
            y 1 ∧ y.mem = z.mem ∧ y.regs Reg.result = 0 ∧
            ∀ i : Fin 32, i ≠ Reg.result → y.regs i = z.regs i := by
          refine WP.exists_execWithin ?_
          wram_exec [h0]
          exact ⟨rfl, by wram_simp, fun i h₁ => by
            fin_cases i <;> first | exact absurd rfl h₁ | wram_simp⟩
        refine ⟨z', (ExecWithin.branch_pos hc e).mono (by omega), m, ?_, fun i hi => k i ?_⟩
        · rw [t, hKG]; simp
        · rintro rfl
          rcases hi with h | h | h | h | h <;> exact absurd h (by decide)
      · have hc : ¬ (Cond.eq Reg.scanIdx Reg.argB).Holds z := by
          rw [Cond.holds_eq, hGz]; exact hKG
        obtain ⟨z', e, m, t, k⟩ := exec_gateReadsCode z rfl ho hAz hPz hGz hrow
          (haddr.of_le (by omega)) (hNw.of_le (by omega)) hgates
        refine ⟨z', (ExecWithin.branch_neg hc e).mono (by omega), m, ?_, k⟩
        rw [t]; simp [hKG, rowReads])
  refine ⟨y₁, (e₀.seq e₁).mono (by omega), by rw [m₁, m₀], F₁, fun i hi h₁ h₂ h₃ => ?_⟩
  rw [r₁ i hi, r₀ i hi h₁ h₂ h₃]

end Cslib.Algorithms.WordRAM.Refuter4n
