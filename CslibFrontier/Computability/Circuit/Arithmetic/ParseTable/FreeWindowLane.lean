/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.FreeWindowAdvice
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.FreeWindowWriter
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecordAddresses
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyLiteralSlices
import Mathlib.Data.List.GetD

/-!
# The window record of a lane and its static header

The local verifier splits `2 ^ (hLanes + low)` rows into `2 ^ hLanes` lanes of `2 ^ low` rows.
The first `pad = 2 ^ (hLanes + low) - (mLit + clock)` rows are blank, the next `mLit` hold the
literals of the free diagram and the last `clock` hold the ticks. So lane `ℓ` covers the
literals `[ℓ * 2 ^ low - pad, (ℓ + 1) * 2 ^ low - pad)`, clipped to `[0, mLit)`. The literals
are a record area of `R * (2 * n - 1) * 6` words, then `R` rows of `n` addresses, then the query
words.

`freeWindowForLane` is the window record `FreeWindowParams` of lane `ℓ`: its literal window, the
advice slices of the links and gates that the window reads, located on the augmented DAG of the
empty advice slice by `windowLinkRange` and `windowGateRange`, and the query words inside the
window. The local verifier cannot build that DAG. It computes the lane fields with
`ComputeWindowRanges.code` from the static header `freeWindowConfig` and the two tables
`windowArgTable` and `windowGateTable`. `ranges_eq_freeWindowForLane` shows that the header and
the tables give the fields of `freeWindowForLane`.

## Main definitions

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.freeWindowForLane`: the window record
  of a lane.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.freeWindowConfig`: the static 20-word
  header of the window computation.

## Main results

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.ranges_eq_freeWindowForLane`:
  `WindowConfig.ranges` of `freeWindowConfig` and the two tables gives the lane fields of
  `freeWindowForLane`, and both advice slices lie in the advice.
* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.freeWindowForLane_querySlice_getD`: the
  query words of the window record are the query `ν` at the query literals of the window.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM.RegisterTrace.Compiler Cslib.WordRAM.RegisterTrace.Jobs
open Cslib.WordRAM.Probe.NativeTraceCheck Cslib.WordRAM.RegisterTrace.Compiler.Butterfly
open Cslib.Circuits.Arithmetic.ParseTable.RecordWords

variable (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
  (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
  (family : PublicControl.Family) (alu : ExactArithmetic.Family)
  {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (pc : ℕ) (dst : Fin 23)

/-- The window record of lane `ℓ`. The window is `[first, first + count)`, the literals
`[ℓ * 2 ^ low - pad, (ℓ + 1) * 2 ^ low - pad)` clipped to `[0, mLit)`, with
`pad = 2 ^ (hLanes + low) - (mLit + clock)`. The link and gate slices of the advice `adviceV` are
`windowLinkRange` and `windowGateRange` of the window, with the literal rows of `n` addresses
from `R * (2 * n - 1) * 6` on, each after a header of `headLen` addresses. The query
words are `ν` at the query literals `[qBase, qBase + counterSpan (n * 2) sz n)` inside the
window, with `qBase = R * (2 * n - 1) * 6 + R * n`. -/
@[expose] def freeWindowForLane (origStartRow : List ℕ)
    (adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1)))) (headLen : ℕ)
    (R wc sz hLanes low clock mLit : ℕ) (ν : Param (n * 2) sz n →₀ ℕ) (ℓ : ℕ) :
    FreeWindowParams :=
  let pad := 2 ^ (hLanes + low) - (mLit + clock)
  let base := ℓ * 2 ^ low
  let first := LiteralSlices.cut pad mLit base
  let count := LiteralSlices.count pad mLit base (2 ^ low)
  let rL := windowLinkRange emit addr sel cmp family alu w n t p pc dst adviceV.length first count
  let rG := windowGateRange emit addr sel cmp family alu w n t p pc dst adviceV.length
    (R * (2 * n - 1) * 6) n headLen first count
  let qBase := R * (2 * n - 1) * 6 + R * n
  let qStart := max first qBase
  let qEnd := min (first + count) (qBase + counterSpan (n * 2) sz n)
  let querySlice := (List.range (qEnd - qStart)).map fun i =>
    let a := qStart + i
    if ha : a - qBase < counterSpan (n * 2) sz n then
      ν ((counterIndex (n * 2) sz n).symm ⟨a - qBase, ha⟩)
    else 0
  { w := w, n := n, t := t, pc := pc, origStartRow := origStartRow,
    adviceLen := adviceV.length, R := R, sz := sz, wc := wc, first := first, count := count,
    baseL := rL.1,
    addrsL := ((adviceV.map (·.1.val)).drop rL.1).take rL.2,
    valsL := ((adviceV.map (·.2.val)).drop rL.1).take rL.2,
    baseG := rG.1,
    addrsG := ((adviceV.map (·.1.val)).drop rG.1).take rG.2,
    valsG := ((adviceV.map (·.2.val)).drop rG.1).take rG.2,
    querySlice := querySlice }

/-- **Query words of a window.** At a query literal `a` of the window of lane `ℓ`, the query
words of `freeWindowForLane`, read from the first query literal of the window on, hold `ν` at
the parameter of `a`. -/
theorem freeWindowForLane_querySlice_getD (origStartRow : List ℕ)
    (adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1)))) (headLen : ℕ)
    (R wc sz hLanes low clock mLit : ℕ) (ν : Param (n * 2) sz n →₀ ℕ) (ℓ a : ℕ) :
    let x := freeWindowForLane emit addr sel cmp family alu w n t p pc dst origStartRow adviceV
      headLen R wc sz hLanes low clock mLit ν ℓ
    let qBase := R * (2 * n - 1) * 6 + R * n
    x.first ≤ a → a < x.first + x.count → (ha1 : qBase ≤ a) →
      (ha2 : a < qBase + counterSpan (n * 2) sz n) →
      x.querySlice.getD (a - max x.first qBase) 0 =
        ν ((counterIndex (n * 2) sz n).symm ⟨a - qBase, by omega⟩) := by
  intro x qBase h1 h2 ha1 ha2
  have hlt : a - max x.first qBase <
      min (x.first + x.count) (qBase + counterSpan (n * 2) sz n) - max x.first qBase := by omega
  have hq : max x.first qBase + (a - max x.first qBase) = a := by omega
  have hget : x.querySlice.getD (a - max x.first qBase) 0 =
      if ha : max x.first qBase + (a - max x.first qBase) - qBase < counterSpan (n * 2) sz n then
        ν ((counterIndex (n * 2) sz n).symm ⟨max x.first qBase + (a - max x.first qBase) - qBase,
          ha⟩)
      else 0 := by
    dsimp only [x, freeWindowForLane]
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hlt),
      List.getElem_map, List.getElem_range]
    rfl
  rw [hget]
  simp only [hq, dite_eq_left (show a - qBase < counterSpan (n * 2) sz n by omega)]

/-- The static 20-word header of the window computation for advice of length `adviceLen`: the
lane parameters of `freeWindowForLane`, the literal layout read by `vertBound` (rows of `n`
addresses from `R * (2 * n - 1) * 6` on, each after a header of `headLen` addresses), the query
literals, and the input count, slot and gate offsets and padding of the advice sorter of the
augmented DAG of the empty advice slice, whose depth is `d = Nat.clog 2 (adviceLen + t)`. The
words `winConstPtr`, `winConstLen`, `argTblPtr`, `gateTblPtr` and `mBase` are passed through:
they locate the shared prefix of the window encoding, its length, the two tables and the query
words. -/
@[expose] def freeWindowConfig (headLen adviceLen R sz hLanes low clock mLit : ℕ)
    (winConstPtr winConstLen argTblPtr gateTblPtr mBase : ℕ) : WindowConfig :=
  let D0 := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst adviceLen 0 [] []
  let d := Nat.clog 2 (adviceLen + t)
  { winConstPtr := winConstPtr
    winConstLen := winConstLen
    mLit := mLit
    pad := 2 ^ (hLanes + low) - (mLit + clock)
    twoLow := 2 ^ low
    adviceLen := adviceLen
    litBase := R * (2 * n - 1) * 6
    nVal := n
    headLen := headLen
    inputs := augmentedInputWidth r (w + 1) n t pc
    gOff := D0.cache.size (augmentedDagAdviceSubIdx t p - 3) + 2
    kOff := D0.cache.arity (augmentedDagAdviceSubIdx t p - 3)
    zPad := 2 ^ d - (adviceLen + t)
    dSub1 := d - 1
    twoPowDSub1 := 2 ^ (d - 1)
    gateTblPtr := gateTblPtr
    argTblPtr := argTblPtr
    qBase := R * (2 * n - 1) * 6 + R * n
    qSpan := counterSpan (n * 2) sz n
    mBase := mBase }

/-- **Number of query words of a window.** The query words of `freeWindowForLane` number
`WindowConfig.ranges` of `freeWindowConfig` says: the query literals of the window, whatever the
advice length. -/
theorem freeWindowForLane_querySlice_length (origStartRow : List ℕ)
    (adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1)))) (headLen : ℕ)
    (R wc sz hLanes low clock mLit : ℕ) (ν : Param (n * 2) sz n →₀ ℕ) (ℓ : ℕ)
    (winConstPtr winConstLen argTblPtr gateTblPtr mBase : ℕ) :
    (freeWindowForLane emit addr sel cmp family alu w n t p pc dst origStartRow adviceV
      headLen R wc sz hLanes low clock mLit ν ℓ).querySlice.length =
    ((freeWindowConfig emit addr sel cmp family alu w n t p pc dst headLen adviceV.length R sz
      hLanes low clock mLit winConstPtr winConstLen argTblPtr gateTblPtr mBase).ranges
      (windowArgTable emit addr sel cmp family alu w n t p pc dst adviceV.length)
      (windowGateTable emit addr sel cmp family alu w n t p pc dst adviceV.length) ℓ).qLen := by
  simp only [freeWindowForLane, List.length_map, List.length_range]
  rfl

/-- **The header computes the window record.** For advice of length `L` with `2 ≤ L + t`,
`WindowConfig.ranges` of `freeWindowConfig` and the tables `windowArgTable` and
`windowGateTable` gives the literal window, the starts and lengths of both advice slices and the
number of query words of `freeWindowForLane`. Both advice slices lie in `[0, L)`, and the address
lists of `freeWindowForLane` have the lengths of `windowLinkRange` and `windowGateRange`. -/
theorem ranges_eq_freeWindowForLane (origStartRow : List ℕ)
    (adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1)))) (headLen : ℕ)
    (R wc sz hLanes low clock mLit : ℕ) (ν : Param (n * 2) sz n →₀ ℕ) (ℓ : ℕ)
    (winConstPtr winConstLen argTblPtr gateTblPtr mBase : ℕ) (ht : 2 ≤ adviceV.length + t) :
    let cfg := freeWindowConfig emit addr sel cmp family alu w n t p pc dst headLen
      adviceV.length R sz hLanes low clock mLit winConstPtr winConstLen argTblPtr gateTblPtr mBase
    let argTbl := windowArgTable emit addr sel cmp family alu w n t p pc dst adviceV.length
    let gateTbl := windowGateTable emit addr sel cmp family alu w n t p pc dst adviceV.length
    let res := cfg.ranges argTbl gateTbl ℓ
    let win := freeWindowForLane emit addr sel cmp family alu w n t p pc dst origStartRow adviceV
      headLen R wc sz hLanes low clock mLit ν ℓ
    win.first = res.first ∧ win.count = res.count ∧
    win.baseL = res.baseL ∧ win.addrsL.length = res.lenL ∧
    win.baseG = res.baseG ∧ win.addrsG.length = res.lenG ∧
    win.querySlice.length = res.qLen ∧
    win.baseL + win.addrsL.length ≤ adviceV.length ∧
    win.baseG + win.addrsG.length ≤ adviceV.length ∧
    (windowLinkRange emit addr sel cmp family alu w n t p pc dst adviceV.length win.first
      win.count).2 = win.addrsL.length ∧
    (windowGateRange emit addr sel cmp family alu w n t p pc dst adviceV.length
      (R * (2 * n - 1) * 6) n headLen
      win.first win.count).2 = win.addrsG.length := by
  intro cfg argTbl gateTbl res win
  have hd : 1 ≤ Nat.clog 2 (adviceV.length + t) := Nat.clog_pos (by decide) (by omega)
  have hFirst : win.first = res.first := rfl
  have hCount : win.count = res.count := rfl
  have hL : windowLinkRange emit addr sel cmp family alu w n t p pc dst adviceV.length win.first
      win.count = (res.baseL, res.lenL) := by
    simpa only [res, WindowConfig.ranges, cfg, freeWindowConfig, argTbl, hFirst, hCount] using
      windowLinkRange_eq_offset emit addr sel cmp family alu w n t p pc dst adviceV.length hd
        win.first win.count
  have hG : windowGateRange emit addr sel cmp family alu w n t p pc dst adviceV.length
      (R * (2 * n - 1) * 6) n headLen
      win.first win.count = (res.baseG, res.lenG) := by
    simpa only [res, WindowConfig.ranges, cfg, freeWindowConfig, gateTbl, hFirst, hCount] using
      windowGateRange_eq_offset emit addr sel cmp family alu w n t p pc dst adviceV.length hd
        (R * (2 * n - 1) * 6) n headLen
        win.first win.count
  have hBound : res.baseL + res.lenL ≤ adviceV.length ∧
      res.baseG + res.lenG ≤ adviceV.length := by
    dsimp only [res, WindowConfig.ranges, cfg, freeWindowConfig]
    omega
  have hSlice {rng : ℕ × ℕ} {a b : ℕ} (h : rng = (a, b)) (hb : a + b ≤ adviceV.length) :
      (((adviceV.map (·.1.val)).drop rng.1).take rng.2).length = b := by grind
  have hLlen : win.addrsL.length = res.lenL := hSlice hL hBound.1
  have hGlen : win.addrsG.length = res.lenG := hSlice hG hBound.2
  have hBaseL : win.baseL = res.baseL := congrArg Prod.fst hL
  have hBaseG : win.baseG = res.baseG := congrArg Prod.fst hG
  exact ⟨rfl, rfl, hBaseL, hLlen, hBaseG, hGlen,
    freeWindowForLane_querySlice_length emit addr sel cmp family alu w n t p pc dst origStartRow
      adviceV headLen R wc sz hLanes low clock mLit ν ℓ winConstPtr winConstLen argTblPtr
      gateTblPtr mBase,
    by rw [hBaseL, hLlen]; exact hBound.1, by rw [hBaseG, hGlen]; exact hBound.2,
    by rw [hL, hLlen], by rw [hG, hGlen]⟩

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
