/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Init
public import CslibFrontier.Computability.ExternalMemory.IdealCache
public import CslibFrontier.Computability.ExternalMemory.Scan
public import CslibFrontier.Computability.ExternalMemory.BTree

/-!
# Tests for external-memory and ideal-cache demand-paging models

Kernel-checked boundary witnesses and concrete evaluations for:
1. `blockOf`, `contiguousBlocks`, and exact aligned vs unaligned linear scan block counts
   (exercising the tight `⌈n / B⌉ + 1` unaligned straddling boundary and `n = 0`).
2. Cyclic `(k + 1)`-block thrashing separating `lruIOCost P ∅` (`k = 2`), `idealIOCost P ∅`, and
   doubled-memory `lruIOCost P.doubleMem ∅` (`2k = 4`), plus a non-divisible `(M, B) = (5, 3)`
   witness (`cacheBlocks = 1`, `doubleMem.cacheBlocks = 3`) for the `2×` LRU-vs-ideal-cache
   replacement competitiveness lemma.
3. Simultaneous Word-RAM instruction-count (`41` steps), exact sum (`21`), and single-block-cache
   (`M = B = 4`) external-memory I/O (`3 = ⌈6 / 4⌉ + 1`) certification of `Scan.scanProgram`.
4. Concrete `eval`, `queryTrace`, `rangeVisits`, `IsWF`, `DenotesRanked`, and exact `lruIOCost`
   evaluations for B-tree `lookupR`, `minR`, `maxR`, `rankR`, and `rangeR` on a well-formed
   minimum-degree `t = 3` B-tree under both single-block and block-aligned word layouts.
5. Boundary witnesses for `idealIOCost : ℕ∞`: an oversized initial cache (`cacheBlocks = 1`,
   `s₀ = {0, 1}`) evaluates to `⊤` on both nonempty request lists and `[]`, contrasted with a
   valid initial cache `s₀ = {0}` yielding finite costs `0` (on `[]` and hits) and `1` (on a miss).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.ExternalMemory

open PFunctor.FreeM Cslib.DataStructure Cslib.DataStructure.Online Cslib.DataStructure.Paging
open Cslib.DataStructure.BTree Cslib.DataStructure.BTree.NodeAccess
open Cslib.WordRAM Cslib.ExternalMemory Cslib.ExternalMemory.Scan

/-! ### Block mapping and aligned vs unaligned scan boundaries -/

/-- Single-block cache (`M = B = 4`, `cacheBlocks = 1`). -/
def paramsOneBlock : Params := ⟨4, 4, by decide, by decide⟩

/-- Two-block cache (`M = 8, B = 4`, `cacheBlocks = 2`). -/
def paramsTwoBlocks : Params := ⟨8, 4, by decide, by decide⟩

-- Same resident set. The first miss evicts 2 in the first run and 1 in the second.
example :
    lruIOCost paramsTwoBlocks ⟨[1, 2], by decide, by decide⟩ [3, 1] = 1 ∧
    lruIOCost paramsTwoBlocks ⟨[2, 1], by decide, by decide⟩ [3, 1] = 2 := by
  decide +kernel

/-- Non-divisible hierarchy (`M = 5, B = 3`, `cacheBlocks = 1`, `doubleMem.cacheBlocks = 3`). -/
def paramsNonDiv : Params := ⟨5, 3, by decide, by decide⟩

example : blockOf 4 3 = 0 ∧ blockOf 4 4 = 1 ∧ blockOf 4 8 = 2 := by decide

example : contiguousBlocks 4 3 6 = [0, 1, 1, 1, 1, 2] := by decide

example : contiguousBlocks 4 8 6 = [2, 2, 2, 2, 3, 3] := by decide

/-- Sharp unaligned straddling boundary: `6` words starting at `base = 3` with `B = 4` touch
`3 = ⌈6 / 4⌉ + 1` blocks, whereas aligned `base = 8` touches `2 = ⌈6 / 4⌉` blocks, and `len = 0`
touches `0` blocks. -/
example :
    lruIOCost paramsOneBlock ∅ (contiguousBlocks 4 3 6) = 3 ∧
      idealIOCost paramsOneBlock ∅ (contiguousBlocks 4 3 6) = 3 ∧
      lruIOCost paramsOneBlock ∅ (contiguousBlocks 4 8 6) = 2 ∧
      idealIOCost paramsOneBlock ∅ (contiguousBlocks 4 8 6) = 2 ∧
      lruIOCost paramsOneBlock ∅ (contiguousBlocks 4 3 0) = 0 := by
  have h1 := pairwise_le_contiguousBlocks 4 3 6
  have h2 := pairwise_le_contiguousBlocks 4 8 6
  have h0 := pairwise_le_contiguousBlocks 4 3 0
  rw [lruIOCost_empty_of_pairwise_le paramsOneBlock h1,
    idealIOCost_empty_of_pairwise_le paramsOneBlock h1,
    lruIOCost_empty_of_pairwise_le paramsOneBlock h2,
    idealIOCost_empty_of_pairwise_le paramsOneBlock h2,
    lruIOCost_empty_of_pairwise_le paramsOneBlock h0]
  refine ⟨by decide, ?_, by decide, ?_, by decide⟩
  · exact congrArg Nat.cast (by decide)
  · exact congrArg Nat.cast (by decide)

/-! ### Cyclic thrashing and doubled-memory LRU competitiveness -/

private def cycleReqs : List ℕ := [0, 1, 2, 0, 1, 2]

/-- Offline schedule for `paramsTwoBlocks` (`k = 2`) serving `[0, 1, 2, 0, 1, 2]` with 4 misses:
after loading `{0, 1}`, evicts `1` for `2` so `0` hits, then evicts `0` for `1` so `2` hits. -/
private def cycleOptStates : List (Finset ℕ) :=
  [{0}, {0, 1}, {0, 2}, {0, 2}, {1, 2}, {1, 2}]

private theorem validSchedule_cycleOptStates :
    paramsTwoBlocks.pagingProblem.ValidSchedule ∅ cycleReqs cycleOptStates := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;>
    refine ⟨by decide, by decide, by decide, ?_⟩ <;> decide

/-- On `[0, 1, 2, 0, 1, 2]` with `k = 2` (`M = 8, B = 4`):
* `lruIOCost (M, B) = 6` (thrashes on every step),
* `3 ≤ idealIOCost (M, B) ≤ 4` (cold-miss lower bound vs. explicit 4-miss offline schedule),
* `lruIOCost (2M, B) = 3` (hits all repeated requests, concretely below `2 * 3`). -/
example :
    lruIOCost paramsTwoBlocks ∅ cycleReqs = 6 ∧
      3 ≤ idealIOCost paramsTwoBlocks ∅ cycleReqs ∧
      idealIOCost paramsTwoBlocks ∅ cycleReqs ≤ 4 ∧
      lruIOCost paramsTwoBlocks.doubleMem ∅ cycleReqs = 3 := by
  have hlru2 : lruIOCost paramsTwoBlocks ∅ cycleReqs = 6 := by
    rw [lruIOCost_empty]; decide
  have hlo : 3 ≤ idealIOCost paramsTwoBlocks ∅ cycleReqs := by
    have := card_toFinset_le_idealIOCost_empty paramsTwoBlocks cycleReqs
    exact le_trans (ENat.natCast_le_natCast.mpr (by decide : 3 ≤ cycleReqs.toFinset.card)) this
  have hhi : idealIOCost paramsTwoBlocks ∅ cycleReqs ≤ 4 :=
    (idealIOCost_le_of_validSchedule (validCache_empty _) validSchedule_cycleOptStates).trans
      (ENat.natCast_le_natCast.mpr (by decide))
  have hlru4 : lruIOCost paramsTwoBlocks.doubleMem ∅ cycleReqs = 3 := by
    rw [lruIOCost_empty]; decide
  exact ⟨hlru2, hlo, hhi, hlru4⟩

/-- Non-divisible `(M, B) = (5, 3)` concrete check (`cacheBlocks = 1`,
`doubleMem.cacheBlocks = 3`): evaluates `lruIOCost = 6` at `(5, 3)`, `lruIOCost = 3` at `(10, 3)`,
and the cold-miss lower bound `3 ≤ idealIOCost` at `(5, 3)` without assuming `B ∣ M`. -/
example :
    paramsNonDiv.cacheBlocks = 1 ∧
      paramsNonDiv.doubleMem.cacheBlocks = 3 ∧
      lruIOCost paramsNonDiv ∅ cycleReqs = 6 ∧
      lruIOCost paramsNonDiv.doubleMem ∅ cycleReqs = 3 ∧
      3 ≤ idealIOCost paramsNonDiv ∅ cycleReqs := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · rw [lruIOCost_empty]; decide
  · rw [lruIOCost_empty]; decide
  · exact le_trans (ENat.natCast_le_natCast.mpr (by decide : 3 ≤ cycleReqs.toFinset.card))
      (card_toFinset_le_idealIOCost_empty paramsNonDiv cycleReqs)

/-! ### Certified Word-RAM linear scan witness -/

private def sampleMem (a : ℕ) : ℕ :=
  if 3 ≤ a ∧ a < 9 then a - 2 else 0

private def sampleScanInit : Data 7 :=
  ⟨fun i =>
    match i with
    | ⟨0, _⟩ => 3 -- base = 3 (unaligned for B = 4)
    | ⟨1, _⟩ => 6 -- len = 6
    | _ => 0,
   sampleMem⟩

/-- Simultaneous Word-RAM and external-memory linear scan witness on `[3, 9)` (`values [1..6]`):
computes exact sum `21` in `41` instructions with read-only memory and `3 ≤ ⌈6 / 4⌉ + 1` I/Os
even on a single-block cache `M = B = 4`. -/
example :
    ∃ y ts,
      TraceExec 16 scanProgram sampleScanInit y 41 ts ∧
        Exec 16 scanProgram sampleScanInit y 41 ∧
        y.mem = sampleMem ∧
        y.regs Scan.Reg.acc = 21 ∧
        idealIOCost paramsOneBlock ∅ (traceBlocks 4 ts) = 3 ∧
        lruIOCost paramsOneBlock ∅ (traceBlocks 4 ts) = 3 := by
  have hsum_val : ∑ j ∈ Finset.range 6, sampleMem (3 + j) = 21 := by decide
  have h1 : Fits 16 1 := by decide
  have haddr : Fits 16 (sampleScanInit.regs Scan.Reg.base + sampleScanInit.regs Scan.Reg.len) := by
    decide
  have hsum : Fits 16 (∑ j ∈ Finset.range (sampleScanInit.regs Scan.Reg.len),
      sampleScanInit.mem (sampleScanInit.regs Scan.Reg.base + j)) := by
    change Fits 16 (∑ j ∈ Finset.range 6, sampleMem (3 + j))
    rw [hsum_val]
    decide
  obtain ⟨y, htr, hym, _, _, hya⟩ := scanProgram_traceExec sampleScanInit h1 haddr hsum
  have hio : lruIOCost paramsOneBlock ∅ (traceBlocks 4 (scanTrace sampleMem 3 6)) = 3 := by
    rw [traceBlocks_scanTrace,
      lruIOCost_empty_of_pairwise_le paramsOneBlock (pairwise_le_contiguousBlocks 4 3 6)]
    decide
  have hid : idealIOCost paramsOneBlock ∅ (traceBlocks 4 (scanTrace sampleMem 3 6)) = 3 := by
    rw [traceBlocks_scanTrace,
      idealIOCost_empty_of_pairwise_le paramsOneBlock (pairwise_le_contiguousBlocks 4 3 6)]
    exact congrArg Nat.cast (by decide)
  refine ⟨y, scanTrace sampleMem 3 6, htr, htr.exec, hym, ?_, hid, hio⟩
  change y.regs Scan.Reg.acc = ∑ j ∈ Finset.range 6, sampleMem (3 + j) at hya
  exact hya.trans hsum_val

private def sampleAlignedScanInit : Data 7 :=
  ⟨fun i =>
    match i with
    | ⟨0, _⟩ => 8 -- base = 8 (block-aligned for B = 4)
    | ⟨1, _⟩ => 6 -- len = 6
    | _ => 0,
   fun a => if 8 ≤ a ∧ a < 14 then 1 else 0⟩

/-- Direct instantiation of `scanProgram_spec` on a block-aligned array `[8, 14)` (`B = 4`):
certifies exact sum `6` in `41` Word-RAM instructions and exact `2 = ⌈6 / 4⌉` I/Os under both
ideal-cache and LRU for `M = B = 4`. -/
example :
    ∃ y ts,
      TraceExec 16 scanProgram sampleAlignedScanInit y 41 ts ∧
        y.regs Scan.Reg.acc = 6 ∧
        idealIOCost paramsOneBlock ∅ (traceBlocks 4 ts) = 2 ∧
        lruIOCost paramsOneBlock ∅ (traceBlocks 4 ts) = 2 := by
  have hsum_val :
      ∑ j ∈ Finset.range 6, (if 8 ≤ 8 + j ∧ 8 + j < 14 then 1 else 0) = 6 := by decide
  have h1 : Fits 16 1 := by decide
  have haddr : Fits 16 (sampleAlignedScanInit.regs Scan.Reg.base +
      sampleAlignedScanInit.regs Scan.Reg.len) := by decide
  have hsum : Fits 16 (∑ j ∈ Finset.range (sampleAlignedScanInit.regs Scan.Reg.len),
      sampleAlignedScanInit.mem (sampleAlignedScanInit.regs Scan.Reg.base + j)) := by
    change Fits 16 (∑ j ∈ Finset.range 6, (if 8 ≤ 8 + j ∧ 8 + j < 14 then 1 else 0))
    rw [hsum_val]; decide
  obtain ⟨y, ts, htr, _, hya, hio⟩ := scanProgram_spec sampleAlignedScanInit h1 haddr hsum
  obtain ⟨heq, _, hdvd⟩ := hio paramsOneBlock
  have hlru2 : lruIOCost paramsOneBlock ∅ (traceBlocks 4 ts) = 2 := by
    have := hdvd (by decide)
    exact this
  refine ⟨y, ts, htr, ?_, heq.trans (congrArg Nat.cast hlru2), hlru2⟩
  change y.regs Scan.Reg.acc =
    ∑ j ∈ Finset.range 6, (if 8 ≤ 8 + j ∧ 8 + j < 14 then 1 else 0) at hya
  exact hya.trans hsum_val

/-! ### External-memory B-tree concrete witness (`t = 3`) -/

/-- Well-formed height-2 B-tree of minimum degree `t = 3` holding 10 entries (each non-root child
has `2` or `3` keys, satisfying `t - 1 = 2 ≤ rest.length ≤ 2 * t - 1 = 5`). -/
def sampleBTree3 : BTree ℕ String :=
  .node
    (.node .leaf [(1, "a", .leaf), (2, "b", .leaf), (3, "c", .leaf)])
    [ (4, "d", .node .leaf [(5, "e", .leaf), (6, "f", .leaf)]),
      (7, "g", .node .leaf [(8, "h", .leaf), (9, "i", .leaf), (10, "j", .leaf)]) ]

private def btree3RankedStore : RankedStore ℕ String ℕ
  | 0 => ⟨⟨some 1, 3⟩, [⟨4, "d", ⟨some 2, 2⟩⟩, ⟨7, "g", ⟨some 3, 3⟩⟩]⟩
  | 1 => ⟨⟨none, 0⟩, [⟨1, "a", ⟨none, 0⟩⟩, ⟨2, "b", ⟨none, 0⟩⟩, ⟨3, "c", ⟨none, 0⟩⟩]⟩
  | 2 => ⟨⟨none, 0⟩, [⟨5, "e", ⟨none, 0⟩⟩, ⟨6, "f", ⟨none, 0⟩⟩]⟩
  | 3 => ⟨⟨none, 0⟩, [⟨8, "h", ⟨none, 0⟩⟩, ⟨9, "i", ⟨none, 0⟩⟩, ⟨10, "j", ⟨none, 0⟩⟩]⟩
  | _ => ⟨⟨none, 0⟩, []⟩

private def btree3Store : Store ℕ String ℕ := btree3RankedStore.toStore

private theorem denotesRanked_btree3 :
    DenotesRanked btree3RankedStore (some 0) sampleBTree3 := by
  simp only [sampleBTree3, denotesRanked_some_node_iff, btree3RankedStore, BTree.size, BTree.toList,
    BTree.toListRest, List.nil_append, List.cons_append, List.length_cons, List.length_nil,
    denotesRankedRest_cons_cons_iff, denotesRankedRest_nil_nil, denotesRanked_none_leaf, and_self]

/-- Well-formedness (`t = 3`) and store denotation witness for `sampleBTree3`. -/
example : IsWF 3 sampleBTree3 ∧ DenotesRanked btree3RankedStore (some 0) sampleBTree3 :=
  ⟨by decide, denotesRanked_btree3⟩

/-- Concrete evaluations for `sampleBTree3` under single-block `oracleBlockTrace` and aligned
4-word `wordLayoutBlockTrace` (`B = 4`, `addr h = 4 * h`, `words h = 4`): checks exact outputs,
`queryTrace`, `rangeVisits = 4` (for `K = 8` output keys, strictly tighter than `2 * height + K`),
and exact single-block-cache `lruIOCost` counts (`2` for point queries, `4` for `rangeR`). -/
example :
    PFunctor.FreeM.eval btree3Store (lookupR 2 6 (some 0)) = some "f" ∧
      queryTrace btree3Store (lookupR 2 6 (some 0)) = [0, 2] ∧
      lruIOCost paramsOneBlock ∅
        (oracleBlockTrace btree3Store (fun h => [h]) (lookupR 2 6 (some 0))) = 2 ∧
      PFunctor.FreeM.eval btree3Store (minR 2 (some 0)) = some (1, "a") ∧
      lruIOCost paramsOneBlock ∅
        (oracleBlockTrace btree3Store (fun h => [h]) (minR 2 (some 0))) = 2 ∧
      PFunctor.FreeM.eval btree3Store (maxR 2 (some 0)) = some (10, "j") ∧
      lruIOCost paramsOneBlock ∅
        (oracleBlockTrace btree3Store (fun h => [h]) (maxR 2 (some 0))) = 2 ∧
      PFunctor.FreeM.eval btree3RankedStore (rankR 2 8 (some 0)) = 7 ∧
      lruIOCost paramsOneBlock ∅
        (oracleBlockTrace btree3RankedStore (fun h => [h]) (rankR 2 8 (some 0))) = 2 ∧
      rangeVisits 2 9 sampleBTree3 = 4 ∧
      (BTree.range 2 9 sampleBTree3).length = 8 ∧
      queryTrace btree3Store (rangeR 2 2 9 (some 0)) = [0, 1, 2, 3] ∧
      lruIOCost paramsOneBlock ∅
        (wordLayoutBlockTrace 4 btree3Store (fun h => 4 * h) (fun _ => 4)
          (rangeR 2 2 9 (some 0))) = 4 := by
  have hd : Denotes btree3Store (some 0) sampleBTree3 := denotesRanked_btree3.toDenotes
  have hf : sampleBTree3.height ≤ 2 := by decide
  refine ⟨by decide, by decide, ?_, by decide, ?_, by decide, ?_, by decide, ?_,
    ?_, ?_, by decide, ?_⟩
  · rw [lruIOCost_empty]; decide
  · rw [lruIOCost_empty]; decide
  · rw [lruIOCost_empty]; decide
  · rw [lruIOCost_empty]; decide
  · rw [← countQueries_rangeR_eq hd hf 2 9]; decide
  · rw [← eval_rangeR hd hf 2 9]; decide
  · rw [lruIOCost_empty]; decide

/-- Boundary check on `sampleBTree3` contrasting `oracleBlockTrace` (`queryTrace = [0, 1, 2, 3]`,
which retains root page `0`'s remaining `PageEntry` elements in the uncharged `PFunctor.FreeM`
continuation and incurs `4` misses on `paramsOneBlock`) against an explicit parent-re-reading block
trace `[0, 1, 0, 2, 0, 3]` (which thrashes to `6 > 4` misses on `paramsOneBlock` where
`cacheBlocks = 1`, and drops back to `4` misses on `paramsTwoBlocks` where `cacheBlocks = 2`
retains root `0` across child reads). -/
example :
    0 ∉ (queryTrace btree3Store (rangeR 2 2 9 (some 0))).drop 1 ∧
      lruIOCost paramsOneBlock ∅
        (oracleBlockTrace btree3Store (fun h => [h]) (rangeR 2 2 9 (some 0))) = 4 ∧
      lruIOCost paramsOneBlock ∅ [0, 1, 0, 2, 0, 3] = 6 ∧
      lruIOCost paramsTwoBlocks ∅ [0, 1, 0, 2, 0, 3] = 4 := by
  refine ⟨by decide, ?_, ?_, ?_⟩ <;> (rw [lruIOCost_empty]; decide)

/-! ### Oversized initial cache boundary (`idealIOCost = ⊤`) vs. valid cache -/

/-- Minimal single-block cache (`M = B = 1`, `cacheBlocks = 1`). -/
private def paramsUnitBlock : Params := ⟨1, 1, Nat.one_pos, le_rfl⟩

/-- Boundary witness: for `cacheBlocks = 1` and oversized initial cache `s₀ = {0, 1}`,
`idealIOCost` evaluates to `⊤` on both nonempty request sequences and `[]` (rather than `0`),
whereas the valid initial cache `{0}` yields finite costs `0` (on `[]` and cache hits `[0, 0]`)
and `1` (on a single cold miss `[1]`). -/
example :
    ¬ ValidCache paramsUnitBlock.cacheBlocks ({0, 1} : Finset ℕ) ∧
      idealIOCost paramsUnitBlock {0, 1} [2, 3, 4] = ⊤ ∧
      idealIOCost paramsUnitBlock {0, 1} [] = ⊤ ∧
      idealIOCost paramsUnitBlock {0} [] = 0 ∧
      idealIOCost paramsUnitBlock {0} [0, 0] = 0 ∧
      idealIOCost paramsUnitBlock {0} [1] = 1 := by
  have hinv : ¬ ValidCache paramsUnitBlock.cacheBlocks ({0, 1} : Finset ℕ) := by
    unfold ValidCache paramsUnitBlock Params.cacheBlocks
    decide
  have hval : ValidCache paramsUnitBlock.cacheBlocks ({0} : Finset ℕ) := by
    unfold ValidCache paramsUnitBlock Params.cacheBlocks
    decide
  have hhit : idealIOCost paramsUnitBlock {0} [0, 0] = 0 := by
    refine le_antisymm ?_ zero_le
    have hv : paramsUnitBlock.pagingProblem.ValidSchedule {0} [0, 0] [{0}, {0}] := by
      refine ⟨?_, ?_, trivial⟩ <;> exact ⟨hval, hval, by decide, by decide⟩
    exact (idealIOCost_le_of_validSchedule hval hv).trans (ENat.natCast_le_natCast.mpr (by decide))
  have hmiss : idealIOCost paramsUnitBlock {0} [1] = 1 := by
    refine le_antisymm ?_ ?_
    · exact (idealIOCost_le_length paramsUnitBlock hval [1]).trans
        (ENat.natCast_le_natCast.mpr (by decide))
    · exact le_trans (ENat.natCast_le_natCast.mpr (by decide : 1 ≤ ([1].toFinset \ {0}).card))
        (card_sdiff_le_idealIOCost paramsUnitBlock {0} [1])
  exact ⟨hinv,
    (idealIOCost_eq_top_iff paramsUnitBlock {0, 1} [2, 3, 4]).mpr hinv,
    (idealIOCost_eq_top_iff paramsUnitBlock {0, 1} []).mpr hinv,
    idealIOCost_nil paramsUnitBlock hval,
    hhit, hmiss⟩

end CslibFrontierTests.ExternalMemory
