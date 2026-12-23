/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

-- ValPerm.SlotDecode transitively exports CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm.SlotDecode
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ValPerm.Common
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.Finset.CardFilter
import CslibFrontier.Tactic.Realize

/-!
# Open-Path Pass and Slot I/O for Two-Pass In-Place Value Permutation (`ValPerm.OpenPath`)

Part 1 of the zero-extra-`V`-bit in-place value-routing layer toward `#5349` ([LiLiangYuZhou2024],
[arXiv:2310.20536v1, Section 5](https://arxiv.org/html/2310.20536v1#S5)). Builds the runtime
environment, bitstream layout and conflict-graph invariants, atomic old/new value-slot I/O
routines, and Pass 1 (`openPathLoopProg`), resolving all open paths in `2 * len` flat iterations
(`cost ≤ 248 * len`) while preserving disjoint bitstream regions and remaining conflict-cycle
items for Pass 2 (`ValPerm.TwoPass`).

1. **Descriptors, layout, and invariants (`ValPermEnv`, `ValPermLayout`, `ValPermGraph`,
   `ValPermMetaLoaded`, `ValPermMemInv`)**: shared parameter bundle (`35` words via
   `word_enc_structure`), pure readers (`readOldCode`, `readNewCode`, `readOldSlotVal`,
   `readNext`, `readPrev`, `readDone`), metadata disjointness (`ValPermMetaDisj`), and frame
   congruence (`valPermMetaLoaded_congr`).
2. **Atomic value-slot programs (`readOldSlotProg`, `writeNewSlotProg`, `writeNewAndDoneProg`,
   `copySlotDoneProg`)**: `Realizes .exact` (`work = 0`) and `Memory.FramedTriple` contracts over
   `SlotDecode.decodeSlotProg` and `Bitstream.{read,write}BitsAtGenProg`, including
   `freshValLow` sentinel handling (`slotCodeLevel = 0`).
3. **Pass 1 open-path loop (`openPathStepProg`, `openPathLoopProg`)**: resolves all terminal items
   (`nextFn j = none`) and walks backward along `prev` chains in `2 * len` steps, certified by
   `realizes_openPathStep`, `realizes_openPathLoop`, and `openPathLoop_spec` (marking done
   precisely the items satisfying `ReachesSink nextFn`, so every conflict-cycle item stays undone
   with its original value intact).

Note: this module shares the storage-independent `ValPermGraph` and `OpenPathState` declarations
via `Cslib.DataStructure.Dictionary.WordRAM.ValPerm.Common` (and uses
`Cslib.ForMathlib.Finset.card_filter_insert_of_off` from `Foundations.Data.Finset.CardFilter`),
while paralleling the storage-specific routines in `Cslib.DataStructure.Dictionary.WordRAM.ValPerm`
(`Basic.lean`, `OpenPath.lean`, `Realize.lean`). Unlike word-aligned `ValPermArrays`, every table
here (`oldCode`, `newCode`, `next`, `prev`, `done`, `LevelDesc`, external slot table, root-pool
directory, and value slots) lives at arbitrary sub-word bit offsets inside a single shared
bitstream `e.streamBase`, so separation and framing are stated over bit intervals (`BitSliceDisj`,
`valPermFramePred`) under `Bitstream`'s `2`-word padded-block contract.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm.BitSliceDisj`,
  `stridedSpan`, `valPermFramePred`: ordered bit-interval separation, strided array span, and
  shared Pass 1/Pass 2 preservation predicate.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm.ValPermEnv`,
  `encValPermEnv`, `readOldCode`, `readNewCode`, `readOldSlotVal`, `readNext`, `readPrev`,
  `readDone`: runtime descriptor (`35` words) and pure bitstream accessors.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm.ValPermLayout`,
  `ValPermMetaDisj`, `ValPermGraph`, `ReachesSink`, `ValPermMetaLoaded`, `ValPermSlotsBounded`,
  `ValPermMemInv`: bitstream placement, conflict-graph, sink-reachability, metadata, and
  value-routing invariants.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm.readOldSlotProg`,
  `writeNewSlotProg`, `writeNewAndDoneProg`, `copySlotDoneProg`, `ValPermWritePost`: atomic
  value-slot operations and shared postcondition bundle.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm.openPathStepProg`,
  `OpenPathStepPre`, `openPathLoopProg`, `OpenPathLoopPost`: Pass 1 loop programs (reusing
  `WordRAM.ValPerm.OpenPathState`), safety domain, and postcondition bundle.

## Main results

* `readOldSlotVal_lt`, `valPermMetaDisj_of_ge_cut`, `valPermMetaLoaded_congr`: payload width bound,
  cutpoint disjointness, and frame congruence across `ValPermMemInv`-preserving updates.
* `realizes_readOldSlot`, `readOldSlot_framedTriple`, `memoryCost_readOldSlotProg_pos`,
  `realizes_writeNewSlot`, `writeNewSlot_framedTriple`, `memoryCost_writeNewSlotProg_pos`,
  `realizes_writeNewAndDone`, `writeNewAndDone_spec`, `realizes_copySlotDone`, `copySlotDone_spec`:
  atomic safety, positive-cost lower bounds, and `Memory.FramedTriple` specs.
* `realizes_openPathStep`, `realizes_openPathLoop`, `openPathLoop_spec`: Pass 1 loop safety and
  exact `Memory.FramedTriple` (`cost ≤ 248 * e.len`) postcondition for `ValPerm.TwoPass`.

## Implementation notes

In addition to Pass 1's loop specification (`openPathLoop_spec`), this module exports the shared
value-slot operations (`writeNewAndDone_spec`, `copySlotDone_spec`, `readOldSlot_framedTriple`,
`memoryCost_readOldSlotProg_pos`, `memoryCost_writeNewSlotProg_pos`) and invariant helpers
(`ValPermMemInv`, `ReachesSink`, `valPermMetaLoaded_congr`, `valPermLayout_frontier_congr`)
consumed directly by the Pass 2 cycle-following module `ValPerm.TwoPass`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.ValPerm
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool

/-! ## Section 1: Common Bit-Slice and Span Helpers -/

/-- Ordered separation of two half-open bit intervals `[a, a + wa)` and `[b, b + wb)`: either
`a + wa ≤ b` or `b + wb ≤ a`. Strictly stronger than set disjointness when `wa = 0` or `wb = 0`
(for example `¬ BitSliceDisj 1 0 0 3`), matching `Bitstream.readBitsAt_writeBitsAt_of_disjoint`. -/
abbrev BitSliceDisj (a wa b wb : ℕ) : Prop :=
  a + wa ≤ b ∨ b + wb ≤ a

private theorem bitSliceDisj_sub_left {a wa a' wa' b wb : ℕ}
    (hsub : a ≤ a' ∧ a' + wa' ≤ a + wa) (h : BitSliceDisj a wa b wb) :
    BitSliceDisj a' wa' b wb := by
  rcases h with h1 | h2
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

private theorem bitSliceDisj_sub_right {a wa b wb b' wb' : ℕ}
    (hsub : b ≤ b' ∧ b' + wb' ≤ b + wb) (h : BitSliceDisj a wa b wb) :
    BitSliceDisj a wa b' wb' := by
  rcases h with h1 | h2
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

private theorem slice_elem_bounds {base i len width : ℕ} (hi : i < len) :
    base ≤ base + i * width ∧ base + i * width + width ≤ base + len * width := by
  have hm : (i + 1) * width ≤ len * width := Nat.mul_le_mul_right width hi
  rw [Nat.add_mul, Nat.one_mul] at hm
  exact ⟨Nat.le_add_right _ _, by omega⟩

private theorem done_elem_bounds {base i len : ℕ} (hi : i < len) :
    base ≤ base + i ∧ base + i + 1 ≤ base + len :=
  ⟨Nat.le_add_right _ _, by omega⟩

private theorem slice_elem_disj {base i j width : ℕ} (hne : i ≠ j) :
    BitSliceDisj (base + i * width) width (base + j * width) width := by
  by_cases hlt : i < j
  · have hm := Nat.mul_le_mul_right width (show i + 1 ≤ j by omega)
    rw [Nat.add_mul, Nat.one_mul] at hm
    left
    omega
  · have hm := Nat.mul_le_mul_right width (show j + 1 ≤ i by omega)
    rw [Nat.add_mul, Nat.one_mul] at hm
    right
    omega

/-- Tight bit-span covering `len` strided `kw`-bit slices at offsets `i * stride` (`i < len`). -/
@[expose] def stridedSpan (len kw stride : ℕ) : ℕ :=
  if len = 0 then 0 else (len - 1) * stride + kw

private theorem strided_elem_bounds {base i len kw stride : ℕ} (hi : i < len) :
    base ≤ base + i * stride ∧
      base + i * stride + kw ≤ base + stridedSpan len kw stride := by
  have hne : len ≠ 0 := by omega
  have hm : i * stride ≤ (len - 1) * stride := Nat.mul_le_mul_right stride (by omega)
  dsimp only [stridedSpan]
  rw [ite_eq_right hne]
  exact ⟨Nat.le_add_right _ _, by omega⟩

/-! ## Section 2: `ValPermEnv`, Readers, Layout, Graph, and Invariants -/

/-- Runtime descriptor for the two-pass in-place value permutation (`35` words total: `11` scalars
plus the `24`-word `SlotDecodeCfg`). -/
structure ValPermEnv where
  /-- Number of items `len` to relocate. -/
  len : ℕ
  /-- Bit width `valLowBits ≤ w` of each relocated payload value. -/
  valLowBits : ℕ
  /-- Bit width `slotBits ≤ w` of each packed slot code in `oldCode` and `newCode`. -/
  slotBits : ℕ
  /-- Bit stride between consecutive slot-code entries (`oldCode` / `newCode`). -/
  codeStride : ℕ
  /-- Starting bit offset of the `oldCode[0 .. len - 1]` array. -/
  oldCodeBitOff : ℕ
  /-- Starting bit offset of the `newCode[0 .. len - 1]` array. -/
  newCodeBitOff : ℕ
  /-- Bit width `ptrBits ≤ w` of each conflict-pointer entry in `next` and `prev`. -/
  ptrBits : ℕ
  /-- Starting bit offset of the `next[0 .. len - 1]` conflict-pointer array. -/
  nextBitOff : ℕ
  /-- Starting bit offset of the `prev[0 .. len - 1]` conflict-pointer array. -/
  prevBitOff : ℕ
  /-- Starting bit offset of the `len`-bit `done[0 .. len - 1]` bitmap. -/
  doneBitOff : ℕ
  /-- Fresh-insert payload value `< 2 ^ valLowBits` used when `slotCodeLevel = 0`. -/
  freshValLow : ℕ
  /-- Embedded runtime slot-code decoder configuration (`24` words). -/
  dec : SlotDecodeCfg
  deriving DecidableEq

/-- Machine word width `w` projected from `e.dec.pool`. -/
abbrev ValPermEnv.w (e : ValPermEnv) : ℕ := e.dec.pool.w

/-- Bitstream base word address projected from `e.dec.pool`. -/
abbrev ValPermEnv.streamBase (e : ValPermEnv) : ℕ := e.dec.pool.streamBase

/-- Faithful `35`-word register encoding of `ValPermEnv`. -/
word_enc_structure encValPermEnv : ValPermEnv where
  len : wordWords, valLowBits : wordWords, slotBits : wordWords, codeStride : wordWords,
  oldCodeBitOff : wordWords, newCodeBitOff : wordWords, ptrBits : wordWords,
  nextBitOff : wordWords, prevBitOff : wordWords, doneBitOff : wordWords,
  freshValLow : wordWords, dec : encSlotDecodeCfg

instance : WordEncoding ValPermEnv := ⟨35, encValPermEnv⟩

/-- Pure reader for `oldCode[i]`. -/
@[expose] def readOldCode (e : ValPermEnv) (mem : ℕ → ℕ) (i : ℕ) : ℕ :=
  readBitsAt e.streamBase (e.oldCodeBitOff + i * e.codeStride) e.slotBits e.w mem

/-- Pure reader for `newCode[i]`. -/
@[expose] def readNewCode (e : ValPermEnv) (mem : ℕ → ℕ) (i : ℕ) : ℕ :=
  readBitsAt e.streamBase (e.newCodeBitOff + i * e.codeStride) e.slotBits e.w mem

/-- Pure reader for item `i`'s initial `valLowBits`-bit value (`e.freshValLow` when
`oldCode[i]` has `slotCodeLevel = 0`, otherwise `readBitsAt` at `decodeSlotOff`). -/
@[expose] def readOldSlotVal (e : ValPermEnv) (mem : ℕ → ℕ) (i : ℕ) : ℕ :=
  let code := readOldCode e mem i
  if slotCodeLevel e.dec.shiftBits code = 0 then e.freshValLow
  else readBitsAt e.streamBase (decodeSlotOff e.dec mem code) e.valLowBits e.w mem

/-- Every value returned by `readOldSlotVal` fits strictly inside `e.valLowBits` bits whenever
`e.freshValLow < 2 ^ e.valLowBits`. -/
theorem readOldSlotVal_lt {e : ValPermEnv} (hfresh : e.freshValLow < 2 ^ e.valLowBits)
    (mem : ℕ → ℕ) (idx : ℕ) :
    readOldSlotVal e mem idx < 2 ^ e.valLowBits := by
  dsimp only [readOldSlotVal]
  split_ifs
  · exact hfresh
  · exact readBitsAt_lt _ _ _ _ _

/-- Pure reader for `next[i]` (`0` = none, `j + 1` = `some j`). -/
@[expose] def readNext (e : ValPermEnv) (mem : ℕ → ℕ) (i : ℕ) : ℕ :=
  readBitsAt e.streamBase (e.nextBitOff + i * e.ptrBits) e.ptrBits e.w mem

/-- Pure reader for `prev[i]` (`0` = none, `j + 1` = `some j`). -/
@[expose] def readPrev (e : ValPermEnv) (mem : ℕ → ℕ) (i : ℕ) : ℕ :=
  readBitsAt e.streamBase (e.prevBitOff + i * e.ptrBits) e.ptrBits e.w mem

/-- Pure reader for the `1`-bit completion flag `done[i]`. -/
@[expose] def readDone (e : ValPermEnv) (mem : ℕ → ℕ) (i : ℕ) : ℕ :=
  readBitsAt e.streamBase (e.doneBitOff + i) 1 e.w mem

/-- Bitstream layout bounds for `ValPermEnv` within the padded-word block
`[e.streamBase, e.streamBase + packedWords totalBits 1 w) ⊆ [e.streamBase, s.frontier)`.
Metadata arrays (`oldCode`, `newCode`, `next`, `prev`, `done`, `desc`, `extTab`, `poolDir`) satisfy
logical end bounds `≤ totalBits`, whereas decoded payload value slots follow `Bitstream`'s
padded-word contract: `ValidActiveSlotCode.off_lt` bounds each starting offset `< totalBits` and
`valLowBits ≤ w` keeps every `e.valLowBits`-bit read/write inside the `2`-word padded block (so a
payload slice starting near `totalBits` may extend up to `w - 1` bits into the `2`-word padding). -/
structure ValPermLayout (w totalBits : ℕ) (e : ValPermEnv) (s : Memory.State) : Prop where
  /-- Embedded slot-code decoder layout inside `[0, totalBits)`. -/
  decLayout : SlotDecodeLayout w totalBits e.dec s
  /-- Payload width fits in one machine word. -/
  valLowBits_le : e.valLowBits ≤ w
  /-- Fresh-insert value fits inside `valLowBits` bits. -/
  freshValLow_lt : e.freshValLow < 2 ^ e.valLowBits
  /-- Slot-code width is positive (`1 ≤ slotBits`). -/
  slotBits_pos : 1 ≤ e.slotBits
  /-- Slot-code width fits in one machine word. -/
  slotBits_le : e.slotBits ≤ w
  /-- Pointer width is positive (`1 ≤ ptrBits`). -/
  ptrBits_pos : 1 ≤ e.ptrBits
  /-- Pointer width fits in one machine word. -/
  ptrBits_le : e.ptrBits ≤ w
  /-- Strided `oldCode` slice lies inside `[0, totalBits]`. -/
  oldCode_le : e.oldCodeBitOff + stridedSpan e.len e.slotBits e.codeStride ≤ totalBits
  /-- Strided `newCode` slice lies inside `[0, totalBits]`. -/
  newCode_le : e.newCodeBitOff + stridedSpan e.len e.slotBits e.codeStride ≤ totalBits
  /-- `next` conflict-pointer array lies inside `[0, totalBits]`. -/
  next_le : e.nextBitOff + e.len * e.ptrBits ≤ totalBits
  /-- `prev` conflict-pointer array lies inside `[0, totalBits]`. -/
  prev_le : e.prevBitOff + e.len * e.ptrBits ≤ totalBits
  /-- `done` bitmap lies inside `[0, totalBits]`. -/
  done_le : e.doneBitOff + e.len ≤ totalBits
  /-- Cycle-pass loop fuel `3 * len` fits in a `w`-bit register. -/
  fit_three_len : Fits w (3 * e.len)

private theorem slotDecodeLayout_w_bounds {w totalBits : ℕ} {dec : SlotDecodeCfg} {s : Memory.State}
    (hdl : SlotDecodeLayout w totalBits dec s) :
    0 < w ∧ 2 < 2 ^ w ∧ w < 2 ^ w ∧ 0 < totalBits :=
  ⟨lt_of_lt_of_le hdl.descFieldBits_pos hdl.descFieldBits_le, rootPool_two_lt_pow hdl.pool_valid,
    Nat.lt_two_pow_self, Nat.lt_of_le_of_lt (Nat.zero_le _) hdl.pool_valid.hval_pos⟩

/-- Preserve `ValPermLayout` across any state with frontier at least `s.frontier`. -/
theorem valPermLayout_frontier_congr {w totalBits : ℕ} {e : ValPermEnv}
    {s s' : Memory.State} (hl : ValPermLayout w totalBits e s) (hfr : s.frontier ≤ s'.frontier) :
    ValPermLayout w totalBits e s' :=
  { hl with decLayout :=
      { hl.decLayout with
        streamEnd_le_frontier := hl.decLayout.streamEnd_le_frontier.trans hfr } }

/-- A bit-range `[off, off + width)` is disjoint from all seven read-only metadata regions of `e`.
-/
structure ValPermMetaDisj (e : ValPermEnv) (off width : ℕ) : Prop where
  /-- Disjoint from `oldCode`. -/
  oldCode_disj : BitSliceDisj off width e.oldCodeBitOff (stridedSpan e.len e.slotBits e.codeStride)
  /-- Disjoint from `newCode`. -/
  newCode_disj : BitSliceDisj off width e.newCodeBitOff (stridedSpan e.len e.slotBits e.codeStride)
  /-- Disjoint from `next`. -/
  next_disj : BitSliceDisj off width e.nextBitOff (e.len * e.ptrBits)
  /-- Disjoint from `prev`. -/
  prev_disj : BitSliceDisj off width e.prevBitOff (e.len * e.ptrBits)
  /-- Disjoint from the `LevelDesc` descriptor table. -/
  desc_disj : BitSliceDisj off width e.dec.descBaseOff
    ((e.dec.depth + 1) * (24 * e.dec.descFieldBits))
  /-- Disjoint from the external strict-ancestor slot table. -/
  extTab_disj : BitSliceDisj off width e.dec.extTabBitOff
    (e.dec.extTabCap * (4 * e.dec.descFieldBits))
  /-- Disjoint from the root-pool directory. -/
  poolDir_disj : BitSliceDisj off width e.dec.pool.dirBitOff (poolDirBits e.dec.pool)

/-- Single-cutpoint helper discharging `ValPermMetaDisj e off width` whenever all seven read-only
metadata regions lie below `cut ≤ off`. -/
theorem valPermMetaDisj_of_ge_cut {e : ValPermEnv} {cut off width : ℕ} (hcut : cut ≤ off)
    (hoc : e.oldCodeBitOff + stridedSpan e.len e.slotBits e.codeStride ≤ cut)
    (hnc : e.newCodeBitOff + stridedSpan e.len e.slotBits e.codeStride ≤ cut)
    (hnx : e.nextBitOff + e.len * e.ptrBits ≤ cut)
    (hpr : e.prevBitOff + e.len * e.ptrBits ≤ cut)
    (hds : e.dec.descBaseOff + (e.dec.depth + 1) * (24 * e.dec.descFieldBits) ≤ cut)
    (het : e.dec.extTabBitOff + e.dec.extTabCap * (4 * e.dec.descFieldBits) ≤ cut)
    (hpd : e.dec.pool.dirBitOff + poolDirBits e.dec.pool ≤ cut) :
    ValPermMetaDisj e off width :=
  ⟨Or.inr (hoc.trans hcut), Or.inr (hnc.trans hcut), Or.inr (hnx.trans hcut),
    Or.inr (hpr.trans hcut), Or.inr (hds.trans hcut), Or.inr (het.trans hcut),
    Or.inr (hpd.trans hcut)⟩

/-- Conflict partial bijection and slot-disjointness bundle for `twoPassValPermProg`. -/
structure ValPermGraph (e : ValPermEnv) (oldCode oldOff newOff : Fin e.len → ℕ)
    (nextFn prevFn : Fin e.len → Option (Fin e.len)) : Prop where
  /-- `done` bitmap is disjoint from all seven read-only metadata regions. -/
  done_meta_disj : ValPermMetaDisj e e.doneBitOff e.len
  /-- Every active `oldOff i` is disjoint from `done`. -/
  old_done_disj : ∀ i : Fin e.len, slotCodeLevel e.dec.shiftBits (oldCode i) ≠ 0 →
    BitSliceDisj (oldOff i) e.valLowBits e.doneBitOff e.len
  /-- Every `newOff i` is disjoint from `done`. -/
  new_done_disj : ∀ i : Fin e.len, BitSliceDisj (newOff i) e.valLowBits e.doneBitOff e.len
  /-- Every `newOff i` is disjoint from all seven read-only metadata regions. -/
  new_meta_disj : ∀ i : Fin e.len, ValPermMetaDisj e (newOff i) e.valLowBits
  /-- Target value slots `newOff i` and `newOff j` (`i ≠ j`) are pairwise disjoint. -/
  new_pairwise_disj : ∀ i j : Fin e.len, i ≠ j →
    BitSliceDisj (newOff i) e.valLowBits (newOff j) e.valLowBits
  /-- Conflict pointers `nextFn` and `prevFn` form a partial bijection (`WordRAM.ValPermGraph`). -/
  graph : WordRAM.ValPermGraph e.len nextFn prevFn
  /-- `newOff i` is disjoint from active `oldOff j` unless `nextFn i = some j`. -/
  new_old_disj : ∀ i j : Fin e.len, slotCodeLevel e.dec.shiftBits (oldCode j) ≠ 0 →
    nextFn i ≠ some j → BitSliceDisj (newOff i) e.valLowBits (oldOff j) e.valLowBits

/-- `ReachesSink nextFn i` holds iff following `nextFn` from `i` reaches a terminal item
(`nextFn t = none`) in finitely many steps. Under the partial-bijection hypothesis (`ValPermGraph`),
this is equivalent to `i` lying on an open path rather than a conflict cycle (for an arbitrary
function `nextFn : Fin len → Option (Fin len)`, e.g. `0 → 1 → 1`, a non-sink-reaching vertex need
not itself lie on a cycle). -/
inductive ReachesSink {len : ℕ} (nextFn : Fin len → Option (Fin len)) : Fin len → Prop where
  /-- A terminal item (`nextFn i = none`) reaches a sink immediately. -/
  | tail {i : Fin len} (h : nextFn i = none) : ReachesSink nextFn i
  /-- Any item stepping via `nextFn i = some j` to an item reaching a sink also reaches a sink. -/
  | step {i j : Fin len} (h : nextFn i = some j) (hr : ReachesSink nextFn j) :
      ReachesSink nextFn i

/-- Predicate asserting that `mem` holds `oldCode`, `newCode`, `nextFn`, `prevFn`, and decodes
all active `oldCode`/`newCode` entries to `oldOff`/`newOff` with `ValidActiveSlotCode`
(guaranteeing starting bit offsets `< totalBits` under `Bitstream`'s `2`-word padded-block
contract, where each `e.valLowBits ≤ w`-bit payload slice may extend up to `w - 1` bits into
padding). -/
structure ValPermMetaLoaded (w totalBits : ℕ) (e : ValPermEnv)
    (oldCode newCode oldOff newOff : Fin e.len → ℕ)
    (nextFn prevFn : Fin e.len → Option (Fin e.len)) (mem : ℕ → ℕ) : Prop where
  /-- `oldCode` entries read from `mem` match `oldCode`. -/
  oldCode_eq : ∀ i : Fin e.len, readOldCode e mem i.val = oldCode i
  /-- `newCode` entries read from `mem` match `newCode`. -/
  newCode_eq : ∀ i : Fin e.len, readNewCode e mem i.val = newCode i
  /-- `next` entries encode `nextFn` via `finSuccEquiv` (`0` = `none`, `j + 1` = `some j`). -/
  next_eq : ∀ i : Fin e.len, readNext e mem i.val = ((finSuccEquiv e.len).symm (nextFn i)).val
  /-- `prev` entries encode `prevFn` via `finSuccEquiv` (`0` = `none`, `j + 1` = `some j`). -/
  prev_eq : ∀ i : Fin e.len, readPrev e mem i.val = ((finSuccEquiv e.len).symm (prevFn i)).val
  /-- Active old slot codes satisfy `ValidActiveSlotCode` and decode to `oldOff`. -/
  oldSlot_eq : ∀ i : Fin e.len, slotCodeLevel e.dec.shiftBits (oldCode i) ≠ 0 →
    ValidActiveSlotCode w totalBits e.dec mem (oldCode i) ∧
      decodeSlotOff e.dec mem (oldCode i) = oldOff i
  /-- New slot codes satisfy `ValidActiveSlotCode` and decode to `newOff`. -/
  newSlot_eq : ∀ i : Fin e.len,
    ValidActiveSlotCode w totalBits e.dec mem (newCode i) ∧
      decodeSlotOff e.dec mem (newCode i) = newOff i

/-- All `len` active old/new slot codes read from `mem` satisfy `ValidActiveSlotCode`. -/
@[expose] def ValPermSlotsBounded (w totalBits : ℕ) (e : ValPermEnv) (mem : ℕ → ℕ) : Prop :=
  ∀ i : Fin e.len,
    (slotCodeLevel e.dec.shiftBits (readOldCode e mem i.val) ≠ 0 →
      ValidActiveSlotCode w totalBits e.dec mem (readOldCode e mem i.val)) ∧
    ValidActiveSlotCode w totalBits e.dec mem (readNewCode e mem i.val)

/-- Predicate satisfied by any bit-slice disjoint from `done` and all target value slots
`newOff i` (`i : Fin e.len`). -/
abbrev valPermFramePred (e : ValPermEnv) (newOff : Fin e.len → ℕ) (off width : ℕ) : Prop :=
  BitSliceDisj off width e.doneBitOff e.len ∧
    ∀ i : Fin e.len, BitSliceDisj off width (newOff i) e.valLowBits

/-- Shared memory data invariant across Pass 1 and Pass 2: `done` bits are boolean, completed items
have `new[j] = origVal j`, and unoverwritten items have `readOldSlotVal e mem j = origVal j`. -/
structure ValPermMemInv (w : ℕ) (e : ValPermEnv) (newOff : Fin e.len → ℕ)
    (nextFn : Fin e.len → Option (Fin e.len)) (origVal : Fin e.len → ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Every `done[j]` flag is `0` or `1`. -/
  done_bit : ∀ j : Fin e.len, readDone e mem j.val = 0 ∨ readDone e mem j.val = 1
  /-- Every completed item (`done[j] = 1`) stores `origVal j` in `newOff j`. -/
  new_ok : ∀ j : Fin e.len, readDone e mem j.val = 1 →
    readBitsAt e.streamBase (newOff j) e.valLowBits w mem = origVal j
  /-- Every item whose conflicting predecessor `i` still has `done[i] = 0` retains `origVal j`. -/
  old_ok : ∀ j : Fin e.len, (∀ i : Fin e.len, nextFn i = some j → readDone e mem i.val = 0) →
    readOldSlotVal e mem j.val = origVal j

private theorem poolSlotValid_and_decode_congr {p : RootPoolEnv} {u1 s : ℕ} {mem mem' : ℕ → ℕ}
    (hdir : ∀ idx < poolDirFields p, readDirField p mem' idx = readDirField p mem idx)
    (hss : 1 ≤ p.slabSize) (hru : u1 < p.numRoots) (hpv : PoolSlotValid p u1 s mem) :
    PoolSlotValid p u1 s mem' ∧
      decodePoolSlotOff p u1 s mem' = decodePoolSlotOff p u1 s mem := by
  obtain ⟨hs_tc, hsl_tc, hslab, htail⟩ := hpv
  have hj : s / p.slabSize < maxRootSlabs p := by
    rw [maxRootSlabs, max_eq_left hss]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hs_tc)
  have hqb := hdir _ (dir_slabCnt_lt_poolDirFields hru)
  have hoff_eq : decodePoolSlotOff p u1 s mem' = decodePoolSlotOff p u1 s mem := by
    dsimp only [decodePoolSlotOff, poolSlotOf]
    rw [hqb]
    by_cases hlt : s < readDirField p mem (dirSlabCntIdx u1) * p.slabSize
    · rw [ite_eq_left hlt, ite_eq_left hlt, hdir _ (dirRootSlabIdx_lt_poolDirFields hru hj)]
    · rw [ite_eq_right hlt, ite_eq_right hlt,
        hdir _ (dirRootTailPosIdx_lt_poolDirFields hru (htail hlt).1)]
  refine ⟨?_, hoff_eq⟩
  dsimp only [PoolSlotValid]
  rw [hqb]
  refine ⟨hs_tc, hsl_tc, fun hlt => ?_, fun hlt => ?_⟩
  · rw [hdir _ (dirRootSlabIdx_lt_poolDirFields hru hj)]
    exact hslab hlt
  · obtain ⟨hord, ht_lt⟩ := htail hlt
    rw [hdir _ (dirRootTailPosIdx_lt_poolDirFields hru hord)]
    exact ⟨hord, ht_lt⟩

private theorem levelDescPure_eq_of_desc {dec : SlotDecodeCfg} {mem mem' : ℕ → ℕ}
    (hdesc : ∀ k < (dec.depth + 1) * 24,
      readBitsAt dec.streamBase (dec.descBaseOff + k * dec.descFieldBits)
        dec.descFieldBits dec.w mem' =
      readBitsAt dec.streamBase (dec.descBaseOff + k * dec.descFieldBits)
        dec.descFieldBits dec.w mem)
    {ℓ : ℕ} (hℓ : ℓ ≤ dec.depth) :
    readLevelDescPure ⟨dec.streamBase, dec.descBaseOff, dec.descFieldBits, dec.w, ℓ⟩ mem' =
      readLevelDescPure ⟨dec.streamBase, dec.descBaseOff, dec.descFieldBits, dec.w, ℓ⟩ mem :=
  readLevelDescPure_eq_of_enc fun k => by
    have hm := Nat.mul_le_mul_right 24 (Nat.succ_le_succ hℓ)
    rw [Nat.succ_mul] at hm
    have hmul : ℓ * (24 * dec.descFieldBits) + k.val * dec.descFieldBits =
        (ℓ * 24 + k.val) * dec.descFieldBits := by
      rw [← Nat.mul_assoc, ← Nat.add_mul]
    rw [encLevelDesc_readLevelDescPure _ _ k, Nat.add_assoc, hmul]
    exact hdesc (ℓ * 24 + k.val) (by omega)

private theorem extSlot_eq_of_ext {dec : SlotDecodeCfg} {mem mem' : ℕ → ℕ}
    (hext : ∀ k < dec.extTabCap * 4,
      readBitsAt dec.streamBase (dec.extTabBitOff + k * dec.descFieldBits)
        dec.descFieldBits dec.w mem' =
      readBitsAt dec.streamBase (dec.extTabBitOff + k * dec.descFieldBits)
        dec.descFieldBits dec.w mem)
    {s : ℕ} (hs : s < dec.extTabCap) :
    readExtSlotLvl dec mem' s = readExtSlotLvl dec mem s ∧
    readExtSlotIdx dec mem' s = readExtSlotIdx dec mem s := by
  have hm0 : s * (4 * dec.descFieldBits) = (s * 4) * dec.descFieldBits :=
    (Nat.mul_assoc _ _ _).symm
  have hm1 : dec.extTabBitOff + s * (4 * dec.descFieldBits) + dec.descFieldBits =
      dec.extTabBitOff + (s * 4 + 1) * dec.descFieldBits := by
    rw [Nat.add_assoc, Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc]
  refine ⟨?_, ?_⟩
  · dsimp only [readExtSlotLvl]
    rw [hm0]
    exact hext (s * 4) (by omega)
  · dsimp only [readExtSlotIdx]
    rw [hm1]
    exact hext (s * 4 + 1) (by omega)

private theorem validActiveSlotCode_and_decode_congr {w totalBits : ℕ} {dec : SlotDecodeCfg}
    {mem mem' : ℕ → ℕ} {code : ℕ}
    (hdesc : ∀ k < (dec.depth + 1) * 24,
      readBitsAt dec.streamBase (dec.descBaseOff + k * dec.descFieldBits)
        dec.descFieldBits dec.w mem' =
      readBitsAt dec.streamBase (dec.descBaseOff + k * dec.descFieldBits)
        dec.descFieldBits dec.w mem)
    (hext : ∀ k < dec.extTabCap * 4,
      readBitsAt dec.streamBase (dec.extTabBitOff + k * dec.descFieldBits)
        dec.descFieldBits dec.w mem' =
      readBitsAt dec.streamBase (dec.extTabBitOff + k * dec.descFieldBits)
        dec.descFieldBits dec.w mem)
    (hdir : ∀ idx < poolDirFields dec.pool,
      readDirField dec.pool mem' idx = readDirField dec.pool mem idx)
    (hss : 1 ≤ dec.pool.slabSize) (hru : dec.rootU1 < dec.pool.numRoots)
    (hv : ValidActiveSlotCode w totalBits dec mem code) :
    ValidActiveSlotCode w totalBits dec mem' code ∧
      decodeSlotOff dec mem' code = decodeSlotOff dec mem code := by
  set ℓ := slotCodeLevel dec.shiftBits code
  by_cases hℓ1 : ℓ ≤ 1
  · obtain ⟨hpv', hoff_p⟩ := poolSlotValid_and_decode_congr hdir hss hru (hv.lvl1_ok hℓ1)
    have hoff_eq : decodeSlotOff dec mem' code = decodeSlotOff dec mem code := by
      dsimp only [decodeSlotOff]
      rw [ite_eq_left hℓ1, ite_eq_left hℓ1]
      exact hoff_p
    exact ⟨⟨hoff_eq.symm ▸ hv.off_lt, fun _ => hpv', fun h2 _ => absurd h2 (by omega),
      fun h2 _ => absurd h2 (by omega), fun h2 _ => absurd h2 (by omega)⟩, hoff_eq⟩
  · by_cases hlt_d : ℓ < dec.depth
    · have hoff_eq : decodeSlotOff dec mem' code = decodeSlotOff dec mem code := by
        dsimp only [decodeSlotOff]
        rw [ite_eq_right hℓ1, ite_eq_left hlt_d, ite_eq_right hℓ1, ite_eq_left hlt_d,
          levelDescPure_eq_of_desc hdesc hlt_d.le]
      refine ⟨⟨hoff_eq.symm ▸ hv.off_lt, fun he1 => absurd he1 hℓ1, fun h2 hlt' => ?_,
        fun _ hd => absurd hd hlt_d.ne, fun _ hgt => absurd hgt (by omega)⟩, hoff_eq⟩
      dsimp only
      rw [levelDescPure_eq_of_desc hdesc hlt'.le]
      exact hv.inner_ok h2 hlt'
    · by_cases heq_d : ℓ = dec.depth
      · have hoff_eq : decodeSlotOff dec mem' code = decodeSlotOff dec mem code := by
          dsimp only [decodeSlotOff]
          rw [ite_eq_right hℓ1, ite_eq_right hlt_d, ite_eq_left heq_d,
            ite_eq_right hℓ1, ite_eq_right hlt_d, ite_eq_left heq_d]
        exact ⟨⟨hoff_eq.symm ▸ hv.off_lt, fun he1 => absurd he1 hℓ1,
          fun _ hlt' => absurd hlt' hlt_d, hv.leaf_ok, fun _ hgt => absurd hgt (by omega)⟩, hoff_eq⟩
      · have hgt_d : dec.depth < ℓ := by omega
        obtain ⟨hs_cap, hj1_ok, hj2_ok⟩ := hv.ext_ok (by omega) hgt_d
        obtain ⟨hext0, hext1⟩ := extSlot_eq_of_ext hext hs_cap
        have hoff_eq : decodeSlotOff dec mem' code = decodeSlotOff dec mem code := by
          dsimp only [decodeSlotOff]
          rw [ite_eq_right hℓ1, ite_eq_right hlt_d, ite_eq_right heq_d,
            ite_eq_right hℓ1, ite_eq_right hlt_d, ite_eq_right heq_d, hext0, hext1]
          by_cases hj1 : readExtSlotLvl dec mem (slotCodeSlot dec.shiftBits code) ≤ 1
          · rw [ite_eq_left hj1, ite_eq_left hj1]
            exact (poolSlotValid_and_decode_congr hdir hss hru (hj1_ok hj1)).2
          · rw [ite_eq_right hj1, ite_eq_right hj1,
              levelDescPure_eq_of_desc hdesc (hj2_ok (by omega)).1]
        refine ⟨⟨hoff_eq.symm ▸ hv.off_lt, fun he1 => absurd he1 hℓ1,
          fun _ hlt' => absurd hlt' hlt_d, fun _ hd => absurd hd heq_d, fun _ _ => ?_⟩, hoff_eq⟩
        dsimp only
        rw [hext0, hext1]
        refine ⟨hs_cap, fun hj1 => (poolSlotValid_and_decode_congr hdir hss hru (hj1_ok hj1)).1,
          fun hj2 => ?_⟩
        rw [levelDescPure_eq_of_desc hdesc (hj2_ok hj2).1]
        exact hj2_ok hj2

private theorem valPermMetaReads_congr {w totalBits : ℕ} {e : ValPermEnv}
    {newOff : Fin e.len → ℕ} {oldCode oldOff : Fin e.len → ℕ}
    {nextFn prevFn : Fin e.len → Option (Fin e.len)} {mem mem' : ℕ → ℕ} {s : Memory.State}
    (hl : ValPermLayout w totalBits e s)
    (heq : ∀ off width, valPermFramePred e newOff off width →
      readBitsAt e.streamBase off width w mem' = readBitsAt e.streamBase off width w mem)
    (hg : ValPermGraph e oldCode oldOff newOff nextFn prevFn) :
    (∀ i : Fin e.len, readOldCode e mem' i.val = readOldCode e mem i.val ∧
      readNewCode e mem' i.val = readNewCode e mem i.val ∧
      readNext e mem' i.val = readNext e mem i.val ∧
      readPrev e mem' i.val = readPrev e mem i.val) ∧
    (∀ k < (e.dec.depth + 1) * 24,
      readBitsAt e.dec.streamBase (e.dec.descBaseOff + k * e.dec.descFieldBits)
        e.dec.descFieldBits e.dec.w mem' =
      readBitsAt e.dec.streamBase (e.dec.descBaseOff + k * e.dec.descFieldBits)
        e.dec.descFieldBits e.dec.w mem) ∧
    (∀ k < e.dec.extTabCap * 4,
      readBitsAt e.dec.streamBase (e.dec.extTabBitOff + k * e.dec.descFieldBits)
        e.dec.descFieldBits e.dec.w mem' =
      readBitsAt e.dec.streamBase (e.dec.extTabBitOff + k * e.dec.descFieldBits)
        e.dec.descFieldBits e.dec.w mem) ∧
    (∀ idx < poolDirFields e.dec.pool,
      readDirField e.dec.pool mem' idx = readDirField e.dec.pool mem idx) := by
  have hew : e.w = w := hl.decLayout.pool_valid.hw
  have hd := hg.done_meta_disj
  have hm := hg.new_meta_disj
  have heq_sub : ∀ {base width cap totalW off₀ : ℕ} (_ : off₀ < cap),
      cap * width = totalW →
      BitSliceDisj e.doneBitOff e.len base totalW →
      (∀ m, BitSliceDisj (newOff m) e.valLowBits base totalW) →
      readBitsAt e.streamBase (base + off₀ * width) width e.w mem' =
        readBitsAt e.streamBase (base + off₀ * width) width e.w mem := by
    intro base width cap totalW off₀ hoff hmul hdisj_d hdisj_n
    have hb0 := slice_elem_bounds (base := base) (width := width) hoff
    have hb : base ≤ base + off₀ * width ∧
        base + off₀ * width + width ≤ base + totalW :=
      ⟨hb0.1, hmul ▸ hb0.2⟩
    change readBitsAt e.streamBase _ _ e.w mem' = readBitsAt e.streamBase _ _ e.w mem
    rw [hew, heq _ _ ⟨bitSliceDisj_sub_left hb hdisj_d.symm,
      fun m => bitSliceDisj_sub_left hb (hdisj_n m).symm⟩]
  refine ⟨fun i => ⟨?_, ?_, ?_, ?_⟩, fun k hk => ?_, fun k hk => ?_, fun idx hidx => ?_⟩
  · have hb := strided_elem_bounds (base := e.oldCodeBitOff) (kw := e.slotBits)
      (stride := e.codeStride) i.isLt
    dsimp only [readOldCode]
    rw [hew, heq _ _ ⟨bitSliceDisj_sub_left hb hd.oldCode_disj.symm,
      fun m => bitSliceDisj_sub_left hb (hm m).oldCode_disj.symm⟩]
  · have hb := strided_elem_bounds (base := e.newCodeBitOff) (kw := e.slotBits)
      (stride := e.codeStride) i.isLt
    dsimp only [readNewCode]
    rw [hew, heq _ _ ⟨bitSliceDisj_sub_left hb hd.newCode_disj.symm,
      fun m => bitSliceDisj_sub_left hb (hm m).newCode_disj.symm⟩]
  · have hb := slice_elem_bounds (base := e.nextBitOff) (width := e.ptrBits) i.isLt
    dsimp only [readNext]
    rw [hew, heq _ _ ⟨bitSliceDisj_sub_left hb hd.next_disj.symm,
      fun m => bitSliceDisj_sub_left hb (hm m).next_disj.symm⟩]
  · have hb := slice_elem_bounds (base := e.prevBitOff) (width := e.ptrBits) i.isLt
    dsimp only [readPrev]
    rw [hew, heq _ _ ⟨bitSliceDisj_sub_left hb hd.prev_disj.symm,
      fun m => bitSliceDisj_sub_left hb (hm m).prev_disj.symm⟩]
  · exact heq_sub (base := e.dec.descBaseOff) (width := e.dec.descFieldBits)
      (cap := (e.dec.depth + 1) * 24) hk (Nat.mul_assoc _ _ _) hd.desc_disj
      fun m => (hm m).desc_disj
  · exact heq_sub (base := e.dec.extTabBitOff) (width := e.dec.descFieldBits)
      (cap := e.dec.extTabCap * 4) hk (Nat.mul_assoc _ _ _) hd.extTab_disj
      fun m => (hm m).extTab_disj
  · exact heq_sub (base := e.dec.pool.dirBitOff) (width := e.dec.pool.ptrBits)
      (cap := poolDirFields e.dec.pool) hidx rfl hd.poolDir_disj
      fun m => (hm m).poolDir_disj

/-- Preserve `ValPermMetaLoaded` across any bitstream update fixing `valPermFramePred e newOff`. -/
theorem valPermMetaLoaded_congr {w totalBits : ℕ} {e : ValPermEnv}
    {oldCode newCode oldOff newOff : Fin e.len → ℕ}
    {nextFn prevFn : Fin e.len → Option (Fin e.len)} {mem mem' : ℕ → ℕ} {s : Memory.State}
    (hl : ValPermLayout w totalBits e s)
    (hmeta : ValPermMetaLoaded w totalBits e oldCode newCode oldOff newOff nextFn prevFn mem)
    (heq : ∀ off width, valPermFramePred e newOff off width →
      readBitsAt e.streamBase off width w mem' = readBitsAt e.streamBase off width w mem)
    (hg : ValPermGraph e oldCode oldOff newOff nextFn prevFn) :
    ValPermMetaLoaded w totalBits e oldCode newCode oldOff newOff nextFn prevFn mem' := by
  obtain ⟨harr, hdesc_eq, hext_eq, hdir_eq⟩ := valPermMetaReads_congr hl heq hg
  refine ⟨fun i => (harr i).1.trans (hmeta.oldCode_eq i),
    fun i => (harr i).2.1.trans (hmeta.newCode_eq i),
    fun i => (harr i).2.2.1.trans (hmeta.next_eq i),
    fun i => (harr i).2.2.2.trans (hmeta.prev_eq i), fun i hnz => ?_, fun i => ?_⟩
  · obtain ⟨hv, hoff⟩ := hmeta.oldSlot_eq i hnz
    obtain ⟨hv', heq'⟩ := validActiveSlotCode_and_decode_congr hdesc_eq hext_eq hdir_eq
      hl.decLayout.pool_valid.hslab hl.decLayout.rootU1_lt hv
    exact ⟨hv', heq'.trans hoff⟩
  · obtain ⟨hv, hoff⟩ := hmeta.newSlot_eq i
    obtain ⟨hv', heq'⟩ := validActiveSlotCode_and_decode_congr hdesc_eq hext_eq hdir_eq
      hl.decLayout.pool_valid.hslab hl.decLayout.rootU1_lt hv
    exact ⟨hv', heq'.trans hoff⟩

/-! ## Section 3: Atomic Value-Slot Programs -/

/-- Read item `idx`'s `valLowBits`-bit value: returns `e.freshValLow` when `oldCode[idx]` has
`slotCodeLevel = 0`, otherwise decodes `oldCode[idx]` and reads `e.valLowBits` bits. -/
@[expose] def readOldSlotProg : ValPermEnv × ℕ → Memory.Prog ℕ
  | (e, idx) => do
    let code ← readBitsAtGenProg
      ⟨e.streamBase, e.oldCodeBitOff + idx * e.codeStride, e.slotBits, e.w⟩
    if (code >>> (2 * e.dec.shiftBits)) = 0 then
      pure e.freshValLow
    else do
      let off ← decodeSlotProg (e.dec, code)
      readBitsAtGenProg ⟨e.streamBase, off, e.valLowBits, e.w⟩

/-- Safety precondition for `readOldSlotProg`. -/
@[expose] def ReadOldSlotPre (w : ℕ) : ValPermEnv × ℕ → Memory.State → Prop
  | (e, idx), s =>
    ∃ totalBits, ValPermLayout w totalBits e s ∧ idx < e.len ∧
      (slotCodeLevel e.dec.shiftBits (readOldCode e s.mem idx) ≠ 0 →
        ValidActiveSlotCode w totalBits e.dec s.mem (readOldCode e s.mem idx))

private theorem valPermEnv_coord_fits {w : ℕ} {β : Type} [WordEncoding β] {e : ValPermEnv}
    {rest : β} (hwords : ∀ i, Fits w (WordEncoding.encode (e, rest) i)) :
    e.codeStride < 2 ^ w ∧ e.slotBits < 2 ^ w ∧ e.valLowBits < 2 ^ w ∧
    e.freshValLow < 2 ^ w ∧ e.ptrBits < 2 ^ w ∧ e.doneBitOff < 2 ^ w ∧
    e.nextBitOff < 2 ^ w ∧ e.prevBitOff < 2 ^ w ∧ e.oldCodeBitOff < 2 ^ w ∧
    e.newCodeBitOff < 2 ^ w ∧ e.len < 2 ^ w :=
  have he : ∀ i : Fin 35, Fits w (WordEncoding.encode e i) := fun i =>
    appendWords_castAdd (WordEncoding.encode (α := ValPermEnv))
      (WordEncoding.encode (α := β)) (e, rest) i ▸
      hwords (Fin.castAdd (WordEncoding.width β) i)
  ⟨he 3, he 2, he 1, he 10, he 6, he 9, he 7, he 8, he 4, he 5, he 0⟩

private theorem valPermEnv_coord_fits_left {w : ℕ} {β γ : Type} [WordEncoding β] [WordEncoding γ]
    {e : ValPermEnv} {r1 : β} {r2 : γ}
    (hwords : ∀ i, Fits w (WordEncoding.encode ((e, r1), r2) i)) :
    e.codeStride < 2 ^ w ∧ e.slotBits < 2 ^ w ∧ e.valLowBits < 2 ^ w ∧
    e.freshValLow < 2 ^ w ∧ e.ptrBits < 2 ^ w ∧ e.doneBitOff < 2 ^ w ∧
    e.nextBitOff < 2 ^ w ∧ e.prevBitOff < 2 ^ w ∧ e.oldCodeBitOff < 2 ^ w ∧
    e.newCodeBitOff < 2 ^ w ∧ e.len < 2 ^ w :=
  valPermEnv_coord_fits fun i =>
    appendWords_castAdd (WordEncoding.encode (α := ValPermEnv × β))
      (WordEncoding.encode (α := γ)) ((e, r1), r2) i ▸
      hwords (Fin.castAdd (WordEncoding.width γ) i)

/-- Uniform parameter-free `Realizes .exact` certificate for `readOldSlotProg`. -/
theorem realizes_readOldSlot : Realizes .exact readOldSlotProg
    (WordEncoding.encode (α := ValPermEnv × ℕ)) (WordEncoding.encode (α := ℕ))
    ReadOldSlotPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizes_decodeSlot]
  all_goals
    rcases d with ⟨e, idx⟩
    dsimp only at *
    obtain ⟨tb, hl, hlt, hv_opt⟩ := h
    have hdl := hl.decLayout
    obtain ⟨hw, h2_lt, hw_lt, _⟩ := slotDecodeLayout_w_bounds hdl
    obtain ⟨hcs_w, hsb_w, hvl_w, hfv_w, _, _, _, _, hoc_w, _, _⟩ := valPermEnv_coord_fits hwords
    have hidx_w : Fits w idx := hwords 35
    have hbd := (strided_elem_bounds (base := e.oldCodeBitOff)
      (kw := e.slotBits) (stride := e.codeStride) hlt).2
    have hpow_sb : 2 ^ e.slotBits ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hl.slotBits_le
    repeat rw [clientState_readBitsAtGenProg] at *
    repeat rw [clientResult_readBitsAtGenProg] at *
    dsimp only [readOldCode, BitAccessPre, DecodeSlotPre, ValPermEnv.w, ValPermEnv.streamBase,
      SlotDecodeCfg.w, SlotDecodeCfg.streamBase] at *
    rw [hdl.pool_valid.hw] at *
    have hsh_lt : (readBitsAt e.dec.pool.streamBase (e.oldCodeBitOff + idx * e.codeStride)
        e.slotBits w s.mem >>> (2 * e.dec.shiftBits)) < 2 ^ w :=
      (Nat.shiftRight_le _ _).trans_lt ((readBitsAt_lt _ _ _ _ _).trans_le hpow_sb)
    first
      | exact ⟨tb, rfl, hw, hl.slotBits_le, by
          have := hl.oldCode_le
          have := hl.slotBits_pos
          omega, hdl.streamEnd_le_frontier⟩
      | (have hnz : slotCodeLevel e.dec.shiftBits
            (readBitsAt e.dec.pool.streamBase (e.oldCodeBitOff + idx * e.codeStride)
              e.slotBits w s.mem) ≠ 0 := by
          dsimp only [slotCodeLevel]
          rwa [← Nat.shiftRight_eq_div_pow]
         have hv := hv_opt hnz
         obtain ⟨_, _, hres_dec, hst_dec, -, -, hr_dec, ht_dec⟩ :=
           (decodeSlot_framedTriple hdl hv).exists_eq
         try rw [hres_dec, hr_dec, hst_dec, ht_dec]
         first
           | exact ⟨tb, hdl, hv⟩
           | exact ⟨tb, rfl, hw, hl.valLowBits_le, hv.off_lt, hdl.streamEnd_le_frontier⟩)
      | fits [hbd, hl.oldCode_le, hdl.fit_totalBits, hdl.three_shiftBits_le, h2_lt, hw_lt,
          hoc_w, hcs_w, hsb_w, hfv_w, hidx_w, hsh_lt]

private theorem readCode_framedTriple {w totalBits : ℕ} {e : ValPermEnv}
    {bitOff idx : ℕ} {s : Memory.State}
    (hl : ValPermLayout w totalBits e s) (hlt : idx < e.len)
    (hle : bitOff + stridedSpan e.len e.slotBits e.codeStride ≤ totalBits) :
    Memory.FramedTriple w s
      (readBitsAtGenProg ⟨e.streamBase, bitOff + idx * e.codeStride, e.slotBits, e.w⟩) 2 ∅
      fun r t =>
        r = readBitsAt e.streamBase (bitOff + idx * e.codeStride) e.slotBits e.w s.mem ∧
          t = s := by
  have hdl := hl.decLayout
  have hew := hdl.pool_valid.hw
  obtain ⟨hw, _⟩ := slotDecodeLayout_w_bounds hdl
  have hbd := (strided_elem_bounds (base := bitOff)
    (kw := e.slotBits) (stride := e.codeStride) hlt).2
  have hpos_code : bitOff + idx * e.codeStride < totalBits := by
    have := hl.slotBits_pos
    omega
  have hr_code := readBitsAtGenProg_framedTriple (s := s)
    (a := ⟨e.streamBase, bitOff + idx * e.codeStride, e.slotBits, e.w⟩)
    hew hw hpos_code hdl.streamEnd_le_frontier
  dsimp only at hr_code
  simpa only [hew, ValPermEnv.w] using hr_code

/-- `Memory.FramedTriple` specification for `readOldSlotProg` (`cost ≤ 56`, read-only `∅`).
Active decoded payload reads follow `Bitstream`'s padded-word contract: `off < totalBits` and
`e.valLowBits ≤ w` ensure every accessed word lies within
`[e.streamBase, e.streamBase + packedWords totalBits 1 w)` (possibly using up to `w - 1` bits of
the `2`-word padding when `off + e.valLowBits > totalBits`). -/
theorem readOldSlot_framedTriple {w totalBits : ℕ} {e : ValPermEnv} {idx : ℕ} {s : Memory.State}
    (hl : ValPermLayout w totalBits e s) (hlt : idx < e.len)
    (hv : slotCodeLevel e.dec.shiftBits (readOldCode e s.mem idx) ≠ 0 →
      ValidActiveSlotCode w totalBits e.dec s.mem (readOldCode e s.mem idx)) :
    Memory.FramedTriple w s (readOldSlotProg (e, idx)) 56 ∅ fun r t =>
      r = readOldSlotVal e s.mem idx ∧ t = s := by
  have hdl := hl.decLayout
  have hew := hdl.pool_valid.hw
  obtain ⟨hw, _⟩ := slotDecodeLayout_w_bounds hdl
  have hr_code := readCode_framedTriple hl hlt hl.oldCode_le
  change Memory.FramedTriple w s _ 2 ∅ fun r t => r = readOldCode e s.mem idx ∧ t = s at hr_code
  unfold readOldSlotProg
  dsimp only [readOldSlotVal]
  by_cases hz : slotCodeLevel e.dec.shiftBits (readOldCode e s.mem idx) = 0
  · rw [ite_eq_left hz]
    dsimp only [slotCodeLevel] at hz
    framed_triple [Nat.shiftRight_eq_div_pow, ite_eq_left hz]
  · rw [ite_eq_right hz]
    have hvc := hv hz
    have hdec := decodeSlot_framedTriple hdl hvc
    have hr_val : Memory.FramedTriple w s
        (readBitsAtGenProg ⟨e.streamBase,
          decodeSlotOff e.dec s.mem (readOldCode e s.mem idx), e.valLowBits, e.w⟩) 2 ∅
        fun r t =>
          r = readBitsAt e.streamBase (decodeSlotOff e.dec s.mem (readOldCode e s.mem idx))
            e.valLowBits e.w s.mem ∧ t = s := by
      have hr0 := readBitsAtGenProg_framedTriple (s := s)
        (a := ⟨e.streamBase, decodeSlotOff e.dec s.mem (readOldCode e s.mem idx),
          e.valLowBits, e.w⟩)
        hew hw hvc.off_lt hdl.streamEnd_le_frontier
      dsimp only at hr0
      simpa only [ValPermEnv.w, hew] using hr0
    dsimp only [slotCodeLevel] at hz
    framed_triple [Nat.shiftRight_eq_div_pow, ite_eq_right hz]

private theorem readOldSlot_state_and_result {w : ℕ} {e : ValPermEnv} {idx : ℕ} {s : Memory.State}
    (hpre : ReadOldSlotPre w (e, idx) s) :
    (Memory.spec 0).clientState s (readOldSlotProg (e, idx)) = s ∧
    (Memory.spec 0).clientResult s (readOldSlotProg (e, idx)) = readOldSlotVal e s.mem idx := by
  obtain ⟨_, hl, hlt, hv⟩ := hpre
  obtain ⟨_, _, hres, hst, -, -, hr, rfl⟩ := (readOldSlot_framedTriple hl hlt hv).exists_eq
  exact ⟨hst, hres.trans hr⟩

/-- Lower bound `2 ≤ memoryCost (readOldSlotProg (e, idx)) s` for `Realizes.iterate₀`
(used by both Pass 1 `realizes_openPathLoop` and Pass 2 `cycleStepProg` loop realization). -/
theorem memoryCost_readOldSlotProg_pos (e : ValPermEnv) (idx : ℕ) (s : Memory.State) :
    2 ≤ memoryCost (readOldSlotProg (e, idx)) s := by
  dsimp only [readOldSlotProg]
  rw [memoryCost_bind', memoryCost_readBitsAtGenProg]
  omega

/-- Write `val` into item `idx`'s decoded `valLowBits`-bit new slot. -/
@[expose] def writeNewSlotProg : (ValPermEnv × ℕ) × ℕ → Memory.Prog Unit
  | ((e, idx), val) => do
    let code ← readBitsAtGenProg
      ⟨e.streamBase, e.newCodeBitOff + idx * e.codeStride, e.slotBits, e.w⟩
    let off ← decodeSlotProg (e.dec, code)
    writeBitsAtGenProg (⟨e.streamBase, off, e.valLowBits, e.w⟩, val)

/-- Safety precondition for `writeNewSlotProg` (and `writeNewAndDoneProg`). -/
@[expose] def WriteNewSlotPre (w : ℕ) : (ValPermEnv × ℕ) × ℕ → Memory.State → Prop
  | ((e, idx), _val), s =>
    ∃ totalBits, ValPermLayout w totalBits e s ∧ idx < e.len ∧
      ValidActiveSlotCode w totalBits e.dec s.mem (readNewCode e s.mem idx)

/-- Uniform parameter-free `Realizes .exact` certificate for `writeNewSlotProg`. -/
theorem realizes_writeNewSlot : Realizes .exact writeNewSlotProg
    (WordEncoding.encode (α := (ValPermEnv × ℕ) × ℕ)) (WordEncoding.encode (α := Unit))
    WriteNewSlotPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizes_decodeSlot, realizes_writeBitsAtGen]
  all_goals
    rcases d with ⟨⟨e, idx⟩, val⟩
    dsimp only at *
    obtain ⟨tb, hl, hlt, hv⟩ := h
    have hdl := hl.decLayout
    obtain ⟨hw, _, hw_lt, _⟩ := slotDecodeLayout_w_bounds hdl
    obtain ⟨hcs_w, hsb_w, hvl_w, _, _, _, _, _, _, hnc_w, _⟩ := valPermEnv_coord_fits_left hwords
    have hidx_w : Fits w idx := hwords 35
    have hbd := (strided_elem_bounds (base := e.newCodeBitOff)
      (kw := e.slotBits) (stride := e.codeStride) hlt).2
    repeat rw [clientState_readBitsAtGenProg] at *
    repeat rw [clientResult_readBitsAtGenProg] at *
    dsimp only [readNewCode, BitAccessPre, DecodeSlotPre, ValPermEnv.w, ValPermEnv.streamBase,
      SlotDecodeCfg.w, SlotDecodeCfg.streamBase] at *
    rw [hdl.pool_valid.hw] at *
    obtain ⟨_, _, hres_dec, hst_dec, -, -, hr_dec, ht_dec⟩ :=
      (decodeSlot_framedTriple hdl hv).exists_eq
    try rw [hres_dec, hr_dec, hst_dec, ht_dec]
    first
      | exact ⟨tb, rfl, hw, hl.slotBits_le, by
          have := hl.newCode_le
          have := hl.slotBits_pos
          omega, hdl.streamEnd_le_frontier⟩
      | exact ⟨tb, hdl, hv⟩
      | exact ⟨tb, rfl, hw, hl.valLowBits_le, hv.off_lt, hdl.streamEnd_le_frontier⟩
      | fits [hv.off_lt, hl.valLowBits_le, hbd, hl.newCode_le, hdl.fit_totalBits, hw_lt,
          hnc_w, hcs_w, hsb_w, hvl_w, hidx_w]

/-- `Memory.FramedTriple` specification for `writeNewSlotProg` (`cost ≤ 58`).
The decoded payload write follows `Bitstream`'s padded-word contract: `off < totalBits` and
`e.valLowBits ≤ w` keep all modified words inside the `2`-word padded block
`[e.streamBase, e.streamBase + packedWords totalBits 1 w)` (so a slice starting near `totalBits`
may extend up to `w - 1` bits into the padding). -/
theorem writeNewSlot_framedTriple {w totalBits : ℕ} {e : ValPermEnv} {idx val : ℕ}
    {s : Memory.State} (hwf : Memory.WellFormed w s) (hl : ValPermLayout w totalBits e s)
    (hlt : idx < e.len)
    (hv : ValidActiveSlotCode w totalBits e.dec s.mem (readNewCode e s.mem idx)) :
    Memory.FramedTriple w s (writeNewSlotProg ((e, idx), val)) 58
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun r t =>
      r = () ∧
        t = { mem := (writeBitsAt e.streamBase
                (decodeSlotOff e.dec s.mem (readNewCode e s.mem idx)) e.valLowBits w s.mem val),
              frontier := s.frontier } := by
  have hdl := hl.decLayout
  have hew : e.w = w := hdl.pool_valid.hw
  have hr_code := readCode_framedTriple hl hlt hl.newCode_le
  change Memory.FramedTriple w s _ 2 ∅ fun r t => r = readNewCode e s.mem idx ∧ t = s at hr_code
  have hdec := decodeSlot_framedTriple hdl hv
  have hwr : Memory.FramedTriple w s
      (writeBitsAtGenProg (⟨e.streamBase,
        decodeSlotOff e.dec s.mem (readNewCode e s.mem idx), e.valLowBits, e.w⟩, val)) 4
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun r t =>
      r = () ∧
        t = { mem := writeBitsAt e.streamBase
                (decodeSlotOff e.dec s.mem (readNewCode e s.mem idx)) e.valLowBits w s.mem val,
              frontier := s.frontier } := by
    rw [hew]
    exact writeBitsAtGenProg_framedTriple_unit hl.valLowBits_le hv.off_lt hwf
      hdl.streamEnd_le_frontier
  unfold writeNewSlotProg
  framed_triple

private theorem writeNewSlot_state {w : ℕ} {e : ValPermEnv} {idx val : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hpre : WriteNewSlotPre w ((e, idx), val) s) :
    (Memory.spec 0).clientState s (writeNewSlotProg ((e, idx), val)) =
      { mem := (writeBitsAt e.streamBase
          (decodeSlotOff e.dec s.mem (readNewCode e s.mem idx)) e.valLowBits w s.mem val),
        frontier := s.frontier } := by
  obtain ⟨_, hl, hlt, hv⟩ := hpre
  obtain ⟨_, _, _, hst, -, -, _, rfl⟩ := (writeNewSlot_framedTriple hwf hl hlt hv).exists_eq
  exact hst

/-- Lower bound `2 ≤ memoryCost (writeNewSlotProg ((e, idx), val)) s` for `Realizes.iterate₀`
(used by Pass 2 `cycleStepProg` loop realization when closing a cycle with
`writeNewAndDoneProg`). -/
theorem memoryCost_writeNewSlotProg_pos (e : ValPermEnv) (idx val : ℕ) (s : Memory.State) :
    2 ≤ memoryCost (writeNewSlotProg ((e, idx), val)) s := by
  dsimp only [writeNewSlotProg]
  rw [memoryCost_bind', memoryCost_readBitsAtGenProg]
  omega

/-- Write `val` to item `idx`'s new slot and mark `done[idx] := 1`. -/
@[expose] def writeNewAndDoneProg : (ValPermEnv × ℕ) × ℕ → Memory.Prog Unit
  | ((e, idx), val) => do
    writeNewSlotProg ((e, idx), val)
    writeBitsAtGenProg (⟨e.streamBase, e.doneBitOff + idx, 1, e.w⟩, 1)

/-- Uniform parameter-free `Realizes .exact` certificate for `writeNewAndDoneProg`. -/
theorem realizes_writeNewAndDone : Realizes .exact writeNewAndDoneProg
    (WordEncoding.encode (α := (ValPermEnv × ℕ) × ℕ)) (WordEncoding.encode (α := Unit))
    WriteNewSlotPre (fun _ _ => 0) := by
  realize [realizes_writeNewSlot, realizes_writeBitsAtGen]
  all_goals
    rcases d with ⟨⟨e, idx⟩, val⟩
    dsimp only at *
    obtain ⟨tb, hl, hlt, hv⟩ := h
    have hdl := hl.decLayout
    obtain ⟨hw, _, hw_lt, _⟩ := slotDecodeLayout_w_bounds hdl
    obtain ⟨_, _, _, _, _, hdn_w, _⟩ := valPermEnv_coord_fits_left hwords
    have hidx_w : Fits w idx := hwords 35
    have h1_lt : 1 < 2 ^ w := Nat.one_lt_two_pow hw.ne'
    have hfr_eq := congrArg Memory.State.frontier
      (writeNewSlot_state (val := val) hmem ⟨tb, hl, hlt, hv⟩)
    have hdn_pos : e.doneBitOff + idx < tb := by
      have := hl.done_le
      omega
    first
      | exact ⟨tb, hl, hlt, hv⟩
      | exact ⟨tb, hdl.pool_valid.hw, hw, hw, hdn_pos, hfr_eq.symm ▸ hdl.streamEnd_le_frontier⟩
      | fits [hdn_pos, hdl.fit_totalBits, h1_lt, hw_lt, hdn_w, hidx_w]

/-- `Memory.FramedTriple` contract for `writeNewAndDoneProg` (`cost ≤ 62`).
Follows `Bitstream`'s padded-word contract for the decoded `e.valLowBits ≤ w`-bit payload write
(`off < totalBits`, extending at most `w - 1` bits into the `2`-word padding) while confining all
writes to `[e.streamBase, e.streamBase + packedWords totalBits 1 w)`. -/
theorem writeNewAndDone_framedTriple {w totalBits : ℕ} {e : ValPermEnv} {idx val : ℕ}
    {s : Memory.State} (hwf : Memory.WellFormed w s) (hl : ValPermLayout w totalBits e s)
    (hlt : idx < e.len)
    (hv : ValidActiveSlotCode w totalBits e.dec s.mem (readNewCode e s.mem idx)) :
    let m1 := writeBitsAt e.streamBase (decodeSlotOff e.dec s.mem (readNewCode e s.mem idx))
      e.valLowBits w s.mem val
    let m2 := writeBitsAt e.streamBase (e.doneBitOff + idx) 1 w m1 1
    Memory.FramedTriple w s (writeNewAndDoneProg ((e, idx), val)) 62
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun r t =>
      r = () ∧ t = { mem := m2, frontier := s.frontier } := by
  have hdl := hl.decLayout
  have hew : e.w = w := hdl.pool_valid.hw
  obtain ⟨hw, _⟩ := slotDecodeLayout_w_bounds hdl
  have hwn := writeNewSlot_framedTriple (val := val) hwf hl hlt hv
  let m1 := writeBitsAt e.streamBase (decodeSlotOff e.dec s.mem (readNewCode e s.mem idx))
    e.valLowBits w s.mem val
  have hwf1 : Memory.WellFormed w { mem := m1, frontier := s.frontier } :=
    hwf.writeBitsAt hl.valLowBits_le val
  have hdn_pos : e.doneBitOff + idx < totalBits := by
    have := hl.done_le
    omega
  have hwr : Memory.FramedTriple w { mem := m1, frontier := s.frontier }
      (writeBitsAtGenProg (⟨e.streamBase, e.doneBitOff + idx, 1, e.w⟩, 1)) 4
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun r t =>
      r = () ∧
        t = { mem := writeBitsAt e.streamBase (e.doneBitOff + idx) 1 w m1 1,
              frontier := s.frontier } := by
    rw [hew]
    exact writeBitsAtGenProg_framedTriple_unit hw hdn_pos hwf1 hdl.streamEnd_le_frontier
  dsimp only [m1] at hwr
  unfold writeNewAndDoneProg
  framed_triple

private theorem writeNewAndDone_frontier {w : ℕ} {e : ValPermEnv} {idx val : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hpre : WriteNewSlotPre w ((e, idx), val) s) :
    ((Memory.spec 0).clientState s (writeNewAndDoneProg ((e, idx), val))).frontier =
      s.frontier := by
  obtain ⟨_, hl, hlt, hv⟩ := hpre
  obtain ⟨_, _, _, hst, -, -, _, rfl⟩ :=
    (writeNewAndDone_framedTriple (val := val) hwf hl hlt hv).exists_eq
  rw [hst]

private theorem readDone_writeNewAndDone {w : ℕ} {e : ValPermEnv}
    {oldCode oldOff newOff : Fin e.len → ℕ} {nextFn prevFn : Fin e.len → Option (Fin e.len)}
    (hew : e.w = w) (hw : 0 < w)
    (hg : ValPermGraph e oldCode oldOff newOff nextFn prevFn) (x : Fin e.len) (mem : ℕ → ℕ)
    (val : ℕ) :
    let m1 := writeBitsAt e.streamBase (newOff x) e.valLowBits w mem val
    let m2 := writeBitsAt e.streamBase (e.doneBitOff + x.val) 1 w m1 1
    ∀ j : Fin e.len, readDone e m2 j.val = if j = x then 1 else readDone e mem j.val := by
  intro m1 m2 j
  dsimp only [readDone]
  rw [hew]
  by_cases hjx : j = x
  · rw [ite_eq_left hjx, hjx]
    exact readBitsAt_writeBitsAt_self _ _ 1 w _ (by omega)
  · rw [ite_eq_right hjx]
    have hd_jx : BitSliceDisj (e.doneBitOff + j.val) 1 (e.doneBitOff + x.val) 1 := by
      simpa only [Nat.mul_one] using
        slice_elem_disj (base := e.doneBitOff) (width := 1) (fun h => hjx (Fin.ext h))
    have hd_jn := bitSliceDisj_sub_right (done_elem_bounds j.isLt) (hg.new_done_disj x)
    exact (readBitsAt_writeBitsAt_of_disjoint hw hd_jx.symm m1 1).trans
      (readBitsAt_writeBitsAt_of_disjoint hw hd_jn mem val)

private theorem valPermMemInv_writeNewAndDone {w totalBits : ℕ} {e : ValPermEnv}
    {oldCode newCode oldOff newOff : Fin e.len → ℕ}
    {nextFn prevFn : Fin e.len → Option (Fin e.len)} {origVal : Fin e.len → ℕ}
    {s : Memory.State} (x : Fin e.len) {val : ℕ}
    (hw : 0 < w) (hl : ValPermLayout w totalBits e s)
    (hg : ValPermGraph e oldCode oldOff newOff nextFn prevFn)
    (hmeta : ValPermMetaLoaded w totalBits e oldCode newCode oldOff newOff nextFn prevFn s.mem)
    (hval_eq : val = origVal x) (hval_lt : val < 2 ^ e.valLowBits)
    (hmem : ValPermMemInv w e newOff nextFn origVal s.mem)
    (hframe : ∀ off width, valPermFramePred e newOff off width →
      readBitsAt e.streamBase off width w
        (writeBitsAt e.streamBase (e.doneBitOff + x.val) 1 w
          (writeBitsAt e.streamBase (newOff x) e.valLowBits w s.mem val) 1) =
        readBitsAt e.streamBase off width w s.mem) :
    ValPermMemInv w e newOff nextFn origVal
      (writeBitsAt e.streamBase (e.doneBitOff + x.val) 1 w
        (writeBitsAt e.streamBase (newOff x) e.valLowBits w s.mem val) 1) := by
  have hew : e.w = w := hl.decLayout.pool_valid.hw
  have hdm := readDone_writeNewAndDone hew hw hg x s.mem val
  have hmeta2 := valPermMetaLoaded_congr hl hmeta hframe hg
  refine ⟨fun j => ?_, fun j hj1 => ?_, fun j hall => ?_⟩
  · rw [hdm j]
    split_ifs
    · exact Or.inr rfl
    · exact hmem.done_bit j
  · rw [hdm j] at hj1
    by_cases hjx : j = x
    · subst hjx
      rw [readBitsAt_writeBitsAt_of_disjoint hw
            (bitSliceDisj_sub_right (done_elem_bounds j.isLt) (hg.new_done_disj j)).symm _ 1,
        readBitsAt_writeBitsAt_self _ _ _ w _ hval_lt, hval_eq]
    · rw [ite_eq_right hjx] at hj1
      exact (readBitsAt_writeBitsAt_of_disjoint hw
          (bitSliceDisj_sub_right (done_elem_bounds x.isLt) (hg.new_done_disj j)).symm _ 1).trans
        ((readBitsAt_writeBitsAt_of_disjoint hw
            (hg.new_pairwise_disj x j (Ne.symm hjx)) s.mem val).trans (hmem.new_ok j hj1))
  · have hold_s : readOldSlotVal e s.mem j.val = origVal j := by
      refine hmem.old_ok j fun i hi => ?_
      have h0 := hall i hi
      rw [hdm i] at h0
      by_cases hix : i = x
      · rw [ite_eq_left hix] at h0
        omega
      · rwa [ite_eq_right hix] at h0
    dsimp only [readOldSlotVal] at hold_s ⊢
    rw [hmeta2.oldCode_eq j, hew]
    rw [hmeta.oldCode_eq j, hew] at hold_s
    by_cases hz : slotCodeLevel e.dec.shiftBits (oldCode j) = 0
    · rw [ite_eq_left hz] at hold_s ⊢
      exact hold_s
    · rw [ite_eq_right hz] at hold_s ⊢
      rw [(hmeta2.oldSlot_eq j hz).2]
      rw [(hmeta.oldSlot_eq j hz).2] at hold_s
      have hnot_edge : nextFn x ≠ some j := fun hedge => by
        have h0 := hall x hedge
        rw [hdm x, ite_eq_left rfl] at h0
        omega
      exact (readBitsAt_writeBitsAt_of_disjoint hw
          (bitSliceDisj_sub_right (done_elem_bounds x.isLt) (hg.old_done_disj j hz)).symm _ 1).trans
        ((readBitsAt_writeBitsAt_of_disjoint hw
          (hg.new_old_disj x j hz hnot_edge) s.mem val).trans hold_s)

/-- Postcondition bundle shared by `writeNewAndDone_spec` and `copySlotDone_spec`. -/
structure ValPermWritePost (w : ℕ) (e : ValPermEnv) (newOff : Fin e.len → ℕ)
    (nextFn : Fin e.len → Option (Fin e.len)) (origVal : Fin e.len → ℕ)
    (x : Fin e.len) (s s' : Memory.State) : Prop where
  /-- Preserves `s.frontier`. -/
  frontier_eq : s'.frontier = s.frontier
  /-- Preserves `Memory.WellFormed`. -/
  wf : Memory.WellFormed w s'
  /-- Marks `done[x] = 1` and leaves every other `done[j]` unchanged. -/
  done_eq : ∀ j : Fin e.len,
    readDone e s'.mem j.val = if j = x then 1 else readDone e s.mem j.val
  /-- Preserves `ValPermMemInv`. -/
  mem_inv : ValPermMemInv w e newOff nextFn origVal s'.mem
  /-- Preserves every bitstream slice satisfying `valPermFramePred e newOff`. -/
  frame : ∀ off width, valPermFramePred e newOff off width →
    readBitsAt e.streamBase off width w s'.mem =
      readBitsAt e.streamBase off width w s.mem

/-- Functional `Memory.FramedTriple` specification for `writeNewAndDoneProg` (`cost ≤ 62`). -/
theorem writeNewAndDone_spec {w totalBits : ℕ} {e : ValPermEnv}
    {oldCode newCode oldOff newOff : Fin e.len → ℕ}
    {nextFn prevFn : Fin e.len → Option (Fin e.len)} {origVal : Fin e.len → ℕ}
    {s : Memory.State} (x : Fin e.len) {val : ℕ}
    (hwf : Memory.WellFormed w s) (hl : ValPermLayout w totalBits e s)
    (hg : ValPermGraph e oldCode oldOff newOff nextFn prevFn)
    (hmeta : ValPermMetaLoaded w totalBits e oldCode newCode oldOff newOff nextFn prevFn s.mem)
    (hval_eq : val = origVal x) (hval_lt : val < 2 ^ e.valLowBits)
    (hmem : ValPermMemInv w e newOff nextFn origVal s.mem) :
    let prog := writeNewAndDoneProg ((e, x.val), val)
    let S := Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)
    Memory.FramedTriple w s prog 62 S fun _ s' =>
      ValPermWritePost w e newOff nextFn origVal x s s' := by
  have hew := hl.decLayout.pool_valid.hw
  obtain ⟨hw, _⟩ := slotDecodeLayout_w_bounds hl.decLayout
  have hnc := hmeta.newCode_eq x
  have hns := hmeta.newSlot_eq x
  have hft0 := writeNewAndDone_framedTriple (val := val) hwf hl x.isLt (hnc ▸ hns.1)
  rw [hnc, hns.2] at hft0
  refine hft0.mono le_rfl fun _ s' ⟨_, hs'⟩ => ?_
  subst hs'
  have hframe : ∀ off width, valPermFramePred e newOff off width →
      readBitsAt e.streamBase off width w
        (writeBitsAt e.streamBase (e.doneBitOff + x.val) 1 w
          (writeBitsAt e.streamBase (newOff x) e.valLowBits w s.mem val) 1) =
        readBitsAt e.streamBase off width w s.mem := fun off width hf =>
    (readBitsAt_writeBitsAt_of_disjoint hw
      (bitSliceDisj_sub_right (done_elem_bounds x.isLt) hf.1).symm _ 1).trans
      (readBitsAt_writeBitsAt_of_disjoint hw (hf.2 x).symm s.mem val)
  exact ⟨rfl, (hwf.writeBitsAt hl.valLowBits_le val).writeBitsAt (by omega) 1,
    readDone_writeNewAndDone hew hw hg x s.mem val,
    valPermMemInv_writeNewAndDone x hw hl hg hmeta hval_eq hval_lt hmem hframe, hframe⟩

/-- Copy `old[idx]` directly to `new[idx]` and mark `done[idx] := 1`. -/
@[expose] def copySlotDoneProg : ValPermEnv × ℕ → Memory.Prog Unit
  | (e, idx) => do
    let val ← readOldSlotProg (e, idx)
    writeNewAndDoneProg ((e, idx), val)

/-- Safety precondition for `copySlotDoneProg` (`ReadOldSlotPre` plus `WriteNewSlotPre`). -/
@[expose] def CopySlotDonePre (w : ℕ) : ValPermEnv × ℕ → Memory.State → Prop
  | (e, idx), s =>
    ReadOldSlotPre w (e, idx) s ∧ WriteNewSlotPre w ((e, idx), 0) s

/-- Uniform parameter-free `Realizes .exact` certificate for `copySlotDoneProg`. -/
theorem realizes_copySlotDone : Realizes .exact copySlotDoneProg
    (WordEncoding.encode (α := ValPermEnv × ℕ)) (WordEncoding.encode (α := Unit))
    CopySlotDonePre (fun _ _ => 0) := by
  realize [realizes_readOldSlot, realizes_writeNewAndDone]
  all_goals
    rcases d with ⟨e, idx⟩
    dsimp only [CopySlotDonePre] at h ⊢
    obtain ⟨hro, hwn⟩ := h
    obtain ⟨hst, _⟩ := readOldSlot_state_and_result hro
    dsimp only [WriteNewSlotPre] at hwn ⊢
    try rw [hst]
    first | exact hro | exact hwn

private theorem copySlotDone_frontier {w : ℕ} {e : ValPermEnv} {idx : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hpre : CopySlotDonePre w (e, idx) s) :
    ((Memory.spec 0).clientState s (copySlotDoneProg (e, idx))).frontier = s.frontier := by
  dsimp only [copySlotDoneProg]
  rw [StateTransitionSpec.clientState_bind, (readOldSlot_state_and_result hpre.1).1]
  exact writeNewAndDone_frontier hwf hpre.2

/-- Extract `ValPermSlotsBounded` from `ValPermMetaLoaded`. -/
theorem slotsBounded_of_meta {w totalBits : ℕ} {e : ValPermEnv}
    {oldCode newCode oldOff newOff : Fin e.len → ℕ}
    {nextFn prevFn : Fin e.len → Option (Fin e.len)} {mem : ℕ → ℕ}
    (hmeta : ValPermMetaLoaded w totalBits e oldCode newCode oldOff newOff nextFn prevFn mem) :
    ValPermSlotsBounded w totalBits e mem := fun i =>
  ⟨fun hnz => by
    rw [hmeta.oldCode_eq i] at hnz ⊢
    exact (hmeta.oldSlot_eq i hnz).1,
   by
    rw [hmeta.newCode_eq i]
    exact (hmeta.newSlot_eq i).1⟩

/-- Derive `ReadOldSlotPre` from `ValPermLayout` and `ValPermSlotsBounded`. -/
theorem readOldSlotPre_of_slots {w totalBits : ℕ} {e : ValPermEnv} {s s' : Memory.State}
    (hl : ValPermLayout w totalBits e s) (hfr : s.frontier ≤ s'.frontier)
    (hslots : ValPermSlotsBounded w totalBits e s'.mem) {idx : ℕ} (hlt : idx < e.len) :
    ReadOldSlotPre w (e, idx) s' :=
  ⟨totalBits, valPermLayout_frontier_congr hl hfr, hlt, (hslots ⟨idx, hlt⟩).1⟩

/-- Derive `WriteNewSlotPre` from `ValPermLayout` and `ValPermSlotsBounded`. -/
theorem writeNewSlotPre_of_slots {w totalBits : ℕ} {e : ValPermEnv} {s s' : Memory.State}
    (hl : ValPermLayout w totalBits e s) (hfr : s.frontier ≤ s'.frontier)
    (hslots : ValPermSlotsBounded w totalBits e s'.mem) {idx val : ℕ} (hlt : idx < e.len) :
    WriteNewSlotPre w ((e, idx), val) s' :=
  ⟨totalBits, valPermLayout_frontier_congr hl hfr, hlt, (hslots ⟨idx, hlt⟩).2⟩

/-- Derive `CopySlotDonePre` from `ValPermLayout` and `ValPermSlotsBounded`. -/
theorem copySlotDonePre_of_slots {w totalBits : ℕ} {e : ValPermEnv} {s s' : Memory.State}
    (hl : ValPermLayout w totalBits e s) (hfr : s.frontier ≤ s'.frontier)
    (hslots : ValPermSlotsBounded w totalBits e s'.mem) {idx : ℕ} (hlt : idx < e.len) :
    CopySlotDonePre w (e, idx) s' :=
  ⟨readOldSlotPre_of_slots hl hfr hslots hlt, writeNewSlotPre_of_slots hl hfr hslots hlt⟩

/-- Functional `Memory.FramedTriple` specification for `copySlotDoneProg` (`cost ≤ 118`). -/
theorem copySlotDone_spec {w totalBits : ℕ} {e : ValPermEnv}
    {oldCode newCode oldOff newOff : Fin e.len → ℕ}
    {nextFn prevFn : Fin e.len → Option (Fin e.len)} {origVal : Fin e.len → ℕ}
    {s : Memory.State} (x : Fin e.len)
    (hwf : Memory.WellFormed w s) (hl : ValPermLayout w totalBits e s)
    (hg : ValPermGraph e oldCode oldOff newOff nextFn prevFn)
    (hmeta : ValPermMetaLoaded w totalBits e oldCode newCode oldOff newOff nextFn prevFn s.mem)
    (hread_old : readOldSlotVal e s.mem x.val = origVal x)
    (hmem : ValPermMemInv w e newOff nextFn origVal s.mem) :
    let prog := copySlotDoneProg (e, x.val)
    let S := Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)
    Memory.FramedTriple w s prog 118 S fun _ s' =>
      ValPermWritePost w e newOff nextFn origVal x s s' := by
  have hro := readOldSlot_framedTriple hl x.isLt (slotsBounded_of_meta hmeta x).1
  have hwn := writeNewAndDone_spec x hwf hl hg hmeta hread_old
    (readOldSlotVal_lt hl.freshValLow_lt s.mem x.val) hmem
  unfold copySlotDoneProg
  framed_triple

/-! ## Section 4: Pass 1 Open-Path Loop (`openPathStepProg`, `openPathLoopProg`) -/

/-- Single flat step of the open-path pass (`openPathLoopProg`). -/
@[expose] def openPathStepProg : ValPermEnv × OpenPathState → Memory.Prog OpenPathState
  | (e, st) =>
    if st.mode = 0 then
      if st.k < e.len then do
        let d ← readBitsAtGenProg ⟨e.streamBase, e.doneBitOff + st.k, 1, e.w⟩
        if d = 1 then pure ⟨0, st.k + 1, st.cur⟩
        else do
          let nxtEnc ← readBitsAtGenProg
            ⟨e.streamBase, e.nextBitOff + st.k * e.ptrBits, e.ptrBits, e.w⟩
          if nxtEnc = 0 then do
            copySlotDoneProg (e, st.k)
            let prvEnc ← readBitsAtGenProg
              ⟨e.streamBase, e.prevBitOff + st.k * e.ptrBits, e.ptrBits, e.w⟩
            if prvEnc = 0 then pure ⟨0, st.k + 1, st.cur⟩ else pure ⟨1, st.k, prvEnc - 1⟩
          else pure ⟨0, st.k + 1, st.cur⟩
      else do
        let _ ← readBitsAtGenProg ⟨e.streamBase, 0, 1, e.w⟩
        pure st
    else do
      copySlotDoneProg (e, st.cur)
      let prvEnc ← readBitsAtGenProg
        ⟨e.streamBase, e.prevBitOff + st.cur * e.ptrBits, e.ptrBits, e.w⟩
      if prvEnc = 0 then pure ⟨0, st.k + 1, st.cur⟩ else pure ⟨1, st.k, prvEnc - 1⟩

/-- Safety precondition for `openPathStepProg`. -/
@[expose] def OpenPathStepPre (w : ℕ) : ValPermEnv × OpenPathState → Memory.State → Prop
  | (e, st), s =>
    ∃ totalBits, ValPermLayout w totalBits e s ∧
      ValPermSlotsBounded w totalBits e s.mem ∧
      (st.mode = 0 → st.k ≤ e.len) ∧ (st.mode ≠ 0 → st.k < e.len ∧ st.cur < e.len)

private theorem openPath_prevRead_aux {w tb : ℕ} {e : ValPermEnv}
    {s : Memory.State} (hl : ValPermLayout w tb e s)
    (hwf : Memory.WellFormed w s) (hslots : ValPermSlotsBounded w tb e s.mem)
    {idx : ℕ} (hlt : idx < e.len) (hw : 0 < w) (hpow_pb : 2 ^ e.ptrBits ≤ 2 ^ w) :
    let s₁ := (Memory.spec 0).clientState s (copySlotDoneProg (e, idx))
    BitAccessPre w ⟨e.dec.pool.streamBase, e.prevBitOff + idx * e.ptrBits, e.ptrBits, w⟩ s₁ ∧
    readBitsAt e.dec.pool.streamBase (e.prevBitOff + idx * e.ptrBits) e.ptrBits w s₁.mem < 2 ^ w ∧
    e.prevBitOff + idx * e.ptrBits + e.ptrBits ≤ e.prevBitOff + e.len * e.ptrBits := by
  have hbd := (slice_elem_bounds (base := e.prevBitOff) (width := e.ptrBits) hlt).2
  have hfr := copySlotDone_frontier hwf (copySlotDonePre_of_slots hl le_rfl hslots hlt)
  refine ⟨⟨tb, rfl, hw, hl.ptrBits_le, ?_,
      hfr.symm ▸ hl.decLayout.streamEnd_le_frontier⟩,
    (readBitsAt_lt _ _ _ _ _).trans_le hpow_pb, hbd⟩
  dsimp only
  have := hl.prev_le
  have := hl.ptrBits_pos
  omega

/-- Uniform parameter-free `Realizes .exact` certificate for `openPathStepProg`. -/
theorem realizes_openPathStep : Realizes .exact openPathStepProg
    (WordEncoding.encode (α := ValPermEnv × OpenPathState))
    (WordEncoding.encode (α := OpenPathState)) OpenPathStepPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizes_copySlotDone]
  all_goals
    rcases d with ⟨e, st⟩
    dsimp only at *
    obtain ⟨tb, hl, hslots, hm0, hm1⟩ := h
    have hdl := hl.decLayout
    obtain ⟨hw, h1_lt_w, hw_lt, htb_pos⟩ := slotDecodeLayout_w_bounds hdl
    have hew := hdl.pool_valid.hw
    have h1_lt : 1 < 2 ^ w := Nat.one_lt_two_pow hw.ne'
    have hpow_pb : 2 ^ e.ptrBits ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hl.ptrBits_le
    obtain ⟨_, _, _, _, hpb_w, hdn_w, hnx_w, hpr_w, _, _, hlen_w⟩ := valPermEnv_coord_fits hwords
    have hst_mode_w : Fits w st.mode := hwords 35
    have hst_k_w : Fits w st.k := hwords 36
    have hst_cur_w : Fits w st.cur := hwords 37
    simp only [ValPermEnv.w, ValPermEnv.streamBase,
      clientState_readBitsAtGenProg, clientResult_readBitsAtGenProg, hew] at *
    first
      | exact copySlotDonePre_of_slots hl le_rfl hslots (by assumption)
      | exact copySlotDonePre_of_slots hl le_rfl hslots (hm1 (by assumption)).2
      | (refine Nat.succ_le_of_lt (Nat.pos_of_ne_zero ?_)
         omega)
      | (dsimp only [BitAccessPre]
         first
           | exact ⟨tb, rfl, hw, Nat.succ_le_of_lt hw, htb_pos, hdl.streamEnd_le_frontier⟩
           | exact ⟨tb, rfl, hw, Nat.succ_le_of_lt hw, by
               have := hl.done_le
               omega, hdl.streamEnd_le_frontier⟩
           | (have hlt : st.k < e.len := by assumption
              exact ⟨tb, rfl, hw, hl.ptrBits_le, by
                have := (slice_elem_bounds (base := e.nextBitOff) (width := e.ptrBits) hlt).2
                have := hl.next_le
                have := hl.ptrBits_pos
                omega, hdl.streamEnd_le_frontier⟩))
      | (have hlt : st.k < e.len := by assumption
         obtain ⟨hpre_p, hlt_pv, hbd⟩ := openPath_prevRead_aux hl hmem hslots hlt hw hpow_pb
         first
           | exact hpre_p
           | fits [hbd, hl.prev_le, hdl.fit_totalBits, hl.fit_three_len, hlt_pv, hw_lt, hpr_w,
               hpb_w, hst_k_w, hst_cur_w, h1_lt, hlt])
      | (have hlt := (hm1 (by assumption)).2
         obtain ⟨hpre_p, hlt_pv, hbd⟩ := openPath_prevRead_aux hl hmem hslots hlt hw hpow_pb
         first
           | exact hpre_p
           | fits [hbd, hl.prev_le, hdl.fit_totalBits, hl.fit_three_len, hlt_pv, hw_lt, hpr_w,
               hpb_w, hst_k_w, hst_cur_w, h1_lt, (hm1 (by assumption)).1, hlt])
      | fits [hdl.fit_totalBits, hl.done_le, hl.next_le, hl.prev_le, hl.fit_three_len,
          h1_lt, h1_lt_w, hw_lt, hpow_pb, hpb_w, hdn_w, hnx_w, hpr_w, hlen_w,
          hst_mode_w, hst_k_w, hst_cur_w]

/-- Flat `2 * len`-iteration open-path pass wrapper. -/
@[expose] def openPathLoopProg : (ValPermEnv × OpenPathState) × ℕ → Memory.Prog OpenPathState :=
  fun ((e, st), fuel) => iterate openPathStepProg e fuel st

/-- Uniform parameter-free `Realizes .exact` certificate for `openPathLoopProg`. -/
theorem realizes_openPathLoop : Realizes .exact openPathLoopProg
    (WordEncoding.encode (α := (ValPermEnv × OpenPathState) × ℕ))
    (WordEncoding.encode (α := OpenPathState))
    (fun w ((e, st), fuel) s => iterationSafe openPathStepProg OpenPathStepPre w e fuel st s)
    (fun _ _ => 0) :=
  Realizes.iterate₀ (WordEncoding.encode (α := ValPermEnv))
    (WordEncoding.encode (α := OpenPathState)) realizes_openPathStep fun ⟨e, st⟩ s => by
      dsimp only [openPathStepProg]
      split_ifs
      · rw [memoryCost_bind', memoryCost_readBitsAtGenProg]
        omega
      · rw [memoryCost_bind', memoryCost_readBitsAtGenProg]
        omega
      · dsimp only [copySlotDoneProg]
        rw [memoryCost_bind', memoryCost_bind']
        have := memoryCost_readOldSlotProg_pos e st.cur s
        omega

/-- Loop invariant for `openPathLoopProg`. -/
private structure OpenPathInv (w : ℕ) (e : ValPermEnv) (newOff : Fin e.len → ℕ)
    (nextFn : Fin e.len → Option (Fin e.len)) (origVal : Fin e.len → ℕ)
    (st : OpenPathState) (mem : ℕ → ℕ) : Prop where
  mode_valid : st.mode = 0 ∨ st.mode = 1
  k_le : st.k ≤ e.len
  mem_inv : ValPermMemInv w e newOff nextFn origVal mem
  tails_done_lt : ∀ j : Fin e.len, j.val < st.k → nextFn j = none → readDone e mem j.val = 1
  done_reaches : ∀ i : Fin e.len, readDone e mem i.val = 1 → ReachesSink nextFn i
  mode0_edges : st.mode = 0 → ∀ i j : Fin e.len, nextFn i = some j →
    (readDone e mem i.val = 1 ↔ readDone e mem j.val = 1)
  mode1_state : st.mode = 1 → ∃ _hk : st.k < e.len, ∃ hc : st.cur < e.len,
    readDone e mem st.k = 1 ∧ readDone e mem st.cur = 0 ∧
    (∃ z : Fin e.len, nextFn ⟨st.cur, hc⟩ = some z ∧ readDone e mem z.val = 1) ∧
    ∀ i j : Fin e.len, nextFn i = some j →
      (readDone e mem i.val = 1 ↔ (readDone e mem j.val = 1 ∧ i ≠ ⟨st.cur, hc⟩))

private def openPathPot (e : ValPermEnv) (st : OpenPathState) (mem : ℕ → ℕ) : ℕ :=
  st.k + ((Finset.univ : Finset (Fin e.len)).filter fun j => readDone e mem j.val = 1).card

private theorem openPathPot_lt_of_active {w : ℕ} {e : ValPermEnv} {newOff : Fin e.len → ℕ}
    {nextFn : Fin e.len → Option (Fin e.len)} {origVal : Fin e.len → ℕ}
    {st : OpenPathState} {mem : ℕ → ℕ}
    (hinv : OpenPathInv w e newOff nextFn origVal st mem)
    (hact : ¬(st.mode = 0 ∧ st.k = e.len)) : openPathPot e st mem < 2 * e.len := by
  rw [openPathPot, Nat.two_mul]
  rcases hinv.mode_valid with hm0 | hm1
  · exact Nat.add_lt_add_of_lt_of_le (lt_of_le_of_ne hinv.k_le fun h => hact ⟨hm0, h⟩)
      ((Finset.card_filter_le (Finset.univ : Finset (Fin e.len)) _).trans_eq (Finset.card_fin _))
  · obtain ⟨_, hc, _, hcur0, _, _⟩ := hinv.mode1_state hm1
    exact Nat.add_lt_add_of_le_of_lt hinv.k_le ((Finset.card_lt_card (Finset.filter_ssubset.mpr
      ⟨⟨st.cur, hc⟩, Finset.mem_univ _, fun h => Nat.zero_ne_one (hcur0.symm.trans h)⟩)).trans_eq
      (Finset.card_fin e.len))

private theorem openPathInv_copyAndStep_none {w : ℕ} {e : ValPermEnv}
    {oldCode oldOff newOff : Fin e.len → ℕ}
    {nextFn prevFn : Fin e.len → Option (Fin e.len)} {origVal : Fin e.len → ℕ}
    {k cur₀ : ℕ} {m₀ m₁ : ℕ → ℕ} (x : Fin e.len)
    (hk : k < e.len)
    (hg : ValPermGraph e oldCode oldOff newOff nextFn prevFn)
    (hmem₁ : ValPermMemInv w e newOff nextFn origVal m₁)
    (hcp_dm : ∀ j : Fin e.len, readDone e m₁ j.val = if j = x then 1 else readDone e m₀ j.val)
    (htails : ∀ j : Fin e.len, j.val < k → nextFn j = none → readDone e m₀ j.val = 1)
    (hdone_r₁ : ∀ j : Fin e.len, readDone e m₁ j.val = 1 → ReachesSink nextFn j)
    (hdk1' : readDone e m₁ k = 1)
    (hx_out : ∀ z : Fin e.len, nextFn x = some z → readDone e m₀ z.val = 1)
    (hedges_other : ∀ i j : Fin e.len, nextFn i = some j → i ≠ x →
      (readDone e m₀ i.val = 1 ↔ readDone e m₀ j.val = 1))
    (hpf : prevFn x = none) :
    OpenPathInv w e newOff nextFn origVal ⟨0, k + 1, cur₀⟩ m₁ := by
  refine ⟨Or.inl rfl, hk, hmem₁, fun j hj hnj => ?_, hdone_r₁, fun _ i j hij => ?_,
    fun h => absurd h Nat.zero_ne_one⟩
  · by_cases hjk : j.val = k
    · exact hjk ▸ hdk1'
    · rw [hcp_dm j]
      split_ifs
      · rfl
      · exact htails j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hjk) hnj
  · have hjx : j ≠ x := fun h => by
      cases hpf.symm.trans ((hg.graph.next_iff_prev i x).mp (h ▸ hij))
    rw [hcp_dm i, hcp_dm j, ite_eq_right hjx]
    by_cases hix : i = x
    · subst hix
      exact ⟨fun _ => hx_out j hij, fun _ => ite_eq_left rfl⟩
    · rw [ite_eq_right hix]
      exact hedges_other i j hij hix

private theorem openPathInv_copyAndStep_some {w : ℕ} {e : ValPermEnv}
    {oldCode oldOff newOff : Fin e.len → ℕ}
    {nextFn prevFn : Fin e.len → Option (Fin e.len)} {origVal : Fin e.len → ℕ}
    {k : ℕ} {m₀ m₁ : ℕ → ℕ} (x p : Fin e.len)
    (hk : k < e.len)
    (hg : ValPermGraph e oldCode oldOff newOff nextFn prevFn)
    (hmem₀ : ValPermMemInv w e newOff nextFn origVal m₀)
    (hmem₁ : ValPermMemInv w e newOff nextFn origVal m₁)
    (hcp_dm : ∀ j : Fin e.len, readDone e m₁ j.val = if j = x then 1 else readDone e m₀ j.val)
    (htails : ∀ j : Fin e.len, j.val < k → nextFn j = none → readDone e m₀ j.val = 1)
    (hdone_r₁ : ∀ j : Fin e.len, readDone e m₁ j.val = 1 → ReachesSink nextFn j)
    (hx0 : readDone e m₀ x.val = 0)
    (hdk1' : readDone e m₁ k = 1)
    (hx_out : ∀ z : Fin e.len, nextFn x = some z → readDone e m₀ z.val = 1)
    (hedges_other : ∀ i j : Fin e.len, nextFn i = some j → i ≠ x →
      (readDone e m₀ i.val = 1 ↔ readDone e m₀ j.val = 1))
    (hpf : prevFn x = some p) :
    OpenPathInv w e newOff nextFn origVal ⟨1, k, p.val⟩ m₁ := by
  have hpx_edge : nextFn p = some x := (hg.graph.next_iff_prev p x).mpr hpf
  have hpx_ne : p ≠ x := fun heq =>
    absurd ((hx_out x (heq ▸ hpx_edge)).symm.trans hx0) Nat.one_ne_zero
  have hp0_s : readDone e m₀ p.val = 0 := (hmem₀.done_bit p).resolve_right fun h1 =>
    absurd (((hedges_other p x hpx_edge hpx_ne).mp h1).symm.trans hx0) Nat.one_ne_zero
  refine ⟨Or.inr rfl, hk.le, hmem₁, fun j hj hnj => ?_, hdone_r₁, fun h => absurd h Nat.one_ne_zero,
    fun _ => ⟨hk, p.isLt, hdk1', (hcp_dm p).trans ((ite_eq_right hpx_ne).trans hp0_s),
      ⟨x, hpx_edge, (hcp_dm x).trans (ite_eq_left rfl)⟩, fun i j hij => ?_⟩⟩
  · rw [hcp_dm j]
    split_ifs
    · rfl
    · exact htails j hj hnj
  · rw [hcp_dm i, hcp_dm j]
    by_cases hjx : j = x
    · subst hjx
      have hip := hg.graph.next_inj hij hpx_edge
      subst hip
      rw [ite_eq_right hpx_ne, ite_eq_left rfl]
      exact ⟨fun h => absurd (hp0_s.symm.trans h) Nat.zero_ne_one, fun h => absurd rfl h.2⟩
    · rw [ite_eq_right hjx]
      have hip : i ≠ p := fun h => hjx (Option.some.inj ((h ▸ hij).symm.trans hpx_edge))
      by_cases hix : i = x
      · subst hix
        exact ⟨fun _ => ⟨hx_out j hij, hip⟩, fun _ => ite_eq_left rfl⟩
      · rw [ite_eq_right hix]
        have h := hedges_other i j hij hix
        exact ⟨fun h1 => ⟨h.mp h1, hip⟩, fun h1 => h.mpr h1.1⟩

private abbrev OpenPathStepPost (w : ℕ) (e : ValPermEnv) (newOff : Fin e.len → ℕ)
    (nextFn : Fin e.len → Option (Fin e.len)) (origVal : Fin e.len → ℕ)
    (st : OpenPathState) (s : Memory.State) (st' : OpenPathState) (s' : Memory.State) : Prop :=
  s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
  OpenPathInv w e newOff nextFn origVal st' s'.mem ∧
  (st.mode = 0 ∧ st.k = e.len → st' = st ∧ s' = s) ∧
  (¬(st.mode = 0 ∧ st.k = e.len) →
    openPathPot e st s.mem + 1 ≤ openPathPot e st' s'.mem) ∧
  (∀ off width, valPermFramePred e newOff off width →
    readBitsAt e.streamBase off width w s'.mem =
      readBitsAt e.streamBase off width w s.mem)

private theorem readPtr_framedTriple {w totalBits : ℕ} {e : ValPermEnv}
    {bitOff idx : ℕ} {s : Memory.State} (hl : ValPermLayout w totalBits e s) (hlt : idx < e.len)
    (hle : bitOff + e.len * e.ptrBits ≤ totalBits) :
    Memory.FramedTriple w s
      (readBitsAtGenProg ⟨e.streamBase, bitOff + idx * e.ptrBits, e.ptrBits, e.w⟩) 2 ∅
      fun r t =>
        r = readBitsAt e.streamBase (bitOff + idx * e.ptrBits) e.ptrBits e.w s.mem ∧ t = s := by
  have hdl := hl.decLayout
  have hew := hdl.pool_valid.hw
  obtain ⟨hw, _⟩ := slotDecodeLayout_w_bounds hdl
  have hpos : bitOff + idx * e.ptrBits < totalBits :=
    lt_of_lt_of_le (Nat.add_lt_add_left hl.ptrBits_pos _)
      ((slice_elem_bounds (base := bitOff) (width := e.ptrBits) hlt).2.trans hle)
  have hr := readBitsAtGenProg_framedTriple (s := s)
    (a := ⟨e.streamBase, bitOff + idx * e.ptrBits, e.ptrBits, e.w⟩)
    hew hw hpos hdl.streamEnd_le_frontier
  dsimp only at hr
  simpa only [hew, ValPermEnv.w] using hr

private theorem openPathCopyAndStep_ft {w totalBits mode k cur₀ : ℕ} {e : ValPermEnv}
    {oldCode newCode oldOff newOff : Fin e.len → ℕ}
    {nextFn prevFn : Fin e.len → Option (Fin e.len)} {origVal : Fin e.len → ℕ}
    {s : Memory.State} (x : Fin e.len) (hk : k < e.len)
    (hwf : Memory.WellFormed w s) (hl : ValPermLayout w totalBits e s)
    (hg : ValPermGraph e oldCode oldOff newOff nextFn prevFn)
    (hmeta : ValPermMetaLoaded w totalBits e oldCode newCode oldOff newOff nextFn prevFn s.mem)
    (hmem : ValPermMemInv w e newOff nextFn origVal s.mem)
    (htails : ∀ j : Fin e.len, j.val < k → nextFn j = none → readDone e s.mem j.val = 1)
    (hdone_r : ∀ j : Fin e.len, readDone e s.mem j.val = 1 → ReachesSink nextFn j)
    (hx_r : ReachesSink nextFn x)
    (hx0 : readDone e s.mem x.val = 0)
    (hold_x : readOldSlotVal e s.mem x.val = origVal x)
    (hk_done : x.val = k ∨ readDone e s.mem k = 1)
    (hx_out : ∀ z : Fin e.len, nextFn x = some z → readDone e s.mem z.val = 1)
    (hedges_other : ∀ i j : Fin e.len, nextFn i = some j → i ≠ x →
      (readDone e s.mem i.val = 1 ↔ readDone e s.mem j.val = 1)) :
    let sub : Memory.Prog OpenPathState := do
      copySlotDoneProg (e, x.val)
      let prvEnc ← readBitsAtGenProg
        ⟨e.streamBase, e.prevBitOff + x.val * e.ptrBits, e.ptrBits, e.w⟩
      if prvEnc = 0 then pure ⟨0, k + 1, cur₀⟩ else pure ⟨1, k, prvEnc - 1⟩
    let S := Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)
    Memory.FramedTriple w s sub 120 S
      (OpenPathStepPost w e newOff nextFn origVal ⟨mode, k, cur₀⟩ s) := by
  have hew := hl.decLayout.pool_valid.hw
  have hcp := copySlotDone_spec x hwf hl hg hmeta hold_x hmem
  refine Memory.FramedTriple.mono
    (Memory.FramedTriple.call (c₂ := 2) hcp (Set.Subset.refl _) fun _ s₁ hcp_p _ => ?_)
    (by decide : 118 + 2 ≤ 120) fun _ _ h => h
  rcases hcp_p with ⟨hfr₁, hwf₁, hcp_dm, hmem₁, hframe₁⟩
  have hpr_eq := (valPermMetaLoaded_congr hl hmeta hframe₁ hg).prev_eq x
  have hpr := readPtr_framedTriple (valPermLayout_frontier_congr hl hfr₁.ge) x.isLt hl.prev_le
  have hcard := Cslib.ForMathlib.Finset.card_filter_insert_of_off Finset.univ (Finset.mem_univ x)
    (p := fun j : Fin e.len => readDone e s.mem j.val = 1)
    (q := fun j : Fin e.len => readDone e s₁.mem j.val = 1)
    (hx0 ▸ Nat.zero_ne_one) (by rw [hcp_dm x, ite_eq_left rfl])
    fun i _ hi => by rw [hcp_dm i, ite_eq_right hi]
  have hdk1' : readDone e s₁.mem k = 1 := by
    rw [hcp_dm ⟨k, hk⟩]
    split_ifs with hkx
    · rfl
    · exact hk_done.resolve_left fun h => hkx (Fin.ext h.symm)
  have hdone_r₁ : ∀ j : Fin e.len, readDone e s₁.mem j.val = 1 → ReachesSink nextFn j := fun j hj =>
    if hjx : j = x then hjx ▸ hx_r
    else hdone_r j (by rwa [hcp_dm j, ite_eq_right hjx] at hj)
  have hpot_inc : ∀ m k' c, k ≤ k' → openPathPot e ⟨mode, k, cur₀⟩ s.mem + 1 ≤
      openPathPot e ⟨m, k', c⟩ s₁.mem := fun m k' c hk' => by
    dsimp only [openPathPot]
    rw [hcard]
    omega
  have hstay : ∀ {st' : OpenPathState} {s' : Memory.State},
      (⟨mode, k, cur₀⟩ : OpenPathState).mode = 0 ∧ k = e.len → st' = ⟨mode, k, cur₀⟩ ∧ s' = s :=
    fun h => absurd h.2 hk.ne
  cases hpf : prevFn x with
  | none =>
    rw [hpf, readPrev, finSuccEquiv_symm_none, Fin.val_zero] at hpr_eq
    have hinv' := openPathInv_copyAndStep_none (cur₀ := cur₀) x hk hg hmem₁ hcp_dm htails hdone_r₁
      hdk1' hx_out hedges_other hpf
    have hpot' : ¬((⟨mode, k, cur₀⟩ : OpenPathState).mode = 0 ∧ k = e.len) → _ :=
      fun _ => hpot_inc 0 (k + 1) cur₀ (Nat.le_succ k)
    framed_triple [ite_eq_left hpr_eq]
  | some p =>
    rw [hpf, readPrev, finSuccEquiv_symm_some, Fin.val_succ] at hpr_eq
    have hinv' := openPathInv_copyAndStep_some x p hk hg hmem hmem₁ hcp_dm htails hdone_r₁ hx0
      hdk1' hx_out hedges_other hpf
    have hpot' : ¬((⟨mode, k, cur₀⟩ : OpenPathState).mode = 0 ∧ k = e.len) → _ :=
      fun _ => hpot_inc 1 k p.val le_rfl
    framed_triple [ite_eq_right (fun h => Nat.succ_ne_zero p.val (hpr_eq.symm.trans h)), hpr_eq]

private theorem openPathInv_mode0_skip {w : ℕ} {e : ValPermEnv}
    {newOff : Fin e.len → ℕ} {nextFn : Fin e.len → Option (Fin e.len)}
    {origVal : Fin e.len → ℕ} {k cur : ℕ} {mem : ℕ → ℕ}
    (hk : k < e.len)
    (hinv : OpenPathInv w e newOff nextFn origVal ⟨0, k, cur⟩ mem)
    (htk : nextFn ⟨k, hk⟩ = none → readDone e mem k = 1) :
    OpenPathInv w e newOff nextFn origVal ⟨0, k + 1, cur⟩ mem :=
  ⟨Or.inl rfl, hk, hinv.mem_inv, fun j hj hnj => by
    by_cases hjk : j.val = k
    · exact hjk ▸ htk ((show j = ⟨k, hk⟩ from Fin.ext hjk) ▸ hnj)
    · exact hinv.tails_done_lt j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hjk) hnj,
   hinv.done_reaches, hinv.mode0_edges, fun h => absurd h Nat.zero_ne_one⟩

private theorem openPathStep_mode0_ft {w totalBits : ℕ} {e : ValPermEnv}
    {oldCode newCode oldOff newOff : Fin e.len → ℕ}
    {nextFn prevFn : Fin e.len → Option (Fin e.len)} {origVal : Fin e.len → ℕ}
    {st : OpenPathState} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hl : ValPermLayout w totalBits e s)
    (hg : ValPermGraph e oldCode oldOff newOff nextFn prevFn)
    (hmeta : ValPermMetaLoaded w totalBits e oldCode newCode oldOff newOff nextFn prevFn s.mem)
    (hinv : OpenPathInv w e newOff nextFn origVal st s.mem) (hm : st.mode = 0) :
    let S := Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)
    OpenPathStepPre w (e, st) s ∧
    Memory.FramedTriple w s (openPathStepProg (e, st)) 124 S
      (OpenPathStepPost w e newOff nextFn origVal st s) := by
  rcases st with ⟨_, k, cur⟩
  cases hm
  have hdl := hl.decLayout
  have hew : e.w = w := hdl.pool_valid.hw
  obtain ⟨hw, _, _, htb_pos⟩ := slotDecodeLayout_w_bounds hdl
  refine ⟨⟨totalBits, hl, slotsBounded_of_meta hmeta, fun _ => hinv.k_le,
    fun h => absurd rfl h⟩, ?_⟩
  dsimp only [openPathStepProg]
  rw [ite_eq_left (rfl : (0 : ℕ) = 0)]
  by_cases hk : k < e.len
  · rw [ite_eq_left hk]
    have hr_dn := readBitsAtGenProg_framedTriple (s := s)
      (a := ⟨e.streamBase, e.doneBitOff + k, 1, e.w⟩) hew hw
      (lt_of_lt_of_le (Nat.add_lt_add_left hk _) hl.done_le) hdl.streamEnd_le_frontier
    dsimp only at hr_dn
    rcases hinv.mem_inv.done_bit ⟨k, hk⟩ with hd0 | hd1
    · have hd_ne : readBitsAt e.streamBase (e.doneBitOff + k) 1 w s.mem ≠ 1 := by
        rw [← hew]
        exact fun h => Nat.zero_ne_one (hd0.symm.trans h)
      have hr_nx := readPtr_framedTriple hl hk hl.next_le
      have hnx_eq := hmeta.next_eq ⟨k, hk⟩
      cases hnf : nextFn ⟨k, hk⟩ with
      | none =>
        rw [hnf, readNext, finSuccEquiv_symm_none, Fin.val_zero] at hnx_eq
        have hold_k := hinv.mem_inv.old_ok ⟨k, hk⟩ fun i hi =>
          (hinv.mem_inv.done_bit i).resolve_right fun h1 =>
            absurd (((hinv.mode0_edges rfl i ⟨k, hk⟩ hi).mp h1).symm.trans hd0) Nat.one_ne_zero
        have hsub := openPathCopyAndStep_ft (mode := 0) (cur₀ := cur) ⟨k, hk⟩ hk
          hwf hl hg hmeta hinv.mem_inv hinv.tails_done_lt hinv.done_reaches (ReachesSink.tail hnf)
          hd0 hold_k (Or.inl rfl) (fun z hz => by cases hnf.symm.trans hz)
          fun i j hij _ => hinv.mode0_edges rfl i j hij
        framed_triple [ite_eq_right hd_ne, ite_eq_left hnx_eq]
      | some nxt =>
        rw [hnf, readNext, finSuccEquiv_symm_some, Fin.val_succ] at hnx_eq
        framed_triple [ite_eq_right hd_ne,
          ite_eq_right fun h => Nat.succ_ne_zero nxt.val (hnx_eq.symm.trans h)]
        exact ⟨rfl, hwf, openPathInv_mode0_skip hk hinv (fun h => by cases hnf.symm.trans h),
          fun h => absurd h.2 hk.ne, fun _ => (Nat.add_right_comm _ _ 1).le, fun _ _ _ => rfl⟩
    · have hd1' : readBitsAt e.streamBase (e.doneBitOff + k) 1 w s.mem = 1 := hew ▸ hd1
      framed_triple [ite_eq_left hd1']
      exact ⟨rfl, hwf, openPathInv_mode0_skip hk hinv fun _ => hd1,
        fun h => absurd h.2 hk.ne, fun _ => (Nat.add_right_comm _ _ 1).le, fun _ _ _ => rfl⟩
  · rw [ite_eq_right hk]
    have hr_dum := readBitsAtGenProg_framedTriple (s := s)
      (a := ⟨e.streamBase, 0, 1, e.w⟩) hew hw htb_pos hdl.streamEnd_le_frontier
    dsimp only at hr_dum
    framed_triple
    exact ⟨rfl, hwf, hinv, fun _ => ⟨rfl, rfl⟩,
      fun hne => absurd ⟨rfl, le_antisymm hinv.k_le (Nat.not_lt.mp hk)⟩ hne, fun _ _ _ => rfl⟩

private theorem openPathStep_mode1_ft {w totalBits : ℕ} {e : ValPermEnv}
    {oldCode newCode oldOff newOff : Fin e.len → ℕ}
    {nextFn prevFn : Fin e.len → Option (Fin e.len)} {origVal : Fin e.len → ℕ}
    {st : OpenPathState} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hl : ValPermLayout w totalBits e s)
    (hg : ValPermGraph e oldCode oldOff newOff nextFn prevFn)
    (hmeta : ValPermMetaLoaded w totalBits e oldCode newCode oldOff newOff nextFn prevFn s.mem)
    (hinv : OpenPathInv w e newOff nextFn origVal st s.mem) (hm : st.mode = 1) :
    let S := Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)
    OpenPathStepPre w (e, st) s ∧
    Memory.FramedTriple w s (openPathStepProg (e, st)) 124 S
      (OpenPathStepPost w e newOff nextFn origVal st s) := by
  rcases st with ⟨_, k, cur⟩
  cases hm
  obtain ⟨hk, hc, hdk1, hdc0, ⟨z, hnz, hdz1⟩, hedges⟩ := hinv.mode1_state rfl
  have hold_c : readOldSlotVal e s.mem cur = origVal ⟨cur, hc⟩ :=
    hinv.mem_inv.old_ok ⟨cur, hc⟩ fun i hi => (hinv.mem_inv.done_bit i).resolve_right fun h1 =>
      absurd (((hedges i ⟨cur, hc⟩ hi).mp h1).1.symm.trans hdc0) Nat.one_ne_zero
  have hsub := openPathCopyAndStep_ft (mode := 1) (cur₀ := cur) ⟨cur, hc⟩ hk
    hwf hl hg hmeta hinv.mem_inv hinv.tails_done_lt hinv.done_reaches
    (ReachesSink.step hnz (hinv.done_reaches z hdz1)) hdc0 hold_c (Or.inr hdk1)
    (fun u hu => Option.some.inj (hnz.symm.trans hu) ▸ hdz1)
    (fun i j hij hix => ⟨fun h1 => ((hedges i j hij).mp h1).1,
      fun h1 => (hedges i j hij).mpr ⟨h1, hix⟩⟩)
  refine ⟨⟨totalBits, hl, slotsBounded_of_meta hmeta,
      fun h => absurd h Nat.one_ne_zero, fun _ => ⟨hk, hc⟩⟩, ?_⟩
  dsimp only [openPathStepProg]
  rw [ite_eq_right Nat.one_ne_zero]
  exact hsub.mono (by decide : 120 ≤ 124) fun _ _ h => h

/-- Postcondition bundle for `openPathLoop_spec`. -/
structure OpenPathLoopPost (w : ℕ) (e : ValPermEnv) (newOff : Fin e.len → ℕ)
    (nextFn : Fin e.len → Option (Fin e.len)) (origVal : Fin e.len → ℕ)
    (s₁ s₂ : Memory.State) : Prop where
  /-- Preserves `s₁.frontier`. -/
  frontier_eq : s₂.frontier = s₁.frontier
  /-- Preserves `Memory.WellFormed`. -/
  wf : Memory.WellFormed w s₂
  /-- Preserves `ValPermMemInv` across Pass 1. -/
  mem_inv : ValPermMemInv w e newOff nextFn origVal s₂.mem
  /-- Marks every open-path tail (`nextFn j = none`) done (`done[j] = 1`). -/
  tails_done : ∀ j : Fin e.len, nextFn j = none → readDone e s₂.mem j.val = 1
  /-- Synchronizes `done` along every forward conflict edge (`nextFn i = some j`). -/
  edges_iff : ∀ i j : Fin e.len, nextFn i = some j →
    (readDone e s₂.mem i.val = 1 ↔ readDone e s₂.mem j.val = 1)
  /-- Only items reaching a sink (`ReachesSink nextFn i`) are marked done, so every conflict-cycle
  item remains strictly undone (`done = 0`) with its original value intact via `mem_inv.old_ok`. -/
  done_reaches : ∀ i : Fin e.len, readDone e s₂.mem i.val = 1 → ReachesSink nextFn i
  /-- Preserves every bitstream slice satisfying `valPermFramePred e newOff`. -/
  frame : ∀ off width, valPermFramePred e newOff off width →
    readBitsAt e.streamBase off width w s₂.mem =
      readBitsAt e.streamBase off width w s₁.mem

private abbrev OpenPathLoopInv (w : ℕ) (e : ValPermEnv) (newOff : Fin e.len → ℕ)
    (nextFn : Fin e.len → Option (Fin e.len)) (origVal : Fin e.len → ℕ)
    (s₁ : Memory.State) (iter : ℕ) (st : OpenPathState) (t : Memory.State) : Prop :=
  t.frontier = s₁.frontier ∧ Memory.WellFormed w t ∧
  OpenPathInv w e newOff nextFn origVal st t.mem ∧
  ((st.mode = 0 ∧ st.k = e.len) ∨ iter ≤ openPathPot e st t.mem) ∧
  (∀ off width, valPermFramePred e newOff off width →
    readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s₁.mem)

/-- Full Pass 1 specification for `openPathLoopProg ((e, ⟨0, 0, 0⟩), 2 * e.len)` assuming
`done[0 .. e.len - 1]` starts at `0`: marks done precisely the items satisfying `ReachesSink nextFn`
(placing their `origVal j` at `newOff j`), leaves every conflict-cycle item strictly undone
(`done = 0`) with its original value intact (`ValPermMemInv`), and preserves every bitstream slice
disjoint from `done` and `newOff` in `cost ≤ 248 * e.len`. -/
theorem openPathLoop_spec {w totalBits : ℕ} {e : ValPermEnv}
    {oldCode newCode oldOff newOff : Fin e.len → ℕ}
    {nextFn prevFn : Fin e.len → Option (Fin e.len)} {origVal : Fin e.len → ℕ}
    {s₁ : Memory.State} (hwf₁ : Memory.WellFormed w s₁) (hl : ValPermLayout w totalBits e s₁)
    (hg : ValPermGraph e oldCode oldOff newOff nextFn prevFn)
    (hmeta₁ : ValPermMetaLoaded w totalBits e oldCode newCode oldOff newOff nextFn prevFn s₁.mem)
    (hdone₀ : ∀ j : Fin e.len, readDone e s₁.mem j.val = 0)
    (hold₀ : ∀ j : Fin e.len, readOldSlotVal e s₁.mem j.val = origVal j) :
    let prog := openPathLoopProg ((e, ⟨0, 0, 0⟩), 2 * e.len)
    let S := Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)
    iterationSafe openPathStepProg OpenPathStepPre w e (2 * e.len) ⟨0, 0, 0⟩ s₁ ∧
    Memory.FramedTriple w s₁ prog (248 * e.len) S fun _ s₂ =>
      OpenPathLoopPost w e newOff nextFn origVal s₁ s₂ := by
  have hinv₀ : OpenPathInv w e newOff nextFn origVal ⟨0, 0, 0⟩ s₁.mem :=
    ⟨Or.inl rfl, Nat.zero_le _, ⟨fun j => Or.inl (hdone₀ j),
      fun j hj => absurd hj (hdone₀ j ▸ Nat.zero_ne_one), fun j _ => hold₀ j⟩,
      fun _ hj => (Nat.not_lt_zero _ hj).elim, fun j hj => absurd hj (hdone₀ j ▸ Nat.zero_ne_one),
      fun _ i j _ => by rw [hdone₀ i, hdone₀ j], fun h => absurd h Nat.zero_ne_one⟩
  unfold openPathLoopProg
  refine And.imp_right (fun h => h.mono (by omega) fun _ _ h' => h')
    (Memory.FramedTriple.iterate (OpenPathLoopInv w e newOff nextFn origVal s₁)
      ⟨rfl, hwf₁, hinv₀, Or.inr (Nat.zero_le _), fun _ _ _ => rfl⟩
      (fun iter _ st t ⟨ht_fr, ht_wf, ht_inv, ht_pot, ht_frame⟩ _ => by
        obtain ⟨hpre, hstep⟩ := ht_inv.mode_valid.elim
          (openPathStep_mode0_ft ht_wf (valPermLayout_frontier_congr hl ht_fr.ge) hg
            (valPermMetaLoaded_congr hl hmeta₁ ht_frame hg) ht_inv)
          (openPathStep_mode1_ft ht_wf (valPermLayout_frontier_congr hl ht_fr.ge) hg
            (valPermMetaLoaded_congr hl hmeta₁ ht_frame hg) ht_inv)
        refine ⟨hpre, hstep.mono le_rfl fun st' t' ⟨hfr', hwf', hinv', hstay, hinc, hfm'⟩ =>
          ⟨hfr'.trans ht_fr, hwf', hinv',
            if hact : st.mode = 0 ∧ st.k = e.len then Or.inl ((hstay hact).1.symm ▸ hact)
            else Or.inr (le_trans (Nat.succ_le_succ (ht_pot.resolve_left hact)) (hinc hact)),
            fun off wd hf => (hfm' off wd hf).trans (ht_frame off wd hf)⟩⟩)
      fun st t ⟨hfr, hwf, hinv, hpot, hfm⟩ _ => by
        have hdone := hpot.elim id fun hinc => Classical.byContradiction fun hact =>
          Nat.not_lt_of_ge hinc (openPathPot_lt_of_active hinv hact)
        exact ⟨hfr, hwf, hinv.mem_inv, fun j => hinv.tails_done_lt j (hdone.2.symm ▸ j.isLt),
          hinv.mode0_edges hdone.1, hinv.done_reaches, hfm⟩)

/-! ## Section 5: Unconditional Non-Vacuity & Execution Witnesses -/

private example :
    let pool : RootPoolEnv := ⟨16, 0, 0, 42, 1, 1, 2, 1, 2, 2⟩
    let dec : SlotDecodeCfg := ⟨2, 2, 0, 1, 2, 1, 46, 2, 190, 2, 238, 238, 2, 3, pool⟩
    let e : ValPermEnv := ⟨2, 2, 6, 6, 206, 218, 2, 230, 234, 270, 3, dec⟩
    let s₀ : Memory.State := ⟨fun a =>
      if a = 13 then 37440 else if a = 14 then 4261
      else if a = 16 then 1 else if a = 17 then 13 else 0, 21⟩
    let s' := (Memory.spec 0).clientState s₀ (openPathLoopProg ((e, ⟨0, 0, 0⟩), 2 * e.len))
    ValPermLayout 16 300 e s₀ ∧
    iterationSafe openPathStepProg OpenPathStepPre 16 e (2 * e.len) ⟨0, 0, 0⟩ s₀ ∧
    readBitsAt 0 256 2 16 s'.mem = 3 ∧
    readBitsAt 0 259 2 16 s'.mem = 1 ∧
    readDone e s'.mem 0 = 1 ∧ readDone e s'.mem 1 = 1 ∧
    readBitsAt 0 272 4 16 s'.mem = 13 := by
  intro pool dec e s₀ s'
  have hwf : Memory.WellFormed 16 s₀ := ⟨by decide, fun a => by
    dsimp only [s₀]
    split_ifs <;> decide⟩
  have hl : ValPermLayout 16 300 e s₀ := by
    refine ⟨⟨⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
  let oldCode : Fin 2 → ℕ := ![0, packSlotCode 2 2 1 0]
  let newCode : Fin 2 → ℕ := ![packSlotCode 2 2 1 0, packSlotCode 2 2 1 1]
  let oldOff : Fin 2 → ℕ := ![0, 256]
  let newOff : Fin 2 → ℕ := ![256, 259]
  let nextFn : Fin 2 → Option (Fin 2) := ![some 1, none]
  let prevFn : Fin 2 → Option (Fin 2) := ![none, some 0]
  let origVal : Fin 2 → ℕ := ![3, 1]
  have hleaf_ok : ∀ s : Fin 2, ValidActiveSlotCode 16 300 dec s₀.mem (packSlotCode 2 2 1 s) :=
    fun s => by fin_cases s <;> exact ⟨by decide, fun h1 => absurd h1 (by decide),
      fun _ hlt => absurd hlt (by decide), fun _ _ => ⟨by decide, by decide⟩,
      fun _ hgt => absurd hgt (by decide)⟩
  let hcut : ∀ off width, 238 ≤ off → ValPermMetaDisj e off width := fun off width h =>
    valPermMetaDisj_of_ge_cut h (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hg : ValPermGraph e oldCode oldOff newOff nextFn prevFn :=
    ⟨hcut _ _ (by decide), fun i _ => by fin_cases i <;> decide,
      fun i => by fin_cases i <;> decide,
      Fin.forall_fin_two.mpr ⟨hcut _ _ (by decide), hcut _ _ (by decide)⟩,
      fun i j hne => by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne | decide,
      ⟨fun i j => by fin_cases i <;> fin_cases j <;> decide⟩,
      fun i j h1 h2 => by
        fin_cases i <;> fin_cases j <;> first | exact absurd (by decide) h1 | exact absurd rfl h2 |
          decide⟩
  have hmeta : ValPermMetaLoaded 16 300 e oldCode newCode oldOff newOff nextFn prevFn s₀.mem :=
    ⟨Fin.forall_fin_two.mpr ⟨by decide, by decide⟩, Fin.forall_fin_two.mpr ⟨by decide, by decide⟩,
      Fin.forall_fin_two.mpr ⟨by decide, by decide⟩, Fin.forall_fin_two.mpr ⟨by decide, by decide⟩,
      Fin.forall_fin_two.mpr ⟨fun h => absurd (by decide) h, fun _ => ⟨hleaf_ok 0, by decide⟩⟩,
      Fin.forall_fin_two.mpr ⟨⟨hleaf_ok 0, by decide⟩, ⟨hleaf_ok 1, by decide⟩⟩⟩
  obtain ⟨hsafe, hft⟩ := openPathLoop_spec (origVal := origVal) hwf hl hg hmeta
    (Fin.forall_fin_two.mpr ⟨by decide, by decide⟩)
    (Fin.forall_fin_two.mpr ⟨by decide, by decide⟩)
  obtain ⟨_, t, -, ht, -, -, hpost⟩ := hft.exists_eq
  have hd1 : readDone e t.mem 1 = 1 := hpost.tails_done 1 rfl
  have hd0 : readDone e t.mem 0 = 1 := (hpost.edges_iff 0 1 rfl).mpr hd1
  have hfm : readBitsAt 0 272 4 16 t.mem = 13 :=
    (hpost.frame 272 4 ⟨Or.inr (by decide), fun i => by fin_cases i <;> decide⟩).trans (by decide)
  have h0 : readBitsAt 0 256 2 16 t.mem = 3 := hpost.mem_inv.new_ok 0 hd0
  have h1 : readBitsAt 0 259 2 16 t.mem = 1 := hpost.mem_inv.new_ok 1 hd1
  rw [show s' = t from ht]
  exact ⟨hl, hsafe, h0, h1, hd0, hd1, hfm⟩

private example :
    let pool : RootPoolEnv := ⟨16, 0, 0, 42, 1, 1, 2, 1, 2, 2⟩
    let dec : SlotDecodeCfg := ⟨2, 2, 0, 1, 2, 1, 46, 2, 190, 2, 238, 238, 2, 3, pool⟩
    let e : ValPermEnv := ⟨1, 2, 6, 6, 206, 218, 2, 230, 234, 270, 3, dec⟩
    let s₀ : Memory.State := ⟨fun a =>
      if a = 13 then 36873 else if a = 14 then 1088 else if a = 16 then 1 else 0, 21⟩
    let s' := (Memory.spec 0).clientState s₀ (openPathLoopProg ((e, ⟨0, 0, 0⟩), 2 * e.len))
    ValPermLayout 16 300 e s₀ ∧
    iterationSafe openPathStepProg OpenPathStepPre 16 e (2 * e.len) ⟨0, 0, 0⟩ s₀ ∧
    readDone e s'.mem 0 = 0 ∧
    readOldSlotVal e s'.mem 0 = 1 := by
  intro pool dec e s₀ s'
  have hwf : Memory.WellFormed 16 s₀ := ⟨by decide, fun a => by
    dsimp only [s₀]
    split_ifs <;> decide⟩
  have hl : ValPermLayout 16 300 e s₀ := by
    refine ⟨⟨⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
  let code0 : Fin 1 → ℕ := ![packSlotCode 2 2 1 0]
  let off0 : Fin 1 → ℕ := ![256]
  let loopFn : Fin 1 → Option (Fin 1) := ![some 0]
  have hleaf : ValidActiveSlotCode 16 300 dec s₀.mem (packSlotCode 2 2 1 0) :=
    ⟨by decide, fun h1 => absurd h1 (by decide), fun _ hlt => absurd hlt (by decide),
      fun _ _ => ⟨by decide, by decide⟩, fun _ hgt => absurd hgt (by decide)⟩
  let hcut : ∀ off width, 238 ≤ off → ValPermMetaDisj e off width := fun off width h =>
    valPermMetaDisj_of_ge_cut h (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hg : ValPermGraph e code0 off0 off0 loopFn loopFn :=
    ⟨hcut _ _ (by decide), Fin.forall_fin_one.mpr fun _ => by decide,
      Fin.forall_fin_one.mpr (by decide), Fin.forall_fin_one.mpr (hcut _ _ (by decide)),
      fun i j hne => absurd (Subsingleton.elim i j) hne,
      ⟨Fin.forall_fin_one.mpr (Fin.forall_fin_one.mpr Iff.rfl)⟩,
      Fin.forall_fin_one.mpr (Fin.forall_fin_one.mpr fun _ hne => absurd rfl hne)⟩
  have hmeta : ValPermMetaLoaded 16 300 e code0 code0 off0 off0 loopFn loopFn s₀.mem :=
    ⟨Fin.forall_fin_one.mpr (by decide), Fin.forall_fin_one.mpr (by decide),
      Fin.forall_fin_one.mpr (by decide), Fin.forall_fin_one.mpr (by decide),
      Fin.forall_fin_one.mpr fun _ => ⟨hleaf, by decide⟩,
      Fin.forall_fin_one.mpr ⟨hleaf, by decide⟩⟩
  obtain ⟨hsafe, hft⟩ := openPathLoop_spec (origVal := ![1]) hwf hl hg hmeta
    (Fin.forall_fin_one.mpr (by decide)) (Fin.forall_fin_one.mpr (by decide))
  obtain ⟨_, t, -, ht, -, -, hpost⟩ := hft.exists_eq
  have hnot_sink : ∀ x, ¬ ReachesSink loopFn x := fun x hr => by
    induction hr with
    | tail h => exact absurd ((congrArg loopFn (Fin.eq_zero _)).symm.trans h) (by decide)
    | step _ _ ih => exact ih
  have hd0 : readDone e t.mem 0 = 0 :=
    (hpost.mem_inv.done_bit 0).resolve_right fun h1 => hnot_sink 0 (hpost.done_reaches 0 h1)
  have hold : readOldSlotVal e t.mem 0 = 1 :=
    hpost.mem_inv.old_ok 0 (Fin.forall_fin_one.mpr fun _ => hd0)
  rw [show s' = t from ht]
  exact ⟨hl, hsafe, hd0, hold⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm

end
