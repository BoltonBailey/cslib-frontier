/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
import CslibFrontier.Computability.WordRAM.Realization.ForRange
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.ValidProg.Cost
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.FinCases

/-!
# Bit-Packed Item Buffer and In-Place Cycle Permutation

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024],
[arXiv:2310.20536v1, Section 5.5](https://arxiv.org/html/2310.20536v1#S5)).
Provides original formalization infrastructure over `Bitstream` and `Memory.FramedTriple`: the
packed 6-field item record buffer (`ItemTuple`, `ItemBufEnv`, `readItemTupleGenProg`,
`writeItemTupleGenProg`) and the linear-time in-place cycle-following permutation
(`CyclePermEnv`, `cyclePermItemsGenProg`):

1. **Packed item-record buffer (`ItemTuple`, `ItemBufEnv`)**: each record occupies
   `stride = 6 * fieldBits + 1` bits inside a padded `w`-bit bitstream (six `fieldBits`-bit
   generic payload fields `f0..f5` plus one `1`-bit `done` flag). Provides parameter-free
   (`¬ReadsWidth`) `readItemTupleGenProg` (`cost ≤ 12`) and `writeItemTupleGenProg` (`cost ≤ 24`)
   with `Realizes .exact` certificates and `Memory.FramedTriple` specs.
2. **In-place cycle-following permutation (`cyclePermItemsGenProg`)**: zeroes `done[lo .. lo + len)`
   via `ForRange`, then executes `3 * len` steps of cycle-following swaps (`cost ≤ 130 * len`),
   writing `orig i` to slot `lo + (π i).val` for any `π : Equiv.Perm (Fin len)` without changing
   bits outside `[itemSlotBitOff e.buf e.lo, itemSlotBitOff e.buf (e.lo + e.len))`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.ItemTuple`,
  `encItemTuple`, `ItemTuple.ltPow`: `6`-field generic packed payload record (`6`-word
  `WordEncoding`) and field width bound.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.ItemBufEnv`,
  `encItemBufEnv`, `itemSlotBitOff`, `itemDoneBitOff`, `readItemTuple`, `ItemBufValid`: packed
  buffer layout, pure accessor, and validity predicate.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.readItemTupleGenProg`,
  `ReadItemTuplePre`, `writeItemTupleGenProg`, `WriteItemTuplePre`: parameter-free item read and
  write programs and safety domains.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.CyclePermEnv`,
  `encCyclePermEnv`, `cyclePermItemsGenProg`, `CyclePermItemsPre`: `9`-word permutation
  environment, parameter-free in-place cycle-permutation program, and safety domain.

## Main results

* `realizes_readItemTupleGen`, `readItemTupleGenProg_framedTriple`: `Realizes .exact` and
  `Memory.FramedTriple` (`∅` frame, `cost ≤ 12`) for `readItemTupleGenProg`.
* `realizes_writeItemTupleGen`, `writeItemTupleGenProg_framedTriple`: `Realizes .exact` and
  `Memory.FramedTriple` (`cost ≤ 24`) for `writeItemTupleGenProg`.
* `realizes_cyclePermItemsGen`, `cyclePermItemsGenProg_framedTriple`: `Realizes .exact` and
  `Memory.FramedTriple` (`cost ≤ 130 * e.len`) for `cyclePermItemsGenProg` under any
  `π : Equiv.Perm (Fin e.len)`.
* `ItemBufValid.of_frontier`: frontier-monotonicity of `ItemBufValid`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream

/-! ## Section 1: Packed `ItemTuple` Buffer -/

/-- Six-field generic packed payload of a workspace item record (`f0..f5`, reused across phases,
each `< 2 ^ fieldBits`). -/
structure ItemTuple where
  /-- Field `0` of the item record. -/
  f0 : ℕ
  /-- Field `1` of the item record. -/
  f1 : ℕ
  /-- Field `2` of the item record. -/
  f2 : ℕ
  /-- Field `3` of the item record. -/
  f3 : ℕ
  /-- Field `4` of the item record. -/
  f4 : ℕ
  /-- Field `5` of the item record. -/
  f5 : ℕ
  deriving DecidableEq

/-- Faithful `6`-word register encoding of `ItemTuple`. -/
word_enc_structure encItemTuple : ItemTuple where
  f0 : wordWords,
  f1 : wordWords,
  f2 : wordWords,
  f3 : wordWords,
  f4 : wordWords,
  f5 : wordWords

instance : WordEncoding ItemTuple := ⟨6, encItemTuple⟩

/-- All six fields of `t` lie strictly below `2 ^ bits`. -/
@[expose] def ItemTuple.ltPow (t : ItemTuple) (bits : ℕ) : Prop :=
  t.f0 < 2 ^ bits ∧ t.f1 < 2 ^ bits ∧ t.f2 < 2 ^ bits ∧
  t.f3 < 2 ^ bits ∧ t.f4 < 2 ^ bits ∧ t.f5 < 2 ^ bits

/-- Environment describing a contiguous bit-packed item record slice.
Each record `idx < cap` occupies `stride = 6 * fieldBits + 1` bits: six `fieldBits`-bit
unsigned fields followed by a single `1`-bit `done` flag. -/
structure ItemBufEnv where
  /-- Word bit width `w`. -/
  w : ℕ
  /-- Base word address of the enclosing bitstream block. -/
  streamBase : ℕ
  /-- Starting bit offset of record `0` within the bitstream. -/
  itemsBitOff : ℕ
  /-- Bit width of each of the six item fields (`1 ≤ fieldBits ≤ w`). -/
  fieldBits : ℕ
  /-- Bit stride between consecutive item records (`6 * fieldBits + 1`). -/
  stride : ℕ
  deriving DecidableEq

/-- Faithful `5`-word register encoding of `ItemBufEnv`. -/
word_enc_structure encItemBufEnv : ItemBufEnv where
  w : wordWords,
  streamBase : wordWords,
  itemsBitOff : wordWords,
  fieldBits : wordWords,
  stride : wordWords

instance : WordEncoding ItemBufEnv := ⟨5, encItemBufEnv⟩

/-- Starting bit offset of item record `idx`. -/
abbrev itemSlotBitOff (e : ItemBufEnv) (idx : ℕ) : ℕ :=
  e.itemsBitOff + idx * e.stride

/-- Bit offset of the `1`-bit `done` flag inside item record `idx`. -/
abbrev itemDoneBitOff (e : ItemBufEnv) (idx : ℕ) : ℕ :=
  e.itemsBitOff + idx * e.stride + 6 * e.fieldBits

private abbrev SliceEq (e : ItemBufEnv) (lo len w : ℕ) (mem' mem : ℕ → ℕ) : Prop :=
  ∀ off width,
    (off + width ≤ itemSlotBitOff e lo ∨ itemSlotBitOff e (lo + len) ≤ off) →
    readBitsAt e.streamBase off width w mem' = readBitsAt e.streamBase off width w mem

/-- Read the `6`-field `ItemTuple` of item record `idx`. -/
@[expose] def readItemTuple (e : ItemBufEnv) (mem : ℕ → ℕ) (idx : ℕ) : ItemTuple :=
  let b := itemSlotBitOff e idx
  { f0 := readBitsAt e.streamBase b e.fieldBits e.w mem
    f1 := readBitsAt e.streamBase (b + e.fieldBits) e.fieldBits e.w mem
    f2 := readBitsAt e.streamBase (b + 2 * e.fieldBits) e.fieldBits e.w mem
    f3 := readBitsAt e.streamBase (b + 3 * e.fieldBits) e.fieldBits e.w mem
    f4 := readBitsAt e.streamBase (b + 4 * e.fieldBits) e.fieldBits e.w mem
    f5 := readBitsAt e.streamBase (b + 5 * e.fieldBits) e.fieldBits e.w mem }

private def readItemDone (e : ItemBufEnv) (mem : ℕ → ℕ) (idx : ℕ) : ℕ :=
  readBitsAt e.streamBase (itemDoneBitOff e idx) 1 e.w mem

private theorem readItemDone_lt_two (e : ItemBufEnv) (mem : ℕ → ℕ) (idx : ℕ) :
    readItemDone e mem idx < 2 :=
  readBitsAt_lt _ _ _ _ _

/-- Every field returned by `readItemTuple` lies strictly below `2 ^ e.fieldBits`. -/
theorem readItemTuple_ltPow (e : ItemBufEnv) (mem : ℕ → ℕ) (idx : ℕ) :
    (readItemTuple e mem idx).ltPow e.fieldBits :=
  ⟨readBitsAt_lt _ _ _ _ _, readBitsAt_lt _ _ _ _ _, readBitsAt_lt _ _ _ _ _,
   readBitsAt_lt _ _ _ _ _, readBitsAt_lt _ _ _ _ _, readBitsAt_lt _ _ _ _ _⟩

/-- Pure validity predicate asserting that `e` encodes `cap` packed item records inside a
`totalBits`-bit stream within word width `w` below `s.frontier`. -/
@[expose] def ItemBufValid (w totalBits cap : ℕ) (e : ItemBufEnv) (s : Memory.State) : Prop :=
  e.w = w ∧ 1 ≤ e.fieldBits ∧ e.fieldBits ≤ w ∧
  e.stride = 6 * e.fieldBits + 1 ∧
  e.itemsBitOff + cap * e.stride ≤ totalBits ∧
  Fits w totalBits ∧
  e.streamBase + packedWords totalBits 1 w ≤ s.frontier

/-- Parameter-free program reading the `ItemTuple` of item record `idx`. -/
def readItemTupleGenProg : ItemBufEnv × ℕ → Memory.Prog ItemTuple
  | (e, idx) => do
    let b := itemSlotBitOff e idx
    let f0 ← readBitsAtGenProg ⟨e.streamBase, b, e.fieldBits, e.w⟩
    let f1 ← readBitsAtGenProg ⟨e.streamBase, b + e.fieldBits, e.fieldBits, e.w⟩
    let f2 ← readBitsAtGenProg ⟨e.streamBase, b + 2 * e.fieldBits, e.fieldBits, e.w⟩
    let f3 ← readBitsAtGenProg ⟨e.streamBase, b + 3 * e.fieldBits, e.fieldBits, e.w⟩
    let f4 ← readBitsAtGenProg ⟨e.streamBase, b + 4 * e.fieldBits, e.fieldBits, e.w⟩
    let f5 ← readBitsAtGenProg ⟨e.streamBase, b + 5 * e.fieldBits, e.fieldBits, e.w⟩
    pure { f0, f1, f2, f3, f4, f5 }

attribute [irreducible] readItemTupleGenProg

/-- Safety domain for `readItemTupleGenProg`. -/
@[expose] def ReadItemTuplePre (w : ℕ) : ItemBufEnv × ℕ → Memory.State → Prop
  | (e, idx), s => ∃ totalBits, ItemBufValid w totalBits (idx + 1) e s

private theorem itemSlot_field_pos {totalBits idx : ℕ} {e : ItemBufEnv}
    (hst : e.stride = 6 * e.fieldBits + 1)
    (hbd : e.itemsBitOff + (idx + 1) * e.stride ≤ totalBits) :
    itemSlotBitOff e idx < totalBits ∧
    (∀ k ≤ 5, itemSlotBitOff e idx + k * e.fieldBits < totalBits) ∧
    itemSlotBitOff e idx + 5 * e.fieldBits < totalBits := by
  dsimp only [itemSlotBitOff]
  exact ⟨by stride_omega, fun k hk => by stride_omega, by stride_omega⟩

private theorem ReadItemTuplePre.field_bounds {w : ℕ} {e : ItemBufEnv} {idx : ℕ}
    {s : Memory.State} (hpre : ReadItemTuplePre w (e, idx) s) :
    ∃ totalBits, e.w = w ∧ 0 < w ∧ e.fieldBits ≤ w ∧
      itemSlotBitOff e idx + 5 * e.fieldBits < totalBits ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier ∧
      Fits w (itemSlotBitOff e idx + 5 * e.fieldBits) ∧ Fits w 5 := by
  obtain ⟨totalBits, hew, hfb1, hfbw, hst, hbd, hfit, hfr⟩ := hpre
  obtain ⟨_, _, h5⟩ := itemSlot_field_pos hst hbd
  exact ⟨totalBits, hew, by omega, hfbw, h5, hfr, by fits, by fits⟩

/-- Monotonicity of `ItemBufValid` in `s.frontier`. -/
theorem ItemBufValid.of_frontier {w totalBits cap : ℕ} {e : ItemBufEnv}
    {s t : Memory.State} (hv : ItemBufValid w totalBits cap e s) (hfr : s.frontier ≤ t.frontier) :
    ItemBufValid w totalBits cap e t :=
  ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1,
    hv.2.2.2.2.2.2.trans hfr⟩

private theorem ItemBufValid.fits_three_len {w totalBits cap lo len : ℕ} {e : ItemBufEnv}
    {s : Memory.State} (hv : ItemBufValid w totalBits cap e s) (hlo : lo + len ≤ cap) :
    Fits w (3 * len) ∧ Fits w len := by
  obtain ⟨_, hfb1, _, hst, hbd, hfit, _⟩ := hv
  have hcap : len * e.stride ≤ cap * e.stride := by stride_omega
  exact ⟨by fits, by fits⟩

private theorem ItemBufValid.totalBits_pos {w totalBits cap lo len : ℕ} {e : ItemBufEnv}
    {s : Memory.State} (hv : ItemBufValid w totalBits cap e s) (hlo : lo + len ≤ cap)
    (hlen : 0 < len) : 0 < totalBits := by
  obtain ⟨_, hfb1, _, hst, hbd, _, _⟩ := hv
  have hpos : 0 < cap * e.stride := Nat.mul_pos (by omega) (by omega)
  omega

private theorem itemBuf_idx_bounds {totalBits cap lo len i : ℕ} {e : ItemBufEnv}
    (hst : e.stride = 6 * e.fieldBits + 1)
    (hbd : e.itemsBitOff + cap * e.stride ≤ totalBits) (hlolen : lo + len ≤ cap)
    (hi : i < len) :
    e.itemsBitOff + (lo + i + 1) * e.stride ≤ totalBits ∧
    itemDoneBitOff e (lo + i) < totalBits ∧
    itemSlotBitOff e lo ≤ itemSlotBitOff e (lo + i) ∧
    itemSlotBitOff e (lo + i + 1) ≤ itemSlotBitOff e (lo + len) ∧
    itemSlotBitOff e lo ≤ itemDoneBitOff e (lo + i) ∧
    itemDoneBitOff e (lo + i) + 1 ≤ itemSlotBitOff e (lo + len) := by
  dsimp only [itemSlotBitOff, itemDoneBitOff]
  exact ⟨by stride_omega, by stride_omega, by stride_omega,
    by stride_omega, by stride_omega, by stride_omega⟩

/-- Parameter-free `Realizes .exact` certificate for `readItemTupleGenProg`. -/
theorem realizes_readItemTupleGen :
    Realizes .exact readItemTupleGenProg WordEncoding.encode WordEncoding.encode
      ReadItemTuplePre (fun _ _ => 0) := by
  unfold readItemTupleGenProg
  realize [realizes_readBitsAtGen]
  all_goals
    rcases d with ⟨e, idx⟩
    obtain ⟨totalBits, hew, hw, hfbw, hbd, hfr, hfit, hfit5⟩ := h.field_bounds
    dsimp only [itemSlotBitOff] at *
    repeat rw [clientState_readBitsAtGenProg]
    first
      | exact hfit
      | wram_omega
      | (dsimp only [BitAccessPre]
         exact ⟨totalBits, hew, hw, hfbw, by omega, hfr⟩)

private theorem readBitsAt_e_ft {w totalBits pos width : ℕ} {e : ItemBufEnv}
    {s : Memory.State} (hew : e.w = w) (hw : 0 < w)
    (hpos : pos < totalBits) (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier) :
    Memory.FramedTriple w s (readBitsAtGenProg ⟨e.streamBase, pos, width, e.w⟩) 2 ∅
      fun r t => r = readBitsAt e.streamBase pos width e.w s.mem ∧ t = s := by
  refine (readBitsAtGenProg_framedTriple
    (a := ⟨e.streamBase, pos, width, e.w⟩) hew hw hpos hfr).mono le_rfl ?_
  rintro r t ⟨hr, ht⟩
  refine ⟨hr.trans ?_, ht⟩
  dsimp only
  rw [hew]

/-- Framed execution specification for `readItemTupleGenProg` (`∅` frame, cost `≤ 12`). -/
theorem readItemTupleGenProg_framedTriple {w totalBits idx : ℕ} {e : ItemBufEnv}
    {s : Memory.State} (hew : e.w = w) (hw : 0 < w)
    (hst : e.stride = 6 * e.fieldBits + 1)
    (hbd : e.itemsBitOff + (idx + 1) * e.stride ≤ totalBits)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier) :
    Memory.FramedTriple w s (readItemTupleGenProg (e, idx)) 12 ∅ fun r t =>
      r = readItemTuple e s.mem idx ∧ t = s := by
  obtain ⟨hpos0, hpos, _⟩ := itemSlot_field_pos hst hbd
  unfold readItemTupleGenProg
  have h0 := readBitsAt_e_ft (width := e.fieldBits) hew hw hpos0 hfr
  have h1 := readBitsAt_e_ft (width := e.fieldBits) hew hw
    (by simpa only [Nat.one_mul] using hpos 1 (by decide)) hfr
  have h2 := readBitsAt_e_ft (width := e.fieldBits) hew hw (hpos 2 (by decide)) hfr
  have h3 := readBitsAt_e_ft (width := e.fieldBits) hew hw (hpos 3 (by decide)) hfr
  have h4 := readBitsAt_e_ft (width := e.fieldBits) hew hw (hpos 4 (by decide)) hfr
  have h5 := readBitsAt_e_ft (width := e.fieldBits) hew hw (hpos 5 (by decide)) hfr
  framed_triple

private theorem clientState_readItemTupleGenProg (e : ItemBufEnv) (idx : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (readItemTupleGenProg (e, idx)) = s := by
  unfold readItemTupleGenProg
  iterate 6 rw [StateTransitionSpec.clientState_bind, clientState_readBitsAtGenProg]
  exact StateTransitionSpec.clientState_pure _ _

/-- Parameter-free program writing an `ItemTuple` into item record `idx`. -/
def writeItemTupleGenProg : (ItemBufEnv × ℕ) × ItemTuple → Memory.Prog Unit
  | ((e, idx), t) => do
    let b := itemSlotBitOff e idx
    writeBitsAtGenProg (⟨e.streamBase, b, e.fieldBits, e.w⟩, t.f0)
    writeBitsAtGenProg (⟨e.streamBase, b + e.fieldBits, e.fieldBits, e.w⟩, t.f1)
    writeBitsAtGenProg (⟨e.streamBase, b + 2 * e.fieldBits, e.fieldBits, e.w⟩, t.f2)
    writeBitsAtGenProg (⟨e.streamBase, b + 3 * e.fieldBits, e.fieldBits, e.w⟩, t.f3)
    writeBitsAtGenProg (⟨e.streamBase, b + 4 * e.fieldBits, e.fieldBits, e.w⟩, t.f4)
    writeBitsAtGenProg (⟨e.streamBase, b + 5 * e.fieldBits, e.fieldBits, e.w⟩, t.f5)

attribute [irreducible] writeItemTupleGenProg

/-- Safety domain for `writeItemTupleGenProg`. -/
abbrev WriteItemTuplePre (w : ℕ) :
    (ItemBufEnv × ℕ) × ItemTuple → Memory.State → Prop
  | ((e, idx), _), s => ReadItemTuplePre w (e, idx) s

/-- Parameter-free `Realizes .exact` certificate for `writeItemTupleGenProg`. -/
theorem realizes_writeItemTupleGen :
    Realizes .exact writeItemTupleGenProg WordEncoding.encode WordEncoding.encode
      WriteItemTuplePre (fun _ _ => 0) := by
  unfold writeItemTupleGenProg
  realize [realizes_writeBitsAtGen]
  all_goals
    rcases d with ⟨⟨e, idx⟩, t⟩
    obtain ⟨totalBits, hew, hw, hfbw, hbd, hfr, hfit, hfit5⟩ := h.field_bounds
    dsimp only [itemSlotBitOff] at *
    repeat rw [clientState_writeBitsAtGenProg]
    first
      | exact hfit
      | wram_omega
      | (dsimp only [BitAccessPre]
         exact ⟨totalBits, hew, hw, hfbw, by omega, hfr⟩)

private theorem writeItemTriple_ft {totalBits : ℕ} (e : ItemBufEnv)
    (p0 p1 p2 v0 v1 v2 : ℕ) {s : Memory.State} (hfbw : e.fieldBits ≤ e.w)
    (h0 : p0 < totalBits) (h1 : p1 < totalBits) (h2 : p2 < totalBits)
    (hwf : Memory.WellFormed e.w s)
    (hfr : e.streamBase + packedWords totalBits 1 e.w ≤ s.frontier) :
    let mem1 := writeBitsAt e.streamBase p0 e.fieldBits e.w s.mem v0
    let mem2 := writeBitsAt e.streamBase p1 e.fieldBits e.w mem1 v1
    let mem3 := writeBitsAt e.streamBase p2 e.fieldBits e.w mem2 v2
    Memory.FramedTriple e.w s
      (do
        writeBitsAtGenProg (⟨e.streamBase, p0, e.fieldBits, e.w⟩, v0)
        writeBitsAtGenProg (⟨e.streamBase, p1, e.fieldBits, e.w⟩, v1)
        writeBitsAtGenProg (⟨e.streamBase, p2, e.fieldBits, e.w⟩, v2))
      12 (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 e.w)) fun r t =>
      r = () ∧ t = { mem := mem3, frontier := s.frontier } ∧ Memory.WellFormed e.w t := by
  have hf0 := writeBitsAtGenProg_framedTriple_unit (base := e.streamBase)
    (bitPos := p0) (width := e.fieldBits) (val := v0) hfbw h0 hwf hfr
  have hwf1 := hwf.writeBitsAt (base := e.streamBase) (bitPos := p0) hfbw v0
  have hf1 := writeBitsAtGenProg_framedTriple_unit (base := e.streamBase)
    (bitPos := p1) (width := e.fieldBits) (val := v1) hfbw h1 hwf1 hfr
  have hwf2 := hwf1.writeBitsAt (base := e.streamBase) (bitPos := p1) hfbw v1
  have hf2 := writeBitsAtGenProg_framedTriple_unit (base := e.streamBase)
    (bitPos := p2) (width := e.fieldBits) (val := v2) hfbw h2 hwf2 hfr
  framed_triple
  exact ⟨rfl, rfl, hwf2.writeBitsAt hfbw v2⟩

private theorem writeItemTupleGenProg_framedTriple_mem {w totalBits idx : ℕ} {e : ItemBufEnv}
    {t : ItemTuple} {s : Memory.State} (hew : e.w = w)
    (hfbw : e.fieldBits ≤ w) (hst : e.stride = 6 * e.fieldBits + 1)
    (hbd : e.itemsBitOff + (idx + 1) * e.stride ≤ totalBits)
    (hwf : Memory.WellFormed w s)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier) :
    Memory.FramedTriple w s (writeItemTupleGenProg ((e, idx), t)) 24
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun r s' =>
        r = () ∧ s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
        (t.ltPow e.fieldBits → readItemTuple e s'.mem idx = t) ∧
        (∀ off width,
          off + width ≤ itemSlotBitOff e idx ∨ itemDoneBitOff e idx ≤ off →
          readBitsAt e.streamBase off width w s'.mem =
            readBitsAt e.streamBase off width w s.mem) := by
  have hw : 0 < w := pos_of_packedWords_le hwf hfr
  obtain ⟨hpos0, hpos, _⟩ := itemSlot_field_pos hst hbd
  unfold writeItemTupleGenProg
  dsimp only
  subst hew
  rw [← bind_assoc, ← bind_assoc]
  rw [bind_assoc (writeBitsAtGenProg
    (⟨e.streamBase, itemSlotBitOff e idx, e.fieldBits, e.w⟩, t.f0))]
  have hf02 := writeItemTriple_ft e (itemSlotBitOff e idx)
    (itemSlotBitOff e idx + e.fieldBits) (itemSlotBitOff e idx + 2 * e.fieldBits)
    t.f0 t.f1 t.f2 hfbw hpos0 (by simpa only [Nat.one_mul] using hpos 1 (by decide))
    (hpos 2 (by decide)) hwf hfr
  refine FramedTriple.bind_same (c₂ := 12) (hf02.mono (c' := 12) le_rfl ?_)
  rintro ⟨⟩ s₁ ⟨_, hs₁, hwf3⟩
  rw [hs₁] at hwf3 ⊢
  have hf35 := writeItemTriple_ft e (itemSlotBitOff e idx + 3 * e.fieldBits)
    (itemSlotBitOff e idx + 4 * e.fieldBits) (itemSlotBitOff e idx + 5 * e.fieldBits)
    t.f3 t.f4 t.f5 hfbw (hpos 3 (by decide)) (hpos 4 (by decide)) (hpos 5 (by decide)) hwf3 hfr
  refine hf35.mono le_rfl ?_
  rintro ⟨⟩ s₂ ⟨_, hs₂, hwf6⟩
  subst hs₂
  have hpreserve : ∀ {off width a b : ℕ} {mem : ℕ → ℕ},
      itemSlotBitOff e idx ≤ a → a + e.fieldBits ≤ itemDoneBitOff e idx →
      (off + width ≤ itemSlotBitOff e idx ∨ itemDoneBitOff e idx ≤ off) →
      readBitsAt e.streamBase off width e.w (writeBitsAt e.streamBase a e.fieldBits e.w mem b) =
        readBitsAt e.streamBase off width e.w mem := fun ha hb hd =>
    readBitsAt_writeBitsAt_of_disjoint hw
      (hd.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))) _ _
  have hlo : ∀ k, itemSlotBitOff e idx ≤ itemSlotBitOff e idx + k * e.fieldBits := fun _ =>
    Nat.le_add_right _ _
  have hhi : ∀ k ≤ 5, itemSlotBitOff e idx + k * e.fieldBits + e.fieldBits ≤ itemDoneBitOff e idx :=
    fun k hk => by
      dsimp only [itemSlotBitOff, itemDoneBitOff]
      stride_omega
  refine ⟨rfl, rfl, hwf6, fun ht => ?_, fun off width hd => by
    rw [hpreserve (hlo 5) (hhi 5 (by decide)) hd, hpreserve (hlo 4) (hhi 4 (by decide)) hd,
      hpreserve (hlo 3) (hhi 3 (by decide)) hd, hpreserve (hlo 2) (hhi 2 (by decide)) hd,
      hpreserve (by simpa only [Nat.one_mul] using hlo 1)
        (by simpa only [Nat.one_mul] using hhi 1 (by decide)) hd,
      hpreserve (by simpa only [Nat.zero_mul, Nat.add_zero] using hlo 0)
        (by simpa only [Nat.zero_mul, Nat.add_zero] using hhi 0 (by decide)) hd]⟩
  obtain ⟨hf0, hf1, hf2, hf3, hf4, hf5⟩ := ht
  dsimp only [readItemTuple, itemSlotBitOff]
  congr 1
  · iterate 5 rw [readBitsAt_writeBitsAt_of_disjoint hw (Or.inr (by omega))]
    exact readBitsAt_writeBitsAt_self _ _ _ _ _ hf0
  · iterate 4 rw [readBitsAt_writeBitsAt_of_disjoint hw (Or.inr (by omega))]
    exact readBitsAt_writeBitsAt_self _ _ _ _ _ hf1
  · iterate 3 rw [readBitsAt_writeBitsAt_of_disjoint hw (Or.inr (by omega))]
    exact readBitsAt_writeBitsAt_self _ _ _ _ _ hf2
  · iterate 2 rw [readBitsAt_writeBitsAt_of_disjoint hw (Or.inr (by omega))]
    exact readBitsAt_writeBitsAt_self _ _ _ _ _ hf3
  · rw [readBitsAt_writeBitsAt_of_disjoint hw (Or.inr (by omega))]
    exact readBitsAt_writeBitsAt_self _ _ _ _ _ hf4
  · exact readBitsAt_writeBitsAt_self _ _ _ _ _ hf5

private theorem clientState_frontier_writeItemTupleGenProg (e : ItemBufEnv) (idx : ℕ)
    (t : ItemTuple) (s : Memory.State) :
    ((Memory.spec 0).clientState s (writeItemTupleGenProg ((e, idx), t))).frontier =
      s.frontier := by
  unfold writeItemTupleGenProg
  iterate 5 rw [StateTransitionSpec.clientState_bind, clientState_writeBitsAtGenProg]
  rw [clientState_writeBitsAtGenProg]

/-- Framed execution specification for `writeItemTupleGenProg` (`cost ≤ 24`). -/
theorem writeItemTupleGenProg_framedTriple {w totalBits idx : ℕ} {e : ItemBufEnv}
    {t : ItemTuple} {s : Memory.State} (hew : e.w = w)
    (hfbw : e.fieldBits ≤ w) (hst : e.stride = 6 * e.fieldBits + 1)
    (hbd : e.itemsBitOff + (idx + 1) * e.stride ≤ totalBits)
    (hwf : Memory.WellFormed w s)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (ht : t.ltPow e.fieldBits) :
    Memory.FramedTriple w s (writeItemTupleGenProg ((e, idx), t)) 24
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun r s' =>
        r = () ∧ s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
        readItemTuple e s'.mem idx = t ∧
        (∀ off width,
          off + width ≤ itemSlotBitOff e idx ∨ itemDoneBitOff e idx ≤ off →
          readBitsAt e.streamBase off width w s'.mem =
            readBitsAt e.streamBase off width w s.mem) :=
  (writeItemTupleGenProg_framedTriple_mem hew hfbw hst hbd hwf hfr).mono le_rfl
    fun _ _ ⟨hr, hfr', hwf', hread, hpres⟩ => ⟨hr, hfr', hwf', hread ht, hpres⟩

/-! ## Section 2: In-Place Cycle-Following Permutation (`cyclePermItemsGenProg`) -/

/-- Congruence for `readItemTuple` when all bits in `[itemSlotBitOff e idx, itemDoneBitOff e idx)`
agree. -/
theorem readItemTuple_congr {e : ItemBufEnv} {mem mem' : ℕ → ℕ} {idx : ℕ}
    (heq : ∀ off width,
      itemSlotBitOff e idx ≤ off → off + width ≤ itemDoneBitOff e idx →
      readBitsAt e.streamBase off width e.w mem' =
        readBitsAt e.streamBase off width e.w mem) :
    readItemTuple e mem' idx = readItemTuple e mem idx := by
  dsimp only [readItemTuple, itemSlotBitOff, itemDoneBitOff] at heq ⊢
  congr 1 <;> exact heq _ _ (by omega) (by omega)

/-- Distinct item indices `idx ≠ target` occupy disjoint bit ranges
`[itemSlotBitOff e _, itemDoneBitOff e _ + 1)`. -/
theorem itemSlot_disjoint_of_ne {e : ItemBufEnv} {idx target : ℕ}
    (hst : e.stride = 6 * e.fieldBits + 1) (hne : idx ≠ target) :
    itemDoneBitOff e idx + 1 ≤ itemSlotBitOff e target ∨
    itemDoneBitOff e target + 1 ≤ itemSlotBitOff e idx := by
  dsimp only [itemSlotBitOff, itemDoneBitOff]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Or.inl (by stride_omega)
  · exact Or.inr (by stride_omega)

private theorem readItemTuple_writeDone {e : ItemBufEnv} {mem : ℕ → ℕ} {i j v : ℕ}
    (hw : 0 < e.w) (hst : e.stride = 6 * e.fieldBits + 1) :
    readItemTuple e (writeBitsAt e.streamBase (itemDoneBitOff e i) 1 e.w mem v) j =
      readItemTuple e mem j := by
  refine readItemTuple_congr fun off width hlo hhi => ?_
  refine readBitsAt_writeBitsAt_of_disjoint hw ?_ _ _
  rcases eq_or_ne j i with rfl | hne
  · exact Or.inr hhi
  · have hle : itemSlotBitOff e i ≤ itemDoneBitOff e i := Nat.le_add_right _ _
    have hslot := itemSlot_disjoint_of_ne hst hne.symm
    exact hslot.elim (fun h => Or.inl (le_trans h hlo)) (fun h => Or.inr (by omega))

private theorem readItemDone_writeDone_self {e : ItemBufEnv} {mem : ℕ → ℕ} {i : ℕ} :
    readItemDone e (writeBitsAt e.streamBase (itemDoneBitOff e i) 1 e.w mem 1) i = 1 :=
  readBitsAt_writeBitsAt_self _ _ _ _ _ (by decide)

private theorem readItemDone_writeDone_ne {e : ItemBufEnv} {mem : ℕ → ℕ} {i j v : ℕ}
    (hw : 0 < e.w) (hst : e.stride = 6 * e.fieldBits + 1) (hne : j ≠ i) :
    readItemDone e (writeBitsAt e.streamBase (itemDoneBitOff e i) 1 e.w mem v) j =
      readItemDone e mem j := by
  have hslot := itemSlot_disjoint_of_ne hst hne
  dsimp only [readItemDone, itemSlotBitOff, itemDoneBitOff] at hslot ⊢
  refine readBitsAt_writeBitsAt_of_disjoint hw ?_ _ _
  exact hslot.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))

private def zeroDoneStepProg : (ItemBufEnv × ℕ) × ℕ → Memory.Prog Unit
  | ((e, lo), k) =>
    writeBitsAtGenProg (⟨e.streamBase, itemDoneBitOff e (lo + k), 1, e.w⟩, 0)

private def ZeroDoneStepPre (w : ℕ) : (ItemBufEnv × ℕ) × ℕ → Memory.State → Prop
  | ((e, lo), k), s =>
    ∃ totalBits cap, ItemBufValid w totalBits cap e s ∧ lo + k < cap

private theorem realizes_zeroDoneStep :
    Realizes .exact zeroDoneStepProg WordEncoding.encode WordEncoding.encode
      ZeroDoneStepPre (fun _ _ => 0) := by
  unfold zeroDoneStepProg
  realize [realizes_writeBitsAtGen]
  all_goals
    rcases d with ⟨⟨e, lo⟩, k⟩
    obtain ⟨totalBits, cap, ⟨hew, hfb1, hfbw, hst, hbd, hfit, hfr⟩, hlk⟩ := h
    have hw : 0 < w := by omega
    obtain ⟨_, hdone_lt, _, _, _, _⟩ := itemBuf_idx_bounds hst hbd hlk (Nat.lt_succ_self k)
    first
      | fits
      | exact ⟨totalBits, hew, hw, hw, hdone_lt, hfr⟩

private theorem zeroDoneLoop_framed {w totalBits cap lo len : ℕ} {e : ItemBufEnv}
    {s₀ : Memory.State} (hv : ItemBufValid w totalBits cap e s₀) (hwf₀ : Memory.WellFormed w s₀)
    (hlo : lo + len ≤ cap) :
    forRangeSafe zeroDoneStepProg ZeroDoneStepPre w (e, lo) len s₀ ∧
    Memory.FramedTriple w s₀ (forRangeProg zeroDoneStepProg (e, lo) len) (4 * len)
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun () t =>
      t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      (∀ j < len, readItemDone e t.mem (lo + j) = 0) ∧
      (∀ idx, readItemTuple e t.mem idx = readItemTuple e s₀.mem idx) ∧
      SliceEq e lo len w t.mem s₀.mem := by
  obtain ⟨rfl, hfb1, hfbw, hst, hbd, hfit, hfr⟩ := hv
  have hw : 0 < e.w := by omega
  let inv (k : ℕ) (t : Memory.State) : Prop :=
    t.frontier = s₀.frontier ∧ Memory.WellFormed e.w t ∧
    (∀ j < k, readItemDone e t.mem (lo + j) = 0) ∧
    (∀ idx, readItemTuple e t.mem idx = readItemTuple e s₀.mem idx) ∧
    SliceEq e lo len e.w t.mem s₀.mem
  refine forRangeProg_framed (body := zeroDoneStepProg) (bodySafe := ZeroDoneStepPre)
    (env := (e, lo)) (n := len) (c := 4) inv
    ⟨rfl, hwf₀, fun _ h => absurd h (Nat.not_lt_zero _), fun _ => rfl, fun _ _ _ => rfl⟩
    (fun k hk t ⟨hfr_t, hwf_t, hz_k, htup_k, hdis_k⟩ _ => by
      obtain ⟨_, hpos_lt, _, _, hdone_lo, hdone_hi⟩ := itemBuf_idx_bounds hst hbd hlo hk
      have hft := writeBitsAtGenProg_framedTriple_unit (base := e.streamBase)
        (bitPos := itemDoneBitOff e (lo + k)) (width := 1) (val := 0)
        (endBit := totalBits) hw hpos_lt hwf_t (hfr_t.symm ▸ hfr)
      refine ⟨⟨totalBits, cap, ⟨rfl, hfb1, hfbw, hst, hbd, hfit, hfr_t.symm ▸ hfr⟩,
          by omega⟩, ?_⟩
      unfold zeroDoneStepProg
      framed_triple
      refine ⟨hfr_t, hwf_t.writeBitsAt hw 0, fun j hj => ?_,
        fun idx => (readItemTuple_writeDone hw hst).trans (htup_k idx), fun off width hd => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact (readItemDone_writeDone_ne hw hst (Nat.ne_of_lt (by omega))).trans (hz_k j hlt)
        · exact readBitsAt_writeBitsAt_self _ _ _ _ _ (by decide : 0 < 2 ^ 1)
      · rw [readBitsAt_writeBitsAt_of_disjoint hw
          (hd.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega)))]
        exact hdis_k off width hd)
    fun _ h _ => h

/-- Parameter record for flat `3 * len`-step in-place cycle permutation of `[lo, lo + len)`. -/
structure CyclePermEnv where
  /-- Target packed item buffer descriptor. -/
  buf : ItemBufEnv
  /-- Bit offset of the `len`-entry `ptrBits`-wide target index array `tgt`. -/
  tgtBitOff : ℕ
  /-- Bit width of each target index in `tgt` (`1 ≤ ptrBits ≤ w`). -/
  ptrBits : ℕ
  /-- Starting record index of the permuted slice `[lo, lo + len)`. -/
  lo : ℕ
  /-- Number of records in the permuted slice `[lo, lo + len)`. -/
  len : ℕ
  deriving DecidableEq

/-- Faithful `9`-word register encoding of `CyclePermEnv`. -/
word_enc_structure encCyclePermEnv : CyclePermEnv where
  buf : encItemBufEnv,
  tgtBitOff : wordWords,
  ptrBits : wordWords,
  lo : wordWords,
  len : wordWords

instance : WordEncoding CyclePermEnv := ⟨9, encCyclePermEnv⟩

private structure CyclePermState where
  mode : ℕ
  k : ℕ
  start : ℕ
  cur : ℕ
  saved : ItemTuple
  deriving DecidableEq

private word_enc_structure encCyclePermState : CyclePermState where
  mode : wordWords,
  k : wordWords,
  start : wordWords,
  cur : wordWords,
  saved : encItemTuple

private instance : WordEncoding CyclePermState := ⟨10, encCyclePermState⟩

private def cyclePermStepProg :
    CyclePermEnv × CyclePermState → Memory.Prog CyclePermState
  | (e, st) =>
    if st.mode = 0 then
      if st.k < e.len then do
        let d ← readBitsAtGenProg ⟨e.buf.streamBase, itemDoneBitOff e.buf (e.lo + st.k), 1, e.buf.w⟩
        if d = 1 then
          pure { st with k := st.k + 1 }
        else do
          let nxt ← readBitsAtGenProg
            ⟨e.buf.streamBase, e.tgtBitOff + st.k * e.ptrBits, e.ptrBits, e.buf.w⟩
          if nxt < e.len then do
            let sv ← readItemTupleGenProg (e.buf, e.lo + st.k)
            pure ⟨1, st.k, st.k, nxt, sv⟩
          else
            pure { st with k := st.k + 1 }
      else do
        let _ ← readBitsAtGenProg ⟨e.buf.streamBase, 0, 1, e.buf.w⟩
        pure st
    else do
      let tmp ← readItemTupleGenProg (e.buf, e.lo + st.cur)
      writeItemTupleGenProg ((e.buf, e.lo + st.cur), st.saved)
      writeBitsAtGenProg
        (⟨e.buf.streamBase, itemDoneBitOff e.buf (e.lo + st.cur), 1, e.buf.w⟩, 1)
      if st.cur = st.start then
        pure ⟨0, st.start + 1, st.start, st.cur, tmp⟩
      else do
        let nxt ← readBitsAtGenProg
          ⟨e.buf.streamBase, e.tgtBitOff + st.cur * e.ptrBits, e.ptrBits, e.buf.w⟩
        if nxt < e.len then
          pure ⟨1, st.k, st.start, nxt, tmp⟩
        else
          pure ⟨0, st.start + 1, st.start, st.cur, tmp⟩

private def CyclePermStepPre (w : ℕ) :
    CyclePermEnv × CyclePermState → Memory.State → Prop
  | (e, st), s =>
    ∃ totalBits cap,
      ItemBufValid w totalBits cap e.buf s ∧
      0 < e.len ∧
      e.lo + e.len ≤ cap ∧
      1 ≤ e.ptrBits ∧ e.ptrBits ≤ w ∧
      e.tgtBitOff + e.len * e.ptrBits ≤ totalBits ∧
      st.k ≤ e.len ∧
      (st.mode ≠ 0 → st.cur < e.len ∧ st.start < e.len)

private theorem CyclePermStepPre.bounds {w : ℕ} {e : CyclePermEnv} {st : CyclePermState}
    {s : Memory.State} (h : CyclePermStepPre w (e, st) s) :
    ∃ totalBits cap,
      e.buf.w = w ∧ 0 < w ∧ 1 ≤ e.buf.fieldBits ∧ e.buf.fieldBits ≤ w ∧
      e.buf.stride = 6 * e.buf.fieldBits + 1 ∧ 0 < totalBits ∧
      e.buf.itemsBitOff + cap * e.buf.stride ≤ totalBits ∧ Fits w totalBits ∧
      e.buf.streamBase + packedWords totalBits 1 w ≤ s.frontier ∧
      e.lo + e.len ≤ cap ∧ 1 ≤ e.ptrBits ∧ e.ptrBits ≤ w ∧
      e.tgtBitOff + e.len * e.ptrBits ≤ totalBits ∧ Fits w e.len ∧
      Fits w 1 ∧
      st.k ≤ e.len ∧
      (st.mode ≠ 0 → st.cur < e.len ∧ st.start < e.len) := by
  obtain ⟨totalBits, cap, hv, hlen, hlolen, hpb1, hpbw, htbd, hk_le, hm1⟩ := h
  have htb := hv.totalBits_pos hlolen hlen
  have hfit_len := (hv.fits_three_len hlolen).2
  obtain ⟨hew, hfb1, hfbw, hst, hbd, hfit, hfr⟩ := hv
  have hw : 0 < w := by omega
  exact ⟨totalBits, cap, hew, hw, hfb1, hfbw, hst, htb, hbd, hfit, hfr,
    hlolen, hpb1, hpbw, htbd, hfit_len, by fits, hk_le, hm1⟩

private theorem tgt_idx_bounds {totalBits i : ℕ} {e : CyclePermEnv}
    (hpb1 : 1 ≤ e.ptrBits) (htbd : e.tgtBitOff + e.len * e.ptrBits ≤ totalBits)
    (hi : i < e.len) :
    e.tgtBitOff + i * e.ptrBits < totalBits ∧
    e.tgtBitOff + i * e.ptrBits + e.ptrBits ≤ e.tgtBitOff + e.len * e.ptrBits :=
  ⟨by stride_omega, by stride_omega⟩

private theorem realizes_cyclePermStep :
    Realizes .exact cyclePermStepProg WordEncoding.encode WordEncoding.encode
      CyclePermStepPre (fun _ _ => 0) := by
  unfold cyclePermStepProg
  realize [realizes_readBitsAtGen, realizes_writeBitsAtGen,
    realizes_readItemTupleGen, realizes_writeItemTupleGen]
  all_goals
    rcases d with ⟨e, st⟩
    obtain ⟨totalBits, cap, hew, hw, hfb1, hfbw, hst, htb, hbd, hfit, hfr,
      hlolen, hpb1, hpbw, htbd, hfit_len, hfit1, hk_le, hm1⟩ := h.bounds
    dsimp only [itemDoneBitOff] at *
    repeat rw [clientState_readBitsAtGenProg]
    repeat rw [clientState_writeBitsAtGenProg]
    have hcap : cap ≤ cap * e.buf.stride := Nat.le_mul_of_pos_right _ (by omega)
    first
      | exact hfit1
      | fits
      | (dsimp only [BitAccessPre]
         exact ⟨totalBits, hew, hw, hw, htb, hfr⟩)
      | (obtain ⟨hbd_k, hdone_k, _, _, _, _⟩ := itemBuf_idx_bounds hst hbd hlolen ‹st.k < e.len›
         first
           | (dsimp only [BitAccessPre]
              exact ⟨totalBits, hew, hw, hw, hdone_k, hfr⟩)
           | exact ⟨totalBits, hew, hfb1, hfbw, hst, hbd_k, hfit, hfr⟩
           | fits)
      | (obtain ⟨htgt_k, _⟩ := tgt_idx_bounds hpb1 htbd ‹st.k < e.len›
         first
           | (dsimp only [BitAccessPre]
              exact ⟨totalBits, hew, hw, hpbw, htgt_k, hfr⟩)
           | fits)
      | (have hlt : st.cur < e.len := (hm1 ‹st.mode ≠ 0›).1
         have hst_lt : st.start < e.len := (hm1 ‹st.mode ≠ 0›).2
         obtain ⟨hbd_c, hdone_c, _, _, _, _⟩ := itemBuf_idx_bounds hst hbd hlolen hlt
         have hrt_pre : ReadItemTuplePre w (e.buf, e.lo + st.cur) s :=
           ⟨totalBits, hew, hfb1, hfbw, hst, hbd_c, hfit, hfr⟩
         repeat rw [clientState_readItemTupleGenProg]
         obtain ⟨htgt_c, _⟩ := tgt_idx_bounds hpb1 htbd hlt
         first
           | exact hrt_pre
           | (dsimp only [BitAccessPre]
              exact ⟨totalBits, hew, hw, hw, hdone_c,
                (clientState_frontier_writeItemTupleGenProg _ _ _ _).symm ▸ hfr⟩)
           | (dsimp only [BitAccessPre]
              exact ⟨totalBits, hew, hw, hpbw, htgt_c,
                (clientState_frontier_writeItemTupleGenProg _ _ _ _).symm ▸ hfr⟩)
           | fits)

private def cyclePermLoopProg :
    (CyclePermEnv × CyclePermState) × ℕ → Memory.Prog CyclePermState
  | ((e, st), fuel) => iterate cyclePermStepProg e fuel st

/-- Parameter-free program performing in-place cycle permutation of `[e.lo, e.lo + e.len)`
according to `e.tgtBitOff`. -/
def cyclePermItemsGenProg : CyclePermEnv → Memory.Prog Unit
  | e => do
    forRangeProg zeroDoneStepProg (e.buf, e.lo) e.len
    let _ ← cyclePermLoopProg ((e, ⟨0, 0, 0, 0, ⟨0, 0, 0, 0, 0, 0⟩⟩), 3 * e.len)
    pure ()

attribute [irreducible] cyclePermItemsGenProg

/-- Safety domain for `cyclePermItemsGenProg`. -/
@[expose] def CyclePermItemsPre (w : ℕ) (e : CyclePermEnv) (s : Memory.State) : Prop :=
  ∃ totalBits cap,
    ItemBufValid w totalBits cap e.buf s ∧
    e.lo + e.len ≤ cap ∧
    1 ≤ e.ptrBits ∧ e.ptrBits ≤ w ∧
    e.tgtBitOff + e.len * e.ptrBits ≤ totalBits

private theorem cyclePermStep_cost_pos (e : CyclePermEnv) (st : CyclePermState)
    (s : Memory.State) :
    1 ≤ memoryCost (cyclePermStepProg (e, st)) s := by
  dsimp only [cyclePermStepProg]
  split_ifs
  all_goals
    try unfold readItemTupleGenProg
    try unfold writeItemTupleGenProg
    prog_cost [memoryCost_readBitsAtGenProg, memoryCost_writeBitsAtGenProg]

private theorem writeBitsAt_unit_e_ft {w totalBits pos : ℕ} {e : ItemBufEnv}
    {s : Memory.State} (hew : e.w = w) (hw : 0 < w)
    (hpos : pos < totalBits) (hwf : Memory.WellFormed w s)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier) :
    Memory.FramedTriple w s (writeBitsAtGenProg (⟨e.streamBase, pos, 1, e.w⟩, 1)) 4
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun r t =>
      r = () ∧
      t = { mem := writeBitsAt e.streamBase pos 1 e.w s.mem 1, frontier := s.frontier } := by
  subst hew
  exact writeBitsAtGenProg_framedTriple_unit hw hpos hwf hfr

private theorem cyclePermStep_mode0_safe {w totalBits cap : ℕ} {e : CyclePermEnv}
    {st : CyclePermState} {s₀ t : Memory.State} (hv : ItemBufValid w totalBits cap e.buf s₀)
    (hlen : 0 < e.len) (hlolen : e.lo + e.len ≤ cap) (hpb1 : 1 ≤ e.ptrBits)
    (htbd : e.tgtBitOff + e.len * e.ptrBits ≤ totalBits)
    (hfr_t : t.frontier = s₀.frontier) (hwf_t : Memory.WellFormed w t)
    (hm : st.mode = 0) (hk_le : st.k ≤ e.len) :
    Memory.FramedTriple w t (cyclePermStepProg (e, st)) 42
      (Set.Ico e.buf.streamBase (e.buf.streamBase + packedWords totalBits 1 w)) fun st' t' =>
      t'.frontier = s₀.frontier ∧ Memory.WellFormed w t' ∧
      st'.k ≤ e.len ∧
      (st'.mode ≠ 0 → st'.cur < e.len ∧ st'.start < e.len) := by
  have htb := hv.totalBits_pos hlolen hlen
  obtain ⟨hew, hfb1, hfbw, hst, hbd, _, hfr⟩ := hv
  have hw : 0 < w := by omega
  have hfr' : e.buf.streamBase + packedWords totalBits 1 w ≤ t.frontier := hfr_t.symm ▸ hfr
  unfold cyclePermStepProg
  simp only [hm, ↓reduceIte]
  by_cases hk : st.k < e.len
  · simp only [hk, ↓reduceIte]
    obtain ⟨hbd_k, hdone_k, _, _, _, _⟩ := itemBuf_idx_bounds hst hbd hlolen hk
    obtain ⟨htgt_k, _⟩ := tgt_idx_bounds hpb1 htbd hk
    have h1 := readBitsAt_e_ft (width := 1) hew hw hdone_k hfr'
    have h2 := readBitsAt_e_ft (width := e.ptrBits) hew hw htgt_k hfr'
    have h4 := readItemTupleGenProg_framedTriple (idx := e.lo + st.k) hew hw hst hbd_k hfr'
    framed_triple
  · simp only [hk, ↓reduceIte]
    have h0 := readBitsAt_e_ft (pos := 0) (width := 1) hew hw htb hfr'
    framed_triple

private theorem mode1_mem_step {w totalBits cap cur : ℕ} {e : CyclePermEnv}
    {s₀ s : Memory.State} {saved : ItemTuple}
    (hv : ItemBufValid w totalBits cap e.buf s₀) (hlolen : e.lo + e.len ≤ cap)
    (hsfr : s.frontier = s₀.frontier) (hwf : Memory.WellFormed w s)
    (hcur : cur < e.len) :
    Memory.FramedTriple w s
      (do
        writeItemTupleGenProg ((e.buf, e.lo + cur), saved)
        writeBitsAtGenProg
          (⟨e.buf.streamBase, itemDoneBitOff e.buf (e.lo + cur), 1, e.buf.w⟩, 1))
      28 (Set.Ico e.buf.streamBase (e.buf.streamBase + packedWords totalBits 1 w))
      fun _ s' =>
        s'.frontier = s₀.frontier ∧ Memory.WellFormed w s' ∧
        (saved.ltPow e.buf.fieldBits → readItemTuple e.buf s'.mem (e.lo + cur) = saved) ∧
        readItemDone e.buf s'.mem (e.lo + cur) = 1 ∧
        (∀ idx, idx ≠ e.lo + cur →
          readItemTuple e.buf s'.mem idx = readItemTuple e.buf s.mem idx ∧
          readItemDone e.buf s'.mem idx = readItemDone e.buf s.mem idx) ∧
        SliceEq e.buf (e.lo + cur) 1 w s'.mem s.mem := by
  obtain ⟨hew, hfb1, hfbw, hst, hbd, _, hfr⟩ := hv
  have hw : 0 < w := by omega
  obtain ⟨hbd_c, hdone_c, _, _, _, _⟩ := itemBuf_idx_bounds hst hbd hlolen hcur
  have hfr' : e.buf.streamBase + packedWords totalBits 1 w ≤ s.frontier := hsfr.symm ▸ hfr
  have hwt := writeItemTupleGenProg_framedTriple_mem (idx := e.lo + cur) hew hfbw hst
    hbd_c hwf hfr' (t := saved)
  obtain ⟨⟨⟩, s₁, _, _, hwt_eq, _, _, hfr1, hwf1, hread1, hpres1⟩ := hwt.exists_eq
  have hfr1' : e.buf.streamBase + packedWords totalBits 1 w ≤ s₁.frontier := hfr1.symm ▸ hfr'
  have hwd := writeBitsAt_unit_e_ft (pos := itemDoneBitOff e.buf (e.lo + cur))
    hew hw hdone_c hwf1 hfr1'
  obtain ⟨⟨⟩, s₂, _, _, hwd_eq, _, _, hs2⟩ := hwd.exists_eq
  framed_triple
  subst hs2
  have hdone2 : readItemDone e.buf (writeBitsAt e.buf.streamBase
      (itemDoneBitOff e.buf (e.lo + cur)) 1 e.buf.w s₁.mem 1) (e.lo + cur) = 1 :=
    readItemDone_writeDone_self
  refine ⟨hfr1.trans hsfr, hew ▸ hwf1.writeBitsAt (by omega : 1 ≤ w) 1, fun hsaved => ?_, hdone2,
    fun idx hne => ?_, fun off width hsep => ?_⟩
  · rw [readItemTuple_writeDone (hew ▸ hw) hst]
    exact hread1 hsaved
  · have hslot := itemSlot_disjoint_of_ne hst hne
    refine ⟨?_, ?_⟩
    · rw [readItemTuple_writeDone (hew ▸ hw) hst]
      refine readItemTuple_congr fun off width hlo hhi => ?_
      rw [hew]
      refine hpres1 off width ?_
      dsimp only [itemSlotBitOff, itemDoneBitOff] at hlo hhi hslot ⊢
      exact hslot.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
    · rw [readItemDone_writeDone_ne (hew ▸ hw) hst hne]
      dsimp only [readItemDone]
      rw [hew]
      refine hpres1 (itemDoneBitOff e.buf idx) 1 ?_
      dsimp only [itemSlotBitOff, itemDoneBitOff] at hslot ⊢
      exact hslot.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega))
  · have hslot_le : itemSlotBitOff e.buf (e.lo + cur) ≤ itemDoneBitOff e.buf (e.lo + cur) :=
      Nat.le_add_right _ _
    have hstep_b :
        itemDoneBitOff e.buf (e.lo + cur) + 1 = itemSlotBitOff e.buf (e.lo + cur + 1) := by
      dsimp only [itemSlotBitOff, itemDoneBitOff]
      rw [hst]
      ring
    have hdisj_w : itemDoneBitOff e.buf (e.lo + cur) + 1 ≤ off ∨
        off + width ≤ itemDoneBitOff e.buf (e.lo + cur) :=
      hsep.elim (fun h => Or.inr (by omega)) (fun h => Or.inl (by omega))
    rw [← hew, readBitsAt_writeBitsAt_of_disjoint (hew ▸ hw) hdisj_w, hew]
    exact hpres1 off width (hsep.elim Or.inl fun h => Or.inr (by omega))

private theorem cyclePermStep_mode1_safe {w totalBits cap : ℕ} {e : CyclePermEnv}
    {st : CyclePermState} {s₀ t : Memory.State} (hv : ItemBufValid w totalBits cap e.buf s₀)
    (hlolen : e.lo + e.len ≤ cap) (hpb1 : 1 ≤ e.ptrBits)
    (htbd : e.tgtBitOff + e.len * e.ptrBits ≤ totalBits)
    (hfr_t : t.frontier = s₀.frontier) (hwf_t : Memory.WellFormed w t)
    (hm : st.mode ≠ 0) (hk_le : st.k ≤ e.len) (hm1 : st.cur < e.len ∧ st.start < e.len) :
    Memory.FramedTriple w t (cyclePermStepProg (e, st)) 42
      (Set.Ico e.buf.streamBase (e.buf.streamBase + packedWords totalBits 1 w)) fun st' t' =>
      t'.frontier = s₀.frontier ∧ Memory.WellFormed w t' ∧
      st'.k ≤ e.len ∧
      (st'.mode ≠ 0 → st'.cur < e.len ∧ st'.start < e.len) := by
  have hv' := hv
  obtain ⟨hew, _, _, hst, hbd, _, hfr⟩ := hv'
  have hw : 0 < w := by omega
  have hfr' : e.buf.streamBase + packedWords totalBits 1 w ≤ t.frontier := hfr_t.symm ▸ hfr
  obtain ⟨hcur, hstart⟩ := hm1
  obtain ⟨hbd_c, _, _, _, _, _⟩ := itemBuf_idx_bounds hst hbd hlolen hcur
  obtain ⟨htgt_c, _⟩ := tgt_idx_bounds hpb1 htbd hcur
  have h1 := readItemTupleGenProg_framedTriple (idx := e.lo + st.cur) hew hw hst hbd_c hfr'
  obtain ⟨⟨⟩, s₂, _, _, hmem_eq, _, hfr2, hwf2, _, _, _, _⟩ :=
    (mode1_mem_step hv hlolen hfr_t hwf_t hcur).exists_eq
  have h4 := readBitsAt_e_ft (pos := e.tgtBitOff + st.cur * e.ptrBits) (width := e.ptrBits)
    hew hw htgt_c (hfr2.symm ▸ hfr)
  unfold cyclePermStepProg
  simp only [hm, ↓reduceIte]
  refine FramedTriple.call_eq (c₂ := 30) h1 (Set.empty_subset _) ?_
  rw [← bind_assoc]
  framed_triple

private theorem cyclePermStep_safe_framed {w totalBits cap : ℕ} {e : CyclePermEnv}
    {st : CyclePermState} {s₀ t : Memory.State} (hv : ItemBufValid w totalBits cap e.buf s₀)
    (hlen : 0 < e.len) (hlolen : e.lo + e.len ≤ cap) (hpb1 : 1 ≤ e.ptrBits)
    (htbd : e.tgtBitOff + e.len * e.ptrBits ≤ totalBits)
    (hfr_t : t.frontier = s₀.frontier) (hwf_t : Memory.WellFormed w t)
    (hk_le : st.k ≤ e.len)
    (hm1 : st.mode ≠ 0 → st.cur < e.len ∧ st.start < e.len) :
    Memory.FramedTriple w t (cyclePermStepProg (e, st)) 42
      (Set.Ico e.buf.streamBase (e.buf.streamBase + packedWords totalBits 1 w)) fun st' t' =>
      t'.frontier = s₀.frontier ∧ Memory.WellFormed w t' ∧
      st'.k ≤ e.len ∧
      (st'.mode ≠ 0 → st'.cur < e.len ∧ st'.start < e.len) := by
  rcases eq_or_ne st.mode 0 with hm | hm
  · exact cyclePermStep_mode0_safe hv hlen hlolen hpb1 htbd hfr_t hwf_t hm hk_le
  · exact cyclePermStep_mode1_safe hv hlolen hpb1 htbd hfr_t hwf_t hm hk_le (hm1 hm)

private theorem cyclePermLoop_iterSafe {w totalBits cap : ℕ} {e : CyclePermEnv}
    {s : Memory.State} (hv : ItemBufValid w totalBits cap e.buf s)
    (hwf : Memory.WellFormed w s)
    (hlolen : e.lo + e.len ≤ cap) (hpb1 : 1 ≤ e.ptrBits) (hpbw : e.ptrBits ≤ w)
    (htbd : e.tgtBitOff + e.len * e.ptrBits ≤ totalBits) :
    iterationSafe cyclePermStepProg CyclePermStepPre w e (3 * e.len)
      ⟨0, 0, 0, 0, ⟨0, 0, 0, 0, 0, 0⟩⟩ s := by
  let inv (m : ℕ) (st : CyclePermState) (t : Memory.State) : Prop :=
    t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
    st.k ≤ e.len ∧
    (st.mode ≠ 0 → st.cur < e.len ∧ st.start < e.len)
  have hiter := Memory.FramedTriple.iterate (c := 42) (n := 3 * e.len)
    (a₀ := ⟨0, 0, 0, 0, ⟨0, 0, 0, 0, 0, 0⟩⟩)
    (S := Set.Ico e.buf.streamBase (e.buf.streamBase + packedWords totalBits 1 w))
    inv ⟨rfl, hwf, Nat.zero_le _, fun h => absurd rfl h⟩
    (fun m hm st t ⟨hfr_t, hwf_t, hk_le, hm1⟩ _ => by
      have hlen : 0 < e.len := by omega
      have hpre : CyclePermStepPre w (e, st) t :=
        ⟨totalBits, cap, hv.of_frontier hfr_t.symm.le, hlen, hlolen, hpb1, hpbw, htbd, hk_le, hm1⟩
      exact ⟨hpre, cyclePermStep_safe_framed hv hlen hlolen hpb1 htbd hfr_t hwf_t hk_le hm1⟩)
    fun _ _ _ _ => trivial
  exact hiter.1

/-- Parameter-free `Realizes .exact` certificate for `cyclePermItemsGenProg`. -/
theorem realizes_cyclePermItemsGen :
    Realizes .exact cyclePermItemsGenProg WordEncoding.encode WordEncoding.encode
      CyclePermItemsPre (fun _ _ => 0) := by
  have hzero : Realizes .exact
      (fun (env, n) => forRangeProg zeroDoneStepProg env n)
      WordEncoding.encode WordEncoding.encode
      (fun w (env, n) s => forRangeSafe zeroDoneStepProg ZeroDoneStepPre w env n s)
      (fun _ _ => 0) :=
    realizes_forRangeProg realizes_zeroDoneStep fun ⟨_, _⟩ _ => by
      prog_cost [zeroDoneStepProg, memoryCost_writeBitsAtGenProg]
  have hlp : Realizes .exact cyclePermLoopProg WordEncoding.encode WordEncoding.encode
      (fun w ((e, st), fuel) s =>
        iterationSafe cyclePermStepProg CyclePermStepPre w e fuel st s)
      (fun _ _ => 0) :=
    Realizes.iterate₀ WordEncoding.encode WordEncoding.encode
      realizes_cyclePermStep fun ⟨e, st⟩ s => cyclePermStep_cost_pos e st s
  unfold cyclePermItemsGenProg
  realize [hzero, hlp]
  all_goals
    obtain ⟨totalBits, cap, hv, hlolen, hpb1, hpbw, htbd⟩ := h
    have hfit3 := (hv.fits_three_len hlolen).1
    obtain ⟨hz_safe, hz_ft⟩ := zeroDoneLoop_framed hv hmem hlolen
    obtain ⟨_, s₁, _, hst₁, _, _, hfr₁, hwf₁, _, _, _⟩ := hz_ft.exists_eq
    have hv₁ := hv.of_frontier hfr₁.symm.le
    first
      | exact hfit3
      | exact hz_safe
      | exact hst₁ ▸ cyclePermLoop_iterSafe hv₁ hwf₁ hlolen hpb1 hpbw htbd

private structure CyclePermMode1 (e : CyclePermEnv) (orig : Fin e.len → ItemTuple)
    (π : Equiv.Perm (Fin e.len)) (st : CyclePermState) (mem : ℕ → ℕ) : Prop where
  start_lt : st.start < e.len
  cur_lt : st.cur < e.len
  k_eq : st.k = st.start
  done_start : readItemDone e.buf mem (e.lo + st.start) = 0
  done_cur : readItemDone e.buf mem (e.lo + st.cur) = 0
  saved_eq : st.saved = orig (π.symm ⟨st.cur, cur_lt⟩)
  saved_lt : st.saved.ltPow e.buf.fieldBits
  clos : ∀ j : Fin e.len,
    (j = ⟨st.cur, cur_lt⟩ ∨ readItemDone e.buf mem (e.lo + j.val) = 1) ↔
      (π.symm j = ⟨st.start, start_lt⟩ ∨ readItemDone e.buf mem (e.lo + (π.symm j).val) = 1)

private structure CyclePermInv (e : CyclePermEnv) (orig : Fin e.len → ItemTuple)
    (π : Equiv.Perm (Fin e.len)) (st : CyclePermState) (mem : ℕ → ℕ) : Prop where
  mode_ok : st.mode = 0 ∨ st.mode = 1
  k_le : st.k ≤ e.len
  done_lt_k : ∀ j : Fin e.len, j.val < st.k → readItemDone e.buf mem (e.lo + j.val) = 1
  done_one_eq : ∀ j : Fin e.len, readItemDone e.buf mem (e.lo + j.val) = 1 →
    readItemTuple e.buf mem (e.lo + j.val) = orig (π.symm j)
  done_zero_eq : ∀ j : Fin e.len, readItemDone e.buf mem (e.lo + j.val) = 0 →
    readItemTuple e.buf mem (e.lo + j.val) = orig j
  mode0_inv : st.mode = 0 → ∀ j : Fin e.len,
    readItemDone e.buf mem (e.lo + j.val) = 1 ↔
      readItemDone e.buf mem (e.lo + (π.symm j).val) = 1
  mode1_inv : st.mode = 1 → CyclePermMode1 e orig π st mem

private def doneCard (e : CyclePermEnv) (mem : ℕ → ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin e.len)).filter
    fun j => readItemDone e.buf mem (e.lo + j.val) = 1).card

private def cyclePermPot (e : CyclePermEnv) (st : CyclePermState) (mem : ℕ → ℕ) : ℕ :=
  st.k + (if st.mode = 1 then 1 else 0) + 2 * doneCard e mem

private theorem cyclePermPot_mode0 {e : CyclePermEnv} {st : CyclePermState} {mem : ℕ → ℕ}
    (hm : st.mode = 0) : cyclePermPot e st mem = st.k + 2 * doneCard e mem := by
  dsimp only [cyclePermPot]
  rw [hm]
  simp only [Nat.zero_ne_one, ↓reduceIte, Nat.add_zero]

private theorem cyclePermPot_mode1 {e : CyclePermEnv} {st : CyclePermState} {mem : ℕ → ℕ}
    (hm : st.mode = 1) : cyclePermPot e st mem = st.k + 1 + 2 * doneCard e mem := by
  dsimp only [cyclePermPot]
  rw [hm]
  simp only [↓reduceIte]

private theorem card_lt_len_of_zero {e : CyclePermEnv} {mem : ℕ → ℕ} {j : Fin e.len}
    (hj0 : readItemDone e.buf mem (e.lo + j.val) = 0) :
    doneCard e mem < e.len :=
  (Finset.card_lt_card
    (Finset.filter_ssubset.mpr ⟨j, Finset.mem_univ j, by omega⟩)).trans_eq
    (Finset.card_fin e.len)

private theorem done_insert_iff {e : CyclePermEnv} {mem mem' : ℕ → ℕ} {cur : Fin e.len}
    (hdone_cur : readItemDone e.buf mem' (e.lo + cur.val) = 1)
    (hdone_ne : ∀ j : Fin e.len, j ≠ cur →
      readItemDone e.buf mem' (e.lo + j.val) = readItemDone e.buf mem (e.lo + j.val))
    (x : Fin e.len) :
    readItemDone e.buf mem' (e.lo + x.val) = 1 ↔
      (x = cur ∨ readItemDone e.buf mem (e.lo + x.val) = 1) := by
  rcases eq_or_ne x cur with rfl | hne
  · exact ⟨fun _ => Or.inl rfl, fun _ => hdone_cur⟩
  · rw [hdone_ne x hne]
    exact ⟨fun h => Or.inr h, fun h => h.elim (fun h => absurd h hne) id⟩

private theorem card_filter_insert_done {e : CyclePermEnv} {mem mem' : ℕ → ℕ}
    {cur : Fin e.len}
    (h0 : readItemDone e.buf mem (e.lo + cur.val) = 0)
    (h1 : readItemDone e.buf mem' (e.lo + cur.val) = 1)
    (hne : ∀ j : Fin e.len, j ≠ cur →
      readItemDone e.buf mem' (e.lo + j.val) = readItemDone e.buf mem (e.lo + j.val)) :
    doneCard e mem' = doneCard e mem + 1 := by
  have heq : (Finset.univ.filter fun j : Fin e.len =>
        readItemDone e.buf mem' (e.lo + j.val) = 1) =
      insert cur (Finset.univ.filter fun j : Fin e.len =>
        readItemDone e.buf mem (e.lo + j.val) = 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact done_insert_iff h1 hne j
  have hnot : cur ∉ Finset.univ.filter fun j : Fin e.len =>
      readItemDone e.buf mem (e.lo + j.val) = 1 := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  dsimp only [doneCard]
  rw [heq, Finset.card_insert_of_notMem hnot]

private theorem cyclePermInv_done_step {e : CyclePermEnv} {orig : Fin e.len → ItemTuple}
    {π : Equiv.Perm (Fin e.len)} {mem mem' : ℕ → ℕ} {cur : Fin e.len}
    (hd1 : ∀ j : Fin e.len, readItemDone e.buf mem (e.lo + j.val) = 1 →
      readItemTuple e.buf mem (e.lo + j.val) = orig (π.symm j))
    (hd0 : ∀ j : Fin e.len, readItemDone e.buf mem (e.lo + j.val) = 0 →
      readItemTuple e.buf mem (e.lo + j.val) = orig j)
    (hread_cur : readItemTuple e.buf mem' (e.lo + cur.val) = orig (π.symm cur))
    (hdone_cur : readItemDone e.buf mem' (e.lo + cur.val) = 1)
    (hne_cur : ∀ j : Fin e.len, j ≠ cur →
      readItemTuple e.buf mem' (e.lo + j.val) = readItemTuple e.buf mem (e.lo + j.val) ∧
      readItemDone e.buf mem' (e.lo + j.val) = readItemDone e.buf mem (e.lo + j.val)) :
    (∀ j : Fin e.len, readItemDone e.buf mem' (e.lo + j.val) = 1 →
      readItemTuple e.buf mem' (e.lo + j.val) = orig (π.symm j)) ∧
    (∀ j : Fin e.len, readItemDone e.buf mem' (e.lo + j.val) = 0 →
      readItemTuple e.buf mem' (e.lo + j.val) = orig j) := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · rcases eq_or_ne j cur with rfl | hne
    · exact hread_cur
    · rw [(hne_cur j hne).1]
      rw [(hne_cur j hne).2] at hj
      exact hd1 j hj
  · rcases eq_or_ne j cur with rfl | hne
    · exact absurd (hdone_cur.symm.trans hj) (by decide)
    · rw [(hne_cur j hne).1]
      rw [(hne_cur j hne).2] at hj
      exact hd0 j hj

private theorem mode0_enter_inv {e : CyclePermEnv} {orig : Fin e.len → ItemTuple}
    {π : Equiv.Perm (Fin e.len)} {st : CyclePermState} {s : Memory.State}
    (hm : st.mode = 0) (hk : st.k < e.len)
    (hinv : CyclePermInv e orig π st s.mem)
    (hd_zero : readItemDone e.buf s.mem (e.lo + st.k) = 0) :
    let nxt := (π ⟨st.k, hk⟩).val
    let sv := readItemTuple e.buf s.mem (e.lo + st.k)
    CyclePermInv e orig π ⟨1, st.k, st.k, nxt, sv⟩ s.mem ∧
    cyclePermPot e st s.mem + 1 ≤ cyclePermPot e ⟨1, st.k, st.k, nxt, sv⟩ s.mem := by
  have hlt_len : (π ⟨st.k, hk⟩).val < e.len := (π ⟨st.k, hk⟩).isLt
  have hsymm_nxt : π.symm (π ⟨st.k, hk⟩) = ⟨st.k, hk⟩ := π.symm_apply_apply _
  have hd_nxt : readItemDone e.buf s.mem (e.lo + (π ⟨st.k, hk⟩).val) = 0 := by
    have hlt2 := readItemDone_lt_two e.buf s.mem (e.lo + (π ⟨st.k, hk⟩).val)
    have hc := hinv.mode0_inv hm (π ⟨st.k, hk⟩)
    rw [hsymm_nxt] at hc
    have hne1 : readItemDone e.buf s.mem (e.lo + (π ⟨st.k, hk⟩).val) ≠ 1 :=
      fun h => absurd ((hc.mp h).symm.trans hd_zero) Nat.one_ne_zero
    omega
  refine ⟨⟨Or.inr rfl, hk.le, hinv.done_lt_k, hinv.done_one_eq, hinv.done_zero_eq,
      fun h => absurd h Nat.one_ne_zero,
      fun _ => ⟨hk, hlt_len, rfl, hd_zero, hd_nxt, ?_, readItemTuple_ltPow _ _ _, fun j => ?_⟩⟩,
      ?_⟩
  · rw [hsymm_nxt]
    exact hinv.done_zero_eq ⟨st.k, hk⟩ hd_zero
  · have heq_j : (j = π ⟨st.k, hk⟩) ↔ (π.symm j = ⟨st.k, hk⟩) :=
      (Equiv.symm_apply_eq π).symm
    have hce := hinv.mode0_inv hm j
    tauto
  · rw [cyclePermPot_mode0 hm, cyclePermPot_mode1 rfl]
    dsimp only
    omega

private theorem tgt_read_eq {w totalBits i : ℕ} {e : CyclePermEnv}
    {s₀ s : Memory.State} {π : Equiv.Perm (Fin e.len)}
    (hew : e.buf.w = w) (hpb1 : 1 ≤ e.ptrBits)
    (htbd : e.tgtBitOff + e.len * e.ptrBits ≤ totalBits)
    (hdisj_tgt : e.tgtBitOff + e.len * e.ptrBits ≤ itemSlotBitOff e.buf e.lo ∨
      itemSlotBitOff e.buf (e.lo + e.len) ≤ e.tgtBitOff)
    (htgt : ∀ j : Fin e.len,
      readBitsAt e.buf.streamBase (e.tgtBitOff + j.val * e.ptrBits) e.ptrBits w s₀.mem =
        (π j).val)
    (hdisj_s : SliceEq e.buf e.lo e.len w s.mem s₀.mem) (hi : i < e.len) :
    readBitsAt e.buf.streamBase (e.tgtBitOff + i * e.ptrBits) e.ptrBits e.buf.w s.mem =
      (π ⟨i, hi⟩).val := by
  have ⟨_, htgt_hi⟩ := tgt_idx_bounds hpb1 htbd hi
  rw [hew, hdisj_s _ _ (hdisj_tgt.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))]
  exact htgt ⟨i, hi⟩

private theorem cyclePermStep_mode0_framed {w totalBits cap : ℕ} {e : CyclePermEnv}
    {st : CyclePermState} {s₀ s : Memory.State} {orig : Fin e.len → ItemTuple}
    {π : Equiv.Perm (Fin e.len)}
    (hv : ItemBufValid w totalBits cap e.buf s₀) (hlolen : e.lo + e.len ≤ cap)
    (hpb1 : 1 ≤ e.ptrBits)
    (htbd : e.tgtBitOff + e.len * e.ptrBits ≤ totalBits)
    (hdisj_tgt : e.tgtBitOff + e.len * e.ptrBits ≤ itemSlotBitOff e.buf e.lo ∨
      itemSlotBitOff e.buf (e.lo + e.len) ≤ e.tgtBitOff)
    (htgt : ∀ i : Fin e.len,
      readBitsAt e.buf.streamBase (e.tgtBitOff + i.val * e.ptrBits) e.ptrBits w s₀.mem =
        (π i).val)
    (hsfr : s.frontier = s₀.frontier) (hwf : Memory.WellFormed w s)
    (hdisj_s : SliceEq e.buf e.lo e.len w s.mem s₀.mem)
    (hm : st.mode = 0) (hk : st.k < e.len) (hinv : CyclePermInv e orig π st s.mem) :
    Memory.FramedTriple w s (cyclePermStepProg (e, st)) 42
      (Set.Ico e.buf.streamBase (e.buf.streamBase + packedWords totalBits 1 w)) fun st' s' =>
        CyclePermInv e orig π st' s'.mem ∧ s'.frontier = s₀.frontier ∧
        Memory.WellFormed w s' ∧
        SliceEq e.buf e.lo e.len w s'.mem s₀.mem ∧
        cyclePermPot e st s.mem + 1 ≤ cyclePermPot e st' s'.mem := by
  obtain ⟨hew, hfb1, hfbw, hst, hbd, _, hfr⟩ := hv
  have hw : 0 < w := by omega
  have hfr' : e.buf.streamBase + packedWords totalBits 1 w ≤ s.frontier := hsfr.symm ▸ hfr
  obtain ⟨hbd_k, hdone_k, _, _, _, _⟩ := itemBuf_idx_bounds hst hbd hlolen hk
  obtain ⟨htgt_k, _⟩ := tgt_idx_bounds hpb1 htbd hk
  have hnxt_eq := tgt_read_eq hew hpb1 htbd hdisj_tgt htgt hdisj_s hk
  unfold cyclePermStepProg
  simp only [hm, hk, ↓reduceIte]
  have h1 := readBitsAt_e_ft (width := 1) hew hw hdone_k hfr'
  have h2 := readBitsAt_e_ft (width := e.ptrBits) hew hw htgt_k hfr'
  have h4 := readItemTupleGenProg_framedTriple (idx := e.lo + st.k) hew hw hst hbd_k hfr'
  framed_walk [hnxt_eq, eq_true (π ⟨st.k, hk⟩).isLt]
  · refine ⟨⟨Or.inl rfl, hk, fun j hj => ?_, hinv.done_one_eq, hinv.done_zero_eq,
        fun _ => hinv.mode0_inv hm, fun h => absurd h Nat.zero_ne_one⟩,
      hsfr, hwf, hdisj_s, ?_⟩
    · exact (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (hinv.done_lt_k j)
        fun hjeq => (Fin.ext hjeq : j = ⟨st.k, hk⟩) ▸ ‹_›
    · rw [cyclePermPot_mode0 hm, cyclePermPot_mode0 rfl]
      dsimp only
      omega
  · have hlt2 := readItemDone_lt_two e.buf s.mem (e.lo + st.k)
    have hd0 : readItemDone e.buf s.mem (e.lo + st.k) = 0 := by
      dsimp only [readItemDone] at hlt2 ⊢
      omega
    obtain ⟨hinv', hpot'⟩ := mode0_enter_inv hm hk hinv hd0
    exact ⟨hinv', hsfr, hwf, hdisj_s, hpot'⟩

private theorem mode1_done_ne {e : CyclePermEnv} {s s₂ : Memory.State} {cur : Fin e.len}
    (hne_cur : ∀ idx, idx ≠ e.lo + cur.val →
      readItemTuple e.buf s₂.mem idx = readItemTuple e.buf s.mem idx ∧
      readItemDone e.buf s₂.mem idx = readItemDone e.buf s.mem idx) :
    ∀ j : Fin e.len, j ≠ cur →
      readItemDone e.buf s₂.mem (e.lo + j.val) = readItemDone e.buf s.mem (e.lo + j.val) :=
  fun j hj => (hne_cur (e.lo + j.val) fun h => hj (Fin.ext (Nat.add_left_cancel h))).2

private theorem mode1_done_step_of_ne {e : CyclePermEnv} {orig : Fin e.len → ItemTuple}
    {π : Equiv.Perm (Fin e.len)} {st : CyclePermState} {s s₂ : Memory.State} {cur : Fin e.len}
    (hinv : CyclePermInv e orig π st s.mem)
    (hread_cur : readItemTuple e.buf s₂.mem (e.lo + cur.val) = orig (π.symm cur))
    (hdone_cur : readItemDone e.buf s₂.mem (e.lo + cur.val) = 1)
    (hne_cur : ∀ idx, idx ≠ e.lo + cur.val →
      readItemTuple e.buf s₂.mem idx = readItemTuple e.buf s.mem idx ∧
      readItemDone e.buf s₂.mem idx = readItemDone e.buf s.mem idx) :
    (∀ j : Fin e.len, readItemDone e.buf s₂.mem (e.lo + j.val) = 1 →
      readItemTuple e.buf s₂.mem (e.lo + j.val) = orig (π.symm j)) ∧
    (∀ j : Fin e.len, readItemDone e.buf s₂.mem (e.lo + j.val) = 0 →
      readItemTuple e.buf s₂.mem (e.lo + j.val) = orig j) :=
  cyclePermInv_done_step hinv.done_one_eq hinv.done_zero_eq hread_cur hdone_cur
    fun j hj => hne_cur (e.lo + j.val) fun h => hj (Fin.ext (Nat.add_left_cancel h))

private theorem mode1_doneCard_step {e : CyclePermEnv} {s s₂ : Memory.State} {cur : Fin e.len}
    (hd_cur : readItemDone e.buf s.mem (e.lo + cur.val) = 0)
    (hdone_cur : readItemDone e.buf s₂.mem (e.lo + cur.val) = 1)
    (hne_cur : ∀ idx, idx ≠ e.lo + cur.val →
      readItemTuple e.buf s₂.mem idx = readItemTuple e.buf s.mem idx ∧
      readItemDone e.buf s₂.mem idx = readItemDone e.buf s.mem idx) :
    doneCard e s₂.mem = doneCard e s.mem + 1 :=
  card_filter_insert_done hd_cur hdone_cur (mode1_done_ne hne_cur)

private theorem mode1_close_inv {e : CyclePermEnv} {orig : Fin e.len → ItemTuple}
    {π : Equiv.Perm (Fin e.len)} {st : CyclePermState} {s s₂ : Memory.State}
    {tmp : ItemTuple}
    (hinv : CyclePermInv e orig π st s.mem) (hm1 : CyclePermMode1 e orig π st s.mem)
    (hread_cur : readItemTuple e.buf s₂.mem (e.lo + st.cur) = st.saved)
    (hdone_cur : readItemDone e.buf s₂.mem (e.lo + st.cur) = 1)
    (hne_cur : ∀ idx, idx ≠ e.lo + st.cur →
      readItemTuple e.buf s₂.mem idx = readItemTuple e.buf s.mem idx ∧
      readItemDone e.buf s₂.mem idx = readItemDone e.buf s.mem idx)
    (hcs : st.cur = st.start) :
    CyclePermInv e orig π ⟨0, st.start + 1, st.start, st.cur, tmp⟩ s₂.mem := by
  obtain ⟨hs, hc, hk_eq, _, _, hsaved, _, hclos⟩ := hm1
  have hdone_ne := mode1_done_ne (cur := ⟨st.cur, hc⟩) hne_cur
  obtain ⟨hd1', hd0'⟩ := mode1_done_step_of_ne (cur := ⟨st.cur, hc⟩)
    hinv (hread_cur.trans hsaved) hdone_cur hne_cur
  refine ⟨Or.inl rfl, hs, fun j hj => ?_, hd1', hd0', fun _ j => ?_,
      fun h => absurd h Nat.zero_ne_one⟩
  · rcases eq_or_ne j ⟨st.cur, hc⟩ with rfl | hne
    · exact hdone_cur
    · have hne_s : j.val ≠ st.start := fun hv => hne (Fin.ext (hv.trans hcs.symm))
      rw [hdone_ne j hne]
      exact hinv.done_lt_k j
        (lt_of_lt_of_le (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hne_s) hk_eq.ge)
  · have hL := done_insert_iff (cur := ⟨st.cur, hc⟩) hdone_cur hdone_ne j
    have hR := done_insert_iff (cur := ⟨st.cur, hc⟩) hdone_cur hdone_ne (π.symm j)
    have hcur_eq : (⟨st.cur, hc⟩ : Fin e.len) = ⟨st.start, hs⟩ := Fin.ext hcs
    rw [hcur_eq] at hR
    exact hL.trans ((hclos j).trans hR.symm)

private theorem mode1_cont_inv {e : CyclePermEnv} {orig : Fin e.len → ItemTuple}
    {π : Equiv.Perm (Fin e.len)} {st : CyclePermState} {s s₂ : Memory.State}
    {tmp : ItemTuple}
    (hinv : CyclePermInv e orig π st s.mem) (hm1 : CyclePermMode1 e orig π st s.mem)
    (htmp : tmp = readItemTuple e.buf s.mem (e.lo + st.cur))
    (hread_cur : readItemTuple e.buf s₂.mem (e.lo + st.cur) = st.saved)
    (hdone_cur : readItemDone e.buf s₂.mem (e.lo + st.cur) = 1)
    (hne_cur : ∀ idx, idx ≠ e.lo + st.cur →
      readItemTuple e.buf s₂.mem idx = readItemTuple e.buf s.mem idx ∧
      readItemDone e.buf s₂.mem idx = readItemDone e.buf s.mem idx)
    (hcs : st.cur ≠ st.start) :
    let nxt := (π ⟨st.cur, hm1.cur_lt⟩).val
    CyclePermInv e orig π ⟨1, st.k, st.start, nxt, tmp⟩ s₂.mem := by
  obtain ⟨hs, hc, hk_eq, hd_start, hd_cur, hsaved, _, hclos⟩ := hm1
  have hlt_len : (π ⟨st.cur, hc⟩).val < e.len := (π ⟨st.cur, hc⟩).isLt
  have hsymm_nxt : π.symm (π ⟨st.cur, hc⟩) = ⟨st.cur, hc⟩ := π.symm_apply_apply _
  have hne_start : (⟨st.start, hs⟩ : Fin e.len) ≠ ⟨st.cur, hc⟩ :=
    fun h => hcs (congrArg Fin.val h).symm
  have hdone_ne := mode1_done_ne (cur := ⟨st.cur, hc⟩) hne_cur
  obtain ⟨hd1', hd0'⟩ := mode1_done_step_of_ne (cur := ⟨st.cur, hc⟩)
    hinv (hread_cur.trans hsaved) hdone_cur hne_cur
  have hd_nxt2 : readItemDone e.buf s₂.mem (e.lo + (π ⟨st.cur, hc⟩).val) = 0 := by
    have hfalse : ¬(π.symm (π ⟨st.cur, hc⟩) = ⟨st.start, hs⟩ ∨
        readItemDone e.buf s.mem (e.lo + (π.symm (π ⟨st.cur, hc⟩)).val) = 1) := by
      rw [hsymm_nxt]
      rintro (h | h)
      · exact hne_start h.symm
      · exact absurd (hd_cur.symm.trans h) Nat.zero_ne_one
    have hc2 := (hclos (π ⟨st.cur, hc⟩)).not.mpr hfalse
    have hne_cur2 : π ⟨st.cur, hc⟩ ≠ ⟨st.cur, hc⟩ := fun h => hc2 (Or.inl h)
    have hlt2 := readItemDone_lt_two e.buf s.mem (e.lo + (π ⟨st.cur, hc⟩).val)
    have hne1 : readItemDone e.buf s.mem (e.lo + (π ⟨st.cur, hc⟩).val) ≠ 1 :=
      fun h => hc2 (Or.inr h)
    rw [hdone_ne (π ⟨st.cur, hc⟩) hne_cur2]
    omega
  refine ⟨Or.inr rfl, hinv.k_le, fun j hj => ?_, hd1', hd0',
      fun h => absurd h Nat.one_ne_zero, fun _ => ?_⟩
  · have hne : j ≠ ⟨st.cur, hc⟩ := fun h =>
      absurd ((h ▸ hinv.done_lt_k j hj).symm.trans hd_cur) Nat.one_ne_zero
    rw [hdone_ne j hne]
    exact hinv.done_lt_k j hj
  · refine ⟨hs, hlt_len, hk_eq, ?_, hd_nxt2, ?_, htmp.symm ▸ readItemTuple_ltPow _ _ _,
        fun j => ?_⟩
    · rw [hdone_ne ⟨st.start, hs⟩ hne_start]
      exact hd_start
    · rw [htmp, hsymm_nxt]
      exact hinv.done_zero_eq ⟨st.cur, hc⟩ hd_cur
    · rw [← Equiv.symm_apply_eq π,
        done_insert_iff (cur := ⟨st.cur, hc⟩) hdone_cur hdone_ne j,
        done_insert_iff (cur := ⟨st.cur, hc⟩) hdone_cur hdone_ne (π.symm j)]
      have hcj := hclos j
      tauto

private theorem cyclePermStep_mode1_framed {w totalBits cap : ℕ} {e : CyclePermEnv}
    {st : CyclePermState} {s₀ s : Memory.State} {orig : Fin e.len → ItemTuple}
    {π : Equiv.Perm (Fin e.len)}
    (hv : ItemBufValid w totalBits cap e.buf s₀) (hlolen : e.lo + e.len ≤ cap)
    (hpb1 : 1 ≤ e.ptrBits)
    (htbd : e.tgtBitOff + e.len * e.ptrBits ≤ totalBits)
    (hdisj_tgt : e.tgtBitOff + e.len * e.ptrBits ≤ itemSlotBitOff e.buf e.lo ∨
      itemSlotBitOff e.buf (e.lo + e.len) ≤ e.tgtBitOff)
    (htgt : ∀ i : Fin e.len,
      readBitsAt e.buf.streamBase (e.tgtBitOff + i.val * e.ptrBits) e.ptrBits w s₀.mem =
        (π i).val)
    (hsfr : s.frontier = s₀.frontier) (hwf : Memory.WellFormed w s)
    (hdisj_s : SliceEq e.buf e.lo e.len w s.mem s₀.mem)
    (hm : st.mode = 1) (hinv : CyclePermInv e orig π st s.mem) :
    Memory.FramedTriple w s (cyclePermStepProg (e, st)) 42
      (Set.Ico e.buf.streamBase (e.buf.streamBase + packedWords totalBits 1 w)) fun st' s' =>
        CyclePermInv e orig π st' s'.mem ∧ s'.frontier = s₀.frontier ∧
        Memory.WellFormed w s' ∧
        SliceEq e.buf e.lo e.len w s'.mem s₀.mem ∧
        cyclePermPot e st s.mem + 1 ≤ cyclePermPot e st' s'.mem := by
  have hv' := hv
  obtain ⟨hew, _, _, hst, hbd, _, hfr⟩ := hv'
  have hw : 0 < w := by omega
  have hm1 := hinv.mode1_inv hm
  obtain ⟨_, hc, hk_eq, _, hd_cur, _, hsaved_lt, _⟩ := hm1
  obtain ⟨hbd_c, _, hlo_b, hhi_b, _, _⟩ := itemBuf_idx_bounds hst hbd hlolen hc
  obtain ⟨htgt_c, _⟩ := tgt_idx_bounds hpb1 htbd hc
  have hrt := readItemTupleGenProg_framedTriple (idx := e.lo + st.cur) hew hw hst
    hbd_c (hsfr.symm ▸ hfr)
  obtain ⟨⟨⟩, s₂, _, _, hmem_eq, _, hfr2, hwf2, hread_cur, hdone_cur, hne_cur, hpres2⟩ :=
    (mode1_mem_step hv hlolen hsfr hwf hc).exists_eq
  have hdisj2 : SliceEq e.buf e.lo e.len w s₂.mem s₀.mem := fun off width hsep => by
    rw [hpres2 off width (hsep.elim (fun h => Or.inl (le_trans h hlo_b))
      (fun h => Or.inr (le_trans hhi_b h)))]
    exact hdisj_s off width hsep
  have hnxt_eq2 := tgt_read_eq hew hpb1 htbd hdisj_tgt htgt hdisj2 hc
  have hrb := readBitsAt_e_ft (pos := e.tgtBitOff + st.cur * e.ptrBits) (width := e.ptrBits)
    hew hw htgt_c (hfr2.symm ▸ hfr)
  have hcard := mode1_doneCard_step (cur := ⟨st.cur, hc⟩) hd_cur hdone_cur hne_cur
  unfold cyclePermStepProg
  simp only [hm, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
  refine FramedTriple.call_eq (c₂ := 30) hrt (Set.empty_subset _) ?_
  rw [← bind_assoc]
  framed_walk [hnxt_eq2, eq_true (π ⟨st.cur, hc⟩).isLt]
  · refine ⟨mode1_close_inv hinv (hinv.mode1_inv hm) (hread_cur hsaved_lt) hdone_cur
        hne_cur ‹_›,
      hfr2, hwf2, hdisj2, ?_⟩
    rw [cyclePermPot_mode1 hm, hk_eq, cyclePermPot_mode0 rfl, hcard]
    dsimp only
    omega
  · refine ⟨mode1_cont_inv hinv (hinv.mode1_inv hm) rfl (hread_cur hsaved_lt) hdone_cur
        hne_cur ‹_›,
      hfr2, hwf2, hdisj2, ?_⟩
    rw [cyclePermPot_mode1 hm, cyclePermPot_mode1 rfl, hcard]
    dsimp only
    omega

private theorem cyclePermStep_framed {w totalBits cap : ℕ} {e : CyclePermEnv}
    {st : CyclePermState} {s₀ s : Memory.State} {orig : Fin e.len → ItemTuple}
    {π : Equiv.Perm (Fin e.len)}
    (hv : ItemBufValid w totalBits cap e.buf s₀) (hlen : 0 < e.len)
    (hlolen : e.lo + e.len ≤ cap) (hpb1 : 1 ≤ e.ptrBits)
    (htbd : e.tgtBitOff + e.len * e.ptrBits ≤ totalBits)
    (hdisj_tgt : e.tgtBitOff + e.len * e.ptrBits ≤ itemSlotBitOff e.buf e.lo ∨
      itemSlotBitOff e.buf (e.lo + e.len) ≤ e.tgtBitOff)
    (htgt : ∀ i : Fin e.len,
      readBitsAt e.buf.streamBase (e.tgtBitOff + i.val * e.ptrBits) e.ptrBits w s₀.mem =
        (π i).val)
    (hsfr : s.frontier = s₀.frontier) (hwf : Memory.WellFormed w s)
    (hdisj_s : SliceEq e.buf e.lo e.len w s.mem s₀.mem)
    (hinv : CyclePermInv e orig π st s.mem) :
    Memory.FramedTriple w s (cyclePermStepProg (e, st)) 42
      (Set.Ico e.buf.streamBase (e.buf.streamBase + packedWords totalBits 1 w)) fun st' s' =>
        CyclePermInv e orig π st' s'.mem ∧ s'.frontier = s₀.frontier ∧
        Memory.WellFormed w s' ∧
        SliceEq e.buf e.lo e.len w s'.mem s₀.mem ∧
        ((¬(st.mode = 0 ∧ st.k = e.len) →
            cyclePermPot e st s.mem + 1 ≤ cyclePermPot e st' s'.mem) ∧
          ((st.mode = 0 ∧ st.k = e.len) → st'.mode = 0 ∧ st'.k = e.len)) := by
  rcases hinv.mode_ok with hm | hm
  · by_cases hk : st.k < e.len
    · exact (cyclePermStep_mode0_framed hv hlolen hpb1 htbd hdisj_tgt htgt hsfr hwf hdisj_s
        hm hk hinv).mono le_rfl fun _ _ ⟨h1, h2, h3, h4, h5⟩ =>
          ⟨h1, h2, h3, h4, fun _ => h5, fun hd => absurd hd.2 (by omega)⟩
    · have hk_le := hinv.k_le
      have hkeq : st.k = e.len := by omega
      have htb := hv.totalBits_pos hlolen hlen
      obtain ⟨hew, _, _, _, _, _, hfr⟩ := hv
      have hw : 0 < w := by omega
      have h0 := readBitsAt_e_ft (pos := 0) (width := 1) hew hw htb (hsfr.symm ▸ hfr)
      unfold cyclePermStepProg
      simp only [hm, hk, ↓reduceIte]
      framed_triple
      exact ⟨hinv, hsfr, hwf, hdisj_s, fun h => absurd ⟨trivial, hkeq⟩ h, fun _ => ⟨hm, hkeq⟩⟩
  · exact (cyclePermStep_mode1_framed hv hlolen hpb1 htbd hdisj_tgt htgt hsfr hwf hdisj_s
      hm hinv).mono le_rfl fun _ _ ⟨h1, h2, h3, h4, h5⟩ =>
        ⟨h1, h2, h3, h4, fun _ => h5, fun hd => absurd (hm.symm.trans hd.1) Nat.one_ne_zero⟩

private theorem cyclePermInv_init {e : CyclePermEnv} {orig : Fin e.len → ItemTuple}
    {π : Equiv.Perm (Fin e.len)} {s₀ s₁ : Memory.State}
    (hdone1 : ∀ j < e.len, readItemDone e.buf s₁.mem (e.lo + j) = 0)
    (htup1 : ∀ idx, readItemTuple e.buf s₁.mem idx = readItemTuple e.buf s₀.mem idx)
    (horig : orig = fun i => readItemTuple e.buf s₀.mem (e.lo + i.val)) :
    CyclePermInv e orig π ⟨0, 0, 0, 0, ⟨0, 0, 0, 0, 0, 0⟩⟩ s₁.mem := by
  subst horig
  have hdone_inv : ∀ j : Fin e.len, readItemDone e.buf s₁.mem (e.lo + j.val) = 0 :=
    fun j => hdone1 j.val j.isLt
  refine ⟨Or.inl rfl, Nat.zero_le _,
    fun _ h => absurd h (Nat.not_lt_zero _),
    fun j hj => absurd (hj.symm.trans (hdone_inv j)) Nat.one_ne_zero,
    fun j _ => htup1 (e.lo + j.val),
    fun _ j => by simp only [hdone_inv j, hdone_inv (π.symm j)],
    fun h => absurd h Nat.zero_ne_one⟩

private theorem cyclePermInv_done_of_pot {e : CyclePermEnv} {orig : Fin e.len → ItemTuple}
    {π : Equiv.Perm (Fin e.len)} {st : CyclePermState} {mem : ℕ → ℕ}
    (hinv : CyclePermInv e orig π st mem)
    (hpot : 3 * e.len ≤ cyclePermPot e st mem ∨ (st.mode = 0 ∧ st.k = e.len)) :
    st.mode = 0 ∧ st.k = e.len := by
  have hk_le := hinv.k_le
  rcases hpot with hle | hdone
  · have hcl : doneCard e mem ≤ e.len :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_fin e.len)
    rcases hinv.mode_ok with hm | hm
    · rw [cyclePermPot_mode0 hm] at hle
      exact ⟨hm, by omega⟩
    · have hm1 := hinv.mode1_inv hm
      have hlt := card_lt_len_of_zero (e := e) (mem := mem) (j := ⟨st.start, hm1.start_lt⟩)
        hm1.done_start
      rw [cyclePermPot_mode1 hm] at hle
      omega
  · exact hdone

/-- Framed execution specification for `cyclePermItemsGenProg` under any
`π : Equiv.Perm (Fin e.len)` (`cost ≤ 130 * e.len`). -/
theorem cyclePermItemsGenProg_framedTriple {w totalBits cap : ℕ} {e : CyclePermEnv}
    {s₀ : Memory.State} (hv : ItemBufValid w totalBits cap e.buf s₀)
    (hwf₀ : Memory.WellFormed w s₀) (hlolen : e.lo + e.len ≤ cap)
    (hpb1 : 1 ≤ e.ptrBits) (hpbw : e.ptrBits ≤ w)
    (htbd : e.tgtBitOff + e.len * e.ptrBits ≤ totalBits)
    (hdisj_tgt : e.tgtBitOff + e.len * e.ptrBits ≤ itemSlotBitOff e.buf e.lo ∨
      itemSlotBitOff e.buf (e.lo + e.len) ≤ e.tgtBitOff)
    (π : Equiv.Perm (Fin e.len))
    (htgt : ∀ i : Fin e.len,
      readBitsAt e.buf.streamBase (e.tgtBitOff + i.val * e.ptrBits) e.ptrBits w s₀.mem =
        (π i).val) :
    let orig : Fin e.len → ItemTuple := fun i => readItemTuple e.buf s₀.mem (e.lo + i.val)
    CyclePermItemsPre w e s₀ ∧
    Memory.FramedTriple w s₀ (cyclePermItemsGenProg e) (130 * e.len)
      (Set.Ico e.buf.streamBase (e.buf.streamBase + packedWords totalBits 1 w)) fun _ s' =>
        s'.frontier = s₀.frontier ∧ Memory.WellFormed w s' ∧
        (∀ i : Fin e.len, readItemTuple e.buf s'.mem (e.lo + (π i).val) = orig i) ∧
        (∀ off width,
          (off + width ≤ itemSlotBitOff e.buf e.lo ∨
            itemSlotBitOff e.buf (e.lo + e.len) ≤ off) →
          readBitsAt e.buf.streamBase off width w s'.mem =
            readBitsAt e.buf.streamBase off width w s₀.mem) := by
  intro orig
  refine ⟨⟨totalBits, cap, hv, hlolen, hpb1, hpbw, htbd⟩, ?_⟩
  obtain ⟨_, hzero_ft⟩ := zeroDoneLoop_framed hv hwf₀ hlolen
  obtain ⟨⟨⟩, s₁, _, _, hz_eq, _, hfr1, hwf1, hdone1, htup1, hdisj1⟩ := hzero_ft.exists_eq
  let inv (m : ℕ) (st : CyclePermState) (s : Memory.State) : Prop :=
    CyclePermInv e orig π st s.mem ∧ s.frontier = s₀.frontier ∧
    Memory.WellFormed w s ∧
    SliceEq e.buf e.lo e.len w s.mem s₀.mem ∧
    (m ≤ cyclePermPot e st s.mem ∨ (st.mode = 0 ∧ st.k = e.len))
  have hinv1 : inv 0 ⟨0, 0, 0, 0, ⟨0, 0, 0, 0, 0, 0⟩⟩ s₁ :=
    ⟨cyclePermInv_init hdone1 htup1 rfl, hfr1, hwf1, hdisj1, Or.inl (Nat.zero_le _)⟩
  have hloop := Memory.FramedTriple.iterate (safe := fun _ _ _ => True) (c := 42) (n := 3 * e.len)
    (Q := fun _ s' =>
      s'.frontier = s₀.frontier ∧ Memory.WellFormed w s' ∧
      (∀ i : Fin e.len, readItemTuple e.buf s'.mem (e.lo + (π i).val) = orig i) ∧
      SliceEq e.buf e.lo e.len w s'.mem s₀.mem)
    (S := Set.Ico e.buf.streamBase (e.buf.streamBase + packedWords totalBits 1 w))
    inv hinv1
    (fun m hm st s ⟨hinv_st, hfr_st, hwf_st, hdisj_st, hpot_st⟩ _ => by
      have hlen : 0 < e.len := by omega
      refine ⟨trivial, (cyclePermStep_framed hv hlen hlolen hpb1 htbd hdisj_tgt htgt hfr_st
        hwf_st hdisj_st hinv_st).mono le_rfl fun st' s' ⟨h1, h2, h3, h4, h5⟩ =>
          ⟨h1, h2, h3, h4, ?_⟩⟩
      by_cases hdone_st : st.mode = 0 ∧ st.k = e.len
      · exact Or.inr (h5.2 hdone_st)
      · have hinc := h5.1 hdone_st
        have hm_le := hpot_st.resolve_right hdone_st
        exact Or.inl (by omega))
    fun st s ⟨hinv_s, hfr_s, hwf_s, hdisj_s, hpot_s⟩ _ => by
      have hfin := cyclePermInv_done_of_pot hinv_s hpot_s
      refine ⟨hfr_s, hwf_s, fun i => ?_, hdisj_s⟩
      have hd1 := hinv_s.done_lt_k (π i) (lt_of_lt_of_eq (π i).isLt hfin.2.symm)
      simpa only [Equiv.symm_apply_apply] using hinv_s.done_one_eq (π i) hd1
  obtain ⟨st₂, s₂, _, _, hloop_eq, _, hq₂⟩ := hloop.2.exists_eq
  unfold cyclePermItemsGenProg
  framed_walk
  exact hq₂

private example :
    let buf : ItemBufEnv :=
      { w := 8, streamBase := 0, itemsBitOff := 2, fieldBits := 1, stride := 7 }
    let e : CyclePermEnv :=
      { buf := buf, tgtBitOff := 0, ptrBits := 1, lo := 0, len := 2 }
    let s₀ : Memory.State := { mem := fun a => if a = 0 then 5 else 0, frontier := 4 }
    CyclePermItemsPre 8 e s₀ ∧
    Memory.FramedTriple 8 s₀ (cyclePermItemsGenProg e) 260 (Set.Ico 0 4) fun _ s' =>
      readItemTuple buf s'.mem 1 = readItemTuple buf s₀.mem 0 ∧
      readItemTuple buf s'.mem 0 = readItemTuple buf s₀.mem 1 := by
  intro buf e s₀
  have hpw : packedWords 16 1 8 = 4 := by decide
  have hv : ItemBufValid 8 16 2 buf s₀ :=
    ⟨rfl, by decide, by decide, rfl, by decide, by decide, by rw [hpw]⟩
  have hwf : Memory.WellFormed 8 s₀ := ⟨by decide, fun a => by
    dsimp only [s₀]
    split_ifs <;> decide⟩
  have htgt : ∀ i : Fin 2,
      readBitsAt 0 (0 + i.val * 1) 1 8 s₀.mem = (Equiv.swap (0 : Fin 2) 1 i).val := by
    intro i
    fin_cases i <;> decide
  obtain ⟨hpre, hft⟩ := cyclePermItemsGenProg_framedTriple (e := e) hv hwf (by decide) (by decide)
    (by decide) (by decide) (Or.inl (by decide)) (Equiv.swap 0 1) htgt
  refine ⟨hpre, ?_⟩
  rw [hpw] at hft
  exact hft.mono (by decide) fun _ _ ⟨_, _, hp, _⟩ =>
    ⟨by simpa only [e, Nat.zero_add, Equiv.swap_apply_left, Fin.val_zero, Fin.val_one] using hp 0,
     by simpa only [e, Nat.zero_add, Equiv.swap_apply_right, Fin.val_zero, Fin.val_one] using hp 1⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample
