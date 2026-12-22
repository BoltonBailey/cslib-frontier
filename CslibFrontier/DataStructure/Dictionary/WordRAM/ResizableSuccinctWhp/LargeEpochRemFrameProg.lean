/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochBpOpsProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochBufOpsProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochTierProg
import CslibFrontier.Tactic.WramOmega

/-!
# Large-Epoch Block-Pool Framing, In-Place `BufTrie` Update, and `PoolItemsRefines` Bridges

Intermediate Word-RAM realization layer toward `#5356`
([BenderFarachColtonKuszmaulKuszmaul2024], Sections 5–6) built atop `LargeEpochBpOpsProg`,
`LargeEpochBufOpsProg`, and `LargeEpochTierProg`. Provides the cross-region framing, in-place
active-key `BufTrie` relocation contracts, and bijective `PoolItemsRefines` preservation lemmas
consumed by follow-up large-epoch slot-removal and mutation modules:

* Node-budget slack (`cTab_add_one_mul_le_maxTrieNodes`), pure active-key in-place `bufInsert`
  characterization (`BufInsertActiveProps`, `bufInsert_active_props`), and `FastEpoch`-level
  framed overwrite spec (`FastBufUpdatePost`, `fastBufInsertProg_update_framedTriple`) valid even
  at `tr.itemAlloc = qEpochWhp fl.N`.
* Cross-region `BlockPool` mutation frame (`FastBpModFrame`, `fastBpMod_frame`) preserving
  `FastEpochMeta`, epoch header words (`metaBase`, `metaBase + 1`), all `extractBTreeSlice`s, both
  `BufTrie` representations, and cells outside `OwnsFastAddr`.
* `FastEpoch`-level `Memory.FramedTriple` lifts for `fastBpWriteAtProg`, `fastBpAppendProg`, and
  `fastBpPopBktBackProg` (`FastBpWriteAtPost`, `FastBpAppendPost`, `FastBpPopBktBackPost`).
* Bijective `PoolItemsRefines` preservation across overwrite (`poolRefines_bpWriteAt`), append
  (`poolRefines_bpAppend`), and swap-pop (`poolRefines_bpSwapPop`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.BufInsertActiveProps`: pure
  in-place characterization of `bufInsert` on an already-active key.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastBufUpdatePost`: named
  `FastEpoch`-level postcondition for an active-key `fastBufInsertProg` overwrite.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastBpModFrame`: named
  cross-region preservation bundle for `BlockPool` mutations preserving caller bucket lanes.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastBpWriteAtPost`,
  `FastBpAppendPost`, `FastBpPopBktBackPost`: named `FastEpoch`-level postconditions for
  `fastBpWriteAtProg`, `fastBpAppendProg`, and `fastBpPopBktBackProg`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.cTab_add_one_mul_le_maxTrieNodes`:
  node slack `1 + cTabWhp c * qEpochWhp N + cTabWhp c ≤ maxTrieNodesWhp c N` in the large regime.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.bufInsert_active_props`,
  `fastBufInsertProg_update_framedTriple`: pure in-place `nodeAlloc`/`itemAlloc` and unique-slot
  relocation invariants for active-key `bufInsert`, and `FastEpoch`-level `Memory.FramedTriple` for
  active-key `fastBufInsertProg` overwrites.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastBpMod_frame`,
  `FastBpModFrame.bt_memRep`, `FastBpModFrame.seeds`, `FastBufUpdatePost.bt_memRep`: cross-region
  frame derivation and B+-tree / hash-seed transport bridges.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastBpWriteAtProg_fastFramedTriple`,
  `fastBpAppendProg_fastFramedTriple`, `fastBpPopBktBackProg_fastFramedTriple`: `FastEpoch`-level
  framed specifications for `BlockPool` overwrite, append, and pop-back.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.poolRefines_bpWriteAt`,
  `poolRefines_bpAppend`, `poolRefines_bpSwapPop`: bijective `PoolItemsRefines` preservation
  across overwrite, append, and swap-pop.

## Implementation notes

* Read-only `fastBpOwnerOfZeroProg` is already specified by
  `LargeEpochBpOpsProg.fastBpOwnerOfZeroProg_framedTriple` (`S = ∅`, `t = s₀`), and bucket/slot
  bounds follow immediately from `BlockPoolState.CoreValid.ownerOf_bounds_and_toPhys`, so no
  trivial wrapper is added here.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 5–6][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

open scoped BigOperators

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp
open Cslib.DataStructure.HashFamily Cslib.DataStructure.HashFamily.WordRAM

/-! ## Section 1: Shared Layout Range Helpers & `BufTrie` Active-Key Overwrite -/

/-- In the large regime (`whpThreshold c ≤ N`), a full `qEpochWhp N`-item `BufTrie` with
`nodeAlloc ≤ 1 + cTabWhp c * qEpochWhp N` still has `cTabWhp c` nodes of slack below
`maxTrieNodesWhp c N`. -/
theorem cTab_add_one_mul_le_maxTrieNodes {c N : ℕ} (hth : whpThreshold c ≤ N) :
    1 + cTabWhp c * qEpochWhp N + cTabWhp c ≤ maxTrieNodesWhp c N := by
  have hlog_le : Nat.log 2 N ≤ slabScale N :=
    ((Nat.log_mono_right (le_max_left N 4)).trans (Nat.log_le_clog 2 _)).trans
      (Nat.le_pow_clog Nat.one_lt_two _)
  have hce_le : cEff c + 4 ≤ slabScale N :=
    (cEff_add_four_le_bMinWhp c).trans ((bMinWhp_le_log hth).trans hlog_le)
  have h16_le : 16 ≤ slabScale N ^ 17 :=
    ((by decide : 16 ≤ 2 ^ 17).trans (Nat.pow_le_pow_left (two_le_slabScale N) 17))
  have hc_le_Q : cTabWhp c ≤ qEpochWhp N := by
    calc cTabWhp c ≤ 16 * (cEff c + 4) := by
          unfold cTabWhp
          omega
      _ ≤ slabScale N ^ 17 * slabScale N := Nat.mul_le_mul h16_le hce_le
      _ = qEpochWhp N := by
          rw [qEpochWhp, ← pow_succ]
  have hm_eq : maxTrieNodesWhp c N = cTabWhp c * qEpochWhp N + qEpochWhp N + 2 := by
    unfold maxTrieNodesWhp
    rw [Nat.add_mul, one_mul]
  omega

/-- Pure in-place characterization of `bufInsert` when `mapFn rKey = some (b₀, loc₀)`: preserves
`ValidBufTrie`, leaves `nodeAlloc`, `itemAlloc`, and inactive scan slots unchanged, and updates a
single unique active scan slot `id₀` from `some (b₀, loc₀)` to `some (b, loc)`. -/
structure BufInsertActiveProps (cTab bChar rKey b₀ loc₀ b loc : ℕ) (tr : BufTrie)
    (mapFn : ℕ → Option (ℕ × ℕ)) : Prop where
  /-- Updated `BufTrie` remains valid for `Function.update mapFn rKey (some (b, loc))`. -/
  valid : ValidBufTrie cTab bChar (bufInsert cTab bChar tr rKey b loc)
    (Function.update mapFn rKey (some (b, loc)))
  /-- Node allocation counter is unchanged. -/
  nodeAlloc_eq : (bufInsert cTab bChar tr rKey b loc).nodeAlloc = tr.nodeAlloc
  /-- Item-log allocation counter is unchanged. -/
  itemAlloc_eq : (bufInsert cTab bChar tr rKey b loc).itemAlloc = tr.itemAlloc
  /-- Previously inactive scan slots remain inactive. -/
  checkSlot_none : ∀ id, bufCheckSlot tr id = none →
    bufCheckSlot (bufInsert cTab bChar tr rKey b loc) id = none
  /-- Exactly one item-log slot `id₀` changes, moving from `some (b₀, loc₀)` to `some (b, loc)`. -/
  unique_slot : ∃ id₀ : ℕ,
    bufCheckSlot tr id₀ = some (b₀, loc₀) ∧
    bufCheckSlot (bufInsert cTab bChar tr rKey b loc) id₀ = some (b, loc) ∧
    ∀ id', id' ≠ id₀ →
      bufCheckSlot (bufInsert cTab bChar tr rKey b loc) id' = bufCheckSlot tr id'

/-- Pure in-place properties of `bufInsert` when `mapFn rKey = some (b₀, loc₀)`. -/
theorem bufInsert_active_props {cTab bChar rKey b₀ loc₀ b loc : ℕ} {tr : BufTrie}
    {mapFn : ℕ → Option (ℕ × ℕ)}
    (hv : ValidBufTrie cTab bChar tr mapFn) (hmk : mapFn rKey = some (b₀, loc₀)) :
    BufInsertActiveProps cTab bChar rKey b₀ loc₀ b loc tr mapFn := by
  have hk := hv.key_lt_of_ne_none (hmk ▸ Option.some_ne_none _)
  obtain ⟨hvb', -, -, -, -, -, hact_sp⟩ := hv.insert_spec hk (b := b) (loc := loc)
  obtain ⟨hna_eq, hia_eq, hnone_sp⟩ := hact_sp (hmk ▸ Option.some_ne_none _)
  have hlk : bufLookup cTab bChar tr rKey = some (b₀, loc₀) := (hv.lookup_eq hk).trans hmk
  unfold bufLookup at hlk
  rcases hwk : bufWalk bChar tr.trieChild rKey cTab 0 0 with _ | leaf
  · rw [hwk] at hlk
    cases hlk
  · simp only [hwk] at hlk
    split_ifs at hlk with hzero
    have ⟨hli_nz, hact_nz⟩ : tr.nodeLeafItem leaf ≠ 0 ∧ tr.nodeActive leaf ≠ 0 := not_or.mp hzero
    set id₀ := tr.nodeLeafItem leaf - 1
    have hupd (b' loc' : ℕ) : bufInsert cTab bChar tr rKey b' loc' =
        { tr with
          nodeActive := Function.update tr.nodeActive leaf 1
          itemBucket := Function.update tr.itemBucket id₀ b'
          itemLoc := Function.update tr.itemLoc id₀ loc' } := by
      simp only [bufInsert, bufEnsurePath_of_bufWalk_some cTab 0 tr 0 leaf hwk,
        ite_eq_right hli_nz, id₀]
    have hne_eq (b' loc' id' : ℕ) (hne : id' ≠ id₀) :
        bufCheckSlot (bufInsert cTab bChar tr rKey b' loc') id' = bufCheckSlot tr id' := by
      rw [hupd]
      unfold bufCheckSlot
      dsimp only
      by_cases hid' : id' < tr.itemAlloc
      · rw [ite_eq_left hid', ite_eq_left hid']
        by_cases hlf : tr.itemLeaf id' = leaf
        · have hneq : tr.nodeLeafItem (tr.itemLeaf id') ≠ id' + 1 := by
            rw [hlf]
            omega
          rw [ite_eq_right fun h => hneq h.1, ite_eq_right fun h => hneq h.1]
        · simp only [Function.update_of_ne hlf, Function.update_of_ne hne]
      · rw [ite_eq_right hid', ite_eq_right hid']
    set v_fr := 1 + (Finset.range tr.itemAlloc).sup tr.itemLoc
    obtain ⟨id₁, -, hchk₁⟩ :=
      (hv.insert_spec hk (b := 0) (loc := v_fr)).1.exists_checkSlot_of_map_some
        (Function.update_self ..)
    have hid_eq : id₁ = id₀ := by
      by_contra hne
      rw [hne_eq 0 v_fr id₁ hne] at hchk₁
      simp only [bufCheckSlot] at hchk₁
      split_ifs at hchk₁ with h1
      have := Finset.le_sup (f := tr.itemLoc) (Finset.mem_range.mpr h1)
      have := (Prod.mk.inj (Option.some.inj hchk₁)).2
      omega
    subst hid_eq
    simp only [hupd 0 v_fr, bufCheckSlot] at hchk₁
    split_ifs at hchk₁ with hid hc
    have hact' : tr.nodeActive (tr.itemLeaf id₀) ≠ 0 := by
      by_cases hlf : tr.itemLeaf id₀ = leaf
      · exact hlf ▸ hact_nz
      · simpa only [Function.update_of_ne hlf] using hc.2
    refine ⟨hvb', hna_eq, hia_eq, hnone_sp, id₀, ?_, ?_, hne_eq b loc⟩
    · simp only [bufCheckSlot, ite_eq_left hid, ite_eq_left (And.intro hc.1 hact'), hlk]
    · simp only [hupd b loc, bufCheckSlot, ite_eq_left hid, ite_eq_left hc, Function.update_self]

private theorem bt_rdNode_congr_of_range {fl : FastEpochLayout} {w fr : ℕ} {m₁ m₂ : ℕ → ℕ}
    (hv : fl.Valid w fr)
    (hnode : ∀ addr, fl.metaBase + offBTreeMeta fl.c fl.w fl.N ≤ addr →
      addr < fl.metaBase + offTrieChild fl.c fl.w fl.N 0 → m₂ addr = m₁ addr)
    {b r u : ℕ} (hb : b < numBucketsWhp fl.N) (hr : r < 3) (hu : u < fl.btL.nSlice) :
    (fl.btL.toSliceRef b r).rdNode m₂ ((fl.btL.toSliceRef b r).nodeBase + u) =
      (fl.btL.toSliceRef b r).rdNode m₁ ((fl.btL.toSliceRef b r).nodeBase + u) := by
  have hw_pos : 0 < fl.w := hv.w_eq ▸ hv.io_valid.hw
  have hidx : (fl.btL.toSliceRef b r).nodeBase + u < totalBTreeNodesWhp fl.N :=
    (Nat.add_lt_add_left hu _).trans_le (hv.bt_valid.toSliceRefValid hb hr).hnodeRange
  dsimp only [BTreeSliceRef.rdNode, BTreeEpochLayout.toSliceRef, FastEpochLayout.btL,
    epochBTreeLayout]
  congr 1
  · exact readPacked_congr hw_pos (fun a ⟨h1, h2⟩ => hnode a (by omega) (by wram_omega)) hidx
  · exact readPacked_congr hw_pos (fun a ⟨h1, h2⟩ => hnode a (by wram_omega) (by wram_omega)) hidx
  · exact readPacked_congr hw_pos (fun a ⟨h1, h2⟩ => hnode a (by wram_omega) (by wram_omega)) hidx

private theorem extractBTreeSlice_congr {fl : FastEpochLayout} {w fr b r : ℕ} {m₁ m₂ : ℕ → ℕ}
    (hv : fl.Valid w fr) (hb : b < numBucketsWhp fl.N) (hr : r < 3)
    (halloc : (fl.btL.toSliceRef b r).rdHdr m₂ (fl.btL.toSliceRef b r).hdrIdx =
      (fl.btL.toSliceRef b r).rdHdr m₁ (fl.btL.toSliceRef b r).hdrIdx)
    (hroot : (fl.btL.toSliceRef b r).rdHdr m₂ ((fl.btL.toSliceRef b r).hdrIdx + 1) =
      (fl.btL.toSliceRef b r).rdHdr m₁ ((fl.btL.toSliceRef b r).hdrIdx + 1))
    (hnode : ∀ addr, fl.metaBase + offBTreeMeta fl.c fl.w fl.N ≤ addr →
      addr < fl.metaBase + offTrieChild fl.c fl.w fl.N 0 → m₂ addr = m₁ addr) :
    extractBTreeSlice (fl.btL.toSliceRef b r) fl.btL.nSlice m₂ =
      extractBTreeSlice (fl.btL.toSliceRef b r) fl.btL.nSlice m₁ := by
  unfold extractBTreeSlice
  congr 1
  funext u
  by_cases hu : u < fl.btL.nSlice
  · simp only [hu, ↓reduceIte]
    exact bt_rdNode_congr_of_range hv hnode hb hr hu
  · simp only [hu, ↓reduceIte]

private theorem bt_memRep_of_extract_eq {r : BTreeSliceRef} {nS : ℕ} {sl : BTreeSlice}
    {m₁ m₂ : ℕ → ℕ} (heq : extractBTreeSlice r nS m₂ = extractBTreeSlice r nS m₁)
    (hrep : r.MemRep nS sl m₁) : r.MemRep nS sl m₂ := by
  refine ⟨hrep.1, (congrArg BTreeSlice.alloc heq).trans hrep.2.1,
    (congrArg BTreeSlice.root heq).trans hrep.2.2.1, fun u hu => ?_⟩
  have hnd := congrFun (congrArg BTreeSlice.nodes heq) u
  simp only [extractBTreeSlice, hu.trans_le hrep.1, ↓reduceIte] at hnd
  exact hnd.trans (hrep.2.2.2 u hu)

/-- `FastEpoch`-level postcondition for an in-place active-key `fastBufInsertProg` update
(valid even when `tr.itemAlloc = qEpochWhp fl.N`). -/
structure FastBufUpdatePost (fl : FastEpochLayout) (w : ℕ) (args : FastBufInsertArgs)
    (tr : BufTrie) (mapFn : ℕ → Option (ℕ × ℕ)) (s₀ t : Memory.State) : Prop where
  /-- Updated memory state remains well-formed at word width `w`. -/
  wellFormed : Memory.WellFormed w t
  /-- Memory frontier is unchanged. -/
  frontier_eq : t.frontier = s₀.frontier
  /-- Runtime layout readiness is preserved. -/
  ready : FastLayoutReady w fl t
  /-- Target buffer trie `args.role` represents `bufInsert` in memory. -/
  mem_rep : (fl.trieL.toBufRt args.role).MemRep
    (bufInsert (cTabWhp fl.c) (bCharWhp fl.N) tr args.rKey args.b args.loc) t.mem
  /-- Updated `BufTrie` satisfies `ValidBufTrie` for `Function.update mapFn args.rKey (some _)`. -/
  valid : ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N)
    (bufInsert (cTabWhp fl.c) (bCharWhp fl.N) tr args.rKey args.b args.loc)
    (Function.update mapFn args.rKey (some (args.b, args.loc)))
  /-- Tail region `[3 * qEp, 6 * qEp + 6)` of the target buffer's item-log array is preserved. -/
  items_tail_frame : (fl.trieL.toBufRt args.role).ItemsTailFrame s₀.mem t.mem
  /-- `BlockPoolRep` is preserved for every `CoreValid` `BlockPoolState`. -/
  bp_rep : ∀ bp : BlockPoolState, bp.CoreValid →
    BlockPoolRep fl.mp bp s₀.mem → BlockPoolRep fl.mp bp t.mem
  /-- Pure `FastEpochMeta` snapshot is unchanged. -/
  fast_meta : extractFastMeta fl t.mem = extractFastMeta fl s₀.mem
  /-- Immutable epoch capacity word `fl.metaBase` is unchanged. -/
  hdr_N : t.mem fl.metaBase = s₀.mem fl.metaBase
  /-- Epoch fallback-mode word `fl.metaBase + 1` is unchanged. -/
  hdr_mode : t.mem (fl.metaBase + 1) = s₀.mem (fl.metaBase + 1)
  /-- All `3 * numBucketsWhp fl.N` SWAR B+-tree slices extract identically. -/
  bt_slice : ∀ b' < numBucketsWhp fl.N, ∀ r < 3,
    extractBTreeSlice (fl.btL.toSliceRef b' r) fl.btL.nSlice t.mem =
      extractBTreeSlice (fl.btL.toSliceRef b' r) fl.btL.nSlice s₀.mem
  /-- Opposite buffer trie `1 - args.role` preserves `BufRt.MemRep`. -/
  other_trie : ∀ tr' : BufTrie,
    (fl.trieL.toBufRt (1 - args.role)).MemRep tr' s₀.mem →
    (fl.trieL.toBufRt (1 - args.role)).MemRep tr' t.mem
  /-- Backing `SlotIoLayout` storage `fl.io.ownedSet` is unchanged. -/
  io_eq : ∀ addr ∈ fl.io.ownedSet, t.mem addr = s₀.mem addr
  /-- Every allocated cell below `s₀.frontier` outside `fl.OwnsFastAddr` is unchanged. -/
  outside_fast : ∀ addr < s₀.frontier, ¬fl.OwnsFastAddr addr → t.mem addr = s₀.mem addr

/-- Transfer `(fl.btL.toSliceRef b r).MemRep` across `FastBufUpdatePost`. -/
theorem FastBufUpdatePost.bt_memRep {fl : FastEpochLayout} {w b r : ℕ} {args : FastBufInsertArgs}
    {tr : BufTrie} {mapFn : ℕ → Option (ℕ × ℕ)} {sl : BTreeSlice} {s₀ t : Memory.State}
    (h : FastBufUpdatePost fl w args tr mapFn s₀ t) (hb : b < numBucketsWhp fl.N) (hr : r < 3)
    (hrep : (fl.btL.toSliceRef b r).MemRep fl.btL.nSlice sl s₀.mem) :
    (fl.btL.toSliceRef b r).MemRep fl.btL.nSlice sl t.mem :=
  bt_memRep_of_extract_eq (h.bt_slice b hb r hr) hrep

/-- `FastEpoch`-level `Memory.FramedTriple` for an in-place active-key `fastBufInsertProg`
overwrite (`mapFn args.rKey ≠ none`), valid even at `tr.itemAlloc = qEpochWhp fl.N`
(`cost ≤ 20 * cTabWhp fl.c + 34`, `S = (fl.trieL.toBufRt args.role).ownedSet`). -/
theorem fastBufInsertProg_update_framedTriple {fl : FastEpochLayout} {w : ℕ}
    {args : FastBufInsertArgs} {tr : BufTrie} {mapFn : ℕ → Option (ℕ × ℕ)} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hr : FastLayoutReady w fl s₀)
    (hp : args.pBase = fl.pBase) (hrole : args.role < 2)
    (hrep : (fl.trieL.toBufRt args.role).MemRep tr s₀.mem)
    (hvb : ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) tr mapFn)
    (hna : tr.nodeAlloc + cTabWhp fl.c ≤ maxTrieNodesWhp fl.c fl.N)
    (hact : mapFn args.rKey ≠ none)
    (hb : args.b < 2 ^ globalPtrBits fl.N) (hloc : args.loc < 2 ^ globalPtrBits fl.N) :
    Memory.FramedTriple w s₀ (fastBufInsertProg args) (20 * cTabWhp fl.c + 34)
      (fl.trieL.toBufRt args.role).ownedSet fun _ t =>
        FastBufUpdatePost fl w args tr mapFn s₀ t := by
  have hv := hr.1
  have hw_pos : 0 < fl.w := hv.w_eq ▸ hv.io_valid.hw
  have hmf := offEpochEnd_eq_epochMetaWordsWhp (w := fl.w) hv.thresh_le ▸ hv.meta_frontier
  have hft := fastBufInsertProg_active_framedTriple hwf hr hp hrole hrep hvb hna hact hb hloc
  refine Memory.Triple.mono hft le_rfl fun _ t ⟨hm, hwt, ft, hrt, hrep', htail⟩ => ?_
  have hlow (a : ℕ) (h1 : fl.metaBase ≤ a) (h2 : a < fl.metaBase + 32) : t.mem a = s₀.mem a :=
    hm.2 a (by wram_omega) fun ha => by
      rcases fl.trie_owned_bounds args.role a ha with h | h <;> first | omega | wram_omega
  have hmid (a : ℕ) (h1 : fl.metaBase + offBktMeta fl.c fl.w fl.N ≤ a)
      (h2 : a < fl.metaBase + offTrieChild fl.c fl.w fl.N 0) : t.mem a = s₀.mem a :=
    hm.2 a (by wram_omega) fun ha => by
      rcases fl.trie_owned_bounds args.role a ha with h | h <;> first | omega | wram_omega
  have hbm (idx : ℕ) (hidx : idx < 16 * numBucketsWhp fl.N) :
      readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w t.mem idx =
        readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w s₀.mem
          idx :=
    readPacked_congr hw_pos (fun a ⟨ha1, ha2⟩ => hmid a ha1 (by wram_omega)) hidx
  have hdisj_o := EpochTrieLayout.toBufRt_disjoint hv.trie_valid (r₁ := args.role)
    (r₂ := 1 - args.role) hrole (by omega) (by omega)
  refine ⟨hm, hwt, ft, hrt, hrep', (hvb.insert_spec (hvb.key_lt_of_ne_none hact)).1, htail,
    fun bp hcv hbp => BlockPoolRep.congr_mem hv.mp_valid hcv hbp fun a ha =>
      (hv.mp_footprint_bounds ha).elim
        (fun h => hlow a (by omega) (by omega)) (fun h => hmid a h.1 (by wram_omega)),
    ?_, hlow _ le_rfl (by omega), hlow _ (by omega) (by omega), fun b' hb' r hr' => ?_,
    fun tr' htr' => BufRt.MemRep.congr (by
        dsimp only [EpochTrieLayout.toBufRt, FastEpochLayout.trieL, epochTrieLayout]
        exact hw_pos)
      (fun a ha => hm.2 a
        (((hv.trie_valid_w (1 - args.role)).owned_lt_end a ha).trans_le
          (trie_inFrontier hv (1 - args.role)))
        (Set.disjoint_right.mp hdisj_o ha)) htr',
    fun a ha => hm.2 a (hv.io_frontier.mem_owned_lt ha) fun ht =>
      (fl.trie_owned_bounds args.role a ht).elim
        (fun h => hv.disj_fast_io a (Or.inr ⟨h.1, by wram_omega⟩) ha)
        (fun h => hv.disj_fast_io a (Or.inr ⟨by wram_omega, h.2⟩) ha),
    fun a ha hnot => hm.2 a ha fun ht => hnot (fl.trie_owns args.role a ht)⟩
  · unfold extractFastMeta
    congr 1
    any_goals exact hlow _ (by omega) (by omega)
    all_goals
      funext b'
      split_ifs with hb'
      · exact hbm _ (by omega)
      · rfl
  · refine extractBTreeSlice_congr hv hb' hr' ?_ ?_ fun a h1 h2 => hmid a (by wram_omega) h2
    · exact hbm (16 * b' + 6 + 2 * r) (by omega)
    · exact hbm (16 * b' + 6 + 2 * r + 1) (by omega)

/-! ## Section 2: `BlockPool` Mutation Frame (`FastBpModFrame`) and Lifted Specs -/

/-- Cross-region preservation summary for a `BlockPool` mutation on `fl.sysL.OwnsAddr` that leaves
caller-owned per-bucket metadata lanes (`5 ≤ s < 16`) unchanged. -/
structure FastBpModFrame (fl : FastEpochLayout) (fr : ℕ) (m₁ m₂ : ℕ → ℕ) : Prop where
  /-- Scalar lanes `[2, 10)` and per-bucket control lanes `5, 12..15` (`FastEpochMeta`) are
  unchanged. -/
  fast_meta : extractFastMeta fl m₂ = extractFastMeta fl m₁
  /-- Immutable epoch capacity word `fl.metaBase` (`hdr_N`) is unchanged. -/
  hdr_N : m₂ fl.metaBase = m₁ fl.metaBase
  /-- Epoch fallback-mode word `fl.metaBase + 1` (`mode_zero`) is unchanged. -/
  hdr_mode : m₂ (fl.metaBase + 1) = m₁ (fl.metaBase + 1)
  /-- All `3 * numBucketsWhp fl.N` SWAR B+-tree slices extract identically. -/
  bt_slice : ∀ b < numBucketsWhp fl.N, ∀ r < 3,
    extractBTreeSlice (fl.btL.toSliceRef b r) fl.btL.nSlice m₂ =
      extractBTreeSlice (fl.btL.toSliceRef b r) fl.btL.nSlice m₁
  /-- Both `BufTrie` copies (`role = 0` and `role = 1`) preserve `BufRt.MemRep`. -/
  trie_memRep : ∀ (r : ℕ) (tr : BufTrie),
    (fl.trieL.toBufRt r).MemRep tr m₁ → (fl.trieL.toBufRt r).MemRep tr m₂
  /-- Every allocated cell below `fr` outside `fl.OwnsFastAddr` is unchanged. -/
  outside_fast : ∀ addr < fr, ¬fl.OwnsFastAddr addr → m₂ addr = m₁ addr

/-- Transfer `(fl.btL.toSliceRef b r).MemRep` across `FastBpModFrame`. -/
theorem FastBpModFrame.bt_memRep {fl : FastEpochLayout} {fr b r : ℕ} {sl : BTreeSlice}
    {m₁ m₂ : ℕ → ℕ} (h : FastBpModFrame fl fr m₁ m₂) (hb : b < numBucketsWhp fl.N) (hr : r < 3)
    (hrep : (fl.btL.toSliceRef b r).MemRep fl.btL.nSlice sl m₁) :
    (fl.btL.toSliceRef b r).MemRep fl.btL.nSlice sl m₂ :=
  bt_memRep_of_extract_eq (h.bt_slice b hb r hr) hrep

/-- Transfer both double-tabulation hash seed representations across `FastBpModFrame`. -/
theorem FastBpModFrame.seeds {fl : FastEpochLayout} {w fr : ℕ}
    {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N} {m₁ m₂ : ℕ → ℕ}
    (hv : fl.Valid w fr) (h : FastBpModFrame fl fr m₁ m₂)
    (hsb : BitPackedDoubleTabulation.SeedRep fl.bktHashBase fl.w (w0Whp fl.U)
      (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (bWhp fl.N) θ_bkt m₁)
    (hsf : BitPackedDoubleTabulation.SeedRep fl.fpHashBase fl.w (w0Whp fl.U)
      (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (fpBitsWhp fl.N) θ_fp m₁) :
    BitPackedDoubleTabulation.SeedRep fl.bktHashBase fl.w (w0Whp fl.U)
      (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (bWhp fl.N) θ_bkt m₂ ∧
    BitPackedDoubleTabulation.SeedRep fl.fpHashBase fl.w (w0Whp fl.U)
      (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (fpBitsWhp fl.N) θ_fp m₂ := by
  have hw : 0 < fl.w := hv.w_eq ▸ hv.io_valid.hw
  obtain ⟨_, _, _, _, _, _, _, _, _, hbkt_fr, hfp_fr⟩ := hv.hash_bounds
  exact ⟨hsb.congr_on hw fun a h1 h2 =>
      h.outside_fast a (lt_of_lt_of_le h2 hbkt_fr)
        (hv.not_ownsFast_seeds (by wram_omega) (by wram_omega)),
    hsf.congr_on hw fun a h1 h2 =>
      h.outside_fast a (lt_of_lt_of_le h2 hfp_fr)
        (hv.not_ownsFast_seeds (by wram_omega) (by wram_omega))⟩

/-- Frame theorem: any mutation confined to `fl.sysL.OwnsAddr` (below `fr`) that preserves
caller-owned per-bucket lanes `5 ≤ sl < 16` (`fl.sysL.BktMetaOtherFrame`) satisfies
`FastBpModFrame fl fr m₁ m₂`. -/
theorem fastBpMod_frame {fl : FastEpochLayout} {w fr : ℕ} {m₁ m₂ : ℕ → ℕ}
    (hv : fl.Valid w fr)
    (hout : ∀ addr < fr, addr ∉ fl.sysL.OwnsAddr → m₂ addr = m₁ addr)
    (hlanes : fl.sysL.BktMetaOtherFrame m₁ m₂) :
    FastBpModFrame fl fr m₁ m₂ := by
  have hw_pos : 0 < fl.w := hv.w_eq ▸ hv.io_valid.hw
  have hmf := offEpochEnd_eq_epochMetaWordsWhp (w := fl.w) hv.thresh_le ▸ hv.meta_frontier
  dsimp only [BlockPoolSysLayout.BktMetaOtherFrame, BlockPoolLayout.BktMetaOtherFrame,
    BlockPoolLayout.rdBktMeta, FastEpochLayout.sysL, FastEpochLayout.mp,
    epochBpMetaLayout] at hlanes
  have hsc (off : ℕ) (hoff : off < 10) : m₂ (fl.metaBase + off) = m₁ (fl.metaBase + off) :=
    hout _ (by wram_omega) fun hsys => hsys.elim
      (fun hmp => by rcases hv.mp_footprint_bounds hmp with h | h <;> first | omega | wram_omega)
      (fun hio => hv.disj_fast_io _ (Or.inl ⟨by omega, by omega⟩) hio)
  have hhi (a : ℕ)
      (ha : (fl.metaBase + 32 ≤ a ∧ a < fl.metaBase + 36) ∨
        (fl.metaBase + offBTreeMeta fl.c fl.w fl.N ≤ a ∧
          a < fl.metaBase + offPageDir fl.c fl.w fl.N)) : m₂ a = m₁ a :=
    hout a (by rcases ha with h | h <;> wram_omega) fun hsys => hsys.elim
      (fun hmp => by
        rcases hv.mp_footprint_bounds hmp with h | h <;> rcases ha with h' | h' <;>
          first | omega | wram_omega)
      (fun hio => hv.disj_fast_io a (Or.inr (ha.elim
        (fun h => ⟨h.1, by wram_omega⟩) (fun h => ⟨by wram_omega, h.2⟩))) hio)
  refine ⟨?_, by simpa only [Nat.add_zero] using hsc 0 (by decide), hsc 1 (by decide),
    fun b hb r hr => ?_, fun r tr hrep => BufRt.MemRep.congr (by
        dsimp only [EpochTrieLayout.toBufRt, FastEpochLayout.trieL, epochTrieLayout]
        exact hw_pos)
      (fun a ha => hhi a ((fl.trie_owned_bounds r a ha).imp id fun h => ⟨by wram_omega, h.2⟩)) hrep,
    fun a ha hnot => hout a ha fun hsys => hnot (hv.sys_owns hsys)⟩
  · unfold extractFastMeta
    congr 1
    any_goals exact hsc _ (by decide)
    all_goals
      funext b
      split_ifs with hb
      · exact hlanes b hb _ (by decide) (by decide)
      · rfl
  · refine extractBTreeSlice_congr hv hb hr ?_ ?_ fun a h1 h2 => hhi a (Or.inr ⟨h1, by wram_omega⟩)
    · dsimp only [BTreeSliceRef.rdHdr, BTreeEpochLayout.toSliceRef, FastEpochLayout.btL,
        epochBTreeLayout]
      rw [show 16 * b + 6 + 2 * r = 16 * b + (6 + 2 * r) by omega]
      exact hlanes b hb (6 + 2 * r) (by omega) (by omega)
    · dsimp only [BTreeSliceRef.rdHdr, BTreeEpochLayout.toSliceRef, FastEpochLayout.btL,
        epochBTreeLayout]
      rw [show 16 * b + 6 + 2 * r + 1 = 16 * b + (7 + 2 * r) by omega]
      exact hlanes b hb (7 + 2 * r) (by omega) (by omega)

/-- `FastEpoch`-level postcondition for `fastBpWriteAtProg`, pairing `fl.sysL.StateInv`,
`FastBpModFrame`, logical `bpPairAt` update, and paged partner preservation. -/
structure FastBpWriteAtPost (fl : FastEpochLayout) (w slack : ℕ) (bp : BlockPoolState)
    (args : FastBpWriteAtArgs) (s₀ t : Memory.State) : Prop where
  /-- Updated memory state remains well-formed at word width `w`. -/
  wellFormed : Memory.WellFormed w t
  /-- Memory frontier is unchanged. -/
  frontier_eq : t.frontier = s₀.frontier
  /-- Runtime layout readiness is preserved. -/
  ready : FastLayoutReady w fl t
  /-- Block-pool and backing `SlotIoLayout` invariant holds for unchanged `bp` and `slack`. -/
  bp_inv : fl.sysL.StateInv bp slack t.mem
  /-- Cross-region `FastEpoch` frame (`FastEpochMeta`, headers, B+-trees, `BufTrie`s, outside). -/
  frame : FastBpModFrame fl s₀.frontier s₀.mem t.mem
  /-- Logical `(q, v)` pairs agree everywhere except `(args.b, args.loc) ↦ (args.q, args.v)`. -/
  pair_at : ∀ b' < numBucketsWhp fl.N, ∀ loc' < bp.bktCount b',
    fl.sysL.bpPairAt bp t.mem b' loc' =
      if b' = args.b ∧ loc' = args.loc then (args.q, args.v)
      else fl.sysL.bpPairAt bp s₀.mem b' loc'
  /-- When paged, `PageUnpermState` and all partner-side virtual pairs are unchanged. -/
  paged : fl.io.usePaged ≠ 0 →
    extractPageUnperm fl.io.pgL t.mem = extractPageUnperm fl.io.pgL s₀.mem ∧
    ∀ idx < (extractPagePair fl.io.pgL s₀.mem).virtLen fl.io.partner.side,
      slotIoPairAt fl.io.partner t.mem idx = slotIoPairAt fl.io.partner s₀.mem idx

/-- `FastEpoch`-level `Memory.FramedTriple` for `fastBpWriteAtProg` (`cost ≤ 62`,
`S = fl.io.ownedSet`). -/
theorem fastBpWriteAtProg_fastFramedTriple {fl : FastEpochLayout} {w slack : ℕ}
    {bp : BlockPoolState} {args : FastBpWriteAtArgs} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hr : FastLayoutReady w fl s₀)
    (hinv : fl.sysL.StateInv bp slack s₀.mem) (hp : args.pBase = fl.pBase)
    (hb : args.b < numBucketsWhp fl.N) (hloc : args.loc < bp.bktCount args.b)
    (hq : args.q < 2 ^ fl.io.pgL.qBits) (hv_lt : args.v < 2 ^ fl.io.pgL.vBits) :
    Memory.FramedTriple w s₀ (fastBpWriteAtProg args) 62 fl.io.ownedSet fun _ t =>
      FastBpWriteAtPost fl w slack bp args s₀ t :=
  Memory.Triple.mono (fastBpWriteAtProg_framedTriple hwf hr hinv hp hb hloc hq hv_lt) le_rfl
    fun _ _ ⟨hm, hwt, ft, hrt, hinv', hbmo, hpair, hpart⟩ =>
      ⟨hm, hwt, ft, hrt, hinv',
        fastBpMod_frame hr.1 (hm.mono Set.subset_union_right).2 hbmo, hpair, hpart⟩

/-- `FastEpoch`-level postcondition for `fastBpAppendProg`, pairing updated `fl.sysL.StateInv`,
`nSide` and `bktCount` equations, `FastBpModFrame`, logical `bpPairAt` preservation, and paged
`PageUnpermState` / partner preservation. -/
structure FastBpAppendPost (fl : FastEpochLayout) (w : ℕ) (bp : BlockPoolState)
    (args : FastBpAppendArgs) (s₀ t : Memory.State) : Prop where
  /-- Updated memory state remains well-formed at word width `w`. -/
  wellFormed : Memory.WellFormed w t
  /-- Memory frontier is unchanged. -/
  frontier_eq : t.frontier = s₀.frontier
  /-- Runtime layout readiness is preserved. -/
  ready : FastLayoutReady w fl t
  /-- Block-pool and backing `SlotIoLayout` invariant holds for `(bp.stepAppend args.b).1`. -/
  bp_inv : fl.sysL.StateInv (bp.stepAppend args.b).1
    (if fl.io.usePaged = 0 ∨ (extractPageUnperm fl.io.pgL s₀.mem).cleanPhase = 0 then 0 else 24)
    t.mem
  /-- Total live slot count increments by `1`. -/
  nSide_eq : (bp.stepAppend args.b).1.nSide = bp.nSide + 1
  /-- Target bucket count increments by `1`. -/
  bktCount_self : (bp.stepAppend args.b).1.bktCount args.b = bp.bktCount args.b + 1
  /-- Every other bucket count is unchanged. -/
  bktCount_ne : ∀ b' ≠ args.b, (bp.stepAppend args.b).1.bktCount b' = bp.bktCount b'
  /-- Cross-region `FastEpoch` frame (`FastEpochMeta`, headers, B+-trees, `BufTrie`s, outside). -/
  frame : FastBpModFrame fl s₀.frontier s₀.mem t.mem
  /-- Newly appended slot `(args.b, bp.bktCount args.b)` stores `(args.q, args.v)`. -/
  pair_new : fl.sysL.bpPairAt (bp.stepAppend args.b).1 t.mem args.b (bp.bktCount args.b) =
    (args.q, args.v)
  /-- All previously live bucket slots keep their `(q, v)` pairs. -/
  pair_old : ∀ b' < numBucketsWhp fl.N, ∀ loc' < bp.bktCount b',
    fl.sysL.bpPairAt (bp.stepAppend args.b).1 t.mem b' loc' =
      fl.sysL.bpPairAt bp s₀.mem b' loc'
  /-- When paged, `PageUnpermState` advances by `appendSlot` and partner pairs are unchanged. -/
  paged : fl.io.usePaged ≠ 0 →
    extractPageUnperm fl.io.pgL t.mem =
      ((extractPageUnperm fl.io.pgL s₀.mem).appendSlot fl.io.side).1 ∧
    (extractPagePair fl.io.pgL t.mem).virtLen fl.io.partner.side =
      (extractPagePair fl.io.pgL s₀.mem).virtLen fl.io.partner.side ∧
    (extractPagePair fl.io.pgL t.mem).totalItems =
      (extractPagePair fl.io.pgL s₀.mem).totalItems + 1 ∧
    ∀ idx < (extractPagePair fl.io.pgL s₀.mem).virtLen fl.io.partner.side,
      slotIoPairAt fl.io.partner t.mem idx = slotIoPairAt fl.io.partner s₀.mem idx

/-- `FastEpoch`-level `Memory.FramedTriple` for `fastBpAppendProg` (`cost ≤ 5263`,
`S = fl.sysL.OwnsAddr`). -/
theorem fastBpAppendProg_fastFramedTriple {fl : FastEpochLayout} {w : ℕ} {bp : BlockPoolState}
    {args : FastBpAppendArgs} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hr : FastLayoutReady w fl s₀)
    (hinv : fl.sysL.StateInv bp 0 s₀.mem) (hcap_io : fl.io.AppendCap s₀.mem bp.nSide)
    (hp : args.pBase = fl.pBase) (hb : args.b < numBucketsWhp fl.N)
    (hcap_bkt : bp.bktCount args.b < capMaxWhp fl.N)
    (hq : args.q < 2 ^ fl.io.pgL.qBits) (hv_lt : args.v < 2 ^ fl.io.pgL.vBits) :
    Memory.FramedTriple w s₀ (fastBpAppendProg args) 5263 fl.sysL.OwnsAddr fun _ t =>
      FastBpAppendPost fl w bp args s₀ t := by
  have hcap_eq : fl.mp.maxSlabs * fl.mp.K = capMaxWhp fl.N := by
    change maxSlabsPerBktWhp fl.N * slabSize fl.N = capMaxWhp fl.N
    rw [(slabSize_eq_sq_of_pos (bucketBits_pos_of_whpThreshold hr.1.thresh_le)).1]
    unfold maxSlabsPerBktWhp capMaxWhp
    rw [Nat.mul_assoc, ← pow_add]
  have hcap' : bp.bktCount args.b < fl.mp.maxSlabs * fl.mp.K := hcap_eq.symm ▸ hcap_bkt
  obtain ⟨_, _, _, _, hns, hbc_b, hbc_ne, _⟩ :=
    hinv.2.1.stepAppend_spec.{0} (hinv.1.M_eq ▸ hb) (hinv.1.maxSlabs_eq ▸ hinv.1.K_eq ▸ hcap')
  exact Memory.Triple.mono
    (fastBpAppendProg_framedTriple hwf hr hinv hcap_io hp hb hcap' hq hv_lt) le_rfl
    fun _ _ ⟨hm, hwt, ft, hrt, hinv', hbmo, hnew, hold, hpart⟩ =>
      ⟨hm, hwt, ft, hrt, hinv', hns, hbc_b, hbc_ne, fastBpMod_frame hr.1 hm.2 hbmo, hnew, hold,
        hpart⟩

/-- `FastEpoch`-level postcondition for `fastBpPopBktBackProg`, pairing updated `fl.sysL.StateInv`,
`nSide` and `bktCount` equations, `FastBpModFrame`, remaining `bpPairAt` preservation, and paged
`PageUnpermState` / partner preservation. -/
structure FastBpPopBktBackPost (fl : FastEpochLayout) (w b : ℕ) (bp : BlockPoolState)
    (s₀ t : Memory.State) : Prop where
  /-- Updated memory state remains well-formed at word width `w`. -/
  wellFormed : Memory.WellFormed w t
  /-- Memory frontier is unchanged. -/
  frontier_eq : t.frontier = s₀.frontier
  /-- Runtime layout readiness is preserved. -/
  ready : FastLayoutReady w fl t
  /-- Block-pool and backing `SlotIoLayout` invariant holds for `(bp.stepPopBack b).1`. -/
  bp_inv : fl.sysL.StateInv (bp.stepPopBack b).1
    (if fl.io.usePaged = 0 ∨ (extractPageUnperm fl.io.pgL s₀.mem).cleanPhase = 0 then 0 else 24)
    t.mem
  /-- Total live slot count decrements by `1`. -/
  nSide_eq : (bp.stepPopBack b).1.nSide = bp.nSide - 1
  /-- Target bucket count decrements by `1`. -/
  bktCount_self : (bp.stepPopBack b).1.bktCount b = bp.bktCount b - 1
  /-- Every other bucket count is unchanged. -/
  bktCount_ne : ∀ b' ≠ b, (bp.stepPopBack b).1.bktCount b' = bp.bktCount b'
  /-- Cross-region `FastEpoch` frame (`FastEpochMeta`, headers, B+-trees, `BufTrie`s, outside). -/
  frame : FastBpModFrame fl s₀.frontier s₀.mem t.mem
  /-- Every remaining live slot preserves its `(q, v)` pair. -/
  pair_old : ∀ b' < numBucketsWhp fl.N, ∀ loc' < (bp.stepPopBack b).1.bktCount b',
    fl.sysL.bpPairAt (bp.stepPopBack b).1 t.mem b' loc' =
      fl.sysL.bpPairAt bp s₀.mem b' loc'
  /-- When paged, `PageUnpermState` advances by `popBackSlot` and partner pairs are unchanged. -/
  paged : fl.io.usePaged ≠ 0 →
    extractPageUnperm fl.io.pgL t.mem =
      ((extractPageUnperm fl.io.pgL s₀.mem).popBackSlot fl.io.side).1 ∧
    (extractPagePair fl.io.pgL t.mem).virtLen fl.io.partner.side =
      (extractPagePair fl.io.pgL s₀.mem).virtLen fl.io.partner.side ∧
    (extractPagePair fl.io.pgL t.mem).totalItems + 1 =
      (extractPagePair fl.io.pgL s₀.mem).totalItems ∧
    ∀ idx < (extractPagePair fl.io.pgL s₀.mem).virtLen fl.io.partner.side,
      slotIoPairAt fl.io.partner t.mem idx = slotIoPairAt fl.io.partner s₀.mem idx

/-- `FastEpoch`-level `Memory.FramedTriple` for `fastBpPopBktBackProg` (`cost ≤ 8234`,
`S = fl.sysL.OwnsAddr`). -/
theorem fastBpPopBktBackProg_fastFramedTriple {fl : FastEpochLayout} {w b : ℕ}
    {bp : BlockPoolState} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hr : FastLayoutReady w fl s₀)
    (hinv : fl.sysL.StateInv bp 0 s₀.mem) (hb : b < numBucketsWhp fl.N)
    (hcnt : 0 < bp.bktCount b) :
    Memory.FramedTriple w s₀ (fastBpPopBktBackProg (fl.pBase, b)) 8234 fl.sysL.OwnsAddr
      fun _ t => FastBpPopBktBackPost fl w b bp s₀ t := by
  obtain ⟨_, _, _, _, _, hns, hbc_b, hbc_ne, _⟩ :=
    hinv.2.1.stepPopBack_spec.{0} (hinv.1.M_eq ▸ hb) hcnt
  exact Memory.Triple.mono (fastBpPopBktBackProg_framedTriple hwf hr hinv hb hcnt) le_rfl
    fun _ _ ⟨hm, hwt, ft, hrt, hinv', hbmo, hold, hpart⟩ =>
      ⟨hm, hwt, ft, hrt, hinv', hns, hbc_b, hbc_ne, fastBpMod_frame hr.1 hm.2 hbmo, hold, hpart⟩

/-! ## Section 3: Bijective `PoolItemsRefines` Preservation (`WriteAt`, `Append`, `SwapPop`) -/

private theorem nSide_eq_of_bktCount_update {bp₁ bp₂ : BlockPoolState} {b : ℕ}
    (hcv₁ : bp₁.CoreValid) (hcv₂ : bp₂.CoreValid) (hM : bp₂.M = bp₁.M) (hb : b < bp₁.M)
    (hbc_ne : ∀ b' ≠ b, bp₂.bktCount b' = bp₁.bktCount b') :
    bp₂.nSide + bp₁.bktCount b = bp₁.nSide + bp₂.bktCount b := by
  rw [← hcv₁.sum_bktCount_eq_nSide, ← hcv₂.sum_bktCount_eq_nSide, hM]
  have hmem : b ∈ Finset.range bp₁.M := Finset.mem_range.mpr hb
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
  have her : ∑ x ∈ (Finset.range bp₁.M).erase b, bp₂.bktCount x =
      ∑ x ∈ (Finset.range bp₁.M).erase b, bp₁.bktCount x :=
    Finset.sum_congr rfl fun x hx => hbc_ne x (Finset.ne_of_mem_erase hx)
  omega

private theorem ownerOf_bounds_of_M_eq {bp₁ bp₂ : BlockPoolState} {n p : ℕ}
    (hcv₂ : bp₂.CoreValid) (hM : bp₂.M = bp₁.M) (hn : bp₂.nSide = n) (hp : p < n) :
    (bp₂.ownerOf p).1 < bp₁.M ∧ (bp₂.ownerOf p).2 < bp₂.bktCount (bp₂.ownerOf p).1 ∧
    bp₂.toPhys (bp₂.ownerOf p).1 (bp₂.ownerOf p).2 = p := by
  obtain ⟨hb', hl', ht'⟩ := hcv₂.ownerOf_bounds_and_toPhys (hn.symm ▸ hp)
  exact ⟨hM ▸ hb', hl', ht'⟩

/-- Overwriting `(b, loc)` in `BlockPool` with `(keyQuotient u, v.val)` refines
`Function.update s_abs u (some v)`. -/
theorem poolRefines_bpWriteAt {fl : FastEpochLayout} {bp : BlockPoolState}
    {θ_bkt : BktSeed fl.c fl.U fl.N} {m₁ m₂ : ℕ → ℕ} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {b loc : ℕ} {u : Fin fl.U} (v : Fin fl.V)
    (hM : bp.M = numBucketsWhp fl.N) (hcv : bp.CoreValid)
    (href : PoolItemsRefines fl.U fl.V (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt)
      bp.nSide (fun p => (bp.ownerOf p).1) (slotIoPairAt fl.io m₁) s_abs)
    (hloc : loc < bp.bktCount b)
    (hb_u : b = feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val)
    (hq_u : (fl.sysL.bpPairAt bp m₁ b loc).1 = keyQuotient (bWhp fl.N) u.val)
    (hpair : ∀ b' < numBucketsWhp fl.N, ∀ loc' < bp.bktCount b',
      fl.sysL.bpPairAt bp m₂ b' loc' =
        if b' = b ∧ loc' = loc then (keyQuotient (bWhp fl.N) u.val, v.val)
        else fl.sysL.bpPairAt bp m₁ b' loc') :
    PoolItemsRefines fl.U fl.V (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt)
      bp.nSide (fun p => (bp.ownerOf p).1) (slotIoPairAt fl.io m₂)
      (Function.update s_abs u (some v)) := by
  have hb : b < numBucketsWhp fl.N := hb_u ▸ feistelBucket_lt (bWhp fl.N) _ u.val
  have hbM : b < bp.M := hM.symm ▸ hb
  set p := bp.toPhys b loc
  have hp_lt : p < bp.nSide := hcv.toPhys_lt hbM hloc
  have how_p : (bp.ownerOf p).1 = b := congrArg Prod.fst (hcv.ownerOf_toPhys hbM hloc)
  refine href.update_at v hp_lt (how_p.trans hb_u) hq_u ?_ fun q hq hne => ?_
  · exact (hpair b hb loc hloc).trans (ite_eq_left ⟨rfl, rfl⟩)
  · obtain ⟨hbq, hlq, htpq⟩ := hcv.ownerOf_bounds_and_toPhys hq
    have hnot : ¬((bp.ownerOf q).1 = b ∧ (bp.ownerOf q).2 = loc) := fun ⟨h1, h2⟩ =>
      hne (htpq.symm.trans (by rw [h1, h2]))
    have h1 := hpair (bp.ownerOf q).1 (hM ▸ hbq) (bp.ownerOf q).2 hlq
    rw [ite_eq_right hnot] at h1
    simpa only [BlockPoolSysLayout.bpPairAt, FastEpochLayout.sysL, htpq] using h1

/-- Appending an absent key `(u, v)` at `(b, bp₁.bktCount b)` refines
`Function.update s_abs u (some v)`. -/
theorem poolRefines_bpAppend {fl : FastEpochLayout} {bp₁ bp₂ : BlockPoolState}
    {θ_bkt : BktSeed fl.c fl.U fl.N} {m₁ m₂ : ℕ → ℕ} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {b : ℕ} {u : Fin fl.U} (v : Fin fl.V)
    (hM₁ : bp₁.M = numBucketsWhp fl.N) (hM₂ : bp₂.M = numBucketsWhp fl.N)
    (hcv₁ : bp₁.CoreValid) (hcv₂ : bp₂.CoreValid)
    (href : PoolItemsRefines fl.U fl.V (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt)
      bp₁.nSide (fun p => (bp₁.ownerOf p).1) (slotIoPairAt fl.io m₁) s_abs)
    (habs : s_abs u = none)
    (hb_u : b = feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val)
    (hbc_b : bp₂.bktCount b = bp₁.bktCount b + 1)
    (hbc_ne : ∀ b' ≠ b, bp₂.bktCount b' = bp₁.bktCount b')
    (hnew : fl.sysL.bpPairAt bp₂ m₂ b (bp₁.bktCount b) = (keyQuotient (bWhp fl.N) u.val, v.val))
    (hold : ∀ b' < numBucketsWhp fl.N, ∀ loc' < bp₁.bktCount b',
      fl.sysL.bpPairAt bp₂ m₂ b' loc' = fl.sysL.bpPairAt bp₁ m₁ b' loc') :
    PoolItemsRefines fl.U fl.V (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt)
      bp₂.nSide (fun p => (bp₂.ownerOf p).1) (slotIoPairAt fl.io m₂)
      (Function.update s_abs u (some v)) := by
  have hb : b < numBucketsWhp fl.N := hb_u ▸ feistelBucket_lt (bWhp fl.N) _ u.val
  have hsum := nSide_eq_of_bktCount_update hcv₁ hcv₂ (hM₂.trans hM₁.symm) (hM₁.symm ▸ hb) hbc_ne
  have hn_eq : bp₂.nSide = bp₁.nSide + 1 := by omega
  have href_app := href.append_new
    (ow' := Function.update (fun p => (bp₁.ownerOf p).1) bp₁.nSide b)
    (pr' := Function.update (slotIoPairAt fl.io m₁) bp₁.nSide
      (keyQuotient (bWhp fl.N) u.val, v.val))
    v habs (by rw [Function.update_self, hb_u]) (Function.update_self ..)
    (fun _ hp => Function.update_of_ne (ne_of_lt hp) ..)
    (fun _ hp => Function.update_of_ne (ne_of_lt hp) ..)
  have hown {p} (hp : p < bp₁.nSide + 1) :=
    ownerOf_bounds_of_M_eq hcv₂ (hM₂.trans hM₁.symm) hn_eq hp
  have hlt_old {p : ℕ} (hp : p < bp₁.nSide + 1)
      (hnot : ¬((bp₂.ownerOf p).1 = b ∧ (bp₂.ownerOf p).2 = bp₁.bktCount b)) :
      (bp₂.ownerOf p).2 < bp₁.bktCount (bp₂.ownerOf p).1 := by
    have hl := (hown hp).2.1
    by_cases hbe : (bp₂.ownerOf p).1 = b
    · have hne : (bp₂.ownerOf p).2 ≠ bp₁.bktCount b := fun he => hnot ⟨hbe, he⟩
      rw [hbe, hbc_b] at hl
      rw [hbe]
      omega
    · rwa [hbc_ne _ hbe] at hl
  let σ (p : ℕ) :=
    if (bp₂.ownerOf p).1 = b ∧ (bp₂.ownerOf p).2 = bp₁.bktCount b then bp₁.nSide
    else bp₁.toPhys (bp₂.ownerOf p).1 (bp₂.ownerOf p).2
  rw [hn_eq]
  refine href_app.comp_perm σ (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ heq => ?_)
    (fun p hp => ?_) (fun p hp => ?_)
  · dsimp only [σ]
    split_ifs with hc
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (hcv₁.toPhys_lt (hown hp).1 (hlt_old hp hc))
  · dsimp only [σ] at heq
    split_ifs at heq with hc₁ hc₂ hc₂
    · rw [← (hown hp₁).2.2, ← (hown hp₂).2.2, hc₁.1, hc₁.2, hc₂.1, hc₂.2]
    · exact absurd heq (ne_of_gt (hcv₁.toPhys_lt (hown hp₂).1 (hlt_old hp₂ hc₂)))
    · exact absurd heq.symm (ne_of_gt (hcv₁.toPhys_lt (hown hp₁).1 (hlt_old hp₁ hc₁)))
    · obtain ⟨hbe, hle⟩ :=
        hcv₁.toPhys_inj (hown hp₁).1 (hlt_old hp₁ hc₁) (hown hp₂).1 (hlt_old hp₂ hc₂) heq
      rw [← (hown hp₁).2.2, ← (hown hp₂).2.2, hbe, hle]
  · dsimp only [σ]
    split_ifs with hc
    · rw [hc.1, Function.update_self]
    · rw [Function.update_of_ne (ne_of_lt (hcv₁.toPhys_lt (hown hp).1 (hlt_old hp hc))),
        hcv₁.ownerOf_toPhys (hown hp).1 (hlt_old hp hc)]
  · dsimp only [σ]
    split_ifs with hc
    · rw [Function.update_self, ← hnew, BlockPoolSysLayout.bpPairAt, FastEpochLayout.sysL,
        ← hc.2, ← hc.1, (hown hp).2.2]
    · rw [Function.update_of_ne (ne_of_lt (hcv₁.toPhys_lt (hown hp).1 (hlt_old hp hc)))]
      have h1 := hold (bp₂.ownerOf p).1 (hM₁ ▸ (hown hp).1) (bp₂.ownerOf p).2 (hlt_old hp hc)
      simpa only [BlockPoolSysLayout.bpPairAt, FastEpochLayout.sysL, (hown hp).2.2] using h1

/-- Removing slot `(b, delLoc)` (swapping `(b, lastLoc)` down when `delLoc < lastLoc` and popping
`lastLoc = bp₁.bktCount b - 1`) refines `Function.update s_abs u none`. -/
theorem poolRefines_bpSwapPop {fl : FastEpochLayout} {bp₁ bp₂ : BlockPoolState}
    {θ_bkt : BktSeed fl.c fl.U fl.N} {m₁ m₂ : ℕ → ℕ} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {b delLoc : ℕ} {u : Fin fl.U}
    (hM₁ : bp₁.M = numBucketsWhp fl.N) (hM₂ : bp₂.M = numBucketsWhp fl.N)
    (hcv₁ : bp₁.CoreValid) (hcv₂ : bp₂.CoreValid)
    (href : PoolItemsRefines fl.U fl.V (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt)
      bp₁.nSide (fun p => (bp₁.ownerOf p).1) (slotIoPairAt fl.io m₁) s_abs)
    (hdel : delLoc < bp₁.bktCount b)
    (hb_u : b = feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val)
    (hq_u : (fl.sysL.bpPairAt bp₁ m₁ b delLoc).1 = keyQuotient (bWhp fl.N) u.val)
    (hbc_b : bp₂.bktCount b = bp₁.bktCount b - 1)
    (hbc_ne : ∀ b' ≠ b, bp₂.bktCount b' = bp₁.bktCount b')
    (hpair : ∀ b' < numBucketsWhp fl.N, ∀ loc' < bp₂.bktCount b',
      fl.sysL.bpPairAt bp₂ m₂ b' loc' =
        if b' = b ∧ loc' = delLoc then fl.sysL.bpPairAt bp₁ m₁ b (bp₁.bktCount b - 1)
        else fl.sysL.bpPairAt bp₁ m₁ b' loc') :
    PoolItemsRefines fl.U fl.V (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt)
      bp₂.nSide (fun p => (bp₂.ownerOf p).1) (slotIoPairAt fl.io m₂)
      (Function.update s_abs u none) := by
  have hb : b < numBucketsWhp fl.N := hb_u ▸ feistelBucket_lt (bWhp fl.N) _ u.val
  have ⟨hn_pos, hn_eq⟩ : 0 < bp₁.nSide ∧ bp₂.nSide = bp₁.nSide - 1 := by
    have := nSide_eq_of_bktCount_update hcv₁ hcv₂ (hM₂.trans hM₁.symm) (hM₁.symm ▸ hb) hbc_ne
    omega
  have hp_del : bp₁.toPhys b delLoc < bp₁.nSide := hcv₁.toPhys_lt (hM₁.symm ▸ hb) hdel
  let sw : PhysSwap := ⟨bp₁.toPhys b delLoc, bp₁.nSide - 1⟩
  have hpop_ref := (href.apply_swap (sw := sw) hp_del (Nat.sub_lt hn_pos Nat.one_pos)).pop_last
    hn_pos (u_top := u)
    (by simpa only [PhysSwap.apply_eq_swap, sw, Equiv.swap_apply_right,
        hcv₁.ownerOf_toPhys (hM₁.symm ▸ hb) hdel] using hb_u)
    (by simpa only [PhysSwap.apply_eq_swap, sw, Equiv.swap_apply_right,
        BlockPoolSysLayout.bpPairAt, FastEpochLayout.sysL] using hq_u)
    (fun _ _ => rfl) (fun _ _ => rfl)
  let srcLoc (b' loc' : ℕ) := if b' = b ∧ loc' = delLoc then bp₁.bktCount b - 1 else loc'
  have hsrc {b' loc' : ℕ} (hl : loc' < bp₂.bktCount b') :
      srcLoc b' loc' < bp₁.bktCount b' ∧ ¬(b' = b ∧ srcLoc b' loc' = delLoc) := by
    dsimp only [srcLoc]
    by_cases hbe : b' = b
    · subst hbe
      have := hbc_b ▸ hl
      split_ifs <;> omega
    · rw [ite_eq_right fun h => hbe h.1]
      exact ⟨hbc_ne _ hbe ▸ hl, fun h => hbe h.1⟩
  have hown {p} (hp : p < bp₁.nSide - 1) :=
    ownerOf_bounds_of_M_eq hcv₂ (hM₂.trans hM₁.symm) hn_eq hp
  let σ (p : ℕ) := Equiv.swap sw.p₁ sw.p₂
    (bp₁.toPhys (bp₂.ownerOf p).1 (srcLoc (bp₂.ownerOf p).1 (bp₂.ownerOf p).2))
  rw [hn_eq]
  refine hpop_ref.comp_perm σ (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ heq => ?_)
    (fun p hp => ?_) (fun p hp => ?_)
  · set src := bp₁.toPhys (bp₂.ownerOf p).1 (srcLoc (bp₂.ownerOf p).1 (bp₂.ownerOf p).2)
    have hlt := hcv₁.toPhys_lt (hown hp).1 (hsrc (hown hp).2.1).1
    have hne : src ≠ bp₁.toPhys b delLoc := fun heq => (hsrc (hown hp).2.1).2
      (hcv₁.toPhys_inj (hown hp).1 (hsrc (hown hp).2.1).1 (hM₁.symm ▸ hb) hdel heq)
    dsimp only [σ, sw, Equiv.swap_apply_def]
    split_ifs <;> omega
  · obtain ⟨hbe, hse⟩ := hcv₁.toPhys_inj (hown hp₁).1 (hsrc (hown hp₁).2.1).1
      (hown hp₂).1 (hsrc (hown hp₂).2.1).1 ((Equiv.swap sw.p₁ sw.p₂).injective heq)
    have hle : (bp₂.ownerOf p₁).2 = (bp₂.ownerOf p₂).2 := by
      dsimp only [srcLoc] at hse
      split_ifs at hse with h1 h2 h2
      · exact h1.2.trans h2.2.symm
      · exact absurd (hbc_b ▸ (hbe.symm.trans h1.1) ▸ (hown hp₂).2.1) (by omega)
      · exact absurd (hbc_b ▸ (hbe.trans h2.1) ▸ (hown hp₁).2.1) (by omega)
      · exact hse
    rw [← (hown hp₁).2.2, ← (hown hp₂).2.2, hbe, hle]
  · dsimp only [σ]
    rw [sw.apply_eq_swap, Equiv.swap_apply_self,
      hcv₁.ownerOf_toPhys (hown hp).1 (hsrc (hown hp).2.1).1]
  · dsimp only [σ, srcLoc]
    rw [sw.apply_eq_swap, Equiv.swap_apply_self]
    have h1 := hpair _ (hM₁ ▸ (hown hp).1) _ (hown hp).2.1
    simp only [BlockPoolSysLayout.bpPairAt, FastEpochLayout.sysL, (hown hp).2.2] at h1
    rw [h1]
    split_ifs with hc
    · rw [hc.1]
    · rfl

/-! ## Section 4: Unconditional Non-Vacuity & Execution Witnesses -/

private example :
    ∃ (w : ℕ) (fl : FastEpochLayout) (θ_bkt : BktSeed fl.c fl.U fl.N)
      (u₀ : Fin fl.U) (v₀ : Fin fl.V) (s₀ : Memory.State),
      let b₀ := feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u₀.val
      let q₀ := keyQuotient (bWhp fl.N) u₀.val
      let bp₀ := BlockPoolState.empty fl.mp.M fl.mp.K fl.mp.maxSlabs
      let bp₁ := (bp₀.stepAppend b₀).1
      let bp₂ := (bp₁.stepPopBack b₀).1
      Memory.FramedTriple w s₀ (fastBpInitProg fl.pBase) 2 {fl.metaBase + 12} fun _ s₁ =>
        Memory.FramedTriple w s₁ (fastBpAppendProg ⟨fl.pBase, b₀, q₀, v₀.val⟩) 5263
          fl.sysL.OwnsAddr fun _ s₂ =>
          PoolItemsRefines fl.U fl.V (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt)
            bp₁.nSide (fun p => (bp₁.ownerOf p).1) (slotIoPairAt fl.io s₂.mem)
            (Function.update (fun _ => none) u₀ (some v₀)) ∧
          Memory.FramedTriple w s₂ (fastBpWriteAtProg ⟨fl.pBase, b₀, 0, q₀, v₀.val⟩) 62
            fl.io.ownedSet fun _ s₃ =>
            PoolItemsRefines fl.U fl.V (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt)
              bp₁.nSide (fun p => (bp₁.ownerOf p).1) (slotIoPairAt fl.io s₃.mem)
              (Function.update (Function.update (fun _ => none) u₀ (some v₀)) u₀ (some v₀)) ∧
            Memory.FramedTriple w s₃ (fastBpPopBktBackProg (fl.pBase, b₀)) 8234
              fl.sysL.OwnsAddr fun _ s₄ =>
              FastBpPopBktBackPost fl w b₀ bp₁ s₃ s₄ ∧
              PoolItemsRefines fl.U fl.V (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt)
                bp₂.nSide (fun p => (bp₂.ownerOf p).1) (slotIoPairAt fl.io s₄.mem)
                (Function.update
                  (Function.update (Function.update (fun _ => none) u₀ (some v₀)) u₀ (some v₀))
                  u₀ none) := by
  obtain ⟨w, fl, s₀, hp0, _, hup, hwf₀, hr₀, hm64, hio₀⟩ :=
    FastEpochLayout.exists_ready_wellFormed_witness
  let θ_bkt := BitPackedDoubleTabulation.extractSeed fl.bktHashBase fl.w (w0Whp fl.U)
    (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (bWhp fl.N) s₀.mem
  let u₀ : Fin fl.U := ⟨0, (whpThreshold_pos fl.c).trans_le (hr₀.1.thresh_le.trans hr₀.1.N_le_U)⟩
  let v₀ : Fin fl.V := ⟨0, hr₀.1.V_pos⟩
  set b₀ := feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u₀.val
  have hb₀ : b₀ < numBucketsWhp fl.N := feistelBucket_lt (bWhp fl.N) _ 0
  set bp₀ := BlockPoolState.empty fl.mp.M fl.mp.K fl.mp.maxSlabs
  have hzero : ∀ a ∈ fl.mp.footprint, a ≠ fl.mp.hdrBase + 2 → s₀.mem a = 0 := fun a ha _ =>
    hm64 a (Nat.not_lt.mp fun hlt => hr₀.1.not_ownsFast_pBase (hp0 ▸ Nat.zero_le a)
      (hp0 ▸ hlt) (hr₀.1.sys_owns (Or.inl ha)))
  refine ⟨w, fl, θ_bkt, u₀, v₀, s₀, (fastBpInitProg_framedTriple hwf₀ hr₀).mono le_rfl
    fun _ s₁ ⟨hwf₁, _, hr₁, hs₁⟩ => ?_⟩
  obtain ⟨_, _, hinv₁⟩ := fastBpInitProg_zeroed_stateInv hr₀.1 hzero hio₀ hs₁
  have hcap_io : fl.io.AppendCap s₁.mem bp₀.nSide := by
    simp only [SlotIoLayout.AppendCap, hup, ↓reduceIte, hr₁.1.nCap_eq, bp₀, BlockPoolState.empty]
    exact (whpThreshold_pos fl.c).trans_le hr₁.1.thresh_le
  have hbc₀ : bp₀.bktCount b₀ = 0 := by
    simp only [bp₀, BlockPoolState.bktCount, BlockPoolState.empty, Nat.zero_mul, Nat.add_zero]
  have hq0 : keyQuotient (bWhp fl.N) u₀.val < 2 ^ fl.io.pgL.qBits := by
    simp only [u₀, keyQuotient, Nat.zero_div, Nat.two_pow_pos]
  refine (fastBpAppendProg_fastFramedTriple (args := ⟨fl.pBase, b₀, keyQuotient (bWhp fl.N) u₀.val,
    v₀.val⟩) hwf₁ hr₁ hinv₁ hcap_io rfl hb₀
    (hbc₀.symm ▸ Nat.mul_pos (by decide) (pow_pos (slabScale_pos fl.N) 12)) hq0
    (Nat.two_pow_pos _)).mono le_rfl fun _ s₂ hp₂ => ?_
  have hinv₂ : fl.sysL.StateInv (bp₀.stepAppend b₀).1 0 s₂.mem := by
    simpa only [hup, true_or, ↓reduceIte] using hp₂.bp_inv
  have href₂ := poolRefines_bpAppend v₀ hinv₁.1.M_eq hinv₂.1.M_eq hinv₁.2.1.core hinv₂.2.1.core
    (PoolItemsRefines.empty _ _ _ _ _ _) rfl rfl hp₂.bktCount_self hp₂.bktCount_ne
    hp₂.pair_new hp₂.pair_old
  have hcnt₁ : (bp₀.stepAppend b₀).1.bktCount b₀ = 1 := hp₂.bktCount_self.trans (by rw [hbc₀])
  refine ⟨href₂, (fastBpWriteAtProg_fastFramedTriple (args := ⟨fl.pBase, b₀, 0,
    keyQuotient (bWhp fl.N) u₀.val, v₀.val⟩) hp₂.wellFormed hp₂.ready hinv₂ rfl hb₀
    (hcnt₁ ▸ zero_lt_one) hq0 (Nat.two_pow_pos _)).mono le_rfl fun _ s₃ hp₃ => ?_⟩
  have href₃ := poolRefines_bpWriteAt v₀ hinv₂.1.M_eq hinv₂.2.1.core href₂
    (hcnt₁ ▸ zero_lt_one) rfl (by rw [← hbc₀, hp₂.pair_new]) hp₃.pair_at
  refine ⟨href₃, (fastBpPopBktBackProg_fastFramedTriple hp₃.wellFormed hp₃.ready hp₃.bp_inv hb₀
    (hcnt₁ ▸ zero_lt_one)).mono le_rfl fun _ s₄ hp₄ => ⟨hp₄, ?_⟩⟩
  exact poolRefines_bpSwapPop hinv₂.1.M_eq hp₄.bp_inv.1.M_eq hinv₂.2.1.core hp₄.bp_inv.2.1.core
    href₃ (hcnt₁ ▸ zero_lt_one) rfl
    (by rw [hp₃.pair_at b₀ hb₀ 0 (hcnt₁ ▸ zero_lt_one), ite_eq_left ⟨rfl, rfl⟩])
    hp₄.bktCount_self hp₄.bktCount_ne fun b' hb' loc' hl' => by
      have hne : ¬(b' = b₀ ∧ loc' = 0) := fun ⟨h1, _⟩ => by
        rw [h1, hp₄.bktCount_self, hcnt₁] at hl'
        omega
      rw [ite_eq_right hne]
      exact hp₄.pair_old b' hb' loc' hl'

private example :
    ∃ (w : ℕ) (fl : FastEpochLayout) (s₀ : Memory.State),
      1 + cTabWhp fl.c * qEpochWhp fl.N + cTabWhp fl.c ≤ maxTrieNodesWhp fl.c fl.N ∧
      Memory.FramedTriple w s₀ (fastBufInitEmptyProg (fl.pBase, 0)) 12
        (fl.trieL.toBufRt 0).hdrSet fun _ s₁ =>
        Memory.FramedTriple w s₁ (fastBufInsertProg ⟨fl.pBase, 0, 0, 0, 0⟩)
          (20 * cTabWhp fl.c + 34) (fl.trieL.toBufRt 0).ownedSet fun _ s₂ =>
          FastBufUpdatePre w ⟨fl.pBase, 0, 0, 0, 1⟩ s₂ ∧
          Memory.FramedTriple w s₂ (fastBufInsertProg ⟨fl.pBase, 0, 0, 0, 1⟩)
            (20 * cTabWhp fl.c + 34) (fl.trieL.toBufRt 0).ownedSet fun _ s₃ =>
            let tr₁ := bufInsert (cTabWhp fl.c) (bCharWhp fl.N) emptyBufTrie 0 0 0
            FastBufUpdatePost fl w ⟨fl.pBase, 0, 0, 0, 1⟩ tr₁
              (Function.update (fun _ => none) 0 (some (0, 0))) s₂ s₃ ∧
            BufInsertActiveProps (cTabWhp fl.c) (bCharWhp fl.N) 0 0 0 0 1 tr₁
              (Function.update (fun _ => none) 0 (some (0, 0))) := by
  obtain ⟨w, fl, s₀, _, hmb, _, hwf₀, hr₀, hm64, _⟩ :=
    FastEpochLayout.exists_ready_wellFormed_witness
  have hv₀ := hr₀.1
  have hz (a : ℕ)
      (ha : a ∈ (fl.trieL.toBufRt 0).childSet ∨ a ∈ (fl.trieL.toBufRt 0).metaSet) :
      s₀.mem a = 0 := by
    rcases ha with ha | ha <;>
      (simp only [BufRt.childSet, BufRt.metaSet, BufRt.seg, EpochTrieLayout.toBufRt,
         FastEpochLayout.trieL, epochTrieLayout, ↓reduceIte, Set.mem_Ico, hmb] at ha
       exact hm64 a (by omega))
  have hmax := cTab_add_one_mul_le_maxTrieNodes hv₀.thresh_le
  have hq_pos : 0 < qEpochWhp fl.N := pow_pos (slabScale_pos fl.N) 18
  have hna₀ : emptyBufTrie.nodeAlloc + cTabWhp fl.c ≤ maxTrieNodesWhp fl.c fl.N := by
    have hm := Nat.le_mul_of_pos_right (cTabWhp fl.c + 1) hq_pos
    dsimp only [emptyBufTrie, maxTrieNodesWhp] at hm ⊢
    omega
  have h1_ptr : 1 < 2 ^ globalPtrBits fl.N :=
    (four_le_of_whpThreshold_le hv₀.thresh_le).trans_lt' (by decide) |>.trans_le
      ((Nat.le_succ fl.N).trans (Nat.le_pow_clog Nat.one_lt_two (fl.N + 1)))
  refine ⟨w, fl, s₀, hmax, (fastBufInitEmptyProg_framedTriple hwf₀ hr₀ (by decide)
    (fun a ha => hz a (Or.inl ha)) (fun a ha => hz a (Or.inr ha))).mono le_rfl
    fun _ s₁ ⟨hwf₁, _, hr₁, _, hrep₁⟩ => ?_⟩
  refine (fastBufInsertProg_framedTriple (args := ⟨fl.pBase, 0, 0, 0, 0⟩) hwf₁ hr₁ rfl
    Nat.zero_lt_two hrep₁ (validBufTrie_empty _ _) hna₀ hq_pos (Nat.two_pow_pos _)
    (Nat.two_pow_pos _)).mono le_rfl fun _ s₂ ⟨hwf₂, _, hr₂, hrep₂, _⟩ => ?_
  obtain ⟨hvb₁, -, hna₁_le, -⟩ :=
    (validBufTrie_empty (cTabWhp fl.c) (bCharWhp fl.N)).insert_spec (Nat.two_pow_pos _)
      (rKey := 0) (b := 0) (loc := 0)
  have hna₁ : (bufInsert (cTabWhp fl.c) (bCharWhp fl.N) emptyBufTrie 0 0 0).nodeAlloc +
      cTabWhp fl.c ≤ maxTrieNodesWhp fl.c fl.N := by
    have hmul : cTabWhp fl.c ≤ cTabWhp fl.c * qEpochWhp fl.N := Nat.le_mul_of_pos_right _ hq_pos
    change _ ≤ 1 + cTabWhp fl.c at hna₁_le
    omega
  have hmk : Function.update (fun _ : ℕ => (none : Option (ℕ × ℕ))) 0 (some (0, 0)) 0 =
      some (0, 0) := Function.update_self ..
  have hact : Function.update (fun _ : ℕ => (none : Option (ℕ × ℕ))) 0 (some (0, 0)) 0 ≠ none :=
    hmk ▸ Option.some_ne_none _
  exact ⟨⟨fl, _, _, rfl, hr₂, hrep₂, hvb₁, hna₁, hact⟩,
    (fastBufInsertProg_update_framedTriple (args := ⟨fl.pBase, 0, 0, 0, 1⟩) hwf₂ hr₂ rfl
      Nat.zero_lt_two hrep₂ hvb₁ hna₁ hact (Nat.two_pow_pos _) h1_ptr).mono le_rfl
      fun _ _ hp₃ => ⟨hp₃, bufInsert_active_props hvb₁ hmk⟩⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
