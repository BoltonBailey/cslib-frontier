/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.Base
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop

/-!
# Bitstream-Backed SWAR B+-Tree Root Setup and Proactive-Split Descent

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024],
[arXiv:2310.20536v1, Section 5.2](https://arxiv.org/html/2310.20536v1#S5)).
Compiles the proactive-splitting top-down phases of `btreeInsert` (`SuccinctWhpSwarBTree`) atop
`RootBTree.Base` into parameter-free (`¬ReadsWidth`) `Memory.Prog` subroutines with
`Memory.FramedTriple` (preserving frontier, outside memory, and intra-stream disjoint bits) and
`Realizes .exact` certificates for downstream root-B-tree callers under `#5349`: empty-root setup
(`ensureRootSliceGenProg`), root splitting (`splitRootIfFullGenProg`), and bounded descent
(`descendSplitLoopProg`).

## Implementation notes

* Shared slice/node geometry, `BitAccessPre`, and `Fits` helpers (`slice_header_lt_totalBits`,
  `disjoint_slice_imp_disjoint_node`, `node_field_fits`, etc.) are reused from `RootBTree.Base`;
  shared B+-tree bounds (`splitFullNode_bits_lt`, `rootValsWord_lt`, `splitFullChild_next_valid`)
  are reused from `SuccinctWhpSwarBTreeSpec`.
* `WriteSplitFourArgs` and `DescendSplitChildArgs` are module-private product abbreviations
  bundling the register inputs of the split-write and child-split helper programs.

## Main definitions

* `RootBTree.ensureRootSliceGenProg`, `RootBTree.splitRootIfFullGenProg`,
  `RootBTree.SplitRootIfFullPre`, `RootBTree.descendSplitLoopProg`,
  `RootBTree.DescendSplitLoopPre`: root setup, proactive root split, and descent programs/domains.

## Main results

* `RootBTree.ensureRootSliceGenProg_framedTriple`, `RootBTree.realizes_ensureRootSliceGen`,
  `RootBTree.ensureRootSlice_rep`: framed spec (`cost ≤ 22`), `Realizes .exact`, and
  representation preservation for `ensureRootSliceGenProg`.
* `RootBTree.splitRootIfFullGenProg_framedTriple`, `RootBTree.realizes_splitRootIfFullGen`,
  `RootBTree.descendSplitLoopProg_framedTriple`, `RootBTree.realizes_descendSplitLoop`:
  proactive root split (`cost ≤ 50`) and bounded descent (`cost ≤ 54 * fuel`) specs/certificates.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul,
  *Modern Hashing Made Simple*, Section 4][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.Realization.WordEncoding (encode)
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream

/-! ## Section 1: Bitstream slice geometry helpers and node/alloc splitting writes -/

private def SliceFrame (w totalBits nSlice : ℕ) (e : BTreeSliceEnv) (s t : Memory.State) : Prop :=
  Memory.WellFormed w t ∧ t.frontier = s.frontier ∧
  (∀ off width,
    (off + width ≤ e.sliceBitOff ∨ e.sliceBitOff + btreeSliceBits e nSlice ≤ off) →
    readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem) ∧
  (∀ a, a ∉ e.writeRegion totalBits → t.mem a = s.mem a)

private theorem SliceFrame.refl {w totalBits nSlice : ℕ} {e : BTreeSliceEnv} {s : Memory.State}
    (hwf : Memory.WellFormed w s) : SliceFrame w totalBits nSlice e s s :=
  ⟨hwf, rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

private theorem SliceFrame.trans {w totalBits nSlice : ℕ} {e : BTreeSliceEnv}
    {s t u : Memory.State} :
    SliceFrame w totalBits nSlice e s t → SliceFrame w totalBits nSlice e t u →
    SliceFrame w totalBits nSlice e s u
  | ⟨_, hfr1, hdj1, hmem1⟩, ⟨hwf2, hfr2, hdj2, hmem2⟩ =>
    ⟨hwf2, hfr2.trans hfr1, fun o wi hd => (hdj2 o wi hd).trans (hdj1 o wi hd),
      fun a ha => (hmem2 a ha).trans (hmem1 a ha)⟩

private theorem SliceFrame.of_nodeWrite {w totalBits nSlice v : ℕ} {e : BTreeSliceEnv}
    {s t : Memory.State} (hv_lt : v < nSlice) (hwf : Memory.WellFormed w t)
    (hfr : t.frontier = s.frontier)
    (hdj : ∀ off width,
      (off + width ≤ btreeNodeOff e v ∨ btreeNodeOff e v + btreeNodeBits e ≤ off) →
      readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem)
    (hmem : ∀ a, a ∉ e.writeRegion totalBits → t.mem a = s.mem a) :
    SliceFrame w totalBits nSlice e s t :=
  ⟨hwf, hfr, fun _ _ hd => hdj _ _ (disjoint_slice_imp_disjoint_node hv_lt hd), hmem⟩

private theorem slice_alloc_bitAccess {totalBits nSlice : ℕ} {e : BTreeSliceEnv}
    {s s' : Memory.State} (hv : BTreeEnvValid e.w totalBits nSlice e s)
    (hfr : s.frontier ≤ s'.frontier) :
    BitAccessPre e.w ⟨e.streamBase, e.sliceBitOff, e.valLaneBits, e.w⟩ s' :=
  ⟨totalBits, rfl, hv.w_pos, hv.valLaneBits_le,
    (Nat.le_add_right _ _).trans_lt (slice_header_lt_totalBits hv), hv.frontier_le.trans hfr⟩

private theorem slice_root_bitAccess {totalBits nSlice : ℕ} {e : BTreeSliceEnv}
    {s s' : Memory.State} (hv : BTreeEnvValid e.w totalBits nSlice e s)
    (hfr : s.frontier ≤ s'.frontier) :
    BitAccessPre e.w ⟨e.streamBase, e.sliceBitOff + e.valLaneBits, e.valLaneBits, e.w⟩ s' :=
  ⟨totalBits, rfl, hv.w_pos, hv.valLaneBits_le,
    (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ Nat.two_pos) _).trans_lt
      (slice_header_lt_totalBits hv), hv.frontier_le.trans hfr⟩

private theorem writeHeader_preserves {nSlice : ℕ} {e : BTreeSliceEnv} {mem : ℕ → ℕ}
    (bitPos width val : ℕ) (hw : 0 < e.w) (hStart : e.sliceBitOff ≤ bitPos)
    (hEnd : bitPos + width ≤ e.sliceBitOff + 2 * e.valLaneBits) :
    let mem' := writeBitsAt e.streamBase bitPos width e.w mem val
    (extractBTreeSlice e nSlice mem').nodes = (extractBTreeSlice e nSlice mem).nodes ∧
    (∀ off wid,
      (off + wid ≤ e.sliceBitOff ∨ e.sliceBitOff + btreeSliceBits e nSlice ≤ off) →
      readBitsAt e.streamBase off wid e.w mem' = readBitsAt e.streamBase off wid e.w mem) := by
  refine ⟨funext fun u => ?_, fun off wid hd =>
    readBitsAt_writeBitsAt_of_disjoint hw (by
      dsimp only [btreeSliceBits] at hd
      omega) _ _⟩
  dsimp only [extractBTreeSlice]
  split_ifs with hu
  · dsimp only [extractBTreeNode, btreeNodeOff, btreeNodeKeysOff, btreeNodeValsOff]
    congr 1 <;> exact readBitsAt_writeBitsAt_of_disjoint hw (Or.inl (by omega)) _ _
  · rfl

private def writeBTreeAllocGenProg : BTreeSliceEnv × ℕ → Memory.Prog Unit
  | (e, newAlloc) =>
    writeBitsAtGenProg (⟨e.streamBase, e.sliceBitOff, e.valLaneBits, e.w⟩, newAlloc)

private def WriteBTreeAllocPre (w : ℕ) : BTreeSliceEnv × ℕ → Memory.State → Prop
  | (e, _), s => ∃ totalBits nSlice, BTreeEnvValid w totalBits nSlice e s

private theorem clientState_writeBTreeAllocGenProg_frontier (a : BTreeSliceEnv × ℕ)
    (s : Memory.State) :
    ((Memory.spec 0).clientState s (writeBTreeAllocGenProg a)).frontier = s.frontier := by
  rw [writeBTreeAllocGenProg, clientState_writeBitsAtGenProg]

private theorem realizes_writeBTreeAllocGen :
    Realizes .exact writeBTreeAllocGenProg encode encode WriteBTreeAllocPre (fun _ _ => 0) := by
  realize [realizes_writeBitsAtGen] cases ⟨e, newAlloc⟩
  obtain ⟨totalBits, nSlice, hv⟩ := h
  rcases hv.w_eq with rfl
  exact slice_alloc_bitAccess hv le_rfl

private theorem writeBTreeAlloc_ft {w totalBits nSlice newAlloc : ℕ} {e : BTreeSliceEnv}
    {s : Memory.State} (hv : BTreeEnvValid w totalBits nSlice e s)
    (hwf : Memory.WellFormed w s) (ha_lt : newAlloc < 2 ^ e.valLaneBits) :
    Memory.FramedTriple w s (writeBTreeAllocGenProg (e, newAlloc)) 4 (e.writeRegion totalBits)
      fun _ t =>
        SliceFrame w totalBits nSlice e s t ∧
        extractBTreeSlice e nSlice t.mem =
          { extractBTreeSlice e nSlice s.mem with alloc := newAlloc } := by
  have ho0 : e.sliceBitOff < totalBits :=
    (Nat.le_add_right _ _).trans_lt (slice_header_lt_totalBits hv)
  rcases hv.w_eq with rfl
  obtain ⟨hnd, hdj⟩ := writeHeader_preserves (e := e) (nSlice := nSlice) (mem := s.mem)
    e.sliceBitOff e.valLaneBits newAlloc hv.w_pos le_rfl (by omega)
  refine (writeBitsAtGenProg_framedTriple_unit hv.valLaneBits_le ho0 hwf hv.frontier_le).mono
    le_rfl fun _ t ⟨_, ht⟩ => ht ▸
      ⟨⟨hwf.writeBitsAt hv.valLaneBits_le newAlloc, rfl, hdj,
        fun a ha => writeBitsAt_outside hv.w_pos ho0 _ _ ha⟩,
      BTreeSlice.ext (readBitsAt_writeBitsAt_self _ _ _ _ _ ha_lt)
        (readBitsAt_writeBitsAt_of_disjoint hv.w_pos (Or.inl le_rfl) _ _) (congrFun hnd)⟩

/-! ## Section 2: Empty-root initialization (`ensureRootSliceGenProg`) -/

/-- Ensure `sl.alloc ≥ 1` on a bitstream `BTreeSlice`, initializing an empty leaf root at node `0`
whenever `alloc = 0` (`cost ≤ 22`). -/
def ensureRootSliceGenProg : BTreeSliceEnv → Memory.Prog Unit
  | e => do
    let alloc ← readBitsAtGenProg ⟨e.streamBase, e.sliceBitOff, e.valLaneBits, e.w⟩
    if alloc = 0 then
      writeBTreeAllocGenProg (e, 1)
      writeBitsAtGenProg (⟨e.streamBase, e.sliceBitOff + e.valLaneBits, e.valLaneBits, e.w⟩, 0)
      writeBTreeNodeGenProg ((e, 0), ⟨1, 0, 0⟩)
    else
      pure ()

/-- Uniform `Realizes .exact` certificate for `ensureRootSliceGenProg`. -/
theorem realizes_ensureRootSliceGen :
    Realizes .exact ensureRootSliceGenProg encode encode BTreeResetPre (fun _ _ => 0) := by
  set_option realize.tidy true in
  realize [realizes_readBitsAtGen, realizes_writeBTreeAllocGen, realizes_writeBitsAtGen,
    realizes_writeBTreeNodeGen]
  all_goals
    clear hwords hmem
    obtain ⟨totalBits, nSlice, hv⟩ := h
    rcases hv.w_eq with rfl
    simp only [clientState_readBitsAtGenProg, clientResult_readBitsAtGenProg,
      clientState_writeBitsAtGenProg] at *
    first
    | exact slice_alloc_bitAccess hv le_rfl
    | exact ⟨totalBits, nSlice, hv⟩
    | exact hv.slice_header_fits.1
    | exact Fits.of_le hv.two_fits (by omega)
    | exact slice_root_bitAccess hv
        (clientState_writeBTreeAllocGenProg_frontier (d, 1) _).symm.le
    | exact ⟨totalBits, nSlice,
        hv.of_frontier (clientState_writeBTreeAllocGenProg_frontier (d, 1) _).symm.le,
        hv.nSlice_pos⟩

/-- `Memory.FramedTriple` specification of `ensureRootSliceGenProg` (`cost ≤ 22`). -/
theorem ensureRootSliceGenProg_framedTriple {w totalBits nSlice : ℕ} {e : BTreeSliceEnv}
    {s : Memory.State} (hv : BTreeEnvValid w totalBits nSlice e s)
    (hwf : Memory.WellFormed w s) :
    Memory.FramedTriple w s (ensureRootSliceGenProg e) 22 (e.writeRegion totalBits) fun _ t =>
      Memory.WellFormed w t ∧ t.frontier = s.frontier ∧
      extractBTreeSlice e nSlice t.mem = ensureRootSlice (extractBTreeSlice e nSlice s.mem) ∧
      (∀ off width,
        (off + width ≤ e.sliceBitOff ∨ e.sliceBitOff + btreeSliceBits e nSlice ≤ off) →
        readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem) ∧
      (∀ a, a ∉ e.writeRegion totalBits → t.mem a = s.mem a) := by
  have hhd := slice_header_lt_totalBits hv
  rcases hv.w_eq with rfl
  have ho0 : e.sliceBitOff < totalBits := (Nat.le_add_right _ _).trans_lt hhd
  have ho1 : e.sliceBitOff + e.valLaneBits < totalBits :=
    (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ Nat.two_pos) _).trans_lt hhd
  unfold ensureRootSliceGenProg
  refine readBitsAtGenProg_framedTriple_bind (c₂ := 20) hv.w_pos _ _ _ ho0 hv.frontier_le ?_
  by_cases ha0 : (extractBTreeSlice e nSlice s.mem).alloc = 0
  · rw [ite_eq_left (by exact ha0)]
    obtain ⟨hnd1, hdj1⟩ := writeHeader_preserves (e := e) (nSlice := nSlice) (mem := s.mem)
      e.sliceBitOff e.valLaneBits 1 hv.w_pos le_rfl (by omega)
    obtain ⟨hnd2, hdj2⟩ := writeHeader_preserves (e := e) (nSlice := nSlice)
      (e.sliceBitOff + e.valLaneBits) e.valLaneBits 0 hv.w_pos (Nat.le_add_right _ _) (by omega)
    refine writeBitsAt_ft_bind (c₂ := 16) hv.valLaneBits_le ho0 hwf hv.frontier_le fun hwf1 =>
      writeBitsAt_ft_bind (c₂ := 12) hv.valLaneBits_le ho1 hwf1 hv.frontier_le fun hwf2 => ?_
    have hv2 : BTreeEnvValid e.w totalBits nSlice e
        { mem := writeBitsAt e.streamBase (e.sliceBitOff + e.valLaneBits) e.valLaneBits e.w
            (writeBitsAt e.streamBase e.sliceBitOff e.valLaneBits e.w s.mem 1) 0,
          frontier := s.frontier } := hv.of_frontier le_rfl
    refine (writeBTreeNodeGenProg_framedTriple hv2 hwf2 hv.nSlice_pos (nd := ⟨1, 0, 0⟩)
      (Nat.one_lt_two_pow (Nat.ne_of_gt hv.nodeMetaBits_pos)) (Nat.two_pow_pos _)
      (Nat.two_pow_pos _)).mono le_rfl fun _ t₃ ⟨hwf₃, hfr₃, hsl₃, hdj₃, hmem₃⟩ =>
        ⟨hwf₃, hfr₃, ?_, fun off width hd =>
          (hdj₃ _ _ (disjoint_slice_imp_disjoint_node hv.nSlice_pos hd)).trans
            ((hdj2 off width hd).trans (hdj1 off width hd)),
          fun a ha => (hmem₃ a ha).trans ((writeBitsAt_outside hv.w_pos ho1 _ _ ha).trans
            (writeBitsAt_outside hv.w_pos ho0 _ _ ha))⟩
    rw [hsl₃, ensureRootSlice, ite_eq_left ha0]
    exact BTreeSlice.ext
      ((readBitsAt_writeBitsAt_of_disjoint hv.w_pos (Or.inr le_rfl) _ _).trans
        (readBitsAt_writeBitsAt_self _ _ _ _ _
          (Nat.one_lt_two_pow (Nat.ne_of_gt hv.valLaneBits_pos))))
      (readBitsAt_writeBitsAt_self _ _ _ _ _ (Nat.two_pow_pos _))
      (congrFun (congrArg (fun f => Function.update f 0 ⟨1, 0, 0⟩) (hnd2.trans hnd1)))
  · rw [ite_eq_right (by exact ha0)]
    exact .pure ⟨hwf, rfl, by simp only [ensureRootSlice, ite_eq_right ha0], fun _ _ _ => rfl,
      fun _ _ => rfl⟩

/-- `ensureRootSlice` turns a height-bounded `BTreeSliceRep` into a non-empty `ValidSubtree` slice
with `1 ≤ alloc` and `alloc = max sl.alloc 1`. -/
theorem ensureRootSlice_rep {e : BTreeSliceEnv} {nSlice : ℕ} {sl : BTreeSlice}
    {mapFn : ℕ → Option ℕ} (hrep : BTreeSliceRep e nSlice sl mapFn) :
    let sl₀ := ensureRootSlice sl
    1 ≤ sl₀.alloc ∧ sl₀.alloc = max sl.alloc 1 ∧
    ∃ T₀ : BTreeTree, T₀.rootIdx = sl₀.root ∧ T₀.height < hMaxBTree ∧
      ValidSubtree true e.fpBits e.valLaneBits e.tMin sl₀.alloc sl₀.nodes 0 (2 ^ e.fpBits - 1)
        mapFn T₀ := by
  obtain ⟨_, ⟨h0, rfl⟩ | ⟨ha_pos, T, hrt, hht, hT⟩⟩ := hrep
  · simp only [ensureRootSlice, ite_eq_left h0]
    refine ⟨le_rfl, h0.symm ▸ rfl, .leaf 0 0, rfl, hMaxBTree_eq ▸ by decide, ?_⟩
    simp only [ValidSubtree, Function.update_self]
    exact ⟨Nat.one_pos, trivial, Nat.zero_le _, Nat.two_pow_pos _, Nat.two_pow_pos _,
      fun _ hj => absurd hj (Nat.not_lt_zero _), fun _ _ _ hj => absurd hj (Nat.not_lt_zero _),
      fun _ _ _ => Or.inr ⟨fun _ hj => absurd hj (Nat.not_lt_zero _), trivial⟩⟩
  · simp only [ensureRootSlice, ite_eq_right (Nat.ne_of_gt ha_pos)]
    exact ⟨ha_pos, (Nat.max_eq_left ha_pos).symm, T, hrt, hht, hT⟩

/-! ## Section 3: Four-write split helper and proactive root split (`splitRootIfFullGenProg`) -/

private abbrev WriteSplitFourArgs :=
  BTreeSliceEnv × ℕ × BTreeNode × ℕ × BTreeNode × ℕ × BTreeNode × ℕ

private def writeSplitFourGenProg : WriteSplitFourArgs → Memory.Prog Unit
  | (env, idx1, node1, idx2, node2, idx3, node3, newAlloc) => do
    writeBTreeNodeGenProg ((env, idx1), node1)
    writeBTreeNodeGenProg ((env, idx2), node2)
    writeBTreeNodeGenProg ((env, idx3), node3)
    writeBTreeAllocGenProg (env, newAlloc)

private def WriteSplitFourPre (w : ℕ) : WriteSplitFourArgs → Memory.State → Prop
  | (env, idx1, _, idx2, _, idx3, _, _), s =>
    ∃ totalBits nSlice,
      BTreeEnvValid w totalBits nSlice env s ∧
      idx1 < nSlice ∧ idx2 < nSlice ∧ idx3 < nSlice

private theorem realizes_writeSplitFourGen :
    Realizes .exact writeSplitFourGenProg encode encode WriteSplitFourPre (fun _ _ => 0) := by
  realize [realizes_writeBTreeNodeGen, realizes_writeBTreeAllocGen]
    cases ⟨e, i1, nd1, i2, nd2, i3, nd3, na⟩
  all_goals
    clear hwords hmem
    obtain ⟨totalBits, nSlice, hv, h1, h2, h3⟩ := h
    have hfr := fun a st => (clientState_writeBTreeNodeGenProg_frontier a st).symm.le
  · exact ⟨totalBits, nSlice, hv, h1⟩
  · exact ⟨totalBits, nSlice, hv.of_frontier (hfr _ _), h2⟩
  · exact ⟨totalBits, nSlice, (hv.of_frontier (hfr _ _)).of_frontier (hfr _ _), h3⟩
  · exact ⟨totalBits, nSlice,
      ((hv.of_frontier (hfr _ _)).of_frontier (hfr _ _)).of_frontier (hfr _ _)⟩

private theorem writeSplitFour_ft {w totalBits nSlice i₁ i₂ i₃ newAlloc : ℕ}
    {nd₁ nd₂ nd₃ : BTreeNode} {e : BTreeSliceEnv} {s : Memory.State}
    (hv : BTreeEnvValid w totalBits nSlice e s) (hwf : Memory.WellFormed w s)
    (hi₁ : i₁ < nSlice) (hi₂ : i₂ < nSlice) (hi₃ : i₃ < nSlice)
    (hm₁ : nd₁.metaWord < 2 ^ e.nodeMetaBits) (hk₁ : nd₁.keysWord < 2 ^ btreeKeysBits e)
    (hv₁ : nd₁.valsWord < 2 ^ btreeValsBits e)
    (hm₂ : nd₂.metaWord < 2 ^ e.nodeMetaBits) (hk₂ : nd₂.keysWord < 2 ^ btreeKeysBits e)
    (hv₂ : nd₂.valsWord < 2 ^ btreeValsBits e)
    (hm₃ : nd₃.metaWord < 2 ^ e.nodeMetaBits) (hk₃ : nd₃.keysWord < 2 ^ btreeKeysBits e)
    (hv₃ : nd₃.valsWord < 2 ^ btreeValsBits e)
    (ha_lt : newAlloc < 2 ^ e.valLaneBits) :
    Memory.FramedTriple w s (writeSplitFourGenProg ⟨e, i₁, nd₁, i₂, nd₂, i₃, nd₃, newAlloc⟩)
      40 (e.writeRegion totalBits) fun _ t =>
        SliceFrame w totalBits nSlice e s t ∧
        extractBTreeSlice e nSlice t.mem =
          { alloc := newAlloc,
            root := (extractBTreeSlice e nSlice s.mem).root,
            nodes := Function.update (Function.update (Function.update
              (extractBTreeSlice e nSlice s.mem).nodes i₁ nd₁) i₂ nd₂) i₃ nd₃ } := by
  unfold writeSplitFourGenProg
  refine (writeBTreeNodeGenProg_framedTriple hv hwf hi₁ hm₁ hk₁ hv₁).call Set.Subset.rfl
    fun _ t₁ ⟨hwf₁, hfr₁, hsl₁, hdj₁, hmem₁⟩ _ =>
    (writeBTreeNodeGenProg_framedTriple (hv.of_frontier hfr₁.symm.le) hwf₁ hi₂ hm₂ hk₂ hv₂).call
      Set.Subset.rfl fun _ t₂ ⟨hwf₂, hfr₂, hsl₂, hdj₂, hmem₂⟩ _ =>
      (writeBTreeNodeGenProg_framedTriple (hv.of_frontier (hfr₂.trans hfr₁).symm.le) hwf₂ hi₃
        hm₃ hk₃ hv₃).call Set.Subset.rfl fun _ t₃ ⟨hwf₃, hfr₃, hsl₃, hdj₃, hmem₃⟩ _ =>
        (writeBTreeAlloc_ft (hv.of_frontier (hfr₃.trans (hfr₂.trans hfr₁)).symm.le) hwf₃
          ha_lt).mono le_rfl fun _ t₄ ⟨hsf₄, hsl₄⟩ =>
          ⟨(((SliceFrame.of_nodeWrite hi₁ hwf₁ hfr₁ hdj₁ hmem₁).trans
            (SliceFrame.of_nodeWrite hi₂ hwf₂ hfr₂ hdj₂ hmem₂)).trans
            (SliceFrame.of_nodeWrite hi₃ hwf₃ hfr₃ hdj₃ hmem₃)).trans hsf₄,
            by rw [hsl₄, hsl₃, hsl₂, hsl₁]⟩

/-- Proactively split the root node of `e`'s `BTreeSlice` when `metaCount root = 2 * tMin - 1`
(`cost ≤ 50`). -/
def splitRootIfFullGenProg : BTreeSliceEnv → Memory.Prog Unit
  | e => do
    let alloc ← readBitsAtGenProg ⟨e.streamBase, e.sliceBitOff, e.valLaneBits, e.w⟩
    let root ← readBitsAtGenProg ⟨e.streamBase, e.sliceBitOff + e.valLaneBits, e.valLaneBits, e.w⟩
    let nd ← readBTreeNodeGenProg (e, root)
    if nd.metaWord / 2 = 2 * e.tMin - 1 then do
      let ⟨leftNd, (sep, rightNd)⟩ ←
        splitFullNodeScalarProg (((e.fpBits + 2, e.valLaneBits), e.tMin), nd)
      let newVals ← pure (alloc + ((alloc + 1) <<< e.valLaneBits))
      writeSplitFourGenProg
        ⟨e, alloc, leftNd, alloc + 1, rightNd, root, ⟨2, sep, newVals⟩, alloc + 2⟩
    else
      pure ()

/-- Precondition for `splitRootIfFullGenProg` at word width `w`. -/
@[expose] def SplitRootIfFullPre (w : ℕ) : BTreeSliceEnv → Memory.State → Prop
  | e, s =>
    ∃ totalBits nSlice,
      BTreeEnvValid w totalBits nSlice e s ∧
      let sl := extractBTreeSlice e nSlice s.mem
      sl.root < nSlice ∧
      (metaCount (sl.nodes sl.root).metaWord = 2 * e.tMin - 1 → sl.alloc + 2 ≤ nSlice)

/-- Uniform `Realizes .exact` certificate for `splitRootIfFullGenProg`. -/
theorem realizes_splitRootIfFullGen :
    Realizes .exact splitRootIfFullGenProg encode encode SplitRootIfFullPre (fun _ _ => 0) := by
  set_option realize.tidy true in
  realize [realizes_readBitsAtGen, realizes_readBTreeNodeGen,
    realizesBounded_splitFullNodeScalar.toRealizes, realizes_writeSplitFourGen]
  all_goals
    clear hwords hmem
    obtain ⟨totalBits, nSlice, hv, hrt_ns, hfull⟩ := h
    rcases hv.w_eq with rfl
    have := hv.tMin_ge
    simp only [clientState_readBitsAtGenProg, clientResult_readBitsAtGenProg] at *
    try first
      | exact slice_alloc_bitAccess hv le_rfl | exact slice_root_bitAccess hv le_rfl
      | exact hv.slice_header_fits.1 | exact ⟨totalBits, nSlice, hv, hrt_ns⟩
      | exact (by omega : 1 ≤ 2 * d.tMin) | exact Nat.le_of_succ_le hv.tMin_ge
      | exact Nat.le_add_left 2 _ | exact hv.keysBits_lt | exact hv.two_valsBits_lt
      | exact Fits.of_le hv.two_tMin_lt (by omega)
      | exact Fits.of_le (hv.fpBits_add_two_lt.trans Nat.lt_two_pow_self) (by omega)
  all_goals
    obtain ⟨_, -, _, hnd_res, hnd_st⟩ :=
      framedTriple_iff_realization.mp (readBTreeNodeGenProg_framedTriple hv hrt_ns)
    dsimp only [extractBTreeSlice] at hnd_res hnd_st hrt_ns
    simp only [hnd_st, hnd_res, clientResult_splitFullNodeScalarProg,
      clientState_splitFullNodeScalarProg] at *
    have ha2 := hfull (by simpa only [metaCount, extractBTreeSlice, ite_eq_left hrt_ns] using hc)
    dsimp only [extractBTreeSlice] at ha2
    first
    | exact Fits.of_le (ha2.trans_lt hv.nSlice_lt) (by omega)
    | exact Fits.of_le (((SuccinctWhp.rootValsWord_lt (ha2.trans_lt hv.nSlice_lt_pow).le).trans_le
        (Nat.pow_le_pow_right Nat.two_pos (Nat.mul_le_mul_right _ (by omega)))).trans_le
        (Nat.pow_le_pow_right Nat.two_pos hv.valsBits_lt.le)) (by omega)
    | exact ⟨totalBits, nSlice, hv, (Nat.lt_add_of_pos_right Nat.two_pos).trans_le ha2,
        (Nat.lt_succ_self _).trans_le ha2, hrt_ns⟩

/-- `Memory.FramedTriple` specification of `splitRootIfFullGenProg` (`cost ≤ 50`). -/
theorem splitRootIfFullGenProg_framedTriple {w totalBits nSlice : ℕ} {e : BTreeSliceEnv}
    {s : Memory.State} (hv : BTreeEnvValid w totalBits nSlice e s)
    (hwf : Memory.WellFormed w s)
    (hrt_ns : (extractBTreeSlice e nSlice s.mem).root < nSlice)
    (halloc2 : metaCount ((extractBTreeSlice e nSlice s.mem).nodes
        (extractBTreeSlice e nSlice s.mem).root).metaWord = 2 * e.tMin - 1 →
      (extractBTreeSlice e nSlice s.mem).alloc + 2 ≤ nSlice) :
    Memory.FramedTriple w s (splitRootIfFullGenProg e) 50 (e.writeRegion totalBits) fun _ t =>
      Memory.WellFormed w t ∧ t.frontier = s.frontier ∧
      extractBTreeSlice e nSlice t.mem =
        splitRootIfFull e.fpBits e.valLaneBits e.tMin (extractBTreeSlice e nSlice s.mem) ∧
      (∀ off width,
        (off + width ≤ e.sliceBitOff ∨ e.sliceBitOff + btreeSliceBits e nSlice ≤ off) →
        readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem) ∧
      (∀ a, a ∉ e.writeRegion totalBits → t.mem a = s.mem a) := by
  have hhd := slice_header_lt_totalBits hv
  have ht3 := hv.tMin_ge
  rcases hv.w_eq with rfl
  set sl := extractBTreeSlice e nSlice s.mem
  have hnd_eq : extractBTreeNode e s.mem sl.root = sl.nodes sl.root :=
    (ite_eq_left hrt_ns : sl.nodes sl.root = _).symm
  unfold splitRootIfFullGenProg
  refine readBitsAtGenProg_framedTriple_bind (c₂ := 48) hv.w_pos _ _ _
    ((Nat.le_add_right _ _).trans_lt hhd) hv.frontier_le <|
    readBitsAtGenProg_framedTriple_bind (c₂ := 46) hv.w_pos _ _ _
      ((Nat.add_le_add_left (Nat.le_mul_of_pos_left _ Nat.two_pos) _).trans_lt hhd)
      hv.frontier_le <|
      (readBTreeNodeGenProg_framedTriple hv hrt_ns).call_eq (c₂ := 40) (Set.empty_subset _) ?_
  rw [hnd_eq]
  by_cases hfull : metaCount (sl.nodes sl.root).metaWord = 2 * e.tMin - 1
  · rw [ite_eq_left (show (sl.nodes sl.root).metaWord / 2 = _ from hfull),
      splitFullNodeScalarProg_eq_pure, pure_bind]
    have ha_bd := halloc2 hfull
    obtain ⟨hmL, hkL, hvL, hsep, hmR, hkR, hvR⟩ := SuccinctWhp.splitFullNode_bits_lt
      (nd := sl.nodes sl.root) (Nat.le_trans (by decide : 1 ≤ 3) ht3) hv.four_tMin_le_pow
      (Eq.mp (congrArg (·.keysWord < _) hnd_eq) (readBitsAt_lt _ _ _ _ _))
      (Eq.mp (congrArg (·.valsWord < _) hnd_eq) (readBitsAt_lt _ _ _ _ _))
    have ha2_lt : sl.alloc + 2 < 2 ^ e.valLaneBits := ha_bd.trans_lt hv.nSlice_lt_pow
    refine (writeSplitFour_ft hv hwf
      ((Nat.lt_add_of_pos_right Nat.two_pos).trans_le ha_bd) ((Nat.lt_succ_self _).trans_le ha_bd)
      hrt_ns hmL hkL hvL hmR hkR hvR
      ((by omega : 2 < 4 * e.tMin).trans_le hv.four_tMin_le_pow)
      (hsep.trans_le (Nat.pow_le_pow_right Nat.two_pos (Nat.le_mul_of_pos_left _ (by omega))))
      ((SuccinctWhp.rootValsWord_lt ha2_lt.le).trans_le
        (Nat.pow_le_pow_right Nat.two_pos (Nat.mul_le_mul_right _ (by omega))))
      ha2_lt).mono le_rfl fun _ t ⟨⟨hwf', hfr', hdj', hmem'⟩, hsl'⟩ =>
      ⟨hwf', hfr', by
        rw [splitRootIfFull, ite_eq_left (by simpa only [beq_iff_eq] using hfull)]
        simpa only [sl, extractBTreeSlice, mkNodeMeta, Bool.false_eq_true, ↓reduceIte, zero_add,
          Nat.mul_one] using hsl', hdj', hmem'⟩
  · rw [ite_eq_right (show (sl.nodes sl.root).metaWord / 2 ≠ _ from hfull)]
    exact .pure ⟨hwf, rfl, by
      rw [splitRootIfFull, ite_eq_right (by simpa only [beq_iff_eq] using hfull)],
      fun _ _ _ => rfl, fun _ _ => rfl⟩

/-! ## Section 4: Proactive-splitting descent step and bounded loop (`descendSplitLoopProg`) -/

private abbrev DescendSplitChildArgs :=
  BTreeSliceEnv × ℕ × ℕ × ℕ × ℕ × ℕ × BTreeNode × BTreeNode

private def descendSplitChildSplitGenProg : DescendSplitChildArgs → Memory.Prog (ℕ × ℕ)
  | (env, cur, query, cnt, rank, childIdx, node, childNode) => do
    let alloc ← readBitsAtGenProg ⟨env.streamBase, env.sliceBitOff, env.valLaneBits, env.w⟩
    let ⟨leftNd, (sep, rightNd)⟩ ←
      splitFullNodeScalarProg (((env.fpBits + 2, env.valLaneBits), env.tMin), childNode)
    let pKeys ← wordInsertAtGenProg (((env.fpBits + 2, rank), sep), node.keysWord)
    let pVals ← wordInsertAtGenProg (((env.valLaneBits, rank + 1), alloc), node.valsWord)
    writeSplitFourGenProg ⟨env, childIdx, leftNd, alloc, rightNd, cur,
      ⟨2 * (cnt + 1), pKeys, pVals⟩, alloc + 1⟩
    if sep < query then pure (alloc, query) else pure (childIdx, query)

private def descendSplitStepGenProg : BTreeSliceEnv × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (e, (cur, q)) => do
    let metaWord ← readBitsAtGenProg ⟨e.streamBase, btreeNodeOff e cur, e.nodeMetaBits, e.w⟩
    if metaWord % 2 = 1 then
      pure (cur, q)
    else do
      let cnt ← pure (metaWord / 2)
      let keysWord ← readBitsAtGenProg
        ⟨e.streamBase, btreeNodeKeysOff e cur, btreeKeysBits e, e.w⟩
      let valsWord ← readBitsAtGenProg
        ⟨e.streamBase, btreeNodeValsOff e cur, btreeValsBits e, e.w⟩
      let r ← swarRankScalarProg ((e.fpBits, e.tMin), ((cnt, q), keysWord))
      let childIdx ← laneGetGenProg ((e.valLaneBits, valsWord), r)
      let childNd ← readBTreeNodeGenProg (e, childIdx)
      if childNd.metaWord / 2 = 2 * e.tMin - 1 then
        descendSplitChildSplitGenProg
          ⟨e, cur, q, cnt, r, childIdx, ⟨metaWord, keysWord, valsWord⟩, childNd⟩
      else
        pure (childIdx, q)

private def DescendSplitStepPre (w : ℕ) : BTreeSliceEnv × (ℕ × ℕ) → Memory.State → Prop
  | (e, (cur, q)), s =>
    ∃ totalBits nSlice isR lo hi mf T,
      BTreeEnvValid w totalBits nSlice e s ∧
      let sl := extractBTreeSlice e nSlice s.mem
      sl.alloc ≤ nSlice ∧
      (0 < T.height → sl.alloc + 1 ≤ nSlice) ∧
      T.rootIdx = cur ∧
      metaCount (sl.nodes cur).metaWord < 2 * e.tMin - 1 ∧
      lo ≤ q ∧ q ≤ hi ∧ hi < 2 ^ e.fpBits ∧
      ValidSubtree isR e.fpBits e.valLaneBits e.tMin sl.alloc sl.nodes lo hi mf T

private def DescendBranchInfo (e : BTreeSliceEnv) (nSlice cur q c0 : ℕ)
    (cs : Fin (c0 + 1) → BTreeTree) (sl : BTreeSlice) (lo hi : ℕ) (mf : ℕ → Option ℕ) : Prop :=
  let r_val := swarRank e.fpBits (2 * e.tMin) c0 q (sl.nodes cur).keysWord
  let childIdx := laneGet e.valLaneBits (sl.nodes cur).valsWord r_val
  cur < nSlice ∧ c0 < 2 * e.tMin - 1 ∧
  (sl.nodes cur).metaWord = mkNodeMeta false c0 ∧
  (sl.nodes cur).keysWord < 2 ^ (c0 * (e.fpBits + 2)) ∧
  (sl.nodes cur).valsWord < 2 ^ ((c0 + 1) * e.valLaneBits) ∧
  (∀ j < c0, laneGet (e.fpBits + 2) (sl.nodes cur).keysWord j < 2 ^ e.fpBits) ∧
  ∃ hr_lt : r_val < c0 + 1,
    childIdx = (cs ⟨r_val, hr_lt⟩).rootIdx ∧ childIdx < nSlice ∧
    (sl.nodes childIdx).keysWord < 2 ^ btreeKeysBits e ∧
    (sl.nodes childIdx).valsWord < 2 ^ btreeValsBits e ∧
    childLo (e.fpBits + 2) lo (sl.nodes cur).keysWord r_val ≤ q ∧
    q ≤ childHi (e.fpBits + 2) hi c0 (sl.nodes cur).keysWord r_val ∧
    childHi (e.fpBits + 2) hi c0 (sl.nodes cur).keysWord r_val < 2 ^ e.fpBits ∧
    (cs ⟨r_val, hr_lt⟩).height ≤ (BTreeTree.branch cur c0 cs).height - 1 ∧
    ValidSubtree false e.fpBits e.valLaneBits e.tMin sl.alloc sl.nodes
      (childLo (e.fpBits + 2) lo (sl.nodes cur).keysWord r_val)
      (childHi (e.fpBits + 2) hi c0 (sl.nodes cur).keysWord r_val) mf (cs ⟨r_val, hr_lt⟩)

private theorem descendSplitStep_branch_info {w totalBits nSlice q cur c0 : ℕ}
    {cs : Fin (c0 + 1) → BTreeTree} {e : BTreeSliceEnv} {s : Memory.State}
    {isR : Bool} {lo hi : ℕ} {mf : ℕ → Option ℕ}
    (hv : BTreeEnvValid w totalBits nSlice e s)
    (halloc_le : (extractBTreeSlice e nSlice s.mem).alloc ≤ nSlice)
    (hnf : metaCount ((extractBTreeSlice e nSlice s.mem).nodes cur).metaWord < 2 * e.tMin - 1)
    (hqlo : lo ≤ q) (hqhi : q ≤ hi) (hhi : hi < 2 ^ e.fpBits)
    (hT : ValidSubtree isR e.fpBits e.valLaneBits e.tMin
      (extractBTreeSlice e nSlice s.mem).alloc
      (extractBTreeSlice e nSlice s.mem).nodes lo hi mf (.branch cur c0 cs)) :
    DescendBranchInfo e nSlice cur q c0 cs (extractBTreeSlice e nSlice s.mem) lo hi mf := by
  set sl := extractBTreeSlice e nSlice s.mem
  have ht3 := hv.tMin_ge
  obtain ⟨hr_le, hclo_q, hq_chi, _⟩ :=
    branch_child_routing (by omega) hv.two_tMin_lt_pow hT hhi hqlo hqhi
  obtain ⟨hidx, hmeta, _, _, hkw, hvw, _, hhi_last, hmono, _, _, hht, hcs⟩ := hT
  let r_fin : Fin (c0 + 1) :=
    ⟨swarRank e.fpBits (2 * e.tMin) c0 q (sl.nodes cur).keysWord, Nat.lt_succ_of_le hr_le⟩
  obtain ⟨hch_rt, hch_valid⟩ := hcs r_fin
  obtain ⟨_, hck, hcv⟩ := hch_valid.node_bits_lt (by omega) hv.four_tMin_le_pow _
    (cs r_fin).rootIdx_mem_nodeSet
  exact ⟨hidx.trans_le halloc_le, by rwa [hmeta, metaCount_mkNodeMeta] at hnf, hmeta, hkw, hvw,
    fun j hj => (eq_or_lt_of_le (by omega : j ≤ c0 - 1)).elim
      (· ▸ hhi_last.trans hhi) fun h => ((hmono j (c0 - 1) h (by omega)).trans hhi_last).trans hhi,
    r_fin.isLt, hch_rt, hch_rt.symm ▸ hch_valid.rootIdx_lt_alloc.trans_le halloc_le,
    hch_rt.symm ▸ hck, hch_rt.symm ▸ hcv, hclo_q, hq_chi,
    (childHi_le hhi_last.le hmono).trans_lt hhi,
    (BTreeTree.height_branch_of_eq hht).symm ▸ (hht r_fin).symm ▸
      Nat.le_of_eq (Nat.add_sub_cancel_left 1 _).symm,
    hch_valid⟩

private theorem descendSplitStep_of_nonleaf {totalBits nSlice q cur : ℕ}
    {isR : Bool} {lo hi : ℕ} {mf : ℕ → Option ℕ} {T : BTreeTree}
    {e : BTreeSliceEnv} {s : Memory.State} (hv : BTreeEnvValid e.w totalBits nSlice e s)
    (hal_le : (extractBTreeSlice e nSlice s.mem).alloc ≤ nSlice) (hcur_ns : cur < nSlice)
    (hnf : metaCount ((extractBTreeSlice e nSlice s.mem).nodes cur).metaWord < 2 * e.tMin - 1)
    (hqlo : lo ≤ q) (hqhi : q ≤ hi) (hhi : hi < 2 ^ e.fpBits) (hrt : T.rootIdx = cur)
    (hT : ValidSubtree isR e.fpBits e.valLaneBits e.tMin
      (extractBTreeSlice e nSlice s.mem).alloc (extractBTreeSlice e nSlice s.mem).nodes lo hi mf T)
    (hbr_nd : (extractBTreeNode e s.mem cur).metaWord % 2 ≠ 1) :
    let nd := extractBTreeNode e s.mem cur
    let cnt := nd.metaWord / 2
    let r := swarRank e.fpBits (2 * e.tMin) cnt q nd.keysWord
    let childIdx := laneGet e.valLaneBits nd.valsWord r
    0 < T.height ∧ cnt < 2 * e.tMin - 1 ∧ r ≤ cnt ∧ childIdx < nSlice ∧
    nd.keysWord < 2 ^ (cnt * (e.fpBits + 2)) ∧ nd.valsWord < 2 ^ ((cnt + 1) * e.valLaneBits) ∧
    (∀ j < cnt, laneGet (e.fpBits + 2) nd.keysWord j < 2 ^ e.fpBits) ∧
    (extractBTreeNode e s.mem childIdx).keysWord < 2 ^ btreeKeysBits e ∧
    (extractBTreeNode e s.mem childIdx).valsWord < 2 ^ btreeValsBits e := by
  cases T with
  | leaf idx c0 =>
    obtain rfl : cur = idx := hrt.symm
    exact absurd (((congrArg BTreeNode.metaWord (ite_eq_left hcur_ns)).symm.trans hT.2.1) ▸
      Nat.add_mul_mod_self_left 1 2 c0 : _) hbr_nd
  | branch idx c0 cs =>
    obtain rfl : cur = idx := hrt.symm
    obtain ⟨_, hcnt_lt, hmeta, hkw, hvw, hlanes, hr_lt, _, hch_ns, hck, hcv, _⟩ :=
      descendSplitStep_branch_info hv hal_le hnf hqlo hqhi hhi hT
    simp only [extractBTreeSlice, ite_eq_left hcur_ns] at hmeta hkw hvw hlanes hr_lt hch_ns hck hcv
    simp only [ite_eq_left hch_ns] at hck hcv
    simpa only [(congrArg (· / 2) hmeta).trans (metaCount_mkNodeMeta false c0)] using
      ⟨Nat.le_add_right 1 _, hcnt_lt, Nat.le_of_lt_succ hr_lt, hch_ns, hkw, hvw, hlanes, hck, hcv⟩

private def DescendSplitChildSplitPre (w : ℕ) : DescendSplitChildArgs → Memory.State → Prop
  | (env, cur, _, cnt, rank, childIdx, node, childNode), s =>
    ∃ totalBits nSlice,
      BTreeEnvValid w totalBits nSlice env s ∧
      let sl := extractBTreeSlice env nSlice s.mem
      cur < nSlice ∧ childIdx < nSlice ∧ sl.alloc + 1 ≤ nSlice ∧
      cnt < 2 * env.tMin - 1 ∧ rank ≤ cnt ∧
      node.keysWord < 2 ^ (cnt * (env.fpBits + 2)) ∧
      node.valsWord < 2 ^ ((cnt + 1) * env.valLaneBits) ∧
      childNode.keysWord < 2 ^ btreeKeysBits env ∧
      childNode.valsWord < 2 ^ btreeValsBits env

private theorem realizes_descendSplitChildSplitGen :
    Realizes .exact descendSplitChildSplitGenProg encode encode
      DescendSplitChildSplitPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizesBounded_splitFullNodeScalar.toRealizes,
    realizesBounded_wordInsertAtGen.toRealizes, realizes_writeSplitFourGen]
    cases ⟨e, cur, q, cnt, r, childIdx, nd, childNd⟩
  all_goals
    clear hwords hmem
    obtain ⟨totalBits, nSlice, hv, hcur_ns, hch_ns, hal1, hcnt_lt, hr_le, hkw_lt, hvw_lt,
      hk_c, hv_c⟩ := h
    rcases hv.w_eq with rfl
    have := hv.tMin_ge
    dsimp only [extractBTreeSlice] at hal1
    try simp only [clientState_readBitsAtGenProg, clientResult_readBitsAtGenProg,
      clientState_splitFullNodeScalarProg, clientResult_splitFullNodeScalarProg,
      clientState_wordInsertAtGenProg, clientResult_wordInsertAtGenProg] at *
    first
    | exact slice_alloc_bitAccess hv le_rfl | exact Nat.le_of_succ_le hv.tMin_ge
    | exact Nat.le_add_left 2 _ | exact hv.keysBits_lt | exact hv.two_valsBits_lt
    | exact Fits.of_le hv.two_tMin_lt (by omega)
    | exact Fits.of_le (hv.fpBits_add_two_lt.trans Nat.lt_two_pow_self) (by omega)
    | exact Fits.of_le (hal1.trans_lt hv.nSlice_lt) (by omega)
    | exact (by omega : 2 * (cnt + 1) < 4 * e.tMin).trans_le
        (hv.four_tMin_le_pow.trans (Nat.pow_le_pow_right Nat.two_pos hv.nodeMetaBits_le))
    | exact ⟨totalBits, nSlice, hv, hch_ns, Nat.lt_of_succ_le hal1, hcur_ns⟩
    | exact ⟨cnt, hr_le,
        (Nat.mul_lt_mul_of_pos_right (by omega : cnt + 1 < 2 * e.tMin)
          (Nat.add_pos_right _ Nat.two_pos)).trans_le hv.keysBits_le,
        (SuccinctWhp.splitFullNode_bits_lt (Nat.le_trans (by decide : 1 ≤ 3) hv.tMin_ge)
          hv.four_tMin_le_pow hk_c hv_c).2.2.2.1, hkw_lt⟩
    | exact ⟨cnt + 1, Nat.succ_le_succ hr_le,
        (Nat.mul_le_mul_right _ (by omega : cnt + 2 ≤ 2 * e.tMin)).trans_lt hv.two_valsBits_lt,
        (Nat.lt_of_succ_le hal1).trans hv.nSlice_lt_pow, hvw_lt⟩

private theorem realizes_descendSplitStepGen :
    Realizes .exact descendSplitStepGenProg encode encode DescendSplitStepPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizesBounded_swarRankScalar.toRealizes,
    realizesBounded_laneGetGen.toRealizes, realizes_readBTreeNodeGen,
    realizes_descendSplitChildSplitGen] cases ⟨e, cur, q⟩
  all_goals
    clear hwords hmem
    obtain ⟨totalBits, nSlice, isR, lo, hi, mf, T, hv, hal_le, hal1_imp, hrt, hnf,
      hqlo, hqhi, hhi, hT⟩ := h
    have hcur_ns : cur < nSlice := (hrt ▸ hT.rootIdx_lt_alloc).trans_le hal_le
    rcases hv.w_eq with rfl
    have := hv.tMin_ge
    try simp only [clientState_readBitsAtGenProg, clientResult_readBitsAtGenProg] at *
    try first
      | exact Fits.of_le hv.two_tMin_lt (by omega)
      | exact Fits.of_le (hv.fpBits_add_two_lt.trans Nat.lt_two_pow_self) (by omega)
      | exact node_field_fits hv hcur_ns (by
          dsimp only [btreeNodeValsOff, btreeNodeOff, btreeKeysBits, btreeValsBits]
          omega)
      | exact hqhi.trans_lt hhi | exact node_meta_bitAccess hv hcur_ns rfl
      | exact node_keys_bitAccess hv hcur_ns rfl | exact node_vals_bitAccess hv hcur_ns rfl
      | exact Nat.le_of_succ_le hv.tMin_ge
      | exact (Nat.mul_assoc 2 2 e.tMin).symm ▸ hv.two_keysBits_le
      | exact hv.valLaneBits_lt | exact (by omega : 1 ≤ 2 * e.tMin)
  all_goals
    obtain ⟨hht_pos, hcnt_lt, hr_le, hch_ns, hkw_lt, hvw_lt, hlanes, hk_c, hv_c⟩ :=
      descendSplitStep_of_nonleaf hv hal_le hcur_ns hnf hqlo hqhi hhi hrt hT (by assumption)
    try simp only [clientState_swarRankScalarProg, clientResult_swarRankScalarProg,
      clientState_laneGetGenProg, clientResult_laneGetGenProg] at *
    first
    | exact hcnt_lt.trans_le (Nat.sub_le _ _) | exact hkw_lt | exact hlanes
    | exact Fits.of_le (hv.valsBits_lt.trans Nat.lt_two_pow_self)
        (Nat.mul_le_mul_right _ (hr_le.trans (hcnt_lt.le.trans (Nat.sub_le _ _))))
    | exact ⟨totalBits, nSlice, hv, hch_ns⟩
    | (obtain ⟨_, -, _, hch_res, hch_st⟩ :=
         framedTriple_iff_realization.mp (readBTreeNodeGenProg_framedTriple hv hch_ns)
       dsimp only [extractBTreeNode] at hch_res hch_st
       rw [hch_st, hch_res] at *
       exact ⟨totalBits, nSlice, hv, hcur_ns, hch_ns, hal1_imp hht_pos,
         hcnt_lt, hr_le, hkw_lt, hvw_lt, hk_c, hv_c⟩)

private def DescendSubtreeAt (nSlice q rem maxH : ℕ) (e : BTreeSliceEnv)
    (mf : ℕ → Option ℕ) (sl : BTreeSlice) (cur : ℕ) : Prop :=
  ∃ (isR : Bool) (lo hi : ℕ) (T : BTreeTree),
    sl.alloc + min rem T.height ≤ nSlice ∧
    T.rootIdx = cur ∧
    metaCount (sl.nodes cur).metaWord < 2 * e.tMin - 1 ∧
    T.height ≤ maxH ∧ lo ≤ q ∧ q ≤ hi ∧ hi < 2 ^ e.fpBits ∧
    ValidSubtree isR e.fpBits e.valLaneBits e.tMin sl.alloc sl.nodes lo hi mf T

private def DescendStepPost (w totalBits nSlice q cur rem maxH step : ℕ) (e : BTreeSliceEnv)
    (mf : ℕ → Option ℕ) (s : Memory.State) (res : ℕ × ℕ) (t : Memory.State) : Prop :=
  SliceFrame w totalBits nSlice e s t ∧ res.2 = q ∧
  (extractBTreeSlice e nSlice t.mem).alloc ≤ nSlice ∧
  (∀ f, descendSplitToLeaf e.fpBits e.valLaneBits e.tMin (f + step)
      (extractBTreeSlice e nSlice s.mem) cur q =
    descendSplitToLeaf e.fpBits e.valLaneBits e.tMin f
      (extractBTreeSlice e nSlice t.mem) res.1 q) ∧
  DescendSubtreeAt nSlice q rem maxH e mf (extractBTreeSlice e nSlice t.mem) res.1

private theorem node_reads_eq {e : BTreeSliceEnv} {nSlice cur : ℕ} {mem : ℕ → ℕ}
    (hcur : cur < nSlice) :
    let nd := (extractBTreeSlice e nSlice mem).nodes cur
    readBitsAt e.streamBase (btreeNodeOff e cur) e.nodeMetaBits e.w mem = nd.metaWord ∧
    readBitsAt e.streamBase (btreeNodeKeysOff e cur) (btreeKeysBits e) e.w mem = nd.keysWord ∧
    readBitsAt e.streamBase (btreeNodeValsOff e cur) (btreeValsBits e) e.w mem = nd.valsWord := by
  simp only [extractBTreeSlice, ite_eq_left hcur, extractBTreeNode, and_self]

private theorem descendSplitStep_nonleaf_ft {w totalBits nSlice q cur c0 c₂ : ℕ}
    {e : BTreeSliceEnv} {s : Memory.State} {reg : Set ℕ} {post : ℕ × ℕ → Memory.State → Prop}
    (hv : BTreeEnvValid w totalBits nSlice e s)
    (hcur_ns : cur < nSlice)
    (hmeta : ((extractBTreeSlice e nSlice s.mem).nodes cur).metaWord = mkNodeMeta false c0)
    (hch_ns :
      let sl := extractBTreeSlice e nSlice s.mem
      laneGet e.valLaneBits (sl.nodes cur).valsWord
        (swarRank e.fpBits (2 * e.tMin) c0 q (sl.nodes cur).keysWord) < nSlice)
    (hcont :
      let sl := extractBTreeSlice e nSlice s.mem
      let r_val := swarRank e.fpBits (2 * e.tMin) c0 q (sl.nodes cur).keysWord
      let childIdx := laneGet e.valLaneBits (sl.nodes cur).valsWord r_val
      Memory.FramedTriple w s
        (if (sl.nodes childIdx).metaWord / 2 = 2 * e.tMin - 1 then
          descendSplitChildSplitGenProg
            ⟨e, cur, q, c0, r_val, childIdx, sl.nodes cur, sl.nodes childIdx⟩
        else pure (childIdx, q)) c₂ reg post) :
    Memory.FramedTriple w s (descendSplitStepGenProg (e, (cur, q)))
      (2 + (2 + (2 + (6 + c₂)))) reg post := by
  set sl := extractBTreeSlice e nSlice s.mem
  obtain ⟨hm_eq, hk_eq, hv_eq⟩ := node_reads_eq (e := e) (mem := s.mem) hcur_ns
  rcases hv.w_eq with rfl
  unfold descendSplitStepGenProg
  refine readBitsAtGenProg_framedTriple_bind (c₂ := 2 + (2 + (6 + c₂))) hv.w_pos _ _ _
    (nodeOff_lt hv hcur_ns) hv.frontier_le ?_
  rw [hm_eq, ite_eq_right (hmeta ▸ (Nat.add_mul_mod_self_left 0 2 c0 ▸ by decide)), hmeta,
    show mkNodeMeta false c0 / 2 = c0 from metaCount_mkNodeMeta false c0, pure_bind]
  refine readBitsAtGenProg_framedTriple_bind (c₂ := 2 + (6 + c₂)) hv.w_pos _ _ _
    (nodeKeysOff_lt hv hcur_ns) hv.frontier_le <|
    readBitsAtGenProg_framedTriple_bind (c₂ := 6 + c₂) hv.w_pos _ _ _
      (nodeValsOff_lt hv hcur_ns) hv.frontier_le ?_
  rw [hk_eq, hv_eq, swarRankScalarProg_eq_pure, pure_bind, laneGetGenProg_eq_pure, pure_bind]
  refine (readBTreeNodeGenProg_framedTriple hv hch_ns).call_eq (c₂ := c₂) (Set.empty_subset _) ?_
  rw [(ite_eq_left hch_ns : sl.nodes _ = _).symm,
    (hmeta ▸ rfl : BTreeNode.mk (mkNodeMeta false c0) (sl.nodes cur).keysWord
      (sl.nodes cur).valsWord = sl.nodes cur)]
  exact hcont

private theorem descendSplitStep_full_ft {w totalBits nSlice q cur rem c0 : ℕ}
    {cs : Fin (c0 + 1) → BTreeTree} {e : BTreeSliceEnv} {s : Memory.State}
    {isR : Bool} {lo hi : ℕ} {mf : ℕ → Option ℕ}
    (hv : BTreeEnvValid w totalBits nSlice e s) (hwf : Memory.WellFormed w s)
    (hal_rem : (extractBTreeSlice e nSlice s.mem).alloc +
      min (rem + 1) (BTreeTree.branch cur c0 cs).height ≤ nSlice)
    (hT : ValidSubtree isR e.fpBits e.valLaneBits e.tMin
      (extractBTreeSlice e nSlice s.mem).alloc
      (extractBTreeSlice e nSlice s.mem).nodes lo hi mf (.branch cur c0 cs))
    (hbr : DescendBranchInfo e nSlice cur q c0 cs (extractBTreeSlice e nSlice s.mem) lo hi mf)
    (hfull :
      let sl := extractBTreeSlice e nSlice s.mem
      metaCount (sl.nodes (laneGet e.valLaneBits (sl.nodes cur).valsWord
        (swarRank e.fpBits (2 * e.tMin) c0 q (sl.nodes cur).keysWord))).metaWord =
        2 * e.tMin - 1) :
    Memory.FramedTriple w s (descendSplitStepGenProg (e, (cur, q))) 54 (e.writeRegion totalBits)
      (DescendStepPost w totalBits nSlice q cur rem
        ((BTreeTree.branch cur c0 cs).height - 1) 1 e mf s) := by
  set sl := extractBTreeSlice e nSlice s.mem
  obtain ⟨hcur_ns, hcnt_lt, hmeta, hkw, hvw, _, hr_lt, hch_rt, hch_ns, hck, hcv,
    hclo, hqchi, hchi, hch_ht, _⟩ := hbr
  have halloc1 : sl.alloc + 1 ≤ nSlice :=
    (Nat.add_le_add_left (le_min_iff.mpr ⟨Nat.succ_pos _, Nat.le_add_right 1 _⟩) _).trans hal_rem
  refine descendSplitStep_nonleaf_ft (c₂ := 42) hv hcur_ns hmeta hch_ns ?_
  dsimp only
  rw [ite_eq_left (show (sl.nodes _).metaWord / 2 = 2 * e.tMin - 1 from hfull)]
  rcases hv.w_eq with rfl
  unfold descendSplitChildSplitGenProg
  refine readBitsAtGenProg_framedTriple_bind (c₂ := 40) hv.w_pos _ _ _
    ((Nat.le_add_right _ _).trans_lt (slice_header_lt_totalBits hv)) hv.frontier_le ?_
  simp only [splitFullNodeScalarProg_eq_pure, wordInsertAtGenProg_eq_pure, pure_bind]
  have := hv.tMin_ge
  obtain ⟨hmL, hkL, hvL, hsep, hmR, hkR, hvR⟩ := SuccinctWhp.splitFullNode_bits_lt
    (Nat.le_trans (by decide : 1 ≤ 3) hv.tMin_ge) hv.four_tMin_le_pow hck hcv
  refine (writeSplitFour_ft hv hwf hch_ns (Nat.lt_of_succ_le halloc1) hcur_ns hmL hkL hvL
    hmR hkR hvR ((by omega : 2 * (c0 + 1) < 4 * e.tMin).trans_le hv.four_tMin_le_pow)
    ((wordInsertAt_lt (Nat.le_of_lt_succ hr_lt) hsep hkw).trans_le
      (Nat.pow_le_pow_right Nat.two_pos (Nat.mul_le_mul_right _ (by omega))))
    ((wordInsertAt_lt hr_lt ((Nat.lt_of_succ_le halloc1).trans hv.nSlice_lt_pow) hvw).trans_le
      (Nat.pow_le_pow_right Nat.two_pos (Nat.mul_le_mul_right _ (by omega))))
    (halloc1.trans_lt hv.nSlice_lt_pow)).call (c₂ := 0) Set.Subset.rfl
      fun _ t' ⟨hsf', hsl'⟩ _ => ?_
  rw [← apply_ite pure]
  obtain ⟨_, leftT, rightT, hrtL, hrtR, hcntL, hcntR, hhtL, hhtR, hsep_chi, hvL, hvR⟩ :=
    SuccinctWhp.splitFullChild_next_valid (r_fin := ⟨_, hr_lt⟩) (Nat.le_of_succ_le hv.tMin_ge)
      hT (hch_rt ▸ hfull)
  have hmk : mkNodeMeta false (c0 + 1) = 2 * (c0 + 1) := Nat.zero_add _
  have hht_pos : 1 ≤ (BTreeTree.branch cur c0 cs).height := Nat.le_add_right 1 _
  simp only [← hch_rt, wordInsertAt, hmk] at hrtL hrtR hcntL hcntR hsep_chi hvL hvR
  refine .pure ⟨hsf', by split_ifs <;> rfl, hsl' ▸ halloc1, fun f => by
      simp only [sl, descendSplitToLeaf, hmeta, metaIsLeaf_mkNodeMeta, metaCount_mkNodeMeta,
        Bool.false_eq_true, ↓reduceIte, beq_iff_eq, ite_eq_left hfull, hsl', hmk, wordInsertAt]
      split_ifs <;> rfl, ?_⟩
  dsimp only [DescendSubtreeAt]
  rw [apply_ite Prod.fst]
  split_ifs with hsq
  · have hhtR' := hhtR.le.trans hch_ht
    exact ⟨false, _, _, rightT, hsl'.symm ▸ (Nat.add_assoc _ 1 _).symm ▸
      hal_rem.trans' (Nat.add_le_add_left (le_min (by omega) (by omega)) _),
      hrtR, hsl' ▸ hcntR, hhtR', hsq, hqchi, hchi, hsl' ▸ hvR⟩
  · have hhtL' := hhtL.le.trans hch_ht
    exact ⟨false, _, _, leftT, hsl'.symm ▸ (Nat.add_assoc _ 1 _).symm ▸
      hal_rem.trans' (Nat.add_le_add_left (le_min (by omega) (by omega)) _),
      hrtL, hsl' ▸ hcntL, hhtL', hclo, le_of_not_gt hsq,
      Nat.lt_trans hsep_chi hchi, hsl' ▸ hvL⟩

private theorem descendSplitStep_ft {w totalBits nSlice q cur rem : ℕ} {e : BTreeSliceEnv}
    {s : Memory.State} {isR : Bool} {lo hi : ℕ} {mf : ℕ → Option ℕ} {T : BTreeTree}
    (hv : BTreeEnvValid w totalBits nSlice e s) (hwf : Memory.WellFormed w s)
    (hal_rem : (extractBTreeSlice e nSlice s.mem).alloc + min (rem + 1) T.height ≤ nSlice)
    (hrt : T.rootIdx = cur)
    (hnf : metaCount ((extractBTreeSlice e nSlice s.mem).nodes cur).metaWord < 2 * e.tMin - 1)
    (hqlo : lo ≤ q) (hqhi : q ≤ hi) (hhi : hi < 2 ^ e.fpBits)
    (hT : ValidSubtree isR e.fpBits e.valLaneBits e.tMin
      (extractBTreeSlice e nSlice s.mem).alloc
      (extractBTreeSlice e nSlice s.mem).nodes lo hi mf T) :
    DescendSplitStepPre w (e, (cur, q)) s ∧
    Memory.FramedTriple w s (descendSplitStepGenProg (e, (cur, q))) 54 (e.writeRegion totalBits)
      (DescendStepPost w totalBits nSlice q cur rem (T.height - 1) 1 e mf s) := by
  set sl := extractBTreeSlice e nSlice s.mem
  have hal_le : sl.alloc ≤ nSlice := (Nat.le_add_right _ _).trans hal_rem
  have hcur_ns : cur < nSlice := (hrt ▸ hT.rootIdx_lt_alloc).trans_le hal_le
  refine ⟨⟨totalBits, nSlice, isR, lo, hi, mf, T, hv, hal_le, fun hpos =>
    (Nat.add_le_add_left (Nat.le_min.mpr ⟨Nat.succ_pos _, hpos⟩) sl.alloc).trans hal_rem,
    hrt, hnf, hqlo, hqhi, hhi, hT⟩, ?_⟩
  cases T with
  | leaf idx c0 =>
    obtain rfl : cur = idx := hrt.symm
    have hmeta : (sl.nodes cur).metaWord = mkNodeMeta true c0 := hT.2.1
    rcases hv.w_eq with rfl
    unfold descendSplitStepGenProg
    refine readBitsAtGenProg_framedTriple_bind (c₂ := 52) hv.w_pos _ _ _
      (nodeOff_lt hv hcur_ns) hv.frontier_le ?_
    rw [(node_reads_eq (e := e) (mem := s.mem) hcur_ns).1,
      ite_eq_left (hmeta ▸ Nat.add_mul_mod_self_left 1 2 c0)]
    exact .pure ⟨SliceFrame.refl hwf, rfl, hal_le, fun f => by
        cases f <;> simp only [sl, descendSplitToLeaf, hmeta, metaIsLeaf_mkNodeMeta, ↓reduceIte],
      isR, lo, hi, .leaf cur c0, by simpa only [BTreeTree.height, Nat.min_zero] using hal_rem,
      rfl, hnf, le_rfl, hqlo, hqhi, hhi, hT⟩
  | branch idx c0 cs =>
    obtain rfl : cur = idx := hrt.symm
    have hbr := descendSplitStep_branch_info hv hal_le hnf hqlo hqhi hhi hT
    by_cases hfull : metaCount (sl.nodes (laneGet e.valLaneBits (sl.nodes cur).valsWord
        (swarRank e.fpBits (2 * e.tMin) c0 q (sl.nodes cur).keysWord))).metaWord = 2 * e.tMin - 1
    · exact descendSplitStep_full_ft hv hwf hal_rem hT hbr hfull
    · obtain ⟨_, _, hmeta, _, _, _, _, hch_rt, hch_ns, _, _, hclo, hqchi, hchi, hch_ht, hch_v⟩ :=
        hbr
      refine descendSplitStep_nonleaf_ft (c₂ := 42) hv hcur_ns hmeta hch_ns ?_
      dsimp only
      rw [ite_eq_right (show (sl.nodes _).metaWord / 2 ≠ _ from hfull)]
      exact .pure ⟨SliceFrame.refl hwf, rfl, hal_le, fun f => by
          simp only [descendSplitToLeaf, hmeta, metaIsLeaf_mkNodeMeta, metaCount_mkNodeMeta,
            Bool.false_eq_true, ↓reduceIte]
          rw [ite_eq_right (by simpa only [beq_iff_eq] using hfull)],
        false, _, _, _, hal_rem.trans' (Nat.add_le_add_left
          (le_min (min_le_of_left_le (Nat.le_succ _))
            (min_le_of_right_le (hch_ht.trans (Nat.sub_le _ _)))) _),
        hch_rt.symm, lt_of_le_of_ne (hch_rt ▸ hch_v.root_metaCount_le)
          (by simpa only [← hch_rt] using hfull),
        hch_ht, hclo, hqchi, hchi, hch_v⟩

/-- Bounded iterative proactive-splitting root-to-leaf descent (`((e, (cur₀, q)), fuel) ↦
(leafIdx, q)`). -/
def descendSplitLoopProg : (BTreeSliceEnv × (ℕ × ℕ)) × ℕ → Memory.Prog (ℕ × ℕ)
  | ((e, st₀), fuel) => iterate descendSplitStepGenProg e fuel st₀

/-- Loop safety precondition for `descendSplitLoopProg` (`d = ((e, st₀), fuel)`). -/
def DescendSplitLoopPre (w : ℕ) : (BTreeSliceEnv × (ℕ × ℕ)) × ℕ → Memory.State → Prop
  | ((e, st₀), fuel), s =>
    iterationSafe descendSplitStepGenProg DescendSplitStepPre w e fuel st₀ s

/-- Uniform `Realizes .exact` certificate for `descendSplitLoopProg`. -/
theorem realizes_descendSplitLoop :
    Realizes .exact descendSplitLoopProg encode encode DescendSplitLoopPre (fun _ _ => 0) :=
  Realizes.iterate₀ encode encode realizes_descendSplitStepGen fun ⟨e, cur, q⟩ s => by
    simp only [descendSplitStepGenProg, memoryCost_bind', memoryCost_readBitsAtGenProg]
    omega

/-- `Memory.FramedTriple` specification of `descendSplitLoopProg` (`cost ≤ 54 * fuel`). -/
theorem descendSplitLoopProg_framedTriple {w totalBits nSlice fuel q : ℕ} {e : BTreeSliceEnv}
    {s : Memory.State} {mapFn : ℕ → Option ℕ} {T₀ : BTreeTree}
    (hv : BTreeEnvValid w totalBits nSlice e s) (hwf : Memory.WellFormed w s)
    (hal_ht : (extractBTreeSlice e nSlice s.mem).alloc + T₀.height ≤ nSlice)
    (hnf : metaCount ((extractBTreeSlice e nSlice s.mem).nodes T₀.rootIdx).metaWord <
      2 * e.tMin - 1)
    (hht_le : T₀.height ≤ fuel) (hq_lt : q < 2 ^ e.fpBits)
    (hT : ValidSubtree true e.fpBits e.valLaneBits e.tMin
      (extractBTreeSlice e nSlice s.mem).alloc
      (extractBTreeSlice e nSlice s.mem).nodes 0 (2 ^ e.fpBits - 1) mapFn T₀) :
    let sl := extractBTreeSlice e nSlice s.mem
    let prog := descendSplitLoopProg ((e, (T₀.rootIdx, q)), fuel)
    DescendSplitLoopPre w ((e, (T₀.rootIdx, q)), fuel) s ∧
    Memory.FramedTriple w s prog (54 * fuel) (e.writeRegion totalBits) fun res t =>
      Memory.WellFormed w t ∧ t.frontier = s.frontier ∧
      (∀ off width,
        (off + width ≤ e.sliceBitOff ∨ e.sliceBitOff + btreeSliceBits e nSlice ≤ off) →
        readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem) ∧
      (∀ a, a ∉ e.writeRegion totalBits → t.mem a = s.mem a) ∧
      (extractBTreeSlice e nSlice t.mem, res.1) =
        descendSplitToLeaf e.fpBits e.valLaneBits e.tMin fuel sl T₀.rootIdx q ∧
      res.2 = q ∧
      (extractBTreeSlice e nSlice t.mem).alloc ≤ nSlice ∧
      ∃ (isR' : Bool) (cntL loL hiL : ℕ),
        cntL < 2 * e.tMin - 1 ∧ loL ≤ q ∧ q ≤ hiL ∧ hiL < 2 ^ e.fpBits ∧
        ValidSubtree isR' e.fpBits e.valLaneBits e.tMin
          (extractBTreeSlice e nSlice t.mem).alloc
          (extractBTreeSlice e nSlice t.mem).nodes loL hiL mapFn (.leaf res.1 cntL) := by
  intro sl prog
  refine Memory.FramedTriple.iterate
    (fun k => DescendStepPost w totalBits nSlice q T₀.rootIdx (fuel - k) (fuel - k) k e mapFn s)
    ⟨SliceFrame.refl hwf, rfl, (Nat.le_add_right _ _).trans hal_ht, fun _ => rfl,
      true, 0, 2 ^ e.fpBits - 1, T₀, (Nat.add_le_add_left (Nat.min_le_right _ _) _).trans hal_ht,
      rfl, hnf, Nat.sub_zero fuel ▸ hht_le, Nat.zero_le q, Nat.le_sub_one_of_lt hq_lt,
      Nat.sub_one_lt (Nat.two_pow_pos _).ne', hT⟩
    (fun k hk ⟨cur, q'⟩ t ⟨hsf_t, hq_t, _, hdesc,
        isR, lo, hi, T, hal_rem, hrt_t, hnf_t, hht_t, hqlo, hqhi, hhi_t, hv_T⟩ _ => by
      subst hq_t
      rw [show fuel - k = (fuel - (k + 1)) + 1 by omega] at hal_rem
      obtain ⟨hpre, hstep⟩ := descendSplitStep_ft (rem := fuel - (k + 1))
        (hv.of_frontier hsf_t.2.1.symm.le) hsf_t.1 hal_rem hrt_t hnf_t hqlo hqhi hhi_t hv_T
      exact ⟨hpre, hstep.mono le_rfl fun res t' ⟨hsf', hq', hal', hd',
          isR', lo', hi', T', hrem', hrt', hnf', hht', hlo', hhi', hlt', hv'⟩ =>
        ⟨hsf_t.trans hsf', hq', hal', fun f => (Nat.succ_add f k ▸ hdesc (f + 1)).trans (hd' f),
          isR', lo', hi', T', hrem', hrt', hnf', by omega, hlo', hhi', hlt', hv'⟩⟩)
    fun res t ⟨⟨hwf_t, hfr_t, hdj_t, hmem_t⟩, hq_t, hal_t, hdesc, isR, lo, hi, T, _, hrt_t, hnf_t,
        hht_t, hqlo, hqhi, hhi_t, hv_T⟩ _ => by
      cases T with
      | branch =>
        simp only [BTreeTree.height, Nat.sub_self] at hht_t
        omega
      | leaf idx cnt =>
        obtain rfl : idx = res.1 := hrt_t
        exact ⟨hwf_t, hfr_t, hdj_t, hmem_t, (Nat.zero_add fuel ▸ hdesc 0).symm, hq_t, hal_t,
          isR, cnt, lo, hi, by rwa [hv_T.2.1, metaCount_mkNodeMeta] at hnf_t,
          hqlo, hqhi, hhi_t, hv_T⟩

private example :
    ∃ (e : BTreeSliceEnv) (s₀ s₁ s₂ s₃ : Memory.State) (leafIdx : ℕ),
      Memory.FramedTriple 128 s₀ (ensureRootSliceGenProg e) 22 (e.writeRegion 4000)
        (fun _ t => t = s₁) ∧
      Memory.FramedTriple 128 s₁ (splitRootIfFullGenProg e) 50 (e.writeRegion 4000)
        (fun _ t => t = s₂) ∧
      DescendSplitLoopPre 128 ((e, ((extractBTreeSlice e 48 s₂.mem).root, 3)), hMaxBTree) s₂ ∧
      Memory.FramedTriple 128 s₂
        (descendSplitLoopProg ((e, ((extractBTreeSlice e 48 s₂.mem).root, 3)), hMaxBTree))
        (54 * hMaxBTree) (e.writeRegion 4000) (fun r t => r = (leafIdx, 3) ∧ t = s₃) ∧
      (∀ off width,
        (off + width ≤ e.sliceBitOff ∨ e.sliceBitOff + btreeSliceBits e 48 ≤ off) →
        readBitsAt e.streamBase off width 128 s₃.mem =
          readBitsAt e.streamBase off width 128 s₀.mem) := by
  let e : BTreeSliceEnv := ⟨128, 0, 0, 4, 6, 4, 3⟩
  let sInit : Memory.State := { mem := fun _ => 0, frontier := 50 }
  have hvInit : BTreeEnvValid 128 4000 48 e sInit :=
    ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, (by decide : 0 + btreeSliceBits e 48 < 2 ^ 12).trans
        (Nat.pow_lt_pow_right (by decide) (by decide)), by decide⟩
  obtain ⟨_, s₀, _, _, -, _, hwf₀, hfr₀, ha₀, _, hrep₀, _, _⟩ :=
    (btreeResetGenProg_framedTriple hvInit ⟨by decide, fun _ => Nat.two_pow_pos 128⟩).exists_eq
  have hv₀ := hvInit.of_frontier hfr₀.symm.le
  obtain ⟨ha0_pos, ha0_eq, T₀, hT0_rt, hT0_ht, hT0⟩ := ensureRootSlice_rep hrep₀
  obtain ⟨_, s₁, _, _, hens, _, hwf₁, hfr₁, hsl₁, hdj₁, _⟩ :=
    (ensureRootSliceGenProg_framedTriple hv₀ hwf₀).exists_eq
  have hv₁ := hv₀.of_frontier hfr₁.symm.le
  have ha1 : (extractBTreeSlice e 48 s₁.mem).alloc = 1 := by
    rw [hsl₁, ha0_eq, ha₀]
    rfl
  rw [← hsl₁] at hT0 hT0_rt
  obtain ⟨_, s₂, _, _, hsp, _, hwf₂, hfr₂, hsl₂, hdj₂, _⟩ :=
    (splitRootIfFullGenProg_framedTriple hv₁ hwf₁
      ((hT0_rt ▸ hT0.rootIdx_lt_alloc).trans_le (ha1 ▸ by decide))
      (fun _ => ha1 ▸ by decide)).exists_eq
  obtain ⟨_, ha1_le, _, T₁, hT1_rt, hT1_nf, hT1_ht, _, hT1⟩ := splitRootIfFull_spec hv₀.tMin_ge
    (hsl₁ ▸ ha0_pos) (by
      rw [ha1]
      decide) hT0_rt hT0
  rw [← hsl₂] at ha1_le hT1_rt hT1_nf hT1
  obtain ⟨hsafe, hloop⟩ := descendSplitLoopProg_framedTriple (fuel := hMaxBTree) (q := 3)
    (hv₁.of_frontier hfr₂.symm.le) hwf₂
    ((Nat.add_le_add ha1_le (hT1_ht.trans hT0_ht)).trans (ha1 ▸ hMaxBTree_eq ▸ by decide))
    (hT1_rt ▸ hT1_nf) (hT1_ht.trans hT0_ht) (by decide) hT1
  obtain ⟨⟨leafIdx, _⟩, s₃, -, -, hlp_ft, -, _, _, hdj₃, _, _, hq', _⟩ := hloop.exists_eq
  exact ⟨e, s₀, s₁, s₂, s₃, leafIdx, hens.mono le_rfl fun _ _ h => h.2,
    hsp.mono le_rfl fun _ _ h => h.2, hT1_rt ▸ hsafe,
    hT1_rt ▸ hlp_ft.mono le_rfl fun r t ⟨hr, ht⟩ => ⟨hr.trans (hq' ▸ rfl), ht⟩,
    fun o wi hd => (hdj₃ o wi hd).trans ((hdj₂ o wi hd).trans (hdj₁ o wi hd))⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree

end
