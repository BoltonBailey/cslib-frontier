/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBTreeProg.Layout
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBTreeProg.SplitOps

/-!
# Root Initialization and Proactive Root Split (`ensureAndSplitRootLayoutProg`)

Implements and certifies initializing an empty slice (`alloc = 0`) to a single empty leaf or
proactively splitting a full `(2t - 1)`-key root, framed on a `BTreeSliceRef` slice.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.Realization.WordEncoding (encode)
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.StateTransitionSpec (clientState_bind clientResult_bind)
open Cslib.DataStructure.Dictionary.SuccinctWhp

/-- Opaque empty-root initialization subroutine for `ensureAndSplitRootLayoutProg`. -/
@[irreducible] private def initEmptyRootLayoutOpProg (r : BTreeSliceRef) : Memory.Prog (ℕ × ℕ) := do
  let z0 ← pure 0
  let z1 ← pure 1
  writeNodeLayoutOpProg ((r, z0), ⟨z1, z0, z0⟩)
  writeSliceHeaderLayoutProg (r, (z1, z0))
  pure (z1, z0)

/-- Opaque full-root split subroutine for `ensureAndSplitRootLayoutProg`. -/
@[irreducible] private def splitFullRootLayoutOpProg :
    BTreeSliceRef × ((ℕ × ℕ) × BTreeNode) → Memory.Prog (ℕ × ℕ)
  | (r, ((al, root), rootNd)) => do
    let wK ← pure (r.fpBits + 2)
    let sp ← splitNodeLayoutOpProg (((wK, r.wValLane), r.tMin), rootNd)
    let leftIdx ← pure al
    let rightIdx ← pure (al + 1)
    let newAlloc ← pure (al + 2)
    let rShift ← pure (rightIdx <<< r.wValLane)
    let newVals ← pure (leftIdx + rShift)
    let mRoot ← pure 2
    let sepRight ← pure sp.2
    writeSplitFourLayoutProg (r, (((leftIdx, sp.1), (rightIdx, sepRight.2)),
      ((root, ⟨mRoot, sepRight.1, newVals⟩), newAlloc)))
    pure (newAlloc, root)

/-- Precondition for `ensureAndSplitRootLayoutProg` (`d = r`). -/
@[expose] def EnsureRootLayoutPre (w : ℕ) (r : BTreeSliceRef) (s : Memory.State) : Prop :=
  ∃ B sl mf,
    r.Valid B w ∧
    r.MemRep B.nSlice sl s.mem ∧
    BTreeSliceValid r.fpBits r.wValLane r.tMin sl mf ∧
    sl.alloc + 2 ≤ B.nSlice

/-- Parameter-free `splitRootIfFull ∘ ensureRootSlice` on `BTreeSliceRef`, returning
`(alloc1, root1)`. -/
@[irreducible] def ensureAndSplitRootLayoutProg (r : BTreeSliceRef) : Memory.Prog (ℕ × ℕ) := do
  let hdr ← readSliceHeaderLayoutProg r
  let z0 ← pure 0
  if hdr.1 = z0 then
    initEmptyRootLayoutOpProg r
  else do
    let rootNd ← readBTreeNodeLayoutProg (r, hdr.2)
    let cnt ← pure (rootNd.metaWord / 2)
    let fullCnt ← pure (2 * r.tMin - 1)
    if cnt = fullCnt then
      splitFullRootLayoutOpProg (r, (hdr, rootNd))
    else
      pure hdr

private theorem ensureAndSplitRoot_red {r : BTreeSliceRef} {B : BTreePoolBounds} {w : ℕ}
    {sl : BTreeSlice} {s : Memory.State} (hv : r.Valid B w)
    (hrep : r.MemRep B.nSlice sl s.mem) (hrt_lt : sl.alloc ≠ 0 → sl.root < sl.alloc) :
    let prog := ensureAndSplitRootLayoutProg r
    let k := if sl.alloc = 0 then initEmptyRootLayoutOpProg r
      else if metaCount (sl.nodes sl.root).metaWord = 2 * r.tMin - 1
        then splitFullRootLayoutOpProg (r, ((sl.alloc, sl.root), sl.nodes sl.root))
        else pure (sl.alloc, sl.root)
    (Memory.spec 0).clientState s prog = (Memory.spec 0).clientState s k ∧
    (Memory.spec 0).clientResult s prog = (Memory.spec 0).clientResult s k ∧
    memoryCost prog s ≤ 10 + memoryCost k s ∧
    (Memory.RWConfined (r.ownedSet B) (r.ownedSet B) s k →
      Memory.RWConfined (r.ownedSet B) (r.ownedSet B) s prog) ∧
    (r.inFrontier B s.frontier →
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s k) →
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog)) := by
  have hcsH := clientState_readSliceHeaderLayout r s
  have hresH := clientResult_readSliceHeaderLayout hrep
  have hrwH : Memory.RWConfined (r.ownedSet B) (r.ownedSet B) s _ :=
    (rwConfined_readSliceHeaderLayout hv.w_pos hv.hhdrIdx).mono
      Set.subset_union_left (Set.empty_subset _)
  unfold ensureAndSplitRootLayoutProg
  by_cases ha0 : sl.alloc = 0
  · simp only [pure_bind, ha0, ↓reduceIte, clientState_bind, clientResult_bind,
      memoryCost_bind', memoryCost_readSliceHeaderLayout, hcsH, hresH]
    exact ⟨trivial, trivial, by omega,
      fun hk => hrwH.bind_same (by simpa only [hcsH, hresH, ha0, ↓reduceIte] using hk),
      fun hfr hvh => by
        rw [validHistory_bind', hcsH, hresH, ite_eq_left ha0]
        exact ⟨(framedTriple_readSliceHeaderLayout hv hfr hrep).validHistory, hvh⟩⟩
  · have hrt_lt := hrt_lt ha0
    have hcsN := clientState_readBTreeNodeLayout (r, sl.root) s
    have hresN := clientResult_readBTreeNodeLayout hrt_lt hrep
    have hm_div : (sl.nodes sl.root).metaWord / 2 = metaCount (sl.nodes sl.root).metaWord := rfl
    simp only [pure_bind, ha0, ↓reduceIte, clientState_bind, clientResult_bind,
      memoryCost_bind', memoryCost_readSliceHeaderLayout, memoryCost_readBTreeNodeLayout,
      hcsH, hresH, hcsN, hresN, hm_div]
    exact ⟨trivial, trivial, by omega,
      fun hk => hrwH.bind_same (by
        simp only [hcsH, hresH, ha0, ↓reduceIte]
        exact Memory.RWConfined.bind_same ((rwConfined_readBTreeNodeLayout hv.w_pos
          (hrt_lt.trans_le hrep.1) hv.hnodeRange).mono Set.subset_union_right (Set.empty_subset _))
          (by simpa only [hcsN, hresN, hm_div] using hk)),
      fun hfr hvh => by
        rw [validHistory_bind', hcsH, hresH, ite_eq_right ha0, validHistory_bind', hcsN, hresN,
          hm_div]
        exact ⟨(framedTriple_readSliceHeaderLayout hv hfr hrep).validHistory,
          (framedTriple_readBTreeNodeLayout hv hfr hrt_lt hrep).validHistory, hvh⟩⟩

private theorem ensureRoot_empty_core {r : BTreeSliceRef} {B : BTreePoolBounds} {w : ℕ}
    {sl : BTreeSlice} {s : Memory.State} (hv : r.Valid B w)
    (hrep : r.MemRep B.nSlice sl s.mem) (ha0 : sl.alloc = 0) (hns : 1 ≤ B.nSlice) :
    let prog := ensureAndSplitRootLayoutProg r
    let sl1 := splitRootIfFull r.fpBits r.wValLane r.tMin (ensureRootSlice sl)
    let s' := (Memory.spec 0).clientState s prog
    (s'.frontier = s.frontier ∧
     (Memory.spec 0).clientResult s prog = (sl1.alloc, sl1.root) ∧
     memoryCost prog s ≤ 50 ∧
     Memory.RWConfined (r.ownedSet B) (r.ownedSet B) s prog ∧
     r.MemRep B.nSlice sl1 s'.mem ∧
     sl1.alloc ≤ sl.alloc + 2 ∧
     (∃ T1 : BTreeTree, T1.rootIdx = sl1.root ∧ T1.height ≤ hMaxBTree ∧
       metaCount (sl1.nodes sl1.root).metaWord < 2 * r.tMin - 1 ∧
       ValidSubtree true r.fpBits r.wValLane r.tMin
         sl1.alloc sl1.nodes 0 (2 ^ r.fpBits - 1) (fun _ => none) T1) ∧
     r.NodeEntryFrame B sl1.alloc s.mem s'.mem ∧
     r.HdrEntryFrame B true s.mem s'.mem ∧
     ∀ a, a ∉ r.ownedSet B → s'.mem a = s.mem a) ∧
    (Memory.WellFormed w s → r.inFrontier B s.frontier →
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
      Memory.WellFormed w s') := by
  obtain ⟨hcs, hres, hmc, hrw, hvh⟩ := ensureAndSplitRoot_red hv hrep (fun h => absurd ha0 h)
  have ht3 := hv.htMin
  simp only [ha0, ↓reduceIte, initEmptyRootLayoutOpProg, writeNodeLayoutOpProg_eq,
    pure_bind] at hcs hres hmc hrw hvh
  obtain ⟨_, hselfN, hothN, houtN⟩ := writeBTreeNodeLayout_memRep (u := 0) (nd := ⟨1, 0, 0⟩)
    hv hns (by grind) (Nat.two_pow_pos _) (Nat.two_pow_pos _) (s := s)
  set s1 := (Memory.spec 0).clientState s (writeBTreeNodeLayoutProg ((r, 0), ⟨1, 0, 0⟩))
  obtain ⟨_, hrepH, hhefH, houtH⟩ := writeSliceHeaderLayout_memRep (newA := 1) (newR := 0)
    (nodes := Function.update sl.nodes 0 ⟨1, 0, 0⟩) hv hns (Nat.zero_le _)
    (fun u hu => by simpa [Nat.lt_one_iff.mp hu] using hselfN) (s := s1)
  have hrw_all := hrw (((rwConfined_writeBTreeNodeLayout hv.w_pos hns hv.hnodeRange).mono
    Set.subset_union_right Set.subset_union_right).bind_same
    (((rwConfined_writeSliceHeaderLayout hv.w_pos hv.hhdrIdx).mono
      Set.subset_union_left Set.subset_union_left).bind_same (.pure _)))
  simp only [clientState_bind, clientResult_bind, memoryCost_bind', memoryCost_writeBTreeNodeLayout,
    memoryCost_writeSliceHeaderLayout, memoryCost_pure, StateTransitionSpec.clientState_pure,
    StateTransitionSpec.clientResult_pure] at hcs hres hmc
  refine ⟨?_, fun hwf hfr => ?_⟩
  · rw [show splitRootIfFull r.fpBits r.wValLane r.tMin (ensureRootSlice sl) =
        ⟨1, 0, Function.update sl.nodes 0 ⟨1, 0, 0⟩⟩ by
      simp [ensureRootSlice, splitRootIfFull, ha0, mkNodeMeta, metaCount,
        show 0 ≠ 2 * r.tMin - 1 by omega]]
    dsimp only
    exact ⟨hrw_all.frontier_eq, hres, by omega, hrw_all, hcs ▸ hrepH, by omega,
      ⟨.leaf 0 0, rfl, by simp [BTreeTree.height], by grind [metaCount],
        by simp [ValidSubtree, mkNodeMeta]⟩,
      hcs ▸ BTreeSliceRef.NodeEntryFrame.of_hdrOut hv (fun i hi hor => hothN i hi (by omega)) houtH,
      fun i hi h1 h2 => hcs ▸ (hhefH i hi h1 h2).trans (hv.rdHdr_congr_of_nodeOut hi houtN),
      fun _ ha => hrw_all.mem_eq_of_not_mem ha⟩
  · have ft1 := framedTriple_writeBTreeNodeLayout_wf (u := 0) (nd := ⟨1, 0, 0⟩) hv hwf hfr hns
    have ft2 := framedTriple_writeSliceHeaderLayout_wf (newA := 1) (newR := 0) hv ft1.post
      (hfr.trans ft1.frontier_le)
    rw [clientState_width w _ s] at ft2
    exact ⟨hvh hfr
        (by simpa only [validHistory_bind'] using ⟨ft1.validHistory, ft2.validHistory, trivial⟩),
      hcs.symm ▸ clientState_width w _ s1 ▸ ft2.post⟩

private theorem ensureRoot_split_core {r : BTreeSliceRef} {B : BTreePoolBounds} {w : ℕ}
    {sl : BTreeSlice} {T : BTreeTree} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (ha_pos : 1 ≤ sl.alloc) (hrt : T.rootIdx = sl.root) (hht_T : T.height < hMaxBTree)
    (hT : ValidSubtree true r.fpBits r.wValLane r.tMin sl.alloc sl.nodes 0 (2 ^ r.fpBits - 1) mf T)
    (halloc : sl.alloc + 2 ≤ B.nSlice)
    (hfull : metaCount (sl.nodes sl.root).metaWord = 2 * r.tMin - 1) :
    let prog := ensureAndSplitRootLayoutProg r
    let sl1 := splitRootIfFull r.fpBits r.wValLane r.tMin (ensureRootSlice sl)
    let s' := (Memory.spec 0).clientState s prog
    (s'.frontier = s.frontier ∧
     (Memory.spec 0).clientResult s prog = (sl1.alloc, sl1.root) ∧
     memoryCost prog s ≤ 50 ∧
     Memory.RWConfined (r.ownedSet B) (r.ownedSet B) s prog ∧
     r.MemRep B.nSlice sl1 s'.mem ∧
     sl1.alloc ≤ sl.alloc + 2 ∧
     (∃ T1 : BTreeTree, T1.rootIdx = sl1.root ∧ T1.height ≤ hMaxBTree ∧
       metaCount (sl1.nodes sl1.root).metaWord < 2 * r.tMin - 1 ∧
       ValidSubtree true r.fpBits r.wValLane r.tMin
         sl1.alloc sl1.nodes 0 (2 ^ r.fpBits - 1) mf T1) ∧
     r.NodeEntryFrame B sl1.alloc s.mem s'.mem ∧
     r.HdrEntryFrame B true s.mem s'.mem ∧
     ∀ a, a ∉ r.ownedSet B → s'.mem a = s.mem a) ∧
    (Memory.WellFormed w s → r.inFrontier B s.frontier →
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
      Memory.WellFormed w s') := by
  have ha_ne : sl.alloc ≠ 0 := by omega
  obtain ⟨hcs, hres, hmc, hrw, hvh⟩ :=
    ensureAndSplitRoot_red hv hrep (fun _ => hrt ▸ hT.rootIdx_lt_alloc)
  obtain ⟨_, _, _, _, hk_rt, hv_rt, _⟩ := validSubtree_root_bounds_gen
    (Nat.le_of_succ_le hv.two_le_tMin) hv.hmetaCap (Nat.sub_lt (Nat.two_pow_pos _) one_pos) hT
  have halloc_val : sl.alloc + 1 < 2 ^ r.wValLane := by grind
  obtain ⟨hlM, hlK, hlV, hsep_lt, hrM, hrK, hrV⟩ :=
    splitFullNode_bits_lt_gen hv (hv.hwKeys ▸ hrt ▸ hk_rt) (hv.hwVals ▸ hrt ▸ hv_rt)
  obtain ⟨_, _, _, T1, hT1_rt, hT1_nf, hT1_ht, _, hv1⟩ :=
    splitRootIfFull_spec hv.htMin ha_pos halloc_val hrt hT
  set sp := splitFullNode r.fpBits r.wValLane r.tMin (sl.nodes sl.root)
  let newRootNd : BTreeNode := ⟨2, sp.sep, sl.alloc + ((sl.alloc + 1) <<< r.wValLane)⟩
  obtain ⟨hfr4, hmc4, hrw4, hrep4, hnf4, hhef4, hout4⟩ := threeNodeWrites_and_alloc_layout
    (newA := sl.alloc + 2) (idx1 := sl.alloc) (idx2 := sl.alloc + 1) (idx3 := sl.root)
    (nd1 := sp.left) (nd2 := sp.right) (nd3 := newRootNd) hv hrep (by omega) (by omega)
    (by omega) (by omega) (fun _ _ => by omega) hlM hlK hlV hrM hrK hrV (by grind)
    (hsep_lt.trans_le (Nat.pow_le_pow_right (by decide)
      (hv.hwKeys ▸ Nat.le_mul_of_pos_left _ (by grind))))
    (hv.hwVals ▸ (rootValsWord_lt halloc_val).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by grind)))) (s := s)
  rw [← writeSplitFourLayoutProg_eq] at hfr4 hmc4 hrw4 hrep4 hnf4 hhef4 hout4
  have hsl1_eq : splitRootIfFull r.fpBits r.wValLane r.tMin sl =
      ⟨sl.alloc + 2, sl.root, Function.update (Function.update (Function.update sl.nodes sl.alloc
        sp.left) (sl.alloc + 1) sp.right) sl.root newRootNd⟩ := by
    simp [splitRootIfFull, hfull, mkNodeMeta, sp, newRootNd]
  have hsp_eq : splitFullRootLayoutOpProg (r, ((sl.alloc, sl.root), sl.nodes sl.root)) =
      (writeSplitFourLayoutProg (r, (((sl.alloc, sp.left), (sl.alloc + 1, sp.right)),
        ((sl.root, newRootNd), sl.alloc + 2))) >>= fun _ => pure (sl.alloc + 2, sl.root)) := by
    simp only [splitFullRootLayoutOpProg, pure_bind]
    rw [splitNodeLayoutOpProg, splitFullNodeScalarProg_eq_pure, pure_bind]
  rw [ite_eq_right ha_ne, ite_eq_left hfull, hsp_eq] at hcs hres hmc hrw hvh
  simp only [clientState_bind, clientResult_bind, memoryCost_bind', hmc4,
    StateTransitionSpec.clientState_pure, StateTransitionSpec.clientResult_pure,
    memoryCost_pure] at hcs hres hmc
  refine ⟨?_, fun hwf hfr => ?_⟩
  · simp only [ensureRootSlice, ha_ne, ↓reduceIte, hsl1_eq]
    rw [hsl1_eq] at hT1_rt hT1_nf hv1
    exact ⟨hcs ▸ hfr4, hres, by omega, hrw (hrw4.bind_same (.pure _)),
      hcs ▸ hrep4, by omega, ⟨T1, hT1_rt, by omega, hT1_nf, hv1⟩,
      hcs ▸ hnf4, fun i hi h1 _ => hcs ▸ hhef4 i hi h1 (by simp), hcs ▸ hout4⟩
  · obtain ⟨hvh4, hwf4⟩ := threeNodeWrites_and_alloc_layout_validHistory hv hwf hfr
      (newA := sl.alloc + 2) (idx1 := sl.alloc) (idx2 := sl.alloc + 1) (idx3 := sl.root)
      (nd1 := sp.left) (nd2 := sp.right) (nd3 := newRootNd) (by omega) (by omega) (by omega)
    rw [← writeSplitFourLayoutProg_eq] at hvh4 hwf4
    exact ⟨hvh hfr (by simpa only [validHistory_bind'] using ⟨hvh4, trivial⟩), hcs ▸ hwf4⟩

/-- Full specification of `ensureAndSplitRootLayoutProg` (frontier-free for `realize`). -/
theorem ensureAndSplitRootLayoutProg_spec {r : BTreeSliceRef} {B : BTreePoolBounds} {w : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (hsl : BTreeSliceValid r.fpBits r.wValLane r.tMin sl mf)
    (halloc : sl.alloc + 2 ≤ B.nSlice) :
    let prog := ensureAndSplitRootLayoutProg r
    let sl1 := splitRootIfFull r.fpBits r.wValLane r.tMin (ensureRootSlice sl)
    let s' := (Memory.spec 0).clientState s prog
    s'.frontier = s.frontier ∧
    (Memory.spec 0).clientResult s prog = (sl1.alloc, sl1.root) ∧
    memoryCost prog s ≤ 50 ∧
    Memory.RWConfined (r.ownedSet B) (r.ownedSet B) s prog ∧
    r.MemRep B.nSlice sl1 s'.mem ∧
    sl1.alloc ≤ sl.alloc + 2 ∧
    (∃ T1 : BTreeTree,
      T1.rootIdx = sl1.root ∧
      T1.height ≤ hMaxBTree ∧
      metaCount (sl1.nodes sl1.root).metaWord < 2 * r.tMin - 1 ∧
      ValidSubtree true r.fpBits r.wValLane r.tMin
        sl1.alloc sl1.nodes 0 (2 ^ r.fpBits - 1) mf T1) ∧
    r.NodeEntryFrame B sl1.alloc s.mem s'.mem ∧
    r.HdrEntryFrame B true s.mem s'.mem ∧
    ∀ a, a ∉ r.ownedSet B → s'.mem a = s.mem a := by
  rcases hsl with ⟨ha0, rfl⟩ | ⟨ha_pos, T, hrt, hht_T, hT⟩
  · exact (ensureRoot_empty_core hv hrep ha0 (by omega)).1
  · by_cases hfull : metaCount (sl.nodes sl.root).metaWord = 2 * r.tMin - 1
    · exact (ensureRoot_split_core hv hrep ha_pos hrt hht_T hT halloc hfull).1
    · have ha_ne : sl.alloc ≠ 0 := by omega
      obtain ⟨hcs, hres, hmc, hrw, -⟩ :=
        ensureAndSplitRoot_red hv hrep (fun _ => hrt ▸ hT.rootIdx_lt_alloc)
      simp only [ha_ne, hfull, ↓reduceIte, StateTransitionSpec.clientState_pure,
        StateTransitionSpec.clientResult_pure, memoryCost_pure] at hcs hres hmc hrw
      simp only [show splitRootIfFull r.fpBits r.wValLane r.tMin (ensureRootSlice sl) = sl by
        simp [ensureRootSlice, ha_ne, splitRootIfFull, hfull], hcs]
      exact ⟨trivial, hres, by omega, hrw (.pure _), hrep, by omega,
        ⟨T, hrt, hht_T.le, lt_of_le_of_ne (hrt ▸ hT.root_metaCount_le) hfull, hT⟩,
        fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => trivial⟩

theorem ensureAndSplitRootLayout_validHistory {r : BTreeSliceRef} {B : BTreePoolBounds} {w : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hwf : Memory.WellFormed w s) (hfr : r.inFrontier B s.frontier)
    (hrep : r.MemRep B.nSlice sl s.mem)
    (hsl : BTreeSliceValid r.fpBits r.wValLane r.tMin sl mf)
    (halloc : sl.alloc + 2 ≤ B.nSlice) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (ensureAndSplitRootLayoutProg r)) ∧
    Memory.WellFormed w ((Memory.spec 0).clientState s (ensureAndSplitRootLayoutProg r)) := by
  rcases hsl with ⟨ha0, _⟩ | ⟨ha_pos, T, hrt, hht_T, hT⟩
  · exact (ensureRoot_empty_core hv hrep ha0 (by omega)).2 hwf hfr
  · by_cases hfull : metaCount (sl.nodes sl.root).metaWord = 2 * r.tMin - 1
    · exact (ensureRoot_split_core hv hrep ha_pos hrt hht_T hT halloc hfull).2 hwf hfr
    · have ha_ne : sl.alloc ≠ 0 := by omega
      obtain ⟨hcs, -, -, -, hvh⟩ :=
        ensureAndSplitRoot_red hv hrep (fun _ => hrt ▸ hT.rootIdx_lt_alloc)
      rw [ite_eq_right ha_ne, ite_eq_right hfull] at hcs hvh
      exact ⟨hvh hfr trivial, by simpa only [hcs, StateTransitionSpec.clientState_pure] using hwf⟩

theorem realizesBounded_ensureAndSplitRootLayout :
    RealizesBounded .exact ensureAndSplitRootLayoutProg
      (encode (α := BTreeSliceRef)) (encode (α := ℕ × ℕ))
      EnsureRootLayoutPre (fun _ _ => 0) := by
  unfold ensureAndSplitRootLayoutProg initEmptyRootLayoutOpProg splitFullRootLayoutOpProg
  set_option realize.tidy true in
  realize [realizesBounded_readSliceHeaderLayout, realizesBounded_writeNodeLayoutOp,
    realizesBounded_writeSliceHeaderLayout, realizesBounded_readBTreeNodeLayout,
    realizesBounded_splitNodeLayoutOp, realizesBounded_writeSplitFourLayout]
  all_goals
    obtain ⟨B, sl, mf, hv, hrep, hsl, halloc⟩ := h
    rcases hv.hwEq with rfl
    have := hv.htMin
    have := hv.hnSliceVal
    simp only [clientState_readSliceHeaderLayout d s, clientResult_readSliceHeaderLayout hrep] at *
    rcases hsl with ⟨ha0, _⟩ | ⟨_, T, hrt, _, hT⟩
    · first | exact hv.one_lt_pow_w | exact ⟨B, hv⟩ | exact ⟨B, hv, by omega⟩ | omega
    · have hrt_lt : sl.root < sl.alloc := hrt ▸ hT.rootIdx_lt_alloc
      try simp only [clientResult_readBTreeNodeLayout hrt_lt hrep] at *
      first
      | exact hv.two_lt_pow_w | exact hv.fits_two_tMin | exact hv.fits_fpBits_add_two
      | exact hv.fits_of_le_nSlice (by omega)
      | (have hfit2 : sl.alloc + ((sl.alloc + 1) <<< d.wValLane) < 2 ^ d.w :=
           (rootValsWord_lt (by omega)).trans
             (Nat.pow_lt_pow_right (by decide) (hv.mul_val_lt (by omega)))
         first | exact (Nat.le_add_left _ _).trans_lt hfit2 | exact hfit2)
      | exact ⟨B, hv⟩ | exact ⟨B, hv, by omega⟩ | grind

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
