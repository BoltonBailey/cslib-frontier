/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBTreeProg.Layout
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBTreeProg.SplitOps
import CslibFrontier.Tactic.ValidProg

/-!
# Top-Down Proactive-Splitting Descent (`descendSplitLoopLayoutProg`)

Implements and certifies top-down proactive-splitting B+-tree descent (`descendSplitToLeaf`):
descending from a non-full internal node to a guaranteed non-full leaf via
`RealizesBounded.iterate₀`, proactively splitting any full child along the search path, framed
on a `BTreeSliceRef`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Finset
open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.Realization.WordEncoding (encode)
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.StateTransitionSpec (clientState_bind clientResult_bind)
open Cslib.DataStructure.Dictionary.SuccinctWhp

private def SplitFullChildLayoutPre (w : ℕ) :
    ((BTreeSliceRef × ℕ) × (ℕ × ℕ)) × (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × BTreeNode)) →
    Memory.State → Prop
  | (((r, _), (al, cur)), (((c0, rk), (pKW, pVW)), (childIdx, _))), _ =>
    ∃ B, r.Valid B w ∧ al + 1 ≤ B.nSlice ∧ cur < al ∧ childIdx < al ∧
      c0 < 2 * r.tMin - 1 ∧ rk ≤ c0 ∧
      pKW < 2 ^ (c0 * (r.fpBits + 2)) ∧ pVW < 2 ^ ((c0 + 1) * r.wValLane)

/-- Opaque full-child split-and-link subroutine for `descendSplitStepLayoutProg`. -/
@[irreducible] private def splitFullChildLayoutOpProg :
    ((BTreeSliceRef × ℕ) × (ℕ × ℕ)) × (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × BTreeNode)) →
    Memory.Prog (ℕ × ℕ)
  | (((r, q), (al, cur)), (((c0, rk), (pKW, pVW)), (childIdx, childNd))) => do
    let wK ← pure (r.fpBits + 2)
    let sp ← splitNodeLayoutOpProg (((wK, r.wValLane), r.tMin), childNd)
    let rightIdx ← pure al
    let newAlloc ← pure (al + 1)
    let pMeta ← pure (2 * (c0 + 1))
    let sepRight ← pure sp.2
    let sep ← pure sepRight.1
    let pKeys ← wordInsertOpProg (((wK, rk), sep), pKW)
    let r1 ← pure (rk + 1)
    let pVals ← wordInsertOpProg (((r.wValLane, r1), rightIdx), pVW)
    writeSplitFourLayoutProg (r, (((childIdx, sp.1), (rightIdx, sepRight.2)),
      ((cur, ⟨pMeta, pKeys, pVals⟩), newAlloc)))
    if sep < q then
      pure (newAlloc, rightIdx)
    else
      pure (newAlloc, childIdx)

private theorem realizesBounded_splitFullChildLayoutOp :
    RealizesBounded .exact splitFullChildLayoutOpProg
      (encode (α := ((BTreeSliceRef × ℕ) × (ℕ × ℕ)) ×
        (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × BTreeNode))))
      (encode (α := ℕ × ℕ)) SplitFullChildLayoutPre (fun _ _ => 0) := by
  unfold splitFullChildLayoutOpProg
  realize [realizesBounded_splitNodeLayoutOp, realizesBounded_wordInsertOp,
    realizesBounded_writeSplitFourLayout]
    cases ⟨⟨⟨r, q⟩, ⟨alloc, cur⟩⟩, ⟨⟨⟨c0, rk⟩, ⟨pKW, pVW⟩⟩, ⟨childIdx, childNd⟩⟩⟩
  all_goals
    obtain ⟨B, hv, halloc1, hcur, hchild, hc0, hr_le, hkw_cnt, hvw_cnt⟩ := h
    rcases hv.hwEq with rfl
    first
    | exact hv.fits_fpBits_add_two | exact hv.fits_of_lt_four_tMin (by omega)
    | exact hv.fits_of_le_nSlice halloc1 | exact hv.mul_key_lt le_rfl
    | exact ⟨c0, hr_le, hv.mul_key_lt (by omega), by
        simp only [clientResult_splitNodeLayoutOpProg, splitFullNode]
        cases metaIsLeaf childNd.metaWord <;>
          simp [laneGet_eq_div_mod, Nat.mod_lt _ (Nat.two_pow_pos _)], hkw_cnt⟩
    | exact ⟨c0 + 1, Nat.succ_le_succ hr_le, hv.mul_val_lt (by omega), by grind, hvw_cnt⟩
    | exact ⟨B, hv, by omega, by omega, by omega⟩ | grind

/-- Precondition for one proactive-splitting descent step `d = ((r, q), (alloc, cur))`. -/
private def DescendSplitStepLayoutPre (w : ℕ) :
    (BTreeSliceRef × ℕ) × (ℕ × ℕ) → Memory.State → Prop
  | ((r, q), (al, cur)), s =>
    ∃ B sl isRoot lo hi mf T,
      r.Valid B w ∧
      r.MemRep B.nSlice sl s.mem ∧
      sl.alloc = al ∧
      (0 < T.height → sl.alloc + 1 ≤ B.nSlice) ∧
      T.rootIdx = cur ∧
      metaCount (sl.nodes cur).metaWord < 2 * r.tMin - 1 ∧
      q < 2 ^ r.fpBits ∧ hi < 2 ^ r.fpBits ∧
      ValidSubtree isRoot r.fpBits r.wValLane r.tMin sl.alloc sl.nodes lo hi mf T

/-- Single step of `descendSplitToLeaf` (`d = ((r, q), (alloc, cur))`). -/
private def descendSplitStepLayoutProg :
    (BTreeSliceRef × ℕ) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | ((r, q), (al, cur)) => do
    let nd ← readBTreeNodeLayoutProg (r, cur)
    let isLf ← pure (nd.metaWord % 2)
    let z1 ← pure 1
    if isLf = z1 then
      pure (al, cur)
    else do
      let cnt ← pure (nd.metaWord / 2)
      let rk ← swarRankScalarProg ((r.fpBits, r.tMin), ((cnt, q), nd.keysWord))
      let childIdx ← laneGetGenProg ((r.wValLane, nd.valsWord), rk)
      let childNd ← readBTreeNodeLayoutProg (r, childIdx)
      let childCnt ← pure (childNd.metaWord / 2)
      let fullCnt ← pure (2 * r.tMin - 1)
      if childCnt = fullCnt then
        splitFullChildLayoutOpProg (((r, q), (al, cur)),
          (((cnt, rk), (nd.keysWord, nd.valsWord)), (childIdx, childNd)))
      else
        pure (al, childIdx)

private theorem memoryCost_descendSplitStepLayout_pos (d : (BTreeSliceRef × ℕ) × (ℕ × ℕ))
    (s : Memory.State) : 1 ≤ memoryCost (descendSplitStepLayoutProg d) s := by
  rcases d with ⟨⟨r, q⟩, ⟨al, cur⟩⟩
  simp only [descendSplitStepLayoutProg, memoryCost_bind', memoryCost_readBTreeNodeLayout]
  omega

private theorem descendSplitStep_branch_child {isRoot : Bool} {r : BTreeSliceRef}
    {B : BTreePoolBounds} {w q cur lo hi c0 : ℕ} {sl : BTreeSlice}
    {mf : ℕ → Option ℕ} {cs : Fin (c0 + 1) → BTreeTree}
    (hv : r.Valid B w) (hnf : metaCount (sl.nodes cur).metaWord < 2 * r.tMin - 1)
    (hT : ValidSubtree isRoot r.fpBits r.wValLane r.tMin sl.alloc sl.nodes lo hi mf
      (.branch cur c0 cs)) :
    let hr_le := swarRank_le_cnt r.fpBits (2 * r.tMin) c0 q (sl.nodes cur).keysWord
    let r_fin : Fin (c0 + 1) :=
      ⟨swarRank r.fpBits (2 * r.tMin) c0 q (sl.nodes cur).keysWord, Nat.lt_succ_of_le hr_le⟩
    let childIdx := (cs r_fin).rootIdx
    cur < sl.alloc ∧ c0 < 2 * r.tMin - 1 ∧ (sl.nodes cur).metaWord % 2 ≠ 1 ∧
    (sl.nodes cur).metaWord / 2 = c0 ∧
    laneGet r.wValLane (sl.nodes cur).valsWord r_fin.val = childIdx ∧
    childIdx < sl.alloc ∧
    metaCount (sl.nodes childIdx).metaWord ≤ 2 * r.tMin - 1 ∧
    (cs r_fin).height ≤ (BTreeTree.branch cur c0 cs).height - 1 ∧
    (sl.nodes childIdx).keysWord < 2 ^ r.wKeys ∧ (sl.nodes childIdx).valsWord < 2 ^ r.wVals := by
  have hr_le := swarRank_le_cnt r.fpBits (2 * r.tMin) c0 q (sl.nodes cur).keysWord
  obtain ⟨hcur_lt, hmeta, _, _, _, _, _, _, _, _, _, _, hcs_sub⟩ := hT
  let r_fin : Fin (c0 + 1) := ⟨_, Nat.lt_succ_of_le hr_le⟩
  have ⟨_, hk_c, hv_c⟩ := (hcs_sub r_fin).2.node_bits_lt (Nat.le_of_succ_le hv.two_le_tMin)
    hv.hmetaCap _ (cs r_fin).rootIdx_mem_nodeSet
  have hsup := Finset.le_sup (f := fun i => (cs i).height) (mem_univ r_fin)
  exact ⟨hcur_lt, by rwa [hmeta, metaCount_mkNodeMeta] at hnf, by simp [hmeta, mkNodeMeta],
    hmeta ▸ metaCount_mkNodeMeta false c0, (hcs_sub r_fin).1, (hcs_sub r_fin).2.rootIdx_lt_alloc,
    (hcs_sub r_fin).2.root_metaCount_le, by simp only [BTreeTree.height, r_fin] at hsup ⊢; omega,
    hv.hwKeys ▸ hk_c, hv.hwVals ▸ hv_c⟩

private theorem realizesBounded_descendSplitStepLayout :
    RealizesBounded .exact descendSplitStepLayoutProg
      (encode (α := (BTreeSliceRef × ℕ) × ℕ × ℕ)) (encode (α := ℕ × ℕ))
      DescendSplitStepLayoutPre (fun _ _ => 0) := by
  unfold descendSplitStepLayoutProg
  realize [realizesBounded_readBTreeNodeLayout, realizesBounded_swarRankScalar,
    realizesBounded_laneGetGen, realizesBounded_splitFullChildLayoutOp] cases ⟨⟨r, q⟩, ⟨alloc, cur⟩⟩
  all_goals
    obtain ⟨B, sl, isRoot, lo, hi, mf, T, hv, hrep, rfl, halloc1_pos, hrt, hnf, hq_lt, hhi, hT⟩ := h
    rcases hv.hwEq with rfl
    obtain ⟨hcur_lt, hcnt_cur_le, _, hkw_cnt, _, _, hlanes⟩ :=
      validSubtree_root_bounds_gen (Nat.le_of_succ_le hv.two_le_tMin) hv.hmetaCap hhi hT
    rw [hrt] at hcur_lt hcnt_cur_le hkw_cnt hlanes
    try simp only [clientState_readBTreeNodeLayout (r, cur) s,
      clientResult_readBTreeNodeLayout hcur_lt hrep] at *
    try first
      | exact hv.one_lt_pow_w | exact hv.two_lt_pow_w | exact hv.fits_two_tMin
      | exact hv.two_le_tMin | exact hv.h4key | exact hq_lt | exact hv.wValLane_lt
      | exact ⟨B, hv, hcur_lt.trans_le hrep.1⟩ | exact hkw_cnt | exact hlanes
  all_goals
    rcases T with ⟨idx, c0⟩ | ⟨idx, c0, cs⟩
    · obtain rfl : idx = cur := hrt
      have : (sl.nodes idx).metaWord % 2 = 1 := by
        simp [hT.2.1, mkNodeMeta, Nat.add_mul_mod_self_left]
      omega
    · obtain rfl : idx = cur := hrt
      obtain ⟨_, hc0_lt, _, hdiv_eq, hval_r, hchild_lt, _, _, _, _⟩ :=
        descendSplitStep_branch_child (q := q) hv hnf hT
      simp only [clientResult_swarRankScalarProg, clientResult_laneGetGenProg, hdiv_eq, hval_r] at *
      first
      | exact hv.fits_rank_mul_val | exact ⟨B, hv, hchild_lt.trans_le hrep.1⟩
      | exact ⟨B, hv, halloc1_pos (by simp [BTreeTree.height]), hcur_lt, hchild_lt, hc0_lt,
          swarRank_le_cnt .., hT.2.2.2.2.1, hT.2.2.2.2.2.1⟩ | omega

/-- Bounded `iterate` loop refining `descendSplitToLeaf` (`d = (((r, q), (alloc, cur)), fuel)`). -/
@[irreducible] def descendSplitLoopLayoutProg :
    ((BTreeSliceRef × ℕ) × (ℕ × ℕ)) × ℕ → Memory.Prog (ℕ × ℕ)
  | ((d0, ac), fuel) => iterate descendSplitStepLayoutProg d0 fuel ac

/-- Precondition for `descendSplitLoopLayoutProg` (`d = (((r, q), (alloc, cur)), fuel)`). -/
def DescendSplitLoopLayoutPre (w : ℕ) :
    ((BTreeSliceRef × ℕ) × (ℕ × ℕ)) × ℕ → Memory.State → Prop
  | ((d0, ac), fuel), s =>
    iterationSafe descendSplitStepLayoutProg DescendSplitStepLayoutPre w d0 fuel ac s

theorem realizesBounded_descendSplitLoopLayout :
    RealizesBounded .exact descendSplitLoopLayoutProg
      (encode (α := ((BTreeSliceRef × ℕ) × (ℕ × ℕ)) × ℕ)) (encode (α := ℕ × ℕ))
      DescendSplitLoopLayoutPre (fun _ _ => 0) := by
  unfold descendSplitLoopLayoutProg DescendSplitLoopLayoutPre
  exact RealizesBounded.iterate₀ (encode (α := BTreeSliceRef × ℕ)) (encode (α := ℕ × ℕ))
    realizesBounded_descendSplitStepLayout memoryCost_descendSplitStepLayout_pos

private theorem descendSplitStep_leaf {isRoot : Bool}
    {r : BTreeSliceRef} {B : BTreePoolBounds} {w q cur c0 lo hi : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (hT : ValidSubtree isRoot r.fpBits r.wValLane r.tMin sl.alloc sl.nodes lo hi mf
      (.leaf cur c0)) :
    let prog := descendSplitStepLayoutProg ((r, q), (sl.alloc, cur))
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog = (sl.alloc, cur) ∧
    memoryCost prog s ≤ 52 ∧
    Memory.RWConfined (r.nodeOwnedSet B) ∅ s prog := by
  have hmod1 : (sl.nodes cur).metaWord % 2 = 1 := by
    simp [hT.2.1, mkNodeMeta, Nat.add_mul_mod_self_left]
  have hres := clientResult_readBTreeNodeLayout hT.1 hrep
  refine (fun hrw => ⟨hrw.clientState_eq_of_empty,
    by simp [descendSplitStepLayoutProg, clientResult_bind, clientState_readBTreeNodeLayout, hres,
      hmod1, StateTransitionSpec.clientResult_pure],
    by prog_cost [descendSplitStepLayoutProg, clientState_readBTreeNodeLayout, hres, hmod1,
      memoryCost_readBTreeNodeLayout], hrw⟩) ?_
  refine Memory.RWConfined.bind_same (rwConfined_readBTreeNodeLayout (s := s) hv.w_pos
    (hT.1.trans_le hrep.1) hv.hnodeRange) ?_
  simp [clientState_readBTreeNodeLayout, hres, hmod1, Memory.RWConfined.pure]

private theorem descendSplitStep_nonfull {r : BTreeSliceRef} {B : BTreePoolBounds}
    {w q cur c0 rk childIdx : ℕ} {sl : BTreeSlice} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (hcur_lt : cur < sl.alloc) (hchild_lt : childIdx < sl.alloc)
    (hmod0 : (sl.nodes cur).metaWord % 2 ≠ 1) (hcnt : (sl.nodes cur).metaWord / 2 = c0)
    (hrk : swarRank r.fpBits (2 * r.tMin) c0 q (sl.nodes cur).keysWord = rk)
    (hval : laneGet r.wValLane (sl.nodes cur).valsWord rk = childIdx)
    (hnf : (sl.nodes childIdx).metaWord / 2 ≠ 2 * r.tMin - 1) :
    let prog := descendSplitStepLayoutProg ((r, q), (sl.alloc, cur))
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog = (sl.alloc, childIdx) ∧
    memoryCost prog s ≤ 52 ∧
    Memory.RWConfined (r.nodeOwnedSet B) ∅ s prog := by
  have hresN := clientResult_readBTreeNodeLayout hcur_lt hrep
  have hresC := clientResult_readBTreeNodeLayout hchild_lt hrep
  simp only [descendSplitStepLayoutProg, swarRankScalarProg_eq_pure, laneGetGenProg_eq_pure,
    pure_bind]
  refine (fun hrw => ⟨hrw.clientState_eq_of_empty, by simp only [clientResult_bind,
      clientState_readBTreeNodeLayout, hresN, ite_eq_right hmod0, hcnt, hrk, hval, hresC,
      ite_eq_right hnf, StateTransitionSpec.clientResult_pure],
    by prog_cost [clientState_readBTreeNodeLayout, hresN, ite_eq_right hmod0, hcnt, hrk, hval,
      hresC, ite_eq_right hnf, memoryCost_readBTreeNodeLayout], hrw⟩) ?_
  refine Memory.RWConfined.bind_same (rwConfined_readBTreeNodeLayout (s := s) hv.w_pos
    (hcur_lt.trans_le hrep.1) hv.hnodeRange) ?_
  rw [clientState_readBTreeNodeLayout, hresN, ite_eq_right hmod0, hcnt, hrk, hval]
  refine Memory.RWConfined.bind_same (rwConfined_readBTreeNodeLayout (s := s) hv.w_pos
    (hchild_lt.trans_le hrep.1) hv.hnodeRange) ?_
  simp only [clientState_readBTreeNodeLayout, hresC, ite_eq_right hnf, Memory.RWConfined.pure]

private theorem descendSplitStep_full_eval {r : BTreeSliceRef} {B : BTreePoolBounds}
    {w q cur c0 rk childIdx : ℕ} {sl : BTreeSlice} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (hcur_lt : cur < sl.alloc) (hchild_lt : childIdx < sl.alloc)
    (halloc1 : sl.alloc + 1 ≤ B.nSlice) (hc0 : c0 < 2 * r.tMin - 1)
    (hrk_le : rk ≤ c0) (hkw_cur : (sl.nodes cur).keysWord < 2 ^ (c0 * (r.fpBits + 2)))
    (hvw_cur : (sl.nodes cur).valsWord < 2 ^ ((c0 + 1) * r.wValLane))
    (hk_c : (sl.nodes childIdx).keysWord < 2 ^ r.wKeys)
    (hv_c : (sl.nodes childIdx).valsWord < 2 ^ r.wVals)
    (hmod0 : (sl.nodes cur).metaWord % 2 ≠ 1) (hcnt : (sl.nodes cur).metaWord / 2 = c0)
    (hrk : swarRank r.fpBits (2 * r.tMin) c0 q (sl.nodes cur).keysWord = rk)
    (hval : laneGet r.wValLane (sl.nodes cur).valsWord rk = childIdx)
    (hfull : (sl.nodes childIdx).metaWord / 2 = 2 * r.tMin - 1) :
    let sp := splitFullNode r.fpBits r.wValLane r.tMin (sl.nodes childIdx)
    let parentNd' : BTreeNode :=
      ⟨mkNodeMeta false (c0 + 1),
        wordInsertAt (r.fpBits + 2) rk sp.sep (sl.nodes cur).keysWord,
        wordInsertAt r.wValLane (rk + 1) sl.alloc (sl.nodes cur).valsWord⟩
    let nodes3 := Function.update
      (Function.update (Function.update sl.nodes childIdx sp.left) sl.alloc sp.right)
      cur parentNd'
    let sl_mid : BTreeSlice := ⟨sl.alloc + 1, sl.root, nodes3⟩
    let prog := descendSplitStepLayoutProg ((r, q), (sl.alloc, cur))
    let s' := (Memory.spec 0).clientState s prog
    s'.frontier = s.frontier ∧
    (Memory.spec 0).clientResult s prog =
      (sl_mid.alloc, if sp.sep < q then sl.alloc else childIdx) ∧
    memoryCost prog s ≤ 52 ∧
    Memory.RWConfined (r.ownedSet B) (r.ownedSet B) s prog ∧
    r.MemRep B.nSlice sl_mid s'.mem ∧
    r.NodeEntryFrame B sl_mid.alloc s.mem s'.mem ∧
    r.HdrEntryFrame B false s.mem s'.mem ∧
    (∀ a, a ∉ r.ownedSet B → s'.mem a = s.mem a) ∧
    (Memory.WellFormed w s → r.inFrontier B s.frontier →
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
      Memory.WellFormed w s') := by
  obtain ⟨hlM, hlK, hlV, hsep_lt, hrM, hrK, hrV⟩ := splitFullNode_bits_lt_gen hv hk_c hv_c
  set sp := splitFullNode r.fpBits r.wValLane r.tMin (sl.nodes childIdx)
  let parentNd' : BTreeNode := ⟨mkNodeMeta false (c0 + 1),
    wordInsertAt (r.fpBits + 2) rk sp.sep (sl.nodes cur).keysWord,
    wordInsertAt r.wValLane (rk + 1) sl.alloc (sl.nodes cur).valsWord⟩
  have hmk : 2 * (c0 + 1) = mkNodeMeta false (c0 + 1) := by simp [mkNodeMeta]
  obtain ⟨hfr4, _, _, hrep4, hnf4, hhef4, hout4⟩ := threeNodeWrites_and_alloc_layout
    (newA := sl.alloc + 1) (idx1 := childIdx) (idx2 := sl.alloc) (idx3 := cur)
    (nd1 := sp.left) (nd2 := sp.right) (nd3 := parentNd') hv hrep halloc1 (by omega)
    (Nat.lt_succ_self _) (by omega) (fun v _ => by omega) hlM hlK hlV hrM hrK hrV
    (by grind [mkNodeMeta])
    (hv.hwKeys ▸ (wordInsertAt_lt hrk_le hsep_lt hkw_cur).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))))
    (hv.hwVals ▸ (wordInsertAt_lt (Nat.succ_le_succ hrk_le)
      ((by omega : sl.alloc < B.nSlice).trans hv.hnSliceVal) hvw_cur).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega)))) (s := s)
  rw [← writeSplitFourLayoutProg_eq] at hfr4 hrep4 hnf4 hhef4 hout4
  have hresN := clientResult_readBTreeNodeLayout hcur_lt hrep
  have hresC := clientResult_readBTreeNodeLayout hchild_lt hrep
  have hrwR (i : ℕ) (hi : i < sl.alloc) : Memory.RWConfined (r.ownedSet B) (r.ownedSet B) s
      (readBTreeNodeLayoutProg (r, i)) :=
    (rwConfined_readBTreeNodeLayout (s := s) hv.w_pos (hi.trans_le hrep.1) hv.hnodeRange).mono
      Set.subset_union_right (Set.empty_subset _)
  dsimp only
  simp only [descendSplitStepLayoutProg, splitFullChildLayoutOpProg, swarRankScalarProg_eq_pure,
    laneGetGenProg_eq_pure, splitNodeLayoutOpProg, splitFullNodeScalarProg_eq_pure,
    wordInsertOpProg, wordInsertAtGenProg_eq_pure, pure_bind, clientState_bind,
    clientResult_bind, clientState_readBTreeNodeLayout, hresN, ite_eq_right hmod0, hcnt, hrk,
    hval, hresC, ite_eq_left hfull, prog_clientState_ite, prog_clientResult_ite, hmk,
    StateTransitionSpec.clientState_pure, StateTransitionSpec.clientResult_pure, ite_self, sp]
  refine ⟨hfr4, by split_ifs <;> rfl,
    by prog_cost [clientState_readBTreeNodeLayout, hresN, ite_eq_right hmod0, hcnt, hrk, hval,
      hresC, ite_eq_left hfull, memoryCost_readBTreeNodeLayout, hmk, writeSplitFourLayoutProg_eq,
      memoryCost_writeBTreeNodeLayout, memoryCost_writeSliceAllocLayout], ?_,
    hrep4, hnf4, hhef4, hout4, fun hwf hfr => ?_⟩
  · refine Memory.RWConfined.bind_same (hrwR cur hcur_lt) ?_
    rw [clientState_readBTreeNodeLayout, hresN, ite_eq_right hmod0, hcnt, hrk, hval]
    refine Memory.RWConfined.bind_same (hrwR childIdx hchild_lt) ?_
    rw [clientState_readBTreeNodeLayout, hresC, ite_eq_left hfull]
    exact Memory.RWConfined.bind_same (rwConfined_writeSplitFourLayoutProg hv (by omega) (by omega)
      (by omega)) (Memory.RWConfined.ite (fun _ => .pure _) (fun _ => .pure _))
  · obtain ⟨hvh4, hwf4⟩ := threeNodeWrites_and_alloc_layout_validHistory hv hwf hfr
      (newA := sl.alloc + 1) (idx1 := childIdx) (idx2 := sl.alloc) (idx3 := cur)
      (nd1 := sp.left) (nd2 := sp.right) (nd3 := parentNd') (by omega) (by omega) (by omega)
    rw [validHistory_bind', clientState_readBTreeNodeLayout, hresN, ite_eq_right hmod0, hcnt, hrk,
      hval, validHistory_bind', clientState_readBTreeNodeLayout, hresC, ite_eq_left hfull,
      validHistory_bind', hmk, writeSplitFourLayoutProg_eq]
    exact ⟨⟨(framedTriple_readBTreeNodeLayout hv hfr hcur_lt hrep).validHistory,
      (framedTriple_readBTreeNodeLayout hv hfr hchild_lt hrep).validHistory,
      hvh4, by split_ifs <;> exact trivial⟩, hwf4⟩

private theorem descendSplitStep_one {isRoot : Bool}
    {r : BTreeSliceRef} {B : BTreePoolBounds} {w q cur fuel lo hi : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {T : BTreeTree} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (halloc1 : 0 < T.height → sl.alloc + 1 ≤ B.nSlice)
    (hrt : T.rootIdx = cur) (hnf : metaCount (sl.nodes cur).metaWord < 2 * r.tMin - 1)
    (hT : ValidSubtree isRoot r.fpBits r.wValLane r.tMin sl.alloc sl.nodes lo hi mf T) :
    let prog := descendSplitStepLayoutProg ((r, q), (sl.alloc, cur))
    let s1 := (Memory.spec 0).clientState s prog
    ∃ isR' sl' cur' lo' hi' T',
      s1.frontier = s.frontier ∧
      (Memory.spec 0).clientResult s prog = (sl'.alloc, cur') ∧
      memoryCost prog s ≤ 52 ∧
      Memory.RWConfined (r.ownedSet B) (r.ownedSet B) s prog ∧
      r.MemRep B.nSlice sl' s1.mem ∧
      sl'.alloc ≤ sl.alloc + 1 ∧ (T.height = 0 → sl'.alloc = sl.alloc) ∧
      T'.rootIdx = cur' ∧ metaCount (sl'.nodes cur').metaWord < 2 * r.tMin - 1 ∧
      T'.height ≤ T.height - 1 ∧
      (lo ≤ q → q ≤ hi → hi < 2 ^ r.fpBits → lo' ≤ q ∧ q ≤ hi' ∧ hi' < 2 ^ r.fpBits) ∧
      ValidSubtree isR' r.fpBits r.wValLane r.tMin sl'.alloc sl'.nodes lo' hi' mf T' ∧
      descendSplitToLeaf r.fpBits r.wValLane r.tMin (fuel + 1) sl cur q =
        descendSplitToLeaf r.fpBits r.wValLane r.tMin fuel sl' cur' q ∧
      r.NodeEntryFrame B sl'.alloc s.mem s1.mem ∧
      r.HdrEntryFrame B false s.mem s1.mem ∧
      (∀ a, a ∉ r.ownedSet B → s1.mem a = s.mem a) ∧
      (Memory.WellFormed w s → r.inFrontier B s.frontier →
        (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
        Memory.WellFormed w s1) := by
  dsimp only
  cases T with
  | leaf idx c0 =>
    obtain rfl : cur = idx := hrt.symm
    obtain ⟨hst, hres, hmc, hrw⟩ := descendSplitStep_leaf hv hrep hT (q := q) (s := s)
    rw [hst]
    exact ⟨isRoot, sl, cur, lo, hi, .leaf cur c0, rfl, hres, hmc,
      hrw.mono Set.subset_union_right (Set.empty_subset _), hrep, Nat.le_succ _, fun _ => rfl, rfl,
      hnf, by simp [BTreeTree.height], fun h1 h2 h3 => ⟨h1, h2, h3⟩, hT,
      by cases fuel <;> simp [descendSplitToLeaf, hT.2.1], fun _ _ _ => rfl, fun _ _ _ _ => rfl,
      fun _ _ => rfl, fun hwf hfr => ⟨Memory.rwConfined_readOnly_validHistory
        (hrw.mono Set.subset_union_right Set.Subset.rfl) (hv.ownedSet_lt_frontier hfr), hwf⟩⟩
  | branch idx c0 cs =>
    obtain rfl : cur = idx := hrt.symm
    obtain ⟨hcur_lt, hc0_lt, hmod0, hcnt_div, hval_r, hchild_lt, hcnt_c_le, hchild_ht,
        hk_c', hv_c'⟩ := descendSplitStep_branch_child (q := q) hv hnf hT
    have ⟨_, hmeta, _, _, hkw_cur, hvw_cur, _, hhi_last, hmono, _, _, _, hcs_sub⟩ := hT
    let kW := (sl.nodes cur).keysWord
    let r_fin : Fin (c0 + 1) :=
      ⟨_, Nat.lt_succ_of_le (swarRank_le_cnt r.fpBits (2 * r.tMin) c0 q kW)⟩
    have hchi_le := childHi_le hhi_last.le hmono (r := r_fin.val)
    set childIdx := (cs r_fin).rootIdx
    have hrt_b := fun h1 h2 h3 =>
      branch_child_routing (q := q) hv.two_le_tMin hv.hkeyCap hT h3 h1 h2
    by_cases hfull_c : metaCount (sl.nodes childIdx).metaWord = 2 * r.tMin - 1
    · obtain ⟨hfr4, hres4, hmc4, hrw4, hrep4, hnf4, hhef4, hout4, hvh4⟩ :=
        descendSplitStep_full_eval hv hrep hcur_lt hchild_lt (halloc1 (by simp [BTreeTree.height]))
          hc0_lt (swarRank_le_cnt ..) hkw_cur hvw_cur hk_c' hv_c' hmod0 hcnt_div rfl hval_r
          hfull_c (s := s)
      obtain ⟨_, leftT, rightT, hrtL, hrtR, hcntL, hcntR, hhtL, hhtR, hsep_chi, hvL, hvR⟩ :=
        splitFullChild_next_valid (r_fin := r_fin) hv.two_le_tMin hT hfull_c
      let sp := splitFullNode r.fpBits r.wValLane r.tMin (sl.nodes childIdx)
      refine ⟨false, _, if sp.sep < q then sl.alloc else childIdx,
        if sp.sep < q then sp.sep + 1 else childLo (r.fpBits + 2) lo kW r_fin.val,
        if sp.sep < q then childHi (r.fpBits + 2) hi c0 kW r_fin.val else sp.sep,
        if sp.sep < q then rightT else leftT, hfr4, hres4, hmc4, hrw4, hrep4, le_rfl,
        fun h => by simp [BTreeTree.height] at h, by split_ifs <;> assumption,
        by split_ifs <;> assumption,
        by split_ifs <;> first | exact hhtR.le.trans hchild_ht | exact hhtL.le.trans hchild_ht,
        fun h1 h2 h3 => by split_ifs <;> first
          | exact ⟨by omega, (hrt_b h1 h2 h3).2.2.1, hchi_le.trans_lt h3⟩
          | exact ⟨(hrt_b h1 h2 h3).2.1, by omega, hsep_chi.trans_le (hchi_le.trans h3.le)⟩,
        by split_ifs <;> assumption, by simp only [descendSplitToLeaf, hmeta, metaIsLeaf_mkNodeMeta,
          metaCount_mkNodeMeta, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, hval_r,
          ite_eq_left hfull_c, sp], hnf4, hhef4, hout4, hvh4⟩
    · obtain ⟨hst, hres, hmc, hrw⟩ := descendSplitStep_nonfull hv hrep hcur_lt hchild_lt
        hmod0 hcnt_div rfl hval_r hfull_c (s := s)
      rw [hst]
      exact ⟨false, sl, childIdx, _, _, cs r_fin, rfl, hres, hmc,
        hrw.mono Set.subset_union_right (Set.empty_subset _), hrep, Nat.le_succ _, fun _ => rfl,
        rfl, lt_of_le_of_ne hcnt_c_le hfull_c, hchild_ht, fun h1 h2 h3 =>
          ⟨(hrt_b h1 h2 h3).2.1, (hrt_b h1 h2 h3).2.2.1, hchi_le.trans_lt h3⟩,
        (hcs_sub r_fin).2, by simp only [descendSplitToLeaf, hmeta, metaIsLeaf_mkNodeMeta,
          metaCount_mkNodeMeta, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, hval_r,
          ite_eq_right hfull_c], fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl,
        fun hwf hfr => ⟨Memory.rwConfined_readOnly_validHistory
          (hrw.mono Set.subset_union_right Set.Subset.rfl) (hv.ownedSet_lt_frontier hfr), hwf⟩⟩

theorem descendSplitLoopLayoutProg_spec {isRoot : Bool}
    {r : BTreeSliceRef} {B : BTreePoolBounds} {w q cur fuel lo hi : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {T : BTreeTree} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (halloc_ht : sl.alloc + T.height ≤ B.nSlice)
    (hrt : T.rootIdx = cur) (hnf : metaCount (sl.nodes cur).metaWord < 2 * r.tMin - 1)
    (hht_le : T.height ≤ fuel) (hqlo : lo ≤ q) (hqhi : q ≤ hi) (hhi : hi < 2 ^ r.fpBits)
    (hT : ValidSubtree isRoot r.fpBits r.wValLane r.tMin sl.alloc sl.nodes lo hi mf T) :
    let prog := descendSplitLoopLayoutProg (((r, q), (sl.alloc, cur)), fuel)
    let p := descendSplitToLeaf r.fpBits r.wValLane r.tMin fuel sl cur q
    let s' := (Memory.spec 0).clientState s prog
    s'.frontier = s.frontier ∧
    (Memory.spec 0).clientResult s prog = (p.1.alloc, p.2) ∧
    memoryCost prog s ≤ 52 * fuel ∧
    Memory.RWConfined (r.ownedSet B) (r.ownedSet B) s prog ∧
    DescendSplitLoopLayoutPre w (((r, q), (sl.alloc, cur)), fuel) s ∧
    r.MemRep B.nSlice p.1 s'.mem ∧
    (∃ isR cntL loL hiL,
      cntL < 2 * r.tMin - 1 ∧
      loL ≤ q ∧ q ≤ hiL ∧ hiL < 2 ^ r.fpBits ∧
      ValidSubtree isR r.fpBits r.wValLane r.tMin
        p.1.alloc p.1.nodes loL hiL mf (.leaf p.2 cntL)) ∧
    r.NodeEntryFrame B p.1.alloc s.mem s'.mem ∧
    r.HdrEntryFrame B false s.mem s'.mem ∧
    ∀ a, a ∉ r.ownedSet B → s'.mem a = s.mem a := by
  unfold DescendSplitLoopLayoutPre descendSplitLoopLayoutProg
  induction fuel generalizing isRoot cur lo hi sl T s with
  | zero =>
    cases T with
    | branch idx c0 cs => simp [BTreeTree.height] at hht_le
    | leaf idx c0 =>
      obtain rfl : idx = cur := hrt
      exact ⟨rfl, rfl, le_rfl, Memory.RWConfined.pure _, trivial, hrep,
        ⟨isRoot, c0, lo, hi, by rwa [hT.2.1, metaCount_mkNodeMeta] at hnf, hqlo, hqhi, hhi, hT⟩,
        fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl⟩
  | succ f ih =>
    obtain ⟨isR', sl', cur', lo', hi', T', hfr1, hres1, hmc1, hrw1, hrep1, ha_le', ha0',
      hrt', hnf', hht', hbounds', hT', hdesc, hnf_step, hhef_step, hout_step, _⟩ :=
      descendSplitStep_one (fuel := f) hv hrep (fun _ => by omega) hrt hnf hT (s := s)
    obtain ⟨hlo', hhi', hhi_lt'⟩ := hbounds' hqlo hqhi hhi
    obtain ⟨ih_fr, ih_res, ih_mc, ih_rw, ih_safe, ih_rep, ih_lf, ih_nf, ih_hef, ih_out⟩ :=
      ih hrep1 (by omega) hrt' hnf' (by omega) hlo' hhi' hhi_lt' hT'
    dsimp only [iterate] at *
    rw [clientState_bind, clientResult_bind, hres1, hdesc]
    exact ⟨ih_fr.trans hfr1, ih_res,
      by simpa only [memoryCost_bind', hres1] using (Nat.add_le_add hmc1 ih_mc).trans (by omega),
      Memory.RWConfined.bind_same hrw1 (by simpa only [hres1] using ih_rw),
      ⟨⟨B, sl, isRoot, lo, hi, mf, T, hv, hrep, rfl, fun _ => by omega, hrt, hnf,
        hqhi.trans_lt hhi, hhi, hT⟩, by simpa only [hres1] using ih_safe⟩, ih_rep, ih_lf,
      hnf_step.trans (descendSplitToLeaf_alloc_le r.fpBits r.wValLane r.tMin sl' f cur' q) ih_nf,
      hhef_step.trans ih_hef, fun a ha => (ih_out a ha).trans (hout_step a ha)⟩

theorem descendSplitLoopLayout_validHistory {isRoot : Bool}
    {r : BTreeSliceRef} {B : BTreePoolBounds} {w q cur fuel lo hi : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {T : BTreeTree} {s : Memory.State}
    (hv : r.Valid B w) (hwf : Memory.WellFormed w s) (hfr : r.inFrontier B s.frontier)
    (hrep : r.MemRep B.nSlice sl s.mem) (halloc : sl.alloc + min fuel T.height ≤ B.nSlice)
    (hrt : T.rootIdx = cur) (hnf : metaCount (sl.nodes cur).metaWord < 2 * r.tMin - 1)
    (hT : ValidSubtree isRoot r.fpBits r.wValLane r.tMin sl.alloc sl.nodes lo hi mf T) :
    let prog := descendSplitLoopLayoutProg (((r, q), (sl.alloc, cur)), fuel)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    Memory.WellFormed w ((Memory.spec 0).clientState s prog) := by
  unfold descendSplitLoopLayoutProg
  induction fuel generalizing isRoot cur lo hi sl T s with
  | zero => exact ⟨trivial, hwf⟩
  | succ f ih =>
    obtain ⟨isR', sl', cur', lo', hi', T', hfr1, hres1, _, _, hrep1, _, _, hrt', hnf', _, _, hT',
      _, _, _, _, hvh_wf⟩ := descendSplitStep_one (fuel := 0) hv hrep (fun _ => by omega) hrt hnf
      hT (s := s)
    obtain ⟨hvh1, hwf1⟩ := hvh_wf hwf hfr
    obtain ⟨hvh2, hwf2⟩ := ih hwf1 (hfr1.symm ▸ hfr) hrep1 (by omega) hrt' hnf' hT'
    dsimp only [iterate]
    rw [validHistory_bind', clientState_bind, hres1]
    exact ⟨⟨hvh1, hvh2⟩, hwf2⟩

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
