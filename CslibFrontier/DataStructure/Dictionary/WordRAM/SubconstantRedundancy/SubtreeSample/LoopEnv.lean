/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.LoopGeom
import CslibFrontier.Tactic.Realize

/-!
# Runtime Environment Helpers and Slice-Scan Loop (`SubtreeSample.LoopEnv`)

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024], Section 5.5,
Algorithm 4, `arXiv:2310.20536v1`). Provides the compact `SubtreeLoopCfg` configuration,
parameter-free (`¬ReadsWidth`) read-only `Memory.Prog` runtime helpers with `Realizes .exact`
certificates and `Memory.FramedTriple` specifications against `LevelDescTableRep`, and the
`scanSliceCode` slice-scan loop for the top-down subtree seed-sampling loop.

## Main definitions

* `SubtreeLoopCfg`, `encSubtreeLoopCfg`, `toSubtreeLoopCfg`: `17`-word loop configuration
  projected from `TreeLayout`.
* `CheckItemNodeEqArgs`, `encCheckItemNodeEqArgs`, `checkItemNodeEqProg`, `CheckItemNodeEqPre`:
  item-node equality check on `workSubtreeItemsOff`.
* `ReadSubtreeLevelSpanArgs`, `encReadSubtreeLevelSpanArgs`, `SubtreeSpanResult`,
  `encSubtreeSpanResult`, `readSubtreeLevelSpanProg`, `ReadSubtreeLevelSpanPre`: level-`j`
  subtree span `(baseJ, subCnt, isInner)` reader.
* `ResolveSeedBaseArgs`, `encResolveSeedBaseArgs`, `SeedBaseResult`, `encSeedBaseResult`,
  `resolveSeedBaseProg`, `ResolveSeedBasePre`: level-`j` descriptor and primary/alternate
  seed-region base offset resolver.
* `scanSliceCode`: deterministic `Code .exact` slice-scanning loop.

## Main results

* `realizes_checkItemNodeEq`, `checkItemNodeEq_framedTriple`: `Realizes .exact` certificate and
  `Memory.FramedTriple` specification (`cost ≤ 2`, read-only `∅`) for `checkItemNodeEqProg`.
* `levelDesc_access_of_le`: monotonicity of descriptor-table bounds and `LevelDescAccessPre` to any
  level `level ≤ depth`.
* `realizes_readSubtreeLevelSpan`, `readSubtreeLevelSpan_spec`: `Realizes .exact` certificate and
  canonical `LevelDescTableRep` specification (`cost ≤ 96`) for `readSubtreeLevelSpanProg`.
* `realizes_resolveSeedBase`, `resolveSeedBase_spec`: `Realizes .exact` certificate and canonical
  `LevelDescTableRep` specification (`cost ≤ 96`) for `resolveSeedBaseProg`.
* `scanSliceCode_not_readsWidth`, `execWithin_scanSliceCode`: width-freedom and
  `O(hiEnd - lo + 1)` execution bound for `scanSliceCode`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout

/-! ## Section 1: Compact Loop Configuration and Named Argument/Result Records -/

/-- Compact `17`-word projection of `TreeLayout` for the top-down subtree seed-sampling loop. -/
structure SubtreeLoopCfg where
  /-- Shared machine-word, bitstream, and Four-Russians scalar bundle (`7` words). -/
  sc : SharedEvalScalars
  /-- Tree depth `P.depth`. -/
  depth : ℕ
  /-- Base bit offset of the `LevelDesc` table in `sc.streamBase`. -/
  descBaseOff : ℕ
  /-- Bit width per `LevelDesc` field. -/
  descFieldBits : ℕ
  /-- Base bit offset of the alternate seed region in `sc.streamBase`. -/
  altSeedRegionOff : ℕ
  /-- Pointer/index bit width `ptrBitsOf P`. -/
  ptrBits : ℕ
  /-- Bit offset of `workRadixArrOff` (also scratch target array `tgtBitOff` during routing). -/
  workRadixArrOff : ℕ
  /-- Bit offset of `workRadixTmpOff`. -/
  workRadixTmpOff : ℕ
  /-- Bit offset of `workRadixCntOff`. -/
  workRadixCntOff : ℕ
  /-- Bit offset of the packed subtree-items buffer `workSubtreeItemsOff`. -/
  workSubtreeItemsOff : ℕ
  /-- Bit offset of the packed child-bucket counter array `workBucketCntOff`. -/
  workBucketCntOff : ℕ
  deriving DecidableEq

/-- Faithful `17`-word register encoding of `SubtreeLoopCfg`. -/
word_enc_structure encSubtreeLoopCfg : SubtreeLoopCfg where
  sc : encSharedEvalScalars, depth : wordWords, descBaseOff : wordWords,
  descFieldBits : wordWords, altSeedRegionOff : wordWords, ptrBits : wordWords,
  workRadixArrOff : wordWords, workRadixTmpOff : wordWords, workRadixCntOff : wordWords,
  workSubtreeItemsOff : wordWords, workBucketCntOff : wordWords

instance : WordEncoding SubtreeLoopCfg := ⟨17, encSubtreeLoopCfg⟩

/-- Project the `17`-word `SubtreeLoopCfg` from a full `TreeLayout`. -/
@[expose] def toSubtreeLoopCfg (tl : TreeLayout) : SubtreeLoopCfg where
  sc := tl.dfs.sc
  depth := tl.dfs.depth
  descBaseOff := tl.dfs.descBaseOff
  descFieldBits := tl.dfs.descFieldBits
  altSeedRegionOff := tl.dl.altSeedRegionOff
  ptrBits := tl.fe.ptrBits
  workRadixArrOff := tl.wl.workRadixArrOff
  workRadixTmpOff := tl.wl.workRadixTmpOff
  workRadixCntOff := tl.wl.workRadixCntOff
  workSubtreeItemsOff := tl.wl.workSubtreeItemsOff
  workBucketCntOff := tl.wl.workBucketCntOff

/-- Arguments for `checkItemNodeEqProg`. -/
structure CheckItemNodeEqArgs where
  /-- Subtree loop configuration. -/
  cfg : SubtreeLoopCfg
  /-- Active item slice length. -/
  len : ℕ
  /-- Target node index to match against field `f3`. -/
  curNode : ℕ
  /-- Item index in the buffer. -/
  hi : ℕ
  deriving DecidableEq

/-- Faithful `20`-word register encoding of `CheckItemNodeEqArgs`. -/
word_enc_structure encCheckItemNodeEqArgs : CheckItemNodeEqArgs where
  cfg : encSubtreeLoopCfg, len : wordWords, curNode : wordWords, hi : wordWords

instance : WordEncoding CheckItemNodeEqArgs := ⟨20, encCheckItemNodeEqArgs⟩

/-- Arguments for `readSubtreeLevelSpanProg`. -/
structure ReadSubtreeLevelSpanArgs where
  /-- Subtree loop configuration. -/
  cfg : SubtreeLoopCfg
  /-- Subtree root level `ℓ₀`. -/
  lvl0 : ℕ
  /-- Subtree root node index `u₀`. -/
  rootNode : ℕ
  /-- Target descendant level `j ≥ ℓ₀`. -/
  j : ℕ
  deriving DecidableEq

/-- Faithful `20`-word register encoding of `ReadSubtreeLevelSpanArgs`. -/
word_enc_structure encReadSubtreeLevelSpanArgs : ReadSubtreeLevelSpanArgs where
  cfg : encSubtreeLoopCfg, lvl0 : wordWords, rootNode : wordWords, j : wordWords

instance : WordEncoding ReadSubtreeLevelSpanArgs := ⟨20, encReadSubtreeLevelSpanArgs⟩

/-- Level-`j` subtree span `(baseJ, subCnt, isInner)` returned by `readSubtreeLevelSpanProg`. -/
structure SubtreeSpanResult where
  /-- First level-`j` node index in the subtree (`subtreeBase`). -/
  baseJ : ℕ
  /-- Number of level-`j` nodes in the subtree (`subtreeCount`). -/
  subCnt : ℕ
  /-- Indicator `1` if `j < depth`, else `0`. -/
  isInner : ℕ
  deriving DecidableEq

/-- Faithful `3`-word register encoding of `SubtreeSpanResult`. -/
word_enc_structure encSubtreeSpanResult : SubtreeSpanResult where
  baseJ : wordWords, subCnt : wordWords, isInner : wordWords

instance : WordEncoding SubtreeSpanResult := ⟨3, encSubtreeSpanResult⟩

/-- Arguments for `resolveSeedBaseProg`. -/
structure ResolveSeedBaseArgs where
  /-- Subtree loop configuration. -/
  cfg : SubtreeLoopCfg
  /-- Level index `j`. -/
  j : ℕ
  /-- Region selector (`0` for primary seeds, nonzero for alternate seeds). -/
  useAlt : ℕ
  deriving DecidableEq

/-- Faithful `19`-word register encoding of `ResolveSeedBaseArgs`. -/
word_enc_structure encResolveSeedBaseArgs : ResolveSeedBaseArgs where
  cfg : encSubtreeLoopCfg, j : wordWords, useAlt : wordWords

instance : WordEncoding ResolveSeedBaseArgs := ⟨19, encResolveSeedBaseArgs⟩

/-- Level descriptor and resolved seed base offset returned by `resolveSeedBaseProg`. -/
structure SeedBaseResult where
  /-- Level-`j` descriptor `LevelDesc`. -/
  desc : LevelDesc
  /-- Resolved level-`j` seed-region starting bit offset (`seedLevelBaseOff`). -/
  seedBaseOff : ℕ
  deriving DecidableEq

/-- Faithful `25`-word register encoding of `SeedBaseResult`. -/
word_enc_structure encSeedBaseResult : SeedBaseResult where
  desc : encLevelDesc, seedBaseOff : wordWords

instance : WordEncoding SeedBaseResult := ⟨25, encSeedBaseResult⟩

/-! ## Section 2: Read-Only Runtime Helpers (`Memory.Prog` + `Realizes .exact`) -/

/-- Check `hi < len ∧ f3[hi] = curNode` inside `workSubtreeItemsOff`, returning `1` or `0`. -/
@[expose] def checkItemNodeEqProg (d : CheckItemNodeEqArgs) : Memory.Prog ℕ := do
  if d.hi < d.len then
    let fb := d.cfg.descFieldBits
    let stride := 6 * fb + 1
    let off := d.cfg.workSubtreeItemsOff + d.hi * stride + 3 * fb
    let v ← readBitsAtGenProg ⟨d.cfg.sc.streamBase, off, fb, d.cfg.sc.w⟩
    if v = d.curNode then pure 1 else pure 0
  else
    pure 0

/-- Safety domain for `checkItemNodeEqProg`. -/
@[expose] def CheckItemNodeEqPre (w : ℕ) (d : CheckItemNodeEqArgs) (s : Memory.State) : Prop :=
  d.hi < d.len →
    ∃ totalBits,
      d.cfg.sc.w = w ∧ 1 ≤ d.cfg.descFieldBits ∧ d.cfg.descFieldBits ≤ w ∧
      d.cfg.workSubtreeItemsOff + (d.hi + 1) * (6 * d.cfg.descFieldBits + 1) ≤ totalBits ∧
      Fits w totalBits ∧
      d.cfg.sc.streamBase + packedWords totalBits 1 w ≤ s.frontier

/-- Parameter-free `Realizes .exact` certificate for `checkItemNodeEqProg`. -/
theorem realizes_checkItemNodeEq :
    Realizes .exact checkItemNodeEqProg WordEncoding.encode WordEncoding.encode
      CheckItemNodeEqPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen]
  all_goals
    obtain ⟨totalBits, hw_eq, hfb1, hfbw, hbd, hfit_tb, hfr⟩ := h (by assumption)
    have hw_pos : 0 < w := lt_of_lt_of_le hfb1 hfbw
    rw [hw_eq] at *
    dsimp only [BitAccessPre, Fits] at *
    have hmul : (d.hi + 1) * (6 * d.cfg.descFieldBits + 1) =
        d.hi * (6 * d.cfg.descFieldBits + 1) + (6 * d.cfg.descFieldBits + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    first
      | exact Nat.one_lt_two_pow hw_pos.ne'
      | exact ⟨totalBits, rfl, hw_pos, hfbw, by omega, hfr⟩
      | omega

/-- `Memory.FramedTriple` specification for `checkItemNodeEqProg` (`cost ≤ 2`, read-only `∅`). -/
theorem checkItemNodeEq_framedTriple {w : ℕ} {d : CheckItemNodeEqArgs} {s : Memory.State}
    (hpre : CheckItemNodeEqPre w d s) :
    Memory.FramedTriple w s (checkItemNodeEqProg d) 2 ∅ fun res t =>
      t = s ∧
      res =
        if d.hi < d.len ∧
            readBitsAt d.cfg.sc.streamBase
              (d.cfg.workSubtreeItemsOff + d.hi * (6 * d.cfg.descFieldBits + 1) +
                3 * d.cfg.descFieldBits)
              d.cfg.descFieldBits w s.mem = d.curNode
        then 1 else 0 := by
  dsimp only [checkItemNodeEqProg]
  by_cases hlt : d.hi < d.len
  · obtain ⟨tb, hw_eq, hfb1, hfbw, hbd, _, hfr⟩ := hpre hlt
    rw [ite_eq_left hlt, hw_eq]
    have hmul : (d.hi + 1) * (6 * d.cfg.descFieldBits + 1) =
        d.hi * (6 * d.cfg.descFieldBits + 1) + (6 * d.cfg.descFieldBits + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    refine readBitsAtGenProg_framedTriple_bind (c₂ := 0) (lt_of_lt_of_le hfb1 hfbw)
      d.cfg.sc.streamBase
      (d.cfg.workSubtreeItemsOff + d.hi * (6 * d.cfg.descFieldBits + 1) + 3 * d.cfg.descFieldBits)
      d.cfg.descFieldBits (by omega) hfr ?_
    by_cases hv : readBitsAt d.cfg.sc.streamBase
        (d.cfg.workSubtreeItemsOff + d.hi * (6 * d.cfg.descFieldBits + 1) +
          3 * d.cfg.descFieldBits)
        d.cfg.descFieldBits w s.mem = d.curNode
    · rw [ite_eq_left hv, ite_eq_left ⟨hlt, hv⟩]
      exact Memory.FramedTriple.pure ⟨rfl, rfl⟩
    · rw [ite_eq_right hv, ite_eq_right (fun hp => hv hp.2)]
      exact Memory.FramedTriple.pure ⟨rfl, rfl⟩
  · rw [ite_eq_right hlt, ite_eq_right (fun hp => hlt hp.1)]
    exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

/-- Read `(baseJ, subCnt, isInner)` for level `j` inside subtree `(lvl0, rootNode)`. -/
@[expose] def readSubtreeLevelSpanProg (d : ReadSubtreeLevelSpanArgs) :
    Memory.Prog SubtreeSpanResult := do
  let d0 ← readLevelDescGenProg ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff, d.cfg.descFieldBits,
    d.cfg.sc.w, d.lvl0⟩
  let dj ← readLevelDescGenProg ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff, d.cfg.descFieldBits,
    d.cfg.sc.w, d.j⟩
  let diff := dj.cumBranchBits - d0.cumBranchBits
  let subCnt := 1 <<< diff
  let baseJ := d.rootNode <<< diff
  let isInner := if d.j < d.cfg.depth then 1 else 0
  pure ⟨baseJ, subCnt, isInner⟩

/-- Safety domain for `readSubtreeLevelSpanProg`. -/
@[expose] def ReadSubtreeLevelSpanPre (w : ℕ) (d : ReadSubtreeLevelSpanArgs)
    (s : Memory.State) : Prop :=
  LevelDescAccessPre w ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff, d.cfg.descFieldBits,
    d.cfg.sc.w, d.lvl0⟩ s ∧
  LevelDescAccessPre w ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff, d.cfg.descFieldBits,
    d.cfg.sc.w, d.j⟩ s ∧
  let d0 := (Memory.spec 0).clientResult s
    (readLevelDescGenProg ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff, d.cfg.descFieldBits,
      d.cfg.sc.w, d.lvl0⟩)
  let dj := (Memory.spec 0).clientResult s
    (readLevelDescGenProg ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff, d.cfg.descFieldBits,
      d.cfg.sc.w, d.j⟩)
  d0.cumBranchBits ≤ dj.cumBranchBits ∧
  dj.cumBranchBits - d0.cumBranchBits < w ∧
  Fits w (d.rootNode * 2 ^ (dj.cumBranchBits - d0.cumBranchBits))

/-- Parameter-free `Realizes .exact` certificate for `readSubtreeLevelSpanProg`. -/
theorem realizes_readSubtreeLevelSpan :
    Realizes .exact readSubtreeLevelSpanProg WordEncoding.encode WordEncoding.encode
      ReadSubtreeLevelSpanPre (fun _ _ => 0) := by
  realize [realizes_readLevelDescGen]
  all_goals
    obtain ⟨hp0, hpj, hle, hlt_w, hfit_r⟩ := h
    dsimp only [Fits] at *
    have hsc0 := (readLevelDesc_state_and_cost ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff,
      d.cfg.descFieldBits, d.cfg.sc.w, d.lvl0⟩ s).1
    rw [hsc0] at *
    first
      | exact hp0
      | exact hpj
      | exact Nat.one_lt_two_pow ((Nat.zero_le _).trans_lt hlt_w).ne'
      | exact (Nat.shiftLeft_eq d.rootNode _).trans_lt hfit_r
      | exact (Nat.shiftLeft_eq 1 _).trans_lt
          ((one_mul _).trans_lt (Nat.pow_lt_pow_right Nat.one_lt_two hlt_w))
      | omega

/-- Monotonicity of descriptor-table bounds and `LevelDescAccessPre` from `depth` down to any
level `level ≤ depth`. -/
theorem levelDesc_access_of_le
    {w wordBits streamBase descBaseOff fb depth level totalBits : ℕ} {s : Memory.State}
    (hw_eq : wordBits = w) (hfb_pos : 0 < fb) (hfb_w : fb ≤ w)
    (hbd : descBaseOff + (depth + 1) * (24 * fb) ≤ totalBits)
    (hfit_tb : Fits w totalBits) (hfr : streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (hℓ : level ≤ depth) :
    descBaseOff + (level + 1) * (24 * fb) ≤ totalBits ∧
    LevelDescAccessPre w ⟨streamBase, descBaseOff, fb, wordBits, level⟩ s := by
  have hm := Nat.mul_le_mul_right (24 * fb) (show level + 1 ≤ depth + 1 by omega)
  have hbd_le : descBaseOff + (level + 1) * (24 * fb) ≤ totalBits := by omega
  exact ⟨hbd_le, ⟨totalBits, hw_eq, hfb_pos, hfb_w, hbd_le, Fits.of_le hfit_tb hbd_le, hfr⟩⟩

/-- Canonical `ReadSubtreeLevelSpanPre` and `Memory.FramedTriple` specification (`cost ≤ 96`)
for `readSubtreeLevelSpanProg` against `LevelDescTableRep`. -/
theorem readSubtreeLevelSpan_spec {P : TreeSchedule} {lo : LayoutOffsets}
    {n_clmul w totalBits : ℕ} {d : ReadSubtreeLevelSpanArgs} {s : Memory.State}
    (hw_eq : d.cfg.sc.w = w) (hfb_w : d.cfg.descFieldBits ≤ w)
    (hdepth_eq : d.cfg.depth = P.depth)
    (hdesc_rep : LevelDescTableRep P lo d.cfg.sc.streamBase d.cfg.descBaseOff
      d.cfg.descFieldBits w n_clmul s.mem)
    (hdesc_bd : d.cfg.descBaseOff + (P.depth + 1) * (24 * d.cfg.descFieldBits) ≤ totalBits)
    (hfit_tb : Fits w totalBits)
    (hfr : d.cfg.sc.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (h0j : d.lvl0 ≤ d.j) (hjd : d.j ≤ P.depth) (hr_lt : d.rootNode < P.numNodes d.lvl0) :
    ReadSubtreeLevelSpanPre w d s ∧
    Memory.FramedTriple w s (readSubtreeLevelSpanProg d) 96 ∅ fun res t =>
      t = s ∧
      res =
        ⟨subtreeBase P d.lvl0 d.rootNode d.j, subtreeCount P d.lvl0 d.j,
          if d.j < P.depth then 1 else 0⟩ := by
  have hfb_pos : 0 < d.cfg.descFieldBits := hdesc_rep.fieldBits_pos
  have hw_pos : 0 < w := lt_of_lt_of_le hfb_pos hfb_w
  have hcap_lt : P.cap < 2 ^ d.cfg.descFieldBits := by
    have hn := congrArg LevelDesc.nHigh (hdesc_rep 0 (Nat.zero_le P.depth))
    dsimp only [readLevelDescPure, mkCanonicalLevelDesc, TreeSchedule.nHigh] at hn
    rw [ite_eq_left rfl] at hn
    exact hn ▸ readBitsAt_lt _ _ _ _ _
  have hfit_nn : Fits w (P.numNodes d.j) :=
    ((P.numNodes_le_cap hjd).trans_lt hcap_lt).trans_le (Nat.pow_le_pow_right Nat.two_pos hfb_w)
  have hr0_eq := hdesc_rep d.lvl0 (h0j.trans hjd)
  have hrj_eq := hdesc_rep d.j hjd
  obtain ⟨_, _, hres0⟩ := readLevelDesc_state_and_cost ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff,
    d.cfg.descFieldBits, d.cfg.sc.w, d.lvl0⟩ s
  obtain ⟨_, _, hresj⟩ := readLevelDesc_state_and_cost ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff,
    d.cfg.descFieldBits, d.cfg.sc.w, d.j⟩ s
  rw [← hw_eq] at hr0_eq hrj_eq
  have hcb_le : P.cumBranchBits d.lvl0 ≤ P.cumBranchBits d.j := P.cumBranchBits_mono h0j
  have hsub_lt_w : P.cumBranchBits d.j - P.cumBranchBits d.lvl0 < w :=
    (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp
      ((Nat.pow_le_pow_right Nat.two_pos (Nat.sub_le _ _)).trans_lt hfit_nn)
  have hbase_lt : d.rootNode * subtreeCount P d.lvl0 d.j < P.numNodes d.j := by
    have hbd := subtreeBase_add_count_le P h0j ⟨d.rootNode, hr_lt⟩
    have hc : 0 < subtreeCount P d.lvl0 d.j := Nat.two_pow_pos _
    dsimp only [subtreeBase] at hbd
    omega
  let loc0 : LevelDescLoc := ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff,
    d.cfg.descFieldBits, d.cfg.sc.w, d.lvl0⟩
  let locj : LevelDescLoc := ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff,
    d.cfg.descFieldBits, d.cfg.sc.w, d.j⟩
  obtain ⟨hbd0, hp0⟩ := levelDesc_access_of_le hw_eq hfb_pos hfb_w hdesc_bd hfit_tb hfr
    (h0j.trans hjd)
  obtain ⟨hbdj, hpj⟩ := levelDesc_access_of_le hw_eq hfb_pos hfb_w hdesc_bd hfit_tb hfr hjd
  have hpre : ReadSubtreeLevelSpanPre w d s := by
    refine ⟨hp0, hpj, ?_⟩
    dsimp only
    rw [hres0, hresj, hr0_eq, hrj_eq]
    dsimp only [mkCanonicalLevelDesc]
    exact ⟨hcb_le, hsub_lt_w, hbase_lt.trans hfit_nn⟩
  refine ⟨hpre, ?_⟩
  have hft0 := readLevelDesc_framedTriple (s := s) (loc := loc0)
    hw_eq hfb_pos hbd0 hw_pos hfr
  have hftj := readLevelDesc_framedTriple (s := s) (loc := locj)
    hw_eq hfb_pos hbdj hw_pos hfr
  dsimp only [readSubtreeLevelSpanProg]
  refine (Memory.FramedTriple.bind (S₁ := ∅) (S₂ := ∅) (c₂ := 48)
      (hft0.mono le_rfl fun d0 t0 ⟨hd0, ht0⟩ => ?_)).frame_mono
    (Set.union_subset Set.Subset.rfl Set.Subset.rfl)
  subst hd0 ht0
  refine (Memory.FramedTriple.bind (S₁ := ∅) (S₂ := ∅) (c₂ := 0)
      (hftj.mono le_rfl fun dj tj ⟨hdj, htj⟩ => ?_)).frame_mono
    (Set.union_subset Set.Subset.rfl Set.Subset.rfl)
  subst hdj htj
  rw [hr0_eq, hrj_eq]
  dsimp only [mkCanonicalLevelDesc, subtreeBase, subtreeCount, cumBranchFrom]
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, hdepth_eq]
  exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

/-- Resolve the level-`j` descriptor and seed-region base offset (`seedLevelBaseOff`). -/
@[expose] def resolveSeedBaseProg (d : ResolveSeedBaseArgs) : Memory.Prog SeedBaseResult := do
  let dj ← readLevelDescGenProg ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff, d.cfg.descFieldBits,
    d.cfg.sc.w, d.j⟩
  if d.useAlt = 0 then
    pure ⟨dj, dj.seedBaseOff⟩
  else do
    let d0 ← readLevelDescGenProg ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff, d.cfg.descFieldBits,
      d.cfg.sc.w, 0⟩
    pure ⟨dj, d.cfg.altSeedRegionOff + (dj.seedBaseOff - d0.seedBaseOff)⟩

/-- Safety domain for `resolveSeedBaseProg`. -/
@[expose] def ResolveSeedBasePre (w : ℕ) (d : ResolveSeedBaseArgs) (s : Memory.State) : Prop :=
  LevelDescAccessPre w ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff, d.cfg.descFieldBits,
    d.cfg.sc.w, d.j⟩ s ∧
  (d.useAlt ≠ 0 →
    let dj := (Memory.spec 0).clientResult s
      (readLevelDescGenProg ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff, d.cfg.descFieldBits,
        d.cfg.sc.w, d.j⟩)
    let d0 := (Memory.spec 0).clientResult s
      (readLevelDescGenProg ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff, d.cfg.descFieldBits,
        d.cfg.sc.w, 0⟩)
    d0.seedBaseOff ≤ dj.seedBaseOff ∧
    Fits w (d.cfg.altSeedRegionOff + (dj.seedBaseOff - d0.seedBaseOff)))

/-- Parameter-free `Realizes .exact` certificate for `resolveSeedBaseProg`. -/
theorem realizes_resolveSeedBase :
    Realizes .exact resolveSeedBaseProg WordEncoding.encode WordEncoding.encode
      ResolveSeedBasePre (fun _ _ => 0) := by
  realize [realizes_readLevelDescGen]
  all_goals
    obtain ⟨hpj, halt⟩ := h
    have hst := (readLevelDesc_state_and_cost ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff,
      d.cfg.descFieldBits, d.cfg.sc.w, d.j⟩ s).1
    rw [hst] at *
    first
      | exact hpj
      | (obtain ⟨tb, hw_eq, hfb_pos, hfb_w, hbd, hfit_bd, hfr⟩ := hpj
         have h0_le : d.cfg.descBaseOff + (0 + 1) * (24 * d.cfg.descFieldBits) ≤
             d.cfg.descBaseOff + (d.j + 1) * (24 * d.cfg.descFieldBits) :=
           Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.zero_le _))) _
         exact ⟨tb, hw_eq, hfb_pos, hfb_w, h0_le.trans hbd, Fits.of_le hfit_bd h0_le, hfr⟩)
      | (obtain ⟨hsb, hfit⟩ := halt (by assumption)
         first | exact hsb | exact hfit)

private theorem altSeed_add_sub_eq (P : TreeSchedule) (j : ℕ) :
    altSeedRegionOffOf P + (seedBaseOffOf P j - seedBaseOffOf P 0) = altSeedBaseOffOf P j := by
  dsimp only [seedBaseOffOf, altSeedBaseOffOf]
  rw [Finset.range_zero, Finset.sum_empty, add_zero, Nat.add_sub_cancel_left]

/-- Canonical `ResolveSeedBasePre` and `Memory.FramedTriple` specification (`cost ≤ 96`) for
`resolveSeedBaseProg` against `LevelDescTableRep`. -/
theorem resolveSeedBase_spec {P : TreeSchedule} {n_clmul w totalBits : ℕ}
    {d : ResolveSeedBaseArgs} {s : Memory.State}
    (hw_eq : d.cfg.sc.w = w) (hfb_w : d.cfg.descFieldBits ≤ w)
    (halt_eq : d.useAlt ≠ 0 → d.cfg.altSeedRegionOff = altSeedRegionOffOf P)
    (hdesc_rep : LevelDescTableRep P (canonicalLayoutOffsets P) d.cfg.sc.streamBase
      d.cfg.descBaseOff d.cfg.descFieldBits w n_clmul s.mem)
    (hdesc_bd : d.cfg.descBaseOff + (P.depth + 1) * (24 * d.cfg.descFieldBits) ≤ totalBits)
    (hfit_tb : Fits w totalBits)
    (hfr : d.cfg.sc.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (hj : d.j ≤ P.depth) :
    ResolveSeedBasePre w d s ∧
    Memory.FramedTriple w s (resolveSeedBaseProg d) 96 ∅ fun res t =>
      t = s ∧
      res =
        ⟨mkCanonicalLevelDesc P (canonicalLayoutOffsets P) n_clmul d.j,
          seedLevelBaseOff P d.useAlt d.j⟩ := by
  have hfb_pos : 0 < d.cfg.descFieldBits := hdesc_rep.fieldBits_pos
  have hw_pos : 0 < w := lt_of_lt_of_le hfb_pos hfb_w
  have hrj_eq := hdesc_rep d.j hj
  have hr0_eq := hdesc_rep 0 (Nat.zero_le _)
  have hwait_lt : waitRegionOffOf P < 2 ^ d.cfg.descFieldBits := by
    have hw0 := congrArg LevelDesc.waitBaseOff hr0_eq
    dsimp only [readLevelDescPure, mkCanonicalLevelDesc, canonicalLayoutOffsets,
      waitBaseOffOf] at hw0
    rw [Finset.range_zero, Finset.sum_empty, add_zero] at hw0
    exact hw0 ▸ readBitsAt_lt _ _ _ _ _
  obtain ⟨_, _, hresj⟩ := readLevelDesc_state_and_cost ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff,
    d.cfg.descFieldBits, d.cfg.sc.w, d.j⟩ s
  obtain ⟨_, _, hres0⟩ := readLevelDesc_state_and_cost ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff,
    d.cfg.descFieldBits, d.cfg.sc.w, 0⟩ s
  rw [← hw_eq] at hrj_eq hr0_eq
  let locj : LevelDescLoc := ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff,
    d.cfg.descFieldBits, d.cfg.sc.w, d.j⟩
  let loc0 : LevelDescLoc := ⟨d.cfg.sc.streamBase, d.cfg.descBaseOff,
    d.cfg.descFieldBits, d.cfg.sc.w, 0⟩
  obtain ⟨hbdj, hpj⟩ := levelDesc_access_of_le hw_eq hfb_pos hfb_w hdesc_bd hfit_tb hfr hj
  obtain ⟨hbd0, _⟩ := levelDesc_access_of_le hw_eq hfb_pos hfb_w hdesc_bd hfit_tb hfr
    (Nat.zero_le P.depth)
  have hsb0_le : seedBaseOffOf P 0 ≤ seedBaseOffOf P d.j := by
    dsimp only [seedBaseOffOf]
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, Nat.le_add_right]
  have hpre : ResolveSeedBasePre w d s := by
    refine ⟨hpj, fun ha => ?_⟩
    dsimp only
    rw [hresj, hres0, hrj_eq, hr0_eq, halt_eq ha]
    dsimp only [mkCanonicalLevelDesc, canonicalLayoutOffsets]
    refine ⟨hsb0_le, ?_⟩
    rw [altSeed_add_sub_eq]
    exact ((Nat.le_add_right _ _).trans (seedBaseOffOf_add_levelSeedSliceBits_le P d.j).2).trans_lt
      (hwait_lt.trans_le (Nat.pow_le_pow_right Nat.two_pos hfb_w))
  refine ⟨hpre, ?_⟩
  have hftj := readLevelDesc_framedTriple (s := s) (loc := locj)
    hw_eq hfb_pos hbdj hw_pos hfr
  have hft0 := readLevelDesc_framedTriple (s := s) (loc := loc0)
    hw_eq hfb_pos hbd0 hw_pos hfr
  dsimp only [resolveSeedBaseProg, seedLevelBaseOff]
  refine (Memory.FramedTriple.bind (S₁ := ∅) (S₂ := ∅) (c₂ := 48)
      (hftj.mono le_rfl fun dj tj ⟨hdj, htj⟩ => ?_)).frame_mono
    (Set.union_subset Set.Subset.rfl Set.Subset.rfl)
  subst hdj htj
  rw [hrj_eq]
  by_cases ha : d.useAlt = 0
  · rw [ite_eq_left ha, ite_eq_left ha]
    exact Memory.FramedTriple.pure ⟨rfl, rfl⟩
  · rw [ite_eq_right ha, ite_eq_right ha]
    refine (Memory.FramedTriple.bind (S₁ := ∅) (S₂ := ∅) (c₂ := 0)
        (hft0.mono le_rfl fun d0 t0 ⟨hd0, ht0⟩ => ?_)).frame_mono
      (Set.union_subset Set.Subset.rfl Set.Subset.rfl)
    subst hd0 ht0
    rw [hr0_eq, halt_eq ha]
    dsimp only [mkCanonicalLevelDesc, canonicalLayoutOffsets]
    rw [altSeed_add_sub_eq]
    exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

/-! ## Section 3: Slice-Scan `Code.loop` (`O(lenR + 1)` Deterministic Step) -/

/-- Compiled `Code .exact r` scanning `hi` forward from `lo` while `checkCode` sets `rFlag = 1`,
returning the slice end in `rHi` and `lenR = hi - lo` in `rLenR`. -/
@[expose] def scanSliceCode {r : ℕ}
    (r1 rLo rHi rLenR rFlag : Fin r) (checkCode : Code .exact r) : Code .exact r :=
  .seq (.op (.copy rHi rLo))
    (.seq checkCode
      (.seq (.loop (.eq rFlag r1)
              (.seq (.op (.exactBin .add rHi rHi r1)) checkCode))
        (.op (.exactBin .sub rLenR rHi rLo))))

/-- `scanSliceCode` is width-free whenever `checkCode` is width-free. -/
theorem scanSliceCode_not_readsWidth {r : ℕ}
    {r1 rLo rHi rLenR rFlag : Fin r} {checkCode : Code .exact r}
    (h : ¬ checkCode.ReadsWidth) :
    ¬ (scanSliceCode r1 rLo rHi rLenR rFlag checkCode).ReadsWidth := by
  simp only [scanSliceCode, Code.ReadsWidth, Op.exactBin, Op.ReadsWidth, not_or]
  exact ⟨False.elim, h, ⟨⟨by decide, h⟩, by decide⟩⟩

/-- Linear-time deterministic execution of `scanSliceCode`: when `checkCode` sets `rFlag = 1`
for `hi ∈ [lo, hiEnd)` and `0` at `hi = hiEnd`, `scanSliceCode` terminates in
`≤ (T_chk + 3) * (hiEnd - lo + 1) + 1` steps with `rHi = hiEnd`, `rLenR = hiEnd - lo`, and memory
and non-scan registers preserved. -/
theorem execWithin_scanSliceCode {r w T_chk lo hiEnd : ℕ}
    {r1 rLo rHi rLenR rFlag : Fin r} {checkCode : Code .exact r}
    {S_mod : Fin r → Prop} {x₀ : Data r}
    (hlo_hi : lo ≤ hiEnd) (hfit_hi : Fits w hiEnd)
    (h1_ne_hi : r1 ≠ rHi) (hlo_ne_hi : rLo ≠ rHi) (hhi_ne_lenR : rHi ≠ rLenR)
    (hmod_1 : ¬ S_mod r1) (hmod_lo : ¬ S_mod rLo) (hmod_hi : ¬ S_mod rHi)
    (hx_b : x₀.Bounded w) (hx_1 : x₀.regs r1 = 1) (hx_lo : x₀.regs rLo = lo)
    (hchk : ∀ z : Data r, z.Bounded w → z.mem = x₀.mem →
      z.regs r1 = 1 → z.regs rLo = lo → lo ≤ z.regs rHi → z.regs rHi ≤ hiEnd →
      (∀ i, i ≠ rHi → ¬ S_mod i → z.regs i = x₀.regs i) →
      ∃ z' : Data r,
        ExecWithin w checkCode z z' T_chk ∧ z'.mem = z.mem ∧
        z'.regs rFlag = (if z.regs rHi < hiEnd then 1 else 0) ∧
        ∀ i, ¬ S_mod i → z'.regs i = z.regs i) :
    ∃ y : Data r,
      ExecWithin w (scanSliceCode r1 rLo rHi rLenR rFlag checkCode) x₀ y
        ((T_chk + 3) * (hiEnd - lo + 1) + 1) ∧
      y.Bounded w ∧ y.mem = x₀.mem ∧
      y.regs rHi = hiEnd ∧ y.regs rLenR = hiEnd - lo ∧
      ∀ i, i ≠ rHi → i ≠ rLenR → ¬ S_mod i → y.regs i = x₀.regs i := by
  let I : Data r → Prop := fun z =>
    z.Bounded w ∧ z.mem = x₀.mem ∧ z.regs r1 = 1 ∧ z.regs rLo = lo ∧
    lo ≤ z.regs rHi ∧ z.regs rHi ≤ hiEnd ∧
    z.regs rFlag = (if z.regs rHi < hiEnd then 1 else 0) ∧
    ∀ i, i ≠ rHi → ¬ S_mod i → z.regs i = x₀.regs i
  have hstep : ∀ (z : Data r) (v : ℕ), z.Bounded w → z.mem = x₀.mem →
      z.regs r1 = 1 → z.regs rLo = lo → lo ≤ v → v ≤ hiEnd →
      (∀ i, i ≠ rHi → ¬ S_mod i → z.regs i = x₀.regs i) →
      ∃ z', ExecWithin w checkCode (z.set rHi v) z' T_chk ∧ I z' ∧ z'.regs rHi = v := by
    intro z v hzb hzm hz1 hzlo hlo hv hzfr
    have hfb : (z.set rHi v).Bounded w := hzb.set (Fits.of_le hfit_hi hv)
    have h1 : (z.set rHi v).regs r1 = 1 := by
      rw [Data.set_regs, Function.update_of_ne h1_ne_hi, hz1]
    have hlo' : (z.set rHi v).regs rLo = lo := by
      rw [Data.set_regs, Function.update_of_ne hlo_ne_hi, hzlo]
    have hhi : (z.set rHi v).regs rHi = v := by rw [Data.set_regs, Function.update_self]
    have hfr : ∀ i, i ≠ rHi → ¬ S_mod i → (z.set rHi v).regs i = x₀.regs i := fun i hih hsm => by
      rw [Data.set_regs, Function.update_of_ne hih, hzfr i hih hsm]
    obtain ⟨z', hexc, hzm', hzfl', hzfr'⟩ := hchk (z.set rHi v) hfb hzm h1 hlo'
      (hhi.symm ▸ hlo) (hhi.symm ▸ hv) hfr
    have hhi' : z'.regs rHi = v := (hzfr' rHi hmod_hi).trans hhi
    exact ⟨z', hexc, ⟨hexc.bounded hfb, hzm'.trans hzm, (hzfr' r1 hmod_1).trans h1,
      (hzfr' rLo hmod_lo).trans hlo', hhi'.symm ▸ hlo, hhi'.symm ▸ hv,
      by rw [hhi', hzfl', hhi], fun i hih hsm => (hzfr' i hsm).trans (hfr i hih hsm)⟩, hhi'⟩
  obtain ⟨x₂, hex₂, hI₂, hx₂_hi⟩ := hstep x₀ lo hx_b rfl hx_1 hx_lo le_rfl hlo_hi fun _ _ _ => rfl
  obtain ⟨x₃, hex₃, ⟨hx₃_b, hx₃_m, hx₃_1, hx₃_lo, _, hx₃_le, hx₃_fl, hx₃_fr⟩, hnh⟩ :=
    ExecWithin.loop_invariant (w := w) (cond := .eq rFlag r1)
      (body := .seq (.op (.exactBin .add rHi rHi r1)) checkCode) (T := 1 + T_chk)
      I (fun z => hiEnd - z.regs rHi)
      (fun z ⟨hzb, hzm, hz1, hzlo, hzge, hzle, hzfl, hzfr⟩ hhold => by
        have hlt : z.regs rHi < hiEnd := by
          by_contra hge
          simp only [Cond.Holds, hzfl, ite_eq_right hge, hz1] at hhold
          exact Nat.zero_ne_one hhold
        have hadd : (Op.exactBin .add rHi rHi r1).eval w z = some (z.set rHi (z.regs rHi + 1)) := by
          rw [Op.eval_exactBin, hz1]
          exact Data.put_of_fits (Fits.of_le hfit_hi (by omega))
        obtain ⟨zc, hexc, hIc, hzc_hi⟩ :=
          hstep z (z.regs rHi + 1) hzb hzm hz1 hzlo (by omega) (by omega) hzfr
        exact ⟨zc, (ExecWithin.op hadd).seq hexc, hIc, by omega⟩) hI₂
  have hx₃_hi : x₃.regs rHi = hiEnd := by
    by_contra hne
    have hlt : x₃.regs rHi < hiEnd := by omega
    exact hnh (by simp only [Cond.Holds, hx₃_fl, hlt, ↓reduceIte, hx₃_1])
  have hfit_sub : Fits w (hiEnd - lo) := Fits.of_le hfit_hi (Nat.sub_le _ _)
  have hsub : (Op.exactBin .sub rLenR rHi rLo).eval w x₃ = some (x₃.set rLenR (hiEnd - lo)) := by
    rw [Op.eval_exactBin, hx₃_hi, hx₃_lo, BinOp.evalExact, ite_eq_left hlo_hi]
    exact Data.put_of_fits hfit_sub
  rw [hx₂_hi] at hex₃
  refine ⟨x₃.set rLenR (hiEnd - lo), ?_, hx₃_b.set hfit_sub, hx₃_m,
    by rw [Data.set_regs, Function.update_of_ne hhi_ne_lenR, hx₃_hi],
    by rw [Data.set_regs, Function.update_self],
    fun i hih hil hsm => by rw [Data.set_regs, Function.update_of_ne hil, hx₃_fr i hih hsm]⟩
  exact ((hx_lo ▸ ExecWithin.copy).seq (hex₂.seq (hex₃.seq (ExecWithin.op hsub)))).mono (by
    have : (hiEnd - lo) * (1 + T_chk + 2) + (T_chk + 3) = (T_chk + 3) * (hiEnd - lo + 1) := by ring
    omega)

/-! ## Section 4: Non-Vacuity Witnesses -/

private example :
    let cfg : SubtreeLoopCfg := ⟨⟨16, 0, 0, 0, 1, 0, 0⟩, 2, 0, 8, 4, 8, 0, 0, 0, 0, 0⟩
    let s : Memory.State := ⟨fun _ => 0, 32⟩
    let chkCode : Code .exact 5 := .op (.exactBin .sub 4 0 2)
    CheckItemNodeEqPre 16 ⟨cfg, 1, 0, 0⟩ s ∧
    Memory.FramedTriple 16 s (checkItemNodeEqProg ⟨cfg, 1, 0, 0⟩) 2 ∅ (fun r t =>
      t = s ∧ r = 1) ∧
    ReadSubtreeLevelSpanPre 16 ⟨cfg, 0, 1, 1⟩ s ∧
    ResolveSeedBasePre 16 ⟨cfg, 1, 0⟩ s ∧
    ResolveSeedBasePre 16 ⟨cfg, 1, 1⟩ s ∧
    ¬ (scanSliceCode (r := 5) 0 1 2 3 4 chkCode).ReadsWidth ∧
    ∃ (x₀ y : Data 5),
      ExecWithin 16 (scanSliceCode 0 1 2 3 4 chkCode) x₀ y 9 ∧
      y.regs 2 = 1 ∧ y.regs 3 = 1 := by
  let cfg : SubtreeLoopCfg := ⟨⟨16, 0, 0, 0, 1, 0, 0⟩, 2, 0, 8, 4, 8, 0, 0, 0, 0, 0⟩
  let s : Memory.State := ⟨fun _ => 0, 32⟩
  let chkCode : Code .exact 5 := .op (.exactBin .sub 4 0 2)
  have hchk : CheckItemNodeEqPre 16 ⟨cfg, 1, 0, 0⟩ s :=
    fun _ => ⟨384, rfl, by decide, by decide, by decide, by decide, by decide⟩
  have hacc : ∀ ℓ ≤ 1, LevelDescAccessPre 16 ⟨0, 0, 8, 16, ℓ⟩ s := fun ℓ hℓ => by
    dsimp only [LevelDescAccessPre, Fits, s]
    exact ⟨384, rfl, by decide, by decide, by omega, by omega, by decide⟩
  obtain ⟨_, _, hrd0⟩ := readLevelDesc_state_and_cost ⟨0, 0, 8, 16, 0⟩ s
  obtain ⟨_, _, hrd1⟩ := readLevelDesc_state_and_cost ⟨0, 0, 8, 16, 1⟩ s
  have hzero : ∀ off, readBitsAt 0 off 8 16 s.mem = 0 := fun off =>
    readBitSlice_zero rfl rfl
  have hspan : ReadSubtreeLevelSpanPre 16 ⟨cfg, 0, 1, 1⟩ s := by
    refine ⟨hacc 0 (by decide), hacc 1 le_rfl, ?_⟩
    dsimp only
    rw [hrd0, hrd1]
    dsimp only [readLevelDescPure, Fits]
    rw [hzero, hzero]
    decide
  have hseed1 : ResolveSeedBasePre 16 ⟨cfg, 1, 1⟩ s := by
    refine ⟨hacc 1 le_rfl, fun _ => ?_⟩
    dsimp only
    rw [hrd0, hrd1]
    dsimp only [readLevelDescPure, Fits]
    rw [hzero, hzero]
    decide
  let x₀ : Data 5 := ⟨fun i => if i = 0 then 1 else 0, fun _ => 0⟩
  have hx₀_b : x₀.Bounded 16 := ⟨fun i => by
    dsimp only [x₀, Fits]
    split_ifs <;> decide, fun _ => Nat.two_pow_pos 16⟩
  obtain ⟨y, hy_ex, _, _, hy2, hy3, _⟩ := execWithin_scanSliceCode (r1 := 0) (rLo := 1)
    (rHi := 2) (rLenR := 3) (rFlag := 4) (checkCode := chkCode) (S_mod := (· = (4 : Fin 5)))
    (lo := 0) (hiEnd := 1) (T_chk := 1) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hx₀_b rfl rfl
    fun z _ _ hz1 _ _ hzle _ => ⟨z.set 4 (1 - z.regs 2),
      ExecWithin.op (by
        rw [Op.eval_exactBin, hz1, BinOp.evalExact, ite_eq_left hzle]
        exact Data.put_of_fits (show 1 - z.regs 2 < 2 ^ 16 by omega)),
      rfl, by
        rw [Data.set_regs, Function.update_self]
        split_ifs <;> omega,
      fun i hi => by rw [Data.set_regs, Function.update_of_ne hi]⟩
  have hnrw : ¬ chkCode.ReadsWidth := by
    simp only [chkCode, Code.ReadsWidth, Op.exactBin, Op.ReadsWidth]
    decide
  have hft : Memory.FramedTriple 16 s (checkItemNodeEqProg ⟨cfg, 1, 0, 0⟩) 2 ∅ (fun r t =>
      t = s ∧ r = 1) :=
    (checkItemNodeEq_framedTriple hchk).mono le_rfl fun r t ⟨ht, hr⟩ => by
      rw [hr, hzero]
      exact ⟨ht, by decide⟩
  exact ⟨hchk, hft, hspan, ⟨hacc 1 le_rfl, fun h0 => absurd rfl h0⟩, hseed1,
    scanSliceCode_not_readsWidth hnrw, x₀, y, hy_ex, hy2, hy3⟩

private example :
    ∃ (U V n R w : ℕ) (h : ValidRegime U V n R 1 1 1 1),
      let P := canonicalSchedule h
      let cfg := toSubtreeLoopCfg (canonicalTreeLayout h w 0)
      ∀ s : Memory.State,
        cfg.sc.streamBase + packedWords (layoutTotalBits h) 1 w ≤ s.frontier →
        CheckItemNodeEqPre w ⟨cfg, 1, 0, 0⟩ s ∧
        (LevelDescTableRep P (canonicalLayoutOffsets P) cfg.sc.streamBase cfg.descBaseOff
            cfg.descFieldBits w P.cap s.mem →
          ReadSubtreeLevelSpanPre w ⟨cfg, 0, 0, 1⟩ s ∧
          ResolveSeedBasePre w ⟨cfg, 1, 0⟩ s ∧
          ResolveSeedBasePre w ⟨cfg, 1, 1⟩ s) := by
  let L := thresholdLogN 1 1
  let w := 2 * L
  have hL4 : 4 ≤ L := ValidRegime.four_le_thresholdLogN 1 1
  have h2L : 2 ≤ 2 ^ L := (by decide : 2 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right Nat.two_pos hL4)
  have hU_eq : (2 ^ L) ^ (1 + 1) = (2 ^ (2 * L)) ^ 1 := by
    rw [← Nat.pow_mul, Nat.mul_comm L 2, pow_one]
  have h : ValidRegime (2 ^ (2 * L)) 2 (2 ^ L) (2 ^ L) 1 1 1 1 :=
    ⟨le_rfl, le_rfl, le_rfl, by decide, le_rfl, hU_eq.le, hU_eq.symm.le, Nat.two_pow_pos L, le_rfl,
      Nat.le_mul_of_pos_right _ (Nat.log_pos Nat.one_lt_two h2L)⟩
  let P := canonicalSchedule h
  let cfg := toSubtreeLoopCfg (canonicalTreeLayout h w 0)
  have hfb := canonical_descFieldBits_bounds h (le_refl (2 ^ (2 * L)))
  obtain ⟨_, hfit_tb, _⟩ := fits_layoutTotalBits_and_space h (w := w) le_rfl
    (h2L.trans (Nat.pow_le_pow_right Nat.two_pos (by omega)))
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  have hreg := seedRegion_le_waitRegion P
  have hfb_lt : forestBitOffOf P < layoutTotalBits h := forestBitOff_lt_layoutTotalBits h
  have hwm1 : 1 ≤ workMaxSubtreeItems P := by
    have hnf := P.nFloor_pos 1 h1d
    have hnh := P.nHigh_one
    dsimp only [workMaxSubtreeItems]
    omega
  have hitem_le : 1 * (6 * descFieldBits P + 1) ≤
      workMaxSubtreeItems P * (6 * descFieldBits P + 1) := Nat.mul_le_mul_right _ hwm1
  dsimp only [forestBitOffOf, workRKeysOffOf, workRootOverflowSlotsOffOf, workRootOverflowCntOffOf,
    workBridgeSeedOffOf, workRootPrefOffOf, workBucketCntOffOf, workSubtreeItemsOffOf,
    workRadixCntOffOf, workRadixTmpOffOf] at hfb_lt
  have hdesc_bd : descBaseOffOf P + (P.depth + 1) * (24 * descFieldBits P) ≤ layoutTotalBits h :=
    by omega
  have hitem_bd : workSubtreeItemsOffOf P + (0 + 1) * (6 * descFieldBits P + 1) ≤
      layoutTotalBits h := by
    dsimp only [workSubtreeItemsOffOf, workRadixCntOffOf, workRadixTmpOffOf]
    omega
  refine ⟨2 ^ (2 * L), 2, 2 ^ L, 2 ^ L, w, h, fun s hfr =>
    ⟨fun _ => ⟨layoutTotalBits h, rfl, hfb.1, hfb.2, hitem_bd, hfit_tb, hfr⟩, fun hrep => ?_⟩⟩
  exact ⟨(readSubtreeLevelSpan_spec (P := P) (w := w) (d := ⟨cfg, 0, 0, 1⟩) rfl hfb.2 rfl hrep
      hdesc_bd hfit_tb hfr (Nat.zero_le _) h1d (P.numNodes_pos 0)).1,
    (resolveSeedBase_spec (P := P) (w := w) (d := ⟨cfg, 1, 0⟩) rfl hfb.2
      (fun h0 => absurd rfl h0) hrep hdesc_bd hfit_tb hfr h1d).1,
    (resolveSeedBase_spec (P := P) (w := w) (d := ⟨cfg, 1, 1⟩) rfl hfb.2
      (fun _ => rfl) hrep hdesc_bd hfit_tb hfr h1d).1⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample
end
