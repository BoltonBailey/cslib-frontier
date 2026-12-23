/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.LoopPrep
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready

/-!
# Canonical Schedule Specializations (`SubtreeSample.LoopCanonical`)

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024], Section 5.5,
Algorithm 4, `arXiv:2310.20536v1`). Specializes the read-only environment-helper specifications
of `SubtreeSample.LoopEnv` and the four environment-builder specifications of
`SubtreeSample.LoopPrep` to `canonicalSchedule h` and `canonicalTreeLayout h w base` under
minimal regime assumptions (`U ≤ 2 ^ w`, `V ≤ 2 ^ w`, and
`base + totalSpaceWords h w ≤ s.frontier`).

## Main results

* `checkItemNodeEq_canonical_spec`: canonical safety and `Memory.FramedTriple` specification
  (`cost ≤ 2`, read-only `∅`) for `checkItemNodeEqProg`.
* `readSubtreeLevelSpan_canonical_spec`: canonical safety and `Memory.FramedTriple` specification
  (`cost ≤ 96`, read-only `∅`) for `readSubtreeLevelSpanProg`.
* `resolveSeedBase_canonical_spec`: canonical safety and `Memory.FramedTriple` specification
  (`cost ≤ 96`, read-only `∅`) for `resolveSeedBaseProg`.
* `prepCompressLeaf_canonical_spec`: canonical safety and `Memory.FramedTriple` specification
  (`cost ≤ 144`, read-only `∅`) for `prepCompressLeafProg`.
* `prepNodeSeedLeaf_canonical_spec`: canonical safety and `Memory.FramedTriple` specification
  (`cost ≤ 96`, read-only `∅`) for `prepNodeSeedLeafProg`.
* `prepNodeSeedInner_canonical_spec`: canonical safety and `Memory.FramedTriple` specification
  (`cost ≤ 144`, read-only `∅`) for `prepNodeSeedInnerProg`.
* `prepRouteNodeSlice_canonical_spec`: canonical safety and `Memory.FramedTriple` specification
  (`cost ≤ 192`, read-only `∅`) for `prepRouteNodeSliceProg`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample

open Cslib.WordRAM Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout

/-! ## Section 1: Shared Canonical Schedule and Layout Bounds -/

private structure CanonicalLoopBounds {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base : ℕ) (s : Memory.State) : Prop where
  fb_pos : 1 ≤ descFieldBits (canonicalSchedule h)
  fb_le_w : descFieldBits (canonicalSchedule h) ≤ w
  fit_tb : Fits w (layoutTotalBits h)
  fr_stream : (canonicalTreeLayout h w base).mm.streamBase +
    packedWords (layoutTotalBits h) 1 w ≤ s.frontier
  desc_bd : descBaseOffOf (canonicalSchedule h) +
    ((canonicalSchedule h).depth + 1) * (24 * descFieldBits (canonicalSchedule h)) ≤
    layoutTotalBits h
  item_bd : ∀ k ≤ workMaxSubtreeItems (canonicalSchedule h),
    workSubtreeItemsOffOf (canonicalSchedule h) +
      k * (6 * descFieldBits (canonicalSchedule h) + 1) ≤ layoutTotalBits h
  idBits_lt_w : ∀ j, 1 ≤ j → j ≤ (canonicalSchedule h).depth →
    (canonicalSchedule h).idBits j < w
  radBits_lt_w : ∀ j, 1 ≤ j → j ≤ (canonicalSchedule h).depth →
    ((canonicalSchedule h).idBits j + 3) / 4 < w
  fit_radCnt : ∀ j, 1 ≤ j → j ≤ (canonicalSchedule h).depth →
    Fits w (2 ^ (((canonicalSchedule h).idBits j + 3) / 4) *
      ptrBitsOf (canonicalSchedule h) + w)

private theorem canonicalLoopBounds_mk {U V n R p_min q_min p_max q_max w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    {s : Memory.State} (hfr : base + totalSpaceWords h w ≤ s.frontier) :
    CanonicalLoopBounds h w base s := by
  let P := canonicalSchedule h
  obtain ⟨hfb1, hfbw⟩ := canonical_descFieldBits_bounds h hU
  obtain ⟨htb_lt, hfit_tb, _⟩ := fits_layoutTotalBits_and_space h hU hV
  have h8nw : 8 * n * w < 2 ^ w := validRegime_eight_mul_n_mul_w_lt_two_pow h hU
  have hn2 : 2 ≤ n := h.two_le_n
  have hst_eq : (canonicalTreeLayout h w base).mm.streamBase +
      packedWords (layoutTotalBits h) 1 w = base + totalSpaceWords h w := by
    dsimp only [canonicalTreeLayout, canonicalMinimapEnv, totalSpaceWords]
    omega
  have hsr := seedRegion_le_waitRegion P
  obtain ⟨_, _, hwp_f⟩ := workRadixArr_le_forest P
  have hf_lt := forestBitOff_lt_layoutTotalBits h
  have hwp_le : workSubtreeItemsOffOf P +
      workMaxSubtreeItems P * (6 * descFieldBits P + 1) ≤ forestBitOffOf P := by
    dsimp only [workRootPrefOffOf, workBucketCntOffOf] at hwp_f
    omega
  have hdesc_bd : descBaseOffOf P + (P.depth + 1) * (24 * descFieldBits P) ≤
      layoutTotalBits h := by
    dsimp only [workSubtreeItemsOffOf, workRadixCntOffOf, workRadixTmpOffOf] at hwp_le
    dsimp only [P] at hsr hwp_le ⊢
    omega
  have hitem_bd : ∀ k ≤ workMaxSubtreeItems P,
      workSubtreeItemsOffOf P + k * (6 * descFieldBits P + 1) ≤ layoutTotalBits h :=
    fun k hk => by
      have hm := Nat.mul_le_mul_right (6 * descFieldBits P + 1) hk
      dsimp only [P] at hwp_le hm ⊢
      omega
  have hid_lt : ∀ j, 1 ≤ j → j ≤ P.depth → P.idBits j < w := fun j h1 hj => by
    have h2u : 2 * 2 ^ P.idBits j < U := (canonical_idBits_le_descFieldBits h h1 hj).1
    exact (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp (by omega)
  have hrad_lt : ∀ j, 1 ≤ j → j ≤ P.depth → (P.idBits j + 3) / 4 < w := fun j h1 hj => by
    have hid := hid_lt j h1 hj
    omega
  have hfit_rc : ∀ j, 1 ≤ j → j ≤ P.depth →
      Fits w (2 ^ ((P.idBits j + 3) / 4) * ptrBitsOf P + w) := fun j h1 hj => by
    have hmul := Nat.mul_le_mul_right (ptrBitsOf P) (Nat.pow_le_pow_right Nat.two_pos
      (Nat.div_le_div_right (c := 4)
        (Nat.add_le_add_right (Ops.idBits_anti_of_le P le_rfl h1 hj) 3)))
    have hrc_le : 2 ^ ((P.idBits 1 + 3) / 4) * ptrBitsOf P ≤ forestBitOffOf P := by
      dsimp only [workSubtreeItemsOffOf, maxRadBitsOf] at hwp_le
      omega
    have hw_le : w ≤ 4 * n * w := Nat.le_mul_of_pos_left w (by omega : 0 < 4 * n)
    have h8eq : 8 * n * w = 4 * n * w + 4 * n * w := by rw [← Nat.add_mul, ← Nat.add_mul]
    dsimp only [Fits, P] at hmul hrc_le ⊢
    omega
  exact ⟨hfb1, hfbw, hfit_tb, hst_eq.symm ▸ hfr, hdesc_bd, hitem_bd, hid_lt, hrad_lt, hfit_rc⟩

/-! ## Section 2: Canonical `LoopEnv` Specifications -/

/-- Canonical `CheckItemNodeEqPre` and `Memory.FramedTriple` specification (`cost ≤ 2`,
read-only `∅`) for `checkItemNodeEqProg` on `canonicalTreeLayout h w base`. -/
theorem checkItemNodeEq_canonical_spec
    {U V n R p_min q_min p_max q_max w base len curNode hi : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    {s : Memory.State} (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hlen : len ≤ workMaxSubtreeItems (canonicalSchedule h)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let cfg := toSubtreeLoopCfg tl
    let d : CheckItemNodeEqArgs := ⟨cfg, len, curNode, hi⟩
    CheckItemNodeEqPre w d s ∧
    Memory.FramedTriple w s (checkItemNodeEqProg d) 2 ∅ fun res t =>
      t = s ∧
      res =
        if hi < len ∧
            readBitsAt tl.mm.streamBase
              (workSubtreeItemsOffOf P + hi * (6 * descFieldBits P + 1) + 3 * descFieldBits P)
              (descFieldBits P) w s.mem = curNode
        then 1 else 0 := by
  have hb := canonicalLoopBounds_mk h hU hV hfr
  have hpre : CheckItemNodeEqPre w ⟨toSubtreeLoopCfg (canonicalTreeLayout h w base),
      len, curNode, hi⟩ s := fun hlt => by
    dsimp only at hlt
    exact ⟨layoutTotalBits h, rfl, hb.fb_pos, hb.fb_le_w, hb.item_bd (hi + 1) (by omega),
      hb.fit_tb, hb.fr_stream⟩
  exact ⟨hpre, checkItemNodeEq_framedTriple hpre⟩

/-- Canonical `ReadSubtreeLevelSpanPre` and `Memory.FramedTriple` specification (`cost ≤ 96`,
read-only `∅`) for `readSubtreeLevelSpanProg` on `canonicalTreeLayout h w base`. -/
theorem readSubtreeLevelSpan_canonical_spec
    {U V n R p_min q_min p_max q_max w base lvl0 rootNode j : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    {s : Memory.State} (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hdesc : LevelDescTableRep (canonicalSchedule h)
      (canonicalLayoutOffsets (canonicalSchedule h))
      (canonicalTreeLayout h w base).mm.streamBase
      (canonicalTreeLayout h w base).dfs.descBaseOff
      (canonicalTreeLayout h w base).dfs.descFieldBits w (canonicalSchedule h).cap s.mem)
    (h0j : lvl0 ≤ j) (hjd : j ≤ (canonicalSchedule h).depth)
    (hr_lt : rootNode < (canonicalSchedule h).numNodes lvl0) :
    let P := canonicalSchedule h
    let cfg := toSubtreeLoopCfg (canonicalTreeLayout h w base)
    let d : ReadSubtreeLevelSpanArgs := ⟨cfg, lvl0, rootNode, j⟩
    ReadSubtreeLevelSpanPre w d s ∧
    Memory.FramedTriple w s (readSubtreeLevelSpanProg d) 96 ∅ fun res t =>
      t = s ∧
      res =
        ⟨subtreeBase P lvl0 rootNode j, subtreeCount P lvl0 j,
          if j < P.depth then 1 else 0⟩ := by
  have hb := canonicalLoopBounds_mk h hU hV hfr
  exact readSubtreeLevelSpan_spec (P := canonicalSchedule h) (w := w)
    (d := ⟨toSubtreeLoopCfg (canonicalTreeLayout h w base), lvl0, rootNode, j⟩)
    rfl hb.fb_le_w rfl hdesc hb.desc_bd hb.fit_tb hb.fr_stream h0j hjd hr_lt

/-- Canonical `ResolveSeedBasePre` and `Memory.FramedTriple` specification (`cost ≤ 96`,
read-only `∅`) for `resolveSeedBaseProg` on `canonicalTreeLayout h w base`. -/
theorem resolveSeedBase_canonical_spec
    {U V n R p_min q_min p_max q_max w base j useAlt : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    {s : Memory.State} (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hdesc : LevelDescTableRep (canonicalSchedule h)
      (canonicalLayoutOffsets (canonicalSchedule h))
      (canonicalTreeLayout h w base).mm.streamBase
      (canonicalTreeLayout h w base).dfs.descBaseOff
      (canonicalTreeLayout h w base).dfs.descFieldBits w (canonicalSchedule h).cap s.mem)
    (hj : j ≤ (canonicalSchedule h).depth) :
    let P := canonicalSchedule h
    let cfg := toSubtreeLoopCfg (canonicalTreeLayout h w base)
    let d : ResolveSeedBaseArgs := ⟨cfg, j, useAlt⟩
    ResolveSeedBasePre w d s ∧
    Memory.FramedTriple w s (resolveSeedBaseProg d) 96 ∅ fun res t =>
      t = s ∧
      res =
        ⟨mkCanonicalLevelDesc P (canonicalLayoutOffsets P) P.cap j,
          seedLevelBaseOff P useAlt j⟩ := by
  have hb := canonicalLoopBounds_mk h hU hV hfr
  exact resolveSeedBase_spec (P := canonicalSchedule h) (w := w)
    (d := ⟨toSubtreeLoopCfg (canonicalTreeLayout h w base), j, useAlt⟩)
    rfl hb.fb_le_w (fun _ => rfl) hdesc hb.desc_bd hb.fit_tb hb.fr_stream hj

/-! ## Section 3: Canonical `LoopPrep` Specifications -/

/-- Canonical `PrepCompressLeafPre` and `Memory.FramedTriple` specification (`cost ≤ 144`,
read-only `∅`) for `prepCompressLeafProg` on `canonicalTreeLayout h w base` (`2 ≤ j ≤ depth`). -/
theorem prepCompressLeaf_canonical_spec
    {U V n R p_min q_min p_max q_max w base j curNode lo lenR useAlt : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    {s : Memory.State} (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hdesc : LevelDescTableRep (canonicalSchedule h)
      (canonicalLayoutOffsets (canonicalSchedule h))
      (canonicalTreeLayout h w base).mm.streamBase
      (canonicalTreeLayout h w base).dfs.descBaseOff
      (canonicalTreeLayout h w base).dfs.descFieldBits w (canonicalSchedule h).cap s.mem)
    (h2j : 2 ≤ j) (hjd : j ≤ (canonicalSchedule h).depth)
    (hcur : curNode < (canonicalSchedule h).numNodes j) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let cfg := toSubtreeLoopCfg tl
    let d : RouteSliceStepArgs := ⟨cfg, j, curNode, lo, lenR, useAlt⟩
    PrepCompressLeafPre w d s ∧
    Memory.FramedTriple w s (prepCompressLeafProg d) 144 ∅ fun res t =>
      t = s ∧
      res =
        { buf := ⟨w, tl.mm.streamBase, workSubtreeItemsOffOf P,
            descFieldBits P, 6 * descFieldBits P + 1⟩
          lo := lo
          len := lenR
          remPrev := P.remBits (j - 1)
          tp := mkIdTriParams P j w tl.mm.streamBase (seedNodeBitOff P useAlt j curNode)
            tl.dfs.sc.clmulBase base P.cap } := by
  have hb := canonicalLoopBounds_mk h hU hV hfr
  exact prepCompressLeaf_spec (P := canonicalSchedule h) (w := w)
    (d := ⟨toSubtreeLoopCfg (canonicalTreeLayout h w base), j, curNode, lo, lenR, useAlt⟩)
    rfl rfl hb.fb_le_w (fun _ => rfl) hdesc hb.desc_bd hb.fit_tb hb.fr_stream h2j hjd hcur

/-- Canonical `PrepNodeSeedLeafPre` and `Memory.FramedTriple` specification (`cost ≤ 96`,
read-only `∅`) for `prepNodeSeedLeafProg` on `canonicalTreeLayout h w base` (`1 ≤ j ≤ depth`). -/
theorem prepNodeSeedLeaf_canonical_spec
    {U V n R p_min q_min p_max q_max w base j curNode lo lenR useAlt : ℕ}
    {rsBases : RadixScratchBases}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    {s : Memory.State} (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hdesc : LevelDescTableRep (canonicalSchedule h)
      (canonicalLayoutOffsets (canonicalSchedule h))
      (canonicalTreeLayout h w base).mm.streamBase
      (canonicalTreeLayout h w base).dfs.descBaseOff
      (canonicalTreeLayout h w base).dfs.descFieldBits w (canonicalSchedule h).cap s.mem)
    (h1j : 1 ≤ j) (hjd : j ≤ (canonicalSchedule h).depth)
    (hcur : curNode < (canonicalSchedule h).numNodes j)
    (hlo : lo ≤ workMaxSubtreeItems (canonicalSchedule h)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let cfg := toSubtreeLoopCfg tl
    let d : NodeSeedStepArgs := ⟨cfg, rsBases, j, curNode, lo, lenR, useAlt⟩
    PrepNodeSeedLeafPre w d s ∧
    Memory.FramedTriple w s (prepNodeSeedLeafProg d) 96 ∅ fun res t =>
      t = s ∧
      res =
        { env :=
            { tp := mkIdTriParams P j w tl.mm.streamBase (seedNodeBitOff P useAlt j curNode)
                tl.dfs.sc.clmulBase base P.cap
              rs :=
                { keysBase := rsBases.keysBase, valsBase := 0,
                  tmpKeysBase := rsBases.tmpKeysBase, tmpValsBase := 0,
                  cntBase := rsBases.cntBase,
                  cntWords := packedWords (2 ^ ((P.idBits j + 3) / 4)) (ptrBitsOf P) w,
                  len := lenR, keyBits := P.idBits j, valBits := 0,
                  radBits := (P.idBits j + 3) / 4, cntBits := ptrBitsOf P, w := w }
              rp :=
                { usesDoubleTab := 0, dt := ⟨0, 0, 0, 0, 0, 0, 0⟩,
                  tri := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ }
              cnt := ⟨w, tl.mm.streamBase, workBucketCntOffOf P, ptrBitsOf P, 0⟩
              w := w
              streamBase := tl.mm.streamBase
              isInner := 0
              itemsBitOff := workSubtreeItemsOffOf P + lo * (6 * descFieldBits P + 1)
              itemStride := 6 * descFieldBits P + 1
              xRRelOff := descFieldBits P
              xLBits := P.idBits j
              xRBits := descFieldBits P
              branchBits := 0
              maskBranch := 0
              nLowNext := 0
              nHighNext := 0 }
          sb := ⟨tl.mm.streamBase, w, 1⟩
          seedBitOff := seedNodeBitOff P useAlt j curNode
          seedBits := P.nodeHashSeedBits j } := by
  have hb := canonicalLoopBounds_mk h hU hV hfr
  exact prepNodeSeedLeaf_spec (P := canonicalSchedule h) (w := w)
    (d := ⟨toSubtreeLoopCfg (canonicalTreeLayout h w base), rsBases, j, curNode, lo, lenR,
      useAlt⟩)
    rfl rfl hb.fb_le_w (fun _ => rfl) hdesc hb.desc_bd hb.fit_tb hb.fr_stream h1j hjd hcur
    (Fits.of_le hb.fit_tb (hb.item_bd lo hlo)) (hb.radBits_lt_w j h1j hjd)
    (hb.fit_radCnt j h1j hjd)

/-- Canonical `PrepNodeSeedInnerPre` and `Memory.FramedTriple` specification (`cost ≤ 144`,
read-only `∅`) for `prepNodeSeedInnerProg` on `canonicalTreeLayout h w base` (`1 ≤ j < depth`). -/
theorem prepNodeSeedInner_canonical_spec
    {U V n R p_min q_min p_max q_max w base j curNode lo lenR useAlt : ℕ}
    {rsBases : RadixScratchBases}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    {s : Memory.State} (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hdesc : LevelDescTableRep (canonicalSchedule h)
      (canonicalLayoutOffsets (canonicalSchedule h))
      (canonicalTreeLayout h w base).mm.streamBase
      (canonicalTreeLayout h w base).dfs.descBaseOff
      (canonicalTreeLayout h w base).dfs.descFieldBits w (canonicalSchedule h).cap s.mem)
    (h1j : 1 ≤ j) (hlt : j < (canonicalSchedule h).depth)
    (hcur : curNode < (canonicalSchedule h).numNodes j)
    (hlo : lo ≤ workMaxSubtreeItems (canonicalSchedule h)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let cfg := toSubtreeLoopCfg tl
    let d : NodeSeedStepArgs := ⟨cfg, rsBases, j, curNode, lo, lenR, useAlt⟩
    PrepNodeSeedInnerPre w d s ∧
    Memory.FramedTriple w s (prepNodeSeedInnerProg d) 144 ∅ fun res t =>
      t = s ∧
      res =
        { env :=
            { tp := mkIdTriParams P j w tl.mm.streamBase (seedNodeBitOff P useAlt j curNode)
                tl.dfs.sc.clmulBase base P.cap
              rs :=
                { keysBase := rsBases.keysBase, valsBase := 0,
                  tmpKeysBase := rsBases.tmpKeysBase, tmpValsBase := 0,
                  cntBase := rsBases.cntBase,
                  cntWords := packedWords (2 ^ ((P.idBits j + 3) / 4)) (ptrBitsOf P) w,
                  len := lenR, keyBits := P.idBits j, valBits := 0,
                  radBits := (P.idBits j + 3) / 4, cntBits := ptrBitsOf P, w := w }
              rp := mkRouterEvalParams P j w tl.mm.streamBase
                (seedNodeBitOff P useAlt j curNode +
                  FeistelPerm.idCompressorSeedBits (P.idBits j) (P.idCompRightUniv j))
                tl.dfs.sc.clmulBase base P.cap
              cnt := ⟨w, tl.mm.streamBase, workBucketCntOffOf P, ptrBitsOf P, 2 ^ P.branchBits j⟩
              w := w
              streamBase := tl.mm.streamBase
              isInner := 1
              itemsBitOff := workSubtreeItemsOffOf P + lo * (6 * descFieldBits P + 1)
              itemStride := 6 * descFieldBits P + 1
              xRRelOff := descFieldBits P
              xLBits := P.idBits j
              xRBits := descFieldBits P
              branchBits := P.branchBits j
              maskBranch := 2 ^ P.branchBits j - 1
              nLowNext := P.nLow (j + 1)
              nHighNext := P.nHigh (j + 1) }
          sb := ⟨tl.mm.streamBase, w, 1⟩
          seedBitOff := seedNodeBitOff P useAlt j curNode
          seedBits := P.nodeHashSeedBits j } := by
  have hb := canonicalLoopBounds_mk h hU hV hfr
  exact prepNodeSeedInner_spec (P := canonicalSchedule h) (w := w)
    (d := ⟨toSubtreeLoopCfg (canonicalTreeLayout h w base), rsBases, j, curNode, lo, lenR,
      useAlt⟩)
    rfl hb.fb_le_w (fun _ => rfl) hdesc hb.desc_bd hb.fit_tb hb.fr_stream h1j hlt hcur
    (Fits.of_le hb.fit_tb (hb.item_bd lo hlo)) (hb.radBits_lt_w j h1j hlt.le)
    (hb.fit_radCnt j h1j hlt.le)

/-- Canonical `PrepRouteNodeSlicePre` and `Memory.FramedTriple` specification (`cost ≤ 192`,
read-only `∅`) for `prepRouteNodeSliceProg` on `canonicalTreeLayout h w base` (`1 ≤ j < depth`). -/
theorem prepRouteNodeSlice_canonical_spec
    {U V n R p_min q_min p_max q_max w base j curNode lo lenR useAlt : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    {s : Memory.State} (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hdesc : LevelDescTableRep (canonicalSchedule h)
      (canonicalLayoutOffsets (canonicalSchedule h))
      (canonicalTreeLayout h w base).mm.streamBase
      (canonicalTreeLayout h w base).dfs.descBaseOff
      (canonicalTreeLayout h w base).dfs.descFieldBits w (canonicalSchedule h).cap s.mem)
    (h1j : 1 ≤ j) (hlt : j < (canonicalSchedule h).depth)
    (hcur : curNode < (canonicalSchedule h).numNodes j) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let cfg := toSubtreeLoopCfg tl
    let d : RouteSliceStepArgs := ⟨cfg, j, curNode, lo, lenR, useAlt⟩
    PrepRouteNodeSlicePre w d s ∧
    Memory.FramedTriple w s (prepRouteNodeSliceProg d) 192 ∅ fun res t =>
      t = s ∧
      res =
        { route :=
            { buf := ⟨w, tl.mm.streamBase, workSubtreeItemsOffOf P, descFieldBits P,
                6 * descFieldBits P + 1⟩
              cnt := ⟨w, tl.mm.streamBase, workBucketCntOffOf P, ptrBitsOf P, 2 ^ P.branchBits j⟩
              lo := lo
              len := lenR
              isLvlOne := if j = 1 then 1 else 0
              remPrev := if j = 1 then 0 else P.remBits (j - 1)
              baseChild := curNode * 2 ^ P.branchBits j
              branchBits := P.branchBits j
              maskBranch := 2 ^ P.branchBits j - 1
              idBitsSucc := P.idBits (j + 1)
              maskIdSucc := 2 ^ P.idBits (j + 1) - 1
              tp := mkIdTriParams P j w tl.mm.streamBase (seedNodeBitOff P useAlt j curNode)
                tl.dfs.sc.clmulBase base P.cap
              rp := mkRouterEvalParams P j w tl.mm.streamBase
                (seedNodeBitOff P useAlt j curNode +
                  FeistelPerm.idCompressorSeedBits (P.idBits j) (P.idCompRightUniv j))
                tl.dfs.sc.clmulBase base P.cap }
          tgtBitOff := workRadixArrOffOf P
          ptrBits := ptrBitsOf P } := by
  have hb := canonicalLoopBounds_mk h hU hV hfr
  exact prepRouteNodeSlice_spec (P := canonicalSchedule h) (w := w)
    (d := ⟨toSubtreeLoopCfg (canonicalTreeLayout h w base), j, curNode, lo, lenR, useAlt⟩)
    rfl hb.fb_le_w (fun _ => rfl) hdesc hb.desc_bd hb.fit_tb hb.fr_stream h1j hlt hcur
    (hb.idBits_lt_w (j + 1) (by omega) hlt)

/-! ## Section 4: Non-Vacuity Witness -/

private example :
    ∃ (U V n R w : ℕ) (h : ValidRegime U V n R 1 1 1 1),
      let P := canonicalSchedule h
      let tl := canonicalTreeLayout h w 0
      let cfg := toSubtreeLoopCfg tl
      let rb : RadixScratchBases := ⟨0, 0, 0⟩
      let s₀ : Memory.State := ⟨fun _ => 0, totalSpaceWords h w⟩
      CheckItemNodeEqPre w ⟨cfg, 1, 0, 0⟩ s₀ ∧
      Memory.FramedTriple w s₀ (checkItemNodeEqProg ⟨cfg, 1, 0, 0⟩) 2 ∅ (fun res t =>
        t = s₀ ∧ res = 1) ∧
      ∀ s : Memory.State, totalSpaceWords h w ≤ s.frontier →
        LevelDescTableRep P (canonicalLayoutOffsets P) tl.mm.streamBase tl.dfs.descBaseOff
            tl.dfs.descFieldBits w P.cap s.mem →
          ReadSubtreeLevelSpanPre w ⟨cfg, 0, 0, 1⟩ s ∧
          ResolveSeedBasePre w ⟨cfg, 1, 0⟩ s ∧
          ResolveSeedBasePre w ⟨cfg, 1, 1⟩ s ∧
          PrepCompressLeafPre w ⟨cfg, P.depth, 0, 0, 1, 0⟩ s ∧
          PrepNodeSeedLeafPre w ⟨cfg, rb, P.depth, 0, 0, 1, 1⟩ s ∧
          PrepNodeSeedInnerPre w ⟨cfg, rb, 1, 0, 0, 1, 0⟩ s ∧
          PrepRouteNodeSlicePre w ⟨cfg, 1, 0, 0, 1, 1⟩ s := by
  let L := thresholdLogN 1 1
  let w := 2 * L
  have hL4 : 4 ≤ L := ValidRegime.four_le_thresholdLogN 1 1
  have h2L : 2 ≤ 2 ^ L := (by decide : 2 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right Nat.two_pos hL4)
  have hU_eq : (2 ^ L) ^ (1 + 1) = (2 ^ (2 * L)) ^ 1 :=
    (Nat.pow_mul 2 L 2).symm.trans ((congrArg (2 ^ ·) (Nat.mul_comm L 2)).trans (pow_one _).symm)
  have h : ValidRegime (2 ^ (2 * L)) 2 (2 ^ L) (2 ^ L) 1 1 1 1 :=
    ⟨le_rfl, le_rfl, le_rfl, by decide, le_rfl, hU_eq.le, hU_eq.symm.le, Nat.two_pow_pos L, le_rfl,
      Nat.le_mul_of_pos_right _ (Nat.log_pos Nat.one_lt_two h2L)⟩
  let P := canonicalSchedule h
  have hV : 2 ≤ 2 ^ w := h2L.trans (Nat.pow_le_pow_right Nat.two_pos (by omega))
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  have h1_wm : 1 ≤ workMaxSubtreeItems P :=
    (P.nFloor_pos 1 h1d).trans
      ((P.nHigh_one.symm ▸ Nat.le_add_right _ _).trans (nHigh_le_workMax P le_rfl h1d))
  obtain ⟨hchk_pre, hchk_ft⟩ := checkItemNodeEq_canonical_spec (base := 0) (len := 1)
    (curNode := 0) (hi := 0) (s := ⟨fun _ => 0, totalSpaceWords h w⟩) h le_rfl hV
    (Nat.zero_add _).le h1_wm
  refine ⟨2 ^ (2 * L), 2, 2 ^ L, 2 ^ L, w, h, hchk_pre,
    hchk_ft.mono le_rfl fun _ _ ⟨ht, hr⟩ =>
      ⟨ht, hr.trans (ite_eq_left ⟨Nat.zero_lt_one, readBitSlice_zero rfl rfl⟩)⟩,
    fun s hfr hdesc => ?_⟩
  have hfr0 : 0 + totalSpaceWords h w ≤ s.frontier := by omega
  exact ⟨
    (readSubtreeLevelSpan_canonical_spec h le_rfl hV hfr0 hdesc (Nat.zero_le _) h1d
      (P.numNodes_pos 0)).1,
    (resolveSeedBase_canonical_spec (useAlt := 0) h le_rfl hV hfr0 hdesc h1d).1,
    (resolveSeedBase_canonical_spec (useAlt := 1) h le_rfl hV hfr0 hdesc h1d).1,
    (prepCompressLeaf_canonical_spec (lo := 0) (lenR := 1) (useAlt := 0) h le_rfl hV hfr0 hdesc
      P.two_le_depth le_rfl (P.numNodes_pos P.depth)).1,
    (prepNodeSeedLeaf_canonical_spec (rsBases := ⟨0, 0, 0⟩) (lo := 0) (lenR := 1) (useAlt := 1)
      h le_rfl hV hfr0 hdesc h1d le_rfl (P.numNodes_pos P.depth) (Nat.zero_le _)).1,
    (prepNodeSeedInner_canonical_spec (rsBases := ⟨0, 0, 0⟩) (lo := 0) (lenR := 1) (useAlt := 0)
      h le_rfl hV hfr0 hdesc le_rfl P.two_le_depth (P.numNodes_pos 1) (Nat.zero_le _)).1,
    (prepRouteNodeSlice_canonical_spec (lo := 0) (lenR := 1) (useAlt := 1) h le_rfl hV hfr0 hdesc
      le_rfl P.two_le_depth (P.numNodes_pos 1)).1⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample
end
