/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.SingleNodeExec
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.LoopPrep
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Frame
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.LoopDensity
import CslibFrontier.Tactic.StrideOmega

/-!
# Canonical Per-Node Subtree-Sampling Step Specifications (`SubtreeSample.ExecSteps`)

Original formalization infrastructure toward `#5349` (Algorithm 4 in [LiLiangYuZhou2024],
[arXiv:2310.20536v1, Section 5.5](https://arxiv.org/html/2310.20536v1#S5)). Bridges the canonical
environment records produced by `SubtreeSample.LoopCanonical` with
`SeedSample.exists_sampleNodeSeed_code`, `SubtreeSample.routeNodeSlice_spec`, and
`SubtreeSample.compressLeafLoop_spec` under weak regime bounds (`U ≤ 2 ^ w`, `V ≤ 2 ^ w`, and
`base + totalSpaceWords h w ≤ frontier`), with exact per-level cost bounds stated in terms of
`idCompressorCostBound`, `routerRoundCostBound`, and `checkNodeSeedCost`:

1. **Primitive-ID projections (`§1`)**: `primXL` and `primXR`, with positive-level upper bounds
   `primXL_lt` and `primXR_lt`.
2. **Seed-extraction framing (`§2`)**: active-region bitstream frame lemmas for `extractAllSeeds`
   under `U ≤ 2 ^ w` alone.
3. **Canonical per-node step specs (`§3–§5`)**: discharges all canonical workspace, seed-slice,
   scratch, and word-width obligations for node-seed rejection sampling (`Code .standard`,
   `canonical_sampleNodeSeed_step`), inner-slice routing (`canonical_routeNodeSlice_step`), and
   leaf-slice compression (`canonical_compressLeaf_step`), expressing routed and compressed
   `ItemTuple` fields directly via `primCoordAt`, `idAt`, `quotAt`, and `nodeAt`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.primXL`, `primXR`:
  natural-number left and right coordinate projections of `TreeSchedule.PrimId j`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.canonicalItemBuf`,
  `canonicalRadixSortEnv`, `subtreeStepModSet`: canonical `ItemBufEnv`, key-only `RadixSortEnv`,
  and in-block word modification set (trinomial scratch plus unified bitstream).
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.RadixScratchValid`:
  external word-aligned placement predicate for `RadixScratchBases` outside
  `[base, base + totalSpaceWords h w)` and below the memory frontier.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.SampleNodeSeedPost`,
  `EmitNodeSeedSpec`: per-outcome support postcondition and canonical width-free `Code .standard`
  emitter specification for non-root node-seed rejection sampling.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.RouteNodeSlicePost`,
  `CompressLeafPost`: postcondition bundles for canonical inner-slice routing and leaf-slice
  compression.

## Main results

* `primXL_lt`, `primXR_lt`: positive-level (`1 ≤ j`) range bounds for `primXL` and `primXR`.
* `extractAllSeeds_congr_nonseed`, `extractAllSeeds_step_node`: active-region preservation and
  single-node update lemmas for `extractAllSeeds` across `0 ≤ j ≤ depth` under `U ≤ 2 ^ w`.
* `canonical_sampleNodeSeed_step`: existence of a width-free (`¬ReadsWidth`) `Code .standard`
  emitter satisfying `EmitNodeSeedSpec`, drawing each node seed according to
  `OracleComp.evalWith (P.goodSeedLaw _) (P.queryGoodOrArb j _ _)`.
* `canonical_routeNodeSlice_step`: canonical `RouteNodeSlicePre` and `Memory.FramedTriple`
  specification for `routeNodeSliceGenProg` (`1 ≤ j < depth`).
* `canonical_compressLeaf_step`: canonical `CompressLeafLoopPre` and `Memory.FramedTriple`
  specification for `compressLeafLoopProg` at `P.depth`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSample
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleBase
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleCheck
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.StepCoordProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.TrinomialEvalProg
open scoped ENNReal

/-! ## Section 1: Primitive-ID Projections -/

/-- Left coordinate value of `P.PrimId j` (`< 2 ^ P.branchBits 0` at `j = 0`,
`< 2 ^ P.idBits j` at `j ≥ 1`). -/
@[expose] def primXL {P : TreeSchedule} : ∀ {j : ℕ}, P.PrimId j → ℕ
  | 0, p => p.1.val
  | _ + 1, p => p.1.val

/-- Right coordinate value of `P.PrimId j` (`< P.routerRightUniv 0` at `j = 0`,
`< P.idCompRightUniv j` at `j ≥ 1`). -/
@[expose] def primXR {P : TreeSchedule} : ∀ {j : ℕ}, P.PrimId j → ℕ
  | 0, p => p.2.val
  | _ + 1, p => p.2.val

/-- At positive levels `1 ≤ j`, `primXL p` lies strictly below `2 ^ P.idBits j`. -/
theorem primXL_lt {P : TreeSchedule} {j : ℕ} (h1 : 1 ≤ j) (p : P.PrimId j) :
    primXL p < 2 ^ P.idBits j := by
  cases j with
  | zero => exact (Nat.not_succ_le_zero 0 h1).elim
  | succ _ => exact p.1.isLt

/-- At positive levels `1 ≤ j`, `primXR p` lies strictly below `P.idCompRightUniv j`. -/
theorem primXR_lt {P : TreeSchedule} {j : ℕ} (h1 : 1 ≤ j) (p : P.PrimId j) :
    primXR p < P.idCompRightUniv j := by
  cases j with
  | zero => exact (Nat.not_succ_le_zero 0 h1).elim
  | succ _ => exact p.2.isLt

/-! ## Section 2: Seed-Extraction Framing -/

private theorem extractNodeSeed_canonical_congr
    {U V n R p_min q_min p_max q_max w streamBase ℓ nodeBitOff : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w)
    {mem mem' : ℕ → ℕ}
    (hbit : ∀ pos, nodeBitOff ≤ pos →
      pos < nodeBitOff + (canonicalSchedule h).nodeHashSeedBits ℓ →
      readBitsAt streamBase pos 1 w mem' = readBitsAt streamBase pos 1 w mem) :
    extractNodeSeed (canonicalSchedule h) ℓ streamBase nodeBitOff
        (canonicalSchedule h).cap w mem' =
      extractNodeSeed (canonicalSchedule h) ℓ streamBase nodeBitOff
        (canonicalSchedule h).cap w mem := by
  obtain ⟨hcl_w, hdt_w⟩ := Ops.canonical_seed_widths_le_w h hU
  exact extractNodeSeed_congr_bits (canonicalSchedule h)
    (fun _ => (effChunkBits_le_clmulChunkBits _ _).trans hcl_w)
    (fun _ _ => (effChunkBits_le_clmulChunkBits _ _).trans hcl_w)
    (fun hlt hdt => ⟨(hdt_w ℓ hlt).2 hdt, (hdt_w ℓ hlt).1⟩) hbit

/-- `extractAllSeeds` is unchanged whenever `mem'` and `mem` agree on every bit in the active seed
region selected by `useAlt` (`[seedRegionOffOf, altSeedRegionOffOf)` for `useAlt = 0`,
`[altSeedRegionOffOf, waitRegionOffOf)` otherwise). -/
theorem extractAllSeeds_congr_nonseed
    {U V n R p_min q_min p_max q_max w streamBase useAlt : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w)
    {mem mem' : ℕ → ℕ}
    (hbits : ∀ pos,
      (if useAlt = 0 then seedRegionOffOf (canonicalSchedule h)
       else altSeedRegionOffOf (canonicalSchedule h)) ≤ pos →
      pos < (if useAlt = 0 then altSeedRegionOffOf (canonicalSchedule h)
             else waitRegionOffOf (canonicalSchedule h)) →
      readBitsAt streamBase pos 1 w mem' = readBitsAt streamBase pos 1 w mem) :
    extractAllSeeds (canonicalSchedule h) useAlt streamBase (canonicalSchedule h).cap w mem' =
      extractAllSeeds (canonicalSchedule h) useAlt streamBase (canonicalSchedule h).cap w mem := by
  ext ℓ hℓ u
  obtain ⟨hlo_b, hhi_b⟩ := seedNodeBitOff_bounds (canonicalSchedule h) useAlt hℓ u.val u.isLt
  exact extractNodeSeed_canonical_congr h hU fun pos hlo hhi =>
    hbits pos (hlo_b.trans hlo) (hhi.trans_le hhi_b)

/-- Updating only node `(j, cur)`'s seed slice within the active seed region selected by `useAlt`
updates `extractAllSeeds` at `(j, cur)` via `Function.update` and preserves all other levels and
nodes (`0 ≤ j ≤ depth`). -/
theorem extractAllSeeds_step_node
    {U V n R p_min q_min p_max q_max w streamBase useAlt j : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w)
    (hjd : j ≤ (canonicalSchedule h).depth) (cur : Fin ((canonicalSchedule h).numNodes j))
    {mem mem' : ℕ → ℕ}
    (hbits : ∀ pos,
      (if useAlt = 0 then seedRegionOffOf (canonicalSchedule h)
       else altSeedRegionOffOf (canonicalSchedule h)) ≤ pos →
      pos < (if useAlt = 0 then altSeedRegionOffOf (canonicalSchedule h)
             else waitRegionOffOf (canonicalSchedule h)) →
      (pos < seedNodeBitOff (canonicalSchedule h) useAlt j cur.val ∨
        seedNodeBitOff (canonicalSchedule h) useAlt j cur.val +
          (canonicalSchedule h).nodeHashSeedBits j ≤ pos) →
      readBitsAt streamBase pos 1 w mem' = readBitsAt streamBase pos 1 w mem) :
    let P := canonicalSchedule h
    let gNew := extractNodeSeed P j streamBase (seedNodeBitOff P useAlt j cur.val) P.cap w mem'
    let sOld := extractAllSeeds P useAlt streamBase P.cap w mem
    let sNew := extractAllSeeds P useAlt streamBase P.cap w mem'
    sNew.seed j hjd = Function.update (sOld.seed j hjd) cur gNew ∧
    ∀ (i : ℕ) (hi : i ≤ P.depth) (v : Fin (P.numNodes i)),
      i ≠ j → sNew.seed i hi v = sOld.seed i hi v := by
  intro P gNew sOld sNew
  have hother : ∀ (i : ℕ) (hi : i ≤ P.depth) (v : Fin (P.numNodes i)),
      (i, v.val) ≠ (j, cur.val) → sNew.seed i hi v = sOld.seed i hi v := fun i hi v hne => by
    obtain ⟨hlo_b, hhi_b⟩ := seedNodeBitOff_bounds P useAlt hi v.val v.isLt
    have hsep := seedNodeBitOff_disjoint P useAlt hi hjd v.isLt cur.isLt hne
    exact extractNodeSeed_canonical_congr h hU fun pos hlo hhi =>
      hbits pos (hlo_b.trans hlo) (hhi.trans_le hhi_b)
        (hsep.imp hhi.trans_le (fun h2 => h2.trans hlo))
  refine ⟨funext fun v => ?_, fun i hi v hij => hother i hi v fun he => hij (Prod.mk.inj he).1⟩
  by_cases hv : v = cur
  · rw [hv]
    exact (Function.update_self cur gNew (sOld.seed j hjd)).symm
  · rw [Function.update_of_ne hv]
    exact hother j hjd v fun he => hv (Fin.ext (Prod.mk.inj he).2)

/-! ## Section 3: Shared Canonical Environments and Layout Bounds -/

/-- Canonical packed `ItemBufEnv` for `workSubtreeItemsOffOf` on `canonicalTreeLayout h w base`. -/
@[expose] def canonicalItemBuf {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base : ℕ) : ItemBufEnv :=
  let P := canonicalSchedule h
  ⟨w, (canonicalTreeLayout h w base).mm.streamBase, workSubtreeItemsOffOf P,
    descFieldBits P, 6 * descFieldBits P + 1⟩

/-- Canonical key-only (`valBits = 0`) `RadixSortEnv` assembled by `prepNodeSeedLeafProg` and
`prepNodeSeedInnerProg` at level `j` for slice length `lenR` and scratch bases `rsBases`. -/
@[expose] def canonicalRadixSortEnv (P : TreeSchedule) (w j lenR : ℕ)
    (rsBases : RadixScratchBases) : RadixSortEnv :=
  { keysBase := rsBases.keysBase, valsBase := 0,
    tmpKeysBase := rsBases.tmpKeysBase, tmpValsBase := 0,
    cntBase := rsBases.cntBase,
    cntWords := packedWords (2 ^ ((P.idBits j + 3) / 4)) (ptrBitsOf P) w,
    len := lenR, keyBits := P.idBits j, valBits := 0,
    radBits := (P.idBits j + 3) / 4, cntBits := ptrBitsOf P, w := w }

/-- Canonical in-block word footprint of a per-node subtree-sampling, routing, or leaf-compression
step: the trinomial scratch buffer `[base, base + scratchWords P w)` together with the unified
bitstream block `[streamBase, streamBase + packedWords (layoutTotalBits h) 1 w)`. -/
@[expose] def subtreeStepModSet {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base : ℕ) : Set ℕ :=
  let tl := canonicalTreeLayout h w base
  Set.Ico base (base + scratchWords (canonicalSchedule h) w) ∪
    Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (layoutTotalBits h) 1 w)

/-- External placement predicate for word-aligned key-only radix-sort scratch bases `rsBases`
outside the canonical dictionary block `[base, base + totalSpaceWords h w)` and below `frontier`
at level `j` and slice length `lenR`. -/
structure RadixScratchValid {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base j lenR frontier : ℕ)
    (rsBases : RadixScratchBases) : Prop where
  /-- Every word in the radix-sort working region lies strictly below `frontier`. -/
  work_lt : ∀ a ∈ (canonicalRadixSortEnv (canonicalSchedule h) w j lenR rsBases).workReg,
    a < frontier
  /-- The primary key, temporary key, and histogram-count scratch blocks are pairwise disjoint. -/
  disj :
    let rs := canonicalRadixSortEnv (canonicalSchedule h) w j lenR rsBases
    List.Pairwise Disjoint [rs.keysReg, rs.tmpKeysReg, rs.cntReg]
  /-- The radix-sort working region is disjoint from the canonical dictionary block
  `[base, base + totalSpaceWords h w)` (trinomial scratch, `clmul` table, and bitstream). -/
  disj_block :
    Disjoint (canonicalRadixSortEnv (canonicalSchedule h) w j lenR rsBases).workReg
      (Set.Ico base (base + totalSpaceWords h w))

private structure CanonicalStepBounds {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base j curNode lo lenR useAlt : ℕ) (s : Memory.State) : Prop where
  rdy : SeedEvalReady (canonicalSchedule h) w (layoutTotalBits h)
    (canonicalTreeLayout h w base).mm.streamBase
    (canonicalTreeLayout h w base).dfs.sc.clmulBase base (canonicalSchedule h).cap s
  fb_le_w : descFieldBits (canonicalSchedule h) ≤ w
  pb_pos : 1 ≤ ptrBitsOf (canonicalSchedule h)
  pb_le_w : ptrBitsOf (canonicalSchedule h) ≤ w
  id_le_fb : (canonicalSchedule h).idBits j ≤ descFieldBits (canonicalSchedule h)
  len_lt_pb : lenR < 2 ^ ptrBitsOf (canonicalSchedule h)
  seed_le_items :
    seedNodeBitOff (canonicalSchedule h) useAlt j curNode +
      (canonicalSchedule h).nodeHashSeedBits j ≤ workSubtreeItemsOffOf (canonicalSchedule h)
  tmp_le_items :
    workRadixTmpOffOf (canonicalSchedule h) ≤ workSubtreeItemsOffOf (canonicalSchedule h)
  items_le_cnt :
    workSubtreeItemsOffOf (canonicalSchedule h) +
      (lo + lenR) * (6 * descFieldBits (canonicalSchedule h) + 1) ≤
      workBucketCntOffOf (canonicalSchedule h)
  cnt_lt_tb : workBucketCntOffOf (canonicalSchedule h) < layoutTotalBits h
  cnt_end : j < (canonicalSchedule h).depth →
    workBucketCntOffOf (canonicalSchedule h) +
      2 ^ (canonicalSchedule h).branchBits j * ptrBitsOf (canonicalSchedule h) ≤
      workRootPrefOffOf (canonicalSchedule h)
  pref_lt_tb : workRootPrefOffOf (canonicalSchedule h) < layoutTotalBits h
  buf_valid : ItemBufValid w (layoutTotalBits h) (workMaxSubtreeItems (canonicalSchedule h))
    (canonicalItemBuf h w base) s
  disj_st_cl :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    Disjoint (Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (layoutTotalBits h) 1 w))
      (Set.Ico tl.dfs.sc.clmulBase (tl.dfs.sc.clmulBase +
        packedWords (2 ^ (2 * clmulChunkBits P.cap)) (2 * clmulChunkBits P.cap) w))
  tri_sub :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    triScratchSet w (mkIdTriParams P j w tl.mm.streamBase (seedNodeBitOff P useAlt j curNode)
      tl.dfs.sc.clmulBase base P.cap) ⊆ Set.Ico base (base + scratchWords P w)
  rt_sub : j < (canonicalSchedule h).depth →
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    routerScratchSet w (mkRouterEvalParams P j w tl.mm.streamBase
      (seedNodeBitOff P useAlt j curNode +
        FeistelPerm.idCompressorSeedBits (P.idBits j) (P.idCompRightUniv j))
      tl.dfs.sc.clmulBase base P.cap) ⊆ Set.Ico base (base + scratchWords P w)

private theorem canonicalStepBounds_mk
    {U V n R p_min q_min p_max q_max w base j curNode lo lenR useAlt : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    {s : Memory.State} (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hclmul : ClmulTabRep (canonicalTreeLayout h w base).dfs.sc.clmulBase
      (clmulChunkBits (canonicalSchedule h).cap) w s.mem)
    (h1j : 1 ≤ j) (hjd : j ≤ (canonicalSchedule h).depth)
    (hcur : curNode < (canonicalSchedule h).numNodes j)
    (hlo_len : lo + lenR ≤ workMaxSubtreeItems (canonicalSchedule h)) :
    CanonicalStepBounds h w base j curNode lo lenR useAlt s := by
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w base
  have hrdy := Ops.canonical_seedEvalReady h hU hV hfr hclmul
  obtain ⟨hfb1, hfbw⟩ := canonical_descFieldBits_bounds h hU
  obtain ⟨hpb1, hpbw⟩ := canonical_ptrBits_bounds h hU
  obtain ⟨-, -, halt_w, hw_arr⟩ := seedRegion_le_waitRegion P
  obtain ⟨harr_tmp, htmp_cnt, hpref_f⟩ := workRadixArr_le_forest P
  have htmp_it : workRadixTmpOffOf P ≤ workSubtreeItemsOffOf P :=
    htmp_cnt.trans (Nat.le_add_right _ _)
  have hseed_bd := (seedNodeBitOff_bounds P useAlt hjd curNode hcur).2
  have hseed_it : seedNodeBitOff P useAlt j curNode + P.nodeHashSeedBits j ≤
      workSubtreeItemsOffOf P := by
    split_ifs at hseed_bd <;> omega
  have hcap_cnt : workSubtreeItemsOffOf P +
      workMaxSubtreeItems P * (6 * descFieldBits P + 1) ≤ workBucketCntOffOf P := le_rfl
  have hlo_len' : lo + lenR ≤ workMaxSubtreeItems P := hlo_len
  have hit_cnt : workSubtreeItemsOffOf P +
      (lo + lenR) * (6 * descFieldBits P + 1) ≤ workBucketCntOffOf P := by
    stride_omega [hcap_cnt, hlo_len']
  have hpref_lt : workRootPrefOffOf P < layoutTotalBits h :=
    hpref_f.trans_lt (forestBitOff_lt_layoutTotalBits h)
  have hcnt_lt : workBucketCntOffOf P < layoutTotalBits h :=
    (Nat.le_add_right _ _).trans_lt hpref_lt
  have hscr : ∀ {L₀ cEff : ℕ},
      ScratchSafeAt w (layoutTotalBits h) tl.mm.streamBase tl.dfs.sc.clmulBase base
        (clmulChunkBits P.cap) L₀ cEff s →
      Set.Ico base (base + packedWords (6 * L₀) cEff w) ⊆
        Set.Ico base (base + scratchWords P w) := fun hsafe => by
    obtain ⟨-, -, hcs, -⟩ := hsafe
    refine Set.Ico_subset_Ico_right (hcs.resolve_left ?_)
    have hpw : 2 ≤ packedWords (2 ^ (2 * clmulChunkBits P.cap)) (2 * clmulChunkBits P.cap) w :=
      Nat.le_add_left 2 _
    have hcl : base ≤ tl.dfs.sc.clmulBase := Nat.le_add_right base _
    omega
  refine ⟨hrdy, hfbw, hpb1, hpbw, (canonical_idBits_le_descFieldBits h h1j hjd).2,
    ((Nat.le_add_left lenR lo).trans hlo_len).trans_lt
      (canonical_workMax_lt_two_pow_ptrBits h),
    hseed_it, htmp_it, hit_cnt, hcnt_lt,
    fun hlt => ?_, hpref_lt,
    ⟨rfl, hfb1, hfbw, rfl, hcap_cnt.trans hcnt_lt.le, hrdy.hfit_tb, hrdy.hfr_st⟩,
    Set.Ico_disjoint_Ico.mpr ?_, hscr (hrdy.hid_tri_ready j h1j hjd), fun hlt => ?_⟩
  · dsimp only [workRootPrefOffOf]
    stride_omega [branchFactor_le_workBucketCntLen (canonicalSchedule h) hlt]
  · dsimp only [canonicalTreeLayout, canonicalMinimapEnv, DfsProbe.mkCanonicalDfsEnv,
      mkCanonicalScalars, clmulWords]
    omega
  · dsimp only [routerScratchSet, mkRouterEvalParams]
    by_cases hdt : (canonicalSchedule h).usesDoubleTabRouter j
    · rw [ite_eq_left hdt, ite_eq_left rfl]
      exact Set.empty_subset _
    · rw [ite_eq_right hdt, ite_eq_right Nat.zero_ne_one]
      exact hscr (hrdy.hrouter_tri_ready j hlt hdt)

private theorem quotAt_step_val {P : TreeSchedule} (g : P.SeedAssignment) {j : ℕ}
    (h1 : 1 ≤ j) (hj : j ≤ P.depth) (x : Fin P.paddedUniv) {f1 f2 : ℕ}
    (hf1 : f1 = primXR (g.primCoordAt j hj x).2)
    (hf2 : ∀ _ : 1 < j,
      f2 = (g.quotAt (j - 1) (by omega) ((Nat.sub_le j 1).trans hj) x).val) :
    (if j = 1 then f1 else f2 * 2 ^ (if j = 1 then 0 else P.remBits (j - 1)) + f1) =
      (g.quotAt j h1 hj x).val := by
  cases j with
  | zero => exact (Nat.not_succ_le_zero 0 h1).elim
  | succ m =>
    have hs := quotAt_succ_val_eq P g hj x
    rcases hpc : g.primCoordAt (m + 1) hj x with ⟨_, _, _⟩
    rw [hpc] at hs hf1
    dsimp only at hs
    by_cases hm : 0 < m
    · have hne : m + 1 ≠ 1 := by omega
      rw [ite_eq_right hne, ite_eq_right hne, hf2 (by omega), hf1, hs, dite_eq_left hm]
      rfl
    · obtain rfl : m = 0 := by omega
      rw [ite_eq_left rfl, hf1, hs, dite_eq_right hm]
      rfl

/-! ## Section 4: Canonical Node-Seed Rejection-Sampling Step -/

/-- Per-outcome postcondition on each state `y ∈ μ.support` produced by a canonical node-seed
rejection-sampling step at level `j` (`1 ≤ j ≤ depth`), node `curNode`, and seed region
`useAlt`. -/
structure SampleNodeSeedPost {U V n R p_min q_min p_max q_max r nTmp : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base j curNode lenR useAlt : ℕ) (rsBases : RadixScratchBases)
    (frontier oneReg : Fin r) (tmp : Fin (1 + nTmp + 1) → Fin r)
    (sPrim : Finset ((canonicalSchedule h).PrimId j)) (x y : Data r) : Prop where
  /-- All registers and memory cells of `y` remain `w`-bit bounded. -/
  bounded : y.Bounded w
  /-- The frontier register is unchanged. -/
  frontier_eq : y.regs frontier = x.regs frontier
  /-- Every register outside `{frontier, oneReg}` and `Set.range tmp` is unchanged. -/
  regs_eq : ∀ i, i ≠ frontier → i ≠ oneReg → (∀ j', tmp j' ≠ i) → y.regs i = x.regs i
  /-- The shared Four-Russians `clmul` lookup table is preserved. -/
  clmul : ClmulTabRep (canonicalTreeLayout h w base).dfs.sc.clmulBase
    (clmulChunkBits (canonicalSchedule h).cap) w y.mem
  /-- The newly extracted node seed is good for `sPrim`. -/
  good :
    let P := canonicalSchedule h
    P.IsGoodNodeSeed j
      (extractNodeSeed P j (canonicalTreeLayout h w base).mm.streamBase
        (seedNodeBitOff P useAlt j curNode) P.cap w y.mem) sPrim
  /-- Every allocated word outside `subtreeStepModSet` and the radix-sort working region is
  unchanged. -/
  mem_frame : ∀ addr < x.regs frontier,
    addr ∉ subtreeStepModSet h w base ∪
      (canonicalRadixSortEnv (canonicalSchedule h) w j lenR rsBases).workReg →
    y.mem addr = x.mem addr
  /-- Every bitstream slice (`off < layoutTotalBits h`, `width ≤ w`) ordered-separated from the
  sampled node-seed slice and (at inner levels `j < depth`) from
  `[workBucketCntOffOf, workRootPrefOffOf)` is unchanged. -/
  bit_frame :
    let P := canonicalSchedule h
    let nodeBitOff := seedNodeBitOff P useAlt j curNode
    ∀ off width, off < layoutTotalBits h → width ≤ w →
      (off + width ≤ nodeBitOff ∨ nodeBitOff + P.nodeHashSeedBits j ≤ off) →
      (j < P.depth → off + width ≤ workBucketCntOffOf P ∨ workRootPrefOffOf P ≤ off) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w y.mem =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w x.mem

/-- Canonical width-free (`¬ReadsWidth`) `Code .standard` emitter contract specializing
`SeedSample.exists_sampleNodeSeed_code` to `canonicalSchedule h` and
`canonicalTreeLayout h w base` (matching the `NodeSeedTrialInput` assembled by
`prepNodeSeedInnerProg` at `j < depth` and `prepNodeSeedLeafProg` at `j = depth`). -/
@[expose] def EmitNodeSeedSpec (nTmp C : ℕ)
    (emit : ∀ {r : ℕ}, (frontier oneReg : Fin r) →
      (Fin (WordEncoding.width NodeSeedTrialInput) → Fin r) →
      (Fin (1 + nTmp + 1) → Fin r) → Code .standard r) : Prop :=
  ∀ {r : ℕ} (frontier oneReg : Fin r)
    (src : Fin (WordEncoding.width NodeSeedTrialInput) → Fin r)
    (tmp : Fin (1 + nTmp + 1) → Fin r),
    Function.Injective tmp → (∀ i j', src i ≠ tmp j') → (∀ j', tmp j' ≠ frontier) →
    (∀ i, src i ≠ frontier) → oneReg ≠ frontier → (∀ i, src i ≠ oneReg) →
    (∀ j', tmp j' ≠ oneReg) →
    ¬ (emit frontier oneReg src tmp).ReadsWidth ∧
    ∀ {U V n R p_min q_min p_max q_max w base j curNode lo lenR useAlt : ℕ}
      {rsBases : RadixScratchBases} {rp : RouterEvalParams}
      (h : ValidRegime U V n R p_min q_min p_max q_max),
      U ≤ 2 ^ w → V ≤ 2 ^ w → 1 ≤ j → ∀ (hjd : j ≤ (canonicalSchedule h).depth),
      curNode < (canonicalSchedule h).numNodes j →
      lo + lenR ≤ workMaxSubtreeItems (canonicalSchedule h) →
      (canonicalSchedule h).nLow j ≤ lenR → lenR ≤ (canonicalSchedule h).nHigh j →
      ∀ (items : Fin lenR → (canonicalSchedule h).PrimId j), Function.Injective items →
      ∀ (x : Data r), x.Bounded w →
      base + totalSpaceWords h w ≤ x.regs frontier →
      ClmulTabRep (canonicalTreeLayout h w base).dfs.sc.clmulBase
        (clmulChunkBits (canonicalSchedule h).cap) w x.mem →
      RadixScratchValid h w base j lenR (x.regs frontier) rsBases →
      let P := canonicalSchedule h
      let tl := canonicalTreeLayout h w base
      let nodeBitOff := seedNodeBitOff P useAlt j curNode
      let stride := 6 * descFieldBits P + 1
      let itemsBitOff := workSubtreeItemsOffOf P + lo * stride
      let env : NodeSeedCheckEnv :=
        { tp := mkIdTriParams P j w tl.mm.streamBase nodeBitOff tl.dfs.sc.clmulBase base P.cap
          rs := canonicalRadixSortEnv P w j lenR rsBases
          rp := rp
          cnt := ⟨w, tl.mm.streamBase, workBucketCntOffOf P, ptrBitsOf P,
            if j < P.depth then 2 ^ P.branchBits j else 0⟩
          w := w, streamBase := tl.mm.streamBase, isInner := if j < P.depth then 1 else 0,
          itemsBitOff := itemsBitOff, itemStride := stride,
          xRRelOff := descFieldBits P, xLBits := P.idBits j, xRBits := descFieldBits P,
          branchBits := if j < P.depth then P.branchBits j else 0,
          maskBranch := if j < P.depth then 2 ^ P.branchBits j - 1 else 0,
          nLowNext := if j < P.depth then P.nLow (j + 1) else 0,
          nHighNext := if j < P.depth then P.nHigh (j + 1) else 0 }
      let d : NodeSeedTrialInput :=
        { env := env, sb := ⟨tl.mm.streamBase, w, 1⟩, seedBitOff := nodeBitOff,
          seedBits := P.nodeHashSeedBits j }
      let sPrim : Finset (P.PrimId j) := Finset.univ.image items
      (j < P.depth → rp = mkRouterEvalParams P j w tl.mm.streamBase
        (nodeBitOff + FeistelPerm.idCompressorSeedBits (P.idBits j) (P.idCompRightUniv j))
        tl.dfs.sc.clmulBase base P.cap) →
      x.regs ∘ src = WordEncoding.encode d →
      (∀ i : Fin lenR,
        readBitsAt tl.mm.streamBase (itemsBitOff + i.val * stride) (P.idBits j) w x.mem =
          primXL (items i) ∧
        readBitsAt tl.mm.streamBase (itemsBitOff + i.val * stride + descFieldBits P)
          (descFieldBits P) w x.mem = primXR (items i)) →
      ∃ μ : PMF (Data r),
        ExecCodeDist w (emit frontier oneReg src tmp) x μ
          ((2 * (C * (P.nodeHashSeedBits j * 7 + checkNodeSeedCost P j P.cap env + 2)) + 8 : ℕ) :
            ℝ≥0∞) ∧
        μ.map (fun y => extractNodeSeed P j tl.mm.streamBase nodeBitOff P.cap w y.mem) =
          Cslib.OracleComp.evalWith (P.goodSeedLaw (canonicalSchedule_concentrationReady h))
            (P.queryGoodOrArb j hjd sPrim) ∧
        ∀ y ∈ μ.support,
          SampleNodeSeedPost h w base j curNode lenR useAlt rsBases frontier oneReg tmp sPrim x y

private theorem radixSortValid_of_scratch
    {U V n R p_min q_min p_max q_max w base j lenR : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {rsBases : RadixScratchBases}
    {s : Memory.State} (hrs : RadixScratchValid h w base j lenR s.frontier rsBases)
    (hid_lt : (canonicalSchedule h).idBits j < w)
    (hpb_le : ptrBitsOf (canonicalSchedule h) ≤ w)
    (hlen_lt : lenR < 2 ^ ptrBitsOf (canonicalSchedule h)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let rs := canonicalRadixSortEnv P w j lenR rsBases
    RadixSortValid w rs s ∧
    Disjoint rs.workReg (Set.Ico tl.dfs.sc.clmulBase (tl.dfs.sc.clmulBase + clmulWords P w)) ∧
    Disjoint rs.workReg
      (Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (layoutTotalBits h) 1 w)) ∧
    Disjoint rs.keysReg (Set.Ico base (base + scratchWords P w)) := by
  intro P tl rs
  have hblk : tl.dfs.sc.clmulBase + clmulWords P w ≤ base + totalSpaceWords h w ∧
      tl.mm.streamBase + packedWords (layoutTotalBits h) 1 w = base + totalSpaceWords h w := by
    dsimp only [tl, P, canonicalTreeLayout, canonicalMinimapEnv, DfsProbe.mkCanonicalDfsEnv,
      mkCanonicalScalars, totalSpaceWords]
    omega
  refine ⟨⟨rfl, hid_lt.le, Nat.zero_le _,
      show ((canonicalSchedule h).idBits j + 3) / 4 < w by omega,
      hpb_le, hlen_lt, rfl, hrs.work_lt, ?_⟩,
    hrs.disj_block.mono_right (Set.Ico_subset_Ico (Nat.le_add_right _ _) hblk.1),
    hrs.disj_block.mono_right (Set.Ico_subset_Ico
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) hblk.2.le),
    hrs.disj_block.mono (fun _ ha => Or.inl (Or.inl (Or.inl (Or.inl ha))))
      (Set.Ico_subset_Ico_right ((Nat.le_add_right _ _).trans hblk.1))⟩
  have hd := hrs.disj
  rw [show rs.valsReg = ∅ from ite_eq_right (Nat.lt_irrefl 0),
    show rs.tmpValsReg = ∅ from ite_eq_right (Nat.lt_irrefl 0)]
  dsimp only at hd
  simp only [List.pairwise_cons, List.mem_cons, List.mem_nil_iff, false_implies,
    implies_true, forall_eq_or_imp, Set.empty_disjoint, List.Pairwise.nil, and_true] at hd ⊢
  obtain ⟨⟨hkt, hkc⟩, htc⟩ := hd
  exact ⟨⟨hkt, (Set.empty_disjoint _).symm, (Set.empty_disjoint _).symm, hkc⟩,
    (Set.empty_disjoint _).symm, (Set.empty_disjoint _).symm, htc⟩

/-- Existence of a parameter-free (`¬ReadsWidth`) `Code .standard` emitter satisfying
`EmitNodeSeedSpec`, obtained by specializing `SeedSample.exists_sampleNodeSeed_code` to
`canonicalSchedule h` and `canonicalTreeLayout h w base`. -/
theorem canonical_sampleNodeSeed_step :
    ∃ nTmp C : ℕ,
      ∃ emit : ∀ {r : ℕ}, (frontier oneReg : Fin r) →
          (Fin (WordEncoding.width NodeSeedTrialInput) → Fin r) →
          (Fin (1 + nTmp + 1) → Fin r) → Code .standard r,
        EmitNodeSeedSpec nTmp C emit := by
  obtain ⟨nTmp, C, emit, hEmit⟩ := exists_sampleNodeSeed_code
  refine ⟨nTmp, C, emit, fun frontier oneReg src tmp htmp hdisj htf hsf hof hso hto => ?_⟩
  obtain ⟨hnw, hrun⟩ := hEmit frontier oneReg src tmp htmp hdisj htf hsf hof hso hto
  refine ⟨hnw, fun {U V n R p_min q_min p_max q_max w base j curNode lo lenR useAlt rsBases rp}
    h hU hV h1j hjd hcur hlo_len hlo_b hhi_b items hinj x hx_b hfr hclmul hrs => ?_⟩
  cases j with
  | zero => exact (Nat.not_succ_le_zero 0 h1j).elim
  | succ m =>
    intro P tl nodeBitOff stride itemsBitOff env d sPrim hrp hin_x hitems_x
    have hcr := canonicalSchedule_concentrationReady h
    have hb := canonicalStepBounds_mk (s := memoryState frontier x) (useAlt := useAlt)
      h hU hV hfr hclmul h1j hjd hcur hlo_len
    obtain ⟨hrs_val, hd_cl, hd_st, hd_sc⟩ :=
      radixSortValid_of_scratch (s := memoryState frontier x) hrs (hb.rdy.idBits_lt h1j hjd)
        hb.pb_le_w hb.len_lt_pb
    have hit_end : itemsBitOff + lenR * stride ≤ workBucketCntOffOf P :=
      ((Nat.add_assoc (workSubtreeItemsOffOf P) (lo * stride) (lenR * stride)).trans
        (congrArg (workSubtreeItemsOffOf P + ·) (Nat.add_mul lo lenR stride).symm)).le.trans
        hb.items_le_cnt
    have hseed_cnt := hb.seed_le_items.trans ((Nat.le_add_right _ _).trans hb.items_le_cnt)
    have hfb_st : descFieldBits P + descFieldBits P ≤ 6 * descFieldBits P + 1 := by omega
    obtain ⟨hE, μ, hex, hlaw, hsup⟩ := hrun
      (itemsBitOff := itemsBitOff) (itemStride := stride) (xRRelOff := descFieldBits P)
      (xRBits := descFieldBits P) (cntBitOff := workBucketCntOffOf P) (cntBits := ptrBitsOf P)
      (rs := canonicalRadixSortEnv P w (m + 1) lenR rsBases) (rp := rp)
      hcr hjd hb.disj_st_cl (hseed_cnt.trans hb.cnt_lt_tb.le) hb.fb_le_w
      (hb.id_le_fb.trans ((Nat.le_add_right _ _).trans hfb_st)) hfb_st
      (hit_end.trans_lt hb.cnt_lt_tb) (Or.inl (hb.seed_le_items.trans (Nat.le_add_right _ _)))
      rfl rfl (show P.idBits (m + 1) ≤ 4 * ((P.idBits (m + 1) + 3) / 4) by omega)
      hd_cl hd_st (hd_sc.mono_right hb.tri_sub) hrp (fun _ => hb.pb_le_w)
      (fun hlt => (hb.cnt_end hlt).trans hb.pref_lt_tb.le) (fun _ => Or.inl hseed_cnt)
      (fun _ => Or.inl hit_end) (fun _ => hb.len_lt_pb) hlo_b hhi_b items hinj x hx_b
      hrs_val hin_x hb.rdy hitems_x
    have hs_eq : (Finset.univ.image items : Finset ((canonicalSchedule h).PrimId (m + 1))) =
        sPrim := Finset.ext fun _ => Finset.mem_image.trans Finset.mem_image.symm
    have hcard : (Finset.univ.image items : Finset ((canonicalSchedule h).PrimId (m + 1))).card =
        lenR := (Finset.card_image_of_injective _ hinj).trans (Finset.card_fin lenR)
    have hlaw' := hlaw.trans (uniformOfFinset_goodNodeSeeds_eq_queryGoodOrArb hcr hjd
      ⟨hlo_b.trans_eq hcard.symm, hcard.le.trans hhi_b⟩ hE)
    refine ⟨μ, hex, hs_eq ▸ hlaw', fun y hy => ?_⟩
    obtain ⟨hyb, hyf, hyreg, hyrdy, hyg, hymem, hybits⟩ := hsup y hy
    refine ⟨hyb, hyf, hyreg, hyrdy.htab, hs_eq ▸ hyg, fun addr hlt hna => hymem addr hlt ?_,
      fun off width hoff hkw hs hc => hybits off width hoff hkw hs fun hlt =>
        (hc hlt).imp_right (hb.cnt_end hlt).trans⟩
    rintro (((ht | hr) | hs) | hrt)
    · exact hna (Or.inl (Or.inl (hb.tri_sub ht)))
    · exact hna (Or.inr hr)
    · exact hna (Or.inl (Or.inr hs))
    · dsimp only at hrt
      by_cases hlt' : m + 1 < (canonicalSchedule h).depth
      · rw [ite_eq_left hlt', hrp hlt'] at hrt
        exact hna (Or.inl (Or.inl (hb.rt_sub hlt' hrt)))
      · rw [ite_eq_right hlt'] at hrt
        exact hrt

/-! ## Section 5: Canonical Inner-Slice Routing and Leaf-Compression Steps -/

/-- Postcondition bundle for `canonical_routeNodeSlice_step` on a routed inner-node slice
`[lo, lo + lenR)` at level `j` (`1 ≤ j < depth`), node `curNode`, and seed region `useAlt`. -/
structure RouteNodeSlicePost {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base j curNode lo lenR useAlt : ℕ)
    (h1j : 1 ≤ j) (hlt : j < (canonicalSchedule h).depth)
    (keyAt : Fin lenR → Fin (canonicalSchedule h).paddedUniv)
    (s₀ s' : Memory.State) : Prop where
  /-- Memory frontier is unchanged. -/
  frontier_eq : s'.frontier = s₀.frontier
  /-- Post-state remains `w`-bit word well-formed. -/
  wf : Memory.WellFormed w s'
  /-- The shared Four-Russians `clmul` lookup table is preserved. -/
  clmul : ClmulTabRep (canonicalTreeLayout h w base).dfs.sc.clmulBase
    (clmulChunkBits (canonicalSchedule h).cap) w s'.mem
  /-- A permutation `π` sorts the slice in nondecreasing `nodeAt (j + 1)` order, placing every
  item in `curNode`'s child range with updated `(f0, f1, f2, f3)` and preserved `(f4, f5)`. -/
  routed :
    let P := canonicalSchedule h
    let buf := canonicalItemBuf h w base
    let g := extractAllSeeds P useAlt buf.streamBase P.cap w s₀.mem
    ∃ π : Equiv.Perm (Fin lenR),
      (∀ i₁ i₂ : Fin lenR, (π i₁).val ≤ (π i₂).val →
        (g.nodeAt (j + 1) hlt (keyAt i₁)).val ≤ (g.nodeAt (j + 1) hlt (keyAt i₂)).val) ∧
      ∀ i : Fin lenR,
        curNode * 2 ^ P.branchBits j ≤ (g.nodeAt (j + 1) hlt (keyAt i)).val ∧
        (g.nodeAt (j + 1) hlt (keyAt i)).val < (curNode + 1) * 2 ^ P.branchBits j ∧
        readItemTuple buf s'.mem (lo + (π i).val) =
          { readItemTuple buf s₀.mem (lo + i.val) with
            f0 := primXL (g.primCoordAt (j + 1) hlt (keyAt i)).2
            f1 := primXR (g.primCoordAt (j + 1) hlt (keyAt i)).2
            f2 := (g.quotAt j h1j hlt.le (keyAt i)).val
            f3 := (g.nodeAt (j + 1) hlt (keyAt i)).val }
  /-- Every bitstream slice (`off < layoutTotalBits h`) ordered-separated from the active item
  slice, `[workBucketCntOffOf, workRootPrefOffOf)`, and `[workRadixArrOffOf, workRadixTmpOffOf)` is
  unchanged. -/
  bit_frame :
    let P := canonicalSchedule h
    let buf := canonicalItemBuf h w base
    ∀ off width, off < layoutTotalBits h →
      (off + width ≤ itemSlotBitOff buf lo ∨ itemSlotBitOff buf (lo + lenR) ≤ off) →
      (off + width ≤ workBucketCntOffOf P ∨ workRootPrefOffOf P ≤ off) →
      (off + width ≤ workRadixArrOffOf P ∨ workRadixTmpOffOf P ≤ off) →
      readBitsAt buf.streamBase off width w s'.mem =
        readBitsAt buf.streamBase off width w s₀.mem

private theorem routed_of_bucketRank {P : TreeSchedule}
    {m curNode lo lenR useAlt w : ℕ} {buf : ItemBufEnv} {mem₀ mem' : ℕ → ℕ}
    (hlt : m + 1 < P.depth) (hcur : curNode < P.numNodes (m + 1))
    (keyAt : Fin lenR → Fin P.paddedUniv)
    (hnk : ∀ i : Fin lenR,
      (extractAllSeeds P useAlt buf.streamBase P.cap w mem₀).nodeAt (m + 1) hlt.le (keyAt i) =
        ⟨curNode, hcur⟩)
    (hf0_lt : ∀ i : Fin lenR, (readItemTuple buf mem₀ (lo + i.val)).f0 < 2 ^ P.idBits (m + 1))
    (hf1_lt : ∀ i : Fin lenR, (readItemTuple buf mem₀ (lo + i.val)).f1 < P.idCompRightUniv (m + 1))
    (hf_eq : ∀ i : Fin lenR,
      let g := extractAllSeeds P useAlt buf.streamBase P.cap w mem₀
      let t := readItemTuple buf mem₀ (lo + i.val)
      t.f0 = primXL (g.primCoordAt (m + 1) hlt.le (keyAt i)).2 ∧
      t.f1 = primXR (g.primCoordAt (m + 1) hlt.le (keyAt i)).2)
    (hq_eq : ∀ i : Fin lenR,
      let g := extractAllSeeds P useAlt buf.streamBase P.cap w mem₀
      let t := readItemTuple buf mem₀ (lo + i.val)
      (if m + 1 = 1 then t.f1
       else t.f2 * 2 ^ (if m + 1 = 1 then 0 else P.remBits m) + t.f1) =
        (g.quotAt (m + 1) (Nat.succ_pos m) hlt.le (keyAt i)).val) :
    let g := extractAllSeeds P useAlt buf.streamBase P.cap w mem₀
    let nodeBitOff := seedNodeBitOff P useAlt (m + 1) curNode
    let idB := FeistelPerm.idCompressorSeedBits (P.idBits (m + 1)) (P.idCompRightUniv (m + 1))
    let idS := extractIdSeed P (m + 1) buf.streamBase nodeBitOff P.cap w mem₀
    let rS := extractRouterSeed P (m + 1) buf.streamBase (nodeBitOff + idB) P.cap w mem₀
    let idFin (i : Fin lenR) := FeistelPerm.idCompressorHead (P.idBits (m + 1))
      (P.idCompRightUniv (m + 1)) idS
      (⟨(readItemTuple buf mem₀ (lo + i.val)).f0, hf0_lt i⟩,
       ⟨(readItemTuple buf mem₀ (lo + i.val)).f1, hf1_lt i⟩)
    let hiB (i : Fin lenR) := (idFin i).val / 2 ^ P.branchBits (m + 1)
    let bkt : Fin lenR → Fin (2 ^ P.branchBits (m + 1)) := fun i =>
      ⟨((idFin i).val % 2 ^ P.branchBits (m + 1)) ^^^
        (P.routerRound (m + 1) rS ⟨hiB i,
          lt_of_eq_of_lt (Nat.shiftRight_eq_div_pow _ _).symm
            (stepCoord_xR_lt (Nat.succ_pos m) hlt (idFin i))⟩).val,
        Nat.xor_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos _)) (Fin.isLt _)⟩
    (∀ i : Fin lenR,
      let t₀ := readItemTuple buf mem₀ (lo + i.val)
      readItemTuple buf mem' (lo + (bucketRankPerm bkt i).val) =
        { t₀ with
          f0 := hiB i % 2 ^ P.idBits (m + 2), f1 := hiB i / 2 ^ P.idBits (m + 2),
          f2 := if m + 1 = 1 then t₀.f1
                else t₀.f2 * 2 ^ (if m + 1 = 1 then 0 else P.remBits m) + t₀.f1,
          f3 := curNode * 2 ^ P.branchBits (m + 1) + (bkt i).val }) →
    ∃ π : Equiv.Perm (Fin lenR),
      (∀ i₁ i₂ : Fin lenR, (π i₁).val ≤ (π i₂).val →
        (g.nodeAt (m + 2) hlt (keyAt i₁)).val ≤ (g.nodeAt (m + 2) hlt (keyAt i₂)).val) ∧
      ∀ i : Fin lenR,
        curNode * 2 ^ P.branchBits (m + 1) ≤ (g.nodeAt (m + 2) hlt (keyAt i)).val ∧
        (g.nodeAt (m + 2) hlt (keyAt i)).val < (curNode + 1) * 2 ^ P.branchBits (m + 1) ∧
        readItemTuple buf mem' (lo + (π i).val) =
          { readItemTuple buf mem₀ (lo + i.val) with
            f0 := primXL (g.primCoordAt (m + 2) hlt (keyAt i)).2
            f1 := primXR (g.primCoordAt (m + 2) hlt (keyAt i)).2
            f2 := (g.quotAt (m + 1) (Nat.succ_pos m) hlt.le (keyAt i)).val
            f3 := (g.nodeAt (m + 2) hlt (keyAt i)).val } := by
  intro g nodeBitOff idB idS rS idFin hiB bkt htup
  have hid_s : P.idSeedOfNodeSeed (g.seed (m + 1) hlt.le ⟨curNode, hcur⟩) = idS :=
    idSeedOfNodeSeed_extractNodeSeed P
  have hrt_s : P.routerSeedOfNodeSeed hlt (g.seed (m + 1) hlt.le ⟨curNode, hcur⟩) = rS :=
    routerSeedOfNodeSeed_extractNodeSeed P (Nat.succ_ne_zero m) hlt
  have hcoord (i : Fin lenR) :
      (g.nodeAt (m + 2) hlt (keyAt i)).val = curNode * 2 ^ P.branchBits (m + 1) + (bkt i).val ∧
      primXL (g.primCoordAt (m + 2) hlt (keyAt i)).2 = hiB i % 2 ^ P.idBits (m + 2) ∧
      primXR (g.primCoordAt (m + 2) hlt (keyAt i)).2 = hiB i / 2 ^ P.idBits (m + 2) := by
    obtain ⟨hf0, hf1⟩ := hf_eq i
    have hrc := routeStep_coord_vals P g hlt ⟨curNode, hcur⟩ (keyAt i) (hnk i)
    have hpair : (g.primCoordAt (m + 1) hlt.le (keyAt i)).2 =
        (⟨(readItemTuple buf mem₀ (lo + i.val)).f0, hf0_lt i⟩,
         ⟨(readItemTuple buf mem₀ (lo + i.val)).f1, hf1_lt i⟩) :=
      Prod.ext (Fin.ext hf0.symm) (Fin.ext hf1.symm)
    dsimp only at hrc
    rcases hpc2 : g.primCoordAt (m + 2) hlt (keyAt i) with ⟨_, _, _⟩
    simp only [hid_s, hrt_s, hpair, hpc2] at hrc ⊢
    exact hrc
  refine ⟨bucketRankPerm bkt, fun i₁ i₂ hle => ?_, fun i => ?_⟩
  · rw [(hcoord i₁).1, (hcoord i₂).1]
    exact Nat.add_le_add_left (bucketRankPerm_bkt_mono bkt hle) _
  · obtain ⟨hn_i, hxl_i, hxr_i⟩ := hcoord i
    refine ⟨le_of_le_of_eq (Nat.le_add_right _ _) hn_i.symm, ?_, (htup i).trans ?_⟩
    · rw [hn_i, Nat.add_mul, Nat.one_mul]
      exact Nat.add_lt_add_left (bkt i).isLt _
    · have hqi := hq_eq i
      dsimp only at hqi
      rw [← hxl_i, ← hxr_i, hqi, ← hn_i]

/-- Canonical `RouteNodeSlicePre` and `Memory.FramedTriple` specification for
`routeNodeSliceGenProg` (`1 ≤ j < depth`) on `canonicalTreeLayout h w base`, expressing routed
`ItemTuple` fields directly via `primCoordAt (j + 1)`, `quotAt j`, and `nodeAt (j + 1)`. -/
theorem canonical_routeNodeSlice_step
    {U V n R p_min q_min p_max q_max w base j curNode lo lenR useAlt : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    {s₀ : Memory.State} (hwf₀ : Memory.WellFormed w s₀)
    (hfr : base + totalSpaceWords h w ≤ s₀.frontier)
    (hclmul : ClmulTabRep (canonicalTreeLayout h w base).dfs.sc.clmulBase
      (clmulChunkBits (canonicalSchedule h).cap) w s₀.mem)
    (h1j : 1 ≤ j) (hlt : j < (canonicalSchedule h).depth)
    (hcur : curNode < (canonicalSchedule h).numNodes j)
    (hlo_len : lo + lenR ≤ workMaxSubtreeItems (canonicalSchedule h))
    (keyAt : Fin lenR → Fin (canonicalSchedule h).paddedUniv)
    (hnk : ∀ i : Fin lenR,
      (extractAllSeeds (canonicalSchedule h) useAlt
        (canonicalTreeLayout h w base).mm.streamBase (canonicalSchedule h).cap w s₀.mem).nodeAt
        j hlt.le (keyAt i) = ⟨curNode, hcur⟩)
    (htup₀ :
      let P := canonicalSchedule h
      let buf := canonicalItemBuf h w base
      let g := extractAllSeeds P useAlt buf.streamBase P.cap w s₀.mem
      ∀ i : Fin lenR,
        let t := readItemTuple buf s₀.mem (lo + i.val)
        t.f0 = primXL (g.primCoordAt j hlt.le (keyAt i)).2 ∧
        t.f1 = primXR (g.primCoordAt j hlt.le (keyAt i)).2 ∧
        (∀ _ : 1 < j,
          t.f2 = (g.quotAt (j - 1) (by omega) ((Nat.sub_le j 1).trans hlt.le) (keyAt i)).val)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let nodeBitOff := seedNodeBitOff P useAlt j curNode
    let eOut : RouteNodeSliceEnv :=
      { route :=
          { buf := canonicalItemBuf h w base
            cnt := ⟨w, tl.mm.streamBase, workBucketCntOffOf P, ptrBitsOf P, 2 ^ P.branchBits j⟩
            lo := lo, len := lenR
            isLvlOne := if j = 1 then 1 else 0
            remPrev := if j = 1 then 0 else P.remBits (j - 1)
            baseChild := curNode * 2 ^ P.branchBits j
            branchBits := P.branchBits j, maskBranch := 2 ^ P.branchBits j - 1
            idBitsSucc := P.idBits (j + 1), maskIdSucc := 2 ^ P.idBits (j + 1) - 1
            tp := mkIdTriParams P j w tl.mm.streamBase nodeBitOff tl.dfs.sc.clmulBase base P.cap
            rp := mkRouterEvalParams P j w tl.mm.streamBase
              (nodeBitOff + FeistelPerm.idCompressorSeedBits (P.idBits j) (P.idCompRightUniv j))
              tl.dfs.sc.clmulBase base P.cap }
        tgtBitOff := workRadixArrOffOf P
        ptrBits := ptrBitsOf P }
    RouteNodeSlicePre w eOut s₀ ∧
    Memory.FramedTriple w s₀ (routeNodeSliceGenProg eOut)
      (10 * 2 ^ P.branchBits j +
        lenR * (idCompressorCostBound P j P.cap + routerRoundCostBound P j P.cap + 184))
      (subtreeStepModSet h w base) fun _ s' =>
        RouteNodeSlicePost h w base j curNode lo lenR useAlt h1j hlt keyAt s₀ s' := by
  cases j with
  | zero => exact (Nat.not_succ_le_zero 0 h1j).elim
  | succ m =>
    intro P tl nodeBitOff eOut
    let buf := canonicalItemBuf h w base
    let g := extractAllSeeds P useAlt buf.streamBase P.cap w s₀.mem
    have hb := canonicalStepBounds_mk (useAlt := useAlt) h hU hV hfr hclmul h1j hlt.le hcur hlo_len
    obtain ⟨hq_bd, -⟩ := canonical_quot_and_xR_bounds h hU h1j hlt.le
    have hseed_cnt := hb.seed_le_items.trans ((Nat.le_add_right _ _).trans hb.items_le_cnt)
    have htgt_end : workRadixArrOffOf P + lenR * ptrBitsOf P ≤ workRadixTmpOffOf P :=
      Nat.add_le_add_left
        (Nat.mul_le_mul ((Nat.le_add_left lenR lo).trans hlo_len) (Nat.le_add_left _ _)) _
    have htgt_cnt := (htgt_end.trans hb.tmp_le_items).trans
      ((Nat.le_add_right _ _).trans hb.items_le_cnt)
    have hbc_fb : curNode * 2 ^ P.branchBits (m + 1) + 2 ^ P.branchBits (m + 1) ≤
        2 ^ descFieldBits P :=
      (show curNode * 2 ^ P.branchBits (m + 1) + 2 ^ P.branchBits (m + 1) ≤
          (canonicalSchedule h).numNodes (m + 1) * 2 ^ P.branchBits (m + 1) by
        stride_omega).trans <|
        (P.numNodes_succ (m + 1)).symm.le.trans <|
          ((P.numNodes_le_cap hlt).trans_eq (canonicalSchedule_cap h)).trans <|
            ((Nat.le_mul_of_pos_left _ Nat.two_pos).trans h.two_mul_n_le_univ).trans
              (le_of_eq_of_le (canonicalSchedule_univ h).symm (Nat.le_pow_clog Nat.one_lt_two _))
    have hf_eq (i : Fin lenR) :=
      let ⟨hf0, hf1, _⟩ := htup₀ i
      And.intro hf0 hf1
    have hq_eq (i : Fin lenR) :=
      let ⟨_, hf1, hf2⟩ := htup₀ i
      quotAt_step_val g h1j hlt.le (keyAt i) hf1 hf2
    have hf0_lt (i : Fin lenR) : (readItemTuple buf s₀.mem (lo + i.val)).f0 <
        2 ^ P.idBits (m + 1) := lt_of_eq_of_lt (hf_eq i).1 (primXL_lt h1j _)
    have hf1_lt (i : Fin lenR) : (readItemTuple buf s₀.mem (lo + i.val)).f1 <
        P.idCompRightUniv (m + 1) := lt_of_eq_of_lt (hf_eq i).2 (primXR_lt h1j _)
    have hx_rep : ∀ i : Fin lenR,
        let t := readItemTuple buf s₀.mem (lo + i.val)
        t.f0 < 2 ^ P.idBits (m + 1) ∧ t.f1 < P.idCompRightUniv (m + 1) ∧
        (m + 1 = 1 ∨ t.f2 * 2 ^ eOut.route.remPrev + t.f1 < 2 ^ descFieldBits P) := fun i =>
      ⟨hf0_lt i, hf1_lt i, (em (m + 1 = 1)).imp_right fun hne =>
        lt_of_eq_of_lt ((ite_eq_right hne).symm.trans (hq_eq i)) (hq_bd _).1⟩
    obtain ⟨hr_pre, hr_ft⟩ := routeNodeSlice_spec (P := P) (e := eOut) (nodeBitOff := nodeBitOff)
      hwf₀ hb.buf_valid ⟨rfl, hb.pb_pos, hb.pb_le_w, hb.rdy.hfit_tb,
        (hb.cnt_end hlt).trans hb.pref_lt_tb.le, hb.rdy.hfr_st⟩
      rfl hb.rdy hb.disj_st_cl h1j hlt hlo_len hb.len_lt_pb hb.pb_pos hb.pb_le_w hb.len_lt_pb.le
      (htgt_cnt.trans hb.cnt_lt_tb.le) rfl rfl rfl rfl rfl rfl (hseed_cnt.trans hb.cnt_lt_tb.le)
      (Or.inl (hb.seed_le_items.trans (Nat.le_add_right _ _))) (Or.inl hseed_cnt)
      (Or.inl hb.items_le_cnt)
      (Or.inr ((htgt_end.trans hb.tmp_le_items).trans (Nat.le_add_right _ _)))
      (Or.inl htgt_cnt) rfl rfl hbc_fb
      (canonical_idBits_le_descFieldBits h (Nat.succ_pos _) hlt).2
      (canonical_remBits_le_descFieldBits h h1j hlt) hx_rep
    exact ⟨hr_pre, (hr_ft.frame_mono
      (Set.union_subset_union_left _ (Set.union_subset hb.tri_sub (hb.rt_sub hlt)))).mono le_rfl
      fun _ _ ⟨hr_fr, hr_wf, hr_rdy, hr_tup, hr_disj⟩ =>
        ⟨hr_fr, hr_wf, hr_rdy.htab,
          routed_of_bucketRank (buf := buf) hlt hcur keyAt hnk hf0_lt hf1_lt hf_eq hq_eq hr_tup,
          fun off width hoff hsi hsc hst => hr_disj off width hoff hsi
            (hsc.imp_right (hb.cnt_end hlt).trans) (hst.imp_right htgt_end.trans)⟩⟩

private theorem idCompressorHead_extract_eq {P : TreeSchedule} {j : ℕ}
    (h1 : 1 ≤ j) (hj : j ≤ P.depth) {useAlt streamBase n_clmul w : ℕ} {mem : ℕ → ℕ}
    {cur : Fin (P.numNodes j)} {x : Fin P.paddedUniv}
    (hnx : (extractAllSeeds P useAlt streamBase n_clmul w mem).nodeAt j hj x = cur)
    (xL : Fin (2 ^ P.idBits j)) (xR : Fin (P.idCompRightUniv j))
    (hxL : xL.val =
      primXL ((extractAllSeeds P useAlt streamBase n_clmul w mem).primCoordAt j hj x).2)
    (hxR : xR.val =
      primXR ((extractAllSeeds P useAlt streamBase n_clmul w mem).primCoordAt j hj x).2) :
    FeistelPerm.idCompressorHead (P.idBits j) (P.idCompRightUniv j)
        (extractIdSeed P j streamBase (seedNodeBitOff P useAlt j cur.val) n_clmul w mem)
        (xL, xR) =
      (extractAllSeeds P useAlt streamBase n_clmul w mem).idAt j h1 hj x := by
  cases j with
  | zero => exact (Nat.not_succ_le_zero 0 h1).elim
  | succ k =>
    let g := extractAllSeeds P useAlt streamBase n_clmul w mem
    have hpair : (xL, xR) = (g.primCoordAt (k + 1) hj x).2 :=
      Prod.ext (Fin.ext hxL) (Fin.ext hxR)
    change _ = g.idAt (k + 1) h1 hj x
    rw [← idSeedOfNodeSeed_extractNodeSeed P, hpair, g.idAt_succ_eq_idCompressorHead hj x, hnx]
    rfl

/-- Postcondition bundle for `canonical_compressLeaf_step` on a leaf-node slice `[lo, lo + lenR)`
at `P.depth` and seed region `useAlt`. -/
structure CompressLeafPost {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base lo lenR useAlt : ℕ)
    (keyAt : Fin lenR → Fin (canonicalSchedule h).paddedUniv)
    (s₀ s' : Memory.State) : Prop where
  /-- Memory frontier is unchanged. -/
  frontier_eq : s'.frontier = s₀.frontier
  /-- Post-state remains `w`-bit word well-formed. -/
  wf : Memory.WellFormed w s'
  /-- The shared Four-Russians `clmul` lookup table is preserved. -/
  clmul : ClmulTabRep (canonicalTreeLayout h w base).dfs.sc.clmulBase
    (clmulChunkBits (canonicalSchedule h).cap) w s'.mem
  /-- Every item in `[lo, lo + lenR)` has `f0` overwritten with `idAt P.depth` and `f2` with
  `quotAt P.depth`, leaving `f1`, `f3`, `f4`, and `f5` unchanged. -/
  compressed :
    let P := canonicalSchedule h
    let buf := canonicalItemBuf h w base
    let g := extractAllSeeds P useAlt buf.streamBase P.cap w s₀.mem
    ∀ i : Fin lenR,
      readItemTuple buf s'.mem (lo + i.val) =
        { readItemTuple buf s₀.mem (lo + i.val) with
          f0 := (g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl (keyAt i)).val
          f2 := (g.quotAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl (keyAt i)).val }
  /-- Every bitstream slice (`off < layoutTotalBits h`) ordered-separated from the active item
  slice is unchanged. -/
  bit_frame :
    let buf := canonicalItemBuf h w base
    ∀ off width, off < layoutTotalBits h →
      (off + width ≤ itemSlotBitOff buf lo ∨ itemSlotBitOff buf (lo + lenR) ≤ off) →
      readBitsAt buf.streamBase off width w s'.mem =
        readBitsAt buf.streamBase off width w s₀.mem

/-- Canonical `CompressLeafLoopPre` and `Memory.FramedTriple` specification for
`compressLeafLoopProg` at leaf level `P.depth` on `canonicalTreeLayout h w base`, expressing
updated `ItemTuple` fields directly via `idAt P.depth` and `quotAt P.depth` while preserving
`f1`, `f3`, `f4`, and `f5`. -/
theorem canonical_compressLeaf_step
    {U V n R p_min q_min p_max q_max w base curNode lo lenR useAlt : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    {s₀ : Memory.State} (hwf₀ : Memory.WellFormed w s₀)
    (hfr : base + totalSpaceWords h w ≤ s₀.frontier)
    (hclmul : ClmulTabRep (canonicalTreeLayout h w base).dfs.sc.clmulBase
      (clmulChunkBits (canonicalSchedule h).cap) w s₀.mem)
    (hcur : curNode < (canonicalSchedule h).numNodes (canonicalSchedule h).depth)
    (hlo_len : lo + lenR ≤ workMaxSubtreeItems (canonicalSchedule h))
    (keyAt : Fin lenR → Fin (canonicalSchedule h).paddedUniv)
    (hnk : ∀ i : Fin lenR,
      (extractAllSeeds (canonicalSchedule h) useAlt
        (canonicalTreeLayout h w base).mm.streamBase (canonicalSchedule h).cap w s₀.mem).nodeAt
        (canonicalSchedule h).depth le_rfl (keyAt i) = ⟨curNode, hcur⟩)
    (htup₀ :
      let P := canonicalSchedule h
      let buf := canonicalItemBuf h w base
      let g := extractAllSeeds P useAlt buf.streamBase P.cap w s₀.mem
      ∀ i : Fin lenR,
        let t := readItemTuple buf s₀.mem (lo + i.val)
        t.f0 = primXL (g.primCoordAt P.depth le_rfl (keyAt i)).2 ∧
        t.f1 = primXR (g.primCoordAt P.depth le_rfl (keyAt i)).2 ∧
        t.f2 = (g.quotAt (P.depth - 1) (Nat.le_sub_one_of_lt P.two_le_depth)
          (Nat.sub_le _ _) (keyAt i)).val) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let eOut : CompressLeafEnv :=
      { buf := canonicalItemBuf h w base
        lo := lo, len := lenR, remPrev := P.remBits (P.depth - 1)
        tp := mkIdTriParams P P.depth w tl.mm.streamBase
          (seedNodeBitOff P useAlt P.depth curNode) tl.dfs.sc.clmulBase base P.cap }
    CompressLeafLoopPre w ((eOut, 0), lenR) s₀ ∧
    Memory.FramedTriple w s₀ (compressLeafLoopProg ((eOut, 0), lenR))
      (lenR * (idCompressorCostBound P P.depth P.cap + 14))
      (subtreeStepModSet h w base) fun _ s' =>
        CompressLeafPost h w base lo lenR useAlt keyAt s₀ s' := by
  intro P tl eOut
  let buf := canonicalItemBuf h w base
  let g := extractAllSeeds P useAlt buf.streamBase P.cap w s₀.mem
  have h2d := P.two_le_depth
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt h2d
  have hb := canonicalStepBounds_mk (useAlt := useAlt) h hU hV hfr hclmul h1d le_rfl hcur hlo_len
  obtain ⟨hq_bd, -⟩ := canonical_quot_and_xR_bounds h hU h1d le_rfl
  have hid_seed_le : FeistelPerm.idCompressorSeedBits (P.idBits P.depth)
      (P.idCompRightUniv P.depth) ≤ P.nodeHashSeedBits P.depth := by
    dsimp only [TreeSchedule.nodeHashSeedBits]
    rw [ite_eq_right (by omega : P.depth ≠ 0)]
    exact Nat.le_add_left _ _
  have hseed_it := (Nat.add_le_add_left hid_seed_le _).trans hb.seed_le_items
  have hq_eq (i : Fin lenR) :
      (readItemTuple buf s₀.mem (lo + i.val)).f2 * 2 ^ P.remBits (P.depth - 1) +
        (readItemTuple buf s₀.mem (lo + i.val)).f1 =
        (g.quotAt P.depth h1d le_rfl (keyAt i)).val := by
    obtain ⟨-, hf1, hf2⟩ := htup₀ i
    simpa only [ite_eq_right (by omega : P.depth ≠ 1)] using
      quotAt_step_val g h1d le_rfl (keyAt i) hf1 (fun _ => hf2)
  have hx_rep : ∀ i : Fin lenR,
      let t := readItemTuple buf s₀.mem (lo + i.val)
      t.f0 < 2 ^ P.idBits P.depth ∧ t.f1 < P.idCompRightUniv P.depth ∧
      t.f2 * 2 ^ P.remBits (P.depth - 1) + t.f1 < 2 ^ descFieldBits P := fun i => by
    obtain ⟨hf0, hf1, -⟩ := htup₀ i
    exact ⟨lt_of_eq_of_lt hf0 (primXL_lt h1d _), lt_of_eq_of_lt hf1 (primXR_lt h1d _),
      lt_of_eq_of_lt (hq_eq i) (hq_bd _).1⟩
  obtain ⟨hc_pre, hc_ft⟩ := compressLeafLoop_spec (P := P) (e := eOut)
    (nodeBitOff := seedNodeBitOff P useAlt P.depth curNode)
    hwf₀ hb.buf_valid hb.rdy hb.disj_st_cl hlo_len
    (hb.rdy.remBits_lt (Nat.le_sub_one_of_lt h2d) (Nat.sub_lt h1d Nat.one_pos))
    (hseed_it.trans (((Nat.le_add_right _ _).trans hb.items_le_cnt).trans hb.cnt_lt_tb.le))
    (Or.inl (hseed_it.trans (Nat.le_add_right _ _))) rfl hb.id_le_fb hx_rep
  refine ⟨hc_pre, (hc_ft.frame_mono (Set.union_subset_union_left _ hb.tri_sub)).mono le_rfl
    fun _ _ ⟨hc_fr, hc_wf, hc_rdy, hc_tup, hc_disj⟩ =>
      ⟨hc_fr, hc_wf, hc_rdy.htab, fun i => (hc_tup i).trans ?_, hc_disj⟩⟩
  obtain ⟨hf0, hf1, -⟩ := htup₀ i
  obtain ⟨hf0_lt, hf1_lt, -⟩ := hx_rep i
  have hid := idCompressorHead_extract_eq (streamBase := (canonicalItemBuf h w base).streamBase)
    h1d le_rfl (hnk i) ⟨_, hf0_lt⟩ ⟨_, hf1_lt⟩ hf0 hf1
  have hqi := hq_eq i
  dsimp only [eOut, buf] at hid hqi ⊢
  rw [hid, hqi]

/-! ## Section 6: Non-Vacuity Witness

Unconditionally constructs a `ValidRegime` instance at `w = 2 * thresholdLogN 1 1 + 3` and
witnesses: (a) `RadixScratchValid` at `lenR = P.nLow 1` below a `w`-bit-bounded frontier `fr`,
(b) `canonical_routeNodeSlice_step` and `canonical_compressLeaf_step` on `lenR = 1` slices in a
`Memory.State` initialized via `initClmulTabGenProg` and `writeItemTupleGenProg` (using
`extractAllSeeds_congr_nonseed`), and (c) existence of an `EmitNodeSeedSpec` emitter (without
populating a full `P.nLow 1`-item buffer to invoke its sampling body). -/

private theorem witness_regime :
    let L := thresholdLogN 1 1
    ValidRegime (2 ^ (2 * L)) 2 (2 ^ L) (2 ^ L) 1 1 1 1 := by
  intro L
  have h2L : 2 ≤ 2 ^ L := (by decide : 2 ≤ 2 ^ 4).trans
    (Nat.pow_le_pow_right Nat.two_pos (ValidRegime.four_le_thresholdLogN 1 1))
  have hU_eq : (2 ^ L) ^ (1 + 1) = (2 ^ (2 * L)) ^ 1 :=
    (Nat.pow_mul 2 L 2).symm.trans ((congrArg (2 ^ ·) (Nat.mul_comm L 2)).trans (pow_one _).symm)
  exact ⟨le_rfl, le_rfl, le_rfl, by decide, le_rfl, hU_eq.le, hU_eq.symm.le, Nat.two_pow_pos L,
    le_rfl, Nat.le_mul_of_pos_right _ (Nat.log_pos Nat.one_lt_two h2L)⟩

private example :
    let L := thresholdLogN 1 1
    let w := 2 * L + 3
    let h := witness_regime
    let P := canonicalSchedule h
    (∃ (fr : ℕ) (rb : RadixScratchBases),
      Fits w fr ∧ RadixScratchValid h w 0 1 (P.nLow 1) fr rb) ∧
    ∃ (nTmp C : ℕ) (emit : ∀ {r : ℕ}, (frontier oneReg : Fin r) →
        (Fin (WordEncoding.width NodeSeedTrialInput) → Fin r) →
        (Fin (1 + nTmp + 1) → Fin r) → Code .standard r),
      EmitNodeSeedSpec nTmp C emit := by
  intro L w h P
  have hL4 : 4 ≤ L := ValidRegime.four_le_thresholdLogN 1 1
  have hU : 2 ^ (2 * L) ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos (Nat.le_add_right _ _)
  have hV : 2 ≤ 2 ^ w :=
    (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right Nat.two_pos (show 1 ≤ 2 * L + 3 by omega))
  obtain ⟨-, -, hsp_8⟩ := fits_layoutTotalBits_and_space h hU hV
  have h8_0 : 8 * 2 ^ L * (2 * L) < 2 ^ (2 * L) :=
    validRegime_eight_mul_n_mul_w_lt_two_pow (w := 2 * L) h le_rfl
  have hw2 : 8 * 2 ^ L * w ≤ 2 * (8 * 2 ^ L * (2 * L)) :=
    (Nat.mul_le_mul_left _ (show 2 * L + 3 ≤ 2 * (2 * L) by omega)).trans_eq
      (Nat.mul_left_comm _ _ _)
  have hnl_wm : P.nLow 1 ≤ workMaxSubtreeItems P :=
    (P.nLow_le_nHigh 1).trans (nHigh_le_workMax P le_rfl (Nat.one_le_of_lt P.two_le_depth))
  obtain ⟨-, -, hpref_f⟩ := workRadixArr_le_forest P
  have hpref_tb := hpref_f.trans (forestBitOff_lt_layoutTotalBits h).le
  dsimp only [workRootPrefOffOf, workBucketCntOffOf, workSubtreeItemsOffOf,
    workRadixCntOffOf, workRadixTmpOffOf, maxRadBitsOf] at hpref_tb
  let sp := totalSpaceWords h w
  let kw := packedWords (P.nLow 1) (P.idBits 1) w
  let cw := packedWords (2 ^ ((P.idBits 1 + 3) / 4)) (ptrBitsOf P) w
  have hpw_sp (N k : ℕ) (hle : N * k ≤ layoutTotalBits h) : packedWords N k w ≤ sp :=
    (Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 2 :
      packedWords N k w ≤ packedWords (layoutTotalBits h) 1 w).trans (Nat.le_add_left _ _)
  have hkw : kw ≤ sp := hpw_sp _ _
    ((Nat.mul_le_mul hnl_wm (Nat.le_add_right (P.idBits 1) (ptrBitsOf P))).trans (by omega))
  have hcw : cw ≤ sp := hpw_sp _ _ (by omega)
  have hwork : ∀ a ∈ (canonicalRadixSortEnv P w 1 (P.nLow 1) ⟨sp, sp + kw, sp + kw + kw⟩).workReg,
      sp ≤ a ∧ a < sp + kw + kw + cw := fun a ha => by
    simp only [RadixSortEnv.workReg, RadixSortEnv.keysReg, RadixSortEnv.tmpKeysReg,
      RadixSortEnv.valsReg, RadixSortEnv.tmpValsReg, RadixSortEnv.cntReg, RadixSortEnv.reg,
      canonicalRadixSortEnv, Nat.lt_irrefl, ite_false, Set.union_empty, Set.mem_union,
      Set.mem_Ico] at ha
    dsimp only [kw, cw] at ha ⊢
    omega
  refine ⟨⟨sp + kw + kw + cw, ⟨sp, sp + kw, sp + kw + kw⟩, ?_,
      ⟨fun a ha => (hwork a ha).2, ?_,
        Set.disjoint_left.mpr fun a ha1 ha2 =>
          Nat.not_lt_of_ge (hwork a ha1).1 (ha2.2.trans_eq (Nat.zero_add sp))⟩⟩,
    canonical_sampleNodeSeed_step⟩
  · dsimp only [Fits, sp] at hkw hcw ⊢
    rw [show 2 ^ w = 2 ^ (2 * L) * 8 from Nat.pow_add 2 (2 * L) 3]
    dsimp only [L] at h8_0 hw2 ⊢
    omega
  · simp only [RadixSortEnv.keysReg, RadixSortEnv.tmpKeysReg, RadixSortEnv.cntReg,
      RadixSortEnv.reg, canonicalRadixSortEnv, List.pairwise_cons, List.mem_cons,
      List.mem_nil_iff, false_implies, implies_true, forall_eq_or_imp, List.Pairwise.nil,
      and_true, Set.Ico_disjoint_Ico]
    dsimp only [kw, P]
    omega

private theorem witness_single_item {j : ℕ} (h1j : 1 ≤ j)
    (hjd : j ≤ (canonicalSchedule witness_regime).depth) :
    let L := thresholdLogN 1 1
    let w := 2 * L + 3
    let h := witness_regime
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w 0
    let buf := canonicalItemBuf h w 0
    ∃ (s : Memory.State) (x₀ : Fin P.paddedUniv),
      let g := extractAllSeeds P 0 buf.streamBase P.cap w s.mem
      let t := readItemTuple buf s.mem 0
      2 ^ (2 * L) ≤ 2 ^ w ∧ 2 ≤ 2 ^ w ∧ 0 + 1 ≤ workMaxSubtreeItems P ∧
      Memory.WellFormed w s ∧ 0 + totalSpaceWords h w ≤ s.frontier ∧
      ClmulTabRep tl.dfs.sc.clmulBase (clmulChunkBits P.cap) w s.mem ∧
      t.f0 = primXL (g.primCoordAt j hjd x₀).2 ∧
      t.f1 = primXR (g.primCoordAt j hjd x₀).2 ∧
      ∀ _ : 1 < j,
        t.f2 = (g.quotAt (j - 1) (by omega) ((Nat.sub_le j 1).trans hjd) x₀).val := by
  intro L w h P tl buf
  have hU : 2 ^ (2 * L) ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos (Nat.le_add_right _ _)
  have hV : 2 ≤ 2 ^ w :=
    (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right Nat.two_pos (show 1 ≤ 2 * L + 3 by omega))
  obtain ⟨-, -, hsp_8⟩ := fits_layoutTotalBits_and_space h hU hV
  have hsp_lt := hsp_8.trans (validRegime_eight_mul_n_mul_w_lt_two_pow h hU)
  let sp := totalSpaceWords h w
  have hinit := initClmulTabGenProg_framedTriple (w := w) (clmulBase := tl.dfs.sc.clmulBase)
    (b_tri := clmulChunkBits P.cap) (s₀ := ⟨fun _ => 0, sp⟩) ⟨hsp_lt, fun _ => Nat.two_pow_pos w⟩
    (by
      dsimp only [tl, sp, P, canonicalTreeLayout, DfsProbe.mkCanonicalDfsEnv, mkCanonicalScalars,
        totalSpaceWords, clmulWords]
      omega)
  obtain ⟨hs1_fr, hs1_wf, hs1_cl⟩ := hinit.post
  dsimp only at hs1_fr
  set s₁ := (Memory.spec w).clientState ⟨fun _ => 0, sp⟩
    (initClmulTabGenProg (clmulChunkBits P.cap, clmulLayout tl.dfs.sc.clmulBase
      (clmulChunkBits P.cap) w))
  have h1_wm : 0 + 1 ≤ workMaxSubtreeItems P :=
    (Nat.zero_add 1).le.trans ((P.nLow_pos hjd).trans
      ((P.nLow_le_nHigh j).trans (nHigh_le_workMax P h1j hjd)))
  have hb := canonicalStepBounds_mk (base := 0) (j := j) (curNode := 0) (lo := 0) (lenR := 1)
    (useAlt := 0) h hU hV ((Nat.zero_add sp).le.trans hs1_fr.ge) hs1_cl h1j hjd
    (P.numNodes_pos j) h1_wm
  let g := extractAllSeeds P 0 buf.streamBase P.cap w s₁.mem
  let x₀ : Fin P.paddedUniv := ⟨0, lt_of_lt_of_le
    (Nat.add_pos_right _ ((Nat.two_pow_pos L).trans_eq (canonicalSchedule_cap h).symm))
    P.univ_le_padded⟩
  let q : ℕ := if hgt : 1 < j then
    (g.quotAt (j - 1) (by omega) ((Nat.sub_le j 1).trans hjd) x₀).val else 0
  have hq_lt : q < 2 ^ descFieldBits P := by
    dsimp only [q]
    split_ifs with hgt
    · exact ((canonical_quot_and_xR_bounds h hU (by omega) ((Nat.sub_le j 1).trans hjd)).1 _).1
    · exact Nat.two_pow_pos _
  let t : ItemTuple := ⟨primXL (g.primCoordAt j hjd x₀).2, primXR (g.primCoordAt j hjd x₀).2,
    q, 0, 0, 0⟩
  have ht : t.ltPow (descFieldBits P) :=
    ⟨(primXL_lt h1j _).trans_le (Nat.pow_le_pow_right Nat.two_pos hb.id_le_fb),
      ((canonical_quot_and_xR_bounds h hU h1j hjd).2 ⟨_, primXR_lt h1j _⟩).1,
      hq_lt, Nat.two_pow_pos _, Nat.two_pow_pos _, Nat.two_pow_pos _⟩
  have hw := writeItemTupleGenProg_framedTriple (w := w) (e := buf) (idx := 0) rfl hb.fb_le_w rfl
    (hb.items_le_cnt.trans hb.cnt_lt_tb.le) hs1_wf hb.rdy.hfr_st ht
  obtain ⟨-, hfr2, hwf2, hrd, hbits⟩ := hw.post
  obtain ⟨-, -, halt_w, hw_arr⟩ := seedRegion_le_waitRegion P
  obtain ⟨harr_tmp, -, -⟩ := workRadixArr_le_forest P
  have hg_eq : extractAllSeeds P 0 buf.streamBase P.cap w
      ((Memory.spec w).clientState s₁ (writeItemTupleGenProg ((buf, 0), t))).mem = g :=
    extractAllSeeds_congr_nonseed h hU fun pos _ hhi => hbits pos 1 (Or.inl <| by
      rw [ite_eq_left rfl] at hhi
      have hti := hb.tmp_le_items
      dsimp only [itemSlotBitOff, buf, canonicalItemBuf, P] at hhi halt_w hw_arr harr_tmp ⊢
      omega)
  refine ⟨_, x₀, hU, hV, h1_wm, hwf2, (Nat.zero_add sp).le.trans (hfr2.trans hs1_fr).ge,
    hs1_cl.congr (show 0 < 2 * L + 3 by omega) fun a ha1 ha2 =>
      hw.modifies.mem_eq_of_disjoint hb.disj_st_cl (ha2.trans_le hb.rdy.hfr_cl) ⟨ha1, ha2⟩, ?_⟩
  rw [hrd, hg_eq]
  exact ⟨rfl, rfl, fun hgt => dite_eq_left hgt⟩

private example :
    let w := 2 * thresholdLogN 1 1 + 3
    let h := witness_regime
    let P := canonicalSchedule h
    (∃ (s s' : Memory.State) (cur : ℕ) (k : Fin 1 → Fin P.paddedUniv),
      RouteNodeSlicePost h w 0 1 cur 0 1 0 le_rfl P.two_le_depth k s s') ∧
    (∃ (s s' : Memory.State) (k : Fin 1 → Fin P.paddedUniv),
      CompressLeafPost h w 0 0 1 0 k s s') := by
  intro w h P
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  obtain ⟨sR, xR, hU, hV, h1_wm, hwfR, hfrR, hclR, hf0R, hf1R, hf2R⟩ :=
    witness_single_item (j := 1) le_rfl h1d
  obtain ⟨sC, xC, -, -, -, hwfC, hfrC, hclC, hf0C, hf1C, hf2C⟩ :=
    witness_single_item (j := P.depth) h1d le_rfl
  let gR := extractAllSeeds P 0 (canonicalTreeLayout h w 0).mm.streamBase P.cap w sR.mem
  let gC := extractAllSeeds P 0 (canonicalTreeLayout h w 0).mm.streamBase P.cap w sC.mem
  exact ⟨⟨sR, _, (gR.nodeAt 1 h1d xR).val, fun _ => xR,
    (canonical_routeNodeSlice_step (lo := 0) (lenR := 1) (useAlt := 0) h hU hV hwfR hfrR hclR
      le_rfl P.two_le_depth (gR.nodeAt 1 h1d xR).isLt h1_wm (fun _ => xR) (fun _ => rfl)
      (fun i => by
        rw [Fin.eq_zero i]
        exact ⟨hf0R, hf1R, hf2R⟩)).2.post⟩,
    ⟨sC, _, fun _ => xC,
    (canonical_compressLeaf_step (lo := 0) (lenR := 1) (useAlt := 0) h hU hV hwfC hfrC hclC
      (gC.nodeAt P.depth le_rfl xC).isLt h1_wm (fun _ => xC) (fun _ => rfl)
      (fun i => by
        rw [Fin.eq_zero i]
        exact ⟨hf0C, hf1C, hf2C P.two_le_depth⟩)).2.post⟩⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample

end
