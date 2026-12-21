/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.RadixSortProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleBase
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.Wire
import CslibFrontier.Tactic.ValidProg.Cost

/-!
# Deterministic `IsGoodNodeSeed` Checker (`1 ≤ ℓ ≤ depth`) for Node-Seed Sampling

Implements and verifies the deterministic node-seed checker `checkNodeSeedGenProg` for levels
`1 ≤ ℓ ≤ depth` in the SODA 2024 subconstant-redundancy dictionary ([LiLiangYuZhou2024],
Section 5.5, Algorithm 4, `arXiv:2310.20536v1`):

1. Compresses all `len` staged `(xL, xR)` primitive IDs via `idCompressorGenProg` into word-aligned
   bit-packed `RadixSortEnv.keysBase`.
2. Runs 4-pass word-aligned bit-packed LSD radix sort (`radixSortEvenProg e.rs 2`) and adjacent
   duplicate detection (`hasAdjDupProg`) to certify injectivity of `idCompressorHead`.
3. When `1 ≤ ℓ < depth` (`isInner = 1`), zeros the bitstream bucket counters (`zeroBucketLoopProg`),
   evaluates `routerRoundGenProg` across the sorted compressed IDs to accumulate child bucket loads,
   and checks all `2 ^ branchBits` buckets lie within `[nLowNext, nHighNext]`
   (`checkBucketRangeLoopProg`).

## Main definitions

* `NodeSeedCheckEnv`, `encNodeSeedCheckEnv`: 57-word register parameter record and `WordEncoding`.
* `NodeSeedCheckValid`: layout, readiness, word-aligned radix-sort, and bucket-counter bundle.
* `checkNodeSeedCost`: worst-case deterministic `memoryCost` bound for `checkNodeSeedGenProg`.
* `checkNodeSeedGenProg`, `CheckNodeSeedPre`: deterministic `IsGoodNodeSeed` checker program and
  safety domain.

## Main results

* `realizes_checkNodeSeed`: parameter-free `Realizes .exact` (`work = 0`) certificate for
  `checkNodeSeedGenProg`.
* `checkNodeSeed_spec`: full functional, frame, safety, and `memoryCost` specification of
  `checkNodeSeedGenProg`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleCheck

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.SubconstantRedundancy Cslib.DataStructure.Dictionary.WordRAM
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleBase
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.TrinomialEvalProg
open Cslib.Tactic Cslib.Probability Finset

/-! ## Section 1: Parameters, Validity, and Programs -/

/-- Runtime parameter record for `checkNodeSeedGenProg` (`1 ≤ ℓ ≤ depth`). The caller stages
`len` pairwise-distinct primitive IDs `(xL, xR) : P.PrimId ℓ` inside `[itemsBitOff, itemsBitOff
+ len * itemStride)`, with `xL` of width `xLBits = P.idBits ℓ` at offset `0` and `xR` of width
`xRBits ≤ w` at offset `xRRelOff` inside each `itemStride`-bit record. -/
structure NodeSeedCheckEnv where
  /-- Trinomial ID-compressor evaluator parameters (`seedBitOff = nodeBitOff`). -/
  tp : TrinomialEvalParams
  /-- 4-pass word-aligned LSD radix-sort environment (`keyBits = P.idBits ℓ`, `len = #S`). -/
  rs : RadixSortEnv
  /-- Child-router evaluator parameters (`seedBitOff = nodeBitOff + idB`, used if `isInner = 1`). -/
  rp : RouterEvalParams
  /-- Packed `2 ^ branchBits`-bucket load counter environment (used if `isInner = 1`). -/
  cnt : BucketCntEnv
  /-- Machine word width `w`. -/
  w : ℕ
  /-- Base word address of the unified bitstream. -/
  streamBase : ℕ
  /-- `1` for inner levels `1 ≤ ℓ < depth`, `0` for leaf level `ℓ = depth`. -/
  isInner : ℕ
  /-- Starting bit offset of the staged `(xL, xR)` item array in `streamBase`. -/
  itemsBitOff : ℕ
  /-- Bit stride between adjacent staged items (`xRRelOff ≤ itemStride`). -/
  itemStride : ℕ
  /-- Relative bit offset of `xR` inside a staged item. -/
  xRRelOff : ℕ
  /-- Bit width of `xL` (`P.idBits ℓ`). -/
  xLBits : ℕ
  /-- Bit width of `xR` (`≤ w`). -/
  xRBits : ℕ
  /-- Child-router branch width `P.branchBits ℓ`. -/
  branchBits : ℕ
  /-- Low-bit mask `2 ^ P.branchBits ℓ - 1`. -/
  maskBranch : ℕ
  /-- Lower child-load bound `P.nLow (ℓ + 1)`. -/
  nLowNext : ℕ
  /-- Upper child-load bound `P.nHigh (ℓ + 1)`. -/
  nHighNext : ℕ
  deriving DecidableEq

/-- Faithful `57`-word register encoding of `NodeSeedCheckEnv`. -/
word_enc_structure encNodeSeedCheckEnv : NodeSeedCheckEnv where
  tp : encTrinomialEvalParams, rs : encRadixSortEnv, rp : encRouterEvalParams,
  cnt : encBucketCntEnv, w : wordWords, streamBase : wordWords, isInner : wordWords,
  itemsBitOff : wordWords, itemStride : wordWords, xRRelOff : wordWords, xLBits : wordWords,
  xRBits : wordWords, branchBits : wordWords, maskBranch : wordWords, nLowNext : wordWords,
  nHighNext : wordWords

instance : WordEncoding NodeSeedCheckEnv := ⟨57, encNodeSeedCheckEnv⟩

/-- Validity, layout, readiness, and footprint-disjointness bundle for `checkNodeSeedGenProg` at
level `1 ≤ ℓ ≤ P.depth`. -/
structure NodeSeedCheckValid (P : TreeSchedule)
    (ℓ w totalBits nodeBitOff clmulBase scratchBase n_clmul : ℕ)
    (e : NodeSeedCheckEnv) (s : Memory.State) : Prop where
  /-- Machine word width matches `w`. -/
  hw_eq : e.w = w
  /-- Non-root level bound `1 ≤ ℓ`. -/
  h1ℓ : 1 ≤ ℓ
  /-- Tree depth bound `ℓ ≤ P.depth`. -/
  hℓd : ℓ ≤ P.depth
  /-- Evaluator readiness across routers and ID compressors. -/
  hr : SeedEvalReady P w totalBits e.streamBase clmulBase scratchBase n_clmul s
  /-- Bit-width per key (`P.idBits ℓ`). -/
  hrs_keyBits : e.rs.keyBits = P.idBits ℓ
  /-- Radix-sort workspace is disjoint from the `clmul` lookup table. -/
  hdisj_cl_rs : Disjoint e.rs.workReg (Set.Ico clmulBase (clmulBase +
    packedWords (2 ^ (2 * clmulChunkBits n_clmul)) (2 * clmulChunkBits n_clmul) w))
  /-- Radix-sort workspace is disjoint from the seed/item bitstream block. -/
  hdisj_st_rs : Disjoint e.rs.workReg
    (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w))
  /-- Primary radix-sort keys array is disjoint from ID-compressor scratch. -/
  hdisj_tri_rs : Disjoint e.rs.keysReg (triScratchSet w e.tp)
  /-- Primary radix-sort keys array is disjoint from router scratch at inner levels. -/
  hdisj_rt_rs : ℓ < P.depth → Disjoint e.rs.keysReg (routerScratchSet w e.rp)
  /-- At inner levels, the seed/bucket bitstream block is disjoint from `clmulBase`. -/
  hdisj_st_cl : ℓ < P.depth → Disjoint
    (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) (Set.Ico clmulBase
      (clmulBase + packedWords (2 ^ (2 * clmulChunkBits n_clmul)) (2 * clmulChunkBits n_clmul) w))
  /-- Inner-level selector flag (`1` for `ℓ < P.depth`, `0` for `ℓ = P.depth`). -/
  hisInner : e.isInner = if ℓ < P.depth then 1 else 0
  /-- `xL` bit-width matches `P.idBits ℓ`. -/
  hxLBits : e.xLBits = P.idBits ℓ
  /-- `xR` bit-width fits in a machine word. -/
  hxR_w : e.xRBits ≤ w
  /-- Relative `xR` offset fits inside `itemStride` (`readBitsAt` only needs `off < totalBits`
  via `packedWords` sentinel padding). -/
  hxR_rel : e.xRRelOff ≤ e.itemStride
  /-- Staged `(xL, xR)` item slice lies strictly within `[0, totalBits)`. -/
  hitems_bd : e.itemsBitOff + e.rs.len * e.itemStride < totalBits
  /-- Staged `xR` values lie in `Fin (P.idCompRightUniv ℓ)`. -/
  hitems_xR : ∀ i < e.rs.len,
    readBitsAt e.streamBase (e.itemsBitOff + i * e.itemStride + e.xRRelOff) e.xRBits w s.mem <
      P.idCompRightUniv ℓ
  /-- Trinomial ID-compressor parameter bundle matches level `ℓ` at `nodeBitOff`. -/
  htp : e.tp = mkIdTriParams P ℓ w e.streamBase nodeBitOff clmulBase scratchBase n_clmul
  /-- Node seed slice lies inside `[0, totalBits)`. -/
  hseed_bd : nodeBitOff + P.nodeHashSeedBits ℓ ≤ totalBits
  /-- Word-aligned bit-packed LSD radix-sort workspace is valid. -/
  hrad : RadixSortValid w e.rs s
  /-- Four radix-sort passes cover all `P.idBits ℓ` bits. -/
  hrs_cov : e.rs.keyBits ≤ 4 * e.rs.radBits
  /-- At inner levels, `rp` matches the router parameters after `idCompressorSeedBits`. -/
  hrp : ℓ < P.depth → e.rp = mkRouterEvalParams P ℓ w e.streamBase
    (nodeBitOff + FeistelPerm.idCompressorSeedBits (P.idBits ℓ) (P.idCompRightUniv ℓ))
    clmulBase scratchBase n_clmul
  /-- At inner levels, `cnt` is a valid bucket-count descriptor inside `[0, totalBits)`. -/
  hcnt_valid : ℓ < P.depth → BucketCntValid w totalBits e.cnt s
  /-- At inner levels, `cnt.streamBase` shares `e.streamBase`. -/
  hcnt_sb : ℓ < P.depth → e.cnt.streamBase = e.streamBase
  /-- At inner levels, `cnt.numBuckets` equals `2 ^ P.branchBits ℓ`. -/
  hcnt_nb : ℓ < P.depth → e.cnt.numBuckets = 2 ^ P.branchBits ℓ
  /-- At inner levels, bucket counters do not overflow `e.cnt.cntBits`. -/
  hcnt_len : ℓ < P.depth → e.rs.len < 2 ^ e.cnt.cntBits
  /-- At inner levels, router seed slice is bit-disjoint from `cnt`. -/
  hdisj_rt_cnt : ℓ < P.depth →
    (nodeBitOff + FeistelPerm.idCompressorSeedBits (P.idBits ℓ) (P.idCompRightUniv ℓ) +
        P.routerSeedBits ℓ ≤ e.cnt.cntBitOff ∨
      e.cnt.cntBitOff + e.cnt.numBuckets * e.cnt.cntBits ≤
        nodeBitOff + FeistelPerm.idCompressorSeedBits (P.idBits ℓ) (P.idCompRightUniv ℓ))
  /-- At inner levels, `branchBits` matches `P.branchBits ℓ`. -/
  hbb : ℓ < P.depth → e.branchBits = P.branchBits ℓ
  /-- At inner levels, `maskBranch` matches `2 ^ P.branchBits ℓ - 1`. -/
  hmb : ℓ < P.depth → e.maskBranch = 2 ^ P.branchBits ℓ - 1
  /-- At inner levels, `nLowNext` matches `P.nLow (ℓ + 1)`. -/
  hnl : ℓ < P.depth → e.nLowNext = P.nLow (ℓ + 1)
  /-- At inner levels, `nHighNext` matches `P.nHigh (ℓ + 1)`. -/
  hnh : ℓ < P.depth → e.nHighNext = P.nHigh (ℓ + 1)

/-- Worst-case deterministic `memoryCost` bound for `checkNodeSeedGenProg`. -/
@[expose] def checkNodeSeedCost (P : TreeSchedule) (ℓ n_clmul : ℕ) (e : NodeSeedCheckEnv) : ℕ :=
  e.rs.len * (idCompressorCostBound P ℓ n_clmul + 114) + 4 * e.rs.cntWords +
    24 * 2 ^ e.rs.radBits + if ℓ < P.depth then
      6 * 2 ^ P.branchBits ℓ + e.rs.len * (routerRoundCostBound P ℓ n_clmul + 8) else 0

private def fillIdArrStepProg : NodeSeedCheckEnv × ℕ → Memory.Prog ℕ | (e, i) => do
  let base := e.itemsBitOff + i * e.itemStride
  let xL ← readBitsAtGenProg ⟨e.streamBase, base, e.xLBits, e.w⟩
  let xR ← readBitsAtGenProg ⟨e.streamBase, base + e.xRRelOff, e.xRBits, e.w⟩
  let (idVal, _) ← idCompressorGenProg (e.tp, (xL, xR))
  writePackedGenProg ((((e.rs.keysBase, 0), (e.rs.keyBits, e.rs.w)), i), idVal)
  pure (i + 1)

private def fillIdArrLoopProg : (NodeSeedCheckEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((e, i), fuel) => iterate fillIdArrStepProg e fuel i

private def innerRouterCntStepProg : NodeSeedCheckEnv × ℕ → Memory.Prog ℕ | (e, i) => do
  let idVal ← readPackedGenProg (((e.rs.keysBase, 0), (e.rs.keyBits, e.rs.w)), i)
  let lo := idVal &&& e.maskBranch
  let hi := idVal >>> e.branchBits
  let r ← routerRoundGenProg (e.rp, hi)
  let off := e.cnt.cntBitOff + (lo ^^^ r) * e.cnt.cntBits
  let cur ← readBitsAtGenProg ⟨e.cnt.streamBase, off, e.cnt.cntBits, e.cnt.w⟩
  writeBitsAtGenProg (⟨e.cnt.streamBase, off, e.cnt.cntBits, e.cnt.w⟩, cur + 1)
  pure (i + 1)

private def innerRouterCntLoopProg : (NodeSeedCheckEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((e, i), fuel) => iterate innerRouterCntStepProg e fuel i

private def checkInnerBucketsProg : NodeSeedCheckEnv → Memory.Prog ℕ | e => do
  let _ ← zeroBucketLoopProg ((e.cnt, 0), e.cnt.numBuckets)
  let _ ← innerRouterCntLoopProg ((e, 0), e.rs.len)
  let res ← checkBucketRangeLoopProg
    ((⟨e.cnt, e.nLowNext, e.nHighNext⟩, (0, 1)), e.cnt.numBuckets)
  pure res.2

/-- Deterministic `IsGoodNodeSeed ℓ` checker (`1 ≤ ℓ ≤ depth`) returning `1` iff the node seed at
`nodeBitOff` produces pairwise-distinct `idBits ℓ`-bit IDs on the staged items and (when
`isInner = 1`) maps those IDs into child buckets with loads in `[nLowNext, nHighNext]`. -/
def checkNodeSeedGenProg : NodeSeedCheckEnv → Memory.Prog ℕ | e => do
  let _ ← fillIdArrLoopProg ((e, 0), e.rs.len)
  radixSortEvenProg e.rs 2
  let dup ← hasAdjDupProg ⟨e.rs.keysBase, e.rs.len, e.rs.keyBits, e.rs.w⟩
  if dup = 0 then if e.isInner = 1 then checkInnerBucketsProg e else pure 1 else pure 0

/-- Safety domain for `checkNodeSeedGenProg`. -/
@[expose] def CheckNodeSeedPre (w : ℕ) (e : NodeSeedCheckEnv) (s : Memory.State) : Prop :=
  ∃ P ℓ totalBits nodeBitOff clmulBase scratchBase n_clmul,
    NodeSeedCheckValid P ℓ w totalBits nodeBitOff clmulBase scratchBase n_clmul e s

/-! ## Section 2: `NodeSeedCheckValid` Helpers and `fillIdArrLoop` Specification -/

private noncomputable def fillIdAt (P : TreeSchedule)
    (ℓ w streamBase nodeBitOff n_clmul itemsBitOff itemStride xRRelOff xRBits : ℕ)
    (mem : ℕ → ℕ) (i : ℕ) : ℕ :=
  let base := itemsBitOff + i * itemStride
  let xL : Fin (2 ^ P.idBits ℓ) :=
    ⟨readBitsAt streamBase base (P.idBits ℓ) w mem, readBitsAt_lt _ _ _ _ _⟩
  let xRVal := readBitsAt streamBase (base + xRRelOff) xRBits w mem
  if hxR : xRVal < P.idCompRightUniv ℓ then
    (FeistelPerm.idCompressorHead (P.idBits ℓ) (P.idCompRightUniv ℓ)
      (extractIdSeed P ℓ streamBase nodeBitOff n_clmul w mem) (xL, ⟨xRVal, hxR⟩)).val
  else 0

private theorem routerZ_lt (P : TreeSchedule) {ℓ v : ℕ} (h1 : 1 ≤ ℓ)
    (hsL : P.branchBits ℓ ≤ P.idBits ℓ) (hv : v < 2 ^ P.idBits ℓ) :
    v / 2 ^ P.branchBits ℓ < P.routerRightUniv ℓ := by
  refine Nat.div_lt_of_lt_mul ?_
  rw [TreeSchedule.routerRightUniv, ite_eq_right (Nat.ne_of_gt h1), ← Nat.pow_add,
    Nat.add_sub_of_le hsL]
  exact hv

private noncomputable def routerBucketAt (P : TreeSchedule)
    {ℓ : ℕ} (h1 : 1 ≤ ℓ) (w streamBase rtSeedBitOff n_clmul keysBase : ℕ)
    (hsL : P.branchBits ℓ ≤ P.idBits ℓ) (mem : ℕ → ℕ) (i : ℕ) : ℕ :=
  let v := readPacked keysBase (P.idBits ℓ) w mem i
  let z : Fin (P.routerRightUniv ℓ) := ⟨v / 2 ^ P.branchBits ℓ, routerZ_lt P h1 hsL
    (readPacked_lt _ _ _ _ _)⟩
  v % 2 ^ P.branchBits ℓ ^^^
    (P.routerRound ℓ (extractRouterSeed P ℓ streamBase rtSeedBitOff n_clmul w mem) z).val

private def wireCoord {f : NodeSeedCheckEnv → ℕ} (k : Fin 57)
    (h : ∀ e, encNodeSeedCheckEnv e k = f e) : Wire f :=
  ⟨fun _ => k, fun e _ => (h e).symm⟩

private def wRs : Wire NodeSeedCheckEnv.rs := ⟨_, fun e j => (encNodeSeedCheckEnv_rs e j).symm⟩
private def wCnt : Wire NodeSeedCheckEnv.cnt := ⟨_, fun e j => (encNodeSeedCheckEnv_cnt e j).symm⟩

private theorem realizes_loop_from_zero {step : NodeSeedCheckEnv × ℕ → Memory.Prog ℕ}
    {StepPre : ℕ → NodeSeedCheckEnv × ℕ → Memory.State → Prop}
    (hstep : Realizes .exact step WordEncoding.encode WordEncoding.encode StepPre (fun _ _ => 0))
    (hcost : ∀ x s, 1 ≤ memoryCost (step x) s) :
    Realizes .exact (fun e : NodeSeedCheckEnv => iterate step e e.rs.len 0)
      WordEncoding.encode WordEncoding.encode
      (fun w e s => iterationSafe step StepPre w e e.rs.len 0 s) (fun _ _ => 0) := by
  have hloop := Realizes.iterate₀ WordEncoding.encode WordEncoding.encode hstep hcost
  exact ((Wire.bindConst 0
    ((Wire.id.prod (wireCoord 16 encNodeSeedCheckEnv_coord_16).liftFst).realizes hloop)).congr
    fun _ => rfl).consequence (fun w _ _ _ _ h => ⟨Nat.two_pow_pos w, h⟩) fun _ _ => le_rfl

private theorem NodeSeedCheckValid.w_pos {P : TreeSchedule} {ℓ w totalBits nodeBitOff clmulBase
    scratchBase n_clmul : ℕ} {e : NodeSeedCheckEnv} {s : Memory.State}
    (hv : NodeSeedCheckValid P ℓ w totalBits nodeBitOff clmulBase scratchBase n_clmul e s) :
    0 < w := by exact Nat.zero_lt_of_lt hv.hr.h2bTri_lt

private theorem NodeSeedCheckValid.fit_len {P : TreeSchedule} {ℓ w totalBits nodeBitOff clmulBase
    scratchBase n_clmul : ℕ} {e : NodeSeedCheckEnv} {s : Memory.State}
    (hv : NodeSeedCheckValid P ℓ w totalBits nodeBitOff clmulBase scratchBase n_clmul e s) :
    Fits w e.rs.len := by
  exact hv.hrad.len_lt.trans_le (Nat.pow_le_pow_right two_pos hv.hrad.cntBits_le)

private theorem idB_le_node (P : TreeSchedule) {ℓ : ℕ} (h1 : 1 ≤ ℓ) :
    FeistelPerm.idCompressorSeedBits (P.idBits ℓ) (P.idCompRightUniv ℓ) ≤ P.nodeHashSeedBits ℓ := by
  rw [TreeSchedule.nodeHashSeedBits, ite_eq_right (Nat.ne_of_gt h1)]
  exact Nat.le_add_left _ _

private theorem keysReg_sub_workReg (e : NodeSeedCheckEnv) : e.rs.keysReg ⊆ e.rs.workReg := by
  exact fun _ ha => Or.inl (Or.inl (Or.inl (Or.inl ha)))

private theorem readPacked_of_modifies {rs : RadixSortEnv} {w i : ℕ} {s s' : Memory.State}
    {S : Set ℕ} (hw : 0 < w) (hw_rs : rs.w = w)
    (hfr : rs.keysBase + packedWords rs.len rs.keyBits w ≤ s.frontier)
    (hmod : Memory.Modifies S s s') (hdisj : Disjoint S rs.keysReg) (hi : i < rs.len) :
    readPacked rs.keysBase rs.keyBits w s'.mem i = readPacked rs.keysBase rs.keyBits w s.mem i := by
  refine readPacked_congr hw (fun a ha => hmod.mem_eq_of_not_mem (lt_of_lt_of_le ha.2 hfr)
    (Set.disjoint_right.mp hdisj ?_)) hi
  simpa only [RadixSortEnv.keysReg, RadixSortEnv.reg, hw_rs] using Set.mem_Ico.mpr ha

private theorem NodeSeedCheckValid.step_item_bounds {P : TreeSchedule} {ℓ w totalBits nodeBitOff
    clmulBase scratchBase n_clmul i : ℕ} {e : NodeSeedCheckEnv} {s : Memory.State}
    (hv : NodeSeedCheckValid P ℓ w totalBits nodeBitOff clmulBase scratchBase n_clmul e s)
    (hi : i < e.rs.len) : e.itemsBitOff + i * e.itemStride < totalBits ∧
    e.itemsBitOff + i * e.itemStride + e.xRRelOff < totalBits ∧
    e.rs.keysBase + packedWords e.rs.len e.rs.keyBits w ≤ s.frontier ∧ Fits w (i + 1) := by
  have h1 : e.itemsBitOff + i * e.itemStride + e.xRRelOff < totalBits :=
    ((Nat.add_assoc e.itemsBitOff (i * e.itemStride) e.xRRelOff).symm ▸
      Nat.add_le_add_left ((Nat.add_le_add_left hv.hxR_rel (i * e.itemStride)).trans
        ((Nat.succ_mul i _).symm.le.trans (Nat.mul_le_mul_right _ hi))) e.itemsBitOff).trans_lt
      hv.hitems_bd
  exact ⟨(Nat.le_add_right _ _).trans_lt h1, h1, hv.hrad.bounds.1, hv.fit_len.of_le hi⟩

private theorem NodeSeedCheckValid.transport_of_modifies {P : TreeSchedule} {ℓ w totalBits
    nodeBitOff clmulBase scratchBase n_clmul : ℕ} {e : NodeSeedCheckEnv} {s s' : Memory.State}
    {S : Set ℕ}
    (hv : NodeSeedCheckValid P ℓ w totalBits nodeBitOff clmulBase scratchBase n_clmul e s)
    (hmod : Memory.Modifies S s s') (hcl : Disjoint S (Set.Ico clmulBase (clmulBase +
      packedWords (2 ^ (2 * clmulChunkBits n_clmul)) (2 * clmulChunkBits n_clmul) w)))
    (hst : Disjoint S (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w))) :
    NodeSeedCheckValid P ℓ w totalBits nodeBitOff clmulBase scratchBase n_clmul e s' := by
  exact ({ hv with
    hr := hv.hr.congr_outside hmod.1 fun _ ha1 ha2 => hmod.mem_eq_of_not_mem
      (lt_of_lt_of_le ha2 hv.hr.hfr_cl) (Set.disjoint_right.mp hcl ⟨ha1, ha2⟩),
    hitems_xR := fun i hi => readBitsAt_congr hv.w_pos (hv.step_item_bounds hi).2.1
      (fun _ ha1 ha2 => hmod.mem_eq_of_not_mem (lt_of_lt_of_le ha2 hv.hr.hfr_st)
        (Set.disjoint_right.mp hst ⟨ha1, ha2⟩)) ▸ hv.hitems_xR i hi,
    hrad := { hv.hrad with work_lt := fun a ha => (hv.hrad.work_lt a ha).trans_le hmod.1 },
    hcnt_valid := fun hlt =>
      let ⟨h1, h2, h3, h4, h5, h6⟩ := hv.hcnt_valid hlt
      ⟨h1, h2, h3, h4, h5, h6.trans hmod.1⟩ })

private theorem triKeys_disjoint_of_valid {P : TreeSchedule}
    {ℓ w totalBits nodeBitOff clmulBase scratchBase n_clmul : ℕ} {e : NodeSeedCheckEnv}
    {s : Memory.State}
    (hv : NodeSeedCheckValid P ℓ w totalBits nodeBitOff clmulBase scratchBase n_clmul e s) :
    Disjoint (triScratchSet w e.tp ∪ e.rs.keysReg)
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) ∧
    Disjoint (triScratchSet w e.tp ∪ e.rs.keysReg) (Set.Ico clmulBase (clmulBase +
      packedWords (2 ^ (2 * clmulChunkBits n_clmul)) (2 * clmulChunkBits n_clmul) w)) := by
  obtain ⟨_, _, hcl, hst⟩ := hv.hr.hid_tri_ready ℓ hv.h1ℓ hv.hℓd
  rw [hv.htp]
  dsimp only [triScratchSet, mkIdTriParams]
  have ico {a₁ b₁ a₂ b₂ : ℕ} (h : b₂ ≤ a₁ ∨ b₁ ≤ a₂) : Disjoint (Set.Ico a₁ b₁) (Set.Ico a₂ b₂) :=
    Set.Ico_disjoint_Ico.mpr (h.elim (fun h => min_le_of_right_le (h.trans (le_max_left _ _)))
      fun h => min_le_of_left_le (h.trans (le_max_right _ _)))
  exact ⟨Set.disjoint_union_left.mpr ⟨ico hst, hv.hdisj_st_rs.mono_left (keysReg_sub_workReg e)⟩,
    Set.disjoint_union_left.mpr ⟨ico hcl, hv.hdisj_cl_rs.mono_left (keysReg_sub_workReg e)⟩⟩

private def FillIdArrStepPre (w : ℕ) : NodeSeedCheckEnv × ℕ → Memory.State → Prop
  | (e, i), s => ∃ P ℓ totalBits nodeBitOff clmulBase scratchBase n_clmul,
    NodeSeedCheckValid P ℓ w totalBits nodeBitOff clmulBase scratchBase n_clmul e s ∧ i < e.rs.len

private theorem realizes_fillIdArrStep : Realizes .exact fillIdArrStepProg
    (WordEncoding.encode (α := NodeSeedCheckEnv × ℕ)) (WordEncoding.encode (α := ℕ))
    FillIdArrStepPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizes_idCompressorGen, realizes_writePackedGen]
  all_goals rcases d with ⟨e, i⟩
  all_goals obtain ⟨P, ℓ, totalBits, nodeBitOff, clmulBase, scratchBase, n_clmul, hv, hi⟩ := h
  · exact hv.hr.hfit_tb.of_le (hv.step_item_bounds hi).1.le
  · exact ⟨totalBits, hv.hw_eq, hv.w_pos, hv.hxLBits ▸ (hv.hr.idBits_lt hv.h1ℓ hv.hℓd).le,
      (hv.step_item_bounds hi).1, hv.hr.hfr_st⟩
  · exact hv.hr.hfit_tb.of_le (hv.step_item_bounds hi).2.1.le
  · rw [clientState_readBitsAtGenProg]
    exact ⟨totalBits, hv.hw_eq, hv.w_pos, hv.hxR_w, (hv.step_item_bounds hi).2.1, hv.hr.hfr_st⟩
  · rw [clientState_readBitsAtGenProg, clientState_readBitsAtGenProg,
      clientResult_readBitsAtGenProg, clientResult_readBitsAtGenProg, hv.htp, hv.hxLBits, hv.hw_eq]
    exact (idCompressorProg_spec hv.hr hmem hv.h1ℓ hv.hℓd
      ((Nat.add_le_add_left (idB_le_node P hv.h1ℓ) nodeBitOff).trans hv.hseed_bd)
      ⟨_, readBitsAt_lt _ _ _ _ _⟩ ⟨_, hv.hitems_xR i hi⟩
      ((readBitsAt_lt _ _ _ _ _).trans_le (Nat.pow_le_pow_right two_pos hv.hxR_w))).1
  · exact ⟨e.rs.len, hv.hrad.w_eq.symm, hv.w_pos, hv.hrad.keyBits_le, hi,
      hmem.frontier_fits.of_le hv.hrad.bounds.1⟩
  · exact hv.fit_len.of_le hi

private theorem fillIdArrStep_ft {P : TreeSchedule} {ℓ w totalBits nodeBitOff clmulBase scratchBase
    n_clmul k : ℕ} {e : NodeSeedCheckEnv} {s₀ s : Memory.State}
    (hv : NodeSeedCheckValid P ℓ w totalBits nodeBitOff clmulBase scratchBase n_clmul e s)
    (hwf : Memory.WellFormed w s) (hk : k < e.rs.len)
    (hs_st : ∀ a, e.streamBase ≤ a → a < e.streamBase + packedWords totalBits 1 w →
      s.mem a = s₀.mem a)
    (hdone : ∀ i < k, readPacked e.rs.keysBase (P.idBits ℓ) w s.mem i =
      fillIdAt P ℓ w e.streamBase nodeBitOff n_clmul e.itemsBitOff e.itemStride e.xRRelOff
        e.xRBits s₀.mem i) :
    Memory.FramedTriple w s (fillIdArrStepProg (e, k)) (idCompressorCostBound P ℓ n_clmul + 8)
      (triScratchSet w e.tp ∪ e.rs.keysReg) fun k' s' => k' = k + 1 ∧
      s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
      ∀ i < k + 1, readPacked e.rs.keysBase (P.idBits ℓ) w s'.mem i =
        fillIdAt P ℓ w e.streamBase nodeBitOff n_clmul e.itemsBitOff e.itemStride e.xRRelOff
          e.xRBits s₀.mem i := by
  obtain ⟨hxl, hxr, hkeys_le, _⟩ := hv.step_item_bounds hk
  have hid_bd := (Nat.add_le_add_left (idB_le_node P hv.h1ℓ) nodeBitOff).trans hv.hseed_bd
  have hxr_st := readBitsAt_congr (k := e.xRBits) hv.w_pos hxr hs_st
  have hxR_lt := hxr_st ▸ hv.hitems_xR k hk
  let xL : Fin (2 ^ P.idBits ℓ) := ⟨readBitsAt e.streamBase (e.itemsBitOff + k * e.itemStride)
    (P.idBits ℓ) w s₀.mem, readBitsAt_lt _ _ _ _ _⟩
  rw [fillIdArrStepProg, hv.hw_eq, hv.hrad.w_eq]
  refine (readBitsAtGenProg_framedTriple_bind (c₂ := 2 + (idCompressorCostBound P ℓ n_clmul + 4))
    hv.w_pos e.streamBase _ e.xLBits hxl hv.hr.hfr_st ?_).mono (by omega) fun _ _ h => h
  rw [hv.hxLBits, readBitsAt_congr hv.w_pos hxl hs_st]
  refine readBitsAtGenProg_framedTriple_bind (c₂ := idCompressorCostBound P ℓ n_clmul + 4)
    hv.w_pos e.streamBase _ e.xRBits hxr hv.hr.hfr_st ?_
  rw [hxr_st]
  refine (hv.htp ▸ (idCompressorProg_spec hv.hr hwf hv.h1ℓ hv.hℓd hid_bd xL ⟨_, hxR_lt⟩
    ((readBitsAt_lt _ _ _ _ _).trans_le (Nat.pow_le_pow_right two_pos hv.hxR_w))).2).call
    Set.subset_union_left fun ⟨idVal, _⟩ s₁ ⟨hres, hfr₁, hwf₁, _, _, _⟩ hmod₁ => ?_
  have hid_eq : idVal = (FeistelPerm.idCompressorHead (P.idBits ℓ) (P.idCompRightUniv ℓ)
      (extractIdSeed P ℓ e.streamBase nodeBitOff n_clmul w s₀.mem) (xL, ⟨_, hxR_lt⟩)).val := by
    simpa only [extractIdSeed_congr P hv.w_pos hid_bd hs_st, FeistelPerm.idCompressorPerm_apply,
      FeistelPerm.feistelPair, ← FeistelPerm.idCompressorHead_apply] using congrArg Prod.fst hres
  refine ((framedTriple_writePacked0 (val := idVal) (S := e.rs.keysReg) hv.w_pos hv.hrad.keyBits_le
      hk hwf₁ (hfr₁.symm ▸ hkeys_le)
      (by rw [RadixSortEnv.keysReg, RadixSortEnv.reg, hv.hrad.w_eq])).call
    (c₂ := 0) Set.subset_union_right fun _ s₂ ⟨_, hs2⟩ _ => hs2 ▸ FramedTriple.pure
      ⟨rfl, hfr₁, wellFormed_writePacked hv.hrad.keyBits_le hwf₁, fun i hi => ?_⟩).mono le_rfl
    fun _ _ h => h
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
  · rw [← hv.hrs_keyBits, readPacked_writePacked_of_ne hv.w_pos _ hlt.ne, readPacked_of_modifies
      hv.w_pos hv.hrad.w_eq hkeys_le hmod₁ hv.hdisj_tri_rs.symm (hlt.trans hk), hv.hrs_keyBits]
    exact hdone i hlt
  · rw [← hv.hrs_keyBits, readPacked_writePacked_self _ _ _ _ _
      (hv.hrs_keyBits ▸ hid_eq ▸ (FeistelPerm.idCompressorHead _ _ _ _).isLt), hid_eq, fillIdAt,
      dite_eq_left hxR_lt]

private theorem fillIdArrLoop_spec {P : TreeSchedule} {ℓ w totalBits nodeBitOff clmulBase
    scratchBase n_clmul : ℕ} {e : NodeSeedCheckEnv} {s₀ : Memory.State}
    (hv : NodeSeedCheckValid P ℓ w totalBits nodeBitOff clmulBase scratchBase n_clmul e s₀)
    (hwf₀ : Memory.WellFormed w s₀) : let prog := fillIdArrLoopProg ((e, 0), e.rs.len)
    let idFn := fillIdAt P ℓ w e.streamBase nodeBitOff n_clmul e.itemsBitOff e.itemStride
      e.xRRelOff e.xRBits s₀.mem
    iterationSafe fillIdArrStepProg FillIdArrStepPre w e e.rs.len 0 s₀ ∧
    Memory.FramedTriple w s₀ prog (e.rs.len * (idCompressorCostBound P ℓ n_clmul + 8))
      (triScratchSet w e.tp ∪ e.rs.keysReg) fun _ s' => s'.frontier = s₀.frontier ∧
      Memory.WellFormed w s' ∧
      NodeSeedCheckValid P ℓ w totalBits nodeBitOff clmulBase scratchBase n_clmul e s' ∧
      ∀ i < e.rs.len, readPacked e.rs.keysBase (P.idBits ℓ) w s'.mem i = idFn i := by
  obtain ⟨hS_st, hS_cl⟩ := triKeys_disjoint_of_valid hv
  refine (Memory.FramedTriple.iterate (fun k cur s => cur = k ∧ s.frontier = s₀.frontier ∧
      Memory.WellFormed w s ∧ ∀ i < k, readPacked e.rs.keysBase (P.idBits ℓ) w s.mem i =
        fillIdAt P ℓ w e.streamBase nodeBitOff n_clmul e.itemsBitOff e.itemStride e.xRRelOff
          e.xRBits s₀.mem i)
    ⟨rfl, rfl, hwf₀, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    (fun k hk cur s ⟨hcur, hfr, hwf, hdone⟩ hmod => by
      subst cur
      have hv_s := hv.transport_of_modifies hmod hS_cl hS_st
      refine ⟨⟨P, ℓ, totalBits, nodeBitOff, clmulBase, scratchBase, n_clmul, hv_s, hk⟩,
        (fillIdArrStep_ft hv_s hwf hk (fun _ ha1 ha2 => hmod.mem_eq_of_not_mem
          (lt_of_lt_of_le ha2 hv.hr.hfr_st) (Set.disjoint_right.mp hS_st ⟨ha1, ha2⟩)) hdone).mono
          le_rfl fun _ _ ⟨hc, hf, hw, hd⟩ => ⟨hc, hf.trans hfr, hw, hd⟩⟩)
    fun _ s ⟨_, hfr, hwf, hdone⟩ hmod =>
      ⟨hfr, hwf, hv.transport_of_modifies hmod hS_cl hS_st, hdone⟩).imp id
    fun h => h.mono (Nat.mul_comm _ _).le fun _ _ h => h

/-! ## Section 3: Inner Bucket-Load Checking and Radix-Sort Injectivity Bridge -/

private structure InnerCntValid (P : TreeSchedule)
    (ℓ w totalBits rtSeedBitOff clmulBase scratchBase n_clmul : ℕ) (e : NodeSeedCheckEnv)
    (s : Memory.State) : Prop where
  hw_rs : e.rs.w = w
  h1ℓ : 1 ≤ ℓ
  hℓ_lt : ℓ < P.depth
  hr : SeedEvalReady P w totalBits e.streamBase clmulBase scratchBase n_clmul s
  hkeys_fr : e.rs.keysBase + packedWords e.rs.len e.rs.keyBits w ≤ s.frontier
  hrs_keyBits : e.rs.keyBits = P.idBits ℓ
  hfit_len : Fits w e.rs.len
  hdisj_st_rs : Disjoint e.rs.keysReg
    (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w))
  hdisj_rt_rs : Disjoint e.rs.keysReg (routerScratchSet w e.rp)
  hdisj_st_cl : Disjoint (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w))
    (Set.Ico clmulBase (clmulBase + packedWords (2 ^ (2 * clmulChunkBits n_clmul))
      (2 * clmulChunkBits n_clmul) w))
  hrt_bd : rtSeedBitOff + P.routerSeedBits ℓ ≤ totalBits
  hrp : e.rp = mkRouterEvalParams P ℓ w e.streamBase rtSeedBitOff clmulBase scratchBase n_clmul
  hcnt_valid : BucketCntValid w totalBits e.cnt s
  hcnt_sb : e.cnt.streamBase = e.streamBase
  hcnt_nb : e.cnt.numBuckets = 2 ^ P.branchBits ℓ
  hcnt_len : e.rs.len < 2 ^ e.cnt.cntBits
  hdisj_rt_cnt : rtSeedBitOff + P.routerSeedBits ℓ ≤ e.cnt.cntBitOff ∨
    e.cnt.cntBitOff + e.cnt.numBuckets * e.cnt.cntBits ≤ rtSeedBitOff
  hbb : e.branchBits = P.branchBits ℓ
  hmb : e.maskBranch = 2 ^ P.branchBits ℓ - 1

private theorem NodeSeedCheckValid.toInnerCntValid {P : TreeSchedule} {ℓ w totalBits nodeBitOff
    clmulBase scratchBase n_clmul : ℕ} {e : NodeSeedCheckEnv} {s : Memory.State}
    (hv : NodeSeedCheckValid P ℓ w totalBits nodeBitOff clmulBase scratchBase n_clmul e s)
    (hlt : ℓ < P.depth) : InnerCntValid P ℓ w totalBits
      (nodeBitOff + FeistelPerm.idCompressorSeedBits (P.idBits ℓ) (P.idCompRightUniv ℓ))
      clmulBase scratchBase n_clmul e s := by
  have hrt := hv.hseed_bd
  rw [TreeSchedule.nodeHashSeedBits, ite_eq_right (Nat.ne_of_gt hv.h1ℓ), ite_eq_left hlt,
    Nat.add_comm (P.routerSeedBits ℓ), ← Nat.add_assoc] at hrt
  exact ⟨hv.hrad.w_eq, hv.h1ℓ, hlt, hv.hr, hv.hrad.bounds.1, hv.hrs_keyBits, hv.fit_len,
    hv.hdisj_st_rs.mono_left (keysReg_sub_workReg e), hv.hdisj_rt_rs hlt, hv.hdisj_st_cl hlt,
    hrt, hv.hrp hlt, hv.hcnt_valid hlt, hv.hcnt_sb hlt, hv.hcnt_nb hlt, hv.hcnt_len hlt,
    hv.hdisj_rt_cnt hlt, hv.hbb hlt, hv.hmb hlt⟩

private theorem InnerCntValid.w_pos {P : TreeSchedule} {ℓ w totalBits rtSeedBitOff clmulBase
    scratchBase n_clmul : ℕ} {e : NodeSeedCheckEnv} {s : Memory.State}
    (hv : InnerCntValid P ℓ w totalBits rtSeedBitOff clmulBase scratchBase n_clmul e s) :
    0 < w := by exact Nat.zero_lt_of_lt hv.hr.h2bTri_lt

private theorem InnerCntValid.hsL {P : TreeSchedule} {ℓ w totalBits rtSeedBitOff clmulBase
    scratchBase n_clmul : ℕ} {e : NodeSeedCheckEnv} {s : Memory.State}
    (hv : InnerCntValid P ℓ w totalBits rtSeedBitOff clmulBase scratchBase n_clmul e s) :
    P.branchBits ℓ ≤ P.idBits ℓ := by
  exact (Nat.le_add_right _ _).trans (P.idBits_step_le ℓ hv.h1ℓ hv.hℓ_lt)

private theorem InnerCntValid.transport {P : TreeSchedule} {ℓ w totalBits rtSeedBitOff clmulBase
    scratchBase n_clmul : ℕ} {e : NodeSeedCheckEnv} {s s' : Memory.State}
    (hv : InnerCntValid P ℓ w totalBits rtSeedBitOff clmulBase scratchBase n_clmul e s)
    (hfr : s.frontier ≤ s'.frontier)
    (hcl : ∀ a, clmulBase ≤ a → a < clmulBase + packedWords (2 ^ (2 * clmulChunkBits n_clmul))
      (2 * clmulChunkBits n_clmul) w → s'.mem a = s.mem a) :
    InnerCntValid P ℓ w totalBits rtSeedBitOff clmulBase scratchBase n_clmul e s' := by
  exact ({ hv with
    hr := hv.hr.congr_outside hfr hcl, hkeys_fr := hv.hkeys_fr.trans hfr,
    hcnt_valid :=
      let ⟨h1, h2, h3, h4, h5, h6⟩ := hv.hcnt_valid
      ⟨h1, h2, h3, h4, h5, h6.trans hfr⟩ })

private theorem InnerCntValid.extractRouterSeed_eq {P : TreeSchedule} {ℓ w totalBits
    rtSeedBitOff clmulBase scratchBase n_clmul : ℕ} {e : NodeSeedCheckEnv} {s s₀ : Memory.State}
    (hv : InnerCntValid P ℓ w totalBits rtSeedBitOff clmulBase scratchBase n_clmul e s)
    (h : ∀ pos, rtSeedBitOff ≤ pos → pos < rtSeedBitOff + P.routerSeedBits ℓ →
      readBitsAt e.streamBase pos 1 w s.mem = readBitsAt e.streamBase pos 1 w s₀.mem) :
    extractRouterSeed P ℓ e.streamBase rtSeedBitOff n_clmul w s.mem =
      extractRouterSeed P ℓ e.streamBase rtSeedBitOff n_clmul w s₀.mem := by
  exact extractRouterSeed_congr_bits P
    (fun _ => (effChunkBits_le_clmulChunkBits _ _).trans
      ((Nat.le_mul_of_pos_left _ two_pos).trans hv.hr.h2bTri_lt.le))
    (fun hdt => ⟨(hv.hr.dt_charBits_lt_w hv.hrt_bd hdt).le, (hv.hr.branchBits_lt hv.hℓ_lt).le⟩) h

private def InnerRouterCntStepPre (w : ℕ) : NodeSeedCheckEnv × ℕ → Memory.State → Prop
  | (e, i), s => ∃ P ℓ totalBits rtSeedBitOff clmulBase scratchBase n_clmul,
    InnerCntValid P ℓ w totalBits rtSeedBitOff clmulBase scratchBase n_clmul e s ∧ i < e.rs.len ∧
    ∀ b < 2 ^ P.branchBits ℓ,
      readBitsAt e.cnt.streamBase (e.cnt.cntBitOff + b * e.cnt.cntBits) e.cnt.cntBits w s.mem ≤ i

private theorem innerRouterCnt_step_ctx {P : TreeSchedule}
    {ℓ w totalBits rtSeedBitOff clmulBase scratchBase n_clmul i : ℕ} {e : NodeSeedCheckEnv}
    {s : Memory.State}
    (hv : InnerCntValid P ℓ w totalBits rtSeedBitOff clmulBase scratchBase n_clmul e s) :
    let v := readPacked e.rs.keysBase (P.idBits ℓ) w s.mem i
    let z : Fin (P.routerRightUniv ℓ) := ⟨v / 2 ^ P.branchBits ℓ, routerZ_lt P hv.h1ℓ hv.hsL
      (readPacked_lt _ _ _ _ _)⟩
    v >>> e.branchBits = z.val ∧ Fits w z.val ∧
    routerBucketAt P hv.h1ℓ w e.streamBase rtSeedBitOff n_clmul e.rs.keysBase hv.hsL s.mem i <
      2 ^ P.branchBits ℓ ∧ ∀ b < 2 ^ P.branchBits ℓ,
      e.cnt.cntBitOff + b * e.cnt.cntBits < totalBits ∧
        Fits w (e.cnt.cntBitOff + b * e.cnt.cntBits) := by
  intro v z
  exact ⟨hv.hbb ▸ Nat.shiftRight_eq_div_pow _ _,
    (Nat.div_le_self _ _).trans_lt ((readPacked_lt _ _ _ _ _).trans
      (Nat.pow_lt_pow_right Nat.one_lt_two (hv.hr.idBits_lt hv.h1ℓ hv.hℓ_lt.le))),
    Nat.xor_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos _)) (P.routerRound ℓ _ z).isLt,
    fun b hb =>
      let hs := hv.hcnt_valid.step_bounds (hv.hcnt_nb.symm ▸ hb)
      ⟨hs.2.2.2.1, hs.2.2.2.2.2.1⟩⟩

private theorem innerRouterCnt_step_safe {w : ℕ} {e : NodeSeedCheckEnv} {i : ℕ} {s : Memory.State}
    (hmem : Memory.WellFormed w s) (h : InnerRouterCntStepPre w (e, i) s) :
    let v := readPacked e.rs.keysBase e.rs.keyBits e.rs.w s.mem i
    let r := (Memory.spec 0).clientResult s (routerRoundGenProg (e.rp, v >>> e.branchBits))
    let s₁ := (Memory.spec 0).clientState s (routerRoundGenProg (e.rp, v >>> e.branchBits))
    let idx := (v &&& e.maskBranch) ^^^ r
    let a : BitAccess :=
      ⟨e.cnt.streamBase, e.cnt.cntBitOff + idx * e.cnt.cntBits, e.cnt.cntBits, e.cnt.w⟩
    RouterRoundPre w (e.rp, v >>> e.branchBits) s ∧ Fits w a.bitPos ∧ Fits w idx ∧
    BitAccessPre w a s₁ ∧ Fits w (readBitsAt a.base a.bitPos a.width a.wordBits s₁.mem + 1) := by
  obtain ⟨P, ℓ, totalBits, rtSeedBitOff, clmulBase, scratchBase, n_clmul, hv, hi, hcnt_le⟩ := h
  obtain ⟨hshr, hfit_z, hb_lt, hcnt_bd⟩ := innerRouterCnt_step_ctx hv
  obtain ⟨hrr_pre, hrr_ft⟩ := routerRoundProg_spec hv.hr hmem hv.hℓ_lt hv.hrt_bd _ hfit_z
  obtain ⟨hrr_res, hrr_fr, _, _, hst_mem, _⟩ := hrr_ft.post
  obtain ⟨hw_cnt, _, hcbw, _, _, _⟩ := hv.hcnt_valid
  rw [clientResult_width w] at hrr_res
  rw [clientState_width w] at hrr_fr hst_mem
  dsimp only [routerBucketAt] at hb_lt ⊢
  rw [hv.hw_rs, hv.hrs_keyBits, hv.hrp, hshr]
  refine ⟨hrr_pre, ?_⟩
  rw [hrr_res, hv.hmb, Nat.and_two_pow_sub_one_eq_mod]
  refine ⟨(hcnt_bd _ hb_lt).2, hb_lt.trans_le (Nat.pow_le_pow_right two_pos (hv.hsL.trans
      (hv.hr.idBits_lt hv.h1ℓ hv.hℓ_lt.le).le)),
    ⟨totalBits, hw_cnt, hv.w_pos, hcbw, (hcnt_bd _ hb_lt).1,
      hrr_fr.symm ▸ hv.hcnt_sb ▸ hv.hr.hfr_st⟩, ?_⟩
  rw [hv.hcnt_sb, hw_cnt, readBitsAt_congr hv.w_pos (hcnt_bd _ hb_lt).1 hst_mem]
  exact (Nat.add_one_le_iff.mpr ((hv.hcnt_sb ▸ hcnt_le _ hb_lt).trans_lt hi)).trans_lt
    (hv.hcnt_len.trans_le (Nat.pow_le_pow_right two_pos hcbw))

private theorem realizes_innerRouterCntStep : Realizes .exact innerRouterCntStepProg
    (WordEncoding.encode (α := NodeSeedCheckEnv × ℕ)) (WordEncoding.encode (α := ℕ))
    InnerRouterCntStepPre (fun _ _ => 0) := by
  realize [realizes_readPackedGen, realizes_routerRoundGen,
    realizes_readBitsAtGen, realizes_writeBitsAtGen]
  all_goals rcases d with ⟨e, i⟩
  · obtain ⟨_, _, _, _, _, _, _, hv, hi, _⟩ := h
    exact ⟨e.rs.len, hv.hw_rs.symm, hv.w_pos, hv.hrs_keyBits ▸
      (hv.hr.idBits_lt hv.h1ℓ hv.hℓ_lt.le).le, hi, hmem.frontier_fits.of_le hv.hkeys_fr⟩
  all_goals simp only [readPackedGenProg, clientState_readPackedProg, clientResult_readPackedProg,
    clientState_readBitsAtGenProg, clientResult_readBitsAtGenProg, Nat.add_zero]
  · exact (innerRouterCnt_step_safe hmem h).1
  · exact (innerRouterCnt_step_safe hmem h).2.1
  · exact (innerRouterCnt_step_safe hmem h).2.2.1
  · exact (innerRouterCnt_step_safe hmem h).2.2.2.1
  · exact (innerRouterCnt_step_safe hmem h).2.2.2.2
  · exact (innerRouterCnt_step_safe hmem h).2.2.2.1
  · obtain ⟨_, _, _, _, _, _, _, hv, hi, _⟩ := h
    exact hv.hfit_len.of_le hi

private abbrev cntDisjoint (cnt : BucketCntEnv) (off width : ℕ) : Prop :=
  off + width ≤ cnt.cntBitOff ∨ cnt.cntBitOff + cnt.numBuckets * cnt.cntBits ≤ off

private noncomputable abbrev bucketLoadCard (P : TreeSchedule)
    {ℓ : ℕ} (h1 : 1 ≤ ℓ) (w streamBase rtSeedBitOff n_clmul keysBase : ℕ)
    (hsL : P.branchBits ℓ ≤ P.idBits ℓ) (m : ℕ → ℕ) (k b : ℕ) : ℕ :=
  #((Finset.range k).filter fun i =>
    routerBucketAt P h1 w streamBase rtSeedBitOff n_clmul keysBase hsL m i = b)

private theorem innerRouterCntStep_ft {P : TreeSchedule} {ℓ w totalBits rtSeedBitOff clmulBase
    scratchBase n_clmul k : ℕ} {e : NodeSeedCheckEnv} {s₀ s : Memory.State}
    (hv : InnerCntValid P ℓ w totalBits rtSeedBitOff clmulBase scratchBase n_clmul e s)
    (hwf : Memory.WellFormed w s) (hk : k < e.rs.len)
    (hs_keys : readPacked e.rs.keysBase (P.idBits ℓ) w s.mem k =
      readPacked e.rs.keysBase (P.idBits ℓ) w s₀.mem k)
    (hs_rt : ∀ pos, rtSeedBitOff ≤ pos → pos < rtSeedBitOff + P.routerSeedBits ℓ →
      readBitsAt e.streamBase pos 1 w s.mem = readBitsAt e.streamBase pos 1 w s₀.mem)
    (hcnt : ∀ b < 2 ^ P.branchBits ℓ,
      readBitsAt e.streamBase (e.cnt.cntBitOff + b * e.cnt.cntBits) e.cnt.cntBits w s.mem =
        bucketLoadCard P hv.h1ℓ w e.streamBase rtSeedBitOff n_clmul e.rs.keysBase hv.hsL s₀.mem
          k b) (hout : ∀ off width, off < totalBits → cntDisjoint e.cnt off width →
      readBitsAt e.streamBase off width w s.mem = readBitsAt e.streamBase off width w s₀.mem) :
    Memory.FramedTriple w s (innerRouterCntStepProg (e, k)) (routerRoundCostBound P ℓ n_clmul + 8)
      (routerScratchSet w e.rp ∪ Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w))
      fun k' s' => k' = k + 1 ∧ s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
      (∀ b < 2 ^ P.branchBits ℓ,
        readBitsAt e.streamBase (e.cnt.cntBitOff + b * e.cnt.cntBits) e.cnt.cntBits w s'.mem =
          bucketLoadCard P hv.h1ℓ w e.streamBase rtSeedBitOff n_clmul e.rs.keysBase hv.hsL s₀.mem
            (k + 1) b) ∧ (∀ off width, off < totalBits → cntDisjoint e.cnt off width →
        readBitsAt e.streamBase off width w s'.mem =
          readBitsAt e.streamBase off width w s₀.mem) := by
  obtain ⟨hshr, hfit_z, hb_lt_s, hcnt_bd⟩ := innerRouterCnt_step_ctx hv
  obtain ⟨hw_cnt, _, hcbw, _, _, _⟩ := hv.hcnt_valid
  let b := routerBucketAt P hv.h1ℓ w e.streamBase rtSeedBitOff n_clmul e.rs.keysBase hv.hsL s₀.mem k
  have hb_eq : routerBucketAt P hv.h1ℓ w e.streamBase rtSeedBitOff n_clmul e.rs.keysBase hv.hsL
      s.mem k = b := by simp only [routerBucketAt, b, hs_keys, hv.extractRouterSeed_eq hs_rt]
  have hb_lt : b < 2 ^ P.branchBits ℓ := hb_eq ▸ hb_lt_s
  rw [innerRouterCntStepProg, hv.hw_rs]
  refine ((framedTriple_readPacked0 (s := s) (base := e.rs.keysBase) (k := e.rs.keyBits) hv.w_pos hk
    (hv.hw_rs ▸ hv.hkeys_fr)).call_eq (c₂ := routerRoundCostBound P ℓ n_clmul + 6)
    (Set.empty_subset _) ?_).mono (by omega) fun _ _ h => h
  rw [hv.hrs_keyBits, hv.hrp, hshr]
  refine (routerRoundProg_spec hv.hr hwf hv.hℓ_lt hv.hrt_bd _ hfit_z).2.call
    Set.subset_union_left fun r s₁ ⟨hr_eq, hfr₁, hwf₁, _, hst₁, _⟩ _ => ?_
  rw [hr_eq, hv.hmb, Nat.and_two_pow_sub_one_eq_mod, show _ % _ ^^^ _ = b from hb_eq, hv.hcnt_sb,
    hw_cnt]
  refine readBitsAtGenProg_framedTriple_bind (c₂ := 4) hv.w_pos e.streamBase _ e.cnt.cntBits
    (hcnt_bd b hb_lt).1 (hfr₁.symm ▸ hv.hr.hfr_st) ?_
  rw [readBitsAt_congr hv.w_pos (hcnt_bd b hb_lt).1 hst₁, hcnt b hb_lt]
  have hstep {a c : ℕ} (h : a < c) := (Nat.add_assoc e.cnt.cntBitOff (a * e.cnt.cntBits)
    e.cnt.cntBits).le.trans (Nat.add_le_add_left ((Nat.succ_mul a e.cnt.cntBits).symm.le.trans
    (Nat.mul_le_mul_right e.cnt.cntBits h)) e.cnt.cntBitOff)
  refine (writeBitsAtGenProg_framedTriple_unit hcbw (hcnt_bd b hb_lt).1 hwf₁
    (hfr₁.symm ▸ hv.hr.hfr_st)).call (c₂ := 0) Set.subset_union_right fun _ s₂ ⟨_, hs2⟩ _ => hs2 ▸
      FramedTriple.pure ⟨rfl, hfr₁, hwf₁.writeBitsAt hcbw _, fun j hj => ?_,
        fun off w' hoff hob => by
        rw [readBitsAt_writeBitsAt_of_disjoint hv.w_pos
          (hob.elim (fun h => Or.inr (h.trans (Nat.le_add_right _ _)))
            fun h => Or.inl ((hstep (hv.hcnt_nb ▸ hb_lt)).trans h)),
          readBitsAt_congr hv.w_pos hoff hst₁]
        exact hout off w' hoff hob⟩
  dsimp only [bucketLoadCard]
  rw [Finset.range_add_one, Finset.filter_insert]
  rcases eq_or_ne j b with rfl | hjb
  · rw [ite_eq_left rfl, Finset.card_insert_of_notMem (by simp [Finset.mem_filter])]
    exact readBitsAt_writeBitsAt_self _ _ _ _ _ (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt
      (((Finset.card_filter_le _ _).trans (Finset.card_range k).le).trans_lt hk)) hv.hcnt_len)
  · rw [ite_eq_right hjb.symm, readBitsAt_writeBitsAt_of_disjoint hv.w_pos
      (Or.symm ((lt_or_gt_of_ne hjb).imp hstep hstep)),
      readBitsAt_congr hv.w_pos (hcnt_bd j hj).1 hst₁]
    exact hcnt j hj

private theorem innerRouterCntLoop_spec {P : TreeSchedule} {ℓ w totalBits rtSeedBitOff clmulBase
    scratchBase n_clmul : ℕ} {e : NodeSeedCheckEnv} {s₀ : Memory.State}
    (hv : InnerCntValid P ℓ w totalBits rtSeedBitOff clmulBase scratchBase n_clmul e s₀)
    (hwf₀ : Memory.WellFormed w s₀) (hzero : ∀ b < 2 ^ P.branchBits ℓ,
      readBitsAt e.streamBase (e.cnt.cntBitOff + b * e.cnt.cntBits) e.cnt.cntBits w s₀.mem = 0) :
    iterationSafe innerRouterCntStepProg InnerRouterCntStepPre w e e.rs.len 0 s₀ ∧
    Memory.FramedTriple w s₀ (innerRouterCntLoopProg ((e, 0), e.rs.len))
      (e.rs.len * (routerRoundCostBound P ℓ n_clmul + 8))
      (routerScratchSet w e.rp ∪ Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w))
      fun _ s' => s'.frontier = s₀.frontier ∧ Memory.WellFormed w s' ∧
      InnerCntValid P ℓ w totalBits rtSeedBitOff clmulBase scratchBase n_clmul e s' ∧
      (∀ b < 2 ^ P.branchBits ℓ, readBitsAt e.streamBase (e.cnt.cntBitOff + b * e.cnt.cntBits)
        e.cnt.cntBits w s'.mem = bucketLoadCard P hv.h1ℓ w e.streamBase rtSeedBitOff n_clmul
        e.rs.keysBase hv.hsL s₀.mem e.rs.len b) ∧ ∀ off width, off < totalBits →
      cntDisjoint e.cnt off width → readBitsAt e.streamBase off width w s'.mem =
        readBitsAt e.streamBase off width w s₀.mem := by
  obtain ⟨_, hcl_r, _⟩ := routerScratch_disjoint_of_ready hv.hr hv.hℓ_lt
  have htr {s'} (hmod : Memory.Modifies (routerScratchSet w e.rp ∪
      Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) s₀ s') :=
    hv.transport hmod.1 fun _ ha1 ha2 => hmod.mem_eq_of_not_mem (lt_of_lt_of_le ha2 hv.hr.hfr_cl)
      (Set.disjoint_right.mp (Set.disjoint_union_left.mpr ⟨hv.hrp ▸ hcl_r, hv.hdisj_st_cl⟩)
        ⟨ha1, ha2⟩)
  refine (Memory.FramedTriple.iterate (fun k cur s => cur = k ∧ s.frontier = s₀.frontier ∧
      Memory.WellFormed w s ∧ (∀ b < 2 ^ P.branchBits ℓ,
        readBitsAt e.streamBase (e.cnt.cntBitOff + b * e.cnt.cntBits) e.cnt.cntBits w s.mem =
          bucketLoadCard P hv.h1ℓ w e.streamBase rtSeedBitOff n_clmul e.rs.keysBase hv.hsL
            s₀.mem k b) ∧
      ∀ off width, off < totalBits → cntDisjoint e.cnt off width →
        readBitsAt e.streamBase off width w s.mem = readBitsAt e.streamBase off width w s₀.mem)
    ⟨rfl, rfl, hwf₀, fun b hb => (hzero b hb).trans
      (by simp [bucketLoadCard]), fun _ _ _ _ => rfl⟩
    (fun k hk cur s ⟨hcur, hfr, hwf, hcnt, hout⟩ hmod => by
      subst cur
      refine ⟨⟨P, ℓ, totalBits, rtSeedBitOff, clmulBase, scratchBase, n_clmul, htr hmod, hk,
        fun b hb => (hv.hcnt_sb ▸ hcnt b hb) ▸
          (Finset.card_filter_le _ _).trans (Finset.card_range k).le⟩,
        (innerRouterCntStep_ft (htr hmod) hwf hk
          (hv.hrs_keyBits ▸ readPacked_of_modifies hv.w_pos hv.hw_rs hv.hkeys_fr hmod
            (Set.disjoint_union_left.mpr ⟨hv.hdisj_rt_rs.symm, hv.hdisj_st_rs.symm⟩) hk)
          (fun pos hp1 hp2 => hout pos 1 (lt_of_lt_of_le hp2 hv.hrt_bd)
            (hv.hdisj_rt_cnt.imp (fun h => (Nat.succ_le_of_lt hp2).trans h) (Nat.le_trans · hp1)))
          hcnt hout).mono le_rfl fun _ _ ⟨hc, hf, hw, hcn, ho⟩ => ⟨hc, hf.trans hfr, hw, hcn, ho⟩⟩)
    fun _ s ⟨_, hfr, hwf, hcnt, hout⟩ hmod => ⟨hfr, hwf, htr hmod, hcnt, hout⟩).imp id
    fun h => h.mono (Nat.mul_comm _ _).le fun _ _ h => h

private def CheckInnerBucketsPre (w : ℕ) (e : NodeSeedCheckEnv) (s : Memory.State) : Prop :=
  ∃ P ℓ totalBits rtSeedBitOff clmulBase scratchBase n_clmul,
    InnerCntValid P ℓ w totalBits rtSeedBitOff clmulBase scratchBase n_clmul e s

private theorem checkInnerBuckets_ft {P : TreeSchedule} {ℓ w totalBits rtSeedBitOff clmulBase
    scratchBase n_clmul : ℕ} {e : NodeSeedCheckEnv} {s₀ : Memory.State}
    (hv : InnerCntValid P ℓ w totalBits rtSeedBitOff clmulBase scratchBase n_clmul e s₀)
    (hwf₀ : Memory.WellFormed w s₀) :
    (ZeroBucketLoopPre w ((e.cnt, 0), e.cnt.numBuckets) s₀ ∧
      iterationSafe innerRouterCntStepProg InnerRouterCntStepPre w e e.rs.len 0
        ((Memory.spec 0).clientState s₀ (zeroBucketLoopProg ((e.cnt, 0), e.cnt.numBuckets))) ∧
      CheckBucketLoopPre w ((⟨e.cnt, e.nLowNext, e.nHighNext⟩, (0, 1)), e.cnt.numBuckets)
        ((Memory.spec 0).clientState
          ((Memory.spec 0).clientState s₀ (zeroBucketLoopProg ((e.cnt, 0), e.cnt.numBuckets)))
          (innerRouterCntLoopProg ((e, 0), e.rs.len)))) ∧
    Memory.FramedTriple w s₀ (checkInnerBucketsProg e)
      (6 * 2 ^ P.branchBits ℓ + e.rs.len * (routerRoundCostBound P ℓ n_clmul + 8))
      (routerScratchSet w e.rp ∪ Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w))
      fun ok s' => s'.frontier = s₀.frontier ∧ Memory.WellFormed w s' ∧
        SeedEvalReady P w totalBits e.streamBase clmulBase scratchBase n_clmul s' ∧
        (ok = 0 ∨ ok = 1) ∧ (ok = 1 ↔ ∀ b < 2 ^ P.branchBits ℓ,
          e.nLowNext ≤ bucketLoadCard P hv.h1ℓ w e.streamBase rtSeedBitOff n_clmul e.rs.keysBase
            hv.hsL s₀.mem e.rs.len b ∧ bucketLoadCard P hv.h1ℓ w e.streamBase rtSeedBitOff n_clmul
            e.rs.keysBase hv.hsL s₀.mem e.rs.len b ≤ e.nHighNext) ∧
        ∀ off width, off < totalBits → cntDisjoint e.cnt off width →
          readBitsAt e.streamBase off width w s'.mem =
            readBitsAt e.streamBase off width w s₀.mem := by
  have hz := zeroBucketLoop_spec hv.hcnt_valid hwf₀
  obtain ⟨_, s₁, _, hs1_eq, hz_eq_ft, hmod_z, hfr₁, hwf₁, hzero₁, hout₁⟩ := hz.2.exists_eq
  have hv₁ := hv.transport hfr₁.ge fun _ ha1 ha2 => (hv.hcnt_sb ▸ hmod_z).mem_eq_of_not_mem
    (lt_of_lt_of_le ha2 hv.hr.hfr_cl) (Set.disjoint_right.mp hv.hdisj_st_cl ⟨ha1, ha2⟩)
  have hrt_eq := hv₁.extractRouterSeed_eq fun pos hp1 hp2 => hv.hcnt_sb ▸ hout₁ pos 1
    (hv.hdisj_rt_cnt.imp (fun h => (Nat.succ_le_of_lt hp2).trans h) (Nat.le_trans · hp1))
  have hc := innerRouterCntLoop_spec hv₁ hwf₁ fun b hb =>
    hv.hcnt_sb ▸ hzero₁ b (hv.hcnt_nb.symm ▸ hb)
  obtain ⟨_, s₂, _, hs2_eq, hc_eq_ft, _, hfr₂, hwf₂, hv₂, hcnt₂, hout₂⟩ := hc.2.exists_eq
  obtain ⟨hb_s, hb_ft⟩ := checkBucketRangeLoop_spec
    (r := ⟨e.cnt, e.nLowNext, e.nHighNext⟩) hv₂.hcnt_valid
  have hload (b : ℕ) : bucketLoadCard P hv.h1ℓ w e.streamBase rtSeedBitOff n_clmul e.rs.keysBase
      hv.hsL s₁.mem e.rs.len b = bucketLoadCard P hv.h1ℓ w e.streamBase rtSeedBitOff n_clmul
      e.rs.keysBase hv.hsL s₀.mem e.rs.len b :=
    congrArg Finset.card (Finset.filter_congr fun i hi => by
      simp only [routerBucketAt, hv.hrs_keyBits ▸ readPacked_of_modifies hv.w_pos hv.hw_rs
        hv.hkeys_fr (hv.hcnt_sb ▸ hmod_z) hv.hdisj_st_rs.symm (Finset.mem_range.mp hi), hrt_eq])
  refine ⟨⟨hz.1, hs1_eq ▸ hc.1, hs1_eq ▸ hs2_eq ▸ hb_s⟩, ?_⟩
  refine (hz_eq_ft.call_eq (hv.hcnt_sb ▸ Set.subset_union_right)
    (hc_eq_ft.call_eq (c₂ := 2 * e.cnt.numBuckets + 0) Set.Subset.rfl ?_)).mono (by
    rw [hv.hcnt_nb]
    omega) fun _ _ h => h
  refine (hb_ft.call (c₂ := 0) Set.Subset.rfl fun _ _ ⟨hs3, h01, hiff⟩ _ => hs3 ▸ FramedTriple.pure
    ⟨hfr₂.trans hfr₁, hwf₂, hv₂.hr, h01, ?_, fun off width hoff hob =>
      (hout₂ off width hoff hob).trans (hv.hcnt_sb ▸ hout₁ off width hob)⟩).frame_mono
    (Set.empty_subset _)
  rw [hiff, hv.hcnt_sb, hv.hcnt_nb]
  exact forall₂_congr fun b hb => by
    dsimp only
    rw [hcnt₂ b hb, hload b]

private theorem realizes_checkInnerBuckets : Realizes .exact checkInnerBucketsProg
    (WordEncoding.encode (α := NodeSeedCheckEnv)) (WordEncoding.encode (α := ℕ))
    CheckInnerBucketsPre (fun _ _ => 0) := by
  let wNb : Wire (fun e : NodeSeedCheckEnv => e.cnt.numBuckets) :=
    wireCoord 44 encNodeSeedCheckEnv_coord_44
  let wR : Wire (fun e : NodeSeedCheckEnv => (⟨e.cnt, e.nLowNext, e.nHighNext⟩ : BucketRangeEnv)) :=
    let w := (wCnt.prod (wireCoord 55 encNodeSeedCheckEnv_coord_55)).prod
      (wireCoord 56 encNodeSeedCheckEnv_coord_56)
    ⟨w.ix, w.encode_eq⟩
  exact (((Wire.bindConst 0 (((wCnt.liftFst.prod Wire.snd).prod wNb.liftFst).realizes
      realizes_zeroBucketLoop)).bind₀
    (((Wire.fst (β := ℕ)).realizes
      (realizes_loop_from_zero realizes_innerRouterCntStep fun _ _ => by
        prog_cost [innerRouterCntStepProg, memoryCost_readPackedGen])).bind₀
      (Wire.bindConst 0 (Wire.bindConst 1 ((((wR.liftFst.liftFst.liftFst.liftFst.prod
        (Wire.fst.projSnd.prod Wire.snd)).prod wNb.liftFst.liftFst.liftFst.liftFst).realizes
        realizes_checkBucketRangeLoop).bind₀ Wire.snd.projSnd.pureWire))))).congr
    fun _ => rfl).consequence
    (fun w _ _ _ hmem ⟨_, _, _, _, _, _, _, hv⟩ =>
      let ⟨⟨hz, hc, hb⟩, _⟩ := checkInnerBuckets_ft hv hmem
      ⟨⟨Nat.two_pow_pos w, hz⟩, hc, Nat.two_pow_pos w, Nat.one_lt_two_pow hv.w_pos.ne', hb,
        trivial⟩)
    fun _ _ => le_rfl

/-! ## Section 4: Top-Level `realizes_checkNodeSeed`, `checkNodeSeed_spec`, and Witness -/

private abbrev rsPairs (e : NodeSeedCheckEnv) (w : ℕ) (m : ℕ → ℕ) : List (ℕ × ℕ) :=
  extractPairs e.rs.keysBase e.rs.valsBase e.rs.keyBits e.rs.valBits w e.rs.len m

private theorem checkNodeSeed_prep {P : TreeSchedule} {ℓ w totalBits nodeBitOff clmulBase
    scratchBase n_clmul : ℕ} {e : NodeSeedCheckEnv} {s₀ : Memory.State}
    (hv : NodeSeedCheckValid P ℓ w totalBits nodeBitOff clmulBase scratchBase n_clmul e s₀)
    (hwf₀ : Memory.WellFormed w s₀) :
    iterationSafe fillIdArrStepProg FillIdArrStepPre w e e.rs.len 0 s₀ ∧
    Memory.FramedTriple w s₀ (do
        let _ ← fillIdArrLoopProg ((e, 0), e.rs.len)
        radixSortEvenProg e.rs 2
        hasAdjDupProg ⟨e.rs.keysBase, e.rs.len, e.rs.keyBits, e.rs.w⟩)
      (e.rs.len * (idCompressorCostBound P ℓ n_clmul + 114) +
        4 * e.rs.cntWords + 24 * 2 ^ e.rs.radBits) (triScratchSet w e.tp ∪ e.rs.workReg)
      fun dup s₂ => s₂.frontier = s₀.frontier ∧ Memory.WellFormed w s₂ ∧
        NodeSeedCheckValid P ℓ w totalBits nodeBitOff clmulBase scratchBase n_clmul e s₂ ∧
        (∀ a, e.streamBase ≤ a → a < e.streamBase + packedWords totalBits 1 w →
          s₂.mem a = s₀.mem a) ∧
        ∃ s₁, s₁ = (Memory.spec 0).clientState s₀ (fillIdArrLoopProg ((e, 0), e.rs.len)) ∧
        RadixSortValid w e.rs s₁ ∧ KeyArrayValid w ⟨e.rs.keysBase, e.rs.len, e.rs.keyBits, e.rs.w⟩
          ((Memory.spec 0).clientState s₁ (radixSortEvenProg e.rs 2)) ∧
        (rsPairs e w s₂.mem).Perm (rsPairs e w s₁.mem) ∧ (rsPairs e w s₂.mem).Pairwise (·.1 ≤ ·.1) ∧
        (((rsPairs e w s₂.mem).map Prod.fst).Pairwise (· ≤ ·) → (dup = 0 ↔
          ((rsPairs e w s₂.mem).map Prod.fst).Nodup)) ∧
        (∀ i < e.rs.len, readPacked e.rs.keysBase (P.idBits ℓ) w s₁.mem i = fillIdAt P ℓ w
          e.streamBase nodeBitOff n_clmul e.itemsBitOff e.itemStride e.xRRelOff e.xRBits
          s₀.mem i) := by
  obtain ⟨hf_s, hf_ft⟩ := fillIdArrLoop_spec hv hwf₀
  obtain ⟨_, s₁, _, hs1_eq, hf_eq_ft, hmod_f, hfr₁, hwf₁, hv₁, hf_ids⟩ := hf_ft.exists_eq
  obtain ⟨_, s₂, _, hs2_eq, hs_eq_ft, hmod_s, ⟨hfr₂, hwf₂⟩, _, hs_perm, hs_pw⟩ :=
    (radixSortEvenProg_framedTriple hwf₁ hv₁.hrad (hp := 2)
      (Nat.mul_assoc 2 2 _ ▸ hv₁.hrs_cov)).exists_eq
  have hv₂ := hv₁.transport_of_modifies hmod_s hv.hdisj_cl_rs hv.hdisj_st_rs
  have hka₂ : KeyArrayValid w ⟨e.rs.keysBase, e.rs.len, e.rs.keyBits, e.rs.w⟩ s₂ :=
    ⟨hv₂.hrad.w_eq, hv₂.w_pos, hv₂.hrad.keyBits_le, hv₂.fit_len, hv₂.hrad.bounds.1⟩
  obtain ⟨hS_st, _⟩ := triKeys_disjoint_of_valid hv
  refine ⟨hf_s, ?_⟩
  refine (hf_eq_ft.call_eq (Set.union_subset Set.subset_union_left
    ((keysReg_sub_workReg e).trans Set.subset_union_right))
    (hs_eq_ft.call_eq Set.subset_union_right
      (((hasAdjDupProg_framedTriple hka₂).frame_mono (Set.empty_subset _)).mono
        le_rfl ?_))).mono (by
      simp only [Nat.mul_add]
      omega) fun _ _ h => h
  rintro _ _ ⟨hs3, _, _, hdup_iff⟩
  exact hs3 ▸ ⟨hfr₂.trans hfr₁, hwf₂, hv₂, fun _ ha1 ha2 => (hmod_s.mem_eq_of_not_mem (hfr₁.symm ▸
    lt_of_lt_of_le ha2 hv.hr.hfr_st) (Set.disjoint_right.mp hv.hdisj_st_rs ⟨ha1, ha2⟩)).trans
    (hmod_f.mem_eq_of_not_mem (lt_of_lt_of_le ha2 hv.hr.hfr_st)
      (Set.disjoint_right.mp hS_st ⟨ha1, ha2⟩)),
    s₁, hs1_eq.symm, hv₁.hrad, hs2_eq.symm ▸ hka₂, hs_perm, hs_pw,
    by simpa only [extractPairs, List.map_map, Function.comp_def] using hdup_iff, hf_ids⟩

/-- Parameter-free `Realizes .exact` (`work = 0`) certificate for `checkNodeSeedGenProg`. -/
theorem realizes_checkNodeSeed : Realizes .exact checkNodeSeedGenProg
    (WordEncoding.encode (α := NodeSeedCheckEnv)) (WordEncoding.encode (α := ℕ))
    CheckNodeSeedPre (fun _ _ => 0) := by
  let wKey : Wire (fun e : NodeSeedCheckEnv =>
      (⟨e.rs.keysBase, e.rs.len, e.rs.keyBits, e.rs.w⟩ : KeyArrayEnv)) :=
    let w := (((wireCoord 10 encNodeSeedCheckEnv_coord_10).prod
      (wireCoord 16 encNodeSeedCheckEnv_coord_16)).prod
      (wireCoord 17 encNodeSeedCheckEnv_coord_17)).prod (wireCoord 21 encNodeSeedCheckEnv_coord_21)
    ⟨w.ix, w.encode_eq⟩
  refine (((realizes_loop_from_zero realizes_fillIdArrStep fun _ _ => by
      prog_cost [fillIdArrStepProg, memoryCost_readBitsAtGenProg]).bind₀
    ((Wire.appConst wRs.liftFst 2 realizes_radixSortEvenProg).bind₀
      ((wKey.liftFst.liftFst.realizes realizes_hasAdjDupProg).bind₀
        (Wire.branchEqConst (Wire.snd : Wire (Prod.snd : ((NodeSeedCheckEnv × ℕ) × Unit) × ℕ → ℕ)) 0
          (Wire.branchEqConst (wireCoord (f := fun e => e.isInner) 47
            encNodeSeedCheckEnv_coord_47).liftFst.liftFst.liftFst 1
            (Wire.fst.liftFst.liftFst.realizes realizes_checkInnerBuckets) (Wire.pureConst 1))
          (Wire.pureConst 0))))).congr fun _ => rfl).consequence ?_ fun _ _ => le_rfl
  rintro w e s _ hmem ⟨P, ℓ, totalBits, nodeBitOff, clmulBase, scratchBase, n_clmul, hv⟩
  obtain ⟨hf_s, hft_pre⟩ := checkNodeSeed_prep hv hmem
  obtain ⟨_, s₂, _, hs2_eq, _, _, _, _, hv₂, _, s₁, hs1_eq, hrad₁, hka₂, _⟩ := hft_pre.exists_eq
  have h1 := Nat.one_lt_two_pow hv.w_pos.ne'
  have hfit4 : Fits w (4 * e.rs.radBits) := by
    have hw4 : 4 ≤ w := by
      by_contra hlt
      obtain ⟨rfl, hcb⟩ : w = 3 ∧ clmulChunkBits n_clmul = 1 :=
        have := clmulChunkBits_pos n_clmul
        have := hv.hr.h2bTri_lt
        ⟨by omega, by omega⟩
      obtain ⟨_, hfr_sc, hcl_sc, _⟩ := hv.hr.hid_tri_ready ℓ hv.h1ℓ hv.hℓd
      have h4 : 4 ≤ packedWords (6 * effHalfLimbs n_clmul
          (trinomialStep (P.idCompRightUniv ℓ) (P.idBits ℓ)))
          (effChunkBits n_clmul (trinomialStep (P.idCompRightUniv ℓ) (P.idBits ℓ))) 3 :=
        (by decide : 4 ≤ packedWords (6 * 1) 1 3).trans (packedWords_mono
          (Nat.mul_le_mul_left 6 (effHalfLimbs_pos _ _)) (effChunkBits_pos _ _))
      have hcl_fr := hv.hr.hfr_cl
      rw [hcb, show packedWords (2 ^ (2 * 1)) (2 * 1) 3 = 5 by decide] at hcl_sc hcl_fr
      exact Nat.not_lt.mpr ((by decide : 8 ≤ 5 + 4).trans (hcl_sc.elim
        (fun h => (Nat.add_le_add ((Nat.le_add_left 5 clmulBase).trans h) h4).trans hfr_sc)
        fun h => (Nat.add_le_add_right ((Nat.le_add_left 4 scratchBase).trans
          ((Nat.add_le_add_left h4 scratchBase).trans h)) 5).trans hcl_fr)) hmem.frontier_fits
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hw4
    have := Nat.lt_two_pow_self (n := k)
    have := Nat.one_le_two_pow (n := k)
    have := hv.hrad.radBits_lt
    rw [Fits, Nat.pow_add]
    omega
  refine ⟨hf_s, ⟨(by decide : 2 < 2 ^ 3).trans_le (Nat.pow_le_pow_right two_pos (Nat.succ_le_of_lt
    ((Nat.mul_le_mul_left 2 (clmulChunkBits_pos n_clmul)).trans_lt hv.hr.h2bTri_lt))),
    hs1_eq ▸ hrad₁, Nat.mul_assoc 2 2 _ ▸ hfit4⟩, hs1_eq ▸ hka₂, Nat.two_pow_pos w, ?_⟩
  split_ifs with hdup hin
  · have hlt : ℓ < P.depth := lt_of_not_ge fun hge =>
      zero_ne_one ((hv.hisInner.trans (ite_eq_right (not_lt.mpr hge))).symm.trans hin)
    rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind] at hs2_eq
    exact ⟨h1, hs2_eq ▸
      ⟨P, ℓ, totalBits, _, clmulBase, scratchBase, n_clmul, hv₂.toInnerCntValid hlt⟩⟩
  · exact ⟨h1, h1⟩
  · exact Nat.two_pow_pos w

private theorem checkNodeSeed_good_inner {P : TreeSchedule} {m w streamBase rtOff n_clmul keysBase
    len : ℕ} (hsL : P.branchBits (m + 1) ≤ P.idBits (m + 1)) {m₂ : ℕ → ℕ}
    {rtS : P.RouterSeed (m + 1)}
    (hrt : extractRouterSeed P (m + 1) streamBase rtOff n_clmul w m₂ = rtS)
    {ids : List ℕ} (hlen : ids.length = len) (hnd : ids.Nodup)
    (hget : ∀ {i} (hi : i < len), ids[i]'(hi.trans_eq hlen.symm) =
      readPacked keysBase (P.idBits (m + 1)) w m₂ i)
    {S_id : Finset (Fin (2 ^ P.idBits (m + 1)))}
    (hmem : ∀ u : Fin (2 ^ P.idBits (m + 1)), u ∈ S_id ↔ u.val ∈ ids)
    (b : Fin (2 ^ P.branchBits (m + 1))) :
    bucketLoadCard P (Nat.succ_pos m) w streamBase rtOff n_clmul keysBase hsL m₂ len b.val =
      FeistelPerm.bucketLoad (P.routerRound (m + 1) rtS)
        (S_id.map (FeistelPerm.bitDomainEquiv hsL).toEmbedding) b := by
  let f (i : ℕ) : Fin (2 ^ P.idBits (m + 1)) :=
    ⟨readPacked keysBase (P.idBits (m + 1)) w m₂ i, readPacked_lt _ _ _ _ _⟩
  have hhead (u : Fin (2 ^ P.idBits (m + 1))) :
      (FeistelPerm.feistelHead (P.routerRound (m + 1) rtS) (FeistelPerm.bitDomainEquiv hsL u)).val =
        u.val % 2 ^ P.branchBits (m + 1) ^^^ (P.routerRound (m + 1) rtS
          ⟨u.val / 2 ^ P.branchBits (m + 1), routerZ_lt P (Nat.succ_pos m) hsL u.isLt⟩).val := by
    refine (FeistelPerm.val_feistelHead (P.routerRound (m + 1) rtS) _).trans ?_
    dsimp only [FeistelPerm.bitDomainEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast]
    rw [FeistelPerm.val_mixedDomainEquiv_fst]
    exact congrArg (fun z => _ ^^^ (P.routerRound (m + 1) rtS z).val)
      (Fin.ext (FeistelPerm.val_mixedDomainEquiv_snd _ _ _))
  have hr {i} (h : i ∈ (Finset.range len).filter fun i =>
      routerBucketAt P (Nat.succ_pos m) w streamBase rtOff n_clmul keysBase hsL m₂ i = b.val) :=
    Finset.mem_range.mp (Finset.mem_filter.mp h).1
  refine Finset.card_bij (fun i _ => FeistelPerm.bitDomainEquiv hsL (f i))
    (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨_, (hmem _).mpr
      (List.mem_iff_getElem.mpr ⟨i, (hr hi).trans_eq hlen.symm, hget (hr hi)⟩), rfl⟩,
      Fin.ext ((hhead _).trans (by
        simpa only [f, routerBucketAt, hrt] using (Finset.mem_filter.mp hi).2))⟩)
    (fun i₁ hi₁ i₂ hi₂ heq => Fin.val_eq_of_eq (List.nodup_iff_injective_getElem.mp hnd
      (a₁ := ⟨i₁, (hr hi₁).trans_eq hlen.symm⟩) (a₂ := ⟨i₂, (hr hi₂).trans_eq hlen.symm⟩)
      ((hget (hr hi₁)).trans
        ((congrArg Fin.val ((FeistelPerm.bitDomainEquiv hsL).injective heq)).trans
          (hget (hr hi₂)).symm)))) fun p hp => ?_
  obtain ⟨u, huS, rfl⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hp).1
  obtain ⟨i, hi_len, hgi⟩ := List.mem_iff_getElem.mp ((hmem u).mp huS)
  have hu_eq : u = f i := Fin.ext (hgi.symm.trans (hget (hi_len.trans_eq hlen)))
  subst hu_eq
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hi_len.trans_eq hlen), by
    simpa only [f, routerBucketAt, hrt] using (hhead _).symm.trans
      (congrArg Fin.val (Finset.mem_filter.mp hp).2)⟩, rfl⟩

/-- Full functional, cost, safety, and frame specification of `checkNodeSeedGenProg` at every
level `1 ≤ m + 1 ≤ depth`. -/
theorem checkNodeSeed_spec {P : TreeSchedule} {m w totalBits nodeBitOff clmulBase scratchBase
    n_clmul : ℕ} {e : NodeSeedCheckEnv} {s₀ : Memory.State}
    (hv : NodeSeedCheckValid P (m + 1) w totalBits nodeBitOff clmulBase scratchBase n_clmul e s₀)
    (hwf₀ : Memory.WellFormed w s₀)
    (items : Fin e.rs.len → P.PrimId (m + 1)) (hinj : Function.Injective items)
    (hitems_rep : ∀ i : Fin e.rs.len,
      readBitsAt e.streamBase (e.itemsBitOff + i.val * e.itemStride)
        (P.idBits (m + 1)) w s₀.mem = (items i).1.val ∧
      readBitsAt e.streamBase (e.itemsBitOff + i.val * e.itemStride + e.xRRelOff)
        e.xRBits w s₀.mem = (items i).2.val) :
    let S : Set ℕ := triScratchSet w e.tp ∪ e.rs.workReg ∪ if m + 1 < P.depth then
      routerScratchSet w e.rp ∪ Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)
      else ∅
    CheckNodeSeedPre w e s₀ ∧ Memory.FramedTriple w s₀ (checkNodeSeedGenProg e)
      (checkNodeSeedCost P (m + 1) n_clmul e) S fun res s' => s'.frontier = s₀.frontier ∧
      Memory.WellFormed w s' ∧
      SeedEvalReady P w totalBits e.streamBase clmulBase scratchBase n_clmul s' ∧
      (res = 0 ∨ res = 1) ∧ (res = 1 ↔ P.IsGoodNodeSeed (m + 1)
        (extractNodeSeed P (m + 1) e.streamBase nodeBitOff n_clmul w s₀.mem)
        (Finset.univ.image items)) ∧
      (m + 1 < P.depth → ∀ off width, off < totalBits → (off + width ≤ e.cnt.cntBitOff ∨
          e.cnt.cntBitOff + e.cnt.numBuckets * e.cnt.cntBits ≤ off) →
        readBitsAt e.streamBase off width w s'.mem =
          readBitsAt e.streamBase off width w s₀.mem) := by
  intro S
  obtain ⟨_, hft_pre⟩ := checkNodeSeed_prep hv hwf₀
  refine ⟨⟨P, m + 1, totalBits, nodeBitOff, clmulBase, scratchBase, n_clmul, hv⟩, ?_⟩
  rw [← bind_assoc] at hft_pre
  rw [checkNodeSeedGenProg, checkNodeSeedCost, ← bind_assoc, ← bind_assoc]
  refine hft_pre.call Set.subset_union_left
    fun dup s₂ ⟨hfr₂, hwf₂, hv₂, hs2_st, s₁, _, _, _, hperm, hpw, hdup_iff, hf_ids⟩ _ => ?_
  let idS := extractIdSeed P (m + 1) e.streamBase nodeBitOff n_clmul w s₀.mem
  have hnd_iff := hdup_iff (hpw.map Prod.fst fun _ _ h => h)
  have hxs : (rsPairs e w s₁.mem).map Prod.fst = (List.finRange e.rs.len).map fun i =>
      (FeistelPerm.idCompressorHead _ _ idS (items i)).val := List.ext_getElem
    (by simp [rsPairs, extractPairs]) fun i hi _ => by
      have hi_lt : i < e.rs.len := by simpa [rsPairs, extractPairs] using hi
      simp [rsPairs, extractPairs, hv.hrs_keyBits, hf_ids i hi_lt, fillIdAt,
        (hitems_rep ⟨i, hi_lt⟩).1, (hitems_rep ⟨i, hi_lt⟩).2, idS]
  have hinj_iff : dup = 0 ↔ Set.InjOn (FeistelPerm.idCompressorHead _ _ idS)
      (Finset.univ.image items : Set _) := by
    rw [hnd_iff, (hperm.map Prod.fst).nodup_iff, hxs,
      List.nodup_map_iff_inj_on (List.nodup_finRange e.rs.len)]
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.InjOn, Set.mem_range,
      forall_exists_index, forall_apply_eq_imp_iff, List.mem_finRange, true_implies]
    exact ⟨fun h a b hab => congrArg items (h a b (congrArg Fin.val hab)),
      fun h a b hab => hinj (h a b (Fin.ext hab))⟩
  by_cases hdup0 : dup = 0
  · rw [ite_eq_left hdup0]
    by_cases hlt : m + 1 < P.depth
    · rw [ite_eq_left (hv.hisInner.trans (ite_eq_left hlt)), ite_eq_left hlt]
      have hiv := hv₂.toInnerCntValid hlt
      refine ((checkInnerBuckets_ft hiv hwf₂).2.frame_mono
        (by simpa only [S, ite_eq_left hlt] using Set.subset_union_right)).mono le_rfl
        fun res s' ⟨hfr', hwf', hrdy', h01, hcb_iff, hout'⟩ => ⟨hfr'.trans hfr₂, hwf', hrdy', h01,
          hcb_iff.trans ?_, fun _ off width hoff hob =>
            (hout' off width hoff hob).trans (readBitsAt_congr hv.w_pos hoff hs2_st)⟩
      have hbucket (b : Fin (2 ^ P.branchBits (m + 1))) := checkNodeSeed_good_inner
        (keysBase := e.rs.keysBase) (n_clmul := n_clmul)
        (S_id := (Finset.univ.image items).image (FeistelPerm.idCompressorHead _ _ idS)) hiv.hsL
        (extractRouterSeed_congr P hv.w_pos hiv.hrt_bd hs2_st)
        (by simp [rsPairs, extractPairs] : ((rsPairs e w s₂.mem).map Prod.fst).length = e.rs.len)
        (hnd_iff.mp hdup0) (fun _ => by simp [rsPairs, extractPairs, hv.hrs_keyBits]) (fun u => by
          rw [(hperm.map Prod.fst).mem_iff, hxs]
          simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_map, List.mem_finRange]
          exact ⟨fun ⟨_, ⟨i, rfl⟩, hu⟩ => ⟨i, congrArg Fin.val hu⟩,
            fun ⟨i, hu⟩ => ⟨items i, ⟨i, rfl⟩, Fin.ext hu⟩⟩) b
      rw [extractNodeSeed, dite_eq_left hlt, hv.hnl hlt, hv.hnh hlt]
      exact ⟨fun hload => ⟨hinj_iff.mp hdup0, fun b => (hbucket b ▸ hload b.val b.isLt :
          P.nLow (m + 2) ≤ _ ∧ _ ≤ P.nHigh (m + 2))⟩,
        fun ⟨_, hload⟩ b hb => (hbucket ⟨b, hb⟩).symm ▸ hload ⟨b, hb⟩⟩
    · rw [ite_eq_right ((hv.hisInner.trans (ite_eq_right hlt)).symm ▸ zero_ne_one)]
      exact (FramedTriple.pure ⟨hfr₂, hwf₂, hv₂.hr, Or.inr rfl, iff_of_true rfl (by
          rw [extractNodeSeed, dite_eq_right hlt]
          exact hinj_iff.mp hdup0), fun h => absurd h hlt⟩).mono (Nat.zero_le _) fun _ _ h => h
  · rw [ite_eq_right hdup0]
    refine (FramedTriple.pure ⟨hfr₂, hwf₂, hv₂.hr, Or.inl rfl, iff_of_false zero_ne_one fun hg =>
        mt hinj_iff.mpr hdup0 (by
          rw [extractNodeSeed] at hg
          split_ifs at hg
          exacts [hg.1, hg]),
      fun _ off width hoff _ => readBitsAt_congr hv.w_pos hoff hs2_st⟩).mono
      (Nat.zero_le _) fun _ _ h => h

private def sampleSched : TreeSchedule :=
  { univ := 8, valBound := 2, cap := 8, depth := 2, branchBits := fun _ => 1,
    nFloor := fun | 0 => 8 | 1 => 4 | _ => 2, delta := fun _ => 1,
    idBits := fun | 1 => 4 | _ => 2, quotOne := 2, epsInv := 12, alphaInv := 2,
    val_pos := by decide, two_le_cap := by decide, two_le_depth := by decide,
    quotOne_pos := by decide, nFloor_zero := rfl, root_cap_le := by decide,
    univ_le_padded := by decide,
    inner_cap_le := fun _ h1 h2 => absurd (h1.trans_lt h2) (Nat.lt_irrefl 2),
    branchBits_pos := fun _ _ => le_rfl,
    nFloor_pos := fun
      | 0, _ | 1, _ | 2, _ => by decide
      | _ + 3, h => absurd h (Nat.not_le.mpr (Nat.le_add_left 3 _)),
    delta_lt_nFloor := fun
      | 0, _, _ | 1, _, _ | 2, _, _ => by decide
      | _ + 3, _, h => absurd h (Nat.not_le.mpr (Nat.le_add_left 3 _)),
    nFloor_step_le := fun
      | 0, _ | 1, _ => by decide
      | _ + 2, h => absurd h (Nat.not_lt.mpr (Nat.le_add_left 2 _)),
    idBits_step_le := fun
      | 0, h, _ => absurd h (by decide) | 1, _, _ => by decide
      | _ + 2, _, h => absurd h (Nat.not_lt.mpr (Nat.le_add_left 2 _)),
    nHigh_le_two_pow_idBits := fun
      | 0, h, _ => absurd h (by decide) | 1, _, _ | 2, _, _ => by decide
      | _ + 3, _, h => absurd h (Nat.not_le.mpr (Nat.le_add_left 3 _)) }

private theorem sample_tri_safe {U M : ℕ} (hU : U ≤ 32) (hM : M ≤ 4) :
    2 * 3 ^ trinomialStep U M ≤ 15 ∧ packedWords (6 * effHalfLimbs 1 (trinomialStep U M))
      (effChunkBits 1 (trinomialStep U M)) 64 ≤ 3 ∧ effHalfLimbs 1 (trinomialStep U M) ≤ 7 := by
  have ht : trinomialTargetBits U M ≤ 5 := max_le ((Nat.clog_le_iff_le_pow (by decide)).mpr
    (max_le hU (by decide))) (max_le (hM.trans (by decide)) (by decide))
  have hdeg : 2 * 3 ^ trinomialStep U M ≤ 15 :=
    (two_mul_three_pow_trinomialStepAux_le _).trans (Nat.mul_le_mul_left 3 (max_le ht (by decide)))
  have hm := effHalfLimbs_mul_effChunkBits 1 (trinomialStep U M)
  have h3 : 3 ^ trinomialStep U M ≤ 7 :=
    Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (a := 2) (hdeg.trans_lt (by decide)))
  refine ⟨hdeg, ?_, ((Nat.le_mul_of_pos_right _ (effChunkBits_pos _ _)).trans_eq hm).trans h3⟩
  rw [packedWords, Nat.mul_assoc, hm]
  exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le_sub_right
    (Nat.add_le_add_right (Nat.mul_le_mul_left 6 h3) 64) 1)) 2

private theorem sample_no_dt : ¬sampleSched.usesDoubleTabRouter 1 := by
  change ¬FeistelPerm.childRouterThreshold 12 2 ≤ sampleSched.nLow 1
  rw [show sampleSched.nLow 1 = 3 from rfl, FeistelPerm.childRouterThreshold_eq 12 2,
    FeistelPerm.childRouterChars_eq 12]
  exact fun hle => absurd ((Nat.pow_le_pow_right two_pos ((Nat.le_mul_of_pos_right _
    (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos _)))).trans
    (Nat.mul_le_mul_left _ (le_max_right _ _)))).trans hle) (by decide)

private theorem sample_nodeHash_le : sampleSched.nodeHashSeedBits 1 ≤ 512 := by
  have hhi : FeistelPerm.childRouterHalfInd (sampleSched.nHigh 1) ≤ 16 := by
    rw [FeistelPerm.childRouterHalfInd_eq]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 3 ((Nat.clog_le_iff_le_pow (by decide)).mpr
      (by decide : max (sampleSched.nHigh 1) 2 ≤ 2 ^ 4))) 4
  have hno : ¬FeistelPerm.childRouterThreshold sampleSched.epsInv sampleSched.alphaInv ≤
      sampleSched.nLow 1 := sample_no_dt
  rw [TreeSchedule.nodeHashSeedBits, ite_eq_right one_ne_zero, ite_eq_left (by decide),
    TreeSchedule.routerSeedBits, ite_eq_right hno, FeistelPerm.idCompressorSeedBits_eq]
  exact (Nat.add_le_add ((Nat.mul_le_mul (Nat.mul_le_mul_left 2 hhi)
      (sample_tri_safe (by decide : sampleSched.routerRightUniv 1 ≤ 32) (by decide)).1).trans
      (by decide : 2 * 16 * 15 ≤ 480)) ((Nat.mul_le_mul_left 2
      (sample_tri_safe (by decide : sampleSched.idCompRightUniv 1 ≤ 32) (by decide)).1).trans
      (by decide : 2 * 15 ≤ 30))).trans (by decide)

private def sampleRs : RadixSortEnv := ⟨200, 0, 210, 0, 220, 3, 1, 4, 0, 1, 1, 64⟩

private theorem sampleRs_valid {s₀ : Memory.State} (hfr : s₀.frontier = 512) :
    sampleRs.workReg ⊆ Set.Ico 200 223 ∧ RadixSortValid 64 sampleRs s₀ := by
  have hpk : packedWords 1 4 64 = 3 := rfl
  have hsub : sampleRs.workReg ⊆ Set.Ico 200 223 := by
    simp only [RadixSortEnv.workReg, RadixSortEnv.keysReg, RadixSortEnv.tmpKeysReg,
      RadixSortEnv.valsReg, RadixSortEnv.tmpValsReg, RadixSortEnv.cntReg, RadixSortEnv.reg,
      sampleRs, Nat.lt_irrefl, ite_false, hpk, Set.union_empty]
    exact Set.union_subset (Set.union_subset (Set.Ico_subset_Ico (by decide) (by decide))
      (Set.Ico_subset_Ico (by decide) (by decide))) (Set.Ico_subset_Ico (by decide) (by decide))
  refine ⟨hsub, rfl, by decide, by decide, by decide, by decide, by decide, rfl, fun _ ha =>
    (hsub ha).2.trans_le (hfr ▸ by decide), ?_⟩
  simp only [RadixSortEnv.keysReg, RadixSortEnv.tmpKeysReg, RadixSortEnv.valsReg,
    RadixSortEnv.tmpValsReg, RadixSortEnv.cntReg, RadixSortEnv.reg, sampleRs, Nat.lt_irrefl,
    ite_false, List.pairwise_cons, List.mem_cons, List.mem_nil_iff, false_implies, implies_true,
    forall_eq_or_imp, Set.empty_disjoint, Set.Ico_disjoint_Ico, List.Pairwise.nil, and_true, hpk]
  exact ⟨⟨by decide, (Set.empty_disjoint _).symm, (Set.empty_disjoint _).symm, by decide⟩,
    (Set.empty_disjoint _).symm, (Set.empty_disjoint _).symm, by decide⟩

private def sampleState : Memory.State := (Memory.spec 64).clientState ⟨fun _ => 0, 512⟩
  (initClmulTabGenProg (1, ClmulTabProg.clmulLayout 128 1 64))

private def sampleEnv : NodeSeedCheckEnv := ⟨mkIdTriParams sampleSched 1 64 0 0 128 135 1,
  sampleRs, mkRouterEvalParams sampleSched 1 64 0 (0 + FeistelPerm.idCompressorSeedBits
    (sampleSched.idBits 1) (sampleSched.idCompRightUniv 1)) 128 135 1, ⟨64, 0, 2048, 1, 2⟩,
  64, 0, 1, 1024, 8, 4, 4, 1, 1, 1, sampleSched.nLow 2, sampleSched.nHigh 2⟩

private example : ∃ (s₀ : Memory.State) (e : NodeSeedCheckEnv),
    NodeSeedCheckValid sampleSched 1 64 4096 0 128 135 1 e s₀ ∧ CheckNodeSeedPre 64 e s₀ ∧
    ((Memory.spec 0).clientResult s₀ (checkNodeSeedGenProg e) = 0 ∨
      (Memory.spec 0).clientResult s₀ (checkNodeSeedGenProg e) = 1) := by
  have hfit4k : Fits 64 4096 :=
    (by decide : 4096 < 2 ^ 13).trans_le (Nat.pow_le_pow_right two_pos (by decide))
  obtain ⟨hfr₀, hwf₀, htab₀⟩ := (initClmulTabGenProg_framedTriple (w := 64) (clmulBase := 128)
    (b_tri := 1) (s₀ := ⟨fun _ => 0, 512⟩) ⟨hfit4k.of_le (by decide), fun _ => Nat.two_pow_pos 64⟩
    (by decide)).post
  obtain ⟨hsub, hrad⟩ := sampleRs_valid hfr₀
  have htri {U M} (hU : U ≤ 32) (hM : M ≤ 4) : ScratchSafeAt 64 4096 0 128 135 1
      (effHalfLimbs 1 (trinomialStep U M)) (effChunkBits 1 (trinomialStep U M)) sampleState ∧
      Disjoint sampleEnv.rs.keysReg (Set.Ico 135 (135 + packedWords
        (6 * effHalfLimbs 1 (trinomialStep U M)) (effChunkBits 1 (trinomialStep U M)) 64)) :=
    let ⟨_, hpk, hhl⟩ := sample_tri_safe hU hM
    ⟨⟨hfit4k.of_le ((Nat.mul_le_mul_left 6 hhl).trans (by decide)),
      hfr₀ ▸ (Nat.add_le_add_left hpk 135).trans (by decide),
      Or.inl (by decide), Or.inl (by decide)⟩,
      (Set.Ico_disjoint_Ico.mpr ((min_le_right 223 _).trans ((Nat.add_le_add_left hpk 135).trans
        (by decide)))).mono_left ((keysReg_sub_workReg sampleEnv).trans hsub)⟩
  have htri_id1 := htri (by decide : sampleSched.idCompRightUniv 1 ≤ 32)
    (by decide : sampleSched.idBits 1 ≤ 4)
  have htri_rt1 := htri (by decide : sampleSched.routerRightUniv 1 ≤ 32)
    (by decide : sampleSched.branchBits 1 ≤ 4)
  have icoDisj {a b c d : ℕ} (h : b ≤ c) : Disjoint (Set.Ico a b) (Set.Ico c d) :=
    Set.Ico_disjoint_Ico.mpr (min_le_of_left_le (h.trans (le_max_right a c)))
  have hv : NodeSeedCheckValid sampleSched 1 64 4096 0 128 135 1 sampleEnv sampleState :=
    { hw_eq := rfl, h1ℓ := le_rfl, hℓd := by decide, hrs_keyBits := rfl, htp := rfl,
      hr := ⟨by decide, htab₀, hfit4k, hfr₀ ▸ (by decide : 0 + 66 ≤ 512),
        hfr₀ ▸ (by decide : 128 + 3 ≤ 512), by decide, hfit4k.of_le (by decide),
        (fun | 0, h, _ => absurd h (by decide) | 1, _, _ => htri_id1.1
             | 2, _, _ => (htri (by decide) (by decide)).1
             | _ + 3, _, h => absurd h (Nat.not_le.mpr (Nat.le_add_left 3 _))),
        (fun | 0, _, _ => (htri (by decide) (by decide)).1 | 1, _, _ => htri_rt1.1
             | _ + 2, h, _ => absurd h (Nat.not_lt.mpr (Nat.le_add_left 2 _)))⟩,
      hisInner := rfl, hxLBits := rfl, hxR_w := by decide, hxR_rel := by decide, hrad := hrad,
      hitems_bd := by decide, hrs_cov := by decide, hrp := fun _ => rfl, hcnt_sb := fun _ => rfl,
      hcnt_nb := fun _ => rfl, hcnt_len := fun _ => by decide, hbb := fun _ => rfl,
      hmb := fun _ => rfl, hnl := fun _ => rfl, hnh := fun _ => rfl,
      hdisj_cl_rs := (icoDisj (by decide : 128 + 3 ≤ 200)).symm.mono_left hsub,
      hdisj_st_rs := (icoDisj (by decide : 0 + 66 ≤ 200)).symm.mono_left hsub,
      hdisj_st_cl := fun _ => icoDisj (by decide : 0 + 66 ≤ 128),
      hdisj_tri_rs := htri_id1.2,
      hdisj_rt_rs := fun _ => by
        simpa only [routerScratchSet, mkRouterEvalParams, triScratchSet, sampleEnv,
          ite_eq_right sample_no_dt, ite_eq_right zero_ne_one] using htri_rt1.2,
      hitems_xR := fun _ _ => readBitsAt_lt _ _ 1 _ _,
      hseed_bd := (Nat.zero_add _).symm ▸ sample_nodeHash_le.trans (by decide),
      hcnt_valid := fun _ => ⟨rfl, le_rfl, by decide, hfit4k, by decide,
        hfr₀ ▸ (by decide : 0 + 66 ≤ 512)⟩,
      hdisj_rt_cnt := fun _ => Or.inl <| (Nat.zero_add _).symm ▸ by
        have h := sample_nodeHash_le
        rw [TreeSchedule.nodeHashSeedBits, ite_eq_right one_ne_zero, ite_eq_left (by decide),
          Nat.add_comm] at h
        exact h.trans (by decide) }
  have ⟨hpre, hft⟩ := checkNodeSeed_spec (m := 0) hv hwf₀
    (fun _ => (⟨readBitsAt 0 1024 4 64 sampleState.mem, readBitsAt_lt _ _ _ _ _⟩,
      ⟨readBitsAt 0 1028 1 64 sampleState.mem, readBitsAt_lt _ _ _ _ _⟩))
    (fun a b _ => (Fin.eq_zero a).trans (Fin.eq_zero b).symm) fun i => Fin.eq_zero i ▸ ⟨rfl, rfl⟩
  exact ⟨sampleState, sampleEnv, hv, hpre, clientResult_width 64 _ _ ▸ hft.post.2.2.2.1⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleCheck
end
