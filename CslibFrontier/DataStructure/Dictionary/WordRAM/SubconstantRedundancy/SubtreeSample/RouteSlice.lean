/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.BucketRank
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.ItemBuf
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.BuildTgt
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.ValidProg.Cost

/-!
# Inner-Node Child Routing and In-Place Slice Grouping (`routeNodeSliceGenProg`)

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024],
[arXiv:2310.20536v1, Section 5.5, Algorithm 4](https://arxiv.org/html/2310.20536v1#S5)).
Provides this formalization's parameter-free (`¬ReadsWidth`, `work = 0`, `O(memoryCost + 1)`
native instructions) in-place item-buffer routing pass for a single inner node `u` at level
`1 ≤ ℓ < P.depth`:

1. **Counter initialization (`zeroBucketLoopProg`)**: zeros the `2 ^ branchBits` bucket counters in
   `e.route.cnt`.
2. **Item routing & bucket counting**: traverses `[e.route.lo, e.route.lo + e.route.len)`,
   evaluating `idCompressorGenProg` and `routerRoundGenProg` to compute child offset `b`, updating
   record fields `(f0, f1, f2, f3) := (xL', xR', qCur, baseChild + b)` via `writeItemTupleGenProg`
   while leaving `(f4, f5)` and `done` unchanged, and incrementing `cnt[b]`.
3. **Exclusive prefix sum (`prefixSumLoopProg`)**: converts bucket counts into exclusive offsets.
4. **Target permutation & in-place reorder (`buildTgtPermLoopProg`, `cyclePermItemsGenProg`)**:
   writes `tgt[i] := (bucketRankPerm bkt i).val` and permutes the item slice in place so each
   child `b` occupies `[lo + bucketPrefix bkt b, lo + bucketPrefix bkt b + bucketCount bkt b)`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.RouteItemsEnv`,
  `encRouteItemsEnv`: `47`-word parameter record for inner-node item routing and `WordEncoding`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.RouteNodeSliceEnv`,
  `encRouteNodeSliceEnv`: `49`-word full single-node routing bundle and `WordEncoding`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.RouteNodeSlicePre`,
  `routeNodeSliceGenProg`: safety domain and parameter-free inner-node slice-routing program.

## Main results

* `realizes_routeNodeSliceGen`: parameter-free `Realizes .exact` (`work = 0`) certificate for
  `routeNodeSliceGenProg`.
* `routeNodeSlice_spec`: `Memory.FramedTriple` functional, `SeedEvalReady`-preserving, and
  bitstream-preserving specification for `routeNodeSliceGenProg e` (`cost ≤ 10 * numBuckets +`
  `len * (idCompressorCostBound + routerRoundCostBound + 184)`).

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
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleBase
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.StepCoordProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.TrinomialEvalProg
open Cslib.Probability

/-! ## Section 1: Environments, Step Program, and `Realizes` Certificates -/

/-- Runtime parameter record for routing items in `[lo, lo + len)` of an inner node at level
`1 ≤ ℓ < depth` and accumulating packed child bucket counts in `cnt`. -/
structure RouteItemsEnv where
  /-- Packed item buffer descriptor (`w`, `streamBase`, `itemsBitOff`, `fieldBits`, `stride`). -/
  buf : ItemBufEnv
  /-- Packed bucket-count array descriptor (`w`, `streamBase`, `cntBitOff`, `cntBits`,
  `numBuckets`). -/
  cnt : BucketCntEnv
  /-- Starting record index of the slice `[lo, lo + len)`. -/
  lo : ℕ
  /-- Number of records in the slice `[lo, lo + len)`. -/
  len : ℕ
  /-- Level-`1` flag (`1` when `ℓ = 1`, `0` otherwise). -/
  isLvlOne : ℕ
  /-- Parent quotient remainder bit width (`P.remBits (ℓ - 1)` when `ℓ > 1`). -/
  remPrev : ℕ
  /-- First child node index `curNode * 2 ^ P.branchBits ℓ` at level `ℓ + 1`. -/
  baseChild : ℕ
  /-- Child branching bit width `P.branchBits ℓ`. -/
  branchBits : ℕ
  /-- Bitmask `2 ^ branchBits - 1` extracting the low branching bits from `idVal`. -/
  maskBranch : ℕ
  /-- Next-level key-ID bit width `P.idBits (ℓ + 1)`. -/
  idBitsSucc : ℕ
  /-- Bitmask `2 ^ idBitsSucc - 1` extracting `xL'` from `idVal >>> branchBits`. -/
  maskIdSucc : ℕ
  /-- Trinomial ID-compressor parameters for level `ℓ`. -/
  tp : TrinomialEvalParams
  /-- Child-router evaluation parameters for level `ℓ`. -/
  rp : RouterEvalParams
  deriving DecidableEq

/-- Faithful `47`-word register encoding of `RouteItemsEnv`. -/
word_enc_structure encRouteItemsEnv : RouteItemsEnv where
  buf : encItemBufEnv,
  cnt : encBucketCntEnv,
  lo : wordWords,
  len : wordWords,
  isLvlOne : wordWords,
  remPrev : wordWords,
  baseChild : wordWords,
  branchBits : wordWords,
  maskBranch : wordWords,
  idBitsSucc : wordWords,
  maskIdSucc : wordWords,
  tp : encTrinomialEvalParams,
  rp : encRouterEvalParams

instance : WordEncoding RouteItemsEnv := ⟨47, encRouteItemsEnv⟩

private def routeItemStepProg : RouteItemsEnv × ℕ → Memory.Prog ℕ
  | (e, i) => do
    let tup ← readItemTupleGenProg (e.buf, e.lo + i)
    let (idVal, _) ← idCompressorGenProg (e.tp, (tup.f0, tup.f1))
    let qCur ← if e.isLvlOne = 1 then pure tup.f1 else pure ((tup.f2 <<< e.remPrev) + tup.f1)
    let loB := idVal &&& e.maskBranch
    let hiB := idVal >>> e.branchBits
    let r ← routerRoundGenProg (e.rp, hiB)
    let b := loB ^^^ r
    let xLNext := hiB &&& e.maskIdSucc
    let xRNext := hiB >>> e.idBitsSucc
    writeItemTupleGenProg ((e.buf, e.lo + i),
      { tup with f0 := xLNext, f1 := xRNext, f2 := qCur, f3 := e.baseChild + b })
    let cOff := e.cnt.cntBitOff + b * e.cnt.cntBits
    let cur ← readBitsAtGenProg ⟨e.cnt.streamBase, cOff, e.cnt.cntBits, e.cnt.w⟩
    writeBitsAtGenProg (⟨e.cnt.streamBase, cOff, e.cnt.cntBits, e.cnt.w⟩, cur + 1)
    pure (i + 1)

private def RouteItemStepPre (w : ℕ) : RouteItemsEnv × ℕ → Memory.State → Prop
  | (e, i), s =>
    ∃ totalBits cap,
      ItemBufValid w totalBits cap e.buf s ∧
      BucketCntValid w totalBits e.cnt s ∧
      e.lo + e.len ≤ cap ∧ i < e.len ∧
      e.branchBits < w ∧ e.maskBranch = 2 ^ e.branchBits - 1 ∧
      e.cnt.numBuckets = 2 ^ e.branchBits ∧
      (let tup := readItemTuple e.buf s.mem (e.lo + i)
       IdCompressorPre w (e.tp, (tup.f0, tup.f1)) s ∧
       (let idVal :=
          ((Memory.spec 0).clientResult s (idCompressorGenProg (e.tp, (tup.f0, tup.f1)))).1
        let s₁ := (Memory.spec 0).clientState s (idCompressorGenProg (e.tp, (tup.f0, tup.f1)))
        (e.isLvlOne = 1 ∨ (tup.f2 <<< e.remPrev) + tup.f1 < 2 ^ e.buf.fieldBits) ∧
        RouterRoundPre w (e.rp, idVal >>> e.branchBits) s₁ ∧
        (let r := (Memory.spec 0).clientResult s₁
            (routerRoundGenProg (e.rp, idVal >>> e.branchBits))
         let s₂ := (Memory.spec 0).clientState s₁
            (routerRoundGenProg (e.rp, idVal >>> e.branchBits))
         let b := (idVal &&& e.maskBranch) ^^^ r
         let qCur := if e.isLvlOne = 1 then tup.f1 else (tup.f2 <<< e.remPrev) + tup.f1
         let s₃ := (Memory.spec 0).clientState s₂
           (writeItemTupleGenProg ((e.buf, e.lo + i),
             { tup with
               f0 := (idVal >>> e.branchBits) &&& e.maskIdSucc
               f1 := (idVal >>> e.branchBits) >>> e.idBitsSucc
               f2 := qCur
               f3 := e.baseChild + b }))
         r < 2 ^ e.branchBits ∧ s₂.frontier = s.frontier ∧ s₃.frontier = s.frontier ∧
         e.baseChild + b < 2 ^ e.buf.fieldBits ∧
         readBitsAt e.cnt.streamBase (e.cnt.cntBitOff + b * e.cnt.cntBits)
           e.cnt.cntBits w s₃.mem + 1 < 2 ^ e.cnt.cntBits)))

private theorem routeItemStep_fit_bounds {w totalBits cap i r : ℕ}
    {e : RouteItemsEnv} {s : Memory.State}
    (he : ItemBufValid w totalBits cap e.buf s) (hce : BucketCntValid w totalBits e.cnt s)
    (hlo : e.lo + e.len ≤ cap) (hi : i < e.len)
    (hbb : e.branchBits < w) (hmb : e.maskBranch = 2 ^ e.branchBits - 1)
    (hnb : e.cnt.numBuckets = 2 ^ e.branchBits) (hr_lt : r < 2 ^ e.branchBits) :
    e.buf.itemsBitOff + (e.lo + i + 1) * e.buf.stride ≤ totalBits ∧
    Fits w (e.lo + i) ∧ Fits w (i + 1) ∧ Fits w 1 ∧
    (∀ idVal, Fits w ((idVal &&& e.maskBranch) ^^^ r)) ∧
    (∀ idVal, e.cnt.cntBitOff + ((idVal &&& e.maskBranch) ^^^ r) * e.cnt.cntBits < totalBits) ∧
    (∀ idVal, Fits w (e.cnt.cntBitOff + ((idVal &&& e.maskBranch) ^^^ r) * e.cnt.cntBits)) := by
  obtain ⟨_, hfb1, _, hst, hbd, hfit_tb, _⟩ := he
  obtain ⟨_, _, _, _, hcbd, _⟩ := hce
  have hbd_i : e.buf.itemsBitOff + (e.lo + i + 1) * e.buf.stride ≤ totalBits := by stride_omega
  have hlo_bd : e.lo + i + 1 ≤ cap * e.buf.stride := by stride_omega
  have hi_bd : i + 1 ≤ cap * e.buf.stride := by stride_omega
  have hbb_w : 2 ^ e.branchBits < 2 ^ w := Nat.pow_lt_pow_right Nat.one_lt_two hbb
  have hb_lt : ∀ idVal, (idVal &&& e.maskBranch) ^^^ r < 2 ^ e.branchBits := fun idVal =>
    Nat.xor_lt_two_pow (by
      rw [hmb, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (Nat.two_pow_pos _)) hr_lt
  have hc_lt : ∀ idVal,
      e.cnt.cntBitOff + ((idVal &&& e.maskBranch) ^^^ r) * e.cnt.cntBits < totalBits :=
    fun idVal => by
      have hb_nb : (idVal &&& e.maskBranch) ^^^ r < e.cnt.numBuckets := hnb.symm ▸ hb_lt idVal
      have hm_b : (((idVal &&& e.maskBranch) ^^^ r) + 1) * e.cnt.cntBits ≤
          e.cnt.numBuckets * e.cnt.cntBits := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hb_nb)
      stride_omega
  exact ⟨hbd_i, by fits, by fits, by fits, fun idVal => (hb_lt idVal).trans hbb_w, hc_lt,
    fun idVal => (hc_lt idVal).trans hfit_tb⟩

private theorem routeItemStep_readTuple_eq {w totalBits cap i : ℕ} {e : RouteItemsEnv}
    {s : Memory.State} (he : ItemBufValid w totalBits cap e.buf s)
    (hbd_i : e.buf.itemsBitOff + (e.lo + i + 1) * e.buf.stride ≤ totalBits) :
    (Memory.spec 0).clientResult s (readItemTupleGenProg (e.buf, e.lo + i)) =
      readItemTuple e.buf s.mem (e.lo + i) ∧
    (Memory.spec 0).clientState s (readItemTupleGenProg (e.buf, e.lo + i)) = s ∧
    ReadItemTuplePre w (e.buf, e.lo + i) s ∧
    2 ^ e.buf.fieldBits ≤ 2 ^ w := by
  obtain ⟨hew, hfb1, hfbw, hst, -, hfit_tb, hfr⟩ := he
  have hw : 0 < w := by omega
  obtain ⟨_, _, hres_rd, hst_rd, -, -, htup_eq, ht_eq⟩ :=
    (readItemTupleGenProg_framedTriple hew hw hst hbd_i hfr).exists_eq
  exact ⟨hres_rd.trans htup_eq, hst_rd.trans ht_eq,
    ⟨totalBits, hew, hfb1, hfbw, hst, hbd_i, hfit_tb, hfr⟩,
    Nat.pow_le_pow_right Nat.two_pos hfbw⟩

private theorem realizes_routeItemStep :
    Realizes .exact routeItemStepProg WordEncoding.encode WordEncoding.encode
      RouteItemStepPre (fun _ _ => 0) := by
  unfold routeItemStepProg
  realize [realizes_readItemTupleGen, realizes_idCompressorGen, realizes_routerRoundGen,
    realizes_writeItemTupleGen, realizes_readBitsAtGen, realizes_writeBitsAtGen]
  all_goals
    rcases d with ⟨e, i⟩
    obtain ⟨totalBits, cap, he, hce, hlo_len, hi_lt, hbb_w, hmb_eq, hnb_eq,
      hid_pre, hq_case, hrr_pre, hr_lt, hfr2, hfr3, huc_lt, hcnt_lt⟩ := h
    obtain ⟨hbd_i, hfb_lo, hfb_i1, hfb_1, hfb_b, hc_lt, hfb_c⟩ :=
      routeItemStep_fit_bounds he hce hlo_len hi_lt hbb_w hmb_eq hnb_eq hr_lt
    obtain ⟨hres_rt, hst_rt, hrt_pre, hpow_f⟩ := routeItemStep_readTuple_eq he hbd_i
    obtain ⟨hew, hfb1, hfbw, hst, -, hfit_tb, hfr⟩ := he
    obtain ⟨hcew, _, hcbw, _, _, hcfr⟩ := hce
    have hw : 0 < w := by omega
    have hpow_c : 2 ^ e.cnt.cntBits ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hcbw
    rw [hres_rt, hst_rt] at *
    repeat rw [clientState_readBitsAtGenProg] at *
    repeat rw [clientResult_readBitsAtGenProg] at *
    first
      | exact hfb_lo | exact hfb_i1 | exact hfb_1 | exact hfb_b _ | exact hfb_c _ | exact hrt_pre
      | exact ⟨totalBits, hew, hfb1, hfbw, hst, hbd_i, hfit_tb, hfr2.symm ▸ hfr⟩
      | exact hid_pre | exact hrr_pre
      | exact huc_lt.trans_le hpow_f
      | exact (hq_case.resolve_left (by assumption)).trans_le hpow_f
      | (try rw [ite_eq_left (by assumption)] at hfr3 hcnt_lt
         try rw [ite_eq_right (by assumption)] at hfr3 hcnt_lt
         first
           | exact ⟨totalBits, hcew, hw, hcbw, hc_lt _, hfr3.symm ▸ hcfr⟩
           | exact hcew ▸ hcnt_lt.trans_le hpow_c)

private def routeItemsLoopProg : (RouteItemsEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((e, i), fuel) => iterate routeItemStepProg e fuel i

private theorem realizes_routeItemsLoop :
    Realizes .exact routeItemsLoopProg WordEncoding.encode WordEncoding.encode
      (fun w ((e, i), fuel) s => iterationSafe routeItemStepProg RouteItemStepPre w e fuel i s)
      (fun _ _ => 0) := by
  unfold routeItemsLoopProg
  exact Realizes.iterate₀ WordEncoding.encode WordEncoding.encode realizes_routeItemStep
    fun ⟨_, _⟩ _ => by
      dsimp only [routeItemStepProg]
      prog_cost [memoryCost_readBitsAtGenProg, memoryCost_writeBitsAtGenProg]

/-- Full single-node inner-slice routing bundle combining item routing (`route`) with the
scratch target permutation array `[tgtBitOff, tgtBitOff + route.len * ptrBits)`. -/
structure RouteNodeSliceEnv where
  /-- Item-routing and bucket-counting parameters for the inner node's slice. -/
  route : RouteItemsEnv
  /-- Bit offset of the temporary target-permutation array `tgt`. -/
  tgtBitOff : ℕ
  /-- Bit width of each target index in `tgt` (`1 ≤ ptrBits ≤ w`). -/
  ptrBits : ℕ
  deriving DecidableEq

/-- Faithful `49`-word register encoding of `RouteNodeSliceEnv`. -/
word_enc_structure encRouteNodeSliceEnv : RouteNodeSliceEnv where
  route : encRouteItemsEnv,
  tgtBitOff : wordWords,
  ptrBits : wordWords

instance : WordEncoding RouteNodeSliceEnv := ⟨49, encRouteNodeSliceEnv⟩

/-- Complete parameter-free in-place child-routing and slice-grouping program for an inner node
at level `1 ≤ ℓ < depth` on `[e.route.lo, e.route.lo + e.route.len)`. -/
@[irreducible] def routeNodeSliceGenProg : RouteNodeSliceEnv → Memory.Prog Unit
  | e => do
    let _ ← zeroBucketLoopProg ((e.route.cnt, 0), e.route.cnt.numBuckets)
    let _ ← routeItemsLoopProg ((e.route, 0), e.route.len)
    let _ ← prefixSumLoopProg ((e.route.cnt, (0, 0)), e.route.cnt.numBuckets)
    let bt : BuildTgtEnv :=
      { buf := e.route.buf
        cnt := e.route.cnt
        lo := e.route.lo
        len := e.route.len
        baseChild := e.route.baseChild
        tgtBitOff := e.tgtBitOff
        ptrBits := e.ptrBits }
    let _ ← buildTgtPermLoopProg ((bt, 0), e.route.len)
    let cp : CyclePermEnv :=
      { buf := e.route.buf
        lo := e.route.lo
        len := e.route.len
        tgtBitOff := e.tgtBitOff
        ptrBits := e.ptrBits }
    cyclePermItemsGenProg cp

/-- Safety domain for `routeNodeSliceGenProg`; discharged via `routeNodeSlice_spec`. -/
def RouteNodeSlicePre (w : ℕ) : RouteNodeSliceEnv → Memory.State → Prop
  | e, s₀ =>
    let s₁ := (Memory.spec 0).clientState s₀
      (zeroBucketLoopProg ((e.route.cnt, 0), e.route.cnt.numBuckets))
    let s₂ := (Memory.spec 0).clientState s₁ (routeItemsLoopProg ((e.route, 0), e.route.len))
    let s₃ := (Memory.spec 0).clientState s₂
      (prefixSumLoopProg ((e.route.cnt, (0, 0)), e.route.cnt.numBuckets))
    let bt : BuildTgtEnv :=
      { buf := e.route.buf, cnt := e.route.cnt, lo := e.route.lo, len := e.route.len,
        baseChild := e.route.baseChild, tgtBitOff := e.tgtBitOff, ptrBits := e.ptrBits }
    let s₄ := (Memory.spec 0).clientState s₃ (buildTgtPermLoopProg ((bt, 0), e.route.len))
    let cp : CyclePermEnv :=
      { buf := e.route.buf, lo := e.route.lo, len := e.route.len,
        tgtBitOff := e.tgtBitOff, ptrBits := e.ptrBits }
    ZeroBucketLoopPre w ((e.route.cnt, 0), e.route.cnt.numBuckets) s₀ ∧
    iterationSafe routeItemStepProg RouteItemStepPre w e.route e.route.len 0 s₁ ∧
    PrefixSumLoopPre w ((e.route.cnt, (0, 0)), e.route.cnt.numBuckets) s₂ ∧
    BuildTgtPermLoopPre w ((bt, 0), e.route.len) s₃ ∧
    CyclePermItemsPre w cp s₄

/-- Parameter-free (`¬ReadsWidth`, `work = 0`) `Realizes .exact` certificate for
`routeNodeSliceGenProg`. -/
theorem realizes_routeNodeSliceGen :
    Realizes .exact routeNodeSliceGenProg WordEncoding.encode WordEncoding.encode
      RouteNodeSlicePre (fun _ _ => 0) := by
  unfold routeNodeSliceGenProg
  realize [realizes_zeroBucketLoop, realizes_routeItemsLoop, realizes_prefixSumLoop,
    realizes_buildTgtPermLoop, realizes_cyclePermItemsGen]
  all_goals
    dsimp only [RouteNodeSlicePre] at h ⊢
    obtain ⟨h0, h1, h2, h3, h4⟩ := h
    first
      | exact h0
      | exact h1
      | exact h2
      | exact h3
      | exact h4

/-! ## Section 2: Step and Loop Functional Specifications -/

private theorem nodeHashSeedBits_add (P : TreeSchedule) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hℓ : ℓ < P.depth) :
    FeistelPerm.idCompressorSeedBits (P.idBits ℓ) (P.idCompRightUniv ℓ) + P.routerSeedBits ℓ =
      P.nodeHashSeedBits ℓ := by
  have hns := nodeHashSeedBits_succ_lt_eq P (j := ℓ - 1) (by omega)
  rw [Nat.sub_add_cancel h1] at hns
  exact hns.symm

private theorem routeSeeds_eq_of_disj {P : TreeSchedule}
    {w totalBits streamBase clmulBase scratchBase n_clmul nodeBitOff ℓ : ℕ}
    {s : Memory.State} {mem' : ℕ → ℕ}
    (hr : SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul s)
    (h1 : 1 ≤ ℓ) (hℓ : ℓ < P.depth)
    (hseed_bd : nodeBitOff + P.nodeHashSeedBits ℓ ≤ totalBits)
    (hbit : ∀ pos, nodeBitOff ≤ pos → pos < nodeBitOff + P.nodeHashSeedBits ℓ →
      readBitsAt streamBase pos 1 w mem' = readBitsAt streamBase pos 1 w s.mem) :
    let idB := FeistelPerm.idCompressorSeedBits (P.idBits ℓ) (P.idCompRightUniv ℓ)
    extractIdSeed P ℓ streamBase nodeBitOff n_clmul w mem' =
      extractIdSeed P ℓ streamBase nodeBitOff n_clmul w s.mem ∧
    extractRouterSeed P ℓ streamBase (nodeBitOff + idB) n_clmul w mem' =
      extractRouterSeed P ℓ streamBase (nodeBitOff + idB) n_clmul w s.mem := by
  intro idB
  have hcl_id : effChunkBits n_clmul (trinomialStep (P.idCompRightUniv ℓ) (P.idBits ℓ)) ≤ w :=
    (effChunkBits_le_clmulChunkBits _ _).trans (Nat.le_of_lt_succ (by
      have := hr.h2bTri_lt
      omega))
  have hns := nodeHashSeedBits_add P h1
  refine ⟨?_, ?_⟩
  · rw [extractIdSeed_eq_equiv P hcl_id mem', extractIdSeed_eq_equiv P hcl_id s.mem]
    congr 1
    funext j
    exact Fin.ext (hbit _ (Nat.le_add_right _ _) (by omega))
  · refine extractRouterSeed_congr_bits P
      (fun _ => (effChunkBits_le_clmulChunkBits _ _).trans (Nat.le_of_lt_succ (by
        have := hr.h2bTri_lt
        omega)))
      (fun hdt => ⟨(hr.dt_charBits_lt_w (by omega : nodeBitOff + idB + P.routerSeedBits ℓ ≤
        totalBits) hdt).le, (hr.branchBits_lt hℓ).le⟩)
      fun pos hp1 hp2 => hbit pos (by omega) (by omega)

private theorem routeSlice_disj_interval {lo len a b off width : ℕ} {e : ItemBufEnv}
    (hst : e.stride = 6 * e.fieldBits + 1)
    (hdisj_ab : itemSlotBitOff e (lo + len) ≤ a ∨ b ≤ itemSlotBitOff e lo)
    {i : ℕ} (hi : i < len)
    (h1 : itemSlotBitOff e (lo + i) ≤ off) (h2 : off + width ≤ itemDoneBitOff e (lo + i)) :
    off + width ≤ a ∨ b ≤ off := by
  dsimp only [itemSlotBitOff, itemDoneBitOff] at hdisj_ab h1 h2
  rcases hdisj_ab with ha | hb
  · exact Or.inl (by stride_omega)
  · exact Or.inr (by stride_omega)

private theorem readItemTuple_eq_of_region_disj {w lo len a b : ℕ} {e : ItemBufEnv}
    {mem mem' : ℕ → ℕ} (hew : e.w = w) (hst : e.stride = 6 * e.fieldBits + 1)
    (hdisj_ab : itemSlotBitOff e (lo + len) ≤ a ∨ b ≤ itemSlotBitOff e lo)
    (hbits : ∀ off width, (off + width ≤ a ∨ b ≤ off) →
      readBitsAt e.streamBase off width w mem' = readBitsAt e.streamBase off width w mem)
    (i : Fin len) :
    readItemTuple e mem' (lo + i.val) = readItemTuple e mem (lo + i.val) :=
  readItemTuple_congr fun off width h1 h2 =>
    hew ▸ hbits off width (routeSlice_disj_interval hst hdisj_ab i.isLt h1 h2)

private theorem readItemTuple_eq_of_two_regions_disj {w lo len a₁ b₁ a₂ b₂ : ℕ} {e : ItemBufEnv}
    {mem mem' : ℕ → ℕ} (hew : e.w = w) (hst : e.stride = 6 * e.fieldBits + 1)
    (hdisj1 : itemSlotBitOff e (lo + len) ≤ a₁ ∨ b₁ ≤ itemSlotBitOff e lo)
    (hdisj2 : itemSlotBitOff e (lo + len) ≤ a₂ ∨ b₂ ≤ itemSlotBitOff e lo)
    (hbits : ∀ off width, (off + width ≤ a₁ ∨ b₁ ≤ off) → (off + width ≤ a₂ ∨ b₂ ≤ off) →
      readBitsAt e.streamBase off width w mem' = readBitsAt e.streamBase off width w mem)
    (i : Fin len) :
    readItemTuple e mem' (lo + i.val) = readItemTuple e mem (lo + i.val) :=
  readItemTuple_congr fun off width h1 h2 => hew ▸ hbits off width
    (routeSlice_disj_interval hst hdisj1 i.isLt h1 h2)
    (routeSlice_disj_interval hst hdisj2 i.isLt h1 h2)

private theorem routeNodeSlice_post_rdy {P : TreeSchedule}
    {w totalBits streamBase clmulBase scratchBase n_clmul : ℕ} {S₁ S₂ S₃ : Set ℕ}
    {s₂ s₃ s₄ s₅ : Memory.State}
    (hr : SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul s₂)
    (hm3 : Memory.Modifies S₁ s₂ s₃) (hf3 : s₃.frontier = s₂.frontier)
    (hm4 : Memory.Modifies S₂ s₃ s₄) (hf4 : s₄.frontier = s₃.frontier)
    (hm5 : Memory.Modifies S₃ s₄ s₅) (hf5 : s₅.frontier = s₄.frontier)
    (hsub1 : Disjoint S₁ (Set.Ico clmulBase (clmulBase +
      packedWords (2 ^ (2 * clmulChunkBits n_clmul)) (2 * clmulChunkBits n_clmul) w)))
    (hsub2 : Disjoint S₂ (Set.Ico clmulBase (clmulBase +
      packedWords (2 ^ (2 * clmulChunkBits n_clmul)) (2 * clmulChunkBits n_clmul) w)))
    (hsub3 : Disjoint S₃ (Set.Ico clmulBase (clmulBase +
      packedWords (2 ^ (2 * clmulChunkBits n_clmul)) (2 * clmulChunkBits n_clmul) w))) :
    SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul s₅ :=
  hr.congr_outside ((hf5.trans (hf4.trans hf3)) ▸ le_rfl) fun a h1 h2 => by
    have ha_lt : a < s₂.frontier := lt_of_lt_of_le (by omega) hr.hfr_cl
    rw [hm5.2 a (hf4 ▸ hf3 ▸ ha_lt) (Set.disjoint_right.mp hsub3 ⟨h1, h2⟩),
      hm4.2 a (hf3 ▸ ha_lt) (Set.disjoint_right.mp hsub2 ⟨h1, h2⟩),
      hm3.2 a ha_lt (Set.disjoint_right.mp hsub1 ⟨h1, h2⟩)]

private theorem routeStep_mem_disj {w totalBits i cOff val : ℕ} {e : RouteItemsEnv}
    {sMem rMem wMem : ℕ → ℕ} (hw : 0 < w) (hsb : e.cnt.streamBase = e.buf.streamBase)
    (hrr : ∀ a, e.buf.streamBase ≤ a → a < e.buf.streamBase + packedWords totalBits 1 w →
      rMem a = sMem a)
    (hw4 : ∀ off width,
      (off + width ≤ itemSlotBitOff e.buf (e.lo + i) ∨
        itemDoneBitOff e.buf (e.lo + i) ≤ off) →
      readBitsAt e.buf.streamBase off width w wMem = readBitsAt e.buf.streamBase off width w rMem)
    {off width : ℕ} (htb : off < totalBits)
    (hsi : off + width ≤ itemSlotBitOff e.buf (e.lo + i) ∨
      itemDoneBitOff e.buf (e.lo + i) ≤ off)
    (hcb : cOff + e.cnt.cntBits ≤ off ∨ off + width ≤ cOff) :
    readBitsAt e.buf.streamBase off width w
        (writeBitsAt e.cnt.streamBase cOff e.cnt.cntBits w wMem val) =
      readBitsAt e.buf.streamBase off width w sMem := by
  rw [hsb, readBitsAt_writeBitsAt_of_disjoint hw hcb, hw4 _ _ hsi]
  exact readBitsAt_congr hw htb hrr

private theorem routeStep_item_disj_cnt {k b off width : ℕ} {e : RouteItemsEnv}
    (hst : e.buf.stride = 6 * e.buf.fieldBits + 1)
    (hdisj_ic : itemSlotBitOff e.buf (e.lo + e.len) ≤ e.cnt.cntBitOff ∨
      e.cnt.cntBitOff + e.cnt.numBuckets * e.cnt.cntBits ≤ itemSlotBitOff e.buf e.lo)
    (hk : k < e.len) (hb : b < e.cnt.numBuckets)
    (h1 : itemSlotBitOff e.buf (e.lo + k) ≤ off)
    (h2 : off + width ≤ itemDoneBitOff e.buf (e.lo + k)) :
    e.cnt.cntBitOff + b * e.cnt.cntBits + e.cnt.cntBits ≤ off ∨
      off + width ≤ e.cnt.cntBitOff + b * e.cnt.cntBits := by
  have hmb := Nat.mul_le_mul_right e.cnt.cntBits hb
  dsimp only [itemSlotBitOff, itemDoneBitOff] at hdisj_ic h1 h2 ⊢
  rcases hdisj_ic with ha | hbc
  · right
    stride_omega
  · left
    stride_omega

private theorem routeStep_cnt_disj_slot {k i : ℕ} {e : RouteItemsEnv}
    (hst : e.buf.stride = 6 * e.buf.fieldBits + 1)
    (hdisj_ic : itemSlotBitOff e.buf (e.lo + e.len) ≤ e.cnt.cntBitOff ∨
      e.cnt.cntBitOff + e.cnt.numBuckets * e.cnt.cntBits ≤ itemSlotBitOff e.buf e.lo)
    (hi : i < e.len) (hk : k < e.cnt.numBuckets) :
    e.cnt.cntBitOff + k * e.cnt.cntBits + e.cnt.cntBits ≤ itemSlotBitOff e.buf (e.lo + i) ∨
      itemDoneBitOff e.buf (e.lo + i) ≤ e.cnt.cntBitOff + k * e.cnt.cntBits := by
  have hmk := Nat.mul_le_mul_right e.cnt.cntBits hk
  dsimp only [itemSlotBitOff, itemDoneBitOff] at hdisj_ic ⊢
  rcases hdisj_ic with ha | hb
  · right
    stride_omega
  · left
    stride_omega

private structure RouteSliceCtx (P : TreeSchedule) where
  w : ℕ
  totalBits : ℕ
  cap : ℕ
  clmulBase : ℕ
  scratchBase : ℕ
  n_clmul : ℕ
  nodeBitOff : ℕ
  ℓ : ℕ
  e : RouteNodeSliceEnv
  s₀ : Memory.State
  hwf₀ : Memory.WellFormed w s₀
  he : ItemBufValid w totalBits cap e.route.buf s₀
  hce : BucketCntValid w totalBits e.route.cnt s₀
  hsb : e.route.cnt.streamBase = e.route.buf.streamBase
  hr : SeedEvalReady P w totalBits e.route.buf.streamBase clmulBase scratchBase n_clmul s₀
  hdisj_cl : Disjoint
    (Set.Ico e.route.buf.streamBase (e.route.buf.streamBase + packedWords totalBits 1 w))
    (Set.Ico clmulBase (clmulBase +
      packedWords (2 ^ (2 * clmulChunkBits n_clmul)) (2 * clmulChunkBits n_clmul) w))
  h1 : 1 ≤ ℓ
  hℓ : ℓ < P.depth
  hlo_len : e.route.lo + e.route.len ≤ cap
  hlen_c : e.route.len < 2 ^ e.route.cnt.cntBits
  hpb1 : 1 ≤ e.ptrBits
  hpbw : e.ptrBits ≤ w
  hlen_p : e.route.len ≤ 2 ^ e.ptrBits
  htbd : e.tgtBitOff + e.route.len * e.ptrBits ≤ totalBits
  hilo : e.route.isLvlOne = if ℓ = 1 then 1 else 0
  hbb_eq : e.route.branchBits = P.branchBits ℓ
  hmb_eq : e.route.maskBranch = 2 ^ e.route.branchBits - 1
  hnb_eq : e.route.cnt.numBuckets = 2 ^ e.route.branchBits
  hids_eq : e.route.idBitsSucc = P.idBits (ℓ + 1)
  hmids_eq : e.route.maskIdSucc = 2 ^ e.route.idBitsSucc - 1
  hseed_bd : nodeBitOff + P.nodeHashSeedBits ℓ ≤ totalBits
  hdisj_si : nodeBitOff + P.nodeHashSeedBits ℓ ≤ itemSlotBitOff e.route.buf e.route.lo ∨
    itemSlotBitOff e.route.buf (e.route.lo + e.route.len) ≤ nodeBitOff
  hdisj_sc : nodeBitOff + P.nodeHashSeedBits ℓ ≤ e.route.cnt.cntBitOff ∨
    e.route.cnt.cntBitOff + e.route.cnt.numBuckets * e.route.cnt.cntBits ≤ nodeBitOff
  hdisj_ic : itemSlotBitOff e.route.buf (e.route.lo + e.route.len) ≤ e.route.cnt.cntBitOff ∨
    e.route.cnt.cntBitOff + e.route.cnt.numBuckets * e.route.cnt.cntBits ≤
      itemSlotBitOff e.route.buf e.route.lo
  hdisj_it : itemSlotBitOff e.route.buf (e.route.lo + e.route.len) ≤ e.tgtBitOff ∨
    e.tgtBitOff + e.route.len * e.ptrBits ≤ itemSlotBitOff e.route.buf e.route.lo
  hdisj_tc : e.tgtBitOff + e.route.len * e.ptrBits ≤ e.route.cnt.cntBitOff ∨
    e.route.cnt.cntBitOff + e.route.cnt.numBuckets * e.route.cnt.cntBits ≤ e.tgtBitOff
  htp_eq : e.route.tp = mkIdTriParams P ℓ w e.route.buf.streamBase nodeBitOff
    clmulBase scratchBase n_clmul
  hrp_eq : e.route.rp = mkRouterEvalParams P ℓ w e.route.buf.streamBase
    (nodeBitOff + FeistelPerm.idCompressorSeedBits (P.idBits ℓ) (P.idCompRightUniv ℓ))
    clmulBase scratchBase n_clmul
  hb_fb : e.route.baseChild + 2 ^ P.branchBits ℓ ≤ 2 ^ e.route.buf.fieldBits
  hids_fb : P.idBits (ℓ + 1) ≤ e.route.buf.fieldBits
  hrem_fb : P.remBits ℓ ≤ e.route.buf.fieldBits
  hx_rep : ∀ i : Fin e.route.len,
    let t := readItemTuple e.route.buf s₀.mem (e.route.lo + i.val)
    t.f0 < 2 ^ P.idBits ℓ ∧ t.f1 < P.idCompRightUniv ℓ ∧
    (ℓ = 1 ∨ t.f2 * 2 ^ e.route.remPrev + t.f1 < 2 ^ e.route.buf.fieldBits)

private noncomputable def RouteSliceCtx.idB {P : TreeSchedule} (C : RouteSliceCtx P) : ℕ :=
  FeistelPerm.idCompressorSeedBits (P.idBits C.ℓ) (P.idCompRightUniv C.ℓ)

private noncomputable def RouteSliceCtx.idS {P : TreeSchedule} (C : RouteSliceCtx P) :
    FeistelPerm.IdCompressorSeed (P.idBits C.ℓ) (P.idCompRightUniv C.ℓ) :=
  extractIdSeed P C.ℓ C.e.route.buf.streamBase C.nodeBitOff C.n_clmul C.w C.s₀.mem

private noncomputable def RouteSliceCtx.rS {P : TreeSchedule} (C : RouteSliceCtx P) :
    P.RouterSeed C.ℓ :=
  extractRouterSeed P C.ℓ C.e.route.buf.streamBase (C.nodeBitOff + C.idB) C.n_clmul C.w C.s₀.mem

private noncomputable def RouteSliceCtx.idHead {P : TreeSchedule} (C : RouteSliceCtx P)
    (i : Fin C.e.route.len) : Fin (2 ^ P.idBits C.ℓ) :=
  let t := readItemTuple C.e.route.buf C.s₀.mem (C.e.route.lo + i.val)
  FeistelPerm.idCompressorHead (P.idBits C.ℓ) (P.idCompRightUniv C.ℓ) C.idS
    (⟨t.f0, (C.hx_rep i).1⟩, ⟨t.f1, (C.hx_rep i).2.1⟩)

private noncomputable def RouteSliceCtx.hiB {P : TreeSchedule} (C : RouteSliceCtx P)
    (i : Fin C.e.route.len) : ℕ :=
  (C.idHead i).val / 2 ^ P.branchBits C.ℓ

private theorem RouteSliceCtx.hiB_lt {P : TreeSchedule} (C : RouteSliceCtx P)
    (i : Fin C.e.route.len) : C.hiB i < P.routerRightUniv C.ℓ := by
  rw [RouteSliceCtx.hiB, ← Nat.shiftRight_eq_div_pow]
  exact stepCoord_xR_lt C.h1 C.hℓ (C.idHead i)

private noncomputable def RouteSliceCtx.bkt {P : TreeSchedule} (C : RouteSliceCtx P)
    (i : Fin C.e.route.len) : Fin C.e.route.cnt.numBuckets :=
  ⟨((C.idHead i).val % 2 ^ P.branchBits C.ℓ) ^^^
    (P.routerRound C.ℓ C.rS ⟨C.hiB i, C.hiB_lt i⟩).val,
    by
      rw [C.hnb_eq, C.hbb_eq]
      exact Nat.xor_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos _)) (Fin.isLt _)⟩

private def RouteSliceCtx.qCur {P : TreeSchedule} (C : RouteSliceCtx P)
    (i : Fin C.e.route.len) : ℕ :=
  let t := readItemTuple C.e.route.buf C.s₀.mem (C.e.route.lo + i.val)
  if C.ℓ = 1 then t.f1 else t.f2 * 2 ^ C.e.route.remPrev + t.f1

private noncomputable def RouteSliceCtx.routedTuple {P : TreeSchedule} (C : RouteSliceCtx P)
    (i : Fin C.e.route.len) : ItemTuple :=
  { readItemTuple C.e.route.buf C.s₀.mem (C.e.route.lo + i.val) with
    f0 := C.hiB i % 2 ^ P.idBits (C.ℓ + 1)
    f1 := C.hiB i / 2 ^ P.idBits (C.ℓ + 1)
    f2 := C.qCur i
    f3 := C.e.route.baseChild + (C.bkt i).val }

private abbrev RouteSliceCtx.S_step {P : TreeSchedule} (C : RouteSliceCtx P) : Set ℕ :=
  triScratchSet C.w C.e.route.tp ∪ routerScratchSet C.w C.e.route.rp ∪
    Set.Ico C.e.route.buf.streamBase
      (C.e.route.buf.streamBase + packedWords C.totalBits 1 C.w)

private abbrev RouteSliceCtx.disjAgree {P : TreeSchedule} (C : RouteSliceCtx P)
    (s_ref s : Memory.State) : Prop :=
  ∀ off width, off < C.totalBits →
    (off + width ≤ itemSlotBitOff C.e.route.buf C.e.route.lo ∨
      itemSlotBitOff C.e.route.buf (C.e.route.lo + C.e.route.len) ≤ off) →
    (off + width ≤ C.e.route.cnt.cntBitOff ∨
      C.e.route.cnt.cntBitOff + C.e.route.cnt.numBuckets * C.e.route.cnt.cntBits ≤ off) →
    readBitsAt C.e.route.buf.streamBase off width C.w s.mem =
      readBitsAt C.e.route.buf.streamBase off width C.w s_ref.mem

private theorem RouteSliceCtx.w_pos {P : TreeSchedule} (C : RouteSliceCtx P) : 0 < C.w := by
  have := C.he.2.1
  have := C.he.2.2.1
  omega

private theorem RouteSliceCtx.cnt_lt {P : TreeSchedule} (C : RouteSliceCtx P)
    (b : Fin C.e.route.cnt.numBuckets) :
    C.e.route.cnt.cntBitOff + b.val * C.e.route.cnt.cntBits < C.totalBits := by
  have hmb := Nat.mul_le_mul_right C.e.route.cnt.cntBits b.isLt
  have := C.hce.2.1
  have := C.hce.2.2.2.2.1
  stride_omega

private theorem RouteSliceCtx.readItem_bd {P : TreeSchedule} (C : RouteSliceCtx P)
    {k : ℕ} (hk : k < C.e.route.len) :
    C.e.route.buf.itemsBitOff + (C.e.route.lo + k + 1) * C.e.route.buf.stride ≤ C.totalBits := by
  have := C.he.2.2.2.2.1
  have := C.hlo_len
  stride_omega

private theorem RouteSliceCtx.idHead_w {P : TreeSchedule} (C : RouteSliceCtx P)
    (i : Fin C.e.route.len) : (C.idHead i).val < 2 ^ C.w :=
  (C.idHead i).isLt.trans (Nat.pow_lt_pow_right Nat.one_lt_two (C.hr.idBits_lt C.h1 C.hℓ.le))

private theorem RouteSliceCtx.routerSeed_bd {P : TreeSchedule} (C : RouteSliceCtx P) :
    C.nodeBitOff + C.idB + P.routerSeedBits C.ℓ ≤ C.totalBits := by
  have hns := nodeHashSeedBits_add P C.h1 C.hℓ
  have := C.hseed_bd
  dsimp only [RouteSliceCtx.idB] at *
  omega

private theorem RouteSliceCtx.xL_eq {P : TreeSchedule} (C : RouteSliceCtx P)
    (i : Fin C.e.route.len) :
    C.hiB i &&& C.e.route.maskIdSucc = C.hiB i % 2 ^ P.idBits (C.ℓ + 1) := by
  rw [C.hmids_eq, C.hids_eq, Nat.and_two_pow_sub_one_eq_mod]

private theorem RouteSliceCtx.xR_eq {P : TreeSchedule} (C : RouteSliceCtx P)
    (i : Fin C.e.route.len) :
    C.hiB i >>> C.e.route.idBitsSucc = C.hiB i / 2 ^ P.idBits (C.ℓ + 1) := by
  rw [Nat.shiftRight_eq_div_pow, C.hids_eq]

private theorem RouteSliceCtx.qCur_eq {P : TreeSchedule} (C : RouteSliceCtx P)
    (i : Fin C.e.route.len) :
    let t := readItemTuple C.e.route.buf C.s₀.mem (C.e.route.lo + i.val)
    (if C.e.route.isLvlOne = 1 then t.f1
      else (t.f2 <<< C.e.route.remPrev) + t.f1) = C.qCur i := by
  dsimp only [RouteSliceCtx.qCur]
  rw [C.hilo]
  simp only [Nat.shiftLeft_eq]
  by_cases h11 : C.ℓ = 1
  · rw [ite_eq_left h11, ite_eq_left rfl]
    exact (ite_eq_left h11).symm
  · rw [ite_eq_right h11, ite_eq_right (by decide)]
    exact (ite_eq_right h11).symm

private theorem RouteSliceCtx.lvlOne_cases {P : TreeSchedule} (C : RouteSliceCtx P)
    (i : Fin C.e.route.len) (t : ItemTuple)
    (ht : t = readItemTuple C.e.route.buf C.s₀.mem (C.e.route.lo + i.val)) :
    (C.e.route.isLvlOne = 1 ∧ C.qCur i = t.f1) ∨
    (C.e.route.isLvlOne ≠ 1 ∧ C.qCur i = (t.f2 <<< C.e.route.remPrev) + t.f1) := by
  subst ht
  by_cases h11 : C.ℓ = 1
  · exact Or.inl ⟨C.hilo.trans (ite_eq_left h11), by rw [RouteSliceCtx.qCur, ite_eq_left h11]⟩
  · refine Or.inr ⟨?_, by rw [RouteSliceCtx.qCur, ite_eq_right h11, Nat.shiftLeft_eq]⟩
    rw [C.hilo, ite_eq_right h11]
    decide

private theorem RouteSliceCtx.readItem_ft {P : TreeSchedule} (C : RouteSliceCtx P)
    {s : Memory.State} {k : ℕ} (hk : k < C.e.route.len) (hfr : s.frontier = C.s₀.frontier)
    (hcur : readItemTuple C.e.route.buf s.mem (C.e.route.lo + k) =
      readItemTuple C.e.route.buf C.s₀.mem (C.e.route.lo + k)) :
    Memory.FramedTriple C.w s (readItemTupleGenProg (C.e.route.buf, C.e.route.lo + k)) 12 ∅
      fun r t => r = readItemTuple C.e.route.buf C.s₀.mem (C.e.route.lo + k) ∧ t = s :=
  (readItemTupleGenProg_framedTriple (idx := C.e.route.lo + k) C.he.1 C.w_pos C.he.2.2.2.1
    (C.readItem_bd hk) (hfr.symm ▸ C.he.2.2.2.2.2.2)).mono le_rfl
    fun _ _ h => ⟨h.1.trans hcur, h.2⟩

private theorem RouteSliceCtx.routedTuple_ltPow {P : TreeSchedule} (C : RouteSliceCtx P)
    (i : Fin C.e.route.len) :
    (C.routedTuple i).ltPow C.e.route.buf.fieldBits := by
  have hxl : C.hiB i % 2 ^ P.idBits (C.ℓ + 1) < 2 ^ C.e.route.buf.fieldBits :=
    (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le (Nat.pow_le_pow_right Nat.two_pos C.hids_fb)
  have hxr : C.hiB i / 2 ^ P.idBits (C.ℓ + 1) < 2 ^ C.e.route.buf.fieldBits := by
    have hpr := stepCoord_primR_lt C.h1 C.hℓ (C.idHead i)
    have h1 := C.h1
    dsimp only [TreeSchedule.idCompRightUniv] at hpr
    rw [ite_eq_right (by omega : ¬ C.ℓ + 1 ≤ 1), Nat.add_sub_cancel,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at hpr
    exact hpr.trans_le (Nat.pow_le_pow_right Nat.two_pos C.hrem_fb)
  have hq : C.qCur i < 2 ^ C.e.route.buf.fieldBits := by
    dsimp only [RouteSliceCtx.qCur]
    by_cases h11 : C.ℓ = 1
    · rw [ite_eq_left h11]
      exact (readItemTuple_ltPow _ _ _).2.1
    · rw [ite_eq_right h11]
      exact (C.hx_rep i).2.2.resolve_left h11
  have hbc : C.e.route.baseChild + (C.bkt i).val < 2 ^ C.e.route.buf.fieldBits := by
    have hb := lt_of_lt_of_eq (C.bkt i).isLt (C.hnb_eq.trans (congrArg (2 ^ ·) C.hbb_eq))
    exact lt_of_lt_of_le (Nat.add_lt_add_left hb _) C.hb_fb
  have hlt := readItemTuple_ltPow C.e.route.buf C.s₀.mem (C.e.route.lo + i.val)
  exact ⟨hxl, hxr, hq, hbc, hlt.2.2.2.2.1, hlt.2.2.2.2.2⟩

private theorem RouteSliceCtx.writeItem_ft {P : TreeSchedule} (C : RouteSliceCtx P)
    {s_rt : Memory.State} {k : ℕ} (hk : k < C.e.route.len)
    (hwf : Memory.WellFormed C.w s_rt) (hfr : s_rt.frontier = C.s₀.frontier) :
    Memory.FramedTriple C.w s_rt
      (writeItemTupleGenProg ((C.e.route.buf, C.e.route.lo + k), C.routedTuple ⟨k, hk⟩))
      24 (Set.Ico C.e.route.buf.streamBase
        (C.e.route.buf.streamBase + packedWords C.totalBits 1 C.w)) fun r s' =>
      r = () ∧ s'.frontier = s_rt.frontier ∧ Memory.WellFormed C.w s' ∧
      readItemTuple C.e.route.buf s'.mem (C.e.route.lo + k) = C.routedTuple ⟨k, hk⟩ ∧
      ∀ off width, off + width ≤ itemSlotBitOff C.e.route.buf (C.e.route.lo + k) ∨
        itemDoneBitOff C.e.route.buf (C.e.route.lo + k) ≤ off →
        readBitsAt C.e.route.buf.streamBase off width C.w s'.mem =
          readBitsAt C.e.route.buf.streamBase off width C.w s_rt.mem :=
  writeItemTupleGenProg_framedTriple (idx := C.e.route.lo + k) C.he.1 C.he.2.2.1 C.he.2.2.2.1
    (C.readItem_bd hk) hwf (hfr.symm ▸ C.he.2.2.2.2.2.2) (C.routedTuple_ltPow ⟨k, hk⟩)

private theorem RouteSliceCtx.readCnt_ft {P : TreeSchedule} (C : RouteSliceCtx P)
    {s : Memory.State} {b : Fin C.e.route.cnt.numBuckets} {curCnt : ℕ}
    (hfr : s.frontier = C.s₀.frontier)
    (hval : readBitsAt C.e.route.cnt.streamBase
      (C.e.route.cnt.cntBitOff + b.val * C.e.route.cnt.cntBits)
      C.e.route.cnt.cntBits C.w s.mem = curCnt) :
    Memory.FramedTriple C.w s
      (readBitsAtGenProg ⟨C.e.route.buf.streamBase,
        C.e.route.cnt.cntBitOff + b.val * C.e.route.cnt.cntBits,
        C.e.route.cnt.cntBits, C.w⟩)
      2 ∅ fun r t => r = curCnt ∧ t = s :=
  (readBitsAtGenProg_framedTriple (totalBits := C.totalBits)
    (a := ⟨C.e.route.buf.streamBase,
      C.e.route.cnt.cntBitOff + b.val * C.e.route.cnt.cntBits,
      C.e.route.cnt.cntBits, C.w⟩)
    rfl C.w_pos (C.cnt_lt b) (C.hsb ▸ hfr.symm ▸ C.hce.2.2.2.2.2)).mono
    le_rfl fun _ _ ⟨hr1, ht1⟩ => ⟨hr1.trans (C.hsb ▸ hval), ht1⟩

private theorem routeStep_write_post {P : TreeSchedule} (C : RouteSliceCtx P)
    {s s_rt s_w s_wb : Memory.State} {k curCnt : ℕ} (hk : k < C.e.route.len)
    (hfr_s : s.frontier = C.s₀.frontier) (hwf_w : Memory.WellFormed C.w s_w)
    (hrr_fr : s_rt.frontier = s.frontier) (hfr_w : s_w.frontier = s_rt.frontier)
    (hrr_rdy : SeedEvalReady P C.w C.totalBits C.e.route.buf.streamBase
      C.clmulBase C.scratchBase C.n_clmul s_rt)
    (hsrt_mem : ∀ a, C.e.route.buf.streamBase ≤ a →
      a < C.e.route.buf.streamBase + packedWords C.totalBits 1 C.w → s_rt.mem a = s.mem a)
    (hw_mod : Memory.Modifies (Set.Ico C.e.route.buf.streamBase
      (C.e.route.buf.streamBase + packedWords C.totalBits 1 C.w)) s_rt s_w)
    (htup_w : readItemTuple C.e.route.buf s_w.mem (C.e.route.lo + k) = C.routedTuple ⟨k, hk⟩)
    (hw_disj : ∀ off width,
      off + width ≤ itemSlotBitOff C.e.route.buf (C.e.route.lo + k) ∨
        itemDoneBitOff C.e.route.buf (C.e.route.lo + k) ≤ off →
      readBitsAt C.e.route.buf.streamBase off width C.w s_w.mem =
        readBitsAt C.e.route.buf.streamBase off width C.w s_rt.mem)
    (hwb_mod : Memory.Modifies (Set.Ico C.e.route.cnt.streamBase
      (C.e.route.cnt.streamBase + packedWords C.totalBits 1 C.w)) s_w s_wb)
    (hs_wb : s_wb =
      { mem := writeBitsAt C.e.route.cnt.streamBase
          (C.e.route.cnt.cntBitOff + (C.bkt ⟨k, hk⟩).val * C.e.route.cnt.cntBits)
          C.e.route.cnt.cntBits C.w s_w.mem (curCnt + 1),
        frontier := s_w.frontier })
    (hcnt_le : curCnt < C.e.route.len) :
    s_wb.frontier = C.s₀.frontier ∧ Memory.WellFormed C.w s_wb ∧
    SeedEvalReady P C.w C.totalBits C.e.route.buf.streamBase
      C.clmulBase C.scratchBase C.n_clmul s_wb ∧
    readItemTuple C.e.route.buf s_wb.mem (C.e.route.lo + k) = C.routedTuple ⟨k, hk⟩ ∧
    readBitsAt C.e.route.cnt.streamBase
      (C.e.route.cnt.cntBitOff + (C.bkt ⟨k, hk⟩).val * C.e.route.cnt.cntBits)
      C.e.route.cnt.cntBits C.w s_wb.mem = curCnt + 1 ∧
    (∀ c : Fin C.e.route.cnt.numBuckets, c ≠ C.bkt ⟨k, hk⟩ →
      readBitsAt C.e.route.cnt.streamBase
        (C.e.route.cnt.cntBitOff + c.val * C.e.route.cnt.cntBits)
        C.e.route.cnt.cntBits C.w s_wb.mem =
        readBitsAt C.e.route.cnt.streamBase
          (C.e.route.cnt.cntBitOff + c.val * C.e.route.cnt.cntBits)
          C.e.route.cnt.cntBits C.w s.mem) ∧
    (∀ j < C.e.route.len, j ≠ k →
      readItemTuple C.e.route.buf s_wb.mem (C.e.route.lo + j) =
        readItemTuple C.e.route.buf s.mem (C.e.route.lo + j)) ∧
    ∀ off width, off < C.totalBits →
      (off + width ≤ itemSlotBitOff C.e.route.buf (C.e.route.lo + k) ∨
        itemDoneBitOff C.e.route.buf (C.e.route.lo + k) ≤ off) →
      (off + width ≤ C.e.route.cnt.cntBitOff ∨
        C.e.route.cnt.cntBitOff + C.e.route.cnt.numBuckets * C.e.route.cnt.cntBits ≤ off) →
      readBitsAt C.e.route.buf.streamBase off width C.w s_wb.mem =
        readBitsAt C.e.route.buf.streamBase off width C.w s.mem := by
  subst hs_wb
  have hst := C.he.2.2.2.1
  let cOff := C.e.route.cnt.cntBitOff + (C.bkt ⟨k, hk⟩).val * C.e.route.cnt.cntBits
  have hpres : ∀ off width, off < C.totalBits →
      (off + width ≤ itemSlotBitOff C.e.route.buf (C.e.route.lo + k) ∨
        itemDoneBitOff C.e.route.buf (C.e.route.lo + k) ≤ off) →
      (off + width ≤ C.e.route.cnt.cntBitOff ∨
        C.e.route.cnt.cntBitOff + C.e.route.cnt.numBuckets * C.e.route.cnt.cntBits ≤ off) →
      readBitsAt C.e.route.buf.streamBase off width C.w
          (writeBitsAt C.e.route.cnt.streamBase cOff C.e.route.cnt.cntBits C.w s_w.mem
            (curCnt + 1)) =
        readBitsAt C.e.route.buf.streamBase off width C.w s.mem := fun off width htb hsi hsc => by
    have hmb := Nat.mul_le_mul_right C.e.route.cnt.cntBits (C.bkt ⟨k, hk⟩).isLt
    exact routeStep_mem_disj C.w_pos C.hsb hsrt_mem hw_disj htb hsi
      (hsc.elim (fun ha => Or.inr (ha.trans (Nat.le_add_right _ _))) fun hb => Or.inl (by
        stride_omega))
  refine ⟨hfr_w.trans (hrr_fr.trans hfr_s), hwf_w.writeBitsAt C.hce.2.2.1 _, ?_, ?_,
    readBitsAt_writeBitsAt_self _ _ _ _ _ ((by omega : curCnt + 1 ≤ C.e.route.len).trans_lt
      C.hlen_c), fun c hc => ?_, fun j hj hne => ?_, hpres⟩
  · refine hrr_rdy.congr_outside (hfr_w.symm ▸ le_rfl) fun a h1' h2' => ?_
    have ha_lt : a < s_rt.frontier := lt_of_lt_of_le (by omega) hrr_rdy.hfr_cl
    exact (hwb_mod.2 a (hfr_w ▸ ha_lt) (C.hsb ▸ Set.disjoint_right.mp C.hdisj_cl ⟨h1', h2'⟩)).trans
      (hw_mod.2 a ha_lt (Set.disjoint_right.mp C.hdisj_cl ⟨h1', h2'⟩))
  · rw [readItemTuple_congr fun off width h1 h2 => ?_, htup_w]
    rw [C.he.1, C.hsb]
    exact readBitsAt_writeBitsAt_of_disjoint C.w_pos
      (routeStep_item_disj_cnt hst C.hdisj_ic hk (C.bkt ⟨k, hk⟩).isLt h1 h2) s_w.mem _
  · have hmc := Nat.mul_le_mul_right C.e.route.cnt.cntBits c.isLt
    have hmb := Nat.mul_le_mul_right C.e.route.cnt.cntBits (C.bkt ⟨k, hk⟩).isLt
    have h_disj := routeStep_mem_disj
      (cOff := C.e.route.cnt.cntBitOff + (C.bkt ⟨k, hk⟩).val * C.e.route.cnt.cntBits)
      (val := curCnt + 1) C.w_pos C.hsb hsrt_mem hw_disj (C.cnt_lt c)
      (routeStep_cnt_disj_slot hst C.hdisj_ic hk c.isLt)
      ((Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hc)).elim
        (fun _ => Or.inr (by stride_omega)) fun _ => Or.inl (by stride_omega))
    rwa [← C.hsb] at h_disj
  · refine readItemTuple_congr fun off width h1 h2 => C.he.1 ▸ hpres off width (by
        dsimp only [itemDoneBitOff] at h2
        have := C.hlo_len
        have := C.he.2.2.2.2.1
        stride_omega)
      (by
        rcases itemSlot_disjoint_of_ne hst (by omega : C.e.route.lo + j ≠ C.e.route.lo + k)
          with hlt | hgt <;> [left; right] <;> omega)
      (routeSlice_disj_interval hst C.hdisj_ic hj h1 h2)

private theorem routeItemStep_pre_of_witnesses {P : TreeSchedule} (C : RouteSliceCtx P)
    {s s_id s_rt s_w : Memory.State} {k idVal rOut curCnt : ℕ} (hk : k < C.e.route.len)
    (hfr_s : s.frontier = C.s₀.frontier)
    (hr_s : SeedEvalReady P C.w C.totalBits C.e.route.buf.streamBase
      C.clmulBase C.scratchBase C.n_clmul s)
    (hcur_eq : readItemTuple C.e.route.buf s.mem (C.e.route.lo + k) =
      readItemTuple C.e.route.buf C.s₀.mem (C.e.route.lo + k))
    (hid_pre : IdCompressorPre C.w (C.e.route.tp, ((readItemTuple C.e.route.buf C.s₀.mem
      (C.e.route.lo + k)).f0, (readItemTuple C.e.route.buf C.s₀.mem (C.e.route.lo + k)).f1)) s)
    (hid_res : ((Memory.spec 0).clientResult s (idCompressorGenProg (C.e.route.tp,
      ((readItemTuple C.e.route.buf C.s₀.mem (C.e.route.lo + k)).f0,
       (readItemTuple C.e.route.buf C.s₀.mem (C.e.route.lo + k)).f1)))).1 = idVal)
    (hid_st : (Memory.spec 0).clientState s (idCompressorGenProg (C.e.route.tp,
      ((readItemTuple C.e.route.buf C.s₀.mem (C.e.route.lo + k)).f0,
       (readItemTuple C.e.route.buf C.s₀.mem (C.e.route.lo + k)).f1))) = s_id)
    (hid_fr : s_id.frontier = s.frontier)
    (hz_eq : idVal >>> C.e.route.branchBits = C.hiB ⟨k, hk⟩)
    (hrr_pre : RouterRoundPre C.w (C.e.route.rp, C.hiB ⟨k, hk⟩) s_id)
    (hrr_res : (Memory.spec 0).clientResult s_id
      (routerRoundGenProg (C.e.route.rp, C.hiB ⟨k, hk⟩)) = rOut)
    (hrr_st : (Memory.spec 0).clientState s_id
      (routerRoundGenProg (C.e.route.rp, C.hiB ⟨k, hk⟩)) = s_rt)
    (hr_lt : rOut < 2 ^ P.branchBits C.ℓ) (hrr_fr : s_rt.frontier = s_id.frontier)
    (hb_eq : (idVal &&& C.e.route.maskBranch) ^^^ rOut = (C.bkt ⟨k, hk⟩).val)
    (hw_st : (Memory.spec 0).clientState s_rt (writeItemTupleGenProg ((C.e.route.buf,
      C.e.route.lo + k), C.routedTuple ⟨k, hk⟩)) = s_w)
    (hfr_w : s_w.frontier = s_rt.frontier)
    (hcnt_sw : readBitsAt C.e.route.cnt.streamBase (C.e.route.cnt.cntBitOff +
      (C.bkt ⟨k, hk⟩).val * C.e.route.cnt.cntBits) C.e.route.cnt.cntBits C.w s_w.mem = curCnt)
    (hcnt_le : curCnt < C.e.route.len) :
    RouteItemStepPre C.w (C.e.route, k) s := by
  let iF : Fin C.e.route.len := ⟨k, hk⟩
  refine ⟨C.totalBits, C.cap, C.he.of_frontier hfr_s.symm.le, C.hce.of_frontier hfr_s.symm.le,
    C.hlo_len, hk, C.hbb_eq ▸ hr_s.branchBits_lt C.hℓ, C.hmb_eq, C.hnb_eq,
    hcur_eq ▸ hid_pre, ?_⟩
  rw [hcur_eq, hid_res, hid_st]
  dsimp only
  rw [hz_eq]
  refine ⟨(C.hx_rep iF).2.2.elim (fun h11 => Or.inl (C.hilo.trans (ite_eq_left h11)))
    fun h => Or.inr (Nat.shiftLeft_eq _ C.e.route.remPrev ▸ h), hrr_pre, ?_⟩
  rw [hrr_res, hrr_st, hb_eq, C.qCur_eq iF, C.xL_eq iF, C.xR_eq iF]
  dsimp only [RouteSliceCtx.routedTuple] at hw_st
  dsimp only [iF]
  rw [hw_st]
  exact ⟨C.hbb_eq ▸ hr_lt, hrr_fr.trans hid_fr, hfr_w.trans (hrr_fr.trans hid_fr),
    (C.routedTuple_ltPow iF).2.2.2.1, hcnt_sw ▸ (by omega : curCnt + 1 ≤ C.e.route.len).trans_lt
      C.hlen_c⟩

private theorem routeItemStep_ft {P : TreeSchedule} (C : RouteSliceCtx P)
    {s : Memory.State} {k curCnt : ℕ} (hk : k < C.e.route.len)
    (hfr_s : s.frontier = C.s₀.frontier) (hwf_s : Memory.WellFormed C.w s)
    (hr_s : SeedEvalReady P C.w C.totalBits C.e.route.buf.streamBase
      C.clmulBase C.scratchBase C.n_clmul s)
    (hcur_eq : readItemTuple C.e.route.buf s.mem (C.e.route.lo + k) =
      readItemTuple C.e.route.buf C.s₀.mem (C.e.route.lo + k))
    (hid_s : extractIdSeed P C.ℓ C.e.route.buf.streamBase C.nodeBitOff C.n_clmul C.w s.mem = C.idS)
    (hr_s_eq : extractRouterSeed P C.ℓ C.e.route.buf.streamBase (C.nodeBitOff + C.idB)
      C.n_clmul C.w s.mem = C.rS)
    (hcnt_le : curCnt < C.e.route.len)
    (hcnt_b : readBitsAt C.e.route.cnt.streamBase
      (C.e.route.cnt.cntBitOff + (C.bkt ⟨k, hk⟩).val * C.e.route.cnt.cntBits)
      C.e.route.cnt.cntBits C.w s.mem = curCnt) :
    RouteItemStepPre C.w (C.e.route, k) s ∧
    Memory.FramedTriple C.w s (routeItemStepProg (C.e.route, k))
      (idCompressorCostBound P C.ℓ C.n_clmul + routerRoundCostBound P C.ℓ C.n_clmul + 42)
      C.S_step fun res s' =>
        res = k + 1 ∧ s'.frontier = C.s₀.frontier ∧ Memory.WellFormed C.w s' ∧
        SeedEvalReady P C.w C.totalBits C.e.route.buf.streamBase
          C.clmulBase C.scratchBase C.n_clmul s' ∧
        readItemTuple C.e.route.buf s'.mem (C.e.route.lo + k) = C.routedTuple ⟨k, hk⟩ ∧
        readBitsAt C.e.route.cnt.streamBase
          (C.e.route.cnt.cntBitOff + (C.bkt ⟨k, hk⟩).val * C.e.route.cnt.cntBits)
          C.e.route.cnt.cntBits C.w s'.mem = curCnt + 1 ∧
        (∀ c : Fin C.e.route.cnt.numBuckets, c ≠ C.bkt ⟨k, hk⟩ →
          readBitsAt C.e.route.cnt.streamBase
            (C.e.route.cnt.cntBitOff + c.val * C.e.route.cnt.cntBits)
            C.e.route.cnt.cntBits C.w s'.mem =
            readBitsAt C.e.route.cnt.streamBase
              (C.e.route.cnt.cntBitOff + c.val * C.e.route.cnt.cntBits)
              C.e.route.cnt.cntBits C.w s.mem) ∧
        (∀ j < C.e.route.len, j ≠ k →
          readItemTuple C.e.route.buf s'.mem (C.e.route.lo + j) =
            readItemTuple C.e.route.buf s.mem (C.e.route.lo + j)) ∧
        ∀ off width, off < C.totalBits →
          (off + width ≤ itemSlotBitOff C.e.route.buf (C.e.route.lo + k) ∨
            itemDoneBitOff C.e.route.buf (C.e.route.lo + k) ≤ off) →
          (off + width ≤ C.e.route.cnt.cntBitOff ∨
            C.e.route.cnt.cntBitOff + C.e.route.cnt.numBuckets * C.e.route.cnt.cntBits ≤ off) →
          readBitsAt C.e.route.buf.streamBase off width C.w s'.mem =
            readBitsAt C.e.route.buf.streamBase off width C.w s.mem := by
  let iF : Fin C.e.route.len := ⟨k, hk⟩
  let t₀ := readItemTuple C.e.route.buf C.s₀.mem (C.e.route.lo + k)
  let cOff := C.e.route.cnt.cntBitOff + (C.bkt iF).val * C.e.route.cnt.cntBits
  have hr_tup := C.readItem_ft hk hfr_s hcur_eq
  obtain ⟨hid_pre, hid_ft⟩ := idCompressorProg_spec (seedBitOff := C.nodeBitOff) hr_s hwf_s C.h1
    C.hℓ.le ((Nat.le_add_right _ (P.routerSeedBits C.ℓ)).trans C.routerSeed_bd)
    ⟨t₀.f0, (C.hx_rep iF).1⟩ ⟨t₀.f1, (C.hx_rep iF).2.1⟩
    ((readItemTuple_ltPow _ _ _).2.1.trans_le (Nat.pow_le_pow_right Nat.two_pos C.he.2.2.1))
  rw [← C.htp_eq] at hid_pre hid_ft
  obtain ⟨idPair, s_id, hid_res, hid_st, hid_eq, -, hid_out, hid_fr, hid_wf, hid_rdy,
    hid_mem, _⟩ := (hid_ft.frame_mono (S' := C.S_step)
    (Set.subset_union_of_subset_left Set.subset_union_left _)).exists_eq
  have hid_val : idPair.1 = (C.idHead iF).val := by
    simp only [hid_out, FeistelPerm.idCompressorPerm_apply, FeistelPerm.feistelPair,
      ← FeistelPerm.idCompressorHead_apply, hid_s, RouteSliceCtx.idHead, t₀, iF]
  have hz_eq : idPair.1 >>> C.e.route.branchBits = C.hiB iF := by
    simp only [hid_val, Nat.shiftRight_eq_div_pow, C.hbb_eq, RouteSliceCtx.hiB]
  have hrr := routerRoundProg_spec (seedBitOff := C.nodeBitOff + C.idB) hid_rdy hid_wf C.hℓ
    C.routerSeed_bd ⟨C.hiB iF, C.hiB_lt iF⟩ ((Nat.div_le_self _ _).trans_lt (C.idHead_w iF))
  have hrp : C.e.route.rp = mkRouterEvalParams P C.ℓ C.w C.e.route.buf.streamBase
      (C.nodeBitOff + C.idB) C.clmulBase C.scratchBase C.n_clmul := C.hrp_eq
  obtain ⟨hrr_pre, hrr_ft⟩ := hrp.symm ▸ hrr
  obtain ⟨r_out, s_rt, hrr_res, hrr_st, hrr_eq, -, hrr_out, hrr_fr, hrr_wf, hrr_rdy,
    hrr_mem, _⟩ := (hrr_ft.frame_mono (S' := C.S_step)
    (Set.subset_union_of_subset_left Set.subset_union_right _)).exists_eq
  have hrS_id : extractRouterSeed P C.ℓ C.e.route.buf.streamBase (C.nodeBitOff + C.idB)
      C.n_clmul C.w s_id.mem = C.rS :=
    (routeSeeds_eq_of_disj hr_s C.h1 C.hℓ C.hseed_bd fun pos _ hhi =>
      readBitsAt_congr C.w_pos (hhi.trans_le C.hseed_bd) hid_mem).2.trans hr_s_eq
  have hb_eq : (idPair.1 &&& C.e.route.maskBranch) ^^^ r_out = (C.bkt iF).val := by
    rw [C.hmb_eq, C.hbb_eq, Nat.and_two_pow_sub_one_eq_mod, hid_val, hrr_out, hrS_id]
    rfl
  have hsrt_mem : ∀ a, C.e.route.buf.streamBase ≤ a →
      a < C.e.route.buf.streamBase + packedWords C.totalBits 1 C.w → s_rt.mem a = s.mem a :=
    fun a h1' h2' => (hrr_mem a h1' h2').trans (hid_mem a h1' h2')
  have hw_ft := C.writeItem_ft hk hrr_wf (hrr_fr.trans (hid_fr.trans hfr_s))
  obtain ⟨⟨⟩, s_w, -, hw_st, hw_eq, hw_mod, -, hfr_w, hwf_w, htup_w, hw_disj⟩ := hw_ft.exists_eq
  have hfr_sw : s_w.frontier = C.s₀.frontier := hfr_w.trans (hrr_fr.trans (hid_fr.trans hfr_s))
  have hcnt_sw : readBitsAt C.e.route.cnt.streamBase cOff C.e.route.cnt.cntBits C.w s_w.mem =
      curCnt := by
    rw [C.hsb, hw_disj _ _ (routeStep_cnt_disj_slot C.he.2.2.2.1 C.hdisj_ic hk (C.bkt iF).isLt),
      readBitsAt_congr C.w_pos (C.cnt_lt (C.bkt iF)) hsrt_mem, ← C.hsb, hcnt_b]
  have hrb := C.readCnt_ft hfr_sw hcnt_sw
  have hwb := writeBitsAtGenProg_framedTriple_unit (w := C.w) (base := C.e.route.cnt.streamBase)
    (endBit := C.totalBits) (bitPos := cOff) (width := C.e.route.cnt.cntBits) (val := curCnt + 1)
    C.hce.2.2.1 (C.cnt_lt (C.bkt iF)) hwf_w (hfr_sw.symm ▸ C.hce.2.2.2.2.2)
  obtain ⟨_, s_wb, -, -, hwb_eq, hwb_mod, -, hs_wb⟩ := hwb.exists_eq
  rw [C.hsb] at hwb_eq
  refine ⟨routeItemStep_pre_of_witnesses C hk hfr_s hr_s hcur_eq hid_pre (congrArg Prod.fst hid_res)
    hid_st hid_fr hz_eq hrr_pre hrr_res hrr_st (hrr_out ▸ (P.routerRound C.ℓ _ _).isLt)
    hrr_fr hb_eq hw_st hfr_w hcnt_sw hcnt_le, ?_⟩
  dsimp only [routeItemStepProg]
  rcases C.lvlOne_cases iF t₀ rfl with ⟨hiso, hq⟩ | ⟨hiso, hq⟩
  all_goals
    rw [RouteSliceCtx.routedTuple, hq] at hw_eq
    framed_triple [hiso, pure_bind, hz_eq, hb_eq, C.xL_eq iF, C.xR_eq iF, C.hce.1, C.hsb]
    exact ⟨rfl, routeStep_write_post C hk hfr_s hwf_w (hrr_fr.trans hid_fr) hfr_w hrr_rdy
      hsrt_mem hw_mod htup_w hw_disj hwb_mod hs_wb hcnt_le⟩

private theorem routeItemsLoop_spec {P : TreeSchedule} (C : RouteSliceCtx P)
    {s₁ : Memory.State} (hfr₁ : s₁.frontier = C.s₀.frontier) (hwf₁ : Memory.WellFormed C.w s₁)
    (hr₁ : SeedEvalReady P C.w C.totalBits C.e.route.buf.streamBase
      C.clmulBase C.scratchBase C.n_clmul s₁)
    (hcnt0 : ∀ b : Fin C.e.route.cnt.numBuckets,
      readBitsAt C.e.route.cnt.streamBase
        (C.e.route.cnt.cntBitOff + b.val * C.e.route.cnt.cntBits)
        C.e.route.cnt.cntBits C.w s₁.mem = 0)
    (htup1 : ∀ i : Fin C.e.route.len,
      readItemTuple C.e.route.buf s₁.mem (C.e.route.lo + i.val) =
        readItemTuple C.e.route.buf C.s₀.mem (C.e.route.lo + i.val))
    (hid1 : extractIdSeed P C.ℓ C.e.route.buf.streamBase C.nodeBitOff C.n_clmul C.w s₁.mem =
      C.idS)
    (hr1 : extractRouterSeed P C.ℓ C.e.route.buf.streamBase (C.nodeBitOff + C.idB)
      C.n_clmul C.w s₁.mem = C.rS) :
    iterationSafe routeItemStepProg RouteItemStepPre C.w C.e.route C.e.route.len 0 s₁ ∧
    Memory.FramedTriple C.w s₁ (routeItemsLoopProg ((C.e.route, 0), C.e.route.len))
      (C.e.route.len * (idCompressorCostBound P C.ℓ C.n_clmul +
        routerRoundCostBound P C.ℓ C.n_clmul + 42)) C.S_step fun _ s' =>
      s'.frontier = C.s₀.frontier ∧ Memory.WellFormed C.w s' ∧
      SeedEvalReady P C.w C.totalBits C.e.route.buf.streamBase
        C.clmulBase C.scratchBase C.n_clmul s' ∧
      (∀ i : Fin C.e.route.len,
        readItemTuple C.e.route.buf s'.mem (C.e.route.lo + i.val) = C.routedTuple i) ∧
      (∀ b : Fin C.e.route.cnt.numBuckets,
        readBitsAt C.e.route.cnt.streamBase
          (C.e.route.cnt.cntBitOff + b.val * C.e.route.cnt.cntBits)
          C.e.route.cnt.cntBits C.w s'.mem = bucketCount C.bkt b) ∧
      C.disjAgree s₁ s' := by
  let inv (k cur : ℕ) (s : Memory.State) : Prop :=
    cur = k ∧ s.frontier = C.s₀.frontier ∧ Memory.WellFormed C.w s ∧
    SeedEvalReady P C.w C.totalBits C.e.route.buf.streamBase
      C.clmulBase C.scratchBase C.n_clmul s ∧
    (∀ j : Fin C.e.route.len, j.val < k →
      readItemTuple C.e.route.buf s.mem (C.e.route.lo + j.val) = C.routedTuple j) ∧
    (∀ j : Fin C.e.route.len, k ≤ j.val →
      readItemTuple C.e.route.buf s.mem (C.e.route.lo + j.val) =
        readItemTuple C.e.route.buf C.s₀.mem (C.e.route.lo + j.val)) ∧
    (∀ b : Fin C.e.route.cnt.numBuckets,
      readBitsAt C.e.route.cnt.streamBase
        (C.e.route.cnt.cntBitOff + b.val * C.e.route.cnt.cntBits)
        C.e.route.cnt.cntBits C.w s.mem = bucketSeen C.bkt k b) ∧
    C.disjAgree s₁ s
  unfold routeItemsLoopProg
  refine (fun ⟨hsafe, hft⟩ => ⟨hsafe, hft.mono (Nat.mul_comm _ _).le fun _ _ h => h⟩)
    (Memory.FramedTriple.iterate inv
      ⟨rfl, hfr₁, hwf₁, hr₁, fun _ h => absurd h (Nat.not_lt_zero _), fun j _ => htup1 j,
        fun b => by rw [bucketSeen_zero C.bkt b, hcnt0 b], fun _ _ _ _ _ => rfl⟩
      (fun k hk cur s ⟨hcur, hfr_s, hwf_s, hr_s, hdone, hrem, hcnt_s, hdisj_s⟩ _ => by
        subst cur
        let iF : Fin C.e.route.len := ⟨k, hk⟩
        have hsb_d := C.hseed_bd
        obtain ⟨hid_s, hr_s_eq⟩ := routeSeeds_eq_of_disj hr₁ C.h1 C.hℓ hsb_d
          fun pos _ _ => hdisj_s pos 1 (by omega)
            (C.hdisj_si.elim (fun ha => Or.inl (by omega)) (fun hb => Or.inr (by omega)))
            (C.hdisj_sc.elim (fun ha => Or.inl (by omega)) (fun hb => Or.inr (by omega)))
        have hseen_lt : bucketSeen C.bkt k (C.bkt iF) < C.e.route.len :=
          (bucketRank_lt_count C.bkt iF).trans_le
            ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin _))
        obtain ⟨hpre, hstep⟩ := routeItemStep_ft C hk hfr_s hwf_s hr_s (hrem iF le_rfl)
          (hid_s.trans hid1) (hr_s_eq.trans hr1) hseen_lt (hcnt_s (C.bkt iF))
        refine ⟨hpre, hstep.mono le_rfl fun r s' ⟨hr_eq, hfr', hwf', hr', htup', hcnt_b,
            hcnt_ne, hother, hdisj'⟩ => ⟨hr_eq, hfr', hwf', hr', fun j hj => ?_,
            fun j hj => (hother j.val j.isLt (by omega)).trans (hrem j (by omega)),
            fun c => ?_, fun off width htb hsi hsc => ?_⟩⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
          · exact (hother j.val j.isLt hlt.ne).trans (hdone j hlt)
          · exact (Fin.ext heq : j = iF) ▸ htup'
        · rw [bucketSeen_succ C.bkt hk c]
          by_cases hcb : C.bkt iF = c
          · subst hcb
            rw [ite_eq_left rfl]
            exact hcnt_b
          · rw [ite_eq_right hcb, Nat.add_zero, hcnt_ne c (Ne.symm hcb), hcnt_s c]
        · exact (hdisj' off width htb
            (hsi.elim (fun ha => Or.inl (ha.trans (by
                dsimp only [itemSlotBitOff]
                have := C.he.2.2.2.1
                stride_omega)))
              (fun hb => Or.inr (le_trans (by
                dsimp only [itemSlotBitOff, itemDoneBitOff]
                have := C.he.2.2.2.1
                stride_omega) hb))) hsc).trans
            (hdisj_s off width htb hsi hsc))
      fun _ _ ⟨_, hfr, hwf, hr', hdone, _, hcnt_n, hdisj⟩ _ =>
        ⟨hfr, hwf, hr', fun i => hdone i i.isLt,
          fun b => (hcnt_n b).trans (bucketSeen_eq_bucketCount C.bkt b), hdisj⟩)

/-- Full single-node inner-slice routing specification for `routeNodeSliceGenProg e`: zeros
bucket counters, routes every item in `[e.route.lo, e.route.lo + e.route.len)` (`1 ≤ ℓ < depth`),
computes exclusive bucket prefix sums, builds the stable rank permutation `bucketRankPerm bkt`,
and permutes the item buffer in place so each child `b < 2 ^ P.branchBits ℓ` occupies
`[lo + bucketPrefix bkt b, lo + bucketPrefix bkt b + bucketCount bkt b)`. -/
theorem routeNodeSlice_spec {P : TreeSchedule}
    {w totalBits cap clmulBase scratchBase n_clmul nodeBitOff ℓ : ℕ}
    {e : RouteNodeSliceEnv} {s₀ : Memory.State}
    (hwf₀ : Memory.WellFormed w s₀) (he : ItemBufValid w totalBits cap e.route.buf s₀)
    (hce : BucketCntValid w totalBits e.route.cnt s₀)
    (hsb : e.route.cnt.streamBase = e.route.buf.streamBase)
    (hr : SeedEvalReady P w totalBits e.route.buf.streamBase clmulBase scratchBase n_clmul s₀)
    (hdisj_cl : Disjoint (Set.Ico e.route.buf.streamBase
        (e.route.buf.streamBase + packedWords totalBits 1 w))
      (Set.Ico clmulBase (clmulBase +
        packedWords (2 ^ (2 * clmulChunkBits n_clmul)) (2 * clmulChunkBits n_clmul) w)))
    (h1 : 1 ≤ ℓ) (hℓ : ℓ < P.depth)
    (hlo_len : e.route.lo + e.route.len ≤ cap) (hlen_c : e.route.len < 2 ^ e.route.cnt.cntBits)
    (hpb1 : 1 ≤ e.ptrBits) (hpbw : e.ptrBits ≤ w) (hlen_p : e.route.len ≤ 2 ^ e.ptrBits)
    (htbd : e.tgtBitOff + e.route.len * e.ptrBits ≤ totalBits)
    (hilo : e.route.isLvlOne = if ℓ = 1 then 1 else 0)
    (hbb_eq : e.route.branchBits = P.branchBits ℓ)
    (hmb_eq : e.route.maskBranch = 2 ^ e.route.branchBits - 1)
    (hnb_eq : e.route.cnt.numBuckets = 2 ^ e.route.branchBits)
    (hids_eq : e.route.idBitsSucc = P.idBits (ℓ + 1))
    (hmids_eq : e.route.maskIdSucc = 2 ^ e.route.idBitsSucc - 1)
    (hseed_bd : nodeBitOff + P.nodeHashSeedBits ℓ ≤ totalBits)
    (hdisj_si : nodeBitOff + P.nodeHashSeedBits ℓ ≤ itemSlotBitOff e.route.buf e.route.lo ∨
      itemSlotBitOff e.route.buf (e.route.lo + e.route.len) ≤ nodeBitOff)
    (hdisj_sc : nodeBitOff + P.nodeHashSeedBits ℓ ≤ e.route.cnt.cntBitOff ∨
      e.route.cnt.cntBitOff + e.route.cnt.numBuckets * e.route.cnt.cntBits ≤ nodeBitOff)
    (hdisj_ic : itemSlotBitOff e.route.buf (e.route.lo + e.route.len) ≤ e.route.cnt.cntBitOff ∨
      e.route.cnt.cntBitOff + e.route.cnt.numBuckets * e.route.cnt.cntBits ≤
        itemSlotBitOff e.route.buf e.route.lo)
    (hdisj_it : itemSlotBitOff e.route.buf (e.route.lo + e.route.len) ≤ e.tgtBitOff ∨
      e.tgtBitOff + e.route.len * e.ptrBits ≤ itemSlotBitOff e.route.buf e.route.lo)
    (hdisj_tc : e.tgtBitOff + e.route.len * e.ptrBits ≤ e.route.cnt.cntBitOff ∨
      e.route.cnt.cntBitOff + e.route.cnt.numBuckets * e.route.cnt.cntBits ≤ e.tgtBitOff)
    (htp_eq : e.route.tp = mkIdTriParams P ℓ w e.route.buf.streamBase nodeBitOff
      clmulBase scratchBase n_clmul)
    (hrp_eq : e.route.rp = mkRouterEvalParams P ℓ w e.route.buf.streamBase
      (nodeBitOff + FeistelPerm.idCompressorSeedBits (P.idBits ℓ) (P.idCompRightUniv ℓ))
      clmulBase scratchBase n_clmul)
    (hb_fb : e.route.baseChild + 2 ^ P.branchBits ℓ ≤ 2 ^ e.route.buf.fieldBits)
    (hids_fb : P.idBits (ℓ + 1) ≤ e.route.buf.fieldBits)
    (hrem_fb : P.remBits ℓ ≤ e.route.buf.fieldBits)
    (hx_rep : ∀ i : Fin e.route.len,
      let t := readItemTuple e.route.buf s₀.mem (e.route.lo + i.val)
      t.f0 < 2 ^ P.idBits ℓ ∧ t.f1 < P.idCompRightUniv ℓ ∧
      (ℓ = 1 ∨ t.f2 * 2 ^ e.route.remPrev + t.f1 < 2 ^ e.route.buf.fieldBits)) :
    let idB := FeistelPerm.idCompressorSeedBits (P.idBits ℓ) (P.idCompRightUniv ℓ)
    let idS := extractIdSeed P ℓ e.route.buf.streamBase nodeBitOff n_clmul w s₀.mem
    let rS := extractRouterSeed P ℓ e.route.buf.streamBase (nodeBitOff + idB) n_clmul w s₀.mem
    let idVal : Fin e.route.len → ℕ := fun i =>
      let t := readItemTuple e.route.buf s₀.mem (e.route.lo + i.val)
      (FeistelPerm.idCompressorHead (P.idBits ℓ) (P.idCompRightUniv ℓ)
        idS (⟨t.f0, (hx_rep i).1⟩, ⟨t.f1, (hx_rep i).2.1⟩)).val
    let hiB : Fin e.route.len → ℕ := fun i => idVal i / 2 ^ P.branchBits ℓ
    let bkt : Fin e.route.len → Fin e.route.cnt.numBuckets := fun i =>
      ⟨(idVal i % 2 ^ P.branchBits ℓ) ^^^
        (P.routerRound ℓ rS ⟨hiB i, by
          dsimp only [hiB]
          rw [← Nat.shiftRight_eq_div_pow]
          exact stepCoord_xR_lt h1 hℓ
            (FeistelPerm.idCompressorHead (P.idBits ℓ) (P.idCompRightUniv ℓ) idS
              (⟨(readItemTuple e.route.buf s₀.mem (e.route.lo + i.val)).f0, (hx_rep i).1⟩,
               ⟨(readItemTuple e.route.buf s₀.mem (e.route.lo + i.val)).f1,
                (hx_rep i).2.1⟩))⟩).val,
        by
          rw [hnb_eq, hbb_eq]
          exact Nat.xor_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos _)) (Fin.isLt _)⟩
    let S := triScratchSet w e.route.tp ∪ routerScratchSet w e.route.rp ∪
      Set.Ico e.route.buf.streamBase (e.route.buf.streamBase + packedWords totalBits 1 w)
    RouteNodeSlicePre w e s₀ ∧
    Memory.FramedTriple w s₀ (routeNodeSliceGenProg e)
      (10 * e.route.cnt.numBuckets +
        e.route.len * (idCompressorCostBound P ℓ n_clmul +
          routerRoundCostBound P ℓ n_clmul + 184)) S fun _ s' =>
      s'.frontier = s₀.frontier ∧ Memory.WellFormed w s' ∧
      SeedEvalReady P w totalBits e.route.buf.streamBase clmulBase scratchBase n_clmul s' ∧
      (∀ i : Fin e.route.len,
        let t₀ := readItemTuple e.route.buf s₀.mem (e.route.lo + i.val)
        let qCur := if ℓ = 1 then t₀.f1 else t₀.f2 * 2 ^ e.route.remPrev + t₀.f1
        readItemTuple e.route.buf s'.mem (e.route.lo + (bucketRankPerm bkt i).val) =
          { t₀ with
            f0 := hiB i % 2 ^ P.idBits (ℓ + 1), f1 := hiB i / 2 ^ P.idBits (ℓ + 1),
            f2 := qCur, f3 := e.route.baseChild + (bkt i).val }) ∧
      (∀ off width, off < totalBits →
        (off + width ≤ itemSlotBitOff e.route.buf e.route.lo ∨
          itemSlotBitOff e.route.buf (e.route.lo + e.route.len) ≤ off) →
        (off + width ≤ e.route.cnt.cntBitOff ∨
          e.route.cnt.cntBitOff + e.route.cnt.numBuckets * e.route.cnt.cntBits ≤ off) →
        (off + width ≤ e.tgtBitOff ∨ e.tgtBitOff + e.route.len * e.ptrBits ≤ off) →
        readBitsAt e.route.buf.streamBase off width w s'.mem =
          readBitsAt e.route.buf.streamBase off width w s₀.mem) := by
  intro idB idS rS idVal hiB bkt S
  let C : RouteSliceCtx P :=
    ⟨w, totalBits, cap, clmulBase, scratchBase, n_clmul, nodeBitOff, ℓ, e, s₀, hwf₀, he, hce,
      hsb, hr, hdisj_cl, h1, hℓ, hlo_len, hlen_c, hpb1, hpbw, hlen_p, htbd, hilo, hbb_eq,
      hmb_eq, hnb_eq, hids_eq, hmids_eq, hseed_bd, hdisj_si, hdisj_sc, hdisj_ic, hdisj_it,
      hdisj_tc, htp_eq, hrp_eq, hb_fb, hids_fb, hrem_fb, hx_rep⟩
  obtain ⟨hz_pre, hz_ft⟩ := zeroBucketLoop_spec hce hwf₀
  obtain ⟨_, s₁, -, hs₁, hz_eq, hz_mod, hz_fr, hz_wf, hz_zero, hz_bits⟩ := hz_ft.exists_eq
  obtain ⟨hid_eq1, hr_eq1⟩ := routeSeeds_eq_of_disj hr h1 hℓ hseed_bd fun pos _ _ =>
    hsb ▸ hz_bits pos 1 (hdisj_sc.elim (fun ha => Or.inl (by omega)) (fun hb => Or.inr (by omega)))
  have htup1 := readItemTuple_eq_of_region_disj he.1 he.2.2.2.1 hdisj_ic
    (fun off width h => hsb ▸ hz_bits off width h)
  have hr_s1 := hr.congr_outside hz_fr.symm.le fun a h1' h2' =>
    hz_mod.2 a (lt_of_lt_of_le (by omega) hr.hfr_cl)
      (hsb ▸ Set.disjoint_right.mp hdisj_cl ⟨h1', h2'⟩)
  obtain ⟨hr_pre, hr_ft⟩ := routeItemsLoop_spec C hz_fr hz_wf hr_s1
    (fun b => hz_zero b.val b.isLt) htup1 hid_eq1 hr_eq1
  obtain ⟨_, s₂, -, hs₂, hr_eq, -, hr_fr, hr_wf, hr_rdy, hr_tup, hr_cnt, hr_disj⟩ := hr_ft.exists_eq
  obtain ⟨hp_pre, hp_ft⟩ := prefixSumLoop_spec (hce.of_frontier hr_fr.symm.le) hr_wf
    (bucketCount C.bkt) hr_cnt ((sum_bucketCount_eq C.bkt).symm ▸ hlen_c)
  obtain ⟨_, s₃, -, hs₃, hp_eq, hp_mod, hp_fr, hp_wf, hp_pref, hp_disj⟩ := hp_ft.exists_eq
  have htup3 := readItemTuple_eq_of_region_disj he.1 he.2.2.2.1 hdisj_ic
    (fun off width h => hsb ▸ hp_disj off width h)
  have hr_tup' (i : Fin e.route.len) := (htup3 i).trans (hr_tup i)
  obtain ⟨hb_pre, hb_ft⟩ := buildTgtPermLoop_spec
    (e := ⟨e.route.buf, e.route.cnt, e.route.lo, e.route.len, e.route.baseChild,
      e.tgtBitOff, e.ptrBits⟩)
    (he.of_frontier (hp_fr.trans hr_fr).symm.le)
    (hce.of_frontier (hp_fr.trans hr_fr).symm.le) hp_wf hsb hlo_len hpb1 hpbw htbd hdisj_it
    hdisj_ic hdisj_tc hlen_c hlen_p C.bkt (fun i => by
      have h3 := congrArg ItemTuple.f3 (hr_tup' i)
      dsimp only [readItemTuple] at h3
      exact he.1 ▸ h3) hp_pref
  obtain ⟨_, s₄, -, hs₄, hb_eq, hb_mod, hb_fr, hb_wf, hb_tgt, hb_disj⟩ := hb_ft.exists_eq
  obtain ⟨hc_pre, hc_ft⟩ := cyclePermItemsGenProg_framedTriple
    (e := ⟨e.route.buf, e.tgtBitOff, e.ptrBits, e.route.lo, e.route.len⟩)
    (he.of_frontier (hb_fr.trans (hp_fr.trans hr_fr)).symm.le) hb_wf hlo_len hpb1 hpbw htbd
    hdisj_it.symm (bucketRankPerm C.bkt) hb_tgt
  obtain ⟨⟨⟩, s₅, -, -, hc_eq, hc_mod, hfr', hwf', hperm', hdisj'⟩ := hc_ft.exists_eq
  have htup4 := readItemTuple_eq_of_two_regions_disj he.1 he.2.2.2.1 hdisj_it hdisj_ic hb_disj
  dsimp only [C] at hs₂ hs₃ hs₄
  refine ⟨⟨hz_pre, hs₁ ▸ hr_pre, ?_, ?_, ?_⟩, ?_⟩
  · rwa [hs₁, hs₂]
  · rwa [hs₁, hs₂, hs₃]
  · rwa [hs₁, hs₂, hs₃, hs₄]
  · unfold routeNodeSliceGenProg
    framed_triple [hsb]
    · exact ⟨hfr'.trans (hb_fr.trans (hp_fr.trans hr_fr)), hwf',
        routeNodeSlice_post_rdy hr_rdy hp_mod hp_fr hb_mod hb_fr hc_mod hfr'
          (hsb ▸ hdisj_cl) hdisj_cl hdisj_cl,
        fun i => (hperm' i).trans ((htup4 i).trans (hr_tup' i)),
        fun off width htb hsi hsc hst' => by
          rw [hdisj' off width hsi, hb_disj off width hst' hsc, ← hsb, hp_disj off width hsc,
            hsb, hr_disj off width htb hsi hsc, ← hsb, hz_bits off width hsc]⟩
    · dsimp only [C]
      rw [Nat.mul_add e.route.len _ 42, Nat.mul_add e.route.len _ 184]
      omega

/-! ## Section 3: Unconditional Non-Vacuity & Execution Witness -/

private def routeTestSched : TreeSchedule :=
  { univ := 8, valBound := 2, cap := 8, depth := 3, branchBits := fun _ => 1,
    nFloor := fun | 0 => 8 | 1 => 4 | 2 => 2 | _ => 1,
    delta := fun | 0 | 1 => 1 | _ => 0,
    idBits := fun | 1 => 4 | 2 => 3 | _ => 1, quotOne := 2, epsInv := 12, alphaInv := 2,
    val_pos := by decide, two_le_cap := by decide, two_le_depth := by decide,
    quotOne_pos := by decide, nFloor_zero := rfl,
    nFloor_pos := fun ℓ _ => by match ℓ with | 0 | 1 | 2 => decide | _ + 3 => exact le_rfl,
    branchBits_pos := fun _ _ => le_rfl,
    delta_lt_nFloor := fun ℓ _ _ => by match ℓ with | 0 | 1 | 2 | 3 => decide | _ + 4 => omega,
    nFloor_step_le := fun ℓ _ => by match ℓ with | 0 | 1 | 2 => decide | _ + 3 => omega,
    inner_cap_le := fun ℓ _ _ => by match ℓ with | 0 | 1 => omega | 2 => decide | _ + 3 => omega,
    root_cap_le := by decide, univ_le_padded := by decide,
    idBits_step_le := fun ℓ _ _ => by match ℓ with | 0 => omega | 1 | 2 => decide | _ + 3 => omega,
    nHigh_le_two_pow_idBits := fun ℓ _ _ => by
      match ℓ with | 0 => omega | 1 | 2 | 3 => decide | _ + 4 => omega }

private theorem routeTest_trinomialStep_le (U M : ℕ) (hU : U ≤ 32) (hM : M ≤ 5) :
    2 * 3 ^ trinomialStep U M ≤ 15 := by
  have hclog : Nat.clog 2 (max U 2) ≤ 5 :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by omega)
  have htarg : trinomialTargetBits U M ≤ 5 := max_le hclog (by omega)
  exact (two_mul_three_pow_trinomialStepAux_le _).trans (by omega)

private theorem routeTestSched_ready {s₀ : Memory.State} (hfr₀ : s₀.frontier = 1024)
    (htab₀ : ClmulTabRep 0 (clmulChunkBits 1) 64 s₀.mem) :
    SeedEvalReady routeTestSched 64 4096 512 0 256 1 s₀ := by
  have hsafe {U M : ℕ} (hU : U ≤ 32) (hM : M ≤ 5) : ScratchSafeAt 64 4096 512 0 256 1
      (effHalfLimbs 1 (trinomialStep U M)) (effChunkBits 1 (trinomialStep U M)) s₀ := by
    have hdeg := routeTest_trinomialStep_le U M hU hM
    have hmul := effHalfLimbs_mul_effChunkBits 1 (trinomialStep U M)
    have hcp := effChunkBits_pos 1 (trinomialStep U M)
    have hle := Nat.le_mul_of_pos_right (effHalfLimbs 1 (trinomialStep U M)) hcp
    have hp : packedWords (6 * effHalfLimbs 1 (trinomialStep U M))
        (effChunkBits 1 (trinomialStep U M)) 64 ≤ 256 := by
      unfold packedWords
      rw [Nat.mul_assoc, hmul]
      have hdiv : (6 * 3 ^ trinomialStep U M + 64 - 1) / 64 ≤ 254 :=
        Nat.div_le_of_le_mul (by omega)
      exact Nat.add_le_add_right hdiv 2
    exact ⟨(Nat.mul_le_mul_left 6 (by omega : effHalfLimbs 1 (trinomialStep U M) ≤ 9)).trans_lt
        (by decide),
      hfr₀ ▸ (Nat.add_le_add_left hp 256).trans (by decide),
      Or.inl (by decide), Or.inr ((Nat.add_le_add_left hp 256).trans (by decide))⟩
  exact
    { h2bTri_lt := by decide, htab := htab₀, hfit_tb := by decide,
      hfr_st := hfr₀ ▸ by decide, hfr_cl := hfr₀ ▸ by decide, hid1_lt := by decide,
      hnumNodes_fit := by decide,
      hid_tri_ready := fun ℓ _ hℓ => by
        dsimp only [TreeSchedule.idCompRightUniv, TreeSchedule.remBits, routeTestSched] at hℓ ⊢
        rcases ℓ with _ | _ | _ | _ | _ <;> first | omega | exact hsafe (by decide) (by decide)
      hrouter_tri_ready := fun ℓ hℓ _ => by
        dsimp only [TreeSchedule.routerRightUniv, routeTestSched] at hℓ ⊢
        rcases ℓ with _ | _ | _ | _ <;> first | exact hsafe (by decide) (by decide) | omega }

private theorem routeTestSched_nodeHashSeedBits_le :
    128 + routeTestSched.nodeHashSeedBits 2 ≤ 4096 := by
  have hnt : ¬FeistelPerm.childRouterThreshold routeTestSched.epsInv routeTestSched.alphaInv ≤
      routeTestSched.nLow 2 := fun hle => by
    have hn : routeTestSched.nLow 2 < 2 ^ 2 := by decide
    rw [FeistelPerm.childRouterThreshold_eq] at hle
    have hD : 4 ≤ 4 * (2 * FeistelPerm.childRouterChars routeTestSched.epsInv *
        FeistelPerm.childRouterRep routeTestSched.epsInv routeTestSched.alphaInv + 1) ^ 2 :=
      Nat.le_mul_of_pos_right 4 (Nat.pow_pos (Nat.succ_pos _))
    have hA : 1 ≤ FeistelPerm.childRouterChars routeTestSched.epsInv *
        max routeTestSched.alphaInv 1 := by
      rw [FeistelPerm.childRouterChars_eq]
      decide
    refine absurd (lt_of_lt_of_le hn (le_trans ?_ hle)) (lt_irrefl _)
    exact Nat.pow_le_pow_right Nat.two_pos
      ((((by decide : 2 ≤ 4).trans hD).trans (le_max_right _ _)).trans
        (Nat.le_mul_of_pos_left _ hA))
  have hhi : FeistelPerm.childRouterHalfInd (routeTestSched.nHigh 2) ≤ 13 := by
    have hlog := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
      (by decide : max (routeTestSched.nHigh 2) 2 ≤ 2 ^ 3)
    rw [FeistelPerm.childRouterHalfInd_eq]
    omega
  have h1 := routeTest_trinomialStep_le (routeTestSched.idCompRightUniv 2)
    (routeTestSched.idBits 2) (by decide) (by decide)
  have h2 := routeTest_trinomialStep_le (routeTestSched.routerRightUniv 2)
    (routeTestSched.branchBits 2) (by decide) (by decide)
  dsimp only [TreeSchedule.nodeHashSeedBits, TreeSchedule.routerSeedBits,
    TreeSchedule.idCompRightUniv, TreeSchedule.remBits] at h1 h2 ⊢
  rw [ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_right hnt,
    FeistelPerm.idCompressorSeedBits_eq]
  dsimp only [trinomialDeg]
  have hrt_le := (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hhi) h2).trans
    (by decide : 2 * 13 * 15 ≤ 390)
  omega

private example : ∃ (e : RouteNodeSliceEnv) (s₀ s₁ : Memory.State),
    ItemBufValid 64 4096 2 e.route.buf s₀ ∧
    BucketCntValid 64 4096 e.route.cnt s₀ ∧
    RouteNodeSlicePre 64 e s₀ ∧
    e.route.isLvlOne = 0 ∧
    s₁ = (Memory.spec 0).clientState s₀ (routeNodeSliceGenProg e) ∧
    s₁.frontier = s₀.frontier ∧
    Memory.WellFormed 64 s₁ ∧
    (∃ bkt : Fin 2 → Fin 2, ∀ i : Fin 2,
      (readItemTuple e.route.buf s₁.mem (bucketRankPerm bkt i).val).f3 = (bkt i).val) ∧
    readBitsAt 512 4000 16 64 s₁.mem = readBitsAt 512 4000 16 64 s₀.mem := by
  have hcl_ft := initClmulTabGenProg_framedTriple (w := 64) (clmulBase := 0) (b_tri := 1)
    (s₀ := ⟨fun _ => 0, 1024⟩) ⟨by decide, fun _ => Nat.two_pow_pos 64⟩ (by decide)
  obtain ⟨_, s₀, -, hs₀, -, hmod₀, hfr₀, hwf₀, htab₀⟩ := hcl_ft.exists_eq
  have hrdy := routeTestSched_ready hfr₀ htab₀
  let buf : ItemBufEnv := ⟨64, 512, 0, 4, 25⟩
  let cnt : BucketCntEnv := ⟨64, 512, 64, 2, 2⟩
  let idB := FeistelPerm.idCompressorSeedBits (routeTestSched.idBits 2)
    (routeTestSched.idCompRightUniv 2)
  let route : RouteItemsEnv := ⟨buf, cnt, 0, 2, 0, 1, 0, 1, 1, 1, 1,
    mkIdTriParams routeTestSched 2 64 512 128 0 256 1,
    mkRouterEvalParams routeTestSched 2 64 512 (128 + idB) 0 256 1⟩
  let e : RouteNodeSliceEnv := ⟨route, 80, 2⟩
  have he : ItemBufValid 64 4096 2 e.route.buf s₀ :=
    ⟨rfl, by decide, by decide, by decide, by decide, by decide, hfr₀ ▸ by decide⟩
  have hce : BucketCntValid 64 4096 e.route.cnt s₀ :=
    ⟨rfl, by decide, by decide, by decide, by decide, hfr₀ ▸ by decide⟩
  have hx_rep : ∀ i : Fin e.route.len,
      let t := readItemTuple e.route.buf s₀.mem (e.route.lo + i.val)
      t.f0 < 2 ^ routeTestSched.idBits 2 ∧ t.f1 < routeTestSched.idCompRightUniv 2 ∧
      (2 = 1 ∨ t.f2 * 2 ^ e.route.remPrev + t.f1 < 2 ^ e.route.buf.fieldBits) := fun i => by
    have hi : i.val < 2 := i.isLt
    have hmem0 : ∀ a, 512 ≤ a → a < 1024 → s₀.mem a = 0 := fun a ha hlt =>
      hmod₀.2 a hlt fun hmem => absurd hmem.2 (not_lt_of_ge ((by decide : packedWords 4 2 64 ≤
        512).trans ha))
    have hrd : ∀ pos < 60, readBitsAt 512 pos 4 64 s₀.mem = 0 := fun pos _ => by
      unfold readBitsAt readBitSlice
      rw [hmem0 _ (by omega) (by omega), hmem0 _ (by omega) (by omega)]
      simp only [Nat.zero_shiftRight, Nat.zero_shiftLeft, Nat.zero_and, Nat.xor_self]
    dsimp only [readItemTuple, itemSlotBitOff, e, route, buf]
    rw [hrd _ (by omega), hrd _ (by omega), hrd _ (by omega)]
    refine ⟨by decide, by decide, Or.inr (by decide)⟩
  obtain ⟨hpre, hft⟩ := routeNodeSlice_spec (ℓ := 2) hwf₀ he hce rfl hrdy
    (Set.Ico_disjoint_Ico.mpr (by decide)) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl
    routeTestSched_nodeHashSeedBits_le (Or.inr (by decide)) (Or.inr (by decide))
    (Or.inl (by decide)) (Or.inl (by decide)) (Or.inr (by decide)) rfl rfl (by decide)
    (by decide) (by decide) hx_rep
  obtain ⟨_, s₁, -, hs₁, -, -, hfr₁, hwf₁, -, htup₁, hdisj₁⟩ := hft.exists_eq
  let idS := extractIdSeed routeTestSched 2 e.route.buf.streamBase 128 1 64 s₀.mem
  let rS := extractRouterSeed routeTestSched 2 e.route.buf.streamBase (128 + idB) 1 64 s₀.mem
  let bkt : Fin 2 → Fin 2 := fun i =>
    let t := readItemTuple e.route.buf s₀.mem (e.route.lo + i.val)
    let hd := FeistelPerm.idCompressorHead (routeTestSched.idBits 2)
      (routeTestSched.idCompRightUniv 2) idS (⟨t.f0, (hx_rep i).1⟩, ⟨t.f1, (hx_rep i).2.1⟩)
    ⟨(hd.val % 2 ^ routeTestSched.branchBits 2) ^^^
      (routeTestSched.routerRound 2 rS ⟨hd.val / 2 ^ routeTestSched.branchBits 2, by
        rw [← Nat.shiftRight_eq_div_pow]
        exact stepCoord_xR_lt (by decide) (by decide) hd⟩).val,
      Nat.xor_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos _)) (Fin.isLt _)⟩
  refine ⟨e, s₀, s₁, he, hce, hpre, rfl, hs₁.symm, hfr₁, hwf₁, ⟨bkt, fun i => ?_⟩,
    hdisj₁ 4000 16 (by decide) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inr (by decide))⟩
  have h3 : (readItemTuple e.route.buf s₁.mem (e.route.lo + (bucketRankPerm bkt i).val)).f3 =
      e.route.baseChild + (bkt i).val := congrArg ItemTuple.f3 (htup₁ i)
  exact (congrArg (fun idx => (readItemTuple e.route.buf s₁.mem idx).f3)
    (Nat.zero_add (bucketRankPerm bkt i).val).symm).trans (h3.trans (Nat.zero_add (bkt i).val))

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample

end
