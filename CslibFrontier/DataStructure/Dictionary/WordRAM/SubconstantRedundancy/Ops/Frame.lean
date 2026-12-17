/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleBase
import CslibFrontier.Tactic.StrideOmega
import Mathlib.Tactic.Ring

/-!
# Non-Workspace Bitstream Congruence for `TreeMemRep`

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Section 5). Proves `congrTreeMemRep_nonwork`, preserving `TreeMemRep h w base scheme st padCard`
across any memory mutation preserving the Four-Russians `clmul` table, the pre-workspace
bitstream prefix `[0, workTmpHdrOffOf P)`, and the post-workspace bitstream payload
`[forestBitOffOf P, layoutTotalBits h)`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.congrTreeMemRep_nonwork`:
  non-workspace frame congruence for `TreeMemRep` under `U ≤ 2 ^ w`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops

open Cslib.WordRAM
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsProbe
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageTable
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageWait
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimap
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapReplace
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSpillover
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SchemeSampler
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleBase
open Cslib.Probability
open Cslib.Tactic

private theorem canonical_seed_widths_le_w {U V n R p_min q_min p_max q_max w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w) :
    let P := canonicalSchedule h
    clmulChunkBits P.cap ≤ w ∧
    ∀ ℓ < P.depth, P.branchBits ℓ ≤ w ∧
      (P.usesDoubleTabRouter ℓ →
        FeistelPerm.childRouterCharBits (FeistelPerm.childRouterChars P.epsInv)
          (P.routerRightUniv ℓ) ≤ w) := by
  intro P
  have hn2 := h.two_le_n
  have hL4 := h.four_le_log
  have h2nU := h.two_mul_n_le_univ
  have hn_lt : n < 2 ^ w := by omega
  have hL_lt : Nat.log 2 n < w := (Nat.log_lt_iff_lt_pow Nat.one_lt_two (by omega)).mpr hn_lt
  have hcb := clmulChunkBits_le n
  rw [max_eq_left hn2, max_eq_right (by omega : 1 ≤ Nat.log 2 n / 3)] at hcb
  have hcl_w : clmulChunkBits P.cap ≤ w := by
    rw [canonicalSchedule_cap h]
    omega
  have hnn_le (ℓ : ℕ) (hℓ : ℓ ≤ P.depth) : P.numNodes ℓ ≤ n := by
    obtain ⟨hT_pos, hT_le⟩ := canonical_target_bounds h
    have hℓk : ℓ ≤ treeDepth U (redundancyRatio n R) := (canonicalSchedule_depth h) ▸ hℓ
    obtain ⟨hNT, _⟩ := numNodes_mul_targetSize_bounds (hT_pos ℓ hℓk) (hT_le ℓ hℓk)
    rw [canonicalSchedule_numNodes_eq h hℓ]
    exact (Nat.le_mul_of_pos_right _ (hT_pos ℓ hℓk)).trans hNT
  refine ⟨hcl_w, fun ℓ hlt => ⟨?_, fun hdt => ?_⟩⟩
  · have h2pow : 2 ^ P.branchBits ℓ ≤ n := by
      have hB : 2 ^ P.branchBits ℓ ≤ P.numNodes (ℓ + 1) := by
        rw [P.numNodes_succ ℓ]
        exact Nat.le_mul_of_pos_left _ (P.numNodes_pos ℓ)
      exact hB.trans (hnn_le (ℓ + 1) hlt)
    exact ((Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp (h2pow.trans_lt hn_lt)).le
  · obtain ⟨_, hcd1, hcd_le, _⟩ := DfsCoordSpec.routerSeedBits_dt_bounds P hdt
    have h2b_le : 2 ^ FeistelPerm.childRouterCharBits (FeistelPerm.childRouterChars P.epsInv)
          (P.routerRightUniv ℓ) ≤ P.routerSeedBits ℓ :=
      (Nat.le_mul_of_pos_left _ hcd1).trans hcd_le
    have hsq := (Nat.le_self_pow two_ne_zero (P.routerSeedBits ℓ)).trans
      (routerSeedBits_sq_le_nFloor h hlt)
    have hnf : P.nFloor ℓ ≤ n := by
      have hm : P.numNodes ℓ * P.nFloor ℓ ≤ n := by
        rw [canonicalSchedule_nFloor_div_eq h hlt.le]
        exact Nat.mul_div_le n _
      exact (Nat.le_mul_of_pos_left _ (P.numNodes_pos ℓ)).trans hm
    exact ((Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp
      ((h2b_le.trans hsq).trans_lt (hnf.trans_lt hn_lt))).le

private theorem congrTreeMemRep_seeds {U V n R p_min q_min p_max q_max w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w)
    {seeds : (canonicalSchedule h).SeedAssignment} {mem mem' : ℕ → ℕ}
    (htop :
      seeds.seed 0 (Nat.zero_le _) ⟨0, (canonicalSchedule h).numNodes_pos 0⟩ =
        extractNodeSeed (canonicalSchedule h) 0 (canonicalTreeLayout h w base).mm.streamBase
          (seedBaseOffOf (canonicalSchedule h) 0) (canonicalSchedule h).cap w mem)
    (hnode : ∀ (ℓ : ℕ) (_ : 1 ≤ ℓ) (hℓ : ℓ ≤ (canonicalSchedule h).depth)
        (u : Fin ((canonicalSchedule h).numNodes ℓ)),
      seeds.seed ℓ hℓ u =
        extractNodeSeed (canonicalSchedule h) ℓ (canonicalTreeLayout h w base).mm.streamBase
          (seedBaseOffOf (canonicalSchedule h) ℓ + u.val * (canonicalSchedule h).nodeHashSeedBits ℓ)
          (canonicalSchedule h).cap w mem)
    (hrba_pre : ∀ off width, off + width ≤ workTmpHdrOffOf (canonicalSchedule h) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem' =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem) :
    seeds.seed 0 (Nat.zero_le _) ⟨0, (canonicalSchedule h).numNodes_pos 0⟩ =
      extractNodeSeed (canonicalSchedule h) 0 (canonicalTreeLayout h w base).mm.streamBase
        (seedBaseOffOf (canonicalSchedule h) 0) (canonicalSchedule h).cap w mem' ∧
    ∀ (ℓ : ℕ) (_ : 1 ≤ ℓ) (hℓ : ℓ ≤ (canonicalSchedule h).depth)
        (u : Fin ((canonicalSchedule h).numNodes ℓ)),
      seeds.seed ℓ hℓ u =
        extractNodeSeed (canonicalSchedule h) ℓ (canonicalTreeLayout h w base).mm.streamBase
          (seedBaseOffOf (canonicalSchedule h) ℓ + u.val * (canonicalSchedule h).nodeHashSeedBits ℓ)
          (canonicalSchedule h).cap w mem' := by
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w base
  obtain ⟨hcl_w, hdt_w⟩ := canonical_seed_widths_le_w h hU
  have hseed_alt (ℓ : ℕ) (hℓ : ℓ ≤ P.depth) :
      seedBaseOffOf P ℓ + levelSeedSliceBits P ℓ ≤ workTmpHdrOffOf P := by
    have hsub : ∑ j ∈ Finset.range (ℓ + 1), levelSeedSliceBits P j ≤
        ∑ j ∈ Finset.range (P.depth + 1), levelSeedSliceBits P j :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (by omega : ℓ + 1 ≤ P.depth + 1))
    rw [Finset.sum_range_succ] at hsub
    dsimp only [seedBaseOffOf, altSeedRegionOffOf, workTmpHdrOffOf, leafSpillHdrBaseOffOf,
      leafSub2BaseOffOf, sub3BaseOffOf, metaRegionOffOf, waitRegionOffOf] at hsub ⊢
    omega
  have hex (ℓ : ℕ) (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ)) :
      extractNodeSeed P ℓ tl.mm.streamBase
        (seedBaseOffOf P ℓ + u.val * P.nodeHashSeedBits ℓ) P.cap w mem' =
      extractNodeSeed P ℓ tl.mm.streamBase
        (seedBaseOffOf P ℓ + u.val * P.nodeHashSeedBits ℓ) P.cap w mem := by
    have hslice : u.val * P.nodeHashSeedBits ℓ + P.nodeHashSeedBits ℓ ≤ levelSeedSliceBits P ℓ := by
      dsimp only [levelSeedSliceBits]
      split_ifs with h0
      · subst h0
        have hu0 : u.val = 0 := Nat.lt_one_iff.mp (P.numNodes_zero ▸ u.isLt)
        dsimp only [TreeSchedule.nodeHashSeedBits]
        rw [hu0, Nat.zero_mul, Nat.zero_add, ite_eq_left rfl]
      · exact StrideOmega.mul_add_le_of_lt u.isLt
    have hbd := hseed_alt ℓ hℓ
    exact extractNodeSeed_congr_bits P
      (fun _ => (effChunkBits_le_clmulChunkBits _ _).trans hcl_w)
      (fun _ _ => (effChunkBits_le_clmulChunkBits _ _).trans hcl_w)
      (fun hlt hdt => ⟨(hdt_w ℓ hlt).2 hdt, (hdt_w ℓ hlt).1⟩)
      fun pos hlo hhi => by
        dsimp only [P] at hlo hhi hbd hslice
        exact hrba_pre pos 1 (by omega)
  refine ⟨htop.trans (by simpa only [Nat.zero_mul, Nat.add_zero] using (hex 0 (Nat.zero_le _)
    ⟨0, P.numNodes_pos 0⟩).symm), fun ℓ h1 hℓ u => (hnode ℓ h1 hℓ u).trans (hex ℓ hℓ u).symm⟩

private theorem congrTreeMemRep_rootPool {U V n R p_min q_min p_max q_max w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {vals : ℕ → ℕ → ℕ} {mem mem' : ℕ → ℕ}
    (hpool : RootPoolRep V (rootPoolEnv (canonicalTreeLayout h w base).fe)
      (rootCountsOf (canonicalTreeLayout h w base).fe mem) vals mem)
    (hcnt : ∀ u₁ < (canonicalTreeLayout h w base).fe.numRoots,
      readRootCount (canonicalTreeLayout h w base).fe mem' u₁ =
        readRootCount (canonicalTreeLayout h w base).fe mem u₁)
    (hrba_pay : ∀ off width,
      forestBitOffOf (canonicalSchedule h) ≤ off → off + width ≤ layoutTotalBits h →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem' =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem) :
    RootPoolRep V (rootPoolEnv (canonicalTreeLayout h w base).fe)
      (rootCountsOf (canonicalTreeLayout h w base).fe mem') vals mem' := by
  let P := canonicalSchedule h
  let fe := (canonicalTreeLayout h w base).fe
  have hK1 : 1 ≤ fe.slabSize := by
    dsimp only [fe, canonicalTreeLayout, canonicalRootForestEnv, TreeSchedule.rootSlabSize]
    exact Nat.pow_pos (Nat.clog_pos Nat.one_lt_two (by omega))
  have hdf_eq := poolDirFields_rootPoolEnv hK1
  have hpay_le : payloadBaseOffOf h ≤ layoutTotalBits h := by
    dsimp only [layoutTotalBits, leafSlotsBaseOffOf]
    omega
  have hrf_eq : rootForestMetaBits fe + fe.poolCap * fe.valBits =
      rootForestBits (canonicalRootForestEnv h 0 0 (forestBitOffOf P)) := rfl
  have hcounts_fun : rootCountsOf fe mem' = rootCountsOf fe mem := by
    funext u₁
    dsimp only [rootCountsOf]
    split_ifs with hu
    · exact hcnt u₁ hu
    · rfl
  rw [hcounts_fun]
  refine hpool.congr (fun idx hidx => ?_) (fun p hp => ?_)
  · rw [hdf_eq] at hidx
    have hmul : idx * fe.ptrBits + fe.ptrBits ≤ rootPoolDirFieldsOf fe * fe.ptrBits :=
      StrideOmega.mul_add_le_of_lt hidx
    dsimp only [readDirField, rootPoolEnv]
    refine hrba_pay (rootPoolOff fe + idx * fe.ptrBits) fe.ptrBits ?_ ?_
    · dsimp only [rootPoolOff, rootQuotArrOff, rootKeyArrOff, rootSlicesOff, fe,
        canonicalTreeLayout, canonicalRootForestEnv]
      omega
    · refine le_trans ?_ hpay_le
      dsimp only [payloadBaseOffOf]
      rw [← hrf_eq]
      dsimp only [rootForestMetaBits, rootPoolOff, rootQuotArrOff, rootKeyArrOff, rootSlicesOff,
        rootPoolDirFieldsOf, fe, canonicalTreeLayout, canonicalRootForestEnv] at hmul ⊢
      omega
  · dsimp only [rootPoolEnv] at hp
    have hmul : p * fe.valBits + fe.valBits ≤ fe.poolCap * fe.valBits :=
      StrideOmega.mul_add_le_of_lt hp
    dsimp only [readPoolSlot, rootPoolEnv]
    refine hrba_pay (rootPoolValOff fe + p * fe.valBits) fe.valBits ?_ ?_
    · dsimp only [rootPoolValOff, rootPoolOff, rootQuotArrOff, rootKeyArrOff, rootSlicesOff,
        fe, canonicalTreeLayout, canonicalRootForestEnv]
      omega
    · refine le_trans ?_ hpay_le
      dsimp only [payloadBaseOffOf]
      rw [← hrf_eq]
      dsimp only [rootForestMetaBits, rootPoolValOff, rootPoolOff, rootQuotArrOff, rootKeyArrOff,
        rootSlicesOff, fe, canonicalTreeLayout, canonicalRootForestEnv] at hmul ⊢
      omega

private theorem congrTreeMemRep_root_reads {U V n R p_min q_min p_max q_max w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) {mem mem' : ℕ → ℕ}
    (hrba_pay : ∀ off width,
      forestBitOffOf (canonicalSchedule h) ≤ off → off + width ≤ layoutTotalBits h →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem' =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem) :
    let fe := (canonicalTreeLayout h w base).fe
    (∀ u₁ < fe.numRoots, readRootCount fe mem' u₁ = readRootCount fe mem u₁) ∧
    (∀ u₁ < fe.numRoots, readRootInsCount fe mem' u₁ = readRootInsCount fe mem u₁) ∧
    (∀ u₁ < fe.numRoots, ∀ idx < fe.tableCap1,
      readRootKey fe mem' u₁ idx = readRootKey fe mem u₁ idx) ∧
    (∀ u₁ < fe.numRoots, ∀ idx < fe.tableCap1,
      readRootQuot fe mem' u₁ idx = readRootQuot fe mem u₁ idx) ∧
    (∀ u₁ < fe.numRoots,
      extractBTreeSlice (rootSliceEnv fe u₁) fe.nSlice mem' =
        extractBTreeSlice (rootSliceEnv fe u₁) fe.nSlice mem) := by
  let fe := (canonicalTreeLayout h w base).fe
  have hpay_le : payloadBaseOffOf h ≤ layoutTotalBits h := by
    dsimp only [layoutTotalBits, leafSlotsBaseOffOf]
    omega
  have hrf_eq : rootForestMetaBits fe + fe.poolCap * fe.valBits =
      rootForestBits (canonicalRootForestEnv h 0 0 (forestBitOffOf (canonicalSchedule h))) :=
    rfl
  have hread {off width : ℕ} (hlo : forestBitOffOf (canonicalSchedule h) ≤ off)
      (hhi : off + width ≤ forestBitOffOf (canonicalSchedule h) + rootForestMetaBits fe) :
      readBitsAt fe.streamBase off width fe.w mem' =
        readBitsAt fe.streamBase off width fe.w mem := by
    have hhi' : off + width ≤ layoutTotalBits h := hhi.trans (le_trans (by
      dsimp only [payloadBaseOffOf]
      rw [← hrf_eq]
      exact Nat.add_le_add_left (Nat.le_add_right _ _) _) hpay_le)
    rw [show fe.streamBase = (canonicalTreeLayout h w base).mm.streamBase from rfl,
      show fe.w = w from rfl]
    exact hrba_pay off width hlo hhi'
  refine ⟨fun u₁ hu => ?_, fun u₁ hu => ?_, fun u₁ hu idx hidx => ?_,
    fun u₁ hu idx hidx => ?_, fun u₁ hu => ?_⟩
  · have hmul : 2 * u₁ * fe.ptrBits + fe.ptrBits ≤ rootHdrBits fe := by
      dsimp only [rootHdrBits]
      stride_omega
    dsimp only [readRootCount]
    refine hread ?_ ?_ <;>
      dsimp only [rootForestMetaBits, rootHdrBits, rootCountOff, fe, canonicalTreeLayout,
        canonicalRootForestEnv] at hmul ⊢ <;> omega
  · have hmul : (2 * u₁ + 1) * fe.ptrBits + fe.ptrBits ≤ rootHdrBits fe := by
      dsimp only [rootHdrBits]
      stride_omega
    dsimp only [readRootInsCount]
    refine hread ?_ ?_ <;>
      dsimp only [rootForestMetaBits, rootHdrBits, rootInsCountOff, fe, canonicalTreeLayout,
        canonicalRootForestEnv] at hmul ⊢ <;> omega
  · have hslot : (u₁ * fe.tableCap1 + idx) * fe.fpBits + fe.fpBits ≤
        fe.numRoots * fe.tableCap1 * fe.fpBits := by stride_omega
    dsimp only [readRootKey]
    refine hread ?_ ?_ <;>
      dsimp only [rootForestMetaBits, rootKeySlotOff, rootKeyArrOff, rootSlicesOff, fe,
        canonicalTreeLayout, canonicalRootForestEnv] at hslot ⊢ <;> omega
  · have hslot : (u₁ * fe.tableCap1 + idx) * fe.quot1Bits + fe.quot1Bits ≤
        fe.numRoots * fe.tableCap1 * fe.quot1Bits := by stride_omega
    dsimp only [readRootQuot]
    refine hread ?_ ?_ <;>
      dsimp only [rootForestMetaBits, rootQuotSlotOff, rootQuotArrOff, rootKeyArrOff,
        rootSlicesOff, fe, canonicalTreeLayout, canonicalRootForestEnv] at hslot ⊢ <;> omega
  · refine extractBTreeSlice_congr fun off width hlo hhi => ?_
    rw [btreeSliceBits_rootSliceEnv] at hhi
    have hmul : u₁ * oneSliceBits fe + oneSliceBits fe ≤ fe.numRoots * oneSliceBits fe := by
      stride_omega
    refine hread ?_ ?_ <;>
      dsimp only [rootForestMetaBits, rootSliceEnv, rootSliceOff, rootSlicesOff, fe,
        canonicalTreeLayout, canonicalRootForestEnv] at hlo hhi hmul ⊢ <;> omega

private theorem congrTreeMemRep_root {U V n R p_min q_min p_max q_max w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {rootsTbl : Fin ((canonicalSchedule h).numNodes 1) →
      StorageTable ((canonicalSchedule h).idBits 1) ((canonicalSchedule h).tableCap 1)
        ((canonicalSchedule h).quotUniv 1) (canonicalSchedule h).valBound}
    {mem mem' : ℕ → ℕ}
    (hroot : RootStorageRep h (canonicalTreeLayout h w base).fe rootsTbl mem)
    (hrba_pay : ∀ off width,
      forestBitOffOf (canonicalSchedule h) ≤ off → off + width ≤ layoutTotalBits h →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem' =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem) :
    RootStorageRep h (canonicalTreeLayout h w base).fe rootsTbl mem' := by
  let fe := (canonicalTreeLayout h w base).fe
  obtain ⟨vals, hcore, htbl⟩ := hroot
  obtain ⟨hcnt, hins, hkey, hquot, hslice⟩ := congrTreeMemRep_root_reads h hrba_pay
  have hcnt_le (u₁ : ℕ) (hu : u₁ < fe.numRoots) : readRootCount fe mem u₁ ≤ fe.tableCap1 := by
    have hrb := (hcore.pool.root_bounds u₁ hu).1
    dsimp only [rootCountsOf] at hrb
    rwa [ite_eq_left hu] at hrb
  have hmap (u₁ : ℕ) (hu : u₁ < fe.numRoots) : rootMapOf fe mem' u₁ = rootMapOf fe mem u₁ := by
    funext k
    dsimp only [rootMapOf, rootMapPrefix]
    rw [hcnt u₁ hu]
    refine List.find?_congr rfl fun idx hidx => ?_
    rw [hkey u₁ hu idx ((List.mem_range.mp hidx).trans_le (hcnt_le u₁ hu))]
  refine ⟨vals, ⟨hcore.fe_eq, congrTreeMemRep_rootPool h hcore.pool hcnt hrba_pay, ?_, ?_, ?_, ?_⟩,
    fun u₁ k => ?_⟩
  · intro u₁ hu
    rw [hins u₁ hu]
    exact hcore.insCount_le u₁ hu
  · intro u₁ hu idx hidx
    rw [hcnt u₁ hu] at hidx
    rw [hquot u₁ hu idx (hidx.trans_le (hcnt_le u₁ hu))]
    exact hcore.quot_lt u₁ hu idx hidx
  · intro u₁ hu i hi j hj hij
    rw [hcnt u₁ hu] at hi hj
    rw [hkey u₁ hu i (hi.trans_le (hcnt_le u₁ hu)),
      hkey u₁ hu j (hj.trans_le (hcnt_le u₁ hu))] at hij
    exact hcore.key_inj u₁ hu i hi j hj hij
  · intro u₁ hu
    rw [hins u₁ hu, hslice u₁ hu, hmap u₁ hu]
    exact hcore.slice_valid u₁ hu
  · have hu : u₁.val < fe.numRoots := u₁.isLt
    rw [htbl u₁ k, hmap u₁.val hu]
    cases hm : rootMapOf fe mem u₁.val k.val with
    | none => rfl
    | some idx =>
      have hidx_lt : idx < readRootCount fe mem u₁.val :=
        List.mem_range.mp (List.mem_of_find?_eq_some hm)
      dsimp only [Option.map]
      rw [hquot u₁.val hu idx (hidx_lt.trans_le (hcnt_le u₁.val hu))]

private theorem congrTreeMemRep_inner {U V n R p_min q_min p_max q_max w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {inner : (ℓ : ℕ) → 2 ≤ ℓ → ℓ < (canonicalSchedule h).depth →
      Fin ((canonicalSchedule h).numNodes ℓ) → (canonicalSchedule h).InnerNode ℓ}
    {mem mem' : ℕ → ℕ}
    (hinner : ∀ (ℓ : ℕ) (h2 : 2 ≤ ℓ) (hlt : ℓ < (canonicalSchedule h).depth)
        (u : Fin ((canonicalSchedule h).numNodes ℓ)),
      InnerTableRep (nodeInnerTableEnv h w (canonicalTreeLayout h w base).mm.streamBase ℓ u.val)
        ((canonicalSchedule h).quotUniv ℓ) (canonicalSchedule h).valBound
        (inner ℓ h2 hlt u).table mem)
    (hrba_pre : ∀ off width, off + width ≤ workTmpHdrOffOf (canonicalSchedule h) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem' =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem)
    (hrba_pay : ∀ off width,
      forestBitOffOf (canonicalSchedule h) ≤ off → off + width ≤ layoutTotalBits h →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem' =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem) :
    ∀ (ℓ : ℕ) (h2 : 2 ≤ ℓ) (hlt : ℓ < (canonicalSchedule h).depth)
        (u : Fin ((canonicalSchedule h).numNodes ℓ)),
      InnerTableRep (nodeInnerTableEnv h w (canonicalTreeLayout h w base).mm.streamBase ℓ u.val)
        ((canonicalSchedule h).quotUniv ℓ) (canonicalSchedule h).valBound
        (inner ℓ h2 hlt u).table mem' := by
  intro ℓ h2 hlt u
  let P := canonicalSchedule h
  let env := nodeInnerTableEnv h w (canonicalTreeLayout h w base).mm.streamBase ℓ u.val
  have hmeta_end : env.metaBitOff + innerMetaBits env ≤ workTmpHdrOffOf P := by
    have hmul : u.val * nodeInnerMetaBits P ℓ + nodeInnerMetaBits P ℓ ≤
        levelInnerMetaSliceBits P ℓ := by
      dsimp only [levelInnerMetaSliceBits]
      rw [ite_eq_left ⟨h2, hlt⟩]
      exact StrideOmega.mul_add_le_of_lt u.isLt
    have hsub : ∑ j ∈ Finset.range (ℓ + 1), levelInnerMetaSliceBits P j ≤
        ∑ j ∈ Finset.range P.depth, levelInnerMetaSliceBits P j :=
      Finset.sum_le_sum_of_subset (Finset.range_mono hlt)
    rw [Finset.sum_range_succ] at hsub
    dsimp only [env, P, nodeInnerTableEnv, innerMetaBits, nodeInnerMetaBits, metaBaseOffOf,
      sub3BaseOffOf, workTmpHdrOffOf, leafSpillHdrBaseOffOf, leafSub2BaseOffOf] at hmul hsub ⊢
    omega
  have hpay_lo : forestBitOffOf P ≤ env.payloadBitOff := by
    dsimp only [env, P, nodeInnerTableEnv, payloadBaseOffOf]
    omega
  have hpay_end : env.payloadBitOff + innerPayloadBits env ≤ layoutTotalBits h := by
    have hq : cumPayloadQuotBitsOf P ℓ +
        P.numNodes ℓ * P.tableCap ℓ * Nat.clog 2 (P.quotUniv ℓ) ≤
        cumPayloadQuotBitsOf P P.depth := by
      have hsub := Finset.sum_le_sum_of_subset
        (f := fun j => if 2 ≤ j ∧ j < P.depth then
          P.numNodes j * P.tableCap j * Nat.clog 2 (P.quotUniv j) else 0)
        (Finset.range_mono hlt)
      rw [Finset.sum_range_succ, ite_eq_left ⟨h2, hlt⟩] at hsub
      exact hsub
    have hs : (cumPayloadSlotsOf P ℓ + P.numNodes ℓ * P.tableCap ℓ) * Nat.clog 2 P.valBound ≤
        cumPayloadSlotsOf P P.depth * Nat.clog 2 P.valBound := by
      refine Nat.mul_le_mul_right _ ?_
      have hsub := Finset.sum_le_sum_of_subset
        (f := fun j => if 2 ≤ j ∧ j < P.depth then P.numNodes j * P.tableCap j else 0)
        (Finset.range_mono hlt)
      rw [Finset.sum_range_succ, ite_eq_left ⟨h2, hlt⟩] at hsub
      exact hsub
    have hu_qb : (u.val * (P.tableCap ℓ * (Nat.clog 2 (P.quotUniv ℓ) + Nat.clog 2 P.valBound)) +
          P.tableCap ℓ * (Nat.clog 2 (P.quotUniv ℓ) + Nat.clog 2 P.valBound)) ≤
        P.numNodes ℓ * (P.tableCap ℓ * (Nat.clog 2 (P.quotUniv ℓ) + Nat.clog 2 P.valBound)) := by
      stride_omega
    have hmul_eq : P.numNodes ℓ * (P.tableCap ℓ * (Nat.clog 2 (P.quotUniv ℓ) +
          Nat.clog 2 P.valBound)) =
        P.numNodes ℓ * P.tableCap ℓ * Nat.clog 2 (P.quotUniv ℓ) +
          P.numNodes ℓ * P.tableCap ℓ * Nat.clog 2 P.valBound := by ring
    rw [Nat.add_mul] at hs
    dsimp only [env, P, nodeInnerTableEnv, innerPayloadBits, innerSlotBits, layoutTotalBits,
      leafSlotsBaseOffOf] at hq hs hu_qb hmul_eq ⊢
    omega
  exact (hinner ℓ h2 hlt u).congr
    (hrba_pre env.metaBitOff (innerMetaBits env) hmeta_end)
    fun off width hlo hhi => hrba_pay off width (hpay_lo.trans hlo) (hhi.trans hpay_end)

private theorem congrTreeMemRep_leafSub {U V n R p_min q_min p_max q_max w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (u : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth))
    {mem mem' : ℕ → ℕ}
    (hrba_pre : ∀ off width, off + width ≤ workTmpHdrOffOf (canonicalSchedule h) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem' =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem) :
    let tl := canonicalTreeLayout h w base
    readBitsAt tl.mm.streamBase (leafSubBitOff tl u.val) tl.mmRep.subBits w mem' =
      readBitsAt tl.mm.streamBase (leafSubBitOff tl u.val) tl.mmRep.subBits w mem := by
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w base
  refine hrba_pre (leafSubBitOff tl u.val) tl.mmRep.subBits ?_
  by_cases h3 : 3 ≤ P.depth
  · have htot := sub3RelOff_add_level_le_total P (leafSubBitsOf P) h3 le_rfl
    have hdiv := numNodes_div_eq_two_pow_cumBranchFrom P h3
    rw [hdiv] at htot
    set cb3d := P.cumBranchBits P.depth - P.cumBranchBits 3
    have hpow_pos : 0 < 2 ^ cb3d := Nat.two_pow_pos cb3d
    have hmod_lt : u.val &&& (2 ^ cb3d - 1) < 2 ^ cb3d := by
      rw [Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ hpow_pos
    have hdiv_lt : u.val >>> cb3d < P.numNodes 3 := by
      rw [Nat.shiftRight_eq_div_pow]
      refine Nat.div_lt_of_lt_mul (lt_of_lt_of_eq u.isLt ?_)
      dsimp only [TreeSchedule.numNodes, cb3d, P]
      rw [← Nat.pow_add, Nat.sub_add_cancel (cumBranchBits_mono _ h3)]
    have hnode_eq : sub3NodeBits P (leafSubBitsOf P) P.depth =
        FeistelPerm.idCompressorSeedBits (P.idBits P.depth) (P.idCompRightUniv P.depth) +
          leafSubBitsOf P := by
      dsimp only [sub3NodeBits, TreeSchedule.nodeHashSeedBits]
      rw [ite_eq_right (by omega : P.depth ≠ 0), ite_eq_right (Nat.lt_irrefl _), zero_add,
        ite_eq_right (Nat.lt_irrefl _)]
    have hrel_bd : sub3RelOff P (leafSubBitsOf P) P.depth +
        (u.val &&& (2 ^ cb3d - 1)) * sub3NodeBits P (leafSubBitsOf P) P.depth +
        sub3NodeBits P (leafSubBitsOf P) P.depth ≤
        sub3TotalBits P (leafSubBitsOf P) := by
      have hmul : (u.val &&& (2 ^ cb3d - 1)) * sub3NodeBits P (leafSubBitsOf P) P.depth +
            sub3NodeBits P (leafSubBitsOf P) P.depth ≤
          2 ^ cb3d * sub3NodeBits P (leafSubBitsOf P) P.depth := by stride_omega
      dsimp only [cb3d, cumBranchFrom] at hmul htot ⊢
      omega
    have hu3_bd : (u.val >>> cb3d) * sub3TotalBits P (leafSubBitsOf P) +
          sub3TotalBits P (leafSubBitsOf P) ≤
        P.numNodes 3 * sub3TotalBits P (leafSubBitsOf P) := by stride_omega
    have h3' : 3 ≤ (canonicalSchedule h).depth := h3
    dsimp only [cb3d] at hrel_bd hu3_bd
    dsimp only [leafSubBitOff, P, tl, canonicalTreeLayout, canonicalMinimapReplaceLayout,
      mkCanonicalDfsEnv] at hrel_bd hu3_bd hnode_eq ⊢
    rw [ite_eq_right (by omega : ¬(canonicalSchedule h).depth < 3), ite_eq_left h3']
    dsimp only [workTmpHdrOffOf, leafSpillHdrBaseOffOf, leafSub2BaseOffOf, sub3RegionBitsOf]
    rw [ite_eq_left h3']
    rw [hnode_eq] at hrel_bd
    omega
  · have hmul : u.val * leafSubBitsOf P + leafSubBitsOf P ≤
        P.numNodes P.depth * leafSubBitsOf P := by stride_omega
    have hn3 : ¬3 ≤ (canonicalSchedule h).depth := h3
    dsimp only [leafSubBitOff, P, tl, canonicalTreeLayout, canonicalMinimapReplaceLayout,
      mkCanonicalDfsEnv, workTmpHdrOffOf, leafSpillHdrBaseOffOf, leafSub2BaseOffOf,
      leafSub2BitsOf] at hmul ⊢
    simp only [ite_eq_left (by omega : (canonicalSchedule h).depth < 3)]
    omega

private theorem congrTreeMemRep_leaf {U V n R p_min q_min p_max q_max w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {leaves : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth) →
      (canonicalSchedule h).LeafNode}
    {mem mem' : ℕ → ℕ}
    (hle : ∀ u : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth),
      SplitLeafRep (canonicalTreeLayout h w base) ((canonicalSchedule h).quotUniv
        (canonicalSchedule h).depth) (canonicalSchedule h).valBound scheme u.val
        (leaves u).toFixedEncoded mem)
    (hrba_pre : ∀ off width, off + width ≤ workTmpHdrOffOf (canonicalSchedule h) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem' =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem)
    (hrba_pay : ∀ off width,
      forestBitOffOf (canonicalSchedule h) ≤ off → off + width ≤ layoutTotalBits h →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem' =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem) :
    ∀ u : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth),
      SplitLeafRep (canonicalTreeLayout h w base) ((canonicalSchedule h).quotUniv
        (canonicalSchedule h).depth) (canonicalSchedule h).valBound scheme u.val
        (leaves u).toFixedEncoded mem' := by
  intro u
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w base
  have hsub : readBitsAt tl.mm.streamBase (leafSubBitOff tl u.val) tl.mmRep.subBits w mem' =
      readBitsAt tl.mm.streamBase (leafSubBitOff tl u.val) tl.mmRep.subBits w mem :=
    congrTreeMemRep_leafSub h u hrba_pre
  have hsp : readBitsAt tl.mm.streamBase (leafSpillHdrBitOff tl u.val) tl.dl.leafSpillHdrBits w
        mem' =
      readBitsAt tl.mm.streamBase (leafSpillHdrBitOff tl u.val) tl.dl.leafSpillHdrBits w mem := by
    have hmul : u.val * leafSpillHdrBitsOf P + leafSpillHdrBitsOf P ≤
        P.numNodes P.depth * leafSpillHdrBitsOf P := by stride_omega
    refine hrba_pre (leafSpillHdrBitOff tl u.val) tl.dl.leafSpillHdrBits ?_
    dsimp only [leafSpillHdrBitOff, P, tl, canonicalTreeLayout, workTmpHdrOffOf] at hmul ⊢
    omega
  have hsl (b : Fin tl.mm.nLeaf) :
      readLeafSlotVal tl.mm.streamBase (leafSlotsBitOff tl u.val + b.val * tl.sp.memBits)
        tl.sp.memBits tl.mm.w mem' =
      readLeafSlotVal tl.mm.streamBase (leafSlotsBitOff tl u.val + b.val * tl.sp.memBits)
        tl.sp.memBits tl.mm.w mem := by
    have h1 : u.val * leafN P + b.val + 1 ≤ P.numNodes P.depth * leafN P := by
      dsimp only [P, tl, canonicalTreeLayout, canonicalMinimapEnv] at b ⊢
      stride_omega
    have hmul : (u.val * leafN P + b.val) * Spillover.memBits (leafX P) (leafN P) +
          Spillover.memBits (leafX P) (leafN P) ≤
        P.numNodes P.depth * (leafN P * Spillover.memBits (leafX P) (leafN P)) := by
      rw [← Nat.mul_assoc, ← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ h1
    rw [Nat.add_mul, Nat.mul_assoc] at hmul
    have hlo : forestBitOffOf (canonicalSchedule h) ≤
        leafSlotsBitOff tl u.val + b.val * tl.sp.memBits := by
      dsimp only [leafSlotsBitOff, tl, canonicalTreeLayout, leafSlotsBaseOffOf, payloadBaseOffOf]
      omega
    have hhi : leafSlotsBitOff tl u.val + b.val * tl.sp.memBits + tl.sp.memBits ≤
        layoutTotalBits h := by
      dsimp only [leafSlotsBitOff, P, tl, canonicalTreeLayout, canonicalMinimapEnv,
        layoutTotalBits] at hmul ⊢
      omega
    rw [show tl.mm.w = w from rfl,
      show tl.mm.streamBase = (canonicalTreeLayout h w base).mm.streamBase from rfl]
    dsimp only [readLeafSlotVal, readLeafSlot]
    split_ifs with hm0 hle_w
    · rfl
    · rw [hrba_pay _ _ hlo hhi]
    · have ha := hrba_pay (leafSlotsBitOff tl u.val + b.val * tl.sp.memBits) w hlo (by omega)
      have hb := hrba_pay (leafSlotsBitOff tl u.val + b.val * tl.sp.memBits + w)
        (tl.sp.memBits - w) (by omega) (by omega)
      rw [ha, hb]
  exact ⟨(hle u).wf, hsub.trans (hle u).sub_eq, hsp.trans (hle u).spill_eq,
    fun b => (hsl b).trans ((hle u).slots_eq b)⟩

private theorem congrTreeMemRep_prefix_tables {U V n R p_min q_min p_max q_max w base padCard : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {mem mem' : ℕ → ℕ}
    (hrep : TreeMemRep h w base scheme st padCard mem)
    (hrba_pre : ∀ off width, off + width ≤ workTmpHdrOffOf (canonicalSchedule h) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem' =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    extractScheme tl.mm.streamBase tl.dl.schemeBitOff tl.dl.schemeElemBits w
        (2 ^ P.idBits P.depth) (P.nLow P.depth) mem' = scheme ∧
    MinimapTablesRep tl.mm (leafX P) scheme mem' ∧
    MinimapTransRep tl.mm tl.mmRep scheme mem' ∧
    ChooseTabRep tl.mm tl.mmRep (chooseTabOffOf P) mem' ∧
    readBitsAt tl.mm.streamBase 0 tl.dl.sentCountBits w mem' = st.sentCount ∧
    readBitsAt tl.mm.streamBase tl.dl.sentCountBits 1 w mem' = padCard := by
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w base
  have helem_wth : elemTabOffOf P ≤ workTmpHdrOffOf P := by
    dsimp only [workTmpHdrOffOf, leafSpillHdrBaseOffOf, leafSub2BaseOffOf, sub3BaseOffOf,
      metaRegionOffOf, waitRegionOffOf, altSeedRegionOffOf, seedRegionOffOf, dfsTabOffOf,
      dfsScratchOffOf, descBaseOffOf, mmBufOffOf, mmActOffOf]
    omega
  have hch_elem : mmTablesEndOff tl.mm tl.mmRep ≤ elemTabOffOf P := by
    change chooseTabOffOf P ≤ elemTabOffOf P
    dsimp only [elemTabOffOf]
    omega
  have hmm_end : mmTablesEndOff tl.mm tl.mmRep ≤ workTmpHdrOffOf P := hch_elem.trans helem_wth
  have htab_mm : mmTabBitOffOf P ≤ mmTablesEndOff tl.mm tl.mmRep := by
    change tl.mm.mmTabBitOff ≤ mmTablesEndOff tl.mm tl.mmRep
    dsimp only [mmTablesEndOff, mmRelocOff, mmTransMetaOff, mmLookupEndOff, mmSubTabOff]
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine hrep.schemeExtracted.symm ▸ funext fun a => extractPerm_congr fun k => ?_
    have ha : a.val * ((2 ^ P.idBits P.depth + P.nLow P.depth) * schemeElemBitsOf P) +
          k.val * schemeElemBitsOf P + schemeElemBitsOf P ≤
        2 ^ P.idBits P.depth * ((2 ^ P.idBits P.depth + P.nLow P.depth) *
          schemeElemBitsOf P) := by stride_omega
    refine hrba_pre _ _ (le_trans ?_ (htab_mm.trans hmm_end))
    dsimp only [P, tl, canonicalTreeLayout, mmTabBitOffOf, leafU, leafN] at ha ⊢
    omega
  · refine hrep.mmTabRep.congr fun off width _ hhi => hrba_pre off width ?_
    have hmm : mmLookupEndOff tl.mm ≤ mmTablesEndOff tl.mm tl.mmRep := by
      dsimp only [mmTablesEndOff, mmRelocOff, mmTransMetaOff]
      omega
    exact hhi.trans (hmm.trans hmm_end)
  · exact hrep.mmTransRep.congr fun off width _ hhi => hrba_pre off width (hhi.trans hmm_end)
  · refine hrep.chooseRep.congr fun off width _ hhi => hrba_pre off width ?_
    have hhi' : off + width ≤ elemTabOffOf P := hhi
    exact hhi'.trans helem_wth
  · refine (hrba_pre 0 tl.dl.sentCountBits ?_).trans hrep.sentCount_eq
    dsimp only [P, tl, canonicalTreeLayout] at htab_mm hmm_end ⊢
    have hsb : sentCountBitsOf (canonicalSchedule h) ≤ mmTabBitOffOf (canonicalSchedule h) := by
      dsimp only [mmTabBitOffOf, schemeBitOffOf]
      omega
    rw [Nat.zero_add]
    exact hsb.trans (htab_mm.trans hmm_end)
  · refine (hrba_pre tl.dl.sentCountBits 1 ?_).trans hrep.padCard_eq.2
    dsimp only [P, tl, canonicalTreeLayout] at htab_mm hmm_end ⊢
    have hsb : sentCountBitsOf (canonicalSchedule h) + 1 ≤
        mmTabBitOffOf (canonicalSchedule h) := by
      dsimp only [mmTabBitOffOf, schemeBitOffOf]
      omega
    exact hsb.trans (htab_mm.trans hmm_end)

private theorem congrTreeMemRep_dfs_wait {U V n R p_min q_min p_max q_max w base padCard : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {mem mem' : ℕ → ℕ}
    (hrep : TreeMemRep h w base scheme st padCard mem)
    (hrba_pre : ∀ off width, off + width ≤ workTmpHdrOffOf (canonicalSchedule h) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem' =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    LevelDescTableRep P (canonicalLayoutOffsets P) tl.mm.streamBase tl.dfs.descBaseOff
      tl.dfs.descFieldBits w P.cap mem' ∧
    DfsLookupTabRep P tl.dfs P.cap mem' ∧
    (3 ≤ P.depth → ∀ u₃ : Fin (P.numNodes 3),
      Sub3SubtreeMatches P P.cap w tl.mm.streamBase (leafSubBitsOf P) st u₃
        (readBitsAt tl.mm.streamBase (tl.dfs.sub3BaseOff + u₃.val * tl.dfs.sub3TotalBits)
          (sub3TotalBits P (leafSubBitsOf P)) w mem')) ∧
    (∀ (ℓ : ℕ) (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ)),
      WaitingListRep (nodeWaitEnv P w tl.mm.streamBase ℓ u.val)
        (st.nodeWait ℓ h2 hℓ u) mem') := by
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w base
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine hrep.descRep.congr fun off _ hhi => hrba_pre off tl.dfs.descFieldBits ?_
    dsimp only [tl, canonicalTreeLayout, mkCanonicalDfsEnv, workTmpHdrOffOf,
      leafSpillHdrBaseOffOf, leafSub2BaseOffOf, sub3BaseOffOf, metaRegionOffOf, waitRegionOffOf,
      altSeedRegionOffOf, seedRegionOffOf, dfsTabOffOf, dfsScratchOffOf] at hhi ⊢
    omega
  · intro h3 M hM id3
    have hidx_lt : (M <<< P.idBits 3) + id3.val < 2 ^ (tl.dfs.sub3TotalBits + P.idBits 3) := by
      rw [Nat.shiftLeft_eq, Nat.mul_comm M, Nat.pow_add]
      exact Nat.mul_add_lt_mul_of_lt_of_lt hM id3.isLt
    have hmul : ((M <<< P.idBits 3) + id3.val) * tl.dfs.dfsEntryBits + tl.dfs.dfsEntryBits ≤
        2 ^ (tl.dfs.sub3TotalBits + P.idBits 3) * tl.dfs.dfsEntryBits := by stride_omega
    have heq := hrba_pre
      (tl.dfs.dfsTabOff + ((M <<< P.idBits 3) + id3.val) * tl.dfs.dfsEntryBits)
      tl.dfs.dfsEntryBits (by
        dsimp only [P, tl, canonicalTreeLayout, mkCanonicalDfsEnv, workTmpHdrOffOf,
          leafSpillHdrBaseOffOf, leafSub2BaseOffOf, sub3BaseOffOf, metaRegionOffOf, waitRegionOffOf,
          altSeedRegionOffOf, seedRegionOffOf, dfsTabBitsOf] at hmul ⊢
        rw [ite_eq_left h3]
        omega)
    rw [show tl.dfs.sc.streamBase = (canonicalTreeLayout h w base).mm.streamBase from rfl,
      show tl.dfs.sc.w = w from rfl]
    dsimp only [P, tl] at heq ⊢
    rw [heq]
    exact hrep.dfsTabRep h3 M hM id3
  · intro h3 u₃
    have hmul : u₃.val * sub3TotalBits P (leafSubBitsOf P) + sub3TotalBits P (leafSubBitsOf P) ≤
        P.numNodes 3 * sub3TotalBits P (leafSubBitsOf P) := by stride_omega
    have heq := hrba_pre (tl.dfs.sub3BaseOff + u₃.val * tl.dfs.sub3TotalBits)
      (sub3TotalBits P (leafSubBitsOf P)) (by
        dsimp only [P, tl, canonicalTreeLayout, mkCanonicalDfsEnv, workTmpHdrOffOf,
          leafSpillHdrBaseOffOf, leafSub2BaseOffOf, sub3RegionBitsOf] at hmul ⊢
        rw [ite_eq_left h3]
        omega)
    rw [heq]
    exact hrep.sub3Matches h3 u₃
  · intro ℓ h2 hℓ u
    refine (hrep.waitRep ℓ h2 hℓ u).congr fun off width _ hhi => hrba_pre off width ?_
    have hmul : u.val * nodeWaitSliceBits P ℓ + nodeWaitSliceBits P ℓ ≤
        levelWaitSliceBits P ℓ := by
      dsimp only [levelWaitSliceBits]
      rw [ite_eq_left ⟨h2, hℓ⟩]
      exact StrideOmega.mul_add_le_of_lt u.isLt
    have hsub := Finset.sum_le_sum_of_subset
      (f := levelWaitSliceBits P) (Finset.range_mono (Nat.succ_le_succ hℓ))
    rw [Finset.sum_range_succ, Nat.succ_eq_add_one] at hsub
    dsimp only [P, nodeWaitEnv, waitSliceBits, nodeWaitSliceBits, waitBaseOffOf, metaRegionOffOf,
      workTmpHdrOffOf, leafSpillHdrBaseOffOf, leafSub2BaseOffOf, sub3BaseOffOf] at hhi hmul hsub ⊢
    omega

/-- Non-workspace frame congruence for `TreeMemRep`: any memory mutation preserving the `clmul`
table, the pre-workspace prefix `[0, workTmpHdrOffOf P)`, and the post-workspace payload
`[forestBitOffOf P, layoutTotalBits h)` preserves `TreeMemRep h w base scheme st padCard`. -/
theorem congrTreeMemRep_nonwork {U V n R p_min q_min p_max q_max w base padCard : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {mem mem' : ℕ → ℕ}
    (hU : U ≤ 2 ^ w)
    (hrep : TreeMemRep h w base scheme st padCard mem)
    (hclmul : ClmulTabRep (canonicalTreeLayout h w base).dfs.sc.clmulBase
      (clmulChunkBits (canonicalSchedule h).cap) w mem')
    (hrba_pre : ∀ off width, off + width ≤ workTmpHdrOffOf (canonicalSchedule h) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem' =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem)
    (hrba_pay : ∀ off width,
      forestBitOffOf (canonicalSchedule h) ≤ off → off + width ≤ layoutTotalBits h →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem' =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem) :
    TreeMemRep h w base scheme st padCard mem' := by
  obtain ⟨hsch, hmm, htr, hch, hsc, hpc⟩ := congrTreeMemRep_prefix_tables hrep hrba_pre
  obtain ⟨hdesc, hdfs, hsub3, hwait⟩ := congrTreeMemRep_dfs_wait hrep hrba_pre
  obtain ⟨htop, hnode⟩ := congrTreeMemRep_seeds h hU hrep.topSeedRep hrep.nodeSeedsRep hrba_pre
  exact
    { clmulRep := hclmul
      schemeExtracted := hsch
      mmTabRep := hmm
      mmTransRep := htr
      chooseRep := hch
      descRep := hdesc
      dfsTabRep := hdfs
      topSeedRep := htop
      nodeSeedsRep := hnode
      sub3Matches := hsub3
      rootRep := congrTreeMemRep_root h hrep.rootRep hrba_pay
      innerRep := congrTreeMemRep_inner h hrep.innerRep hrba_pre hrba_pay
      waitRep := hwait
      leavesRep := congrTreeMemRep_leaf h hrep.leavesRep hrba_pre hrba_pay
      sentCount_eq := hsc
      padCard_eq := ⟨hrep.padCard_eq.1, hpc⟩ }

/-! ## Section 2: Non-Vacuity Check -/

private theorem frameWitnessRegime :
    ValidRegime (2 ^ (2 * thresholdLogN 1 1)) 2 (2 ^ thresholdLogN 1 1)
      (2 ^ thresholdLogN 1 1) 1 1 1 1 := by
  have hL4 : 4 ≤ thresholdLogN 1 1 := ValidRegime.four_le_thresholdLogN 1 1
  have hU_eq : (2 ^ thresholdLogN 1 1) ^ (1 + 1) = (2 ^ (2 * thresholdLogN 1 1)) ^ 1 :=
    (pow_one (2 ^ (2 * thresholdLogN 1 1))).symm ▸
      (Nat.pow_mul 2 (thresholdLogN 1 1) 2).symm.trans
        (congrArg (2 ^ ·) (Nat.mul_comm (thresholdLogN 1 1) 2))
  refine ⟨le_rfl, le_rfl, le_rfl, by decide, le_rfl, hU_eq.le, hU_eq.symm.le,
    Nat.two_pow_pos _, le_rfl, ?_⟩
  rw [Nat.log_pow Nat.one_lt_two]
  exact Nat.le_mul_of_pos_right _ (by omega)

/-- Closed `ValidRegime` and workspace non-emptiness check applying `congrTreeMemRep_nonwork`
to a concrete workspace single-bit write (`TreeMemRep` initialization remains deferred under
`#5349`). -/
private example :
    ∃ (U V n R w base : ℕ) (h : ValidRegime U V n R 1 1 1 1),
      U ≤ 2 ^ w ∧
      let P := canonicalSchedule h
      let tl := canonicalTreeLayout h w base
      workTmpHdrOffOf P < forestBitOffOf P ∧
      ∀ scheme st padCard mem,
        TreeMemRep h w base scheme st padCard mem →
        TreeMemRep h w base scheme st padCard
          (writeBitsAt tl.mm.streamBase (workTmpHdrOffOf P) 1 w mem 1) := by
  let L := thresholdLogN 1 1
  let w := 2 * L + 1
  have hL4 : 4 ≤ L := ValidRegime.four_le_thresholdLogN 1 1
  have hU_le : 2 ^ (2 * L) ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos (Nat.le_succ _)
  let P := canonicalSchedule frameWitnessRegime
  let tl := canonicalTreeLayout frameWitnessRegime w 0
  have hw_pos : 0 < w := by omega
  have hhb1 : 1 ≤ leafHdrBits P := le_max_left 1 _
  have hws_lt : workTmpHdrOffOf P < forestBitOffOf P := by
    dsimp only [forestBitOffOf, workRKeysOffOf, workRootOverflowSlotsOffOf,
      workRootOverflowCntOffOf, workBridgeSeedOffOf, workRootPrefOffOf, workBucketCntOffOf,
      workSubtreeItemsOffOf, workRadixCntOffOf, workRadixTmpOffOf, workRadixArrOffOf,
      workPathOffOf]
    omega
  refine ⟨2 ^ (2 * L), 2, 2 ^ L, 2 ^ L, w, 0, frameWitnessRegime, hU_le, hws_lt,
    fun scheme st padCard mem hrep => ?_⟩
  have hclmul : ClmulTabRep tl.dfs.sc.clmulBase (clmulChunkBits P.cap) w
      (writeBitsAt tl.mm.streamBase (workTmpHdrOffOf P) 1 w mem 1) :=
    hrep.clmulRep.congr hw_pos fun a _ ha2 =>
      writeBitsAt_outside hw_pos (Nat.lt_succ_self _) mem 1 fun ⟨hc1, _⟩ => by
        dsimp only [P, tl, canonicalTreeLayout, canonicalMinimapEnv, mkCanonicalDfsEnv,
          mkCanonicalScalars, clmulWords] at ha2 hc1
        omega
  exact congrTreeMemRep_nonwork hU_le hrep hclmul
    (fun off width hhi => readBitsAt_writeBitsAt_of_disjoint hw_pos (Or.inr hhi) mem 1)
    fun off width hlo _ =>
      readBitsAt_writeBitsAt_of_disjoint hw_pos (Or.inl (hws_lt.trans_le hlo)) mem 1

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops

end
