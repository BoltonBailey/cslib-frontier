/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Query
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleBase
import CslibFrontier.Tactic.StrideOmega.Facts
import CslibFrontier.Tactic.WramOmega

/-!
# Non-Workspace Bitstream Congruence for `TreeMemRep`

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Section 5). Proves `congrTreeMemRep_nonwork` (preserving `TreeMemRep h w base scheme st padCard`
across non-workspace mutations) and `congrTreeMemRep_stream` (whole-bitstream preservation of both
`TreeMemRep` and `rootForestPot`).

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.canonical_seed_widths_le_w`:
  canonical `clmulChunkBits`, `branchBits`, and double-tabulation character-width bounds `≤ w`
  under `U ≤ 2 ^ w`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.canonical_nodeInner_bounds`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.canonical_waitLevel_bounds`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.canonical_leafSub_bounds`:
  shared canonical bit-offset bounds for inner-node metadata/payload slices, waiting-list slices,
  and split leaf sub-index slices.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.congrTreeMemRep_nonwork`:
  non-workspace frame congruence for `TreeMemRep` under `U ≤ 2 ^ w`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.congrTreeMemRep_stream`:
  whole-bitstream frame preservation of `TreeMemRep` and `rootForestPot`.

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

private theorem sum_range_add_le (f : ℕ → ℕ) {ℓ N : ℕ} (h : ℓ < N) :
    (∑ j ∈ Finset.range ℓ, f j) + f ℓ ≤ ∑ j ∈ Finset.range N, f j :=
  Finset.sum_range_succ f ℓ ▸ Finset.sum_le_sum_of_subset (Finset.range_mono h)

private theorem read_slot {base off i A s w lo hi : ℕ} {mem mem' : ℕ → ℕ}
    (hread : ∀ o wd, lo ≤ o → o + wd ≤ hi →
      readBitsAt base o wd w mem' = readBitsAt base o wd w mem)
    (hi_lt : i < A) (hlo : lo ≤ off) (hhi : off + A * s ≤ hi) :
    readBitsAt base (off + i * s) s w mem' = readBitsAt base (off + i * s) s w mem := by
  have := StrideOmega.mul_add_le_of_lt (s := s) hi_lt
  exact hread _ _ (by omega) (by omega)

private theorem le_workTmpHdrOff (P : TreeSchedule) :
    leafSpillHdrBaseOffOf P ≤ workTmpHdrOffOf P ∧
    leafSub2BaseOffOf P ≤ workTmpHdrOffOf P ∧
    sub3BaseOffOf P ≤ workTmpHdrOffOf P ∧
    metaRegionOffOf P ≤ workTmpHdrOffOf P ∧
    waitRegionOffOf P ≤ workTmpHdrOffOf P ∧
    altSeedRegionOffOf P ≤ workTmpHdrOffOf P ∧
    seedRegionOffOf P ≤ workTmpHdrOffOf P ∧
    dfsTabOffOf P ≤ workTmpHdrOffOf P ∧
    dfsScratchOffOf P ≤ workTmpHdrOffOf P ∧
    descBaseOffOf P ≤ workTmpHdrOffOf P ∧
    elemTabOffOf P ≤ workTmpHdrOffOf P ∧
    chooseTabOffOf P ≤ workTmpHdrOffOf P := by
  have h1 : leafSpillHdrBaseOffOf P ≤ workTmpHdrOffOf P := Nat.le_add_right _ _
  have h2 : leafSub2BaseOffOf P ≤ workTmpHdrOffOf P := (Nat.le_add_right _ _).trans h1
  have h3 : sub3BaseOffOf P ≤ workTmpHdrOffOf P := (Nat.le_add_right _ _).trans h2
  have h4 : metaRegionOffOf P ≤ workTmpHdrOffOf P := (Nat.le_add_right _ _).trans h3
  have h5 : waitRegionOffOf P ≤ workTmpHdrOffOf P := (Nat.le_add_right _ _).trans h4
  have h6 : altSeedRegionOffOf P ≤ workTmpHdrOffOf P := (Nat.le_add_right _ _).trans h5
  have h7 : seedRegionOffOf P ≤ workTmpHdrOffOf P := (Nat.le_add_right _ _).trans h6
  have h8 : dfsTabOffOf P ≤ workTmpHdrOffOf P := (Nat.le_add_right _ _).trans h7
  have h9 : dfsScratchOffOf P ≤ workTmpHdrOffOf P := (Nat.le_add_right _ _).trans h8
  have h10 : descBaseOffOf P ≤ workTmpHdrOffOf P := (Nat.le_add_right _ _).trans h9
  have h11 : elemTabOffOf P ≤ workTmpHdrOffOf P :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans h10))
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, (Nat.le_add_right _ _).trans h11⟩

/-- Canonical word-width bounds for seed-extractor chunk, branch, and double-tabulation character
widths under `U ≤ 2 ^ w`. -/
theorem canonical_seed_widths_le_w {U V n R p_min q_min p_max q_max w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w) :
    let P := canonicalSchedule h
    clmulChunkBits P.cap ≤ w ∧
    ∀ ℓ < P.depth, P.branchBits ℓ ≤ w ∧
      (P.usesDoubleTabRouter ℓ →
        FeistelPerm.childRouterCharBits (FeistelPerm.childRouterChars P.epsInv)
          (P.routerRightUniv ℓ) ≤ w) := by
  intro P
  have hn2 := h.two_le_n
  have h2nU := h.two_mul_n_le_univ
  have hn_lt : n < 2 ^ w := by omega
  have hL_lt : Nat.log 2 n < w :=
    (Nat.log_lt_iff_lt_pow Nat.one_lt_two (by omega)).mpr hn_lt
  have hcb := clmulChunkBits_le n
  have hL4 := h.four_le_log
  rw [max_eq_left hn2, max_eq_right (by omega : 1 ≤ Nat.log 2 n / 3)] at hcb
  have hcl_w : clmulChunkBits P.cap ≤ w := by
    rw [canonicalSchedule_cap h]
    omega
  have hnn_le (ℓ : ℕ) (hℓ : ℓ ≤ P.depth) : P.numNodes ℓ ≤ n :=
    (P.numNodes_le_cap hℓ).trans_eq (canonicalSchedule_cap h)
  refine ⟨hcl_w, fun ℓ hlt => ⟨?_, fun hdt => ?_⟩⟩
  · have h2pow : 2 ^ P.branchBits ℓ ≤ n :=
      (P.numNodes_succ ℓ ▸ Nat.le_mul_of_pos_left _ (P.numNodes_pos ℓ)).trans (hnn_le (ℓ + 1) hlt)
    exact ((Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp (h2pow.trans_lt hn_lt)).le
  · obtain ⟨_, hcd1, hcd_le, _⟩ := DfsCoordSpec.routerSeedBits_dt_bounds P hdt
    have hnf : P.nFloor ℓ ≤ n :=
      (Nat.le_mul_of_pos_left _ (P.numNodes_pos ℓ)).trans
        ((P.numNodes_mul_nFloor_le_cap hlt.le).trans_eq (canonicalSchedule_cap h))
    have h2b := ((Nat.le_mul_of_pos_left _ hcd1).trans hcd_le).trans
      ((Nat.le_self_pow two_ne_zero _).trans (routerSeedBits_sq_le_nFloor h hlt))
    exact ((Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp (h2b.trans_lt (hnf.trans_lt hn_lt))).le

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
  have halt_le := (le_workTmpHdrOff P).2.2.2.2.2.1
  have hex (ℓ : ℕ) (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ)) :
      extractNodeSeed P ℓ tl.mm.streamBase
        (seedBaseOffOf P ℓ + u.val * P.nodeHashSeedBits ℓ) P.cap w mem' =
      extractNodeSeed P ℓ tl.mm.streamBase
        (seedBaseOffOf P ℓ + u.val * P.nodeHashSeedBits ℓ) P.cap w mem := by
    have hslice : u.val * P.nodeHashSeedBits ℓ + P.nodeHashSeedBits ℓ ≤ levelSeedSliceBits P ℓ :=
      (StrideOmega.mul_add_le_of_lt u.isLt).trans_eq (levelSeedSliceBits_eq P hℓ).symm
    have hbd := (seedBaseOffOf_add_levelSeedSliceBits_le P ℓ).1.trans halt_le
    exact extractNodeSeed_congr_bits P
      (fun _ => (effChunkBits_le_clmulChunkBits _ _).trans hcl_w)
      (fun _ _ => (effChunkBits_le_clmulChunkBits _ _).trans hcl_w)
      (fun hlt hdt => ⟨(hdt_w ℓ hlt).2 hdt, (hdt_w ℓ hlt).1⟩)
      fun pos hlo hhi => hrba_pre pos 1 (by dsimp only [P] at hlo hhi hbd hslice; omega)
  refine ⟨htop.trans (by simpa only [Nat.zero_mul, Nat.add_zero] using (hex 0 (Nat.zero_le _)
    ⟨0, P.numNodes_pos 0⟩).symm), fun ℓ h1 hℓ u => (hnode ℓ h1 hℓ u).trans (hex ℓ hℓ u).symm⟩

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
  set tl := canonicalTreeLayout h w base
  have hread : ∀ off width, tl.fe.forestBitOff ≤ off →
      off + width ≤ tl.fe.forestBitOff + rootForestBits tl.fe →
      readBitsAt tl.fe.streamBase off width tl.fe.w mem' =
        readBitsAt tl.fe.streamBase off width tl.fe.w mem := fun _ _ hlo hhi =>
    hrba_pay _ _ hlo (hhi.trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))))
  have hK1 : 1 ≤ tl.fe.slabSize := Nat.pow_pos (Nat.clog_pos Nat.one_lt_two (by omega))
  have hnum : tl.fe.numRoots = (canonicalSchedule h).numNodes 1 := rfl
  generalize tl.fe = fe at hroot hread hK1 hnum ⊢
  obtain ⟨vals, hcore, htbl⟩ := hroot
  have hcnt (u₁ : ℕ) (hu : u₁ < fe.numRoots) :
      readRootCount fe mem' u₁ = readRootCount fe mem u₁ :=
    read_slot hread (show 2 * u₁ < 2 * fe.numRoots by omega) le_rfl (by wram_omega)
  have hins (u₁ : ℕ) (hu : u₁ < fe.numRoots) :
      readRootInsCount fe mem' u₁ = readRootInsCount fe mem u₁ :=
    read_slot hread (show 2 * u₁ + 1 < 2 * fe.numRoots by omega) le_rfl (by wram_omega)
  have hkey (u₁ : ℕ) (hu : u₁ < fe.numRoots) (idx : ℕ) (hidx : idx < fe.tableCap1) :
      readRootKey fe mem' u₁ idx = readRootKey fe mem u₁ idx :=
    read_slot hread (Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt hu hidx)
      (by wram_omega) (by wram_omega)
  have hquot (u₁ : ℕ) (hu : u₁ < fe.numRoots) (idx : ℕ) (hidx : idx < fe.tableCap1) :
      readRootQuot fe mem' u₁ idx = readRootQuot fe mem u₁ idx :=
    read_slot hread (Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt hu hidx)
      (by wram_omega) (by wram_omega)
  have hslice (u₁ : ℕ) (hu : u₁ < fe.numRoots) :=
    extractBTreeSlice_congr (e := rootSliceEnv fe u₁) (nSlice := fe.nSlice)
      (mem := mem) (mem' := mem') fun off width hlo hhi => by
        rw [btreeSliceBits_rootSliceEnv] at hhi
        have hm := StrideOmega.mul_add_le_of_lt (s := oneSliceBits fe) hu
        dsimp only [rootSliceEnv] at hlo hhi
        exact hread off width (by wram_omega) (by wram_omega [hm])
  have hpool := (show rootCountsOf fe mem' = rootCountsOf fe mem from
      funext fun u₁ => ite_congr rfl (hcnt u₁) fun _ => rfl) ▸ hcore.pool.congr (mem' := mem')
    (fun idx hidx => by
      dsimp only [readDirField, rootPoolEnv]
      exact read_slot hread (poolDirFields_rootPoolEnv hK1 ▸ hidx) (by wram_omega) (by wram_omega))
    (fun p hp => by
      dsimp only [readPoolSlot, rootPoolEnv] at hp ⊢
      exact read_slot hread hp (by wram_omega) (by wram_omega))
  have hcnt_le (u₁ : ℕ) (hu : u₁ < fe.numRoots) : readRootCount fe mem u₁ ≤ fe.tableCap1 := by
    simpa only [rootCountsOf, rootPoolEnv, ite_eq_left hu] using (hcore.pool.root_bounds u₁ hu).1
  have hmap (u₁ : ℕ) (hu : u₁ < fe.numRoots) : rootMapOf fe mem' u₁ = rootMapOf fe mem u₁ :=
    funext fun k => (congrArg (List.find? _ ∘ List.range) (hcnt u₁ hu)).trans
      (List.find?_congr rfl fun idx hidx =>
        congrArg (· == k) (hkey u₁ hu idx ((List.mem_range.mp hidx).trans_le (hcnt_le u₁ hu))))
  refine ⟨vals, ⟨hcore.fe_eq, hpool, fun u₁ hu => hins u₁ hu ▸ hcore.insCount_le u₁ hu,
    fun u₁ hu idx hidx => hquot u₁ hu idx ((hcnt u₁ hu ▸ hidx).trans_le (hcnt_le u₁ hu)) ▸
      hcore.quot_lt u₁ hu idx (hcnt u₁ hu ▸ hidx),
    fun u₁ hu i hi j hj hij => hcore.key_inj u₁ hu i (hcnt u₁ hu ▸ hi) j (hcnt u₁ hu ▸ hj) (by
      rwa [hkey u₁ hu i ((hcnt u₁ hu ▸ hi).trans_le (hcnt_le u₁ hu)),
        hkey u₁ hu j ((hcnt u₁ hu ▸ hj).trans_le (hcnt_le u₁ hu))] at hij),
    fun u₁ hu => hins u₁ hu ▸ hslice u₁ hu ▸ hmap u₁ hu ▸ hcore.slice_valid u₁ hu⟩,
    fun u₁ k => by
      have hu₁ : u₁.val < fe.numRoots := hnum.symm ▸ u₁.isLt
      rw [htbl u₁ k, hmap u₁.val hu₁]
      rcases hm : rootMapOf fe mem u₁.val k.val with _ | idx
      · rfl
      · exact congrArg Option.some (Prod.ext (hquot u₁.val hu₁ idx
          ((List.mem_range.mp (List.mem_of_find?_eq_some hm)).trans_le (hcnt_le _ hu₁))).symm rfl)⟩

/-- Canonical bit-offset bounds for inner node `(ℓ, u)` (`2 ≤ ℓ < depth`): metadata ends strictly
before `workTmpHdrOffOf`, and payload lies in `[forestBitOffOf, layoutTotalBits)` strictly before
`layoutTotalBits h`. -/
theorem canonical_nodeInner_bounds {U V n R p_min q_min p_max q_max w streamBase ℓ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (h2 : 2 ≤ ℓ) (hlt : ℓ < (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes ℓ)) :
    let P := canonicalSchedule h
    let env := nodeInnerTableEnv h w streamBase ℓ u.val
    env.metaBitOff + innerMetaBits env < workTmpHdrOffOf P ∧
    forestBitOffOf P ≤ env.payloadBitOff ∧
    env.payloadBitOff + innerPayloadBits env < layoutTotalBits h := by
  intro P env
  have hsp_pos : 1 ≤ P.numNodes P.depth * leafSpillHdrBitsOf P :=
    Nat.mul_pos (P.numNodes_pos _) (le_max_left 1 _)
  have hsub3_lt : sub3BaseOffOf P < workTmpHdrOffOf P := by
    dsimp only [workTmpHdrOffOf, leafSpillHdrBaseOffOf, leafSub2BaseOffOf, P] at hsp_pos ⊢
    omega
  have hmul := StrideOmega.mul_add_le_of_lt (s := nodeInnerMetaBits P ℓ) u.isLt
  have hsub := sum_range_add_le (levelInnerMetaSliceBits P) hlt
  rw [levelInnerMetaSliceBits, ite_eq_left ⟨h2, hlt⟩] at hsub
  have hmeta_lt : env.metaBitOff + innerMetaBits env < workTmpHdrOffOf P := by
    dsimp only [env, nodeInnerTableEnv, metaBaseOffOf, innerMetaBits, nodeInnerMetaBits,
      sub3BaseOffOf, P] at hmul hsub hsub3_lt ⊢
    omega
  have hq := sum_range_add_le (fun j => if 2 ≤ j ∧ j < P.depth then
    P.numNodes j * P.tableCap j * Nat.clog 2 (P.quotUniv j) else 0) hlt
  rw [ite_eq_left ⟨h2, hlt⟩] at hq
  have hs := Nat.mul_le_mul_right (Nat.clog 2 P.valBound) (sum_range_add_le
    (fun j => if 2 ≤ j ∧ j < P.depth then P.numNodes j * P.tableCap j else 0) hlt)
  rw [ite_eq_left ⟨h2, hlt⟩, Nat.add_mul] at hs
  have hu_qb := StrideOmega.mul_add_le_of_lt
    (s := P.tableCap ℓ * (Nat.clog 2 (P.quotUniv ℓ) + Nat.clog 2 P.valBound)) u.isLt
  have hmul_eq : P.numNodes ℓ * (P.tableCap ℓ * (Nat.clog 2 (P.quotUniv ℓ) +
      Nat.clog 2 P.valBound)) = P.numNodes ℓ * P.tableCap ℓ * Nat.clog 2 (P.quotUniv ℓ) +
      P.numNodes ℓ * P.tableCap ℓ * Nat.clog 2 P.valBound := by
    rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
  dsimp only [env, nodeInnerTableEnv, innerPayloadBits, innerSlotBits, layoutTotalBits,
    leafSlotsBaseOffOf, payloadBaseOffOf, cumPayloadQuotBitsOf, cumPayloadSlotsOf,
    P] at hq hs hu_qb hmul_eq ⊢
  exact ⟨hmeta_lt, by omega, by omega⟩

/-- Canonical bit-offset bounds for waiting-list level `ℓ` and node `u` (`2 ≤ ℓ ≤ depth`): both
the node slice and the full level slice end strictly before `workTmpHdrOffOf`. -/
theorem canonical_waitLevel_bounds {U V n R p_min q_min p_max q_max w streamBase ℓ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes ℓ)) :
    let P := canonicalSchedule h
    (nodeWaitEnv P w streamBase ℓ u.val).waitBitOff +
      waitSliceBits (nodeWaitEnv P w streamBase ℓ u.val) < workTmpHdrOffOf P ∧
    waitBaseOffOf P ℓ + P.numNodes ℓ * nodeWaitSliceBits P ℓ < workTmpHdrOffOf P := by
  intro P
  have hsp_pos : 1 ≤ P.numNodes P.depth * leafSpillHdrBitsOf P :=
    Nat.mul_pos (P.numNodes_pos _) (le_max_left 1 _)
  have hmeta_lt : metaRegionOffOf P < workTmpHdrOffOf P := by
    dsimp only [workTmpHdrOffOf, leafSpillHdrBaseOffOf, leafSub2BaseOffOf, sub3BaseOffOf,
      P] at hsp_pos ⊢
    omega
  have hmul := StrideOmega.mul_add_le_of_lt (s := nodeWaitSliceBits P ℓ) u.isLt
  have hsub := sum_range_add_le (levelWaitSliceBits P) (Nat.lt_add_one_of_le hℓ)
  rw [levelWaitSliceBits, ite_eq_left ⟨h2, hℓ⟩] at hsub
  dsimp only [nodeWaitEnv, waitBaseOffOf, waitSliceBits, nodeWaitSliceBits, metaRegionOffOf,
    P] at hmul hsub hmeta_lt ⊢
  exact ⟨by omega, by omega⟩

/-- Canonical leaf sub-index bit slice for leaf `u` ends within `[0, workTmpHdrOffOf)` across both
`depth < 3` and `3 ≤ depth` layouts. -/
theorem canonical_leafSub_bounds {U V n R p_min q_min p_max q_max w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (u : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    leafSubBitOff tl.leafStageEnv u.val + tl.mmRep.subBits ≤ workTmpHdrOffOf P := by
  intro P tl
  by_cases h3 : 3 ≤ P.depth
  · have htot := numNodes_div_eq_two_pow_cumBranchFrom P h3 ▸
      sub3RelOff_add_level_le_total P (leafSubBitsOf P) h3 le_rfl
    have hdiv_lt : u.val >>> (P.cumBranchBits P.depth - P.cumBranchBits 3) < P.numNodes 3 := by
      rw [Nat.shiftRight_eq_div_pow]
      refine Nat.div_lt_of_lt_mul ?_
      dsimp only [TreeSchedule.numNodes]
      rw [← Nat.pow_add, Nat.sub_add_cancel (P.cumBranchBits_mono h3)]
      exact u.isLt
    have hmul := StrideOmega.mul_add_le_of_lt (s := sub3NodeBits P (leafSubBitsOf P) P.depth)
      (Nat.and_two_pow_sub_one_eq_mod u.val (P.cumBranchBits P.depth - P.cumBranchBits 3) ▸
        Nat.mod_lt _ (Nat.two_pow_pos _))
    have hu3 := StrideOmega.mul_add_le_of_lt (s := sub3TotalBits P (leafSubBitsOf P)) hdiv_lt
    have hl2_le := (le_workTmpHdrOff P).2.1
    simp only [sub3NodeBits, TreeSchedule.nodeHashSeedBits, ite_eq_right (by omega : P.depth ≠ 0),
      ite_eq_right (Nat.lt_irrefl _), zero_add] at hmul htot
    dsimp only [cumBranchFrom, leafSubBitOff, TreeLayout.leafStageEnv, leafSub2BaseOffOf,
      sub3RegionBitsOf, P, tl, canonicalTreeLayout, canonicalMinimapReplaceLayout,
      mkCanonicalDfsEnv] at h3 htot hmul hu3 hl2_le ⊢
    simp only [ite_eq_right (by omega : ¬(canonicalSchedule h).depth < 3),
      ite_eq_left h3] at hl2_le ⊢
    omega
  · have hmul := StrideOmega.mul_add_le_of_lt (s := leafSubBitsOf P) u.isLt
    have hsh_le := (le_workTmpHdrOff P).1
    dsimp only [leafSubBitOff, TreeLayout.leafStageEnv, leafSpillHdrBaseOffOf, leafSub2BitsOf, P,
      tl, canonicalTreeLayout, canonicalMinimapReplaceLayout,
      mkCanonicalDfsEnv] at h3 hmul hsh_le ⊢
    rw [ite_eq_left (by omega : (canonicalSchedule h).depth < 3)] at hsh_le ⊢
    omega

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
  obtain ⟨hmeta_lt, hpay_lo, hpay_lt⟩ := canonical_nodeInner_bounds (w := w)
    (streamBase := (canonicalTreeLayout h w base).mm.streamBase) h h2 hlt u
  exact (hinner ℓ h2 hlt u).congr (hrba_pre _ _ hmeta_lt.le)
    fun off width hlo hhi => hrba_pay off width (hpay_lo.trans hlo) (hhi.trans hpay_lt.le)

private theorem congrTreeMemRep_leaf {U V n R p_min q_min p_max q_max w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {leaves : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth) →
      (canonicalSchedule h).LeafNode}
    {mem mem' : ℕ → ℕ}
    (hle : ∀ u : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth),
      let tl := canonicalTreeLayout h w base
      SplitLeafRep tl.leafStageEnv tl.sp.memBits ((canonicalSchedule h).quotUniv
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
      let tl := canonicalTreeLayout h w base
      SplitLeafRep tl.leafStageEnv tl.sp.memBits ((canonicalSchedule h).quotUniv
        (canonicalSchedule h).depth) (canonicalSchedule h).valBound scheme u.val
        (leaves u).toFixedEncoded mem' := by
  intro u
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w base
  have hsub : readBitsAt tl.mm.streamBase (leafSubBitOff tl.leafStageEnv u.val) tl.mmRep.subBits w
        mem' =
      readBitsAt tl.mm.streamBase (leafSubBitOff tl.leafStageEnv u.val) tl.mmRep.subBits w mem :=
    hrba_pre _ _ (canonical_leafSub_bounds (w := w) (base := base) h u)
  have hsp : readBitsAt tl.mm.streamBase (leafSpillHdrBitOff tl.leafStageEnv u.val)
        tl.dl.leafSpillHdrBits w mem' =
      readBitsAt tl.mm.streamBase (leafSpillHdrBitOff tl.leafStageEnv u.val)
        tl.dl.leafSpillHdrBits w mem :=
    read_slot (fun o wd _ => hrba_pre o wd) u.isLt (Nat.zero_le _) le_rfl
  have hsl (b : Fin tl.mm.nLeaf) :
      readLeafSlotVal tl.mm.streamBase
        (leafSlotsBitOff tl.leafStageEnv tl.sp.memBits u.val + b.val * tl.sp.memBits)
        tl.sp.memBits tl.mm.w mem' =
      readLeafSlotVal tl.mm.streamBase
        (leafSlotsBitOff tl.leafStageEnv tl.sp.memBits u.val + b.val * tl.sp.memBits)
        tl.sp.memBits tl.mm.w mem := by
    have hmul := StrideOmega.mul_add_le_of_lt (s := Spillover.memBits (leafX P) (leafN P))
      (Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt u.isLt b.isLt)
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc] at hmul
    set sOff := leafSlotsBitOff tl.leafStageEnv tl.sp.memBits u.val + b.val * tl.sp.memBits
    have hbd : forestBitOffOf (canonicalSchedule h) ≤ sOff ∧
        sOff + tl.sp.memBits ≤ layoutTotalBits h := by
      dsimp only [sOff, leafSlotsBitOff, TreeLayout.leafStageEnv, leafSlotsBaseOffOf,
        payloadBaseOffOf, layoutTotalBits, P, tl, canonicalTreeLayout,
        canonicalMinimapEnv] at hmul ⊢
      omega
    rw [show tl.mm.w = w from rfl]
    dsimp only [readLeafSlotVal, readLeafSlot]
    split_ifs with hm0 hle_w
    · rfl
    · exact congrArg (· + 0 * 2 ^ w) (hrba_pay _ _ hbd.1 hbd.2)
    · rw [hrba_pay _ w hbd.1 (by omega), hrba_pay _ (tl.sp.memBits - w) (by omega) (by omega)]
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
  have hchain := le_workTmpHdrOff P
  have hmm_le : mmTablesEndOff tl.mm tl.mmRep ≤ workTmpHdrOffOf P := hchain.2.2.2.2.2.2.2.2.2.2.2
  have hlkp_le : mmLookupEndOff tl.mm ≤ workTmpHdrOffOf P :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans
      ((Nat.le_add_right _ _).trans hmm_le))
  have htab_le : mmTabBitOffOf P ≤ workTmpHdrOffOf P :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hlkp_le)
  have hsc_le : sentCountBitsOf P + 1 ≤ mmTabBitOffOf P := Nat.le_add_right _ _
  refine ⟨?_,
    hrep.mmTabRep.congr fun off width _ hhi => hrba_pre off width (hhi.trans hlkp_le),
    hrep.mmTransRep.congr fun off width _ hhi => hrba_pre off width (hhi.trans hmm_le),
    hrep.chooseRep.congr fun off width _ hhi =>
      hrba_pre off width (hhi.trans hchain.2.2.2.2.2.2.2.2.2.2.1),
    (hrba_pre 0 tl.dl.sentCountBits (by
      dsimp only [P, tl, canonicalTreeLayout] at hsc_le htab_le ⊢
      omega)).trans hrep.sentCount_eq,
    (hrba_pre tl.dl.sentCountBits 1 (by
      dsimp only [P, tl, canonicalTreeLayout] at hsc_le htab_le ⊢
      omega)).trans hrep.padCard_eq.2⟩
  refine hrep.schemeExtracted.symm ▸ funext fun a => extractPerm_congr fun k => ?_
  have hmul := StrideOmega.mul_add_le_of_lt (s := schemeElemBitsOf P)
    (Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt a.isLt k.isLt)
  rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc] at hmul
  exact hrba_pre _ _ (by
    dsimp only [P, tl, canonicalTreeLayout, leafU, leafN, mmTabBitOffOf] at hmul htab_le ⊢
    omega)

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
  have hchain := le_workTmpHdrOff P
  refine ⟨hrep.descRep.congr fun off _ hhi => hrba_pre off tl.dfs.descFieldBits
      (hhi.trans hchain.2.2.2.2.2.2.2.2.1),
    fun h3 M hM id3 => ?_, fun h3 u₃ => ?_, fun ℓ h2 hℓ u => ?_⟩
  · have hidx_lt : (M <<< P.idBits 3) + id3.val < 2 ^ (tl.dfs.sub3TotalBits + P.idBits 3) := by
      rw [Nat.shiftLeft_eq, Nat.mul_comm M, Nat.pow_add]
      exact Nat.mul_add_lt_mul_of_lt_of_lt hM id3.isLt
    have htb : dfsTabBitsOf P = 2 ^ (tl.dfs.sub3TotalBits + P.idBits 3) * tl.dfs.dfsEntryBits :=
      ite_eq_left h3
    have heq := read_slot (off := tl.dfs.dfsTabOff) (s := tl.dfs.dfsEntryBits)
      (fun o wd _ => hrba_pre o wd) hidx_lt (Nat.zero_le _) (by
      have hseed_le := hchain.2.2.2.2.2.2.1
      dsimp only [seedRegionOffOf, P, tl, canonicalTreeLayout,
        mkCanonicalDfsEnv] at htb hseed_le ⊢
      omega)
    rw [show tl.dfs.sc.streamBase = tl.mm.streamBase from rfl, show tl.dfs.sc.w = w from rfl, heq]
    exact hrep.dfsTabRep h3 M hM id3
  · have hreg : sub3RegionBitsOf P = P.numNodes 3 * sub3TotalBits P (leafSubBitsOf P) :=
      ite_eq_left h3
    have heq := read_slot (off := tl.dfs.sub3BaseOff) (s := tl.dfs.sub3TotalBits)
      (fun o wd _ => hrba_pre o wd) u₃.isLt (Nat.zero_le _) (by
      have hl2_le := hchain.2.1
      dsimp only [leafSub2BaseOffOf, P, tl, canonicalTreeLayout,
        mkCanonicalDfsEnv] at hreg hl2_le ⊢
      omega)
    change readBitsAt tl.mm.streamBase (tl.dfs.sub3BaseOff + u₃.val * tl.dfs.sub3TotalBits)
        (sub3TotalBits P (leafSubBitsOf P)) w mem' = _ at heq
    rw [heq]
    exact hrep.sub3Matches h3 u₃
  · have hw := (canonical_waitLevel_bounds (w := w) (streamBase := tl.mm.streamBase) h h2 hℓ u).1
    exact (hrep.waitRep ℓ h2 hℓ u).congr fun off width _ hhi =>
      hrba_pre off width (hhi.trans hw.le)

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

/-- Whole-bitstream frame congruence for `TreeMemRep` and `rootForestPot`: any memory mutation
preserving the `clmul` table and every bitstream word in
`[streamBase, streamBase + packedWords (layoutTotalBits h) 1 w)` preserves both
`TreeMemRep h w base scheme st padCard` and `rootForestPot tl.fe`. -/
theorem congrTreeMemRep_stream {U V n R p_min q_min p_max q_max w base padCard : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {mem mem' : ℕ → ℕ}
    (hw_pos : 0 < w) (hU : U ≤ 2 ^ w)
    (hrep : TreeMemRep h w base scheme st padCard mem)
    (hcl : ClmulTabRep (canonicalTreeLayout h w base).dfs.sc.clmulBase
      (clmulChunkBits (canonicalSchedule h).cap) w mem')
    (hst : ∀ a, (canonicalTreeLayout h w base).mm.streamBase ≤ a →
      a < (canonicalTreeLayout h w base).mm.streamBase +
        packedWords (layoutTotalBits h) 1 w →
      mem' a = mem a) :
    let tl := canonicalTreeLayout h w base
    TreeMemRep h w base scheme st padCard mem' ∧
    rootForestPot tl.fe mem' = rootForestPot tl.fe mem := by
  intro tl
  have hwth_le : workTmpHdrOffOf (canonicalSchedule h) ≤ layoutTotalBits h := by
    dsimp only [layoutTotalBits, leafSlotsBaseOffOf, payloadBaseOffOf, forestBitOffOf,
      workRKeysOffOf, workRootOverflowSlotsOffOf, workRootOverflowCntOffOf,
      workBridgeSeedOffOf, workRootPrefOffOf, workBucketCntOffOf, workSubtreeItemsOffOf,
      workRadixCntOffOf, workRadixTmpOffOf, workRadixArrOffOf, workPathOffOf]
    omega
  have hrba_all : ∀ off width, off + width ≤ layoutTotalBits h →
      readBitsAt tl.mm.streamBase off width w mem' =
        readBitsAt tl.mm.streamBase off width w mem := fun _ _ hle =>
    readBitsAt_congr_of_add_le hw_pos hle hst
  have hrep' := congrTreeMemRep_nonwork hU hrep hcl
    (fun off width hhi => hrba_all off width (hhi.trans hwth_le))
    (fun _ _ _ => hrba_all _ _)
  have hfbo_tb : tl.fe.forestBitOff + rootForestBits tl.fe ≤ layoutTotalBits h := by
    change forestBitOffOf (canonicalSchedule h) +
      rootForestBits (canonicalRootForestEnv h 0 0 (forestBitOffOf (canonicalSchedule h))) ≤
      layoutTotalBits h
    dsimp only [layoutTotalBits, leafSlotsBaseOffOf, payloadBaseOffOf]
    omega
  have hpot' : rootForestPot tl.fe mem' = rootForestPot tl.fe mem := by
    refine rootForestPot_eq_of_hdr_dir
      (fun off width _ hhi => hrba_all off width ?_)
      (fun off width _ hhi => hrba_all off width ?_)
    · dsimp only [rootSlicesOff, rootQuotArrOff, rootKeyArrOff, rootForestBits,
        rootForestMetaBits] at hhi hfbo_tb ⊢
      omega
    · dsimp only [rootPoolValOff, rootPoolOff, rootQuotArrOff, rootKeyArrOff,
        rootSlicesOff, rootForestBits, rootForestMetaBits] at hhi hfbo_tb ⊢
      omega
  exact ⟨hrep', hpot'⟩

/-! ## Section 2: Non-Vacuity Check -/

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
  have hU_eq : (2 ^ L) ^ (1 + 1) = (2 ^ (2 * L)) ^ 1 :=
    (pow_one (2 ^ (2 * L))).symm ▸
      (Nat.pow_mul 2 _ 2).symm.trans (congrArg (2 ^ ·) (Nat.mul_comm _ 2))
  have hreg : ValidRegime (2 ^ (2 * L)) 2 (2 ^ L) (2 ^ L) 1 1 1 1 := by
    refine ⟨le_rfl, le_rfl, le_rfl, by decide, le_rfl, hU_eq.le, hU_eq.symm.le,
      Nat.two_pow_pos _, le_rfl, ?_⟩
    rw [Nat.log_pow Nat.one_lt_two]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hU_le : 2 ^ (2 * L) ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos (Nat.le_succ _)
  let P := canonicalSchedule hreg
  let tl := canonicalTreeLayout hreg w 0
  have hw_pos : 0 < w := by omega
  have hws_lt : workTmpHdrOffOf P < forestBitOffOf P := by
    have hhb : 1 ≤ leafHdrBits P := le_max_left 1 _
    dsimp only [forestBitOffOf, workRKeysOffOf, workRootOverflowSlotsOffOf,
      workRootOverflowCntOffOf, workBridgeSeedOffOf, workRootPrefOffOf, workBucketCntOffOf,
      workSubtreeItemsOffOf, workRadixCntOffOf, workRadixTmpOffOf, workRadixArrOffOf,
      workPathOffOf]
    omega
  refine ⟨2 ^ (2 * L), 2, 2 ^ L, 2 ^ L, w, 0, hreg, hU_le, hws_lt,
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
