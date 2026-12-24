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

/-!
# Canonical Region Bounds and Bitstream Congruence for `TreeMemRep`

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Section 5). Provides the shared canonical region-ordering chain, tight slice and disjointness
bounds, and per-region `TreeMemRep` congruence lemmas under `U ≤ 2 ^ w`, and derives
`congrTreeMemRep_nonwork` (preserving `TreeMemRep h w base scheme st padCard` across workspace
mutations whenever the `clmul` table, `[0, workTmpHdrOffOf P)`, and
`[forestBitOffOf P, layoutTotalBits h)` are preserved) and `congrTreeMemRep_stream`
(whole-bitstream preservation of both `TreeMemRep` and `rootForestPot`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.RegionOrder`:
  adjacent canonical bitstream region-ordering inequalities from `mmLookupEndOff` through
  `layoutTotalBits h`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.sub3NodeOff`:
  canonical bitstream offset of node `(j, v_rel)` inside level-3 DFS subtree slice `u₃`.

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
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.canonical_region_order`:
  establishes `RegionOrder h` for any `ValidRegime`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.innerPayload_end_le`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.innerPayload_bounds_canonical`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.waitSlice_end_le`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.waitSlice_bounds_canonical`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.innerMeta_bounds`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.leaf_hdr_bounds`:
  tight canonical bit-offset bounds for inner-node payload and metadata slices, waiting-list
  slices, and split leaf headers.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.sub3_node_disj_leafSub`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.leafSub_disj`:
  ordered separation of DFS subtree node slices and distinct leaf sub-index slices from a target
  leaf's `leafSubBitOff` slice.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.treeMemRep_of_preserved_prefix`:
  rebuilds `TreeMemRep` from `ClmulTabRep`, agreement on `[0, altSeedRegionOffOf P)`, equal seeds
  and sentinel count, and the five mutable region invariants.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.root_and_pot_congr`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.sub3Matches_of_node_reads`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.sub3Matches_congr_all`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.innerRep_congr_all`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.waitRep_congr_all`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.splitLeaf_congr`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.leavesRep_congr_all`:
  tight per-region congruence transfers backing both the non-workspace frames here and
  single-region update frames in `UpdateOps.Frame`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.level_slot_end_le`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.sub3_slice_end_le`,
  `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.leafSub_eq_ge3`:
  cumulative level-slot end bound, level-3 DFS subtree slice end bound, and the `3 ≤ depth`
  `leafSubBitOff` decomposition into `sub3NodeOff`.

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
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SchemeSampler
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleBase
open Cslib.Probability
open Cslib.Tactic

private theorem sum_range_add_le (f : ℕ → ℕ) {ℓ N : ℕ} (h : ℓ < N) :
    (∑ j ∈ Finset.range ℓ, f j) + f ℓ ≤ ∑ j ∈ Finset.range N, f j :=
  Finset.sum_range_succ f ℓ ▸ Finset.sum_le_sum_of_subset (Finset.range_mono h)

/-- Slot `u < count` of stride `s` inside level `ℓ < N` (with `f ℓ = count * s`) ends at or before
the cumulative prefix offset of level `N`. -/
theorem level_slot_end_le (f : ℕ → ℕ) {b ℓ N u count s : ℕ}
    (hℓN : ℓ < N) (hu : u < count) (hf : f ℓ = count * s) :
    b + (∑ j ∈ Finset.range ℓ, f j) + u * s + s ≤ b + ∑ j ∈ Finset.range N, f j := by
  have hsum := sum_range_add_le f hℓN
  rw [hf] at hsum
  have hm := StrideOmega.mul_add_le_of_lt (s := s) hu
  omega

private theorem prefix_le_altSeed (P : TreeSchedule) :
    sentCountBitsOf P + 1 ≤ altSeedRegionOffOf P ∧
    mmTabBitOffOf P ≤ altSeedRegionOffOf P ∧
    mmLookupEndOff (canonicalMinimapEnv P 0 0) ≤ altSeedRegionOffOf P ∧
    chooseTabOffOf P ≤ altSeedRegionOffOf P ∧
    elemTabOffOf P ≤ altSeedRegionOffOf P ∧
    dfsScratchOffOf P ≤ altSeedRegionOffOf P ∧
    seedRegionOffOf P ≤ altSeedRegionOffOf P := by
  have hsd : seedRegionOffOf P ≤ altSeedRegionOffOf P := Nat.le_add_right _ _
  have hds : dfsScratchOffOf P ≤ altSeedRegionOffOf P :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hsd)
  have hel : elemTabOffOf P ≤ altSeedRegionOffOf P :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans
      ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hds)))
  have hch : chooseTabOffOf P ≤ altSeedRegionOffOf P := (Nat.le_add_right _ _).trans hel
  have hlkp : mmLookupEndOff (canonicalMinimapEnv P 0 0) ≤ altSeedRegionOffOf P :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hch))
  have hmm : mmTabBitOffOf P ≤ altSeedRegionOffOf P :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hlkp)
  exact ⟨(Nat.le_add_right _ _).trans hmm, hmm, hlkp, hch, hel, hds, hsd⟩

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

/-! ## Section 1: Canonical Region Ordering and Tight Slice Bounds -/

/-- Adjacent canonical bitstream region-ordering inequalities for `canonicalSchedule h`, from the
end of the minimap lookup tables through `layoutTotalBits h`. -/
structure RegionOrder {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) : Prop where
  /-- Minimap lookup tables end at or before the alternate-seed region. -/
  lkp_alt : mmLookupEndOff (canonicalMinimapEnv (canonicalSchedule h) 0 0) ≤
    altSeedRegionOffOf (canonicalSchedule h)
  /-- Alternate-seed region starts at or before the waiting-list region. -/
  alt_w : altSeedRegionOffOf (canonicalSchedule h) ≤ waitRegionOffOf (canonicalSchedule h)
  /-- Waiting-list region starts at or before the inner-metadata region. -/
  w_m : waitRegionOffOf (canonicalSchedule h) ≤ metaRegionOffOf (canonicalSchedule h)
  /-- Inner-metadata region starts at or before the level-3 DFS subtree region. -/
  m_s3 : metaRegionOffOf (canonicalSchedule h) ≤ sub3BaseOffOf (canonicalSchedule h)
  /-- Level-3 DFS subtree region starts at or before the depth-2 leaf sub-index region. -/
  s3_l2 : sub3BaseOffOf (canonicalSchedule h) ≤ leafSub2BaseOffOf (canonicalSchedule h)
  /-- Depth-2 leaf sub-index region starts at or before the leaf spillover-header region. -/
  l2_lsh : leafSub2BaseOffOf (canonicalSchedule h) ≤ leafSpillHdrBaseOffOf (canonicalSchedule h)
  /-- Leaf spillover-header region starts strictly before the staged-header workspace. -/
  lsh_lt_wth : leafSpillHdrBaseOffOf (canonicalSchedule h) < workTmpHdrOffOf (canonicalSchedule h)
  /-- Staged-header workspace slot ends strictly before the level-1 root forest. -/
  wth_fbo : workTmpHdrOffOf (canonicalSchedule h) + leafHdrBits (canonicalSchedule h) <
    forestBitOffOf (canonicalSchedule h)
  /-- Level-1 root forest starts at or before the inner-node payload region. -/
  fbo_pay : forestBitOffOf (canonicalSchedule h) ≤ payloadBaseOffOf h
  /-- Inner-node payload region starts at or before the leaf spillover-slot region. -/
  pay_sl : payloadBaseOffOf h ≤ leafSlotsBaseOffOf h
  /-- Leaf spillover-slot region starts strictly before `layoutTotalBits h`. -/
  sl_lt_tb : leafSlotsBaseOffOf h < layoutTotalBits h

/-- Canonical bitstream regions satisfy `RegionOrder h` for every `ValidRegime`. -/
theorem canonical_region_order {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) : RegionOrder h := by
  let P := canonicalSchedule h
  obtain ⟨_, _, hlkp, _⟩ := prefix_le_altSeed P
  have hsp_pos : 0 < P.numNodes P.depth * leafSpillHdrBitsOf P :=
    Nat.mul_pos (P.numNodes_pos _) (le_max_left 1 _)
  have hlw : leafSpillHdrBaseOffOf P < workTmpHdrOffOf P := by
    dsimp only [workTmpHdrOffOf]
    omega
  have hst : leafSlotsBaseOffOf h < layoutTotalBits h := by
    dsimp only [layoutTotalBits]
    omega
  exact ⟨hlkp, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _,
    Nat.le_add_right _ _, Nat.le_add_right _ _, hlw,
    workTmpHdrOffOf_add_leafHdrBits_lt_forestBitOffOf P, Nat.le_add_right _ _,
    (Nat.le_add_right _ _).trans (Nat.le_add_right _ _), hst⟩

/-- Every inner-level node entry `(j, v_rel)` with `3 ≤ j < P.depth` inside a level-3 DFS subtree
slice finishes at or before the leaf-level relative offset `sub3RelOff P leafSubBits P.depth`. -/
private theorem sub3RelOff_inner_le_depth (P : TreeSchedule) (leafSubBits : ℕ)
    {j v_rel : ℕ} (h3j : 3 ≤ j) (hj_lt : j < P.depth)
    (hv_rel : v_rel < 2 ^ cumBranchFrom P 3 j) :
    sub3RelOff P leafSubBits j + (v_rel + 1) * sub3NodeBits P leafSubBits j ≤
      sub3RelOff P leafSubBits P.depth := by
  have hsum : sub3RelOff P leafSubBits j +
      (P.numNodes j / P.numNodes 3) * sub3NodeBits P leafSubBits j ≤
      sub3RelOff P leafSubBits P.depth := by
    dsimp only [sub3RelOff]
    rw [← Finset.sum_Ico_succ_top h3j
      (fun m => (P.numNodes m / P.numNodes 3) * sub3NodeBits P leafSubBits m)]
    exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right hj_lt)
  rw [numNodes_div_eq_two_pow_cumBranchFrom P h3j] at hsum
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ hv_rel) _).trans hsum

/-- Canonical inner-node payload slice for `(ℓ, u)` (`2 ≤ ℓ < depth`) ends at or before the
cumulative payload start offset of any strictly later level `N > ℓ`. -/
theorem innerPayload_end_le {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w streamBase : ℕ) {ℓ N : ℕ}
    (h2 : 2 ≤ ℓ) (hlt : ℓ < (canonicalSchedule h).depth) (hℓN : ℓ < N)
    (u : Fin ((canonicalSchedule h).numNodes ℓ)) :
    let P := canonicalSchedule h
    let ie := nodeInnerTableEnv h w streamBase ℓ u.val
    ie.payloadBitOff + innerPayloadBits ie ≤
      payloadBaseOffOf h + cumPayloadQuotBitsOf P N +
        cumPayloadSlotsOf P N * Nat.clog 2 P.valBound := by
  intro P ie
  have hq : cumPayloadQuotBitsOf P ℓ +
      P.numNodes ℓ * P.tableCap ℓ * Nat.clog 2 (P.quotUniv ℓ) ≤ cumPayloadQuotBitsOf P N := by
    simpa only [cumPayloadQuotBitsOf, P, ite_eq_left (And.intro h2 hlt)] using
      sum_range_add_le (fun j => if 2 ≤ j ∧ j < P.depth then
        P.numNodes j * P.tableCap j * Nat.clog 2 (P.quotUniv j) else 0) hℓN
  have hs0 : cumPayloadSlotsOf P ℓ + P.numNodes ℓ * P.tableCap ℓ ≤ cumPayloadSlotsOf P N := by
    simpa only [cumPayloadSlotsOf, P, ite_eq_left (And.intro h2 hlt)] using
      sum_range_add_le (fun j => if 2 ≤ j ∧ j < P.depth then
        P.numNodes j * P.tableCap j else 0) hℓN
  have hs : cumPayloadSlotsOf P ℓ * Nat.clog 2 P.valBound +
      P.numNodes ℓ * P.tableCap ℓ * Nat.clog 2 P.valBound ≤
      cumPayloadSlotsOf P N * Nat.clog 2 P.valBound :=
    (Nat.add_mul _ _ _).symm.le.trans (Nat.mul_le_mul_right (Nat.clog 2 P.valBound) hs0)
  have hu : u.val * (P.tableCap ℓ * (Nat.clog 2 (P.quotUniv ℓ) + Nat.clog 2 P.valBound)) +
      P.tableCap ℓ * (Nat.clog 2 (P.quotUniv ℓ) + Nat.clog 2 P.valBound) ≤
      P.numNodes ℓ * P.tableCap ℓ * Nat.clog 2 (P.quotUniv ℓ) +
        P.numNodes ℓ * P.tableCap ℓ * Nat.clog 2 P.valBound :=
    (StrideOmega.mul_add_le_of_lt u.isLt).trans_eq
      (by rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc])
  dsimp only [ie, nodeInnerTableEnv, innerPayloadBits, innerSlotBits, P] at hq hs hu ⊢
  omega

/-- Canonical inner-node payload slice for `(ℓ, u)` (`2 ≤ ℓ < depth`) lies inside
`[payloadBaseOffOf h, leafSlotsBaseOffOf h)`. -/
theorem innerPayload_bounds_canonical {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w streamBase ℓ : ℕ)
    (h2 : 2 ≤ ℓ) (hlt : ℓ < (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes ℓ)) :
    let ie := nodeInnerTableEnv h w streamBase ℓ u.val
    payloadBaseOffOf h ≤ ie.payloadBitOff ∧
    ie.payloadBitOff + innerPayloadBits ie ≤ leafSlotsBaseOffOf h :=
  ⟨(Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)),
    innerPayload_end_le h w streamBase h2 hlt hlt u⟩

/-- Canonical waiting-list slice for `(ℓ, u)` (`2 ≤ ℓ ≤ depth`) ends at or before
`waitBaseOffOf P N` for any strictly later level `N > ℓ`. -/
theorem waitSlice_end_le (P : TreeSchedule) (w streamBase : ℕ) {ℓ N : ℕ}
    (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ P.depth) (hℓN : ℓ < N) (u : Fin (P.numNodes ℓ)) :
    (nodeWaitEnv P w streamBase ℓ u.val).waitBitOff +
      waitSliceBits (nodeWaitEnv P w streamBase ℓ u.val) ≤ waitBaseOffOf P N :=
  level_slot_end_le (levelWaitSliceBits P) hℓN u.isLt (ite_eq_left ⟨h2, hℓ⟩)

/-- Canonical waiting-list slice for `(ℓ, u)` (`2 ≤ ℓ ≤ depth`) lies inside
`[waitRegionOffOf P, metaRegionOffOf P)`. -/
theorem waitSlice_bounds_canonical (P : TreeSchedule) (w streamBase ℓ : ℕ)
    (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ)) :
    let we := nodeWaitEnv P w streamBase ℓ u.val
    waitRegionOffOf P ≤ we.waitBitOff ∧
    we.waitBitOff + waitSliceBits we ≤ metaRegionOffOf P :=
  ⟨(Nat.le_add_right _ _).trans (Nat.le_add_right _ _),
    waitSlice_end_le P w streamBase h2 hℓ (Nat.lt_succ_of_le hℓ) u⟩

/-- Canonical inner-node metadata slice for `(ℓ, u)` (`2 ≤ ℓ < depth`) lies inside
`[metaRegionOffOf P, sub3BaseOffOf P)`. -/
theorem innerMeta_bounds {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w streamBase : ℕ) {ℓ : ℕ}
    (h2 : 2 ≤ ℓ) (hlt : ℓ < (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes ℓ)) :
    let P := canonicalSchedule h
    let ie := nodeInnerTableEnv h w streamBase ℓ u.val
    metaRegionOffOf P ≤ ie.metaBitOff ∧
    ie.metaBitOff + innerMetaBits ie ≤ sub3BaseOffOf P :=
  ⟨(Nat.le_add_right _ _).trans (Nat.le_add_right _ _),
    level_slot_end_le (levelInnerMetaSliceBits (canonicalSchedule h)) hlt u.isLt
      (ite_eq_left ⟨h2, hlt⟩)⟩

/-- When `3 ≤ P.depth`, level-3 subtree slice `u₃` ends at or before `leafSub2BaseOffOf P`. -/
theorem sub3_slice_end_le (P : TreeSchedule) (h3 : 3 ≤ P.depth)
    (u₃ : Fin (P.numNodes 3)) :
    sub3BaseOffOf P + u₃.val * sub3TotalBits P (leafSubBitsOf P) +
      sub3TotalBits P (leafSubBitsOf P) ≤ leafSub2BaseOffOf P := by
  have hu := StrideOmega.mul_add_le_of_lt (s := sub3TotalBits P (leafSubBitsOf P)) u₃.isLt
  have hreg : sub3RegionBitsOf P = P.numNodes 3 * sub3TotalBits P (leafSubBitsOf P) :=
    ite_eq_left h3
  dsimp only [leafSub2BaseOffOf]
  omega

/-- Canonical bitstream offset of node `(j, v_rel)` inside level-3 DFS subtree slice `u₃`. -/
@[expose] def sub3NodeOff (P : TreeSchedule) (u₃ j v_rel : ℕ) : ℕ :=
  sub3BaseOffOf P + u₃ * sub3TotalBits P (leafSubBitsOf P) +
    sub3RelOff P (leafSubBitsOf P) j + v_rel * sub3NodeBits P (leafSubBitsOf P) j

/-- When `3 ≤ P.depth`, `leafSubBitOff` for canonical leaf `u` lands right after its seed inside
`sub3NodeOff`, with leaf stride `nodeHashSeedBits + leafSubBitsOf` and in-range level-3 ancestor. -/
theorem leafSub_eq_ge3 {U V n R p_min q_min p_max q_max w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (h3 : 3 ≤ (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth)) :
    let P := canonicalSchedule h
    let cb := cumBranchFrom P 3 P.depth
    leafSubBitOff (canonicalTreeLayout h w base).leafStageEnv u.val =
      sub3NodeOff P (u.val / 2 ^ cb) P.depth (u.val % 2 ^ cb) + P.nodeHashSeedBits P.depth ∧
    sub3NodeBits P (leafSubBitsOf P) P.depth =
      P.nodeHashSeedBits P.depth + leafSubBitsOf P ∧
    u.val / 2 ^ cb < P.numNodes 3 := by
  intro P cb
  have hns : P.nodeHashSeedBits P.depth =
      FeistelPerm.idCompressorSeedBits (P.idBits P.depth) (P.idCompRightUniv P.depth) := by
    dsimp only [TreeSchedule.nodeHashSeedBits]
    rw [ite_eq_right (Nat.ne_of_gt (lt_of_lt_of_le (by decide) h3)),
      ite_eq_right (Nat.lt_irrefl _), Nat.zero_add]
  have hsn : sub3NodeBits P (leafSubBitsOf P) P.depth =
      P.nodeHashSeedBits P.depth + leafSubBitsOf P :=
    congrArg (P.nodeHashSeedBits P.depth + ·) (ite_eq_right (Nat.lt_irrefl _))
  refine ⟨?_, hsn, ?_⟩
  · dsimp only [leafSubBitOff, sub3NodeOff, TreeLayout.leafStageEnv, canonicalTreeLayout,
      canonicalMinimapReplaceLayout, mkCanonicalDfsEnv, cb, cumBranchFrom, P] at hns hsn ⊢
    rw [ite_eq_right (Nat.not_lt.mpr h3), ite_eq_left h3, Nat.shiftRight_eq_div_pow,
      Nat.and_two_pow_sub_one_eq_mod, hsn, hns]
  · exact Nat.div_lt_of_lt_mul (n := 2 ^ cb) (lt_of_lt_of_eq u.isLt
      ((numNodes_eq_mul_two_pow_cumBranchFrom P h3).trans (Nat.mul_comm _ _)))

/-- Canonical split-leaf header bounds for leaf `u` across both `depth < 3` and `3 ≤ depth`: the
sub-index slice lies inside `[sub3BaseOffOf P, leafSpillHdrBaseOffOf P)` and the spillover-header
slice ends at or before `workTmpHdrOffOf P`. -/
theorem leaf_hdr_bounds {U V n R p_min q_min p_max q_max w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (u : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth)) :
    let P := canonicalSchedule h
    let ls := (canonicalTreeLayout h w base).leafStageEnv
    sub3BaseOffOf P ≤ leafSubBitOff ls u.val ∧
    leafSubBitOff ls u.val + leafSubBitsOf P ≤ leafSpillHdrBaseOffOf P ∧
    leafSpillHdrBitOff ls u.val + leafSpillHdrBitsOf P ≤ workTmpHdrOffOf P := by
  intro P ls
  have r := canonical_region_order h
  have hsp : leafSpillHdrBitOff ls u.val + leafSpillHdrBitsOf P ≤ workTmpHdrOffOf P :=
    (Nat.add_assoc _ _ _).le.trans (Nat.add_le_add_left (StrideOmega.mul_add_le_of_lt u.isLt) _)
  by_cases h3 : 3 ≤ (canonicalSchedule h).depth
  · obtain ⟨hsub_eq, hsn_d, hdiv⟩ := leafSub_eq_ge3 (w := w) (base := base) h h3 u
    have hrel := sub3RelOff_add_node_le_total P (leafSubBitsOf P) h3 le_rfl
      (Nat.mod_lt u.val (Nat.two_pow_pos (cumBranchFrom P 3 P.depth)))
    have hsl := sub3_slice_end_le P h3 ⟨_, hdiv⟩
    have hl2 := r.l2_lsh
    dsimp only [sub3NodeOff, ls, P] at hsub_eq hsn_d hrel hsl ⊢
    exact ⟨by omega, by omega, hsp⟩
  · have hm := StrideOmega.mul_add_le_of_lt (s := leafSubBitsOf P) u.isLt
    have hs2 := r.s3_l2
    dsimp only [ls, leafSubBitOff, TreeLayout.leafStageEnv, canonicalTreeLayout,
      canonicalMinimapReplaceLayout, mkCanonicalDfsEnv, leafSpillHdrBaseOffOf,
      leafSub2BitsOf, P] at hm hsp ⊢
    simp only [ite_eq_left (Nat.lt_of_not_ge h3)] at hsp ⊢
    exact ⟨by omega, by omega, hsp⟩

/-- For `3 ≤ j ≤ depth`, any sub-slice `[off, off + wd)` of level-3 DFS node entry `(u₃, j, v_rel)`
that stays within the seed prefix when `(u₃, j, v_rel)` is leaf `u` is ordered-disjoint from leaf
`u`'s `leafSubBitOff` slice. -/
theorem sub3_node_disj_leafSub {U V n R p_min q_min p_max q_max w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (u : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth))
    {u₃ j v_rel off wd : ℕ} (h3j : 3 ≤ j) (hjd : j ≤ (canonicalSchedule h).depth)
    (hv : v_rel < 2 ^ cumBranchFrom (canonicalSchedule h) 3 j)
    (hlo : sub3NodeOff (canonicalSchedule h) u₃ j v_rel ≤ off)
    (hhi : off + wd ≤ sub3NodeOff (canonicalSchedule h) u₃ j v_rel +
      sub3NodeBits (canonicalSchedule h) (leafSubBitsOf (canonicalSchedule h)) j)
    (hsame : u₃ = u.val / 2 ^ cumBranchFrom (canonicalSchedule h) 3 (canonicalSchedule h).depth →
      j = (canonicalSchedule h).depth →
      v_rel = u.val % 2 ^ cumBranchFrom (canonicalSchedule h) 3 (canonicalSchedule h).depth →
      off + wd ≤ sub3NodeOff (canonicalSchedule h) u₃ j v_rel +
        (canonicalSchedule h).nodeHashSeedBits j) :
    off + wd ≤ leafSubBitOff (canonicalTreeLayout h w base).leafStageEnv u.val ∨
      leafSubBitOff (canonicalTreeLayout h w base).leafStageEnv u.val +
        leafSubBitsOf (canonicalSchedule h) ≤ off := by
  let P := canonicalSchedule h
  have h3 : 3 ≤ (canonicalSchedule h).depth := h3j.trans hjd
  obtain ⟨hsub_eq, hsn_d, _⟩ := leafSub_eq_ge3 (w := w) (base := base) h h3 u
  have hu_rel := sub3RelOff_add_node_le_total P (leafSubBitsOf P) h3 le_rfl
    (Nat.mod_lt u.val (Nat.two_pow_pos (cumBranchFrom P 3 P.depth)))
  have hj_rel := sub3RelOff_add_node_le_total P (leafSubBitsOf P) h3j hjd hv
  by_cases hu3 : u₃ = u.val / 2 ^ cumBranchFrom (canonicalSchedule h) 3 (canonicalSchedule h).depth
  · subst hu3
    rcases lt_or_eq_of_le hjd with hj_lt | hjeq
    · have hin := sub3RelOff_inner_le_depth P (leafSubBitsOf P) h3j hj_lt hv
      rw [Nat.succ_mul] at hin
      dsimp only [sub3NodeOff, P] at hsub_eq hin hhi
      exact Or.inl (by omega)
    · subst hjeq
      by_cases hve :
          v_rel = u.val % 2 ^ cumBranchFrom (canonicalSchedule h) 3 (canonicalSchedule h).depth
      · subst hve
        exact Or.inl ((hsame rfl rfl rfl).trans_eq hsub_eq.symm)
      · have hd := StrideOmega.mul_trichotomy v_rel
          (u.val % 2 ^ cumBranchFrom P 3 P.depth) (sub3NodeBits P (leafSubBitsOf P) P.depth)
        dsimp only [sub3NodeOff, P] at hsub_eq hsn_d hd hlo hhi
        omega
  · have hd := StrideOmega.mul_trichotomy u₃
      (u.val / 2 ^ cumBranchFrom P 3 P.depth) (sub3TotalBits P (leafSubBitsOf P))
    dsimp only [sub3NodeOff, P] at hsub_eq hsn_d hu_rel hj_rel hd hlo hhi
    omega

/-- Distinct canonical leaves `v ≠ u` have ordered-disjoint `leafSubBitOff` slices across both
`depth < 3` and `3 ≤ depth` layouts. -/
theorem leafSub_disj {U V n R p_min q_min p_max q_max w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {v u : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth)} (hvu : v ≠ u) :
    leafSubBitOff (canonicalTreeLayout h w base).leafStageEnv v.val +
        leafSubBitsOf (canonicalSchedule h) ≤
      leafSubBitOff (canonicalTreeLayout h w base).leafStageEnv u.val ∨
    leafSubBitOff (canonicalTreeLayout h w base).leafStageEnv u.val +
        leafSubBitsOf (canonicalSchedule h) ≤
      leafSubBitOff (canonicalTreeLayout h w base).leafStageEnv v.val := by
  have hvn := Fin.val_ne_of_ne hvu
  by_cases h3 : 3 ≤ (canonicalSchedule h).depth
  · obtain ⟨hveq, hvsn, _⟩ := leafSub_eq_ge3 (w := w) (base := base) h h3 v
    have hpos := Nat.two_pow_pos (cumBranchFrom (canonicalSchedule h) 3 (canonicalSchedule h).depth)
    exact sub3_node_disj_leafSub h u
      (u₃ := v.val / 2 ^ cumBranchFrom (canonicalSchedule h) 3 (canonicalSchedule h).depth)
      h3 le_rfl (Nat.mod_lt v.val hpos) ((Nat.le_add_right _ _).trans_eq hveq.symm)
      (by rw [hveq, hvsn, Nat.add_assoc])
      fun hd _ hm => absurd (((Nat.div_mod_unique hpos).mp ⟨hd, hm⟩).1.symm.trans
        (Nat.mod_add_div u.val _)) hvn
  · have hd := StrideOmega.mul_trichotomy v.val u.val (leafSubBitsOf (canonicalSchedule h))
    dsimp only [leafSubBitOff, TreeLayout.leafStageEnv, canonicalTreeLayout,
      canonicalMinimapReplaceLayout, mkCanonicalDfsEnv]
    simp only [ite_eq_left (Nat.lt_of_not_ge h3)]
    omega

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
  have r := canonical_region_order h
  obtain ⟨_, hm_hi⟩ := innerMeta_bounds h w streamBase h2 hlt u
  obtain ⟨hp_lo, hp_hi⟩ := innerPayload_bounds_canonical h w streamBase ℓ h2 hlt u
  exact ⟨(hm_hi.trans (r.s3_l2.trans r.l2_lsh)).trans_lt r.lsh_lt_wth,
    r.fbo_pay.trans hp_lo, hp_hi.trans_lt r.sl_lt_tb⟩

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
  have r := canonical_region_order h
  have hm_lt : metaRegionOffOf P < workTmpHdrOffOf P :=
    (r.m_s3.trans (r.s3_l2.trans r.l2_lsh)).trans_lt r.lsh_lt_wth
  have hsub := sum_range_add_le (levelWaitSliceBits P) (Nat.lt_add_one_of_le hℓ)
  rw [levelWaitSliceBits, ite_eq_left ⟨h2, hℓ⟩] at hsub
  refine ⟨(waitSlice_bounds_canonical P w streamBase ℓ h2 hℓ u).2.trans_lt hm_lt, ?_⟩
  dsimp only [waitBaseOffOf, metaRegionOffOf, P] at hsub hm_lt ⊢
  omega

/-- Canonical leaf sub-index bit slice for leaf `u` ends within `[0, workTmpHdrOffOf)` across both
`depth < 3` and `3 ≤ depth` layouts. -/
theorem canonical_leafSub_bounds {U V n R p_min q_min p_max q_max w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (u : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    leafSubBitOff tl.leafStageEnv u.val + tl.mmRep.subBits ≤ workTmpHdrOffOf P := by
  obtain ⟨_, hhi, _⟩ := leaf_hdr_bounds (w := w) (base := base) h u
  exact hhi.trans (canonical_region_order h).lsh_lt_wth.le

/-! ## Section 2: Prefix, Per-Region, and Non-Workspace Congruence -/

/-- Rebuild `TreeMemRep` for `st'` from `hrep0` when `ClmulTabRep` holds on `mem'`, every bitstream
slice in `[0, altSeedRegionOffOf P)` agrees with `mem₀`, `st'` keeps `seeds` and `sentCount`, and
the five mutable region invariants (`sub3Matches`, `rootRep`, `innerRep`, `waitRep`, `leavesRep`)
hold on `mem'`. -/
theorem treeMemRep_of_preserved_prefix
    {U V n R p_min q_min p_max q_max w base padCard : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st st' : (canonicalSchedule h).TreeState} {mem₀ mem' : ℕ → ℕ}
    (hU : U ≤ 2 ^ w)
    (hrep0 : TreeMemRep h w base scheme st padCard mem₀)
    (hseeds : st'.seeds = st.seeds)
    (hsc : st'.sentCount = st.sentCount)
    (hclmul : ClmulTabRep (canonicalTreeLayout h w base).dfs.sc.clmulBase
      (clmulChunkBits (canonicalSchedule h).cap) w mem')
    (hpre : ∀ off width,
      off + width ≤ altSeedRegionOffOf (canonicalSchedule h) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem' =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem₀)
    (hsub3 : 3 ≤ (canonicalSchedule h).depth →
      ∀ u₃ : Fin ((canonicalSchedule h).numNodes 3),
        Sub3SubtreeMatches (canonicalSchedule h) (canonicalSchedule h).cap w
          (canonicalTreeLayout h w base).mm.streamBase (leafSubBitsOf (canonicalSchedule h))
          st' u₃
          (readBitsAt (canonicalTreeLayout h w base).mm.streamBase
            ((canonicalTreeLayout h w base).dfs.sub3BaseOff +
              u₃.val * (canonicalTreeLayout h w base).dfs.sub3TotalBits)
            (sub3TotalBits (canonicalSchedule h) (leafSubBitsOf (canonicalSchedule h))) w mem'))
    (hroot : RootStorageRep h (canonicalTreeLayout h w base).fe
      (fun u₁ => (st'.roots u₁).table) mem')
    (hinner : ∀ (ℓ : ℕ) (h2 : 2 ≤ ℓ) (hlt : ℓ < (canonicalSchedule h).depth)
      (u : Fin ((canonicalSchedule h).numNodes ℓ)),
      InnerTableRep (nodeInnerTableEnv h w (canonicalTreeLayout h w base).mm.streamBase ℓ u.val)
        ((canonicalSchedule h).quotUniv ℓ) (canonicalSchedule h).valBound
        (st'.inner ℓ h2 hlt u).table mem')
    (hwait : ∀ (ℓ : ℕ) (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ (canonicalSchedule h).depth)
      (u : Fin ((canonicalSchedule h).numNodes ℓ)),
      WaitingListRep (nodeWaitEnv (canonicalSchedule h) w
        (canonicalTreeLayout h w base).mm.streamBase ℓ u.val)
        (st'.nodeWait ℓ h2 hℓ u) mem')
    (hleaves : ∀ u : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth),
      SplitLeafRep (canonicalTreeLayout h w base).leafStageEnv
        (canonicalTreeLayout h w base).sp.memBits
        ((canonicalSchedule h).quotUniv (canonicalSchedule h).depth)
        (canonicalSchedule h).valBound scheme u.val
        (st'.leaves u).toFixedEncoded mem') :
    TreeMemRep h w base scheme st' padCard mem' := by
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w base
  obtain ⟨hsc_alt, hmm_alt, hlkp_alt, hch_alt, hel_alt, hds_alt, hsd_alt⟩ := prefix_le_altSeed P
  obtain ⟨hcl_w, hdt_w⟩ := canonical_seed_widths_le_w h hU
  have hseed (ℓ : ℕ) (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ))
      (h0 : st.seeds.seed ℓ hℓ u = extractNodeSeed P ℓ tl.mm.streamBase
        (seedBaseOffOf P ℓ + u.val * P.nodeHashSeedBits ℓ) P.cap w mem₀) :
      st'.seeds.seed ℓ hℓ u = extractNodeSeed P ℓ tl.mm.streamBase
        (seedBaseOffOf P ℓ + u.val * P.nodeHashSeedBits ℓ) P.cap w mem' := by
    have hend := (seedBaseOffOf_add_nodeHashSeedBits_le P hℓ u.isLt).1
    rw [hseeds, h0]
    exact (extractNodeSeed_congr_bits P
      (fun _ => (effChunkBits_le_clmulChunkBits _ _).trans hcl_w)
      (fun _ _ => (effChunkBits_le_clmulChunkBits _ _).trans hcl_w)
      (fun hlt hdt => ⟨(hdt_w ℓ hlt).2 hdt, (hdt_w ℓ hlt).1⟩)
      fun pos _ hhi => hpre pos 1 (Nat.le_trans hhi hend)).symm
  refine ⟨hclmul, ?_,
    hrep0.mmTabRep.congr fun _ _ _ hb => hpre _ _ (hb.trans hlkp_alt),
    hrep0.mmTransRep.congr fun _ _ _ hb => hpre _ _ (hb.trans hch_alt),
    hrep0.chooseRep.congr fun _ _ _ hb => hpre _ _ (hb.trans hel_alt),
    hrep0.descRep.congr fun _ _ hb => hpre _ _ (hb.trans hds_alt),
    fun h3 => hrep0.dfsTabRep.congr (fun _ _ hb => hpre _ _ (hb.trans
      ((Nat.add_le_add_left (ite_eq_left h3 : dfsTabBitsOf P = _).symm.le
        (dfsTabOffOf P)).trans hsd_alt))) h3,
    ?_, fun ℓ h1 hℓ u => hseed ℓ hℓ u (hrep0.nodeSeedsRep ℓ h1 hℓ u),
    hsub3, hroot, hinner, hwait, hleaves,
    (hpre 0 _ ((Nat.zero_add _).le.trans ((Nat.le_succ _).trans hsc_alt))).trans
      (hrep0.sentCount_eq.trans hsc.symm),
    ⟨hrep0.padCard_eq.1, (hpre _ 1 hsc_alt).trans hrep0.padCard_eq.2⟩⟩
  · refine Eq.trans (funext fun a => extractPerm_congr fun k => ?_) hrep0.schemeExtracted
    have hk := StrideOmega.mul_add_le_of_lt (s := schemeElemBitsOf P) k.isLt
    have ha := StrideOmega.mul_add_le_of_lt
      (s := (leafU P + leafN P) * schemeElemBitsOf P) a.isLt
    exact hpre _ _ (((Nat.add_assoc _ _ _).le.trans ((Nat.add_le_add_left hk _).trans
      ((Nat.add_assoc _ _ _).le.trans (Nat.add_le_add_left ha (schemeBitOffOf P))))).trans hmm_alt)
  · simpa only [Nat.zero_mul, Nat.add_zero] using
      hseed 0 (Nat.zero_le _) ⟨0, P.numNodes_pos 0⟩
        (by simpa only [Nat.zero_mul, Nat.add_zero] using hrep0.topSeedRep)

/-- Preserve both `RootStorageRep` and `rootForestPot` for the canonical root forest when every
bitstream slice in `[forestBitOffOf P, payloadBaseOffOf h)` agrees with `mem₀`. -/
theorem root_and_pot_congr {U V n R p_min q_min p_max q_max w base : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {rootsTbl : Fin ((canonicalSchedule h).numNodes 1) →
      StorageTable ((canonicalSchedule h).idBits 1) ((canonicalSchedule h).tableCap 1)
        ((canonicalSchedule h).quotUniv 1) (canonicalSchedule h).valBound}
    {mem₀ mem' : ℕ → ℕ}
    (hroot : RootStorageRep h (canonicalTreeLayout h w base).fe rootsTbl mem₀)
    (hread : ∀ off width,
      forestBitOffOf (canonicalSchedule h) ≤ off → off + width ≤ payloadBaseOffOf h →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem' =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem₀) :
    RootStorageRep h (canonicalTreeLayout h w base).fe rootsTbl mem' ∧
    rootForestPot (canonicalTreeLayout h w base).fe mem' =
      rootForestPot (canonicalTreeLayout h w base).fe mem₀ := by
  let fe := (canonicalTreeLayout h w base).fe
  obtain ⟨h01, h12, h23, h34, h45, h5e, _, _, _, _, _⟩ := rootOff_le fe
  have h5 : rootPoolValOff fe ≤ payloadBaseOffOf h := (Nat.le_add_right _ _).trans_eq h5e
  exact ⟨hroot.congr hread, rootForestPot_eq_of_hdr_dir
    (fun _ _ ha hb => hread _ _ ha (hb.trans (h12.trans (h23.trans (h34.trans (h45.trans h5))))))
    (fun _ _ ha hb => hread _ _ ((h01.trans (h12.trans (h23.trans h34))).trans ha) (hb.trans h5))⟩

/-- Transfer `Sub3SubtreeMatches` at a single level-3 subtree `u₃` (`3 ≤ depth`) from `hsub0` under
`U ≤ 2 ^ w` when, for the descendant indices `u_j = ⟨(u₃.val <<< cumBranchFrom P 3 j) + v_rel, _⟩`
of `u₃`, `st'` preserves each descendant seed for `3 ≤ j ≤ depth` (`hseeds`) and each descendant
inner `tableMeta` for `3 ≤ j < depth` (`hmeta`, vacuous at `depth = 3`), every non-leaf-sub-index
DFS node slice inside `u₃` agrees with `mem₀` (`hnonleaf`), and for every descendant leaf `v` of
`u₃` whose `leafSubBitOff` read in `mem₀` encodes `(st.leaves v).dom`, its read in `mem'` encodes
`(st'.leaves v).dom` (`hleaf`). -/
theorem sub3Matches_of_node_reads {U V n R p_min q_min p_max q_max w base : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {st st' : (canonicalSchedule h).TreeState} {mem₀ mem' : ℕ → ℕ}
    (hU : U ≤ 2 ^ w)
    (h3 : 3 ≤ (canonicalSchedule h).depth) (u₃ : Fin ((canonicalSchedule h).numNodes 3))
    (hsub0 : Sub3SubtreeMatches (canonicalSchedule h) (canonicalSchedule h).cap w
      (canonicalTreeLayout h w base).mm.streamBase (leafSubBitsOf (canonicalSchedule h)) st u₃
      (readBitsAt (canonicalTreeLayout h w base).mm.streamBase
        ((canonicalTreeLayout h w base).dfs.sub3BaseOff +
          u₃.val * (canonicalTreeLayout h w base).dfs.sub3TotalBits)
        (sub3TotalBits (canonicalSchedule h) (leafSubBitsOf (canonicalSchedule h))) w mem₀))
    (hseeds : ∀ (j : ℕ) (h3j : 3 ≤ j) (hjd : j ≤ (canonicalSchedule h).depth) (v_rel : ℕ)
      (hv_rel : v_rel < 2 ^ cumBranchFrom (canonicalSchedule h) 3 j),
      let u_j : Fin ((canonicalSchedule h).numNodes j) :=
        ⟨(u₃.val <<< cumBranchFrom (canonicalSchedule h) 3 j) + v_rel,
          sub3_u_val_lt (canonicalSchedule h) h3j u₃ hv_rel⟩
      st'.seeds.seed j hjd u_j = st.seeds.seed j hjd u_j)
    (hmeta : ∀ (j : ℕ) (h3j : 3 ≤ j) (hlt : j < (canonicalSchedule h).depth) (v_rel : ℕ)
      (hv_rel : v_rel < 2 ^ cumBranchFrom (canonicalSchedule h) 3 j),
      let u_j : Fin ((canonicalSchedule h).numNodes j) :=
        ⟨(u₃.val <<< cumBranchFrom (canonicalSchedule h) 3 j) + v_rel,
          sub3_u_val_lt (canonicalSchedule h) h3j u₃ hv_rel⟩
      (st'.inner j (Nat.le_of_succ_le h3j) hlt u_j).table.tableMeta =
        (st.inner j (Nat.le_of_succ_le h3j) hlt u_j).table.tableMeta)
    (hnonleaf : ∀ (j v_rel : ℕ),
      3 ≤ j → j ≤ (canonicalSchedule h).depth →
      v_rel < 2 ^ cumBranchFrom (canonicalSchedule h) 3 j →
      ∀ off wd, sub3NodeOff (canonicalSchedule h) u₃.val j v_rel ≤ off →
        off + wd ≤ sub3NodeOff (canonicalSchedule h) u₃.val j v_rel +
          sub3NodeBits (canonicalSchedule h) (leafSubBitsOf (canonicalSchedule h)) j →
        off + wd ≤ leafSub2BaseOffOf (canonicalSchedule h) →
        (j = (canonicalSchedule h).depth →
          off + wd ≤ sub3NodeOff (canonicalSchedule h) u₃.val j v_rel +
            (canonicalSchedule h).nodeHashSeedBits j) →
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w mem' =
          readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w mem₀)
    (hleaf : ∀ (v_rel : ℕ)
      (hv_rel : v_rel < 2 ^ cumBranchFrom (canonicalSchedule h) 3 (canonicalSchedule h).depth),
      let v : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth) :=
        ⟨(u₃.val <<< cumBranchFrom (canonicalSchedule h) 3 (canonicalSchedule h).depth) + v_rel,
          sub3_u_val_lt (canonicalSchedule h) h3 u₃ hv_rel⟩
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase
          (leafSubBitOff (canonicalTreeLayout h w base).leafStageEnv v.val)
          (leafSubBitsOf (canonicalSchedule h)) w mem₀ =
        (Cslib.BitString.subsetEquiv (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
          ((canonicalSchedule h).nLow (canonicalSchedule h).depth)
          ⟨(st.leaves v).dom, (st.leaves v).card_dom⟩).val →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase
          (leafSubBitOff (canonicalTreeLayout h w base).leafStageEnv v.val)
          (leafSubBitsOf (canonicalSchedule h)) w mem' =
        (Cslib.BitString.subsetEquiv (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
          ((canonicalSchedule h).nLow (canonicalSchedule h).depth)
          ⟨(st'.leaves v).dom, (st'.leaves v).card_dom⟩).val) :
    Sub3SubtreeMatches (canonicalSchedule h) (canonicalSchedule h).cap w
      (canonicalTreeLayout h w base).mm.streamBase (leafSubBitsOf (canonicalSchedule h)) st' u₃
      (readBitsAt (canonicalTreeLayout h w base).mm.streamBase
        ((canonicalTreeLayout h w base).dfs.sub3BaseOff +
          u₃.val * (canonicalTreeLayout h w base).dfs.sub3TotalBits)
        (sub3TotalBits (canonicalSchedule h) (leafSubBitsOf (canonicalSchedule h))) w mem') := by
  let P := canonicalSchedule h
  let bOff := sub3BaseOffOf P + u₃.val * sub3TotalBits P (leafSubBitsOf P)
  have hn2 := h.two_le_n
  have h2n := h.two_mul_n_le_univ
  have hL : Nat.log 2 n ≤ w := (Nat.log_lt_of_lt_pow (by omega) (by omega)).le
  have hlen : sub3TotalBits P (leafSubBitsOf P) ≤ w :=
    ((Nat.le_add_right _ _).trans (canonical_sub3TotalBits_add_idBits3_le h h3)).trans
      ((Nat.div_le_self _ _).trans hL)
  have hu3_end := sub3_slice_end_le P h3 u₃
  refine sub3SubtreeMatches_of_slice (P := P) (leafSubBits := leafSubBitsOf P) (baseOff := bOff)
    hlen fun j h3j hjd v_rel hv_rel => ?_
  intro u_j nOff
  obtain ⟨hs0, hm0⟩ := hsub0.2 bOff mem₀ rfl j h3j hjd v_rel hv_rel
  have hj_rel := sub3RelOff_add_node_le_total P (leafSubBitsOf P) h3j hjd hv_rel
  have hno_end : nOff + sub3NodeBits P (leafSubBitsOf P) j ≤ leafSub2BaseOffOf P := by
    dsimp only [nOff, bOff]
    omega
  have hns_le : P.nodeHashSeedBits j ≤ sub3NodeBits P (leafSubBitsOf P) j := Nat.le_add_right _ _
  have hns_hi := Nat.add_le_add_left hns_le nOff
  refine ⟨?_, ?_⟩
  · exact Eq.trans (hseeds j h3j hjd v_rel hv_rel) (hs0.trans (by
      simpa only [Nat.add_zero] using
        (extractNodeSeed_congr_of_slice (relOff := 0)
          (hns_le.trans ((Nat.le_add_left _ _).trans (hj_rel.trans hlen))) (Nat.zero_add _).le
          (hnonleaf j v_rel h3j hjd hv_rel nOff _ le_rfl hns_hi
            (hns_hi.trans hno_end) fun _ => le_rfl)).symm))
  · by_cases hj_lt : j < P.depth
    · rw [dite_eq_left hj_lt]
      rw [dite_eq_left (show j < (canonicalSchedule h).depth from hj_lt)] at hm0
      have hme : nOff + P.nodeHashSeedBits j + P.tableCap j * (P.idBits j + 4) =
          nOff + sub3NodeBits P (leafSubBitsOf P) j :=
        (Nat.add_assoc _ _ _).trans
          (congrArg (nOff + ·) (congrArg (P.nodeHashSeedBits j + ·) (ite_eq_left hj_lt)).symm)
      have hme_eq : (st'.inner j (Nat.le_of_succ_le h3j) hj_lt u_j).table.tableMeta =
          (st.inner j (Nat.le_of_succ_le h3j) hj_lt u_j).table.tableMeta :=
        hmeta j h3j hj_lt v_rel hv_rel
      rw [hme_eq]
      exact hm0.congr le_rfl rfl rfl (hnonleaf j v_rel h3j hjd hv_rel _ _
        (Nat.le_add_right _ _) hme.le (hme.le.trans hno_end)
        fun he => absurd he (Nat.ne_of_lt hj_lt))
    · rw [dite_eq_right hj_lt]
      rw [dite_eq_right (show ¬ j < (canonicalSchedule h).depth from hj_lt)] at hm0
      have hjeq : j = P.depth := Nat.le_antisymm hjd (Nat.le_of_not_lt hj_lt)
      subst hjeq
      obtain ⟨hdeq, _, _⟩ := leafSub_eq_ge3 (w := w) (base := base) h h3 u_j
      have huj : v_rel + 2 ^ cumBranchFrom P 3 P.depth * u₃.val = u_j.val := by
        dsimp only [u_j]
        rw [Nat.shiftLeft_eq, Nat.add_comm, Nat.mul_comm]
      obtain ⟨hq, hr⟩ := (Nat.div_mod_unique (Nat.two_pow_pos _)).mpr ⟨huj, hv_rel⟩
      have hoff : nOff + P.nodeHashSeedBits P.depth =
          leafSubBitOff (canonicalTreeLayout h w base).leafStageEnv u_j.val := by
        dsimp only [nOff, bOff, P] at hq hr ⊢
        rw [hdeq, hq, hr, sub3NodeOff]
      dsimp only
      rw [hoff]
      exact hleaf v_rel hv_rel (Eq.trans (congrArg (fun o =>
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase o
          (leafSubBitsOf P) w mem₀) hoff.symm) hm0)

/-- Transfer `Sub3SubtreeMatches` for every level-3 subtree `u₃` (`3 ≤ depth`) from `hrep0` under
`U ≤ 2 ^ w` when `st'` globally preserves `seeds`, inner `tableMeta` at all levels `3 ≤ j < depth`,
and all leaf domains, and `[sub3BaseOffOf P, leafSpillHdrBaseOffOf P)` agrees with `mem₀`. -/
theorem sub3Matches_congr_all {U V n R p_min q_min p_max q_max w base padCard : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st st' : (canonicalSchedule h).TreeState} {mem₀ mem' : ℕ → ℕ}
    (hU : U ≤ 2 ^ w) (hrep0 : TreeMemRep h w base scheme st padCard mem₀)
    (hseeds : st'.seeds = st.seeds)
    (hmeta : ∀ (j : ℕ) (h3j : 3 ≤ j) (hlt : j < (canonicalSchedule h).depth)
      (v : Fin ((canonicalSchedule h).numNodes j)),
      (st'.inner j (Nat.le_of_succ_le h3j) hlt v).table.tableMeta =
        (st.inner j (Nat.le_of_succ_le h3j) hlt v).table.tableMeta)
    (hdom : ∀ v : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth),
      (st'.leaves v).dom = (st.leaves v).dom)
    (hread : ∀ off width,
      sub3BaseOffOf (canonicalSchedule h) ≤ off →
      off + width ≤ leafSpillHdrBaseOffOf (canonicalSchedule h) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem' =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem₀)
    (h3 : 3 ≤ (canonicalSchedule h).depth) (u₃ : Fin ((canonicalSchedule h).numNodes 3)) :
    Sub3SubtreeMatches (canonicalSchedule h) (canonicalSchedule h).cap w
      (canonicalTreeLayout h w base).mm.streamBase (leafSubBitsOf (canonicalSchedule h)) st' u₃
      (readBitsAt (canonicalTreeLayout h w base).mm.streamBase
        ((canonicalTreeLayout h w base).dfs.sub3BaseOff +
          u₃.val * (canonicalTreeLayout h w base).dfs.sub3TotalBits)
        (sub3TotalBits (canonicalSchedule h) (leafSubBitsOf (canonicalSchedule h))) w mem') :=
  sub3Matches_of_node_reads hU h3 u₃ (hrep0.sub3Matches h3 u₃)
    (fun _ _ _ _ _ => hseeds ▸ rfl)
    (fun j h3j hlt _ _ => by
      intro u_j
      exact hmeta j h3j hlt u_j)
    (fun _ _ _ _ _ o wd hlo _ hend _ => hread o wd
      (((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans
        (Nat.le_add_right _ _))).trans hlo) (hend.trans (canonical_region_order h).l2_lsh))
    (fun _ _ => by
      intro v hm0
      obtain ⟨hlo, hhi, _⟩ := leaf_hdr_bounds (w := w) (base := base) h v
      exact (hread _ _ hlo hhi).trans (hm0.trans
        (congrArg (fun S => (Cslib.BitString.subsetEquiv _ _ S).val) (Subtype.ext (hdom v).symm))))

/-- Transfer `InnerTableRep` for every inner node from `hrep0` when `st'` preserves all inner
tables and both `[metaRegionOffOf P, sub3BaseOffOf P)` and
`[payloadBaseOffOf h, leafSlotsBaseOffOf h)` agree with `mem₀`. -/
theorem innerRep_congr_all {U V n R p_min q_min p_max q_max w base padCard : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st st' : (canonicalSchedule h).TreeState} {mem₀ mem' : ℕ → ℕ}
    (hrep0 : TreeMemRep h w base scheme st padCard mem₀)
    (htbl : ∀ (j : ℕ) (h2 : 2 ≤ j) (hlt : j < (canonicalSchedule h).depth)
      (v : Fin ((canonicalSchedule h).numNodes j)),
      (st'.inner j h2 hlt v).table = (st.inner j h2 hlt v).table)
    (hmeta_r : ∀ off width,
      metaRegionOffOf (canonicalSchedule h) ≤ off →
      off + width ≤ sub3BaseOffOf (canonicalSchedule h) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem' =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem₀)
    (hpay_r : ∀ off width,
      payloadBaseOffOf h ≤ off → off + width ≤ leafSlotsBaseOffOf h →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem' =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem₀)
    (j : ℕ) (h2 : 2 ≤ j) (hlt : j < (canonicalSchedule h).depth)
    (v : Fin ((canonicalSchedule h).numNodes j)) :
    InnerTableRep (nodeInnerTableEnv h w (canonicalTreeLayout h w base).mm.streamBase j v.val)
      ((canonicalSchedule h).quotUniv j) (canonicalSchedule h).valBound
      (st'.inner j h2 hlt v).table mem' := by
  obtain ⟨hm_lo, hm_hi⟩ :=
    innerMeta_bounds h w (canonicalTreeLayout h w base).mm.streamBase h2 hlt v
  obtain ⟨hp_lo, hp_hi⟩ :=
    innerPayload_bounds_canonical h w (canonicalTreeLayout h w base).mm.streamBase j h2 hlt v
  rw [htbl j h2 hlt v]
  exact (hrep0.innerRep j h2 hlt v).congr (hmeta_r _ _ hm_lo hm_hi)
    fun _ _ ha hb => hpay_r _ _ (hp_lo.trans ha) (hb.trans hp_hi)

/-- Transfer `WaitingListRep` for every node at level `2 ≤ j ≤ depth` from `hrep0` when `st'`
preserves all `nodeWait`s and `[waitRegionOffOf P, metaRegionOffOf P)` agrees with `mem₀`. -/
theorem waitRep_congr_all {U V n R p_min q_min p_max q_max w base padCard : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st st' : (canonicalSchedule h).TreeState} {mem₀ mem' : ℕ → ℕ}
    (hrep0 : TreeMemRep h w base scheme st padCard mem₀)
    (hwait_eq : ∀ (j : ℕ) (h2 : 2 ≤ j) (hj : j ≤ (canonicalSchedule h).depth)
      (v : Fin ((canonicalSchedule h).numNodes j)),
      st'.nodeWait j h2 hj v = st.nodeWait j h2 hj v)
    (hread : ∀ off width,
      waitRegionOffOf (canonicalSchedule h) ≤ off →
      off + width ≤ metaRegionOffOf (canonicalSchedule h) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem' =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem₀)
    (j : ℕ) (h2 : 2 ≤ j) (hj : j ≤ (canonicalSchedule h).depth)
    (v : Fin ((canonicalSchedule h).numNodes j)) :
    WaitingListRep (nodeWaitEnv (canonicalSchedule h) w
      (canonicalTreeLayout h w base).mm.streamBase j v.val)
      (st'.nodeWait j h2 hj v) mem' := by
  obtain ⟨hw_lo, hw_hi⟩ := waitSlice_bounds_canonical (canonicalSchedule h) w
    (canonicalTreeLayout h w base).mm.streamBase j h2 hj v
  rw [hwait_eq j h2 hj v]
  exact (hrep0.waitRep j h2 hj v).congr fun _ _ ha hb =>
    hread _ _ (hw_lo.trans ha) (hb.trans hw_hi)

/-- `SplitLeafRep` depends only on leaf `v`'s sub-index read, spillover-header read, and bitstream
reads inside `[leafSlotsBitOff ls memBits v, leafSlotsBitOff ls memBits v + nLeaf * memBits)`. -/
theorem splitLeaf_congr {ls : LeafStageEnv} {memBits Q V v : ℕ}
    {scheme : DynamicMatching.Scheme ls.mm.uLeaf ls.mm.nLeaf}
    {enc : Minimap.FixedEncoded ls.mm.uLeaf ls.mm.nLeaf (Q * V)} {mem₀ mem' : ℕ → ℕ}
    (hl : SplitLeafRep ls memBits Q V scheme v enc mem₀)
    (hsub : readBitsAt ls.mm.streamBase (leafSubBitOff ls v) ls.subBits ls.mm.w mem' =
      readBitsAt ls.mm.streamBase (leafSubBitOff ls v) ls.subBits ls.mm.w mem₀)
    (hsp : readBitsAt ls.mm.streamBase (leafSpillHdrBitOff ls v) ls.leafSpillHdrBits ls.mm.w mem' =
      readBitsAt ls.mm.streamBase (leafSpillHdrBitOff ls v) ls.leafSpillHdrBits ls.mm.w mem₀)
    (hsl : ∀ off width,
      leafSlotsBitOff ls memBits v ≤ off →
      off + width ≤ leafSlotsBitOff ls memBits v + ls.mm.nLeaf * memBits →
      readBitsAt ls.mm.streamBase off width ls.mm.w mem' =
        readBitsAt ls.mm.streamBase off width ls.mm.w mem₀) :
    SplitLeafRep ls memBits Q V scheme v enc mem' := by
  refine ⟨hl.wf, hsub.trans hl.sub_eq, hsp.trans hl.spill_eq, fun b => Eq.trans ?_ (hl.slots_eq b)⟩
  have hb := StrideOmega.mul_add_le_of_lt (s := memBits) b.isLt
  set sOff := leafSlotsBitOff ls memBits v + b.val * memBits
  have hhi : sOff + memBits ≤ leafSlotsBitOff ls memBits v + ls.mm.nLeaf * memBits :=
    (Nat.add_assoc _ _ _).le.trans (Nat.add_le_add_left hb _)
  dsimp only [readLeafSlotVal]
  rw [readLeafSlot_congr (slotOff := sOff) (mSp := memBits) fun o k ⟨ha, hk⟩ =>
    hsl o k ((Nat.le_add_right _ _).trans ha) (hk.trans hhi)]

/-- Transfer `SplitLeafRep` for every canonical leaf from `hrep0` when `st'` preserves all leaf
`toFixedEncoded`s and both `[sub3BaseOffOf P, workTmpHdrOffOf P)` and
`[leafSlotsBaseOffOf h, layoutTotalBits h)` agree with `mem₀`. -/
theorem leavesRep_congr_all {U V n R p_min q_min p_max q_max w base padCard : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st st' : (canonicalSchedule h).TreeState} {mem₀ mem' : ℕ → ℕ}
    (hrep0 : TreeMemRep h w base scheme st padCard mem₀)
    (henc : ∀ v : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth),
      (st'.leaves v).toFixedEncoded = (st.leaves v).toFixedEncoded)
    (hhdr_r : ∀ off width,
      sub3BaseOffOf (canonicalSchedule h) ≤ off →
      off + width ≤ workTmpHdrOffOf (canonicalSchedule h) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem' =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem₀)
    (hsl_r : ∀ off width,
      leafSlotsBaseOffOf h ≤ off → off + width ≤ layoutTotalBits h →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem' =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w mem₀)
    (v : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth)) :
    SplitLeafRep (canonicalTreeLayout h w base).leafStageEnv
      (canonicalTreeLayout h w base).sp.memBits
      ((canonicalSchedule h).quotUniv (canonicalSchedule h).depth)
      (canonicalSchedule h).valBound scheme v.val (st'.leaves v).toFixedEncoded mem' := by
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w base
  have r := canonical_region_order h
  obtain ⟨hs_lo, hs_hi, hsp_hi⟩ := leaf_hdr_bounds (w := w) (base := base) h v
  have hsl_hi : leafSlotsBitOff tl.leafStageEnv tl.sp.memBits v.val +
      tl.leafStageEnv.mm.nLeaf * tl.sp.memBits ≤ layoutTotalBits h := by
    have hm := StrideOmega.mul_add_le_of_lt
      (s := leafN P * Spillover.memBits (leafX P) (leafN P)) v.isLt
    dsimp only [leafSlotsBitOff, TreeLayout.leafStageEnv, layoutTotalBits, tl,
      canonicalTreeLayout, canonicalMinimapEnv, P] at hm ⊢
    omega
  rw [henc v]
  exact splitLeaf_congr (hrep0.leavesRep v)
    (hhdr_r _ _ hs_lo (hs_hi.trans r.lsh_lt_wth.le))
    (hhdr_r _ _ ((r.s3_l2.trans r.l2_lsh).trans (Nat.le_add_right _ _)) hsp_hi)
    fun _ _ ha hb => hsl_r _ _ ((Nat.le_add_right _ _).trans ha) (hb.trans hsl_hi)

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
  have r := canonical_region_order h
  have hs3_w := r.s3_l2.trans (r.l2_lsh.trans r.lsh_lt_wth.le)
  have hm_w := r.m_s3.trans hs3_w
  have hp_tb := r.pay_sl.trans r.sl_lt_tb.le
  exact treeMemRep_of_preserved_prefix hU hrep rfl rfl hclmul
    (fun o wd hb => hrba_pre o wd (hb.trans (r.alt_w.trans (r.w_m.trans hm_w))))
    (sub3Matches_congr_all hU hrep rfl (fun _ _ _ _ => rfl) (fun _ => rfl)
      fun o wd _ hb => hrba_pre o wd (hb.trans r.lsh_lt_wth.le))
    (root_and_pot_congr hrep.rootRep fun o wd ha hb => hrba_pay o wd ha (hb.trans hp_tb)).1
    (innerRep_congr_all hrep (fun _ _ _ _ => rfl) (fun o wd _ hb => hrba_pre o wd (hb.trans hs3_w))
      fun o wd ha hb => hrba_pay o wd (r.fbo_pay.trans ha) (hb.trans r.sl_lt_tb.le))
    (waitRep_congr_all hrep (fun _ _ _ _ => rfl) fun o wd _ hb => hrba_pre o wd (hb.trans hm_w))
    (leavesRep_congr_all hrep (fun _ => rfl) (fun o wd _ hb => hrba_pre o wd hb)
      fun o wd ha hb => hrba_pay o wd ((r.fbo_pay.trans r.pay_sl).trans ha) hb)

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
  have r := canonical_region_order h
  have hp_tb := r.pay_sl.trans r.sl_lt_tb.le
  have hwth_le : workTmpHdrOffOf (canonicalSchedule h) ≤ layoutTotalBits h :=
    (Nat.le_add_right _ _).trans (r.wth_fbo.le.trans (r.fbo_pay.trans hp_tb))
  have hrba_all : ∀ off width, off + width ≤ layoutTotalBits h →
      readBitsAt tl.mm.streamBase off width w mem' =
        readBitsAt tl.mm.streamBase off width w mem := fun _ _ hle =>
    readBitsAt_congr_of_add_le hw_pos hle hst
  exact ⟨congrTreeMemRep_nonwork hU hrep hcl
      (fun off width hhi => hrba_all off width (hhi.trans hwth_le))
      (fun _ _ _ => hrba_all _ _),
    (root_and_pot_congr hrep.rootRep fun o wd _ hb => hrba_all o wd (hb.trans hp_tb)).2⟩

/-! ## Section 3: Non-Vacuity Check -/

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
  have hws_lt : workTmpHdrOffOf P < forestBitOffOf P :=
    (Nat.le_add_right _ _).trans_lt (canonical_region_order hreg).wth_fbo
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
