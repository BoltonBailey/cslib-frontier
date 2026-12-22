/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Bounds
import CslibFrontier.Foundations.Data.Nat.Clog
import CslibFrontier.Foundations.Data.Nat.Power
import Mathlib.Tactic.Ring

/-!
# Canonical Readiness Certificates for `TreeSchedule` and `TreeLayout`

Original formalization infrastructure bridging the `TreeSchedule`/`ValidRegime` parameter bounds
and unified bitstream layout
(`CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout`) to the canonical
preconditions and readiness certificates needed by downstream Word-RAM dictionary operations toward
`#5349` ([LiLiangYuZhou2024, Sections 5.3 and 5.6]):

1. **Schedule monotonicity & universe gaps**: `idBits_anti_of_le` and
   `two_mul_two_pow_idBits_lt_univ` (`2 * 2 ^ idBits ℓ < U` across `1 ≤ ℓ ≤ depth`).
2. **Canonical environment & table readiness**: `canonical_seedEvalReady` (`SeedEvalReady`, from
   `U ≤ 2 ^ w`, `V ≤ 2 ^ w`, `base + totalSpaceWords h w ≤ s.frontier`, and `ClmulTabRep`),
   `canonical_rootForestEnvValid` (`RootForestEnvValid`, from `U ≤ 2 ^ w`, `V ≤ 2 ^ w`, and
   `base + totalSpaceWords h w ≤ s.frontier`), `canonical_levelDescFieldsLt` (`LevelDesc.FieldsLt`
   for every level `0 ≤ ℓ ≤ depth` unconditionally across `ValidRegime`), and
   `canonical_dfsProbePre` (`DfsProbePre`, from `U ≤ 2 ^ w`,
   `base + totalSpaceWords h w ≤ s.frontier`, `TreeMemRep`, and `3 ≤ depth`).

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.idBits_anti_of_le`,
  `two_mul_two_pow_idBits_lt_univ`, `two_mul_routerRightUniv_zero_lt_univ`,
  `two_mul_quotUniv_lt_univ`: schedule monotonicity and per-level universe/right-factor bounds.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.canonical_seedEvalReady`,
  `canonical_seedEvalReady_forest`, `canonical_rootForestEnvValid`, `canonical_levelDescFieldsLt`,
  `canonical_dfsProbePre`: canonical Word-RAM readiness certificates over `canonicalSchedule h`
  and `canonicalTreeLayout`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops

open Cslib.WordRAM
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsProbe
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage
open Cslib.Probability
open Finset

/-! ## Section 1: Schedule Monotonicity and Canonical Bound Helpers -/

/-- `idBits` is non-increasing along root-to-leaf edges `1 ≤ ℓ ≤ m ≤ depth`. -/
theorem idBits_anti_of_le (P : TreeSchedule) {ℓ m : ℕ}
    (h1 : 1 ≤ ℓ) (hℓm : ℓ ≤ m) (hm : m ≤ P.depth) :
    P.idBits m ≤ P.idBits ℓ := by
  have := telescoping_coord_bits P h1 hℓm hm
  omega

private theorem canonical_sixteen_mul_param_log_lt_univ {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    16 * ((p_max + 2) * Nat.log 2 n) < U := by
  set L := Nat.log 2 n
  have hL4 := h.four_le_log
  have h2nL : 2 ≤ n * L ^ 9 := Nat.mul_le_mul h.two_le_n (Nat.pow_pos (by omega))
  have hp_pos : 0 < 16 * ((p_max + 2) * L) :=
    Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
  calc 16 * ((p_max + 2) * L) = 16 * ((p_max + 2) * L) * 1 := by ring
    _ < 16 * ((p_max + 2) * L) * (n * L ^ 9) := Nat.mul_lt_mul_of_pos_left h2nL hp_pos
    _ = 16 * (p_max + 2) * n * L ^ 10 := by
        rw [pow_succ' L 9]
        ring
    _ ≤ U := validRegime_poly_mul_n_le_univ h

private theorem canonical_two_mul_clmulChunkBits_lt_w {U V n R p_min q_min p_max q_max w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w) :
    2 * clmulChunkBits (canonicalSchedule h).cap < w := by
  have hn2 := h.two_le_n
  have h2nU := h.two_mul_n_le_univ
  have hn_lt : n < 2 ^ w := by omega
  have hL_lt : Nat.log 2 n < w := (Nat.log_lt_iff_lt_pow Nat.one_lt_two (by omega)).mpr hn_lt
  have hL4 := h.four_le_log
  have hcb := clmulChunkBits_le n
  rw [max_eq_left hn2, max_eq_right (by omega : 1 ≤ Nat.log 2 n / 3)] at hcb
  rw [canonicalSchedule_cap h]
  omega

private theorem canonical_numNodes_le_n {U V n R p_min q_min p_max q_max ℓ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hℓ : ℓ ≤ (canonicalSchedule h).depth) :
    (canonicalSchedule h).numNodes ℓ ≤ n :=
  ((canonicalSchedule h).numNodes_le_cap hℓ).trans_eq (canonicalSchedule_cap h)

private theorem canonical_branchBits_le_log {U V n R p_min q_min p_max q_max ℓ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hℓ : ℓ < (canonicalSchedule h).depth) :
    (canonicalSchedule h).branchBits ℓ ≤ Nat.log 2 n := by
  have h2pow : 2 ^ (canonicalSchedule h).branchBits ℓ ≤ n := by
    have hB : 2 ^ (canonicalSchedule h).branchBits ℓ ≤ (canonicalSchedule h).numNodes (ℓ + 1) := by
      rw [(canonicalSchedule h).numNodes_succ ℓ]
      exact Nat.le_mul_of_pos_left _ ((canonicalSchedule h).numNodes_pos ℓ)
    exact hB.trans (canonical_numNodes_le_n h hℓ)
  have hn2 := h.two_le_n
  exact (Nat.le_log_iff_pow_le Nat.one_lt_two (by omega)).mpr h2pow

private theorem idCompRightUniv_le_paddedUniv (P : TreeSchedule) {ℓ : ℕ}
    (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth) :
    P.idCompRightUniv ℓ ≤ P.paddedUniv := by
  dsimp only [TreeSchedule.idCompRightUniv]
  by_cases hle1 : ℓ ≤ 1
  · obtain rfl : ℓ = 1 := by omega
    rw [ite_eq_left le_rfl]
    have heq := P.numNodes_mul_idUniv_mul_quotUniv le_rfl hℓ
    dsimp only [TreeSchedule.quotUniv] at heq
    have hpos : 1 ≤ P.numNodes 1 * 2 ^ P.idBits 1 :=
      Nat.mul_pos (P.numNodes_pos 1) (Nat.two_pow_pos _)
    exact heq ▸ Nat.le_mul_of_pos_left _ hpos
  · rw [ite_eq_right hle1]
    have h2pow : 2 ^ P.remBits (ℓ - 1) ≤ P.quotUniv ℓ := by
      have hq := P.quotUniv_succ_of_pos (by omega : 1 ≤ ℓ - 1)
      rw [show ℓ - 1 + 1 = ℓ by omega] at hq
      rw [hq]
      exact Nat.le_mul_of_pos_left _ (P.quotUniv_pos _)
    have heq := P.numNodes_mul_idUniv_mul_quotUniv h1 hℓ
    have hpos : 1 ≤ P.numNodes ℓ * 2 ^ P.idBits ℓ :=
      Nat.mul_pos (P.numNodes_pos ℓ) (Nat.two_pow_pos _)
    exact h2pow.trans (heq ▸ Nat.le_mul_of_pos_left _ hpos)

private theorem canonical_four_mul_idUniv1_le_univ {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    4 * 2 ^ (canonicalSchedule h).idBits 1 ≤ U ∧
    8 ≤ (canonicalSchedule h).branchFactor 0 := by
  have hS17 := canonical_cumBranchBits_add_seventeen_le h
    (Nat.lt_of_lt_of_le (by decide : 0 < 2) (two_le_treeDepth U (redundancyRatio n R)))
  have hB8 : 8 ≤ (canonicalSchedule h).branchFactor 0 := by
    rw [canonicalSchedule_branchFactor_eq h 0]
    dsimp only [branchFactor, branchBits, cumBranchBits] at hS17 ⊢
    exact (by decide : 8 = 2 ^ 3) ▸ Nat.pow_le_pow_right Nat.two_pos (by omega)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hmeta, -, -⟩ :=
    canonical_rootBTree_bounds h (Nat.lt_pow_succ_log_self Nat.one_lt_two U).le
  dsimp only [rootBTreeEnv, rootBTreeNodeMetaBits] at hmeta
  have hn2 := h.two_le_n
  have h2nU := h.two_mul_n_le_univ
  have h2_le_U : 2 ^ Nat.log 2 U ≤ U := Nat.pow_log_le_self 2 (by omega)
  have hpow :
      4 * 2 ^ (canonicalSchedule h).idBits 1 ≤ 2 ^ ((canonicalSchedule h).idBits 1 + 7) := by
    rw [Nat.pow_add, Nat.mul_comm 4]
    exact Nat.mul_le_mul_left _ (by decide : 4 ≤ 2 ^ 7)
  exact ⟨hpow.trans ((Nat.pow_le_pow_right Nat.two_pos (by omega)).trans h2_le_U), hB8⟩

/-- Canonical top-level router right-universe gap bound `2 * routerRightUniv 0 < U` across
`ValidRegime`. -/
theorem two_mul_routerRightUniv_zero_lt_univ {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    2 * (canonicalSchedule h).routerRightUniv 0 < U := by
  obtain ⟨h4I_le_U, hB8⟩ := canonical_four_mul_idUniv1_le_univ h
  have hn2 := h.two_le_n
  have h2nU := h.two_mul_n_le_univ
  have h0U : 0 < U := by omega
  have hBR_eq : (canonicalSchedule h).branchFactor 0 * (canonicalSchedule h).routerRightUniv 0 =
      (canonicalSchedule h).paddedUniv := by
    dsimp only [TreeSchedule.branchFactor]
    exact (canonicalSchedule h).two_pow_branchBits_mul_routerRightUniv_zero
  have hpad_le : (canonicalSchedule h).paddedUniv ≤
      U + n + (canonicalSchedule h).branchFactor 0 * 2 ^ (canonicalSchedule h).idBits 1 := by
    dsimp only [TreeSchedule.paddedUniv]
    rw [canonicalSchedule_branchFactor_eq, canonicalSchedule_idBits_eq, canonicalSchedule_quotOne]
    dsimp only [quotUnivOne]
    set st := branchFactor n U (redundancyRatio n R) (treeDepth U (redundancyRatio n R)) 0 *
      2 ^ idBits n U (redundancyRatio n R) (treeDepth U (redundancyRatio n R)) 1
    have hmul : ((U + n + st - 1) / st) * st ≤ U + n + st - 1 := Nat.div_mul_le_self _ st
    rw [Nat.mul_comm] at hmul
    omega
  have hBR_le := hBR_eq.trans_le hpad_le
  generalize (canonicalSchedule h).branchFactor 0 = B at hB8 hBR_le
  generalize (canonicalSchedule h).routerRightUniv 0 = R0 at hBR_le ⊢
  generalize 2 ^ (canonicalSchedule h).idBits 1 = I at h4I_le_U hBR_le
  have h4 : 4 * (B * R0) < 2 * B * U :=
    calc 4 * (B * R0) ≤ 4 * (U + n + B * I) := Nat.mul_le_mul_left 4 hBR_le
      _ = 4 * U + 4 * n + B * (4 * I) := by ring
      _ ≤ 6 * U + B * U := Nat.add_le_add (by omega) (Nat.mul_le_mul_left B h4I_le_U)
      _ < 8 * U + B * U := Nat.add_lt_add_right (by omega) _
      _ ≤ B * U + B * U := Nat.add_le_add_right (Nat.mul_le_mul_right U hB8) _
      _ = 2 * B * U := by ring
  have h2 : 2 * B * (2 * R0) < 2 * B * U :=
    calc 2 * B * (2 * R0) = 4 * (B * R0) := by ring
      _ < 2 * B * U := h4
  exact Nat.lt_of_mul_lt_mul_left h2

/-- At every level `1 ≤ ℓ ≤ depth`, `2 * 2 ^ idBits ℓ < U` unconditionally across `ValidRegime`. -/
theorem two_mul_two_pow_idBits_lt_univ {U V n R p_min q_min p_max q_max ℓ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ (canonicalSchedule h).depth) :
    2 * 2 ^ (canonicalSchedule h).idBits ℓ < U := by
  have h4 := (canonical_four_mul_idUniv1_le_univ h).1
  have hpos := Nat.two_pow_pos ((canonicalSchedule h).idBits 1)
  have hanti : 2 ^ (canonicalSchedule h).idBits ℓ ≤ 2 ^ (canonicalSchedule h).idBits 1 :=
    Nat.pow_le_pow_right Nat.two_pos (idBits_anti_of_le (canonicalSchedule h) le_rfl h1 hℓ)
  exact (Nat.mul_le_mul_left 2 hanti).trans_lt
    (by omega : 2 * 2 ^ (canonicalSchedule h).idBits 1 < U)

/-- At every level `1 ≤ ℓ ≤ depth`, `2 * quotUniv ℓ < U` unconditionally across `ValidRegime`. -/
theorem two_mul_quotUniv_lt_univ {U V n R p_min q_min p_max q_max ℓ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ (canonicalSchedule h).depth) :
    2 * (canonicalSchedule h).quotUniv ℓ < U := by
  let P := canonicalSchedule h
  have hq_le : P.quotUniv ℓ ≤ P.routerRightUniv 0 := by
    have hcons := P.numNodes_mul_idUniv_mul_quotUniv h1 hℓ
    have hB0_le : 2 ^ P.branchBits 0 ≤ P.numNodes ℓ := by
      have hn1 : P.numNodes 1 = 2 ^ P.branchBits 0 := by
        rw [P.numNodes_succ 0, P.numNodes_zero, one_mul, TreeSchedule.branchFactor]
      exact hn1 ▸ Nat.pow_le_pow_right Nat.two_pos (P.cumBranchBits_mono h1)
    have hmul_le : 2 ^ P.branchBits 0 * P.quotUniv ℓ ≤
        2 ^ P.branchBits 0 * P.routerRightUniv 0 := by
      calc 2 ^ P.branchBits 0 * P.quotUniv ℓ
          ≤ (P.numNodes ℓ * 2 ^ P.idBits ℓ) * P.quotUniv ℓ :=
            Nat.mul_le_mul_right _ (hB0_le.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)))
        _ = P.paddedUniv := hcons
        _ = 2 ^ P.branchBits 0 * P.routerRightUniv 0 :=
            P.two_pow_branchBits_mul_routerRightUniv_zero.symm
    exact Nat.le_of_mul_le_mul_left hmul_le (Nat.two_pow_pos _)
  exact (Nat.mul_le_mul_left 2 hq_le).trans_lt (two_mul_routerRightUniv_zero_lt_univ h)

private theorem canonical_nHigh_le_n {U V n R p_min q_min p_max q_max ℓ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hℓ : ℓ ≤ (canonicalSchedule h).depth) :
    (canonicalSchedule h).nHigh ℓ ≤ n := by
  by_cases h0 : ℓ = 0
  · subst h0
    dsimp only [TreeSchedule.nHigh]
    rw [ite_eq_left rfl, canonicalSchedule_cap h]
  · have h1 : 1 ≤ ℓ := by omega
    have hhd := canonicalSchedule_two_mul_delta_le_nFloor h hℓ
    have hb0 := (canonicalSchedule h).branchBits_pos 0
      (Nat.lt_of_lt_of_le (by decide : 0 < 2) (canonicalSchedule h).two_le_depth)
    have h1_eq : (canonicalSchedule h).cumBranchBits 1 = (canonicalSchedule h).branchBits 0 :=
      Nat.zero_add _
    have hcbb1 : 1 ≤ (canonicalSchedule h).cumBranchBits ℓ :=
      (hb0.trans_eq h1_eq.symm).trans ((canonicalSchedule h).cumBranchBits_mono h1)
    have hN2 : 2 ≤ (canonicalSchedule h).numNodes ℓ :=
      (by decide : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right Nat.two_pos hcbb1
    have hm : (canonicalSchedule h).numNodes ℓ * (canonicalSchedule h).nFloor ℓ ≤ n :=
      ((canonicalSchedule h).numNodes_mul_nFloor_le_cap hℓ).trans_eq (canonicalSchedule_cap h)
    have h2nf : 2 * (canonicalSchedule h).nFloor ℓ ≤ n :=
      (Nat.mul_le_mul_right _ hN2).trans hm
    dsimp only [TreeSchedule.nHigh]
    rw [ite_eq_right h0]
    omega

private theorem canonical_nHigh_halfInd_lt_univ {U V n R p_min q_min p_max q_max ℓ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hℓ : ℓ ≤ (canonicalSchedule h).depth) :
    2 * FeistelPerm.childRouterHalfInd ((canonicalSchedule h).nHigh ℓ) < U := by
  have h0 := canonicalSchedule_childRouterHalfInd_nHigh_zero_le h
  have h0_eq : (canonicalSchedule h).nHigh 0 = n := by
    dsimp only [TreeSchedule.nHigh]
    rw [ite_eq_left rfl, canonicalSchedule_cap h]
  have hnh : (canonicalSchedule h).nHigh ℓ ≤ (canonicalSchedule h).nHigh 0 :=
    (canonical_nHigh_le_n h hℓ).trans_eq h0_eq.symm
  have hcl : Nat.clog 2 (max ((canonicalSchedule h).nHigh ℓ) 2) ≤
      Nat.clog 2 (max ((canonicalSchedule h).nHigh 0) 2) :=
    Nat.clog_mono_right 2 (max_le_max_right 2 hnh)
  rw [FeistelPerm.childRouterHalfInd_eq] at h0 ⊢
  have hL4 := h.four_le_log
  have hlt_U := canonical_sixteen_mul_param_log_lt_univ h
  have hL_le : Nat.log 2 n ≤ (p_max + 2) * Nat.log 2 n := Nat.le_mul_of_pos_left _ (by omega)
  omega

private theorem leafSub2BaseOffOf_le_forestBitOffOf (P : TreeSchedule) :
    leafSub2BaseOffOf P ≤ forestBitOffOf P := by
  dsimp only [forestBitOffOf, workRKeysOffOf, workRootOverflowSlotsOffOf,
    workRootOverflowCntOffOf, workBridgeSeedOffOf, workRootPrefOffOf, workBucketCntOffOf,
    workSubtreeItemsOffOf, workRadixCntOffOf, workRadixTmpOffOf, workRadixArrOffOf,
    workPathOffOf, workTmpHdrOffOf, leafSpillHdrBaseOffOf]
  omega

private theorem canonical_region_bounds (P : TreeSchedule) {ℓ : ℕ} (hℓ : ℓ ≤ P.depth) :
    P.nodeHashSeedBits ℓ ≤ levelSeedSliceBits P ℓ ∧
    seedBaseOffOf P ℓ + levelSeedSliceBits P ℓ ≤ altSeedRegionOffOf P ∧
    waitBaseOffOf P ℓ ≤ metaRegionOffOf P ∧
    metaBaseOffOf P ℓ ≤ sub3BaseOffOf P ∧
    altSeedRegionOffOf P ≤ forestBitOffOf P ∧
    metaRegionOffOf P ≤ forestBitOffOf P ∧
    sub3BaseOffOf P ≤ forestBitOffOf P := by
  have hsl : P.nodeHashSeedBits ℓ ≤ levelSeedSliceBits P ℓ :=
    (levelSeedSliceBits_eq P hℓ).symm ▸ Nat.le_mul_of_pos_left _ (P.numNodes_pos ℓ)
  have hseed : seedBaseOffOf P ℓ + levelSeedSliceBits P ℓ ≤ altSeedRegionOffOf P :=
    (seedBaseOffOf_add_levelSeedSliceBits_le P ℓ).1
  have hwait : waitBaseOffOf P ℓ ≤ metaRegionOffOf P := by
    have hsub := Finset.sum_le_sum_of_subset (f := levelWaitSliceBits P)
      (Finset.range_mono (by omega : ℓ ≤ P.depth + 1))
    dsimp only [waitBaseOffOf, metaRegionOffOf]
    omega
  have hmeta : metaBaseOffOf P ℓ ≤ sub3BaseOffOf P := by
    have hsub := Finset.sum_le_sum_of_subset (f := levelInnerMetaSliceBits P)
      (Finset.range_mono hℓ)
    dsimp only [metaBaseOffOf, sub3BaseOffOf]
    omega
  have hleaf2 := leafSub2BaseOffOf_le_forestBitOffOf P
  dsimp only [leafSub2BaseOffOf, sub3BaseOffOf, metaRegionOffOf, waitRegionOffOf] at hleaf2 ⊢
  exact ⟨hsl, hseed, hwait, hmeta, by omega, by omega, by omega⟩

private theorem canonical_streamBase_add_eq {U V n R p_min q_min p_max q_max w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    (canonicalTreeLayout h w base).mm.streamBase + packedWords (layoutTotalBits h) 1 w =
      base + totalSpaceWords h w := by
  dsimp only [canonicalTreeLayout, canonicalMinimapEnv, totalSpaceWords, scratchWords, clmulWords]
  ring

private theorem cumPayloadSlotsOf_le_cap {P : TreeSchedule} {ℓ : ℕ} (hℓ : ℓ ≤ P.depth) :
    cumPayloadSlotsOf P ℓ ≤ P.cap := by
  have hle_d : cumPayloadSlotsOf P ℓ ≤ cumPayloadSlotsOf P P.depth :=
    Finset.sum_le_sum_of_subset (Finset.range_mono hℓ)
  have htot := P.total_value_slots_eq_cap
  have hsum_eq : cumPayloadSlotsOf P P.depth =
      ∑ j ∈ Finset.Ico 2 P.depth, P.numNodes j * P.tableCap j := by
    dsimp only [cumPayloadSlotsOf]
    rw [← Finset.sum_range_add_sum_Ico _ P.two_le_depth]
    have hz : ∑ x ∈ Finset.range 2,
        (if 2 ≤ x ∧ x < P.depth then P.numNodes x * P.tableCap x else 0) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have := Finset.mem_range.mp hx
      exact ite_eq_right (by omega)
    rw [hz, zero_add]
    exact Finset.sum_congr rfl fun x hx => ite_eq_left (Finset.mem_Ico.mp hx)
  rw [← hsum_eq] at htot
  omega

/-! ## Section 2: Canonical `SeedEvalReady`, `RootForestEnvValid`, `FieldsLt`, and `DfsProbePre` -/

private theorem canonical_trinomial_bounds {U V n R p_min q_min p_max q_max T s_out : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hT : T ≤ (canonicalSchedule h).paddedUniv)
    (hs : 2 ^ s_out ≤ (canonicalSchedule h).paddedUniv) :
    2 * 3 ^ trinomialStep T s_out ≤
      6 * Nat.clog 2 (max (canonicalSchedule h).paddedUniv 2) + 6 ∧
    3 * (2 * 3 ^ trinomialStep T s_out) < U := by
  have hdeg := trinomialDeg_le_three_mul T s_out
  dsimp only [trinomialDeg] at hdeg
  have h1 : Nat.clog 2 (max T 2) ≤ Nat.clog 2 (max (canonicalSchedule h).paddedUniv 2) :=
    Nat.clog_mono_right 2 (max_le_max_right 2 hT)
  have hs_cl : s_out ≤ Nat.clog 2 (max (canonicalSchedule h).paddedUniv 2) :=
    (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp
      (hs.trans ((le_max_left _ 2).trans (Nat.le_pow_clog Nat.one_lt_two _)))
  have hcl_pos : 1 ≤ Nat.clog 2 (max (canonicalSchedule h).paddedUniv 2) :=
    (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (lt_max_of_lt_right (by decide))
  have h2_3t : 2 * 3 ^ trinomialStep T s_out ≤
      6 * Nat.clog 2 (max (canonicalSchedule h).paddedUniv 2) + 6 := by
    have hmax := max_le h1 (max_le hs_cl hcl_pos)
    omega
  have hL4 := h.four_le_log
  have hcl_pad : Nat.clog 2 (max (canonicalSchedule h).paddedUniv 2) ≤
      2 * (p_max + 2) * Nat.log 2 n := by
    refine Nat.clog_le_of_le_pow (max_le (paddedUniv_le_two_pow_mul_log h) ?_)
    have hpL : 1 ≤ 2 * (p_max + 2) * Nat.log 2 n := Nat.mul_pos (by omega) (by omega)
    exact (by decide : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right Nat.two_pos hpL
  have h3_le : 3 * (2 * 3 ^ trinomialStep T s_out) ≤ 37 * ((p_max + 2) * Nat.log 2 n) := by
    rw [Nat.mul_assoc 2] at hcl_pad
    have hpL : 1 ≤ (p_max + 2) * Nat.log 2 n := Nat.mul_pos (by omega) (by omega)
    have h6 : 3 * (2 * 3 ^ trinomialStep T s_out) ≤
        36 * ((p_max + 2) * Nat.log 2 n) + 18 := by
      have hmul : 6 * Nat.clog 2 (max (canonicalSchedule h).paddedUniv 2) ≤
          12 * ((p_max + 2) * Nat.log 2 n) := by omega
      omega
    omega
  have h37 : 37 < 16 * n * Nat.log 2 n ^ 9 :=
    calc 37 < 16 * 2 * 4 ^ 9 := by decide
      _ ≤ 16 * n * Nat.log 2 n ^ 9 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 16 h.two_le_n) (Nat.pow_le_pow_left hL4 9)
  have hpL_pos : 0 < (p_max + 2) * Nat.log 2 n := Nat.mul_pos (by omega) (by omega)
  have hlt_U : 3 * (2 * 3 ^ trinomialStep T s_out) < U :=
    calc 3 * (2 * 3 ^ trinomialStep T s_out) ≤ 37 * ((p_max + 2) * Nat.log 2 n) := h3_le
      _ < (16 * n * Nat.log 2 n ^ 9) * ((p_max + 2) * Nat.log 2 n) :=
          Nat.mul_lt_mul_of_pos_right h37 hpL_pos
      _ = 16 * (p_max + 2) * n * Nat.log 2 n ^ 10 := by
          rw [pow_succ' (Nat.log 2 n) 9]
          ring
      _ ≤ U := validRegime_poly_mul_n_le_univ h
  exact ⟨h2_3t, hlt_U⟩

private theorem canonical_idTri_bounds {U V n R p_min q_min p_max q_max ℓ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ (canonicalSchedule h).depth) :
    2 * 3 ^ trinomialStep ((canonicalSchedule h).idCompRightUniv ℓ)
        ((canonicalSchedule h).idBits ℓ) ≤
      6 * Nat.clog 2 (max (canonicalSchedule h).paddedUniv 2) + 6 ∧
    3 * (2 * 3 ^ trinomialStep ((canonicalSchedule h).idCompRightUniv ℓ)
        ((canonicalSchedule h).idBits ℓ)) < U := by
  have hid_pow : 2 ^ (canonicalSchedule h).idBits ℓ ≤ (canonicalSchedule h).paddedUniv := by
    have hc := (canonicalSchedule h).numNodes_mul_idUniv_mul_quotUniv h1 hℓ
    have hp : 1 ≤ (canonicalSchedule h).numNodes ℓ * (canonicalSchedule h).quotUniv ℓ :=
      Nat.mul_pos ((canonicalSchedule h).numNodes_pos ℓ) ((canonicalSchedule h).quotUniv_pos ℓ)
    calc 2 ^ (canonicalSchedule h).idBits ℓ ≤
          2 ^ (canonicalSchedule h).idBits ℓ *
            ((canonicalSchedule h).numNodes ℓ * (canonicalSchedule h).quotUniv ℓ) :=
          Nat.le_mul_of_pos_right _ hp
      _ = (canonicalSchedule h).numNodes ℓ * 2 ^ (canonicalSchedule h).idBits ℓ *
            (canonicalSchedule h).quotUniv ℓ := by ring
      _ = (canonicalSchedule h).paddedUniv := hc
  exact canonical_trinomial_bounds h
    (idCompRightUniv_le_paddedUniv (canonicalSchedule h) h1 hℓ) hid_pow

private theorem canonical_rtTri_bounds {U V n R p_min q_min p_max q_max ℓ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hlt : ℓ < (canonicalSchedule h).depth) :
    2 * 3 ^ trinomialStep ((canonicalSchedule h).routerRightUniv ℓ)
        ((canonicalSchedule h).branchBits ℓ) ≤
      6 * Nat.clog 2 (max (canonicalSchedule h).paddedUniv 2) + 6 ∧
    3 * (2 * 3 ^ trinomialStep ((canonicalSchedule h).routerRightUniv ℓ)
        ((canonicalSchedule h).branchBits ℓ)) < U := by
  have hbr_pow : 2 ^ (canonicalSchedule h).branchBits ℓ ≤ (canonicalSchedule h).paddedUniv := by
    have hc := (canonicalSchedule h).numNodes_mul_idUniv_mul_quotUniv (by omega : 1 ≤ ℓ + 1) hlt
    have hB : 2 ^ (canonicalSchedule h).branchBits ℓ ≤ (canonicalSchedule h).numNodes (ℓ + 1) := by
      rw [(canonicalSchedule h).numNodes_succ ℓ]
      exact Nat.le_mul_of_pos_left _ ((canonicalSchedule h).numNodes_pos ℓ)
    have hp : 1 ≤ 2 ^ (canonicalSchedule h).idBits (ℓ + 1) *
        (canonicalSchedule h).quotUniv (ℓ + 1) :=
      Nat.mul_pos (Nat.two_pow_pos _) ((canonicalSchedule h).quotUniv_pos _)
    calc 2 ^ (canonicalSchedule h).branchBits ℓ ≤ (canonicalSchedule h).numNodes (ℓ + 1) := hB
      _ ≤ (canonicalSchedule h).numNodes (ℓ + 1) * (2 ^ (canonicalSchedule h).idBits (ℓ + 1) *
            (canonicalSchedule h).quotUniv (ℓ + 1)) := Nat.le_mul_of_pos_right _ hp
      _ = (canonicalSchedule h).numNodes (ℓ + 1) * 2 ^ (canonicalSchedule h).idBits (ℓ + 1) *
            (canonicalSchedule h).quotUniv (ℓ + 1) := by ring
      _ = (canonicalSchedule h).paddedUniv := hc
  exact canonical_trinomial_bounds h
    (routerRightUniv_le_paddedUniv (canonicalSchedule h) hlt.le) hbr_pow

private theorem canonical_scratchSafeAt {U V n R p_min q_min p_max q_max w base t_step : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) {s : Memory.State}
    (hU : U ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (h2_3t : 2 * 3 ^ t_step ≤ 6 * Nat.clog 2 (max (canonicalSchedule h).paddedUniv 2) + 6)
    (h3_lt : 3 * (2 * 3 ^ t_step) < U) :
    ScratchSafeAt w (layoutTotalBits h)
      (base + scratchWords (canonicalSchedule h) w + clmulWords (canonicalSchedule h) w)
      (base + scratchWords (canonicalSchedule h) w) base
      (clmulChunkBits (canonicalSchedule h).cap)
      (effHalfLimbs (canonicalSchedule h).cap t_step)
      (effChunkBits (canonicalSchedule h).cap t_step) s := by
  have heff_le : effHalfLimbs (canonicalSchedule h).cap t_step ≤ 3 ^ t_step :=
    (Nat.le_mul_of_pos_right _ (effChunkBits_pos _ _)).trans_eq
      (effHalfLimbs_mul_effChunkBits _ _)
  have h6L0_fit : Fits w (6 * effHalfLimbs (canonicalSchedule h).cap t_step) :=
    ((Nat.mul_le_mul_left 6 heff_le).trans_lt (by omega : 6 * 3 ^ t_step < U)).trans_le hU
  have hbits : 6 * effHalfLimbs (canonicalSchedule h).cap t_step *
      effChunkBits (canonicalSchedule h).cap t_step ≤
      18 * Nat.clog 2 (max (canonicalSchedule h).paddedUniv 2) + 18 := by
    calc 6 * effHalfLimbs (canonicalSchedule h).cap t_step *
          effChunkBits (canonicalSchedule h).cap t_step
        = 3 * (2 * effHalfLimbs (canonicalSchedule h).cap t_step *
            effChunkBits (canonicalSchedule h).cap t_step) := by ring
      _ = 3 * (2 * 3 ^ t_step) := by rw [two_mul_effHalfLimbs_mul_effChunkBits]
      _ ≤ 18 * Nat.clog 2 (max (canonicalSchedule h).paddedUniv 2) + 18 := by omega
  have hpw_le : packedWords (6 * effHalfLimbs (canonicalSchedule h).cap t_step)
      (effChunkBits (canonicalSchedule h).cap t_step) w ≤ scratchWords (canonicalSchedule h) w :=
    Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 2
  have htot_eq := canonical_streamBase_add_eq (w := w) (base := base) h
  dsimp only [canonicalTreeLayout, canonicalMinimapEnv] at htot_eq
  have hscr_le : base + packedWords (6 * effHalfLimbs (canonicalSchedule h).cap t_step)
      (effChunkBits (canonicalSchedule h).cap t_step) w ≤ base + totalSpaceWords h w := by
    omega
  exact ⟨h6L0_fit, hscr_le.trans hfr, Or.inr (by omega), Or.inr (by omega)⟩

/-- Canonical `SeedEvalReady` certificate for `canonicalSchedule h` from `ClmulTabRep` under
`U ≤ 2 ^ w`, `V ≤ 2 ^ w`, and `base + totalSpaceWords h w ≤ s.frontier`. -/
theorem canonical_seedEvalReady {U V n R p_min q_min p_max q_max w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) {s : Memory.State}
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (htab : ClmulTabRep ((canonicalTreeLayout h w base).dfs.sc.clmulBase)
      (clmulChunkBits (canonicalSchedule h).cap) w s.mem) :
    SeedEvalReady (canonicalSchedule h) w (layoutTotalBits h)
      (canonicalTreeLayout h w base).mm.streamBase
      (canonicalTreeLayout h w base).dfs.sc.clmulBase base
      (canonicalSchedule h).cap s := by
  have h2b_lt := canonical_two_mul_clmulChunkBits_lt_w h hU
  obtain ⟨_, hfit_tb, _⟩ := fits_layoutTotalBits_and_space h hU hV
  have hst_eq := canonical_streamBase_add_eq (w := w) (base := base) h
  have hcl_le : (canonicalTreeLayout h w base).dfs.sc.clmulBase +
      packedWords (2 ^ (2 * clmulChunkBits (canonicalSchedule h).cap))
        (2 * clmulChunkBits (canonicalSchedule h).cap) w ≤ base + totalSpaceWords h w := by
    rw [← hst_eq]
    dsimp only [canonicalTreeLayout, canonicalMinimapEnv, mkCanonicalDfsEnv, mkCanonicalScalars,
      clmulWords]
    omega
  have hid1_lt : (canonicalSchedule h).idBits 1 < w := by
    have h1 := two_mul_two_pow_idBits_lt_univ h le_rfl
      (Nat.one_le_of_lt (canonicalSchedule h).two_le_depth)
    exact (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp
      ((by omega : 2 ^ (canonicalSchedule h).idBits 1 < U).trans_le hU)
  have hnn_fit : Fits w ((canonicalSchedule h).numNodes (canonicalSchedule h).depth) := by
    have hn2 := h.two_le_n
    have h2n := h.two_mul_n_le_univ
    have hn_lt : n < 2 ^ w := by omega
    exact (canonical_numNodes_le_n h le_rfl).trans_lt hn_lt
  refine ⟨h2b_lt, htab, hfit_tb, hst_eq ▸ hfr, hcl_le.trans hfr, hid1_lt, hnn_fit,
    fun ℓ h1 hℓ => ?_, fun ℓ hlt _ => ?_⟩
  · obtain ⟨h2_3t, h3_lt⟩ := canonical_idTri_bounds h h1 hℓ
    exact canonical_scratchSafeAt h hU hfr h2_3t h3_lt
  · obtain ⟨h2_3t, h3_lt⟩ := canonical_rtTri_bounds h hlt
    exact canonical_scratchSafeAt h hU hfr h2_3t h3_lt

/-- Canonical `RootForestEnvValid` certificate on `layoutTotalBits h`. -/
theorem canonical_rootForestEnvValid {U V n R p_min q_min p_max q_max w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) {s : Memory.State}
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s.frontier) :
    RootForestEnvValid w (layoutTotalBits h) V (canonicalTreeLayout h w base).fe s := by
  obtain ⟨_, hfit_tb, _⟩ := fits_layoutTotalBits_and_space h hU hV
  have hst_eq := canonical_streamBase_add_eq (w := w) (base := base) h
  have hrf_eq : rootForestBits (canonicalRootForestEnv h w
      (canonicalTreeLayout h w base).mm.streamBase (forestBitOffOf (canonicalSchedule h))) =
      rootForestBits (canonicalRootForestEnv h 0 0 (forestBitOffOf (canonicalSchedule h))) := rfl
  have hbd : forestBitOffOf (canonicalSchedule h) +
      rootForestBits (canonicalRootForestEnv h w
        (canonicalTreeLayout h w base).mm.streamBase (forestBitOffOf (canonicalSchedule h))) <
      layoutTotalBits h := by
    rw [hrf_eq]
    dsimp only [layoutTotalBits, leafSlotsBaseOffOf, payloadBaseOffOf]
    omega
  exact canonicalRootForestEnv_valid h hU hV hbd hfit_tb.le (hst_eq ▸ hfr)

private theorem canonical_cumPayloadQuotBits_lt_univ {U V n R p_min q_min p_max q_max ℓ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hℓ : ℓ ≤ (canonicalSchedule h).depth) :
    cumPayloadQuotBitsOf (canonicalSchedule h) ℓ < U := by
  have hslots := (cumPayloadSlotsOf_le_cap hℓ).trans_eq (canonicalSchedule_cap h)
  have hq_le : cumPayloadQuotBitsOf (canonicalSchedule h) ℓ ≤
      cumPayloadSlotsOf (canonicalSchedule h) ℓ * (2 * (p_max + 2) * Nat.log 2 n) := by
    dsimp only [cumPayloadQuotBitsOf, cumPayloadSlotsOf]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with hj
    · refine Nat.mul_le_mul_left _ (Nat.clog_le_of_le_pow ?_)
      have hqU := two_mul_quotUniv_lt_univ h (by omega) hj.2.le
      have hU_pad : U ≤ (canonicalSchedule h).paddedUniv := by
        have hp := (canonicalSchedule h).univ_add_cap_le_paddedUniv
        rw [canonicalSchedule_univ h] at hp
        omega
      exact (by omega : (canonicalSchedule h).quotUniv j ≤ U).trans
        (hU_pad.trans (paddedUniv_le_two_pow_mul_log h))
    · simp only [zero_mul, le_rfl]
  have hn2 := h.two_le_n
  have hL4 := h.four_le_log
  have hL9 : Nat.log 2 n ≤ Nat.log 2 n ^ 10 := Nat.le_self_pow (by decide) _
  have hpos : 0 < n * Nat.log 2 n ^ 10 := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  calc cumPayloadQuotBitsOf (canonicalSchedule h) ℓ
      ≤ n * (2 * (p_max + 2) * Nat.log 2 n) := hq_le.trans (Nat.mul_le_mul_right _ hslots)
    _ ≤ 2 * (p_max + 2) * (n * Nat.log 2 n ^ 10) := by
        rw [show n * (2 * (p_max + 2) * Nat.log 2 n) =
          (2 * (p_max + 2) * n) * Nat.log 2 n by ring,
          show 2 * (p_max + 2) * (n * Nat.log 2 n ^ 10) =
            (2 * (p_max + 2) * n) * Nat.log 2 n ^ 10 by ring]
        exact Nat.mul_le_mul_left _ hL9
    _ < 16 * (p_max + 2) * n * Nat.log 2 n ^ 10 := by
        rw [show 16 * (p_max + 2) * n * Nat.log 2 n ^ 10 =
          16 * (p_max + 2) * (n * Nat.log 2 n ^ 10) by ring]
        exact Nat.mul_lt_mul_of_pos_right (by omega) hpos
    _ ≤ U := validRegime_poly_mul_n_le_univ h

private theorem canonical_levelDesc_head_lt {U V n R p_min q_min p_max q_max ℓ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hℓ : ℓ ≤ (canonicalSchedule h).depth) :
    (canonicalSchedule h).cumBranchBits ℓ < U ∧
    (if ℓ < (canonicalSchedule h).depth then (canonicalSchedule h).branchBits ℓ else 0) < U ∧
    (canonicalSchedule h).nLow ℓ < U ∧
    (canonicalSchedule h).nHigh ℓ < U ∧
    (if 1 ≤ ℓ then (canonicalSchedule h).idBits ℓ else 0) < U ∧
    (if 1 ≤ ℓ ∧ ℓ < (canonicalSchedule h).depth then (canonicalSchedule h).remBits ℓ else 0) < U ∧
    (if 3 ≤ ℓ then cumRemFrom (canonicalSchedule h) 3 ℓ else 0) < U ∧
    (if 1 ≤ ℓ then Nat.clog 2 ((canonicalSchedule h).quotUniv ℓ) else 0) < U := by
  have hL_lt_U := canonical_sixteen_mul_param_log_lt_univ h
  have hn2 := h.two_le_n
  have h2nU := h.two_mul_n_le_univ
  have h0U : 0 < U := by omega
  have hL4 := h.four_le_log
  have h8_16 : 8 * Nat.log 2 n ≤ 16 * ((p_max + 2) * Nat.log 2 n) :=
    Nat.mul_le_mul (by decide) (Nat.le_mul_of_pos_left _ (by omega))
  have hcbb : (canonicalSchedule h).cumBranchBits ℓ < U :=
    (((canonicalSchedule h).cumBranchBits_mono hℓ).trans_lt Nat.lt_two_pow_self).trans_le
      ((canonical_numNodes_le_n h le_rfl).trans (by omega : n ≤ U))
  have hnh : (canonicalSchedule h).nHigh ℓ < U :=
    (canonical_nHigh_le_n h hℓ).trans_lt (by omega)
  have hid_lt : (if 1 ≤ ℓ then (canonicalSchedule h).idBits ℓ else 0) < U := by
    split_ifs with h1
    · have := canonical_idBits_le_mul_log h hℓ
      omega
    · exact h0U
  have hrem : (if 1 ≤ ℓ ∧ ℓ < (canonicalSchedule h).depth then
      (canonicalSchedule h).remBits ℓ else 0) < U := by
    split_ifs with hr
    · have := canonical_idBits_le_mul_log h hℓ
      dsimp only [TreeSchedule.remBits]
      omega
    · exact h0U
  have hcr3 : (if 3 ≤ ℓ then cumRemFrom (canonicalSchedule h) 3 ℓ else 0) < U := by
    split_ifs with h3
    · have htel := telescoping_coord_bits (canonicalSchedule h) (by decide : 1 ≤ 3) h3 hℓ
      have := canonical_idBits_le_mul_log h (by omega : 3 ≤ (canonicalSchedule h).depth)
      omega
    · exact h0U
  have hqb : (if 1 ≤ ℓ then Nat.clog 2 ((canonicalSchedule h).quotUniv ℓ) else 0) < U := by
    split_ifs with h1
    · have := two_mul_quotUniv_lt_univ h h1 hℓ
      exact (Nat.clog_le_self 2 _).trans_lt (by omega)
    · exact h0U
  refine ⟨hcbb, ?_, ((canonicalSchedule h).nLow_le_nHigh ℓ).trans_lt hnh, hnh,
    hid_lt, hrem, hcr3, hqb⟩
  split_ifs with hlt
  · have := canonical_branchBits_le_log h hlt
    have hL_le : Nat.log 2 n ≤ 16 * ((p_max + 2) * Nat.log 2 n) := by omega
    omega
  · exact h0U

private theorem canonical_levelDesc_tri_lt {U V n R p_min q_min p_max q_max ℓ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hℓ : ℓ ≤ (canonicalSchedule h).depth) :
    let d := mkCanonicalLevelDesc (canonicalSchedule h)
      (canonicalLayoutOffsets (canonicalSchedule h)) (canonicalSchedule h).cap ℓ
    d.usesDoubleTab < U ∧ d.dtCharBits < U ∧ d.triRouterCeff < U ∧
    d.triRouterHalfLimbs < U ∧ d.triRouterKdeg < U ∧
    d.triIdCeff < U ∧ d.triIdHalfLimbs < U := by
  have hL_lt_U := canonical_sixteen_mul_param_log_lt_univ h
  have hn2 := h.two_le_n
  have h2nU := h.two_mul_n_le_univ
  have h0U : 0 < U := by omega
  have hL4 := h.four_le_log
  have hceff_lt (t : ℕ) : effChunkBits (canonicalSchedule h).cap t < U := by
    have h1 := effChunkBits_le_clmulChunkBits (canonicalSchedule h).cap t
    have hcb := clmulChunkBits_le n
    rw [canonicalSchedule_cap h] at h1 ⊢
    rw [max_eq_left hn2, max_eq_right (by omega : 1 ≤ Nat.log 2 n / 3)] at hcb
    have hpL_ge : Nat.log 2 n ≤ (p_max + 2) * Nat.log 2 n := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have heff_lt {t : ℕ} (ht : 3 * (2 * 3 ^ t) < U) :
      effHalfLimbs (canonicalSchedule h).cap t < U :=
    ((Nat.le_mul_of_pos_right _ (effChunkBits_pos _ _)).trans_eq
      (effHalfLimbs_mul_effChunkBits _ _)).trans_lt (by omega)
  dsimp only [mkCanonicalLevelDesc]
  refine ⟨by split_ifs <;> omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · split_ifs with hd
    · obtain ⟨hlt, hdt⟩ := of_decide_eq_true hd
      obtain ⟨hc1, _, _, hcb⟩ := DfsCoordSpec.routerSeedBits_dt_bounds (canonicalSchedule h) hdt
      have hsq := (Nat.le_self_pow (by decide : 2 ≠ 0)
        ((canonicalSchedule h).routerSeedBits ℓ)).trans (routerSeedBits_sq_le_nFloor h hlt)
      have hnf : (canonicalSchedule h).nFloor ℓ ≤ n :=
        (Nat.le_mul_of_pos_left _ ((canonicalSchedule h).numNodes_pos ℓ)).trans
          (((canonicalSchedule h).numNodes_mul_nFloor_le_cap hlt.le).trans_eq
            (canonicalSchedule_cap h))
      have hb_cb : FeistelPerm.childRouterCharBits
            (FeistelPerm.childRouterChars (canonicalSchedule h).epsInv)
            ((canonicalSchedule h).routerRightUniv ℓ) ≤
          FeistelPerm.childRouterChars (canonicalSchedule h).epsInv *
            FeistelPerm.childRouterCharBits
              (FeistelPerm.childRouterChars (canonicalSchedule h).epsInv)
              ((canonicalSchedule h).routerRightUniv ℓ) :=
        Nat.le_mul_of_pos_left _ hc1
      omega
    · exact h0U
  · split_ifs
    · exact hceff_lt _
    · exact h0U
  · split_ifs with hlt
    · exact heff_lt (canonical_rtTri_bounds h hlt).2
    · exact h0U
  · split_ifs
    · exact canonical_nHigh_halfInd_lt_univ h hℓ
    · exact h0U
  · split_ifs
    · exact hceff_lt _
    · exact h0U
  · split_ifs with h1
    · exact heff_lt (canonical_idTri_bounds h h1 hℓ).2
    · exact h0U

/-- Every canonical `LevelDesc` (`0 ≤ ℓ ≤ depth`) has all 24 fields strictly `< 2 ^ descFieldBits`.
-/
theorem canonical_levelDescFieldsLt {U V n R p_min q_min p_max q_max ℓ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hℓ : ℓ ≤ (canonicalSchedule h).depth) :
    (mkCanonicalLevelDesc (canonicalSchedule h)
      (canonicalLayoutOffsets (canonicalSchedule h)) (canonicalSchedule h).cap ℓ).FieldsLt
      (descFieldBits (canonicalSchedule h)) := by
  have hL_lt_U := canonical_sixteen_mul_param_log_lt_univ h
  have hn2 := h.two_le_n
  have h2nU := h.two_mul_n_le_univ
  have h0U : 0 < U := by omega
  have hlt_pow : ∀ x < U, x < 2 ^ descFieldBits (canonicalSchedule h) := fun _ hx => hx.trans_le
    (by
      dsimp only [descFieldBits]
      rw [canonicalSchedule_univ h]
      exact Nat.le_pow_clog Nat.one_lt_two U)
  have hfbo_lt := (forestBitOff_slack_and_lt h).2.2
  have hreg := canonical_region_bounds (canonicalSchedule h) hℓ
  obtain ⟨hcbb, hbr, hnl, hnh, hid_lt, hrem, hcr3, hqb⟩ := canonical_levelDesc_head_lt h hℓ
  obtain ⟨hudt, hdtc, hrtc, hrth, hrtk, hidc, hidh⟩ := canonical_levelDesc_tri_lt h hℓ
  dsimp only [LevelDesc.FieldsLt, mkCanonicalLevelDesc, canonicalLayoutOffsets]
  refine ⟨hlt_pow _ hcbb, hlt_pow _ hbr, hlt_pow _ hnl, hlt_pow _ hnh, hlt_pow _ hid_lt,
    hlt_pow _ hrem, hlt_pow _ hcr3, hlt_pow _ hqb, hlt_pow _ (by omega), hlt_pow _ ?_,
    hlt_pow _ hudt, hlt_pow _ hdtc, hlt_pow _ hrtc, hlt_pow _ hrth, hlt_pow _ hrtk,
    hlt_pow _ hidc, hlt_pow _ hidh, hlt_pow _ (by omega), hlt_pow _ (by omega), hlt_pow _ ?_,
    hlt_pow _ (by omega), hlt_pow _ (canonical_cumPayloadQuotBits_lt_univ h hℓ),
    hlt_pow _ (((cumPayloadSlotsOf_le_cap hℓ).trans_eq (canonicalSchedule_cap h)).trans_lt
      (by omega)), hlt_pow _ ?_⟩
  · split_ifs with h1
    · have hid_le : FeistelPerm.idCompressorSeedBits ((canonicalSchedule h).idBits ℓ)
          ((canonicalSchedule h).idCompRightUniv ℓ) ≤
          (canonicalSchedule h).nodeHashSeedBits ℓ := by
        dsimp only [TreeSchedule.nodeHashSeedBits]
        rw [ite_eq_right (by omega)]
        exact Nat.le_add_left _ _
      omega
    · exact h0U
  · split_ifs with h1
    · by_cases h2 : 2 ≤ ℓ
      · exact (((canonicalSchedule h).tableCap_le_nLow h2 hℓ).trans
          ((canonicalSchedule h).nLow_le_nHigh ℓ)).trans_lt hnh
      · obtain rfl : ℓ = 1 := by omega
        dsimp only [TreeSchedule.tableCap]
        rw [ite_eq_left rfl]
        exact (Nat.sub_le _ _).trans_lt hnh
    · exact h0U
  · split_ifs with h3
    · have := sub3RelOff_add_level_le_total (canonicalSchedule h)
        (leafSubBitsOf (canonicalSchedule h)) h3 hℓ
      have := canonical_sub3TotalBits_add_idBits3_le h (h3.trans hℓ)
      have hL4 := h.four_le_log
      have hpL_ge : Nat.log 2 n ≤ (p_max + 2) * Nat.log 2 n := Nat.le_mul_of_pos_left _ (by omega)
      omega
    · exact h0U

private theorem canonical_idBits3_le_four_mul_log_log {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (h3 : 3 ≤ (canonicalSchedule h).depth) :
    (canonicalSchedule h).idBits 3 ≤ 4 * Nat.log 2 (Nat.log 2 n) := by
  set t := Nat.log 2 (Nat.log 2 n)
  have ht_ge : 300 ≤ t := h.three_hundred_le_log_log
  have hnf3_le : (canonicalSchedule h).nFloor 3 ≤ t ^ 11 :=
    ((canonical_sub3_level_bounds h).2 3 le_rfl h3).2.1
  have h2nf_pow : 2 * max ((canonicalSchedule h).nFloor 3) 1 ≤ 2 ^ t := by
    have hlin : t ≤ (t / 12) ^ 2 := by
      have h13 : 13 * (t / 12) ≤ (t / 12) * (t / 12) := Nat.mul_le_mul_right (t / 12) (by omega)
      rw [← sq] at h13
      omega
    have ht_2m : t ≤ 2 ^ (t / 12) := hlin.trans (Nat.sq_le_two_pow (by omega))
    rw [max_eq_left ((canonicalSchedule h).nFloor_pos 3 h3)]
    calc 2 * (canonicalSchedule h).nFloor 3 ≤ t * t ^ 11 := Nat.mul_le_mul (by omega) hnf3_le
      _ = t ^ 12 := (pow_succ' t 11).symm
      _ ≤ (2 ^ (t / 12)) ^ 12 := Nat.pow_le_pow_left ht_2m 12
      _ = 2 ^ ((t / 12) * 12) := (Nat.pow_mul 2 (t / 12) 12).symm
      _ ≤ 2 ^ t := Nat.pow_le_pow_right Nat.two_pos (by omega)
  rw [canonicalSchedule_idBits_eq h 3]
  dsimp only [idBits]
  rw [← canonicalSchedule_nFloor_eq h 3]
  exact Nat.mul_le_mul_left 4 (Nat.clog_le_of_le_pow h2nf_pow)

private theorem canonical_log_add_log_log_lt_w {U V n R p_min q_min p_max q_max w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w) :
    Nat.log 2 n + 10 * Nat.log 2 (Nat.log 2 n) + 4 < w := by
  set L := Nat.log 2 n
  set t := Nat.log 2 L
  have hL4 := h.four_le_log
  have ht_ge : 300 ≤ t := h.three_hundred_le_log_log
  have hn2 := h.two_le_n
  have h10t : 2 ^ (10 * t) ≤ L ^ 10 := by
    rw [Nat.mul_comm 10 t, Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) 10
  have h16 : 16 * 2 ^ L * 2 ^ (10 * t) ≤ 16 * n * L ^ 10 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 16 (Nat.pow_log_le_self 2 (by omega))) h10t
  have hpos : 0 < n * L ^ 10 := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have hpow : 2 ^ (L + 10 * t + 4) < 16 * (p_max + 2) * n * L ^ 10 :=
    calc 2 ^ (L + 10 * t + 4) = 16 * 2 ^ L * 2 ^ (10 * t) := by
          rw [Nat.pow_add, Nat.pow_add]
          ring
      _ ≤ 16 * n * L ^ 10 := h16
      _ < 16 * (p_max + 2) * n * L ^ 10 :=
          ((Nat.mul_lt_mul_of_pos_right (by omega : 16 < 16 * (p_max + 2)) hpos).trans_eq
            (by ring)).trans_eq' (by ring)
  exact (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp
    ((hpow.trans_le (validRegime_poly_mul_n_le_univ h)).trans_le hU)

private theorem canonical_dfs_bit_bounds {U V n R p_min q_min p_max q_max w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w)
    (h3 : 3 ≤ (canonicalSchedule h).depth) :
    0 < (canonicalTreeLayout h w base).dfs.tagBits ∧
    (canonicalTreeLayout h w base).dfs.tagBits + (canonicalSchedule h).idBits 3 < w ∧
    (canonicalTreeLayout h w base).dfs.descBaseOff +
        ((canonicalSchedule h).depth + 1) *
          (24 * (canonicalTreeLayout h w base).dfs.descFieldBits) ≤
      forestBitOffOf (canonicalSchedule h) ∧
    (canonicalTreeLayout h w base).dfs.sub3BaseOff +
        (canonicalSchedule h).numNodes 3 * (canonicalTreeLayout h w base).dfs.sub3TotalBits ≤
      forestBitOffOf (canonicalSchedule h) ∧
    (canonicalTreeLayout h w base).dfs.dfsTabOff +
        2 ^ ((canonicalTreeLayout h w base).dfs.sub3TotalBits + (canonicalSchedule h).idBits 3) *
          (canonicalTreeLayout h w base).dfs.dfsEntryBits ≤
      forestBitOffOf (canonicalSchedule h) := by
  have hLt_lt_w := canonical_log_add_log_log_lt_w h hU
  have hn2 := h.two_le_n
  have hL4 : 4 ≤ Nat.log 2 n := h.four_le_log
  have htag_pos : 0 < (canonicalTreeLayout h w base).dfs.tagBits := by
    dsimp only [canonicalTreeLayout, mkCanonicalDfsEnv]
    rw [canonicalSchedule_cap h]
    exact (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (pow_zero 2 ▸ (by omega))
  have htag_le : (canonicalTreeLayout h w base).dfs.tagBits ≤ Nat.log 2 n + 2 := by
    dsimp only [canonicalTreeLayout, mkCanonicalDfsEnv]
    rw [canonicalSchedule_cap h]
    have hn_2L : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hk_n : (canonicalSchedule h).depth + 2 ≤ n := by
      have hd_r : (canonicalSchedule h).depth ≤ redundancyRatio n R :=
        (canonicalSchedule_depth h).symm ▸ h.treeDepth_le_redundancyRatio
      have hr_L := h.redundancyRatio_le_log
      have hL2 := Nat.add_two_le_two_pow (by omega : 2 ≤ Nat.log 2 n)
      omega
    refine Nat.clog_le_of_le_pow ?_
    calc n + (canonicalSchedule h).depth + 2 ≤ n + n := by omega
      _ = 2 * n := (two_mul n).symm
      _ ≤ 2 * 2 ^ (Nat.log 2 n + 1) :=
          Nat.mul_le_mul_left 2 (Nat.lt_pow_succ_log_self Nat.one_lt_two n).le
      _ = 2 ^ (Nat.log 2 n + 2) := (pow_succ' 2 _).symm
  have hid3_le : (canonicalSchedule h).idBits 3 ≤ 4 * Nat.log 2 (Nat.log 2 n) :=
    canonical_idBits3_le_four_mul_log_log h h3
  have hsub_fbo := leafSub2BaseOffOf_le_forestBitOffOf (canonicalSchedule h)
  have hseed_sub :
      seedRegionOffOf (canonicalSchedule h) ≤ leafSub2BaseOffOf (canonicalSchedule h) := by
    dsimp only [leafSub2BaseOffOf, sub3BaseOffOf, metaRegionOffOf, waitRegionOffOf,
      altSeedRegionOffOf]
    omega
  refine ⟨htag_pos, by omega, ?_, ?_, ?_⟩
  · refine le_trans ?_ (hseed_sub.trans hsub_fbo)
    dsimp only [canonicalTreeLayout, mkCanonicalDfsEnv, seedRegionOffOf, dfsTabOffOf,
      dfsScratchOffOf]
    omega
  · refine le_trans ?_ hsub_fbo
    dsimp only [canonicalTreeLayout, mkCanonicalDfsEnv, leafSub2BaseOffOf, sub3RegionBitsOf]
    rw [ite_eq_left h3]
  · refine le_trans ?_ (hseed_sub.trans hsub_fbo)
    dsimp only [canonicalTreeLayout, mkCanonicalDfsEnv, seedRegionOffOf, dfsTabBitsOf]
    rw [ite_eq_left h3]

/-- Canonical `DfsProbePre` certificate on `(canonicalTreeLayout h w base).dfs` when `3 ≤ depth`. -/
theorem canonical_dfsProbePre {U V n R p_min q_min p_max q_max w base padCard : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {s : Memory.State}
    (hU : U ≤ 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hrep : TreeMemRep h w base scheme st padCard s.mem)
    (h3 : 3 ≤ (canonicalSchedule h).depth)
    (u₃ : Fin ((canonicalSchedule h).numNodes 3))
    (id₃ : Fin (2 ^ (canonicalSchedule h).idBits 3))
    (q₃ : Fin ((canonicalSchedule h).quotUniv 3)) :
    DfsProbePre w ⟨(canonicalTreeLayout h w base).dfs, u₃.val, id₃.val, q₃.val⟩ s := by
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w base
  have hfit_fbo : Fits w (forestBitOffOf P) := (forestBitOff_slack_and_lt h).2.2.trans_le hU
  have hpw_le : packedWords (forestBitOffOf P) 1 w ≤ packedWords (layoutTotalBits h) 1 w :=
    packedWords_mono (forestBitOff_lt_layoutTotalBits h).le (le_refl 1)
  have hst_eq := canonical_streamBase_add_eq (w := w) (base := base) h
  have hfr_fbo : tl.dfs.sc.streamBase + packedWords (forestBitOffOf P) 1 w ≤ s.frontier :=
    (Nat.add_le_add_left hpw_le _).trans (hst_eq ▸ hfr)
  obtain ⟨htag_pos, hsum_w, hdesc_bd, hsub_bd, htab_bd⟩ :=
    canonical_dfs_bit_bounds h hU (base := base) h3
  set M := readBitsAt tl.dfs.sc.streamBase (tl.dfs.sub3BaseOff + u₃.val * tl.dfs.sub3TotalBits)
    tl.dfs.sub3TotalBits w s.mem
  have htag_bd := (hrep.dfsTabRep h3 M (readBitsAt_lt _ _ _ _ _) id₃).1
  have hfb_le : tl.dfs.descFieldBits ≤ w := by
    dsimp only [tl, canonicalTreeLayout, mkCanonicalDfsEnv, descFieldBits]
    rw [canonicalSchedule_univ h]
    exact Nat.clog_le_of_le_pow hU
  have hq_fit : Fits w (P.quotUniv P.depth) :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide))
      ((two_mul_quotUniv_lt_univ h (by omega) le_rfl).trans_le hU)
  have htag_lt : (canonicalTreeLayout h w base).dfs.tagBits < w := by omega
  refine ⟨forestBitOffOf P, P, canonicalLayoutOffsets P, P.cap,
    ⟨rfl, h3, rfl, rfl, rfl, rfl, rfl, htag_pos, htag_lt, hsum_w.le,
      hfb_le, hq_fit, hdesc_bd, hdesc_bd.trans_lt hfit_fbo, hsub_bd, hsub_bd.trans_lt hfit_fbo,
      htab_bd, htab_bd.trans_lt hfit_fbo, hfr_fbo, hrep.descRep⟩,
    u₃.isLt, id₃.isLt, q₃.isLt, htag_bd⟩

/-- Pre-forest `SeedEvalReady` certificate for `canonicalSchedule h` scoped to
`forestBitOffOf (canonicalSchedule h)`, requiring only `U ≤ 2 ^ w`,
`base + totalSpaceWords h w ≤ s.frontier`, and `ClmulTabRep` (without `V ≤ 2 ^ w`). -/
theorem canonical_seedEvalReady_forest {U V n R p_min q_min p_max q_max w base : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) {s : Memory.State}
    (hU : U ≤ 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (htab : ClmulTabRep ((canonicalTreeLayout h w base).dfs.sc.clmulBase)
      (clmulChunkBits (canonicalSchedule h).cap) w s.mem) :
    SeedEvalReady (canonicalSchedule h) w (forestBitOffOf (canonicalSchedule h))
      (canonicalTreeLayout h w base).mm.streamBase
      (canonicalTreeLayout h w base).dfs.sc.clmulBase base
      (canonicalSchedule h).cap s := by
  let P := canonicalSchedule h
  have h2b_lt := canonical_two_mul_clmulChunkBits_lt_w h hU
  have hfit_fbo : Fits w (forestBitOffOf P) := (forestBitOff_slack_and_lt h).2.2.trans_le hU
  have hpw_le : packedWords (forestBitOffOf P) 1 w ≤ packedWords (layoutTotalBits h) 1 w :=
    packedWords_mono (forestBitOff_lt_layoutTotalBits h).le le_rfl
  have hfr_fbo : (canonicalTreeLayout h w base).mm.streamBase +
      packedWords (forestBitOffOf P) 1 w ≤ s.frontier :=
    (Nat.add_le_add_left hpw_le _).trans
      ((canonical_streamBase_add_eq (w := w) (base := base) h) ▸ hfr)
  have hcl_le : (canonicalTreeLayout h w base).dfs.sc.clmulBase + clmulWords P w ≤
      base + totalSpaceWords h w := by
    dsimp only [P, canonicalTreeLayout, canonicalMinimapEnv, mkCanonicalDfsEnv,
      mkCanonicalScalars, totalSpaceWords, scratchWords]
    omega
  have hid1_lt : P.idBits 1 < w := by
    have h1 := two_mul_two_pow_idBits_lt_univ h le_rfl (Nat.one_le_of_lt P.two_le_depth)
    have h2 : 2 ^ P.idBits 1 < U := by
      dsimp only [P]
      omega
    exact (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp (h2.trans_le hU)
  have hnn_fit : Fits w (P.numNodes P.depth) := by
    have hn2 := h.two_le_n
    have h2n := h.two_mul_n_le_univ
    exact (canonical_numNodes_le_n h le_rfl).trans_lt (by omega : n < 2 ^ w)
  refine ⟨h2b_lt, htab, hfit_fbo, hfr_fbo, hcl_le.trans hfr, hid1_lt, hnn_fit,
    fun ℓ h1 hℓ => ?_, fun ℓ hlt _ => ?_⟩
  · obtain ⟨h2_3t, h3_lt⟩ := canonical_idTri_bounds h h1 hℓ
    obtain ⟨a1, a2, a3, a4⟩ := canonical_scratchSafeAt h hU hfr h2_3t h3_lt
    exact ⟨a1, a2, a3, a4.imp (fun hlt => (Nat.add_le_add_left hpw_le _).trans hlt) id⟩
  · obtain ⟨h2_3t, h3_lt⟩ := canonical_rtTri_bounds h hlt
    obtain ⟨a1, a2, a3, a4⟩ := canonical_scratchSafeAt h hU hfr h2_3t h3_lt
    exact ⟨a1, a2, a3, a4.imp (fun hlt => (Nat.add_le_add_left hpw_le _).trans hlt) id⟩

/-! ## Section 3: Closed Non-Vacuity Witness -/

private theorem readyWitnessRegime :
    ValidRegime (2 ^ (2 * thresholdLogN 1 1)) 2 (2 ^ thresholdLogN 1 1)
      (2 ^ thresholdLogN 1 1) 1 1 1 1 := by
  have hU_eq : (2 ^ thresholdLogN 1 1) ^ (1 + 1) = (2 ^ (2 * thresholdLogN 1 1)) ^ 1 :=
    (pow_one (2 ^ (2 * thresholdLogN 1 1))).symm ▸
      (Nat.pow_mul 2 (thresholdLogN 1 1) 2).symm.trans
        (congrArg (2 ^ ·) (Nat.mul_comm (thresholdLogN 1 1) 2))
  exact ⟨le_rfl, le_rfl, le_rfl, by decide, le_rfl, hU_eq.le, hU_eq.symm.le,
    Nat.two_pow_pos _, le_rfl, by
      have hL4 : 4 ≤ thresholdLogN 1 1 := ValidRegime.four_le_thresholdLogN 1 1
      rw [Nat.log_pow Nat.one_lt_two]
      exact Nat.le_mul_of_pos_right _ (by omega)⟩

private example :
    ∃ (U V n R w base : ℕ) (h : ValidRegime U V n R 1 1 1 1),
      U ≤ 2 ^ w ∧ V ≤ 2 ^ w ∧
      let s : Memory.State := ⟨fun _ => 0, base + totalSpaceWords h w⟩
      RootForestEnvValid w (layoutTotalBits h) V (canonicalTreeLayout h w base).fe s ∧
      (mkCanonicalLevelDesc (canonicalSchedule h)
        (canonicalLayoutOffsets (canonicalSchedule h)) (canonicalSchedule h).cap 0).FieldsLt
        (descFieldBits (canonicalSchedule h)) ∧
      2 * 2 ^ (canonicalSchedule h).idBits 1 < U ∧
      (canonicalSchedule h).idBits (canonicalSchedule h).depth ≤
        (canonicalSchedule h).idBits 1 := by
  let w := 2 * thresholdLogN 1 1 + 1
  have hL4 : 4 ≤ thresholdLogN 1 1 := ValidRegime.four_le_thresholdLogN 1 1
  have hU_le : 2 ^ (2 * thresholdLogN 1 1) ≤ 2 ^ w :=
    Nat.pow_le_pow_right Nat.two_pos (Nat.le_succ _)
  have hV_le : 2 ≤ 2 ^ w :=
    (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right Nat.two_pos (by omega))
  have h1d : 1 ≤ (canonicalSchedule readyWitnessRegime).depth :=
    Nat.one_le_of_lt (canonicalSchedule readyWitnessRegime).two_le_depth
  refine ⟨2 ^ (2 * thresholdLogN 1 1), 2, 2 ^ thresholdLogN 1 1, 2 ^ thresholdLogN 1 1,
    w, 0, readyWitnessRegime, hU_le, hV_le, ?_, ?_, ?_, ?_⟩
  · exact canonical_rootForestEnvValid readyWitnessRegime hU_le hV_le le_rfl
  · exact canonical_levelDescFieldsLt readyWitnessRegime (Nat.zero_le _)
  · exact two_mul_two_pow_idBits_lt_univ readyWitnessRegime le_rfl h1d
  · exact idBits_anti_of_le (canonicalSchedule readyWitnessRegime) le_rfl h1d le_rfl

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops

end
