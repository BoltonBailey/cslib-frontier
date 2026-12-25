/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready
import CslibFrontier.Tactic.StrideOmega

/-!
# Subtree Indexing Geometry and Layout Disjointness (`SubtreeSample.LoopGeom`)

Pure arithmetic characterization of `TreeSchedule.InSubtree` intervals, primary/alternate seed
slice offsets (`seedLevelBaseOff`, `seedNodeBitOff`, `extractAllSeeds`,
`extractAllSeeds_eq_of_treeMemRep`), offset monotonicity chains, and pairwise disjointness of node
hash-seed slices toward `#5349` ([LiLiangYuZhou2024], Section 5.5, Algorithm 4).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.seedLevelBaseOff`,
  `seedNodeBitOff`, `extractAllSeeds`: destination seed bit offsets (`useAlt` mirrors a Word-RAM
  register flag: `0` selects the primary seed region and nonzero selects the alternate seed region)
  and full-assignment extractor.
* `CanonicalIdBitsBounds`: bundled canonical leaf ID-width, 4-pass radix-digit-width, and
  `2 ^ radBits ≤ 4 * nFloor depth` bounds.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.inSubtree_iff_range`:
  arithmetic characterization of `P.InSubtree ℓ₀ u₀ j v` as the contiguous node interval
  `[subtreeBase P ℓ₀ u₀.val j, subtreeBase P ℓ₀ u₀.val j + subtreeCount P ℓ₀ j)`.
* `extractAllSeeds_eq_of_treeMemRep`: at `useAlt = 0`, `extractAllSeeds` recovers `st.seeds` from
  `TreeMemRep`.
* `seedNodeBitOff_bounds`, `seedNodeBitOff_disjoint`, `seedRegion_le_waitRegion`,
  `workRadixArr_le_forest`, `seedNodeBitOff_add_le_workSubtreeItemsOffOf`,
  `workSubtreeItemsOffOf_add_mul_le_workBucketCntOffOf`: offset monotonicity chains, seed-slice
  containment, seed-to-item and bounded item-to-bucket bounds, and pairwise disjointness of node
  hash-seed slices across all `0 ≤ ℓ ≤ depth`.
* `canonical_idBits_le_descFieldBits`, `canonical_workMax_lt_two_pow_ptrBits`,
  `nHigh_le_workMax`, `branchFactor_le_workBucketCntLen`, `canonical_descFieldBits_bounds`,
  `canonical_ptrBits_bounds`: parameter and bit-width bounds across `TreeSchedule` and
  `ValidRegime`.
* `canonical_idBits_depth_le_one`, `canonical_leaf_radix_workspace`: canonical leaf ID-width,
  4-pass radix-digit/bucket-count bounds, and `workRadix{Arr,Tmp,Cnt}OffOf` containment for any
  `m ≤ workMaxSubtreeItems P`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample

open Cslib.Tactic
open Cslib.WordRAM
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg

/-! ## Section 1: `InSubtree` Arithmetic & Seed Slice Offsets -/

/-- Destination bit offset for the level-`j` seed slice (`useAlt : ℕ` mirrors a Word-RAM register
flag: `0` selects primary `seedBaseOffOf`, nonzero selects alternate `altSeedBaseOffOf`). -/
@[expose] def seedLevelBaseOff (P : TreeSchedule) (useAlt j : ℕ) : ℕ :=
  if useAlt = 0 then seedBaseOffOf P j else altSeedBaseOffOf P j

/-- Destination bit offset for node `(j, u)`'s hash seed (`0 ≤ j ≤ depth`; `useAlt : ℕ` mirrors a
Word-RAM register flag with `0` = primary, nonzero = alternate). -/
@[expose] def seedNodeBitOff (P : TreeSchedule) (useAlt j u : ℕ) : ℕ :=
  seedLevelBaseOff P useAlt j + u * P.nodeHashSeedBits j

/-- Extract a full `P.SeedAssignment` from the primary (`useAlt = 0`) or alternate (`useAlt ≠ 0`)
seed region of memory `mem` at `streamBase`, where `useAlt : ℕ` mirrors a Word-RAM register flag. -/
@[expose] noncomputable def extractAllSeeds (P : TreeSchedule)
    (useAlt streamBase n_clmul w : ℕ) (mem : ℕ → ℕ) : P.SeedAssignment where
  seed ℓ _ u :=
    extractNodeSeed P ℓ streamBase (seedNodeBitOff P useAlt ℓ u.val) n_clmul w mem

/-- At `useAlt = 0`, `extractAllSeeds` recovers `st.seeds` from any `TreeMemRep` memory `mem`. -/
theorem extractAllSeeds_eq_of_treeMemRep {U V n R p_min q_min p_max q_max w base : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st : (canonicalSchedule h).TreeState} {padCard : ℕ} {mem : ℕ → ℕ}
    (hrep : TreeMemRep h w base scheme st padCard mem) :
    extractAllSeeds (canonicalSchedule h) 0 (canonicalTreeLayout h w base).mm.streamBase
      (canonicalSchedule h).cap w mem = st.seeds := by
  ext ℓ hℓ u
  by_cases h0 : ℓ = 0
  · subst h0
    have hu : u = ⟨0, (canonicalSchedule h).numNodes_pos 0⟩ :=
      Fin.ext (Nat.lt_one_iff.mp (u.isLt.trans_eq (canonicalSchedule h).numNodes_zero))
    subst hu
    dsimp only [extractAllSeeds, seedNodeBitOff, seedLevelBaseOff]
    rw [ite_eq_left rfl, zero_mul, add_zero]
    exact hrep.topSeedRep.symm
  · dsimp only [extractAllSeeds, seedNodeBitOff, seedLevelBaseOff]
    rw [ite_eq_left rfl]
    exact (hrep.nodeSeedsRep ℓ (Nat.pos_of_ne_zero h0) hℓ u).symm

/-- Arithmetic characterization of `P.InSubtree ℓ₀ u₀ j v` as the contiguous node-index range
`[subtreeBase P ℓ₀ u₀.val j, subtreeBase P ℓ₀ u₀.val j + subtreeCount P ℓ₀ j)`. -/
theorem inSubtree_iff_range (P : TreeSchedule) {ℓ₀ j : ℕ} (u₀ : Fin (P.numNodes ℓ₀))
    (v : Fin (P.numNodes j)) :
    P.InSubtree ℓ₀ u₀ j v ↔
      ℓ₀ ≤ j ∧
      subtreeBase P ℓ₀ u₀.val j ≤ v.val ∧
      v.val < subtreeBase P ℓ₀ u₀.val j + subtreeCount P ℓ₀ j := by
  have heqv (h : ℓ₀ ≤ j) : P.ancestorAt h v = u₀ ↔
      u₀.val * subtreeCount P ℓ₀ j ≤ v.val ∧
      v.val < u₀.val * subtreeCount P ℓ₀ j + subtreeCount P ℓ₀ j := by
    have hcpos : 0 < subtreeCount P ℓ₀ j := Nat.two_pow_pos _
    rw [Fin.ext_iff, P.ancestorAt_val h v]
    change v.val / subtreeCount P ℓ₀ j = u₀.val ↔ _
    rw [Nat.div_eq_iff hcpos]
    exact and_congr_right fun _ => by omega
  dsimp only [TreeSchedule.InSubtree, subtreeBase]
  exact ⟨fun ⟨h, ha⟩ => ⟨h, (heqv h).mp ha⟩,
    fun ⟨h, hlo, hhi⟩ => ⟨h, (heqv h).mpr ⟨hlo, hhi⟩⟩⟩

/-- Total floor capacity across a subtree (`subtreeCount P ℓ₀ j * P.nFloor j`) is bounded by
`P.nFloor ℓ₀`. -/
theorem subtreeCount_mul_nFloor_le (P : TreeSchedule) {ℓ₀ j : ℕ}
    (hℓ₀ : ℓ₀ ≤ j) (hjd : j ≤ P.depth) :
    subtreeCount P ℓ₀ j * P.nFloor j ≤ P.nFloor ℓ₀ := by
  have hmul : P.numNodes ℓ₀ * (subtreeCount P ℓ₀ j * P.nFloor j) ≤ P.numNodes ℓ₀ * P.nFloor ℓ₀ := by
    dsimp only [subtreeCount]
    rw [← Nat.mul_assoc, ← numNodes_eq_mul_two_pow_cumBranchFrom P hℓ₀]
    exact P.numNodes_mul_nFloor_antitone hℓ₀ hjd
  exact Nat.le_of_mul_le_mul_left hmul (P.numNodes_pos ℓ₀)

/-! ## Section 2: Seed & Workspace Region Containment and Disjointness -/

/-- Bit-range containment for each level-`ℓ` node seed (`0 ≤ ℓ ≤ depth`) within its primary or
alternate seed region. -/
theorem seedNodeBitOff_bounds (P : TreeSchedule) (useAlt : ℕ) {ℓ : ℕ} (hℓ : ℓ ≤ P.depth)
    (u : ℕ) (hu : u < P.numNodes ℓ) :
    (if useAlt = 0 then seedRegionOffOf P else altSeedRegionOffOf P) ≤
      seedNodeBitOff P useAlt ℓ u ∧
    seedNodeBitOff P useAlt ℓ u + P.nodeHashSeedBits ℓ ≤
      (if useAlt = 0 then altSeedRegionOffOf P else waitRegionOffOf P) := by
  obtain ⟨hA, hB⟩ := seedBaseOffOf_add_nodeHashSeedBits_le P hℓ hu
  by_cases ha : useAlt = 0
  · dsimp only [seedNodeBitOff, seedLevelBaseOff, seedBaseOffOf] at hA ⊢
    simp only [ha, ↓reduceIte]
    exact ⟨Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _), hA⟩
  · dsimp only [seedNodeBitOff, seedLevelBaseOff, altSeedBaseOffOf] at hB ⊢
    simp only [ha, ↓reduceIte]
    exact ⟨Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _), hB⟩

/-- Pairwise disjointness of node hash-seed bit intervals for distinct `(ℓ, u)` pairs at
`0 ≤ ℓ ≤ depth`. -/
theorem seedNodeBitOff_disjoint (P : TreeSchedule) (useAlt : ℕ)
    {ℓ₁ ℓ₂ : ℕ} (hℓ₁ : ℓ₁ ≤ P.depth) (hℓ₂ : ℓ₂ ≤ P.depth)
    {u₁ u₂ : ℕ} (hu₁ : u₁ < P.numNodes ℓ₁) (hu₂ : u₂ < P.numNodes ℓ₂)
    (hne : (ℓ₁, u₁) ≠ (ℓ₂, u₂)) :
    seedNodeBitOff P useAlt ℓ₁ u₁ + P.nodeHashSeedBits ℓ₁ ≤ seedNodeBitOff P useAlt ℓ₂ u₂ ∨
    seedNodeBitOff P useAlt ℓ₂ u₂ + P.nodeHashSeedBits ℓ₂ ≤ seedNodeBitOff P useAlt ℓ₁ u₁ := by
  have hmono : ∀ {a b : ℕ}, a < b → b ≤ P.depth → ∀ (ua : ℕ), ua < P.numNodes a →
      ∀ (ub : ℕ), seedNodeBitOff P useAlt a ua + P.nodeHashSeedBits a ≤
        seedNodeBitOff P useAlt b ub := by
    intro a b hab hb ua hua ub
    have hsl := levelSeedSliceBits_eq P (by omega : a ≤ P.depth)
    have hsum : ∑ j ∈ Finset.range a, levelSeedSliceBits P j + levelSeedSliceBits P a ≤
        ∑ j ∈ Finset.range b, levelSeedSliceBits P j := by
      rw [← Finset.sum_range_succ]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono hab)
    have hm : ua * P.nodeHashSeedBits a + P.nodeHashSeedBits a ≤
        P.numNodes a * P.nodeHashSeedBits a :=
      StrideOmega.mul_add_le_of_lt hua
    dsimp only [seedNodeBitOff, seedLevelBaseOff]
    split_ifs <;> dsimp only [seedBaseOffOf, altSeedBaseOffOf] <;> omega
  rcases lt_trichotomy ℓ₁ ℓ₂ with hlt | rfl | hgt
  · exact Or.inl (hmono hlt hℓ₂ u₁ hu₁ u₂)
  · have hne_u : u₁ ≠ u₂ := fun h => hne (by rw [h])
    dsimp only [seedNodeBitOff]
    rcases lt_or_gt_of_ne hne_u with h | h
    · left
      have hm := StrideOmega.mul_add_le_of_lt (s := P.nodeHashSeedBits ℓ₁) h
      omega
    · right
      have hm := StrideOmega.mul_add_le_of_lt (s := P.nodeHashSeedBits ℓ₁) h
      omega
  · exact Or.inr (hmono hgt hℓ₁ u₂ hu₂ u₁)

/-- Monotonicity chain across descriptor, seed, alternate seed, waiting-list, and workspace
bitstream regions. -/
theorem seedRegion_le_waitRegion (P : TreeSchedule) :
    descBaseOffOf P + (P.depth + 1) * (24 * descFieldBits P) ≤ seedRegionOffOf P ∧
    seedRegionOffOf P ≤ altSeedRegionOffOf P ∧
    altSeedRegionOffOf P ≤ waitRegionOffOf P ∧
    waitRegionOffOf P ≤ workRadixArrOffOf P := by
  dsimp only [seedRegionOffOf, altSeedRegionOffOf, waitRegionOffOf, dfsTabOffOf, dfsScratchOffOf,
    workRadixArrOffOf, workPathOffOf, workTmpHdrOffOf, leafSpillHdrBaseOffOf,
    leafSub2BaseOffOf, sub3BaseOffOf, metaRegionOffOf]
  omega

/-- Monotonicity across workspace scratch sub-regions up to `forestBitOffOf P`. -/
theorem workRadixArr_le_forest (P : TreeSchedule) :
    workRadixArrOffOf P ≤ workRadixTmpOffOf P ∧
    workRadixTmpOffOf P ≤ workRadixCntOffOf P ∧
    workRootPrefOffOf P ≤ forestBitOffOf P := by
  dsimp only [forestBitOffOf, workRKeysOffOf, workRootOverflowSlotsOffOf,
    workRootOverflowCntOffOf, workBridgeSeedOffOf, workRootPrefOffOf, workBucketCntOffOf,
    workSubtreeItemsOffOf, workRadixCntOffOf, workRadixTmpOffOf]
  omega

/-- Every level-`ℓ` node hash-seed slice (`0 ≤ ℓ ≤ depth`) in either seed region ends at or before
`workSubtreeItemsOffOf P`. -/
theorem seedNodeBitOff_add_le_workSubtreeItemsOffOf (P : TreeSchedule) (useAlt : ℕ) {ℓ : ℕ}
    (hℓ : ℓ ≤ P.depth) {u : ℕ} (hu : u < P.numNodes ℓ) :
    seedNodeBitOff P useAlt ℓ u + P.nodeHashSeedBits ℓ ≤ workSubtreeItemsOffOf P := by
  obtain ⟨-, -, haw, hwa⟩ := seedRegion_le_waitRegion P
  obtain ⟨hat, htc, -⟩ := workRadixArr_le_forest P
  have hci : workRadixCntOffOf P ≤ workSubtreeItemsOffOf P := Nat.le_add_right _ _
  have hsb := (seedNodeBitOff_bounds P useAlt hℓ u hu).2
  split_ifs at hsb <;> omega

/-- Any prefix of `m ≤ workMaxSubtreeItems P` packed subtree-item slots (stride
`6 * descFieldBits P + 1`) ends at or before `workBucketCntOffOf P`. -/
theorem workSubtreeItemsOffOf_add_mul_le_workBucketCntOffOf (P : TreeSchedule) {m : ℕ}
    (hm : m ≤ workMaxSubtreeItems P) :
    workSubtreeItemsOffOf P + m * (6 * descFieldBits P + 1) ≤ workBucketCntOffOf P := by
  dsimp only [workBucketCntOffOf]
  stride_omega

/-! ## Section 3: `TreeSchedule` & Canonical Bit-Width Bounds -/

/-- Per-level ID universe `2 * 2 ^ idBits ℓ < U` and width fit `idBits ℓ ≤ descFieldBits`
for all `1 ≤ ℓ ≤ depth`. -/
theorem canonical_idBits_le_descFieldBits {U V n R p_min q_min p_max q_max ℓ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ (canonicalSchedule h).depth) :
    2 * 2 ^ (canonicalSchedule h).idBits ℓ < U ∧
    (canonicalSchedule h).idBits ℓ ≤ descFieldBits (canonicalSchedule h) := by
  let P := canonicalSchedule h
  have h2u : 2 * 2 ^ P.idBits ℓ < U := Ops.two_mul_two_pow_idBits_lt_univ h h1 hℓ
  have huniv : P.univ = U := canonicalSchedule_univ h
  have hU_pow : U ≤ 2 ^ descFieldBits P := by
    dsimp only [descFieldBits]
    rw [huniv]
    exact Nat.le_pow_clog Nat.one_lt_two U
  have hpow : 2 ^ P.idBits ℓ ≤ 2 ^ descFieldBits P := by omega
  exact ⟨h2u, (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp hpow⟩

/-- Per-edge quotient remainder width `remBits ℓ ≤ descFieldBits` for `1 ≤ ℓ < depth`. -/
theorem canonical_remBits_le_descFieldBits {U V n R p_min q_min p_max q_max ℓ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (h1 : 1 ≤ ℓ) (hℓ : ℓ < (canonicalSchedule h).depth) :
    (canonicalSchedule h).remBits ℓ ≤ descFieldBits (canonicalSchedule h) := by
  have hst := (canonicalSchedule h).idBits_step_le ℓ h1 hℓ
  have hd : (canonicalSchedule h).idBits ℓ ≤ descFieldBits (canonicalSchedule h) :=
    (canonical_idBits_le_descFieldBits h h1 hℓ.le).2
  dsimp only [TreeSchedule.remBits]
  omega

/-- `workMaxSubtreeItems` fits strictly inside `ptrBitsOf`-bit pointers across `ValidRegime`. -/
theorem canonical_workMax_lt_two_pow_ptrBits {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    workMaxSubtreeItems (canonicalSchedule h) < 2 ^ ptrBitsOf (canonicalSchedule h) := by
  let P := canonicalSchedule h
  have h6d : 6 * P.delta 1 ≤ P.nFloor 1 :=
    canonicalSchedule_six_mul_delta_le_nFloor h (Nat.one_le_of_lt P.two_le_depth)
  have hnh1 := P.nHigh_one
  have hwm : workMaxSubtreeItems P ≤ 2 * P.nFloor 1 := by
    dsimp only [workMaxSubtreeItems]
    omega
  have hb0 : 2 ≤ 2 ^ P.branchBits 0 := by
    have hpos := P.branchBits_pos 0 (Nat.zero_lt_two.trans_le P.two_le_depth)
    exact (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right Nat.two_pos hpos)
  have hwm_cap : workMaxSubtreeItems P ≤ P.cap := calc
    workMaxSubtreeItems P ≤ 2 * P.nFloor 1 := hwm
    _ ≤ 2 ^ P.branchBits 0 * P.nFloor 1 := Nat.mul_le_mul_right _ hb0
    _ ≤ P.nFloor 0 := P.nFloor_step_le 0 (Nat.zero_lt_two.trans_le P.two_le_depth)
    _ = P.cap := P.nFloor_zero
  have hpow : P.cap + 2 ≤ 2 ^ ptrBitsOf P := by
    dsimp only [ptrBitsOf]
    exact Nat.le_pow_clog Nat.one_lt_two _
  exact hwm_cap.trans_lt (by omega : P.cap < 2 ^ ptrBitsOf P)

/-- Level-`ℓ` upper threshold `nHigh ℓ` (`1 ≤ ℓ ≤ P.depth`) is bounded by
`workMaxSubtreeItems P`. -/
theorem nHigh_le_workMax (P : TreeSchedule) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth) :
    P.nHigh ℓ ≤ workMaxSubtreeItems P := by
  rcases Nat.eq_or_lt_of_le h1 with rfl | hgt
  · dsimp only [workMaxSubtreeItems]
    omega
  · have hnh := P.nHigh_le_two_mul_nFloor hℓ
    have hnf2 : 2 * P.nFloor ℓ ≤ P.nFloor 1 := by
      have hbb : 1 ≤ P.branchBits 1 := P.branchBits_pos 1 (by omega : 1 < P.depth)
      have hcb_ge : P.cumBranchBits 2 ≤ P.cumBranchBits ℓ := P.cumBranchBits_mono (by omega)
      have hcb2 : P.cumBranchBits 2 = P.cumBranchBits 1 + P.branchBits 1 := rfl
      have hpos : 2 ≤ subtreeCount P 1 ℓ := by
        dsimp only [subtreeCount, cumBranchFrom]
        exact (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right Nat.two_pos (by omega))
      calc 2 * P.nFloor ℓ ≤ subtreeCount P 1 ℓ * P.nFloor ℓ := Nat.mul_le_mul_right _ hpos
        _ ≤ P.nFloor 1 := subtreeCount_mul_nFloor_le P h1 hℓ
    have hnh1 := P.nHigh_one
    have hwm_def : workMaxSubtreeItems P = P.nHigh 1 + 2 * P.delta 1 := rfl
    omega

/-- Branch factor `2 ^ branchBits ℓ` (`ℓ < P.depth`) fits inside `workBucketCntLenOf P`. -/
theorem branchFactor_le_workBucketCntLen (P : TreeSchedule) {ℓ : ℕ} (hℓ : ℓ < P.depth) :
    2 ^ P.branchBits ℓ ≤ workBucketCntLenOf P := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | h1
  · have hnum : 2 ^ P.branchBits 0 = P.numNodes 1 := by
      dsimp only [TreeSchedule.numNodes]
      rw [show P.cumBranchBits 1 = P.branchBits 0 from Nat.zero_add _]
    exact hnum.le.trans (le_max_left (P.numNodes 1) (workMaxSubtreeItems P))
  · have hstep := P.nFloor_step_le ℓ hℓ
    have hnf1 : 1 ≤ P.nFloor (ℓ + 1) := P.nFloor_pos (ℓ + 1) hℓ
    have hle_nf : 2 ^ P.branchBits ℓ ≤ P.nFloor ℓ :=
      (Nat.le_mul_of_pos_right _ hnf1).trans hstep
    have hle_1 : P.nFloor ℓ ≤ P.nFloor 1 := P.nFloor_antitone h1 hℓ.le
    have hnh1 := P.nHigh_one
    have hwm_def : workMaxSubtreeItems P = P.nHigh 1 + 2 * P.delta 1 := rfl
    calc 2 ^ P.branchBits ℓ ≤ P.nFloor 1 := hle_nf.trans hle_1
      _ ≤ workMaxSubtreeItems P := by omega
      _ ≤ workBucketCntLenOf P := le_max_right _ _

/-- `1 ≤ descFieldBits P ≤ w` whenever `U ≤ 2 ^ w`. -/
theorem canonical_descFieldBits_bounds {U V n R p_min q_min p_max q_max w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w) :
    1 ≤ descFieldBits (canonicalSchedule h) ∧ descFieldBits (canonicalSchedule h) ≤ w := by
  have hU1 : 1 < U := by
    have := h.two_le_n
    have := h.two_mul_n_le_univ
    omega
  have huniv : (canonicalSchedule h).univ = U := canonicalSchedule_univ h
  dsimp only [descFieldBits]
  rw [huniv]
  exact ⟨(Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by simpa only [pow_one] using hU1),
    Nat.clog_le_of_le_pow hU⟩

/-- `1 ≤ ptrBitsOf P ≤ w` whenever `U ≤ 2 ^ w`. -/
theorem canonical_ptrBits_bounds {U V n R p_min q_min p_max q_max w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w) :
    1 ≤ ptrBitsOf (canonicalSchedule h) ∧ ptrBitsOf (canonicalSchedule h) ≤ w := by
  have hU_n := h.two_mul_n_le_univ
  have hn := h.two_le_n
  have hcap : (canonicalSchedule h).cap = n := canonicalSchedule_cap h
  dsimp only [ptrBitsOf]
  rw [hcap]
  exact ⟨(Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by omega),
    Nat.clog_le_of_le_pow (by omega)⟩

/-- Bundled canonical leaf ID-width and 4-pass radix-digit bounds for `canonicalSchedule h`. -/
structure CanonicalIdBitsBounds {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) : Prop where
  /-- Leaf compressed-ID width is at most the level-1 ID width. -/
  idBits_le : (canonicalSchedule h).idBits (canonicalSchedule h).depth ≤
    (canonicalSchedule h).idBits 1
  /-- Leaf 4-pass radix digit width is at most `maxRadBitsOf`. -/
  radBits_le : ((canonicalSchedule h).idBits (canonicalSchedule h).depth + 3) / 4 ≤
    maxRadBitsOf (canonicalSchedule h)
  /-- Leaf radix bucket count is at most `4 * nFloor depth`. -/
  two_pow_radBits_le : 2 ^ (((canonicalSchedule h).idBits (canonicalSchedule h).depth + 3) / 4) ≤
    4 * (canonicalSchedule h).nFloor (canonicalSchedule h).depth

/-- Canonical leaf ID-width, radix-digit-width, and bucket-count bounds for
`canonicalSchedule h`. -/
theorem canonical_idBits_depth_le_one {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    CanonicalIdBitsBounds h := by
  let P := canonicalSchedule h
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  have hid_le : P.idBits P.depth ≤ P.idBits 1 := Ops.idBits_anti_of_le P le_rfl h1d le_rfl
  have hrad_le : (P.idBits P.depth + 3) / 4 ≤ maxRadBitsOf P := by
    dsimp only [maxRadBitsOf]
    omega
  have hnf6 : 6 ≤ P.nFloor P.depth :=
    (canonicalSchedule_concentrationReady h).six_le_nFloor P.depth le_rfl
  set c := Nat.clog 2 (2 * max (P.nFloor P.depth) 1)
  have hrad_eq : (P.idBits P.depth + 3) / 4 = c := by
    rw [canonicalSchedule_idBits_eq h P.depth]
    dsimp only [idBits]
    rw [← canonicalSchedule_nFloor_eq h P.depth]
    change (4 * c + 3) / 4 = c
    omega
  have h2c : 2 ^ c ≤ 4 * P.nFloor P.depth := by
    have hpow : 2 ^ c ≤ 2 * (2 * max (P.nFloor P.depth) 1) :=
      Nat.pow_clog_le_mul Nat.one_lt_two (by omega)
    rw [max_eq_left (by omega : 1 ≤ P.nFloor P.depth)] at hpow
    omega
  exact ⟨hid_le, hrad_le, hrad_eq ▸ h2c⟩

/-- Canonical leaf 4-pass radix-sort workspace bounds for any `m ≤ workMaxSubtreeItems P`: four
radix digits cover `P.idBits P.depth`, the `m`-pair primary and ping-pong arrays fit before
`workRadixTmpOffOf` and `workRadixCntOffOf`, and the bucket-counter array ends at or before
`workSubtreeItemsOffOf`. -/
theorem canonical_leaf_radix_workspace {U V n R p_min q_min p_max q_max m : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hm : m ≤ workMaxSubtreeItems (canonicalSchedule h)) :
    let P := canonicalSchedule h
    let idB := P.idBits P.depth
    let pb := ptrBitsOf P
    let radB := (idB + 3) / 4
    idB ≤ 4 * radB ∧
    workRadixArrOffOf P + m * (idB + pb) ≤ workRadixTmpOffOf P ∧
    workRadixTmpOffOf P + m * (idB + pb) ≤ workRadixCntOffOf P ∧
    workRadixCntOffOf P + 2 ^ radB * pb ≤ workSubtreeItemsOffOf P := by
  dsimp only
  let P := canonicalSchedule h
  have hidb := canonical_idBits_depth_le_one h
  have hpair : m * (P.idBits P.depth + ptrBitsOf P) ≤
      workMaxSubtreeItems P * (P.idBits 1 + ptrBitsOf P) :=
    Nat.mul_le_mul hm (Nat.add_le_add_right hidb.idBits_le _)
  exact ⟨by omega, Nat.add_le_add_left hpair _, Nat.add_le_add_left hpair _,
    Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Nat.two_pos hidb.radBits_le)) _⟩

/-! ## Section 4: Non-Vacuity Witness -/

private example :
    ∃ (U V n R w : ℕ) (h : ValidRegime U V n R 1 1 1 1),
      let P := canonicalSchedule h
      U ≤ 2 ^ w ∧
      1 ≤ descFieldBits P ∧ descFieldBits P ≤ w ∧
      1 ≤ ptrBitsOf P ∧ ptrBitsOf P ≤ w ∧
      forestBitOffOf P < layoutTotalBits h ∧
      workMaxSubtreeItems P < 2 ^ ptrBitsOf P ∧
      P.nHigh 1 ≤ workMaxSubtreeItems P ∧
      2 ^ P.branchBits 0 ≤ workBucketCntLenOf P ∧
      2 ^ P.branchBits 1 ≤ workBucketCntLenOf P ∧
      seedNodeBitOff P 0 0 0 + P.nodeHashSeedBits 0 ≤ altSeedRegionOffOf P ∧
      P.InSubtree 1 ⟨0, P.numNodes_pos 1⟩ 1 ⟨0, P.numNodes_pos 1⟩ := by
  let L := thresholdLogN 1 1
  let w := 2 * L
  have hL4 : 4 ≤ L := ValidRegime.four_le_thresholdLogN 1 1
  have hU_eq : (2 ^ L) ^ (1 + 1) = (2 ^ (2 * L)) ^ 1 :=
    (Nat.pow_mul 2 L 2).symm.trans
      ((congrArg (2 ^ ·) (Nat.mul_comm L 2)).trans (pow_one (2 ^ (2 * L))).symm)
  have h : ValidRegime (2 ^ (2 * L)) 2 (2 ^ L) (2 ^ L) 1 1 1 1 :=
    ⟨le_rfl, le_rfl, le_rfl, by decide, le_rfl, hU_eq.le, hU_eq.symm.le, Nat.two_pow_pos L,
      le_rfl, by
        rw [Nat.log_pow Nat.one_lt_two L]
        exact Nat.le_mul_of_pos_right _ (by omega)⟩
  let P := canonicalSchedule h
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  refine ⟨2 ^ (2 * L), 2, 2 ^ L, 2 ^ L, w, h, le_rfl,
    (canonical_descFieldBits_bounds h le_rfl).1, (canonical_descFieldBits_bounds h le_rfl).2,
    (canonical_ptrBits_bounds h le_rfl).1, (canonical_ptrBits_bounds h le_rfl).2,
    forestBitOff_lt_layoutTotalBits h, canonical_workMax_lt_two_pow_ptrBits h,
    nHigh_le_workMax P le_rfl h1d,
    branchFactor_le_workBucketCntLen P (Nat.lt_of_lt_of_le (by decide : 0 < 2) P.two_le_depth),
    branchFactor_le_workBucketCntLen P P.two_le_depth,
    (seedNodeBitOff_bounds P 0 (Nat.zero_le _) 0 (P.numNodes_pos 0)).2,
    (inSubtree_iff_range P ⟨0, _⟩ ⟨0, _⟩).mpr ?_⟩
  exact ⟨le_rfl,
    by
      dsimp only [subtreeBase]
      omega,
    by
      dsimp only [subtreeBase]
      exact Nat.add_pos_right _ (Nat.two_pow_pos _)⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample
