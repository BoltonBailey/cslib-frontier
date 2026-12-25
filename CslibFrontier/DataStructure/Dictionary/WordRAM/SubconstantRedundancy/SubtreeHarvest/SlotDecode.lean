/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm.SlotDecode
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Frame
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.NodeEnv
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Query
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.LoopGeom
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.UpdateOps.Frame
import CslibFrontier.Foundations.Data.Nat.Power
import CslibFrontier.Tactic.StrideOmega

/-!
# Canonical Slot-Code Decoding and Value-Split Bounds (`SubtreeHarvest.SlotDecode`)

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Section 5.5, Algorithm 4). Bridges the unified canonical bitstream layout (`Layout`) and the
compact subtree slot-code decoder (`ValPerm.SlotDecode`) for subtree harvesting and in-place value
permutation during rehashing:

1. **Low/high value split (`valLowBitsOf`)**: splits each value `val < V` into
   `L_v = min ⌈log₂ V⌉ M_sp` low bits (stored in physical root, inner, and leaf slots) and high
   bits `val >>> L_v < 2 ^ descFieldBits P` (carried in a single descriptor-width field with no
   extra `V`-bit workspace).
2. **Canonical arithmetic bounds**: proves `P.idBits 1 ≤ ptrBitsOf P`,
   `2 * workMaxSubtreeItems P ≤ P.numNodes 1`, `2 * P.delta ℓ₀ * P.depth ≤ P.nFloor ℓ₀`, and
   `(P.depth - ℓ₀ + 1) * P.nFloor ℓ₀ ≤ 2 * ∑ j ∈ Icc ℓ₀ P.depth, subtreeCount P ℓ₀ j * P.nFloor j`
   across `ValidRegime`.
3. **Canonical `SlotDecodeCfg` builder and layout certificate**: defines
   `mkCanonicalSlotDecodeCfg`, the compact `27`-word input `BuildSlotDecodeInput` (projected from
   `TreeLayout` via `BuildSlotDecodeInput.ofLayout`, omitting unused fields such as `univ` and
   `valBound`), the read-only `48`-cost builder `buildSlotDecodeCfgGenProg` (reusing
   `DfsLevelDesc.readLevelDescGenProg` and `RootStorage.mkRootPoolEnvGenProg`), its
   `Realizes .exact` and `Memory.FramedTriple` specs, and `canonical_slotDecodeLayout`.
4. **Active slot-code validity and disjointness**: derives `PoolSlotValid` from `RootPoolRep`
   (paired with `RootPool.poolSlotOf_spec`), proves the `P.idBits ℓ₀ / 4`-bit component bounds
   (`SlotCodePartsLt`), defines `ExtTabValid` and `CanonicalActiveCode`, and proves that every
   canonical active code satisfies `ValidActiveSlotCode` inside
   `[forestBitOffOf P, layoutTotalBits h - valLowBitsOf h)` and that distinct active codes decode
   to ordered-disjoint `valLowBitsOf h`-bit slices.

## Main definitions

* `SubtreeHarvest.valLowBitsOf`: low value bit width `min ⌈log₂ V⌉ M_sp` stored in physical slots
  during in-place permutation.
* `SubtreeHarvest.mkCanonicalSlotDecodeCfg`: canonical `SlotDecodeCfg` for a subtree `(ℓ₀, u₀)`
  under level-1 root `rootU1`.
* `SubtreeHarvest.BuildSlotDecodeInput`, `SubtreeHarvest.encBuildSlotDecodeInput`,
  `SubtreeHarvest.BuildSlotDecodeInput.ofLayout`: compact `27`-word input record, faithful register
  encoding, and projection from `TreeLayout`.
* `SubtreeHarvest.buildSlotDecodeCfgGenProg`, `SubtreeHarvest.BuildSlotDecodeCfgPre`:
  parameter-free read-only `SlotDecodeCfg` builder and its safety precondition.
* `SubtreeHarvest.SlotCodePartsLt`, `SubtreeHarvest.ExtTabValid`,
  `SubtreeHarvest.CanonicalActiveCode`: per-component width-bound bundle, external strict-ancestor
  slot-table invariant, and active compact slot-code classification.

## Main results

* `valLowBitsOf_le`, `valLowBitsOf_le_w`, `val_high_lt_descFieldBits`: upper bounds on
  `valLowBitsOf` and descriptor-width fit of the remaining high bits `val >>> valLowBitsOf h`.
* `canonical_idBits_one_le_ptrBits`, `canonical_two_mul_workMax_le_numNodes_one`,
  `canonical_two_delta_mul_depth_le_nFloor`, `canonical_levels_mul_nFloor_le_two_sum`: canonical
  schedule, workspace, and subtree-capacity bounds across `ValidRegime`.
* `realizes_buildSlotDecodeCfgGen`, `buildSlotDecodeCfg_canonical_spec`,
  `canonical_extTab_end_le_forest`, `canonical_slotDecodeLayout`: `Realizes .exact` (`work = 0`),
  canonical `Memory.FramedTriple` (`cost ≤ 48`, read-only `∅`), external-table pre-forest
  containment, and `SlotDecodeLayout` certificate.
* `poolSlotValid_of_rep`, `decodePoolSlotOff_lowBits_of_rep`,
  `canonical_slotCode_parts_lt_shiftBits`, `canonical_extBound_le_workMax`,
  `ExtTabValid.len_le_cap`, `leafSlot_bounds`, `validActiveSlotCode_and_bounds_of_canonical`,
  `decodeSlotOff_disj_of_canonical_ne`: root-pool slot validity and low-bit readback at
  `decodePoolSlotOff`, component-width bounds, external-table capacity bounds, leaf-slot index and
  prefix bounds, active-code validity and range containment, and pairwise ordered disjointness of
  decoded `valLowBitsOf h`-bit slices.
* `exists_canonical_desc_witness`: closed existence witness at `U = V = 2 ^ (2 * L)` with
  `4 ≤ depth`, `1 ≤ valLowBitsOf h`, full-layout frontier, `Memory.WellFormed`, populated
  `LevelDescTableRep`, and zeroed post-forest bitstream.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeHarvest

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.UpdateOps
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm
open Cslib.Tactic

/-! ## Section 1: Low/High Value Split (`valLowBitsOf`) -/

/-- Number of low value bits `L_v = min ⌈log₂ V⌉ M_sp` stored in physical root, inner, and leaf
slots during in-place value permutation. For every `val < V`, the remaining high part
`val >>> L_v` is `0` when `⌈log₂ V⌉ ≤ M_sp` and strictly below
`2 * leafN P < U ≤ 2 ^ descFieldBits P` otherwise (see `val_high_lt_descFieldBits`). -/
@[expose] def valLowBitsOf {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) : ℕ :=
  let P := canonicalSchedule h
  min (Nat.clog 2 P.valBound) (Spillover.memBits (leafX P) (leafN P))

/-- `valLowBitsOf h` is at most the full value bit width `⌈log₂ P.valBound⌉` and at most the leaf
spillover slot width `Spillover.memBits (leafX P) (leafN P)`. -/
theorem valLowBitsOf_le {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    let P := canonicalSchedule h
    valLowBitsOf h ≤ Nat.clog 2 P.valBound ∧
      valLowBitsOf h ≤ Spillover.memBits (leafX P) (leafN P) :=
  ⟨Nat.min_le_left _ _, Nat.min_le_right _ _⟩

/-- `valLowBitsOf h ≤ w` whenever `V ≤ 2 ^ w`. -/
theorem valLowBitsOf_le_w {U V n R p_min q_min p_max q_max w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hV : V ≤ 2 ^ w) :
    valLowBitsOf h ≤ w := by
  refine (valLowBitsOf_le h).1.trans ?_
  rw [canonicalSchedule_valBound h]
  exact Nat.clog_le_of_le_pow hV

private theorem leafN_le_nFloor (P : TreeSchedule) : leafN P ≤ P.nFloor P.depth := by
  rw [leafN, TreeSchedule.nLow,
    ite_eq_right (Nat.ne_of_gt (Nat.zero_lt_two.trans_le P.two_le_depth))]
  exact Nat.sub_le _ _

private theorem two_mul_leafN_lt_univ {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    2 * leafN (canonicalSchedule h) < U := by
  let P := canonicalSchedule h
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  have hnl_id : leafN P ≤ 2 ^ P.idBits P.depth :=
    (leafN_le_nFloor P).trans
      ((Nat.le_add_right _ _).trans (P.nHigh_le_two_pow_idBits P.depth h1d le_rfl))
  exact (Nat.mul_le_mul_left 2 hnl_id).trans_lt (two_mul_two_pow_idBits_lt_univ h h1d le_rfl)

/-- Every value `val < V` has high part `val >>> valLowBitsOf h < 2 ^ descFieldBits P`, so it fits
in a single `descFieldBits P`-bit item-buffer field uniformly across all `1 ≤ V`. -/
theorem val_high_lt_descFieldBits {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) {val : ℕ} (hval : val < V) :
    val >>> valLowBitsOf h < 2 ^ descFieldBits (canonicalSchedule h) := by
  let P := canonicalSchedule h
  have hvb : P.valBound = V := canonicalSchedule_valBound h
  rw [Nat.shiftRight_eq_div_pow]
  by_cases hle : Nat.clog 2 P.valBound ≤ Spillover.memBits (leafX P) (leafN P)
  · have hv_pow : val < 2 ^ Nat.clog 2 P.valBound :=
      (hval.trans_eq hvb.symm).trans_le (Nat.le_pow_clog Nat.one_lt_two P.valBound)
    rw [show valLowBitsOf h = Nat.clog 2 P.valBound from Nat.min_eq_left hle,
      Nat.div_eq_of_lt hv_pow]
    exact Nat.two_pow_pos _
  · rw [show valLowBitsOf h = Spillover.memBits (leafX P) (leafN P) from
      Nat.min_eq_right (Nat.le_of_not_le hle), Spillover.memBits_eq_log_div]
    set m := Nat.log 2 (leafX P / leafN P)
    have hlx_lt : leafX P < 2 ^ (m + 1) * leafN P :=
      (Nat.div_lt_iff_lt_mul (P.nLow_pos le_rfl)).mp (Nat.lt_pow_succ_log_self Nat.one_lt_two _)
    have hval_lx : val < leafX P :=
      (hval.trans_eq hvb.symm).trans_le (Nat.le_mul_of_pos_left _ (P.quotUniv_pos P.depth))
    have hdiv : val / 2 ^ m < 2 * leafN P :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos m)).mpr <|
        (hval_lx.trans hlx_lt).trans_eq (by rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm (2 ^ m)])
    have hU_pow : U ≤ 2 ^ descFieldBits P :=
      (canonicalSchedule_univ h).symm.le.trans (Nat.le_pow_clog Nat.one_lt_two P.univ)
    exact (hdiv.trans (two_mul_leafN_lt_univ h)).trans_le hU_pow

/-! ## Section 2: Canonical Arithmetic Bounds -/

private theorem levelOne_scale_bounds {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    let P := canonicalSchedule h
    let s₁ := Nat.log 2 U
    0 < s₁ ∧ P.nFloor 1 < 2 * s₁ ^ 9 ∧ n < 2 * P.numNodes 1 * s₁ ^ 9 ∧
      (4 * s₁) ^ 36 ≤ n := by
  intro P s₁
  set r := redundancyRatio n R
  set k := treeDepth U r
  set L := Nat.log 2 n
  have h1k : 1 < k := two_le_treeDepth U r
  obtain ⟨hT_pos, hT_le⟩ := canonical_target_bounds h
  have hT1 : targetSize n U r k 1 = s₁ ^ 9 := by
    rw [targetSize_eq_levelScale_pow le_rfl]
    dsimp only [levelScale]
    rw [ite_eq_left h1k]
    rfl
  have hnf := (targetSize_le_nFloor_and_lt (hT_pos 1 h1k.le) (hT_le 1 h1k.le)).2
  rw [← canonicalSchedule_nFloor_eq h 1, hT1] at hnf
  have hNT := (numNodes_mul_targetSize_bounds (hT_pos 1 h1k.le) (hT_le 1 h1k.le)).2
  rw [← canonicalSchedule_numNodes_eq h (Nat.one_le_of_lt P.two_le_depth), hT1] at hNT
  have hp : 5184 * (q_min + p_max + 4) ≤ L := h.mul_param_le_log (by decide)
  have hn_ne : n ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_two.trans_le h.two_le_n)
  have hpow : (4 * s₁) ^ 36 ≤ n := calc
    (4 * s₁) ^ 36 ≤ (L ^ 2) ^ 36 := Nat.pow_le_pow_left h.four_mul_log_univ_le_sq_log 36
    _ = L ^ 72 := (Nat.pow_mul L 2 36).symm
    _ ≤ 2 ^ L := Nat.pow_le_two_pow (by decide) (by omega)
    _ ≤ n := Nat.pow_log_le_self 2 hn_ne
  have hs₁_pos : 0 < s₁ :=
    (Nat.lt_of_lt_of_le (by decide : 0 < 4) h.four_le_log).trans_le h.log_univ_bounds.1
  exact ⟨hs₁_pos, hnf, hNT, hpow⟩

/-- Across `ValidRegime`, the level-1 ID width `P.idBits 1` fits inside `ptrBitsOf P`. -/
theorem canonical_idBits_one_le_ptrBits {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    (canonicalSchedule h).idBits 1 ≤ ptrBitsOf (canonicalSchedule h) := by
  let P := canonicalSchedule h
  obtain ⟨_, hnf1, _, hpow36⟩ := levelOne_scale_bounds h
  have hnf_pos : 1 ≤ P.nFloor 1 := P.nFloor_pos 1 (Nat.one_le_of_lt P.two_le_depth)
  have hid_eq : P.idBits 1 = 4 * Nat.clog 2 (2 * P.nFloor 1) := by
    dsimp only [P] at hnf_pos ⊢
    rw [canonicalSchedule_idBits_eq h 1]
    dsimp only [idBits]
    rw [← canonicalSchedule_nFloor_eq h 1, max_eq_left hnf_pos]
  have hnf1' : P.nFloor 1 < 2 * (Nat.log 2 U) ^ 9 := hnf1
  have hcl : 2 ^ Nat.clog 2 (2 * P.nFloor 1) ≤ (4 * Nat.log 2 U) ^ 9 := calc
    2 ^ Nat.clog 2 (2 * P.nFloor 1)
        ≤ 2 * (2 * P.nFloor 1) := Nat.pow_clog_le_mul Nat.one_lt_two (by omega)
    _ ≤ 8 * (Nat.log 2 U) ^ 9 := by omega
    _ ≤ 4 ^ 9 * (Nat.log 2 U) ^ 9 := Nat.mul_le_mul_right _ (by decide)
    _ = (4 * Nat.log 2 U) ^ 9 := (Nat.mul_pow 4 _ 9).symm
  have h2id : 2 ^ P.idBits 1 ≤ 2 ^ ptrBitsOf P := calc
    2 ^ P.idBits 1
        = (2 ^ Nat.clog 2 (2 * P.nFloor 1)) ^ 4 := by rw [hid_eq, Nat.mul_comm 4, Nat.pow_mul]
    _ ≤ ((4 * Nat.log 2 U) ^ 9) ^ 4 := Nat.pow_le_pow_left hcl 4
    _ = (4 * Nat.log 2 U) ^ 36 := (Nat.pow_mul _ 9 4).symm
    _ ≤ n := hpow36
    _ ≤ P.cap + 2 := (canonicalSchedule_cap h).symm.le.trans (Nat.le_add_right _ 2)
    _ ≤ 2 ^ ptrBitsOf P := Nat.le_pow_clog Nat.one_lt_two (P.cap + 2)
  exact (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp h2id

/-- Across `ValidRegime`, `2 * workMaxSubtreeItems P ≤ P.numNodes 1`. -/
theorem canonical_two_mul_workMax_le_numNodes_one {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    2 * workMaxSubtreeItems (canonicalSchedule h) ≤ (canonicalSchedule h).numNodes 1 := by
  let P := canonicalSchedule h
  set s₁ := Nat.log 2 U
  obtain ⟨hs₁_pos, hnf1, hNT, hpow36⟩ := levelOne_scale_bounds h
  have hnf1' : P.nFloor 1 < 2 * s₁ ^ 9 := hnf1
  have h6d : 6 * P.delta 1 ≤ P.nFloor 1 :=
    canonicalSchedule_six_mul_delta_le_nFloor h (Nat.one_le_of_lt P.two_le_depth)
  have hnh1 : P.nHigh 1 = P.nFloor 1 + P.delta 1 := P.nHigh_one
  have hwm : 2 * workMaxSubtreeItems P ≤ 8 * s₁ ^ 9 := by
    change 2 * (P.nHigh 1 + 2 * P.delta 1) ≤ 8 * s₁ ^ 9
    omega
  have h16 : 2 * (8 * s₁ ^ 9 * s₁ ^ 9) ≤ 2 * (P.numNodes 1 * s₁ ^ 9) := calc
    2 * (8 * s₁ ^ 9 * s₁ ^ 9)
        = 16 * s₁ ^ 18 := by rw [Nat.mul_assoc 8, ← Nat.pow_add, ← Nat.mul_assoc]
    _ ≤ 4 ^ 18 * s₁ ^ 18 := Nat.mul_le_mul_right _ (by decide)
    _ = (4 * s₁) ^ 18 := (Nat.mul_pow 4 s₁ 18).symm
    _ ≤ (4 * s₁) ^ 36 := Nat.pow_le_pow_right (Nat.mul_pos (by decide) hs₁_pos) (by decide)
    _ ≤ n := hpow36
    _ ≤ 2 * (P.numNodes 1 * s₁ ^ 9) := hNT.le.trans_eq (Nat.mul_assoc 2 _ _)
  exact hwm.trans (Nat.le_of_mul_le_mul_right
    (Nat.le_of_mul_le_mul_left h16 Nat.two_pos) (Nat.pow_pos hs₁_pos))

private theorem depth_and_ratio_le_nFloor {U V n R p_min q_min p_max q_max ℓ₀ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth) :
    let r := redundancyRatio n R
    2 ≤ r ∧ (canonicalSchedule h).depth ≤ r ∧ r ^ 9 ≤ (canonicalSchedule h).nFloor ℓ₀ := by
  intro r
  let P := canonicalSchedule h
  set k := treeDepth U r
  have hkd : P.depth = k := canonicalSchedule_depth h
  have hr2 : 2 ≤ r := (by decide : 2 ≤ minRedundancyRatio).trans h.redundancyRatio_bounds.1
  obtain ⟨hT_pos, hT_le⟩ := canonical_target_bounds h
  have htk : targetSize n U r k k = r ^ 9 := by
    rw [targetSize_eq_levelScale_pow (Nat.one_le_of_lt (two_le_treeDepth U r))]
    dsimp only [levelScale]
    rw [ite_eq_right (Nat.lt_irrefl k)]
  have hk_nf : r ^ 9 ≤ P.nFloor P.depth := by
    dsimp only [P] at hkd ⊢
    rw [canonicalSchedule_nFloor_eq h, hkd, ← htk]
    exact (targetSize_le_nFloor_and_lt (hT_pos k le_rfl) (hT_le k le_rfl)).1
  exact ⟨hr2, hkd.le.trans h.treeDepth_le_redundancyRatio,
    hk_nf.trans (P.nFloor_antitone hℓ₀ le_rfl)⟩

/-- Across `ValidRegime` and `ℓ₀ ≤ P.depth`, `2 * P.delta ℓ₀ * P.depth ≤ P.nFloor ℓ₀`. -/
theorem canonical_two_delta_mul_depth_le_nFloor {U V n R p_min q_min p_max q_max ℓ₀ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth) :
    2 * (canonicalSchedule h).delta ℓ₀ * (canonicalSchedule h).depth ≤
      (canonicalSchedule h).nFloor ℓ₀ := by
  let P := canonicalSchedule h
  obtain ⟨hr2, hdr, hr9⟩ := depth_and_ratio_le_nFloor h hℓ₀
  have h2k3 : (2 * P.depth) ^ 3 ≤ P.nFloor ℓ₀ := calc
    (2 * P.depth) ^ 3
        ≤ (redundancyRatio n R ^ 2) ^ 3 :=
          Nat.pow_le_pow_left ((Nat.mul_le_mul hr2 hdr).trans_eq (sq _).symm) 3
    _ = redundancyRatio n R ^ 6 := (Nat.pow_mul _ 2 3).symm
    _ ≤ redundancyRatio n R ^ 9 :=
          Nat.pow_le_pow_right (Nat.zero_lt_two.trans_le hr2) (by decide)
    _ ≤ P.nFloor ℓ₀ := hr9
  have hd3 : (P.delta ℓ₀) ^ 3 ≤ (P.nFloor ℓ₀) ^ 2 := by
    dsimp only [P]
    rw [canonicalSchedule_delta_eq h ℓ₀, canonicalSchedule_nFloor_eq h ℓ₀]
    exact Nat.pow_nthRoot_le (.inl (by decide))
  have hcube : (2 * P.delta ℓ₀ * P.depth) ^ 3 ≤ (P.nFloor ℓ₀) ^ 3 := calc
    (2 * P.delta ℓ₀ * P.depth) ^ 3
        = (2 * P.depth) ^ 3 * (P.delta ℓ₀) ^ 3 := by rw [Nat.mul_right_comm 2, Nat.mul_pow]
    _ ≤ P.nFloor ℓ₀ * (P.nFloor ℓ₀) ^ 2 := Nat.mul_le_mul h2k3 hd3
    _ = (P.nFloor ℓ₀) ^ 3 := (pow_succ' _ 2).symm
  exact (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp hcube

/-- Across `ValidRegime` and `ℓ₀ ≤ P.depth`, `(P.depth - ℓ₀ + 1) * P.nFloor ℓ₀` is at most twice
the subtree floor-capacity sum `∑ j ∈ Finset.Icc ℓ₀ P.depth, subtreeCount P ℓ₀ j * P.nFloor j`. -/
theorem canonical_levels_mul_nFloor_le_two_sum {U V n R p_min q_min p_max q_max ℓ₀ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth) :
    let P := canonicalSchedule h
    (P.depth - ℓ₀ + 1) * P.nFloor ℓ₀ ≤
      2 * ∑ j ∈ Finset.Icc ℓ₀ P.depth, subtreeCount P ℓ₀ j * P.nFloor j := by
  intro P
  set r := redundancyRatio n R
  set k := treeDepth U r
  have hkd : P.depth = k := canonicalSchedule_depth h
  have hℓ₀' : ℓ₀ ≤ P.depth := hℓ₀
  obtain ⟨hT_pos, hT_le⟩ := canonical_target_bounds h
  have h0_nf : P.numNodes ℓ₀ * P.nFloor ℓ₀ ≤ n :=
    (P.numNodes_mul_nFloor_le_cap hℓ₀).trans_eq (canonicalSchedule_cap h)
  have hterm : ∀ j ∈ Finset.Icc ℓ₀ P.depth,
      P.nFloor ℓ₀ ≤ 2 * (subtreeCount P ℓ₀ j * P.nFloor j) := by
    intro j hj
    obtain ⟨h0j, hjd⟩ := Finset.mem_Icc.mp hj
    have hjk : j ≤ k := hjd.trans_eq hkd
    have hloj := (numNodes_mul_targetSize_bounds (hT_pos j hjk) (hT_le j hjk)).2
    have htj := (targetSize_le_nFloor_and_lt (hT_pos j hjk) (hT_le j hjk)).1
    rw [← canonicalSchedule_numNodes_eq h hjd,
      numNodes_eq_mul_two_pow_cumBranchFrom (canonicalSchedule h) h0j] at hloj
    rw [← canonicalSchedule_nFloor_eq h j] at htj
    refine Nat.le_of_mul_le_mul_left ?_ (P.numNodes_pos ℓ₀)
    calc P.numNodes ℓ₀ * P.nFloor ℓ₀ ≤ n := h0_nf
      _ ≤ 2 * (P.numNodes ℓ₀ * subtreeCount P ℓ₀ j) * targetSize n U r k j := hloj.le
      _ ≤ 2 * (P.numNodes ℓ₀ * subtreeCount P ℓ₀ j) * P.nFloor j := Nat.mul_le_mul_left _ htj
      _ = P.numNodes ℓ₀ * (2 * (subtreeCount P ℓ₀ j * P.nFloor j)) := by
            rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_left_comm 2]
  have hcard : (Finset.Icc ℓ₀ P.depth).card = P.depth - ℓ₀ + 1 := by
    rw [Nat.card_Icc]
    omega
  calc (P.depth - ℓ₀ + 1) * P.nFloor ℓ₀
      = ∑ _j ∈ Finset.Icc ℓ₀ P.depth, P.nFloor ℓ₀ := by rw [Finset.sum_const, hcard, smul_eq_mul]
    _ ≤ ∑ j ∈ Finset.Icc ℓ₀ P.depth, 2 * (subtreeCount P ℓ₀ j * P.nFloor j) :=
          Finset.sum_le_sum hterm
    _ = 2 * ∑ j ∈ Finset.Icc ℓ₀ P.depth, subtreeCount P ℓ₀ j * P.nFloor j :=
          (Finset.mul_sum ..).symm

/-! ## Section 3: Canonical `SlotDecodeCfg` Builder and Layout Certificate -/

/-- Canonical `SlotDecodeCfg` for subtree `(ℓ₀, u₀)` (`1 ≤ ℓ₀ ≤ P.depth`) under level-1 root
`rootU1`. -/
@[expose] def mkCanonicalSlotDecodeCfg {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base ℓ₀ rootU1 u₀ : ℕ) :
    SlotDecodeCfg :=
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w base
  { shiftBits := P.idBits ℓ₀ / 4
    depth := P.depth
    rootU1 := rootU1
    subRoot := u₀
    cumBranchBits1 := P.cumBranchBits ℓ₀
    leafSubShift := P.cumBranchBits P.depth - P.cumBranchBits ℓ₀
    descBaseOff := tl.dfs.descBaseOff
    descFieldBits := tl.dfs.descFieldBits
    extTabBitOff := tl.wl.workRootOverflowSlotsOff
    extTabCap := tl.wl.workMaxItems
    payloadBaseOff := tl.dl.payloadBaseOff
    leafSlotsBaseOff := tl.dl.leafSlotsBaseOff
    leafN := tl.mm.nLeaf
    mSp := tl.sp.memBits
    pool := rootPoolEnv tl.fe }

/-- Compact `27`-word input record for `buildSlotDecodeCfgGenProg`, carrying only the `TreeLayout`
fields needed to assemble `SlotDecodeCfg` (omitting `univ` and `valBound` so callers need only weak
`U ≤ 2 ^ w` and `V ≤ 2 ^ w`). -/
structure BuildSlotDecodeInput where
  /-- Subtree root level `1 ≤ lvl0 ≤ depth`. -/
  lvl0 : ℕ
  /-- Owning level-1 root index `u₁`. -/
  rootU1 : ℕ
  /-- Subtree root node index `u₀` at level `lvl0`. -/
  subRoot : ℕ
  /-- Tree depth `P.depth`. -/
  depth : ℕ
  /-- Cumulative branch-bit count `P.cumBranchBits P.depth` at the leaf level. -/
  cumBranchBitsDepth : ℕ
  /-- Starting bit offset of the `LevelDesc` table in `fe.streamBase`. -/
  descBaseOff : ℕ
  /-- Uniform bit width of each `LevelDesc` and external-table field. -/
  descFieldBits : ℕ
  /-- Starting bit offset of the external strict-ancestor slot table. -/
  extTabBitOff : ℕ
  /-- Entry capacity of the external strict-ancestor slot table. -/
  extTabCap : ℕ
  /-- Starting bit offset of the inner-node payload region. -/
  payloadBaseOff : ℕ
  /-- Starting bit offset of the leaf spillover-slot region. -/
  leafSlotsBaseOff : ℕ
  /-- Number of logical slots per leaf bucket. -/
  leafN : ℕ
  /-- Bit width `mSp` of each leaf spillover slot. -/
  mSp : ℕ
  /-- Level-1 root storage forest descriptor (`14` words, supplying `w` and `streamBase`). -/
  fe : RootForestEnv
  deriving DecidableEq

/-- Faithful `27`-word register encoding of `BuildSlotDecodeInput`. -/
word_enc_structure encBuildSlotDecodeInput : BuildSlotDecodeInput where
  lvl0 : wordWords, rootU1 : wordWords, subRoot : wordWords, depth : wordWords,
  cumBranchBitsDepth : wordWords, descBaseOff : wordWords, descFieldBits : wordWords,
  extTabBitOff : wordWords, extTabCap : wordWords, payloadBaseOff : wordWords,
  leafSlotsBaseOff : wordWords, leafN : wordWords, mSp : wordWords, fe : encRootForestEnv

instance : WordEncoding BuildSlotDecodeInput := ⟨27, encBuildSlotDecodeInput⟩

/-- Project the `27`-word `BuildSlotDecodeInput` for `(lvl0, rootU1, subRoot)` from `tl`. -/
@[expose] def BuildSlotDecodeInput.ofLayout (tl : TreeLayout) (lvl0 rootU1 subRoot : ℕ) :
    BuildSlotDecodeInput where
  lvl0 := lvl0
  rootU1 := rootU1
  subRoot := subRoot
  depth := tl.dfs.depth
  cumBranchBitsDepth := tl.dl.cumBranchBitsDepth
  descBaseOff := tl.dfs.descBaseOff
  descFieldBits := tl.dfs.descFieldBits
  extTabBitOff := tl.wl.workRootOverflowSlotsOff
  extTabCap := tl.wl.workMaxItems
  payloadBaseOff := tl.dl.payloadBaseOff
  leafSlotsBaseOff := tl.dl.leafSlotsBaseOff
  leafN := tl.mm.nLeaf
  mSp := tl.sp.memBits
  fe := tl.fe

/-- Runtime builder assembling `SlotDecodeCfg` from `BuildSlotDecodeInput` and `LevelDesc` row
`inp.lvl0` (`48` memory calls, read-only), reusing `RootStorage.mkRootPoolEnvGenProg`. -/
def buildSlotDecodeCfgGenProg (inp : BuildSlotDecodeInput) : Memory.Prog SlotDecodeCfg := do
  let d0 ← readLevelDescGenProg
    ⟨inp.fe.streamBase, inp.descBaseOff, inp.descFieldBits, inp.fe.w, inp.lvl0⟩
  let pe ← mkRootPoolEnvGenProg inp.fe
  pure
    { shiftBits := d0.idBits >>> 2
      depth := inp.depth
      rootU1 := inp.rootU1
      subRoot := inp.subRoot
      cumBranchBits1 := d0.cumBranchBits
      leafSubShift := inp.cumBranchBitsDepth - d0.cumBranchBits
      descBaseOff := inp.descBaseOff
      descFieldBits := inp.descFieldBits
      extTabBitOff := inp.extTabBitOff
      extTabCap := inp.extTabCap
      payloadBaseOff := inp.payloadBaseOff
      leafSlotsBaseOff := inp.leafSlotsBaseOff
      leafN := inp.leafN
      mSp := inp.mSp
      pool := pe }

private structure BuildSlotDecodeCfgPreBody (w : ℕ) (inp : BuildSlotDecodeInput)
    (s : Memory.State) : Prop where
  desc_pre : LevelDescAccessPre w
    ⟨inp.fe.streamBase, inp.descBaseOff, inp.descFieldBits, inp.fe.w, inp.lvl0⟩ s
  pool_pre : MkRootPoolEnvPre w inp.fe s
  cbb_le : ((Memory.spec 0).clientResult s (readLevelDescGenProg
    ⟨inp.fe.streamBase, inp.descBaseOff, inp.descFieldBits, inp.fe.w, inp.lvl0⟩)).cumBranchBits ≤
    inp.cumBranchBitsDepth

/-- Safety precondition for `buildSlotDecodeCfgGenProg` (opaque; discharged canonically by
`buildSlotDecodeCfg_canonical_spec`). -/
def BuildSlotDecodeCfgPre (w : ℕ) (inp : BuildSlotDecodeInput) (s : Memory.State) : Prop :=
  BuildSlotDecodeCfgPreBody w inp s

/-- Uniform parameter-free `Realizes .exact` certificate (`work = 0`) for
`buildSlotDecodeCfgGenProg`. -/
theorem realizes_buildSlotDecodeCfgGen :
    Realizes .exact buildSlotDecodeCfgGenProg
      (WordEncoding.encode (α := BuildSlotDecodeInput))
      (WordEncoding.encode (α := SlotDecodeCfg))
      BuildSlotDecodeCfgPre (fun _ _ => 0) := by
  realize [realizes_readLevelDescGen, realizes_mkRootPoolEnvGen]
  all_goals
    obtain ⟨hdesc_p, hpool_p, hcbb⟩ := h
    have ⟨_, _, hv⟩ := hpool_p
    try rw [(readLevelDesc_state_and_cost _ _).1]
    first
    | exact hdesc_p
    | exact hpool_p
    | exact hcbb
    | exact rootPool_two_lt_pow hv.pool

private theorem desc_row_le_forest {U V n R p_min q_min p_max q_max m : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hm : m ≤ (canonicalSchedule h).depth) :
    let P := canonicalSchedule h
    descBaseOffOf P + (m + 1) * (24 * descFieldBits P) ≤ forestBitOffOf P := by
  intro P
  obtain ⟨hds, hsa, haw, _⟩ := seedRegion_le_waitRegion P
  have hro := canonical_region_order h
  have hrow : descBaseOffOf P + (m + 1) * (24 * descFieldBits P) ≤
      descBaseOffOf P + (P.depth + 1) * (24 * descFieldBits P) :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add_right hm 1)) _
  exact hrow.trans (hds.trans (hsa.trans (haw.trans (hro.w_m.trans (hro.m_s3.trans
    (hro.s3_l2.trans (hro.l2_lsh.trans (hro.lsh_lt_wth.le.trans
      ((Nat.le_add_right _ _).trans hro.wth_fbo.le)))))))))

/-- Canonical safety precondition and read-only `Memory.FramedTriple` (`cost ≤ 48`, frame `∅`) for
`buildSlotDecodeCfgGenProg` on `BuildSlotDecodeInput.ofLayout (canonicalTreeLayout h w base)`. -/
theorem buildSlotDecodeCfg_canonical_spec
    {U V n R p_min q_min p_max q_max w base lvl0 rootU1 u₀ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) {s : Memory.State}
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hdesc : LevelDescTableRep (canonicalSchedule h) (canonicalLayoutOffsets (canonicalSchedule h))
      (canonicalTreeLayout h w base).mm.streamBase
      (canonicalTreeLayout h w base).dfs.descBaseOff
      (canonicalTreeLayout h w base).dfs.descFieldBits w
      (canonicalSchedule h).cap s.mem)
    (h1 : 1 ≤ lvl0) (hℓ₀ : lvl0 ≤ (canonicalSchedule h).depth) :
    let inp := BuildSlotDecodeInput.ofLayout (canonicalTreeLayout h w base) lvl0 rootU1 u₀
    BuildSlotDecodeCfgPre w inp s ∧
      Memory.FramedTriple w s (buildSlotDecodeCfgGenProg inp) 48 ∅ fun r t =>
        r = mkCanonicalSlotDecodeCfg h w base lvl0 rootU1 u₀ ∧ t = s := by
  intro inp
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w base
  let loc : LevelDescLoc :=
    ⟨tl.mm.streamBase, tl.dfs.descBaseOff, tl.dfs.descFieldBits, w, lvl0⟩
  have hv_rf := canonical_rootForestEnvValid h hU hV hfr
  obtain ⟨hfb1, hfb_w⟩ := canonical_descFieldBits_bounds h hU
  obtain ⟨_, hfit_tb, _⟩ := fits_layoutTotalBits_and_space h hU hV
  have hbd : descBaseOffOf P + (lvl0 + 1) * (24 * descFieldBits P) ≤ layoutTotalBits h :=
    (desc_row_le_forest h hℓ₀).trans (forestBitOff_lt_layoutTotalBits h).le
  have hfr_st : tl.mm.streamBase + packedWords (layoutTotalBits h) 1 w ≤ s.frontier :=
    (canonical_streamBase_add_eq (w := w) (base := base) h).le.trans hfr
  have hd0 : readLevelDescPure loc s.mem =
      mkCanonicalLevelDesc P (canonicalLayoutOffsets P) P.cap lvl0 := hdesc lvl0 hℓ₀
  obtain ⟨_, _, hrd_res⟩ := readLevelDesc_state_and_cost loc s
  refine ⟨⟨⟨layoutTotalBits h, rfl, hfb1, hfb_w, hbd, Nat.lt_of_le_of_lt hbd hfit_tb, hfr_st⟩,
      ⟨layoutTotalBits h, V, hv_rf⟩, ?_⟩, ?_⟩
  · change ((Memory.spec 0).clientResult s (readLevelDescGenProg loc)).cumBranchBits ≤
      P.cumBranchBits P.depth
    rw [hrd_res, hd0]
    exact P.cumBranchBits_mono hℓ₀
  · dsimp only [buildSlotDecodeCfgGenProg]
    have hrd_ft := readLevelDesc_framedTriple (loc := loc) rfl hfb1 hbd
      (Nat.lt_of_lt_of_le hfb1 hfb_w) hfr_st
    refine FramedTriple.call_eq (c₂ := 0) hrd_ft Set.Subset.rfl ?_
    simp only [mkRootPoolEnvGenProg_eq, pure_bind, hd0]
    refine Memory.FramedTriple.pure ⟨?_, rfl⟩
    dsimp only [inp, BuildSlotDecodeInput.ofLayout, mkCanonicalSlotDecodeCfg, mkCanonicalLevelDesc]
    rw [ite_eq_left h1, Nat.shiftRight_eq_div_pow]
    rfl

/-- The canonical external strict-ancestor slot table (`workMaxSubtreeItems P` records of
`4 * descFieldBits P` bits starting at `workRootOverflowSlotsOffOf P`) ends at or before
`forestBitOffOf P`. -/
theorem canonical_extTab_end_le_forest {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    let P := canonicalSchedule h
    workRootOverflowSlotsOffOf P + workMaxSubtreeItems P * (4 * descFieldBits P) ≤
      forestBitOffOf P := by
  intro P
  have hext_mul : workMaxSubtreeItems P * (4 * descFieldBits P) ≤
      P.numNodes 1 * (2 * descFieldBits P + 1) := calc
    workMaxSubtreeItems P * (4 * descFieldBits P)
        = 2 * workMaxSubtreeItems P * (2 * descFieldBits P) := by ring
    _ ≤ P.numNodes 1 * (2 * descFieldBits P) :=
          Nat.mul_le_mul_right _ (canonical_two_mul_workMax_le_numNodes_one h)
    _ ≤ P.numNodes 1 * (2 * descFieldBits P + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
  have hext_fbo : workRootOverflowSlotsOffOf P + P.numNodes 1 * (2 * descFieldBits P + 1) ≤
      forestBitOffOf P := Nat.add_le_add_right (Nat.le_add_right _ _) _
  exact (Nat.add_le_add_left hext_mul _).trans hext_fbo

/-- Canonical `SlotDecodeLayout` certificate for `mkCanonicalSlotDecodeCfg`. -/
theorem canonical_slotDecodeLayout
    {U V n R p_min q_min p_max q_max w base lvl0 rootU1 u₀ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) {s : Memory.State}
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (h1 : 1 ≤ lvl0) (hℓ₀ : lvl0 ≤ (canonicalSchedule h).depth)
    (hru : rootU1 < (canonicalSchedule h).numNodes 1) :
    SlotDecodeLayout w (layoutTotalBits h)
      (mkCanonicalSlotDecodeCfg h w base lvl0 rootU1 u₀) s := by
  let P := canonicalSchedule h
  have hv_rf := canonical_rootForestEnvValid (base := base) h hU hV hfr
  obtain ⟨hfb1, hfbw⟩ := canonical_descFieldBits_bounds h hU
  obtain ⟨_, hfit_tb, _⟩ := fits_layoutTotalBits_and_space h hU hV
  have hid_le : P.idBits lvl0 ≤ w := (canonical_idBits_le_descFieldBits h h1 hℓ₀).2.trans hfbw
  have h3sb : 3 * (P.idBits lvl0 / 4) ≤ w := by omega
  have hfbo_tb : forestBitOffOf P ≤ layoutTotalBits h := (forestBitOff_lt_layoutTotalBits h).le
  exact
    { pool_valid := { hv_rf.pool with hV_vb := Nat.zero_le _ }
      three_shiftBits_le := h3sb
      descFieldBits_pos := hfb1
      descFieldBits_le := hfbw
      desc_bd := (desc_row_le_forest h le_rfl).trans hfbo_tb
      extTab_bd := (canonical_extTab_end_le_forest h).trans hfbo_tb
      rootU1_lt := hru
      fit_totalBits := hfit_tb
      streamEnd_le_frontier := hv_rf.frontier_le }

/-! ## Section 4: Active Slot-Code Validity, Bounds, and Disjointness -/

/-- Every live logical root-pool slot `s < counts u₁` under `RootPoolRep` satisfies
`PoolSlotValid`. Physical slot bounds, readback, and global injectivity of `poolSlotOf` are
provided directly by `RootPool.poolSlotOf_spec`. -/
theorem poolSlotValid_of_rep {V : ℕ} {p : RootPoolEnv} {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ}
    {mem : ℕ → ℕ} (hrep : RootPoolRep V p counts vals mem)
    {u₁ s : ℕ} (hu : u₁ < p.numRoots) (hs : s < counts u₁) :
    PoolSlotValid p u₁ s mem := by
  obtain ⟨hcnt_le, hslab_le, htail_lt, _⟩ := hrep.root_bounds u₁ hu
  have hps_lt := (poolSlotOf_spec hrep hu hs).1
  have hst_le := hrep.st_eq.trans_le hrep.sum_le
  dsimp only [PoolSlotValid]
  refine ⟨by omega, hslab_le.trans hcnt_le, fun hlt => ?_, fun hge => ?_⟩
  · dsimp only [poolSlotOf] at hps_lt
    rwa [ite_eq_left hlt] at hps_lt
  · have ht := (hrep.tail_fwd u₁ hu
      (s - readDirField p mem (dirSlabCntIdx u₁) * p.slabSize) (by omega)).1
    exact ⟨by omega, by omega⟩

/-- Under `RootPoolRep` on the canonical root pool, the low `valLowBitsOf h` bits at
`decodePoolSlotOff` equal `vals u sExt % 2 ^ valLowBitsOf h`. -/
theorem decodePoolSlotOff_lowBits_of_rep
    {U V n R p_min q_min p_max q_max w base u sExt : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {mem : ℕ → ℕ}
    (hV : V ≤ 2 ^ w)
    (hrep : RootPoolRep V (rootPoolEnv (canonicalTreeLayout h w base).fe) counts vals mem)
    (hu : u < (canonicalSchedule h).numNodes 1) (hsExt : sExt < counts u) :
    readBitsAt (canonicalTreeLayout h w base).mm.streamBase
      (decodePoolSlotOff (rootPoolEnv (canonicalTreeLayout h w base).fe) u sExt mem)
      (valLowBitsOf h) w mem = vals u sExt % 2 ^ valLowBitsOf h := by
  have hvb_w : Nat.clog 2 (canonicalSchedule h).valBound ≤ w :=
    Nat.clog_le_of_le_pow ((canonicalSchedule_valBound h).trans_le hV)
  obtain ⟨_, hrd, _⟩ := poolSlotOf_spec hrep hu hsExt
  exact (readBitsAt_low_bits (valLowBitsOf_le h).1 hvb_w).trans
    (congrArg (· % 2 ^ valLowBitsOf h) hrd)

/-- Strict `2 ^ (P.idBits ℓ₀ / 4)` upper bounds on every level, relative-node, slot-index,
external-table, and padded upper-threshold quantity packed during a level-`ℓ₀` subtree rehash. -/
structure SlotCodePartsLt (P : TreeSchedule) (ℓ₀ : ℕ) : Prop where
  /-- External sentinel level `P.depth + 1` fits in `P.idBits ℓ₀ / 4` bits. -/
  depth_succ_lt : P.depth + 1 < 2 ^ (P.idBits ℓ₀ / 4)
  /-- Every descendant subtree width at `ℓ₀ ≤ j ≤ P.depth` fits in `P.idBits ℓ₀ / 4` bits. -/
  subtreeCount_lt : ∀ j, ℓ₀ ≤ j → j ≤ P.depth → subtreeCount P ℓ₀ j < 2 ^ (P.idBits ℓ₀ / 4)
  /-- Every root or inner table capacity at `ℓ₀ ≤ j < P.depth` fits in `P.idBits ℓ₀ / 4` bits. -/
  tableCap_lt : ∀ j, ℓ₀ ≤ j → j < P.depth → P.tableCap j < 2 ^ (P.idBits ℓ₀ / 4)
  /-- Leaf slot count `leafN P` fits in `P.idBits ℓ₀ / 4` bits. -/
  leafN_lt : leafN P < 2 ^ (P.idBits ℓ₀ / 4)
  /-- External-table length bound `2 * P.delta ℓ₀ + 2` fits in `P.idBits ℓ₀ / 4` bits. -/
  extBound_lt : 2 * P.delta ℓ₀ + 2 < 2 ^ (P.idBits ℓ₀ / 4)
  /-- Padded subtree upper threshold `P.nHigh ℓ₀ + 2` fits in `P.idBits ℓ₀ / 4` bits. -/
  nHigh_add_two_lt : P.nHigh ℓ₀ + 2 < 2 ^ (P.idBits ℓ₀ / 4)

/-- Across `ValidRegime` and `1 ≤ ℓ₀ ≤ P.depth`, `P.depth + 1`, `subtreeCount P ℓ₀ j`,
`P.tableCap j`, `leafN P`, `2 * P.delta ℓ₀ + 2`, and `P.nHigh ℓ₀ + 2` all lie strictly below
`2 ^ (P.idBits ℓ₀ / 4)`. -/
theorem canonical_slotCode_parts_lt_shiftBits
    {U V n R p_min q_min p_max q_max ℓ₀ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (h1 : 1 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth) :
    SlotCodePartsLt (canonicalSchedule h) ℓ₀ := by
  let P := canonicalSchedule h
  have hnf6 : 6 ≤ P.nFloor ℓ₀ := (canonicalSchedule_concentrationReady h).six_le_nFloor ℓ₀ hℓ₀
  have h2del : 2 * P.delta ℓ₀ ≤ P.nFloor ℓ₀ := canonicalSchedule_two_mul_delta_le_nFloor h hℓ₀
  have hqb_eq : P.idBits ℓ₀ / 4 = Nat.clog 2 (2 * max (P.nFloor ℓ₀) 1) := by
    dsimp only [P]
    rw [canonicalSchedule_idBits_eq h ℓ₀]
    dsimp only [idBits]
    rw [← canonicalSchedule_nFloor_eq h ℓ₀, Nat.mul_div_cancel_left _ (by decide)]
  have hnf_qb : 2 * P.nFloor ℓ₀ ≤ 2 ^ (P.idBits ℓ₀ / 4) := by
    rw [hqb_eq]
    exact (Nat.mul_le_mul_left 2 (Nat.le_max_left _ _)).trans (Nat.le_pow_clog Nat.one_lt_two _)
  obtain ⟨_, hdr, hr9⟩ := depth_and_ratio_le_nFloor h hℓ₀
  have hd_nf : P.depth ≤ P.nFloor ℓ₀ := hdr.trans ((Nat.le_self_pow (by decide) _).trans hr9)
  change SlotCodePartsLt P ℓ₀
  refine ⟨by omega, fun j h0j hjd => ?_, fun j h0j hlt => ?_, ?_, by omega, ?_⟩
  · have hsc : subtreeCount P ℓ₀ j ≤ P.nFloor ℓ₀ :=
      (Nat.le_mul_of_pos_right _ (P.nFloor_pos j hjd)).trans (subtreeCount_mul_nFloor_le P h0j hjd)
    omega
  · by_cases hj1 : j = 1
    · obtain rfl : ℓ₀ = 1 := by omega
      subst hj1
      have htc1 : P.tableCap 1 ≤ P.nHigh 1 := by
        simp only [TreeSchedule.tableCap, ↓reduceIte]
        exact Nat.sub_le _ _
      have hnh1 : P.nHigh 1 = P.nFloor 1 + P.delta 1 := P.nHigh_one
      omega
    · have htc : P.tableCap j ≤ P.nFloor j := by
        rw [TreeSchedule.tableCap, ite_eq_right hj1, ite_eq_left hlt]
        refine (Nat.sub_le _ _).trans ?_
        rw [TreeSchedule.nLow, ite_eq_right (by omega : j ≠ 0)]
        exact Nat.sub_le _ _
      have hnfj : P.nFloor j ≤ P.nFloor ℓ₀ := P.nFloor_antitone h0j hlt.le
      omega
  · have hnl : leafN P ≤ P.nFloor ℓ₀ :=
      (leafN_le_nFloor P).trans (P.nFloor_antitone hℓ₀ le_rfl)
    omega
  · have hnh : P.nHigh ℓ₀ = P.nFloor ℓ₀ + P.delta ℓ₀ := by
      rw [TreeSchedule.nHigh, ite_eq_right (by omega : ℓ₀ ≠ 0)]
    omega

/-- Well-formedness and injectivity invariant on the external strict-ancestor slot table read via
`readExtSlotLvl` and `readExtSlotIdx` during a subtree rehash at level `ℓ₀`. -/
structure ExtTabValid (P : TreeSchedule) (dec : SlotDecodeCfg)
    (ℓ₀ count1 extLen : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Number of external slots is bounded by `2 * P.delta ℓ₀ + 2`. -/
  len_le_delta : extLen ≤ 2 * P.delta ℓ₀ + 2
  /-- Each external slot points to a valid strict ancestor `1 ≤ j < ℓ₀` and live slot index. -/
  entry_valid : ∀ idx < extLen,
    let j := readExtSlotLvl dec mem idx
    let s := readExtSlotIdx dec mem idx
    1 ≤ j ∧ j < ℓ₀ ∧ (j = 1 → s < count1) ∧ (2 ≤ j → s < P.tableCap j)
  /-- Distinct external-table indices refer to distinct `(jExt, sExt)` ancestor slots. -/
  entry_inj : ∀ i₁ < extLen, ∀ i₂ < extLen,
    readExtSlotLvl dec mem i₁ = readExtSlotLvl dec mem i₂ →
    readExtSlotIdx dec mem i₁ = readExtSlotIdx dec mem i₂ → i₁ = i₂

/-- On `canonicalSchedule h` with `1 ≤ ℓ₀ ≤ P.depth`, the external-table bound
`2 * P.delta ℓ₀ + 2` fits within `workMaxSubtreeItems P`. -/
theorem canonical_extBound_le_workMax {U V n R p_min q_min p_max q_max ℓ₀ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (h1 : 1 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth) :
    2 * (canonicalSchedule h).delta ℓ₀ + 2 ≤ workMaxSubtreeItems (canonicalSchedule h) := by
  let P := canonicalSchedule h
  have h6d : 6 * P.delta ℓ₀ ≤ P.nFloor ℓ₀ := canonicalSchedule_six_mul_delta_le_nFloor h hℓ₀
  have h6 : 6 ≤ P.nFloor ℓ₀ := (canonicalSchedule_concentrationReady h).six_le_nFloor ℓ₀ hℓ₀
  have hanti : P.nFloor ℓ₀ ≤ P.nFloor 1 := P.nFloor_antitone h1 hℓ₀
  have hnh1 : P.nHigh 1 = P.nFloor 1 + P.delta 1 := P.nHigh_one
  change 2 * P.delta ℓ₀ + 2 ≤ P.nHigh 1 + 2 * P.delta 1
  omega

/-- On `canonicalSchedule h` with `1 ≤ ℓ₀ ≤ P.depth`, `ExtTabValid.len_le_delta` implies
`extLen ≤ workMaxSubtreeItems P`. -/
theorem ExtTabValid.len_le_cap {U V n R p_min q_min p_max q_max ℓ₀ count1 extLen : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {dec : SlotDecodeCfg} {mem : ℕ → ℕ}
    (hext : ExtTabValid (canonicalSchedule h) dec ℓ₀ count1 extLen mem)
    (h1 : 1 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth) :
    extLen ≤ workMaxSubtreeItems (canonicalSchedule h) :=
  hext.len_le_delta.trans (canonical_extBound_le_workMax h h1 hℓ₀)

/-- Canonical classification of an active compact slot code for a subtree rooted at level `ℓ₀`:
a level-1 root-pool slot (when `ℓ₀ = 1`), a descendant inner-table slot (`2 ≤ ℓ < P.depth`),
a descendant leaf slot (`ℓ = P.depth`), or an external strict-ancestor slot (`ℓ = P.depth + 1`,
when `2 ≤ ℓ₀`). -/
@[expose] def CanonicalActiveCode (P : TreeSchedule) (qB ℓ₀ count1 extLen code : ℕ) : Prop :=
  (ℓ₀ = 1 ∧ ∃ s < count1, code = packSlotCode qB 1 0 s) ∨
  (∃ ℓ r s, 2 ≤ ℓ ∧ ℓ₀ ≤ ℓ ∧ ℓ < P.depth ∧ r < subtreeCount P ℓ₀ ℓ ∧ s < P.tableCap ℓ ∧
    code = packSlotCode qB ℓ r s) ∨
  (∃ r s, r < subtreeCount P ℓ₀ P.depth ∧ s < leafN P ∧
    code = packSlotCode qB P.depth r s) ∨
  (2 ≤ ℓ₀ ∧ ∃ idx < extLen, code = packSlotCode qB (P.depth + 1) 0 idx)

private def innerLevelBase {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (j : ℕ) : ℕ :=
  let P := canonicalSchedule h
  payloadBaseOffOf h + cumPayloadQuotBitsOf P j + cumPayloadSlotsOf P j * Nat.clog 2 P.valBound

private def innerSlotOff {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (j u sl : ℕ) : ℕ :=
  let P := canonicalSchedule h
  let qb := Nat.clog 2 (P.quotUniv j)
  let slotB := qb + Nat.clog 2 P.valBound
  innerLevelBase h j + u * (P.tableCap j * slotB) + sl * slotB + qb

private def leafSlotOff {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (u sl : ℕ) : ℕ :=
  let P := canonicalSchedule h
  leafSlotsBaseOffOf h + (u * leafN P + sl) * Spillover.memBits (leafX P) (leafN P)

private theorem subNode_lt (P : TreeSchedule) {ℓ₀ j u₀ r : ℕ} (h0j : ℓ₀ ≤ j)
    (hu₀ : u₀ < P.numNodes ℓ₀) (hr : r < subtreeCount P ℓ₀ j) :
    (u₀ <<< (P.cumBranchBits j - P.cumBranchBits ℓ₀)) + r < P.numNodes j := by
  rw [Nat.shiftLeft_eq]
  exact (Nat.add_lt_add_left hr _).trans_le (subtreeBase_add_count_le P h0j ⟨u₀, hu₀⟩)

private theorem poolSlot_bounds {U V n R p_min q_min p_max q_max w base rootU1 sl : ℕ}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {mem : ℕ → ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hpool : RootPoolRep V (rootPoolEnv (canonicalTreeLayout h w base).fe) counts vals mem)
    (hru : rootU1 < (canonicalSchedule h).numNodes 1) (hsl : sl < counts rootU1) :
    let pe := rootPoolEnv (canonicalTreeLayout h w base).fe
    forestBitOffOf (canonicalSchedule h) ≤ decodePoolSlotOff pe rootU1 sl mem ∧
      decodePoolSlotOff pe rootU1 sl mem + valLowBitsOf h ≤ payloadBaseOffOf h := by
  let fe := (canonicalTreeLayout h w base).fe
  obtain ⟨h1, h2, h3, h4, h5, hsum, _⟩ := rootOff_le fe
  have hps : poolSlotOf (rootPoolEnv fe) mem rootU1 sl < fe.poolCap :=
    (poolSlotOf_spec hpool hru hsl).1
  have hstep : poolSlotOf (rootPoolEnv fe) mem rootU1 sl * fe.valBits + fe.valBits ≤
      fe.poolCap * fe.valBits := StrideOmega.mul_add_le_of_lt hps
  have hlv : valLowBitsOf h ≤ fe.valBits := (valLowBitsOf_le h).1
  have hfbo : forestBitOffOf (canonicalSchedule h) ≤ rootPoolValOff fe :=
    h1.trans (h2.trans (h3.trans (h4.trans h5)))
  have hpay : rootPoolValOff fe + fe.poolCap * fe.valBits = payloadBaseOffOf h := hsum
  change forestBitOffOf (canonicalSchedule h) ≤
      rootPoolValOff fe + poolSlotOf (rootPoolEnv fe) mem rootU1 sl * fe.valBits ∧
    rootPoolValOff fe + poolSlotOf (rootPoolEnv fe) mem rootU1 sl * fe.valBits + valLowBitsOf h ≤
      payloadBaseOffOf h
  omega

private theorem innerSlot_bounds {U V n R p_min q_min p_max q_max j u sl : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (h2 : 2 ≤ j) (hj : j < (canonicalSchedule h).depth)
    (hu : u < (canonicalSchedule h).numNodes j) (hsl : sl < (canonicalSchedule h).tableCap j) :
    let P := canonicalSchedule h
    let slotB := Nat.clog 2 (P.quotUniv j) + Nat.clog 2 P.valBound
    let stride := P.tableCap j * slotB
    payloadBaseOffOf h ≤ innerSlotOff h j u sl ∧
      innerLevelBase h j + u * stride ≤ innerSlotOff h j u sl ∧
      innerSlotOff h j u sl + valLowBitsOf h ≤ innerLevelBase h j + u * stride + stride ∧
      innerLevelBase h j + u * stride + stride ≤ leafSlotsBaseOffOf h ∧
      slotB ≤ stride := by
  intro P slotB stride
  obtain ⟨hlo, hhi⟩ := innerPayload_bounds_canonical h 0 0 j h2 hj ⟨u, hu⟩
  have hlo' : payloadBaseOffOf h ≤ innerLevelBase h j + u * stride := hlo
  have hhi' : innerLevelBase h j + u * stride + stride ≤ leafSlotsBaseOffOf h := hhi
  have hstep : sl * slotB + slotB ≤ stride := StrideOmega.mul_add_le_of_lt hsl
  have hlv : valLowBitsOf h ≤ Nat.clog 2 P.valBound := (valLowBitsOf_le h).1
  have hsb : slotB = Nat.clog 2 (P.quotUniv j) + Nat.clog 2 P.valBound := rfl
  have hoff : innerSlotOff h j u sl =
      innerLevelBase h j + u * stride + sl * slotB + Nat.clog 2 (P.quotUniv j) := rfl
  omega

/-- Every leaf spillover slot `(u, sl)` with `u < P.numNodes P.depth` and `sl < leafN P` has
linear index below `P.numNodes P.depth * leafN P`, and its `valLowBitsOf h`-bit prefix ends
strictly before `layoutTotalBits h`. -/
theorem leafSlot_bounds {U V n R p_min q_min p_max q_max u sl : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hu : u < (canonicalSchedule h).numNodes (canonicalSchedule h).depth)
    (hsl : sl < leafN (canonicalSchedule h)) :
    let P := canonicalSchedule h
    u * leafN P + sl < P.numNodes P.depth * leafN P ∧
      leafSlotsBaseOffOf h + (u * leafN P + sl) * Spillover.memBits (leafX P) (leafN P) +
        valLowBitsOf h < layoutTotalBits h := by
  intro P
  let mSp := Spillover.memBits (leafX P) (leafN P)
  have hidx : u * leafN P + sl < P.numNodes P.depth * leafN P :=
    (Nat.add_lt_add_left hsl _).trans_le (StrideOmega.mul_add_le_of_lt hu)
  have hstep : (u * leafN P + sl) * mSp + valLowBitsOf h ≤ P.numNodes P.depth * (leafN P * mSp) :=
    (Nat.add_le_add_left (valLowBitsOf_le h).2 _).trans
      ((StrideOmega.mul_add_le_of_lt hidx).trans_eq (Nat.mul_assoc _ _ _))
  exact ⟨hidx, Nat.lt_succ_of_le
    ((Nat.add_assoc _ _ _).trans_le (Nat.add_le_add_left hstep (leafSlotsBaseOffOf h)))⟩

private inductive DecodedCode {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base ℓ₀ rootU1 u₀ count1 extLen : ℕ) (mem : ℕ → ℕ) (code : ℕ) : Prop
  | pool (sl : ℕ) (hsl : sl < count1)
      (hsrc : (ℓ₀ = 1 ∧ code = packSlotCode ((canonicalSchedule h).idBits ℓ₀ / 4) 1 0 sl) ∨
        (2 ≤ ℓ₀ ∧ ∃ idx < extLen,
          readExtSlotLvl (mkCanonicalSlotDecodeCfg h w base ℓ₀ rootU1 u₀) mem idx = 1 ∧
          readExtSlotIdx (mkCanonicalSlotDecodeCfg h w base ℓ₀ rootU1 u₀) mem idx = sl ∧
          code = packSlotCode ((canonicalSchedule h).idBits ℓ₀ / 4)
            ((canonicalSchedule h).depth + 1) 0 idx))
      (hoff : decodeSlotOff (mkCanonicalSlotDecodeCfg h w base ℓ₀ rootU1 u₀) mem code =
        decodePoolSlotOff (rootPoolEnv (canonicalTreeLayout h w base).fe) rootU1 sl mem)
  | inner (j u sl : ℕ) (h2 : 2 ≤ j) (hj : j < (canonicalSchedule h).depth)
      (hu : u < (canonicalSchedule h).numNodes j) (hsl : sl < (canonicalSchedule h).tableCap j)
      (hsrc : (ℓ₀ ≤ j ∧ ∃ r < subtreeCount (canonicalSchedule h) ℓ₀ j,
          u = (u₀ <<< ((canonicalSchedule h).cumBranchBits j -
            (canonicalSchedule h).cumBranchBits ℓ₀)) + r ∧
          code = packSlotCode ((canonicalSchedule h).idBits ℓ₀ / 4) j r sl) ∨
        (j < ℓ₀ ∧ ∃ idx < extLen,
          readExtSlotLvl (mkCanonicalSlotDecodeCfg h w base ℓ₀ rootU1 u₀) mem idx = j ∧
          readExtSlotIdx (mkCanonicalSlotDecodeCfg h w base ℓ₀ rootU1 u₀) mem idx = sl ∧
          code = packSlotCode ((canonicalSchedule h).idBits ℓ₀ / 4)
            ((canonicalSchedule h).depth + 1) 0 idx))
      (hoff : decodeSlotOff (mkCanonicalSlotDecodeCfg h w base ℓ₀ rootU1 u₀) mem code =
        innerSlotOff h j u sl)
  | leaf (r sl : ℕ)
      (hr : r < subtreeCount (canonicalSchedule h) ℓ₀ (canonicalSchedule h).depth)
      (hsl : sl < leafN (canonicalSchedule h))
      (hcode : code = packSlotCode ((canonicalSchedule h).idBits ℓ₀ / 4)
        (canonicalSchedule h).depth r sl)
      (hoff : decodeSlotOff (mkCanonicalSlotDecodeCfg h w base ℓ₀ rootU1 u₀) mem code =
        leafSlotOff h ((u₀ <<< ((canonicalSchedule h).cumBranchBits (canonicalSchedule h).depth -
          (canonicalSchedule h).cumBranchBits ℓ₀)) + r) sl)

private theorem decode_canonical_ext
    {U V n R p_min q_min p_max q_max w base ℓ₀ rootU1 u₀ count1 extLen idx : ℕ}
    {mem : ℕ → ℕ} (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hdesc : LevelDescTableRep (canonicalSchedule h) (canonicalLayoutOffsets (canonicalSchedule h))
      (canonicalTreeLayout h w base).mm.streamBase
      (canonicalTreeLayout h w base).dfs.descBaseOff
      (canonicalTreeLayout h w base).dfs.descFieldBits w
      (canonicalSchedule h).cap mem)
    (h2₀ : 2 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (hu₀ : u₀ < (canonicalSchedule h).numNodes ℓ₀)
    (hext : ExtTabValid (canonicalSchedule h)
      (mkCanonicalSlotDecodeCfg h w base ℓ₀ rootU1 u₀) ℓ₀ count1 extLen mem)
    (hidx : idx < extLen) (hidx_qb : idx < 2 ^ ((canonicalSchedule h).idBits ℓ₀ / 4)) :
    DecodedCode h w base ℓ₀ rootU1 u₀ count1 extLen mem
      (packSlotCode ((canonicalSchedule h).idBits ℓ₀ / 4)
        ((canonicalSchedule h).depth + 1) 0 idx) := by
  let P := canonicalSchedule h
  let qB := P.idBits ℓ₀ / 4
  let dec := mkCanonicalSlotDecodeCfg h w base ℓ₀ rootU1 u₀
  have hd2 : 2 ≤ P.depth := P.two_le_depth
  have hsb : dec.shiftBits = qB := rfl
  have hdep : dec.depth = P.depth := rfl
  obtain ⟨hs_eq, _, hℓ_eq⟩ :=
    slotCode_packSlotCode (ℓ := P.depth + 1) (Nat.two_pow_pos qB) hidx_qb
  obtain ⟨hj1, hj_lt, hc1, hc2⟩ := hext.entry_valid idx hidx
  set jE := readExtSlotLvl dec mem idx with hjE
  have hj1' : 1 ≤ jE := hj1
  have hne1 : ¬ P.depth + 1 ≤ 1 := by omega
  have hlt1 : ¬ P.depth + 1 < P.depth := by omega
  have heq1 : P.depth + 1 ≠ P.depth := by omega
  by_cases hje : jE = 1
  · refine .pool (readExtSlotIdx dec mem idx) (hc1 hje)
      (Or.inr ⟨h2₀, idx, hidx, hje, rfl, rfl⟩) ?_
    change decodeSlotOff dec mem (packSlotCode qB (P.depth + 1) 0 idx) = _
    dsimp only [decodeSlotOff]
    rw [hsb, hdep, hℓ_eq, hs_eq, ← hjE, ite_eq_right hne1, ite_eq_right hlt1,
      ite_eq_right heq1, ite_eq_left (show jE ≤ 1 by omega)]
    rfl
  · have hanc : u₀ >>> (P.cumBranchBits ℓ₀ - P.cumBranchBits jE) < P.numNodes jE := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
      exact hu₀.trans_eq (numNodes_eq_mul_two_pow_cumBranchFrom P hj_lt.le)
    have hdj : readLevelDescPure ⟨dec.streamBase, dec.descBaseOff, dec.descFieldBits, dec.w, jE⟩
        mem = mkCanonicalLevelDesc P (canonicalLayoutOffsets P) P.cap jE :=
      hdesc jE (hj_lt.trans_le hℓ₀).le
    refine .inner jE _ (readExtSlotIdx dec mem idx) (by omega) (hj_lt.trans_le hℓ₀) hanc
      (hc2 (by omega)) (Or.inr ⟨hj_lt, idx, hidx, rfl, rfl, rfl⟩) ?_
    change decodeSlotOff dec mem (packSlotCode qB (P.depth + 1) 0 idx) = _
    dsimp only [decodeSlotOff]
    rw [hsb, hdep, hℓ_eq, hs_eq, ← hjE, ite_eq_right hne1, ite_eq_right hlt1,
      ite_eq_right heq1, ite_eq_right (show ¬ jE ≤ 1 by omega), hdj]
    simp only [mkCanonicalLevelDesc, hj1', ↓reduceIte]
    rfl

private theorem decode_canonical
    {U V n R p_min q_min p_max q_max w base ℓ₀ rootU1 u₀ count1 extLen code : ℕ}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {mem : ℕ → ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hdesc : LevelDescTableRep (canonicalSchedule h) (canonicalLayoutOffsets (canonicalSchedule h))
      (canonicalTreeLayout h w base).mm.streamBase
      (canonicalTreeLayout h w base).dfs.descBaseOff
      (canonicalTreeLayout h w base).dfs.descFieldBits w
      (canonicalSchedule h).cap mem)
    (hpool : RootPoolRep V (rootPoolEnv (canonicalTreeLayout h w base).fe) counts vals mem)
    (h1 : 1 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (hru : rootU1 < (canonicalSchedule h).numNodes 1)
    (hu₀ : u₀ < (canonicalSchedule h).numNodes ℓ₀)
    (hcnt1 : count1 ≤ counts rootU1)
    (hext : ExtTabValid (canonicalSchedule h)
      (mkCanonicalSlotDecodeCfg h w base ℓ₀ rootU1 u₀) ℓ₀ count1 extLen mem)
    (hcode : CanonicalActiveCode (canonicalSchedule h)
      ((canonicalSchedule h).idBits ℓ₀ / 4) ℓ₀ count1 extLen code) :
    DecodedCode h w base ℓ₀ rootU1 u₀ count1 extLen mem code := by
  let P := canonicalSchedule h
  let qB := P.idBits ℓ₀ / 4
  let dec := mkCanonicalSlotDecodeCfg h w base ℓ₀ rootU1 u₀
  have hparts := canonical_slotCode_parts_lt_shiftBits h h1 hℓ₀
  have hd2 : 2 ≤ P.depth := P.two_le_depth
  have hsb : dec.shiftBits = qB := rfl
  have hdep : dec.depth = P.depth := rfl
  rcases hcode with ⟨hℓ1, sl, hsl, rfl⟩ | ⟨ℓ, r, sl, h2, h0ℓ, hℓd, hr, hsl, rfl⟩ |
      ⟨r, sl, hr, hsl, rfl⟩ | ⟨h2₀, idx, hidx, rfl⟩
  · have htc : counts rootU1 ≤ P.tableCap 1 := (hpool.root_bounds rootU1 hru).1
    obtain ⟨hs_eq, _, hℓ_eq⟩ := slotCode_packSlotCode (ℓ := 1) (Nat.two_pow_pos qB)
      ((hsl.trans_le (hcnt1.trans htc)).trans (hparts.tableCap_lt 1 (by omega) hd2))
    refine .pool sl hsl (Or.inl ⟨hℓ1, rfl⟩) ?_
    change decodeSlotOff dec mem (packSlotCode qB 1 0 sl) = _
    dsimp only [decodeSlotOff]
    rw [hsb, hℓ_eq, hs_eq, ite_eq_left (Nat.le_refl 1)]
    rfl
  · obtain ⟨hs_eq, hr_eq, hℓ_eq⟩ := slotCode_packSlotCode (ℓ := ℓ)
      (hr.trans (hparts.subtreeCount_lt ℓ h0ℓ hℓd.le)) (hsl.trans (hparts.tableCap_lt ℓ h0ℓ hℓd))
    have hdℓ : readLevelDescPure ⟨dec.streamBase, dec.descBaseOff, dec.descFieldBits, dec.w, ℓ⟩
        mem = mkCanonicalLevelDesc P (canonicalLayoutOffsets P) P.cap ℓ := hdesc ℓ hℓd.le
    refine .inner ℓ _ sl h2 hℓd (subNode_lt P h0ℓ hu₀ hr) hsl
      (Or.inl ⟨h0ℓ, r, hr, rfl, rfl⟩) ?_
    change decodeSlotOff dec mem (packSlotCode qB ℓ r sl) = _
    dsimp only [decodeSlotOff]
    rw [hsb, hdep, hℓ_eq, hr_eq, hs_eq, ite_eq_right (show ¬ ℓ ≤ 1 by omega),
      ite_eq_left (show ℓ < P.depth from hℓd), hdℓ]
    simp only [mkCanonicalLevelDesc, show 1 ≤ ℓ by omega, ↓reduceIte]
    rfl
  · obtain ⟨hs_eq, hr_eq, hℓ_eq⟩ := slotCode_packSlotCode (ℓ := P.depth)
      (hr.trans (hparts.subtreeCount_lt P.depth hℓ₀ le_rfl)) (hsl.trans hparts.leafN_lt)
    refine .leaf r sl hr hsl rfl ?_
    change decodeSlotOff dec mem (packSlotCode qB P.depth r sl) = _
    dsimp only [decodeSlotOff]
    rw [hsb, hdep, hℓ_eq, hr_eq, hs_eq, ite_eq_right (show ¬ P.depth ≤ 1 by omega),
      ite_eq_right (Nat.lt_irrefl P.depth), ite_eq_left rfl]
    rfl
  · exact decode_canonical_ext h hdesc h2₀ hℓ₀ hu₀ hext hidx
      ((hidx.trans_le hext.len_le_delta).trans hparts.extBound_lt)

private theorem validActive_of_ext {w totalBits : ℕ} {dec : SlotDecodeCfg} {mem : ℕ → ℕ}
    {idx : ℕ} (hd2 : 2 ≤ dec.depth) (hidx_qb : idx < 2 ^ dec.shiftBits)
    (hidx_cap : idx < dec.extTabCap)
    (hoff : decodeSlotOff dec mem (packSlotCode dec.shiftBits (dec.depth + 1) 0 idx) < totalBits)
    (h1 : readExtSlotLvl dec mem idx ≤ 1 →
      PoolSlotValid dec.pool dec.rootU1 (readExtSlotIdx dec mem idx) mem)
    (h2 : 2 ≤ readExtSlotLvl dec mem idx →
      let jExt := readExtSlotLvl dec mem idx
      let dj := readLevelDescPure
        ⟨dec.streamBase, dec.descBaseOff, dec.descFieldBits, dec.w, jExt⟩ mem
      jExt ≤ dec.depth ∧ dj.cumBranchBits ≤ dec.cumBranchBits1 ∧
        Fits w (dj.quotBits + dec.valBitsFull) ∧
        Fits w (dj.tableCap * (dj.quotBits + dec.valBitsFull))) :
    ValidActiveSlotCode w totalBits dec mem
      (packSlotCode dec.shiftBits (dec.depth + 1) 0 idx) := by
  obtain ⟨hs, _, hℓ⟩ :=
    slotCode_packSlotCode (ℓ := dec.depth + 1) (Nat.two_pow_pos dec.shiftBits) hidx_qb
  refine ⟨hoff, fun h => by omega, fun _ h => by omega, fun _ h => by omega, fun _ _ => ?_⟩
  dsimp only
  rw [hs]
  exact ⟨hidx_cap, h1, h2⟩

private theorem validActive_of_inner
    {U V n R p_min q_min p_max q_max w base ℓ₀ rootU1 u₀ extLen j u sl code : ℕ}
    {mem : ℕ → ℕ} (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hfit_tb : Fits w (layoutTotalBits h)) (hn_w : n < 2 ^ w)
    (hparts : SlotCodePartsLt (canonicalSchedule h) ℓ₀)
    (hext_qb : extLen < 2 ^ ((canonicalSchedule h).idBits ℓ₀ / 4))
    (hext_cap : extLen ≤ workMaxSubtreeItems (canonicalSchedule h))
    (h2 : 2 ≤ j) (hj : j < (canonicalSchedule h).depth)
    (hu : u < (canonicalSchedule h).numNodes j) (hsl : sl < (canonicalSchedule h).tableCap j)
    (hdj : readLevelDescPure ⟨(canonicalTreeLayout h w base).mm.streamBase,
        (canonicalTreeLayout h w base).dfs.descBaseOff,
        (canonicalTreeLayout h w base).dfs.descFieldBits, w, j⟩ mem =
      mkCanonicalLevelDesc (canonicalSchedule h) (canonicalLayoutOffsets (canonicalSchedule h))
        (canonicalSchedule h).cap j)
    (hsrc : (ℓ₀ ≤ j ∧ ∃ r < subtreeCount (canonicalSchedule h) ℓ₀ j,
        u = (u₀ <<< ((canonicalSchedule h).cumBranchBits j -
          (canonicalSchedule h).cumBranchBits ℓ₀)) + r ∧
        code = packSlotCode ((canonicalSchedule h).idBits ℓ₀ / 4) j r sl) ∨
      (j < ℓ₀ ∧ ∃ idx < extLen,
        readExtSlotLvl (mkCanonicalSlotDecodeCfg h w base ℓ₀ rootU1 u₀) mem idx = j ∧
        readExtSlotIdx (mkCanonicalSlotDecodeCfg h w base ℓ₀ rootU1 u₀) mem idx = sl ∧
        code = packSlotCode ((canonicalSchedule h).idBits ℓ₀ / 4)
          ((canonicalSchedule h).depth + 1) 0 idx))
    (hoff : decodeSlotOff (mkCanonicalSlotDecodeCfg h w base ℓ₀ rootU1 u₀) mem code =
      innerSlotOff h j u sl) :
    let dec := mkCanonicalSlotDecodeCfg h w base ℓ₀ rootU1 u₀
    ValidActiveSlotCode w (layoutTotalBits h) dec mem code ∧
      forestBitOffOf (canonicalSchedule h) ≤ decodeSlotOff dec mem code ∧
      decodeSlotOff dec mem code + valLowBitsOf h < layoutTotalBits h := by
  intro dec
  let P := canonicalSchedule h
  have hro := canonical_region_order h
  obtain ⟨hlo, _, hhi1, hhi2, hsb_le⟩ := innerSlot_bounds h h2 hj hu hsl
  have htb : decodeSlotOff dec mem code + valLowBitsOf h < layoutTotalBits h :=
    lt_of_eq_of_lt (congrArg (· + valLowBitsOf h) hoff)
      ((hhi1.trans hhi2).trans_lt hro.sl_lt_tb)
  have hstr_fit : Fits w (P.tableCap j * (Nat.clog 2 (P.quotUniv j) + Nat.clog 2 P.valBound)) :=
    Nat.lt_of_le_of_lt ((Nat.le_add_left _ _).trans hhi2) (Nat.lt_trans hro.sl_lt_tb hfit_tb)
  have hslot_fit := Nat.lt_of_le_of_lt hsb_le hstr_fit
  have hdj' : readLevelDescPure ⟨dec.streamBase, dec.descBaseOff, dec.descFieldBits, dec.w, j⟩
      mem = mkCanonicalLevelDesc P (canonicalLayoutOffsets P) P.cap j := hdj
  have hj' : j < dec.depth := hj
  refine ⟨?_, hro.fbo_pay.trans (hlo.trans_eq hoff.symm), htb⟩
  rcases hsrc with ⟨h0j, r, hr, rfl, rfl⟩ | ⟨hj0, idx, hidx, hje, _, rfl⟩
  · obtain ⟨_, hr_eq, hℓ_eq⟩ := slotCode_packSlotCode (qB := dec.shiftBits) (ℓ := j)
      (hr.trans (hparts.subtreeCount_lt j h0j hj.le)) (hsl.trans (hparts.tableCap_lt j h0j hj))
    change ValidActiveSlotCode w (layoutTotalBits h) dec mem (packSlotCode dec.shiftBits j r sl)
    refine ⟨(Nat.le_add_right _ _).trans_lt htb, fun hc => by omega, fun _ _ => ?_,
      fun _ hc => by omega, fun _ hc => by omega⟩
    dsimp only
    rw [hℓ_eq, hr_eq, hdj']
    simp only [mkCanonicalLevelDesc, show 1 ≤ j by omega, ↓reduceIte]
    exact ⟨P.cumBranchBits_mono h0j,
      (hu.trans_le ((P.numNodes_le_cap hj.le).trans_eq (canonicalSchedule_cap h))).trans hn_w,
      hslot_fit, hstr_fit⟩
  · have hje' : readExtSlotLvl dec mem idx = j := hje
    refine validActive_of_ext (dec := dec) P.two_le_depth (hidx.trans hext_qb)
      (hidx.trans_le hext_cap) ((Nat.le_add_right _ _).trans_lt htb)
      (fun hc => absurd hc (by omega)) (fun _ => ?_)
    dsimp only
    rw [hje', hdj']
    simp only [mkCanonicalLevelDesc, show 1 ≤ j by omega, ↓reduceIte]
    exact ⟨hj.le, P.cumBranchBits_mono hj0.le, hslot_fit, hstr_fit⟩

/-- Every `CanonicalActiveCode` satisfies `ValidActiveSlotCode` and decodes to a
`valLowBitsOf h`-bit slice inside `[forestBitOffOf P, layoutTotalBits h)` with
`decodeSlotOff dec mem code + valLowBitsOf h < layoutTotalBits h`. -/
theorem validActiveSlotCode_and_bounds_of_canonical
    {U V n R p_min q_min p_max q_max w base ℓ₀ rootU1 u₀ count1 extLen code : ℕ}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {mem : ℕ → ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    (hdesc : LevelDescTableRep (canonicalSchedule h) (canonicalLayoutOffsets (canonicalSchedule h))
      (canonicalTreeLayout h w base).mm.streamBase
      (canonicalTreeLayout h w base).dfs.descBaseOff
      (canonicalTreeLayout h w base).dfs.descFieldBits w
      (canonicalSchedule h).cap mem)
    (hpool : RootPoolRep V (rootPoolEnv (canonicalTreeLayout h w base).fe) counts vals mem)
    (h1 : 1 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (hru : rootU1 < (canonicalSchedule h).numNodes 1)
    (hu₀ : u₀ < (canonicalSchedule h).numNodes ℓ₀)
    (hcnt1 : count1 ≤ counts rootU1)
    (hext : ExtTabValid (canonicalSchedule h)
      (mkCanonicalSlotDecodeCfg h w base ℓ₀ rootU1 u₀) ℓ₀ count1 extLen mem)
    (hcode : CanonicalActiveCode (canonicalSchedule h)
      ((canonicalSchedule h).idBits ℓ₀ / 4) ℓ₀ count1 extLen code) :
    let P := canonicalSchedule h
    let dec := mkCanonicalSlotDecodeCfg h w base ℓ₀ rootU1 u₀
    ValidActiveSlotCode w (layoutTotalBits h) dec mem code ∧
      forestBitOffOf P ≤ decodeSlotOff dec mem code ∧
      decodeSlotOff dec mem code + valLowBitsOf h < layoutTotalBits h := by
  intro P dec
  have hparts := canonical_slotCode_parts_lt_shiftBits h h1 hℓ₀
  obtain ⟨_, hfit_tb, _⟩ := fits_layoutTotalBits_and_space h hU hV
  have hro := canonical_region_order h
  have hn2 := h.two_le_n
  have h2nU := h.two_mul_n_le_univ
  have hn_w : n < 2 ^ w := by omega
  have hext_qb : extLen < 2 ^ (P.idBits ℓ₀ / 4) := hext.len_le_delta.trans_lt hparts.extBound_lt
  have hext_cap : extLen ≤ workMaxSubtreeItems P := hext.len_le_cap h1 hℓ₀
  have hd2 : 2 ≤ dec.depth := P.two_le_depth
  rcases decode_canonical h hdesc hpool h1 hℓ₀ hru hu₀ hcnt1 hext hcode with
    ⟨sl, hsl, hsrc, hoff⟩ | ⟨j, u, sl, h2, hj, hu, hsl, hsrc, hoff⟩ | ⟨r, sl, hr, hsl, rfl, hoff⟩
  · obtain ⟨hlo, hhi⟩ := poolSlot_bounds h hpool hru (hsl.trans_le hcnt1)
    have htb : decodeSlotOff dec mem code + valLowBitsOf h < layoutTotalBits h :=
      lt_of_eq_of_lt (congrArg (· + valLowBitsOf h) hoff)
        (hhi.trans_lt (hro.pay_sl.trans_lt hro.sl_lt_tb))
    have hpv := poolSlotValid_of_rep hpool hru (hsl.trans_le hcnt1)
    refine ⟨?_, hlo.trans_eq hoff.symm, htb⟩
    rcases hsrc with ⟨hℓ1, rfl⟩ | ⟨_, idx, hidx, hje, hse, rfl⟩
    · have htc : counts rootU1 ≤ P.tableCap 1 := (hpool.root_bounds rootU1 hru).1
      obtain ⟨hs_eq, _, hℓ_eq⟩ := slotCode_packSlotCode (qB := dec.shiftBits) (ℓ := 1)
        (Nat.two_pow_pos _)
        ((hsl.trans_le (hcnt1.trans htc)).trans (hparts.tableCap_lt 1 (by omega) P.two_le_depth))
      change ValidActiveSlotCode w (layoutTotalBits h) dec mem (packSlotCode dec.shiftBits 1 0 sl)
      exact ⟨(Nat.le_add_right _ _).trans_lt htb, fun _ => by rwa [hs_eq],
        fun hc => by omega, fun hc => by omega, fun hc => by omega⟩
    · have hje' : readExtSlotLvl dec mem idx = 1 := hje
      have hse' : readExtSlotIdx dec mem idx = sl := hse
      exact validActive_of_ext (dec := dec) hd2 (hidx.trans hext_qb) (hidx.trans_le hext_cap)
        ((Nat.le_add_right _ _).trans_lt htb)
        (fun _ => by rwa [hse']) (fun hc => absurd hc (by omega))
  · exact validActive_of_inner h hfit_tb hn_w hparts hext_qb hext_cap h2 hj hu hsl
      (hdesc j hj.le) hsrc hoff
  · have hu := subNode_lt P hℓ₀ hu₀ hr
    obtain ⟨hidx, hhi⟩ := leafSlot_bounds h hu hsl
    have htb := lt_of_eq_of_lt (congrArg (· + valLowBitsOf h) hoff) hhi
    have hprod : P.numNodes P.depth * leafN P ≤ n :=
      (Nat.mul_le_mul_left _ (leafN_le_nFloor P)).trans
        ((P.numNodes_mul_nFloor_le_cap le_rfl).trans_eq (canonicalSchedule_cap h))
    obtain ⟨hs_eq, hr_eq, hℓ_eq⟩ := slotCode_packSlotCode (qB := dec.shiftBits) (ℓ := dec.depth)
      (hr.trans (hparts.subtreeCount_lt P.depth hℓ₀ le_rfl)) (hsl.trans hparts.leafN_lt)
    refine ⟨?_, hro.fbo_pay.trans (hro.pay_sl.trans ((Nat.le_add_right _ _).trans_eq hoff.symm)),
      htb⟩
    change ValidActiveSlotCode w (layoutTotalBits h) dec mem
      (packSlotCode dec.shiftBits dec.depth r sl)
    refine ⟨(Nat.le_add_right _ _).trans_lt htb, fun hc => by omega, fun _ hc => by omega,
      fun _ _ => ?_, fun _ hc => by omega⟩
    dsimp only
    rw [hr_eq, hs_eq]
    exact ⟨(hu.trans_le ((P.numNodes_le_cap le_rfl).trans_eq (canonicalSchedule_cap h))).trans hn_w,
      (hidx.trans_le hprod).trans hn_w⟩

private theorem strided_disj {b i j s o wd : ℕ} (hne : i ≠ j) (hwd : o + wd ≤ s) :
    b + i * s + o + wd ≤ b + j * s + o ∨ b + j * s + o + wd ≤ b + i * s + o := by
  have ht := StrideOmega.mul_trichotomy i j s
  omega

private theorem innerSlot_disj {U V n R p_min q_min p_max q_max j₁ u₁ sl₁ j₂ u₂ sl₂ : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (h2₁ : 2 ≤ j₁) (hj₁ : j₁ < (canonicalSchedule h).depth)
    (hu₁ : u₁ < (canonicalSchedule h).numNodes j₁) (hsl₁ : sl₁ < (canonicalSchedule h).tableCap j₁)
    (h2₂ : 2 ≤ j₂) (hj₂ : j₂ < (canonicalSchedule h).depth)
    (hu₂ : u₂ < (canonicalSchedule h).numNodes j₂) (hsl₂ : sl₂ < (canonicalSchedule h).tableCap j₂)
    (hne : j₁ = j₂ → u₁ = u₂ → sl₁ ≠ sl₂) :
    innerSlotOff h j₁ u₁ sl₁ + valLowBitsOf h ≤ innerSlotOff h j₂ u₂ sl₂ ∨
      innerSlotOff h j₂ u₂ sl₂ + valLowBitsOf h ≤ innerSlotOff h j₁ u₁ sl₁ := by
  let P := canonicalSchedule h
  by_cases hju : j₁ = j₂ ∧ u₁ = u₂
  · rcases hju with ⟨rfl, rfl⟩
    let qb := Nat.clog 2 (P.quotUniv j₁)
    let slotB := qb + Nat.clog 2 P.valBound
    exact strided_disj (b := innerLevelBase h j₁ + u₁ * (P.tableCap j₁ * slotB)) (s := slotB)
      (o := qb) (hne rfl rfl) (Nat.add_le_add_left (valLowBitsOf_le h).1 qb)
  · obtain ⟨_, ha₁, hb₁, _, _⟩ := innerSlot_bounds h h2₁ hj₁ hu₁ hsl₁
    obtain ⟨_, ha₂, hb₂, _, _⟩ := innerSlot_bounds h h2₂ hj₂ hu₂ hsl₂
    have hd := level_slot_disj (baseOf := innerLevelBase h)
      (strideOf := fun j => P.tableCap j * (Nat.clog 2 (P.quotUniv j) + Nat.clog 2 P.valBound))
      (fun hlt => innerPayload_end_le h 0 0 h2₁ hj₁ hlt ⟨u₁, hu₁⟩)
      (fun hgt => innerPayload_end_le h 0 0 h2₂ hj₂ hgt ⟨u₂, hu₂⟩)
      (fun he hu => hju ⟨he, hu⟩) ha₁ hb₁
    exact hd.imp (fun hle => hle.trans ha₂) (fun hle => hb₂.trans hle)

/-- Distinct `CanonicalActiveCode` values decode to ordered-disjoint `valLowBitsOf h`-bit physical
slices across all `1 ≤ V` (including `valLowBitsOf h = 0`), matching
`Bitstream.readBitsAt_writeBitsAt_of_disjoint`. -/
theorem decodeSlotOff_disj_of_canonical_ne
    {U V n R p_min q_min p_max q_max w base ℓ₀ rootU1 u₀ count1 extLen code₁ code₂ : ℕ}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {mem : ℕ → ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hdesc : LevelDescTableRep (canonicalSchedule h) (canonicalLayoutOffsets (canonicalSchedule h))
      (canonicalTreeLayout h w base).mm.streamBase
      (canonicalTreeLayout h w base).dfs.descBaseOff
      (canonicalTreeLayout h w base).dfs.descFieldBits w
      (canonicalSchedule h).cap mem)
    (hpool : RootPoolRep V (rootPoolEnv (canonicalTreeLayout h w base).fe) counts vals mem)
    (h1 : 1 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (hru : rootU1 < (canonicalSchedule h).numNodes 1)
    (hu₀ : u₀ < (canonicalSchedule h).numNodes ℓ₀)
    (hcnt1 : count1 ≤ counts rootU1)
    (hext : ExtTabValid (canonicalSchedule h)
      (mkCanonicalSlotDecodeCfg h w base ℓ₀ rootU1 u₀) ℓ₀ count1 extLen mem)
    (hc₁ : CanonicalActiveCode (canonicalSchedule h)
      ((canonicalSchedule h).idBits ℓ₀ / 4) ℓ₀ count1 extLen code₁)
    (hc₂ : CanonicalActiveCode (canonicalSchedule h)
      ((canonicalSchedule h).idBits ℓ₀ / 4) ℓ₀ count1 extLen code₂)
    (hne : code₁ ≠ code₂) :
    let dec := mkCanonicalSlotDecodeCfg h w base ℓ₀ rootU1 u₀
    decodeSlotOff dec mem code₁ + valLowBitsOf h ≤ decodeSlotOff dec mem code₂ ∨
      decodeSlotOff dec mem code₂ + valLowBitsOf h ≤ decodeSlotOff dec mem code₁ := by
  dsimp only
  let P := canonicalSchedule h
  let pe := rootPoolEnv (canonicalTreeLayout h w base).fe
  have hro := canonical_region_order h
  have hlf : ∀ u sl, leafSlotsBaseOffOf h ≤ leafSlotOff h u sl := fun _ _ => Nat.le_add_right _ _
  have hd₁ := decode_canonical h hdesc hpool h1 hℓ₀ hru hu₀ hcnt1 hext hc₁
  have hd₂ := decode_canonical h hdesc hpool h1 hℓ₀ hru hu₀ hcnt1 hext hc₂
  rcases hd₁ with ⟨s₁, hs₁, hsrc₁, ho₁⟩ | ⟨j₁, u₁, s₁, h2₁, hj₁, hu₁, hs₁, hsrc₁, ho₁⟩ |
      ⟨r₁, s₁, _, hs₁, rfl, ho₁⟩ <;>
    rcases hd₂ with ⟨s₂, hs₂, hsrc₂, ho₂⟩ | ⟨j₂, u₂, s₂, h2₂, hj₂, hu₂, hs₂, hsrc₂, ho₂⟩ |
      ⟨r₂, s₂, _, hs₂, rfl, ho₂⟩ <;>
    rw [ho₁, ho₂]
  · obtain ⟨_, _, hinj⟩ := poolSlotOf_spec hpool hru (hs₁.trans_le hcnt1)
    refine strided_disj (b := pe.valPoolBitOff) (i := poolSlotOf pe mem rootU1 s₁)
      (j := poolSlotOf pe mem rootU1 s₂) (s := pe.valBits) (o := 0) (fun he => ?_)
      ((Nat.zero_add _).trans_le (valLowBitsOf_le h).1)
    obtain rfl : s₁ = s₂ := (hinj rootU1 s₂ hru (hs₂.trans_le hcnt1) he).2
    rcases hsrc₁ with ⟨_, rfl⟩ | ⟨_, i₁, hi₁, hj₁, hs₁', rfl⟩ <;>
      rcases hsrc₂ with ⟨_, rfl⟩ | ⟨_, i₂, hi₂, hj₂, hs₂', rfl⟩
    · exact hne rfl
    · omega
    · omega
    · exact hne (congrArg (packSlotCode _ _ 0)
        (hext.entry_inj i₁ hi₁ i₂ hi₂ (hj₁.trans hj₂.symm) (hs₁'.trans hs₂'.symm)))
  · exact Or.inl ((poolSlot_bounds h hpool hru (hs₁.trans_le hcnt1)).2.trans
      (innerSlot_bounds h h2₂ hj₂ hu₂ hs₂).1)
  · exact Or.inl ((poolSlot_bounds h hpool hru (hs₁.trans_le hcnt1)).2.trans
      (hro.pay_sl.trans (hlf _ _)))
  · exact Or.inr ((poolSlot_bounds h hpool hru (hs₂.trans_le hcnt1)).2.trans
      (innerSlot_bounds h h2₁ hj₁ hu₁ hs₁).1)
  · refine innerSlot_disj h h2₁ hj₁ hu₁ hs₁ h2₂ hj₂ hu₂ hs₂ ?_
    rintro rfl rfl rfl
    rcases hsrc₁ with ⟨_, r₁, _, hu₁', rfl⟩ | ⟨_, i₁, hi₁, hj₁', hs₁', rfl⟩ <;>
      rcases hsrc₂ with ⟨_, r₂, _, hu₂', rfl⟩ | ⟨_, i₂, hi₂, hj₂', hs₂', rfl⟩
    · exact hne (congrArg (fun r => packSlotCode _ _ r _)
        (Nat.add_left_cancel (hu₁'.symm.trans hu₂')))
    · omega
    · omega
    · exact hne (congrArg (packSlotCode _ _ 0)
        (hext.entry_inj i₁ hi₁ i₂ hi₂ (hj₁'.trans hj₂'.symm) (hs₁'.trans hs₂'.symm)))
  · obtain ⟨_, _, hb₁, hb₂, _⟩ := innerSlot_bounds h h2₁ hj₁ hu₁ hs₁
    exact Or.inl (hb₁.trans (hb₂.trans (hlf _ _)))
  · exact Or.inr ((poolSlot_bounds h hpool hru (hs₂.trans_le hcnt1)).2.trans
      (hro.pay_sl.trans (hlf _ _)))
  · obtain ⟨_, _, hb₁, hb₂, _⟩ := innerSlot_bounds h h2₂ hj₂ hu₂ hs₂
    exact Or.inr (hb₁.trans (hb₂.trans (hlf _ _)))
  · let sh := u₀ <<< (P.cumBranchBits P.depth - P.cumBranchBits ℓ₀)
    have hs₁' : s₁ < leafN P := hs₁
    have hs₂' : s₂ < leafN P := hs₂
    refine strided_disj (b := leafSlotsBaseOffOf h) (i := (sh + r₁) * leafN P + s₁)
      (j := (sh + r₂) * leafN P + s₂) (s := Spillover.memBits (leafX P) (leafN P))
      (o := 0) (fun he => ?_) ((Nat.zero_add _).trans_le (valLowBitsOf_le h).2)
    have htu := StrideOmega.mul_trichotomy (sh + r₁) (sh + r₂) (leafN P)
    have hr_eq : r₁ = r₂ := by omega
    have hs_eq : s₁ = s₂ := by omega
    exact hne (by rw [hr_eq, hs_eq])

/-! ## Section 5: Closed Non-Vacuity Witnesses -/

/-- Closed existence witness at the weak boundary `U = V = 2 ^ (2 * L)` and `n = R = 2 ^ L` with
`4 ≤ depth`, `1 ≤ valLowBitsOf h`, and a `w`-bit well-formed memory state covering
`totalSpaceWords h w`, holding a populated canonical `LevelDescTableRep`, and reading `0` on every
bitstream slice starting at or above `forestBitOffOf P`. -/
theorem exists_canonical_desc_witness :
    ∃ (L : ℕ) (h : ValidRegime (2 ^ (2 * L)) (2 ^ (2 * L)) (2 ^ L) (2 ^ L) 1 1 1 1)
      (s : Memory.State),
      let w := 2 * L
      let P := canonicalSchedule h
      let tl := canonicalTreeLayout h w 0
      4 ≤ P.depth ∧ 1 ≤ valLowBitsOf h ∧ 0 + totalSpaceWords h w ≤ s.frontier ∧
      Memory.WellFormed w s ∧
      LevelDescTableRep P (canonicalLayoutOffsets P) tl.mm.streamBase tl.dfs.descBaseOff
        tl.dfs.descFieldBits w P.cap s.mem ∧
      (∀ off wd, forestBitOffOf P ≤ off → readBitsAt tl.mm.streamBase off wd w s.mem = 0) := by
  obtain ⟨L, h₀, _, hd4⟩ := exists_validRegime_four_le_depth
  let w := 2 * L
  let h : ValidRegime (2 ^ w) (2 ^ w) (2 ^ L) (2 ^ L) 1 1 1 1 :=
    { h₀ with val_pos := Nat.one_le_two_pow }
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w 0
  obtain ⟨hfb1, hfb_w⟩ := canonical_descFieldBits_bounds h le_rfl
  obtain ⟨_, _, hsp_lt⟩ := fits_layoutTotalBits_and_space h le_rfl le_rfl
  have hst_eq : tl.mm.streamBase + packedWords (layoutTotalBits h) 1 w = totalSpaceWords h w :=
    (canonical_streamBase_add_eq (w := w) (base := 0) h).trans (Nat.zero_add _)
  have hbuild : ∀ m ≤ P.depth + 1, ∃ s : Memory.State,
      s.frontier = totalSpaceWords h w ∧ Memory.WellFormed w s ∧
      (∀ ℓ < m, readLevelDescPure ⟨tl.mm.streamBase, tl.dfs.descBaseOff, tl.dfs.descFieldBits,
          w, ℓ⟩ s.mem = mkCanonicalLevelDesc P (canonicalLayoutOffsets P) P.cap ℓ) ∧
      (∀ off wd, forestBitOffOf P ≤ off →
        readBitsAt tl.mm.streamBase off wd w s.mem = 0) := by
    intro m
    induction m with
    | zero =>
      exact fun _ => ⟨⟨fun _ => 0, totalSpaceWords h w⟩, rfl,
        ⟨hsp_lt.trans (validRegime_eight_mul_n_mul_w_lt_two_pow h le_rfl),
          fun _ => Nat.two_pow_pos _⟩,
        fun _ hℓ => (Nat.not_lt_zero _ hℓ).elim, fun _ _ _ => readBitSlice_zero rfl rfl⟩
    | succ m ih =>
      intro hm
      have hmd : m ≤ P.depth := Nat.lt_succ_iff.mp hm
      obtain ⟨s₀, hfr₀, hwf₀, hprev, hzero⟩ := ih (Nat.le_of_succ_le hm)
      have hbd_f : descBaseOffOf P + (m + 1) * (24 * descFieldBits P) ≤ forestBitOffOf P :=
        desc_row_le_forest h hmd
      obtain ⟨hfr₁, hwf₁, hrd₁, hkeep⟩ := (writeLevelDesc_framedTriple
        (totalBits := layoutTotalBits h)
        (loc := ⟨tl.mm.streamBase, tl.dfs.descBaseOff, tl.dfs.descFieldBits, w, m⟩)
        rfl hfb1 hfb_w (canonical_levelDescFieldsLt h hmd)
        (hbd_f.trans (forestBitOff_lt_layoutTotalBits h).le) hwf₀
        (hst_eq.le.trans_eq hfr₀.symm)).post
      refine ⟨_, hfr₁.trans hfr₀, hwf₁, fun ℓ hℓ => ?_,
        fun off wd hoff => (hkeep off wd (Or.inr (hbd_f.trans hoff))).trans (hzero off wd hoff)⟩
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hℓ) with rfl | hlt
      · exact hrd₁
      · refine readLevelDescPure_eq_of_enc fun k => ?_
        have := k.isLt
        rw [← hprev ℓ hlt, encLevelDesc_readLevelDescPure]
        dsimp only at hkeep ⊢
        exact hkeep _ _ (Or.inl (by stride_omega))
  obtain ⟨s, hfr_eq, hwf, hprev, hzero⟩ := hbuild (P.depth + 1) le_rfl
  have hln_pos : 1 ≤ leafN P := P.nLow_pos le_rfl
  have h2nl : 2 * leafN P < 2 ^ w := two_mul_leafN_lt_univ h
  have hvb : P.valBound = 2 ^ w := canonicalSchedule_valBound h
  have hdiv2 : 2 ^ 1 ≤ leafX P / leafN P := (Nat.le_div_iff_mul_le hln_pos).mpr
    ((h2nl.le.trans_eq hvb.symm).trans (Nat.le_mul_of_pos_left _ (P.quotUniv_pos P.depth)))
  have hlv1 : 1 ≤ valLowBitsOf h := Nat.le_min.mpr
    ⟨Nat.clog_pos Nat.one_lt_two (show 1 < P.valBound by omega), by
      change 1 ≤ Spillover.memBits (leafX P) (leafN P)
      rw [Spillover.memBits_eq_log_div]
      exact (Nat.le_log_iff_pow_le Nat.one_lt_two (by omega)).mpr hdiv2⟩
  exact ⟨L, h, s,
    hd4.trans_eq ((canonicalSchedule_depth h₀).trans (canonicalSchedule_depth h).symm),
    hlv1, (Nat.zero_add _).le.trans_eq hfr_eq.symm, hwf,
    fun ℓ hℓ => hprev ℓ (Nat.lt_succ_of_le hℓ), hzero⟩

/-- Closed, unconditional witness at the weak boundary `U = V = 2 ^ w` and `ℓ₀ = 2` exercising
`valLowBitsOf_le_w`, `val_high_lt_descFieldBits`, the four canonical arithmetic bounds,
`canonical_slotDecodeLayout`, and `buildSlotDecodeCfg_canonical_spec` on a populated `LevelDesc`
table. -/
private example :
    ∃ (U n w : ℕ) (h : ValidRegime U U n n 1 1 1 1) (s : Memory.State),
      let P := canonicalSchedule h
      let dec := mkCanonicalSlotDecodeCfg h w 0 2 0 0
      let inp := BuildSlotDecodeInput.ofLayout (canonicalTreeLayout h w 0) 2 0 0
      1 ≤ valLowBitsOf h ∧ valLowBitsOf h ≤ w ∧
      (U - 1) >>> valLowBitsOf h < 2 ^ descFieldBits P ∧
      P.idBits 1 ≤ ptrBitsOf P ∧ 2 * workMaxSubtreeItems P ≤ P.numNodes 1 ∧
      2 * P.delta 2 * P.depth ≤ P.nFloor 2 ∧
      (P.depth - 2 + 1) * P.nFloor 2 ≤
        2 * ∑ j ∈ Finset.Icc 2 P.depth, subtreeCount P 2 j * P.nFloor j ∧
      SlotDecodeLayout w (layoutTotalBits h) dec s ∧
      BuildSlotDecodeCfgPre w inp s ∧
      Memory.FramedTriple w s (buildSlotDecodeCfgGenProg inp) 48 ∅
        (fun r t => r = dec ∧ t = s) := by
  obtain ⟨L, h, s, _, hlv1, hfr, _, hdesc, _⟩ := exists_canonical_desc_witness
  let P := canonicalSchedule h
  have h12 : 1 ≤ 2 := by decide
  obtain ⟨hpre, hft⟩ := buildSlotDecodeCfg_canonical_spec (rootU1 := 0) (u₀ := 0)
    h le_rfl le_rfl hfr hdesc h12 P.two_le_depth
  exact ⟨2 ^ (2 * L), 2 ^ L, 2 * L, h, s, hlv1, valLowBitsOf_le_w h le_rfl,
    val_high_lt_descFieldBits h (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos),
    canonical_idBits_one_le_ptrBits h, canonical_two_mul_workMax_le_numNodes_one h,
    canonical_two_delta_mul_depth_le_nFloor h P.two_le_depth,
    canonical_levels_mul_nFloor_le_two_sum h P.two_le_depth,
    canonical_slotDecodeLayout h le_rfl le_rfl hfr h12 P.two_le_depth (P.numNodes_pos 1),
    hpre, hft⟩

/-- Closed, unconditional witness at `U = V = 2 ^ w` and `ℓ₀ = 2` (with `1 ≤ valLowBitsOf h`)
pairing the populated `LevelDesc` table with an empty `RootPoolRep` and exercising
`canonical_slotCode_parts_lt_shiftBits`, `validActiveSlotCode_and_bounds_of_canonical`, and
`decodeSlotOff_disj_of_canonical_ne` on two distinct positive-width leaf slot codes. -/
private example :
    ∃ (U n w : ℕ) (h : ValidRegime U U n n 1 1 1 1) (s : Memory.State),
      let P := canonicalSchedule h
      let dec := mkCanonicalSlotDecodeCfg h w 0 2 0 0
      let c₀ := packSlotCode (P.idBits 2 / 4) P.depth 0 0
      let c₁ := packSlotCode (P.idBits 2 / 4) P.depth 0 1
      SlotCodePartsLt P 2 ∧
      ValidActiveSlotCode w (layoutTotalBits h) dec s.mem c₀ ∧
      ValidActiveSlotCode w (layoutTotalBits h) dec s.mem c₁ ∧
      decodeSlotOff dec s.mem c₀ ≠ decodeSlotOff dec s.mem c₁ := by
  obtain ⟨L, h, s, _, hlv1, hfr, _, hdesc, hzero⟩ := exists_canonical_desc_witness
  let w := 2 * L
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w 0
  obtain ⟨ho1, ho2, ho3, ho4, _⟩ := rootOff_le tl.fe
  have hdir0 (idx : ℕ) : readDirField (rootPoolEnv tl.fe) s.mem idx = 0 :=
    hzero _ _ ((ho1.trans (ho2.trans (ho3.trans ho4))).trans (Nat.le_add_right _ _))
  have hK : 1 ≤ tl.fe.slabSize := (canonical_rootForestEnvValid h le_rfl le_rfl hfr).slabSize_ge
  have hpool : RootPoolRep (2 ^ w) (rootPoolEnv tl.fe) (fun _ => 0) (fun _ _ => 0) s.mem :=
    ⟨Finset.sum_const_zero.trans_le (Nat.zero_le _),
     by rw [hdir0, hdir0, Nat.zero_mul, Nat.add_zero, Finset.sum_const_zero],
     fun _ _ => ⟨Nat.zero_le _, Nat.le_of_eq (by rw [hdir0, Nat.zero_mul]),
       lt_of_eq_of_lt (Nat.zero_sub _) (Nat.mul_pos Nat.two_pos hK),
       fun _ hi => (Nat.not_lt_zero _ hi).elim⟩,
     fun _ _ _ hj => (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq hj (hdir0 _))).elim,
     fun _ hs => (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq hs (hdir0 _))).elim,
     fun _ _ _ ho => (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq ho (Nat.zero_sub _))).elim,
     fun _ ht => (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq ht (hdir0 _))).elim⟩
  have h6 : 6 ≤ P.nFloor P.depth := (canonicalSchedule_concentrationReady h).six_le_nFloor _ le_rfl
  have h2d : 2 * P.delta P.depth ≤ P.nFloor P.depth :=
    canonicalSchedule_two_mul_delta_le_nFloor h le_rfl
  have hln2 : 2 ≤ leafN P := by
    rw [leafN, TreeSchedule.nLow,
      ite_eq_right (Nat.ne_of_gt (Nat.zero_lt_two.trans_le P.two_le_depth))]
    omega
  have hext : ExtTabValid P (mkCanonicalSlotDecodeCfg h w 0 2 0 0) 2 0 0 s.mem :=
    ⟨Nat.zero_le _, fun _ hi => (Nat.not_lt_zero _ hi).elim,
      fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  have h12 : 1 ≤ 2 := by decide
  have hc (k : ℕ) (hk : k < 2) : CanonicalActiveCode P (P.idBits 2 / 4) 2 0 0
      (packSlotCode (P.idBits 2 / 4) P.depth 0 k) :=
    Or.inr (Or.inr (Or.inl ⟨0, k, Nat.two_pow_pos _, hk.trans_le hln2, rfl⟩))
  have hdisj := decodeSlotOff_disj_of_canonical_ne h hdesc hpool h12 P.two_le_depth
    (P.numNodes_pos 1) (P.numNodes_pos 2) le_rfl hext (hc 0 (by decide)) (hc 1 (by decide))
    (Nat.ne_of_lt (Nat.add_lt_add_right (Nat.add_lt_add_right Nat.zero_lt_one _) _))
  refine ⟨2 ^ w, 2 ^ L, w, h, s, canonical_slotCode_parts_lt_shiftBits h h12 P.two_le_depth,
    (validActiveSlotCode_and_bounds_of_canonical h le_rfl le_rfl hdesc hpool h12 P.two_le_depth
      (P.numNodes_pos 1) (P.numNodes_pos 2) le_rfl hext (hc 0 (by decide))).1,
    (validActiveSlotCode_and_bounds_of_canonical h le_rfl le_rfl hdesc hpool h12 P.two_le_depth
      (P.numNodes_pos 1) (P.numNodes_pos 2) le_rfl hext (hc 1 (by decide))).1,
    hdisj.elim (fun hle => Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hlv1) hle))
      (fun hle => (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hlv1) hle)).symm)⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeHarvest

end
