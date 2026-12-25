/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.Canonical
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.StorageNode
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.Base
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool.Push
import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.NodeSlackBounds
import CslibFrontier.Foundations.Data.Nat.Power
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Level-1 Root Storage Forest: Layout, Invariants, and Bit-Budget Accounting

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024];
[arXiv:2310.20536v1, Sections 5.2, 5.3, and 5.6](https://arxiv.org/html/2310.20536v1#S5)).
Formalizes the bitstream-packed level-1 root storage forest layout, validity, and representation
invariants integrating `N_1 = P.numNodes 1` SWAR B+-tree slices (`RootBTree.Base`), dense
per-root `(key, quot)` arrays, per-root `(count, insCount)` headers, and the shared value pool
(`RootPool.Push`), leaving point operations, initialization, insertions, and deletions to
downstream `RootStorage` modules under `#5349`:

* Level-1 root SWAR B+-tree schedule parameters (`rootBTreeEnv`), excess-key split-potential
  invariant (`ValidRootSlice`), and uniform `ValidRegime` word-packing bounds
  (`canonical_rootBTree_bounds`, `ValidRootSlice.alloc_and_height_lt`,
  `ValidRootSlice.toBTreeSliceRep`).
* Combined forest environment (`RootForestEnv`, `14`-word `WordEncoding`), bitstream layout offsets
  (`rootForestBits`), `ValidRegime` validity (`RootForestEnvValid`, `canonicalRootForestEnv_valid`),
  child environment projections (`RootForestEnvValid.slice`, `RootForestEnvValid.pool`), and
  explicit `O(R)` bit-budget comparison (`rootForestBits_le_allRootTablesBits_add`).
* Potential and representation invariants (`rootForestPot`, `RootForestCoreRep`, `RootStorageRep`)
  refining `Fin (P.numNodes 1) → StorageTable`.

## Main definitions

* `RootStorage.rootBTreeFpBits`, `RootStorage.rootBTreeValLaneBits`,
  `RootStorage.rootBTreeNodeMetaBits`, `RootStorage.rootBTreeTMin`, `RootStorage.rootBTreeNSlice`,
  `RootStorage.rootBTreeEnv`, `RootStorage.rootBTreeSliceBits`, `RootStorage.ValidRootSlice`:
  concrete level-1 root SWAR B+-tree parameters and split-potential invariant.
* `RootStorage.RootForestEnv`, `RootStorage.RootForestEnvValid`,
  `RootStorage.canonicalRootForestEnv`: runtime level-1 forest descriptor and validity structure.
* `RootStorage.rootHdrBits`, `RootStorage.oneSliceBits`, `RootStorage.rootPoolDirFieldsOf`,
  `RootStorage.rootCountOff`, `RootStorage.rootInsCountOff`, `RootStorage.rootSlicesOff`,
  `RootStorage.rootSliceOff`, `RootStorage.rootKeyArrOff`, `RootStorage.rootKeySlotOff`,
  `RootStorage.rootQuotArrOff`, `RootStorage.rootQuotSlotOff`, `RootStorage.rootPoolOff`,
  `RootStorage.rootPoolValOff`, `RootStorage.rootForestMetaBits`, `RootStorage.rootForestBits`,
  `RootStorage.rootSliceEnv`, `RootStorage.rootPoolEnv`, `RootStorage.readRootCount`,
  `RootStorage.readRootInsCount`, `RootStorage.readRootKey`, `RootStorage.readRootQuot`:
  bitstream layout offsets, child environments, and pure field accessors.
* `RootStorage.rootCountsOf`, `RootStorage.rootForestPot`, `RootStorage.rootMapPrefix`,
  `RootStorage.rootMapOf`, `RootStorage.RootForestCoreRep`, `RootStorage.RootStorageRep`:
  forest potential, key-to-slot locator, and `StorageTable` refinement invariants.

## Main results

* `RootStorage.canonical_rootBTree_bounds`, `RootStorage.ValidRootSlice.alloc_and_height_lt`,
  `RootStorage.ValidRootSlice.toBTreeSliceRep`, `RootStorage.validRootSlice_toBTreeSliceRep`:
  level-1 root B+-tree bounds and slice conversion (including transport to a canonical
  `RootForestEnv`).
* `RootStorage.RootForestEnvValid.slice`, `RootStorage.RootForestEnvValid.pool`,
  `RootStorage.canonicalRootForestEnv_valid`, `RootStorage.rootForestBits_le_allRootTablesBits_add`,
  `RootStorage.canonical_root_caps_pos`: child validity, `ValidRegime` instantiation, `O(R)`
  bit-budget theorem, and positivity of level-1 table and value-pool capacities.

## Implementation notes

* Projection, unfolding, and basic non-degeneracy lemmas (`RootStorage.btreeSliceBits_rootBTreeEnv`,
  `RootStorage.validRootSlice_zero`, `RootStorage.btreeSliceBits_rootSliceEnv`,
  `RootStorage.poolDirFields_rootPoolEnv`, `RootStorage.RootForestEnvValid.of_frontier`,
  `RootStorage.RootForestEnvValid.ptrBits_pos`, `RootStorage.RootForestEnvValid.fpBits_pos`,
  `RootStorage.RootForestEnvValid.valLaneBits_pos`,
  `RootStorage.RootForestEnvValid.four_tMin_le_pow`,
  `RootStorage.RootForestEnvValid.nodeMetaBits_le`, `RootStorage.RootForestEnvValid.w_ge`).

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool
open Finset

/-! ## Section 1: Concrete Level-1 Root SWAR B+-Tree Parameters (`ValidRootSlice`) -/

/-- Fingerprint width `I_1 = P.idBits 1` of each level-1 root SWAR B+-tree. -/
@[expose] def rootBTreeFpBits (P : TreeSchedule) : ℕ :=
  P.idBits 1

/-- Value / child-pointer lane width `⌈log₂(tableCap 1 + 2)⌉ + 8` of each level-1 root SWAR
B+-tree. -/
@[expose] def rootBTreeValLaneBits (P : TreeSchedule) : ℕ :=
  Nat.clog 2 (P.tableCap 1 + 2) + 8

/-- Node metadata bit width `I_1 + 8` of each level-1 root SWAR B+-tree. -/
@[expose] def rootBTreeNodeMetaBits (P : TreeSchedule) : ℕ :=
  P.idBits 1 + 8

/-- Minimum degree `tMin = max 8 ⌊log₂(max U 2) / (16 * (I_1 + 10))⌋` of each level-1 root SWAR
B+-tree, ensuring a full node fits in `≤ log₂ U ≤ w` bits while `height < hMaxBTree = 42`. -/
@[expose] def rootBTreeTMin (P : TreeSchedule) : ℕ :=
  max 8 (Nat.log 2 (max P.univ 2) / (16 * (P.idBits 1 + 10)))

/-- Slice node capacity `⌊8 * tableCap 1 / (tMin - 1)⌋ + 64` per level-1 root SWAR B+-tree,
accommodating up to `2 * tableCap 1` lazy insertions between compactions. -/
@[expose] def rootBTreeNSlice (P : TreeSchedule) : ℕ :=
  (8 * P.tableCap 1) / (rootBTreeTMin P - 1) + 64

/-- Construct the `BTreeSliceEnv` for a level-1 root slice at `sliceBitOff`. -/
@[expose] def rootBTreeEnv (P : TreeSchedule) (w streamBase sliceBitOff : ℕ) : BTreeSliceEnv where
  w := w
  streamBase := streamBase
  sliceBitOff := sliceBitOff
  fpBits := rootBTreeFpBits P
  valLaneBits := rootBTreeValLaneBits P
  nodeMetaBits := rootBTreeNodeMetaBits P
  tMin := rootBTreeTMin P

/-- Bit width of one level-1 root SWAR B+-tree slice. -/
@[expose] def rootBTreeSliceBits (P : TreeSchedule) : ℕ :=
  btreeSliceBits (rootBTreeEnv P 0 0 0) (rootBTreeNSlice P)

@[simp]
theorem btreeSliceBits_rootBTreeEnv (P : TreeSchedule) (w streamBase sliceBitOff : ℕ) :
    btreeSliceBits (rootBTreeEnv P w streamBase sliceBitOff) (rootBTreeNSlice P) =
      rootBTreeSliceBits P := rfl

/-- Slice-level ordered-map and excess-key split-potential invariant for a level-1 root SWAR
B+-tree after `insCount` insertions since its last compaction. -/
@[expose] def ValidRootSlice (P : TreeSchedule) (insCount : ℕ) (sl : BTreeSlice)
    (mapFn : ℕ → Option ℕ) : Prop :=
  (sl.alloc = 0 ∧ mapFn = fun _ => none) ∨
  (1 ≤ sl.alloc ∧
    ∃ T : BTreeTree,
      T.rootIdx = sl.root ∧
      (rootBTreeTMin P - 2) * (sl.alloc - 1) + 2 * T.potential (rootBTreeTMin P) ≤ 2 * insCount ∧
      ValidSubtree true (rootBTreeFpBits P) (rootBTreeValLaneBits P) (rootBTreeTMin P)
        sl.alloc sl.nodes 0 (2 ^ rootBTreeFpBits P - 1) mapFn T)

/-- An empty zero-allocated `BTreeSlice` satisfies `ValidRootSlice` for the empty partial map. -/
theorem validRootSlice_zero (P : TreeSchedule) (insCount : ℕ) (nodes : ℕ → BTreeNode) :
    ValidRootSlice P insCount ⟨0, 0, nodes⟩ (fun _ => none) :=
  Or.inl ⟨rfl, rfl⟩

private theorem canonical_targetSize_one {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    let r := redundancyRatio n R
    targetSize n U r (treeDepth U r) 1 = (Nat.log 2 U) ^ 9 ∧
    (canonicalSchedule h).numNodes 1 * (Nat.log 2 U) ^ 9 ≤ n := by
  intro r
  obtain ⟨hT_pos, hT_le⟩ := canonical_target_bounds h
  have h1k : 1 < treeDepth U r := two_le_treeDepth U r
  have h1d : 1 < (canonicalSchedule h).depth := (canonicalSchedule_depth h).symm ▸ h1k
  have hT1 : targetSize n U r (treeDepth U r) 1 = (Nat.log 2 U) ^ 9 := by
    rw [targetSize_eq_levelScale_pow le_rfl]
    dsimp only [levelScale]
    rw [ite_eq_left h1k]
    rfl
  obtain ⟨hNT1, _⟩ := numNodes_mul_targetSize_bounds (hT_pos 1 h1k.le) (hT_le 1 h1k.le)
  rw [← canonicalSchedule_numNodes_eq h h1d.le, hT1] at hNT1
  exact ⟨hT1, hNT1⟩

private theorem canonical_s1_t1_bounds {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    let P := canonicalSchedule h
    let s₁ := Nat.log 2 U
    let t₁ := Nat.log 2 s₁
    300 ≤ t₁ ∧ 2 ^ t₁ ≤ s₁ ∧ s₁ < 2 ^ (t₁ + 1) ∧
    s₁ ^ 9 ≤ P.nFloor 1 ∧ P.nFloor 1 < 2 * s₁ ^ 9 ∧
    36 ≤ P.idBits 1 ∧ P.idBits 1 ≤ 40 * t₁ := by
  intro P s₁ t₁
  have hs₁_pow : 2 ^ 250 * 2 ^ 50 ≤ s₁ :=
    (two_pow_300_le_thresholdLogN q_min p_max).trans
      (h.thresholdLogN_le_log.trans h.log_univ_bounds.1)
  have hs₁_ge2 : 2 ≤ s₁ := (by decide : 2 ≤ 2 ^ 4).trans
    (((Nat.pow_le_pow_right Nat.two_pos (by decide : 4 ≤ 250)).trans
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos 50))).trans hs₁_pow)
  have hlog_add : ∀ a b x : ℕ, 2 ^ a * 2 ^ b ≤ x → a + b ≤ Nat.log 2 x := fun a b x hx =>
    (Nat.le_log_iff_pow_le Nat.one_lt_two
      (Nat.ne_of_gt (lt_of_lt_of_le (Nat.mul_pos (Nat.two_pow_pos a) (Nat.two_pow_pos b)) hx))).mpr
      (by rwa [Nat.pow_add])
  have ht₁_ge : 300 ≤ t₁ := hlog_add 250 50 s₁ hs₁_pow
  have h2t₁ : 2 ^ t₁ ≤ s₁ := Nat.pow_log_le_self 2 (by omega)
  have hs₁_lt : s₁ < 2 ^ (t₁ + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two s₁
  obtain ⟨hT_pos, hT_le⟩ := canonical_target_bounds h
  have h1k : 1 < treeDepth U (redundancyRatio n R) := two_le_treeDepth U (redundancyRatio n R)
  obtain ⟨hT1, _⟩ := canonical_targetSize_one h
  obtain ⟨hnf1_lo, hnf1_hi⟩ := targetSize_le_nFloor_and_lt (hT_pos 1 h1k.le) (hT_le 1 h1k.le)
  have hnf1_lo' : s₁ ^ 9 ≤ P.nFloor 1 := by
    change (Nat.log 2 U) ^ 9 ≤ (canonicalSchedule h).nFloor 1
    rw [canonicalSchedule_nFloor_eq h 1, ← hT1]
    exact hnf1_lo
  have hnf1_hi' : P.nFloor 1 < 2 * s₁ ^ 9 := by
    change (canonicalSchedule h).nFloor 1 < 2 * (Nat.log 2 U) ^ 9
    rw [canonicalSchedule_nFloor_eq h 1, ← hT1]
    exact hnf1_hi
  have hnf1_pos : 1 ≤ P.nFloor 1 := (Nat.one_le_pow 9 s₁ (by omega)).trans hnf1_lo'
  have hid_eq : P.idBits 1 = 4 * Nat.clog 2 (2 * P.nFloor 1) := by
    change (canonicalSchedule h).idBits 1 = 4 * Nat.clog 2 (2 * (canonicalSchedule h).nFloor 1)
    rw [canonicalSchedule_idBits_eq h 1]
    dsimp only [idBits]
    rw [← canonicalSchedule_nFloor_eq h 1, max_eq_left hnf1_pos]
  have hcl_le : Nat.clog 2 (2 * P.nFloor 1) ≤ 10 * t₁ := by
    refine Nat.clog_le_of_le_pow ?_
    calc 2 * P.nFloor 1 ≤ 4 * s₁ ^ 9 := by omega
      _ ≤ 2 ^ 2 * (2 ^ (t₁ + 1)) ^ 9 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hs₁_lt.le 9)
      _ = 2 ^ (9 * t₁ + 11) := by
        rw [← Nat.pow_mul, ← Nat.pow_add]
        congr 1
        ring
      _ ≤ 2 ^ (10 * t₁) := Nat.pow_le_pow_right Nat.two_pos (by omega)
  have hcl_ge : 9 ≤ Nat.clog 2 (2 * P.nFloor 1) := by
    by_contra hlt
    have := (Nat.le_pow_clog Nat.one_lt_two (2 * P.nFloor 1)).trans
      (Nat.pow_le_pow_right Nat.two_pos (by omega : Nat.clog 2 (2 * P.nFloor 1) ≤ 8))
    have : 2 ^ 9 ≤ s₁ ^ 9 := Nat.pow_le_pow_left hs₁_ge2 9
    omega
  refine ⟨ht₁_ge, h2t₁, hs₁_lt, hnf1_lo', hnf1_hi', ?_, ?_⟩ <;> omega

private theorem canonical_tMin_div_bounds {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    let P := canonicalSchedule h
    let s₁ := Nat.log 2 U
    let D := 16 * (P.idBits 1 + 10)
    D ≤ s₁ / D ∧ rootBTreeTMin P = s₁ / D ∧ 8 ≤ rootBTreeTMin P ∧
    s₁ ≤ (rootBTreeTMin P) ^ 3 ∧ P.tableCap 1 ≤ 4 * s₁ ^ 9 := by
  intro P s₁ D
  obtain ⟨ht₁_ge, h2t₁, _, _, hnf1_hi, _, hid1_le⟩ := canonical_s1_t1_bounds h
  have hU4 : 4 ≤ U := by linarith [h.two_le_n, h.two_mul_n_le_univ]
  have hmaxU : max P.univ 2 = U :=
    (canonicalSchedule_univ h).symm ▸ max_eq_left (by omega : 2 ≤ U)
  have hD_sq : D ^ 2 ≤ s₁ := by
    have hD_le : D ≤ 656 * Nat.log 2 s₁ := by
      change 16 * ((canonicalSchedule h).idBits 1 + 10) ≤ 656 * Nat.log 2 (Nat.log 2 U)
      omega
    have h656 : 656 * Nat.log 2 s₁ ≤ (Nat.log 2 s₁) ^ 3 := by
      have : 656 ≤ (Nat.log 2 s₁) ^ 2 :=
        (by norm_num : 656 ≤ 300 ^ 2).trans (Nat.pow_le_pow_left ht₁_ge 2)
      calc 656 * Nat.log 2 s₁ ≤ (Nat.log 2 s₁) ^ 2 * Nat.log 2 s₁ := Nat.mul_le_mul_right _ this
        _ = (Nat.log 2 s₁) ^ 3 := (pow_succ _ 2).symm
    calc D ^ 2 ≤ ((Nat.log 2 s₁) ^ 3) ^ 2 := Nat.pow_le_pow_left (hD_le.trans h656) 2
      _ = (Nat.log 2 s₁) ^ 6 := by rw [← Nat.pow_mul]
      _ ≤ 2 ^ Nat.log 2 s₁ := Nat.pow_le_two_pow (by decide) (by
          dsimp only [s₁]
          omega)
      _ ≤ s₁ := h2t₁
  have hD_ge8 : 8 ≤ D := by
    dsimp only [D]
    omega
  have hD_div : D ≤ s₁ / D := (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [sq] at hD_sq)
  have htMin_eq : rootBTreeTMin P = s₁ / D := by
    dsimp only [rootBTreeTMin]
    rw [hmaxU]
    exact max_eq_right (hD_ge8.trans hD_div)
  have h8 : 8 ≤ rootBTreeTMin P := htMin_eq ▸ (hD_ge8.trans hD_div)
  have hs₁_cub : s₁ ≤ (rootBTreeTMin P) ^ 3 := by
    have hdiv_lt : s₁ < (s₁ / D + 1) * D := by
      have hdm := Nat.div_add_mod s₁ D
      have hmod := Nat.mod_lt s₁ (by omega : 0 < D)
      nlinarith
    rw [← htMin_eq] at hdiv_lt hD_div
    calc s₁ ≤ (rootBTreeTMin P + 1) * D := hdiv_lt.le
      _ ≤ (rootBTreeTMin P + 1) * rootBTreeTMin P := Nat.mul_le_mul_left _ hD_div
      _ ≤ (2 * rootBTreeTMin P) * rootBTreeTMin P := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * (rootBTreeTMin P) ^ 2 := by ring
      _ ≤ rootBTreeTMin P * (rootBTreeTMin P) ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = (rootBTreeTMin P) ^ 3 := (pow_succ' _ 2).symm
  have hd1 : P.delta 1 < P.nFloor 1 :=
    P.delta_lt_nFloor 1 le_rfl (by linarith [P.two_le_depth])
  have htc1_le : P.tableCap 1 ≤ 4 * s₁ ^ 9 := by
    have h1 : P.tableCap 1 ≤ P.nFloor 1 + P.delta 1 := by
      dsimp only [TreeSchedule.tableCap]
      rw [ite_eq_left rfl]
      exact Nat.sub_le _ _
    have : P.nFloor 1 < 2 * s₁ ^ 9 := hnf1_hi
    omega
  exact ⟨hD_div, htMin_eq, h8, hs₁_cub, htc1_le⟩

private theorem rootBTreeValLaneBits_le {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    let P := canonicalSchedule h
    Nat.clog 2 (P.tableCap 1 + 2) ≤ P.idBits 1 + 1 ∧ rootBTreeValLaneBits P ≤ P.idBits 1 + 9 := by
  intro P
  have h1d : 1 < P.depth := (canonicalSchedule_depth h).symm ▸ two_le_treeDepth _ _
  have htc1_id : P.tableCap 1 ≤ 2 ^ P.idBits 1 := by
    dsimp only [TreeSchedule.tableCap]
    rw [ite_eq_left rfl]
    exact (Nat.sub_le _ _).trans (P.nHigh_le_two_pow_idBits 1 le_rfl h1d.le)
  have hcl : Nat.clog 2 (P.tableCap 1 + 2) ≤ P.idBits 1 + 1 := by
    refine Nat.clog_le_of_le_pow ?_
    have h2_id : 2 ≤ 2 ^ P.idBits 1 := ((by norm_num : 2 ≤ 256 ^ 9).trans
      (nFloor_ge_pow_256 h h1d.le)).trans
      ((Nat.le_add_right _ _).trans (P.nHigh_le_two_pow_idBits 1 le_rfl h1d.le))
    calc P.tableCap 1 + 2 ≤ 2 ^ P.idBits 1 + 2 ^ P.idBits 1 := Nat.add_le_add htc1_id h2_id
      _ = 2 ^ (P.idBits 1 + 1) := by rw [← two_mul, pow_succ']
  exact ⟨hcl, by
    dsimp only [rootBTreeValLaneBits]
    omega⟩

/-- Parameter and word-packing bounds for `rootBTreeEnv (canonicalSchedule h)` across all
`ValidRegime` whenever `U ≤ 2 ^ w`. -/
theorem canonical_rootBTree_bounds {U V n R p_min q_min p_max q_max w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hfitU : U ≤ 2 ^ w) :
    let P := canonicalSchedule h
    let e := rootBTreeEnv P w 0 0
    8 ≤ e.tMin ∧ 1 ≤ e.fpBits ∧ 1 ≤ e.valLaneBits ∧ 1 ≤ e.nodeMetaBits ∧
    64 ≤ rootBTreeNSlice P ∧ P.tableCap 1 + 1 < 2 ^ e.valLaneBits ∧
    4 * e.tMin ≤ 2 ^ e.nodeMetaBits ∧ 2 * e.tMin < 2 ^ (e.fpBits + 2) ∧
    rootBTreeNSlice P < 2 ^ e.valLaneBits ∧ 2 ^ e.valLaneBits < 2 * e.tMin ^ 41 ∧
    e.nodeMetaBits ≤ w ∧ 2 * (2 * e.tMin) * (e.fpBits + 2) ≤ w ∧
    (2 * e.tMin + 1) * e.valLaneBits ≤ w := by
  intro P e
  obtain ⟨-, -, _, hnf1_lo, -, hid1_36, _⟩ := canonical_s1_t1_bounds h
  obtain ⟨hD_div, htMin_eq, h8, hs₁_cub, htc1_le⟩ := canonical_tMin_div_bounds h
  have hs₁_w : Nat.log 2 U ≤ w :=
    (Nat.log_mono_right hfitU).trans_eq (Nat.log_pow Nat.one_lt_two w)
  change e.tMin = Nat.log 2 U / (16 * (P.idBits 1 + 10)) at htMin_eq
  change 8 ≤ e.tMin at h8
  change Nat.log 2 U ≤ e.tMin ^ 3 at hs₁_cub
  have hs_id : Nat.log 2 U ≤ 2 ^ P.idBits 1 := (Nat.le_self_pow (by decide) _).trans
    (hnf1_lo.trans ((Nat.le_add_right _ _).trans
      (P.nHigh_le_two_pow_idBits 1 le_rfl (Nat.le_of_succ_le P.two_le_depth))))
  have hl1 : 1 ≤ Nat.log 2 U :=
    (by decide : 1 ≤ 8).trans (h8.trans (htMin_eq ▸ Nat.div_le_self _ _))
  have hvl_pow : 2 ^ e.valLaneBits < 2 * e.tMin ^ 41 := by
    have h32 : 2 ^ Nat.clog 2 (P.tableCap 1 + 2) * 2 ^ 8 ≤ e.tMin ^ 32 :=
      (by nlinarith only [Nat.pow_clog_le_mul Nat.one_lt_two (by omega : P.tableCap 1 + 2 ≠ 0),
          htc1_le, Nat.one_le_pow 9 _ hl1] :
        2 ^ Nat.clog 2 (P.tableCap 1 + 2) * 2 ^ 8 ≤ 2 ^ 12 * (Nat.log 2 U) ^ 9).trans
        ((Nat.mul_le_mul ((by decide : 2 ^ 12 ≤ 8 ^ 5).trans (Nat.pow_le_pow_left h8 5))
          (Nat.pow_le_pow_left hs₁_cub 9)).trans_eq (by rw [← Nat.pow_mul, ← Nat.pow_add]))
    have ht_pos : 1 ≤ rootBTreeTMin P := (by decide : 1 ≤ 8).trans h8
    dsimp only [e, rootBTreeEnv, rootBTreeValLaneBits] at h32 ⊢
    rw [Nat.pow_add, two_mul]
    exact h32.trans_lt ((Nat.pow_le_pow_right ht_pos (by decide : 32 ≤ 41)).trans_lt
      (Nat.lt_add_of_pos_left (Nat.one_le_pow 41 (rootBTreeTMin P) ht_pos)))
  have ht_lt : e.tMin < Nat.log 2 U := htMin_eq ▸ Nat.div_lt_self hl1
    ((by decide : 1 < 16 * 10).trans_le (Nat.mul_le_mul_left 16 (Nat.le_add_left 10 _)))
  have h4t : 4 * e.tMin ≤ 2 ^ e.nodeMetaBits := by
    dsimp only [e, rootBTreeEnv, rootBTreeNodeMetaBits]
    rw [Nat.pow_add]
    exact (Nat.mul_comm 4 _).le.trans
      (Nat.mul_le_mul (ht_lt.le.trans hs_id) (by decide : 4 ≤ 2 ^ 8))
  have h2t : 2 * e.tMin < 2 ^ (e.fpBits + 2) := by
    dsimp only [e, rootBTreeEnv, rootBTreeFpBits]
    rw [Nat.pow_add, show (2 : ℕ) ^ 2 = 4 by decide]
    nlinarith only [show rootBTreeTMin P < 2 ^ P.idBits 1 from ht_lt.trans_le hs_id]
  have h2k_w : 2 * (2 * e.tMin) * (e.fpBits + 2) ≤ w := by
    have heq : 2 * (2 * e.tMin) * (e.fpBits + 2) = e.tMin * (4 * (P.idBits 1 + 2)) := by
      dsimp only [e, rootBTreeEnv, rootBTreeFpBits]
      ring
    exact heq ▸ (htMin_eq ▸ (Nat.mul_le_mul_left _ (by omega : 4 * (P.idBits 1 + 2) ≤
      16 * (P.idBits 1 + 10))).trans (Nat.div_mul_le_self _ _)).trans hs₁_w
  have hvl_le : e.valLaneBits ≤ P.idBits 1 + 9 := (rootBTreeValLaneBits_le h).2
  have h2v_w : (2 * e.tMin + 1) * e.valLaneBits ≤ w :=
    ((Nat.mul_le_mul (by omega : 2 * e.tMin + 1 ≤ 3 * e.tMin) hvl_le).trans_eq (by ring)).trans
      ((htMin_eq ▸ (Nat.mul_le_mul_left _ (by omega : 3 * (P.idBits 1 + 9) ≤
        16 * (P.idBits 1 + 10))).trans (Nat.div_mul_le_self _ _)).trans hs₁_w)
  have hnm_w : e.nodeMetaBits ≤ w := (by omega : P.idBits 1 + 8 ≤ 16 * (P.idBits 1 + 10)).trans
    (hD_div.trans ((Nat.div_le_self _ _).trans hs₁_w))
  have hv_lb : (P.tableCap 1 + 2) * 256 ≤ 2 ^ e.valLaneBits := by
    dsimp only [e, rootBTreeEnv, rootBTreeValLaneBits]
    rw [Nat.pow_add, show (2 : ℕ) ^ 8 = 256 by decide]
    exact Nat.mul_le_mul_right 256 (Nat.le_pow_clog Nat.one_lt_two (P.tableCap 1 + 2))
  have h1_8 : (1 : ℕ) ≤ 8 := by decide
  exact ⟨h8, (by decide : 1 ≤ 36).trans hid1_36, h1_8.trans (Nat.le_add_left 8 _),
    h1_8.trans (Nat.le_add_left 8 _), Nat.le_add_left 64 _,
    (by omega : P.tableCap 1 + 1 < (P.tableCap 1 + 2) * 256).trans_le hv_lb, h4t, h2t,
    ((Nat.add_le_add_right (Nat.div_le_self (8 * P.tableCap 1) (rootBTreeTMin P - 1)) 64).trans_lt
      (by omega)).trans_le hv_lb, hvl_pow, hnm_w, h2k_w, h2v_w⟩

/-- Bounded-allocation and height-<42 eliminator for `ValidRootSlice` at `canonicalSchedule h`
whenever `insCount ≤ 2 * P.tableCap 1`. -/
theorem ValidRootSlice.alloc_and_height_lt {U V n R p_min q_min p_max q_max insCount : ℕ}
    {sl : BTreeSlice} {mapFn : ℕ → Option ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hins : insCount ≤ 2 * (canonicalSchedule h).tableCap 1)
    (hv : ValidRootSlice (canonicalSchedule h) insCount sl mapFn) :
    let P := canonicalSchedule h
    sl.alloc + hMaxBTree + 4 < rootBTreeNSlice P ∧
    ((sl.alloc = 0 ∧ mapFn = fun _ => none) ∨
      (1 ≤ sl.alloc ∧
        ∃ T : BTreeTree,
          T.rootIdx = sl.root ∧
          T.height < hMaxBTree ∧
          (rootBTreeTMin P - 2) * (sl.alloc - 1) + 2 * T.potential (rootBTreeTMin P) ≤
            2 * insCount ∧
          ValidSubtree true (rootBTreeFpBits P) (rootBTreeValLaneBits P) (rootBTreeTMin P)
            sl.alloc sl.nodes 0 (2 ^ rootBTreeFpBits P - 1) mapFn T)) := by
  intro P
  obtain ⟨h8, -, -, -, -, -, -, -, hns_lt, hvl_41, -, -, -⟩ :=
    canonical_rootBTree_bounds (w := U) h Nat.lt_two_pow_self.le
  have h8t : 8 ≤ rootBTreeTMin P := h8
  rcases hv with ⟨h0, hmap0⟩ | ⟨ha_pos, T, hrt, hpot, hT⟩
  · refine ⟨by
      dsimp only [rootBTreeNSlice]
      rw [h0, hMaxBTree_eq]
      exact (by decide : 0 + 42 + 4 < 64).trans_le (Nat.le_add_left 64 _), Or.inl ⟨h0, hmap0⟩⟩
  · have hinsP : insCount ≤ 2 * P.tableCap 1 := hins
    have hpotP : (rootBTreeTMin P - 2) * (sl.alloc - 1) + 2 * T.potential (rootBTreeTMin P) ≤
        2 * insCount := hpot
    have hmul : (sl.alloc - 1) * (rootBTreeTMin P - 1) ≤ 8 * P.tableCap 1 := by
      calc (sl.alloc - 1) * (rootBTreeTMin P - 1)
          ≤ (sl.alloc - 1) * (2 * (rootBTreeTMin P - 2)) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = 2 * ((rootBTreeTMin P - 2) * (sl.alloc - 1)) := by ring
        _ ≤ 2 * (2 * insCount) := by omega
        _ ≤ 8 * P.tableCap 1 := by omega
    have hdiv : sl.alloc - 1 ≤ (8 * P.tableCap 1) / (rootBTreeTMin P - 1) :=
      (Nat.le_div_iff_mul_le (by omega)).mpr hmul
    have halloc_lt : sl.alloc + hMaxBTree + 4 < rootBTreeNSlice P := by
      dsimp only [rootBTreeNSlice]
      rw [hMaxBTree_eq]
      omega
    have hht_lt : T.height < hMaxBTree := by
      by_contra hge
      have h42 : 42 ≤ T.height := by
        rw [hMaxBTree_eq] at hge
        omega
      have hleaf_ge : 2 * (rootBTreeTMin P) ^ 41 ≤ T.leafCount :=
        (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) (by omega))).trans
          (hT.two_mul_pow_height_sub_one_le_leafCount (by omega) (by omega))
      have halloc_pow : sl.alloc < 2 * (rootBTreeTMin P) ^ 41 :=
        (by omega : sl.alloc < rootBTreeNSlice P).trans (hns_lt.trans hvl_41)
      have := (hT.leafCount_le_card_nodeSet).2.trans hT.card_nodeSet_le_alloc
      omega
    exact ⟨halloc_lt, Or.inr ⟨ha_pos, T, hrt, hht_lt, hpot, hT⟩⟩

/-- Convert a `ValidRootSlice` at `canonicalSchedule h` directly into `BTreeSliceRep` along with
the headroom bound `sl.alloc + hMaxBTree + 4 < rootBTreeNSlice P`. -/
theorem ValidRootSlice.toBTreeSliceRep {U V n R p_min q_min p_max q_max w streamBase sliceBitOff
    insCount : ℕ} {sl : BTreeSlice} {mapFn : ℕ → Option ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hins : insCount ≤ 2 * (canonicalSchedule h).tableCap 1)
    (hv : ValidRootSlice (canonicalSchedule h) insCount sl mapFn) :
    sl.alloc + hMaxBTree + 4 < rootBTreeNSlice (canonicalSchedule h) ∧
    BTreeSliceRep (rootBTreeEnv (canonicalSchedule h) w streamBase sliceBitOff)
      (rootBTreeNSlice (canonicalSchedule h)) sl mapFn := by
  obtain ⟨hlt, hcases⟩ := hv.alloc_and_height_lt h hins
  refine ⟨hlt, by omega, ?_⟩
  rcases hcases with ⟨h0, hmap⟩ | ⟨ha, T, hrt, hht, _, hT⟩
  · exact Or.inl ⟨h0, hmap⟩
  · exact Or.inr ⟨ha, T, hrt, hht, hT⟩

/-! ## Section 2: Level-1 Root Forest Environment, Offsets, and `O(R)` Bit Budget -/

/-- Runtime layout descriptor for the entire level-1 root storage forest (`N_1` SWAR B+-tree
slices, dense per-root `(key, quot)` arrays, per-root `(count, insCount)` headers, and the shared
`RootPoolEnv`). -/
structure RootForestEnv where
  /-- Machine word width `w`. -/
  w : ℕ
  /-- Base word address of the unified bitstream. -/
  streamBase : ℕ
  /-- Starting bit offset of the level-1 root storage forest inside the unified bitstream. -/
  forestBitOff : ℕ
  /-- Number of level-1 roots `N_1 = P.numNodes 1`. -/
  numRoots : ℕ
  /-- Per-root table capacity `m_1 = P.tableCap 1`. -/
  tableCap1 : ℕ
  /-- Shared value-pool capacity `C_pool = P.rootValPoolCap`. -/
  poolCap : ℕ
  /-- Shared value-pool slab size `K = P.rootSlabSize`. -/
  slabSize : ℕ
  /-- Directory and count pointer bit width `ptrBits = ⌈log₂(n + 2)⌉`. -/
  ptrBits : ℕ
  /-- Level-1 quotient bit width `⌈log₂(P.quotUniv 1)⌉`. -/
  quot1Bits : ℕ
  /-- Value bit width `⌈log₂ V⌉`. -/
  valBits : ℕ
  /-- Root B+-tree fingerprint width `I_1 = P.idBits 1`. -/
  fpBits : ℕ
  /-- Root B+-tree value/pointer lane width `rootBTreeValLaneBits P`. -/
  valLaneBits : ℕ
  /-- Root B+-tree minimum degree `rootBTreeTMin P`. -/
  tMin : ℕ
  /-- Root B+-tree slice node capacity `rootBTreeNSlice P`. -/
  nSlice : ℕ
  deriving DecidableEq

/-- Faithful `14`-word encoding of `RootForestEnv`. -/
word_enc_structure encRootForestEnv : RootForestEnv where
  w : wordWords, streamBase : wordWords, forestBitOff : wordWords, numRoots : wordWords,
  tableCap1 : wordWords, poolCap : wordWords, slabSize : wordWords, ptrBits : wordWords,
  quot1Bits : wordWords, valBits : wordWords, fpBits : wordWords, valLaneBits : wordWords,
  tMin : wordWords, nSlice : wordWords

instance : WordEncoding RootForestEnv := ⟨14, encRootForestEnv⟩

/-- Header bit width `2 * numRoots * ptrBits` storing `(count, insCount)` per root. -/
@[expose, wram_arith] def rootHdrBits (fe : RootForestEnv) : ℕ := 2 * fe.numRoots * fe.ptrBits

/-- Bit width of one root SWAR B+-tree slice in `fe`. -/
@[expose, wram_arith] def oneSliceBits (fe : RootForestEnv) : ℕ := 2 * fe.valLaneBits +
    fe.nSlice * ((fe.fpBits + 8) + 2 * fe.tMin * (fe.fpBits + 2) + 2 * fe.tMin * fe.valLaneBits)

/-- Number of `ptrBits` fields in the shared `RootPoolEnv` directory (`slabSize ≥ 1`). -/
@[expose, wram_arith] def rootPoolDirFieldsOf (fe : RootForestEnv) : ℕ := 2 + fe.numRoots +
    fe.numRoots * (fe.tableCap1 / fe.slabSize + 1) +
    2 * (fe.poolCap / fe.slabSize + 1) +
    fe.numRoots * (2 * fe.slabSize) +
    2 * (2 * fe.numRoots * fe.slabSize + 2)

/-- Bit offset of active count `count` for root `u₁`. -/
@[expose, wram_arith] def rootCountOff (fe : RootForestEnv) (u₁ : ℕ) : ℕ :=
  fe.forestBitOff + (2 * u₁) * fe.ptrBits

/-- Bit offset of lazy insertion counter `insCount` for root `u₁`. -/
@[expose, wram_arith] def rootInsCountOff (fe : RootForestEnv) (u₁ : ℕ) : ℕ :=
  fe.forestBitOff + (2 * u₁ + 1) * fe.ptrBits

/-- Starting bit offset of the `numRoots` B+-tree slices inside `fe`. -/
@[expose, wram_arith] def rootSlicesOff (fe : RootForestEnv) : ℕ :=
  fe.forestBitOff + rootHdrBits fe

/-- Starting bit offset of root `u₁`'s B+-tree slice inside `fe`. -/
@[expose, wram_arith] def rootSliceOff (fe : RootForestEnv) (u₁ : ℕ) : ℕ :=
  rootSlicesOff fe + u₁ * oneSliceBits fe

/-- Starting bit offset of the dense local key array inside `fe`. -/
@[expose, wram_arith] def rootKeyArrOff (fe : RootForestEnv) : ℕ :=
  rootSlicesOff fe + fe.numRoots * oneSliceBits fe

/-- Starting bit offset of key slot `(u₁, idx)` inside `fe`. -/
@[expose, wram_arith] def rootKeySlotOff (fe : RootForestEnv) (u₁ idx : ℕ) : ℕ :=
  rootKeyArrOff fe + (u₁ * fe.tableCap1 + idx) * fe.fpBits

/-- Starting bit offset of the dense local quotient array inside `fe`. -/
@[expose, wram_arith] def rootQuotArrOff (fe : RootForestEnv) : ℕ :=
  rootKeyArrOff fe + fe.numRoots * fe.tableCap1 * fe.fpBits

/-- Starting bit offset of quotient slot `(u₁, idx)` inside `fe`. -/
@[expose, wram_arith] def rootQuotSlotOff (fe : RootForestEnv) (u₁ idx : ℕ) : ℕ :=
  rootQuotArrOff fe + (u₁ * fe.tableCap1 + idx) * fe.quot1Bits

/-- Starting bit offset of the shared `RootPoolEnv` directory inside `fe`. -/
@[expose, wram_arith] def rootPoolOff (fe : RootForestEnv) : ℕ :=
  rootQuotArrOff fe + fe.numRoots * fe.tableCap1 * fe.quot1Bits

/-- Starting bit offset of the shared `RootPoolEnv` value array inside `fe`. -/
@[expose, wram_arith] def rootPoolValOff (fe : RootForestEnv) : ℕ :=
  rootPoolOff fe + rootPoolDirFieldsOf fe * fe.ptrBits

/-- `V`-independent metadata, slice, local `(key, quot)`, and pool-directory bit width of `fe`. -/
@[expose, wram_arith] def rootForestMetaBits (fe : RootForestEnv) : ℕ := rootHdrBits fe +
    fe.numRoots * oneSliceBits fe +
    fe.numRoots * fe.tableCap1 * fe.fpBits +
    fe.numRoots * fe.tableCap1 * fe.quot1Bits +
    rootPoolDirFieldsOf fe * fe.ptrBits

/-- Total forest bit width (`rootForestMetaBits + poolCap * valBits`). -/
@[expose, wram_arith] def rootForestBits (fe : RootForestEnv) : ℕ :=
  rootForestMetaBits fe + fe.poolCap * fe.valBits

/-- Child `BTreeSliceEnv` for root `u₁ < fe.numRoots`. -/
@[expose] def rootSliceEnv (fe : RootForestEnv) (u₁ : ℕ) : BTreeSliceEnv where
  w := fe.w
  streamBase := fe.streamBase
  sliceBitOff := rootSliceOff fe u₁
  fpBits := fe.fpBits
  valLaneBits := fe.valLaneBits
  nodeMetaBits := fe.fpBits + 8
  tMin := fe.tMin

@[simp]
theorem btreeSliceBits_rootSliceEnv (fe : RootForestEnv) (u₁ : ℕ) :
    btreeSliceBits (rootSliceEnv fe u₁) fe.nSlice = oneSliceBits fe := rfl

/-- Child `RootPoolEnv` for the shared root value pool inside `fe`. -/
@[expose] def rootPoolEnv (fe : RootForestEnv) : RootPoolEnv where
  w := fe.w
  streamBase := fe.streamBase
  dirBitOff := rootPoolOff fe
  valPoolBitOff := rootPoolValOff fe
  numRoots := fe.numRoots
  tableCap1 := fe.tableCap1
  poolCap := fe.poolCap
  slabSize := fe.slabSize
  ptrBits := fe.ptrBits
  valBits := fe.valBits

/-- `poolDirFields (rootPoolEnv fe)` equals `rootPoolDirFieldsOf fe` when `1 ≤ slabSize`. -/
theorem poolDirFields_rootPoolEnv {fe : RootForestEnv} (hK1 : 1 ≤ fe.slabSize) :
    poolDirFields (rootPoolEnv fe) = rootPoolDirFieldsOf fe := by
  dsimp only [poolDirFields, dirTailOwnerOrdOff, dirTailOwnerRootOff, dirRootTailPosOff,
    dirSlabOwnerOrdOff, dirSlabOwnerRootOff, dirRootSlabOff, maxRootSlabs, maxPoolSlabs,
    tailDirCap, rootPoolEnv, rootPoolDirFieldsOf]
  rw [max_eq_left (by omega)]
  ring

/-- Pure read of active item count `count_b` of root `u₁`. -/
@[expose] def readRootCount (fe : RootForestEnv) (mem : ℕ → ℕ) (u₁ : ℕ) : ℕ :=
  readBitsAt fe.streamBase (rootCountOff fe u₁) fe.ptrBits fe.w mem

/-- Pure read of lazy B+-tree insertion counter `insCount_b` of root `u₁`. -/
@[expose] def readRootInsCount (fe : RootForestEnv) (mem : ℕ → ℕ) (u₁ : ℕ) : ℕ :=
  readBitsAt fe.streamBase (rootInsCountOff fe u₁) fe.ptrBits fe.w mem

/-- Pure read of local key `k` at dense slot `idx` of root `u₁`. -/
@[expose] def readRootKey (fe : RootForestEnv) (mem : ℕ → ℕ) (u₁ idx : ℕ) : ℕ :=
  readBitsAt fe.streamBase (rootKeySlotOff fe u₁ idx) fe.fpBits fe.w mem

/-- Pure read of local quotient `q` at dense slot `idx` of root `u₁`. -/
@[expose] def readRootQuot (fe : RootForestEnv) (mem : ℕ → ℕ) (u₁ idx : ℕ) : ℕ :=
  readBitsAt fe.streamBase (rootQuotSlotOff fe u₁ idx) fe.quot1Bits fe.w mem

/-- Canonical `RootForestEnv` for `P = canonicalSchedule h` at `forestBitOff`. -/
@[expose] def canonicalRootForestEnv {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w streamBase forestBitOff : ℕ) : RootForestEnv := let P := canonicalSchedule h
  { w := w
    streamBase := streamBase
    forestBitOff := forestBitOff
    numRoots := P.numNodes 1
    tableCap1 := P.tableCap 1
    poolCap := P.rootValPoolCap
    slabSize := P.rootSlabSize
    ptrBits := Nat.clog 2 (P.cap + 2)
    quot1Bits := Nat.clog 2 (P.quotUniv 1)
    valBits := Nat.clog 2 P.valBound
    fpBits := rootBTreeFpBits P
    valLaneBits := rootBTreeValLaneBits P
    tMin := rootBTreeTMin P
    nSlice := rootBTreeNSlice P }

/-- Arithmetic environment, word-width, and frontier validity for `RootForestEnv` inside a
`totalBits`-bit bitstream with `totalBits ≤ 2 ^ w`. -/
structure RootForestEnvValid (w totalBits V : ℕ) (fe : RootForestEnv)
    (s : Memory.State) : Prop where
  /-- Enclosing machine word width matches `fe.w`. -/
  w_eq : w = fe.w
  /-- Value universe size `V` is positive. -/
  V_pos : 1 ≤ V
  /-- Value slot bit width equals `⌈log₂ V⌉`. -/
  valBits_eq : fe.valBits = Nat.clog 2 V
  /-- Value slots fit in one machine word. -/
  valBits_le : fe.valBits ≤ w
  /-- Number of level-1 roots is positive (`1 ≤ fe.numRoots`). -/
  numRoots_pos : 1 ≤ fe.numRoots
  /-- Shared pool slab size is at least `1`. -/
  slabSize_ge : 1 ≤ fe.slabSize
  /-- Directory/header pointers fit in one machine word. -/
  ptrBits_le : fe.ptrBits ≤ w
  /-- Quotient width fits in one machine word. -/
  quot1Bits_le : fe.quot1Bits ≤ w
  /-- Doubled per-root capacity plus `2` fits strictly inside `2 ^ fe.ptrBits`. -/
  two_tableCap1_add_two_lt_pow : 2 * fe.tableCap1 + 2 < 2 ^ fe.ptrBits
  /-- Shared pool capacity plus `2` fits strictly inside `2 ^ fe.ptrBits`. -/
  poolCap_add_two_lt_pow : fe.poolCap + 2 < 2 ^ fe.ptrBits
  /-- Tail directory capacity `2 * numRoots * slabSize + 2` fits inside `2 ^ fe.ptrBits`. -/
  tailDirCap_lt_pow : 2 * fe.numRoots * fe.slabSize + 2 < 2 ^ fe.ptrBits
  /-- Root B+-tree minimum degree `tMin` is at least `8`. -/
  tMin_ge : 8 ≤ fe.tMin
  /-- Root B+-tree slice capacity `nSlice` is at least `64`. -/
  nSlice_ge : 64 ≤ fe.nSlice
  /-- Per-root capacity plus `1` fits strictly inside a `valLaneBits`-bit B+-tree value lane. -/
  tableCap1_add_one_lt_pow : fe.tableCap1 + 1 < 2 ^ fe.valLaneBits
  /-- SWAR capacity `2 * tMin` fits strictly inside `(fpBits + 2)` bits. -/
  two_tMin_lt_pow : 2 * fe.tMin < 2 ^ (fe.fpBits + 2)
  /-- Slice node capacity `nSlice` fits strictly inside `valLaneBits` bits. -/
  nSlice_lt_pow : fe.nSlice < 2 ^ fe.valLaneBits
  /-- Doubled B+-tree `keysWord` width fits in one machine word. -/
  two_keysBits_le : 2 * (2 * fe.tMin) * (fe.fpBits + 2) ≤ w
  /-- B+-tree `valsWord` width (`2 * fe.tMin` value lanes) fits strictly below `w`. -/
  two_valsBits_lt : 2 * fe.tMin * fe.valLaneBits < w
  /-- Entire forest bitstream region lies strictly below `totalBits`. -/
  forestEnd_lt_totalBits : fe.forestBitOff + rootForestBits fe < totalBits
  /-- Bit offsets below `totalBits` fit in `w`-bit words (`totalBits ≤ 2 ^ w`). -/
  totalBits_le_pow : totalBits ≤ 2 ^ w
  /-- Padded `packedWords` stream fits below `s.frontier`. -/
  frontier_le : fe.streamBase + packedWords totalBits 1 w ≤ s.frontier

namespace RootForestEnvValid

variable {w totalBits V : ℕ} {fe : RootForestEnv} {s : Memory.State}

/-- Transport `RootForestEnvValid` along a non-decreasing frontier (`s.frontier ≤ t.frontier`). -/
theorem of_frontier (hv : RootForestEnvValid w totalBits V fe s) {t : Memory.State}
    (hfr : s.frontier ≤ t.frontier) : RootForestEnvValid w totalBits V fe t :=
  { hv with frontier_le := hv.frontier_le.trans hfr }

/-- Positive directory pointer width (`1 ≤ fe.ptrBits`). -/
theorem ptrBits_pos (hv : RootForestEnvValid w totalBits V fe s) : 1 ≤ fe.ptrBits :=
  Nat.pos_of_ne_zero fun h0 => by
    have hlt := hv.tailDirCap_lt_pow
    rw [h0, pow_zero] at hlt
    have := hv.numRoots_pos
    have := hv.slabSize_ge
    nlinarith

/-- Positive fingerprint width (`1 ≤ fe.fpBits`). -/
theorem fpBits_pos (hv : RootForestEnvValid w totalBits V fe s) : 1 ≤ fe.fpBits := by
  by_contra h0
  have hfp0 : fe.fpBits = 0 := by omega
  have h2t := hv.two_tMin_lt_pow
  rw [hfp0] at h2t
  have := hv.tMin_ge
  omega

/-- Positive B+-tree value-lane width (`1 ≤ fe.valLaneBits`). -/
theorem valLaneBits_pos (hv : RootForestEnvValid w totalBits V fe s) : 1 ≤ fe.valLaneBits :=
  Nat.pos_of_ne_zero fun h0 => by
    have hlt := hv.nSlice_lt_pow
    rw [h0, pow_zero] at hlt
    have := hv.nSlice_ge
    omega

/-- Node metadata accommodates `4 * tMin` states, derived from `two_tMin_lt_pow`. -/
theorem four_tMin_le_pow (hv : RootForestEnvValid w totalBits V fe s) :
    4 * fe.tMin ≤ 2 ^ (fe.fpBits + 8) := by
  have h2t := hv.two_tMin_lt_pow
  rw [show fe.fpBits + 8 = (fe.fpBits + 2) + 6 by omega, Nat.pow_add]
  nlinarith [show (2 : ℕ) ^ 6 = 64 by decide]

/-- Node metadata width fits in one machine word, derived from `tMin_ge` and `two_keysBits_le`. -/
theorem nodeMetaBits_le (hv : RootForestEnvValid w totalBits V fe s) :
    fe.fpBits + 8 ≤ w := by
  have ht := hv.tMin_ge
  have hk := hv.two_keysBits_le
  nlinarith

/-- Minimum machine word width (`96 ≤ w`) derived from `two_keysBits_le`, `tMin_ge`, and
`fpBits_pos`. -/
theorem w_ge (hv : RootForestEnvValid w totalBits V fe s) : 96 ≤ w := by
  have hfp := hv.fpBits_pos
  have ht := hv.tMin_ge
  exact (Nat.mul_le_mul (by omega : 32 ≤ 2 * (2 * fe.tMin))
    (by omega : 3 ≤ fe.fpBits + 2)).trans hv.two_keysBits_le

/-- Child `BTreeEnvValid` instance for root `u₁ < fe.numRoots`. -/
theorem slice (hv : RootForestEnvValid w totalBits V fe s) {u₁ : ℕ} (hu : u₁ < fe.numRoots) :
    BTreeEnvValid w totalBits fe.nSlice (rootSliceEnv fe u₁) s := by
  have hmul : (u₁ + 1) * oneSliceBits fe ≤ fe.numRoots * oneSliceBits fe :=
    Nat.mul_le_mul_right _ hu
  rw [Nat.succ_mul] at hmul
  have hsl_lt : rootSliceOff fe u₁ + oneSliceBits fe < totalBits := by
    have := hv.forestEnd_lt_totalBits
    wram_omega [hmul]
  refine ⟨hv.w_eq, by
      dsimp only [rootSliceEnv]
      linarith [hv.tMin_ge],
    (by decide : 1 ≤ 64).trans hv.nSlice_ge,
    hv.four_tMin_le_pow, hv.two_tMin_lt_pow, hv.nSlice_lt_pow, hv.nodeMetaBits_le,
    hv.two_keysBits_le, hv.two_valsBits_lt, ?_, ?_, hv.frontier_le⟩
  · rw [btreeSliceBits_rootSliceEnv]
    exact hsl_lt.le
  · rw [btreeSliceBits_rootSliceEnv]
    exact hsl_lt.trans_le hv.totalBits_le_pow

/-- Child `RootPoolEnvValid` instance for `rootPoolEnv fe`. -/
theorem pool (hv : RootForestEnvValid w totalBits V fe s) :
    RootPoolEnvValid w totalBits V (rootPoolEnv fe) := by
  have hdf := poolDirFields_rootPoolEnv hv.slabSize_ge
  have hdir_val : (rootPoolEnv fe).dirBitOff + poolDirBits (rootPoolEnv fe) ≤
      (rootPoolEnv fe).valPoolBitOff := by
    dsimp only [poolDirBits]
    rw [hdf]
    exact le_rfl
  have hval_tot : (rootPoolEnv fe).valPoolBitOff + poolValBits (rootPoolEnv fe) < totalBits := by
    have := hv.forestEnd_lt_totalBits
    dsimp only [rootPoolEnv, poolValBits, poolDirBits]
    wram_omega
  have hval_pos : (rootPoolEnv fe).valPoolBitOff < totalBits :=
    (Nat.le_add_right _ _).trans_lt hval_tot
  refine ⟨hv.w_eq.symm, by
      dsimp only [rootPoolEnv]
      linarith [hv.slabSize_ge],
    hv.ptrBits_pos, hv.ptrBits_le,
    by
      dsimp only [rootPoolEnv]
      rw [hv.valBits_eq]
      exact Nat.le_pow_clog Nat.one_lt_two V,
    hv.valBits_le, hdir_val, hval_pos, hval_tot.le, hv.totalBits_le_pow⟩

end RootForestEnvValid

private theorem canonical_quot1_w_le {U V n R p_min q_min p_max q_max w : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hfitU : U ≤ 2 ^ w) :
    Nat.clog 2 ((canonicalSchedule h).quotUniv 1) ≤ w := by
  set P := canonicalSchedule h
  have hn2 := h.two_le_n
  have hU4 : 4 ≤ U := by linarith [h.two_mul_n_le_univ]
  have h1d : 1 ≤ P.depth := by linarith [P.two_le_depth]
  have hid4 : 4 ≤ idBits n U (redundancyRatio n R) (treeDepth U (redundancyRatio n R)) 1 := by
    have h16_nf : 16 ≤ P.nFloor 1 := (by norm_num : 16 ≤ 256 ^ 9).trans (nFloor_ge_pow_256 h h1d)
    have h16_id : 16 ≤ 2 ^ P.idBits 1 :=
      h16_nf.trans ((Nat.le_add_right _ _).trans (P.nHigh_le_two_pow_idBits 1 le_rfl h1d))
    rw [canonicalSchedule_idBits_eq h 1] at h16_id
    by_contra hlt
    have := Nat.pow_le_pow_right Nat.two_pos (by omega :
      idBits n U (redundancyRatio n R) (treeDepth U (redundancyRatio n R)) 1 ≤ 3)
    omega
  set step := branchFactor n U (redundancyRatio n R) (treeDepth U (redundancyRatio n R)) 0 *
    2 ^ idBits n U (redundancyRatio n R) (treeDepth U (redundancyRatio n R)) 1
  have h16_step : 16 ≤ step := by
    have h1 : 1 ≤ 2 ^ branchBits n U (redundancyRatio n R) (treeDepth U (redundancyRatio n R)) 0 :=
      Nat.two_pow_pos _
    have h16 : 16 ≤ 2 ^ idBits n U (redundancyRatio n R) (treeDepth U (redundancyRatio n R)) 1 :=
      (by decide : 16 = 2 ^ 4) ▸ Nat.pow_le_pow_right Nat.two_pos hid4
    calc 16 = 1 * 16 := by ring
      _ ≤ step := Nat.mul_le_mul h1 h16
  have hdiv_lt : (U + n + step - 1) / step < U := by
    refine (Nat.div_lt_iff_lt_mul (by omega)).mpr ?_
    have h16_sub : 16 * (U - 1) ≤ (U - 1) * step :=
      Nat.mul_comm 16 (U - 1) ▸ Nat.mul_le_mul_left _ h16_step
    have hsplit : (U - 1) * step + step = U * step := by
      nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ U)]
    have := h.two_mul_n_le_univ
    omega
  dsimp only [TreeSchedule.quotUniv]
  rw [canonicalSchedule_quotOne h]
  exact Nat.clog_le_of_le_pow (hdiv_lt.le.trans hfitU)

private theorem canonical_tailDirCap_lt_n {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    let P := canonicalSchedule h
    let ptrBits := Nat.clog 2 (n + 2)
    4 ≤ P.rootSlabSize ∧ 2 * P.numNodes 1 * P.rootSlabSize < n ∧
    2 * P.tableCap 1 < n ∧ P.rootValPoolCap + 2 < 2 ^ ptrBits := by
  intro P ptrBits
  have hn2 := h.two_le_n
  have h1d : 1 < P.depth := (canonicalSchedule_depth h).symm ▸ two_le_treeDepth _ _
  have hcap : P.cap = n := canonicalSchedule_cap h
  have hptr_ge2 : 2 ≤ ptrBits := Nat.le_of_not_lt fun _ => by
    have := (Nat.le_pow_clog Nat.one_lt_two (n + 2)).trans
      (Nat.pow_le_pow_right Nat.two_pos (by omega : ptrBits ≤ 1))
    omega
  have hK_eq : P.rootSlabSize = ptrBits ^ 2 := by rw [TreeSchedule.rootSlabSize, hcap]
  have hK4 : 4 ≤ P.rootSlabSize :=
    hK_eq ▸ (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_left hptr_ge2 2)
  let L := Nat.log 2 n
  have h2M : 2560000 ≤ L := (Nat.le_mul_of_pos_right 2560000 (by positivity)).trans
    ((poly_le_thresholdLogN q_min p_max).trans h.thresholdLogN_le_log)
  have hptr_2L : ptrBits ≤ 2 * L := Nat.clog_le_of_le_pow (by
    have hlt : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two n
    have h2l : 2 ≤ 2 ^ (L + 1) := (by decide : 2 ≤ 2 ^ 1).trans
      (Nat.pow_le_pow_right Nat.two_pos (by omega))
    have hpow : 2 ^ (L + 2) ≤ 2 ^ (2 * L) := Nat.pow_le_pow_right Nat.two_pos (by omega)
    rw [show L + 2 = (L + 1) + 1 from rfl, pow_succ'] at hpow
    omega)
  obtain ⟨hT_pos, hT_le⟩ := canonical_target_bounds h
  have h1k : 1 < treeDepth U (redundancyRatio n R) := two_le_treeDepth _ _
  have htd_lt : 2 * P.numNodes 1 * P.rootSlabSize < n := by
    have hN1_L9 : P.numNodes 1 * L ^ 9 ≤ n := (Nat.mul_le_mul_left (P.numNodes 1)
      (Nat.pow_le_pow_left h.log_univ_bounds.1 9)).trans (canonical_targetSize_one h).2
    have h10 := (by norm_num : 9 ≤ 10 ^ 7).trans (Nat.pow_le_pow_left (by omega : 10 ≤ L) 7)
    have h8_lt : 2 * P.rootSlabSize < L ^ 9 := by
      have h9 : L ^ 7 * L ^ 2 = L ^ 9 := (Nat.pow_add L 7 2).symm
      nlinarith only [hK_eq, Nat.pow_le_pow_left hptr_2L 2, h10, h9,
        Nat.one_le_pow 2 L (by omega)]
    exact ((by ring :
      2 * P.numNodes 1 * P.rootSlabSize = P.numNodes 1 * (2 * P.rootSlabSize)) ▸
      Nat.mul_lt_mul_of_pos_left h8_lt (P.numNodes_pos 1)).trans_le hN1_L9
  have h2tc_lt : 2 * P.tableCap 1 < n := by
    have hntc : P.numNodes 1 * P.tableCap 1 ≤ 3 * (P.numNodes 2 * P.delta 2) :=
      (Nat.mul_assoc 3 (P.numNodes 2) (P.delta 2)).symm ▸ numNodes_mul_tableCap_le h le_rfl h1d
    have h16_cub : (P.numNodes 2 * P.delta 2) * 16 ≤ n := (Nat.mul_le_mul_left _
      ((by norm_num : 16 ≤ 256 ^ 3).trans (Nat.pow_le_pow_left ((h.redundancyRatio_bounds.1 :
        256 ≤ _).trans (r_le_levelScale (ℓ := 2) (by decide)
          h.four_mul_redundancyRatio_le_log_univ)) 3))).trans
      (canonicalSchedule_numNodes_eq h h1d ▸ canonicalSchedule_delta_eq h 2 ▸
        numNodes_mul_delta_mul_levelScale_cubed_le (by decide : 1 ≤ 2) (hT_pos 2 h1k) (hT_le 2 h1k))
    have := Nat.mul_pos (P.numNodes_pos 2) (delta_pos_of_le_depth h h1d)
    have := Nat.le_mul_of_pos_left (P.tableCap 1) (P.numNodes_pos 1)
    omega
  have hpc2_lt : P.rootValPoolCap + 2 < 2 ^ ptrBits := by
    have hnf2_ge : 8 ≤ P.nFloor 2 :=
      (by norm_num : 8 ≤ 256 ^ 9).trans (nFloor_ge_pow_256 h h1d)
    have hhd2 : 2 * P.delta 2 ≤ P.nFloor 2 :=
      (canonicalSchedule_delta_eq h 2).symm ▸ (canonicalSchedule_nFloor_eq h 2).symm ▸
        two_mul_delta_le_nFloor_of_eight_le (canonicalSchedule_nFloor_eq h 2 ▸ hnf2_ge)
    have hnl2 : 2 ≤ P.nLow 2 := by
      simp only [TreeSchedule.nLow, show (2 : ℕ) ≠ 0 by decide, ite_false]
      omega
    have hpow : n + 2 ≤ 2 ^ ptrBits := Nat.le_pow_clog Nat.one_lt_two (n + 2)
    have hmul : 2 ≤ P.numNodes 2 * P.nLow 2 := by nlinarith only [P.numNodes_pos 2, hnl2]
    rw [TreeSchedule.rootValPoolCap, hcap]
    omega
  exact ⟨hK4, htd_lt, h2tc_lt, hpc2_lt⟩

/-- Validity of `canonicalRootForestEnv` across all `ValidRegime` whenever `U ≤ 2 ^ w`,
`V ≤ 2 ^ w`, and the forest fits below `totalBits ≤ 2 ^ w`. -/
theorem canonicalRootForestEnv_valid {U V n R p_min q_min p_max q_max w totalBits streamBase
    forestBitOff : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {s : Memory.State} (hfitU : U ≤ 2 ^ w) (hfitV : V ≤ 2 ^ w)
    (hbd : forestBitOff + rootForestBits (canonicalRootForestEnv h w streamBase forestBitOff) <
      totalBits)
    (htot : totalBits ≤ 2 ^ w) (hfr : streamBase + packedWords totalBits 1 w ≤ s.frontier) :
    RootForestEnvValid w totalBits V (canonicalRootForestEnv h w streamBase forestBitOff) s := by
  let P := canonicalSchedule h
  let fe := canonicalRootForestEnv h w streamBase forestBitOff
  obtain ⟨h8_tMin, -, hvl1, -, hns64, htc_vl, -, h2t, hns_vl, -, -, h2k_w, h2v_w⟩ :=
    canonical_rootBTree_bounds h hfitU
  obtain ⟨hK4, htd_lt, h2tc_lt, hpc2_lt⟩ := canonical_tailDirCap_lt_n h
  have hn2 := h.two_le_n
  have h2n_U := h.two_mul_n_le_univ
  have hUw : U ≤ 2 ^ w := hfitU
  have hptr_w : fe.ptrBits ≤ w := by
    dsimp only [fe, canonicalRootForestEnv]
    refine Nat.clog_le_of_le_pow ?_
    rw [canonicalSchedule_cap h]
    omega
  have hn2_cl : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog Nat.one_lt_two _
  have hK1 : 1 ≤ fe.slabSize := (by decide : 1 ≤ 4).trans hK4
  have hpc2_lt' : fe.poolCap + 2 < 2 ^ fe.ptrBits := by
    dsimp only [fe, canonicalRootForestEnv]
    rwa [canonicalSchedule_cap h]
  have htc_ptr : 2 * fe.tableCap1 + 2 < 2 ^ fe.ptrBits := by
    dsimp only [fe, canonicalRootForestEnv]
    rw [canonicalSchedule_cap h]
    omega
  have htd_ptr : 2 * fe.numRoots * fe.slabSize + 2 < 2 ^ fe.ptrBits := by
    dsimp only [fe, canonicalRootForestEnv]
    rw [canonicalSchedule_cap h]
    omega
  have hvl_lt : 2 * fe.tMin * fe.valLaneBits < w := by
    have h2v : (2 * fe.tMin + 1) * fe.valLaneBits ≤ w := h2v_w
    nlinarith [show 1 ≤ fe.valLaneBits from hvl1]
  exact ⟨rfl, h.val_pos,
    by
      dsimp only [fe, canonicalRootForestEnv]
      rw [canonicalSchedule_valBound h],
    by
      dsimp only [fe, canonicalRootForestEnv]
      rw [canonicalSchedule_valBound h]
      exact Nat.clog_le_of_le_pow hfitV,
    P.numNodes_pos 1, hK1, hptr_w, canonical_quot1_w_le h hfitU,
    htc_ptr, hpc2_lt', htd_ptr,
    h8_tMin, hns64, htc_vl, h2t, hns_vl, h2k_w, hvl_lt, hbd, htot, hfr⟩

private theorem rootForest_dir_slack_le {U V n R p_min q_min p_max q_max w streamBase
    forestBitOff : ℕ} (h : ValidRegime U V n R p_min q_min p_max q_max) :
    let fe := canonicalRootForestEnv h w streamBase forestBitOff
    (rootHdrBits fe + rootPoolDirFieldsOf fe * fe.ptrBits) * redundancyRatio n R ≤ 48 * n := by
  intro fe
  let P := canonicalSchedule h
  have hK1 : 1 ≤ P.rootSlabSize := (by decide : 1 ≤ 4).trans (canonical_tailDirCap_lt_n h).1
  have hf_le :
      2 * P.numNodes 1 + (2 + P.numNodes 1 + P.numNodes 1 * (P.tableCap 1 / P.rootSlabSize + 1) +
        2 * (P.rootValPoolCap / P.rootSlabSize + 1) + P.numNodes 1 * (2 * P.rootSlabSize) +
        2 * (2 * P.numNodes 1 * P.rootSlabSize + 2)) ≤
      6 * (P.numNodes 1 * (P.tableCap 1 / P.rootSlabSize + 1 + P.rootSlabSize) +
        P.rootValPoolCap / P.rootSlabSize + 4) := by
    have h4 := P.numNodes_pos 1
    linarith [Nat.zero_le (P.numNodes 1 * (P.tableCap 1 / P.rootSlabSize)),
      Nat.zero_le (P.numNodes 1 * P.rootSlabSize), Nat.zero_le (P.rootValPoolCap / P.rootSlabSize)]
  have hdir_le6 : rootHdrBits fe + rootPoolDirFieldsOf fe * fe.ptrBits ≤ 6 * P.rootPoolDirBits := by
    dsimp only [rootHdrBits, rootPoolDirFieldsOf, TreeSchedule.rootPoolDirBits, fe,
      canonicalRootForestEnv]
    rw [max_eq_left hK1]
    calc _ = (2 * P.numNodes 1 + _) * Nat.clog 2 (P.cap + 2) := (Nat.add_mul _ _ _).symm
      _ ≤ (6 * _) * Nat.clog 2 (P.cap + 2) := Nat.mul_le_mul_right _ hf_le
      _ = 6 * (_ * Nat.clog 2 (P.cap + 2)) := Nat.mul_assoc 6 _ _
  have hp8 : P.rootPoolDirBits * redundancyRatio n R ≤ 8 * n :=
    (Nat.mul_le_mul_right _ (Nat.le_add_left P.rootPoolDirBits _)).trans
      (rootExtra_and_poolDir_slack_le h)
  calc (rootHdrBits fe + rootPoolDirFieldsOf fe * fe.ptrBits) * redundancyRatio n R
      ≤ (6 * P.rootPoolDirBits) * redundancyRatio n R := Nat.mul_le_mul_right _ hdir_le6
    _ = 6 * (P.rootPoolDirBits * redundancyRatio n R) := by ring
    _ ≤ 6 * (8 * n) := Nat.mul_le_mul_left 6 hp8
    _ = 48 * n := by ring

private theorem rootForest_slice_split_le {U V n R p_min q_min p_max q_max w streamBase
    forestBitOff : ℕ} (h : ValidRegime U V n R p_min q_min p_max q_max) :
    let P := canonicalSchedule h
    let fe := canonicalRootForestEnv h w streamBase forestBitOff
    oneSliceBits fe + P.tableCap 1 * P.idBits 1 ≤
      28 * P.tableCap 1 * (2 * P.idBits 1 + 12) +
      66 * (2 * rootBTreeTMin P + 1) * (2 * P.idBits 1 + 12) := by
  intro P fe
  obtain ⟨_, hvl_le⟩ := rootBTreeValLaneBits_le h
  have hvl_P : rootBTreeValLaneBits P ≤ P.idBits 1 + 9 := hvl_le
  have h8 : 8 ≤ rootBTreeTMin P := le_max_left 8 _
  set Q := (8 * P.tableCap 1) / (rootBTreeTMin P - 1)
  have hdiv_1 : Q ≤ 2 * P.tableCap 1 := (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by
    have := Nat.mul_comm (rootBTreeTMin P - 1) (2 * P.tableCap 1) ▸
      Nat.mul_le_mul_left (2 * P.tableCap 1) (by omega : 7 ≤ rootBTreeTMin P - 1)
    omega)
  have hdiv_2t : Q * (2 * rootBTreeTMin P) ≤ 24 * P.tableCap 1 := calc
    Q * (2 * rootBTreeTMin P) ≤ Q * (3 * (rootBTreeTMin P - 1)) := Nat.mul_le_mul_left _ (by omega)
    _ = 3 * (Q * (rootBTreeTMin P - 1)) := by ring
    _ ≤ 3 * (8 * P.tableCap 1) := Nat.mul_le_mul_left 3 (Nat.div_mul_le_self _ _)
    _ = 24 * P.tableCap 1 := by ring
  set M := 2 * P.idBits 1 + 12
  have hM : (P.idBits 1 + 2) + rootBTreeValLaneBits P ≤ M ∧ P.idBits 1 + 8 ≤ M := by
    dsimp only [M]
    exact ⟨by omega, by omega⟩
  have hnb_le : (P.idBits 1 + 8) + 2 * rootBTreeTMin P * (P.idBits 1 + 2) +
      2 * rootBTreeTMin P * rootBTreeValLaneBits P ≤
      (P.idBits 1 + 8) + (2 * rootBTreeTMin P) * M := by
    nlinarith [hM.1, Nat.zero_le (rootBTreeTMin P)]
  have hQ_part : Q * ((P.idBits 1 + 8) + (2 * rootBTreeTMin P) * M) ≤ 26 * P.tableCap 1 * M := by
    have h2 : Q * (2 * rootBTreeTMin P * M) ≤ 24 * P.tableCap 1 * M :=
      (by ring : Q * (2 * rootBTreeTMin P * M) = (Q * (2 * rootBTreeTMin P)) * M) ▸
        Nat.mul_le_mul_right M hdiv_2t
    nlinarith [Nat.mul_le_mul hdiv_1 hM.2]
  dsimp only [oneSliceBits, fe, canonicalRootForestEnv, rootBTreeFpBits, rootBTreeNSlice]
  have hvl_M : 2 * rootBTreeValLaneBits P ≤ 2 * (2 * rootBTreeTMin P + 1) * M := by
    nlinarith [hM.1, Nat.zero_le (rootBTreeTMin P)]
  have h64_part : 64 * ((P.idBits 1 + 8) + (2 * rootBTreeTMin P) * M) ≤
      64 * (2 * rootBTreeTMin P + 1) * M := by
    nlinarith [hM.2, Nat.zero_le (rootBTreeTMin P * M)]
  have htc_M : P.tableCap 1 * P.idBits 1 ≤ 2 * P.tableCap 1 * M := by
    nlinarith [hM.2, Nat.zero_le (P.tableCap 1)]
  calc 2 * rootBTreeValLaneBits P + (Q + 64) * ((P.idBits 1 + 8) +
        2 * rootBTreeTMin P * (P.idBits 1 + 2) +
        2 * rootBTreeTMin P * rootBTreeValLaneBits P) + P.tableCap 1 * P.idBits 1
      ≤ 2 * (2 * rootBTreeTMin P + 1) * M +
          (Q + 64) * ((P.idBits 1 + 8) + (2 * rootBTreeTMin P) * M) + 2 * P.tableCap 1 * M :=
        Nat.add_le_add (Nat.add_le_add hvl_M (Nat.mul_le_mul_left _ hnb_le)) htc_M
    _ ≤ 28 * P.tableCap 1 * M + 66 * (2 * rootBTreeTMin P + 1) * M := by linarith

private theorem rootForest_partAB_slack_le {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    let P := canonicalSchedule h
    let r := redundancyRatio n R
    P.numNodes 1 * (28 * P.tableCap 1 * (2 * P.idBits 1 + 12)) * r ≤ 25200 * n ∧
    P.numNodes 1 * (66 * (2 * rootBTreeTMin P + 1) * (2 * P.idBits 1 + 12)) * r ≤ 200 * n := by
  intro P r
  have hr256 : 256 ≤ r := h.redundancyRatio_bounds.1
  obtain ⟨hT_pos, hT_le⟩ := canonical_target_bounds h
  have h1k : 1 < treeDepth U r := two_le_treeDepth U r
  have h1d : 1 < P.depth := (canonicalSchedule_depth h).symm ▸ h1k
  set s₂ := levelScale U r (treeDepth U r) 2
  have hs₂_r : r ≤ s₂ := r_le_levelScale (ℓ := 2) (by decide) h.four_mul_redundancyRatio_le_log_univ
  have hid1_s₂ : 2 * P.idBits 1 + 12 ≤ 300 * s₂ := by
    have hp : idBits n U r (treeDepth U r) 1 ≤ 148 * s₂ :=
      idBits_pred_le_mul_levelScale (ℓ := 2) hr256 le_rfl h1k (hT_pos 1 h1k.le) (hT_le 1 h1k.le)
    rw [canonicalSchedule_idBits_eq h 1]
    dsimp only [r] at hp
    omega
  have hpartA : P.numNodes 1 * (28 * P.tableCap 1 * (2 * P.idBits 1 + 12)) * r ≤ 25200 * n := by
    have hNtc := numNodes_mul_tableCap_le h le_rfl h1d
    have hcub' : P.numNodes 2 * P.delta 2 * s₂ ^ 3 ≤ n := canonicalSchedule_numNodes_eq h h1d ▸
      canonicalSchedule_delta_eq h 2 ▸ numNodes_mul_delta_mul_levelScale_cubed_le
      (by decide : 1 ≤ 2) (hT_pos 2 h1k) (hT_le 2 h1k)
    have hs_r_s3 : s₂ * r ≤ s₂ ^ 3 := (Nat.mul_le_mul_left s₂ hs₂_r).trans
      ((sq s₂).symm ▸ Nat.pow_le_pow_right (by omega) (by decide))
    calc P.numNodes 1 * (28 * P.tableCap 1 * (2 * P.idBits 1 + 12)) * r
        = 28 * (P.numNodes 1 * P.tableCap 1) * (2 * P.idBits 1 + 12) * r := by ring
      _ ≤ 28 * (3 * P.numNodes 2 * P.delta 2) * (300 * s₂) * r :=
          Nat.mul_le_mul_right r (Nat.mul_le_mul (Nat.mul_le_mul_left 28 hNtc) hid1_s₂)
      _ = 25200 * (P.numNodes 2 * P.delta 2 * (s₂ * r)) := by ring
      _ ≤ 25200 * n := Nat.mul_le_mul_left 25200
          ((Nat.mul_le_mul_left (P.numNodes 2 * P.delta 2) hs_r_s3).trans hcub')
  have hpartB :
      P.numNodes 1 * (66 * (2 * rootBTreeTMin P + 1) * (2 * P.idBits 1 + 12)) * r ≤ 200 * n := by
    set s₁ := Nat.log 2 U
    have hr_s₁ : r ≤ s₁ := (Nat.le_mul_of_pos_left r (by decide : 0 < 4)).trans
      h.four_mul_redundancyRatio_le_log_univ
    have hs₂_s₁ : s₂ ≤ s₁ := by
      dsimp only [s₂, levelScale]
      split_ifs
      · simpa only [Nat.iterLog_succ, Nat.iterLog_zero] using Nat.log_le_self 2 s₁
      · exact hr_s₁
    have htMin_s₁ : rootBTreeTMin P ≤ s₁ := by
      have hU2 : 2 ≤ U := h.two_le_n.trans
        ((Nat.le_mul_of_pos_left n Nat.two_pos).trans h.two_mul_n_le_univ)
      dsimp only [rootBTreeTMin]
      rw [canonicalSchedule_univ, max_eq_left hU2]
      exact max_le (by omega) (Nat.div_le_self s₁ _)
    have hcoeff : 66 * (3 * s₁) * (300 * s₁) * s₁ ≤ 200 * s₁ ^ 9 := by
      have h297 : 297 ≤ s₁ ^ 6 := (by decide : 297 ≤ 256 ^ 2).trans
        ((Nat.pow_le_pow_left (hr256.trans hr_s₁) 2).trans
          (Nat.pow_le_pow_right (by omega) (by decide)))
      exact (show 66 * (3 * s₁) * (300 * s₁) * s₁ = (200 * 297) * s₁ ^ 3 by ring) ▸
        (Nat.mul_le_mul_right (s₁ ^ 3) (Nat.mul_le_mul_left 200 h297)).trans_eq
          (by rw [Nat.mul_assoc, ← Nat.pow_add])
    calc P.numNodes 1 * (66 * (2 * rootBTreeTMin P + 1) * (2 * P.idBits 1 + 12)) * r
        ≤ P.numNodes 1 * (66 * (3 * s₁) * (300 * s₁)) * s₁ := Nat.mul_le_mul
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left 66 (by omega))
            (hid1_s₂.trans (Nat.mul_le_mul_left 300 hs₂_s₁)))) hr_s₁
      _ = P.numNodes 1 * (66 * (3 * s₁) * (300 * s₁) * s₁) := by ring
      _ ≤ 200 * (P.numNodes 1 * s₁ ^ 9) := (Nat.mul_le_mul_left _ hcoeff).trans_eq (by ring)
      _ ≤ 200 * n := Nat.mul_le_mul_left 200 (canonical_targetSize_one h).2
  exact ⟨hpartA, hpartB⟩

/-- Explicit `O(R)` bit-budget comparison for the Word-RAM level-1 root storage forest:
`rootForestBits` exceeds `P.allRootTablesBits` by at most `52000 * R`, uniformly across all
`1 ≤ V` and all `ValidRegime`. -/
theorem rootForestBits_le_allRootTablesBits_add {U V n R p_min q_min p_max q_max w streamBase
    forestBitOff : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    let P := canonicalSchedule h
    let fe := canonicalRootForestEnv h w streamBase forestBitOff
    rootForestBits fe ≤ P.allRootTablesBits + 52000 * R := by
  intro P fe
  have hr256 := h.redundancyRatio_bounds.1
  have hr1 : 1 ≤ redundancyRatio n R := by
    dsimp only [minRedundancyRatio] at hr256
    omega
  have hdir_r := rootForest_dir_slack_le (w := w) (streamBase := streamBase)
    (forestBitOff := forestBitOff) h
  obtain ⟨hpartA, hpartB⟩ := rootForest_partAB_slack_le h
  set extra := rootHdrBits fe + fe.numRoots * oneSliceBits fe +
    fe.numRoots * fe.tableCap1 * fe.fpBits + rootPoolDirFieldsOf fe * fe.ptrBits
  have hsl_sum : fe.numRoots * oneSliceBits fe + fe.numRoots * fe.tableCap1 * fe.fpBits ≤
      P.numNodes 1 * (28 * P.tableCap 1 * (2 * P.idBits 1 + 12)) +
      P.numNodes 1 * (66 * (2 * rootBTreeTMin P + 1) * (2 * P.idBits 1 + 12)) := by
    have heq : fe.numRoots * oneSliceBits fe + fe.numRoots * fe.tableCap1 * fe.fpBits =
        P.numNodes 1 * (oneSliceBits fe + P.tableCap 1 * P.idBits 1) := by
      dsimp only [fe, canonicalRootForestEnv, rootBTreeFpBits]
      ring
    exact heq ▸ (Nat.mul_add _ _ _ ▸ Nat.mul_le_mul_left _ (rootForest_slice_split_le h))
  have hextra_r : extra * redundancyRatio n R ≤ 26000 * n := by
    have heq : extra * redundancyRatio n R =
        (rootHdrBits fe + rootPoolDirFieldsOf fe * fe.ptrBits) * redundancyRatio n R +
        (fe.numRoots * oneSliceBits fe + fe.numRoots * fe.tableCap1 * fe.fpBits) *
          redundancyRatio n R := by
      dsimp only [extra]
      ring
    nlinarith [Nat.add_mul (P.numNodes 1 * (28 * P.tableCap 1 * (2 * P.idBits 1 + 12)))
      (P.numNodes 1 * (66 * (2 * rootBTreeTMin P + 1) * (2 * P.idBits 1 + 12)))
      (redundancyRatio n R)]
  have hextra_R : extra ≤ 52000 * R :=
    (le_two_mul_effRedundancy_of_mul_ratio_le h.redundancy_pos hr1 hextra_r).trans
      (Nat.mul_le_mul_left 52000 (effRedundancy_le n R))
  have hrf_eq : rootForestBits fe = extra +
      (P.numNodes 1 * (P.tableCap 1 * Nat.clog 2 (P.quotUniv 1)) +
        P.rootValPoolCap * Nat.clog 2 P.valBound) := by
    dsimp only [rootForestBits, rootForestMetaBits, extra, fe, canonicalRootForestEnv]
    ring
  have hall_ge : P.numNodes 1 * (P.tableCap 1 * Nat.clog 2 (P.quotUniv 1)) +
      P.rootValPoolCap * Nat.clog 2 P.valBound ≤ P.allRootTablesBits := by
    dsimp only [TreeSchedule.allRootTablesBits]
    have h1 : P.tableCap 1 * Nat.clog 2 (P.quotUniv 1) ≤
        succinctTableMetaBits (P.idBits 1) (P.tableCap 1) +
        (P.tableCap 1 * Nat.clog 2 (P.quotUniv 1) +
          P.tableCap 1 * Nat.clog 2 (P.tableCap 1 + 1)) :=
      (Nat.le_add_right _ _).trans (Nat.le_add_left _ _)
    rw [← Nat.mul_add] at h1
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left (P.numNodes 1) h1) _).trans
      (Nat.le_add_right _ _)
  omega

/-! ## Section 3: `rootForestPot`, `RootForestCoreRep`, and `RootStorageRep` -/

/-- Active per-root item count clipped to `u < fe.numRoots`. -/
@[expose] def rootCountsOf (fe : RootForestEnv) (mem : ℕ → ℕ) (u : ℕ) : ℕ :=
  if u < fe.numRoots then readRootCount fe mem u else 0

/-- Amortized level-1 forest potential (`100 * rootPoolPot + 2500 * ∑ insCnt`). -/
@[expose] def rootForestPot (fe : RootForestEnv) (mem : ℕ → ℕ) : ℕ :=
  100 * rootPoolPot (rootPoolEnv fe) (rootCountsOf fe mem) mem +
    2500 * ∑ u ∈ range fe.numRoots, readRootInsCount fe mem u

/-- Computable local key-to-slot locator across dense indices `0 .. len - 1` of root `u₁`. -/
@[expose] def rootMapPrefix (fe : RootForestEnv) (mem : ℕ → ℕ) (u₁ len k : ℕ) : Option ℕ :=
  (List.range len).find? fun idx => readRootKey fe mem u₁ idx == k

/-- Computable local key-to-slot locator across `[0, readRootCount fe mem u₁)`. -/
@[expose] def rootMapOf (fe : RootForestEnv) (mem : ℕ → ℕ) (u₁ : ℕ) : ℕ → Option ℕ :=
  rootMapPrefix fe mem u₁ (readRootCount fe mem u₁)


/-- Core memory invariant for the level-1 root storage forest, parameterized by the abstract
per-root dense value array `vals : ℕ → ℕ → ℕ`. -/
structure RootForestCoreRep {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (fe : RootForestEnv) (vals : ℕ → ℕ → ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Environment matches `canonicalRootForestEnv h`. -/
  fe_eq : fe = canonicalRootForestEnv h fe.w fe.streamBase fe.forestBitOff
  /-- Shared pool invariant for `rootCountsOf fe mem` and `vals`. -/
  pool : RootPoolRep V (rootPoolEnv fe) (rootCountsOf fe mem) vals mem
  /-- Per-root lazy B+-tree insertion counter is at most `2 * tableCap1`. -/
  insCount_le : ∀ u₁ < fe.numRoots, readRootInsCount fe mem u₁ ≤ 2 * fe.tableCap1
  /-- Stored quotients fit strictly below `quotUniv 1` (keys fit in `fpBits` by
  `readBitsAt_lt`). -/
  quot_lt : ∀ u₁ < fe.numRoots, ∀ idx < readRootCount fe mem u₁,
    readRootQuot fe mem u₁ idx < (canonicalSchedule h).quotUniv 1
  /-- Stored active keys within root `u₁` are pairwise distinct. -/
  key_inj : ∀ u₁ < fe.numRoots, ∀ i < readRootCount fe mem u₁, ∀ j < readRootCount fe mem u₁,
    readRootKey fe mem u₁ i = readRootKey fe mem u₁ j → i = j
  /-- Each root B+-tree slice refines `rootMapOf fe mem u₁` under `ValidRootSlice`. -/
  slice_valid : ∀ u₁ < fe.numRoots,
    ValidRootSlice (canonicalSchedule h) (readRootInsCount fe mem u₁)
      (extractBTreeSlice (rootSliceEnv fe u₁) fe.nSlice mem) (rootMapOf fe mem u₁)

/-- Full level-1 root storage forest representation predicate refining
`Fin (P.numNodes 1) → StorageTable (P.idBits 1) (P.tableCap 1) (P.quotUniv 1) P.valBound`. -/
@[expose] def RootStorageRep {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (fe : RootForestEnv)
    (rootsTbl : Fin ((canonicalSchedule h).numNodes 1) →
      StorageTable ((canonicalSchedule h).idBits 1) ((canonicalSchedule h).tableCap 1)
        ((canonicalSchedule h).quotUniv 1) (canonicalSchedule h).valBound)
    (mem : ℕ → ℕ) : Prop :=
  ∃ vals : ℕ → ℕ → ℕ, RootForestCoreRep h fe vals mem ∧
    ∀ (u₁ : Fin ((canonicalSchedule h).numNodes 1)) (k : Fin (2 ^ (canonicalSchedule h).idBits 1)),
      ((rootsTbl u₁).query k).map (fun qv => (qv.1.val, qv.2.val)) =
        (rootMapOf fe mem u₁.val k.val).map fun idx =>
          (readRootQuot fe mem u₁.val idx, vals u₁.val idx)

/-! ## Section 4: Shared Canonical Helpers -/

/-- Transport `ValidRootSlice.toBTreeSliceRep` to slice `u₁` of a canonical `RootForestEnv`. -/
theorem validRootSlice_toBTreeSliceRep {U V n R p_min q_min p_max q_max insCount : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv}
    {sl : BTreeSlice} {mapFn : ℕ → Option ℕ} (u₁ : ℕ)
    (hfe : fe = canonicalRootForestEnv h fe.w fe.streamBase fe.forestBitOff)
    (hins : insCount ≤ 2 * fe.tableCap1)
    (hsl : ValidRootSlice (canonicalSchedule h) insCount sl mapFn) :
    BTreeSliceRep (rootSliceEnv fe u₁) fe.nSlice sl mapFn :=
  have hse : rootSliceEnv fe u₁ =
      rootBTreeEnv (canonicalSchedule h) fe.w fe.streamBase (rootSliceOff fe u₁) :=
    congrArg (fun e : RootForestEnv => BTreeSliceEnv.mk fe.w fe.streamBase
      (rootSliceOff fe u₁) e.fpBits e.valLaneBits (e.fpBits + 8) e.tMin) hfe
  hse.symm ▸ (congrArg RootForestEnv.nSlice hfe).symm ▸ (hsl.toBTreeSliceRep h (w := fe.w)
    (streamBase := fe.streamBase) (sliceBitOff := rootSliceOff fe u₁)
    (congrArg (2 * ·) (congrArg RootForestEnv.tableCap1 hfe) ▸ hins)).2

/-- Both the level-1 root table capacity and the shared root value-pool capacity are positive in
every `ValidRegime`. -/
theorem canonical_root_caps_pos {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    1 ≤ (canonicalSchedule h).tableCap 1 ∧ 1 ≤ (canonicalSchedule h).rootValPoolCap := by
  let P := canonicalSchedule h
  have h2d := P.two_le_depth
  have h1d : 1 < P.depth := Nat.lt_of_lt_of_le Nat.one_lt_two h2d
  have hd2 : 1 ≤ P.delta 2 := delta_pos_of_le_depth h h2d
  have hlow2 : P.nLow 2 < P.nFloor 2 :=
    Nat.sub_lt (Nat.zero_lt_of_lt (P.delta_lt_nFloor 2 (by decide) h2d)) hd2
  exact ⟨Nat.sub_pos_of_lt ((Nat.mul_le_mul_left (P.branchFactor 1) hlow2.le).trans_lt
      ((P.nFloor_step_le 1 h1d).trans_lt
        (Nat.lt_add_of_pos_right (delta_pos_of_le_depth h h1d.le)))),
    Nat.sub_pos_of_lt ((Nat.mul_lt_mul_of_pos_left hlow2 (P.numNodes_pos 2)).trans_le
      (P.numNodes_mul_nFloor_le_cap h2d))⟩

/-! ## Section 5: Closed Non-Vacuity Witnesses -/

private theorem witnessRegime :
    ValidRegime (thresholdN 1 1 ^ 2) 1 (thresholdN 1 1) (2 ^ (thresholdLogN 1 1 - 2))
      1 1 1 1 := by
  have h4 := ValidRegime.four_le_thresholdLogN 1 1
  have htn := thresholdN_eq 1 1
  have h410 : 4 ^ 10 ≤ thresholdLogN 1 1 := (by decide : 4 ^ 10 ≤ 2560000).trans
    ((Nat.le_mul_of_pos_right _ (by decide : 1 ≤ (max 1 1 + 1 + 4) ^ 4)).trans
      (poly_le_thresholdLogN 1 1))
  refine ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, (pow_one _).ge, (pow_one _).le,
    Nat.two_pow_pos _, Nat.pow_le_pow_right Nat.two_pos (by omega), ?_⟩
  have hlog : thresholdLogN 1 1 ≤ Nat.log 2 (thresholdN 1 1) :=
    (Nat.le_log_iff_pow_le Nat.one_lt_two (by
      rw [htn]
      exact (Nat.two_pow_pos _).ne')).mpr htn.symm.le
  calc thresholdN 1 1 ^ 10 = (2 ^ (thresholdLogN 1 1 - 2) * 4) ^ 10 := by
        rw [htn, show (4 : ℕ) = 2 ^ 2 by decide, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    _ = (2 ^ (thresholdLogN 1 1 - 2)) ^ 10 * 4 ^ 10 := Nat.mul_pow _ _ _
    _ ≤ (2 ^ (thresholdLogN 1 1 - 2)) ^ 10 * Nat.log 2 (thresholdN 1 1) :=
        Nat.mul_le_mul_left _ (h410.trans hlog)

private theorem rootForestBits_le_poly {fe : RootForestEnv} {w N : ℕ}
    (hN : 8 ≤ N) (hnr : fe.numRoots ≤ N) (htc : fe.tableCap1 ≤ N)
    (hpc : fe.poolCap ≤ N) (hK : fe.slabSize ≤ N) (hv0 : fe.valBits = 0)
    (hptr : fe.ptrBits ≤ w) (hq : fe.quot1Bits ≤ w)
    (hvl : fe.valLaneBits ≤ w) (hnm : fe.fpBits + 8 ≤ w)
    (h2k : 2 * fe.tMin * (fe.fpBits + 2) ≤ w) (h2v : 2 * fe.tMin * fe.valLaneBits ≤ w)
    (hnSl : fe.nSlice ≤ (8 * fe.tableCap1) / (fe.tMin - 1) + 64) :
    rootForestBits fe ≤ 64 * N * N * w := by
  have hfp : fe.fpBits ≤ w := by omega
  have hq_div := (Nat.div_le_self (8 * fe.tableCap1) (fe.tMin - 1)).trans
    (by omega : 8 * fe.tableCap1 ≤ 8 * N)
  have hnd : (fe.fpBits + 8) + 2 * fe.tMin * (fe.fpBits + 2) +
      2 * fe.tMin * fe.valLaneBits ≤ 3 * w := by omega
  have h1sl : oneSliceBits fe ≤ 50 * N * w := by
    dsimp only [oneSliceBits]
    have h2v_Nw : 2 * fe.valLaneBits ≤ 2 * N * w := by nlinarith only [hvl, hN]
    nlinarith only [Nat.mul_le_mul (by omega : fe.nSlice ≤ 16 * N) hnd, h2v_Nw]
  have hdir : rootHdrBits fe + rootPoolDirFieldsOf fe * fe.ptrBits ≤ 12 * N * N * w := by
    have hd1 := (Nat.div_le_self fe.tableCap1 fe.slabSize).trans htc
    have hd2 := (Nat.div_le_self fe.poolCap fe.slabSize).trans hpc
    have hf : 2 * fe.numRoots + rootPoolDirFieldsOf fe ≤ 12 * N * N := by
      dsimp only [rootPoolDirFieldsOf]
      nlinarith only [hnr, hd1, hd2, hK, hN]
    dsimp only [rootHdrBits]
    calc 2 * fe.numRoots * fe.ptrBits + rootPoolDirFieldsOf fe * fe.ptrBits
        = (2 * fe.numRoots + rootPoolDirFieldsOf fe) * fe.ptrBits := by ring
      _ ≤ (12 * N * N) * w := Nat.mul_le_mul hf hptr
  have h64 : rootForestBits fe ≤ 64 * (N * N * w) := by
    dsimp only [rootForestBits, rootForestMetaBits]
    rw [hv0, Nat.mul_zero, Nat.add_zero]
    have hnr_tc := Nat.mul_le_mul hnr htc
    linarith only [hdir.trans_eq (by ring : 12 * N * N * w = 12 * (N * N * w)),
      (Nat.mul_le_mul hnr h1sl).trans_eq (by ring : N * (50 * N * w) = 50 * (N * N * w)),
      (Nat.mul_le_mul hnr_tc hfp).trans_eq (by ring : N * N * w = 1 * (N * N * w)),
      (Nat.mul_le_mul hnr_tc hq).trans_eq (by ring : N * N * w = 1 * (N * N * w))]
  exact h64.trans_eq (by ring)

-- Closed witness instantiating `canonicalRootForestEnv_valid`, `RootForestEnvValid.slice`,
-- `RootForestEnvValid.pool`, and `rootForestBits_le_allRootTablesBits_add`.
private example :
    ∃ totalBits s,
      RootForestEnvValid (4 * thresholdLogN 1 1) totalBits 1
        (canonicalRootForestEnv witnessRegime (4 * thresholdLogN 1 1) 0 0) s ∧
      BTreeEnvValid (4 * thresholdLogN 1 1) totalBits
        (canonicalRootForestEnv witnessRegime (4 * thresholdLogN 1 1) 0 0).nSlice
        (rootSliceEnv (canonicalRootForestEnv witnessRegime (4 * thresholdLogN 1 1) 0 0) 0) s ∧
      RootPoolEnvValid (4 * thresholdLogN 1 1) totalBits 1
        (rootPoolEnv (canonicalRootForestEnv witnessRegime (4 * thresholdLogN 1 1) 0 0)) ∧
      rootForestBits (canonicalRootForestEnv witnessRegime (4 * thresholdLogN 1 1) 0 0) ≤
        (canonicalSchedule witnessRegime).allRootTablesBits +
          52000 * 2 ^ (thresholdLogN 1 1 - 2) := by
  have hgen : ∀ {U V n R : ℕ} (L : ℕ) (h : ValidRegime U V n R 1 1 1 1),
      V = 1 → n = 2 ^ L → U = n ^ 2 → 2560000 ≤ L →
      U ≤ 2 ^ (4 * L) ∧ V ≤ 2 ^ (4 * L) ∧
        rootForestBits (canonicalRootForestEnv h (4 * L) 0 0) + 1 ≤ 2 ^ (4 * L) := by
    intro U V n R L h hV hn hU h2m
    set w := 4 * L
    set P := canonicalSchedule h
    set fe := canonicalRootForestEnv h w 0 0
    have hfitU : U ≤ 2 ^ w := by
      rw [hU, hn, ← Nat.pow_mul]
      exact Nat.pow_le_pow_right Nat.two_pos (by omega)
    have hv0 : fe.valBits = 0 :=
      (canonicalSchedule_valBound h ▸ hV ▸ Nat.clog_one_right 2 : Nat.clog 2 P.valBound = 0)
    have hnr : fe.numRoots ≤ n :=
      (P.numNodes_le_cap (Nat.one_le_of_lt P.two_le_depth)).trans_eq (canonicalSchedule_cap h)
    obtain ⟨-, htd, h2tc, -⟩ := canonical_tailDirCap_lt_n h
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hnm_w, h2k_w, h2v_w⟩ :=
      canonical_rootBTree_bounds h hfitU
    have h8n : 8 ≤ n := hn ▸ (by decide : 8 ≤ 2 ^ 4).trans
      (Nat.pow_le_pow_right Nat.two_pos (by omega : 4 ≤ L))
    have hptr_w : fe.ptrBits ≤ w := by
      rw [show fe.ptrBits = Nat.clog 2 (P.cap + 2) from rfl, canonicalSchedule_cap h]
      exact Nat.clog_le_of_le_pow ((by nlinarith only [h8n] : n + 2 ≤ n ^ 2).trans (hU ▸ hfitU))
    have hrf_le : rootForestBits fe ≤ 64 * n * n * (4 * L) :=
      rootForestBits_le_poly h8n hnr ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans h2tc.le)
        ((Nat.sub_le _ _).trans (canonicalSchedule_cap h).le)
        ((Nat.le_mul_of_pos_left _ (Nat.mul_pos Nat.two_pos (P.numNodes_pos 1))).trans htd.le)
        hv0 hptr_w (canonical_quot1_w_le h hfitU)
        (Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) h2v_w) hnm_w
        (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ Nat.two_pos)) h2k_w)
        (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) h2v_w) le_rfl
    have hwn : 256 * L + 1 ≤ n := (by nlinarith only [h2m] : 256 * L + 1 ≤ L * L).trans
      ((sq L).symm ▸ (Nat.pow_le_two_pow (by decide : 1 ≤ 2)
        (by omega : 4 * 2 ^ 2 ≤ L)).trans_eq hn.symm)
    have hnn : n * (n * n) ≤ 2 ^ w := by
      rw [hn, ← Nat.pow_add, ← Nat.pow_add]
      exact Nat.pow_le_pow_right Nat.two_pos (by omega)
    have hstep : 64 * n * n * (4 * L) + 1 ≤ (256 * L + 1) * (n * n) := by
      rw [show 64 * n * n * (4 * L) = 256 * L * (n * n) by ring,
        show (256 * L + 1) * (n * n) = 256 * L * (n * n) + n * n by ring]
      exact Nat.add_le_add_left
        (Nat.mul_le_mul (hn.symm ▸ Nat.one_le_two_pow) (hn.symm ▸ Nat.one_le_two_pow)) _
    exact ⟨hfitU, hV ▸ Nat.one_le_two_pow,
      ((Nat.add_le_add_right hrf_le 1).trans hstep).trans ((Nat.mul_le_mul_right _ hwn).trans hnn)⟩
  set w := 4 * thresholdLogN 1 1
  set fe := canonicalRootForestEnv witnessRegime w 0 0
  obtain ⟨hfitU, hfitV, hfb_le⟩ := hgen (thresholdLogN 1 1) witnessRegime rfl (thresholdN_eq 1 1)
    rfl ((Nat.le_mul_of_pos_right 2560000 (by positivity)).trans (poly_le_thresholdLogN 1 1))
  let s : Memory.State :=
    { mem := fun _ => 0, frontier := packedWords (rootForestBits fe + 1) 1 w }
  have hv := canonicalRootForestEnv_valid witnessRegime (totalBits := rootForestBits fe + 1)
    (streamBase := 0) (forestBitOff := 0) (s := s) hfitU hfitV
    ((Nat.zero_add (rootForestBits fe)).trans_lt (Nat.lt_succ_self _)) hfb_le
    (Nat.zero_add (packedWords (rootForestBits fe + 1) 1 w)).le
  exact ⟨rootForestBits fe + 1, s, hv, hv.slice hv.numRoots_pos, hv.pool,
    rootForestBits_le_allRootTablesBits_add witnessRegime⟩

-- Closed witness instantiating `RootStorageRep` on empty zero-initialized memory.
private example :
    RootStorageRep witnessRegime
      (canonicalRootForestEnv witnessRegime (4 * thresholdLogN 1 1) 0 0)
      (fun _ => StorageTable.empty ((canonicalSchedule witnessRegime).idBits 1)
        ((canonicalSchedule witnessRegime).tableCap 1)
        ((canonicalSchedule witnessRegime).quotUniv_pos 1)
        (canonicalSchedule witnessRegime).val_pos)
      (fun _ => 0) ∧
    (∀ u₁ : Fin ((canonicalSchedule witnessRegime).numNodes 1),
      readRootCount (canonicalRootForestEnv witnessRegime (4 * thresholdLogN 1 1) 0 0)
        (fun _ => 0) u₁.val = 0) := by
  set w := 4 * thresholdLogN 1 1
  set P := canonicalSchedule witnessRegime
  set fe := canonicalRootForestEnv witnessRegime w 0 0
  set mem : ℕ → ℕ := fun _ => 0
  have hmem0 : ∀ b o k w', readBitsAt b o k w' mem = 0 := fun _ _ _ _ => readBitSlice_zero rfl rfl
  have hc0 : rootCountsOf fe mem = fun _ => 0 := by
    funext u
    simp only [rootCountsOf, readRootCount, hmem0, ite_self]
  have hK : 1 ≤ (rootPoolEnv fe).slabSize := by
    have := (canonical_tailDirCap_lt_n witnessRegime).1
    dsimp only [rootPoolEnv, fe, canonicalRootForestEnv]
    omega
  have hpool0 : RootPoolRep 1 (rootPoolEnv fe) (rootCountsOf fe mem) (fun _ _ => 0) mem := by
    rw [hc0]
    exact ⟨by simp only [Finset.sum_const_zero, Nat.zero_le],
      by simp only [readDirField, hmem0, Nat.zero_mul, Nat.add_zero, Finset.sum_const_zero],
      fun _ _ => ⟨Nat.zero_le _,
        by simp only [readDirField, hmem0, Nat.zero_mul, le_refl],
        by
          simp only [readDirField, hmem0, Nat.zero_mul, Nat.sub_zero]
          omega,
        fun _ hk => absurd hk (Nat.not_lt_zero _)⟩,
      fun _ _ _ hj => absurd (by simpa only [readDirField, hmem0] using hj) (Nat.not_lt_zero _),
      fun _ hps => absurd (by simpa only [readDirField, hmem0] using hps) (Nat.not_lt_zero _),
      fun _ _ _ hord =>
        absurd (by simpa only [readDirField, hmem0, Nat.zero_mul, Nat.sub_zero] using hord)
          (Nat.not_lt_zero _),
      fun _ hpt => absurd (by simpa only [readDirField, hmem0] using hpt) (Nat.not_lt_zero _)⟩
  have hcore0 : RootForestCoreRep witnessRegime fe (fun _ _ => 0) mem :=
    ⟨rfl, hpool0, fun _ _ => by simp only [readRootInsCount, hmem0, Nat.zero_le],
      fun _ _ _ hi => absurd (by simpa only [readRootCount, hmem0] using hi) (Nat.not_lt_zero _),
      fun _ _ _ hi _ _ =>
        absurd (by simpa only [readRootCount, hmem0] using hi) (Nat.not_lt_zero _),
      fun _ _ => Or.inl ⟨by simp only [extractBTreeSlice, hmem0], by
        funext _
        simp only [rootMapOf, rootMapPrefix, readRootCount, hmem0, List.range_zero,
          List.find?_nil]⟩⟩
  exact ⟨⟨fun _ _ => 0, hcore0, fun _ _ => by
      simp only [StorageTable.query_empty, Option.map_none, rootMapOf, rootMapPrefix,
        readRootCount, hmem0, List.range_zero, List.find?_nil]⟩,
    fun _ => by simp only [readRootCount, hmem0]⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage

end
