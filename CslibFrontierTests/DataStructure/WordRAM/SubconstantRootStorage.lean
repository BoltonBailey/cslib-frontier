/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Compact
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Delete
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Insert
public import CslibFrontierTests.SubconstantParams
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Space

/-!
# Closed Non-Vacuity Tests for `RootStorage`

Exercises the six `SubconstantRedundancy.RootStorage` modules (`Base`, `Query`, `Init`, `Compact`,
`Insert`, and `Delete`) toward `#5349` ([LiLiangYuZhou2024]) on the shared
`CslibFrontierTests.SubconstantParams.sublinearRegimeOf` fixture (`n = thresholdN 1 1`,
`U = n ^ 2`, `R = 2 ^ (thresholdLogN 1 1 - 2)`, varying only `V`):

* `test_rootStorage_base_fixed_width`: fixed-width `w = 4 * thresholdLogN 1 1` (`V = 1`)
  instantiation of `canonicalRootForestEnv_valid`, `RootForestEnvValid.slice`,
  `RootForestEnvValid.pool`, `rootForestBits_le_allRootTablesBits_add`,
  empty `RootStorageRep`, and zero root counts on zero-initialized memory (using
  `Layout.fits_layoutTotalBits_and_space` for the word-fit bound);
* `test_rootStorage_query_overwrite`: `V = 2` empty-forest `rootQueryGenProg_framedTriple`,
  `rootOverwriteGenProg_framedTriple`, and `RootStorageRep.count_eq_card_dom` via
  the shared zero-state helpers `exists_valid_rootForest_state` and `rootStorageRep_empty_zero`;
* `test_rootStorage_init_clear`: `V = 3` `rootInitAllGenProg_framedTriple` followed by
  `rootClearOneGenProg_framedTriple`;
* `test_rootStorage_compact`: `V = 3` `rootInitAllGenProg_framedTriple` followed by
  `rootCompactIfFull_framedTriple`;
* `test_rootStorage_insert`: `V = 3` `rootInitAllGenProg_framedTriple` followed by
  `rootInsertGenProg_framedTriple`;
* `test_rootStorage_delete`: `V = 3` `rootInitAllGenProg_framedTriple` followed by
  `rootDeleteGenProg_framedTriple`.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.SubconstantRootStorage

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage
open CslibFrontierTests.SubconstantParams
open Finset

/-- Zero-initialized memory satisfies `RootStorageRep` for the all-empty level-1 root forest of any
`ValidRegime` and any `(w, streamBase, forestBitOff)`. -/
private theorem rootStorageRep_empty_zero {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w streamBase forestBitOff : ℕ) :
    RootStorageRep h (canonicalRootForestEnv h w streamBase forestBitOff)
      (fun _ => StorageTable.empty _ _ ((canonicalSchedule h).quotUniv_pos 1)
        (canonicalSchedule h).val_pos) (fun _ => 0) := by
  set fe := canonicalRootForestEnv h w streamBase forestBitOff
  have hmem0 : ∀ b o k w', readBitsAt b o k w' (fun _ => 0) = 0 := fun _ _ _ _ => by
    rw [readBitsAt]
    exact readBitSlice_zero rfl rfl
  have hnot0 : ∀ b o k w' x, ¬ x < readBitsAt b o k w' (fun _ => 0) :=
    fun _ _ _ _ _ hx => Nat.not_lt_zero _ (hmem0 _ _ _ _ ▸ hx)
  have hc0 : rootCountsOf fe (fun _ => 0) = fun _ => 0 :=
    funext fun _ => by simp only [rootCountsOf, readRootCount, hmem0, ite_self]
  have hrm0 : ∀ u k, rootMapOf fe (fun _ => 0) u k = none := fun _ _ => by
    simp only [rootMapOf, rootMapPrefix, readRootCount, hmem0, List.range_zero, List.find?_nil]
  have hK : 0 < 2 * (rootPoolEnv fe).slabSize := by
    dsimp only [rootPoolEnv, fe, canonicalRootForestEnv, TreeSchedule.rootSlabSize]
    exact Nat.mul_pos Nat.two_pos (Nat.pow_pos (Nat.clog_pos Nat.one_lt_two (by omega)))
  have hpool0 : RootPoolRep V (rootPoolEnv fe) (rootCountsOf fe (fun _ => 0))
      (fun _ _ => 0) (fun _ => 0) := by
    rw [hc0]
    exact ⟨by simp only [sum_const_zero, Nat.zero_le],
      by simp only [readDirField, hmem0, Nat.zero_mul, Nat.add_zero, sum_const_zero],
      fun _ _ => ⟨Nat.zero_le _, by simp only [readDirField, hmem0, Nat.zero_mul, le_refl],
        by simpa only [readDirField, hmem0, Nat.zero_mul, Nat.sub_zero] using hK,
        fun _ hk => (Nat.not_lt_zero _ hk).elim⟩,
      fun _ _ _ hj => (hnot0 _ _ _ _ _ hj).elim, fun _ hps => (hnot0 _ _ _ _ _ hps).elim,
      fun _ _ _ hord => (Nat.not_lt_zero _ (by
        simpa only [readDirField, hmem0, Nat.zero_mul, Nat.sub_zero] using hord)).elim,
      fun _ hpt => (hnot0 _ _ _ _ _ hpt).elim⟩
  exact ⟨fun _ _ => 0,
    ⟨rfl, hpool0, fun _ _ => by simp only [readRootInsCount, hmem0, Nat.zero_le],
      fun _ _ _ hi => (hnot0 _ _ _ _ _ hi).elim, fun _ _ _ hi _ _ => (hnot0 _ _ _ _ _ hi).elim,
      fun _ _ => Or.inl ⟨by simp only [extractBTreeSlice, hmem0], funext (hrm0 _)⟩⟩,
    fun _ _ => by simp only [StorageTable.query_empty, Option.map_none, hrm0]⟩

/-- Every `ValidRegime` admits a word width `w`, bitstream capacity `totalBits`, and
zero-initialized `Memory.WellFormed` state validating `canonicalRootForestEnv h w 0 0`. -/
private theorem exists_valid_rootForest_state {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    ∃ (w totalBits : ℕ) (s : Memory.State),
      s.mem = (fun _ => 0) ∧ Memory.WellFormed w s ∧
      RootForestEnvValid w totalBits V (canonicalRootForestEnv h w 0 0) s := by
  let totalBits := rootForestBits (canonicalRootForestEnv h 0 0 0) + 1
  let c := Nat.clog 2 totalBits
  let w := max (max (Nat.clog 2 U) (Nat.clog 2 V)) (c + 3)
  let s : Memory.State := ⟨fun _ => 0, packedWords totalBits 1 w⟩
  have hfit (x : ℕ) (hx : Nat.clog 2 x ≤ w) : x ≤ 2 ^ w :=
    (Nat.le_pow_clog Nat.one_lt_two x).trans (Nat.pow_le_pow_right Nat.two_pos hx)
  have hv := canonicalRootForestEnv_valid h (totalBits := totalBits) (streamBase := 0)
    (forestBitOff := 0) (s := s)
    (hfit U ((le_max_left _ _).trans (le_max_left _ _)))
    (hfit V ((le_max_right _ _).trans (le_max_left _ _)))
    ((Nat.zero_add _).trans_lt (Nat.lt_succ_self _))
    (hfit totalBits ((Nat.le_add_right c 3).trans (le_max_right _ _)))
    (Nat.zero_add _).le
  have hw_pos : 0 < w := Nat.lt_of_lt_of_le (by decide : 0 < 96) hv.w_ge
  have hdiv : (totalBits * 1 + w - 1) / w ≤ totalBits + 1 :=
    (Nat.div_le_div_right (by omega : totalBits * 1 + w - 1 ≤ totalBits + w)).trans
      ((Nat.add_div_right totalBits hw_pos).le.trans
        (Nat.add_le_add_right (Nat.div_le_self _ _) 1))
  have hc : totalBits ≤ 2 ^ c := Nat.le_pow_clog Nat.one_lt_two totalBits
  have hc_pos : 1 ≤ 2 ^ c := Nat.two_pow_pos c
  have h8 : 2 ^ c * 8 ≤ 2 ^ w :=
    Nat.pow_add 2 c 3 ▸ Nat.pow_le_pow_right Nat.two_pos (le_max_right _ _)
  have hfr : packedWords totalBits 1 w < 2 ^ w := by
    dsimp only [packedWords]
    omega
  exact ⟨w, totalBits, s, rfl, ⟨hfr, fun _ => Nat.two_pow_pos w⟩, hv⟩

/-- Fixed-width (`w = 4 * thresholdLogN 1 1`, `V = 1`) witness instantiating
`canonicalRootForestEnv_valid`, `RootForestEnvValid.slice`, `RootForestEnvValid.pool`,
`rootForestBits_le_allRootTablesBits_add`, empty `RootStorageRep`, and zero root counts on
zero-initialized memory. -/
theorem test_rootStorage_base_fixed_width :
    let h := sublinearRegimeOf (V := 1) le_rfl
    let w := 4 * thresholdLogN 1 1
    let fe := canonicalRootForestEnv h w 0 0
    ∃ totalBits s,
      RootForestEnvValid w totalBits 1 fe s ∧
      BTreeEnvValid w totalBits fe.nSlice (rootSliceEnv fe 0) s ∧
      RootPoolEnvValid w totalBits 1 (rootPoolEnv fe) ∧
      rootForestBits fe ≤
        (canonicalSchedule h).allRootTablesBits + 52000 * 2 ^ (thresholdLogN 1 1 - 2) ∧
      RootStorageRep h fe
        (fun _ => StorageTable.empty ((canonicalSchedule h).idBits 1)
          ((canonicalSchedule h).tableCap 1)
          ((canonicalSchedule h).quotUniv_pos 1)
          (canonicalSchedule h).val_pos) (fun _ => 0) ∧
      ∀ u₁ : Fin ((canonicalSchedule h).numNodes 1),
        readRootCount fe (fun _ => 0) u₁.val = 0 := by
  intro h w fe
  have hfitU : thresholdN 1 1 ^ 2 ≤ 2 ^ w := by
    rw [thresholdN_eq 1 1, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right Nat.two_pos (by omega)
  obtain ⟨_, hfit_tb, _⟩ := Layout.fits_layoutTotalBits_and_space h hfitU Nat.one_le_two_pow
  have hrf_eq : rootForestBits fe =
      rootForestBits (canonicalRootForestEnv h 0 0
        (Layout.forestBitOffOf (canonicalSchedule h))) := rfl
  have hrf_lt : 0 + rootForestBits fe < Layout.layoutTotalBits h := by
    dsimp only [Layout.layoutTotalBits, Layout.leafSlotsBaseOffOf, Layout.payloadBaseOffOf]
    rw [hrf_eq]
    omega
  let s : Memory.State := ⟨fun _ => 0, packedWords (Layout.layoutTotalBits h) 1 w⟩
  have hv := canonicalRootForestEnv_valid h (totalBits := Layout.layoutTotalBits h)
    (streamBase := 0) (forestBitOff := 0) (s := s) hfitU Nat.one_le_two_pow hrf_lt
    (Nat.le_of_lt hfit_tb) (Nat.zero_add _).le
  exact ⟨Layout.layoutTotalBits h, s, hv, hv.slice hv.numRoots_pos, hv.pool,
    rootForestBits_le_allRootTablesBits_add h, rootStorageRep_empty_zero h w 0 0,
    fun _ => by
      rw [readRootCount, readBitsAt]
      exact readBitSlice_zero rfl rfl⟩

/-- Closed `V = 2` witness exercising `RootStorageRep.count_eq_card_dom`,
`rootQueryGenProg_framedTriple`, and `rootOverwriteGenProg_framedTriple` on an empty forest. -/
theorem test_rootStorage_query_overwrite :
    ∃ (U V n R p_min q_min p_max q_max w totalBits : ℕ)
      (hreg : ValidRegime U V n R p_min q_min p_max q_max) (s : Memory.State),
      1 < V ∧
      let fe := canonicalRootForestEnv hreg w 0 0
      let tbl : Fin ((canonicalSchedule hreg).numNodes 1) →
          StorageTable ((canonicalSchedule hreg).idBits 1) ((canonicalSchedule hreg).tableCap 1)
            ((canonicalSchedule hreg).quotUniv 1) (canonicalSchedule hreg).valBound :=
        fun _ => StorageTable.empty _ _ ((canonicalSchedule hreg).quotUniv_pos 1)
          (canonicalSchedule hreg).val_pos
      let u0 : Fin ((canonicalSchedule hreg).numNodes 1) :=
        ⟨0, (canonicalSchedule hreg).numNodes_pos 1⟩
      let k0 : Fin (2 ^ (canonicalSchedule hreg).idBits 1) := ⟨0, Nat.two_pow_pos _⟩
      RootStorageRep hreg fe tbl s.mem ∧
      readRootCount fe s.mem 0 = (tbl u0).tableMeta.dom.card ∧
      Memory.FramedTriple w s (rootQueryGenProg (fe, (u0.val, k0.val))) 270 ∅
        (fun res t => t = s ∧ res = ⟨0, 0, 0⟩) ∧
      Memory.FramedTriple w s
        (rootOverwriteGenProg (fe, ⟨u0.val, k0.val, 0, 0⟩)) 274
        (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)) (fun _ t =>
          Memory.WellFormed w t ∧ t.frontier = s.frontier ∧
          rootForestPot fe t.mem = rootForestPot fe s.mem ∧
          RootStorageRep hreg fe tbl t.mem) := by
  let hreg := sublinearRegimeOf (V := 2) (by decide)
  obtain ⟨w, totalBits, s, hs0, hwf, hv⟩ := exists_valid_rootForest_state hreg
  have hrep : RootStorageRep hreg (canonicalRootForestEnv hreg w 0 0)
      (fun _ => StorageTable.empty _ _ ((canonicalSchedule hreg).quotUniv_pos 1)
        (canonicalSchedule hreg).val_pos) s.mem := by
    rw [hs0]
    exact rootStorageRep_empty_zero hreg w 0 0
  let u0 : Fin ((canonicalSchedule hreg).numNodes 1) :=
    ⟨0, (canonicalSchedule hreg).numNodes_pos 1⟩
  let k0 : Fin (2 ^ (canonicalSchedule hreg).idBits 1) := ⟨0, Nat.two_pow_pos _⟩
  let qv : Fin ((canonicalSchedule hreg).quotUniv 1) × Fin (canonicalSchedule hreg).valBound :=
    (⟨0, (canonicalSchedule hreg).quotUniv_pos 1⟩,
      ⟨0, (canonicalSchedule_valBound hreg).symm ▸ Nat.two_pos⟩)
  exact ⟨_, _, _, _, _, _, _, _, w, totalBits, hreg, s, by decide, hrep,
    hrep.count_eq_card_dom u0,
    (rootQueryGenProg_framedTriple hv hrep u0 k0).mono le_rfl fun _ _ ⟨ht, hres⟩ =>
      ⟨ht, by simpa only [StorageTable.query_empty] using hres⟩,
    (rootOverwriteGenProg_framedTriple hv hwf hrep u0 k0 qv).mono le_rfl
      fun _ _ ⟨hwf', hfr', hpot', hrep', _⟩ => ⟨hwf', hfr', hpot', by
        simpa only [StorageTable.dom_empty, notMem_empty, dite_false,
          Function.update_eq_self] using hrep'⟩⟩

/-- Closed `V = 3` witness exercising `rootInitAllGenProg_framedTriple` followed by
`rootClearOneGenProg_framedTriple`. -/
theorem test_rootStorage_init_clear :
    ∃ (U V n R p_min q_min p_max q_max w totalBits : ℕ)
      (hreg : ValidRegime U V n R p_min q_min p_max q_max) (s : Memory.State),
      1 < V ∧
      let fe := canonicalRootForestEnv hreg w 0 0
      0 < fe.numRoots ∧
      2 ≤ fe.slabSize ∧
      let emptyTbls :
          Fin ((canonicalSchedule hreg).numNodes 1) →
            StorageTable ((canonicalSchedule hreg).idBits 1) ((canonicalSchedule hreg).tableCap 1)
              ((canonicalSchedule hreg).quotUniv 1) (canonicalSchedule hreg).valBound :=
        fun _ => StorageTable.empty _ _ ((canonicalSchedule hreg).quotUniv_pos 1)
          (canonicalSchedule hreg).val_pos
      let u0 : Fin ((canonicalSchedule hreg).numNodes 1) :=
        ⟨0, (canonicalSchedule hreg).numNodes_pos 1⟩
      Memory.FramedTriple w s (rootInitAllGenProg fe) (20 * fe.numRoots + 8)
        (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)) fun () t₁ =>
        Memory.WellFormed w t₁ ∧
        t₁.frontier = s.frontier ∧
        rootForestPot fe t₁.mem = 0 ∧
        RootStorageRep hreg fe emptyTbls t₁.mem ∧
        Memory.FramedTriple w t₁ (rootClearOneGenProg (fe, u0.val))
          ((36 * fe.slabSize + 12) * (emptyTbls u0).tableMeta.dom.card + 14)
          (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)) fun () t₂ =>
          Memory.WellFormed w t₂ ∧
          t₂.frontier = s.frontier ∧
          memoryCost (rootClearOneGenProg (fe, u0.val)) t₁ + rootForestPot fe t₂.mem ≤ 14 ∧
          RootStorageRep hreg fe (Function.update emptyTbls u0 (emptyTbls u0)) t₂.mem := by
  let hreg := sublinearRegimeOf (V := 3) (by decide)
  obtain ⟨w, totalBits, s, _, hwf, hv⟩ := exists_valid_rootForest_state hreg
  have h2c : 2 ≤ Nat.clog 2 ((canonicalSchedule hreg).cap + 2) :=
    (show 2 ≤ Nat.clog 2 (2 ^ 2) from (Nat.clog_pow 2 2 Nat.one_lt_two).ge).trans
      (Nat.clog_mono_right 2 (Nat.add_le_add_right (canonicalSchedule hreg).two_le_cap 2))
  exact ⟨_, _, _, _, _, _, _, _, w, totalBits, hreg, s,
    (Nat.lt_succ_self 1).trans (Nat.lt_succ_self 2), hv.numRoots_pos,
    (Nat.le_add_left 2 2).trans (Nat.pow_le_pow_left h2c 2),
    (rootInitAllGenProg_framedTriple hv hwf rfl).mono le_rfl
      fun _ t₁ ⟨hwf1, hfr1, hpot1, hrep1, _⟩ => ⟨hwf1, hfr1, hpot1, hrep1,
        (rootClearOneGenProg_framedTriple (hv.of_frontier hfr1.ge) hwf1 hrep1
          ⟨0, (canonicalSchedule hreg).numNodes_pos 1⟩).mono le_rfl
          fun _ t₂ ⟨hwf2, hfr2, hpot2, hrep2, _⟩ => ⟨hwf2, hfr2.trans hfr1, by
            rw [hpot1, StorageTable.dom_empty, Finset.card_empty] at hpot2
            exact hpot2, hrep2⟩⟩⟩

/-- Closed `V = 3` witness exercising `rootInitAllGenProg_framedTriple` followed by
`rootCompactIfFull_framedTriple`. -/
theorem test_rootStorage_compact :
    ∃ (U V n R p_min q_min p_max q_max w totalBits : ℕ)
      (hreg : ValidRegime U V n R p_min q_min p_max q_max) (s : Memory.State),
      1 < V ∧
      let fe := canonicalRootForestEnv hreg w 0 0
      0 < fe.numRoots ∧
      1 ≤ (canonicalSchedule hreg).tableCap 1 ∧
      let emptyTbls :
          Fin ((canonicalSchedule hreg).numNodes 1) →
            StorageTable ((canonicalSchedule hreg).idBits 1) ((canonicalSchedule hreg).tableCap 1)
              ((canonicalSchedule hreg).quotUniv 1) (canonicalSchedule hreg).valBound :=
        fun _ => StorageTable.empty _ _ ((canonicalSchedule hreg).quotUniv_pos 1)
          (canonicalSchedule hreg).val_pos
      let u0 : Fin ((canonicalSchedule hreg).numNodes 1) :=
        ⟨0, (canonicalSchedule hreg).numNodes_pos 1⟩
      Memory.FramedTriple w s (rootInitAllGenProg fe) (20 * fe.numRoots + 8)
        (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)) fun () t₁ =>
        RootStorageRep hreg fe emptyTbls t₁.mem ∧
        Memory.FramedTriple w t₁ (rootCompactIfFullGenProg (fe, u0.val))
          (2362 * fe.tableCap1 + 16)
          (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)) fun insCnt₁ t₂ =>
          Memory.WellFormed w t₂ ∧ t₂.frontier = s.frontier ∧
          insCnt₁ < 2 * fe.tableCap1 ∧
          memoryCost (rootCompactIfFullGenProg (fe, u0.val)) t₁ +
            2500 * ∑ u ∈ range fe.numRoots, readRootInsCount fe t₂.mem u ≤ 4 ∧
          RootStorageRep hreg fe emptyTbls t₂.mem := by
  let hreg := sublinearRegimeOf (V := 3) (by decide)
  obtain ⟨w, totalBits, s, _, hwf, hv⟩ := exists_valid_rootForest_state hreg
  refine ⟨_, _, _, _, _, _, _, _, w, totalBits, hreg, s, by decide,
    hv.numRoots_pos, (canonical_root_caps_pos hreg).1,
    (rootInitAllGenProg_framedTriple hv hwf rfl).mono le_rfl
      fun _ t₁ ⟨hwf1, hfr1, hpot1, ⟨vals, hcore1, hq1⟩, _⟩ => ?_⟩
  refine ⟨⟨vals, hcore1, hq1⟩, (rootCompactIfFull_framedTriple (hv.of_frontier hfr1.ge) hwf1
    hcore1 ((canonicalSchedule hreg).numNodes_pos 1)).mono le_rfl
    fun insCnt₁ t₂ ⟨hwf2, hfr2, _, hins_lt, hpot2, hcore2, _, _, hmap2, _, _, _⟩ => ?_⟩
  have hsum1 : (∑ u ∈ range (canonicalRootForestEnv hreg w 0 0).numRoots,
      readRootInsCount (canonicalRootForestEnv hreg w 0 0) t₁.mem u) = 0 := by
    dsimp only [rootForestPot] at hpot1
    exact (Nat.mul_eq_zero.mp (Nat.add_eq_zero_iff.mp hpot1).2).resolve_left (by decide)
  rw [hsum1, Nat.mul_zero, Nat.zero_add] at hpot2
  refine ⟨hwf2, hfr2.trans hfr1, hins_lt, hpot2, ⟨vals, hcore2, fun u' k' => ?_⟩⟩
  have hm := hq1 u' k'
  rw [StorageTable.query_empty, Option.map_none] at hm
  rw [hmap2 u'.val (hcore1.fe_eq ▸ u'.isLt), Option.map_eq_none_iff.mp hm.symm,
    StorageTable.query_empty, Option.map_none, Option.map_none]

/-- Closed `V = 3` witness exercising `rootInitAllGenProg_framedTriple` followed by
`rootInsertGenProg_framedTriple`. -/
theorem test_rootStorage_insert :
    ∃ (U V n R p_min q_min p_max q_max w totalBits : ℕ)
      (hreg : ValidRegime U V n R p_min q_min p_max q_max) (s : Memory.State),
      ∃ (_ : 1 < V),
      let fe := canonicalRootForestEnv hreg w 0 0
      0 < fe.numRoots ∧
      1 ≤ (canonicalSchedule hreg).tableCap 1 ∧
      1 ≤ (canonicalSchedule hreg).rootValPoolCap ∧
      let emptyTbls :
          Fin ((canonicalSchedule hreg).numNodes 1) →
            StorageTable ((canonicalSchedule hreg).idBits 1) ((canonicalSchedule hreg).tableCap 1)
              ((canonicalSchedule hreg).quotUniv 1) (canonicalSchedule hreg).valBound :=
        fun _ => StorageTable.empty _ _ ((canonicalSchedule hreg).quotUniv_pos 1)
          (canonicalSchedule hreg).val_pos
      let u0 : Fin ((canonicalSchedule hreg).numNodes 1) :=
        ⟨0, (canonicalSchedule hreg).numNodes_pos 1⟩
      let k0 : Fin (2 ^ (canonicalSchedule hreg).idBits 1) := ⟨0, Nat.two_pow_pos _⟩
      let qv0 : Fin ((canonicalSchedule hreg).quotUniv 1) × Fin (canonicalSchedule hreg).valBound :=
        (⟨0, (canonicalSchedule hreg).quotUniv_pos 1⟩, ⟨1, by
          have := canonicalSchedule_valBound hreg
          omega⟩)
      Memory.FramedTriple w s (rootInitAllGenProg fe) (20 * fe.numRoots + 8)
        (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)) fun () t₁ =>
        RootStorageRep hreg fe emptyTbls t₁.mem ∧
        ∃ (hcap_u : (emptyTbls u0).tableMeta.dom.card < (canonicalSchedule hreg).tableCap 1)
          (hk_fr : k0 ∉ (emptyTbls u0).tableMeta.dom),
          Memory.FramedTriple w t₁
            (rootInsertGenProg (fe, ⟨u0.val, k0.val, qv0.1.val, qv0.2.val⟩))
            (2362 * fe.tableCap1 + 46 * fe.slabSize + 2440)
            (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)) fun () t₂ =>
            Memory.WellFormed w t₂ ∧ t₂.frontier = s.frontier ∧
            memoryCost (rootInsertGenProg (fe, ⟨u0.val, k0.val, qv0.1.val, qv0.2.val⟩)) t₁ +
              rootForestPot fe t₂.mem ≤ 5100 ∧
            RootStorageRep hreg fe (Function.update emptyTbls u0
              ((emptyTbls u0).insert k0 qv0 hcap_u hk_fr)) t₂.mem := by
  let hreg := sublinearRegimeOf (V := 3) (by decide)
  obtain ⟨w, totalBits, s, _, hwf, hv⟩ := exists_valid_rootForest_state hreg
  obtain ⟨htc_pos, hpool_pos⟩ := canonical_root_caps_pos hreg
  exact ⟨_, _, _, _, _, _, _, _, w, totalBits, hreg, s, by decide,
    hv.numRoots_pos, htc_pos, hpool_pos, (rootInitAllGenProg_framedTriple hv hwf rfl).mono le_rfl
      fun _ t₁ ⟨hwf1, hfr1, hpot1, hrep1, _⟩ =>
        have hcard := by
          simpa only [StorageTable.dom_empty, Finset.card_empty] using
            Nat.lt_of_lt_of_le Nat.zero_lt_one htc_pos
        have hfr := by
          simp only [StorageTable.dom_empty, Finset.notMem_empty, not_false_eq_true]
        ⟨hrep1, hcard, hfr,
          (rootInsertGenProg_framedTriple (hv.of_frontier hfr1.ge) hwf1 hrep1
            ⟨0, (canonicalSchedule hreg).numNodes_pos 1⟩ ⟨0, Nat.two_pow_pos _⟩
            (⟨0, (canonicalSchedule hreg).quotUniv_pos 1⟩,
              ⟨1, (canonicalSchedule_valBound hreg).symm ▸ by decide⟩)
            hcard hfr (by simpa only [StorageTable.dom_empty, Finset.card_empty,
              Finset.sum_const_zero, zero_add] using hpool_pos)).mono le_rfl
            fun _ t₂ ⟨hwf2, hfr2, hpot2, hrep2, _⟩ => ⟨hwf2, hfr2.trans hfr1, by
              rw [hpot1, Nat.zero_add] at hpot2
              exact hpot2, hrep2⟩⟩⟩

/-- Closed `V = 3` witness exercising `rootInitAllGenProg_framedTriple` followed by
`rootDeleteGenProg_framedTriple`. -/
theorem test_rootStorage_delete :
    ∃ (U V n R p_min q_min p_max q_max w totalBits : ℕ)
      (hreg : ValidRegime U V n R p_min q_min p_max q_max) (s : Memory.State),
      1 < V ∧
      let fe := canonicalRootForestEnv hreg w 0 0
      0 < fe.numRoots ∧
      let emptyTbls := fun (_ : Fin ((canonicalSchedule hreg).numNodes 1)) =>
        StorageTable.empty _ _ ((canonicalSchedule hreg).quotUniv_pos 1)
          (canonicalSchedule hreg).val_pos
      let u0 : Fin ((canonicalSchedule hreg).numNodes 1) :=
        ⟨0, (canonicalSchedule hreg).numNodes_pos 1⟩
      let k0 : Fin (2 ^ (canonicalSchedule hreg).idBits 1) := ⟨0, Nat.two_pow_pos _⟩
      Memory.FramedTriple w s (rootInitAllGenProg fe) (20 * fe.numRoots + 8)
        (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)) fun () t₁ =>
        RootStorageRep hreg fe emptyTbls t₁.mem ∧
        Memory.FramedTriple w t₁ (rootDeleteGenProg (fe, (u0.val, k0.val)))
          (36 * fe.slabSize + 852)
          (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)) fun res t₂ =>
          Memory.WellFormed w t₂ ∧ t₂.frontier = s.frontier ∧ res = ⟨0, 0, 0⟩ ∧
          memoryCost (rootDeleteGenProg (fe, (u0.val, k0.val))) t₁ + rootForestPot fe t₂.mem ≤
            rootForestPot fe t₁.mem + 1044 ∧
          RootStorageRep hreg fe (Function.update emptyTbls u0
            ((emptyTbls u0).delete k0)) t₂.mem := by
  let hreg := sublinearRegimeOf (V := 3) (by decide)
  obtain ⟨w, totalBits, s, _, hwf, hv⟩ := exists_valid_rootForest_state hreg
  exact ⟨_, _, _, _, _, _, _, _, w, totalBits, hreg, s, by decide, hv.numRoots_pos,
    (rootInitAllGenProg_framedTriple hv hwf rfl).mono le_rfl fun _ t₁ ⟨hwf1, hfr1, _, hrep1, _⟩ =>
      ⟨hrep1, (rootDeleteGenProg_framedTriple (hv.of_frontier hfr1.ge) hwf1 hrep1
        ⟨0, (canonicalSchedule hreg).numNodes_pos 1⟩ ⟨0, Nat.two_pow_pos _⟩).mono le_rfl
        fun res t₂ ⟨hwf2, hfr2, hres, hpot2, hrep2, _⟩ => ⟨hwf2, hfr2.trans hfr1, by
          simpa only [StorageTable.query_empty] using hres, hpot2, hrep2⟩⟩⟩

end CslibFrontierTests.DataStructure.WordRAM.SubconstantRootStorage

end
