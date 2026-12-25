/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Base
import CslibFrontier.Computability.WordRAM.Realization.ForRange
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.Insert
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Init
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Query
import CslibFrontier.Foundations.Data.Finset.Update
import CslibFrontier.Tactic.StrideOmega

/-!
# Level-1 Root Storage Forest: Slice Insertion Specification and Lazy Compaction

Intermediate Word-RAM realization step extending
`CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Base`
toward `#5349` ([LiLiangYuZhou2024],
[arXiv:2310.20536v1, Sections 5.2, 5.3, and 5.6](https://arxiv.org/html/2310.20536v1#S5)) with
level-1 B+-tree slice insertion preservation and the lazy compaction pass:

* `RootStorage.ValidRootSlice.insert_spec`: preserves `ValidRootSlice` across `btreeInsert` when
  `insCount ≤ 2 * P.tableCap 1`.
* `RootStorage.rootCompactIfFullGenProg`: parameter-free (`¬ReadsWidth`) lazy compaction program
  that resets the target root B+-tree slice when `readRootInsCount fe mem u₁ ≥ 2 * fe.tableCap1`,
  re-inserts all `count` active keys `(readRootKey fe mem u₁ idx, idx)`, and sets `insCount` to
  `count`.
* `RootStorage.rootCompactIfFull_framedTriple` and `RootStorage.realizes_rootCompactIfFullGen`:
  worst-case cost `2362 * fe.tableCap1 + 16` and amortized potential bound
  `memoryCost prog s + 2500 * ∑ u, insCount' u ≤ 2500 * ∑ u, insCount u + 4`.

## Implementation notes

* Compaction reads active keys directly (`cost = 2` per key read) without an unused quotient read,
  reusing shared header, slot-bound, environment, and arithmetic helpers from `RootStorage.Init`
  and `RootStorage.Query` while keeping internal loop helpers `private`.

## Main definitions

* `RootStorage.rootCompactIfFullGenProg`, `RootStorage.RootCompactIfFullPre`: parameter-free lazy
  slice-compaction program and its admissibility domain.

## Main results

* `RootStorage.ValidRootSlice.insert_spec`, `RootStorage.rootSlice_insert_ready`: abstract level-1
  slice invariant preservation across `btreeInsert` and bundled canonical-slice insertion readiness.
* `RootStorage.rootMapPrefix_succ_of_none`, `RootStorage.sum_insCount_update`: one-slot prefix-map
  extension and single-root `readRootInsCount` sum-update identity shared with `RootStorage.Insert`.
* `RootStorage.rootCompactIfFull_framedTriple`, `RootStorage.realizes_rootCompactIfFullGen`:
  `Memory.FramedTriple` (worst-case and amortized potential bound) and `Realizes .exact`
  certificates for `rootCompactIfFullGenProg`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.Realization.WordEncoding (encode)
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool
open Finset

/-! ## Section 1: Abstract `ValidRootSlice` Insertion Specification -/

/-- Insertion into a valid level-1 root SWAR B+-tree slice (`insCount ≤ 2 * P.tableCap 1`)
preserves `sl'.alloc < rootBTreeNSlice P` and increments `insCount` in `ValidRootSlice`. -/
theorem ValidRootSlice.insert_spec {U V n R p_min q_min p_max q_max insCount q val : ℕ}
    {sl : BTreeSlice} {mapFn : ℕ → Option ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hins : insCount ≤ 2 * (canonicalSchedule h).tableCap 1)
    (hv : ValidRootSlice (canonicalSchedule h) insCount sl mapFn)
    (hq : q < 2 ^ rootBTreeFpBits (canonicalSchedule h))
    (hval : val < 2 ^ rootBTreeValLaneBits (canonicalSchedule h)) :
    let P := canonicalSchedule h
    let sl' := btreeInsert (rootBTreeFpBits P) (rootBTreeValLaneBits P) (rootBTreeTMin P) sl q val
    sl'.alloc < rootBTreeNSlice P ∧
    ValidRootSlice P (insCount + 1) sl' (Function.update mapFn q (some val)) := by
  intro P sl'
  obtain ⟨h8, -, -, -, h64, _, _, hkey_lt, hns_lt, _, -, -, -⟩ :=
    canonical_rootBTree_bounds (w := U) h Nat.lt_two_pow_self.le
  change 8 ≤ rootBTreeTMin P at h8
  change 64 ≤ rootBTreeNSlice P at h64
  change 2 * rootBTreeTMin P < 2 ^ (rootBTreeFpBits P + 2) at hkey_lt
  change rootBTreeNSlice P < 2 ^ rootBTreeValLaneBits P at hns_lt
  obtain ⟨halloc_lt, ⟨h0, rfl⟩ | ⟨ha_pos, T, hrt, hht_lt, hpot, hT⟩⟩ :=
    hv.alloc_and_height_lt h hins
  · let sl0 := ensureRootSlice sl
    have hsl0_alloc : sl0.alloc = 1 := by simp only [sl0, ensureRootSlice, h0, ↓reduceIte]
    have hsl0_root : (BTreeTree.leaf 0 0).rootIdx = sl0.root := by
      simp only [BTreeTree.rootIdx, sl0, ensureRootSlice, h0, ↓reduceIte]
    have hv0 : ValidSubtree true (rootBTreeFpBits P) (rootBTreeValLaneBits P) (rootBTreeTMin P)
        sl0.alloc sl0.nodes 0 (2 ^ rootBTreeFpBits P - 1) (fun _ => none) (.leaf 0 0) := by
      dsimp only [ValidSubtree, sl0, ensureRootSlice]
      simp only [h0, ↓reduceIte, Function.update_self]
      exact ⟨Nat.one_pos, trivial, by omega, Nat.two_pow_pos _, Nat.two_pow_pos _,
        fun _ hj => absurd hj (Nat.not_lt_zero _),
        fun _ _ _ hj => absurd hj (Nat.not_lt_zero _),
        fun _ _ _ => Or.inr ⟨fun _ hj => absurd hj (Nat.not_lt_zero _), trivial⟩⟩
    have hns_min : 1 + hMaxBTree + 2 < rootBTreeNSlice P := by
      rw [hMaxBTree_eq]
      omega
    have hins_eq : sl' = btreeInsert (rootBTreeFpBits P) (rootBTreeValLaneBits P)
        (rootBTreeTMin P) sl0 q val := by
      have hens : ensureRootSlice sl0 = sl0 := by
        unfold ensureRootSlice
        simp only [hsl0_alloc, Nat.one_ne_zero, ↓reduceIte]
      dsimp only [sl']
      unfold btreeInsert
      rw [hens]
    obtain ⟨ha'_pos, ha'_le, T', hrt', _, hpot', hT'⟩ :=
      btreeInsert_subtree_spec (q := q) (val := val) (by omega) hkey_lt (by omega)
        ((hsl0_alloc ▸ hns_min).trans hns_lt) hsl0_root hv0
        (by
          simp only [BTreeTree.height, hMaxBTree_eq]
          decide)
        hq hval
    rw [← hins_eq] at ha'_pos ha'_le hrt' hpot' hT'
    have hpot0 : (BTreeTree.leaf 0 0).potential (rootBTreeTMin P) = 0 := by
      simp only [BTreeTree.potential, Nat.zero_sub]
    rw [hsl0_alloc, Nat.sub_self, mul_zero, hpot0] at hpot'
    exact ⟨by omega, Or.inr ⟨ha'_pos, T', hrt', by omega, hT'⟩⟩
  · change sl.alloc + hMaxBTree + 4 < rootBTreeNSlice P at halloc_lt
    change (rootBTreeTMin P - 2) * (sl.alloc - 1) + 2 * T.potential (rootBTreeTMin P) ≤
      2 * insCount at hpot
    change T.height < hMaxBTree at hht_lt
    have halloc_val : sl.alloc + hMaxBTree + 2 < 2 ^ rootBTreeValLaneBits P :=
      (by omega : sl.alloc + hMaxBTree + 2 < rootBTreeNSlice P).trans hns_lt
    obtain ⟨ha'_pos, ha'_le, T', hrt', _, hpot', hT'⟩ := btreeInsert_subtree_spec (by omega)
      hkey_lt ha_pos halloc_val hrt hT hht_lt hq hval
    change 1 ≤ sl'.alloc at ha'_pos
    change sl'.alloc ≤ sl.alloc + hMaxBTree + 2 at ha'_le
    change T'.rootIdx = sl'.root at hrt'
    change (rootBTreeTMin P - 2) * (sl'.alloc - 1) + 2 * T'.potential (rootBTreeTMin P) ≤
      (rootBTreeTMin P - 2) * (sl.alloc - 1) + 2 * T.potential (rootBTreeTMin P) + 2 at hpot'
    exact ⟨by omega, Or.inr ⟨ha'_pos, T', hrt', by omega, hT'⟩⟩

/-- Bundle the `btreeInsertGenProg` headroom, height-capacity, `BTreeSliceRep`, and post-insert
`ValidRootSlice` facts for slice `u₁` of a canonical `RootForestEnv` when
`insCount ≤ 2 * fe.tableCap1` and `k`, `v` fit in the key and value lanes. -/
theorem rootSlice_insert_ready {U V n R p_min q_min p_max q_max u₁ insCount k v : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv}
    {sl : BTreeSlice} {mapFn : ℕ → Option ℕ}
    (hfe : fe = canonicalRootForestEnv h fe.w fe.streamBase fe.forestBitOff)
    (hins : insCount ≤ 2 * fe.tableCap1)
    (hsl : ValidRootSlice (canonicalSchedule h) insCount sl mapFn)
    (hk : k < 2 ^ fe.fpBits) (hv_lt : v < 2 ^ (rootSliceEnv fe u₁).valLaneBits) :
    max sl.alloc 1 + hMaxBTree + 2 ≤ fe.nSlice ∧
    fe.nSlice < 2 * (rootSliceEnv fe u₁).tMin ^ (hMaxBTree - 1) ∧
    BTreeSliceRep (rootSliceEnv fe u₁) fe.nSlice sl mapFn ∧
    ValidRootSlice (canonicalSchedule h) (insCount + 1)
      (btreeInsert (rootSliceEnv fe u₁).fpBits (rootSliceEnv fe u₁).valLaneBits
        (rootSliceEnv fe u₁).tMin sl k v)
      (Function.update mapFn k (some v)) := by
  have hfp : fe.fpBits = rootBTreeFpBits (canonicalSchedule h) := congrArg RootForestEnv.fpBits hfe
  have hvl : fe.valLaneBits = rootBTreeValLaneBits (canonicalSchedule h) :=
    congrArg RootForestEnv.valLaneBits hfe
  have htm : fe.tMin = rootBTreeTMin (canonicalSchedule h) := congrArg RootForestEnv.tMin hfe
  have hns : fe.nSlice = rootBTreeNSlice (canonicalSchedule h) := congrArg RootForestEnv.nSlice hfe
  have htc : fe.tableCap1 = (canonicalSchedule h).tableCap 1 := congrArg RootForestEnv.tableCap1 hfe
  have hins' : insCount ≤ 2 * (canonicalSchedule h).tableCap 1 := htc ▸ hins
  have hal := (hsl.alloc_and_height_lt h hins').1
  obtain ⟨-, -, -, -, -, -, -, -, hns_lt, hvl_pow, -, -, -⟩ :=
    canonical_rootBTree_bounds (w := U) h Nat.lt_two_pow_self.le
  have hvalid := (hsl.insert_spec h hins' (hfp ▸ hk)
    (hvl ▸ (show v < 2 ^ fe.valLaneBits from hv_lt))).2
  rw [← hfp, ← hvl, ← htm] at hvalid
  exact ⟨by omega, hfe ▸ hMaxBTree_eq ▸ hns_lt.trans hvl_pow,
    validRootSlice_toBTreeSliceRep u₁ hfe hins hsl, hvalid⟩

/-! ## Section 2: Lazy Root B+-Tree Compaction (`rootCompactIfFullGenProg`) -/

/-- Extending `rootMapPrefix` by slot `idx` whose key is absent from the first `idx` slots updates
the map at `readRootKey fe mem u₁ idx` to `some idx`. -/
theorem rootMapPrefix_succ_of_none {fe : RootForestEnv} {mem : ℕ → ℕ} {u₁ idx : ℕ}
    (hnone : rootMapPrefix fe mem u₁ idx (readRootKey fe mem u₁ idx) = none) :
    rootMapPrefix fe mem u₁ (idx + 1) =
      Function.update (rootMapPrefix fe mem u₁ idx) (readRootKey fe mem u₁ idx) (some idx) := by
  funext k
  dsimp only [rootMapPrefix]
  rw [List.range_succ, List.find?_append, List.find?_cons, List.find?_nil]
  rcases eq_or_ne k (readRootKey fe mem u₁ idx) with rfl | hne
  · rw [Function.update_self, show (List.range idx).find? _ = none from hnone,
      Option.none_or, beq_self_eq_true]
  · simp only [Function.update_of_ne hne, beq_false_of_ne hne.symm, Option.or_none, rootMapPrefix]

private def rootCompactStepGenProg : (RootForestEnv × ℕ) × ℕ → Memory.Prog Unit
  | ((fe, u₁), idx) => do
    let se ← mkRootSliceEnvGenProg (fe, u₁)
    let k ← readBitsAtGenProg ⟨fe.streamBase, rootKeySlotOff fe u₁ idx, fe.fpBits, fe.w⟩
    btreeInsertGenProg (se, (k, idx))

private def RootCompactStepPre (w : ℕ) : (RootForestEnv × ℕ) × ℕ → Memory.State → Prop
  | ((fe, u₁), idx), s =>
    ∃ totalBits V,
      RootForestEnvValid w totalBits V fe s ∧ u₁ < fe.numRoots ∧ idx < fe.tableCap1 ∧
      BTreeInsertPre w (rootSliceEnv fe u₁, (readRootKey fe s.mem u₁ idx, idx)) s

private theorem realizes_rootCompactStepGen :
    Realizes .exact rootCompactStepGenProg encode encode RootCompactStepPre (fun _ _ => 0) := by
  realize [realizes_mkRootSliceEnvGen, realizes_readBitsAtGen, realizes_btreeInsertGen]
  all_goals
    rcases d with ⟨⟨fe, u₁⟩, idx⟩
    obtain ⟨totalBits, V, hv, hu, hidx, hbi_pre⟩ := h
    have har := rootForestEnvValid_arith hv
    have hsub := rootForest_subterms_lt_pow hv
    have htc2_w : 2 * fe.tableCap1 + 2 < 2 ^ fe.w :=
      hv.two_tableCap1_add_two_lt_pow.trans_le har.2.2.2.2.2.1
    obtain ⟨⟨_, hk_lt⟩, _, hba_k, _⟩ := rootKeyQuotSlot_bounds hv hu hidx
    have hfit_k : Fits w (rootKeySlotOff fe u₁ idx) :=
      (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hk_lt).trans_le hv.totalBits_le_pow
    have _ : fe.fpBits + 8 ≤ w := hv.nodeMetaBits_le
    have hmul_idx : u₁ * fe.tableCap1 + idx < fe.numRoots * fe.tableCap1 := by stride_omega
    rcases hv.w_eq with rfl
    dsimp only [MkRootSliceEnvPre, readRootKey, Fits] at *
    try rw [clientState_mkRootSliceEnvGenProg] at *
    try rw [clientResult_mkRootSliceEnvGenProg] at *
    try rw [clientState_readBitsAtGenProg] at *
    try rw [clientResult_readBitsAtGenProg] at *
    first
    | exact ⟨totalBits, V, hv, hu⟩
    | exact hba_k
    | exact hfit_k
    | exact hbi_pre
    | wram_omega [hmul_idx]

private theorem rootCompactStep_map_eq {fe : RootForestEnv} {w u₁ count idx : ℕ} {mem mem' : ℕ → ℕ}
    (hew : w = fe.w) (hu : u₁ < fe.numRoots) (hc_tc : count ≤ fe.tableCap1) (hidx : idx < count)
    (hinj : ∀ i < count, ∀ j < count,
      readRootKey fe mem u₁ i = readRootKey fe mem u₁ j → i = j)
    (hdisj : ∀ off width,
      (off + width ≤ rootSliceOff fe u₁ ∨ rootSliceOff fe u₁ + oneSliceBits fe ≤ off) →
      readBitsAt fe.streamBase off width w mem' = readBitsAt fe.streamBase off width w mem) :
    rootMapPrefix fe mem' u₁ (idx + 1) =
      Function.update (rootMapPrefix fe mem u₁ idx) (readRootKey fe mem u₁ idx) (some idx) :=
  let ⟨_, _, hkq, _⟩ := slice_write_frame (V := 0) hew hu hdisj
  (rootMapPrefix_congr fun i hi => (hkq u₁ hu i ((hi.trans_le hidx).trans_le hc_tc)).1).trans
    (rootMapPrefix_succ_of_none (List.find?_eq_none.mpr fun j hj heq =>
      have hj' := List.mem_range.mp hj
      hj'.ne (hinj j (hj'.trans hidx) idx hidx (beq_iff_eq.mp heq))))

private theorem rootCompactStep_framedTriple {U V n R p_min q_min p_max q_max w totalBits
    u₁ count idx : ℕ} {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv}
    {s : Memory.State} (hv : RootForestEnvValid w totalBits V fe s)
    (hwf : Memory.WellFormed w s)
    (hfe : fe = canonicalRootForestEnv h fe.w fe.streamBase fe.forestBitOff)
    (hu : u₁ < fe.numRoots) (hc_tc : count ≤ fe.tableCap1) (hidx : idx < count)
    (hinj : ∀ i < count, ∀ j < count,
      readRootKey fe s.mem u₁ i = readRootKey fe s.mem u₁ j → i = j)
    (hsl : ValidRootSlice (canonicalSchedule h) idx
      (extractBTreeSlice (rootSliceEnv fe u₁) fe.nSlice s.mem) (rootMapPrefix fe s.mem u₁ idx)) :
    let prog := rootCompactStepGenProg ((fe, u₁), idx)
    RootCompactStepPre w ((fe, u₁), idx) s ∧
    Memory.FramedTriple w s prog 2362
      (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)) fun () t =>
      Memory.WellFormed w t ∧ t.frontier = s.frontier ∧
      ValidRootSlice (canonicalSchedule h) (idx + 1)
        (extractBTreeSlice (rootSliceEnv fe u₁) fe.nSlice t.mem)
        (rootMapPrefix fe t.mem u₁ (idx + 1)) ∧
      (∀ off width,
        (off + width ≤ rootSliceOff fe u₁ ∨ rootSliceOff fe u₁ + oneSliceBits fe ≤ off) →
        readBitsAt fe.streamBase off width w t.mem =
          readBitsAt fe.streamBase off width w s.mem) := by
  have hidx_tc : idx < fe.tableCap1 := hidx.trans_le hc_tc
  have hk_lt : readRootKey fe s.mem u₁ idx < 2 ^ (rootSliceEnv fe u₁).fpBits :=
    readBitsAt_lt _ _ _ _ _
  have hidx_vl : idx < 2 ^ (rootSliceEnv fe u₁).valLaneBits :=
    hidx_tc.trans (Nat.lt_of_succ_lt hv.tableCap1_add_one_lt_pow)
  obtain ⟨hal, hns_cap, hbrep, hvalid⟩ := rootSlice_insert_ready (u₁ := u₁) hfe
    (hidx_tc.le.trans (Nat.le_mul_of_pos_left _ Nat.two_pos)) hsl hk_lt hidx_vl
  obtain ⟨⟨_, hk_off⟩, _⟩ := rootKeyQuotSlot_bounds hv hu hidx_tc
  have hbi := btreeInsertGenProg_framedTriple (hv.slice hu) hwf hbrep hal hns_cap hk_lt hidx_vl
  have hrk := readBitsAtGenProg_framedTriple (w := w) (totalBits := totalBits)
    (a := ⟨fe.streamBase, rootKeySlotOff fe u₁ idx, fe.fpBits, fe.w⟩) (s := s) hv.w_eq.symm
    (Nat.lt_of_lt_of_le (by decide : 0 < 96) hv.w_ge)
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hk_off)
    hv.frontier_le
  obtain ⟨_, t, _, _, hbi_ft, _, hwf_t, hfr_t, hsl_t, _, hdisj_t, _⟩ := hbi.exists_eq
  rw [btreeSliceBits_rootSliceEnv] at hdisj_t
  dsimp only [rootSliceEnv] at hdisj_t
  refine ⟨⟨totalBits, V, hv, hu, hidx.trans_le hc_tc,
    ⟨totalBits, fe.nSlice, rootMapPrefix fe s.mem u₁ idx, hv.slice hu, hbrep, hal, hk_lt, hidx_vl⟩⟩,
    ?_⟩
  dsimp only [rootCompactStepGenProg]
  rw [mkRootSliceEnvGenProg_eq, pure_bind]
  refine hrk.seq (c₂ := 2360) (Set.empty_subset _) ?_
  rw [clientState_readBitsAtGenProg, clientResult_readBitsAtGenProg]
  dsimp only
  refine (hbi_ft.frame_mono fun _ ha => by
      dsimp only [BTreeSliceEnv.writeRegion, rootSliceEnv] at ha
      rw [← hv.w_eq] at ha
      exact ha).mono le_rfl fun _ t' ⟨_, ht'⟩ => ?_
  subst ht'
  refine ⟨hwf_t, hfr_t, ?_, hdisj_t⟩
  rwa [rootCompactStep_map_eq hv.w_eq hu hc_tc hidx hinj hdisj_t, hsl_t]

private theorem rootCompactLoop_framedTriple {U V n R p_min q_min p_max q_max w totalBits
    u₁ count : ℕ} {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv}
    {s : Memory.State} (hv : RootForestEnvValid w totalBits V fe s)
    (hwf : Memory.WellFormed w s)
    (hfe : fe = canonicalRootForestEnv h fe.w fe.streamBase fe.forestBitOff)
    (hu : u₁ < fe.numRoots) (hc_tc : count ≤ fe.tableCap1)
    (hinj : ∀ i < count, ∀ j < count,
      readRootKey fe s.mem u₁ i = readRootKey fe s.mem u₁ j → i = j)
    (hsl : ValidRootSlice (canonicalSchedule h) 0
      (extractBTreeSlice (rootSliceEnv fe u₁) fe.nSlice s.mem) (rootMapPrefix fe s.mem u₁ 0)) :
    forRangeSafe rootCompactStepGenProg RootCompactStepPre w (fe, u₁) count s ∧
    Memory.FramedTriple w s (forRangeProg rootCompactStepGenProg (fe, u₁) count) (2362 * count)
      (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)) fun () t =>
      Memory.WellFormed w t ∧ t.frontier = s.frontier ∧
      ValidRootSlice (canonicalSchedule h) count
        (extractBTreeSlice (rootSliceEnv fe u₁) fe.nSlice t.mem)
        (rootMapPrefix fe t.mem u₁ count) ∧
      (∀ off width,
        (off + width ≤ rootSliceOff fe u₁ ∨ rootSliceOff fe u₁ + oneSliceBits fe ≤ off) →
        readBitsAt fe.streamBase off width w t.mem =
          readBitsAt fe.streamBase off width w s.mem) :=
  forRangeProg_framed
    (fun k t => Memory.WellFormed w t ∧ t.frontier = s.frontier ∧
      ValidRootSlice (canonicalSchedule h) k
        (extractBTreeSlice (rootSliceEnv fe u₁) fe.nSlice t.mem) (rootMapPrefix fe t.mem u₁ k) ∧
      (∀ off width,
        (off + width ≤ rootSliceOff fe u₁ ∨ rootSliceOff fe u₁ + oneSliceBits fe ≤ off) →
        readBitsAt fe.streamBase off width w t.mem = readBitsAt fe.streamBase off width w s.mem))
    ⟨hwf, rfl, hsl, fun _ _ _ => rfl⟩
    (fun k hk t ⟨hwf_t, hfr_t, hsl_t, hdisj_t⟩ _ => by
      have hkq := (slice_write_frame (V := 0) hv.w_eq hu hdisj_t).2.2.1 u₁ hu
      have hinj_t : ∀ i < count, ∀ j < count,
          readRootKey fe t.mem u₁ i = readRootKey fe t.mem u₁ j → i = j := fun i hi j hj heq =>
        hinj i hi j hj ((hkq i (hi.trans_le hc_tc)).1.symm.trans
          (heq.trans (hkq j (hj.trans_le hc_tc)).1))
      obtain ⟨hpre_k, hft_k⟩ := rootCompactStep_framedTriple (hv.of_frontier hfr_t.ge) hwf_t hfe hu
        hc_tc hk hinj_t hsl_t
      exact ⟨hpre_k, hft_k.mono le_rfl fun () t' ⟨hwf', hfr', hsl', hdisj'⟩ =>
        ⟨hwf', hfr'.trans hfr_t, hsl', fun off width hdis =>
          (hdisj' off width hdis).trans (hdisj_t off width hdis)⟩⟩)
    fun _ h _ => h

/-- Parameter-free (`¬ReadsWidth`) lazy root slice-compaction program: resets root `u₁`'s B+-tree
slice when `insCnt ≥ 2 * tableCap1`, re-inserts all `count` active keys, and resets `insCount` to
`count`. -/
def rootCompactIfFullGenProg : RootForestEnv × ℕ → Memory.Prog ℕ
  | (fe, u₁) => do
    let insCnt ← readRootHdrGenProg (fe, 2 * u₁ + 1)
    if insCnt < 2 * fe.tableCap1 then
      pure insCnt
    else do
      let se ← mkRootSliceEnvGenProg (fe, u₁)
      btreeResetGenProg se
      let count ← readRootHdrGenProg (fe, 2 * u₁)
      forRangeProg rootCompactStepGenProg (fe, u₁) count
      writeRootHdrGenProg (fe, (2 * u₁ + 1, count))
      pure count

/-- Admissibility domain for `rootCompactIfFullGenProg`. -/
@[expose] def RootCompactIfFullPre (w : ℕ) : RootForestEnv × ℕ → Memory.State → Prop
  | (fe, u₁), s =>
    ∃ U V n R p_min q_min p_max q_max totalBits vals,
      ∃ (h : ValidRegime U V n R p_min q_min p_max q_max),
        RootForestEnvValid w totalBits V fe s ∧
        RootForestCoreRep h fe vals s.mem ∧ u₁ < fe.numRoots

private structure RootCompactElsePost {U V n R p_min q_min p_max q_max : ℕ} (w totalBits u₁ : ℕ)
    (h : ValidRegime U V n R p_min q_min p_max q_max) (fe : RootForestEnv)
    (vals : ℕ → ℕ → ℕ) (s s2 s3 s4 : Memory.State) : Prop where
  hrst_ft : Memory.FramedTriple w s (btreeResetGenProg (rootSliceEnv fe u₁)) 8
    (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)) (fun _ t => t = s2)
  hrst_st : (Memory.spec 0).clientState s (btreeResetGenProg (rootSliceEnv fe u₁)) = s2
  hsafe_lp : forRangeSafe rootCompactStepGenProg RootCompactStepPre w (fe, u₁)
    (readRootCount fe s.mem u₁) s2
  hlp_ft : Memory.FramedTriple w s2
    (forRangeProg rootCompactStepGenProg (fe, u₁) (readRootCount fe s.mem u₁))
    (2362 * readRootCount fe s.mem u₁)
    (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)) (fun _ t => t = s3)
  hlp_st : (Memory.spec 0).clientState s2
    (forRangeProg rootCompactStepGenProg (fe, u₁) (readRootCount fe s.mem u₁)) = s3
  hwh_ft : Memory.FramedTriple w s3
    (writeRootHdrGenProg (fe, (2 * u₁ + 1, readRootCount fe s.mem u₁)))
    4 (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)) (fun _ t => t = s4)
  hwh_st : (Memory.spec 0).clientState s3
    (writeRootHdrGenProg (fe, (2 * u₁ + 1, readRootCount fe s.mem u₁))) = s4
  hv2 : RootForestEnvValid w totalBits V fe s2
  hv3 : RootForestEnvValid w totalBits V fe s3
  hrc2 : readBitsAt fe.streamBase (fe.forestBitOff + (2 * u₁) * fe.ptrBits) fe.ptrBits fe.w
    s2.mem = readRootCount fe s.mem u₁
  hc_tc : readRootCount fe s.mem u₁ ≤ fe.tableCap1
  hc_p : readRootCount fe s.mem u₁ < 2 ^ fe.ptrBits
  hwf4 : Memory.WellFormed w s4
  hfr4 : s4.frontier = s.frontier
  hcore4 : RootForestCoreRep h fe vals s4.mem
  hrc4_u : readRootCount fe s4.mem u₁ = readRootCount fe s.mem u₁
  hins4_u : readRootInsCount fe s4.mem u₁ = readRootCount fe s.mem u₁
  hins4_oth : ∀ u < fe.numRoots, u ≠ u₁ → readRootInsCount fe s4.mem u = readRootInsCount fe s.mem u
  hmap4 : ∀ u < fe.numRoots, rootMapOf fe s4.mem u = rootMapOf fe s.mem u
  hkq4 : ∀ u < fe.numRoots, ∀ i < fe.tableCap1,
    readRootKey fe s4.mem u i = readRootKey fe s.mem u i ∧
    readRootQuot fe s4.mem u i = readRootQuot fe s.mem u i
  hpot4 : rootPoolPot (rootPoolEnv fe) (rootCountsOf fe s4.mem) s4.mem =
    rootPoolPot (rootPoolEnv fe) (rootCountsOf fe s.mem) s.mem
  hdisj4_ext : ∀ off width,
    (off + width ≤ fe.forestBitOff ∨ fe.forestBitOff + rootForestBits fe ≤ off) →
    readBitsAt fe.streamBase off width w s4.mem = readBitsAt fe.streamBase off width w s.mem

private theorem rootCompactElse_build {U V n R p_min q_min p_max q_max w totalBits u₁ : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv}
    {vals : ℕ → ℕ → ℕ} {s s3 s4 : Memory.State}
    (hv : RootForestEnvValid w totalBits V fe s) (hcore : RootForestCoreRep h fe vals s.mem)
    (hu : u₁ < fe.numRoots) (hc_tc : readRootCount fe s.mem u₁ ≤ fe.tableCap1)
    (hsl3 : ValidRootSlice (canonicalSchedule h) (readRootCount fe s.mem u₁)
      (extractBTreeSlice (rootSliceEnv fe u₁) fe.nSlice s3.mem)
      (rootMapPrefix fe s3.mem u₁ (readRootCount fe s.mem u₁)))
    (hins4_u : readBitsAt fe.streamBase (fe.forestBitOff + (2 * u₁ + 1) * fe.ptrBits)
      fe.ptrBits w s4.mem = readRootCount fe s.mem u₁)
    (hoth4 : ∀ j < 2 * fe.numRoots, j ≠ 2 * u₁ + 1 →
      readBitsAt fe.streamBase (fe.forestBitOff + j * fe.ptrBits) fe.ptrBits w s4.mem =
        readBitsAt fe.streamBase (fe.forestBitOff + j * fe.ptrBits) fe.ptrBits w s3.mem)
    (hdisj3 : ∀ off width, (off + width ≤ rootSliceOff fe u₁ ∨
        rootSliceOff fe u₁ + oneSliceBits fe ≤ off) →
      readBitsAt fe.streamBase off width w s3.mem = readBitsAt fe.streamBase off width w s.mem)
    (hdisj4 : ∀ off width, (off + width ≤ fe.forestBitOff ∨ rootSlicesOff fe ≤ off) →
      readBitsAt fe.streamBase off width w s4.mem = readBitsAt fe.streamBase off width w s3.mem) :
    RootForestCoreRep h fe vals s4.mem ∧ readRootCount fe s4.mem u₁ = readRootCount fe s.mem u₁ ∧
    readRootInsCount fe s4.mem u₁ = readRootCount fe s.mem u₁ ∧
    (∀ u < fe.numRoots, u ≠ u₁ → readRootInsCount fe s4.mem u = readRootInsCount fe s.mem u) ∧
    (∀ u < fe.numRoots, rootMapOf fe s4.mem u = rootMapOf fe s.mem u) ∧
    (∀ u < fe.numRoots, ∀ i < fe.tableCap1,
      readRootKey fe s4.mem u i = readRootKey fe s.mem u i ∧
      readRootQuot fe s4.mem u i = readRootQuot fe s.mem u i) ∧
    rootPoolPot (rootPoolEnv fe) (rootCountsOf fe s4.mem) s4.mem =
      rootPoolPot (rootPoolEnv fe) (rootCountsOf fe s.mem) s.mem ∧
    (∀ off width, (off + width ≤ fe.forestBitOff ∨ fe.forestBitOff + rootForestBits fe ≤ off) →
      readBitsAt fe.streamBase off width w s4.mem =
        readBitsAt fe.streamBase off width w s.mem) := by
  obtain ⟨hsf_cnt, hsf_hdr, hsf_kq, hsf_map, hsf_sl, hsf_pool, hsf_pot⟩ :=
    slice_write_frame (V := V) hv.w_eq hu hdisj3
  obtain ⟨hhf_sl, hhf_kq, hhf_pool, hhf_pot⟩ :=
    hdr_write_frame (V := V) hv.w_eq fun off width hlo => hdisj4 off width (Or.inr hlo)
  have hrc : ∀ u < fe.numRoots, readRootCount fe s4.mem u = readRootCount fe s.mem u := fun u hu' =>
    (hv.w_eq ▸ hoth4 (2 * u) (by omega) (by omega)).trans (hsf_hdr u hu').1
  have hcnt : rootCountsOf fe s4.mem = rootCountsOf fe s.mem := funext fun u =>
    if hu' : u < fe.numRoots then by simp only [rootCountsOf, ite_eq_left hu', hrc u hu']
    else by simp only [rootCountsOf, ite_eq_right hu']
  have hins_u' : readRootInsCount fe s4.mem u₁ = readRootCount fe s.mem u₁ :=
    (hv.w_eq ▸ rfl : readRootInsCount fe s4.mem u₁ = _).trans hins4_u
  have hins_oth : ∀ u < fe.numRoots, u ≠ u₁ →
      readRootInsCount fe s4.mem u = readRootInsCount fe s.mem u := fun u hu' hne =>
    (hv.w_eq ▸ hoth4 (2 * u + 1) (by omega) (by omega)).trans (hsf_hdr u hu').2
  have hkq : ∀ u < fe.numRoots, ∀ i < fe.tableCap1,
      readRootKey fe s4.mem u i = readRootKey fe s.mem u i ∧
      readRootQuot fe s4.mem u i = readRootQuot fe s.mem u i := fun u hu' i hi' =>
    ⟨(hhf_kq u hu' i).1.trans (hsf_kq u hu' i hi').1,
      (hhf_kq u hu' i).2.trans (hsf_kq u hu' i hi').2⟩
  have hmap : ∀ u < fe.numRoots, rootMapOf fe s4.mem u = rootMapOf fe s.mem u := fun u hu' =>
    (congrArg (rootMapPrefix fe s4.mem u) (hrc u hu')).trans
      (rootMapPrefix_congr fun i hi =>
        (hkq u hu' i (hi.trans_le (rootCount_le_tc hcore hu'))).1)
  have hcnt43 : rootCountsOf fe s4.mem = rootCountsOf fe s3.mem := hcnt.trans hsf_cnt.symm
  have hcore4 : RootForestCoreRep h fe vals s4.mem := by
    refine ⟨hcore.fe_eq, hcnt43 ▸ hhf_pool _ _ (hsf_pool _ hcore.pool), fun u hu' => ?_,
      fun u hu' i hi => (hkq u hu' i ((hrc u hu' ▸ hi).trans_le (rootCount_le_tc hcore hu'))).2 ▸
        hcore.quot_lt u hu' i (hrc u hu' ▸ hi),
      fun u hu' i hi j hj =>
        (hkq u hu' i ((hrc u hu' ▸ hi).trans_le (rootCount_le_tc hcore hu'))).1 ▸
          (hkq u hu' j ((hrc u hu' ▸ hj).trans_le (rootCount_le_tc hcore hu'))).1 ▸
          hcore.key_inj u hu' i (hrc u hu' ▸ hi) j (hrc u hu' ▸ hj),
      fun u hu' => ?_⟩
    · exact if heq : u₁ = u then heq ▸ hins_u' ▸ hc_tc.trans (Nat.le_mul_of_pos_left _ Nat.two_pos)
      else hins_oth u hu' (Ne.symm heq) ▸ hcore.insCount_le u hu'
    · rcases eq_or_ne u₁ u with rfl | hne
      · have hmp3 : rootMapPrefix fe s3.mem u₁ (readRootCount fe s.mem u₁) =
            rootMapOf fe s.mem u₁ := by
          rw [← (hsf_hdr u₁ hu).1, ← rootMapOf, hsf_map u₁ hu]
        exact (hins_u' ▸ hhf_sl u₁ hu ▸ hmap u₁ hu ▸ hmp3 ▸ hsl3)
      · exact (hins_oth u hu' hne.symm ▸ hhf_sl u hu' ▸ hsf_sl u hu' hne.symm ▸
          hmap u hu' ▸ hcore.slice_valid u hu')
  have hds : ∀ {off width},
      (off + width ≤ fe.forestBitOff ∨ fe.forestBitOff + rootForestBits fe ≤ off) →
      off + width ≤ rootSliceOff fe u₁ ∨ rootSliceOff fe u₁ + oneSliceBits fe ≤ off := fun h =>
    h.elim (fun h1 => Or.inl (by wram_omega [h1]))
      (fun h2 => Or.inr (by wram_omega [h2, (by stride_omega :
        u₁ * oneSliceBits fe + oneSliceBits fe ≤ fe.numRoots * oneSliceBits fe)]))
  refine ⟨hcore4, hrc u₁ hu, hins_u', hins_oth, hmap, hkq,
    (congrArg (fun c => rootPoolPot (rootPoolEnv fe) c s4.mem) hcnt43).trans
      ((hhf_pot _).trans hsf_pot),
    fun off width hd =>
      (hdisj4 off width (hd.elim Or.inl (fun h => Or.inr (by wram_omega [h])))).trans
        (hdisj3 off width (hds hd))⟩

private theorem rootCompactElse_setup {U V n R p_min q_min p_max q_max w totalBits u₁ : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv}
    {vals : ℕ → ℕ → ℕ} {s : Memory.State}
    (hv : RootForestEnvValid w totalBits V fe s) (hwf : Memory.WellFormed w s)
    (hcore : RootForestCoreRep h fe vals s.mem) (hu : u₁ < fe.numRoots) :
    ∃ s2 s3 s4 : Memory.State, RootCompactElsePost w totalBits u₁ h fe vals s s2 s3 s4 := by
  have hc_tc : readRootCount fe s.mem u₁ ≤ fe.tableCap1 := rootCount_le_tc hcore hu
  have hc_p : readRootCount fe s.mem u₁ < 2 ^ fe.ptrBits := by
    have := hv.two_tableCap1_add_two_lt_pow
    omega
  obtain ⟨_, s2, _, hst2, hrst_ft, _, hwf2, hfr2, ha2, _, _, hdisj2, _⟩ :=
    (btreeResetGenProg_framedTriple (hv.slice hu) hwf).exists_eq
  have hv2 := hv.of_frontier hfr2.ge
  have hsf2 := slice_write_frame (V := V) hv.w_eq hu hdisj2
  have hsl2 : ValidRootSlice (canonicalSchedule h) 0
      (extractBTreeSlice (rootSliceEnv fe u₁) fe.nSlice s2.mem)
      (rootMapPrefix fe s2.mem u₁ 0) := by
    have hmp0 : rootMapPrefix fe s2.mem u₁ 0 = fun _ => none := by
      funext k
      simp only [rootMapPrefix, List.range_zero, List.find?_nil]
    rw [hmp0]
    exact Or.inl ⟨ha2, rfl⟩
  have hinj2 : ∀ i < readRootCount fe s.mem u₁, ∀ j < readRootCount fe s.mem u₁,
      readRootKey fe s2.mem u₁ i = readRootKey fe s2.mem u₁ j → i = j := fun i hi j hj heq =>
    hcore.key_inj u₁ hu i hi j hj (by
      rw [← (hsf2.2.2.1 u₁ hu i (hi.trans_le hc_tc)).1,
        ← (hsf2.2.2.1 u₁ hu j (hj.trans_le hc_tc)).1]
      exact heq)
  obtain ⟨hsafe_lp, hlp⟩ := rootCompactLoop_framedTriple hv2 hwf2 hcore.fe_eq hu hc_tc hinj2 hsl2
  obtain ⟨_, s3, _, hst3, hlp_ft, _, hwf3, hfr3, hsl3, hdisj3⟩ := hlp.exists_eq
  have hv3 := hv2.of_frontier hfr3.ge
  obtain ⟨_, s4, _, hst4, hwh_ft, _, hwf4, hfr4, hins4_u, hoth4, hdisj4⟩ :=
    (writeRootHdr_framedTriple hv3 hwf3 (by omega : 2 * u₁ + 1 < 2 * fe.numRoots) hc_p).exists_eq
  have hrc2 : readBitsAt fe.streamBase (fe.forestBitOff + (2 * u₁) * fe.ptrBits) fe.ptrBits fe.w
      s2.mem = readRootCount fe s.mem u₁ := by
    change readRootCount fe s2.mem u₁ = readRootCount fe s.mem u₁
    exact (hsf2.2.1 u₁ hu).1
  have hb := rootCompactElse_build hv hcore hu hc_tc hsl3 hins4_u hoth4
    (fun off width hd => (hdisj3 off width hd).trans (hdisj2 off width hd)) hdisj4
  exact ⟨s2, s3, s4, (hrst_ft.frame_mono fun _ ha => by
      dsimp only [BTreeSliceEnv.writeRegion, rootSliceEnv] at ha
      rw [← hv.w_eq] at ha
      exact ha).mono le_rfl fun _ _ h => h.2, hst2, hsafe_lp,
    hlp_ft.mono le_rfl fun _ _ h => h.2, hst3, hwh_ft.mono le_rfl fun _ _ h => h.2, hst4, hv2,
    hv3, hrc2, hc_tc, hc_p, hwf4, hfr4.trans (hfr3.trans hfr2), hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1,
    hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2⟩

/-- Uniform parameter-free `Realizes .exact` certificate for `rootCompactIfFullGenProg`. -/
theorem realizes_rootCompactIfFullGen :
    Realizes .exact rootCompactIfFullGenProg encode encode RootCompactIfFullPre (fun _ _ => 0) := by
  have hlp : Realizes .exact (fun (env, n) => forRangeProg rootCompactStepGenProg env n)
      encode encode (fun w (env, n) s =>
        forRangeSafe rootCompactStepGenProg RootCompactStepPre w env n s) (fun _ _ => 0) :=
    realizes_forRangeProg realizes_rootCompactStepGen fun ⟨(fe, u₁), idx⟩ s => by
      dsimp only [rootCompactStepGenProg]
      rw [mkRootSliceEnvGenProg_eq, pure_bind, memoryCost_bind', memoryCost_readBitsAtGenProg,
        clientState_readBitsAtGenProg]
      omega
  realize [realizes_readRootHdrGen, realizes_mkRootSliceEnvGen, realizes_btreeResetGen,
    hlp, realizes_writeRootHdrGen]
  all_goals
    rcases d with ⟨fe, u₁⟩
    obtain ⟨U, V, n, R, p_min, q_min, p_max, q_max, totalBits, vals, hreg, hv, hcore, hu⟩ := h
    have har := rootForestEnvValid_arith hv
    have hsub := rootForest_subterms_lt_pow hv
    have htc2_w : 2 * fe.tableCap1 + 2 < 2 ^ fe.w :=
      hv.two_tableCap1_add_two_lt_pow.trans_le har.2.2.2.2.2.1
    obtain ⟨s2, s3, s4, res⟩ := rootCompactElse_setup hv hmem hcore hu
    have _ := res.hc_tc
    obtain ⟨_, s1, _, hr1_st, _, _, _, hs1_eq⟩ :=
      (readRootHdr_framedTriple hv (by omega : 2 * u₁ + 1 < 2 * fe.numRoots)).exists_eq
    obtain ⟨r2, s2', hr2_res, hr2_st, _, _, hr2_eq, hs2_eq⟩ :=
      (readRootHdr_framedTriple res.hv2 (by omega : 2 * u₁ < 2 * fe.numRoots)).exists_eq
    rcases hv.w_eq with rfl
    dsimp only [ReadRootHdrPre, MkRootSliceEnvPre, WriteRootHdrPre, Fits] at *
    first
    | exact ⟨totalBits, V, hv, by omega⟩
    | (rw [hr1_st, hs1_eq]
       first
       | exact ⟨totalBits, V, hv, hu⟩
       | (rw [clientState_mkRootSliceEnvGenProg, clientResult_mkRootSliceEnvGenProg]
          first
          | exact ⟨totalBits, fe.nSlice, hv.slice hu⟩
          | (rw [res.hrst_st]
             first
             | exact ⟨totalBits, V, res.hv2, by omega⟩
             | (rw [hr2_res, hr2_eq, res.hrc2, hr2_st, hs2_eq]
                first
                | exact res.hsafe_lp
                | (rw [res.hlp_st]
                   exact ⟨totalBits, V, res.hv3, by omega, res.hc_p⟩)))))
    | omega

/-- Changing `readRootInsCount` at a single root `u₁ < fe.numRoots` shifts the sum across all roots
by the difference between its new and old values. -/
theorem sum_insCount_update {fe : RootForestEnv} {mem mem' : ℕ → ℕ} {u₁ : ℕ}
    (hu : u₁ < fe.numRoots)
    (hoth : ∀ u < fe.numRoots, u ≠ u₁ → readRootInsCount fe mem' u = readRootInsCount fe mem u) :
    (∑ u ∈ range fe.numRoots, readRootInsCount fe mem' u) + readRootInsCount fe mem u₁ =
      (∑ u ∈ range fe.numRoots, readRootInsCount fe mem u) + readRootInsCount fe mem' u₁ := by
  refine (congrArg (· + readRootInsCount fe mem u₁) (Finset.sum_congr rfl fun u hu' => ?_)).trans
    (Finset.sum_apply_update_add_of_mem (mem_range.mpr hu) (fun _ c => c)
      (readRootInsCount fe mem) (readRootInsCount fe mem' u₁))
  rcases eq_or_ne u u₁ with rfl | hne
  · rw [Function.update_self]
  · rw [Function.update_of_ne hne, hoth u (mem_range.mp hu') hne]

/-- `Memory.FramedTriple` specification for `rootCompactIfFullGenProg`
(`cost ≤ 2362 * fe.tableCap1 + 16`, amortized
`memoryCost prog s + 2500 * ∑ insCount' ≤ 2500 * ∑ insCount + 4`), preserving `RootForestCoreRep`,
`rootMapOf`, `readRootCount`, keys/quotients, `rootPoolPot`, and disjoint bitstream bits while
ensuring `readRootInsCount fe t.mem u₁ < 2 * fe.tableCap1`. -/
theorem rootCompactIfFull_framedTriple {U V n R p_min q_min p_max q_max w totalBits u₁ : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv}
    {vals : ℕ → ℕ → ℕ} {s : Memory.State}
    (hv : RootForestEnvValid w totalBits V fe s) (hwf : Memory.WellFormed w s)
    (hcore : RootForestCoreRep h fe vals s.mem) (hu : u₁ < fe.numRoots) :
    let prog := rootCompactIfFullGenProg (fe, u₁)
    let count := readRootCount fe s.mem u₁
    Memory.FramedTriple w s prog (2362 * fe.tableCap1 + 16)
      (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)) fun insCnt1 t =>
      Memory.WellFormed w t ∧ t.frontier = s.frontier ∧
      readRootInsCount fe t.mem u₁ = insCnt1 ∧ insCnt1 < 2 * fe.tableCap1 ∧
      memoryCost prog s + 2500 * ∑ u ∈ range fe.numRoots, readRootInsCount fe t.mem u ≤
        2500 * ∑ u ∈ range fe.numRoots, readRootInsCount fe s.mem u + 4 ∧
      RootForestCoreRep h fe vals t.mem ∧ readRootCount fe t.mem u₁ = count ∧
      (∀ u < fe.numRoots, u ≠ u₁ → readRootInsCount fe t.mem u = readRootInsCount fe s.mem u) ∧
      (∀ u < fe.numRoots, rootMapOf fe t.mem u = rootMapOf fe s.mem u) ∧
      (∀ u < fe.numRoots, ∀ i < fe.tableCap1,
        readRootKey fe t.mem u i = readRootKey fe s.mem u i ∧
        readRootQuot fe t.mem u i = readRootQuot fe s.mem u i) ∧
      rootPoolPot (rootPoolEnv fe) (rootCountsOf fe t.mem) t.mem =
        rootPoolPot (rootPoolEnv fe) (rootCountsOf fe s.mem) s.mem ∧
      (∀ off width,
        (off + width ≤ fe.forestBitOff ∨ fe.forestBitOff + rootForestBits fe ≤ off) →
        readBitsAt fe.streamBase off width w t.mem =
          readBitsAt fe.streamBase off width w s.mem) := by
  intro prog count
  obtain ⟨r1, s1, hr1_res, hr1_st, hr1, _, hr1_eq, hs1_eq⟩ :=
    (readRootHdr_framedTriple hv (by omega : 2 * u₁ + 1 < 2 * fe.numRoots)).exists_eq
  have hr1_ins : r1 = readRootInsCount fe s.mem u₁ := hr1_eq.trans (hv.w_eq ▸ rfl)
  by_cases hfull : readRootInsCount fe s.mem u₁ < 2 * fe.tableCap1
  · have hft : Memory.FramedTriple w s prog 2
        (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)) fun insCnt1 t =>
        t = s ∧ insCnt1 = readRootInsCount fe s.mem u₁ := by
      dsimp only [prog, rootCompactIfFullGenProg]
      refine (hr1.seq (c₂ := 0) (Set.empty_subset _) ?_).mono le_rfl fun _ _ h => h
      rw [hr1_res, hr1_st, hr1_ins, hs1_eq, ite_eq_left hfull]
      framed_triple
    have hcost := (framedTriple_iff_realization.mp hft).2.1
    refine hft.mono (by omega) fun insCnt1 t ⟨ht, hi⟩ => ?_
    subst t hi
    exact ⟨hwf, rfl, rfl, hfull, by omega, hcore, rfl, fun _ _ _ => rfl, fun _ _ => rfl,
      fun _ _ _ _ => ⟨rfl, rfl⟩, rfl, fun _ _ _ => rfl⟩
  · obtain ⟨s2, s3, s4, res⟩ := rootCompactElse_setup hv hwf hcore hu
    obtain ⟨r2, s2', hr2_res, hr2_st, hr2, _, hr2_eq, hs2_eq⟩ :=
      (readRootHdr_framedTriple res.hv2 (by omega : 2 * u₁ < 2 * fe.numRoots)).exists_eq
    have hr2_cnt : r2 = readRootCount fe s.mem u₁ := (hv.w_eq ▸ hr2_eq).trans res.hrc2
    have hft : Memory.FramedTriple w s prog (2362 * count + 16)
        (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)) fun insCnt1 t =>
        insCnt1 = count ∧ t = s4 := by
      dsimp only [prog, rootCompactIfFullGenProg]
      refine (hr1.seq (c₂ := 2362 * count + 14) (Set.empty_subset _) ?_).mono (by omega)
        fun _ _ h => h
      rw [hr1_res, hr1_st, hr1_ins, hs1_eq, ite_eq_right hfull, mkRootSliceEnvGenProg_eq,
        pure_bind]
      refine (res.hrst_ft.seq (c₂ := 2362 * count + 6) Set.Subset.rfl ?_).mono (by omega)
        fun _ _ h => h
      rw [res.hrst_st]
      refine (hr2.seq (c₂ := 2362 * count + 4) (Set.empty_subset _) ?_).mono
        (by omega : 2 + (2362 * count + 4) ≤ 2362 * count + 6) fun _ _ h => h
      rw [hr2_res, hr2_st, hr2_cnt, hs2_eq]
      refine (res.hlp_ft.seq (c₂ := 4) Set.Subset.rfl ?_).mono (by omega) fun _ _ h => h
      rw [res.hlp_st]
      refine (res.hwh_ft.seq (c₂ := 0) Set.Subset.rfl ?_).mono (by omega) fun _ _ h => h
      rw [res.hwh_st]
      framed_triple
    have hcost := (framedTriple_iff_realization.mp hft).2.1
    have hsum := sum_insCount_update hu res.hins4_oth
    have hins_eq : readRootInsCount fe s.mem u₁ = 2 * fe.tableCap1 :=
      le_antisymm (hcore.insCount_le u₁ hu) (not_lt.mp hfull)
    have htc_pos : 1 ≤ fe.tableCap1 := hcore.fe_eq ▸ (canonical_root_caps_pos h).1
    have _ := res.hc_tc
    have _ := res.hins4_u
    refine hft.mono (by omega) fun insCnt1 t ⟨hi, ht⟩ => ?_
    subst t hi
    exact ⟨res.hwf4, res.hfr4, res.hins4_u, by omega, by omega, res.hcore4, res.hrc4_u,
      res.hins4_oth, res.hmap4, res.hkq4, res.hpot4, res.hdisj4_ext⟩

attribute [irreducible] rootCompactIfFullGenProg

/-! ## Section 3: Closed Non-Vacuity Witness -/

private example :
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
  set totalBits := rootForestBits (canonicalRootForestEnv witnessRegime3 0 0 0) + 1
  set w := max (2 * thresholdLogN 1 1) (Nat.clog 2 totalBits + 2)
  set fe := canonicalRootForestEnv witnessRegime3 w 0 0
  have h4 := ValidRegime.four_le_thresholdLogN 1 1
  have htot : totalBits ≤ 2 ^ w := (Nat.le_pow_clog Nat.one_lt_two totalBits).trans
    (Nat.pow_le_pow_right Nat.two_pos (le_trans (Nat.le_add_right _ 2) (le_max_right _ _)))
  have hfitU : thresholdN 1 1 ^ 2 ≤ 2 ^ w := by
    rw [thresholdN_eq 1 1, ← Nat.pow_mul, mul_comm]
    exact Nat.pow_le_pow_right Nat.two_pos (le_max_left _ _)
  let s : Memory.State := { mem := fun _ => 0, frontier := packedWords totalBits 1 w }
  have hv := canonicalRootForestEnv_valid witnessRegime3 (totalBits := totalBits)
    (streamBase := 0) (forestBitOff := 0) (s := s) hfitU
    ((by decide : 3 ≤ 4).trans (Nat.pow_le_pow_right Nat.two_pos (by omega : 2 ≤ w)))
    ((Nat.zero_add _).trans_lt (Nat.lt_succ_self _)) htot
    (Nat.zero_add (packedWords totalBits 1 w)).le
  have hwf : Memory.WellFormed w s := by
    have hwm : totalBits ≤ w * totalBits :=
      Nat.le_mul_of_pos_left _ (Nat.lt_of_lt_of_le (by decide : 0 < 96) hv.w_ge)
    have hdiv : (totalBits * 1 + w - 1) / w ≤ totalBits := Nat.lt_succ_iff.mp
      (Nat.div_lt_of_lt_mul (by
        rw [Nat.mul_succ w totalBits, Nat.mul_one]
        omega))
    have h1 := Nat.le_pow_clog Nat.one_lt_two totalBits
    have h2 : 2 ^ Nat.clog 2 totalBits * 4 ≤ 2 ^ w :=
      Nat.pow_add 2 _ 2 ▸ Nat.pow_le_pow_right Nat.two_pos (le_max_right _ _)
    have : 1 ≤ 2 ^ Nat.clog 2 totalBits := Nat.two_pow_pos _
    refine ⟨?_, fun _ => Nat.two_pow_pos _⟩
    dsimp only [s, packedWords, Fits]
    omega
  refine ⟨_, _, _, _, _, _, _, _, w, totalBits, witnessRegime3, s, by decide,
    hv.numRoots_pos, (canonical_root_caps_pos witnessRegime3).1,
    (rootInitAllGenProg_framedTriple hv hwf rfl).mono le_rfl
      fun _ t₁ ⟨hwf1, hfr1, hpot1, ⟨vals, hcore1, hq1⟩, _⟩ => ?_⟩
  refine ⟨⟨vals, hcore1, hq1⟩, (rootCompactIfFull_framedTriple (hv.of_frontier hfr1.ge) hwf1
    hcore1 ((canonicalSchedule witnessRegime3).numNodes_pos 1)).mono le_rfl
    fun insCnt₁ t₂ ⟨hwf2, hfr2, _, hins_lt, hpot2, hcore2, _, _, hmap2, _, _, _⟩ => ?_⟩
  have hsum1 : (∑ u ∈ range (canonicalRootForestEnv witnessRegime3 w 0 0).numRoots,
      readRootInsCount (canonicalRootForestEnv witnessRegime3 w 0 0) t₁.mem u) = 0 := by
    dsimp only [rootForestPot] at hpot1
    exact (Nat.mul_eq_zero.mp (Nat.add_eq_zero_iff.mp hpot1).2).resolve_left (by decide)
  rw [hsum1, Nat.mul_zero, Nat.zero_add] at hpot2
  refine ⟨hwf2, hfr2.trans hfr1, hins_lt, hpot2, ⟨vals, hcore2, fun u' k' => ?_⟩⟩
  have hm := hq1 u' k'
  rw [StorageTable.query_empty, Option.map_none] at hm
  rw [hmap2 u'.val (hcore1.fe_eq ▸ u'.isLt), Option.map_eq_none_iff.mp hm.symm,
    StorageTable.query_empty, Option.map_none, Option.map_none]

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage

end
