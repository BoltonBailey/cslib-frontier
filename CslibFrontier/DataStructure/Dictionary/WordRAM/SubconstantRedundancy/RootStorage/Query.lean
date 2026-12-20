/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Base
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.WramOmega

/-!
# Level-1 Root Storage Forest: Congruence Laws, Point Query, and Payload Overwrite

Extends `CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Base`
([LiLiangYuZhou2024];
[arXiv:2310.20536v1, Sections 5.2, 5.3, and 5.6](https://arxiv.org/html/2310.20536v1#S5)):

* Root-array lookup characterization, header-count congruence, and domain-cardinality equality
  (`rootMapPrefix_congr`, `rootMapPrefix_eq_some_iff`, `rootCountsOf_congr`,
  `RootStorageRep.count_eq_card_dom`).
* Named Word-RAM I/O structures (`RootQueryResult`, `RootOverwriteArgs`) and parameter-free
  (`¬ReadsWidth`) `O(1)` worst-case operations `rootQueryGenProg` (`cost ≤ 270`, read-only) and
  `rootOverwriteGenProg` (`cost ≤ 274`, potential-preserving in-place payload overwrite),
  certified with `Memory.FramedTriple` and `Realizes .exact`.

## Main definitions

* `RootStorage.RootQueryResult`, `RootStorage.encRootQueryResult`: `3`-word query result
  `(hitFlag, quot, val)`.
* `RootStorage.RootOverwriteArgs`, `RootStorage.encRootOverwriteArgs`: `4`-word overwrite
  arguments `(rootIdx, key, quot, val)`.
* `RootStorage.RootPointOpPre`, `RootStorage.RootOverwritePre`: admissibility domains for
  `rootQueryGenProg` and `rootOverwriteGenProg`.
* `RootStorage.rootQueryGenProg`, `RootStorage.rootOverwriteGenProg`: `O(1)` worst-case
  lookup and in-place payload overwrite programs.

## Main results

* `RootStorage.rootMapPrefix_congr`, `RootStorage.rootMapPrefix_eq_some_iff`,
  `RootStorage.rootCountsOf_congr`, `RootStorage.rootForestPot_eq_of_hdr_dir`,
  `RootStorage.RootStorageRep.count_eq_card_dom`: root-array lookup characterization,
  header-count/potential congruence, and active-count vs. `StorageTable` domain-cardinality
  equality.
* `RootStorage.rootQueryGenProg_framedTriple`, `RootStorage.realizes_rootQueryGen`: exact
  read-only lookup certificates (`cost ≤ 270`, `∅` frame).
* `RootStorage.rootOverwriteGenProg_framedTriple`, `RootStorage.realizes_rootOverwriteGen`:
  exact in-place payload overwrite certificates (`cost ≤ 274`, preserving `rootForestPot`,
  `RootStorageRep`, and disjoint bitstream reads).

## Implementation notes

* Exports `RootStorage.rootCount_le_tc`, `RootStorage.rootForestEnvValid_arith`,
  `RootStorage.rootForest_subterms_lt_pow`, `RootStorage.mkRootSliceEnvGenProg`, and
  `RootStorage.mkRootPoolEnvGenProg` (with `MkRootSliceEnvPre`, `MkRootPoolEnvPre`,
  `realizes_mkRootSliceEnvGen`, `realizes_mkRootPoolEnvGen`, and equation/`clientState`/
  `clientResult` lemmas) for reuse across sibling `RootStorage` modules.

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

/-! ## Section 1: Congruence and Domain-Cardinality Laws -/

/-- Bound `readRootCount fe mem u` by `fe.tableCap1` from `RootForestCoreRep`. -/
theorem rootCount_le_tc {U V n R p_min q_min p_max q_max : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv}
    {vals : ℕ → ℕ → ℕ} {mem : ℕ → ℕ} {u : ℕ}
    (hcore : RootForestCoreRep h fe vals mem) (hu : u < fe.numRoots) :
    readRootCount fe mem u ≤ fe.tableCap1 := by
  simpa only [rootCountsOf, ite_eq_left hu, rootPoolEnv] using (hcore.pool.root_bounds u hu).1

private theorem rootHdr_read_congr {fe : RootForestEnv} {mem mem' : ℕ → ℕ} {hidx : ℕ}
    (hhidx : hidx < 2 * fe.numRoots)
    (hhdr : ∀ off width, fe.forestBitOff ≤ off → off + width ≤ rootSlicesOff fe →
      readBitsAt fe.streamBase off width fe.w mem' =
        readBitsAt fe.streamBase off width fe.w mem) :
    readBitsAt fe.streamBase (fe.forestBitOff + hidx * fe.ptrBits) fe.ptrBits fe.w mem' =
      readBitsAt fe.streamBase (fe.forestBitOff + hidx * fe.ptrBits) fe.ptrBits fe.w mem := by
  have hm : hidx * fe.ptrBits + fe.ptrBits ≤ 2 * fe.numRoots * fe.ptrBits := by stride_omega
  exact hhdr _ fe.ptrBits (Nat.le_add_right _ _) (by wram_omega [hm])

private theorem rootInsCount_congr {fe : RootForestEnv} {mem mem' : ℕ → ℕ} {u₁ : ℕ}
    (hu : u₁ < fe.numRoots)
    (hhdr : ∀ off width, fe.forestBitOff ≤ off → off + width ≤ rootSlicesOff fe →
      readBitsAt fe.streamBase off width fe.w mem' =
        readBitsAt fe.streamBase off width fe.w mem) :
    readRootInsCount fe mem' u₁ = readRootInsCount fe mem u₁ :=
  rootHdr_read_congr (by omega) hhdr

private theorem rootArr_read_congr {fe : RootForestEnv} {mem mem' : ℕ → ℕ}
    {arrOff slotBits arrEnd u₁ idx : ℕ} (hu : u₁ < fe.numRoots) (hidx : idx < fe.tableCap1)
    (hle : arrOff + fe.numRoots * fe.tableCap1 * slotBits ≤ arrEnd)
    (hcongr : ∀ off width, arrOff ≤ off → off + width ≤ arrEnd →
      readBitsAt fe.streamBase off width fe.w mem' =
        readBitsAt fe.streamBase off width fe.w mem) :
    readBitsAt fe.streamBase (arrOff + (u₁ * fe.tableCap1 + idx) * slotBits) slotBits fe.w mem' =
      readBitsAt fe.streamBase
        (arrOff + (u₁ * fe.tableCap1 + idx) * slotBits) slotBits fe.w mem := by
  have hlin : u₁ * fe.tableCap1 + idx < fe.numRoots * fe.tableCap1 := by stride_omega
  have hm : (u₁ * fe.tableCap1 + idx) * slotBits + slotBits ≤
      fe.numRoots * fe.tableCap1 * slotBits := by stride_omega
  exact hcongr _ slotBits (Nat.le_add_right _ _) (by omega)

private theorem rootKey_read_congr {fe : RootForestEnv} {mem mem' : ℕ → ℕ} {u₁ idx : ℕ}
    (hu : u₁ < fe.numRoots) (hidx : idx < fe.tableCap1)
    (hkey : ∀ off width, rootKeyArrOff fe ≤ off → off + width ≤ rootQuotArrOff fe →
      readBitsAt fe.streamBase off width fe.w mem' =
        readBitsAt fe.streamBase off width fe.w mem) :
    readRootKey fe mem' u₁ idx = readRootKey fe mem u₁ idx :=
  rootArr_read_congr hu hidx (by wram_omega) hkey

private theorem rootQuot_read_congr {fe : RootForestEnv} {mem mem' : ℕ → ℕ} {u₁ idx : ℕ}
    (hu : u₁ < fe.numRoots) (hidx : idx < fe.tableCap1)
    (hquot : ∀ off width, rootQuotArrOff fe ≤ off → off + width ≤ rootPoolOff fe →
      readBitsAt fe.streamBase off width fe.w mem' =
        readBitsAt fe.streamBase off width fe.w mem) :
    readRootQuot fe mem' u₁ idx = readRootQuot fe mem u₁ idx :=
  rootArr_read_congr hu hidx (by wram_omega) hquot

private theorem lt_rootCountsOf {fe : RootForestEnv} {mem : ℕ → ℕ} {u idx : ℕ}
    (hu : u < fe.numRoots) (hidx : idx < readRootCount fe mem u) :
    idx < rootCountsOf fe mem u := by
  simpa only [rootCountsOf, ite_eq_left hu] using hidx

private theorem rootSlice_congr {fe : RootForestEnv} {mem mem' : ℕ → ℕ} {u₁ : ℕ}
    (hu : u₁ < fe.numRoots)
    (hsl : ∀ off width, rootSlicesOff fe ≤ off → off + width ≤ rootKeyArrOff fe →
      readBitsAt fe.streamBase off width fe.w mem' =
        readBitsAt fe.streamBase off width fe.w mem) :
    extractBTreeSlice (rootSliceEnv fe u₁) fe.nSlice mem' =
      extractBTreeSlice (rootSliceEnv fe u₁) fe.nSlice mem := by
  have hmul : u₁ * oneSliceBits fe + oneSliceBits fe ≤ fe.numRoots * oneSliceBits fe := by
    stride_omega
  refine extractBTreeSlice_congr fun off width hlo hhi => ?_
  rw [btreeSliceBits_rootSliceEnv] at hhi
  dsimp only [rootSliceEnv, rootSliceOff] at hlo hhi
  exact hsl off width (by wram_omega [hmul]) (by wram_omega [hmul])

private theorem rootPool_mem_congr {V : ℕ} {fe : RootForestEnv} {counts : ℕ → ℕ}
    {vals : ℕ → ℕ → ℕ} {mem mem' : ℕ → ℕ} (hK1 : 1 ≤ fe.slabSize)
    (hpool : RootPoolRep V (rootPoolEnv fe) counts vals mem)
    (heq : ∀ off width, rootPoolOff fe ≤ off → off + width ≤ fe.forestBitOff + rootForestBits fe →
      readBitsAt fe.streamBase off width fe.w mem' =
        readBitsAt fe.streamBase off width fe.w mem) :
    RootPoolRep V (rootPoolEnv fe) counts vals mem' := by
  have hdf_eq := poolDirFields_rootPoolEnv hK1
  refine hpool.congr (fun idx hidx => ?_) (fun p hp => ?_)
  · rw [hdf_eq] at hidx
    have hm : idx * fe.ptrBits + fe.ptrBits ≤ rootPoolDirFieldsOf fe * fe.ptrBits := by
      stride_omega
    dsimp only [readDirField, rootPoolEnv]
    exact heq _ _ (by wram_omega) (by wram_omega)
  · dsimp only [rootPoolEnv] at hp
    have hm : p * fe.valBits + fe.valBits ≤ fe.poolCap * fe.valBits := by stride_omega
    dsimp only [readPoolSlot, rootPoolEnv]
    exact heq _ _ (by wram_omega) (by wram_omega)

/-- `rootCountsOf` depends only on `readBitsAt` values inside
`[fe.forestBitOff, rootSlicesOff fe)`. -/
theorem rootCountsOf_congr {fe : RootForestEnv} {mem mem' : ℕ → ℕ}
    (hhdr : ∀ off width, fe.forestBitOff ≤ off → off + width ≤ rootSlicesOff fe →
      readBitsAt fe.streamBase off width fe.w mem' =
        readBitsAt fe.streamBase off width fe.w mem) :
    rootCountsOf fe mem' = rootCountsOf fe mem := by
  funext u
  dsimp only [rootCountsOf]
  split_ifs with hu
  · exact rootHdr_read_congr (by omega) hhdr
  · rfl

/-- `rootForestPot` depends only on `readBitsAt` values in `[fe.forestBitOff, rootSlicesOff fe)`
and `[rootPoolOff fe, rootPoolValOff fe)`. -/
theorem rootForestPot_eq_of_hdr_dir {fe : RootForestEnv} {mem mem' : ℕ → ℕ}
    (hhdr : ∀ off width, fe.forestBitOff ≤ off → off + width ≤ rootSlicesOff fe →
      readBitsAt fe.streamBase off width fe.w mem' =
        readBitsAt fe.streamBase off width fe.w mem)
    (hdir : ∀ off width, rootPoolOff fe ≤ off → off + width ≤ rootPoolValOff fe →
      readBitsAt fe.streamBase off width fe.w mem' =
        readBitsAt fe.streamBase off width fe.w mem) :
    rootForestPot fe mem' = rootForestPot fe mem := by
  have hpool : rootPoolPot (rootPoolEnv fe) (rootCountsOf fe mem') mem' =
      rootPoolPot (rootPoolEnv fe) (rootCountsOf fe mem) mem := by
    rw [rootCountsOf_congr hhdr]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu_lt : u < fe.numRoots := Finset.mem_range.mp hu
    have hfidx : dirSlabCntIdx u < rootPoolDirFieldsOf fe := by
      dsimp only [dirSlabCntIdx, dirSlabCntOff, rootPoolDirFieldsOf]
      omega
    have hm : dirSlabCntIdx u * fe.ptrBits + fe.ptrBits ≤
        rootPoolDirFieldsOf fe * fe.ptrBits := by stride_omega
    dsimp only [dirSlabCntIdx, dirSlabCntOff] at hm ⊢
    rw [show readDirField (rootPoolEnv fe) mem' (2 + u) =
        readDirField (rootPoolEnv fe) mem (2 + u) from by
      dsimp only [readDirField, rootPoolEnv]
      exact hdir _ _ (by wram_omega [hm]) (by wram_omega [hm])]
  have hins : (∑ u ∈ range fe.numRoots, readRootInsCount fe mem' u) =
      ∑ u ∈ range fe.numRoots, readRootInsCount fe mem u :=
    Finset.sum_congr rfl fun u hu => rootInsCount_congr (Finset.mem_range.mp hu) hhdr
  dsimp only [rootForestPot]
  rw [hpool, hins]

/-- `rootMapPrefix` depends only on `readRootKey` values at indices `< len`. -/
theorem rootMapPrefix_congr {fe : RootForestEnv} {mem mem' : ℕ → ℕ} {u₁ len : ℕ}
    (hkey : ∀ idx < len, readRootKey fe mem' u₁ idx = readRootKey fe mem u₁ idx) :
    rootMapPrefix fe mem' u₁ len = rootMapPrefix fe mem u₁ len := by
  funext k
  exact List.find?_congr rfl fun idx hmem => by rw [hkey idx (List.mem_range.mp hmem)]

private theorem rootMapOf_eq_of_congr {fe : RootForestEnv} {mem mem' : ℕ → ℕ} {u₁ : ℕ}
    (hcnt : readRootCount fe mem' u₁ = readRootCount fe mem u₁)
    (hc_tc : readRootCount fe mem u₁ ≤ fe.tableCap1) (hu : u₁ < fe.numRoots)
    (hkey : ∀ off width, rootKeyArrOff fe ≤ off → off + width ≤ rootQuotArrOff fe →
      readBitsAt fe.streamBase off width fe.w mem' =
        readBitsAt fe.streamBase off width fe.w mem) :
    rootMapOf fe mem' u₁ = rootMapOf fe mem u₁ := by
  dsimp only [rootMapOf]
  rw [hcnt]
  exact rootMapPrefix_congr fun idx hidx =>
    rootKey_read_congr hu (hidx.trans_le hc_tc) hkey

/-- Characterization of `rootMapPrefix fe mem u₁ len k = some idx` under distinctness of active
keys `< len`. -/
theorem rootMapPrefix_eq_some_iff {fe : RootForestEnv} {mem : ℕ → ℕ} {u₁ len k idx : ℕ}
    (hinj : ∀ i < len, ∀ j < len,
      readRootKey fe mem u₁ i = readRootKey fe mem u₁ j → i = j) :
    rootMapPrefix fe mem u₁ len k = some idx ↔ idx < len ∧ readRootKey fe mem u₁ idx = k := by
  dsimp only [rootMapPrefix]
  refine ⟨fun hfind => ⟨List.mem_range.mp (List.mem_of_find?_eq_some hfind),
    eq_of_beq (List.find?_some (p := fun i => readRootKey fe mem u₁ i == k) hfind)⟩, ?_⟩
  rintro ⟨hidx, hk⟩
  rcases hfind : (List.range len).find? (fun i => readRootKey fe mem u₁ i == k) with _ | j
  · exfalso
    have hfalse := List.find?_eq_none.mp hfind idx (List.mem_range.mpr hidx)
    simp only [hk, beq_self_eq_true] at hfalse
    exact hfalse trivial
  · have hj : j < len := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
    have hkj : readRootKey fe mem u₁ j = k :=
      eq_of_beq (List.find?_some (p := fun i => readRootKey fe mem u₁ i == k) hfind)
    rw [hinj j hj idx hidx (hkj.trans hk.symm)]

private theorem rootForestCoreRep_of_congr_quot {U V n R p_min q_min p_max q_max : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {fe : RootForestEnv} {vals vals' : ℕ → ℕ → ℕ} {mem mem' : ℕ → ℕ}
    (hcore : RootForestCoreRep h fe vals mem)
    (hpool' : RootPoolRep V (rootPoolEnv fe) (rootCountsOf fe mem') vals' mem')
    (hcnt_u : ∀ u₁ < fe.numRoots, readRootCount fe mem' u₁ = readRootCount fe mem u₁)
    (hhdr : ∀ off width, fe.forestBitOff ≤ off → off + width ≤ rootSlicesOff fe →
      readBitsAt fe.streamBase off width fe.w mem' =
        readBitsAt fe.streamBase off width fe.w mem)
    (hsl : ∀ off width, rootSlicesOff fe ≤ off → off + width ≤ rootKeyArrOff fe →
      readBitsAt fe.streamBase off width fe.w mem' =
        readBitsAt fe.streamBase off width fe.w mem)
    (hkey : ∀ off width, rootKeyArrOff fe ≤ off → off + width ≤ rootQuotArrOff fe →
      readBitsAt fe.streamBase off width fe.w mem' =
        readBitsAt fe.streamBase off width fe.w mem)
    (hquot_lt : ∀ u₁ < fe.numRoots, ∀ idx < readRootCount fe mem' u₁,
      readRootQuot fe mem' u₁ idx < (canonicalSchedule h).quotUniv 1) :
    RootForestCoreRep h fe vals' mem' := by
  refine ⟨hcore.fe_eq, hpool', fun u₁ hu => ?_, hquot_lt,
    fun u₁ hu i hi j hj he => ?_, fun u₁ hu => ?_⟩
  · rw [rootInsCount_congr hu hhdr]
    exact hcore.insCount_le u₁ hu
  · have hc := rootCount_le_tc hcore hu
    have hi' := hcnt_u u₁ hu ▸ hi
    have hj' := hcnt_u u₁ hu ▸ hj
    refine hcore.key_inj u₁ hu i hi' j hj' ?_
    rwa [← rootKey_read_congr hu (hi'.trans_le hc) hkey,
      ← rootKey_read_congr hu (hj'.trans_le hc) hkey]
  · rw [rootInsCount_congr hu hhdr, rootSlice_congr hu hsl,
      rootMapOf_eq_of_congr (hcnt_u u₁ hu) (rootCount_le_tc hcore hu) hu hkey]
    exact hcore.slice_valid u₁ hu

private theorem mem_dom_iff_isSome_rootMapOf {U V n R p_min q_min p_max q_max : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv} {vals : ℕ → ℕ → ℕ}
    {mem : ℕ → ℕ}
    {tbl :
      StorageTable ((canonicalSchedule h).idBits 1) ((canonicalSchedule h).tableCap 1)
        ((canonicalSchedule h).quotUniv 1) (canonicalSchedule h).valBound}
    {u₁ : Fin ((canonicalSchedule h).numNodes 1)} {k : Fin (2 ^ (canonicalSchedule h).idBits 1)}
    (hq : (tbl.query k).map (fun qv => (qv.1.val, qv.2.val)) =
      (rootMapOf fe mem u₁.val k.val).map fun idx =>
        (readRootQuot fe mem u₁.val idx, vals u₁.val idx)) :
    k ∈ tbl.tableMeta.dom ↔ (rootMapOf fe mem u₁.val k.val).isSome := by
  rw [← tbl.isSome_query_iff k, ← Option.isSome_map (f := fun qv => (qv.1.val, qv.2.val)), hq,
    Option.isSome_map]

/-- Active dense-array count `readRootCount fe mem u₁.val` equals the domain cardinality
`(rootsTbl u₁).tableMeta.dom.card` under `RootStorageRep`. -/
theorem RootStorageRep.count_eq_card_dom {U V n R p_min q_min p_max q_max : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv}
    {rootsTbl :
      Fin ((canonicalSchedule h).numNodes 1) →
        StorageTable ((canonicalSchedule h).idBits 1) ((canonicalSchedule h).tableCap 1)
          ((canonicalSchedule h).quotUniv 1) (canonicalSchedule h).valBound}
    {mem : ℕ → ℕ} (hrep : RootStorageRep h fe rootsTbl mem)
    (u₁ : Fin ((canonicalSchedule h).numNodes 1)) :
    readRootCount fe mem u₁.val = (rootsTbl u₁).tableMeta.dom.card := by
  obtain ⟨vals, hcore, hq_eq⟩ := hrep
  have hu : u₁.val < fe.numRoots := hcore.fe_eq ▸ u₁.isLt
  have hfp_eq : fe.fpBits = (canonicalSchedule h).idBits 1 :=
    congrArg RootForestEnv.fpBits hcore.fe_eq
  have hkey_lt : ∀ idx, readRootKey fe mem u₁.val idx < 2 ^ (canonicalSchedule h).idBits 1 :=
    fun idx => hfp_eq ▸ readBitsAt_lt _ _ _ _ _
  have hbij : (range (readRootCount fe mem u₁.val)).card = (rootsTbl u₁).tableMeta.dom.card := by
    refine Finset.card_bij (fun idx _ => ⟨readRootKey fe mem u₁.val idx, hkey_lt idx⟩)
      (fun idx hidx => ?_) (fun i hi j hj heq => hcore.key_inj u₁.val hu i
        (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) (congrArg Fin.val heq))
      (fun k hk => ?_)
    · let kf : Fin (2 ^ (canonicalSchedule h).idBits 1) :=
        ⟨readRootKey fe mem u₁.val idx, hkey_lt idx⟩
      have hm_some : rootMapOf fe mem u₁.val kf.val = some idx :=
        (rootMapPrefix_eq_some_iff (hcore.key_inj u₁.val hu)).mpr
          ⟨Finset.mem_range.mp hidx, rfl⟩
      exact (mem_dom_iff_isSome_rootMapOf (hq_eq u₁ kf)).mpr (hm_some ▸ rfl)
    · have hms := (mem_dom_iff_isSome_rootMapOf (hq_eq u₁ k)).mp hk
      obtain ⟨idx, hidx_some⟩ := Option.isSome_iff_exists.mp hms
      obtain ⟨hi_lt, hk_eq⟩ := (rootMapPrefix_eq_some_iff (hcore.key_inj u₁.val hu)).mp hidx_some
      exact ⟨idx, Finset.mem_range.mpr hi_lt, Fin.ext hk_eq⟩
  simpa only [Finset.card_range] using hbij

/-! ## Section 2: Named I/O Encodings and Bitstream Access Primitives -/

/-- Query result returned by `rootQueryGenProg` (`hitFlag = 1` with `(quot, val)` on hit,
`hitFlag = 0` on miss). -/
structure RootQueryResult where
  /-- Hit indicator (`1` if present, `0` if absent). -/
  hitFlag : ℕ
  /-- Stored level-1 quotient on hit (`0` on miss). -/
  quot : ℕ
  /-- Stored value on hit (`0` on miss). -/
  val : ℕ
  deriving DecidableEq

/-- Faithful `3`-word encoding of `RootQueryResult`. -/
word_enc_structure encRootQueryResult : RootQueryResult where
  hitFlag : wordWords, quot : wordWords, val : wordWords

instance : WordEncoding RootQueryResult := ⟨3, encRootQueryResult⟩

/-- Input arguments `(rootIdx, key, quot, val)` for `rootOverwriteGenProg`. -/
structure RootOverwriteArgs where
  /-- Level-1 root index `u₁ < fe.numRoots`. -/
  rootIdx : ℕ
  /-- Root-local fingerprint key `k < 2 ^ fe.fpBits`. -/
  key : ℕ
  /-- Replacement quotient `qNew < 2 ^ fe.quot1Bits`. -/
  quot : ℕ
  /-- Replacement value `vNew < V`. -/
  val : ℕ
  deriving DecidableEq

/-- Faithful `4`-word encoding of `RootOverwriteArgs`. -/
word_enc_structure encRootOverwriteArgs : RootOverwriteArgs where
  rootIdx : wordWords, key : wordWords, quot : wordWords, val : wordWords

instance : WordEncoding RootOverwriteArgs := ⟨4, encRootOverwriteArgs⟩

/-- Core word-width arithmetic bounds derived from `RootForestEnvValid`. -/
theorem rootForestEnvValid_arith {w totalBits V : ℕ} {fe : RootForestEnv}
    {s : Memory.State} (hv : RootForestEnvValid w totalBits V fe s) :
    fe.w < 2 ^ fe.w ∧
    oneSliceBits fe < 2 ^ fe.w ∧
    rootPoolDirFieldsOf fe < 2 ^ fe.w ∧
    fe.numRoots * fe.tableCap1 < 2 ^ fe.w ∧
    fe.forestBitOff + rootForestBits fe < 2 ^ fe.w ∧
    2 ^ fe.ptrBits ≤ 2 ^ fe.w ∧
    2 ^ fe.fpBits < 2 ^ fe.w ∧
    2 ^ fe.valLaneBits ≤ 2 ^ fe.w ∧
    V ≤ 2 ^ fe.valBits := by
  rcases hv.w_eq with rfl
  have hfb_lt : fe.forestBitOff + rootForestBits fe < 2 ^ fe.w :=
    hv.forestEnd_lt_totalBits.trans_le hv.totalBits_le_pow
  have hvl_w : fe.valLaneBits ≤ fe.w :=
    (Nat.le_mul_of_pos_left _
      (Nat.mul_pos (by decide : 0 < 2) (Nat.lt_of_lt_of_le (by decide : 0 < 8) hv.tMin_ge))).trans
      hv.two_valsBits_lt.le
  have hosb_le : oneSliceBits fe ≤ fe.numRoots * oneSliceBits fe :=
    Nat.le_mul_of_pos_left _ hv.numRoots_pos
  have hdf_le : rootPoolDirFieldsOf fe ≤ rootPoolDirFieldsOf fe * fe.ptrBits :=
    Nat.le_mul_of_pos_right _ hv.ptrBits_pos
  have hntc_le : fe.numRoots * fe.tableCap1 ≤ fe.numRoots * fe.tableCap1 * fe.fpBits :=
    Nat.le_mul_of_pos_right _ hv.fpBits_pos
  have hnm_lt : fe.fpBits < fe.w := by
    have := hv.tMin_ge
    nlinarith only [hv.two_keysBits_le, this]
  exact ⟨Nat.lt_two_pow_self, by wram_omega, by wram_omega, by wram_omega, by wram_omega,
    Nat.pow_le_pow_right Nat.two_pos hv.ptrBits_le,
    Nat.pow_lt_pow_right Nat.one_lt_two hnm_lt,
    Nat.pow_le_pow_right Nat.two_pos hvl_w,
    hv.valBits_eq ▸ Nat.le_pow_clog Nat.one_lt_two V⟩

/-- Subterm word-width bounds `< 2 ^ fe.w` derived from `RootForestEnvValid`. -/
theorem rootForest_subterms_lt_pow {w totalBits V : ℕ} {fe : RootForestEnv}
    {s : Memory.State} (hv : RootForestEnvValid w totalBits V fe s) :
    fe.forestBitOff + 2 * fe.numRoots * fe.ptrBits + fe.numRoots * oneSliceBits fe +
      fe.numRoots * fe.tableCap1 * fe.fpBits + fe.numRoots * fe.tableCap1 * fe.quot1Bits +
      rootPoolDirFieldsOf fe * fe.ptrBits < 2 ^ fe.w ∧
    2 * fe.numRoots < 2 ^ fe.w ∧
    oneSliceBits fe < 2 ^ fe.w ∧
    (fe.fpBits + 8) + 2 * fe.tMin * (fe.fpBits + 2) + 2 * fe.tMin * fe.valLaneBits < 2 ^ fe.w ∧
    fe.fpBits + 8 < 2 ^ fe.w ∧
    2 * fe.tMin * (fe.fpBits + 2) < 2 ^ fe.w ∧
    2 * fe.tMin * fe.valLaneBits < 2 ^ fe.w ∧
    2 * fe.tMin < 2 ^ fe.w ∧
    rootPoolDirFieldsOf fe < 2 ^ fe.w ∧
    fe.tableCap1 / fe.slabSize ≤ fe.tableCap1 ∧ fe.tableCap1 + 1 < 2 ^ fe.w ∧
    fe.poolCap / fe.slabSize ≤ fe.poolCap ∧ fe.poolCap + 1 < 2 ^ fe.w ∧
    2 * fe.slabSize < 2 ^ fe.w ∧
    2 * fe.numRoots * fe.slabSize + 2 < 2 ^ fe.w ∧
    fe.ptrBits < 2 ^ fe.w ∧ fe.quot1Bits < 2 ^ fe.w ∧ fe.nSlice < 2 ^ fe.w := by
  obtain ⟨hw_lt, hosb_lt, hdf_lt, _, hfb_lt, hptr_le, _, hvl_le, _⟩ := rootForestEnvValid_arith hv
  rcases hv.w_eq with rfl
  have h2tv : 2 * fe.tMin * fe.valLaneBits < 2 ^ fe.w := hv.two_valsBits_lt.trans hw_lt
  have htk : 2 * (2 * fe.tMin * (fe.fpBits + 2)) ≤ fe.w := by
    have := hv.two_keysBits_le
    rwa [← mul_assoc]
  have hns_pos : 0 < fe.nSlice := Nat.lt_of_lt_of_le (by decide) hv.nSlice_ge
  have htc1 : fe.tableCap1 + 1 < 2 ^ fe.ptrBits := by
    have := hv.two_tableCap1_add_two_lt_pow
    omega
  have hpc1 : fe.poolCap + 1 < 2 ^ fe.ptrBits := by
    have := hv.poolCap_add_two_lt_pow
    omega
  refine ⟨(by wram_omega : _ ≤ fe.forestBitOff + rootForestBits fe).trans_lt hfb_lt,
    (Nat.le_mul_of_pos_right _ hv.ptrBits_pos).trans_lt (by wram_omega [hfb_lt]), hosb_lt,
    (Nat.le_mul_of_pos_left _ hns_pos).trans_lt (by wram_omega [hosb_lt]),
    hv.nodeMetaBits_le.trans_lt hw_lt,
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans_lt (htk.trans_lt hw_lt),
    h2tv, (Nat.le_mul_of_pos_right _ hv.valLaneBits_pos).trans_lt h2tv, hdf_lt,
    Nat.div_le_self _ _, htc1.trans_le hptr_le,
    Nat.div_le_self _ _, hpc1.trans_le hptr_le,
    (Nat.le_mul_of_pos_left _ hv.numRoots_pos).trans_lt (by wram_omega [hdf_lt]),
    hv.tailDirCap_lt_pow.trans_le hptr_le, hv.ptrBits_le.trans_lt hw_lt,
    hv.quot1Bits_le.trans_lt hw_lt, hv.nSlice_lt_pow.trans_le hvl_le⟩

/-- Construct the `BTreeSliceEnv` record for root `u₁` inside `fe` in pure Word-RAM code. -/
def mkRootSliceEnvGenProg : RootForestEnv × ℕ → Memory.Prog BTreeSliceEnv
  | (fe, u₁) => do
    let sliceOff ← pure (rootSliceOff fe u₁)
    pure {
      w := fe.w, streamBase := fe.streamBase, sliceBitOff := sliceOff,
      fpBits := fe.fpBits, valLaneBits := fe.valLaneBits,
      nodeMetaBits := fe.fpBits + 8, tMin := fe.tMin }

/-- Admissibility domain for `mkRootSliceEnvGenProg`. -/
@[expose] def MkRootSliceEnvPre (w : ℕ) : RootForestEnv × ℕ → Memory.State → Prop
  | (fe, u₁), s => ∃ totalBits V, RootForestEnvValid w totalBits V fe s ∧ u₁ < fe.numRoots

/-- Uniform `Realizes .exact` certificate (`work = 0`) for `mkRootSliceEnvGenProg`. -/
theorem realizes_mkRootSliceEnvGen :
    Realizes .exact mkRootSliceEnvGenProg encode encode MkRootSliceEnvPre (fun _ _ => 0) := by
  realize
  all_goals
    rcases d with ⟨fe, u₁⟩
    obtain ⟨totalBits, V, hv, hu⟩ := h
    have hsub := rootForest_subterms_lt_pow hv
    rcases hv.w_eq with rfl
    have hmul : u₁ * oneSliceBits fe ≤ fe.numRoots * oneSliceBits fe :=
      Nat.mul_le_mul_right _ hu.le
    dsimp only [oneSliceBits, rootPoolDirFieldsOf, rootSliceOff, rootSlicesOff, rootHdrBits,
      Fits] at *
    omega

/-- `mkRootSliceEnvGenProg` is pure, returning `rootSliceEnv fe u₁` with unchanged state. -/
theorem mkRootSliceEnvGenProg_eq (fe : RootForestEnv) (u₁ : ℕ) :
    mkRootSliceEnvGenProg (fe, u₁) = pure (rootSliceEnv fe u₁) := by rfl

/-- `mkRootSliceEnvGenProg` leaves the client state unchanged. -/
theorem clientState_mkRootSliceEnvGenProg (d : RootForestEnv × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (mkRootSliceEnvGenProg d) = s := by rfl

/-- `mkRootSliceEnvGenProg` returns `rootSliceEnv fe u₁`. -/
theorem clientResult_mkRootSliceEnvGenProg (fe : RootForestEnv) (u₁ : ℕ)
    (s : Memory.State) :
    (Memory.spec 0).clientResult s (mkRootSliceEnvGenProg (fe, u₁)) = rootSliceEnv fe u₁ := by rfl

/-- Construct the shared `RootPoolEnv` record inside `fe` in pure Word-RAM code. -/
def mkRootPoolEnvGenProg : RootForestEnv → Memory.Prog RootPoolEnv
  | fe => do
    let poolOff ← pure (rootPoolOff fe)
    let valOff ← pure (rootPoolValOff fe)
    pure {
      w := fe.w, streamBase := fe.streamBase, dirBitOff := poolOff, valPoolBitOff := valOff,
      numRoots := fe.numRoots, tableCap1 := fe.tableCap1, poolCap := fe.poolCap,
      slabSize := fe.slabSize, ptrBits := fe.ptrBits, valBits := fe.valBits }

/-- Admissibility domain for `mkRootPoolEnvGenProg`. -/
@[expose] def MkRootPoolEnvPre (w : ℕ) : RootForestEnv → Memory.State → Prop
  | fe, s => ∃ totalBits V, RootForestEnvValid w totalBits V fe s

/-- Uniform `Realizes .exact` certificate (`work = 0`) for `mkRootPoolEnvGenProg`. -/
theorem realizes_mkRootPoolEnvGen :
    Realizes .exact mkRootPoolEnvGenProg encode encode MkRootPoolEnvPre (fun _ _ => 0) := by
  realize
  all_goals
    obtain ⟨totalBits, V, hv⟩ := h
    obtain ⟨_, _, _, hntc_lt, _, _, _, _, _⟩ := rootForestEnvValid_arith hv
    have hK1 := hv.slabSize_ge
    have hsub := rootForest_subterms_lt_pow hv
    rcases hv.w_eq with rfl
    dsimp only [oneSliceBits, rootPoolDirFieldsOf, rootPoolValOff, rootPoolOff, rootQuotArrOff,
      rootKeyArrOff, rootSlicesOff, rootHdrBits, Fits] at *
    omega

/-- `mkRootPoolEnvGenProg` is pure, returning `rootPoolEnv fe` with unchanged state. -/
theorem mkRootPoolEnvGenProg_eq (fe : RootForestEnv) :
    mkRootPoolEnvGenProg fe = pure (rootPoolEnv fe) := by rfl

/-- `mkRootPoolEnvGenProg` leaves the client state unchanged. -/
theorem clientState_mkRootPoolEnvGenProg (fe : RootForestEnv) (s : Memory.State) :
    (Memory.spec 0).clientState s (mkRootPoolEnvGenProg fe) = s := by rfl

/-- `mkRootPoolEnvGenProg` returns `rootPoolEnv fe`. -/
theorem clientResult_mkRootPoolEnvGenProg (fe : RootForestEnv) (s : Memory.State) :
    (Memory.spec 0).clientResult s (mkRootPoolEnvGenProg fe) = rootPoolEnv fe := by rfl

private def readRootQuotGenProg : RootForestEnv × (ℕ × ℕ) → Memory.Prog ℕ
  | (fe, (u₁, idx)) =>
    readBitsAtGenProg ⟨fe.streamBase, rootQuotSlotOff fe u₁ idx, fe.quot1Bits, fe.w⟩

private def writeRootQuotGenProg : RootForestEnv × (ℕ × (ℕ × ℕ)) → Memory.Prog Unit
  | (fe, (u₁, (idx, q))) =>
    writeBitsAtGenProg (⟨fe.streamBase, rootQuotSlotOff fe u₁ idx, fe.quot1Bits, fe.w⟩, q)

private def RootLocalSlotPre (w : ℕ) : RootForestEnv × (ℕ × ℕ) → Memory.State → Prop
  | (fe, (u₁, idx)), s =>
    ∃ totalBits V, RootForestEnvValid w totalBits V fe s ∧ u₁ < fe.numRoots ∧ idx < fe.tableCap1

private def WriteRootQuotPre (w : ℕ) : RootForestEnv × (ℕ × (ℕ × ℕ)) → Memory.State → Prop
  | (fe, (u₁, (idx, q))), s =>
    ∃ totalBits V, RootForestEnvValid w totalBits V fe s ∧ u₁ < fe.numRoots ∧
      idx < fe.tableCap1 ∧ q < 2 ^ fe.quot1Bits

private theorem rootQuotSlotOff_lt_totalBits {w totalBits V u₁ idx : ℕ} {fe : RootForestEnv}
    {s : Memory.State} (hv : RootForestEnvValid w totalBits V fe s) (hu : u₁ < fe.numRoots)
    (hidx : idx < fe.tableCap1) :
    rootQuotSlotOff fe u₁ idx + fe.quot1Bits < totalBits ∧
    rootQuotSlotOff fe u₁ idx + fe.quot1Bits ≤ rootPoolOff fe := by
  have hui : u₁ * fe.tableCap1 + idx < fe.numRoots * fe.tableCap1 := by stride_omega
  have hmq : (u₁ * fe.tableCap1 + idx) * fe.quot1Bits + fe.quot1Bits ≤
      fe.numRoots * fe.tableCap1 * fe.quot1Bits := by stride_omega
  have htot := hv.forestEnd_lt_totalBits
  exact ⟨by wram_omega [hmq], by wram_omega [hmq]⟩

private theorem rootQuot_bitAccess_facts {w totalBits V u₁ idx : ℕ} {fe : RootForestEnv}
    {s : Memory.State} (hv : RootForestEnvValid w totalBits V fe s) (hu : u₁ < fe.numRoots)
    (hidx : idx < fe.tableCap1) :
    BitAccessPre w ⟨fe.streamBase, rootQuotSlotOff fe u₁ idx, fe.quot1Bits, fe.w⟩ s ∧
    fe.w = w ∧
    Fits w (rootQuotSlotOff fe u₁ idx) ∧
    Fits w (u₁ * fe.tableCap1 + idx) ∧
    Fits w ((u₁ * fe.tableCap1 + idx) * fe.quot1Bits) ∧
    Fits w (fe.numRoots * fe.tableCap1 * fe.quot1Bits) ∧
    Fits w fe.w ∧ Fits w fe.quot1Bits ∧ Fits w fe.tableCap1 ∧ Fits w u₁ ∧ Fits w idx ∧
    Fits w (rootQuotArrOff fe) := by
  obtain ⟨hw_lt, _, _, hntc_lt, hfb_lt, _, _, _, _⟩ := rootForestEnvValid_arith hv
  have hsub := rootForest_subterms_lt_pow hv
  have hq_lt := (rootQuotSlotOff_lt_totalBits hv hu hidx).1
  rcases hv.w_eq with rfl
  have hslot_w : rootQuotSlotOff fe u₁ idx < 2 ^ fe.w :=
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hq_lt).trans_le hv.totalBits_le_pow
  have hui_lt : u₁ * fe.tableCap1 + idx < fe.numRoots * fe.tableCap1 := by stride_omega
  have hmq : (u₁ * fe.tableCap1 + idx) * fe.quot1Bits ≤
      fe.numRoots * fe.tableCap1 * fe.quot1Bits := by stride_omega
  have hw_pos : 0 < fe.w := Nat.lt_of_lt_of_le (by decide) hv.w_ge
  refine ⟨⟨totalBits, rfl, hw_pos, hv.quot1Bits_le,
      Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hq_lt, hv.frontier_le⟩,
    rfl, hslot_w, hui_lt.trans hntc_lt, ?_, ?_, hw_lt, hv.quot1Bits_le.trans_lt hw_lt, ?_, ?_,
    ?_, ?_⟩
  all_goals
    dsimp only [oneSliceBits, rootPoolDirFieldsOf, rootQuotSlotOff, rootQuotArrOff, rootKeyArrOff,
      rootSlicesOff, rootHdrBits, Fits] at *
    omega

private theorem realizes_readRootQuotGen :
    Realizes .exact readRootQuotGenProg encode encode RootLocalSlotPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen]
  all_goals
    rcases d with ⟨fe, ⟨u₁, idx⟩⟩
    obtain ⟨totalBits, V, hv, hu, hidx⟩ := h
    obtain ⟨hba, hw_eq, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      rootQuot_bitAccess_facts hv hu hidx
    subst hw_eq
    first
    | exact hba
    | obtain ⟨_, _, _, hntc_lt, _, _, _, _, _⟩ := rootForestEnvValid_arith hv
      have hsub := rootForest_subterms_lt_pow hv
      dsimp only [Fits, oneSliceBits, rootPoolDirFieldsOf, rootQuotSlotOff, rootQuotArrOff,
        rootKeyArrOff, rootSlicesOff, rootHdrBits] at *
      omega

private theorem realizes_writeRootQuotGen :
    Realizes .exact writeRootQuotGenProg encode encode WriteRootQuotPre (fun _ _ => 0) := by
  realize [realizes_writeBitsAtGen]
  all_goals
    rcases d with ⟨fe, ⟨u₁, ⟨idx, q⟩⟩⟩
    obtain ⟨totalBits, V, hv, hu, hidx, hq⟩ := h
    obtain ⟨hba, hw_eq, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      rootQuot_bitAccess_facts hv hu hidx
    subst hw_eq
    have hq_w : q < 2 ^ fe.w := hq.trans_le (Nat.pow_le_pow_right Nat.two_pos hv.quot1Bits_le)
    first
    | exact hba
    | obtain ⟨_, _, _, hntc_lt, _, _, _, _, _⟩ := rootForestEnvValid_arith hv
      have hsub := rootForest_subterms_lt_pow hv
      dsimp only [Fits, oneSliceBits, rootPoolDirFieldsOf, rootQuotSlotOff, rootQuotArrOff,
        rootKeyArrOff, rootSlicesOff, rootHdrBits] at *
      omega

private theorem readRootQuot_framedTriple {w totalBits V u₁ idx : ℕ} {fe : RootForestEnv}
    {s : Memory.State} (hv : RootForestEnvValid w totalBits V fe s) (hu : u₁ < fe.numRoots)
    (hidx : idx < fe.tableCap1) :
    Memory.FramedTriple w s (readRootQuotGenProg (fe, (u₁, idx))) 2 ∅ fun r t =>
      r = readRootQuot fe s.mem u₁ idx ∧ t = s := by
  have hlt := (rootQuotSlotOff_lt_totalBits hv hu hidx).1
  have hv_w := hv.w_eq
  subst hv_w
  have hw_pos : 0 < fe.w := Nat.lt_of_lt_of_le (by decide) hv.w_ge
  exact readBitsAtGenProg_framedTriple rfl hw_pos
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hlt) hv.frontier_le

private theorem clientState_writeRootQuotGenProg (fe : RootForestEnv) (u₁ idx q : ℕ)
    (s : Memory.State) :
    (Memory.spec 0).clientState s (writeRootQuotGenProg (fe, (u₁, (idx, q)))) =
      { mem := writeBitsAt fe.streamBase (rootQuotSlotOff fe u₁ idx) fe.quot1Bits fe.w s.mem q,
        frontier := s.frontier } :=
  clientState_writeBitsAtGenProg _ q s

private theorem clientState_readRootQuotGenProg (fe : RootForestEnv) (u₁ idx : ℕ)
    (s : Memory.State) :
    (Memory.spec 0).clientState s (readRootQuotGenProg (fe, (u₁, idx))) = s :=
  clientState_readBitsAtGenProg _ s

private theorem writeRootQuot_framedTriple {w totalBits V u₁ idx q : ℕ} {fe : RootForestEnv}
    {s : Memory.State} (hv : RootForestEnvValid w totalBits V fe s)
    (hwf : Memory.WellFormed w s) (hu : u₁ < fe.numRoots) (hidx : idx < fe.tableCap1)
    (hq : q < 2 ^ fe.quot1Bits) :
    Memory.FramedTriple w s (writeRootQuotGenProg (fe, (u₁, (idx, q)))) 4
      (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)) fun _ t =>
      Memory.WellFormed w t ∧
      t.frontier = s.frontier ∧
      readRootQuot fe t.mem u₁ idx = q ∧
      (∀ u' < fe.numRoots, ∀ idx' < fe.tableCap1, ¬(u' = u₁ ∧ idx' = idx) →
        readRootQuot fe t.mem u' idx' = readRootQuot fe s.mem u' idx') ∧
      (∀ off width,
        (off + width ≤ rootQuotArrOff fe ∨ rootPoolOff fe ≤ off) →
        readBitsAt fe.streamBase off width w t.mem =
          readBitsAt fe.streamBase off width w s.mem) := by
  have hw_pos : 0 < w := Nat.lt_of_lt_of_le (by decide) hv.w_ge
  have hlt := rootQuotSlotOff_lt_totalBits hv hu hidx
  have hv_w := hv.w_eq
  subst hv_w
  refine (writeBitsAtGenProg_framedTriple rfl hv.quot1Bits_le
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hlt.1) hwf hv.frontier_le).mono le_rfl
    fun _ t ht => ?_
  subst ht
  refine ⟨hwf.writeBitsAt hv.quot1Bits_le q, rfl, readBitsAt_writeBitsAt_self _ _ _ _ _ hq,
    fun u' hu' idx' hidx' hne => ?_, fun off width hdisj => ?_⟩
  · dsimp only [readRootQuot, rootQuotSlotOff]
    have hlin_ne : u' * fe.tableCap1 + idx' ≠ u₁ * fe.tableCap1 + idx := by
      by_cases hu_eq : u' = u₁
      · subst hu_eq
        omega
      · stride_omega
    exact readBitsAt_writeBitsAt_of_disjoint hw_pos (by stride_omega) _ _
  · dsimp only [rootQuotSlotOff] at hdisj ⊢
    refine readBitsAt_writeBitsAt_of_disjoint hw_pos ?_ _ _
    have := hlt.2
    wram_omega

private theorem rootSlice_btree_ready {U V n R p_min q_min p_max q_max w totalBits u₁ : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv}
    {vals : ℕ → ℕ → ℕ} {s : Memory.State}
    (hv : RootForestEnvValid w totalBits V fe s) (hcore : RootForestCoreRep h fe vals s.mem)
    (hu : u₁ < fe.numRoots) :
    BTreeEnvValid w totalBits fe.nSlice (rootSliceEnv fe u₁) s ∧
    BTreeSliceRep (rootSliceEnv fe u₁) fe.nSlice
      (extractBTreeSlice (rootSliceEnv fe u₁) fe.nSlice s.mem) (rootMapOf fe s.mem u₁) := by
  have hfe := hcore.fe_eq
  have htc_eq : fe.tableCap1 = (canonicalSchedule h).tableCap 1 :=
    congrArg RootForestEnv.tableCap1 hfe
  have hns_eq : fe.nSlice = rootBTreeNSlice (canonicalSchedule h) :=
    congrArg RootForestEnv.nSlice hfe
  have hse_eq : rootSliceEnv fe u₁ =
      rootBTreeEnv (canonicalSchedule h) fe.w fe.streamBase (rootSliceOff fe u₁) := by
    dsimp only [rootSliceEnv]
    rw [hfe]
    rfl
  obtain ⟨_, hbrep⟩ := (hcore.slice_valid u₁ hu).toBTreeSliceRep h
    (htc_eq ▸ hcore.insCount_le u₁ hu)
  rw [← hns_eq, ← hse_eq] at hbrep
  exact ⟨hv.slice hu, hbrep⟩

/-! ## Section 3: `rootQueryGenProg` and `rootOverwriteGenProg` -/

/-- Worst-case `O(1)` deterministic lookup in root `u₁`: returns `⟨1, q, v⟩` on hit and
`⟨0, 0, 0⟩` on miss, with `0` `rand` calls and `0` memory writes. -/
def rootQueryGenProg : RootForestEnv × (ℕ × ℕ) → Memory.Prog RootQueryResult
  | (fe, (u₁, k)) => do
    let se ← mkRootSliceEnvGenProg (fe, u₁)
    let (hit, idx) ← btreeLookupGenProg (se, k)
    if hit = 1 then
      let q ← readRootQuotGenProg (fe, (u₁, idx))
      let pe ← mkRootPoolEnvGenProg fe
      let v ← poolReadValGenProg (pe, (u₁, idx))
      pure ⟨1, q, v⟩
    else
      pure ⟨0, 0, 0⟩

/-- Admissibility domain for `rootQueryGenProg`. -/
@[expose] def RootPointOpPre (w : ℕ) : RootForestEnv × (ℕ × ℕ) → Memory.State → Prop
  | (fe, (u₁, k)), s =>
    ∃ U V n R p_min q_min p_max q_max totalBits vals,
      ∃ (h : ValidRegime U V n R p_min q_min p_max q_max),
        RootForestEnvValid w totalBits V fe s ∧
        RootForestCoreRep h fe vals s.mem ∧
        u₁ < fe.numRoots ∧
        k < 2 ^ fe.fpBits

private theorem rootQuery_core_framedTriple {U V n R p_min q_min p_max q_max w totalBits u₁ k : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv} {vals : ℕ → ℕ → ℕ}
    {s : Memory.State} (hv : RootForestEnvValid w totalBits V fe s)
    (hcore : RootForestCoreRep h fe vals s.mem) (hu : u₁ < fe.numRoots) (hk : k < 2 ^ fe.fpBits) :
    Memory.FramedTriple w s (rootQueryGenProg (fe, (u₁, k))) 270 ∅ fun res t =>
      t = s ∧
      match rootMapOf fe s.mem u₁ k with
      | none => res = ⟨0, 0, 0⟩
      | some idx => idx < readRootCount fe s.mem u₁ ∧
          res = ⟨1, readRootQuot fe s.mem u₁ idx, vals u₁ idx⟩ := by
  obtain ⟨hv_se, hbrep⟩ := rootSlice_btree_ready hv hcore hu
  have hk_se : k < 2 ^ (rootSliceEnv fe u₁).fpBits := hk
  obtain ⟨res_lk, t_lk, hlk_res, hlk_st, hlk_eq, _, hlk_post⟩ :=
    (btreeLookupGenProg_framedTriple hv_se hbrep hk_se).exists_eq
  unfold rootQueryGenProg
  dsimp only [mkRootSliceEnvGenProg, mkRootPoolEnvGenProg]
  rw [pure_bind]
  refine (hlk_eq.seq (c₂ := 8) Set.Subset.rfl ?_).mono (by omega) fun _ _ h => h
  rw [hlk_res, hlk_st]
  rcases hlk_post with ⟨ht_lk, hlk_val⟩
  rw [ht_lk]
  rcases hmap : rootMapOf fe s.mem u₁ k with _ | idx
  · rw [hmap] at hlk_val
    rw [hlk_val, ite_eq_right (by decide : (0 : ℕ) ≠ 1)]
    framed_triple
  · rw [hmap] at hlk_val
    rw [hlk_val, ite_eq_left rfl]
    obtain ⟨hidx_cnt, _⟩ := (rootMapPrefix_eq_some_iff (hcore.key_inj u₁ hu)).mp hmap
    have hc_tc := rootCount_le_tc hcore hu
    have hidx_rc : idx < rootCountsOf fe s.mem u₁ := lt_rootCountsOf hu hidx_cnt
    have hq_ft := readRootQuot_framedTriple hv hu (hidx_cnt.trans_le hc_tc)
    have hp_ft := poolReadVal_framedTriple hv.pool hv.frontier_le hcore.pool hu hidx_rc
    dsimp only [mkRootPoolEnvGenProg]
    simp only [pure_bind]
    framed_triple

/-- Read-only `Memory.FramedTriple` specification for `rootQueryGenProg` matching
`StorageTable.query`. -/
theorem rootQueryGenProg_framedTriple {U V n R p_min q_min p_max q_max w totalBits : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv}
    {rootsTbl :
      Fin ((canonicalSchedule h).numNodes 1) →
        StorageTable ((canonicalSchedule h).idBits 1) ((canonicalSchedule h).tableCap 1)
          ((canonicalSchedule h).quotUniv 1) (canonicalSchedule h).valBound}
    {s : Memory.State} (hv : RootForestEnvValid w totalBits V fe s)
    (hrep : RootStorageRep h fe rootsTbl s.mem)
    (u₁ : Fin ((canonicalSchedule h).numNodes 1))
    (k : Fin (2 ^ (canonicalSchedule h).idBits 1)) :
    Memory.FramedTriple w s (rootQueryGenProg (fe, (u₁.val, k.val))) 270 ∅ fun res t =>
      t = s ∧
      res = match (rootsTbl u₁).query k with
        | none => ⟨0, 0, 0⟩
        | some (q, v) => ⟨1, q.val, v.val⟩ := by
  obtain ⟨vals, hcore, hq_tbl⟩ := hrep
  have hu : u₁.val < fe.numRoots := hcore.fe_eq ▸ u₁.isLt
  have hk : k.val < 2 ^ fe.fpBits := hcore.fe_eq ▸ k.isLt
  refine (rootQuery_core_framedTriple hv hcore hu hk).mono le_rfl fun res t ⟨ht, hres⟩ =>
    ⟨ht, ?_⟩
  have hq_map := hq_tbl u₁ k
  rcases hqt : (rootsTbl u₁).query k with _ | ⟨qf, vf⟩ <;> rw [hqt] at hq_map
  · rcases hmap : rootMapOf fe s.mem u₁.val k.val with _ | idx <;> rw [hmap] at hq_map hres
    · exact hres
    · cases hq_map
  · rcases hmap : rootMapOf fe s.mem u₁.val k.val with _ | idx <;> rw [hmap] at hq_map hres
    · cases hq_map
    · rw [Option.map_some, Option.map_some] at hq_map
      obtain ⟨hq_eq, hv_eq⟩ := Prod.mk.inj (Option.some.inj hq_map)
      rw [hres.2, ← hq_eq, ← hv_eq]

private theorem rootLookup_realize_facts {U V n R p_min q_min p_max q_max totalBits u₁ k : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv}
    {vals : ℕ → ℕ → ℕ} {s : Memory.State}
    (hv : RootForestEnvValid fe.w totalBits V fe s)
    (hcore : RootForestCoreRep h fe vals s.mem) (hu : u₁ < fe.numRoots) (hk : k < 2 ^ fe.fpBits) :
    BTreeEnvValid fe.w totalBits fe.nSlice (rootSliceEnv fe u₁) s ∧
    BTreeSliceRep (rootSliceEnv fe u₁) fe.nSlice
      (extractBTreeSlice (rootSliceEnv fe u₁) fe.nSlice s.mem) (rootMapOf fe s.mem u₁) ∧
    (Memory.spec 0).clientState s (btreeLookupGenProg (rootSliceEnv fe u₁, k)) = s ∧
    (Memory.spec 0).clientResult s (btreeLookupGenProg (rootSliceEnv fe u₁, k)) =
      (match rootMapOf fe s.mem u₁ k with | some idx => (1, idx) | none => (0, 0)) ∧
    k < 2 ^ fe.w ∧
    (1 : ℕ) < 2 ^ fe.w ∧
    readRootCount fe s.mem u₁ ≤ fe.tableCap1 := by
  obtain ⟨_, _, _, _, _, _, hfp_lt, _, _⟩ := rootForestEnvValid_arith hv
  obtain ⟨hv_se, hbrep⟩ := rootSlice_btree_ready hv hcore hu
  obtain ⟨res_lk, t_lk, hlk_res, hlk_st, _, _, ht_lk, hlk_post⟩ :=
    (btreeLookupGenProg_framedTriple hv_se hbrep hk).exists_eq
  rw [clientResult_width] at hlk_res
  rw [clientState_width, ht_lk] at hlk_st
  have h1_w : (1 : ℕ) < 2 ^ fe.w :=
    Nat.one_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 0 < 96) hv.w_ge).ne'
  exact ⟨hv_se, hbrep, hlk_st, hlk_res.trans hlk_post, hk.trans hfp_lt, h1_w,
    rootCount_le_tc hcore hu⟩

private theorem rootLookup_realize_hit {U V n R p_min q_min p_max q_max u₁ k : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv}
    {vals : ℕ → ℕ → ℕ} {s : Memory.State}
    (hcore : RootForestCoreRep h fe vals s.mem) (hu : u₁ < fe.numRoots)
    (hlk_res : (Memory.spec 0).clientResult s (btreeLookupGenProg (rootSliceEnv fe u₁, k)) =
      match rootMapOf fe s.mem u₁ k with | some idx => (1, idx) | none => (0, 0))
    (hc : ((Memory.spec 0).clientResult s (btreeLookupGenProg (rootSliceEnv fe u₁, k))).1 = 1) :
    ∃ idx, rootMapOf fe s.mem u₁ k = some idx ∧
      (Memory.spec 0).clientResult s (btreeLookupGenProg (rootSliceEnv fe u₁, k)) = (1, idx) ∧
      idx < rootCountsOf fe s.mem u₁ ∧ idx < fe.tableCap1 := by
  rcases hmap : rootMapOf fe s.mem u₁ k with _ | idx <;> rw [hmap] at hlk_res
  · rw [hlk_res] at hc
    cases hc
  · obtain ⟨hidx_cnt, _⟩ := (rootMapPrefix_eq_some_iff (hcore.key_inj u₁ hu)).mp hmap
    exact ⟨idx, rfl, hlk_res, lt_rootCountsOf hu hidx_cnt,
      hidx_cnt.trans_le (rootCount_le_tc hcore hu)⟩

/-- Uniform parameter-free `Realizes .exact` certificate for `rootQueryGenProg`. -/
theorem realizes_rootQueryGen :
    Realizes .exact rootQueryGenProg encode encode RootPointOpPre (fun _ _ => 0) := by
  realize [realizes_mkRootSliceEnvGen, realizes_btreeLookupGen, realizes_readRootQuotGen,
    realizes_mkRootPoolEnvGen, realizes_poolReadValGen]
  all_goals
    rcases d with ⟨fe, ⟨u₁, k⟩⟩
    obtain ⟨U, V, n, R, p_min, q_min, p_max, q_max, totalBits, vals, hreg, hv, hcore, hu, hk⟩ := h
    obtain ⟨_, _, _, _, _, _, _, _, hval_le⟩ := rootForestEnvValid_arith hv
    rcases hv.w_eq with rfl
    obtain ⟨hv_se, hbrep, hlk_st, hlk_res, hk_w, h1_w, _⟩ :=
      rootLookup_realize_facts hv hcore hu hk
    have h0_w : (0 : ℕ) < 2 ^ fe.w := Nat.two_pow_pos fe.w
    try rw [clientResult_mkRootSliceEnvGenProg] at *
    try rw [clientState_mkRootSliceEnvGenProg] at *
    try rw [clientResult_mkRootPoolEnvGenProg] at *
    try rw [clientState_mkRootPoolEnvGenProg] at *
    try rw [clientState_readRootQuotGenProg] at *
    rw [hlk_st] at *
  all_goals first
    | assumption
    | omega
    | (rw [hlk_res]
       rcases rootMapOf fe s.mem u₁ k with _ | _ <;> omega)
    | exact ⟨totalBits, V, hv, hu⟩
    | exact ⟨totalBits, fe.nSlice, rootMapOf fe s.mem u₁, hv_se, hbrep, hk⟩
    | (obtain ⟨idx, _, hres1, hidx_rc, hidx_tc⟩ := rootLookup_realize_hit hcore hu hlk_res hc
       have hq_w : readRootQuot fe s.mem u₁ idx < 2 ^ fe.w :=
         (readBitsAt_lt _ _ _ _ _).trans_le (Nat.pow_le_pow_right Nat.two_pos hv.quot1Bits_le)
       have hv_w : vals u₁ idx < 2 ^ fe.w :=
         ((hcore.pool.root_bounds u₁ hu).2.2.2 idx hidx_rc).trans_le
           (hval_le.trans (Nat.pow_le_pow_right Nat.two_pos hv.valBits_le))
       rw [hres1] at *
       first
       | omega
       | exact ⟨totalBits, V, hv, hu, hidx_tc⟩
       | exact ⟨totalBits, V, hv⟩
       | exact ⟨totalBits, V, rootCountsOf fe s.mem, vals, hv.pool, hv.frontier_le, hcore.pool,
           hu, hidx_rc⟩)

/-- Worst-case `O(1)` in-place payload overwrite at `(args.rootIdx, args.key)` (no-op if not
present), leaving `rootForestPot` unchanged. -/
def rootOverwriteGenProg : RootForestEnv × RootOverwriteArgs → Memory.Prog Unit
  | (fe, args) => do
    let se ← mkRootSliceEnvGenProg (fe, args.rootIdx)
    let (hit, idx) ← btreeLookupGenProg (se, args.key)
    if hit = 1 then
      writeRootQuotGenProg (fe, (args.rootIdx, (idx, args.quot)))
      let pe ← mkRootPoolEnvGenProg fe
      poolWriteValGenProg (pe, (args.rootIdx, (idx, args.val)))
    else
      pure ()

/-- Admissibility domain for `rootOverwriteGenProg`. -/
@[expose] def RootOverwritePre (w : ℕ) : RootForestEnv × RootOverwriteArgs → Memory.State → Prop
  | (fe, args), s =>
    ∃ U V n R p_min q_min p_max q_max totalBits vals,
      ∃ (h : ValidRegime U V n R p_min q_min p_max q_max),
        RootForestEnvValid w totalBits V fe s ∧
        RootForestCoreRep h fe vals s.mem ∧
        args.rootIdx < fe.numRoots ∧
        args.key < 2 ^ fe.fpBits ∧
        args.quot < 2 ^ fe.quot1Bits ∧
        args.val < V

private theorem rootOverwrite_hit_rep {U V n R p_min q_min p_max q_max idx : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv}
    {vals : ℕ → ℕ → ℕ}
    {rootsTbl :
      Fin ((canonicalSchedule h).numNodes 1) →
        StorageTable ((canonicalSchedule h).idBits 1) ((canonicalSchedule h).tableCap 1)
          ((canonicalSchedule h).quotUniv 1) (canonicalSchedule h).valBound}
    {mem₀ mem₂ : ℕ → ℕ} (hcore : RootForestCoreRep h fe vals mem₀)
    (hq_tbl : ∀ (u' : Fin ((canonicalSchedule h).numNodes 1))
      (k' : Fin (2 ^ (canonicalSchedule h).idBits 1)),
      ((rootsTbl u').query k').map (fun qv => (qv.1.val, qv.2.val)) =
        (rootMapOf fe mem₀ u'.val k'.val).map fun i =>
          (readRootQuot fe mem₀ u'.val i, vals u'.val i))
    (u₁ : Fin ((canonicalSchedule h).numNodes 1)) (k : Fin (2 ^ (canonicalSchedule h).idBits 1))
    (qv : Fin ((canonicalSchedule h).quotUniv 1) × Fin (canonicalSchedule h).valBound)
    (hk_in : k ∈ (rootsTbl u₁).tableMeta.dom) (hmap : rootMapOf fe mem₀ u₁.val k.val = some idx)
    (hpre : ∀ off width, off + width ≤ rootQuotArrOff fe →
      readBitsAt fe.streamBase off width fe.w mem₂ = readBitsAt fe.streamBase off width fe.w mem₀)
    (hq_self : readRootQuot fe mem₂ u₁.val idx = qv.1.val)
    (hq_other : ∀ u' < fe.numRoots, ∀ idx' < fe.tableCap1, ¬(u' = u₁.val ∧ idx' = idx) →
      readRootQuot fe mem₂ u' idx' = readRootQuot fe mem₀ u' idx')
    (hpool2 : RootPoolRep V (rootPoolEnv fe) (rootCountsOf fe mem₀)
      (Function.update vals u₁.val (Function.update (vals u₁.val) idx qv.2.val)) mem₂) :
    RootStorageRep h fe (Function.update rootsTbl u₁ ((rootsTbl u₁).overwrite k qv hk_in))
      mem₂ := by
  have hu : u₁.val < fe.numRoots := hcore.fe_eq ▸ u₁.isLt
  have hkey := fun off width (_ : rootKeyArrOff fe ≤ off) hhi => hpre off width hhi
  have hcnt2 : rootCountsOf fe mem₂ = rootCountsOf fe mem₀ :=
    rootCountsOf_congr fun off width _ _ => hpre off width (by wram_omega)
  have hcnt_eq : ∀ u' < fe.numRoots, readRootCount fe mem₂ u' = readRootCount fe mem₀ u' :=
    fun u' hu' => by simpa only [rootCountsOf, ite_eq_left hu'] using congrFun hcnt2 u'
  have hcore2 := rootForestCoreRep_of_congr_quot hcore (hcnt2 ▸ hpool2) hcnt_eq
    (fun off width _ hhi => hpre off width (by wram_omega))
    (fun off width _ hhi => hpre off width (by wram_omega)) hkey fun u' hu' idx' hidx' => by
    have hidx_tc' := (hcnt_eq u' hu' ▸ hidx').trans_le (rootCount_le_tc hcore hu')
    by_cases hsame : u' = u₁.val ∧ idx' = idx
    · rcases hsame with ⟨rfl, rfl⟩
      exact hq_self.symm ▸ qv.1.isLt
    · exact (hq_other _ hu' _ hidx_tc' hsame).symm ▸
        hcore.quot_lt u' hu' idx' (hcnt_eq u' hu' ▸ hidx')
  have hidx_fn : ∀ {u' k' i : ℕ}, u' < fe.numRoots → rootMapOf fe mem₀ u' k' = some i →
      i < fe.tableCap1 := fun hu' hm' =>
    ((rootMapPrefix_eq_some_iff (hcore.key_inj _ hu')).mp hm').1.trans_le
      (rootCount_le_tc hcore hu')
  refine ⟨_, hcore2, fun u' k' => ?_⟩
  have hu' : u'.val < fe.numRoots := hcore.fe_eq ▸ u'.isLt
  rw [rootMapOf_eq_of_congr (hcnt_eq u'.val hu') (rootCount_le_tc hcore hu') hu' hkey]
  by_cases hu_eq : u' = u₁
  · subst hu_eq
    rw [Function.update_self, StorageTable.query_overwrite]
    by_cases hk_eq : k' = k
    · subst hk_eq
      rw [Function.update_self, hmap, Option.map_some, Option.map_some, Function.update_self,
        Function.update_self, hq_self]
    · rw [Function.update_of_ne hk_eq, hq_tbl u' k']
      rcases hm' : rootMapOf fe mem₀ u'.val k'.val with _ | idx'
      · rfl
      · have hne : idx' ≠ idx := fun heq => hk_eq (Fin.ext
          (((rootMapPrefix_eq_some_iff (hcore.key_inj u'.val hu)).mp (heq ▸ hm')).2.symm.trans
            ((rootMapPrefix_eq_some_iff (hcore.key_inj u'.val hu)).mp hmap).2))
        rw [Option.map_some, Option.map_some, hq_other _ hu _ (hidx_fn hu hm') (fun h => hne h.2),
          Function.update_self, Function.update_of_ne hne]
  · rw [Function.update_of_ne hu_eq, hq_tbl u' k']
    rcases hm' : rootMapOf fe mem₀ u'.val k'.val with _ | idx'
    · rfl
    · rw [Option.map_some, Option.map_some,
        hq_other _ hu' _ (hidx_fn hu' hm') (fun h => Fin.val_ne_of_ne hu_eq h.1),
        Function.update_of_ne (Fin.val_ne_of_ne hu_eq)]

/-- `Memory.FramedTriple` specification for `rootOverwriteGenProg` (`cost ≤ 274`), updating
`rootsTbl u₁` via `StorageTable.overwrite` when `k ∈ (rootsTbl u₁).tableMeta.dom` while
preserving `Memory.WellFormed`, `frontier`, `rootForestPot`, and disjoint bitstream bits. -/
theorem rootOverwriteGenProg_framedTriple {U V n R p_min q_min p_max q_max w totalBits : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv}
    {rootsTbl :
      Fin ((canonicalSchedule h).numNodes 1) →
        StorageTable ((canonicalSchedule h).idBits 1) ((canonicalSchedule h).tableCap 1)
          ((canonicalSchedule h).quotUniv 1) (canonicalSchedule h).valBound}
    {s : Memory.State} (hv : RootForestEnvValid w totalBits V fe s)
    (hwf : Memory.WellFormed w s) (hrep : RootStorageRep h fe rootsTbl s.mem)
    (u₁ : Fin ((canonicalSchedule h).numNodes 1))
    (k : Fin (2 ^ (canonicalSchedule h).idBits 1))
    (qv : Fin ((canonicalSchedule h).quotUniv 1) × Fin (canonicalSchedule h).valBound) :
    let tbl' := if hk : k ∈ (rootsTbl u₁).tableMeta.dom then (rootsTbl u₁).overwrite k qv hk
      else rootsTbl u₁
    Memory.FramedTriple w s (rootOverwriteGenProg (fe, ⟨u₁.val, k.val, qv.1.val, qv.2.val⟩)) 274
      (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)) fun _ t =>
      Memory.WellFormed w t ∧
      t.frontier = s.frontier ∧
      rootForestPot fe t.mem = rootForestPot fe s.mem ∧
      RootStorageRep h fe (Function.update rootsTbl u₁ tbl') t.mem ∧
      (∀ off width,
        (off + width ≤ fe.forestBitOff ∨ fe.forestBitOff + rootForestBits fe ≤ off) →
        readBitsAt fe.streamBase off width w t.mem =
          readBitsAt fe.streamBase off width w s.mem) := by
  intro tbl'
  dsimp only [tbl']
  obtain ⟨vals, hcore, hq_tbl⟩ := hrep
  rcases hv.w_eq with rfl
  have hu : u₁.val < fe.numRoots := hcore.fe_eq ▸ u₁.isLt
  have hk : k.val < 2 ^ fe.fpBits := hcore.fe_eq ▸ k.isLt
  have hq_lt : qv.1.val < 2 ^ fe.quot1Bits := congrArg RootForestEnv.quot1Bits hcore.fe_eq ▸
    qv.1.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two _)
  have hv_lt : qv.2.val < V := qv.2.isLt.trans_eq (canonicalSchedule_valBound h)
  obtain ⟨hv_se, hbrep⟩ := rootSlice_btree_ready hv hcore hu
  obtain ⟨res_lk, t_lk, hlk_res, hlk_st, hlk_eq, _, hlk_post⟩ :=
    (btreeLookupGenProg_framedTriple hv_se hbrep hk).exists_eq
  dsimp only [rootOverwriteGenProg, mkRootSliceEnvGenProg, mkRootPoolEnvGenProg]
  rw [pure_bind]
  refine (hlk_eq.seq (c₂ := 12) (Set.empty_subset _) ?_).mono (by omega) fun _ _ h => h
  rw [hlk_res, hlk_st, hlk_post.1]
  rcases hmap : rootMapOf fe s.mem u₁.val k.val with _ | idx
  · rw [hmap] at hlk_post
    rw [hlk_post.2, ite_eq_right (by decide : (0 : ℕ) ≠ 1)]
    framed_triple
    rw [dite_eq_right ((mem_dom_iff_isSome_rootMapOf (hq_tbl u₁ k)).not.mpr
      (hmap ▸ Bool.false_ne_true)), Function.update_eq_self]
    exact ⟨hwf, rfl, rfl, ⟨vals, hcore, hq_tbl⟩, fun _ _ _ => rfl⟩
  · have hk_in : k ∈ (rootsTbl u₁).tableMeta.dom :=
      (mem_dom_iff_isSome_rootMapOf (hq_tbl u₁ k)).mpr (hmap ▸ rfl)
    rw [hmap] at hlk_post
    rw [hlk_post.2, ite_eq_left rfl, dite_eq_left hk_in]
    obtain ⟨hidx_cnt, _⟩ := (rootMapPrefix_eq_some_iff (hcore.key_inj u₁.val hu)).mp hmap
    have hidx_tc := hidx_cnt.trans_le (rootCount_le_tc hcore hu)
    obtain ⟨_, s1, _, hs1_st, hwq_eq, _, hwf1, hfr1, hq_self, hq_other, hdis1⟩ :=
      (writeRootQuot_framedTriple hv hwf hu hidx_tc hq_lt).exists_eq
    have hpool1 : RootPoolRep V (rootPoolEnv fe) (rootCountsOf fe s.mem) vals s1.mem :=
      rootPool_mem_congr hv.slabSize_ge hcore.pool fun _ _ h _ => hdis1 _ _ (Or.inr h)
    have hpwv := (poolWriteVal_framedTriple (hv.of_frontier hfr1.ge).pool hwf1
      (hv.frontier_le.trans hfr1.ge) hpool1 hu (lt_rootCountsOf hu hidx_cnt) hv_lt).wellFormed hwf1
    refine (hwq_eq.seq (c₂ := 8) Set.Subset.rfl ?_).mono (by omega) fun _ _ h => h
    rw [hs1_st, pure_bind]
    refine hpwv.mono le_rfl fun _ t ⟨⟨hfr2, hpool2, hdis2⟩, hwf2⟩ => ?_
    dsimp only [rootPoolEnv] at hdis2
    have hpre : ∀ off width, off + width ≤ rootQuotArrOff fe →
        readBitsAt fe.streamBase off width fe.w t.mem =
          readBitsAt fe.streamBase off width fe.w s.mem := fun off width hhi =>
      (hdis2 off width (Or.inl (by wram_omega))).trans (hdis1 off width (Or.inl hhi))
    have hq21 : ∀ u' < fe.numRoots, ∀ idx' < fe.tableCap1,
        readRootQuot fe t.mem u' idx' = readRootQuot fe s1.mem u' idx' := fun u' hu' idx' hidx' =>
      rootQuot_read_congr hu' hidx' fun off width _ _ => hdis2 off width (Or.inl (by wram_omega))
    refine ⟨hwf2, hfr2.trans hfr1, rootForestPot_eq_of_hdr_dir
        (fun off width _ hhi => hpre off width (by wram_omega))
        (fun off width hlo hhi =>
          (hdis2 off width (Or.inl hhi)).trans (hdis1 off width (Or.inr hlo))),
      rootOverwrite_hit_rep hcore hq_tbl u₁ k qv hk_in hmap hpre
        ((hq21 _ hu _ hidx_tc).trans hq_self)
        (fun u' hu' idx' hidx' hne =>
          (hq21 u' hu' idx' hidx').trans (hq_other u' hu' idx' hidx' hne))
        hpool2,
      fun _ _ hd => (hdis2 _ _ (hd.elim (fun _ => Or.inl (by wram_omega)) fun _ => Or.inr (by
          dsimp only [poolValBits, rootPoolEnv]
          wram_omega))).trans
        (hdis1 _ _ (hd.elim (fun _ => Or.inl (by wram_omega)) (fun _ => Or.inr (by wram_omega))))⟩

/-- Uniform parameter-free `Realizes .exact` certificate for `rootOverwriteGenProg`. -/
theorem realizes_rootOverwriteGen :
    Realizes .exact rootOverwriteGenProg encode encode RootOverwritePre (fun _ _ => 0) := by
  realize [realizes_mkRootSliceEnvGen, realizes_btreeLookupGen, realizes_writeRootQuotGen,
    realizes_mkRootPoolEnvGen, realizes_poolWriteValGen]
  all_goals
    rcases d with ⟨fe, args⟩
    obtain ⟨U, V, n, R, p_min, q_min, p_max, q_max, totalBits, vals, hreg, hv, hcore, hu, hk,
      hq_lt, hv_lt⟩ := h
    obtain ⟨_, _, _, _, _, _, _, _, hval_le⟩ := rootForestEnvValid_arith hv
    rcases hv.w_eq with rfl
    obtain ⟨hv_se, hbrep, hlk_st, hlk_res, hk_w, h1_w, hc_tc⟩ :=
      rootLookup_realize_facts hv hcore hu hk
    have hq_w : args.quot < 2 ^ fe.w :=
      hq_lt.trans_le (Nat.pow_le_pow_right Nat.two_pos hv.quot1Bits_le)
    have hv_w : args.val < 2 ^ fe.w :=
      (hv_lt.trans_le hval_le).trans_le (Nat.pow_le_pow_right Nat.two_pos hv.valBits_le)
    try rw [clientResult_mkRootSliceEnvGenProg] at *
    try rw [clientState_mkRootSliceEnvGenProg] at *
    try rw [clientResult_mkRootPoolEnvGenProg] at *
    try rw [clientState_mkRootPoolEnvGenProg] at *
    rw [hlk_st] at *
  all_goals first
    | assumption
    | omega
    | (rw [hlk_res]
       rcases rootMapOf fe s.mem args.rootIdx args.key with _ | _ <;> omega)
    | exact ⟨totalBits, V, hv, hu⟩
    | exact ⟨totalBits, fe.nSlice, rootMapOf fe s.mem args.rootIdx, hv_se, hbrep, hk⟩
    | (obtain ⟨idx, _, hres1, hidx_rc, hidx_tc⟩ :=
         rootLookup_realize_hit hcore hu hlk_res hc
       have hpool1 : RootPoolRep V (rootPoolEnv fe) (rootCountsOf fe s.mem) vals
           (writeBitsAt fe.streamBase (rootQuotSlotOff fe args.rootIdx idx) fe.quot1Bits fe.w
             s.mem args.quot) :=
         rootPool_mem_congr hv.slabSize_ge hcore.pool fun off width hlo _ =>
           readBitsAt_writeBitsAt_of_disjoint (Nat.lt_of_lt_of_le (by decide : 0 < 96) hv.w_ge)
             (Or.inl ((rootQuotSlotOff_lt_totalBits hv hu hidx_tc).2.trans hlo)) s.mem args.quot
       try rw [clientState_writeRootQuotGenProg] at *
       rw [hres1] at *
       first
       | omega
       | exact ⟨totalBits, V, hv, hu, hidx_tc, hq_lt⟩
       | exact ⟨totalBits, V, hv.of_frontier le_rfl⟩
       | exact ⟨totalBits, V, rootCountsOf fe s.mem, vals, hv.pool, hv.frontier_le, hpool1,
           hu, hidx_rc, hv_lt⟩)

/-! ## Section 4: Closed Non-Vacuity Witness -/

private theorem witnessRegime2 :
    ValidRegime (thresholdN 1 2 ^ 2) 2 (thresholdN 1 2) (2 ^ (thresholdLogN 1 2 - 2)) 1 1 2 1 := by
  have h4 := ValidRegime.four_le_thresholdLogN 1 2
  have htn := thresholdN_eq 1 2
  have hlog : thresholdLogN 1 2 ≤ Nat.log 2 (thresholdN 1 2) :=
    (Nat.le_log_iff_pow_le Nat.one_lt_two (htn ▸ (Nat.two_pow_pos _).ne')).mpr htn.symm.le
  have h410 : 4 ^ 10 ≤ thresholdLogN 1 2 := (by decide : 4 ^ 10 ≤ 2560000).trans
    ((Nat.le_mul_of_pos_right _ (by decide : 1 ≤ (max 1 1 + 2 + 4) ^ 4)).trans
      (poly_le_thresholdLogN 1 2))
  refine ⟨le_rfl, le_rfl, le_rfl, by decide, le_rfl, by rw [pow_one], ?_,
    Nat.two_pow_pos _, htn ▸ Nat.pow_le_pow_right Nat.two_pos (by omega), ?_⟩
  · rw [pow_one, htn]
    exact Nat.pow_le_pow_right (Nat.two_pow_pos _) (by decide : 2 ≤ 1 + 2)
  rw [htn, show (2 ^ thresholdLogN 1 2) ^ 10 = (2 ^ (thresholdLogN 1 2 - 2) * 2 ^ 2) ^ 10
    by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)], Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (h410.trans hlog)

private theorem zero_rootStorageRep {w totalBits : ℕ} {fe : RootForestEnv} {s : Memory.State}
    (hv : RootForestEnvValid w totalBits 2 fe s)
    (hfe : fe = canonicalRootForestEnv witnessRegime2 fe.w fe.streamBase fe.forestBitOff)
    (hs0 : s.mem = fun _ => 0) :
    RootStorageRep witnessRegime2 fe
      (fun _ => StorageTable.empty _ _ ((canonicalSchedule witnessRegime2).quotUniv_pos 1)
        (canonicalSchedule witnessRegime2).val_pos) s.mem := by
  have hmem0 : ∀ b o k w', readBitsAt b o k w' s.mem = 0 :=
    fun _ _ _ _ => hs0 ▸ readBitSlice_zero rfl rfl
  have hc0 : rootCountsOf fe s.mem = fun _ => 0 := by
    funext u
    simp only [rootCountsOf, hmem0, readRootCount, ite_self]
  have hK2 : 0 < 2 * (rootPoolEnv fe).slabSize :=
    Nat.mul_pos (by decide : 0 < 2) hv.slabSize_ge
  have hpool0 : RootPoolRep 2 (rootPoolEnv fe) (rootCountsOf fe s.mem) (fun _ _ => 0) s.mem := by
    rw [hc0]
    exact ⟨by simp only [sum_const_zero, Nat.zero_le],
      by simp only [readDirField, hmem0, Nat.zero_mul, Nat.add_zero, sum_const_zero],
      fun _ _ => ⟨Nat.zero_le _, by simp only [readDirField, hmem0, Nat.zero_mul, le_refl],
        by simpa only [readDirField, hmem0, Nat.zero_mul, Nat.sub_zero] using hK2,
        fun _ hk => absurd hk (Nat.not_lt_zero _)⟩,
      fun _ _ _ hj => absurd (by simpa only [readDirField, hmem0] using hj) (Nat.not_lt_zero _),
      fun _ hps => absurd (by simpa only [readDirField, hmem0] using hps) (Nat.not_lt_zero _),
      fun _ _ _ hord => absurd (by simpa only [readDirField, hmem0, Nat.zero_mul, Nat.sub_zero]
        using hord) (Nat.not_lt_zero _),
      fun _ hpt => absurd (by simpa only [readDirField, hmem0] using hpt) (Nat.not_lt_zero _)⟩
  have hrm0 : ∀ u k, rootMapOf fe s.mem u k = none := fun _ _ => by
    simp only [rootMapOf, rootMapPrefix, readRootCount, hmem0, List.range_zero, List.find?_nil]
  refine ⟨fun _ _ => 0,
    ⟨hfe, hpool0, fun _ _ => by simp only [readRootInsCount, hmem0, Nat.zero_le],
      fun _ _ _ hi => absurd (by simpa only [readRootCount, hmem0] using hi) (Nat.not_lt_zero _),
      fun _ _ _ hi _ _ =>
        absurd (by simpa only [readRootCount, hmem0] using hi) (Nat.not_lt_zero _),
      fun _ _ => Or.inl ⟨by simp only [extractBTreeSlice, hmem0], funext (hrm0 _)⟩⟩,
    fun _ _ => by simp only [StorageTable.query_empty, Option.map_none, hrm0]⟩

private example :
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
  have h4 := ValidRegime.four_le_thresholdLogN 1 2
  set totalBits := rootForestBits (canonicalRootForestEnv witnessRegime2 0 0 0) + 1
  set w := max (2 * thresholdLogN 1 2) (Nat.clog 2 totalBits + 2)
  set fe := canonicalRootForestEnv witnessRegime2 w 0 0
  have htot : totalBits ≤ 2 ^ w := (Nat.le_pow_clog Nat.one_lt_two totalBits).trans
    (Nat.pow_le_pow_right Nat.two_pos (le_trans (Nat.le_add_right _ 2) (le_max_right _ _)))
  have hfitU : thresholdN 1 2 ^ 2 ≤ 2 ^ w := by
    rw [thresholdN_eq 1 2, ← Nat.pow_mul, mul_comm]
    exact Nat.pow_le_pow_right Nat.two_pos (le_max_left _ _)
  let s : Memory.State := { mem := fun _ => 0, frontier := packedWords totalBits 1 w }
  have hv := canonicalRootForestEnv_valid witnessRegime2 (totalBits := totalBits) (streamBase := 0)
    (forestBitOff := 0) (s := s) hfitU (Nat.pow_le_pow_right Nat.two_pos (by omega : 1 ≤ w))
    (Nat.zero_add _ ▸ Nat.lt_succ_self _) htot (Nat.zero_add _).le
  have hwf : Memory.WellFormed w s := by
    have hwm : totalBits ≤ w * totalBits :=
      Nat.le_mul_of_pos_left _ (Nat.lt_of_lt_of_le (by decide : 0 < 96) hv.w_ge)
    have hdiv : (totalBits * 1 + w - 1) / w ≤ totalBits := by
      refine Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul ?_)
      rw [Nat.mul_succ w totalBits, Nat.mul_one]
      omega
    have h1 : totalBits ≤ 2 ^ Nat.clog 2 totalBits := Nat.le_pow_clog Nat.one_lt_two totalBits
    have h2 : 2 ^ Nat.clog 2 totalBits * 2 ^ 2 ≤ 2 ^ w :=
      Nat.pow_add 2 _ 2 ▸ Nat.pow_le_pow_right Nat.two_pos (le_max_right _ _)
    have : 1 ≤ 2 ^ Nat.clog 2 totalBits := Nat.two_pow_pos _
    refine ⟨?_, fun _ => Nat.two_pow_pos _⟩
    dsimp only [s, packedWords, Fits]
    omega
  have hrep := zero_rootStorageRep hv rfl rfl
  let u0 : Fin ((canonicalSchedule witnessRegime2).numNodes 1) :=
    ⟨0, (canonicalSchedule witnessRegime2).numNodes_pos 1⟩
  let k0 : Fin (2 ^ (canonicalSchedule witnessRegime2).idBits 1) := ⟨0, Nat.two_pow_pos _⟩
  let qv : Fin ((canonicalSchedule witnessRegime2).quotUniv 1) ×
      Fin (canonicalSchedule witnessRegime2).valBound :=
    (⟨0, (canonicalSchedule witnessRegime2).quotUniv_pos 1⟩, ⟨0, by
      rw [canonicalSchedule_valBound witnessRegime2]
      decide⟩)
  exact ⟨_, _, _, _, _, _, _, _, w, totalBits, witnessRegime2, s, by decide, hrep,
    hrep.count_eq_card_dom u0,
    (rootQueryGenProg_framedTriple hv hrep u0 k0).mono le_rfl fun res t ⟨ht, hres⟩ =>
      ⟨ht, by simpa only [StorageTable.query_empty] using hres⟩,
    (rootOverwriteGenProg_framedTriple hv hwf hrep u0 k0 qv).mono le_rfl
      fun _ t ⟨hwf', hfr', hpot', hrep', _⟩ => ⟨hwf', hfr', hpot', by
        simpa only [StorageTable.dom_empty, notMem_empty, dite_false,
          Function.update_eq_self] using hrep'⟩⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage

end
