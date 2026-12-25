/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Base
import CslibFrontier.Tactic.StrideOmega.Facts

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

* `RootStorage.rootHdr_read_congr`, `RootStorage.rootArr_read_congr`,
  `RootStorage.rootPool_mem_congr`, `RootStorage.rootMapPrefix_congr`,
  `RootStorage.rootMapPrefix_eq_some_iff`, `RootStorage.rootCountsOf_congr`,
  `RootStorage.rootForestPot_eq_of_hdr_dir`, `RootStorage.RootStorageRep.count_eq_card_dom`,
  `RootStorage.RootStorageRep.congr`: header/array/pool/count/potential/representation congruence,
  root-array lookup characterization, and active-count vs. `StorageTable` domain-cardinality
  equality.
* `RootStorage.rootQueryGenProg_framedTriple`, `RootStorage.realizes_rootQueryGen`: exact
  read-only lookup certificates (`cost ≤ 270`, `∅` frame).
* `RootStorage.rootOverwriteGenProg_framedTriple`, `RootStorage.realizes_rootOverwriteGen`:
  exact in-place payload overwrite certificates (`cost ≤ 274`, preserving `rootForestPot`,
  `RootStorageRep`, and disjoint bitstream reads).

## Implementation notes

* Exports `RootStorage.rootCount_le_tc`, `RootStorage.rootOff_le`, `RootStorage.RootLocalSlotPre`,
  `RootStorage.rootForestEnvValid_arith`, `RootStorage.rootForest_subterms_lt_pow`,
  `RootStorage.mkRootSliceEnvGenProg`, and `RootStorage.mkRootPoolEnvGenProg` (with
  `MkRootSliceEnvPre`, `MkRootPoolEnvPre`, `realizes_mkRootSliceEnvGen`,
  `realizes_mkRootPoolEnvGen`, and equation/`clientState`/`clientResult` lemmas) for reuse across
  sibling `RootStorage` modules.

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

/-- Offset ordering, total-width identity, and directory-field count bound (`2 + fe.numRoots ≤
rootPoolDirFieldsOf fe`) across the contiguous sections of `RootForestEnv` (header, slices, keys,
quotients, pool directory, and pool values). -/
theorem rootOff_le (fe : RootForestEnv) :
    fe.forestBitOff ≤ rootSlicesOff fe ∧
    rootSlicesOff fe ≤ rootKeyArrOff fe ∧
    rootKeyArrOff fe ≤ rootQuotArrOff fe ∧
    rootQuotArrOff fe ≤ rootPoolOff fe ∧
    rootPoolOff fe ≤ rootPoolValOff fe ∧
    rootPoolValOff fe + poolValBits (rootPoolEnv fe) = fe.forestBitOff + rootForestBits fe ∧
    rootHdrBits fe ≤ rootPoolValOff fe ∧
    fe.numRoots * oneSliceBits fe ≤ rootPoolValOff fe ∧
    fe.numRoots * fe.tableCap1 * fe.fpBits ≤ rootPoolValOff fe ∧
    rootPoolDirFieldsOf fe * fe.ptrBits ≤ rootPoolValOff fe ∧
    2 + fe.numRoots ≤ rootPoolDirFieldsOf fe := by
  dsimp only [rootPoolValOff, rootPoolOff, rootQuotArrOff, rootKeyArrOff, rootSlicesOff,
    rootHdrBits, rootForestBits, rootForestMetaBits, rootPoolDirFieldsOf, poolValBits, rootPoolEnv]
  omega

/-- A single header field `hidx < 2 * fe.numRoots` depends only on `readBitsAt` values inside
`[fe.forestBitOff, rootSlicesOff fe)`. -/
theorem rootHdr_read_congr {fe : RootForestEnv} {mem mem' : ℕ → ℕ} {hidx : ℕ}
    (hhidx : hidx < 2 * fe.numRoots)
    (hhdr : ∀ off width, fe.forestBitOff ≤ off → off + width ≤ rootSlicesOff fe →
      readBitsAt fe.streamBase off width fe.w mem' =
        readBitsAt fe.streamBase off width fe.w mem) :
    readBitsAt fe.streamBase (fe.forestBitOff + hidx * fe.ptrBits) fe.ptrBits fe.w mem' =
      readBitsAt fe.streamBase (fe.forestBitOff + hidx * fe.ptrBits) fe.ptrBits fe.w mem :=
  hhdr _ fe.ptrBits (Nat.le_add_right _ _)
    (Nat.add_assoc _ _ _ ▸ Nat.add_le_add_left (Cslib.Tactic.StrideOmega.mul_add_le_of_lt hhidx) _)

/-- A single `(u₁, idx)` slot in a flat `numRoots × tableCap1` array of `slotBits`-wide entries
depends only on `readBitsAt` values inside `[arrOff, arrOff + numRoots * tableCap1 * slotBits)`. -/
theorem rootArr_read_congr {fe : RootForestEnv} {mem mem' : ℕ → ℕ}
    {arrOff slotBits u₁ idx : ℕ} (hu : u₁ < fe.numRoots) (hidx : idx < fe.tableCap1)
    (hcongr : ∀ off width, arrOff ≤ off →
      off + width ≤ arrOff + fe.numRoots * fe.tableCap1 * slotBits →
      readBitsAt fe.streamBase off width fe.w mem' =
        readBitsAt fe.streamBase off width fe.w mem) :
    readBitsAt fe.streamBase (arrOff + (u₁ * fe.tableCap1 + idx) * slotBits) slotBits fe.w mem' =
      readBitsAt fe.streamBase
        (arrOff + (u₁ * fe.tableCap1 + idx) * slotBits) slotBits fe.w mem :=
  hcongr _ slotBits (Nat.le_add_right _ _) (Nat.add_assoc _ _ _ ▸ Nat.add_le_add_left
    (Cslib.Tactic.StrideOmega.mul_add_le_of_lt
      ((Nat.add_lt_add_left hidx _).trans_le (Cslib.Tactic.StrideOmega.mul_add_le_of_lt hu))) _)

private theorem lt_rootCountsOf {fe : RootForestEnv} {mem : ℕ → ℕ} {u idx : ℕ}
    (hu : u < fe.numRoots) (hidx : idx < readRootCount fe mem u) :
    idx < rootCountsOf fe mem u := by
  simpa only [rootCountsOf, ite_eq_left hu] using hidx

/-- Bitstream invariance at offsets `≥ rootPoolOff fe` preserves `RootPoolRep`. -/
theorem rootPool_mem_congr {V : ℕ} {fe : RootForestEnv} {counts : ℕ → ℕ}
    {vals : ℕ → ℕ → ℕ} {mem mem' : ℕ → ℕ}
    (hpool : RootPoolRep V (rootPoolEnv fe) counts vals mem)
    (heq : ∀ off width, rootPoolOff fe ≤ off →
      readBitsAt fe.streamBase off width fe.w mem' =
        readBitsAt fe.streamBase off width fe.w mem) :
    RootPoolRep V (rootPoolEnv fe) counts vals mem' :=
  hpool.congr (fun _ _ => heq _ _ (Nat.le_add_right _ _))
    (fun _ _ => heq _ _ ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))

/-- `rootCountsOf` depends only on `readBitsAt` values inside
`[fe.forestBitOff, rootSlicesOff fe)`. -/
theorem rootCountsOf_congr {fe : RootForestEnv} {mem mem' : ℕ → ℕ}
    (hhdr : ∀ off width, fe.forestBitOff ≤ off → off + width ≤ rootSlicesOff fe →
      readBitsAt fe.streamBase off width fe.w mem' =
        readBitsAt fe.streamBase off width fe.w mem) :
    rootCountsOf fe mem' = rootCountsOf fe mem :=
  funext fun u => by
    by_cases hu : u < fe.numRoots <;> simp only [rootCountsOf, hu, ↓reduceIte]
    exact rootHdr_read_congr (Nat.mul_lt_mul_of_pos_left hu Nat.two_pos) hhdr

/-- `rootForestPot` depends only on `readBitsAt` values in `[fe.forestBitOff, rootSlicesOff fe)`
and `[rootPoolOff fe, rootPoolValOff fe)`. -/
theorem rootForestPot_eq_of_hdr_dir {fe : RootForestEnv} {mem mem' : ℕ → ℕ}
    (hhdr : ∀ off width, fe.forestBitOff ≤ off → off + width ≤ rootSlicesOff fe →
      readBitsAt fe.streamBase off width fe.w mem' =
        readBitsAt fe.streamBase off width fe.w mem)
    (hdir : ∀ off width, rootPoolOff fe ≤ off → off + width ≤ rootPoolValOff fe →
      readBitsAt fe.streamBase off width fe.w mem' =
        readBitsAt fe.streamBase off width fe.w mem) :
    rootForestPot fe mem' = rootForestPot fe mem :=
  congrArg₂ (fun a b => 100 * a + 2500 * b)
    (rootCountsOf_congr hhdr ▸ Finset.sum_congr rfl fun _ hu => congrArg (rootSlabPot _ _) <|
      hdir _ _ (Nat.le_add_right _ _) (Nat.add_assoc _ _ _ ▸ Nat.add_le_add_left
        (Cslib.Tactic.StrideOmega.mul_add_le_of_lt
          ((Nat.add_lt_add_left (mem_range.mp hu) 2).trans_le
            (rootOff_le fe).2.2.2.2.2.2.2.2.2.2)) _))
    (Finset.sum_congr rfl fun _ hu =>
      rootHdr_read_congr (Nat.lt_of_succ_le (Nat.mul_le_mul_left 2 (mem_range.mp hu))) hhdr)

/-- `rootMapPrefix` depends only on `readRootKey` values at indices `< len`. -/
theorem rootMapPrefix_congr {fe : RootForestEnv} {mem mem' : ℕ → ℕ} {u₁ len : ℕ}
    (hkey : ∀ idx < len, readRootKey fe mem' u₁ idx = readRootKey fe mem u₁ idx) :
    rootMapPrefix fe mem' u₁ len = rootMapPrefix fe mem u₁ len :=
  funext fun _ => List.find?_congr rfl fun idx hmem => by rw [hkey idx (List.mem_range.mp hmem)]

/-- Characterization of `rootMapPrefix fe mem u₁ len k = some idx` under distinctness of active
keys `< len`. -/
theorem rootMapPrefix_eq_some_iff {fe : RootForestEnv} {mem : ℕ → ℕ} {u₁ len k idx : ℕ}
    (hinj : ∀ i < len, ∀ j < len,
      readRootKey fe mem u₁ i = readRootKey fe mem u₁ j → i = j) :
    rootMapPrefix fe mem u₁ len k = some idx ↔ idx < len ∧ readRootKey fe mem u₁ idx = k := by
  refine ⟨fun hf => ⟨List.mem_range.mp (List.mem_of_find?_eq_some hf),
      eq_of_beq (List.find?_some (p := fun i => readRootKey fe mem u₁ i == k) hf)⟩,
    fun ⟨hidx, hk⟩ => ?_⟩
  rcases hf : rootMapPrefix fe mem u₁ len k with _ | j
  · exact absurd (beq_iff_eq.mpr hk) (List.find?_eq_none.mp hf idx (List.mem_range.mpr hidx))
  · exact congrArg some <| hinj j (List.mem_range.mp (List.mem_of_find?_eq_some hf)) idx hidx <|
      (eq_of_beq (List.find?_some (p := fun i => readRootKey fe mem u₁ i == k) hf)).trans hk.symm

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
  rw [← Finset.card_range (readRootCount fe mem u₁.val)]
  refine Finset.card_bij
    (fun idx _ => ⟨readRootKey fe mem u₁.val idx,
      Nat.lt_of_lt_of_eq (readBitsAt_lt _ _ _ _ _)
        (congrArg (2 ^ ·) (congrArg RootForestEnv.fpBits hcore.fe_eq))⟩)
    (fun idx hi => (mem_dom_iff_isSome_rootMapOf (hq_eq u₁ _)).mpr <|
      (show rootMapOf fe mem u₁.val _ = some idx from
        (rootMapPrefix_eq_some_iff (hcore.key_inj _ hu)).mpr ⟨mem_range.mp hi, rfl⟩) ▸ rfl)
    (fun _ hi _ hj he => hcore.key_inj _ hu _ (mem_range.mp hi) _ (mem_range.mp hj)
      (congrArg Fin.val he)) fun k hk => ?_
  obtain ⟨idx, hs⟩ := Option.isSome_iff_exists.mp
    ((mem_dom_iff_isSome_rootMapOf (hq_eq u₁ k)).mp hk)
  obtain ⟨hi, he⟩ := (rootMapPrefix_eq_some_iff (hcore.key_inj _ hu)).mp hs
  exact ⟨idx, mem_range.mpr hi, Fin.ext he⟩

/-- `RootStorageRep` depends only on `readBitsAt` values inside
`[fe.forestBitOff, fe.forestBitOff + rootForestBits fe)`. -/
theorem RootStorageRep.congr {U V n R p_min q_min p_max q_max : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv}
    {rootsTbl :
      Fin ((canonicalSchedule h).numNodes 1) →
        StorageTable ((canonicalSchedule h).idBits 1) ((canonicalSchedule h).tableCap 1)
          ((canonicalSchedule h).quotUniv 1) (canonicalSchedule h).valBound}
    {mem mem' : ℕ → ℕ} (hrep : RootStorageRep h fe rootsTbl mem)
    (heq : ∀ off width, fe.forestBitOff ≤ off →
      off + width ≤ fe.forestBitOff + rootForestBits fe →
      readBitsAt fe.streamBase off width fe.w mem' =
        readBitsAt fe.streamBase off width fe.w mem) :
    RootStorageRep h fe rootsTbl mem' := by
  obtain ⟨vals, hcore, htbl⟩ := hrep
  obtain ⟨h01, h12, h23, h34, h45, h5e, _, _, _, _, _⟩ := rootOff_le fe
  have h5 := (Nat.le_add_right (rootPoolValOff fe) _).trans_eq h5e
  have h04 := h01.trans (h12.trans (h23.trans h34))
  have hsub {lo hi : ℕ} (hlo : fe.forestBitOff ≤ lo)
      (hhi : hi ≤ fe.forestBitOff + rootForestBits fe) (o wd : ℕ) (ha : lo ≤ o)
      (hb : o + wd ≤ hi) := heq o wd (hlo.trans ha) (hb.trans hhi)
  have hstep {b i m s : ℕ} (hi : i < m) : b + i * s + s ≤ b + m * s :=
    (Nat.add_assoc b _ _).le.trans
      (Nat.add_le_add_left (Cslib.Tactic.StrideOmega.mul_add_le_of_lt hi) b)
  have hhdr := hsub le_rfl (h12.trans (h23.trans (h34.trans (h45.trans h5))))
  have hcnt {u} (hu : u < fe.numRoots) : readRootCount fe mem' u = readRootCount fe mem u :=
    rootHdr_read_congr (hidx := 2 * u) (by omega) hhdr
  have hins {u} (hu : u < fe.numRoots) : readRootInsCount fe mem' u = readRootInsCount fe mem u :=
    rootHdr_read_congr (hidx := 2 * u + 1) (by omega) hhdr
  have hkey {u i} (hu : u < fe.numRoots) (hi : i < fe.tableCap1) :
      readRootKey fe mem' u i = readRootKey fe mem u i :=
    rootArr_read_congr hu hi (hsub (h01.trans h12) (h34.trans (h45.trans h5)))
  have hquot {u i} (hu : u < fe.numRoots) (hi : i < fe.tableCap1) :
      readRootQuot fe mem' u i = readRootQuot fe mem u i :=
    rootArr_read_congr hu hi (hsub (h01.trans (h12.trans h23)) (h45.trans h5))
  have hmap {u} (hu : u < fe.numRoots) : rootMapOf fe mem' u = rootMapOf fe mem u :=
    (congrArg (rootMapPrefix fe mem' u) (hcnt hu)).trans
      (rootMapPrefix_congr fun _ hi => hkey hu (hi.trans_le (rootCount_le_tc hcore hu)))
  have hK1 : 1 ≤ fe.slabSize := by
    rw [congrArg RootForestEnv.slabSize hcore.fe_eq]
    exact Nat.pow_pos (Nat.clog_pos Nat.one_lt_two (by omega))
  have hpool : RootPoolRep V (rootPoolEnv fe) (rootCountsOf fe mem') vals mem' := by
    rw [rootCountsOf_congr hhdr]
    exact hcore.pool.congr
      (fun _ hi => hsub h04 h5 _ _ (Nat.le_add_right _ _) (hstep (b := rootPoolOff fe)
        (s := fe.ptrBits) (Nat.lt_of_lt_of_eq hi (poolDirFields_rootPoolEnv hK1))))
      (fun _ hp => hsub (h04.trans h45) h5e.le _ _ (Nat.le_add_right _ _)
        (hstep (b := rootPoolValOff fe) (s := fe.valBits) hp))
  have htc {u i} (hu : u < fe.numRoots) (hi : i < readRootCount fe mem' u) :=
    And.intro (Nat.lt_of_lt_of_eq hi (hcnt hu))
      ((Nat.lt_of_lt_of_eq hi (hcnt hu)).trans_le (rootCount_le_tc hcore hu))
  refine ⟨vals, ⟨hcore.fe_eq, hpool,
    fun _ hu => le_of_eq_of_le (hins hu) (hcore.insCount_le _ hu),
    fun _ hu _ hi => lt_of_eq_of_lt (hquot hu (htc hu hi).2) (hcore.quot_lt _ hu _ (htc hu hi).1),
    fun _ hu _ hi _ hj hij => hcore.key_inj _ hu _ (htc hu hi).1 _ (htc hu hj).1
      ((hkey hu (htc hu hi).2).symm.trans (hij.trans (hkey hu (htc hu hj).2))),
    fun u hu => ?_⟩, fun u₁ k => ?_⟩
  · have hsl := extractBTreeSlice_congr (e := rootSliceEnv fe u) (nSlice := fe.nSlice)
      (mem := mem) (mem' := mem') fun _ _ ha hb =>
        hsub h01 (h23.trans (h34.trans (h45.trans h5))) _ _ ((Nat.le_add_right _ _).trans ha)
          (hb.trans (hstep (b := rootSlicesOff fe) (s := oneSliceBits fe) hu))
    rw [hins hu, hsl, hmap hu]
    exact hcore.slice_valid u hu
  · have hu : u₁.val < fe.numRoots := hcore.fe_eq ▸ u₁.isLt
    rw [htbl u₁ k, hmap hu]
    rcases hm : rootMapOf fe mem u₁.val k.val with _ | idx
    · rfl
    · have hi := ((rootMapPrefix_eq_some_iff (hcore.key_inj _ hu)).mp hm).1
      exact congrArg Option.some
        (Prod.ext (hquot hu (hi.trans_le (rootCount_le_tc hcore hu))).symm rfl)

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
  obtain ⟨_, _, _, _, _, hsum, _, hsl_pv, hk_pv, hdf_pv, _⟩ := rootOff_le fe
  have hfb := hv.forestEnd_lt_totalBits.trans_le hv.totalBits_le_pow
  have hpv : rootPoolValOff fe < 2 ^ fe.w := (Nat.le_add_right _ _).trans_lt (hsum ▸ hfb)
  have ht := Nat.mul_pos Nat.two_pos (Nat.lt_of_lt_of_le (by decide : 0 < 8) hv.tMin_ge)
  exact ⟨Nat.lt_two_pow_self,
    (Nat.le_mul_of_pos_left _ hv.numRoots_pos).trans_lt (hsl_pv.trans_lt hpv),
    (Nat.le_mul_of_pos_right _ hv.ptrBits_pos).trans_lt (hdf_pv.trans_lt hpv),
    (Nat.le_mul_of_pos_right _ hv.fpBits_pos).trans_lt (hk_pv.trans_lt hpv),
    hfb, Nat.pow_le_pow_right Nat.two_pos hv.ptrBits_le,
    Nat.pow_lt_pow_right Nat.one_lt_two <| (Nat.lt_add_of_pos_right Nat.two_pos).trans_le <|
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos Nat.two_pos ht)).trans hv.two_keysBits_le,
    Nat.pow_le_pow_right Nat.two_pos <| (Nat.le_mul_of_pos_left _ ht).trans hv.two_valsBits_lt.le,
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
  obtain ⟨_, _, _, _, _, hsum, hhdr_pv, _, _, _, _⟩ := rootOff_le fe
  have hpv : rootPoolValOff fe < 2 ^ fe.w := (Nat.le_add_right _ _).trans_lt (hsum ▸ hfb_lt)
  have h2tv : 2 * fe.tMin * fe.valLaneBits < 2 ^ fe.w := hv.two_valsBits_lt.trans hw_lt
  exact ⟨hpv, (Nat.le_mul_of_pos_right _ hv.ptrBits_pos).trans_lt (hhdr_pv.trans_lt hpv), hosb_lt,
    (Nat.le_mul_of_pos_left _ (Nat.lt_of_lt_of_le (by decide : 0 < 64) hv.nSlice_ge)).trans_lt
      ((Nat.le_add_left _ _).trans_lt hosb_lt), hv.nodeMetaBits_le.trans_lt hw_lt,
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ Nat.two_pos)).trans_lt
      (hv.two_keysBits_le.trans_lt hw_lt),
    h2tv, (Nat.le_mul_of_pos_right _ hv.valLaneBits_pos).trans_lt h2tv, hdf_lt, Nat.div_le_self _ _,
    (Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_mul_of_pos_left _ Nat.two_pos) (Nat.le_succ 1))
      hv.two_tableCap1_add_two_lt_pow).trans_le hptr_le,
    Nat.div_le_self _ _, ((Nat.lt_succ_self _).trans hv.poolCap_add_two_lt_pow).trans_le hptr_le,
    (Nat.le_mul_of_pos_left _ hv.numRoots_pos).trans_lt
      (((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans_lt hdf_lt),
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
    obtain ⟨_, _, hv, hu⟩ := h
    have hsub := rootForest_subterms_lt_pow hv
    have hmul := Nat.mul_le_mul_right (oneSliceBits d.1) hu.le
    rcases hv.w_eq with rfl
    dsimp only [oneSliceBits, rootSliceOff, rootSlicesOff, rootHdrBits, Fits] at *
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
    obtain ⟨_, _, hv⟩ := h
    have ha := (rootForestEnvValid_arith hv).2.2.2.1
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

private def rootQuotSlotOffProg : RootForestEnv × (ℕ × ℕ) → Memory.Prog ℕ
  | (fe, (u₁, idx)) => pure (rootQuotSlotOff fe u₁ idx)

private def readRootQuotGenProg : RootForestEnv × (ℕ × ℕ) → Memory.Prog ℕ
  | (fe, (u₁, idx)) => do
    let pos ← rootQuotSlotOffProg (fe, (u₁, idx))
    readBitsAtGenProg ⟨fe.streamBase, pos, fe.quot1Bits, fe.w⟩

private def writeRootQuotGenProg : RootForestEnv × (ℕ × (ℕ × ℕ)) → Memory.Prog Unit
  | (fe, (u₁, (idx, q))) => do
    let pos ← rootQuotSlotOffProg (fe, (u₁, idx))
    writeBitsAtGenProg (⟨fe.streamBase, pos, fe.quot1Bits, fe.w⟩, q)

/-- Admissibility domain for accessing slot `(u₁, idx)` (`u₁ < fe.numRoots`, `idx < fe.tableCap1`)
inside `RootForestEnv`. -/
@[expose] def RootLocalSlotPre (w : ℕ) (d : RootForestEnv × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  match d with
  | (fe, (u₁, idx)) =>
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
  have hle : rootQuotSlotOff fe u₁ idx + fe.quot1Bits ≤ rootPoolOff fe :=
    Nat.add_assoc _ _ _ ▸ Nat.add_le_add_left (Cslib.Tactic.StrideOmega.mul_add_le_of_lt
      ((Nat.add_lt_add_left hidx _).trans_le (Cslib.Tactic.StrideOmega.mul_add_le_of_lt hu))) _
  obtain ⟨_, _, _, _, hp_pv, hsum, _, _, _, _, _⟩ := rootOff_le fe
  exact ⟨(hle.trans (hp_pv.trans (Nat.le_add_right _ _))).trans_lt
    (hsum ▸ hv.forestEnd_lt_totalBits), hle⟩

private theorem realizes_rootQuotSlotOff :
    Realizes .exact rootQuotSlotOffProg encode encode RootLocalSlotPre (fun _ _ => 0) := by
  realize
  all_goals
    rcases d with ⟨fe, ⟨u₁, idx⟩⟩
    obtain ⟨_, _, hv, hu, hidx⟩ := h
    have ha := (rootForestEnvValid_arith hv).2.2.2.1
    have hsub := rootForest_subterms_lt_pow hv
    have hlin :=
      (Nat.add_lt_add_left hidx _).trans_le (Cslib.Tactic.StrideOmega.mul_add_le_of_lt hu)
    have hmul := Nat.mul_le_mul_right fe.quot1Bits hlin.le
    rcases hv.w_eq with rfl
    dsimp only [oneSliceBits, rootQuotSlotOff, rootQuotArrOff, rootKeyArrOff, rootSlicesOff,
      rootHdrBits, Fits] at *
    omega

private theorem realizes_readRootQuotGen :
    Realizes .exact readRootQuotGenProg encode encode RootLocalSlotPre (fun _ _ => 0) := by
  realize [realizes_rootQuotSlotOff, realizes_readBitsAtGen]
  · exact h
  · obtain ⟨t, _, hv, hu, hidx⟩ := h
    exact ⟨t, hv.w_eq.symm, Nat.lt_of_lt_of_le (by decide : 0 < 96) hv.w_ge, hv.quot1Bits_le,
      Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (rootQuotSlotOff_lt_totalBits hv hu hidx).1,
      hv.frontier_le⟩

private theorem realizes_writeRootQuotGen :
    Realizes .exact writeRootQuotGenProg encode encode WriteRootQuotPre (fun _ _ => 0) := by
  realize [realizes_rootQuotSlotOff, realizes_writeBitsAtGen]
  · exact match h with | ⟨t, V, hv, hu, hidx, _⟩ => ⟨t, V, hv, hu, hidx⟩
  · obtain ⟨t, _, hv, hu, hidx, _⟩ := h
    exact ⟨t, hv.w_eq.symm, Nat.lt_of_lt_of_le (by decide : 0 < 96) hv.w_ge, hv.quot1Bits_le,
      Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (rootQuotSlotOff_lt_totalBits hv hu hidx).1,
      hv.frontier_le⟩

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
  rcases hv.w_eq with rfl
  have hw_pos : 0 < fe.w := Nat.lt_of_lt_of_le (by decide : 0 < 96) hv.w_ge
  have hlt := rootQuotSlotOff_lt_totalBits hv hu hidx
  refine (writeBitsAtGenProg_framedTriple rfl hv.quot1Bits_le
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hlt.1) hwf hv.frontier_le).mono le_rfl
    fun _ t ht => ht ▸ ⟨hwf.writeBitsAt hv.quot1Bits_le q, rfl,
      readBitsAt_writeBitsAt_self _ _ _ _ _ hq, fun u' _ idx' hidx' hne => ?_,
      fun _ _ hd => readBitsAt_writeBitsAt_of_disjoint hw_pos
        (hd.elim (fun h => Or.inr (h.trans (Nat.le_add_right _ _)))
          (fun h => Or.inl (hlt.2.trans h))) _ _⟩
  refine readBitsAt_writeBitsAt_of_disjoint hw_pos ((lt_or_gt_of_ne ?_).imp
    (fun h => Nat.add_assoc _ _ _ ▸
      Nat.add_le_add_left (Cslib.Tactic.StrideOmega.mul_add_le_of_lt h) _)
    (fun h => Nat.add_assoc _ _ _ ▸
      Nat.add_le_add_left (Cslib.Tactic.StrideOmega.mul_add_le_of_lt h) _)) _ _
  rcases lt_trichotomy u' u₁ with hlt' | rfl | hgt'
  · exact (((Nat.add_lt_add_left hidx' _).trans_le
      (Cslib.Tactic.StrideOmega.mul_add_le_of_lt hlt')).trans_le (Nat.le_add_right _ _)).ne'
  · exact fun he => hne ⟨rfl, (Nat.add_left_cancel he).symm⟩
  · exact (((Nat.add_lt_add_left hidx _).trans_le
      (Cslib.Tactic.StrideOmega.mul_add_le_of_lt hgt')).trans_le (Nat.le_add_right _ _)).ne

private theorem rootSlice_btree_ready {U V n R p_min q_min p_max q_max w totalBits u₁ : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv}
    {vals : ℕ → ℕ → ℕ} {s : Memory.State}
    (hv : RootForestEnvValid w totalBits V fe s) (hcore : RootForestCoreRep h fe vals s.mem)
    (hu : u₁ < fe.numRoots) :
    BTreeEnvValid w totalBits fe.nSlice (rootSliceEnv fe u₁) s ∧
    BTreeSliceRep (rootSliceEnv fe u₁) fe.nSlice
      (extractBTreeSlice (rootSliceEnv fe u₁) fe.nSlice s.mem) (rootMapOf fe s.mem u₁) :=
  ⟨hv.slice hu, validRootSlice_toBTreeSliceRep u₁ hcore.fe_eq (hcore.insCount_le u₁ hu)
    (hcore.slice_valid u₁ hu)⟩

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
  rcases hv.w_eq with rfl
  have hu : u₁.val < fe.numRoots := hcore.fe_eq ▸ u₁.isLt
  obtain ⟨hv_se, hbrep⟩ := rootSlice_btree_ready hv hcore hu
  rw [rootQueryGenProg, mkRootSliceEnvGenProg_eq, pure_bind]
  refine (((btreeLookupGenProg_framedTriple hv_se hbrep (hcore.fe_eq ▸ k.isLt)).mono le_rfl
    fun _ t ⟨ht, hlk⟩ => ?_).bind (c₁ := 262) (c₂ := 8)).frame_mono (Set.empty_union _).subset
  rw [ht, hlk]
  have hq := hq_tbl u₁ k
  rcases hqt : (rootsTbl u₁).query k with _ | ⟨qf, vf⟩ <;>
    rcases hmap : rootMapOf fe s.mem u₁.val k.val with _ | idx <;> rw [hqt, hmap] at hq
  · exact (Memory.FramedTriple.pure ⟨rfl, rfl⟩).mono (Nat.zero_le 8) fun _ _ h => h
  · cases hq
  · cases hq
  · obtain ⟨hidx_cnt, _⟩ := (rootMapPrefix_eq_some_iff (hcore.key_inj _ hu)).mp hmap
    obtain ⟨hq_eq, hv_eq⟩ := Prod.mk.inj (Option.some.inj hq)
    simp only [↓reduceIte, readRootQuotGenProg, rootQuotSlotOffProg, pure_bind]
    refine (((readBitsAtGenProg_framedTriple rfl
        (Nat.lt_of_lt_of_le (by decide : 0 < 96) hv.w_ge)
        (Nat.lt_of_le_of_lt (Nat.le_add_right _ _)
          (rootQuotSlotOff_lt_totalBits hv hu (hidx_cnt.trans_le (rootCount_le_tc hcore hu))).1)
        hv.frontier_le).mono le_rfl fun _ _ ⟨hq', ht'⟩ => ?_).bind
      (c₁ := 2) (c₂ := 6)).frame_mono (Set.empty_union _).subset
    rw [ht', hq', mkRootPoolEnvGenProg_eq, pure_bind]
    exact (((poolReadVal_framedTriple hv.pool hv.frontier_le hcore.pool hu
      (lt_rootCountsOf hu hidx_cnt)).mono le_rfl fun _ _ ⟨hv', ht''⟩ =>
        Memory.FramedTriple.pure ⟨ht'',
          congrArg₂ (RootQueryResult.mk 1) hq_eq.symm (hv'.trans hv_eq.symm)⟩).bind
      (c₁ := 6) (c₂ := 0)).frame_mono (Set.empty_union _).subset

private theorem rootLookup_hit {U V n R p_min q_min p_max q_max w totalBits u₁ k : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv}
    {vals : ℕ → ℕ → ℕ} {s : Memory.State}
    (hv : RootForestEnvValid w totalBits V fe s) (hcore : RootForestCoreRep h fe vals s.mem)
    (hu : u₁ < fe.numRoots) (hk : k < 2 ^ fe.fpBits)
    (hc : ((Memory.spec 0).clientResult
      ((Memory.spec 0).clientState s (mkRootSliceEnvGenProg (fe, u₁)))
      (btreeLookupGenProg ((Memory.spec 0).clientResult s (mkRootSliceEnvGenProg (fe, u₁)), k))).1
      = 1) :
    ∃ idx,
      (Memory.spec 0).clientState ((Memory.spec 0).clientState s (mkRootSliceEnvGenProg (fe, u₁)))
        (btreeLookupGenProg ((Memory.spec 0).clientResult s (mkRootSliceEnvGenProg (fe, u₁)), k))
        = s ∧
      (Memory.spec 0).clientResult ((Memory.spec 0).clientState s (mkRootSliceEnvGenProg (fe, u₁)))
        (btreeLookupGenProg ((Memory.spec 0).clientResult s (mkRootSliceEnvGenProg (fe, u₁)), k))
        = (1, idx) ∧
      idx < rootCountsOf fe s.mem u₁ ∧ idx < fe.tableCap1 := by
  obtain ⟨hv_se, hbrep⟩ := rootSlice_btree_ready hv hcore hu
  have ⟨hst, hres⟩ := (btreeLookupGenProg_framedTriple hv_se hbrep hk).post
  rw [clientState_width] at hst
  rw [clientResult_width] at hres
  rcases hmap : rootMapOf fe s.mem u₁ k with _ | idx <;> rw [hmap] at hres
  · exact absurd ((congrArg Prod.fst hres).symm.trans hc) Nat.zero_ne_one
  · obtain ⟨hidx_cnt, _⟩ := (rootMapPrefix_eq_some_iff (hcore.key_inj u₁ hu)).mp hmap
    exact ⟨idx, hst, hres, lt_rootCountsOf hu hidx_cnt,
      hidx_cnt.trans_le (rootCount_le_tc hcore hu)⟩

/-- Uniform parameter-free `Realizes .exact` certificate for `rootQueryGenProg`. -/
theorem realizes_rootQueryGen :
    Realizes .exact rootQueryGenProg encode encode RootPointOpPre (fun _ _ => 0) := by
  realize [realizes_mkRootSliceEnvGen, realizes_btreeLookupGen, realizes_readRootQuotGen,
    realizes_mkRootPoolEnvGen, realizes_poolReadValGen]
  · exact match h with | ⟨_, V, _, _, _, _, _, _, t, _, _, hv, _, hu, _⟩ => ⟨t, V, hv, hu⟩
  · obtain ⟨_, _, _, _, _, _, _, _, t, _, _, hv, hcore, hu, hk⟩ := h
    exact ⟨t, d.1.nSlice, rootMapOf d.1 s.mem d.2.1, (rootSlice_btree_ready hv hcore hu).1,
      (rootSlice_btree_ready hv hcore hu).2, hk⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hv, _, _, _⟩ := h
    exact Nat.one_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 0 < 96) hv.w_ge).ne'
  · obtain ⟨_, V, _, _, _, _, _, _, t, _, _, hv, hcore, hu, hk⟩ := h
    obtain ⟨_, hst, hres, _, htc⟩ := rootLookup_hit hv hcore hu hk hc
    exact hst.symm ▸ hres.symm ▸ ⟨t, V, hv, hu, htc⟩
  · obtain ⟨_, V, _, _, _, _, _, _, t, _, _, hv, hcore, hu, hk⟩ := h
    obtain ⟨_, hst, _, _, _⟩ := rootLookup_hit hv hcore hu hk hc
    rw [hst, readRootQuotGenProg, rootQuotSlotOffProg, pure_bind, clientState_readBitsAtGenProg]
    exact ⟨t, V, hv⟩
  · obtain ⟨_, V, _, _, _, _, _, _, t, vals, _, hv, hcore, hu, hk⟩ := h
    obtain ⟨_, hst, hres, hrc, _⟩ := rootLookup_hit hv hcore hu hk hc
    rw [hst, hres, readRootQuotGenProg, rootQuotSlotOffProg, pure_bind,
      clientState_readBitsAtGenProg]
    exact ⟨t, V, rootCountsOf d.1 s.mem, vals, hv.pool, hv.frontier_le, hcore.pool, hu, hrc⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hv, _, _, _⟩ := h
    exact Nat.one_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 0 < 96) hv.w_ge).ne'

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
  obtain ⟨_, hs_k, hk_q, _⟩ := rootOff_le fe
  have hcnt2 : rootCountsOf fe mem₂ = rootCountsOf fe mem₀ :=
    rootCountsOf_congr fun _ _ _ hhi => hpre _ _ (hhi.trans (hs_k.trans hk_q))
  have hcnt_eq := fun u' (hu' : u' < fe.numRoots) =>
    show readRootCount fe mem₂ u' = readRootCount fe mem₀ u' by
      simpa only [rootCountsOf, ite_eq_left hu'] using congrFun hcnt2 u'
  have hins : ∀ u' < fe.numRoots, readRootInsCount fe mem₂ u' = readRootInsCount fe mem₀ u' :=
    fun _ hu' => rootHdr_read_congr (Nat.lt_of_succ_le (Nat.mul_le_mul_left 2 hu'))
      fun _ _ _ hhi => hpre _ _ (hhi.trans (hs_k.trans hk_q))
  have hkey_eq := fun u' (hu' : u' < fe.numRoots) i (hi : i < readRootCount fe mem₀ u') =>
    rootArr_read_congr hu' (hi.trans_le (rootCount_le_tc hcore hu')) fun _ _ _ => hpre _ _
  have hmap_eq : ∀ u' < fe.numRoots, rootMapOf fe mem₂ u' = rootMapOf fe mem₀ u' := fun u' hu' =>
    (congrArg (rootMapPrefix fe mem₂ u') (hcnt_eq u' hu')).trans
      (rootMapPrefix_congr (hkey_eq u' hu'))
  refine ⟨_, ⟨hcore.fe_eq, hcnt2 ▸ hpool2,
      fun u' hu' => (hins u' hu').symm ▸ hcore.insCount_le u' hu',
      fun u' hu' idx' hidx' =>
        if hs : u' = u₁.val ∧ idx' = idx then hs.1 ▸ hs.2 ▸ hq_self.symm ▸ qv.1.isLt
        else (hq_other _ hu' _
            ((hcnt_eq u' hu' ▸ hidx').trans_le (rootCount_le_tc hcore hu')) hs).symm ▸
          hcore.quot_lt u' hu' idx' (hcnt_eq u' hu' ▸ hidx'),
      fun u' hu' i hi j hj he =>
        hcore.key_inj u' hu' i (hcnt_eq u' hu' ▸ hi) j (hcnt_eq u' hu' ▸ hj) <|
          (hkey_eq u' hu' i (hcnt_eq u' hu' ▸ hi)).symm.trans <|
            he.trans (hkey_eq u' hu' j (hcnt_eq u' hu' ▸ hj)),
      fun u' hu' => hins u' hu' ▸
        (extractBTreeSlice_congr (e := rootSliceEnv fe u') (nSlice := fe.nSlice) fun _ _ _ hhi =>
          hpre _ _ <| (hhi.trans <| Nat.add_assoc (rootSlicesOff fe) _ (oneSliceBits fe) ▸
            Nat.add_le_add_left (Cslib.Tactic.StrideOmega.mul_add_le_of_lt hu') _).trans
              (Nat.le_add_right _ _)) ▸
        hmap_eq u' hu' ▸ hcore.slice_valid u' hu'⟩, fun u' k' => ?_⟩
  have hu' : u'.val < fe.numRoots := hcore.fe_eq ▸ u'.isLt
  rw [hmap_eq _ hu']
  rcases eq_or_ne u' u₁ with rfl | hu_ne
  · rw [Function.update_self, StorageTable.query_overwrite]
    rcases eq_or_ne k' k with rfl | hk_ne
    · simp only [Function.update_self, hmap, Option.map_some, hq_self]
    · rw [Function.update_of_ne hk_ne, hq_tbl u' k']
      rcases hm' : rootMapOf fe mem₀ u'.val k'.val with _ | idx'
      · rfl
      · obtain ⟨hi', hk'⟩ := (rootMapPrefix_eq_some_iff (hcore.key_inj _ hu)).mp hm'
        have hne : idx' ≠ idx := fun he => hk_ne <| Fin.ext <|
          hk'.symm.trans ((rootMapPrefix_eq_some_iff (hcore.key_inj _ hu)).mp (he ▸ hmap)).2
        simp only [Option.map_some, hq_other _ hu _ (hi'.trans_le (rootCount_le_tc hcore hu))
          (fun h => hne h.2), Function.update_self, Function.update_of_ne hne]
  · rw [Function.update_of_ne hu_ne, hq_tbl u' k']
    rcases hm' : rootMapOf fe mem₀ u'.val k'.val with _ | idx'
    · rfl
    · obtain ⟨hi', _⟩ := (rootMapPrefix_eq_some_iff (hcore.key_inj _ hu')).mp hm'
      simp only [Option.map_some, hq_other _ hu' _ (hi'.trans_le (rootCount_le_tc hcore hu'))
        (fun h => Fin.val_ne_of_ne hu_ne h.1), Function.update_of_ne (Fin.val_ne_of_ne hu_ne)]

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
  dsimp only
  obtain ⟨vals, hcore, hq_tbl⟩ := hrep
  rcases hv.w_eq with rfl
  have hu : u₁.val < fe.numRoots := hcore.fe_eq ▸ u₁.isLt
  obtain ⟨hv_se, hbrep⟩ := rootSlice_btree_ready hv hcore hu
  rw [rootOverwriteGenProg, mkRootSliceEnvGenProg_eq, pure_bind]
  refine (((btreeLookupGenProg_framedTriple hv_se hbrep (hcore.fe_eq ▸ k.isLt)).mono le_rfl
    fun _ t ⟨ht, hlk⟩ => ?_).bind (c₁ := 262) (c₂ := 12)).frame_mono (Set.empty_union _).subset
  rw [ht, hlk]
  rcases hmap : rootMapOf fe s.mem u₁.val k.val with _ | idx
  · rw [dite_eq_right ((mem_dom_iff_isSome_rootMapOf (hq_tbl u₁ k)).not.mpr
      (hmap ▸ Bool.false_ne_true)), Function.update_eq_self]
    exact ((Memory.FramedTriple.pure ⟨hwf, rfl, rfl, ⟨vals, hcore, hq_tbl⟩,
      fun _ _ _ => rfl⟩).mono (Nat.zero_le 12) fun _ _ h => h).frame_mono (Set.empty_subset _)
  · have hk_in : k ∈ (rootsTbl u₁).tableMeta.dom :=
      (mem_dom_iff_isSome_rootMapOf (hq_tbl u₁ k)).mpr (hmap ▸ rfl)
    obtain ⟨hidx_cnt, _⟩ := (rootMapPrefix_eq_some_iff (hcore.key_inj u₁.val hu)).mp hmap
    have hidx_tc := hidx_cnt.trans_le (rootCount_le_tc hcore hu)
    simp only [↓reduceIte]
    refine (((writeRootQuot_framedTriple hv hwf hu hidx_tc
      (congrArg RootForestEnv.quot1Bits hcore.fe_eq ▸
        qv.1.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two _))).mono le_rfl
      fun _ s1 ⟨hwf1, hfr1, hq_self, hq_other, hdis1⟩ => ?_).bind
      (c₁ := 4) (c₂ := 8)).frame_mono (Set.union_self _).subset
    rw [mkRootPoolEnvGenProg_eq, pure_bind]
    refine ((poolWriteVal_framedTriple (hv.of_frontier hfr1.ge).pool hwf1
      (hv.frontier_le.trans hfr1.ge)
      (rootPool_mem_congr hcore.pool fun _ _ h => hdis1 _ _ (Or.inr h)) hu
      (lt_rootCountsOf hu hidx_cnt) (qv.2.isLt.trans_eq (canonicalSchedule_valBound h))).wellFormed
      hwf1).mono le_rfl fun _ t ⟨⟨hfr2, hpool2, hdis2⟩, hwf2⟩ => ?_
    obtain ⟨hfo_s, hs_k, hk_q, hq_p, hp_pv, hsum, _, _, _, _, _⟩ := rootOff_le fe
    have hsl_q := hs_k.trans hk_q
    have hfo_q := hfo_s.trans hsl_q
    have hq_pv := hq_p.trans hp_pv
    have hfo_pv := hfo_q.trans hq_pv
    have hpre := fun off width (hhi : off + width ≤ rootQuotArrOff fe) =>
      (hdis2 off width (Or.inl (hhi.trans hq_pv))).trans (hdis1 off width (Or.inl hhi))
    have hq21 := fun u' (hu' : u' < fe.numRoots) idx' (hidx' : idx' < fe.tableCap1) =>
      rootArr_read_congr hu' hidx' fun _ _ _ hhi => hdis2 _ _ (Or.inl (hhi.trans hp_pv))
    rw [dite_eq_left hk_in]
    exact ⟨hwf2, hfr2.trans hfr1,
      rootForestPot_eq_of_hdr_dir (fun _ _ _ hhi => hpre _ _ (hhi.trans hsl_q))
        (fun _ _ hlo hhi => (hdis2 _ _ (Or.inl hhi)).trans (hdis1 _ _ (Or.inr hlo))),
      rootOverwrite_hit_rep hcore hq_tbl u₁ k qv hk_in hmap hpre
        ((hq21 _ hu _ hidx_tc).trans hq_self)
        (fun u' hu' idx' hidx' hne =>
          (hq21 u' hu' idx' hidx').trans (hq_other u' hu' idx' hidx' hne)) hpool2,
      fun _ _ hd => (hdis2 _ _ (hd.imp (·.trans hfo_pv) (hsum ▸ ·))).trans
        (hdis1 _ _ (hd.imp (·.trans hfo_q) fun h =>
          (hp_pv.trans (Nat.le_add_right _ _)).trans (hsum ▸ h)))⟩

/-- Uniform parameter-free `Realizes .exact` certificate for `rootOverwriteGenProg`. -/
theorem realizes_rootOverwriteGen :
    Realizes .exact rootOverwriteGenProg encode encode RootOverwritePre (fun _ _ => 0) := by
  realize [realizes_mkRootSliceEnvGen, realizes_btreeLookupGen, realizes_writeRootQuotGen,
    realizes_mkRootPoolEnvGen, realizes_poolWriteValGen]
  · exact match h with | ⟨_, V, _, _, _, _, _, _, t, _, _, hv, _, hu, _, _, _⟩ => ⟨t, V, hv, hu⟩
  · obtain ⟨_, _, _, _, _, _, _, _, t, _, _, hv, hcore, hu, hk, _, _⟩ := h
    exact ⟨t, d.1.nSlice, rootMapOf d.1 s.mem d.2.rootIdx, (rootSlice_btree_ready hv hcore hu).1,
      (rootSlice_btree_ready hv hcore hu).2, hk⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hv, _, _, _, _, _⟩ := h
    exact Nat.one_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 0 < 96) hv.w_ge).ne'
  · obtain ⟨_, V, _, _, _, _, _, _, t, _, _, hv, hcore, hu, hk, hq_lt, _⟩ := h
    obtain ⟨_, hst, hres, _, htc⟩ := rootLookup_hit hv hcore hu hk hc
    exact hst.symm ▸ hres.symm ▸ ⟨t, V, hv, hu, htc, hq_lt⟩
  · obtain ⟨_, V, _, _, _, _, _, _, t, _, _, hv, hcore, hu, hk, _, _⟩ := h
    obtain ⟨_, hst, _, _, _⟩ := rootLookup_hit hv hcore hu hk hc
    rw [hst, writeRootQuotGenProg, rootQuotSlotOffProg, pure_bind, clientState_writeBitsAtGenProg]
    exact ⟨t, V, hv.of_frontier le_rfl⟩
  · obtain ⟨_, V, _, _, _, _, _, _, t, vals, _, hv, hcore, hu, hk, _, hv_lt⟩ := h
    obtain ⟨_, hst, hres, hrc, htc⟩ := rootLookup_hit hv hcore hu hk hc
    rcases hv.w_eq with rfl
    rw [hst, hres, writeRootQuotGenProg, rootQuotSlotOffProg, pure_bind,
      clientState_writeBitsAtGenProg]
    exact ⟨t, V, rootCountsOf d.1 s.mem, vals, hv.pool, hv.frontier_le,
      rootPool_mem_congr hcore.pool fun _ _ hlo =>
        readBitsAt_writeBitsAt_of_disjoint (Nat.lt_of_lt_of_le (by decide : 0 < 96) hv.w_ge)
          (Or.inl ((rootQuotSlotOff_lt_totalBits hv hu htc).2.trans hlo)) s.mem d.2.quot,
      hu, hrc, hv_lt⟩

/-! ## Section 4: Closed Non-Vacuity Witness -/

private theorem witnessRegime2 :
    ValidRegime (thresholdN 1 2 ^ 2) 2 (thresholdN 1 2) (2 ^ (thresholdLogN 1 2 - 2)) 1 1 2 1 := by
  have h4 := ValidRegime.four_le_thresholdLogN 1 2
  have htn := thresholdN_eq 1 2
  have hlog : thresholdLogN 1 2 ≤ Nat.log 2 (thresholdN 1 2) :=
    (Nat.le_log_iff_pow_le Nat.one_lt_two (htn ▸ (Nat.two_pow_pos _).ne')).mpr htn.symm.le
  refine ⟨le_rfl, le_rfl, le_rfl, by decide, le_rfl, by rw [pow_one], ?_,
    Nat.two_pow_pos _, htn ▸ Nat.pow_le_pow_right Nat.two_pos (by omega), ?_⟩
  · rw [pow_one, htn]
    exact Nat.pow_le_pow_right (Nat.two_pow_pos _) (by decide : 2 ≤ 1 + 2)
  rw [show thresholdN 1 2 ^ 10 = (2 ^ (thresholdLogN 1 2 - 2)) ^ 10 * (2 ^ 2) ^ 10 by
    rw [htn, ← Nat.mul_pow, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]]
  exact Nat.mul_le_mul_left _ <| ((by decide : (2 ^ 2) ^ 10 ≤ 2560000).trans
    ((Nat.le_mul_of_pos_right _ (by decide : 1 ≤ (max 1 1 + 2 + 4) ^ 4)).trans
      (poly_le_thresholdLogN 1 2))).trans hlog

private theorem zero_rootStorageRep {w totalBits : ℕ} {fe : RootForestEnv} {s : Memory.State}
    (hv : RootForestEnvValid w totalBits 2 fe s)
    (hfe : fe = canonicalRootForestEnv witnessRegime2 fe.w fe.streamBase fe.forestBitOff)
    (hs0 : s.mem = fun _ => 0) :
    RootStorageRep witnessRegime2 fe
      (fun _ => StorageTable.empty _ _ ((canonicalSchedule witnessRegime2).quotUniv_pos 1)
        (canonicalSchedule witnessRegime2).val_pos) s.mem := by
  have hmem0 : ∀ b o k w', readBitsAt b o k w' s.mem = 0 :=
    fun _ _ _ _ => hs0 ▸ readBitSlice_zero rfl rfl
  have hnot0 : ∀ b o k w' x, ¬ x < readBitsAt b o k w' s.mem :=
    fun _ _ _ _ _ h => Nat.not_lt_zero _ (hmem0 _ _ _ _ ▸ h)
  have hc0 : rootCountsOf fe s.mem = fun _ => 0 :=
    funext fun _ => by simp only [rootCountsOf, readRootCount, hmem0, ite_self]
  have hrm0 : ∀ u k, rootMapOf fe s.mem u k = none := fun _ _ => by
    simp only [rootMapOf, rootMapPrefix, readRootCount, hmem0, List.range_zero, List.find?_nil]
  have hpool0 : RootPoolRep 2 (rootPoolEnv fe) (rootCountsOf fe s.mem) (fun _ _ => 0) s.mem := by
    rw [hc0]
    exact ⟨by simp only [sum_const_zero, Nat.zero_le],
      by simp only [readDirField, hmem0, Nat.zero_mul, Nat.add_zero, sum_const_zero],
      fun _ _ => ⟨Nat.zero_le _, by simp only [readDirField, hmem0, Nat.zero_mul, le_refl],
        by simpa only [readDirField, hmem0, Nat.zero_mul, Nat.sub_zero, rootPoolEnv] using
          Nat.mul_pos Nat.two_pos hv.slabSize_ge, fun _ hk => (Nat.not_lt_zero _ hk).elim⟩,
      fun _ _ _ hj => (hnot0 _ _ _ _ _ hj).elim, fun _ hps => (hnot0 _ _ _ _ _ hps).elim,
      fun _ _ _ hord => (Nat.not_lt_zero _ (by
        simpa only [readDirField, hmem0, Nat.zero_mul, Nat.sub_zero] using hord)).elim,
      fun _ hpt => (hnot0 _ _ _ _ _ hpt).elim⟩
  exact ⟨fun _ _ => 0, ⟨hfe, hpool0, fun _ _ => by simp only [readRootInsCount, hmem0, Nat.zero_le],
    fun _ _ _ hi => (hnot0 _ _ _ _ _ hi).elim, fun _ _ _ hi _ _ => (hnot0 _ _ _ _ _ hi).elim,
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
  set totalBits := rootForestBits (canonicalRootForestEnv witnessRegime2 0 0 0) + 1
  set w := max (2 * thresholdLogN 1 2) (Nat.clog 2 totalBits + 2)
  let s : Memory.State := { mem := fun _ => 0, frontier := packedWords totalBits 1 w }
  have hv := canonicalRootForestEnv_valid witnessRegime2 (totalBits := totalBits) (streamBase := 0)
    (forestBitOff := 0) (s := s)
    (by rw [thresholdN_eq 1 2, ← Nat.pow_mul, mul_comm]
        exact Nat.pow_le_pow_right Nat.two_pos (le_max_left _ _))
    (Nat.pow_le_pow_right Nat.two_pos
      (le_trans (by decide : 1 ≤ 2) ((Nat.le_add_left 2 _).trans (le_max_right _ _))))
    (Nat.zero_add _ ▸ Nat.lt_succ_self _)
    ((Nat.le_pow_clog Nat.one_lt_two totalBits).trans
      (Nat.pow_le_pow_right Nat.two_pos (le_trans (Nat.le_add_right _ 2) (le_max_right _ _))))
    (Nat.zero_add _).le
  have hw_pos : 0 < w := Nat.lt_of_lt_of_le (by decide : 0 < 96) hv.w_ge
  have h2 : 2 ^ Nat.clog 2 totalBits * 4 ≤ 2 ^ w :=
    Nat.pow_add 2 _ 2 ▸ Nat.pow_le_pow_right Nat.two_pos (le_max_right _ _)
  have hwf : Memory.WellFormed w s := by
    have hdiv : (totalBits * 1 + w - 1) / w ≤ totalBits := Nat.lt_succ_iff.mp <|
      Nat.div_lt_of_lt_mul <| Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.add_pos_right _ hw_pos)
        Nat.one_pos) (le_of_eq_of_le (congrArg (· + w) (Nat.mul_one totalBits))
          (Nat.mul_succ w totalBits ▸
            Nat.add_le_add_right (Nat.le_mul_of_pos_left totalBits hw_pos) w))
    have h1 := Nat.le_pow_clog Nat.one_lt_two totalBits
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
    (⟨0, (canonicalSchedule witnessRegime2).quotUniv_pos 1⟩,
      ⟨0, (canonicalSchedule_valBound witnessRegime2).symm ▸ Nat.two_pos⟩)
  exact ⟨_, _, _, _, _, _, _, _, w, totalBits, witnessRegime2, s, by decide, hrep,
    hrep.count_eq_card_dom u0,
    (rootQueryGenProg_framedTriple hv hrep u0 k0).mono le_rfl fun _ _ ⟨ht, hres⟩ =>
      ⟨ht, by simpa only [StorageTable.query_empty] using hres⟩,
    (rootOverwriteGenProg_framedTriple hv hwf hrep u0 k0 qv).mono le_rfl
      fun _ _ ⟨hwf', hfr', hpot', hrep', _⟩ => ⟨hwf', hfr', hpot', by
        simpa only [StorageTable.dom_empty, notMem_empty, dite_false,
          Function.update_eq_self] using hrep'⟩⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage

end
