/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Base
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.Insert
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Compact
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Init
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Query
import CslibFrontier.Tactic.StrideOmega.Facts

/-!
# Level-1 Root Storage Forest: Amortized Level-1 Insertion

Extends `CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Base`
toward `#5349` ([LiLiangYuZhou2024],
[arXiv:2310.20536v1, Sections 5.2, 5.3, and 5.6](https://arxiv.org/html/2310.20536v1#S5)) with
amortized `O(1)` (`cost ≤ 2362 * fe.tableCap1 + 46 * fe.slabSize + 2440`, amortized `5100`
against `rootForestPot`) level-1 root forest insertion:

* `RootStorage.RootInsertArgs`, `RootStorage.encRootInsertArgs`: `4`-word input encoding
  `(rootIdx, key, quot, val)`.
* `RootStorage.rootInsertGenProg`: parameter-free (`¬ReadsWidth`) level-1 insertion program that
  lazily compacts via `rootCompactIfFullGenProg`, writes `(key, quot)`, pushes `(count, val)` into
  the shared `RootPool`, inserts `(key, count)` into the root B+-tree slice, and increments both
  header counters via `writeRootHdrGenProg`.
* `RootStorage.rootInsertGenProg_framedTriple` and `RootStorage.realizes_rootInsertGen`:
  amortized `Memory.FramedTriple` and `Realizes .exact` certificates preserving `RootStorageRep`
  via `StorageTable.insert`.

## Implementation notes

* Reuses `RootStorage.rootCompactIfFullGenProg`, `RootStorage.readRootHdrGenProg`,
  `RootStorage.writeRootHdrGenProg`, `RootStorage.mkRootPoolEnvGenProg`,
  `RootStorage.mkRootSliceEnvGenProg`, and region-frame laws from `RootStorage.Init`,
  `RootStorage.Query`, and `RootStorage.Compact`.
* `RootInsertPre` drops redundant `Memory.WellFormed` and freshness hypotheses not needed by
  execution realization (`Realizes .exact` holds for any `key < 2 ^ fe.fpBits` and
  `quot < 2 ^ fe.quot1Bits`), while `rootInsertGenProg_framedTriple` proves `StorageTable.insert`
  preservation from `hk_fresh` and `qv.1.isLt`.

## Main definitions

* `RootStorage.RootInsertArgs`, `RootStorage.encRootInsertArgs`: `4`-word argument struct and
  `WordEncoding` instance.
* `RootStorage.rootInsertGenProg`, `RootStorage.RootInsertPre`: parameter-free level-1 insertion
  program and admissibility domain.

## Main results

* `RootStorage.realizes_rootInsertGen`: `Realizes .exact` certificate (`work = 0`) for
  `rootInsertGenProg`.
* `RootStorage.rootInsertPre_of_rep`: discharges `RootInsertPre` from `RootForestEnvValid`,
  `RootStorageRep`, and the per-root and shared-pool capacity bounds.
* `RootStorage.rootInsertGenProg_framedTriple`: amortized `Memory.FramedTriple` specification
  (`cost ≤ 2362 * fe.tableCap1 + 46 * fe.slabSize + 2440`, amortized `5100` against
  `rootForestPot`) updating `rootsTbl u₁` via `StorageTable.insert`.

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

/-! ## Section 1: Named I/O Encodings and Access Primitives -/

/-- Input arguments `(rootIdx, key, quot, val)` for `rootInsertGenProg`. -/
structure RootInsertArgs where
  /-- Target level-1 root index `u₁ < fe.numRoots`. -/
  rootIdx : ℕ
  /-- Root-local fingerprint key `k < 2 ^ fe.fpBits`. -/
  key : ℕ
  /-- Level-1 quotient `q < (canonicalSchedule h).quotUniv 1`. -/
  quot : ℕ
  /-- Payload value `v < V`. -/
  val : ℕ
  deriving DecidableEq

/-- Faithful `4`-word encoding of `RootInsertArgs`. -/
word_enc_structure encRootInsertArgs : RootInsertArgs where
  rootIdx : wordWords, key : wordWords, quot : wordWords, val : wordWords

instance : WordEncoding RootInsertArgs := ⟨4, encRootInsertArgs⟩

/-! ## Section 2: Amortized Level-1 Insertion (`rootInsertGenProg`) -/

/-- Parameter-free (`¬ReadsWidth`) level-1 root forest insertion program: lazily compacts root
`a.rootIdx` if full, stores `(a.key, a.quot, a.val)` in the dense arrays and shared `RootPool`,
inserts `(a.key, count)` into the root B+-tree slice, and increments both header counters. -/
def rootInsertGenProg : RootForestEnv × RootInsertArgs → Memory.Prog Unit
  | (fe, a) => do
    let insCnt1 ← rootCompactIfFullGenProg (fe, a.rootIdx)
    let count ← readRootHdrGenProg (fe, 2 * a.rootIdx)
    writeBitsAtGenProg (⟨fe.streamBase, rootKeySlotOff fe a.rootIdx count, fe.fpBits, fe.w⟩, a.key)
    writeBitsAtGenProg
      (⟨fe.streamBase, rootQuotSlotOff fe a.rootIdx count, fe.quot1Bits, fe.w⟩, a.quot)
    let pe ← mkRootPoolEnvGenProg fe
    poolPushBackGenProg (pe, (a.rootIdx, (count, a.val)))
    let se ← mkRootSliceEnvGenProg (fe, a.rootIdx)
    btreeInsertGenProg (se, (a.key, count))
    writeRootHdrGenProg (fe, (2 * a.rootIdx, count + 1))
    writeRootHdrGenProg (fe, (2 * a.rootIdx + 1, insCnt1 + 1))

/-- Admissibility domain for `rootInsertGenProg`. -/
@[expose] def RootInsertPre (w : ℕ) : RootForestEnv × RootInsertArgs → Memory.State → Prop
  | (fe, a), s =>
    ∃ U V n R p_min q_min p_max q_max totalBits vals,
      ∃ (h : ValidRegime U V n R p_min q_min p_max q_max),
        RootForestEnvValid w totalBits V fe s ∧
        RootForestCoreRep h fe vals s.mem ∧
        a.rootIdx < fe.numRoots ∧
        a.key < 2 ^ fe.fpBits ∧
        a.quot < 2 ^ fe.quot1Bits ∧
        a.val < V ∧
        readRootCount fe s.mem a.rootIdx < fe.tableCap1 ∧
        (∑ u ∈ range fe.numRoots, rootCountsOf fe s.mem u) + 1 ≤ fe.poolCap

private theorem rootMapOf_insert_eq {fe : RootForestEnv} {mem1 mem6 : ℕ → ℕ} {u₁ k : ℕ}
    (hrc6 : readRootCount fe mem6 u₁ = readRootCount fe mem1 u₁ + 1)
    (hkey_old : ∀ i < readRootCount fe mem1 u₁,
      readRootKey fe mem6 u₁ i = readRootKey fe mem1 u₁ i)
    (hkey_new : readRootKey fe mem6 u₁ (readRootCount fe mem1 u₁) = k)
    (hnone : rootMapOf fe mem1 u₁ k = none) :
    rootMapOf fe mem6 u₁ =
      Function.update (rootMapOf fe mem1 u₁) k (some (readRootCount fe mem1 u₁)) :=
  funext fun k' => by
    dsimp only [rootMapOf, rootMapPrefix]
    rw [hrc6, List.range_succ, List.find?_append, List.find?_cons, List.find?_nil,
      show (List.range _).find? (fun i => readRootKey fe mem6 u₁ i == k') =
        (List.range _).find? (fun i => readRootKey fe mem1 u₁ i == k') from
        congrFun (rootMapPrefix_congr hkey_old) k', hkey_new]
    rcases eq_or_ne k' k with rfl | hne
    · rw [Function.update_self, show (List.range _).find? _ = none from hnone,
        Option.none_or, beq_self_eq_true]
    · simp only [Function.update_of_ne hne, beq_false_of_ne hne.symm, Option.or_none, rootMapPrefix]

private theorem rootCompact_counts_eq {U V n R p_min q_min p_max q_max : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv}
    {vals : ℕ → ℕ → ℕ} {mem mem1 : ℕ → ℕ}
    (hcore : RootForestCoreRep h fe vals mem) (hcore1 : RootForestCoreRep h fe vals mem1)
    (hmap1 : ∀ u < fe.numRoots, rootMapOf fe mem1 u = rootMapOf fe mem u) :
    rootCountsOf fe mem1 = rootCountsOf fe mem :=
  have hle : ∀ {m₁ m₂ : ℕ → ℕ}, RootForestCoreRep h fe vals m₁ → RootForestCoreRep h fe vals m₂ →
      ∀ u < fe.numRoots, rootMapOf fe m₁ u = rootMapOf fe m₂ u →
      readRootCount fe m₁ u ≤ readRootCount fe m₂ u := fun hc₁ hc₂ u hu hm =>
    le_of_not_gt fun hlt => lt_irrefl _ ((rootMapPrefix_eq_some_iff (hc₂.key_inj u hu)).mp
      ((congrFun hm.symm _).trans ((rootMapPrefix_eq_some_iff (hc₁.key_inj u hu)).mpr
        ⟨hlt, rfl⟩))).1
  funext fun u => by
    by_cases hu : u < fe.numRoots <;> simp only [rootCountsOf, hu, ↓reduceIte]
    exact le_antisymm (hle hcore1 hcore u hu (hmap1 u hu)) (hle hcore hcore1 u hu (hmap1 u hu).symm)

private theorem rootSlice_insert_ready {U V n R p_min q_min p_max q_max w totalBits u₁ k v : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv}
    {vals : ℕ → ℕ → ℕ} {s s1 : Memory.State} {sl : BTreeSlice}
    (hv : RootForestEnvValid w totalBits V fe s) (hcore1 : RootForestCoreRep h fe vals s1.mem)
    (hu : u₁ < fe.numRoots) (hk : k < 2 ^ fe.fpBits) (hv_lt : v < fe.tableCap1)
    (hsl : sl = extractBTreeSlice (rootSliceEnv fe u₁) fe.nSlice s1.mem) :
    max sl.alloc 1 + hMaxBTree + 2 ≤ fe.nSlice ∧
    fe.nSlice < 2 * (rootSliceEnv fe u₁).tMin ^ (hMaxBTree - 1) ∧
    BTreeSliceRep (rootSliceEnv fe u₁) fe.nSlice sl (rootMapOf fe s1.mem u₁) ∧
    ValidRootSlice (canonicalSchedule h) (readRootInsCount fe s1.mem u₁ + 1)
      (btreeInsert (rootSliceEnv fe u₁).fpBits (rootSliceEnv fe u₁).valLaneBits
        (rootSliceEnv fe u₁).tMin sl k v)
      (Function.update (rootMapOf fe s1.mem u₁) k (some v)) := by
  have hfe := hcore1.fe_eq
  have hfp : fe.fpBits = rootBTreeFpBits (canonicalSchedule h) := congrArg RootForestEnv.fpBits hfe
  have hvl : fe.valLaneBits = rootBTreeValLaneBits (canonicalSchedule h) :=
    congrArg RootForestEnv.valLaneBits hfe
  have htm : fe.tMin = rootBTreeTMin (canonicalSchedule h) := congrArg RootForestEnv.tMin hfe
  have hns : fe.nSlice = rootBTreeNSlice (canonicalSchedule h) := congrArg RootForestEnv.nSlice hfe
  have hins := congrArg RootForestEnv.tableCap1 hfe ▸ hcore1.insCount_le u₁ hu
  have hsv := hcore1.slice_valid u₁ hu
  have _ := hns.symm ▸ (hsv.alloc_and_height_lt h hins).1
  have _ := hv.nSlice_ge
  have hse : rootSliceEnv fe u₁ =
      rootBTreeEnv (canonicalSchedule h) fe.w fe.streamBase (rootSliceOff fe u₁) := by
    simp only [rootSliceEnv, rootBTreeEnv, rootBTreeNodeMetaBits, rootBTreeFpBits, hfp, hvl, htm]
  have hbrep := (hsv.toBTreeSliceRep (w := fe.w) (streamBase := fe.streamBase)
    (sliceBitOff := rootSliceOff fe u₁) h hins).2
  rw [← hse, ← hns] at hbrep
  obtain ⟨-, -, -, -, -, _, -, -, hns_lt, hvl_pow, -, -, -⟩ :=
    canonical_rootBTree_bounds (w := U) h Nat.lt_two_pow_self.le
  have hvalid := (hsv.insert_spec h hins (hfp ▸ hk)
    (hvl ▸ hv_lt.trans (Nat.lt_of_succ_lt hv.tableCap1_add_one_lt_pow))).2
  rw [← hfp, ← hvl, ← htm] at hvalid
  exact ⟨hsl ▸ by omega, hfe ▸ hMaxBTree_eq ▸ hns_lt.trans hvl_pow, hsl ▸ hbrep, hsl ▸ hvalid⟩

private theorem rootInsert_s2_facts {U V n R p_min q_min p_max q_max w totalBits : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv} {a : RootInsertArgs}
    {vals : ℕ → ℕ → ℕ} {s s1 : Memory.State} (hv : RootForestEnvValid w totalBits V fe s)
    (hv1 : RootForestEnvValid w totalBits V fe s1)
    (hcore : RootForestCoreRep h fe vals s.mem) (hcore1 : RootForestCoreRep h fe vals s1.mem)
    (hu : a.rootIdx < fe.numRoots) (hk : a.key < 2 ^ fe.fpBits)
    (hq_bits : a.quot < 2 ^ fe.quot1Bits) (hv_lt : a.val < V)
    (hc_lt : readRootCount fe s.mem a.rootIdx < fe.tableCap1)
    (hpool_cap : (∑ u ∈ range fe.numRoots, rootCountsOf fe s.mem u) + 1 ≤ fe.poolCap)
    (hmap1 : ∀ u < fe.numRoots, rootMapOf fe s1.mem u = rootMapOf fe s.mem u)
    (hpot1 : rootPoolPot (rootPoolEnv fe) (rootCountsOf fe s1.mem) s1.mem =
      rootPoolPot (rootPoolEnv fe) (rootCountsOf fe s.mem) s.mem) :
    let count := readRootCount fe s.mem a.rootIdx
    let m1 := writeBitsAt fe.streamBase (rootKeySlotOff fe a.rootIdx count) fe.fpBits w s1.mem a.key
    let s2 : Memory.State :=
      ⟨writeBitsAt fe.streamBase (rootQuotSlotOff fe a.rootIdx count) fe.quot1Bits w m1 a.quot,
        s1.frontier⟩
    readRootKey fe s2.mem a.rootIdx count = a.key ∧
    readRootQuot fe s2.mem a.rootIdx count = a.quot ∧
    (∀ u < fe.numRoots, ∀ i < fe.tableCap1, (u ≠ a.rootIdx ∨ i ≠ count) →
      readRootKey fe s2.mem u i = readRootKey fe s1.mem u i ∧
      readRootQuot fe s2.mem u i = readRootQuot fe s1.mem u i) ∧
    (∀ off width, (off + width ≤ rootKeyArrOff fe ∨ rootPoolOff fe ≤ off) →
      readBitsAt fe.streamBase off width w s2.mem = readBitsAt fe.streamBase off width w s1.mem) ∧
    rootCountsOf fe s2.mem = rootCountsOf fe s.mem ∧
    (∀ u < fe.numRoots, readRootInsCount fe s2.mem u = readRootInsCount fe s1.mem u) ∧
    (∀ u < fe.numRoots,
      extractBTreeSlice (rootSliceEnv fe u) fe.nSlice s2.mem =
        extractBTreeSlice (rootSliceEnv fe u) fe.nSlice s1.mem) ∧
    RootPoolRep V (rootPoolEnv fe) (rootCountsOf fe s.mem) vals s2.mem ∧
    rootPoolPot (rootPoolEnv fe) (rootCountsOf fe s.mem) s2.mem =
      rootPoolPot (rootPoolEnv fe) (rootCountsOf fe s.mem) s.mem ∧
    PoolPushBackPre w (rootPoolEnv fe, (a.rootIdx, (count, a.val))) s2 := by
  intro count m1 s2
  obtain ⟨hkey2, hquot2, hdisj2, hkq2_oth⟩ :=
    writeRootKeyQuot_congr hv1.w_eq (hv1.w_eq ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 95) hv1.w_ge)
      hu hc_lt hk hq_bits
  have hcnt1 := rootCompact_counts_eq hcore hcore1 hmap1
  obtain ⟨hcnt2_1, hhdr2, hsl2, hpool2, hpot2⟩ := rootKeyQuot_frame (V := V) hv.w_eq hdisj2
  have hpool2' := hpool2 _ _ (hcnt1 ▸ hcore1.pool)
  exact ⟨hkey2, hquot2, hkq2_oth, hdisj2, hcnt2_1.trans hcnt1, fun u hu' => (hhdr2 u hu').2, hsl2,
    hpool2', (hpot2 _).trans (hcnt1 ▸ hpot1),
    ⟨totalBits, V, rootCountsOf fe s.mem, vals, hv1.pool, hv1.frontier_le,
      rootPoolPtrBounds_of_valid hv1, hpool2', hu,
      by rw [rootCountsOf, ite_eq_left hu], hc_lt, hpool_cap, hv_lt⟩⟩

private def rootInsertPrepProg (fe : RootForestEnv) (a : RootInsertArgs) :
    Memory.Prog (ℕ × ℕ) := do
  let insCnt1 ← rootCompactIfFullGenProg (fe, a.rootIdx)
  let count ← readRootHdrGenProg (fe, 2 * a.rootIdx)
  writeBitsAtGenProg (⟨fe.streamBase, rootKeySlotOff fe a.rootIdx count, fe.fpBits, fe.w⟩, a.key)
  writeBitsAtGenProg
    (⟨fe.streamBase, rootQuotSlotOff fe a.rootIdx count, fe.quot1Bits, fe.w⟩, a.quot)
  let pe ← mkRootPoolEnvGenProg fe
  poolPushBackGenProg (pe, (a.rootIdx, (count, a.val)))
  pure (insCnt1, count)

private theorem rootInsertPrep_framedTriple {U V n R p_min q_min p_max q_max w totalBits : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv} {a : RootInsertArgs}
    {vals : ℕ → ℕ → ℕ} {s : Memory.State} (hv : RootForestEnvValid w totalBits V fe s)
    (hwf : Memory.WellFormed w s) (hcore : RootForestCoreRep h fe vals s.mem)
    (hu : a.rootIdx < fe.numRoots) (hk : a.key < 2 ^ fe.fpBits)
    (hq_bits : a.quot < 2 ^ fe.quot1Bits) (hv_lt : a.val < V)
    (hc_lt : readRootCount fe s.mem a.rootIdx < fe.tableCap1)
    (hpool_cap : (∑ u ∈ range fe.numRoots, rootCountsOf fe s.mem u) + 1 ≤ fe.poolCap) :
    let count := readRootCount fe s.mem a.rootIdx
    let counts' := Function.update (rootCountsOf fe s.mem) a.rootIdx (count + 1)
    let vals' := Function.update vals a.rootIdx (Function.update (vals a.rootIdx) count a.val)
    Memory.FramedTriple w s (rootInsertPrepProg fe a)
      (2362 * fe.tableCap1 + 46 * fe.slabSize + 72)
      (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w))
      fun p t =>
        p.2 = count ∧ Memory.WellFormed w t ∧ t.frontier = s.frontier ∧
        p.1 < 2 * fe.tableCap1 ∧
        memoryCost (rootInsertPrepProg fe a) s +
            100 * rootPoolPot (rootPoolEnv fe) counts' t.mem +
            2500 * ∑ u ∈ range fe.numRoots, readRootInsCount fe t.mem u ≤
          rootForestPot fe s.mem + 214 ∧
        rootCountsOf fe t.mem = rootCountsOf fe s.mem ∧
        readRootInsCount fe t.mem a.rootIdx = p.1 ∧
        (∀ u < fe.numRoots, u ≠ a.rootIdx →
          readRootInsCount fe t.mem u = readRootInsCount fe s.mem u) ∧
        readRootKey fe t.mem a.rootIdx count = a.key ∧
        readRootQuot fe t.mem a.rootIdx count = a.quot ∧
        (∀ u < fe.numRoots, ∀ i < fe.tableCap1, (u ≠ a.rootIdx ∨ i ≠ count) →
          readRootKey fe t.mem u i = readRootKey fe s.mem u i ∧
          readRootQuot fe t.mem u i = readRootQuot fe s.mem u i) ∧
        RootPoolRep V (rootPoolEnv fe) counts' vals' t.mem ∧
        (∀ u < fe.numRoots, u ≠ a.rootIdx →
          ValidRootSlice (canonicalSchedule h) (readRootInsCount fe s.mem u)
            (extractBTreeSlice (rootSliceEnv fe u) fe.nSlice t.mem) (rootMapOf fe s.mem u)) ∧
        max (extractBTreeSlice (rootSliceEnv fe a.rootIdx) fe.nSlice t.mem).alloc 1 +
          hMaxBTree + 2 ≤ fe.nSlice ∧
        fe.nSlice < 2 * (rootSliceEnv fe a.rootIdx).tMin ^ (hMaxBTree - 1) ∧
        BTreeSliceRep (rootSliceEnv fe a.rootIdx) fe.nSlice
          (extractBTreeSlice (rootSliceEnv fe a.rootIdx) fe.nSlice t.mem)
          (rootMapOf fe s.mem a.rootIdx) ∧
        ValidRootSlice (canonicalSchedule h) (p.1 + 1)
          (btreeInsert (rootSliceEnv fe a.rootIdx).fpBits
            (rootSliceEnv fe a.rootIdx).valLaneBits (rootSliceEnv fe a.rootIdx).tMin
            (extractBTreeSlice (rootSliceEnv fe a.rootIdx) fe.nSlice t.mem) a.key count)
          (Function.update (rootMapOf fe s.mem a.rootIdx) a.key (some count)) ∧
        (∀ off width,
          (off + width ≤ fe.forestBitOff ∨ fe.forestBitOff + rootForestBits fe ≤ off) →
          readBitsAt fe.streamBase off width w t.mem =
            readBitsAt fe.streamBase off width w s.mem) := by
  intro count counts' vals'
  rcases hv.w_eq with rfl
  dsimp only [rootInsertPrepProg]
  refine (((framedTriple_with_realization (rootCompactIfFull_framedTriple hv hwf hcore hu)).mono
    le_rfl
    fun insCnt1 s1 ⟨hr1, hs1, hwf1, hfr1, hins1_eq, hins1_lt, hc1_bd, hcore1, hrc1_u,
      hins1_oth, hmap1, hkq1, hpot1, hdis1⟩ => ?_).bind_same
    (c₂ := 2 + (4 + (4 + (46 * fe.slabSize + 46 + 0))))).mono (by omega) fun _ _ h => h
  have hv1 := hv.of_frontier hfr1.ge
  have hft_r2 := readRootHdr_framedTriple hv1 (Nat.mul_lt_mul_of_pos_left hu Nat.two_pos)
  have _ := memoryCost_eq_totalCost fe.w _ _ ▸ hft_r2.cost_le
  have hr2_p := clientState_width fe.w _ _ ▸ clientResult_width fe.w _ _ ▸ hft_r2.post
  refine ((hft_r2.mono le_rfl fun r2 s1' ⟨hr2, hs2⟩ => ?_).bind
    (c₂ := 4 + (4 + (46 * fe.slabSize + 46 + 0)))).frame_mono (Set.empty_union _).subset
  rw [hr2.trans hrc1_u, hs2]
  obtain ⟨⟨_, hk_lt⟩, ⟨_, hq_lt⟩, _, _⟩ := rootKeyQuotSlot_bounds hv1 hu hc_lt
  have hfp_le : fe.fpBits ≤ fe.w := (Nat.le_add_right _ 8).trans hv.nodeMetaBits_le
  refine ((writeBitsAtGenProg_framedTriple (totalBits := totalBits) rfl hfp_le
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hk_lt) hwf1 hv1.frontier_le).mono le_rfl
    fun _ _ ht2k => ?_).bind_same (c₂ := 4 + (46 * fe.slabSize + 46 + 0))
  simp only [ht2k]
  refine ((writeBitsAtGenProg_framedTriple (totalBits := totalBits) rfl hv.quot1Bits_le
    (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hq_lt) (hwf1.writeBitsAt hfp_le a.key)
    hv1.frontier_le).mono le_rfl fun _ _ ht2q => ?_).bind_same (c₂ := 46 * fe.slabSize + 46 + 0)
  simp only [ht2q, mkRootPoolEnvGenProg_eq, pure_bind]
  obtain ⟨hkey2, hquot2, hkq2_oth, hdisj2, hcnt2, hins2, hsl2, hpool2, hpot2, _⟩ :=
    rootInsert_s2_facts hv hv1 hcore hcore1 hu hk hq_bits hv_lt hc_lt hpool_cap hmap1 hpot1
  refine ((poolPushBack_framedTriple hv1.pool
    ((hwf1.writeBitsAt hfp_le a.key).writeBitsAt hv.quot1Bits_le a.quot) hv1.frontier_le
    (rootPoolPtrBounds_of_valid hv1) hpool2 hu (by rw [rootCountsOf, ite_eq_left hu]) hc_lt
    hpool_cap hv_lt).mono le_rfl fun _ s3 ⟨hfr3, hwf3, hcp3, hp3, hd3⟩ => ?_).bind_same (c₂ := 0)
  obtain ⟨hpf_cnt, hpf_hdr, hpf_sl, hpf_kq⟩ := pool_write_frame rfl fun _ _ h => hd3 _ _ (.inl h)
  have hpf_ins u hu' := (hpf_hdr u hu').2.trans (hins2 u hu')
  obtain ⟨hbi_hal, hns_cap, hbrep3, hvalid4⟩ :=
    rootSlice_insert_ready hv hcore1 hu hk hc_lt ((hpf_sl a.rootIdx hu).trans (hsl2 a.rootIdx hu))
  obtain ⟨hfs, hsk, hkq, hqp, hppv, hsum, _⟩ := rootOff_le fe
  refine Memory.FramedTriple.pure (c := 0) ⟨rfl, hwf3, hfr3.trans hfr1, hins1_lt, ?_,
    hpf_cnt.trans hcnt2, (hpf_ins a.rootIdx hu).trans hins1_eq,
    fun u hu' hne => (hpf_ins u hu').trans (hins1_oth u hu' hne),
    (hpf_kq _ hu _ hc_lt).1.trans hkey2, (hpf_kq _ hu _ hc_lt).2.trans hquot2,
    fun u hu' i hi' hne =>
      ⟨(hpf_kq u hu' i hi').1.trans ((hkq2_oth u hu' i hi' hne).1.trans (hkq1 u hu' i hi').1),
       (hpf_kq u hu' i hi').2.trans ((hkq2_oth u hu' i hi' hne).2.trans (hkq1 u hu' i hi').2)⟩,
    hp3, fun u hu' hne => ((hpf_sl u hu').trans (hsl2 u hu')).symm ▸ (hins1_oth u hu' hne).symm ▸
      (hmap1 u hu').symm ▸ hcore1.slice_valid u hu',
    hbi_hal, hns_cap, hmap1 a.rootIdx hu ▸ hbrep3, hins1_eq ▸ hmap1 a.rootIdx hu ▸ hvalid4,
    fun _ _ hd => (hd3 _ _ (hd.imp (·.trans (hfs.trans (hsk.trans (hkq.trans hqp))))
      fun h => Or.inr (hsum.symm ▸ h))).trans ((hdisj2 _ _ (hd.imp (·.trans (hfs.trans hsk))
        (hppv.trans ((Nat.le_add_right _ _).trans hsum.le)).trans)).trans (hdis1 _ _ hd))⟩
  simp only [memoryCost_bind', ← hs1, ← hr1, hr2_p.2, hr2_p.1.trans hrc1_u,
    memoryCost_writeBitsAtGenProg, clientState_writeBitsAtGenProg, memoryCost_pure,
    Finset.sum_congr rfl (g := fun u => readRootInsCount fe s1.mem u) fun u hu' =>
      hpf_ins u (mem_range.mp hu'), rootForestPot, counts', count] at hcp3 ⊢
  rw [hpot2] at hcp3
  omega

private theorem rootInsert_safe {w : ℕ} {fe : RootForestEnv} {a : RootInsertArgs}
    {s : Memory.State} (h : RootInsertPre w (fe, a) s) (hwf : Memory.WellFormed w s) :
    let s1 := (Memory.spec 0).clientState s (rootCompactIfFullGenProg (fe, a.rootIdx))
    let insCnt1 := (Memory.spec 0).clientResult s (rootCompactIfFullGenProg (fe, a.rootIdx))
    let cnt := (Memory.spec 0).clientResult s1 (readRootHdrGenProg (fe, 2 * a.rootIdx))
    let s1' := (Memory.spec 0).clientState s1 (readRootHdrGenProg (fe, 2 * a.rootIdx))
    let s2k := (Memory.spec 0).clientState s1' (writeBitsAtGenProg
      (⟨fe.streamBase, rootKeySlotOff fe a.rootIdx cnt, fe.fpBits, fe.w⟩, a.key))
    let s2 := (Memory.spec 0).clientState s2k (writeBitsAtGenProg
      (⟨fe.streamBase, rootQuotSlotOff fe a.rootIdx cnt, fe.quot1Bits, fe.w⟩, a.quot))
    let s3 := (Memory.spec 0).clientState s2
      (poolPushBackGenProg (rootPoolEnv fe, (a.rootIdx, (cnt, a.val))))
    let s4 := (Memory.spec 0).clientState s3
      (btreeInsertGenProg (rootSliceEnv fe a.rootIdx, (a.key, cnt)))
    let s5 := (Memory.spec 0).clientState s4 (writeRootHdrGenProg (fe, (2 * a.rootIdx, cnt + 1)))
    cnt = readRootCount fe s.mem a.rootIdx ∧ insCnt1 < 2 * fe.tableCap1 ∧
    RootCompactIfFullPre w (fe, a.rootIdx) s ∧ ReadRootHdrPre w (fe, 2 * a.rootIdx) s1 ∧
    BitAccessPre w ⟨fe.streamBase, rootKeySlotOff fe a.rootIdx cnt, fe.fpBits, fe.w⟩ s1' ∧
    BitAccessPre w ⟨fe.streamBase, rootQuotSlotOff fe a.rootIdx cnt, fe.quot1Bits, fe.w⟩ s2k ∧
    MkRootPoolEnvPre w fe s2 ∧
    PoolPushBackPre w (rootPoolEnv fe, (a.rootIdx, (cnt, a.val))) s2 ∧
    MkRootSliceEnvPre w (fe, a.rootIdx) s3 ∧
    BTreeInsertPre w (rootSliceEnv fe a.rootIdx, (a.key, cnt)) s3 ∧
    WriteRootHdrPre w (fe, (2 * a.rootIdx, cnt + 1)) s4 ∧
    WriteRootHdrPre w (fe, (2 * a.rootIdx + 1, insCnt1 + 1)) s5 := by
  obtain ⟨U, V, n, R, p1, q1, p2, q2, tb, vals, hreg, hv, hcore, hu, hk, hq_bits, hv_lt, hc_lt,
    hpool_cap⟩ := h
  rcases hv.w_eq with rfl
  obtain ⟨_, hfr1, _, hins1_lt, _, hcore1, _, _, hmap1, _, hpot1, _⟩ :=
    clientState_width fe.w _ _ ▸ clientResult_width fe.w _ _ ▸
      (rootCompactIfFull_framedTriple hv hwf hcore hu).post
  have hv1 := hv.of_frontier hfr1.ge
  obtain ⟨_, hr2⟩ := clientState_width fe.w _ _ ▸
    (readRootHdr_framedTriple (hidx := 2 * a.rootIdx) hv1 (by omega)).post
  obtain ⟨hcnt, hwf3, hfr3, _, _, _, _, _, _, _, _, _, _, hbi_hal, hns_cap, hbrep3, _, _⟩ :=
    clientState_width fe.w _ _ ▸ clientResult_width fe.w _ _ ▸
      (rootInsertPrep_framedTriple hv hwf hcore hu hk hq_bits hv_lt hc_lt hpool_cap).post
  simp only [rootInsertPrepProg, StateTransitionSpec.clientState_bind,
    StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_pure,
    StateTransitionSpec.clientResult_pure, clientState_mkRootPoolEnvGenProg,
    clientResult_mkRootPoolEnvGenProg] at hcnt hwf3 hfr3 hbi_hal hns_cap hbrep3
  have hv3 := hv.of_frontier hfr3.ge
  have hvl := hc_lt.trans (Nat.lt_of_succ_lt hv.tableCap1_add_one_lt_pow)
  have hbt := clientState_width fe.w _ _ ▸ (btreeInsertGenProg_framedTriple (hv3.slice hu) hwf3
    hbrep3 hbi_hal hns_cap hk (hcnt.symm ▸ hvl)).post
  have hv4 := hv3.of_frontier hbt.2.1.ge
  have htc := hv.two_tableCap1_add_two_lt_pow
  have hkq := rootKeyQuotSlot_bounds (hv1.of_frontier le_rfl) hu hc_lt
  refine ⟨hcnt, hins1_lt, ⟨U, V, n, R, p1, q1, p2, q2, tb, vals, hreg, hv, hcore, hu⟩,
    ⟨tb, V, hv1, by omega⟩, hr2.symm ▸ hcnt.symm ▸ hkq.2.2.1, ?_, ?_, ?_,
    ⟨tb, V, hv3, hu⟩, ⟨tb, fe.nSlice, rootMapOf fe s.mem a.rootIdx, hv3.slice hu,
      hbrep3, hbi_hal, hk, hcnt.symm ▸ hvl⟩, ⟨tb, V, hv4, by omega, by omega⟩,
    ⟨tb, V, hv4.of_frontier (by
      rw [← clientState_width fe.w (writeRootHdrGenProg _)]
      refine (writeRootHdr_framedTriple hv4 hbt.1 ?_ ?_).frontier_le <;> omega),
      by omega, by omega⟩⟩
  all_goals simp only [hr2, hcnt, clientState_writeBitsAtGenProg]
  · exact hkq.2.2.2
  · exact ⟨tb, V, hv1.of_frontier le_rfl⟩
  · exact (rootInsert_s2_facts hv hv1 hcore hcore1 hu hk hq_bits hv_lt hc_lt hpool_cap
      hmap1 hpot1).2.2.2.2.2.2.2.2.2

/-- Uniform parameter-free `Realizes .exact` certificate (`work = 0`) for `rootInsertGenProg`. -/
theorem realizes_rootInsertGen :
    Realizes .exact rootInsertGenProg encode encode RootInsertPre (fun _ _ => 0) := by
  realize [realizes_rootCompactIfFullGen, realizes_readRootHdrGen, realizes_writeBitsAtGen,
    realizes_mkRootPoolEnvGen, realizes_poolPushBackGen, realizes_mkRootSliceEnvGen,
    realizes_btreeInsertGen, realizes_writeRootHdrGen]
  all_goals
    rcases d with ⟨fe, a⟩
    simp only [clientState_mkRootPoolEnvGenProg, clientResult_mkRootPoolEnvGenProg,
      clientState_mkRootSliceEnvGenProg, clientResult_mkRootSliceEnvGenProg]
    obtain ⟨hcnt, hins1_lt, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := rootInsert_safe h hmem
    first
    | exact h1 | exact h2 | exact h3 | exact h4 | exact h5
    | exact h6 | exact h7 | exact h8 | exact h9 | exact h10
    | ( obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hv, _, hu, _, _, _, hc_lt, _⟩ := h
        have : _ ∧ _ ∧ _ ∧ _ ∧ _ := ⟨rootForestEnvValid_arith hv, rootForest_subterms_lt_pow hv,
          rootKeyQuotSlot_bounds hv hu hc_lt, hv.two_tableCap1_add_two_lt_pow, hv.totalBits_le_pow⟩
        have := (Nat.add_lt_add_left hc_lt _).trans_le
          (Cslib.Tactic.StrideOmega.mul_add_le_of_lt hu)
        rcases hv.w_eq with rfl
        dsimp only [Fits, oneSliceBits, rootKeySlotOff, rootQuotSlotOff] at *
        try rw [hcnt]
        omega )

private def rootInsertSuffixProg (fe : RootForestEnv) (a : RootInsertArgs)
    (insCnt1 count : ℕ) : Memory.Prog Unit := do
  btreeInsertGenProg (rootSliceEnv fe a.rootIdx, (a.key, count))
  writeRootHdrGenProg (fe, (2 * a.rootIdx, count + 1))
  writeRootHdrGenProg (fe, (2 * a.rootIdx + 1, insCnt1 + 1))

private theorem rootInsertGenProg_eq_prep_suffix (fe : RootForestEnv) (a : RootInsertArgs) :
    rootInsertGenProg (fe, a) =
      rootInsertPrepProg fe a >>= fun p => rootInsertSuffixProg fe a p.1 p.2 := by
  simp only [rootInsertGenProg, rootInsertPrepProg, rootInsertSuffixProg,
    mkRootSliceEnvGenProg_eq, pure_bind, bind_assoc]

attribute [irreducible] rootInsertGenProg

private theorem rootInsertSuffix_framedTriple {w totalBits V insCnt1 count : ℕ}
    {fe : RootForestEnv} {a : RootInsertArgs} {s3 : Memory.State} {mapFn : ℕ → Option ℕ}
    (hv3 : RootForestEnvValid w totalBits V fe s3) (hwf3 : Memory.WellFormed w s3)
    (hu : a.rootIdx < fe.numRoots) (hc_lt : count < fe.tableCap1)
    (hins1_lt : insCnt1 < 2 * fe.tableCap1) (hk : a.key < 2 ^ fe.fpBits)
    (hbrep3 : BTreeSliceRep (rootSliceEnv fe a.rootIdx) fe.nSlice
      (extractBTreeSlice (rootSliceEnv fe a.rootIdx) fe.nSlice s3.mem) mapFn)
    (hbi_hal : max (extractBTreeSlice (rootSliceEnv fe a.rootIdx) fe.nSlice s3.mem).alloc 1 +
      hMaxBTree + 2 ≤ fe.nSlice)
    (hns_cap : fe.nSlice < 2 * (rootSliceEnv fe a.rootIdx).tMin ^ (hMaxBTree - 1)) :
    Memory.FramedTriple w s3 (rootInsertSuffixProg fe a insCnt1 count) 2368
      (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)) fun () t =>
      Memory.WellFormed w t ∧ t.frontier = s3.frontier ∧
      readRootCount fe t.mem a.rootIdx = count + 1 ∧
      (∀ u < fe.numRoots, u ≠ a.rootIdx → readRootCount fe t.mem u = readRootCount fe s3.mem u) ∧
      readRootInsCount fe t.mem a.rootIdx = insCnt1 + 1 ∧
      (∀ u < fe.numRoots, u ≠ a.rootIdx →
        readRootInsCount fe t.mem u = readRootInsCount fe s3.mem u) ∧
      extractBTreeSlice (rootSliceEnv fe a.rootIdx) fe.nSlice t.mem =
        btreeInsert (rootSliceEnv fe a.rootIdx).fpBits (rootSliceEnv fe a.rootIdx).valLaneBits
          (rootSliceEnv fe a.rootIdx).tMin
          (extractBTreeSlice (rootSliceEnv fe a.rootIdx) fe.nSlice s3.mem) a.key count ∧
      (∀ u < fe.numRoots, u ≠ a.rootIdx →
        extractBTreeSlice (rootSliceEnv fe u) fe.nSlice t.mem =
          extractBTreeSlice (rootSliceEnv fe u) fe.nSlice s3.mem) ∧
      (∀ u < fe.numRoots, ∀ i < fe.tableCap1,
        readRootKey fe t.mem u i = readRootKey fe s3.mem u i ∧
        readRootQuot fe t.mem u i = readRootQuot fe s3.mem u i) ∧
      (∀ counts vals, RootPoolRep V (rootPoolEnv fe) counts vals s3.mem →
        RootPoolRep V (rootPoolEnv fe) counts vals t.mem) ∧
      (∀ counts, rootPoolPot (rootPoolEnv fe) counts t.mem =
        rootPoolPot (rootPoolEnv fe) counts s3.mem) ∧
      (∀ off width,
        (off + width ≤ fe.forestBitOff ∨ fe.forestBitOff + rootForestBits fe ≤ off) →
        readBitsAt fe.streamBase off width w t.mem =
          readBitsAt fe.streamBase off width w s3.mem) := by
  rcases hv3.w_eq with rfl
  dsimp only [rootInsertSuffixProg]
  have htc := (Nat.lt_succ_self _).trans hv3.two_tableCap1_add_two_lt_pow
  refine (((btreeInsertGenProg_framedTriple (hv3.slice hu) hwf3 hbrep3 hbi_hal hns_cap hk
    (hc_lt.trans (Nat.lt_of_succ_lt hv3.tableCap1_add_one_lt_pow))).frame_mono fun _ h => h).mono
    le_rfl fun _ s4 ⟨hwf4, hfr4, hsl4, _, hdis4, _⟩ => ?_).bind_same (c₂ := 8)
  have hsf4 := slice_write_frame (V := V) rfl hu hdis4
  have hv4 := hv3.of_frontier hfr4.ge
  refine ((writeRootHdr_framedTriple hv4 hwf4 (by omega)
    ((Nat.add_le_add_right (hc_lt.le.trans (Nat.le_mul_of_pos_left _ Nat.two_pos)) 1).trans_lt
      htc)).mono le_rfl fun _ s5 ⟨hwf5, hfr5, hrc5, hoth5, hdis5⟩ => ?_).bind_same (c₂ := 4)
  refine (writeRootHdr_framedTriple (hv4.of_frontier hfr5.ge) hwf5 (by omega)
    ((Nat.add_lt_add_right hins1_lt 1).trans htc)).mono le_rfl
    fun _ s6 ⟨hwf6, hfr6, hins6, hoth6, hdis6⟩ => ?_
  have h5 := hdr_write_frame (V := V) rfl fun _ _ h => hdis5 _ _ (Or.inr h)
  have h6 := hdr_write_frame (V := V) rfl fun _ _ h => hdis6 _ _ (Or.inr h)
  obtain ⟨_, hsk, hkq, hqp, hppv, hsum, _⟩ := rootOff_le fe
  let l := Nat.le_add_right
  have hk_end := hkq.trans (hqp.trans (hppv.trans ((l _ _).trans hsum.le)))
  have h4pf := rootPool_frame_of_ge (V := V) fun o k hlo => hdis4 o k (Or.inr
    ((Nat.add_assoc (rootSlicesOff fe) _ _ ▸ Nat.add_le_add_left
      (Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := oneSliceBits fe) hu)
      (rootSlicesOff fe)).trans (((l _ _).trans (l _ _)).trans hlo)))
  exact ⟨hwf6, hfr6.trans (hfr5.trans hfr4),
    (hoth6 (2 * a.rootIdx) (by omega) (by omega)).trans hrc5,
    fun u hu' hne => (hoth6 (2 * u) (by omega) (by omega)).trans
      ((hoth5 (2 * u) (by omega) (by omega)).trans (hsf4.2.1 u hu').1),
    hins6, fun u hu' hne => (hoth6 (2 * u + 1) (by omega) (by omega)).trans
      ((hoth5 (2 * u + 1) (by omega) (by omega)).trans (hsf4.2.1 u hu').2),
    ((h6.1 a.rootIdx hu).trans (h5.1 a.rootIdx hu)).trans hsl4,
    fun u hu' hne => ((h6.1 u hu').trans (h5.1 u hu')).trans (hsf4.2.2.2.2.1 u hu' hne),
    fun u hu' i hi' =>
      ⟨((h6.2.1 u hu' i).1.trans (h5.2.1 u hu' i).1).trans (hsf4.2.2.1 u hu' i hi').1,
       ((h6.2.1 u hu' i).2.trans (h5.2.1 u hu' i).2).trans (hsf4.2.2.1 u hu' i hi').2⟩,
    fun _ _ hp => h6.2.2.1 _ _ (h5.2.2.1 _ _ (h4pf.1 _ _ hp)),
    fun _ => (h6.2.2.2 _).trans ((h5.2.2.2 _).trans (h4pf.2 _)),
    fun _ _ hd => (hdis6 _ _ (hd.imp id (hsk.trans hk_end).trans)).trans
      ((hdis5 _ _ (hd.imp id (hsk.trans hk_end).trans)).trans
        (hdis4 _ _ (hd.imp (·.trans ((l _ _).trans (l _ _)))
          (((Nat.add_assoc (rootSlicesOff fe) _ _ ▸ Nat.add_le_add_left
            (Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := oneSliceBits fe) hu)
            (rootSlicesOff fe)).trans hk_end).trans ·))))⟩

private theorem rootInsert_post_rep {U V n R p_min q_min p_max q_max : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv}
    {rootsTbl :
      Fin ((canonicalSchedule h).numNodes 1) →
        StorageTable ((canonicalSchedule h).idBits 1) ((canonicalSchedule h).tableCap 1)
          ((canonicalSchedule h).quotUniv 1) (canonicalSchedule h).valBound}
    {vals : ℕ → ℕ → ℕ} {mem mem6 : ℕ → ℕ} {insCnt1 : ℕ}
    (hcore : RootForestCoreRep h fe vals mem)
    (hq_tbl : ∀ u₁ k, Option.map (fun p => (p.1.val, p.2.val)) ((rootsTbl u₁).query k) =
      Option.map (fun idx => (readRootQuot fe mem u₁.val idx, vals u₁.val idx))
        (rootMapOf fe mem u₁.val k.val))
    {u₁ : Fin ((canonicalSchedule h).numNodes 1)} {k : Fin (2 ^ (canonicalSchedule h).idBits 1)}
    {qv : Fin ((canonicalSchedule h).quotUniv 1) × Fin (canonicalSchedule h).valBound}
    {hcap_u : (rootsTbl u₁).tableMeta.dom.card < (canonicalSchedule h).tableCap 1}
    {hk_fresh : k ∉ (rootsTbl u₁).tableMeta.dom}
    (hu : u₁.val < fe.numRoots) (hc_lt : readRootCount fe mem u₁.val < fe.tableCap1)
    (hins1_lt : insCnt1 < 2 * fe.tableCap1) (hmap_none : rootMapOf fe mem u₁.val k.val = none)
    (hrc6_u : readRootCount fe mem6 u₁.val = readRootCount fe mem u₁.val + 1)
    (hrc6_oth : ∀ u < fe.numRoots, u ≠ u₁.val → readRootCount fe mem6 u = readRootCount fe mem u)
    (hins6_u : readRootInsCount fe mem6 u₁.val = insCnt1 + 1)
    (hins6_oth : ∀ u < fe.numRoots, u ≠ u₁.val →
      readRootInsCount fe mem6 u = readRootInsCount fe mem u)
    (hkey6_u : readRootKey fe mem6 u₁.val (readRootCount fe mem u₁.val) = k.val)
    (hquot6_u : readRootQuot fe mem6 u₁.val (readRootCount fe mem u₁.val) = qv.1.val)
    (hkq6_oth : ∀ u < fe.numRoots, ∀ i < fe.tableCap1,
      (u ≠ u₁.val ∨ i ≠ readRootCount fe mem u₁.val) →
      readRootKey fe mem6 u i = readRootKey fe mem u i ∧
      readRootQuot fe mem6 u i = readRootQuot fe mem u i)
    (hpool6 : RootPoolRep V (rootPoolEnv fe) (rootCountsOf fe mem6)
      (Function.update vals u₁.val
        (Function.update (vals u₁.val) (readRootCount fe mem u₁.val) qv.2.val)) mem6)
    (hsl6_u : ValidRootSlice (canonicalSchedule h) (insCnt1 + 1)
      (extractBTreeSlice (rootSliceEnv fe u₁.val) fe.nSlice mem6)
      (Function.update (rootMapOf fe mem u₁.val) k.val (some (readRootCount fe mem u₁.val))))
    (hsl6_oth : ∀ u < fe.numRoots, u ≠ u₁.val →
      ValidRootSlice (canonicalSchedule h) (readRootInsCount fe mem u)
        (extractBTreeSlice (rootSliceEnv fe u) fe.nSlice mem6) (rootMapOf fe mem u)) :
    RootStorageRep h fe (Function.update rootsTbl u₁ ((rootsTbl u₁).insert k qv hcap_u hk_fresh))
      mem6 := by
  let count := readRootCount fe mem u₁.val
  have hkq_i := fun i (hi : i < count) => hkq6_oth u₁.val hu i (hi.trans hc_lt) (Or.inr hi.ne)
  have hkq_o := fun u hu' hne i (hi : i < readRootCount fe mem u) =>
    hkq6_oth u hu' i (hi.trans_le (rootCount_le_tc hcore hu')) (Or.inl hne)
  have hmap6_u := rootMapOf_insert_eq hrc6_u (fun i hi => (hkq_i i hi).1) hkey6_u hmap_none
  have hmap6_oth : ∀ u < fe.numRoots, u ≠ u₁.val → rootMapOf fe mem6 u = rootMapOf fe mem u :=
    fun u hu' hne => (congrArg (rootMapPrefix fe mem6 u) (hrc6_oth u hu' hne)).trans
      (rootMapPrefix_congr fun i hi => (hkq_o u hu' hne i hi).1)
  have hne_none : ∀ i < count, readRootKey fe mem u₁.val i ≠ k.val := fun i hi heq =>
    absurd (beq_iff_eq.mpr heq) (List.find?_eq_none.mp hmap_none i (List.mem_range.mpr hi))
  refine ⟨Function.update vals u₁.val (Function.update (vals u₁.val) count qv.2.val),
    ⟨hcore.fe_eq, hpool6,
      fun u hu' => (eq_or_ne u u₁.val).elim (· ▸ hins6_u.symm ▸ hins1_lt)
        fun hne => (hins6_oth u hu' hne).symm ▸ hcore.insCount_le u hu',
      fun u hu' i hi => (eq_or_ne u u₁.val).elim
        (fun e => by
          subst e
          rcases Nat.lt_succ_iff_lt_or_eq.mp (hrc6_u ▸ hi) with hi' | rfl
          · exact (hkq_i i hi').2.symm ▸ hcore.quot_lt u₁.val hu i hi'
          · exact hquot6_u.symm ▸ qv.1.isLt)
        fun hne => (hkq_o u hu' hne i (hrc6_oth u hu' hne ▸ hi)).2.symm ▸
          hcore.quot_lt u hu' i (hrc6_oth u hu' hne ▸ hi),
      fun u hu' i hi j hj heq => (eq_or_ne u u₁.val).elim
        (fun e => by
          subst e
          rcases Nat.lt_succ_iff_lt_or_eq.mp (hrc6_u ▸ hi) with hi' | rfl <;>
            rcases Nat.lt_succ_iff_lt_or_eq.mp (hrc6_u ▸ hj) with hj' | rfl
          · exact hcore.key_inj u₁.val hu i hi' j hj'
              ((hkq_i i hi').1.symm.trans (heq.trans (hkq_i j hj').1))
          · exact absurd ((hkq_i i hi').1.symm.trans (heq.trans hkey6_u)) (hne_none i hi')
          · exact absurd ((hkq_i j hj').1.symm.trans (heq.symm.trans hkey6_u)) (hne_none j hj')
          · rfl)
        fun hne => hcore.key_inj u hu' i (hrc6_oth u hu' hne ▸ hi) j (hrc6_oth u hu' hne ▸ hj)
          ((hkq_o u hu' hne i (hrc6_oth u hu' hne ▸ hi)).1.symm.trans
            (heq.trans (hkq_o u hu' hne j (hrc6_oth u hu' hne ▸ hj)).1)),
      fun u hu' => (eq_or_ne u u₁.val).elim (· ▸ hins6_u.symm ▸ hmap6_u.symm ▸ hsl6_u)
        fun hne => (hins6_oth u hu' hne).symm ▸ (hmap6_oth u hu' hne).symm ▸ hsl6_oth u hu' hne⟩,
    fun u' k' => ?_⟩
  rcases eq_or_ne u' u₁ with rfl | hne_u
  · rw [Function.update_self, StorageTable.query_insert, hmap6_u]
    rcases eq_or_ne k' k with rfl | hne_k
    · simp only [count, Function.update_self, Option.map_some, hquot6_u]
    · rw [Function.update_of_ne hne_k, Function.update_of_ne (Fin.val_ne_of_ne hne_k), hq_tbl u' k']
      rcases hm' : rootMapOf fe mem u'.val k'.val with _ | idx
      · rfl
      · have hidx := ((rootMapPrefix_eq_some_iff (hcore.key_inj u'.val hu)).mp hm').1
        simp only [count, Option.map_some, (hkq_i idx hidx).2, Function.update_self,
          Function.update_of_ne hidx.ne]
  · have hu' : u'.val < fe.numRoots := hcore.fe_eq ▸ u'.isLt
    have hne_uv := Fin.val_ne_of_ne hne_u
    rw [Function.update_of_ne hne_u, hmap6_oth u'.val hu' hne_uv, hq_tbl u' k']
    rcases hm' : rootMapOf fe mem u'.val k'.val with _ | idx
    · rfl
    · have hidx := ((rootMapPrefix_eq_some_iff (hcore.key_inj u'.val hu')).mp hm').1
      simp only [Option.map_some, (hkq_o u'.val hu' hne_uv idx hidx).2,
        Function.update_of_ne hne_uv]

/-- Discharge `RootInsertPre` from `RootForestEnvValid`, `RootStorageRep`, and the per-root and
shared-pool capacity bounds (without requiring `Memory.WellFormed` or key freshness). -/
theorem rootInsertPre_of_rep {U V n R p_min q_min p_max q_max w totalBits : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv}
    {rootsTbl :
      Fin ((canonicalSchedule h).numNodes 1) →
        StorageTable ((canonicalSchedule h).idBits 1) ((canonicalSchedule h).tableCap 1)
          ((canonicalSchedule h).quotUniv 1) (canonicalSchedule h).valBound}
    {s : Memory.State} (hv : RootForestEnvValid w totalBits V fe s)
    (hrep : RootStorageRep h fe rootsTbl s.mem)
    (u₁ : Fin ((canonicalSchedule h).numNodes 1))
    (k : Fin (2 ^ (canonicalSchedule h).idBits 1))
    (qv : Fin ((canonicalSchedule h).quotUniv 1) × Fin (canonicalSchedule h).valBound)
    (hcap_u : (rootsTbl u₁).tableMeta.dom.card < (canonicalSchedule h).tableCap 1)
    (hcap_pool :
      (∑ u : Fin ((canonicalSchedule h).numNodes 1), (rootsTbl u).tableMeta.dom.card) + 1 ≤
        (canonicalSchedule h).rootValPoolCap) :
    RootInsertPre w (fe, ⟨u₁.val, k.val, qv.1.val, qv.2.val⟩) s := by
  have hcnt_all := hrep.count_eq_card_dom
  obtain ⟨vals, hcore, _⟩ := hrep
  have hfe := hcore.fe_eq
  have hnr := congrArg RootForestEnv.numRoots hfe
  refine ⟨U, V, n, R, p_min, q_min, p_max, q_max, totalBits, vals, h, hv, hcore,
    hnr.symm ▸ u₁.isLt, (congrArg (2 ^ RootForestEnv.fpBits ·) hfe).symm ▸ k.isLt,
    (congrArg (2 ^ RootForestEnv.quot1Bits ·) hfe).symm ▸
      qv.1.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two _),
    qv.2.isLt.trans_eq (canonicalSchedule_valBound h),
    (congrArg RootForestEnv.tableCap1 hfe).symm ▸ hcnt_all u₁ ▸ hcap_u, ?_⟩
  rw [congrArg RootForestEnv.poolCap hfe, hnr, ← Fin.sum_univ_eq_sum_range,
    Finset.sum_congr rfl fun u _ => by
      rw [rootCountsOf, ite_eq_left (hnr.symm ▸ u.isLt), hcnt_all u]]
  exact hcap_pool

/-- `Memory.FramedTriple` specification for `rootInsertGenProg`
(`cost ≤ 2362 * fe.tableCap1 + 46 * fe.slabSize + 2440`, amortized
`memoryCost prog s + rootForestPot fe t.mem ≤ rootForestPot fe s.mem + 5100`), inserting `(k, qv)`
into `rootsTbl u₁` via `StorageTable.insert` while preserving `Memory.WellFormed`, `frontier`,
`RootStorageRep`, and disjoint bitstream bits. -/
theorem rootInsertGenProg_framedTriple {U V n R p_min q_min p_max q_max w totalBits : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv}
    {rootsTbl :
      Fin ((canonicalSchedule h).numNodes 1) →
        StorageTable ((canonicalSchedule h).idBits 1) ((canonicalSchedule h).tableCap 1)
          ((canonicalSchedule h).quotUniv 1) (canonicalSchedule h).valBound}
    {s : Memory.State} (hv : RootForestEnvValid w totalBits V fe s)
    (hwf : Memory.WellFormed w s) (hrep : RootStorageRep h fe rootsTbl s.mem)
    (u₁ : Fin ((canonicalSchedule h).numNodes 1))
    (k : Fin (2 ^ (canonicalSchedule h).idBits 1))
    (qv : Fin ((canonicalSchedule h).quotUniv 1) × Fin (canonicalSchedule h).valBound)
    (hcap_u : (rootsTbl u₁).tableMeta.dom.card < (canonicalSchedule h).tableCap 1)
    (hk_fresh : k ∉ (rootsTbl u₁).tableMeta.dom)
    (hcap_pool :
      (∑ u : Fin ((canonicalSchedule h).numNodes 1), (rootsTbl u).tableMeta.dom.card) + 1 ≤
        (canonicalSchedule h).rootValPoolCap) :
    let prog := rootInsertGenProg (fe, ⟨u₁.val, k.val, qv.1.val, qv.2.val⟩)
    let tbl' := (rootsTbl u₁).insert k qv hcap_u hk_fresh
    Memory.FramedTriple w s prog (2362 * fe.tableCap1 + 46 * fe.slabSize + 2440)
      (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)) fun _ t =>
      Memory.WellFormed w t ∧ t.frontier = s.frontier ∧
      memoryCost prog s + rootForestPot fe t.mem ≤ rootForestPot fe s.mem + 5100 ∧
      RootStorageRep h fe (Function.update rootsTbl u₁ tbl') t.mem ∧
      (∀ off width,
        (off + width ≤ fe.forestBitOff ∨ fe.forestBitOff + rootForestBits fe ≤ off) →
        readBitsAt fe.streamBase off width w t.mem =
          readBitsAt fe.streamBase off width w s.mem) := by
  intro prog tbl'
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hu, hk, hq_bits, _, hc_lt, hpool_le⟩ :=
    rootInsertPre_of_rep hv hrep u₁ k qv hcap_u hcap_pool
  obtain ⟨vals, hcore, hq_tbl⟩ := hrep
  dsimp only [prog]
  rw [rootInsertGenProg_eq_prep_suffix]
  refine (((framedTriple_with_realization
    (rootInsertPrep_framedTriple (a := ⟨u₁.val, k.val, qv.1.val, qv.2.val⟩)
    hv hwf hcore hu hk hq_bits (qv.2.isLt.trans_eq (canonicalSchedule_valBound h)) hc_lt
    hpool_le)).mono le_rfl fun ⟨insCnt1, cnt⟩ s3 ⟨hp_r, hp_s, hcnt, hwf3, hfr3, hins1_lt, hc_prep,
      hcnt3, hins3_u, hins3_oth, hkey3_u, hquot3_u, hkq3_oth, hpool3, hsl3_oth, hbi_hal, hns_cap,
      hbrep3, hvalid4, hdis3⟩ => ?_).bind_same (c₂ := 2368)).mono (by omega) fun _ _ h => h
  rcases hcnt with rfl
  have hsuf := rootInsertSuffix_framedTriple (a := ⟨u₁.val, k.val, qv.1.val, qv.2.val⟩)
    (hv.of_frontier hfr3.ge) hwf3 hu hc_lt hins1_lt hk hbrep3 hbi_hal hns_cap
  have hmc_suf := memoryCost_eq_totalCost w _ _ ▸ hsuf.cost_le
  refine hsuf.mono le_rfl fun _ s6 ⟨hwf6, hfr6, hrc6_u, hrc6_oth, hins6_u, hins6_oth, hsl6_u,
      hsl6_oth, hkq6, hpool6_tr, hpot6_tr, hdis6⟩ => ?_
  have hrc6_oth' u hu' hne := (hrc6_oth u hu' hne).trans
    (by simpa only [rootCountsOf, ite_eq_left hu'] using congrFun hcnt3 u)
  have hcnt6 : rootCountsOf fe s6.mem =
      Function.update (rootCountsOf fe s.mem) u₁.val (readRootCount fe s.mem u₁.val + 1) :=
    funext fun u => by
      rcases eq_or_ne u u₁.val with rfl | hne
      · simp only [Function.update_self, rootCountsOf, hu, ↓reduceIte, hrc6_u]
      · by_cases hu' : u < fe.numRoots <;>
          simp only [Function.update_of_ne hne, rootCountsOf, hu', ↓reduceIte]
        exact hrc6_oth' u hu' hne
  have hsum6 : (∑ u ∈ range fe.numRoots, readRootInsCount fe s6.mem u) =
      (∑ u ∈ range fe.numRoots, readRootInsCount fe s3.mem u) + 1 := by
    rw [← add_sum_erase _ _ (mem_range.mpr hu), ← add_sum_erase _ _ (mem_range.mpr hu), hins6_u,
      hins3_u, Finset.sum_congr rfl fun u hu' =>
        hins6_oth u (mem_range.mp (mem_of_mem_erase hu')) (ne_of_mem_erase hu')]
    exact Nat.add_right_comm insCnt1 1 _
  refine ⟨hwf6, hfr6.trans hfr3, ?_, rootInsert_post_rep hcore hq_tbl hu hc_lt hins1_lt
      (Option.map_eq_none_iff.mp <| (hq_tbl u₁ k).symm.trans <| Option.map_eq_none_iff.mpr <|
        Option.not_isSome_iff_eq_none.mp <| mt ((rootsTbl u₁).isSome_query_iff k).mp hk_fresh)
      hrc6_u hrc6_oth' hins6_u (fun u hu' hne => (hins6_oth u hu' hne).trans (hins3_oth u hu' hne))
      ((hkq6 u₁.val hu _ hc_lt).1.trans hkey3_u) ((hkq6 u₁.val hu _ hc_lt).2.trans hquot3_u)
      (fun u hu' i hi' hne => ⟨(hkq6 u hu' i hi').1.trans (hkq3_oth u hu' i hi' hne).1,
        (hkq6 u hu' i hi').2.trans (hkq3_oth u hu' i hi' hne).2⟩)
      (hcnt6 ▸ hpool6_tr _ _ hpool3) (hsl6_u.symm ▸ hvalid4)
      (fun u hu' hne => (hsl6_oth u hu' hne).symm ▸ hsl3_oth u hu' hne),
    fun _ _ hd => (hdis6 _ _ hd).trans (hdis3 _ _ hd)⟩
  simp only [rootForestPot, memoryCost_bind', ← hp_s, ← hp_r, hcnt6, hpot6_tr, hsum6]
    at hc_prep hmc_suf ⊢
  omega

/-! ## Section 3: Closed Non-Vacuity Witness -/

private theorem canonical_caps_pos {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    1 ≤ (canonicalSchedule h).tableCap 1 ∧ 1 ≤ (canonicalSchedule h).rootValPoolCap := by
  set P := canonicalSchedule h
  have h2d := P.two_le_depth
  have hnf : ∀ ℓ ≤ P.depth, 1 ≤ P.nFloor ℓ := fun ℓ hℓ =>
    (Nat.one_le_pow 9 256 (by decide)).trans <| (canonicalSchedule_nFloor_eq h ℓ).symm ▸
      canonical_nFloor_ge_pow_256 h ((canonicalSchedule_depth h).symm ▸ hℓ)
  have hdel : ∀ ℓ ≤ P.depth, 1 ≤ P.delta ℓ := fun ℓ hℓ => by
    rw [canonicalSchedule_delta_eq, delta, ← canonicalSchedule_nFloor_eq h ℓ,
      Nat.le_nthRoot_iff (by decide : 3 ≠ 0), one_pow]
    exact Nat.one_le_pow 2 _ (hnf ℓ hℓ)
  have hstep1 : P.branchFactor 1 * P.nFloor 2 ≤ P.nFloor 1 := P.nFloor_step_le 1 (by omega)
  have hlow2 : P.nLow 2 < P.nFloor 2 := by
    rw [TreeSchedule.nLow, ite_eq_right (by decide : 2 ≠ 0)]
    exact Nat.sub_lt (hnf 2 h2d) (hdel 2 h2d)
  have _ := Nat.mul_le_mul_left (P.branchFactor 1) hlow2.le
  have _ : P.numNodes 2 * P.nLow 2 < P.cap :=
    (Nat.mul_lt_mul_of_pos_left hlow2 (P.numNodes_pos 2)).trans_le
      (P.numNodes_mul_nFloor_le_cap h2d)
  have _ := hdel 1 (by omega)
  change 1 ≤ P.tableCap 1 ∧ 1 ≤ P.rootValPoolCap
  simp only [TreeSchedule.tableCap, TreeSchedule.nHigh, TreeSchedule.rootValPoolCap,
    Nat.one_ne_zero, ↓reduceIte]
  exact ⟨by omega, by omega⟩

private example :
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
  generalize htb : rootForestBits (canonicalRootForestEnv witnessRegime3 0 0 0) + 1 = totalBits
  generalize hw : max (2 * thresholdLogN 1 1) (Nat.clog 2 totalBits + 2) = w
  let s : Memory.State := { mem := fun _ => 0, frontier := packedWords totalBits 1 w }
  have hv := canonicalRootForestEnv_valid witnessRegime3 (totalBits := totalBits) (streamBase := 0)
    (forestBitOff := 0) (s := s)
    (by rw [← hw, thresholdN_eq 1 1, ← Nat.pow_mul, mul_comm]
        exact Nat.pow_le_pow_right Nat.two_pos (le_max_left _ _))
    ((Nat.le_succ 3).trans (Nat.pow_le_pow_right Nat.two_pos
      (hw ▸ (Nat.le_add_left 2 _).trans (le_max_right _ _))))
    (Nat.zero_add _ ▸ htb ▸ Nat.lt_succ_self _)
    ((Nat.le_pow_clog Nat.one_lt_two totalBits).trans
      (Nat.pow_le_pow_right Nat.two_pos (hw ▸ le_trans (Nat.le_add_right _ 2) (le_max_right _ _))))
    (Nat.zero_add _).le
  have hw_pos : 0 < w := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 95) hv.w_ge
  have hwf : Memory.WellFormed w s :=
    have hdiv : (totalBits * 1 + w - 1) / w ≤ totalBits := Nat.lt_succ_iff.mp <|
      Nat.div_lt_of_lt_mul <| Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.add_pos_right _ hw_pos)
        Nat.one_pos) (le_of_eq_of_le (congrArg (· + w) (Nat.mul_one totalBits))
          (Nat.mul_succ w totalBits ▸
            Nat.add_le_add_right (Nat.le_mul_of_pos_left totalBits hw_pos) w))
    have h4 : 2 ^ Nat.clog 2 totalBits * 4 ≤ 2 ^ w :=
      Nat.pow_add 2 _ 2 ▸ Nat.pow_le_pow_right Nat.two_pos (hw ▸ le_max_right _ _)
    ⟨(Nat.add_le_add_right hdiv 2).trans_lt <|
        (Nat.add_lt_add_of_le_of_lt (Nat.le_pow_clog Nat.one_lt_two totalBits)
          (Nat.lt_of_lt_of_le (Nat.lt_succ_self 2)
            (Nat.le_mul_of_pos_left 3 (Nat.two_pow_pos _)))).trans_le <|
        (Nat.mul_one _ ▸ (Nat.mul_add (2 ^ Nat.clog 2 totalBits) 1 3).symm) ▸ h4,
      fun _ => Nat.two_pow_pos _⟩
  obtain ⟨htc_pos, hpool_pos⟩ := canonical_caps_pos witnessRegime3
  exact ⟨_, _, _, _, _, _, _, _, w, totalBits, witnessRegime3, s, by decide,
    hv.numRoots_pos, htc_pos, hpool_pos, (rootInitAllGenProg_framedTriple hv hwf rfl).mono le_rfl
      fun _ t₁ ⟨hwf1, hfr1, hpot1, hrep1, _⟩ =>
        have hcard := by
          simpa only [StorageTable.dom_empty, Finset.card_empty] using
            Nat.lt_of_lt_of_le Nat.zero_lt_one htc_pos
        have hfr := by
          simp only [StorageTable.dom_empty, Finset.notMem_empty, not_false_eq_true]
        ⟨hrep1, hcard, hfr,
          (rootInsertGenProg_framedTriple (hv.of_frontier hfr1.ge) hwf1 hrep1
            ⟨0, (canonicalSchedule witnessRegime3).numNodes_pos 1⟩ ⟨0, Nat.two_pow_pos _⟩
            (⟨0, (canonicalSchedule witnessRegime3).quotUniv_pos 1⟩,
              ⟨1, (canonicalSchedule_valBound witnessRegime3).symm ▸ by decide⟩)
            hcard hfr (by simpa only [StorageTable.dom_empty, Finset.card_empty,
              Finset.sum_const_zero, zero_add] using hpool_pos)).mono le_rfl
            fun _ t₂ ⟨hwf2, hfr2, hpot2, hrep2, _⟩ => ⟨hwf2, hfr2.trans hfr1, by
              rw [hpot1, Nat.zero_add] at hpot2
              exact hpot2, hrep2⟩⟩⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage

end
