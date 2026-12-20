/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Base
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootBTree.Insert
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Compact
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Init
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Query
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.WramOmega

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

private theorem sum_counts_eq_sum_card_dom {U V n R p_min q_min p_max q_max : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv}
    {rootsTbl :
      Fin ((canonicalSchedule h).numNodes 1) →
        StorageTable ((canonicalSchedule h).idBits 1) ((canonicalSchedule h).tableCap 1)
          ((canonicalSchedule h).quotUniv 1) (canonicalSchedule h).valBound}
    {mem : ℕ → ℕ} (hrep : RootStorageRep h fe rootsTbl mem) :
    (∑ u ∈ range fe.numRoots, rootCountsOf fe mem u) =
      ∑ u₁ : Fin ((canonicalSchedule h).numNodes 1), (rootsTbl u₁).tableMeta.dom.card := by
  have hcnt := hrep.count_eq_card_dom
  obtain ⟨_, hcore, _⟩ := hrep
  have hnr : fe.numRoots = (canonicalSchedule h).numNodes 1 :=
    congrArg RootForestEnv.numRoots hcore.fe_eq
  symm
  refine Finset.sum_bij (fun (u₁ : Fin ((canonicalSchedule h).numNodes 1)) _ => u₁.val)
    (fun u₁ _ => Finset.mem_range.mpr (hnr.symm ▸ u₁.isLt))
    (fun _ _ _ _ heq => Fin.ext heq)
    (fun u hu => ⟨⟨u, hnr ▸ Finset.mem_range.mp hu⟩, Finset.mem_univ _, rfl⟩)
    (fun u₁ _ => ?_)
  dsimp only [rootCountsOf]
  rw [ite_eq_left (hnr.symm ▸ u₁.isLt), ← hcnt u₁]

private theorem rootKeyQuotOff_lt {w totalBits V u₁ idx : ℕ} {fe : RootForestEnv}
    {s : Memory.State} (hv : RootForestEnvValid w totalBits V fe s)
    (hu : u₁ < fe.numRoots) (hidx : idx < fe.tableCap1) :
    (rootKeySlotOff fe u₁ idx + fe.fpBits ≤ rootQuotArrOff fe ∧
      rootKeySlotOff fe u₁ idx + fe.fpBits < totalBits) ∧
    (rootQuotSlotOff fe u₁ idx + fe.quot1Bits ≤ rootPoolOff fe ∧
      rootQuotSlotOff fe u₁ idx + fe.quot1Bits < totalBits) :=
  have hlt : u₁ * fe.tableCap1 + idx < fe.numRoots * fe.tableCap1 := by stride_omega
  have hmul_k := Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := fe.fpBits) hlt
  have hmul_q := Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := fe.quot1Bits) hlt
  have htot := hv.forestEnd_lt_totalBits
  ⟨⟨by wram_omega [hmul_k], by wram_omega [hmul_k, htot]⟩,
    ⟨by wram_omega [hmul_q], by wram_omega [hmul_q, htot]⟩⟩

private theorem rootKeyQuot_access_ok {w totalBits V u₁ idx : ℕ} {fe : RootForestEnv}
    {s : Memory.State} (hv : RootForestEnvValid w totalBits V fe s)
    (hu : u₁ < fe.numRoots) (hidx : idx < fe.tableCap1) :
    BitAccessPre fe.w ⟨fe.streamBase, rootKeySlotOff fe u₁ idx, fe.fpBits, fe.w⟩ s ∧
    Fits fe.w (rootKeySlotOff fe u₁ idx) ∧ Fits fe.w fe.fpBits ∧
    BitAccessPre fe.w ⟨fe.streamBase, rootQuotSlotOff fe u₁ idx, fe.quot1Bits, fe.w⟩ s ∧
    Fits fe.w (rootQuotSlotOff fe u₁ idx) ∧ Fits fe.w fe.quot1Bits := by
  have har := rootForestEnvValid_arith hv
  have hsub := rootForest_subterms_lt_pow hv
  have hklt := rootKeyQuotOff_lt hv hu hidx
  rcases hv.w_eq with rfl
  have hnm := hv.nodeMetaBits_le
  have hk_w : rootKeySlotOff fe u₁ idx < totalBits :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hklt.1.2
  have hq_w : rootQuotSlotOff fe u₁ idx < totalBits :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hklt.2.2
  exact ⟨⟨totalBits, rfl, Nat.lt_of_lt_of_le (by decide) hv.w_ge,
      (by omega : fe.fpBits ≤ fe.w), hk_w, hv.frontier_le⟩,
    hk_w.trans_le hv.totalBits_le_pow, (by omega : fe.fpBits < fe.w).trans har.1,
    ⟨totalBits, rfl, Nat.lt_of_lt_of_le (by decide) hv.w_ge, hv.quot1Bits_le, hq_w,
      hv.frontier_le⟩,
    hq_w.trans_le hv.totalBits_le_pow, hsub.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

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

private theorem rootMapOf_insert_eq {fe : RootForestEnv} {mem1 mem6 : ℕ → ℕ}
    {u₁ count k : ℕ} (hrc1 : readRootCount fe mem1 u₁ = count)
    (hrc6 : readRootCount fe mem6 u₁ = count + 1)
    (hkey_old : ∀ i < count, readRootKey fe mem6 u₁ i = readRootKey fe mem1 u₁ i)
    (hkey_new : readRootKey fe mem6 u₁ count = k)
    (hnone : rootMapOf fe mem1 u₁ k = none) :
    rootMapOf fe mem6 u₁ = Function.update (rootMapOf fe mem1 u₁) k (some count) := by
  funext k'
  dsimp only [rootMapOf, rootMapPrefix]
  rw [hrc6, List.range_succ, List.find?_append, List.find?_cons, List.find?_nil]
  have hpref : (List.range count).find? (fun idx => readRootKey fe mem6 u₁ idx == k') =
      (List.range count).find? (fun idx => readRootKey fe mem1 u₁ idx == k') :=
    congrFun (rootMapPrefix_congr fun i hi => hkey_old i hi) k'
  rw [hpref]
  rcases eq_or_ne k' k with rfl | hne
  · have hnone' : (List.range count).find? (fun idx => readRootKey fe mem1 u₁ idx == k') = none :=
      hrc1 ▸ hnone
    rw [Function.update_self, hnone', Option.none_or, hkey_new, beq_self_eq_true]
  · rw [Function.update_of_ne hne, hkey_new]
    simp only [beq_false_of_ne hne.symm, Option.or_none, rootMapPrefix, hrc1]

private theorem rootCompact_counts_eq {U V n R p_min q_min p_max q_max : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv}
    {vals : ℕ → ℕ → ℕ} {mem mem1 : ℕ → ℕ}
    (hcore : RootForestCoreRep h fe vals mem) (hcore1 : RootForestCoreRep h fe vals mem1)
    (hmap1 : ∀ u < fe.numRoots, rootMapOf fe mem1 u = rootMapOf fe mem u) :
    rootCountsOf fe mem1 = rootCountsOf fe mem := by
  funext u
  dsimp only [rootCountsOf]
  split_ifs with hu
  · apply le_antisymm <;> by_contra hlt <;> simp only [not_le] at hlt
    · have hm := (congrFun (hmap1 u hu).symm
          (readRootKey fe mem1 u (readRootCount fe mem u))).trans
        ((rootMapPrefix_eq_some_iff (hcore1.key_inj u hu)).mpr ⟨hlt, rfl⟩)
      exact lt_irrefl _ ((rootMapPrefix_eq_some_iff (hcore.key_inj u hu)).mp hm).1
    · have hm := (congrFun (hmap1 u hu)
          (readRootKey fe mem u (readRootCount fe mem1 u))).trans
        ((rootMapPrefix_eq_some_iff (hcore.key_inj u hu)).mpr ⟨hlt, rfl⟩)
      exact lt_irrefl _ ((rootMapPrefix_eq_some_iff (hcore1.key_inj u hu)).mp hm).1
  · rfl

private structure RootInsertKv {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (fe : RootForestEnv)
    (a : RootInsertArgs) (vals : ℕ → ℕ → ℕ) (w totalBits : ℕ)
    (s s1 s2k s2 : Memory.State) (insCnt1 : ℕ) : Prop where
  hft1 : Memory.FramedTriple w s (rootCompactIfFullGenProg (fe, a.rootIdx))
    (2362 * fe.tableCap1 + 16)
    (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w))
    (fun r t => r = insCnt1 ∧ t = s1)
  hst1 : (Memory.spec 0).clientState s (rootCompactIfFullGenProg (fe, a.rootIdx)) = s1
  hres1 : (Memory.spec 0).clientResult s (rootCompactIfFullGenProg (fe, a.rootIdx)) = insCnt1
  hft2k : Memory.FramedTriple w s1
    (writeBitsAtGenProg (⟨fe.streamBase,
      rootKeySlotOff fe a.rootIdx (readRootCount fe s.mem a.rootIdx), fe.fpBits, fe.w⟩, a.key))
    4 (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)) (fun _ t => t = s2k)
  hst2k : (Memory.spec 0).clientState s1
    (writeBitsAtGenProg (⟨fe.streamBase,
      rootKeySlotOff fe a.rootIdx (readRootCount fe s.mem a.rootIdx), fe.fpBits, fe.w⟩, a.key)) =
    s2k
  hft2q : Memory.FramedTriple w s2k
    (writeBitsAtGenProg (⟨fe.streamBase,
      rootQuotSlotOff fe a.rootIdx (readRootCount fe s.mem a.rootIdx), fe.quot1Bits, fe.w⟩, a.quot))
    4 (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)) (fun _ t => t = s2)
  hst2q : (Memory.spec 0).clientState s2k
    (writeBitsAtGenProg (⟨fe.streamBase,
      rootQuotSlotOff fe a.rootIdx (readRootCount fe s.mem a.rootIdx), fe.quot1Bits, fe.w⟩,
      a.quot)) = s2
  hv1 : RootForestEnvValid w totalBits V fe s1
  hv2k : RootForestEnvValid w totalBits V fe s2k
  hv2 : RootForestEnvValid w totalBits V fe s2
  hwf2 : Memory.WellFormed w s2
  hfr2 : s2.frontier = s.frontier
  hcore1 : RootForestCoreRep h fe vals s1.mem
  hins1_eq : readRootInsCount fe s1.mem a.rootIdx = insCnt1
  hins1_lt : insCnt1 < 2 * fe.tableCap1
  hins1_oth : ∀ u < fe.numRoots, u ≠ a.rootIdx →
    readRootInsCount fe s1.mem u = readRootInsCount fe s.mem u
  hmap1 : ∀ u < fe.numRoots, rootMapOf fe s1.mem u = rootMapOf fe s.mem u
  hrc2_eq : readBitsAt fe.streamBase (fe.forestBitOff + (2 * a.rootIdx) * fe.ptrBits) fe.ptrBits
    fe.w s1.mem = readRootCount fe s.mem a.rootIdx
  hcnt1_eq : rootCountsOf fe s1.mem = rootCountsOf fe s.mem
  hcnt2_eq : rootCountsOf fe s2.mem = rootCountsOf fe s.mem
  hins2_u : readRootInsCount fe s2.mem a.rootIdx = insCnt1
  hins2_oth : ∀ u < fe.numRoots, u ≠ a.rootIdx →
    readRootInsCount fe s2.mem u = readRootInsCount fe s.mem u
  hkey2 : readRootKey fe s2.mem a.rootIdx (readRootCount fe s.mem a.rootIdx) = a.key
  hquot2 : readRootQuot fe s2.mem a.rootIdx (readRootCount fe s.mem a.rootIdx) = a.quot
  hkq2_oth : ∀ u < fe.numRoots, ∀ i < fe.tableCap1,
    (u ≠ a.rootIdx ∨ i ≠ readRootCount fe s.mem a.rootIdx) →
    readRootKey fe s2.mem u i = readRootKey fe s.mem u i ∧
    readRootQuot fe s2.mem u i = readRootQuot fe s.mem u i
  hsl2_all : ∀ u < fe.numRoots,
    extractBTreeSlice (rootSliceEnv fe u) fe.nSlice s2.mem =
      extractBTreeSlice (rootSliceEnv fe u) fe.nSlice s1.mem
  hpool2 : RootPoolRep V (rootPoolEnv fe) (rootCountsOf fe s2.mem) vals s2.mem
  hsum2 : (∑ u ∈ range fe.numRoots, readRootInsCount fe s2.mem u) =
    ∑ u ∈ range fe.numRoots, readRootInsCount fe s1.mem u
  hc1_bd : memoryCost (rootCompactIfFullGenProg (fe, a.rootIdx)) s +
    2500 * ∑ u ∈ range fe.numRoots, readRootInsCount fe s1.mem u ≤
    2500 * ∑ u ∈ range fe.numRoots, readRootInsCount fe s.mem u + 4
  hpot2 : rootPoolPot (rootPoolEnv fe) (rootCountsOf fe s.mem) s2.mem =
    rootPoolPot (rootPoolEnv fe) (rootCountsOf fe s.mem) s.mem
  hdisj2 : ∀ off width, (off + width ≤ rootKeyArrOff fe ∨ rootPoolOff fe ≤ off) →
    readBitsAt fe.streamBase off width w s2.mem = readBitsAt fe.streamBase off width w s1.mem
  hdisj2_ext : ∀ off width,
    (off + width ≤ fe.forestBitOff ∨ fe.forestBitOff + rootForestBits fe ≤ off) →
    readBitsAt fe.streamBase off width w s2.mem = readBitsAt fe.streamBase off width w s.mem

private theorem rootInsert_kv_kq {w totalBits V u₁ count k q : ℕ} {fe : RootForestEnv}
    {s1 s2k s2 : Memory.State} (hv : RootForestEnvValid w totalBits V fe s1)
    (hu : u₁ < fe.numRoots) (hcnt : count < fe.tableCap1) (hk_lt : k < 2 ^ fe.fpBits)
    (hq_lt : q < 2 ^ fe.quot1Bits)
    (ht2k : s2k = {
      mem := writeBitsAt fe.streamBase (rootKeySlotOff fe u₁ count) fe.fpBits w s1.mem k,
      frontier := s1.frontier })
    (ht2q : s2 = {
      mem := writeBitsAt fe.streamBase (rootQuotSlotOff fe u₁ count) fe.quot1Bits w s2k.mem q,
      frontier := s2k.frontier }) :
    readRootKey fe s2.mem u₁ count = k ∧ readRootQuot fe s2.mem u₁ count = q ∧
    (∀ off width, (off + width ≤ rootKeyArrOff fe ∨ rootPoolOff fe ≤ off) →
      readBitsAt fe.streamBase off width w s2.mem = readBitsAt fe.streamBase off width w s1.mem) ∧
    (∀ u < fe.numRoots, ∀ i < fe.tableCap1, (u ≠ u₁ ∨ i ≠ count) →
      readRootKey fe s2.mem u i = readRootKey fe s1.mem u i ∧
      readRootQuot fe s2.mem u i = readRootQuot fe s1.mem u i) := by
  rcases hv.w_eq with rfl
  have hkq_lt := rootKeyQuotOff_lt hv hu hcnt
  have hw_pos : 0 < fe.w := Nat.lt_of_lt_of_le (by decide) hv.w_ge
  refine ⟨by rw [readRootKey, ht2q, readBitsAt_writeBitsAt_of_disjoint hw_pos
        (Or.inr (by wram_omega [hkq_lt.1.1])), ht2k, readBitsAt_writeBitsAt_self _ _ _ _ _ hk_lt],
    by rw [readRootQuot, ht2q, readBitsAt_writeBitsAt_self _ _ _ _ _ hq_lt],
    fun off width hdis => by
      rw [ht2q, readBitsAt_writeBitsAt_of_disjoint hw_pos (by wram_omega [hkq_lt.2.1, hdis]),
        ht2k, readBitsAt_writeBitsAt_of_disjoint hw_pos (by wram_omega [hkq_lt.1.1, hdis])],
    fun u hu' i hi' hne => ?_⟩
  have hmul_u := Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := fe.fpBits)
    (by stride_omega : u * fe.tableCap1 + i < fe.numRoots * fe.tableCap1)
  have hidx_ne : u * fe.tableCap1 + i ≠ u₁ * fe.tableCap1 + count := fun heq => by
    rcases lt_trichotomy u u₁ with hlt | rfl | hgt
    · have := Nat.mul_le_mul_right fe.tableCap1 hlt
      rw [Nat.succ_mul] at this
      omega
    · exact hne.elim (fun h => h rfl) fun h => h (by omega)
    · have := Nat.mul_le_mul_right fe.tableCap1 hgt
      rw [Nat.succ_mul] at this
      omega
  refine ⟨by
      dsimp only [readRootKey]
      rw [ht2q, readBitsAt_writeBitsAt_of_disjoint hw_pos (Or.inr (by wram_omega [hmul_u])), ht2k,
        readBitsAt_writeBitsAt_of_disjoint hw_pos ?_]
      rcases lt_or_gt_of_ne hidx_ne with hlt | hlt
      · exact Or.inr
          (by wram_omega [Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := fe.fpBits) hlt])
      · exact Or.inl
          (by wram_omega [Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := fe.fpBits) hlt]),
    by
      dsimp only [readRootQuot]
      rw [ht2q, readBitsAt_writeBitsAt_of_disjoint hw_pos ?_, ht2k,
        readBitsAt_writeBitsAt_of_disjoint hw_pos (Or.inl (by wram_omega [hkq_lt.1.1]))]
      rcases lt_or_gt_of_ne hidx_ne with hlt | hlt
      · exact Or.inr
          (by wram_omega [Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := fe.quot1Bits) hlt])
      · exact Or.inl
          (by wram_omega [Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := fe.quot1Bits) hlt])⟩

private theorem rootInsert_kv_mem {U V n R p_min q_min p_max q_max w totalBits : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv} {vals : ℕ → ℕ → ℕ}
    {s s1 s2 : Memory.State} (hv : RootForestEnvValid w totalBits V fe s)
    (hcore : RootForestCoreRep h fe vals s.mem) (hcore1 : RootForestCoreRep h fe vals s1.mem)
    (hmap1 : ∀ u < fe.numRoots, rootMapOf fe s1.mem u = rootMapOf fe s.mem u)
    (hpot1 : rootPoolPot (rootPoolEnv fe) (rootCountsOf fe s1.mem) s1.mem =
      rootPoolPot (rootPoolEnv fe) (rootCountsOf fe s.mem) s.mem)
    (hdisj2 : ∀ off width,
      off + width ≤ rootKeyArrOff fe ∨ rootPoolOff fe ≤ off →
        readBitsAt fe.streamBase off width w s2.mem =
          readBitsAt fe.streamBase off width w s1.mem) :
    rootCountsOf fe s1.mem = rootCountsOf fe s.mem ∧
    rootCountsOf fe s2.mem = rootCountsOf fe s.mem ∧
    (∀ u < fe.numRoots, extractBTreeSlice (rootSliceEnv fe u) fe.nSlice s2.mem =
      extractBTreeSlice (rootSliceEnv fe u) fe.nSlice s1.mem) ∧
    RootPoolRep V (rootPoolEnv fe) (rootCountsOf fe s2.mem) vals s2.mem ∧
    rootPoolPot (rootPoolEnv fe) (rootCountsOf fe s.mem) s2.mem =
      rootPoolPot (rootPoolEnv fe) (rootCountsOf fe s.mem) s.mem ∧
    (∀ u < fe.numRoots, readRootInsCount fe s2.mem u = readRootInsCount fe s1.mem u) := by
  have hcnt1_eq : rootCountsOf fe s1.mem = rootCountsOf fe s.mem :=
    rootCompact_counts_eq hcore hcore1 hmap1
  have hcnt2_eq : rootCountsOf fe s2.mem = rootCountsOf fe s.mem :=
    (rootCountsOf_congr fun off width _ hhi => by
      rw [← hv.w_eq]
      exact hdisj2 off width (Or.inl (by wram_omega [hhi]))).trans hcnt1_eq
  refine ⟨hcnt1_eq, hcnt2_eq, fun u hu' => extractBTreeSlice_congr fun off width _ hhi => ?_,
    (hcnt2_eq ▸ hcnt1_eq ▸ hcore1.pool).congr
      (fun idx _ => by
        dsimp only [readDirField, rootPoolEnv]
        rw [← hv.w_eq, hdisj2 _ _ (Or.inr (Nat.le_add_right _ _))])
      (fun p _ => by
        dsimp only [readPoolSlot, rootPoolEnv]
        rw [← hv.w_eq, hdisj2 _ _ (Or.inr (by wram_omega))]),
    (Finset.sum_congr rfl fun u _ => by
      dsimp only [readDirField, rootPoolEnv]
      rw [← hv.w_eq, hdisj2 _ _ (Or.inr (Nat.le_add_right _ _))]).trans (hcnt1_eq ▸ hpot1),
    fun u hu' => ?_⟩
  · have hmul' : u * oneSliceBits fe + oneSliceBits fe ≤ fe.numRoots * oneSliceBits fe :=
      Nat.succ_mul u (oneSliceBits fe) ▸ Nat.mul_le_mul_right (oneSliceBits fe) hu'
    rw [btreeSliceBits_rootSliceEnv] at hhi
    dsimp only [rootSliceEnv] at hhi ⊢
    rw [← hv.w_eq]
    exact hdisj2 off width (Or.inl (by wram_omega [hhi, hmul']))
  · have : 2 * u + 1 < 2 * fe.numRoots := by omega
    rw [readRootInsCount, rootInsCountOff, ← hv.w_eq, hdisj2 _ _ (Or.inl (by stride_omega)),
      ← rootInsCountOff, hv.w_eq, ← readRootInsCount]

private theorem rootInsert_kv_build {U V n R p_min q_min p_max q_max w totalBits : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv} {a : RootInsertArgs}
    {vals : ℕ → ℕ → ℕ} {s : Memory.State} (hv : RootForestEnvValid w totalBits V fe s)
    (hwf : Memory.WellFormed w s) (hcore : RootForestCoreRep h fe vals s.mem)
    (hu : a.rootIdx < fe.numRoots) (hk : a.key < 2 ^ fe.fpBits)
    (hq_bits : a.quot < 2 ^ fe.quot1Bits)
    (hc_lt : readRootCount fe s.mem a.rootIdx < fe.tableCap1) :
    ∃ s1 s2k s2 insCnt1, RootInsertKv h fe a vals w totalBits s s1 s2k s2 insCnt1 := by
  set count := readRootCount fe s.mem a.rootIdx
  obtain ⟨insCnt1, s1, hres1, hst1, hft1, _, hwf1, hfr1, hins1_eq, hins1_lt, hc1_bd, hcore1, hrc1_u,
    hins1_oth, hmap1, hkq1, hpot1, hdisj1⟩ :=
    (rootCompactIfFull_framedTriple hv hwf hcore hu).exists_eq
  have hv1 := hv.of_frontier hfr1.ge
  have hkq_lt := rootKeyQuotOff_lt hv1 hu hc_lt
  have hfp_le : fe.fpBits ≤ w := hv.w_eq ▸ hv.nodeMetaBits_le.trans' (Nat.le_add_right _ _)
  obtain ⟨_, s2k, _, hst2k, hft2k, _, ht2k⟩ :=
    (writeBitsAtGenProg_framedTriple (totalBits := totalBits)
      (a := ⟨fe.streamBase, rootKeySlotOff fe a.rootIdx count, fe.fpBits, fe.w⟩) (s := s1)
      (val := a.key) hv.w_eq.symm hfp_le (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hkq_lt.1.2)
      hwf1 hv1.frontier_le).exists_eq
  have hv2k : RootForestEnvValid w totalBits V fe s2k := hv1.of_frontier (by rw [ht2k])
  obtain ⟨_, s2, _, hst2q, hft2q, _, ht2q⟩ :=
    (writeBitsAtGenProg_framedTriple (totalBits := totalBits)
      (a := ⟨fe.streamBase, rootQuotSlotOff fe a.rootIdx count, fe.quot1Bits, fe.w⟩) (s := s2k)
      (val := a.quot) hv.w_eq.symm hv.quot1Bits_le
      (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hkq_lt.2.2)
      (ht2k ▸ hwf1.writeBitsAt hfp_le a.key) hv2k.frontier_le).exists_eq
  have hv2 : RootForestEnvValid w totalBits V fe s2 := hv2k.of_frontier (by rw [ht2q])
  obtain ⟨hkey2, hquot2, hdisj2, hkq2_oth⟩ := rootInsert_kv_kq hv1 hu hc_lt hk hq_bits ht2k ht2q
  obtain ⟨hcnt1_eq, hcnt2_eq, hsl2_all, hpool2, hpot2, hins2⟩ :=
    rootInsert_kv_mem hv hcore hcore1 hmap1 hpot1 hdisj2
  refine ⟨s1, s2k, s2, insCnt1, hft1, hst1, hres1,
    hft2k.mono le_rfl fun _ _ h => h.2, hst2k, hft2q.mono le_rfl fun _ _ h => h.2, hst2q,
    hv1, hv2k, hv2,
    ht2q ▸ (ht2k ▸ hwf1.writeBitsAt hfp_le a.key).writeBitsAt hv.quot1Bits_le a.quot,
    ht2q.symm ▸ ht2k.symm ▸ hfr1, hcore1, hins1_eq, hins1_lt, hins1_oth, hmap1,
    hrc1_u, hcnt1_eq, hcnt2_eq, (hins2 a.rootIdx hu).trans hins1_eq,
    fun u hu' hne => (hins2 u hu').trans (hins1_oth u hu' hne), hkey2, hquot2,
    fun u hu' i hi' hne => ⟨(hkq2_oth u hu' i hi' hne).1.trans (hkq1 u hu' i hi').1,
      (hkq2_oth u hu' i hi' hne).2.trans (hkq1 u hu' i hi').2⟩,
    hsl2_all, hpool2, Finset.sum_congr rfl fun u hu' => hins2 u (Finset.mem_range.mp hu'),
    hc1_bd, hpot2, hdisj2, fun off width hdis =>
      (hdisj2 off width (hdis.elim (fun _ => Or.inl (by wram_omega))
        (fun _ => Or.inr (by wram_omega)))).trans (hdisj1 off width hdis)⟩

private structure RootInsertPrefix {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (fe : RootForestEnv)
    (a : RootInsertArgs) (vals : ℕ → ℕ → ℕ) (w totalBits : ℕ)
    (s s1 s2k s2 s3 : Memory.State) (insCnt1 : ℕ) : Prop where
  kv : RootInsertKv h fe a vals w totalBits s s1 s2k s2 insCnt1
  hft3 : Memory.FramedTriple w s2
    (poolPushBackGenProg (rootPoolEnv fe, (a.rootIdx, (readRootCount fe s.mem a.rootIdx, a.val))))
    (46 * fe.slabSize + 46) (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w))
    (fun _ t => t = s3)
  hst3 : (Memory.spec 0).clientState s2
    (poolPushBackGenProg (rootPoolEnv fe, (a.rootIdx, (readRootCount fe s.mem a.rootIdx, a.val)))) =
    s3
  hv3 : RootForestEnvValid w totalBits V fe s3
  hwf3 : Memory.WellFormed w s3
  hfr3 : s3.frontier = s.frontier
  hpre_pool : PoolPushBackPre w
    (rootPoolEnv fe, (a.rootIdx, (readRootCount fe s.mem a.rootIdx, a.val))) s2
  hins3_u : readRootInsCount fe s3.mem a.rootIdx = insCnt1
  hins3_oth : ∀ u < fe.numRoots, u ≠ a.rootIdx →
    readRootInsCount fe s3.mem u = readRootInsCount fe s.mem u
  hcnt3_eq : rootCountsOf fe s3.mem = rootCountsOf fe s.mem
  hkey3_u : readRootKey fe s3.mem a.rootIdx (readRootCount fe s.mem a.rootIdx) = a.key
  hquot3_u : readRootQuot fe s3.mem a.rootIdx (readRootCount fe s.mem a.rootIdx) = a.quot
  hkq3_oth : ∀ u < fe.numRoots, ∀ i < fe.tableCap1,
    (u ≠ a.rootIdx ∨ i ≠ readRootCount fe s.mem a.rootIdx) →
    readRootKey fe s3.mem u i = readRootKey fe s.mem u i ∧
    readRootQuot fe s3.mem u i = readRootQuot fe s.mem u i
  hsl3_all : ∀ u < fe.numRoots,
    extractBTreeSlice (rootSliceEnv fe u) fe.nSlice s3.mem =
      extractBTreeSlice (rootSliceEnv fe u) fe.nSlice s1.mem
  hpool3 : RootPoolRep V (rootPoolEnv fe)
    (Function.update (rootCountsOf fe s.mem) a.rootIdx (readRootCount fe s.mem a.rootIdx + 1))
    (Function.update vals a.rootIdx
      (Function.update (vals a.rootIdx) (readRootCount fe s.mem a.rootIdx) a.val)) s3.mem
  hbrep3 : BTreeSliceRep (rootSliceEnv fe a.rootIdx) fe.nSlice
    (extractBTreeSlice (rootSliceEnv fe a.rootIdx) fe.nSlice s3.mem)
    (rootMapOf fe s1.mem a.rootIdx)
  hbi_hal : max (extractBTreeSlice (rootSliceEnv fe a.rootIdx) fe.nSlice s3.mem).alloc 1 +
    hMaxBTree + 2 ≤ fe.nSlice
  hbi_pre : BTreeInsertPre w
    (rootSliceEnv fe a.rootIdx, (a.key, readRootCount fe s.mem a.rootIdx)) s3
  hc1_bd : memoryCost (rootCompactIfFullGenProg (fe, a.rootIdx)) s +
    2500 * ∑ u ∈ range fe.numRoots, readRootInsCount fe s3.mem u ≤
    2500 * ∑ u ∈ range fe.numRoots, readRootInsCount fe s.mem u + 4
  hcp_bd : memoryCost (poolPushBackGenProg (rootPoolEnv fe,
      (a.rootIdx, (readRootCount fe s.mem a.rootIdx, a.val)))) s2 +
    46 * rootPoolPot (rootPoolEnv fe)
      (Function.update (rootCountsOf fe s.mem) a.rootIdx (readRootCount fe s.mem a.rootIdx + 1))
      s3.mem ≤
    46 * rootPoolPot (rootPoolEnv fe) (rootCountsOf fe s.mem) s.mem + 92
  hdisj3 : ∀ off width,
    (off + width ≤ fe.forestBitOff ∨ fe.forestBitOff + rootForestBits fe ≤ off) →
    readBitsAt fe.streamBase off width w s3.mem = readBitsAt fe.streamBase off width w s.mem

private theorem rootInsert_prefix_slice {U V n R p_min q_min p_max q_max w totalBits u₁ : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv}
    {vals : ℕ → ℕ → ℕ} {s s1 s3 : Memory.State} (hv : RootForestEnvValid w totalBits V fe s)
    (hcore : RootForestCoreRep h fe vals s.mem) (hcore1 : RootForestCoreRep h fe vals s1.mem)
    (hu : u₁ < fe.numRoots)
    (hsl3_eq : extractBTreeSlice (rootSliceEnv fe u₁) fe.nSlice s3.mem =
      extractBTreeSlice (rootSliceEnv fe u₁) fe.nSlice s1.mem) :
    max (extractBTreeSlice (rootSliceEnv fe u₁) fe.nSlice s3.mem).alloc 1 + hMaxBTree + 2 ≤
      fe.nSlice ∧
    BTreeSliceRep (rootSliceEnv fe u₁) fe.nSlice
      (extractBTreeSlice (rootSliceEnv fe u₁) fe.nSlice s3.mem) (rootMapOf fe s1.mem u₁) := by
  have hfe := hcore.fe_eq
  have htc_eq : fe.tableCap1 = (canonicalSchedule h).tableCap 1 :=
    congrArg RootForestEnv.tableCap1 hfe
  have hns_eq : fe.nSlice = rootBTreeNSlice (canonicalSchedule h) :=
    congrArg RootForestEnv.nSlice hfe
  have hfp_eq : fe.fpBits = rootBTreeFpBits (canonicalSchedule h) :=
    congrArg RootForestEnv.fpBits hfe
  have hvl_eq : fe.valLaneBits = rootBTreeValLaneBits (canonicalSchedule h) :=
    congrArg RootForestEnv.valLaneBits hfe
  have htm_eq : fe.tMin = rootBTreeTMin (canonicalSchedule h) :=
    congrArg RootForestEnv.tMin hfe
  have hse_eq : rootSliceEnv fe u₁ =
      rootBTreeEnv (canonicalSchedule h) fe.w fe.streamBase (rootSliceOff fe u₁) := by
    dsimp only [rootSliceEnv, rootBTreeEnv]
    rw [hfp_eq, hvl_eq, htm_eq]
    rfl
  have hins := htc_eq ▸ hcore1.insCount_le u₁ hu
  have hlt := ((hcore1.slice_valid u₁ hu).alloc_and_height_lt h hins).1
  have hns_ge := hv.nSlice_ge
  have htmp := ((hcore1.slice_valid u₁ hu).toBTreeSliceRep (w := fe.w)
    (streamBase := fe.streamBase) (sliceBitOff := rootSliceOff fe u₁) h hins).2
  rw [← hse_eq, ← hns_eq] at htmp
  rw [← hns_eq] at hlt
  refine ⟨?_, hsl3_eq ▸ htmp⟩
  rw [hsl3_eq]
  omega

private theorem rootInsert_prefix_build {U V n R p_min q_min p_max q_max w totalBits : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv} {a : RootInsertArgs}
    {vals : ℕ → ℕ → ℕ} {s : Memory.State} (hv : RootForestEnvValid w totalBits V fe s)
    (hwf : Memory.WellFormed w s) (hcore : RootForestCoreRep h fe vals s.mem)
    (hu : a.rootIdx < fe.numRoots) (hk : a.key < 2 ^ fe.fpBits)
    (hq_bits : a.quot < 2 ^ fe.quot1Bits) (hv_lt : a.val < V)
    (hc_lt : readRootCount fe s.mem a.rootIdx < fe.tableCap1)
    (hpool_cap : (∑ u ∈ range fe.numRoots, rootCountsOf fe s.mem u) + 1 ≤ fe.poolCap) :
    ∃ s1 s2k s2 s3 insCnt1,
      RootInsertPrefix h fe a vals w totalBits s s1 s2k s2 s3 insCnt1 := by
  set count := readRootCount fe s.mem a.rootIdx
  obtain ⟨s1, s2k, s2, insCnt1, kv⟩ := rootInsert_kv_build hv hwf hcore hu hk hq_bits hc_lt
  have hptr : RootPoolPtrBounds (rootPoolEnv fe) := by
    have htc := hv.two_tableCap1_add_two_lt_pow
    have hpc := hv.poolCap_add_two_lt_pow
    have hdv1 := Nat.div_le_self fe.tableCap1 (max fe.slabSize 1)
    have hdv2 := Nat.div_le_self fe.poolCap (max fe.slabSize 1)
    refine ⟨?_, ?_, kv.hv2.tailDirCap_lt_pow.le⟩
    · dsimp only [maxRootSlabs, rootPoolEnv]
      omega
    · dsimp only [maxPoolSlabs, rootPoolEnv]
      omega
  have hcnt2_u : count = rootCountsOf fe s2.mem a.rootIdx := by
    have hc : count = rootCountsOf fe s.mem a.rootIdx := by
      dsimp only [rootCountsOf]
      split_ifs
      rfl
    exact hc.trans (congrFun kv.hcnt2_eq a.rootIdx).symm
  have hpool_cap2 : (∑ u ∈ range (rootPoolEnv fe).numRoots, rootCountsOf fe s2.mem u) + 1 ≤
      (rootPoolEnv fe).poolCap := by
    dsimp only [rootPoolEnv]
    rw [kv.hcnt2_eq]
    exact hpool_cap
  have hpool_pre : PoolPushBackPre w (rootPoolEnv fe, (a.rootIdx, (count, a.val))) s2 :=
    ⟨totalBits, V, rootCountsOf fe s2.mem, vals, kv.hv2.pool, kv.hv2.frontier_le, hptr,
      kv.hpool2, hu, hcnt2_u, hc_lt, hpool_cap2, hv_lt⟩
  obtain ⟨_, s3, _, hst3, hft3, _, hfr3, hwf3, hcp3_bd, hpool3, hdisj3⟩ :=
    (poolPushBack_framedTriple kv.hv2.pool kv.hwf2 kv.hv2.frontier_le hptr kv.hpool2 hu hcnt2_u
      hc_lt hpool_cap2 hv_lt).exists_eq
  have hv3 := kv.hv2.of_frontier hfr3.ge
  have hpf3 := pool_write_frame hv.w_eq fun off width hhi => hdisj3 off width (Or.inl hhi)
  have ⟨hbi_hal, hbrep3⟩ := rootInsert_prefix_slice hv hcore kv.hcore1 hu
    ((hpf3.2.2.1 a.rootIdx hu).trans (kv.hsl2_all a.rootIdx hu))
  refine ⟨s1, s2k, s2, s3, insCnt1, kv, hft3.mono le_rfl fun _ _ h => h.2, hst3, hv3, hwf3,
    hfr3.trans kv.hfr2, hpool_pre, (hpf3.2.1 a.rootIdx hu).2.trans kv.hins2_u,
    fun u hu' hne => (hpf3.2.1 u hu').2.trans (kv.hins2_oth u hu' hne),
    hpf3.1.trans kv.hcnt2_eq, (hpf3.2.2.2 a.rootIdx hu count hc_lt).1.trans kv.hkey2,
    (hpf3.2.2.2 a.rootIdx hu count hc_lt).2.trans kv.hquot2, fun u hu' i hi' hne =>
      ⟨(hpf3.2.2.2 u hu' i hi').1.trans (kv.hkq2_oth u hu' i hi' hne).1,
       (hpf3.2.2.2 u hu' i hi').2.trans (kv.hkq2_oth u hu' i hi' hne).2⟩,
    fun u hu' => (hpf3.2.2.1 u hu').trans (kv.hsl2_all u hu'), kv.hcnt2_eq ▸ hpool3, hbrep3,
    hbi_hal, ⟨totalBits, fe.nSlice, rootMapOf fe s1.mem a.rootIdx, hv3.slice hu, hbrep3,
      hbi_hal, hk, hc_lt.trans (Nat.lt_of_succ_lt hv.tableCap1_add_one_lt_pow)⟩,
    by
      rw [(Finset.sum_congr rfl fun u hu' =>
        (hpf3.2.1 u (Finset.mem_range.mp hu')).2).trans kv.hsum2]
      exact kv.hc1_bd,
    by
      rw [kv.hcnt2_eq, kv.hpot2] at hcp3_bd
      exact hcp3_bd,
    fun off width hdis => (hdisj3 off width (by
      dsimp only [rootPoolEnv, poolValBits]
      rcases hdis with h | h
      · exact Or.inl (by wram_omega)
      · exact Or.inr (Or.inr (by wram_omega)))).trans (kv.hdisj2_ext off width hdis)⟩

private structure RootInsertExec {U V n R p_min q_min p_max q_max w totalBits : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv}
    {a : RootInsertArgs} {vals : ℕ → ℕ → ℕ} {s s1 s2k s2 s3 : Memory.State} {insCnt1 : ℕ}
    (mid : RootInsertPrefix h fe a vals w totalBits s s1 s2k s2 s3 insCnt1)
    (s4 s5 s6 : Memory.State) : Prop where
  hft_all : Memory.FramedTriple w s (rootInsertGenProg (fe, a))
    (2362 * fe.tableCap1 + 46 * fe.slabSize + 2440)
    (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)) (fun () t => t = s6)
  hv4 : RootForestEnvValid w totalBits V fe s4
  hv5 : RootForestEnvValid w totalBits V fe s5
  hcr2 : (Memory.spec 0).clientResult s1 (readRootHdrGenProg (fe, 2 * a.rootIdx)) =
    readRootCount fe s.mem a.rootIdx
  hcs2 : (Memory.spec 0).clientState s1 (readRootHdrGenProg (fe, 2 * a.rootIdx)) = s1
  hst4 : (Memory.spec 0).clientState s3
    (btreeInsertGenProg (rootSliceEnv fe a.rootIdx, (a.key, readRootCount fe s.mem a.rootIdx))) = s4
  hst5 : (Memory.spec 0).clientState s4
    (writeRootHdrGenProg (fe, (2 * a.rootIdx, readRootCount fe s.mem a.rootIdx + 1))) = s5
  hc1_p : readRootCount fe s.mem a.rootIdx + 1 < 2 ^ fe.ptrBits
  hins1_p : insCnt1 + 1 < 2 ^ fe.ptrBits
  hwf6 : Memory.WellFormed w s6
  hfr6 : s6.frontier = s.frontier
  hsl4_eq : extractBTreeSlice (rootSliceEnv fe a.rootIdx) fe.nSlice s4.mem =
    btreeInsert (rootSliceEnv fe a.rootIdx).fpBits (rootSliceEnv fe a.rootIdx).valLaneBits
      (rootSliceEnv fe a.rootIdx).tMin
      (extractBTreeSlice (rootSliceEnv fe a.rootIdx) fe.nSlice s3.mem) a.key
      (readRootCount fe s.mem a.rootIdx)
  hdisj4 : ∀ off width, (off + width ≤ rootSliceOff fe a.rootIdx ∨
      rootSliceOff fe a.rootIdx + oneSliceBits fe ≤ off) →
    readBitsAt fe.streamBase off width w s4.mem =
      readBitsAt fe.streamBase off width w s3.mem
  hrc5_u : readBitsAt fe.streamBase (fe.forestBitOff + (2 * a.rootIdx) * fe.ptrBits) fe.ptrBits
    w s5.mem = readRootCount fe s.mem a.rootIdx + 1
  hoth5 : ∀ j < 2 * fe.numRoots, j ≠ 2 * a.rootIdx →
    readBitsAt fe.streamBase (fe.forestBitOff + j * fe.ptrBits) fe.ptrBits w s5.mem =
      readBitsAt fe.streamBase (fe.forestBitOff + j * fe.ptrBits) fe.ptrBits w s4.mem
  hdisj5 : ∀ off width, (off + width ≤ fe.forestBitOff ∨ rootSlicesOff fe ≤ off) →
    readBitsAt fe.streamBase off width w s5.mem = readBitsAt fe.streamBase off width w s4.mem
  hins6_u : readBitsAt fe.streamBase (fe.forestBitOff + (2 * a.rootIdx + 1) * fe.ptrBits)
    fe.ptrBits w s6.mem = insCnt1 + 1
  hoth6 : ∀ j < 2 * fe.numRoots, j ≠ 2 * a.rootIdx + 1 →
    readBitsAt fe.streamBase (fe.forestBitOff + j * fe.ptrBits) fe.ptrBits w s6.mem =
      readBitsAt fe.streamBase (fe.forestBitOff + j * fe.ptrBits) fe.ptrBits w s5.mem
  hdisj6 : ∀ off width, (off + width ≤ fe.forestBitOff ∨ rootSlicesOff fe ≤ off) →
    readBitsAt fe.streamBase off width w s6.mem = readBitsAt fe.streamBase off width w s5.mem
  hcost_all : memoryCost (rootInsertGenProg (fe, a)) s ≤
    memoryCost (rootCompactIfFullGenProg (fe, a.rootIdx)) s +
      memoryCost (poolPushBackGenProg (rootPoolEnv fe,
        (a.rootIdx, (readRootCount fe s.mem a.rootIdx, a.val)))) s2 + 2380

private theorem rootInsert_exec_hft {U V n R p_min q_min p_max q_max w totalBits : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv} {a : RootInsertArgs}
    {vals : ℕ → ℕ → ℕ} {s s1 s2k s2 s3 s4 s5 s6 : Memory.State} {insCnt1 : ℕ}
    (hv : RootForestEnvValid w totalBits V fe s)
    (mid : RootInsertPrefix h fe a vals w totalBits s s1 s2k s2 s3 insCnt1)
    {r2 : ℕ} {s2' : Memory.State}
    (hr2_res : (Memory.spec 0).clientResult s1 (readRootHdrGenProg (fe, 2 * a.rootIdx)) = r2)
    (hr2_st : (Memory.spec 0).clientState s1 (readRootHdrGenProg (fe, 2 * a.rootIdx)) = s2')
    (hft_r2 : Memory.FramedTriple w s1 (readRootHdrGenProg (fe, 2 * a.rootIdx)) 2 ∅
      fun r t => r = r2 ∧ t = s2')
    (hr2_cnt : r2 = readRootCount fe s.mem a.rootIdx) (hs2_eq : s2' = s1)
    (hst4 : (Memory.spec 0).clientState s3
      (btreeInsertGenProg (rootSliceEnv fe a.rootIdx, (a.key, readRootCount fe s.mem a.rootIdx))) =
      s4)
    (hft4 : Memory.FramedTriple w s3
      (btreeInsertGenProg (rootSliceEnv fe a.rootIdx, (a.key, readRootCount fe s.mem a.rootIdx)))
      2360 ((rootSliceEnv fe a.rootIdx).writeRegion totalBits) fun () t => t = s4)
    (hst5 : (Memory.spec 0).clientState s4
      (writeRootHdrGenProg (fe, (2 * a.rootIdx, readRootCount fe s.mem a.rootIdx + 1))) = s5)
    (hft5 : Memory.FramedTriple w s4
      (writeRootHdrGenProg (fe, (2 * a.rootIdx, readRootCount fe s.mem a.rootIdx + 1))) 4
      (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)) fun () t => t = s5)
    (hft6 : Memory.FramedTriple w s5 (writeRootHdrGenProg (fe, (2 * a.rootIdx + 1, insCnt1 + 1))) 4
      (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)) fun () t => t = s6) :
    Memory.FramedTriple w s (rootInsertGenProg (fe, a))
      (2362 * fe.tableCap1 + 46 * fe.slabSize + 2440)
      (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)) (fun () t => t = s6) := by
  have hft4' := hft4.frame_mono fun p hp => by
    dsimp only [BTreeSliceEnv.writeRegion, rootSliceEnv] at hp
    rw [← hv.w_eq] at hp
    exact hp
  dsimp only [rootInsertGenProg]
  refine (mid.kv.hft1.seq (c₂ := 46 * fe.slabSize + 2424) Set.Subset.rfl (by
    rw [mid.kv.hst1, mid.kv.hres1]
    refine (hft_r2.seq (c₂ := 46 * fe.slabSize + 2422) (Set.empty_subset _) (by
      rw [hr2_res, hr2_st, hr2_cnt, hs2_eq]
      refine (mid.kv.hft2k.seq (c₂ := 46 * fe.slabSize + 2418) Set.Subset.rfl (by
        rw [mid.kv.hst2k]
        refine (mid.kv.hft2q.seq (c₂ := 46 * fe.slabSize + 2414) Set.Subset.rfl (by
          rw [mid.kv.hst2q, mkRootPoolEnvGenProg_eq, pure_bind]
          refine (mid.hft3.seq (c₂ := 2368) Set.Subset.rfl (by
            rw [mid.hst3, mkRootSliceEnvGenProg_eq, pure_bind]
            refine (hft4'.seq (c₂ := 8) Set.Subset.rfl (by
              rw [hst4]
              exact (hft5.seq (c₂ := 4) Set.Subset.rfl (by
                rw [hst5]
                exact hft6)).mono (by omega) fun _ _ => id)).mono (by omega)
              fun _ _ => id)).mono (by omega)
            fun _ _ => id)).mono (by omega) fun _ _ => id)).mono (by omega)
        fun _ _ => id)).mono (by omega) fun _ _ => id)).mono (by omega) fun _ _ => id

private theorem rootInsert_exec_build {U V n R p_min q_min p_max q_max w totalBits : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv} {a : RootInsertArgs}
    {vals : ℕ → ℕ → ℕ} {s s1 s2k s2 s3 : Memory.State} {insCnt1 : ℕ}
    (hv : RootForestEnvValid w totalBits V fe s)
    (hcore : RootForestCoreRep h fe vals s.mem) (hu : a.rootIdx < fe.numRoots)
    (hc_lt : readRootCount fe s.mem a.rootIdx < fe.tableCap1)
    (mid : RootInsertPrefix h fe a vals w totalBits s s1 s2k s2 s3 insCnt1) :
    ∃ s4 s5 s6, RootInsertExec mid s4 s5 s6 := by
  set count := readRootCount fe s.mem a.rootIdx
  obtain ⟨r2, s2', hr2_res, hr2_st, hft_r2, _, hr2_eq, hs2_eq⟩ :=
    (readRootHdr_framedTriple mid.kv.hv1 (by omega : 2 * a.rootIdx < 2 * fe.numRoots)).exists_eq
  have hr2_cnt : r2 = count := hr2_eq.trans (hv.w_eq ▸ mid.kv.hrc2_eq)
  obtain ⟨_, _, _, _, _, _, hk_se, hcnt_vl⟩ := mid.hbi_pre
  obtain ⟨-, -, -, -, -, _, -, -, hns_lt, hvl_pow, -, -, -⟩ :=
    canonical_rootBTree_bounds (w := U) h Nat.lt_two_pow_self.le
  have hns_cap : fe.nSlice < 2 * (rootSliceEnv fe a.rootIdx).tMin ^ (hMaxBTree - 1) :=
    hcore.fe_eq ▸ hMaxBTree_eq ▸ hns_lt.trans hvl_pow
  obtain ⟨_, s4, _, hst4, hft4, _, hwf4, hfr4, hsl4_eq, _, hdisj4, _⟩ :=
    (btreeInsertGenProg_framedTriple (mid.hv3.slice hu) mid.hwf3 mid.hbrep3 mid.hbi_hal hns_cap
      hk_se hcnt_vl).exists_eq
  have hv4 := mid.hv3.of_frontier hfr4.ge
  have htc := hv.two_tableCap1_add_two_lt_pow
  have hc1_p : count + 1 < 2 ^ fe.ptrBits := by omega
  obtain ⟨_, s5, _, hst5, hft5, _, hwf5, hfr5, hrc5_u, hoth5, hdisj5⟩ :=
    (writeRootHdr_framedTriple hv4 hwf4 (by omega : 2 * a.rootIdx < 2 * fe.numRoots)
      hc1_p).exists_eq
  have hv5 := hv4.of_frontier hfr5.ge
  have hins_lt := mid.kv.hins1_lt
  have hins1_p : insCnt1 + 1 < 2 ^ fe.ptrBits := by omega
  obtain ⟨_, s6, _, _, hft6, _, hwf6, hfr6, hins6_u, hoth6, hdisj6⟩ :=
    (writeRootHdr_framedTriple hv5 hwf5 (by omega : 2 * a.rootIdx + 1 < 2 * fe.numRoots)
      hins1_p).exists_eq
  have hft_all := rootInsert_exec_hft hv mid hr2_res hr2_st
    (hft_r2.mono le_rfl fun _ _ h => h) hr2_cnt hs2_eq hst4 (hft4.mono le_rfl fun _ _ h => h.2)
    hst5 (hft5.mono le_rfl fun _ _ h => h.2) (hft6.mono le_rfl fun _ _ h => h.2)
  have hcost_all : memoryCost (rootInsertGenProg (fe, a)) s ≤
      memoryCost (rootCompactIfFullGenProg (fe, a.rootIdx)) s +
        memoryCost (poolPushBackGenProg (rootPoolEnv fe, (a.rootIdx, (count, a.val)))) s2 +
        2380 := by
    have hc2 := (framedTriple_iff_realization.mp hft_r2).2.1
    have hc4 := (framedTriple_iff_realization.mp hft4).2.1
    change memoryCost (btreeInsertGenProg (rootSliceEnv fe a.rootIdx, a.key, count)) s3 ≤ 2360
      at hc4
    have hc5 := (framedTriple_iff_realization.mp hft5).2.1
    have hc6 := (framedTriple_iff_realization.mp hft6).2.1
    dsimp only [rootInsertGenProg]
    rw [memoryCost_bind', mid.kv.hst1, mid.kv.hres1, memoryCost_bind', hr2_st, hs2_eq, hr2_res,
      hr2_cnt, memoryCost_bind', mid.kv.hst2k, memoryCost_writeBitsAtGenProg, memoryCost_bind',
      mid.kv.hst2q, memoryCost_writeBitsAtGenProg, mkRootPoolEnvGenProg_eq, pure_bind,
      memoryCost_bind', mid.hst3, mkRootSliceEnvGenProg_eq, pure_bind, memoryCost_bind', hst4,
      memoryCost_bind', hst5]
    omega
  refine ⟨s4, s5, s6, hft_all, hv4, hv5, hr2_res.trans hr2_cnt, hr2_st.trans hs2_eq, hst4, hst5,
    hc1_p, hins1_p, hwf6, hfr6.trans (hfr5.trans (hfr4.trans mid.hfr3)), hsl4_eq, hdisj4,
    hrc5_u, hoth5, hdisj5, hins6_u, hoth6, hdisj6, hcost_all⟩

private theorem rootInsert_key_inj_post {U V n R p_min q_min p_max q_max : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv}
    {vals : ℕ → ℕ → ℕ} {mem mem3 mem6 : ℕ → ℕ} {u₁ count k : ℕ}
    (hcore : RootForestCoreRep h fe vals mem) (hu : u₁ < fe.numRoots)
    (hmap_none : rootMapOf fe mem u₁ k = none) (hc_lt : count < fe.tableCap1)
    (hrc_eq : readRootCount fe mem u₁ = count) (hrc6_u : readRootCount fe mem6 u₁ = count + 1)
    (hrc6_oth : ∀ u < fe.numRoots, u ≠ u₁ → readRootCount fe mem6 u = readRootCount fe mem u)
    (hkey3_u : readRootKey fe mem3 u₁ count = k)
    (hkq3_oth : ∀ u < fe.numRoots, ∀ i < fe.tableCap1, (u ≠ u₁ ∨ i ≠ count) →
      readRootKey fe mem3 u i = readRootKey fe mem u i ∧
      readRootQuot fe mem3 u i = readRootQuot fe mem u i)
    (hkq6_s3 : ∀ u < fe.numRoots, ∀ i < fe.tableCap1,
      readRootKey fe mem6 u i = readRootKey fe mem3 u i ∧
      readRootQuot fe mem6 u i = readRootQuot fe mem3 u i) :
    ∀ u < fe.numRoots, ∀ i < readRootCount fe mem6 u, ∀ j < readRootCount fe mem6 u,
      readRootKey fe mem6 u i = readRootKey fe mem6 u j → i = j := by
  have hne_none : ∀ i < count, readRootKey fe mem u₁ i ≠ k := fun i hi heq => by
    have hfn := List.find?_eq_none.mp hmap_none i (List.mem_range.mpr (hrc_eq ▸ hi))
    simp only [beq_iff_eq] at hfn
    exact hfn heq
  intro u hu' i hi j hj heq
  rcases eq_or_ne u u₁ with rfl | hne
  · rw [hrc6_u] at hi hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl <;>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
    · rw [(hkq6_s3 u hu i (hi'.trans hc_lt)).1,
        (hkq3_oth u hu i (hi'.trans hc_lt) (Or.inr hi'.ne)).1,
        (hkq6_s3 u hu j (hj'.trans hc_lt)).1,
        (hkq3_oth u hu j (hj'.trans hc_lt) (Or.inr hj'.ne)).1] at heq
      exact hcore.key_inj u hu i (hrc_eq ▸ hi') j (hrc_eq ▸ hj') heq
    · rw [(hkq6_s3 u hu i (hi'.trans hc_lt)).1,
        (hkq3_oth u hu i (hi'.trans hc_lt) (Or.inr hi'.ne)).1,
        (hkq6_s3 u hu _ hc_lt).1, hkey3_u] at heq
      exact absurd heq (hne_none i hi')
    · rw [(hkq6_s3 u hu _ hc_lt).1, hkey3_u, (hkq6_s3 u hu j (hj'.trans hc_lt)).1,
        (hkq3_oth u hu j (hj'.trans hc_lt) (Or.inr hj'.ne)).1] at heq
      exact absurd heq.symm (hne_none j hj')
    · rfl
  · have hrc_tc := rootCount_le_tc hcore hu'
    have hrc_u := hrc6_oth u hu' hne
    rw [(hkq6_s3 u hu' i ((hrc_u ▸ hi).trans_le hrc_tc)).1,
      (hkq3_oth u hu' i ((hrc_u ▸ hi).trans_le hrc_tc) (Or.inl hne)).1,
      (hkq6_s3 u hu' j ((hrc_u ▸ hj).trans_le hrc_tc)).1,
      (hkq3_oth u hu' j ((hrc_u ▸ hj).trans_le hrc_tc) (Or.inl hne)).1] at heq
    exact hcore.key_inj u hu' i (hrc_u ▸ hi) j (hrc_u ▸ hj) heq

private structure RootInsertPostMaps {U V n R p_min q_min p_max q_max w totalBits : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv}
    {a : RootInsertArgs} {vals : ℕ → ℕ → ℕ} {s s1 s2k s2 s3 s4 s5 s6 : Memory.State}
    {insCnt1 : ℕ} (mid : RootInsertPrefix h fe a vals w totalBits s s1 s2k s2 s3 insCnt1)
    (ex : RootInsertExec mid s4 s5 s6) : Prop where
  hkq6_s3 : ∀ u < fe.numRoots, ∀ i < fe.tableCap1,
    readRootKey fe s6.mem u i = readRootKey fe s3.mem u i ∧
    readRootQuot fe s6.mem u i = readRootQuot fe s3.mem u i
  hrc6_u : readRootCount fe s6.mem a.rootIdx = readRootCount fe s.mem a.rootIdx + 1
  hrc6_oth : ∀ u < fe.numRoots, u ≠ a.rootIdx →
    readRootCount fe s6.mem u = readRootCount fe s.mem u
  hcnt6 : rootCountsOf fe s6.mem =
    Function.update (rootCountsOf fe s.mem) a.rootIdx (readRootCount fe s.mem a.rootIdx + 1)
  hins6_u' : readRootInsCount fe s6.mem a.rootIdx = insCnt1 + 1
  hins6_oth : ∀ u < fe.numRoots, u ≠ a.rootIdx →
    readRootInsCount fe s6.mem u = readRootInsCount fe s3.mem u
  hslices6 : ∀ u < fe.numRoots,
    extractBTreeSlice (rootSliceEnv fe u) fe.nSlice s6.mem =
      extractBTreeSlice (rootSliceEnv fe u) fe.nSlice s4.mem
  hmap6_u : rootMapOf fe s6.mem a.rootIdx =
    Function.update (rootMapOf fe s.mem a.rootIdx) a.key (some (readRootCount fe s.mem a.rootIdx))
  hmap6_oth : ∀ u < fe.numRoots, u ≠ a.rootIdx → rootMapOf fe s6.mem u = rootMapOf fe s.mem u
  hpool6 : RootPoolRep V (rootPoolEnv fe) (rootCountsOf fe s6.mem)
    (Function.update vals a.rootIdx
      (Function.update (vals a.rootIdx) (readRootCount fe s.mem a.rootIdx) a.val)) s6.mem
  hpot6 : rootPoolPot (rootPoolEnv fe) (rootCountsOf fe s6.mem) s6.mem =
    rootPoolPot (rootPoolEnv fe)
      (Function.update (rootCountsOf fe s.mem) a.rootIdx (readRootCount fe s.mem a.rootIdx + 1))
      s3.mem
  hsum6 : (∑ u ∈ range fe.numRoots, readRootInsCount fe s6.mem u) =
    (∑ u ∈ range fe.numRoots, readRootInsCount fe s3.mem u) + 1

private theorem rootInsert_post_hdr {U V n R p_min q_min p_max q_max w totalBits : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv} {a : RootInsertArgs}
    {vals : ℕ → ℕ → ℕ} {s s1 s2k s2 s3 s4 s5 s6 : Memory.State} {insCnt1 : ℕ}
    (hv : RootForestEnvValid w totalBits V fe s)
    (hu : a.rootIdx < fe.numRoots)
    (mid : RootInsertPrefix h fe a vals w totalBits s s1 s2k s2 s3 insCnt1)
    (ex : RootInsertExec mid s4 s5 s6) :
    readRootCount fe s6.mem a.rootIdx = readRootCount fe s.mem a.rootIdx + 1 ∧
    (∀ u < fe.numRoots, u ≠ a.rootIdx → readRootCount fe s6.mem u = readRootCount fe s.mem u) ∧
    readRootInsCount fe s6.mem a.rootIdx = insCnt1 + 1 ∧
    (∀ u < fe.numRoots, u ≠ a.rootIdx →
      readRootInsCount fe s6.mem u = readRootInsCount fe s3.mem u) := by
  have hsf4 := slice_write_frame (V := V) hv.w_eq hu ex.hdisj4
  refine ⟨by rw [readRootCount, rootCountOff, ← hv.w_eq,
      ex.hoth6 (2 * a.rootIdx) (by omega) (by omega), ex.hrc5_u],
    fun u hu' hne => by
      have h4 : readRootCount fe s4.mem u = readRootCount fe s.mem u := by
        rw [(hsf4.2.1 u hu').1]
        simpa only [rootCountsOf, ite_eq_left hu'] using congrFun mid.hcnt3_eq u
      rw [readRootCount, rootCountOff, ← hv.w_eq, ex.hoth6 (2 * u) (by omega) (by omega),
        ex.hoth5 (2 * u) (by omega) (by omega), ← rootCountOff, hv.w_eq, ← readRootCount, h4],
    by
      rw [readRootInsCount, rootInsCountOff, ← hv.w_eq]
      exact ex.hins6_u,
    fun u hu' hne => by
      rw [readRootInsCount, rootInsCountOff, ← hv.w_eq, ex.hoth6 (2 * u + 1) (by omega) (by omega),
        ex.hoth5 (2 * u + 1) (by omega) (by omega), ← rootInsCountOff, hv.w_eq,
        ← readRootInsCount, (hsf4.2.1 u hu').2]⟩

private theorem rootInsert_post_sum {U V n R p_min q_min p_max q_max w totalBits : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv} {a : RootInsertArgs}
    {vals : ℕ → ℕ → ℕ} {s s1 s2k s2 s3 s4 s5 s6 : Memory.State} {insCnt1 : ℕ}
    (hv : RootForestEnvValid w totalBits V fe s) (hu : a.rootIdx < fe.numRoots)
    (mid : RootInsertPrefix h fe a vals w totalBits s s1 s2k s2 s3 insCnt1)
    (ex : RootInsertExec mid s4 s5 s6)
    (hins6_u' : readRootInsCount fe s6.mem a.rootIdx = insCnt1 + 1)
    (hins6_oth : ∀ u < fe.numRoots, u ≠ a.rootIdx →
      readRootInsCount fe s6.mem u = readRootInsCount fe s3.mem u) :
    let count := readRootCount fe s.mem a.rootIdx
    let vals' := Function.update vals a.rootIdx (Function.update (vals a.rootIdx) count a.val)
    RootPoolRep V (rootPoolEnv fe)
      (Function.update (rootCountsOf fe s.mem) a.rootIdx (count + 1)) vals' s4.mem ∧
    rootPoolPot (rootPoolEnv fe)
      (Function.update (rootCountsOf fe s.mem) a.rootIdx (count + 1)) s4.mem =
      rootPoolPot (rootPoolEnv fe)
        (Function.update (rootCountsOf fe s.mem) a.rootIdx (count + 1)) s3.mem ∧
    (∑ u ∈ range fe.numRoots, readRootInsCount fe s6.mem u) =
      (∑ u ∈ range fe.numRoots, readRootInsCount fe s3.mem u) + 1 := by
  have hslice_le : a.rootIdx * oneSliceBits fe + oneSliceBits fe ≤ fe.numRoots * oneSliceBits fe :=
    Nat.succ_mul a.rootIdx (oneSliceBits fe) ▸ Nat.mul_le_mul_right (oneSliceBits fe) hu
  have hdisj4_pool : ∀ off width, rootPoolOff fe ≤ off →
      readBitsAt fe.streamBase off width fe.w s4.mem =
        readBitsAt fe.streamBase off width fe.w s3.mem := fun off width hlo => by
    rw [← hv.w_eq]
    exact ex.hdisj4 _ _ (Or.inr (by wram_omega [hslice_le, hlo]))
  have hu_mem := Finset.mem_range.mpr hu
  have her : ∑ u ∈ (range fe.numRoots).erase a.rootIdx, readRootInsCount fe s6.mem u =
      ∑ u ∈ (range fe.numRoots).erase a.rootIdx, readRootInsCount fe s3.mem u :=
    Finset.sum_congr rfl fun u hu' =>
      hins6_oth u (Finset.mem_range.mp (Finset.mem_of_mem_erase hu')) (Finset.ne_of_mem_erase hu')
  refine ⟨mid.hpool3.congr
      (fun idx _ => by
        dsimp only [readDirField, rootPoolEnv]
        exact hdisj4_pool _ _ (by wram_omega))
      (fun p _ => by
        dsimp only [readPoolSlot, rootPoolEnv]
        exact hdisj4_pool _ _ (by wram_omega)),
    Finset.sum_congr rfl fun u _ => by
      dsimp only [readDirField, rootPoolEnv]
      rw [hdisj4_pool _ _ (by wram_omega)],
    ?_⟩
  rw [← Finset.add_sum_erase _ _ hu_mem, ← Finset.add_sum_erase _ _ hu_mem, her, hins6_u',
    mid.hins3_u]
  omega

private theorem rootInsert_post_maps {U V n R p_min q_min p_max q_max w totalBits : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv} {a : RootInsertArgs}
    {vals : ℕ → ℕ → ℕ} {s s1 s2k s2 s3 s4 s5 s6 : Memory.State} {insCnt1 : ℕ}
    (hv : RootForestEnvValid w totalBits V fe s)
    (hcore : RootForestCoreRep h fe vals s.mem) (hu : a.rootIdx < fe.numRoots)
    (hmap_none : rootMapOf fe s.mem a.rootIdx a.key = none)
    (hc_lt : readRootCount fe s.mem a.rootIdx < fe.tableCap1)
    (mid : RootInsertPrefix h fe a vals w totalBits s s1 s2k s2 s3 insCnt1)
    (ex : RootInsertExec mid s4 s5 s6) :
    RootInsertPostMaps mid ex := by
  set count := readRootCount fe s.mem a.rootIdx
  have hsf4 := slice_write_frame (V := V) hv.w_eq hu ex.hdisj4
  have hhf5 := hdr_write_frame (V := V) hv.w_eq
    fun off width hlo => ex.hdisj5 off width (Or.inr hlo)
  have hhf6 := hdr_write_frame (V := V) hv.w_eq
    fun off width hlo => ex.hdisj6 off width (Or.inr hlo)
  obtain ⟨hrc6_u, hrc6_oth, hins6_u', hins6_oth⟩ := rootInsert_post_hdr hv hu mid ex
  have hkq6_s3 : ∀ u < fe.numRoots, ∀ i < fe.tableCap1,
      readRootKey fe s6.mem u i = readRootKey fe s3.mem u i ∧
      readRootQuot fe s6.mem u i = readRootQuot fe s3.mem u i := fun u hu' i hi' =>
    ⟨((hhf6.2.1 u hu' i).1.trans (hhf5.2.1 u hu' i).1).trans (hsf4.2.2.1 u hu' i hi').1,
      ((hhf6.2.1 u hu' i).2.trans (hhf5.2.1 u hu' i).2).trans (hsf4.2.2.1 u hu' i hi').2⟩
  have hcnt6 : rootCountsOf fe s6.mem =
      Function.update (rootCountsOf fe s.mem) a.rootIdx (count + 1) := by
    funext u
    rcases eq_or_ne u a.rootIdx with rfl | hne
    · dsimp only [rootCountsOf]
      rw [ite_eq_left hu, Function.update_self, hrc6_u]
    · simp only [Function.update_of_ne hne, rootCountsOf]
      split_ifs with hu'
      · exact hrc6_oth u hu' hne
      · rfl
  have hmap6_u : rootMapOf fe s6.mem a.rootIdx =
      Function.update (rootMapOf fe s.mem a.rootIdx) a.key (some count) :=
    rootMapOf_insert_eq rfl hrc6_u (fun i hi => (hkq6_s3 a.rootIdx hu i (hi.trans hc_lt)).1.trans
      (mid.hkq3_oth a.rootIdx hu i (hi.trans hc_lt) (Or.inr hi.ne)).1)
      ((hkq6_s3 a.rootIdx hu count hc_lt).1.trans mid.hkey3_u) hmap_none
  have hmap6_oth : ∀ u < fe.numRoots, u ≠ a.rootIdx →
      rootMapOf fe s6.mem u = rootMapOf fe s.mem u := fun u hu' hne => by
    have hrc_tc := rootCount_le_tc hcore hu'
    dsimp only [rootMapOf]
    rw [hrc6_oth u hu' hne]
    exact rootMapPrefix_congr fun i hi => (hkq6_s3 u hu' i (hi.trans_le hrc_tc)).1.trans
      (mid.hkq3_oth u hu' i (hi.trans_le hrc_tc) (Or.inl hne)).1
  obtain ⟨hpool4, hpot4, hsum6⟩ := rootInsert_post_sum hv hu mid ex hins6_u' hins6_oth
  exact ⟨hkq6_s3, hrc6_u, hrc6_oth, hcnt6, hins6_u', hins6_oth,
    fun u hu' => (hhf6.1 u hu').trans (hhf5.1 u hu'), hmap6_u, hmap6_oth,
    hcnt6 ▸ hhf6.2.2.1 _ _ (hhf5.2.2.1 _ _ hpool4),
    by rw [hcnt6, hhf6.2.2.2 _, hhf5.2.2.2 _, hpot4], hsum6⟩

private theorem rootInsert_core_post {U V n R p_min q_min p_max q_max w totalBits : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv} {a : RootInsertArgs}
    {vals : ℕ → ℕ → ℕ} {s s1 s2k s2 s3 s4 s5 s6 : Memory.State} {insCnt1 : ℕ}
    (hv : RootForestEnvValid w totalBits V fe s)
    (hcore : RootForestCoreRep h fe vals s.mem) (hu : a.rootIdx < fe.numRoots)
    (hq_P : a.quot < (canonicalSchedule h).quotUniv 1)
    (hmap_none : rootMapOf fe s.mem a.rootIdx a.key = none)
    (hc_lt : readRootCount fe s.mem a.rootIdx < fe.tableCap1)
    (mid : RootInsertPrefix h fe a vals w totalBits s s1 s2k s2 s3 insCnt1)
    (ex : RootInsertExec mid s4 s5 s6) (pm : RootInsertPostMaps mid ex)
    (hvalid4 : ValidRootSlice (canonicalSchedule h) (insCnt1 + 1)
      (extractBTreeSlice (rootSliceEnv fe a.rootIdx) fe.nSlice s4.mem)
      (Function.update (rootMapOf fe s.mem a.rootIdx) a.key
        (some (readRootCount fe s.mem a.rootIdx)))) :
    let count := readRootCount fe s.mem a.rootIdx
    let vals' := Function.update vals a.rootIdx (Function.update (vals a.rootIdx) count a.val)
    RootForestCoreRep h fe vals' s6.mem ∧
    (∀ off width, (off + width ≤ fe.forestBitOff ∨ fe.forestBitOff + rootForestBits fe ≤ off) →
      readBitsAt fe.streamBase off width w s6.mem =
        readBitsAt fe.streamBase off width w s.mem) := by
  have hsf4 := slice_write_frame (V := V) hv.w_eq hu ex.hdisj4
  refine ⟨⟨hcore.fe_eq, pm.hpool6, fun u hu' => ?_, fun u hu' i hi => ?_,
    rootInsert_key_inj_post hcore hu hmap_none hc_lt rfl pm.hrc6_u pm.hrc6_oth mid.hkey3_u
      mid.hkq3_oth pm.hkq6_s3, fun u hu' => ?_⟩, ?_⟩
  · rcases eq_or_ne u a.rootIdx with rfl | hne
    · rw [pm.hins6_u']
      exact mid.kv.hins1_lt
    · rw [pm.hins6_oth u hu' hne, mid.hins3_oth u hu' hne]
      exact hcore.insCount_le u hu'
  · rcases eq_or_ne u a.rootIdx with rfl | hne
    · rw [pm.hrc6_u] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
      · rw [(pm.hkq6_s3 a.rootIdx hu i (hi'.trans hc_lt)).2,
          (mid.hkq3_oth a.rootIdx hu i (hi'.trans hc_lt) (Or.inr hi'.ne)).2]
        exact hcore.quot_lt a.rootIdx hu i hi'
      · rw [(pm.hkq6_s3 a.rootIdx hu _ hc_lt).2, mid.hquot3_u]
        exact hq_P
    · have hrc_u := pm.hrc6_oth u hu' hne
      have hi_tc := (hrc_u ▸ hi).trans_le (rootCount_le_tc hcore hu')
      rw [(pm.hkq6_s3 u hu' i hi_tc).2, (mid.hkq3_oth u hu' i hi_tc (Or.inl hne)).2]
      exact hcore.quot_lt u hu' i (hrc_u ▸ hi)
  · rcases eq_or_ne u a.rootIdx with rfl | hne
    · rw [pm.hins6_u', pm.hslices6 a.rootIdx hu, pm.hmap6_u]
      exact hvalid4
    · rw [pm.hins6_oth u hu' hne, mid.hins3_oth u hu' hne, ← mid.kv.hins1_oth u hu' hne,
        pm.hslices6 u hu', hsf4.2.2.2.2.1 u hu' hne, mid.hsl3_all u hu', pm.hmap6_oth u hu' hne,
        ← mid.kv.hmap1 u hu']
      exact mid.kv.hcore1.slice_valid u hu'
  · have hslice_le :
        a.rootIdx * oneSliceBits fe + oneSliceBits fe ≤ fe.numRoots * oneSliceBits fe :=
      Nat.succ_mul a.rootIdx (oneSliceBits fe) ▸ Nat.mul_le_mul_right (oneSliceBits fe) hu
    exact fun off width hdis => (ex.hdisj6 off width (hdis.elim (fun _ => Or.inl (by omega))
      (fun _ => Or.inr (by wram_omega)))).trans ((ex.hdisj5 off width (hdis.elim
      (fun _ => Or.inl (by omega)) (fun _ => Or.inr (by wram_omega)))).trans
      ((ex.hdisj4 off width (hdis.elim (fun _ => Or.inl (by wram_omega))
        (fun _ => Or.inr (by wram_omega [hslice_le])))).trans (mid.hdisj3 off width hdis)))

/-- Uniform parameter-free `Realizes .exact` certificate (`work = 0`) for `rootInsertGenProg`. -/
theorem realizes_rootInsertGen :
    Realizes .exact rootInsertGenProg encode encode RootInsertPre (fun _ _ => 0) := by
  realize [realizes_rootCompactIfFullGen, realizes_readRootHdrGen, realizes_writeBitsAtGen,
    realizes_mkRootPoolEnvGen, realizes_poolPushBackGen, realizes_mkRootSliceEnvGen,
    realizes_btreeInsertGen, realizes_writeRootHdrGen]
  all_goals
    rcases d with ⟨fe, a⟩
    obtain ⟨U, V, n, R, p_min, q_min, p_max, q_max, totalBits, vals, hreg, hv, hcore, hu, hk,
      hq_bits, hv_lt, hc_lt, hpool_cap⟩ := h
    have har := rootForestEnvValid_arith hv
    have hsub := rootForest_subterms_lt_pow hv
    obtain ⟨s1, s2k, s2, s3, insCnt1, mid⟩ :=
      rootInsert_prefix_build hv hmem hcore hu hk hq_bits hv_lt hc_lt hpool_cap
    obtain ⟨s4, s5, s6, ex⟩ := rootInsert_exec_build hv hcore hu hc_lt mid
    have hakq := rootKeyQuot_access_ok mid.kv.hv1 hu hc_lt
    have hc_lt_w : readRootCount fe s.mem a.rootIdx < 2 ^ fe.w :=
      hc_lt.trans (Nat.lt_trans (Nat.lt_succ_self _) hsub.2.2.2.2.2.2.2.2.2.2.1)
    have hmul_cnt : a.rootIdx * fe.tableCap1 + readRootCount fe s.mem a.rootIdx <
        fe.numRoots * fe.tableCap1 := by stride_omega
    have hmul_k := Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := fe.fpBits) hmul_cnt
    have hmul_q := Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := fe.quot1Bits) hmul_cnt
    rcases hv.w_eq with rfl
    have hnm := hv.nodeMetaBits_le
    have hk_w : a.key < 2 ^ fe.w :=
      hk.trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega))
    have hq_w : a.quot < 2 ^ fe.w :=
      hq_bits.trans_le (Nat.pow_le_pow_right Nat.two_pos hv.quot1Bits_le)
    have hv_w : a.val < 2 ^ fe.w :=
      hv_lt.trans_le (har.2.2.2.2.2.2.2.2.trans (Nat.pow_le_pow_right Nat.two_pos hv.valBits_le))
    dsimp only [RootCompactIfFullPre, ReadRootHdrPre, MkRootPoolEnvPre, MkRootSliceEnvPre,
      WriteRootHdrPre, Fits]
    try rw [mid.kv.hst1]
    try rw [mid.kv.hres1]
    try rw [ex.hcs2]
    try rw [ex.hcr2]
    try rw [mid.kv.hst2k]
    try rw [mid.kv.hst2q]
    try rw [clientState_mkRootPoolEnvGenProg]
    try rw [clientResult_mkRootPoolEnvGenProg]
    try rw [mid.hst3]
    try rw [clientState_mkRootSliceEnvGenProg]
    try rw [clientResult_mkRootSliceEnvGenProg]
    try rw [ex.hst4]
    try rw [ex.hst5]
    first
    | exact ⟨U, V, n, R, p_min, q_min, p_max, q_max, totalBits, vals, hreg, hv, hcore, hu⟩
    | exact ⟨totalBits, V, mid.kv.hv1, by omega⟩ | exact ⟨totalBits, V, mid.kv.hv2⟩
    | exact hakq.1 | exact hakq.2.1
    | exact (rootKeyQuot_access_ok mid.kv.hv2k hu hc_lt).2.2.2.1
    | exact hakq.2.2.2.2.1
    | exact mid.hpre_pool | exact mid.hbi_pre | exact ⟨totalBits, V, mid.hv3, hu⟩
    | exact ⟨totalBits, V, ex.hv4, by omega, ex.hc1_p⟩
    | exact ⟨totalBits, V, ex.hv5, by omega, ex.hins1_p⟩
    | exact ex.hins1_p.trans_le (Nat.pow_le_pow_right Nat.two_pos hv.ptrBits_le)
    | exact ex.hc1_p.trans_le (Nat.pow_le_pow_right Nat.two_pos hv.ptrBits_le)
    | omega
    | wram_omega [hmul_cnt, hmul_k, hmul_q, hv.forestEnd_lt_totalBits, hv.totalBits_le_pow,
        Nat.le_mul_of_pos_left (oneSliceBits fe) hv.numRoots_pos]

private theorem rootInsert_query_post {U V n R p_min q_min p_max q_max : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv}
    {rootsTbl :
      Fin ((canonicalSchedule h).numNodes 1) →
        StorageTable ((canonicalSchedule h).idBits 1) ((canonicalSchedule h).tableCap 1)
          ((canonicalSchedule h).quotUniv 1) (canonicalSchedule h).valBound}
    {vals : ℕ → ℕ → ℕ} {mem mem6 : ℕ → ℕ}
    (hcore : RootForestCoreRep h fe vals mem)
    (hq_tbl : ∀ u₁ k, Option.map (fun p => (p.1.val, p.2.val)) ((rootsTbl u₁).query k) =
      Option.map (fun idx => (readRootQuot fe mem u₁.val idx, vals u₁.val idx))
        (rootMapOf fe mem u₁.val k.val))
    {u₁ : Fin ((canonicalSchedule h).numNodes 1)} {k : Fin (2 ^ (canonicalSchedule h).idBits 1)}
    {qv : Fin ((canonicalSchedule h).quotUniv 1) × Fin (canonicalSchedule h).valBound}
    {hcap_u : (rootsTbl u₁).tableMeta.dom.card < (canonicalSchedule h).tableCap 1}
    {hk_fresh : k ∉ (rootsTbl u₁).tableMeta.dom}
    (hc_lt : readRootCount fe mem u₁.val < fe.tableCap1)
    (hmap6_u : rootMapOf fe mem6 u₁.val =
      Function.update (rootMapOf fe mem u₁.val) k.val (some (readRootCount fe mem u₁.val)))
    (hmap6_oth : ∀ u < fe.numRoots, u ≠ u₁.val → rootMapOf fe mem6 u = rootMapOf fe mem u)
    (hquot6_u : readRootQuot fe mem6 u₁.val (readRootCount fe mem u₁.val) = qv.1.val)
    (hquot6_oth : ∀ u < fe.numRoots, ∀ i < fe.tableCap1,
      (u ≠ u₁.val ∨ i ≠ readRootCount fe mem u₁.val) →
      readRootQuot fe mem6 u i = readRootQuot fe mem u i) :
    ∀ u' k', Option.map (fun p => (p.1.val, p.2.val))
        ((Function.update rootsTbl u₁ ((rootsTbl u₁).insert k qv hcap_u hk_fresh) u').query k') =
      Option.map (fun idx => (readRootQuot fe mem6 u'.val idx,
          Function.update vals u₁.val (Function.update (vals u₁.val)
            (readRootCount fe mem u₁.val) qv.2.val) u'.val idx))
        (rootMapOf fe mem6 u'.val k'.val) := by
  have hfe := hcore.fe_eq
  have hu : u₁.val < fe.numRoots := hfe ▸ u₁.isLt
  intro u' k'
  rcases eq_or_ne u' u₁ with rfl | hne_u
  · rw [Function.update_self, StorageTable.query_insert, hmap6_u]
    rcases eq_or_ne k' k with rfl | hne_k
    · rw [Function.update_self, Function.update_self, Function.update_self,
        Option.map_some, Option.map_some, hquot6_u, Function.update_self]
    · have hne_kv : k'.val ≠ k.val := fun heq => hne_k (Fin.ext heq)
      rw [Function.update_of_ne hne_k, Function.update_of_ne hne_kv, hq_tbl u' k']
      rcases hm' : rootMapOf fe mem u'.val k'.val with _ | idx
      · rw [Option.map_none, Option.map_none]
      · obtain ⟨hidx_cnt, _⟩ := (rootMapPrefix_eq_some_iff (hcore.key_inj u'.val hu)).mp hm'
        rw [Option.map_some, Option.map_some,
          hquot6_oth u'.val hu idx (hidx_cnt.trans hc_lt) (Or.inr hidx_cnt.ne),
          Function.update_self, Function.update_of_ne hidx_cnt.ne]
  · have hu' : u'.val < fe.numRoots := hfe ▸ u'.isLt
    have hne_uv : u'.val ≠ u₁.val := fun heq => hne_u (Fin.ext heq)
    rw [Function.update_of_ne hne_u, hmap6_oth u'.val hu' hne_uv, hq_tbl u' k']
    rcases hm' : rootMapOf fe mem u'.val k'.val with _ | idx
    · rw [Option.map_none, Option.map_none]
    · obtain ⟨hidx_cnt, _⟩ := (rootMapPrefix_eq_some_iff (hcore.key_inj u'.val hu')).mp hm'
      have hidx_tc := hidx_cnt.trans_le (rootCount_le_tc hcore hu')
      rw [Option.map_some, Option.map_some,
        hquot6_oth u'.val hu' idx hidx_tc (Or.inl hne_uv), Function.update_of_ne hne_uv]

private theorem rootInsert_valid4 {U V n R p_min q_min p_max q_max w totalBits : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv} {a : RootInsertArgs}
    {vals : ℕ → ℕ → ℕ} {s s1 s2k s2 s3 s4 s5 s6 : Memory.State} {insCnt1 : ℕ}
    (hv : RootForestEnvValid w totalBits V fe s)
    (hcore : RootForestCoreRep h fe vals s.mem) (hu : a.rootIdx < fe.numRoots)
    (hk : a.key < 2 ^ fe.fpBits) (hc_lt : readRootCount fe s.mem a.rootIdx < fe.tableCap1)
    (mid : RootInsertPrefix h fe a vals w totalBits s s1 s2k s2 s3 insCnt1)
    (ex : RootInsertExec mid s4 s5 s6) :
    ValidRootSlice (canonicalSchedule h) (insCnt1 + 1)
      (extractBTreeSlice (rootSliceEnv fe a.rootIdx) fe.nSlice s4.mem)
      (Function.update (rootMapOf fe s.mem a.rootIdx) a.key
        (some (readRootCount fe s.mem a.rootIdx))) := by
  have hfe := hcore.fe_eq
  have hfp_eq : rootBTreeFpBits (canonicalSchedule h) = fe.fpBits :=
    (congrArg RootForestEnv.fpBits hfe).symm
  have hvl_eq : rootBTreeValLaneBits (canonicalSchedule h) = fe.valLaneBits :=
    (congrArg RootForestEnv.valLaneBits hfe).symm
  have htm_eq : rootBTreeTMin (canonicalSchedule h) = fe.tMin :=
    (congrArg RootForestEnv.tMin hfe).symm
  have htc_eq : (canonicalSchedule h).tableCap 1 = fe.tableCap1 :=
    (congrArg RootForestEnv.tableCap1 hfe).symm
  have hins_spec := (mid.kv.hcore1.slice_valid a.rootIdx hu).insert_spec h
    (htc_eq ▸ mid.kv.hcore1.insCount_le a.rootIdx hu) (hfp_eq ▸ hk)
    (hvl_eq ▸ hc_lt.trans (Nat.lt_of_succ_lt hv.tableCap1_add_one_lt_pow))
  have hsl4 := ex.hsl4_eq
  dsimp only [rootSliceEnv] at hsl4
  have hvs := hins_spec.2
  rw [hfp_eq, hvl_eq, htm_eq, ← mid.hsl3_all a.rootIdx hu] at hvs
  dsimp only [rootSliceEnv] at hvs ⊢
  rw [← hsl4, mid.kv.hmap1 a.rootIdx hu, mid.kv.hins1_eq] at hvs
  exact hvs

private theorem rootInsert_pot_post {U V n R p_min q_min p_max q_max w totalBits : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv} {a : RootInsertArgs}
    {vals : ℕ → ℕ → ℕ} {s s1 s2k s2 s3 s4 s5 s6 : Memory.State} {insCnt1 : ℕ}
    (mid : RootInsertPrefix h fe a vals w totalBits s s1 s2k s2 s3 insCnt1)
    (ex : RootInsertExec mid s4 s5 s6) (pm : RootInsertPostMaps mid ex) :
    memoryCost (rootInsertGenProg (fe, a)) s + rootForestPot fe s6.mem ≤
      rootForestPot fe s.mem + 5100 := by
  have := ex.hcost_all
  have := mid.hc1_bd
  have := mid.hcp_bd
  have hpot_diff : memoryCost (poolPushBackGenProg (rootPoolEnv fe,
        (a.rootIdx, (readRootCount fe s.mem a.rootIdx, a.val)))) s2 +
      100 * rootPoolPot (rootPoolEnv fe)
        (Function.update (rootCountsOf fe s.mem) a.rootIdx
          (readRootCount fe s.mem a.rootIdx + 1)) s3.mem ≤
      100 * rootPoolPot (rootPoolEnv fe) (rootCountsOf fe s.mem) s.mem + 200 := by
    omega
  dsimp only [rootForestPot]
  rw [pm.hpot6, pm.hsum6]
  omega

attribute [irreducible] rootInsertGenProg

private theorem rootInsert_core_framedTriple {U V n R p_min q_min p_max q_max w totalBits : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv} {a : RootInsertArgs}
    {vals : ℕ → ℕ → ℕ} {s : Memory.State} (hv : RootForestEnvValid w totalBits V fe s)
    (hwf : Memory.WellFormed w s) (hcore : RootForestCoreRep h fe vals s.mem)
    (hu : a.rootIdx < fe.numRoots) (hk : a.key < 2 ^ fe.fpBits)
    (hq_bits : a.quot < 2 ^ fe.quot1Bits) (hv_lt : a.val < V)
    (hc_lt : readRootCount fe s.mem a.rootIdx < fe.tableCap1)
    (hpool_le : (∑ u ∈ range fe.numRoots, rootCountsOf fe s.mem u) + 1 ≤ fe.poolCap)
    (hq_P : a.quot < (canonicalSchedule h).quotUniv 1)
    (hmap_none : rootMapOf fe s.mem a.rootIdx a.key = none) :
    Memory.FramedTriple w s (rootInsertGenProg (fe, a))
      (2362 * fe.tableCap1 + 46 * fe.slabSize + 2440)
      (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)) fun () t =>
      Memory.WellFormed w t ∧ t.frontier = s.frontier ∧
      memoryCost (rootInsertGenProg (fe, a)) s + rootForestPot fe t.mem ≤
        rootForestPot fe s.mem + 5100 ∧
      RootForestCoreRep h fe (Function.update vals a.rootIdx
        (Function.update (vals a.rootIdx) (readRootCount fe s.mem a.rootIdx) a.val)) t.mem ∧
      (∀ off width,
        (off + width ≤ fe.forestBitOff ∨ fe.forestBitOff + rootForestBits fe ≤ off) →
        readBitsAt fe.streamBase off width w t.mem =
          readBitsAt fe.streamBase off width w s.mem) ∧
      rootMapOf fe t.mem a.rootIdx =
        Function.update (rootMapOf fe s.mem a.rootIdx) a.key
          (some (readRootCount fe s.mem a.rootIdx)) ∧
      (∀ u < fe.numRoots, u ≠ a.rootIdx → rootMapOf fe t.mem u = rootMapOf fe s.mem u) ∧
      readRootQuot fe t.mem a.rootIdx (readRootCount fe s.mem a.rootIdx) = a.quot ∧
      ∀ u < fe.numRoots, ∀ i < fe.tableCap1,
        (u ≠ a.rootIdx ∨ i ≠ readRootCount fe s.mem a.rootIdx) →
        readRootQuot fe t.mem u i = readRootQuot fe s.mem u i := by
  obtain ⟨s1, s2k, s2, s3, insCnt1, mid⟩ :=
    rootInsert_prefix_build hv hwf hcore hu hk hq_bits hv_lt hc_lt hpool_le
  obtain ⟨s4, s5, s6, ex⟩ := rootInsert_exec_build hv hcore hu hc_lt mid
  have hvalid4 := rootInsert_valid4 hv hcore hu hk hc_lt mid ex
  have pm := rootInsert_post_maps hv hcore hu hmap_none hc_lt mid ex
  obtain ⟨hcore6, hdisj6⟩ := rootInsert_core_post hv hcore hu hq_P hmap_none hc_lt mid ex pm hvalid4
  have hpot6 := rootInsert_pot_post mid ex pm
  refine ex.hft_all.mono le_rfl fun _ t ht => ?_
  subst t
  exact ⟨ex.hwf6, ex.hfr6, hpot6, hcore6, hdisj6, pm.hmap6_u, pm.hmap6_oth,
    (pm.hkq6_s3 a.rootIdx hu _ hc_lt).2.trans mid.hquot3_u, fun u hu' i hi' hne =>
      (pm.hkq6_s3 u hu' i hi').2.trans (mid.hkq3_oth u hu' i hi' hne).2⟩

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
  dsimp only [prog, tbl']
  have hcnt_u := hrep.count_eq_card_dom u₁
  have hsum_c := sum_counts_eq_sum_card_dom hrep
  obtain ⟨vals, hcore, hq_tbl⟩ := hrep
  have hfe := hcore.fe_eq
  have hu : u₁.val < fe.numRoots := by
    rw [hfe]
    dsimp only [canonicalRootForestEnv]
    exact u₁.isLt
  have hk : k.val < 2 ^ fe.fpBits := by
    rw [hfe]
    dsimp only [canonicalRootForestEnv, rootBTreeFpBits]
    exact k.isLt
  have hq_bits : qv.1.val < 2 ^ fe.quot1Bits := by
    rw [hfe]
    dsimp only [canonicalRootForestEnv]
    exact qv.1.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two _)
  have hv_lt : qv.2.val < V := qv.2.isLt.trans_eq (canonicalSchedule_valBound h)
  have htc_eq : fe.tableCap1 = (canonicalSchedule h).tableCap 1 := by
    rw [hfe]
    dsimp only [canonicalRootForestEnv]
  have hpc_eq : fe.poolCap = (canonicalSchedule h).rootValPoolCap := by
    rw [hfe]
    dsimp only [canonicalRootForestEnv]
  have hc_lt : readRootCount fe s.mem u₁.val < fe.tableCap1 := by
    rw [hcnt_u, htc_eq]
    exact hcap_u
  have hpool_le : (∑ u ∈ range fe.numRoots, rootCountsOf fe s.mem u) + 1 ≤ fe.poolCap := by
    rw [hsum_c, hpc_eq]
    exact hcap_pool
  have hmap_none : rootMapOf fe s.mem u₁.val k.val = none := by
    have hq_k : (rootsTbl u₁).query k = none :=
      Option.not_isSome_iff_eq_none.mp (mt ((rootsTbl u₁).isSome_query_iff k).mp hk_fresh)
    have hm := hq_tbl u₁ k
    rw [hq_k, Option.map_none] at hm
    exact Option.map_eq_none_iff.mp hm.symm
  refine (rootInsert_core_framedTriple (a := ⟨u₁.val, k.val, qv.1.val, qv.2.val⟩) hv hwf hcore
      hu hk hq_bits hv_lt hc_lt hpool_le qv.1.isLt hmap_none).mono le_rfl
    fun _ t ⟨hwf6, hfr6, hpot6, hcore6, hdisj6, hm_u, hm_oth, hq_u, hq_oth⟩ => ?_
  exact ⟨hwf6, hfr6, hpot6,
    ⟨Function.update vals u₁.val
      (Function.update (vals u₁.val) (readRootCount fe s.mem u₁.val) qv.2.val),
      hcore6, fun u' k' => rootInsert_query_post hcore hq_tbl (hcap_u := hcap_u)
        (hk_fresh := hk_fresh) hc_lt hm_u hm_oth hq_u hq_oth u' k'⟩,
    hdisj6⟩

/-! ## Section 3: Closed Non-Vacuity Witness -/

private theorem canonical_caps_pos {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    1 ≤ (canonicalSchedule h).tableCap 1 ∧ 1 ≤ (canonicalSchedule h).rootValPoolCap := by
  set P := canonicalSchedule h
  have hnf_pos : ∀ ℓ ≤ P.depth, 1 ≤ P.nFloor ℓ := fun ℓ hℓ =>
    (Nat.one_le_pow 9 256 (by decide)).trans
      ((canonicalSchedule_nFloor_eq h ℓ).symm ▸
        canonical_nFloor_ge_pow_256 h ((canonicalSchedule_depth h).symm ▸ hℓ))
  have hdel_pos : ∀ ℓ ≤ P.depth, 1 ≤ P.delta ℓ := fun ℓ hℓ => by
    rw [canonicalSchedule_delta_eq, delta, ← canonicalSchedule_nFloor_eq h ℓ]
    exact (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (by
      rw [one_pow]
      exact Nat.one_le_pow 2 _ (hnf_pos ℓ hℓ))
  have h2d := P.two_le_depth
  have htc : 1 ≤ P.tableCap 1 := by
    have hstep : P.branchFactor 1 * P.nFloor 2 ≤ P.nFloor 1 := P.nFloor_step_le 1 (by omega)
    have hmul : P.branchFactor 1 * P.nLow 2 ≤ P.branchFactor 1 * P.nFloor 2 :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have hd1 := hdel_pos 1 (by omega)
    change 1 ≤ P.tableCap 1
    dsimp only [TreeSchedule.tableCap, TreeSchedule.nHigh]
    rw [ite_eq_left rfl, ite_eq_right (by omega : 1 ≠ 0)]
    omega
  have hlow_lt : P.nLow 2 < P.nFloor 2 := by
    dsimp only [TreeSchedule.nLow]
    rw [ite_eq_right (by omega : 2 ≠ 0)]
    exact Nat.sub_lt (hnf_pos 2 h2d) (hdel_pos 2 h2d)
  have hmul : P.numNodes 2 * P.nLow 2 < P.cap :=
    (Nat.mul_lt_mul_of_pos_left hlow_lt (P.numNodes_pos 2)).trans_le
      (P.numNodes_mul_nFloor_le_cap P.two_le_depth)
  change 1 ≤ P.tableCap 1 ∧ 1 ≤ P.rootValPoolCap
  dsimp only [TreeSchedule.rootValPoolCap]
  exact ⟨htc, by omega⟩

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
    ((Nat.zero_add _).trans_lt (Nat.lt_succ_self _)) htot (Nat.zero_add _).le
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
  obtain ⟨htc_pos, hpool_pos⟩ := canonical_caps_pos witnessRegime3
  set tbl0 := StorageTable.empty ((canonicalSchedule witnessRegime3).idBits 1)
    ((canonicalSchedule witnessRegime3).tableCap 1)
    ((canonicalSchedule witnessRegime3).quotUniv_pos 1) (canonicalSchedule witnessRegime3).val_pos
  have hempty_card : tbl0.tableMeta.dom.card < (canonicalSchedule witnessRegime3).tableCap 1 := by
    simpa only [tbl0, StorageTable.dom_empty, Finset.card_empty] using
      Nat.lt_of_lt_of_le Nat.zero_lt_one htc_pos
  have hempty_fr : (⟨0, Nat.two_pow_pos _⟩ :
      Fin (2 ^ (canonicalSchedule witnessRegime3).idBits 1)) ∉ tbl0.tableMeta.dom := by
    simp only [tbl0, StorageTable.dom_empty, Finset.notMem_empty, not_false_eq_true]
  refine ⟨_, _, _, _, _, _, _, _, w, totalBits, witnessRegime3, s, by decide,
    hv.numRoots_pos, htc_pos, hpool_pos, (rootInitAllGenProg_framedTriple hv hwf rfl).mono le_rfl
      fun _ t₁ ⟨hwf1, hfr1, hpot1, hrep1, _⟩ => ?_⟩
  refine ⟨hrep1, hempty_card, hempty_fr, ?_⟩
  have hpool_bd :
      (∑ u : Fin ((canonicalSchedule witnessRegime3).numNodes 1), tbl0.tableMeta.dom.card) + 1 ≤
        (canonicalSchedule witnessRegime3).rootValPoolCap := by
    simpa only [tbl0, StorageTable.dom_empty, Finset.card_empty, Finset.sum_const_zero,
      zero_add] using hpool_pos
  have hvb := canonicalSchedule_valBound witnessRegime3
  have hft2 := rootInsertGenProg_framedTriple (hv.of_frontier hfr1.ge) hwf1 hrep1
    ⟨0, (canonicalSchedule witnessRegime3).numNodes_pos 1⟩ ⟨0, Nat.two_pow_pos _⟩
    (⟨0, (canonicalSchedule witnessRegime3).quotUniv_pos 1⟩, ⟨1, by omega⟩)
    hempty_card hempty_fr hpool_bd
  exact hft2.mono le_rfl fun _ t₂ ⟨hwf2, hfr2, hpot2, hrep2, _⟩ =>
    ⟨hwf2, hfr2.trans hfr1,
      by
        rw [hpot1, Nat.zero_add] at hpot2
        exact hpot2,
      hrep2⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage

end
