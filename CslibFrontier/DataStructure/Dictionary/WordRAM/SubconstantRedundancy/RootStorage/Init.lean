/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Base
import CslibFrontier.Computability.WordRAM.Realization.ForRange
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool.Pop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Query
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega.Facts

/-!
# Level-1 Root Storage Forest: Region Frames, Clearing, and Initialization

Intermediate Word-RAM realization step extending
`CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage.Base`
([LiLiangYuZhou2024];
[arXiv:2310.20536v1, Sections 5.2, 5.3, and 5.6](https://arxiv.org/html/2310.20536v1#S5)):

* Bitstream region-frame preservation lemmas (`slice_write_frame`, `hdr_write_frame`,
  `pool_write_frame`) for per-root B+-tree, header, and shared pool writes.
* `RootStorage.rootClearOneGenProg` (`cost ≤ (36 * fe.slabSize + 12) * card + 14`, amortized
  `209 * card + 14` against `rootForestPot`): clears one root `u₁` by resetting its B+-tree,
  zeroing `insCount`, and popping its active values from `RootPool`.
* `RootStorage.rootInitAllGenProg` (`cost ≤ 20 * fe.numRoots + 8`): initializes the entire level-1
  forest to empty `StorageTable`s with `rootForestPot = 0`.

## Main definitions

* `RootStorage.RootClearOnePre`, `RootStorage.rootClearOneGenProg`: parameter-free (`¬ReadsWidth`)
  single-root clearing program and admissibility domain.
* `RootStorage.RootInitAllPre`, `RootStorage.rootInitAllGenProg`: parameter-free (`¬ReadsWidth`)
  full-forest initialization program and admissibility domain.

## Main results

* `RootStorage.rootPool_frame_of_ge`, `RootStorage.rootKeyQuot_frame`,
  `RootStorage.slice_write_frame`, `RootStorage.hdr_write_frame`,
  `RootStorage.pool_write_frame`: region-frame preservation lemmas across disjoint bitstream writes.
* `RootStorage.rootKeyQuotSlot_bounds`, `RootStorage.writeRootKeyQuot_congr`: key/quotient slot
  offset bounds, `BitAccessPre` witnesses, and two-write congruence lemmas shared across sibling
  `RootStorage` modules.
* `RootStorage.rootClearOneGenProg_framedTriple`, `RootStorage.realizes_rootClearOneGen`:
  amortized `Memory.FramedTriple` and `Realizes .exact` certificates for `rootClearOneGenProg`.
* `RootStorage.rootInitAllGenProg_framedTriple`, `RootStorage.realizes_rootInitAllGen`:
  `O(N_1)` `Memory.FramedTriple` and `Realizes .exact` certificates for `rootInitAllGenProg`.

## Implementation notes

* Exports `RootStorage.writeRootHdrGenProg`, `RootStorage.readRootHdrGenProg`,
  `RootStorage.WriteRootHdrPre`, `RootStorage.ReadRootHdrPre`,
  `RootStorage.realizes_writeRootHdrGen`, `RootStorage.realizes_readRootHdrGen`,
  `RootStorage.writeRootHdr_framedTriple`, `RootStorage.readRootHdr_framedTriple`,
  `RootStorage.rootPoolPtrBounds_of_valid`, and `RootStorage.witnessRegime3` for reuse across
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

/-! ## Section 1: Region-Frame Preservation Lemmas -/

/-- Bitstream invariance at offsets `≥ rootPoolOff fe` preserves `RootPoolRep` and `rootPoolPot`. -/
theorem rootPool_frame_of_ge {V : ℕ} {fe : RootForestEnv} {mem mem' : ℕ → ℕ}
    (heq : ∀ off width, rootPoolOff fe ≤ off →
      readBitsAt fe.streamBase off width fe.w mem' =
        readBitsAt fe.streamBase off width fe.w mem) :
    (∀ counts vals, RootPoolRep V (rootPoolEnv fe) counts vals mem →
      RootPoolRep V (rootPoolEnv fe) counts vals mem') ∧
    (∀ counts, rootPoolPot (rootPoolEnv fe) counts mem' =
      rootPoolPot (rootPoolEnv fe) counts mem) :=
  ⟨fun _ _ hp => hp.congr (fun _ _ => heq _ _ (Nat.le_add_right _ _))
      (fun _ _ => heq _ _ ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))),
    fun _ => Finset.sum_congr rfl fun _ _ =>
      congrArg (rootSlabPot _ _) (heq _ _ (Nat.le_add_right _ _))⟩

/-- Disjoint writes inside the key/quotient arrays `[rootKeyArrOff fe, rootPoolOff fe)` preserve
`rootCountsOf`, headers (`count` and `insCount`), all B+-tree slices, `RootPoolRep`, and
`rootPoolPot`. -/
theorem rootKeyQuot_frame {w V : ℕ} {fe : RootForestEnv} {mem₁ mem₂ : ℕ → ℕ}
    (hew : w = fe.w)
    (hdisj : ∀ off width, (off + width ≤ rootKeyArrOff fe ∨ rootPoolOff fe ≤ off) →
      readBitsAt fe.streamBase off width w mem₂ = readBitsAt fe.streamBase off width w mem₁) :
    rootCountsOf fe mem₂ = rootCountsOf fe mem₁ ∧
    (∀ u < fe.numRoots,
      readRootCount fe mem₂ u = readRootCount fe mem₁ u ∧
      readRootInsCount fe mem₂ u = readRootInsCount fe mem₁ u) ∧
    (∀ u < fe.numRoots,
      extractBTreeSlice (rootSliceEnv fe u) fe.nSlice mem₂ =
        extractBTreeSlice (rootSliceEnv fe u) fe.nSlice mem₁) ∧
    (∀ counts vals, RootPoolRep V (rootPoolEnv fe) counts vals mem₁ →
      RootPoolRep V (rootPoolEnv fe) counts vals mem₂) ∧
    (∀ counts, rootPoolPot (rootPoolEnv fe) counts mem₂ =
      rootPoolPot (rootPoolEnv fe) counts mem₁) := by
  subst hew
  let l := Nat.le_add_right
  have hp := fun o k (h : o + k ≤ rootKeyArrOff fe) => hdisj o k (Or.inl h)
  have hpf := rootPool_frame_of_ge (V := V) fun o k h => hdisj o k (Or.inr h)
  exact ⟨rootCountsOf_congr fun _ _ _ h => hp _ _ (h.trans (l _ _)),
    fun u hu =>
      ⟨hp _ _ ((Nat.add_assoc fe.forestBitOff _ _ ▸ Nat.add_le_add_left
          (Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := fe.ptrBits)
            (by omega : 2 * u < 2 * fe.numRoots)) fe.forestBitOff).trans (l _ _)),
        hp _ _ ((Nat.add_assoc fe.forestBitOff _ _ ▸ Nat.add_le_add_left
          (Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := fe.ptrBits)
            (by omega : 2 * u + 1 < 2 * fe.numRoots)) fe.forestBitOff).trans (l _ _))⟩,
    fun u hu => extractBTreeSlice_congr fun _ _ _ h => hp _ _ (h.trans
      (Nat.add_assoc (rootSlicesOff fe) _ _ ▸ Nat.add_le_add_left
        (Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := oneSliceBits fe) hu)
        (rootSlicesOff fe))),
    hpf.1, hpf.2⟩

/-- Disjoint writes inside root slice `u₁` preserve headers, keys, quotients, `rootMapOf`,
other slices, `RootPoolRep`, and `rootPoolPot`. -/
theorem slice_write_frame {w V u₁ : ℕ} {fe : RootForestEnv} {mem mem' : ℕ → ℕ}
    (hew : w = fe.w) (hu : u₁ < fe.numRoots)
    (heq : ∀ off width,
      (off + width ≤ rootSliceOff fe u₁ ∨ rootSliceOff fe u₁ + oneSliceBits fe ≤ off) →
      readBitsAt fe.streamBase off width w mem' = readBitsAt fe.streamBase off width w mem) :
    rootCountsOf fe mem' = rootCountsOf fe mem ∧
    (∀ u < fe.numRoots,
      readRootCount fe mem' u = readRootCount fe mem u ∧
      readRootInsCount fe mem' u = readRootInsCount fe mem u) ∧
    (∀ u < fe.numRoots, ∀ i < fe.tableCap1,
      readRootKey fe mem' u i = readRootKey fe mem u i ∧
      readRootQuot fe mem' u i = readRootQuot fe mem u i) ∧
    (∀ u < fe.numRoots, rootMapOf fe mem' u = rootMapOf fe mem u) ∧
    (∀ u < fe.numRoots, u ≠ u₁ →
      extractBTreeSlice (rootSliceEnv fe u) fe.nSlice mem' =
        extractBTreeSlice (rootSliceEnv fe u) fe.nSlice mem) ∧
    (∀ vals, RootPoolRep V (rootPoolEnv fe) (rootCountsOf fe mem) vals mem →
      RootPoolRep V (rootPoolEnv fe) (rootCountsOf fe mem') vals mem') ∧
    rootPoolPot (rootPoolEnv fe) (rootCountsOf fe mem') mem' =
      rootPoolPot (rootPoolEnv fe) (rootCountsOf fe mem) mem := by
  subst hew
  let l := Nat.le_add_right
  have hp := fun o k (h : o + k ≤ rootSlicesOff fe) => heq o k (Or.inl (h.trans (l _ _)))
  have hq := fun o k (h : rootKeyArrOff fe ≤ o) => heq o k (Or.inr
    ((Nat.add_assoc (rootSlicesOff fe) _ _ ▸ Nat.add_le_add_left
      (Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := oneSliceBits fe) hu)
      (rootSlicesOff fe)).trans h))
  have hc := rootCountsOf_congr fun _ _ _ => hp _ _
  have hh : ∀ u < fe.numRoots, readRootCount fe mem' u = readRootCount fe mem u ∧
      readRootInsCount fe mem' u = readRootInsCount fe mem u := fun _ hu' =>
    ⟨hp _ _ (Nat.add_assoc _ _ _ ▸ Nat.add_le_add_left
        (Cslib.Tactic.StrideOmega.mul_add_le_of_lt (by omega : 2 * _ < 2 * fe.numRoots)) _),
      hp _ _ (Nat.add_assoc _ _ _ ▸ Nat.add_le_add_left
        (Cslib.Tactic.StrideOmega.mul_add_le_of_lt (by omega : 2 * _ + 1 < 2 * fe.numRoots)) _)⟩
  have hf := rootPool_frame_of_ge (V := V) fun o k h => hq o k (((l _ _).trans (l _ _)).trans h)
  exact ⟨hc, hh, fun _ _ _ _ => ⟨hq _ _ (l _ _), hq _ _ ((l _ _).trans (l _ _))⟩,
    fun u hu' => (congrArg (rootMapPrefix fe mem' u) (hh u hu').1).trans
      (rootMapPrefix_congr fun _ _ => hq _ _ (l _ _)),
    fun _ _ hn => extractBTreeSlice_congr fun _ _ x y =>
      heq _ _ ((lt_or_gt_of_ne hn).imp
        (fun h => y.trans (Nat.add_assoc (rootSlicesOff fe) _ _ ▸ Nat.add_le_add_left
          (Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := oneSliceBits fe) h) (rootSlicesOff fe)))
        (fun h => (Nat.add_assoc (rootSlicesOff fe) _ _ ▸ Nat.add_le_add_left
          (Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := oneSliceBits fe) h)
          (rootSlicesOff fe)).trans x)),
    fun _ p => hc ▸ hf.1 _ _ p, hc ▸ hf.2 _⟩

/-- Disjoint writes inside the forest header preserve all B+-tree slices, keys, quotients,
`RootPoolRep`, and `rootPoolPot`. -/
theorem hdr_write_frame {w V : ℕ} {fe : RootForestEnv} {mem mem' : ℕ → ℕ}
    (hew : w = fe.w)
    (heq : ∀ off width, rootSlicesOff fe ≤ off →
      readBitsAt fe.streamBase off width w mem' = readBitsAt fe.streamBase off width w mem) :
    (∀ u < fe.numRoots,
      extractBTreeSlice (rootSliceEnv fe u) fe.nSlice mem' =
        extractBTreeSlice (rootSliceEnv fe u) fe.nSlice mem) ∧
    (∀ u < fe.numRoots, ∀ i,
      readRootKey fe mem' u i = readRootKey fe mem u i ∧
      readRootQuot fe mem' u i = readRootQuot fe mem u i) ∧
    (∀ counts vals, RootPoolRep V (rootPoolEnv fe) counts vals mem →
      RootPoolRep V (rootPoolEnv fe) counts vals mem') ∧
    (∀ counts, rootPoolPot (rootPoolEnv fe) counts mem' =
      rootPoolPot (rootPoolEnv fe) counts mem) := by
  subst hew
  let l := Nat.le_add_right
  have hk := fun o k (h : rootKeyArrOff fe ≤ o) => heq o k ((l _ _).trans h)
  have hf := rootPool_frame_of_ge (V := V) fun o k h => hk o k (((l _ _).trans (l _ _)).trans h)
  exact ⟨fun _ _ => extractBTreeSlice_congr fun _ _ h _ => heq _ _ ((l _ _).trans h),
    fun _ _ _ => ⟨hk _ _ (l _ _), hk _ _ ((l _ _).trans (l _ _))⟩, hf.1, hf.2⟩

/-- Disjoint writes inside the `RootPool` region preserve `rootCountsOf`, headers, all B+-tree
slices, keys, and quotients. -/
theorem pool_write_frame {w : ℕ} {fe : RootForestEnv} {mem mem' : ℕ → ℕ}
    (hew : w = fe.w)
    (heq : ∀ off width, off + width ≤ rootPoolOff fe →
      readBitsAt fe.streamBase off width w mem' = readBitsAt fe.streamBase off width w mem) :
    rootCountsOf fe mem' = rootCountsOf fe mem ∧
    (∀ u < fe.numRoots,
      readRootCount fe mem' u = readRootCount fe mem u ∧
      readRootInsCount fe mem' u = readRootInsCount fe mem u) ∧
    (∀ u < fe.numRoots,
      extractBTreeSlice (rootSliceEnv fe u) fe.nSlice mem' =
        extractBTreeSlice (rootSliceEnv fe u) fe.nSlice mem) ∧
    (∀ u < fe.numRoots, ∀ i < fe.tableCap1,
      readRootKey fe mem' u i = readRootKey fe mem u i ∧
      readRootQuot fe mem' u i = readRootQuot fe mem u i) := by
  subst hew
  let l := Nat.le_add_right
  have hq := fun o k (h : o + k ≤ rootQuotArrOff fe) => heq o k (h.trans (l _ _))
  have hk := fun o k (h : o + k ≤ rootKeyArrOff fe) => hq o k (h.trans (l _ _))
  have hs := fun o k (h : o + k ≤ rootSlicesOff fe) => hk o k (h.trans (l _ _))
  exact ⟨rootCountsOf_congr fun _ _ _ => hs _ _,
    fun _ hu =>
      ⟨hs _ _ (Nat.add_assoc _ _ _ ▸ Nat.add_le_add_left
          (Cslib.Tactic.StrideOmega.mul_add_le_of_lt (by omega : 2 * _ < 2 * fe.numRoots)) _),
        hs _ _ (Nat.add_assoc _ _ _ ▸ Nat.add_le_add_left
          (Cslib.Tactic.StrideOmega.mul_add_le_of_lt (by omega : 2 * _ + 1 < 2 * fe.numRoots)) _)⟩,
    fun _ hu => extractBTreeSlice_congr fun _ _ _ h => hk _ _ (h.trans
      (Nat.add_assoc (rootSlicesOff fe) _ _ ▸ Nat.add_le_add_left
        (Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := oneSliceBits fe) hu) _)),
    fun _ hu _ hi =>
      have hl := (Nat.add_lt_add_left hi _).trans_le (Cslib.Tactic.StrideOmega.mul_add_le_of_lt hu)
      ⟨hq _ _ (Nat.add_assoc _ _ _ ▸ Nat.add_le_add_left
          (Cslib.Tactic.StrideOmega.mul_add_le_of_lt hl) _),
        heq _ _ (Nat.add_assoc _ _ _ ▸ Nat.add_le_add_left
          (Cslib.Tactic.StrideOmega.mul_add_le_of_lt hl) _)⟩⟩

/-! ## Section 2: Word-Bounds and Header Primitives -/

/-- Extract `RootPoolPtrBounds (rootPoolEnv fe)` from `RootForestEnvValid`. -/
theorem rootPoolPtrBounds_of_valid {w totalBits V : ℕ} {fe : RootForestEnv}
    {s : Memory.State} (hv : RootForestEnvValid w totalBits V fe s) :
    RootPoolPtrBounds (rootPoolEnv fe) :=
  ⟨(Nat.add_le_add_right (Nat.div_le_self _ _) 1).trans
      ((Nat.add_le_add_right (Nat.le_mul_of_pos_left _ Nat.two_pos) 1).trans_lt
        ((Nat.lt_succ_self _).trans hv.two_tableCap1_add_two_lt_pow)).le,
    (Nat.add_le_add_right (Nat.div_le_self _ _) 1).trans
      ((Nat.lt_succ_self _).trans hv.poolCap_add_two_lt_pow).le, hv.tailDirCap_lt_pow.le⟩

/-- Slot offset bounds and `BitAccessPre` witnesses for reading or writing key and quotient slot
`(u₁, idx)` inside `fe`. -/
theorem rootKeyQuotSlot_bounds {w totalBits V u₁ idx : ℕ} {fe : RootForestEnv}
    {s : Memory.State} (hv : RootForestEnvValid w totalBits V fe s)
    (hu : u₁ < fe.numRoots) (hidx : idx < fe.tableCap1) :
    (rootKeySlotOff fe u₁ idx + fe.fpBits ≤ rootQuotArrOff fe ∧
      rootKeySlotOff fe u₁ idx + fe.fpBits < totalBits) ∧
    (rootQuotSlotOff fe u₁ idx + fe.quot1Bits ≤ rootPoolOff fe ∧
      rootQuotSlotOff fe u₁ idx + fe.quot1Bits < totalBits) ∧
    BitAccessPre w ⟨fe.streamBase, rootKeySlotOff fe u₁ idx, fe.fpBits, fe.w⟩ s ∧
    BitAccessPre w ⟨fe.streamBase, rootQuotSlotOff fe u₁ idx, fe.quot1Bits, fe.w⟩ s :=
  let l := Nat.le_add_right
  have hl := (Nat.add_lt_add_left hidx _).trans_le (Cslib.Tactic.StrideOmega.mul_add_le_of_lt hu)
  have hk : rootKeySlotOff fe u₁ idx + fe.fpBits ≤ rootQuotArrOff fe :=
    Nat.add_assoc _ _ _ ▸ Nat.add_le_add_left (Cslib.Tactic.StrideOmega.mul_add_le_of_lt hl) _
  have hq : rootQuotSlotOff fe u₁ idx + fe.quot1Bits ≤ rootPoolOff fe :=
    Nat.add_assoc _ _ _ ▸ Nat.add_le_add_left (Cslib.Tactic.StrideOmega.mul_add_le_of_lt hl) _
  let ⟨_, _, _, hqp, hppv, hsum, _⟩ := rootOff_le fe
  have hp_end : rootPoolOff fe ≤ fe.forestBitOff + rootForestBits fe :=
    hppv.trans ((l _ _).trans hsum.le)
  have hk' := (hk.trans (hqp.trans hp_end)).trans_lt hv.forestEnd_lt_totalBits
  have hq' := (hq.trans hp_end).trans_lt hv.forestEnd_lt_totalBits
  have hw := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 95) hv.w_ge
  ⟨⟨hk, hk'⟩, ⟨hq, hq'⟩,
    ⟨totalBits, hv.w_eq.symm, hw, (l _ 8).trans hv.nodeMetaBits_le,
      Nat.lt_of_le_of_lt (l _ _) hk', hv.frontier_le⟩,
    ⟨totalBits, hv.w_eq.symm, hw, hv.quot1Bits_le, Nat.lt_of_le_of_lt (l _ _) hq', hv.frontier_le⟩⟩

/-- Writing key `k` then quotient `q` at slot `(u₁, idx)` sets `(readRootKey, readRootQuot)` at
`(u₁, idx)`, preserves all other `(u, i)` slots, and frames reads outside
`[rootKeyArrOff fe, rootPoolOff fe)`. -/
theorem writeRootKeyQuot_congr {w u₁ idx k q : ℕ} {fe : RootForestEnv} {mem : ℕ → ℕ}
    (hew : w = fe.w) (hw : 0 < fe.w)
    (hu : u₁ < fe.numRoots) (hidx : idx < fe.tableCap1)
    (hk_lt : k < 2 ^ fe.fpBits) (hq_lt : q < 2 ^ fe.quot1Bits) :
    let m1 := writeBitsAt fe.streamBase (rootKeySlotOff fe u₁ idx) fe.fpBits w mem k
    let m2 := writeBitsAt fe.streamBase (rootQuotSlotOff fe u₁ idx) fe.quot1Bits w m1 q
    readRootKey fe m2 u₁ idx = k ∧ readRootQuot fe m2 u₁ idx = q ∧
    (∀ off width, (off + width ≤ rootKeyArrOff fe ∨ rootPoolOff fe ≤ off) →
      readBitsAt fe.streamBase off width w m2 = readBitsAt fe.streamBase off width w mem) ∧
    (∀ u < fe.numRoots, ∀ i < fe.tableCap1, (u ≠ u₁ ∨ i ≠ idx) →
      readRootKey fe m2 u i = readRootKey fe mem u i ∧
      readRootQuot fe m2 u i = readRootQuot fe mem u i) := by
  intro m1 m2
  subst hew
  let slotLe := fun {b s u i} (hu' : u < fe.numRoots) (hi' : i < fe.tableCap1) =>
    Nat.add_assoc b _ _ ▸ Nat.add_le_add_left (Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := s)
      ((Nat.add_lt_add_left hi' _).trans_le (Cslib.Tactic.StrideOmega.mul_add_le_of_lt hu'))) b
  have hk : rootKeySlotOff fe u₁ idx + fe.fpBits ≤ rootQuotArrOff fe := slotLe hu hidx
  have hq : rootQuotSlotOff fe u₁ idx + fe.quot1Bits ≤ rootPoolOff fe := slotLe hu hidx
  let wd := fun {a b c d} hd m v => readBitsAt_writeBitsAt_of_disjoint
    (base := fe.streamBase) (bitPos := a) (k := b) (bitPos' := c) (k' := d) hw hd m v
  let l := Nat.le_add_right
  refine ⟨(wd (Or.inr (hk.trans (l _ _))) m1 q).trans (readBitsAt_writeBitsAt_self _ _ _ _ _ hk_lt),
    readBitsAt_writeBitsAt_self _ _ _ _ _ hq_lt,
    fun _ _ hd => (wd (hd.symm.imp hq.trans (·.trans ((l _ _).trans (l _ _)))) m1 q).trans
      (wd (hd.symm.imp ((hk.trans (l _ _)).trans ·) (·.trans (l _ _))) mem k),
    fun u hu' i hi hne => ?_⟩
  have hne' : u₁ * fe.tableCap1 + idx ≠ u * fe.tableCap1 + i := by
    rcases lt_trichotomy u u₁ with hlt | rfl | hgt
    · exact (((Nat.add_lt_add_left hi _).trans_le
        (Cslib.Tactic.StrideOmega.mul_add_le_of_lt hlt)).trans_le (l _ _)).ne'
    · exact fun he => hne.elim (· rfl) (· (Nat.add_left_cancel he).symm)
    · exact (((Nat.add_lt_add_left hidx _).trans_le
        (Cslib.Tactic.StrideOmega.mul_add_le_of_lt hgt)).trans_le (l _ _)).ne
  let ds := fun {b s} => (lt_or_gt_of_ne hne').imp
    (fun h => Nat.add_assoc b _ _ ▸
      Nat.add_le_add_left (Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := s) h) b)
    (fun h => Nat.add_assoc b _ _ ▸
      Nat.add_le_add_left (Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := s) h) b)
  exact ⟨(wd (Or.inr ((slotLe hu' hi).trans (l _ _))) m1 q).trans (wd ds mem k),
    (wd ds m1 q).trans (wd (Or.inl (hk.trans (l _ _))) mem k)⟩

/-- Write header field `hidx` (`count` at `2 * u₁`, `insCount` at `2 * u₁ + 1`) inside `fe`. -/
def writeRootHdrGenProg : RootForestEnv × (ℕ × ℕ) → Memory.Prog Unit
  | (fe, (hidx, v)) =>
    writeBitsAtGenProg (⟨fe.streamBase, fe.forestBitOff + hidx * fe.ptrBits, fe.ptrBits, fe.w⟩, v)

/-- Read header field `hidx` (`count` at `2 * u₁`, `insCount` at `2 * u₁ + 1`) inside `fe`. -/
def readRootHdrGenProg : RootForestEnv × ℕ → Memory.Prog ℕ
  | (fe, hidx) =>
    readBitsAtGenProg ⟨fe.streamBase, fe.forestBitOff + hidx * fe.ptrBits, fe.ptrBits, fe.w⟩

/-- Admissibility domain for `writeRootHdrGenProg`. -/
@[expose] def WriteRootHdrPre (w : ℕ) : RootForestEnv × (ℕ × ℕ) → Memory.State → Prop
  | (fe, (hidx, v)), s =>
    ∃ totalBits V,
      RootForestEnvValid w totalBits V fe s ∧ hidx < 2 * fe.numRoots ∧ v < 2 ^ fe.ptrBits

/-- Admissibility domain for `readRootHdrGenProg`. -/
@[expose] def ReadRootHdrPre (w : ℕ) : RootForestEnv × ℕ → Memory.State → Prop
  | (fe, hidx), s =>
    ∃ totalBits V, RootForestEnvValid w totalBits V fe s ∧ hidx < 2 * fe.numRoots

private theorem rootHdr_facts {w totalBits V hidx : ℕ} {fe : RootForestEnv}
    {s : Memory.State} (hv : RootForestEnvValid w totalBits V fe s)
    (hhidx : hidx < 2 * fe.numRoots) :
    fe.forestBitOff + hidx * fe.ptrBits + fe.ptrBits ≤ rootSlicesOff fe ∧
    fe.forestBitOff + hidx * fe.ptrBits < totalBits ∧
    BitAccessPre w ⟨fe.streamBase, fe.forestBitOff + hidx * fe.ptrBits, fe.ptrBits, fe.w⟩ s ∧
    Fits w (fe.forestBitOff + hidx * fe.ptrBits) ∧ Fits w hidx :=
  have hle : fe.forestBitOff + hidx * fe.ptrBits + fe.ptrBits ≤ rootSlicesOff fe :=
    Nat.add_assoc _ _ _ ▸ Nat.add_le_add_left (Cslib.Tactic.StrideOmega.mul_add_le_of_lt hhidx) _
  let ⟨_, hsk, hkq, hqp, hppv, hsum, _⟩ := rootOff_le fe
  have htot := Nat.lt_of_le_of_lt (Nat.le_add_right _ _)
    ((hle.trans (hsk.trans (hkq.trans (hqp.trans (hppv.trans
      ((Nat.le_add_right _ _).trans hsum.le)))))).trans_lt hv.forestEnd_lt_totalBits)
  have hfit := htot.trans_le hv.totalBits_le_pow
  ⟨hle, htot, ⟨totalBits, hv.w_eq.symm, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 95) hv.w_ge,
    hv.ptrBits_le, htot, hv.frontier_le⟩, hfit,
    (Nat.le_mul_of_pos_right _ hv.ptrBits_pos).trans_lt ((Nat.le_add_left _ _).trans_lt hfit)⟩

/-- Uniform `Realizes .exact` certificate (`work = 0`) for `writeRootHdrGenProg`. -/
theorem realizes_writeRootHdrGen :
    Realizes .exact writeRootHdrGenProg encode encode WriteRootHdrPre (fun _ _ => 0) := by
  realize [realizes_writeBitsAtGen]
  · exact match h with | ⟨_, _, hv, hh, _⟩ => (rootHdr_facts hv hh).2.2.2.1
  · exact match h with | ⟨_, _, hv, hh, _⟩ => (rootHdr_facts hv hh).2.2.1

/-- Uniform `Realizes .exact` certificate (`work = 0`) for `readRootHdrGenProg`. -/
theorem realizes_readRootHdrGen :
    Realizes .exact readRootHdrGenProg encode encode ReadRootHdrPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen]
  · exact match h with | ⟨_, _, hv, hh⟩ => (rootHdr_facts hv hh).2.2.2.1
  · exact match h with | ⟨_, _, hv, hh⟩ => (rootHdr_facts hv hh).2.2.1

/-- `Memory.FramedTriple` specification (`cost ≤ 4`) for `writeRootHdrGenProg`. -/
theorem writeRootHdr_framedTriple {w totalBits V hidx v : ℕ} {fe : RootForestEnv}
    {s : Memory.State} (hv : RootForestEnvValid w totalBits V fe s)
    (hwf : Memory.WellFormed w s) (hhidx : hidx < 2 * fe.numRoots) (hv_lt : v < 2 ^ fe.ptrBits) :
    Memory.FramedTriple w s (writeRootHdrGenProg (fe, (hidx, v))) 4
      (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)) fun () t =>
      Memory.WellFormed w t ∧
      t.frontier = s.frontier ∧
      readBitsAt fe.streamBase (fe.forestBitOff + hidx * fe.ptrBits) fe.ptrBits w t.mem = v ∧
      (∀ j < 2 * fe.numRoots, j ≠ hidx →
        readBitsAt fe.streamBase (fe.forestBitOff + j * fe.ptrBits) fe.ptrBits w t.mem =
          readBitsAt fe.streamBase (fe.forestBitOff + j * fe.ptrBits) fe.ptrBits w s.mem) ∧
      (∀ off width,
        (off + width ≤ fe.forestBitOff ∨ rootSlicesOff fe ≤ off) →
        readBitsAt fe.streamBase off width w t.mem =
          readBitsAt fe.streamBase off width w s.mem) := by
  have hw := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 95) hv.w_ge
  have hf := rootHdr_facts hv hhidx
  rcases hv.w_eq with rfl
  exact (writeBitsAtGenProg_framedTriple rfl hv.ptrBits_le hf.2.1 hwf hv.frontier_le).mono le_rfl
    fun _ _ ht => ht ▸ ⟨hwf.writeBitsAt hv.ptrBits_le v, rfl,
      readBitsAt_writeBitsAt_self _ _ _ _ _ hv_lt,
      fun _ _ hn => readBitsAt_writeBitsAt_of_disjoint hw ((lt_or_gt_of_ne hn.symm).imp
        (fun h => Nat.add_assoc fe.forestBitOff _ _ ▸
          Nat.add_le_add_left (Cslib.Tactic.StrideOmega.mul_add_le_of_lt h) fe.forestBitOff)
        (fun h => Nat.add_assoc fe.forestBitOff _ _ ▸
          Nat.add_le_add_left (Cslib.Tactic.StrideOmega.mul_add_le_of_lt h) fe.forestBitOff)) _ _,
      fun _ _ hd => readBitsAt_writeBitsAt_of_disjoint hw
        (hd.symm.imp hf.1.trans (·.trans (Nat.le_add_right _ _))) _ _⟩

/-- Read-only `Memory.FramedTriple` specification (`cost ≤ 2`) for `readRootHdrGenProg`. -/
theorem readRootHdr_framedTriple {w totalBits V hidx : ℕ} {fe : RootForestEnv}
    {s : Memory.State} (hv : RootForestEnvValid w totalBits V fe s)
    (hhidx : hidx < 2 * fe.numRoots) :
    Memory.FramedTriple w s (readRootHdrGenProg (fe, hidx)) 2 ∅ fun r t =>
      r = readBitsAt fe.streamBase (fe.forestBitOff + hidx * fe.ptrBits) fe.ptrBits w s.mem ∧
      t = s := by
  rcases hv.w_eq with rfl
  exact readBitsAtGenProg_framedTriple rfl (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 95) hv.w_ge)
    (rootHdr_facts hv hhidx).2.1 hv.frontier_le

/-! ## Section 3: Single-Root Clearing (`rootClearOneGenProg`) -/

private def RootOtherEq (fe : RootForestEnv) (w u₁ : ℕ) (m₀ m₁ : ℕ → ℕ) : Prop :=
  (∀ u < fe.numRoots, u ≠ u₁ → readRootCount fe m₁ u = readRootCount fe m₀ u) ∧
  (∀ u < fe.numRoots, u ≠ u₁ → readRootInsCount fe m₁ u = readRootInsCount fe m₀ u) ∧
  (∀ u < fe.numRoots, u ≠ u₁ →
    extractBTreeSlice (rootSliceEnv fe u) fe.nSlice m₁ =
      extractBTreeSlice (rootSliceEnv fe u) fe.nSlice m₀) ∧
  (∀ u < fe.numRoots, ∀ i < fe.tableCap1,
    readRootKey fe m₁ u i = readRootKey fe m₀ u i ∧
    readRootQuot fe m₁ u i = readRootQuot fe m₀ u i) ∧
  (∀ off width,
    (off + width ≤ fe.forestBitOff ∨ fe.forestBitOff + rootForestBits fe ≤ off) →
    readBitsAt fe.streamBase off width w m₁ = readBitsAt fe.streamBase off width w m₀)

private theorem RootOtherEq.trans {fe : RootForestEnv} {w u₁ : ℕ} {m₀ m₁ m₂ : ℕ → ℕ}
    (h₂ : RootOtherEq fe w u₁ m₁ m₂) (h₁ : RootOtherEq fe w u₁ m₀ m₁) :
    RootOtherEq fe w u₁ m₀ m₂ :=
  ⟨fun u hu h => (h₂.1 u hu h).trans (h₁.1 u hu h),
    fun u hu h => (h₂.2.1 u hu h).trans (h₁.2.1 u hu h),
    fun u hu h => (h₂.2.2.1 u hu h).trans (h₁.2.2.1 u hu h),
    fun u hu i hi => ⟨(h₂.2.2.2.1 u hu i hi).1.trans (h₁.2.2.2.1 u hu i hi).1,
      (h₂.2.2.2.1 u hu i hi).2.trans (h₁.2.2.2.1 u hu i hi).2⟩,
    fun _ _ hd => (h₂.2.2.2.2 _ _ hd).trans (h₁.2.2.2.2 _ _ hd)⟩

private theorem rootCount_lt_pow {w totalBits V u₁ m : ℕ} {fe : RootForestEnv}
    {vals : ℕ → ℕ → ℕ} {s : Memory.State} (hv : RootForestEnvValid w totalBits V fe s)
    (hpool : RootPoolRep V (rootPoolEnv fe) (rootCountsOf fe s.mem) vals s.mem)
    (hu : u₁ < fe.numRoots) (hm : m < readRootCount fe s.mem u₁) : m < 2 ^ fe.ptrBits :=
  hm.trans_le <| (by simpa only [rootCountsOf, ite_eq_left hu, rootPoolEnv] using
      (hpool.root_bounds u₁ hu).1 : readRootCount fe s.mem u₁ ≤ fe.tableCap1).trans
    ((Nat.le_mul_of_pos_left _ Nat.two_pos).trans
      ((Nat.le_add_right _ 2).trans hv.two_tableCap1_add_two_lt_pow.le))

private theorem hv_after_reset {w totalBits V u₁ : ℕ} {fe : RootForestEnv} {s : Memory.State}
    (hv : RootForestEnvValid w totalBits V fe s) (hwf : Memory.WellFormed w s)
    (hu : u₁ < fe.numRoots) :
    RootForestEnvValid w totalBits V fe
      ((Memory.spec 0).clientState s (btreeResetGenProg (rootSliceEnv fe u₁))) :=
  clientState_width w _ _ ▸
    hv.of_frontier (btreeResetGenProg_framedTriple (hv.slice hu) hwf).frontier_le

private def rootPopOneStepGenProg : (RootForestEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((fe, u₁), rem) => do
    let pe ← mkRootPoolEnvGenProg fe
    let _ ← poolPopBackGenProg (pe, (u₁, rem))
    writeRootHdrGenProg (fe, (2 * u₁, rem - 1))
    pure (rem - 1)

private def RootPopOneStepPre (w : ℕ) : (RootForestEnv × ℕ) × ℕ → Memory.State → Prop
  | ((fe, u₁), rem), s =>
    ∃ totalBits V vals,
      RootForestEnvValid w totalBits V fe s ∧
      RootPoolRep V (rootPoolEnv fe) (rootCountsOf fe s.mem) vals s.mem ∧
      u₁ < fe.numRoots ∧
      1 ≤ rem ∧
      rem = readRootCount fe s.mem u₁

private theorem realizes_rootPopOneStepGen :
    Realizes .exact rootPopOneStepGenProg encode encode RootPopOneStepPre (fun _ _ => 0) := by
  realize [realizes_mkRootPoolEnvGen, realizes_poolPopBackGen, realizes_writeRootHdrGen] <;>
    try rw [clientState_mkRootPoolEnvGenProg, clientResult_mkRootPoolEnvGenProg]
  · exact match h with | ⟨t, V, _, hv, _⟩ => ⟨t, V, hv⟩
  · obtain ⟨t, V, vals, hv, hpool, hu, hrem1, hrem_eq⟩ := h
    exact ⟨t, V, _, vals, hv.pool, hv.frontier_le, rootPoolPtrBounds_of_valid hv, hpool, hu,
      by simp only [rootCountsOf, ite_eq_left hu, hrem_eq], hrem1⟩
  · exact match h with
      | ⟨_, _, _, hv, _, hu, _, _⟩ =>
        (rootHdr_facts hv (Nat.mul_lt_mul_of_pos_left hu Nat.two_pos)).2.2.2.2
  · exact match h with | ⟨_, _, _, _, _, _, hrem1, _⟩ => hrem1
  · obtain ⟨t, V, vals, hv, hpool, hu, hrem1, hrem_eq⟩ := h
    exact ⟨t, V, clientState_width w _ _ ▸ hv.of_frontier (poolPopBack_framedTriple hv.pool hmem
        hv.frontier_le (rootPoolPtrBounds_of_valid hv) hpool hu
        (by simp only [rootCountsOf, ite_eq_left hu, hrem_eq]) hrem1).frontier_le,
      Nat.mul_lt_mul_of_pos_left hu Nat.two_pos,
      rootCount_lt_pow hv hpool hu (hrem_eq ▸ Nat.sub_lt hrem1 Nat.zero_lt_one)⟩

private theorem rootPopOneStep_framedTriple {w totalBits V u₁ k : ℕ} {fe : RootForestEnv}
    {vals : ℕ → ℕ → ℕ} {s : Memory.State} (hv : RootForestEnvValid w totalBits V fe s)
    (hwf : Memory.WellFormed w s)
    (hpool : RootPoolRep V (rootPoolEnv fe) (rootCountsOf fe s.mem) vals s.mem)
    (hu : u₁ < fe.numRoots) (hrc : readRootCount fe s.mem u₁ = k + 1) :
    let prog := rootPopOneStepGenProg ((fe, u₁), k + 1)
    Memory.FramedTriple w s prog (36 * fe.slabSize + 12)
      (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)) fun r t =>
      r = k ∧ Memory.WellFormed w t ∧ t.frontier = s.frontier ∧
      memoryCost prog s + 46 * rootPoolPot (rootPoolEnv fe) (rootCountsOf fe t.mem) t.mem ≤
        46 * rootPoolPot (rootPoolEnv fe) (rootCountsOf fe s.mem) s.mem + 96 ∧
      readRootCount fe t.mem u₁ = k ∧
      readRootInsCount fe t.mem u₁ = readRootInsCount fe s.mem u₁ ∧
      extractBTreeSlice (rootSliceEnv fe u₁) fe.nSlice t.mem =
        extractBTreeSlice (rootSliceEnv fe u₁) fe.nSlice s.mem ∧
      RootPoolRep V (rootPoolEnv fe) (rootCountsOf fe t.mem) vals t.mem ∧
      RootOtherEq fe w u₁ s.mem t.mem := by
  intro prog
  rcases hv.w_eq with rfl
  dsimp only [prog, rootPopOneStepGenProg]
  rw [mkRootPoolEnvGenProg_eq, pure_bind, Nat.add_sub_cancel]
  refine (((poolPopBack_framedTriple hv.pool hwf hv.frontier_le (rootPoolPtrBounds_of_valid hv)
    hpool hu (count_b := k + 1) (by simp only [rootCountsOf, ite_eq_left hu, hrc])
    (Nat.succ_pos k)).mono le_rfl
    fun _ sA ⟨_, hfrA, hwfA, hpotA, hpoolA, hdisA⟩ => ?_).bind_same (c₂ := 4)).mono
    (Nat.add_assoc _ 8 4).le fun _ _ h => h
  have hP := pool_write_frame rfl fun _ _ h => hdisA _ _ (Or.inl h)
  refine ((writeRootHdr_framedTriple (hv.of_frontier hfrA.ge) hwfA (by omega)
    (rootCount_lt_pow hv hpool hu (hrc ▸ Nat.lt_succ_self k))).mono le_rfl
    fun _ sB ⟨hwfB, hfrB, hrcB, hothB, hdisB⟩ => ?_).bind_same (c₂ := 0)
  have hH := hdr_write_frame (V := V) rfl fun _ _ h => hdisB _ _ (Or.inr h)
  have hrcO : ∀ u < fe.numRoots, u ≠ u₁ → readRootCount fe sB.mem u = readRootCount fe s.mem u :=
    fun u hu' _ => (hothB (2 * u) (by omega) (by omega)).trans (hP.2.1 u hu').1
  have hri : ∀ u < fe.numRoots, readRootInsCount fe sB.mem u = readRootInsCount fe s.mem u :=
    fun u hu' => (hothB (2 * u + 1) (by omega) (by omega)).trans (hP.2.1 u hu').2
  have hcntB : rootCountsOf fe sB.mem = Function.update (rootCountsOf fe s.mem) u₁ k :=
    funext fun u => by
      rcases eq_or_ne u u₁ with rfl | h
      · rw [Function.update_self, rootCountsOf, ite_eq_left hu]
        exact hrcB
      · by_cases hu' : u < fe.numRoots <;>
          simp only [Function.update_of_ne h, rootCountsOf, hu', ↓reduceIte]
        exact hrcO u hu' h
  obtain ⟨hfs, hsk, hkq, hqp, hppv, hsum, _⟩ := rootOff_le fe
  refine Memory.FramedTriple.pure (c := 0) ⟨rfl, hwfB, hfrB.trans hfrA, ?_, hrcB, hri u₁ hu,
    (hH.1 u₁ hu).trans (hP.2.2.1 u₁ hu), hcntB ▸ hH.2.2.1 _ _ hpoolA, hrcO,
    fun u hu' _ => hri u hu', fun u hu' _ => (hH.1 u hu').trans (hP.2.2.1 u hu'),
    fun u hu' i hi' => ⟨(hH.2.1 u hu' i).1.trans (hP.2.2.2 u hu' i hi').1,
      (hH.2.1 u hu' i).2.trans (hP.2.2.2 u hu' i hi').2⟩,
    fun _ _ hd => (hdisB _ _ (hd.imp id (hsk.trans (hkq.trans (hqp.trans (hppv.trans
        ((Nat.le_add_right _ _).trans hsum.le))))).trans)).trans
      (hdisA _ _ (hd.imp (·.trans (hfs.trans (hsk.trans (hkq.trans hqp))))
        fun h => Or.inr (hsum.symm ▸ h)))⟩
  rw [memoryCost_bind', memoryCost_bind', writeRootHdrGenProg, memoryCost_writeBitsAtGenProg,
    memoryCost_pure, Nat.add_zero, hcntB, hH.2.2.2 _]
  rw [Nat.add_sub_cancel] at hpotA
  omega

private def rootPopAllLoopProg : ((RootForestEnv × ℕ) × ℕ) × ℕ → Memory.Prog ℕ :=
  fun ((ctx, rem₀), fuel) => iterate rootPopOneStepGenProg ctx fuel rem₀

private theorem realizes_rootPopAllLoop :
    Realizes .exact rootPopAllLoopProg encode encode
      (fun w ((ctx, rem₀), fuel) s =>
        iterationSafe rootPopOneStepGenProg RootPopOneStepPre w ctx fuel rem₀ s)
      (fun _ _ => 0) :=
  Realizes.iterate₀ encode encode realizes_rootPopOneStepGen fun ⟨⟨fe, u₁⟩, rem⟩ s => by
    simp only [rootPopOneStepGenProg, mkRootPoolEnvGenProg_eq, pure_bind, memoryCost_bind',
      writeRootHdrGenProg, memoryCost_writeBitsAtGenProg, memoryCost_pure, Nat.add_zero]
    omega

private theorem rootPopAllLoop_framedTriple {w totalBits V u₁ : ℕ} {fe : RootForestEnv}
    (hu : u₁ < fe.numRoots) :
    ∀ (rem : ℕ) {vals : ℕ → ℕ → ℕ} {s : Memory.State},
      RootForestEnvValid w totalBits V fe s →
      Memory.WellFormed w s →
      RootPoolRep V (rootPoolEnv fe) (rootCountsOf fe s.mem) vals s.mem →
      readRootCount fe s.mem u₁ = rem →
      let prog := rootPopAllLoopProg (((fe, u₁), rem), rem)
      iterationSafe rootPopOneStepGenProg RootPopOneStepPre w (fe, u₁) rem rem s ∧
      Memory.FramedTriple w s prog ((36 * fe.slabSize + 12) * rem)
        (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)) fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s.frontier ∧
        memoryCost prog s + 46 * rootPoolPot (rootPoolEnv fe) (rootCountsOf fe t.mem) t.mem ≤
          46 * rootPoolPot (rootPoolEnv fe) (rootCountsOf fe s.mem) s.mem + 96 * rem ∧
        readRootCount fe t.mem u₁ = 0 ∧
        readRootInsCount fe t.mem u₁ = readRootInsCount fe s.mem u₁ ∧
        extractBTreeSlice (rootSliceEnv fe u₁) fe.nSlice t.mem =
          extractBTreeSlice (rootSliceEnv fe u₁) fe.nSlice s.mem ∧
        RootPoolRep V (rootPoolEnv fe) (rootCountsOf fe t.mem) vals t.mem ∧
        RootOtherEq fe w u₁ s.mem t.mem
  | 0, _, _, _, hwf, hpool, hrc0 =>
    ⟨trivial, Memory.FramedTriple.pure ⟨hwf, rfl, by
        simp only [rootPopAllLoopProg, iterate, memoryCost_pure, Nat.mul_zero, Nat.add_zero,
          Nat.zero_add, le_refl],
      hrc0, rfl, rfl, hpool, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
      fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => rfl⟩⟩
  | k + 1, vals, s, hv, hwf, hpool, hrc_eq => by
    have h1 := framedTriple_with_realization (rootPopOneStep_framedTriple hv hwf hpool hu hrc_eq)
    obtain ⟨_, _, hr1, hwf1, hfr1, hpot1, hrc1, hri1, hsl1, hpool1, hoth1⟩ :=
      clientResult_width w _ _ ▸ clientState_width w _ _ ▸ h1.post
    obtain ⟨hsafe_k, hft_k⟩ := rootPopAllLoop_framedTriple hu k (hv.of_frontier hfr1.ge) hwf1 hpool1
      hrc1
    refine ⟨⟨⟨totalBits, V, vals, hv, hpool, hu, Nat.succ_pos k, hrc_eq.symm⟩, by
        rw [hr1]
        exact hsafe_k⟩,
      ((h1.mono le_rfl fun _ _ ⟨hr, hs, _⟩ => by
        rw [hr, hs, hr1]
        exact hft_k.mono le_rfl fun _ _ ⟨hwf2, hfr2, hpot2, hrc2, hri2, hsl2, hpool2, hoth2⟩ =>
          ⟨hwf2, hfr2.trans hfr1, by
              rw [show rootPopAllLoopProg (((fe, u₁), k + 1), k + 1) =
                rootPopOneStepGenProg ((fe, u₁), k + 1) >>= fun rem =>
                  rootPopAllLoopProg (((fe, u₁), rem), k) from rfl, memoryCost_bind', hr1]
              omega,
            hrc2, hri2.trans hri1, hsl2.trans hsl1, hpool2, hoth2.trans hoth1⟩).bind_same).mono
        (by rw [Nat.mul_succ, Nat.add_comm]) fun _ _ h => h⟩

/-- Clear all entries of root `u₁` (`O(count + 1)` amortized), resetting its B+-tree,
setting `insCount := 0`, and popping its `count` values from `RootPool`. -/
def rootClearOneGenProg : RootForestEnv × ℕ → Memory.Prog Unit
  | (fe, u₁) => do
    let se ← mkRootSliceEnvGenProg (fe, u₁)
    btreeResetGenProg se
    writeRootHdrGenProg (fe, (2 * u₁ + 1, 0))
    let count ← readRootHdrGenProg (fe, 2 * u₁)
    let _ ← rootPopAllLoopProg (((fe, u₁), count), count)
    pure ()

/-- Admissibility domain for `rootClearOneGenProg`. -/
@[expose] def RootClearOnePre (w : ℕ) : RootForestEnv × ℕ → Memory.State → Prop
  | (fe, u₁), s =>
    ∃ totalBits V vals,
      RootForestEnvValid w totalBits V fe s ∧
      RootPoolRep V (rootPoolEnv fe) (rootCountsOf fe s.mem) vals s.mem ∧
      u₁ < fe.numRoots

private def rootClearPrefixProg (fe : RootForestEnv) (u₁ : ℕ) : Memory.Prog ℕ := do
  btreeResetGenProg (rootSliceEnv fe u₁)
  writeRootHdrGenProg (fe, (2 * u₁ + 1, 0))
  readRootHdrGenProg (fe, 2 * u₁)

private theorem rootClearOne_prefix {w totalBits V u₁ : ℕ} {fe : RootForestEnv}
    {vals : ℕ → ℕ → ℕ} {s : Memory.State} (hv : RootForestEnvValid w totalBits V fe s)
    (hwf : Memory.WellFormed w s)
    (hpool : RootPoolRep V (rootPoolEnv fe) (rootCountsOf fe s.mem) vals s.mem)
    (hu : u₁ < fe.numRoots) :
    Memory.FramedTriple w s (rootClearPrefixProg fe u₁) 14
      (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)) fun r t =>
      r = readRootCount fe s.mem u₁ ∧ Memory.WellFormed w t ∧ t.frontier = s.frontier ∧
      (extractBTreeSlice (rootSliceEnv fe u₁) fe.nSlice t.mem).alloc = 0 ∧
      readRootInsCount fe t.mem u₁ = 0 ∧ readRootCount fe t.mem u₁ = readRootCount fe s.mem u₁ ∧
      RootPoolRep V (rootPoolEnv fe) (rootCountsOf fe t.mem) vals t.mem ∧
      rootPoolPot (rootPoolEnv fe) (rootCountsOf fe t.mem) t.mem =
        rootPoolPot (rootPoolEnv fe) (rootCountsOf fe s.mem) s.mem ∧
      RootOtherEq fe w u₁ s.mem t.mem := by
  rcases hv.w_eq with rfl
  refine ((btreeResetGenProg_framedTriple (hv.slice hu) hwf).mono le_rfl
    fun _ s1 ⟨hwf1, hfr1, ha1, _, _, hdis1, _⟩ => ?_).bind_same (c₂ := 6)
  have hR := slice_write_frame (V := V) rfl hu fun _ _ h => hdis1 _ _ h
  refine (((writeRootHdr_framedTriple (hv.of_frontier hfr1.ge) hwf1 (by omega)
    (Nat.two_pow_pos _)).mono le_rfl fun _ s2 ⟨hwf2, hfr2, hri2, hoth2, hdis2⟩ => ?_).bind
    (c₂ := 2)).frame_mono (Set.union_empty _).subset
  have hH := hdr_write_frame (V := V) rfl fun _ _ h => hdis2 _ _ (Or.inr h)
  have hrc2 : ∀ u < fe.numRoots, readRootCount fe s2.mem u = readRootCount fe s.mem u :=
    fun u hu' => (hoth2 (2 * u) (by omega) (by omega)).trans (hR.2.1 u hu').1
  have hcnt2 : rootCountsOf fe s2.mem = rootCountsOf fe s.mem := funext fun u => by
    by_cases hu' : u < fe.numRoots <;> simp only [rootCountsOf, hu', ↓reduceIte]
    exact hrc2 u hu'
  obtain ⟨_, hsk, hkq, hqp, hppv, hsum, _⟩ := rootOff_le fe
  have hk_end := hkq.trans (hqp.trans (hppv.trans ((Nat.le_add_right _ _).trans hsum.le)))
  refine (readRootHdr_framedTriple ((hv.of_frontier hfr1.ge).of_frontier hfr2.ge)
    (by omega)).mono le_rfl fun _ _ ⟨hr3, hs3⟩ => hs3 ▸ ⟨hr3.trans (hrc2 u₁ hu), hwf2,
    hfr2.trans hfr1, (congrArg BTreeSlice.alloc (hH.1 u₁ hu)).trans ha1, hri2, hrc2 u₁ hu,
    hcnt2 ▸ hR.1 ▸ hH.2.2.1 _ vals (hR.2.2.2.2.2.1 vals hpool),
    by rw [hcnt2, hH.2.2.2 _, ← hR.1, hR.2.2.2.2.2.2, hR.1], fun u hu' _ => hrc2 u hu',
    fun u hu' _ => (hoth2 (2 * u + 1) (by omega) (by omega)).trans (hR.2.1 u hu').2,
    fun u hu' h => (hH.1 u hu').trans (hR.2.2.2.2.1 u hu' h),
    fun u hu' i hi' => ⟨(hH.2.1 u hu' i).1.trans (hR.2.2.1 u hu' i hi').1,
      (hH.2.1 u hu' i).2.trans (hR.2.2.1 u hu' i hi').2⟩,
    fun _ _ hd => (hdis2 _ _ (hd.imp id (hsk.trans hk_end).trans)).trans (hdis1 _ _ (hd.imp
      (·.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
      (((Nat.add_assoc (rootSlicesOff fe) _ _ ▸ Nat.add_le_add_left
        (Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := oneSliceBits fe) hu)
        (rootSlicesOff fe)).trans hk_end).trans ·)))⟩

/-- Uniform parameter-free `Realizes .exact` certificate for `rootClearOneGenProg`. -/
theorem realizes_rootClearOneGen :
    Realizes .exact rootClearOneGenProg encode encode RootClearOnePre (fun _ _ => 0) := by
  realize [realizes_mkRootSliceEnvGen, realizes_btreeResetGen, realizes_writeRootHdrGen,
    realizes_readRootHdrGen, realizes_rootPopAllLoop] <;>
    try rw [clientState_mkRootSliceEnvGenProg, clientResult_mkRootSliceEnvGenProg]
  · exact match h with | ⟨t, V, _, hv, _, hu⟩ => ⟨t, V, hv, hu⟩
  · exact match h with | ⟨t, _, _, hv, _, hu⟩ => ⟨t, d.1.nSlice, hv.slice hu⟩
  · exact match h with | ⟨_, _, _, hv, _, hu⟩ => (rootHdr_facts hv (by omega)).2.2.2.2
  · obtain ⟨t, V, _, hv, _, hu⟩ := h
    exact ⟨t, V, hv_after_reset hv hmem hu, by omega, Nat.two_pow_pos _⟩
  · exact match h with | ⟨_, _, _, hv, _, hu⟩ => (rootHdr_facts hv (by omega)).2.2.2.2
  · rw [writeRootHdrGenProg, clientState_writeBitsAtGenProg]
    obtain ⟨t, V, _, hv, _, hu⟩ := h
    exact ⟨t, V, (hv_after_reset hv hmem hu).of_frontier le_rfl, by omega⟩
  · obtain ⟨_, _, _, hv, hpool, hu⟩ := h
    have hpre := (rootClearOne_prefix hv hmem hpool hu).post
    simp only [rootClearPrefixProg, clientState_width w, clientResult_width w,
      StateTransitionSpec.clientState_bind, StateTransitionSpec.clientResult_bind] at hpre
    obtain ⟨hr, hwf2, hfr2, _, _, hrc2, hpool2, _, _⟩ := hpre
    exact (rootPopAllLoop_framedTriple hu _ (hv.of_frontier hfr2.ge) hwf2 hpool2
      (hrc2.trans hr.symm)).1

private theorem rootClearOne_core_rep {U V n R p_min q_min p_max q_max : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv}
    {rootsTbl :
      Fin ((canonicalSchedule h).numNodes 1) →
        StorageTable ((canonicalSchedule h).idBits 1) ((canonicalSchedule h).tableCap 1)
          ((canonicalSchedule h).quotUniv 1) (canonicalSchedule h).valBound}
    {vals : ℕ → ℕ → ℕ} {mem₀ mem₃ : ℕ → ℕ} (hcore : RootForestCoreRep h fe vals mem₀)
    (hq_tbl : ∀ (u' : Fin ((canonicalSchedule h).numNodes 1))
        (k : Fin (2 ^ (canonicalSchedule h).idBits 1)),
      ((rootsTbl u').query k).map (fun qv => (qv.1.val, qv.2.val)) =
        (rootMapOf fe mem₀ u'.val k.val).map fun idx =>
          (readRootQuot fe mem₀ u'.val idx, vals u'.val idx))
    {u₁ : Fin ((canonicalSchedule h).numNodes 1)}
    (hpool3 : RootPoolRep V (rootPoolEnv fe) (rootCountsOf fe mem₃) vals mem₃)
    (hrc_self : readRootCount fe mem₃ u₁.val = 0)
    (hri_self : readRootInsCount fe mem₃ u₁.val = 0)
    (hsl_self : (extractBTreeSlice (rootSliceEnv fe u₁.val) fe.nSlice mem₃).alloc = 0)
    (hoth : RootOtherEq fe fe.w u₁.val mem₀ mem₃) :
    let emptyTbl := StorageTable.empty ((canonicalSchedule h).idBits 1)
      ((canonicalSchedule h).tableCap 1) ((canonicalSchedule h).quotUniv_pos 1)
      (canonicalSchedule h).val_pos
    RootStorageRep h fe (Function.update rootsTbl u₁ emptyTbl) mem₃ := by
  intro emptyTbl
  obtain ⟨hrcO, hriO, hslO, hkq, _⟩ := hoth
  have hmap0 : rootMapOf fe mem₃ u₁.val = fun _ => none := funext fun _ => by
    simp only [rootMapOf, rootMapPrefix, hrc_self, List.range_zero, List.find?_nil]
  have hmap : ∀ u < fe.numRoots, u ≠ u₁.val → rootMapOf fe mem₃ u = rootMapOf fe mem₀ u :=
    fun u hu' hn => (congrArg (rootMapPrefix fe mem₃ u) (hrcO u hu' hn)).trans
      (rootMapPrefix_congr fun i hi => (hkq u hu' i (hi.trans_le (rootCount_le_tc hcore hu'))).1)
  have hk := fun u hu' hn i (hi : i < readRootCount fe mem₃ u) =>
    hkq u hu' i ((hrcO u hu' hn ▸ hi).trans_le (rootCount_le_tc hcore hu'))
  refine ⟨vals, ⟨hcore.fe_eq, hpool3,
      fun u hu' => (eq_or_ne u u₁.val).elim (· ▸ hri_self.symm ▸ Nat.zero_le _)
        fun hn => (hriO u hu' hn).symm ▸ hcore.insCount_le u hu',
      fun u hu' i hi => (eq_or_ne u u₁.val).elim
        (fun e => absurd (hrc_self ▸ e ▸ hi) (Nat.not_lt_zero _))
        fun hn => (hk u hu' hn i hi).2.symm ▸ hcore.quot_lt u hu' i (hrcO u hu' hn ▸ hi),
      fun u hu' i hi j hj he => (eq_or_ne u u₁.val).elim
        (fun e => absurd (hrc_self ▸ e ▸ hi) (Nat.not_lt_zero _))
        fun hn => hcore.key_inj u hu' i (hrcO u hu' hn ▸ hi) j (hrcO u hu' hn ▸ hj)
          ((hk u hu' hn i hi).1.symm.trans (he.trans (hk u hu' hn j hj).1)),
      fun u hu' => (eq_or_ne u u₁.val).elim
        (· ▸ hri_self.symm ▸ hmap0.symm ▸ Or.inl ⟨hsl_self, rfl⟩)
        fun hn => (hriO u hu' hn).symm ▸ (hmap u hu' hn).symm ▸ (hslO u hu' hn).symm ▸
          hcore.slice_valid u hu'⟩, fun u' k' => ?_⟩
  rcases eq_or_ne u' u₁ with rfl | hn
  · simp only [emptyTbl, Function.update_self, hmap0, StorageTable.query_empty, Option.map_none]
  · have hu' : u'.val < fe.numRoots := hcore.fe_eq ▸ u'.isLt
    rw [Function.update_of_ne hn, hmap u'.val hu' (Fin.val_ne_of_ne hn), hq_tbl u' k']
    rcases hm' : rootMapOf fe mem₀ u'.val k'.val with _ | j
    · rfl
    · rw [Option.map_some, Option.map_some, (hkq u'.val hu' j
        (((rootMapPrefix_eq_some_iff (hcore.key_inj u'.val hu')).mp hm').1.trans_le
          (rootCount_le_tc hcore hu'))).2]

/-- `Memory.FramedTriple` specification for `rootClearOneGenProg`: clears root `u₁` in worst-case
cost `(36 * fe.slabSize + 12) * card + 14` and amortized `209 * card + 14` against `rootForestPot`,
updating `rootsTbl u₁` to `StorageTable.empty` while preserving disjoint bitstream reads. -/
theorem rootClearOneGenProg_framedTriple {U V n R p_min q_min p_max q_max w totalBits : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv}
    {rootsTbl :
      Fin ((canonicalSchedule h).numNodes 1) →
        StorageTable ((canonicalSchedule h).idBits 1) ((canonicalSchedule h).tableCap 1)
          ((canonicalSchedule h).quotUniv 1) (canonicalSchedule h).valBound}
    {s : Memory.State} (hv : RootForestEnvValid w totalBits V fe s)
    (hwf : Memory.WellFormed w s) (hrep : RootStorageRep h fe rootsTbl s.mem)
    (u₁ : Fin ((canonicalSchedule h).numNodes 1)) :
    let prog := rootClearOneGenProg (fe, u₁.val)
    let emptyTbl := StorageTable.empty ((canonicalSchedule h).idBits 1)
      ((canonicalSchedule h).tableCap 1) ((canonicalSchedule h).quotUniv_pos 1)
      (canonicalSchedule h).val_pos
    Memory.FramedTriple w s prog
      ((36 * fe.slabSize + 12) * (rootsTbl u₁).tableMeta.dom.card + 14)
      (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)) fun () t =>
      Memory.WellFormed w t ∧
      t.frontier = s.frontier ∧
      memoryCost prog s + rootForestPot fe t.mem ≤
        rootForestPot fe s.mem + 209 * (rootsTbl u₁).tableMeta.dom.card + 14 ∧
      RootStorageRep h fe (Function.update rootsTbl u₁ emptyTbl) t.mem ∧
      (∀ off width,
        (off + width ≤ fe.forestBitOff ∨ fe.forestBitOff + rootForestBits fe ≤ off) →
        readBitsAt fe.streamBase off width w t.mem =
          readBitsAt fe.streamBase off width w s.mem) := by
  intro prog emptyTbl
  rcases hv.w_eq with rfl
  have hcard := hrep.count_eq_card_dom u₁
  obtain ⟨vals, hcore, hq_tbl⟩ := hrep
  have hu : u₁.val < fe.numRoots := hcore.fe_eq ▸ u₁.isLt
  have hpre := framedTriple_with_realization (rootClearOne_prefix hv hwf hcore.pool hu)
  have hm_pre := memoryCost_eq_totalCost fe.w _ s ▸ hpre.cost_le
  rw [show prog = rootClearPrefixProg fe u₁.val >>= fun count =>
      rootPopAllLoopProg (((fe, u₁.val), count), count) >>= fun _ => pure () by
    simp only [prog, rootClearOneGenProg, rootClearPrefixProg, mkRootSliceEnvGenProg_eq,
      pure_bind, bind_assoc]]
  refine ((hpre.mono le_rfl fun _ s2 ⟨hr2_eq, hs2_eq, hr2, hwf2, hfr2, ha1, hri2, hrc2, hpool2,
      hpot2, hoth2⟩ => ?_).bind_same
    (c₂ := (36 * fe.slabSize + 12) * (rootsTbl u₁).tableMeta.dom.card)).mono (Nat.add_comm 14 _).le
    fun _ _ h => h
  rw [hr2, hcard]
  refine (((rootPopAllLoop_framedTriple hu (rootsTbl u₁).tableMeta.dom.card
      (hv.of_frontier hfr2.ge) hwf2 hpool2 (hrc2.trans hcard)).2).mono le_rfl
    fun _ s4 ⟨hwf4, hfr4, hpot4, hrc4, hri4, hsl4, hpool4, hoth4⟩ =>
      let hoth := hoth4.trans hoth2
      Memory.FramedTriple.pure (c := 0) ⟨hwf4, hfr4.trans hfr2, ?_,
        rootClearOne_core_rep hcore hq_tbl hpool4 hrc4 (hri4.trans hri2)
          ((congrArg BTreeSlice.alloc hsl4).trans ha1) hoth, hoth.2.2.2.2⟩).bind_same (c₂ := 0)
  have hins : (∑ u ∈ range fe.numRoots, readRootInsCount fe s4.mem u) ≤
      ∑ u ∈ range fe.numRoots, readRootInsCount fe s.mem u :=
    Finset.sum_le_sum fun u hm => (eq_or_ne u u₁.val).elim
      (· ▸ (hri4.trans hri2).symm ▸ Nat.zero_le _)
      fun hn => ((hoth4.trans hoth2).2.1 u (mem_range.mp hm) hn).le
  rw [memoryCost_bind', ← hr2_eq, ← hs2_eq, hr2, hcard, memoryCost_bind', memoryCost_pure,
    Nat.add_zero]
  rw [hpot2] at hpot4
  dsimp only [rootForestPot]
  omega

/-! ## Section 4: Full-Forest Initialization (`rootInitAllGenProg`) -/

private def rootInitSliceStepGenProg : RootForestEnv × ℕ → Memory.Prog Unit
  | (fe, k) => do
    let se ← mkRootSliceEnvGenProg (fe, k)
    btreeResetGenProg se
    writeRootHdrGenProg (fe, (2 * k, 0))
    writeRootHdrGenProg (fe, (2 * k + 1, 0))

private def RootInitSliceStepPre (w : ℕ) : RootForestEnv × ℕ → Memory.State → Prop
  | (fe, k), s => ∃ totalBits V, RootForestEnvValid w totalBits V fe s ∧ k < fe.numRoots

private theorem realizes_rootInitSliceStepGen :
    Realizes .exact rootInitSliceStepGenProg encode encode RootInitSliceStepPre (fun _ _ => 0) := by
  realize [realizes_mkRootSliceEnvGen, realizes_btreeResetGen, realizes_writeRootHdrGen] <;>
    try rw [clientState_mkRootSliceEnvGenProg, clientResult_mkRootSliceEnvGenProg]
  · exact h
  · exact match h with | ⟨t, _, hv, hk⟩ => ⟨t, d.1.nSlice, hv.slice hk⟩
  · exact match h with | ⟨_, _, hv, hk⟩ => (rootHdr_facts hv (by omega)).2.2.2.2
  · obtain ⟨t, V, hv, hk⟩ := h
    exact ⟨t, V, hv_after_reset hv hmem hk, by omega, Nat.two_pow_pos _⟩
  · exact match h with | ⟨_, _, hv, hk⟩ => (rootHdr_facts hv (by omega)).2.2.2.2
  · rw [writeRootHdrGenProg, clientState_writeBitsAtGenProg]
    obtain ⟨t, V, hv, hk⟩ := h
    exact ⟨t, V, (hv_after_reset hv hmem hk).of_frontier le_rfl, by omega, Nat.two_pow_pos _⟩

private theorem rootInitSliceStep_framedTriple {w totalBits V k : ℕ} {fe : RootForestEnv}
    {s : Memory.State} (hv : RootForestEnvValid w totalBits V fe s)
    (hwf : Memory.WellFormed w s) (hk : k < fe.numRoots) :
    Memory.FramedTriple w s (rootInitSliceStepGenProg (fe, k)) 16
      (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)) fun () t =>
      Memory.WellFormed w t ∧
      t.frontier = s.frontier ∧
      readRootCount fe t.mem k = 0 ∧
      readRootInsCount fe t.mem k = 0 ∧
      (extractBTreeSlice (rootSliceEnv fe k) fe.nSlice t.mem).alloc = 0 ∧
      (∀ u < k,
        readRootCount fe t.mem u = readRootCount fe s.mem u ∧
        readRootInsCount fe t.mem u = readRootInsCount fe s.mem u ∧
        extractBTreeSlice (rootSliceEnv fe u) fe.nSlice t.mem =
          extractBTreeSlice (rootSliceEnv fe u) fe.nSlice s.mem) ∧
      (∀ off width,
        (off + width ≤ fe.forestBitOff ∨ rootKeyArrOff fe ≤ off) →
        readBitsAt fe.streamBase off width w t.mem =
          readBitsAt fe.streamBase off width w s.mem) := by
  rcases hv.w_eq with rfl
  rw [rootInitSliceStepGenProg, mkRootSliceEnvGenProg_eq, pure_bind]
  refine ((btreeResetGenProg_framedTriple (hv.slice hk) hwf).mono le_rfl
    fun _ s1 ⟨hwf1, hfr1, ha1, _, _, hdis1, _⟩ => ?_).bind_same (c₂ := 8)
  have hR := slice_write_frame (V := V) rfl hk fun _ _ h => hdis1 _ _ h
  refine ((writeRootHdr_framedTriple (hv.of_frontier hfr1.ge) hwf1 (by omega)
    (Nat.two_pow_pos _)).mono le_rfl fun _ s2 ⟨hwf2, hfr2, hrc2, hoth2, hdis2⟩ => ?_).bind_same
    (c₂ := 4)
  refine (writeRootHdr_framedTriple ((hv.of_frontier hfr1.ge).of_frontier hfr2.ge) hwf2
    (by omega) (Nat.two_pow_pos _)).mono le_rfl
    fun _ s3 ⟨hwf3, hfr3, hri3, hoth3, hdis3⟩ => ?_
  have hH2 := hdr_write_frame (V := V) rfl fun _ _ h => hdis2 _ _ (Or.inr h)
  have hH3 := hdr_write_frame (V := V) rfl fun _ _ h => hdis3 _ _ (Or.inr h)
  let l := Nat.le_add_right
  exact ⟨hwf3, hfr3.trans (hfr2.trans hfr1),
    (hoth3 (2 * k) (by omega) (by omega)).trans hrc2, hri3,
    (congrArg BTreeSlice.alloc ((hH3.1 k hk).trans (hH2.1 k hk))).trans ha1,
    fun u hu => have hu' := hu.trans hk
      ⟨(hoth3 (2 * u) (by omega) (by omega)).trans
          ((hoth2 (2 * u) (by omega) (by omega)).trans (hR.2.1 u hu').1),
        (hoth3 (2 * u + 1) (by omega) (by omega)).trans
          ((hoth2 (2 * u + 1) (by omega) (by omega)).trans (hR.2.1 u hu').2),
        (hH3.1 u hu').trans ((hH2.1 u hu').trans (hR.2.2.2.2.1 u hu' hu.ne))⟩,
    fun _ _ hd => (hdis3 _ _ (hd.imp id (l _ _).trans)).trans
      ((hdis2 _ _ (hd.imp id (l _ _).trans)).trans (hdis1 _ _ (hd.imp
        (·.trans ((l _ _).trans (l _ _))) ((Nat.add_assoc (rootSlicesOff fe) _ _ ▸
          Nat.add_le_add_left (Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := oneSliceBits fe) hk)
            (rootSlicesOff fe)).trans ·))))⟩

private theorem rootInitSliceLoop_framed {w totalBits V : ℕ} {fe : RootForestEnv}
    {s₀ : Memory.State} (hv₀ : RootForestEnvValid w totalBits V fe s₀)
    (hwf₀ : Memory.WellFormed w s₀) :
    forRangeSafe rootInitSliceStepGenProg RootInitSliceStepPre w fe fe.numRoots s₀ ∧
    Memory.FramedTriple w s₀ (forRangeProg rootInitSliceStepGenProg fe fe.numRoots)
      (16 * fe.numRoots) (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w))
      fun () t =>
      t.frontier = s₀.frontier ∧
      Memory.WellFormed w t ∧
      (∀ u < fe.numRoots,
        readRootCount fe t.mem u = 0 ∧
        readRootInsCount fe t.mem u = 0 ∧
        (extractBTreeSlice (rootSliceEnv fe u) fe.nSlice t.mem).alloc = 0) ∧
      (∀ off width,
        (off + width ≤ fe.forestBitOff ∨ rootKeyArrOff fe ≤ off) →
        readBitsAt fe.streamBase off width w t.mem =
          readBitsAt fe.streamBase off width w s₀.mem) :=
  forRangeProg_framed (body := rootInitSliceStepGenProg) (bodySafe := RootInitSliceStepPre)
    (env := fe) (n := fe.numRoots) (c := 16)
    (fun k t => t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      (∀ u < k, readRootCount fe t.mem u = 0 ∧ readRootInsCount fe t.mem u = 0 ∧
        (extractBTreeSlice (rootSliceEnv fe u) fe.nSlice t.mem).alloc = 0) ∧
      (∀ off width, (off + width ≤ fe.forestBitOff ∨ rootKeyArrOff fe ≤ off) →
        readBitsAt fe.streamBase off width w t.mem = readBitsAt fe.streamBase off width w s₀.mem))
    ⟨rfl, hwf₀, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
    (fun _ hk _ ⟨hfr, hwf, hz, hd⟩ _ =>
      ⟨⟨totalBits, V, hv₀.of_frontier hfr.ge, hk⟩,
        (rootInitSliceStep_framedTriple (hv₀.of_frontier hfr.ge) hwf hk).mono le_rfl
          fun _ _ ⟨hwf', hfr', hrc', hri', ha', hp, hd'⟩ =>
            ⟨hfr'.trans hfr, hwf', fun u hu =>
              (eq_or_lt_of_le (Nat.le_of_lt_succ hu)).elim (· ▸ ⟨hrc', hri', ha'⟩) fun hk' =>
                ⟨(hp u hk').1.trans (hz u hk').1, (hp u hk').2.1.trans (hz u hk').2.1,
                  (congrArg BTreeSlice.alloc (hp u hk').2.2).trans (hz u hk').2.2⟩,
              fun _ _ h => (hd' _ _ h).trans (hd _ _ h)⟩⟩)
    fun _ h _ => h

/-- Initialize the entire level-1 root storage forest in `O(N_1)` worst-case steps, establishing
`RootStorageRep` on empty tables with `rootForestPot = 0`. -/
def rootInitAllGenProg : RootForestEnv → Memory.Prog Unit
  | fe => do
    let pe ← mkRootPoolEnvGenProg fe
    poolInitDirGenProg pe
    forRangeProg rootInitSliceStepGenProg fe fe.numRoots

/-- Admissibility domain for `rootInitAllGenProg`. -/
@[expose] def RootInitAllPre (w : ℕ) : RootForestEnv → Memory.State → Prop
  | fe, s => ∃ totalBits V, RootForestEnvValid w totalBits V fe s

/-- Uniform parameter-free `Realizes .exact` certificate for `rootInitAllGenProg`. -/
theorem realizes_rootInitAllGen :
    Realizes .exact rootInitAllGenProg encode encode RootInitAllPre (fun _ _ => 0) := by
  have hlp := realizes_forRangeProg realizes_rootInitSliceStepGen fun ⟨fe, k⟩ s => by
    simp only [rootInitSliceStepGenProg, mkRootSliceEnvGenProg_eq, pure_bind, memoryCost_bind',
      writeRootHdrGenProg, memoryCost_writeBitsAtGenProg]
    omega
  realize [realizes_mkRootPoolEnvGen, realizes_poolInitDirGen, hlp] <;>
    try rw [clientState_mkRootPoolEnvGenProg, clientResult_mkRootPoolEnvGenProg]
  · exact h
  · exact match h with | ⟨t, V, hv⟩ => ⟨t, V, hv.pool, hv.frontier_le⟩
  · obtain ⟨_, _, hv⟩ := h
    obtain ⟨hfr1, hwf1, _, _, _⟩ :=
      clientState_width w _ _ ▸ (poolInitDir_framedTriple hv.pool hmem hv.frontier_le).post
    exact (rootInitSliceLoop_framed (hv.of_frontier hfr1.ge) hwf1).1

/-- `Memory.FramedTriple` specification for `rootInitAllGenProg` (`cost ≤ 20 * fe.numRoots + 8`),
establishing `RootStorageRep` on empty tables with `rootForestPot = 0` while preserving disjoint
bitstream reads. -/
theorem rootInitAllGenProg_framedTriple {U V n R p_min q_min p_max q_max w totalBits : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {fe : RootForestEnv} {s : Memory.State}
    (hv : RootForestEnvValid w totalBits V fe s) (hwf : Memory.WellFormed w s)
    (hfe : fe = canonicalRootForestEnv h fe.w fe.streamBase fe.forestBitOff) :
    let emptyTbls :
        Fin ((canonicalSchedule h).numNodes 1) →
          StorageTable ((canonicalSchedule h).idBits 1) ((canonicalSchedule h).tableCap 1)
            ((canonicalSchedule h).quotUniv 1) (canonicalSchedule h).valBound :=
      fun _ => StorageTable.empty _ _ ((canonicalSchedule h).quotUniv_pos 1)
        (canonicalSchedule h).val_pos
    Memory.FramedTriple w s (rootInitAllGenProg fe) (20 * fe.numRoots + 8)
      (Set.Ico fe.streamBase (fe.streamBase + packedWords totalBits 1 w)) fun () t =>
      Memory.WellFormed w t ∧
      t.frontier = s.frontier ∧
      rootForestPot fe t.mem = 0 ∧
      RootStorageRep h fe emptyTbls t.mem ∧
      (∀ off width,
        (off + width ≤ fe.forestBitOff ∨ fe.forestBitOff + rootForestBits fe ≤ off) →
        readBitsAt fe.streamBase off width w t.mem =
          readBitsAt fe.streamBase off width w s.mem) := by
  intro emptyTbls
  dsimp only [rootInitAllGenProg]
  rw [mkRootPoolEnvGenProg_eq, pure_bind]
  refine (((poolInitDir_framedTriple hv.pool hwf hv.frontier_le).mono le_rfl
    fun _ s1 ⟨hfr1, hwf1, hpool1, hpot1, hdis1⟩ => ?_).bind_same
    (c₂ := 16 * fe.numRoots)).mono
    (Nat.add_right_comm (4 * fe.numRoots) 8 (16 * fe.numRoots) ▸
      Nat.add_mul 4 16 fe.numRoots ▸ le_rfl) fun _ _ h => h
  refine (rootInitSliceLoop_framed (hv.of_frontier hfr1.ge) hwf1).2.mono le_rfl
    fun _ s2 ⟨hfr2, hwf2, hz2, hdis2⟩ => ?_
  have hcnt2 : rootCountsOf fe s2.mem = fun _ => 0 := funext fun u => by
    by_cases hu : u < fe.numRoots <;> simp only [rootCountsOf, hu, ↓reduceIte]
    exact (hz2 u hu).1
  have hz0 : ∀ u < fe.numRoots, rootMapOf fe s2.mem u = fun _ => none := fun u hu =>
    funext fun _ => by simp only [rootMapOf, rootMapPrefix, (hz2 u hu).1, List.range_zero,
      List.find?_nil]
  have hpf := rootPool_frame_of_ge (V := V) fun _ _ hlo =>
    hv.w_eq ▸ hdis2 _ _ (Or.inr (((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans hlo))
  obtain ⟨hfs, hsk, hkq, hqp, hppv, hsum, _⟩ := rootOff_le fe
  refine ⟨hwf2, hfr2.trans hfr1, by
      simp only [rootForestPot, hcnt2, (hpf.2 _).trans hpot1,
        Finset.sum_eq_zero fun u hm => (hz2 u (mem_range.mp hm)).2.1, Nat.mul_zero, Nat.add_zero],
    ⟨fun _ _ => 0, ⟨hfe, hcnt2.symm ▸ hpf.1 (fun _ => 0) (fun _ _ => 0) hpool1,
      fun u hu => (hz2 u hu).2.1 ▸ Nat.zero_le _,
      fun u hu _ hi => absurd ((hz2 u hu).1 ▸ hi) (Nat.not_lt_zero _),
      fun u hu _ hi => absurd ((hz2 u hu).1 ▸ hi) (Nat.not_lt_zero _),
      fun u hu => (hz2 u hu).2.1.symm ▸ Or.inl ⟨(hz2 u hu).2.2, hz0 u hu⟩⟩,
      fun u₁ _ => by simp only [emptyTbls, StorageTable.query_empty, hz0 u₁.val (hfe ▸ u₁.isLt),
        Option.map_none]⟩,
    fun _ _ hd => (hdis2 _ _ (hd.imp id
      (hkq.trans (hqp.trans (hppv.trans ((Nat.le_add_right _ _).trans hsum.le)))).trans)).trans ?_⟩
  rw [poolDirBits, poolDirFields_rootPoolEnv hv.slabSize_ge] at hdis1
  exact hdis1 _ _ (hd.imp (·.trans (hfs.trans (hsk.trans (hkq.trans hqp))))
    fun h => (Nat.le_add_right _ _).trans (hsum.symm ▸ h))

/-! ## Section 5: Closed Non-Vacuity Witness -/

/-- Concrete `ValidRegime` witness (`V = 3`) for non-vacuity examples. -/
theorem witnessRegime3 :
    ValidRegime (thresholdN 1 1 ^ 2) 3 (thresholdN 1 1) (2 ^ (thresholdLogN 1 1 - 2)) 1 1 1 1 := by
  have h4 := ValidRegime.four_le_thresholdLogN 1 1
  have htn := thresholdN_eq 1 1
  refine ⟨le_rfl, le_rfl, le_rfl, by decide, le_rfl, (pow_one _).ge, (pow_one _).le,
    Nat.two_pow_pos _, htn ▸ Nat.pow_le_pow_right Nat.two_pos (by omega), ?_⟩
  rw [htn, Nat.log_pow Nat.one_lt_two, show (2 ^ thresholdLogN 1 1) ^ 10 =
      (2 ^ (thresholdLogN 1 1 - 2)) ^ 10 * (2 ^ 2) ^ 10 by
    rw [← Nat.mul_pow, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]]
  exact Nat.mul_le_mul_left _ <| ((by decide : (2 ^ 2) ^ 10 ≤ 2560000).trans
    ((Nat.le_mul_of_pos_right _ (by decide : 1 ≤ 6 ^ 4)).trans (poly_le_thresholdLogN 1 1)))

private example :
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
  generalize htb : rootForestBits (canonicalRootForestEnv witnessRegime3 0 0 0) + 1 = totalBits
  generalize hw : max (2 * thresholdLogN 1 1) (Nat.clog 2 totalBits + 2) = w
  let s : Memory.State := { mem := fun _ => 0, frontier := packedWords totalBits 1 w }
  have hbits : 0 + rootForestBits (canonicalRootForestEnv witnessRegime3 w 0 0) < totalBits :=
    Nat.zero_add _ ▸ htb ▸ Nat.lt_succ_self _
  have hv := canonicalRootForestEnv_valid witnessRegime3 (totalBits := totalBits) (streamBase := 0)
    (forestBitOff := 0) (s := s)
    (by rw [← hw, thresholdN_eq 1 1, ← Nat.pow_mul, mul_comm]
        exact Nat.pow_le_pow_right Nat.two_pos (le_max_left _ _))
    ((Nat.le_succ 3).trans (Nat.pow_le_pow_right Nat.two_pos
      (hw ▸ (Nat.le_add_left 2 _).trans (le_max_right _ _))))
    hbits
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
    have hc := Nat.le_pow_clog Nat.one_lt_two totalBits
    have h4 : 2 ^ Nat.clog 2 totalBits * 4 ≤ 2 ^ w :=
      Nat.pow_add 2 _ 2 ▸ Nat.pow_le_pow_right Nat.two_pos (hw ▸ le_max_right _ _)
    ⟨(Nat.add_le_add_right hdiv 2).trans_lt <|
        (Nat.add_lt_add_of_le_of_lt hc (Nat.lt_of_lt_of_le (Nat.lt_succ_self 2)
          (Nat.le_mul_of_pos_left 3 (Nat.two_pow_pos _)))).trans_le <|
        (Nat.mul_one _ ▸ (Nat.mul_add (2 ^ Nat.clog 2 totalBits) 1 3).symm) ▸ h4,
      fun _ => Nat.two_pow_pos _⟩
  have h2c : 2 ≤ Nat.clog 2 ((canonicalSchedule witnessRegime3).cap + 2) :=
    (show 2 ≤ Nat.clog 2 (2 ^ 2) from (Nat.clog_pow 2 2 Nat.one_lt_two).ge).trans
      (Nat.clog_mono_right 2 (Nat.add_le_add_right (canonicalSchedule witnessRegime3).two_le_cap 2))
  exact ⟨_, _, _, _, _, _, _, _, w, totalBits, witnessRegime3, s,
    (Nat.lt_succ_self 1).trans (Nat.lt_succ_self 2), hv.numRoots_pos,
    (Nat.le_add_left 2 2).trans (Nat.pow_le_pow_left h2c 2),
    (rootInitAllGenProg_framedTriple hv hwf rfl).mono le_rfl
      fun _ t₁ ⟨hwf1, hfr1, hpot1, hrep1, _⟩ => ⟨hwf1, hfr1, hpot1, hrep1,
        (rootClearOneGenProg_framedTriple (hv.of_frontier hfr1.ge) hwf1 hrep1
          ⟨0, (canonicalSchedule witnessRegime3).numNodes_pos 1⟩).mono le_rfl
          fun _ t₂ ⟨hwf2, hfr2, hpot2, hrep2, _⟩ => ⟨hwf2, hfr2.trans hfr1, by
            rw [hpot1, StorageTable.dom_empty, Finset.card_empty] at hpot2
            exact hpot2, hrep2⟩⟩⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage

end
