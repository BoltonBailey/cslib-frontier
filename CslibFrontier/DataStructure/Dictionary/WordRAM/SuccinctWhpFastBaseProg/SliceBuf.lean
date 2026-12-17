/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBTreeProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBufferTrieProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.Frame
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.Internal

/-!
# Fast-Mode SWAR B+-Tree Slice and Epoch-Buffer `FastStateStep` Wrappers

This module lifts the certified SWAR B+-tree slice operations (`SuccinctWhpBTreeProg`) and
character-trie epoch buffer operations (`SuccinctWhpBufferTrieProg`) into `FastStateStep`
transitions on `FastMemRep`:

1. `fastStep_of_bufEpFrame`, `bufDeleteGenProg_fastStep`, `bufInsertGenProg_fastStep`.
2. `resetBTreeSliceGenProg_fastStep`, `btreeDeleteGenProg_fastStep`,
   `btreeUpdateGenProg_fastStep`, `btreeInsertGenProg_fastStep`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.fastStep_of_bufEpFrame`,
  `resetBTreeSliceGenProg_fastStep`, `btreeDeleteGenProg_fastStep`,
  `btreeUpdateGenProg_fastStep`, `btreeInsertGenProg_fastStep`, `bufDeleteGenProg_fastStep`,
  `bufInsertGenProg_fastStep`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.WordRAM Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct

private abbrev addLe {a b : ℕ} : a ≤ a + b := Nat.le_add_right a b
private abbrev le32Bkt {c U V w n_max : ℕ} : 32 ≤ offBktMeta c U V w n_max :=
  addLe.trans (addLe.trans (addLe.trans (addLe.trans (addLe.trans addLe))))
private abbrev leBktBt {c U V w n_max : ℕ} :
    offBktMeta c U V w n_max + packedWords (16 * numBucketsWhp n_max) (globalPtrBits n_max) w ≤
      offBtMeta c U V w n_max :=
  addLe.trans (addLe.trans (addLe.trans (addLe.trans addLe)))
private abbrev leBtTc0 {c U V w n_max : ℕ} :
    offBtMeta c U V w n_max ≤ offTrieChild0 c U V w n_max :=
  addLe.trans (addLe.trans addLe)
private abbrev leTc0Ti0 {c U V w n_max : ℕ} :
    offTrieChild0 c U V w n_max ≤ offTrieItems0 c U V w n_max :=
  addLe.trans (addLe.trans (addLe.trans addLe))

/-- Shared `FastStateStep` builder for updates preserving `[0, offBktMeta) \ {12..15}` and
`[offFbStart, offBtMeta)`. -/
private theorem fastStep_of_core {base c U V w n_max : ℕ} {θ : SeedWhp c U n_max}
    {fs : FastState} {slices' : ℕ → BTreeSlice} {buf' : ℕ → BufTrie} {s s' : Memory.State}
    (hw : 0 < w) (hfr : s'.frontier = s.frontier)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem)
    (hpre : ∀ a < base + offBktMeta c U V w n_max,
      (∀ h, 12 ≤ h → h < 16 → a ≠ base + h) → s'.mem a = s.mem a)
    (hmid : ∀ a, base + offFbStart c U V w n_max ≤ a → a < base + offBtMeta c U V w n_max →
      s'.mem a = s.mem a)
    (hout : ∀ a, (a < base ∨ base + largeSpaceWhp c U V w n_max ≤ a) → s'.mem a = s.mem a)
    (hbm : ∀ b < numBucketsWhp n_max, ∀ k < 10,
      readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s'.mem (16 * b + k) =
      readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s.mem (16 * b + k))
    (hsl : ∀ sIdx < 3 * numBucketsWhp n_max,
      BTreeSliceMemRep base c U V w n_max sIdx (fs.slices sIdx) s.mem →
      BTreeSliceMemRep base c U V w n_max sIdx (slices' sIdx) s'.mem)
    (hb0 : BufTrieMemRep base c U V w n_max 0 (fs.buf 0) s.mem →
      BufTrieMemRep base c U V w n_max 0 (buf' 0) s'.mem)
    (hb1 : BufTrieMemRep base c U V w n_max 1 (fs.buf 1) s.mem →
      BufTrieMemRep base c U V w n_max 1 (buf' 1) s'.mem)
    (hd : ∀ j < fs.dirtyCount,
      readPacked (base + offTrieItems0 c U V w n_max) (globalPtrBits n_max) w s'.mem
        (3 * qEpochWhp n_max + j) =
      readPacked (base + offTrieItems0 c U V w n_max) (globalPtrBits n_max) w s.mem
        (3 * qEpochWhp n_max + j)) :
    FastStateStep base c U V w n_max θ { fs with slices := slices', buf := buf' } s s' := by
  have h32_q : 32 ≤ offQuotWhp c w n_max := addLe.trans addLe
  have hv_l : offValWhp c U w n_max ≤ offLocState c U V w n_max := addLe.trans addLe
  have hbp_p : offBackPtr c U V w n_max ≤ offPoolFreeStack c U V w n_max := addLe.trans addLe
  have hseed' : SeedWhpMemRep base c U w n_max θ s'.mem :=
    hseed.congr_hash hw fun a ha1 ha2 =>
      (hpre a (ha2.trans_le (Nat.add_le_add_left (addLe.trans (hv_l.trans addLe)) base))
        fun _ _ _ => by dsimp [offHashBkt] at ha1; omega).symm
  have hhdr : ∀ h < 12, s'.mem (base + h) = s.mem (base + h) :=
    fun h hh => hpre (base + h) (Nat.add_lt_add_left
      (by have := le32Bkt (c := c) (U := U) (V := V) (w := w) (n_max := n_max); omega) base)
      fun _ _ _ => by omega
  have hrp_pre : ∀ {off N k idx}, idx < N →
      off + packedWords N k w ≤ offBktMeta c U V w n_max → 32 ≤ off →
      readPacked (base + off) k w s'.mem idx = readPacked (base + off) k w s.mem idx :=
    fun hidx hhi hlo => readPacked_congr hw (hidx := hidx) fun a ⟨ha1, ha2⟩ =>
      hpre a (ha2.trans_le (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hhi base))
        fun _ _ _ => by omega
  have hrp_mid : ∀ {off N k idx}, idx < N →
      offFbStart c U V w n_max ≤ off → off + packedWords N k w ≤ offBtMeta c U V w n_max →
      readPacked (base + off) k w s'.mem idx = readPacked (base + off) k w s.mem idx :=
    fun hidx hlo hhi => readPacked_congr hw (hidx := hidx) fun a ⟨ha1, ha2⟩ =>
      hmid a ((Nat.add_le_add_left hlo base).trans ha1)
        (ha2.trans_le (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hhi base))
  rcases hrep with ⟨⟨hdc_le, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11⟩,
    hbmeta, ⟨hqv, hloc, hbptr, hpool, hslices, hbuf0, hbuf1, hdirty⟩⟩
  refine ⟨hfr, hseed', ?_, hout⟩
  refine ⟨⟨hdc_le,
    (hhdr hdrMode (by decide)).trans hm0,
    (hhdr hdrPoolFreeTop (by decide)).trans hm1,
    (hhdr hdrCurEp (by decide)).trans hm2,
    (hhdr hdrEpochClock (by decide)).trans hm3,
    (hhdr hdrRebStage (by decide)).trans hm4,
    (hhdr hdrStageCursor (by decide)).trans hm5,
    (hhdr hdrDirtyCount (by decide)).trans hm6,
    (hhdr hdrDirtyIdx (by decide)).trans hm7,
    (hhdr hdrRebCandSalt (by decide)).trans hm8,
    (hhdr hdrRebScanCursor (by decide)).trans hm9,
    (hhdr hdrRebInsCount (by decide)).trans hm10,
    (hhdr hdrRebCollision (by decide)).trans hm11⟩, fun b hb => ?_,
    ⟨fun i hi => ⟨(hrp_pre hi (hv_l.trans addLe) h32_q).trans (hqv i hi).1,
      (hrp_pre hi (addLe.trans addLe) (h32_q.trans addLe)).trans (hqv i hi).2⟩,
    fun b hb loc hlt => (hrp_pre (mul_add_lt_mul_bound hb hlt) le_rfl
      (h32_q.trans (addLe.trans hv_l))).trans (hloc b hb loc hlt),
    fun b hb k hk => (hrp_mid (mul_add_lt_mul_bound hb hk) addLe
      (addLe.trans (addLe.trans addLe))).trans (hbptr b hb k hk),
    fun j hj => ⟨(hrp_mid hj (addLe.trans hbp_p) addLe).trans (hpool j hj).1,
      (hrp_mid hj (addLe.trans (hbp_p.trans addLe)) le_rfl).trans (hpool j hj).2⟩,
    fun sIdx hsIdx => hsl sIdx hsIdx (hslices sIdx hsIdx),
    hb0 hbuf0, hb1 hbuf1, fun j hj => (hd j hj).trans (hdirty j hj)⟩⟩
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ :=
    bktMeta_congr_of_readPacked (hbm b hb) (hbmeta b hb)
  exact ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9⟩

/-- Lift any `BufEpFrame` + `BufTrieMemRep` update on `ep ∈ {0, 1}` into `FastStateStep`. -/
theorem fastStep_of_bufEpFrame {base c U V w n_max ep : ℕ} {θ : SeedWhp c U n_max}
    {fs : FastState} {tr' : BufTrie} {s s' : Memory.State}
    (hw : 0 < w) (hep : ep = 0 ∨ ep = 1) (hfr : s'.frontier = s.frontier)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem)
    (htr' : BufTrieMemRep base c U V w n_max ep tr' s'.mem)
    (hbfr : BufEpFrame base c U V w n_max ep s.mem s'.mem) :
    FastStateStep base c U V w n_max θ
      { fs with buf := Function.update fs.buf ep tr' } s s' := by
  have hdc_le := hrep.header.dirtyCount_le
  have hpre_tc0 : ∀ a < base + offTrieChild0 c U V w n_max,
      (∀ h, 12 ≤ h → h < 16 → a ≠ base + h) → s'.mem a = s.mem a := fun a ha hne => by
    refine hbfr.mem_outside hep (Or.inl ⟨ha, ?_, ?_⟩) <;>
      rcases hep with rfl | rfl <;>
      · dsimp only [mkBufRt, hdrBuf0NodeAlloc, hdrBuf0ItemAlloc,
          hdrBuf1NodeAlloc, hdrBuf1ItemAlloc]
        exact hne _ (by decide) (by decide)
  have hbm_eq : ∀ idx < 16 * numBucketsWhp n_max,
      readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s'.mem idx =
      readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s.mem idx :=
    fun idx hidx => readPacked_congr hw (hidx := hidx) fun a ⟨ha1, ha2⟩ =>
      hpre_tc0 a (ha2.trans_le (by
          rw [Nat.add_assoc]
          exact Nat.add_le_add_left (leBktBt.trans leBtTc0) base))
        fun _ _ _ => by
          have := le32Bkt (c := c) (U := U) (V := V) (w := w) (n_max := n_max)
          omega
  refine fastStep_of_core hw hfr hseed hrep
    (fun a ha => hpre_tc0 a
      (ha.trans_le (Nat.add_le_add_left (addLe.trans (leBktBt.trans leBtTc0)) base)))
    (fun a ha1 ha2 => hpre_tc0 a (ha2.trans_le (Nat.add_le_add_left leBtTc0 base))
      fun _ _ _ => by
        have : 32 ≤ offFbStart c U V w n_max := le32Bkt.trans addLe
        omega)
    (fun a ha => ha.elim (fun hlt => hpre_tc0 a (hlt.trans_le addLe) fun _ _ _ => by omega)
      (hbfr.mem_outside hep ∘ Or.inr))
    (fun b hb k hk => hbm_eq _ (by omega))
    (fun sIdx hsIdx hsl => bTreeSliceMemRep_congr hw hsIdx
      ⟨hbm_eq _ (by omega), hbm_eq _ (by omega)⟩
      (fun a ha1 ha2 => hpre_tc0 a ha2 fun _ _ _ => by
        have : 32 ≤ offBtMeta c U V w n_max := le32Bkt.trans (addLe.trans leBktBt)
        omega) hsl)
    (fun h0 => by rcases hep with rfl | rfl
                  · simpa only [Function.update_self] using htr'
                  · simpa only [Function.update_of_ne Nat.zero_ne_one] using
                      hbfr.other_bufTrieMemRep hw (Or.inr rfl) h0)
    (fun h1 => by rcases hep with rfl | rfl
                  · simpa only [Function.update_of_ne Nat.one_ne_zero] using
                      hbfr.other_bufTrieMemRep hw (Or.inl rfl) h1
                  · simpa only [Function.update_self] using htr')
    (fun j hj => hbfr.2 (3 * qEpochWhp n_max + j) (by omega) (by omega))

/-- Lift any single-slice `BTreeSliceMemRep` update into `FastStateStep`. -/
private theorem fastStep_of_sliceUpdate {base c U V w n_max sIdx : ℕ} {θ : SeedWhp c U n_max}
    {fs : FastState} {sl' : BTreeSlice} {s s' : Memory.State}
    (hw : 0 < w) (hsIdx : sIdx < 3 * numBucketsWhp n_max) (hfr : s'.frontier = s.frontier)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem)
    (hsl' : BTreeSliceMemRep base c U V w n_max sIdx sl' s'.mem)
    (hoth : ∀ sIdx' < 3 * numBucketsWhp n_max, sIdx' ≠ sIdx → ∀ sl₂,
      BTreeSliceMemRep base c U V w n_max sIdx' sl₂ s.mem →
      BTreeSliceMemRep base c U V w n_max sIdx' sl₂ s'.mem)
    (hbm : ∀ idx < 16 * numBucketsWhp n_max,
      idx ≠ 16 * (sIdx / 3) + 10 + 2 * (sIdx % 3) → idx ≠ 16 * (sIdx / 3) + 11 + 2 * (sIdx % 3) →
      readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s'.mem idx =
        readPacked (base + offBktMeta c U V w n_max) (globalPtrBits n_max) w s.mem idx)
    (hout_seg : ∀ a, (a < base + offBktMeta c U V w n_max ∨
        (base + offFbStart c U V w n_max ≤ a ∧ a < base + offBtMeta c U V w n_max) ∨
        base + offTrieChild0 c U V w n_max ≤ a) → s'.mem a = s.mem a) :
    FastStateStep base c U V w n_max θ
      { fs with slices := Function.update fs.slices sIdx sl' } s s' := by
  have hti1_sp : offTrieItems1 c U V w n_max ≤ largeSpaceWhp c U V w n_max := by
    rw [← largeOffsets_eq c U V w n_max]; exact addLe
  have hdc_le := hrep.header.dirtyCount_le
  have hbuf_c : ∀ ep, ep = 0 ∨ ep = 1 → ∀ tr,
      BufTrieMemRep base c U V w n_max ep tr s.mem →
      BufTrieMemRep base c U V w n_max ep tr s'.mem :=
    fun ep hep tr htr => bufTrieMemRep_congr_nonBuf hw hep
      (fun h _ h16 => hout_seg (base + h) (Or.inl (Nat.add_lt_add_left
        (by have := le32Bkt (c := c) (U := U) (V := V) (w := w) (n_max := n_max); omega) base)))
      (fun a ha1 _ => hout_seg a (Or.inr (Or.inr ha1)))
      (fun _ hid => readPacked_congr hw (hidx := show _ < 6 * qEpochWhp n_max + 6 by omega)
        fun a ⟨ha1, _⟩ => hout_seg a
          (Or.inr (Or.inr ((Nat.add_le_add_left leTc0Ti0 base).trans ha1))))
      (fun a ha1 _ => hout_seg a (Or.inr (Or.inr
        ((Nat.add_le_add_left (leTc0Ti0.trans addLe) base).trans ha1)))) htr
  refine fastStep_of_core hw hfr hseed hrep (fun a ha _ => hout_seg a (Or.inl ha))
    (fun a ha1 ha2 => hout_seg a (Or.inr (Or.inl ⟨ha1, ha2⟩)))
    (fun a ha => hout_seg a (ha.elim (fun hlt => Or.inl (hlt.trans_le addLe))
      fun hge => Or.inr (Or.inr
        ((Nat.add_le_add_left (leTc0Ti0.trans (addLe.trans hti1_sp)) base).trans hge))))
    (fun b hb k hk => hbm (16 * b + k) (by omega) (by omega) (by omega))
    (fun sIdx' hsIdx' hsl => by
      by_cases heq : sIdx' = sIdx
      · subst heq; simpa only [Function.update_self] using hsl'
      · simpa only [Function.update_of_ne heq] using hoth sIdx' hsIdx' heq _ hsl)
    (hbuf_c 0 (Or.inl rfl) _) (hbuf_c 1 (Or.inr rfl) _)
    (fun j hj => readPacked_congr hw
      (hidx := show 3 * qEpochWhp n_max + j < 6 * qEpochWhp n_max + 6 by omega)
      fun a ⟨ha1, _⟩ => hout_seg a
        (Or.inr (Or.inr ((Nat.add_le_add_left leTc0Ti0 base).trans ha1))))

/-! ### B+-Tree Slice `FastStateStep` Wrappers -/

private theorem fastStep_of_btreeInPlace {base c U V w n_max sIdx : ℕ} {θ : SeedWhp c U n_max}
    {fs : FastState} {sl' : BTreeSlice} {s s' : Memory.State}
    (hw : 0 < w) (hsIdx : sIdx < 3 * numBucketsWhp n_max) (hfr : s'.frontier = s.frontier)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem)
    (hsl' : BTreeSliceMemRep base c U V w n_max sIdx sl' s'.mem)
    (hoth : ∀ sIdx' < 3 * numBucketsWhp n_max, sIdx' ≠ sIdx → ∀ sl₂,
      BTreeSliceMemRep base c U V w n_max sIdx' sl₂ s.mem →
      BTreeSliceMemRep base c U V w n_max sIdx' sl₂ s'.mem)
    (hout : ∀ a, (a < base + offBtMeta c U V w n_max ∨
        base + offTrieChild0 c U V w n_max ≤ a) → s'.mem a = s.mem a) :
    FastStateStep base c U V w n_max θ
      { fs with slices := Function.update fs.slices sIdx sl' } s s' :=
  fastStep_of_sliceUpdate hw hsIdx hfr hseed hrep hsl' hoth
    (fun _ hidx _ _ => readPacked_congr hw (hidx := hidx) fun a ⟨_, ha2⟩ =>
      hout a (Or.inl (ha2.trans_le (by
        rw [Nat.add_assoc]
        exact Nat.add_le_add_left leBktBt base))))
    fun a ha => hout a (ha.elim
      (fun h => Or.inl (h.trans_le (Nat.add_le_add_left (addLe.trans leBktBt) base)))
      fun h => h.elim (fun h => Or.inl h.2) Or.inr)

theorem resetBTreeSliceGenProg_fastStep {c U V w n_max base sIdx : ℕ} {θ : SeedWhp c U n_max}
    {fs : FastState} {s : Memory.State} (henv : WhpLargeEnv c U V w n_max w base)
    (hsIdx : sIdx < 3 * numBucketsWhp n_max)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem) :
    let prog := resetBTreeSliceGenProg ((mkWhpCoreParams c U V w n_max, base), sIdx)
    let s' := (Memory.spec 0).clientState s prog
    memoryCost prog s = 8 ∧ ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    FastStateStep base c U V w n_max θ
      { fs with slices := Function.update fs.slices sIdx (resetBTreeSlice (fs.slices sIdx)) }
      s s' := by
  obtain ⟨hfr, hmc, hvp, hsl0, hoth, hbm, hout⟩ :=
    resetBTreeSliceGenProg_spec henv.2.2.2.1 henv.2.1 henv.2.2.2.2.1 henv.2.2.2.2.2.1 hsIdx (s := s)
  exact ⟨hmc, hvp, fastStep_of_sliceUpdate henv.2.1 hsIdx hfr hseed hrep
    ⟨hsl0.1, hsl0.2.1, hsl0.2.2.1, fun _ hu => absurd hu (Nat.not_lt_zero _)⟩ hoth hbm
    fun a ha => hout a (ha.elim Or.inl fun h => Or.inr (h.elim (fun h => h.1)
      fun h => (Nat.add_le_add_left (addLe.trans (addLe.trans (addLe.trans (addLe.trans
        (addLe.trans leBtTc0))))) base).trans h))⟩

theorem btreeDeleteGenProg_fastStep {c U V w n_max base sIdx insCount q : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {mapFn : ℕ → Option ℕ} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hsIdx : sIdx < 3 * numBucketsWhp n_max)
    (hins : insCount ≤ 8 * (slabScale n_max) ^ 12)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem)
    (hv : ValidWhpSlice n_max insCount (fs.slices sIdx) mapFn)
    (hq : q < 2 ^ fpBitsWhp n_max) :
    let prog := btreeDeleteGenProg (((mkWhpCoreParams c U V w n_max, base), sIdx), q)
    let s' := (Memory.spec 0).clientState s prog
    let sl' := btreeDelete (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
      (fs.slices sIdx) q
    memoryCost prog s ≤ 274 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    FastStateStep base c U V w n_max θ
      { fs with slices := Function.update fs.slices sIdx sl' } s s' := by
  have hsl_rep := hrep.arrays.slices sIdx hsIdx
  obtain ⟨hfr, hmc, hvp, hsl', hoth, hout⟩ :=
    btreeDeleteGenProg_spec henv hsIdx hins hsl_rep hv hq (s := s)
  exact ⟨hmc, hvp, fastStep_of_btreeInPlace henv.2.1 hsIdx hfr hseed hrep hsl' hoth hout⟩

theorem btreeUpdateGenProg_fastStep {c U V w n_max base sIdx insCount q newVal : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {mapFn : ℕ → Option ℕ} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hsIdx : sIdx < 3 * numBucketsWhp n_max)
    (hins : insCount ≤ 8 * (slabScale n_max) ^ 12)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem)
    (hv : ValidWhpSlice n_max insCount (fs.slices sIdx) mapFn)
    (hq : q < 2 ^ fpBitsWhp n_max) (hval : newVal < 2 ^ valLaneBitsWhp n_max) :
    let prog := btreeUpdateGenProg ((((mkWhpCoreParams c U V w n_max, base), sIdx), q), newVal)
    let s' := (Memory.spec 0).clientState s prog
    let sl' := btreeUpdate (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
      (fs.slices sIdx) q newVal
    memoryCost prog s ≤ 274 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    FastStateStep base c U V w n_max θ
      { fs with slices := Function.update fs.slices sIdx sl' } s s' := by
  have hsl_rep := hrep.arrays.slices sIdx hsIdx
  obtain ⟨hfr, hmc, hvp, hsl', hoth, hout⟩ :=
    btreeUpdateGenProg_spec henv hsIdx hins hsl_rep hv hq hval (s := s)
  exact ⟨hmc, hvp, fastStep_of_btreeInPlace henv.2.1 hsIdx hfr hseed hrep hsl' hoth hout⟩

theorem btreeInsertGenProg_fastStep {c U V w n_max base sIdx insCount q val : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {mapFn : ℕ → Option ℕ} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hsIdx : sIdx < 3 * numBucketsWhp n_max)
    (hins : insCount ≤ 8 * (slabScale n_max) ^ 12)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem)
    (hv : ValidWhpSlice n_max insCount (fs.slices sIdx) mapFn)
    (hq : q < 2 ^ fpBitsWhp n_max) (hval : val < 2 ^ valLaneBitsWhp n_max) :
    let prog := btreeInsertGenProg ((((mkWhpCoreParams c U V w n_max, base), sIdx), q), val)
    let s' := (Memory.spec 0).clientState s prog
    let sl' := btreeInsert (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
      (fs.slices sIdx) q val
    memoryCost prog s ≤ 2426 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    FastStateStep base c U V w n_max θ
      { fs with slices := Function.update fs.slices sIdx sl' } s s' := by
  have hsl_rep := hrep.arrays.slices sIdx hsIdx
  obtain ⟨hfr, hmc, hvp, hsl', _, hoth, hbm, hout⟩ :=
    btreeInsertGenProg_spec henv hsIdx hins hsl_rep hv hq hval (s := s)
  exact ⟨hmc, hvp, fastStep_of_sliceUpdate henv.2.1 hsIdx hfr hseed hrep hsl' hoth hbm hout⟩

/-! ### `BufTrie` `FastStateStep` Wrappers -/

theorem bufDeleteGenProg_fastStep {c U V w n_max base ep rKey : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {mapFn : ℕ → Option (ℕ × ℕ)} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base) (hep : ep = 0 ∨ ep = 1)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem)
    (hv : ValidBufTrie (cTabWhp c) (bCharWhp n_max) (fs.buf ep) mapFn) :
    let prog := bufDeleteGenProg (((mkWhpCoreParams c U V w n_max, base), ep), rKey)
    let s' := (Memory.spec 0).clientState s prog
    let tr' := bufDelete (cTabWhp c) (bCharWhp n_max) (fs.buf ep) rKey
    memoryCost prog s ≤ 2 * cTabWhp c + 8 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    FastStateStep base c U V w n_max θ { fs with buf := Function.update fs.buf ep tr' } s s' := by
  obtain ⟨hfr, hmc, hvp, htr', hbfr⟩ :=
    bufDeleteGenProg_spec henv hep (hrep.buf_rep hep) hv (rKey := rKey) (s := s)
  exact ⟨hmc, hvp, fastStep_of_bufEpFrame henv.2.1 hep hfr hseed hrep htr' hbfr⟩

theorem bufInsertGenProg_fastStep {c U V w n_max base ep rKey b loc : ℕ}
    {θ : SeedWhp c U n_max} {fs : FastState} {mapFn : ℕ → Option (ℕ × ℕ)} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base) (hep : ep = 0 ∨ ep = 1)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : FastMemRep base c U V w n_max fs s.mem)
    (hv : ValidBufTrie (cTabWhp c) (bCharWhp n_max) (fs.buf ep) mapFn)
    (hna_cap : (fs.buf ep).nodeAlloc + cTabWhp c ≤ maxTrieNodesWhp c n_max)
    (hia_cap : (fs.buf ep).itemAlloc < qEpochWhp n_max)
    (hb : b < numBucketsWhp n_max) (hloc : loc < totalLocalCoordsWhp n_max) :
    let prog := bufInsertGenProg ((((mkWhpCoreParams c U V w n_max, base), ep), rKey), (b, loc))
    let s' := (Memory.spec 0).clientState s prog
    let tr' := bufInsert (cTabWhp c) (bCharWhp n_max) (fs.buf ep) rKey b loc
    memoryCost prog s ≤ 20 * cTabWhp c + 24 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    FastStateStep base c U V w n_max θ { fs with buf := Function.update fs.buf ep tr' } s s' := by
  obtain ⟨hfr, hmc, hvp, htr', hbfr⟩ :=
    bufInsertGenProg_spec henv hep (hrep.buf_rep hep) hv hna_cap hia_cap hb hloc
      (rKey := rKey) (s := s)
  exact ⟨hmc, hvp, fastStep_of_bufEpFrame henv.2.1 hep hfr hseed hrep htr' hbfr⟩

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
