/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochTierProg
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop

/-!
# Large-Epoch Shadow-Slice Commit (`LargeEpochShadowCommitProg`)

Word-RAM realization layer ([BenderFarachColtonKuszmaulKuszmaul2024], Sections 4–6) built on
`LargeEpochTierProg`: `fastCommitShadowProg` commits a compacted shadow B+-tree slice on bucket
`b` (`curRole b := shRole`, `curIns b := shIns`, `shadowIns b := 0`, `shadowCode b := 0`) with a
`Memory.FramedTriple` spec (`cost ≤ 42`, `S = fl.mp.bktMetaReg`), a parameter-free
`RealizesBounded .exact` certificate (`¬ReadsWidth`), cross-region preservation bridges
(`shadow_tiers_preserve`, `shadow_owned_mem_bounds`, `writeBktLane_step`,
`shadowScalarsPres_of_bktUpd`), and the `FastEpochInvGen.of_commitShadow` preservation theorem on
**100%** of hash seeds.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.shadowRoleProg`: pure shadow-slice
  role rotation program corresponding to `shadowRoleOf` (`cost = 0`, `S = ∅`, `¬ReadsWidth`).
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastCommitShadowArgs`,
  `fastCommitShadowProg`: word-encoded argument record and `O(1)` bucket shadow-slice commit
  program (`cost ≤ 42`, `S = fl.mp.bktMetaReg`, `¬ReadsWidth`).
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.BktSlotsPres`, `BtAllPres`,
  `BtOtherPres`, `ShadowScalarsPres`, `TrySaltMemBound`, `setBktLaneMeta`: shared packed-metadata,
  B+-tree slice, scalar-frame, and address-bound predicates and single-lane metadata update helper.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.shadowRoleProg_ft`,
  `realizesBounded_shadowRole`: pure `Memory.FramedTriple` (`cost = 0`, `S = ∅`) and
  `RealizesBounded .exact` certificate for `shadowRoleProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastCommitShadowProg_framedTriple`,
  `realizesBounded_fastCommitShadow`: `Memory.FramedTriple` (`S = fl.mp.bktMetaReg`) and
  `RealizesBounded .exact` certificate for `fastCommitShadowProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastEpochInvGen.of_commitShadow`:
  `FastEpochInvGen` preservation bridge for committing a completed shadow B+-tree slice.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fpHash_congr_salt`,
  `shadow_tiers_preserve`, `shadow_owned_mem_bounds`, `shadow_owned_mem_tryBound`,
  `extractFastMeta_congr_bt`, `bktMeta_mod_preserves_btree`, `shadow_bp_congr`,
  `shadow_trie_congr`, `shadow_frame_preserves`, `shadow_cur_old_preserves`,
  `shadow_bt_sound_entry`, `shadow_bt_complete_preserves`, `readBktLane_ft`, `writeBktLane_step`,
  `fastWriteBktLane_client_ok`, `writeShadowLanes_step`: salt-congruence, cross-region frame,
  metadata-congruence, and bucket-lane step bridges shared with deamortized shadow compaction,
  draining, removal, and candidate salt-search transitions.

## Implementation notes

* `TrySaltMemBound` captures the non-`bktSalt`/non-try-progress header and per-bucket metadata words
  that candidate salt-search writes may modify, allowing `shadow_frame_preserves`,
  `shadow_cur_old_preserves`, `shadow_bt_complete_preserves`, and `extractFastMeta_congr_bt` to be
  reused directly by `LargeEpochTrySaltBaseProg` without duplicating region disjointness proofs.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 4–6][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp
open Cslib.DataStructure.HashFamily Cslib.DataStructure.HashFamily.WordRAM

/-! ## Section 1: Argument Record and Cross-Region Frame Bridges -/

/-- Four-word arguments `(pBase, b, shRole, shIns)` for `fastCommitShadowProg`. -/
structure FastCommitShadowArgs where
  /-- Base word address of the 64-word static epoch parameter block. -/
  pBase : ℕ
  /-- Target bucket index `b < numBucketsWhp N`. -/
  b : ℕ
  /-- New active B+-tree slice role (`< 3` when valid; `fastCommitShadowProg` checks `≤ N`). -/
  shRole : ℕ
  /-- Committed insertion count for the new active B+-tree slice (`≤ N`). -/
  shIns : ℕ
  deriving DecidableEq

/-- Faithful 4-word register encoding of `FastCommitShadowArgs`. -/
word_enc_structure encFastCommitShadowArgs : FastCommitShadowArgs where
  pBase : wordWords, b : wordWords, shRole : wordWords, shIns : wordWords

instance : WordEncoding FastCommitShadowArgs := ⟨4, encFastCommitShadowArgs⟩

/-- `fpHash` depends on its bounded salt `Fin (sMaxWhp c N)` only through its `ℕ` value. -/
theorem fpHash_congr_salt {c U N s₁ s₂ : ℕ} {θ_fp : FpSeed c U N}
    {h₁ : s₁ < sMaxWhp c N} {h₂ : s₂ < sMaxWhp c N} (hs : s₁ = s₂) (u : Fin U) :
    fpHash c U N θ_fp ⟨s₁, h₁⟩ u = fpHash c U N θ_fp ⟨s₂, h₂⟩ u := by
  subst hs
  rfl

/-- Pure `FastEpochMeta` update corresponding to writing packed bucket lane `lane ∈ {5, 12..15}`
(`bktSalt`, `curRole`, `curIns`, `shadowIns`, and the `else` branch for `lane = 15`,
`shadowCode`). -/
@[expose] def setBktLaneMeta (fm : FastEpochMeta) (b lane val : ℕ) : FastEpochMeta :=
  if lane = 5 then { fm with bktSalt := Function.update fm.bktSalt b val }
  else if lane = 12 then { fm with curRole := Function.update fm.curRole b val }
  else if lane = 13 then { fm with curIns := Function.update fm.curIns b val }
  else if lane = 14 then { fm with shadowIns := Function.update fm.shadowIns b val }
  else { fm with shadowCode := Function.update fm.shadowCode b val }

private theorem extractFastMeta_writeBktMeta {fl : FastEpochLayout} {b lane val : ℕ}
    {mem : ℕ → ℕ} (hw : 0 < fl.w) (hb : b < numBucketsWhp fl.N)
    (h32 : 32 ≤ offBktMeta fl.c fl.w fl.N)
    (hlane : lane = 5 ∨ (12 ≤ lane ∧ lane < 16)) (hval : val < 2 ^ globalPtrBits fl.N) :
    let m' := writePacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w
      mem (16 * b + lane) val
    (∀ slot < 16 * numBucketsWhp fl.N, slot ≠ 16 * b + lane →
      readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w m' slot =
        readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w mem slot) ∧
    extractFastMeta fl m' = setBktLaneMeta (extractFastMeta fl mem) b lane val := by
  dsimp only
  have hsc (k : ℕ) (hk : k < 32) :
      writePacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w
        mem (16 * b + lane) val (fl.metaBase + k) = mem (fl.metaBase + k) :=
    writePacked_outside hw mem (by omega : 16 * b + lane < 16 * numBucketsWhp fl.N) val (by omega)
  have hupd (l0 : ℕ) (hl0 : l0 = 5 ∨ (12 ≤ l0 ∧ l0 < 16)) :
      (fun x => if x < numBucketsWhp fl.N then
        readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w
          (writePacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w
            mem (16 * b + lane) val) (16 * x + l0) else 0) =
      if l0 = lane then Function.update (fun x => if x < numBucketsWhp fl.N then
        readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w mem
          (16 * x + l0) else 0) b val
      else fun x => if x < numBucketsWhp fl.N then
        readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w mem
          (16 * x + l0) else 0 := by
    ext x
    have hne {x0 l0' : ℕ} (h : 16 * x0 + l0' ≠ 16 * b + lane) := readPacked_writePacked_of_ne
      (base := fl.metaBase + offBktMeta fl.c fl.w fl.N) (k := globalPtrBits fl.N) hw mem h val
    by_cases hl : l0 = lane
    · simp only [hl, ↓reduceIte]
      by_cases hx : x < numBucketsWhp fl.N
      · simp only [hx, ↓reduceIte]
        by_cases hx' : x = b
        · subst hx'
          rw [Function.update_self]
          exact readPacked_writePacked_self _ _ _ mem _ hval
        · rw [Function.update_of_ne hx']
          simp only [hx, ↓reduceIte]
          exact hne (x0 := x) (l0' := lane) (by omega)
      · rw [Function.update_of_ne (show x ≠ b from fun he => hx (he ▸ hb))]
        simp only [hx, ↓reduceIte]
    · simp only [hl, ↓reduceIte]
      by_cases hx : x < numBucketsWhp fl.N
      · simp only [hx, ↓reduceIte]
        exact hne (x0 := x) (l0' := l0) (by omega)
      · simp only [hx, ↓reduceIte]
  refine ⟨fun _ _ hne => readPacked_writePacked_of_ne hw mem hne val, ?_⟩
  rcases (by omega : lane = 5 ∨ lane = 12 ∨ lane = 13 ∨ lane = 14 ∨ lane = 15) with
    rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold extractFastMeta setBktLaneMeta
    simp only [hsc 2 (by decide), hsc 3 (by decide), hsc 4 (by decide), hsc 5 (by decide),
      hsc 6 (by decide), hsc 7 (by decide), hsc 8 (by decide), hsc 9 (by decide),
      hupd 5 (Or.inl rfl), hupd 12 (Or.inr ⟨by decide, by decide⟩),
      hupd 13 (Or.inr ⟨by decide, by decide⟩), hupd 14 (Or.inr ⟨by decide, by decide⟩),
      hupd 15 (Or.inr ⟨by decide, by decide⟩), ↓reduceIte, Nat.reduceEqDiff]

/-- Preservation of all B+-tree slice representations `(b', role')` across `m₀ → m₁`. -/
abbrev BtAllPres (fl : FastEpochLayout) (m₀ m₁ : ℕ → ℕ) : Prop :=
  ∀ b' < numBucketsWhp fl.N, ∀ role' < 3, ∀ sl,
    (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl m₀ →
    (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl m₁

/-- `Memory.FramedTriple` step for writing packed bucket lane `lane ∈ {5, 12..15}` via
`fastWriteBktLaneProg`, returning the exact `extractFastMeta` update, preserved slots, and
all-slice B+-tree `MemRep` preservation. -/
theorem writeBktLane_step {fl : FastEpochLayout} {w b lane val : ℕ}
    {s : Memory.State} (hr : FastLayoutReady w fl s) (hwf : Memory.WellFormed w s)
    (hb : b < numBucketsWhp fl.N) (hlane : lane = 5 ∨ (12 ≤ lane ∧ lane < 16))
    (hval : val ≤ fl.N) :
    Memory.FramedTriple w s (fastWriteBktLaneProg ⟨fl.pBase, b, lane, val⟩) 10
      fl.mp.bktMetaReg fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s.frontier ∧ FastLayoutReady w fl t ∧
        (∀ slot < 16 * numBucketsWhp fl.N, slot ≠ 16 * b + lane →
          readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w t.mem
            slot =
            readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w s.mem
              slot) ∧
        (∀ b' < numBucketsWhp fl.N, ∀ role' < 3, ∀ sl₂,
          (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ s.mem →
          (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ t.mem) ∧
        extractFastMeta fl t.mem = setBktLaneMeta (extractFastMeta fl s.mem) b lane val := by
  have hw : 0 < fl.w := hr.1.w_eq ▸ hr.1.io_valid.hw
  have h32 : 32 ≤ offBktMeta fl.c fl.w fl.N := by wram_omega
  have hlt : val < 2 ^ globalPtrBits fl.N := hval.trans_lt (lt_two_pow_globalPtrBits fl.N)
  exact (fastWriteBktLaneProg_framedTriple hr hwf rfl hb hlane hval).mono le_rfl
    fun _ t ⟨_, ht, hwt, hrt⟩ =>
      let he := extractFastMeta_writeBktMeta (mem := s.mem) hw hb h32 hlane hlt
      ⟨hwt, ht ▸ rfl, hrt, ht ▸ he.1,
        fun b' hb' r' hr' sl₂ hp => ht ▸ writeBktLane_preserves_btree hr hb hb' hr' hlane hp,
        ht ▸ he.2⟩

/-- Read bucket lane `(b, lane)` when its packed value equals `v` (`S = ∅`, `cost ≤ 7`). -/
theorem readBktLane_ft {fl : FastEpochLayout} {w pBase b lane v : ℕ}
    {s : Memory.State} (hr : FastLayoutReady w fl s) (hp : pBase = fl.pBase)
    (hb : b < numBucketsWhp fl.N) (hl : lane < 16)
    (hv : readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w
      s.mem (16 * b + lane) = v) :
    Memory.FramedTriple w s (fastReadBktLaneProg (pBase, (b, lane))) 7 ∅
      fun r t => r = v ∧ t = s := by
  rw [hp]
  exact (fastReadBktLaneProg_framedTriple hr hb hl).mono le_rfl
    fun _ _ ⟨hr', ht'⟩ => ⟨hr'.trans hv, ht'⟩

/-- Single packed bucket-lane write via `fastWriteBktLaneProg` preserves `Memory.WellFormed` and
`FastLayoutReady`. -/
theorem fastWriteBktLane_client_ok {fl : FastEpochLayout} {w b lane val : ℕ} {s : Memory.State}
    (hr : FastLayoutReady w fl s) (hwf : Memory.WellFormed w s)
    (hb : b < numBucketsWhp fl.N) (hlane : lane = 5 ∨ (12 ≤ lane ∧ lane < 16))
    (hval : val ≤ fl.N) :
    Memory.WellFormed w
      ((Memory.spec 0).clientState s (fastWriteBktLaneProg ⟨fl.pBase, b, lane, val⟩)) ∧
    FastLayoutReady w fl
      ((Memory.spec 0).clientState s (fastWriteBktLaneProg ⟨fl.pBase, b, lane, val⟩)) := by
  obtain ⟨_, _, -, hs, -, -, -, -, hwf', hr'⟩ :=
    (fastWriteBktLaneProg_framedTriple (args := ⟨fl.pBase, b, lane, val⟩)
      hr hwf rfl hb hlane hval).exists_eq
  exact hs ▸ ⟨hwf', hr'⟩

/-- `Memory.FramedTriple` step writing packed shadow-compaction lanes `14` (`shadowIns := si`) and
`15` (`shadowCode := sc`) on bucket `b` (`cost ≤ 20`, `S = fl.mp.bktMetaReg`). -/
theorem writeShadowLanes_step {fl : FastEpochLayout} {w b si sc : ℕ} {s : Memory.State}
    (hr : FastLayoutReady w fl s) (hwf : Memory.WellFormed w s)
    (hb : b < numBucketsWhp fl.N) (hsi : si ≤ fl.N) (hsc : sc ≤ fl.N) :
    Memory.FramedTriple w s
      (do
        fastWriteBktLaneProg ⟨fl.pBase, b, 14, si⟩
        fastWriteBktLaneProg ⟨fl.pBase, b, 15, sc⟩) 20 fl.mp.bktMetaReg fun _ t =>
      Memory.WellFormed w t ∧ t.frontier = s.frontier ∧ FastLayoutReady w fl t ∧
      (∀ slot < 16 * numBucketsWhp fl.N, slot ≠ 16 * b + 14 → slot ≠ 16 * b + 15 →
        readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w t.mem
          slot =
        readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w s.mem
          slot) ∧
      BtAllPres fl s.mem t.mem ∧
      extractFastMeta fl t.mem =
        { extractFastMeta fl s.mem with
          shadowIns := Function.update (extractFastMeta fl s.mem).shadowIns b si
          shadowCode := Function.update (extractFastMeta fl s.mem).shadowCode b sc } :=
  (writeBktLane_step (lane := 14) hr hwf hb (by decide) hsi).call (c₂ := 10) subset_rfl
    fun _ _ ⟨hwf₁, hfr₁, hr₁, hsl₁, hbt₁, hfm₁⟩ _ =>
      (writeBktLane_step (lane := 15) hr₁ hwf₁ hb (by decide) hsc).mono le_rfl
        fun _ _ ⟨hwf₂, hfr₂, hr₂, hsl₂, hbt₂, hfm₂⟩ => by
          simp only [setBktLaneMeta, ↓reduceIte, Nat.reduceEqDiff] at hfm₁ hfm₂
          exact ⟨hwf₂, hfr₂.trans hfr₁, hr₂,
            fun slot hs h14 h15 => (hsl₂ slot hs h15).trans (hsl₁ slot hs h14),
            fun b' hb' r' hr' sl hp => hbt₂ b' hb' r' hr' sl (hbt₁ b' hb' r' hr' sl hp),
            by rw [hfm₂, hfm₁]⟩

/-- Address-range localization for writes inside `(fl.btL.toSliceRef b shRole).ownedSet ∪
fl.mp.bktMetaReg`. -/
theorem shadow_owned_mem_bounds {fl : FastEpochLayout} {w fr b shRole a : ℕ}
    (hv : fl.Valid w fr)
    (ha : a ∈ (fl.btL.toSliceRef b shRole).ownedSet fl.btL.toPoolBounds ∪ fl.mp.bktMetaReg) :
    (fl.metaBase + offBktMeta fl.c fl.w fl.N ≤ a ∧
      a < fl.metaBase + offSlabDir fl.c fl.w fl.N) ∨
    (fl.metaBase + offBTreeMeta fl.c fl.w fl.N ≤ a ∧
      a < fl.metaBase + offTrieChild fl.c fl.w fl.N 0) := by
  have hbt := hv.bt_valid
  have hdisj1 : offBTreeMeta fl.c fl.w fl.N +
      packedWords (totalBTreeNodesWhp fl.N) (nodeMetaBitsWhp fl.N) fl.w ≤
      offBTreeKeys fl.c fl.w fl.N := hbt.hdisj1
  have hdisj2 : offBTreeKeys fl.c fl.w fl.N +
      packedWords (totalBTreeNodesWhp fl.N) (keysWordBitsWhp fl.N) fl.w ≤
      offBTreeVals fl.c fl.w fl.N := hbt.hdisj2
  have hob : offBktMeta fl.c fl.w fl.N + packedWords (16 * numBucketsWhp fl.N)
      (globalPtrBits fl.N) fl.w = offSlabDir fl.c fl.w fl.N := rfl
  have htc : offBTreeVals fl.c fl.w fl.N +
      packedWords (totalBTreeNodesWhp fl.N) (valsWordBitsWhp fl.N) fl.w ≤
      offTrieChild fl.c fl.w fl.N 0 := by
    wram_omega
  dsimp only [BTreeSliceRef.ownedSet, BTreeSliceRef.hdrOwnedSet, BTreeSliceRef.nodeOwnedSet,
    BTreeSliceRef.seg, BTreeEpochLayout.toSliceRef, BTreeEpochLayout.toPoolBounds,
    BTreeEpochLayout.totalNodes, totalBTreeNodesWhp, FastEpochLayout.btL, epochBTreeLayout,
    BlockPoolLayout.bktMetaReg, BlockPoolLayout.reg, BlockPoolLayout.endOf, FastEpochLayout.mp,
    epochBpMetaLayout] at ha
  dsimp only [totalBTreeNodesWhp] at hdisj1 hdisj2 htc
  rcases ha with (h | ((h | h) | h)) | h <;> rw [Set.mem_Ico] at h
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inl ⟨by omega, by omega⟩

/-- Address-range bound allowing writes to scalar try-salt metadata `[metaBase + 2,
metaBase + 10)`, bucket-metadata `[offBktMeta, offSlabDir)`, or B+-tree storage
`[offBTreeMeta, offTrieChild 0)`. -/
@[expose] def TrySaltMemBound (fl : FastEpochLayout) (a : ℕ) : Prop :=
  (fl.metaBase + 2 ≤ a ∧ a < fl.metaBase + 10) ∨
  (fl.metaBase + offBktMeta fl.c fl.w fl.N ≤ a ∧ a < fl.metaBase + offSlabDir fl.c fl.w fl.N) ∨
  (fl.metaBase + offBTreeMeta fl.c fl.w fl.N ≤ a ∧
    a < fl.metaBase + offTrieChild fl.c fl.w fl.N 0)

/-- Every address in `(fl.btL.toSliceRef b shRole).ownedSet ∪ fl.mp.bktMetaReg` satisfies
`TrySaltMemBound fl`. -/
theorem shadow_owned_mem_tryBound {fl : FastEpochLayout} {w fr b shRole a : ℕ}
    (hv : fl.Valid w fr)
    (ha : a ∈ (fl.btL.toSliceRef b shRole).ownedSet fl.btL.toPoolBounds ∪ fl.mp.bktMetaReg) :
    TrySaltMemBound fl a :=
  Or.inr (shadow_owned_mem_bounds hv ha)

/-- Congruence of `extractFastMeta` across a B+-tree slice write preserving all packed bucket
metadata slots outside `(b, 6 + 2 * role)` and `(b, 7 + 2 * role)`. -/
theorem extractFastMeta_congr_bt {fl : FastEpochLayout} {w b role : ℕ}
    {s t : Memory.State} (hv : fl.Valid w s.frontier) (hrole : role < 3)
    (hmod : Memory.Modifies ((fl.btL.toSliceRef b role).ownedSet fl.btL.toPoolBounds) s t)
    (hslots : ∀ slot < 16 * numBucketsWhp fl.N,
      slot ≠ 16 * b + 6 + 2 * role → slot ≠ 16 * b + 7 + 2 * role →
      readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w t.mem slot =
        readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w s.mem slot) :
    extractFastMeta fl t.mem = extractFastMeta fl s.mem := by
  have hsc (k : ℕ) (hk : k < 32) : t.mem (fl.metaBase + k) = s.mem (fl.metaBase + k) :=
    hmod.2 _ (lt_of_lt_of_le (by omega) (meta_add_le_frontier hv (by omega : 32 ≤ 36)).1)
      fun ha => by rcases shadow_owned_mem_bounds hv (Or.inl ha) with h1 | h2 <;> wram_omega
  have hl (l0 : ℕ) (hl0 : l0 = 5 ∨ (12 ≤ l0 ∧ l0 < 16)) :
      (fun x => if x < numBucketsWhp fl.N then readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N)
        (globalPtrBits fl.N) fl.w t.mem (16 * x + l0) else 0) =
      fun x => if x < numBucketsWhp fl.N then readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N)
        (globalPtrBits fl.N) fl.w s.mem (16 * x + l0) else 0 := by
    ext x
    by_cases hx : x < numBucketsWhp fl.N
    · simp only [hx, ↓reduceIte]
      exact hslots (16 * x + l0) (by omega) (by omega) (by omega)
    · simp only [hx, ↓reduceIte]
  dsimp only [extractFastMeta]
  congr 1 <;> first
  | exact hsc _ (by decide)
  | exact hl 5 (Or.inl rfl)
  | exact hl _ (Or.inr ⟨by decide, by decide⟩)

/-- Preservation of the lower `k` packed per-bucket metadata lanes across `m₀ → m₁`. -/
@[expose] def BktSlotsPres (fl : FastEpochLayout) (k : ℕ) (m₀ m₁ : ℕ → ℕ) : Prop :=
  ∀ slot < 16 * numBucketsWhp fl.N, slot % 16 < k →
    readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w m₁ slot =
      readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w m₀ slot

/-- Any memory update confined to `fl.mp.bktMetaReg` that preserves `BktSlotsPres fl 12` keeps
every B+-tree slice representation `(b', role')` intact. -/
theorem bktMeta_mod_preserves_btree {fl : FastEpochLayout} {w b' role' fr : ℕ}
    {sl : BTreeSlice} {m₀ m₁ : ℕ → ℕ} (hv : fl.Valid w fr)
    (hb' : b' < numBucketsWhp fl.N) (hrole' : role' < 3)
    (hout : ∀ a, a ∉ fl.mp.bktMetaReg → m₁ a = m₀ a) (hslots : BktSlotsPres fl 12 m₀ m₁)
    (hrep : (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl m₀) :
    (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl m₁ := by
  let r := fl.btL.toSliceRef b' role'
  have hrv := hv.bt_valid.toSliceRefValid hb' hrole'
  obtain ⟨halloc, h0, h1, hnd⟩ := hrep
  dsimp only [BTreeSliceRef.rdHdr, BTreeEpochLayout.toSliceRef, FastEpochLayout.btL,
    epochBTreeLayout] at h0 h1
  have hidx0 : r.hdrIdx = 16 * b' + 6 + 2 * role' := rfl
  have hidx1 : r.hdrIdx + 1 = 16 * b' + 7 + 2 * role' := by omega
  refine ⟨halloc, (hslots r.hdrIdx (by omega) (by omega)).trans h0,
    (hslots (r.hdrIdx + 1) (by omega) (by omega)).trans h1, fun u hu => ?_⟩
  have hnod : r.nodeBase + u < fl.btL.toPoolBounds.totalNodes := by
    have hnr := hrv.hnodeRange
    dsimp only [r, BTreeEpochLayout.toPoolBounds] at hnr ⊢
    have := lt_of_lt_of_le hu halloc
    omega
  have hrd : r.rdNode m₁ (r.nodeBase + u) = r.rdNode m₀ (r.nodeBase + u) :=
    hrv.rdNode_congr_of_hdrOut hnod fun a ha => hout a fun hbm => by
      dsimp only [BTreeSliceRef.hdrOwnedSet, BTreeSliceRef.seg, BTreeEpochLayout.toSliceRef,
        BTreeEpochLayout.toPoolBounds, FastEpochLayout.btL, epochBTreeLayout,
        BlockPoolLayout.bktMetaReg, BlockPoolLayout.reg, BlockPoolLayout.endOf,
        FastEpochLayout.mp, epochBpMetaLayout] at ha hbm
      exact ha hbm
  exact hrd.trans (hnd u hu)

private theorem shadow_bp_meta_bounds {fl : FastEpochLayout} {w fr : ℕ} (hv : fl.Valid w fr) :
    fl.mp.hdrBase + 8 ≤ fl.metaBase + offBktMeta fl.c fl.w fl.N ∧
    offBktMeta fl.c fl.w fl.N ≤ offBTreeMeta fl.c fl.w fl.N ∧
    fl.metaBase + offBTreeMeta fl.c fl.w fl.N ≤ fr ∧
    fl.metaBase + offSlabDir fl.c fl.w fl.N ≤ fl.mp.slabOfBase ∧
    fl.mp.slabOfBase + packedWords (fl.mp.M * fl.mp.maxSlabs) fl.mp.ptrBits fl.mp.w ≤
      fl.mp.tailRingBase ∧
    fl.mp.tailRingBase + packedWords fl.mp.tailRingCap fl.mp.ptrBits fl.mp.w ≤ fl.mp.blkBase ∧
    fl.mp.blkBase + packedWords (4 * fl.mp.maxBlks) fl.mp.ptrBits fl.mp.w ≤ fl.mp.tailOwnerBase ∧
    fl.mp.tailOwnerBase + packedWords (16 * fl.mp.M * fl.mp.K) fl.mp.ptrBits fl.mp.w ≤
      fl.metaBase + offBTreeMeta fl.c fl.w fl.N := by
  have := offEpochEnd_eq_epochMetaWordsWhp (c := fl.c) (w := fl.w) hv.thresh_le ▸ hv.meta_frontier
  have hK := sixtyFour_le_slabSize hv.thresh_le
  have h1 := packedWords_mono (w := fl.w) (by nlinarith : 6 * numBucketsWhp fl.N * slabSize fl.N +
    16 * numBucketsWhp fl.N ≤ 8 * numBucketsWhp fl.N * slabSize fl.N)
    (le_refl (globalPtrBits fl.N))
  have h2 := packedWords_mono (w := fl.w) (show 16 * numBucketsWhp fl.N * slabSize fl.N ≤
      16 * maxTailWhp fl.N from by
    rw [maxTailWhp, Nat.mul_assoc]
    exact Nat.mul_le_mul_left 16 (Nat.le_add_right _ 4)) (le_refl (globalPtrBits fl.N))
  dsimp only [FastEpochLayout.mp, epochBpMetaLayout, BlockPoolLayout.tailRingCap]
  exact ⟨by wram_omega, by wram_omega, by wram_omega, by wram_omega, by wram_omega,
    by wram_omega, by wram_omega, by wram_omega⟩

/-- Shared cross-region bridge preserving `BlockPoolRep` across any modification
`Memory.Modifies S s t` bounded by `TrySaltMemBound fl` that preserves `BktSlotsPres fl 5`. -/
theorem shadow_bp_congr {fl : FastEpochLayout} {w : ℕ} {bp : BlockPoolState}
    {S : Set ℕ} {s t : Memory.State} (hv : fl.Valid w s.frontier) (hcv : bp.CoreValid)
    (hS : ∀ a ∈ S, TrySaltMemBound fl a) (hmod : Memory.Modifies S s t)
    (hslots : BktSlotsPres fl 5 s.mem t.mem) (hrep : BlockPoolRep fl.mp bp s.mem) :
    BlockPoolRep fl.mp bp t.mem := by
  have hw : 0 < fl.mp.w := (hv.w_eq ▸ hv.io_valid.hw : 0 < fl.w)
  have h32 : 32 ≤ offBktMeta fl.c fl.w fl.N := by wram_omega
  have hbm_sd : offBktMeta fl.c fl.w fl.N ≤ offSlabDir fl.c fl.w fl.N := by wram_omega
  obtain ⟨hhdr_ub, hbm_bt, hbt_fr, hsd_lb, hlo1, hlo2, hlo3, hlo4⟩ := shadow_bp_meta_bounds hv
  have hout (a : ℕ) (hfr : a < s.frontier)
      (h1 : (fl.metaBase + 10 ≤ a ∧ a < fl.metaBase + offBktMeta fl.c fl.w fl.N) ∨
        (fl.metaBase + offSlabDir fl.c fl.w fl.N ≤ a ∧
          a < fl.metaBase + offBTreeMeta fl.c fl.w fl.N)) : t.mem a = s.mem a :=
    hmod.2 a hfr fun ha => by rcases hS a ha with hsc | hbm | hbt <;> omega
  have hM : fl.mp.M = numBucketsWhp fl.N := rfl
  let ht {j v} (e : s.mem (fl.mp.hdrBase + j) = v) (hj : j < 8 := by decide) := (hout _
    (hv.sys_inFrontier.1 _ (fl.mp.reg_sub_fp.1 ⟨Nat.le_add_right _ _, by omega⟩))
    (Or.inl ⟨Nat.le_add_right _ _, by omega⟩)).trans e
  let hm {b' j v} (hb' : b' < fl.mp.M) (e : fl.mp.rdBktMeta s.mem (16 * b' + j) = v)
      (hj : j < 5 := by decide) := (hslots (16 * b' + j) (by omega) (by omega)).trans e
  let hrp (base cnt : ℕ) (h1 : fl.metaBase + offSlabDir fl.c fl.w fl.N ≤ base ∧
        base + packedWords cnt fl.mp.ptrBits fl.mp.w ≤ fl.metaBase + offBTreeMeta fl.c fl.w fl.N)
      {idx v : ℕ} (e : readPacked base fl.mp.ptrBits fl.mp.w s.mem idx = v) (hi : idx < cnt) :=
    (readPacked_congr hw (fun a ha => hout a (lt_of_lt_of_le ha.2 (by omega))
      (Or.inr ⟨by omega, by omega⟩)) hi).trans e
  have hU := hcv.unresLen_le_bFull
  have hBf := hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)
  let htb {tb} (h : tb < 8 * fl.mp.M) := BlockPoolLayout.tb_idx_lt (L := fl.mp) h
  let hto {t} (ht' : bp.LiveTail t) := BlockPoolLayout.tailOwner_idx_lt
    ((hcv.liveTail_lt ht').trans_eq (by rw [hrep.M_eq, hrep.K_eq]))
  let hbk {i v} := hrp fl.mp.blkBase (4 * fl.mp.maxBlks) ⟨by omega, by omega⟩ (idx := i) (v := v)
  let htr_rd {i v} := hrp fl.mp.tailRingBase fl.mp.tailRingCap ⟨by omega, by omega⟩ (idx := i)
    (v := v)
  let hto_rd {i v} := hrp fl.mp.tailOwnerBase (16 * fl.mp.M * fl.mp.K) ⟨by omega, by omega⟩
    (idx := i) (v := v)
  exact
    { M_eq := hrep.M_eq, K_eq := hrep.K_eq, maxSlabs_eq := hrep.maxSlabs_eq,
      nSide_lt := hrep.nSide_lt, nSide_fits := hrep.nSide_fits, hdr_nSide := ht hrep.hdr_nSide,
      hdr_unresLen := ht hrep.hdr_unresLen, hdr_tbHighWater := ht hrep.hdr_tbHighWater,
      hdr_freeTbTop := ht hrep.hdr_freeTbTop, hdr_topSwapAct := ht hrep.hdr_topSwapAct,
      hdr_topSwapSrc := ht hrep.hdr_topSwapSrc, hdr_topSwapDst := ht hrep.hdr_topSwapDst,
      hdr_topSwapCur := ht hrep.hdr_topSwapCur, bkt_q := fun b' h => hm h (hrep.bkt_q b' h),
      bkt_r := fun b' h => hm h (hrep.bkt_r b' h),
      bkt_head := fun b' h => hm h (hrep.bkt_head b' h),
      bkt_actCode := fun b' h => hm h (hrep.bkt_actCode b' h),
      bkt_actBlk := fun b' h c => hm h (hrep.bkt_actBlk b' h c),
      bkt_slabOf := fun b' h1 vp h2 => hrp fl.mp.slabOfBase (fl.mp.M * fl.mp.maxSlabs)
        ⟨hsd_lb, by omega⟩ (hrep.bkt_slabOf b' h1 vp h2) (BlockPoolLayout.slabOf_idx_lt h1
          (hrep.maxSlabs_eq ▸ h2.trans_le (hcv.bkt_bounds b' (hrep.M_eq.symm ▸ h1)).1)),
      bkt_tailRing := fun b' h1 k hk1 hk2 => htr_rd (hrep.bkt_tailRing b' h1 k hk1 hk2)
        (BlockPoolLayout.tailRing_idx_lt (L := fl.mp) (b := b')
          (rk := (bp.head b' + k) % (6 * fl.mp.K)) h1
          (Nat.mod_lt _ (Nat.mul_pos (by decide) hv.mp_valid.K_pos))),
      blkTag := fun P h => hbk (hrep.blkTag P h) (by omega),
      blkMeta1 := fun P h => hbk (hrep.blkMeta1 P h) (by omega),
      blkMeta2 := fun P h => hbk (hrep.blkMeta2 P h) (by omega),
      unresStack := fun i h => hbk (hrep.unresStack i h) (by omega),
      freeTbStack := fun i h => htr_rd (hrep.freeTbStack i h) (htb (hrep.M_eq ▸
        h.trans_le hcv.freeTbTop_le_max)).1,
      tbPhysBlk := fun P h ht => htr_rd (hrep.tbPhysBlk P h ht) (htb (hrep.M_eq ▸
        (hcv.tbAlloc.tb_fwd P h ht).1.trans_le hcv.tbAlloc.tbHighWater_le_max)).2,
      tailOwnerBkt := fun t h => hto_rd (hrep.tailOwnerBkt t h) (hto h).1,
      tailOwnerRing := fun t h => hto_rd (hrep.tailOwnerRing t h) (hto h).2 }

/-- Shared cross-region bridge preserving both `BufTrie` memory representations across any
modification `Memory.Modifies S s t` bounded by `TrySaltMemBound fl`. -/
theorem shadow_trie_congr {fl : FastEpochLayout} {w : ℕ}
    {S : Set ℕ} {s t : Memory.State} (hv : fl.Valid w s.frontier)
    (hS : ∀ a ∈ S, TrySaltMemBound fl a) (hmod : Memory.Modifies S s t) :
    ∀ (r : ℕ) (tr : BufTrie), (fl.trieL.toBufRt r).MemRep tr s.mem →
      (fl.trieL.toBufRt r).MemRep tr t.mem := fun r tr hrep =>
  BufRt.MemRep.congr (by
      dsimp only [EpochTrieLayout.toBufRt, FastEpochLayout.trieL, epochTrieLayout]
      rw [← hv.w_eq]
      exact hv.io_valid.hw : 0 < (fl.trieL.toBufRt r).w)
    (fun a ha => by
      have ht_bds := fl.trie_owned_bounds r a ha
      have hord : 36 ≤ offBktMeta fl.c fl.w fl.N ∧
          offBktMeta fl.c fl.w fl.N ≤ offSlabDir fl.c fl.w fl.N ∧
          offSlabDir fl.c fl.w fl.N ≤ offBTreeMeta fl.c fl.w fl.N ∧
          offBTreeMeta fl.c fl.w fl.N ≤ offPageDir fl.c fl.w fl.N ∧
          offSlabDir fl.c fl.w fl.N ≤ offTrieChild fl.c fl.w fl.N 0 ∧
          offTrieChild fl.c fl.w fl.N 0 ≤ offPageDir fl.c fl.w fl.N ∧
          offPageDir fl.c fl.w fl.N ≤ offEpochEnd fl.c fl.w fl.N := by wram_omega
      have := offEpochEnd_eq_epochMetaWordsWhp (c := fl.c) (w := fl.w) hv.thresh_le
      have := hv.meta_frontier
      exact hmod.2 a (by rcases ht_bds with h32 | hch <;> omega) fun haS => by
        rcases hS a haS with hsc | hbm | hbt <;> rcases ht_bds with h32 | hch <;> omega) hrep

/-- Shared cross-region frame bridge preserving `ParamTable`, `sysL.StateInv`, hash seeds,
`PoolItemsRefines`, epoch header words `0..1`, both `BufTrie`s, and `fastKeyAt` across any
modification `Memory.Modifies S s t` bounded by `TrySaltMemBound fl` that preserves lower
`BktSlotsPres fl 5`. -/
theorem shadow_frame_preserves {fl : FastEpochLayout} {w slack : ℕ}
    {bp : BlockPoolState} {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s_abs : Fin fl.U → Option (Fin fl.V)} {S : Set ℕ} {s t : Memory.State}
    (hv : fl.Valid w s.frontier)
    (hS : ∀ a ∈ S, TrySaltMemBound fl a) (hmod : Memory.Modifies S s t)
    (hslots : BktSlotsPres fl 5 s.mem t.mem) (hpt : fl.ParamTable s.mem)
    (hsys : fl.sysL.StateInv bp slack s.mem)
    (hsb : BitPackedDoubleTabulation.SeedRep fl.bktHashBase fl.w (w0Whp fl.U) (cTabWhp fl.c)
      (dTabWhp fl.c) (bCharWhp fl.N) (bWhp fl.N) θ_bkt s.mem)
    (hsf : BitPackedDoubleTabulation.SeedRep fl.fpHashBase fl.w (w0Whp fl.U) (cTabWhp fl.c)
      (dTabWhp fl.c) (bCharWhp fl.N) (fpBitsWhp fl.N) θ_fp s.mem)
    (href : PoolItemsRefines fl.U fl.V (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt)
      bp.nSide (fun p => (bp.ownerOf p).1) (slotIoPairAt fl.io s.mem) s_abs) :
    fl.ParamTable t.mem ∧ fl.sysL.StateInv bp slack t.mem ∧
    BitPackedDoubleTabulation.SeedRep fl.bktHashBase fl.w (w0Whp fl.U) (cTabWhp fl.c)
      (dTabWhp fl.c) (bCharWhp fl.N) (bWhp fl.N) θ_bkt t.mem ∧
    BitPackedDoubleTabulation.SeedRep fl.fpHashBase fl.w (w0Whp fl.U) (cTabWhp fl.c)
      (dTabWhp fl.c) (bCharWhp fl.N) (fpBitsWhp fl.N) θ_fp t.mem ∧
    PoolItemsRefines fl.U fl.V (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt)
      bp.nSide (fun p => (bp.ownerOf p).1) (slotIoPairAt fl.io t.mem) s_abs ∧
    t.mem fl.metaBase = s.mem fl.metaBase ∧ t.mem (fl.metaBase + 1) = s.mem (fl.metaBase + 1) ∧
    (∀ (r : ℕ) (tr : BufTrie), (fl.trieL.toBufRt r).MemRep tr s.mem →
      (fl.trieL.toBufRt r).MemRep tr t.mem) ∧
    (∀ b' < numBucketsWhp fl.N, ∀ loc' < bp.bktCount b',
      fastKeyAt fl bp θ_bkt t.mem b' loc' = fastKeyAt fl bp θ_bkt s.mem b' loc') := by
  have hw : 0 < fl.w := hv.w_eq ▸ hv.io_valid.hw
  have hout (a : ℕ) (hfr : a < s.frontier)
      (h1 : a < fl.metaBase + 2 ∨
        (fl.metaBase + 10 ≤ a ∧ a < fl.metaBase + offBktMeta fl.c fl.w fl.N) ∨
        fl.metaBase + offPageDir fl.c fl.w fl.N ≤ a) : t.mem a = s.mem a :=
    hmod.2 a hfr fun ha => by rcases hS a ha with hsc | hbm | hbt <;> wram_omega
  obtain ⟨hio', hpair'⟩ := fl.io.congr_of_outside (hv.w_eq_io ▸ hw) hsys.2.2 fun a ha =>
    hmod.2 a (hv.io_frontier.mem_owned_lt ha) fun haS => by
      rcases hS a haS with hsc | hbm | hbt
      · exact hv.disj_fast_io a (Or.inl ⟨by omega, by omega⟩) ha
      all_goals exact hv.disj_fast_io a (Or.inr ⟨by wram_omega, by wram_omega⟩) ha
  have hhdr_k (k : ℕ) (hk : k < 2) : t.mem (fl.metaBase + k) = s.mem (fl.metaBase + k) :=
    hout _ (lt_of_lt_of_le (by omega) (meta_add_le_frontier hv (by omega : 2 ≤ 36)).1)
      (Or.inl (by omega))
  refine ⟨hpt.congr fun _ _ h2 => hout _ (h2.trans_le (hv.pBase_lt_meta.trans
      (le_trans (Nat.le_add_right _ _) hv.meta_frontier)))
      (Or.inl (lt_of_lt_of_le (h2.trans_le hv.pBase_lt_meta) (by omega))),
    ⟨shadow_bp_congr hv hsys.2.1.core hS hmod hslots hsys.1, hsys.2.1, hio'⟩,
    hsb.congr_on hw (fun a ha1 ha2 => hout a (lt_of_lt_of_le ha2
      hv.hash_bounds.2.2.2.2.2.2.2.2.2.1) (Or.inr (Or.inl ⟨by wram_omega, by wram_omega⟩))),
    hsf.congr_on hw (fun a ha1 ha2 => hout a (lt_of_lt_of_le ha2
      hv.hash_bounds.2.2.2.2.2.2.2.2.2.2) (Or.inr (Or.inl ⟨by wram_omega, by wram_omega⟩))),
    href.congr (fun _ _ => rfl) (fun p hp => hpair' p hp),
    by simpa only [Nat.add_zero] using hhdr_k 0 (by decide), hhdr_k 1 (by decide),
    shadow_trie_congr hv hS hmod, fun b' hb' loc' hloc' => by
      unfold fastKeyAt BlockPoolSysLayout.bpPairAt
      dsimp only [FastEpochLayout.sysL]
      rw [hpair' _ (hsys.2.1.core.toPhys_lt (hsys.1.M_eq ▸ hb') hloc')]⟩

/-! ## Section 2: `shadowRoleProg`, `fastCommitShadowProg`, and `FastEpochInvGen.of_commitShadow` -/

/-- Shadow-compaction B+-tree slice role rotation corresponding to `shadowRoleOf` (`cost = 0`,
`S = ∅`). -/
def shadowRoleProg (r : ℕ) : Memory.Prog ℕ :=
  if r = 0 then pure 1 else if r = 1 then pure 2 else pure 0

/-- Pure `Memory.FramedTriple` specification for `shadowRoleProg` (`cost = 0`, `S = ∅`). -/
theorem shadowRoleProg_ft {w r : ℕ} {s : Memory.State} :
    Memory.FramedTriple w s (shadowRoleProg r) 0 ∅ fun res t =>
      res = shadowRoleOf r ∧ t = s := by
  unfold shadowRoleProg shadowRoleOf
  split_ifs <;> exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

/-- Parameter-free `RealizesBounded .exact` certificate for `shadowRoleProg` (`¬ReadsWidth`). -/
theorem realizesBounded_shadowRole :
    RealizesBounded .exact shadowRoleProg (WordEncoding.encode (α := ℕ))
      (WordEncoding.encode (α := ℕ)) (fun w _ _ => 2 < 2 ^ w) (fun _ _ => 0) := by
  realize
  all_goals fits

private def fastCommitShadowBody (args : FastCommitShadowArgs) : Memory.Prog Unit := do
  fastWriteBktLaneProg ⟨args.pBase, args.b, 12, args.shRole⟩
  fastWriteBktLaneProg ⟨args.pBase, args.b, 13, args.shIns⟩
  fastWriteBktLaneProg ⟨args.pBase, args.b, 14, 0⟩
  fastWriteBktLaneProg ⟨args.pBase, args.b, 15, 0⟩

/-- Commit shadow slice `(args.shRole, args.shIns)` as the new active `curRole`/`curIns` of bucket
`args.b`, clearing `shadowIns b` and `shadowCode b` (`cost ≤ 42`, `S = fl.mp.bktMetaReg`,
`¬ReadsWidth`). -/
def fastCommitShadowProg : FastCommitShadowArgs → Memory.Prog Unit
  | args => do
    let mCount ← Memory.read (args.pBase + 11)
    let nCap ← Memory.read (args.pBase + 0)
    if args.b < mCount ∧ args.shRole ≤ nCap ∧ args.shIns ≤ nCap then
      fastCommitShadowBody args
    else
      pure ()

/-- `Memory.FramedTriple` specification of `fastCommitShadowProg` (`cost ≤ 42`,
`S = fl.mp.bktMetaReg`), updating `curRole b := args.shRole`, `curIns b := args.shIns`,
`shadowIns b := 0`, and `shadowCode b := 0` while preserving all other packed bucket metadata
slots `< 16 * numBucketsWhp fl.N`. -/
theorem fastCommitShadowProg_framedTriple {fl : FastEpochLayout} {w : ℕ}
    {args : FastCommitShadowArgs} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hr : FastLayoutReady w fl s₀) (hp : args.pBase = fl.pBase)
    (hb : args.b < numBucketsWhp fl.N) (hrole : args.shRole ≤ fl.N) (hins : args.shIns ≤ fl.N) :
    Memory.FramedTriple w s₀ (fastCommitShadowProg args) 42 fl.mp.bktMetaReg fun _ t =>
      Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ FastLayoutReady w fl t ∧
      extractFastMeta fl t.mem =
        { extractFastMeta fl s₀.mem with
          curRole := Function.update (extractFastMeta fl s₀.mem).curRole args.b args.shRole
          curIns := Function.update (extractFastMeta fl s₀.mem).curIns args.b args.shIns
          shadowIns := Function.update (extractFastMeta fl s₀.mem).shadowIns args.b 0
          shadowCode := Function.update (extractFastMeta fl s₀.mem).shadowCode args.b 0 } ∧
      (∀ slot < 16 * numBucketsWhp fl.N,
        slot ≠ 16 * args.b + 12 → slot ≠ 16 * args.b + 13 →
        slot ≠ 16 * args.b + 14 → slot ≠ 16 * args.b + 15 →
        readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w t.mem
          slot =
          readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w s₀.mem
            slot) := by
  have hp_fr := (FastProgPre.pBase_bound ⟨fl, rfl, hr⟩).2
  have ⟨_, hpt, _⟩ := hr
  have h11 : s₀.mem (args.pBase + 11) = numBucketsWhp fl.N := hp ▸ hpt 11 (by decide)
  have h0 : s₀.mem (args.pBase + 0) = fl.N := hp ▸ hpt 0 (by decide)
  unfold fastCommitShadowProg fastCommitShadowBody
  dsimp only
  iterate 2 framed_triple_step
  rw [h11, h0, ite_eq_left ⟨hb, hrole, hins⟩, hp]
  refine (writeBktLane_step (lane := 12) hr hwf hb (by decide) hrole).call (c₂ := 30) subset_rfl
    fun _ _ ⟨hwf₁, hfr₁, hr₁, hsl₁, _, hfm₁⟩ _ => ?_
  refine (writeBktLane_step (lane := 13) hr₁ hwf₁ hb (by decide) hins).call (c₂ := 20) subset_rfl
    fun _ _ ⟨hwf₂, hfr₂, hr₂, hsl₂, _, hfm₂⟩ _ => ?_
  exact (writeShadowLanes_step hr₂ hwf₂ hb (Nat.zero_le _) (Nat.zero_le _)).mono le_rfl
    fun _ _ ⟨hwf₃, hfr₃, hr₃, hsl₃, _, hfm₃⟩ => by
      simp only [setBktLaneMeta, ↓reduceIte, Nat.reduceEqDiff] at hfm₁ hfm₂
      exact ⟨hwf₃, hfr₃.trans (hfr₂.trans hfr₁), hr₃, by rw [hfm₃, hfm₂, hfm₁],
        fun slot hs h12 h13 h14 h15 =>
          (hsl₃ slot hs h14 h15).trans ((hsl₂ slot hs h13).trans (hsl₁ slot hs h12))⟩

/-- Parameter-free `RealizesBounded .exact` certificate for `fastCommitShadowProg`. -/
theorem realizesBounded_fastCommitShadow :
    RealizesBounded .exact fastCommitShadowProg
      (WordEncoding.encode (α := FastCommitShadowArgs)) (WordEncoding.encode (α := Unit))
      (fun w args s => FastProgPre w args.pBase s) (fun _ _ => 0) := by
  unfold fastCommitShadowProg fastCommitShadowBody
  realize [realizesBounded_fastWriteBktLane]
  all_goals
    rcases d with ⟨pBase, b, shRole, shIns⟩
    obtain ⟨fl, rfl, hr⟩ := h
    dsimp only at *
    have hp_fr := (FastProgPre.pBase_bound ⟨fl, rfl, hr⟩).2
    have ⟨_, hpt, _⟩ := hr
    have h11 : s.mem (fl.pBase + 11) = numBucketsWhp fl.N := hpt 11 (by decide)
    have h0 : s.mem fl.pBase = fl.N := hpt 0 (by decide)
    first
    | exact hmem.fits_of_lt_frontier (by omega)
    | exact ⟨fl, rfl, hr⟩
    | (simp only [h11, h0] at *
       have hb : b < numBucketsWhp fl.N := by omega
       obtain ⟨hwf₁, hr₁⟩ :=
         fastWriteBktLane_client_ok (lane := 12) (val := shRole) hr hmem hb (by decide) (by omega)
       obtain ⟨hwf₂, hr₂⟩ :=
         fastWriteBktLane_client_ok (lane := 13) (val := shIns) hr₁ hwf₁ hb (by decide) (by omega)
       obtain ⟨_, hr₃⟩ :=
         fastWriteBktLane_client_ok (lane := 14) (val := 0) hr₂ hwf₂ hb (by decide) (Nat.zero_le _)
       first | exact ⟨fl, rfl, hr₁⟩ | exact ⟨fl, rfl, hr₂⟩ | exact ⟨fl, rfl, hr₃⟩)

/-- Preservation of global epoch scalars, `bktSalt`, and all non-target buckets `b' ≠ b` across
`m₀ → m₁`. -/
structure ShadowScalarsPres (fl : FastEpochLayout) (b : ℕ) (m₀ m₁ : ℕ → ℕ) : Prop where
  /-- Active `BufCur` role unchanged. -/
  curBufRole : (extractFastMeta fl m₁).curBufRole = (extractFastMeta fl m₀).curBufRole
  /-- Sub-epoch step counter unchanged. -/
  subStep : (extractFastMeta fl m₁).subStep = (extractFastMeta fl m₀).subStep
  /-- Drain cursor unchanged. -/
  drainPos : (extractFastMeta fl m₁).drainPos = (extractFastMeta fl m₀).drainPos
  /-- Candidate salt-search flag unchanged. -/
  tryAct : (extractFastMeta fl m₁).tryAct = (extractFastMeta fl m₀).tryAct
  /-- Candidate salt-search bucket unchanged. -/
  tryBkt : (extractFastMeta fl m₁).tryBkt = (extractFastMeta fl m₀).tryBkt
  /-- Candidate salt value unchanged. -/
  trySalt : (extractFastMeta fl m₁).trySalt = (extractFastMeta fl m₀).trySalt
  /-- Candidate salt-search slot cursor unchanged. -/
  tryPos : (extractFastMeta fl m₁).tryPos = (extractFastMeta fl m₀).tryPos
  /-- Candidate salt-search insertion count unchanged. -/
  tryIns : (extractFastMeta fl m₁).tryIns = (extractFastMeta fl m₀).tryIns
  /-- Per-bucket active fingerprint salts unchanged. -/
  bktSalt : (extractFastMeta fl m₁).bktSalt = (extractFastMeta fl m₀).bktSalt
  /-- All non-target buckets `b' ≠ b` retain `curRole`, `curIns`, `shadowIns`, and `shadowCode`. -/
  other : ∀ b' ≠ b,
    (extractFastMeta fl m₁).curRole b' = (extractFastMeta fl m₀).curRole b' ∧
    (extractFastMeta fl m₁).curIns b' = (extractFastMeta fl m₀).curIns b' ∧
    (extractFastMeta fl m₁).shadowIns b' = (extractFastMeta fl m₀).shadowIns b' ∧
    (extractFastMeta fl m₁).shadowCode b' = (extractFastMeta fl m₀).shadowCode b'

/-- Preservation of all B+-tree slice representations `(b', role') ≠ (b, shRole)` across
`m₀ → m₁`. -/
@[expose] def BtOtherPres (fl : FastEpochLayout) (b shRole : ℕ) (m₀ m₁ : ℕ → ℕ) : Prop :=
  ∀ b' < numBucketsWhp fl.N, ∀ role' < 3, (b' ≠ b ∨ role' ≠ shRole) →
    ∀ sl₂, (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ m₀ →
      (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ m₁

section ShadowInvCtx

variable {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState} {slack b shRole : ℕ}
  {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
  {s_abs : Fin fl.U → Option (Fin fl.V)} {s t : Memory.State} {curTr oldTr : BufTrie}
  {mapCur mapOld : ℕ → Option (ℕ × ℕ)} {mapBTree : ℕ → ℕ → Option ℕ}

private theorem shadow_try_inv_preserves
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs)
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp s.mem
      (fun b hb => (hinv.bkt_meta_bounds b hb).bktSalt_lt) curTr oldTr mapCur mapOld mapBTree)
    (hnot_try : ¬((extractFastMeta fl s.mem).tryAct = 1 ∧ (extractFastMeta fl s.mem).tryBkt = b))
    (hscal : ShadowScalarsPres fl b s.mem t.mem) (hbt_other : BtOtherPres fl b shRole s.mem t.mem)
    (hkey' : ∀ b' < numBucketsWhp fl.N, ∀ loc' < bp.bktCount b',
      fastKeyAt fl bp θ_bkt t.mem b' loc' = fastKeyAt fl bp θ_bkt s.mem b' loc') :
    (extractFastMeta fl t.mem).tryAct = 1 → FastTrySaltInv fl bp θ_bkt θ_fp t.mem
      (fun b' hb' => hscal.bktSalt ▸ (hinv.bkt_meta_bounds b' hb').bktSalt_lt) mapBTree := by
  intro hta1
  have hs_ta : (extractFastMeta fl s.mem).tryAct = 1 := hscal.tryAct.symm.trans hta1
  obtain ⟨hsub, hb_t, hs_t, htp_le, hsc_t, hti_le, slT, tryMap, hrepT, hvT, hsT, hcT⟩ :=
    htiers.try_inv hs_ta
  have hne_tb : (extractFastMeta fl s.mem).tryBkt ≠ b := fun he => hnot_try ⟨hs_ta, he⟩
  obtain ⟨hrl_t, -, -, hsc_eq⟩ := hscal.other _ hne_tb
  refine ⟨hscal.subStep.symm ▸ hsub, hscal.tryBkt.symm ▸ hb_t, hscal.trySalt.symm ▸ hs_t,
    ?_, ?_, ?_, slT, tryMap, ?_, hscal.tryIns.symm ▸ hvT, ?_, ?_⟩
  · rw [hscal.tryPos, hscal.tryBkt]
    exact htp_le
  · rw [hscal.tryBkt, hsc_eq]
    exact hsc_t
  · rw [hscal.tryIns, hscal.tryBkt, hscal.tryPos]
    exact hti_le
  · rw [hscal.tryBkt, hrl_t]
    exact hbt_other _ hb_t _ (tryRoleOf_lt_and_ne _).1 (Or.inl hne_tb) slT hrepT
  · intro fp' loc' htm
    obtain ⟨hl', u', hk', hmb', hfp_t⟩ := hsT fp' loc' htm
    refine ⟨hscal.tryPos.symm ▸ hl', u', ?_, ?_, ?_⟩
    · rw [hscal.tryBkt, hkey' _ hb_t _ (hl'.trans_le htp_le)]
      exact hk'
    · simp only [hscal.tryBkt, congrFun hscal.bktSalt _]
      exact hmb'
    · have hfh := fpHash_congr_salt (θ_fp := θ_fp)
        (h₁ := hscal.trySalt.symm ▸ hs_t) (h₂ := hs_t) hscal.trySalt u'
      dsimp only [fpHash] at hfh
      exact hfh.trans hfp_t
  · intro loc' hl' u' hk' hmb'
    have hlt_tp : loc' < (extractFastMeta fl s.mem).tryPos := hscal.tryPos ▸ hl'
    simp only [hscal.tryBkt, congrFun hscal.bktSalt _] at hmb'
    rw [hscal.tryBkt, hkey' _ hb_t _ (hlt_tp.trans_le htp_le)] at hk'
    exact (congrArg tryMap (fpHash_congr_salt (θ_fp := θ_fp)
      (h₁ := hscal.trySalt.symm ▸ hs_t) (h₂ := hs_t) hscal.trySalt u')).trans
      (hcT loc' hlt_tp u' hk' hmb')

/-- Transport a single `FastBTreeSliceInv.sound` witness from `s.mem` to `t.mem` across any
transition preserving `fastKeyAt` on live slots, given the new-salt fingerprint equality `hfp`. -/
theorem shadow_bt_sound_entry
    {salt_lt : ∀ b < numBucketsWhp fl.N, (extractFastMeta fl s.mem).bktSalt b < sMaxWhp fl.c fl.N}
    {b' loc' fp' : ℕ} {u' : Fin fl.U}
    {hsalt_b : (extractFastMeta fl t.mem).bktSalt b' < sMaxWhp fl.c fl.N}
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp s.mem salt_lt
      curTr oldTr mapCur mapOld mapBTree)
    (hkey' : ∀ b'' < numBucketsWhp fl.N, ∀ loc'' < bp.bktCount b'',
      fastKeyAt fl bp θ_bkt t.mem b'' loc'' = fastKeyAt fl bp θ_bkt s.mem b'' loc'')
    (hb' : b' < numBucketsWhp fl.N) (hl' : loc' < bp.bktCount b')
    (hfp : fpHash fl.c fl.U fl.N θ_fp ⟨(extractFastMeta fl t.mem).bktSalt b', hsalt_b⟩ u' = fp')
    (hk' : fastKeyAt fl bp θ_bkt s.mem b' loc' = u'.val)
    (hd1 : ∀ b₁ l₁, mapCur (fpReducedKey fl.c fl.U fl.N θ_fp u') = some (b₁, l₁) →
      fastKeyAt fl bp θ_bkt s.mem b₁ l₁ ≠ u'.val)
    (hd2 : ∀ b₂ l₂, mapOld (fpReducedKey fl.c fl.U fl.N θ_fp u') = some (b₂, l₂) →
      fastKeyAt fl bp θ_bkt s.mem b₂ l₂ ≠ u'.val) :
    loc' < bp.bktCount b' ∧ ∃ u : Fin fl.U,
      fpHash fl.c fl.U fl.N θ_fp ⟨(extractFastMeta fl t.mem).bktSalt b', hsalt_b⟩ u = fp' ∧
      fastKeyAt fl bp θ_bkt t.mem b' loc' = u.val ∧
      (∀ b₁ l₁, mapCur (fpReducedKey fl.c fl.U fl.N θ_fp u) = some (b₁, l₁) →
        fastKeyAt fl bp θ_bkt t.mem b₁ l₁ ≠ u.val) ∧
      (∀ b₂ l₂, mapOld (fpReducedKey fl.c fl.U fl.N θ_fp u) = some (b₂, l₂) →
        fastKeyAt fl bp θ_bkt t.mem b₂ l₂ ≠ u.val) := by
  refine ⟨hl', u', hfp, (hkey' b' hb' loc' hl').trans hk', fun b₁ l₁ hm₁ => ?_,
    fun b₂ l₂ hm₂ => ?_⟩
  · obtain ⟨hb₁, hl₁, _⟩ := htiers.cur_tier.sound _ _ _ hm₁
    exact (hkey' b₁ hb₁ l₁ hl₁).symm ▸ hd1 b₁ l₁ hm₁
  · have hh := htiers.old_half
    by_cases hsub : (extractFastMeta fl s.mem).subStep < qEpochWhp fl.N / 2
    · rw [ite_eq_left hsub] at hh
      obtain ⟨_, _, _, _, _, hsnd⟩ := hh
      obtain ⟨_, hb₂, hl₂, _⟩ := hsnd _ b₂ l₂ hm₂
      exact (hkey' b₂ hb₂ l₂ hl₂).symm ▸ hd2 b₂ l₂ hm₂
    · rw [ite_eq_right hsub] at hh
      nomatch hm₂.symm.trans (congrFun hh.1 _)

/-- Shared `FastBTreeSliceInv` and `complete` preservation bridge across transitions that preserve
`bktSalt`, non-target `curRole`/`curIns`, `BtOtherPres`, `fastKeyAt`, and establish target
bucket `b`'s `curRole`/`curIns` slice. -/
theorem shadow_bt_complete_preserves
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs)
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp s.mem
      (fun b hb => (hinv.bkt_meta_bounds b hb).bktSalt_lt) curTr oldTr mapCur mapOld mapBTree)
    (hbktSalt : (extractFastMeta fl t.mem).bktSalt = (extractFastMeta fl s.mem).bktSalt)
    (hother_cur : ∀ b' ≠ b,
      (extractFastMeta fl t.mem).curRole b' = (extractFastMeta fl s.mem).curRole b' ∧
      (extractFastMeta fl t.mem).curIns b' = (extractFastMeta fl s.mem).curIns b')
    (hbt_other : BtOtherPres fl b shRole s.mem t.mem)
    (hbt_b : ∃ sl,
      (fl.btL.toSliceRef b ((extractFastMeta fl t.mem).curRole b)).MemRep fl.btL.nSlice sl t.mem ∧
      ValidWhpSlice fl.N ((extractFastMeta fl t.mem).curIns b) sl (mapBTree b))
    (hkey' : ∀ b' < numBucketsWhp fl.N, ∀ loc' < bp.bktCount b',
      fastKeyAt fl bp θ_bkt t.mem b' loc' = fastKeyAt fl bp θ_bkt s.mem b' loc') :
    (∀ (b' : ℕ) (hb' : b' < numBucketsWhp fl.N), FastBTreeSliceInv fl bp θ_bkt θ_fp t.mem mapCur
      mapOld b' (hbktSalt ▸ (hinv.bkt_meta_bounds b' hb').bktSalt_lt) (mapBTree b')) ∧
    (∀ (b' : ℕ) (hb' : b' < numBucketsWhp fl.N), ∀ loc' < bp.bktCount b',
      ∃ u : Fin fl.U, fastKeyAt fl bp θ_bkt t.mem b' loc' = u.val ∧
        (mapCur (fpReducedKey fl.c fl.U fl.N θ_fp u) = some (b', loc') ∨
          mapOld (fpReducedKey fl.c fl.U fl.N θ_fp u) = some (b', loc') ∨
          mapBTree b' (fpHash fl.c fl.U fl.N θ_fp
            ⟨(extractFastMeta fl t.mem).bktSalt b',
              hbktSalt ▸ (hinv.bkt_meta_bounds b' hb').bktSalt_lt⟩ u) = some loc')) := by
  refine ⟨fun b' hb' => ⟨if hbb : b' = b then hbb ▸ hbt_b else
      let ⟨hrl', hci'⟩ := hother_cur b' hbb
      let ⟨sl', hrep', hv'⟩ := (htiers.bt_tier b' hb').slice
      ⟨sl', hrl'.symm ▸ hbt_other b' hb' _ (hinv.bkt_meta_bounds b' hb').curRole_lt (Or.inl hbb) sl'
        hrep', hci'.symm ▸ hv'⟩,
    fun fp' loc' hm =>
      let ⟨hl', u', hfp', hk', hd1, hd2⟩ := (htiers.bt_tier b' hb').sound fp' loc' hm
      shadow_bt_sound_entry htiers hkey' hb' hl'
        ((fpHash_congr_salt (h₁ := hbktSalt ▸ (hinv.bkt_meta_bounds b' hb').bktSalt_lt)
          (congrFun hbktSalt b') u').trans hfp') hk' hd1 hd2⟩,
    fun b' hb' loc' hloc' => by
      obtain ⟨u', hk', ht'⟩ := htiers.complete b' hb' loc' hloc'
      refine ⟨u', (hkey' b' hb' loc' hloc').trans hk', ?_⟩
      simp only [congrFun hbktSalt b']
      exact ht'⟩

/-- Shared `cur_tier`, `old_mem_rep`, and `old_half` preservation across transitions that
preserve `curBufRole`, `subStep`, `drainPos`, `tryAct` (when `¬ subStep < Q / 2`), all
`BufRt.MemRep`, and `fastKeyAt`. -/
theorem shadow_cur_old_preserves
    {salt_lt : ∀ b < numBucketsWhp fl.N, (extractFastMeta fl s.mem).bktSalt b < sMaxWhp fl.c fl.N}
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp s.mem salt_lt
      curTr oldTr mapCur mapOld mapBTree)
    (htr' : ∀ (r : ℕ) (tr : BufTrie), (fl.trieL.toBufRt r).MemRep tr s.mem →
      (fl.trieL.toBufRt r).MemRep tr t.mem)
    (hkey' : ∀ b' < numBucketsWhp fl.N, ∀ loc' < bp.bktCount b',
      fastKeyAt fl bp θ_bkt t.mem b' loc' = fastKeyAt fl bp θ_bkt s.mem b' loc')
    (hcb : (extractFastMeta fl t.mem).curBufRole = (extractFastMeta fl s.mem).curBufRole)
    (hss : (extractFastMeta fl t.mem).subStep = (extractFastMeta fl s.mem).subStep)
    (hdp : (extractFastMeta fl t.mem).drainPos = (extractFastMeta fl s.mem).drainPos)
    (hta_half : ¬(extractFastMeta fl s.mem).subStep < qEpochWhp fl.N / 2 →
      (extractFastMeta fl t.mem).tryAct = (extractFastMeta fl s.mem).tryAct) :
    FastBufTrieTierInv fl bp θ_bkt θ_fp t.mem (extractFastMeta fl t.mem).curBufRole curTr mapCur ∧
    (fl.trieL.toBufRt (1 - (extractFastMeta fl t.mem).curBufRole)).MemRep oldTr t.mem ∧
    (if (extractFastMeta fl t.mem).subStep < qEpochWhp fl.N / 2 then
      ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) oldTr mapOld ∧
      oldTr.itemAlloc ≤ qEpochWhp fl.N ∧
      oldTr.nodeAlloc ≤ 1 + cTabWhp fl.c * qEpochWhp fl.N ∧
      (extractFastMeta fl t.mem).drainPos ≤ qEpochWhp fl.N ∧
      (∀ id < min (extractFastMeta fl t.mem).drainPos oldTr.itemAlloc,
        bufCheckSlot oldTr id = none) ∧
      (∀ rk b loc, mapOld rk = some (b, loc) → mapCur rk = none ∧
        b < numBucketsWhp fl.N ∧ loc < bp.bktCount b ∧
        ∃ u : Fin fl.U, fpReducedKey fl.c fl.U fl.N θ_fp u = rk ∧
          fastKeyAt fl bp θ_bkt t.mem b loc = u.val)
    else mapOld = (fun _ => none) ∧ (extractFastMeta fl t.mem).tryAct = 0 ∧
      FastOldClearBound fl (extractFastMeta fl t.mem).subStep oldTr) := by
  have hcur := htiers.cur_tier
  refine ⟨⟨hcb.symm ▸ htr' _ curTr hcur.mem_rep, hcur.valid, fun rk b' loc' hm =>
      let ⟨hb', hl', u', hrk', hk'⟩ := hcur.sound rk b' loc' hm
      ⟨hb', hl', u', hrk', (hkey' b' hb' loc' hl').trans hk'⟩⟩,
    hcb.symm ▸ htr' _ oldTr htiers.old_mem_rep, ?_⟩
  rw [hss, hdp]
  have hh := htiers.old_half
  by_cases hsub : (extractFastMeta fl s.mem).subStep < qEpochWhp fl.N / 2
  · rw [ite_eq_left hsub] at hh ⊢
    exact ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2.1, fun rk b' loc' hm =>
      let ⟨hc', hb', hl', u', hrk', hk'⟩ := hh.2.2.2.2.2 rk b' loc' hm
      ⟨hc', hb', hl', u', hrk', (hkey' b' hb' loc' hl').trans hk'⟩⟩
  · rw [ite_eq_right hsub] at hh ⊢
    exact ⟨hh.1, (hta_half hsub).trans hh.2.1, hh.2.2⟩

/-- Shared `FastEpochInvGen` preservation bridge across modifications confined to
`(fl.btL.toSliceRef b shRole).ownedSet ∪ fl.mp.bktMetaReg`. -/
theorem shadow_tiers_preserve {w : ℕ} (hv : fl.Valid w s.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs)
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp s.mem
      (fun b hb => (hinv.bkt_meta_bounds b hb).bktSalt_lt) curTr oldTr mapCur mapOld mapBTree)
    (hnot_try : ¬((extractFastMeta fl s.mem).tryAct = 1 ∧ (extractFastMeta fl s.mem).tryBkt = b))
    (hmod : Memory.Modifies
      ((fl.btL.toSliceRef b shRole).ownedSet fl.btL.toPoolBounds ∪ fl.mp.bktMetaReg) s t)
    (hslots : BktSlotsPres fl 5 s.mem t.mem)
    (hscal : ShadowScalarsPres fl b s.mem t.mem) (hbt_other : BtOtherPres fl b shRole s.mem t.mem)
    (hbm_b : FastBucketMetaBounds (extractFastMeta fl t.mem) fl.c fl.N b)
    (hbt_b : ∃ sl,
      (fl.btL.toSliceRef b ((extractFastMeta fl t.mem).curRole b)).MemRep fl.btL.nSlice sl t.mem ∧
      ValidWhpSlice fl.N ((extractFastMeta fl t.mem).curIns b) sl (mapBTree b))
    (hsh_b : (extractFastMeta fl t.mem).shadowCode b ≠ 0 →
      FastShadowCompInv fl bp t.mem mapBTree b) :
    FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp t.mem s_abs := by
  obtain ⟨hpt', hsys', hsb', hsf', href', hN', hm1', htr', hkey'⟩ := shadow_frame_preserves hv
    (fun _ ha => shadow_owned_mem_tryBound hv ha) hmod hslots hinv.param_table hinv.bp_inv
    hinv.seed_bkt hinv.seed_fp hinv.refines
  obtain ⟨hcur', hold_rep', hold_half'⟩ := shadow_cur_old_preserves htiers htr' hkey'
    hscal.curBufRole hscal.subStep hscal.drainPos (fun _ => hscal.tryAct)
  obtain ⟨hbt', hcomp'⟩ := shadow_bt_complete_preserves hinv htiers hscal.bktSalt
    (fun b' hb' => let ⟨h1, h2, _⟩ := hscal.other b' hb'; ⟨h1, h2⟩) hbt_other hbt_b hkey'
  have hrl_lt := hinv.role_lt
  refine
    { param_table := hpt', hdr_N := hN'.trans hinv.hdr_N,
      mode_zero := hm1'.trans hinv.mode_zero, seed_bkt := hsb', seed_fp := hsf', bp_inv := hsys',
      bkt_le_capMax := hinv.bkt_le_capMax, refines := href', role_lt := hscal.curBufRole ▸ hrl_lt,
      subStep_lt := hscal.subStep ▸ hinv.subStep_lt,
      bkt_meta_bounds := fun b' hb' => if hbb : b' = b then hbb ▸ hbm_b else
        let ⟨hrl', hci', _, hsc'⟩ := hscal.other b' hbb
        let ⟨hsalt, hcr, hci, hid⟩ := hinv.bkt_meta_bounds b' hb'
        ⟨hscal.bktSalt ▸ hsalt, hrl' ▸ hcr, hci' ▸ hci, fun h0 hnt =>
          hci' ▸ hid (hsc' ▸ h0) (by rwa [hscal.tryAct, hscal.tryBkt] at hnt)⟩,
      tiers := ?_ }
  refine ⟨curTr, oldTr, mapCur, mapOld, mapBTree, hcur',
    hscal.subStep ▸ htiers.cur_item_le, htiers.cur_node_le, hold_rep', hold_half', hbt', hcomp', ?_,
    hscal.tryAct ▸ htiers.try_le,
    shadow_try_inv_preserves hinv htiers hnot_try hscal hbt_other hkey'⟩
  · exact fun b' hb' hsc' => if hbb : b' = b then hbb ▸ hsh_b (hbb ▸ hsc') else
      let ⟨hrl', hci', hsi', hsc_eq⟩ := hscal.other b' hbb
      let ⟨h1, h2, h3, h4, slSh, shMap, hrep', hv', heq'⟩ := htiers.shadow b' hb' (hsc_eq ▸ hsc')
      ⟨hsc_eq ▸ h1, hscal.tryAct ▸ hscal.tryBkt ▸ h2, hsi' ▸ hsc_eq ▸ h3,
        hci' ▸ hsc_eq ▸ h4, slSh, shMap,
        hrl' ▸ hbt_other b' hb' _ (shadowRoleOf_lt_and_ne _).1 (Or.inl hbb) slSh hrep',
        hsi' ▸ hv', fun fp' => hsc_eq ▸ heq' fp'⟩

end ShadowInvCtx

/-- Derive `ShadowScalarsPres` from a single-bucket `curRole`/`curIns`/`shadowIns`/`shadowCode`
update equation. -/
theorem shadowScalarsPres_of_bktUpd {fl : FastEpochLayout} {b cr ci si sc : ℕ} {m₀ m₁ : ℕ → ℕ}
    (h : extractFastMeta fl m₁ =
      { extractFastMeta fl m₀ with
        curRole := Function.update (extractFastMeta fl m₀).curRole b cr
        curIns := Function.update (extractFastMeta fl m₀).curIns b ci
        shadowIns := Function.update (extractFastMeta fl m₀).shadowIns b si
        shadowCode := Function.update (extractFastMeta fl m₀).shadowCode b sc }) :
    ShadowScalarsPres fl b m₀ m₁ := by
  constructor
  all_goals rw [h]
  · intro _ hne
    simp only [Function.update_of_ne hne, and_self]

/-- `FastEpochInvGen` preservation bridge when committing a complete shadow B+-tree slice
`(shadowRoleOf (curRole b), shIns₁)` onto bucket `b` (`curRole b := shadowRoleOf (curRole b)`,
`curIns b := shIns₁`, `shadowIns b := 0`, `shadowCode b := 0`). -/
theorem FastEpochInvGen.of_commitShadow {slackCur : ℕ} {fl : FastEpochLayout}
    {bp : BlockPoolState} {w slack b shIns₁ : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N}
    {θ_fp : FpSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {s t : Memory.State} {curTr oldTr : BufTrie} {mapCur mapOld : ℕ → Option (ℕ × ℕ)}
    {mapBTree : ℕ → ℕ → Option ℕ}
    (hv : fl.Valid w s.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs)
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp s.mem
      (fun b hb => (hinv.bkt_meta_bounds b hb).bktSalt_lt) curTr oldTr mapCur mapOld mapBTree)
    (hb : b < numBucketsWhp fl.N)
    (hmod : Memory.Modifies
      ((fl.btL.toSliceRef b (shadowRoleOf ((extractFastMeta fl s.mem).curRole b))).ownedSet
        fl.btL.toPoolBounds ∪ fl.mp.bktMetaReg) s t)
    (hslots : BktSlotsPres fl 5 s.mem t.mem)
    (hfm : extractFastMeta fl t.mem =
      { extractFastMeta fl s.mem with
        curRole := Function.update (extractFastMeta fl s.mem).curRole b
          (shadowRoleOf ((extractFastMeta fl s.mem).curRole b))
        curIns := Function.update (extractFastMeta fl s.mem).curIns b shIns₁
        shadowIns := Function.update (extractFastMeta fl s.mem).shadowIns b 0
        shadowCode := Function.update (extractFastMeta fl s.mem).shadowCode b 0 })
    (hbt_other : BtOtherPres fl b (shadowRoleOf ((extractFastMeta fl s.mem).curRole b)) s.mem t.mem)
    (hsh_sl : ∃ slSh,
      (fl.btL.toSliceRef b (shadowRoleOf ((extractFastMeta fl s.mem).curRole b))).MemRep
        fl.btL.nSlice slSh t.mem ∧
      ValidWhpSlice fl.N shIns₁ slSh (mapBTree b))
    (hnot_try : ¬((extractFastMeta fl s.mem).tryAct = 1 ∧ (extractFastMeta fl s.mem).tryBkt = b))
    (hsh_lt6L : shIns₁ < 6 * slabScale fl.N ^ 12) :
    FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp t.mem s_abs := by
  refine shadow_tiers_preserve hv hinv htiers hnot_try hmod hslots
    (shadowScalarsPres_of_bktUpd hfm) hbt_other
    ⟨by simpa only [hfm] using (hinv.bkt_meta_bounds b hb).bktSalt_lt, ?_, ?_, fun _ _ => ?_⟩
    ?_ (fun hsc => (hsc (by simp only [hfm, Function.update_self])).elim) <;>
    simp only [hfm, Function.update_self]
  · exact (shadowRoleOf_lt_and_ne _).1
  · omega
  · exact hsh_lt6L
  · exact hsh_sl

/-! ## Section 3: Unconditional Non-Vacuity & Execution Witness -/

private example :
    ∃ (w : ℕ) (fl : FastEpochLayout) (s₀ s₁ : Memory.State),
      FastProgPre w fl.pBase s₀ ∧
      s₁ = (Memory.spec 0).clientState s₀ (fastCommitShadowProg ⟨fl.pBase, 0, 1, 0⟩) ∧
      (extractFastMeta fl s₁.mem).curRole 0 = 1 := by
  obtain ⟨w, fl, s₀, -, -, -, hwf₀, hr₀, -, -⟩ := FastEpochLayout.exists_ready_wellFormed_witness
  have hb0 : 0 < numBucketsWhp fl.N := Nat.two_pow_pos _
  have h1N : 1 ≤ fl.N := (whpThreshold_pos fl.c).trans_le hr₀.1.thresh_le
  obtain ⟨_, s₁, -, hs₁, -, -, -, -, -, hfm₁, -⟩ := (fastCommitShadowProg_framedTriple
    (args := ⟨fl.pBase, 0, 1, 0⟩) hwf₀ hr₀ rfl hb0 h1N (Nat.zero_le _)).exists_eq
  exact ⟨w, fl, s₀, s₁, ⟨fl, rfl, hr₀⟩, hs₁.symm, by
    rw [hfm₁]
    dsimp only
    rw [Function.update_self]⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
