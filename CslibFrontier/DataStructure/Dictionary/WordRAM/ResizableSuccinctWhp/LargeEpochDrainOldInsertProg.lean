/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochDrainBaseProg
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochBTreeOpsProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochBufOpsProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochShadowCommitProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochTrySaltBaseProg
import CslibFrontier.Tactic.WramOmega

/-!
# Large-Epoch Non-Colliding `BufOld` Drain Insertion (`LargeEpochDrainOldInsertProg`)

Word-RAM realization ([BenderFarachColtonKuszmaulKuszmaul2024], Sections 5–6) of
`drainOldInsertNoCollProg`, draining a non-colliding active `BufOld` slot `(b, loc)` into
`BTree(b, curRole b)` via `drainOldBTreeShadowProg` and `drainOldDeleteAdvanceProg`.

## Main definitions

* `DrainOldDeleteAdvanceInput`, `DrainOldDeleteAdvancePre`, `DrainOldDeleteAdvancePost`,
  `DrainOldDeleteFrame`, `drainOldDeleteAdvanceProg`: 4-word `BufOld` delete + `drainPos` advance.
* `DrainOldBTreeShadowInput`, `DrainOldBTreeShadowPre`, `DrainShadowPost`, `DrainShadowSlack`,
  `DrainShadowRef`, `DrainOldBTreeShadowPost`, `drainOldBTreeShadowProg`: 6-word B+-tree + shadow.
* `DrainOldInsertInput`, `DrainOldInsertPre`, `DrainOldSlotCtx`, `drainOldInsertFrame`,
  `DrainOldInsertPost`, `drainOldInsertNoCollProg`: 7-word drain API.

## Main results

* `realizesBounded_drainOldDeleteAdvance`, `drainOldDeleteAdvanceProg_framedTriple`,
  `drainOldDeleteAdvance_frame`, `realizesBounded_drainOldBTreeShadow`,
  `drainOldBTreeShadowProg_framedTriple`: subprogram realization, `FramedTriple`, and frame bridge.
* `DrainShadowPost.meta_core`, `FastBucketMetaBounds.of_drainOldInsert`,
  `drainOldInsert_old_tier_preserves`, `fastEpochTiers_of_drainOldInsert_bt`,
  `fastEpochShadow_of_drainOldInsert`, `FastEpochTiers.oldCheckSlot_bkt_lt`,
  `FastEpochInvGen.drainOldSlot_context`, `FastEpochInvGen.of_drainOldInsert`: transition lemmas.
* `realizesBounded_drainOldInsertNoColl`, `drainOldInsertNoCollProg_framedTriple`,
  `FastEpochInv.exists_one_old_buf_witness`: full certificates and reachable 1-slot `BufOld`
  witness.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 5–6][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp
open Cslib.DataStructure.HashFamily Cslib.DataStructure.HashFamily.WordRAM

/-! ## Section 1: Shared Framing Helpers and `drainOldDeleteAdvanceProg` -/

private theorem trie_owned_lt_frontier {fl : FastEpochLayout} {w fr r a : ℕ}
    (hv : fl.Valid w fr) (ha : a ∈ (fl.trieL.toBufRt r).ownedSet) : a < fr := by
  have hm := offEpochEnd_eq_epochMetaWordsWhp (w := fl.w) hv.thresh_le ▸ hv.meta_frontier
  rcases fl.trie_owned_bounds r a ha with ⟨_, _⟩ | ⟨_, _⟩ <;> wram_omega

private theorem exists_shadow_witness {P : Prop} {Q : BTreeSlice → (ℕ → Option ℕ) → Prop}
    (h : P → ∃ a b', Q a b') : ∃ a b', P → Q a b' := by
  classical
  by_cases hp : P
  · obtain ⟨a, b', hab⟩ := h hp
    exact ⟨a, b', fun _ => hab⟩
  · exact ⟨zeroBTreeSlice, fun _ => none, fun h1 => absurd h1 hp⟩

/-- Four-word arguments `(pBase, oldRole, dp, rk)` for `drainOldDeleteAdvanceProg`. -/
structure DrainOldDeleteAdvanceInput where
  /-- Base word address of the 64-word static epoch parameter block. -/
  pBase : ℕ
  /-- `BufOld` role index (`1 - curBufRole`, `< 2`). -/
  oldRole : ℕ
  /-- Current `drainPos` slot index (`< qEpochWhp N`). -/
  dp : ℕ
  /-- Reduced fingerprint key `rKey` to delete from `BufOld`. -/
  rk : ℕ
  deriving DecidableEq

/-- Faithful 4-word register encoding of `DrainOldDeleteAdvanceInput`. -/
word_enc_structure encDrainOldDeleteAdvanceInput : DrainOldDeleteAdvanceInput where
  pBase : wordWords, oldRole : wordWords, dp : wordWords, rk : wordWords

instance : WordEncoding DrainOldDeleteAdvanceInput := ⟨4, encDrainOldDeleteAdvanceInput⟩

/-- Parameter-free Word-RAM safety precondition for `drainOldDeleteAdvanceProg`. -/
@[expose] def DrainOldDeleteAdvancePre (w : ℕ) (args : DrainOldDeleteAdvanceInput)
    (s : Memory.State) : Prop :=
  ∃ (fl : FastEpochLayout) (trOld : BufTrie) (mapOld : ℕ → Option (ℕ × ℕ)),
    fl.pBase = args.pBase ∧ FastLayoutReady w fl s ∧ args.oldRole < 2 ∧ args.dp < qEpochWhp fl.N ∧
    (fl.trieL.toBufRt args.oldRole).MemRep trOld s.mem ∧
    ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) trOld mapOld

/-- Postcondition of `drainOldDeleteAdvanceProg`: preserves layout, deletes `rk`, advances `dp`. -/
structure DrainOldDeleteAdvancePost (fl : FastEpochLayout) (w oldRole dp rk : ℕ) (trOld : BufTrie)
    (s₀ t : Memory.State) : Prop where
  /-- Output memory state remains word-RAM well-formed at width `w`. -/
  wellFormed : Memory.WellFormed w t
  /-- Memory frontier is unchanged. -/
  frontier_eq : t.frontier = s₀.frontier
  /-- Epoch layout remains ready at `fl.pBase`. -/
  ready : FastLayoutReady w fl t
  /-- `BufOld` trie representation reflects deletion of `rk`. -/
  old_memRep : (fl.trieL.toBufRt oldRole).MemRep
    (bufDelete (cTabWhp fl.c) (bCharWhp fl.N) trOld rk) t.mem
  /-- Drain cursor scalar `fl.metaBase + 5` equals `dp + 1`. -/
  drainPos_eq : t.mem (fl.metaBase + 5) = dp + 1

/-- Lazily delete `args.rk` from `BufOld` and advance `drainPos := args.dp + 1` (`¬ReadsWidth`). -/
@[irreducible] def drainOldDeleteAdvanceProg : DrainOldDeleteAdvanceInput → Memory.Prog Unit
  | args => do
    fastBufDeleteProg ⟨args.pBase, args.oldRole, args.rk⟩
    fastWriteMetaProg ((args.pBase, 5), args.dp + 1)

/-- `FramedTriple` for `drainOldDeleteAdvanceProg` (`cost ≤ 2 * cTabWhp fl.c + 20`). -/
theorem drainOldDeleteAdvanceProg_framedTriple {fl : FastEpochLayout} {w : ℕ}
    {args : DrainOldDeleteAdvanceInput} {trOld : BufTrie} {mapOld : ℕ → Option (ℕ × ℕ)}
    {s₀ : Memory.State} (hwf : Memory.WellFormed w s₀) (hr : FastLayoutReady w fl s₀)
    (hp : args.pBase = fl.pBase) (hrole : args.oldRole < 2) (hdp_lt : args.dp < qEpochWhp fl.N)
    (hrep : (fl.trieL.toBufRt args.oldRole).MemRep trOld s₀.mem)
    (hvb : ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) trOld mapOld) :
    Memory.FramedTriple w s₀ (drainOldDeleteAdvanceProg args) (2 * cTabWhp fl.c + 20)
      ((fl.trieL.toBufRt args.oldRole).metaSet ∪ {fl.metaBase + 5}) fun _ t =>
        DrainOldDeleteAdvancePost fl w args.oldRole args.dp args.rk trOld s₀ t := by
  have hdp_fit : Fits w (args.dp + 1) :=
    (Nat.succ_le_of_lt (hdp_lt.trans (large_bounds_lt_n_max hr.1.thresh_le).2.2.2.2.2.2.1)).trans_lt
      (hr.1.fits_U.of_le hr.1.N_le_U)
  unfold drainOldDeleteAdvanceProg
  refine Memory.FramedTriple.call (fastBufDeleteProg_framedTriple
    (args := ⟨args.pBase, args.oldRole, args.rk⟩) hwf hr hp hrole hrep hvb) (c₂ := 2)
    Set.subset_union_left fun _ s₁ ⟨hwf₁, hfr₁, hr₁, hrep₁⟩ _ => ?_
  rw [hp]
  refine (((fastWriteMetaProg_framedTriple hr₁ (off := 5) (val := args.dp + 1)
    ⟨by decide, by decide⟩ hdp_fit).wellFormed hwf₁).frame_mono Set.subset_union_right).mono
    le_rfl fun _ t ⟨⟨_, ht, hr₂⟩, hwt⟩ => ?_
  subst ht
  have hw : 0 < fl.w := hr₁.1.w_eq ▸ hr₁.1.io_valid.hw
  refine ⟨hwt, hfr₁, hr₂, BufRt.MemRep.congr hw (fun a ha => ?_) hrep₁, Function.update_self ..⟩
  have ha5 : a ≠ fl.metaBase + 5 := fun h5 => by
    rcases fl.trie_owned_bounds args.oldRole a ha with ⟨_, _⟩ | ⟨_, _⟩ <;>
      first | omega | wram_omega
  exact Function.update_of_ne ha5 ..

/-- Parameter-free `RealizesBounded .exact` certificate for `drainOldDeleteAdvanceProg`. -/
theorem realizesBounded_drainOldDeleteAdvance :
    RealizesBounded .exact drainOldDeleteAdvanceProg
      (WordEncoding.encode (α := DrainOldDeleteAdvanceInput)) (WordEncoding.encode (α := Unit))
      DrainOldDeleteAdvancePre (fun _ _ => 0) := by
  unfold drainOldDeleteAdvanceProg
  realize [realizesBounded_fastBufDelete, realizesBounded_fastWriteMeta]
  all_goals
    rcases d with ⟨pBase, oldRole, dp, rk⟩
    obtain ⟨fl, trOld, mapOld, rfl, hr, hrole, hdp_lt, hrep, hvb⟩ := h
    have hq_lt := (large_bounds_lt_n_max hr.1.thresh_le).2.2.2.2.2.2.1
    first
    | exact hr.1.fits_of_lt_2048 (by decide)
    | exact (Nat.succ_le_of_lt (hdp_lt.trans hq_lt)).trans_lt (hr.1.fits_U.of_le hr.1.N_le_U)
    | exact ⟨fl, trOld, mapOld, rfl, hr, hrep, hvb⟩
    | (obtain ⟨_, _, -, hs₁, -, -, _, _, hr₁, -⟩ :=
         (fastBufDeleteProg_framedTriple (args := ⟨fl.pBase, oldRole, rk⟩)
           hmem hr rfl hrole hrep hvb).exists_eq
       exact hs₁ ▸ ⟨fl, rfl, hr₁⟩)

/-- Cross-region preservation facts across `drainOldDeleteAdvanceProg`'s write frame. -/
structure DrainOldDeleteFrame (fl : FastEpochLayout) (bp : BlockPoolState)
    (curRole dp : ℕ) (curTr : BufTrie) (m₀ m₁ : ℕ → ℕ) : Prop where
  /-- Block-pool metadata representation is preserved. -/
  bp_rep : BlockPoolRep fl.mp bp m₁
  /-- Active `BufCur` trie representation is preserved. -/
  cur_memRep : (fl.trieL.toBufRt curRole).MemRep curTr m₁
  /-- Every bucket B+-tree slice representation `(b', role')` is preserved. -/
  bt_pres : ∀ b' < numBucketsWhp fl.N, ∀ role' < 3, ∀ sl₂,
    (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ m₀ →
    (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ m₁
  /-- Extracted epoch metadata changes only at `drainPos := dp + 1`. -/
  meta_eq : extractFastMeta fl m₁ = { extractFastMeta fl m₀ with drainPos := dp + 1 }

/-- Frame bridge for `drainOldDeleteAdvanceProg`: preserves pool, `BufCur`, and B+-trees. -/
theorem drainOldDeleteAdvance_frame {fl : FastEpochLayout} {w oldRole curRole dp : ℕ}
    {bp : BlockPoolState} {curTr : BufTrie} {s t : Memory.State} (hv : fl.Valid w s.frontier)
    (hcv : bp.CoreValid) (hrole : oldRole < 2) (hcur : curRole < 2) (hne : curRole ≠ oldRole)
    (hmod : Memory.Modifies ((fl.trieL.toBufRt oldRole).metaSet ∪ {fl.metaBase + 5}) s t)
    (ht5 : t.mem (fl.metaBase + 5) = dp + 1) (hbp_s : BlockPoolRep fl.mp bp s.mem)
    (hcur_rep : (fl.trieL.toBufRt curRole).MemRep curTr s.mem) :
    DrainOldDeleteFrame fl bp curRole dp curTr s.mem t.mem := by
  have hw : 0 < fl.w := hv.w_eq ▸ hv.io_valid.hw
  have hm := offEpochEnd_eq_epochMetaWordsWhp (w := fl.w) hv.thresh_le ▸ hv.meta_frontier
  have hout (a : ℕ) (hfr : a < s.frontier) (h1 : a < fl.metaBase + offTrieChild fl.c fl.w fl.N 0 ∨
      fl.metaBase + offPageDir fl.c fl.w fl.N ≤ a) (ha5 : a ≠ fl.metaBase + 5) :
      t.mem a = s.mem a :=
    hmod.2 a hfr fun h => h.elim (fun ha => by
      simp only [BufRt.metaSet, BufRt.seg, BufRt.metaEntries, EpochTrieLayout.toBufRt,
        FastEpochLayout.trieL, epochTrieLayout, Set.mem_Ico] at ha
      split_ifs at ha <;> wram_omega) (fun h5 => ha5 (Set.mem_singleton_iff.mp h5))
  have hbm : BktSlotsPres fl 16 s.mem t.mem := fun slot hslot _ => readPacked_congr hw (fun a ha =>
    hout a (lt_of_lt_of_le ha.2 (by wram_omega)) (.inl (by wram_omega)) (by wram_omega)) hslot
  have hsc (k : ℕ) (hk : k < 32) (hk5 : k ≠ 5) :
      t.mem (fl.metaBase + k) = s.mem (fl.metaBase + k) :=
    hout _ (lt_of_lt_of_le (by omega) (meta_add_le_frontier hv (by omega : 32 ≤ 36)).1)
      (.inl (by wram_omega)) (by omega)
  refine ⟨BlockPoolRep.congr_mem hv.mp_valid hcv hbp_s fun a ha => by
      rcases hv.mp_footprint_bounds ha with ⟨_, _⟩ | ⟨_, _⟩ <;>
        exact hout a (lt_of_lt_of_le (by wram_omega) hm) (.inl (by wram_omega))
          (by first | omega | wram_omega),
    BufRt.MemRep.congr hw (fun a ha => hmod.2 a (trie_owned_lt_frontier hv ha) fun h =>
      h.elim (fun h' => Set.disjoint_left.mp (EpochTrieLayout.toBufRt_disjoint hv.trie_valid hcur
        hrole hne) ha (.inl (.inr h'))) fun h5 => by
        rw [Set.mem_singleton_iff] at h5
        rcases fl.trie_owned_bounds curRole a ha with ⟨_, _⟩ | ⟨_, _⟩ <;>
          first | omega | wram_omega) hcur_rep,
    fun b' hb' r' hr' sl₂ hrep₂ => BTreeSliceRef.MemRep.congr (hv.bt_valid.toSliceRefValid hb'
      hr').w_pos hrep₂ (fun a ha => by
        rcases shadow_owned_mem_bounds hv (.inl ha) with h1 | h2 <;>
          exact hout a (lt_of_lt_of_le (by wram_omega) hm) (.inl (by wram_omega)) (by wram_omega))
      (hv.bt_valid.toSliceRefValid hb' hr').hhdrIdx
      (hv.bt_valid.toSliceRefValid hb' hr').hnodeRange, ?_⟩
  unfold extractFastMeta
  rw [← ht5]
  dsimp only
  congr 1
  all_goals first
    | exact hsc _ (by decide) (by decide)
    | (refine funext fun x => ite_congr rfl (fun hx => hbm _ ?_ (Nat.mod_lt _ (by decide)))
         (fun _ => rfl)
       omega)

/-! ## Section 2: Active B+-Tree Insertion and Shadow Maintenance (`drainOldBTreeShadowProg`) -/

/-- Six-word arguments `(pBase, b, cRole, cIns, fp, loc)` for `drainOldBTreeShadowProg`. -/
structure DrainOldBTreeShadowInput where
  /-- Base word address of the 64-word static epoch parameter block. -/
  pBase : ℕ
  /-- Target bucket index `b < numBucketsWhp N`. -/
  b : ℕ
  /-- Active B+-tree role index `curRole b < 3`. -/
  cRole : ℕ
  /-- Pre-insertion active insertion counter `cIns < N`. -/
  cIns : ℕ
  /-- Salted B+-tree fingerprint `fp < 2 ^ fpBitsWhp N` for bucket `b`. -/
  fp : ℕ
  /-- Bucket-local slot index `loc < 2 ^ valLaneBitsWhp N`. -/
  loc : ℕ
  deriving DecidableEq

/-- Faithful 6-word register encoding of `DrainOldBTreeShadowInput`. -/
word_enc_structure encDrainOldBTreeShadowInput : DrainOldBTreeShadowInput where
  pBase : wordWords, b : wordWords, cRole : wordWords, cIns : wordWords,
  fp : wordWords, loc : wordWords

instance : WordEncoding DrainOldBTreeShadowInput := ⟨6, encDrainOldBTreeShadowInput⟩

/-- Parameter-free Word-RAM safety precondition for `drainOldBTreeShadowProg`. -/
@[expose] def DrainOldBTreeShadowPre (w : ℕ) (args : DrainOldBTreeShadowInput) (s : Memory.State) :
    Prop :=
  ∃ (fl : FastEpochLayout) (insCount : ℕ) (sl : BTreeSlice) (mapB : ℕ → Option ℕ),
    let fm := extractFastMeta fl s.mem
    fl.pBase = args.pBase ∧ FastLayoutReady w fl s ∧ args.b < numBucketsWhp fl.N ∧
    fm.curRole args.b = args.cRole ∧ args.cRole < 3 ∧ args.cIns < fl.N ∧
    insCount ≤ 8 * slabScale fl.N ^ 12 ∧
    (fl.btL.toSliceRef args.b args.cRole).MemRep fl.btL.nSlice sl s.mem ∧
    ValidWhpSlice fl.N insCount sl mapB ∧
    args.fp < 2 ^ fpBitsWhp fl.N ∧ args.loc < 2 ^ valLaneBitsWhp fl.N ∧
    (fm.shadowCode args.b ≠ 0 → args.loc < fl.N → args.loc + 1 < fm.shadowCode args.b →
      ∃ (slSh : BTreeSlice) (shMap : ℕ → Option ℕ), fm.shadowIns args.b ≤ 8 * slabScale fl.N ^ 12 ∧
        (fl.btL.toSliceRef args.b (shadowRoleOf args.cRole)).MemRep fl.btL.nSlice slSh s.mem ∧
        ValidWhpSlice fl.N (fm.shadowIns args.b) slSh shMap)

/-- Combined metadata and shadow-slice postcondition of `drainOldBTreeShadowProg` on bucket `b`. -/
@[expose] def DrainShadowPost (fl : FastEpochLayout) (b cIns fp loc : ℕ) (slSh : BTreeSlice)
    (shMap : ℕ → Option ℕ) (m₀ m₃ : ℕ → ℕ) : Prop :=
  let fm := extractFastMeta fl m₀
  let shRole := shadowRoleOf (fm.curRole b)
  if fm.shadowCode b = 0 then
    if 6 * slabScale fl.N ^ 12 ≤ cIns + 1 then
      extractFastMeta fl m₃ =
        { fm with
          curIns := Function.update fm.curIns b (cIns + 1)
          shadowIns := Function.update fm.shadowIns b 0
          shadowCode := Function.update fm.shadowCode b 1 } ∧
      (fl.btL.toSliceRef b shRole).MemRep fl.btL.nSlice zeroBTreeSlice m₃ ∧
      ValidWhpSlice fl.N 0 zeroBTreeSlice (fun _ => none)
    else extractFastMeta fl m₃ = { fm with curIns := Function.update fm.curIns b (cIns + 1) }
  else
    if loc < fl.N ∧ loc + 1 < fm.shadowCode b then
      let slSh' := btreeInsert (fpBitsWhp fl.N) (valLaneBitsWhp fl.N) (tMinWhp fl.N) slSh fp loc
      extractFastMeta fl m₃ =
        { fm with
          curIns := Function.update fm.curIns b (cIns + 1)
          shadowIns := Function.update fm.shadowIns b (fm.shadowIns b + 1) } ∧
      (fl.btL.toSliceRef b shRole).MemRep fl.btL.nSlice slSh' m₃ ∧
      ValidWhpSlice fl.N (fm.shadowIns b + 1) slSh' (Function.update shMap fp (some loc))
    else extractFastMeta fl m₃ = { fm with curIns := Function.update fm.curIns b (cIns + 1) }

/-- Work-budget slack on bucket `b` for one drained insert when `shadowCode b ≠ 0`. -/
@[expose] def DrainShadowSlack (fl : FastEpochLayout) (bp : BlockPoolState) (b : ℕ) (m : ℕ → ℕ) :
    Prop :=
  let fm := extractFastMeta fl m
  fm.shadowCode b ≠ 0 →
    4 * fm.shadowIns b + 5 * (bp.bktCount b - (fm.shadowCode b - 1)) + 4 ≤
      20 * slabScale fl.N ^ 12 ∧
    8 * (fm.curIns b - 6 * slabScale fl.N ^ 12) + (bp.bktCount b - (fm.shadowCode b - 1)) + 8 ≤
      4 * slabScale fl.N ^ 12

/-- Shadow-slice refinement predicate on bucket `b` when `shadowCode b ≠ 0`. -/
@[expose] def DrainShadowRef (fl : FastEpochLayout) (b : ℕ) (mapBTree : ℕ → ℕ → Option ℕ)
    (slSh : BTreeSlice) (shMap : ℕ → Option ℕ) (m : ℕ → ℕ) : Prop :=
  let fm := extractFastMeta fl m
  fm.shadowCode b ≠ 0 →
    (fl.btL.toSliceRef b (shadowRoleOf (fm.curRole b))).MemRep fl.btL.nSlice slSh m ∧
    ValidWhpSlice fl.N (fm.shadowIns b) slSh shMap ∧
    ∀ fp', shMap fp' =
      match mapBTree b fp' with
      | some l => if l < fm.shadowCode b - 1 then some l else none
      | none => none

/-- Postcondition of `drainOldBTreeShadowProg` on active/shadow B+-trees and bucket metadata. -/
structure DrainOldBTreeShadowPost (fl : FastEpochLayout) (w b cRole cIns insCount fp loc : ℕ)
    (sl : BTreeSlice) (mapB : ℕ → Option ℕ) (slSh : BTreeSlice) (shMap : ℕ → Option ℕ)
    (s₀ s₃ : Memory.State) : Prop where
  /-- Output memory state remains word-RAM well-formed at width `w`. -/
  wellFormed : Memory.WellFormed w s₃
  /-- Memory frontier is unchanged. -/
  frontier_eq : s₃.frontier = s₀.frontier
  /-- Epoch layout remains ready at `fl.pBase`. -/
  ready : FastLayoutReady w fl s₃
  /-- Active B+-tree slice `(b, cRole)` reflects insertion of `(fp, loc)`. -/
  cur_memRep : (fl.btL.toSliceRef b cRole).MemRep fl.btL.nSlice
    (btreeInsert (fpBitsWhp fl.N) (valLaneBitsWhp fl.N) (tMinWhp fl.N) sl fp loc) s₃.mem
  /-- Active slice models `Function.update mapB fp (some loc)` with `insCount + 1` insertions. -/
  cur_valid : ValidWhpSlice fl.N (insCount + 1)
    (btreeInsert (fpBitsWhp fl.N) (valLaneBitsWhp fl.N) (tMinWhp fl.N) sl fp loc)
    (Function.update mapB fp (some loc))
  /-- Lower bucket metadata slots `0..5` are preserved. -/
  bktSlots : BktSlotsPres fl 6 s₀.mem s₃.mem
  /-- All B+-tree slices in buckets `b' ≠ b` are preserved. -/
  bt_other_b : ∀ b' < numBucketsWhp fl.N, b' ≠ b → ∀ r' < 3, ∀ sl₂,
    (fl.btL.toSliceRef b' r').MemRep fl.btL.nSlice sl₂ s₀.mem →
    (fl.btL.toSliceRef b' r').MemRep fl.btL.nSlice sl₂ s₃.mem
  /-- Shadow slice at `(b, shadowRoleOf cRole)` is unchanged when shadow insertion does not run. -/
  bt_sh_keep : ∀ sl₂,
    (fl.btL.toSliceRef b (shadowRoleOf cRole)).MemRep fl.btL.nSlice sl₂ s₀.mem →
    (extractFastMeta fl s₀.mem).shadowCode b ≠ 0 →
    ¬(loc < fl.N ∧ loc + 1 < (extractFastMeta fl s₀.mem).shadowCode b) →
    (fl.btL.toSliceRef b (shadowRoleOf cRole)).MemRep fl.btL.nSlice sl₂ s₃.mem
  /-- Combined `curIns` increment and shadow-maintenance postcondition. -/
  shadow : DrainShadowPost fl b cIns fp loc slSh shMap s₀.mem s₃.mem

/-- Insert `(fp, loc)` into `BTree(b, cRole)`, increment `curIns`, and maintain shadow. -/
@[irreducible] def drainOldBTreeShadowProg : DrainOldBTreeShadowInput → Memory.Prog Unit
  | args => do
    fastBTreeInsertProg ⟨args.pBase, args.b, args.cRole, args.fp, args.loc⟩
    fastWriteBktLaneProg ⟨args.pBase, args.b, 13, args.cIns + 1⟩
    drainOldShadowMaintProg ⟨args.pBase, args.b, args.fp, args.loc, args.cIns + 1⟩

private theorem drainInsert_cur_step {fl : FastEpochLayout} {w b cRole cIns insCount fp loc : ℕ}
    {sl : BTreeSlice} {mapB : ℕ → Option ℕ} {s₀ : Memory.State} (hwf : Memory.WellFormed w s₀)
    (hr : FastLayoutReady w fl s₀) (hb : b < numBucketsWhp fl.N) (hcRole_lt : cRole < 3)
    (hins_le : insCount ≤ 8 * slabScale fl.N ^ 12) (hcIns_lt : cIns < fl.N)
    (hrep_cur : (fl.btL.toSliceRef b cRole).MemRep fl.btL.nSlice sl s₀.mem)
    (hv_cur : ValidWhpSlice fl.N insCount sl mapB) (hfp_lt : fp < 2 ^ fpBitsWhp fl.N)
    (hloc_val : loc < 2 ^ valLaneBitsWhp fl.N) :
    let fm := extractFastMeta fl s₀.mem
    let sl' := btreeInsert (fpBitsWhp fl.N) (valLaneBitsWhp fl.N) (tMinWhp fl.N) sl fp loc
    Memory.FramedTriple w s₀
      (do fastBTreeInsertProg ⟨fl.pBase, b, cRole, fp, loc⟩
          fastWriteBktLaneProg ⟨fl.pBase, b, 13, cIns + 1⟩) 2451
      ((fl.btL.toSliceRef b cRole).ownedSet fl.btL.toPoolBounds ∪ fl.mp.bktMetaReg) fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ FastLayoutReady w fl t ∧
        BktSlotsPres fl 6 s₀.mem t.mem ∧ BtOtherPres fl b cRole s₀.mem t.mem ∧
        (fl.btL.toSliceRef b cRole).MemRep fl.btL.nSlice sl' t.mem ∧
        ValidWhpSlice fl.N (insCount + 1) sl' (Function.update mapB fp (some loc)) ∧
        extractFastMeta fl t.mem =
          { fm with curIns := Function.update fm.curIns b (cIns + 1) } := by
  dsimp only
  refine Memory.FramedTriple.call (fastBTreeInsertProg_framedTriple
    (args := ⟨fl.pBase, b, cRole, fp, loc⟩) hwf hr rfl hb hcRole_lt hins_le hrep_cur hv_cur
    hfp_lt hloc_val) (c₂ := 10) Set.subset_union_left
    fun _ s₁ ⟨hwf₁, hfr₁, hr₁, hrep₁, hv₁, hbt₁, hsl₁⟩ hmod₁ => ?_
  have hfm₁ := extractFastMeta_congr_bt (hfr₁.symm ▸ hr₁.1) hcRole_lt hmod₁ hsl₁
  refine ((writeBktLane_step hr₁ hwf₁ hb (lane := 13) (val := cIns + 1)
    (.inr ⟨by decide, by decide⟩) (Nat.succ_le_of_lt hcIns_lt)).frame_mono
    Set.subset_union_right).mono le_rfl fun _ t ⟨hwf₂, hfr₂, hr₂, hsl₂, hbt₂, hfm₂⟩ => ?_
  simp only [setBktLaneMeta, Nat.reduceEqDiff, ↓reduceIte, hfm₁] at hfm₂
  dsimp only at hsl₁ ⊢
  exact ⟨hwf₂, hfr₂.trans hfr₁, hr₂,
    fun slot hs hm => (hsl₂ slot hs (by omega)).trans (hsl₁ slot hs (by omega) (by omega)),
    fun b' hb' r' hr' hne sl₂ hp => hbt₂ b' hb' r' hr' sl₂ (hbt₁ b' hb' r' hr' hne sl₂ hp),
    hbt₂ b hb cRole hcRole_lt _ hrep₁, hv₁, hfm₂⟩

/-- Exact `Memory.FramedTriple` specification for `drainOldBTreeShadowProg` (`cost ≤ 4924`). -/
theorem drainOldBTreeShadowProg_framedTriple {fl : FastEpochLayout} {w insCount : ℕ}
    {args : DrainOldBTreeShadowInput} {sl : BTreeSlice} {mapB : ℕ → Option ℕ}
    {slSh : BTreeSlice} {shMap : ℕ → Option ℕ} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hr : FastLayoutReady w fl s₀)
    (hp : args.pBase = fl.pBase) (hb : args.b < numBucketsWhp fl.N)
    (hcRole_eq : (extractFastMeta fl s₀.mem).curRole args.b = args.cRole)
    (hcRole_lt : args.cRole < 3) (hins_le : insCount ≤ 8 * slabScale fl.N ^ 12)
    (hcIns_lt : args.cIns < fl.N)
    (hrep_cur : (fl.btL.toSliceRef args.b args.cRole).MemRep fl.btL.nSlice sl s₀.mem)
    (hv_cur : ValidWhpSlice fl.N insCount sl mapB) (hfp_lt : args.fp < 2 ^ fpBitsWhp fl.N)
    (hloc_val : args.loc < 2 ^ valLaneBitsWhp fl.N)
    (hsh_pre : (extractFastMeta fl s₀.mem).shadowCode args.b ≠ 0 → args.loc < fl.N →
      args.loc + 1 < (extractFastMeta fl s₀.mem).shadowCode args.b →
      (extractFastMeta fl s₀.mem).shadowIns args.b ≤ 8 * slabScale fl.N ^ 12 ∧
      (fl.btL.toSliceRef args.b (shadowRoleOf args.cRole)).MemRep fl.btL.nSlice slSh s₀.mem ∧
      ValidWhpSlice fl.N ((extractFastMeta fl s₀.mem).shadowIns args.b) slSh shMap) :
    let S₁ := (fl.btL.toSliceRef args.b args.cRole).ownedSet fl.btL.toPoolBounds ∪
      (fl.btL.toSliceRef args.b (shadowRoleOf args.cRole)).ownedSet fl.btL.toPoolBounds ∪
      fl.mp.bktMetaReg
    Memory.FramedTriple w s₀ (drainOldBTreeShadowProg args) 4924 S₁ fun _ s₃ =>
      DrainOldBTreeShadowPost fl w args.b args.cRole args.cIns insCount args.fp args.loc
        sl mapB slSh shMap s₀ s₃ := by
  dsimp only
  set fm := extractFastMeta fl s₀.mem
  set shRole := shadowRoleOf args.cRole
  have hsh_ne : shRole ≠ args.cRole := (shadowRoleOf_lt_and_ne args.cRole).2
  unfold drainOldBTreeShadowProg
  dsimp only
  rw [hp, ← bind_assoc]
  refine Memory.FramedTriple.call (drainInsert_cur_step hwf hr hb hcRole_lt hins_le hcIns_lt
    hrep_cur hv_cur hfp_lt hloc_val) (c₂ := 2473) (fun _ h => h.elim (.inl ∘ .inl) .inr)
    fun _ s₂ ⟨hwf₂, hfr₂, hr₂, hsl₂, hbt₂, hrep₂, hv₂, hfm₂⟩ _ => ?_
  have hshR₂ : shadowRoleOf ((extractFastMeta fl s₂.mem).curRole args.b) = shRole :=
    hfm₂ ▸ hcRole_eq ▸ rfl
  have hsh := drainOldShadowMaintProg_framedTriple
    (args := ⟨fl.pBase, args.b, args.fp, args.loc, args.cIns + 1⟩) (slSh := slSh) (shMap := shMap)
    hwf₂ hr₂ rfl hb fun hsc hl1 hl2 => by
      rw [hfm₂] at hsc hl2 ⊢
      dsimp only at hsc hl1 hl2 ⊢
      rw [show (extractFastMeta fl s₀.mem).curRole args.b = args.cRole from hcRole_eq]
      obtain ⟨h1, h2, h3⟩ := hsh_pre hsc hl1 hl2
      exact ⟨h1, hbt₂ args.b hb shRole (shadowRoleOf_lt_and_ne args.cRole).1 (.inr hsh_ne) slSh h2,
        h3, hfp_lt, hloc_val⟩
  rw [← bind_pure (drainOldShadowMaintProg _)]
  refine Memory.FramedTriple.call hsh (c₂ := 0) (fun _ h => (hshR₂ ▸ h).elim (.inl ∘ .inr) .inr)
    fun _ s₃ ⟨hwf₃, hfr₃, hr₃, hsl₃, hbt₃, hsh_post⟩ _ => ?_
  rw [hshR₂] at hbt₃ hsh_post
  rw [hfm₂] at hsh_post
  refine Memory.FramedTriple.pure ⟨hwf₃, hfr₃.trans hfr₂, hr₃,
    hbt₃ args.b hb args.cRole hcRole_lt (.inr hsh_ne.symm) _ hrep₂, hv₂,
    fun slot hs hm => (hsl₃ slot hs hm).trans (hsl₂ slot hs hm),
    fun b' hb' hne r' hr' sl₂ hp' =>
      hbt₃ b' hb' r' hr' (.inl hne) sl₂ (hbt₂ b' hb' r' hr' (.inl hne) sl₂ hp'),
    fun sl₂ hrep₂' hsc hnls => ((ite_eq_right hnls).mp ((ite_eq_right hsc).mp hsh_post)) ▸
      hbt₂ args.b hb shRole (shadowRoleOf_lt_and_ne args.cRole).1 (.inr hsh_ne) sl₂ hrep₂', ?_⟩
  dsimp only [DrainShadowPost]
  by_cases hsc0 : fm.shadowCode args.b = 0
  · rw [ite_eq_left hsc0] at hsh_post ⊢
    by_cases hthr : 6 * slabScale fl.N ^ 12 ≤ args.cIns + 1
    · rw [ite_eq_left hthr] at hsh_post ⊢
      exact ⟨hsh_post.1, hcRole_eq.symm ▸ hsh_post.2.1, hsh_post.2.2⟩
    · exact (ite_eq_right hthr).mpr (((ite_eq_right hthr).mp hsh_post).symm ▸ hfm₂)
  · rw [ite_eq_right hsc0] at hsh_post ⊢
    by_cases hls : args.loc < fl.N ∧ args.loc + 1 < fm.shadowCode args.b
    · rw [ite_eq_left hls] at hsh_post ⊢
      exact ⟨hsh_post.1, hcRole_eq.symm ▸ hsh_post.2.1, hsh_post.2.2⟩
    · exact (ite_eq_right hls).mpr (((ite_eq_right hls).mp hsh_post).symm ▸ hfm₂)

/-- Parameter-free `RealizesBounded .exact` certificate for `drainOldBTreeShadowProg`. -/
theorem realizesBounded_drainOldBTreeShadow :
    RealizesBounded .exact drainOldBTreeShadowProg
      (WordEncoding.encode (α := DrainOldBTreeShadowInput)) (WordEncoding.encode (α := Unit))
      DrainOldBTreeShadowPre (fun _ _ => 0) := by
  unfold drainOldBTreeShadowProg
  realize [realizesBounded_fastBTreeInsert, realizesBounded_fastWriteBktLane,
    realizesBounded_drainOldShadowMaint]
  all_goals
    rcases d with ⟨pBase, b, cRole, cIns, fp, loc⟩
    obtain ⟨fl, insCount, sl, mapB, rfl, hr, hb, hcRole_eq, hcRole_lt, hcIns_lt, hins_le,
      hrep_cur, hv_cur, hfp_lt, hloc_val, hsh_pre⟩ := h
    dsimp only at *
    first
    | fits | exact hr.1.fits_of_lt_2048 (by decide)
    | exact (Nat.succ_le_of_lt hcIns_lt).trans_lt (hr.1.fits_U.of_le hr.1.N_le_U)
    | exact ⟨fl, insCount, sl, mapB, rfl, hr, hb, hcRole_lt, hins_le, hrep_cur, hv_cur,
        hfp_lt, hloc_val⟩
    | (obtain ⟨_, s₁, -, hs₁, -, -, _, _, hr₁, -⟩ := (fastBTreeInsertProg_framedTriple
         (args := ⟨fl.pBase, b, cRole, fp, loc⟩) hmem hr rfl hb hcRole_lt hins_le hrep_cur
         hv_cur hfp_lt hloc_val).exists_eq
       first
       | exact hs₁ ▸ ⟨fl, rfl, hr₁⟩
       | (obtain ⟨_, s₂, -, hs₂, _, -, _, _, hr₂, _, hbt₂, _, _, hfm₂⟩ :=
            (drainInsert_cur_step hmem hr hb hcRole_lt hins_le hcIns_lt hrep_cur hv_cur
              hfp_lt hloc_val).exists_eq
          rw [(Memory.spec 0).clientState_bind, hs₁] at hs₂
          rw [hs₁, hs₂]
          refine ⟨fl, rfl, hr₂, hb, fun hsc hl1 hl2 => ?_⟩
          rw [hfm₂] at hsc hl2 ⊢
          dsimp only at hsc hl1 hl2 ⊢
          rw [hcRole_eq]
          obtain ⟨slSh, shMap, h1, h2, h3⟩ := hsh_pre hsc hl1 hl2
          exact ⟨slSh, shMap, h1, hbt₂ b hb _ (shadowRoleOf_lt_and_ne cRole).1
            (.inr (shadowRoleOf_lt_and_ne cRole).2) slSh h2, h3, hfp_lt, hloc_val⟩))

/-! ## Section 3: Modular `FastEpochInvGen` Transition Lemmas -/

/-- Write frame of `drainOldInsertNoCollProg` for `(oldRole, b, cRole)`. -/
@[expose] def drainOldInsertFrame (fl : FastEpochLayout) (oldRole b cRole : ℕ) : Set ℕ :=
  (fl.btL.toSliceRef b cRole).ownedSet fl.btL.toPoolBounds ∪
  (fl.btL.toSliceRef b (shadowRoleOf cRole)).ownedSet fl.btL.toPoolBounds ∪
  fl.mp.bktMetaReg ∪ (fl.trieL.toBufRt oldRole).metaSet ∪ {fl.metaBase + 5}

/-- Active `BufOld` slot context extracted at `drainPos` when `subStep < qEpochWhp fl.N / 2`. -/
structure DrainOldSlotCtx (fl : FastEpochLayout) (bp : BlockPoolState) (b loc rk : ℕ)
    (oldTr : BufTrie) (mapCur mapOld : ℕ → Option (ℕ × ℕ)) (m : ℕ → ℕ) : Prop where
  /-- `BufOld` satisfies `ValidBufTrie`. -/
  valid_old : ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) oldTr mapOld
  /-- `BufOld` item allocation is at most `qEpochWhp fl.N`. -/
  itemAlloc_le : oldTr.itemAlloc ≤ qEpochWhp fl.N
  /-- `BufOld` node allocation is at most `1 + cTabWhp fl.c * qEpochWhp fl.N`. -/
  nodeAlloc_le : oldTr.nodeAlloc ≤ 1 + cTabWhp fl.c * qEpochWhp fl.N
  /-- Current `drainPos` is strictly below `oldTr.itemAlloc`. -/
  dp_lt_ia : (extractFastMeta fl m).drainPos < oldTr.itemAlloc
  /-- All `BufOld` slots before `drainPos` are already cleared. -/
  scan_old : ∀ id < min (extractFastMeta fl m).drainPos oldTr.itemAlloc,
    bufCheckSlot oldTr id = none
  /-- Trie walk for `rk` reaches `oldTr.itemLeaf drainPos`. -/
  walk_dp : bufWalk (bCharWhp fl.N) oldTr.trieChild rk (cTabWhp fl.c) 0 0 =
    some (oldTr.itemLeaf (extractFastMeta fl m).drainPos)
  /-- Reduced key `rk` fits in `cTabWhp fl.c * bCharWhp fl.N` bits. -/
  rk_lt : rk < 2 ^ (cTabWhp fl.c * bCharWhp fl.N)
  /-- Active key `rk` is absent from `BufCur`. -/
  cur_none : mapCur rk = none
  /-- Active key `rk` maps to `(b, loc)` in `BufOld`. -/
  old_some : mapOld rk = some (b, loc)
  /-- Target bucket index `b` is strictly below `numBucketsWhp fl.N`. -/
  b_lt : b < numBucketsWhp fl.N
  /-- Target slot `loc` is strictly below `bp.bktCount b`. -/
  loc_lt : loc < bp.bktCount b
  /-- Target slot `loc` is strictly below `fl.N`. -/
  loc_lt_N : loc < fl.N
  /-- Target slot `loc` fits in the B+-tree value lane. -/
  loc_val_lt : loc < 2 ^ valLaneBitsWhp fl.N
  /-- Active insertion count `curIns b` is strictly below `8 * slabScale fl.N ^ 12`. -/
  curIns_lt_8L : (extractFastMeta fl m).curIns b < 8 * slabScale fl.N ^ 12
  /-- Active insertion count `curIns b` is strictly below `fl.N`. -/
  curIns_lt_N : (extractFastMeta fl m).curIns b < fl.N

section DrainInsertInvCtx

variable {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState} {w slack b loc : ℕ}
  {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
  {s_abs : Fin fl.U → Option (Fin fl.V)} {curTr oldTr : BufTrie}
  {mapCur mapOld : ℕ → Option (ℕ × ℕ)} {mapBTree : ℕ → ℕ → Option ℕ} {s s₀ s₃ t : Memory.State}

/-- Metadata transition from `DrainShadowPost` followed by `drainPos := dp + 1`. -/
theorem DrainShadowPost.meta_core {cIns fp dp : ℕ} {slSh : BTreeSlice} {shMap : ℕ → Option ℕ}
    (hfm_t : extractFastMeta fl t.mem = { extractFastMeta fl s₃.mem with drainPos := dp + 1 })
    (hsh_post : DrainShadowPost fl b cIns fp loc slSh shMap s₀.mem s₃.mem) :
    let fm := extractFastMeta fl s₀.mem
    let fm' := extractFastMeta fl t.mem
    fm'.curBufRole = fm.curBufRole ∧ fm'.subStep = fm.subStep ∧ fm'.drainPos = dp + 1 ∧
    fm'.tryAct = fm.tryAct ∧ fm'.bktSalt = fm.bktSalt ∧ fm'.curRole = fm.curRole ∧
    fm'.curIns = Function.update fm.curIns b (cIns + 1) ∧
    (∀ b' ≠ b, fm'.shadowIns b' = fm.shadowIns b' ∧ fm'.shadowCode b' = fm.shadowCode b') ∧
    (if fm.shadowCode b = 0 then
      if 6 * slabScale fl.N ^ 12 ≤ cIns + 1 then fm'.shadowCode b = 1 else fm'.shadowCode b = 0
    else fm'.shadowCode b = fm.shadowCode b) := by
  dsimp only [DrainShadowPost] at hsh_post
  rw [hfm_t]
  dsimp only
  by_cases hsc0 : (extractFastMeta fl s₀.mem).shadowCode b = 0
  · rw [ite_eq_left hsc0] at hsh_post ⊢
    by_cases hthr : 6 * slabScale fl.N ^ 12 ≤ cIns + 1
    · rw [ite_eq_left hthr] at hsh_post ⊢
      rw [hsh_post.1]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        fun _ hne => ⟨Function.update_of_ne hne .., Function.update_of_ne hne ..⟩,
        Function.update_self ..⟩
    · rw [ite_eq_right hthr] at hsh_post ⊢
      rw [hsh_post]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, hsc0⟩
  · rw [ite_eq_right hsc0] at hsh_post ⊢
    by_cases hls : loc < fl.N ∧ loc + 1 < (extractFastMeta fl s₀.mem).shadowCode b
    · rw [ite_eq_left hls] at hsh_post
      rw [hsh_post.1]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        fun _ hne => ⟨Function.update_of_ne hne .., rfl⟩, rfl⟩
    · rw [ite_eq_right hls] at hsh_post
      rw [hsh_post]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩, rfl⟩

/-- Preservation of `FastBucketMetaBounds` across all buckets after `DrainShadowPost`. -/
theorem FastBucketMetaBounds.of_drainOldInsert {fm fm' : FastEpochMeta}
    (hbm : ∀ b' < numBucketsWhp fl.N, FastBucketMetaBounds fm fl.c fl.N b')
    (hcr : fm'.curRole = fm.curRole) (hbs : fm'.bktSalt = fm.bktSalt)
    (hci : fm'.curIns = Function.update fm.curIns b (fm.curIns b + 1)) (hta0 : fm.tryAct = 0)
    (hne : ∀ b' ≠ b, fm'.shadowCode b' = fm.shadowCode b')
    (hsc_b : if fm.shadowCode b = 0 then
        if 6 * slabScale fl.N ^ 12 ≤ fm.curIns b + 1 then fm'.shadowCode b = 1
        else fm'.shadowCode b = 0
      else fm'.shadowCode b = fm.shadowCode b)
    (hci_lt_8L : fm.curIns b < 8 * slabScale fl.N ^ 12) :
    ∀ b' < numBucketsWhp fl.N, FastBucketMetaBounds fm' fl.c fl.N b' := by
  intro b' hb'
  refine ⟨hbs ▸ (hbm b' hb').bktSalt_lt, hcr ▸ (hbm b' hb').curRole_lt, ?_, fun hsc0 _ => ?_⟩
  · by_cases hbb : b' = b
    · rw [hbb, hci, Function.update_self]
      omega
    · exact (hci ▸ Function.update_of_ne hbb ..).symm ▸ (hbm b' hb').curIns_le
  · by_cases hbb : b' = b
    · subst hbb
      rw [hci, Function.update_self]
      by_cases hsc_old : fm.shadowCode b' = 0
      · rw [ite_eq_left hsc_old] at hsc_b
        by_cases hthr : 6 * slabScale fl.N ^ 12 ≤ fm.curIns b' + 1
        · exact nomatch hsc0.symm.trans ((ite_eq_left hthr).mp hsc_b)
        · exact Nat.lt_of_not_le hthr
      · exact absurd (hsc0.symm.trans ((ite_eq_right hsc_old).mp hsc_b)).symm hsc_old
    · exact (hci ▸ Function.update_of_ne hbb ..).symm ▸ (hbm b' hb').idle_curIns_lt
        ((hne b' hbb).symm.trans hsc0) (fun ⟨h1, _⟩ => absurd (hta0.symm.trans h1) Nat.zero_ne_one)

/-- Preservation of first-half `BufOld` tier invariants after `bufDelete` and `drainPos + 1`. -/
theorem drainOldInsert_old_tier_preserves {rk : ℕ}
    (hctx : DrainOldSlotCtx fl bp b loc rk oldTr mapCur mapOld s.mem)
    (hold_snd : ∀ rk' b' loc', mapOld rk' = some (b', loc') →
      mapCur rk' = none ∧ b' < numBucketsWhp fl.N ∧ loc' < bp.bktCount b' ∧
      ∃ u' : Fin fl.U, fpReducedKey fl.c fl.U fl.N θ_fp u' = rk' ∧
        fastKeyAt fl bp θ_bkt s.mem b' loc' = u'.val)
    (hdp_eq : (extractFastMeta fl t.mem).drainPos = (extractFastMeta fl s.mem).drainPos + 1)
    (hkey_eq : ∀ b' < numBucketsWhp fl.N, ∀ loc' < bp.bktCount b',
      fastKeyAt fl bp θ_bkt t.mem b' loc' = fastKeyAt fl bp θ_bkt s.mem b' loc') :
    let mapOld' := Function.update mapOld rk none
    let oldTr' := bufDelete (cTabWhp fl.c) (bCharWhp fl.N) oldTr rk
    ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) oldTr' mapOld' ∧
    oldTr'.itemAlloc ≤ qEpochWhp fl.N ∧ oldTr'.nodeAlloc ≤ 1 + cTabWhp fl.c * qEpochWhp fl.N ∧
    (extractFastMeta fl t.mem).drainPos ≤ qEpochWhp fl.N ∧
    (∀ id < min (extractFastMeta fl t.mem).drainPos oldTr'.itemAlloc,
      bufCheckSlot oldTr' id = none) ∧
    (∀ rk' b' loc', mapOld' rk' = some (b', loc') →
      mapCur rk' = none ∧ b' < numBucketsWhp fl.N ∧ loc' < bp.bktCount b' ∧
      ∃ u' : Fin fl.U, fpReducedKey fl.c fl.U fl.N θ_fp u' = rk' ∧
        fastKeyAt fl bp θ_bkt t.mem b' loc' = u'.val) := by
  dsimp only
  have hdel := hctx.valid_old.delete_spec hctx.rk_lt
  have hdp_lt_Q : (extractFastMeta fl s.mem).drainPos < qEpochWhp fl.N :=
    hctx.dp_lt_ia.trans_le hctx.itemAlloc_le
  rw [hdp_eq]
  refine ⟨hdel.1, hdel.2.2.1.symm ▸ hctx.itemAlloc_le, hdel.2.1.symm ▸ hctx.nodeAlloc_le,
    by omega, fun id hid => ?_, fun rk' b' loc' hm => ?_⟩
  · rw [hdel.2.2.1] at hid
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ (lt_of_lt_of_le hid (min_le_left _ _)))
      with rfl | hlt
    · exact bufCheckSlot_bufDelete_self_none hctx.walk_dp
    · exact hdel.2.2.2.2 id (hctx.scan_old id (lt_min hlt (hlt.trans hctx.dp_lt_ia)))
  · by_cases heq : rk' = rk
    · rw [heq, Function.update_self] at hm
      exact nomatch hm
    · obtain ⟨hn', hb', hl', u', hrk', hk'⟩ := hold_snd rk' b' loc'
        ((Function.update_of_ne heq ..).symm.trans hm)
      exact ⟨hn', hb', hl', u', hrk', (hkey_eq b' hb' loc' hl').trans hk'⟩

private theorem drainInsert_bt_sound_old {rk : ℕ}
    {hsalt : ∀ b' < numBucketsWhp fl.N, (extractFastMeta fl s.mem).bktSalt b' < sMaxWhp fl.c fl.N}
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp s.mem hsalt curTr oldTr mapCur mapOld
      mapBTree)
    (hbs : (extractFastMeta fl t.mem).bktSalt = (extractFastMeta fl s.mem).bktSalt)
    (hkey_eq : ∀ b' < numBucketsWhp fl.N, ∀ loc' < bp.bktCount b',
      fastKeyAt fl bp θ_bkt t.mem b' loc' = fastKeyAt fl bp θ_bkt s.mem b' loc')
    {b₀ : ℕ} (hb₀ : b₀ < numBucketsWhp fl.N) {fp₀ loc₀ : ℕ} (hm₀ : mapBTree b₀ fp₀ = some loc₀) :
    loc₀ < bp.bktCount b₀ ∧ ∃ u' : Fin fl.U,
      fpHash fl.c fl.U fl.N θ_fp
        ⟨(extractFastMeta fl t.mem).bktSalt b₀, hbs ▸ hsalt b₀ hb₀⟩ u' = fp₀ ∧
      fastKeyAt fl bp θ_bkt t.mem b₀ loc₀ = u'.val ∧
      (∀ b₁ loc₁, mapCur (fpReducedKey fl.c fl.U fl.N θ_fp u') = some (b₁, loc₁) →
        fastKeyAt fl bp θ_bkt t.mem b₁ loc₁ ≠ u'.val) ∧
      (∀ b₂ loc₂, Function.update mapOld rk none (fpReducedKey fl.c fl.U fl.N θ_fp u') =
        some (b₂, loc₂) → fastKeyAt fl bp θ_bkt t.mem b₂ loc₂ ≠ u'.val) := by
  obtain ⟨hl', u', hfp', hk', hd1, hd2⟩ := (htiers.bt_tier b₀ hb₀).sound fp₀ loc₀ hm₀
  refine ⟨hl', u',
    (congrArg (fpHash fl.c fl.U fl.N θ_fp · u') (Fin.ext (congrFun hbs b₀))).trans hfp',
    (hkey_eq b₀ hb₀ loc₀ hl').trans hk', fun b₁ loc₁ hm₁ => ?_, fun b₂ loc₂ hm₂ => ?_⟩
  · have hcur := htiers.cur_tier.sound _ _ _ hm₁
    exact (hkey_eq b₁ hcur.1 loc₁ hcur.2.1).symm ▸ hd1 b₁ loc₁ hm₁
  · by_cases hrk' : fpReducedKey fl.c fl.U fl.N θ_fp u' = rk
    · rw [hrk', Function.update_self] at hm₂
      exact nomatch hm₂
    · rw [Function.update_of_ne hrk'] at hm₂
      have hh := htiers.old_half
      dsimp only at hh
      split_ifs at hh with hs
      · have ho := hh.2.2.2.2.2 _ _ _ hm₂
        exact (hkey_eq b₂ ho.2.1 loc₂ ho.2.2.1).symm ▸ hd2 b₂ loc₂ hm₂
      · exact nomatch hm₂.symm.trans (congrFun hh.1 _)

/-- B+-tree soundness and cross-tier completeness after moving `(b, loc)` from `BufOld`. -/
theorem fastEpochTiers_of_drainOldInsert_bt {u : Fin fl.U}
    {hsalt : ∀ b' < numBucketsWhp fl.N, (extractFastMeta fl s.mem).bktSalt b' < sMaxWhp fl.c fl.N}
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp s.mem hsalt curTr oldTr mapCur mapOld
      mapBTree)
    (hctx : DrainOldSlotCtx fl bp b loc (fpReducedKey fl.c fl.U fl.N θ_fp u)
      oldTr mapCur mapOld s.mem)
    (hu_key : fastKeyAt fl bp θ_bkt s.mem b loc = u.val)
    (hmb_none : mapBTree b (fpHash fl.c fl.U fl.N θ_fp
      ⟨(extractFastMeta fl s.mem).bktSalt b, hsalt b hctx.b_lt⟩ u) = none)
    (hbs : (extractFastMeta fl t.mem).bktSalt = (extractFastMeta fl s.mem).bktSalt)
    (hcr : (extractFastMeta fl t.mem).curRole = (extractFastMeta fl s.mem).curRole)
    (hci : (extractFastMeta fl t.mem).curIns = Function.update (extractFastMeta fl s.mem).curIns b
      ((extractFastMeta fl s.mem).curIns b + 1))
    (hbt_b : ∃ sl,
      (fl.btL.toSliceRef b ((extractFastMeta fl t.mem).curRole b)).MemRep fl.btL.nSlice sl t.mem ∧
      ValidWhpSlice fl.N ((extractFastMeta fl t.mem).curIns b) sl (Function.update (mapBTree b)
        (fpHash fl.c fl.U fl.N θ_fp ⟨(extractFastMeta fl s.mem).bktSalt b, hsalt b hctx.b_lt⟩ u)
        (some loc)))
    (hbt_ne : ∀ b' < numBucketsWhp fl.N, b' ≠ b → ∀ sl₂,
      (fl.btL.toSliceRef b' ((extractFastMeta fl s.mem).curRole b')).MemRep fl.btL.nSlice sl₂
        s.mem → (fl.btL.toSliceRef b' ((extractFastMeta fl s.mem).curRole b')).MemRep fl.btL.nSlice
          sl₂ t.mem)
    (hkey_eq : ∀ b' < numBucketsWhp fl.N, ∀ loc' < bp.bktCount b',
      fastKeyAt fl bp θ_bkt t.mem b' loc' = fastKeyAt fl bp θ_bkt s.mem b' loc') :
    let fp := fpHash fl.c fl.U fl.N θ_fp ⟨(extractFastMeta fl s.mem).bktSalt b, hsalt b hctx.b_lt⟩ u
    let mapOld' := Function.update mapOld (fpReducedKey fl.c fl.U fl.N θ_fp u) none
    let mapBTree' := Function.update mapBTree b (Function.update (mapBTree b) fp (some loc))
    (∀ (b' : ℕ) (hb' : b' < numBucketsWhp fl.N), FastBTreeSliceInv fl bp θ_bkt θ_fp t.mem mapCur
      mapOld' b' (hbs ▸ hsalt b' hb') (mapBTree' b')) ∧
    (∀ (b' : ℕ) (hb' : b' < numBucketsWhp fl.N), ∀ loc' < bp.bktCount b',
      ∃ u' : Fin fl.U, fastKeyAt fl bp θ_bkt t.mem b' loc' = u'.val ∧
        (mapCur (fpReducedKey fl.c fl.U fl.N θ_fp u') = some (b', loc') ∨
          mapOld' (fpReducedKey fl.c fl.U fl.N θ_fp u') = some (b', loc') ∨
          mapBTree' b' (fpHash fl.c fl.U fl.N θ_fp
            ⟨(extractFastMeta fl t.mem).bktSalt b', hbs ▸ hsalt b' hb'⟩ u') = some loc')) := by
  dsimp only
  set rk := fpReducedKey fl.c fl.U fl.N θ_fp u
  set fp := fpHash fl.c fl.U fl.N θ_fp ⟨(extractFastMeta fl s.mem).bktSalt b, hsalt b hctx.b_lt⟩ u
  set mapOld' := Function.update mapOld rk none
  set mapBTree' := Function.update mapBTree b (Function.update (mapBTree b) fp (some loc))
  refine ⟨fun b' hb' => ⟨?_, fun fp' loc' hm => ?_⟩, fun b' hb' loc' hloc' => ?_⟩
  · by_cases hbb : b' = b
    · exact hbb ▸ (by simpa only [mapBTree', Function.update_self] using hbt_b)
    · obtain ⟨sl', hrep', hv'⟩ := (htiers.bt_tier b' hb').slice
      exact ⟨sl', hcr ▸ hbt_ne b' hb' hbb sl' hrep', (hci ▸ Function.update_of_ne hbb ..).symm ▸
        by simpa only [mapBTree', Function.update_of_ne hbb] using hv'⟩
  · by_cases hbb : b' = b
    · subst hbb
      simp only [mapBTree', Function.update_self] at hm
      by_cases hfp_e : fp' = fp
      · subst hfp_e
        simp only [Function.update_self, Option.some.injEq] at hm
        subst hm
        refine ⟨hctx.loc_lt, u, by simp only [hbs, fp],
          (hkey_eq b' hb' loc hctx.loc_lt).trans hu_key, fun _ _ hm₁ => ?_, fun _ _ hm₂ => ?_⟩
        · cases hctx.cur_none.symm.trans hm₁
        · simp only [mapOld', rk, Function.update_self] at hm₂
          exact nomatch hm₂
      · exact drainInsert_bt_sound_old htiers hbs hkey_eq hb'
          ((Function.update_of_ne hfp_e ..).symm.trans hm)
    · exact drainInsert_bt_sound_old htiers hbs hkey_eq hb'
        ((congrFun (Function.update_of_ne hbb ..) fp').symm.trans hm)
  · obtain ⟨u', hk', ht'⟩ := htiers.complete b' hb' loc' hloc'
    refine ⟨u', (hkey_eq b' hb' loc' hloc').trans hk', ?_⟩
    rcases ht' with h1 | h2 | h3
    · exact .inl h1
    · by_cases hrk' : fpReducedKey fl.c fl.U fl.N θ_fp u' = rk
      · rw [hrk', hctx.old_some, Option.some.injEq, Prod.mk.injEq] at h2
        rcases h2 with ⟨rfl, rfl⟩
        exact .inr (.inr (by simp only [mapBTree', Function.update_self,
          (Fin.ext (hk'.symm.trans hu_key) : u' = u), hbs, fp]))
      · exact .inr (.inl ((Function.update_of_ne hrk' ..).trans h2))
    · refine .inr (.inr (by
        simp only [hbs]
        by_cases hbb : b' = b
        · subst hbb
          simp only [mapBTree', Function.update_self]
          by_cases hfp_e : fpHash fl.c fl.U fl.N θ_fp
              ⟨(extractFastMeta fl s.mem).bktSalt b', hsalt b' hb'⟩ u' = fp
          · rw [hfp_e, hmb_none] at h3
            exact nomatch h3
          · exact (Function.update_of_ne hfp_e ..).trans h3
        · exact (congrFun (Function.update_of_ne hbb ..) _).trans h3))

/-- Preservation of `FastShadowCompInv` on bucket `b` after `DrainShadowPost` and `drainPos + 1`. -/
theorem fastEpochShadow_of_drainOldInsert {fp dp : ℕ} {slSh : BTreeSlice} {shMap : ℕ → Option ℕ}
    (hloc_N : loc < fl.N) (hloc_lt : loc < bp.bktCount b) (hmb_none : mapBTree b fp = none)
    (hta' : (extractFastMeta fl t.mem).tryAct = 0)
    (hci_lt6 : (extractFastMeta fl s.mem).shadowCode b = 0 →
      (extractFastMeta fl s.mem).curIns b < 6 * slabScale fl.N ^ 12)
    (hcnt_le4 : bp.bktCount b ≤ 4 * slabScale fl.N ^ 12)
    (hsh_pos : (extractFastMeta fl s.mem).shadowCode b ≠ 0 →
      (extractFastMeta fl s.mem).shadowCode b - 1 < bp.bktCount b)
    (hsh_ref : DrainShadowRef fl b mapBTree slSh shMap s.mem)
    (hslack : DrainShadowSlack fl bp b s.mem)
    (hfm_t : extractFastMeta fl t.mem = { extractFastMeta fl s₃.mem with drainPos := dp + 1 })
    (hsh_post : DrainShadowPost fl b ((extractFastMeta fl s.mem).curIns b) fp loc slSh shMap
      s.mem s₃.mem)
    (hbt_t : ∀ r' < 3, ∀ sl₂, (fl.btL.toSliceRef b r').MemRep fl.btL.nSlice sl₂ s₃.mem →
      (fl.btL.toSliceRef b r').MemRep fl.btL.nSlice sl₂ t.mem)
    (hbt_sh_keep : (extractFastMeta fl s.mem).shadowCode b ≠ 0 →
      ¬(loc < fl.N ∧ loc + 1 < (extractFastMeta fl s.mem).shadowCode b) →
      (fl.btL.toSliceRef b (shadowRoleOf ((extractFastMeta fl s.mem).curRole b))).MemRep
        fl.btL.nSlice slSh s₃.mem)
    (hsc_nz : (extractFastMeta fl t.mem).shadowCode b ≠ 0) :
    FastShadowCompInv fl bp t.mem
      (Function.update mapBTree b (Function.update (mapBTree b) fp (some loc))) b := by
  dsimp only [DrainShadowPost, DrainShadowRef, DrainShadowSlack] at hsh_post hsh_ref hslack
  set fm := extractFastMeta fl s.mem
  set mapBTree' := Function.update mapBTree b (Function.update (mapBTree b) fp (some loc))
  have hno_try : ¬((extractFastMeta fl t.mem).tryAct = 1 ∧ (extractFastMeta fl t.mem).tryBkt = b) :=
    fun ⟨h1, _⟩ => absurd (hta'.symm.trans h1) Nat.zero_ne_one
  rw [hfm_t] at hsc_nz
  by_cases hsc0 : fm.shadowCode b = 0
  · rw [ite_eq_left hsc0] at hsh_post
    by_cases hthr : 6 * slabScale fl.N ^ 12 ≤ fm.curIns b + 1
    · rw [ite_eq_left hthr] at hsh_post
      refine ⟨?_, hno_try, ?_, ?_, ?_⟩ <;> simp only [hfm_t, hsh_post.1, Function.update_self]
      · exact Nat.zero_lt_of_lt hloc_lt
      · omega
      · have := hci_lt6 hsc0
        omega
      · refine ⟨zeroBTreeSlice, fun _ => none, hbt_t _ (shadowRoleOf_lt_and_ne _).1 _ hsh_post.2.1,
          hsh_post.2.2, fun fp' => ?_⟩
        cases mapBTree' b fp' <;> simp only [Nat.sub_self, Nat.not_lt_zero, ↓reduceIte]
    · exact absurd hsc0 (congrArg (·.shadowCode b) ((ite_eq_right hthr).mp hsh_post) ▸ hsc_nz)
  · rw [ite_eq_right hsc0] at hsh_post
    obtain ⟨_, hv_sh, hspec_sh⟩ := hsh_ref hsc0
    obtain ⟨hsl1, hsl2⟩ := hslack hsc0
    by_cases hls : loc < fl.N ∧ loc + 1 < fm.shadowCode b
    · rw [ite_eq_left hls] at hsh_post
      refine ⟨?_, hno_try, ?_, ?_, ?_⟩ <;> simp only [hfm_t, hsh_post.1, Function.update_self]
      · exact hsh_pos hsc0
      · omega
      · omega
      · refine ⟨_, Function.update shMap fp (some loc),
          hbt_t _ (shadowRoleOf_lt_and_ne _).1 _ hsh_post.2.1, hsh_post.2.2, fun fp' => ?_⟩
        by_cases hfp_e : fp' = fp
        · simp only [hfp_e, Function.update_self, mapBTree',
            show loc < fm.shadowCode b - 1 by omega, ↓reduceIte]
        · rw [Function.update_of_ne hfp_e, hspec_sh fp']
          simp only [mapBTree', Function.update_self, Function.update_of_ne hfp_e]
          cases mapBTree b fp' <;> rfl
    · rw [ite_eq_right hls] at hsh_post
      refine ⟨?_, hno_try, ?_, ?_, ?_⟩ <;> simp only [hfm_t, hsh_post, Function.update_self]
      · exact hsh_pos hsc0
      · omega
      · omega
      · refine ⟨slSh, shMap, hbt_t _ (shadowRoleOf_lt_and_ne _).1 _ (hbt_sh_keep hsc0 hls),
          hv_sh, fun fp' => ?_⟩
        by_cases hfp_e : fp' = fp
        · simp only [hfp_e, mapBTree', Function.update_self, hspec_sh fp, hmb_none,
            ite_eq_right (show ¬loc < fm.shadowCode b - 1 by omega)]
        · rw [hspec_sh fp']
          simp only [mapBTree', Function.update_self, Function.update_of_ne hfp_e]
          cases mapBTree b fp' <;> rfl

/-- Extract `b < numBucketsWhp fl.N` from an active `BufOld` `bufCheckSlot` hit. -/
theorem FastEpochTiers.oldCheckSlot_bkt_lt {mem : ℕ → ℕ}
    {hsalt : ∀ b' < numBucketsWhp fl.N, (extractFastMeta fl mem).bktSalt b' < sMaxWhp fl.c fl.N}
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp mem hsalt curTr oldTr mapCur mapOld mapBTree)
    (hsub : (extractFastMeta fl mem).subStep < qEpochWhp fl.N / 2)
    (hchk : bufCheckSlot oldTr (extractFastMeta fl mem).drainPos = some (b, loc)) :
    b < numBucketsWhp fl.N := by
  have hh := htiers.old_half
  rw [ite_eq_left hsub] at hh
  obtain ⟨_, rk_dp, _, _, hmo_dp⟩ := hh.1.checkSlot_some hchk
  exact (hh.2.2.2.2.2 rk_dp b loc hmo_dp).2.1

/-- Extract `DrainOldSlotCtx` for an active `BufOld` entry `(b, loc)` at `drainPos`. -/
theorem FastEpochInvGen.drainOldSlot_context (u : Fin fl.U) (hv : fl.Valid w s₀.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s₀.mem s_abs)
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp s₀.mem
      (fun b' hb' => (hinv.bkt_meta_bounds b' hb').bktSalt_lt) curTr oldTr mapCur mapOld mapBTree)
    (hsub : (extractFastMeta fl s₀.mem).subStep < qEpochWhp fl.N / 2)
    (hta0 : (extractFastMeta fl s₀.mem).tryAct = 0)
    (hchk : bufCheckSlot oldTr (extractFastMeta fl s₀.mem).drainPos = some (b, loc))
    (hu_key : fastKeyAt fl bp θ_bkt s₀.mem b loc = u.val)
    (hslack : DrainShadowSlack fl bp b s₀.mem) :
    DrainOldSlotCtx fl bp b loc (fpReducedKey fl.c fl.U fl.N θ_fp u)
      oldTr mapCur mapOld s₀.mem := by
  obtain ⟨hv_old, hia_old, hna_old, _, hscan_old, hold_snd⟩ := (ite_eq_left hsub).mp htiers.old_half
  obtain ⟨hdp_lt_ia, rk_dp, hrk_dp_lt, hwalk_dp, hmo_dp⟩ := hv_old.checkSlot_some hchk
  obtain ⟨hcur_none, hb, hloc_lt, u_dp, hrk_dp_eq, hk_dp⟩ := hold_snd rk_dp b loc hmo_dp
  have hrk_eq : fpReducedKey fl.c fl.U fl.N θ_fp u = rk_dp :=
    hrk_dp_eq.symm ▸ (Fin.ext (hk_dp.symm.trans hu_key) : u_dp = u) ▸ rfl
  have h8L_N := (large_bounds_lt_n_max hv.thresh_le).2.2.2.1
  have hcnt_le : bp.bktCount b ≤ 4 * slabScale fl.N ^ 12 := hinv.bkt_le_capMax b hb
  have hloc_N : loc < fl.N := lt_of_lt_of_le hloc_lt
    (hcnt_le.trans ((Nat.mul_le_mul_right _ (by decide : 4 ≤ 8)).trans h8L_N.le))
  have hci_8L : (extractFastMeta fl s₀.mem).curIns b < 8 * slabScale fl.N ^ 12 := by
    by_cases hsc0 : (extractFastMeta fl s₀.mem).shadowCode b = 0
    · have := (hinv.bkt_meta_bounds b hb).idle_curIns_lt hsc0
        fun ⟨h1, _⟩ => absurd (hta0.symm.trans h1) Nat.zero_ne_one
      omega
    · have := (hslack hsc0).2
      omega
  exact ⟨hv_old, hia_old, hna_old, hdp_lt_ia, hscan_old, hrk_eq ▸ hwalk_dp, hrk_eq ▸ hrk_dp_lt,
    hrk_eq ▸ hcur_none, hrk_eq ▸ hmo_dp, hb, hloc_lt, hloc_N,
    (two_pow_valLaneBitsWhp fl.N).symm ▸ by omega, hci_8L, hci_8L.trans h8L_N⟩

private theorem drainInsert_S_bounds {fr oldRole cRole a : ℕ} (hv : fl.Valid w fr)
    (ha : a ∈ drainOldInsertFrame fl oldRole b cRole) :
    fl.OwnsFastAddr a ∧ a ∉ fl.io.ownedSet ∧ a ≠ fl.metaBase + 1 := by
  have h32 : 32 ≤ offBktMeta fl.c fl.w fl.N := by wram_omega
  have hdisj_io {x : ℕ} (hx : fl.metaBase + offBktMeta fl.c fl.w fl.N ≤ x ∧
      x < fl.metaBase + offPageDir fl.c fl.w fl.N) :
      fl.OwnsFastAddr x ∧ x ∉ fl.io.ownedSet ∧ x ≠ fl.metaBase + 1 :=
    ⟨.inr (.inr (.inl hx)), hv.disj_fast_io x (.inr ⟨by omega, hx.2⟩), by omega⟩
  rcases ha with (((ha | ha) | ha) | ha) | rfl
  · rcases shadow_owned_mem_bounds hv (.inl ha) with h1 | h2 <;>
      exact hdisj_io ⟨by first | exact h1.1 | wram_omega, by wram_omega⟩
  · rcases shadow_owned_mem_bounds hv (.inl ha) with h1 | h2 <;>
      exact hdisj_io ⟨by first | exact h1.1 | wram_omega, by wram_omega⟩
  · rcases shadow_owned_mem_bounds (b := b) (shRole := cRole) hv (.inr ha) with h1 | h2 <;>
      exact hdisj_io ⟨by first | exact h1.1 | wram_omega, by wram_omega⟩
  · have ht := fl.trie_owned_bounds oldRole a (.inl (.inr ha))
    refine ⟨fl.trie_owns oldRole a (.inl (.inr ha)), ?_, ?_⟩
    · rcases ht with ⟨_, _⟩ | ⟨_, _⟩ <;>
        exact hv.disj_fast_io a (.inr ⟨by first | omega | wram_omega, by wram_omega⟩)
    · rcases ht with ⟨_, _⟩ | ⟨_, _⟩ <;> first | omega | wram_omega
  · exact ⟨.inl ⟨by omega, by omega⟩, hv.disj_fast_io _ (.inl ⟨by omega, by omega⟩), by omega⟩

private theorem drainInsert_shadow_other {b' fp : ℕ}
    (hsh_all : (extractFastMeta fl s₀.mem).shadowCode b' ≠ 0 →
      FastShadowCompInv fl bp s₀.mem mapBTree b')
    (hbb : b' ≠ b) (hta' : (extractFastMeta fl t.mem).tryAct = 0)
    (hcr : (extractFastMeta fl t.mem).curRole b' = (extractFastMeta fl s₀.mem).curRole b')
    (hci : (extractFastMeta fl t.mem).curIns b' = (extractFastMeta fl s₀.mem).curIns b')
    (hsi : (extractFastMeta fl t.mem).shadowIns b' = (extractFastMeta fl s₀.mem).shadowIns b')
    (hsc : (extractFastMeta fl t.mem).shadowCode b' = (extractFastMeta fl s₀.mem).shadowCode b')
    (hbt_t : ∀ r' < 3, ∀ sl₂, (fl.btL.toSliceRef b' r').MemRep fl.btL.nSlice sl₂ s₀.mem →
      (fl.btL.toSliceRef b' r').MemRep fl.btL.nSlice sl₂ t.mem)
    (hsc_nz : (extractFastMeta fl t.mem).shadowCode b' ≠ 0) :
    FastShadowCompInv fl bp t.mem
      (Function.update mapBTree b (Function.update (mapBTree b) fp (some loc))) b' := by
  obtain ⟨h1, _, h3, h4, sm', hm', hrep_s, hv_s, heq_s⟩ := hsh_all (hsc ▸ hsc_nz)
  exact ⟨hsc.symm ▸ h1, fun ⟨h0, _⟩ => absurd (hta'.symm.trans h0) Nat.zero_ne_one,
    hsi.symm ▸ hsc.symm ▸ h3, hci.symm ▸ hsc.symm ▸ h4, sm', hm',
    hcr.symm ▸ hbt_t _ (shadowRoleOf_lt_and_ne _).1 sm' hrep_s, hsi.symm ▸ hv_s,
    fun fp' => by
      simpa only [Function.update_of_ne hbb, hsc] using heq_s fp'⟩

/-- Reassemble `FastEpochInvGen` and frame bounds after a non-colliding `BufOld` drain insert. -/
theorem FastEpochInvGen.of_drainOldInsert {sl slSh : BTreeSlice} {shMap : ℕ → Option ℕ}
    {u : Fin fl.U} (hv : fl.Valid w s₀.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s₀.mem s_abs)
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp s₀.mem
      (fun b' hb' => (hinv.bkt_meta_bounds b' hb').bktSalt_lt) curTr oldTr mapCur mapOld mapBTree)
    (hsub : (extractFastMeta fl s₀.mem).subStep < qEpochWhp fl.N / 2)
    (hta0 : (extractFastMeta fl s₀.mem).tryAct = 0)
    (hctx : DrainOldSlotCtx fl bp b loc (fpReducedKey fl.c fl.U fl.N θ_fp u)
      oldTr mapCur mapOld s₀.mem)
    (hu_key : fastKeyAt fl bp θ_bkt s₀.mem b loc = u.val)
    (hmb_none : mapBTree b (fpHash fl.c fl.U fl.N θ_fp
      ⟨(extractFastMeta fl s₀.mem).bktSalt b, (hinv.bkt_meta_bounds b hctx.b_lt).bktSalt_lt⟩ u) =
      none)
    (hslack : DrainShadowSlack fl bp b s₀.mem)
    (hsh_ref : DrainShadowRef fl b mapBTree slSh shMap s₀.mem)
    (hp1 : DrainOldBTreeShadowPost fl w b ((extractFastMeta fl s₀.mem).curRole b)
      ((extractFastMeta fl s₀.mem).curIns b) ((extractFastMeta fl s₀.mem).curIns b)
      (fpHash fl.c fl.U fl.N θ_fp
        ⟨(extractFastMeta fl s₀.mem).bktSalt b, (hinv.bkt_meta_bounds b hctx.b_lt).bktSalt_lt⟩ u)
      loc sl (mapBTree b) slSh shMap s₀ s₃)
    (hfr_del : DrainOldDeleteFrame fl bp (extractFastMeta fl s₀.mem).curBufRole
      (extractFastMeta fl s₀.mem).drainPos curTr s₃.mem t.mem)
    (htr_old_t : (fl.trieL.toBufRt (1 - (extractFastMeta fl s₀.mem).curBufRole)).MemRep
      (bufDelete (cTabWhp fl.c) (bCharWhp fl.N) oldTr (fpReducedKey fl.c fl.U fl.N θ_fp u)) t.mem)
    (hmod_all : Memory.Modifies (drainOldInsertFrame fl (1 - (extractFastMeta fl s₀.mem).curBufRole)
      b ((extractFastMeta fl s₀.mem).curRole b)) s₀ t) :
    FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp t.mem s_abs ∧
    (∀ addr ∈ fl.io.ownedSet, t.mem addr = s₀.mem addr) ∧
    (∀ addr < s₀.frontier, ¬fl.OwnsFastAddr addr → t.mem addr = s₀.mem addr) := by
  set fm := extractFastMeta fl s₀.mem
  set rk := fpReducedKey fl.c fl.U fl.N θ_fp u
  set fp := fpHash fl.c fl.U fl.N θ_fp ⟨fm.bktSalt b, (hinv.bkt_meta_bounds b hctx.b_lt).bktSalt_lt⟩
    u
  have hoi : ∀ addr ∈ fl.io.ownedSet, t.mem addr = s₀.mem addr := fun _ ha =>
    hmod_all.2 _ (hv.io_frontier.mem_owned_lt ha) fun h => (drainInsert_S_bounds hv h).2.1 ha
  have hof : ∀ addr < s₀.frontier, ¬fl.OwnsFastAddr addr → t.mem addr = s₀.mem addr :=
    fun _ hfr hno => hmod_all.2 _ hfr fun h => hno (drainInsert_S_bounds hv h).1
  obtain ⟨hcb, hss, hdp, hta_eq, hbs, hcr, hci, hne_sh, hsc_b⟩ :=
    DrainShadowPost.meta_core hfr_del.meta_eq hp1.shadow
  have hta' : (extractFastMeta fl t.mem).tryAct = 0 := hta_eq.trans hta0
  obtain ⟨hc_N, hc_sb, hc_sf, hc_bp, hc_cap, hc_ref⟩ :=
    FastEpochInvGen.fixed_pool_core hv hinv hfr_del.bp_rep hoi hof
  have hkey_eq : ∀ b' < numBucketsWhp fl.N, ∀ loc' < bp.bktCount b',
      fastKeyAt fl bp θ_bkt t.mem b' loc' = fastKeyAt fl bp θ_bkt s₀.mem b' loc' :=
    fun _ hb' _ hl' => fastKeyAt_eq_of_fixed_pool hv hinv.bp_inv hoi hb' hl'
  have hold_t := drainOldInsert_old_tier_preserves hctx
    ((ite_eq_left hsub).mp htiers.old_half).2.2.2.2.2 hdp hkey_eq
  obtain ⟨hbt_t', hcomp_t⟩ := fastEpochTiers_of_drainOldInsert_bt htiers hctx hu_key hmb_none
    hbs hcr hci ⟨_, hcr ▸ hfr_del.bt_pres b hctx.b_lt (fm.curRole b)
      (hinv.bkt_meta_bounds b hctx.b_lt).curRole_lt _ hp1.cur_memRep,
      (hci ▸ Function.update_self .. : (extractFastMeta fl t.mem).curIns b = fm.curIns b + 1) ▸
        hp1.cur_valid⟩
    (fun b' hb' hne sl₂ hp => hfr_del.bt_pres b' hb' _ (hinv.bkt_meta_bounds b' hb').curRole_lt sl₂
      (hp1.bt_other_b b' hb' hne _ (hinv.bkt_meta_bounds b' hb').curRole_lt sl₂ hp)) hkey_eq
  refine ⟨⟨hinv.param_table.congr fun a ha1 ha2 => hof a (lt_of_lt_of_le ha2 (hv.pBase_lt_meta.trans
    (le_trans (Nat.le_add_right _ _) hv.meta_frontier))) (hv.not_ownsFast_pBase ha1 ha2),
    hc_N, (hmod_all.2 (fl.metaBase + 1) (lt_of_lt_of_le (by omega)
      (meta_add_le_frontier hv (by omega : 2 ≤ 36)).1) fun h =>
      (drainInsert_S_bounds hv h).2.2 rfl).trans hinv.mode_zero,
    hc_sb, hc_sf, hc_bp, hc_cap, hc_ref, hcb ▸ hinv.role_lt, hss ▸ hinv.subStep_lt,
    FastBucketMetaBounds.of_drainOldInsert hinv.bkt_meta_bounds hcr hbs hci hta0
      (fun b' hne => (hne_sh b' hne).2) hsc_b hctx.curIns_lt_8L,
    ⟨curTr, bufDelete (cTabWhp fl.c) (bCharWhp fl.N) oldTr rk, mapCur, Function.update mapOld rk
      none, Function.update mapBTree b (Function.update (mapBTree b) fp (some loc)),
      ⟨hcb ▸ hfr_del.cur_memRep, htiers.cur_tier.valid, fun rk' b' loc' hm => by
        obtain ⟨hb', hl', u', hrk', hk'⟩ := htiers.cur_tier.sound rk' b' loc' hm
        exact ⟨hb', hl', u', hrk', (hkey_eq b' hb' loc' hl').trans hk'⟩⟩,
      hss ▸ htiers.cur_item_le, htiers.cur_node_le, hcb ▸ htr_old_t,
      (ite_eq_left (hss ▸ hsub)).mpr hold_t, hbt_t', hcomp_t, fun b' hb' hsc' => by
        by_cases hbb : b' = b
        · subst hbb
          exact fastEpochShadow_of_drainOldInsert hctx.loc_lt_N hctx.loc_lt hmb_none hta'
            (fun hsc0 => (hinv.bkt_meta_bounds b' hctx.b_lt).idle_curIns_lt hsc0
              fun ⟨h1, _⟩ => absurd (hta0.symm.trans h1) Nat.zero_ne_one)
            (hinv.bkt_le_capMax b' hctx.b_lt) (fun h => (htiers.shadow b' hctx.b_lt h).shPos_lt)
            hsh_ref hslack hfr_del.meta_eq hp1.shadow (hfr_del.bt_pres b' hctx.b_lt)
            (fun h hn => hp1.bt_sh_keep slSh (hsh_ref h).1 h hn) hsc'
        · exact drainInsert_shadow_other (htiers.shadow b' hb') hbb hta' (congrFun hcr b')
            (hci ▸ Function.update_of_ne hbb ..) (hne_sh b' hbb).1 (hne_sh b' hbb).2
            (fun r' hr' sl₂ hp => hfr_del.bt_pres b' hb' r' hr' sl₂
              (hp1.bt_other_b b' hb' hbb r' hr' sl₂ hp)) hsc',
      hta' ▸ Nat.zero_le _, fun hta1 => nomatch hta'.symm.trans hta1⟩⟩, hoi, hof⟩

private theorem drainOldBTreeShadow_frame_tryBound {fl : FastEpochLayout} {w fr b cRole a : ℕ}
    (hv : fl.Valid w fr)
    (ha : a ∈ (fl.btL.toSliceRef b cRole).ownedSet fl.btL.toPoolBounds ∪
      (fl.btL.toSliceRef b (shadowRoleOf cRole)).ownedSet fl.btL.toPoolBounds ∪
      fl.mp.bktMetaReg) : TrySaltMemBound fl a :=
  ha.elim (fun h => h.elim (shadow_owned_mem_tryBound hv ∘ .inl)
    (shadow_owned_mem_tryBound hv ∘ .inl))
    (shadow_owned_mem_tryBound (b := b) (shRole := 0) hv ∘ .inr)

end DrainInsertInvCtx

/-! ## Section 4: `drainOldInsertNoCollProg` Realization and `Memory.FramedTriple` -/

/-- Seven-word arguments `(pBase, oldRole, dp, rk, b, fp, loc)` for `drainOldInsertNoCollProg`. -/
structure DrainOldInsertInput where
  /-- Base word address of the 64-word static epoch parameter block. -/
  pBase : ℕ
  /-- `BufOld` role index (`1 - curBufRole`, `< 2`). -/
  oldRole : ℕ
  /-- Current `drainPos` slot index (`< qEpochWhp N`). -/
  dp : ℕ
  /-- Reduced fingerprint key `rKey` of the drained key in `BufOld`. -/
  rk : ℕ
  /-- Target bucket index `b < numBucketsWhp N`. -/
  b : ℕ
  /-- Salted B+-tree fingerprint `fp < 2 ^ fpBitsWhp N` for bucket `b`. -/
  fp : ℕ
  /-- Bucket-local slot index `loc < bp.bktCount b` in `fl.sysL`. -/
  loc : ℕ
  deriving DecidableEq

/-- Faithful 7-word register encoding of `DrainOldInsertInput`. -/
word_enc_structure encDrainOldInsertInput : DrainOldInsertInput where
  pBase : wordWords, oldRole : wordWords, dp : wordWords, rk : wordWords,
  b : wordWords, fp : wordWords, loc : wordWords

instance : WordEncoding DrainOldInsertInput := ⟨7, encDrainOldInsertInput⟩

/-- Parameter-free Word-RAM safety precondition for `drainOldInsertNoCollProg`. -/
@[expose] def DrainOldInsertPre (w : ℕ) (args : DrainOldInsertInput) (s : Memory.State) : Prop :=
  ∃ (fl : FastEpochLayout) (insCount : ℕ) (sl : BTreeSlice) (mapB : ℕ → Option ℕ)
    (trOld : BufTrie) (mapOld : ℕ → Option (ℕ × ℕ)),
    let fm := extractFastMeta fl s.mem
    fl.pBase = args.pBase ∧ FastLayoutReady w fl s ∧ args.oldRole < 2 ∧
    args.b < numBucketsWhp fl.N ∧ fm.curRole args.b < 3 ∧ insCount ≤ 8 * slabScale fl.N ^ 12 ∧
    (fl.btL.toSliceRef args.b (fm.curRole args.b)).MemRep fl.btL.nSlice sl s.mem ∧
    ValidWhpSlice fl.N insCount sl mapB ∧ args.fp < 2 ^ fpBitsWhp fl.N ∧
    args.loc < 2 ^ valLaneBitsWhp fl.N ∧ (fl.trieL.toBufRt args.oldRole).MemRep trOld s.mem ∧
    ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) trOld mapOld ∧
    (fm.shadowCode args.b ≠ 0 → args.loc < fl.N → args.loc + 1 < fm.shadowCode args.b →
      ∃ (slSh : BTreeSlice) (shMap : ℕ → Option ℕ), fm.shadowIns args.b ≤ 8 * slabScale fl.N ^ 12 ∧
        (fl.btL.toSliceRef args.b (shadowRoleOf (fm.curRole args.b))).MemRep fl.btL.nSlice slSh
          s.mem ∧ ValidWhpSlice fl.N (fm.shadowIns args.b) slSh shMap)

/-- Named postcondition of `drainOldInsertNoCollProg` (`FastEpochInvGen`, tries, frame, meta). -/
structure DrainOldInsertPost (slackCur : ℕ) (fl : FastEpochLayout) (bp : BlockPoolState)
    (w slack b rk : ℕ) (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
    (s_abs : Fin fl.U → Option (Fin fl.V)) (curTr oldTr : BufTrie)
    (s₀ t : Memory.State) : Prop where
  /-- Output memory state remains word-RAM well-formed at width `w`. -/
  wellFormed : Memory.WellFormed w t
  /-- Memory frontier is unchanged. -/
  frontier_eq : t.frontier = s₀.frontier
  /-- Full large-epoch invariant `FastEpochInvGen` is preserved. -/
  inv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp t.mem s_abs
  /-- Active `BufCur` trie representation is preserved unchanged. -/
  cur_memRep : (fl.trieL.toBufRt (extractFastMeta fl s₀.mem).curBufRole).MemRep curTr t.mem
  /-- `BufOld` trie representation reflects deletion of `rk`. -/
  old_memRep : (fl.trieL.toBufRt (1 - (extractFastMeta fl s₀.mem).curBufRole)).MemRep
    (bufDelete (cTabWhp fl.c) (bCharWhp fl.N) oldTr rk) t.mem
  /-- All `SlotIoLayout` addresses are unchanged. -/
  io_frame : ∀ addr ∈ fl.io.ownedSet, t.mem addr = s₀.mem addr
  /-- All addresses below `s₀.frontier` outside `fl.OwnsFastAddr` are unchanged. -/
  outside_frame : ∀ addr < s₀.frontier, ¬fl.OwnsFastAddr addr → t.mem addr = s₀.mem addr
  /-- Active buffer role `curBufRole` is unchanged. -/
  curBufRole_eq : (extractFastMeta fl t.mem).curBufRole = (extractFastMeta fl s₀.mem).curBufRole
  /-- Sub-epoch step counter `subStep` is unchanged. -/
  subStep_eq : (extractFastMeta fl t.mem).subStep = (extractFastMeta fl s₀.mem).subStep
  /-- Drain cursor `drainPos` advances by `1`. -/
  drainPos_eq : (extractFastMeta fl t.mem).drainPos = (extractFastMeta fl s₀.mem).drainPos + 1
  /-- Candidate salt search remains inactive (`tryAct = 0`). -/
  tryAct_zero : (extractFastMeta fl t.mem).tryAct = 0
  /-- Per-bucket active fingerprint salts are unchanged. -/
  bktSalt_eq : (extractFastMeta fl t.mem).bktSalt = (extractFastMeta fl s₀.mem).bktSalt
  /-- Non-target buckets `b' ≠ b` retain `curRole`, `curIns`, `shadowIns`, and `shadowCode`. -/
  other_bkt : ∀ b' ≠ b,
    (extractFastMeta fl t.mem).curRole b' = (extractFastMeta fl s₀.mem).curRole b' ∧
    (extractFastMeta fl t.mem).curIns b' = (extractFastMeta fl s₀.mem).curIns b' ∧
    (extractFastMeta fl t.mem).shadowIns b' = (extractFastMeta fl s₀.mem).shadowIns b' ∧
    (extractFastMeta fl t.mem).shadowCode b' = (extractFastMeta fl s₀.mem).shadowCode b'

/-- Drain a non-colliding `BufOld` slot into `BTree(b, curRole b)` and advance `drainPos`. -/
@[irreducible] def drainOldInsertNoCollProg : DrainOldInsertInput → Memory.Prog Unit
  | args => do
    let cRole ← fastReadBktLaneProg (args.pBase, (args.b, 12))
    let cIns ← fastReadBktLaneProg (args.pBase, (args.b, 13))
    let nCap ← Memory.read (args.pBase + 0)
    let qMax ← Memory.read (args.pBase + 23)
    if cIns < nCap ∧ args.dp < qMax then do
      drainOldBTreeShadowProg ⟨args.pBase, args.b, cRole, cIns, args.fp, args.loc⟩
      drainOldDeleteAdvanceProg ⟨args.pBase, args.oldRole, args.dp, args.rk⟩
    else
      pure ()

/-- Parameter-free `RealizesBounded .exact` certificate for `drainOldInsertNoCollProg`. -/
theorem realizesBounded_drainOldInsertNoColl :
    RealizesBounded .exact drainOldInsertNoCollProg
      (WordEncoding.encode (α := DrainOldInsertInput)) (WordEncoding.encode (α := Unit))
      DrainOldInsertPre (fun _ _ => 0) := by
  unfold drainOldInsertNoCollProg
  realize [realizesBounded_fastReadBktLane, realizesBounded_drainOldBTreeShadow,
    realizesBounded_drainOldDeleteAdvance]
  all_goals
    rcases d with ⟨pBase, oldRole, dp, rk, b, fp, loc⟩
    obtain ⟨fl, insCount, sl, mapB, trOld, mapOld, rfl, hr, hrole, hb, hcRole_lt, hins_le,
      hrep_cur, hv_cur, hfp_lt, hloc_val, hrep_old, hvb_old, hsh_pre⟩ := h
    dsimp only at *
    have hp_fr := (FastProgPre.pBase_bound ⟨fl, rfl, hr⟩).2
    first
    | fits | omega | exact ⟨fl, rfl, hr⟩
    | (obtain ⟨h12_r, h12_s⟩ := client_of_load_framedTriple
         (fastReadBktLaneProg_framedTriple hr hb (lane := 12) (by decide))
       first
       | exact h12_s.symm ▸ ⟨fl, rfl, hr⟩
       | (obtain ⟨h13_r, h13_s⟩ := client_of_load_framedTriple
            (fastReadBktLaneProg_framedTriple hr hb (lane := 13) (by decide))
          have h12_eq := h12_r.trans (readPacked_curRole_eq hb)
          have h13_eq : (Memory.spec 0).clientResult s (fastReadBktLaneProg (fl.pBase, (b, 13))) =
              (extractFastMeta fl s.mem).curIns b := by
            simpa only [extractFastMeta, hb, ↓reduceIte] using h13_r
          have h0 := hr.2.1 0 (by decide)
          have h0' : s.mem fl.pBase = fl.N := Nat.add_zero fl.pBase ▸ h0
          have h23 := hr.2.1 23 (by decide)
          simp only [h12_s, h13_s, h12_eq, h13_eq, h0, h0', h23, FastEpochLayout.paramWord] at *
          first
          | omega
          | exact ⟨fl, insCount, sl, mapB, rfl, hr, hb, rfl, hcRole_lt, by assumption, hins_le,
              hrep_cur, hv_cur, hfp_lt, hloc_val, hsh_pre⟩
          | (obtain ⟨slSh, shMap, hsh_fn⟩ := exists_shadow_witness
               (P := (extractFastMeta fl s.mem).shadowCode b ≠ 0 ∧ loc < fl.N ∧
                 loc + 1 < (extractFastMeta fl s.mem).shadowCode b) fun p => hsh_pre p.1 p.2.1 p.2.2
             obtain ⟨_, _, -, hs₃, _, hmod₃, hp3⟩ := (drainOldBTreeShadowProg_framedTriple
               (args := ⟨fl.pBase, b, (extractFastMeta fl s.mem).curRole b,
                 (extractFastMeta fl s.mem).curIns b, fp, loc⟩)
               hmem hr rfl hb rfl hcRole_lt hins_le (by assumption) hrep_cur hv_cur hfp_lt
               hloc_val fun h1 h2 h3 => hsh_fn ⟨h1, h2, h3⟩).exists_eq
             exact hs₃ ▸ ⟨fl, trOld, mapOld, rfl, hp3.ready, hrole, by assumption,
               shadow_trie_congr hr.1 (fun _ ha =>
                 drainOldBTreeShadow_frame_tryBound hr.1 ha) hmod₃ oldRole trOld hrep_old,
               hvb_old⟩)))

/-- `Memory.FramedTriple` for `drainOldInsertNoCollProg` (`cost ≤ 4960 + 2 * cTabWhp fl.c`). -/
theorem drainOldInsertNoCollProg_framedTriple {slackCur : ℕ} {fl : FastEpochLayout}
    {bp : BlockPoolState} {w slack b loc : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N}
    {θ_fp : FpSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {curTr oldTr : BufTrie} {mapCur mapOld : ℕ → Option (ℕ × ℕ)} {mapBTree : ℕ → ℕ → Option ℕ}
    {s₀ : Memory.State} (u : Fin fl.U)
    (hv : fl.Valid w s₀.frontier) (hwf : Memory.WellFormed w s₀)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s₀.mem s_abs)
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp s₀.mem
      (fun b' hb' => (hinv.bkt_meta_bounds b' hb').bktSalt_lt) curTr oldTr mapCur mapOld mapBTree)
    (hsub : (extractFastMeta fl s₀.mem).subStep < qEpochWhp fl.N / 2)
    (hta0 : (extractFastMeta fl s₀.mem).tryAct = 0)
    (hchk : bufCheckSlot oldTr (extractFastMeta fl s₀.mem).drainPos = some (b, loc))
    (hu_key : fastKeyAt fl bp θ_bkt s₀.mem b loc = u.val)
    (hno_hit : mapBTree b (fpHash fl.c fl.U fl.N θ_fp
      ⟨(extractFastMeta fl s₀.mem).bktSalt b,
        (hinv.bkt_meta_bounds b (htiers.oldCheckSlot_bkt_lt hsub hchk)).bktSalt_lt⟩ u) = none)
    (hslack : DrainShadowSlack fl bp b s₀.mem) :
    let fm := extractFastMeta fl s₀.mem
    let oldRole := 1 - fm.curBufRole
    let rk := fpReducedKey fl.c fl.U fl.N θ_fp u
    let fp := fpHash fl.c fl.U fl.N θ_fp
      ⟨fm.bktSalt b, (hinv.bkt_meta_bounds b (htiers.oldCheckSlot_bkt_lt hsub hchk)).bktSalt_lt⟩ u
    Memory.FramedTriple w s₀
      (drainOldInsertNoCollProg ⟨fl.pBase, oldRole, fm.drainPos, rk, b, fp, loc⟩)
      (4960 + 2 * cTabWhp fl.c) (drainOldInsertFrame fl oldRole b (fm.curRole b)) fun _ t =>
        DrainOldInsertPost slackCur fl bp w slack b rk θ_bkt θ_fp s_abs curTr oldTr s₀ t := by
  set fm := extractFastMeta fl s₀.mem
  set oldRole := 1 - fm.curBufRole
  have hctx := FastEpochInvGen.drainOldSlot_context u hv hinv htiers hsub hta0 hchk hu_key hslack
  have hb := hctx.b_lt
  have hr₀ := hinv.ready hv rfl
  have hbm_b := hinv.bkt_meta_bounds b hb
  have hrole_lt := hinv.role_lt
  have ⟨hold_lt, hne_role⟩ : oldRole < 2 ∧ fm.curBufRole ≠ oldRole := by omega
  obtain ⟨sl, hrep_cur, hv_cur⟩ := (htiers.bt_tier b hb).slice
  obtain ⟨slSh, shMap, hsh_fn⟩ := exists_shadow_witness fun h =>
    (htiers.shadow b hb h).slice_refines
  have hp1_ft := drainOldBTreeShadowProg_framedTriple
    (args := ⟨fl.pBase, b, fm.curRole b, fm.curIns b,
      fpHash fl.c fl.U fl.N θ_fp ⟨fm.bktSalt b, hbm_b.bktSalt_lt⟩ u, loc⟩)
    hwf hr₀ rfl hb rfl hbm_b.curRole_lt hbm_b.curIns_le hctx.curIns_lt_N hrep_cur hv_cur
    (fpHash_lt fl.c fl.U fl.N θ_fp ⟨fm.bktSalt b, hbm_b.bktSalt_lt⟩ u) hctx.loc_val_lt
    fun hsc _ _ => ⟨by
      dsimp only at hsc ⊢
      have h1 := (hslack hsc).1
      omega, (hsh_fn hsc).1, (hsh_fn hsc).2.1⟩
  have h12 := readBktLane_ft hr₀ rfl hb (by decide : 12 < 16) (readPacked_curRole_eq hb)
  have h13 := readBktLane_ft hr₀ rfl hb (by decide : 13 < 16) (v := fm.curIns b)
    (by simp only [fm, extractFastMeta, hb, ↓reduceIte])
  have hp_fr := (FastProgPre.pBase_bound ⟨fl, rfl, hr₀⟩).2
  unfold drainOldInsertNoCollProg
  eapply Memory.FramedTriple.mono (hQ := fun _ _ => id)
  · dsimp only
    iterate 4 framed_triple_step
    framed_triple_step [hinv.param_table 0 (by decide), hinv.param_table 23 (by decide),
      FastEpochLayout.paramWord, eq_true (⟨hctx.curIns_lt_N,
        hctx.dp_lt_ia.trans_le hctx.itemAlloc_le⟩ :
        fm.curIns b < fl.N ∧ (extractFastMeta fl s₀.mem).drainPos < qEpochWhp fl.N)]
    refine Memory.FramedTriple.call hp1_ft (c₂ := 2 * cTabWhp fl.c + 20)
      (Set.Subset.trans Set.subset_union_left Set.subset_union_left) fun _ s₃ hp1 hmod₁ => ?_
    obtain ⟨_, hbp₃, _, _, _, _, _, htr₃, _⟩ := shadow_frame_preserves hv
      (fun _ ha => drainOldBTreeShadow_frame_tryBound hv ha) hmod₁
      (fun slot hs _ => hp1.bktSlots slot hs (by omega)) hinv.param_table hinv.bp_inv hinv.seed_bkt
      hinv.seed_fp hinv.refines
    refine (drainOldDeleteAdvanceProg_framedTriple
      (args := ⟨fl.pBase, oldRole, fm.drainPos, fpReducedKey fl.c fl.U fl.N θ_fp u⟩)
      hp1.wellFormed hp1.ready rfl hold_lt (hctx.dp_lt_ia.trans_le hctx.itemAlloc_le)
      (htr₃ _ _ htiers.old_mem_rep) hctx.valid_old).weaken
      (fun _ h => h.elim (fun h' => Or.inl (Or.inr h')) Or.inr) fun _ t hdel hmod₂ => ?_
    have hfr_del := drainOldDeleteAdvance_frame (hp1.frontier_eq.symm ▸ hv) hinv.bp_inv.2.1.core
      hold_lt hrole_lt hne_role hmod₂ hdel.drainPos_eq hbp₃.1 (htr₃ _ _ htiers.cur_tier.mem_rep)
    obtain ⟨hcb, hss, hdp, hta_eq, hbs, hcr, hci, hne_sh, _⟩ :=
      DrainShadowPost.meta_core hfr_del.meta_eq hp1.shadow
    obtain ⟨hinv_t, hoi, hof⟩ := FastEpochInvGen.of_drainOldInsert hv hinv htiers hsub hta0 hctx
      hu_key hno_hit hslack hsh_fn hp1 hfr_del hdel.old_memRep
      ((Modifies.union hmod₁ hmod₂).mono <| Set.union_subset
        (Set.Subset.trans Set.subset_union_left Set.subset_union_left)
        (Set.union_subset (Set.Subset.trans Set.subset_union_right Set.subset_union_left)
          Set.subset_union_right))
    exact ⟨hdel.wellFormed, hdel.frontier_eq.trans hp1.frontier_eq, hinv_t, hfr_del.cur_memRep,
      hdel.old_memRep, hoi, hof, hcb, hss, hdp, hta_eq.trans hta0, hbs,
      fun b' hne => ⟨congrFun hcr b', hci ▸ Function.update_of_ne hne .., hne_sh b' hne⟩⟩
  · omega

/-! ## Section 5: Reachable 1-Slot `BufOld` Witness and Execution Example -/

private theorem qEpoch_half_pos (N : ℕ) : 0 < qEpochWhp N / 2 :=
  Nat.div_pos ((by decide : 2 ≤ 2 ^ 18).trans (Nat.pow_le_pow_left (two_le_slabScale N) 18))
    (by decide)

private theorem bufInsert_empty_one_slot {cTab bChar rKey Q : ℕ} (b loc : ℕ)
    (hk : rKey < 2 ^ (cTab * bChar)) (hQ : 1 ≤ Q) :
    let tr := bufInsert cTab bChar emptyBufTrie rKey b loc
    ValidBufTrie cTab bChar tr (Function.update (fun _ => none) rKey (some (b, loc))) ∧
    tr.itemAlloc ≤ 1 ∧ tr.nodeAlloc ≤ 1 + cTab * Q ∧ bufCheckSlot tr 0 = some (b, loc) := by
  obtain ⟨hvb, _, _, hia, _⟩ := (validBufTrie_empty cTab bChar).insert_spec (b := b) (loc := loc) hk
  have hia_le : (bufInsert cTab bChar emptyBufTrie rKey b loc).itemAlloc ≤ 1 :=
    le_of_eq_of_le hia (by split_ifs <;> simp only [emptyBufTrie, Nat.le_refl, Nat.zero_le])
  obtain ⟨id₀, hid₀, hchk₀⟩ := hvb.exists_checkSlot_of_map_some (by rw [Function.update_self])
  exact ⟨hvb, hia_le, ((validBufTrie_empty cTab bChar).insert_nodeAlloc_le (b := b) (loc := loc) hk
    (Nat.le_add_right 1 _)).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hia_le.trans hQ)) 1),
    Nat.lt_one_iff.mp (Nat.lt_of_lt_of_le hid₀ hia_le) ▸ hchk₀⟩

private theorem of_one_old_buf {fl : FastEpochLayout} {bp₁ : BlockPoolState} {b₀ : ℕ}
    {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N} {mem : ℕ → ℕ}
    {u₀ : Fin fl.U} {v₀ : Fin fl.V} (hq : 0 < qEpochWhp fl.N)
    (hp : OneSlotPoolState fl bp₁ θ_bkt θ_fp u₀ v₀ b₀ mem)
    (hl₀ : ∀ b' < numBucketsWhp fl.N, ∀ l, 5 ≤ l → l < 16 →
      readPacked (fl.metaBase + offBktMeta fl.c fl.w fl.N) (globalPtrBits fl.N) fl.w mem
        (16 * b' + l) = 0)
    (hrep_old : (fl.trieL.toBufRt 1).MemRep (bufInsert (cTabWhp fl.c) (bCharWhp fl.N) emptyBufTrie
      (fpReducedKey fl.c fl.U fl.N θ_fp u₀) b₀ 0) mem) :
    let rk₀ := fpReducedKey fl.c fl.U fl.N θ_fp u₀
    let oldTr := bufInsert (cTabWhp fl.c) (bCharWhp fl.N) emptyBufTrie rk₀ b₀ 0
    ∃ hinv : FastEpochInv fl bp₁ 0 θ_bkt θ_fp mem
        (Function.update (fun _ : Fin fl.U => (none : Option (Fin fl.V))) u₀ (some v₀)),
      FastEpochTiers 0 fl bp₁ θ_bkt θ_fp mem
        (fun b hb => (hinv.bkt_meta_bounds b hb).bktSalt_lt) emptyBufTrie oldTr
        (fun _ => none) (Function.update (fun _ => none) rk₀ (some (b₀, 0))) (fun _ _ => none) ∧
      (extractFastMeta fl mem).curBufRole = 0 ∧ (extractFastMeta fl mem).subStep = 0 ∧
      (extractFastMeta fl mem).drainPos = 0 ∧ (extractFastMeta fl mem).tryAct = 0 ∧
      (extractFastMeta fl mem).shadowCode b₀ = 0 ∧ b₀ < numBucketsWhp fl.N ∧
      bufCheckSlot oldTr 0 = some (b₀, 0) ∧ fastKeyAt fl bp₁ θ_bkt mem b₀ 0 = u₀.val := by
  let rk₀ := fpReducedKey fl.c fl.U fl.N θ_fp u₀
  have hl {b'} hb' l (h1 : 5 ≤ l := by decide) (h2 : l < 16 := by decide) := hl₀ b' hb' l h1 h2
  have hsc k (h1 : 1 ≤ k := by decide) (h2 : k < 10 := by decide) := hp.hdr_zero k h1 h2
  have hfm {b' : ℕ} (hb' : b' < numBucketsWhp fl.N) : (extractFastMeta fl mem).bktSalt b' = 0 ∧
      (extractFastMeta fl mem).curRole b' = 0 ∧ (extractFastMeta fl mem).curIns b' = 0 ∧
      (extractFastMeta fl mem).shadowCode b' = 0 := by
    simpa only [extractFastMeta, hb', ↓reduceIte] using ⟨hl hb' 5, hl hb' 12, hl hb' 13, hl hb' 15⟩
  obtain ⟨hvb, hia, hna, hchk₀⟩ := bufInsert_empty_one_slot b₀ 0 (fpReducedKey_lt _ _ _ θ_fp u₀) hq
  have hbm b' hb' : FastBucketMetaBounds (extractFastMeta fl mem) fl.c fl.N b' :=
    ⟨(hfm hb').1.symm ▸ SuccinctWhp.sMaxWhp_pos fl.c fl.N, (hfm hb').2.1.symm ▸ by decide,
      (hfm hb').2.2.1.symm ▸ Nat.zero_le _, fun _ _ => (hfm hb').2.2.1.symm ▸
        Nat.mul_pos (by decide) (Nat.pow_pos (slabScale_pos fl.N))⟩
  have hcb : (extractFastMeta fl mem).curBufRole = 0 := hsc 3
  have htiers : FastEpochTiers 0 fl bp₁ θ_bkt θ_fp mem (fun _ hb => (hbm _ hb).bktSalt_lt) _ _
      (fun _ => none) (Function.update (fun _ => none) rk₀ (some (b₀, 0))) (fun _ _ => none) :=
    ⟨⟨hcb.symm ▸ hp.cur_empty, validBufTrie_empty _ _, fun _ _ _ h => nomatch h⟩, Nat.zero_le _,
      Nat.le_add_right 1 _, (by simpa only [hcb, Nat.sub_zero] using hrep_old),
      (by simp only [extractFastMeta, hsc 4, hsc 5, qEpoch_half_pos fl.N, ↓reduceIte]
          exact ⟨hvb, hia.trans hq, hna, Nat.zero_le _,
            fun _ h => absurd (h.trans_le (Nat.min_le_left _ _)) (Nat.not_lt_zero _),
            fun rk' _ _ hmo => if hrk : rk' = rk₀ then by
              rw [hrk, Function.update_self, Option.some.injEq, Prod.mk.injEq] at hmo
              rcases hmo with ⟨rfl, rfl⟩
              exact ⟨trivial, hp.b_lt, hp.bktCount_self ▸ Nat.zero_lt_one, u₀, hrk.symm, hp.key_eq⟩
            else nomatch (Function.update_of_ne hrk ..).symm.trans hmo⟩),
      fun b' hb' => ⟨⟨zeroBTreeSlice, (hfm hb').2.1.symm ▸ toSliceRef_memRep_zero (role := 0)
          (hl hb' 6) (hl hb' 7), validWhpSlice_zero _ _ _⟩, fun _ _ h => nomatch h⟩,
      fun b' _ loc' hl' => if hbb : b' = b₀ then
        let hl0 : loc' = 0 := Nat.lt_one_iff.mp (hp.bktCount_self ▸ hbb ▸ hl')
        ⟨u₀, (by rw [hbb, hl0, hp.key_eq]), .inr (.inl (by rw [hbb, hl0, Function.update_self]))⟩
        else absurd (hp.bktCount_ne b' hbb ▸ hl') (Nat.not_lt_zero _),
      fun b' hb' hnz => absurd (hfm hb').2.2.2 hnz, le_of_eq_of_le (hsc 6) (Nat.zero_le _),
      fun h1 => absurd ((hsc 6).symm.trans h1) Nat.zero_ne_one⟩
  exact ⟨hp.toFastEpochInv hbm ⟨emptyBufTrie, _, fun _ => none, _, fun _ _ => none, htiers⟩, htiers,
    hcb, hsc 4, hsc 5, hsc 6, (hfm hp.b_lt).2.2.2, hp.b_lt, hchk₀, hp.key_eq⟩

/-- Reachable 1-slot `BufOld` witness for `FastEpochInv` via `exists_one_slot_pool`. -/
theorem FastEpochInv.exists_one_old_buf_witness :
    ∃ (w : ℕ) (fl : FastEpochLayout) (bp₁ : BlockPoolState) (θ_bkt : BktSeed fl.c fl.U fl.N)
      (θ_fp : FpSeed fl.c fl.U fl.N) (s₂ : Memory.State) (s_abs : Fin fl.U → Option (Fin fl.V))
      (curTr oldTr : BufTrie) (u₀ : Fin fl.U) (b₀ : ℕ),
      fl.Valid w s₂.frontier ∧ Memory.WellFormed w s₂ ∧ FastLayoutReady w fl s₂ ∧
      ∃ hinv : FastEpochInv fl bp₁ 0 θ_bkt θ_fp s₂.mem s_abs,
        let rk₀ := fpReducedKey fl.c fl.U fl.N θ_fp u₀
        let mapOld := Function.update (fun _ => none) rk₀ (some (b₀, 0))
        FastEpochTiers 0 fl bp₁ θ_bkt θ_fp s₂.mem
          (fun b hb => (hinv.bkt_meta_bounds b hb).bktSalt_lt) curTr oldTr (fun _ => none) mapOld
          (fun _ _ => none) ∧
        (extractFastMeta fl s₂.mem).curBufRole = 0 ∧ (extractFastMeta fl s₂.mem).subStep = 0 ∧
        (extractFastMeta fl s₂.mem).drainPos = 0 ∧ (extractFastMeta fl s₂.mem).tryAct = 0 ∧
        (extractFastMeta fl s₂.mem).shadowCode b₀ = 0 ∧ b₀ < numBucketsWhp fl.N ∧
        bufCheckSlot oldTr 0 = some (b₀, 0) ∧ fastKeyAt fl bp₁ θ_bkt s₂.mem b₀ 0 = u₀.val := by
  obtain ⟨w, fl, bp₁, θ_bkt, θ_fp, s₁, u₀, v₀, hv₁, hwf₁, hr₁, hp₁, hl₁, hold₁⟩ :=
    FastEpochInv.exists_one_slot_pool
  set b₀ := feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u₀.val
  have hq : 0 < qEpochWhp fl.N := Nat.pow_pos (slabScale_pos fl.N)
  obtain ⟨_, s₂, -, -, -, hmod₂, hwf₂, hfr₂, hr₂, hrep_old2, -⟩ := (fastBufInsertProg_framedTriple
    (args := ⟨fl.pBase, 1, fpReducedKey fl.c fl.U fl.N θ_fp u₀, b₀, 0⟩) hwf₁ hr₁ rfl
    (by decide : 1 < 2) hold₁ (validBufTrie_empty _ _) (le_of_eq_of_le (add_comm 1 _)
      ((Nat.le_mul_of_pos_right _ hq).trans (Nat.le_add_right _ 2))) hq (((hp₁.b_lt.trans_le
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 8))).trans_le (Nat.le_mul_of_pos_right _
        hv₁.mp_valid.K_pos)).trans_le hv₁.mp_valid.htailCap) (Nat.two_pow_pos _)).exists_eq
  have hw : 0 < fl.w := hv₁.w_eq ▸ hv₁.io_valid.hw
  have hmf := offEpochEnd_eq_epochMetaWordsWhp (w := fl.w) hv₁.thresh_le ▸ hv₁.meta_frontier
  have hs2_io : ∀ a ∈ fl.io.ownedSet, s₂.mem a = s₁.mem a := fun a hio => hmod₂.2 a
    (hv₁.io_frontier.mem_owned_lt hio) fun ht => (fl.trie_owned_bounds 1 a ht).elim
      (fun ⟨_, _⟩ => hv₁.disj_fast_io a (.inr ⟨by omega, by wram_omega⟩) hio)
      fun ⟨_, h2⟩ => hv₁.disj_fast_io a (.inr ⟨by wram_omega, h2⟩) hio
  have hio₂ := fl.io.congr_of_outside (hv₁.w_eq_io ▸ hw) hp₁.sys_inv.2.2 hs2_io
  have ht1 {a : ℕ} (ha : a < fl.metaBase + 32 ∨ (fl.metaBase + 36 ≤ a ∧
      a < fl.metaBase + offTrieChild fl.c fl.w fl.N 0)) : s₂.mem a = s₁.mem a := hmod₂.2 a
    (by rcases ha with _ | ⟨_, _⟩ <;> wram_omega) fun ht => (fl.trie_owned_bounds 1 a ht).elim
      (fun ⟨_, _⟩ => by rcases ha with _ | ⟨_, _⟩ <;> omega)
      fun ⟨_, _⟩ => by rcases ha with _ | ⟨_, _⟩ <;> first | omega | wram_omega
  exact ⟨w, fl, bp₁, θ_bkt, θ_fp, s₂, _, emptyBufTrie, _, u₀, b₀, hfr₂.symm ▸ hv₁, hwf₂, hr₂,
    of_one_old_buf hq ⟨hr₂.2.1, (ht1 (.inl (by omega))).trans hp₁.hdr_N,
      fun k hk1 hk10 => (ht1 (.inl (by omega))).trans (hp₁.hdr_zero k hk1 hk10),
      hp₁.seed_bkt.congr_on hw fun _ _ _ => ht1 (.inr ⟨by wram_omega, by wram_omega⟩),
      hp₁.seed_fp.congr_on hw fun _ _ _ => ht1 (.inr ⟨by wram_omega, by wram_omega⟩),
      ⟨BlockPoolRep.congr_mem hv₁.mp_valid hp₁.sys_inv.2.1.core hp₁.sys_inv.1 fun _ ha => ht1
        ((hv₁.mp_footprint_bounds ha).imp (fun ⟨_, _⟩ => by omega)
          fun ⟨_, _⟩ => ⟨by wram_omega, by wram_omega⟩), hp₁.sys_inv.2.1, hio₂.1⟩,
      hp₁.b_lt, hp₁.bktCount_self, hp₁.bktCount_ne, hp₁.refines.congr (fun _ _ => rfl) hio₂.2,
      (fastKeyAt_eq_of_fixed_pool hv₁ hp₁.sys_inv hs2_io hp₁.b_lt
        (hp₁.bktCount_self ▸ Nat.zero_lt_one)).trans hp₁.key_eq,
      BufRt.MemRep.congr hw (fun a ha => hmod₂.2 a (trie_owned_lt_frontier hv₁ ha)
        (Set.disjoint_left.mp (EpochTrieLayout.toBufRt_disjoint hv₁.trie_valid (by decide : 0 < 2)
          (by decide : 1 < 2) (by decide : 0 ≠ 1)) ha)) hp₁.cur_empty⟩
      (fun b' hb' l h1 h2 => (readPacked_congr (N := 16 * numBucketsWhp fl.N) hw (fun _ _ =>
        ht1 (.inr ⟨by wram_omega, by wram_omega⟩)) (by omega)).trans (hl₁ _ hb' _ h1 h2)) hrep_old2⟩

private example :
    ∃ (w : ℕ) (fl : FastEpochLayout) (bp : BlockPoolState) (θ_bkt : BktSeed fl.c fl.U fl.N)
      (θ_fp : FpSeed fl.c fl.U fl.N) (s_abs : Fin fl.U → Option (Fin fl.V)) (curTr oldTr : BufTrie)
      (args : DrainOldInsertInput) (s t : Memory.State),
      DrainOldInsertPre w args s ∧
      t = (Memory.spec 0).clientState s (drainOldInsertNoCollProg args) ∧
      DrainOldInsertPost 0 fl bp w 0 args.b args.rk θ_bkt θ_fp s_abs curTr oldTr s t ∧
      (extractFastMeta fl t.mem).drainPos = 1 := by
  obtain ⟨w, fl, bp, θ_bkt, θ_fp, s, s_abs, curTr, oldTr, u₀, b₀, hv, hwf, hr, hinv, htiers,
    hcb, hss, hdp, hta, hsc, hb₀, hchk, hu_key⟩ := FastEpochInv.exists_one_old_buf_witness
  have hqh := qEpoch_half_pos fl.N
  have hft := drainOldInsertNoCollProg_framedTriple u₀ hv hwf hinv htiers (hss.symm ▸ hqh) hta
    (hdp.symm ▸ hchk) hu_key rfl (fun h => absurd hsc h)
  dsimp only at hft
  obtain ⟨_, t, -, ht_eq, -, -, hpost⟩ := hft.exists_eq
  obtain ⟨sl, hrep_sl, hv_sl⟩ := (htiers.bt_tier b₀ hb₀).slice
  exact ⟨w, fl, bp, θ_bkt, θ_fp, s_abs, curTr, oldTr,
    ⟨fl.pBase, 1 - (extractFastMeta fl s.mem).curBufRole, (extractFastMeta fl s.mem).drainPos,
      fpReducedKey fl.c fl.U fl.N θ_fp u₀, b₀,
      fpHash fl.c fl.U fl.N θ_fp ⟨(extractFastMeta fl s.mem).bktSalt b₀,
        (hinv.bkt_meta_bounds b₀ hb₀).bktSalt_lt⟩ u₀, 0⟩, s, t,
    ⟨fl, (extractFastMeta fl s.mem).curIns b₀, sl, fun _ => none, oldTr, _, rfl, hr,
      hcb.symm ▸ (by decide : (1 : ℕ) - 0 < 2), hb₀, (hinv.bkt_meta_bounds b₀ hb₀).curRole_lt,
      (hinv.bkt_meta_bounds b₀ hb₀).curIns_le, hrep_sl, hv_sl, fpHash_lt _ _ _ _ _ _,
      Nat.two_pow_pos _, htiers.old_mem_rep,
      ((ite_eq_left (hss.symm ▸ hqh)).mp htiers.old_half).1, fun h => absurd hsc h⟩,
    ht_eq.symm, hpost, hpost.drainPos_eq.trans (by rw [hdp])⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
