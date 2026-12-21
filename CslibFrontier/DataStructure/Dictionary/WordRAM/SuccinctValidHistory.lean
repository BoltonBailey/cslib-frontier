/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctDeleteOps
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.ValidProg
import CslibFrontier.Tactic.WramOmega

/-!
# Memory History Admissibility (`ValidHistory`) for Succinct Dictionary Programs

This module proves `(Memory.spec w).ValidHistory` for all `Memory.Prog` operations of the
fixed-capacity succinct dictionary (`queryBodyProg`, `insertBodyProg`, `deletePrepProg`, and
`deleteFinishProg`), discharging the admissibility obligation required when extracting native
Word-RAM `Code` via `Realizes.code_spec`. The generic `ValidMem` / `ValidProg` predicate and loop
combinators live in `CslibFrontier.DataStructure.Dictionary.WordRAM.ValidProg` and are publicly
re-exported here.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.dictFrontier`: standard dictionary frontier
  `base + totalSpace U V w n_max h_space`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.Succinct.validProg_queryBody`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.validProg_insertBody`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.validProg_deletePrep`,
  `Cslib.DataStructure.Dictionary.WordRAM.Succinct.validProg_deleteFinish`: memory history
  admissibility for the four top-level `Memory.Prog` dictionary subroutines.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.Succinct

open Cslib.WordRAM Cslib.WordRAM.ExactLog Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.WordRAM Cslib.DataStructure.WordRAM.Randomized
open Cslib.DataStructure.HashFamily.WordRAM
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-! ## Section 1: Dictionary frontier and bit-packed array primitives -/

/-- Standard dictionary frontier `base + totalSpace U V w n_max h_space`. -/
@[wram_arith]
abbrev dictFrontier (U V w n_max h_space base : ℕ) : ℕ :=
  base + totalSpace U V w n_max h_space

theorem validProg_readQuot {U V w n_max h_space base idx : ℕ} {s : Memory.State}
    (hw : 0 < w) (hidx : idx < n_max) :
    ValidProg w (dictFrontier U V w n_max h_space base) s
      (readQuotProg U w n_max h_space (base, idx)) :=
  fun ⟨_, hf⟩ => validHistory_readPackedProg hw hidx (by wram_omega [hf])

theorem validProg_writeQuot {U V w n_max h_space base idx val : ℕ} {s : Memory.State}
    (hw : 0 < w) (hU : U ≤ 2 ^ w) (hidx : idx < n_max) :
    ValidProg w (dictFrontier U V w n_max h_space base) s
      (writeQuotProg U w n_max h_space ((base, idx), val)) :=
  fun ⟨hwf, hf⟩ => validHistory_writePackedProg (base := base)
    hw (quotientBits_le_of_le_pow hU) hidx hwf (by wram_omega [hf])

theorem validProg_readVal {U V w n_max h_space base idx : ℕ} {s : Memory.State}
    (hw : 0 < w) (hidx : idx < n_max) :
    ValidProg w (dictFrontier U V w n_max h_space base) s
      (readValProg U V w n_max h_space (base, idx)) :=
  fun ⟨_, hf⟩ => validHistory_readPackedProg hw hidx (by wram_omega [hf])

theorem validProg_writeVal {U V w n_max h_space base idx val : ℕ} {s : Memory.State}
    (hw : 0 < w) (hV : V ≤ 2 ^ w) (hidx : idx < n_max) :
    ValidProg w (dictFrontier U V w n_max h_space base) s
      (writeValProg U V w n_max h_space ((base, idx), val)) :=
  fun ⟨hwf, hf⟩ => validHistory_writePackedProg (base := base)
    hw (Nat.clog_le_of_le_pow hV) hidx hwf (by wram_omega [hf])

theorem validProg_readLM {U V w n_max h_space c base idx : ℕ} {s : Memory.State}
    (hw : 0 < w) (hc : c < 9) (hidx : idx < totalMicroBuckets n_max) :
    ValidProg w (dictFrontier U V w n_max h_space base) s
      (readLMProg U V w n_max h_space c (base, idx)) :=
  fun ⟨_, hf⟩ => validHistory_readPackedProg hw hidx (by stride_omega [hf])

theorem validProg_writeLM {U V w n_max h_space c base idx val : ℕ} {s : Memory.State}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : U < 2 ^ w) (hc : c < 9)
    (hidx : idx < totalMicroBuckets n_max) :
    ValidProg w (dictFrontier U V w n_max h_space base) s
      (writeLMProg U V w n_max h_space c ((base, idx), val)) :=
  fun ⟨hwf, hf⟩ => validHistory_writePackedProg (base := base)
    hw (effBucketPosBits_le_of_lt_pow hnU hU) hidx hwf (by stride_omega [hf])

theorem validProg_readGM {U V w n_max h_space base idx : ℕ} {s : Memory.State}
    (hw : 0 < w) (hidx : idx < globalMetaLen n_max) :
    ValidProg w (dictFrontier U V w n_max h_space base) s
      (readGMProg U V w n_max h_space (base, idx)) :=
  fun ⟨_, hf⟩ => validHistory_readPackedProg hw hidx (by wram_omega [hf])

theorem validProg_bind_readGM_eq {α : Type} {U V w n_max h_space base idx v : ℕ} {s : Memory.State}
    {k : ℕ → Memory.Prog α}
    (hw : 0 < w) (hidx : idx < globalMetaLen n_max)
    (hval : gmAt base U V w n_max h_space s.mem idx = v)
    (hk : ValidProg w (dictFrontier U V w n_max h_space base) s (k v)) :
    ValidProg w (dictFrontier U V w n_max h_space base) s
      (readGMProg U V w n_max h_space (base, idx) >>= k) := by
  refine validProg_bind (validProg_readGM hw hidx) ?_
  rwa [clientState_readGMProg, clientResult_readGMProg s hidx, hval]

theorem validProg_writeGM {U V w n_max h_space base idx val : ℕ} {s : Memory.State}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : U < 2 ^ w) (hidx : idx < globalMetaLen n_max) :
    ValidProg w (dictFrontier U V w n_max h_space base) s
      (writeGMProg U V w n_max h_space ((base, idx), val)) :=
  fun ⟨hwf, hf⟩ => validHistory_writePackedProg (base := base)
    hw (globalPtrBits_le_of_lt_pow hnU hU) hidx hwf (by wram_omega [hf])

/-! ## Section 2: Slot resolution, tail pool, and slab pool operations -/

-- The remaining proofs compose the validity lemmas above. Keep unification from
-- unfolding the client history while matching a subprogram with its certificate.
attribute [local irreducible] ValidProg

attribute [local valid_prog]
  validProg_pure validProg_bind validProg_ite
  validProg_readQuot validProg_writeQuot validProg_readVal validProg_writeVal
  validProg_readLM validProg_writeLM validProg_readGM validProg_writeGM

/-- Goal-only unfolding of dictionary `Memory.Prog` wrappers, `DictParams` projections, and
`*GenProg_mk` equations (avoids `at *` expansion of `mkDictParams` in hypotheses). -/
local macro "unfoldDictProg" "[" extra:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [$extra,*, succinct_param_simps,
    readQuotGenProg_mk, writeQuotGenProg_mk, readValGenProg_mk, writeValGenProg_mk,
    readLMGenProg_mk, writeLMGenProg_mk, readGMGenProg_mk, writeGMGenProg_mk,
    resolveIndexedSlotGenProg_mk, appendTailItemGenProg_mk, removeLastTailItemGenProg_mk,
    gmUnlinkTopSlabGenProg_mk, gmRelinkMovedSlabGenProg_mk, gmLinkMovedNeighborsGenProg_mk,
    gmCompactSlabGenProg_mk, gmPopSlabGenProg_mk, promoteLoopGenProg_mk, demoteLoopGenProg_mk,
    pushBackTailWriteGenProg_mk, promoteSlabGenProg_mk, demoteSlabGenProg_mk,
    readLMHeadGenProg_mk, writeLMHeadGenProg_mk, readLMPrevGenProg_mk, writeLMPrevGenProg_mk,
    readLMNextGenProg_mk, writeLMNextGenProg_mk, lmPrependGenProg_mk, lmUnlinkGenProg_mk,
    microLoopGenProg_mk, searchMicroChainGenProg_mk, ovfLoopGenProg_mk, searchOverflowGenProg_mk,
    searchBucketGenProg_mk, prependIfIndexedGenProg_mk, unlinkIfIndexedGenProg_mk,
    readTotalSlotsGenProg_mk, copyLastPayloadGenProg_mk, pushBackSlotGenProg_mk,
    popBackSlotGenProg_mk, insertNewGenProg_mk, deleteSwapGenProg_mk, deleteFoundGenProg_mk,
    lmReadBase, lmReadBucket, lmReadIdx, lmWriteBase, lmWriteBucket, lmWriteIdx, lmWriteVal,
    lmWriteLoc, lmWriteHeadArg, nestedCallBase, nestedCallBucket, nestedCallPair,
    bucketCallBase, bucketCallBucket, microLoopCtxParams, microStepGenLoc, microStepGenBase,
    microStepGenQuot, microStepQuery, microStepPtr, microStepMatchIdx, microStepPhys,
    microStepTag, ovfGenParams, ovfStepGenBase, ovfStepGenBucket, ovfStepGenQuot,
    ovfSearchBase, ovfSearchBucket, searchBucketGenQuery, pure_bind])

/-- Unfold dictionary `Memory.Prog` wrappers in the goal and run `valid_prog` with the standard
non-`readGM` read-only `clientState`/`clientResult` frame lemmas. -/
local syntax "validDictProg" "[" Lean.Parser.Tactic.simpLemma,* "]"
  (" using " "[" term,* "]")? (" with " "[" term,* "]")? : tactic

local macro_rules
  | `(tactic| validDictProg [$xs,*] $[using [$us,*]]? $[with [$ws,*]]?) =>
    match us, ws with
    | none, none => `(tactic| (unfoldDictProg [$xs,*]; valid_prog with [
        clientState_readLMHeadProg, clientResult_readLMHeadProg,
        clientState_readLMPrevProg, clientResult_readLMPrevProg,
        clientState_readLMNextProg, clientResult_readLMNextProg,
        clientState_resolveIndexedSlotProg, clientResult_resolveIndexedSlotProg,
        clientState_readTotalSlotsProg, clientResult_readTotalSlotsProg,
        clientState_gmReadBucketCountProg, clientState_gmLastSlotOfProg,
        clientState_gmResolveOvfStepProg, clientState_gmInitOvfSearchProg, gmSliceAt_dict_eq]))
    | some us, none => `(tactic| (unfoldDictProg [$xs,*]; valid_prog [$us,*] with [
        clientState_readLMHeadProg, clientResult_readLMHeadProg,
        clientState_readLMPrevProg, clientResult_readLMPrevProg,
        clientState_readLMNextProg, clientResult_readLMNextProg,
        clientState_resolveIndexedSlotProg, clientResult_resolveIndexedSlotProg,
        clientState_readTotalSlotsProg, clientResult_readTotalSlotsProg,
        clientState_gmReadBucketCountProg, clientState_gmLastSlotOfProg,
        clientState_gmResolveOvfStepProg, clientState_gmInitOvfSearchProg, gmSliceAt_dict_eq]))
    | none, some ws => `(tactic| (unfoldDictProg [$xs,*]; valid_prog with [
        $ws,*, clientState_readLMHeadProg, clientResult_readLMHeadProg,
        clientState_readLMPrevProg, clientResult_readLMPrevProg,
        clientState_readLMNextProg, clientResult_readLMNextProg,
        clientState_resolveIndexedSlotProg, clientResult_resolveIndexedSlotProg,
        clientState_readTotalSlotsProg, clientResult_readTotalSlotsProg,
        clientState_gmReadBucketCountProg, clientState_gmLastSlotOfProg,
        clientState_gmResolveOvfStepProg, clientState_gmInitOvfSearchProg, gmSliceAt_dict_eq]))
    | some us, some ws => `(tactic| (unfoldDictProg [$xs,*]; valid_prog [$us,*] with [
        $ws,*, clientState_readLMHeadProg, clientResult_readLMHeadProg,
        clientState_readLMPrevProg, clientResult_readLMPrevProg,
        clientState_readLMNextProg, clientResult_readLMNextProg,
        clientState_resolveIndexedSlotProg, clientResult_resolveIndexedSlotProg,
        clientState_readTotalSlotsProg, clientResult_readTotalSlotsProg,
        clientState_gmReadBucketCountProg, clientState_gmLastSlotOfProg,
        clientState_gmResolveOvfStepProg, clientState_gmInitOvfSearchProg, gmSliceAt_dict_eq]))

/-- Loop-invariant environment `d.1.1` of an `iterate` input `((env, init), steps)`. -/
abbrev loopEnv {α β : Type} (d : (α × β) × ℕ) : α := d.1.1

/-- Initial accumulator `d.1.2` of an `iterate` input `((env, init), steps)`. -/
abbrev loopInit {α β : Type} (d : (α × β) × ℕ) : β := d.1.2

theorem validProg_resolveIndexedSlot {U V w n_max h_space : ℕ} {d : (ℕ × ℕ) × ℕ} {s : Memory.State}
    (hw : 0 < w)
    (hinv : SlotStoreInv n_max (gmAt (dictArgBase d) U V w n_max h_space s.mem))
    (hb : dictArgIdx d < numBuckets n_max)
    (hj_bc : d.2 < bCount n_max (gmAt (dictArgBase d) U V w n_max h_space s.mem) (dictArgIdx d))
    (hj_cap : d.2 < effBucketCap n_max) :
    ValidProg w (dictFrontier U V w n_max h_space (dictArgBase d)) s
      (resolveIndexedSlotProg U V w n_max h_space d) := by
  dsimp +instances only [resolveIndexedSlotProg, resolveIndexedSlotGenProg, succinct_param_simps,
    readGMGenProg_mk]
  split_ifs with hb0
  · exact validProg_pure _
  · have hb_pos := Nat.pos_of_ne_zero hb0
    have hq_lt : 4 + 3 * d.1.2 < globalMetaLen n_max := gmQIdx_lt hb_pos hb
    valid_prog with [clientState_readGMProg, clientResult_readGMProg]
    exacts [gmSlabDirIdx_lt hb_pos hb
        (by stride_omega [effBucketCap_eq_dirSlabs_mul_slabSize hb_pos]),
      gmTailPtrIdx_lt hb_pos hb (hinv.tailOffset_lt hb_pos hb hj_bc ‹_›).2]

theorem validProg_appendTailItem {U V w n_max h_space : ℕ} {d : ℕ × ℕ} {s : Memory.State}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : U < 2 ^ w) (hb_pos : 0 < bucketBits n_max)
    (htail : TailBijection n_max (gmAt d.1 U V w n_max h_space s.mem)
      (fun b => gmAt d.1 U V w n_max h_space s.mem (gmRIdx b))
      (gmAt d.1 U V w n_max h_space s.mem 1))
    (hb : d.2 < numBuckets n_max)
    (hr_lt : gmAt d.1 U V w n_max h_space s.mem (gmRIdx d.2) < tailCapPerBucket n_max) :
    ValidProg w (dictFrontier U V w n_max h_space d.1) s
      (appendTailItemProg U V w n_max h_space d) := by
  obtain ⟨hr_idx, h1_idx, hptr_lt, hown_lt, -, -⟩ :=
    appendTailItem_bounds (V := V) (h_space := h_space) ⟨htail, hb, hr_lt, hb_pos⟩
  validDictProg [appendTailItemProg, appendTailItemGenProg]

attribute [local valid_prog] validProg_appendTailItem

theorem validProg_removeLastTailItem {U V w n_max h_space : ℕ} {d : ℕ × ℕ} {s : Memory.State}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : U < 2 ^ w) (hV : V ≤ 2 ^ w)
    (hb_pos : 0 < bucketBits n_max)
    (htail : TailBijection n_max (gmAt d.1 U V w n_max h_space s.mem)
      (fun b => gmAt d.1 U V w n_max h_space s.mem (gmRIdx b))
      (gmAt d.1 U V w n_max h_space s.mem 1))
    (hb : d.2 < numBuckets n_max)
    (hr_pos : 1 ≤ gmAt d.1 U V w n_max h_space s.mem (gmRIdx d.2)) :
    ValidProg w (dictFrontier U V w n_max h_space d.1) s
      (removeLastTailItemProg U V w n_max h_space d) := by
  obtain ⟨_, _, _, hgm1_pos, hnt_le, ht_del_lt, _, hptr_last, hown_del⟩ :=
    gmRemoveTail_idxBounds hb_pos hb hr_pos htail
  unfoldDictProg [removeLastTailItemProg, removeLastTailItemGenProg]
  refine validProg_bind ((validProg_gmRemoveTailRead hw hb_pos hb htail hr_pos).of_le
    (gmFrontier_dict_eq ..).le) ?_
  rw [clientState_gmRemoveTailReadProg, clientResult_gmRemoveTailReadProg s hb_pos hb htail hr_pos,
    gmSliceAt_dict_eq]
  valid_prog [hU.le, (validProg_gmRemoveTailWrite (info := ⟨_, _, _, _⟩) hw (hnU.trans_lt hU)
    hb_pos hb hptr_last hown_del).of_le (gmFrontier_dict_eq ..).le]
  all_goals omega

attribute [local valid_prog] validProg_removeLastTailItem

theorem validProg_gmUnlinkTopSlab {U V w n_max h_space : ℕ} {d : ℕ × ℕ} {s : Memory.State}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : U < 2 ^ w) (hb_pos : 0 < bucketBits n_max)
    (hslab : SlabBijection n_max (gmAt d.1 U V w n_max h_space s.mem)
      (fun b' => gmAt d.1 U V w n_max h_space s.mem (gmQIdx b'))
      (gmAt d.1 U V w n_max h_space s.mem 0))
    (hb : d.2 < numBuckets n_max)
    (hq_pos : 1 ≤ gmAt d.1 U V w n_max h_space s.mem (gmQIdx d.2)) :
    ValidProg w (dictFrontier U V w n_max h_space d.1) s
      (gmUnlinkTopSlabProg U V w n_max h_space d) := by
  obtain ⟨hq_idx_lt, htop_idx_lt, hbel_idx_lt, -⟩ :=
    gmUnlinkTopSlab_bounds (V := V) (h_space := h_space) ⟨hslab, hb, hq_pos, hb_pos⟩
  validDictProg [gmUnlinkTopSlabProg, gmUnlinkTopSlabGenProg]

theorem validProg_gmRelinkMovedSlab {U V w n_max h_space : ℕ} {d : (ℕ × ℕ) × ℕ} {s : Memory.State}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : U < 2 ^ w) (hb_pos : 0 < bucketBits n_max)
    (hpre : GmMovedSlabInv U V w n_max h_space (dictArgBase d) (dictArgIdx d) d.2 s) :
    ValidProg w (dictFrontier U V w n_max h_space (dictArgBase d)) s
      (gmRelinkMovedSlabProg U V w n_max h_space d) := by
  obtain ⟨hownB_last_lt, hownS_last_lt, hq_last_lt, hdir_lt, -, htop_lt⟩ :=
    gmRelinkMovedSlab_bounds hb_pos hpre
  validDictProg [gmRelinkMovedSlabProg, gmRelinkMovedSlabGenProg]

theorem validProg_gmLinkMovedNeighbors {U V w n_max h_space : ℕ} {d : (ℕ × ℕ) × ℕ}
    {s : Memory.State}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : U < 2 ^ w) (hb_pos : 0 < bucketBits n_max)
    (hpre : GmMovedSlabInv U V w n_max h_space (dictArgBase d) (dictArgIdx d) d.2 s) :
    ValidProg w (dictFrontier U V w n_max h_space (dictArgBase d)) s
      (gmLinkMovedNeighborsProg U V w n_max h_space d) := by
  obtain ⟨hownB_last_lt, hownS_last_lt, hbel_last_lt, habv_last_lt, hq_last_lt, habv_bel_lt, -,
      hbel_abv_lt, hownB_del_lt, hownS_del_lt, hbel_del_lt, habv_del_lt⟩ :=
    gmLinkMovedNeighbors_bounds hb_pos hpre
  validDictProg [gmLinkMovedNeighborsProg, gmLinkMovedNeighborsGenProg]

theorem validProg_gmCompactSlab {U V w n_max h_space : ℕ} {d : ℕ × ℕ} {s : Memory.State}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : U < 2 ^ w) (hb_pos : 0 < bucketBits n_max)
    (hpre : GmCompactSlabInv U V w n_max h_space d.1 d.2 s) :
    ValidProg w (dictFrontier U V w n_max h_space d.1) s
      (gmCompactSlabProg U V w n_max h_space d) := by
  validDictProg [gmCompactSlabProg, gmCompactSlabGenProg]
    using [(by wram_omega : 0 < globalMetaLen n_max)]
    with [clientState_readGMProg, clientResult_readGMProg]
  exacts [validProg_gmRelinkMovedSlab (d := (d, _)) hw hnU hU hb_pos (hpre.2.2.2 ‹_›),
    validProg_gmLinkMovedNeighbors (d := (d, _)) hw hnU hU hb_pos
      (gmMovedSlabInv_after_relink hw hb_pos (hpre.2.2.2 ‹_›))]

theorem validProg_gmPopSlab {U V w n_max h_space : ℕ} {d : ℕ × ℕ} {s : Memory.State}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : U < 2 ^ w) (hb_pos : 0 < bucketBits n_max)
    (hslab : SlabBijection n_max (gmAt d.1 U V w n_max h_space s.mem)
      (fun b' => gmAt d.1 U V w n_max h_space s.mem (gmQIdx b'))
      (gmAt d.1 U V w n_max h_space s.mem 0))
    (hb : d.2 < numBuckets n_max)
    (hq_pos : 1 ≤ gmAt d.1 U V w n_max h_space s.mem (gmQIdx d.2)) :
    ValidProg w (dictFrontier U V w n_max h_space d.1) s
      (gmPopSlabProg U V w n_max h_space d) := by
  rcases d with ⟨base, b⟩
  unfoldDictProg [gmPopSlabProg, gmPopSlabGenProg]
  exact validProg_bind (validProg_gmUnlinkTopSlab hw hnU hU hb_pos hslab hb hq_pos)
    (validProg_gmCompactSlab (d := (base, _)) hw hnU hU hb_pos
      (gmCompactSlabInv_of_slabBijection hw hb_pos hb s hslab hq_pos))

/-! ## Section 3: Slab promotion, demotion, and amortized slot operations -/

theorem validProg_promoteStep {U V w n_max h_space : ℕ} {x : (ℕ × ℕ) × ℕ} {s : Memory.State}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : U < 2 ^ w) (hV : V ≤ 2 ^ w)
    (hb_pos : 0 < bucketBits n_max)
    (hpre : PromoteStepInv U V w n_max h_space (dictArgBase x) (dictArgIdx x) x.2 s) :
    ValidProg w (dictFrontier U V w n_max h_space (dictArgBase x)) s
      (promoteStepProg U V w n_max h_space x) := by
  obtain ⟨-, -, hptr_u_lt, hptr_top_lt, h0_lt, -, -, hgu_lt, hgtop_lt, hgslab_lt, htail2,
      hr2_pos, -⟩ := promoteStep_bounds hw ⟨hpre, hb_pos⟩
  have hhb := hpre.1
  validDictProg [promoteStepProg, promoteStepGenProg]
  exacts [htail2, hr2_pos]

theorem validProg_promoteLoop {U V w n_max h_space : ℕ} {d : ((ℕ × ℕ) × ℕ) × ℕ} {s : Memory.State}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : U < 2 ^ w) (hV : V ≤ 2 ^ w)
    (hb_pos : 0 < bucketBits n_max)
    (hsafe : iterationSafe (promoteStepProg U V w n_max h_space)
      (fun w' x s' =>
        PromoteStepPre U V w n_max h_space w' (dictArgBase x) (dictArgIdx x) x.2 s')
      w (loopEnv d) d.2 (loopInit d) s) :
    ValidProg w (dictFrontier U V w n_max h_space (bucketCallBase d)) s
      (promoteLoopProg U V w n_max h_space d) :=
  validProg_iterate d.2 d.1.2 s
    (fun a' _ h => validProg_promoteStep (x := (d.1.1, a')) hw hnU hU hV hb_pos h.2.1) hsafe

theorem validProg_promoteSlab {U V w n_max h_space : ℕ} {d : ℕ × ℕ} {s : Memory.State}
    (hb_pos : 0 < bucketBits n_max)
    (hdenv : DictEnvGen w (mkDictParams U V w n_max h_space) d.1)
    (hpre : PromoteSlabInv U V w n_max h_space d.1 d.2 s) :
    ValidProg w (dictFrontier U V w n_max h_space d.1) s
      (promoteSlabProg U V w n_max h_space d) := by
  obtain ⟨hw, hnU, hU, hV⟩ := dictEnvGen_mk_bounds hdenv
  obtain ⟨hloopK, _, hsafe⟩ := iterate_promoteStepProg_spec (w := w) hw hb_pos (slabSize n_max) 0 s
    (by omega) (promoteLoopInv_zero hpre)
  unfoldDictProg [promoteSlabProg, promoteSlabGenProg]
  exact validProg_bind (validProg_promoteLoop (d := ((d, 0), slabSize n_max))
      hw hnU hU hV hb_pos (hsafe hdenv))
    ((validProg_gmPushSlab hw (hnU.trans_lt hU) hb_pos hloopK.b_lt hloopK.slab_bij
      (nslabs_lt_maxFullSlabs_of_mul_le hb_pos (by
        rw [gmSliceAt_dict_eq, Nat.add_one_mul]
        linarith [hloopK.tot_le]))).of_le (gmFrontier_dict_eq ..).le)

theorem validProg_demoteStep {U V w n_max h_space : ℕ} {x : (ℕ × ℕ) × ℕ} {s : Memory.State}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : U < 2 ^ w) (hV : V ≤ 2 ^ w)
    (hb_pos : 0 < bucketBits n_max)
    (hpre : DemoteStepInv U V w n_max h_space (dictArgBase x) (dictArgIdx x) x.2 s) :
    ValidProg w (dictFrontier U V w n_max h_space (dictArgBase x)) s
      (demoteStepProg U V w n_max h_space x) := by
  obtain ⟨-, htop_idx_lt, h0_idx_lt, -, hg_del_lt, hg_last_lt, ⟨htail, hb, hr_cap, -⟩, -,
      hg_tail_lt, -⟩ := demoteStep_bounds hw ⟨hpre, hb_pos⟩
  validDictProg [demoteStepProg, demoteStepGenProg]

theorem validProg_demoteLoop {U V w n_max h_space : ℕ} {d : ((ℕ × ℕ) × ℕ) × ℕ} {s : Memory.State}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : U < 2 ^ w) (hV : V ≤ 2 ^ w)
    (hb_pos : 0 < bucketBits n_max)
    (hsafe : iterationSafe (demoteStepProg U V w n_max h_space)
      (fun w' x s' =>
        DemoteStepPre U V w n_max h_space w' (dictArgBase x) (dictArgIdx x) x.2 s')
      w (loopEnv d) d.2 (loopInit d) s) :
    ValidProg w (dictFrontier U V w n_max h_space (bucketCallBase d)) s
      (demoteLoopProg U V w n_max h_space d) :=
  validProg_iterate d.2 d.1.2 s
    (fun a' _ h => validProg_demoteStep (x := (d.1.1, a')) hw hnU hU hV hb_pos h.2.1) hsafe

theorem validProg_demoteSlab {U V w n_max h_space : ℕ} {d : ℕ × ℕ} {s : Memory.State}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : U < 2 ^ w) (hV : V ≤ 2 ^ w)
    (hb_pos : 0 < bucketBits n_max)
    (hdenv : DictEnvGen w (mkDictParams U V w n_max h_space) d.1)
    (hpre : DemoteSlabInv U V w n_max h_space d.1 d.2 s) :
    ValidProg w (dictFrontier U V w n_max h_space d.1) s
      (demoteSlabProg U V w n_max h_space d) := by
  obtain ⟨hloopK, _, hsafe⟩ := iterate_demoteStepProg_spec (w := w) hw hb_pos (slabSize n_max) 0 s
    (by omega) (demoteLoopInv_zero hpre)
  unfoldDictProg [demoteSlabProg, demoteSlabGenProg]
  exact validProg_bind (validProg_demoteLoop (d := ((d, 0), slabSize n_max)) hw hnU hU hV hb_pos
      (hsafe hdenv))
    (validProg_gmPopSlab (d := d) hw hnU hU hb_pos hloopK.slab_bij hloopK.b_lt hloopK.qb_pos)

theorem validProg_pushBackTailWrite {U V w n_max h_space : ℕ}
    {d : ((ℕ × ℕ) × ℕ) × ℕ} {s : Memory.State}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : U < 2 ^ w) (hV : V ≤ 2 ^ w)
    (hb_pos : 0 < bucketBits n_max)
    (hinv : SlotStoreInv n_max (gmAt (bucketCallBase d) U V w n_max h_space s.mem))
    (hb : bucketCallBucket d < numBuckets n_max)
    (htot : totalSlots n_max (gmAt (bucketCallBase d) U V w n_max h_space s.mem) < n_max) :
    ValidProg w (dictFrontier U V w n_max h_space (bucketCallBase d)) s
      (pushBackTailWriteProg U V w n_max h_space d) := by
  have htail₀ := hinv.multi_tail hb_pos
  have hr_lt := (hinv.multi_r_bounds hb_pos d.1.1.2 hb).1
  have hres_app := (appendTailItemProg_effect hw hb_pos hb s htail₀ hr_lt).1
  validDictProg [pushBackTailWriteProg, pushBackTailWriteGenProg] with [hres_app]
  exacts [by omega, by omega, gmRIdx_lt hb_pos hb]

theorem validProg_pushBackSlot {U V w n_max h_space : ℕ}
    {d : ((ℕ × ℕ) × ℕ) × ℕ} {s : Memory.State}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : U < 2 ^ w) (hV : V ≤ 2 ^ w)
    (hpre : PushBackSlotPre U V w n_max h_space w d s) :
    ValidProg w (dictFrontier U V w n_max h_space (bucketCallBase d)) s
      (pushBackSlotProg U V w n_max h_space d) := by
  rcases d with ⟨⟨⟨base', b'⟩, q_val⟩, v_val⟩
  rcases hpre with ⟨hdenv, hinv, hb, htot, hq_lt, hv_lt⟩
  unfoldDictProg [pushBackSlotProg, pushBackSlotGenProg]
  split_ifs with hb0
  · valid_prog [(by wram_omega : 0 < globalMetaLen n_max),
      (by simpa [totalSlots, hb0] using htot : gmAt base' U V w n_max h_space s.mem 0 < n_max)]
      with [clientState_readGMProg, clientResult_readGMProg]
  · have hb_pos := Nat.pos_of_ne_zero hb0
    obtain ⟨hres1, _, _, _, _, htail1, hslab1, htot1, _, hrb1, hother1, _⟩ :=
      pushBackTailWriteProg_effect hw hb_pos s hinv hb htot hq_lt hv_lt
    valid_prog [validProg_pushBackTailWrite (d := (((base', b'), q_val), v_val))
        hw hnU hU hV hb_pos hinv hb htot] with [hres1]
    exact validProg_promoteSlab (d := (base', b')) hb_pos hdenv
      (promoteSlabInv_of_other_and_tail hb_pos hinv hb htail1 hslab1 (by grind) hother1
        (by grind [totalSlots]))

theorem validProg_popBackSlot {U V w n_max h_space : ℕ}
    {d : ℕ × ℕ} {s : Memory.State}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : U < 2 ^ w) (hV : V ≤ 2 ^ w)
    (hpre : PopBackSlotPre U V w n_max h_space w d s) :
    ValidProg w (dictFrontier U V w n_max h_space d.1) s
      (popBackSlotProg U V w n_max h_space d) := by
  rcases hpre with ⟨hdenv, hinv, hb, hbc⟩
  unfoldDictProg [popBackSlotProg, popBackSlotGenProg]
  split_ifs with hb0
  · valid_prog [(by wram_omega : 0 < globalMetaLen n_max)]
  · have hb_pos := Nat.pos_of_ne_zero hb0
    have hr_idx_lt : 4 + 3 * d.2 + 1 < globalMetaLen n_max := gmRIdx_lt hb_pos hb
    have hq_idx_lt : 4 + 3 * d.2 < globalMetaLen n_max := gmQIdx_lt hb_pos hb
    valid_prog [hinv.multi_tail hb_pos, pos_gmRIdx_of_pos_bCount hb_pos hinv hb hbc]
      with [clientState_readGMProg, clientResult_readGMProg _ hr_idx_lt,
        clientResult_readGMProg _ hq_idx_lt]
    exact validProg_demoteSlab (d := d) hw hnU hU hV hb_pos hdenv
      ((popBackTailRemove_effect hw hb_pos s hinv hb hbc).1 ‹_› ‹_›)

/-! ## Section 4: Micro-Chain Accessors, Prepend/Unlink, and Search Loops -/

-- Specialize parameter projections through their named equations rather than reducing the
-- packed layout when comparing programs and intermediate states.
attribute [local irreducible] mkDictParams

theorem validProg_readLMHead {U V w n_max h_space base b m : ℕ}
    (hw : 0 < w) {s : Memory.State}
    (hb : b < numBuckets n_max) (hm : m < numMicroPerBucket n_max) :
    ValidProg w (dictFrontier U V w n_max h_space base) s
      (readLMHeadProg U V w n_max h_space ((base, b), m)) := by
  validDictProg [readLMHeadProg, readLMHeadGenProg] using [lmHeadIdx_lt hb hm]

theorem validProg_writeLMHead {U V w n_max h_space base b m v : ℕ}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : U < 2 ^ w) {s : Memory.State}
    (hb : b < numBuckets n_max) (hm : m < numMicroPerBucket n_max) :
    ValidProg w (dictFrontier U V w n_max h_space base) s
      (writeLMHeadProg U V w n_max h_space (((base, b), m), v)) := by
  validDictProg [writeLMHeadProg, writeLMHeadGenProg] using [lmHeadIdx_lt hb hm]

theorem validProg_readLMMod4 {U V w n_max h_space c_base base b j : ℕ}
    (hw : 0 < w) (hc : c_base + 3 < 9) {s : Memory.State}
    (hb : b < numBuckets n_max) (hj : j < effBucketCap n_max) :
    ValidProg w (dictFrontier U V w n_max h_space base) s
      (readLMMod4Prog U V w n_max h_space c_base hc ((base, b), j)) := by
  unfoldDictProg [readLMMod4Prog, readLMMod4GenProg]
  split_ifs <;> exact validProg_readLM hw (by omega) (lmSlotIdx_lt hb hj)

theorem validProg_writeLMMod4 {U V w n_max h_space c_base base b j v : ℕ}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : U < 2 ^ w) (hc : c_base + 3 < 9)
    {s : Memory.State}
    (hb : b < numBuckets n_max) (hj : j < effBucketCap n_max) :
    ValidProg w (dictFrontier U V w n_max h_space base) s
      (writeLMMod4Prog U V w n_max h_space c_base hc (((base, b), j), v)) := by
  unfoldDictProg [writeLMMod4Prog, writeLMMod4GenProg]
  split_ifs <;> exact validProg_writeLM hw hnU hU (by omega) (lmSlotIdx_lt hb hj)

theorem validProg_readLMPrev {U V w n_max h_space base b j : ℕ}
    (hw : 0 < w) {s : Memory.State}
    (hb : b < numBuckets n_max) (hj : j < effBucketCap n_max) :
    ValidProg w (dictFrontier U V w n_max h_space base) s
      (readLMPrevProg U V w n_max h_space ((base, b), j)) :=
  validProg_readLMMod4 hw (by decide) hb hj

theorem validProg_writeLMPrev {U V w n_max h_space base b j v : ℕ}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : U < 2 ^ w) {s : Memory.State}
    (hb : b < numBuckets n_max) (hj : j < effBucketCap n_max) :
    ValidProg w (dictFrontier U V w n_max h_space base) s
      (writeLMPrevProg U V w n_max h_space (((base, b), j), v)) :=
  validProg_writeLMMod4 hw hnU hU (by decide) hb hj

theorem validProg_readLMNext {U V w n_max h_space base b j : ℕ}
    (hw : 0 < w) {s : Memory.State}
    (hb : b < numBuckets n_max) (hj : j < effBucketCap n_max) :
    ValidProg w (dictFrontier U V w n_max h_space base) s
      (readLMNextProg U V w n_max h_space ((base, b), j)) :=
  validProg_readLMMod4 hw (by decide) hb hj

theorem validProg_writeLMNext {U V w n_max h_space base b j v : ℕ}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : U < 2 ^ w) {s : Memory.State}
    (hb : b < numBuckets n_max) (hj : j < effBucketCap n_max) :
    ValidProg w (dictFrontier U V w n_max h_space base) s
      (writeLMNextProg U V w n_max h_space (((base, b), j), v)) :=
  validProg_writeLMMod4 hw hnU hU (by decide) hb hj

attribute [local valid_prog]
  validProg_readLMHead validProg_writeLMHead
  validProg_readLMPrev validProg_writeLMPrev
  validProg_readLMNext validProg_writeLMNext

theorem validProg_lmPrepend {U V w n_max h_space : ℕ}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : U < 2 ^ w)
    {d : ((ℕ × ℕ) × ℕ) × ℕ} {s : Memory.State}
    (hpre : LMPrependPre U V w n_max h_space w d s) :
    ValidProg w (dictFrontier U V w n_max h_space (bucketCallBase d)) s
      (lmPrependProg U V w n_max h_space d) := by
  rcases hpre with ⟨_, hb, hm, hj, _, hold⟩
  validDictProg [lmPrependProg, lmPrependGenProg]
  grind

attribute [local valid_prog] validProg_lmPrepend

theorem validProg_lmUnlink {U V w n_max h_space : ℕ}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : U < 2 ^ w)
    {d : ((ℕ × ℕ) × ℕ) × ℕ} {s : Memory.State}
    (hpre : LMUnlinkPre U V w n_max h_space w d s) :
    ValidProg w (dictFrontier U V w n_max h_space (bucketCallBase d)) s
      (lmUnlinkProg U V w n_max h_space d) := by
  rcases hpre with ⟨_, hb, hm, hj, hp, hn⟩
  validDictProg [lmUnlinkProg, lmUnlinkGenProg]
  all_goals grind

attribute [local valid_prog] validProg_lmUnlink

theorem validProg_microStep {U V w n_max h_space : ℕ}
    (hw : 0 < w) {x : (((ℕ × ℕ) × ℕ) × ℕ) × (((ℕ × ℕ) × ℕ) × ℕ)} {s : Memory.State}
    (hpre : MicroStepPre U V w n_max h_space w x s) :
    ValidProg w (dictFrontier U V w n_max h_space (nestedCallBase x)) s
      (microStepProg U V w n_max h_space x) := by
  rcases hpre with ⟨_, hb, _, hj_cap, hj_bc, hinv⟩
  validDictProg [microStepProg, microStepGenProg]
    using [(slotOf_lt_and_injective hinv).1 x.1.1.1.2 hb (x.2.1.1.1 - 1) hj_bc,
      validProg_resolveIndexedSlot (d := (x.1.1.1, x.2.1.1.1 - 1)) hw hinv hb hj_bc hj_cap]

theorem validProg_microLoop {U V w n_max h_space : ℕ}
    (hw : 0 < w) {x : (((ℕ × ℕ) × ℕ) × ℕ) × (((ℕ × ℕ) × ℕ) × ℕ)} {s : Memory.State}
    (hsafe : whileSafe microLoopGuard (microStepProg U V w n_max h_space)
      (MicroStepPre U V w n_max h_space) w x.1 (effBucketCap n_max) x.2 s) :
    ValidProg w (dictFrontier U V w n_max h_space (nestedCallBase x)) s
      (microLoopProg U V w n_max h_space x) := by
  unfoldDictProg [microLoopProg, microLoopGenProg, boundedWhile_microStepGenProg_mk]
  exact validProg_boundedWhile (effBucketCap n_max) x.2 s
    (fun a' _ h => validProg_microStep (x := (x.1, a')) hw h) hsafe

theorem validProg_searchMicroChain {U V w n_max h_space : ℕ}
    (hw : 0 < w) {d : ((ℕ × ℕ) × ℕ) × ℕ} {s : Memory.State}
    (hpre : SearchMicroChainPre U V w n_max h_space w d s) :
    ValidProg w (dictFrontier U V w n_max h_space (bucketCallBase d)) s
      (searchMicroChainProg U V w n_max h_space d) := by
  rcases hpre with ⟨henv, hb, hm, hinv, L, hchain, hc_lt⟩
  validDictProg [searchMicroChainProg, searchMicroChainGenProg]
  exact validProg_microLoop (x := ((d.1, 0), _)) hw
    (searchMicroChainProg_spec henv hb hm hinv hchain hc_lt).2.2.1

attribute [local valid_prog] validProg_searchMicroChain

theorem validProg_ovfStep {U V w n_max h_space : ℕ}
    (hw : 0 < w) (_hb_pos : 0 < bucketBits n_max)
    {x : ((ℕ × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)} {s : Memory.State}
    (hpre : OvfStepPre U V w n_max h_space w x s) :
    ValidProg w (dictFrontier U V w n_max h_space (bucketCallBase x)) s
      (ovfStepProg U V w n_max h_space x) := by
  rcases hpre with ⟨henv, hb, hj_bc, hinv, hp, hb_pos⟩
  validDictProg [ovfStepProg, ovfStepGenProg]
    using [(slotOf_lt_and_injective hinv).1 x.1.1.2 hb x.2.1.1.1.1 hj_bc,
      (validProg_gmResolveOvfStep hw hb_pos hb hj_bc hinv hp).of_le (gmFrontier_dict_eq ..).le]
    with [(clientResult_gmResolveOvfStepProg s hb_pos hb hj_bc hinv hp).1]

theorem validProg_ovfLoop {U V w n_max h_space : ℕ}
    (hw : 0 < w) (hb_pos : 0 < bucketBits n_max)
    {d : (((ℕ × ℕ) × ℕ) × ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ)) × ℕ} {s : Memory.State}
    (hsafe : iterationSafe (ovfStepProg U V w n_max h_space)
      (OvfStepPre U V w n_max h_space) w (loopEnv d) d.2 (loopInit d) s) :
    ValidProg w (dictFrontier U V w n_max h_space (nestedCallBase d)) s
      (ovfLoopProg U V w n_max h_space d) :=
  validProg_iterate d.2 d.1.2 s
    (fun a' _ h => validProg_ovfStep (x := (d.1.1, a')) hw hb_pos h) hsafe

theorem validProg_searchOverflow {U V w n_max h_space : ℕ}
    (hw : 0 < w) {d : (ℕ × ℕ) × ℕ} {s : Memory.State}
    (hpre : SearchOverflowPre U V w n_max h_space w d s) :
    ValidProg w (dictFrontier U V w n_max h_space (dictArgBase d)) s
      (searchOverflowProg U V w n_max h_space d) := by
  rcases hpre with ⟨henv, hb, hinv⟩
  unfoldDictProg [searchOverflowProg, searchOverflowGenProg]
  refine validProg_ite (fun _ => validProg_pure _) fun hb0 =>
    validProg_bind ((validProg_gmInitOvfSearch hw (Nat.pos_of_ne_zero hb0) hb hinv).of_le
      (gmFrontier_dict_eq ..).le) ?_
  rw [clientState_gmInitOvfSearchProg]
  exact validProg_bind (validProg_ovfLoop (d := ((d, _), _)) hw (Nat.pos_of_ne_zero hb0)
    ((searchOverflowProg_spec henv hb hinv).2.2.1 (Nat.pos_of_ne_zero hb0))) (validProg_pure _)

theorem validProg_searchBucket {U V w n_max h_space : ℕ}
    {d : ((ℕ × ℕ) × ℕ) × ℕ} {s : Memory.State}
    (hpre : SearchMicroChainPre U V w n_max h_space w d s) :
    ValidProg w (dictFrontier U V w n_max h_space (bucketCallBase d)) s
      (searchBucketProg U V w n_max h_space d) := by
  obtain ⟨L, hchain, hc_lt⟩ := hpre.chain_exists
  validDictProg [searchBucketProg, searchBucketGenProg]
    using [(dictEnvGen_mk_bounds hpre.env).1,
      validProg_searchOverflow (d := d.1) (dictEnvGen_mk_bounds hpre.env).1
        ⟨hpre.env, hpre.bucket_lt, hpre.slotStoreInv⟩]
    with [(searchMicroChainProg_spec hpre.env hpre.bucket_lt hpre.micro_lt
      hpre.slotStoreInv hchain hc_lt).1]

attribute [local valid_prog] validProg_searchBucket

private theorem searchBucket_found_slot_lt {U V w n_max h_space : ℕ}
    {d : ((ℕ × ℕ) × ℕ) × ℕ} {s : Memory.State}
    (hpre : SearchMicroChainPre U V w n_max h_space w d s)
    (hf1 : ((Memory.spec 0).clientResult s (searchBucketProg U V w n_max h_space d)).1.1 = 1) :
    ((Memory.spec 0).clientResult s (searchBucketProg U V w n_max h_space d)).2 < n_max := by
  obtain ⟨_, hchain, hc_lt⟩ := hpre.chain_exists
  have hspec := (searchBucketProg_spec hpre.env hpre.bucket_lt hpre.micro_lt
    hpre.slotStoreInv hchain hc_lt).2.2
  split_ifs at hspec
  exacts [hspec.2.2.2.2 ▸ (slotOf_lt_and_injective hpre.slotStoreInv).1 _ hpre.bucket_lt _
    hspec.2.1, by grind]

private theorem clientState_searchBucket_of_pre {U V w n_max h_space : ℕ}
    {d : ((ℕ × ℕ) × ℕ) × ℕ} {s : Memory.State}
    (hpre : SearchMicroChainPre U V w n_max h_space w d s) :
    (Memory.spec 0).clientState s (searchBucketProg U V w n_max h_space d) = s := by
  obtain ⟨_, hchain, hc_lt⟩ := hpre.chain_exists
  exact (searchBucketProg_spec hpre.env hpre.bucket_lt hpre.micro_lt hpre.slotStoreInv
    hchain hc_lt).1

theorem validProg_queryBody {U V w n_max h_space : ℕ}
    (hw : 0 < w) {d : ((ℕ × ℕ) × ℕ) × ℕ} {s : Memory.State}
    (hpre : SearchMicroChainPre U V w n_max h_space w d s) :
    ValidProg w (dictFrontier U V w n_max h_space (bucketCallBase d)) s
      (queryBodyProg U V w n_max h_space d) := by
  validDictProg [queryBodyProg, queryBodyGenProg] with [clientState_searchBucket_of_pre hpre]
  exact searchBucket_found_slot_lt hpre ‹_›

/-! ## Section 5: Chain Prepend/Unlink, Insert, and Delete Operations -/

theorem validProg_prependIfIndexed {U V w n_max h_space : ℕ}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : U < 2 ^ w)
    {d : ((ℕ × ℕ) × ℕ) × ℕ} {s : Memory.State}
    (hpre : PrependIfIndexedPre U V w n_max h_space w d s) :
    ValidProg w (dictFrontier U V w n_max h_space (bucketCallBase d)) s
      (prependIfIndexedProg U V w n_max h_space d) := by
  rcases hpre with ⟨hdenv, hb, hm, hold⟩
  validDictProg [prependIfIndexedProg, prependIfIndexedGenProg]
  exact ⟨hdenv, hb, hm, by omega, by omega, hold⟩

theorem validProg_unlinkIfIndexed {U V w n_max h_space : ℕ}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : U < 2 ^ w)
    {d : ((ℕ × ℕ) × ℕ) × ℕ} {s : Memory.State}
    (hpre : UnlinkIfIndexedPre U V w n_max h_space w d s) :
    ValidProg w (dictFrontier U V w n_max h_space (bucketCallBase d)) s
      (unlinkIfIndexedProg U V w n_max h_space d) := by
  rcases hpre with ⟨hdenv, hb, hm, hbound⟩
  validDictProg [unlinkIfIndexedProg, unlinkIfIndexedGenProg]
  exact ⟨hdenv, hb, hm, by omega, (hbound (by omega)).1, (hbound (by omega)).2⟩

theorem validProg_readTotalSlots {U V w n_max h_space : ℕ}
    (hw : 0 < w) {base : ℕ} {s : Memory.State} :
    ValidProg w (dictFrontier U V w n_max h_space base) s
      (readTotalSlotsProg U V w n_max h_space base) := by
  unfoldDictProg [readTotalSlotsProg, readTotalSlotsGenProg]
  split_ifs <;> valid_prog [(by wram_omega : 0 < globalMetaLen n_max),
    (by wram_omega : 1 < globalMetaLen n_max)]

attribute [local valid_prog] validProg_readTotalSlots

theorem validProg_copyLastPayload {U V w n_max h_space : ℕ}
    (hw : 0 < w) (hU : U < 2 ^ w) (hV : V ≤ 2 ^ w)
    {d : (ℕ × ℕ) × ℕ} {s : Memory.State}
    (hpre : CopyLastPayloadPre U V w n_max h_space w d s) :
    ValidProg w (dictFrontier U V w n_max h_space (dictArgBase d)) s
      (copyLastPayloadProg U V w n_max h_space d) := by
  rcases hpre with ⟨_, hinv, hb, hbc, hdst⟩
  validDictProg [copyLastPayloadProg, copyLastPayloadGenProg]
    using [hU.le, (validProg_gmLastSlotOf hw hinv hb).of_le (gmFrontier_dict_eq ..).le,
      (slotOf_lt_and_injective hinv).1 (dictArgIdx d) hb _ (Nat.sub_lt hbc Nat.one_pos)]
    with [clientResult_gmLastSlotOfProg s hinv hb hbc, clientState_readQuotProg,
      clientState_readValProg]

theorem validProg_insertNew {U V w n_max h_space : ℕ}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : U < 2 ^ w) (hV : V ≤ 2 ^ w)
    {d : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ} {s : Memory.State}
    (hpre : InsertNewPre U V w n_max h_space w d s) :
    ValidProg w (dictFrontier U V w n_max h_space (nestedCallBase d)) s
      (insertNewProg U V w n_max h_space d) := by
  rcases hpre with ⟨hdenv, hb, hm, hq_lt, hv_lt, hinv, hold⟩
  validDictProg [insertNewProg, insertNewGenProg]
    using [(validProg_gmReadBucketCount hw hb).of_le (gmFrontier_dict_eq ..).le,
      validProg_pushBackSlot (d := d.1)]
  exacts [⟨hdenv, hinv, hb, ‹_›, hq_lt, hv_lt⟩,
    validProg_prependIfIndexed (d := ((d.1.1.1, d.2), _)) hw hnU hU
      ⟨hdenv, hb, hm, (pushBackSlotProg_effect hw s hinv hb ‹_› hq_lt hv_lt).2.2.1 ▸ hold⟩]

attribute [local valid_prog] validProg_insertNew

theorem validProg_insertBody {U V w n_max h_space : ℕ}
    (hw : 0 < w) (hnU : n_max ≤ U) (hU : U < 2 ^ w) (hV : V ≤ 2 ^ w)
    {d : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ} {s : Memory.State}
    (hpre : InsertBodyPre U V w n_max h_space w d s) :
    ValidProg w (dictFrontier U V w n_max h_space (nestedCallBase d)) s
      (insertBodyProg U V w n_max h_space d) := by
  rcases hpre with ⟨hsb_pre, hq_lt, hv_lt⟩
  obtain ⟨_, hchain, _⟩ := hsb_pre.chain_exists
  validDictProg [insertBodyProg, insertBodyGenProg]
    using [validProg_searchBucket (d := (d.1.1, d.2)) hsb_pre]
    with [clientState_searchBucket_of_pre hsb_pre]
  exacts [searchBucket_found_slot_lt hsb_pre ‹_›,
    ⟨hsb_pre.env, hsb_pre.bucket_lt, hsb_pre.micro_lt, hq_lt, hv_lt,
      hsb_pre.slotStoreInv, hchain.head_le_cap⟩]

theorem validProg_deletePrep {U V w n_max h_space : ℕ}
    (hw : 0 < w) {d : ((ℕ × ℕ) × ℕ) × ℕ} {s : Memory.State}
    (hpre : SearchMicroChainPre U V w n_max h_space w d s) :
    ValidProg w (dictFrontier U V w n_max h_space (bucketCallBase d)) s
      (deletePrepProg U V w n_max h_space d) := by
  validDictProg [deletePrepProg, deletePrepGenProg]
    using [(validProg_gmLastSlotOf hw hpre.slotStoreInv hpre.bucket_lt).of_le
      (gmFrontier_dict_eq ..).le]
    with [clientState_searchBucket_of_pre hpre]
  have hbc := searchBucketProg_found_imp_pos_bCount hpre ‹_›
  rw [clientResult_gmLastSlotOfProg s hpre.slotStoreInv hpre.bucket_lt hbc, gmSliceAt_dict_eq]
  exact (slotOf_lt_and_injective hpre.slotStoreInv).1 _ hpre.bucket_lt _
    (Nat.sub_lt hbc Nat.one_pos)

theorem validProg_deleteSwap {U V w n_max h_space : ℕ}
    {d : DeleteSwapArgs} {s : Memory.State}
    (hpre : DeleteSwapPre U V w n_max h_space w d s) :
    ValidProg w (dictFrontier U V w n_max h_space d.base) s
      (deleteSwapProg U V w n_max h_space d) := by
  obtain ⟨hw, hnU, hU, hV⟩ := dictEnvGen_mk_bounds hpre.1
  validDictProg [deleteSwapProg, deleteSwapGenProg]
    using [validProg_unlinkIfIndexed hw hnU hU (deleteSwapPre_steps hpre).1,
      validProg_copyLastPayload hw hU hV (deleteSwapPre_steps hpre).2.1,
      validProg_prependIfIndexed hw hnU hU (deleteSwapPre_steps hpre).2.2]

theorem validProg_deleteFound {U V w n_max h_space : ℕ}
    {d : DeleteFoundArgs} {s : Memory.State}
    (hpre : DeleteFoundPre U V w n_max h_space w d s) :
    ValidProg w (dictFrontier U V w n_max h_space d.base) s
      (deleteFoundProg U V w n_max h_space d) := by
  obtain ⟨hw, hnU, hU, hV⟩ := dictEnvGen_mk_bounds hpre.1
  obtain ⟨hu_pre, hgm_u, hpop_no, hswap_branch⟩ := deleteFoundPre_steps hpre
  unfoldDictProg [deleteFoundProg, deleteFoundGenProg]
  refine validProg_bind (validProg_unlinkIfIndexed hw hnU hU hu_pre) <|
    validProg_bind ((validProg_gmReadBucketCount hw hpre.2.2.1).of_le (gmFrontier_dict_eq ..).le) ?_
  rw [clientState_gmReadBucketCountProg, clientResult_gmReadBucketCountProg _ hpre.2.2.1,
    gmSliceAt_dict_eq, hgm_u]
  exact validProg_ite
    (fun hc => validProg_bind (validProg_deleteSwap (hswap_branch hc).1)
      (validProg_popBackSlot hw hnU hU hV (hswap_branch hc).2))
    (fun _ => validProg_popBackSlot hw hnU hU hV hpop_no)

theorem validProg_deleteFinish {U V w n_max h_space : ℕ}
    {d : DeleteFinishArgs} {s : Memory.State}
    (hpre : DeleteFinishPre U V w n_max h_space w d s) :
    ValidProg w (dictFrontier U V w n_max h_space d.base) s
      (deleteFinishProg U V w n_max h_space d) := by
  unfoldDictProg [deleteFinishProg, deleteFinishGenProg]
  exact validProg_ite (fun h => validProg_deleteFound (hpre.2 h)) (fun _ => validProg_pure ())

end Cslib.DataStructure.Dictionary.WordRAM.Succinct
