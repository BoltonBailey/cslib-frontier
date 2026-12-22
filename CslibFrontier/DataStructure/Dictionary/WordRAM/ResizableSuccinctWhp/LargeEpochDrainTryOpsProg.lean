/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochBTreeOpsProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochTierProg
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochBpOpsProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochBufOpsProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochShadowCommitProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochTrySaltBaseProg

/-!
# Large-Epoch Salt-Search Check and Slot-Scan (`LargeEpochDrainTryOpsProg`)

Word-RAM realization layer ([BenderFarachColtonKuszmaulKuszmaul2024], Sections 5–6) toward
`#5356` and `#3167`, built atop `LargeEpochTierProg`, `LargeEpochBTreeOpsProg`,
`LargeEpochBufOpsProg`, `LargeEpochBpOpsProg`, and `LargeEpochTrySaltBaseProg`. Implements the
read-only `drainPos` collision checker and per-slot candidate salt-search scanner:

* `DrainTryCheckDpPre`, `DrainTryCheckDpOut`, `drainTryCheckDpProg`: checks whether the current
  `drainPos` slot in `BufOld` belongs to `tryBkt` and already collides in the candidate B+-tree
  `tryRole`, certified with `Memory.FramedTriple` (`cost ≤ 424 + 4 * dTab * (cTab + 2)`, `S = ∅`)
  and `RealizesBounded .exact` (`¬ReadsWidth`).
* `DrainTryScanSlotArgs`, `DrainTryScanSlotPre`, `DrainTryScanOut`, `drainTryScanSlotProg`: scans
  one bucket slot `tp < bp.bktCount tryBkt` during candidate salt search, either skipping it,
  inserting it into `tryRole`, or advancing `trySalt` with a genuine distinct-key collision
  witness via `advanceTrySaltProg`, certified with `Memory.FramedTriple`
  (`cost ≤ 3110 + 6 * dTab * (cTab + 2)`) and `RealizesBounded .exact` (`¬ReadsWidth`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.DrainTryCheckDpPre`,
  `DrainTryCheckDpOut`, `drainTryCheckDpProg`: safety precondition, postcondition predicate, and
  non-exposed `@[irreducible]` read-only `drainPos` collision checker.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.DrainTryScanSlotArgs`,
  `DrainTryScanSlotPre`, `DrainTryScanOut`, `drainTryScanSlotProg`: flat 3-word
  `word_enc_structure` argument record, safety precondition, postcondition predicate, and
  non-exposed `@[irreducible]` bucket-slot scan helper.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.drainTryCheckDpProg_framedTriple`,
  `realizesBounded_drainTryCheckDp`: `Memory.FramedTriple` (`S = ∅`) and `RealizesBounded .exact`
  certificates for `drainTryCheckDpProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.drainTryScanSlotProg_framedTriple`,
  `realizesBounded_drainTryScanSlot`: `Memory.FramedTriple` and `RealizesBounded .exact`
  certificates for `drainTryScanSlotProg`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 5–6][BenderFarachColtonKuszmaulKuszmaul2024]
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

/-! ## Section 1: `drainPos` Collision Check (`drainTryCheckDpProg`) -/

private structure DrainTryDpInnerArgs where
  pBase : ℕ
  b : ℕ
  loc : ℕ
  ts : ℕ
  deriving DecidableEq

private word_enc_structure encDrainTryDpInnerArgs : DrainTryDpInnerArgs where
  pBase : wordWords, b : wordWords, loc : wordWords, ts : wordWords

private instance : WordEncoding DrainTryDpInnerArgs := ⟨4, encDrainTryDpInnerArgs⟩

private def DrainTryDpInnerPre (w : ℕ) (args : DrainTryDpInnerArgs) (s : Memory.State) : Prop :=
  ∃ (slackCur : ℕ) (fl : FastEpochLayout) (bp : BlockPoolState) (slack : ℕ)
    (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
    (s_abs : Fin fl.U → Option (Fin fl.V)),
    fl.pBase = args.pBase ∧ fl.Valid w s.frontier ∧
    FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs ∧
    (extractFastMeta fl s.mem).tryAct = 1 ∧
    args.b = (extractFastMeta fl s.mem).tryBkt ∧
    args.ts = (extractFastMeta fl s.mem).trySalt

private def drainTryCheckDpInnerProg : DrainTryDpInnerArgs → Memory.Prog ℕ
  | args => do
    let cnt ← fastReadBktCntProg (args.pBase, args.b)
    if args.loc < cnt then do
      let (q, _v) ← fastBpReadAtProg (args.pBase, (args.b, args.loc))
      let uVal ← fastFeistelReconProg (args.pBase, (args.b, q))
      let fpDp ← fastFpHashProg (args.pBase, (args.ts, uVal))
      let cRole ← fastReadBktLaneProg (args.pBase, (args.b, 12))
      let tRole ← tryRoleProg cRole
      let (hit, _loc') ← fastBTreeLookupProg ⟨args.pBase, args.b, tRole, fpDp⟩
      pure hit
    else
      pure 0

private theorem dp_tryIns_le {fl : FastEpochLayout} {bp : BlockPoolState}
    {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {mem : ℕ → ℕ} {hsalt : ∀ b < numBucketsWhp fl.N, _} {mapBTree : ℕ → ℕ → Option ℕ}
    (ht_inv : FastTrySaltInv fl bp θ_bkt θ_fp mem hsalt mapBTree) :
    (extractFastMeta fl mem).tryIns ≤ 8 * slabScale fl.N ^ 12 := by
  have hwork := ht_inv.work_le
  omega

private theorem drainTryCheckDpInnerProg_framedTriple {slackCur : ℕ} {fl : FastEpochLayout}
    {bp : BlockPoolState} {w slack loc : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N}
    {θ_fp : FpSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {s₀ : Memory.State} {curTr oldTr : BufTrie} {mapCur mapOld : ℕ → Option (ℕ × ℕ)}
    {mapBTree : ℕ → ℕ → Option ℕ} {hsalt : ∀ b < numBucketsWhp fl.N, _}
    (hv : fl.Valid w s₀.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s₀.mem s_abs)
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp s₀.mem hsalt curTr oldTr mapCur mapOld
      mapBTree)
    (hta1 : (extractFastMeta fl s₀.mem).tryAct = 1)
    (hloc : loc < bp.bktCount (extractFastMeta fl s₀.mem).tryBkt)
    {u : Fin fl.U}
    (hu : fastKeyAt fl bp θ_bkt s₀.mem (extractFastMeta fl s₀.mem).tryBkt loc = u.val) :
    let fm := extractFastMeta fl s₀.mem
    let b := fm.tryBkt
    ∃ (hs_t : fm.trySalt < sMaxWhp fl.c fl.N) (tryMap : ℕ → Option ℕ) (slTry : BTreeSlice),
      (fl.btL.toSliceRef b (tryRoleOf (fm.curRole b))).MemRep fl.btL.nSlice slTry s₀.mem ∧
      ValidWhpSlice fl.N fm.tryIns slTry tryMap ∧
      (∀ fp loc', tryMap fp = some loc' →
        loc' < bp.bktCount b ∧ ∃ u' : Fin fl.U,
          fastKeyAt fl bp θ_bkt s₀.mem b loc' = u'.val ∧
          mapBTree b (fpHash fl.c fl.U fl.N θ_fp ⟨fm.bktSalt b, hsalt b
            (htiers.try_inv hta1).tryBkt_lt⟩ u') = some loc' ∧
          fpHash fl.c fl.U fl.N θ_fp ⟨fm.trySalt, hs_t⟩ u' = fp) ∧
      Memory.FramedTriple w s₀
        (drainTryCheckDpInnerProg ⟨fl.pBase, b, loc, fm.trySalt⟩)
        (394 + 4 * dTabWhp fl.c * (cTabWhp fl.c + 2)) ∅ fun hit t =>
          t = s₀ ∧
          match tryMap (fpHash fl.c fl.U fl.N θ_fp ⟨fm.trySalt, hs_t⟩ u) with
          | some _ => hit = 1
          | none => hit = 0 := by
  dsimp only
  set fm := extractFastMeta fl s₀.mem
  set b := fm.tryBkt
  have ht_inv := htiers.try_inv hta1
  have hb := ht_inv.tryBkt_lt
  have hs_t := ht_inv.trySalt_lt
  obtain ⟨slTry, tryMap, hrepT, hvT, hsT, -⟩ := ht_inv.slice_refines
  refine ⟨hs_t, tryMap, slTry, hrepT, hvT, fun fp' loc' hm => ?_, ?_⟩
  · obtain ⟨hl', u', hk', hmb', hfp'⟩ := hsT fp' loc' hm
    exact ⟨hl'.trans_le ht_inv.tryPos_le, u', hk', hmb', hfp'⟩
  · have hr := hinv.ready hv rfl
    obtain ⟨u', _, hu_val, _, _, hq_u, _⟩ := hinv.bktSlot_refines hb hloc
    obtain rfl : u' = u := Fin.ext (hu_val.trans hu)
    have hq_lt := hq_u ▸ keyQuotient_lt_two_pow_quotBitsWhp hv.N_le_U u'
    have h12 := readPacked_curRole_eq (fl := fl) (mem := s₀.mem) hb
    have hcnt := fastReadBktCntProg_framedTriple hr hinv.bp_inv.1 hb
    have hbp := fastBpReadAtProg_framedTriple hr hinv.bp_inv hb hloc
    have hrec := fastFeistelReconProg_framedTriple hr hq_lt hinv.seed_bkt
      (bkt := b) (q_val := (fl.sysL.bpPairAt bp s₀.mem b loc).1)
    have hfp := fastFpHashProg_framedTriple hr hinv.seed_fp ⟨fm.trySalt, hs_t⟩ u'
    have hrl12 := fastReadBktLaneProg_framedTriple hr hb (by decide : 12 < 16)
    have htr := tryRoleProg_ft (w := w) (r := fm.curRole b) (s := s₀)
    have hlk := fastBTreeLookupProg_framedTriple
      (args := ⟨fl.pBase, b, tryRoleOf (fm.curRole b),
        fpHash fl.c fl.U fl.N θ_fp ⟨fm.trySalt, hs_t⟩ u'⟩)
      hr rfl hb (tryRoleOf_lt_and_ne _).1 (dp_tryIns_le ht_inv) hrepT hvT
      (fpHash_lt fl.c fl.U fl.N θ_fp ⟨fm.trySalt, hs_t⟩ u')
    have hu_rec : feistelReconstruct (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) b
        (fl.sysL.bpPairAt bp s₀.mem b loc).1 = u'.val := hu_val.symm
    dsimp only at hloc hu_rec hlk
    unfold drainTryCheckDpInnerProg
    eapply Memory.FramedTriple.mono (hQ := fun _ _ => id)
    · framed_triple_step
      dsimp only
      rw [ite_eq_left hloc]
      repeat' framed_triple_step [hu_rec, h12]
      cases htm : tryMap (fpHash fl.c fl.U fl.N θ_fp ⟨fm.trySalt, hs_t⟩ u')
      all_goals exact ⟨rfl, rfl⟩
    · simp only [Nat.mul_assoc]
      omega

private theorem realizesBounded_drainTryCheckDpInner :
    RealizesBounded .exact drainTryCheckDpInnerProg
      (WordEncoding.encode (α := DrainTryDpInnerArgs)) (WordEncoding.encode (α := ℕ))
      DrainTryDpInnerPre (fun _ _ => 0) := by
  have hrc := realizesBounded_fastReadBktCnt
  have hra := realizesBounded_fastBpReadAt
  have hfr := realizesBounded_fastFeistelRecon
  have hfp := realizesBounded_fastFpHash
  have hrl := realizesBounded_fastReadBktLane
  have htr := realizesBounded_tryRole
  have hbl := realizesBounded_fastBTreeLookup
  realize
  all_goals
    rcases d with ⟨pBase, b, loc, ts⟩
    obtain ⟨slackCur, fl, bp, slack, θ_bkt, θ_fp, s_abs, rfl, hv, hinv, hta1, rfl, rfl⟩ := h
    obtain ⟨_, _, _, _, _, htiers⟩ := hinv.tiers
    have ht_inv := htiers.try_inv hta1
    have hb := ht_inv.tryBkt_lt
    have hr := hinv.ready hv rfl
    obtain ⟨hcnt_r, hcnt_s⟩ := client_of_load_framedTriple
      (fastReadBktCntProg_framedTriple hr hinv.bp_inv.1 hb)
    simp only [StateTransitionSpec.clientResult, hcnt_r, hcnt_s] at *
    first
    | exact hv.fits_of_lt_2048 (by decide)
    | exact ⟨fl, bp, rfl, hr, hinv.bp_inv.1, hinv.bp_inv.2.1.core, hb⟩
    | (have hloc : loc < bp.bktCount (extractFastMeta fl s.mem).tryBkt := by assumption
       have hs_t := ht_inv.trySalt_lt
       obtain ⟨slTry, tryMap, hrepT, hvT, -⟩ := ht_inv.slice_refines
       obtain ⟨u, _, _, h1_r, h1_s, h2_r, h2_s, _, _, h4_r, h4_s, h3_r, h3_s⟩ :=
         fastBktSlotEval_setup hv hinv hb hloc hs_t
       obtain ⟨h5_r, h5_s⟩ := client_of_load_framedTriple
         (tryRoleProg_ft (w := w) (r := (extractFastMeta fl s.mem).curRole
           (extractFastMeta fl s.mem).tryBkt) (s := s))
       simp only [StateTransitionSpec.clientResult,
         h1_r, h1_s, h2_r, h2_s, h3_r, h3_s, h4_r, h4_s, h5_r, h5_s] at *
       first
       | exact ⟨fl, rfl, hr⟩
       | exact ⟨fl, bp, rfl, hr, hinv.bp_inv.1, hinv.bp_inv.2.1.core, hb, hloc⟩
       | exact ⟨fl, (extractFastMeta fl s.mem).tryIns, slTry, tryMap, rfl, hr, hb,
           (tryRoleOf_lt_and_ne _).1, dp_tryIns_le ht_inv, hrepT, hvT,
           fpHash_lt fl.c fl.U fl.N θ_fp ⟨(extractFastMeta fl s.mem).trySalt, hs_t⟩ u⟩)

/-- Read-only check during active candidate salt search (`tryAct = 1`): returns `0` iff
`drainPos` in `BufOld` either is inactive, lies in another bucket, or does not collide with
`tryRole` under `trySalt`; returns `1` with a genuine distinct-key collision witness otherwise
(`cost ≤ 424 + 4 * dTabWhp c * (cTabWhp c + 2)`, `S = ∅`, `¬ReadsWidth`). -/
@[irreducible] def drainTryCheckDpProg (pBase : ℕ) : Memory.Prog ℕ := do
  let curR ← fastReadMetaProg (pBase, 3)
  let dp ← fastReadMetaProg (pBase, 5)
  let b ← fastReadMetaProg (pBase, 7)
  let ts ← fastReadMetaProg (pBase, 8)
  if curR < 2 then do
    let res ← fastBufCheckSlotProg ⟨pBase, 1 - curR, dp⟩
    if res.hit = 1 ∧ res.b = b then
      drainTryCheckDpInnerProg ⟨pBase, b, res.loc, ts⟩
    else
      pure 0
  else
    pure 0

/-- Parameter-free Word-RAM safety precondition for `drainTryCheckDpProg`. -/
@[expose] def DrainTryCheckDpPre (w pBase : ℕ) (s : Memory.State) : Prop :=
  ∃ (slackCur : ℕ) (fl : FastEpochLayout) (bp : BlockPoolState) (slack : ℕ)
    (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
    (s_abs : Fin fl.U → Option (Fin fl.V)),
    fl.pBase = pBase ∧ fl.Valid w s.frontier ∧
    FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs ∧
    (extractFastMeta fl s.mem).tryAct = 1

/-- Postcondition predicate for `drainTryCheckDpProg`: either `coll = 0` with non-collision across
all valid `BufOld` models at `drainPos`, or `coll = 1` with `drainPos` mapping in every valid
`BufOld` model to a key `u` in bucket `tryBkt` that hits in candidate tree `tryRole` under
`trySalt` and collides with a distinct live key `v` in bucket `tryBkt` under `trySalt`. -/
@[expose] def DrainTryCheckDpOut (fl : FastEpochLayout) (bp : BlockPoolState)
    (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
    (s_abs : Fin fl.U → Option (Fin fl.V)) (s₀ : Memory.State) (coll : ℕ) : Prop :=
  let fm := extractFastMeta fl s₀.mem
  let b := fm.tryBkt
  (coll = 0 ∧ ∀ (oldTr : BufTrie),
      (fl.trieL.toBufRt (1 - fm.curBufRole)).MemRep oldTr s₀.mem →
      (∀ u, oldTr.nodeAlloc ≤ u → oldTr.nodeLeafItem u = 0) →
      ∀ loc_dp (u_dp : Fin fl.U),
        bufCheckSlot oldTr fm.drainPos = some (b, loc_dp) →
        fastKeyAt fl bp θ_bkt s₀.mem b loc_dp = u_dp.val →
        ∃ hs_t : fm.trySalt < sMaxWhp fl.c fl.N,
          (Memory.spec 0).clientResult s₀
            (fastBTreeLookupProg ⟨fl.pBase, b, tryRoleOf (fm.curRole b),
              fpHash fl.c fl.U fl.N θ_fp ⟨fm.trySalt, hs_t⟩ u_dp⟩) = (0, 0)) ∨
  (coll = 1 ∧ ∃ (hs_t : fm.trySalt < sMaxWhp fl.c fl.N) (u v : Fin fl.U),
      u ≠ v ∧ s_abs u ≠ none ∧ s_abs v ≠ none ∧
      feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val = b ∧
      feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) v.val = b ∧
      fpHash fl.c fl.U fl.N θ_fp ⟨fm.trySalt, hs_t⟩ u =
        fpHash fl.c fl.U fl.N θ_fp ⟨fm.trySalt, hs_t⟩ v ∧
      (∀ (oldTr : BufTrie),
        (fl.trieL.toBufRt (1 - fm.curBufRole)).MemRep oldTr s₀.mem →
        (∀ u', oldTr.nodeAlloc ≤ u' → oldTr.nodeLeafItem u' = 0) →
        ∃ loc_dp, bufCheckSlot oldTr fm.drainPos = some (b, loc_dp) ∧
          fastKeyAt fl bp θ_bkt s₀.mem b loc_dp = u.val) ∧
      ∃ loc_hit, (Memory.spec 0).clientResult s₀
        (fastBTreeLookupProg ⟨fl.pBase, b, tryRoleOf (fm.curRole b),
          fpHash fl.c fl.U fl.N θ_fp ⟨fm.trySalt, hs_t⟩ u⟩) = (1, loc_hit))

private theorem bufCheckSlot_eq_of_memRep {fl : FastEpochLayout} {w role id : ℕ}
    {tr₁ tr₂ : BufTrie} {s : Memory.State} (hr : FastLayoutReady w fl s) (hrole : role < 2)
    (hrep₁ : (fl.trieL.toBufRt role).MemRep tr₁ s.mem)
    (hzero₁ : ∀ u, tr₁.nodeAlloc ≤ u → tr₁.nodeLeafItem u = 0)
    (hrep₂ : (fl.trieL.toBufRt role).MemRep tr₂ s.mem)
    (hzero₂ : ∀ u, tr₂.nodeAlloc ≤ u → tr₂.nodeLeafItem u = 0) :
    bufCheckSlot tr₁ id = bufCheckSlot tr₂ id := by
  have h1 := (client_of_load_framedTriple
    ((fastBufCheckSlotProg_framedTriple (args := ⟨fl.pBase, role, id⟩) hr rfl hrole hrep₁
      hzero₁).mono le_rfl fun _ _ h => ⟨h.2, h.1⟩)).1
  have h2 := (client_of_load_framedTriple
    ((fastBufCheckSlotProg_framedTriple (args := ⟨fl.pBase, role, id⟩) hr rfl hrole hrep₂
      hzero₂).mono le_rfl fun _ _ h => ⟨h.2, h.1⟩)).1
  have heq := h1.symm.trans h2
  cases c1 : bufCheckSlot tr₁ id <;> cases c2 : bufCheckSlot tr₂ id <;>
    simp only [c1, c2, Option.elim_none, Option.elim_some] at heq
  · rfl
  · nomatch FastBufLookupResult.mk.inj heq
  · nomatch FastBufLookupResult.mk.inj heq
  · have hinj := FastBufLookupResult.mk.inj heq
    exact congrArg some (Prod.ext hinj.2.1 hinj.2.2)

private theorem drainTryCheckDp_hit_spec {slackCur : ℕ} {fl : FastEpochLayout}
    {bp : BlockPoolState} {w slack b_dp loc_dp : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N}
    {θ_fp : FpSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {s₀ : Memory.State} {curTr oldTr : BufTrie} {mapCur mapOld : ℕ → Option (ℕ × ℕ)}
    {mapBTree : ℕ → ℕ → Option ℕ} {hsalt : ∀ b < numBucketsWhp fl.N, _}
    (hv : fl.Valid w s₀.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s₀.mem s_abs)
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp s₀.mem hsalt curTr oldTr mapCur mapOld
      mapBTree)
    (hta1 : (extractFastMeta fl s₀.mem).tryAct = 1)
    (hchk : bufCheckSlot oldTr (extractFastMeta fl s₀.mem).drainPos = some (b_dp, loc_dp))
    (hbb : b_dp = (extractFastMeta fl s₀.mem).tryBkt) :
    Memory.FramedTriple w s₀
      (drainTryCheckDpInnerProg
        ⟨fl.pBase, (extractFastMeta fl s₀.mem).tryBkt, loc_dp,
          (extractFastMeta fl s₀.mem).trySalt⟩)
      (394 + 4 * dTabWhp fl.c * (cTabWhp fl.c + 2)) ∅ fun coll t =>
        t = s₀ ∧ DrainTryCheckDpOut fl bp θ_bkt θ_fp s_abs s₀ coll := by
  subst hbb
  set fm := extractFastMeta fl s₀.mem
  set b := fm.tryBkt
  have hr := hinv.ready hv rfl
  have ht_inv := htiers.try_inv hta1
  have hb := ht_inv.tryBkt_lt
  have hh := htiers.old_half
  rw [ite_eq_left ht_inv.subStep_lt] at hh
  obtain ⟨hv_old, _, _, _, _, hold_snd⟩ := hh
  obtain ⟨_, rk_dp, _, _, hmo_dp⟩ := hv_old.checkSlot_some hchk
  obtain ⟨_, _, hloc_dp, u_dp, hrk_dp, hk_dp⟩ := hold_snd rk_dp b loc_dp hmo_dp
  obtain ⟨hs_t, tryMap, slTry, hrepT, hvT, hsT, hinner⟩ :=
    drainTryCheckDpInnerProg_framedTriple hv hinv htiers hta1 hloc_dp hk_dp
  have hlk := (client_of_load_framedTriple (fastBTreeLookupProg_framedTriple
    (args := ⟨fl.pBase, b, tryRoleOf (fm.curRole b),
      fpHash fl.c fl.U fl.N θ_fp ⟨fm.trySalt, hs_t⟩ u_dp⟩) hr rfl hb
    (tryRoleOf_lt_and_ne _).1 (dp_tryIns_le ht_inv) hrepT hvT
    (fpHash_lt fl.c fl.U fl.N θ_fp ⟨fm.trySalt, hs_t⟩ u_dp))).1
  have hopt_eq (oldTr' : BufTrie)
      (hrep' : (fl.trieL.toBufRt (1 - fm.curBufRole)).MemRep oldTr' s₀.mem)
      (hzero' : ∀ u, oldTr'.nodeAlloc ≤ u → oldTr'.nodeLeafItem u = 0) :=
    bufCheckSlot_eq_of_memRep (id := fm.drainPos) hr
      (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by decide))
      htiers.old_mem_rep hv_old.bounds.2.1 hrep' hzero'
  refine hinner.mono le_rfl fun res t ⟨ht, hres⟩ => ⟨ht, ?_⟩
  cases htm : tryMap (fpHash fl.c fl.U fl.N θ_fp ⟨fm.trySalt, hs_t⟩ u_dp) with
  | none =>
    rw [htm] at hres
    refine Or.inl ⟨hres, fun oldTr' hrep' hzero' loc' u' hchk' hk' => ?_⟩
    obtain rfl : loc' = loc_dp :=
      (Prod.mk.inj (Option.some.inj (hchk'.symm.trans (hopt_eq oldTr' hrep' hzero' ▸ hchk)))).2
    obtain rfl : u' = u_dp := Fin.ext (hk'.symm.trans hk_dp)
    exact ⟨hs_t, by rw [hlk, htm]⟩
  | some loc_hit =>
    rw [htm] at hres
    obtain ⟨hl_hit, v_hit, hv_key, hmb_hit, hv_fp⟩ := hsT _ loc_hit htm
    obtain ⟨u_dp', _, hu_dp', _, hb_dp, _, hs_dp⟩ := hinv.bktSlot_refines hb hloc_dp
    obtain ⟨u_v, _, hu_v, _, hb_v, _, hs_v⟩ := hinv.bktSlot_refines hb hl_hit
    obtain ⟨_, _, _, hk_bt, _, hd2_bt⟩ := (htiers.bt_tier b hb).sound _ loc_hit hmb_hit
    rw [Fin.ext (hu_dp'.trans hk_dp)] at hb_dp hs_dp
    rw [Fin.ext (hu_v.trans hv_key)] at hb_v hs_v
    rw [Fin.ext (hk_bt.symm.trans hv_key)] at hd2_bt
    exact Or.inr ⟨hres, hs_t, u_dp, v_hit, fun heq => hd2_bt b loc_dp
      (heq ▸ hrk_dp.symm ▸ hmo_dp) (heq ▸ hk_dp), hs_dp ▸ Option.some_ne_none _,
      hs_v ▸ Option.some_ne_none _, hb_dp, hb_v, hv_fp.symm,
      fun oldTr' hrep' hzero' => ⟨loc_dp, hopt_eq oldTr' hrep' hzero' ▸ hchk, hk_dp⟩,
      loc_hit, by rw [hlk, htm]⟩

/-- Read-only `Memory.FramedTriple` specification for `drainTryCheckDpProg`
(`cost ≤ 424 + 4 * dTabWhp fl.c * (cTabWhp fl.c + 2)`, `S = ∅`). -/
theorem drainTryCheckDpProg_framedTriple {slackCur : ℕ} {fl : FastEpochLayout}
    {bp : BlockPoolState} {w slack : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N}
    {θ_fp : FpSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {s₀ : Memory.State} (hv : fl.Valid w s₀.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s₀.mem s_abs)
    (hta1 : (extractFastMeta fl s₀.mem).tryAct = 1) :
    Memory.FramedTriple w s₀ (drainTryCheckDpProg fl.pBase)
      (424 + 4 * dTabWhp fl.c * (cTabWhp fl.c + 2)) ∅ fun coll t =>
        t = s₀ ∧ DrainTryCheckDpOut fl bp θ_bkt θ_fp s_abs s₀ coll := by
  set fm := extractFastMeta fl s₀.mem
  have hr := hinv.ready hv rfl
  obtain ⟨_, oldTr, _, _, _, htiers⟩ := hinv.tiers
  have hh := htiers.old_half
  rw [ite_eq_left (htiers.try_inv hta1).subStep_lt] at hh
  have hold_role : 1 - fm.curBufRole < 2 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by decide)
  have hm3 := fastReadMetaProg_framedTriple hr (by decide : 3 < 18)
  have hm5 := fastReadMetaProg_framedTriple hr (by decide : 5 < 18)
  have hm7 := fastReadMetaProg_framedTriple hr (by decide : 7 < 18)
  have hm8 := fastReadMetaProg_framedTriple hr (by decide : 8 < 18)
  have hrole : s₀.mem (fl.metaBase + 3) < 2 := hinv.role_lt
  unfold drainTryCheckDpProg
  refine Memory.FramedTriple.mono
    (c := 2 + (2 + (2 + (2 + (22 + (394 + 4 * dTabWhp fl.c * (cTabWhp fl.c + 2)))))))
    ?_ (by omega) fun _ _ h => h
  repeat' framed_triple_step [hrole]
  have hcs := fastBufCheckSlotProg_framedTriple (args := ⟨fl.pBase, 1 - fm.curBufRole,
    fm.drainPos⟩) hr rfl hold_role htiers.old_mem_rep hh.1.bounds.2.1
  cases hchk : bufCheckSlot oldTr fm.drainPos with
  | none =>
    simp only [hchk, Option.elim_none] at hcs
    refine Memory.FramedTriple.call_eq (hcs.mono le_rfl fun _ _ h => ⟨h.2, h.1⟩) Set.Subset.rfl ?_
    rw [ite_eq_right (fun h => Nat.zero_ne_one h.1)]
    refine Memory.FramedTriple.pure ⟨rfl, Or.inl ⟨rfl, fun oldTr' hrep' hzero' _ _ hsome => ?_⟩⟩
    nomatch hchk.symm.trans ((bufCheckSlot_eq_of_memRep (id := fm.drainPos) hr hold_role
      htiers.old_mem_rep hh.1.bounds.2.1 hrep' hzero').trans hsome)
  | some bl =>
    rcases bl with ⟨b_dp, loc_dp⟩
    simp only [hchk, Option.elim_some] at hcs
    refine Memory.FramedTriple.call_eq (hcs.mono le_rfl fun _ _ h => ⟨h.2, h.1⟩) Set.Subset.rfl ?_
    by_cases hbb : b_dp = fm.tryBkt
    · rw [ite_eq_left ⟨rfl, hbb⟩]
      exact drainTryCheckDp_hit_spec hv hinv htiers hta1 hchk hbb
    · rw [ite_eq_right fun ⟨_, h2⟩ => hbb h2]
      refine Memory.FramedTriple.pure ⟨rfl, Or.inl ⟨rfl, fun oldTr' hrep' hzero' _ _ hsome => ?_⟩⟩
      exact absurd (Prod.mk.inj (Option.some.inj (hchk.symm.trans ((bufCheckSlot_eq_of_memRep
        (id := fm.drainPos) hr hold_role htiers.old_mem_rep hh.1.bounds.2.1 hrep' hzero').trans
        hsome)))).1 hbb

/-- Parameter-free `RealizesBounded .exact` certificate for `drainTryCheckDpProg`
(`¬ReadsWidth`). -/
theorem realizesBounded_drainTryCheckDp :
    RealizesBounded .exact drainTryCheckDpProg
      (WordEncoding.encode (α := ℕ)) (WordEncoding.encode (α := ℕ))
      DrainTryCheckDpPre (fun _ _ => 0) := by
  have hrm := realizesBounded_fastReadMeta
  have hcs := realizesBounded_fastBufCheckSlot
  have hin := realizesBounded_drainTryCheckDpInner
  unfold drainTryCheckDpProg
  realize
  all_goals
    obtain ⟨slackCur, fl, bp, slack, θ_bkt, θ_fp, s_abs, rfl, hv, hinv, hta1⟩ := h
    have hr := hinv.ready hv rfl
    have hrm3 := client_of_load_framedTriple (fastReadMetaProg_framedTriple hr (by decide : 3 < 18))
    have hrm5 := client_of_load_framedTriple (fastReadMetaProg_framedTriple hr (by decide : 5 < 18))
    have hrm7 := client_of_load_framedTriple (fastReadMetaProg_framedTriple hr (by decide : 7 < 18))
    have hrm8 := client_of_load_framedTriple (fastReadMetaProg_framedTriple hr (by decide : 8 < 18))
    simp only [StateTransitionSpec.clientResult] at hrm3 hrm5 hrm7 hrm8
    simp only [StateTransitionSpec.clientResult,
      hrm3.1, hrm3.2, hrm5.1, hrm5.2, hrm7.1, hrm7.2, hrm8.1, hrm8.2] at *
    first
    | exact hv.fits_of_lt_2048 (by decide)
    | exact ⟨fl, rfl, hr⟩
    | exact Nat.le_of_lt_succ hinv.role_lt
    | (obtain ⟨_, oldTr, _, _, _, htiers⟩ := hinv.tiers
       have hh := htiers.old_half
       rw [ite_eq_left (htiers.try_inv hta1).subStep_lt] at hh
       have hrep := htiers.old_mem_rep
       change (fl.trieL.toBufRt (1 - s.mem (fl.metaBase + 3))).MemRep oldTr s.mem at hrep
       have hrole_lt := Nat.lt_succ_of_le (Nat.sub_le 1 (s.mem (fl.metaBase + 3)))
       have hcs_c := client_of_load_framedTriple
         ((fastBufCheckSlotProg_framedTriple (args := ⟨fl.pBase, 1 - s.mem (fl.metaBase + 3),
           s.mem (fl.metaBase + 5)⟩) hr rfl hrole_lt hrep hh.1.bounds.2.1).mono le_rfl
           fun _ _ hx => ⟨hx.2, hx.1⟩)
       simp only [StateTransitionSpec.clientResult] at hcs_c
       simp only [hcs_c.2] at *
       first
       | exact ⟨fl, rfl, hr, hrep.2.2.1 ▸ hrep.1, hrep.2.2.2.1 ▸ hrep.2.1⟩
       | exact ⟨slackCur, fl, bp, slack, θ_bkt, θ_fp, s_abs, rfl, hv, hinv, hta1, rfl, rfl⟩)

/-! ## Section 2: Bucket-Slot Scan (`drainTryScanSlotProg`) and Realization -/

private structure DrainTryInsertOrAdvArgs where
  pBase : ℕ
  b : ℕ
  tp : ℕ
  cRole : ℕ
  uVal : ℕ
  deriving DecidableEq

private word_enc_structure encDrainTryInsertOrAdvArgs : DrainTryInsertOrAdvArgs where
  pBase : wordWords, b : wordWords, tp : wordWords, cRole : wordWords, uVal : wordWords

private instance : WordEncoding DrainTryInsertOrAdvArgs := ⟨5, encDrainTryInsertOrAdvArgs⟩

private def DrainTryInsertOrAdvPre (w : ℕ) (args : DrainTryInsertOrAdvArgs)
    (s : Memory.State) : Prop :=
  ∃ (slackCur : ℕ) (fl : FastEpochLayout) (bp : BlockPoolState) (slack : ℕ)
    (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
    (s_abs : Fin fl.U → Option (Fin fl.V)) (u : Fin fl.U),
    fl.pBase = args.pBase ∧ fl.Valid w s.frontier ∧
    FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs ∧
    (extractFastMeta fl s.mem).tryAct = 1 ∧
    args.b = (extractFastMeta fl s.mem).tryBkt ∧
    args.tp = (extractFastMeta fl s.mem).tryPos ∧
    args.tp < bp.bktCount args.b ∧
    args.cRole = (extractFastMeta fl s.mem).curRole args.b ∧
    args.uVal = u.val

private def drainTryInsertOrAdvProg : DrainTryInsertOrAdvArgs → Memory.Prog Unit
  | args => do
    let ts ← fastReadMetaProg (args.pBase, 8)
    let fpTry ← fastFpHashProg (args.pBase, (ts, args.uVal))
    let tRole ← tryRoleProg args.cRole
    let (hit, _loc0) ← fastBTreeLookupProg ⟨args.pBase, args.b, tRole, fpTry⟩
    if hit = 1 then
      advanceTrySaltProg args.pBase
    else do
      let ti ← fastReadMetaProg (args.pBase, 2)
      let nCap ← Memory.read (args.pBase + 0)
      if ti < nCap ∧ args.tp < nCap then do
        fastBTreeInsertProg ⟨args.pBase, args.b, tRole, fpTry, args.tp⟩
        fastWriteMetaProg ((args.pBase, 2), ti + 1)
        fastWriteMetaProg ((args.pBase, 9), args.tp + 1)
      else
        pure ()

private theorem try_scan_work_bounds {fl : FastEpochLayout} {bp : BlockPoolState}
    {w fr : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {mem : ℕ → ℕ} {hsalt : ∀ b < numBucketsWhp fl.N, _} {mapBTree : ℕ → ℕ → Option ℕ}
    (hv : fl.Valid w fr) (ht_inv : FastTrySaltInv fl bp θ_bkt θ_fp mem hsalt mapBTree)
    (htp_lt : (extractFastMeta fl mem).tryPos < bp.bktCount (extractFastMeta fl mem).tryBkt)
    (hcnt_cap : bp.bktCount (extractFastMeta fl mem).tryBkt ≤ capMaxWhp fl.N) :
    (extractFastMeta fl mem).tryIns < 5 * slabScale fl.N ^ 12 ∧
    (extractFastMeta fl mem).tryIns ≤ 8 * slabScale fl.N ^ 12 ∧
    (extractFastMeta fl mem).tryIns < fl.N ∧
    (extractFastMeta fl mem).tryPos < fl.N ∧
    (extractFastMeta fl mem).tryPos < 2 ^ valLaneBitsWhp fl.N := by
  have hwork := ht_inv.work_le
  have h1 : 1 ≤ bp.bktCount (extractFastMeta fl mem).tryBkt - (extractFastMeta fl mem).tryPos := by
    omega
  obtain ⟨_, _, _, h8L12, _⟩ := large_bounds_lt_n_max hv.thresh_le
  have hS_pos : 1 ≤ slabScale fl.N ^ 12 :=
    Nat.pow_pos (n := 12) (lt_of_lt_of_le (by decide) (two_le_slabScale fl.N))
  have htp_val : (extractFastMeta fl mem).tryPos < 2 ^ valLaneBitsWhp fl.N := by
    rw [two_pow_valLaneBitsWhp]
    unfold capMaxWhp at hcnt_cap
    omega
  have hti_5 : (extractFastMeta fl mem).tryIns < 5 * slabScale fl.N ^ 12 := by
    have := Nat.mul_le_mul_left 5 h1
    omega
  unfold capMaxWhp at hcnt_cap
  exact ⟨hti_5, by omega, by omega, by omega, htp_val⟩

private theorem drainTryInsert_client_ready {fl : FastEpochLayout} {w b tRole fpTry tp ti : ℕ}
    {slTry : BTreeSlice} {tryMap : ℕ → Option ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hr : FastLayoutReady w fl s)
    (hb : b < numBucketsWhp fl.N) (htRole : tRole < 3)
    (hti_le : ti ≤ 8 * slabScale fl.N ^ 12) (hti_lt : ti < fl.N)
    (hrep : (fl.btL.toSliceRef b tRole).MemRep fl.btL.nSlice slTry s.mem)
    (hv_sl : ValidWhpSlice fl.N ti slTry tryMap) (hfp : fpTry < 2 ^ fpBitsWhp fl.N)
    (htp_val : tp < 2 ^ valLaneBitsWhp fl.N) :
    let s₁ := (Memory.spec 0).clientState s (fastBTreeInsertProg ⟨fl.pBase, b, tRole, fpTry, tp⟩)
    let s₂ := (Memory.spec 0).clientState s₁ (fastWriteMetaProg ((fl.pBase, 2), ti + 1))
    FastProgPre w fl.pBase s₁ ∧ FastProgPre w fl.pBase s₂ := by
  have hNw := hr.1.fits_U.of_le hr.1.N_le_U
  obtain ⟨_, s₁, -, hs₁, -, -, hwf₁, _, hr₁, -⟩ := (fastBTreeInsertProg_framedTriple
    (args := ⟨fl.pBase, b, tRole, fpTry, tp⟩) hwf hr rfl hb htRole hti_le hrep hv_sl hfp
    htp_val).exists_eq
  obtain ⟨_, hr₂⟩ := fastWriteMeta_client_ok hr₁ hwf₁ (by decide : 2 ≤ 2 ∧ 2 < 10)
    ((Nat.succ_le_of_lt hti_lt).trans_lt hNw)
  exact ⟨hs₁ ▸ ⟨fl, rfl, hr₁⟩, hs₁ ▸ ⟨fl, rfl, hr₂⟩⟩

private theorem realizesBounded_drainTryInsertOrAdv :
    RealizesBounded .exact drainTryInsertOrAdvProg
      (WordEncoding.encode (α := DrainTryInsertOrAdvArgs)) (WordEncoding.encode (α := Unit))
      DrainTryInsertOrAdvPre (fun _ _ => 0) := by
  have hrm := realizesBounded_fastReadMeta
  have hfp := realizesBounded_fastFpHash
  have htr := realizesBounded_tryRole
  have hbl := realizesBounded_fastBTreeLookup
  have had := realizesBounded_advanceTrySalt
  have hbi := realizesBounded_fastBTreeInsert
  have hwm := realizesBounded_fastWriteMeta
  realize
  all_goals
    rcases d with ⟨pBase, b, tp, cRole, uVal⟩
    obtain ⟨slackCur, fl, bp, slack, θ_bkt, θ_fp, s_abs, u, rfl, hv, hinv, hta1,
      hb_eq, htp_eq, htp_lt, hcRole_eq, hu_eq⟩ := h
    dsimp only at *
    subst hb_eq htp_eq hcRole_eq hu_eq
    have hr := hinv.ready hv rfl
    obtain ⟨_, _, _, _, _, htiers⟩ := hinv.tiers
    have ht_inv := htiers.try_inv hta1
    have hb := ht_inv.tryBkt_lt
    have hs_t := ht_inv.trySalt_lt
    obtain ⟨slTry, tryMap, hrepT, hvT, -⟩ := ht_inv.slice_refines
    obtain ⟨_, hti_8, hti_N, htp_N, htp_val⟩ :=
      try_scan_work_bounds hv ht_inv htp_lt (hinv.bkt_le_capMax _ hb)
    have hNw := hv.fits_U.of_le hv.N_le_U
    have h8r := client_of_load_framedTriple (fastReadMetaProg_framedTriple hr (by decide : 8 < 18))
    have h8r' : (Memory.spec 0).clientResult s (fastReadMetaProg (fl.pBase, 8)) =
        (extractFastMeta fl s.mem).trySalt := h8r.1
    have hfpr := client_of_load_framedTriple (fastFpHashProg_framedTriple hr hinv.seed_fp
      ⟨(extractFastMeta fl s.mem).trySalt, hs_t⟩ u)
    have htrr := client_of_load_framedTriple (tryRoleProg_ft (w := w)
      (r := (extractFastMeta fl s.mem).curRole (extractFastMeta fl s.mem).tryBkt) (s := s))
    have hfp_lt := fpHash_lt fl.c fl.U fl.N θ_fp
      ⟨(extractFastMeta fl s.mem).trySalt, hs_t⟩ u
    have hblr := (client_of_load_framedTriple (fastBTreeLookupProg_framedTriple
      (args := ⟨fl.pBase, (extractFastMeta fl s.mem).tryBkt,
        tryRoleOf ((extractFastMeta fl s.mem).curRole (extractFastMeta fl s.mem).tryBkt),
        fpHash fl.c fl.U fl.N θ_fp ⟨(extractFastMeta fl s.mem).trySalt, hs_t⟩ u⟩)
      hr rfl hb (tryRoleOf_lt_and_ne _).1 hti_8 hrepT hvT hfp_lt)).2
    simp only [StateTransitionSpec.clientResult] at h8r h8r' hfpr htrr hblr
    simp only [StateTransitionSpec.clientResult,
      h8r', h8r.2, hfpr.1, hfpr.2, htrr.1, htrr.2, hblr] at *
    first
    | exact (by decide : 2 < 2 ^ 11).trans_le (Nat.pow_le_pow_right (by decide) hv.w_ge_eleven)
    | exact hv.fits_of_lt_2048 (by decide)
    | exact ⟨fl, rfl, hr⟩
    | exact ⟨fl, (extractFastMeta fl s.mem).tryIns, slTry, tryMap, rfl, hr, hb,
        (tryRoleOf_lt_and_ne _).1, hti_8, hrepT, hvT, hfp_lt⟩
    | (have h2r := client_of_load_framedTriple
         (fastReadMetaProg_framedTriple hr (by decide : 2 < 18))
       have h0m : s.mem (fl.pBase + 0) = fl.N := hinv.param_table 0 (by decide)
       have h0m' : s.mem fl.pBase = fl.N := Nat.add_zero fl.pBase ▸ h0m
       simp only [StateTransitionSpec.clientResult, h2r.1, h2r.2, h0m, h0m'] at *
       first
       | exact ⟨fl, (extractFastMeta fl s.mem).tryIns, slTry, tryMap, rfl, hr, hb,
           (tryRoleOf_lt_and_ne _).1, hti_8, hrepT, hvT, hfp_lt, htp_val⟩
       | exact (Nat.succ_le_of_lt hti_N).trans_lt hNw
       | exact (Nat.succ_le_of_lt htp_N).trans_lt hNw
       | (have hcl := drainTryInsert_client_ready hmem hr hb (tryRoleOf_lt_and_ne _).1
            hti_8 hti_N hrepT hvT hfp_lt htp_val
          first | exact hcl.1 | exact hcl.2))

/-- Three-word arguments `(pBase, b, tp)` for `drainTryScanSlotProg`. -/
structure DrainTryScanSlotArgs where
  /-- Base word address of the 64-word static epoch parameter block. -/
  pBase : ℕ
  /-- Target candidate bucket index `b = tryBkt`. -/
  b : ℕ
  /-- Current candidate scan position `tp = tryPos < bp.bktCount b`. -/
  tp : ℕ
  deriving DecidableEq

/-- Faithful 3-word register encoding of `DrainTryScanSlotArgs`. -/
word_enc_structure encDrainTryScanSlotArgs : DrainTryScanSlotArgs where
  pBase : wordWords, b : wordWords, tp : wordWords

instance : WordEncoding DrainTryScanSlotArgs := ⟨3, encDrainTryScanSlotArgs⟩

/-- Parameter-free Word-RAM safety precondition for `drainTryScanSlotProg`. -/
@[expose] def DrainTryScanSlotPre (w : ℕ) (args : DrainTryScanSlotArgs)
    (s : Memory.State) : Prop :=
  ∃ (slackCur : ℕ) (fl : FastEpochLayout) (bp : BlockPoolState) (slack : ℕ)
    (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
    (s_abs : Fin fl.U → Option (Fin fl.V)),
    fl.pBase = args.pBase ∧ fl.Valid w s.frontier ∧
    FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs ∧
    (extractFastMeta fl s.mem).tryAct = 1 ∧
    args.b = (extractFastMeta fl s.mem).tryBkt ∧
    args.tp = (extractFastMeta fl s.mem).tryPos ∧
    args.tp < bp.bktCount args.b

/-- Scan one slot `args.tp < bp.bktCount args.b` of bucket `args.b = tryBkt` during candidate salt
search (`cost ≤ 3110 + 6 * dTabWhp c * (cTabWhp c + 2)`, `¬ReadsWidth`): skips slots absent from
`mapBTree b`, inserts new `trySalt` fingerprints into `tryRole`, or advances `trySalt` on
collision. -/
@[irreducible] def drainTryScanSlotProg : DrainTryScanSlotArgs → Memory.Prog Unit
  | args => do
    let (q, _v) ← fastBpReadAtProg (args.pBase, (args.b, args.tp))
    let uVal ← fastFeistelReconProg (args.pBase, (args.b, q))
    let bs ← fastReadBktLaneProg (args.pBase, (args.b, 5))
    let cRole ← fastReadBktLaneProg (args.pBase, (args.b, 12))
    let fpCur ← fastFpHashProg (args.pBase, (bs, uVal))
    let (hitC, locC) ← fastBTreeLookupProg ⟨args.pBase, args.b, cRole, fpCur⟩
    if hitC = 1 ∧ locC = args.tp then
      drainTryInsertOrAdvProg ⟨args.pBase, args.b, args.tp, cRole, uVal⟩
    else do
      let nCap ← Memory.read (args.pBase + 0)
      if args.tp < nCap then
        fastWriteMetaProg ((args.pBase, 9), args.tp + 1)
      else
        pure ()

private theorem scan_try_ctx {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState}
    {w slack : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s_abs : Fin fl.U → Option (Fin fl.V)} {s : Memory.State}
    (hv : fl.Valid w s.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs)
    (hta1 : (extractFastMeta fl s.mem).tryAct = 1) :
    let fm := extractFastMeta fl s.mem
    let b := fm.tryBkt
    FastLayoutReady w fl s ∧ b < numBucketsWhp fl.N ∧
    fm.bktSalt b < sMaxWhp fl.c fl.N ∧ fm.curRole b < 3 ∧
    fm.curIns b ≤ 8 * slabScale fl.N ^ 12 := by
  have hr := hinv.ready hv rfl
  obtain ⟨_, _, _, _, _, htiers⟩ := hinv.tiers
  have hb := (htiers.try_inv hta1).tryBkt_lt
  have hbm := hinv.bkt_meta_bounds _ hb
  exact ⟨hr, hb, hbm.bktSalt_lt, hbm.curRole_lt, hbm.curIns_le⟩

/-- Parameter-free `RealizesBounded .exact` certificate for `drainTryScanSlotProg`
(`¬ReadsWidth`). -/
theorem realizesBounded_drainTryScanSlot :
    RealizesBounded .exact drainTryScanSlotProg
      (WordEncoding.encode (α := DrainTryScanSlotArgs)) (WordEncoding.encode (α := Unit))
      DrainTryScanSlotPre (fun _ _ => 0) := by
  have hra := realizesBounded_fastBpReadAt
  have hfr := realizesBounded_fastFeistelRecon
  have hrl := realizesBounded_fastReadBktLane
  have hfp := realizesBounded_fastFpHash
  have hbl := realizesBounded_fastBTreeLookup
  have hin := realizesBounded_drainTryInsertOrAdv
  have hwm := realizesBounded_fastWriteMeta
  unfold drainTryScanSlotProg
  realize
  all_goals
    rcases d with ⟨pBase, b, tp⟩
    obtain ⟨slackCur, fl, bp, slack, θ_bkt, θ_fp, s_abs, rfl, hv, hinv, hta1, rfl, rfl,
      htp_lt⟩ := h
    obtain ⟨hr, hb, hbs, hcr, hci⟩ := scan_try_ctx hv hinv hta1
    obtain ⟨_, _, _, _, _, htiers⟩ := hinv.tiers
    have ht_inv := htiers.try_inv hta1
    obtain ⟨sl, hrep_sl, hv_sl⟩ := (htiers.bt_tier _ hb).slice
    obtain ⟨u, _, _, h1_r, h1_s, h2_r, h2_s, h3_r, h3_s, h4_r, h4_s, h5_r, h5_s⟩ :=
      fastBktSlotEval_setup hv hinv hb htp_lt hbs
    have h6_s := (client_of_load_framedTriple (fastBTreeLookupProg_framedTriple
      (args := ⟨fl.pBase, (extractFastMeta fl s.mem).tryBkt,
        (extractFastMeta fl s.mem).curRole (extractFastMeta fl s.mem).tryBkt,
        fpHash fl.c fl.U fl.N θ_fp ⟨(extractFastMeta fl s.mem).bktSalt
          (extractFastMeta fl s.mem).tryBkt, hbs⟩ u⟩)
      hr rfl hb hcr hci hrep_sl hv_sl (fpHash_lt fl.c fl.U fl.N θ_fp _ u))).2
    have h0m : s.mem (fl.pBase + 0) = fl.N := hinv.param_table 0 (by decide)
    have h0m' : s.mem fl.pBase = fl.N := Nat.add_zero fl.pBase ▸ h0m
    have htp_N := (try_scan_work_bounds hv ht_inv htp_lt (hinv.bkt_le_capMax _ hb)).2.2.2.1
    simp only [StateTransitionSpec.clientResult,
      h1_r, h1_s, h2_r, h2_s, h3_r, h3_s, h4_r, h4_s, h5_r, h5_s, h6_s, h0m, h0m'] at *
    first
    | exact hv.fits_of_lt_2048 (by decide)
    | exact ⟨fl, rfl, hr⟩
    | exact ⟨fl, bp, rfl, hr, hinv.bp_inv.1, hinv.bp_inv.2.1.core, hb, htp_lt⟩
    | exact ⟨fl, (extractFastMeta fl s.mem).curIns (extractFastMeta fl s.mem).tryBkt, sl, _,
        rfl, hr, hb, hcr, hci, hrep_sl, hv_sl, fpHash_lt fl.c fl.U fl.N θ_fp _ u⟩
    | exact ⟨slackCur, fl, bp, slack, θ_bkt, θ_fp, s_abs, u, rfl, hv, hinv, hta1, rfl, rfl,
        htp_lt, rfl, rfl⟩
    | exact (Nat.succ_le_of_lt htp_N).trans_lt (hv.fits_U.of_le hv.N_le_U)

/-! ## Section 3: Invariant Preservation for `drainTryScanSlotProg` -/

/-- Postcondition predicate for `drainTryScanSlotProg`: either `tryPos + 1` scan progress or
`advanceTrySaltProg` with a distinct-key collision witness. -/
@[expose] def DrainTryScanOut (slackCur : ℕ) (fl : FastEpochLayout) (bp : BlockPoolState)
    (w slack : ℕ) (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
    (s_abs : Fin fl.U → Option (Fin fl.V)) (s₀ t : Memory.State) : Prop :=
  let fm := extractFastMeta fl s₀.mem
  let fm' := extractFastMeta fl t.mem
  Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
  FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp t.mem s_abs ∧
  fm'.curBufRole = fm.curBufRole ∧ fm'.subStep = fm.subStep ∧ fm'.drainPos = fm.drainPos ∧
  fm'.curRole = fm.curRole ∧ fm'.curIns = fm.curIns ∧
  fm'.shadowCode = fm.shadowCode ∧ fm'.shadowIns = fm.shadowIns ∧
  ((fm'.tryAct = 1 ∧ fm'.tryBkt = fm.tryBkt ∧ fm'.trySalt = fm.trySalt ∧
      fm'.tryPos = fm.tryPos + 1 ∧ fm'.tryIns ≤ fm.tryIns + 1 ∧ fm'.bktSalt = fm.bktSalt) ∨
    (fm'.tryAct = 1 ∧ fm'.tryBkt = fm.tryBkt ∧ fm'.tryPos = 0 ∧ fm'.tryIns = 0 ∧
      fm'.trySalt = (if fm.trySalt + 1 < sMaxWhp fl.c fl.N then fm.trySalt + 1 else 0) ∧
      fm'.bktSalt = fm.bktSalt ∧
      ∃ (hs : fm.trySalt < sMaxWhp fl.c fl.N) (u v : Fin fl.U),
        u ≠ v ∧ s_abs u ≠ none ∧ s_abs v ≠ none ∧
        feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val = fm.tryBkt ∧
        feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) v.val = fm.tryBkt ∧
        fpHash fl.c fl.U fl.N θ_fp ⟨fm.trySalt, hs⟩ u =
          fpHash fl.c fl.U fl.N θ_fp ⟨fm.trySalt, hs⟩ v))

section DrainTryScanCtx

variable {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState} {w slack : ℕ}
  {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
  {s_abs : Fin fl.U → Option (Fin fl.V)} {s₀ t : Memory.State}
  {curTr oldTr : BufTrie} {mapCur mapOld : ℕ → Option (ℕ × ℕ)}
  {mapBTree : ℕ → ℕ → Option ℕ} {hsalt : ∀ b < numBucketsWhp fl.N, _}

private theorem drainTry_step_try_inv
    {hsalt₁ : ∀ b < numBucketsWhp fl.N, (extractFastMeta fl t.mem).bktSalt b < sMaxWhp fl.c fl.N}
    (ht_inv : FastTrySaltInv fl bp θ_bkt θ_fp s₀.mem hsalt mapBTree)
    (htp_lt : (extractFastMeta fl s₀.mem).tryPos < bp.bktCount (extractFastMeta fl s₀.mem).tryBkt)
    (hsub' : (extractFastMeta fl t.mem).subStep = (extractFastMeta fl s₀.mem).subStep)
    (htb' : (extractFastMeta fl t.mem).tryBkt = (extractFastMeta fl s₀.mem).tryBkt)
    (hts' : (extractFastMeta fl t.mem).trySalt = (extractFastMeta fl s₀.mem).trySalt)
    (htp' : (extractFastMeta fl t.mem).tryPos = (extractFastMeta fl s₀.mem).tryPos + 1)
    (hsc' : (extractFastMeta fl t.mem).shadowCode = (extractFastMeta fl s₀.mem).shadowCode)
    (hcr' : (extractFastMeta fl t.mem).curRole = (extractFastMeta fl s₀.mem).curRole)
    (hbs' : (extractFastMeta fl t.mem).bktSalt = (extractFastMeta fl s₀.mem).bktSalt)
    (hwork : 4 * (extractFastMeta fl t.mem).tryIns +
      5 * (bp.bktCount (extractFastMeta fl s₀.mem).tryBkt -
        ((extractFastMeta fl s₀.mem).tryPos + 1)) ≤ 20 * slabScale fl.N ^ 12)
    (hslice :
      (∀ (u' : Fin fl.U)
        (h1 : (extractFastMeta fl t.mem).bktSalt
          (extractFastMeta fl t.mem).tryBkt < sMaxWhp fl.c fl.N),
        fpHash fl.c fl.U fl.N θ_fp ⟨(extractFastMeta fl t.mem).bktSalt
          (extractFastMeta fl t.mem).tryBkt, h1⟩ u' =
          fpHash fl.c fl.U fl.N θ_fp ⟨(extractFastMeta fl s₀.mem).bktSalt
            (extractFastMeta fl s₀.mem).tryBkt, hsalt _ ht_inv.tryBkt_lt⟩ u') →
      (∀ (u' : Fin fl.U)
        (h1 : (extractFastMeta fl t.mem).trySalt < sMaxWhp fl.c fl.N),
        fpHash fl.c fl.U fl.N θ_fp ⟨(extractFastMeta fl t.mem).trySalt, h1⟩ u' =
          fpHash fl.c fl.U fl.N θ_fp ⟨(extractFastMeta fl s₀.mem).trySalt,
            ht_inv.trySalt_lt⟩ u') →
      ∃ (slTry : BTreeSlice) (tryMap : ℕ → Option ℕ),
        (fl.btL.toSliceRef (extractFastMeta fl s₀.mem).tryBkt
          (tryRoleOf ((extractFastMeta fl s₀.mem).curRole
            (extractFastMeta fl s₀.mem).tryBkt))).MemRep fl.btL.nSlice slTry t.mem ∧
        ValidWhpSlice fl.N (extractFastMeta fl t.mem).tryIns slTry tryMap ∧
        (∀ fp loc, tryMap fp = some loc →
          loc < (extractFastMeta fl t.mem).tryPos ∧
          ∃ u : Fin fl.U,
            fastKeyAt fl bp θ_bkt t.mem (extractFastMeta fl t.mem).tryBkt loc = u.val ∧
            mapBTree (extractFastMeta fl t.mem).tryBkt
              (fpHash fl.c fl.U fl.N θ_fp ⟨(extractFastMeta fl t.mem).bktSalt
                (extractFastMeta fl t.mem).tryBkt,
                hsalt₁ _ (Eq.mpr (by rw [htb']) ht_inv.tryBkt_lt)⟩ u) = some loc ∧
            fpHash fl.c fl.U fl.N θ_fp ⟨(extractFastMeta fl t.mem).trySalt,
              Eq.mpr (by rw [hts']) ht_inv.trySalt_lt⟩ u = fp) ∧
        (∀ loc < (extractFastMeta fl t.mem).tryPos, ∀ u : Fin fl.U,
          fastKeyAt fl bp θ_bkt t.mem (extractFastMeta fl t.mem).tryBkt loc = u.val →
          mapBTree (extractFastMeta fl t.mem).tryBkt
            (fpHash fl.c fl.U fl.N θ_fp ⟨(extractFastMeta fl t.mem).bktSalt
              (extractFastMeta fl t.mem).tryBkt,
              hsalt₁ _ (Eq.mpr (by rw [htb']) ht_inv.tryBkt_lt)⟩ u) = some loc →
          tryMap (fpHash fl.c fl.U fl.N θ_fp ⟨(extractFastMeta fl t.mem).trySalt,
            Eq.mpr (by rw [hts']) ht_inv.trySalt_lt⟩ u) = some loc)) :
    FastTrySaltInv fl bp θ_bkt θ_fp t.mem hsalt₁ mapBTree := by
  have hb := ht_inv.tryBkt_lt
  have hfp_b (u' : Fin fl.U) (h1 : (extractFastMeta fl t.mem).bktSalt
      (extractFastMeta fl t.mem).tryBkt < sMaxWhp fl.c fl.N) :
      fpHash fl.c fl.U fl.N θ_fp ⟨(extractFastMeta fl t.mem).bktSalt
        (extractFastMeta fl t.mem).tryBkt, h1⟩ u' =
        fpHash fl.c fl.U fl.N θ_fp ⟨(extractFastMeta fl s₀.mem).bktSalt
          (extractFastMeta fl s₀.mem).tryBkt, hsalt _ hb⟩ u' :=
    congrArg (fun x => fpHash fl.c fl.U fl.N θ_fp x u') (Fin.ext (by
      dsimp only
      rw [hbs', htb']))
  have hfp_t (u' : Fin fl.U) (h1 : (extractFastMeta fl t.mem).trySalt < sMaxWhp fl.c fl.N) :
      fpHash fl.c fl.U fl.N θ_fp ⟨(extractFastMeta fl t.mem).trySalt, h1⟩ u' =
        fpHash fl.c fl.U fl.N θ_fp ⟨(extractFastMeta fl s₀.mem).trySalt,
          ht_inv.trySalt_lt⟩ u' :=
    congrArg (fun x => fpHash fl.c fl.U fl.N θ_fp x u') (Fin.ext hts')
  refine
    { subStep_lt := Eq.mpr (by rw [hsub']) ht_inv.subStep_lt
      tryBkt_lt := Eq.mpr (by rw [htb']) hb
      trySalt_lt := Eq.mpr (by rw [hts']) ht_inv.trySalt_lt
      tryPos_le := Eq.mpr (by rw [htb', htp']) (Nat.succ_le_of_lt htp_lt)
      shadowCode_zero := Eq.mpr (by rw [htb', hsc']) ht_inv.shadowCode_zero
      work_le := Eq.mpr (by rw [htb', htp']) hwork
      slice_refines := ?_ }
  dsimp only
  obtain ⟨sl, mp, hrep, hv_sl, h1, h2⟩ := hslice hfp_b hfp_t
  refine ⟨sl, mp, ?_, hv_sl, h1, h2⟩
  rw [htb', hcr']
  exact hrep

private theorem drainTry_skip_try_inv {hsalt₁ : ∀ b < numBucketsWhp fl.N, _}
    (ht_inv : FastTrySaltInv fl bp θ_bkt θ_fp s₀.mem hsalt mapBTree)
    (htp_lt : (extractFastMeta fl s₀.mem).tryPos < bp.bktCount (extractFastMeta fl s₀.mem).tryBkt)
    (hbt_pres : ∀ b' < numBucketsWhp fl.N, ∀ role' < 3, ∀ sl₂,
      (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ s₀.mem →
      (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ t.mem)
    (hkey' : ∀ b' < numBucketsWhp fl.N, ∀ loc' < bp.bktCount b',
      fastKeyAt fl bp θ_bkt t.mem b' loc' = fastKeyAt fl bp θ_bkt s₀.mem b' loc')
    (hfm : extractFastMeta fl t.mem =
      { extractFastMeta fl s₀.mem with tryPos := (extractFastMeta fl s₀.mem).tryPos + 1 })
    (hnot_hit : ∀ u : Fin fl.U,
      fastKeyAt fl bp θ_bkt s₀.mem (extractFastMeta fl s₀.mem).tryBkt
        (extractFastMeta fl s₀.mem).tryPos = u.val →
      mapBTree (extractFastMeta fl s₀.mem).tryBkt
        (fpHash fl.c fl.U fl.N θ_fp ⟨(extractFastMeta fl s₀.mem).bktSalt
          (extractFastMeta fl s₀.mem).tryBkt, hsalt _ ht_inv.tryBkt_lt⟩ u) ≠
        some (extractFastMeta fl s₀.mem).tryPos) :
    FastTrySaltInv fl bp θ_bkt θ_fp t.mem hsalt₁ mapBTree := by
  set fm := extractFastMeta fl s₀.mem
  have hb := ht_inv.tryBkt_lt
  obtain ⟨slTry, tryMap, hrepT, hvT, hsT, hcT⟩ := ht_inv.slice_refines
  have hwork : 4 * fm.tryIns + 5 * (bp.bktCount fm.tryBkt - (fm.tryPos + 1)) ≤
      20 * slabScale fl.N ^ 12 := by
    have := ht_inv.work_le
    dsimp only [fm]
    omega
  have htb' : (extractFastMeta fl t.mem).tryBkt = fm.tryBkt := by rw [hfm]
  have htp' : (extractFastMeta fl t.mem).tryPos = fm.tryPos + 1 := by rw [hfm]
  have hti' : (extractFastMeta fl t.mem).tryIns = fm.tryIns := by rw [hfm]
  refine drainTry_step_try_inv ht_inv htp_lt (by rw [hfm]) htb' (by rw [hfm]) htp' (by rw [hfm])
    (by rw [hfm]) (by rw [hfm]) (Eq.mpr (by rw [hti']) hwork) fun hfp_b hfp_t => ?_
  refine ⟨slTry, tryMap, hbt_pres _ hb _ (tryRoleOf_lt_and_ne _).1 slTry hrepT,
    hti'.symm ▸ hvT, ?_, ?_⟩
  · intro fp' loc' hm
    obtain ⟨hl', u', hk', hmb', hfp'⟩ := hsT fp' loc' hm
    refine ⟨?_, u', ?_, ?_, ?_⟩
    · rw [htp']
      exact Nat.lt_succ_of_lt hl'
    · rw [htb']
      exact (hkey' fm.tryBkt hb loc' (hl'.trans htp_lt)).trans hk'
    · rw [hfp_b u' _, htb']
      exact hmb'
    · rw [hfp_t u' _]
      exact hfp'
  · intro loc' hl' u' hk' hmb'
    rw [htp'] at hl'
    rw [hfp_b u' _] at hmb'
    rw [htb'] at hk' hmb'
    rw [hfp_t u' _]
    by_cases hle : loc' = fm.tryPos
    · subst hle
      exact absurd hmb' (hnot_hit u' ((hkey' fm.tryBkt hb fm.tryPos htp_lt).symm.trans hk'))
    · have hl_lt : loc' < fm.tryPos := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hl') hle
      exact hcT loc' hl_lt u' ((hkey' fm.tryBkt hb loc' (hl_lt.trans htp_lt)).symm.trans hk') hmb'

private theorem drainTry_insert_try_inv {hsalt₁ : ∀ b < numBucketsWhp fl.N, _}
    {slTry' : BTreeSlice} {tryMap : ℕ → Option ℕ} {u : Fin fl.U}
    (ht_inv : FastTrySaltInv fl bp θ_bkt θ_fp s₀.mem hsalt mapBTree)
    (htp_lt : (extractFastMeta fl s₀.mem).tryPos < bp.bktCount (extractFastMeta fl s₀.mem).tryBkt)
    (hrep_ins : (fl.btL.toSliceRef (extractFastMeta fl s₀.mem).tryBkt
      (tryRoleOf ((extractFastMeta fl s₀.mem).curRole
        (extractFastMeta fl s₀.mem).tryBkt))).MemRep fl.btL.nSlice slTry' t.mem)
    (hv_ins : ValidWhpSlice fl.N ((extractFastMeta fl s₀.mem).tryIns + 1) slTry'
      (Function.update tryMap
        (fpHash fl.c fl.U fl.N θ_fp
          ⟨(extractFastMeta fl s₀.mem).trySalt, ht_inv.trySalt_lt⟩ u)
        (some (extractFastMeta fl s₀.mem).tryPos)))
    (hsT : ∀ fp loc, tryMap fp = some loc → loc < (extractFastMeta fl s₀.mem).tryPos ∧
      ∃ u' : Fin fl.U,
        fastKeyAt fl bp θ_bkt s₀.mem (extractFastMeta fl s₀.mem).tryBkt loc = u'.val ∧
        mapBTree (extractFastMeta fl s₀.mem).tryBkt (fpHash fl.c fl.U fl.N θ_fp
          ⟨(extractFastMeta fl s₀.mem).bktSalt (extractFastMeta fl s₀.mem).tryBkt,
            hsalt _ ht_inv.tryBkt_lt⟩ u') = some loc ∧
        fpHash fl.c fl.U fl.N θ_fp ⟨(extractFastMeta fl s₀.mem).trySalt, ht_inv.trySalt_lt⟩ u' =
          fp)
    (hcT : ∀ loc < (extractFastMeta fl s₀.mem).tryPos, ∀ u' : Fin fl.U,
      fastKeyAt fl bp θ_bkt s₀.mem (extractFastMeta fl s₀.mem).tryBkt loc = u'.val →
      mapBTree (extractFastMeta fl s₀.mem).tryBkt (fpHash fl.c fl.U fl.N θ_fp
        ⟨(extractFastMeta fl s₀.mem).bktSalt (extractFastMeta fl s₀.mem).tryBkt,
          hsalt _ ht_inv.tryBkt_lt⟩ u') = some loc →
      tryMap (fpHash fl.c fl.U fl.N θ_fp
        ⟨(extractFastMeta fl s₀.mem).trySalt, ht_inv.trySalt_lt⟩ u') = some loc)
    (hkey' : ∀ b' < numBucketsWhp fl.N, ∀ loc' < bp.bktCount b',
      fastKeyAt fl bp θ_bkt t.mem b' loc' = fastKeyAt fl bp θ_bkt s₀.mem b' loc')
    (hu_val : fastKeyAt fl bp θ_bkt s₀.mem (extractFastMeta fl s₀.mem).tryBkt
      (extractFastMeta fl s₀.mem).tryPos = u.val)
    (hmb_tp : mapBTree (extractFastMeta fl s₀.mem).tryBkt (fpHash fl.c fl.U fl.N θ_fp
      ⟨(extractFastMeta fl s₀.mem).bktSalt (extractFastMeta fl s₀.mem).tryBkt,
        hsalt _ ht_inv.tryBkt_lt⟩ u) = some (extractFastMeta fl s₀.mem).tryPos)
    (htm_none : tryMap (fpHash fl.c fl.U fl.N θ_fp
      ⟨(extractFastMeta fl s₀.mem).trySalt, ht_inv.trySalt_lt⟩ u) = none)
    (hfm : extractFastMeta fl t.mem =
      { extractFastMeta fl s₀.mem with
        tryIns := (extractFastMeta fl s₀.mem).tryIns + 1
        tryPos := (extractFastMeta fl s₀.mem).tryPos + 1 }) :
    FastTrySaltInv fl bp θ_bkt θ_fp t.mem hsalt₁ mapBTree := by
  let fm := extractFastMeta fl s₀.mem
  let fpTry := fpHash fl.c fl.U fl.N θ_fp ⟨fm.trySalt, ht_inv.trySalt_lt⟩ u
  have hb := ht_inv.tryBkt_lt
  have hwork : 4 * (fm.tryIns + 1) + 5 * (bp.bktCount fm.tryBkt - (fm.tryPos + 1)) ≤
      20 * slabScale fl.N ^ 12 := by
    have h0 := ht_inv.work_le
    change 4 * fm.tryIns + 5 * (bp.bktCount fm.tryBkt - fm.tryPos) ≤ _ at h0
    change fm.tryPos < bp.bktCount fm.tryBkt at htp_lt
    omega
  have htb' : (extractFastMeta fl t.mem).tryBkt = fm.tryBkt := by rw [hfm]
  have htp' : (extractFastMeta fl t.mem).tryPos = fm.tryPos + 1 := by rw [hfm]
  have hti' : (extractFastMeta fl t.mem).tryIns = fm.tryIns + 1 := by rw [hfm]
  refine drainTry_step_try_inv ht_inv htp_lt (by rw [hfm]) htb' (by rw [hfm]) htp' (by rw [hfm])
    (by rw [hfm]) (by rw [hfm]) (Eq.mpr (by rw [hti']) hwork) fun hfp_b hfp_t => ?_
  refine ⟨slTry', Function.update tryMap fpTry (some fm.tryPos), hrep_ins,
    hti'.symm ▸ hv_ins, ?_, ?_⟩
  · intro fp' loc' hm
    rw [htp']
    by_cases hfe : fp' = fpTry
    · subst hfe
      rw [Function.update_self, Option.some.injEq] at hm
      subst hm
      refine ⟨Nat.lt_succ_self _, u, ?_, ?_, ?_⟩
      · rw [htb']
        exact (hkey' fm.tryBkt hb fm.tryPos htp_lt).trans hu_val
      · rw [hfp_b u _, htb']
        exact hmb_tp
      · exact hfp_t u _
    · rw [Function.update_of_ne hfe] at hm
      obtain ⟨hl', u', hk', hmb', hfp'⟩ := hsT fp' loc' hm
      refine ⟨Nat.lt_succ_of_lt hl', u', ?_, ?_, ?_⟩
      · rw [htb']
        exact (hkey' fm.tryBkt hb loc' (hl'.trans htp_lt)).trans hk'
      · rw [hfp_b u' _, htb']
        exact hmb'
      · rw [hfp_t u' _]
        exact hfp'
  · intro loc' hl' u' hk' hmb'
    rw [htp'] at hl'
    rw [hfp_b u' _] at hmb'
    rw [htb'] at hk' hmb'
    rw [hfp_t u' _]
    by_cases hle : loc' = fm.tryPos
    · subst hle
      have hu'_eq : u' = u :=
        Fin.ext (((hkey' fm.tryBkt hb fm.tryPos htp_lt).symm.trans hk').symm.trans hu_val)
      subst hu'_eq
      exact Function.update_self ..
    · have hl_lt : loc' < fm.tryPos := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hl') hle
      have hk0 := (hkey' fm.tryBkt hb loc' (hl_lt.trans htp_lt)).symm.trans hk'
      have htm_old := hcT loc' hl_lt u' hk0 hmb'
      have hfp_ne : fpHash fl.c fl.U fl.N θ_fp ⟨fm.trySalt, ht_inv.trySalt_lt⟩ u' ≠
          fpTry := fun heq => by
        rw [heq, htm_none] at htm_old
        nomatch htm_old
      rw [Function.update_of_ne hfp_ne]
      exact htm_old

private theorem drainTry_finish_caseA {S : Set ℕ} {newTryIns : ℕ}
    {hsalt₁ : ∀ b < numBucketsWhp fl.N, _}
    (hv : fl.Valid w s₀.frontier) (hwf : Memory.WellFormed w t) (hfr : t.frontier = s₀.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s₀.mem s_abs)
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp s₀.mem hsalt curTr oldTr mapCur mapOld
      mapBTree)
    (hta1 : (extractFastMeta fl s₀.mem).tryAct = 1)
    (hS : ∀ a ∈ S, TrySaltMemBound fl a) (hmod : Memory.Modifies S s₀ t)
    (hsl : BktSlotsPres fl 5 s₀.mem t.mem)
    (hbt_other : BtOtherPres fl (extractFastMeta fl s₀.mem).tryBkt
      (tryRoleOf ((extractFastMeta fl s₀.mem).curRole (extractFastMeta fl s₀.mem).tryBkt))
      s₀.mem t.mem)
    (hfm : extractFastMeta fl t.mem =
      { extractFastMeta fl s₀.mem with
        tryIns := newTryIns
        tryPos := (extractFastMeta fl s₀.mem).tryPos + 1 })
    (hti_le : newTryIns ≤ (extractFastMeta fl s₀.mem).tryIns + 1)
    (htry_t : FastTrySaltInv fl bp θ_bkt θ_fp t.mem hsalt₁ mapBTree) :
    DrainTryScanOut slackCur fl bp w slack θ_bkt θ_fp s_abs s₀ t := by
  have ht_inv := htiers.try_inv hta1
  have hfm_b (b' : ℕ) :=
    (⟨by rw [hfm], by rw [hfm], by rw [hfm], by rw [hfm]⟩ :
      (extractFastMeta fl t.mem).shadowCode b' = (extractFastMeta fl s₀.mem).shadowCode b' ∧
      (extractFastMeta fl t.mem).shadowIns b' = (extractFastMeta fl s₀.mem).shadowIns b' ∧
      (extractFastMeta fl t.mem).curIns b' = (extractFastMeta fl s₀.mem).curIns b' ∧
      (extractFastMeta fl t.mem).curRole b' = (extractFastMeta fl s₀.mem).curRole b')
  have hbm' (b' : ℕ) (hb' : b' < numBucketsWhp fl.N) :
      FastBucketMetaBounds (extractFastMeta fl t.mem) fl.c fl.N b' := by
    have hbm := hinv.bkt_meta_bounds b' hb'
    exact ⟨by rw [hfm]; exact hbm.bktSalt_lt, (hfm_b b').2.2.2.symm ▸ hbm.curRole_lt,
      (hfm_b b').2.2.1.symm ▸ hbm.curIns_le, fun hsc' hnt' =>
        (hfm_b b').2.2.1.symm ▸ hbm.idle_curIns_lt ((hfm_b b').1 ▸ hsc')
          fun ⟨_, htb⟩ => hnt' ⟨hfm ▸ hta1, by rw [hfm]; exact htb⟩⟩
  have hinv_t := trySalt_inv_of_reset hv hinv htiers hS hmod hsl ht_inv.tryBkt_lt
    ht_inv.subStep_lt ht_inv.shadowCode_zero hbt_other (by rw [hfm]) (by rw [hfm])
    (by rw [hfm]) (by rw [hfm]) hfm_b ⟨hfm ▸ hta1, by rw [hfm]⟩ hbm' htry_t
  exact ⟨hwf, hfr, hinv_t, by rw [hfm], by rw [hfm], by rw [hfm], by rw [hfm], by rw [hfm],
    by rw [hfm], by rw [hfm], Or.inl ⟨hfm ▸ hta1, by rw [hfm], by rw [hfm], by rw [hfm],
      Eq.mpr (by rw [hfm]) hti_le, by rw [hfm]⟩⟩

private theorem drainTryInsert_miss_ft {slTry : BTreeSlice} {tryMap : ℕ → Option ℕ} {u : Fin fl.U}
    (hwf : Memory.WellFormed w s₀) (hv : fl.Valid w s₀.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s₀.mem s_abs)
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp s₀.mem hsalt curTr oldTr mapCur mapOld
      mapBTree)
    (hta1 : (extractFastMeta fl s₀.mem).tryAct = 1)
    (htp_lt : (extractFastMeta fl s₀.mem).tryPos < bp.bktCount (extractFastMeta fl s₀.mem).tryBkt)
    (hs_t : (extractFastMeta fl s₀.mem).trySalt < sMaxWhp fl.c fl.N)
    (hrepT : (fl.btL.toSliceRef (extractFastMeta fl s₀.mem).tryBkt
      (tryRoleOf ((extractFastMeta fl s₀.mem).curRole
        (extractFastMeta fl s₀.mem).tryBkt))).MemRep fl.btL.nSlice slTry s₀.mem)
    (hvT : ValidWhpSlice fl.N (extractFastMeta fl s₀.mem).tryIns slTry tryMap)
    (hsT : ∀ fp loc, tryMap fp = some loc → loc < (extractFastMeta fl s₀.mem).tryPos ∧
      ∃ u' : Fin fl.U,
        fastKeyAt fl bp θ_bkt s₀.mem (extractFastMeta fl s₀.mem).tryBkt loc = u'.val ∧
        mapBTree (extractFastMeta fl s₀.mem).tryBkt (fpHash fl.c fl.U fl.N θ_fp
          ⟨(extractFastMeta fl s₀.mem).bktSalt (extractFastMeta fl s₀.mem).tryBkt,
            hsalt _ (htiers.try_inv hta1).tryBkt_lt⟩ u') = some loc ∧
        fpHash fl.c fl.U fl.N θ_fp ⟨(extractFastMeta fl s₀.mem).trySalt, hs_t⟩ u' = fp)
    (hcT : ∀ loc < (extractFastMeta fl s₀.mem).tryPos, ∀ u' : Fin fl.U,
      fastKeyAt fl bp θ_bkt s₀.mem (extractFastMeta fl s₀.mem).tryBkt loc = u'.val →
      mapBTree (extractFastMeta fl s₀.mem).tryBkt (fpHash fl.c fl.U fl.N θ_fp
        ⟨(extractFastMeta fl s₀.mem).bktSalt (extractFastMeta fl s₀.mem).tryBkt,
          hsalt _ (htiers.try_inv hta1).tryBkt_lt⟩ u') = some loc →
      tryMap (fpHash fl.c fl.U fl.N θ_fp ⟨(extractFastMeta fl s₀.mem).trySalt, hs_t⟩ u') =
        some loc)
    (hu_val : fastKeyAt fl bp θ_bkt s₀.mem (extractFastMeta fl s₀.mem).tryBkt
      (extractFastMeta fl s₀.mem).tryPos = u.val)
    (hmb_tp : mapBTree (extractFastMeta fl s₀.mem).tryBkt (fpHash fl.c fl.U fl.N θ_fp
      ⟨(extractFastMeta fl s₀.mem).bktSalt (extractFastMeta fl s₀.mem).tryBkt,
        hsalt _ (htiers.try_inv hta1).tryBkt_lt⟩ u) = some (extractFastMeta fl s₀.mem).tryPos)
    (htm_none : tryMap (fpHash fl.c fl.U fl.N θ_fp
      ⟨(extractFastMeta fl s₀.mem).trySalt, hs_t⟩ u) = none) :
    let fm := extractFastMeta fl s₀.mem
    let b := fm.tryBkt
    let tp := fm.tryPos
    let tRole := tryRoleOf (fm.curRole b)
    let fpTry := fpHash fl.c fl.U fl.N θ_fp ⟨fm.trySalt, hs_t⟩ u
    Memory.FramedTriple w s₀
      (do
        let ti ← fastReadMetaProg (fl.pBase, 2)
        let nCap ← Memory.read (fl.pBase + 0)
        if ti < nCap ∧ tp < nCap then do
          fastBTreeInsertProg ⟨fl.pBase, b, tRole, fpTry, tp⟩
          fastWriteMetaProg ((fl.pBase, 2), ti + 1)
          fastWriteMetaProg ((fl.pBase, 9), tp + 1)
        else
          pure ()) 2448
      ((fl.btL.toSliceRef b tRole).ownedSet fl.btL.toPoolBounds ∪
        {fl.metaBase + 2, fl.metaBase + 9}) fun _ t =>
        DrainTryScanOut slackCur fl bp w slack θ_bkt θ_fp s_abs s₀ t := by
  dsimp only
  set fm := extractFastMeta fl s₀.mem
  set b := fm.tryBkt
  set tp := fm.tryPos
  set tRole := tryRoleOf (fm.curRole b)
  set fpTry := fpHash fl.c fl.U fl.N θ_fp ⟨fm.trySalt, hs_t⟩ u
  set S := (fl.btL.toSliceRef b tRole).ownedSet fl.btL.toPoolBounds ∪
    {fl.metaBase + 2, fl.metaBase + 9}
  have hr := hinv.ready hv rfl
  have ht_inv := htiers.try_inv hta1
  have hb := ht_inv.tryBkt_lt
  obtain ⟨_, hti_8, hti_N, htp_N, htp_val⟩ :=
    try_scan_work_bounds hv ht_inv htp_lt (hinv.bkt_le_capMax _ hb)
  have hNw := hv.fits_U.of_le hv.N_le_U
  have hp_fr := (FastProgPre.pBase_bound ⟨fl, rfl, hr⟩).2
  have h0 : s₀.mem (fl.pBase + 0) = fl.N := hinv.param_table 0 (by decide)
  have hm2 := fastReadMetaProg_framedTriple hr (by decide : 2 < 18)
  refine Memory.FramedTriple.mono (c := 2 + (2445 + 1)) ?_ (by omega) fun _ _ h => h
  framed_triple_step
  framed_triple_step
  rw [h0, ite_eq_left ⟨hti_N, htp_N⟩]
  have hbi := fastBTreeInsertProg_framedTriple (args := ⟨fl.pBase, b, tRole, fpTry, tp⟩)
    hwf hr rfl hb (tryRoleOf_lt_and_ne _).1 hti_8 hrepT hvT
    (fpHash_lt fl.c fl.U fl.N θ_fp ⟨fm.trySalt, hs_t⟩ u) htp_val
  refine Memory.FramedTriple.call hbi (c₂ := 4) Set.subset_union_left
    fun _ s₁ ⟨hwf₁, hfr₁, hr₁, hrep₁, hv₁, hbt_o₁, hsl₁⟩ hmod₁ => ?_
  dsimp only at hmod₁ hsl₁ hbt_o₁
  have hfm₁ := extractFastMeta_congr_bt (hfr₁.symm ▸ hr₁.1) (tryRoleOf_lt_and_ne _).1 hmod₁ hsl₁
  have hw2 := (writeMeta_scalar_step hr₁ hwf₁ (off := 2) (val := fm.tryIns + 1) (Or.inl rfl)
    ((Nat.succ_le_of_lt hti_N).trans_lt hNw)).frame_mono (S' := S)
    (Set.singleton_subset_iff.mpr (Or.inr (Or.inl rfl)))
  refine Memory.FramedTriple.call hw2 (c₂ := 2) Set.Subset.rfl
    fun _ s₂ ⟨hwf₂, hfr₂, hr₂, hsl₂, hbt₂, hfm₂⟩ hmod₂ => ?_
  have hw9 := (writeMeta_scalar_step hr₂ hwf₂ (off := 9) (val := tp + 1)
    (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) ((Nat.succ_le_of_lt htp_N).trans_lt hNw)).frame_mono
    (S' := S) (Set.singleton_subset_iff.mpr (Or.inr (Or.inr rfl)))
  refine Memory.FramedTriple.weaken hw9 Set.Subset.rfl
    fun _ t ⟨hwf₃, hfr₃, _, hsl₃, hbt₃, hfm₃⟩ hmod₃ => ?_
  have hmod := (hmod₁.mono Set.subset_union_left).trans (hmod₂.trans hmod₃)
  have hS : ∀ a ∈ S, TrySaltMemBound fl a := fun a ha =>
    ha.elim (fun h => shadow_owned_mem_tryBound hv (Or.inl h))
      (fun h => Or.inl (by rcases h with rfl | rfl <;> exact ⟨by omega, by omega⟩))
  have hfm_t : extractFastMeta fl t.mem =
      { fm with tryIns := fm.tryIns + 1, tryPos := fm.tryPos + 1 } := by
    simp only [setScalarMeta, ↓reduceIte, Nat.reduceEqDiff] at hfm₂ hfm₃
    rw [hfm₃, hfm₂, hfm₁]
  have hbt_t : BtOtherPres fl b tRole s₀.mem t.mem := fun b' hb' r' hr' hne sl₂ hp =>
    hbt₃ b' hb' r' hr' _ (hbt₂ b' hb' r' hr' _ (hbt_o₁ b' hb' r' hr' hne sl₂ hp))
  have ht_lt : tRole < 3 := (tryRoleOf_lt_and_ne _).1
  have hsl_t : BktSlotsPres fl 5 s₀.mem t.mem := fun slot hs hm => (hsl₃ slot hs (by omega)).trans
    ((hsl₂ slot hs (by omega)).trans (hsl₁ slot hs (by omega) (by omega)))
  have hkey' := (shadow_frame_preserves hv hS hmod hsl_t hinv.param_table hinv.bp_inv
    hinv.seed_bkt hinv.seed_fp hinv.refines).2.2.2.2.2.2.2.2
  exact drainTry_finish_caseA hv hwf₃ (hfr₃.trans (hfr₂.trans hfr₁)) hinv htiers hta1 hS hmod
    hsl_t hbt_t hfm_t (Nat.le_refl _) (drainTry_insert_try_inv (hsalt₁ := fun b' hb' =>
      hfm_t ▸ hsalt b' hb') ht_inv htp_lt
      (hbt₃ _ hb _ ht_lt _ (hbt₂ _ hb _ ht_lt _ hrep₁))
      hv₁ hsT hcT hkey' hu_val hmb_tp htm_none hfm_t)

private theorem drainTryScanSlot_hit_ft {u : Fin fl.U}
    (hwf : Memory.WellFormed w s₀) (hv : fl.Valid w s₀.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s₀.mem s_abs)
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp s₀.mem hsalt curTr oldTr mapCur mapOld
      mapBTree)
    (hta1 : (extractFastMeta fl s₀.mem).tryAct = 1)
    (htp_lt : (extractFastMeta fl s₀.mem).tryPos < bp.bktCount (extractFastMeta fl s₀.mem).tryBkt)
    (hu_val : fastKeyAt fl bp θ_bkt s₀.mem (extractFastMeta fl s₀.mem).tryBkt
      (extractFastMeta fl s₀.mem).tryPos = u.val)
    (hb_u : feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val =
      (extractFastMeta fl s₀.mem).tryBkt)
    (hs_u : s_abs u ≠ none)
    (hmb_tp : mapBTree (extractFastMeta fl s₀.mem).tryBkt (fpHash fl.c fl.U fl.N θ_fp
      ⟨(extractFastMeta fl s₀.mem).bktSalt (extractFastMeta fl s₀.mem).tryBkt,
        hsalt _ (htiers.try_inv hta1).tryBkt_lt⟩ u) = some (extractFastMeta fl s₀.mem).tryPos) :
    let fm := extractFastMeta fl s₀.mem
    let tRole := tryRoleOf (fm.curRole fm.tryBkt)
    Memory.FramedTriple w s₀
      (drainTryInsertOrAdvProg ⟨fl.pBase, fm.tryBkt, fm.tryPos, fm.curRole fm.tryBkt, u.val⟩)
      (2739 + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2))
      ((fl.btL.toSliceRef fm.tryBkt tRole).ownedSet fl.btL.toPoolBounds ∪
        {fl.metaBase + 2, fl.metaBase + 8, fl.metaBase + 9}) fun _ t =>
        DrainTryScanOut slackCur fl bp w slack θ_bkt θ_fp s_abs s₀ t := by
  dsimp only
  set fm := extractFastMeta fl s₀.mem
  set b := fm.tryBkt
  set tp := fm.tryPos
  set tRole := tryRoleOf (fm.curRole b)
  set S := (fl.btL.toSliceRef b tRole).ownedSet fl.btL.toPoolBounds ∪
    {fl.metaBase + 2, fl.metaBase + 8, fl.metaBase + 9}
  have hr := hinv.ready hv rfl
  have ht_inv := htiers.try_inv hta1
  have hb := ht_inv.tryBkt_lt
  have hs_t := ht_inv.trySalt_lt
  obtain ⟨slTry, tryMap, hrepT, hvT, hsT, hcT⟩ := ht_inv.slice_refines
  have hti_8 := (try_scan_work_bounds hv ht_inv htp_lt (hinv.bkt_le_capMax _ hb)).2.1
  have hm8 := fastReadMetaProg_framedTriple hr (by decide : 8 < 18)
  have hfp := fastFpHashProg_framedTriple hr hinv.seed_fp ⟨fm.trySalt, hs_t⟩ u
  have htr := tryRoleProg_ft (w := w) (r := fm.curRole b) (s := s₀)
  have hlk := fastBTreeLookupProg_framedTriple
    (args := ⟨fl.pBase, b, tRole, fpHash fl.c fl.U fl.N θ_fp ⟨fm.trySalt, hs_t⟩ u⟩)
    hr rfl hb (tryRoleOf_lt_and_ne _).1 hti_8 hrepT hvT
    (fpHash_lt fl.c fl.U fl.N θ_fp ⟨fm.trySalt, hs_t⟩ u)
  unfold drainTryInsertOrAdvProg
  refine Memory.FramedTriple.mono
    (c := 2 + (12 + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2) + (0 + (277 + 2448))))
    ?_ (by omega) fun _ _ h => h
  repeat' framed_triple_step
  cases htm : tryMap (fpHash fl.c fl.U fl.N θ_fp ⟨fm.trySalt, hs_t⟩ u) with
  | some loc0 =>
    dsimp only
    rw [ite_eq_left rfl]
    obtain ⟨hl0, v0, hv0_key, hmb_v0, hv0_fp⟩ := hsT _ loc0 htm
    obtain ⟨u_s0, v_s0, hu_s0, _, hb_v0, _, hs_v0⟩ :=
      hinv.bktSlot_refines hb (hl0.trans_le ht_inv.tryPos_le)
    rw [Fin.ext (hu_s0.trans hv0_key)] at hb_v0 hs_v0
    have huv_ne : u ≠ v0 := fun heq => by
      subst heq
      exact absurd (Option.some.inj (hmb_v0.symm.trans hmb_tp)) (ne_of_lt hl0)
    refine ((advanceTrySaltProg_inv hwf hv hinv hta1).frame_mono (S' := S)
      (Set.union_subset (Set.subset_union_left.trans Set.subset_union_left)
        Set.subset_union_right)).mono (by omega)
      fun _ t ⟨hwt, hfrt, hinvt, hfmt⟩ =>
        ⟨hwt, hfrt, hinvt, by rw [hfmt], by rw [hfmt], by rw [hfmt], by rw [hfmt], by rw [hfmt],
          by rw [hfmt], by rw [hfmt], Or.inr ⟨hfmt ▸ hta1, by rw [hfmt], by rw [hfmt],
            by rw [hfmt], by rw [hfmt], by rw [hfmt], hs_t, u, v0, huv_ne, hs_u,
            hs_v0 ▸ Option.some_ne_none _, hb_u, hb_v0, hv0_fp.symm⟩⟩
  | none =>
    dsimp only
    rw [ite_eq_right (by decide : ¬((0 : ℕ) = 1))]
    exact (drainTryInsert_miss_ft hwf hv hinv htiers hta1 htp_lt hs_t hrepT hvT
      hsT hcT hu_val hmb_tp htm).frame_mono (S' := S) (by
        intro a ha
        rcases ha with ha | rfl | rfl
        · exact Or.inl ha
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr rfl)))

private theorem drainTryScanSlot_miss_ft {u : Fin fl.U}
    (hwf : Memory.WellFormed w s₀) (hv : fl.Valid w s₀.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s₀.mem s_abs)
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp s₀.mem hsalt curTr oldTr mapCur mapOld
      mapBTree)
    (hta1 : (extractFastMeta fl s₀.mem).tryAct = 1)
    (htp_lt : (extractFastMeta fl s₀.mem).tryPos < bp.bktCount (extractFastMeta fl s₀.mem).tryBkt)
    (hu_val : fastKeyAt fl bp θ_bkt s₀.mem (extractFastMeta fl s₀.mem).tryBkt
      (extractFastMeta fl s₀.mem).tryPos = u.val)
    (hnot_tp : mapBTree (extractFastMeta fl s₀.mem).tryBkt (fpHash fl.c fl.U fl.N θ_fp
      ⟨(extractFastMeta fl s₀.mem).bktSalt (extractFastMeta fl s₀.mem).tryBkt,
        (hinv.bkt_meta_bounds _ (htiers.try_inv hta1).tryBkt_lt).bktSalt_lt⟩ u) ≠
      some (extractFastMeta fl s₀.mem).tryPos) :
    let fm := extractFastMeta fl s₀.mem
    let tRole := tryRoleOf (fm.curRole fm.tryBkt)
    Memory.FramedTriple w s₀
      (do
        let nCap ← Memory.read (fl.pBase + 0)
        if fm.tryPos < nCap then
          fastWriteMetaProg ((fl.pBase, 9), fm.tryPos + 1)
        else
          pure ()) 3
      ((fl.btL.toSliceRef fm.tryBkt tRole).ownedSet fl.btL.toPoolBounds ∪
        {fl.metaBase + 2, fl.metaBase + 8, fl.metaBase + 9}) fun _ t =>
        DrainTryScanOut slackCur fl bp w slack θ_bkt θ_fp s_abs s₀ t := by
  dsimp only
  set fm := extractFastMeta fl s₀.mem
  set S := (fl.btL.toSliceRef fm.tryBkt (tryRoleOf (fm.curRole fm.tryBkt))).ownedSet
    fl.btL.toPoolBounds ∪ {fl.metaBase + 2, fl.metaBase + 8, fl.metaBase + 9}
  have hr := hinv.ready hv rfl
  have ht_inv := htiers.try_inv hta1
  have hb := ht_inv.tryBkt_lt
  have htp_N := (try_scan_work_bounds hv ht_inv htp_lt (hinv.bkt_le_capMax _ hb)).2.2.2.1
  have hp_fr := (FastProgPre.pBase_bound ⟨fl, rfl, hr⟩).2
  have h0 : s₀.mem (fl.pBase + 0) = fl.N := hinv.param_table 0 (by decide)
  have hw9 := (writeMeta_scalar_step hr hwf (off := 9) (val := fm.tryPos + 1)
    (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    ((Nat.succ_le_of_lt htp_N).trans_lt (hv.fits_U.of_le hv.N_le_U))).frame_mono (S' := S)
    (fun a ha => Or.inr (Or.inr (Or.inr (Set.mem_singleton_iff.mp ha))))
  refine Memory.FramedTriple.read_bind (by omega : fl.pBase + 0 < s₀.frontier) ?_
  rw [h0, ite_eq_left htp_N]
  refine Memory.FramedTriple.weaken hw9 Set.Subset.rfl
    fun _ t ⟨hwf', hfr', _, hsl', hbt', hfm'⟩ hmod => ?_
  simp only [setScalarMeta, ↓reduceIte, Nat.reduceEqDiff] at hfm'
  have hS : ∀ a ∈ S, TrySaltMemBound fl a := fun a ha => by
    rcases ha with ha | rfl | rfl | rfl
    · exact shadow_owned_mem_tryBound hv (Or.inl ha)
    all_goals exact Or.inl ⟨by omega, by omega⟩
  have hsl5 : BktSlotsPres fl 5 s₀.mem t.mem := fun slot hs hm => hsl' slot hs (by omega)
  have hkey' := (shadow_frame_preserves hv hS hmod hsl5 hinv.param_table hinv.bp_inv
    hinv.seed_bkt hinv.seed_fp hinv.refines).2.2.2.2.2.2.2.2
  have htry_t := drainTry_skip_try_inv (hsalt₁ := fun b' hb' =>
    hfm' ▸ hsalt b' hb') ht_inv htp_lt hbt' hkey' hfm' fun u' hk' => by
      have hu'_eq : u' = u := Fin.ext (hk'.symm.trans hu_val)
      subst hu'_eq
      exact hnot_tp
  exact drainTry_finish_caseA hv hwf' hfr' hinv htiers hta1 hS hmod hsl5
    (fun b' hb' r' hr' _ sl₂ hp => hbt' b' hb' r' hr' sl₂ hp) hfm' (Nat.le_succ _) htry_t

/-- `Memory.FramedTriple` specification for `drainTryScanSlotProg`
(`cost ≤ 3110 + 6 * dTabWhp fl.c * (cTabWhp fl.c + 2)`), preserving `FastEpochInvGen`
unconditionally on **100%** of hash seeds and returning `DrainTryScanOut`. -/
theorem drainTryScanSlotProg_framedTriple
    (hwf : Memory.WellFormed w s₀) (hv : fl.Valid w s₀.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s₀.mem s_abs)
    (hta1 : (extractFastMeta fl s₀.mem).tryAct = 1)
    (htp_lt : (extractFastMeta fl s₀.mem).tryPos < bp.bktCount (extractFastMeta fl s₀.mem).tryBkt) :
    let fm := extractFastMeta fl s₀.mem
    let tRole := tryRoleOf (fm.curRole fm.tryBkt)
    Memory.FramedTriple w s₀ (drainTryScanSlotProg ⟨fl.pBase, fm.tryBkt, fm.tryPos⟩)
      (3110 + 6 * dTabWhp fl.c * (cTabWhp fl.c + 2))
      ((fl.btL.toSliceRef fm.tryBkt tRole).ownedSet fl.btL.toPoolBounds ∪
        {fl.metaBase + 2, fl.metaBase + 8, fl.metaBase + 9}) fun _ t =>
        DrainTryScanOut slackCur fl bp w slack θ_bkt θ_fp s_abs s₀ t := by
  dsimp only
  set fm := extractFastMeta fl s₀.mem
  set b := fm.tryBkt
  set tp := fm.tryPos
  obtain ⟨hr, hb, hbs, hcr, hci⟩ := scan_try_ctx hv hinv hta1
  obtain ⟨_, _, _, _, mapBTree, htiers⟩ := hinv.tiers
  have ht_inv := htiers.try_inv hta1
  obtain ⟨sl, hrep_sl, hv_sl⟩ := (htiers.bt_tier b hb).slice
  obtain ⟨u, _, hu_val, _, hb_u, hq_u, hs_u⟩ := hinv.bktSlot_refines hb htp_lt
  have hq_lt := hq_u ▸ keyQuotient_lt_two_pow_quotBitsWhp hv.N_le_U u
  have h5 := readPacked_bktSalt_eq (fl := fl) (mem := s₀.mem) hb
  have h12 := readPacked_curRole_eq (fl := fl) (mem := s₀.mem) hb
  have hbp := fastBpReadAtProg_framedTriple hr hinv.bp_inv hb htp_lt
  have hrec := fastFeistelReconProg_framedTriple hr hq_lt hinv.seed_bkt
    (bkt := b) (q_val := (fl.sysL.bpPairAt bp s₀.mem b tp).1)
  have hrl5 := fastReadBktLaneProg_framedTriple hr hb (by decide : 5 < 16)
  have hrl12 := fastReadBktLaneProg_framedTriple hr hb (by decide : 12 < 16)
  have hfp := fastFpHashProg_framedTriple hr hinv.seed_fp ⟨fm.bktSalt b, hbs⟩ u
  have hlk := fastBTreeLookupProg_framedTriple (args := ⟨fl.pBase, b, fm.curRole b,
      fpHash fl.c fl.U fl.N θ_fp ⟨fm.bktSalt b, hbs⟩ u⟩)
    hr rfl hb hcr hci hrep_sl hv_sl (fpHash_lt fl.c fl.U fl.N θ_fp ⟨fm.bktSalt b, hbs⟩ u)
  dsimp only at hlk
  have hu_rec : feistelReconstruct (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) b
      (fl.sysL.bpPairAt bp s₀.mem b tp).1 = u.val := hu_val.symm
  unfold drainTryScanSlotProg
  have hcost : 58 + (10 + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2) +
      (7 + (7 + (12 + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2) +
        (277 + (2739 + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2))))))) ≤
      3110 + 6 * dTabWhp fl.c * (cTabWhp fl.c + 2) := by
    simp only [Nat.mul_assoc]
    omega
  refine Memory.FramedTriple.mono ?_ hcost fun _ _ h => h
  repeat' framed_triple_step [hu_rec, h5, h12]
  by_cases hmb_tp : mapBTree b (fpHash fl.c fl.U fl.N θ_fp ⟨fm.bktSalt b, hbs⟩ u) = some tp
  · rw [hmb_tp]
    dsimp only
    rw [ite_eq_left ⟨rfl, rfl⟩]
    exact drainTryScanSlot_hit_ft hwf hv hinv htiers hta1 htp_lt hu_val.symm hb_u
      (hs_u ▸ Option.some_ne_none _) hmb_tp
  · split_ifs with hif
    · cases hm : mapBTree b (fpHash fl.c fl.U fl.N θ_fp ⟨fm.bktSalt b, hbs⟩ u) with
      | none =>
        rw [hm] at hif
        exact absurd hif.1 (by decide)
      | some v =>
        rw [hm] at hif
        exact absurd (hm.trans (congrArg some hif.2)) hmb_tp
    · exact (drainTryScanSlot_miss_ft hwf hv hinv htiers hta1 htp_lt hu_val.symm hmb_tp).mono
        (by omega) fun _ _ h => h

end DrainTryScanCtx

/-! ## Section 4: Unconditional Non-Vacuity & Execution Witness -/

private theorem qEpochWhp_half_pos {N : ℕ} : 0 < qEpochWhp N / 2 :=
  Nat.div_pos ((by decide : 2 ≤ 2 ^ 18).trans (Nat.pow_le_pow_left (two_le_slabScale N) 18))
    (by decide)

private example :
    ∃ (w : ℕ) (fl : FastEpochLayout) (s₁ : Memory.State),
      DrainTryCheckDpPre w fl.pBase s₁ ∧
      (Memory.spec 0).clientResult s₁ (drainTryCheckDpProg fl.pBase) = 0 ∧
      (Memory.spec 0).clientState s₁ (drainTryCheckDpProg fl.pBase) = s₁ := by
  obtain ⟨w, fl, θ_bkt, θ_fp, s₀, -, hv, hwf₀, _, hinv₀, -, -, hm⟩ :=
    FastEpochInv.exists_zero_witness
  have hm4 : s₀.mem (fl.metaBase + 4) = 0 := hm _ (by omega) (by omega) (by omega) (by omega)
  have hm6 : s₀.mem (fl.metaBase + 6) = 0 := hm _ (by omega) (by omega) (by omega) (by omega)
  have hsc0 : (extractFastMeta fl s₀.mem).shadowCode 0 = 0 := by
    have hb0 : 0 < numBucketsWhp fl.N := Nat.two_pow_pos _
    have hbm_ge : 36 ≤ offBktMeta fl.c fl.w fl.N := by wram_omega
    simp only [extractFastMeta, hb0, ↓reduceIte, Nat.mul_zero, Nat.zero_add]
    exact readPacked_eq_zero_of_zero_range (N := 16 * numBucketsWhp fl.N)
      (hv.w_eq ▸ hv.io_valid.hw) (by omega) fun a ha1 _ =>
        hm a (by omega) (by omega) (by omega) (by omega)
  obtain ⟨_, s₁, -, hs₁, -, -, _, hfr₁, hinv₁, hfm₁⟩ := (startTrySaltProg_inv hwf₀ hv hinv₀
    (show s₀.mem (fl.metaBase + 4) < qEpochWhp fl.N / 2 from hm4.symm ▸ qEpochWhp_half_pos)
    hm6 (Nat.two_pow_pos _) hsc0).exists_eq
  have hta1 : (extractFastMeta fl s₁.mem).tryAct = 1 := by rw [hfm₁]
  obtain ⟨coll, t, hres, hs_t, -, -, ht_eq, hdp_out⟩ :=
    (drainTryCheckDpProg_framedTriple (hfr₁.symm ▸ hv) hinv₁ hta1).exists_eq
  rcases hdp_out with ⟨hc0, _⟩ | ⟨_, _, _, _, -, hsu, -⟩
  · exact ⟨w, fl, s₁, ⟨0, fl, _, 0, _, _, fun _ => none, rfl, hfr₁.symm ▸ hv, hinv₁,
      hta1⟩, hres.trans hc0, hs_t.trans ht_eq⟩
  · cases hsu rfl

private example :
    ∃ (w : ℕ) (fl : FastEpochLayout) (b₀ : ℕ) (s₄ t : Memory.State),
      DrainTryScanSlotPre w ⟨fl.pBase, b₀, 0⟩ s₄ ∧
      t = (Memory.spec 0).clientState s₄ (drainTryScanSlotProg ⟨fl.pBase, b₀, 0⟩) ∧
      (extractFastMeta fl t.mem).tryAct = 1 ∧
      (extractFastMeta fl t.mem).tryBkt = b₀ ∧
      (extractFastMeta fl t.mem).tryPos = 1 ∧
      (extractFastMeta fl t.mem).tryIns ≤ 1 := by
  obtain ⟨w, fl, bp₁, θ_bkt, θ_fp, s₃, u₀, v₀, hv₃, hwf₃, _, hinv₃, hb₀, hbc1, hm4, hm6, hsc0⟩ :=
    FastEpochInv.exists_one_slot_witness
  set b₀ := feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u₀.val
  obtain ⟨_, s₄, -, hs₄, -, -, hwf₄, hfr₄, hinv₄, hfm₄⟩ := (startTrySaltProg_inv hwf₃ hv₃ hinv₃
    (show s₃.mem (fl.metaBase + 4) < qEpochWhp fl.N / 2 from hm4.symm ▸ qEpochWhp_half_pos)
    hm6 hb₀ hsc0).exists_eq
  have hta1 : (extractFastMeta fl s₄.mem).tryAct = 1 := by rw [hfm₄]
  have htb0 : b₀ = (extractFastMeta fl s₄.mem).tryBkt := by rw [hfm₄]
  have htp0 : (0 : ℕ) = (extractFastMeta fl s₄.mem).tryPos := by rw [hfm₄]
  have hlt : (extractFastMeta fl s₄.mem).tryPos <
      bp₁.bktCount (extractFastMeta fl s₄.mem).tryBkt := htp0 ▸ htb0 ▸ hbc1 ▸ zero_lt_one
  obtain ⟨_, t, -, hs_t, -, -, -, -, -, -, -, -, -, -, -, -, hcase⟩ :=
    (drainTryScanSlotProg_framedTriple hwf₄ (hfr₄.symm ▸ hv₃) hinv₄ hta1 hlt).exists_eq
  rcases hcase with ⟨hta', htb', -, htp', hti', -⟩ | ⟨-, -, _, _, -, -, _, u, v, huv, hsu, hsv, -⟩
  · refine ⟨w, fl, b₀, s₄, t, ⟨0, fl, bp₁, 0, θ_bkt, θ_fp, _, rfl, hfr₄.symm ▸ hv₃, hinv₄,
      hta1, htb0, htp0, hbc1 ▸ zero_lt_one⟩, hs_t.symm.trans (by rw [← htb0, ← htp0]),
      hta', htb'.trans htb0.symm, htp'.trans (by rw [← htp0]), Nat.le_trans hti' (by rw [hfm₄])⟩
  · by_cases hu : u = u₀
    · rw [Function.update_of_ne (fun hv => huv (hu.trans hv.symm))] at hsv
      exact (hsv rfl).elim
    · rw [Function.update_of_ne hu] at hsu
      exact (hsu rfl).elim

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
