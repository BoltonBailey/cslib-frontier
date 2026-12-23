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
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochDrainTryOpsProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochShadowCommitProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochTrySaltBaseProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochTrySaltCommitProg
import CslibFrontier.Tactic.WramOmega

/-!
# Large-Epoch Candidate Salt-Search Step (`LargeEpochDrainTryStepProg`)

Word-RAM realization layer ([BenderFarachColtonKuszmaulKuszmaul2024], Section 4 — bucket index
rebuild under a new fingerprint function after collision, before Lemma 4.3 — alongside Sections
5–6) toward `#5356` and `#3167`, built atop `LargeEpochBpOpsProg`, `LargeEpochDrainTryOpsProg`,
`LargeEpochTrySaltBaseProg`, `LargeEpochTrySaltCommitProg`, and `LargeEpochShadowCommitProg`.
Whereas the paper states bucket rebuilds at the epoch level, the incremental per-step candidate
salt search using a scan cursor (`tryPos`) and a dedicated candidate B+-tree slice (`tryRole`) is
this formalization's deamortization. Implements the unified single-step candidate salt-search
dispatcher `drainTryStepProg`:

* When `tryAct = 0`, `drainTryStepProg` is a read-only no-op.
* When `tryAct = 1` and `tryPos < bp.bktCount tryBkt`, `drainTryStepProg` delegates to
  `drainTryScanSlotProg` to advance `tryPos` or advance `trySalt` on collision.
* When `tryAct = 1` and `tryPos = bp.bktCount tryBkt`, `drainTryStepProg` runs
  `drainTryCheckDpProg` and either commits the winning salt via `commitTrySaltProg` (`tryAct := 0`)
  or advances `trySalt` via `advanceTrySaltProg` with a genuine distinct-key collision witness.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.drainTryStepProg`: non-exposed
  `@[irreducible]` candidate salt-search step dispatcher (`cost ≤ 3147 + 6 * dTab * (cTab + 2)`,
  `¬ReadsWidth`).
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.drainTryStepFrame`: static
  memory footprint modified by `drainTryStepProg` (`fl.btL.OwnsAddr` plus scalar try-salt words).
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.DrainTryStepScan`,
  `DrainTryStepAdvance`, `DrainTryStepCommit`, `DrainTryStepOut`: named `Prop` postcondition
  structures capturing the 3-way active progress trichotomy, `FastEpochInvGen` preservation,
  semantic dictionary preservation, and cross-region frame guarantees.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.realizesBounded_drainTryStep`:
  parameter-free `RealizesBounded .exact` certificate (`¬ReadsWidth`, `work = 0`) for
  `drainTryStepProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.drainTryStepProg_framedTriple`:
  `Memory.FramedTriple` specification for `drainTryStepProg` preserving `FastEpochInvGen` on
  all hash seeds and establishing `DrainTryStepOut`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Section 4 (before Lemma 4.3) and Sections 5–6][BenderFarachColtonKuszmaulKuszmaul2024]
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

/-! ## Section 1: Program, Frame, and Postcondition Structures -/

/-- Single candidate salt-search step when `tryAct = 1`, and a no-op when `tryAct = 0`
(`cost ≤ 3147 + 6 * dTabWhp c * (cTabWhp c + 2)`, `¬ReadsWidth`). -/
@[irreducible] def drainTryStepProg (pBase : ℕ) : Memory.Prog Unit := do
  let ta ← fastReadMetaProg (pBase, 6)
  let b ← fastReadMetaProg (pBase, 7)
  let mCount ← Memory.read (pBase + 11)
  if ta = 1 ∧ b < mCount then do
    let cnt ← fastReadBktCntProg (pBase, b)
    let tp ← fastReadMetaProg (pBase, 9)
    if tp < cnt then
      drainTryScanSlotProg ⟨pBase, b, tp⟩
    else do
      let coll ← drainTryCheckDpProg pBase
      if coll = 0 then
        commitTrySaltProg pBase
      else
        advanceTrySaltProg pBase
  else
    pure ()

/-- Static memory footprint modified by `drainTryStepProg`: the 3-role B+-tree pool
`fl.btL.OwnsAddr` (which includes `fl.mp.bktMetaReg`) and scalar try-salt words `2, 6, 8, 9`. -/
@[expose] def drainTryStepFrame (fl : FastEpochLayout) : Set ℕ :=
  fl.btL.OwnsAddr ∪ {fl.metaBase + 2, fl.metaBase + 6, fl.metaBase + 8, fl.metaBase + 9}

/-- Active scan progress outcome of `drainTryStepProg`: `tryPos < bp.bktCount tryBkt` advances to
`tryPos + 1` with `tryIns ≤ tryIns + 1`, leaving `tryAct = 1`, `tryBkt`, `trySalt`, and all
active bucket roles/salts unchanged. -/
structure DrainTryStepScan (fl : FastEpochLayout) (bp : BlockPoolState)
    (s₀ t : Memory.State) : Prop where
  /-- Pre-state scan cursor was strictly below the bucket slot count. -/
  tryPos_lt : (extractFastMeta fl s₀.mem).tryPos < bp.bktCount (extractFastMeta fl s₀.mem).tryBkt
  /-- Candidate salt search remains active. -/
  tryAct_eq : (extractFastMeta fl t.mem).tryAct = 1
  /-- Target candidate bucket is unchanged. -/
  tryBkt_eq : (extractFastMeta fl t.mem).tryBkt = (extractFastMeta fl s₀.mem).tryBkt
  /-- Candidate salt under test is unchanged. -/
  trySalt_eq : (extractFastMeta fl t.mem).trySalt = (extractFastMeta fl s₀.mem).trySalt
  /-- Scan cursor advanced by one slot. -/
  tryPos_eq : (extractFastMeta fl t.mem).tryPos = (extractFastMeta fl s₀.mem).tryPos + 1
  /-- Candidate tree insertion count grew by at most one. -/
  tryIns_le : (extractFastMeta fl t.mem).tryIns ≤ (extractFastMeta fl s₀.mem).tryIns + 1
  /-- Active per-bucket salts are unchanged. -/
  bktSalt_eq : (extractFastMeta fl t.mem).bktSalt = (extractFastMeta fl s₀.mem).bktSalt
  /-- Active per-bucket B+-tree roles are unchanged. -/
  curRole_eq : (extractFastMeta fl t.mem).curRole = (extractFastMeta fl s₀.mem).curRole
  /-- Active per-bucket B+-tree insertion counts are unchanged. -/
  curIns_eq : (extractFastMeta fl t.mem).curIns = (extractFastMeta fl s₀.mem).curIns

/-- Active salt-advance outcome of `drainTryStepProg`: a genuine distinct-key collision under
`trySalt` in `tryBkt` resets `tryPos := 0`, `tryIns := 0` and advances `trySalt`. -/
structure DrainTryStepAdvance (fl : FastEpochLayout) (θ_bkt : BktSeed fl.c fl.U fl.N)
    (θ_fp : FpSeed fl.c fl.U fl.N) (s_abs : Fin fl.U → Option (Fin fl.V))
    (s₀ t : Memory.State) : Prop where
  /-- Candidate salt search remains active. -/
  tryAct_eq : (extractFastMeta fl t.mem).tryAct = 1
  /-- Target candidate bucket is unchanged. -/
  tryBkt_eq : (extractFastMeta fl t.mem).tryBkt = (extractFastMeta fl s₀.mem).tryBkt
  /-- Scan cursor reset to `0` for the next candidate salt. -/
  tryPos_eq : (extractFastMeta fl t.mem).tryPos = 0
  /-- Candidate tree insertion count reset to `0`. -/
  tryIns_eq : (extractFastMeta fl t.mem).tryIns = 0
  /-- Candidate salt advanced modulo `sMaxWhp fl.c fl.N`. -/
  trySalt_eq :
    (extractFastMeta fl t.mem).trySalt =
      if (extractFastMeta fl s₀.mem).trySalt + 1 < sMaxWhp fl.c fl.N then
        (extractFastMeta fl s₀.mem).trySalt + 1
      else 0
  /-- Active per-bucket salts are unchanged. -/
  bktSalt_eq : (extractFastMeta fl t.mem).bktSalt = (extractFastMeta fl s₀.mem).bktSalt
  /-- Active per-bucket B+-tree roles are unchanged. -/
  curRole_eq : (extractFastMeta fl t.mem).curRole = (extractFastMeta fl s₀.mem).curRole
  /-- Active per-bucket B+-tree insertion counts are unchanged. -/
  curIns_eq : (extractFastMeta fl t.mem).curIns = (extractFastMeta fl s₀.mem).curIns
  /-- Genuine distinct-key collision witness in `tryBkt` under the old `trySalt`. -/
  collision :
    ∃ (hs : (extractFastMeta fl s₀.mem).trySalt < sMaxWhp fl.c fl.N) (u v : Fin fl.U),
      u ≠ v ∧ s_abs u ≠ none ∧ s_abs v ≠ none ∧
      feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val =
        (extractFastMeta fl s₀.mem).tryBkt ∧
      feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) v.val =
        (extractFastMeta fl s₀.mem).tryBkt ∧
      fpHash fl.c fl.U fl.N θ_fp ⟨(extractFastMeta fl s₀.mem).trySalt, hs⟩ u =
        fpHash fl.c fl.U fl.N θ_fp ⟨(extractFastMeta fl s₀.mem).trySalt, hs⟩ v

/-- Active salt-commit outcome of `drainTryStepProg`: `tryPos = bp.bktCount tryBkt`, the current
`drainPos` slot in `BufOld` is verified non-colliding in `tryRole`, and `trySalt` is committed
into `tryBkt` while clearing `tryAct := 0`, `tryPos := 0`, `tryIns := 0`. -/
structure DrainTryStepCommit (fl : FastEpochLayout) (bp : BlockPoolState)
    (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
    (s₀ t : Memory.State) : Prop where
  /-- Scan cursor had reached the full bucket count before committing. -/
  tryPos_eq_cnt :
    (extractFastMeta fl s₀.mem).tryPos = bp.bktCount (extractFastMeta fl s₀.mem).tryBkt
  /-- Candidate salt search cleared to inactive (`0`). -/
  tryAct_eq : (extractFastMeta fl t.mem).tryAct = 0
  /-- Scan cursor cleared to `0`. -/
  tryPos_eq : (extractFastMeta fl t.mem).tryPos = 0
  /-- Candidate tree insertion count cleared to `0`. -/
  tryIns_eq : (extractFastMeta fl t.mem).tryIns = 0
  /-- Verified non-collision of `drainPos` in every valid `BufOld` model against `tryRole`. -/
  drainPos_no_coll :
    ∀ (oldTr : BufTrie),
      (fl.trieL.toBufRt (1 - (extractFastMeta fl s₀.mem).curBufRole)).MemRep oldTr s₀.mem →
      (∀ u, oldTr.nodeAlloc ≤ u → oldTr.nodeLeafItem u = 0) →
      ∀ loc_dp (u_dp : Fin fl.U),
        bufCheckSlot oldTr (extractFastMeta fl s₀.mem).drainPos =
          some ((extractFastMeta fl s₀.mem).tryBkt, loc_dp) →
        fastKeyAt fl bp θ_bkt s₀.mem (extractFastMeta fl s₀.mem).tryBkt loc_dp = u_dp.val →
        ∃ hs_t : (extractFastMeta fl s₀.mem).trySalt < sMaxWhp fl.c fl.N,
          (Memory.spec 0).clientResult s₀
            (fastBTreeLookupProg ⟨fl.pBase, (extractFastMeta fl s₀.mem).tryBkt,
              tryRoleOf ((extractFastMeta fl s₀.mem).curRole (extractFastMeta fl s₀.mem).tryBkt),
              fpHash fl.c fl.U fl.N θ_fp
                ⟨(extractFastMeta fl s₀.mem).trySalt, hs_t⟩ u_dp⟩) = (0, 0)
  /-- All 3-role B+-tree slice memory representations are preserved across commit. -/
  bt_pres :
    ∀ b' < numBucketsWhp fl.N, ∀ role' < 3, ∀ sl₂,
      (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ s₀.mem →
      (fl.btL.toSliceRef b' role').MemRep fl.btL.nSlice sl₂ t.mem
  /-- Winning candidate salt installed in `bktSalt tryBkt`. -/
  bktSalt_eq :
    (extractFastMeta fl t.mem).bktSalt =
      Function.update (extractFastMeta fl s₀.mem).bktSalt
        (extractFastMeta fl s₀.mem).tryBkt (extractFastMeta fl s₀.mem).trySalt
  /-- Rotated candidate slice role installed in `curRole tryBkt`. -/
  curRole_eq :
    (extractFastMeta fl t.mem).curRole =
      Function.update (extractFastMeta fl s₀.mem).curRole (extractFastMeta fl s₀.mem).tryBkt
        (tryRoleOf ((extractFastMeta fl s₀.mem).curRole (extractFastMeta fl s₀.mem).tryBkt))
  /-- Candidate insertion count installed in `curIns tryBkt`. -/
  curIns_eq :
    (extractFastMeta fl t.mem).curIns =
      Function.update (extractFastMeta fl s₀.mem).curIns
        (extractFastMeta fl s₀.mem).tryBkt (extractFastMeta fl s₀.mem).tryIns

/-- Complete postcondition structure for `drainTryStepProg`: preserves `Memory.WellFormed`,
`frontier`, `FastEpochInvGen` (fixing `bp` and the abstract dictionary `s_abs`), both `BufTrie`s,
`fl.io.ownedSet`, external memory outside `fl.OwnsFastAddr`, non-try control metadata, no-op when
`tryAct = 0`, and the 3-way active trichotomy (`DrainTryStepScan`, `DrainTryStepAdvance`, or
`DrainTryStepCommit`) when `tryAct = 1`. -/
structure DrainTryStepOut (slackCur : ℕ) (fl : FastEpochLayout) (bp : BlockPoolState)
    (w slack : ℕ) (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
    (s_abs : Fin fl.U → Option (Fin fl.V)) (s₀ t : Memory.State) : Prop where
  /-- Post-state remains `w`-bit word well-formed. -/
  wf : Memory.WellFormed w t
  /-- Memory frontier is unchanged. -/
  frontier_eq : t.frontier = s₀.frontier
  /-- Full 3-tier `FastEpochInvGen` invariant is preserved with unchanged `bp` and `s_abs`. -/
  inv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp t.mem s_abs
  /-- Both `BufTrie` memory representations are untouched. -/
  trie_pres :
    ∀ (r : ℕ) (tr : BufTrie),
      (fl.trieL.toBufRt r).MemRep tr s₀.mem → (fl.trieL.toBufRt r).MemRep tr t.mem
  /-- Slot I/O memory (`fl.io.ownedSet`) is untouched. -/
  io_pres : ∀ a ∈ fl.io.ownedSet, t.mem a = s₀.mem a
  /-- All allocated words outside `fl.OwnsFastAddr` are untouched. -/
  outside_pres : ∀ a < s₀.frontier, ¬fl.OwnsFastAddr a → t.mem a = s₀.mem a
  /-- Active buffer role is unchanged. -/
  curBufRole_eq : (extractFastMeta fl t.mem).curBufRole = (extractFastMeta fl s₀.mem).curBufRole
  /-- Sub-epoch step counter is unchanged. -/
  subStep_eq : (extractFastMeta fl t.mem).subStep = (extractFastMeta fl s₀.mem).subStep
  /-- Drain cursor is unchanged. -/
  drainPos_eq : (extractFastMeta fl t.mem).drainPos = (extractFastMeta fl s₀.mem).drainPos
  /-- Per-bucket shadow compaction cursors are unchanged. -/
  shadowCode_eq : (extractFastMeta fl t.mem).shadowCode = (extractFastMeta fl s₀.mem).shadowCode
  /-- Per-bucket shadow insertion counts are unchanged. -/
  shadowIns_eq : (extractFastMeta fl t.mem).shadowIns = (extractFastMeta fl s₀.mem).shadowIns
  /-- Inactive state (`tryAct = 0`) is a strict no-op. -/
  inactive_eq : (extractFastMeta fl s₀.mem).tryAct = 0 → t = s₀
  /-- Active state (`tryAct = 1`) satisfies the 3-way scan / advance / commit trichotomy. -/
  active_cases :
    (extractFastMeta fl s₀.mem).tryAct = 1 →
      DrainTryStepScan fl bp s₀ t ∨
      DrainTryStepAdvance fl θ_bkt θ_fp s_abs s₀ t ∨
      DrainTryStepCommit fl bp θ_bkt θ_fp s₀ t

/-! ## Section 2: `RealizesBounded` Certificate (`realizesBounded_drainTryStep`) -/

/-- Parameter-free `RealizesBounded .exact` certificate for `drainTryStepProg` (`¬ReadsWidth`,
`work = 0`). -/
theorem realizesBounded_drainTryStep :
    RealizesBounded .exact drainTryStepProg
      (WordEncoding.encode (α := ℕ)) (WordEncoding.encode (α := Unit))
      FastEpochInvPre (fun _ _ => 0) := by
  have hrm := realizesBounded_fastReadMeta
  have hrc := realizesBounded_fastReadBktCnt
  have hsc := realizesBounded_drainTryScanSlot
  have hdp := realizesBounded_drainTryCheckDp
  have hcm := realizesBounded_commitTrySalt
  have had := realizesBounded_advanceTrySalt
  unfold drainTryStepProg
  realize
  all_goals
    obtain ⟨slackCur, fl, bp, slack, θ_bkt, θ_fp, s_abs, rfl, hv, hinv⟩ := h
    have hr := hinv.ready hv rfl
    have h11 : s.mem (fl.pBase + 11) = numBucketsWhp fl.N := hinv.param_table 11 (by decide)
    have hrm6 := client_of_load_framedTriple (fastReadMetaProg_framedTriple hr (by decide : 6 < 18))
    have hrm7 := client_of_load_framedTriple (fastReadMetaProg_framedTriple hr (by decide : 7 < 18))
    simp only [StateTransitionSpec.clientResult] at hrm6 hrm7
    simp only [StateTransitionSpec.clientResult, hrm6.1, hrm6.2, hrm7.1, hrm7.2, h11] at *
    first
    | exact hv.fits_of_lt_2048 (by decide)
    | exact hmem.fits_of_lt_frontier (lt_of_lt_of_le (by omega)
        (FastProgPre.pBase_bound ⟨fl, rfl, hr⟩).2)
    | exact ⟨fl, rfl, hr⟩
    | (have hta : s.mem (fl.metaBase + 6) = 1 := by omega
       have hb : s.mem (fl.metaBase + 7) < numBucketsWhp fl.N := by omega
       have hcnt := client_of_load_framedTriple
         (fastReadBktCntProg_framedTriple hr hinv.bp_inv.1 hb)
       have hrm9 := client_of_load_framedTriple
         (fastReadMetaProg_framedTriple hr (by decide : 9 < 18))
       obtain ⟨_, _, _, hdp_s, -, -, hdp_eq, -⟩ :=
         (drainTryCheckDpProg_framedTriple hv hinv hta).exists_eq
       have hdp_st : (Memory.spec 0).clientState s (drainTryCheckDpProg fl.pBase) = s :=
         hdp_s.trans hdp_eq
       simp only [StateTransitionSpec.clientResult] at hcnt hrm9
       simp only [StateTransitionSpec.clientResult, hcnt.1, hcnt.2, hrm9.1, hrm9.2, hdp_st] at *
       first
       | exact ⟨fl, rfl, hr⟩
       | exact ⟨fl, bp, rfl, hr, hinv.bp_inv.1, hinv.bp_inv.2.1.core, hb⟩
       | exact ⟨slackCur, fl, bp, slack, θ_bkt, θ_fp, s_abs, rfl, hv, hinv, hta⟩
       | exact ⟨slackCur, fl, bp, slack, θ_bkt, θ_fp, s_abs, rfl, hv, hinv, hta, rfl, rfl,
           by omega⟩)

/-! ## Section 3: `Memory.FramedTriple` Specification (`drainTryStepProg_framedTriple`) -/

private theorem drainTryStep_frame_pres {fl : FastEpochLayout} {w : ℕ} {s₀ t : Memory.State}
    (hv : fl.Valid w s₀.frontier)
    (hmod : Memory.Modifies (drainTryStepFrame fl) s₀ t) :
    (∀ (r : ℕ) (tr : BufTrie),
      (fl.trieL.toBufRt r).MemRep tr s₀.mem → (fl.trieL.toBufRt r).MemRep tr t.mem) ∧
    (∀ a ∈ fl.io.ownedSet, t.mem a = s₀.mem a) ∧
    (∀ a < s₀.frontier, ¬fl.OwnsFastAddr a → t.mem a = s₀.mem a) := by
  have hS : ∀ a ∈ drainTryStepFrame fl, TrySaltMemBound fl a := fun a ha => by
    rcases ha with ha | rfl | rfl | rfl | rfl
    · exact shadow_owned_mem_tryBound (b := 0) (shRole := 0) hv (Or.inl ha)
    all_goals exact Or.inl ⟨by omega, by omega⟩
  exact ⟨shadow_trie_congr hv hS hmod,
    fun a ha => hmod.2 a (hv.io_frontier.mem_owned_lt ha) fun haS => by
      rcases hS a haS with hsc | hbm | hbt
      · exact hv.disj_fast_io a (Or.inl ⟨by omega, by omega⟩) ha
      all_goals exact hv.disj_fast_io a (Or.inr ⟨by wram_omega, by wram_omega⟩) ha,
    fun a hfr hnot => hmod.2 a hfr fun haS => hnot (by
      rcases hS a haS with hsc | hbm | hbt
      · exact Or.inl ⟨by omega, by omega⟩
      all_goals exact Or.inr (Or.inr (Or.inl ⟨by wram_omega, by wram_omega⟩)))⟩

private theorem drainTryStepFrame_sub {fl : FastEpochLayout} {A : Set ℕ} {k : ℕ}
    (hA : A ⊆ fl.btL.OwnsAddr) (hk : k = 6 ∨ k = 8) :
    A ∪ {fl.metaBase + 2, fl.metaBase + k, fl.metaBase + 9} ⊆ drainTryStepFrame fl := by
  rintro a (ha | rfl | rfl | rfl)
  · exact Or.inl (hA ha)
  · exact Or.inr (Or.inl rfl)
  · rcases hk with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

private theorem drainTryStep_end_ft {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState}
    {w slack : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s_abs : Fin fl.U → Option (Fin fl.V)} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hv : fl.Valid w s₀.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s₀.mem s_abs)
    (hta1 : (extractFastMeta fl s₀.mem).tryAct = 1)
    (htp_cnt : (extractFastMeta fl s₀.mem).tryPos =
      bp.bktCount (extractFastMeta fl s₀.mem).tryBkt) :
    Memory.FramedTriple w s₀
      (do
        let coll ← drainTryCheckDpProg fl.pBase
        if coll = 0 then
          commitTrySaltProg fl.pBase
        else
          advanceTrySaltProg fl.pBase)
      (475 + 4 * dTabWhp fl.c * (cTabWhp fl.c + 2)) (drainTryStepFrame fl) fun _ t =>
        DrainTryStepOut slackCur fl bp w slack θ_bkt θ_fp s_abs s₀ t := by
  have hdp := (drainTryCheckDpProg_framedTriple hv hinv hta1).frame_mono
    (Set.empty_subset (drainTryStepFrame fl))
  refine Memory.FramedTriple.mono
    (c := (424 + 4 * dTabWhp fl.c * (cTabWhp fl.c + 2)) + 51) ?_ (by omega) fun _ _ h => h
  refine Memory.FramedTriple.bind_same (c₂ := 51)
    (hdp.mono le_rfl fun coll s₁ ⟨hs₁, hdp_out⟩ => ?_)
  rw [hs₁]
  by_cases hc0 : coll = 0
  · rw [ite_eq_left hc0]
    rcases hdp_out with ⟨_, hdp_ok⟩ | ⟨h1, _⟩
    · obtain ⟨_, _, _, _, _, htiers⟩ := hinv.tiers
      have ht_inv := htiers.try_inv hta1
      obtain ⟨_, _, _, h8L_N, hsmax_N, _⟩ := large_bounds_lt_n_max hv.thresh_le
      have hti_N : (extractFastMeta fl s₀.mem).tryIns ≤ fl.N := by
        have := ht_inv.work_le
        omega
      have hci := commitTrySaltProg_inv hwf hv hinv hta1 htp_cnt
      have hcf := commitTrySaltProg_framedTriple hwf (hinv.ready hv rfl) ht_inv.tryBkt_lt
        (ht_inv.trySalt_lt.le.trans hsmax_N.le) hti_N
      have hmod := hci.modifies.mono (drainTryStepFrame_sub Set.subset_union_left (Or.inl rfl))
      obtain ⟨hwt, hfrt, hinvt, hfmt⟩ := hci.post
      obtain ⟨htr, hio, hout⟩ := drainTryStep_frame_pres hv hmod
      exact Memory.framedTriple_iff.mpr ⟨hci.validHistory, hci.cost_le, hmod,
        ⟨hwt, hfrt, hinvt, htr, hio, hout, by rw [hfmt], by rw [hfmt], by rw [hfmt],
          by rw [hfmt], by rw [hfmt], fun h0 => absurd (h0.symm.trans hta1) Nat.zero_ne_one,
          fun _ => Or.inr (Or.inr ⟨htp_cnt, by rw [hfmt], by rw [hfmt], by rw [hfmt], hdp_ok,
            hcf.post.2.2.2.2.2, by rw [hfmt], by rw [hfmt], by rw [hfmt]⟩)⟩⟩
    · exact absurd (hc0.symm.trans h1) Nat.zero_ne_one
  · rw [ite_eq_right hc0]
    rcases hdp_out with ⟨h0, _⟩ | ⟨_, hs_t, u, v, huv, hsu, hsv, hbu, hbv, hfp, -⟩
    · exact absurd h0 hc0
    · have hadv := advanceTrySaltProg_inv hwf hv hinv hta1
      have hmod := hadv.modifies.mono (drainTryStepFrame_sub Set.subset_union_left (Or.inr rfl))
      obtain ⟨hwt, hfrt, hinvt, hfmt⟩ := hadv.post
      obtain ⟨htr, hio, hout⟩ := drainTryStep_frame_pres hv hmod
      exact Memory.framedTriple_iff.mpr ⟨hadv.validHistory, hadv.cost_le.trans (by decide), hmod,
        ⟨hwt, hfrt, hinvt, htr, hio, hout, by rw [hfmt], by rw [hfmt], by rw [hfmt],
          by rw [hfmt], by rw [hfmt], fun h0 => absurd (h0.symm.trans hta1) Nat.zero_ne_one,
          fun _ => Or.inr (Or.inl ⟨(congrArg FastEpochMeta.tryAct hfmt).trans hta1,
            by rw [hfmt], by rw [hfmt], by rw [hfmt], by rw [hfmt], by rw [hfmt], by rw [hfmt],
            by rw [hfmt], hs_t, u, v, huv, hsu, hsv, hbu, hbv, hfp⟩)⟩⟩

/-- `Memory.FramedTriple` specification for `drainTryStepProg`
(`cost ≤ 3147 + 6 * dTabWhp fl.c * (cTabWhp fl.c + 2)`, `S = drainTryStepFrame fl`): preserves
`FastEpochInvGen` unconditionally on all hash seeds and returns `DrainTryStepOut`. -/
theorem drainTryStepProg_framedTriple {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState}
    {w slack : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s_abs : Fin fl.U → Option (Fin fl.V)} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hv : fl.Valid w s₀.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s₀.mem s_abs) :
    Memory.FramedTriple w s₀ (drainTryStepProg fl.pBase)
      (3147 + 6 * dTabWhp fl.c * (cTabWhp fl.c + 2)) (drainTryStepFrame fl) fun _ t =>
        DrainTryStepOut slackCur fl bp w slack θ_bkt θ_fp s_abs s₀ t := by
  have hr := hinv.ready hv rfl
  have hp_fr := (FastProgPre.pBase_bound ⟨fl, rfl, hr⟩).2
  have h11 : s₀.mem (fl.pBase + 11) = numBucketsWhp fl.N := hinv.param_table 11 (by decide)
  have hm6 := fastReadMetaProg_framedTriple hr (by decide : 6 < 18)
  have hm7 := fastReadMetaProg_framedTriple hr (by decide : 7 < 18)
  have hm9 := fastReadMetaProg_framedTriple hr (by decide : 9 < 18)
  unfold drainTryStepProg
  refine Memory.FramedTriple.mono
    (c := 2 + (2 + ((30 + (2 + (3110 + 6 * dTabWhp fl.c * (cTabWhp fl.c + 2)))) + 1))) ?_
    (by omega) fun _ _ h => h
  framed_triple_step
  framed_triple_step
  framed_triple_step
  rw [h11]
  by_cases hta1 : (extractFastMeta fl s₀.mem).tryAct = 1
  · obtain ⟨_, _, _, _, _, htiers⟩ := hinv.tiers
    have ht_inv := htiers.try_inv hta1
    have hb := ht_inv.tryBkt_lt
    have hcnt := fastReadBktCntProg_framedTriple hr hinv.bp_inv.1 hb
    rw [ite_eq_left (show s₀.mem (fl.metaBase + 6) = 1 ∧
      s₀.mem (fl.metaBase + 7) < numBucketsWhp fl.N from ⟨hta1, hb⟩)]
    framed_triple_step
    framed_triple_step
    by_cases htp_lt : (extractFastMeta fl s₀.mem).tryPos <
        bp.bktCount (extractFastMeta fl s₀.mem).tryBkt
    · rw [ite_eq_left (show s₀.mem (fl.metaBase + 9) <
        bp.bktCount (extractFastMeta fl s₀.mem).tryBkt from htp_lt)]
      have hsc := drainTryScanSlotProg_framedTriple hwf hv hinv hta1 htp_lt
      have hmod := hsc.modifies.mono (drainTryStepFrame_sub Set.Subset.rfl (Or.inr rfl))
      obtain ⟨hwt, hfrt, hinvt, hcb, hss, hdp, hcr, hci, hsc', hsi, hcase⟩ := hsc.post
      obtain ⟨htr, hio, hout⟩ := drainTryStep_frame_pres hv hmod
      refine Memory.framedTriple_iff.mpr ⟨hsc.validHistory, hsc.cost_le, hmod,
        ⟨hwt, hfrt, hinvt, htr, hio, hout, hcb, hss, hdp, hsc', hsi,
          fun h0 => absurd (h0.symm.trans hta1) Nat.zero_ne_one, fun _ => ?_⟩⟩
      rcases hcase with ⟨ha1, htb, hts, htp, hti, hbs⟩ | ⟨ha1, htb, htp, hti, hts, hbs, hcol⟩
      · exact Or.inl ⟨htp_lt, ha1, htb, hts, htp, hti, hbs, hcr, hci⟩
      · exact Or.inr (Or.inl ⟨ha1, htb, htp, hti, hts, hbs, hcr, hci, hcol⟩)
    · rw [ite_eq_right (show ¬s₀.mem (fl.metaBase + 9) <
        bp.bktCount (extractFastMeta fl s₀.mem).tryBkt from htp_lt)]
      have htp_cnt := le_antisymm ht_inv.tryPos_le (Nat.not_lt.mp htp_lt)
      exact (drainTryStep_end_ft hwf hv hinv hta1 htp_cnt).mono (by
        have := Nat.mul_le_mul_right (cTabWhp fl.c + 2)
          (Nat.mul_le_mul_right (dTabWhp fl.c) (by decide : 4 ≤ 6))
        omega) fun _ _ h => h
  · rw [ite_eq_right (show ¬(s₀.mem (fl.metaBase + 6) = 1 ∧
      s₀.mem (fl.metaBase + 7) < numBucketsWhp fl.N) from fun ⟨h1, _⟩ => hta1 h1)]
    exact Memory.FramedTriple.pure ⟨hwf, rfl, hinv, fun _ _ h => h, fun _ _ => rfl,
      fun _ _ _ => rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun h1 => absurd h1 hta1⟩

/-! ## Section 4: Unconditional Non-Vacuity & Execution Witness -/

private example :
    (∃ (w : ℕ) (fl : FastEpochLayout) (s₀ : Memory.State),
      FastEpochInvPre w fl.pBase s₀ ∧
      (Memory.spec 0).clientState s₀ (drainTryStepProg fl.pBase) = s₀) ∧
    (∃ (w : ℕ) (fl : FastEpochLayout) (b₀ : ℕ) (s₁ s₂ s₃ : Memory.State),
      FastEpochInvPre w fl.pBase s₁ ∧
      s₂ = (Memory.spec 0).clientState s₁ (drainTryStepProg fl.pBase) ∧
      s₃ = (Memory.spec 0).clientState s₂ (drainTryStepProg fl.pBase) ∧
      (extractFastMeta fl s₂.mem).tryAct = 1 ∧
      (extractFastMeta fl s₂.mem).tryPos = 1 ∧
      (extractFastMeta fl s₃.mem).tryAct = 0 ∧
      (extractFastMeta fl s₃.mem).curRole b₀ = tryRoleOf ((extractFastMeta fl s₁.mem).curRole b₀) ∧
      (extractFastMeta fl s₃.mem).curRole b₀ ≠ (extractFastMeta fl s₁.mem).curRole b₀) := by
  have hzero : ∃ (w : ℕ) (fl : FastEpochLayout) (s₀ : Memory.State),
      FastEpochInvPre w fl.pBase s₀ ∧
      (Memory.spec 0).clientState s₀ (drainTryStepProg fl.pBase) = s₀ := by
    obtain ⟨w, fl, θ_bkt, θ_fp, s₀, -, hv, hwf₀, _, hinv₀, -, -, hm⟩ :=
      FastEpochInv.exists_zero_witness
    have hm6 : (extractFastMeta fl s₀.mem).tryAct = 0 :=
      hm _ (by omega) (by omega) (by omega) (by omega)
    obtain ⟨_, _, _, hs_eq, -, -, hout⟩ :=
      (drainTryStepProg_framedTriple hwf₀ hv hinv₀).exists_eq
    exact ⟨w, fl, s₀, ⟨0, fl, _, 0, θ_bkt, θ_fp, fun _ => none, rfl, hv, hinv₀⟩,
      hs_eq.trans (hout.inactive_eq hm6)⟩
  refine ⟨hzero, ?_⟩
  obtain ⟨w, fl, bp₁, θ_bkt, θ_fp, s₀, u₀, v₀, hv₀, hwf₀, _, hinv₀, hb₀, hbc1, hm4, hm6, hsc0⟩ :=
    FastEpochInv.exists_one_slot_witness
  set b₀ := feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u₀.val
  have hq_half : 0 < qEpochWhp fl.N / 2 :=
    Nat.div_pos ((by decide : 2 ≤ 2 ^ 18).trans (Nat.pow_le_pow_left (two_le_slabScale fl.N) 18))
      (by decide)
  obtain ⟨_, s₁, -, _, -, -, hwf₁, hfr₁, hinv₁, hfm₁⟩ := (startTrySaltProg_inv hwf₀ hv₀ hinv₀
    (show s₀.mem (fl.metaBase + 4) < qEpochWhp fl.N / 2 from hm4.symm ▸ hq_half)
    hm6 hb₀ hsc0).exists_eq
  have hta1 : (extractFastMeta fl s₁.mem).tryAct = 1 := by rw [hfm₁]
  have htb1 : (extractFastMeta fl s₁.mem).tryBkt = b₀ := by rw [hfm₁]
  have htp1 : (extractFastMeta fl s₁.mem).tryPos = 0 := by rw [hfm₁]
  have hno_col {s_pre s : Memory.State} (hadv : DrainTryStepAdvance fl θ_bkt θ_fp
      (Function.update (fun (_ : Fin fl.U) => (none : Option (Fin fl.V))) u₀ (some v₀)) s_pre s) :
      False := by
    obtain ⟨_, u, v, huv, hsu, hsv, -⟩ := hadv.collision
    by_cases hu : u = u₀
    · rw [Function.update_of_ne (fun hv => huv (hu.trans hv.symm))] at hsv
      exact hsv rfl
    · rw [Function.update_of_ne hu] at hsu
      exact hsu rfl
  obtain ⟨_, s₂, -, hs₂, -, -, hout₂⟩ :=
    (drainTryStepProg_framedTriple hwf₁ (hfr₁.symm ▸ hv₀) hinv₁).exists_eq
  rcases hout₂.active_cases hta1 with hsc₂ | hadv₂ | hcm₂
  · have htp₂ : (extractFastMeta fl s₂.mem).tryPos = 1 := hsc₂.tryPos_eq.trans (by rw [htp1])
    obtain ⟨_, s₃, -, hs₃, -, -, hout₃⟩ :=
      (drainTryStepProg_framedTriple hout₂.wf (hout₂.frontier_eq.symm ▸ hfr₁.symm ▸ hv₀)
        hout₂.inv).exists_eq
    rcases hout₃.active_cases hsc₂.tryAct_eq with hsc₃ | hadv₃ | hcm₃
    · exfalso
      have := hsc₃.tryPos_lt
      rw [htp₂, hsc₂.tryBkt_eq, htb1, hbc1] at this
      omega
    · exact (hno_col hadv₃).elim
    · have hcr₃ : (extractFastMeta fl s₃.mem).curRole b₀ =
          tryRoleOf ((extractFastMeta fl s₁.mem).curRole b₀) := by
        rw [hcm₃.curRole_eq, hsc₂.tryBkt_eq, htb1, Function.update_self, hsc₂.curRole_eq]
      exact ⟨w, fl, b₀, s₁, s₂, s₃, ⟨0, fl, bp₁, 0, θ_bkt, θ_fp, _, rfl, hfr₁.symm ▸ hv₀, hinv₁⟩,
        hs₂.symm, hs₃.symm, hsc₂.tryAct_eq, htp₂, hcm₃.tryAct_eq, hcr₃,
        hcr₃.symm ▸ (tryRoleOf_lt_and_ne _).2.1⟩
  · exact (hno_col hadv₂).elim
  · exfalso
    have := hcm₂.tryPos_eq_cnt
    rw [htp1, htb1, hbc1] at this
    cases this

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
