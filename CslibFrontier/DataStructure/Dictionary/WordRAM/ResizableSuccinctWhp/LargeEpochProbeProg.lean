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
# Large-Epoch 3-Tier Probe and Query Programs (`LargeEpochProbeProg`)

Word-RAM realization layer ([BenderFarachColtonKuszmaulKuszmaul2024], Sections 4–6) stacked atop
`LargeEpochTierProg`: full read-only 3-tier `fastProbeProg` (`BufCur` → `BufOld` during
`subStep < Q / 2` → `BTree`) and `fastQueryProg`, certified with `Memory.FramedTriple`
(`S = ∅`, exact on all hash seeds) and parameter-free `RealizesBounded .exact` (`¬ReadsWidth`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FastEpochKeyArgs`,
  `FastProbeResult` (plus shared `EpochQueryResult` from FallbackBaseProg): word-encoded
  input/result records for `fastProbeProg` and `fastQueryProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastProbeProg`,
  `fastQueryProg`: read-only 3-tier probe and dictionary query programs (`S = ∅`, `¬ReadsWidth`).

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastProbeProg_framedTriple`,
  `realizesBounded_fastProbe`, `clientState_fastProbeProg`: exact `Memory.FramedTriple` (`S = ∅`),
  parameter-free `RealizesBounded .exact`, and state-preservation certificates for `fastProbeProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastQueryProg_framedTriple`,
  `realizesBounded_fastQuery`, `clientState_fastQueryProg`: exact `Memory.FramedTriple` (`S = ∅`),
  parameter-free `RealizesBounded .exact`, and state-preservation certificates for `fastQueryProg`.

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

/-! ## Section 1: Tier-3 Tail and Miss-`BufCur` Helpers -/

/-- Two-word key-operation arguments `(pBase, key)` for `fastProbeProg` and `fastQueryProg`. -/
structure FastEpochKeyArgs where
  /-- Base word address of the 64-word static epoch parameter block. -/
  pBase : ℕ
  /-- Abstract key word `u_val` (possibly out of bounds `≥ U`, guarded at runtime). -/
  key : ℕ
  deriving DecidableEq

/-- Faithful 2-word register encoding of `FastEpochKeyArgs`. -/
word_enc_structure encFastEpochKeyArgs : FastEpochKeyArgs where
  pBase : wordWords, key : wordWords

instance : WordEncoding FastEpochKeyArgs := ⟨2, encFastEpochKeyArgs⟩

/-- Five-word 3-tier probe result `(tierHit, rKeyColl, bkt, hitLoc, hitVal)`. -/
structure FastProbeResult where
  /-- Hit tier indicator (`0` = miss, `1` = `BufCur`, `2` = `BufOld`, `3` = `BTree`). -/
  tierHit : ℕ
  /-- Reduced-key collision flag (`1` if a reduced-key collision occurred in `BufCur`/`BufOld`). -/
  rKeyColl : ℕ
  /-- Feistel bucket index `b` (`0` when `key ≥ U`). -/
  bkt : ℕ
  /-- Matched bucket-local slot index (`0` on miss). -/
  hitLoc : ℕ
  /-- Matched value word (`0` on miss). -/
  hitVal : ℕ
  deriving DecidableEq

/-- Faithful 5-word register encoding of `FastProbeResult`. -/
word_enc_structure encFastProbeResult : FastProbeResult where
  tierHit : wordWords, rKeyColl : wordWords, bkt : wordWords,
  hitLoc : wordWords, hitVal : wordWords

instance : WordEncoding FastProbeResult := ⟨5, encFastProbeResult⟩

private structure FastProbeBTreeTailArgs where
  pBase : ℕ
  key : ℕ
  b : ℕ
  qU : ℕ
  coll : ℕ
  deriving DecidableEq

private word_enc_structure encFastProbeBTreeTailArgs : FastProbeBTreeTailArgs where
  pBase : wordWords, key : wordWords, b : wordWords, qU : wordWords, coll : wordWords

private instance : WordEncoding FastProbeBTreeTailArgs := ⟨5, encFastProbeBTreeTailArgs⟩

private def fastProbeBTreeTailProg : FastProbeBTreeTailArgs → Memory.Prog FastProbeResult
  | args => do
    let c3 ← fastCheckBTreeProg ⟨args.pBase, args.key, args.b, args.qU⟩
    if c3.found = 1 then
      pure ⟨3, args.coll, args.b, c3.loc, c3.val⟩
    else
      pure ⟨0, args.coll, args.b, 0, 0⟩

private theorem realizesBounded_fastProbeBTreeTail :
    RealizesBounded .exact fastProbeBTreeTailProg
      (WordEncoding.encode (α := FastProbeBTreeTailArgs))
      (WordEncoding.encode (α := FastProbeResult))
      (fun w args s => FastEpochQueryPre w args.pBase s) (fun _ _ => 0) := by
  realize [realizesBounded_fastCheckBTree] cases ⟨pBase, u_val, b, q_u, coll⟩
  all_goals
    obtain ⟨fl, bp, slack, θ_bkt, θ_fp, s_abs, rfl, hv, hinv⟩ := h
    exact hv.fits_of_lt_2048 (by decide)

private structure FastProbeMissCurArgs where
  pBase : ℕ
  key : ℕ
  curRole : ℕ
  c1Coll : ℕ
  b : ℕ
  qU : ℕ
  rk : ℕ
  deriving DecidableEq

private word_enc_structure encFastProbeMissCurArgs : FastProbeMissCurArgs where
  pBase : wordWords, key : wordWords, curRole : wordWords, c1Coll : wordWords,
  b : wordWords, qU : wordWords, rk : wordWords

private instance : WordEncoding FastProbeMissCurArgs := ⟨7, encFastProbeMissCurArgs⟩

private def fastProbeMissCurProg : FastProbeMissCurArgs → Memory.Prog FastProbeResult
  | args => do
    let sub ← fastReadMetaProg (args.pBase, 4)
    let qMax ← Memory.read (args.pBase + 23)
    if sub < (qMax >>> 1) then do
      let c2 ← fastCheckTrieRoleProg ⟨args.pBase, 1 - args.curRole, args.rk, args.b, args.qU⟩
      if c2.found = 1 then
        pure ⟨2, 0, args.b, c2.loc, c2.val⟩
      else if args.c1Coll = 1 then
        fastProbeBTreeTailProg ⟨args.pBase, args.key, args.b, args.qU, 1⟩
      else if c2.coll = 1 then
        fastProbeBTreeTailProg ⟨args.pBase, args.key, args.b, args.qU, 1⟩
      else
        fastProbeBTreeTailProg ⟨args.pBase, args.key, args.b, args.qU, 0⟩
    else
      fastProbeBTreeTailProg ⟨args.pBase, args.key, args.b, args.qU, args.c1Coll⟩

private def FastProbeMissCurPre (w : ℕ) (args : FastProbeMissCurArgs)
    (s : Memory.State) : Prop :=
  ∃ (fl : FastEpochLayout) (bp : BlockPoolState) (slack : ℕ)
    (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
    (s_abs : Fin fl.U → Option (Fin fl.V)) (hu : args.key < fl.U),
    fl.pBase = args.pBase ∧ fl.Valid w s.frontier ∧
    FastEpochInv fl bp slack θ_bkt θ_fp s.mem s_abs ∧
    args.curRole = (extractFastMeta fl s.mem).curBufRole ∧
    args.b = feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) args.key ∧
    args.qU = keyQuotient (bWhp fl.N) args.key ∧
    args.rk = fpReducedKey fl.c fl.U fl.N θ_fp ⟨args.key, hu⟩

private theorem fastCheckTriePre_of_tier {fl : FastEpochLayout} {bp : BlockPoolState}
    {w slack role b qU : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
    {s_abs : Fin fl.U → Option (Fin fl.V)} {s : Memory.State} {tr : BufTrie}
    {mapFn : ℕ → Option (ℕ × ℕ)} (hv : fl.Valid w s.frontier)
    (hinv : FastEpochInv fl bp slack θ_bkt θ_fp s.mem s_abs) (u : Fin fl.U)
    (hrep : (fl.trieL.toBufRt role).MemRep tr s.mem)
    (hvb : ValidBufTrie (cTabWhp fl.c) (bCharWhp fl.N) tr mapFn)
    (hsnd : ∀ rk' b' loc', mapFn rk' = some (b', loc') →
      b' < numBucketsWhp fl.N ∧ loc' < bp.bktCount b' ∧
      ∃ u' : Fin fl.U, fpReducedKey fl.c fl.U fl.N θ_fp u' = rk' ∧
        fastKeyAt fl bp θ_bkt s.mem b' loc' = u'.val) :
    FastCheckTriePre w ⟨fl.pBase, role, fpReducedKey fl.c fl.U fl.N θ_fp u, b, qU⟩ s :=
  ⟨fl, bp, tr, mapFn, rfl, hinv.ready hv rfl, fpReducedKey_lt fl.c fl.U fl.N θ_fp u,
    hinv.bp_inv.1, hinv.bp_inv.2.1.core, hrep, hvb, fun _ _ _ hm =>
      let ⟨hb', hloc', _⟩ := hsnd _ _ _ hm
      ⟨hb', hloc'⟩⟩

private theorem realizesBounded_fastProbeMissCur :
    RealizesBounded .exact fastProbeMissCurProg
      (WordEncoding.encode (α := FastProbeMissCurArgs))
      (WordEncoding.encode (α := FastProbeResult))
      FastProbeMissCurPre (fun _ _ => 0) := by
  realize [realizesBounded_fastReadMeta, realizesBounded_fastCheckTrieRole,
    realizesBounded_fastProbeBTreeTail] cases ⟨pBase, u_val, curRole, c1Coll, b, q_u, rk⟩
  all_goals
    dsimp only [FastProbeMissCurPre] at h
    obtain ⟨fl, bp, slack, θ_bkt, θ_fp, s_abs, hu, rfl, hv, hinv, rfl, rfl, rfl, rfl⟩ := h
    have hr := hinv.ready hv rfl
    have hp := (FastProgPre.pBase_bound ⟨fl, rfl, hr⟩).2
    obtain ⟨hrm_res, hrm_st⟩ := client_of_load_framedTriple
      (fastReadMetaProg_framedTriple hr (by decide : 4 < 18))
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq6, _, _⟩ :=
      largeEpoch_param_bounds hv.thresh_le (hv.N_le_U.trans_lt hv.fits_U)
    have hq_lt : qEpochWhp fl.N < 2 ^ w :=
      (by omega : qEpochWhp fl.N < fl.N).trans (hv.N_le_U.trans_lt hv.fits_U)
    have hrole_lt := hinv.role_lt
    simp only [hrm_st, hrm_res, hinv.param_table 23 (by decide), FastEpochLayout.paramWord,
      Nat.shiftRight_one] at *
    first
    | exact ⟨fl, rfl, hr⟩
    | exact hmem.fits_of_lt_frontier (lt_of_lt_of_le (by omega) hp)
    | omega
    | exact ⟨fl, bp, slack, θ_bkt, θ_fp, s_abs, rfl, hv, hinv⟩
    | (obtain ⟨_, oldTr, _, mapOld, _, htiers⟩ := hinv.tiers
       have hsub_lt : (extractFastMeta fl s.mem).subStep < qEpochWhp fl.N / 2 := by assumption
       obtain ⟨hv_old, _, _, _, _, hold_snd⟩ := ite_eq_left hsub_lt ▸ htiers.old_half
       have hsnd_old := fun rk' b' loc' hm' => (hold_snd rk' b' loc' hm').2
       first
       | exact fastCheckTriePre_of_tier hv hinv ⟨u_val, hu⟩ htiers.old_mem_rep hv_old hsnd_old
       | (have hct_st := (framedTriple_iff_realization.mp
            (fastCheckTrieRoleProg_framedTriple (role := 1 - (extractFastMeta fl s.mem).curBufRole)
              hv hinv htiers.old_mem_rep hv_old hsnd_old ⟨u_val, hu⟩)).2.2.2.1
          simp only [hct_st] at *
          exact ⟨fl, bp, slack, θ_bkt, θ_fp, s_abs, rfl, hv, hinv⟩))

section ProbeCtx

variable {slackCur : ℕ} {fl : FastEpochLayout} {bp : BlockPoolState} {w slack : ℕ}
  {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N}
  {s_abs : Fin fl.U → Option (Fin fl.V)} {s : Memory.State}
  {curTr oldTr : BufTrie} {mapCur mapOld : ℕ → Option (ℕ × ℕ)}
  {mapBTree : ℕ → ℕ → Option ℕ}

private abbrev RKeyColl (fl : FastEpochLayout) (θ_fp : FpSeed fl.c fl.U fl.N)
    (s_abs : Fin fl.U → Option (Fin fl.V)) (u : Fin fl.U) : Prop :=
  ∃ u' : Fin fl.U, u' ≠ u ∧ s_abs u' ≠ none ∧
    fpReducedKey fl.c fl.U fl.N θ_fp u' = fpReducedKey fl.c fl.U fl.N θ_fp u

private def ProbeMissCurOut (fl : FastEpochLayout) (bp : BlockPoolState)
    (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N)
    (s_abs : Fin fl.U → Option (Fin fl.V)) (mem : ℕ → ℕ)
    (mapOld : ℕ → Option (ℕ × ℕ)) (mapBTree : ℕ → ℕ → Option ℕ)
    (u : Fin fl.U) (fpU c1Coll : ℕ) (res : FastProbeResult) : Prop :=
  let b := feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val
  let rk := fpReducedKey fl.c fl.U fl.N θ_fp u
  (∃ loc' < bp.bktCount b, (extractFastMeta fl mem).subStep < qEpochWhp fl.N / 2 ∧
      mapOld rk = some (b, loc') ∧ fastKeyAt fl bp θ_bkt mem b loc' = u.val ∧
      res = ⟨2, 0, b, loc', (fl.sysL.bpPairAt bp mem b loc').2⟩) ∨
  (∃ loc' < bp.bktCount b, ∃ coll, mapBTree b fpU = some loc' ∧
      fastKeyAt fl bp θ_bkt mem b loc' = u.val ∧
      res = ⟨3, coll, b, loc', (fl.sysL.bpPairAt bp mem b loc').2⟩) ∨
  (∃ coll ≤ 1, res = ⟨0, coll, b, 0, 0⟩ ∧
      (∀ loc', mapOld rk = some (b, loc') → fastKeyAt fl bp θ_bkt mem b loc' ≠ u.val) ∧
      (∀ loc', mapBTree b fpU = some loc' → fastKeyAt fl bp θ_bkt mem b loc' ≠ u.val) ∧
      (coll = 0 → c1Coll = 0 ∧ mapOld rk = none) ∧
      (coll = 1 → c1Coll = 1 ∨ RKeyColl fl θ_fp s_abs u))

private theorem fastProbeBTreeTail_ft (hv : fl.Valid w s.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs) (u : Fin fl.U)
    (hbt_tier : FastBTreeSliceInv fl bp θ_bkt θ_fp s.mem mapCur mapOld
      (feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val)
      (hinv.bkt_meta_bounds _ (feistelBucket_lt (bWhp fl.N) _ u.val)).bktSalt_lt
      (mapBTree (feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val)))
    (coll : ℕ) :
    let b := feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val
    let fpU := fpHash fl.c fl.U fl.N θ_fp
      ⟨(extractFastMeta fl s.mem).bktSalt b,
        (hinv.bkt_meta_bounds b (feistelBucket_lt (bWhp fl.N) _ u.val)).bktSalt_lt⟩ u
    Memory.FramedTriple w s
      (fastProbeBTreeTailProg ⟨fl.pBase, u.val, b, keyQuotient (bWhp fl.N) u.val, coll⟩)
      (365 + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2)) ∅ fun res t =>
        t = s ∧
        ((∃ loc' < bp.bktCount b, mapBTree b fpU = some loc' ∧
            fastKeyAt fl bp θ_bkt s.mem b loc' = u.val ∧
            res = ⟨3, coll, b, loc', (fl.sysL.bpPairAt bp s.mem b loc').2⟩) ∨
          (res = ⟨0, coll, b, 0, 0⟩ ∧
            ∀ loc', mapBTree b fpU = some loc' → fastKeyAt fl bp θ_bkt s.mem b loc' ≠ u.val)) := by
  dsimp only
  unfold fastProbeBTreeTailProg
  refine Memory.FramedTriple.call (c₂ := 0) (fastCheckBTreeProg_framedTriple hv hinv u hbt_tier)
    Set.Subset.rfl fun c3 t ⟨ht, hc3⟩ _ => ?_
  subst t
  have hb_lt := feistelBucket_lt (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val
  let fpU := fpHash fl.c fl.U fl.N θ_fp
    ⟨(extractFastMeta fl s.mem).bktSalt _, (hinv.bkt_meta_bounds _ hb_lt).bktSalt_lt⟩ u
  rcases (⟨_, rfl⟩ : ∃ mb, mapBTree (feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val)
      fpU = mb) with ⟨_ | loc', hm⟩
  · rw [hm] at hc3
    rw [hc3, ite_eq_right Nat.zero_ne_one]
    exact Memory.FramedTriple.pure ⟨rfl, Or.inr ⟨rfl, fun _ h => nomatch hm.symm.trans h⟩⟩
  · rw [hm] at hc3
    dsimp only at hc3
    split_ifs at hc3 with hkeq
    · rw [hc3.2, ite_eq_left rfl]
      exact Memory.FramedTriple.pure ⟨rfl, Or.inl ⟨loc', hc3.1, hm, hkeq, rfl⟩⟩
    · rw [hc3, ite_eq_right Nat.zero_ne_one]
      exact Memory.FramedTriple.pure
        ⟨rfl, Or.inr ⟨rfl, fun _ h => Option.some.inj (hm.symm.trans h) ▸ hkeq⟩⟩

private theorem fastProbeMissCur_ft (hv : fl.Valid w s.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs)
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp s.mem
      (fun b hb => (hinv.bkt_meta_bounds b hb).bktSalt_lt) curTr oldTr mapCur mapOld mapBTree)
    (u : Fin fl.U) {c1Coll : ℕ} (hc1 : c1Coll ≤ 1) :
    let fm := extractFastMeta fl s.mem
    let b := feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val
    let rk := fpReducedKey fl.c fl.U fl.N θ_fp u
    let fpU := fpHash fl.c fl.U fl.N θ_fp
      ⟨fm.bktSalt b, (hinv.bkt_meta_bounds b (feistelBucket_lt (bWhp fl.N) _ u.val)).bktSalt_lt⟩ u
    Memory.FramedTriple w s
      (fastProbeMissCurProg
        ⟨fl.pBase, u.val, fm.curBufRole, c1Coll, b, keyQuotient (bWhp fl.N) u.val, rk⟩)
      (444 + 2 * cTabWhp fl.c + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2)) ∅ fun res t =>
        t = s ∧ ProbeMissCurOut fl bp θ_bkt θ_fp s_abs s.mem mapOld mapBTree u fpU c1Coll res := by
  dsimp only
  have hr := hinv.ready hv rfl
  have hp_fr := (FastProgPre.pBase_bound ⟨fl, rfl, hr⟩).2
  have hb_lt := feistelBucket_lt (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val
  have hm4 := fastReadMetaProg_framedTriple hr (by decide : 4 < 18)
  have h23 : s.mem (fl.pBase + 23) = qEpochWhp fl.N := hinv.param_table 23 (by decide)
  let fm := extractFastMeta fl s.mem
  let b := feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val
  let rk := fpReducedKey fl.c fl.U fl.N θ_fp u
  let fpU := fpHash fl.c fl.U fl.N θ_fp ⟨fm.bktSalt b, (hinv.bkt_meta_bounds b hb_lt).bktSalt_lt⟩ u
  have htail (c : ℕ) (hle : c ≤ 1)
      (hno_o : ∀ l, mapOld rk = some (b, l) → fastKeyAt fl bp θ_bkt s.mem b l ≠ u.val)
      (h0 : c = 0 → c1Coll = 0 ∧ mapOld rk = none)
      (h1 : c = 1 → c1Coll = 1 ∨ RKeyColl fl θ_fp s_abs u) :=
    (fastProbeBTreeTail_ft hv hinv u (htiers.bt_tier b hb_lt) c).mono le_rfl
      (Q' := fun res t => t = s ∧
        ProbeMissCurOut fl bp θ_bkt θ_fp s_abs s.mem mapOld mapBTree u fpU c1Coll res)
      fun _ _ ⟨ht, h⟩ => ⟨ht, h.elim
        (fun ⟨l, hl, hm, hk, hres⟩ => Or.inr (Or.inl ⟨l, hl, c, hm, hk, hres⟩))
        (fun ⟨hres, hno_b⟩ => Or.inr (Or.inr ⟨c, hle, hres, hno_o, hno_b, h0, h1⟩))⟩
  unfold fastProbeMissCurProg
  dsimp only
  eapply Memory.FramedTriple.mono (hQ := fun _ _ => id)
  · iterate 2 framed_triple_step
    rw [h23, Nat.shiftRight_one]
    refine Memory.FramedTriple.ite (c := 441 + 2 * cTabWhp fl.c +
      2 * dTabWhp fl.c * (cTabWhp fl.c + 2)) (fun hsub => ?_) (fun hge => ?_)
    · obtain ⟨hv_old, _, _, _, _, hold_snd⟩ :=
        (ite_eq_left (c := fm.subStep < qEpochWhp fl.N / 2) hsub).mp htiers.old_half
      refine FramedTriple.mono ((fastCheckTrieRoleProg_framedTriple (role := 1 - fm.curBufRole)
          hv hinv htiers.old_mem_rep hv_old (fun _ _ _ hm => (hold_snd _ _ _ hm).2) u).call
          (c₂ := 365 + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2)) Set.Subset.rfl
          fun c2 t ⟨ht, hres⟩ _ => ?_) (by omega) fun _ _ => id
      subst t
      rcases hmo : mapOld (fpReducedKey fl.c fl.U fl.N θ_fp u) with _ | ⟨b', loc'⟩
      · simp only [hmo] at hres
        rw [hres, ite_eq_right Nat.zero_ne_one]
        exact Memory.FramedTriple.ite
          (fun hc => htail 1 le_rfl (fun _ h => nomatch hmo.symm.trans h)
            (fun h => nomatch h) (fun _ => Or.inl hc))
          (fun hc => by
            simpa only [Nat.zero_ne_one, ↓reduceIte] using htail 0 (Nat.zero_le _)
              (fun _ h => nomatch hmo.symm.trans h) (fun _ => ⟨by omega, hmo⟩) (fun h => nomatch h))
      · simp only [hmo] at hres
        split_ifs at hres with hk'
        · obtain ⟨rfl, hloc', rfl⟩ := hres
          rw [ite_eq_left rfl]
          exact Memory.FramedTriple.pure ⟨rfl, Or.inl ⟨loc', hloc', hsub, hmo, hk', rfl⟩⟩
        · obtain ⟨rfl, hw2⟩ := hres
          rw [ite_eq_right Nat.zero_ne_one]
          have h1 := htail 1 le_rfl (fun _ h => by
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hmo.symm.trans h))
              exact hk') (fun h => nomatch h) (fun _ => Or.inr hw2)
          exact Memory.FramedTriple.ite (fun _ => h1) fun _ => by simpa only [↓reduceIte] using h1
    · obtain ⟨hnone, -⟩ :=
        (ite_eq_right (c := fm.subStep < qEpochWhp fl.N / 2) hge).mp htiers.old_half
      exact (htail c1Coll hc1 (fun _ h => nomatch (congrFun hnone _).symm.trans h)
        (fun h => ⟨h, congrFun hnone _⟩) Or.inl).mono (by omega) fun _ _ => id
  · omega

private theorem probe_slot_pair
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs)
    (u : Fin fl.U) {loc' : ℕ}
    (hloc' : loc' < bp.bktCount (feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val))
    (hk' : fastKeyAt fl bp θ_bkt s.mem
      (feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val) loc' = u.val) :
    ∃ v : Fin fl.V, s_abs u = some v ∧
      fl.sysL.bpPairAt bp s.mem
        (feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val) loc' =
        (keyQuotient (bWhp fl.N) u.val, v.val) := by
  obtain ⟨u', v', hu', hv', -, hq', hs'⟩ :=
    hinv.bktSlot_refines (feistelBucket_lt (bWhp fl.N) _ u.val) hloc'
  obtain rfl : u' = u := Fin.ext (hu'.trans hk')
  exact ⟨v', hs', Prod.ext hq'.symm hv'.symm⟩

private theorem probe_miss_to_post
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs)
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp s.mem
      (fun b hb => (hinv.bkt_meta_bounds b hb).bktSalt_lt) curTr oldTr mapCur mapOld mapBTree)
    (u : Fin fl.U) {c1Coll : ℕ} {res : FastProbeResult}
    (hno_c : ∀ loc', mapCur (fpReducedKey fl.c fl.U fl.N θ_fp u) =
        some (feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val, loc') →
      fastKeyAt fl bp θ_bkt s.mem
        (feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val) loc' ≠ u.val)
    (hc0 : c1Coll = 0 → mapCur (fpReducedKey fl.c fl.U fl.N θ_fp u) = none)
    (hc1 : c1Coll = 1 → RKeyColl fl θ_fp s_abs u)
    (hout : ProbeMissCurOut fl bp θ_bkt θ_fp s_abs s.mem mapOld mapBTree u
      (fpHash fl.c fl.U fl.N θ_fp
        ⟨(extractFastMeta fl s.mem).bktSalt
          (feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val),
          (hinv.bkt_meta_bounds _ (feistelBucket_lt (bWhp fl.N) _ u.val)).bktSalt_lt⟩ u)
      c1Coll res) :
    let fm := extractFastMeta fl s.mem
    let b := feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val
    let rk := fpReducedKey fl.c fl.U fl.N θ_fp u
    let fpU := fpHash fl.c fl.U fl.N θ_fp
      ⟨fm.bktSalt b, (hinv.bkt_meta_bounds b (feistelBucket_lt (bWhp fl.N) _ u.val)).bktSalt_lt⟩ u
    res.bkt = b ∧
    match s_abs u with
    | some v =>
      (res.tierHit = 1 ∨ res.tierHit = 2 ∨ res.tierHit = 3) ∧
      (res.tierHit = 1 → mapCur rk = some (b, res.hitLoc)) ∧
      (res.tierHit = 2 → fm.subStep < qEpochWhp fl.N / 2 ∧ mapOld rk = some (b, res.hitLoc)) ∧
      (res.tierHit = 3 → mapBTree b fpU = some res.hitLoc) ∧
      res.hitLoc < bp.bktCount b ∧ res.hitVal = v.val ∧
      fastKeyAt fl bp θ_bkt s.mem b res.hitLoc = u.val ∧
      fl.sysL.bpPairAt bp s.mem b res.hitLoc = (keyQuotient (bWhp fl.N) u.val, v.val)
    | none =>
      res.tierHit = 0 ∧ res.hitLoc = 0 ∧ res.hitVal = 0 ∧ res.rKeyColl ≤ 1 ∧
      (res.rKeyColl = 0 → mapCur rk = none ∧ mapOld rk = none) ∧
      (res.rKeyColl = 1 → RKeyColl fl θ_fp s_abs u) := by
  dsimp only
  rcases hout with ⟨l, hl, hsub, hm, hk, rfl⟩ | ⟨l, hl, c, hm, hk, rfl⟩ |
      ⟨c, hle, rfl, hno_o, hno_b, h0, h1⟩
  · obtain ⟨v, hs, hp⟩ := probe_slot_pair hinv u hl hk
    rw [hs]
    exact ⟨rfl, Or.inr (Or.inl rfl), (fun h => nomatch h), fun _ => ⟨hsub, hm⟩,
      (fun h => nomatch h), hl, congrArg Prod.snd hp, hk, hp⟩
  · obtain ⟨v, hs, hp⟩ := probe_slot_pair hinv u hl hk
    rw [hs]
    exact ⟨rfl, Or.inr (Or.inr rfl), (fun h => nomatch h), (fun h => nomatch h),
      fun _ => hm, hl, congrArg Prod.snd hp, hk, hp⟩
  · cases hs : s_abs u with
    | some v =>
      obtain ⟨lu, hlu, hku, -⟩ := hinv.bktSlot_of_some u hs
      obtain ⟨uw, hkw, htw⟩ :=
        htiers.complete _ (feistelBucket_lt (bWhp fl.N) _ u.val) lu hlu
      rw [Fin.ext (hkw.symm.trans hku)] at htw
      exact (htw.elim (fun h => hno_c lu h hku)
        (fun h => h.elim (fun h => hno_o lu h hku) (fun h => hno_b lu h hku))).elim
    | none =>
      exact ⟨rfl, rfl, rfl, rfl, hle, fun h => ⟨hc0 (h0 h).1, (h0 h).2⟩,
        fun h => (h1 h).elim hc1 id⟩

end ProbeCtx

/-! ## Section 2: Full 3-Tier `fastProbeProg` and `fastQueryProg` -/

/-- Full read-only 3-tier probe `fastProbeProg args` (`S = ∅`, `¬ReadsWidth`). -/
def fastProbeProg : FastEpochKeyArgs → Memory.Prog FastProbeResult
  | args => do
    let uMax ← Memory.read (args.pBase + 46)
    if args.key ≤ uMax then do
      let bq ← fastFeistelSplitProg (args.pBase, args.key)
      let rk ← fastRKeyProg (args.pBase, args.key)
      let curRole ← fastReadMetaProg (args.pBase, 3)
      if curRole < 2 then do
        let c1 ← fastCheckTrieRoleProg ⟨args.pBase, curRole, rk, bq.1, bq.2⟩
        if c1.found = 1 then
          pure ⟨1, 0, bq.1, c1.loc, c1.val⟩
        else
          fastProbeMissCurProg ⟨args.pBase, args.key, curRole, c1.coll, bq.1, bq.2, rk⟩
      else
        pure ⟨0, 0, bq.1, 0, 0⟩
    else
      pure ⟨0, 0, 0, 0, 0⟩

/-- Parameter-free `RealizesBounded .exact` certificate for `fastProbeProg`. -/
theorem realizesBounded_fastProbe :
    RealizesBounded .exact fastProbeProg
      (WordEncoding.encode (α := FastEpochKeyArgs))
      (WordEncoding.encode (α := FastProbeResult))
      (fun w args s => FastEpochQueryPre w args.pBase s) (fun _ _ => 0) := by
  realize [realizesBounded_fastFeistelSplit, realizesBounded_fastRKey,
    realizesBounded_fastReadMeta, realizesBounded_fastCheckTrieRole,
    realizesBounded_fastProbeMissCur] cases ⟨pBase, u_val⟩
  all_goals
    obtain ⟨fl, bp, slack, θ_bkt, θ_fp, s_abs, rfl, hv, hinv⟩ := h
    have hr := hinv.ready hv rfl
    have hU_pos : 0 < fl.U := (whpThreshold_pos fl.c).trans_le (hv.thresh_le.trans hv.N_le_U)
    try simp only [hinv.param_table 46 (by decide), FastEpochLayout.paramWord] at *
    first
    | exact ⟨fl, rfl, hr⟩
    | exact hmem.fits_of_lt_frontier
        (lt_of_lt_of_le (by omega) (FastProgPre.pBase_bound ⟨fl, rfl, hr⟩).2)
    | (have hu : u_val < fl.U := by omega
       obtain ⟨hfs_res, hfs_st⟩ := client_of_load_framedTriple
         (fastFeistelSplitProg_framedTriple hr hinv.seed_bkt ⟨u_val, hu⟩)
       obtain ⟨hrk_res, hrk_st⟩ := client_of_load_framedTriple
         (fastRKeyProg_framedTriple hr hinv.seed_fp ⟨u_val, hu⟩)
       obtain ⟨hrm_res, hrm_st⟩ := client_of_load_framedTriple
         (fastReadMetaProg_framedTriple hr (by decide : 3 < 18))
       obtain ⟨curTr, _, mapCur, _, _, htiers⟩ := hinv.tiers
       have hct_st := (framedTriple_iff_realization.mp
         (fastCheckTrieRoleProg_framedTriple (role := (extractFastMeta fl s.mem).curBufRole)
           hv hinv htiers.cur_tier.mem_rep htiers.cur_tier.valid htiers.cur_tier.sound
           ⟨u_val, hu⟩)).2.2.2.1
       have hrole : s.mem (fl.metaBase + 3) = (extractFastMeta fl s.mem).curBufRole := rfl
       simp only [hfs_st, hrk_st, hrm_st, hct_st, hfs_res, hrk_res, hrm_res, hrole] at *
       first
       | exact ⟨fl, rfl, hr⟩
       | exact fastCheckTriePre_of_tier hv hinv ⟨u_val, hu⟩ htiers.cur_tier.mem_rep
           htiers.cur_tier.valid htiers.cur_tier.sound
       | exact ⟨fl, bp, slack, θ_bkt, θ_fp, s_abs, hu, rfl, hv, hinv, rfl, rfl, rfl, rfl⟩)

/-- Exact `Memory.FramedTriple` specification of `fastProbeProg` (`S = ∅`). -/
theorem fastProbeProg_framedTriple {slackCur : ℕ} {fl : FastEpochLayout}
    {bp : BlockPoolState} {w slack : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N}
    {θ_fp : FpSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {s : Memory.State} {curTr oldTr : BufTrie} {mapCur mapOld : ℕ → Option (ℕ × ℕ)}
    {mapBTree : ℕ → ℕ → Option ℕ}
    (hv : fl.Valid w s.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs)
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp s.mem
      (fun b hb => (hinv.bkt_meta_bounds b hb).bktSalt_lt) curTr oldTr mapCur mapOld mapBTree)
    (u : Fin fl.U) :
    let fm := extractFastMeta fl s.mem
    let b := feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val
    let rk := fpReducedKey fl.c fl.U fl.N θ_fp u
    let salt_fin : Fin (sMaxWhp fl.c fl.N) :=
      ⟨fm.bktSalt b, (hinv.bkt_meta_bounds b (feistelBucket_lt (bWhp fl.N) _ u.val)).bktSalt_lt⟩
    let fp_u := fpHash fl.c fl.U fl.N θ_fp salt_fin u
    Memory.FramedTriple w s (fastProbeProg ⟨fl.pBase, u.val⟩)
      (539 + 4 * dTabWhp fl.c * (cTabWhp fl.c + 2) + 4 * cTabWhp fl.c) ∅ fun res t =>
        t = s ∧ res.bkt = b ∧
        match s_abs u with
        | some v =>
          (res.tierHit = 1 ∨ res.tierHit = 2 ∨ res.tierHit = 3) ∧
          (res.tierHit = 1 → mapCur rk = some (b, res.hitLoc)) ∧
          (res.tierHit = 2 → fm.subStep < qEpochWhp fl.N / 2 ∧ mapOld rk = some (b, res.hitLoc)) ∧
          (res.tierHit = 3 → mapBTree b fp_u = some res.hitLoc) ∧
          res.hitLoc < bp.bktCount b ∧
          res.hitVal = v.val ∧
          fastKeyAt fl bp θ_bkt s.mem b res.hitLoc = u.val ∧
          fl.sysL.bpPairAt bp s.mem b res.hitLoc = (keyQuotient (bWhp fl.N) u.val, v.val)
        | none =>
          res.tierHit = 0 ∧ res.hitLoc = 0 ∧ res.hitVal = 0 ∧ res.rKeyColl ≤ 1 ∧
          (res.rKeyColl = 0 → mapCur rk = none ∧ mapOld rk = none) ∧
          (res.rKeyColl = 1 →
            ∃ u' : Fin fl.U, u' ≠ u ∧ s_abs u' ≠ none ∧
              fpReducedKey fl.c fl.U fl.N θ_fp u' = rk) := by
  dsimp only
  have hr := hinv.ready hv rfl
  have hp_fr := (FastProgPre.pBase_bound ⟨fl, rfl, hr⟩).2
  have h46 : u.val ≤ s.mem (fl.pBase + 46) :=
    (hinv.param_table 46 (by decide)).symm ▸ Nat.le_sub_one_of_lt u.isLt
  have hfs := fastFeistelSplitProg_framedTriple hr hinv.seed_bkt u
  have hrk := fastRKeyProg_framedTriple hr hinv.seed_fp u
  have hm3 := fastReadMetaProg_framedTriple hr (by decide : 3 < 18)
  unfold fastProbeProg
  dsimp only
  eapply Memory.FramedTriple.mono (hQ := fun _ _ => id)
  · framed_triple_step
    rw [ite_eq_left h46]
    iterate 3 framed_triple_step
    rw [ite_eq_left (c := s.mem (fl.metaBase + 3) < 2) hinv.role_lt]
    refine (fastCheckTrieRoleProg_framedTriple (role := (extractFastMeta fl s.mem).curBufRole)
        hv hinv htiers.cur_tier.mem_rep htiers.cur_tier.valid htiers.cur_tier.sound u).call
        (c₂ := 444 + 2 * cTabWhp fl.c + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2)) Set.Subset.rfl
        fun c1 t ⟨ht, hres⟩ _ => ?_
    subst t
    rcases (⟨_, rfl⟩ : ∃ mc, mapCur (fpReducedKey fl.c fl.U fl.N θ_fp u) = mc) with
      ⟨_ | ⟨b', loc'⟩, hm_c⟩
    · simp only [hm_c] at hres
      rw [hres, ite_eq_right Nat.zero_ne_one]
      exact (fastProbeMissCur_ft hv hinv htiers u (Nat.zero_le 1)).mono le_rfl
        fun _ _ ⟨ht', hout⟩ => ⟨ht', probe_miss_to_post (c1Coll := 0) hinv htiers u
          (fun _ h => nomatch hm_c.symm.trans h) (fun _ => hm_c) (fun h => nomatch h) hout⟩
    · simp only [hm_c] at hres
      split_ifs at hres with hk'
      · obtain ⟨rfl, hloc', rfl⟩ := hres
        obtain ⟨v, hs, hp⟩ := probe_slot_pair hinv u hloc' hk'
        rw [ite_eq_left rfl]
        refine Memory.FramedTriple.pure ⟨rfl, rfl, ?_⟩
        rw [hs]
        exact ⟨Or.inl rfl, fun _ => hm_c, (fun h => nomatch h), (fun h => nomatch h),
          hloc', congrArg Prod.snd hp, hk', hp⟩
      · obtain ⟨rfl, hw1⟩ := hres
        rw [ite_eq_right Nat.zero_ne_one]
        exact (fastProbeMissCur_ft hv hinv htiers u le_rfl).mono le_rfl
          fun _ _ ⟨ht', hout⟩ => ⟨ht', probe_miss_to_post (c1Coll := 1) hinv htiers u
            (fun _ h => by
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hm_c.symm.trans h))
              exact hk')
            (fun h => nomatch h) (fun _ => hw1) hout⟩
  · simp only [Nat.mul_assoc]
    omega

/-- `fastProbeProg` preserves the memory state unchanged whenever `FastEpochQueryPre` holds. -/
theorem clientState_fastProbeProg {w : ℕ} (args : FastEpochKeyArgs) {s : Memory.State}
    (h : FastEpochQueryPre w args.pBase s) :
    (Memory.spec 0).clientState s (fastProbeProg args) = s := by
  rcases args with ⟨pBase, key⟩
  obtain ⟨fl, bp, slack, θ_bkt, θ_fp, s_abs, rfl, hv, hinv⟩ := h
  have hU_pos : 0 < fl.U := (whpThreshold_pos fl.c).trans_le (hv.thresh_le.trans hv.N_le_U)
  by_cases hle : key ≤ fl.U - 1
  · obtain ⟨_, _, _, _, _, htiers⟩ := hinv.tiers
    exact (framedTriple_iff_realization.mp
      (fastProbeProg_framedTriple hv hinv htiers ⟨key, by omega⟩)).2.2.2.1
  · rw [fastProbeProg, (Memory.spec 0).clientState_bind, clientState_read,
      clientResult_read, hinv.param_table 46 (by decide), FastEpochLayout.paramWord,
      ite_eq_right hle]
    rfl

/-- Read-only `FastEpoch` query `fastQueryProg args`, returning `⟨0, 0⟩` on `none` and
`⟨1, v.val⟩` on `some v` (`S = ∅`, `¬ReadsWidth`). -/
def fastQueryProg : FastEpochKeyArgs → Memory.Prog EpochQueryResult
  | args => do
    let pr ← fastProbeProg args
    if pr.tierHit = 0 then
      pure ⟨0, 0⟩
    else
      pure ⟨1, pr.hitVal⟩

/-- Parameter-free `RealizesBounded .exact` certificate for `fastQueryProg`. -/
theorem realizesBounded_fastQuery :
    RealizesBounded .exact fastQueryProg
      (WordEncoding.encode (α := FastEpochKeyArgs))
      (WordEncoding.encode (α := EpochQueryResult))
      (fun w args s => FastEpochQueryPre w args.pBase s) (fun _ _ => 0) := by
  realize [realizesBounded_fastProbe] cases ⟨pBase, u_val⟩
  obtain ⟨_, _, _, _, _, _, _, hv, _⟩ := h
  exact hv.fits_of_lt_2048 (by decide)

/-- Exact `Memory.FramedTriple` specification of `fastQueryProg` (`S = ∅`). -/
theorem fastQueryProg_framedTriple {slackCur : ℕ} {fl : FastEpochLayout}
    {bp : BlockPoolState} {w slack : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N}
    {θ_fp : FpSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {s : Memory.State} (hv : fl.Valid w s.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs) (u : Fin fl.U) :
    Memory.FramedTriple w s (fastQueryProg ⟨fl.pBase, u.val⟩)
      (539 + 4 * dTabWhp fl.c * (cTabWhp fl.c + 2) + 4 * cTabWhp fl.c) ∅ fun res t =>
        t = s ∧ res = match s_abs u with | none => ⟨0, 0⟩ | some v => ⟨1, v.val⟩ := by
  obtain ⟨_, _, _, _, _, htiers⟩ := hinv.tiers
  unfold fastQueryProg
  refine Memory.FramedTriple.call (c₂ := 0) (fastProbeProg_framedTriple hv hinv htiers u)
    Set.Subset.rfl fun pr t ⟨ht, _, hpr⟩ _ => ?_
  rw [ht]
  cases hs_u : s_abs u <;> simp only [hs_u] at hpr
  · exact (ite_eq_left hpr.1).symm ▸ Memory.FramedTriple.pure ⟨rfl, rfl⟩
  · exact (ite_eq_right (by omega : pr.tierHit ≠ 0)).symm ▸
      hpr.2.2.2.2.2.1 ▸ Memory.FramedTriple.pure ⟨rfl, rfl⟩

/-- `fastQueryProg` preserves the memory state unchanged whenever `FastEpochQueryPre` holds. -/
theorem clientState_fastQueryProg {w : ℕ} (args : FastEpochKeyArgs) {s : Memory.State}
    (h : FastEpochQueryPre w args.pBase s) :
    (Memory.spec 0).clientState s (fastQueryProg args) = s := by
  rw [fastQueryProg, (Memory.spec 0).clientState_bind, clientState_fastProbeProg args h]
  split_ifs <;> rfl

/-! ## Section 3: Unconditional Non-Vacuity & `fastQueryProg` Witness -/

private example :
    ∃ (w : ℕ) (fl : FastEpochLayout) (bp : BlockPoolState)
      (θ_bkt : BktSeed fl.c fl.U fl.N) (θ_fp : FpSeed fl.c fl.U fl.N) (s : Memory.State),
      fl.Valid w s.frontier ∧ FastEpochInv fl bp 0 θ_bkt θ_fp s.mem (fun _ => none) ∧
      Memory.FramedTriple w s (fastQueryProg ⟨fl.pBase, 0⟩)
        (539 + 4 * dTabWhp fl.c * (cTabWhp fl.c + 2) + 4 * cTabWhp fl.c) ∅ fun res t =>
          t = s ∧ res = ⟨0, 0⟩ := by
  obtain ⟨w, fl, θ_bkt, θ_fp, s₀, -, hv, -, -, hinv, -, -, -⟩ := FastEpochInv.exists_zero_witness
  let u₀ : Fin fl.U := ⟨0, (whpThreshold_pos fl.c).trans_le (hv.thresh_le.trans hv.N_le_U)⟩
  exact ⟨w, fl, _, θ_bkt, θ_fp, s₀, hv, hinv,
    by simpa only [u₀] using fastQueryProg_framedTriple (s := s₀) hv hinv u₀⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
