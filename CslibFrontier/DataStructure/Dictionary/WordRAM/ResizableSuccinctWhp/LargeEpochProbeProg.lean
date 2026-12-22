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

private theorem with_post {w : ℕ} {s : Memory.State} {α : Type} {p : Memory.Prog α}
    {c : ℕ} {S : Set ℕ} {Q : α → Memory.State → Prop}
    (h : ∀ P : α → Memory.State → Prop, P = Q → Memory.FramedTriple w s p c S P) :
    Memory.FramedTriple w s p c S Q := h Q rfl

private theorem fastProbeBTreeTail_ft {slackCur : ℕ} {fl : FastEpochLayout}
    {bp : BlockPoolState} {w slack : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N}
    {θ_fp : FpSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {s : Memory.State} {mapCur mapOld : ℕ → Option (ℕ × ℕ)} {mapBTree : ℕ → ℕ → Option ℕ}
    (hv : fl.Valid w s.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs)
    (u : Fin fl.U)
    (hbt_tier : FastBTreeSliceInv fl bp θ_bkt θ_fp s.mem mapCur mapOld
      (feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val)
      (hinv.bkt_meta_bounds _ (feistelBucket_lt (bWhp fl.N) _ u.val)).bktSalt_lt
      (mapBTree (feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val)))
    (coll : ℕ) :
    let b := feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val
    let q_u := keyQuotient (bWhp fl.N) u.val
    let salt_fin : Fin (sMaxWhp fl.c fl.N) :=
      ⟨(extractFastMeta fl s.mem).bktSalt b,
        (hinv.bkt_meta_bounds b (feistelBucket_lt (bWhp fl.N) _ u.val)).bktSalt_lt⟩
    let fp_u := fpHash fl.c fl.U fl.N θ_fp salt_fin u
    Memory.FramedTriple w s
      (fastProbeBTreeTailProg ⟨fl.pBase, u.val, b, q_u, coll⟩)
      (365 + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2)) ∅ fun res t =>
        t = s ∧
        match mapBTree b fp_u with
        | some loc' =>
          if fastKeyAt fl bp θ_bkt s.mem b loc' = u.val then
            loc' < bp.bktCount b ∧
            res = ⟨3, coll, b, loc', (fl.sysL.bpPairAt bp s.mem b loc').2⟩
          else
            res = ⟨0, coll, b, 0, 0⟩
        | none => res = ⟨0, coll, b, 0, 0⟩ := by
  dsimp only
  unfold fastProbeBTreeTailProg
  refine Memory.FramedTriple.call (c₂ := 0) (fastCheckBTreeProg_framedTriple hv hinv u hbt_tier)
    Set.Subset.rfl fun c3 t ⟨ht, hc3⟩ _ => ?_
  rw [ht]
  cases hm : mapBTree _ _ with
  | none =>
    simp only [hm] at hc3
    rw [hc3, ite_eq_right Nat.zero_ne_one]
    exact Memory.FramedTriple.pure ⟨rfl, rfl⟩
  | some loc' =>
    simp only [hm] at hc3 ⊢
    split_ifs at hc3 with hkeq
    · rw [hc3.2, ite_eq_left rfl]
      refine Memory.FramedTriple.pure ?_
      simp only [hkeq, ↓reduceIte]
      exact ⟨trivial, hc3.1, trivial⟩
    · rw [hc3, ite_eq_right Nat.zero_ne_one]
      refine Memory.FramedTriple.pure ?_
      simp only [hkeq, ↓reduceIte]
      exact ⟨trivial, trivial⟩

private theorem fastProbeMissCur_prefix_ft {fl : FastEpochLayout}
    {w u_val curRole c1Coll b q_u rk : ℕ} {s : Memory.State} {c : ℕ}
    {Q : FastProbeResult → Memory.State → Prop}
    (hr : FastLayoutReady w fl s)
    (hthen : (extractFastMeta fl s.mem).subStep < qEpochWhp fl.N / 2 →
      Memory.FramedTriple w s
        (do let c2 ← fastCheckTrieRoleProg ⟨fl.pBase, 1 - curRole, rk, b, q_u⟩
            if c2.found = 1 then pure ⟨2, 0, b, c2.loc, c2.val⟩
            else if c1Coll = 1 then fastProbeBTreeTailProg ⟨fl.pBase, u_val, b, q_u, 1⟩
            else if c2.coll = 1 then fastProbeBTreeTailProg ⟨fl.pBase, u_val, b, q_u, 1⟩
            else fastProbeBTreeTailProg ⟨fl.pBase, u_val, b, q_u, 0⟩) c ∅ Q)
    (helse : ¬ (extractFastMeta fl s.mem).subStep < qEpochWhp fl.N / 2 →
      Memory.FramedTriple w s (fastProbeBTreeTailProg ⟨fl.pBase, u_val, b, q_u, c1Coll⟩) c ∅ Q) :
    Memory.FramedTriple w s
      (fastProbeMissCurProg ⟨fl.pBase, u_val, curRole, c1Coll, b, q_u, rk⟩)
      (3 + c) ∅ Q := by
  have hp_fr := hr.1.pBase_lt_meta.trans (le_trans (Nat.le_add_right _ _) hr.1.meta_frontier)
  unfold fastProbeMissCurProg
  dsimp only
  refine Memory.FramedTriple.mono (c := 2 + (c + 1)) ?_ (by omega) fun _ _ => id
  refine (fastReadMetaProg_framedTriple hr (by decide : 4 < 18)).call_eq Set.Subset.rfl ?_
  refine Memory.FramedTriple.read_bind (by omega) ?_
  rw [hr.2.1 23 (by decide), FastEpochLayout.paramWord, Nat.shiftRight_one]
  exact Memory.FramedTriple.ite hthen helse

private theorem fastProbeMissCur_hit_ft {slackCur : ℕ} {fl : FastEpochLayout}
    {bp : BlockPoolState} {w slack : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N}
    {θ_fp : FpSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {s : Memory.State} {curTr oldTr : BufTrie} {mapCur mapOld : ℕ → Option (ℕ × ℕ)}
    {mapBTree : ℕ → ℕ → Option ℕ}
    (hv : fl.Valid w s.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs)
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp s.mem
      (fun b hb => (hinv.bkt_meta_bounds b hb).bktSalt_lt) curTr oldTr mapCur mapOld mapBTree)
    (u : Fin fl.U) {v : Fin fl.V} {loc_u : ℕ}
    (hloc_u : loc_u < bp.bktCount (feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val))
    (hkey_u : fastKeyAt fl bp θ_bkt s.mem
      (feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val) loc_u = u.val)
    (hpair_u : fl.sysL.bpPairAt bp s.mem
      (feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val) loc_u =
      (keyQuotient (bWhp fl.N) u.val, v.val))
    (hnot_cur : mapCur (fpReducedKey fl.c fl.U fl.N θ_fp u) ≠ some
      (feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val, loc_u))
    (c1Coll : ℕ) :
    let fm := extractFastMeta fl s.mem
    let b := feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val
    let q_u := keyQuotient (bWhp fl.N) u.val
    let rk := fpReducedKey fl.c fl.U fl.N θ_fp u
    let salt_fin : Fin (sMaxWhp fl.c fl.N) :=
      ⟨fm.bktSalt b, (hinv.bkt_meta_bounds b (feistelBucket_lt (bWhp fl.N) _ u.val)).bktSalt_lt⟩
    let fp_u := fpHash fl.c fl.U fl.N θ_fp salt_fin u
    Memory.FramedTriple w s
      (fastProbeMissCurProg ⟨fl.pBase, u.val, fm.curBufRole, c1Coll, b, q_u, rk⟩)
      (444 + 2 * cTabWhp fl.c + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2)) ∅ fun res t =>
        t = s ∧ res.bkt = b ∧
        (res.tierHit = 2 ∨ res.tierHit = 3) ∧
        (res.tierHit = 2 → fm.subStep < qEpochWhp fl.N / 2 ∧ mapOld rk = some (b, res.hitLoc)) ∧
        (res.tierHit = 3 → mapBTree b fp_u = some res.hitLoc) ∧
        res.hitLoc < bp.bktCount b ∧ res.hitVal = v.val ∧
        fastKeyAt fl bp θ_bkt s.mem b res.hitLoc = u.val ∧
        fl.sysL.bpPairAt bp s.mem b res.hitLoc = (q_u, v.val) := by
  dsimp only
  set fm := extractFastMeta fl s.mem
  set b := feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val
  set q_u := keyQuotient (bWhp fl.N) u.val
  set rk := fpReducedKey fl.c fl.U fl.N θ_fp u
  have hb_lt := feistelBucket_lt (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val
  set fp_u := fpHash fl.c fl.U fl.N θ_fp
    ⟨fm.bktSalt b, (hinv.bkt_meta_bounds b hb_lt).bktSalt_lt⟩ u
  obtain ⟨u_w, hkey_w, htier_w⟩ := htiers.complete _ hb_lt loc_u hloc_u
  rw [Fin.ext (hkey_w.symm.trans hkey_u)] at htier_w
  refine with_post fun Q hQ => ?_
  have htail_bt (hm_b : mapBTree b fp_u = some loc_u) (c : ℕ) :=
    (fastProbeBTreeTail_ft hv hinv u (htiers.bt_tier _ hb_lt) c).mono le_rfl (Q' := Q)
      fun _ _ ⟨ht', h⟩ => by
        rw [hQ]
        rw [hm_b] at h
        dsimp only at h
        rw [ite_eq_left hkey_u] at h
        rw [h.2]
        exact ⟨ht', rfl, Or.inr rfl, (fun h2 => by cases h2), fun _ => hm_b, h.1,
          congrArg Prod.snd hpair_u, hkey_u, hpair_u⟩
  refine (fastProbeMissCur_prefix_ft (hinv.ready hv rfl)
    (c := 441 + 2 * cTabWhp fl.c + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2))
    (fun hsub_lt => by
      obtain ⟨hv_old, _, _, _, _, hold_snd⟩ := ite_eq_left hsub_lt ▸ htiers.old_half
      rcases htier_w with hm_c | hm_o | hm_b
      · exact absurd hm_c hnot_cur
      · have hchk := fastCheckTrieRoleProg_framedTriple (role := 1 - fm.curBufRole) hv hinv
          htiers.old_mem_rep hv_old (fun rk' b' loc' hm' => (hold_snd rk' b' loc' hm').2) u
        exact (Memory.FramedTriple.call (c₂ := 0) hchk Set.Subset.rfl fun c2 t ⟨ht, hres⟩ _ => by
          rw [hm_o] at hres
          dsimp only at hres
          rw [ite_eq_left hkey_u] at hres
          rw [ht, hres.2.2, ite_eq_left rfl]
          exact Memory.FramedTriple.pure (hQ ▸ ⟨rfl, rfl, Or.inl rfl, fun _ => ⟨hsub_lt, hm_o⟩,
            (fun h => by cases h), hloc_u, congrArg Prod.snd hpair_u, hkey_u, hpair_u⟩)).mono
          (by omega) fun _ _ => id
      · obtain ⟨_, u_bt, _, hkey_bt, _, hm_o_disj⟩ := (htiers.bt_tier _ hb_lt).sound _ loc_u hm_b
        have hchk := fastCheckTrieRoleProg_miss_or_coll (role := 1 - fm.curBufRole) hv hinv
          htiers.old_mem_rep hv_old (fun rk' b' loc' hm' => (hold_snd rk' b' loc' hm').2) u
          (Fin.ext (hkey_bt.symm.trans hkey_u) ▸ hm_o_disj)
        exact (Memory.FramedTriple.call (c₂ := 365 + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2))
            hchk Set.Subset.rfl fun c2 t ⟨ht, hdisj⟩ _ => by
          rw [ht, ite_eq_right (hdisj.elim (fun h => h.1 ▸ Nat.zero_ne_one)
            (fun h => h.1 ▸ Nat.zero_ne_one))]
          exact Memory.FramedTriple.ite (fun _ => htail_bt hm_b 1) fun _ =>
            Memory.FramedTriple.ite (fun _ => htail_bt hm_b 1) fun _ => htail_bt hm_b 0).mono
          (by omega) fun _ _ => id)
    (fun hge => by
      rcases htier_w with hm_c | hm_o | hm_b
      · exact absurd hm_c hnot_cur
      · exact absurd (hm_o.symm.trans (congrFun (ite_eq_right hge ▸ htiers.old_half).1 _))
          (Option.some_ne_none _)
      · exact (htail_bt hm_b c1Coll).mono (by omega) fun _ _ => id)).mono (by omega) fun _ _ => id

private theorem fastProbeMissCur_none_ft {slackCur : ℕ} {fl : FastEpochLayout}
    {bp : BlockPoolState} {w slack : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N}
    {θ_fp : FpSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {s : Memory.State} {curTr oldTr : BufTrie} {mapCur mapOld : ℕ → Option (ℕ × ℕ)}
    {mapBTree : ℕ → ℕ → Option ℕ}
    (hv : fl.Valid w s.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs)
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp s.mem
      (fun b hb => (hinv.bkt_meta_bounds b hb).bktSalt_lt) curTr oldTr mapCur mapOld mapBTree)
    (u : Fin fl.U) (hs_u : s_abs u = none) (c1Coll : ℕ)
    (hc1 : c1Coll = 0 ∨
      (c1Coll = 1 ∧ ∃ u' : Fin fl.U, u' ≠ u ∧ s_abs u' ≠ none ∧
        fpReducedKey fl.c fl.U fl.N θ_fp u' = fpReducedKey fl.c fl.U fl.N θ_fp u)) :
    let fm := extractFastMeta fl s.mem
    let b := feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val
    let q_u := keyQuotient (bWhp fl.N) u.val
    let rk := fpReducedKey fl.c fl.U fl.N θ_fp u
    Memory.FramedTriple w s
      (fastProbeMissCurProg ⟨fl.pBase, u.val, fm.curBufRole, c1Coll, b, q_u, rk⟩)
      (444 + 2 * cTabWhp fl.c + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2)) ∅ fun res t =>
        t = s ∧ res.bkt = b ∧ res.tierHit = 0 ∧ res.hitLoc = 0 ∧ res.hitVal = 0 ∧
        res.rKeyColl ≤ 1 ∧
        (res.rKeyColl = 0 → c1Coll = 0 ∧ mapOld rk = none) ∧
        (res.rKeyColl = 1 →
          ∃ u' : Fin fl.U, u' ≠ u ∧ s_abs u' ≠ none ∧
            fpReducedKey fl.c fl.U fl.N θ_fp u' = rk) := by
  dsimp only
  set b := feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val
  set q_u := keyQuotient (bWhp fl.N) u.val
  set rk := fpReducedKey fl.c fl.U fl.N θ_fp u
  have hb_lt := feistelBucket_lt (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val
  have hno := hinv.no_bktSlot_of_none hs_u
  have hbt_i := htiers.bt_tier _ hb_lt
  refine with_post fun Q hQ => ?_
  have htail' (c : ℕ) (hle : c ≤ 1) (h0 : c = 0 → c1Coll = 0 ∧ mapOld rk = none)
      (h1 : c = 1 → ∃ u' : Fin fl.U, u' ≠ u ∧ s_abs u' ≠ none ∧
        fpReducedKey fl.c fl.U fl.N θ_fp u' = rk) :=
    (fastProbeBTreeTail_ft hv hinv u hbt_i c).mono le_rfl (Q' := Q) fun _ _ ⟨ht, h⟩ => by
      rw [hQ]
      cases hm : mapBTree _ _ with
      | none => exact (hm ▸ h) ▸ ⟨ht, rfl, rfl, rfl, rfl, hle, h0, h1⟩
      | some loc' =>
        simp only [hm, ite_eq_right (hno _ hb_lt loc' (hbt_i.sound _ loc' hm).1)] at h
        exact h ▸ ⟨ht, rfl, rfl, rfl, rfl, hle, h0, h1⟩
  have htail0 (hc1_0 : c1Coll = 0) (hm_o : mapOld rk = none) :=
    htail' 0 (by decide) (fun _ => ⟨hc1_0, hm_o⟩) fun h => absurd h (by decide)
  have htail1 (hw : _) := htail' 1 le_rfl (fun h => absurd h (by decide)) fun _ => hw
  refine (fastProbeMissCur_prefix_ft (hinv.ready hv rfl)
    (c := 441 + 2 * cTabWhp fl.c + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2))
    (fun hsub_lt => by
      obtain ⟨hv_old, _, _, _, _, hold_snd⟩ := ite_eq_left hsub_lt ▸ htiers.old_half
      have hchk := fastCheckTrieRoleProg_miss_or_coll
        (role := 1 - (extractFastMeta fl s.mem).curBufRole) hv hinv htiers.old_mem_rep hv_old
        (fun rk' b' loc' hm' => (hold_snd rk' b' loc' hm').2) u fun b' loc' hm =>
          let ⟨_, hb', hloc', _⟩ := hold_snd _ b' loc' hm
          hno b' hb' loc' hloc'
      exact (Memory.FramedTriple.call (c₂ := 365 + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2))
          hchk Set.Subset.rfl fun c2 t ⟨ht, hdisj⟩ _ => by
        rw [ht]
        rcases hdisj with ⟨rfl, hm_o⟩ | ⟨rfl, hw2⟩
        · rw [ite_eq_right Nat.zero_ne_one]
          rcases hc1 with rfl | ⟨rfl, hw1⟩
          · simpa only [Nat.zero_ne_one, ↓reduceIte] using htail0 rfl hm_o
          · simpa only [↓reduceIte] using htail1 hw1
        · rw [ite_eq_right Nat.zero_ne_one]
          exact Memory.FramedTriple.ite (fun _ => htail1 hw2) fun _ => by
            simpa only [↓reduceIte] using htail1 hw2).mono (by omega) fun _ _ => id)
    (fun hge => by
      have hhalf := ite_eq_right hge ▸ htiers.old_half
      rcases hc1 with rfl | ⟨rfl, hw1⟩
      · exact (htail0 rfl (congrFun hhalf.1 _)).mono (by omega) fun _ _ => id
      · exact (htail1 hw1).mono (by omega) fun _ _ => id)).mono (by omega) fun _ _ => id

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

private theorem fastProbe_prefix_ft {slackCur : ℕ} {fl : FastEpochLayout}
    {bp : BlockPoolState} {w slack : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N}
    {θ_fp : FpSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {s : Memory.State} (hv : fl.Valid w s.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs) (u : Fin fl.U)
    {c : ℕ} {Q : FastProbeResult → Memory.State → Prop}
    (hcont :
      let b := feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val
      let q_u := keyQuotient (bWhp fl.N) u.val
      let rk := fpReducedKey fl.c fl.U fl.N θ_fp u
      let curRole := (extractFastMeta fl s.mem).curBufRole
      Memory.FramedTriple w s
        (do let c1 ← fastCheckTrieRoleProg ⟨fl.pBase, curRole, rk, b, q_u⟩
            if c1.found = 1 then pure ⟨1, 0, b, c1.loc, c1.val⟩
            else fastProbeMissCurProg ⟨fl.pBase, u.val, curRole, c1.coll, b, q_u, rk⟩)
        c ∅ Q) :
    Memory.FramedTriple w s (fastProbeProg ⟨fl.pBase, u.val⟩)
      (19 + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2) + c) ∅ Q := by
  have hr := hinv.ready hv rfl
  have hp_fr := hv.pBase_lt_meta.trans (le_trans (Nat.le_add_right _ _) hv.meta_frontier)
  have h46_le : u.val ≤ s.mem (fl.pBase + 46) :=
    (hinv.param_table 46 (by decide)).symm ▸ Nat.le_sub_one_of_lt u.isLt
  unfold fastProbeProg
  dsimp only
  refine Memory.FramedTriple.mono
    (c := ((11 + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2)) + (5 + (2 + c))) + 1) ?_ (by omega)
    fun _ _ => id
  refine Memory.FramedTriple.read_bind (by omega) ?_
  rw [ite_eq_left h46_le]
  refine (fastFeistelSplitProg_framedTriple hr hinv.seed_bkt u).call_eq Set.Subset.rfl ?_
  refine (fastRKeyProg_framedTriple hr hinv.seed_fp u).call_eq Set.Subset.rfl ?_
  refine (fastReadMetaProg_framedTriple hr (by decide : 3 < 18)).call_eq Set.Subset.rfl ?_
  rw [ite_eq_left (c := s.mem (fl.metaBase + 3) < 2) hinv.role_lt]
  exact hcont

private theorem probe_cost_le (c : ℕ) :
    19 + 2 * dTabWhp c * (cTabWhp c + 2) +
      (76 + 2 * cTabWhp c + (444 + 2 * cTabWhp c + 2 * dTabWhp c * (cTabWhp c + 2))) ≤
    539 + 4 * dTabWhp c * (cTabWhp c + 2) + 4 * cTabWhp c := by
  rw [show (4 : ℕ) * dTabWhp c = 2 * dTabWhp c + 2 * dTabWhp c from by omega, Nat.add_mul]
  omega

private theorem fastProbe_some_ft {slackCur : ℕ} {fl : FastEpochLayout}
    {bp : BlockPoolState} {w slack : ℕ} {θ_bkt : BktSeed fl.c fl.U fl.N}
    {θ_fp : FpSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {s : Memory.State} {curTr oldTr : BufTrie} {mapCur mapOld : ℕ → Option (ℕ × ℕ)}
    {mapBTree : ℕ → ℕ → Option ℕ}
    (hv : fl.Valid w s.frontier)
    (hinv : FastEpochInvGen slackCur fl bp slack θ_bkt θ_fp s.mem s_abs)
    (htiers : FastEpochTiers slackCur fl bp θ_bkt θ_fp s.mem
      (fun b hb => (hinv.bkt_meta_bounds b hb).bktSalt_lt) curTr oldTr mapCur mapOld mapBTree)
    (u : Fin fl.U) {v : Fin fl.V} (hs_u : s_abs u = some v) :
    let fm := extractFastMeta fl s.mem
    let b := feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val
    let rk := fpReducedKey fl.c fl.U fl.N θ_fp u
    let salt_fin : Fin (sMaxWhp fl.c fl.N) :=
      ⟨fm.bktSalt b, (hinv.bkt_meta_bounds b (feistelBucket_lt (bWhp fl.N) _ u.val)).bktSalt_lt⟩
    let fp_u := fpHash fl.c fl.U fl.N θ_fp salt_fin u
    Memory.FramedTriple w s (fastProbeProg ⟨fl.pBase, u.val⟩)
      (539 + 4 * dTabWhp fl.c * (cTabWhp fl.c + 2) + 4 * cTabWhp fl.c) ∅ fun res t =>
        t = s ∧ res.bkt = b ∧
        (res.tierHit = 1 ∨ res.tierHit = 2 ∨ res.tierHit = 3) ∧
        (res.tierHit = 1 → mapCur rk = some (b, res.hitLoc)) ∧
        (res.tierHit = 2 → fm.subStep < qEpochWhp fl.N / 2 ∧ mapOld rk = some (b, res.hitLoc)) ∧
        (res.tierHit = 3 → mapBTree b fp_u = some res.hitLoc) ∧
        res.hitLoc < bp.bktCount b ∧ res.hitVal = v.val ∧
        fastKeyAt fl bp θ_bkt s.mem b res.hitLoc = u.val ∧
        fl.sysL.bpPairAt bp s.mem b res.hitLoc =
          (keyQuotient (bWhp fl.N) u.val, v.val) := by
  dsimp only
  set fm := extractFastMeta fl s.mem
  set b := feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val
  set rk := fpReducedKey fl.c fl.U fl.N θ_fp u
  have hcur := htiers.cur_tier
  obtain ⟨loc_u, hloc_u, hkey_u, hpair_u⟩ := hinv.bktSlot_of_some u hs_u
  refine with_post fun Q hQ => ?_
  have hmiss (hnc : mapCur rk ≠ some (b, loc_u)) (c : ℕ) :=
    (fastProbeMissCur_hit_ft hv hinv htiers u hloc_u hkey_u hpair_u hnc c).mono le_rfl (Q' := Q)
      fun _ _ ⟨ht', hb, ht23, ht2, ht3, hloc, hv', hk, hp⟩ =>
        hQ ▸ ⟨ht', hb, Or.inr ht23, fun h => absurd h (by omega), ht2, ht3, hloc, hv', hk, hp⟩
  have hchk := fastCheckTrieRoleProg_framedTriple (role := fm.curBufRole) hv hinv
    hcur.mem_rep hcur.valid hcur.sound u
  refine (fastProbe_prefix_ft hv hinv u
    (Memory.FramedTriple.call (c₂ := 444 + 2 * cTabWhp fl.c + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2))
        hchk Set.Subset.rfl fun c1 t ⟨ht, hres⟩ _ => by
      rw [ht]
      cases hm_c : mapCur rk with
      | none =>
        rw [hm_c] at hres
        rw [hres, ite_eq_right Nat.zero_ne_one]
        exact hmiss (fun h => Option.some_ne_none _ (h.symm.trans hm_c)) 0
      | some p' =>
        rcases p' with ⟨b', loc'⟩
        by_cases hk' : fastKeyAt fl bp θ_bkt s.mem b' loc' = u.val
        · have hb_lt := feistelBucket_lt (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val
          obtain ⟨hb', hloc', _⟩ := hcur.sound rk b' loc' hm_c
          obtain ⟨hb_eq, _⟩ := (fastKeyAt_eq_iff (loc := loc') hb' u.val).mpr hk'
          subst hb_eq
          obtain ⟨u', v', hu', hv', _, hq', hs_u'⟩ := hinv.bktSlot_refines hb_lt hloc'
          obtain rfl : u' = u := Fin.ext (hu'.trans hk')
          obtain rfl : v' = v := Option.some.inj (hs_u'.symm.trans hs_u)
          rw [hm_c] at hres
          simp only [hk', ↓reduceIte] at hres
          rw [hres.2.2, ite_eq_left rfl]
          exact (Memory.FramedTriple.pure (hQ ▸ ⟨rfl, rfl, Or.inl rfl, fun _ => hm_c,
            (fun h => by cases h), (fun h => by cases h), hloc',
            hv'.symm, hk', Prod.ext hq'.symm hv'.symm⟩)).mono (Nat.zero_le _) fun _ _ => id
        · rw [hm_c] at hres
          simp only [hk', ↓reduceIte] at hres
          rw [hres.1, ite_eq_right Nat.zero_ne_one]
          exact hmiss (fun h => by
            rw [hm_c, Option.some.injEq, Prod.mk.injEq] at h
            exact hk' (h.1 ▸ h.2 ▸ hkey_u)) 1)).mono (probe_cost_le fl.c) fun _ _ => id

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
  cases hs_u : s_abs u with
  | some v => exact (fastProbe_some_ft hv hinv htiers u hs_u).mono le_rfl fun _ _ => id
  | none =>
    have hcur := htiers.cur_tier
    have hchk := fastCheckTrieRoleProg_miss_or_coll
      (role := (extractFastMeta fl s.mem).curBufRole) hv hinv hcur.mem_rep hcur.valid
      hcur.sound u fun b' loc' hm =>
        let ⟨hb', hloc', _⟩ := hcur.sound _ b' loc' hm
        hinv.no_bktSlot_of_none hs_u b' hb' loc' hloc'
    refine (fastProbe_prefix_ft hv hinv u
      (Memory.FramedTriple.call
          (c₂ := 444 + 2 * cTabWhp fl.c + 2 * dTabWhp fl.c * (cTabWhp fl.c + 2))
          hchk Set.Subset.rfl fun c1 t ⟨ht, hdisj⟩ _ => by
        subst ht
        rcases hdisj with ⟨rfl, hm_c⟩ | ⟨rfl, hw1⟩
        · rw [ite_eq_right Nat.zero_ne_one]
          exact (fastProbeMissCur_none_ft hv hinv htiers u hs_u 0 (Or.inl rfl)).mono le_rfl
            fun _ _ ⟨ht', hb, ht0, hl0, hv0, hc_le, hc0, hc1'⟩ =>
              ⟨ht', hb, ht0, hl0, hv0, hc_le, fun h0 => ⟨hm_c, (hc0 h0).2⟩, hc1'⟩
        · rw [ite_eq_right Nat.zero_ne_one]
          exact (fastProbeMissCur_none_ft hv hinv htiers u hs_u 1 (Or.inr ⟨rfl, hw1⟩)).mono le_rfl
            fun _ _ ⟨ht', hb, ht0, hl0, hv0, hc_le, hc0, hc1'⟩ =>
              ⟨ht', hb, ht0, hl0, hv0, hc_le, fun h0 => absurd (hc0 h0).1 (by decide), hc1'⟩)).mono
      (probe_cost_le fl.c) fun _ _ => id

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
