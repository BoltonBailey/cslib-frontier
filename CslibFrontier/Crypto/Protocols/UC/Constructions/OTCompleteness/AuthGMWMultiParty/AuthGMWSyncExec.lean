/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWExec

/-!
# Three-Party `(κ + 1)`-Round Cross-Functionality Sync Runners for `authGMWProtocol 3 cap`

Provides `SyncAllSubFrame` and full-`(κ + 1)`-round CPS runners (`runs_authGMWSyncCorruptAll`,
`runs_authGMWSyncHonestAll`) for verifying cross-functionality `fMultiHCom` / `fHComMul` slot
equality in three-party `UC.exec` executions.

## Main definitions

* `Cslib.Crypto.Protocols.UC.SyncAllSubFrame`: subroutine frame invariant for `(κ + 1)`-round sync
  executions.

## Main results

* `Cslib.Crypto.Protocols.UC.runs_authGMWSyncCorruptAll`: corrupt-sender `(κ + 1)`-round sync
  runner against an honest verifier.
* `Cslib.Crypto.Protocols.UC.runs_authGMWSyncHonestAll`: honest-sender `(κ + 1)`-round sync runner
  against an honest verifier.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability
open scoped ENNReal

/-! ### `(κ + 1)`-round cross-functionality sync runners -/

/-- Frame relation capturing the exact effect of one sync round `sk` on `sub`. -/
private structure SyncSubFrame {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (sk : AuthGMWSyncKey 3) (hne : sk.sender ≠ sk.verifier)
    (sub sub' : AuthGMWSubState 3 cap κ C) : Prop where
  /-- Well-formedness is preserved. -/
  wf : AuthGMWSubWF cap κ C sub'
  /-- Unrelated sessions are untouched. -/
  otherSub : ∀ j : Fin (pairCount 3 + 1), j ≠ 0 → j ≠ (findPair sk.sender sk.verifier hne).succ →
    sub' j = sub j
  /-- Other `fMultiHCom` sender banks are untouched. -/
  otherMHBank : ∀ i : Fin 3, i ≠ sk.sender → (sub' 0).bank i = (sub 0).bank i
  /-- `fMultiHCom` bits in `sk.sender`'s bank change only at `sk`'s mask slot. -/
  mhBitsOther : ∀ slot, slot ≠ mpGMWMultiSlot 3 κ sk.wire (.mask sk.verifier sk.kind sk.round) →
    ((sub' 0).bank sk.sender).bits slot = ((sub 0).bank sk.sender).bits slot
  /-- `fMultiHCom` delivered receipts are monotone. -/
  mhComDelMono : ∀ x, ((sub 0).bank sk.sender).comDelivered x = true →
    ((sub' 0).bank sk.sender).comDelivered x = true
  /-- `fMultiHCom` openings are preserved on all existing non-mask lists. -/
  mhOpenedPres : ∀ ids v,
    (∀ ch, ids ≠ mpGMWSyncCheckIds κ sk.wire sk.verifier sk.kind sk.round ch) →
    ((sub 0).bank sk.sender).opened ids = some v → ((sub' 0).bank sk.sender).opened ids = some v
  /-- `fMultiHCom` delivered openings are monotone. -/
  mhOpenDelMono : ∀ x, ((sub 0).bank sk.sender).openDelivered x = true →
    ((sub' 0).bank sk.sender).openDelivered x = true
  /-- Pairwise `andSlots` are untouched. -/
  pairAndEq : (sub' (findPair sk.sender sk.verifier hne).succ).hcomAnd.andSlots =
    (sub (findPair sk.sender sk.verifier hne).succ).hcomAnd.andSlots
  /-- Pairwise `mulSlots` are untouched. -/
  pairMulEq : (sub' (findPair sk.sender sk.verifier hne).succ).mulSlots =
    (sub (findPair sk.sender sk.verifier hne).succ).mulSlots
  /-- Other role's pairwise bank is untouched. -/
  otherPairBank : ∀ r : Fin 2, r ≠ pairRoleOf sk.sender sk.verifier →
    ((sub' (findPair sk.sender sk.verifier hne).succ).hcomAnd.hcom.bank r) =
      ((sub (findPair sk.sender sk.verifier hne).succ).hcomAnd.hcom.bank r)
  /-- Pairwise bits in `sk.sender`'s role change only at `sk`'s mask slot. -/
  pairBitsOther : ∀ slot, slot ≠ mpGMWPairSlot κ sk.wire (.mask sk.kind sk.round) →
    ((sub' (findPair sk.sender sk.verifier hne).succ).hcomAnd.hcom.bank
        (pairRoleOf sk.sender sk.verifier)).bits slot =
      ((sub (findPair sk.sender sk.verifier hne).succ).hcomAnd.hcom.bank
        (pairRoleOf sk.sender sk.verifier)).bits slot
  /-- Pairwise delivered receipts are monotone. -/
  pairComDelMono : ∀ x,
    ((sub (findPair sk.sender sk.verifier hne).succ).hcomAnd.hcom.bank
        (pairRoleOf sk.sender sk.verifier)).comDelivered x = true →
    ((sub' (findPair sk.sender sk.verifier hne).succ).hcomAnd.hcom.bank
        (pairRoleOf sk.sender sk.verifier)).comDelivered x = true
  /-- Pairwise openings are preserved on all existing non-mask lists. -/
  pairOpenedPres : ∀ ids v, (∀ ch, ids ≠ mpGMWPairCheckIds κ sk.wire sk.kind sk.round ch) →
    ((sub (findPair sk.sender sk.verifier hne).succ).hcomAnd.hcom.bank
        (pairRoleOf sk.sender sk.verifier)).opened ids = some v →
    ((sub' (findPair sk.sender sk.verifier hne).succ).hcomAnd.hcom.bank
        (pairRoleOf sk.sender sk.verifier)).opened ids = some v
  /-- Pairwise delivered openings are monotone. -/
  pairOpenDelMono : ∀ x,
    ((sub (findPair sk.sender sk.verifier hne).succ).hcomAnd.hcom.bank
        (pairRoleOf sk.sender sk.verifier)).openDelivered x = true →
    ((sub' (findPair sk.sender sk.verifier hne).succ).hcomAnd.hcom.bank
        (pairRoleOf sk.sender sk.verifier)).openDelivered x = true

private theorem hm_stepInput_queryCommit (hm : HComMulState) (vRole sRole : Fin 2) (id : ℕ)
    (h1 : 1 - vRole = sRole) (hlt : id < hm.cap)
    (hdel : (hm.hcomAnd.hcom.bank sRole).comDelivered id = true) :
    hm.stepInput vRole (.queryCommit id) = (some (.committed id), hm) := by
  have h1' : (hm.hcomAnd.hcom.bank (1 - vRole)).comDelivered id = true := h1 ▸ hdel
  simp [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput,
    HCom2State.stepInput, HComState.stepReceiver, hlt, h1', HComOutput.toAnd, HComAndOutput.toMul]

private theorem one_sub_pairRoleOf {i j : Fin 3} (hne : i ≠ j) :
    1 - pairRoleOf j i = pairRoleOf i j := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne | decide

private theorem syncKey_bounds {κ c : ℕ} {sk : AuthGMWSyncKey 3} (hv : sk.valid κ c = true) :
    sk.verifier ≠ sk.sender ∧ sk.wire < c ∧ sk.round < κ + 1 ∧ sk.kind.inBounds κ := by
  simp only [AuthGMWSyncKey.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
  refine ⟨hv.1.1.1, hv.1.1.2, hv.1.2, ?_⟩
  cases h : sk.kind with
  | share | locAnd | cross => trivial
  | sacMask r =>
    have h2 := hv.2
    rw [h] at h2
    simpa [AuthGMWSyncKind.inBoundsBool, AuthGMWSyncKind.inBounds] using h2

private theorem syncSubFrame_of_steps {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (sk : AuthGMWSyncKey 3) (hne : sk.sender ≠ sk.verifier) (maskBit ch bit : Bool)
    {sub : AuthGMWSubState 3 cap κ C} (hwf : AuthGMWSubWF cap κ C sub) :
    let e := findPair sk.sender sk.verifier hne
    let sRole := pairRoleOf sk.sender sk.verifier
    let mMask := mpGMWMultiSlot 3 κ sk.wire (.mask sk.verifier sk.kind sk.round)
    let mData := mpGMWMultiSlot 3 κ sk.wire (sk.kind.multiSlot sk.verifier)
    let pMask := mpGMWPairSlot κ sk.wire (.mask sk.kind sk.round)
    let pData := mpGMWPairSlot κ sk.wire sk.kind.pairSlot
    let mIds := mpGMWSyncCheckIds κ sk.wire sk.verifier sk.kind sk.round ch
    let pIds := mpGMWPairCheckIds κ sk.wire sk.kind sk.round ch
    let z := maskBit ^^ (ch && bit)
    let mhF : MultiHComState 3 := mhUpdBank (sub 0) sk.sender fun bk =>
      { bk with
        bits := Function.update bk.bits mMask (some maskBit)
        comDelivered := Function.update
          (Function.update bk.comDelivered (mData, sk.verifier) true) (mMask, sk.verifier) true
        opened := Function.update bk.opened mIds (some z)
        openDelivered := Function.update bk.openDelivered (mIds, sk.verifier) true }
    let hmF : HComMulState := hmUpdBank (sub e.succ) sRole fun bk =>
      { bk with
        bits := Function.update bk.bits pMask (some maskBit)
        comDelivered := Function.update
          (Function.update bk.comDelivered pData true) pMask true
        opened := Function.update bk.opened pIds (some z)
        openDelivered := Function.update bk.openDelivered pIds true }
    SyncSubFrame sk hne sub (Function.update (Function.update sub 0 mhF) e.succ hmF) := by
  intro e sRole mMask mData pMask pData mIds pIds z mhF hmF
  set subF := Function.update (Function.update sub 0 mhF) e.succ hmF
  have h0 : subF 0 = mhF := by
    rw [show subF = Function.update (Function.update sub 0 mhF) e.succ hmF from rfl,
      authGMWUpdSubPair_zero, authGMWUpdSub0_zero]
  have he : subF e.succ = hmF := authGMWUpdSubPair_self _ _ _
  have hwfF : AuthGMWSubWF cap κ C subF :=
    authGMWSubWF_updPair
      (authGMWSubWF_upd0 hwf
        (fun i => by by_cases h : i = sk.sender <;> simp [mhF, mhUpdBank, h, hwf.mhCap])
        (fun i => by by_cases h : i = sk.sender <;> simp [mhF, mhUpdBank, h, hwf.mhNab])) e
      (fun r => by by_cases h : r = sRole <;> simp [hmF, hmUpdBank, h, hwf.pairCap])
      (fun r => by by_cases h : r = sRole <;> simp [hmF, hmUpdBank, h, hwf.pairNab])
      (hwf.pairCor e)
  refine ⟨hwfF, fun j hj0 hje => ?_, fun i hi => ?_, fun slot hsl => ?_, fun x hx => ?_,
    fun ids v hids hop => ?_, fun x hx => ?_, ?_, ?_, fun r hr => ?_, fun slot hsl => ?_,
    fun x hx => ?_, fun ids v hids hop => ?_, fun x hx => ?_⟩
  · dsimp only [subF]
    refine Fin.cases (fun h => absurd rfl h) (fun e' _ he' => ?_) j hj0 hje
    have hneE : e' ≠ e := fun h => he' (congrArg Fin.succ h)
    rw [authGMWUpdSubPair_ne _ hneE, authGMWUpdSub0_succ]
  · simp [h0, mhF, mhUpdBank, hi]
  · simp [h0, mhF, mhUpdBank, mMask, hsl]
  · by_cases h1 : x = (mMask, sk.verifier)
    · simp [h0, mhF, mhUpdBank, h1]
    · by_cases h2 : x = (mData, sk.verifier)
      · subst h2
        simp [h0, mhF, mhUpdBank, h1]
      · simp [h0, mhF, mhUpdBank, h1, h2, hx]
  · simp [h0, mhF, mhUpdBank, mIds, hids ch, hop]
  · by_cases h1 : x = (mIds, sk.verifier)
    · simp [h0, mhF, mhUpdBank, h1]
    · simp [h0, mhF, mhUpdBank, h1, hx]
  · exact congrArg (fun x => x.hcomAnd.andSlots) he
  · exact (congrArg HComMulState.mulSlots he : (subF e.succ).mulSlots = hmF.mulSlots)
  · simp [show (subF e.succ).hcomAnd.hcom.bank r = (hmF.hcomAnd.hcom.bank r) by rw [he],
      hmF, hmUpdBank, e, sRole, hr]
  · simp [show (subF e.succ).hcomAnd.hcom.bank sRole = (hmF.hcomAnd.hcom.bank sRole) by rw [he],
      hmF, hmUpdBank, e, sRole, pMask, hsl]
  · change ((subF e.succ).hcomAnd.hcom.bank sRole).comDelivered x = true
    rw [he]
    by_cases h1 : x = pMask
    · simp [hmF, hmUpdBank, h1]
    · by_cases h2 : x = pData
      · subst h2
        simp [hmF, hmUpdBank, h1]
      · simp [hmF, hmUpdBank, e, sRole, h1, h2, hx]
  · simp [show (subF e.succ).hcomAnd.hcom.bank sRole = (hmF.hcomAnd.hcom.bank sRole) by rw [he],
      hmF, hmUpdBank, e, sRole, pIds, hids ch, hop]
  · change ((subF e.succ).hcomAnd.hcom.bank sRole).openDelivered x = true
    rw [he]
    by_cases h1 : x = pIds
    · simp [hmF, hmUpdBank, h1]
    · simp [hmF, hmUpdBank, e, sRole, h1, hx]

private theorem closeEval_syncChallenge_honest {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (sk : AuthGMWSyncKey 3) (hne : sk.sender ≠ sk.verifier)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C}
    (hwf : AuthGMWSubWF cap κ C sub) (hvC : sk.verifier ∉ C) (hval : sk.valid κ (cap κ) = true)
    (hch : st.pub.syncChallenge sk = none)
    (hmD : ((sub 0).bank sk.sender).comDelivered
      (mpGMWMultiSlot 3 κ sk.wire (sk.kind.multiSlot sk.verifier), sk.verifier) = true)
    (hmM : ((sub 0).bank sk.sender).comDelivered
      (mpGMWMultiSlot 3 κ sk.wire (.mask sk.verifier sk.kind sk.round), sk.verifier) = true)
    (hpD : ((sub (findPair sk.sender sk.verifier hne).succ).hcomAnd.hcom.bank
      (pairRoleOf sk.sender sk.verifier)).comDelivered
        (mpGMWPairSlot κ sk.wire sk.kind.pairSlot) = true)
    (hpM : ((sub (findPair sk.sender sk.verifier hne).succ).hcomAnd.hcom.bank
      (pairRoleOf sk.sender sk.verifier)).comDelivered
        (mpGMWPairSlot κ sk.wire (.mask sk.kind sk.round)) = true) :
    Machine.closeEval (((AuthGMWR3 cap κ C).handle
      (.inr (.inr (.outer (.syncChallenge sk false))))).run (authGMWMkSt st sub)) =
      unifBool.eval.map fun ch =>
        (.inr (.inl (.pubBit (some ch))), authGMWMkSt (authGMWUpdSyncCh st sk ch) sub) := by
  obtain ⟨hne', hw, hr, hk⟩ := syncKey_bounds hval
  have hfind : findPair sk.verifier sk.sender hne' = findPair sk.sender sk.verifier hne :=
    (findPair_comm hne').symm
  refine closeEval_authGMWNet_unifBool ?_
  dsimp only [authGMWNetHandle, authGMWHandleSync]
  rw [dite_eq_left hne', hval, hch, Option.isNone_none, Bool.and_self, ite_eq_left rfl,
    ite_eq_right hvC]
  rw [authGMWRunSub_qMH_bind hvC, mh_queryCommit (sub 0) sk.verifier sk.sender _ hne' hmD]
  dsimp only
  rw [Function.update_eq_self]
  rw [authGMWRunSub_qMH_bind hvC, mh_queryCommit (sub 0) sk.verifier sk.sender _ hne' hmM]
  dsimp only
  rw [Function.update_eq_self]
  have hcap : (sub (findPair sk.sender sk.verifier hne).succ).cap = authGMWPairCap cap κ :=
    hwf.pairCap _ 0
  rw [authGMWRunSub_qPair_bind hne' hvC, hfind,
    hm_stepInput_queryCommit _ _ _ _ (one_sub_pairRoleOf hne)
      (hcap.symm ▸ mpGMWPairSlot_lt hw (syncKind_pairSlot_inBounds hk)) hpD]
  dsimp only; rw [Function.update_eq_self]
  rw [authGMWRunSub_qPair_bind hne' hvC, hfind,
    hm_stepInput_queryCommit _ _ _ _ (one_sub_pairRoleOf hne)
      (hcap.symm ▸ mpGMWPairSlot_lt hw ⟨hk, hr⟩) hpM]
  dsimp only; rw [Function.update_eq_self]
  simp only [decide_true, Bool.and_self, ↓reduceIte]
  rw [authGMWRunSub_sample_bind]
  exact congrArg _ (funext fun ch => authGMWRunSub_pure _ sub)

private theorem closeEval_syncVerify_honest {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (sk : AuthGMWSyncKey 3) (hne : sk.sender ≠ sk.verifier) (ch z : Bool)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C}
    (hwf : AuthGMWSubWF cap κ C sub) (hvC : sk.verifier ∉ C) (hval : sk.valid κ (cap κ) = true)
    (hver : (st.party sk.verifier).syncVerified sk = false)
    (hch : st.pub.syncChallenge sk = some ch) (hrsp : st.pub.syncResponse sk = some z)
    (hmDel : ((sub 0).bank sk.sender).openDelivered
      (mpGMWSyncCheckIds κ sk.wire sk.verifier sk.kind sk.round ch, sk.verifier) = true)
    (hmOp : ((sub 0).bank sk.sender).opened
      (mpGMWSyncCheckIds κ sk.wire sk.verifier sk.kind sk.round ch) = some z)
    (hpDel : ((sub (findPair sk.sender sk.verifier hne).succ).hcomAnd.hcom.bank
      (pairRoleOf sk.sender sk.verifier)).openDelivered
        (mpGMWPairCheckIds κ sk.wire sk.kind sk.round ch) = true)
    (hpOp : ((sub (findPair sk.sender sk.verifier hne).succ).hcomAnd.hcom.bank
      (pairRoleOf sk.sender sk.verifier)).opened
        (mpGMWPairCheckIds κ sk.wire sk.kind sk.round ch) = some z) :
    Machine.closeEval (((AuthGMWR3 cap κ C).handle
      (.inr (.inr (.outer (.syncVerify sk))))).run (authGMWMkSt st sub)) =
      PMF.pure (.inr (.inl .ack), authGMWMkSt (st.updParty sk.verifier
        { st.party sk.verifier with
          syncVerified := Function.update (st.party sk.verifier).syncVerified sk true }) sub) := by
  obtain ⟨hne', hw, hr, hk⟩ := syncKey_bounds hval
  have hfind : findPair sk.verifier sk.sender hne' = findPair sk.sender sk.verifier hne :=
    (findPair_comm hne').symm
  refine closeEval_authGMWNet_pure ?_
  dsimp only [authGMWNetHandle, authGMWHandleSync]
  rw [dite_eq_left hne']
  have hvg : (decide (sk.verifier ∉ C) && sk.valid κ (cap κ) &&
      !(st.party sk.verifier).syncVerified sk) = true := by simp [hvC, hval, hver]
  rw [ite_eq_left hvg, hch, hrsp]
  dsimp only
  rw [authGMWRunSub_qMH_bind hvC,
    mh_queryOpen (sub 0) sk.verifier sk.sender _ z hne' hmDel hmOp]
  dsimp only
  rw [Function.update_eq_self]
  have hcap : (sub (findPair sk.sender sk.verifier hne).succ).cap = authGMWPairCap cap κ :=
    hwf.pairCap _ 0
  have hpIdsLt : (mpGMWPairCheckIds κ sk.wire sk.kind sk.round ch).all
      (· < (sub (findPair sk.sender sk.verifier hne).succ).cap) = true := by
    have h1 := mpGMWPairSlot_lt (sl := sk.kind.pairSlot) hw (syncKind_pairSlot_inBounds hk)
    have h2 := mpGMWPairSlot_lt (sl := .mask sk.kind sk.round) hw ⟨hk, hr⟩
    cases ch <;> simp [mpGMWPairCheckIds, hcap, authGMWPairCap, h1, h2]
  rw [authGMWRunSub_qPair_bind hne' hvC, hfind,
    hm_queryOpen _ _ _ _ z (one_sub_pairRoleOf hne) hpIdsLt hpDel hpOp]
  dsimp only
  rw [Function.update_eq_self]
  simp only [decide_true, Bool.and_self, ↓reduceIte]
  exact authGMWRunSub_pure _ sub

/-- Deliver a pairwise commitment receipt (`authGMWEnvDelivPairCom`). -/
private theorem runs_authGMWDelivPairCom {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (e : Fin (pairCount 3)) (role : Fin 2) (slot : ℕ) {st : AuthGMWHybridState 3}
    {sub : AuthGMWSubState 3 cap κ C} (hnab : ((sub e.succ).hcomAnd.hcom.bank role).aborted = false)
    (hsome : (((sub e.succ).hcomAnd.hcom.bank role).bits slot).isSome = true) :
    AuthGMWRunsUnit cap κ C st sub (authGMWEnvDelivPairCom e role slot) fun st' sub' =>
      st' = st ∧ sub' = Function.update sub e.succ (hmUpdBank (sub e.succ) role fun bk =>
        { bk with comDelivered := Function.update bk.comDelivered slot true }) := by
  unfold authGMWEnvDelivPairCom
  exact AuthGMWRunsUnit.step_pure
    (closeEval_authGMWEnvPairBack_pure e _ st sub
      (hm_stepBackdoor_deliverCommit (sub e.succ) role slot hnab hsome))
    (AuthGMWRunsUnit.pure ⟨rfl, rfl⟩)

/-- Deliver a pairwise linear opening (`authGMWEnvDelivPairOpen`). -/
theorem runs_authGMWDelivPairOpen {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (e : Fin (pairCount 3)) (role : Fin 2) (ids : List ℕ) {st : AuthGMWHybridState 3}
    {sub : AuthGMWSubState 3 cap κ C} (hnab : ((sub e.succ).hcomAnd.hcom.bank role).aborted = false)
    (hsome : (((sub e.succ).hcomAnd.hcom.bank role).opened ids).isSome = true) :
    AuthGMWRunsUnit cap κ C st sub (authGMWEnvDelivPairOpen e role ids) fun st' sub' =>
      st' = st ∧ sub' = Function.update sub e.succ (hmUpdBank (sub e.succ) role fun bk =>
        { bk with openDelivered := Function.update bk.openDelivered ids true }) := by
  unfold authGMWEnvDelivPairOpen
  exact AuthGMWRunsUnit.step_pure
    (closeEval_authGMWEnvPairBack_pure e _ st sub
      (hm_stepBackdoor_deliverOpen (sub e.succ) role ids hnab hsome))
    (AuthGMWRunsUnit.pure ⟨rfl, rfl⟩)

private theorem runs_syncDelivCommits {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (sk : AuthGMWSyncKey 3) (hne : sk.sender ≠ sk.verifier) (maskBit bit : Bool)
    {st : AuthGMWHybridState 3} {sub0 : AuthGMWSubState 3 cap κ C}
    (hwf0 : AuthGMWSubWF cap κ C sub0) (hval : sk.valid κ (cap κ) = true)
    (hmData : ((sub0 0).bank sk.sender).bits
      (mpGMWMultiSlot 3 κ sk.wire (sk.kind.multiSlot sk.verifier)) = some bit)
    (hpData : ((sub0 (findPair sk.sender sk.verifier hne).succ).hcomAnd.hcom.bank
      (pairRoleOf sk.sender sk.verifier)).bits
        (mpGMWPairSlot κ sk.wire sk.kind.pairSlot) = some bit) :
    let e := findPair sk.sender sk.verifier hne
    let sRole := pairRoleOf sk.sender sk.verifier
    let mMask := mpGMWMultiSlot 3 κ sk.wire (.mask sk.verifier sk.kind sk.round)
    let mData := mpGMWMultiSlot 3 κ sk.wire (sk.kind.multiSlot sk.verifier)
    let pMask := mpGMWPairSlot κ sk.wire (.mask sk.kind sk.round)
    let pData := mpGMWPairSlot κ sk.wire sk.kind.pairSlot
    let sub1 := Function.update (Function.update sub0 0 (mhUpdBank (sub0 0) sk.sender fun bk =>
      { bk with bits := Function.update bk.bits mMask (some maskBit) })) e.succ
      (hmUpdBank (sub0 e.succ) sRole fun bk =>
        { bk with bits := Function.update bk.bits pMask (some maskBit) })
    let sub3 := Function.update (Function.update sub0 0 (mhUpdBank (sub0 0) sk.sender fun bk =>
      { bk with
        bits := Function.update bk.bits mMask (some maskBit)
        comDelivered := Function.update
          (Function.update bk.comDelivered (mData, sk.verifier) true) (mMask, sk.verifier) true }))
      e.succ (hmUpdBank (sub0 e.succ) sRole fun bk =>
        { bk with
          bits := Function.update bk.bits pMask (some maskBit)
          comDelivered := Function.update (Function.update bk.comDelivered pData true) pMask true })
    AuthGMWRunsUnit cap κ C st sub1 (do
      let _ ← authGMWEnvMHBack (.deliverCommit sk.sender mData sk.verifier)
      let _ ← authGMWEnvMHBack (.deliverCommit sk.sender mMask sk.verifier)
      let _ ← authGMWEnvDelivPairCom e sRole pData
      let _ ← authGMWEnvDelivPairCom e sRole pMask
      pure ()) fun st' sub' => st' = st ∧ sub' = sub3 := by
  intro e sRole mMask mData pMask pData sub1 sub3
  obtain ⟨hne', _, hr, hk⟩ := syncKey_bounds hval
  have hmNe : mData ≠ mMask := syncData_ne_mask_multi hk hr
  have hpNe : pData ≠ pMask := syncData_ne_mask_pair hk hr
  refine AuthGMWRunsUnit.step_pure (closeEval_authGMWEnvMHBack _ st sub1) ?_
  dsimp only [sub1]
  rw [authGMWUpdSubPair_zero, authGMWUpdSub0_zero,
    mh_stepBackdoor_deliverCommit _ sk.sender sk.verifier mData hne'
      (by simp [mhUpdBank, hwf0.mhNab]) (by simp [mhUpdBank, hmNe, mData, hmData])]
  dsimp only
  refine AuthGMWRunsUnit.step_pure (closeEval_authGMWEnvMHBack _ st _) ?_
  rw [authGMWUpdSub0_zero, mh_stepBackdoor_deliverCommit _ sk.sender sk.verifier mMask hne'
    (by simp [mhUpdBank, hwf0.mhNab]) (by simp [mhUpdBank])]
  dsimp only
  refine AuthGMWRunsUnit.bind (runs_authGMWDelivPairCom e sRole pData
    (by rw [authGMWUpdSub0_succ, authGMWUpdSub0_succ, authGMWUpdSubPair_self]
        simp [hmUpdBank, hwf0.pairNab])
    (by rw [authGMWUpdSub0_succ, authGMWUpdSub0_succ, authGMWUpdSubPair_self]
        simp [hmUpdBank, e, sRole, hpNe, pData, hpData])) fun st' sub' ⟨hst', hsub'⟩ => ?_
  subst hst'
  subst hsub'
  refine AuthGMWRunsUnit.bind (runs_authGMWDelivPairCom e sRole pMask
    (by
      rw [authGMWUpdSubPair_self, authGMWUpdSub0_succ, authGMWUpdSub0_succ,
        authGMWUpdSubPair_self]
      simp only [hmUpdBank, Function.update_self, hwf0.pairNab])
    (by
      rw [authGMWUpdSubPair_self, authGMWUpdSub0_succ, authGMWUpdSub0_succ,
        authGMWUpdSubPair_self]
      simp [hmUpdBank, sRole, pMask]))
    fun st'' sub'' ⟨hst'', hsub''⟩ => ?_
  subst hst''
  subst hsub''
  refine AuthGMWRunsUnit.pure ⟨rfl, ?_⟩
  funext j
  refine Fin.cases ?_ (fun e' => ?_) j
  · simp only [sub3, authGMWUpdSubPair_zero, authGMWUpdSub0_zero, mhUpdBank, Function.update_idem,
      Function.update_self]
    rfl
  · by_cases he' : e' = e
    · subst he'
      simp only [sub3, authGMWUpdSubPair_self, authGMWUpdSub0_succ, hmUpdBank, Function.update_idem,
        Function.update_self]
      rfl
    · simp only [sub3, authGMWUpdSubPair_ne _ he', authGMWUpdSub0_succ]

private theorem runs_syncDelivAndChal {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (sk : AuthGMWSyncKey 3) (hne : sk.sender ≠ sk.verifier) (maskBit bit : Bool)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C}
    (hwf : AuthGMWSubWF cap κ C sub) (hvC : sk.verifier ∉ C) (hval : sk.valid κ (cap κ) = true)
    (hch : st.pub.syncChallenge sk = none)
    (hmData : ((sub 0).bank sk.sender).bits
      (mpGMWMultiSlot 3 κ sk.wire (sk.kind.multiSlot sk.verifier)) = some bit)
    (hpData : ((sub (findPair sk.sender sk.verifier hne).succ).hcomAnd.hcom.bank
      (pairRoleOf sk.sender sk.verifier)).bits
        (mpGMWPairSlot κ sk.wire sk.kind.pairSlot) = some bit)
    (tail : Bool → ProbOracleComp AuthGMWExecSpec3 Unit)
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ C → Prop}
    (htail : ∀ ch : Bool,
      let e := findPair sk.sender sk.verifier hne
      let sRole := pairRoleOf sk.sender sk.verifier
      let mMask := mpGMWMultiSlot 3 κ sk.wire (.mask sk.verifier sk.kind sk.round)
      let mData := mpGMWMultiSlot 3 κ sk.wire (sk.kind.multiSlot sk.verifier)
      let pMask := mpGMWPairSlot κ sk.wire (.mask sk.kind sk.round)
      let pData := mpGMWPairSlot κ sk.wire sk.kind.pairSlot
      let sub3 := Function.update (Function.update sub 0 (mhUpdBank (sub 0) sk.sender fun bk =>
        { bk with
          bits := Function.update bk.bits mMask (some maskBit)
          comDelivered := Function.update
            (Function.update bk.comDelivered (mData, sk.verifier) true)
            (mMask, sk.verifier) true }))
        e.succ (hmUpdBank (sub e.succ) sRole fun bk =>
          { bk with
            bits := Function.update bk.bits pMask (some maskBit)
            comDelivered := Function.update
              (Function.update bk.comDelivered pData true) pMask true })
      AuthGMWRunsUnit cap κ C (authGMWUpdSyncCh st sk ch) sub3 (tail ch) P) :
    let e := findPair sk.sender sk.verifier hne
    let sRole := pairRoleOf sk.sender sk.verifier
    let mMask := mpGMWMultiSlot 3 κ sk.wire (.mask sk.verifier sk.kind sk.round)
    let mData := mpGMWMultiSlot 3 κ sk.wire (sk.kind.multiSlot sk.verifier)
    let pMask := mpGMWPairSlot κ sk.wire (.mask sk.kind sk.round)
    let pData := mpGMWPairSlot κ sk.wire sk.kind.pairSlot
    let sub1 := Function.update (Function.update sub 0 (mhUpdBank (sub 0) sk.sender fun bk =>
      { bk with bits := Function.update bk.bits mMask (some maskBit) })) e.succ
      (hmUpdBank (sub e.succ) sRole fun bk =>
        { bk with bits := Function.update bk.bits pMask (some maskBit) })
    AuthGMWRunsUnit cap κ C st sub1 (do
      let _ ← authGMWEnvMHBack (.deliverCommit sk.sender mData sk.verifier)
      let _ ← authGMWEnvMHBack (.deliverCommit sk.sender mMask sk.verifier)
      let _ ← authGMWEnvDelivPairCom e sRole pData
      let _ ← authGMWEnvDelivPairCom e sRole pMask
      let rCh ← authGMWEnvN (.syncChallenge sk false)
      tail (authGMWExtractNetPubBit rCh)) P := by
  intro e sRole mMask mData pMask pData sub1 k p hk'
  obtain ⟨_, _, hr, hk⟩ := syncKey_bounds hval
  have hmNe : mData ≠ mMask := syncData_ne_mask_multi hk hr
  have hpNe : pData ≠ pMask := syncData_ne_mask_pair hk hr
  have hre : (do
      let _ ← authGMWEnvMHBack (.deliverCommit sk.sender mData sk.verifier)
      let _ ← authGMWEnvMHBack (.deliverCommit sk.sender mMask sk.verifier)
      let _ ← authGMWEnvDelivPairCom e sRole pData
      let _ ← authGMWEnvDelivPairCom e sRole pMask
      let rCh ← authGMWEnvN (.syncChallenge sk false)
      tail (authGMWExtractNetPubBit rCh)) >>= k =
      ((do
        let _ ← authGMWEnvMHBack (.deliverCommit sk.sender mData sk.verifier)
        let _ ← authGMWEnvMHBack (.deliverCommit sk.sender mMask sk.verifier)
        let _ ← authGMWEnvDelivPairCom e sRole pData
        let _ ← authGMWEnvDelivPairCom e sRole pMask
        pure ()) >>= fun _ =>
        authGMWEnvN (.syncChallenge sk false) >>= fun rCh =>
          tail (authGMWExtractNetPubBit rCh) >>= k) := by
    simp only [bind_assoc, pure_bind]
  rw [hre]
  refine runs_syncDelivCommits sk hne maskBit bit hwf hval hmData hpData _ p
    fun st1 sub3 ⟨hst1, hsub3⟩ => ?_
  subst hst1
  subst hsub3
  refine AuthGMWRunsProb.step_unifBool_eq (closeEval_syncChallenge_honest sk hne
    (authGMWSubWF_updPair (hwf.mhUpd sk.sender
      (fun bk => { bk with
        bits := Function.update bk.bits mMask (some maskBit)
        comDelivered := Function.update (Function.update bk.comDelivered (mData, sk.verifier) true)
          (mMask, sk.verifier) true })
      (fun _ => rfl) (fun _ => rfl)) e
      (hm := hmUpdBank (sub e.succ) sRole fun bk => { bk with
        bits := Function.update bk.bits pMask (some maskBit)
        comDelivered := Function.update (Function.update bk.comDelivered pData true) pMask true })
      (fun r => by by_cases h : r = sRole <;> simp [hmUpdBank, h, hwf.pairCap])
      (fun r => by by_cases h : r = sRole <;> simp [hmUpdBank, h, hwf.pairNab])
      (hwf.pairCor e)) hvC hval hch
    (by
      rw [authGMWUpdSubPair_zero, authGMWUpdSub0_zero]
      simp [mhUpdBank, mData, mMask, hmNe])
    (by
      rw [authGMWUpdSubPair_zero, authGMWUpdSub0_zero]
      simp [mhUpdBank])
    (by
      rw [authGMWUpdSubPair_self]
      simp [hmUpdBank, pData, pMask, hpNe])
    (by
      rw [authGMWUpdSubPair_self]
      simp [hmUpdBank])) fun ch => ?_
  dsimp only [authGMWExtractNetPubBit]
  exact htail ch k p hk'

private theorem runs_syncDelivOpenVerify {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (sk : AuthGMWSyncKey 3) (hne : sk.sender ≠ sk.verifier) (maskBit ch bit : Bool)
    {st st0 : AuthGMWHybridState 3} {sub0 : AuthGMWSubState 3 cap κ C}
    (hwf0 : AuthGMWSubWF cap κ C sub0) (hvC : sk.verifier ∉ C) (hval : sk.valid κ (cap κ) = true)
    (hver : (st.party sk.verifier).syncVerified sk = false)
    (hch : st.pub.syncChallenge sk = some ch)
    (hrsp : st.pub.syncResponse sk = some (maskBit ^^ (ch && bit)))
    (hpOth : ∀ sk', sk' ≠ sk → st.pub.syncChallenge sk' = st0.pub.syncChallenge sk')
    (hrOth : ∀ sk', sk' ≠ sk → st.pub.syncResponse sk' = st0.pub.syncResponse sk') :
    let e := findPair sk.sender sk.verifier hne
    let sRole := pairRoleOf sk.sender sk.verifier
    let mMask := mpGMWMultiSlot 3 κ sk.wire (.mask sk.verifier sk.kind sk.round)
    let mData := mpGMWMultiSlot 3 κ sk.wire (sk.kind.multiSlot sk.verifier)
    let pMask := mpGMWPairSlot κ sk.wire (.mask sk.kind sk.round)
    let pData := mpGMWPairSlot κ sk.wire sk.kind.pairSlot
    let mIds := mpGMWSyncCheckIds κ sk.wire sk.verifier sk.kind sk.round ch
    let pIds := mpGMWPairCheckIds κ sk.wire sk.kind sk.round ch
    let z := maskBit ^^ (ch && bit)
    let sub4 := Function.update (Function.update sub0 0 (mhUpdBank (sub0 0) sk.sender fun bk =>
      { bk with
        bits := Function.update bk.bits mMask (some maskBit)
        comDelivered := Function.update
          (Function.update bk.comDelivered (mData, sk.verifier) true) (mMask, sk.verifier) true
        opened := Function.update bk.opened mIds (some z) })) e.succ
      (hmUpdBank (sub0 e.succ) sRole fun bk =>
        { bk with
          bits := Function.update bk.bits pMask (some maskBit)
          comDelivered := Function.update (Function.update bk.comDelivered pData true) pMask true
          opened := Function.update bk.opened pIds (some z) })
    AuthGMWRunsUnit cap κ C st sub4 (do
      let _ ← authGMWEnvMHBack (.deliverOpen sk.sender mIds sk.verifier)
      let _ ← authGMWEnvDelivPairOpen e sRole pIds
      let _ ← authGMWEnvN (.syncVerify sk)
      pure ()) fun st' sub' =>
      st'.party = Function.update st.party sk.verifier
        { st.party sk.verifier with
          syncVerified := Function.update (st.party sk.verifier).syncVerified sk true } ∧
      (∀ sk', sk' ≠ sk → st'.pub.syncChallenge sk' = st0.pub.syncChallenge sk') ∧
      (∀ sk', sk' ≠ sk → st'.pub.syncResponse sk' = st0.pub.syncResponse sk') ∧
      SyncSubFrame sk hne sub0 sub' := by
  intro e sRole mMask mData pMask pData mIds pIds z sub4
  obtain ⟨hne', _, _, _⟩ := syncKey_bounds hval
  refine AuthGMWRunsUnit.step_pure (closeEval_authGMWEnvMHBack _ st sub4) ?_
  dsimp only [sub4]
  rw [authGMWUpdSubPair_zero, authGMWUpdSub0_zero, mh_stepBackdoor_deliverOpen _ sk.sender
    sk.verifier mIds hne' (by simp [mhUpdBank, hwf0.mhNab]) (by simp [mhUpdBank])]
  dsimp only
  refine AuthGMWRunsUnit.bind (runs_authGMWDelivPairOpen e sRole pIds
    (by
      rw [authGMWUpdSub0_succ, authGMWUpdSubPair_self]
      simp [hmUpdBank, hwf0.pairNab])
    (by
      rw [authGMWUpdSub0_succ, authGMWUpdSubPair_self]
      simp [hmUpdBank]))
    fun st' sub' ⟨hst', hsub'⟩ => ?_
  subst hst'
  have hframe := syncSubFrame_of_steps sk hne maskBit ch bit hwf0
  have hsubF : sub' =
      Function.update (Function.update sub0 0 (mhUpdBank (sub0 0) sk.sender fun bk =>
        { bk with
          bits := Function.update bk.bits mMask (some maskBit)
          comDelivered := Function.update
            (Function.update bk.comDelivered (mData, sk.verifier) true) (mMask, sk.verifier) true
          opened := Function.update bk.opened mIds (some z)
          openDelivered := Function.update bk.openDelivered (mIds, sk.verifier) true })) e.succ
        (hmUpdBank (sub0 e.succ) sRole fun bk =>
          { bk with
            bits := Function.update bk.bits pMask (some maskBit)
            comDelivered := Function.update (Function.update bk.comDelivered pData true) pMask true
            opened := Function.update bk.opened pIds (some z)
            openDelivered := Function.update bk.openDelivered pIds true }) := by
    rw [hsub']
    funext j
    refine Fin.cases ?_ (fun e' => ?_) j
    · simp only [authGMWUpdSubPair_zero, authGMWUpdSub0_zero, mhUpdBank, Function.update_idem,
        Function.update_self]
      rfl
    · by_cases he' : e' = e
      · subst he'
        simp only [authGMWUpdSubPair_self, authGMWUpdSub0_succ, hmUpdBank, Function.update_idem,
          Function.update_self]
        rfl
      · simp only [authGMWUpdSubPair_ne _ he', authGMWUpdSub0_succ]
  rw [hsubF]
  have hverStep := closeEval_syncVerify_honest sk hne ch z hframe.wf hvC hval hver hch hrsp
    (by
      rw [authGMWUpdSubPair_zero, authGMWUpdSub0_zero]
      simp [mhUpdBank])
    (by
      rw [authGMWUpdSubPair_zero, authGMWUpdSub0_zero]
      simp only [mhUpdBank, Function.update_self]
      rfl)
    (by
      rw [authGMWUpdSubPair_self]
      simp [hmUpdBank])
    (by
      rw [authGMWUpdSubPair_self]
      simp only [hmUpdBank, Function.update_self]
      rfl)
  exact AuthGMWRunsUnit.step_pure hverStep (AuthGMWRunsUnit.pure ⟨rfl, hpOth, hrOth, hframe⟩)

private theorem runs_syncCorrupt_afterChal {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (sk : AuthGMWSyncKey 3) (hne : sk.sender ≠ sk.verifier) (ch bit : Bool)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C}
    (hwf : AuthGMWSubWF cap κ C sub) (hsC : sk.sender ∈ C) (hvC : sk.verifier ∉ C)
    (hval : sk.valid κ (cap κ) = true) (hrsp : st.pub.syncResponse sk = none)
    (hver : (st.party sk.verifier).syncVerified sk = false)
    (hmData : ((sub 0).bank sk.sender).bits
      (mpGMWMultiSlot 3 κ sk.wire (sk.kind.multiSlot sk.verifier)) = some bit)
    (hpData : ((sub (findPair sk.sender sk.verifier hne).succ).hcomAnd.hcom.bank
      (pairRoleOf sk.sender sk.verifier)).bits
        (mpGMWPairSlot κ sk.wire sk.kind.pairSlot) = some bit) :
    let e := findPair sk.sender sk.verifier hne
    let sRole := pairRoleOf sk.sender sk.verifier
    let mMask := mpGMWMultiSlot 3 κ sk.wire (.mask sk.verifier sk.kind sk.round)
    let mData := mpGMWMultiSlot 3 κ sk.wire (sk.kind.multiSlot sk.verifier)
    let pMask := mpGMWPairSlot κ sk.wire (.mask sk.kind sk.round)
    let pData := mpGMWPairSlot κ sk.wire sk.kind.pairSlot
    let mIds := mpGMWSyncCheckIds κ sk.wire sk.verifier sk.kind sk.round ch
    let pIds := mpGMWPairCheckIds κ sk.wire sk.kind sk.round ch
    let sub3 := Function.update (Function.update sub 0 (mhUpdBank (sub 0) sk.sender fun bk =>
      { bk with
        bits := Function.update bk.bits mMask (some false)
        comDelivered := Function.update
          (Function.update bk.comDelivered (mData, sk.verifier) true) (mMask, sk.verifier) true }))
      e.succ (hmUpdBank (sub e.succ) sRole fun bk =>
        { bk with
          bits := Function.update bk.bits pMask (some false)
          comDelivered := Function.update (Function.update bk.comDelivered pData true) pMask true })
    AuthGMWRunsUnit cap κ C (authGMWUpdSyncCh st sk ch) sub3 (do
      let _ ← authGMWEnvMHIn sk.sender (.openLin mIds)
      let _ ← authGMWEnvPairIn e sk.sender (.openLin pIds)
      let _ ← authGMWEnvN (.syncRespond sk (ch && bit))
      let _ ← authGMWEnvMHBack (.deliverOpen sk.sender mIds sk.verifier)
      let _ ← authGMWEnvDelivPairOpen e sRole pIds
      let _ ← authGMWEnvN (.syncVerify sk)
      pure ()) fun st' sub' =>
      st'.party = Function.update st.party sk.verifier
        { st.party sk.verifier with
          syncVerified := Function.update (st.party sk.verifier).syncVerified sk true } ∧
      (∀ sk', sk' ≠ sk → st'.pub.syncChallenge sk' = st.pub.syncChallenge sk') ∧
      (∀ sk', sk' ≠ sk → st'.pub.syncResponse sk' = st.pub.syncResponse sk') ∧
      SyncSubFrame sk hne sub sub' := by
  intro e sRole mMask mData pMask pData mIds pIds sub3
  obtain ⟨_, _, hr, hk⟩ := syncKey_bounds hval
  have hmNe : mData ≠ mMask := syncData_ne_mask_multi hk hr
  have hpNe : pData ≠ pMask := syncData_ne_mask_pair hk hr
  have hsIdx : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) sk.sender = some sRole :=
    pairIndex_findPair_self hne
  have hsync := honestSyncCheck_eq (n := 3) κ sk.wire sk.round sk.verifier sk.kind bit false ch
    (Function.update ((sub 0).bank sk.sender).bits mMask (some false))
    (Function.update ((sub e.succ).hcomAnd.hcom.bank sRole).bits pMask (some false))
    (by simp [hmNe, mData, hmData]) (by simp [mMask])
    (by simp [hpNe, e, sRole, pData, hpData]) (by simp [pMask])
  refine AuthGMWRunsUnit.step_pure (closeEval_authGMWEnvMHIn_corrupt hsC _ _ sub3) ?_
  dsimp only [sub3]
  rw [authGMWUpdSubPair_zero, authGMWUpdSub0_zero, mh_stepInput_openLin_eq _ sk.sender mIds
    (ch && bit)
    (by cases ch <;> simp [mIds, mpGMWSyncCheckIds, MultiHComBank.allCommitted, mhUpdBank, hmNe,
      mData, mMask, hmData])
    (by simpa [mhUpdBank, mIds] using hsync.1)]
  dsimp only
  refine AuthGMWRunsUnit.step_pure (closeEval_authGMWEnvPairIn_corrupt e hsC hsIdx _ _ _) ?_
  rw [authGMWUpdSub0_succ, authGMWUpdSubPair_self, hm_stepInput_openLin_eq _ sRole pIds
    (ch && bit)
    (by cases ch <;> simp [pIds, mpGMWPairCheckIds, HComState.allCommitted, hmUpdBank, hpNe,
      e, sRole, pData, pMask, hpData])
    (by simpa [hmUpdBank, pIds] using hsync.2)]
  dsimp only
  have hrspStep : ∀ sub4 : AuthGMWSubState 3 cap κ C,
      Machine.closeEval (((AuthGMWR3 cap κ C).handle
        (.inr (.inr (.outer (.syncRespond sk (ch && bit)))))).run
        (authGMWMkSt (authGMWUpdSyncCh st sk ch) sub4)) =
        PMF.pure (.inr (.inl (.pubBit (some (ch && bit)))),
          authGMWMkSt (authGMWUpdSyncResp (authGMWUpdSyncCh st sk ch) sk (ch && bit)) sub4) := by
    intro sub4
    refine closeEval_authGMWNet_pure ?_
    dsimp only [authGMWNetHandle, authGMWHandleSync]
    rw [dite_eq_left hne]
    simp only [hval, authGMWUpdSyncCh, hrsp, Option.isNone_none, Bool.and_self, ↓reduceIte,
      Function.update_self, hsC]
    exact authGMWRunSub_pure _ sub4
  refine AuthGMWRunsUnit.step_pure (hrspStep _) ?_
  have htail := runs_syncDelivOpenVerify sk hne false ch bit hwf hvC hval
    (st := authGMWUpdSyncResp (authGMWUpdSyncCh st sk ch) sk (ch && bit)) (st0 := st)
    (by simp [authGMWUpdSyncResp, authGMWUpdSyncCh, hver])
    (by simp [authGMWUpdSyncResp, authGMWUpdSyncCh])
    (by simp [authGMWUpdSyncResp, authGMWUpdSyncCh])
    (fun sk' hsk' => by simp [authGMWUpdSyncResp, authGMWUpdSyncCh, hsk'])
    (fun sk' hsk' => by simp [authGMWUpdSyncResp, authGMWUpdSyncCh, hsk'])
  convert htail using 1
  · funext j
    refine Fin.cases ?_ (fun e' => ?_) j
    · simp only [authGMWUpdSubPair_zero, authGMWUpdSub0_zero, mhUpdBank, Function.update_idem,
        Function.update_self, Bool.false_xor]; rfl
    · by_cases he' : e' = e
      · subst he'
        simp only [e, authGMWUpdSubPair_self, hmUpdBank, Function.update_idem,
          Function.update_self, Bool.false_xor]; rfl
      · simp only [e, authGMWUpdSubPair_ne _ he', authGMWUpdSub0_succ]
  · simp [authGMWUpdSyncResp, authGMWUpdSyncCh]

/-- Execute `authGMWEnvSyncCorrupt κ sk hne bit` when `sk.sender ∈ C` and `sk.verifier ∉ C`. -/
private theorem runs_authGMWSyncCorrupt {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (sk : AuthGMWSyncKey 3) (hne : sk.sender ≠ sk.verifier) (bit : Bool)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C}
    (hwf : AuthGMWSubWF cap κ C sub) (hsC : sk.sender ∈ C) (hvC : sk.verifier ∉ C)
    (hval : sk.valid κ (cap κ) = true) (hch : st.pub.syncChallenge sk = none)
    (hrsp : st.pub.syncResponse sk = none) (hver : (st.party sk.verifier).syncVerified sk = false)
    (hmData : ((sub 0).bank sk.sender).bits
      (mpGMWMultiSlot 3 κ sk.wire (sk.kind.multiSlot sk.verifier)) = some bit)
    (hpData : ((sub (findPair sk.sender sk.verifier hne).succ).hcomAnd.hcom.bank
      (pairRoleOf sk.sender sk.verifier)).bits
        (mpGMWPairSlot κ sk.wire sk.kind.pairSlot) = some bit)
    (hmMask : ((sub 0).bank sk.sender).bits
      (mpGMWMultiSlot 3 κ sk.wire (.mask sk.verifier sk.kind sk.round)) = none)
    (hpMask : ((sub (findPair sk.sender sk.verifier hne).succ).hcomAnd.hcom.bank
      (pairRoleOf sk.sender sk.verifier)).bits
        (mpGMWPairSlot κ sk.wire (.mask sk.kind sk.round)) = none) :
    AuthGMWRunsUnit cap κ C st sub (authGMWEnvSyncCorrupt κ sk hne bit) fun st' sub' =>
      st'.party = Function.update st.party sk.verifier
        { st.party sk.verifier with
          syncVerified := Function.update (st.party sk.verifier).syncVerified sk true } ∧
      (∀ sk', sk' ≠ sk → st'.pub.syncChallenge sk' = st.pub.syncChallenge sk') ∧
      (∀ sk', sk' ≠ sk → st'.pub.syncResponse sk' = st.pub.syncResponse sk') ∧
      SyncSubFrame sk hne sub sub' := by
  obtain ⟨_, hw, hr, hk⟩ := syncKey_bounds hval
  let e := findPair sk.sender sk.verifier hne
  let sRole := pairRoleOf sk.sender sk.verifier
  have hsIdx : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) sk.sender = some sRole :=
    pairIndex_findPair_self hne
  unfold authGMWEnvSyncCorrupt
  refine AuthGMWRunsUnit.step_pure (closeEval_authGMWEnvMHIn_corrupt hsC _ st sub) ?_
  rw [mh_stepInput_commit (sub 0) sk.sender _ false
    (hwf.mhCap sk.sender ▸ mpGMWMultiSlot_lt hw ⟨hk, hr⟩) hmMask]
  dsimp only
  refine AuthGMWRunsUnit.step_pure (closeEval_authGMWEnvPairIn_corrupt e hsC hsIdx _ st _) ?_
  rw [authGMWUpdSub0_succ, hm_stepInput_commit (sub e.succ) sRole _ false
    (hwf.pairCap e sRole ▸ mpGMWPairSlot_lt hw ⟨hk, hr⟩) hpMask]
  dsimp only
  exact runs_syncDelivAndChal sk hne false bit hwf hvC hval hch hmData hpData (fun ch => do
    let _ ← authGMWEnvMHIn sk.sender (.openLin (mpGMWSyncCheckIds κ sk.wire sk.verifier sk.kind
      sk.round ch))
    let _ ← authGMWEnvPairIn e sk.sender (.openLin (mpGMWPairCheckIds κ sk.wire sk.kind sk.round
      ch))
    let _ ← authGMWEnvN (.syncRespond sk (ch && bit))
    let _ ← authGMWEnvMHBack (.deliverOpen sk.sender (mpGMWSyncCheckIds κ sk.wire sk.verifier
      sk.kind sk.round ch) sk.verifier)
    let _ ← authGMWEnvDelivPairOpen e sRole (mpGMWPairCheckIds κ sk.wire sk.kind sk.round ch)
    let _ ← authGMWEnvN (.syncVerify sk)
    pure ())
    fun ch => runs_syncCorrupt_afterChal sk hne ch bit hwf hsC hvC hval hrsp hver hmData hpData

/-- Frame condition aggregated across all `κ + 1` sync rounds of `(s, v, k, w)`. -/
structure SyncAllSubFrame {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (s v : Fin 3) (hne : s ≠ v) (k : AuthGMWSyncKind) (w : ℕ)
    (sub sub' : AuthGMWSubState 3 cap κ C) : Prop where
  /-- Well-formedness is preserved. -/
  wf : AuthGMWSubWF cap κ C sub'
  /-- Sessions outside `0` and `(findPair s v hne).succ` are untouched. -/
  otherSess : ∀ j : Fin (pairCount 3 + 1), j ≠ 0 → j ≠ (findPair s v hne).succ → sub' j = sub j
  /-- Other senders' `fMultiHCom` banks are untouched. -/
  otherMHBank : ∀ i : Fin 3, i ≠ s → (sub' 0).bank i = (sub 0).bank i
  /-- `fMultiHCom` bits in `bank s` change only at `(v, k, r)` mask slots (`r < κ + 1`). -/
  mhBitsOther : ∀ slot, (∀ r < κ + 1, slot ≠ mpGMWMultiSlot 3 κ w (.mask v k r)) →
    ((sub' 0).bank s).bits slot = ((sub 0).bank s).bits slot
  /-- `fMultiHCom` delivered receipts are monotone. -/
  mhComDelMono : ∀ x, ((sub 0).bank s).comDelivered x = true →
    ((sub' 0).bank s).comDelivered x = true
  /-- `fMultiHCom` openings are preserved on all existing non-sync-check lists. -/
  mhOpenedPres : ∀ ids val, (∀ r < κ + 1, ∀ ch, ids ≠ mpGMWSyncCheckIds κ w v k r ch) →
    ((sub 0).bank s).opened ids = some val → ((sub' 0).bank s).opened ids = some val
  /-- `fMultiHCom` delivered openings are monotone. -/
  mhOpenDelMono : ∀ x, ((sub 0).bank s).openDelivered x = true →
    ((sub' 0).bank s).openDelivered x = true
  /-- Pairwise `andSlots` are untouched. -/
  pairAndEq : (sub' (findPair s v hne).succ).hcomAnd.andSlots =
    (sub (findPair s v hne).succ).hcomAnd.andSlots
  /-- Pairwise `mulSlots` are untouched. -/
  pairMulEq : (sub' (findPair s v hne).succ).mulSlots =
    (sub (findPair s v hne).succ).mulSlots
  /-- Other role's pairwise bank is untouched. -/
  otherPairBank : ∀ r : Fin 2, r ≠ pairRoleOf s v →
    ((sub' (findPair s v hne).succ).hcomAnd.hcom.bank r) =
      ((sub (findPair s v hne).succ).hcomAnd.hcom.bank r)
  /-- Pairwise bits in `s`'s role change only at `(k, r)` mask slots (`r < κ + 1`). -/
  pairBitsOther : ∀ slot, (∀ r < κ + 1, slot ≠ mpGMWPairSlot κ w (.mask k r)) →
    ((sub' (findPair s v hne).succ).hcomAnd.hcom.bank (pairRoleOf s v)).bits slot =
      ((sub (findPair s v hne).succ).hcomAnd.hcom.bank (pairRoleOf s v)).bits slot
  /-- Pairwise delivered receipts are monotone. -/
  pairComDelMono : ∀ x,
    ((sub (findPair s v hne).succ).hcomAnd.hcom.bank (pairRoleOf s v)).comDelivered x = true →
    ((sub' (findPair s v hne).succ).hcomAnd.hcom.bank (pairRoleOf s v)).comDelivered x = true
  /-- Pairwise openings are preserved on all existing non-sync-check lists. -/
  pairOpenedPres : ∀ ids val, (∀ r < κ + 1, ∀ ch, ids ≠ mpGMWPairCheckIds κ w k r ch) →
    ((sub (findPair s v hne).succ).hcomAnd.hcom.bank (pairRoleOf s v)).opened ids = some val →
    ((sub' (findPair s v hne).succ).hcomAnd.hcom.bank (pairRoleOf s v)).opened ids = some val
  /-- Pairwise delivered openings are monotone. -/
  pairOpenDelMono : ∀ x,
    ((sub (findPair s v hne).succ).hcomAnd.hcom.bank (pairRoleOf s v)).openDelivered x = true →
    ((sub' (findPair s v hne).succ).hcomAnd.hcom.bank (pairRoleOf s v)).openDelivered x = true

/-- Reflexivity of `SyncAllSubFrame`. -/
private theorem SyncAllSubFrame.refl {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    {s v : Fin 3} {hne : s ≠ v} {k : AuthGMWSyncKind} {w : ℕ}
    {sub : AuthGMWSubState 3 cap κ C} (hwf : AuthGMWSubWF cap κ C sub) :
    SyncAllSubFrame s v hne k w sub sub :=
  ⟨hwf, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ h => h, fun _ _ _ h => h,
    fun _ h => h, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ h => h, fun _ _ _ h => h,
    fun _ h => h⟩

/-- Extending a `SyncAllSubFrame` by one `SyncSubFrame` step at round `r < κ + 1`. -/
private theorem SyncAllSubFrame.trans_step {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    {s v : Fin 3} {hne : s ≠ v} {k : AuthGMWSyncKind} {w r : ℕ} (hr : r < κ + 1)
    {sub0 sub1 sub2 : AuthGMWSubState 3 cap κ C}
    (h01 : SyncAllSubFrame s v hne k w sub0 sub1)
    (h12 : SyncSubFrame ⟨s, v, k, w, r⟩ hne sub1 sub2) :
    SyncAllSubFrame s v hne k w sub0 sub2 :=
  ⟨h12.wf, fun j h0 he => (h12.otherSub j h0 he).trans (h01.otherSess j h0 he),
    fun i hi => (h12.otherMHBank i hi).trans (h01.otherMHBank i hi),
    fun sl hsl => (h12.mhBitsOther sl (hsl r hr)).trans (h01.mhBitsOther sl hsl),
    fun x hx => h12.mhComDelMono x (h01.mhComDelMono x hx),
    fun ids val hids hop =>
      h12.mhOpenedPres ids val (hids r hr) (h01.mhOpenedPres ids val hids hop),
    fun x hx => h12.mhOpenDelMono x (h01.mhOpenDelMono x hx),
    h12.pairAndEq.trans h01.pairAndEq, h12.pairMulEq.trans h01.pairMulEq,
    fun role hr' => (h12.otherPairBank role hr').trans (h01.otherPairBank role hr'),
    fun sl hsl => (h12.pairBitsOther sl (hsl r hr)).trans (h01.pairBitsOther sl hsl),
    fun x hx => h12.pairComDelMono x (h01.pairComDelMono x hx),
    fun ids val hids hop =>
      h12.pairOpenedPres ids val (hids r hr) (h01.pairOpenedPres ids val hids hop),
    fun x hx => h12.pairOpenDelMono x (h01.pairOpenDelMono x hx)⟩

private theorem syncMask_ne_multi {κ w r₁ r₂ : ℕ} {v : Fin 3} {k : AuthGMWSyncKind}
    (hk : k.inBounds κ) (hr₁ : r₁ < κ + 1) (hr₂ : r₂ < κ + 1) (hne : r₁ ≠ r₂) :
    mpGMWMultiSlot 3 κ w (.mask v k r₁) ≠ mpGMWMultiSlot 3 κ w (.mask v k r₂) := fun h =>
  hne (by
    cases (mpGMWMultiSlot_inj (n := 3) (s₁ := .mask v k r₁) (s₂ := .mask v k r₂)
      ⟨hk, hr₁⟩ ⟨hk, hr₂⟩ h).2
    rfl)

private theorem syncMask_ne_pair {κ w r₁ r₂ : ℕ} {k : AuthGMWSyncKind}
    (hk : k.inBounds κ) (hr₁ : r₁ < κ + 1) (hr₂ : r₂ < κ + 1) (hne : r₁ ≠ r₂) :
    mpGMWPairSlot κ w (.mask k r₁) ≠ mpGMWPairSlot κ w (.mask k r₂) := fun h =>
  hne (by
    cases (mpGMWPairSlot_inj (s₁ := .mask k r₁) (s₂ := .mask k r₂)
      ⟨hk, hr₁⟩ ⟨hk, hr₂⟩ h).2
    rfl)

private theorem syncKind_inBoundsBool_of_inBounds {κ : ℕ} {k : AuthGMWSyncKind}
    (hk : k.inBounds κ) : k.inBoundsBool κ = true := by
  cases k with
  | share | locAnd | cross => rfl
  | sacMask t => simpa [AuthGMWSyncKind.inBoundsBool, AuthGMWSyncKind.inBounds] using hk

private theorem syncRange_update_eq (f : AuthGMWSyncKey 3 → Bool)
    (s v : Fin 3) (k : AuthGMWSyncKind) (w m : ℕ) :
    Function.update (fun sk : AuthGMWSyncKey 3 =>
      if sk.sender = s ∧ sk.verifier = v ∧ sk.kind = k ∧ sk.wire = w ∧ sk.round < m
      then true else f sk) ⟨s, v, k, w, m⟩ true =
    fun sk : AuthGMWSyncKey 3 =>
      if sk.sender = s ∧ sk.verifier = v ∧ sk.kind = k ∧ sk.wire = w ∧ sk.round < m + 1
      then true else f sk := by
  funext ⟨s', v', k', w', r'⟩
  by_cases hsk : (⟨s', v', k', w', r'⟩ : AuthGMWSyncKey 3) = ⟨s, v, k, w, m⟩
  · cases hsk; simp
  · simp only [Function.update_of_ne hsk]
    by_cases h : s' = s ∧ v' = v ∧ k' = k ∧ w' = w
    · rcases h with ⟨rfl, rfl, rfl, rfl⟩
      have hrne : r' ≠ m := fun hr => hsk (by subst hr; rfl)
      by_cases hlt : r' < m
      · simp [hlt, Nat.lt_succ_of_lt hlt]
      · have hlt' : ¬(r' < m + 1) := by omega
        simp [hlt, hlt']
    · have h1 : ¬(s' = s ∧ v' = v ∧ k' = k ∧ w' = w ∧ r' < m) := fun hx =>
        h ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1⟩
      have h2 : ¬(s' = s ∧ v' = v ∧ k' = k ∧ w' = w ∧ r' < m + 1) := fun hx =>
        h ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1⟩
      simp only [ite_eq_right h1, ite_eq_right h2]

private theorem syncPub_step_eq {st st1 st2 : AuthGMWHybridState 3}
    (s v : Fin 3) (k : AuthGMWSyncKind) (w m : ℕ)
    (hpub1 : ∀ sk, ¬(sk.sender = s ∧ sk.verifier = v ∧ sk.kind = k ∧ sk.wire = w ∧ sk.round < m) →
      st1.pub.syncChallenge sk = st.pub.syncChallenge sk ∧
      st1.pub.syncResponse sk = st.pub.syncResponse sk)
    (hch2 : ∀ sk, sk ≠ ⟨s, v, k, w, m⟩ → st2.pub.syncChallenge sk = st1.pub.syncChallenge sk)
    (hrsp2 : ∀ sk, sk ≠ ⟨s, v, k, w, m⟩ → st2.pub.syncResponse sk = st1.pub.syncResponse sk) :
    ∀ sk, ¬(sk.sender = s ∧ sk.verifier = v ∧ sk.kind = k ∧ sk.wire = w ∧ sk.round < m + 1) →
      st2.pub.syncChallenge sk = st.pub.syncChallenge sk ∧
      st2.pub.syncResponse sk = st.pub.syncResponse sk := by
  intro sk hsk
  have hneSk : sk ≠ ⟨s, v, k, w, m⟩ := fun h => hsk (by subst h; simp)
  have hnotM : ¬(sk.sender = s ∧ sk.verifier = v ∧ sk.kind = k ∧ sk.wire = w ∧
      sk.round < m) := fun ⟨a, b, c, d, e⟩ => hsk ⟨a, b, c, d, Nat.lt_succ_of_lt e⟩
  exact ⟨(hch2 sk hneSk).trans (hpub1 sk hnotM).1, (hrsp2 sk hneSk).trans (hpub1 sk hnotM).2⟩

/-- Shared `(κ + 1)`-round sync loop skeleton for corrupt-sender and honest-sender sync. -/
private theorem runs_authGMWSyncLoop {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (s v : Fin 3) (hne : s ≠ v) (k : AuthGMWSyncKind) (w : ℕ) (bit : Bool)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C}
    (hwf : AuthGMWSubWF cap κ C sub) (hw : w < cap κ) (hk : k.inBounds κ)
    (hch : ∀ r < κ + 1, st.pub.syncChallenge ⟨s, v, k, w, r⟩ = none)
    (hrsp : ∀ r < κ + 1, st.pub.syncResponse ⟨s, v, k, w, r⟩ = none)
    (hmData : ((sub 0).bank s).bits (mpGMWMultiSlot 3 κ w (k.multiSlot v)) = some bit)
    (hpData : ((sub (findPair s v hne).succ).hcomAnd.hcom.bank (pairRoleOf s v)).bits
      (mpGMWPairSlot κ w k.pairSlot) = some bit)
    (hmMask : ∀ r < κ + 1,
      ((sub 0).bank s).bits (mpGMWMultiSlot 3 κ w (.mask v k r)) = none)
    (hpMask : ∀ r < κ + 1,
      ((sub (findPair s v hne).succ).hcomAnd.hcom.bank (pairRoleOf s v)).bits
        (mpGMWPairSlot κ w (.mask k r)) = none)
    (step : ℕ → ProbOracleComp AuthGMWExecSpec3 Unit)
    (P : ℕ → AuthGMWHybridState 3 → Prop) (hP0 : P 0 st)
    (hstep : ∀ m < κ + 1, ∀ st1 sub1,
      AuthGMWSubWF cap κ C sub1 → (AuthGMWSyncKey.mk s v k w m).valid κ (cap κ) = true →
      P m st1 → st1.pub.syncChallenge ⟨s, v, k, w, m⟩ = none →
      st1.pub.syncResponse ⟨s, v, k, w, m⟩ = none →
      ((sub1 0).bank s).bits (mpGMWMultiSlot 3 κ w (k.multiSlot v)) = some bit →
      ((sub1 (findPair s v hne).succ).hcomAnd.hcom.bank (pairRoleOf s v)).bits
        (mpGMWPairSlot κ w k.pairSlot) = some bit →
      ((sub1 0).bank s).bits (mpGMWMultiSlot 3 κ w (.mask v k m)) = none →
      ((sub1 (findPair s v hne).succ).hcomAnd.hcom.bank (pairRoleOf s v)).bits
        (mpGMWPairSlot κ w (.mask k m)) = none →
      AuthGMWRunsUnit cap κ C st1 sub1 (step m) fun st2 sub2 =>
        P (m + 1) st2 ∧
        (∀ sk', sk' ≠ ⟨s, v, k, w, m⟩ → st2.pub.syncChallenge sk' = st1.pub.syncChallenge sk') ∧
        (∀ sk', sk' ≠ ⟨s, v, k, w, m⟩ → st2.pub.syncResponse sk' = st1.pub.syncResponse sk') ∧
        SyncSubFrame ⟨s, v, k, w, m⟩ hne sub1 sub2) :
    AuthGMWRunsUnit cap κ C st sub ((List.range (κ + 1)).foldlM (fun _ r => step r) ())
      fun st' sub' => P (κ + 1) st' ∧
        (∀ sk, ¬(sk.sender = s ∧ sk.verifier = v ∧ sk.kind = k ∧ sk.wire = w ∧ sk.round < κ + 1) →
          st'.pub.syncChallenge sk = st.pub.syncChallenge sk ∧
          st'.pub.syncResponse sk = st.pub.syncResponse sk) ∧
        SyncAllSubFrame s v hne k w sub sub' := by
  have hkBool := syncKind_inBoundsBool_of_inBounds hk
  have hloop : ∀ (t m : ℕ), m + t ≤ κ + 1 → ∀ st1 sub1, P m st1 →
      (∀ sk, ¬(sk.sender = s ∧ sk.verifier = v ∧ sk.kind = k ∧ sk.wire = w ∧ sk.round < m) →
        st1.pub.syncChallenge sk = st.pub.syncChallenge sk ∧
        st1.pub.syncResponse sk = st.pub.syncResponse sk) →
      SyncAllSubFrame s v hne k w sub sub1 →
      (∀ r, m ≤ r → r < κ + 1 →
        ((sub1 0).bank s).bits (mpGMWMultiSlot 3 κ w (.mask v k r)) = none) →
      (∀ r, m ≤ r → r < κ + 1 →
        ((sub1 (findPair s v hne).succ).hcomAnd.hcom.bank (pairRoleOf s v)).bits
          (mpGMWPairSlot κ w (.mask k r)) = none) →
      AuthGMWRunsUnit cap κ C st1 sub1 ((List.range' m t).foldlM (fun _ r => step r) ())
        fun st' sub' => P (m + t) st' ∧
          (∀ sk, ¬(sk.sender = s ∧ sk.verifier = v ∧ sk.kind = k ∧ sk.wire = w ∧ sk.round < m + t) →
            st'.pub.syncChallenge sk = st.pub.syncChallenge sk ∧
            st'.pub.syncResponse sk = st.pub.syncResponse sk) ∧
          SyncAllSubFrame s v hne k w sub sub' := by
    intro t
    induction t with
    | zero =>
      intro m _ st1 sub1 hp1 hpub1 hfr1 _ _
      exact AuthGMWRunsUnit.pure ⟨hp1, hpub1, hfr1⟩
    | succ t ih =>
      intro m hmt st1 sub1 hp1 hpub1 hfr1 hmM1 hpM1
      rw [List.range'_succ, List.foldlM_cons]
      have hmLt : m < κ + 1 := by omega
      have hval : (AuthGMWSyncKey.mk s v k w m).valid κ (cap κ) = true := by
        simp [AuthGMWSyncKey.valid, hne.symm, hw, hmLt, hkBool]
      have hnotLt : ¬(s = s ∧ v = v ∧ k = k ∧ w = w ∧ m < m) := by omega
      refine AuthGMWRunsUnit.bind (hstep m hmLt st1 sub1 hfr1.wf hval hp1
        ((hpub1 _ hnotLt).1.trans (hch m hmLt)) ((hpub1 _ hnotLt).2.trans (hrsp m hmLt))
        ((hfr1.mhBitsOther _ fun r hr => syncData_ne_mask_multi hk hr).trans hmData)
        ((hfr1.pairBitsOther _ fun r hr => syncData_ne_mask_pair hk hr).trans hpData)
        (hmM1 m (le_refl m) hmLt) (hpM1 m (le_refl m) hmLt))
        fun st2 sub2 ⟨hp2, hch2, hrsp2, hfr2⟩ => ?_
      have hres := ih (m + 1) (by omega) st2 sub2 hp2 (syncPub_step_eq s v k w m hpub1 hch2 hrsp2)
        (hfr1.trans_step hmLt hfr2)
        (fun r hrm hrk =>
          (hfr2.mhBitsOther _ (syncMask_ne_multi hk hrk hmLt (show r ≠ m by omega))).trans
            (hmM1 r (by omega) hrk))
        (fun r hrm hrk =>
          (hfr2.pairBitsOther _ (syncMask_ne_pair hk hrk hmLt (show r ≠ m by omega))).trans
            (hpM1 r (by omega) hrk))
      simpa only [Nat.add_right_comm, Nat.add_assoc] using hres
  rw [List.range_eq_range']
  simpa only [Nat.zero_add] using hloop (κ + 1) 0 (by omega) st sub hP0
    (fun _ _ => ⟨rfl, rfl⟩) (SyncAllSubFrame.refl hwf) (fun r _ hr => hmMask r hr)
    (fun r _ hr => hpMask r hr)

/-- Run all `κ + 1` corrupt-sender sync rounds (`authGMWEnvSyncCorruptAll`). -/
theorem runs_authGMWSyncCorruptAll {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (s v : Fin 3) (hne : s ≠ v) (k : AuthGMWSyncKind) (w : ℕ) (bit : Bool)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C}
    (hwf : AuthGMWSubWF cap κ C sub) (hsC : s ∈ C) (hvC : v ∉ C)
    (hw : w < cap κ) (hk : k.inBounds κ)
    (hch : ∀ r < κ + 1, st.pub.syncChallenge ⟨s, v, k, w, r⟩ = none)
    (hrsp : ∀ r < κ + 1, st.pub.syncResponse ⟨s, v, k, w, r⟩ = none)
    (hver : ∀ r < κ + 1, (st.party v).syncVerified ⟨s, v, k, w, r⟩ = false)
    (hmData : ((sub 0).bank s).bits (mpGMWMultiSlot 3 κ w (k.multiSlot v)) = some bit)
    (hpData : ((sub (findPair s v hne).succ).hcomAnd.hcom.bank (pairRoleOf s v)).bits
      (mpGMWPairSlot κ w k.pairSlot) = some bit)
    (hmMask : ∀ r < κ + 1,
      ((sub 0).bank s).bits (mpGMWMultiSlot 3 κ w (.mask v k r)) = none)
    (hpMask : ∀ r < κ + 1,
      ((sub (findPair s v hne).succ).hcomAnd.hcom.bank (pairRoleOf s v)).bits
        (mpGMWPairSlot κ w (.mask k r)) = none) :
    AuthGMWRunsUnit cap κ C st sub (authGMWEnvSyncCorruptAll κ s v hne k w bit) fun st' sub' =>
      st'.party = Function.update st.party v { st.party v with
        syncVerified := fun sk =>
          if sk.sender = s ∧ sk.verifier = v ∧ sk.kind = k ∧ sk.wire = w ∧ sk.round < κ + 1
          then true else (st.party v).syncVerified sk } ∧
      (∀ sk, ¬(sk.sender = s ∧ sk.verifier = v ∧ sk.kind = k ∧ sk.wire = w ∧ sk.round < κ + 1) →
        st'.pub.syncChallenge sk = st.pub.syncChallenge sk ∧
        st'.pub.syncResponse sk = st.pub.syncResponse sk) ∧
      SyncAllSubFrame s v hne k w sub sub' :=
  runs_authGMWSyncLoop s v hne k w bit hwf hw hk hch hrsp hmData hpData hmMask hpMask
    (fun r => authGMWEnvSyncCorrupt κ ⟨s, v, k, w, r⟩ hne bit)
    (fun m st1 => st1.party = Function.update st.party v { st.party v with
      syncVerified := fun sk =>
        if sk.sender = s ∧ sk.verifier = v ∧ sk.kind = k ∧ sk.wire = w ∧ sk.round < m
        then true else (st.party v).syncVerified sk })
    (funext fun i => by
      by_cases h : i = v
      · subst h
        simp
      · simp [h])
    fun m hmLt _ _ hwf1 hval hp1 hch1 hrsp1 hmD1 hpD1 hmM1 hpM1 =>
      (runs_authGMWSyncCorrupt ⟨s, v, k, w, m⟩ hne bit hwf1 hsC hvC hval hch1 hrsp1
        (by
          rw [hp1]
          simp [hver m hmLt])
        hmD1 hpD1 hmM1 hpM1).mono fun _ _ ⟨hp2, hch2, hrsp2, hfr2⟩ =>
        ⟨by
          rw [hp2, hp1, Function.update_idem, Function.update_self]
          dsimp only
          rw [syncRange_update_eq], hch2, hrsp2, hfr2⟩

private theorem closeEval_syncCommitMask_honest {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (sk : AuthGMWSyncKey 3) (hne : sk.sender ≠ sk.verifier)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C}
    (hwf : AuthGMWSubWF cap κ C sub) (hsC : sk.sender ∉ C) (hval : sk.valid κ (cap κ) = true)
    (hready : authGMWSyncSlotReady (st.party sk.sender) sk.wire sk.kind = true)
    (hnc : (st.party sk.sender).syncMaskCommitted sk = false)
    (hmMask : ((sub 0).bank sk.sender).bits
      (mpGMWMultiSlot 3 κ sk.wire (.mask sk.verifier sk.kind sk.round)) = none)
    (hpMask : ((sub (findPair sk.sender sk.verifier hne).succ).hcomAnd.hcom.bank
      (pairRoleOf sk.sender sk.verifier)).bits
        (mpGMWPairSlot κ sk.wire (.mask sk.kind sk.round)) = none) :
    let mMask := mpGMWMultiSlot 3 κ sk.wire (.mask sk.verifier sk.kind sk.round)
    let pMask := mpGMWPairSlot κ sk.wire (.mask sk.kind sk.round)
    Machine.closeEval (((AuthGMWR3 cap κ C).handle
      (.inr (.inr (.outer (.syncCommitMask sk))))).run (authGMWMkSt st sub)) =
      unifBool.eval.map fun maskBit =>
        (.inr (.inl .ack), authGMWMkSt (st.updParty sk.sender { st.party sk.sender with
          syncMaskCommitted := Function.update (st.party sk.sender).syncMaskCommitted sk true
          syncMaskBit := Function.update (st.party sk.sender).syncMaskBit sk maskBit })
          (Function.update (Function.update sub 0 (mhUpdBank (sub 0) sk.sender fun bk =>
            { bk with bits := Function.update bk.bits mMask (some maskBit) }))
            (findPair sk.sender sk.verifier hne).succ
            (hmUpdBank (sub (findPair sk.sender sk.verifier hne).succ)
              (pairRoleOf sk.sender sk.verifier) fun bk =>
                { bk with bits := Function.update bk.bits pMask (some maskBit) }))) := by
  intro mMask pMask
  obtain ⟨_, hw, hr, hk⟩ := syncKey_bounds hval
  refine closeEval_authGMWNet_unifBool ?_
  dsimp only [authGMWNetHandle, authGMWHandleSync]
  rw [dite_eq_left hne]
  have hgd : (decide (sk.sender ∉ C) && sk.valid κ (cap κ) &&
      authGMWSyncSlotReady (st.party sk.sender) sk.wire sk.kind &&
      !(st.party sk.sender).syncMaskCommitted sk) = true := by simp [hsC, hval, hready, hnc]
  rw [ite_eq_left hgd, authGMWRunSub_sample_bind]
  refine congrArg _ (funext fun maskBit => ?_)
  rw [authGMWRunSub_qMH_bind hsC,
    mh_stepInput_commit (sub 0) sk.sender _ maskBit
      (hwf.mhCap sk.sender ▸ mpGMWMultiSlot_lt hw ⟨hk, hr⟩) hmMask]
  dsimp only
  rw [authGMWRunSub_qPair_bind hne hsC, authGMWUpdSub0_succ,
    hm_stepInput_commit (sub (findPair sk.sender sk.verifier hne).succ)
      (pairRoleOf sk.sender sk.verifier) _ maskBit
      (hwf.pairCap _ _ ▸ mpGMWPairSlot_lt hw ⟨hk, hr⟩) hpMask]
  dsimp only
  exact authGMWRunSub_pure _ _

private theorem closeEval_syncRespond_honest {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (sk : AuthGMWSyncKey 3) (hne : sk.sender ≠ sk.verifier) (maskBit ch bit : Bool)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C}
    (hsC : sk.sender ∉ C) (hval : sk.valid κ (cap κ) = true)
    (hrsp : st.pub.syncResponse sk = none) (hch : st.pub.syncChallenge sk = some ch)
    (hready : authGMWSyncSlotReady (st.party sk.sender) sk.wire sk.kind = true)
    (hcom : (st.party sk.sender).syncMaskCommitted sk = true)
    (hmb : (st.party sk.sender).syncMaskBit sk = maskBit)
    (hloc : authGMWSyncLocalBit (st.party sk.sender) sk.wire sk.verifier sk.kind = bit)
    (hmData : ((sub 0).bank sk.sender).bits
      (mpGMWMultiSlot 3 κ sk.wire (sk.kind.multiSlot sk.verifier)) = some bit)
    (hmMask : ((sub 0).bank sk.sender).bits
      (mpGMWMultiSlot 3 κ sk.wire (.mask sk.verifier sk.kind sk.round)) = some maskBit)
    (hpData : ((sub (findPair sk.sender sk.verifier hne).succ).hcomAnd.hcom.bank
      (pairRoleOf sk.sender sk.verifier)).bits
        (mpGMWPairSlot κ sk.wire sk.kind.pairSlot) = some bit)
    (hpMask : ((sub (findPair sk.sender sk.verifier hne).succ).hcomAnd.hcom.bank
      (pairRoleOf sk.sender sk.verifier)).bits
        (mpGMWPairSlot κ sk.wire (.mask sk.kind sk.round)) = some maskBit) :
    let mIds := mpGMWSyncCheckIds κ sk.wire sk.verifier sk.kind sk.round ch
    let pIds := mpGMWPairCheckIds κ sk.wire sk.kind sk.round ch
    let z := maskBit ^^ (ch && bit)
    Machine.closeEval (((AuthGMWR3 cap κ C).handle
      (.inr (.inr (.outer (.syncRespond sk false))))).run (authGMWMkSt st sub)) =
      PMF.pure (.inr (.inl (.pubBit (some z))),
        authGMWMkSt (authGMWUpdSyncResp st sk z)
          (Function.update (Function.update sub 0 (mhUpdBank (sub 0) sk.sender fun bk =>
            { bk with opened := Function.update bk.opened mIds (some z) }))
            (findPair sk.sender sk.verifier hne).succ
            (hmUpdBank (sub (findPair sk.sender sk.verifier hne).succ)
              (pairRoleOf sk.sender sk.verifier) fun bk =>
                { bk with opened := Function.update bk.opened pIds (some z) }))) := by
  intro mIds pIds z
  have hsync := honestSyncCheck_eq (n := 3) κ sk.wire sk.round sk.verifier sk.kind bit maskBit ch
    ((sub 0).bank sk.sender).bits
    ((sub (findPair sk.sender sk.verifier hne).succ).hcomAnd.hcom.bank
      (pairRoleOf sk.sender sk.verifier)).bits hmData hmMask hpData hpMask
  refine closeEval_authGMWNet_pure ?_
  dsimp only [authGMWNetHandle, authGMWHandleSync]
  rw [dite_eq_left hne, hval, hrsp, Option.isNone_none, Bool.and_self, ite_eq_left rfl, hch]
  dsimp only
  rw [ite_eq_right hsC, hready, hcom, Bool.and_self, ite_eq_left rfl]
  rw [authGMWRunSub_qMH_bind hsC, mh_stepInput_openLin_eq (sub 0) sk.sender mIds z
    (by cases ch <;> simp [mIds, mpGMWSyncCheckIds, MultiHComBank.allCommitted, hmData, hmMask])
    hsync.1]
  dsimp only
  rw [authGMWRunSub_qPair_bind hne hsC, authGMWUpdSub0_succ,
    hm_stepInput_openLin_eq (sub (findPair sk.sender sk.verifier hne).succ)
      (pairRoleOf sk.sender sk.verifier) pIds z
      (by cases ch <;> simp [pIds, mpGMWPairCheckIds, HComState.allCommitted, hpData, hpMask])
      hsync.2]
  dsimp only; rw [hmb, hloc]
  exact authGMWRunSub_pure _ _

private theorem runs_syncHonest_afterChal {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (sk : AuthGMWSyncKey 3) (hne : sk.sender ≠ sk.verifier) (maskBit ch bit : Bool)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C}
    (hwf : AuthGMWSubWF cap κ C sub) (hsC : sk.sender ∉ C) (hvC : sk.verifier ∉ C)
    (hval : sk.valid κ (cap κ) = true)
    (hready : authGMWSyncSlotReady (st.party sk.sender) sk.wire sk.kind = true)
    (hloc : authGMWSyncLocalBit (st.party sk.sender) sk.wire sk.verifier sk.kind = bit)
    (hrsp : st.pub.syncResponse sk = none) (hver : (st.party sk.verifier).syncVerified sk = false)
    (hmData : ((sub 0).bank sk.sender).bits
      (mpGMWMultiSlot 3 κ sk.wire (sk.kind.multiSlot sk.verifier)) = some bit)
    (hpData : ((sub (findPair sk.sender sk.verifier hne).succ).hcomAnd.hcom.bank
      (pairRoleOf sk.sender sk.verifier)).bits
        (mpGMWPairSlot κ sk.wire sk.kind.pairSlot) = some bit) :
    let e := findPair sk.sender sk.verifier hne
    let sRole := pairRoleOf sk.sender sk.verifier
    let mMask := mpGMWMultiSlot 3 κ sk.wire (.mask sk.verifier sk.kind sk.round)
    let mData := mpGMWMultiSlot 3 κ sk.wire (sk.kind.multiSlot sk.verifier)
    let pMask := mpGMWPairSlot κ sk.wire (.mask sk.kind sk.round)
    let pData := mpGMWPairSlot κ sk.wire sk.kind.pairSlot
    let mIds := mpGMWSyncCheckIds κ sk.wire sk.verifier sk.kind sk.round ch
    let pIds := mpGMWPairCheckIds κ sk.wire sk.kind sk.round ch
    let st1 := st.updParty sk.sender { st.party sk.sender with
      syncMaskCommitted := Function.update (st.party sk.sender).syncMaskCommitted sk true
      syncMaskBit := Function.update (st.party sk.sender).syncMaskBit sk maskBit }
    let sub3 := Function.update (Function.update sub 0 (mhUpdBank (sub 0) sk.sender fun bk =>
      { bk with
        bits := Function.update bk.bits mMask (some maskBit)
        comDelivered := Function.update
          (Function.update bk.comDelivered (mData, sk.verifier) true) (mMask, sk.verifier) true }))
      e.succ (hmUpdBank (sub e.succ) sRole fun bk =>
        { bk with
          bits := Function.update bk.bits pMask (some maskBit)
          comDelivered := Function.update (Function.update bk.comDelivered pData true) pMask true })
    AuthGMWRunsUnit cap κ C (authGMWUpdSyncCh st1 sk ch) sub3 (do
      let _ ← authGMWEnvN (.syncRespond sk false)
      let _ ← authGMWEnvMHBack (.deliverOpen sk.sender mIds sk.verifier)
      let _ ← authGMWEnvDelivPairOpen e sRole pIds
      let _ ← authGMWEnvN (.syncVerify sk)
      pure ()) fun st' sub' =>
      st'.party = Function.update st1.party sk.verifier { st.party sk.verifier with
        syncVerified := Function.update (st.party sk.verifier).syncVerified sk true } ∧
      (∀ sk', sk' ≠ sk → st'.pub.syncChallenge sk' = st.pub.syncChallenge sk') ∧
      (∀ sk', sk' ≠ sk → st'.pub.syncResponse sk' = st.pub.syncResponse sk') ∧
      SyncSubFrame sk hne sub sub' := by
  intro e sRole mMask mData pMask pData mIds pIds st1 sub3
  obtain ⟨_, _, hr, hk⟩ := syncKey_bounds hval
  have hmNe : mData ≠ mMask := syncData_ne_mask_multi hk hr
  have hpNe : pData ≠ pMask := syncData_ne_mask_pair hk hr
  have hready1 : authGMWSyncSlotReady ((authGMWUpdSyncCh st1 sk ch).party sk.sender)
      sk.wire sk.kind = true := by
    cases h : sk.kind <;> simpa [st1, authGMWUpdSyncCh, AuthGMWHybridState.updParty,
      authGMWSyncSlotReady, h] using hready
  have hloc1 : authGMWSyncLocalBit ((authGMWUpdSyncCh st1 sk ch).party sk.sender)
      sk.wire sk.verifier sk.kind = bit := by
    cases h : sk.kind <;> simpa [st1, authGMWUpdSyncCh, AuthGMWHybridState.updParty,
      authGMWSyncLocalBit, h] using hloc
  refine AuthGMWRunsUnit.step_pure (closeEval_syncRespond_honest sk hne maskBit ch bit hsC hval
    (by simp [st1, authGMWUpdSyncCh, AuthGMWHybridState.updParty, hrsp])
    (by simp [authGMWUpdSyncCh]) hready1
    (by simp [st1, authGMWUpdSyncCh, AuthGMWHybridState.updParty])
    (by simp [st1, authGMWUpdSyncCh, AuthGMWHybridState.updParty]) hloc1
    (by dsimp only [sub3]; rw [authGMWUpdSubPair_zero, authGMWUpdSub0_zero]
        simp [mhUpdBank, mData, hmNe, hmData])
    (by dsimp only [sub3]; rw [authGMWUpdSubPair_zero, authGMWUpdSub0_zero]
        simp [mhUpdBank, mMask])
    (by dsimp only [sub3]; rw [authGMWUpdSubPair_self]
        simp [hmUpdBank, e, sRole, pData, hpNe, hpData])
    (by dsimp only [sub3]; rw [authGMWUpdSubPair_self]; simp [hmUpdBank, e, sRole, pMask])) ?_
  have htail := runs_syncDelivOpenVerify sk hne maskBit ch bit hwf hvC hval
    (st := authGMWUpdSyncResp (authGMWUpdSyncCh st1 sk ch) sk (maskBit ^^ (ch && bit))) (st0 := st)
    (by simp [st1, authGMWUpdSyncResp, authGMWUpdSyncCh, AuthGMWHybridState.updParty, hne.symm,
      hver])
    (by simp [authGMWUpdSyncResp, authGMWUpdSyncCh])
    (by simp [authGMWUpdSyncResp, authGMWUpdSyncCh])
    (fun sk' hsk' => by simp [st1, authGMWUpdSyncResp, authGMWUpdSyncCh,
      AuthGMWHybridState.updParty, hsk'])
    (fun sk' hsk' => by simp [st1, authGMWUpdSyncResp, authGMWUpdSyncCh,
      AuthGMWHybridState.updParty, hsk'])
  convert htail using 1
  · funext j
    refine Fin.cases ?_ (fun e' => ?_) j
    · simp only [sub3, authGMWUpdSubPair_zero, authGMWUpdSub0_zero, mhUpdBank, Function.update_idem,
        Function.update_self]; rfl
    · by_cases he' : e' = e
      · subst he'
        simp only [sub3, e, sRole, authGMWUpdSubPair_self, hmUpdBank, Function.update_idem,
          Function.update_self]; rfl
      · simp only [sub3, e, authGMWUpdSubPair_ne _ he', authGMWUpdSub0_succ]
  · simp [st1, authGMWUpdSyncResp, authGMWUpdSyncCh, AuthGMWHybridState.updParty, hne.symm]

/-- Execute `authGMWEnvSyncHonest κ sk hne` when `sk.sender ∉ C` and `sk.verifier ∉ C`. -/
private theorem runs_authGMWSyncHonest {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (sk : AuthGMWSyncKey 3) (hne : sk.sender ≠ sk.verifier) (bit : Bool)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C}
    (hwf : AuthGMWSubWF cap κ C sub) (hsC : sk.sender ∉ C) (hvC : sk.verifier ∉ C)
    (hval : sk.valid κ (cap κ) = true)
    (hready : authGMWSyncSlotReady (st.party sk.sender) sk.wire sk.kind = true)
    (hnc : (st.party sk.sender).syncMaskCommitted sk = false)
    (hloc : authGMWSyncLocalBit (st.party sk.sender) sk.wire sk.verifier sk.kind = bit)
    (hch : st.pub.syncChallenge sk = none) (hrsp : st.pub.syncResponse sk = none)
    (hver : (st.party sk.verifier).syncVerified sk = false)
    (hmData : ((sub 0).bank sk.sender).bits
      (mpGMWMultiSlot 3 κ sk.wire (sk.kind.multiSlot sk.verifier)) = some bit)
    (hpData : ((sub (findPair sk.sender sk.verifier hne).succ).hcomAnd.hcom.bank
      (pairRoleOf sk.sender sk.verifier)).bits
        (mpGMWPairSlot κ sk.wire sk.kind.pairSlot) = some bit)
    (hmMask : ((sub 0).bank sk.sender).bits
      (mpGMWMultiSlot 3 κ sk.wire (.mask sk.verifier sk.kind sk.round)) = none)
    (hpMask : ((sub (findPair sk.sender sk.verifier hne).succ).hcomAnd.hcom.bank
      (pairRoleOf sk.sender sk.verifier)).bits
        (mpGMWPairSlot κ sk.wire (.mask sk.kind sk.round)) = none) :
    AuthGMWRunsUnit cap κ C st sub (authGMWEnvSyncHonest κ sk hne) fun st' sub' =>
      (∃ maskBit : Bool, st'.party = Function.update
        (Function.update st.party sk.sender { st.party sk.sender with
          syncMaskCommitted := Function.update (st.party sk.sender).syncMaskCommitted sk true
          syncMaskBit := Function.update (st.party sk.sender).syncMaskBit sk maskBit })
        sk.verifier { st.party sk.verifier with
          syncVerified := Function.update (st.party sk.verifier).syncVerified sk true }) ∧
      (∀ sk', sk' ≠ sk → st'.pub.syncChallenge sk' = st.pub.syncChallenge sk') ∧
      (∀ sk', sk' ≠ sk → st'.pub.syncResponse sk' = st.pub.syncResponse sk') ∧
      SyncSubFrame sk hne sub sub' := by
  unfold authGMWEnvSyncHonest
  refine AuthGMWRunsUnit.step_unifBool
    (closeEval_syncCommitMask_honest sk hne hwf hsC hval hready hnc hmMask hpMask) fun maskBit => ?_
  let st1 := st.updParty sk.sender { st.party sk.sender with
    syncMaskCommitted := Function.update (st.party sk.sender).syncMaskCommitted sk true
    syncMaskBit := Function.update (st.party sk.sender).syncMaskBit sk maskBit }
  change AuthGMWRunsUnit cap κ C st1 _ _ _
  exact runs_syncDelivAndChal sk hne maskBit bit hwf hvC hval
    (by simp [st1, AuthGMWHybridState.updParty, hch]) hmData hpData (fun ch => do
      let _ ← authGMWEnvN (.syncRespond sk false)
      let _ ← authGMWEnvMHBack (.deliverOpen sk.sender (mpGMWSyncCheckIds κ sk.wire sk.verifier
        sk.kind sk.round ch) sk.verifier)
      let _ ← authGMWEnvDelivPairOpen (findPair sk.sender sk.verifier hne)
        (pairRoleOf sk.sender sk.verifier) (mpGMWPairCheckIds κ sk.wire sk.kind sk.round ch)
      let _ ← authGMWEnvN (.syncVerify sk)
      pure ())
    fun ch => (runs_syncHonest_afterChal sk hne maskBit ch bit hwf hsC hvC hval hready hloc hrsp
      hver hmData hpData).mono fun _ _ ⟨hp', hch', hrsp', hfr'⟩ =>
      ⟨⟨maskBit, hp'⟩, hch', hrsp', hfr'⟩

/-- Run all `κ + 1` honest-sender sync rounds (`authGMWEnvSyncHonestAll`). -/
theorem runs_authGMWSyncHonestAll {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (s v : Fin 3) (hne : s ≠ v) (k : AuthGMWSyncKind) (w : ℕ) (bit : Bool)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C}
    (hwf : AuthGMWSubWF cap κ C sub) (hsC : s ∉ C) (hvC : v ∉ C)
    (hw : w < cap κ) (hk : k.inBounds κ)
    (hready : authGMWSyncSlotReady (st.party s) w k = true)
    (hloc : authGMWSyncLocalBit (st.party s) w v k = bit)
    (hnc : ∀ r < κ + 1, (st.party s).syncMaskCommitted ⟨s, v, k, w, r⟩ = false)
    (hch : ∀ r < κ + 1, st.pub.syncChallenge ⟨s, v, k, w, r⟩ = none)
    (hrsp : ∀ r < κ + 1, st.pub.syncResponse ⟨s, v, k, w, r⟩ = none)
    (hver : ∀ r < κ + 1, (st.party v).syncVerified ⟨s, v, k, w, r⟩ = false)
    (hmData : ((sub 0).bank s).bits (mpGMWMultiSlot 3 κ w (k.multiSlot v)) = some bit)
    (hpData : ((sub (findPair s v hne).succ).hcomAnd.hcom.bank (pairRoleOf s v)).bits
      (mpGMWPairSlot κ w k.pairSlot) = some bit)
    (hmMask : ∀ r < κ + 1,
      ((sub 0).bank s).bits (mpGMWMultiSlot 3 κ w (.mask v k r)) = none)
    (hpMask : ∀ r < κ + 1,
      ((sub (findPair s v hne).succ).hcomAnd.hcom.bank (pairRoleOf s v)).bits
        (mpGMWPairSlot κ w (.mask k r)) = none) :
    AuthGMWRunsUnit cap κ C st sub (authGMWEnvSyncHonestAll κ s v hne k w) fun st' sub' =>
      (∃ mb : AuthGMWSyncKey 3 → Bool, st'.party = Function.update
        (Function.update st.party s { st.party s with
          syncMaskCommitted := fun sk =>
            if sk.sender = s ∧ sk.verifier = v ∧ sk.kind = k ∧ sk.wire = w ∧ sk.round < κ + 1
            then true else (st.party s).syncMaskCommitted sk
          syncMaskBit := mb })
        v { st.party v with
          syncVerified := fun sk =>
            if sk.sender = s ∧ sk.verifier = v ∧ sk.kind = k ∧ sk.wire = w ∧ sk.round < κ + 1
            then true else (st.party v).syncVerified sk }) ∧
      (∀ sk, ¬(sk.sender = s ∧ sk.verifier = v ∧ sk.kind = k ∧ sk.wire = w ∧ sk.round < κ + 1) →
        st'.pub.syncChallenge sk = st.pub.syncChallenge sk ∧
        st'.pub.syncResponse sk = st.pub.syncResponse sk) ∧
      SyncAllSubFrame s v hne k w sub sub' :=
  runs_authGMWSyncLoop s v hne k w bit hwf hw hk hch hrsp hmData hpData hmMask hpMask
    (fun r => authGMWEnvSyncHonest κ ⟨s, v, k, w, r⟩ hne)
    (fun m st1 => ∃ mb : AuthGMWSyncKey 3 → Bool, st1.party = Function.update
      (Function.update st.party s { st.party s with
        syncMaskCommitted := fun sk =>
          if sk.sender = s ∧ sk.verifier = v ∧ sk.kind = k ∧ sk.wire = w ∧ sk.round < m
          then true else (st.party s).syncMaskCommitted sk
        syncMaskBit := mb })
      v { st.party v with
        syncVerified := fun sk =>
          if sk.sender = s ∧ sk.verifier = v ∧ sk.kind = k ∧ sk.wire = w ∧ sk.round < m
          then true else (st.party v).syncVerified sk })
    ⟨(st.party s).syncMaskBit, funext fun i => by
      by_cases hiv : i = v
      · simp [hiv]
      · by_cases his : i = s
        · simp [his, hne]
        · simp only [Function.update_of_ne hiv, Function.update_of_ne his]⟩
    fun m hmLt _ _ hwf1 hval ⟨mb, hp1⟩ hch1 hrsp1 hmD1 hpD1 hmM1 hpM1 =>
      (runs_authGMWSyncHonest ⟨s, v, k, w, m⟩ hne bit hwf1 hsC hvC hval
        (by cases h : k <;> simpa [hp1, hne, authGMWSyncSlotReady, h] using hready)
        (by simp [hp1, hne, hnc m hmLt])
        (by cases h : k <;> simpa [hp1, hne, authGMWSyncLocalBit, h] using hloc)
        hch1 hrsp1 (by simp [hp1, hver m hmLt]) hmD1 hpD1 hmM1 hpM1).mono
        fun _ _ ⟨⟨maskBit, hp2⟩, hch2, hrsp2, hfr2⟩ =>
          ⟨⟨Function.update mb ⟨s, v, k, w, m⟩ maskBit, by
            rw [hp2, hp1]
            funext i
            by_cases hiv : i = v
            · subst hiv
              simp only [Function.update_self]
              rw [syncRange_update_eq]
            · by_cases his : i = s
              · subst his
                simp only [Function.update_of_ne hne, Function.update_self]
                rw [syncRange_update_eq]
              · simp only [Function.update_of_ne hiv, Function.update_of_ne his]⟩,
            hch2, hrsp2, hfr2⟩

end Cslib.Crypto.Protocols.UC

end
