/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWHonestDefs
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWHonestAnd
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWHonestInput
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWHonestSac
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSyncExec

/-!
# End-to-End Honest Completeness Witness for `authGMWProtocol 3 cap`

Proves that the all-honest (`C = ∅`) three-party environment `authGMW3HonestEnv a b` (defined in
`AuthGMWHonestDefs.lean`) commits party `0`'s input `a` on wire `0` and party `1`'s input `b` on
wire `1`, evaluates wire `2 = .gate (.and 0 1)` through all pairwise `fHComMul` multiplications,
cross-functionality sync checks, and `κ + 1` sacrificing multiplication-check rounds, finalizes
wire `2`, opens wire `2` to party `0` via `0 × 0` pads, and outputs `true` (meaning party `0`'s
`queryOpen 2` returns `some (.opened (a && b))`) with probability `1` for every `cap`, `κ` with
`3 ≤ cap κ`, `a b : Bool`, and auxiliary input `z : List Bool`.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_authGMW3HonestEnv`: end-to-end `UC.exec` completeness
  theorem for `authGMWProtocol 3 cap` at `C = ∅`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–707).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability
open scoped ENNReal

section Open

variable {cap : ℕ → ℕ} {κ : ℕ}

/-- Accumulating invariant for `openTo 2 0` across parties `0, 1, 2`. -/
private structure OpenVoteAcc (z : Fin 3 → Bool) (S : Finset (Fin 3))
    (st : AuthGMWHybridState 3) : Prop where
  ab : ∀ i, (st.party i).aborted = false
  zc : ∀ i, (st.party i).zeroCommitted = true
  rdy : ∀ i, (st.party i).ready 2 = true
  sh0 : (st.party 0).share 2 = z 0
  vote : ∀ i ∈ S, (st.party i).openVote (2, 0) = true
  notSt : ∀ i, (st.party i).openStarted (2, 0) = false
  notSent : ∀ i, (st.party i).openSent (2, 0) = false
  notOp : (st.party 0).opened 2 = none

private theorem step_openTo {z : Fin 3 → Bool} (hw2 : 2 < cap κ) {S : Finset (Fin 3)} (i : Fin 3)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅} (h : OpenVoteAcc z S st)
    {k : ProbOracleComp AuthGMWExecSpec3 Unit}
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ ∅ → Prop}
    (hk : ∀ st', OpenVoteAcc z (insert i S) st' → AuthGMWRunsUnit cap κ ∅ st' sub k P) :
    AuthGMWRunsUnit cap κ ∅ st sub (authGMWEnvP i (.openTo 2 0) >>= fun _ => k) P := by
  let p' := { st.party i with openVote := Function.update (st.party i).openVote (2, 0) true }
  have hstep : Machine.closeEval (((AuthGMWR3 cap κ ∅).handle (.inl (i, .openTo 2 0))).run
      (authGMWMkSt st sub)) = PMF.pure (none, authGMWMkSt (st.updParty i p') sub) := by
    refine (closeEval_authGMWEnvP_honest (Finset.notMem_empty i) _ st sub).trans ?_
    simp [AuthGMWPartyState.onInput, hw2, p']
  refine AuthGMWRunsUnit.step_pure hstep (hk _ ?_)
  refine ⟨fun j => by by_cases hj : j = i <;> simp [AuthGMWHybridState.updParty, hj, p', h.ab],
    fun j => by by_cases hj : j = i <;> simp [AuthGMWHybridState.updParty, hj, p', h.zc],
    fun j => by by_cases hj : j = i <;> simp [AuthGMWHybridState.updParty, hj, p', h.rdy],
    by
      by_cases hj : i = 0
      · subst hj
        simp [AuthGMWHybridState.updParty, p', h.sh0]
      · simp [AuthGMWHybridState.updParty, Ne.symm hj, h.sh0],
    fun j hj => ?_,
    fun j => by by_cases hj : j = i <;> simp [AuthGMWHybridState.updParty, hj, p', h.notSt],
    fun j => by by_cases hj : j = i <;> simp [AuthGMWHybridState.updParty, hj, p', h.notSent],
    by
      by_cases hj : i = 0
      · subst hj
        simp [AuthGMWHybridState.updParty, p', h.notOp]
      · simp [AuthGMWHybridState.updParty, Ne.symm hj, h.notOp]⟩
  rcases Finset.mem_insert.mp hj with rfl | hm
  · simp [AuthGMWHybridState.updParty, p']
  · by_cases hji : j = i <;> simp [AuthGMWHybridState.updParty, hji, p', h.vote j hm]

/-- State after `startOpen` and both `0 × 0` pad multiplications on `{0, 1}` and `{0, 2}`. -/
private structure OpenPadPost (z : Fin 3 → Bool) (u1 u2 : Bool)
    (st : AuthGMWHybridState 3) (sub : AuthGMWSubState 3 cap κ ∅) : Prop where
  wf : AuthGMWSubWF cap κ ∅ sub
  ab : ∀ i, (st.party i).aborted = false
  sh0 : (st.party 0).share 2 = z 0
  os : ∀ i, (st.party i).openStarted (2, 0) = true
  notSent : ∀ i, (st.party i).openSent (2, 0) = false
  notOp : (st.party 0).opened 2 = none
  e01 : ((pairSt sub authGMWE01).mulSlots (mpGMWMulId κ 2 (.pad 0))).delivered = (fun _ => true) ∧
    ((pairSt sub authGMWE01).mulSlots (mpGMWMulId κ 2 (.pad 0))).shares = some (u1, u1) ∧
    ((pairSt sub authGMWE01).hcomAnd.hcom.bank 1).bits (mpGMWPairSlot κ 2 .share) = some (z 1) ∧
    ((pairSt sub authGMWE01).hcomAnd.hcom.bank 1).bits (mpGMWPairSlot κ 2 (.pad 0)) = some u1
  e02 : ((pairSt sub authGMWE02).mulSlots (mpGMWMulId κ 2 (.pad 0))).delivered = (fun _ => true) ∧
    ((pairSt sub authGMWE02).mulSlots (mpGMWMulId κ 2 (.pad 0))).shares = some (u2, u2) ∧
    ((pairSt sub authGMWE02).hcomAnd.hcom.bank 1).bits (mpGMWPairSlot κ 2 .share) = some (z 2) ∧
    ((pairSt sub authGMWE02).hcomAnd.hcom.bank 1).bits (mpGMWPairSlot κ 2 (.pad 0)) = some u2

/-- State after `startOpen` for all three parties, before the two `0 × 0` pad multiplications. -/
private structure OpenStartPost (z : Fin 3 → Bool)
    (st : AuthGMWHybridState 3) (sub : AuthGMWSubState 3 cap κ ∅) : Prop where
  wf : AuthGMWSubWF cap κ ∅ sub
  ab : ∀ i, (st.party i).aborted = false
  sh0 : (st.party 0).share 2 = z 0
  os : ∀ i, (st.party i).openStarted (2, 0) = true
  notSent : ∀ i, (st.party i).openSent (2, 0) = false
  notOp : (st.party 0).opened 2 = none
  z01 : ∀ r, ((pairSt sub authGMWE01).hcomAnd.hcom.bank r).bits mpGMWPairZero = some false
  z02 : ∀ r, ((pairSt sub authGMWE02).hcomAnd.hcom.bank r).bits mpGMWPairZero = some false
  p1 : ((pairSt sub authGMWE01).hcomAnd.hcom.bank 1).bits (mpGMWPairSlot κ 2 .share) = some (z 1)
  p2 : ((pairSt sub authGMWE02).hcomAnd.hcom.bank 1).bits (mpGMWPairSlot κ 2 .share) = some (z 2)
  pad01 : ∀ r, ((pairSt sub authGMWE01).hcomAnd.hcom.bank r).bits
    (mpGMWPairSlot κ 2 (.pad 0)) = none
  pad02 : ∀ r, ((pairSt sub authGMWE02).hcomAnd.hcom.bank r).bits
    (mpGMWPairSlot κ 2 (.pad 0)) = none
  req01 : (pairSt sub authGMWE01).mulSlots (mpGMWMulId κ 2 (.pad 0)) =
    { req := fun _ => some (mpGMWSpecPad κ 2 0) }
  req02 : (pairSt sub authGMWE02).mulSlots (mpGMWMulId κ 2 (.pad 0)) =
    { req := fun _ => some (mpGMWSpecPad κ 2 0) }

private def hmOpenReq (κ : ℕ) (_ : Fin 3) (hm : HComMulState) (r : Fin 2) : HComMulState :=
  hm.setMul (mpGMWMulId κ 2 (.pad r)) { hm.mulSlots (mpGMWMulId κ 2 (.pad r)) with
    req := Function.update (hm.mulSlots (mpGMWMulId κ 2 (.pad r))).req r
      (some (mpGMWSpecPad κ 2 r)) }

private def openPeerSlot (κ : ℕ) (hm : HComMulState) (r : Fin 2) : MulSlot :=
  { hm.mulSlots (mpGMWMulId κ 2 (.pad 0)) with
    req := Function.update (hm.mulSlots (mpGMWMulId κ 2 (.pad 0))).req r
      (some (mpGMWSpecPad κ 2 0)) }

private theorem runs_openStart3_bind {z : Fin 3 → Bool} (hw2 : 2 < cap κ)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (hwf : AuthGMWSubWF cap κ ∅ sub)
    (hzero : ∀ e r, ((pairSt sub e).hcomAnd.hcom.bank r).bits mpGMWPairZero = some false)
    (hp1 : ((pairSt sub authGMWE01).hcomAnd.hcom.bank 1).bits (mpGMWPairSlot κ 2 .share) =
      some (z 1))
    (hp2 : ((pairSt sub authGMWE02).hcomAnd.hcom.bank 1).bits (mpGMWPairSlot κ 2 .share) =
      some (z 2))
    (hpBits : ∀ e r, ((pairSt sub e).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ 2 (.pad 0)) = none)
    (hpMul : ∀ e, (pairSt sub e).mulSlots (mpGMWMulId κ 2 (.pad 0)) = {})
    (hv : OpenVoteAcc z {2, 1, 0} st)
    {k : ProbOracleComp AuthGMWExecSpec3 Unit}
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ ∅ → Prop}
    (hk : ∀ st' sub', OpenStartPost z st' sub' → AuthGMWRunsUnit cap κ ∅ st' sub' k P) :
    AuthGMWRunsUnit cap κ ∅ st sub
      (authGMWEnvN (.startOpen 0 2 0) >>= fun _ =>
       authGMWEnvN (.startOpen 1 2 0) >>= fun _ =>
       authGMWEnvN (.startOpen 2 2 0) >>= fun _ => k) P := by
  let mId := mpGMWMulId κ 2 (.pad 0)
  refine AuthGMWRunsUnit.step_pure (closeEval_startOpen_recv 0 2 hwf (Finset.notMem_empty 0) hw2
    (hv.ab 0) (hv.rdy 0) (hv.zc 0) (hv.vote 0 (by decide)) (hv.notSt 0)
    (by simp [hpMul authGMWE01]) (by simp [hpMul authGMWE02])) ?_
  let sub1 := updPeers sub 0 (hmOpenReq κ)
  change AuthGMWRunsUnit cap κ ∅ _ sub1 _ _
  have hwf1 : AuthGMWSubWF cap κ ∅ sub1 :=
    hwf.updPeers 0 (hmOpenReq κ) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)
  have h1_01 : pairSt sub1 authGMWE01 = hmOpenReq κ 1 (pairSt sub authGMWE01) 0 := by
    simpa [sub1] using pairSt_updPeers_self sub (by decide : (0 : Fin 3) ≠ 1) (hmOpenReq κ)
  have h1_02 : pairSt sub1 authGMWE02 = hmOpenReq κ 2 (pairSt sub authGMWE02) 0 := by
    simpa [sub1] using pairSt_updPeers_self sub (by decide : (0 : Fin 3) ≠ 2) (hmOpenReq κ)
  refine AuthGMWRunsUnit.step_pure (closeEval_startOpen_peer 1 0 (by decide) 2 hwf1
    (Finset.notMem_empty 1) hw2 (by simp [AuthGMWHybridState.updParty, hv.ab 1])
    (by simp [AuthGMWHybridState.updParty, hv.rdy 1])
    (by simp [AuthGMWHybridState.updParty, hv.zc 1])
    (by simp [AuthGMWHybridState.updParty, hv.vote 1 (by decide)])
    (by simp [AuthGMWHybridState.updParty, hv.notSt 1])
    (by simp [h1_01, hmOpenReq, HComMulState.setMul, hpMul authGMWE01])) ?_
  let e10 := findPair (1 : Fin 3) 0 (by decide)
  let sl1 := openPeerSlot κ (pairSt sub1 e10) (pairRoleOf (1 : Fin 3) 0)
  let sub2 := Function.update sub1 e10.succ ((pairSt sub1 e10).setMul mId sl1)
  change AuthGMWRunsUnit cap κ ∅ _ sub2 _ _
  have hwf2 : AuthGMWSubWF cap κ ∅ sub2 := hwf1.setMul e10 mId sl1
  have h2_02 : pairSt sub2 authGMWE02 = pairSt sub1 authGMWE02 := by simp [sub2, e10]
  refine AuthGMWRunsUnit.step_pure (closeEval_startOpen_peer 2 0 (by decide) 2 hwf2
    (Finset.notMem_empty 2) hw2 (by simp [AuthGMWHybridState.updParty, hv.ab 2])
    (by simp [AuthGMWHybridState.updParty, hv.rdy 2])
    (by simp [AuthGMWHybridState.updParty, hv.zc 2])
    (by simp [AuthGMWHybridState.updParty, hv.vote 2 (by decide)])
    (by simp [AuthGMWHybridState.updParty, hv.notSt 2])
    (by simp [h2_02, h1_02, hmOpenReq, HComMulState.setMul, hpMul authGMWE02])) ?_
  let e20 := findPair (2 : Fin 3) 0 (by decide)
  let sl2 := openPeerSlot κ (pairSt sub2 e20) (pairRoleOf (2 : Fin 3) 0)
  let sub3 := Function.update sub2 e20.succ ((pairSt sub2 e20).setMul mId sl2)
  have h3_01 : pairSt sub3 authGMWE01 = (pairSt sub1 authGMWE01).setMul mId sl1 := by
    simp [sub3, e20, sub2, e10, Function.update_apply]
  have h3_02 : pairSt sub3 authGMWE02 = (pairSt sub1 authGMWE02).setMul mId sl2 := by
    simp [sub3, e20, h2_02, Function.update_apply]
  have hbk1 : (pairSt sub3 authGMWE01).hcomAnd = (pairSt sub authGMWE01).hcomAnd := by
    simp [h3_01, h1_01, hmOpenReq, HComMulState.setMul]
  have hbk2 : (pairSt sub3 authGMWE02).hcomAnd = (pairSt sub authGMWE02).hcomAnd := by
    simp [h3_02, h1_02, hmOpenReq, HComMulState.setMul]
  refine hk _ sub3 ⟨hwf2.setMul e20 mId sl2,
    fun i => by fin_cases i <;> simp [AuthGMWHybridState.updParty, hv.ab],
    by simp [AuthGMWHybridState.updParty, hv.sh0],
    fun i => by fin_cases i <;> simp [AuthGMWHybridState.updParty],
    fun i => by fin_cases i <;> simp [AuthGMWHybridState.updParty, hv.notSent],
    by simp [AuthGMWHybridState.updParty, hv.notOp],
    fun r => hbk1 ▸ hzero authGMWE01 r, fun r => hbk2 ▸ hzero authGMWE02 r,
    hbk1 ▸ hp1, hbk2 ▸ hp2,
    fun r => hbk1 ▸ hpBits authGMWE01 r, fun r => hbk2 ▸ hpBits authGMWE02 r, ?_, ?_⟩
  · apply mulSlot_eq_req_both <;>
      simp [h3_01, sl1, openPeerSlot, e10, h1_01, hmOpenReq, HComMulState.setMul, mId,
        hpMul authGMWE01]
  · apply mulSlot_eq_req_both <;>
      simp [h3_02, sl2, openPeerSlot, e20, h2_02, h1_02, hmOpenReq, HComMulState.setMul, mId,
        hpMul authGMWE02]

private theorem runs_openPad2_bind {z : Fin 3 → Bool} (hw2 : 2 < cap κ)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (h : OpenStartPost z st sub)
    {k : ProbOracleComp AuthGMWExecSpec3 Unit}
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ ∅ → Prop}
    (hk : ∀ sub' u1 u2, OpenPadPost z u1 u2 st sub' → AuthGMWRunsUnit cap κ ∅ st sub' k P) :
    AuthGMWRunsUnit cap κ ∅ st sub
      (authGMWEnvRunMul authGMWE01 (mpGMWMulId κ 2 (.pad 0)) >>= fun _ =>
       authGMWEnvRunMul authGMWE02 (mpGMWMulId κ 2 (.pad 0)) >>= fun _ => k) P := by
  let mId := mpGMWMulId κ 2 (.pad 0)
  let sp := mpGMWSpecPad κ 2 0
  have hmLt : mId < authGMWPairCap cap κ := mpGMWMulId_lt (mid := .pad 0) hw2 trivial
  refine AuthGMWRunsUnit.bind (runs_authGMWRunMul_honest authGMWE01 mId sp false false h.wf hmLt
    (by simp [mId, sp, h.req01]) (by simp [mId, sp, h.req01])
    (by simp [mId, h.req01]) (by simp [mId, h.req01]) (by simp [mId, h.req01])
    (by simp [mId, h.req01]) (by simp [mId, h.req01])
    (h.z01 0) (h.z01 1) (h.pad01 0) (h.pad01 1)) ?_
  rintro st' _ ⟨hst, u1, rfl⟩
  subst st'
  simp only [Bool.and_self, Bool.xor_false]
  have hwf1 := h.wf.mulDone authGMWE01 mId sp u1 u1
  refine AuthGMWRunsUnit.bind (runs_authGMWRunMul_honest authGMWE02 mId sp false false hwf1 hmLt
    (by simp [mId, sp, h.req02]) (by simp [mId, sp, h.req02])
    (by simp [mId, h.req02]) (by simp [mId, h.req02]) (by simp [mId, h.req02])
    (by simp [mId, h.req02]) (by simp [mId, h.req02])
    (by simpa [sp, mpGMWSpecPad] using h.z02 0) (by simpa [sp, mpGMWSpecPad] using h.z02 1)
    (by simpa [sp, mpGMWSpecPad] using h.pad02 0) (by simpa [sp, mpGMWSpecPad] using h.pad02 1)) ?_
  rintro st' _ ⟨hst, u2, rfl⟩
  subst st'
  simp only [Bool.and_self, Bool.xor_false]
  refine hk _ u1 u2 ⟨hwf1.mulDone authGMWE02 mId sp u2 u2,
    h.ab, h.sh0, h.os, h.notSent, h.notOp, ?_, ?_⟩
  · simp [HComMulState.setBankBit, HComMulState.setMul, sp, mpGMWSpecPad, mId, h.p1]
  · simp [HComMulState.setBankBit, HComMulState.setMul, sp, mpGMWSpecPad, mId, h.p2]

private theorem runs_openFinish {z : Fin 3 → Bool} {u1 u2 : Bool} (hw2 : 2 < cap κ)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (h : OpenPadPost z u1 u2 st sub) :
    AuthGMWRunsUnit cap κ ∅ st sub (do
      let _ ← authGMWEnvN (.sendOpen 1 2 0)
      let _ ← authGMWEnvN (.sendOpen 2 2 0)
      let _ ← authGMWEnvDelivPairOpen authGMWE01 1 (mpGMWPairLinOpen κ 2 0)
      let _ ← authGMWEnvDelivPairOpen authGMWE02 1 (mpGMWPairLinOpen κ 2 0)
      let _ ← authGMWEnvN (.finalizeOpen 2 0)
      pure ()) fun st' _ => (st'.party 0).opened 2 = some (xor3 z) := by
  refine AuthGMWRunsUnit.step_pure (closeEval_sendOpen 1 0 (by decide) 2 u1 u1 (z 1) h.wf
    (Finset.notMem_empty 1) hw2 (h.ab 1) (fun k _ => h.os k) (h.notSent 1)
    (by simp [h.e01.1]) (by simp [h.e01.2.1]) (by simp [h.e01.2.2.1]) (by simp [h.e01.2.2.2])) ?_
  have hwf1 := h.wf.hmUpd (findPair (1 : Fin 3) 0 (by decide)) (pairRoleOf (1 : Fin 3) 0)
    (fun bk => { bk with
      opened := Function.update bk.opened (mpGMWPairLinOpen κ 2 (pairRoleOf (0 : Fin 3) 1))
        (some (z 1 ^^ if pairRoleOf (1 : Fin 3) 0 = 0 then u1 else u1)) })
    (fun _ => rfl) (fun _ => rfl)
  refine AuthGMWRunsUnit.step_pure (closeEval_sendOpen 2 0 (by decide) 2 u2 u2 (z 2) hwf1
    (Finset.notMem_empty 2) hw2 (by simp [AuthGMWHybridState.updParty, h.ab 2])
    (fun k _ => by by_cases hk : k = 1 <;> simp [AuthGMWHybridState.updParty, hk, h.os])
    (by simp [AuthGMWHybridState.updParty, h.notSent 2])
    (by simp [h.e02.1]) (by simp [h.e02.2.1]) (by simp [h.e02.2.2.1]) (by simp [h.e02.2.2.2])) ?_
  have hwf2 := hwf1.hmUpd (findPair (2 : Fin 3) 0 (by decide)) (pairRoleOf (2 : Fin 3) 0)
    (fun bk => { bk with
      opened := Function.update bk.opened (mpGMWPairLinOpen κ 2 (pairRoleOf (0 : Fin 3) 2))
        (some (z 2 ^^ if pairRoleOf (2 : Fin 3) 0 = 0 then u2 else u2)) })
    (fun _ => rfl) (fun _ => rfl)
  refine AuthGMWRunsUnit.bind (runs_authGMWDelivPairOpen authGMWE01 1 (mpGMWPairLinOpen κ 2 0)
    (hwf2.pairNab authGMWE01 1) (by simp [hmUpdBank, Function.update_apply])) ?_
  rintro _ _ ⟨rfl, rfl⟩
  have hwf3 := hwf2.hmUpd authGMWE01 1
    (fun bk => { bk with
      openDelivered := Function.update bk.openDelivered (mpGMWPairLinOpen κ 2 0) true })
    (fun _ => rfl) (fun _ => rfl)
  refine AuthGMWRunsUnit.bind (runs_authGMWDelivPairOpen authGMWE02 1 (mpGMWPairLinOpen κ 2 0)
    (hwf3.pairNab authGMWE02 1) (by simp [hmUpdBank, Function.update_apply])) ?_
  rintro _ _ ⟨rfl, rfl⟩
  have hwf4 := hwf3.hmUpd authGMWE02 1
    (fun bk => { bk with
      openDelivered := Function.update bk.openDelivered (mpGMWPairLinOpen κ 2 0) true })
    (fun _ => rfl) (fun _ => rfl)
  refine AuthGMWRunsUnit.step_pure (closeEval_finalizeOpen 0 2 u1 u1 (z 1 ^^ u1) u2 u2 (z 2 ^^ u2)
    hwf4 (Finset.notMem_empty 0) hw2 (by simp [AuthGMWHybridState.updParty, h.ab 0])
    (by simp [AuthGMWHybridState.updParty, h.os 0])
    (by simp [AuthGMWHybridState.updParty, h.notOp])
    (by simp [hmUpdBank, Function.update_apply, h.e01.1, h.e01.2.1])
    (by simp [hmUpdBank, Function.update_apply, h.e02.1, h.e02.2.1])) ?_
  refine AuthGMWRunsUnit.pure ?_
  simp only [AuthGMWHybridState.updParty, Function.update_self, Function.update_of_ne
    (by decide : (0 : Fin 3) ≠ 2), Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
    h.sh0, ite_self, Option.some.injEq, xor3]
  cases z 0 <;> cases z 1 <;> cases z 2 <;> cases u1 <;> cases u2 <;> rfl

private theorem runs_envHonestOpen {z : Fin 3 → Bool} (hw2 : 2 < cap κ)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (hb : HonestBase st sub) (hw : WireShared 2 (.gate (.and 0 1)) z st sub)
    (hrdy : ∀ i, (st.party i).ready 2 = true) (ho : OpenFresh st sub) :
    AuthGMWRunsUnit cap κ ∅ st sub (envHonestOpen κ) fun st' _ =>
      (st'.party 0).opened 2 = some (xor3 z) := by
  unfold envHonestOpen
  have hv0 : OpenVoteAcc z ∅ st :=
    ⟨hb.aborted, hb.zeroCommitted, hrdy, hw.share 0,
      fun _ hm => absurd hm (Finset.notMem_empty _),
      fun i => ho.openStarted i 0, fun i => ho.openSent i 0, ho.opened 0⟩
  refine step_openTo hw2 0 hv0 fun _ hv1 => ?_
  refine step_openTo hw2 1 hv1 fun _ hv2 => ?_
  refine step_openTo hw2 2 hv2 fun st3 hv3 => ?_
  exact runs_openStart3_bind hw2 hb.wf hb.zeroSlot
    (by simpa using hw.pShare 1 0 (by decide)) (by simpa using hw.pShare 2 0 (by decide))
    (fun e r => ho.pBits e r 0) (fun e => ho.pMul e 0) hv3
    fun _ _ hs => runs_openPad2_bind hw2 hs fun _ _ _ hp => runs_openFinish hw2 hp

end Open

/-- End-to-end honest completeness of `authGMWProtocol 3 cap` at `C = ∅`: for every capacity
schedule `cap` and security parameter `κ` with `3 ≤ cap κ`, input bits `a, b : Bool`, and
auxiliary input `z : List Bool`, `authGMW3HonestEnv a b` evaluates `a && b` on wire `2`, opens it
to party `0`, and returns `true` with probability `1`. -/
theorem eval_exec_authGMW3HonestEnv (cap : ℕ → ℕ) (κ : ℕ) (hcap : 3 ≤ cap κ) (a b : Bool)
    (z : List Bool) :
    (exec (authGMWProtocol 3 cap) (dummyAdversary 3 _ _) ∅ (authGMW3HonestEnv a b) κ z).eval true =
      1 := by
  have hw0 : 0 < cap κ := by omega
  have hw1 : 1 < cap κ := by omega
  have hw2 : 2 < cap κ := by omega
  refine eval_exec_of_authGMWRunsProb cap κ ∅ (authGMW3HonestEnv a b) z 1 ?_
  unfold authGMW3HonestEnv
  refine runs_envHonestInit _ 1 fun st0 sub0 ⟨hb0, hf0⟩ => ?_
  refine runs_envHonestInput 0 0 a hw0 hb0 (hf0 0) _ 1
    fun st1 sub1 ⟨x, hx, hwx1, hr01, hfr1⟩ => ?_
  have hb1 := hfr1.base hb0
  refine runs_envHonestInput 1 1 b hw1 hb1 (hfr1.fresh 1 (by decide) (hf0 1)) _ 1
    fun st2 sub2 ⟨y, hy, hwy2, hr12, hfr2⟩ => ?_
  have hb2 := hfr2.base hb1
  have hwx2 := hfr2.shared 0 (.input 0) x (by decide) hwx1
  have hr02 : ∀ i, (st2.party i).ready 0 = true :=
    fun i => (hfr2.ready i 0 (by decide)).trans (hr01 i)
  have hf2 := hfr2.fresh 2 (by decide) (hfr1.fresh 2 (by decide) (hf0 2))
  refine runs_envHonestAnd hcap hb2 hwx2 hwy2 hr02 hr12 hf2 _ 1
    fun st3 sub3 ⟨zs, hzs, hinv0⟩ => ?_
  refine runs_envHonestSacAll hcap hzs hinv0 _ 1 fun st4 sub4 hinv => ?_
  refine AuthGMWRunsProb.step_pure (closeEval_finalizeWire_and_honest 2 0 1 hinv.base.wf
    hw2 hw0 hw1 hinv.base.aborted hinv.notReady2 hinv.w2.shareCommitted hinv.w2.wireCmd
    hinv.sacDone hinv.checks.sync (fun _ _ _ => hinv.checks.andVer _ _)
    (fun _ _ _ => hinv.checks.crossDel _ _) (fun _ _ _ => hinv.checks.crossOp _ _)
    hinv.checks.linDel hinv.checks.linOp) ?_
  have hb5 : HonestBase (stR 2 st4) sub4 :=
    ⟨hinv.base.wf, hinv.base.aborted, hinv.base.zeroCommitted, hinv.base.zeroSlot⟩
  have hw5 : WireShared 2 (.gate (.and 0 1)) zs (stR 2 st4) sub4 :=
    ⟨hinv.w2.wireCmd, hinv.w2.started, hinv.w2.shareCommitted, hinv.w2.share,
      hinv.w2.mhShare, hinv.w2.pShare⟩
  have ho5 : OpenFresh (stR 2 st4) sub4 :=
    ⟨hinv.openFresh.openVote, hinv.openFresh.openStarted, hinv.openFresh.openSent,
      hinv.openFresh.opened, hinv.openFresh.pBits, hinv.openFresh.pMul⟩
  refine runs_envHonestOpen hw2 hb5 hw5 (fun i => by simp [stR]) ho5 _ 1
    fun st6 sub6 hop => ?_
  have hq : Machine.closeEval (((AuthGMWR3 cap κ ∅).handle (.inl (0, .queryOpen 2))).run
      (authGMWMkSt st6 sub6)) =
      PMF.pure (some (.opened (a && b)), authGMWMkSt st6 sub6) := by
    refine (closeEval_authGMWEnvP_honest (Finset.notMem_empty 0) (.queryOpen 2) st6 sub6).trans ?_
    have hval : xor3 zs = (a && b) := by rw [hzs, hx, hy]
    simp [AuthGMWPartyState.onInput, hw2, hop, hval, AuthGMWHybridState.updParty]
  refine AuthGMWRunsProb.step_pure hq ?_
  simpa using AuthGMWRunsProb.pure_eq (cap := cap) (κ := κ) (C := ∅) (st := st6) (sub := sub6) true

end Cslib.Crypto.Protocols.UC

end
