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

attribute [local simp] AuthGMWHybridState.updParty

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
  let st' := st.updParty i
    { st.party i with openVote := Function.update (st.party i).openVote (2, 0) true }
  refine AuthGMWRunsUnit.step_pure (r := none) (st' := st')
    ((closeEval_authGMWEnvP_honest (Finset.notMem_empty i) _ st sub).trans
      (by simp [AuthGMWPartyState.onInput, hw2, h.ab i, st']))
    (hk st'
    ⟨fun j => by by_cases hj : j = i <;> simp [st', hj, h.ab],
     fun j => by by_cases hj : j = i <;> simp [st', hj, h.zc],
     fun j => by by_cases hj : j = i <;> simp [st', hj, h.rdy],
     by fin_cases i <;> simp [st', h.sh0],
     fun j hj => by
       rcases Finset.mem_insert.mp hj with rfl | hm
       · simp [st']
       · by_cases hji : j = i <;> simp [st', hji, h.vote j hm],
     fun j => by by_cases hj : j = i <;> simp [st', hj, h.notSt],
     fun j => by by_cases hj : j = i <;> simp [st', hj, h.notSent],
     by fin_cases i <;> simp [st', h.notOp]⟩)

/-- State after `startOpen` and both `0 × 0` pad multiplications on `{0, 1}` and `{0, 2}`. -/
private structure OpenPadPost (z : Fin 3 → Bool) (u1 u2 : Bool)
    (st : AuthGMWHybridState 3) (sub : AuthGMWSubState 3 cap κ ∅) : Prop where
  wf : AuthGMWSubWF cap κ ∅ sub
  ab : ∀ i, (st.party i).aborted = false
  sh0 : (st.party 0).share 2 = z 0
  os : ∀ i, (st.party i).openStarted (2, 0) = true
  or : ∀ i, st.pub.openReady (i, 2, 0) = true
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
  or : ∀ i, st.pub.openReady (i, 2, 0) = true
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
    (Finset.notMem_empty 1) hw2 (by simp [hv.ab]) (by simp [hv.rdy]) (by simp [hv.zc])
    (by simp [hv.vote 1 (by decide)]) (by simp [hv.notSt])
    (by simp [h1_01, hmOpenReq, HComMulState.setMul, hpMul authGMWE01])) ?_
  let e10 := findPair (1 : Fin 3) 0 (by decide)
  let sl1 := openPeerSlot κ (pairSt sub1 e10) (pairRoleOf (1 : Fin 3) 0)
  let sub2 := Function.update sub1 e10.succ ((pairSt sub1 e10).setMul mId sl1)
  change AuthGMWRunsUnit cap κ ∅ _ sub2 _ _
  have hwf2 : AuthGMWSubWF cap κ ∅ sub2 := hwf1.setMul e10 mId sl1
  have h2_02 : pairSt sub2 authGMWE02 = pairSt sub1 authGMWE02 := by simp [sub2, e10]
  refine AuthGMWRunsUnit.step_pure (closeEval_startOpen_peer 2 0 (by decide) 2 hwf2
    (Finset.notMem_empty 2) hw2 (by simp [hv.ab]) (by simp [hv.rdy]) (by simp [hv.zc])
    (by simp [hv.vote 2 (by decide)]) (by simp [hv.notSt])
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
  exact hk _ sub3 ⟨hwf2.setMul e20 mId sl2,
    fun i => by fin_cases i <;> simp [hv.ab],
    by simp [hv.sh0],
    fun i => by fin_cases i <;> simp,
    fun i => by fin_cases i <;> simp,
    fun i => by fin_cases i <;> simp [hv.notSent],
    by simp [hv.notOp],
    fun r => hbk1 ▸ hzero authGMWE01 r, fun r => hbk2 ▸ hzero authGMWE02 r, hbk1 ▸ hp1, hbk2 ▸ hp2,
    fun r => hbk1 ▸ hpBits authGMWE01 r, fun r => hbk2 ▸ hpBits authGMWE02 r,
    by apply mulSlot_eq_req_both <;>
      simp [h3_01, sl1, openPeerSlot, e10, h1_01, hmOpenReq, HComMulState.setMul, mId,
        hpMul authGMWE01],
    by apply mulSlot_eq_req_both <;>
      simp [h3_02, sl2, openPeerSlot, e20, h2_02, h1_02, hmOpenReq, HComMulState.setMul, mId,
        hpMul authGMWE02]⟩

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
  have runPad (e : Fin (pairCount 3)) {s : AuthGMWSubState 3 cap κ ∅}
      (hwf : AuthGMWSubWF cap κ ∅ s)
      (hreq : (pairSt s e).mulSlots mId = { req := fun _ => some sp })
      (hz : ∀ r, ((pairSt s e).hcomAnd.hcom.bank r).bits mpGMWPairZero = some false)
      (hp : ∀ r, ((pairSt s e).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ 2 (.pad 0)) = none) :=
    runs_authGMWRunMul_honest (st := st) e mId sp false false hwf
      (mpGMWMulId_lt (mid := .pad 0) hw2 trivial)
      (by simp [hreq]) (by simp [hreq]) (by simp [hreq]) (by simp [hreq]) (by simp [hreq])
      (by simp [hreq]) (by simp [hreq]) (hz 0) (hz 1) (hp 0) (hp 1)
  refine AuthGMWRunsUnit.bind (runPad authGMWE01 h.wf h.req01 h.z01 h.pad01) ?_
  rintro _ _ ⟨rfl, u1, rfl⟩
  simp only [Bool.and_self, Bool.xor_false]
  have hwf1 := h.wf.mulDone authGMWE01 mId sp u1 u1
  refine AuthGMWRunsUnit.bind (runPad authGMWE02 hwf1 (by simp [mId, sp, h.req02])
    (fun r => by simpa [sp, mpGMWSpecPad] using h.z02 r)
    (fun r => by simpa [sp, mpGMWSpecPad] using h.pad02 r)) ?_
  rintro _ _ ⟨rfl, u2, rfl⟩
  simp only [Bool.and_self, Bool.xor_false]
  exact hk _ u1 u2 ⟨hwf1.mulDone authGMWE02 mId sp u2 u2, h.ab, h.sh0, h.os, h.or, h.notSent,
    h.notOp,
    by simp [HComMulState.setBankBit, HComMulState.setMul, sp, mpGMWSpecPad, mId, h.p1],
    by simp [HComMulState.setBankBit, HComMulState.setMul, sp, mpGMWSpecPad, mId, h.p2]⟩

private theorem runs_delivPairOpen1_wf (e : Fin (pairCount 3)) (ids : List ℕ)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (hwf : AuthGMWSubWF cap κ ∅ sub)
    (hsome : (((sub e.succ).hcomAnd.hcom.bank 1).opened ids).isSome = true)
    {k : Unit → ProbOracleComp AuthGMWExecSpec3 Unit}
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ ∅ → Prop}
    (hk : AuthGMWSubWF cap κ ∅ (Function.update sub e.succ (hmUpdBank (sub e.succ) 1 fun bk =>
        { bk with openDelivered := Function.update bk.openDelivered ids true })) →
      AuthGMWRunsUnit cap κ ∅ st (Function.update sub e.succ (hmUpdBank (sub e.succ) 1 fun bk =>
        { bk with openDelivered := Function.update bk.openDelivered ids true })) (k ()) P) :
    AuthGMWRunsUnit cap κ ∅ st sub (authGMWEnvDelivPairOpen e 1 ids >>= k) P :=
  AuthGMWRunsUnit.bind (runs_authGMWDelivPairOpen e 1 ids (hwf.pairNab e 1) hsome)
    fun _ _ ⟨hst, hsub⟩ => hst ▸ hsub ▸ hk (hwf.hmUpd e 1 _ (fun _ => rfl) (fun _ => rfl))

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
    (Finset.notMem_empty 1) hw2 (h.ab 1) (h.os 1) h.or (h.notSent 1)
    (by simp [h.e01.1]) (by simp [h.e01.2.1]) (by simp [h.e01.2.2.1]) (by simp [h.e01.2.2.2])) ?_
  refine AuthGMWRunsUnit.step_pure (closeEval_sendOpen 2 0 (by decide) 2 u2 u2 (z 2)
    (h.wf.hmUpd (findPair (1 : Fin 3) 0 (by decide)) (pairRoleOf (1 : Fin 3) 0) _
      (fun _ => by rfl) (fun _ => by rfl))
    (Finset.notMem_empty 2) hw2 (by simp [h.ab]) (by simp [h.os]) (fun k => by simp [h.or])
    (by simp [h.notSent])
    (by simp [h.e02.1]) (by simp [h.e02.2.1]) (by simp [h.e02.2.2.1]) (by simp [h.e02.2.2.2])) ?_
  refine runs_delivPairOpen1_wf authGMWE01 (mpGMWPairLinOpen κ 2 0)
    ((h.wf.hmUpd (findPair (1 : Fin 3) 0 (by decide)) (pairRoleOf (1 : Fin 3) 0) _
      (fun _ => by rfl) (fun _ => by rfl)).hmUpd
      (findPair (2 : Fin 3) 0 (by decide)) (pairRoleOf (2 : Fin 3) 0) _
      (fun _ => by rfl) (fun _ => by rfl))
    (by simp [hmUpdBank, Function.update_apply]) fun hwf3 =>
    runs_delivPairOpen1_wf authGMWE02 (mpGMWPairLinOpen κ 2 0) hwf3
      (by simp [hmUpdBank, Function.update_apply]) fun hwf4 =>
      AuthGMWRunsUnit.step_pure (closeEval_finalizeOpen 0 2 u1 u1 (z 1 ^^ u1) u2 u2 (z 2 ^^ u2)
        hwf4 (Finset.notMem_empty 0) hw2 (by simp [h.ab]) (by simp [h.os]) (by simp [h.notOp])
        (by simp [hmUpdBank, Function.update_apply, h.e01.1, h.e01.2.1])
        (by simp [hmUpdBank, Function.update_apply, h.e02.1, h.e02.2.1]))
        (AuthGMWRunsUnit.pure (by
          simp only [AuthGMWHybridState.updParty, Function.update_self,
            Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
            Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1), h.sh0, xor3]
          cases z 0 <;> cases z 1 <;> cases z 2 <;> cases u1 <;> cases u2 <;> rfl))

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
  refine eval_exec_of_authGMWRunsProb cap κ ∅ (authGMW3HonestEnv a b) z 1 ?_
  unfold authGMW3HonestEnv
  refine runs_envHonestInit _ 1 fun _ _ ⟨hb0, hf0⟩ =>
    runs_envHonestInput 0 0 a (by omega) hb0 (hf0 0) _ 1 fun _ _ ⟨x, hx, hwx1, hr01, hfr1⟩ =>
    runs_envHonestInput 1 1 b (by omega) (hfr1.base hb0) (hfr1.fresh 1 (by decide) (hf0 1)) _ 1
      fun _ _ ⟨y, hy, hwy2, hr12, hfr2⟩ =>
    runs_envHonestAnd hcap (hfr2.base (hfr1.base hb0)) (hfr2.shared 0 (.input 0) x (by decide) hwx1)
      hwy2 (fun i => (hfr2.ready i 0 (by decide)).trans (hr01 i)) hr12
      (hfr2.fresh 2 (by decide) (hfr1.fresh 2 (by decide) (hf0 2))) _ 1
        fun _ _ ⟨zs, hzs, hinv0⟩ =>
    runs_envHonestSacAll hcap hzs hinv0 _ 1 fun st4 sub4 hinv =>
    AuthGMWRunsProb.step_pure (closeEval_finalizeWire_and_honest 2 0 1 hinv.base.wf (by omega)
      (by omega) (by omega) hinv.base.aborted hinv.notReady2 hinv.w2.shareCommitted
      hinv.w2.wireCmd hinv.sacDone hinv.checks.sync (fun _ _ _ => hinv.checks.andVer _ _)
      (fun _ _ _ => hinv.checks.crossDel _ _) (fun _ _ _ => hinv.checks.crossOp _ _)
      hinv.checks.linDel hinv.checks.linOp)
      (runs_envHonestOpen (st := stR 2 st4) (by omega)
        ⟨hinv.base.wf, hinv.base.aborted, hinv.base.zeroCommitted, hinv.base.zeroSlot⟩
        ⟨hinv.w2.wireCmd, hinv.w2.started, hinv.w2.shareCommitted, hinv.w2.share, hinv.w2.mhShare,
          hinv.w2.pShare⟩
        (fun i => by simp [stR])
        ⟨hinv.openFresh.openVote, hinv.openFresh.openStarted, hinv.openFresh.openSent,
          hinv.openFresh.opened, hinv.openFresh.pBits, hinv.openFresh.pMul⟩ _ 1 fun st6 sub6 hop =>
      AuthGMWRunsProb.step_pure (st' := st6) (sub' := sub6) (r := some (.opened (a && b)))
        ((closeEval_authGMWEnvP_honest (Finset.notMem_empty 0) (.queryOpen 2) st6 sub6).trans
          (by simp [AuthGMWPartyState.onInput, show 2 < cap κ by omega, hop, hzs, hx, hy,
            AuthGMWHybridState.updParty]))
        (by
          simpa using AuthGMWRunsProb.pure_eq (cap := cap) (κ := κ) (C := ∅) (st := st6)
            (sub := sub6) true))

end Cslib.Crypto.Protocols.UC

end
