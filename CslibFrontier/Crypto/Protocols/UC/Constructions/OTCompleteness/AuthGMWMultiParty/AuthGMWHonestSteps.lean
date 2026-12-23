/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWHonestDefs
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSyncExec

/-!
# Honest Three-Party Environment Step Laws for `authGMWProtocol 3 cap`

Provides explicit post-state delivery runners (`runs_envHonestDelivCom6`,
`runs_envHonestDelivOpen6`, `runs_envHonestDelivPairOpen6`, `runs_envHonestDelivAnd6`), all-honest
(`C = ∅`) `finalizeWire` step laws (`closeEval_finalizeWire_input_honest`,
`closeEval_finalizeWire_and_honest`), and the public-XOR runner (`runs_envHonestPublicXor_bind`)
for the honest completeness proof of `authGMWProtocol 3 cap`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.mhDelivComAll`, `mhDelivOpenAll`, `hmDelivOpenBoth`,
  `hmDelivAndBoth`, `stR`: explicit post-state helpers for honest delivery and wire finalization.

## Main results

* `Cslib.Crypto.Protocols.UC.runs_envHonestDelivCom6`, `runs_envHonestDelivOpen6`,
  `runs_envHonestDelivPairOpen6`, `runs_envHonestDelivAnd6`: six-step delivery runners with
  explicit post-states.
* `Cslib.Crypto.Protocols.UC.closeEval_finalizeWire_input_honest`,
  `closeEval_finalizeWire_and_honest`: all-honest `finalizeWire` step laws.
* `Cslib.Crypto.Protocols.UC.runs_envHonestPublicXor_bind`: public-XOR runner.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability
open scoped ENNReal

variable {cap : ℕ → ℕ} {κ : ℕ}

/-! ### Explicit post-state helpers and six-step delivery runners -/

/-- `MultiHComState 3` after delivering every sender's `slot` commitment to both peers. -/
@[expose] def mhDelivComAll (slot : ℕ) (mh : MultiHComState 3) : MultiHComState 3 :=
  { bank := fun s => { mh.bank s with
      comDelivered := fun x => if x.1 = slot ∧ x.2 ≠ s then true else (mh.bank s).comDelivered x } }

/-- `MultiHComState 3` after delivering every sender `s`'s opening of `ids s` to both peers. -/
@[expose] def mhDelivOpenAll (ids : Fin 3 → List ℕ) (mh : MultiHComState 3) : MultiHComState 3 :=
  { bank := fun s => { mh.bank s with
      openDelivered := fun x =>
        if x.1 = ids s ∧ x.2 ≠ s then true else (mh.bank s).openDelivered x } }

/-- `HComMulState` after delivering both roles' linear openings of `ids`. -/
@[expose] def hmDelivOpenBoth (ids : List ℕ) (hm : HComMulState) : HComMulState :=
  { hm with hcomAnd := { hm.hcomAnd with hcom := { bank := fun r => { hm.hcomAnd.hcom.bank r with
      openDelivered := Function.update (hm.hcomAnd.hcom.bank r).openDelivered ids true } } } }

/-- `HComMulState` after delivering both roles' local-AND proofs at `(idD, idA, idB)`. -/
@[expose] def hmDelivAndBoth (idD idA idB : ℕ) (hm : HComMulState) : HComMulState :=
  { hm with
    hcomAnd := { hm.hcomAnd with
      andSlots := fun r => Function.update (hm.hcomAnd.andSlots r) idD (.verified idA idB) } }

private theorem runs_mhBack6 {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (q : Fin 3 → Fin 3 → MultiHComBackdoor 3)
    (g : Fin 3 → Fin 3 → MultiHComBank 3 → MultiHComBank 3)
    (I : MultiHComState 3 → Prop) (hI0 : I (mhSt sub))
    (hstep : ∀ mh s r, r ≠ s → I mh →
      (mh.stepBackdoor (q s r)).2 = mhUpdBank mh s (g s r) ∧ I (mhUpdBank mh s (g s r)))
    (mhOut : MultiHComState 3)
    (hEq : mhUpdBank (mhUpdBank (mhUpdBank (mhUpdBank (mhUpdBank (mhUpdBank (mhSt sub)
      0 (g 0 1)) 0 (g 0 2)) 1 (g 1 0)) 1 (g 1 2)) 2 (g 2 0)) 2 (g 2 1) = mhOut) :
    AuthGMWRunsUnit cap κ ∅ st sub (do
      let _ ← authGMWEnvMHBack (q 0 1)
      let _ ← authGMWEnvMHBack (q 0 2)
      let _ ← authGMWEnvMHBack (q 1 0)
      let _ ← authGMWEnvMHBack (q 1 2)
      let _ ← authGMWEnvMHBack (q 2 0)
      let _ ← authGMWEnvMHBack (q 2 1)
      pure ()) fun st' sub' => st' = st ∧ sub' = Function.update sub 0 mhOut := by
  have step1 {mh : MultiHComState 3} (hI : I mh) (s r : Fin 3) (hne : r ≠ s)
      {k : AuthGMWRealR 3 → ProbOracleComp AuthGMWExecSpec3 Unit}
      {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ ∅ → Prop}
      (hk : ∀ res, I (mhUpdBank mh s (g s r)) →
        AuthGMWRunsUnit cap κ ∅ st (Function.update sub 0 (mhUpdBank mh s (g s r))) (k res) P) :
      AuthGMWRunsUnit cap κ ∅ st (Function.update sub 0 mh) (authGMWEnvMHBack (q s r) >>= k) P := by
    refine AuthGMWRunsUnit.step_pure (closeEval_authGMWEnvMHBack _ st (Function.update sub 0 mh)) ?_
    obtain ⟨hs, hI'⟩ := hstep mh s r hne hI
    rw [authGMWUpdSub0_zero, hs, authGMWUpdSub0_idem]
    exact hk _ hI'
  rw [← Function.update_eq_self (0 : Fin (pairCount 3 + 1)) sub]
  exact step1 hI0 0 1 (by decide) fun _ h1 => step1 h1 0 2 (by decide) fun _ h2 =>
    step1 h2 1 0 (by decide) fun _ h3 => step1 h3 1 2 (by decide) fun _ h4 =>
    step1 h4 2 0 (by decide) fun _ h5 => step1 h5 2 1 (by decide) fun _ _ =>
      AuthGMWRunsUnit.pure ⟨rfl, by simpa using congrArg (Function.update sub 0) hEq⟩

/-- Deliver all six `fMultiHCom` commitment receipts for `slot`. -/
theorem runs_envHonestDelivCom6 (slot : ℕ) {st : AuthGMWHybridState 3}
    {sub : AuthGMWSubState 3 cap κ ∅} (hwf : AuthGMWSubWF cap κ ∅ sub)
    (hsome : ∀ s, (((mhSt sub).bank s).bits slot).isSome = true) :
    AuthGMWRunsUnit cap κ ∅ st sub (envHonestDelivCom6 slot) fun st' sub' =>
      st' = st ∧ sub' = Function.update sub 0 (mhDelivComAll slot (mhSt sub)) := by
  refine runs_mhBack6 (fun s r => .deliverCommit s slot r)
    (fun _ r bk => { bk with comDelivered := Function.update bk.comDelivered (slot, r) true })
    (fun mh => ∀ s, (mh.bank s).aborted = false ∧ ((mh.bank s).bits slot).isSome = true)
    (fun s => ⟨hwf.mhNab s, hsome s⟩)
    (fun mh s r hne hI => ⟨by rw [mh_stepBackdoor_deliverCommit mh s r slot hne (hI s).1 (hI s).2],
      fun j => by by_cases hj : j = s <;> simp [mhUpdBank, hj, hI]⟩)
    (mhDelivComAll slot (mhSt sub)) ?_
  ext s <;> try (fin_cases s <;> rfl)
  rename_i x
  rcases x with ⟨a, b⟩
  fin_cases s <;> fin_cases b <;> by_cases ha : a = slot <;> simp [mhUpdBank, mhDelivComAll, ha]

/-- Deliver all six `fMultiHCom` linear openings for `ids`. -/
theorem runs_envHonestDelivOpen6 (ids : Fin 3 → List ℕ) {st : AuthGMWHybridState 3}
    {sub : AuthGMWSubState 3 cap κ ∅} (hwf : AuthGMWSubWF cap κ ∅ sub)
    (hsome : ∀ s, (((mhSt sub).bank s).opened (ids s)).isSome = true) :
    AuthGMWRunsUnit cap κ ∅ st sub (envHonestDelivOpen6 ids) fun st' sub' =>
      st' = st ∧ sub' = Function.update sub 0 (mhDelivOpenAll ids (mhSt sub)) := by
  refine runs_mhBack6 (fun s r => .deliverOpen s (ids s) r)
    (fun s r bk => { bk with openDelivered := Function.update bk.openDelivered (ids s, r) true })
    (fun mh => ∀ s, (mh.bank s).aborted = false ∧ ((mh.bank s).opened (ids s)).isSome = true)
    (fun s => ⟨hwf.mhNab s, hsome s⟩)
    (fun mh s r hne hI =>
      ⟨by rw [mh_stepBackdoor_deliverOpen mh s r (ids s) hne (hI s).1 (hI s).2],
      fun j => by by_cases hj : j = s <;> simp [mhUpdBank, hj, hI]⟩)
    (mhDelivOpenAll ids (mhSt sub)) ?_
  ext s <;> try (fin_cases s <;> rfl)
  rename_i x
  rcases x with ⟨l, b⟩
  by_cases hl : l = ids s <;> fin_cases s <;> fin_cases b <;> simp_all [mhUpdBank, mhDelivOpenAll]

private theorem runs_pairEdge3 {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (hwf : AuthGMWSubWF cap κ ∅ sub) (g : HComMulState → HComMulState)
    (hcap : ∀ hm r, ((g hm).hcomAnd.hcom.bank r).cap = (hm.hcomAnd.hcom.bank r).cap)
    (hnab : ∀ hm r, ((g hm).hcomAnd.hcom.bank r).aborted = (hm.hcomAnd.hcom.bank r).aborted)
    (hcor : ∀ hm, (g hm).corrupt = hm.corrupt)
    (step : Fin (pairCount 3) → ProbOracleComp AuthGMWExecSpec3 Unit)
    (hstep : ∀ e (s : AuthGMWSubState 3 cap κ ∅), AuthGMWSubWF cap κ ∅ s →
      pairSt s e = pairSt sub e →
      AuthGMWRunsUnit cap κ ∅ st s (step e) fun st' sub' =>
        st' = st ∧ sub' = Function.update s e.succ (g (pairSt s e))) :
    AuthGMWRunsUnit cap κ ∅ st sub
      (step authGMWE01 >>= fun _ => step authGMWE02 >>= fun _ => step authGMWE12)
      fun st' sub' => st' = st ∧ sub' = Function.update (Function.update
        (Function.update sub authGMWE01.succ (g (pairSt sub authGMWE01)))
        authGMWE02.succ (g (pairSt sub authGMWE02)))
        authGMWE12.succ (g (pairSt sub authGMWE12)) := by
  refine AuthGMWRunsUnit.bind (hstep authGMWE01 sub hwf rfl) ?_
  rintro _ _ ⟨rfl, rfl⟩
  have hwf1 := hwf.pairUpd authGMWE01 (g (pairSt sub authGMWE01)) (hcap _) (hnab _) (hcor _)
  refine AuthGMWRunsUnit.bind (hstep authGMWE02 _ hwf1 (by simp)) ?_
  rintro _ _ ⟨rfl, rfl⟩
  have hwf2 := hwf1.pairUpd authGMWE02 (g (pairSt sub authGMWE02))
    (by simpa using hcap (pairSt sub authGMWE02))
    (by simpa using hnab (pairSt sub authGMWE02))
    (by simpa using hcor (pairSt sub authGMWE02))
  refine (hstep authGMWE12 _ hwf2 (by simp)).mono ?_
  rintro _ _ ⟨rfl, rfl⟩
  exact ⟨rfl, by simp⟩

/-- Deliver all six pairwise linear openings for `ids` across all three edges. -/
theorem runs_envHonestDelivPairOpen6 (ids : List ℕ) {st : AuthGMWHybridState 3}
    {sub : AuthGMWSubState 3 cap κ ∅} (hwf : AuthGMWSubWF cap κ ∅ sub)
    (hsome : ∀ e r, (((pairSt sub e).hcomAnd.hcom.bank r).opened ids).isSome = true) :
    AuthGMWRunsUnit cap κ ∅ st sub (envHonestDelivPairOpen6 ids) fun st' sub' =>
      st' = st ∧ sub' = Function.update (Function.update
        (Function.update sub authGMWE01.succ (hmDelivOpenBoth ids (pairSt sub authGMWE01)))
        authGMWE02.succ (hmDelivOpenBoth ids (pairSt sub authGMWE02)))
        authGMWE12.succ (hmDelivOpenBoth ids (pairSt sub authGMWE12)) := by
  have hprog : envHonestDelivPairOpen6 ids =
      ((authGMWEnvDelivPairOpen authGMWE01 0 ids >>= fun _ =>
          authGMWEnvDelivPairOpen authGMWE01 1 ids) >>= fun _ =>
       (authGMWEnvDelivPairOpen authGMWE02 0 ids >>= fun _ =>
          authGMWEnvDelivPairOpen authGMWE02 1 ids) >>= fun _ =>
       (authGMWEnvDelivPairOpen authGMWE12 0 ids >>= fun _ =>
          authGMWEnvDelivPairOpen authGMWE12 1 ids)) := by
    simp only [envHonestDelivPairOpen6, bind_assoc]
  rw [hprog]
  refine runs_pairEdge3 hwf (hmDelivOpenBoth ids) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    (fun e => authGMWEnvDelivPairOpen e 0 ids >>= fun _ => authGMWEnvDelivPairOpen e 1 ids)
    fun e s hwfs hse => ?_
  refine AuthGMWRunsUnit.bind (runs_authGMWDelivPairOpen e 0 ids (hwfs.pairNab e 0)
    (by simpa only [sub_succ_hcomAnd, hse] using hsome e 0)) ?_
  rintro _ _ ⟨rfl, rfl⟩
  refine (runs_authGMWDelivPairOpen e 1 ids
    (by simpa [authGMWUpdSubPair_self, hmUpdBank] using hwfs.pairNab e 1)
    (by simpa [authGMWUpdSubPair_self, hmUpdBank, hse] using hsome e 1)).mono ?_
  rintro _ _ ⟨rfl, hsub2⟩
  refine ⟨rfl, ?_⟩
  rw [hsub2, authGMWUpdSubPair_self, authGMWUpdSubPair_idem]
  refine congrArg (Function.update s e.succ) ?_
  simp only [hmUpdBank, hmDelivOpenBoth]
  congr 3
  funext r
  fin_cases r <;> simp

/-- Deliver all six pending pairwise local-AND proofs at slot `idD` across all three edges. -/
theorem runs_envHonestDelivAnd6 (idD idA idB : ℕ) {st : AuthGMWHybridState 3}
    {sub : AuthGMWSubState 3 cap κ ∅} (hwf : AuthGMWSubWF cap κ ∅ sub)
    (hpend : ∀ e r, (pairSt sub e).hcomAnd.andSlots r idD = .pending idA idB) :
    AuthGMWRunsUnit cap κ ∅ st sub (envHonestDelivAnd6 idD) fun st' sub' =>
      st' = st ∧ sub' = Function.update (Function.update
        (Function.update sub authGMWE01.succ (hmDelivAndBoth idD idA idB (pairSt sub authGMWE01)))
        authGMWE02.succ (hmDelivAndBoth idD idA idB (pairSt sub authGMWE02)))
        authGMWE12.succ (hmDelivAndBoth idD idA idB (pairSt sub authGMWE12)) := by
  have hprog : envHonestDelivAnd6 idD =
      ((authGMWEnvPairBack authGMWE01 (.hcomAnd (.deliverAnd 0 idD)) >>= fun _ =>
          authGMWEnvPairBack authGMWE01 (.hcomAnd (.deliverAnd 1 idD)) >>= fun _ => pure ()) >>=
       fun _ =>
       (authGMWEnvPairBack authGMWE02 (.hcomAnd (.deliverAnd 0 idD)) >>= fun _ =>
          authGMWEnvPairBack authGMWE02 (.hcomAnd (.deliverAnd 1 idD)) >>= fun _ => pure ()) >>=
       fun _ =>
       (authGMWEnvPairBack authGMWE12 (.hcomAnd (.deliverAnd 0 idD)) >>= fun _ =>
          authGMWEnvPairBack authGMWE12 (.hcomAnd (.deliverAnd 1 idD)) >>= fun _ => pure ())) := by
    simp only [envHonestDelivAnd6, bind_assoc, pure_bind]
  rw [hprog]
  refine runs_pairEdge3 hwf (hmDelivAndBoth idD idA idB) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ => rfl)
    (fun e => authGMWEnvPairBack e (.hcomAnd (.deliverAnd 0 idD)) >>= fun _ =>
      authGMWEnvPairBack e (.hcomAnd (.deliverAnd 1 idD)) >>= fun _ => pure ())
    fun e s hwfs hse => ?_
  refine AuthGMWRunsUnit.step_pure (closeEval_authGMWEnvPairBack_pure e _ st s
    (hm_stepBackdoor_deliverAnd (pairSt s e) 0 idA idB idD
      (hwfs.pairNab e 0) (hse ▸ hpend e 0))) ?_
  refine AuthGMWRunsUnit.step_pure (closeEval_authGMWEnvPairBack_pure e _ st _
    (hm_stepBackdoor_deliverAnd _ 1 idA idB idD
      (by simpa [authGMWUpdSubPair_self, HComAndState.setAnd] using hwfs.pairNab e 1)
      (by simp [authGMWUpdSubPair_self, HComAndState.setAnd, hse, hpend e 1]))) ?_
  rw [authGMWUpdSubPair_self, authGMWUpdSubPair_idem]
  refine AuthGMWRunsUnit.pure ⟨rfl, congrArg (Function.update s e.succ) ?_⟩
  simp only [hmDelivAndBoth, HComAndState.setAnd]
  congr 2
  funext r
  fin_cases r <;> simp

/-! ### `finalizeWire` step laws at `C = ∅` -/

/-- Post-state of `AuthGMWHybridState 3` after marking wire `w` ready for all three parties. -/
@[expose] def stR (w : ℕ) (st : AuthGMWHybridState 3) : AuthGMWHybridState 3 :=
  { st with
    party := fun i => { st.party i with ready := Function.update (st.party i).ready w true } }

private theorem one_sub_pairRoleOf_three {i j : Fin 3} (hne : i ≠ j) :
    1 - pairRoleOf i j = pairRoleOf j i := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne | decide

private theorem runSub_finalizeWire_of_canFinalize (w : ℕ) (op : AuthGMWWireOp 3)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (hcan : ∀ i : Fin 3,
      (AuthGMWRSub3 cap κ ∅).runFrom
        (liftHetMultiParty (authGMWPartyCanFinalize κ (cap κ) ∅ i (st.party i) w op))
        (authGMWMkSub sub) = pure (true, authGMWMkSub sub)) :
    Machine.closeEval (((AuthGMWR3 cap κ ∅).handle
      (.inr (.inr (.outer (.finalizeWire w op))))).run (authGMWMkSt st sub)) =
      PMF.pure (.inr (.inl .ack), authGMWMkSt (stR w st) sub) := by
  refine closeEval_authGMWNet_pure ?_
  dsimp only [authGMWNetHandle]
  rw [authGMWRunSub_bind, finRange_three]
  simp only [List.foldlM_cons, List.foldlM_nil, bind_assoc, pure_bind, authGMWRunSub_bind, hcan,
    Bool.true_and, ↓reduceIte, Finset.notMem_empty]
  exact authGMWRunSub_pure _ sub

private theorem runSub_partyCanFinalize (w : ℕ) (op : AuthGMWWireOp 3) (i : Fin 3)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (hw : w < cap κ) (hab : (st.party i).aborted = false) (hrdy : (st.party i).ready w = false)
    (hsc : (st.party i).shareCommitted w = true) (hcmd : (st.party i).wireCmd w = some op)
    (hsac : ∀ w₁ w₂, op = .gate (.and w₁ w₂) → authGMWAllSacVerified κ (st.party i) w = true)
    (hpeer : ∀ j (hij : i ≠ j),
      (AuthGMWRSub3 cap κ ∅).runFrom
        (liftHetMultiParty (authGMWCheckPeerWire κ i j hij (st.party i) w op))
        (authGMWMkSub sub) = pure (true, authGMWMkSub sub)) :
    (AuthGMWRSub3 cap κ ∅).runFrom
      (liftHetMultiParty (authGMWPartyCanFinalize κ (cap κ) ∅ i (st.party i) w op))
      (authGMWMkSub sub) = pure (true, authGMWMkSub sub) := by
  dsimp only [authGMWPartyCanFinalize]
  rw [ite_eq_right (Finset.notMem_empty i), ite_eq_left (by
    cases op with
    | gate g => cases g with
      | and w₁ w₂ => simp [hw, hab, hrdy, hsc, hcmd, hsac w₁ w₂ rfl]
      | _ => simp [hw, hab, hrdy, hsc, hcmd]
    | _ => simp [hw, hab, hrdy, hsc, hcmd]),
    foldlM_finRange3_peers i, authGMWRunSub_bind, authGMWRunSub_bind,
    hpeer (peerA3 i) (ne_peerA3 i), pure_bind, authGMWRunSub_pure, pure_bind, authGMWRunSub_bind,
    hpeer (peerB3 i) (ne_peerB3 i), pure_bind]
  exact authGMWRunSub_pure _ sub

/-- All-honest (`C = ∅`) `finalizeWire` step law for an input wire `w` owned by `o`. -/
theorem closeEval_finalizeWire_input_honest (w : ℕ) (o : Fin 3) {st : AuthGMWHybridState 3}
    {sub : AuthGMWSubState 3 cap κ ∅} (hwf : AuthGMWSubWF cap κ ∅ sub) (hw : w < cap κ)
    (hab : ∀ i, (st.party i).aborted = false) (hrdy : ∀ i, (st.party i).ready w = false)
    (hsc : ∀ i, (st.party i).shareCommitted w = true)
    (hcmd : ∀ i, (st.party i).wireCmd w = some (.input o))
    (hsync : ∀ i j r, i ≠ j → r < κ + 1 → (st.party i).syncVerified ⟨j, i, .share, w, r⟩ = true)
    (hcom : ∀ i j, i ≠ j → ((mhSt sub).bank j).comDelivered (mpGMWMultiSlot 3 κ w .share, i) = true)
    (hlinDel : ∀ j, j ≠ o →
      ((pairSt sub (edge3 o j)).hcomAnd.hcom.bank (pairRoleOf j o)).openDelivered
        (mpGMWPairLinIn κ w) = true)
    (hlinOp : ∀ j, j ≠ o →
      ((pairSt sub (edge3 o j)).hcomAnd.hcom.bank (pairRoleOf j o)).opened
        (mpGMWPairLinIn κ w) = some false) :
    Machine.closeEval (((AuthGMWR3 cap κ ∅).handle
      (.inr (.inr (.outer (.finalizeWire w (.input o)))))).run (authGMWMkSt st sub)) =
      PMF.pure (.inr (.inl .ack), authGMWMkSt (stR w st) sub) := by
  refine runSub_finalizeWire_of_canFinalize w (.input o) fun i =>
    runSub_partyCanFinalize w (.input o) i hw (hab i) (hrdy i) (hsc i) (hcmd i)
      (fun _ _ h => by cases h) fun j hij => ?_
  dsimp only [authGMWCheckPeerWire]
  rw [show authGMWAllSyncVerified κ (st.party i) j i .share w = true from
      List.all_eq_true.mpr fun r hr => hsync i j r hij (List.mem_range.mp hr),
    Bool.not_true, ite_eq_right Bool.false_ne_true, authGMWRunSub_qMH_bind (Finset.notMem_empty i),
    mh_queryCommit (sub 0) i j _ hij (hcom i j hij)]
  simp only [Function.update_eq_self, decide_true, Bool.true_and]
  by_cases hio : i = o
  · subst hio
    have hids : (mpGMWPairLinIn κ w).all (· < authGMWPairCap cap κ) = true := by
      simp only [mpGMWPairLinIn, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
        decide_eq_true_eq]
      exact ⟨mpGMWPairSlot_lt (sl := .share) hw trivial,
        mpGMWPairSlot_lt (sl := .inShare) hw trivial⟩
    rw [ite_eq_left rfl, authGMWRunSub_qPair_bind hij (Finset.notMem_empty i),
      hm_queryOpen (sub (findPair i j hij).succ) (pairRoleOf i j) (pairRoleOf j i) _ false
        (one_sub_pairRoleOf_three hij) ((hwf.pairStateCap _).symm ▸ hids)
        (by simpa [findPair_eq_edge3 i j hij] using hlinDel j hij.symm)
        (by simpa [findPair_eq_edge3 i j hij] using hlinOp j hij.symm)]
    simp only [Function.update_eq_self, decide_true]
    exact authGMWRunSub_pure true sub
  · rw [ite_eq_right hio]
    exact authGMWRunSub_pure true sub

/-- All-honest (`C = ∅`) `finalizeWire` step law for an AND gate `w = and w₁ w₂`. -/
theorem closeEval_finalizeWire_and_honest (w w₁ w₂ : ℕ) {st : AuthGMWHybridState 3}
    {sub : AuthGMWSubState 3 cap κ ∅} (hwf : AuthGMWSubWF cap κ ∅ sub)
    (hw : w < cap κ) (hw₁ : w₁ < cap κ) (hw₂ : w₂ < cap κ)
    (hab : ∀ i, (st.party i).aborted = false) (hrdy : ∀ i, (st.party i).ready w = false)
    (hsc : ∀ i, (st.party i).shareCommitted w = true)
    (hcmd : ∀ i, (st.party i).wireCmd w = some (.gate (.and w₁ w₂)))
    (hsac : ∀ i t, t < κ + 1 → (st.party i).sacVerified (w, t) = true)
    (hsync : ∀ i j r, i ≠ j → r < κ + 1 → (st.party i).syncVerified ⟨j, i, .share, w, r⟩ = true ∧
      (st.party i).syncVerified ⟨j, i, .locAnd, w, r⟩ = true ∧
      (st.party i).syncVerified ⟨j, i, .cross, w, r⟩ = true)
    (hand : ∀ i j, i ≠ j → (pairSt sub (edge3 i j)).hcomAnd.andSlots (pairRoleOf j i)
        (mpGMWPairSlot κ w .locAnd) =
      .verified (mpGMWPairSlot κ w₁ .share) (mpGMWPairSlot κ w₂ .share))
    (hcrossDel : ∀ i j, i ≠ j →
      ((pairSt sub (edge3 i j)).hcomAnd.hcom.bank (pairRoleOf j i)).openDelivered
        (mpGMWPairLinCross κ w) = true)
    (hcrossOp : ∀ i j, i ≠ j →
      ((pairSt sub (edge3 i j)).hcomAnd.hcom.bank (pairRoleOf j i)).opened
        (mpGMWPairLinCross κ w) = some false)
    (hlinDel : ∀ i j, i ≠ j → ((mhSt sub).bank j).openDelivered (mpGMWLinAnd κ w j, i) = true)
    (hlinOp : ∀ j, ((mhSt sub).bank j).opened (mpGMWLinAnd κ w j) = some false) :
    Machine.closeEval (((AuthGMWR3 cap κ ∅).handle
      (.inr (.inr (.outer (.finalizeWire w (.gate (.and w₁ w₂))))))).run (authGMWMkSt st sub)) =
      PMF.pure (.inr (.inl .ack), authGMWMkSt (stR w st) sub) := by
  refine runSub_finalizeWire_of_canFinalize w (.gate (.and w₁ w₂)) fun i =>
    runSub_partyCanFinalize w (.gate (.and w₁ w₂)) i hw (hab i) (hrdy i) (hsc i) (hcmd i)
      (fun _ _ _ => List.all_eq_true.mpr fun t ht => hsac i t (List.mem_range.mp ht))
      fun j hij => ?_
  have hidsCross : (mpGMWPairLinCross κ w).all (· < authGMWPairCap cap κ) = true := by
    simp only [mpGMWPairLinCross, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      decide_eq_true_eq]
    exact ⟨mpGMWPairSlot_lt (sl := .cross) hw trivial,
      mpGMWPairSlot_lt (sl := .mulAB) hw trivial, mpGMWPairSlot_lt (sl := .mulBA) hw trivial⟩
  dsimp only [authGMWCheckPeerWire]
  rw [show authGMWAllSyncVerified κ (st.party i) j i .share w = true from
      List.all_eq_true.mpr fun r hr => (hsync i j r hij (List.mem_range.mp hr)).1,
    show authGMWAllSyncVerified κ (st.party i) j i .locAnd w = true from
      List.all_eq_true.mpr fun r hr => (hsync i j r hij (List.mem_range.mp hr)).2.1,
    show authGMWAllSyncVerified κ (st.party i) j i .cross w = true from
      List.all_eq_true.mpr fun r hr => (hsync i j r hij (List.mem_range.mp hr)).2.2]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_self]
  rw [authGMWRunSub_qPair_bind hij (Finset.notMem_empty i),
    hm_stepInput_queryAnd (sub (findPair i j hij).succ) (pairRoleOf i j) (pairRoleOf j i) _ _ _
      (one_sub_pairRoleOf_three hij)
      ((hwf.pairStateCap _).symm ▸ mpGMWPairSlot_lt (sl := .share) hw₁ trivial)
      ((hwf.pairStateCap _).symm ▸ mpGMWPairSlot_lt (sl := .share) hw₂ trivial)
      ((hwf.pairStateCap _).symm ▸ mpGMWPairSlot_lt (sl := .locAnd) hw trivial)
      (by simpa [findPair_eq_edge3 i j hij] using hand i j hij)]
  simp only [Function.update_eq_self]
  rw [authGMWRunSub_qPair_bind hij (Finset.notMem_empty i),
    hm_queryOpen (sub (findPair i j hij).succ) (pairRoleOf i j) (pairRoleOf j i) _ false
      (one_sub_pairRoleOf_three hij) ((hwf.pairStateCap _).symm ▸ hidsCross)
      (by simpa [findPair_eq_edge3 i j hij] using hcrossDel i j hij)
      (by simpa [findPair_eq_edge3 i j hij] using hcrossOp i j hij)]
  simp only [Function.update_eq_self]
  rw [authGMWRunSub_qMH_bind (Finset.notMem_empty i),
    mh_queryOpen (sub 0) i j _ false hij (hlinDel i j hij) (hlinOp j)]
  simp only [Function.update_eq_self, decide_true, Bool.and_self]
  exact authGMWRunSub_pure true sub

/-! ### Public-XOR runner -/

/-- Run `envHonestPublicXor ids` and bind the resulting XOR bit into continuation `f`. -/
theorem runs_envHonestPublicXor_bind (ids : List ℕ) (v : Fin 3 → Bool)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (hop : ∀ s, ((mhSt sub).bank s).opened ids = some (v s))
    {f : Bool → ProbOracleComp AuthGMWExecSpec3 Unit}
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ ∅ → Prop}
    (hf : AuthGMWRunsUnit cap κ ∅ st sub (f (v 0 ^^ v 1 ^^ v 2)) P) :
    AuthGMWRunsUnit cap κ ∅ st sub (envHonestPublicXor ids >>= f) P := by
  have stepQ (s : Fin 3) {k : AuthGMWRealR 3 → ProbOracleComp AuthGMWExecSpec3 Unit}
      (hk : AuthGMWRunsUnit cap κ ∅ st sub
        (k (.inr (.inr ⟨0, .inr (some (.openedLin s ids (v s)))⟩))) P) :
      AuthGMWRunsUnit cap κ ∅ st sub (authGMWEnvMHBack (.queryOpen s ids) >>= k) P :=
    AuthGMWRunsUnit.step_pure (closeEval_authGMWEnvMHBack _ st sub)
      (by simpa [mh_backdoor_queryOpen (sub 0) s ids (v s) (hop s)] using hk)
  simp only [envHonestPublicXor, bind_assoc, pure_bind]
  exact stepQ 0 (stepQ 1 (stepQ 2 (by simpa [authGMWExtractBackMHOpen] using hf)))

end Cslib.Crypto.Protocols.UC

end
