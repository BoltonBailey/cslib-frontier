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

private theorem runs_mhDelivComStep {st : AuthGMWHybridState 3}
    {sub : AuthGMWSubState 3 cap κ ∅} {mh : MultiHComState 3}
    (hnab : ∀ s, (mh.bank s).aborted = false) (s r : Fin 3) (slot : ℕ) (hne : r ≠ s)
    (hsome : ((mh.bank s).bits slot).isSome = true)
    {k : AuthGMWRealR 3 → ProbOracleComp AuthGMWExecSpec3 Unit}
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ ∅ → Prop}
    (hk : ∀ res, AuthGMWRunsUnit cap κ ∅ st
      (Function.update sub 0 (mhUpdBank mh s fun bk =>
        { bk with comDelivered := Function.update bk.comDelivered (slot, r) true })) (k res) P) :
    AuthGMWRunsUnit cap κ ∅ st (Function.update sub 0 mh)
      (authGMWEnvMHBack (.deliverCommit s slot r) >>= k) P := by
  refine AuthGMWRunsUnit.step_pure (closeEval_authGMWEnvMHBack _ st (Function.update sub 0 mh)) ?_
  rw [authGMWUpdSub0_zero, mh_stepBackdoor_deliverCommit mh s r slot hne (hnab s) hsome]
  dsimp only
  rw [authGMWUpdSub0_idem]
  exact hk _

private theorem mhDelivComAll_eq_steps (slot : ℕ) (mh : MultiHComState 3) :
    mhUpdBank (mhUpdBank (mhUpdBank (mhUpdBank (mhUpdBank (mhUpdBank mh
      0 (fun bk => { bk with comDelivered := Function.update bk.comDelivered (slot, 1) true }))
      0 (fun bk => { bk with comDelivered := Function.update bk.comDelivered (slot, 2) true }))
      1 (fun bk => { bk with comDelivered := Function.update bk.comDelivered (slot, 0) true }))
      1 (fun bk => { bk with comDelivered := Function.update bk.comDelivered (slot, 2) true }))
      2 (fun bk => { bk with comDelivered := Function.update bk.comDelivered (slot, 0) true }))
      2 (fun bk => { bk with comDelivered := Function.update bk.comDelivered (slot, 1) true }) =
      mhDelivComAll slot mh := by
  ext s
  · fin_cases s <;> rfl
  · fin_cases s <;> rfl
  · rename_i x
    rcases x with ⟨a, b⟩
    fin_cases s <;> fin_cases b <;> by_cases ha : a = slot <;>
      simp [mhUpdBank, mhDelivComAll, ha]
  · fin_cases s <;> rfl
  · fin_cases s <;> rfl
  · fin_cases s <;> rfl

/-- Deliver all six `fMultiHCom` commitment receipts for `slot`. -/
theorem runs_envHonestDelivCom6 (slot : ℕ) {st : AuthGMWHybridState 3}
    {sub : AuthGMWSubState 3 cap κ ∅} (hwf : AuthGMWSubWF cap κ ∅ sub)
    (hsome : ∀ s, (((mhSt sub).bank s).bits slot).isSome = true) :
    AuthGMWRunsUnit cap κ ∅ st sub (envHonestDelivCom6 slot) fun st' sub' =>
      st' = st ∧ sub' = Function.update sub 0 (mhDelivComAll slot (mhSt sub)) := by
  have hnab0 : ∀ s, ((mhSt sub).bank s).aborted = false := hwf.mhNab
  have hrun : AuthGMWRunsUnit cap κ ∅ st (Function.update sub 0 (mhSt sub))
      (envHonestDelivCom6 slot) fun st' sub' =>
      st' = st ∧ sub' = Function.update sub 0 (mhDelivComAll slot (mhSt sub)) := by
    unfold envHonestDelivCom6
    refine runs_mhDelivComStep hnab0 0 1 slot (by decide) (hsome 0) fun _ => ?_
    refine runs_mhDelivComStep (fun s => by fin_cases s <;> simp [mhUpdBank, hnab0])
      0 2 slot (by decide) (by simpa [mhUpdBank] using hsome 0) fun _ => ?_
    refine runs_mhDelivComStep (fun s => by fin_cases s <;> simp [mhUpdBank, hnab0])
      1 0 slot (by decide) (by simpa [mhUpdBank] using hsome 1) fun _ => ?_
    refine runs_mhDelivComStep (fun s => by fin_cases s <;> simp [mhUpdBank, hnab0])
      1 2 slot (by decide) (by simpa [mhUpdBank] using hsome 1) fun _ => ?_
    refine runs_mhDelivComStep (fun s => by fin_cases s <;> simp [mhUpdBank, hnab0])
      2 0 slot (by decide) (by simpa [mhUpdBank] using hsome 2) fun _ => ?_
    refine runs_mhDelivComStep (fun s => by fin_cases s <;> simp [mhUpdBank, hnab0])
      2 1 slot (by decide) (by simpa [mhUpdBank] using hsome 2) fun _ => ?_
    exact AuthGMWRunsUnit.pure
      ⟨rfl, congrArg (Function.update sub 0) (mhDelivComAll_eq_steps slot _)⟩
  rwa [show mhSt sub = sub 0 from rfl, Function.update_eq_self] at hrun

private theorem runs_mhDelivOpenStep {st : AuthGMWHybridState 3}
    {sub : AuthGMWSubState 3 cap κ ∅} {mh : MultiHComState 3}
    (hnab : ∀ s, (mh.bank s).aborted = false) (s r : Fin 3) (ids : List ℕ) (hne : r ≠ s)
    (hsome : ((mh.bank s).opened ids).isSome = true)
    {k : AuthGMWRealR 3 → ProbOracleComp AuthGMWExecSpec3 Unit}
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ ∅ → Prop}
    (hk : ∀ res, AuthGMWRunsUnit cap κ ∅ st
      (Function.update sub 0 (mhUpdBank mh s fun bk =>
        { bk with openDelivered := Function.update bk.openDelivered (ids, r) true })) (k res) P) :
    AuthGMWRunsUnit cap κ ∅ st (Function.update sub 0 mh)
      (authGMWEnvMHBack (.deliverOpen s ids r) >>= k) P := by
  refine AuthGMWRunsUnit.step_pure (closeEval_authGMWEnvMHBack _ st (Function.update sub 0 mh)) ?_
  rw [authGMWUpdSub0_zero, mh_stepBackdoor_deliverOpen mh s r ids hne (hnab s) hsome]
  dsimp only
  rw [authGMWUpdSub0_idem]
  exact hk _

private theorem mhDelivOpenAll_eq_steps (ids : Fin 3 → List ℕ) (mh : MultiHComState 3) :
    mhUpdBank (mhUpdBank (mhUpdBank (mhUpdBank (mhUpdBank (mhUpdBank mh
      0 (fun bk => { bk with openDelivered := Function.update bk.openDelivered (ids 0, 1) true }))
      0 (fun bk => { bk with openDelivered := Function.update bk.openDelivered (ids 0, 2) true }))
      1 (fun bk => { bk with openDelivered := Function.update bk.openDelivered (ids 1, 0) true }))
      1 (fun bk => { bk with openDelivered := Function.update bk.openDelivered (ids 1, 2) true }))
      2 (fun bk => { bk with openDelivered := Function.update bk.openDelivered (ids 2, 0) true }))
      2 (fun bk => { bk with openDelivered := Function.update bk.openDelivered (ids 2, 1) true }) =
      mhDelivOpenAll ids mh := by
  ext s
  · fin_cases s <;> rfl
  · fin_cases s <;> rfl
  · fin_cases s <;> rfl
  · fin_cases s <;> rfl
  · rename_i x
    rcases x with ⟨l, b⟩
    fin_cases s
    · fin_cases b <;> by_cases hl : l = ids 0 <;> simp [mhUpdBank, mhDelivOpenAll, hl]
    · fin_cases b <;> by_cases hl : l = ids 1 <;> simp [mhUpdBank, mhDelivOpenAll, hl]
    · fin_cases b <;> by_cases hl : l = ids 2 <;> simp [mhUpdBank, mhDelivOpenAll, hl]
  · fin_cases s <;> rfl

/-- Deliver all six `fMultiHCom` linear openings for `ids`. -/
theorem runs_envHonestDelivOpen6 (ids : Fin 3 → List ℕ) {st : AuthGMWHybridState 3}
    {sub : AuthGMWSubState 3 cap κ ∅} (hwf : AuthGMWSubWF cap κ ∅ sub)
    (hsome : ∀ s, (((mhSt sub).bank s).opened (ids s)).isSome = true) :
    AuthGMWRunsUnit cap κ ∅ st sub (envHonestDelivOpen6 ids) fun st' sub' =>
      st' = st ∧ sub' = Function.update sub 0 (mhDelivOpenAll ids (mhSt sub)) := by
  have hnab0 : ∀ s, ((mhSt sub).bank s).aborted = false := hwf.mhNab
  have hrun : AuthGMWRunsUnit cap κ ∅ st (Function.update sub 0 (mhSt sub))
      (envHonestDelivOpen6 ids) fun st' sub' =>
      st' = st ∧ sub' = Function.update sub 0 (mhDelivOpenAll ids (mhSt sub)) := by
    unfold envHonestDelivOpen6
    refine runs_mhDelivOpenStep hnab0 0 1 (ids 0) (by decide) (hsome 0) fun _ => ?_
    refine runs_mhDelivOpenStep (fun s => by fin_cases s <;> simp [mhUpdBank, hnab0])
      0 2 (ids 0) (by decide) (by simpa [mhUpdBank] using hsome 0) fun _ => ?_
    refine runs_mhDelivOpenStep (fun s => by fin_cases s <;> simp [mhUpdBank, hnab0])
      1 0 (ids 1) (by decide) (by simpa [mhUpdBank] using hsome 1) fun _ => ?_
    refine runs_mhDelivOpenStep (fun s => by fin_cases s <;> simp [mhUpdBank, hnab0])
      1 2 (ids 1) (by decide) (by simpa [mhUpdBank] using hsome 1) fun _ => ?_
    refine runs_mhDelivOpenStep (fun s => by fin_cases s <;> simp [mhUpdBank, hnab0])
      2 0 (ids 2) (by decide) (by simpa [mhUpdBank] using hsome 2) fun _ => ?_
    refine runs_mhDelivOpenStep (fun s => by fin_cases s <;> simp [mhUpdBank, hnab0])
      2 1 (ids 2) (by decide) (by simpa [mhUpdBank] using hsome 2) fun _ => ?_
    exact AuthGMWRunsUnit.pure
      ⟨rfl, congrArg (Function.update sub 0) (mhDelivOpenAll_eq_steps ids _)⟩
  rwa [show mhSt sub = sub 0 from rfl, Function.update_eq_self] at hrun

private theorem hmDelivOpenBoth_eq_steps (ids : List ℕ) (hm : HComMulState) :
    hmUpdBank (hmUpdBank hm 0 (fun bk =>
        { bk with openDelivered := Function.update bk.openDelivered ids true }))
      1 (fun bk => { bk with openDelivered := Function.update bk.openDelivered ids true }) =
      hmDelivOpenBoth ids hm := by
  simp only [hmUpdBank, hmDelivOpenBoth]
  congr 3
  funext r
  fin_cases r <;> simp

private theorem runs_delivPairOpenBoth (e : Fin (pairCount 3)) (ids : List ℕ)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (hwf : AuthGMWSubWF cap κ ∅ sub)
    (hsome : ∀ r, (((pairSt sub e).hcomAnd.hcom.bank r).opened ids).isSome = true) :
    AuthGMWRunsUnit cap κ ∅ st sub
      (do
        let _ ← authGMWEnvDelivPairOpen e 0 ids
        authGMWEnvDelivPairOpen e 1 ids)
      fun st' sub' =>
        st' = st ∧ sub' = Function.update sub e.succ (hmDelivOpenBoth ids (pairSt sub e)) := by
  have hnab1 : ((pairSt sub e).hcomAnd.hcom.bank 1).aborted = false := hwf.pairNab e 1
  refine AuthGMWRunsUnit.bind
    (runs_authGMWDelivPairOpen e 0 ids (hwf.pairNab e 0) (hsome 0))
    fun st1 sub1 ⟨hst1, hsub1⟩ => ?_
  subst hst1
  subst hsub1
  refine (runs_authGMWDelivPairOpen e 1 ids
    (by
      rw [authGMWUpdSubPair_self]
      simp [hmUpdBank, hnab1])
    (by
      rw [authGMWUpdSubPair_self]
      simpa [hmUpdBank] using hsome 1)).mono
    fun st2 sub2 ⟨hst2, hsub2⟩ => ⟨hst2, ?_⟩
  rw [hsub2, authGMWUpdSubPair_self, authGMWUpdSubPair_idem]
  exact congrArg (Function.update sub e.succ) (hmDelivOpenBoth_eq_steps ids (pairSt sub e))

private theorem runs_delivPairOpenEdge_bind (e : Fin (pairCount 3)) (ids : List ℕ)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (hwf : AuthGMWSubWF cap κ ∅ sub)
    (hsome : ∀ r, (((pairSt sub e).hcomAnd.hcom.bank r).opened ids).isSome = true)
    {k : Unit → ProbOracleComp AuthGMWExecSpec3 Unit}
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ ∅ → Prop}
    (hk : AuthGMWRunsUnit cap κ ∅ st
      (Function.update sub e.succ (hmDelivOpenBoth ids (pairSt sub e))) (k ()) P) :
    AuthGMWRunsUnit cap κ ∅ st sub
      (authGMWEnvDelivPairOpen e 0 ids >>= fun _ =>
        authGMWEnvDelivPairOpen e 1 ids >>= k) P := by
  have hassoc : (authGMWEnvDelivPairOpen e 0 ids >>= fun _ =>
      authGMWEnvDelivPairOpen e 1 ids >>= k) =
      ((authGMWEnvDelivPairOpen e 0 ids >>= fun _ => authGMWEnvDelivPairOpen e 1 ids) >>= k) := by
    simp only [bind_assoc]
  rw [hassoc]
  refine AuthGMWRunsUnit.bind (runs_delivPairOpenBoth e ids hwf hsome)
    fun st' sub' ⟨hst', hsub'⟩ => ?_
  subst hst'
  subst hsub'
  exact hk

private theorem wf_hmDelivOpenBoth (e : Fin (pairCount 3)) (ids : List ℕ)
    {sub : AuthGMWSubState 3 cap κ ∅} (hwf : AuthGMWSubWF cap κ ∅ sub) :
    AuthGMWSubWF cap κ ∅ (Function.update sub e.succ (hmDelivOpenBoth ids (pairSt sub e))) :=
  AuthGMWSubWF.pairUpd hwf e _ (fun _ => rfl) (fun _ => rfl) rfl

/-- Deliver all six pairwise linear openings for `ids` across all three edges. -/
theorem runs_envHonestDelivPairOpen6 (ids : List ℕ) {st : AuthGMWHybridState 3}
    {sub : AuthGMWSubState 3 cap κ ∅} (hwf : AuthGMWSubWF cap κ ∅ sub)
    (hsome : ∀ e r, (((pairSt sub e).hcomAnd.hcom.bank r).opened ids).isSome = true) :
    AuthGMWRunsUnit cap κ ∅ st sub (envHonestDelivPairOpen6 ids) fun st' sub' =>
      st' = st ∧ sub' = Function.update (Function.update
        (Function.update sub authGMWE01.succ (hmDelivOpenBoth ids (pairSt sub authGMWE01)))
        authGMWE02.succ (hmDelivOpenBoth ids (pairSt sub authGMWE02)))
        authGMWE12.succ (hmDelivOpenBoth ids (pairSt sub authGMWE12)) := by
  unfold envHonestDelivPairOpen6
  refine runs_delivPairOpenEdge_bind authGMWE01 ids hwf (hsome authGMWE01) ?_
  have hwf1 := wf_hmDelivOpenBoth authGMWE01 ids hwf
  refine runs_delivPairOpenEdge_bind authGMWE02 ids hwf1 (fun r => by
    simp [hsome authGMWE02 r]) ?_
  have hwf2 := wf_hmDelivOpenBoth authGMWE02 ids hwf1
  refine (runs_delivPairOpenBoth authGMWE12 ids hwf2 (fun r => by
    simp [hsome authGMWE12 r])).mono fun st' sub' ⟨hst', hsub'⟩ => ⟨hst', ?_⟩
  simpa using hsub'

private theorem hmDelivAndBoth_eq_steps (idD idA idB : ℕ) (hm : HComMulState) :
    let hm1 : HComMulState := { hm with hcomAnd := hm.hcomAnd.setAnd 0 idD (.verified idA idB) }
    { hm1 with hcomAnd := hm1.hcomAnd.setAnd 1 idD (.verified idA idB) } =
      hmDelivAndBoth idD idA idB hm := by
  simp only [hmDelivAndBoth, HComAndState.setAnd]
  congr 2
  funext r
  fin_cases r <;> simp

private theorem runs_delivAndEdge_bind (e : Fin (pairCount 3)) (idD idA idB : ℕ)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (hwf : AuthGMWSubWF cap κ ∅ sub)
    (hpend : ∀ r, (pairSt sub e).hcomAnd.andSlots r idD = .pending idA idB)
    {k : AuthGMWRealR 3 → ProbOracleComp AuthGMWExecSpec3 Unit}
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ ∅ → Prop}
    (hk : ∀ res, AuthGMWRunsUnit cap κ ∅ st
      (Function.update sub e.succ (hmDelivAndBoth idD idA idB (pairSt sub e))) (k res) P) :
    AuthGMWRunsUnit cap κ ∅ st sub
      (authGMWEnvPairBack e (.hcomAnd (.deliverAnd 0 idD)) >>= fun _ =>
        authGMWEnvPairBack e (.hcomAnd (.deliverAnd 1 idD)) >>= k) P := by
  refine AuthGMWRunsUnit.step_pure
    (closeEval_authGMWEnvPairBack_pure e _ st sub
      (hm_stepBackdoor_deliverAnd (pairSt sub e) 0 idA idB idD (hwf.pairNab e 0) (hpend 0))) ?_
  refine AuthGMWRunsUnit.step_pure
    (closeEval_authGMWEnvPairBack_pure e _ st _
      (hm_stepBackdoor_deliverAnd _ 1 idA idB idD
        (by
          rw [authGMWUpdSubPair_self]
          exact hwf.pairNab e 1)
        (by
          rw [authGMWUpdSubPair_self]
          simp [HComAndState.setAnd, hpend 1]))) ?_
  rw [authGMWUpdSubPair_self, authGMWUpdSubPair_idem, hmDelivAndBoth_eq_steps]
  exact hk _

private theorem wf_hmDelivAndBoth (e : Fin (pairCount 3)) (idD idA idB : ℕ)
    {sub : AuthGMWSubState 3 cap κ ∅} (hwf : AuthGMWSubWF cap κ ∅ sub) :
    AuthGMWSubWF cap κ ∅ (Function.update sub e.succ (hmDelivAndBoth idD idA idB (pairSt sub e))) :=
  AuthGMWSubWF.pairUpd hwf e _ (fun _ => rfl) (fun _ => rfl) rfl

/-- Deliver all six pending pairwise local-AND proofs at slot `idD` across all three edges. -/
theorem runs_envHonestDelivAnd6 (idD idA idB : ℕ) {st : AuthGMWHybridState 3}
    {sub : AuthGMWSubState 3 cap κ ∅} (hwf : AuthGMWSubWF cap κ ∅ sub)
    (hpend : ∀ e r, (pairSt sub e).hcomAnd.andSlots r idD = .pending idA idB) :
    AuthGMWRunsUnit cap κ ∅ st sub (envHonestDelivAnd6 idD) fun st' sub' =>
      st' = st ∧ sub' = Function.update (Function.update
        (Function.update sub authGMWE01.succ (hmDelivAndBoth idD idA idB (pairSt sub authGMWE01)))
        authGMWE02.succ (hmDelivAndBoth idD idA idB (pairSt sub authGMWE02)))
        authGMWE12.succ (hmDelivAndBoth idD idA idB (pairSt sub authGMWE12)) := by
  unfold envHonestDelivAnd6
  refine runs_delivAndEdge_bind authGMWE01 idD idA idB hwf (hpend authGMWE01) fun _ => ?_
  have hwf1 := wf_hmDelivAndBoth authGMWE01 idD idA idB hwf
  refine runs_delivAndEdge_bind authGMWE02 idD idA idB hwf1 (fun r => by
    simp [hpend authGMWE02 r]) fun _ => ?_
  have hwf2 := wf_hmDelivAndBoth authGMWE02 idD idA idB hwf1
  refine runs_delivAndEdge_bind authGMWE12 idD idA idB hwf2 (fun r => by
    simp [hpend authGMWE12 r]) fun _ => ?_
  exact AuthGMWRunsUnit.pure ⟨rfl, by simp⟩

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
  simp only [List.foldlM_cons, List.foldlM_nil, bind_assoc, pure_bind]
  rw [authGMWRunSub_bind, hcan 0, pure_bind]
  rw [authGMWRunSub_bind, hcan 1, pure_bind]
  rw [authGMWRunSub_bind, hcan 2, pure_bind]
  simp only [Bool.true_and, ↓reduceIte, Finset.notMem_empty]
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
  rw [ite_eq_right (Finset.notMem_empty i)]
  rw [ite_eq_left (by
    cases op with
    | input _ => simp [hw, hab, hrdy, hsc, hcmd]
    | gate g => cases g with
      | const _ | not _ | xor _ _ => simp [hw, hab, hrdy, hsc, hcmd]
      | and w₁ w₂ => simp [hw, hab, hrdy, hsc, hcmd, hsac w₁ w₂ rfl])]
  rw [foldlM_finRange3_peers i]
  rw [authGMWRunSub_bind, authGMWRunSub_bind, hpeer (peerA3 i) (ne_peerA3 i), pure_bind,
    authGMWRunSub_pure, pure_bind]
  rw [authGMWRunSub_bind, hpeer (peerB3 i) (ne_peerB3 i), pure_bind]
  exact authGMWRunSub_pure _ sub

private theorem runSub_checkPeerWire_input (w : ℕ) (o i j : Fin 3) (hij : i ≠ j)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (hwf : AuthGMWSubWF cap κ ∅ sub) (hw : w < cap κ)
    (hsync : ∀ r < κ + 1, (st.party i).syncVerified ⟨j, i, .share, w, r⟩ = true)
    (hcom : ((mhSt sub).bank j).comDelivered (mpGMWMultiSlot 3 κ w .share, i) = true)
    (hlinDel : i = o →
      ((pairSt sub (edge3 o j)).hcomAnd.hcom.bank (pairRoleOf j o)).openDelivered
        (mpGMWPairLinIn κ w) = true)
    (hlinOp : i = o →
      ((pairSt sub (edge3 o j)).hcomAnd.hcom.bank (pairRoleOf j o)).opened
        (mpGMWPairLinIn κ w) = some false) :
    (AuthGMWRSub3 cap κ ∅).runFrom
      (liftHetMultiParty (authGMWCheckPeerWire κ i j hij (st.party i) w (.input o)))
      (authGMWMkSub sub) = pure (true, authGMWMkSub sub) := by
  have hs : authGMWAllSyncVerified κ (st.party i) j i .share w = true := by
    rw [authGMWAllSyncVerified, List.all_eq_true]
    exact fun r hr => hsync r (List.mem_range.mp hr)
  dsimp only [authGMWCheckPeerWire]
  rw [hs, Bool.not_true, ite_eq_right Bool.false_ne_true]
  rw [authGMWRunSub_qMH_bind (Finset.notMem_empty i), mh_queryCommit (sub 0) i j _ hij hcom]
  dsimp only
  rw [Function.update_eq_self]
  simp only [decide_true, Bool.true_and]
  by_cases hio : i = o
  · subst hio
    rw [ite_eq_left rfl]
    have hids : (mpGMWPairLinIn κ w).all (· < authGMWPairCap cap κ) = true := by
      simp only [mpGMWPairLinIn, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
        decide_eq_true_eq]
      exact ⟨mpGMWPairSlot_lt (sl := .share) hw trivial,
        mpGMWPairSlot_lt (sl := .inShare) hw trivial⟩
    rw [authGMWRunSub_qPair_bind hij (Finset.notMem_empty i),
      hm_queryOpen (sub (findPair i j hij).succ) (pairRoleOf i j) (pairRoleOf j i) _ false
        (one_sub_pairRoleOf_three hij) ((hwf.pairStateCap _).symm ▸ hids)
        (by
          rw [findPair_eq_edge3 i j hij]
          exact hlinDel rfl)
        (by
          rw [findPair_eq_edge3 i j hij]
          exact hlinOp rfl)]
    dsimp only
    rw [Function.update_eq_self]
    simp only [decide_true]
    exact authGMWRunSub_pure true sub
  · rw [ite_eq_right hio]
    exact authGMWRunSub_pure true sub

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
      PMF.pure (.inr (.inl .ack), authGMWMkSt (stR w st) sub) :=
  runSub_finalizeWire_of_canFinalize w (.input o) fun i =>
    runSub_partyCanFinalize w (.input o) i hw (hab i) (hrdy i) (hsc i) (hcmd i)
      (fun _ _ h => by cases h) fun j hij =>
        runSub_checkPeerWire_input w o i j hij hwf hw (hsync i j · hij) (hcom i j hij)
          (fun hio => hlinDel j (hio ▸ hij).symm) (fun hio => hlinOp j (hio ▸ hij).symm)

private theorem runSub_checkPeerWire_and (w w₁ w₂ : ℕ) (i j : Fin 3) (hij : i ≠ j)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (hwf : AuthGMWSubWF cap κ ∅ sub) (hw : w < cap κ) (hw₁ : w₁ < cap κ) (hw₂ : w₂ < cap κ)
    (hsync : ∀ r < κ + 1, (st.party i).syncVerified ⟨j, i, .share, w, r⟩ = true ∧
      (st.party i).syncVerified ⟨j, i, .locAnd, w, r⟩ = true ∧
      (st.party i).syncVerified ⟨j, i, .cross, w, r⟩ = true)
    (hand : (pairSt sub (edge3 i j)).hcomAnd.andSlots (pairRoleOf j i) (mpGMWPairSlot κ w .locAnd) =
      .verified (mpGMWPairSlot κ w₁ .share) (mpGMWPairSlot κ w₂ .share))
    (hcrossDel : ((pairSt sub (edge3 i j)).hcomAnd.hcom.bank (pairRoleOf j i)).openDelivered
      (mpGMWPairLinCross κ w) = true)
    (hcrossOp : ((pairSt sub (edge3 i j)).hcomAnd.hcom.bank (pairRoleOf j i)).opened
      (mpGMWPairLinCross κ w) = some false)
    (hlinDel : ((mhSt sub).bank j).openDelivered (mpGMWLinAnd κ w j, i) = true)
    (hlinOp : ((mhSt sub).bank j).opened (mpGMWLinAnd κ w j) = some false) :
    (AuthGMWRSub3 cap κ ∅).runFrom
      (liftHetMultiParty (authGMWCheckPeerWire κ i j hij (st.party i) w (.gate (.and w₁ w₂))))
      (authGMWMkSub sub) = pure (true, authGMWMkSub sub) := by
  have hs1 : authGMWAllSyncVerified κ (st.party i) j i .share w = true := by
    rw [authGMWAllSyncVerified, List.all_eq_true]
    exact fun r hr => (hsync r (List.mem_range.mp hr)).1
  have hs2 : authGMWAllSyncVerified κ (st.party i) j i .locAnd w = true := by
    rw [authGMWAllSyncVerified, List.all_eq_true]
    exact fun r hr => (hsync r (List.mem_range.mp hr)).2.1
  have hs3 : authGMWAllSyncVerified κ (st.party i) j i .cross w = true := by
    rw [authGMWAllSyncVerified, List.all_eq_true]
    exact fun r hr => (hsync r (List.mem_range.mp hr)).2.2
  have hidsCross : (mpGMWPairLinCross κ w).all (· < authGMWPairCap cap κ) = true := by
    simp only [mpGMWPairLinCross, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      decide_eq_true_eq]
    exact ⟨mpGMWPairSlot_lt (sl := .cross) hw trivial,
      mpGMWPairSlot_lt (sl := .mulAB) hw trivial, mpGMWPairSlot_lt (sl := .mulBA) hw trivial⟩
  dsimp only [authGMWCheckPeerWire]
  rw [hs1, hs2, hs3]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_self]
  rw [authGMWRunSub_qPair_bind hij (Finset.notMem_empty i),
    hm_stepInput_queryAnd (sub (findPair i j hij).succ) (pairRoleOf i j) (pairRoleOf j i) _ _ _
      (one_sub_pairRoleOf_three hij)
      ((hwf.pairStateCap _).symm ▸ mpGMWPairSlot_lt (sl := .share) hw₁ trivial)
      ((hwf.pairStateCap _).symm ▸ mpGMWPairSlot_lt (sl := .share) hw₂ trivial)
      ((hwf.pairStateCap _).symm ▸ mpGMWPairSlot_lt (sl := .locAnd) hw trivial)
      (by simpa [findPair_eq_edge3 i j hij] using hand)]
  dsimp only
  rw [Function.update_eq_self, authGMWRunSub_qPair_bind hij (Finset.notMem_empty i),
    hm_queryOpen (sub (findPair i j hij).succ) (pairRoleOf i j) (pairRoleOf j i) _ false
      (one_sub_pairRoleOf_three hij) ((hwf.pairStateCap _).symm ▸ hidsCross)
      (by simpa [findPair_eq_edge3 i j hij] using hcrossDel)
      (by simpa [findPair_eq_edge3 i j hij] using hcrossOp)]
  dsimp only
  rw [Function.update_eq_self, authGMWRunSub_qMH_bind (Finset.notMem_empty i),
    mh_queryOpen (sub 0) i j _ false hij hlinDel hlinOp]
  dsimp only
  rw [Function.update_eq_self]
  simp only [decide_true, Bool.and_self]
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
      PMF.pure (.inr (.inl .ack), authGMWMkSt (stR w st) sub) :=
  runSub_finalizeWire_of_canFinalize w (.gate (.and w₁ w₂)) fun i =>
    runSub_partyCanFinalize w (.gate (.and w₁ w₂)) i hw (hab i) (hrdy i) (hsc i) (hcmd i)
      (fun _ _ _ => by
        rw [authGMWAllSacVerified, List.all_eq_true]
        exact fun t ht => hsac i t (List.mem_range.mp ht))
      fun j hij => runSub_checkPeerWire_and w w₁ w₂ i j hij hwf hw hw₁ hw₂
        (hsync i j · hij) (hand i j hij) (hcrossDel i j hij) (hcrossOp i j hij)
        (hlinDel i j hij) (hlinOp j)

/-! ### Public-XOR runner -/

/-- Run `envHonestPublicXor ids` and bind the resulting XOR bit into continuation `f`. -/
theorem runs_envHonestPublicXor_bind (ids : List ℕ) (v : Fin 3 → Bool)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (hop : ∀ s, ((mhSt sub).bank s).opened ids = some (v s))
    {f : Bool → ProbOracleComp AuthGMWExecSpec3 Unit}
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ ∅ → Prop}
    (hf : AuthGMWRunsUnit cap κ ∅ st sub (f (v 0 ^^ v 1 ^^ v 2)) P) :
    AuthGMWRunsUnit cap κ ∅ st sub (envHonestPublicXor ids >>= f) P := by
  have hex : ∀ s : Fin 3,
      authGMWExtractBackMHOpen s ids (.inr (.inr ⟨0, .inr (some (.openedLin s ids (v s)))⟩)) =
        v s := fun s => by
    simp [authGMWExtractBackMHOpen]
  unfold envHonestPublicXor
  simp only [bind_assoc, pure_bind]
  refine AuthGMWRunsUnit.step_pure (closeEval_authGMWEnvMHBack _ st sub) ?_
  rw [mh_backdoor_queryOpen (sub 0) 0 ids (v 0) (hop 0)]
  dsimp only
  rw [Function.update_eq_self]
  refine AuthGMWRunsUnit.step_pure (closeEval_authGMWEnvMHBack _ st sub) ?_
  rw [mh_backdoor_queryOpen (sub 0) 1 ids (v 1) (hop 1)]
  dsimp only
  rw [Function.update_eq_self]
  refine AuthGMWRunsUnit.step_pure (closeEval_authGMWEnvMHBack _ st sub) ?_
  rw [mh_backdoor_queryOpen (sub 0) 2 ids (v 2) (hop 2)]
  dsimp only
  rw [Function.update_eq_self, hex 0, hex 1, hex 2]
  exact hf

end Cslib.Crypto.Protocols.UC

end
