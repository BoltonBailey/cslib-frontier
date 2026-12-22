/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWCollusionBase

/-!
# Deterministic Prefix of the `C = {1, 2}` Collusion Witness: Inputs and AND Start

Steps the initialization (`envCollusionInit`), wire-`0` and wire-`1` input sharing
(`envCollusionWire0`, `envCollusionWire1`), and the wire-`2` AND start (`envCollusionWire2Start`)
of `authGMW3CollusionEnv` against `authGMWProtocol 3 cap` with `C = {1, 2}`, tracking the
deterministic subroutine state through every activation (corrupt inputs, honest step laws,
corrupt-edge multiplications) and the `κ + 1`-round sync checks via `SyncAllSubFrame`.
The colluding cheat phase is in `AuthGMWCollusionPrefixGate.lean`.

## Main results

* `Cslib.Crypto.Protocols.UC.AuthGMWCollusionPrefix.runs_envCollusionPrefixStart`: the
  initialization, wire-`0`, wire-`1`, and wire-`2` AND-start phases of `authGMW3CollusionEnv`
  drive the initial state of `authGMWProtocol 3 cap` into `W2tInv`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability
open scoped ENNReal

namespace AuthGMWCollusionPrefix

attribute [local simp] authGMWUpdSub0_zero
  authGMWUpdSub0_succ authGMWUpdSubPair_zero authGMWUpdSubPair_self e01_ne_e02
  mhUpdBank hmUpdBank HComMulState.setMul HComMulState.setBankBit HComAndState.setAnd
  AuthGMWHybridState.updParty authGMWUpdShare mpGMWSpecIn mpGMWSpecAB mpGMWSpecBA

@[local simp] private theorem upd_e01_e02 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (sub : AuthGMWSubState 3 cap κ C) (hm : HComMulState) :
    Function.update sub authGMWE01.succ hm authGMWE02.succ = sub authGMWE02.succ :=
  authGMWUpdSubPair_ne _ e01_ne_e02.symm _

@[local simp] private theorem upd_e02_e01 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (sub : AuthGMWSubState 3 cap κ C) (hm : HComMulState) :
    Function.update sub authGMWE02.succ hm authGMWE01.succ = sub authGMWE01.succ :=
  authGMWUpdSubPair_ne _ e01_ne_e02 _

@[local simp] private theorem upd_peerA3 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (sub : AuthGMWSubState 3 cap κ C) (hm : HComMulState) :
    Function.update sub (findPair (0 : Fin 3) (peerA3 0) (ne_peerA3 0)).succ hm =
      Function.update sub authGMWE01.succ hm := rfl

@[local simp] private theorem upd_peerB3 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (sub : AuthGMWSubState 3 cap κ C) (hm : HComMulState) :
    Function.update sub (findPair (0 : Fin 3) (peerB3 0) (ne_peerB3 0)).succ hm =
      Function.update sub authGMWE02.succ hm := rfl

private theorem app_peerA3 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (sub : AuthGMWSubState 3 cap κ C) :
    (sub (findPair (0 : Fin 3) (peerA3 0) (ne_peerA3 0)).succ : HComMulState) =
      (sub authGMWE01.succ : HComMulState) := rfl

@[local simp] private theorem upd_e01' {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (sub : AuthGMWSubState 3 cap κ C) (h : (0 : Fin 3) ≠ 1) (hm : HComMulState) :
    Function.update sub (findPair (0 : Fin 3) 1 h).succ hm =
      Function.update sub authGMWE01.succ hm := rfl

private theorem app_e01' {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (sub : AuthGMWSubState 3 cap κ C) (h : (0 : Fin 3) ≠ 1) :
    (sub (findPair (0 : Fin 3) 1 h).succ : HComMulState) = (sub authGMWE01.succ : HComMulState) :=
  rfl

private theorem app_e02' {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (sub : AuthGMWSubState 3 cap κ C) (h : (0 : Fin 3) ≠ 2) :
    (sub (findPair (0 : Fin 3) 2 h).succ : HComMulState) = (sub authGMWE02.succ : HComMulState) :=
  rfl

private theorem app_peerB3 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}
    (sub : AuthGMWSubState 3 cap κ C) :
    (sub (findPair (0 : Fin 3) (peerB3 0) (ne_peerB3 0)).succ : HComMulState) =
      (sub authGMWE02.succ : HComMulState) := rfl

/-! ### Well-formedness preservation helpers -/

section Wrappers

variable {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)}

private theorem wf_mhUpdOf {sub S : AuthGMWSubState 3 cap κ C} (hwf : AuthGMWSubWF cap κ C sub)
    (hS : AuthGMWSubWF cap κ C S) (i : Fin 3) (g : MultiHComBank 3 → MultiHComBank 3)
    (hc : ∀ bk, (g bk).cap = bk.cap := by
      intro
      rfl)
    (ha : ∀ bk, (g bk).aborted = bk.aborted := by
      intro
      rfl) :
    AuthGMWSubWF cap κ C (Function.update S 0 (mhUpdBank (sub 0) i g)) :=
  authGMWSubWF_upd0 hS
    (fun j => by
      by_cases h : j = i
      · subst h
        simp [hc, hwf.mhCap]
      · simp [h, hwf.mhCap])
    (fun j => by
      by_cases h : j = i
      · subst h
        simp [ha, hwf.mhNab]
      · simp [h, hwf.mhNab])

private theorem wf_hmUpdOf {sub S : AuthGMWSubState 3 cap κ C} (hwf : AuthGMWSubWF cap κ C sub)
    (hS : AuthGMWSubWF cap κ C S) (e : Fin (pairCount 3)) (r : Fin 2) (g : HComState → HComState)
    (hc : ∀ bk, (g bk).cap = bk.cap := by
      intro
      rfl)
    (ha : ∀ bk, (g bk).aborted = bk.aborted := by
      intro
      rfl) :
    AuthGMWSubWF cap κ C (Function.update S e.succ (hmUpdBank (sub e.succ) r g)) :=
  authGMWSubWF_updPair hS e
    (fun r' => by
      by_cases h : r' = r
      · subst h
        simp [hc, hwf.pairCap]
      · simp [h, hwf.pairCap])
    (fun r' => by
      by_cases h : r' = r
      · subst h
        simp [ha, hwf.pairNab]
      · simp [h, hwf.pairNab])
    (hwf.pairCor e)

private theorem wf_pairOf {sub S : AuthGMWSubState 3 cap κ C} (hwf : AuthGMWSubWF cap κ C sub)
    (hS : AuthGMWSubWF cap κ C S) (e : Fin (pairCount 3)) (hm : HComMulState)
    (hb : hm.hcomAnd.hcom = (sub e.succ).hcomAnd.hcom) (hcor : hm.corrupt = (sub e.succ).corrupt) :
    AuthGMWSubWF cap κ C (Function.update S e.succ hm) :=
  authGMWSubWF_updPair hS e (fun r => by
    rw [hb]
    exact hwf.pairCap e r)
    (fun r => by
      rw [hb]
      exact hwf.pairNab e r) (hcor.trans (hwf.pairCor e))

/-! ### Corrupt-input and backdoor step wrappers -/

/-- Corrupt `fMultiHCom` commitment step. -/
theorem runs_mhCommit {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C}
    {i : Fin 3} {id : ℕ} {b : Bool} {f : AuthGMWRealR 3 → ProbOracleComp AuthGMWExecSpec3 Unit}
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ C → Prop}
    (hwf : AuthGMWSubWF cap κ C sub) (hi : i ∈ C) (hlt : id < authGMWMultiCap 3 cap κ)
    (hnone : ((sub 0).bank i).bits id = none)
    (hk : ∀ r, AuthGMWSubWF cap κ C (Function.update sub 0 (mhUpdBank (sub 0) i fun bk =>
        { bk with bits := Function.update bk.bits id (some b) })) →
      AuthGMWRunsUnit cap κ C st (Function.update sub 0 (mhUpdBank (sub 0) i fun bk =>
        { bk with bits := Function.update bk.bits id (some b) })) (f r) P) :
    AuthGMWRunsUnit cap κ C st sub (authGMWEnvMHIn i (.commit id b) >>= f) P := by
  refine AuthGMWRunsUnit.step_pure (closeEval_authGMWEnvMHIn_corrupt hi _ st sub) ?_
  rw [mh_stepInput_commit (sub 0) i id b (hwf.mhCap i ▸ hlt) hnone]
  exact hk _ (AuthGMWSubWF.mhUpd hwf i _ (fun _ => rfl) (fun _ => rfl))

/-- Corrupt `fMultiHCom` linear-opening step. -/
theorem runs_mhOpen {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C}
    {i : Fin 3} {ids : List ℕ} (v : Bool)
    {f : AuthGMWRealR 3 → ProbOracleComp AuthGMWExecSpec3 Unit}
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ C → Prop}
    (hwf : AuthGMWSubWF cap κ C sub) (hi : i ∈ C)
    (hall : ((sub 0).bank i).allCommitted ids = true)
    (hv : xorBits ((sub 0).bank i).bits ids = v)
    (hk : ∀ r, AuthGMWSubWF cap κ C (Function.update sub 0 (mhUpdBank (sub 0) i fun bk =>
        { bk with opened := Function.update bk.opened ids (some v) })) →
      AuthGMWRunsUnit cap κ C st (Function.update sub 0 (mhUpdBank (sub 0) i fun bk =>
        { bk with opened := Function.update bk.opened ids (some v) })) (f r) P) :
    AuthGMWRunsUnit cap κ C st sub (authGMWEnvMHIn i (.openLin ids) >>= f) P := by
  refine AuthGMWRunsUnit.step_pure (closeEval_authGMWEnvMHIn_corrupt hi _ st sub) ?_
  rw [mh_stepInput_openLin_eq (sub 0) i ids v hall hv]
  exact hk _ (AuthGMWSubWF.mhUpd hwf i _ (fun _ => rfl) (fun _ => rfl))

private theorem runs_mhDelivCommit {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C}
    {s r : Fin 3} {id : ℕ} {f : AuthGMWRealR 3 → ProbOracleComp AuthGMWExecSpec3 Unit}
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ C → Prop}
    (hwf : AuthGMWSubWF cap κ C sub) (hne : r ≠ s) (hsome : (((sub 0).bank s).bits id).isSome)
    (hk : ∀ x, AuthGMWSubWF cap κ C (Function.update sub 0 (mhUpdBank (sub 0) s fun bk =>
        { bk with comDelivered := Function.update bk.comDelivered (id, r) true })) →
      AuthGMWRunsUnit cap κ C st (Function.update sub 0 (mhUpdBank (sub 0) s fun bk =>
        { bk with comDelivered := Function.update bk.comDelivered (id, r) true })) (f x) P) :
    AuthGMWRunsUnit cap κ C st sub (authGMWEnvMHBack (.deliverCommit s id r) >>= f) P := by
  refine AuthGMWRunsUnit.step_pure (closeEval_authGMWEnvMHBack _ st sub) ?_
  rw [mh_stepBackdoor_deliverCommit (sub 0) s r id hne (hwf.mhNab s) hsome]
  exact hk _ (AuthGMWSubWF.mhUpd hwf s _ (fun _ => rfl) (fun _ => rfl))

/-- `fMultiHCom` backdoor opening-delivery step. -/
theorem runs_mhDelivOpen {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C}
    {s r : Fin 3} {ids : List ℕ} {f : AuthGMWRealR 3 → ProbOracleComp AuthGMWExecSpec3 Unit}
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ C → Prop}
    (hwf : AuthGMWSubWF cap κ C sub) (hne : r ≠ s) (hsome : (((sub 0).bank s).opened ids).isSome)
    (hk : ∀ x, AuthGMWSubWF cap κ C (Function.update sub 0 (mhUpdBank (sub 0) s fun bk =>
        { bk with openDelivered := Function.update bk.openDelivered (ids, r) true })) →
      AuthGMWRunsUnit cap κ C st (Function.update sub 0 (mhUpdBank (sub 0) s fun bk =>
        { bk with openDelivered := Function.update bk.openDelivered (ids, r) true })) (f x) P) :
    AuthGMWRunsUnit cap κ C st sub (authGMWEnvMHBack (.deliverOpen s ids r) >>= f) P := by
  refine AuthGMWRunsUnit.step_pure (closeEval_authGMWEnvMHBack _ st sub) ?_
  rw [mh_stepBackdoor_deliverOpen (sub 0) s r ids hne (hwf.mhNab s) hsome]
  exact hk _ (AuthGMWSubWF.mhUpd hwf s _ (fun _ => rfl) (fun _ => rfl))

/-- Corrupt pairwise `fHComMul` commitment step. -/
theorem runs_pairCommit {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C}
    (e : Fin (pairCount 3)) {i : Fin 3} {role : Fin 2} {id : ℕ} {b : Bool}
    {f : AuthGMWRealR 3 → ProbOracleComp AuthGMWExecSpec3 Unit}
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ C → Prop}
    (hwf : AuthGMWSubWF cap κ C sub) (hi : i ∈ C)
    (hidx : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i = some role)
    (hlt : id < authGMWPairCap cap κ)
    (hnone : ((sub e.succ).hcomAnd.hcom.bank role).bits id = none)
    (hk : ∀ r, AuthGMWSubWF cap κ C (Function.update sub e.succ (hmUpdBank (sub e.succ) role
        fun bk => { bk with bits := Function.update bk.bits id (some b) })) →
      AuthGMWRunsUnit cap κ C st (Function.update sub e.succ (hmUpdBank (sub e.succ) role
        fun bk => { bk with bits := Function.update bk.bits id (some b) })) (f r) P) :
    AuthGMWRunsUnit cap κ C st sub (authGMWEnvPairIn e i (.commit id b) >>= f) P := by
  refine AuthGMWRunsUnit.step_pure (closeEval_authGMWEnvPairIn_corrupt e hi hidx _ st sub) ?_
  rw [hm_stepInput_commit (sub e.succ) role id b (hwf.pairCap e role ▸ hlt) hnone]
  exact hk _ (AuthGMWSubWF.hmUpd hwf e role _ (fun _ => rfl) (fun _ => rfl))

/-- Corrupt pairwise `fHComMul` linear-opening step. -/
theorem runs_pairOpen {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C}
    (e : Fin (pairCount 3)) {i : Fin 3} {role : Fin 2} {ids : List ℕ} (v : Bool)
    {f : AuthGMWRealR 3 → ProbOracleComp AuthGMWExecSpec3 Unit}
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ C → Prop}
    (hwf : AuthGMWSubWF cap κ C sub) (hi : i ∈ C)
    (hidx : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i = some role)
    (hall : ((sub e.succ).hcomAnd.hcom.bank role).allCommitted ids = true)
    (hv : xorBits ((sub e.succ).hcomAnd.hcom.bank role).bits ids = v)
    (hk : ∀ r, AuthGMWSubWF cap κ C (Function.update sub e.succ (hmUpdBank (sub e.succ) role
        fun bk => { bk with opened := Function.update bk.opened ids (some v) })) →
      AuthGMWRunsUnit cap κ C st (Function.update sub e.succ (hmUpdBank (sub e.succ) role
        fun bk => { bk with opened := Function.update bk.opened ids (some v) })) (f r) P) :
    AuthGMWRunsUnit cap κ C st sub (authGMWEnvPairIn e i (.openLin ids) >>= f) P := by
  refine AuthGMWRunsUnit.step_pure (closeEval_authGMWEnvPairIn_corrupt e hi hidx _ st sub) ?_
  rw [hm_stepInput_openLin_eq (sub e.succ) role ids v hall hv]
  exact hk _ (AuthGMWSubWF.hmUpd hwf e role _ (fun _ => rfl) (fun _ => rfl))

private theorem runs_pairReqMul {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C}
    (e : Fin (pairCount 3)) {i : Fin 3} {role : Fin 2} {mId : ℕ} {sp : MulSpec}
    {f : AuthGMWRealR 3 → ProbOracleComp AuthGMWExecSpec3 Unit}
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ C → Prop}
    (hwf : AuthGMWSubWF cap κ C sub) (hi : i ∈ C)
    (hidx : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i = some role)
    (hlt : mId < authGMWPairCap cap κ) (hsp : sp.inBounds (authGMWPairCap cap κ) = true)
    (hnone : ((sub e.succ).mulSlots mId).req role = none)
    (hk : ∀ r, AuthGMWSubWF cap κ C (Function.update sub e.succ ((sub e.succ).setMul mId
        { (sub e.succ).mulSlots mId with
          req := Function.update ((sub e.succ).mulSlots mId).req role (some sp) })) →
      AuthGMWRunsUnit cap κ C st (Function.update sub e.succ ((sub e.succ).setMul mId
        { (sub e.succ).mulSlots mId with
          req := Function.update ((sub e.succ).mulSlots mId).req role (some sp) })) (f r) P) :
    AuthGMWRunsUnit cap κ C st sub (authGMWEnvPairIn e i (.reqMul mId sp) >>= f) P := by
  refine AuthGMWRunsUnit.step_pure (closeEval_authGMWEnvPairIn_corrupt e hi hidx _ st sub) ?_
  rw [hm_stepInput_reqMul (sub e.succ) role mId sp ((hwf.pairStateCap e).symm ▸ hlt)
    ((hwf.pairStateCap e).symm ▸ hsp) hnone]
  exact hk _ (AuthGMWSubWF.pairUpd hwf e _ (fun _ => rfl) (fun _ => rfl) rfl)

private theorem runs_pairProveAnd {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C}
    (e : Fin (pairCount 3)) {i : Fin 3} {role : Fin 2} {idA idB idD : ℕ} (x y : Bool)
    {f : AuthGMWRealR 3 → ProbOracleComp AuthGMWExecSpec3 Unit}
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ C → Prop}
    (hwf : AuthGMWSubWF cap κ C sub) (hi : i ∈ C)
    (hidx : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i = some role)
    (hidle : (sub e.succ).hcomAnd.andSlots role idD = .idle)
    (ha : ((sub e.succ).hcomAnd.hcom.bank role).bits idA = some x)
    (hb : ((sub e.succ).hcomAnd.hcom.bank role).bits idB = some y)
    (hd : ((sub e.succ).hcomAnd.hcom.bank role).bits idD = some (x && y))
    (hk : ∀ r, AuthGMWSubWF cap κ C (Function.update sub e.succ { sub e.succ with
        hcomAnd := (sub e.succ).hcomAnd.setAnd role idD (.pending idA idB) }) →
      AuthGMWRunsUnit cap κ C st (Function.update sub e.succ { sub e.succ with
        hcomAnd := (sub e.succ).hcomAnd.setAnd role idD (.pending idA idB) }) (f r) P) :
    AuthGMWRunsUnit cap κ C st sub (authGMWEnvPairIn e i (.proveAnd idA idB idD) >>= f) P := by
  refine AuthGMWRunsUnit.step_pure (closeEval_authGMWEnvPairIn_corrupt e hi hidx _ st sub) ?_
  rw [hm_stepInput_proveAnd (sub e.succ) role idA idB idD x y hidle ha hb hd]
  exact hk _ (AuthGMWSubWF.pairUpd hwf e _ (fun _ => rfl) (fun _ => rfl) rfl)

/-- Pairwise `fHComMul` backdoor AND-proof delivery step. -/
theorem runs_pairDeliverAnd {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C}
    (e : Fin (pairCount 3)) {role : Fin 2} {idA idB idD : ℕ}
    {f : AuthGMWRealR 3 → ProbOracleComp AuthGMWExecSpec3 Unit}
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ C → Prop}
    (hwf : AuthGMWSubWF cap κ C sub)
    (hp : (sub e.succ).hcomAnd.andSlots role idD = .pending idA idB)
    (hk : ∀ r, AuthGMWSubWF cap κ C (Function.update sub e.succ { sub e.succ with
        hcomAnd := (sub e.succ).hcomAnd.setAnd role idD (.verified idA idB) }) →
      AuthGMWRunsUnit cap κ C st (Function.update sub e.succ { sub e.succ with
        hcomAnd := (sub e.succ).hcomAnd.setAnd role idD (.verified idA idB) }) (f r) P) :
    AuthGMWRunsUnit cap κ C st sub
      (authGMWEnvPairBack e (.hcomAnd (.deliverAnd role idD)) >>= f) P :=
  AuthGMWRunsUnit.step_pure (closeEval_authGMWEnvPairBack_pure e _ st sub
    (hm_stepBackdoor_deliverAnd (sub e.succ) role idA idB idD (hwf.pairNab e role) hp))
    (hk _ (AuthGMWSubWF.pairUpd hwf e _ (fun _ => rfl) (fun _ => rfl) rfl))

/-- Pairwise `fHComMul` backdoor opening-delivery step. -/
theorem runs_pairDelivOpen {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C}
    (e : Fin (pairCount 3)) (role : Fin 2) (ids : List ℕ)
    {f : Unit → ProbOracleComp AuthGMWExecSpec3 Unit}
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ C → Prop}
    (hwf : AuthGMWSubWF cap κ C sub)
    (hsome : (((sub e.succ).hcomAnd.hcom.bank role).opened ids).isSome = true)
    (hk : AuthGMWSubWF cap κ C (Function.update sub e.succ (hmUpdBank (sub e.succ) role fun bk =>
        { bk with openDelivered := Function.update bk.openDelivered ids true })) →
      AuthGMWRunsUnit cap κ C st (Function.update sub e.succ (hmUpdBank (sub e.succ) role fun bk =>
        { bk with openDelivered := Function.update bk.openDelivered ids true })) (f ()) P) :
    AuthGMWRunsUnit cap κ C st sub (authGMWEnvDelivPairOpen e role ids >>= f) P :=
  AuthGMWRunsUnit.bind (runs_authGMWDelivPairOpen e role ids (hwf.pairNab e role) hsome)
    fun _ _ ⟨hst, hsub⟩ =>
      hst ▸ hsub ▸ hk (AuthGMWSubWF.hmUpd hwf e role _ (fun _ => rfl) (fun _ => rfl))

/-- Multiplication runner on an edge whose only corrupt role is `1`. -/
private theorem runs_runMul1 {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C}
    (e : Fin (pairCount 3)) (mId : ℕ) (sp : MulSpec) (vA vB : Bool)
    {f : Unit → ProbOracleComp AuthGMWExecSpec3 Unit}
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ C → Prop}
    (hwf : AuthGMWSubWF cap κ C sub) (hcor : (sub e.succ).corrupt = {1})
    (hmId : mId < authGMWPairCap cap κ)
    (hreq0 : ((sub e.succ).mulSlots mId).req 0 = some sp)
    (hreq1 : ((sub e.succ).mulSlots mId).req 1 = some sp)
    (hsh : ((sub e.succ).mulSlots mId).shares = none)
    (hd0 : ((sub e.succ).mulSlots mId).delivered 0 = false)
    (hd1 : ((sub e.succ).mulSlots mId).delivered 1 = false)
    (ha0 : ((sub e.succ).mulSlots mId).aborted 0 = false)
    (ha1 : ((sub e.succ).mulSlots mId).aborted 1 = false)
    (hA : ((sub e.succ).hcomAnd.hcom.bank 0).bits sp.idA = some vA)
    (hB : ((sub e.succ).hcomAnd.hcom.bank 1).bits sp.idB = some vB)
    (hU : ((sub e.succ).hcomAnd.hcom.bank 0).bits sp.idU = none)
    (hV : ((sub e.succ).hcomAnd.hcom.bank 1).bits sp.idV = none)
    (hk : AuthGMWSubWF cap κ C (Function.update sub e.succ
        ((((sub e.succ).setMul mId { (sub e.succ).mulSlots mId with
            shares := some (vA && vB, false), outCommitted := fun _ => true,
            delivered := fun _ => true }).setBankBit 0 sp.idU (vA && vB)).setBankBit 1 sp.idV
          false)) →
      AuthGMWRunsUnit cap κ C st (Function.update sub e.succ
        ((((sub e.succ).setMul mId { (sub e.succ).mulSlots mId with
            shares := some (vA && vB, false), outCommitted := fun _ => true,
            delivered := fun _ => true }).setBankBit 0 sp.idU (vA && vB)).setBankBit 1 sp.idV
          false)) (f ()) P) :
    AuthGMWRunsUnit cap κ C st sub (authGMWEnvRunMul e mId >>= f) P :=
  AuthGMWRunsUnit.bind (runs_authGMWRunMul e mId sp vA vB hwf hmId hreq0 hreq1 hsh hd0 hd1 ha0
    ha1 hA hB hU hV) fun _ _ ⟨hst, hwf', hoth, _, _, _, hc, hsub⟩ => by
      obtain ⟨rfl, rfl⟩ := hc hcor
      rw [sub_eq_update_of hoth hsub] at hwf' ⊢
      exact hst ▸ hk hwf'

end Wrappers

/-! ### Sync-frame transport lemmas -/

section Frames

variable {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 3)} {s : Fin 3} {hne : s ≠ 0}
  {k : AuthGMWSyncKind} {w : ℕ} {sub sub' : AuthGMWSubState 3 cap κ C}

/-- `fMultiHCom` bits off the sync mask slots survive a sync phase. -/
theorem _root_.Cslib.Crypto.Protocols.UC.SyncAllSubFrame.mhBits
    (hfr : SyncAllSubFrame s 0 hne k w sub sub') (i : Fin 3)
    (slot : ℕ) (h : ∀ r < κ + 1, slot ≠ mpGMWMultiSlot 3 κ w (.mask 0 k r)) :
    ((sub' 0).bank i).bits slot = ((sub 0).bank i).bits slot := by
  by_cases hi : i = s
  · subst hi
    exact hfr.mhBitsOther slot h
  · rw [hfr.otherMHBank i hi]

/-- Pairwise sessions off the sync edge survive a sync phase. -/
theorem _root_.Cslib.Crypto.Protocols.UC.SyncAllSubFrame.sess
    (hfr : SyncAllSubFrame s 0 hne k w sub sub')
    {e : Fin (pairCount 3)} (he : e ≠ findPair s 0 hne) : sub' e.succ = sub e.succ :=
  hfr.otherSess e.succ (Fin.succ_ne_zero e) fun h => he (Fin.succ_injective _ h)

/-- Pairwise bits off the sync mask slots survive a sync phase. -/
theorem _root_.Cslib.Crypto.Protocols.UC.SyncAllSubFrame.pairBits
    (hfr : SyncAllSubFrame s 0 hne k w sub sub')
    (e : Fin (pairCount 3)) (role : Fin 2) (slot : ℕ)
    (h : ∀ r < κ + 1, slot ≠ mpGMWPairSlot κ w (.mask k r)) :
    ((sub' e.succ).hcomAnd.hcom.bank role).bits slot =
      ((sub e.succ).hcomAnd.hcom.bank role).bits slot := by
  by_cases he : e = findPair s 0 hne
  · subst he
    by_cases hr : role = pairRoleOf s 0
    · subst hr
      exact hfr.pairBitsOther slot h
    · rw [hfr.otherPairBank role hr]
  · rw [hfr.sess he]

/-- Pairwise AND slots survive a sync phase. -/
theorem _root_.Cslib.Crypto.Protocols.UC.SyncAllSubFrame.ands
    (hfr : SyncAllSubFrame s 0 hne k w sub sub')
    (e : Fin (pairCount 3)) : (sub' e.succ).hcomAnd.andSlots = (sub e.succ).hcomAnd.andSlots := by
  by_cases he : e = findPair s 0 hne
  · subst he
    exact hfr.pairAndEq
  · rw [hfr.sess he]

/-- Pairwise multiplication slots survive a sync phase. -/
theorem _root_.Cslib.Crypto.Protocols.UC.SyncAllSubFrame.muls
    (hfr : SyncAllSubFrame s 0 hne k w sub sub')
    (e : Fin (pairCount 3)) : (sub' e.succ).mulSlots = (sub e.succ).mulSlots := by
  by_cases he : e = findPair s 0 hne
  · subst he
    exact hfr.pairMulEq
  · rw [hfr.sess he]

/-- Pairwise openings off the sync check lists survive a sync phase. -/
theorem _root_.Cslib.Crypto.Protocols.UC.SyncAllSubFrame.pairOpened
    (hfr : SyncAllSubFrame s 0 hne k w sub sub')
    (e : Fin (pairCount 3)) (role : Fin 2) (ids : List ℕ) (v : Bool)
    (h : ∀ r < κ + 1, ∀ ch, ids ≠ mpGMWPairCheckIds κ w k r ch)
    (hop : ((sub e.succ).hcomAnd.hcom.bank role).opened ids = some v) :
    ((sub' e.succ).hcomAnd.hcom.bank role).opened ids = some v := by
  by_cases he : e = findPair s 0 hne
  · subst he
    by_cases hr : role = pairRoleOf s 0
    · subst hr
      exact hfr.pairOpenedPres ids v h hop
    · rw [hfr.otherPairBank role hr]
      exact hop
  · rw [hfr.sess he]
    exact hop

/-- `fMultiHCom` openings off the sync check lists survive a sync phase. -/
theorem _root_.Cslib.Crypto.Protocols.UC.SyncAllSubFrame.mhOpened
    (hfr : SyncAllSubFrame s 0 hne k w sub sub')
    (i : Fin 3) (ids : List ℕ) (v : Bool)
    (h : ∀ r < κ + 1, ∀ ch, ids ≠ mpGMWSyncCheckIds κ w (0 : Fin 3) k r ch)
    (hop : ((sub 0).bank i).opened ids = some v) : ((sub' 0).bank i).opened ids = some v := by
  by_cases hi : i = s
  · subst hi
    exact hfr.mhOpenedPres ids v h hop
  · rw [hfr.otherMHBank i hi]
    exact hop

end Frames

/-! ### Initial state and freshness -/

/-- Initial subroutine state of `authGMWProtocol 3 cap` at `(κ, C12)`. -/
private def authGMWSub0 (cap : ℕ → ℕ) (κ : ℕ) : AuthGMWSubState 3 cap κ C12 :=
  Fin.cases (MultiHComState.init 3 (authGMWMultiCap 3 cap κ))
    (fun e => HComMulState.init (authGMWPairCap cap κ)
      (pairCorrupt (pair0 e) (pair1 e) (pair0_ne_pair1 e) C12))

@[local simp] private theorem authGMWSub0_zero (cap : ℕ → ℕ) (κ : ℕ) :
    authGMWSub0 cap κ 0 = MultiHComState.init 3 (authGMWMultiCap 3 cap κ) := rfl

@[local simp] private theorem authGMWSub0_succ (cap : ℕ → ℕ) (κ : ℕ) (e : Fin (pairCount 3)) :
    authGMWSub0 cap κ e.succ = HComMulState.init (authGMWPairCap cap κ)
      (pairCorrupt (pair0 e) (pair1 e) (pair0_ne_pair1 e) C12) := rfl

/-- Every slot of wire `≥ w₀` is untouched on `fMultiHCom` and on edges `e01`, `e02`. -/
private structure FreshFrom (cap : ℕ → ℕ) (κ w₀ : ℕ) (sub : AuthGMWSubState 3 cap κ C12) :
    Prop where
  mh : ∀ (i : Fin 3) (w : ℕ) (sl : AuthGMWMultiSlot 3), w₀ ≤ w → sl.inBounds κ →
    ((sub 0).bank i).bits (mpGMWMultiSlot 3 κ w sl) = none
  bits : ∀ e ∈ ({authGMWE01, authGMWE02} : Finset (Fin (pairCount 3))), ∀ (r : Fin 2) (w : ℕ)
    (sl : AuthGMWPairSlot), w₀ ≤ w → sl.inBounds κ →
    ((sub e.succ).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ w sl) = none
  ands : ∀ e ∈ ({authGMWE01, authGMWE02} : Finset (Fin (pairCount 3))), ∀ (r : Fin 2) (w : ℕ)
    (sl : AuthGMWPairSlot), w₀ ≤ w → sl.inBounds κ →
    (sub e.succ).hcomAnd.andSlots r (mpGMWPairSlot κ w sl) = .idle
  muls : ∀ e ∈ ({authGMWE01, authGMWE02} : Finset (Fin (pairCount 3))), ∀ (w : ℕ)
    (m : AuthGMWMulId), w₀ ≤ w → m.inBounds κ → (sub e.succ).mulSlots (mpGMWMulId κ w m) = {}

private theorem FreshFrom.of_syncAll {cap : ℕ → ℕ} {κ w₀ : ℕ} {s : Fin 3} {hne : s ≠ 0}
    {k : AuthGMWSyncKind} {w : ℕ} {sub sub' : AuthGMWSubState 3 cap κ C12}
    (hF : FreshFrom cap κ w₀ sub) (hfr : SyncAllSubFrame s 0 hne k w sub sub')
    (hk : k.inBounds κ) (hw : w < w₀) : FreshFrom cap κ w₀ sub' :=
  ⟨fun i w' sl hw' hsl => (hfr.mhBits i _ fun r hr h => by
      have := (mpGMWMultiSlot_inj (s₂ := .mask 0 k r) hsl ⟨hk, hr⟩ h).1
      omega).trans (hF.mh i w' sl hw' hsl),
    fun e he r w' sl hw' hsl => (hfr.pairBits e r _ fun r' hr' h => by
      have := (mpGMWPairSlot_inj (s₂ := .mask k r') hsl ⟨hk, hr'⟩ h).1
      omega).trans (hF.bits e he r w' sl hw' hsl),
    fun e he r w' sl hw' hsl => by
      rw [hfr.ands e]
      exact hF.ands e he r w' sl hw' hsl,
    fun e he w' m hw' hm => by
      rw [hfr.muls e]
      exact hF.muls e he w' m hw' hm⟩

/-- State after `envCollusionInit`. -/
private structure InitInv (cap : ℕ → ℕ) (κ : ℕ) (st : AuthGMWHybridState 3)
    (sub : AuthGMWSubState 3 cap κ C12) : Prop where
  wf : AuthGMWSubWF cap κ C12 sub
  party : st.party 0 = { zeroCommitted := true }
  pub : st.pub = {}
  fresh : FreshFrom cap κ 0 sub
  zero : ∀ e ∈ ({authGMWE01, authGMWE02} : Finset (Fin (pairCount 3))), ∀ r : Fin 2,
    ((sub e.succ).hcomAnd.hcom.bank r).bits mpGMWPairZero = some false

attribute [local simp] HComMulState.init HComAndState.init HCom2State.init MultiHComState.init

private theorem runs_envCollusionInit {cap : ℕ → ℕ} {κ : ℕ} :
    AuthGMWRunsUnit cap κ C12 {} (authGMWSub0 cap κ) envCollusionInit (InitInv cap κ) := by
  have hz : mpGMWPairZero < authGMWPairCap cap κ := by
    unfold mpGMWPairZero authGMWPairCap
    omega
  have hwf := authGMWSubWF_init cap κ C12
  unfold envCollusionInit
  refine AuthGMWRunsUnit.step_pure (closeEval_initZero 0 hwf zero_notMem_C12 rfl rfl rfl) ?_
  simp only [upd_peerA3, upd_peerB3, app_peerA3, app_peerB3, peerA3_zero, pairRoleOf_01,
    peerB3_zero, pairRoleOf_02]
  have hwf1 := AuthGMWSubWF.hmUpd (AuthGMWSubWF.hmUpd hwf authGMWE01 0
    (fun bk => { bk with bits := Function.update bk.bits mpGMWPairZero (some false) })
    (fun _ => rfl) (fun _ => rfl)) authGMWE02 0
    (fun bk => { bk with bits := Function.update bk.bits mpGMWPairZero (some false) })
    (fun _ => rfl) (fun _ => rfl)
  rw [authGMWUpdSubPair_ne _ e01_ne_e02.symm] at hwf1
  refine runs_pairCommit authGMWE01 hwf1 one_mem_C12 pairIndex_e01_1 hz (by simp) fun _ hwf2 => ?_
  refine runs_pairCommit authGMWE02 hwf2 two_mem_C12 pairIndex_e02_2 hz (by simp) fun _ hwf3 => ?_
  refine AuthGMWRunsUnit.pure ⟨hwf3, by simp, rfl, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i w sl _ _
    simp
  · intro e he r w sl _ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> fin_cases r <;> simp
  · intro e he r w sl _ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> simp
  · intro e he w m _ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> simp
  · intro e he r
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> fin_cases r <;> simp


/-! ### Wire `0`: input sharing by honest party `0` -/

/-- The two edges incident to honest party `0`. -/
abbrev E2 : Finset (Fin (pairCount 3)) := {authGMWE01, authGMWE02}

/-- Split a statement over the two edges `E2`. -/
theorem E2_cases {p : Fin (pairCount 3) → Prop} (h1 : p authGMWE01) (h2 : p authGMWE02) :
    ∀ e ∈ E2, p e := by
  intro e he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl
  · exact h1
  · exact h2

/-- Wire-0 input request and multiplication sub-phase. -/
private def envW0a (κ : ℕ) (a : Bool) : ProbOracleComp AuthGMWExecSpec3 Unit := do
  let _ ← authGMWEnvP 0 (.commitInput 0 0 a)
  let _ ← authGMWEnvN (.startWire 0 0 (.input 0))
  let _ ← authGMWEnvPairIn authGMWE01 1 (.reqMul (mpGMWMulId κ 0 .input) (mpGMWSpecIn κ 0))
  let _ ← authGMWEnvPairIn authGMWE02 2 (.reqMul (mpGMWMulId κ 0 .input) (mpGMWSpecIn κ 0))
  let _ ← authGMWEnvRunMul authGMWE01 (mpGMWMulId κ 0 .input)
  let _ ← authGMWEnvRunMul authGMWE02 (mpGMWMulId κ 0 .input)
  pure ()

/-- Party-`0` local state after `envW0a`. -/
private def pW0a (a : Bool) : AuthGMWPartyState 3 :=
  { wireCmd := Function.update (fun _ => none) 0 (some (.input 0))
    inputVal := Function.update (fun _ => none) 0 (some a)
    zeroCommitted := true
    started := Function.update (fun _ => false) 0 true }

/-- State after `envW0a`. -/
private structure W0aInv (cap : ℕ → ℕ) (κ : ℕ) (a : Bool) (st : AuthGMWHybridState 3)
    (sub : AuthGMWSubState 3 cap κ C12) : Prop where
  wf : AuthGMWSubWF cap κ C12 sub
  party : st.party 0 = pW0a a
  pub : st.pub = {}
  fresh : FreshFrom cap κ 1 sub
  zero : ∀ e ∈ E2, ∀ r : Fin 2, ((sub e.succ).hcomAnd.hcom.bank r).bits mpGMWPairZero = some false
  mh0 : ∀ (i : Fin 3) (sl : AuthGMWMultiSlot 3), sl.inBounds κ →
    ((sub 0).bank i).bits (mpGMWMultiSlot 3 κ 0 sl) = none
  p0 : ∀ e ∈ E2, ∀ (r : Fin 2) (sl : AuthGMWPairSlot), sl ≠ .inShare → sl.inBounds κ →
    ((sub e.succ).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ 0 sl) = none
  pin : ∀ e ∈ E2, ∀ r : Fin 2,
    ((sub e.succ).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ 0 .inShare) = some false
  mul : ∀ e ∈ E2, ((sub e.succ).mulSlots (mpGMWMulId κ 0 .input)).delivered 0 = true ∧
    ((sub e.succ).mulSlots (mpGMWMulId κ 0 .input)).shares = some (false, false)

private theorem runs_envW0a {cap : ℕ → ℕ} {κ : ℕ} (hcap : 3 ≤ cap κ) (a : Bool)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C12} (hinv : InitInv cap κ st sub) :
    AuthGMWRunsUnit cap κ C12 st sub (envW0a κ a) (W0aInv cap κ a) := by
  have hw0 : 0 < cap κ := by omega
  have hm1 := hinv.fresh.muls authGMWE01 (by simp) 0 .input le_rfl trivial
  have hm2 := hinv.fresh.muls authGMWE02 (by simp) 0 .input le_rfl trivial
  have hz1 := hinv.zero authGMWE01 (by simp)
  have hz2 := hinv.zero authGMWE02 (by simp)
  have hmLt : mpGMWMulId κ 0 .input < authGMWPairCap cap κ := mpGMWMulId_lt hw0 trivial
  unfold envW0a
  refine AuthGMWRunsUnit.step_pure (closeEval_authGMWEnvP_honest zero_notMem_C12 _ st sub) ?_
  refine AuthGMWRunsUnit.step_pure (closeEval_startWire_input_owner 0 0 hinv.wf zero_notMem_C12 hw0
    (by simp [hinv.party, AuthGMWPartyState.onInput, hw0])
    (by simp [hinv.party, AuthGMWPartyState.onInput, hw0])
    (by simp [hinv.party, AuthGMWPartyState.onInput, hw0])
    (by simp [hinv.party, AuthGMWPartyState.onInput, hw0])
    (by simp only [app_peerA3, peerA3_zero, pairRoleOf_01, hm1])
    (by simp only [app_peerB3, peerB3_zero, pairRoleOf_02, hm2])) ?_
  simp only [upd_peerA3, upd_peerB3, app_peerA3, app_peerB3, peerA3_zero, pairRoleOf_01,
    peerB3_zero, pairRoleOf_02]
  have hwf1 := AuthGMWSubWF.pairUpd (AuthGMWSubWF.pairUpd hinv.wf authGMWE01
      ((sub authGMWE01.succ).setMul
      (mpGMWMulId κ 0 .input) { (sub authGMWE01.succ).mulSlots (mpGMWMulId κ 0 .input) with
        req := Function.update ((sub authGMWE01.succ).mulSlots (mpGMWMulId κ 0 .input)).req 0
          (some (mpGMWSpecIn κ 0)) }) (fun _ => rfl) (fun _ => rfl) rfl) authGMWE02
      ((sub authGMWE02.succ).setMul
      (mpGMWMulId κ 0 .input) { (sub authGMWE02.succ).mulSlots (mpGMWMulId κ 0 .input) with
        req := Function.update ((sub authGMWE02.succ).mulSlots (mpGMWMulId κ 0 .input)).req 0
          (some (mpGMWSpecIn κ 0)) }) (fun _ => by simp) (fun _ => by simp) (by simp)
  refine runs_pairReqMul authGMWE01 hwf1 one_mem_C12 pairIndex_e01_1 hmLt
    (mpGMWSpecIn_inBounds hw0) (by simp [hm1]) fun _ hwf2 => ?_
  refine runs_pairReqMul authGMWE02 hwf2 two_mem_C12 pairIndex_e02_2 hmLt
    (mpGMWSpecIn_inBounds hw0) (by simp [hm2]) fun _ hwf3 => ?_
  have hc1 : (sub authGMWE01.succ).corrupt = {1} := by
    rw [hinv.wf.pairCor, pairCorrupt_e01_C12]
  have hc2 : (sub authGMWE02.succ).corrupt = {1} := by
    rw [hinv.wf.pairCor, pairCorrupt_e02_C12]
  have hi1 := hinv.fresh.bits authGMWE01 (by simp)
  have hi2 := hinv.fresh.bits authGMWE02 (by simp)
  refine runs_runMul1 authGMWE01 _ (mpGMWSpecIn κ 0) false false hwf3 (by simp [hc1]) hmLt
    (by simp) (by simp) (by simp [hm1]) (by simp [hm1]) (by simp [hm1]) (by simp [hm1])
    (by simp [hm1]) (by simp [hz1]) (by simp [hz1])
    (by simp [hi1]) (by simp [hi1]) fun hwf4 => ?_
  refine runs_runMul1 authGMWE02 _ (mpGMWSpecIn κ 0) false false hwf4 (by simp [hc2]) hmLt
    (by simp) (by simp) (by simp [hm2]) (by simp [hm2]) (by simp [hm2]) (by simp [hm2])
    (by simp [hm2]) (by simp [hz2]) (by simp [hz2])
    (by simp [hi2]) (by simp [hi2]) fun hwf5 => ?_
  refine AuthGMWRunsUnit.pure ⟨hwf5, ?_, by simp [hinv.pub], ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hinv.party, AuthGMWPartyState.onInput, hw0, pW0a]
  · intro i w sl hw hsl
    simp [hinv.fresh.mh i w sl (Nat.zero_le _) hsl]
  · intro e he r w sl hw hsl
    have hw' : w ≠ 0 := by omega
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> fin_cases r <;>
      simp [hw', hsl, hi1, hi2]
  · intro e he r w sl hw hsl
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> simp [hsl, hinv.fresh.ands]
  · intro e he w m hw hm
    have hw' : w ≠ 0 := by omega
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> simp [hw', hm, hinv.fresh.muls]
  · intro e he r
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> fin_cases r <;> simp [hz1, hz2]
  · intro i sl hsl
    simp [hinv.fresh.mh i 0 sl le_rfl hsl]
  · intro e he r sl hne hsl
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> fin_cases r <;>
      simp [hne, hsl, hi1, hi2]
  · intro e he r
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> fin_cases r <;> simp
  · intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> simp


/-- Wire-0 share commitment and opening sub-phase. -/
private def envW0b (κ : ℕ) : ProbOracleComp AuthGMWExecSpec3 Unit := do
  let _ ← authGMWEnvN (.finishInputShare 0 0)
  let _ ← authGMWEnvMHIn 1 (.commit (mpGMWMultiSlot 3 κ 0 .share) false)
  let _ ← authGMWEnvPairIn authGMWE01 1 (.commit (mpGMWPairSlot κ 0 .share) false)
  let _ ← authGMWEnvPairIn authGMWE01 1 (.openLin (mpGMWPairLinIn κ 0))
  let _ ← authGMWEnvMHIn 2 (.commit (mpGMWMultiSlot 3 κ 0 .share) false)
  let _ ← authGMWEnvPairIn authGMWE02 2 (.commit (mpGMWPairSlot κ 0 .share) false)
  let _ ← authGMWEnvPairIn authGMWE02 2 (.openLin (mpGMWPairLinIn κ 0))
  pure ()

/-- Party-`0` local state after `envW0b`. -/
private def pW0b (a : Bool) : AuthGMWPartyState 3 :=
  { pW0a a with
    shareCommitted := Function.update (fun _ => false) 0 true
    share := Function.update (fun _ => false) 0 a }

/-- State after `envW0b` (before the wire-0 sync checks). -/
private structure W0bInv (cap : ℕ → ℕ) (κ : ℕ) (a : Bool) (st : AuthGMWHybridState 3)
    (sub : AuthGMWSubState 3 cap κ C12) : Prop where
  wf : AuthGMWSubWF cap κ C12 sub
  party : st.party 0 = pW0b a
  pub : st.pub = {}
  fresh : FreshFrom cap κ 1 sub
  zero : ∀ e ∈ E2, ∀ r : Fin 2, ((sub e.succ).hcomAnd.hcom.bank r).bits mpGMWPairZero = some false
  mhSh : ((sub 0).bank 0).bits (mpGMWMultiSlot 3 κ 0 .share) = some a ∧
    ((sub 0).bank 1).bits (mpGMWMultiSlot 3 κ 0 .share) = some false ∧
    ((sub 0).bank 2).bits (mpGMWMultiSlot 3 κ 0 .share) = some false
  pSh : ∀ e ∈ E2,
    ((sub e.succ).hcomAnd.hcom.bank 0).bits (mpGMWPairSlot κ 0 .share) = some a ∧
    ((sub e.succ).hcomAnd.hcom.bank 1).bits (mpGMWPairSlot κ 0 .share) = some false ∧
    ((sub e.succ).hcomAnd.hcom.bank 1).opened (mpGMWPairLinIn κ 0) = some false
  mhMask : ∀ (i v : Fin 3) (k : AuthGMWSyncKind) (r : ℕ), k.inBounds κ → r < κ + 1 →
    ((sub 0).bank i).bits (mpGMWMultiSlot 3 κ 0 (.mask v k r)) = none
  pMask : ∀ e ∈ E2, ∀ (role : Fin 2) (k : AuthGMWSyncKind) (r : ℕ), k.inBounds κ → r < κ + 1 →
    ((sub e.succ).hcomAnd.hcom.bank role).bits (mpGMWPairSlot κ 0 (.mask k r)) = none

private theorem runs_envW0b {cap : ℕ → ℕ} {κ : ℕ} (hcap : 3 ≤ cap κ) (a : Bool)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C12} (hinv : W0aInv cap κ a st sub) :
    AuthGMWRunsUnit cap κ C12 st sub (envW0b κ) (W0bInv cap κ a) := by
  have hw0 : 0 < cap κ := by omega
  have hmul1 := hinv.mul authGMWE01 (by simp)
  have hmul2 := hinv.mul authGMWE02 (by simp)
  have hm : mpGMWMultiSlot 3 κ 0 .share < authGMWMultiCap 3 cap κ := mpGMWMultiSlot_lt hw0 trivial
  have hp : mpGMWPairSlot κ 0 .share < authGMWPairCap cap κ := mpGMWPairSlot_lt hw0 trivial
  have hpA := hinv.p0 authGMWE01 (by simp) 0 .share (by simp) trivial
  have hpB := hinv.p0 authGMWE02 (by simp) 0 .share (by simp) trivial
  unfold envW0b
  refine AuthGMWRunsUnit.step_pure (closeEval_finishInputShare_owner 0 0 false false false false
    hinv.wf zero_notMem_C12 hw0 (by simp [hinv.party, pW0a]) (by simp [hinv.party, pW0a])
    (by simp [hinv.party, pW0a]) (by simp [hinv.party, pW0a])
    (by
      simp only [app_peerA3, peerA3_zero, pairRoleOf_01]
      exact hmul1.1)
    (by
      simp only [app_peerA3]
      exact hmul1.2)
    (by
      simp only [app_peerB3, peerB3_zero, pairRoleOf_02]
      exact hmul2.1)
    (by
      simp only [app_peerB3]
      exact hmul2.2) (hinv.mh0 0 .share trivial)
    (by
      simp only [app_peerA3, peerA3_zero, pairRoleOf_01]
      exact hpA)
    (by
      simp only [app_peerB3, peerB3_zero, pairRoleOf_02]
      exact hpB)) ?_
  simp only [upd_peerA3, upd_peerB3, app_peerA3, app_peerB3, peerA3_zero, pairRoleOf_01,
    peerB3_zero, pairRoleOf_02, hinv.party, pW0a, Function.update_self, Option.getD_some,
    ↓reduceIte,
    Bool.xor_false]
  refine runs_mhCommit ?_ one_mem_C12 hm (by simp [hinv.mh0]) fun _ hwf2 => ?_
  · exact wf_hmUpdOf hinv.wf (wf_hmUpdOf hinv.wf (wf_mhUpdOf hinv.wf hinv.wf 0 _) _ 0 _) _ 0 _
  refine runs_pairCommit authGMWE01 hwf2 one_mem_C12 pairIndex_e01_1 hp (by simp [hinv.p0])
    fun _ hwf3 => ?_
  refine runs_pairOpen authGMWE01 false hwf3 one_mem_C12 pairIndex_e01_1
    (by simp [HComState.allCommitted, mpGMWPairLinIn, hinv.pin])
    (by simp [xorBits, mpGMWPairLinIn, hinv.pin]) fun _ hwf4 => ?_
  refine runs_mhCommit hwf4 two_mem_C12 hm (by simp [hinv.mh0]) fun _ hwf5 => ?_
  refine runs_pairCommit authGMWE02 hwf5 two_mem_C12 pairIndex_e02_2 hp (by simp [hinv.p0])
    fun _ hwf6 => ?_
  refine runs_pairOpen authGMWE02 false hwf6 two_mem_C12 pairIndex_e02_2
    (by simp [HComState.allCommitted, mpGMWPairLinIn, hinv.pin])
    (by simp [xorBits, mpGMWPairLinIn, hinv.pin]) fun _ hwf7 => ?_
  refine AuthGMWRunsUnit.pure ⟨hwf7, by simp [hinv.party, pW0b, pW0a], by simp [hinv.pub],
    ⟨?_, ?_, ?_, ?_⟩, ?_, by simp, ?_, ?_, ?_⟩
  · intro i w sl hw hsl
    fin_cases i <;> simp [Nat.one_le_iff_ne_zero.mp hw, hw, hsl, hinv.fresh.mh]
  · refine E2_cases ?_ ?_ <;> intro r w sl hw hsl <;> fin_cases r <;>
      simp [Nat.one_le_iff_ne_zero.mp hw, hw, hsl, hinv.fresh.bits]
  · refine E2_cases ?_ ?_ <;> intro r w sl hw hsl <;> simp [hw, hsl, hinv.fresh.ands]
  · refine E2_cases ?_ ?_ <;> intro w m hw hm <;> simp [hw, hm, hinv.fresh.muls]
  · refine E2_cases ?_ ?_ <;> intro r <;> fin_cases r <;> simp [hinv.zero]
  · refine E2_cases ?_ ?_ <;> simp
  · intro i v k r hk hr
    fin_cases i <;> simp [hk, hr, hinv.mh0]
  · refine E2_cases ?_ ?_ <;> intro role k r hk hr <;> fin_cases role <;> simp [hk, hr, hinv.p0]


/-! ### Wire `0`: sync checks -/

/-- Wire-0 corrupt-sender sync sub-phase. -/
private def envW0c (κ : ℕ) : ProbOracleComp AuthGMWExecSpec3 Unit := do
  let _ ← authGMWEnvSyncCorruptAll κ 1 0 (by decide) .share 0 false
  let _ ← authGMWEnvSyncCorruptAll κ 2 0 (by decide) .share 0 false
  pure ()

/-- Mark all `κ + 1` sync rounds `(s, 0, k, w, ·)` as verified in `sv`. -/
private def svAdd (κ : ℕ) (s : Fin 3) (k : AuthGMWSyncKind) (w : ℕ)
    (sv : AuthGMWSyncKey 3 → Bool) : AuthGMWSyncKey 3 → Bool := fun sk =>
  if sk.sender = s ∧ sk.verifier = 0 ∧ sk.kind = k ∧ sk.wire = w ∧ sk.round < κ + 1 then true
  else sv sk

/-- Party-`0` local state after `envW0c`. -/
private def pW0c (κ : ℕ) (a : Bool) : AuthGMWPartyState 3 :=
  { pW0b a with syncVerified := svAdd κ 2 .share 0 (svAdd κ 1 .share 0 fun _ => false) }

/-- State after `envW0c`. -/
private structure W0cInv (cap : ℕ → ℕ) (κ : ℕ) (a : Bool) (st : AuthGMWHybridState 3)
    (sub : AuthGMWSubState 3 cap κ C12) : Prop where
  wf : AuthGMWSubWF cap κ C12 sub
  party : st.party 0 = pW0c κ a
  pub : ∀ sk : AuthGMWSyncKey 3, sk.wire ≠ 0 →
    st.pub.syncChallenge sk = none ∧ st.pub.syncResponse sk = none
  fresh : FreshFrom cap κ 1 sub
  zero : ∀ e ∈ E2, ∀ r : Fin 2, ((sub e.succ).hcomAnd.hcom.bank r).bits mpGMWPairZero = some false
  mhSh : ((sub 0).bank 0).bits (mpGMWMultiSlot 3 κ 0 .share) = some a ∧
    ((sub 0).bank 1).bits (mpGMWMultiSlot 3 κ 0 .share) = some false ∧
    ((sub 0).bank 2).bits (mpGMWMultiSlot 3 κ 0 .share) = some false
  pSh : ∀ e ∈ E2,
    ((sub e.succ).hcomAnd.hcom.bank 0).bits (mpGMWPairSlot κ 0 .share) = some a ∧
    ((sub e.succ).hcomAnd.hcom.bank 1).bits (mpGMWPairSlot κ 0 .share) = some false ∧
    ((sub e.succ).hcomAnd.hcom.bank 1).opened (mpGMWPairLinIn κ 0) = some false

private theorem pSh0_of_syncAll {cap : ℕ → ℕ} {κ : ℕ} {s : Fin 3} {hne : s ≠ 0} {a : Bool}
    {sub sub' : AuthGMWSubState 3 cap κ C12} (hfr : SyncAllSubFrame s 0 hne .share 0 sub sub')
    (e : Fin (pairCount 3))
    (h : ((sub e.succ).hcomAnd.hcom.bank 0).bits (mpGMWPairSlot κ 0 .share) = some a ∧
      ((sub e.succ).hcomAnd.hcom.bank 1).bits (mpGMWPairSlot κ 0 .share) = some false ∧
      ((sub e.succ).hcomAnd.hcom.bank 1).opened (mpGMWPairLinIn κ 0) = some false) :
    ((sub' e.succ).hcomAnd.hcom.bank 0).bits (mpGMWPairSlot κ 0 .share) = some a ∧
      ((sub' e.succ).hcomAnd.hcom.bank 1).bits (mpGMWPairSlot κ 0 .share) = some false ∧
      ((sub' e.succ).hcomAnd.hcom.bank 1).opened (mpGMWPairLinIn κ 0) = some false :=
  ⟨(hfr.pairBits e 0 _ fun r hr => by simp [hr]).trans h.1,
    (hfr.pairBits e 1 _ fun r hr => by simp [hr]).trans h.2.1,
    hfr.pairOpened e 1 _ _ (fun r hr ch => by cases ch <;> simp [mpGMWPairLinIn,
      mpGMWPairCheckIds, hr]) h.2.2⟩

private theorem runs_envW0c {cap : ℕ → ℕ} {κ : ℕ} (hcap : 3 ≤ cap κ) (a : Bool)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C12} (hinv : W0bInv cap κ a st sub) :
    AuthGMWRunsUnit cap κ C12 st sub (envW0c κ) (W0cInv cap κ a) := by
  have hw0 : 0 < cap κ := by omega
  have hp1 := hinv.pSh authGMWE01 (by simp)
  have hp2 := hinv.pSh authGMWE02 (by simp)
  unfold envW0c
  refine AuthGMWRunsUnit.bind (runs_authGMWSyncCorruptAll 1 0 (by decide) .share 0 false hinv.wf
    one_mem_C12 zero_notMem_C12 hw0 trivial (fun _ _ => by simp [hinv.pub])
    (fun _ _ => by simp [hinv.pub]) (fun _ _ => by simp [hinv.party, pW0b, pW0a])
    (by simpa [AuthGMWSyncKind.multiSlot] using hinv.mhSh.2.1)
    (by
      rw [findPair_eq_edge3, edge3_10, pairRoleOf_10]
      exact hp1.2.1)
    (fun r hr => hinv.mhMask 1 0 .share r trivial hr)
    (fun r hr => by
      rw [findPair_eq_edge3, edge3_10, pairRoleOf_10]
      exact hinv.pMask _ (by simp) 1 .share r trivial hr))
    fun st2 sub2 ⟨hp2', hpub2, hfr2⟩ => ?_
  have h2e02 : sub2 authGMWE02.succ = sub authGMWE02.succ :=
    hfr2.sess (by
      rw [findPair_eq_edge3, edge3_10]
      exact e01_ne_e02.symm)
  refine AuthGMWRunsUnit.bind (runs_authGMWSyncCorruptAll 2 0 (by decide) .share 0 false hfr2.wf
    two_mem_C12 zero_notMem_C12 hw0 trivial
    (fun r _ => (hpub2 _ (by simp)).1.trans (by simp [hinv.pub]))
    (fun r _ => (hpub2 _ (by simp)).2.trans (by simp [hinv.pub]))
    (fun _ _ => by
      rw [hp2', Function.update_self]
      simp [hinv.party, pW0b, pW0a])
    (by
      rw [hfr2.otherMHBank 2 (by decide)]
      simpa [AuthGMWSyncKind.multiSlot] using hinv.mhSh.2.2)
    (by
      rw [findPair_eq_edge3, edge3_20, pairRoleOf_20, h2e02]
      exact hp2.2.1)
    (fun r hr => by
      rw [hfr2.otherMHBank 2 (by decide)]
      exact hinv.mhMask 2 0 .share r trivial hr)
    (fun r hr => by
      rw [findPair_eq_edge3, edge3_20, pairRoleOf_20, h2e02]
      exact hinv.pMask _ (by simp) 1 .share r trivial hr))
    fun st3 sub3 ⟨hp3', hpub3, hfr3⟩ => AuthGMWRunsUnit.pure ⟨hfr3.wf, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp3', Function.update_self, hp2', Function.update_self, hinv.party]
    rfl
  · intro sk hsk
    have h3 := hpub3 sk (by simp [hsk])
    have h2 := hpub2 sk (by simp [hsk])
    rw [h3.1, h3.2, h2.1, h2.2, hinv.pub]
    exact ⟨rfl, rfl⟩
  · exact (hinv.fresh.of_syncAll hfr2 trivial (by omega)).of_syncAll hfr3 trivial (by omega)
  · refine E2_cases ?_ ?_ <;> intro r <;>
      rw [hfr3.pairBits _ _ _ fun _ _ => by simp, hfr2.pairBits _ _ _ fun _ _ => by simp] <;>
      exact hinv.zero _ (by simp) r
  · refine ⟨?_, ?_, ?_⟩ <;>
      rw [hfr3.mhBits _ _ fun r hr => by simp [hr], hfr2.mhBits _ _ fun r hr => by simp [hr]]
    · exact hinv.mhSh.1
    · exact hinv.mhSh.2.1
    · exact hinv.mhSh.2.2
  · exact E2_cases (pSh0_of_syncAll hfr3 _ (pSh0_of_syncAll hfr2 _ hp1))
      (pSh0_of_syncAll hfr3 _ (pSh0_of_syncAll hfr2 _ hp2))


/-! ### Finalization of input wires -/

private theorem one_sub_pairRoleOf0 {j : Fin 3} (h : (0 : Fin 3) ≠ j) :
    1 - pairRoleOf (0 : Fin 3) j = pairRoleOf j 0 := by
  fin_cases j <;> first | exact absurd rfl h | decide

private theorem runSub_checkPeer_input {cap : ℕ → ℕ} {κ : ℕ} {sub : AuthGMWSubState 3 cap κ C12}
    (j : Fin 3) (h : (0 : Fin 3) ≠ j) (p : AuthGMWPartyState 3) {w : ℕ} {owner : Fin 3}
    (hw : w < cap κ) (hwf : AuthGMWSubWF cap κ C12 sub)
    (hsv : authGMWAllSyncVerified κ p j 0 .share w = true)
    (hcom : ((sub 0).bank j).comDelivered (mpGMWMultiSlot 3 κ w .share, 0) = true)
    (hopen : (0 : Fin 3) = owner →
      ((sub (findPair 0 j h).succ).hcomAnd.hcom.bank (pairRoleOf j 0)).openDelivered
        (mpGMWPairLinIn κ w) = true ∧
      ((sub (findPair 0 j h).succ).hcomAnd.hcom.bank (pairRoleOf j 0)).opened
        (mpGMWPairLinIn κ w) = some false) :
    (AuthGMWRSub3 cap κ C12).runFrom (liftHetMultiParty
      (authGMWCheckPeerWire κ 0 j h p w (.input owner))) (authGMWMkSub sub) =
      pure (true, authGMWMkSub sub) := by
  dsimp only [authGMWCheckPeerWire]
  rw [hsv]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [authGMWRunSub_qMH_bind zero_notMem_C12, mh_queryCommit (sub 0) 0 j _ h hcom]
  dsimp only
  rw [Function.update_eq_self]
  by_cases ho : (0 : Fin 3) = owner
  · obtain ⟨hdel, hop⟩ := hopen ho
    have hlt : (mpGMWPairLinIn κ w).all (· < authGMWPairCap cap κ) = true := by
      simp only [mpGMWPairLinIn, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
        decide_eq_true_eq]
      exact ⟨mpGMWPairSlot_lt hw trivial, mpGMWPairSlot_lt hw trivial⟩
    rw [ite_eq_left ho, authGMWRunSub_qPair_bind h zero_notMem_C12,
      hm_queryOpen _ _ _ _ false (one_sub_pairRoleOf0 h) ((hwf.pairStateCap _).symm ▸ hlt) hdel hop]
    dsimp only
    rw [Function.update_eq_self, authGMWRunSub_pure]
    simp
  · rw [ite_eq_right ho, authGMWRunSub_pure]
    simp

private theorem closeEval_finalizeInput {cap : ℕ → ℕ} {κ w : ℕ} {owner : Fin 3}
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C12} (hw : w < cap κ)
    (hnab : (st.party 0).aborted = false) (hnr : (st.party 0).ready w = false)
    (hsc : (st.party 0).shareCommitted w = true)
    (hcmd : (st.party 0).wireCmd w = some (.input owner))
    (hpeer1 : (AuthGMWRSub3 cap κ C12).runFrom (liftHetMultiParty
      (authGMWCheckPeerWire κ 0 1 (by decide) (st.party 0) w (.input owner)))
      (authGMWMkSub sub) = pure (true, authGMWMkSub sub))
    (hpeer2 : (AuthGMWRSub3 cap κ C12).runFrom (liftHetMultiParty
      (authGMWCheckPeerWire κ 0 2 (by decide) (st.party 0) w (.input owner)))
      (authGMWMkSub sub) = pure (true, authGMWMkSub sub)) :
    Machine.closeEval (((AuthGMWR3 cap κ C12).handle
      (.inr (.inr (.outer (.finalizeWire w (.input owner)))))).run (authGMWMkSt st sub)) =
      PMF.pure (.inr (.inl .ack), authGMWMkSt
        { st with
          party := fun i =>
            if i ∈ C12 then st.party i
            else { st.party i with ready := Function.update (st.party i).ready w true } } sub) := by
  refine closeEval_authGMWNet_pure ?_
  dsimp only [authGMWNetHandle]
  rw [authGMWRunSub_bind, finRange_three]
  simp only [List.foldlM_cons, List.foldlM_nil, authGMWPartyCanFinalize, zero_notMem_C12,
    one_mem_C12, two_mem_C12, decide_eq_true hw, decide_true, hnab, hnr, hsc, hcmd,
    Bool.not_false, Bool.and_self, ↓reduceIte]
  rw [authGMWRunSub_bind, authGMWRunSub_bind, foldlM_finRange3_peers (0 : Fin 3),
    authGMWRunSub_bind, authGMWRunSub_bind]
  dsimp only [peerA3, peerB3]
  rw [hpeer1, pure_bind, authGMWRunSub_pure, pure_bind, authGMWRunSub_bind, hpeer2, pure_bind,
    authGMWRunSub_pure, pure_bind]
  simp only [pure_bind, Bool.and_self, authGMWRunSub_pure, ↓reduceIte]

/-! ### Wire `0`: delivery and finalization -/

/-- Wire-0 delivery and finalization sub-phase. -/
private def envW0d (κ : ℕ) : ProbOracleComp AuthGMWExecSpec3 Unit := do
  let _ ← authGMWEnvMHBack (.deliverCommit 1 (mpGMWMultiSlot 3 κ 0 .share) 0)
  let _ ← authGMWEnvMHBack (.deliverCommit 2 (mpGMWMultiSlot 3 κ 0 .share) 0)
  let _ ← authGMWEnvDelivPairOpen authGMWE01 1 (mpGMWPairLinIn κ 0)
  let _ ← authGMWEnvDelivPairOpen authGMWE02 1 (mpGMWPairLinIn κ 0)
  let _ ← authGMWEnvN (.finalizeWire 0 (.input 0))
  pure ()

/-- Party-`0` local state after `envW0d`. -/
private def pW0d (κ : ℕ) (a : Bool) : AuthGMWPartyState 3 :=
  { pW0c κ a with ready := Function.update (fun _ => false) 0 true }

/-- State after `envW0d`. -/
private structure W0dInv (cap : ℕ → ℕ) (κ : ℕ) (a : Bool) (st : AuthGMWHybridState 3)
    (sub : AuthGMWSubState 3 cap κ C12) : Prop where
  wf : AuthGMWSubWF cap κ C12 sub
  party : st.party 0 = pW0d κ a
  pub : ∀ sk : AuthGMWSyncKey 3, sk.wire ≠ 0 →
    st.pub.syncChallenge sk = none ∧ st.pub.syncResponse sk = none
  fresh : FreshFrom cap κ 1 sub
  zero : ∀ e ∈ E2, ∀ r : Fin 2, ((sub e.succ).hcomAnd.hcom.bank r).bits mpGMWPairZero = some false
  mhSh : ((sub 0).bank 0).bits (mpGMWMultiSlot 3 κ 0 .share) = some a ∧
    ((sub 0).bank 1).bits (mpGMWMultiSlot 3 κ 0 .share) = some false ∧
    ((sub 0).bank 2).bits (mpGMWMultiSlot 3 κ 0 .share) = some false
  pSh : ∀ e ∈ E2,
    ((sub e.succ).hcomAnd.hcom.bank 0).bits (mpGMWPairSlot κ 0 .share) = some a ∧
    ((sub e.succ).hcomAnd.hcom.bank 1).bits (mpGMWPairSlot κ 0 .share) = some false

private theorem runs_envW0d {cap : ℕ → ℕ} {κ : ℕ} (hcap : 3 ≤ cap κ) (a : Bool)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C12} (hinv : W0cInv cap κ a st sub) :
    AuthGMWRunsUnit cap κ C12 st sub (envW0d κ) (W0dInv cap κ a) := by
  have hw0 : 0 < cap κ := by omega
  have hp1 := hinv.pSh authGMWE01 (by simp)
  have hp2 := hinv.pSh authGMWE02 (by simp)
  have hsv : ∀ j : Fin 3, j ≠ 0 → authGMWAllSyncVerified κ (st.party 0) j 0 .share 0 = true := by
    intro j hj
    simp only [authGMWAllSyncVerified, List.all_eq_true, List.mem_range, hinv.party]
    intro r hr
    fin_cases j <;> simp_all [pW0c, svAdd]
  unfold envW0d
  refine runs_mhDelivCommit hinv.wf (by decide) (by simp [hinv.mhSh]) fun _ hwf1 => ?_
  refine runs_mhDelivCommit hwf1 (by decide) (by simp [hinv.mhSh]) fun _ hwf2 => ?_
  refine runs_pairDelivOpen authGMWE01 1 _ hwf2 (by simp [hp1]) fun hwf3 => ?_
  refine runs_pairDelivOpen authGMWE02 1 _ hwf3 (by simp [hp2]) fun hwf4 => ?_
  refine AuthGMWRunsUnit.step_pure (closeEval_finalizeInput hw0 (by simp [hinv.party, pW0c, pW0b,
      pW0a]) (by simp [hinv.party, pW0c, pW0b, pW0a]) (by simp [hinv.party, pW0c, pW0b, pW0a])
      (by simp [hinv.party, pW0c, pW0b, pW0a])
      (runSub_checkPeer_input 1 _ _ hw0 hwf4 (hsv 1 (by decide)) (by simp) fun _ => by
        simp only [app_e01', pairRoleOf_10]
        simp [hp1])
      (runSub_checkPeer_input 2 _ _ hw0 hwf4 (hsv 2 (by decide)) (by simp) fun _ => by
        simp only [app_e02', pairRoleOf_20]
        simp [hp2])) ?_
  refine AuthGMWRunsUnit.pure ⟨hwf4, by simp [hinv.party, pW0d, pW0c, pW0b, pW0a],
    fun sk hsk => hinv.pub sk hsk, ⟨?_, ?_, ?_, ?_⟩, ?_, by simp [hinv.mhSh], ?_⟩
  · intro i w sl hw hsl
    fin_cases i <;> simp [hw, hsl, hinv.fresh.mh]
  · refine E2_cases ?_ ?_ <;> intro r w sl hw hsl <;> fin_cases r <;>
      simp [hw, hsl, hinv.fresh.bits]
  · refine E2_cases ?_ ?_ <;> intro r w sl hw hsl <;> simp [hw, hsl, hinv.fresh.ands]
  · refine E2_cases ?_ ?_ <;> intro w m hw hm <;> simp [hw, hm, hinv.fresh.muls]
  · refine E2_cases ?_ ?_ <;> intro r <;> fin_cases r <;> simp [hinv.zero]
  · exact E2_cases (by simp [hp1]) (by simp [hp2])


/-! ### Wire `1`: input sharing by corrupt party `1` -/

/-- Wire-1 input sub-phase up to the sync checks. -/
private def envW1a (κ : ℕ) (b : Bool) : ProbOracleComp AuthGMWExecSpec3 Unit := do
  let _ ← authGMWEnvP 0 (.commitInput 1 1 false)
  let _ ← authGMWEnvN (.startWire 0 1 (.input 1))
  let _ ← authGMWEnvPairIn authGMWE01 1 (.reqMul (mpGMWMulId κ 1 .input) (mpGMWSpecIn κ 1))
  let _ ← authGMWEnvRunMul authGMWE01 (mpGMWMulId κ 1 .input)
  let _ ← authGMWEnvN (.finishInputShare 0 1)
  let _ ← authGMWEnvMHIn 1 (.commit (mpGMWMultiSlot 3 κ 1 .share) b)
  let _ ← authGMWEnvPairIn authGMWE01 1 (.commit (mpGMWPairSlot κ 1 .share) b)
  let _ ← authGMWEnvMHIn 2 (.commit (mpGMWMultiSlot 3 κ 1 .share) false)
  let _ ← authGMWEnvPairIn authGMWE02 2 (.commit (mpGMWPairSlot κ 1 .share) false)
  pure ()

/-- Party-`0` local state after `envW1a`. -/
private def pW1a (κ : ℕ) (a : Bool) : AuthGMWPartyState 3 :=
  { pW0d κ a with
    wireCmd := Function.update (pW0d κ a).wireCmd 1 (some (.input 1))
    started := Function.update (pW0d κ a).started 1 true
    shareCommitted := Function.update (pW0d κ a).shareCommitted 1 true
    share := Function.update (pW0d κ a).share 1 false }

/-- State after `envW1a`. -/
private structure W1aInv (cap : ℕ → ℕ) (κ : ℕ) (a b : Bool) (st : AuthGMWHybridState 3)
    (sub : AuthGMWSubState 3 cap κ C12) : Prop where
  wf : AuthGMWSubWF cap κ C12 sub
  party : st.party 0 = pW1a κ a
  pub : ∀ sk : AuthGMWSyncKey 3, sk.wire ≠ 0 →
    st.pub.syncChallenge sk = none ∧ st.pub.syncResponse sk = none
  fresh : FreshFrom cap κ 2 sub
  mhSh0 : ((sub 0).bank 0).bits (mpGMWMultiSlot 3 κ 0 .share) = some a ∧
    ((sub 0).bank 1).bits (mpGMWMultiSlot 3 κ 0 .share) = some false ∧
    ((sub 0).bank 2).bits (mpGMWMultiSlot 3 κ 0 .share) = some false
  mhSh1 : ((sub 0).bank 0).bits (mpGMWMultiSlot 3 κ 1 .share) = some false ∧
    ((sub 0).bank 1).bits (mpGMWMultiSlot 3 κ 1 .share) = some b ∧
    ((sub 0).bank 2).bits (mpGMWMultiSlot 3 κ 1 .share) = some false
  pSh : ∀ e ∈ E2,
    ((sub e.succ).hcomAnd.hcom.bank 0).bits (mpGMWPairSlot κ 0 .share) = some a ∧
    ((sub e.succ).hcomAnd.hcom.bank 1).bits (mpGMWPairSlot κ 0 .share) = some false ∧
    ((sub e.succ).hcomAnd.hcom.bank 0).bits (mpGMWPairSlot κ 1 .share) = some false
  pSh1 : ((sub authGMWE01.succ).hcomAnd.hcom.bank 1).bits (mpGMWPairSlot κ 1 .share) = some b ∧
    ((sub authGMWE02.succ).hcomAnd.hcom.bank 1).bits (mpGMWPairSlot κ 1 .share) = some false
  mhMask : ∀ (i v : Fin 3) (k : AuthGMWSyncKind) (r : ℕ), k.inBounds κ → r < κ + 1 →
    ((sub 0).bank i).bits (mpGMWMultiSlot 3 κ 1 (.mask v k r)) = none
  pMask : ∀ e ∈ E2, ∀ (role : Fin 2) (k : AuthGMWSyncKind) (r : ℕ), k.inBounds κ → r < κ + 1 →
    ((sub e.succ).hcomAnd.hcom.bank role).bits (mpGMWPairSlot κ 1 (.mask k r)) = none

private theorem runs_envW1a {cap : ℕ → ℕ} {κ : ℕ} (hcap : 3 ≤ cap κ) (a b : Bool)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C12} (hinv : W0dInv cap κ a st sub) :
    AuthGMWRunsUnit cap κ C12 st sub (envW1a κ b) (W1aInv cap κ a b) := by
  have hw1 : 1 < cap κ := by omega
  have hm1 := hinv.fresh.muls authGMWE01 (by simp) 1 .input le_rfl trivial
  have hz1 := hinv.zero authGMWE01 (by simp)
  have hi1 := hinv.fresh.bits authGMWE01 (by simp)
  have hi2 := hinv.fresh.bits authGMWE02 (by simp)
  have hmLt : mpGMWMulId κ 1 .input < authGMWPairCap cap κ := mpGMWMulId_lt hw1 trivial
  have hm : mpGMWMultiSlot 3 κ 1 .share < authGMWMultiCap 3 cap κ := mpGMWMultiSlot_lt hw1 trivial
  have hp : mpGMWPairSlot κ 1 .share < authGMWPairCap cap κ := mpGMWPairSlot_lt hw1 trivial
  have hc1 : (sub authGMWE01.succ).corrupt = {1} := by
    rw [hinv.wf.pairCor, pairCorrupt_e01_C12]
  unfold envW1a
  refine AuthGMWRunsUnit.step_pure (closeEval_authGMWEnvP_honest zero_notMem_C12 _ st sub) ?_
  refine AuthGMWRunsUnit.step_pure (closeEval_startWire_input_peer 0 1 (by decide) 1 hinv.wf
    zero_notMem_C12 hw1
    (by simp [hinv.party, AuthGMWPartyState.onInput, hw1, pW0d, pW0c, pW0b, pW0a])
    (by simp [hinv.party, AuthGMWPartyState.onInput, hw1, pW0d, pW0c, pW0b, pW0a])
    (by simp [hinv.party, AuthGMWPartyState.onInput, hw1, pW0d, pW0c, pW0b, pW0a])
    (by simp [hinv.party, AuthGMWPartyState.onInput, hw1, pW0d, pW0c, pW0b, pW0a])
    (by simp only [app_e01', pairRoleOf_01, hm1])) ?_
  simp only [upd_e01', app_e01', pairRoleOf_01]
  refine runs_pairReqMul authGMWE01 (wf_pairOf hinv.wf hinv.wf _ _ rfl rfl) one_mem_C12
    pairIndex_e01_1 hmLt (mpGMWSpecIn_inBounds hw1) (by simp [hm1]) fun _ hwf2 => ?_
  refine runs_runMul1 authGMWE01 _ (mpGMWSpecIn κ 1) false false hwf2 (by simp [hc1]) hmLt
    (by simp) (by simp) (by simp [hm1]) (by simp [hm1]) (by simp [hm1]) (by simp [hm1])
    (by simp [hm1]) (by simp [hz1]) (by simp [hz1])
    (by simp [hi1]) (by simp [hi1]) fun hwf3 => ?_
  refine AuthGMWRunsUnit.step_pure (closeEval_finishInputShare_peer 0 1 (by decide) 1 false false
    hwf3 zero_notMem_C12 hw1
    (by simp [hinv.party, AuthGMWPartyState.onInput, hw1, pW0d, pW0c, pW0b, pW0a])
    (by simp [hinv.party, AuthGMWPartyState.onInput, hw1, pW0d, pW0c, pW0b, pW0a])
    (by simp [hinv.party, AuthGMWPartyState.onInput, hw1, pW0d, pW0c, pW0b, pW0a])
    (by simp [hinv.party, AuthGMWPartyState.onInput, hw1, pW0d, pW0c, pW0b, pW0a])
    (by
      simp only [app_e01', pairRoleOf_01]
      simp)
    (by
      simp only [app_e01']
      simp)
    (by simp [hinv.fresh.mh])
    (by
      simp only [app_peerA3, peerA3_zero, pairRoleOf_01]
      simp [hi1])
    (by
      simp only [app_peerB3, peerB3_zero, pairRoleOf_02]
      simp [hi2])
    (by
      simp only [app_e01', pairRoleOf_01]
      simp)) ?_
  simp only [upd_e01', app_e01', upd_peerA3, upd_peerB3, app_peerA3, app_peerB3, pairRoleOf_01,
    peerA3_zero, pairRoleOf_01, peerB3_zero, pairRoleOf_02, ↓reduceIte]
  refine runs_mhCommit ?_ one_mem_C12 hm (by simp [hinv.fresh.mh]) fun _ hwf5 => ?_
  · refine wf_hmUpdOf ?_ ?_ _ 0 _ <;>
      exact wf_hmUpdOf hwf3 (wf_hmUpdOf hwf3 (wf_mhUpdOf hwf3 hwf3 0 _) _ 0 _) _ 0 _
  refine runs_pairCommit authGMWE01 hwf5 one_mem_C12 pairIndex_e01_1 hp (by simp [hi1])
    fun _ hwf6 => ?_
  refine runs_mhCommit hwf6 two_mem_C12 hm (by simp [hinv.fresh.mh]) fun _ hwf7 => ?_
  refine runs_pairCommit authGMWE02 hwf7 two_mem_C12 pairIndex_e02_2 hp (by simp [hi2])
    fun _ hwf8 => ?_
  have hq1 := hinv.pSh authGMWE01 (by simp)
  have hq2 := hinv.pSh authGMWE02 (by simp)
  refine AuthGMWRunsUnit.pure ⟨hwf8,
    by simp [hinv.party, AuthGMWPartyState.onInput, hw1, pW1a, pW0d, pW0c, pW0b, pW0a],
    fun sk hsk => hinv.pub sk hsk, ⟨?_, ?_, ?_, ?_⟩, by simp [hinv.mhSh], by simp,
    E2_cases (by simp [hq1]) (by simp [hq2]), by simp, ?_, ?_⟩
  · intro i w sl hw hsl
    fin_cases i <;> simp [show w ≠ 1 by omega, show 1 ≤ w by omega, hsl, hinv.fresh.mh]
  · refine E2_cases ?_ ?_ <;> intro r w sl hw hsl <;> fin_cases r <;>
      simp [show w ≠ 1 by omega, show 1 ≤ w by omega, hsl, hinv.fresh.bits]
  · refine E2_cases ?_ ?_ <;> intro r w sl hw hsl <;>
      simp [show 1 ≤ w by omega, hsl, hinv.fresh.ands]
  · refine E2_cases ?_ ?_ <;> intro w m hw hm <;>
      simp [show w ≠ 1 by omega, show 1 ≤ w by omega, hm, hinv.fresh.muls]
  · intro i v k r hk hr
    fin_cases i <;> simp [hk, hr, hinv.fresh.mh]
  · refine E2_cases ?_ ?_ <;> intro role k r hk hr <;> fin_cases role <;>
      simp [hk, hr, hinv.fresh.bits]


/-! ### Wire `1`: sync checks, delivery, and finalization -/

/-- Wire-1 corrupt-sender sync sub-phase. -/
private def envW1c (κ : ℕ) (b : Bool) : ProbOracleComp AuthGMWExecSpec3 Unit := do
  let _ ← authGMWEnvSyncCorruptAll κ 1 0 (by decide) .share 1 b
  let _ ← authGMWEnvSyncCorruptAll κ 2 0 (by decide) .share 1 false
  pure ()

/-- Party-`0` local state after `envW1c`. -/
private def pW1c (κ : ℕ) (a : Bool) : AuthGMWPartyState 3 :=
  { pW1a κ a with
    syncVerified := svAdd κ 2 .share 1 (svAdd κ 1 .share 1 (pW1a κ a).syncVerified) }

/-- State after `envW1c` (and, with `pW1d`, after `envW1d`). -/
private structure W1cInv (cap : ℕ → ℕ) (κ : ℕ) (a b : Bool) (p : AuthGMWPartyState 3)
    (st : AuthGMWHybridState 3) (sub : AuthGMWSubState 3 cap κ C12) : Prop where
  wf : AuthGMWSubWF cap κ C12 sub
  party : st.party 0 = p
  pub : ∀ sk : AuthGMWSyncKey 3, sk.wire ≠ 0 → sk.wire ≠ 1 →
    st.pub.syncChallenge sk = none ∧ st.pub.syncResponse sk = none
  fresh : FreshFrom cap κ 2 sub
  mhSh0 : ((sub 0).bank 0).bits (mpGMWMultiSlot 3 κ 0 .share) = some a ∧
    ((sub 0).bank 1).bits (mpGMWMultiSlot 3 κ 0 .share) = some false ∧
    ((sub 0).bank 2).bits (mpGMWMultiSlot 3 κ 0 .share) = some false
  mhSh1 : ((sub 0).bank 0).bits (mpGMWMultiSlot 3 κ 1 .share) = some false ∧
    ((sub 0).bank 1).bits (mpGMWMultiSlot 3 κ 1 .share) = some b ∧
    ((sub 0).bank 2).bits (mpGMWMultiSlot 3 κ 1 .share) = some false
  pSh : ∀ e ∈ E2,
    ((sub e.succ).hcomAnd.hcom.bank 0).bits (mpGMWPairSlot κ 0 .share) = some a ∧
    ((sub e.succ).hcomAnd.hcom.bank 1).bits (mpGMWPairSlot κ 0 .share) = some false ∧
    ((sub e.succ).hcomAnd.hcom.bank 0).bits (mpGMWPairSlot κ 1 .share) = some false
  pSh1 : ((sub authGMWE01.succ).hcomAnd.hcom.bank 1).bits (mpGMWPairSlot κ 1 .share) = some b ∧
    ((sub authGMWE02.succ).hcomAnd.hcom.bank 1).bits (mpGMWPairSlot κ 1 .share) = some false

private theorem runs_envW1c {cap : ℕ → ℕ} {κ : ℕ} (hcap : 3 ≤ cap κ) (a b : Bool)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C12}
    (hinv : W1aInv cap κ a b st sub) :
    AuthGMWRunsUnit cap κ C12 st sub (envW1c κ b) (W1cInv cap κ a b (pW1c κ a)) := by
  have hw1 : 1 < cap κ := by omega
  have hq1 := hinv.pSh authGMWE01 (by simp)
  have hq2 := hinv.pSh authGMWE02 (by simp)
  unfold envW1c
  refine AuthGMWRunsUnit.bind (runs_authGMWSyncCorruptAll 1 0 (by decide) .share 1 b hinv.wf
    one_mem_C12 zero_notMem_C12 hw1 trivial (fun _ _ => (hinv.pub _ (by simp)).1)
    (fun _ _ => (hinv.pub _ (by simp)).2)
    (fun _ _ => by simp [hinv.party, pW1a, pW0d, pW0c, pW0b, pW0a, svAdd])
    (by simpa [AuthGMWSyncKind.multiSlot] using hinv.mhSh1.2.1)
    (by
      rw [findPair_eq_edge3, edge3_10, pairRoleOf_10]
      exact hinv.pSh1.1)
    (fun r hr => hinv.mhMask 1 0 .share r trivial hr)
    (fun r hr => by
      rw [findPair_eq_edge3, edge3_10, pairRoleOf_10]
      exact hinv.pMask _ (by simp) 1 .share r trivial hr))
    fun st2 sub2 ⟨hp2', hpub2, hfr2⟩ => ?_
  have h2e02 : sub2 authGMWE02.succ = sub authGMWE02.succ :=
    hfr2.sess (by
      rw [findPair_eq_edge3, edge3_10]
      exact e01_ne_e02.symm)
  refine AuthGMWRunsUnit.bind (runs_authGMWSyncCorruptAll 2 0 (by decide) .share 1 false hfr2.wf
    two_mem_C12 zero_notMem_C12 hw1 trivial
    (fun r _ => (hpub2 _ (by simp)).1.trans (hinv.pub _ (by simp)).1)
    (fun r _ => (hpub2 _ (by simp)).2.trans (hinv.pub _ (by simp)).2)
    (fun _ _ => by
      rw [hp2', Function.update_self]
      simp [hinv.party, pW1a, pW0d, pW0c, pW0b, pW0a, svAdd])
    (by
      rw [hfr2.otherMHBank 2 (by decide)]
      simpa [AuthGMWSyncKind.multiSlot] using hinv.mhSh1.2.2)
    (by
      rw [findPair_eq_edge3, edge3_20, pairRoleOf_20, h2e02]
      exact hinv.pSh1.2)
    (fun r hr => by
      rw [hfr2.otherMHBank 2 (by decide)]
      exact hinv.mhMask 2 0 .share r trivial hr)
    (fun r hr => by
      rw [findPair_eq_edge3, edge3_20, pairRoleOf_20, h2e02]
      exact hinv.pMask _ (by simp) 1 .share r trivial hr))
    fun st3 sub3 ⟨hp3', hpub3, hfr3⟩ => AuthGMWRunsUnit.pure ⟨hfr3.wf, ?_, ?_,
      (hinv.fresh.of_syncAll hfr2 trivial (by omega)).of_syncAll hfr3 trivial (by omega),
      ?_, ?_, ?_, ?_⟩
  · rw [hp3', Function.update_self, hp2', Function.update_self, hinv.party]
    rfl
  · intro sk h0 h1
    have h3 := hpub3 sk (by simp [h1])
    have h2 := hpub2 sk (by simp [h1])
    rw [h3.1, h3.2, h2.1, h2.2]
    exact hinv.pub sk h0
  · refine ⟨?_, ?_, ?_⟩ <;>
      rw [hfr3.mhBits _ _ fun r hr => by simp [hr], hfr2.mhBits _ _ fun r hr => by simp [hr]]
    exacts [hinv.mhSh0.1, hinv.mhSh0.2.1, hinv.mhSh0.2.2]
  · refine ⟨?_, ?_, ?_⟩ <;>
      rw [hfr3.mhBits _ _ fun r hr => by simp [hr], hfr2.mhBits _ _ fun r hr => by simp [hr]]
    exacts [hinv.mhSh1.1, hinv.mhSh1.2.1, hinv.mhSh1.2.2]
  · refine E2_cases ?_ ?_ <;> refine ⟨?_, ?_, ?_⟩ <;>
      rw [hfr3.pairBits _ _ _ fun r hr => by simp [hr],
        hfr2.pairBits _ _ _ fun r hr => by simp [hr]]
    exacts [hq1.1, hq1.2.1, hq1.2.2, hq2.1, hq2.2.1, hq2.2.2]
  · refine ⟨?_, ?_⟩ <;>
      rw [hfr3.pairBits _ _ _ fun r hr => by simp [hr],
        hfr2.pairBits _ _ _ fun r hr => by simp [hr]]
    exacts [hinv.pSh1.1, hinv.pSh1.2]

/-- Wire-1 delivery and finalization sub-phase. -/
private def envW1d (κ : ℕ) : ProbOracleComp AuthGMWExecSpec3 Unit := do
  let _ ← authGMWEnvMHBack (.deliverCommit 1 (mpGMWMultiSlot 3 κ 1 .share) 0)
  let _ ← authGMWEnvMHBack (.deliverCommit 2 (mpGMWMultiSlot 3 κ 1 .share) 0)
  let _ ← authGMWEnvN (.finalizeWire 1 (.input 1))
  pure ()

/-- Party-`0` local state after `envW1d`. -/
private def pW1d (κ : ℕ) (a : Bool) : AuthGMWPartyState 3 :=
  { pW1c κ a with ready := Function.update (pW1c κ a).ready 1 true }

private theorem runs_envW1d {cap : ℕ → ℕ} {κ : ℕ} (hcap : 3 ≤ cap κ) (a b : Bool)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C12}
    (hinv : W1cInv cap κ a b (pW1c κ a) st sub) :
    AuthGMWRunsUnit cap κ C12 st sub (envW1d κ) (W1cInv cap κ a b (pW1d κ a)) := by
  have hw1 : 1 < cap κ := by omega
  have hsv : ∀ j : Fin 3, j ≠ 0 → authGMWAllSyncVerified κ (st.party 0) j 0 .share 1 = true := by
    intro j hj
    simp only [authGMWAllSyncVerified, List.all_eq_true, List.mem_range, hinv.party]
    intro r hr
    fin_cases j <;> simp_all [pW1c, svAdd]
  have hp : ∀ {X : Prop}, X → (st.party 0).aborted = false ∧ (st.party 0).ready 1 = false ∧
      (st.party 0).shareCommitted 1 = true ∧ (st.party 0).wireCmd 1 = some (.input 1) := by
    intro _ _
    simp [hinv.party, pW1c, pW1a, pW0d, pW0c, pW0b, pW0a]
  unfold envW1d
  refine runs_mhDelivCommit hinv.wf (by decide) (by simp [hinv.mhSh1]) fun _ hwf1 => ?_
  refine runs_mhDelivCommit hwf1 (by decide) (by simp [hinv.mhSh1]) fun _ hwf2 => ?_
  refine AuthGMWRunsUnit.step_pure (closeEval_finalizeInput hw1 (hp trivial).1 (hp trivial).2.1
      (hp trivial).2.2.1 (hp trivial).2.2.2
      (runSub_checkPeer_input 1 _ _ hw1 hwf2 (hsv 1 (by decide)) (by simp) fun h =>
        absurd h (by decide))
      (runSub_checkPeer_input 2 _ _ hw1 hwf2 (hsv 2 (by decide)) (by simp) fun h =>
        absurd h (by decide))) ?_
  have hq1 := hinv.pSh authGMWE01 (by simp)
  have hq2 := hinv.pSh authGMWE02 (by simp)
  refine AuthGMWRunsUnit.pure ⟨hwf2, by simp [hinv.party, pW1d], fun sk h0 h1 => hinv.pub sk h0 h1,
    ⟨?_, ?_, ?_, ?_⟩, by simp [hinv.mhSh0], by simp [hinv.mhSh1],
    E2_cases (by simp [hq1]) (by simp [hq2]), by simp [hinv.pSh1]⟩
  · intro i w sl hw hsl
    fin_cases i <;> simp [hw, hsl, hinv.fresh.mh]
  · refine E2_cases ?_ ?_ <;> intro r w sl hw hsl <;> fin_cases r <;>
      simp [hw, hsl, hinv.fresh.bits]
  · refine E2_cases ?_ ?_ <;> intro r w sl hw hsl <;> simp [hw, hsl, hinv.fresh.ands]
  · refine E2_cases ?_ ?_ <;> intro w m hw hm <;> simp [hw, hm, hinv.fresh.muls]


/-! ### Wire `2`: AND-gate start -/

/-- Sacrifice-slot and mask-slot freshness of wire `2`. -/
structure Fresh2 (cap : ℕ → ℕ) (κ : ℕ) (sub : AuthGMWSubState 3 cap κ C12) : Prop where
  /-- Field `mhSac`. -/
  mhSac : ∀ (i : Fin 3) (t : ℕ), t < κ + 1 →
    ((sub 0).bank i).bits (mpGMWMultiSlot 3 κ 2 (.sacMask t)) = none ∧
    ((sub 0).bank i).bits (mpGMWMultiSlot 3 κ 2 (.sacProd t)) = none ∧
    ((sub 0).bank i).bits (mpGMWMultiSlot 3 κ 2 (.sacCoin t)) = none
  /-- Field `mhMask`. -/
  mhMask : ∀ (i v : Fin 3) (k : AuthGMWSyncKind) (r : ℕ), k.inBounds κ → r < κ + 1 →
    ((sub 0).bank i).bits (mpGMWMultiSlot 3 κ 2 (.mask v k r)) = none
  /-- Field `pSac`. -/
  pSac : ∀ e ∈ E2, ∀ (role : Fin 2) (t : ℕ), t < κ + 1 →
    ((sub e.succ).hcomAnd.hcom.bank role).bits (mpGMWPairSlot κ 2 (.sacMask t)) = none ∧
    ((sub e.succ).hcomAnd.hcom.bank role).bits (mpGMWPairSlot κ 2 (.sacMulAY t)) = none ∧
    ((sub e.succ).hcomAnd.hcom.bank role).bits (mpGMWPairSlot κ 2 (.sacMulYA t)) = none
  /-- Field `pMask`. -/
  pMask : ∀ e ∈ E2, ∀ (role : Fin 2) (k : AuthGMWSyncKind) (r : ℕ), k.inBounds κ → r < κ + 1 →
    ((sub e.succ).hcomAnd.hcom.bank role).bits (mpGMWPairSlot κ 2 (.mask k r)) = none
  /-- Field `pMul`. -/
  pMul : ∀ e ∈ E2, ∀ t : ℕ, t < κ + 1 →
    (sub e.succ).mulSlots (mpGMWMulId κ 2 (.sacAY t)) = {} ∧
    (sub e.succ).mulSlots (mpGMWMulId κ 2 (.sacYA t)) = {}

/-- Wire-2 gate definition, local AND, and corrupt AND/multiplication requests. -/
private def envW2s (κ : ℕ) : ProbOracleComp AuthGMWExecSpec3 Unit := do
  let _ ← authGMWEnvP 0 (.gate 2 (.and 0 1))
  let _ ← authGMWEnvN (.startWire 0 2 (.gate (.and 0 1)))
  let _ ← authGMWEnvMHIn 1 (.commit (mpGMWMultiSlot 3 κ 2 .locAnd) false)
  let _ ← authGMWEnvPairIn authGMWE01 1 (.commit (mpGMWPairSlot κ 2 .locAnd) false)
  let _ ← authGMWEnvPairIn authGMWE01 1
    (.proveAnd (mpGMWPairSlot κ 0 .share) (mpGMWPairSlot κ 1 .share) (mpGMWPairSlot κ 2 .locAnd))
  let _ ← authGMWEnvPairIn authGMWE01 1 (.reqMul (mpGMWMulId κ 2 .ab) (mpGMWSpecAB κ 2 0 1))
  let _ ← authGMWEnvPairIn authGMWE01 1 (.reqMul (mpGMWMulId κ 2 .ba) (mpGMWSpecBA κ 2 0 1))
  let _ ← authGMWEnvMHIn 2 (.commit (mpGMWMultiSlot 3 κ 2 .locAnd) false)
  let _ ← authGMWEnvPairIn authGMWE02 2 (.commit (mpGMWPairSlot κ 2 .locAnd) false)
  let _ ← authGMWEnvPairIn authGMWE02 2
    (.proveAnd (mpGMWPairSlot κ 0 .share) (mpGMWPairSlot κ 1 .share) (mpGMWPairSlot κ 2 .locAnd))
  let _ ← authGMWEnvPairIn authGMWE02 2 (.reqMul (mpGMWMulId κ 2 .ab) (mpGMWSpecAB κ 2 0 1))
  let _ ← authGMWEnvPairIn authGMWE02 2 (.reqMul (mpGMWMulId κ 2 .ba) (mpGMWSpecBA κ 2 0 1))
  pure ()

/-- Party-`0` local state after `envW2s`. -/
private def pW2s (κ : ℕ) (a : Bool) : AuthGMWPartyState 3 :=
  { pW1d κ a with
    wireCmd := Function.update (pW1d κ a).wireCmd 2 (some (.gate (.and 0 1)))
    started := Function.update (pW1d κ a).started 2 true
    locAnd := Function.update (pW1d κ a).locAnd 2 (a && false) }

/-- State after `envW2s`. -/
private structure W2sInv (cap : ℕ → ℕ) (κ : ℕ) (a b : Bool) (st : AuthGMWHybridState 3)
    (sub : AuthGMWSubState 3 cap κ C12) : Prop where
  wf : AuthGMWSubWF cap κ C12 sub
  party : st.party 0 = pW2s κ a
  pub : ∀ sk : AuthGMWSyncKey 3, sk.wire ≠ 0 → sk.wire ≠ 1 →
    st.pub.syncChallenge sk = none ∧ st.pub.syncResponse sk = none
  fresh : Fresh2 cap κ sub
  mhSh0 : ((sub 0).bank 0).bits (mpGMWMultiSlot 3 κ 0 .share) = some a ∧
    ((sub 0).bank 1).bits (mpGMWMultiSlot 3 κ 0 .share) = some false ∧
    ((sub 0).bank 2).bits (mpGMWMultiSlot 3 κ 0 .share) = some false
  mhSh1 : ((sub 0).bank 0).bits (mpGMWMultiSlot 3 κ 1 .share) = some false ∧
    ((sub 0).bank 1).bits (mpGMWMultiSlot 3 κ 1 .share) = some b ∧
    ((sub 0).bank 2).bits (mpGMWMultiSlot 3 κ 1 .share) = some false
  mh0 : ((sub 0).bank 0).bits (mpGMWMultiSlot 3 κ 2 .locAnd) = some (a && false) ∧
    ((sub 0).bank 0).bits (mpGMWMultiSlot 3 κ 2 .share) = none ∧
    ∀ p : Fin 3, ((sub 0).bank 0).bits (mpGMWMultiSlot 3 κ 2 (.cross p)) = none
  mh12 : ∀ s : Fin 3, s ≠ 0 →
    ((sub 0).bank s).bits (mpGMWMultiSlot 3 κ 2 .locAnd) = some false ∧
    ((sub 0).bank s).bits (mpGMWMultiSlot 3 κ 2 .share) = none ∧
    ∀ p : Fin 3, ((sub 0).bank s).bits (mpGMWMultiSlot 3 κ 2 (.cross p)) = none
  pair : ∀ e ∈ E2,
    ((sub e.succ).hcomAnd.hcom.bank 0).bits (mpGMWPairSlot κ 0 .share) = some a ∧
    ((sub e.succ).hcomAnd.hcom.bank 0).bits (mpGMWPairSlot κ 1 .share) = some false ∧
    ((sub e.succ).hcomAnd.hcom.bank 1).bits (mpGMWPairSlot κ 0 .share) = some false ∧
    ((sub e.succ).hcomAnd.hcom.bank 1).bits (mpGMWPairSlot κ 2 .locAnd) = some false ∧
    (∀ r : Fin 2,
      ((sub e.succ).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ 2 .mulAB) = none ∧
      ((sub e.succ).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ 2 .mulBA) = none ∧
      ((sub e.succ).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ 2 .cross) = none ∧
      ((sub e.succ).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ 2 .share) = none) ∧
    (sub e.succ).hcomAnd.andSlots 1 (mpGMWPairSlot κ 2 .locAnd) =
      .pending (mpGMWPairSlot κ 0 .share) (mpGMWPairSlot κ 1 .share) ∧
    (sub e.succ).mulSlots (mpGMWMulId κ 2 .ab) = { req := fun _ => some (mpGMWSpecAB κ 2 0 1) } ∧
    (sub e.succ).mulSlots (mpGMWMulId κ 2 .ba) = { req := fun _ => some (mpGMWSpecBA κ 2 0 1) }
  pSh1 : ((sub authGMWE01.succ).hcomAnd.hcom.bank 1).bits (mpGMWPairSlot κ 1 .share) = some b ∧
    ((sub authGMWE02.succ).hcomAnd.hcom.bank 1).bits (mpGMWPairSlot κ 1 .share) = some false

private theorem runs_envW2s {cap : ℕ → ℕ} {κ : ℕ} (hcap : 3 ≤ cap κ) (a b : Bool)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C12}
    (hinv : W1cInv cap κ a b (pW1d κ a) st sub) :
    AuthGMWRunsUnit cap κ C12 st sub (envW2s κ) (W2sInv cap κ a b) := by
  have hw0 : 0 < cap κ := by omega
  have hw1 : 1 < cap κ := by omega
  have hw2 : 2 < cap κ := by omega
  have hq1 := hinv.pSh authGMWE01 (by simp)
  have hq2 := hinv.pSh authGMWE02 (by simp)
  have hmL : mpGMWMultiSlot 3 κ 2 .locAnd < authGMWMultiCap 3 cap κ := mpGMWMultiSlot_lt hw2 trivial
  have hpL : mpGMWPairSlot κ 2 .locAnd < authGMWPairCap cap κ := mpGMWPairSlot_lt hw2 trivial
  have hab : mpGMWMulId κ 2 .ab < authGMWPairCap cap κ := mpGMWMulId_lt hw2 trivial
  have hba : mpGMWMulId κ 2 .ba < authGMWPairCap cap κ := mpGMWMulId_lt hw2 trivial
  have hp : ∀ {X : Prop}, X →
      ((st.updParty 0 ((st.party 0).onInput (cap κ) 0 (.gate 2 (.and 0 1))).2).party 0).aborted =
        false ∧
      ((st.updParty 0 ((st.party 0).onInput (cap κ) 0 (.gate 2 (.and 0 1))).2).party 0).started 2 =
        false ∧
      ((st.updParty 0 ((st.party 0).onInput (cap κ) 0 (.gate 2 (.and 0 1))).2).party 0).ready 0 =
        true ∧
      ((st.updParty 0 ((st.party 0).onInput (cap κ) 0 (.gate 2 (.and 0 1))).2).party 0).ready 1 =
        true ∧
      ((st.updParty 0 ((st.party 0).onInput (cap κ) 0 (.gate 2 (.and 0 1))).2).party 0).wireCmd 2 =
        some (.gate (.and 0 1)) ∧
      ((st.updParty 0 ((st.party 0).onInput (cap κ) 0 (.gate 2 (.and 0 1))).2).party 0).share 0 =
        a ∧
      ((st.updParty 0 ((st.party 0).onInput (cap κ) 0 (.gate 2 (.and 0 1))).2).party 0).share 1 =
        false := by
    intro _ _
    simp [hinv.party, AuthGMWPartyState.onInput, AuthGMWGateOp.inBounds, hw0, hw1, hw2, pW1d,
      pW1c, pW1a, pW0d, pW0c, pW0b, pW0a]
  unfold envW2s
  refine AuthGMWRunsUnit.step_pure (closeEval_authGMWEnvP_honest zero_notMem_C12 _ st sub) ?_
  refine AuthGMWRunsUnit.step_pure (closeEval_startWire_and 0 2 0 1 hinv.wf zero_notMem_C12 hw2
    hw0 hw1 (by decide) (by decide) (hp trivial).1 (hp trivial).2.1 (hp trivial).2.2.1
    (hp trivial).2.2.2.1 (hp trivial).2.2.2.2.1 (by simp [hinv.fresh.mh])
    (by
      simp only [app_peerA3, peerA3_zero, pairRoleOf_01, (hp trivial).2.2.2.2.2.1,
        (hp trivial).2.2.2.2.2.2]
      simp [hq1, hinv.fresh.bits, hinv.fresh.ands, hinv.fresh.muls])
    (by
      simp only [app_peerB3, peerB3_zero, pairRoleOf_02, (hp trivial).2.2.2.2.2.1,
        (hp trivial).2.2.2.2.2.2]
      simp [hq2, hinv.fresh.bits, hinv.fresh.ands, hinv.fresh.muls])) ?_
  simp only [upd_peerA3, upd_peerB3, app_peerA3, app_peerB3, peerA3_zero, pairRoleOf_01,
    peerB3_zero, pairRoleOf_02, (hp trivial).2.2.2.2.2.1, (hp trivial).2.2.2.2.2.2]
  refine runs_mhCommit ?_ one_mem_C12 hmL (by simp [hinv.fresh.mh]) fun _ hwf1 => ?_
  · refine authGMWSubWF_updPair (authGMWSubWF_updPair (wf_mhUpdOf hinv.wf hinv.wf 0 _) _ ?_ ?_ ?_)
      _ ?_ ?_ ?_ <;>
      first
      | (intro r
         fin_cases r <;> simp [hinv.wf.pairCap, hinv.wf.pairNab])
      | simp [hinv.wf.pairCor]
  refine runs_pairCommit authGMWE01 hwf1 one_mem_C12 pairIndex_e01_1 hpL
    (by simp [hinv.fresh.bits]) fun _ hwf2 => ?_
  refine runs_pairProveAnd authGMWE01 false b hwf2 one_mem_C12 pairIndex_e01_1
    (by simp [hinv.fresh.ands]) (by simp [hq1]) (by simp [hinv.pSh1]) (by simp) fun _ hwf3 => ?_
  refine runs_pairReqMul authGMWE01 hwf3 one_mem_C12 pairIndex_e01_1 hab
    (mpGMWSpecAB_inBounds hw2 hw0 hw1) (by simp [hinv.fresh.muls]) fun _ hwf4 => ?_
  refine runs_pairReqMul authGMWE01 hwf4 one_mem_C12 pairIndex_e01_1 hba
    (mpGMWSpecBA_inBounds hw2 hw0 hw1) (by simp [hinv.fresh.muls]) fun _ hwf5 => ?_
  refine runs_mhCommit hwf5 two_mem_C12 hmL (by simp [hinv.fresh.mh]) fun _ hwf6 => ?_
  refine runs_pairCommit authGMWE02 hwf6 two_mem_C12 pairIndex_e02_2 hpL
    (by simp [hinv.fresh.bits]) fun _ hwf7 => ?_
  refine runs_pairProveAnd authGMWE02 false false hwf7 two_mem_C12 pairIndex_e02_2
    (by simp [hinv.fresh.ands]) (by simp [hq2]) (by simp [hinv.pSh1]) (by simp) fun _ hwf8 => ?_
  refine runs_pairReqMul authGMWE02 hwf8 two_mem_C12 pairIndex_e02_2 hab
    (mpGMWSpecAB_inBounds hw2 hw0 hw1) (by simp [hinv.fresh.muls]) fun _ hwf9 => ?_
  refine runs_pairReqMul authGMWE02 hwf9 two_mem_C12 pairIndex_e02_2 hba
    (mpGMWSpecBA_inBounds hw2 hw0 hw1) (by simp [hinv.fresh.muls]) fun _ hwf10 => ?_
  refine AuthGMWRunsUnit.pure ⟨hwf10, ?_, fun sk h0 h1 => hinv.pub sk h0 h1,
    ⟨?_, ?_, ?_, ?_, ?_⟩, by simp [hinv.mhSh0], by simp [hinv.mhSh1],
    ⟨by simp, by simp [hinv.fresh.mh], fun p => by simp [hinv.fresh.mh]⟩, ?_,
    E2_cases (by simp [hq1, pairUpdate_req_both, hinv.fresh.bits, hinv.fresh.muls])
      (by simp [hq2, pairUpdate_req_both, hinv.fresh.bits, hinv.fresh.muls]), by simp [hinv.pSh1]⟩
  · simp [hinv.party, AuthGMWPartyState.onInput, AuthGMWGateOp.inBounds, hw0, hw1, hw2, pW2s,
      pW1d, pW1c, pW1a, pW0d, pW0c, pW0b, pW0a]
  · intro i t ht
    fin_cases i <;> simp [ht, hinv.fresh.mh]
  · intro i v k r hk hr
    fin_cases i <;> simp [hk, hr, hinv.fresh.mh]
  · refine E2_cases ?_ ?_ <;> intro role t ht <;> fin_cases role <;> simp [ht, hinv.fresh.bits]
  · refine E2_cases ?_ ?_ <;> intro role k r hk hr <;> fin_cases role <;>
      simp [hk, hr, hinv.fresh.bits]
  · refine E2_cases ?_ ?_ <;> intro t ht <;> simp [ht, hinv.fresh.muls]
  · intro s hs
    fin_cases s <;> simp_all [hinv.fresh.mh]


/-- Wire-2 cross-term multiplications and party-`0` AND share. -/
private def envW2t (κ : ℕ) : ProbOracleComp AuthGMWExecSpec3 Unit := do
  let _ ← authGMWEnvRunMul authGMWE01 (mpGMWMulId κ 2 .ab)
  let _ ← authGMWEnvRunMul authGMWE01 (mpGMWMulId κ 2 .ba)
  let _ ← authGMWEnvRunMul authGMWE02 (mpGMWMulId κ 2 .ab)
  let _ ← authGMWEnvRunMul authGMWE02 (mpGMWMulId κ 2 .ba)
  let _ ← authGMWEnvN (.finishAndShare 0 2)
  pure ()

/-- Party-`0` facts after wire `2` is shared (independent of sync progress). -/
structure P0Base (a b : Bool) (p : AuthGMWPartyState 3) : Prop where
  /-- Field `ab`. -/
  ab : p.aborted = false
  /-- Field `rdy2`. -/
  rdy2 : p.ready 2 = false
  /-- Field `cmd2`. -/
  cmd2 : p.wireCmd 2 = some (.gate (.and 0 1))
  /-- Field `st2`. -/
  st2 : p.started 2 = true
  /-- Field `shc2`. -/
  shc2 : p.shareCommitted 2 = true
  /-- Field `sh0`. -/
  sh0 : p.share 0 = a
  /-- Field `sh1`. -/
  sh1 : p.share 1 = false
  /-- Field `sh2`. -/
  sh2 : p.share 2 = (a && b)
  /-- Field `sac`. -/
  sac : ∀ t : ℕ, p.sacStarted (2, t) = false ∧ p.sacProdCommitted (2, t) = false ∧
    p.sacCoinCommitted (2, t) = false ∧ p.sacCoinOpened (2, t) = false ∧
    p.sacDOpened (2, t) = false ∧ p.sacVOpened (2, t) = false ∧ p.sacVerified (2, t) = false

/-- State after `envW2t` (end of `envCollusionWire2Start`). -/
structure W2tInv (cap : ℕ → ℕ) (κ : ℕ) (a b : Bool) (st : AuthGMWHybridState 3)
    (sub : AuthGMWSubState 3 cap κ C12) : Prop where
  /-- Field `wf`. -/
  wf : AuthGMWSubWF cap κ C12 sub
  /-- Field `party`. -/
  party : P0Base a b (st.party 0)
  /-- Field `sv`. -/
  sv : ∀ sk : AuthGMWSyncKey 3, sk.wire = 2 → (st.party 0).syncVerified sk = false
  /-- Field `pub`. -/
  pub : ∀ sk : AuthGMWSyncKey 3, sk.wire ≠ 0 → sk.wire ≠ 1 →
    st.pub.syncChallenge sk = none ∧ st.pub.syncResponse sk = none
  /-- Field `fresh`. -/
  fresh : Fresh2 cap κ sub
  /-- Field `mhSh0`. -/
  mhSh0 : ((sub 0).bank 0).bits (mpGMWMultiSlot 3 κ 0 .share) = some a ∧
    ((sub 0).bank 1).bits (mpGMWMultiSlot 3 κ 0 .share) = some false ∧
    ((sub 0).bank 2).bits (mpGMWMultiSlot 3 κ 0 .share) = some false
  /-- Field `mhSh1`. -/
  mhSh1 : ((sub 0).bank 0).bits (mpGMWMultiSlot 3 κ 1 .share) = some false ∧
    ((sub 0).bank 1).bits (mpGMWMultiSlot 3 κ 1 .share) = some b ∧
    ((sub 0).bank 2).bits (mpGMWMultiSlot 3 κ 1 .share) = some false
  /-- Field `mh0`. -/
  mh0 : ((sub 0).bank 0).bits (mpGMWMultiSlot 3 κ 2 .share) = some (a && b)
  /-- Field `mh12`. -/
  mh12 : ∀ s : Fin 3, s ≠ 0 →
    ((sub 0).bank s).bits (mpGMWMultiSlot 3 κ 2 .locAnd) = some false ∧
    ((sub 0).bank s).bits (mpGMWMultiSlot 3 κ 2 .share) = none ∧
    ∀ p : Fin 3, ((sub 0).bank s).bits (mpGMWMultiSlot 3 κ 2 (.cross p)) = none
  /-- Field `pair`. -/
  pair : ∀ e ∈ E2,
    ((sub e.succ).hcomAnd.hcom.bank 0).bits (mpGMWPairSlot κ 1 .share) = some false ∧
    ((sub e.succ).hcomAnd.hcom.bank 1).bits (mpGMWPairSlot κ 2 .locAnd) = some false ∧
    ((sub e.succ).hcomAnd.hcom.bank 1).bits (mpGMWPairSlot κ 2 .mulAB) = some false ∧
    ((sub e.succ).hcomAnd.hcom.bank 1).bits (mpGMWPairSlot κ 2 .mulBA) = some false ∧
    ((sub e.succ).hcomAnd.hcom.bank 1).bits (mpGMWPairSlot κ 2 .cross) = none ∧
    ((sub e.succ).hcomAnd.hcom.bank 1).bits (mpGMWPairSlot κ 2 .share) = none ∧
    (sub e.succ).hcomAnd.andSlots 1 (mpGMWPairSlot κ 2 .locAnd) =
      .pending (mpGMWPairSlot κ 0 .share) (mpGMWPairSlot κ 1 .share)
  /-- Field `pSh1`. -/
  pSh1 : ((sub authGMWE01.succ).hcomAnd.hcom.bank 1).bits (mpGMWPairSlot κ 1 .share) = some b ∧
    ((sub authGMWE02.succ).hcomAnd.hcom.bank 1).bits (mpGMWPairSlot κ 1 .share) = some false

private theorem runs_envW2t {cap : ℕ → ℕ} {κ : ℕ} (hcap : 3 ≤ cap κ) (a b : Bool)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ C12}
    (hinv : W2sInv cap κ a b st sub) :
    AuthGMWRunsUnit cap κ C12 st sub (envW2t κ) (W2tInv cap κ a b) := by
  have hw2 : 2 < cap κ := by omega
  have hab : mpGMWMulId κ 2 .ab < authGMWPairCap cap κ := mpGMWMulId_lt hw2 trivial
  have hba : mpGMWMulId κ 2 .ba < authGMWPairCap cap κ := mpGMWMulId_lt hw2 trivial
  have hc1 : (sub authGMWE01.succ).corrupt = {1} := by
    rw [hinv.wf.pairCor, pairCorrupt_e01_C12]
  have hc2 : (sub authGMWE02.succ).corrupt = {1} := by
    rw [hinv.wf.pairCor, pairCorrupt_e02_C12]
  obtain ⟨h1a, h1f, h1g, h1L, h1R, h1And, h1AB, h1BA⟩ := hinv.pair authGMWE01 (by simp)
  obtain ⟨h2a, h2f, h2g, h2L, h2R, h2And, h2AB, h2BA⟩ := hinv.pair authGMWE02 (by simp)
  unfold envW2t
  refine runs_runMul1 authGMWE01 _ (mpGMWSpecAB κ 2 0 1) a b hinv.wf hc1 hab (by simp [h1AB])
    (by simp [h1AB]) (by simp [h1AB]) (by simp [h1AB]) (by simp [h1AB]) (by simp [h1AB])
    (by simp [h1AB]) (by simp [h1a]) (by simp [hinv.pSh1]) (by simp [h1R]) (by simp [h1R])
    fun hwf1 => ?_
  refine runs_runMul1 authGMWE01 _ (mpGMWSpecBA κ 2 0 1) false false hwf1 (by simp [hc1]) hba
    (by simp [h1BA]) (by simp [h1BA]) (by simp [h1BA]) (by simp [h1BA]) (by simp [h1BA])
    (by simp [h1BA]) (by simp [h1BA]) (by simp [h1f]) (by simp [h1g]) (by simp [h1R])
    (by simp [h1R]) fun hwf2 => ?_
  refine runs_runMul1 authGMWE02 _ (mpGMWSpecAB κ 2 0 1) a false hwf2 (by simp [hc2]) hab
    (by simp [h2AB]) (by simp [h2AB]) (by simp [h2AB]) (by simp [h2AB]) (by simp [h2AB])
    (by simp [h2AB]) (by simp [h2AB]) (by simp [h2a]) (by simp [hinv.pSh1]) (by simp [h2R])
    (by simp [h2R]) fun hwf3 => ?_
  refine runs_runMul1 authGMWE02 _ (mpGMWSpecBA κ 2 0 1) false false hwf3 (by simp [hc2]) hba
    (by simp [h2BA]) (by simp [h2BA]) (by simp [h2BA]) (by simp [h2BA]) (by simp [h2BA])
    (by simp [h2BA]) (by simp [h2BA]) (by simp [h2f]) (by simp [h2g]) (by simp [h2R])
    (by simp [h2R]) fun hwf4 => ?_
  refine AuthGMWRunsUnit.step_pure (closeEval_finishAndShare 0 2 0 1 (a && b) false
    (false && false) false (a && false) false (false && false) false hwf4 zero_notMem_C12 hw2
    (by simp [hinv.party, pW2s, pW1d, pW1c, pW1a, pW0d, pW0c, pW0b, pW0a])
    (by simp [hinv.party, pW2s])
    (by simp [hinv.party, pW2s, pW1d, pW1c, pW1a, pW0d, pW0c, pW0b, pW0a])
    (by simp [hinv.party, pW2s])
    (by simp [hinv.party, pW2s, hinv.mh0])
    (by simp [peerA3, hinv.mh0]) (by simp [peerB3, hinv.mh0]) (by simp [hinv.mh0])
    (by
      simp only [app_peerA3, peerA3_zero, pairRoleOf_01]
      simp [h1R, h1AB, h1BA])
    (by
      simp only [app_peerB3, peerB3_zero, pairRoleOf_02]
      simp [h2R, h2AB, h2BA])) ?_
  simp only [upd_peerA3, upd_peerB3, app_peerA3, app_peerB3, peerA3_zero, pairRoleOf_01,
    peerB3_zero, pairRoleOf_02]
  have hm1 := hinv.mh12 1 (by decide)
  have hm2 := hinv.mh12 2 (by decide)
  refine AuthGMWRunsUnit.pure
    ⟨wf_hmUpdOf hwf4 (wf_hmUpdOf hwf4 (wf_mhUpdOf hwf4 hwf4 0 _) _ 0 _) _ 0 _,
    ?_, ?_, fun sk h0 h1 => hinv.pub sk h0 h1, ⟨?_, ?_, ?_, ?_, ?_⟩, by simp [hinv.mhSh0],
    by simp [hinv.mhSh1], by simp [hinv.party, pW2s], ?_,
    E2_cases (by simp [h1f, h1L, h1R, h1And]) (by simp [h2f, h2L, h2R, h2And]),
    by simp [hinv.pSh1]⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [hinv.party, pW2s, pW1d, pW1c, pW1a, pW0d, pW0c, pW0b, pW0a]
  · intro sk hsk
    simp [hinv.party, pW2s, pW1d, pW1c, pW1a, pW0d, pW0c, pW0b, pW0a, svAdd, hsk]
  · intro i t ht
    fin_cases i <;> simp [ht, hinv.fresh.mhSac]
  · intro i v k r hk hr
    fin_cases i <;> simp [hk, hr, hinv.fresh.mhMask]
  · refine E2_cases ?_ ?_ <;> intro role t ht <;> fin_cases role <;>
      simp [ht, hinv.fresh.pSac]
  · refine E2_cases ?_ ?_ <;> intro role k r hk hr <;> fin_cases role <;>
      simp [hk, hr, hinv.fresh.pMask]
  · refine E2_cases ?_ ?_ <;> intro t ht <;> simp [ht, hinv.fresh.pMul]
  · intro s hs
    fin_cases s
    · exact absurd rfl hs
    · simpa using hm1
    · simpa using hm2

private theorem envCollusionWire0_eq (κ : ℕ) (a : Bool) :
    envCollusionWire0 κ a =
      (envW0a κ a >>= fun _ => envW0b κ >>= fun _ => envW0c κ >>= fun _ => envW0d κ) := by
  unfold envCollusionWire0 envW0a envW0b envW0c envW0d
  simp only [bind_assoc, pure_bind]

private theorem envCollusionWire1_eq (κ : ℕ) (b : Bool) :
    envCollusionWire1 κ b = (envW1a κ b >>= fun _ => envW1c κ b >>= fun _ => envW1d κ) := by
  unfold envCollusionWire1 envW1a envW1c envW1d
  simp only [bind_assoc, pure_bind]

private theorem envCollusionWire2Start_eq (κ : ℕ) :
    envCollusionWire2Start κ = (envW2s κ >>= fun _ => envW2t κ) := by
  unfold envCollusionWire2Start envW2s envW2t
  simp only [bind_assoc, pure_bind]

/-- The initialization, wire-`0`, wire-`1`, and wire-`2` AND-start phases of
`authGMW3CollusionEnv` drive the initial state of `authGMWProtocol 3 cap` (as used by
`eval_exec_of_authGMWRunsProb`) into `W2tInv`, for any continuation `rest`. -/
theorem runs_envCollusionPrefixStart {cap : ℕ → ℕ} {κ : ℕ} (hcap : 3 ≤ cap κ) (a b : Bool)
    {rest : ProbOracleComp AuthGMWExecSpec3 Unit}
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ C12 → Prop}
    (hrest : ∀ st sub, W2tInv cap κ a b st sub → AuthGMWRunsUnit cap κ C12 st sub rest P) :
    AuthGMWRunsUnit cap κ C12 {}
      (Fin.cases (MultiHComState.init 3 (authGMWMultiCap 3 cap κ))
        (fun e => HComMulState.init (authGMWPairCap cap κ)
          (pairCorrupt (pair0 e) (pair1 e) (pair0_ne_pair1 e) C12)))
      (do
        let _ ← envCollusionInit
        let _ ← envCollusionWire0 κ a
        let _ ← envCollusionWire1 κ b
        let _ ← envCollusionWire2Start κ
        rest) P := by
  refine AuthGMWRunsUnit.bind runs_envCollusionInit fun st0 sub0 h0 => ?_
  rw [envCollusionWire0_eq]
  refine AuthGMWRunsUnit.bind (AuthGMWRunsUnit.bind (runs_envW0a hcap a h0) fun _ _ h =>
    AuthGMWRunsUnit.bind (runs_envW0b hcap a h) fun _ _ h =>
      AuthGMWRunsUnit.bind (runs_envW0c hcap a h) fun _ _ h => runs_envW0d hcap a h)
    fun st1 sub1 h1 => ?_
  rw [envCollusionWire1_eq]
  refine AuthGMWRunsUnit.bind (AuthGMWRunsUnit.bind (runs_envW1a hcap a b h1) fun _ _ h =>
    AuthGMWRunsUnit.bind (runs_envW1c hcap a b h) fun _ _ h => runs_envW1d hcap a b h)
    fun st2 sub2 h2 => ?_
  rw [envCollusionWire2Start_eq]
  exact AuthGMWRunsUnit.bind (AuthGMWRunsUnit.bind (runs_envW2s hcap a b h2) fun _ _ h =>
    runs_envW2t hcap a b h) hrest

end AuthGMWCollusionPrefix

end Cslib.Crypto.Protocols.UC

end
