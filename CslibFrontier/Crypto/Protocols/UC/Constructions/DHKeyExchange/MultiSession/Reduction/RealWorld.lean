/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.MultiSession.Reduction.Defs
import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.MultiSession.Corrupted
import CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.MultiSession.Reduction.Internal
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# Multi-session UC DHKE reduction: all-honest real-world tuple identity

This module proves `eval_exec_dhMultiReal_empty`, identifying the all-honest (`C = ∅`) execution
of `dhMultiReal F gen SID` with the lazy `SSP.parFinLazy` tuple world sampling independent
`dhRealTriple F κ d` tuples per session.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_dhMultiReal_empty`: exact lazy `parFinLazy` `dhRealTriple`
  tuple-world identity for the all-honest real multi-session execution.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open scoped DuplexState DhMultiInternal
open DhMultiInternal

section

variable {F : DecodablePrimeOrderGroupFamily} {gen : ℕ → ProbComp F.Desc}
  {SID : Type} [DecidableEq SID] {κ : ℕ} {d : F.Desc}

private def dhTripleOfExps (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) (e : DhExps) :
    DhTriple :=
  { share0 := shareWord F d e.exp0
    share1 := shareWord F d e.exp1
    key := F.encode d
      (((e.exp0 : ZMod (F.order d)) * (e.exp1 : ZMod (F.order d))) • F.generator d) }

private theorem eval_dhRealTriple_eq_exps (F : DecodablePrimeOrderGroupFamily) (κ : ℕ)
    (d : F.Desc) :
    (dhRealTriple F κ d).eval = (dhResolveExps F κ d none).eval.map (dhTripleOfExps F d) := by
  simp only [dhRealTriple, dhResolveExps, dhTripleOfExps, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.map_bind, PMF.pure_map, shareWord_mod, ZMod.natCast_mod]

@[local simp] private theorem dhFlags_started_setStarted (s : DhFlags) (i j : Fin 2) :
    (s.setStarted i).started j = (j == i || s.started j) := by
  fin_cases i <;> fin_cases j <;> simp

@[local simp] private theorem dhFlags_released_setReleased (s : DhFlags) (i j : Fin 2) :
    (s.setReleased i).released j = (j == i || s.released j) := by
  fin_cases i <;> fin_cases j <;> simp

private theorem authSlot_release_released (s : AuthSlot) :
    s.release.released = (s.released || s.msg.isSome) := by
  cases hm : s.msg <;> cases hr : s.released <;> simp [AuthSlot.release, hm, hr]

private structure RealSessInv (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (eOpt : Option DhExps) (fl : DhFlags) (sess : DhSessionState) (au : DuplexState) : Prop where
  st : ∀ i : Fin 2, fl.started i = sess.started i
  rel : ∀ i : Fin 2, fl.released i = (au.get i).released
  expsEq : eOpt = sess.exps
  noneIdle : eOpt = none → ∀ i : Fin 2, sess.started i = false
  expsLt : ∀ e, eOpt = some e → e.exp0 < F.order d ∧ e.exp1 < F.order d
  slotMsg : ∀ i : Fin 2,
    (au.get i).msg =
      if sess.started i then eOpt.map fun e => shareWord F d (e.get i) else none
  relImp : ∀ i : Fin 2, (au.get i).released = true → sess.started i = true

private theorem RealSessInv.started_some {eOpt : Option DhExps} {fl : DhFlags}
    {sess : DhSessionState} {au : DuplexState}
    (hs : RealSessInv F d eOpt fl sess au) {i : Fin 2} (hi : fl.started i = true) :
    ∃ e, eOpt = some e ∧ e.exp0 < F.order d ∧ e.exp1 < F.order d := by
  have hst : sess.started i = true := (hs.st i).symm.trans hi
  cases h0 : eOpt with
  | none => simp [hs.noneIdle h0 i] at hst
  | some e => exact ⟨e, rfl, hs.expsLt e h0⟩

private theorem RealSessInv.key_preserves {eOpt : Option DhExps} {fl : DhFlags}
    {sess : DhSessionState} {au : DuplexState}
    (hs : RealSessInv F d eOpt fl sess au) (i : Fin 2) {e : DhExps}
    (hl0 : e.exp0 < F.order d) (hl1 : e.exp1 < F.order d)
    (hnone : eOpt = none ∨ eOpt = some e) :
    let res := dhMultiRealKeyStep F d i e sess au
    RealSessInv F d (some e) (fl.setStarted i) res.2.1 res.2.2 := by
  dsimp only [dhMultiRealKeyStep]
  let au₁ := if !sess.started i then
      au.set i ((au.get i).submit (fun _ => true) (shareWord F d (e.get i)))
    else au
  have hst (j : Fin 2) : (fl.setStarted i).started j =
      (if !sess.started i then ({ sess with exps := some e }).setStarted i
       else { sess with exps := some e }).started j := by
    have hsi := hs.st i
    have hsj := hs.st j
    fin_cases i <;> fin_cases j <;> cases h0 : sess.started0 <;> cases h1 : sess.started1 <;>
      simp_all
  have hgetNe {j : Fin 2} (hji : j ≠ i) : au₁.get j = au.get j := by
    dsimp only [au₁]
    split_ifs <;> [exact DuplexState.get_set_of_ne _ hji _; rfl]
  have hrel (j : Fin 2) : (au₁.get j).released = (au.get j).released := by
    by_cases hji : j = i
    · subst hji
      dsimp only [au₁]
      split_ifs
      · cases hm : (au.get j).msg <;> simp [AuthSlot.submit, hm]
      · rfl
    · rw [hgetNe hji]
  have hsome_of_st {j : Fin 2} (hj : sess.started j = true) : eOpt = some e := by
    rcases hnone with h | h
    · simp [hs.noneIdle h j] at hj
    · exact h
  exact
    { st := hst
      rel := fun j => (DhFlags.released_setStarted fl i j).trans ((hs.rel j).trans (hrel j).symm)
      expsEq := by split_ifs <;> simp
      noneIdle := fun h => by simp at h
      expsLt := fun e' he' => by
        obtain rfl := Option.some.inj he'
        exact ⟨hl0, hl1⟩
      slotMsg := fun j => by
        rw [← hst j]
        have hsm := hs.slotMsg j
        by_cases hji : j = i
        · subst hji
          cases hsi : sess.started j with
          | false => simp [AuthSlot.submit, hsm, hsi]
          | true => simp [hsm, hsi, hsome_of_st hsi]
        · change (au₁.get j).msg = _
          rw [hgetNe hji, dhFlags_started_setStarted, beq_false_of_ne hji, Bool.false_or, hs.st j]
          cases hsj : sess.started j with
          | false => simp [hsm, hsj]
          | true => simp [hsm, hsj, hsome_of_st hsj]
      relImp := fun j hr => by
        change (au₁.get j).released = true at hr
        rw [hrel j] at hr
        rw [← hst j, dhFlags_started_setStarted, hs.st j, hs.relImp j hr, Bool.or_true] }

private theorem RealSessInv.key_out_eq {eOpt : Option DhExps} {fl : DhFlags}
    {sess : DhSessionState} {au : DuplexState}
    (hs : RealSessInv F d eOpt fl sess au) (i : Fin 2) {e : DhExps}
    (hl0 : e.exp0 < F.order d) (hl1 : e.exp1 < F.order d)
    (hnone : eOpt = none ∨ eOpt = some e) :
    (if (fl.setStarted i).released (1 - i) then some (.inr (dhTripleOfExps F d e).key)
     else none) = (dhMultiRealKeyStep F d i e sess au).1 := by
  have hinv' := hs.key_preserves i hl0 hl1 hnone
  have hdk : deriveKey F d (e.get i) (shareWord F d (e.get (1 - i))) =
      some (dhTripleOfExps F d e).key := by
    fin_cases i
    · simpa [dhTripleOfExps] using deriveKey_shareWord F d e.exp0 e.exp1
    · change deriveKey F d e.exp1 (shareWord F d e.exp0) =
        some (F.encode d (((e.exp0 : ZMod (F.order d)) * (e.exp1 : ZMod (F.order d))) •
          F.generator d))
      rw [deriveKey_shareWord, mul_comm]
  rw [hinv'.rel (1 - i)]
  change (if ((dhMultiRealKeyStep F d i e sess au).2.2.get (1 - i)).released = true then
      some (.inr (dhTripleOfExps F d e).key) else none) =
    Sum.inr <$> ((dhMultiRealKeyStep F d i e sess au).2.2.get (1 - i)).read.bind
      (deriveKey F d (e.get i))
  cases hr : ((dhMultiRealKeyStep F d i e sess au).2.2.get (1 - i)).released with
  | false => simp [AuthSlot.read, hr]
  | true =>
    simp [AuthSlot.read, hr, hinv'.slotMsg (1 - i), hinv'.relImp (1 - i) hr, hdk]

private theorem RealSessInv.release_step {eOpt : Option DhExps} {fl : DhFlags}
    {sess : DhSessionState} {au : DuplexState}
    (hs : RealSessInv F d eOpt fl sess au) (i : Fin 2) :
    RealSessInv F d eOpt (if fl.started i then fl.setReleased i else fl) sess
      (au.set i (au.get i).release) :=
  { st := fun j => by split_ifs <;> simp [hs.st j]
    rel := fun j => by
      by_cases hji : j = i
      · subst hji
        simp only [DuplexState.get_set_self, authSlot_release_released]
        by_cases hst : fl.started j
        · obtain ⟨e, he, -, -⟩ := hs.started_some hst
          have hmsg : (au.get j).msg = some (shareWord F d (e.get j)) := by
            simp [hs.slotMsg j, ← hs.st j, hst, he]
          simp [hst, hmsg]
        · have hsj : sess.started j = false := (hs.st j).symm.trans (by simp [hst])
          simp [hst, hs.slotMsg j, hsj, hs.rel j]
      · rw [DuplexState.get_set_of_ne _ hji]
        split_ifs <;> simp [beq_false_of_ne hji, hs.rel j]
    expsEq := hs.expsEq
    noneIdle := hs.noneIdle
    expsLt := hs.expsLt
    slotMsg := fun j => by
      by_cases hji : j = i
      · subst hji
        simpa [dhke_simps] using hs.slotMsg j
      · rw [DuplexState.get_set_of_ne _ hji]
        exact hs.slotMsg j
    relImp := fun j hr => by
      by_cases hji : j = i
      · subst hji
        simp only [DuplexState.get_set_self, authSlot_release_released, Bool.or_eq_true] at hr
        rcases hr with hr | hm
        · exact hs.relImp j hr
        · cases hst : sess.started j
          · simp [hs.slotMsg j, hst] at hm
          · rfl
      · rw [DuplexState.get_set_of_ne _ hji] at hr
        exact hs.relImp j hr }

private structure RealEmptyInv (F : DecodablePrimeOrderGroupFamily) {SID : Type} [DecidableEq SID]
    (κ : ℕ) (d : F.Desc) (s0 : SID → Option DhExps) (flMap : List (SID × DhFlags))
    (s2 : DhMultiState F SID × (SID → Option DuplexState)) : Prop where
  secEq : s2.1.secParam = κ
  descEq : s2.1.desc = d
  sess : ∀ sid, RealSessInv F d (s0 sid) ((assocGet flMap sid).getD {})
    ((assocGet s2.1.sessions sid).getD {}) ((s2.2 sid).getD { secParam := κ })

private theorem realEmptyInv_update_noop (sid : SID) {s0 : SID → Option DhExps}
    {flMap : List (SID × DhFlags)} {sm : DhMultiState F SID} {auths : SID → Option DuplexState}
    (hinv : RealEmptyInv F κ d s0 flMap (sm, auths)) :
    RealEmptyInv F κ d s0 flMap
      (sm, Function.update auths sid (some ((auths sid).getD { secParam := κ }))) :=
  ⟨hinv.secEq, hinv.descEq, fun x => by
    by_cases hx : x = sid
    · subst hx
      simpa using hinv.sess x
    · simpa [hx] using hinv.sess x⟩

private theorem realEmptyInv_key_step (i : Fin 2) (sid : SID)
    (s0 : SID → Option DhExps) (flMap : List (SID × DhFlags))
    (sm : DhMultiState F SID) (auths : SID → Option DuplexState)
    (hinv : RealEmptyInv F κ d s0 flMap (sm, auths)) :
    ParFinStep (dhResolveExps F κ d none) (dhMultiMappedOracle F SID (dhTripleOfExps F d) d)
      (dhMultiRealMachine F gen SID κ ∅) (RealEmptyInv F κ d) s0 flMap (sm, auths)
      (.inl (i, ⟨sid, .key⟩)) := by
  have hhandle := dhMultiRealMachine_handle_inl_key F gen κ ∅ (Finset.notMem_empty i) sid sm auths
  rw [hinv.secEq, hinv.descEq] at hhandle
  let fl₁ := ((assocGet flMap sid).getD {}).setStarted i
  refine .inr (.inr ⟨sid,
    fun e => (if fl₁.released (1 - i) then some (.inr (dhTripleOfExps F d e).key) else none,
      assocSet flMap sid fl₁),
    fun e =>
      let res := dhMultiRealKeyStep F d i e ((assocGet sm.sessions sid).getD {})
        ((auths sid).getD { secParam := κ })
      ({ sm with sessions := assocSet sm.sessions sid res.2.1 },
        (Function.update auths sid (some res.2.2) : SID → Option DuplexState)),
    rfl, ?_, fun y hy => ?_⟩)
  · rw [hhandle, eval_dhResolveExps_eq_map_fst_parFinLazy (κ := κ) sid s0 _ (hinv.sess sid).expsEq
      (hinv.sess sid).expsLt, PMF.map_comp]
    refine Probability.PMF.map_congr_on_support _ _ _ fun y hy => ?_
    obtain ⟨-, -, hl0, hl1, hnone⟩ :=
      mem_support_parFinLazy_dhResolveExps (hinv.sess sid).expsEq (hinv.sess sid).expsLt hy
    exact Prod.ext ((hinv.sess sid).key_out_eq i hl0 hl1 hnone).symm <| by
      dsimp only
      rw [hinv.secEq, hinv.descEq]
      rfl
  · obtain ⟨hupd, -, hl0, hl1, hnone⟩ :=
      mem_support_parFinLazy_dhResolveExps (hinv.sess sid).expsEq (hinv.sess sid).expsLt hy
    rw [hupd]
    refine ⟨hinv.secEq, hinv.descEq, fun x => ?_⟩
    by_cases hx : x = sid
    · subst hx
      simpa [fl₁] using (hinv.sess x).key_preserves i hl0 hl1 hnone
    · simpa [hx] using hinv.sess x

private theorem realEmptyInv_duplex_step
    (a : RoutedNetQ 2 (SubSessionInput SID AuthInput) (SubSessionBackdoor SID DuplexBackdoor))
    (s0 : SID → Option DhExps) (flMap : List (SID × DhFlags))
    (sm : DhMultiState F SID) (auths : SID → Option DuplexState)
    (hinv : RealEmptyInv F κ d s0 flMap (sm, auths)) :
    ParFinStep (dhResolveExps F κ d none) (dhMultiMappedOracle F SID (dhTripleOfExps F d) d)
      (dhMultiRealMachine F gen SID κ ∅) (RealEmptyInv F κ d) s0 flMap (sm, auths)
      (.inr (.inr (.inr a))) := by
  have hr := dhMultiRealMachine_handle_inr_inr_inr F gen κ ∅ a sm auths
  rcases a with ⟨i, ⟨sid, x⟩⟩ | ⟨sid, b⟩
  · refine .inl ⟨.inr (.inr (.inl none)), flMap, (sm, auths), rfl, ?_, hinv⟩
    simpa [Finset.notMem_empty] using hr
  · cases b with
    | leak i =>
      let au := (auths sid).getD { secParam := κ }
      let auths' : SID → Option DuplexState := Function.update auths sid (some au)
      have hleak {m : Option (List Bool)} (hm : (au.get i).msg = m) :
          Machine.closeEval (((dhMultiRealMachine F gen SID κ ∅).handle
            (.inr (.inr (.inr (.inr ⟨sid, .leak i⟩))))).run (sm, auths)) =
            PMF.pure ((.inr (.inr (.inr m)) : DhMultiRealR F), (sm, auths')) :=
        hr.trans (congrArg (fun x => PMF.pure ((.inr (.inr (.inr x)) : DhMultiRealR F),
          (sm, auths'))) hm)
      have hs := hinv.sess sid
      by_cases hst : ((assocGet flMap sid).getD {}).started i
      · obtain ⟨e0, hs0, -, -⟩ := hs.started_some hst
        have hmsg : (au.get i).msg = some ((dhTripleOfExps F d e0).share i) := by
          have htri : (dhTripleOfExps F d e0).share i = shareWord F d (e0.get i) := by
            fin_cases i <;> rfl
          rw [htri]
          simpa [au, ← hs.st i, hst, hs0] using hs.slotMsg i
        refine .inr (.inr ⟨sid,
          fun e => (.inr (.inr (.inr (some ((dhTripleOfExps F d e).share i)))), flMap),
          fun _ => (sm, auths'), ?_, ?_, fun y hy => ?_⟩)
        · dsimp only [dhMultiMappedOracle, StateT.run]
          simp [hst]
        · uc_norm [closeEval_parFinLazy_unitResource_some _ sid s0 e0 hs0]
          exact hleak hmsg
        · supp_cases hy [closeEval_parFinLazy_unitResource_some _ sid s0 e0 hs0]
          rw [Function.update_eq_self_iff.mpr hs0.symm]
          exact realEmptyInv_update_noop sid hinv
      · have hstF : ((assocGet sm.sessions sid).getD {}).started i = false :=
          (hs.st i).symm.trans (by simp [hst])
        have hmsg : (au.get i).msg = none := by
          simpa [au, hstF] using hs.slotMsg i
        refine .inl ⟨.inr (.inr (.inr none)), flMap, (sm, auths'), ?_,
          hleak hmsg, realEmptyInv_update_noop sid hinv⟩
        dsimp only [dhMultiMappedOracle, StateT.run]
        simp [hst]
    | release i =>
      let fl := (assocGet flMap sid).getD {}
      let flMap' := if fl.started i then assocSet flMap sid (fl.setReleased i) else flMap
      let au' := ((auths sid).getD { secParam := κ }).set i
        (((auths sid).getD { secParam := κ }).get i).release
      let auths' : SID → Option DuplexState := Function.update auths sid (some au')
      refine .inl ⟨.inr (.inr (.inr none)), flMap', (sm, auths'),
        rfl, hr, ⟨hinv.secEq, hinv.descEq, fun x => ?_⟩⟩
      by_cases hx : x = sid
      · subst hx
        by_cases hst : fl.started i <;>
          simpa [flMap', fl, auths', au', hst] using (hinv.sess x).release_step i
      · by_cases hst : fl.started i <;>
          simpa [flMap', fl, auths', hx, hst] using hinv.sess x

private theorem realEmptyInv_step (s0 : SID → Option DhExps) (flMap : List (SID × DhFlags))
    (sm : DhMultiState F SID) (auths : SID → Option DuplexState)
    (hinv : RealEmptyInv F κ d s0 flMap (sm, auths))
    (q : (Fin 2 × SubSessionInput SID KeGroupInput) ⊕ DhMultiRealQ SID) :
    ParFinStep (dhResolveExps F κ d none) (dhMultiMappedOracle F SID (dhTripleOfExps F d) d)
      (dhMultiRealMachine F gen SID κ ∅) (RealEmptyInv F κ d) s0 flMap (sm, auths) q := by
  rcases q with ⟨i, ⟨sid, inp⟩⟩ | ⟨i, req⟩ | ⟨u | a⟩
  · cases inp with
    | params =>
      refine .inl ⟨some (.inl d), flMap, (sm, auths), rfl, ?_, hinv⟩
      rw [dhMultiRealMachine_handle_inl_params _ _ _ _ (Finset.notMem_empty i) sid (sm, auths),
        Machine.closeEval_pure, hinv.descEq]
    | key => exact realEmptyInv_key_step i sid s0 flMap sm auths hinv
  · refine .inl ⟨.inl none, flMap, (sm, auths), rfl, ?_, hinv⟩
    uc_norm [dhMultiRealMachine_handle_inr_inl F gen κ ∅ i req sm auths]
  · cases u
    refine .inl ⟨.inr (.inl (some d)), flMap, (sm, auths), rfl, ?_, hinv⟩
    rw [dhMultiRealMachine_handle_inr_inr_inl F gen κ ∅ (sm, auths), Machine.closeEval_pure,
      hinv.descEq]
  · exact realEmptyInv_duplex_step a s0 flMap sm auths hinv

private theorem eval_runFrom_dhMultiRealMachine_eq_parFinLazy
    (cont : ProbOracleComp (execSpec 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiRealQ SID) (DhMultiRealR F)) Bool) :
    (Machine.closeEval ((dhMultiRealMachine F gen SID κ ∅).runFrom cont
      ({ secParam := κ, desc := d, sessions := [] }, fun _ => none))).map Prod.fst =
    (Machine.closeEval ((SSP.parFinLazy fun _ : SID =>
      dhUnitResource (dhResolveExps F κ d none)).runFrom
        ((dhMultiMappedOracle F SID (dhTripleOfExps F d) d).runFrom cont [])
        (fun _ => none))).map (fun ((b, _), _) => b) := by
  symm
  exact eval_runFrom_eq_parFinLazy_comp_prob_inv
    (M₀ := dhUnitResource (dhResolveExps F κ d none))
    (dhMultiMappedOracle F SID (dhTripleOfExps F d) d) (dhMultiRealMachine F gen SID κ ∅)
    (RealEmptyInv F κ d)
    (fun s0 flMap s2 hinv q => realEmptyInv_step s0 flMap s2.1 s2.2 hinv q)
    cont (fun _ => none) [] ({ secParam := κ, desc := d, sessions := [] }, fun _ => none)
    { secEq := rfl, descEq := rfl
      sess := fun _ =>
        { st := fun j => by fin_cases j <;> rfl
          rel := fun j => by fin_cases j <;> rfl
          expsEq := rfl
          noneIdle := fun _ j => by fin_cases j <;> rfl
          expsLt := fun _ h => by simp at h
          slotMsg := fun j => by fin_cases j <;> rfl
          relImp := fun j h => by
            fin_cases j <;> simp only [DuplexState.get, Option.getD] at h <;> cases h } }

end

/-- Exact all-honest (`C = ∅`) real-world execution equals the `parFinLazy` `dhRealTriple` tuple
world. -/
theorem eval_exec_dhMultiReal_empty (F : DecodablePrimeOrderGroupFamily)
    (gen : ℕ → ProbComp F.Desc) {SID : Type} [DecidableEq SID] {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool)
      (DhMultiNetQ SID) (DhNetR F) AdvQ AdvR)
    (Z : Environment 2 (SubSessionInput SID KeGroupInput) (F.Desc ⊕ List Bool) AdvQ AdvR)
    (κ : ℕ) (aux : List Bool) :
    (exec (dhMultiReal F gen SID) A ∅ Z κ aux).eval =
      (gen κ).eval.bind fun d =>
        ((SSP.parFinLazy fun _ : SID => dhUnitResource (dhRealTriple F κ d)).run
          ((dhMultiTupleOracle F SID d).link (absorbAdversary ∅ A Z κ aux))).eval := by
  rw [exec_eq_exec_dummy (dhMultiReal F gen SID) A ∅ Z κ aux, exec_dummyAdversary]
  set Z' := absorbAdversary ∅ A Z κ aux
  have hinitR : (dhMultiRealMachine F gen SID κ ∅).init =
      (fun d => (({ secParam := κ, desc := d, sessions := [] } : DhMultiState F SID),
        fun _ => none)) <$> gen κ := by
    uc_norm [dhMultiRealMachine, corruptRouter, dhMultiReal, compose, dhMultiProtocol,
      hybridWrap, IdealFunctionality.multiSessionProtocol, Machine.comp,
      IdealFunctionality.toProtocol, bind_pure_comp]
  rw [Machine.eval_run_eq_bind_closeEval, hinitR]
  uc_norm
  refine Probability.PMF.bind_congr_on_support _ _ _ fun d _ => ?_
  have hstep1 := eval_runFrom_dhMultiRealMachine_eq_parFinLazy (F := F) (gen := gen) (κ := κ)
    (d := d) Z'
  have hstep2 := eval_runFrom_parFinLazy_map_unitResource F d (dhResolveExps F κ d none)
    (dhRealTriple F κ d) (dhTripleOfExps F d) (eval_dhRealTriple_eq_exps F κ d) Z'
    (fun _ => none) (fun _ => none) (fun _ => rfl) []
  rw [eval_parFinLazy_comp_eq_run (dhRealTriple F κ d) (dhMultiTupleOracle F SID d) [] rfl]
  exact hstep1.trans hstep2

end Cslib.Crypto.Protocols.UC
