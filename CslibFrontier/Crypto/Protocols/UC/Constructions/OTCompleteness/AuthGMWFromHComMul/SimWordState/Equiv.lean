/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.SimWordState.Core
import CslibFrontier.Foundations.Data.List.LookupUpdate
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Tactic.SuppCases

/-!
# Exact Execution Equivalence of `authGMW2SimWord` and `authGMW2Sim`

Proves that the word-state simulator `authGMW2SimWord cap` (`AuthGMWFromHComMul.SimWordState.Core`)
produces exactly the same UC execution distribution as the straight-line simulator
`authGMW2Sim cap` (`AuthGMWFromHComMul.Sim`, #1212) against `fAuthGMW 2 cap`, for every static
corruption set, environment, security parameter, and auxiliary input.

Each handler activation of `authGMW2SimWord cap` maps through `AGMWSimWordState.toAGMWSimState` to
the corresponding activation of `authGMW2Sim cap`; the reachable-state invariant is the
prepaid-credit invariant `HComMulWordState.WF` of the shadow `fHComMul` word state, which every
handler output preserves.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_authGMW2SimWord_eq`: exact UC execution equivalence.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability

/-! ### Deterministic backdoor step -/

private theorem stepBackdoor_eq_pure_agmwSim (q : HComMulBackdoor) (t : HComMulState)
    (hq : ∀ mId cs, q ≠ .computeMul mId cs) :
    t.stepBackdoor q = pure (agmwSimStepBackdoor q t) := by
  cases q with
  | computeMul mId cs => exact absurd rfl (hq mId cs)
  | hcomAnd _ => rfl
  | queryMul _ | abortMul _ _ =>
    dsimp only [HComMulState.stepBackdoor, agmwSimStepBackdoor]
    split_ifs <;> rfl
  | commitMulOut mId i =>
    dsimp only [HComMulState.stepBackdoor, agmwSimStepBackdoor, agmwBank]
    by_cases h1 : mId < t.cap <;> simp only [h1, ↓reduceIte]
    by_cases ha : (!(t.mulSlots mId).aborted i) = true <;>
      simp only [ha, Bool.false_eq_true, ↓reduceIte]
    cases (t.mulSlots mId).req 0 <;> rcases (t.mulSlots mId).shares with _ | ⟨_, _⟩ <;> dsimp only
    split_ifs <;> rfl
  | deliverMul mId _ =>
    dsimp only [HComMulState.stepBackdoor, agmwSimStepBackdoor, agmwBank]
    split_ifs <;> try rfl
    cases (t.mulSlots mId).req 0 <;> rcases (t.mulSlots mId).shares with _ | ⟨_, _⟩ <;> dsimp only
    exact (apply_ite (pure : _ → ProbComp _) _ _ _).symm

private theorem agmwSimShares_eq (s : HComMulWordState) (a b cs : Bool) :
    (if s.corrupt0 = true then (cs, cs ^^ (a && b))
      else if s.corrupt1 = true then (cs ^^ (a && b), cs) else (false, false)) =
      if s.toHComMulState.corrupt = ∅ then (false, false)
      else s.toHComMulState.corruptMulShares a b cs := by
  have e := HComMulWordState.corruptSet_eq_empty_iff s
  have m0 := HComMulWordState.mem_corruptSet_zero s
  have m1 := HComMulWordState.mem_corruptSet_one s
  dsimp only [HComMulWordState.toHComMulState, HComMulState.corruptMulShares]
  rcases hc0 : s.corrupt0 <;> rcases hc1 : s.corrupt1 <;> simp_all

private theorem agmwSimStepBackdoorWord_computeMul (s : HComMulWordState) (mId : ℕ) (cs : Bool) :
    Prod.map id HComMulWordState.toHComMulState
        (agmwSimStepBackdoorWord (.computeMul mId cs) s) =
      agmwSimStepBackdoor (.computeMul mId cs) s.toHComMulState := by
  have hb : ∀ j id, (agmwBank s.toHComMulState j).bits id =
      (s.hcomAnd.hcom.bank j).bits.lookup id := HComMulWordState.toHComMulState_bank_bits s
  have hr : ∀ j, (s.toHComMulState.mulSlots mId).req j =
      if j = 0 then s.req0.lookup mId else s.req1.lookup mId := fun j => by fin_cases j <;> rfl
  have ha : ∀ j, (s.toHComMulState.mulSlots mId).aborted j =
      if j = 0 then s.flags.abort0.contains mId else s.flags.abort1.contains mId := fun _ => rfl
  have hsh : (s.toHComMulState.mulSlots mId).shares = s.flags.shares.lookup mId := rfl
  dsimp only [agmwSimStepBackdoorWord, agmwSimStepBackdoor, agmwSimComputeMulWord, Prod.map]
  simp only [HComMulWordState.toHComMulState_cap, hb, hr, ha, hsh, HCom2WordState.bank,
    ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
  by_cases hlt : mId < s.cap
  · by_cases hrest : ((s.flags.shares.lookup mId).isNone &&
        !(s.flags.abort0.contains mId && s.flags.abort1.contains mId)) = true
    · simp only [hlt, decide_true, Bool.true_and, hrest, ↓reduceIte]
      rcases s.req0.lookup mId with _ | sp0 <;> rcases s.req1.lookup mId with _ | sp1 <;> try rfl
      by_cases heq : sp0 = sp1
      · subst heq
        simp only [↓reduceIte]
        rcases s.hcomAnd.hcom.bank0.bits.lookup sp0.idA with _ | a <;>
          rcases s.hcomAnd.hcom.bank1.bits.lookup sp0.idB with _ | b <;> try rfl
        simp only [id, HComMulWordState.toHComMulState_addShares, agmwSimShares_eq]
        rfl
      · simp only [heq, ↓reduceIte, id]
    · simp only [hlt, decide_true, Bool.true_and, hrest, Bool.false_eq_true, ↓reduceIte, id]
  · simp only [hlt, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, id]

private theorem agmwSimStepBackdoorWord_toHComMulState (q : HComMulBackdoor) (s : HComMulWordState)
    (hwf : s.WF) :
    Prod.map id HComMulWordState.toHComMulState (agmwSimStepBackdoorWord q s) =
      agmwSimStepBackdoor q s.toHComMulState := by
  by_cases hq : ∃ mId cs, q = .computeMul mId cs
  · obtain ⟨mId, cs, rfl⟩ := hq
    exact agmwSimStepBackdoorWord_computeMul s mId cs
  · simp only [not_exists] at hq
    have h1 := HComMulWordState.eval_stepBackdoor_toHComMulState q s hwf
    have h2 : s.stepBackdoor q = pure (s.stepBackdoorWith false q) := by
      cases q <;> first | exact absurd rfl (hq _ _) | rfl
    have h3 : agmwSimStepBackdoorWord q s = s.stepBackdoorWith false q := by
      cases q <;> first | exact absurd rfl (hq _ _) | rfl
    rw [stepBackdoor_eq_pure_agmwSim q _ hq, h2, ProbComp.eval_pure, PMF.pure_map,
      ProbComp.eval_pure] at h1
    rw [h3]
    have hA := (PMF.mem_support_pure_iff
      (Prod.map id HComMulWordState.toHComMulState (s.stepBackdoorWith false q)) _).mpr rfl
    rw [h1] at hA
    exact (PMF.mem_support_pure_iff _ _).mp hA

private theorem routedPure_agmwSimWord_toHComMulState (C : Finset (Fin 2))
    (subQ : RoutedNetQ 2 HComMulInput HComMulBackdoor) (s : HComMulWordState) (hwf : s.WF) :
    Prod.map id HComMulWordState.toHComMulState
        (routedPure C HComMulWordState.stepInput agmwSimStepBackdoorWord subQ s) =
      routedPure C HComMulState.stepInput agmwSimStepBackdoor subQ s.toHComMulState := by
  rcases subQ with ⟨i, x⟩ | bq
  · rw [routedPure_inl, routedPure_inl]
    have h := HComMulWordState.stepInput_toHComMulState i x s
    split_ifs
    · rw [← h]
      rfl
    · rfl
  · rw [routedPure_inr, routedPure_inr, ← agmwSimStepBackdoorWord_toHComMulState bq s hwf]
    rfl

/-! ### `WF` preservation -/

private theorem wf_agmwSetBankOpenedWord {hm : HComMulWordState} (hwf : hm.WF) (i : Fin 2)
    (ids : List ℕ) (v : Bool) : (agmwSetBankOpenedWord hm i ids v).WF := by
  intro mId sp j h1 h2
  refine hwf mId sp j h1 ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
    simpa [agmwSetBankOpenedWord, HComAndWordState.setBankOpened, HCom2WordState.setBankOpened,
      HCom2WordState.setBank, HCom2WordState.bank] using h2

private theorem wf_agmwSimProveAndWord {hm : HComMulWordState} (hwf : hm.WF) (i : Fin 2)
    (idA idB idD : ℕ) : (agmwSimProveAndWord i idA idB idD hm).WF := by
  dsimp only [agmwSimProveAndWord]
  split_ifs <;> exact hwf

private theorem wf_agmwSimCommitWord {hm : HComMulWordState} (hwf : hm.WF) (i : Fin 2) (id : ℕ) :
    (agmwSimCommitWord i id hm).WF :=
  HComMulWordState.wf_stepInput hm hwf i _

private theorem wf_agmwSimStepBackdoorWord {hm : HComMulWordState} (hwf : hm.WF)
    (q : HComMulBackdoor) : (agmwSimStepBackdoorWord q hm).2.WF := by
  cases q with
  | computeMul mId cs =>
    dsimp only [agmwSimStepBackdoorWord, agmwSimComputeMulWord]
    repeat' (first | exact hwf | split)
  | _ => exact HComMulWordState.wf_stepBackdoorWith hm hwf false _

private theorem wf_agmwSimStartWireBodyWord {s : AGMWSimWordState} (hwf : s.hm.WF) (i : Fin 2)
    (w : ℕ) (op : AuthGMWWireOp 2) : (agmwSimStartWireBodyWord i w op s).hm.WF := by
  dsimp only [agmwSimStartWireBodyWord]
  split_ifs
  · exact HComMulWordState.wf_stepInput _ (HComMulWordState.wf_stepInput _
      (wf_agmwSimProveAndWord (wf_agmwSimCommitWord hwf _ _) _ _ _ _) _ _) _ _
  · exact wf_agmwSetBankOpenedWord (wf_agmwSimCommitWord hwf _ _) _ _ _
  · exact wf_agmwSimCommitWord hwf _ _

private theorem wf_agmwSimNetWord_pure {s : AGMWSimWordState} (hwf : s.hm.WF) (c : ℕ)
    (C : Finset (Fin 2)) (i : Fin 2) (w : ℕ) (r : Fin 2) (d : Bool) :
    (agmwSimInitZeroWord C i s).hm.WF ∧ (agmwSimFinishAndShareWord c C i w s).hm.WF ∧
      (agmwSimSendOpenStateWord w r d s).hm.WF := by
  refine ⟨?_, ?_, wf_agmwSetBankOpenedWord hwf _ _ _⟩
  · dsimp only [agmwSimInitZeroWord]
    split_ifs
    · exact wf_agmwSimCommitWord hwf _ _
    · exact hwf
  · dsimp only [agmwSimFinishAndShareWord]
    split_ifs
    · exact wf_agmwSetBankOpenedWord (wf_agmwSimCommitWord hwf _ _) _ _ _
    · exact hwf

private theorem allOut_agmwSimNetWord (c : ℕ) (C : Finset (Fin 2)) (q : AGMWNetQ)
    {s : AGMWSimWordState} (hwf : s.hm.WF) :
    AllOut (fun s' : AGMWSimWordState => s'.hm.WF) (agmwSimNetWord c C q s) := by
  have hp := wf_agmwSimNetWord_pure hwf c C
  intro y hy
  cases q with
  | initZero i => exact (OracleComp.eq_of_mem_supportWith_pure hy) ▸ (hp i 0 0 false).1
  | finishAndShare i w => exact (OracleComp.eq_of_mem_supportWith_pure hy) ▸ (hp i w 0 false).2.1
  | startWire i w op =>
    dsimp only [agmwSimNetWord, agmwSimStartWireWord] at hy
    supp_cases hy <;> (try split_ifs) <;>
      first | exact hwf | exact wf_agmwSimStartWireBodyWord hwf _ _ _
  | finalizeWire w op =>
    dsimp only [agmwSimNetWord, agmwSimFinalizeWireWord, agmwSubmitCorruptVoteWord] at hy
    supp_cases hy <;> exact hwf
  | startOpen i w r =>
    dsimp only [agmwSimNetWord, agmwSimStartOpenWord] at hy
    supp_cases hy <;> (try split_ifs) <;>
      first | exact hwf | exact HComMulWordState.wf_stepInput _ hwf _ _
  | sendOpen w r =>
    dsimp only [agmwSimNetWord, agmwSimSendOpenWord] at hy
    supp_cases hy <;> first | exact hwf | exact (hp 0 w r _).2.2
  | finalizeOpen w r =>
    dsimp only [agmwSimNetWord, agmwSimFinalizeOpenWord] at hy
    supp_cases hy <;> exact hwf
  | abort =>
    dsimp only [agmwSimNetWord, agmwSimAbortWord] at hy
    supp_cases hy <;> exact hwf

/-! ### Network handler equivalence -/

private theorem stepInput_toH (hm : HComMulWordState) (i : Fin 2) (x : HComMulInput) :
    hm.toHComMulState.stepInput i x =
      ((hm.stepInput i x).1, (hm.stepInput i x).2.toHComMulState) :=
  (HComMulWordState.stepInput_toHComMulState i x hm).symm

private theorem contains_cons_upd2 (l : List (ℕ × Fin 2)) (w : ℕ) (r : Fin 2) :
    (fun w' r' => ((w, r) :: l).contains (w', r')) =
      agmwUpd2 (fun w' r' => l.contains (w', r')) w r true := by
  funext w' r'
  by_cases he : w' = w <;> by_cases hr : r' = r <;> simp [agmwUpd2, he, hr]

private theorem toAGMWPartyState_updates (p : AGMWPartyWordState) (w : ℕ) (op : AuthGMWWireOp 2)
    (r : Fin 2) (b : Bool) :
    ({ p with wireCmd := (w, op) :: p.wireCmd, started := w :: p.started } :
        AGMWPartyWordState).toAGMWPartyState =
      { p.toAGMWPartyState with
        wireCmd := Function.update p.toAGMWPartyState.wireCmd w (some op)
        started := Function.update p.toAGMWPartyState.started w true } ∧
    ({ p with
        wireCmd := (w, op) :: p.wireCmd
        started := w :: p.started
        shareCommitted := w :: p.shareCommitted } : AGMWPartyWordState).toAGMWPartyState =
      { p.toAGMWPartyState with
        wireCmd := Function.update p.toAGMWPartyState.wireCmd w (some op)
        started := Function.update p.toAGMWPartyState.started w true
        shareCommitted := Function.update p.toAGMWPartyState.shareCommitted w true } ∧
    ({ p with shareCommitted := w :: p.shareCommitted } : AGMWPartyWordState).toAGMWPartyState =
      { p.toAGMWPartyState with
        shareCommitted := Function.update p.toAGMWPartyState.shareCommitted w true } ∧
    ({ p with openStarted := (w, r) :: p.openStarted } : AGMWPartyWordState).toAGMWPartyState =
      { p.toAGMWPartyState with
        openStarted := agmwUpd2 p.toAGMWPartyState.openStarted w r true } ∧
    ({ p with openSent := (w, r) :: p.openSent } : AGMWPartyWordState).toAGMWPartyState =
      { p.toAGMWPartyState with openSent := agmwUpd2 p.toAGMWPartyState.openSent w r true } ∧
    ({ p with opened := (w, b) :: p.opened } : AGMWPartyWordState).toAGMWPartyState =
      { p.toAGMWPartyState with
        opened := Function.update p.toAGMWPartyState.opened w (some b) } := by
  have hl := Cslib.ForMathlib.List.lookup_cons_eq_functionUpdate (β := AuthGMWWireOp 2) w op
  have hc := Cslib.ForMathlib.List.contains_cons_eq_functionUpdate w
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact agmwPartyState_eq (hl _) rfl rfl rfl (hc _) rfl rfl rfl rfl rfl rfl rfl
  · exact agmwPartyState_eq (hl _) rfl rfl rfl (hc _) (hc _) rfl rfl rfl rfl rfl rfl
  · exact agmwPartyState_eq rfl rfl rfl rfl rfl (hc _) rfl rfl rfl rfl rfl rfl
  · exact agmwPartyState_eq rfl rfl rfl rfl rfl rfl rfl rfl (contains_cons_upd2 _ _ _) rfl rfl rfl
  · exact agmwPartyState_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl (contains_cons_upd2 _ _ _) rfl rfl
  · exact agmwPartyState_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (Cslib.ForMathlib.List.lookup_cons_eq_functionUpdate _ _ _) rfl

private theorem toAGMWSimState_startWireBody (i : Fin 2) (w : ℕ) (op : AuthGMWWireOp 2)
    (s : AGMWSimWordState) :
    (agmwSimStartWireBodyWord i w op s).toAGMWSimState =
      agmwSimStartWireBody i w op s.toAGMWSimState := by
  have hrq : ∀ (h : HComMulWordState) mId sp,
      ((h.stepInput i (.reqMul mId sp)).2).toHComMulState =
        (h.toHComMulState.stepInput i (.reqMul mId sp)).2 := fun h _ _ => by rw [stepInput_toH]
  have hp := toAGMWPartyState_updates (s.parties.partyList i) w op 0 false
  dsimp only [agmwSimStartWireBodyWord, agmwSimStartWireBody]
  cases has : agmwAsAnd op with
  | some ws =>
    obtain ⟨w₁, w₂⟩ := ws
    simp only [Option.isSome_some, Option.getD_some, ↓reduceIte, AGMWSimWordState.toAGMWSimState,
      toAGMW2HybridState_setParty, hrq, toHComMulState_agmwSimProveAndWord,
      toHComMulState_agmwSimCommitWord, hp.1]
    rfl
  | none =>
    cases hg : agmwGateOpen i w op <;>
      simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ↓reduceIte,
        Option.getD_some, AGMWSimWordState.toAGMWSimState,
        toAGMW2HybridState_setParty, toHComMulState_agmwSimCommitWord,
        toHComMulState_agmwSetBankOpenedWord, hp.2.1] <;>
      rfl

private theorem toAGMWSimState_sendOpenState (w : ℕ) (r : Fin 2) (d : Bool)
    (s : AGMWSimWordState) :
    (agmwSimSendOpenStateWord w r d s).toAGMWSimState =
      agmwSimSendOpenState w r d s.toAGMWSimState := by
  simp only [agmwSimSendOpenStateWord, agmwSimSendOpenState, AGMWSimWordState.toAGMWSimState,
    toAGMW2HybridState_setParty, toHComMulState_agmwSetBankOpenedWord,
    (toAGMWPartyState_updates (s.parties.partyList (1 - r)) w (.input 0) r false).2.2.2.2.1]
  rfl

private theorem agmwCanFinalizeWord_eq (c : ℕ) (i : Fin 2) (p : AGMWPartyWordState)
    (hm : HComMulWordState) (w : ℕ) (op : AuthGMWWireOp 2) :
    agmwCanFinalizeWord c i p hm w op =
      agmwCanFinalizePure c i p.toAGMWPartyState hm.toHComMulState w op := by
  dsimp only [agmwCanFinalizeWord, agmwCanFinalizePure]
  rw [(agmwGuards_toAGMWPartyState c p w 0 op).2.2.1]
  split_ifs
  · dsimp only [agmwCheckPeerWord, agmwCheckPeerPure]
    simp only [stepInput_toH]
    rcases agmwAsAnd op with _ | ⟨w₁, w₂⟩
    · rcases agmwGateOpen (1 - i) w op with _ | ⟨ids, exp⟩ <;> rfl
    · rfl
  · rfl

private theorem agmwSubmitCorruptVoteWord_eq (C : Finset (Fin 2)) (hm : HComMulWordState) (w : ℕ)
    (op : AuthGMWWireOp 2) :
    agmwSubmitCorruptVoteWord C hm w op = agmwSubmitCorruptVote C hm.toHComMulState w op := by
  have hv : ∀ j, agmwCorruptVoteWord hm j w op = agmwCorruptVote hm.toHComMulState j w op := by
    intro j
    cases op <;> simp [agmwCorruptVoteWord, agmwCorruptVote, agmwBank,
      HComMulWordState.toHComMulState_bank_bits]
  simp only [agmwSubmitCorruptVoteWord, agmwSubmitCorruptVote, hv]

private theorem toAGMWSimState_party (s : AGMWSimWordState) (i : Fin 2) :
    s.toAGMWSimState.party i = (s.parties.partyList i).toAGMWPartyState := rfl

private theorem toAGMWSimState_hm (s : AGMWSimWordState) :
    s.toAGMWSimState.hm = s.hm.toHComMulState := rfl

private theorem toAGMWPartyState_zeroCommitted (p : AGMWPartyWordState) :
    p.toAGMWPartyState.zeroCommitted = p.zeroCommitted := rfl

private theorem toAGMWPartyState_wireCmd (p : AGMWPartyWordState) (w : ℕ) :
    p.toAGMWPartyState.wireCmd w = p.wireCmd.lookup w := rfl

private theorem agmwSimNetWord_map_initZero (c : ℕ) (C : Finset (Fin 2)) (i : Fin 2)
    (s : AGMWSimWordState) :
    AGMWSimWordState.toAGMWSimState <$> agmwSimNetWord c C (.initZero i) s =
      agmwSimNet c C (.initZero i) s.toAGMWSimState := by
  dsimp only [agmwSimNetWord, agmwSimNet, agmwSimInitZeroWord]
  simp only [map_pure, toAGMWSimState_party, toAGMWPartyState_zeroCommitted]
  by_cases hi : i ∈ C
  · simp only [hi, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · by_cases hz : (s.parties.partyList i).zeroCommitted = true
    · simp only [hi, hz, decide_false, Bool.not_true, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte]
    · simp only [Bool.not_eq_true] at hz
      simp only [hi, hz, decide_false, Bool.not_false, Bool.and_self, ↓reduceIte,
        AGMWSimWordState.toAGMWSimState, toAGMW2HybridState_setParty,
        toHComMulState_agmwSimCommitWord]
      rfl

private theorem agmwSimNetWord_map_startWire (c : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (w : ℕ)
    (op : AuthGMWWireOp 2) (s : AGMWSimWordState) :
    AGMWSimWordState.toAGMWSimState <$> agmwSimNetWord c C (.startWire i w op) s =
      agmwSimNet c C (.startWire i w op) s.toAGMWSimState := by
  dsimp only [agmwSimNetWord, agmwSimNet, agmwSimStartWireWord]
  by_cases hi : i ∈ C
  · simp only [hi, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      map_pure]
  · simp only [hi, decide_false, Bool.not_false, Bool.true_and, ↓reduceIte, toAGMWSimState_party,
      ← (agmwGuards_toAGMWPartyState c (s.parties.partyList i) w 0 op).1]
    split_ifs
    · simp only [map_bind, map_pure]
      refine congrArg (qAGMWIdealBack (.queryWire w op) >>= ·) (funext fun br => ?_)
      split_ifs
      · exact congrArg pure (toAGMWSimState_startWireBody i w op s)
      · rfl
    · rw [map_pure]

private theorem agmwSimNetWord_map_finishAndShare (c : ℕ) (C : Finset (Fin 2)) (i : Fin 2)
    (w : ℕ) (s : AGMWSimWordState) :
    AGMWSimWordState.toAGMWSimState <$> agmwSimNetWord c C (.finishAndShare i w) s =
      agmwSimNet c C (.finishAndShare i w) s.toAGMWSimState := by
  dsimp only [agmwSimNetWord, agmwSimNet, agmwSimFinishAndShareWord]
  simp only [map_pure, toAGMWSimState_party, toAGMWSimState_hm, toAGMWPartyState_wireCmd,
    stepInput_toH, ← (agmwGuards_toAGMWPartyState c (s.parties.partyList i) w 0 (.input 0)).2.1]
  by_cases hi : i ∈ C
  · simp only [hi, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  by_cases hgd : agmwFinishAndGuardWord c (s.parties.partyList i) w = true
  · simp only [hi, hgd, decide_false, Bool.not_false, Bool.true_and, ↓reduceIte]
    cases hc : (s.parties.partyList i).wireCmd.lookup w with
    | none => simp only [Option.getD_none, agmwAsAnd, Option.isSome_none, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte]
    | some op =>
      rcases op with _ | ⟨_ | _ | _ | ⟨w₁, w₂⟩⟩ <;>
        simp only [Option.getD_some, agmwAsAnd, Option.isSome_none, Option.isSome_some,
          Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
      cases h1 : agmwExtractMulShare (s.hm.stepInput i (.queryMul (agmwMulAB w))).1 <;>
        cases h2 : agmwExtractMulShare (s.hm.stepInput i (.queryMul (agmwMulBA w))).1 <;>
        simp only [Option.isSome_none, Option.isSome_some, Bool.false_and, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte, Bool.and_self]
      simp only [AGMWSimWordState.toAGMWSimState, toAGMW2HybridState_setParty,
        toHComMulState_agmwSetBankOpenedWord, toHComMulState_agmwSimCommitWord,
        (toAGMWPartyState_updates (s.parties.partyList i) w (.input 0) 0 false).2.2.1]
  · simp only [hi, hgd, decide_false, Bool.not_false, Bool.true_and, Bool.false_eq_true,
      Bool.false_and, ↓reduceIte]

private theorem agmwSimNetWord_map_finalizeWire (c : ℕ) (C : Finset (Fin 2)) (w : ℕ)
    (op : AuthGMWWireOp 2) (s : AGMWSimWordState) :
    AGMWSimWordState.toAGMWSimState <$> agmwSimNetWord c C (.finalizeWire w op) s =
      agmwSimNet c C (.finalizeWire w op) s.toAGMWSimState := by
  dsimp only [agmwSimNetWord, agmwSimNet, agmwSimFinalizeWireWord, agmwSimFinalizeOkWord]
  have h0 := agmwCanFinalizeWord_eq c 0 s.parties.party0 s.hm w op
  have h1 := agmwCanFinalizeWord_eq c 1 s.parties.party1 s.hm w op
  have hset : ({ parties := agmwSetReadyWord C w s.parties, hm := s.hm } :
      AGMWSimWordState).toAGMWSimState =
      { party := agmwSetReady C w s.toAGMWSimState.party, hm := s.hm.toHComMulState } := by
    simp only [AGMWSimWordState.toAGMWSimState, toAGMW2HybridState_setReady]
  have hp0 : s.toAGMWSimState.party 0 = s.parties.party0.toAGMWPartyState := rfl
  have hp1 : s.toAGMWSimState.party 1 = s.parties.party1.toAGMWPartyState := rfl
  simp only [hp0, hp1, toAGMWSimState_hm, ← h0, ← h1, ← agmwSubmitCorruptVoteWord_eq]
  by_cases hc0 : (0 : Fin 2) ∈ C <;> by_cases hc1 : (1 : Fin 2) ∈ C <;>
    simp only [hc0, hc1, decide_true, decide_false, Bool.and_true, Bool.true_and, Bool.not_true,
      Bool.not_false, Bool.true_or, Bool.false_or, Bool.and_self, Bool.false_eq_true, ↓reduceIte,
      and_true, and_false, map_pure] <;>
    split_ifs <;> simp only [map_bind, map_pure, hset]

private theorem agmwSimNetWord_map_startOpen (c : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (w : ℕ)
    (r : Fin 2) (s : AGMWSimWordState) :
    AGMWSimWordState.toAGMWSimState <$> agmwSimNetWord c C (.startOpen i w r) s =
      agmwSimNet c C (.startOpen i w r) s.toAGMWSimState := by
  dsimp only [agmwSimNetWord, agmwSimNet, agmwSimStartOpenWord]
  by_cases hi : i ∈ C
  · simp only [hi, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      map_pure]
  · simp only [hi, decide_false, Bool.not_false, Bool.true_and, ↓reduceIte, toAGMWSimState_party,
      ← (agmwGuards_toAGMWPartyState c (s.parties.partyList i) w r (.input 0)).2.2.2.1]
    split_ifs
    · simp only [map_bind, map_pure]
      refine congrArg (qAGMWIdealBack (.queryOpen w r) >>= ·) (funext fun br => ?_)
      split_ifs
      · simp only [AGMWSimWordState.toAGMWSimState, toAGMW2HybridState_setParty, stepInput_toH,
          (toAGMWPartyState_updates (s.parties.partyList i) w (.input 0) r false).2.2.2.1]
      · rfl
    · rw [map_pure]

private theorem agmwSimNetWord_map_sendOpen (c : ℕ) (C : Finset (Fin 2)) (w : ℕ) (r : Fin 2)
    (s : AGMWSimWordState) :
    AGMWSimWordState.toAGMWSimState <$> agmwSimNetWord c C (.sendOpen w r) s =
      agmwSimNet c C (.sendOpen w r) s.toAGMWSimState := by
  dsimp only [agmwSimNetWord, agmwSimNet, agmwSimSendOpenWord]
  simp only [toAGMWSimState_party, toAGMWSimState_hm, stepInput_toH,
    ← (agmwGuards_toAGMWPartyState c (s.parties.partyList (1 - r)) w r (.input 0)).2.2.2.2.1]
  by_cases hs : (1 - r) ∈ C
  · simp only [hs, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      map_pure]
  by_cases hgd : agmwSendOpenGuardWord c (s.parties.partyList (1 - r)) w r = true
  · simp only [hs, hgd, decide_false, Bool.not_false, Bool.true_and, ↓reduceIte]
    cases hx : agmwExtractMulShare (s.hm.stepInput (1 - r) (.queryMul (agmwMulPad w r))).1 with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, map_pure]
    | some _ =>
      simp only [Option.isSome_some, ↓reduceIte]
      split_ifs
      · simp only [map_bind]
        refine congrArg (qAGMWIdealParty r (.openTo w r) >>= ·) (funext fun _ => ?_)
        refine congrArg (qAGMWIdealBack (.deliverOpen w r) >>= ·) (funext fun _ => ?_)
        refine congrArg (qAGMWIdealParty r (.queryOpen w) >>= ·) (funext fun out => ?_)
        rw [map_pure, toAGMWSimState_sendOpenState]
        congr 2
        simp only [agmwSimMaskedOpenWord, agmwBank, HComMulWordState.toHComMulState_bank_bits]
        congr 1
        rw [show (s.hm.toHComMulState.mulSlots (agmwMulPad w r)).shares =
            s.hm.flags.shares.lookup (agmwMulPad w r) from rfl]
        cases s.hm.flags.shares.lookup (agmwMulPad w r) <;> rfl
      · simp only [map_bind, map_pure]
        refine congrArg (ProbOracleComp.sample unifBool >>= ·) (funext fun d => ?_)
        exact congrArg pure (toAGMWSimState_sendOpenState w r d s)
  · simp only [hs, hgd, decide_false, Bool.not_false, Bool.true_and, Bool.false_eq_true,
      Bool.false_and, ↓reduceIte, map_pure]

private theorem toAGMWSimState_setOpened (s : AGMWSimWordState) (w : ℕ) (r : Fin 2) :
    ({ s with parties := (s.parties.setParty r
        { (s.parties.partyList r) with
          opened := (w, false) :: (s.parties.partyList r).opened }) } :
      AGMWSimWordState).toAGMWSimState =
      { s.toAGMWSimState with party := (Function.update s.toAGMWSimState.party r
        { (s.parties.partyList r).toAGMWPartyState with
          opened := Function.update (s.parties.partyList r).toAGMWPartyState.opened w
            (some false) }) } := by
  simp only [AGMWSimWordState.toAGMWSimState, toAGMW2HybridState_setParty,
    (toAGMWPartyState_updates (s.parties.partyList r) w (.input 0) r false).2.2.2.2.2]

private theorem agmwSimNetWord_map_finalizeOpen (c : ℕ) (C : Finset (Fin 2)) (w : ℕ)
    (r : Fin 2) (s : AGMWSimWordState) :
    AGMWSimWordState.toAGMWSimState <$> agmwSimNetWord c C (.finalizeOpen w r) s =
      agmwSimNet c C (.finalizeOpen w r) s.toAGMWSimState := by
  dsimp only [agmwSimNetWord, agmwSimNet, agmwSimFinalizeOpenWord]
  simp only [toAGMWSimState_party, toAGMWSimState_hm, stepInput_toH,
    ← (agmwGuards_toAGMWPartyState c (s.parties.partyList r) w r (.input 0)).2.2.2.2.2]
  by_cases hr : r ∈ C
  · simp only [hr, decide_true, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      map_pure]
  by_cases hgd : agmwFinalizeOpenGuardWord c (s.parties.partyList r) w r = true
  · simp only [hr, hgd, decide_false, Bool.not_false, Bool.true_and, ↓reduceIte]
    cases hx : agmwExtractMulShare (s.hm.stepInput r (.queryMul (agmwMulPad w r))).1 <;>
      cases hy : agmwExtractOpened (s.hm.stepInput r (.queryOpen (agmwLinOpen w r))).1 <;>
      simp only [Option.isSome_none, Option.isSome_some, Bool.false_and, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte, Bool.and_self, map_pure]
    by_cases h1r : (1 - r) ∈ C <;>
      simp only [h1r, ↓reduceIte, map_bind, map_pure, toAGMWSimState_setOpened, bind_assoc,
        pure_bind] <;> rfl
  · simp only [hr, hgd, decide_false, Bool.not_false, Bool.true_and, Bool.false_eq_true,
      Bool.false_and, ↓reduceIte, map_pure]

private theorem agmwSimNetWord_map (c : ℕ) (C : Finset (Fin 2)) (q : AGMWNetQ)
    (s : AGMWSimWordState) :
    AGMWSimWordState.toAGMWSimState <$> agmwSimNetWord c C q s =
      agmwSimNet c C q s.toAGMWSimState := by
  cases q with
  | initZero i => exact agmwSimNetWord_map_initZero c C i s
  | startWire i w op => exact agmwSimNetWord_map_startWire c C i w op s
  | finishAndShare i w => exact agmwSimNetWord_map_finishAndShare c C i w s
  | finalizeWire w op => exact agmwSimNetWord_map_finalizeWire c C w op s
  | startOpen i w r => exact agmwSimNetWord_map_startOpen c C i w r s
  | sendOpen w r => exact agmwSimNetWord_map_sendOpen c C w r s
  | finalizeOpen w r => exact agmwSimNetWord_map_finalizeOpen c C w r s
  | abort =>
    have hne : ((0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∈ C) ↔ C.Nonempty := Fin.exists_fin_two.symm
    dsimp only [agmwSimNetWord, agmwSimNet, agmwSimAbortWord]
    by_cases h : (0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∈ C
    · rw [ite_eq_left h, ite_eq_left (hne.mp h)]
      split_ifs
      · rw [map_pure]
      · simp only [map_bind, map_pure, AGMWSimWordState.toAGMWSimState, toAGMW2HybridState_setAbort]
    · rw [ite_eq_right h, ite_eq_right (mt hne.mpr h), map_pure]

/-! ### Handler and execution equivalence -/

private theorem authGMW2SimWord_handle_map (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : AGMWRealQ) (s : AGMWSimWordState) (hwf : s.hm.WF) :
    Prod.map id AGMWSimWordState.toAGMWSimState <$> ((authGMW2SimWord cap κ C).handle q).run s =
      ((authGMW2Sim cap κ C).handle q).run s.toAGMWSimState := by
  rcases q with x | nq | subQ
  · exact map_pure _ _
  · dsimp only [authGMW2SimWord, authGMW2Sim, StateT.run]
    rw [← agmwSimNetWord_map, Functor.map_map, Functor.map_map]
    rfl
  · dsimp only [authGMW2SimWord, authGMW2Sim, StateT.run]
    rw [map_pure, show s.toAGMWSimState.hm = s.hm.toHComMulState from rfl,
      ← routedPure_agmwSimWord_toHComMulState C subQ s.hm hwf]
    rfl

private theorem allOut_authGMW2SimWord_handle (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : AGMWRealQ) {s : AGMWSimWordState} (hwf : s.hm.WF) :
    AllOut (fun y : AGMWRealR × AGMWSimWordState => y.2.hm.WF)
      (((authGMW2SimWord cap κ C).handle q).run s) := by
  rcases q with x | nq | subQ
  · exact allOut_pure hwf
  · intro y hy
    change y ∈ OracleComp.support
      ((fun s' => ((.inr (.inl .ack) : AGMWRealR), s')) <$> agmwSimNetWord (cap κ) C nq s) at hy
    obtain ⟨s', hs', rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy
    exact allOut_agmwSimNetWord (cap κ) C nq hwf s' hs'
  · refine allOut_pure ?_
    change (routedPure C HComMulWordState.stepInput agmwSimStepBackdoorWord subQ s.hm).2.WF
    rcases subQ with ⟨i, x⟩ | bq
    · rw [routedPure_inl]
      split_ifs
      · exact HComMulWordState.wf_stepInput _ hwf i x
      · exact hwf
    · rw [routedPure_inr]
      exact wf_agmwSimStepBackdoorWord hwf bq

private abbrev SimWordMachine (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :=
  execMachine (fAuthGMW 2 cap).toProtocol (authGMW2SimWord cap) κ C

private abbrev SimMachine (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :=
  execMachine (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) κ C

private def simWordInv (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (st : (SimWordMachine cap κ C).State) : Prop :=
  HComMulWordState.WF (st.1 : AGMWSimWordState).hm

private def simWordRep (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (st : (SimWordMachine cap κ C).State) : (SimMachine cap κ C).State :=
  ((st.1 : AGMWSimWordState).toAGMWSimState, (st.2 : AuthGMWState 2))

private theorem closeEval_simWord_inl (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2)
    (x : AuthGMWInput 2) (st : (SimWordMachine cap κ C).State) :
    Machine.closeEval (((SimWordMachine cap κ C).handle (.inl (i, x))).run st) =
      if i ∈ C then PMF.pure (none, st)
      else (((fAuthGMW 2 cap).onInput i x).run st.2).eval.map fun p =>
        ((p.1, (st.1, p.2)) : Option AuthGMWOutput × (SimWordMachine cap κ C).State) :=
  closeEval_execMachine_ideal_inl (fAuthGMW 2 cap) (authGMW2SimWord cap) κ C i x st

private theorem closeEval_sim_inl (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2)
    (x : AuthGMWInput 2) (st : (SimMachine cap κ C).State) :
    Machine.closeEval (((SimMachine cap κ C).handle (.inl (i, x))).run st) =
      if i ∈ C then PMF.pure (none, st)
      else (((fAuthGMW 2 cap).onInput i x).run st.2).eval.map fun p =>
        ((p.1, (st.1, p.2)) : Option AuthGMWOutput × (SimMachine cap κ C).State) :=
  closeEval_execMachine_ideal_inl (fAuthGMW 2 cap) (authGMW2Sim cap) κ C i x st

private theorem closeEval_simWord_inr (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (aq : AGMWRealQ)
    (st : (SimWordMachine cap κ C).State) :
    Machine.closeEval (((SimWordMachine cap κ C).handle (.inr aq)).run st) =
      (ProbOracleComp.runWith (idealNetOracle (fAuthGMW 2 cap) C)
        (((authGMW2SimWord cap κ C).handle aq).run st.1) st.2).map
        fun y => ((y.1.1, (y.1.2, y.2)) : AGMWRealR × (SimWordMachine cap κ C).State) :=
  closeEval_execMachine_ideal_inr (fAuthGMW 2 cap) (authGMW2SimWord cap) κ C aq st.1 st.2

private theorem closeEval_sim_inr (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (aq : AGMWRealQ)
    (st : (SimMachine cap κ C).State) :
    Machine.closeEval (((SimMachine cap κ C).handle (.inr aq)).run st) =
      (ProbOracleComp.runWith (idealNetOracle (fAuthGMW 2 cap) C)
        (((authGMW2Sim cap κ C).handle aq).run st.1) st.2).map
        fun y => ((y.1.1, (y.1.2, y.2)) : AGMWRealR × (SimMachine cap κ C).State) :=
  closeEval_execMachine_ideal_inr (fAuthGMW 2 cap) (authGMW2Sim cap) κ C aq st.1 st.2

private theorem runWith_map_snd_fst {Q : Type} {spec : Q → Type} {R S S' F : Type}
    (O : (q : Q) → F → PMF (spec q × F)) (P : ProbOracleComp spec (R × S)) (s : F)
    (t : S → S') :
    (ProbOracleComp.runWith O P s).map (fun y => (y.1.1, (t y.1.2, y.2))) =
      (ProbOracleComp.runWith O (Prod.map id t <$> P) s).map (fun y => (y.1.1, (y.1.2, y.2))) := by
  rw [ProbOracleComp.runWith_map, PMF.map_comp]
  rfl

private theorem execMachine_authGMW2SimWord_step (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × AuthGMWInput 2) ⊕ AGMWRealQ) (st : (SimWordMachine cap κ C).State)
    (hst : simWordInv cap κ C st) :
    (∀ a st', (a, st') ∈ (Machine.closeEval (((SimWordMachine cap κ C).handle q).run st)).support →
      simWordInv cap κ C st') ∧
    (Machine.closeEval (((SimWordMachine cap κ C).handle q).run st)).map
        (fun y => (y.1, simWordRep cap κ C y.2)) =
      Machine.closeEval (((SimMachine cap κ C).handle q).run (simWordRep cap κ C st)) := by
  rcases q with ⟨i, x⟩ | aq
  · rw [closeEval_simWord_inl, closeEval_sim_inl]
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte, PMF.pure_map, PMF.mem_support_pure_iff, Prod.mk.injEq]
      exact ⟨fun _ _ h => h.2 ▸ hst, trivial⟩
    · simp only [hi, ↓reduceIte, PMF.map_comp, PMF.mem_support_map_iff]
      refine ⟨fun _ _ ⟨_, _, h⟩ => ?_, rfl⟩
      obtain ⟨-, rfl⟩ := Prod.mk.inj h
      exact hst
  · rw [closeEval_simWord_inr, closeEval_sim_inr]
    refine ⟨fun a st' h => ?_, ?_⟩
    · obtain ⟨⟨⟨r, sW'⟩, sF'⟩, hmem, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact allOut_authGMW2SimWord_handle cap κ C aq hst _
        (ProbOracleComp.mem_support_of_mem _ hmem)
    · change _ = (ProbOracleComp.runWith (idealNetOracle (fAuthGMW 2 cap) C)
        (((authGMW2Sim cap κ C).handle aq).run (st.1 : AGMWSimWordState).toAGMWSimState)
          st.2).map _
      rw [← authGMW2SimWord_handle_map cap κ C aq st.1 hst]
      exact (PMF.map_comp _ _ _).trans (runWith_map_snd_fst _ _ _ _)

private theorem toAGMWSimState_init (c : ℕ) (C : Finset (Fin 2)) :
    (AGMWSimWordState.init c C).toAGMWSimState = AGMWSimState.init c C := by
  simp only [AGMWSimWordState.init, AGMWSimWordState.toAGMWSimState, AGMWSimState.init,
    HComMulWordState.toHComMulState_init]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Exact UC execution equivalence between the word-state simulator `authGMW2SimWord cap` and the
straight-line simulator `authGMW2Sim cap` against `fAuthGMW 2 cap`, for every static corruption
set, environment, security parameter, and auxiliary input. -/
theorem eval_exec_authGMW2SimWord_eq (cap : ℕ → ℕ) (C : Finset (Fin 2))
    (Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput AGMWRealQ AGMWRealR) (κ : ℕ)
    (z : List Bool) :
    (exec (fAuthGMW 2 cap).toProtocol (authGMW2SimWord cap) C Z κ z).eval =
      (exec (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) C Z κ z).eval := by
  let init₁ : (execMachine (fAuthGMW 2 cap).toProtocol (authGMW2SimWord cap) κ C).State :=
    (AGMWSimWordState.init (cap κ) C, ({ cap := cap κ } : AuthGMWState 2))
  let init₂ : (execMachine (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) κ C).State :=
    (AGMWSimState.init (cap κ) C, ({ cap := cap κ } : AuthGMWState 2))
  have hinit₁ : (execMachine (fAuthGMW 2 cap).toProtocol (authGMW2SimWord cap) κ C).init.eval =
      PMF.pure init₁ := by
    simp only [init₁, execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      authGMW2SimWord, fAuthGMW, IdealFunctionality.toProtocol, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind]
  have hinit₂ : (execMachine (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) κ C).init.eval =
      PMF.pure init₂ := by
    simp only [init₂, execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
      authGMW2Sim, fAuthGMW, IdealFunctionality.toProtocol, ProbComp.eval_bind,
      ProbComp.eval_pure, PMF.pure_bind]
  rw [exec, exec, Machine.eval_run_eq_bind_closeEval, Machine.eval_run_eq_bind_closeEval,
    hinit₁, hinit₂, PMF.pure_bind, PMF.pure_bind, Machine.closeEval_runFrom,
    Machine.closeEval_runFrom]
  refine (ProbOracleComp.runWith_map_fst_of_invariant
    (fun q st => Machine.closeEval
      (((execMachine (fAuthGMW 2 cap).toProtocol (authGMW2SimWord cap) κ C).handle q).run st))
    (fun q st => Machine.closeEval
      (((execMachine (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) κ C).handle q).run st))
    (simWordRep cap κ C) (simWordInv cap κ C)
    (fun q st h => (execMachine_authGMW2SimWord_step cap κ C q st h).1)
    (fun q st h => (execMachine_authGMW2SimWord_step cap κ C q st h).2)
    (Z κ z) init₁ (HComMulWordState.wf_init _ _)).trans ?_
  rw [show simWordRep cap κ C init₁ = init₂ from Prod.ext (toAGMWSimState_init (cap κ) C) rfl]

end Cslib.Crypto.Protocols.UC

end
