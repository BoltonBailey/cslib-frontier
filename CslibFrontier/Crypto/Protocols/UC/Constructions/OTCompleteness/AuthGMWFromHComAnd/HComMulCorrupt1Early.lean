/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulCorrupt1State
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulSimProps
import CslibFrontier.Crypto.Protocols.UC.MachineCloseness
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.Oracle.Lens.Uniform
import CslibFrontier.Tactic.SuppCases
import Mathlib.Data.List.GetD

/-!
# Corrupt-Party-`1` Step Drivers and Subroutine Transitions (`hComMulProtocol`)

Proves `C1Step` for `0 ∉ C ∧ 1 ∈ C` on the universal ports, corrupt party-`1` outer actions,
and `sub1` (including corrupt receiver `1`'s `.query` and lazy OT output sampling on `.deliver`).

## Main definitions

* `C1Step`: single-step budgeted `CloseTo` obligation for the `0 ∉ C ∧ 1 ∈ C` kernel.

## Main results

* `c1_mkReal_congr`, `c1_mkReal_abort0`: real-state congruence and party-`0` abort lemmas.
* `c1_step_sub0`, `c1_step_inl`, `c1_step_inr_inl`, `c1_step_p1_corrupt`, `c1_step_sub1`:
  universal port, corrupt party-`1` outer, and OT subroutine transitions.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.BitString Cslib.Probability
open scoped ENNReal

/-! ### `C1Step` predicate and compact step constructors -/

/-- Single-step budgeted `CloseTo` obligation for the `0 ∉ C ∧ 1 ∈ C` kernel. -/
@[expose] def C1Step (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (q : HComMulExecQ)
    (s : HComMulSimState × HComMulState) : Prop :=
  ∀ (k₁ : HComMulExecSpec q × HComMulRealState → PMF Bool)
    (k₂ : HComMulExecSpec q × (HComMulSimState × HComMulState) → PMF Bool),
    (∀ r s', C1Inv (cap κ) κ C s' →
      CloseTo ((c1Kernel (cap κ) κ C s').bind fun t => k₁ (r, t)) (k₂ (r, s'))
        (c1Budget (cap κ) κ s')) →
    CloseTo
      ((c1Kernel (cap κ) κ C s).bind fun t =>
        (Machine.closeEval (((hComMulRealEager cap κ C).handle q).run t)).bind k₁)
      ((Machine.closeEval
        (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle q).run s)).bind k₂)
      (c1Budget (cap κ) κ s)

theorem c1Step_of_exact {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : HComMulExecQ}
    {s : HComMulSimState × HComMulState}
    (hex : KernelStepEq cap κ C (c1Kernel (cap κ) κ C) q s)
    (hkeep : ∀ y ∈ (Machine.closeEval
        (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle q).run s)).support,
      C1Inv (cap κ) κ C y.2 ∧ c1Budget (cap κ) κ y.2 ≤ c1Budget (cap κ) κ s) :
    C1Step cap κ C q s := fun _ _ hIH => by
  dsimp only [KernelStepEq] at hex
  exact Machine.closeTo_step_of_exact
    (M₁ := hComMulRealEager cap κ C)
    (M₂ := execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C)
    (Inv := C1Inv (cap κ) κ C) (μ := c1Kernel (cap κ) κ C) (budget := c1Budget (cap κ) κ)
    hex hkeep hIH

theorem c1Step_det {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : HComMulExecQ}
    {s s' : HComMulSimState × HComMulState} {r : HComMulExecSpec q}
    (hsim : Machine.closeEval
      (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle q).run s) =
        PMF.pure (r, s'))
    (hreal : ∀ ω, Machine.closeEval (((hComMulRealEager cap κ C).handle q).run
      (mkRealState (cap κ) κ C s.1 s.2 (c1Eff (cap κ) κ s.1 s.2 ω))) =
        PMF.pure (r, mkRealState (cap κ) κ C s'.1 s'.2 (c1Eff (cap κ) κ s'.1 s'.2 ω)))
    (hInv' : C1Inv (cap κ) κ C s') (hbud : c1Budget (cap κ) κ s' ≤ c1Budget (cap κ) κ s) :
    C1Step cap κ C q s :=
  c1Step_of_exact (mkKernel_step_det hsim hreal) fun y hy => by
    erw [hsim, PMF.mem_support_pure_iff] at hy
    subst hy
    exact ⟨hInv', hbud⟩

theorem c1Step_noop {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : HComMulExecQ}
    {s : HComMulSimState × HComMulState} {r : HComMulExecSpec q} (hInv : C1Inv (cap κ) κ C s)
    (hsim : Machine.closeEval
      (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle q).run s) =
        PMF.pure (r, s))
    (hreal : ∀ ω, Machine.closeEval (((hComMulRealEager cap κ C).handle q).run
      (mkRealState (cap κ) κ C s.1 s.2 (c1Eff (cap κ) κ s.1 s.2 ω))) =
        PMF.pure (r, mkRealState (cap κ) κ C s.1 s.2 (c1Eff (cap κ) κ s.1 s.2 ω))) :
    C1Step cap κ C q s :=
  c1Step_det hsim hreal hInv le_rfl

/-- Congruence of `mkRealState` on `r, mR, mU` when `1 ∈ C`. -/
theorem c1_mkReal_congr {c κ : ℕ} {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∈ C)
    {sS : HComMulSimState} (sF : HComMulState) {e₁ e₂ : MulEff}
    (hot : C1OTInv c κ sS.hyb.p0 sS.ot) (hsupp : C1Bank0Supp c κ sS.hyb.p0 sS.hcom)
    (hodR : ∀ m j, (sS.hyb.p0.otData m j).isSome = true → (sS.hyb.p0.rBit m).isSome = true)
    (hr : ∀ m, (sS.hyb.p0.rBit m).isSome = true → e₁.r m = e₂.r m)
    (hmR : ∀ m j t, (sS.hyb.p0.otData m j).isSome = true → t < 2 * mulCheckReps κ →
      e₁.mR m j t = e₂.mR m j t)
    (hmU : ∀ m j t, (sS.hyb.p0.otData m j).isSome = true → t < mulOTLen κ →
      e₁.mU m j t = e₂.mU m j t) :
    mkRealState c κ C sS sF e₁ = mkRealState c κ C sS sF e₂ :=
  mkRealState_congr (fun _ => hr) (fun _ => hmR) (fun _ => hmU)
    (fun h => absurd h1 h) (fun h => absurd h1 h)
    (fun i hi id hge hs => by
      have hi0 : i = 0 := by
        fin_cases i
        · rfl
        · exact (hi h1).elim
      subst hi0
      rcases hsupp id hge hs with
          ⟨m, _, ⟨rfl, hrb⟩ | ⟨j, hj, hod, ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩⟩⟩
      · simp only [MulEff.aux, decodeAuxBit0_slotR]
        exact hr m hrb
      · simp only [MulEff.aux, decodeAuxBit0_slotMaskR c κ m hj ht]
        exact hmR m j t hod ht
      · simp only [MulEff.aux, decodeAuxBit0_slotMaskU c κ m hj ht]
        exact hmU m j t hod ht)
    (fun _ sid hsm =>
      let hod := (hot.sendImp sid hsm).2.2.2
      ⟨hr _ (hodR _ _ hod), fun t ht => hmR _ _ t hod ht, fun t ht => hmU _ _ t hod ht⟩)
    (fun h => absurd h1 h)

theorem c1_mkReal_abort0 {c κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C)
    (sS : HComMulSimState) (sF : HComMulState) (mId : ℕ) (e : MulEff) :
    mkRealState c κ C
      { sS with hyb := { sS.hyb with p0 :=
          { sS.hyb.p0 with aborted := Function.update sS.hyb.p0.aborted mId true } } }
      (sF.markAbort mId 0) e =
      (⟨{ mkP0 κ sS.hyb.p0 sF e with
          aborted := Function.update sS.hyb.p0.aborted mId true }, sS.hyb.p1⟩,
       (splitHCom c (c + c * mulSlotStride κ) C sS.hcom sF.hcomAnd (e.aux c κ),
        splitOT κ C sS.ot e)) := by
  dsimp only [mkRealState, HComMulState.markAbort, HComMulState.setMul, mkP0]
  simp only [h0, h1, ↓reduceIte]
  have hreq : (fun m => (Function.update sF.mulSlots mId
      { sF.mulSlots mId with aborted := Function.update (sF.mulSlots mId).aborted 0 true } m).req 0)
      = fun m => (sF.mulSlots m).req 0 := funext fun m => by by_cases hm : m = mId <;> simp [hm]
  have hsh : ∀ m, (Function.update sF.mulSlots mId
      { sF.mulSlots mId with aborted := Function.update (sF.mulSlots mId).aborted 0 true } m).shares
      = (sF.mulSlots m).shares := fun m => by by_cases hm : m = mId <;> simp [hm]
  simp only [hreq, hsh]

/-! ### `sub0`, `inl`, `inr.inl`, and corrupt `P1` outer -/

theorem c1_step_sub0 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    (subQ : RoutedNetQ 2 HComAndInput HComAndBackdoor)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C1Inv (cap κ) κ C (sS, sF)) :
    C1Step cap κ C (.inr (.inr (.sub 0 subQ))) (sS, sF) := by
  have ⟨hH', hfr⟩ := splitHCom_sub0_inv hInv.hcom subQ
  have hEff : ∀ hS' hF', Sub0Frame C sS.hcom sF.hcomAnd hS' hF' →
      ∀ ω, c1Eff (cap κ) κ { sS with hcom := hS' } { sF with hcomAnd := hF' } ω =
        c1Eff (cap κ) κ sS sF ω := fun hS' hF' hf ω =>
    hInv.eff_eq_of_same (sS' := { sS with hcom := hS' }) (sF' := { sF with hcomAnd := hF' })
      rfl rfl rfl rfl (fun _ _ => rfl) (hf.bitsExtF 0) ω
  refine c1Step_of_exact (mkKernel_step_sub0 subQ hInv.hcom hEff) fun y hy => ?_
  erw [closeEval_sim_sub0 cap κ C subQ sS sF (hInv.hcom.capF 0), PMF.mem_support_pure_iff] at hy
  subst hy
  refine ⟨⟨hInv.corruptEq, hH', hInv.ot,
    fun id hge hs => hInv.bank0Supp id hge ((hfr.honestBitsS 0 h0) ▸ hs), fun m => ?_⟩, le_rfl⟩
  exact (hInv.sess m).frame
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (fun _ => rfl)
    (hfr.bitsExtS 0) (hfr.bitsExtS 1) (hfr.bitsExtF 0)

theorem c1_step_inl {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∈ C)
    (i : Fin 2) (x : HComMulInput)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C1Inv (cap κ) κ C (sS, sF)) :
    C1Step cap κ C (.inl (i, x)) (sS, sF) := by
  have hEff : ∀ sF', InlFrame sF sF' → ∀ ω,
      c1Eff (cap κ) κ sS sF' ω = c1Eff (cap κ) κ sS sF ω := fun sF' hf ω =>
    hInv.eff_eq_of_same (sS' := sS) (sF' := sF') rfl rfl rfl rfl (fun _ _ => rfl) (hf.bitsExtF 0) ω
  refine c1Step_of_exact (mkKernel_step_inl i x hInv.hcom (hInv.toMulOutAgree h1) hEff)
    fun y hy => ?_
  erw [closeEval_sim_inl] at hy
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte] at hy
    erw [PMF.mem_support_pure_iff] at hy
    subst hy
    exact ⟨hInv, le_rfl⟩
  · simp only [hi, ↓reduceIte] at hy
    erw [PMF.mem_support_pure_iff] at hy
    subst hy
    have ⟨hH', hfr, hq1⟩ := inl_step_inv hInv.hcom hi x
    have h1ne : (1 : Fin 2) ≠ i := fun he => hi (he ▸ h1)
    have hcap : sF.cap = cap κ := hInv.hcom.capF 0
    refine ⟨⟨hfr.corruptEq.trans hInv.corruptEq, hH', hInv.ot, hInv.bank0Supp, fun m => ?_⟩, le_rfl⟩
    have hs : C1SessInv (cap κ) κ sS sF m := hInv.sess m
    exact { hs with
      req0Bounds := fun sp hr => (hfr.reqOther m 0 sp hr).elim (hs.req0Bounds sp)
        (fun hb => hcap ▸ hb)
      reqSim := fun sp hr => hfr.reqExt m 0 sp (hs.reqSim sp hr)
      beaverDImp := fun d hd => by
        obtain ⟨hall, hr, hba⟩ := hs.beaverDImp d hd
        exact ⟨hall, hr, fun sp hsp => (hfr.bitsExtF 0).isSome (hba sp hsp)⟩
      beaverUNone := fun hu => by
        rw [hq1 m 1 h1ne, hfr.sharesEq m]
        exact hs.beaverUNone hu
      beaverUSome := fun hu => by
        rcases hs.beaverUSome hu with ⟨sp, d, u, v, hr, hd, hr1, hsh, hv, hbu, hoc⟩
        exact ⟨sp, d, u, v, hr, hd, (hq1 m 1 h1ne).trans hr1, (hfr.sharesEq m).trans hsh,
          hv, hfr.bitsExtF 0 _ _ hbu, (congrFun (hfr.outComEq m) 0).trans hoc⟩
      delivEq := by
        rw [hfr.delivEq m]
        exact hs.delivEq
      abortEq := by
        rw [hfr.abortEq m]
        exact hs.abortEq }

theorem c1_step_inr_inl {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (i : Fin 2) (x : HComMulInput) {sS : HComMulSimState} {sF : HComMulState}
    (hInv : C1Inv (cap κ) κ C (sS, sF)) :
    C1Step cap κ C (.inr (.inl (i, x))) (sS, sF) := by
  obtain ⟨hex, hsim⟩ := mkKernel_step_inr_inl cap κ C (c1Eff (cap κ) κ) i x sS sF
  exact c1Step_of_exact hex fun y hy => by
    erw [hsim, PMF.mem_support_pure_iff] at hy
    subst hy
    exact ⟨hInv, le_rfl⟩

theorem c1_step_p1_corrupt {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∈ C)
    (q : MulNetQ) {sS : HComMulSimState} {sF : HComMulState} (hInv : C1Inv (cap κ) κ C (sS, sF))
    (hq : match q with
      | .startOT1 _ _ | .commitOT1 _ _ | .check0Com _ _ | .sendChal1 _ _ | .verifyChal1 _ _
      | .respondChal2 _ _ _ | .openE _ | .commitV _ | .finish1 _ | .abortParty _ 1 => True
      | _ => False) :
    C1Step cap κ C (.inr (.inr (.outer q))) (sS, sF) := by
  let r : MulNetR := match q with | .sendChal1 _ _ => .challenge none | _ => .ack
  refine c1Step_noop (r := .inr (.inl r)) hInv ?_ fun ω => ?_
  · cases q <;> try (cases hq)
    all_goals try (
      rename_i p
      fin_cases p
      cases hq)
    all_goals
      erw [closeEval_sim_outer cap κ C _ sS sF (prog := hComMulSimNetP1 (cap κ) κ C _ sS) rfl]
      simp only [hComMulSimNetP1, h1, ↓reduceIte, r]
      exact simEval_pure simOutTag _ _
  · cases q <;> try (cases hq)
    all_goals try (
      rename_i p
      fin_cases p
      cases hq)
    all_goals
      erw [closeEval_real_outer]
      simp only [hComMulNetHandle, hComMulNetP1, h1, ↓reduceIte, r]
      exact realOuterEval_pure _ _ _

/-! ### `sub1`: corrupt receiver `1` input and lazy OT `.deliver` -/

private def c1DeliverRow (c' v0 : Bool) (es ys as : List Bool) (K : ℕ) : List Bool :=
  List.ofFn fun t : Fin K =>
    ((as.getD t.val false ^^ (es.getD t.val false && v0)) ^^ (ys.getD t.val false && c'))

private def c1DeliverState (sS : HComMulSimState) (sp : MulSpec) (mId j : ℕ)
    (v0 : Bool) (v1 v2 : List Bool) : HComMulSimState :=
  let vs := v0 :: (v1 ++ v2)
  let st := sS.ot ⟨sp, mId, j⟩
  { sS with
    ot := Function.update sS.ot ⟨sp, mId, j⟩
      { st with ot := { st.ot with senderMsgs := some ⟨vs, vs⟩, delivered := true } } }

private theorem c1OTDeliv_update_ne {sS : HComMulSimState} {sid : MulOTSID}
    {st' : FixedLenOTState} {m k : ℕ} (hne : (m, k) ≠ (sid.mId, sid.rep)) :
    c1OTDeliv { sS with ot := Function.update sS.ot sid st' } m k = c1OTDeliv sS m k := by
  dsimp only [c1OTDeliv]
  cases sS.hyb.p0.req m with
  | none => rfl
  | some sp' =>
    have hsne : (⟨sp', m, k⟩ : MulOTSID) ≠ sid := by
      intro he
      cases he
      exact hne rfl
    dsimp only
    rw [Function.update_of_ne hsne]

private theorem c1OTDeliv_deliver_self {sS : HComMulSimState} {sp : MulSpec} {mId j : ℕ}
    {c' v0 : Bool} {v1 v2 : List Bool} (hreq : sS.hyb.p0.req mId = some sp)
    (hrc : (sS.ot ⟨sp, mId, j⟩).ot.receiverChoice = some c') :
    c1OTDeliv (c1DeliverState sS sp mId j v0 v1 v2) mId j = some (c', v0 :: (v1 ++ v2)) := by
  simp [c1OTDeliv, c1DeliverState, hreq, hrc, OTMessages.select]

private theorem c1_otInv_update {c κ : ℕ} {sS : HComMulSimState}
    (hot : C1OTInv c κ sS.hyb.p0 sS.ot) (sid : MulOTSID) (st' : FixedLenOTState)
    (hml : st'.msgLen = mulOTLen κ)
    (hsm : st'.ot.senderMsgs.isSome = true → (sS.ot sid).ot.senderMsgs.isSome = true)
    (hdel : st'.ot.delivered = true → st'.ot.aborted = false ∧
      st'.ot.receiverChoice.isSome = true ∧
      ∃ msgs, st'.ot.senderMsgs = some msgs ∧
        msgs.m₀.length = mulOTLen κ ∧ msgs.m₁.length = mulOTLen κ) :
    C1OTInv c κ sS.hyb.p0 (Function.update sS.ot sid st') := by
  refine ⟨fun s => ?_, fun s hs => ?_, fun s hd => ?_⟩
  · by_cases h : s = sid
    · subst h
      simpa using hml
    · simpa [Function.update_of_ne h] using hot.msgLen s
  · by_cases h : s = sid
    · subst h
      simp only [Function.update_self] at hs
      exact hot.sendImp _ (hsm hs)
    · simp only [Function.update_of_ne h] at hs
      exact hot.sendImp s hs
  · by_cases h : s = sid
    · subst h
      simp only [Function.update_self] at hd ⊢
      exact hdel hd
    · simp only [Function.update_of_ne h] at hd ⊢
      exact hot.delivImp s hd

private theorem c1_deliver_chalConsist {K vShift : ℕ} {c' v0 : Bool}
    {v1 v2 es ys as : List Bool}
    (hrow : ∀ t < K,
      (v1 ++ v2).getD (vShift + t) false = (c1DeliverRow c' v0 es ys as K).getD t false) :
    c1ChalConsist K vShift c' (v0 :: (v1 ++ v2)) es ys as := by
  intro t ht
  simp only [List.getD_cons_zero, List.getD_cons_succ, hrow t ht, c1DeliverRow,
    List.getD_ofFn_of_lt _ ht false]
  cases as.getD t false <;> cases (es.getD t false && v0) <;>
    cases (ys.getD t false && c') <;> rfl

private theorem c1_deliver_state_inv {c κ mId j : ℕ} {C : Finset (Fin 2)}
    {sS : HComMulSimState} {sF : HComMulState} {sp : MulSpec} {c' v0 : Bool}
    {v1 v2 : List Bool} (hInv : C1Inv c κ C (sS, sF))
    (hreq : sS.hyb.p0.req mId = some sp)
    (hsm : (sS.ot ⟨sp, mId, j⟩).ot.senderMsgs.isSome = true)
    (hdelF : (sS.ot ⟨sp, mId, j⟩).ot.delivered = false)
    (habF : (sS.ot ⟨sp, mId, j⟩).ot.aborted = false)
    (hrc : (sS.ot ⟨sp, mId, j⟩).ot.receiverChoice = some c')
    (hl1 : v1.length = mulCheckReps κ) (hl2 : v2.length = mulCheckReps κ)
    (hv1 : ∀ es ys as, sS.chal1Data mId j = some (es, ys, as) →
      v1 = c1DeliverRow c' v0 es ys as (mulCheckReps κ))
    (hv2 : ∀ es ys as, sS.chal2Data mId j = some (es, ys, as) →
      v2 = c1DeliverRow c' v0 es ys as (mulCheckReps κ)) :
    C1Inv c κ C (c1DeliverState sS sp mId j v0 v1 v2, sF) := by
  set vs := v0 :: (v1 ++ v2)
  set sS' := c1DeliverState sS sp mId j v0 v1 v2
  have hvsLen : vs.length = mulOTLen κ := by
    simp [vs, hl1, hl2, mulOTLen]
    omega
  have hdelOld : c1OTDeliv sS mId j = none := by simp [c1OTDeliv, hreq, hdelF]
  have hdelSelf := c1OTDeliv_deliver_self (v0 := v0) (v1 := v1) (v2 := v2) hreq hrc
  have hdelOth : ∀ m k, (m, k) ≠ (mId, j) → c1OTDeliv sS' m k = c1OTDeliv sS m k :=
    fun m k => c1OTDeliv_update_ne (sid := ⟨sp, mId, j⟩)
  refine ⟨hInv.corruptEq, hInv.hcom, c1_otInv_update hInv.ot ⟨sp, mId, j⟩ _ (hInv.ot.msgLen _)
    (fun _ => hsm) fun _ => ⟨habF, by simp [hrc], ⟨vs, vs⟩, rfl, hvsLen, hvsLen⟩,
    hInv.bank0Supp, fun m => ?_⟩
  by_cases hmm : m = mId
  · subst hmm
    have hs : C1SessInv c κ sS sF m := hInv.sess m
    refine { hs with
      chal1Imp := fun k es ys as hc => by
        obtain ⟨hod, hcons⟩ := hs.chal1Imp k es ys as hc
        refine ⟨hod, fun c'' vs'' hd => ?_⟩
        by_cases hkj : k = j
        · subst hkj
          rw [hdelSelf] at hd
          cases hd
          exact c1_deliver_chalConsist fun t ht => by
            rw [Nat.zero_add, List.getD_append _ _ _ _ (hl1.symm ▸ ht), hv1 es ys as hc]
        · rw [hdelOth m k (fun he => hkj (Prod.mk.inj he).2)] at hd
          exact hcons c'' vs'' hd
      chal2Imp := fun k es ys as hc => by
        obtain ⟨hod, hbC, hbV, hcons, hgood⟩ := hs.chal2Imp k es ys as hc
        refine ⟨hod, hbC, hbV, fun c'' vs'' hd => ?_, ?_⟩
        · by_cases hkj : k = j
          · subst hkj
            rw [hdelSelf] at hd
            cases hd
            exact c1_deliver_chalConsist fun t ht => by
              rw [List.getD_append_right _ _ _ _ (by omega), hl1, Nat.add_sub_cancel_left,
                hv2 es ys as hc]
          · rw [hdelOth m k (fun he => hkj (Prod.mk.inj he).2)] at hd
            exact hcons c'' vs'' hd
        · by_cases hkj : k = j
          · subst hkj
            rcases hgood with hL | ⟨_, _, hd, _⟩
            · exact Or.inl hL
            · rw [hdelOld] at hd
              cases hd
          · rcases hgood with hL | ⟨c'', vs'', hd, hce, hve⟩
            · exact Or.inl hL
            · exact Or.inr ⟨c'', vs'',
                (hdelOth m k (fun he => hkj (Prod.mk.inj he).2)).trans hd, hce, hve⟩
      sessOkImp := fun k hk => by
        obtain ⟨hcd, c'', vs'', hd, hce, hve⟩ := hs.sessOkImp k hk
        have hkj : k ≠ j := fun he => by
          rw [he, hdelOld] at hd
          cases hd
        exact ⟨hcd, c'', vs'', (hdelOth m k (fun he => hkj (Prod.mk.inj he).2)).trans hd,
          hce, hve⟩ }
  · exact (hInv.sess m).frame {} rfl
      (fun k => hdelOth m k (fun he => hmm (Prod.mk.inj he).1))
      (OptExt.refl _) (OptExt.refl _) (OptExt.refl _)

private theorem c1_deliver_eff_props {c κ mId j : ℕ}
    {sS : HComMulSimState} (sF : HComMulState) {sp : MulSpec} {c' : Bool}
    (hm : mId < c) (hj : j < mulCheckReps κ) (hreq : sS.hyb.p0.req mId = some sp)
    (hdelF : (sS.ot ⟨sp, mId, j⟩).ot.delivered = false)
    (hrc : (sS.ot ⟨sp, mId, j⟩).ot.receiverChoice = some c')
    (ω : C1CoinSpace c κ) (v1 v2 : List Bool) (hl1 : v1.length = mulCheckReps κ)
    (hv1 : sS.chal1Data mId j = none →
      v1 = List.ofFn fun t : Fin (mulCheckReps κ) =>
        (c1LensU1 c κ ⟨mId, hm⟩ ⟨j, hj⟩).get ω t ^^
          (c' && c1EffMR c κ sS sF ω mId j t.val))
    (hv2 : sS.chal2Data mId j = none →
      v2 = List.ofFn fun t : Fin (mulCheckReps κ) =>
        (c1LensU2 c κ ⟨mId, hm⟩ ⟨j, hj⟩).get ω t ^^
          (c' && c1EffMR c κ sS sF ω mId j (mulCheckReps κ + t.val))) :
    let v0 := (c1LensU0 c κ ⟨mId, hm⟩ ⟨j, hj⟩).get ω ^^ (c' && c1EffR c κ sS sF ω mId)
    c1Eff c κ (c1DeliverState sS sp mId j v0 v1 v2) sF ω = c1Eff c κ sS sF ω := by
  dsimp only
  set v0 := (c1LensU0 c κ ⟨mId, hm⟩ ⟨j, hj⟩).get ω ^^ (c' && c1EffR c κ sS sF ω mId)
  have hdelOld : c1OTDeliv sS mId j = none := by simp [c1OTDeliv, hreq, hdelF]
  have hdelSelf := c1OTDeliv_deliver_self (v0 := v0) (v1 := v1) (v2 := v2) hreq hrc
  have hdelOth : ∀ m k, (m, k) ≠ (mId, j) →
      c1OTDeliv (c1DeliverState sS sp mId j v0 v1 v2) m k = c1OTDeliv sS m k :=
    fun m k => c1OTDeliv_update_ne (sid := ⟨sp, mId, j⟩)
  have hR : ∀ m, c1EffR c κ (c1DeliverState sS sp mId j v0 v1 v2) sF ω m =
      c1EffR c κ sS sF ω m := fun _ => rfl
  have hU0 : ∀ m k, c1EffU0 c κ (c1DeliverState sS sp mId j v0 v1 v2) sF ω m k =
      c1EffU0 c κ sS sF ω m k := fun m k => by
    by_cases hmk : (m, k) = (mId, j)
    · cases hmk
      simp only [c1EffU0, hm, hj, ↓reduceDIte, hdelSelf, hdelOld, List.getD_cons_zero, hR, v0,
        Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · simp only [c1EffU0, hdelOth m k hmk, hR]
  ext m k t
  · exact hR m
  · rfl
  · cases t with
    | zero => exact hU0 m k
    | succ t =>
      by_cases hmk : (m, k) = (mId, j)
      · cases hmk
        dsimp only [c1Eff, c1EffMU]
        simp only [hm, hj, ↓reduceDIte]
        have hU0' := hU0 mId j
        by_cases ht1 : t < mulCheckReps κ
        · simp only [ht1, ↓reduceDIte, hdelSelf, hdelOld, List.getD_cons_succ, hU0']
          rw [show (c1DeliverState sS sp mId j v0 v1 v2).chal1Data = sS.chal1Data from rfl]
          cases hc1 : sS.chal1Data mId j with
          | some _ => rfl
          | none =>
            dsimp only
            rw [List.getD_append _ _ _ _ (hl1.symm ▸ ht1), hv1 hc1,
              List.getD_ofFn_of_lt _ ht1 false]
            erw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
        · by_cases ht2 : t - mulCheckReps κ < mulCheckReps κ
          · simp only [ht1, ht2, ↓reduceDIte, hdelSelf, hdelOld, List.getD_cons_succ, hU0']
            rw [show (c1DeliverState sS sp mId j v0 v1 v2).chal2Data = sS.chal2Data from rfl]
            cases hc2 : sS.chal2Data mId j with
            | some _ => rfl
            | none =>
              dsimp only
              have hge : v1.length ≤ t := by omega
              have htk : mulCheckReps κ + (t - mulCheckReps κ) = t := by omega
              rw [List.getD_append_right _ _ _ _ hge, hl1, hv2 hc2,
                List.getD_ofFn_of_lt _ ht2 false, htk]
              erw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
          · simp only [ht1, ht2, ↓reduceDIte]
      · dsimp only [c1Eff, c1EffMU]
        have hdk := hdelOth m k hmk
        have hu' := hU0 m k
        dsimp only [c1DeliverState] at hdk hu' ⊢
        simp only [hdk, hu']
        rfl
  · rfl
  · rfl

private theorem c1_real_sub1_back_eq {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : HComMulSimState} {sF : HComMulState} (e : MulEff)
    (bq : SubSessionBackdoor MulOTSID OTBackdoor) {r : OTBackdoorReply}
    {ot' : MulOTSID → FixedLenOTState}
    (hstep : multiOTStepBack bq (splitOT κ C sS.ot e) = (r, ot')) :
    Machine.closeEval (((hComMulRealEager cap κ C).handle
      (.inr (.inr (.sub 1 (.inr bq))))).run (mkRealState (cap κ) κ C sS sF e)) =
      PMF.pure (.inr (.inr ⟨1, .inr r⟩),
        (mkRealState (cap κ) κ C sS sF e).1,
        (mkRealState (cap κ) κ C sS sF e).2.1, ot') := by
  erw [hComMulReal_handle_sub1, Machine.closeEval_pure]
  have h1 := congrArg Prod.fst hstep
  have h2 := congrArg Prod.snd hstep
  dsimp only [multiOTStepBack] at h1 h2
  dsimp only [mkRealState]
  rw [h1, h2]
  rfl

private theorem c1_deliver_expose_opt {Ω α β : Type} [Fintype Ω] [Nonempty Ω] {K : ℕ}
    (opt : Option α) (der : α → List Bool) (L : StateLens Ω (Fin K → Bool))
    (mask : Ω → Fin K → Bool) (hmask : ∀ ω x, mask (L.set ω x) = mask ω)
    (G : List Bool → Ω → PMF β) (hG : ∀ v ω x, G v (L.set ω x) = G v ω) :
    (PMF.uniformOfFintype Ω).bind (fun ω => G (opt.elim
        (List.ofFn fun t => L.get ω t ^^ mask ω t) der) ω) =
      (opt.elim (uniformList K) fun d => PMF.pure (der d)).bind fun v =>
        (PMF.uniformOfFintype Ω).bind fun ω => G v ω := by
  cases opt with
  | some _ =>
    dsimp only [Option.elim]
    rw [PMF.pure_bind]
  | none => exact L.uniform_expose_xor_uniformList mask hmask G hG

private theorem c1_deliver_opt_mem_len {α : Type} {K : ℕ} {opt : Option α}
    {der : α → List Bool} (hder : ∀ d, (der d).length = K) {v : List Bool}
    (hv : v ∈ (opt.elim (uniformList K) fun d => PMF.pure (der d)).support) :
    v.length = K ∧ ∀ d, opt = some d → v = der d := by
  cases opt with
  | none => exact ⟨length_of_mem_support_uniformList hv, fun _ h => by cases h⟩
  | some d =>
    dsimp only [Option.elim] at hv
    rw [PMF.mem_support_pure_iff] at hv
    subst hv
    exact ⟨hder d, fun _ h => by
      cases h
      rfl⟩

private theorem c1_deliver_sim_eq {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) {sp : MulSpec} {mId j : ℕ} {c' : Bool}
    {sS : HComMulSimState} (sF : HComMulState)
    (hm : mId < cap κ) (hj : j < mulCheckReps κ) (hreq : sS.hyb.p0.req mId = some sp)
    (hsm : (sS.ot ⟨sp, mId, j⟩).ot.senderMsgs.isSome = true)
    (hdelF : (sS.ot ⟨sp, mId, j⟩).ot.delivered = false)
    (habF : (sS.ot ⟨sp, mId, j⟩).ot.aborted = false)
    (hrc : (sS.ot ⟨sp, mId, j⟩).ot.receiverChoice = some c') :
    let K := mulCheckReps κ
    Machine.closeEval (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle
        (.inr (.inr (.sub 1 (.inr ⟨⟨sp, mId, j⟩, .deliver⟩))))).run (sS, sF)) =
      unifBool.eval.bind fun v0 =>
        ((sS.chal1Data mId j).elim (uniformList K) fun d =>
          PMF.pure (c1DeliverRow c' v0 d.1 d.2.1 d.2.2 K)).bind fun v1 =>
          ((sS.chal2Data mId j).elim (uniformList K) fun d =>
            PMF.pure (c1DeliverRow c' v0 d.1 d.2.1 d.2.2 K)).bind fun v2 =>
            PMF.pure (.inr (.inr ⟨1, .inr .ack⟩), (c1DeliverState sS sp mId j v0 v1 v2, sF)) := by
  dsimp only
  erw [closeEval_sim_sub1]
  simp only [hComMulSimSub1, h0, h1, hm, hj, hreq, hsm, hdelF, habF, hrc, not_false_eq_true,
    decide_true, beq_self_eq_true, Bool.not_false, Bool.and_self, ↓reduceIte]
  rw [simEval_sample_bind simSub1Tag]
  congr 1
  funext v0
  cases sS.chal1Data mId j with
  | some d =>
    rcases d with ⟨e1, y1, a1⟩
    simp only [Option.elim, pure_bind, PMF.pure_bind]
    cases sS.chal2Data mId j with
    | some d' =>
      rcases d' with ⟨e2, y2, a2⟩
      simp only [PMF.pure_bind, simEval_pure, c1DeliverRow, c1DeliverState, hrc, habF]
      rfl
    | none =>
      dsimp only [Option.elim]
      rw [simEval_sample_bind simSub1Tag, eval_uniformBits]
      congr 1
      funext v2
      simp only [simEval_pure, c1DeliverRow, c1DeliverState, hrc, habF]
      rfl
  | none =>
    dsimp only [Option.elim]
    rw [simEval_sample_bind simSub1Tag, eval_uniformBits]
    congr 1
    funext v1
    cases sS.chal2Data mId j with
    | some d' =>
      rcases d' with ⟨e2, y2, a2⟩
      simp only [pure_bind, PMF.pure_bind, simEval_pure, c1DeliverRow, c1DeliverState, hrc, habF]
      rfl
    | none =>
      dsimp only [Option.elim]
      rw [simEval_sample_bind simSub1Tag, eval_uniformBits]
      congr 1
      funext v2
      simp only [simEval_pure, c1DeliverState, hrc, habF]
      rfl

private theorem c1EffR_set_sub {c κ mId j : ℕ} {α : Type} (hm : mId < c)
    (hj : j < mulCheckReps κ) (L : StateLens (C1SubCoins (mulCheckReps κ)) α)
    (sS : HComMulSimState) (sF : HComMulState) (ω : C1CoinSpace c κ) (x : α) (m : ℕ) :
    c1EffR c κ sS sF (((c1LensSub c κ ⟨mId, hm⟩ ⟨j, hj⟩).comp L).set ω x) m =
      c1EffR c κ sS sF ω m := by
  dsimp only [c1EffR, c1LensR, c1LensSub, StateLens.comp, StateLens.funUpdate,
    StateLens.fst, StateLens.snd]
  split_ifs with hm'
  · cases sS.hyb.p0.beaverD m <;> cases sS.hyb.p0.req m <;>
      by_cases h : (⟨m, hm'⟩ : Fin c) = ⟨mId, hm⟩ <;> simp [h]
  · rfl

private theorem c1EffMR_set_sub_u {c κ mId j : ℕ} {α : Type} (hm : mId < c)
    (hj : j < mulCheckReps κ) (L : StateLens (C1SubCoins (mulCheckReps κ)) α)
    (hr1 : ∀ s x, (L.set s x).r1 = s.r1) (hr2 : ∀ s x, (L.set s x).r2 = s.r2)
    (sS : HComMulSimState) (sF : HComMulState) (ω : C1CoinSpace c κ) (x : α) (t : ℕ) :
    c1EffMR c κ sS sF (((c1LensSub c κ ⟨mId, hm⟩ ⟨j, hj⟩).comp L).set ω x) mId j t =
      c1EffMR c κ sS sF ω mId j t := by
  simp only [c1EffMR, hm, hj, ↓reduceDIte, c1EffR_set_sub]
  dsimp only [c1LensR1, c1LensR2, c1LensSub, C1SubCoins.r1Lens, C1SubCoins.r2Lens,
    StateLens.comp, StateLens.funUpdate, StateLens.snd]
  simp only [Function.update_self, hr1, hr2]

private theorem c1_deliver_vRow_set {c κ mId j : ℕ} {α : Type}
    (hm : mId < c) (hj : j < mulCheckReps κ) (c' v0 : Bool)
    (idx : Fin (mulCheckReps κ) → ℕ)
    (chal : Option (List Bool × List Bool × List Bool))
    (Lset : StateLens (C1SubCoins (mulCheckReps κ)) α)
    (Lget : StateLens (C1SubCoins (mulCheckReps κ)) (Fin (mulCheckReps κ) → Bool))
    (hr1 : ∀ s x, (Lset.set s x).r1 = s.r1) (hr2 : ∀ s x, (Lset.set s x).r2 = s.r2)
    (hget : ∀ s x, Lget.get (Lset.set s x) = Lget.get s)
    (sS : HComMulSimState) (sF : HComMulState) (ω : C1CoinSpace c κ) (x : α) :
    let Lsub := c1LensSub c κ ⟨mId, hm⟩ ⟨j, hj⟩
    let row := fun ω => chal.elim (List.ofFn fun t : Fin (mulCheckReps κ) =>
        (Lsub.comp Lget).get ω t ^^ (c' && c1EffMR c κ sS sF ω mId j (idx t)))
      (fun d => c1DeliverRow c' v0 d.1 d.2.1 d.2.2 (mulCheckReps κ))
    row ((Lsub.comp Lset).set ω x) = row ω := by
  cases chal with
  | some _ => rfl
  | none =>
    dsimp only [Option.elim]
    refine congrArg List.ofFn (funext fun t => ?_)
    have hmr := c1EffMR_set_sub_u hm hj Lset hr1 hr2 sS sF ω x (idx t)
    dsimp only [c1LensSub, StateLens.comp, StateLens.funUpdate, StateLens.snd] at hmr ⊢
    simp only [Function.update_self, hget, hmr]

private theorem c1_deliver_kernel_eq {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) (sp : MulSpec) (mId j : ℕ) (c' : Bool)
    {sS : HComMulSimState} (sF : HComMulState)
    (hm : mId < cap κ) (hj : j < mulCheckReps κ) (hreq : sS.hyb.p0.req mId = some sp)
    (hsm : (sS.ot ⟨sp, mId, j⟩).ot.senderMsgs.isSome = true)
    (hdelF : (sS.ot ⟨sp, mId, j⟩).ot.delivered = false)
    (habF : (sS.ot ⟨sp, mId, j⟩).ot.aborted = false)
    (hrc : (sS.ot ⟨sp, mId, j⟩).ot.receiverChoice = some c') :
    KernelStepEq cap κ C (c1Kernel (cap κ) κ C)
      (.inr (.inr (.sub 1 (.inr ⟨⟨sp, mId, j⟩, .deliver⟩)))) (sS, sF) := by
  let K := mulCheckReps κ
  let d1 : Bool → List Bool × List Bool × List Bool → List Bool := fun v0 d =>
    c1DeliverRow c' v0 d.1 d.2.1 d.2.2 K
  let LU0 := c1LensU0 (cap κ) κ ⟨mId, hm⟩ ⟨j, hj⟩
  let LU1 := c1LensU1 (cap κ) κ ⟨mId, hm⟩ ⟨j, hj⟩
  let LU2 := c1LensU2 (cap κ) κ ⟨mId, hm⟩ ⟨j, hj⟩
  let F : Bool → List Bool → List Bool → C1CoinSpace (cap κ) κ →
      PMF (RoutedNetR HComMulOutput HComMulCompNetR × HComMulRealState) := fun v0 v1 v2 ω =>
    let sS' := c1DeliverState sS sp mId j v0 v1 v2
    PMF.pure (.inr (.inr ⟨1, .inr .ack⟩),
      mkRealState (cap κ) κ C sS' sF (c1Eff (cap κ) κ sS' sF ω))
  let v1Of : Bool → C1CoinSpace (cap κ) κ → List Bool := fun v0 ω =>
    (sS.chal1Data mId j).elim
      (List.ofFn fun t : Fin K =>
        LU1.get ω t ^^ (c' && c1EffMR (cap κ) κ sS sF ω mId j t.val))
      (d1 v0)
  let v2Of : Bool → C1CoinSpace (cap κ) κ → List Bool := fun v0 ω =>
    (sS.chal2Data mId j).elim
      (List.ofFn fun t : Fin K =>
        LU2.get ω t ^^ (c' && c1EffMR (cap κ) κ sS sF ω mId j (K + t.val)))
      (d1 v0)
  have hdel : ∀ v0 v1 v2,
      (c1OTDeliv (c1DeliverState sS sp mId j v0 v1 v2) mId j).isSome = true :=
    fun v0 v1 v2 => by simp [c1OTDeliv_deliver_self hreq hrc]
  have hreal : ∀ ω, Machine.closeEval (((hComMulRealEager cap κ C).handle
      (.inr (.inr (.sub 1 (.inr ⟨⟨sp, mId, j⟩, .deliver⟩))))).run
      (mkRealState (cap κ) κ C sS sF (c1Eff (cap κ) κ sS sF ω))) =
      let v0 := LU0.get ω ^^ (c' && c1EffR (cap κ) κ sS sF ω mId)
      F v0 (v1Of v0 ω) (v2Of v0 ω) ω := fun ω => by
    set v0 := LU0.get ω ^^ (c' && c1EffR (cap κ) κ sS sF ω mId)
    set ef := c1Eff (cap κ) κ sS sF ω
    rcases Option.isSome_iff_exists.mp hsm with ⟨msgs, hmsgs⟩
    have hsd : multiOTStepBack ⟨⟨sp, mId, j⟩, .deliver⟩ (splitOT κ C sS.ot ef) =
        (.ack, splitOT κ C (c1DeliverState sS sp mId j v0 (v1Of v0 ω) (v2Of v0 ω)).ot ef) := by
      rw [splitOT_backdoor]
      dsimp only [multiOTStepBack, fotFixedLenBackdoor]
      simp only [hmsgs, hrc, habF, Option.isSome_some, Bool.not_false, Bool.and_self, ↓reduceIte]
      refine Prod.ext rfl (funext fun s => ?_)
      by_cases hs : s = ⟨sp, mId, j⟩
      · subst hs
        simp [splitOT, c1DeliverState, h0, h1, hrc, habF]
      · simp [splitOT, c1DeliverState, hs]
    rw [c1_real_sub1_back_eq ef _ hsd]
    have hl1 : (v1Of v0 ω).length = K := by
      dsimp only [v1Of, d1, c1DeliverRow]
      cases sS.chal1Data mId j <;> simp
    have hEff := c1_deliver_eff_props sF hm hj hreq hdelF hrc ω (v1Of v0 ω) (v2Of v0 ω) hl1
      (fun h => by simp [v1Of, h, LU1, K]) (fun h => by simp [v2Of, h, LU2, K])
    dsimp only [F, mkRealState, ef]
    dsimp only [v0, LU0] at hEff ⊢
    rw [hEff]
    rfl
  dsimp only [KernelStepEq, c1Kernel, mkKernel]
  erw [c1_deliver_sim_eq h0 h1 sF hm hj hreq hsm hdelF habF hrc, PMF.bind_map]
  simp only [Function.comp_def, hreal]
  erw [uniform_expose_xor_unifBool LU0 (fun ω => c' && c1EffR (cap κ) κ sS sF ω mId)
    (fun ω x => by simp [LU0, c1LensU0, c1EffR_set_sub])
    (fun v0 ω => F v0 (v1Of v0 ω) (v2Of v0 ω) ω)
    (fun v0 ω x => by
      have h1e : v1Of v0 (LU0.set ω x) = v1Of v0 ω :=
        c1_deliver_vRow_set hm hj c' v0 (Fin.val) (sS.chal1Data mId j) (C1SubCoins.u0Lens _)
          (C1SubCoins.u1Lens _) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) sS sF ω x
      have h2e : v2Of v0 (LU0.set ω x) = v2Of v0 ω :=
        c1_deliver_vRow_set hm hj c' v0 (fun t => K + t.val) (sS.chal2Data mId j)
          (C1SubCoins.u0Lens _) (C1SubCoins.u2Lens _)
          (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) sS sF ω x
      dsimp only [F]
      rw [h1e, h2e, c1Eff_set_u0 hm hj sF (hdel _ _ _)])]
  erw [PMF.bind_bind unifBool.eval]
  refine congrArg (PMF.bind unifBool.eval) (funext fun v0 => ?_)
  erw [c1_deliver_expose_opt (sS.chal1Data mId j) (d1 v0) LU1
    (fun ω t => c' && c1EffMR (cap κ) κ sS sF ω mId j t.val)
    (fun ω x => funext fun t => by
      dsimp only [LU1, c1LensU1]
      rw [c1EffMR_set_sub_u hm hj (C1SubCoins.u1Lens _) (fun _ _ => rfl) (fun _ _ => rfl)])
    (fun v1 ω => F v0 v1 (v2Of v0 ω) ω)
    (fun v1 ω x => by
      have h2e : v2Of v0 (LU1.set ω x) = v2Of v0 ω :=
        c1_deliver_vRow_set hm hj c' v0 (fun t => K + t.val) (sS.chal2Data mId j)
          (C1SubCoins.u1Lens _) (C1SubCoins.u2Lens _)
          (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) sS sF ω x
      dsimp only [F]
      rw [h2e, c1Eff_set_u1 hm hj sF (hdel _ _ _)])]
  erw [PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun v1 => ?_)
  erw [c1_deliver_expose_opt (sS.chal2Data mId j) (d1 v0) LU2
    (fun ω t => c' && c1EffMR (cap κ) κ sS sF ω mId j (K + t.val))
    (fun ω x => funext fun t => by
      dsimp only [LU2, c1LensU2]
      rw [c1EffMR_set_sub_u hm hj (C1SubCoins.u2Lens _) (fun _ _ => rfl) (fun _ _ => rfl)])
    (fun v2 ω => F v0 v1 v2 ω)
    (fun v2 ω x => by
      dsimp only [F]
      rw [c1Eff_set_u2 hm hj sF (hdel _ _ _)])]
  erw [PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun v2 => ?_)
  erw [PMF.pure_bind, PMF.map_comp]
  rfl

private theorem c1_step_sub1_deliver_active {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) (sp : MulSpec) (mId j : ℕ) (c' : Bool)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C1Inv (cap κ) κ C (sS, sF))
    (hm : mId < cap κ) (hj : j < mulCheckReps κ) (hreq : sS.hyb.p0.req mId = some sp)
    (hsm : (sS.ot ⟨sp, mId, j⟩).ot.senderMsgs.isSome = true)
    (hdelF : (sS.ot ⟨sp, mId, j⟩).ot.delivered = false)
    (habF : (sS.ot ⟨sp, mId, j⟩).ot.aborted = false)
    (hrc : (sS.ot ⟨sp, mId, j⟩).ot.receiverChoice = some c') :
    C1Step cap κ C (.inr (.inr (.sub 1 (.inr ⟨⟨sp, mId, j⟩, .deliver⟩)))) (sS, sF) := by
  let K := mulCheckReps κ
  let d1 : Bool → List Bool × List Bool × List Bool → List Bool := fun v0 d =>
    c1DeliverRow c' v0 d.1 d.2.1 d.2.2 K
  refine c1Step_of_exact
    (c1_deliver_kernel_eq h0 h1 sp mId j c' sF hm hj hreq hsm hdelF habF hrc)
    fun y hy => ?_
  erw [c1_deliver_sim_eq h0 h1 sF hm hj hreq hsm hdelF habF hrc] at hy
  supp_cases hy with ⟨v0, _, hv0⟩
  rcases hv0 with ⟨v1, hv1, v2, hv2, hy⟩
  subst hy
  obtain ⟨hl1, hd1⟩ := c1_deliver_opt_mem_len (K := K) (opt := sS.chal1Data mId j)
    (der := d1 v0) (fun _ => List.length_ofFn) hv1
  obtain ⟨hl2, hd2⟩ := c1_deliver_opt_mem_len (K := K) (opt := sS.chal2Data mId j)
    (der := d1 v0) (fun _ => List.length_ofFn) hv2
  exact ⟨c1_deliver_state_inv hInv hreq hsm hdelF habF hrc hl1 hl2
    (fun es ys as hc => hd1 (es, ys, as) hc) (fun es ys as hc => hd2 (es, ys, as) hc), le_rfl⟩

private theorem c1_inv_ot_update {c κ : ℕ} {C : Finset (Fin 2)}
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C1Inv c κ C (sS, sF))
    (sid : MulOTSID) (st' : FixedLenOTState)
    (hdelEq : ∀ m k, c1OTDeliv { sS with ot := Function.update sS.ot sid st' } m k =
      c1OTDeliv sS m k)
    (hml : st'.msgLen = mulOTLen κ)
    (hsm : st'.ot.senderMsgs = (sS.ot sid).ot.senderMsgs)
    (hdel : st'.ot.delivered = true → st'.ot.aborted = false ∧
      st'.ot.receiverChoice.isSome = true ∧
      ∃ msgs, st'.ot.senderMsgs = some msgs ∧
        msgs.m₀.length = mulOTLen κ ∧ msgs.m₁.length = mulOTLen κ) :
    C1Inv c κ C ({ sS with ot := Function.update sS.ot sid st' }, sF) :=
  ⟨hInv.corruptEq, hInv.hcom,
    c1_otInv_update hInv.ot sid st' hml (fun h => by simpa [hsm] using h) hdel,
    hInv.bank0Supp,
    fun m => (hInv.sess m).frame {} rfl (hdelEq m) (OptExt.refl _) (OptExt.refl _)
      (OptExt.refl _)⟩

private theorem c1_step_sub1_choose {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∈ C) (sid : MulOTSID) (b : Bool)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C1Inv (cap κ) κ C (sS, sF)) :
    C1Step cap κ C (.inr (.inr (.sub 1 (.inl (1, ⟨sid, .choose b⟩))))) (sS, sF) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  cases hrc : (sS.ot sid).ot.receiverChoice with
  | some c' =>
    refine c1Step_noop (r := .inr (.inr ⟨1, .inl none⟩)) hInv ?_ fun ω => ?_
    · erw [closeEval_sim_sub1]
      simp only [hComMulSimSub1, h1, ↓reduceIte, multiOTStepIn, fotFixedLenInput, h10, hrc,
        Option.isNone_some, Bool.false_eq_true, Function.update_eq_self]
      exact simEval_pure simSub1Tag _ _
    · erw [hComMulReal_handle_sub1]
      simp only [h1, ↓reduceIte, mkRealState, multiOTStepIn, fotFixedLenInput, h10, splitOT, hrc,
        Option.isNone_some, Bool.false_eq_true]
      erw [Machine.closeEval_pure]
      refine congrArg PMF.pure (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun s => ?_))))
      by_cases hs : s = sid
      · subst hs
        simp [splitOT, h1, hrc]
      · simp [Function.update_of_ne hs, splitOT, h1]
  | none =>
    let st' := { sS.ot sid with ot := { (sS.ot sid).ot with receiverChoice := some b } }
    let ot' := Function.update sS.ot sid st'
    have hdelEq : ∀ m k, c1OTDeliv { sS with ot := ot' } m k = c1OTDeliv sS m k := fun m k => by
      by_cases hmk : (m, k) = (sid.mId, sid.rep)
      · dsimp only [c1OTDeliv, ot']
        cases hreq : sS.hyb.p0.req m with
        | none => rfl
        | some sp =>
          by_cases hs : (⟨sp, m, k⟩ : MulOTSID) = sid
          · subst hs
            simp only [Function.update_self, st']
            cases hd : (sS.ot ⟨sp, m, k⟩).ot.delivered
            · simp
            · have := (hInv.ot.delivImp _ hd).2.1
              dsimp only at this
              simp [hrc] at this
          · simp [Function.update_of_ne hs]
      · exact c1OTDeliv_update_ne hmk
    refine c1Step_det (s' := ({ sS with ot := ot' }, sF))
      (r := .inr (.inr ⟨1, .inl none⟩)) ?_ (fun ω => ?_) ?_ le_rfl
    · erw [closeEval_sim_sub1]
      simp only [hComMulSimSub1, h1, ↓reduceIte, multiOTStepIn, fotFixedLenInput, h10, hrc,
        Option.isNone_none, st', ot']
      exact simEval_pure simSub1Tag _ _
    · erw [hComMulReal_handle_sub1]
      simp only [h1, ↓reduceIte]
      erw [Machine.closeEval_pure]
      rw [hInv.eff_eq_of_same (sS' := { sS with ot := ot' }) (sF' := sF)
        rfl rfl rfl rfl hdelEq (OptExt.refl _) ω]
      dsimp only [mkRealState, multiOTStepIn, fotFixedLenInput]
      simp only [h10, ↓reduceIte, splitOT, h1, hrc, Option.isNone_none]
      refine congrArg PMF.pure (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun s => ?_))))
      by_cases hs : s = sid <;> simp [hs, splitOT, ot', st', h1]
    · refine c1_inv_ot_update hInv sid st' hdelEq (hInv.ot.msgLen sid) rfl fun hd => ?_
      obtain ⟨ha, _, hm⟩ := hInv.ot.delivImp sid hd
      exact ⟨ha, rfl, hm⟩

private theorem c1_step_sub1_inl {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) (i : Fin 2)
    (req : SubSessionInput MulOTSID (OTInput (List Bool)))
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C1Inv (cap κ) κ C (sS, sF)) :
    C1Step cap κ C (.inr (.inr (.sub 1 (.inl (i, req))))) (sS, sF) := by
  have h01 : i = 0 ∨ i = 1 := by omega
  rcases h01 with rfl | rfl
  · refine c1Step_noop (r := .inr (.inr ⟨1, .inl none⟩)) hInv ?_ fun ω => ?_
    · erw [closeEval_sim_sub1]
      simp only [hComMulSimSub1, h0, ↓reduceIte]
      exact simEval_pure simSub1Tag _ _
    · erw [hComMulReal_handle_sub1]
      simp only [h0, ↓reduceIte]
      exact Machine.closeEval_pure _
  · rcases req with ⟨sid, x⟩
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    cases x with
    | send _ =>
      refine c1Step_noop (r := .inr (.inr ⟨1, .inl none⟩)) hInv ?_ fun ω => ?_
      · erw [closeEval_sim_sub1]
        simp only [hComMulSimSub1, h1, ↓reduceIte, multiOTStepIn, fotFixedLenInput, h10,
          Function.update_eq_self]
        exact simEval_pure simSub1Tag _ _
      · erw [hComMulReal_handle_sub1]
        simp only [h1, ↓reduceIte, multiOTStepIn, fotFixedLenInput, h10, Function.update_eq_self]
        exact Machine.closeEval_pure _
    | choose b => exact c1_step_sub1_choose h1 sid b hInv
    | query =>
      refine c1Step_noop (r := .inr (.inr ⟨1, .inl (sS.ot sid).ot.receiverOutput⟩)) hInv ?_
        fun ω => ?_
      · erw [closeEval_sim_sub1]
        simp only [hComMulSimSub1, h1, ↓reduceIte, multiOTStepIn, fotFixedLenInput, h10,
          Function.update_eq_self]
        exact simEval_pure simSub1Tag _ _
      · erw [hComMulReal_handle_sub1]
        simp only [h1, ↓reduceIte, multiOTStepIn, fotFixedLenInput, h10, Function.update_eq_self]
        erw [Machine.closeEval_pure]
        have hout : (splitOT κ C sS.ot (c1Eff (cap κ) κ sS sF ω) sid).ot.receiverOutput =
            (sS.ot sid).ot.receiverOutput := by
          dsimp only [OTState.receiverOutput, splitOT]
          simp only [h0, h1, ↓reduceIte]
          cases hab : (sS.ot sid).ot.aborted
          · cases hd : (sS.ot sid).ot.delivered
            · simp
            · obtain ⟨_, hrcS, msgs, hmsgs, hl0, hl1⟩ := hInv.ot.delivImp sid hd
              dsimp only at hrcS hmsgs
              rcases Option.isSome_iff_exists.mp hrcS with ⟨c', hrc⟩
              obtain ⟨hm, hj, hreq, _⟩ := hInv.ot.sendImp sid (by simp [hmsgs])
              dsimp only at hreq
              simp only [Bool.false_eq_true, ↓reduceIte, hmsgs, hrc, Option.map_some]
              have hdel : c1OTDeliv sS sid.mId sid.rep = some (c', msgs.select c') := by
                rcases sid with ⟨sp, m, j⟩
                simp only [c1OTDeliv, hreq, hd, ↓reduceIte, hrc, hmsgs]
              have hlen : (msgs.select c').length = mulOTLen κ := by
                cases c' <;> simp [OTMessages.select, hl0, hl1]
              have hs : C1SessInv (cap κ) κ sS sF sid.mId := hInv.sess sid.mId
              rw [c1_select_eq_vs hm hj hdel hlen
                (fun e y a hc => (hs.chal1Imp _ e y a hc).2 _ _ hdel)
                (fun e y a hc => (hs.chal2Imp _ e y a hc).2.2.2.1 _ _ hdel) ω]
          · simp
        dsimp only [mkRealState]
        rw [hout]
        rfl

private theorem c1_step_sub1_back_noop {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (sid : MulOTSID) (cmd : OTBackdoor) (r : OTBackdoorReply)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C1Inv (cap κ) κ C (sS, sF))
    (hsim : Machine.closeEval (((execMachine (fHComMul cap).toProtocol (hComMulSim cap) κ C).handle
      (.inr (.inr (.sub 1 (.inr ⟨sid, cmd⟩))))).run (sS, sF)) =
        PMF.pure (.inr (.inr ⟨1, .inr r⟩), (sS, sF)))
    (hback : multiOTStepBack ⟨sid, cmd⟩ sS.ot = (r, sS.ot)) :
    C1Step cap κ C (.inr (.inr (.sub 1 (.inr ⟨sid, cmd⟩)))) (sS, sF) := by
  refine c1Step_noop (r := .inr (.inr ⟨1, .inr r⟩)) hInv hsim fun ω => ?_
  dsimp only
  erw [c1_real_sub1_back_eq _ _ (splitOT_backdoor κ C sS.ot _ _), hback]
  rfl

private theorem c1_step_sub1_abort {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (sp : MulSpec) (mId j : ℕ) {sS : HComMulSimState} {sF : HComMulState}
    (hInv : C1Inv (cap κ) κ C (sS, sF)) :
    C1Step cap κ C (.inr (.inr (.sub 1 (.inr ⟨⟨sp, mId, j⟩, .abort⟩)))) (sS, sF) := by
  cases hd : (sS.ot ⟨sp, mId, j⟩).ot.delivered with
  | true =>
    refine c1_step_sub1_back_noop ⟨sp, mId, j⟩ .abort .ack hInv ?_ ?_
    · erw [closeEval_sim_sub1]
      simp only [hComMulSimSub1, multiOTStepBack, fotFixedLenBackdoor, hd, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, Function.update_eq_self]
      exact simEval_pure simSub1Tag _ _
    · simp [multiOTStepBack, fotFixedLenBackdoor, hd]
  | false =>
    let st' := { sS.ot ⟨sp, mId, j⟩ with ot := { (sS.ot ⟨sp, mId, j⟩).ot with aborted := true } }
    let ot' := Function.update sS.ot ⟨sp, mId, j⟩ st'
    have hdelEq : ∀ m k, c1OTDeliv { sS with ot := ot' } m k = c1OTDeliv sS m k := fun m k => by
      by_cases hmk : (m, k) = (mId, j)
      · dsimp only [c1OTDeliv, ot']
        cases hreq : sS.hyb.p0.req m with
        | none => rfl
        | some sp' =>
          by_cases hs : (⟨sp', m, k⟩ : MulOTSID) = ⟨sp, mId, j⟩
          · dsimp only
            rw [hs]
            simp [Function.update_self, st', hd]
          · simp [Function.update_of_ne hs]
      · exact c1OTDeliv_update_ne hmk
    have hback : multiOTStepBack ⟨⟨sp, mId, j⟩, .abort⟩ sS.ot = (.ack, ot') := by
      simp [multiOTStepBack, fotFixedLenBackdoor, hd, ot', st']
    refine c1Step_det (s' := ({ sS with ot := ot' }, sF))
      (r := .inr (.inr ⟨1, .inr .ack⟩)) ?_ (fun ω => ?_) ?_ le_rfl
    · erw [closeEval_sim_sub1]
      simp only [hComMulSimSub1, hback]
      exact simEval_pure simSub1Tag _ _
    · dsimp only
      erw [c1_real_sub1_back_eq _ _ (splitOT_backdoor κ C sS.ot _ _), hback]
      rw [hInv.eff_eq_of_same (sS' := { sS with ot := ot' }) (sF' := sF)
        rfl rfl rfl rfl hdelEq (OptExt.refl _) ω]
      rfl
    · refine c1_inv_ot_update hInv ⟨sp, mId, j⟩ st' hdelEq (hInv.ot.msgLen _) rfl fun h => ?_
      dsimp only [st'] at h
      simp [hd] at h

private theorem c1_step_sub1_deliver {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) (sp : MulSpec) (mId j : ℕ)
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C1Inv (cap κ) κ C (sS, sF)) :
    C1Step cap κ C (.inr (.inr (.sub 1 (.inr ⟨⟨sp, mId, j⟩, .deliver⟩)))) (sS, sF) := by
  by_cases hact : ((sS.ot ⟨sp, mId, j⟩).ot.senderMsgs.isSome &&
      !(sS.ot ⟨sp, mId, j⟩).ot.delivered && !(sS.ot ⟨sp, mId, j⟩).ot.aborted) = true
  · have ⟨⟨hsm, hdelF⟩, habF⟩ :
        ((sS.ot ⟨sp, mId, j⟩).ot.senderMsgs.isSome = true ∧
          (sS.ot ⟨sp, mId, j⟩).ot.delivered = false) ∧
          (sS.ot ⟨sp, mId, j⟩).ot.aborted = false := by
      simpa [Bool.and_eq_true] using hact
    obtain ⟨hm, hj, hreq, _⟩ := hInv.ot.sendImp ⟨sp, mId, j⟩ hsm
    dsimp only at hm hj hreq
    cases hrc : (sS.ot ⟨sp, mId, j⟩).ot.receiverChoice with
    | some c' =>
      exact c1_step_sub1_deliver_active h0 h1 sp mId j c' hInv hm hj hreq hsm hdelF habF hrc
    | none =>
      refine c1_step_sub1_back_noop ⟨sp, mId, j⟩ .deliver .ack hInv ?_ ?_
      · erw [closeEval_sim_sub1]
        simp only [hComMulSimSub1, h0, h1, hm, hj, hreq, hsm, hdelF, habF, hrc,
          not_false_eq_true, decide_true, beq_self_eq_true, Bool.not_false, Bool.and_self,
          ↓reduceIte]
        exact simEval_pure simSub1Tag _ _
      · simp [multiOTStepBack, fotFixedLenBackdoor, hrc]
  · have hno : multiOTStepBack ⟨⟨sp, mId, j⟩, .deliver⟩ sS.ot = (.ack, sS.ot) := by
      dsimp only [multiOTStepBack, fotFixedLenBackdoor]
      by_cases hcond : ((sS.ot ⟨sp, mId, j⟩).ot.senderMsgs.isSome &&
          (sS.ot ⟨sp, mId, j⟩).ot.receiverChoice.isSome &&
          !(sS.ot ⟨sp, mId, j⟩).ot.aborted) = true
      · have hdel : (sS.ot ⟨sp, mId, j⟩).ot.delivered = true := by
          cases hd : (sS.ot ⟨sp, mId, j⟩).ot.delivered with
          | true => rfl
          | false =>
            simp only [Bool.and_eq_true] at hcond hact
            exact absurd ⟨⟨hcond.1.1, by simp [hd]⟩, hcond.2⟩ hact
        simp only [hcond, ↓reduceIte, Prod.mk.injEq, true_and, Function.update_eq_self_iff]
        cases h : sS.ot ⟨sp, mId, j⟩ with | mk ml o =>
          cases o
          simp only [h] at hdel
          subst hdel
          rfl
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte, Function.update_eq_self]
    have hgf : (decide ((0 : Fin 2) ∉ C) && decide ((1 : Fin 2) ∈ C) &&
        decide (mId < cap κ) && decide (j < mulCheckReps κ) &&
        (sS.hyb.p0.req mId == some sp) && (sS.ot ⟨sp, mId, j⟩).ot.senderMsgs.isSome &&
        !(sS.ot ⟨sp, mId, j⟩).ot.delivered && !(sS.ot ⟨sp, mId, j⟩).ot.aborted) = false := by
      by_contra ht
      rw [Bool.not_eq_false] at ht
      simp only [Bool.and_eq_true] at ht hact
      exact hact ⟨⟨ht.1.1.2, ht.1.2⟩, ht.2⟩
    refine c1_step_sub1_back_noop ⟨sp, mId, j⟩ .deliver .ack hInv ?_ hno
    erw [closeEval_sim_sub1]
    simp only [hComMulSimSub1, hgf, Bool.false_eq_true, ↓reduceIte, hno]
    exact simEval_pure simSub1Tag _ _

theorem c1_step_sub1 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C)
    (subQ : RoutedNetQ 2 (SubSessionInput MulOTSID (OTInput (List Bool)))
      (SubSessionBackdoor MulOTSID OTBackdoor))
    {sS : HComMulSimState} {sF : HComMulState} (hInv : C1Inv (cap κ) κ C (sS, sF)) :
    C1Step cap κ C (.inr (.inr (.sub 1 subQ))) (sS, sF) := by
  rcases subQ with ⟨i, req⟩ | ⟨⟨sp, mId, j⟩, cmd⟩
  · exact c1_step_sub1_inl h0 h1 i req hInv
  · cases cmd with
    | query =>
      refine c1_step_sub1_back_noop ⟨sp, mId, j⟩ .query
        (.status (sS.ot ⟨sp, mId, j⟩).ot.status) hInv ?_ ?_
      · erw [closeEval_sim_sub1]
        simp only [hComMulSimSub1, multiOTStepBack, fotFixedLenBackdoor, Function.update_eq_self]
        exact simEval_pure simSub1Tag _ _
      · simp [multiOTStepBack, fotFixedLenBackdoor]
    | abort => exact c1_step_sub1_abort sp mId j hInv
    | deliver => exact c1_step_sub1_deliver h0 h1 sp mId j hInv

end Cslib.Crypto.Protocols.UC
