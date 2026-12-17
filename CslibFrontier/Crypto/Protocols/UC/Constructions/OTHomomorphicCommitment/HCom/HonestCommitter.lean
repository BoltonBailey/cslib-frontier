/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.SimCore
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.HCom.HonestCommitterCore
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Exact Simulation of `hComProtocol0` When Committer `0` Is Honest (`0 ∉ C`)

This module proves exact distributional equality (`advantage = 0`) between `hComProtocol0 cap`
with `dummyAdversary` and `fHCom 0 cap` with `hComSim0 cap` whenever committer `0` is honest
(`0 ∉ C`, covering both the both-honest case `C = ∅` and the corrupted-verifier case `C = {1}`),
building on the invariant, coupling kernel, and disintegration lemmas of `HCom.HonestCommitterCore`.

## Main results

* `Cslib.Crypto.Protocols.UC.HCom.eval_exec_honestCommitter`: exact equality for `0 ∉ C`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.HCom

open Cslib.BitString Cslib.Probability
open Cslib.Crypto.Protocols.UC.StringOT
open scoped ENNReal

/-! ### Single-step coupling helpers -/

private def StepHC (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (q : HComExecQ)
    (sS : HComSimState (cap κ) κ) (sF : HComState) : Prop :=
  (kernelHC C (sS, sF)).bind (fun t => realStep cap κ C q t) =
    (idealStep cap κ C q (sS, sF)).bind (fun y => (kernelHC C y.2).map (y.1, ·)) ∧
  ∀ y ∈ (idealStep cap κ C q (sS, sF)).support, InvHCState (cap κ) κ C y.2

private theorem realStep_inl_pure {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {i : Fin 2}
    (hi : i ∉ C) {x : HComInput} {sH sH' : HComHybridState} {sub : ℕ → FixedLenOTState}
    {r : Option HComOutput}
    (h : ((hComHybrid0 cap κ C).handle (.inl (i, x))).run sH = pure (r, sH')) :
    realStep cap κ C (.inl (i, x)) (sH, sub) = PMF.pure (r, (sH', sub)) := by
  rw [realStep_inl, ite_eq_right hi, h]
  erw [liftDynParty_pure, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]

private theorem realStep_outer_pure {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {nq : HComNetQ} {sH sH' : HComHybridState} {sub : ℕ → FixedLenOTState} {r : HComNetR}
    (h : ((hComHybrid0 cap κ C).handle (.inr nq)).run sH = pure (r, sH')) :
    realStep cap κ C (.inr (.inr (.outer nq))) (sH, sub) =
      PMF.pure (.inr (.inl r), (sH', sub)) := by
  rw [realStep_outer, h]
  erw [liftDynParty_pure, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]

private theorem realStep_sub_eq {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {sid : ℕ}
    {rq : RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor}
    {sH : HComHybridState} {sub sub' : ℕ → FixedLenOTState}
    {r : RoutedNetR (OTOutput (List Bool)) OTBackdoorReply}
    (hr : (routedPure C fotFixedLenInput fotFixedLenBackdoor rq (sub sid)).1 = r)
    (hsub : ∀ sid', Function.update sub sid
      (routedPure C fotFixedLenInput fotFixedLenBackdoor rq (sub sid)).2 sid' = sub' sid') :
    realStep cap κ C (.inr (.inr (.sub sid rq))) (sH, sub) =
      PMF.pure (.inr (.inr r), (sH, sub')) := by
  rw [realStep_sub]
  exact congrArg PMF.pure (Prod.ext (congrArg (Sum.inr ∘ Sum.inr) hr)
    (Prod.ext rfl (funext hsub)))

private theorem stepHC_pure {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {q : HComExecQ}
    {sS sS' : HComSimState (cap κ) κ} {sF sF' : HComState} (r : HComExecSpec q)
    (hideal : idealStep cap κ C q (sS, sF) = PMF.pure (r, (sS', sF')))
    (hreal : ∀ optΔ optS,
      (sS.committerSetup = true ↔ optS.isSome = true) →
      ((1 : Fin 2) ∉ C ∧ sS.verifierSetup = true ↔ optΔ.isSome = true) →
      (∀ rp m0, optS = some (rp, m0) →
        rp.1 ∈ affSet (sentDSet (cap κ) sS.sentD) (rMainKnown (cap κ) sS.sentD sF.bits) ∧
        rp.2 ∈ (rMaskLaw (cap κ) κ sS.setupResp rp.1).support ∧
        ∀ j : Fin (4 * κ), m0 j ∈ (m0SessLaw sS rp.1 rp.2 j).support) →
      realStep cap κ C q (realStateHC C sS sF optS optΔ) =
        PMF.pure (r, realStateHC C sS' sF' optS optΔ))
    (hI' : InvHC (cap κ) κ C sS' sF')
    (hvs : sS'.verifierSetup = sS.verifierSetup := by rfl)
    (hcs : sS'.committerSetup = sS.committerSetup := by rfl)
    (haff : affSet (sentDSet (cap κ) sS'.sentD) (rMainKnown (cap κ) sS'.sentD sF'.bits) =
      affSet (sentDSet (cap κ) sS.sentD) (rMainKnown (cap κ) sS.sentD sF.bits) := by rfl)
    (hsr : sS'.setupResp = sS.setupResp := by rfl)
    (hm0 : ∀ rMain rMask j, m0SessLaw sS' rMain rMask j = m0SessLaw sS rMain rMask j :=
      by intro _ _ _; rfl) : StepHC cap κ C q sS sF := by
  refine ⟨?_, fun y hy => ?_⟩
  · rw [hideal, PMF.pure_bind]
    dsimp only [kernelHC]
    rw [hvs, hcs]
    simp only [pmf_norm]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun optΔ hΔ => ?_
    have hΔiff : ((1 : Fin 2) ∉ C ∧ sS.verifierSetup = true ↔ optΔ.isSome = true) := by
      split_ifs at hΔ with h1
      · rw [PMF.mem_support_map_iff] at hΔ
        obtain ⟨Δ, _, rfl⟩ := hΔ
        simp [h1]
      · rw [PMF.mem_support_pure_iff] at hΔ
        subst hΔ
        simp [h1]
    by_cases hcsT : sS.committerSetup = true
    · simp only [hcsT, ↓reduceIte, pmf_norm]
      have haffPMF : PMF.uniformOfFinset
          (affSet (sentDSet (cap κ) sS'.sentD) (rMainKnown (cap κ) sS'.sentD sF'.bits))
          (affSet_nonempty _ _) =
          PMF.uniformOfFinset
          (affSet (sentDSet (cap κ) sS.sentD) (rMainKnown (cap κ) sS.sentD sF.bits))
          (affSet_nonempty _ _) := by congr 1
      rw [haffPMF, hsr]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun rMain hrM => ?_
      refine Probability.PMF.bind_congr_on_support _ _ _ fun rMask hrK => ?_
      rw [congrArg Probability.PMF.pi (funext (hm0 rMain rMask))]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun m0 hm0s => ?_
      exact hreal optΔ (some ((rMain, rMask), m0)) (by simp [hcsT]) hΔiff
        fun rp m0' heq => by
          rcases Prod.mk.inj (Option.some.inj heq) with ⟨rfl, rfl⟩
          exact ⟨(PMF.mem_support_uniformOfFinset_iff _ _).mp hrM, hrK,
            (Probability.PMF.mem_support_pi_iff _ _).mp hm0s⟩
    · have hcsF : sS.committerSetup = false := Bool.eq_false_iff.mpr hcsT
      simp only [hcsF, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind, PMF.pure_map]
      exact hreal optΔ none (by simp [hcsF]) hΔiff (fun _ _ h => by cases h)
  · rcases y with ⟨r', sS1, sF1⟩
    rw [hideal, PMF.mem_support_pure_iff] at hy
    rcases Prod.mk.inj hy with ⟨_, hs⟩
    rcases Prod.mk.inj hs with ⟨rfl, rfl⟩
    exact hI'

private theorem stepHC_outer_noop {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {nq : HComNetQ}
    {sS : HComSimState (cap κ) κ} {sF : HComState} (r : HComNetR) (hI : InvHC (cap κ) κ C sS sF)
    (hideal : ProbOracleComp.runWith (hComIdealOracle cap C) (simOuter C nq sS) sF =
      PMF.pure ((r, sS), sF))
    (hreal : ∀ optΔ optS,
      (sS.committerSetup = true ↔ optS.isSome = true) →
      ((1 : Fin 2) ∉ C ∧ sS.verifierSetup = true ↔ optΔ.isSome = true) →
      ((hComHybrid0 cap κ C).handle (.inr nq)).run (realStateHC C sS sF optS optΔ).1 =
        pure (r, (realStateHC C sS sF optS optΔ).1)) :
    StepHC cap κ C (.inr (.inr (.outer nq))) sS sF :=
  stepHC_pure (.inr (.inl r)) (by rw [idealStep_outer, hideal, PMF.pure_map])
    (fun optΔ optS hcsI hΔI _ => realStep_outer_pure (hreal optΔ optS hcsI hΔI)) hI

private theorem optS_eq_none_of_cs_false {c κ : ℕ} {sS : HComSimState c κ}
    {optS : Option ((BitString c × BitString κ) × (Fin (4 * κ) → BitString c × BitString κ))}
    (hcs : sS.committerSetup = false) (hcsI : sS.committerSetup = true ↔ optS.isSome = true) :
    optS = none := by
  cases optS with
  | none => rfl
  | some _ => exact absurd (hcsI.mpr rfl) (by simp [hcs])

private theorem optΔ_eq_none_of_vs_false {c κ : ℕ} {C : Finset (Fin 2)} {sS : HComSimState c κ}
    {optΔ : Option (BitString (4 * κ))} (hvs : sS.verifierSetup = false)
    (hΔI : (1 : Fin 2) ∉ C ∧ sS.verifierSetup = true ↔ optΔ.isSome = true) :
    optΔ = none := by
  cases optΔ with
  | none => rfl
  | some _ => exact absurd (hΔI.mpr rfl).2 (by simp [hvs])

/-! ### Committer-side sampling and disintegration steps (`0 ∉ C`) -/

private theorem stepHC_startCommitterSetup {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) {sS : HComSimState (cap κ) κ} {sF : HComState}
    (hI : InvHC (cap κ) κ C sS sF) :
    StepHC cap κ C (.inr (.inr (.outer .startCommitterSetup))) sS sF := by
  by_cases hcs : sS.committerSetup = true
  · exact stepHC_outer_noop .ack hI (by simp [simOuter, h0, hcs, ProbOracleComp.runWith_pure])
      fun optΔ optS hcsI _ => by
        simp [hComHybrid0, realStateHC, h0, hcsI.mp hcs, StateT.run]
  · have hcsF : sS.committerSetup = false := Bool.eq_false_iff.mpr hcs
    obtain ⟨hsrNone, hsdNone, _, hoeNil⟩ := hI.not_cs hcsF
    let dummy := List.replicate (cap κ + κ) false
    let sub' := fun sid =>
      if sid < 4 * κ && (sS.sub sid).ot.senderMsgs.isNone then
        { sS.sub sid with ot := { (sS.sub sid).ot with senderMsgs := some ⟨dummy, dummy⟩ } }
      else sS.sub sid
    let sS' : HComSimState (cap κ) κ := { sS with committerSetup := true, sub := sub' }
    have hsmNone (j : Fin (4 * κ)) : (sS.sub j.val).ot.senderMsgs = none :=
      Option.isNone_iff_eq_none.mp
        (Option.isSome_eq_false_iff.mp (by simpa [hcsF] using hI.sub_sm j))
    refine ⟨?_, fun y hy => ?_⟩
    · rw [idealStep_outer]
      simp only [simOuter, h0, hcsF, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_bind]
      dsimp only [kernelHC]
      simp only [hcsF, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind, PMF.pure_map,
        PMF.bind_bind, PMF.map_bind]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun optΔ _ => ?_
      rw [realStep_outer]
      conv_lhs => dsimp only [hComHybrid0, realStateHC, hComOTCount, hComOTLen, StateT.run]
      simp only [h0, decide_false, Option.map_none, Option.isSome_none, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte, closeEval_runFrom_liftDynParty_sample_bind,
        eval_uniformBits, uniformList,
        ProbComp.eval_replicate_of_uniform (4 * κ) _ List.ofFn (eval_uniformBits _),
        pmf_norm]
      have haffR : PMF.uniformOfFinset
            (affSet (sentDSet (cap κ) sS.sentD) (rMainKnown (cap κ) sS.sentD sF.bits))
            (affSet_nonempty _ _) = PMF.uniformOfFintype (BitString (cap κ)) := by
        have hU : affSet (sentDSet (cap κ) sS.sentD) (rMainKnown (cap κ) sS.sentD sF.bits) =
            Finset.univ := Finset.eq_univ_iff_forall.mpr fun _ => by
          simp [mem_affSet_iff, sentDSet, hsdNone]
        simp only [hU, PMF.uniformOfFintype]
      have hm0Eq (rM : BitString (cap κ)) (rK : BitString κ) :
          Probability.PMF.pi (m0SessLaw sS' rM rK) =
            (PMF.uniformOfFintype (Fin (4 * κ) → BitString (cap κ + κ))).map
              (fun f j => (Fin.appendEquiv (cap κ) κ).symm (f j)) := by
        rw [← Probability.PMF.pi_uniformOfFintype, ← Probability.PMF.pi_map]
        refine congrArg Probability.PMF.pi (funext fun j => ?_)
        simp only [m0SessLaw, m0MainLaw, m0MaskLaw, sS', (hoeNil j).1, (hoeNil j).2, hsrNone,
          List.map_nil, linSol_nil, Finset.univ_nonempty, ↓reduceDIte]
        change ((PMF.uniformOfFintype (BitString (cap κ))).bind fun m0M =>
          (PMF.uniformOfFintype (BitString κ)).map fun m0K => (m0M, m0K)) = _
        relabel_uniform (Fin.appendEquiv (cap κ) κ)
        exact (Equiv.symm_apply_apply _ _).symm
      simp only [haffR, rMaskLaw, hsrNone]
      simp only [sS', sub', dummy, hsrNone] at hm0Eq
      relabel_uniform ← (Fin.appendEquiv (cap κ) κ) with rP
      rcases rP with ⟨rM, rK⟩
      rw [hm0Eq rM rK, PMF.map_comp, PMF.map]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun m0Vec _ => ?_
      dsimp only [Function.comp_def]
      rw [liftDynParty_bind]
      erw [Machine.runFrom_bind, runFrom_eagerFixed_sendLoop h0, pure_bind,
        liftDynParty_pure, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
      have hrW : List.ofFn (Fin.appendEquiv (cap κ) κ (rM, rK)) = mkWord (rM, rK) :=
        List.ofFn_fin_append rM rK
      have hm0L : (List.ofFn fun j : Fin (4 * κ) => List.ofFn (m0Vec j)) =
          (List.ofFn fun j : Fin (4 * κ) =>
            mkWord ((Fin.appendEquiv (cap κ) κ).symm (m0Vec j))) :=
        congrArg List.ofFn (funext fun j => by
          conv_lhs => rw [← (Fin.appendEquiv (cap κ) κ).apply_symm_apply (m0Vec j)]
          exact List.ofFn_fin_append _ _)
      refine congrArg PMF.pure (Prod.ext rfl (Prod.ext ?_ (funext fun sid => ?_)))
      · dsimp only [realStateHC]
        refine congrArg₂ HComHybridState.mk (by simp [hrW, hm0L]) ?_
        by_cases h1 : (1 : Fin 2) ∈ C
        · simp [h1]
        · cases hch : sS.chalEs with
          | none => simp [h1]
          | some es =>
            have hκ0 : κ = 0 := by
              by_contra hne
              exact hcs ((hI.honVer_chal h1 es hch).1 (Nat.pos_of_ne_zero hne))
            subst hκ0
            cases optΔ <;> simp [h1, realReadyQs]
      · by_cases hlt : sid < 4 * κ
        · have hfit := fitOTMessages_eq (l := cap κ + κ)
            (msgs := ⟨mkWord ((Fin.appendEquiv (cap κ) κ).symm (m0Vec ⟨sid, hlt⟩)),
              listXor (cap κ + κ) [mkWord ((Fin.appendEquiv (cap κ) κ).symm (m0Vec ⟨sid, hlt⟩)),
                mkWord (rM, rK)]⟩)
            (length_mkWord _) (by simp)
          simp only [sendFixedLenSubState, realStateHC, hlt, ↓reduceIte, ↓reduceDIte,
            hsmNone ⟨sid, hlt⟩, Option.isNone_none, Option.map_some, hI.msgLen_eq sid, decide_true,
            Bool.and_self, hm0L, hrW, List.getD_eq_getElem?_getD,
            List.getElem?_ofFn, Option.getD_some, hfit]
        · simp [sendFixedLenSubState, realStateHC, hlt]
    · rcases y with ⟨r', sS1, sF1⟩
      simp only [idealStep_outer, simOuter, h0, hcsF, decide_false, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map,
        PMF.mem_support_pure_iff, Prod.mk.injEq] at hy
      rcases hy with ⟨_, rfl, rfl⟩
      exact hI.of_startCommitterSetup hcsF

private theorem stepHC_sendCommit {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (id : ℕ) {sS : HComSimState (cap κ) κ} {sF : HComState}
    (hI : InvHC (cap κ) κ C sS sF) :
    StepHC cap κ C (.inr (.inr (.outer (.sendCommit id)))) sS sF := by
  cases hsd : sS.sentD id with
  | some d =>
    exact stepHC_outer_noop (.commitBit (some d)) hI
      (by simp [simOuter, h0, hsd, ProbOracleComp.runWith_pure])
      fun _ _ _ _ => by simp [hComHybrid0, realStateHC, h0, hsd, StateT.run]
  | none =>
    by_cases hcs : sS.committerSetup = false
    · exact stepHC_outer_noop (.commitBit none) hI
        (by simp [simOuter, h0, hsd, hcs, ProbOracleComp.runWith_pure])
        fun _ optS hcsI _ => by
          simp [hComHybrid0, realStateHC, h0, hsd, optS_eq_none_of_cs_false hcs hcsI, StateT.run]
    · have hcsT : sS.committerSetup = true := Bool.eq_true_of_not_eq_false hcs
      cases hb : sF.bits id with
      | none =>
        refine stepHC_outer_noop (.commitBit none) hI ?_ fun _ optS _ _ => ?_
        · simp only [simOuter, h0, hsd, hcsT, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            ProbOracleComp.runWith_bind, runWith_qIdeal_backdoor, HComState.stepBackdoor, hb,
            Option.isSome_none, PMF.pure_bind]
          cases sF.aborted <;> simp [ProbOracleComp.runWith_pure]
        · simp only [hComHybrid0, realStateHC, h0, hsd, hb, ↓reduceIte, StateT.run]
          cases optS <;> rfl
      | some b =>
        have hid : id < cap κ := hI.bits_lt id (by simp [hb])
        let idx : Fin (cap κ) := ⟨id, hid⟩
        have hnotMem : idx ∉ sentDSet (cap κ) sS.sentD := by simp [sentDSet, idx, hsd]
        let sS' (d : Bool) : HComSimState (cap κ) κ :=
          { sS with sentD := Function.update sS.sentD id (some d) }
        have hideal : idealStep cap κ C (.inr (.inr (.outer (.sendCommit id)))) (sS, sF) =
            (PMF.uniformOfFintype Bool).map fun d =>
              (.inr (.inl (.commitBit (some d))), (sS' d, sF)) := by
          rw [idealStep_outer]
          simp only [simOuter, h0, hsd, hcsT, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            ProbOracleComp.runWith_bind, runWith_qIdeal_backdoor, HComState.stepBackdoor, hb,
            Option.isSome_some, PMF.pure_bind, ProbOracleComp.runWith_sample, eval_unifBool,
            ProbOracleComp.runWith_pure, PMF.map_bind, PMF.bind_map, PMF.pure_map,
            Function.comp_def]
          rw [PMF.map]
          refine Probability.PMF.bind_congr_on_support _ _ _ fun d _ => ?_
          simp [sS', hcsT]
        refine ⟨?_, fun y hy => ?_⟩
        · rw [hideal, PMF.bind_map]
          dsimp only [kernelHC]
          simp only [hcsT, ↓reduceIte, sS', pmf_norm]
          pmf_hoist (if (1 : Fin 2) ∉ C ∧ sS.verifierSetup = true then
            (PMF.uniformOfFintype (BitString (4 * κ))).map some else PMF.pure none)
          refine Probability.PMF.bind_congr_on_support _ _ _ fun optΔ _ => ?_
          rw [uniform_affSet_eq_bind_insert hnotMem, PMF.bind_bind]
          relabel_uniform (Equiv.addLeft b) with rBit
          simp only [Equiv.coe_addLeft, Bool.add_eq_xor]
          have haffU : affSet (sentDSet (cap κ) (Function.update sS.sentD id (some (b ^^ rBit))))
                (rMainKnown (cap κ) (Function.update sS.sentD id (some (b ^^ rBit))) sF.bits) =
              affSet (insert idx (sentDSet (cap κ) sS.sentD))
                (Function.update (rMainKnown (cap κ) sS.sentD sF.bits) idx rBit) := by
            ext rM
            simp only [mem_affSet_iff, Finset.mem_insert, sentDSet, Finset.mem_filter,
              Finset.mem_univ, true_and]
            refine forall_congr' fun i => ?_
            rcases eq_or_ne i idx with rfl | hi
            · have hxb : ((b ^^ rBit) ^^ b) = rBit := by cases b <;> cases rBit <;> rfl
              simp [idx, rMainKnown, hb, hxb]
            · simp [hi, Function.update_of_ne (show i.val ≠ id from fun e => hi (Fin.ext e)),
                rMainKnown]
          have hpmfU : PMF.uniformOfFinset
                (affSet (sentDSet (cap κ) (Function.update sS.sentD id (some (b ^^ rBit))))
                  (rMainKnown (cap κ) (Function.update sS.sentD id (some (b ^^ rBit))) sF.bits))
                (affSet_nonempty _ _) =
              PMF.uniformOfFinset (affSet (insert idx (sentDSet (cap κ) sS.sentD))
                (Function.update (rMainKnown (cap κ) sS.sentD sF.bits) idx rBit))
                (affSet_nonempty _ _) := by congr 1
          rw [hpmfU]
          refine Probability.PMF.bind_congr_on_support _ _ _ fun rMain hrM => ?_
          have hri : rMain idx = rBit := by
            simpa using (mem_affSet_iff.mp ((PMF.mem_support_uniformOfFinset_iff _ _).mp hrM))
              idx (Finset.mem_insert_self _ _)
          refine Probability.PMF.bind_congr_on_support _ _ _ fun rMask _ => ?_
          refine Probability.PMF.bind_congr_on_support _ _ _ fun m0 _ => ?_
          refine realStep_outer_pure ?_
          dsimp only [hComHybrid0, realStateHC, StateT.run]
          simp only [h0, hsd, hb, Option.map_some, ↓reduceIte, getD_mkWord_lt _ hid, idx, hri]
        · rw [hideal, PMF.mem_support_map_iff] at hy
          obtain ⟨d, _, rfl⟩ := hy
          exact hI.of_sendCommit hcsT hsd hb d

private theorem stepHC_sendSetupResponse {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (es : List (List Bool)) {sS : HComSimState (cap κ) κ} {sF : HComState}
    (hI : InvHC (cap κ) κ C sS sF) :
    StepHC cap κ C (.inr (.inr (.outer (.sendSetupResponse es)))) sS sF := by
  cases hsr : sS.setupResp with
  | some p =>
    exact stepHC_outer_noop (.setupResp (some p.2)) hI
      (by simp [simOuter, h0, hsr, ProbOracleComp.runWith_pure])
      fun _ _ _ _ => by simp [hComHybrid0, realStateHC, h0, hsr, StateT.run]
  | none =>
    let authOk := if (1 : Fin 2) ∈ C then true else sS.chalEs == some es
    by_cases hcond : (sS.committerSetup && authOk && (es.length == κ)) = true
    · simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨⟨hcsT, hauth⟩, hlen⟩
      have hchalEq : (1 : Fin 2) ∉ C → sS.chalEs = some es := fun h1 => by
        simpa [authOk, h1] using hauth
      let mkResp (ys : BitString κ) (cols : Fin (4 * κ) → BitString κ) : SetupResp :=
        { ys := List.ofFn ys
          tags := List.ofFn fun t : Fin κ => List.ofFn fun j : Fin (4 * κ) => cols j t }
      let sS' (ys : BitString κ) (cols : Fin (4 * κ) → BitString κ) : HComSimState (cap κ) κ :=
        { sS with setupResp := some (es, mkResp ys cols) }
      have hideal : idealStep cap κ C (.inr (.inr (.outer (.sendSetupResponse es)))) (sS, sF) =
          (PMF.uniformOfFintype (BitString κ)).bind fun ys =>
            (Probability.PMF.pi (setupColLaw es ys sS.delQ)).map fun cols =>
              (.inr (.inl (.setupResp (some (mkResp ys cols)))), (sS' ys cols, sF)) := by
        rw [idealStep_outer]
        simp only [simOuter, h0, hsr, hcsT, hlen, Bool.true_and, beq_self_eq_true, ↓reduceIte,
          show (if (1 : Fin 2) ∈ C then true else sS.chalEs == some es) = true from hauth,
          ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, eval_uniformBits,
          uniformList, eval_simSetupTagsLoop, ProbOracleComp.runWith_pure, PMF.map_bind,
          PMF.bind_map, PMF.pure_map, Function.comp_def]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun ys _ => ?_
        simp [PMF.map, Function.comp_def, sS', mkResp, hcsT]
      refine ⟨?_, fun y hy => ?_⟩
      · rw [hideal, PMF.bind_bind]
        dsimp only [kernelHC]
        simp only [hcsT, ↓reduceIte, sS', pmf_norm]
        pmf_hoist (if (1 : Fin 2) ∉ C ∧ sS.verifierSetup = true then
          (PMF.uniformOfFintype (BitString (4 * κ))).map some else PMF.pure none)
        refine Probability.PMF.bind_congr_on_support _ _ _ fun optΔ _ => ?_
        pmf_hoist (PMF.uniformOfFinset (affSet (sentDSet (cap κ) sS.sentD)
          (rMainKnown (cap κ) sS.sentD sF.bits)) (affSet_nonempty _ _))
        refine Probability.PMF.bind_congr_on_support _ _ _ fun rMain _ => ?_
        simp only [rMaskLaw, hsr]
        let shiftR := Equiv.addRight (fun t : Fin κ => ofList (cap κ) (es.getD t.val []) ⬝ᵥ rMain)
        relabel_uniform shiftR with rMask
        let ys := shiftR rMask
        have hys : ys = fun t : Fin κ => rMask t ^^ (ofList (cap κ) (es.getD t.val []) ⬝ᵥ rMain) :=
          funext fun t => by simp [ys, shiftR, Bool.add_eq_xor]
        have hrMaskEq (cols : Fin (4 * κ) → BitString κ) :
            (fun t : Fin κ => (mkResp ys cols).ys.getD t.val false ^^
              (ofList (cap κ) (es.getD t.val []) ⬝ᵥ rMain)) = rMask := funext fun t => by
          simp only [mkResp, List.getD_ofFn, hys]
          cases rMask t <;> cases ofList (cap κ) (es.getD t.val []) ⬝ᵥ rMain <;> rfl
        trans (((Probability.PMF.pi (m0SessLaw sS rMain rMask)).map fun m0 =>
            ((fun j t => (m0 j).2 t ^^ (ofList (cap κ) (es.getD t.val []) ⬝ᵥ (m0 j).1)), m0)).map
          fun p => (.inr (.inl (.setupResp (some (mkResp ys p.1)))),
            realStateHC C (sS' ys p.1) sF (some ((rMain, rMask), p.2)) optΔ))
        · rw [PMF.map_comp, PMF.map]
          refine Probability.PMF.bind_congr_on_support _ _ _ fun m0 _ => realStep_outer_pure ?_
          have hmk : mkSetupResp (cap κ) κ (mkWord (rMain, rMask))
              (List.ofFn fun j : Fin (4 * κ) => mkWord (m0 j)) es =
              mkResp ys (fun j t =>
                (m0 j).2 t ^^ (ofList (cap κ) (es.getD t.val []) ⬝ᵥ (m0 j).1)) := by
            simp only [mkSetupResp, mkResp, hys]
            exact congrArg₂ SetupResp.mk
              (congrArg List.ofFn (funext fun t => checkVal_mkWord (rMain, rMask) t _))
              (congrArg List.ofFn (funext fun t => congrArg List.ofFn (funext fun j =>
                List.getD_ofFn _ j [] ▸ checkVal_mkWord (m0 j) t _)))
          by_cases h1 : (1 : Fin 2) ∈ C <;>
            simp [hComHybrid0, h0, hsr, hlen, h1, hchalEq, hmk, sS', StateT.run]
        · rw [sendSetupResponse_m0_dis es ys hsr rMain rMask hys, PMF.map_bind]
          refine Probability.PMF.bind_congr_on_support _ _ _ fun cols _ => ?_
          rw [PMF.map_comp, hrMaskEq cols]
          simp only [sS', hcsT]
          rfl
      · rw [hideal] at hy
        supp_cases hy with ⟨ys, cols, hcols, rfl⟩
        exact hI.of_sendSetupResponse hcsT hlen hchalEq hcols
    · refine stepHC_outer_noop (.setupResp none) hI ?_ fun _ optS hcsI _ => ?_
      · simp only [simOuter, h0, hsr, ↓reduceIte]
        rw [show (sS.committerSetup && (if (1 : Fin 2) ∈ C then true else sS.chalEs == some es) &&
            (es.length == κ)) = false from Bool.eq_false_iff.mpr hcond]
        simp [ProbOracleComp.runWith_pure]
      · dsimp only [hComHybrid0, realStateHC, StateT.run]
        simp only [h0, hsr, Option.map_none, ↓reduceIte]
        cases hopt : optS with
        | none => rfl
        | some p =>
          have hcond' : (authOk && (es.length == κ)) = false := by
            simpa [hcsI.mpr (by simp [hopt])] using Bool.eq_false_iff.mpr hcond
          by_cases h1 : (1 : Fin 2) ∈ C
          · simp [h1, show (es.length == κ) = false by simpa [authOk, h1] using hcond']
          · cases hch : sS.chalEs with
            | none => simp [h1]
            | some es' =>
              have hbe : ((es == es') && (es.length == κ)) = false := by
                by_cases h : es = es' <;> simp_all [authOk]
              simp [h1, hbe]

private theorem stepHC_sendOpen {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (ids : List ℕ) {sS : HComSimState (cap κ) κ} {sF : HComState}
    (hI : InvHC (cap κ) κ C sS sF) :
    StepHC cap κ C (.inr (.inr (.outer (.sendOpen ids)))) sS sF := by
  cases hso : sS.sentOpen ids with
  | some msg =>
    exact stepHC_outer_noop (.openMsg (some msg)) hI
      (by simp [simOuter, h0, hso, ProbOracleComp.runWith_pure])
      fun _ _ _ _ => by simp [hComHybrid0, realStateHC, h0, hso, StateT.run]
  | none =>
    by_cases hg : (!sS.committerSetup || !ids.all fun id => (sS.sentD id).isSome) = true
    · refine stepHC_outer_noop (.openMsg none) hI
        (by simp [simOuter, h0, hso, hg, ProbOracleComp.runWith_pure]) fun _ optS hcsI _ => ?_
      dsimp only [hComHybrid0, realStateHC, StateT.run]
      simp only [h0, hso, ↓reduceIte]
      cases hopt : optS with
      | none => cases sF.opened ids <;> rfl
      | some _ =>
        have hallF : ids.all (fun id => (sS.sentD id).isSome) = false := by
          simpa [hcsI.mpr (by simp [hopt])] using hg
        cases sF.opened ids <;> simp [hallF]
    · have hgf : (!sS.committerSetup || !ids.all fun id => (sS.sentD id).isSome) = false :=
        Bool.eq_false_iff.mpr hg
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hgf
      obtain ⟨hcsT, hallD⟩ := hgf
      cases hop : sF.opened ids with
      | none =>
        refine stepHC_outer_noop (.openMsg none) hI ?_ fun _ optS _ _ => ?_
        · simp only [simOuter, h0, hso, hcsT, hallD, Bool.not_true, Bool.or_self,
            Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_bind, runWith_qIdeal_backdoor,
            HComState.stepBackdoor, hop, PMF.pure_bind]
          cases sF.aborted <;> simp [ProbOracleComp.runWith_pure]
        · simp only [hComHybrid0, realStateHC, h0, hso, hop, ↓reduceIte, StateT.run]
          cases optS <;> rfl
      | some v =>
        have hids_sd : ∀ id ∈ ids, (sS.sentD id).isSome = true := List.all_eq_true.mp hallD
        have hids_lt : ∀ id ∈ ids, id < cap κ := fun id hid => (hI.sentD_imp id (hids_sd id hid)).1
        have hvEq : v = xorBits sF.bits ids := (hI.opened_eq ids v hop).2
        let a := linVec (cap κ) ids
        let sS' (tag : BitString (4 * κ)) : HComSimState (cap κ) κ :=
          { sS with
            sentOpen := Function.update sS.sentOpen ids (some (v, List.ofFn tag))
            openEqs := updateOpenEqs a v sS.delQ sS.openEqs tag }
        have hideal : idealStep cap κ C (.inr (.inr (.outer (.sendOpen ids)))) (sS, sF) =
            (Probability.PMF.pi (simOpenBitLaw ids v sS.sentD sS.delQ sS.openEqs)).map fun tag =>
              (.inr (.inl (.openMsg (some (v, List.ofFn tag)))), (sS' tag, sF)) := by
          rw [idealStep_outer]
          simp only [simOuter, h0, hso, hcsT, hallD, Bool.not_true, Bool.or_self,
            Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_bind, runWith_qIdeal_backdoor,
            HComState.stepBackdoor, hop, PMF.pure_bind, ProbOracleComp.runWith_sample,
            eval_simOpenTagLoop, ProbOracleComp.runWith_pure, PMF.map_bind, PMF.bind_map,
            PMF.pure_map, Function.comp_def]
          rw [PMF.map]
          refine Probability.PMF.bind_congr_on_support _ _ _ fun tag _ => ?_
          simp [sS', a, hcsT]
        refine ⟨?_, fun y hy => ?_⟩
        · rw [hideal, PMF.bind_map]
          dsimp only [kernelHC]
          simp only [hcsT, ↓reduceIte, sS', pmf_norm]
          pmf_hoist (if (1 : Fin 2) ∉ C ∧ sS.verifierSetup = true then
              (PMF.uniformOfFintype (BitString (4 * κ))).map some else PMF.pure none)
          refine Probability.PMF.bind_congr_on_support _ _ _ fun optΔ _ => ?_
          pmf_hoist (PMF.uniformOfFinset (affSet (sentDSet (cap κ) sS.sentD)
            (rMainKnown (cap κ) sS.sentD sF.bits)) (affSet_nonempty _ _))
          refine Probability.PMF.bind_congr_on_support _ _ _ fun rMain hrM => ?_
          have ha_rMain : a ⬝ᵥ rMain = (xorBits sS.sentD ids ^^ v) := by
            have h1 := dotProduct_openEq_rMain ((PMF.mem_support_uniformOfFinset_iff _ _).mp hrM)
              (e := { vec := a, idealVal := v, tagBit := false })
              (fun i hi => by
                by_contra hnot
                simp [a, linVec_apply_of_notMem (fun hmem => hnot (hids_sd i.val hmem))] at hi)
              (by rw [linVec_dotProduct_eq_xorBits sF.bits hids_lt, hvEq])
            rwa [linVec_dotProduct_eq_xorBits sS.sentD hids_lt] at h1
          pmf_hoist (rMaskLaw (cap κ) κ sS.setupResp rMain)
          refine Probability.PMF.bind_congr_on_support _ _ _ fun rMask _ => ?_
          trans (((Probability.PMF.pi (m0SessLaw sS rMain rMask)).map fun m0 =>
              ((fun j => a ⬝ᵥ (m0 j).1), m0)).map
            fun p => (.inr (.inl (.openMsg (some (v, List.ofFn p.1)))),
              realStateHC C (sS' p.1) sF (some ((rMain, rMask), p.2)) optΔ))
          · rw [PMF.map_comp, PMF.map]
            refine Probability.PMF.bind_congr_on_support _ _ _ fun m0 _ => realStep_outer_pure ?_
            have htag : mkOpenTag κ (List.ofFn fun j : Fin (4 * κ) => mkWord (m0 j)) ids =
                List.ofFn (fun j : Fin (4 * κ) => a ⬝ᵥ (m0 j).1) :=
              congrArg List.ofFn (funext fun j => by
                rw [List.getD_ofFn]; exact xorList_mkWord (m0 j) hids_lt)
            simp [hComHybrid0, h0, hso, hop, hallD, htag, sS', StateT.run]
          · rw [sendOpen_m0_dis ids v hI.openEqs_ne rMain rMask ha_rMain, PMF.map_bind]
            refine Probability.PMF.bind_congr_on_support _ _ _ fun tag _ => ?_
            rw [PMF.map_comp]
            rfl
        · rw [hideal, PMF.mem_support_map_iff] at hy
          obtain ⟨tag, htag, rfl⟩ := hy
          exact hI.of_sendOpen hcsT hop hids_sd htag

private theorem stepHC_sub_deliver_corruptVerifier {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) (sid : ℕ)
    {sS : HComSimState (cap κ) κ} {sF : HComState} (hI : InvHC (cap κ) κ C sS sF) :
    StepHC cap κ C (.inr (.inr (.sub sid (.inr .deliver)))) sS sF := by
  have hack (st : FixedLenOTState) :
      (routedPure C fotFixedLenInput fotFixedLenBackdoor (.inr .deliver) st).1 = .inr .ack := by
    simp only [routedPure_inr, fotFixedLenBackdoor]
    split_ifs <;> rfl
  by_cases hact : sid < 4 * κ ∧ sS.committerSetup = true ∧ (sS.sub sid).ot.delivered = false ∧
      (sS.sub sid).ot.aborted = false ∧ (sS.sub sid).ot.receiverChoice.isSome = true
  · obtain ⟨hsid, hcsT, hnd, hna, hrcS⟩ := hact
    obtain ⟨δ, hrc⟩ := Option.isSome_iff_exists.mp hrcS
    let j₀ : Fin (4 * κ) := ⟨sid, hsid⟩
    have hdelNone : sS.delQ j₀ = none := ((hI.delQ_iff j₀).2 h1).1.mpr hnd
    have hneQ := hI.linSol_qEqs_nonempty ⟨sid, hsid⟩ δ
    let qMaskLaw (qMain : BitString (cap κ)) : PMF (BitString κ) :=
      match sS.setupResp with
      | some (es, resp) => PMF.pure fun t : Fin κ =>
          (resp.tags.getD t.val []).getD sid false ^^
            (ofList (cap κ) (es.getD t.val []) ⬝ᵥ qMain) ^^ (δ && resp.ys.getD t.val false)
      | none => PMF.uniformOfFintype (BitString κ)
    let sS' (qMain : BitString (cap κ)) (qMask : BitString κ) : HComSimState (cap κ) κ :=
      { sS with
        sub := Function.update sS.sub sid { sS.sub sid with ot := { (sS.sub sid).ot with
          senderMsgs := some ⟨mkWord (qMain, qMask), mkWord (qMain, qMask)⟩, delivered := true } }
        delQ := Function.update sS.delQ j₀ (some { choice := δ, main := qMain, mask := qMask }) }
    have hideal : idealStep cap κ C (.inr (.inr (.sub sid (.inr .deliver)))) (sS, sF) =
        (PMF.uniformOfFinset _ hneQ).bind fun qMain =>
          (qMaskLaw qMain).map fun qMask => (.inr (.inr (.inr .ack)), (sS' qMain qMask, sF)) := by
      rw [idealStep_inr]
      simp only [hComSim0, h0, h1, not_false_eq_true, decide_true, Bool.and_self, ↓reduceIte,
        ProbOracleComp.runWith_map, ProbOracleComp.runWith_sample, simSubCorruptVerifier, hsid,
        hcsT, hnd, hna, hrc, Bool.not_false, ↓reduceDIte,
        (gf2ConsistentBitString_eq_true_iff _ _).mpr hneQ, ProbComp.eval_bind,
        ProbComp.eval_sampleFinset, PMF.map_bind, PMF.map_comp, Function.comp_def]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun qMain _ => ?_
      cases hsr : sS.setupResp with
      | some p => simp [qMaskLaw, hsr, sS', j₀, mkWord, ProbComp.eval_pure, hrc, hna, hcsT]
      | none =>
        simp only [qMaskLaw, hsr, ProbComp.eval_bind, ProbComp.eval_map, eval_uniformBits,
          uniformList, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun qMask _ => by
          simp [sS', j₀, mkWord, ofList_ofFn, ProbComp.eval_pure, hrc, hna, hcsT, hsr]
    refine ⟨?_, fun y hy => ?_⟩
    · rw [hideal, PMF.bind_bind]
      dsimp only [kernelHC]
      simp only [h1, not_true_eq_false, false_and, ↓reduceIte, hcsT, sS', pmf_norm]
      pmf_hoist (PMF.uniformOfFinset (affSet (sentDSet (cap κ) sS.sentD)
        (rMainKnown (cap κ) sS.sentD sF.bits)) (affSet_nonempty _ _))
      refine Probability.PMF.bind_congr_on_support _ _ _ fun rMain hrM => ?_
      pmf_hoist (rMaskLaw (cap κ) κ sS.setupResp rMain)
      refine Probability.PMF.bind_congr_on_support _ _ _ fun rMask hrK => ?_
      rw [← Probability.PMF.pi_bind_update (m0SessLaw sS rMain rMask) j₀, PMF.bind_bind]
      trans (((m0SessLaw sS rMain rMask j₀).map fun p =>
          ((p.1 + if δ then rMain else 0, p.2 + if δ then rMask else 0), p)).bind
        fun ⟨⟨qMain, qMask⟩, p⟩ =>
          (Probability.PMF.pi
              (Function.update (m0SessLaw sS rMain rMask) j₀ (PMF.pure p))).map fun m0 =>
            (.inr (.inr (.inr .ack)),
              realStateHC C (sS' qMain qMask) sF (some ((rMain, rMask), m0)) none))
      · rw [PMF.bind_map]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun p _ => ?_
        dsimp only [Function.comp_def]
        rw [PMF.map]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun m0 _ =>
          realStep_sub_eq (hack _) fun sid' => ?_
        rcases eq_or_ne sid' sid with rfl | heq
        · simp [routedPure_inr, fotFixedLenBackdoor, sS', hsid, h1, hrc, hna]
        · simp [Function.update_of_ne heq, sS']
      · rw [deliver_j0_shift hdelNone δ rMain rMask hrK (hI.openEqs_ne j₀) hneQ
            (hI.openEqs_shift j₀ δ ((PMF.mem_support_uniformOfFinset_iff _ _).mp hrM)),
          PMF.bind_bind]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun qMain _ => ?_
        rw [PMF.bind_map]
        refine Probability.PMF.bind_congr_on_support _ _ _ fun qMask _ =>
          congrArg (PMF.map _) (congrArg Probability.PMF.pi (funext fun j => by
            rcases eq_or_ne j j₀ with rfl | hj
            · simp [m0SessLaw, m0MainLaw, m0MaskLaw]
            · simp [Function.update_of_ne hj, m0SessLaw, m0MainLaw, m0MaskLaw]))
    · rw [hideal] at hy
      supp_cases hy with ⟨qMain, hqM, qMask, hqK, rfl⟩
      exact hI.of_deliver_corruptVerifier h1 hsid hcsT hnd hna hrc
        ((PMF.mem_support_uniformOfFinset_iff _ _).mp hqM) fun es resp hsr => by
          dsimp only [qMaskLaw] at hqK
          rwa [hsr, PMF.mem_support_pure_iff] at hqK
  · refine stepHC_pure (.inr (.inr (.inr .ack))) ?_ (fun optΔ optS hcsI _ _ => ?_) hI
    · rw [idealStep_inr]
      by_cases hsid : sid < 4 * κ
      · cases hcs : sS.committerSetup <;> cases hnd : (sS.sub sid).ot.delivered <;>
          cases hna : (sS.sub sid).ot.aborted <;> cases hrc : (sS.sub sid).ot.receiverChoice <;>
          simp_all [hComSim0, simSubCorruptVerifier, ProbOracleComp.runWith_pure]
      · simp [hComSim0, h0, h1, simSubCorruptVerifier, hsid, ProbOracleComp.runWith_pure]
    · refine realStep_sub_eq (hack _) fun sid' => ?_
      rcases eq_or_ne sid sid' with rfl | heq
      · by_cases hsid : sid < 4 * κ
        · simp only [routedPure_inr, fotFixedLenBackdoor, hsid, ↓reduceDIte, h1,
            Option.isSome_map, Function.update_self]
          cases hopt : optS <;> cases hcs : sS.committerSetup <;>
            cases hnd : (sS.sub sid).ot.delivered <;> cases hna : (sS.sub sid).ot.aborted <;>
            cases hrc : (sS.sub sid).ot.receiverChoice <;> simp_all
        · simp [routedPure_inr, fotFixedLenBackdoor, hsid,
            (hI.sub_ge_none sid (Nat.le_of_not_lt hsid)).1]
      · simp [Function.update_of_ne heq.symm]

/-! ### Remaining exact steps (`party0`, `sub`, honest-verifier outer steps, `party1`) -/

private theorem stepHC_party0 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (x : HComInput) {sS : HComSimState (cap κ) κ} {sF : HComState}
    (hI : InvHC (cap κ) κ C sS sF) : StepHC cap κ C (.inl (0, x)) sS sF := by
  cases x with
  | queryCommit _ | queryOpen _ =>
    refine stepHC_pure none ?_ (fun _ _ _ _ _ => realStep_inl_pure h0
      (by simp [hComHybrid0, StateT.run])) hI
    rw [idealStep_inl_of_notMem cap κ h0]
    simp [HComState.stepInput, HComState.stepSender]
  | commit id b =>
    by_cases hc : (id < cap κ && (sF.bits id).isNone) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hc
      rcases hc with ⟨hid, hbn⟩
      let sF' : HComState := { sF with bits := Function.update sF.bits id (some b) }
      have hsdNone : sS.sentD id = none := by
        cases h : sS.sentD id with
        | none => rfl
        | some _ =>
          have := (hI.sentD_imp id (by simp [h])).2
          simp [hbn] at this
      have haff : affSet (sentDSet (cap κ) sS.sentD) (rMainKnown (cap κ) sS.sentD sF'.bits) =
          affSet (sentDSet (cap κ) sS.sentD) (rMainKnown (cap κ) sS.sentD sF.bits) := by
        ext rM
        simp only [mem_affSet_iff, sentDSet, Finset.mem_filter, Finset.mem_univ, true_and]
        refine forall_congr' fun i => forall_congr' fun hi => ?_
        have hne : i.val ≠ id := fun e => by simp [e, hsdNone] at hi
        simp [rMainKnown, sF', Function.update_of_ne hne]
      refine stepHC_pure (sF' := sF') none ?_ (fun _ _ _ _ _ => realStep_inl_pure h0
          (by simp [hComHybrid0, h0, hid, hbn, sF', StateT.run]))
        (hI.of_commit hid hbn b) (haff := haff)
      rw [idealStep_inl_of_notMem cap κ h0]
      simp [HComState.stepInput, HComState.stepSender, hI.cap_eq, hid, hbn, sF']
    · refine stepHC_pure none ?_ (fun _ _ _ _ _ => realStep_inl_pure h0
        (by simp [hComHybrid0, Bool.eq_false_iff.mpr hc, StateT.run])) hI
      rw [idealStep_inl_of_notMem cap κ h0]
      simp [HComState.stepInput, HComState.stepSender, hI.cap_eq, Bool.eq_false_iff.mpr hc]
  | openLin ids =>
    by_cases hc : ids.all (fun id => (sF.bits id).isSome) = true
    · let sF' : HComState :=
        { sF with opened := Function.update sF.opened ids (some (xorBits sF.bits ids)) }
      refine stepHC_pure (sF' := sF') none ?_ (fun _ _ _ _ _ => realStep_inl_pure h0
          (by simp [hComHybrid0, h0, hc, sF', StateT.run]))
        (hI.of_openLin hc)
      rw [idealStep_inl_of_notMem cap κ h0]
      simp [HComState.stepInput, HComState.stepSender, HComState.allCommitted, hc, sF']
    · refine stepHC_pure none ?_ (fun _ _ _ _ _ => realStep_inl_pure h0
        (by simp [hComHybrid0, Bool.eq_false_iff.mpr hc, StateT.run])) hI
      rw [idealStep_inl_of_notMem cap κ h0]
      simp [HComState.stepInput, HComState.stepSender, HComState.allCommitted,
        Bool.eq_false_iff.mpr hc]

private theorem stepHC_sub_other {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (sid : ℕ) (rq : RoutedNetQ 2 (OTInput (List Bool)) OTBackdoor)
    (hnot : ¬((1 : Fin 2) ∈ C ∧ rq = .inr .deliver))
    {sS : HComSimState (cap κ) κ} {sF : HComState} (hI : InvHC (cap κ) κ C sS sF) :
    StepHC cap κ C (.inr (.inr (.sub sid rq))) sS sF := by
  let p := routedPure C fotFixedLenInput fotFixedLenBackdoor rq (sS.sub sid)
  let sS' : HComSimState (cap κ) κ := { sS with sub := Function.update sS.sub sid p.2 }
  refine stepHC_pure (sS' := sS') (.inr (.inr p.1)) ?_ (fun optΔ optS hcsI hΔI hsupp => ?_)
    (hI.of_sub_step h0 sid rq hnot)
  · rw [idealStep_inr]
    by_cases h1 : (1 : Fin 2) ∈ C
    · simp only [hComSim0, h0, h1, not_false_eq_true, decide_true, Bool.and_self, ↓reduceIte,
        ProbOracleComp.runWith_map, ProbOracleComp.runWith_sample]
      rcases rq with ⟨i, x⟩ | bq
      · fin_cases i
        · simp [simSubCorruptVerifier, p, routedPure_inl, h0, sS', ProbComp.eval_pure,
            Function.update_eq_self]
        · simp [simSubCorruptVerifier, p, routedPure_inl, h1, sS', ProbComp.eval_pure]
      · cases bq with
        | query =>
          simp [simSubCorruptVerifier, p, routedPure_inr, fotFixedLenBackdoor, sS',
            ProbComp.eval_pure, Function.update_eq_self]
        | abort => simp [simSubCorruptVerifier, p, routedPure_inr, sS', ProbComp.eval_pure]
        | deliver => exact (hnot ⟨h1, rfl⟩).elim
    · simp [hComSim0, h0, h1, ProbOracleComp.runWith_pure, p, sS']
  · by_cases hlt : sid < 4 * κ
    · let j : Fin (4 * κ) := ⟨sid, hlt⟩
      have hopt_isSome : optS.isSome = (sS.sub sid).ot.senderMsgs.isSome := by
        rw [hI.sub_sm j]
        exact Bool.eq_iff_iff.mpr hcsI.symm
      have hpair :
          let pR := routedPure C fotFixedLenInput fotFixedLenBackdoor rq
            ((realStateHC C sS sF optS optΔ).2 sid)
          pR.1 = p.1 ∧ pR.2 = (realStateHC C sS' sF optS optΔ).2 sid := by
        dsimp only [realStateHC]
        simp only [hlt, ↓reduceDIte, sS', Function.update_self]
        dsimp only [p]
        rcases rq with ⟨i, x⟩ | bq
        · simp only [routedPure_inl]
          by_cases hi : i ∈ C
          · have hi1 : i = 1 := by fin_cases i <;> simp_all
            have h1C : (1 : Fin 2) ∈ C := hi1 ▸ hi
            subst hi1
            simp only [hi, ↓reduceIte, fotFixedLenInput, show (1 : Fin 2) ≠ 0 by decide]
            cases x with
            | send _ => simp
            | choose b => cases hrc : (sS.sub sid).ot.receiverChoice <;> simp [hrc]
            | query =>
              refine ⟨?_, by simp⟩
              simp only [OTState.receiverOutput]
              cases hab : (sS.sub sid).ot.aborted <;> cases hdel : (sS.sub sid).ot.delivered
              · simp
              · obtain ⟨entry, hent⟩ := Option.ne_none_iff_exists'.mp fun hn => by
                  simpa [j, hdel] using ((hI.delQ_iff j).2 h1C).1.mp hn
                obtain ⟨_, hrcE, hsmE⟩ := ((hI.delQ_iff j).2 h1C).2 entry hent
                obtain ⟨⟨rp, m0⟩, rfl⟩ := Option.isSome_iff_exists.mp
                  (hcsI.mp (hI.sub_del_imp j hdel).1)
                have hm0J := (hsupp rp m0 rfl).2.2 j
                simp only [m0SessLaw, m0MainLaw, m0MaskLaw, hent, PMF.pure_bind, PMF.pure_map,
                  PMF.mem_support_pure_iff] at hm0J
                dsimp only [j] at hrcE hsmE hm0J
                simp only [hrcE, hsmE, Option.map_some, OTMessages.select, hm0J]
                cases entry.choice
                · simp
                · simp [listXor_mkWord_pair, BitString.add_cancel_right]
              · simp
              · simp
          · simp [hi]
        · simp only [routedPure_inr]
          have hΔs (h1 : (1 : Fin 2) ∉ C) : optΔ.isSome = sS.verifierSetup :=
            Bool.eq_iff_iff.mpr (by simpa [h1] using hΔI.symm)
          cases bq with
          | query =>
            refine ⟨?_, rfl⟩
            simp only [fotFixedLenBackdoor, OTState.status, Option.isSome_map, hopt_isSome]
            by_cases h1 : (1 : Fin 2) ∈ C
            · simp [h1]
            · have hrc := hI.honVer_rc h1 j
              cases hvs : sS.verifierSetup <;> simp [h1, hrc, hΔs h1, hvs, j]
          | abort =>
            cases hdel : (sS.sub sid).ot.delivered <;> simp [fotFixedLenBackdoor, hdel]
          | deliver =>
            have h1not : (1 : Fin 2) ∉ C := fun h1 => hnot ⟨h1, rfl⟩
            have hrc := hI.honVer_rc h1not j
            dsimp only [j] at hrc
            simp only [fotFixedLenBackdoor, h1not, ↓reduceIte, Option.isSome_map, hopt_isSome,
              hrc, hΔs h1not]
            cases hvs : sS.verifierSetup <;> cases hsm : (sS.sub sid).ot.senderMsgs.isSome <;>
              cases hab : (sS.sub sid).ot.aborted <;> simp [hab]
      refine realStep_sub_eq hpair.1 fun sid' => ?_
      rcases eq_or_ne sid' sid with rfl | heq
      · simpa only [realStateHC, Function.update_self] using hpair.2
      · simp [Function.update_of_ne heq, sS']
    · refine realStep_sub_eq (by simp [hlt, p]) fun sid' => ?_
      rcases eq_or_ne sid' sid with rfl | heq
      · simp [hlt, p, sS']
      · simp [Function.update_of_ne heq, sS']

private theorem pollFixedLenSubState_realStateHC {c κ : ℕ} {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) {sS : HComSimState c κ} {sF : HComState}
    (hI : InvHC c κ C sS sF) (hvsT : sS.verifierSetup = true)
    {optS : Option ((BitString c × BitString κ) × (Fin (4 * κ) → BitString c × BitString κ))}
    {optΔ : Option (BitString (4 * κ))}
    (hcsI : sS.committerSetup = true ↔ optS.isSome = true)
    (hΔI : sS.verifierSetup = true ↔ optΔ.isSome = true) :
    (pollFixedLenSubState sS.sub (4 * κ) = .aborted →
      pollFixedLenSubState (realStateHC C sS sF optS optΔ).2 (4 * κ) = .aborted) ∧
    (pollFixedLenSubState sS.sub (4 * κ) = .pending →
      pollFixedLenSubState (realStateHC C sS sF optS optΔ).2 (4 * κ) = .pending) ∧
    (∀ qs, pollFixedLenSubState sS.sub (4 * κ) = .ready qs →
      pollFixedLenSubState (realStateHC C sS sF optS optΔ).2 (4 * κ) =
        .ready (realReadyQs c κ optS optΔ) ∧
      (0 < κ → sS.committerSetup = true) ∧
      ∀ j : Fin (4 * κ),
        (sS.sub j.val).ot.delivered = true ∧ (sS.sub j.val).ot.aborted = false) := by
  have hrel := pollFixedLenSubState_rel (sub₁ := sS.sub)
    (sub₂ := (realStateHC C sS sF optS optΔ).2) (k := 4 * κ) (qsR := realReadyQs c κ optS optΔ)
    (fun i hi => by simp [realStateHC, hi]) (fun i hi => by simp [realStateHC, hi])
    (fun hall => ⟨_, pollFixedLenSubState_eq_ready (qs := fun i =>
        if h : i < 4 * κ then simSelectOT sS.sub ⟨i, h⟩ false else []) fun i hi => by
      obtain ⟨hno, hdel⟩ := hall i hi
      obtain ⟨hcsT, _⟩ := hI.sub_del_imp ⟨i, hi⟩ hdel
      obtain ⟨msgs, hm⟩ := Option.isSome_iff_exists.mp (hI.sub_sm ⟨i, hi⟩ ▸ hcsT)
      simp [OTState.receiverOutput, hno, hdel, hm, hI.honVer_rc h1 ⟨i, hi⟩, hvsT, simSelectOT, hi]⟩)
    (fun hall => by
      by_cases hκ0 : κ = 0
      · subst hκ0; cases optS <;> cases optΔ <;> simp [pollFixedLenSubState, realReadyQs]
      · have hcsPos : sS.committerSetup = true :=
          (hI.sub_del_imp ⟨0, by omega⟩ (hall 0 (by omega)).2).1
        obtain ⟨⟨rp, m0⟩, rfl⟩ := Option.isSome_iff_exists.mp (hcsI.mp hcsPos)
        obtain ⟨Δ, rfl⟩ := Option.isSome_iff_exists.mp (hΔI.mp hvsT)
        refine (pollFixedLenSubState_eq_ready (qs := fun i =>
            if h : i < 4 * κ then
              if Δ ⟨i, h⟩ then listXor (c + κ) [mkWord (m0 ⟨i, h⟩), mkWord rp]
              else mkWord (m0 ⟨i, h⟩)
            else []) fun i hi => by
          simp [OTState.receiverOutput, realStateHC, hi, h1, (hall i hi).1, (hall i hi).2,
            OTMessages.select]).trans
          (congrArg StringOTPollResult.ready
            (congrArg List.ofFn (funext fun j => by simp [j.isLt]))))
  exact ⟨hrel.1, hrel.2.1, fun qs hq =>
    let ⟨hr, hall⟩ := hrel.2.2 qs hq
    ⟨hr, fun hpos => (hI.sub_del_imp ⟨0, by omega⟩ (hall 0 (by omega)).1).1,
      fun j => hall j.val j.isLt⟩⟩

private theorem stepHC_honVer_startVerifierSetup {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) {sS : HComSimState (cap κ) κ} {sF : HComState}
    (hI : InvHC (cap κ) κ C sS sF) :
    StepHC cap κ C (.inr (.inr (.outer .startVerifierSetup))) sS sF := by
  by_cases hvs : sS.verifierSetup = true
  · exact stepHC_outer_noop .ack hI (by simp [simOuter, h1, hvs, ProbOracleComp.runWith_pure])
      fun optΔ _ _ hΔI => by
        simp [hComHybrid0, realStateHC, h1, hΔI.mp ⟨h1, hvs⟩, StateT.run]
  · have hvsF : sS.verifierSetup = false := Bool.eq_false_iff.mpr hvs
    have hchalNone : sS.chalEs = none := by
      cases h : sS.chalEs with
      | none => rfl
      | some es => exact absurd (hI.honVer_chal h1 es h).2.1 hvs
    let sub' := fun sid =>
      if sid < 4 * κ && (sS.sub sid).ot.receiverChoice.isNone then
        { sS.sub sid with ot := { (sS.sub sid).ot with receiverChoice := some false } }
      else sS.sub sid
    let sS' : HComSimState (cap κ) κ := { sS with verifierSetup := true, sub := sub' }
    have hrcNone (j : Fin (4 * κ)) : (sS.sub j.val).ot.receiverChoice = none := by
      simpa [hvsF] using hI.honVer_rc h1 j
    have hI' : InvHC (cap κ) κ C sS' sF :=
      { hI with
        msgLen_eq := fun sid => by dsimp only [sS', sub']; split_ifs <;> exact hI.msgLen_eq sid
        sub_ge_none := fun sid hge => by
          simpa [sS', sub', show ¬ (sid < 4 * κ) by omega] using hI.sub_ge_none sid hge
        sub_sm := fun j => by simpa [sS', sub', j.isLt, hrcNone j] using hI.sub_sm j
        sub_not_both := fun j => by simpa [sS', sub', j.isLt, hrcNone j] using hI.sub_not_both j
        sub_del_imp := fun j hd => by
          simp only [sS', sub', j.isLt, hrcNone j, Option.isNone_none, decide_true, Bool.and_self,
            ↓reduceIte] at hd ⊢
          exact ⟨(hI.sub_del_imp j hd).1, by simp⟩
        delQ_iff := fun j => ⟨(hI.delQ_iff j).1, fun h1' => absurd h1' h1⟩
        honVer_rc := fun _ j => by simp [sS', sub', j.isLt, hrcNone j]
        honVer_chal := fun _ es hch => by simp [sS', hchalNone] at hch
        honVer_sp := fun _ hsp => ⟨rfl, (hI.honVer_sp h1 hsp).2⟩ }
    refine ⟨?_, fun y hy => ?_⟩
    · rw [idealStep_outer]
      simp only [simOuter, h1, hvsF, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_bind]
      dsimp only [kernelHC]
      simp only [h1, not_false_eq_true, hvsF, Bool.false_eq_true, and_false, and_true, ↓reduceIte,
        PMF.pure_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
      conv_rhs =>
        arg 2
        ext Δ
        rw [PMF.map]
      conv_rhs => rw [PMF.bind_comm]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun optS _ => ?_
      rw [realStep_outer]
      dsimp only [hComHybrid0, realStateHC, hComOTCount, hComOTLen, StateT.run]
      simp only [h1, decide_false, Option.map_none, Option.isSome_none, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte, closeEval_runFrom_liftDynParty_sample_bind,
        eval_uniformBits, uniformList, pmf_norm]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun Δ _ => ?_
      rw [liftDynParty_bind]
      erw [Machine.runFrom_bind, runFrom_eagerFixed_chooseLoop h1, pure_bind,
        liftDynParty_pure, Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
      refine congrArg PMF.pure (Prod.ext rfl (Prod.ext (by simp [hchalNone])
        (funext fun sid => ?_)))
      by_cases hlt : sid < 4 * κ
      · simp [chooseFixedLenSubState, hlt, List.getD_eq_getElem?_getD, hrcNone ⟨sid, hlt⟩]
      · simp [chooseFixedLenSubState, hlt]
    · rcases y with ⟨r', sS1, sF1⟩
      rw [idealStep_outer] at hy
      simp only [simOuter, h1, hvsF, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
        ProbOracleComp.runWith_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hy
      rcases Prod.mk.inj hy with ⟨_, hs⟩
      rcases Prod.mk.inj hs with ⟨rfl, rfl⟩
      exact hI'

private theorem stepHC_honVer_sendSetupChallenge {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) {sS : HComSimState (cap κ) κ} {sF : HComState}
    (hI : InvHC (cap κ) κ C sS sF) :
    StepHC cap κ C (.inr (.inr (.outer .sendSetupChallenge))) sS sF := by
  cases hchal : sS.chalEs with
  | some es =>
    exact stepHC_outer_noop (.challenge (some es)) hI
      (by simp [simOuter, h1, hchal, ProbOracleComp.runWith_pure])
      fun _ _ _ _ => by simp [hComHybrid0, realStateHC, h1, hchal, StateT.run]
  | none =>
    by_cases hg : (sS.aborted || !sS.verifierSetup) = true
    · exact stepHC_outer_noop (.challenge none) hI
        (by simp [simOuter, h1, hchal, hg, ProbOracleComp.runWith_pure])
        fun optΔ _ _ hΔI => by
          cases hab : sS.aborted <;> cases hvs : sS.verifierSetup <;> cases hΔ : optΔ <;>
            simp_all [hComHybrid0, realStateHC, StateT.run]
    · obtain ⟨habF, hvsT⟩ : sS.aborted = false ∧ sS.verifierSetup = true := by
        simpa [Bool.or_eq_false_iff] using Bool.eq_false_iff.mpr hg
      have hpollReal (optΔ optS) (hΔs : optΔ.isSome = true) :
          let st := realStateHC C sS sF optS optΔ
          realStep cap κ C (.inr (.inr (.outer .sendSetupChallenge))) st =
            (Machine.closeEval ((eagerFixedLenRouter (hComOTLen cap κ) C).runFrom
              (liftDynParty (match pollFixedLenSubState st.2 (4 * κ) with
                | .ready qs => do
                    let es ← ProbOracleComp.sample (OracleComp.replicate κ (uniformBits (cap κ)))
                    pure (.challenge (some es),
                      { st.1 with receiver := { st.1.receiver with chal := some (qs, es) } })
                | .aborted => pure (.challenge none,
                    { st.1 with receiver := { st.1.receiver with aborted := true } })
                | .pending => pure (.challenge none, st.1)))
              st.2)).map fun ((r, sH'), sub') => (.inr (.inl r), (sH', sub')) := by
        intro st
        rw [realStep_outer]
        dsimp only [st, hComHybrid0, realStateHC, hComOTCount, hComOTLen, StateT.run]
        simp only [h1, hchal, habF, Option.map_none, Option.isNone_map,
          Option.isNone_eq_false_iff.mpr hΔs, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
          liftDynParty_bind]
        erw [Machine.runFrom_bind, runFrom_eagerFixed_pollLoop h1, pure_bind]
        rfl
      cases hpoll : pollFixedLenSubState sS.sub (4 * κ) with
      | aborted =>
        refine stepHC_pure (sS' := { sS with aborted := true }) (sF' := { sF with aborted := true })
          (.inr (.inl (.challenge none)))
          (by rw [idealStep_outer]; simp [simOuter, h1, hchal, habF, hvsT, hpoll,
            runWith_qIdeal_backdoor, HComState.stepBackdoor])
          (fun optΔ optS hcsI hΔI _ => by
            rw [hpollReal optΔ optS (hΔI.mp ⟨h1, hvsT⟩),
              (pollFixedLenSubState_realStateHC h1 hI hvsT hcsI (by simpa [h1] using hΔI)).1 hpoll]
            erw [liftDynParty_pure, Machine.runFrom_pure, Machine.closeEval_pure,
              PMF.pure_map]
            simp [realStateHC, h1])
          { hI with honVer_ab := fun _ => rfl }
      | pending =>
        refine stepHC_pure (.inr (.inl (.challenge none)))
          (by rw [idealStep_outer]; simp [simOuter, h1, hchal, habF, hvsT, hpoll,
            ProbOracleComp.runWith_pure])
          (fun optΔ optS hcsI hΔI _ => by
            rw [hpollReal optΔ optS (hΔI.mp ⟨h1, hvsT⟩),
              (pollFixedLenSubState_realStateHC h1 hI hvsT hcsI
                (by simpa [h1] using hΔI)).2.1 hpoll]
            erw [liftDynParty_pure, Machine.runFrom_pure, Machine.closeEval_pure,
              PMF.pure_map])
          hI
      | ready qs =>
        have hready := ((pollFixedLenSubState_realStateHC h1 hI hvsT
            (optS := if sS.committerSetup then some ((0, 0), fun _ => (0, 0)) else none)
            (optΔ := some 0) (by cases sS.committerSetup <;> simp)
            (by simp [hvsT])).2.2 qs hpoll).2
        let mkS (esVec : Fin κ → BitString (cap κ)) : HComSimState (cap κ) κ :=
          { sS with chalEs := some (List.ofFn fun t => List.ofFn (esVec t)), extractedU := none }
        have hideal : idealStep cap κ C (.inr (.inr (.outer .sendSetupChallenge))) (sS, sF) =
            (PMF.uniformOfFintype (Fin κ → BitString (cap κ))).map fun esVec =>
              (.inr (.inl (.challenge (some (List.ofFn fun t => List.ofFn (esVec t))))),
                (mkS esVec, sF)) := by
          rw [idealStep_outer]
          simp [simOuter, h0, h1, hchal, habF, hvsT, hpoll, ProbOracleComp.runWith_sample,
            ProbComp.eval_replicate_of_uniform κ _ List.ofFn (eval_uniformBits _),
            PMF.map, Function.comp_def, mkS]
        refine ⟨?_, fun y hy => ?_⟩
        · rw [hideal, PMF.bind_map]
          refine kernelHC_bind_indep h1 hvsT (PMF.uniformOfFintype (Fin κ → BitString (cap κ)))
            mkS (fun _ _ => ⟨hvsT, rfl, rfl, rfl, rfl, rfl⟩) _ _ fun Δ optS hcsI => ?_
          rw [hpollReal (some Δ) optS rfl,
            ((pollFixedLenSubState_realStateHC h1 hI hvsT hcsI (optΔ := some Δ)
              (by simp [hvsT])).2.2 qs hpoll).1,
            closeEval_runFrom_liftDynParty_sample_bind,
            ProbComp.eval_replicate_of_uniform κ _ List.ofFn (eval_uniformBits _)]
          simp only [pmf_norm, liftDynParty_pure]
          rw [PMF.map]
          refine Probability.PMF.bind_congr_on_support _ _ _ fun esVec _ => ?_
          erw [Machine.runFrom_pure, Machine.closeEval_pure, PMF.pure_map]
          cases optS <;> simp [realStateHC, realReadyQs, h1, mkS]
        · rw [hideal, PMF.mem_support_map_iff] at hy
          obtain ⟨esVec, _, rfl⟩ := hy
          exact hI.of_honVer_sendSetupChallenge h1 hchal hvsT hready.1 hready.2 esVec

private theorem stepHC_honVer_verifySetup {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) (resp : SetupResp)
    {sS : HComSimState (cap κ) κ} {sF : HComState} (hI : InvHC (cap κ) κ C sS sF) :
    StepHC cap κ C (.inr (.inr (.outer (.verifySetup resp)))) sS sF := by
  by_cases hg : (sS.aborted || sS.setupPassed || !sS.verifierSetup) = true
  · refine stepHC_outer_noop .ack hI (by simp [simOuter, h1, hg, ProbOracleComp.runWith_pure])
      fun optΔ _ _ hΔI => ?_
    dsimp only [hComHybrid0, realStateHC, StateT.run]
    by_cases hab : (sS.aborted || sS.setupPassed) = true
    · simp [h1, hab]
    · have habf := Bool.eq_false_iff.mpr hab
      have hΔn := optΔ_eq_none_of_vs_false (by simpa [habf] using hg) hΔI
      simp [h1, habf, hΔn]
  · have hgf := Bool.eq_false_iff.mpr hg
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hgf
    rcases hgf with ⟨⟨habF, hspF⟩, hvsT⟩
    cases hchal : sS.chalEs with
    | none =>
      exact stepHC_outer_noop .ack hI
        (by simp [simOuter, h1, habF, hspF, hvsT, hchal, ProbOracleComp.runWith_pure])
        fun optΔ _ _ _ => by
          simp only [hComHybrid0, realStateHC, h1, habF, hspF, hchal, decide_false, Bool.or_self,
            Bool.false_eq_true, Option.map_none, ↓reduceIte, StateT.run]
          cases optΔ <;> rfl
    | some es =>
      by_cases hauth : (sS.setupResp.map Prod.snd == some resp) = true
      · simp only [beq_iff_eq] at hauth
        obtain ⟨⟨es', resp'⟩, hsr, rfl⟩ := Option.map_eq_some_iff.mp hauth
        obtain ⟨_, _, _, _, hchalOfHon, _⟩ := hI.setupResp_wf es' resp' hsr
        have hesEq : es' = es := Option.some.inj ((hchalOfHon h1).symm.trans hchal)
        subst hesEq
        let sS' : HComSimState (cap κ) κ := { sS with setupPassed := true }
        refine stepHC_pure (sS' := sS') (.inr (.inl .ack))
          (by rw [idealStep_outer]; simp [simOuter, h0, h1, habF, hspF, hvsT, hchal, hsr,
            ProbOracleComp.runWith_pure, sS'])
          (fun optΔ optS hcsI hΔI hsupp => ?_)
          { hI with honVer_sp := fun _ _ => ⟨hvsT, by simp [sS', hchal]⟩ }
        obtain ⟨Δ, rfl⟩ := Option.isSome_iff_exists.mp (hΔI.mp ⟨h1, hvsT⟩)
        have hcsT : sS.committerSetup = true := by
          by_contra hcs
          have := (hI.not_cs (Bool.eq_false_iff.mpr hcs)).1
          simp [hsr] at this
        obtain ⟨⟨⟨rMain, rMask⟩, m0⟩, rfl⟩ := Option.isSome_iff_exists.mp (hcsI.mp hcsT)
        obtain ⟨_, hrK, hm0S⟩ := hsupp (rMain, rMask) m0 rfl
        have hpass : checkSetupResp (cap κ) κ (List.ofFn Δ)
            (List.ofFn fun j : Fin (4 * κ) =>
              if Δ j then listXor (cap κ + κ) [mkWord (m0 j), mkWord (rMain, rMask)]
              else mkWord (m0 j)) es' resp' = true := by
          rw [mkSetupResp_eq_of_support h1 hI hsr hrK hm0S]
          exact checkSetupResp_honest fun j => by
            rw [List.getD_ofFn, List.getD_ofFn, List.getD_ofFn]
        exact realStep_outer_pure (by
          simp [hComHybrid0, realReadyQs, h0, h1, habF, hspF, hchal, hsr, hpass, sS', StateT.run])
      · exact stepHC_outer_noop .ack hI
          (by simp [simOuter, h0, h1, habF, hspF, hvsT, hchal, Bool.eq_false_iff.mpr hauth,
            ProbOracleComp.runWith_pure])
          fun optΔ _ _ hΔI => by
            obtain ⟨Δ, rfl⟩ := Option.isSome_iff_exists.mp (hΔI.mp ⟨h1, hvsT⟩)
            simp [hComHybrid0, realStateHC, h0, h1, habF, hspF, hchal,
              Bool.eq_false_iff.mpr hauth, StateT.run]

private theorem stepHC_honVer_recvCommit {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) (id : ℕ) (d : Bool)
    {sS : HComSimState (cap κ) κ} {sF : HComState} (hI : InvHC (cap κ) κ C sS sF) :
    StepHC cap κ C (.inr (.inr (.outer (.recvCommit id d)))) sS sF := by
  by_cases hg : (sS.aborted || !sS.setupPassed || !decide (id < cap κ) || (sS.recvD id).isSome) =
      true
  · exact stepHC_outer_noop .ack hI (by simp [simOuter, h1, hg, ProbOracleComp.runWith_pure])
      fun _ _ _ _ => by simp [hComHybrid0, realStateHC, h1, hg, StateT.run]
  · have hgf := Bool.eq_false_iff.mpr hg
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq,
      Option.isSome_eq_false_iff] at hgf
    rcases hgf with ⟨⟨⟨habF, hspT⟩, hid⟩, hrdNone'⟩
    have hrdNone : sS.recvD id = none := Option.isNone_iff_eq_none.mp hrdNone'
    by_cases hauth : (sS.sentD id == some d) = true
    · have hsd : sS.sentD id = some d := by simpa using hauth
      have hbs : (sF.bits id).isSome = true := (hI.sentD_imp id (by simp [hsd])).2
      have habF' : sF.aborted = false := (hI.honVer_ab h1).trans habF
      let sS' : HComSimState (cap κ) κ := { sS with recvD := Function.update sS.recvD id (some d) }
      let sF' : HComState := { sF with comDelivered := Function.update sF.comDelivered id true }
      refine stepHC_pure (sS' := sS') (sF' := sF') (.inr (.inl .ack))
        (by rw [idealStep_outer]; simp [simOuter, h0, h1, habF, hspT, hid, hrdNone, hauth,
          runWith_qIdeal_backdoor, HComState.stepBackdoor, habF', hbs, sS', sF'])
        (fun _ _ _ _ _ => realStep_outer_pure (by
          simp [hComHybrid0, h0, h1, habF, hspT, hid, hrdNone, hauth, sS', sF', StateT.run]))
        { hI with
          honVer_recvD := fun _ id' => by
            rcases eq_or_ne id' id with rfl | h
            · exact ⟨by simp [sS', sF'], fun d' hd' => by
                simp only [sS', Function.update_self, Option.some.injEq] at hd'
                exact ⟨hid, hd' ▸ hsd⟩⟩
            · simpa [sS', sF', Function.update_of_ne h] using hI.honVer_recvD h1 id' }
    · exact stepHC_outer_noop .ack hI
        (by simp [simOuter, h0, h1, habF, hspT, hid, hrdNone, Bool.eq_false_iff.mpr hauth,
          ProbOracleComp.runWith_pure])
        fun _ _ _ _ => by
          simp [hComHybrid0, realStateHC, h0, h1, habF, hspT, hid, hrdNone,
            Bool.eq_false_iff.mpr hauth, StateT.run]

private theorem stepHC_honVer_recvOpen {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) (ids : List ℕ) (y : Bool) (tag : List Bool)
    {sS : HComSimState (cap κ) κ} {sF : HComState} (hI : InvHC (cap κ) κ C sS sF) :
    StepHC cap κ C (.inr (.inr (.outer (.recvOpen ids y tag)))) sS sF := by
  by_cases hg : (sS.aborted || !sS.setupPassed || (sS.recvOpen ids).isSome ||
      !ids.all fun id => (sS.recvD id).isSome) = true
  · exact stepHC_outer_noop .ack hI (by simp [simOuter, h1, hg, ProbOracleComp.runWith_pure])
      fun _ _ _ _ => by simp [hComHybrid0, realStateHC, h1, hg, StateT.run]
  · have hgf := Bool.eq_false_iff.mpr hg
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Option.isSome_eq_false_iff] at hgf
    rcases hgf with ⟨⟨⟨habF, hspT⟩, hroNone'⟩, hallD⟩
    have hroNone : sS.recvOpen ids = none := Option.isNone_iff_eq_none.mp hroNone'
    by_cases hauth : (sS.sentOpen ids == some (y, tag)) = true
    · have hso : sS.sentOpen ids = some (y, tag) := by simpa using hauth
      obtain ⟨hop, hids_sd, htagLen, htagMem⟩ := hI.sentOpen_wf ids y tag hso
      have hcsT : sS.committerSetup = true := by
        by_contra hcs
        obtain ⟨_, _, hsoN, _⟩ := hI.not_cs (Bool.eq_false_iff.mpr hcs)
        have := hsoN ids
        simp [hso] at this
      have hids_lt : ∀ id ∈ ids, id < cap κ := fun id hid => (hI.sentD_imp id (hids_sd id hid)).1
      have hyEq : y = xorBits sF.bits ids := (hI.opened_eq ids y hop).2
      have habF' : sF.aborted = false := (hI.honVer_ab h1).trans habF
      let sS' : HComSimState (cap κ) κ :=
        { sS with recvOpen := Function.update sS.recvOpen ids (some y) }
      let sF' : HComState := { sF with openDelivered := Function.update sF.openDelivered ids true }
      obtain ⟨hvsT, hchalSome⟩ := hI.honVer_sp h1 hspT
      obtain ⟨es, hchal⟩ := Option.isSome_iff_exists.mp hchalSome
      refine stepHC_pure (sS' := sS') (sF' := sF') (.inr (.inl .ack))
        (by rw [idealStep_outer]; simp [simOuter, h0, h1, habF, hspT, hroNone, hallD, hauth,
          runWith_qIdeal_backdoor, HComState.stepBackdoor, habF', hop, sS', sF'])
        (fun optΔ optS hcsI hΔI hsupp => ?_)
        { hI with
          honVer_recvOpen := fun _ ids' => by
            rcases eq_or_ne ids' ids with rfl | h
            · exact ⟨fun y' => by simp [sS', sF', hop], fun hn => by simp [sS'] at hn⟩
            · simpa [sS', sF', Function.update_of_ne h] using hI.honVer_recvOpen h1 ids' }
      obtain ⟨Δ, rfl⟩ := Option.isSome_iff_exists.mp (hΔI.mp ⟨h1, hvsT⟩)
      obtain ⟨⟨⟨rMain, rMask⟩, m0⟩, rfl⟩ := Option.isSome_iff_exists.mp (hcsI.mp hcsT)
      obtain ⟨hrM, _, hm0S⟩ := hsupp (rMain, rMask) m0 rfl
      have htagEq : tag = mkOpenTag κ (List.ofFn fun j : Fin (4 * κ) => mkWord (m0 j)) ids := by
        refine List.ext_getElem (by simpa [mkOpenTag] using htagLen) fun j hj _ => ?_
        have hj4 : j < 4 * κ := by simpa [htagLen] using hj
        have hdelN : sS.delQ ⟨j, hj4⟩ = none := (hI.delQ_iff ⟨j, hj4⟩).1 h1
        have hmemEq := htagMem ⟨j, hj4⟩
        rw [hdelN] at hmemEq
        have hm0j := hm0S ⟨j, hj4⟩
        simp only [m0SessLaw, m0MainLaw, hdelN, hI.openEqs_ne ⟨j, hj4⟩, ↓reduceDIte] at hm0j
        supp_cases hm0j with ⟨m0M, hm0M, _, _, hpairEq⟩
        have hsol : (m0 ⟨j, hj4⟩).1 ∈
            linSol (cap κ) ((sS.openEqs ⟨j, hj4⟩).map fun e => (e.vec, e.tagBit)) :=
          (Prod.mk.inj hpairEq).1 ▸ (PMF.mem_support_uniformOfFinset_iff _ _).mp hm0M
        have hdot := (mem_linSol_iff.mp hsol) (linVec (cap κ) ids, tag.getD j false)
          (List.mem_map.mpr ⟨_, hmemEq, rfl⟩)
        dsimp only at hdot
        rw [show tag[j] = tag.getD j false by simp [List.getD_eq_getElem?_getD, hj], ← hdot]
        simp only [mkOpenTag, List.getElem_ofFn, List.getD_ofFn]
        exact (xorList_mkWord (m0 ⟨j, hj4⟩) hids_lt).symm
      have hdMatch : ∀ id ∈ ids, sS.recvD id =
          some ((sF.bits id).getD false ^^ (mkWord (rMain, rMask)).getD id false) := by
        intro id hid
        obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp ((List.all_eq_true.mp hallD) id hid)
        obtain ⟨hlt, hsd⟩ := (hI.honVer_recvD h1 id).2 d hd
        have hri := (mem_affSet_iff.mp hrM) ⟨id, hlt⟩ (by simp [sentDSet, hsd])
        rw [hd, getD_mkWord_lt _ hlt, hri]
        simp only [rMainKnown, hsd, Option.getD_some]
        cases (sF.bits id).getD false <;> cases d <;> rfl
      have hpass : checkOpenMsg κ (List.ofFn Δ)
          (List.ofFn fun j : Fin (4 * κ) =>
            if Δ j then listXor (cap κ + κ) [mkWord (m0 j), mkWord (rMain, rMask)]
            else mkWord (m0 j)) sS.recvD ids y tag = true := by
        rw [hyEq, htagEq]
        exact checkOpenMsg_honest hids_lt hdMatch fun j => by
          rw [List.getD_ofFn, List.getD_ofFn, List.getD_ofFn]
      exact realStep_outer_pure (by
        simp [hComHybrid0, realReadyQs, h0, h1, habF, hspT, hroNone, hallD, hchal, hauth, hpass,
          sS', sF', StateT.run])
    · exact stepHC_outer_noop .ack hI
        (by simp [simOuter, h0, h1, habF, hspT, hroNone, hallD, Bool.eq_false_iff.mpr hauth,
          ProbOracleComp.runWith_pure])
        fun optΔ _ _ _ => by
          simp only [hComHybrid0, realStateHC, h0, h1, habF, hspT, hroNone, hallD,
            Bool.eq_false_iff.mpr hauth, decide_false, Bool.or_self, Bool.false_eq_true,
            Bool.not_true, Option.isSome_none, Bool.not_false, ↓reduceIte, StateT.run]
          cases optΔ <;> cases sS.chalEs <;> rfl

private theorem stepHC_party1 {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (h1 : (1 : Fin 2) ∉ C) (x : HComInput) {sS : HComSimState (cap κ) κ} {sF : HComState}
    (hI : InvHC (cap κ) κ C sS sF) : StepHC cap κ C (.inl (1, x)) sS sF := by
  have hsF : (sF.stepReceiver x).2 = sF := by cases x <;> rfl
  refine stepHC_pure (sF.stepReceiver x).1 ?_ (fun _ _ _ _ _ => realStep_inl_pure h1 ?_) hI
  · rw [idealStep_inl_of_notMem cap κ h1]
    simp [HComState.stepInput, show (1 : Fin 2) ≠ 0 by decide, hsF]
  · simp only [hComHybrid0, h1, show (1 : Fin 2) ≠ 0 by decide, StateT.run]
    cases x with
    | commit _ _ | openLin _ => rfl
    | queryCommit id =>
      dsimp only [HComState.stepReceiver]
      rw [hI.honVer_ab h1]
      by_cases hd : (sS.recvD id).isSome
      · simp [hd, (hI.honVer_recvD h1 id).1.mp hd]
      · simp [hd, Bool.eq_false_iff.mpr fun h => hd ((hI.honVer_recvD h1 id).1.mpr h)]
    | queryOpen ids =>
      dsimp only [HComState.stepReceiver]
      rw [hI.honVer_ab h1]
      cases hro : sS.recvOpen ids with
      | some y =>
        obtain ⟨hdel, hop⟩ := ((hI.honVer_recvOpen h1 ids).1 y).mp hro
        simp [hro, hdel, hop]
      | none => simp [hro, (hI.honVer_recvOpen h1 ids).2 hro]

/-! ### Main exact simulation theorem for `0 ∉ C` -/

/-- Exact `0`-error simulation whenever committer `0` is honest (`0 ∉ C`, covering both `C = ∅`
and `C = {1}`). -/
theorem eval_exec_honestCommitter (cap : ℕ → ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    (Z : Environment 2 HComInput HComOutput
      (RoutedNetQ 2 HComInput HComCompNetQ) (RoutedNetR HComOutput HComCompNetR))
    (κ : ℕ) (z : List Bool) :
    (exec (hComProtocol0 cap) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (fHCom 0 cap).toProtocol (hComSim0 cap) C Z κ z).eval := by
  have hstepAll : ∀ q (sS : HComSimState (cap κ) κ) (sF : HComState), InvHC (cap κ) κ C sS sF →
      StepHC cap κ C q sS sF := by
    intro q sS sF hI
    rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (nq | ⟨sid, rq⟩))
    · fin_cases i
      · exact stepHC_party0 h0 x hI
      · by_cases h1 : (1 : Fin 2) ∈ C
        · refine stepHC_pure none (idealStep_inl_of_mem cap κ h1 x sS sF) (fun _ _ _ _ _ => ?_) hI
          rw [realStep_inl]
          simp [h1]
        · exact stepHC_party1 h1 x hI
    · exact stepHC_pure (.inl none) (idealStep_inr_inl cap κ C i x sS sF)
        (fun optΔ optS _ _ _ => realStep_inr_inl cap κ C i x (realStateHC C sS sF optS optΔ)) hI
    · by_cases h1 : (1 : Fin 2) ∈ C
      · cases nq with
        | startCommitterSetup => exact stepHC_startCommitterSetup h0 hI
        | sendSetupResponse es => exact stepHC_sendSetupResponse h0 es hI
        | sendCommit id => exact stepHC_sendCommit h0 id hI
        | sendOpen ids => exact stepHC_sendOpen h0 ids hI
        | sendSetupChallenge =>
          exact stepHC_outer_noop (.challenge none) hI
            (by simp [simOuter, h1, ProbOracleComp.runWith_pure])
            fun _ _ _ _ => by simp [hComHybrid0, h1, StateT.run]
        | startVerifierSetup | verifySetup _ | recvCommit _ _ | recvOpen _ _ _ | abort =>
          exact stepHC_outer_noop .ack hI (by simp [simOuter, h1, ProbOracleComp.runWith_pure])
            fun _ _ _ _ => by simp [hComHybrid0, h1, StateT.run]
      · cases nq with
        | startCommitterSetup => exact stepHC_startCommitterSetup h0 hI
        | sendSetupResponse es => exact stepHC_sendSetupResponse h0 es hI
        | sendCommit id => exact stepHC_sendCommit h0 id hI
        | sendOpen ids => exact stepHC_sendOpen h0 ids hI
        | startVerifierSetup => exact stepHC_honVer_startVerifierSetup h1 hI
        | sendSetupChallenge => exact stepHC_honVer_sendSetupChallenge h0 h1 hI
        | verifySetup resp => exact stepHC_honVer_verifySetup h0 h1 resp hI
        | recvCommit id d => exact stepHC_honVer_recvCommit h0 h1 id d hI
        | recvOpen ids y tag => exact stepHC_honVer_recvOpen h0 h1 ids y tag hI
        | abort =>
          exact stepHC_pure (sS' := { sS with aborted := true })
            (sF' := { sF with aborted := true }) (.inr (.inl .ack))
            (by rw [idealStep_outer]; simp [simOuter, h1, runWith_qIdeal_backdoor,
              HComState.stepBackdoor])
            (fun _ _ _ _ _ => realStep_outer_pure (by simp [hComHybrid0, h1, StateT.run]))
            { hI with honVer_ab := fun _ => rfl }
    · by_cases hdel : (1 : Fin 2) ∈ C ∧ rq = .inr .deliver
      · rcases hdel with ⟨h1, rfl⟩
        exact stepHC_sub_deliver_corruptVerifier h0 h1 sid hI
      · exact stepHC_sub_other h0 sid rq hdel hI
  have hinitK : PMF.pure (({} : HComHybridState), fun _ : ℕ => { msgLen := hComOTLen cap κ }) =
      kernelHC C (({} : HComSimState (cap κ) κ), { cap := cap κ }) := by
    simp only [kernelHC, Bool.false_eq_true, and_false, ↓reduceIte, PMF.pure_bind, PMF.pure_map]
    refine congrArg PMF.pure (Prod.ext ?_ (funext fun sid => ?_))
    · by_cases h1 : (1 : Fin 2) ∈ C <;> simp [realStateHC, h1]
    · by_cases hlt : sid < 4 * κ <;> by_cases h1 : (1 : Fin 2) ∈ C <;>
        simp [realStateHC, h1, hComOTLen]
  exact eval_exec_hCom_of_kernel cap κ C (InvHCState (cap κ) κ C) (kernelHC C)
    (fun q sS sF hI => (hstepAll q sS sF hI).1)
    (fun q sS sF hI y hy => (hstepAll q sS sF hI).2 y hy) hinitK (InvHC.init (cap κ) κ C) Z z

end Cslib.Crypto.Protocols.UC.HCom
