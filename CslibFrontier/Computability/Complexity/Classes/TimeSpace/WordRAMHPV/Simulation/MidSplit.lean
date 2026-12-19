/-
Copyright (c) 2026 Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nick L. Leppelmeier, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Simulation.Core

/-!
# Midpoint split and result-combination simulation (`stepMidSplit`, `combineRet`)

Provides the two reusable recursive-search combinators shared by `tryC2` and `tryC1`:

* `Cslib.WordRAM.HPV.combineRet_ok_calls`: lowers `combineRet` on a succeeding right-half return
  `r2` to `combineSplit`.
* `Cslib.WordRAM.HPV.FrameCoreEq`: core frame compatibility relation preserved across midpoint
  sub-phases `0..2`.
* `Cslib.WordRAM.HPV.stepMidSplit_calls`: lowers the 3-sub-phase midpoint query/oracle/advance
  protocol in `tryC2Body` and `tryC1Mid` to `stepMidSplit`.
-/

public section

namespace Cslib.WordRAM.HPV

open Cslib.WordRAM Turing.MultiTapeTM Turing.MultiTapeTM.CallStack

/-- Lower `combineRet` on a succeeding right-half return `r2` to `combineSplit`. -/
theorem combineRet_ok_calls {B : Basis} {r w T_root M rtPhase Bchild : ℕ} {p : Program B r}
    {x : List Bool} {l : List HPVFrame} {f : HPVFrame} {r2 : HPVRet} {ev2 : EvalRet r}
    {onFail : HPVFrame → ℕ × ℕ → ((HPVFrame × HPVFrame) ⊕ HPVRet) × (ℕ × ℕ)}
    (hEval : ∀ M' < M, EvalSpec p w x T_root M') (hlmem : StackBounded p w T_root l)
    (hBM : 2 * (f.budget + ancFree (oracleEnv r (2 ^ w) l)) ≤ M)
    (hPot : cost encHPVFrame l +
      stepSlope p w T_root * (f.budget + ancFree (oracleEnv r (2 ^ w) l)) ≤ nRootCap p w T_root)
    (hr2_ok : r2.ok = true) (hr2_v : RetValid p w r2) (hr2_eq : r2.toEval r = ev2)
    (hf_k3 : f.kind ≠ 3) (hf_bd : FrameBounded p w T_root f) (hf_tMid : f.L + f.j ≤ T_root)
    (hBLt : Bchild < f.budget) (hBMax : Bchild ≤ hpvBudgetMax T_root)
    (hsav_bd : FrameBounded p w T_root
      { f with layerActive := false, subPhase := rtPhase, auxCPU := r2.endCPU })
    (hsav_cost : (encHPVFrame { f with
        layerActive := false, subPhase := rtPhase, auxCPU := r2.endCPU }).length + 1 +
      stepSlope p w T_root * Bchild ≤ stepSlope p w T_root * f.budget)
    (hResume : ∀ rt : HPVRet, RetBounded p w rt →
      hpvBody p (((({ f with layerActive := false, subPhase := rtPhase, auxCPU := r2.endCPU },
        some rt), l), (w, 2 ^ w)), (x, T_root)) =
      (.inr ⟨true, rt.wrote, rt.val, r2.endCPU⟩, (w, 2 ^ w))) :
    SimStep p w x T_root l (combineRet f (w, 2 ^ w) onFail rtPhase Bchild r2)
      (EvalPost p w (combineSplit (evalHPV p w x) (oracleEnv r (2 ^ w) l) f.L (f.L + f.j)
        f.targetA Bchild (f.σL.toCPU r) f.mw ev2)) := by
  have hev2_ok : ev2.ok = true := by rw [← hr2_eq]; exact hr2_ok
  have hev2_wr : ev2.wrote = r2.wrote := (congrArg EvalRet.wrote hr2_eq).symm
  have hev2_cpu : ev2.endCPU = r2.endCPU.toCPU r := (congrArg EvalRet.endCPU hr2_eq).symm
  by_cases hr2w : r2.wrote = true
  · refine SimStep.of_eq (by simp [combineRet, hr2_ok, hr2w])
      (SimStep.ret (by omega) ⟨hr2_v, ?_⟩)
    rw [hr2_eq]; simp [combineSplit, hev2_ok, hev2_wr, hr2w]
  · have hr2wf := Bool.eq_false_iff.mpr hr2w
    by_cases hmw : (f.mw.hasWrite && decide (f.targetA = f.mw.addr)) = true
    · refine SimStep.of_eq (by simp [combineRet, hr2_ok, hr2wf, hmw])
        (SimStep.ret (v := ⟨true, true, f.mw.val, r2.endCPU⟩) (by omega)
          ⟨⟨hf_bd.mwWords.2, hr2_v.cpu⟩, ?_⟩)
      simp [HPVRet.toEval, combineSplit, hev2_ok, hev2_wr, hr2wf, hmw, hev2_cpu]
    · set sav' := { f with layerActive := false, subPhase := rtPhase, auxCPU := r2.endCPU }
      have henv' : oracleEnv r (2 ^ w) (sav' :: l) = oracleEnv r (2 ^ w) l :=
        oracleEnv_cons_nonLayer r (2 ^ w) (show sav'.kind ≠ 3 from hf_k3)
          (HPVFrame.toLayer?_of_inactive r (2 ^ w) rfl) l
      rw [Nat.mul_add] at hPot
      refine SimStep.of_eq (by simp [combineRet, hr2_ok, hr2wf, hmw, sav'])
        (SimStep.bind_eval hEval hlmem hsav_bd (by rw [henv']; omega) hf_bd.leL hf_tMid
          hf_bd.targetALt hBMax (hf_bd.σLBounded hf_k3)
          (by rw [henv', cost_cons, Nat.mul_add]; omega) fun rt hrt_v hrt_eq => ?_)
      have hrt_w : rt.wrote = (evalHPV p w x (oracleEnv r (2 ^ w) l) f.L (f.L + f.j)
          f.targetA Bchild (f.σL.toCPU r)).wrote := by
        simpa [henv'] using congrArg EvalRet.wrote hrt_eq
      have hrt_v' : rt.val = (evalHPV p w x (oracleEnv r (2 ^ w) l) f.L (f.L + f.j)
          f.targetA Bchild (f.σL.toCPU r)).val := by simpa [henv'] using congrArg EvalRet.val hrt_eq
      refine SimRuns.ret (CfgBounded.some hsav_bd hrt_v.toRetBounded) (by omega)
        (hResume rt hrt_v.toRetBounded) ⟨⟨hrt_v.valLt, hr2_v.cpu⟩, ?_⟩
      simp [HPVRet.toEval, combineSplit, hev2_ok, hev2_wr, hr2wf, hmw, hrt_w, hrt_v', hev2_cpu]

/-- Core frame compatibility between `f` and an updated midpoint frame `f'` differing only in
`layerActive`, `subPhase`, `auxCPU`, `auxVal`, and `mw`. -/
structure FrameCoreEq {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ) (f f' : HPVFrame) : Prop where
  /-- Same frame role `kind`. -/ kind : f'.kind = f.kind
  /-- Same interval start `L`. -/ L : f'.L = f.L
  /-- Same interval end `R`. -/ R : f'.R = f.R
  /-- Same target address `targetA`. -/ targetA : f'.targetA = f.targetA
  /-- Same budget. -/ budget : f'.budget = f.budget
  /-- Same initial CPU `σL`. -/ σL : f'.σL = f.σL
  /-- Same outer index `i`. -/ i : f'.i = f.i
  /-- Same split offset `j`. -/ j : f'.j = f.j
  /-- Same auxiliary Boolean flag. -/ auxBool : f'.auxBool = f.auxBool
  /-- Same candidate code. -/ code : f'.code = f.code
  /-- Same verification offset `q`. -/ q : f'.q = f.q
  /-- Bounded auxiliary payload on `f'`. -/ payload : AuxPayload p w f'.auxVal f'.auxCPU f'.mw

private lemma FrameCoreEq.of_bounded {B : Basis} {r w T_root : ℕ} {p : Program B r} {f : HPVFrame}
    (hf : FrameBounded p w T_root f) : FrameCoreEq p w f f :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hf.payload⟩

private lemma stepMidSplit_sav_setup {B : Basis} {r w T_root aM sp : ℕ} {p : Program B r}
    {l : List HPVFrame} {f : HPVFrame} {auxCPU : TMCPU} (hf : FrameBounded p w T_root f)
    (hf_k3 : f.kind ≠ 3) (hf_c0 : f.code = 0) (hsp : sp ≤ 7) (haux : CPUBounded p w auxCPU)
    (haM : aM < 2 ^ w) :
    let sav := { f with layerActive := false, subPhase := sp, auxCPU := auxCPU, auxVal := aM }
    FrameBounded p w T_root sav ∧
      oracleEnv r (2 ^ w) (sav :: l) = oracleEnv r (2 ^ w) l ∧
      FrameCoreEq p w f sav :=
  ⟨⟨hf.kindLe, hf.leL, hf.leR, hf.targetALt, hf.budgetLe, hf.σLValid, hf.σLWords, hf.σLLen,
      hsp, hf.iLe, hf.jLe, by simp [hf_c0], hf.qLe, haux.toOpt, hf.mwWords, haM, hf.c2Inv,
      hf.c1Inv⟩,
    oracleEnv_cons_nonLayer r (2 ^ w)
      (f := { f with layerActive := false, subPhase := sp, auxCPU := auxCPU, auxVal := aM })
      hf_k3 (HPVFrame.toLayer?_of_inactive r (2 ^ w) rfl) l,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨haM, haux.toOpt, hf.mwWords⟩⟩⟩

private lemma stepMidSplit_eq_of_ok {B : Basis} {r w : ℕ} {p : Program B r} {x : List Bool}
    {env : List (OracleLayer r)} {L tMid Bleft lv : ℕ} {σL : CPUState r} {r1 : HPVRet}
    (h1 : r1.ok = (evalHPV p w x env L tMid 0 Bleft σL).ok)
    (h2 : r1.endCPU.toCPU r = (evalHPV p w x env L tMid 0 Bleft σL).endCPU)
    (hbad : ¬ (!r1.ok || r1.endCPU.faulted) = true)
    (hlv_eq : lv = match stepQuery p (evalHPV p w x env L tMid 0 Bleft σL).endCPU with
      | some aM =>
        let rm := evalHPV p w x env L tMid aM Bleft σL
        if rm.wrote then rm.val else oracleHPV p w x env tMid aM
      | none => 0) :
    stepMidSplit p w (evalHPV p w x) (oracleHPV p w x env) env L tMid Bleft σL =
      let (σM, mw) := stepAdvance p w (r1.endCPU.toCPU r) lv
      if σM.isFaulted then none else some (σM, mw) := by
  have hev1 : (!r1.ok || r1.endCPU.faulted) =
      (!(evalHPV p w x env L tMid 0 Bleft σL).ok ||
        (evalHPV p w x env L tMid 0 Bleft σL).endCPU.isFaulted) := by
    rw [← h1, ← h2, TMCPU.isFaulted_toCPU]
  unfold stepMidSplit
  dsimp only
  rw [← hev1, ite_eq_right hbad]
  rcases hq : stepQuery p (evalHPV p w x env L tMid 0 Bleft σL).endCPU with _ | aM
  · have hlv0 : lv = 0 := by simpa [hq] using hlv_eq
    simp [hlv0, h2]
  · simp [show lv = _ by simpa [hq] using hlv_eq, h2]

private lemma stepMidSplit_adv_calls {B : Basis} {r w T_root lv : ℕ} {p : Program B r}
    {x : List Bool} {l : List HPVFrame} {f : HPVFrame} {cpuM : TMCPU} {P : HPVRet → Prop}
    {onFail : HPVFrame → ℕ × ℕ → ((HPVFrame × HPVFrame) ⊕ HPVRet) × (ℕ × ℕ)}
    {onOk : HPVFrame → TMCPU → WriteInfo → ((HPVFrame × HPVFrame) ⊕ HPVRet) × (ℕ × ℕ)}
    (hcpu : CPUBounded p w cpuM) (hlv : lv < 2 ^ w)
    (hFail : (stepAdvance p w (cpuM.toCPU r) lv).1.isFaulted = true →
      SimStep p w x T_root l (onFail f (w, 2 ^ w)) P)
    (hOk : ∀ σM1 : TMCPU, ∀ mw : WriteInfo, CPUBounded p w σM1 → mw.WordsLt w →
      (σM1.toCPU r, mw) = stepAdvance p w (cpuM.toCPU r) lv → σM1.faulted = false →
      SimStep p w x T_root l (onOk f σM1 mw) P) :
    SimStep p w x T_root l
      (let adv := stepAdvanceTMMin p ((w, 2 ^ w), cpuM, lv)
       if adv.1.faulted then onFail f (w, 2 ^ w) else onOk f adv.1 adv.2) P := by
  obtain ⟨hσ1, hmw1, htoCPU, hwr⟩ := hcpu.stepAdvance hlv
  refine SimStep.of_ite (fun hflt => hFail ?_) (fun hflt => ?_)
  · rw [← htoCPU, TMCPU.isFaulted_toCPU, hflt]
  · exact hOk _ _ hσ1 hmw1 (Prod.ext htoCPU hwr) (Bool.eq_false_iff.mpr hflt)

private lemma stepMidSplit_ret_adv_calls {B : Basis} {r w T_root Bleft aM : ℕ} {p : Program B r}
    {x : List Bool} {l : List HPVFrame} {f sav : HPVFrame} {r1 rret : HPVRet} {P : HPVRet → Prop}
    {onFail : HPVFrame → ℕ × ℕ → ((HPVFrame × HPVFrame) ⊕ HPVRet) × (ℕ × ℕ)}
    {onOk : HPVFrame → TMCPU → WriteInfo → ((HPVFrame × HPVFrame) ⊕ HPVRet) × (ℕ × ℕ)}
    (hr1_v : RetValid p w r1) (hrret_bd : RetBounded p w rret)
    (haM_eq : stepQuery p (evalHPV p w x (oracleEnv r (2 ^ w) l)
      f.L (f.L + f.j) 0 Bleft (f.σL.toCPU r)).endCPU = some aM)
    (hrm_val :
      (let rm' := evalHPV p w x (oracleEnv r (2 ^ w) l) f.L (f.L + f.j) aM Bleft (f.σL.toCPU r)
       if rm'.wrote then rm'.val else
         oracleHPV p w x (oracleEnv r (2 ^ w) l) (f.L + f.j) aM) = rret.val)
    (hcore : FrameCoreEq p w f sav) (hsav_bd : FrameBounded p w T_root sav)
    (hSub : hpvBody p ((((sav, some rret), l), (w, 2 ^ w)), (x, T_root)) =
      let adv := stepAdvanceTMMin p ((w, 2 ^ w), r1.endCPU, rret.val)
      if adv.1.faulted then onFail sav (w, 2 ^ w) else onOk sav adv.1 adv.2)
    (hsm_base : ∀ lv, lv = (match stepQuery p (evalHPV p w x (oracleEnv r (2 ^ w) l) f.L
        (f.L + f.j) 0 Bleft (f.σL.toCPU r)).endCPU with
        | some aM' =>
          let rm' := evalHPV p w x (oracleEnv r (2 ^ w) l)
            f.L (f.L + f.j) aM' Bleft (f.σL.toCPU r)
          if rm'.wrote then rm'.val else oracleHPV p w x (oracleEnv r (2 ^ w) l) (f.L + f.j) aM'
        | none => 0) →
      stepMidSplit p w (evalHPV p w x) (oracleHPV p w x (oracleEnv r (2 ^ w) l))
        (oracleEnv r (2 ^ w) l) f.L (f.L + f.j) Bleft (f.σL.toCPU r) =
      let (σM, mw) := stepAdvance p w (r1.endCPU.toCPU r) lv
      if σM.isFaulted then none else some (σM, mw))
    (hFail : stepMidSplit p w (evalHPV p w x) (oracleHPV p w x (oracleEnv r (2 ^ w) l))
        (oracleEnv r (2 ^ w) l) f.L (f.L + f.j) Bleft (f.σL.toCPU r) = none →
      ∀ f', FrameCoreEq p w f f' → SimStep p w x T_root l (onFail f' (w, 2 ^ w)) P)
    (hOk : ∀ f' σM1 mw, FrameCoreEq p w f f' → CPUBounded p w σM1 → mw.WordsLt w →
      stepMidSplit p w (evalHPV p w x) (oracleHPV p w x (oracleEnv r (2 ^ w) l))
        (oracleEnv r (2 ^ w) l) f.L (f.L + f.j) Bleft (f.σL.toCPU r) = some (σM1.toCPU r, mw) →
      SimStep p w x T_root l (onOk f' σM1 mw) P) :
    SimRuns p w x T_root l (sav, some rret) P := by
  have hlv : rret.val = match stepQuery p (evalHPV p w x (oracleEnv r (2 ^ w) l) f.L
      (f.L + f.j) 0 Bleft (f.σL.toCPU r)).endCPU with
      | some aM' =>
        let rm' := evalHPV p w x (oracleEnv r (2 ^ w) l)
          f.L (f.L + f.j) aM' Bleft (f.σL.toCPU r)
        if rm'.wrote then rm'.val else oracleHPV p w x (oracleEnv r (2 ^ w) l) (f.L + f.j) aM'
      | none => 0 := by
    rw [haM_eq]
    exact hrm_val.symm
  exact (stepMidSplit_adv_calls (f := sav) hr1_v.cpu hrret_bd.valLt
    (fun hf => hFail ((hsm_base rret.val hlv).trans (by simp [hf])) sav hcore)
    (fun σM1 mw hσ hmw hEq hnf => hOk sav σM1 mw hcore hσ hmw
      ((hsm_base rret.val hlv).trans (by
        rw [← hEq]
        simp [hnf])))).apply
    (CfgBounded.some hsav_bd hrret_bd) hSub

/-- Lower the 3-sub-phase midpoint split protocol (`subPhase` `0`, `1`, `2`) to `stepMidSplit`. -/
theorem stepMidSplit_calls {B : Basis} {r w T_root M Bleft : ℕ} {p : Program B r}
    {x : List Bool} {l : List HPVFrame} {f : HPVFrame} {r1 : HPVRet} {P : HPVRet → Prop}
    {onFail : HPVFrame → ℕ × ℕ → ((HPVFrame × HPVFrame) ⊕ HPVRet) × (ℕ × ℕ)}
    {onOk : HPVFrame → TMCPU → WriteInfo → ((HPVFrame × HPVFrame) ⊕ HPVRet) × (ℕ × ℕ)}
    (hEval : ∀ M' < M, EvalSpec p w x T_root M') (hOra : OracleSpec p w x T_root M)
    (hlmem : StackBounded p w T_root l)
    (hBM : 2 * (f.budget + ancFree (oracleEnv r (2 ^ w) l)) ≤ M)
    (hPot : cost encHPVFrame l +
      stepSlope p w T_root * (f.budget + ancFree (oracleEnv r (2 ^ w) l)) ≤ nRootCap p w T_root)
    (hB4 : 4 ≤ f.budget) (hBLt : Bleft < f.budget) (hBMax : Bleft ≤ hpvBudgetMax T_root)
    (hr1_v : RetValid p w r1)
    (hr1_eq : r1.toEval r = evalHPV p w x (oracleEnv r (2 ^ w) l)
      f.L (f.L + f.j) 0 Bleft (f.σL.toCPU r))
    (hf_k3 : f.kind ≠ 3) (hf_bd : FrameBounded p w T_root f) (hf_tMid : f.L + f.j ≤ T_root)
    (hf_c0 : f.code = 0)
    (hSub1 : ∀ aM : ℕ, ∀ rm : HPVRet, aM < 2 ^ w → RetBounded p w rm →
      let sav1 := { f with layerActive := false, subPhase := 1, auxCPU := r1.endCPU, auxVal := aM }
      hpvBody p ((((sav1, some rm), l), (w, 2 ^ w)), (x, T_root)) =
        if rm.wrote then
          let adv := stepAdvanceTMMin p ((w, 2 ^ w), r1.endCPU, rm.val)
          if adv.1.faulted then onFail sav1 (w, 2 ^ w) else onOk sav1 adv.1 adv.2
        else (.inl ({ sav1 with layerActive := false, subPhase := 2 },
          oracleFrame (f.L + f.j) aM 0), (w, 2 ^ w)))
    (hSub2 : ∀ aM : ℕ, ∀ rora : HPVRet, aM < 2 ^ w → RetBounded p w rora →
      let sav2 := { f with layerActive := false, subPhase := 2, auxCPU := r1.endCPU, auxVal := aM }
      hpvBody p ((((sav2, some rora), l), (w, 2 ^ w)), (x, T_root)) =
        let adv := stepAdvanceTMMin p ((w, 2 ^ w), r1.endCPU, rora.val)
        if adv.1.faulted then onFail sav2 (w, 2 ^ w) else onOk sav2 adv.1 adv.2)
    (hFail : stepMidSplit p w (evalHPV p w x) (oracleHPV p w x (oracleEnv r (2 ^ w) l))
        (oracleEnv r (2 ^ w) l) f.L (f.L + f.j) Bleft (f.σL.toCPU r) = none →
      ∀ f', FrameCoreEq p w f f' → SimStep p w x T_root l (onFail f' (w, 2 ^ w)) P)
    (hOk : ∀ f' σM1 mw, FrameCoreEq p w f f' → CPUBounded p w σM1 → mw.WordsLt w →
      stepMidSplit p w (evalHPV p w x) (oracleHPV p w x (oracleEnv r (2 ^ w) l))
        (oracleEnv r (2 ^ w) l) f.L (f.L + f.j) Bleft (f.σL.toCPU r) = some (σM1.toCPU r, mw) →
      SimStep p w x T_root l (onOk f' σM1 mw) P) :
    SimStep p w x T_root l
      (if !r1.ok || r1.endCPU.faulted then onFail f (w, 2 ^ w)
       else
         let sq := stepQueryTM p r1.endCPU
         if sq.isSome then
           (.inl ({ f with
               layerActive := false, subPhase := 1, auxCPU := r1.endCPU, auxVal := sq.getD 0 },
             evalFrame f.L (f.L + f.j) (sq.getD 0) Bleft f.σL), (w, 2 ^ w))
         else
           let adv := stepAdvanceTMMin p ((w, 2 ^ w), r1.endCPU, 0)
           if adv.1.faulted then onFail f (w, 2 ^ w) else onOk f adv.1 adv.2) P := by
  have h1 := congrArg EvalRet.ok hr1_eq
  have h2 := congrArg EvalRet.endCPU hr1_eq
  simp only [HPVRet.toEval_ok, HPVRet.toEval_endCPU] at h1 h2
  have hev1 : (!r1.ok || r1.endCPU.faulted) =
      (!(evalHPV p w x (oracleEnv r (2 ^ w) l) f.L (f.L + f.j) 0 Bleft (f.σL.toCPU r)).ok ||
        (evalHPV p w x (oracleEnv r (2 ^ w) l)
          f.L (f.L + f.j) 0 Bleft (f.σL.toCPU r)).endCPU.isFaulted) := by
    rw [← h1, ← h2, TMCPU.isFaulted_toCPU]
  refine SimStep.of_ite (fun hbad => hFail (by simp [stepMidSplit, ← hev1, hbad]) f
    (FrameCoreEq.of_bounded hf_bd)) fun hbad => ?_
  have hsq_eq : stepQueryTM p r1.endCPU = stepQuery p (evalHPV p w x (oracleEnv r (2 ^ w) l)
      f.L (f.L + f.j) 0 Bleft (f.σL.toCPU r)).endCPU := by
    rw [stepQueryTM_eq, h2]
  have hsm_base (lv : ℕ) := stepMidSplit_eq_of_ok (lv := lv) h1 h2 hbad
  refine SimStep.of_ite (fun hsq => ?_) (fun hsq => ?_)
  · set aM := (stepQueryTM p r1.endCPU).getD 0
    have hsq_eq' : stepQueryTM p r1.endCPU = some aM := by
      cases h : stepQueryTM p r1.endCPU with
      | none => simp [h] at hsq
      | some v => simp [aM, h]
    have haM_eq := hsq_eq ▸ hsq_eq'
    have haM_lt : aM < 2 ^ w := stepQueryTM_wordsLt p hr1_v.cpu.wordsLt hsq_eq'
    set sav1 := { f with layerActive := false, subPhase := 1, auxCPU := r1.endCPU, auxVal := aM }
    set sav2 := { f with layerActive := false, subPhase := 2, auxCPU := r1.endCPU, auxVal := aM }
    obtain ⟨hsav1_bd, hsav1_env, hcore1⟩ :=
      stepMidSplit_sav_setup (l := l) (sp := 1) hf_bd hf_k3 hf_c0 (by decide) hr1_v.cpu haM_lt
    obtain ⟨hsav2_bd, hsav2_env, hcore2⟩ :=
      stepMidSplit_sav_setup (l := l) (sp := 2) hf_bd hf_k3 hf_c0 (by decide) hr1_v.cpu haM_lt
    have hslope1 : (encHPVFrame sav1).length + 1 + stepSlope p w T_root * Bleft ≤
        stepSlope p w T_root * f.budget :=
      stepSlope_nonC1_cost hsav1_bd (Or.inr (by simp [sav1])) hBLt le_rfl
    have hsav2_len : (encHPVFrame sav2).length + 1 ≤ frameBaseConst p * unitU w T_root :=
      nonC1_frame_len_le hsav2_bd (by simp [sav2])
    have hslope2 :=
      two_base_le_stepSlope_mul (w := w) (T_root := T_root) p (by omega : 2 ≤ f.budget)
    rw [Nat.mul_add] at hPot
    have hM1 : 2 * (Bleft + ancFree (oracleEnv r (2 ^ w) (sav1 :: l))) < M := by
      rw [hsav1_env]
      omega
    have hPot1 : cost encHPVFrame (sav1 :: l) +
        stepSlope p w T_root * (Bleft + ancFree (oracleEnv r (2 ^ w) (sav1 :: l))) ≤
        nRootCap p w T_root := by
      rw [hsav1_env, cost_cons, Nat.mul_add]
      omega
    refine SimStep.bind_eval hEval hlmem hsav1_bd hM1 hf_bd.leL hf_tMid haM_lt hBMax
      (hf_bd.σLBounded hf_k3) hPot1 fun rm hrm_v hrm_eq => ?_
    rw [hsav1_env] at hrm_eq
    have hrm_w : rm.wrote = (evalHPV p w x (oracleEnv r (2 ^ w) l) f.L (f.L + f.j) aM Bleft
        (f.σL.toCPU r)).wrote := by simpa using congrArg EvalRet.wrote hrm_eq
    have hrm_val : rm.val = (evalHPV p w x (oracleEnv r (2 ^ w) l) f.L (f.L + f.j) aM Bleft
        (f.σL.toCPU r)).val := by simpa using congrArg EvalRet.val hrm_eq
    have hsub1 := hSub1 aM rm haM_lt hrm_v.toRetBounded
    dsimp only at hsub1
    by_cases hrmw : rm.wrote = true
    · rw [ite_eq_left hrmw] at hsub1
      have hval1 :
          (let rm' := evalHPV p w x (oracleEnv r (2 ^ w) l)
              f.L (f.L + f.j) aM Bleft (f.σL.toCPU r)
           if rm'.wrote then rm'.val
           else oracleHPV p w x (oracleEnv r (2 ^ w) l) (f.L + f.j) aM) = rm.val := by
        dsimp only
        rw [← hrm_w, ite_eq_left hrmw, hrm_val]
      exact stepMidSplit_ret_adv_calls hr1_v hrm_v.toRetBounded haM_eq hval1 hcore1 hsav1_bd hsub1
        hsm_base hFail hOk
    · have hrmwf := Bool.eq_false_iff.mpr hrmw
      rw [ite_eq_right hrmw] at hsub1
      have hPot2 : cost encHPVFrame (sav2 :: l) +
          stepSlope p w T_root * ancFree (oracleEnv r (2 ^ w) l) +
          frameBaseConst p * unitU w T_root ≤ nRootCap p w T_root := by
        rw [cost_cons]
        omega
      exact (SimStep.bind_oracle hOra hlmem hsav2_bd hsav2_env (by omega) hf_tMid haM_lt hPot2
        fun rora hrora_bd hrora_val => by
          have hval2 :
              (let rm' := evalHPV p w x (oracleEnv r (2 ^ w) l)
                  f.L (f.L + f.j) aM Bleft (f.σL.toCPU r)
               if rm'.wrote then rm'.val
               else oracleHPV p w x (oracleEnv r (2 ^ w) l) (f.L + f.j) aM) = rora.val := by
            dsimp only
            rw [← hrm_w, hrmwf, ite_eq_right (by decide), hrora_val]
          exact stepMidSplit_ret_adv_calls hr1_v hrora_bd haM_eq hval2 hcore2 hsav2_bd
            (hSub2 aM rora haM_lt hrora_bd) hsm_base hFail hOk).apply
        (CfgBounded.some hsav1_bd hrm_v.toRetBounded) hsub1
  · have hqn : stepQuery p (evalHPV p w x (oracleEnv r (2 ^ w) l) f.L (f.L + f.j) 0 Bleft
        (f.σL.toCPU r)).endCPU = none :=
      hsq_eq ▸ Option.eq_none_iff_forall_ne_some.mpr fun v hv => hsq (by simp [hv])
    exact stepMidSplit_adv_calls hr1_v.cpu (Nat.two_pow_pos w)
      (fun hf => hFail ((hsm_base 0 (by rw [hqn])).trans (by simp [hf])) f
        (FrameCoreEq.of_bounded hf_bd))
      (fun σM1 mw hσ hmw hEq hnf => hOk f σM1 mw (FrameCoreEq.of_bounded hf_bd) hσ hmw
        ((hsm_base 0 (by rw [hqn])).trans (by
          rw [← hEq]
          simp [hnf])))

end Cslib.WordRAM.HPV
