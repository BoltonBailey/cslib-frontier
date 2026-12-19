/-
Copyright (c) 2026 Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nick L. Leppelmeier, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Simulation.Core
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Simulation.MidSplit

/-!
# Case 1 cross-load search simulation (`tryC1`)

Proves `Cslib.WordRAM.HPV.tryC1_calls`, lowering the `tryC1Start` / `tryC1Body` explicit-stack
loop (cross-load verification `subPhase 3..5`, right-half evaluation `subPhase 6..7`, code search
loop, midpoint split loop, and outer budget loop) to `tryC1`.
-/

public section

namespace Cslib.WordRAM.HPV

open Cslib.WordRAM Turing.MultiTapeTM Turing.MultiTapeTM.CallStack

private def tryC1VerifyStep {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ) (x : List Bool)
    (env : List (OracleLayer r)) (L tMid R Bchild M code : ℕ) (σL σM1 : CPUState r)
    (mw : WriteInfo) (t : ℕ) : Bool :=
  let V := 2 ^ w
  let env1 := .c1 R V M code mw :: env
  let τ₂ := tMid + 1 + t
  let rs := evalHPV p w x env1 (tMid + 1) τ₂ 0 Bchild σM1
  if !rs.ok || rs.endCPU.isFaulted then false else match stepQuery p rs.endCPU with
    | none => (codeLookup R V M code τ₂).isNone
    | some a₂ =>
      let rl := evalHPV p w x env1 (tMid + 1) τ₂ a₂ Bchild σM1
      if !rl.ok then false
      else if rl.wrote || (mw.hasWrite && decide (a₂ = mw.addr)) then
        (codeLookup R V M code τ₂).isNone
      else let r1a := evalHPV p w x env L tMid a₂ Bchild σL
        if !r1a.ok then false
        else decide (codeLookup R V M code τ₂ = if r1a.wrote then some r1a.val else none)

private def tryC1CodeItem {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ) (x : List Bool)
    (env : List (OracleLayer r)) (L tMid R targetA Bchild M : ℕ) (σL σM1 : CPUState r)
    (mw : WriteInfo) (code : ℕ) : EvalRet r :=
  if !verifyCrossCode p w (evalHPV p w x) env L tMid R Bchild M code σL σM1 mw then EvalRet.fail
  else combineSplit (evalHPV p w x) env L tMid targetA Bchild σL mw
    (evalHPV p w x (.c1 R (2 ^ w) M code mw :: env) (tMid + 1) R targetA Bchild σM1)

private def tryC1Item {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ) (x : List Bool)
    (env : List (OracleLayer r)) (L R targetA Bchild M : ℕ) (σL : CPUState r) (j : ℕ) :
    EvalRet r :=
  (stepMidSplit p w (evalHPV p w x) (oracleHPV p w x env) env L (L + j) Bchild σL).elim
    EvalRet.fail fun sm =>
      firstOk ((R * 2 ^ w) ^ M)
        (tryC1CodeItem p w x env L (L + j) R targetA Bchild M σL sm.1 sm.2)

private def tryC1OuterFn {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ) (x : List Bool)
    (env : List (OracleLayer r)) (L R targetA budget : ℕ) (σL : CPUState r) (M' : ℕ) :
    EvalRet r :=
  let Bc' := budget - 2 - M'
  if Bc' < 2 then EvalRet.fail else firstOk (R - L) (tryC1Item p w x env L R targetA Bc' M' σL)

private def tryC1Frame (L R targetA budget : ℕ) (σL : TMCPU) (M_c1 j code q av : ℕ)
    (auxCPU : TMCPU) (mw : WriteInfo) (subPhase : ℕ) (layerActive : Bool) : HPVFrame :=
  ⟨2, L, R, targetA, budget, σL, layerActive, subPhase, M_c1, j, code, q, auxCPU, mw, av, false⟩

private structure TryC1CodeCtx {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ) (x : List Bool)
    (T_root M : ℕ) (l : List HPVFrame) (L R targetA budget M_c1 j : ℕ)
    (σL σM1 : TMCPU) (mw : WriteInfo) : Prop where
  eval : EvalCtx p w x T_root M l L R targetA budget σL
  σM1Ok : CPUBounded p w σM1
  mwLt : mw.WordsLt w
  midLt : L + j < R
  m4 : M_c1 + 4 ≤ budget

private lemma tryC1CodeItem_fail_eq {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ) (x : List Bool)
    (env : List (OracleLayer r)) (L tMid R targetA Bchild M : ℕ) (σL σM1 : CPUState r)
    (mw : WriteInfo) (code : ℕ)
    (h : (tryC1CodeItem p w x env L tMid R targetA Bchild M σL σM1 mw code).ok = false) :
    tryC1CodeItem p w x env L tMid R targetA Bchild M σL σM1 mw code = EvalRet.fail := by
  unfold tryC1CodeItem at h ⊢
  split_ifs at h ⊢
  · rfl
  · simp only [combineSplit] at h ⊢
    split_ifs at h ⊢ <;> simp_all

private lemma tryC1Item_fail_eq {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ) (x : List Bool)
    (env : List (OracleLayer r)) (L R targetA Bchild M : ℕ) (σL : CPUState r) (j : ℕ)
    (h : (tryC1Item p w x env L R targetA Bchild M σL j).ok = false) :
    tryC1Item p w x env L R targetA Bchild M σL j = EvalRet.fail := by
  unfold tryC1Item at h ⊢
  cases hsm : stepMidSplit p w (evalHPV p w x) (oracleHPV p w x env) env L (L + j) Bchild σL with
  | none => rfl
  | some sm =>
    simp only [hsm, Option.elim_some] at h ⊢
    exact firstOk_fail_eq (fun c _ => tryC1CodeItem_fail_eq p w x env L (L + j) R targetA Bchild M
      σL sm.1 sm.2 c) h

private lemma tryC1Frame_bounded {B : Basis} {r w T_root M L R targetA budget M_c1 j code q av
    sp : ℕ} {p : Program B r} {x : List Bool} {l : List HPVFrame} {σL auxCPU : TMCPU}
    {mw : WriteInfo} {la : Bool} (hctx : EvalCtx p w x T_root M l L R targetA budget σL)
    (hpay : AuxPayload p w av auxCPU mw) (hj : L + j ≤ R) (hM : M_c1 + 4 ≤ budget)
    (hsp : sp ≤ 7) (hq : q ≤ T_root + 2 ^ w)
    (hcode : code ≤ if 3 ≤ sp then (R * 2 ^ w) ^ M_c1 else 0) :
    FrameBounded p w T_root
      (tryC1Frame L R targetA budget σL M_c1 j code q av auxCPU mw sp la) := by
  refine ⟨by simp [tryC1Frame], hctx.leL, hctx.leR, hctx.targetALt, hctx.budgetLe,
    fun _ => hctx.σLOk.validRegs, hctx.σLOk.wordsLt, hctx.σLOk.regsLen, hsp, ?_,
    le_trans (by omega : j ≤ R) hctx.leR, by simpa [tryC1Frame] using hcode, hq, hpay.auxOk,
    hpay.mwLt, hpay.avLt, (fun h => by cases h), fun _ => ⟨hj, hM⟩⟩
  simp only [tryC1Frame]
  have hbl := hctx.budgetLe
  split_ifs
  · omega
  · exact le_trans (by omega) (le_max_right _ _)

private lemma tryC1StartCode_tryC1Frame {L R tA B : ℕ} {σL : TMCPU}
    {M_c1 j c1 c2 q1 q2 av sp1 sp2 : ℕ} {aux σM : TMCPU} {mw1 mw : WriteInfo}
    {la1 la2 : Bool} {s : ℕ × ℕ} {sc : ℕ} :
    tryC1StartCode (tryC1Frame L R tA B σL M_c1 j c1 q1 av aux mw1 sp1 la1) s σM mw sc =
      tryC1StartCode (tryC1Frame L R tA B σL M_c1 j c2 q2 av aux mw1 sp2 la2) s σM mw sc :=
  tryC1StartCode_congr
    (f := tryC1Frame L R tA B σL M_c1 j c1 q1 av aux mw1 sp1 la1)
    (g := tryC1Frame L R tA B σL M_c1 j c2 q2 av aux mw1 sp2 la2)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

private lemma tryC1Next_congr {f g : HPVFrame} (hk : f.kind = g.kind) (hL : f.L = g.L)
    (hR : f.R = g.R) (hT : f.targetA = g.targetA) (hB : f.budget = g.budget)
    (hS : f.σL = g.σL) (hI : f.i = g.i) (hJ : f.j = g.j) (hAB : f.auxBool = g.auxBool)
    (hav : f.auxVal = g.auxVal) (hac : f.auxCPU = g.auxCPU) (hmw : f.mw = g.mw) {s : ℕ × ℕ} :
    tryC1Next f s = tryC1Next g s := by
  cases f
  cases g
  dsimp only at *
  subst_vars
  rfl

private lemma tryC1Frame_nl_setup {B : Basis} {r w T_root M L R targetA budget M_c1 : ℕ}
    {p : Program B r} {x : List Bool} {l : List HPVFrame} {σL aux : TMCPU} {mw : WriteInfo}
    (hctx : EvalCtx p w x T_root M l L R targetA budget σL)
    (j code q av sp : ℕ) (hpay : AuxPayload p w av aux mw) (hj : L + j ≤ R)
    (hM4 : M_c1 + 4 ≤ budget) (hsp : sp ≤ 7) (hq : q ≤ T_root + 2 ^ w)
    (hcode : code ≤ if 3 ≤ sp then (R * 2 ^ w) ^ M_c1 else 0) :
    let sav := tryC1Frame L R targetA budget σL M_c1 j code q av aux mw sp false
    FrameBounded p w T_root sav ∧
    oracleEnv r (2 ^ w) (sav :: l) = oracleEnv r (2 ^ w) l ∧
    2 * ((budget - 2 - M_c1) + ancFree (oracleEnv r (2 ^ w) (sav :: l))) < M ∧
    cost encHPVFrame (sav :: l) +
      stepSlope p w T_root * ((budget - 2 - M_c1) + ancFree (oracleEnv r (2 ^ w) (sav :: l))) ≤
      nRootCap p w T_root := by
  intro sav
  have hsav_bd := tryC1Frame_bounded (la := false) hctx hpay hj hM4 hsp hq hcode
  have hsav_env : oracleEnv r (2 ^ w) (sav :: l) = oracleEnv r (2 ^ w) l :=
    oracleEnv_cons_nonLayer r (2 ^ w) (by simp [sav, tryC1Frame])
      (HPVFrame.toLayer?_of_inactive r (2 ^ w) rfl) l
  have hcost : (encHPVFrame sav).length + 1 + stepSlope p w T_root * (budget - 2 - M_c1) ≤
      stepSlope p w T_root * budget :=
    stepSlope_c1_cost hsav_bd (M_c1 := M_c1) (budget := budget) rfl hM4
  have hPot := hctx.pot
  have hmemM := hctx.memM
  rw [Nat.mul_add] at hPot
  refine ⟨hsav_bd, hsav_env, ?_, ?_⟩
  · rw [hsav_env]
    omega
  · rw [hsav_env, cost_cons, Nat.mul_add]
    omega

private lemma tryC1Frame_c1_setup {B : Basis} {r w T_root M L R targetA budget M_c1 j : ℕ}
    {p : Program B r} {x : List Bool} {l : List HPVFrame} {σL σM1 : TMCPU} {mw : WriteInfo}
    (cctx : TryC1CodeCtx p w x T_root M l L R targetA budget M_c1 j σL σM1 mw)
    (code q av sp : ℕ) (hsp3 : 3 ≤ sp) (hsp : sp ≤ 7) (hq : q ≤ T_root + 2 ^ w)
    (hav : av < 2 ^ w) (hcode : code < (R * 2 ^ w) ^ M_c1) :
    let sav := tryC1Frame L R targetA budget σL M_c1 j code q av σM1 mw sp true
    FrameBounded p w T_root sav ∧
    oracleEnv r (2 ^ w) (sav :: l) = .c1 R (2 ^ w) M_c1 code mw :: oracleEnv r (2 ^ w) l ∧
    2 * ((budget - 2 - M_c1) + ancFree (oracleEnv r (2 ^ w) (sav :: l))) < M ∧
    cost encHPVFrame (sav :: l) +
      stepSlope p w T_root * ((budget - 2 - M_c1) + ancFree (oracleEnv r (2 ^ w) (sav :: l))) ≤
      nRootCap p w T_root := by
  intro sav
  have hsav_bd : FrameBounded p w T_root sav :=
    tryC1Frame_bounded (la := true) cctx.eval ⟨hav, cctx.σM1Ok.toOpt, cctx.mwLt⟩
      cctx.midLt.le cctx.m4 hsp hq (by
        rw [ite_eq_left hsp3]
        exact hcode.le)
  have hsav_env : oracleEnv r (2 ^ w) (sav :: l) =
      .c1 R (2 ^ w) M_c1 code mw :: oracleEnv r (2 ^ w) l :=
    oracleEnv_cons_layer r (2 ^ w) (by simp [sav, tryC1Frame])
      (HPVFrame.toLayer?_of_c1 r (2 ^ w) rfl rfl) l
  have hcost : (encHPVFrame sav).length + 1 + stepSlope p w T_root * (budget - 2 - M_c1) ≤
      stepSlope p w T_root * budget :=
    stepSlope_c1_cost hsav_bd (M_c1 := M_c1) (budget := budget) rfl cctx.m4
  have hPot := cctx.eval.pot
  have hmemM := cctx.eval.memM
  have hm4 := cctx.m4
  rw [Nat.mul_add] at hPot
  refine ⟨hsav_bd, hsav_env, ?_, ?_⟩
  · rw [hsav_env, ancFree_cons_c1]
    omega
  · rw [hsav_env, cost_cons, ancFree_cons_c1, Nat.mul_add]
    omega

/-! ### Cross-load verification (`subPhase 3..5`) and combination (`subPhase 6..7`) -/

private lemma tryC1_verify_decide {B : Basis} {r w T_root L R targetA budget M_c1 j code q av
    sp : ℕ} {la : Bool} {p : Program B r} {x : List Bool} {l : List HPVFrame} {σL σM1 : TMCPU}
    {mw : WriteInfo} {P : HPVRet → Prop} {ret : HPVRet} (b : Bool) (hav : av < 2 ^ w)
    (hsav : FrameBounded p w T_root
      (tryC1Frame L R targetA budget σL M_c1 j code q av σM1 mw sp la))
    (hret : RetBounded p w ret)
    (hvs : tryC1VerifyStep p w x (oracleEnv r (2 ^ w) l) L (L + j) R (budget - 2 - M_c1) M_c1 code
      (σL.toCPU r) (σM1.toCPU r) mw q = b)
    (hFail : tryC1VerifyStep p w x (oracleEnv r (2 ^ w) l) L (L + j) R (budget - 2 - M_c1) M_c1 code
        (σL.toCPU r) (σM1.toCPU r) mw q = false →
      ∀ av' < 2 ^ w, SimStep p w x T_root l
        (tryC1StartCode (tryC1Frame L R targetA budget σL M_c1 j code q av' σM1 mw 3 true)
          (w, 2 ^ w) σM1 mw (code + 1)) P)
    (hNext : tryC1VerifyStep p w x (oracleEnv r (2 ^ w) l) L (L + j) R (budget - 2 - M_c1) M_c1 code
        (σL.toCPU r) (σM1.toCPU r) mw q = true →
      ∀ av' < 2 ^ w, SimStep p w x T_root l
        (tryC1NextQ (tryC1Frame L R targetA budget σL M_c1 j code q av' σM1 mw 3 true) (w, 2 ^ w))
        P)
    (hbody : hpvBody p
        ((((tryC1Frame L R targetA budget σL M_c1 j code q av σM1 mw sp la, some ret), l),
          (w, 2 ^ w)), (x, T_root)) =
      if b then
        tryC1NextQ (tryC1Frame L R targetA budget σL M_c1 j code q av σM1 mw 3 true) (w, 2 ^ w)
      else
        tryC1StartCode (tryC1Frame L R targetA budget σL M_c1 j code q av σM1 mw sp la)
          (w, 2 ^ w) σM1 mw (code + 1)) :
    SimRuns p w x T_root l
      (tryC1Frame L R targetA budget σL M_c1 j code q av σM1 mw sp la, some ret) P := by
  cases b
  · exact (hFail hvs av hav).apply (CfgBounded.some hsav hret)
      (hbody.trans tryC1StartCode_tryC1Frame)
  · exact (hNext hvs av hav).apply (CfgBounded.some hsav hret) hbody

private lemma tryC1_verifyStep_sub5 {B : Basis} {r w T_root M L R targetA budget M_c1 j code q
    a2 : ℕ} {p : Program B r} {x : List Bool} {l : List HPVFrame} {σL σM1 : TMCPU} {mw : WriteInfo}
    {P : HPVRet → Prop} {rla : HPVRet}
    (hEval : ∀ M' < M, EvalSpec p w x T_root M')
    (cctx : TryC1CodeCtx p w x T_root M l L R targetA budget M_c1 j σL σM1 mw)
    (hqt : L + j + 1 + q < R) (hcode : code < (R * 2 ^ w) ^ M_c1) (ha2_lt : a2 < 2 ^ w)
    (h1t : (evalHPV p w x (.c1 R (2 ^ w) M_c1 code mw :: oracleEnv r (2 ^ w) l)
        (L + j + 1) (L + j + 1 + q) 0 (budget - 2 - M_c1) (σM1.toCPU r)).ok = true)
    (h1nf : (evalHPV p w x (.c1 R (2 ^ w) M_c1 code mw :: oracleEnv r (2 ^ w) l)
        (L + j + 1) (L + j + 1 + q) 0 (budget - 2 - M_c1) (σM1.toCPU r)).endCPU.isFaulted = false)
    (ha2_eq : stepQuery p (evalHPV p w x (.c1 R (2 ^ w) M_c1 code mw :: oracleEnv r (2 ^ w) l)
        (L + j + 1) (L + j + 1 + q) 0 (budget - 2 - M_c1) (σM1.toCPU r)).endCPU = some a2)
    (hrla_bd : RetBounded p w rla) (hrla_ok : rla.ok = true)
    (hrla_ok_iff : rla.ok = (evalHPV p w x (.c1 R (2 ^ w) M_c1 code mw :: oracleEnv r (2 ^ w) l)
        (L + j + 1) (L + j + 1 + q) a2 (budget - 2 - M_c1) (σM1.toCPU r)).ok)
    (hrla_w_iff : rla.wrote = (evalHPV p w x (.c1 R (2 ^ w) M_c1 code mw :: oracleEnv r (2 ^ w) l)
        (L + j + 1) (L + j + 1 + q) a2 (budget - 2 - M_c1) (σM1.toCPU r)).wrote)
    (hmww' : (rla.wrote || (mw.hasWrite && decide (a2 = mw.addr))) = false)
    (hFail : tryC1VerifyStep p w x (oracleEnv r (2 ^ w) l) L (L + j) R (budget - 2 - M_c1) M_c1 code
        (σL.toCPU r) (σM1.toCPU r) mw q = false →
      ∀ av' < 2 ^ w, SimStep p w x T_root l
        (tryC1StartCode (tryC1Frame L R targetA budget σL M_c1 j code q av' σM1 mw 3 true)
          (w, 2 ^ w) σM1 mw (code + 1)) P)
    (hNext : tryC1VerifyStep p w x (oracleEnv r (2 ^ w) l) L (L + j) R (budget - 2 - M_c1) M_c1 code
        (σL.toCPU r) (σM1.toCPU r) mw q = true →
      ∀ av' < 2 ^ w, SimStep p w x T_root l
        (tryC1NextQ (tryC1Frame L R targetA budget σL M_c1 j code q av' σM1 mw 3 true) (w, 2 ^ w))
        P) :
    let sav4 := tryC1Frame L R targetA budget σL M_c1 j code q a2 σM1 mw 4 true
    FrameBounded p w T_root sav4 → SimRuns p w x T_root l (sav4, some rla) P := by
  intro sav4 hsav4_bd
  set Bchild := budget - 2 - M_c1
  set sav5 := tryC1Frame L R targetA budget σL M_c1 j code q a2 σM1 mw 5 false
  have hleR := cctx.eval.leR
  have hbl := cctx.eval.budgetLe
  have hmid := cctx.midLt
  obtain ⟨hsav5_bd, hsav5_env, hanc5, hcost5⟩ := tryC1Frame_nl_setup cctx.eval j code q a2 5
    ⟨ha2_lt, cctx.σM1Ok.toOpt, cctx.mwLt⟩ cctx.midLt.le cctx.m4 (by decide) (by omega)
    (by simpa using hcode.le)
  have hbody4 : hpvBody p ((((sav4, some rla), l), (w, 2 ^ w)), (x, T_root)) =
      (.inl (sav5, evalFrame L (L + j) a2 Bchild σL), (w, 2 ^ w)) := by
    simp [hpvBody_eq, tryC1Body, tryC1Verify, sav4, tryC1Frame, evalFrame_eq,
      hrla_ok, hmww', sav5, Bchild]
  refine (SimStep.bind_eval hEval cctx.eval.hlmem hsav5_bd hanc5 cctx.eval.leL (by omega) ha2_lt
    (by omega) cctx.eval.σLOk hcost5 fun r1a hr1a_v hr1a_eq => ?_).apply
    (CfgBounded.some hsav4_bd hrla_bd) hbody4
  have hr1a_ok_iff : r1a.ok = (evalHPV p w x (oracleEnv r (2 ^ w) l)
      L (L + j) a2 Bchild (σL.toCPU r)).ok := by simpa [hsav5_env] using congrArg EvalRet.ok hr1a_eq
  have hr1a_w_iff : r1a.wrote = (evalHPV p w x (oracleEnv r (2 ^ w) l)
      L (L + j) a2 Bchild (σL.toCPU r)).wrote := by
    simpa [hsav5_env] using congrArg EvalRet.wrote hr1a_eq
  have hr1a_v_iff : r1a.val = (evalHPV p w x (oracleEnv r (2 ^ w) l)
      L (L + j) a2 Bchild (σL.toCPU r)).val := by
    simpa [hsav5_env] using congrArg EvalRet.val hr1a_eq
  have hmww_neg : ¬ ((evalHPV p w x (.c1 R (2 ^ w) M_c1 code mw :: oracleEnv r (2 ^ w) l)
      (L + j + 1) (L + j + 1 + q) a2 Bchild (σM1.toCPU r)).wrote = true ∨
      mw.hasWrite = true ∧ a2 = mw.addr) := by
    simpa [hrla_w_iff] using hmww'
  by_cases hr1ok : r1a.ok = true
  · refine tryC1_verify_decide
      (decide (codeLookup R (2 ^ w) M_c1 code (L + j + 1 + q) =
        if r1a.wrote then some r1a.val else none))
      ha2_lt hsav5_bd hr1a_v.toRetBounded ?_ hFail hNext ?_
    · simp [tryC1VerifyStep, h1t, h1nf, ha2_eq, ← hrla_ok_iff, hrla_ok, hmww_neg,
        ← hr1a_ok_iff, hr1ok, ← hr1a_w_iff, ← hr1a_v_iff, Bchild]
    · simp [hpvBody_eq, tryC1Body, tryC1Verify, tryC1Frame, hr1ok, tryC1NextQ, evalFrame_eq]
  · have hr1f := Bool.eq_false_iff.mpr hr1ok
    refine tryC1_verify_decide false ha2_lt hsav5_bd hr1a_v.toRetBounded ?_ hFail hNext ?_
    · simp [tryC1VerifyStep, h1t, h1nf, ha2_eq, ← hrla_ok_iff, hrla_ok, hmww_neg,
        ← hr1a_ok_iff, hr1f, Bchild]
    · simp [hpvBody_eq, tryC1Body, tryC1Verify, tryC1Frame, hr1f]

private lemma tryC1_verifyStep_sub4 {B : Basis} {r w T_root M L R targetA budget M_c1 j code q av
    a2 : ℕ} {p : Program B r} {x : List Bool} {l : List HPVFrame} {σL σM1 : TMCPU} {mw : WriteInfo}
    {P : HPVRet → Prop} {rl0 : HPVRet}
    (hEval : ∀ M' < M, EvalSpec p w x T_root M')
    (cctx : TryC1CodeCtx p w x T_root M l L R targetA budget M_c1 j σL σM1 mw)
    (hqt : L + j + 1 + q < R) (hcode : code < (R * 2 ^ w) ^ M_c1) (ha2_lt : a2 < 2 ^ w)
    (hf_bd : FrameBounded p w T_root
      (tryC1Frame L R targetA budget σL M_c1 j code q av σM1 mw 3 true))
    (hrl0_bd : RetBounded p w rl0)
    (h1t : (evalHPV p w x (.c1 R (2 ^ w) M_c1 code mw :: oracleEnv r (2 ^ w) l)
        (L + j + 1) (L + j + 1 + q) 0 (budget - 2 - M_c1) (σM1.toCPU r)).ok = true)
    (h1nf : (evalHPV p w x (.c1 R (2 ^ w) M_c1 code mw :: oracleEnv r (2 ^ w) l)
        (L + j + 1) (L + j + 1 + q) 0 (budget - 2 - M_c1) (σM1.toCPU r)).endCPU.isFaulted = false)
    (hbad : (!rl0.ok || rl0.endCPU.faulted) = false)
    (hsq : (stepQueryTM p rl0.endCPU).isSome = true)
    (ha2_def : (stepQueryTM p rl0.endCPU).getD 0 = a2)
    (ha2_eq : stepQuery p (evalHPV p w x (.c1 R (2 ^ w) M_c1 code mw :: oracleEnv r (2 ^ w) l)
        (L + j + 1) (L + j + 1 + q) 0 (budget - 2 - M_c1) (σM1.toCPU r)).endCPU = some a2)
    (hFail : tryC1VerifyStep p w x (oracleEnv r (2 ^ w) l) L (L + j) R (budget - 2 - M_c1) M_c1 code
        (σL.toCPU r) (σM1.toCPU r) mw q = false →
      ∀ av' < 2 ^ w, SimStep p w x T_root l
        (tryC1StartCode (tryC1Frame L R targetA budget σL M_c1 j code q av' σM1 mw 3 true)
          (w, 2 ^ w) σM1 mw (code + 1)) P)
    (hNext : tryC1VerifyStep p w x (oracleEnv r (2 ^ w) l) L (L + j) R (budget - 2 - M_c1) M_c1 code
        (σL.toCPU r) (σM1.toCPU r) mw q = true →
      ∀ av' < 2 ^ w, SimStep p w x T_root l
        (tryC1NextQ (tryC1Frame L R targetA budget σL M_c1 j code q av' σM1 mw 3 true) (w, 2 ^ w))
        P) :
    SimRuns p w x T_root l
      (tryC1Frame L R targetA budget σL M_c1 j code q av σM1 mw 3 true, some rl0) P := by
  set Bchild := budget - 2 - M_c1
  set tau2 := L + j + 1 + q
  set sav4 := tryC1Frame L R targetA budget σL M_c1 j code q a2 σM1 mw 4 true
  have hleR := cctx.eval.leR
  have hbl := cctx.eval.budgetLe
  obtain ⟨hsav4_bd, hsav4_env, hanc4, hcost4⟩ := tryC1Frame_c1_setup cctx code q a2 4
    (by decide) (by decide) (by omega) ha2_lt hcode
  have hbody3 : hpvBody p
      ((((tryC1Frame L R targetA budget σL M_c1 j code q av σM1 mw 3 true, some rl0), l),
        (w, 2 ^ w)), (x, T_root)) =
      (.inl (sav4, evalFrame (L + j + 1) tau2 a2 Bchild σM1), (w, 2 ^ w)) := by
    simp [hpvBody_eq, tryC1Body, tryC1Verify, tryC1Frame, evalFrame_eq, hbad, hsq, ha2_def, sav4,
      Bchild, tau2]
  refine (SimStep.bind_eval hEval cctx.eval.hlmem hsav4_bd hanc4 (by omega) (by omega) ha2_lt
    (by omega) cctx.σM1Ok hcost4 fun rla hrla_v hrla_eq => ?_).apply
    (CfgBounded.some hf_bd hrl0_bd) hbody3
  have hrla_ok_iff : rla.ok = (evalHPV p w x (.c1 R (2 ^ w) M_c1 code mw :: oracleEnv r (2 ^ w) l)
      (L + j + 1) tau2 a2 Bchild (σM1.toCPU r)).ok := by
    simpa [hsav4_env] using congrArg EvalRet.ok hrla_eq
  have hrla_w_iff : rla.wrote = (evalHPV p w x
      (.c1 R (2 ^ w) M_c1 code mw :: oracleEnv r (2 ^ w) l)
      (L + j + 1) tau2 a2 Bchild (σM1.toCPU r)).wrote := by
    simpa [hsav4_env] using congrArg EvalRet.wrote hrla_eq
  by_cases hrla_ok : rla.ok = true
  · by_cases hmww' : (rla.wrote || (mw.hasWrite && decide (a2 = mw.addr))) = true
    · have hmww_pos : (evalHPV p w x (.c1 R (2 ^ w) M_c1 code mw :: oracleEnv r (2 ^ w) l)
          (L + j + 1) tau2 a2 Bchild (σM1.toCPU r)).wrote = true ∨
          mw.hasWrite = true ∧ a2 = mw.addr := by
        simpa [hrla_w_iff] using hmww'
      refine tryC1_verify_decide (codeLookup R (2 ^ w) M_c1 code tau2).isNone ha2_lt hsav4_bd
        hrla_v.toRetBounded ?_ hFail hNext ?_
      · simp [tryC1VerifyStep, h1t, h1nf, ha2_eq, ← hrla_ok_iff, hrla_ok, hmww_pos, tau2, Bchild]
      · simp [hpvBody_eq, tryC1Body, tryC1Verify, tryC1Frame, hrla_ok, hmww', tryC1NextQ,
          evalFrame_eq, tau2]
    · exact tryC1_verifyStep_sub5 hEval cctx hqt hcode ha2_lt h1t h1nf ha2_eq
        hrla_v.toRetBounded hrla_ok hrla_ok_iff hrla_w_iff (Bool.eq_false_iff.mpr hmww') hFail
        hNext hsav4_bd
  · have hrla_f := Bool.eq_false_iff.mpr hrla_ok
    refine tryC1_verify_decide false ha2_lt hsav4_bd hrla_v.toRetBounded ?_ hFail hNext ?_
    · simp [tryC1VerifyStep, h1t, h1nf, ha2_eq, ← hrla_ok_iff, hrla_f, tau2, Bchild]
    · simp [hpvBody_eq, tryC1Body, tryC1Verify, tryC1Frame, hrla_f]

private lemma tryC1_verifyStep_calls {B : Basis} {r w T_root M L R targetA budget M_c1 j code q
    av : ℕ} {p : Program B r} {x : List Bool} {l : List HPVFrame} {σL σM1 : TMCPU} {mw : WriteInfo}
    {P : HPVRet → Prop} {rl0 : HPVRet}
    (hEval : ∀ M' < M, EvalSpec p w x T_root M')
    (cctx : TryC1CodeCtx p w x T_root M l L R targetA budget M_c1 j σL σM1 mw)
    (hqt : L + j + 1 + q < R) (hcode : code < (R * 2 ^ w) ^ M_c1) (hav : av < 2 ^ w)
    (hrl0_bd : RetBounded p w rl0)
    (hrl0_eq : rl0.toEval r = evalHPV p w x (.c1 R (2 ^ w) M_c1 code mw :: oracleEnv r (2 ^ w) l)
      (L + j + 1) (L + j + 1 + q) 0 (budget - 2 - M_c1) (σM1.toCPU r))
    (hFail : tryC1VerifyStep p w x (oracleEnv r (2 ^ w) l) L (L + j) R (budget - 2 - M_c1) M_c1 code
        (σL.toCPU r) (σM1.toCPU r) mw q = false →
      ∀ av' < 2 ^ w, SimStep p w x T_root l
        (tryC1StartCode (tryC1Frame L R targetA budget σL M_c1 j code q av' σM1 mw 3 true)
          (w, 2 ^ w) σM1 mw (code + 1)) P)
    (hNext : tryC1VerifyStep p w x (oracleEnv r (2 ^ w) l) L (L + j) R (budget - 2 - M_c1) M_c1 code
        (σL.toCPU r) (σM1.toCPU r) mw q = true →
      ∀ av' < 2 ^ w, SimStep p w x T_root l
        (tryC1NextQ (tryC1Frame L R targetA budget σL M_c1 j code q av' σM1 mw 3 true) (w, 2 ^ w))
        P) :
    SimRuns p w x T_root l
      (tryC1Frame L R targetA budget σL M_c1 j code q av σM1 mw 3 true, some rl0) P := by
  set Bchild := budget - 2 - M_c1
  set tau2 := L + j + 1 + q
  have hleR := cctx.eval.leR
  have hf_bd := (tryC1Frame_c1_setup cctx code q av 3 (by decide) (by decide) (by omega) hav
    hcode).1
  have h1 := congrArg EvalRet.ok hrl0_eq
  have h2 := congrArg EvalRet.endCPU hrl0_eq
  simp only [HPVRet.toEval_ok, HPVRet.toEval_endCPU] at h1 h2
  have hr_ok_iff : (!rl0.ok || rl0.endCPU.faulted) =
      (!(evalHPV p w x (.c1 R (2 ^ w) M_c1 code mw :: oracleEnv r (2 ^ w) l)
          (L + j + 1) tau2 0 Bchild (σM1.toCPU r)).ok ||
        (evalHPV p w x (.c1 R (2 ^ w) M_c1 code mw :: oracleEnv r (2 ^ w) l)
          (L + j + 1) tau2 0 Bchild (σM1.toCPU r)).endCPU.isFaulted) := by
    rw [← h1, ← h2, TMCPU.isFaulted_toCPU]
  by_cases hbad : (!rl0.ok || rl0.endCPU.faulted) = true
  · refine tryC1_verify_decide false hav hf_bd hrl0_bd ?_ hFail hNext ?_
    · simp only [tryC1VerifyStep]
      rw [← hr_ok_iff, hbad]
      rfl
    · simp [hpvBody_eq, tryC1Body, tryC1Verify, tryC1Frame, hbad]
  · have hbadf := Bool.eq_false_iff.mpr hbad
    have h1ok : (evalHPV p w x (.c1 R (2 ^ w) M_c1 code mw :: oracleEnv r (2 ^ w) l)
        (L + j + 1) tau2 0 Bchild (σM1.toCPU r)).ok = true ∧
        (evalHPV p w x (.c1 R (2 ^ w) M_c1 code mw :: oracleEnv r (2 ^ w) l)
          (L + j + 1) tau2 0 Bchild (σM1.toCPU r)).endCPU.isFaulted = false := by
      simpa [hr_ok_iff] using hbadf
    have hsq_eq : stepQueryTM p rl0.endCPU = stepQuery p (evalHPV p w x
        (.c1 R (2 ^ w) M_c1 code mw :: oracleEnv r (2 ^ w) l)
          (L + j + 1) tau2 0 Bchild (σM1.toCPU r)).endCPU := by
      rw [stepQueryTM_eq, h2]
    by_cases hsq : (stepQueryTM p rl0.endCPU).isSome = true
    · set a2 := (stepQueryTM p rl0.endCPU).getD 0
      have hsq_eq' : stepQueryTM p rl0.endCPU = some a2 := by
        cases h : stepQueryTM p rl0.endCPU with
        | none => simp [h] at hsq
        | some v => simp [a2, h]
      exact tryC1_verifyStep_sub4 hEval cctx hqt hcode
        (stepQueryTM_wordsLt p hrl0_bd.cpu.wordsLt hsq_eq') hf_bd hrl0_bd h1ok.1 h1ok.2 hbadf hsq
        rfl (hsq_eq ▸ hsq_eq') hFail hNext
    · have hqn : stepQuery p (evalHPV p w x (.c1 R (2 ^ w) M_c1 code mw :: oracleEnv r (2 ^ w) l)
          (L + j + 1) tau2 0 Bchild (σM1.toCPU r)).endCPU = none :=
        hsq_eq ▸ Option.eq_none_iff_forall_ne_some.mpr fun v hv => hsq (by simp [hv])
      refine tryC1_verify_decide (codeLookup R (2 ^ w) M_c1 code tau2).isNone hav hf_bd hrl0_bd
        ?_ hFail hNext ?_
      · simp [tryC1VerifyStep, h1ok.1, h1ok.2, hqn, tau2, Bchild]
      · simp [hpvBody_eq, tryC1Body, tryC1Verify, tryC1Frame, evalFrame_eq, hbad, hsq, tryC1NextQ,
          tau2]

private lemma tryC1VerifyStep_eq_false_imp {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ)
    (x : List Bool) (env : List (OracleLayer r)) (L j R targetA Bchild M_c1 : ℕ)
    (σL σM1 : CPUState r) (mw : WriteInfo) {code q : ℕ} (hq : q < R - (L + j + 1))
    (hvs : tryC1VerifyStep p w x env L (L + j) R Bchild M_c1 code σL σM1 mw q = false) :
    (tryC1CodeItem p w x env L (L + j) R targetA Bchild M_c1 σL σM1 mw code).ok = false := by
  have hall : allOk (R - (L + j + 1))
      (fun q => tryC1VerifyStep p w x env L (L + j) R Bchild M_c1 code σL σM1 mw q) = false := by
    by_contra hne
    have ht := allOk_eq_true_iff.mp (Bool.eq_true_of_not_eq_false hne) q hq
    rw [ht] at hvs
    cases hvs
  have hvc : verifyCrossCode p w (evalHPV p w x) env L (L + j) R Bchild M_c1 code σL σM1 mw =
      false := by
    change (codeStrictInc R (2 ^ w) M_c1 code (L + j + 1) &&
      allOk (R - (L + j + 1))
        (fun q => tryC1VerifyStep p w x env L (L + j) R Bchild M_c1 code σL σM1 mw q)) = false
    rw [hall, Bool.and_false]
  simp [tryC1CodeItem, hvc]

private lemma tryC1_subPhase6_calls {B : Basis} {r w T_root M L R targetA budget M_c1 j code av : ℕ}
    {p : Program B r} {x : List Bool} {l : List HPVFrame} {σL σM1 : TMCPU} {mw : WriteInfo}
    {P : HPVRet → Prop} (hEval : ∀ M' < M, EvalSpec p w x T_root M')
    (cctx : TryC1CodeCtx p w x T_root M l L R targetA budget M_c1 j σL σM1 mw)
    (hcode : code < (R * 2 ^ w) ^ M_c1) (hav : av < 2 ^ w)
    (hvc : verifyCrossCode p w (evalHPV p w x) (oracleEnv r (2 ^ w) l) L (L + j) R
      (budget - 2 - M_c1) M_c1 code (σL.toCPU r) (σM1.toCPU r) mw = true)
    (hWin : ∀ res : HPVRet, RetValid p w res →
      res.toEval r = tryC1CodeItem p w x (oracleEnv r (2 ^ w) l) L (L + j) R targetA
        (budget - 2 - M_c1) M_c1 (σL.toCPU r) (σM1.toCPU r) mw code →
      (tryC1CodeItem p w x (oracleEnv r (2 ^ w) l) L (L + j) R targetA
        (budget - 2 - M_c1) M_c1 (σL.toCPU r) (σM1.toCPU r) mw code).ok = true → P res)
    (hFail : (tryC1CodeItem p w x (oracleEnv r (2 ^ w) l) L (L + j) R targetA
        (budget - 2 - M_c1) M_c1 (σL.toCPU r) (σM1.toCPU r) mw code).ok = false →
      SimStep p w x T_root l
        (tryC1StartCode (tryC1Frame L R targetA budget σL M_c1 j code 0 av σM1 mw 6 true)
          (w, 2 ^ w) σM1 mw (code + 1)) P) :
    SimStep p w x T_root l
      (.inl (tryC1Frame L R targetA budget σL M_c1 j code 0 av σM1 mw 6 true,
        evalFrame (L + j + 1) R targetA (budget - 2 - M_c1) σM1), (w, 2 ^ w)) P := by
  set Bchild := budget - 2 - M_c1
  set sav6 := tryC1Frame L R targetA budget σL M_c1 j code 0 av σM1 mw 6 true
  have hleR := cctx.eval.leR
  have hmid := cctx.midLt
  have hbl := cctx.eval.budgetLe
  have hm4 := cctx.m4
  obtain ⟨hsav6_bd, hsav6_env, hanc6, hcost6⟩ := tryC1Frame_c1_setup cctx code 0 av 6
    (by decide) (by decide) (Nat.zero_le _) hav hcode
  refine SimStep.bind_eval hEval cctx.eval.hlmem hsav6_bd hanc6 (by omega) hleR cctx.eval.targetALt
    (by omega) cctx.σM1Ok hcost6 fun r2 hr2_v hr2_eq => ?_
  have hbody6 : hpvBody p ((((sav6, some r2), l), (w, 2 ^ w)), (x, T_root)) = combineRet sav6
      (w, 2 ^ w) (fun f' s' => tryC1StartCode f' s' f'.auxCPU f'.mw (f'.code + 1)) 7 Bchild r2 := by
    simp [hpvBody_eq, tryC1Body, tryC1Verify, sav6, tryC1Frame, Bchild]
  have hr2_eq' : r2.toEval r = evalHPV p w x
      (.c1 R (2 ^ w) M_c1 code mw :: oracleEnv r (2 ^ w) l)
      (L + j + 1) R targetA Bchild (σM1.toCPU r) := by
    dsimp only [sav6] at hr2_eq hsav6_env
    simpa [hsav6_env, Bchild] using hr2_eq
  have hr2_ok_iff : r2.ok = (evalHPV p w x (.c1 R (2 ^ w) M_c1 code mw :: oracleEnv r (2 ^ w) l)
      (L + j + 1) R targetA Bchild (σM1.toCPU r)).ok := by
    simpa using congrArg EvalRet.ok hr2_eq'
  by_cases hr2ok : r2.ok = true
  · have hsav7_bd : FrameBounded p w T_root
        { sav6 with layerActive := false, subPhase := 7, auxCPU := r2.endCPU } :=
      tryC1Frame_bounded (la := false) cctx.eval ⟨hav, hr2_v.cpu.toOpt, cctx.mwLt⟩
        cctx.midLt.le cctx.m4 (by decide) (Nat.zero_le _)
        (by simpa [sav6, tryC1Frame] using hcode.le)
    have hsav7_cost := stepSlope_c1_cost hsav7_bd (M_c1 := M_c1) (budget := budget) rfl cctx.m4
    refine ((combineRet_ok_calls (f := sav6)
      (ev2 := evalHPV p w x (.c1 R (2 ^ w) M_c1 code mw :: oracleEnv r (2 ^ w) l)
        (L + j + 1) R targetA Bchild (σM1.toCPU r))
      (onFail := fun f' s' => tryC1StartCode f' s' f'.auxCPU f'.mw (f'.code + 1)) (rtPhase := 7)
      (Bchild := Bchild) hEval cctx.eval.hlmem
      (by simpa only [sav6, tryC1Frame] using cctx.eval.memM)
      (by simpa only [sav6, tryC1Frame] using cctx.eval.pot) hr2ok hr2_v hr2_eq'
      (by simp [sav6, tryC1Frame]) hsav6_bd (show L + j ≤ T_root by omega)
      (show Bchild < budget by omega) (by omega) hsav7_bd hsav7_cost
      (fun rt _ => by simp [hpvBody_eq, tryC1Body, tryC1Verify, sav6, tryC1Frame])).apply
      (CfgBounded.some hsav6_bd hr2_v.toRetBounded) hbody6).mono fun res ⟨hv, heq⟩ => ?_
    have hitem_eq : tryC1CodeItem p w x (oracleEnv r (2 ^ w) l) L (L + j) R targetA Bchild M_c1
        (σL.toCPU r) (σM1.toCPU r) mw code = res.toEval r := by
      simpa [tryC1CodeItem, hvc, sav6, tryC1Frame, Bchild] using heq.symm
    exact hWin res hv hitem_eq.symm
      (by simpa [tryC1CodeItem, hvc] using combineSplit_ok_of_ok (hr2_ok_iff.symm.trans hr2ok))
  · have hr2f := Bool.eq_false_iff.mpr hr2ok
    have hbody_f : hpvBody p ((((sav6, some r2), l), (w, 2 ^ w)), (x, T_root)) =
        tryC1StartCode sav6 (w, 2 ^ w) σM1 mw (code + 1) := by
      rw [hbody6]
      simp [combineRet, hr2f, sav6, tryC1Frame]
    exact (hFail (by simp [tryC1CodeItem, hvc, combineSplit, ← hr2_ok_iff, hr2f])).apply
      (CfgBounded.some hsav6_bd hr2_v.toRetBounded) hbody_f

private lemma tryC1_verifyQ_calls {B : Basis} {r w T_root M L R targetA budget M_c1 j code : ℕ}
    {p : Program B r} {x : List Bool} {l : List HPVFrame} {σL σM1 : TMCPU} {mw : WriteInfo}
    {P : HPVRet → Prop} (hEval : ∀ M' < M, EvalSpec p w x T_root M')
    (cctx : TryC1CodeCtx p w x T_root M l L R targetA budget M_c1 j σL σM1 mw)
    (hqr : L + j + 1 < R) (hcode : code < (R * 2 ^ w) ^ M_c1)
    (hcs : codeStrictInc R (2 ^ w) M_c1 code (L + j + 1) = true)
    (hWin : ∀ res : HPVRet, RetValid p w res →
      res.toEval r = tryC1CodeItem p w x (oracleEnv r (2 ^ w) l) L (L + j) R targetA
        (budget - 2 - M_c1) M_c1 (σL.toCPU r) (σM1.toCPU r) mw code →
      (tryC1CodeItem p w x (oracleEnv r (2 ^ w) l) L (L + j) R targetA
        (budget - 2 - M_c1) M_c1 (σL.toCPU r) (σM1.toCPU r) mw code).ok = true → P res)
    (hFail : (tryC1CodeItem p w x (oracleEnv r (2 ^ w) l) L (L + j) R targetA
        (budget - 2 - M_c1) M_c1 (σL.toCPU r) (σM1.toCPU r) mw code).ok = false →
      ∀ av' < 2 ^ w, SimStep p w x T_root l
        (tryC1StartCode (tryC1Frame L R targetA budget σL M_c1 j code 0 av' σM1 mw 3 true)
          (w, 2 ^ w) σM1 mw (code + 1)) P) :
    ∀ rem q av, R - (L + j + 1) - q ≤ rem → q < R - (L + j + 1) → av < 2 ^ w →
      (∀ t < q, tryC1VerifyStep p w x (oracleEnv r (2 ^ w) l) L (L + j) R (budget - 2 - M_c1)
        M_c1 code (σL.toCPU r) (σM1.toCPU r) mw t = true) →
      SimStep p w x T_root l
        (.inl (tryC1Frame L R targetA budget σL M_c1 j code q av σM1 mw 3 true,
          evalFrame (L + j + 1) (L + j + 1 + q) 0 (budget - 2 - M_c1) σM1), (w, 2 ^ w)) P
  | 0, _, _, hrem, hq, _, _ => by omega
  | rem + 1, q, av, hrem, hq, hav, hPrev => by
    set Bchild := budget - 2 - M_c1
    set fq := tryC1Frame L R targetA budget σL M_c1 j code q av σM1 mw 3 true
    have hleR := cctx.eval.leR
    have hbl := cctx.eval.budgetLe
    obtain ⟨hfq_bd, hfq_env, hancq, hcostq⟩ := tryC1Frame_c1_setup cctx code q av 3
      (by decide) (by decide) (by omega) hav hcode
    refine SimStep.bind_eval hEval cctx.eval.hlmem hfq_bd hancq (by omega) (by omega)
      (Nat.two_pow_pos w) (by omega) cctx.σM1Ok hcostq fun rl0 hrl0_v hrl0_eq => ?_
    have hrl0_eq' : rl0.toEval r = evalHPV p w x
        (.c1 R (2 ^ w) M_c1 code mw :: oracleEnv r (2 ^ w) l)
        (L + j + 1) (L + j + 1 + q) 0 Bchild (σM1.toCPU r) := by
      dsimp only [fq] at hrl0_eq hfq_env
      simpa [hfq_env, Bchild] using hrl0_eq
    refine tryC1_verifyStep_calls hEval cctx (by omega) hcode hav hrl0_v.toRetBounded hrl0_eq'
      (fun hvs av' hav' => SimStep.of_eq tryC1StartCode_tryC1Frame
        (hFail (tryC1VerifyStep_eq_false_imp p w x _ L j R targetA Bchild M_c1 _ _ mw hq hvs) av'
          hav'))
      fun hvs av' hav' => ?_
    have hprev' : ∀ t < q + 1, tryC1VerifyStep p w x (oracleEnv r (2 ^ w) l) L (L + j) R Bchild
        M_c1 code (σL.toCPU r) (σM1.toCPU r) mw t = true := fun t ht =>
      (eq_or_lt_of_le (Nat.lt_succ_iff.mp ht)).elim (· ▸ hvs) (hPrev t)
    by_cases hqn : q + 1 < R - (L + j + 1)
    · exact SimStep.of_eq (by simp [tryC1NextQ, tryC1Frame, evalFrame_eq, hqn])
        (tryC1_verifyQ_calls hEval cctx hqr hcode hcs hWin hFail rem (q + 1) av' (by omega) hqn
          hav' hprev')
    · have hvc : verifyCrossCode p w (evalHPV p w x) (oracleEnv r (2 ^ w) l) L (L + j) R Bchild
          M_c1 code (σL.toCPU r) (σM1.toCPU r) mw = true := by
        change (codeStrictInc R (2 ^ w) M_c1 code (L + j + 1) &&
          allOk (R - (L + j + 1)) (tryC1VerifyStep p w x (oracleEnv r (2 ^ w) l) L (L + j) R Bchild
            M_c1 code (σL.toCPU r) (σM1.toCPU r) mw)) = true
        rw [hcs, allOk_eq_true_iff.mpr fun t ht => hprev' t (by omega), Bool.and_self]
      exact SimStep.of_eq (by simp [tryC1NextQ, tryC1Frame, evalFrame_eq, hqn])
        (tryC1_subPhase6_calls hEval cctx hcode hav' hvc hWin
          fun hfk => SimStep.of_eq tryC1StartCode_tryC1Frame (hFail hfk av' hav'))

private lemma tryC1_codeLoop_calls {B : Basis} {r w T_root M L R targetA budget M_c1 j : ℕ}
    {p : Program B r} {x : List Bool} {l : List HPVFrame} {σL σM1 : TMCPU} {mw : WriteInfo}
    {P : HPVRet → Prop} (hEval : ∀ M' < M, EvalSpec p w x T_root M')
    (cctx : TryC1CodeCtx p w x T_root M l L R targetA budget M_c1 j σL σM1 mw)
    (hWin : ∀ res : HPVRet, RetValid p w res →
      (∃ c < (R * 2 ^ w) ^ M_c1,
        res.toEval r = tryC1CodeItem p w x (oracleEnv r (2 ^ w) l) L (L + j) R targetA
          (budget - 2 - M_c1) M_c1 (σL.toCPU r) (σM1.toCPU r) mw c ∧
        (tryC1CodeItem p w x (oracleEnv r (2 ^ w) l) L (L + j) R targetA
          (budget - 2 - M_c1) M_c1 (σL.toCPU r) (σM1.toCPU r) mw c).ok = true ∧
        firstOk ((R * 2 ^ w) ^ M_c1) (tryC1CodeItem p w x (oracleEnv r (2 ^ w) l) L (L + j) R
          targetA (budget - 2 - M_c1) M_c1 (σL.toCPU r) (σM1.toCPU r) mw) = res.toEval r) → P res)
    (hFail : (∀ c < (R * 2 ^ w) ^ M_c1, (tryC1CodeItem p w x (oracleEnv r (2 ^ w) l) L (L + j) R
        targetA (budget - 2 - M_c1) M_c1 (σL.toCPU r) (σM1.toCPU r) mw c).ok = false) →
      ∀ av' aux' mw', AuxPayload p w av' aux' mw' →
        SimStep p w x T_root l
          (tryC1Next (tryC1Frame L R targetA budget σL M_c1 j 0 0 av' aux' mw' 0 false) (w, 2 ^ w))
          P) :
    ∀ rem startCode av aux0 mw0, (R * 2 ^ w) ^ M_c1 - startCode ≤ rem →
      AuxPayload p w av aux0 mw0 →
      (∀ c' < startCode, (tryC1CodeItem p w x (oracleEnv r (2 ^ w) l) L (L + j) R targetA
        (budget - 2 - M_c1) M_c1 (σL.toCPU r) (σM1.toCPU r) mw c').ok = false) →
      SimStep p w x T_root l
        (tryC1StartCode (tryC1Frame L R targetA budget σL M_c1 j 0 0 av aux0 mw0 0 false)
          (w, 2 ^ w) σM1 mw startCode) P
  | 0, startCode, av, aux0, mw0, hrem, hpay, hPref => by
    have hge : (R * 2 ^ w) ^ M_c1 ≤ startCode := by omega
    rcases tryC1StartCode_spec (tryC1Frame L R targetA budget σL M_c1 j 0 0 av aux0 mw0 0 false)
        rfl (w, 2 ^ w) σM1 mw startCode with ⟨_, h⟩ | ⟨c, hc1, hc2, _⟩
    · exact SimStep.of_eq h (hFail (fun c' hc' => hPref c' (lt_of_lt_of_le hc' hge)) av aux0 mw0
        hpay)
    · exact absurd hc2 (not_lt_of_ge (le_trans hge hc1))
  | rem + 1, startCode, av, aux0, mw0, hrem, hpay, hPref => by
    rcases tryC1StartCode_spec (tryC1Frame L R targetA budget σL M_c1 j 0 0 av aux0 mw0 0 false)
        rfl (w, 2 ^ w) σM1 mw startCode with ⟨hno, hnxt⟩ | ⟨code, hge, hlt, hcs, hprev_cs, hgo⟩
    · exact SimStep.of_eq hnxt (hFail (fun c' hc' => (lt_or_ge c' startCode).elim (hPref c')
        fun hge' => by
          have hno' : codeStrictInc R (2 ^ w) M_c1 c' (L + j + 1) = false := by
            simpa [tryC1Frame] using hno c' hge' hc'
          simp [tryC1CodeItem, verifyCrossCode, hno']) av aux0 mw0 hpay)
    · have hpref2 : ∀ c' < code, (tryC1CodeItem p w x (oracleEnv r (2 ^ w) l) L (L + j) R targetA
          (budget - 2 - M_c1) M_c1 (σL.toCPU r) (σM1.toCPU r) mw c').ok = false := fun c' hc' =>
        (lt_or_ge c' startCode).elim (hPref c') fun hge' => by
          have hpr' : codeStrictInc R (2 ^ w) M_c1 c' (L + j + 1) = false := by
            simpa [tryC1Frame] using hprev_cs c' hge' hc'
          simp [tryC1CodeItem, verifyCrossCode, hpr']
      simp only [tryC1Frame] at hlt hcs hgo
      have hWin' : ∀ res : HPVRet, RetValid p w res →
          res.toEval r = tryC1CodeItem p w x (oracleEnv r (2 ^ w) l) L (L + j) R targetA
            (budget - 2 - M_c1) M_c1 (σL.toCPU r) (σM1.toCPU r) mw code →
          (tryC1CodeItem p w x (oracleEnv r (2 ^ w) l) L (L + j) R targetA
            (budget - 2 - M_c1) M_c1 (σL.toCPU r) (σM1.toCPU r) mw code).ok = true → P res :=
        fun res hv hreq hok => hWin res hv ⟨code, hlt, hreq, hok,
          hreq ▸ firstOk_eq_of_prefix hlt hpref2 hok⟩
      have hFail' (hfc : (tryC1CodeItem p w x (oracleEnv r (2 ^ w) l) L (L + j) R targetA
          (budget - 2 - M_c1) M_c1 (σL.toCPU r) (σM1.toCPU r) mw code).ok = false)
          (av' : ℕ) (hav' : av' < 2 ^ w) :=
        tryC1_codeLoop_calls hEval cctx hWin hFail rem (code + 1) av' σM1 mw (by omega)
          ⟨hav', cctx.σM1Ok.toOpt, cctx.mwLt⟩
          (fun c'' hc'' => (eq_or_lt_of_le (Nat.lt_succ_iff.mp hc'')).elim (· ▸ hfc) (hpref2 c''))
      refine SimStep.of_eq hgo (SimStep.of_ite (fun hRle => ?_) (fun hRle => ?_))
      · have hvc : verifyCrossCode p w (evalHPV p w x) (oracleEnv r (2 ^ w) l) L (L + j) R
            (budget - 2 - M_c1) M_c1 code (σL.toCPU r) (σM1.toCPU r) mw = true := by
          simp only [verifyCrossCode, show R - (L + j + 1) = 0 by omega, allOk_zero, Bool.and_true]
          exact hcs
        exact tryC1_subPhase6_calls hEval cctx hlt hpay.avLt hvc hWin'
          fun hfc => SimStep.of_eq tryC1StartCode_tryC1Frame (hFail' hfc av hpay.avLt)
      · exact tryC1_verifyQ_calls hEval cctx (Nat.lt_of_not_le hRle) hlt hcs hWin'
          (fun hfc av' hav' => SimStep.of_eq tryC1StartCode_tryC1Frame (hFail' hfc av' hav'))
          (R - (L + j + 1)) 0 av le_rfl (by omega) hpay.avLt (fun _ h => by omega)

/-! ### Inner `j`-loop and outer `M_c1`-loop (`tryC1_calls`) -/

private def tryC1InnerTarget {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ) (x : List Bool)
    (env : List (OracleLayer r)) (L R targetA budget M_c1 j : ℕ) (σL : CPUState r) : EvalRet r :=
  let rJ := firstOkFrom (R - L) (tryC1Item p w x env L R targetA (budget - 2 - M_c1) M_c1 σL) j
  if rJ.ok then rJ else firstOkFrom (budget - 3) (tryC1OuterFn p w x env L R targetA budget σL)
    (M_c1 + 1)

private lemma tryC1_inner_calls {B : Basis} {r w T_root M L R targetA budget M_c1 : ℕ}
    {p : Program B r} {x : List Bool} {l : List HPVFrame} {σL : TMCPU}
    (hEval : ∀ M' < M, EvalSpec p w x T_root M') (hOra : OracleSpec p w x T_root M)
    (hctx : EvalCtx p w x T_root M l L R targetA budget σL) (hLR : L < R) (hM4 : M_c1 + 4 ≤ budget)
    (hOnFail : ∀ j0 av' aux' mw', j0 + 1 = R - L → AuxPayload p w av' aux' mw' →
      SimStep p w x T_root l
        (tryC1Next (tryC1Frame L R targetA budget σL M_c1 j0 0 0 av' aux' mw' 0 false) (w, 2 ^ w))
        fun res => RetValid p w res ∧
          ((∀ j' < R - L, (tryC1Item p w x (oracleEnv r (2 ^ w) l) L R targetA
              (budget - 2 - M_c1) M_c1 (σL.toCPU r) j').ok = false) →
            res.toEval r = firstOkFrom (budget - 3)
              (tryC1OuterFn p w x (oracleEnv r (2 ^ w) l) L R targetA budget (σL.toCPU r))
              (M_c1 + 1))) :
    ∀ rem j av aux mw, (R - L) - j ≤ rem → j < R - L → AuxPayload p w av aux mw →
      (∀ j' < j, (tryC1Item p w x (oracleEnv r (2 ^ w) l) L R targetA (budget - 2 - M_c1) M_c1
        (σL.toCPU r) j').ok = false) →
      SimStep p w x T_root l
        (.inl (tryC1Frame L R targetA budget σL M_c1 j 0 0 av aux mw 0 false,
          evalFrame L (L + j) 0 (budget - 2 - M_c1) σL), (w, 2 ^ w))
        (EvalPost p w (tryC1InnerTarget p w x (oracleEnv r (2 ^ w) l) L R targetA budget M_c1 j
          (σL.toCPU r)))
  | 0, _, _, _, _, hrem, hjLt, _, _ => by omega
  | rem + 1, j, av, aux, mw, hrem, hjLt, hpay, hPref => by
    set Bchild := budget - 2 - M_c1
    set f := tryC1Frame L R targetA budget σL M_c1 j 0 0 av aux mw 0 false
    have hleR := hctx.leR
    have hbl := hctx.budgetLe
    obtain ⟨hf_bd, hf_env, hancf, hcostf⟩ := tryC1Frame_nl_setup hctx j 0 0 av 0 hpay (by omega)
      hM4 (by decide) (Nat.zero_le _) (Nat.zero_le _)
    refine SimStep.bind_eval hEval hctx.hlmem hf_bd hancf hctx.leL (by omega) (Nat.two_pow_pos w)
      (by omega) hctx.σLOk hcostf fun r1 hr1_v hr1_eq => ?_
    have hfailJ (hjf : (tryC1Item p w x (oracleEnv r (2 ^ w) l) L R targetA Bchild M_c1
        (σL.toCPU r) j).ok = false) (av' : ℕ) (aux' : TMCPU) (mw' : WriteInfo)
        (hpay' : AuxPayload p w av' aux' mw') :
        SimStep p w x T_root l
          (tryC1Next (tryC1Frame L R targetA budget σL M_c1 j 0 0 av' aux' mw' 0 false) (w, 2 ^ w))
          (EvalPost p w (tryC1InnerTarget p w x (oracleEnv r (2 ^ w) l) L R targetA budget M_c1 j
            (σL.toCPU r))) := by
      have hPref' : ∀ j' < j + 1, (tryC1Item p w x (oracleEnv r (2 ^ w) l) L R targetA Bchild M_c1
          (σL.toCPU r) j').ok = false := fun j' hj' =>
        (eq_or_lt_of_le (Nat.lt_succ_iff.mp hj')).elim (· ▸ hjf) (hPref j')
      have hrJ_eq : firstOkFrom (R - L) (tryC1Item p w x (oracleEnv r (2 ^ w) l) L R targetA
            Bchild M_c1 (σL.toCPU r)) j = firstOkFrom (R - L) (tryC1Item p w x
            (oracleEnv r (2 ^ w) l) L R targetA Bchild M_c1 (σL.toCPU r)) (j + 1) := by
        rw [firstOkFrom, ite_eq_left hjLt, ite_eq_right (by simp [hjf])]
      by_cases hjN : j + 1 < R - L
      · refine (SimStep.of_eq (by simp [tryC1Next, tryC1Frame, evalFrame_eq, hjN, Nat.add_assoc])
          (tryC1_inner_calls hEval hOra hctx hLR hM4 hOnFail rem (j + 1) av' aux' mw' (by omega)
            hjN hpay' hPref')).mono fun res ⟨hv, heq⟩ => ⟨hv, ?_⟩
        simpa only [tryC1InnerTarget, Bchild, hrJ_eq] using heq
      · refine (hOnFail j av' aux' mw' (by omega) hpay').mono fun res ⟨hv, heq⟩ => ⟨hv, ?_⟩
        have hrJ_f : (firstOkFrom (R - L) (tryC1Item p w x (oracleEnv r (2 ^ w) l) L R targetA
            (budget - 2 - M_c1) M_c1 (σL.toCPU r)) j).ok = false := by
          rw [show Bchild = budget - 2 - M_c1 from rfl] at hrJ_eq
          rw [hrJ_eq, firstOkFrom_of_ge (by omega)]
          rfl
        simp only [tryC1InnerTarget, hrJ_f, Bool.false_eq_true, ↓reduceIte]
        exact heq fun j' hj' => hPref' j' (by omega)
    refine (stepMidSplit_calls (f := f) (Bleft := Bchild) (onFail := tryC1Next)
      (onOk := fun g σM1 mw' => tryC1StartCode g (w, 2 ^ w) σM1 mw' 0) hEval hOra hctx.hlmem
      hctx.memM hctx.pot (show 4 ≤ budget by omega) (show Bchild < budget by omega) (by omega) hr1_v
      (by simpa only [f, tryC1Frame, Bchild] using (hf_env ▸ hr1_eq)) (by simp [f, tryC1Frame])
      hf_bd (show L + j ≤ T_root by omega) rfl
      (fun aM rm _ _ => by simp [hpvBody_eq, tryC1Body, tryC1Mid, f, tryC1Frame])
      (fun aM rora _ _ => by simp [hpvBody_eq, tryC1Body, tryC1Mid, f, tryC1Frame])
      (fun hsm f' hc => SimStep.of_eq (tryC1Next_congr (g := tryC1Frame L R targetA budget σL M_c1 j
          0 0 f'.auxVal f'.auxCPU f'.mw 0 false) hc.kind hc.L hc.R hc.targetA hc.budget hc.σL hc.i
          hc.j hc.auxBool rfl rfl rfl)
        (hfailJ (by
          simp only [f, tryC1Frame] at hsm
          simp only [tryC1Item, hsm, Option.elim_none, EvalRet.fail_ok])
          f'.auxVal f'.auxCPU f'.mw hc.payload))
      fun f' σM1 mw' hc hσ1 hmw1 hsm => ?_).apply (CfgBounded.some hf_bd hr1_v.toRetBounded)
      (by simp [hpvBody_eq, tryC1Body, tryC1Mid, f, tryC1Frame, evalFrame_eq, Bchild])
    have hsm' : stepMidSplit p w (evalHPV p w x) (oracleHPV p w x (oracleEnv r (2 ^ w) l))
        (oracleEnv r (2 ^ w) l) L (L + j) Bchild (σL.toCPU r) = some (σM1.toCPU r, mw') := hsm
    refine SimStep.of_eq (tryC1StartCode_congr (g := tryC1Frame L R targetA budget σL M_c1 j 0 0
        f'.auxVal f'.auxCPU f'.mw 0 false) hc.kind hc.L hc.R hc.targetA hc.budget hc.σL hc.i hc.j
        hc.auxBool rfl rfl rfl)
      (tryC1_codeLoop_calls hEval ⟨hctx, hσ1, hmw1, by omega, hM4⟩
        (fun res hv ⟨_, _, hfeq, hcok, hceq⟩ => ⟨hv, ?_⟩)
        (fun hAll => hfailJ (by
          by_contra hok
          obtain ⟨c, hc', _, hokc⟩ := firstOk_spec
            (by simpa [tryC1Item, hsm'] using Bool.eq_true_of_not_eq_false hok)
          exact Bool.false_ne_true ((hAll c hc').symm.trans hokc)))
        ((R * 2 ^ w) ^ M_c1) 0 f'.auxVal f'.auxCPU f'.mw le_rfl hc.payload (fun _ h => by omega))
    have hitem : tryC1Item p w x (oracleEnv r (2 ^ w) l) L R targetA (budget - 2 - M_c1) M_c1
        (σL.toCPU r) j = res.toEval r := by
      simp only [tryC1Item, show Bchild = budget - 2 - M_c1 from rfl] at hsm' ⊢
      rw [hsm']
      exact hceq
    have hok : res.ok = true := by simpa [← hfeq] using hcok
    rw [tryC1InnerTarget, firstOkFrom, ite_eq_left hjLt, hitem]
    simp [hok]

private lemma tryC1_calls_aux {B : Basis} {r w T_root M L R targetA budget : ℕ} {p : Program B r}
    {x : List Bool} {l : List HPVFrame} {σL : TMCPU}
    (hEval : ∀ M' < M, EvalSpec p w x T_root M') (hOra : OracleSpec p w x T_root M)
    (hctx : EvalCtx p w x T_root M l L R targetA budget σL) (hL2 : L + 2 ≤ R) (hB4 : 4 ≤ budget) :
    ∀ rem M_c1 av aux mw, (budget - 3) - M_c1 ≤ rem → M_c1 + 4 ≤ budget → AuxPayload p w av aux mw →
      SimStep p w x T_root l
        (.inl (tryC1Frame L R targetA budget σL M_c1 0 0 0 av aux mw 0 false,
          evalFrame L L 0 (budget - 2 - M_c1) σL), (w, 2 ^ w))
        (EvalPost p w (firstOkFrom (budget - 3)
          (tryC1OuterFn p w x (oracleEnv r (2 ^ w) l) L R targetA budget (σL.toCPU r)) M_c1))
  | 0, _, _, _, _, hrem, hM4, _ => by omega
  | rem + 1, M_c1, av, aux, mw, hrem, hM4, hpay => by
    have hOnFail : ∀ j0 av' aux' mw', j0 + 1 = R - L → AuxPayload p w av' aux' mw' →
        SimStep p w x T_root l
          (tryC1Next (tryC1Frame L R targetA budget σL M_c1 j0 0 0 av' aux' mw' 0 false) (w, 2 ^ w))
          fun res => RetValid p w res ∧
            ((∀ j' < R - L, (tryC1Item p w x (oracleEnv r (2 ^ w) l) L R targetA
                (budget - 2 - M_c1) M_c1 (σL.toCPU r) j').ok = false) →
              res.toEval r = firstOkFrom (budget - 3)
                (tryC1OuterFn p w x (oracleEnv r (2 ^ w) l) L R targetA budget (σL.toCPU r))
                (M_c1 + 1)) := fun j0 av' aux' mw' hj0 hpay' => by
      by_cases hMN : M_c1 + 1 < budget - 3
      · have hB2 : 2 ≤ budget - 2 - (M_c1 + 1) := by omega
        exact (SimStep.of_eq (by simp [tryC1Next, tryC1Frame, evalFrame_eq,
            show ¬ (j0 + 1 < R - L) by omega, hMN, hB2])
          (tryC1_calls_aux hEval hOra hctx hL2 hB4 rem (M_c1 + 1) av' aux' mw' (by omega)
            (by omega) hpay')).mono fun _ ⟨hv, heq⟩ => ⟨hv, fun _ => heq⟩
      · exact (SimStep.of_eq (by simp [tryC1Next, tryC1Frame,
            show ¬ (j0 + 1 < R - L) by omega, hMN])
          (SimStep.ret_fail hctx.cost_le (firstOkFrom_of_ge (by omega)))).mono
            fun _ ⟨hv, heq⟩ => ⟨hv, fun _ => heq⟩
    refine (SimStep.of_eq (by simp) (tryC1_inner_calls hEval hOra hctx (by omega) hM4 hOnFail
      (R - L) 0 av aux mw le_rfl (by omega) hpay (fun _ h => by omega))).mono fun res ⟨hv, heq⟩ =>
      ⟨hv, ?_⟩
    have hrJ_eq := firstOk_eq_firstOkFrom (n := R - L) (fun j _ => tryC1Item_fail_eq p w x
      (oracleEnv r (2 ^ w) l) L R targetA (budget - 2 - M_c1) M_c1 (σL.toCPU r) j) 0 (Nat.zero_le _)
      (fun _ h => by omega)
    rw [heq, firstOkFrom, ite_eq_left (by omega)]
    simp [tryC1InnerTarget, tryC1OuterFn, show ¬ (budget - 2 - M_c1 < 2) by omega, hrJ_eq]

/-- Lower `tryC1Start` on `evalFrame L R targetA budget σL` to `tryC1`. -/
theorem tryC1_calls {B : Basis} {r w T_root M L R targetA budget : ℕ} {p : Program B r}
    {x : List Bool} {l : List HPVFrame} {σL : TMCPU}
    (hEval : ∀ M' < M, EvalSpec p w x T_root M') (hOra : OracleSpec p w x T_root M)
    (hctx : EvalCtx p w x T_root M l L R targetA budget σL) (hL2 : L + 2 ≤ R) :
    SimStep p w x T_root l (tryC1Start (evalFrame L R targetA budget σL) (w, 2 ^ w))
      (EvalPost p w (tryC1 p w (evalHPV p w x) (oracleHPV p w x (oracleEnv r (2 ^ w) l))
        (oracleEnv r (2 ^ w) l) L R targetA budget (σL.toCPU r))) := by
  by_cases hB4 : 4 ≤ budget
  · refine (SimStep.of_eq (by simp [tryC1Start, tryC1Frame, tryC1Init, evalFrame_eq, hL2, hB4])
      (tryC1_calls_aux hEval hOra hctx hL2 hB4 (budget - 3) 0 0 TMCPU.defaultCPU WriteInfo.none
        le_rfl (by omega) AuxPayload.default)).mono fun res ⟨hv, heq⟩ => ⟨hv, ?_⟩
    have hf_fail : ∀ M' < budget - 3,
        (tryC1OuterFn p w x (oracleEnv r (2 ^ w) l) L R targetA budget (σL.toCPU r) M').ok = false →
        tryC1OuterFn p w x (oracleEnv r (2 ^ w) l) L R targetA budget (σL.toCPU r) M' =
          EvalRet.fail := fun M' _ h => by
      unfold tryC1OuterFn at h ⊢
      dsimp only at h ⊢
      split_ifs at h ⊢
      · rfl
      · exact firstOk_fail_eq (fun j _ => tryC1Item_fail_eq p w x _ L R targetA _ M' _ j) h
    rw [heq]
    unfold tryC1
    exact (firstOk_eq_firstOkFrom hf_fail 0 (Nat.zero_le _) (fun _ h => by omega)).symm
  · exact SimStep.of_eq (by simp [tryC1Start, evalFrame_eq, hB4])
      (SimStep.ret_fail hctx.cost_le (by simp [tryC1, show budget - 3 = 0 by omega]))

end Cslib.WordRAM.HPV
