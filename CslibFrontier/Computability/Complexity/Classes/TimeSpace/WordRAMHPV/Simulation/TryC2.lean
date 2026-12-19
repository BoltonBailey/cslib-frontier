/-
Copyright (c) 2026 Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nick L. Leppelmeier, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Simulation.Base
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Simulation.Core
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Simulation.MidSplit
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMHPV.Simulation.TryC1

/-!
# Case 2 budget-split search simulation (`tryC2`)

Proves `Cslib.WordRAM.HPV.tryC2_calls`, lowering `tryC2Start` / `tryC2Body` (including fallback to
`tryC1Start`) to `tryC2OrC1`.
-/

public section

namespace Cslib.WordRAM.HPV

open Cslib.WordRAM Turing.MultiTapeTM Turing.MultiTapeTM.CallStack

private def tryC2Item {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ) (x : List Bool)
    (env : List (OracleLayer r)) (L R targetA budget B1 : ℕ) (σL : CPUState r) (j : ℕ) :
    EvalRet r :=
  let B2 := budget - 2 - B1
  (stepMidSplit p w (evalHPV p w x) (oracleHPV p w x env) env L (L + j) B1 σL).elim
    EvalRet.fail fun sm =>
      combineSplit (evalHPV p w x) env L (L + j) targetA B1 σL sm.2
        (evalHPV p w x (.c2 L (L + j) B1 σL sm.2 :: env) (L + j + 1) R targetA B2 sm.1)

private def tryC2OuterFn {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ) (x : List Bool)
    (env : List (OracleLayer r)) (L R targetA budget : ℕ) (σL : CPUState r) (i' : ℕ) :
    EvalRet r :=
  let B1 := i' + 2
  if budget - 2 - B1 < 2 then EvalRet.fail else
    firstOk (R - L) (tryC2Item p w x env L R targetA budget B1 σL)

private def tryC2TailTarget {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ) (x : List Bool)
    (env : List (OracleLayer r)) (L R targetA budget i : ℕ) (σL : CPUState r) : EvalRet r :=
  let rI := firstOkFrom (budget - 3) (tryC2OuterFn p w x env L R targetA budget σL) i
  if rI.ok then rI else tryC1 p w (evalHPV p w x) (oracleHPV p w x env) env L R targetA budget σL

private def tryC2InnerTarget {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ) (x : List Bool)
    (env : List (OracleLayer r)) (L R targetA budget i j : ℕ) (σL : CPUState r) : EvalRet r :=
  let rJ := firstOkFrom (R - L) (tryC2Item p w x env L R targetA budget (i + 2) σL) j
  if rJ.ok then rJ else tryC2TailTarget p w x env L R targetA budget (i + 1) σL

private def tryC2Frame (L R targetA budget : ℕ) (σL : TMCPU) (i j av : ℕ)
    (aux : TMCPU) (mw : WriteInfo) (subPhase : ℕ := 0) (layerActive : Bool := false) :
    HPVFrame :=
  ⟨1, L, R, targetA, budget, σL, layerActive, subPhase, i, j, 0, 0, aux, mw, av, false⟩

private lemma tryC2Item_fail_eq {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ) (x : List Bool)
    (env : List (OracleLayer r)) (L R targetA budget B1 : ℕ) (σL : CPUState r) (j : ℕ)
    (h : (tryC2Item p w x env L R targetA budget B1 σL j).ok = false) :
    tryC2Item p w x env L R targetA budget B1 σL j = EvalRet.fail := by
  unfold tryC2Item at h ⊢
  cases hsm : stepMidSplit p w (evalHPV p w x) (oracleHPV p w x env) env L (L + j) B1 σL with
  | none => rfl
  | some sm =>
    simp only [hsm, Option.elim_some, combineSplit] at h ⊢
    split_ifs at h ⊢ <;> simp_all

private lemma tryC2Frame_bounded {B : Basis} {r w T_root M L R targetA budget i j av sp : ℕ}
    {p : Program B r} {x : List Bool} {l : List HPVFrame} {σL aux : TMCPU} {mw : WriteInfo}
    {la : Bool} (hctx : EvalCtx p w x T_root M l L R targetA budget σL)
    (hpay : AuxPayload p w av aux mw) (hj : L + j ≤ R) (hi : i + 6 ≤ budget)
    (hsp : sp ≤ 7 := by decide) :
    FrameBounded p w T_root (tryC2Frame L R targetA budget σL i j av aux mw sp la) := by
  refine ⟨by simp [tryC2Frame], hctx.leL, hctx.leR, hctx.targetALt, hctx.budgetLe,
    fun _ => hctx.σLOk.validRegs, hctx.σLOk.wordsLt, hctx.σLOk.regsLen, hsp, ?_,
    le_trans (by omega : j ≤ R) hctx.leR, Nat.zero_le _, Nat.zero_le _, hpay.auxOk, hpay.mwLt,
    hpay.avLt, fun _ => ⟨hj, by
      simp only [tryC2Frame]
      omega⟩, (fun h => by cases h)⟩
  simp only [tryC2Frame]
  have hbl := hctx.budgetLe
  split_ifs
  · omega
  · exact le_trans (by omega) (le_max_right _ _)

private lemma tryC2Next_congr {f g : HPVFrame} (hk : f.kind = g.kind) (hL : f.L = g.L)
    (hR : f.R = g.R) (hT : f.targetA = g.targetA) (hB : f.budget = g.budget)
    (hS : f.σL = g.σL) (hI : f.i = g.i) (hJ : f.j = g.j) (hAB : f.auxBool = g.auxBool)
    (hCode : f.code = g.code) (hQ : f.q = g.q)
    (hav : f.auxVal = g.auxVal) (hac : f.auxCPU = g.auxCPU) (hmw : f.mw = g.mw) {s : ℕ × ℕ} :
    tryC2Next f s = tryC2Next g s := by
  cases f
  cases g
  dsimp only at *
  subst_vars
  rfl

private lemma tryC2_inner_midOk_calls {B : Basis} {r w T_root M L R targetA budget i j av : ℕ}
    {p : Program B r} {x : List Bool} {l : List HPVFrame} {σL σM1 : TMCPU} {mw' : WriteInfo}
    (hEval : ∀ M' < M, EvalSpec p w x T_root M')
    (hctx : EvalCtx p w x T_root M l L R targetA budget σL)
    (hjLt : j < R - L) (hσ1 : CPUBounded p w σM1) (hmww' : mw'.WordsLt w) (hi6 : i + 6 ≤ budget)
    (hav : av < 2 ^ w)
    (hsm_eq : stepMidSplit p w (evalHPV p w x) (oracleHPV p w x (oracleEnv r (2 ^ w) l))
      (oracleEnv r (2 ^ w) l) L (L + j) (i + 2) (σL.toCPU r) = some (σM1.toCPU r, mw'))
    (hOnFail : (tryC2Item p w x (oracleEnv r (2 ^ w) l) L R targetA budget (i + 2)
        (σL.toCPU r) j).ok = false →
      SimStep p w x T_root l
        (tryC2Next (tryC2Frame L R targetA budget σL i j av σM1 mw') (w, 2 ^ w))
        (EvalPost p w (tryC2InnerTarget p w x (oracleEnv r (2 ^ w) l) L R targetA budget i j
          (σL.toCPU r)))) :
    SimStep p w x T_root l
      (.inl (tryC2Frame L R targetA budget σL i j av σM1 mw' 3 true,
        evalFrame (L + j + 1) R targetA (budget - 2 - (i + 2)) σM1), (w, 2 ^ w))
      (EvalPost p w (tryC2InnerTarget p w x (oracleEnv r (2 ^ w) l) L R targetA budget i j
        (σL.toCPU r))) := by
  set B2 := budget - 2 - (i + 2)
  set sav3 := tryC2Frame L R targetA budget σL i j av σM1 mw' 3 true
  have hsav3_bd : FrameBounded p w T_root sav3 :=
    tryC2Frame_bounded (sp := 3) (la := true) hctx ⟨hav, hσ1.toOpt, hmww'⟩ (by omega) hi6
  have hsav3_env : oracleEnv r (2 ^ w) (sav3 :: l) = .c2 L (L + j) (i + 2) (σL.toCPU r) mw' ::
      oracleEnv r (2 ^ w) l := oracleEnv_cons_layer r (2 ^ w) (by simp [sav3, tryC2Frame])
    (HPVFrame.toLayer?_of_c2 r (2 ^ w) rfl rfl) l
  have hstep_s2 := stepSlope_nonC1_cost hsav3_bd (by simp [sav3, tryC2Frame])
    (show (B2 + (i + 2)) + 2 ≤ budget by omega) (by decide)
  have hPot := hctx.pot
  have hmemM := hctx.memM
  have hleR := hctx.leR
  have hbl := hctx.budgetLe
  rw [Nat.mul_add] at hstep_s2 hPot
  have hM3 : 2 * (B2 + ancFree (oracleEnv r (2 ^ w) (sav3 :: l))) < M := by
    rw [hsav3_env]
    simp only [ancFree_cons_c2]
    omega
  have hPot3 : cost encHPVFrame (sav3 :: l) +
      stepSlope p w T_root * (B2 + ancFree (oracleEnv r (2 ^ w) (sav3 :: l))) ≤
      nRootCap p w T_root := by
    rw [cost_cons, hsav3_env, ancFree_cons_c2, Nat.mul_add, Nat.mul_add]
    omega
  refine SimStep.bind_eval hEval hctx.hlmem hsav3_bd hM3 (by omega) hleR hctx.targetALt (by omega)
    hσ1 hPot3 fun r2 hr2_v hr2_eq => ?_
  have hbody3 : hpvBody p ((((sav3, some r2), l), (w, 2 ^ w)), (x, T_root)) =
      combineRet sav3 (w, 2 ^ w) tryC2Next 4 (i + 2) r2 := by
    simp [hpvBody_eq, tryC2Body, sav3, tryC2Frame, combineRet]
  have hr2_ok_iff : r2.ok = (evalHPV p w x (.c2 L (L + j) (i + 2) (σL.toCPU r) mw' ::
      oracleEnv r (2 ^ w) l) (L + j + 1) R targetA B2 (σM1.toCPU r)).ok := by
    simpa [hsav3_env] using congrArg EvalRet.ok hr2_eq
  by_cases hr2ok : r2.ok = true
  · have hsav4_bd : FrameBounded p w T_root
        { sav3 with layerActive := false, subPhase := 4, auxCPU := r2.endCPU } :=
      tryC2Frame_bounded (sp := 4) (la := false) hctx ⟨hav, hr2_v.cpu.toOpt, hmww'⟩
        (show L + j ≤ R by omega) hi6
    refine ((combineRet_ok_calls (f := sav3)
      (ev2 := evalHPV p w x (.c2 L (L + j) (i + 2) (σL.toCPU r) mw' :: oracleEnv r (2 ^ w) l)
        (L + j + 1) R targetA B2 (σM1.toCPU r))
      (onFail := tryC2Next) (rtPhase := 4) (Bchild := i + 2)
      hEval hctx.hlmem (by simpa only [sav3, tryC2Frame] using hctx.memM)
      (by simpa only [sav3, tryC2Frame] using hctx.pot) hr2ok hr2_v
      (by simpa [hsav3_env] using hr2_eq) (by simp [sav3, tryC2Frame]) hsav3_bd
      (show L + j ≤ T_root by omega) (show i + 2 < budget by omega) (by omega) hsav4_bd
      (stepSlope_nonC1_cost hsav4_bd (by simp [sav3, tryC2Frame])
        (by simpa only [sav3, tryC2Frame] using (show i + 2 + 1 ≤ budget by omega)) le_rfl)
      (fun rt _ => by simp [hpvBody_eq, tryC2Body, sav3, tryC2Frame])).apply
      (CfgBounded.some hsav3_bd hr2_v.toRetBounded) hbody3).mono fun res ⟨hv, heq⟩ => ⟨hv, ?_⟩
    have hitem_eq : tryC2Item p w x (oracleEnv r (2 ^ w) l) L R targetA budget (i + 2)
        (σL.toCPU r) j = res.toEval r := by
      simpa [tryC2Item, hsm_eq, sav3, tryC2Frame, B2] using heq.symm
    have hres_ok : (tryC2Item p w x (oracleEnv r (2 ^ w) l) L R targetA budget (i + 2)
        (σL.toCPU r) j).ok = true := by
      simpa [hitem_eq, heq] using combineSplit_ok_of_ok (hr2_ok_iff.symm.trans hr2ok)
    simp only [tryC2InnerTarget]
    rw [firstOkFrom, ite_eq_left hjLt, ite_eq_left hres_ok, hitem_eq,
      ite_eq_left (hitem_eq ▸ hres_ok)]
  · exact (hOnFail (by simp [tryC2Item, hsm_eq, combineSplit, ← hr2_ok_iff,
      Bool.eq_false_iff.mpr hr2ok, B2])).apply (CfgBounded.some hsav3_bd hr2_v.toRetBounded)
      (by rw [hbody3, combineRet, ite_eq_left (by simp [hr2ok])]
          exact tryC2Next_congr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

private lemma tryC2_inner_calls {B : Basis} {r w T_root M L R targetA budget i : ℕ}
    {p : Program B r} {x : List Bool} {l : List HPVFrame} {σL : TMCPU}
    (hEval : ∀ M' < M, EvalSpec p w x T_root M') (hOra : OracleSpec p w x T_root M)
    (hctx : EvalCtx p w x T_root M l L R targetA budget σL) (hL2 : L + 2 ≤ R) (hi6 : i + 6 ≤ budget)
    (hOuterNext : ∀ j0 av' aux' mw', j0 + 1 = R - L → AuxPayload p w av' aux' mw' →
      SimStep p w x T_root l
        (tryC2Next (tryC2Frame L R targetA budget σL i j0 av' aux' mw') (w, 2 ^ w))
        fun res => RetValid p w res ∧
          ((∀ j' < R - L, (tryC2Item p w x (oracleEnv r (2 ^ w) l) L R targetA budget (i + 2)
              (σL.toCPU r) j').ok = false) →
            res.toEval r = tryC2TailTarget p w x (oracleEnv r (2 ^ w) l) L R targetA budget
              (i + 1) (σL.toCPU r))) :
    ∀ rem j av aux mw, (R - L) - j ≤ rem → j < R - L → AuxPayload p w av aux mw →
      (∀ j' < j, (tryC2Item p w x (oracleEnv r (2 ^ w) l) L R targetA budget (i + 2)
        (σL.toCPU r) j').ok = false) →
      SimStep p w x T_root l
        (.inl (tryC2Frame L R targetA budget σL i j av aux mw,
          evalFrame L (L + j) 0 (i + 2) σL), (w, 2 ^ w))
        (EvalPost p w (tryC2InnerTarget p w x (oracleEnv r (2 ^ w) l) L R targetA budget i j
          (σL.toCPU r)))
  | 0, _, _, _, _, hrem, hjLt, _, _ => by omega
  | rem + 1, j, av, aux, mw, hrem, hjLt, hpay, hPref => by
    set f := tryC2Frame L R targetA budget σL i j av aux mw
    have hf_bd : FrameBounded p w T_root f := tryC2Frame_bounded hctx hpay (by omega) hi6
    have hf_env : oracleEnv r (2 ^ w) (f :: l) = oracleEnv r (2 ^ w) l :=
      oracleEnv_cons_nonLayer r (2 ^ w) (by simp [f, tryC2Frame])
        (HPVFrame.toLayer?_of_inactive r (2 ^ w) rfl) l
    have hstep_b1 := stepSlope_nonC1_cost hf_bd (by simp [f, tryC2Frame])
      (show i + 2 + 1 ≤ budget by omega) le_rfl
    have hPot := hctx.pot
    have hmemM := hctx.memM
    have hleR := hctx.leR
    have hbl := hctx.budgetLe
    rw [Nat.mul_add] at hPot
    have hf_M : 2 * (i + 2 + ancFree (oracleEnv r (2 ^ w) (f :: l))) < M := by
      rw [hf_env]
      omega
    have hf_Pot : cost encHPVFrame (f :: l) +
        stepSlope p w T_root * (i + 2 + ancFree (oracleEnv r (2 ^ w) (f :: l))) ≤
        nRootCap p w T_root := by
      rw [hf_env, cost_cons, Nat.mul_add]
      omega
    refine SimStep.bind_eval hEval hctx.hlmem hf_bd hf_M hctx.leL (by omega) (Nat.two_pow_pos w)
      (by omega) hctx.σLOk hf_Pot fun r1 hr1_v hr1_eq => ?_
    have hOnFail (av' : ℕ) (aux' : TMCPU) (mw' : WriteInfo) (hpay' : AuxPayload p w av' aux' mw')
        (hjf : (tryC2Item p w x (oracleEnv r (2 ^ w) l) L R targetA budget (i + 2)
          (σL.toCPU r) j).ok = false) :
        SimStep p w x T_root l
          (tryC2Next (tryC2Frame L R targetA budget σL i j av' aux' mw') (w, 2 ^ w))
          (EvalPost p w (tryC2InnerTarget p w x (oracleEnv r (2 ^ w) l) L R targetA budget i j
            (σL.toCPU r))) := by
      have hPref' : ∀ j' < j + 1, (tryC2Item p w x (oracleEnv r (2 ^ w) l) L R targetA budget
          (i + 2) (σL.toCPU r) j').ok = false := fun j' hj' =>
        (eq_or_lt_of_le (Nat.lt_succ_iff.mp hj')).elim (· ▸ hjf) (hPref j')
      have hrJ_eq : firstOkFrom (R - L) (tryC2Item p w x (oracleEnv r (2 ^ w) l) L R targetA
            budget (i + 2) (σL.toCPU r)) j = firstOkFrom (R - L) (tryC2Item p w x
            (oracleEnv r (2 ^ w) l) L R targetA budget (i + 2) (σL.toCPU r)) (j + 1) := by
        rw [firstOkFrom, ite_eq_left hjLt, ite_eq_right (by simp [hjf])]
      by_cases hj1 : j + 1 < R - L
      · refine (SimStep.of_eq (by simp [tryC2Next, tryC2Frame, evalFrame_eq, hj1, Nat.add_assoc])
          (tryC2_inner_calls hEval hOra hctx hL2 hi6 hOuterNext rem (j + 1) av' aux' mw'
            (by omega) hj1 hpay' hPref')).mono fun res ⟨hv, heq⟩ => ⟨hv, ?_⟩
        simpa only [tryC2InnerTarget, hrJ_eq] using heq
      · refine (hOuterNext j av' aux' mw' (by omega) hpay').mono fun res ⟨hv, heq⟩ => ⟨hv, ?_⟩
        have hrJ_f : (firstOkFrom (R - L) (tryC2Item p w x (oracleEnv r (2 ^ w) l) L R targetA
            budget (i + 2) (σL.toCPU r)) j).ok = false := by
          rw [hrJ_eq, firstOkFrom_of_ge (by omega)]
          rfl
        simp only [tryC2InnerTarget, hrJ_f, Bool.false_eq_true, ↓reduceIte]
        exact heq fun j' hj' => hPref' j' (by omega)
    refine (stepMidSplit_calls (f := f) (Bleft := i + 2) (onFail := tryC2Next)
      (onOk := fun g σM1 mw' =>
        (.inl ({ g with layerActive := true, subPhase := 3, auxCPU := σM1, mw := mw' },
          evalFrame (L + j + 1) R targetA (budget - 2 - (i + 2)) σM1), (w, 2 ^ w)))
      hEval hOra hctx.hlmem hctx.memM hctx.pot (show 4 ≤ budget by omega)
      (show i + 2 < budget by omega) (by omega) hr1_v
      (by simpa only [f, tryC2Frame] using (hf_env ▸ hr1_eq)) (by simp [f, tryC2Frame]) hf_bd
      (show L + j ≤ T_root by omega) rfl
      (fun aM rm _ _ => by simp [hpvBody_eq, tryC2Body, f, tryC2Frame, evalFrame_eq])
      (fun aM rora _ _ => by simp [hpvBody_eq, tryC2Body, f, tryC2Frame, evalFrame_eq])
      (fun hsm f' hc => SimStep.of_eq (tryC2Next_congr (g := tryC2Frame L R targetA budget σL i j
          f'.auxVal f'.auxCPU f'.mw) hc.kind hc.L hc.R hc.targetA hc.budget hc.σL hc.i hc.j
          hc.auxBool hc.code hc.q rfl rfl rfl)
        (hOnFail f'.auxVal f'.auxCPU f'.mw hc.payload (by
          dsimp only [f, tryC2Frame] at hsm
          simp [tryC2Item, hsm])))
      fun f' σM1 mw' hc hσ1 hmw1 hsm => SimStep.of_eq (by
        have hfr : { f' with layerActive := true, subPhase := 3, auxCPU := σM1, mw := mw' } =
            tryC2Frame L R targetA budget σL i j f'.auxVal σM1 mw' 3 true := by
          cases f'
          rcases hc with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, _⟩
          simp only [f, tryC2Frame] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 ⊢
          simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
        rw [hfr])
        (tryC2_inner_midOk_calls hEval hctx hjLt hσ1 hmw1 hi6 hc.payload.avLt hsm
          (hOnFail f'.auxVal σM1 mw' ⟨hc.payload.avLt, hσ1.toOpt, hmw1⟩))).apply
      (CfgBounded.some hf_bd hr1_v.toRetBounded)
      (by simp [hpvBody_eq, tryC2Body, f, tryC2Frame, evalFrame_eq])

private lemma tryC2_calls_aux {B : Basis} {r w T_root M L R targetA budget : ℕ} {p : Program B r}
    {x : List Bool} {l : List HPVFrame} {σL : TMCPU}
    (hEval : ∀ M' < M, EvalSpec p w x T_root M') (hOra : OracleSpec p w x T_root M)
    (hctx : EvalCtx p w x T_root M l L R targetA budget σL) (hL2 : L + 2 ≤ R) (hB6 : 6 ≤ budget) :
    ∀ rem i av aux mw, (budget - 3) - i ≤ rem → i + 6 ≤ budget → AuxPayload p w av aux mw →
      SimStep p w x T_root l
        (.inl (tryC2Frame L R targetA budget σL i 0 av aux mw, evalFrame L L 0 (i + 2) σL),
          (w, 2 ^ w))
        (EvalPost p w (tryC2TailTarget p w x (oracleEnv r (2 ^ w) l) L R targetA budget i
          (σL.toCPU r)))
  | 0, _, _, _, _, hrem, hi6, _ => by omega
  | rem + 1, i, av, aux, mw, hrem, hi6, hpay => by
    have hOuterNext : ∀ j0 av' aux' mw', j0 + 1 = R - L → AuxPayload p w av' aux' mw' →
        SimStep p w x T_root l
          (tryC2Next (tryC2Frame L R targetA budget σL i j0 av' aux' mw') (w, 2 ^ w))
          fun res => RetValid p w res ∧
            ((∀ j' < R - L, (tryC2Item p w x (oracleEnv r (2 ^ w) l) L R targetA budget (i + 2)
                (σL.toCPU r) j').ok = false) →
              res.toEval r = tryC2TailTarget p w x (oracleEnv r (2 ^ w) l) L R targetA budget
                (i + 1) (σL.toCPU r)) := fun j0 av' aux' mw' hj0 hpay' => by
      by_cases hIN : i + 1 < budget - 3 ∧ 2 ≤ budget - 2 - (i + 3)
      · exact (SimStep.of_eq (by simp [tryC2Next, tryC2Frame, evalFrame_eq,
            show ¬ (j0 + 1 < R - L) by omega, hIN.1, hIN.2])
          (tryC2_calls_aux hEval hOra hctx hL2 hB6 rem (i + 1) av' aux' mw' (by omega)
            (by omega) hpay')).mono fun _ ⟨hv, heq⟩ => ⟨hv, fun _ => heq⟩
      · have hfailTail : firstOkFrom (budget - 3)
            (tryC2OuterFn p w x (oracleEnv r (2 ^ w) l) L R targetA budget (σL.toCPU r)) (i + 1) =
            EvalRet.fail := firstOkFrom_fail_of_forall (fun i' hi' _ => by
              simp [tryC2OuterFn, show budget - 2 - (i' + 2) < 2 by omega])
            ((budget - 3) - (i + 1)) le_rfl
        refine (SimStep.of_eq (by simp [tryC2Next, tryC2Frame, evalFrame_eq,
            show ¬ (j0 + 1 < R - L) by omega, hIN, tryC1Start, tryC1Init])
          (tryC1_calls hEval hOra hctx hL2)).mono fun _ ⟨hv, heq⟩ => ⟨hv, fun _ => ?_⟩
        simp [tryC2TailTarget, hfailTail, heq]
    refine (SimStep.of_eq (by simp) (tryC2_inner_calls hEval hOra hctx hL2 hi6 hOuterNext (R - L)
      0 av aux mw le_rfl (by omega) hpay (fun _ h => by omega))).mono fun res ⟨hv, heq⟩ => ⟨hv, ?_⟩
    have hrJ_eq := firstOk_eq_firstOkFrom (n := R - L) (fun j _ => tryC2Item_fail_eq p w x
      (oracleEnv r (2 ^ w) l) L R targetA budget (i + 2) (σL.toCPU r) j) 0 (Nat.zero_le _)
      (fun _ h => by omega)
    have hstep : firstOkFrom (budget - 3)
        (tryC2OuterFn p w x (oracleEnv r (2 ^ w) l) L R targetA budget (σL.toCPU r)) i =
        let rJ := firstOkFrom (R - L)
          (tryC2Item p w x (oracleEnv r (2 ^ w) l) L R targetA budget (i + 2) (σL.toCPU r)) 0
        if rJ.ok then rJ else firstOkFrom (budget - 3)
          (tryC2OuterFn p w x (oracleEnv r (2 ^ w) l) L R targetA budget (σL.toCPU r)) (i + 1) := by
      rw [firstOkFrom, ite_eq_left (by omega)]
      simp only [tryC2OuterFn, show ¬ (budget - 2 - (i + 2) < 2) by omega, ↓reduceIte, hrJ_eq]
    rw [heq]
    simp only [tryC2InnerTarget, tryC2TailTarget, hstep]
    split_ifs <;> rfl

/-- Lower `tryC2Start` on `evalFrame L R targetA budget σL` to `tryC2OrC1`. -/
theorem tryC2_calls {B : Basis} {r w T_root M L R targetA budget : ℕ} {p : Program B r}
    {x : List Bool} {l : List HPVFrame} {σL : TMCPU}
    (hEval : ∀ M' < M, EvalSpec p w x T_root M') (hOra : OracleSpec p w x T_root M)
    (hctx : EvalCtx p w x T_root M l L R targetA budget σL) :
    SimStep p w x T_root l (tryC2Start (evalFrame L R targetA budget σL) (w, 2 ^ w))
      (EvalPost p w (tryC2OrC1 p w x (oracleEnv r (2 ^ w) l) L R targetA budget (σL.toCPU r))) := by
  by_cases hL2 : L + 2 ≤ R
  · by_cases hB6 : 6 ≤ budget
    · refine (SimStep.of_eq (by simp [tryC2Start, tryC2Frame, tryC2Init, evalFrame_eq, hL2, hB6])
        (tryC2_calls_aux hEval hOra hctx hL2 hB6 (budget - 3) 0 0 TMCPU.defaultCPU WriteInfo.none
          le_rfl (by omega) AuxPayload.default)).mono fun res ⟨hv, heq⟩ => ⟨hv, ?_⟩
      have hf_fail : ∀ i' < budget - 3,
          (tryC2OuterFn p w x (oracleEnv r (2 ^ w) l) L R targetA budget (σL.toCPU r) i').ok =
            false →
          tryC2OuterFn p w x (oracleEnv r (2 ^ w) l) L R targetA budget (σL.toCPU r) i' =
            EvalRet.fail := fun i' _ h => by
        unfold tryC2OuterFn at h ⊢
        dsimp only at h ⊢
        split_ifs at h ⊢
        · rfl
        · exact firstOk_fail_eq (fun j _ => tryC2Item_fail_eq p w x _ L R targetA budget _ _ j) h
      rw [heq]
      unfold tryC2OrC1 tryC2TailTarget tryC2
      rw [ite_eq_left hL2,
        (firstOk_eq_firstOkFrom hf_fail 0 (Nat.zero_le _) (fun _ h => by omega)).symm]
      rfl
    · have hr2_fail : tryC2 p w (evalHPV p w x) (oracleHPV p w x (oracleEnv r (2 ^ w) l))
          (oracleEnv r (2 ^ w) l) L R targetA budget (σL.toCPU r) = EvalRet.fail :=
        firstOk_eq_fail_of_forall
          (fun i' _ _ => by simp [show budget - 2 - (i' + 2) < 2 by omega])
          (fun i' _ => by simp [show budget - 2 - (i' + 2) < 2 by omega])
      exact (SimStep.of_eq (by simp [tryC2Start, evalFrame_eq, hB6])
        (tryC1_calls hEval hOra hctx hL2)).mono fun res ⟨hv, heq⟩ => ⟨hv, by
          simp [tryC2OrC1, hL2, hr2_fail, heq]⟩
  · exact SimStep.of_eq (by simp [tryC2Start, tryC1Start, evalFrame_eq, hL2])
      (SimStep.ret_fail hctx.cost_le (by simp [tryC2OrC1, hL2]))

end Cslib.WordRAM.HPV
