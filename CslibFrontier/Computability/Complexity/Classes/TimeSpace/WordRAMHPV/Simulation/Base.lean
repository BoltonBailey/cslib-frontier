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
# Base Mode simulation (`baseRun` vs `evalBase`)

Proves `Cslib.WordRAM.HPV.baseBody_calls`, lowering the `baseBody` / `baseRun` explicit-stack
transition to `evalHPV` given `OracleSpec` and a fallback `SimStep` certificate for `tryC2Start`.
-/

public section

namespace Cslib.WordRAM.HPV

open Cslib.WordRAM Turing.MultiTapeTM Turing.MultiTapeTM.CallStack

/-- Fallback expression evaluated when Base Mode fails: `tryC2`, then `tryC1`, else `fail`. -/
@[expose] def tryC2OrC1 {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ) (x : List Bool)
    (env : List (OracleLayer r)) (L R targetA budget : ℕ) (σL : CPUState r) : EvalRet r :=
  if L + 2 ≤ R then
    let r2 := tryC2 p w (evalHPV p w x) (oracleHPV p w x env) env L R targetA budget σL
    if r2.ok then r2 else tryC1 p w (evalHPV p w x) (oracleHPV p w x env) env L R targetA budget σL
  else EvalRet.fail

private structure BaseCtx {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ) (x : List Bool)
    (T_root M : ℕ) (l : List HPVFrame) (f0 : HPVFrame) : Prop where
  hOra : OracleSpec p w x T_root M
  hlmem : StackBounded p w T_root l
  f0_eq : f0 = evalFrame f0.L f0.R f0.targetA f0.budget f0.σL
  ltLR : f0.L < f0.R
  leRT : f0.R ≤ T_root
  tA_lt : f0.targetA < 2 ^ w
  ge2B : 2 ≤ f0.budget
  leBT : f0.budget ≤ hpvBudgetMax T_root
  σLnf : f0.σL.faulted = false
  σLOk : CPUBounded p w f0.σL
  pot : cost encHPVFrame l +
    stepSlope p w T_root * (f0.budget + ancFree (oracleEnv r (2 ^ w) l)) ≤ nRootCap p w T_root
  ancM : 2 * ancFree (oracleEnv r (2 ^ w) l) + 1 ≤ M
  tryC2 : SimStep p w x T_root l (tryC2Start f0 (w, 2 ^ w))
    (EvalPost p w (tryC2OrC1 p w x (oracleEnv r (2 ^ w) l) f0.L f0.R f0.targetA f0.budget
      (f0.σL.toCPU r)))

private structure BaseLocal {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ)
    (f0 f : HPVFrame) : Prop where
  kind0 : f.kind = 0
  eqL : f.L = f0.L
  eqR : f.R = f0.R
  eqTA : f.targetA = f0.targetA
  eqB : f.budget = f0.budget
  eqSig : f.σL = f0.σL
  laF : f.layerActive = false
  c0 : f.code = 0
  mwN : f.mw = WriteInfo.none
  spLe : f.subPhase ≤ 2
  iLe : f.i ≤ f0.R - f0.L
  iLt : f.subPhase ≠ 2 → f.i < f0.R - f0.L
  jLe : f.j ≤ if f.subPhase = 2 then f0.R - f0.L else f.i
  qLt : f.q < 2 ^ w
  auxOk : CPUBounded p w f.auxCPU
  avLt : f.auxVal < 2 ^ w

private lemma BaseLocal.of_init {B : Basis} {r w T_root M sp d q0 : ℕ} {p : Program B r}
    {x : List Bool} {l : List HPVFrame} {f0 : HPVFrame} (ctx : BaseCtx p w x T_root M l f0)
    (hsp : sp ≤ 2) (hdLe : d ≤ f0.R - f0.L) (hdLt : sp ≠ 2 → d < f0.R - f0.L) (hq0 : q0 < 2 ^ w) :
    BaseLocal p w f0 { f0 with
      subPhase := sp, i := d, j := 0, auxCPU := f0.σL, auxBool := false, auxVal := 0, q := q0 } :=
  ⟨ctx.f0_eq ▸ evalFrame_kind .., rfl, rfl, rfl, rfl, rfl, ctx.f0_eq ▸ evalFrame_layerActive ..,
    ctx.f0_eq ▸ evalFrame_code .., ctx.f0_eq ▸ evalFrame_mw .., hsp, hdLe, hdLt, Nat.zero_le _,
    hq0, ctx.σLOk, Nat.two_pow_pos w⟩

private lemma BaseLocal.frame_with_eq {B : Basis} {r w : ℕ} {p : Program B r} {f0 f : HPVFrame}
    (hf0_eq : f0 = evalFrame f0.L f0.R f0.targetA f0.budget f0.σL) (h : BaseLocal p w f0 f)
    (sp i' j' : ℕ) (ac' : TMCPU) (ab' : Bool) (av' q' : ℕ) :
    ({ f with
        subPhase := sp, i := i', j := j', auxCPU := ac', auxBool := ab',
        auxVal := av', q := q' } : HPVFrame) =
      { f0 with
        subPhase := sp, i := i', j := j', auxCPU := ac', auxBool := ab',
        auxVal := av', q := q' } := by
  have hfields : f0.kind = 0 ∧ f0.layerActive = false ∧ f0.code = 0 ∧ f0.mw = WriteInfo.none := by
    rw [hf0_eq]
    simp
  cases f
  simp only [HPVFrame.mk.injEq]
  exact ⟨h.kind0.trans hfields.1.symm, h.eqL, h.eqR, h.eqTA, h.eqB, h.eqSig,
    h.laF.trans hfields.2.1.symm, trivial, trivial, trivial, h.c0.trans hfields.2.2.1.symm,
    trivial, trivial, h.mwN.trans hfields.2.2.2.symm, trivial, trivial⟩

private lemma BaseLocal.saved_eq {B : Basis} {r w : ℕ} {p : Program B r} {f0 f : HPVFrame}
    (hf0_eq : f0 = evalFrame f0.L f0.R f0.targetA f0.budget f0.σL) (h : BaseLocal p w f0 f) :
    ({ f0 with
        subPhase := f.subPhase, i := f.i, j := f.j, auxCPU := f.auxCPU,
        auxBool := f.auxBool, auxVal := f.auxVal, q := f.q } : HPVFrame) = f :=
  (h.frame_with_eq hf0_eq f.subPhase f.i f.j f.auxCPU f.auxBool f.auxVal f.q).symm

private lemma BaseLocal.frameBounded {B : Basis} {r w T_root M : ℕ} {p : Program B r}
    {x : List Bool} {l : List HPVFrame} {f0 f : HPVFrame}
    (ctx : BaseCtx p w x T_root M l f0) (h : BaseLocal p w f0 f) :
    FrameBounded p w T_root f := by
  have hk0 : f.kind = 0 := h.kind0
  refine ⟨by omega, h.eqL ▸ ctx.ltLR.le.trans ctx.leRT, h.eqR ▸ ctx.leRT,
    h.eqTA ▸ ctx.tA_lt, h.eqB ▸ ctx.leBT, fun _ => h.eqSig ▸ ctx.σLOk.validRegs,
    h.eqSig ▸ ctx.σLOk.wordsLt, h.eqSig ▸ ctx.σLOk.regsLen, h.spLe.trans (by decide), ?_, ?_, ?_,
    (lt_of_lt_of_le h.qLt (Nat.le_add_left _ _)).le, h.auxOk.toOpt,
    h.mwN ▸ WriteInfo.none_wordsLt w, h.avLt, (fun hn => by omega), (fun hn => by omega)⟩
  · rw [ite_eq_right (by omega)]
    exact h.iLe.trans (le_trans (Nat.sub_le _ _) (ctx.leRT.trans (le_max_left _ _)))
  · have hj := h.jLe
    have hi := h.iLe
    have hR := ctx.leRT
    split_ifs at hj
    · omega
    · omega
  · rw [ite_eq_right (by simp [hk0])]
    exact h.c0.le

/-! ### `runWithOracle` step and invariance lemmas -/

private lemma runWithOracle_succ_of_eq {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ)
    (ora : ℕ → ℕ → ℕ) (L addrT : ℕ) (σL : CPUState r) (j lv : ℕ)
    (hpok : (runWithOracle p w ora L addrT σL j).ok = true)
    (hlv : lv = match stepQuery p (runWithOracle p w ora L addrT σL j).endCPU with
      | some a => ora (L + j) a | none => 0) :
    runWithOracle p w ora L addrT σL (j + 1) =
      let (σ', wr) := stepAdvance p w (runWithOracle p w ora L addrT σL j).endCPU lv
      if σ'.isFaulted then EvalRet.fail
      else if wr.hasWrite && decide (wr.addr = addrT) then ⟨true, true, wr.val, σ'⟩
      else ⟨true, (runWithOracle p w ora L addrT σL j).wrote,
        (runWithOracle p w ora L addrT σL j).val, σ'⟩ := by
  simp only [runWithOracle, hpok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases hsq : stepQuery p (runWithOracle p w ora L addrT σL j).endCPU <;>
    simp only [hsq] at hlv ⊢ <;> subst hlv <;> rfl

private lemma runWithOracle_ok_mono {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ)
    (ora : ℕ → ℕ → ℕ) (L addrT : ℕ) (σL : CPUState r) :
    ∀ {m n : ℕ}, m ≤ n → (runWithOracle p w ora L addrT σL n).ok = true →
      (runWithOracle p w ora L addrT σL m).ok = true
  | m, 0, hmn, hn => Nat.eq_zero_of_le_zero hmn ▸ hn
  | m, n + 1, hmn, hn => by
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · exact hn
    · by_cases hp : (runWithOracle p w ora L addrT σL n).ok = true
      · exact runWithOracle_ok_mono p w ora L addrT σL (by omega) hp
      · simp [runWithOracle, hp] at hn

private lemma runWithOracle_not_faulted {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ)
    (ora : ℕ → ℕ → ℕ) (L addrT : ℕ) (σL : CPUState r) :
    ∀ n, (runWithOracle p w ora L addrT σL n).ok = true →
      (runWithOracle p w ora L addrT σL n).endCPU.isFaulted = false
  | 0, h => by cases hf : σL.isFaulted <;> simp [runWithOracle, hf] at h ⊢
  | n + 1, h => by
    by_cases hp : (runWithOracle p w ora L addrT σL n).ok = true
    · rw [runWithOracle_succ_of_eq p w ora L addrT σL n _ hp rfl] at h ⊢
      rcases hst : stepAdvance p w (runWithOracle p w ora L addrT σL n).endCPU _ with ⟨σ', wr⟩
      simp only [hst] at h ⊢
      by_cases hf : σ'.isFaulted = true
      · simp [hf] at h
      · simp only [hf, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> exact Bool.eq_false_iff.mpr hf
    · simp [runWithOracle, hp] at h

private lemma runWithOracle_ok_endCPU_indep {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ)
    (ora : ℕ → ℕ → ℕ) (L a1 a2 : ℕ) (σL : CPUState r) :
    ∀ n, (runWithOracle p w ora L a1 σL n).ok = (runWithOracle p w ora L a2 σL n).ok ∧
      (runWithOracle p w ora L a1 σL n).endCPU = (runWithOracle p w ora L a2 σL n).endCPU
  | 0 => by cases hf : σL.isFaulted <;> simp [runWithOracle, hf]
  | n + 1 => by
    have ih := runWithOracle_ok_endCPU_indep p w ora L a1 a2 σL n
    by_cases hp : (runWithOracle p w ora L a1 σL n).ok = true
    · have hp2 : (runWithOracle p w ora L a2 σL n).ok = true := ih.1 ▸ hp
      rw [runWithOracle_succ_of_eq p w ora L a1 σL n _ hp rfl,
        runWithOracle_succ_of_eq p w ora L a2 σL n _ hp2 rfl, ih.2]
      rcases hst : stepAdvance p w (runWithOracle p w ora L a2 σL n).endCPU _ with ⟨σ', wr⟩
      dsimp only
      by_cases hf : σ'.isFaulted = true
      · simp [hf]
      · simp only [hf, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> simp
    · have hpf := Bool.eq_false_iff.mpr hp
      have hp2f := Bool.eq_false_iff.mpr (ih.1 ▸ hp)
      simp [runWithOracle, hpf, hp2f]

private lemma evalHPV_eq_of_base_fail {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ)
    (x : List Bool) (env : List (OracleLayer r)) (L R targetA budget : ℕ) (σL : CPUState r)
    (hLR : L < R) (hB : 2 ≤ budget)
    (hf : (evalBase p w (oracleHPV p w x env) L R targetA σL).ok = false) :
    evalHPV p w x env L R targetA budget σL = tryC2OrC1 p w x env L R targetA budget σL := by
  rw [evalHPV_eq]
  simp [tryC2OrC1, show ¬ R ≤ L by omega, show ¬ budget < 2 by omega, hf]

private lemma baseStepOk_false_imp_evalBase_false {B : Basis} {r : ℕ} (p : Program B r) (w : ℕ)
    (ora : ℕ → ℕ → ℕ) (L R targetA d : ℕ) (σL : CPUState r)
    (hd : d < R - L) (hb : baseStepOk p w ora L σL d = false) :
    (evalBase p w ora L R targetA σL).ok = false := by
  simp only [evalBase]
  by_cases ha : allOk (R - L) (baseStepOk p w ora L σL) = true
  · exact absurd ((allOk_eq_true_iff.mp ha) d hd) (by simp [hb])
  · simp [ha]

private lemma baseRun_tryC2_fail {B : Basis} {r w T_root M : ℕ} {p : Program B r}
    {x : List Bool} {l : List HPVFrame} {f0 : HPVFrame} (ctx : BaseCtx p w x T_root M l f0)
    (hbf : (evalBase p w (oracleHPV p w x (oracleEnv r (2 ^ w) l))
      f0.L f0.R f0.targetA (f0.σL.toCPU r)).ok = false) :
    SimStep p w x T_root l (tryC2Start f0 (w, 2 ^ w))
      (EvalPost p w (evalHPV p w x (oracleEnv r (2 ^ w) l)
        f0.L f0.R f0.targetA f0.budget (f0.σL.toCPU r))) :=
  ctx.tryC2.mono fun _ ⟨hv, heq⟩ => ⟨hv, heq.trans
    (evalHPV_eq_of_base_fail p w x _ f0.L f0.R f0.targetA f0.budget (f0.σL.toCPU r)
      ctx.ltLR ctx.ge2B hbf).symm⟩

private lemma runWithOracle_step_eq {B : Basis} {r w : ℕ} {p : Program B r}
    {f0 f : HPVFrame} (hbd : BaseLocal p w f0 f)
    (hj : f.j < if f.subPhase = 2 then f0.R - f0.L else f.i)
    {ora : ℕ → ℕ → ℕ} {addrT lv : ℕ} (hlv : lv < 2 ^ w)
    (haddr : addrT = if f.subPhase = 2 then f0.targetA else f.q)
    (hpok : (runWithOracle p w ora f0.L addrT (f0.σL.toCPU r) f.j).ok = true)
    (hcpu : f.auxCPU.toCPU r = (runWithOracle p w ora f0.L addrT (f0.σL.toCPU r) f.j).endCPU)
    (hbool : f.auxBool = (runWithOracle p w ora f0.L addrT (f0.σL.toCPU r) f.j).wrote)
    (hval : f.auxVal = (runWithOracle p w ora f0.L addrT (f0.σL.toCPU r) f.j).val)
    (hlv_eq : lv = match stepQuery p
        (runWithOracle p w ora f0.L addrT (f0.σL.toCPU r) f.j).endCPU with
      | some a => ora (f0.L + f.j) a | none => 0) :
    let adv := stepAdvanceTMMin p ((w, 2 ^ w), f.auxCPU, lv)
    let hit := adv.2.hasWrite && decide (adv.2.addr = if f.subPhase = 2 then f.targetA else f.q)
    let f' := { f with
      j := f.j + 1, auxCPU := adv.1,
      auxBool := if hit then true else f.auxBool,
      auxVal := if hit then adv.2.val else f.auxVal }
    let next := runWithOracle p w ora f0.L addrT (f0.σL.toCPU r) (f.j + 1)
    (adv.1.faulted = true → next.ok = false) ∧
    (adv.1.faulted = false →
      BaseLocal p w f0 f' ∧ next.ok = true ∧
      f'.auxCPU.toCPU r = next.endCPU ∧ f'.auxBool = next.wrote ∧ f'.auxVal = next.val) := by
  obtain ⟨hσ1, hmw1, htoCPU, hwr⟩ := hbd.auxOk.stepAdvance hlv
  rw [hcpu] at htoCPU hwr
  rw [runWithOracle_succ_of_eq p w ora f0.L addrT (f0.σL.toCPU r) f.j lv hpok hlv_eq]
  rcases hst : stepAdvance p w (runWithOracle p w ora f0.L addrT (f0.σL.toCPU r) f.j).endCPU lv
    with ⟨σ', wr⟩
  rw [hst] at htoCPU hwr
  have hfa : (stepAdvanceTMMin p ((w, 2 ^ w), f.auxCPU, lv)).1.faulted = σ'.isFaulted := by
    rw [← TMCPU.isFaulted_toCPU, htoCPU]
  refine ⟨fun hf => by simp [hfa ▸ hf], fun hnf => ?_⟩
  have hnf' : σ'.isFaulted = false := hfa ▸ hnf
  set adv := stepAdvanceTMMin p ((w, 2 ^ w), f.auxCPU, lv)
  set hit := adv.2.hasWrite && decide (adv.2.addr = if f.subPhase = 2 then f.targetA else f.q)
  have hav_lt : (if hit then adv.2.val else f.auxVal) < 2 ^ w := by
    split_ifs
    · exact hmw1.2
    · exact hbd.avLt
  have hbd' : BaseLocal p w f0 { f with
      j := f.j + 1, auxCPU := adv.1,
      auxBool := if hit then true else f.auxBool,
      auxVal := if hit then adv.2.val else f.auxVal } :=
    ⟨hbd.kind0, hbd.eqL, hbd.eqR, hbd.eqTA, hbd.eqB, hbd.eqSig, hbd.laF, hbd.c0, hbd.mwN,
      hbd.spLe, hbd.iLe, hbd.iLt, hj, hbd.qLt, hσ1, hav_lt⟩
  refine ⟨hbd', ?_, ?_, ?_, ?_⟩
  · simp only [hnf', Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> rfl
  · simp only [hnf', Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> exact htoCPU
  · simp only [hnf', Bool.false_eq_true, ↓reduceIte, hit, adv, hwr, hbd.eqTA, ← haddr, hbool]
    split_ifs <;> rfl
  · simp only [hnf', Bool.false_eq_true, ↓reduceIte, hit, adv, hwr, hbd.eqTA, ← haddr, hval]
    split_ifs <;> rfl

private lemma baseBody_saved_some_eq {B : Basis} {r : ℕ} (p : Program B r) (f0 f : HPVFrame)
    (r1 : HPVRet) (l : List HPVFrame) (s : ℕ × ℕ) (a : List Bool × ℕ)
    (hf0_eq : f0 = evalFrame f0.L f0.R f0.targetA f0.budget f0.σL)
    {w : ℕ} (hbd : BaseLocal p w f0 f) :
    hpvBody p ((((f, some r1), l), s), a) =
      let adv := stepAdvanceTMMin p (s, f.auxCPU, r1.val)
      if adv.1.faulted then tryC2Start f0 s
      else
        let wr := adv.2.hasWrite &&
          decide (adv.2.addr = if f.subPhase = 2 then f.targetA else f.q)
        baseRun p f0 { f with
          j := f.j + 1, auxCPU := adv.1,
          auxBool := if wr then true else f.auxBool,
          auxVal := if wr then adv.2.val else f.auxVal } s := by
  have hsav := hbd.saved_eq hf0_eq
  rw [hpvBody_eq, ite_eq_left hbd.kind0]
  dsimp only [baseBody, Option.isSome_some, Option.getD_some]
  by_cases hft : (stepAdvanceTMMin p (s, f.auxCPU, r1.val)).1.faulted = true
  · simp only [hft, ↓reduceIte]
    exact hsav ▸ baseLocal_tryC2_eq f0 f s
  · simp only [hft, ↓reduceIte]
    exact hsav ▸ baseRun_with_eq p f0 f _ s

/-! ### `baseRun` inner loop, Phase 1 / Phase 2, and outer loop -/

private lemma baseRun_runWithOracle_calls {B : Basis} {r w T_root M : ℕ} {p : Program B r}
    {x : List Bool} {l : List HPVFrame} {f0 : HPVFrame} (ctx : BaseCtx p w x T_root M l f0) :
    ∀ rem f, BaseLocal p w f0 f →
      (if f.subPhase = 2 then f0.R - f0.L else f.i) - f.j ≤ rem →
      ∀ addrT, addrT = (if f.subPhase = 2 then f0.targetA else f.q) →
      let ora := oracleHPV p w x (oracleEnv r (2 ^ w) l)
      let lim := if f.subPhase = 2 then f0.R - f0.L else f.i
      let prev := runWithOracle p w ora f0.L addrT (f0.σL.toCPU r) f.j
      prev.ok = true → f.auxCPU.toCPU r = prev.endCPU →
      f.auxBool = prev.wrote → f.auxVal = prev.val →
      ((runWithOracle p w ora f0.L addrT (f0.σL.toCPU r) lim).ok = false →
        (evalBase p w ora f0.L f0.R f0.targetA (f0.σL.toCPU r)).ok = false) →
      (∀ fLim : HPVFrame, BaseLocal p w f0 fLim →
        fLim.subPhase = f.subPhase → fLim.i = f.i → fLim.j = lim → fLim.q = f.q →
        let rLim := runWithOracle p w ora f0.L addrT (f0.σL.toCPU r) lim
        rLim.ok = true → fLim.auxCPU.toCPU r = rLim.endCPU →
        fLim.auxBool = rLim.wrote → fLim.auxVal = rLim.val →
        SimStep p w x T_root l (baseRun p f0 fLim (w, 2 ^ w))
          (EvalPost p w (evalHPV p w x (oracleEnv r (2 ^ w) l)
            f0.L f0.R f0.targetA f0.budget (f0.σL.toCPU r)))) →
      SimStep p w x T_root l (baseRun p f0 f (w, 2 ^ w))
        (EvalPost p w (evalHPV p w x (oracleEnv r (2 ^ w) l)
          f0.L f0.R f0.targetA f0.budget (f0.σL.toCPU r)))
  | 0, f, hbd, _, _, _, hpok, hcpu, hbool, hval, _, hDone => by
    have hjLe := hbd.jLe
    have hj_eq : f.j = if f.subPhase = 2 then f0.R - f0.L else f.i := by omega
    exact hDone f hbd rfl rfl hj_eq rfl (hj_eq ▸ hpok) (hj_eq ▸ hcpu) (hj_eq ▸ hbool) (hj_eq ▸ hval)
  | rem + 1, f, hbd, hrem, addrT, haddr, hpok, hcpu, hbool, hval, hbf, hDone => by
    by_cases hj_lt : f.j < if f.subPhase = 2 then f0.R - f0.L else f.i
    · have hunf := baseRun_step_lt p f0 f (w, 2 ^ w) hbd.spLe (hbd.eqL ▸ hbd.eqR ▸ ctx.ltLR)
        (hbd.eqL ▸ hbd.eqR ▸ hbd.iLe) (fun h => hbd.eqL ▸ hbd.eqR ▸ hbd.iLt h)
        (hbd.eqL ▸ hbd.eqR ▸ hj_lt)
      refine SimStep.of_eq hunf (SimStep.of_ite (fun hsq => ?_) (fun hsq => ?_))
      · set aQ := (stepQueryTM p f.auxCPU).getD 0
        have hsq_eq : stepQueryTM p f.auxCPU = some aQ := by
          cases h : stepQueryTM p f.auxCPU with
          | none => simp [h] at hsq
          | some v => simp [aQ, h]
        have haQ_eq : stepQuery p (runWithOracle p w (oracleHPV p w x (oracleEnv r (2 ^ w) l))
            f0.L addrT (f0.σL.toCPU r) f.j).endCPU = some aQ := by
          rw [← hcpu, ← stepQueryTM_eq, hsq_eq]
        have haQ_lt : aQ < 2 ^ w := stepQueryTM_wordsLt p hbd.auxOk.wordsLt hsq_eq
        have htau : f.L + f.j ≤ T_root := by
          have heL := hbd.eqL
          have heR := hbd.eqR
          have hRT := ctx.leRT
          have hiL := hbd.iLe
          have hLR := ctx.ltLR
          split_ifs at hj_lt <;> omega
        have hf_bd := hbd.frameBounded ctx
        have hf_len := nonC1_frame_len_le hf_bd (by simp [hbd.kind0])
        have hf_env : oracleEnv r (2 ^ w) (f :: l) = oracleEnv r (2 ^ w) l :=
          oracleEnv_cons_nonLayer r (2 ^ w) (by simp [hbd.kind0])
            (HPVFrame.toLayer?_of_inactive r (2 ^ w) hbd.laF) l
        have hsl := two_base_le_stepSlope_mul (w := w) (T_root := T_root) p ctx.ge2B
        have hPot' := ctx.pot
        rw [Nat.mul_add] at hPot'
        have hPot_ora : cost encHPVFrame (f :: l) +
            stepSlope p w T_root * ancFree (oracleEnv r (2 ^ w) l) +
            frameBaseConst p * unitU w T_root ≤ nRootCap p w T_root := by
          rw [cost_cons]
          omega
        refine SimStep.of_eq (by rw [hbd.saved_eq ctx.f0_eq])
          (SimStep.bind_oracle ctx.hOra ctx.hlmem hf_bd hf_env ctx.ancM htau haQ_lt hPot_ora
            fun r1 hr1_bd hr1_val => ?_)
        have hlv_eq : r1.val = match stepQuery p (runWithOracle p w (oracleHPV p w x
            (oracleEnv r (2 ^ w) l)) f0.L addrT (f0.σL.toCPU r) f.j).endCPU with
            | some a => oracleHPV p w x (oracleEnv r (2 ^ w) l) (f0.L + f.j) a | none => 0 := by
          rw [haQ_eq, ← hbd.eqL]
          exact hr1_val
        have hrw := runWithOracle_step_eq hbd hj_lt hr1_bd.valLt haddr hpok hcpu hbool hval hlv_eq
        have hres := baseBody_saved_some_eq p f0 f r1 l (w, 2 ^ w) (x, T_root) ctx.f0_eq hbd
        dsimp only at hrw hres
        by_cases hflt : (stepAdvanceTMMin p ((w, 2 ^ w), f.auxCPU, r1.val)).1.faulted = true
        · exact (baseRun_tryC2_fail ctx (hbf (Bool.eq_false_iff.mpr fun h => Bool.false_ne_true
            ((hrw.1 hflt).symm.trans (runWithOracle_ok_mono p w _ f0.L addrT _ hj_lt h))))).apply
            (CfgBounded.some hf_bd hr1_bd) (by simpa only [hflt, ↓reduceIte] using hres)
        · have hnf := Bool.eq_false_iff.mpr hflt
          obtain ⟨hbd', hok', hcpu', hbool', hval'⟩ := hrw.2 hnf
          have hrem' : (if f.subPhase = 2 then f0.R - f0.L else f.i) - (f.j + 1) ≤ rem := by
            omega
          exact (baseRun_runWithOracle_calls ctx rem _ hbd' hrem' addrT haddr
            hok' hcpu' hbool' hval' hbf hDone).apply
            (CfgBounded.some hf_bd hr1_bd)
            (by simpa only [hnf, Bool.false_eq_true, ↓reduceIte] using hres)
      · have hqn : stepQuery p (runWithOracle p w (oracleHPV p w x (oracleEnv r (2 ^ w) l))
            f0.L addrT (f0.σL.toCPU r) f.j).endCPU = none := by
          rw [← hcpu, ← stepQueryTM_eq]
          exact Option.eq_none_iff_forall_ne_some.mpr fun v hv => hsq (by simp [hv])
        have hrw := runWithOracle_step_eq hbd hj_lt (Nat.two_pow_pos w) haddr hpok hcpu hbool hval
          (by rw [hqn])
        dsimp only at hrw
        refine SimStep.of_ite
          (fun hflt => baseRun_tryC2_fail ctx (hbf (Bool.eq_false_iff.mpr fun h =>
            Bool.false_ne_true ((hrw.1 hflt).symm.trans
              (runWithOracle_ok_mono p w _ f0.L addrT _ hj_lt h)))))
          fun hflt => ?_
        obtain ⟨hbd', hok', hcpu', hbool', hval'⟩ := hrw.2 (Bool.eq_false_iff.mpr hflt)
        have hrem' : (if f.subPhase = 2 then f0.R - f0.L else f.i) - (f.j + 1) ≤ rem := by
          omega
        exact baseRun_runWithOracle_calls ctx rem _ hbd' hrem' addrT haddr
          hok' hcpu' hbool' hval' hbf hDone
    · have hjLe := hbd.jLe
      have hj_eq : f.j = if f.subPhase = 2 then f0.R - f0.L else f.i := by omega
      exact hDone f hbd rfl rfl hj_eq rfl (hj_eq ▸ hpok) (hj_eq ▸ hcpu) (hj_eq ▸ hbool)
        (hj_eq ▸ hval)

private lemma baseRun_phase2_calls {B : Basis} {r w T_root M d : ℕ} {p : Program B r}
    {x : List Bool} {l : List HPVFrame} {f0 : HPVFrame} (ctx : BaseCtx p w x T_root M l f0)
    (hdLe : d ≤ f0.R - f0.L)
    (hall : allOk (f0.R - f0.L) (baseStepOk p w (oracleHPV p w x (oracleEnv r (2 ^ w) l))
      f0.L (f0.σL.toCPU r)) = true) :
    SimStep p w x T_root l (baseRun p f0 { f0 with
      subPhase := 2, i := d, j := 0, auxCPU := f0.σL, auxBool := false, auxVal := 0,
      q := f0.targetA } (w, 2 ^ w))
      (EvalPost p w (evalHPV p w x (oracleEnv r (2 ^ w) l)
        f0.L f0.R f0.targetA f0.budget (f0.σL.toCPU r))) := by
  have hnf_cpu : (f0.σL.toCPU r).isFaulted = false := by simp [ctx.σLnf]
  refine baseRun_runWithOracle_calls ctx (f0.R - f0.L) _
    (BaseLocal.of_init ctx (by decide) hdLe (fun h => absurd rfl h) ctx.tA_lt)
    (by simp) f0.targetA rfl (by simp [runWithOracle, hnf_cpu]) (by simp [runWithOracle, hnf_cpu])
    (by simp [runWithOracle, hnf_cpu]) (by simp [runWithOracle, hnf_cpu])
    (fun hf => by
      dsimp only at hf
      rw [ite_eq_left rfl] at hf
      simp [evalBase, hall, hf])
    fun fLim hbdL hspL _ hjL _ hrLim hcpuL hboolL hvalL => ?_
  dsimp only at hspL hjL hrLim hcpuL hboolL hvalL
  simp only [↓reduceIte] at hjL hrLim hcpuL hboolL hvalL
  have hunf2 := baseRun_step_phase2 p f0 fLim (w, 2 ^ w) hspL (hbdL.eqL ▸ hbdL.eqR ▸ ctx.ltLR)
    (hbdL.eqL ▸ hbdL.eqR ▸ hbdL.iLe) (hbdL.eqL ▸ hbdL.eqR ▸ hjL)
  have hnfL : fLim.auxCPU.faulted = false := by
    rw [← TMCPU.isFaulted_toCPU, hcpuL]
    exact runWithOracle_not_faulted p w _ f0.L f0.targetA _ (f0.R - f0.L) hrLim
  rw [ite_eq_right (by simp [hnfL])] at hunf2
  refine SimStep.of_eq hunf2 (SimStep.ret (v := ⟨true, fLim.auxBool, fLim.auxVal, fLim.auxCPU⟩)
    (Nat.le_of_add_right_le ctx.pot) ⟨⟨hbdL.avLt, hbdL.auxOk⟩, ?_⟩)
  have hnotRL : ¬ f0.R ≤ f0.L := not_le.mpr ctx.ltLR
  have hnotB2 : ¬ f0.budget < 2 := not_lt.mpr ctx.ge2B
  have hev_eq : evalHPV p w x (oracleEnv r (2 ^ w) l) f0.L f0.R f0.targetA f0.budget
      (f0.σL.toCPU r) = runWithOracle p w (oracleHPV p w x (oracleEnv r (2 ^ w) l))
      f0.L f0.targetA (f0.σL.toCPU r) (f0.R - f0.L) := by
    rw [evalHPV_eq]
    simp [hnotRL, hnotB2, evalBase, hall, hrLim]
  rw [hev_eq]
  rcases hr : runWithOracle p w (oracleHPV p w x (oracleEnv r (2 ^ w) l))
      f0.L f0.targetA (f0.σL.toCPU r) (f0.R - f0.L) with ⟨ok, wr, val, cpu⟩
  rw [hr] at hrLim hcpuL hboolL hvalL
  dsimp only at hrLim hcpuL hboolL hvalL
  simp [HPVRet.toEval, hboolL, hvalL, hcpuL, hrLim]

private lemma baseRun_phase1_calls {B : Basis} {r w T_root M d aQ : ℕ} {p : Program B r}
    {x : List Bool} {l : List HPVFrame} {f0 : HPVFrame} (ctx : BaseCtx p w x T_root M l f0)
    (hdLt : d < f0.R - f0.L) (haQ_lt : aQ < 2 ^ w)
    (hrcur_ok : (runWithOracle p w (oracleHPV p w x (oracleEnv r (2 ^ w) l))
      f0.L 0 (f0.σL.toCPU r) d).ok = true)
    (hrcur_sq : stepQuery p (runWithOracle p w (oracleHPV p w x (oracleEnv r (2 ^ w) l))
      f0.L 0 (f0.σL.toCPU r) d).endCPU = some aQ)
    (hNext : baseStepOk p w (oracleHPV p w x (oracleEnv r (2 ^ w) l)) f0.L (f0.σL.toCPU r) d =
      true → SimStep p w x T_root l (if d + 1 < f0.R - f0.L then
        baseRun p f0 { f0 with
          subPhase := 0, i := d + 1, j := 0, auxCPU := f0.σL,
          auxBool := false, auxVal := 0, q := aQ } (w, 2 ^ w)
      else baseRun p f0 { f0 with
          subPhase := 2, i := d, j := 0, auxCPU := f0.σL,
          auxBool := false, auxVal := 0, q := f0.targetA } (w, 2 ^ w))
      (EvalPost p w (evalHPV p w x (oracleEnv r (2 ^ w) l)
        f0.L f0.R f0.targetA f0.budget (f0.σL.toCPU r)))) :
    SimStep p w x T_root l (baseRun p f0 { f0 with
      subPhase := 1, i := d, j := 0, auxCPU := f0.σL, auxBool := false, auxVal := 0, q := aQ }
      (w, 2 ^ w))
      (EvalPost p w (evalHPV p w x (oracleEnv r (2 ^ w) l)
        f0.L f0.R f0.targetA f0.budget (f0.σL.toCPU r))) := by
  have hnf_cpu : (f0.σL.toCPU r).isFaulted = false := by simp [ctx.σLnf]
  refine baseRun_runWithOracle_calls ctx d _
    (BaseLocal.of_init ctx (by decide) hdLt.le (fun _ => hdLt) haQ_lt) (by simp) aQ rfl
    (by simp [runWithOracle, hnf_cpu]) (by simp [runWithOracle, hnf_cpu])
    (by simp [runWithOracle, hnf_cpu]) (by simp [runWithOracle, hnf_cpu])
    (fun hchkf => baseStepOk_false_imp_evalBase_false p w _ f0.L f0.R f0.targetA d _ hdLt
      (by simp [baseStepOk, hrcur_ok, hrcur_sq, show _ = false from by simpa using hchkf]))
    fun fLim hbdL hspL hiL hjL hqL hrLim hcpuL hboolL _ => ?_
  have hne12 : (1 : ℕ) ≠ 2 := by decide
  dsimp only at hspL hiL hjL hqL hrLim hcpuL hboolL
  rw [ite_eq_right hne12] at hjL hrLim hcpuL hboolL
  have hunf1 := baseRun_step_phase1 p f0 fLim (w, 2 ^ w) hspL (hbdL.eqL ▸ hbdL.eqR ▸ ctx.ltLR)
    (hbdL.eqL ▸ hbdL.eqR ▸ (hiL ▸ hdLt)) (hjL.trans hiL.symm)
  have hnfL : fLim.auxCPU.faulted = false := by
    rw [← TMCPU.isFaulted_toCPU, hcpuL]
    exact runWithOracle_not_faulted p w _ f0.L aQ _ d hrLim
  by_cases hwr : fLim.auxBool = true
  · rw [ite_eq_left (by simp [hnfL, hwr])] at hunf1
    exact SimStep.of_eq hunf1 (baseRun_tryC2_fail ctx (baseStepOk_false_imp_evalBase_false p w _
      f0.L f0.R f0.targetA d _ hdLt
      (by simp [baseStepOk, hrcur_ok, hrcur_sq, hrLim, ← hboolL, hwr])))
  · have hwrf := Bool.eq_false_iff.mpr hwr
    rw [ite_eq_right (by simp [hnfL, hwrf])] at hunf1
    refine SimStep.of_eq hunf1 (SimStep.of_eq ?_ (hNext
      (by simp [baseStepOk, hrcur_ok, hrcur_sq, hrLim, ← hboolL, hwrf])))
    have heq_f := hbdL.frame_with_eq ctx.f0_eq
    have hlt' : (fLim.i + 1 < fLim.R - fLim.L) ↔ (d + 1 < f0.R - f0.L) := by
      rw [hiL, hbdL.eqL, hbdL.eqR]
    simp only [hlt']
    split_ifs
    · rw [heq_f, hiL, hqL, hbdL.eqSig]
    · rw [heq_f, hiL, hbdL.eqTA, hbdL.eqSig]

private lemma baseRun_loop_calls {B : Basis} {r w T_root M : ℕ} {p : Program B r}
    {x : List Bool} {l : List HPVFrame} {f0 : HPVFrame} (ctx : BaseCtx p w x T_root M l f0) :
    ∀ rem d q0, f0.R - f0.L - d ≤ rem → d < f0.R - f0.L → q0 < 2 ^ w →
      (∀ j < d, baseStepOk p w (oracleHPV p w x (oracleEnv r (2 ^ w) l))
        f0.L (f0.σL.toCPU r) j = true) →
      SimStep p w x T_root l (baseRun p f0 { f0 with
        subPhase := 0, i := d, j := 0, auxCPU := f0.σL, auxBool := false, auxVal := 0, q := q0 }
        (w, 2 ^ w))
        (EvalPost p w (evalHPV p w x (oracleEnv r (2 ^ w) l)
          f0.L f0.R f0.targetA f0.budget (f0.σL.toCPU r)))
  | 0, _, _, hrem, hdLt, _, _ => by omega
  | rem + 1, d, q0, hrem, hdLt, hq0, hPrev => by
    have hnf_cpu : (f0.σL.toCPU r).isFaulted = false := by simp [ctx.σLnf]
    refine baseRun_runWithOracle_calls ctx d _
      (BaseLocal.of_init ctx (Nat.zero_le _) hdLt.le (fun _ => hdLt) hq0) (by simp) q0 rfl
      (by simp [runWithOracle, hnf_cpu]) (by simp [runWithOracle, hnf_cpu])
      (by simp [runWithOracle, hnf_cpu]) (by simp [runWithOracle, hnf_cpu])
      (fun hcf => baseStepOk_false_imp_evalBase_false p w _ f0.L f0.R f0.targetA d _ hdLt (by
        have hInd := (runWithOracle_ok_endCPU_indep p w
          (oracleHPV p w x (oracleEnv r (2 ^ w) l)) f0.L q0 0 (f0.σL.toCPU r) d).1
        simp [baseStepOk, ← hInd, show _ = false from by simpa using hcf]))
      fun fLim hbdL hspL hiL hjL hqL hrLim hcpuL _ _ => ?_
    have hne02 : (0 : ℕ) ≠ 2 := by decide
    dsimp only at hspL hiL hjL hqL hrLim hcpuL
    rw [ite_eq_right hne02] at hjL hrLim hcpuL
    have hunf0 := baseRun_step_phase0 p f0 fLim (w, 2 ^ w) hspL (hbdL.eqL ▸ hbdL.eqR ▸ ctx.ltLR)
      (hbdL.eqL ▸ hbdL.eqR ▸ (hiL ▸ hdLt)) (hjL.trans hiL.symm)
    have hnfL : fLim.auxCPU.faulted = false := by
      rw [← TMCPU.isFaulted_toCPU, hcpuL]
      exact runWithOracle_not_faulted p w _ f0.L q0 _ d hrLim
    rw [ite_eq_right (by simp [hnfL])] at hunf0
    have heq_f := hbdL.frame_with_eq ctx.f0_eq
    have cont (q1 : ℕ) (hq1 : q1 < 2 ^ w) (hok : baseStepOk p w
        (oracleHPV p w x (oracleEnv r (2 ^ w) l)) f0.L (f0.σL.toCPU r) d = true) :
        SimStep p w x T_root l (if d + 1 < f0.R - f0.L then
          baseRun p f0 { f0 with
            subPhase := 0, i := d + 1, j := 0, auxCPU := f0.σL,
            auxBool := false, auxVal := 0, q := q1 } (w, 2 ^ w)
        else baseRun p f0 { f0 with
            subPhase := 2, i := d, j := 0, auxCPU := f0.σL,
            auxBool := false, auxVal := 0, q := f0.targetA } (w, 2 ^ w))
        (EvalPost p w (evalHPV p w x (oracleEnv r (2 ^ w) l)
          f0.L f0.R f0.targetA f0.budget (f0.σL.toCPU r))) := by
      have hall' : ∀ j < d + 1, baseStepOk p w _ f0.L (f0.σL.toCPU r) j = true := fun j hj =>
        (eq_or_lt_of_le (Nat.lt_succ_iff.mp hj)).elim (· ▸ hok) (hPrev j)
      exact SimStep.of_ite
        (fun hd1 => baseRun_loop_calls ctx rem (d + 1) q1 (by omega) hd1 hq1 hall')
        (fun hd1 => baseRun_phase2_calls ctx hdLt.le
          (allOk_eq_true_iff.mpr fun j hj => hall' j (by omega)))
    have hInd := runWithOracle_ok_endCPU_indep p w
      (oracleHPV p w x (oracleEnv r (2 ^ w) l)) f0.L q0 0 (f0.σL.toCPU r) d
    have hrLim0 : (runWithOracle p w (oracleHPV p w x (oracleEnv r (2 ^ w) l))
        f0.L 0 (f0.σL.toCPU r) d).ok = true := hInd.1 ▸ hrLim
    have hcpuL0 : fLim.auxCPU.toCPU r = (runWithOracle p w
        (oracleHPV p w x (oracleEnv r (2 ^ w) l)) f0.L 0 (f0.σL.toCPU r) d).endCPU :=
      hcpuL.trans hInd.2
    refine SimStep.of_eq hunf0 (SimStep.of_ite (fun hsq => ?_) (fun hsq => ?_))
    · set aQ := (stepQueryTM p fLim.auxCPU).getD 0
      have hsq_eq : stepQueryTM p fLim.auxCPU = some aQ := by
        cases h : stepQueryTM p fLim.auxCPU with | none => simp [h] at hsq | some v => simp [aQ, h]
      have haQ_lt := stepQueryTM_wordsLt p hbdL.auxOk.wordsLt hsq_eq
      exact SimStep.of_eq (by rw [heq_f, hiL, hbdL.eqSig])
        (baseRun_phase1_calls ctx hdLt haQ_lt hrLim0 (by rw [← hcpuL0, ← stepQueryTM_eq, hsq_eq])
          (cont aQ haQ_lt))
    · have hsq_n : stepQuery p (runWithOracle p w (oracleHPV p w x (oracleEnv r (2 ^ w) l))
          f0.L 0 (f0.σL.toCPU r) d).endCPU = none := by
        rw [← hcpuL0, ← stepQueryTM_eq]
        exact Option.eq_none_iff_forall_ne_some.mpr fun _ hv => hsq (by simp [hv])
      refine SimStep.of_eq ?_ (cont q0 hq0 (by simp [baseStepOk, hrLim0, hsq_n]))
      have hlt' : (fLim.i + 1 < fLim.R - fLim.L) ↔ (d + 1 < f0.R - f0.L) := by
        rw [hiL, hbdL.eqL, hbdL.eqR]
      simp only [hlt']
      split_ifs
      · rw [heq_f, hspL, hiL, hqL, hbdL.eqSig]
      · rw [heq_f, hiL, hbdL.eqTA, hbdL.eqSig]

/-- Lower `baseBody` on `(evalFrame L R targetA budget σL, none)` to `evalHPV`. -/
theorem baseBody_calls {B : Basis} {r w T_root M L R targetA budget : ℕ} {p : Program B r}
    {x : List Bool} {l : List HPVFrame} {σL : TMCPU}
    (hOra : OracleSpec p w x T_root M)
    (hctx : EvalCtx p w x T_root M l L R targetA budget σL)
    (hAncM : 2 ≤ budget → 2 * ancFree (oracleEnv r (2 ^ w) l) + 1 ≤ M)
    (hTryC2 : L < R → 2 ≤ budget →
      SimStep p w x T_root l (tryC2Start (evalFrame L R targetA budget σL) (w, 2 ^ w))
        (EvalPost p w (tryC2OrC1 p w x (oracleEnv r (2 ^ w) l) L R targetA budget (σL.toCPU r)))) :
    SimRuns p w x T_root l (evalFrame L R targetA budget σL, none)
      (EvalPost p w (evalHPV p w x (oracleEnv r (2 ^ w) l) L R targetA budget (σL.toCPU r))) := by
  set f0 := evalFrame L R targetA budget σL
  have hf0_cfg := CfgBounded.none
    (frameBounded_evalFrame hctx.leL hctx.leR hctx.targetALt hctx.budgetLe hctx.σLOk)
  by_cases hRL : R ≤ L
  · by_cases hflt : σL.faulted = true
    · refine SimRuns.ret hf0_cfg hctx.cost_le
        (by simp [hpvBody_eq, baseBody, f0, hRL, hflt]) ⟨RetValid.fail, ?_⟩
      simp [evalHPV_eq, hRL, hflt]
    · refine SimRuns.ret (v := ⟨true, false, 0, σL⟩) hf0_cfg hctx.cost_le
        (by simp [hpvBody_eq, baseBody, f0, hRL, Bool.eq_false_iff.mpr hflt])
        ⟨⟨Nat.two_pow_pos w, hctx.σLOk⟩, ?_⟩
      simp [evalHPV_eq, HPVRet.toEval, hRL, Bool.eq_false_iff.mpr hflt]
  · have hLR : L < R := Nat.lt_of_not_le hRL
    by_cases hB2 : budget < 2
    · refine SimRuns.ret hf0_cfg hctx.cost_le
        (by simp [hpvBody_eq, baseBody, f0, hRL, hB2]) ⟨RetValid.fail, ?_⟩
      simp [evalHPV_eq, hRL, hB2]
    · have hB2' : 2 ≤ budget := Nat.le_of_not_lt hB2
      by_cases hflt : σL.faulted = true
      · have hfail0 : (evalBase p w (oracleHPV p w x (oracleEnv r (2 ^ w) l))
            L R targetA (σL.toCPU r)).ok = false :=
          baseStepOk_false_imp_evalBase_false p w _ L R targetA 0 (σL.toCPU r) (by omega)
            (by simp [baseStepOk, runWithOracle, hflt])
        have hunf0 := baseRun_step_phase0 p f0
          { f0 with
            subPhase := 0, i := 0, j := 0, auxCPU := σL, auxBool := false, auxVal := 0, q := 0 }
          (w, 2 ^ w) rfl (by simp [f0, hLR]) (by
            simp only [f0, evalFrame_L, evalFrame_R]
            omega) rfl
        rw [ite_eq_left hflt] at hunf0
        exact ((hTryC2 hLR hB2').mono fun _ ⟨hv, heq⟩ => ⟨hv, heq.trans
          (evalHPV_eq_of_base_fail p w x _ L R targetA budget (σL.toCPU r) hLR hB2'
            hfail0).symm⟩).apply hf0_cfg (by simpa [hpvBody_eq, baseBody, f0, hRL, hB2] using hunf0)
      · have ctx : BaseCtx p w x T_root M l f0 :=
          ⟨hOra, hctx.hlmem, by simp [f0], by simpa [f0] using hLR, by simpa [f0] using hctx.leR,
            by simpa [f0] using hctx.targetALt, by simpa [f0] using hB2',
            by simpa [f0] using hctx.budgetLe, by simpa [f0] using Bool.eq_false_iff.mpr hflt,
            by simpa [f0] using hctx.σLOk, by simpa [f0] using hctx.pot, hAncM hB2',
            by simpa [f0] using hTryC2 hLR hB2'⟩
        have hloop := baseRun_loop_calls ctx (R - L) 0 0 (by simp [f0]) (by
            simp only [f0, evalFrame_L, evalFrame_R]
            omega)
          (Nat.two_pow_pos w) (fun _ h => by omega)
        exact (hloop.mono (by simp [f0])).apply hf0_cfg
          (by simp [hpvBody_eq, baseBody, f0, hRL, hB2])

end Cslib.WordRAM.HPV
