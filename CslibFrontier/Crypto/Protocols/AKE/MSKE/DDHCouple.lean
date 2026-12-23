/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AKE.MSKE.DDHPre
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Terminal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.SuppCases

/-!
# Relational DDH coupling and Hop 3 bound for `twoStageSignedDH`

Couples the presampled no-forgery MSKE challenger `mskePreChallenger` against the stage-indexed
DDH simulator `mskeDDHHandler` via `runWith_map_eq_of_rel_dead`, and derives the complete Hop 3
bound `advantage_simMSKEGame_ddh_le`.
-/

public section

namespace Cslib.Crypto.Protocols.AKE

open Cslib Cslib.Crypto Cslib.Crypto.AKE Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Step-coupling primitives and structural projection helpers -/

private noncomputable def mskeDDHDK (F : PrimeOrderGroupFamily) (d : F.Desc)
    (γ : ZMod (F.order d)) (x y : ℕ) (ideal : Bool) : Option (PMF (List Bool)) :=
  if ideal then
    some (PMF.pure (F.encode d ((if ideal then γ else
      (x : ZMod (F.order d)) * (y : ZMod (F.order d))) • F.generator d)))
  else none

private def mskeDDHCtx (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (pkA skA pkB skB : List Bool) (stage : Fin 2) (x y : ℕ) (γ : ZMod (F.order d))
    (ideal : Bool) : MSKEDDHSimCtx F :=
  ⟨n, d, stage, pkA, skA, pkB, skB,
    F.encode d ((x : ZMod (F.order d)) • F.generator d),
    F.encode d ((y : ZMod (F.order d)) • F.generator d),
    F.encode d ((if ideal then γ else
      (x : ZMod (F.order d)) * (y : ZMod (F.order d))) • F.generator d)⟩

private def mskeDDHStepGoal (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (stage : Fin 2)
    (x y : ℕ) (γ : ZMod (F.order d)) (ideal : Bool)
    (q : MSKEOp × List Bool) (s : MSKEState) (ds : MSKEDDHSimState) : Prop :=
  let h1 := mskePreChallenger F S n d pkA skA pkB skB stage (PMF.pure x) (PMF.pure y)
    (mskeDDHDK F d γ x y ideal)
  let h2 : MSKEOp × List Bool → StateT MSKEDDHSimState PMF (List Bool) :=
    fun q ds =>
      ProbComp.eval (mskeDDHHandler F S (mskeDDHCtx F n d pkA skA pkB skB stage x y γ ideal) q ds)
  (∃ μ : PMF (List Bool × MSKEState × MSKEDDHSimState),
    μ.map (fun z => (z.1, z.2.1)) = h1 q s ∧
    μ.map (fun z => (z.1, z.2.2)) = h2 q ds ∧
    ∀ a' s₁' s₂', (a', s₁', s₂') ∈ μ.support →
      mskeDDHRel F d stage x y s₁' s₂' ∨ (mskeDDHDead1 stage s₁' ∧ s₂'.aborted = true)) ∨
  ((∀ a' s₁', (a', s₁') ∈ (h1 q s).support → mskeDDHDead1 stage s₁') ∧
   (∀ a' s₂', (a', s₂') ∈ (h2 q ds).support → s₂'.aborted = true))

private theorem mskeDDHStep_det {F : PrimeOrderGroupFamily} {S : WordSignatureScheme}
    {n : ℕ} {d : F.Desc} {pkA skA pkB skB : List Bool} {stage : Fin 2}
    {x y : ℕ} {γ : ZMod (F.order d)} {ideal : Bool}
    {q : MSKEOp × List Bool} {s : MSKEState} {ds : MSKEDDHSimState}
    (a : List Bool) (s' : MSKEState) (ds' : MSKEDDHSimState)
    (hL : mskePreChallenger F S n d pkA skA pkB skB stage (PMF.pure x) (PMF.pure y)
      (mskeDDHDK F d γ x y ideal) q s = PMF.pure (a, s'))
    (hR : ProbComp.eval (mskeDDHHandler F S
      (mskeDDHCtx F n d pkA skA pkB skB stage x y γ ideal) q ds) = PMF.pure (a, ds'))
    (hrel' : mskeDDHRel F d stage x y s' ds') :
    mskeDDHStepGoal F S n d pkA skA pkB skB stage x y γ ideal q s ds := by
  refine Or.inl ⟨PMF.pure (a, s', ds'), by rw [PMF.pure_map, hL],
    by simp only [PMF.pure_map, hR], fun _ _ _ hm => ?_⟩
  supp_cases hm
  exact Or.inl hrel'

private theorem mskeDDHStep_map {γ' : Type} {F : PrimeOrderGroupFamily} {S : WordSignatureScheme}
    {n : ℕ} {d : F.Desc} {pkA skA pkB skB : List Bool} {stage : Fin 2}
    {x y : ℕ} {γ : ZMod (F.order d)} {ideal : Bool}
    {q : MSKEOp × List Bool} {s : MSKEState} {ds : MSKEDDHSimState}
    (μ0 : PMF γ') (fA : γ' → List Bool) (f1 : γ' → MSKEState) (f2 : γ' → MSKEDDHSimState)
    (hL : mskePreChallenger F S n d pkA skA pkB skB stage (PMF.pure x) (PMF.pure y)
      (mskeDDHDK F d γ x y ideal) q s = μ0.map fun z => (fA z, f1 z))
    (hR : ProbComp.eval (mskeDDHHandler F S
      (mskeDDHCtx F n d pkA skA pkB skB stage x y γ ideal) q ds) =
      μ0.map fun z => (fA z, f2 z))
    (hrel' : ∀ z ∈ μ0.support, mskeDDHRel F d stage x y (f1 z) (f2 z)) :
    mskeDDHStepGoal F S n d pkA skA pkB skB stage x y γ ideal q s ds := by
  refine Or.inl ⟨μ0.map fun z => (fA z, f1 z, f2 z),
    by simp only [hL, PMF.map_comp, Function.comp_def],
    by simp only [hR, PMF.map_comp, Function.comp_def], fun _ _ _ hm => ?_⟩
  supp_cases hm
  exact Or.inl (hrel' _ ‹_›)

private theorem mskeDDHStep_bindMap {γ₁ γ₂ : Type} {F : PrimeOrderGroupFamily}
    {S : WordSignatureScheme} {n : ℕ} {d : F.Desc} {pkA skA pkB skB : List Bool} {stage : Fin 2}
    {x y : ℕ} {γ : ZMod (F.order d)} {ideal : Bool}
    {q : MSKEOp × List Bool} {s : MSKEState} {ds : MSKEDDHSimState}
    (μ1 : PMF γ₁) (μ2 : γ₁ → PMF γ₂)
    (fA : γ₁ → γ₂ → List Bool) (f1 : γ₁ → γ₂ → MSKEState) (f2 : γ₁ → γ₂ → MSKEDDHSimState)
    (hL : mskePreChallenger F S n d pkA skA pkB skB stage (PMF.pure x) (PMF.pure y)
      (mskeDDHDK F d γ x y ideal) q s =
      μ1.bind fun z₁ => (μ2 z₁).map fun z₂ => (fA z₁ z₂, f1 z₁ z₂))
    (hR : ProbComp.eval (mskeDDHHandler F S
      (mskeDDHCtx F n d pkA skA pkB skB stage x y γ ideal) q ds) =
      μ1.bind fun z₁ => (μ2 z₁).map fun z₂ => (fA z₁ z₂, f2 z₁ z₂))
    (hrel' : ∀ z₁ ∈ μ1.support, ∀ z₂ ∈ (μ2 z₁).support,
      mskeDDHRel F d stage x y (f1 z₁ z₂) (f2 z₁ z₂)) :
    mskeDDHStepGoal F S n d pkA skA pkB skB stage x y γ ideal q s ds := by
  refine Or.inl ⟨μ1.bind fun z₁ => (μ2 z₁).map fun z₂ => (fA z₁ z₂, f1 z₁ z₂, f2 z₁ z₂),
    by simp only [hL, pmf_norm], by simp only [hR, pmf_norm], fun _ _ _ hm => ?_⟩
  supp_cases hm
  exact Or.inl (hrel' _ ‹_› _ ‹_›)

private theorem mskeStructInv_setStage {s : MSKEState} {st : Fin 2} {ss : MSKEStageState}
    (hSI : mskeStructInv s)
    (hfin : (s.stageState st).aFin = true → ss.aFin = true := by exact id)
    (hbfin : (s.stageState st).bFin = true → ss.bFin = true := by exact id)
    (ha1 : st = 1 → ss.aInit = true → s.stage0.aFin = true := by
      intro h1 ha
      subst h1
      exact hSI.2.1 ha)
    (hb1 : st = 1 → ss.bFin = true → s.stage0.bFin = true := by
      intro h1 hb
      subst h1
      exact hSI.2.2 hb) :
    mskeStructInv (s.setStageState st ss) := by
  refine ⟨fun ht => ?_, fun ha => ?_, fun hb => ?_⟩
  · have h1 := hSI.1 (by fin_cases st <;> exact ht)
    have hts : s.testStage = 0 ∨ s.testStage = 1 := by
      generalize s.testStage = t
      fin_cases t <;> simp
    fin_cases st <;> rcases hts with hts | hts <;> cases hr : s.testRole <;>
      simp_all [MSKEState.setStageState, MSKEState.stageState, MSKEStageState.finOf]
  · fin_cases st
    · exact hfin (hSI.2.1 ha)
    · exact ha1 rfl ha
  · fin_cases st
    · exact hbfin (hSI.2.2 hb)
    · exact hb1 rfl hb

private structure MSKEDDHProj (s st2 : MSKEState) : Prop where
  corruptA : st2.corruptA = s.corruptA
  corruptB : st2.corruptB = s.corruptB
  tested : st2.tested = s.tested
  testStage : st2.testStage = s.testStage
  fresh : mskeFreshBool st2 = mskeFreshBool s
  initBlocked : ∀ st, mskeInitBlocked st2 st = mskeInitBlocked s st
  respBlocked : ∀ st, mskeRespBlocked st2 st = mskeRespBlocked s st
  finBlocked : ∀ st, mskeFinBlocked st2 st = mskeFinBlocked s st
  bindInit : ∀ st, mskeBindInit st2 st = mskeBindInit s st
  bindRespA : ∀ st, mskeBindRespA st2 st = mskeBindRespA s st
  bindRespB : ∀ st, mskeBindRespB st2 st = mskeBindRespB s st
  bindFinB : ∀ st, mskeBindFinB st2 st = mskeBindFinB s st
  forgeA : ∀ st sh, mskeForgeCondA st2 st sh = mskeForgeCondA s st sh
  forgeB : ∀ st sh1 sh2, mskeForgeCondB st2 st sh1 sh2 = mskeForgeCondB s st sh1 sh2
  aSent : ∀ st, (st2.stageState st).aSent = (s.stageState st).aSent
  finOf : ∀ st r, (st2.stageState st).finOf r = (s.stageState st).finOf r
  aCorruptAtAccept : ∀ st, (st2.stageState st).aCorruptAtAccept = (s.stageState st).aCorruptAtAccept
  bCorruptAtAccept : ∀ st, (st2.stageState st).bCorruptAtAccept = (s.stageState st).bCorruptAtAccept

private theorem mskeDDH_eq_proj {s st2 : MSKEState} {stage : Fin 2}
    (heq : st2 = s.setStageState stage
      { s.stageState stage with
        aEph := (st2.stageState stage).aEph,
        aKey := (st2.stageState stage).aKey,
        bKey := (st2.stageState stage).bKey }) :
    MSKEDDHProj s st2 := by
  rw [heq]
  constructor
  all_goals
    try (fin_cases stage <;> rfl)
    try
      intro st
      fin_cases stage <;> fin_cases st <;> rfl
    try
      intro st _
      fin_cases stage <;> fin_cases st <;> rfl
    try
      intro st _ _
      fin_cases stage <;> fin_cases st <;> rfl
  · have hts : s.testStage = 0 ∨ s.testStage = 1 := by
      generalize s.testStage = t
      fin_cases t <;> simp
    fin_cases stage <;> rcases hts with hts | hts <;>
      simp [mskeFreshBool, MSKEStageState.freshBool, MSKEStageState.finOf,
        MSKEState.setStageState, MSKEState.stageState, hts]

private theorem mskeDDHRel_setStage {F : PrimeOrderGroupFamily} {d : F.Desc} {stage : Fin 2}
    {x y : ℕ} {s : MSKEState} {ds : MSKEDDHSimState} {st : Fin 2}
    {ss1 ss2 : MSKEStageState}
    (hr : mskeDDHRel F d stage x y s ds)
    (hSI' : mskeStructInv (s.setStageState st ss1))
    (hupd : if st == stage then
        ss2 = { ss1 with aEph := ss2.aEph, aKey := ss2.aKey, bKey := ss2.bKey }
      else ss2 = ss1)
    (hAInit' : st = stage → ss1.aInit = true →
      ss1.aEph = encNat x ∧
        (decSignedShareMsg.decode ss1.aSent).share =
          F.encode d ((x : ZMod (F.order d)) • F.generator d) := by
      intro hst ha
      first
      | contradiction
      | try subst hst
        rcases hr with ⟨_, _, _, hA, _, _⟩
        simpa using hA ha)
    (hBFin' : st = stage → ss1.bFin = true →
      (decSignedShareMsg.decode ss1.bSent).share =
          F.encode d ((y : ZMod (F.order d)) • F.generator d) ∧
        ss1.bCorruptAtAccept = false ∧
        (decSignedShareMsg.decode ss1.bRecv).share =
          F.encode d ((x : ZMod (F.order d)) • F.generator d) ∧
        ss1.bKey =
          F.encode d (((x : ZMod (F.order d)) * (y : ZMod (F.order d))) • F.generator d) := by
      intro hst hb
      first
      | contradiction
      | try subst hst
        rcases hr with ⟨_, _, _, _, hB, _⟩
        simpa using hB hb)
    (hAFin' : st = stage → ss1.aFin = true → ss1.aCorruptAtAccept = false →
      ss1.aKey =
        F.encode d (((x : ZMod (F.order d)) * (y : ZMod (F.order d))) • F.generator d) := by
      intro hst ha hnc
      first
      | contradiction
      | try subst hst
        rcases hr with ⟨_, _, _, _, _, hF⟩
        simpa using hF ha hnc) :
    mskeDDHRel F d stage x y (s.setStageState st ss1)
      { ds with st := ds.st.setStageState st ss2 } := by
  rcases hr with ⟨hab, _, hEq, hAInit, hBFin, hAFin⟩
  refine ⟨hab, hSI', ?_, ?_, ?_, ?_⟩
  · have hst : stage = 0 ∨ stage = 1 := by fin_cases stage <;> simp
    have hst' : st = 0 ∨ st = 1 := by fin_cases st <;> simp
    rcases hst with rfl | rfl <;> rcases hst' with rfl | rfl <;>
      simp only [MSKEState.setStageState, MSKEState.stageState, beq_self_eq_true,
        show ((1 : Fin 2) == 0) = false from rfl, show ((0 : Fin 2) == 1) = false from rfl,
        Bool.false_eq_true, ↓reduceIte] at hEq hupd ⊢
    all_goals rw [hupd, hEq]
  · by_cases hstEq : st = stage
    · subst hstEq
      simpa using hAInit' rfl
    · simpa [MSKEState.stageState_setStageState_ne s hstEq] using hAInit
  · by_cases hstEq : st = stage
    · subst hstEq
      simpa using hBFin' rfl
    · simpa [MSKEState.stageState_setStageState_ne s hstEq] using hBFin
  · by_cases hstEq : st = stage
    · subst hstEq
      simpa using hAFin' rfl
    · simpa [MSKEState.stageState_setStageState_ne s hstEq] using hAFin

/-! ### Stage-parameterized per-operation coupling lemmas -/

private theorem mskeDDH_stageOp_eq {F : PrimeOrderGroupFamily} {S : WordSignatureScheme}
    {n : ℕ} {d : F.Desc} {pkA skA pkB skB : List Bool} {stage : Fin 2}
    (st : Fin 2) (req : List Bool) (s : MSKEState) (ds : MSKEDDHSimState)
    (hab : ds.aborted = false) :
    (∀ dX dY dK, mskePreChallenger F S n d pkA skA pkB skB stage dX dY dK
        (if st == 0 then .sendStage0Init else .sendStage1Init, req) s =
        simMSKEInit F S d pkA skA pkB (if st == stage then dX else ProbComp.eval (F.sampleExp n d))
          st s) ∧
    (∀ ctx, ProbComp.eval (mskeDDHHandler F S ctx
        (if st == 0 then .sendStage0Init else .sendStage1Init, req) ds) =
        ProbComp.eval (mskeDDHInit F S st ctx ds)) ∧
    (∀ dX dY dK, mskePreChallenger F S n d pkA skA pkB skB stage dX dY dK
        (if st == 0 then .sendStage0Respond else .sendStage1Respond, req) s =
        simMSKERespond F S d pkA pkB skB
          (if st == stage then dY else ProbComp.eval (F.sampleExp n d)) true st req s) ∧
    (∀ ctx, ProbComp.eval (mskeDDHHandler F S ctx
        (if st == 0 then .sendStage0Respond else .sendStage1Respond, req) ds) =
        ProbComp.eval (mskeDDHRespond F S st ctx req ds)) ∧
    (∀ dX dY dK, mskePreChallenger F S n d pkA skA pkB skB stage dX dY dK
        (if st == 0 then .sendStage0Finish else .sendStage1Finish, req) s =
        simMSKEFinish F S d pkA pkB true st req s) ∧
    (∀ ctx, ProbComp.eval (mskeDDHHandler F S ctx
        (if st == 0 then .sendStage0Finish else .sendStage1Finish, req) ds) =
        ProbComp.eval (mskeDDHFinish F S st ctx req ds)) := by
  fin_cases st <;>
    refine ⟨fun _ _ _ => ?_, fun _ => ?_, fun _ _ _ => ?_, fun _ => ?_, fun _ _ _ => ?_,
      fun _ => ?_⟩ <;>
    simp [mskePreChallenger, mskeSimChallenger, mskeDDHHandler, hab]

private theorem mskeDDH_couple_init {F : PrimeOrderGroupFamily} {S : WordSignatureScheme}
    {n : ℕ} {d : F.Desc} {pkA skA pkB skB : List Bool} {stage : Fin 2}
    {x y : ℕ} {γ : ZMod (F.order d)} {ideal : Bool}
    (st : Fin 2) (req : List Bool) (s : MSKEState) (ds : MSKEDDHSimState)
    (hr : mskeDDHRel F d stage x y s ds) :
    mskeDDHStepGoal F S n d pkA skA pkB skB stage x y γ ideal
      (if st == 0 then .sendStage0Init else .sendStage1Init, req) s ds := by
  have ⟨hab, hSI, hEq, hAInit, hBFin, hAFin⟩ := hr
  have hpr := mskeDDH_eq_proj hEq
  obtain ⟨hLOp, hROp, _⟩ := mskeDDH_stageOp_eq (F := F) (S := S) (n := n) (d := d)
    (pkA := pkA) (skA := skA) (pkB := pkB) (skB := skB) (stage := stage) st req s ds hab
  by_cases hblk : mskeInitBlocked s st = true
  · exact mskeDDHStep_det [] s ds
      (by simp only [hLOp, simMSKEInit, hblk, ↓reduceIte])
      (by simp only [hROp, mskeDDHInit, hpr.initBlocked st, hblk, ↓reduceIte, ProbComp.eval_pure])
      hr
  · have hSI' (e msg : List Bool) := mskeStructInv_setStage hSI (ss :=
      { s.stageState st with aInit := true, aEph := e, aSent := msg })
      (ha1 := fun h1 _ => by
        subst h1
        cases h : s.stage0.aFin <;> simp_all [-hEq, mskeInitBlocked])
    by_cases hstEq : st = stage
    · subst hstEq
      let uW := F.encode d ((x : ZMod (F.order d)) • F.generator d)
      refine mskeDDHStep_map (ProbComp.eval (S.sign skA (encMSKEAuthPayload ⟨mskeInitTag st,
          pkA, pkB, mskeBindInit s st, uW, []⟩)))
        (fun sig => encSignedShareMsg ⟨uW, sig⟩)
        (fun sig => s.setStageState st { s.stageState st with
          aInit := true, aEph := encNat x, aSent := encSignedShareMsg ⟨uW, sig⟩ })
        (fun sig => { ds with st := (ds.st.setStageState st { ds.st.stageState st with
          aInit := true, aSent := encSignedShareMsg ⟨uW, sig⟩ }) })
        (by simp only [hLOp, simMSKEInit, ite_eq_right hblk, beq_self_eq_true, ↓reduceIte,
          PMF.pure_bind, uW, F.smul_encode])
        (by simp only [hROp, mskeDDHInit, hpr.initBlocked st, ite_eq_right hblk, mskeDDHCtx,
          beq_self_eq_true, ↓reduceIte, hpr.bindInit st, pmf_norm, PMF.map, uW])
        fun sig _ => mskeDDHRel_setStage hr (hSI' _ _)
          (by
            conv_lhs => rw [hEq, MSKEState.stageState_setStageState_self]
            simp)
          (hAInit' := fun _ _ =>
            ⟨by simp, by simp [uW, -encSignedShareMsg_apply, decSignedShareMsg.decode_enc]⟩)
    · have hne : (st == stage) = false := beq_false_of_ne hstEq
      have hstSame : ds.st.stageState st = s.stageState st := by
        rw [hEq, MSKEState.stageState_setStageState_ne s (Ne.symm hstEq)]
      let shX (x' : ℕ) := F.smul (d, x', F.encode d (F.generator d))
      refine mskeDDHStep_bindMap (ProbComp.eval (F.sampleExp n d))
        (fun x' => ProbComp.eval (S.sign skA (encMSKEAuthPayload ⟨mskeInitTag st, pkA, pkB,
          mskeBindInit s st, shX x', []⟩)))
        (fun x' sig => encSignedShareMsg ⟨shX x', sig⟩)
        (fun x' sig => s.setStageState st { s.stageState st with
          aInit := true, aEph := encNat x', aSent := encSignedShareMsg ⟨shX x', sig⟩ })
        (fun x' sig => { ds with st := (ds.st.setStageState st { ds.st.stageState st with
          aInit := true, aEph := encNat x', aSent := encSignedShareMsg ⟨shX x', sig⟩ }) })
        (by simp only [hLOp, simMSKEInit, ite_eq_right hblk, hne, Bool.false_eq_true, ↓reduceIte,
          shX])
        (by simp only [hROp, mskeDDHInit, hpr.initBlocked st, ite_eq_right hblk, mskeDDHCtx,
          beq_false_of_ne (Ne.symm hstEq), Bool.false_eq_true, ↓reduceIte, hpr.bindInit st,
          pmf_norm, PMF.map, shX])
        fun x' _ sig _ => mskeDDHRel_setStage hr (hSI' _ _) (by simp [hne, hstSame])

private theorem mskeDDH_couple_respond {F : PrimeOrderGroupFamily} {S : WordSignatureScheme}
    {n : ℕ} {d : F.Desc} {pkA skA pkB skB : List Bool} {stage : Fin 2}
    {x y : ℕ} {γ : ZMod (F.order d)} {ideal : Bool}
    (st : Fin 2) (req : List Bool) (s : MSKEState) (ds : MSKEDDHSimState)
    (hr : mskeDDHRel F d stage x y s ds) :
    mskeDDHStepGoal F S n d pkA skA pkB skB stage x y γ ideal
      (if st == 0 then .sendStage0Respond else .sendStage1Respond, req) s ds := by
  have ⟨hab, hSI, hEq, hAInit, _⟩ := hr
  have hpr := mskeDDH_eq_proj hEq
  obtain ⟨_, _, hLOp, hROp, _⟩ := mskeDDH_stageOp_eq (F := F) (S := S) (n := n) (d := d)
    (pkA := pkA) (skA := skA) (pkB := pkB) (skB := skB) (stage := stage) st req s ds hab
  let w := decSignedShareMsg.decode req
  by_cases hblk : mskeRespBlocked s st = true
  · exact mskeDDHStep_det (encRespondReply ⟨[], false⟩) s ds
      (by simp only [hLOp, simMSKERespond, hblk, ↓reduceIte])
      (by simp only [hROp, mskeDDHRespond, hpr.respBlocked st, hblk, ↓reduceIte,
        ProbComp.eval_pure])
      hr
  · have hblkF := Bool.eq_false_iff.mpr hblk
    by_cases hv : (encSignedShareMsg w == req &&
        S.verify pkA (encMSKEAuthPayload ⟨mskeInitTag st, pkA, pkB, mskeBindRespA s st,
          w.share, []⟩) w.sig) = true
    · by_cases hfa : mskeForgeCondA s st w.share = true
      · exact mskeDDHStep_det (encRespondReply ⟨[], false⟩) s ds
          (by simp only [hLOp, simMSKERespond, hblkF, hv, hfa, Bool.true_and, Bool.false_eq_true,
            ↓reduceIte, w])
          (by simp only [hROp, mskeDDHRespond, hpr.respBlocked st, hpr.bindRespA st, hpr.forgeA st,
            mskeDDHCtx, hblkF, hv, hfa, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, w])
          hr
      · have hfaF := Bool.eq_false_iff.mpr hfa
        let mkB (s0 : MSKEState) (sh sig k : List Bool) (cor : Bool) := s0.setStageState st
          { s0.stageState st with
            bFin := true, bRecv := req, bSent := encSignedShareMsg ⟨sh, sig⟩, bKey := k,
            bCorruptAtAccept := cor }
        have hSI' (sh sig k : List Bool) (cor : Bool) : mskeStructInv (mkB s sh sig k cor) :=
          mskeStructInv_setStage hSI (hbfin := fun _ => rfl)
            (hb1 := fun h1 _ => by cases h : s.stage0.bFin <;> simp_all [-hEq, mskeRespBlocked])
        by_cases hstEq : st = stage
        · subst hstEq
          by_cases hcor : (s.corruptA || s.corruptB) = true
          · refine Or.inr ⟨fun _ _ hm => ?_, fun _ _ hm => ?_⟩
            · have hSI1 := mskeStructInv_pres _ _ _ _ _ _ _ _ _ _ _ _ _ _ hSI _ _ hm
              simp only [hLOp, simMSKERespond, hblkF, hv, hfaF, Bool.true_and, Bool.false_eq_true,
                beq_self_eq_true, ↓reduceIte, PMF.pure_bind, w] at hm
              supp_cases hm
              exact ⟨hSI1, Or.inr (Or.inr (Or.inr (Or.inr ⟨by simp, by simp [hcor]⟩)))⟩
            · simp only [hROp, mskeDDHRespond, hpr.respBlocked st, hpr.bindRespA st, hpr.forgeA st,
                hpr.corruptA, hpr.corruptB, mskeDDHCtx, hblkF, hv, hfaF, hcor, beq_self_eq_true,
                Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, w] at hm
              supp_cases hm
              rfl
          · let e (z : ZMod (F.order d)) := F.encode d (z • F.generator d)
            have hwShare : w.share = e x := by
              have hcA : s.corruptA = false := by cases h : s.corruptA <;> simp [h] at hcor ⊢
              simp only [mskeForgeCondA, hcA, Bool.not_false, Bool.true_and, Bool.or_eq_false_iff,
                Bool.not_eq_false', bne_eq_false_iff_eq] at hfaF
              exact hfaF.2.trans (hAInit hfaF.1.1).2
            refine mskeDDHStep_map (ProbComp.eval (S.sign skB (encMSKEAuthPayload ⟨mskeRespTag st,
                pkA, pkB, mskeBindRespB s st, e x, e y⟩)))
              (fun sig => encRespondReply ⟨encSignedShareMsg ⟨e y, sig⟩, true⟩)
              (fun sig => mkB s (e y) sig (e (x * y)) false)
              (fun sig => { ds with st := (mkB ds.st (e y) sig (e (if ideal then γ else x * y))
                false) })
              (by
                simp only [hLOp, simMSKERespond, hblkF, hv, hfaF, Bool.true_and,
                  Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, PMF.pure_bind, w]
                simp only [show (decSignedShareMsg.decode req).share = e x from hwShare, e,
                  F.smul_encode, smul_smul, mul_comm, Bool.eq_false_iff.mpr hcor, mkB])
              (by simp only [hROp, mskeDDHRespond, hpr.respBlocked st, hpr.bindRespA st,
                hpr.bindRespB st, hpr.forgeA st, hpr.corruptA, hpr.corruptB, mskeDDHCtx, hblkF, hv,
                hfaF, ite_eq_right hcor, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
                pmf_norm, PMF.map, mkB, e, w])
              fun sig _ => mskeDDHRel_setStage hr (hSI' _ _ _ false)
                (by
                  dsimp only [mkB]
                  conv_lhs => rw [hEq, MSKEState.stageState_setStageState_self]
                  simp)
                (hBFin' := fun _ _ => ⟨by simp [e, -encSignedShareMsg_apply,
                  decSignedShareMsg.decode_enc], rfl, by simpa [w, e] using hwShare,
                  by simp [e]⟩)
        · have hne := beq_false_of_ne hstEq
          have hstSame : ds.st.stageState st = s.stageState st := by
            rw [hEq, MSKEState.stageState_setStageState_ne s (Ne.symm hstEq)]
          let shY (y' : ℕ) := F.smul (d, y', F.encode d (F.generator d))
          refine mskeDDHStep_bindMap (ProbComp.eval (F.sampleExp n d))
            (fun y' => ProbComp.eval (S.sign skB (encMSKEAuthPayload ⟨mskeRespTag st, pkA, pkB,
              mskeBindRespB s st, w.share, shY y'⟩)))
            (fun y' sig => encRespondReply ⟨encSignedShareMsg ⟨shY y', sig⟩, true⟩)
            (fun y' sig => mkB s (shY y') sig (F.smul (d, y', w.share)) (s.corruptA || s.corruptB))
            (fun y' sig => { ds with st := (mkB ds.st (shY y') sig (F.smul (d, y', w.share))
              (s.corruptA || s.corruptB)) })
            (by simp only [hLOp, simMSKERespond, hblkF, hv, hfaF, Bool.true_and, hne,
              Bool.false_eq_true, ↓reduceIte, mkB, shY, w])
            (by simp only [hROp, mskeDDHRespond, hpr.respBlocked st, hpr.bindRespA st,
              hpr.bindRespB st, hpr.forgeA st, hpr.corruptA, hpr.corruptB, mskeDDHCtx, hblkF, hv,
              hfaF, beq_false_of_ne (Ne.symm hstEq), Bool.false_eq_true, ↓reduceIte, pmf_norm,
              PMF.map, mkB, shY, w])
            fun y' _ sig _ => mskeDDHRel_setStage hr (hSI' _ _ _ _) (by simp [hne, hstSame])
    · exact mskeDDHStep_det (encRespondReply ⟨[], false⟩) s ds
        (by simp only [hLOp, simMSKERespond, hblkF, Bool.false_eq_true, ite_eq_right hv,
          ↓reduceIte, w])
        (by simp only [hROp, mskeDDHRespond, hpr.respBlocked st, hpr.bindRespA st, mskeDDHCtx,
          hblkF, Bool.false_eq_true, ite_eq_right hv, ↓reduceIte, ProbComp.eval_pure, w])
        hr

private theorem mskeDDH_couple_finish {F : PrimeOrderGroupFamily} {S : WordSignatureScheme}
    {n : ℕ} {d : F.Desc} {pkA skA pkB skB : List Bool} {stage : Fin 2}
    {x y : ℕ} {γ : ZMod (F.order d)} {ideal : Bool}
    (st : Fin 2) (req : List Bool) (s : MSKEState) (ds : MSKEDDHSimState)
    (hr : mskeDDHRel F d stage x y s ds) :
    mskeDDHStepGoal F S n d pkA skA pkB skB stage x y γ ideal
      (if st == 0 then .sendStage0Finish else .sendStage1Finish, req) s ds := by
  have ⟨hab, hSI, hEq, hAInit, hBFin, _⟩ := hr
  have hpr := mskeDDH_eq_proj hEq
  obtain ⟨_, _, _, _, hLOp, hROp⟩ := mskeDDH_stageOp_eq (F := F) (S := S) (n := n) (d := d)
    (pkA := pkA) (skA := skA) (pkB := pkB) (skB := skB) (stage := stage) st req s ds hab
  let w1 := decSignedShareMsg.decode (s.stageState st).aSent
  let w2 := decSignedShareMsg.decode req
  by_cases hblk : mskeFinBlocked s st = true
  · exact mskeDDHStep_det (encBool false) s ds
      (by simp only [hLOp, simMSKEFinish, hblk, ↓reduceIte])
      (by simp only [hROp, mskeDDHFinish, hpr.finBlocked st, hblk, ↓reduceIte, ProbComp.eval_pure])
      hr
  · have hblkF : mskeFinBlocked s st = false := Bool.eq_false_iff.mpr hblk
    by_cases hv : (encSignedShareMsg w2 == req &&
        S.verify pkB (encMSKEAuthPayload ⟨mskeRespTag st, pkA, pkB, mskeBindFinB s st,
          w1.share, w2.share⟩) w2.sig) = true
    · by_cases hfb : mskeForgeCondB s st w1.share w2.share = true
      · exact mskeDDHStep_det (encBool false) s ds
          (by simp only [hLOp, simMSKEFinish, hblkF, hv, hfb, Bool.true_and, Bool.false_eq_true,
            ↓reduceIte, w1, w2])
          (by simp only [hROp, mskeDDHFinish, hpr.finBlocked st, hpr.bindFinB st, hpr.forgeB st,
            hpr.aSent st, mskeDDHCtx, hblkF, hv, hfb, Bool.false_eq_true, ↓reduceIte,
            ProbComp.eval_pure, w1, w2])
          hr
      · have hfbF := Bool.eq_false_iff.mpr hfb
        let kL := F.smul (d, ofBits (s.stageState st).aEph, w2.share)
        let kR := if stage == st then F.encode d ((if ideal then γ else
            (x : ZMod (F.order d)) * (y : ZMod (F.order d))) • F.generator d)
          else F.smul (d, ofBits (ds.st.stageState st).aEph, w2.share)
        have hSI' := mskeStructInv_setStage hSI (ss := { s.stageState st with
          aFin := true, aRecv := req, aKey := kL, aCorruptAtAccept := s.corruptA || s.corruptB })
          (hfin := fun _ => rfl)
        refine mskeDDHStep_det (encBool true)
          (s.setStageState st { s.stageState st with
            aFin := true, aRecv := req, aKey := kL, aCorruptAtAccept := s.corruptA || s.corruptB })
          { ds with st := (ds.st.setStageState st { ds.st.stageState st with
            aFin := true, aRecv := req, aKey := kR,
            aCorruptAtAccept := s.corruptA || s.corruptB }) }
          (by simp only [hLOp, simMSKEFinish, hblkF, hv, hfbF, Bool.true_and, Bool.false_eq_true,
            ↓reduceIte, kL, w1, w2])
          (by simp only [hROp, mskeDDHFinish, hpr.finBlocked st, hpr.bindFinB st, hpr.forgeB st,
            hpr.aSent st, hpr.corruptA, hpr.corruptB, mskeDDHCtx, hblkF, hv, hfbF,
            Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, kR, w1, w2])
          (mskeDDHRel_setStage hr hSI' (by
            by_cases hstEq : st = stage
            · subst hstEq
              conv_lhs => rw [hEq, MSKEState.stageState_setStageState_self]
              simp [kR]
            · have hstSame : ds.st.stageState st = s.stageState st := by
                rw [hEq, MSKEState.stageState_setStageState_ne s (Ne.symm hstEq)]
              simp [beq_false_of_ne hstEq, beq_false_of_ne (Ne.symm hstEq), kL, kR, hstSame])
            (hAFin' := fun hstEq _ _ => by
              subst hstEq
              have hcB : s.corruptB = false := by cases h : s.corruptB <;> simp_all [-hEq]
              have hAI : (s.stageState st).aInit = true := by
                cases h : (s.stageState st).aInit <;> simp_all [-hEq, mskeFinBlocked]
              simp only [mskeForgeCondB, hcB, Bool.not_false, Bool.true_and, Bool.or_eq_false_iff,
                Bool.not_eq_false', bne_eq_false_iff_eq] at hfbF
              simp only [kL, (hAInit hAI).1,
                show ofBits (encNat x) = x from Decoder.nat.decode_enc x,
                w2, hfbF.2, (hBFin hfbF.1.1.1).1, F.smul_encode, smul_smul]))
    · exact mskeDDHStep_det (encBool false) s ds
        (by simp only [hLOp, simMSKEFinish, hblkF, Bool.false_eq_true, ite_eq_right hv, ↓reduceIte,
          w1, w2])
        (by simp only [hROp, mskeDDHFinish, hpr.finBlocked st, hpr.bindFinB st, hpr.aSent st,
          mskeDDHCtx, hblkF, Bool.false_eq_true, ite_eq_right hv, ↓reduceIte, ProbComp.eval_pure,
          w1, w2])
        hr

private theorem mskeDDH_couple_oracle {F : PrimeOrderGroupFamily} {S : WordSignatureScheme}
    {n : ℕ} {d : F.Desc} {pkA skA pkB skB : List Bool} {stage : Fin 2}
    {x y : ℕ} {γ : ZMod (F.order d)} {ideal : Bool}
    (op : MSKEOp) (req : List Bool) (s : MSKEState) (ds : MSKEDDHSimState)
    (hop : op = .getParams ∨ op = .revealStage ∨ op = .corrupt)
    (hr : mskeDDHRel F d stage x y s ds) :
    mskeDDHStepGoal F S n d pkA skA pkB skB stage x y γ ideal (op, req) s ds := by
  have ⟨hab, hSI, hEq, hAInit, hBFin, hAFin⟩ := hr
  have hpr := mskeDDH_eq_proj hEq
  cases op with
  | getParams =>
    exact mskeDDHStep_det (encAKEPublic F.Desc F.encDesc ⟨d, pkA, pkB⟩) s ds rfl
      (by simp [mskeDDHHandler, mskeDDHCtx, hab]) hr
  | revealStage =>
    rcases hsq : decMSKEStageQuery.decode req with ⟨r, st⟩
    by_cases hfin : (s.stageState st).finOf r = true
    · by_cases hstEq : st = stage
      · subst hstEq
        refine Or.inr ⟨fun _ _ hm => ?_, fun _ _ hm => ?_⟩
        · have hSI1 := mskeStructInv_pres _ _ _ _ _ _ _ _ _ _ _ _ _ _ hSI _ _ hm
          simp only [mskePreChallenger, mskeSimChallenger, hsq, hfin, ↓reduceIte] at hm
          supp_cases hm
          refine ⟨hSI1, ?_⟩
          cases r <;> simp [MSKEStageState.markRevealed]
        · simp only [mskeDDHHandler, mskeDDHOracleHandler, mskeDDHCtx, hab, reduceCtorEq,
            beq_self_eq_true, beq_iff_eq, Bool.false_eq_true, ↓reduceIte, hsq, hpr.finOf st, hfin,
            ProbComp.eval_pure] at hm
          supp_cases hm
          rfl
      · have hne' : (stage == st) = false := beq_false_of_ne (Ne.symm hstEq)
        have hstSame : ds.st.stageState st = s.stageState st := by
          rw [hEq, MSKEState.stageState_setStageState_ne s (Ne.symm hstEq)]
        have hSI' : mskeStructInv (s.setStageState st ((s.stageState st).markRevealed r)) := by
          cases r <;> exact mskeStructInv_setStage hSI
        exact mskeDDHStep_det ((s.stageState st).keyOf r)
          (s.setStageState st ((s.stageState st).markRevealed r))
          { ds with st := (ds.st.setStageState st ((ds.st.stageState st).markRevealed r)) }
          (by simp only [mskePreChallenger, mskeSimChallenger, hsq, hfin, ↓reduceIte])
          (by simp only [mskeDDHHandler, mskeDDHOracleHandler, mskeDDHCtx, hab, reduceCtorEq,
            beq_self_eq_true, beq_iff_eq, Bool.false_eq_true, ↓reduceIte, hsq, hstSame, hfin,
            hne', ProbComp.eval_pure])
          (mskeDDHRel_setStage hr hSI' (by simp [beq_false_of_ne hstEq, hstSame]))
    · exact mskeDDHStep_det [] s ds
        (by simp only [mskePreChallenger, mskeSimChallenger, hsq, ite_eq_right hfin])
        (by simp only [mskeDDHHandler, mskeDDHOracleHandler, mskeDDHCtx, hab, reduceCtorEq,
          beq_self_eq_true, beq_iff_eq, Bool.false_eq_true, ↓reduceIte, hsq, hpr.finOf st,
          ite_eq_right hfin, ProbComp.eval_pure])
        hr
  | corrupt =>
    cases hrole : decRole.decode req with
    | left =>
      refine mskeDDHStep_det skA { s with corruptA := true }
        { ds with st := { ds.st with corruptA := true } }
        (by simp [mskePreChallenger, mskeSimChallenger, hrole])
        (by simp [mskeDDHHandler, mskeDDHOracleHandler, mskeDDHCtx, hab, hrole])
        ⟨hab, hSI, ?_, hAInit, hBFin, hAFin⟩
      rw [hEq]
      fin_cases stage <;> rfl
    | right =>
      refine mskeDDHStep_det skB { s with corruptB := true }
        { ds with st := { ds.st with corruptB := true } }
        (by simp [mskePreChallenger, mskeSimChallenger, hrole])
        (by simp [mskeDDHHandler, mskeDDHOracleHandler, mskeDDHCtx, hab, hrole])
        ⟨hab, hSI, ?_, hAInit, hBFin, hAFin⟩
      rw [hEq]
      fin_cases stage <;> rfl
  | _ => rcases hop with h | h | h <;> cases h

private theorem mskeDDH_couple_testStage {F : PrimeOrderGroupFamily} {S : WordSignatureScheme}
    {n : ℕ} {d : F.Desc} {pkA skA pkB skB : List Bool} {stage : Fin 2}
    {x y : ℕ} {γ : ZMod (F.order d)} {ideal : Bool}
    (req : List Bool) (s : MSKEState) (ds : MSKEDDHSimState)
    (hr : mskeDDHRel F d stage x y s ds) :
    mskeDDHStepGoal F S n d pkA skA pkB skB stage x y γ ideal (.testStage, req) s ds := by
  have ⟨hab, hSI, hEq, hAInit, hBFin, hAFin⟩ := hr
  have hpr := mskeDDH_eq_proj hEq
  rcases hsq : decMSKEStageQuery.decode req with ⟨r, st⟩
  let cAcc := if r == .left then (s.stageState st).aCorruptAtAccept
    else (s.stageState st).bCorruptAtAccept
  by_cases hgo : (!s.tested && (s.stageState st).finOf r) = true
  · obtain ⟨ht, hfin⟩ : s.tested = false ∧ (s.stageState st).finOf r = true := by simpa using hgo
    by_cases habT : (st != stage || cAcc) = true
    · refine Or.inr ⟨fun _ _ hm => ?_, fun _ _ hm => ?_⟩
      · have hSI1 := mskeStructInv_pres _ _ _ _ _ _ _ _ _ _ _ _ _ _ hSI _ _ hm
        simp only [mskePreChallenger, mskeSimChallenger, mskeDDHDK, ht, Bool.false_eq_true, hsq,
          hfin, ↓reduceIte] at hm
        cases ideal <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm
        all_goals
          supp_cases hm
          refine ⟨hSI1, Or.inl ⟨rfl, ?_⟩⟩
          by_cases hstEq : st = stage
          · subst hstEq
            exact Or.inr (by cases r <;> simp_all [-hEq, cAcc, mskeFreshBool,
              MSKEStageState.freshBool, MSKEStageState.finOf, MSKEState.stageState])
          · exact Or.inl hstEq
      · simp only [cAcc, beq_iff_eq] at habT
        simp only [mskeDDHHandler, mskeDDHOracleHandler, mskeDDHCtx, hab, reduceCtorEq, beq_iff_eq,
          hpr.tested, hsq, hpr.finOf st, hpr.aCorruptAtAccept st, hpr.bCorruptAtAccept st, ht, hfin,
          Bool.false_eq_true, habT, ↓reduceIte, ProbComp.eval_pure] at hm
        supp_cases hm
        rfl
    · have ⟨hstEq, hcF⟩ : st = stage ∧ cAcc = false := by
        cases h1 : (st != stage) <;> cases h2 : cAcc <;> simp_all [-hEq]
      subst hstEq
      simp only [cAcc, beq_iff_eq] at hcF
      have hKey : (s.stageState st).keyOf r = F.encode d
          (((x : ZMod (F.order d)) * (y : ZMod (F.order d))) • F.generator d) := by
        cases r
        · exact hAFin hfin hcF
        · have ⟨_, _, _, hKeyB⟩ := hBFin hfin
          exact hKeyB
      refine mskeDDHStep_det (encSilentOption encBits (some (F.encode d ((if ideal then γ else
          (x : ZMod (F.order d)) * (y : ZMod (F.order d))) • F.generator d))))
        { s with tested := true, testRole := r, testStage := st }
        { ds with st := { ds.st with tested := true, testRole := r, testStage := st } }
        (by cases ideal <;> simp only [mskePreChallenger, mskeSimChallenger, mskeDDHDK, ht,
          Bool.false_eq_true, hsq, hfin, ↓reduceIte, PMF.pure_map, hKey])
        (by simp only [mskeDDHHandler, mskeDDHOracleHandler, mskeDDHCtx, hab, reduceCtorEq,
          beq_iff_eq, hpr.tested, hsq, hpr.finOf st, hpr.aCorruptAtAccept st,
          hpr.bCorruptAtAccept st, ht, hfin, bne_self_eq_false, Bool.false_or, hcF,
          Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure])
        ⟨hab, ⟨fun _ => hfin, hSI.2.1, hSI.2.2⟩,
          (by
            rw [hEq]
            fin_cases st <;> rfl),
          hAInit, hBFin, hAFin⟩
  · exact mskeDDHStep_det [] s ds
      (by cases h1 : s.tested <;> cases h2 : (s.stageState st).finOf r <;>
        simp_all [-hEq, mskePreChallenger, mskeSimChallenger])
      (by cases h1 : s.tested <;> cases h2 : (s.stageState st).finOf r <;>
        simp_all [-hEq, mskeDDHHandler, mskeDDHOracleHandler,
          hpr.tested, hpr.finOf st, ProbComp.eval_pure])
      hr

/-! ### Relational coupling and Hop 3 bound (`advantage_simMSKEGame_ddh_le`) -/

/-- Exact relational DDH coupling between `mskePreChallenger` (with fixed exponents `x, y`) and
the stage-indexed DDH simulator `mskeDDHHandler`. -/
private theorem mskePreChallenger_couple_ddh (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (stage : Fin 2)
    (x y : ℕ) (γ : ZMod (F.order d)) (ideal : Bool)
    (prog : ProbOracleComp (fun _ : MSKEOp × List Bool => List Bool) Bool) :
    let α : ZMod (F.order d) := (x : ZMod (F.order d))
    let β : ZMod (F.order d) := (y : ZMod (F.order d))
    let uWord := F.encode d (α • F.generator d)
    let vWord := F.encode d (β • F.generator d)
    let wWord := F.encode d ((if ideal then γ else α * β) • F.generator d)
    let dK := if ideal then some (PMF.pure wWord) else none
    let ctx : MSKEDDHSimCtx F := ⟨n, d, stage, pkA, skA, pkB, skB, uWord, vWord, wWord⟩
    (ProbOracleComp.runWith
      (mskePreChallenger F S n d pkA skA pkB skB stage (PMF.pure x) (PMF.pure y) dK)
      prog {}).map (fun out => out.1 && out.2.tested && mskeFreshBool out.2 &&
        (out.2.testStage == stage)) =
    (ProbOracleComp.runWith (fun q ds => ProbComp.eval (mskeDDHHandler F S ctx q ds))
      prog {}).map (fun out => out.1 && !out.2.aborted && out.2.st.tested &&
        mskeFreshBool out.2.st && (out.2.st.testStage == stage)) := by
  intro α β uWord vWord wWord dK ctx
  refine ProbOracleComp.runWith_map_eq_of_rel_dead _ _ (mskeDDHRel F d stage x y)
    (mskeDDHDead1 stage) (fun ds => ds.aborted = true) _ _
    (fun b s ds ⟨hab, _, hEq, _⟩ => by
      have hpr := mskeDDH_eq_proj hEq
      simp only [hab, Bool.not_false, Bool.and_true, hpr.tested, hpr.testStage, hpr.fresh])
    (fun b s ⟨_, hdead⟩ => by
      by_cases hts : s.testStage = stage
      · rcases hdead with ⟨_, hne | hnf⟩ | h | h | ⟨hf, hc⟩ | ⟨hf, hc⟩ <;>
          cases s.tested <;> simp_all [mskeFreshBool, MSKEStageState.freshBool]
      · simp [beq_false_of_ne hts])
    (fun _ _ hab => by simp [hab])
    (mskeDDH_dead1_mono F S n d pkA skA pkB skB stage (PMF.pure x) (PMF.pure y) dK)
    (fun q ds hab _ _ hm => by
      simp only [mskeDDHHandler, hab, ↓reduceIte, ProbComp.eval_pure] at hm
      supp_cases hm
      exact hab)
    (fun ⟨op, req⟩ s ds hr => by
      cases op with
      | getParams | revealStage | corrupt =>
        exact mskeDDH_couple_oracle _ req s ds (by decide) hr
      | sendStage0Init => exact mskeDDH_couple_init 0 req s ds hr
      | sendStage0Respond => exact mskeDDH_couple_respond 0 req s ds hr
      | sendStage0Finish => exact mskeDDH_couple_finish 0 req s ds hr
      | sendStage1Init => exact mskeDDH_couple_init 1 req s ds hr
      | sendStage1Respond => exact mskeDDH_couple_respond 1 req s ds hr
      | sendStage1Finish => exact mskeDDH_couple_finish 1 req s ds hr
      | testStage => exact mskeDDH_couple_testStage req s ds hr)
    prog {} {} ⟨rfl, by simp [mskeStructInv], by fin_cases stage <;> rfl,
      by simp [MSKEState.stageState], by simp [MSKEState.stageState],
      by simp [MSKEState.stageState]⟩

private noncomputable def mskeStageGame (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (setup : ℕ → PMF F.Desc) (adversary : MSKEAdversary) (n : ℕ) (ideal : Bool)
    (stage : Fin 2) : Game :=
  (setup n).bind fun d => (ProbComp.eval (S.keyGen n)).bind fun (pkA, skA) =>
    (ProbComp.eval (S.keyGen n)).bind fun (pkB, skB) =>
      (ProbOracleComp.runWith (simMSKEChallenger F S n d pkA skA pkB skB true true
        (if ideal then some ((twoStageSignedDH F S).idealKey d) else none))
        (adversary n []) {}).map fun out =>
          out.1 && out.2.tested && mskeFreshBool out.2 && (out.2.testStage == stage)

private theorem simMSKEGame_succProbability_sum (F : PrimeOrderGroupFamily)
    (S : WordSignatureScheme) (setup : ℕ → PMF F.Desc) (adversary : MSKEAdversary) (n : ℕ)
    (ideal : Bool) :
    (Game.succProbability (simMSKEGame F S setup true true
      (fun d => if ideal then some ((twoStageSignedDH F S).idealKey d) else none)
      adversary n) : ℝ) =
      ∑ stage : Fin 2,
        (Game.succProbability (mskeStageGame F S setup adversary n ideal stage) : ℝ) := by
  have hENN : simMSKEGame F S setup true true
      (fun d => if ideal then some ((twoStageSignedDH F S).idealKey d) else none)
      adversary n true = ∑ stage : Fin 2, mskeStageGame F S setup adversary n ideal stage true := by
    simp only [simMSKEGame, mskeStageGame, PMF.bind_apply, PMF.map_apply, Fin.sum_univ_two,
      ← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable, ← mul_add]
    refine tsum_congr fun d => congrArg _ (tsum_congr fun kA => congrArg _ (tsum_congr fun kB =>
      congrArg _ (tsum_congr fun ⟨b, s⟩ => ?_)))
    have hst : s.testStage = 0 ∨ s.testStage = 1 := by
      generalize s.testStage = t
      fin_cases t <;> simp
    cases hb : b && s.tested && mskeFreshBool s
    · simp
    · rcases hst with hst | hst <;> simp [hst]
  have hR := congrArg ENNReal.toReal hENN
  rw [ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)] at hR
  simpa only [Game.coe_succProbability] using hR

private theorem mskeStageGame_advantage_ddh_le (F : PrimeOrderGroupFamily)
    (S : WordSignatureScheme) (setup : ℕ → PMF F.Desc) (adversary : MSKEAdversary) (n : ℕ)
    (stage : Fin 2) (ideal : Bool) (dist : F.DDHDistinguisher)
    (hdist : ∀ d u v w, ProbComp.eval (dist n d u v w) =
      (ProbComp.eval (S.keyGen n)).bind fun ⟨pkA, skA⟩ =>
        (ProbComp.eval (S.keyGen n)).bind fun ⟨pkB, skB⟩ =>
          (ProbOracleComp.runWith (fun q ds => ProbComp.eval (mskeDDHHandler F S
            ⟨n, d, stage, pkA, skA, pkB, skB, F.encode d u, F.encode d v, F.encode d w⟩ q ds))
            (adversary n []) {}).map fun out =>
              out.1 && !out.2.aborted && out.2.st.tested && mskeFreshBool out.2.st &&
                (out.2.st.testStage == stage)) :
    Game.advantage (mskeStageGame F S setup adversary n ideal stage)
      (if ideal then F.ddhRandomGame setup dist n else F.ddhRealGame setup dist n) ≤
      2 / (2 : ℝ≥0) ^ n := by
  let body (d : F.Desc) (α β : ZMod (F.order d)) : Game :=
    if ideal then (PMF.uniformOfFintype (ZMod (F.order d))).bind fun γ =>
      ProbComp.eval (dist n d (α • F.generator d) (β • F.generator d) (γ • F.generator d))
    else ProbComp.eval (dist n d (α • F.generator d) (β • F.generator d)
      ((α * β) • F.generator d))
  have hL : mskeStageGame F S setup adversary n ideal stage = (setup n).bind fun d =>
      (ProbComp.eval (F.sampleExp n d)).bind fun x =>
        (ProbComp.eval (F.sampleExp n d)).bind fun y =>
          body d (x : ZMod (F.order d)) (y : ZMod (F.order d)) := by
    simp only [mskeStageGame]
    refine congrArg (PMF.bind (setup n)) (funext fun d => ?_)
    have hSim (pkA skA pkB skB : List Bool) :
        (ProbOracleComp.runWith (simMSKEChallenger F S n d pkA skA pkB skB true true
          (if ideal then some ((twoStageSignedDH F S).idealKey d) else none))
          (adversary n []) {}).map (fun out => out.1 && out.2.tested && mskeFreshBool out.2 &&
            (out.2.testStage == stage)) =
        (ProbComp.eval (F.sampleExp n d)).bind fun x =>
          (ProbComp.eval (F.sampleExp n d)).bind fun y =>
            (ProbOracleComp.runWith (mskePreChallenger F S n d pkA skA pkB skB stage
              (PMF.pure x) (PMF.pure y)
              (if ideal then some ((twoStageSignedDH F S).idealKey d) else none))
              (adversary n []) {}).map (fun out => out.1 && out.2.tested && mskeFreshBool out.2 &&
                (out.2.testStage == stage)) := by
      rw [← mskePreChallenger_eq_sim F S n d pkA skA pkB skB stage,
        mskePreChallenger_presample_x, PMF.map_bind]
      exact congrArg (PMF.bind _) (funext fun x => by
        rw [mskePreChallenger_presample_y, PMF.map_bind])
    simp_rw [hSim]
    peel_binds x y
    cases ideal
    · simp only [body, Bool.false_eq_true, ↓reduceIte, hdist]
      peel_binds kA kB
      simpa only [Bool.false_eq_true, ↓reduceIte] using
        mskePreChallenger_couple_ddh F S n d kA.1 kA.2 kB.1 kB.2 stage x y 0 false (adversary n [])
    · simp only [body, ↓reduceIte, hdist]
      simp_rw [show (twoStageSignedDH F S).idealKey d =
          (PMF.uniformOfFintype (ZMod (F.order d))).map (fun γ => F.encode d (γ • F.generator d))
          from rfl, mskePreChallenger_presample_k, PMF.map_bind]
      peel_binds kA kB γ
      simpa only [↓reduceIte] using
        mskePreChallenger_couple_ddh F S n d kA.1 kA.2 kB.1 kB.2 stage x y γ true (adversary n [])
  have hR : (if ideal then F.ddhRandomGame setup dist n else F.ddhRealGame setup dist n) =
      (setup n).bind fun d => (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun β => body d α β := by
    cases ideal <;> simp only [Bool.false_eq_true, ↓reduceIte,
      PrimeOrderGroupFamily.ddhRealGame_eq, PrimeOrderGroupFamily.ddhRandomGame_eq,
      Game.withSetup, eval_ddhRealExperiment, eval_ddhRandomExperiment, body]
  rw [hL, hR]
  refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d => ?_
  simpa only [Game.advantage_comm] using F.advantage_bind_sampleExp_pair_le n d (body d)

/-- **Hop 3**: on the no-forgery MSKE challenger (`rejectForgeA = rejectForgeB = true`), replacing
the real challenge key with `idealKey` changes advantage by at most the sum of the two
stage-indexed DDH advantages of any distinguisher family `dist` matching `mskeDDHHandler` plus
`8 / 2 ^ n`. -/
theorem advantage_simMSKEGame_ddh_le (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (setup : ℕ → PMF F.Desc) (adversary : MSKEAdversary) (n : ℕ)
    (dist : Fin 2 → F.DDHDistinguisher)
    (hdist : ∀ stage d u v w, ProbComp.eval (dist stage n d u v w) =
      (ProbComp.eval (S.keyGen n)).bind fun ⟨pkA, skA⟩ =>
        (ProbComp.eval (S.keyGen n)).bind fun ⟨pkB, skB⟩ =>
          (ProbOracleComp.runWith (fun q ds => ProbComp.eval (mskeDDHHandler F S
            ⟨n, d, stage, pkA, skA, pkB, skB, F.encode d u, F.encode d v, F.encode d w⟩ q ds))
            (adversary n []) {}).map fun out =>
              out.1 && !out.2.aborted && out.2.st.tested && mskeFreshBool out.2.st &&
                (out.2.st.testStage == stage)) :
    Game.advantage
      (simMSKEGame F S setup true true (fun _ => none) adversary n)
      (simMSKEGame F S setup true true
        (fun d => some ((twoStageSignedDH F S).idealKey d)) adversary n) ≤
      ∑ stage : Fin 2,
        Game.advantage
          (F.ddhRealGame setup (dist stage) n)
          (F.ddhRandomGame setup (dist stage) n) +
      8 / (2 : ℝ≥0) ^ n := by
  calc Game.advantage (simMSKEGame F S setup true true (fun _ => none) adversary n)
        (simMSKEGame F S setup true true
          (fun d => some ((twoStageSignedDH F S).idealKey d)) adversary n)
      ≤ ∑ stage : Fin 2, Game.advantage (mskeStageGame F S setup adversary n false stage)
          (mskeStageGame F S setup adversary n true stage) := by
        rw [← NNReal.coe_le_coe, NNReal.coe_sum, Game.coe_advantage]
        have hF := simMSKEGame_succProbability_sum F S setup adversary n false
        have hT := simMSKEGame_succProbability_sum F S setup adversary n true
        simp only [Bool.false_eq_true, ↓reduceIte] at hF hT
        rw [hF, hT, ← Finset.sum_sub_distrib]
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ => (Game.coe_advantage _ _).le)
    _ ≤ ∑ stage : Fin 2,
          (Game.advantage (F.ddhRealGame setup (dist stage) n)
            (F.ddhRandomGame setup (dist stage) n) +
           4 / (2 : ℝ≥0) ^ n) := Finset.sum_le_sum fun st _ => by
        have hF := mskeStageGame_advantage_ddh_le F S setup adversary n st false (dist st)
          (hdist st)
        have hT := mskeStageGame_advantage_ddh_le F S setup adversary n st true (dist st)
          (hdist st)
        simp only [Bool.false_eq_true, ↓reduceIte] at hF hT
        game_trans F.ddhRealGame setup (dist st) n,
          F.ddhRandomGame setup (dist st) n using [hF, le_rfl, hT]
    _ = ∑ stage : Fin 2,
          Game.advantage (F.ddhRealGame setup (dist stage) n)
            (F.ddhRandomGame setup (dist stage) n) +
        8 / (2 : ℝ≥0) ^ n := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_ofNat]
        ring

end Cslib.Crypto.Protocols.AKE
