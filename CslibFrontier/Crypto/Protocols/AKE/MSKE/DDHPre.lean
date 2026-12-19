/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AKE.MSKE.ForgeHop
public import CslibFrontier.Crypto.Protocols.AKE.MSKE.DDH
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Presample
import CslibFrontier.Tactic.SuppCases

/-!
# Presampling and invariants for the 2-stage MSKE DDH hop

Defines the presampled no-forgery MSKE challenger `mskePreChallenger` (parameterized by the
target stage's initiator exponent distribution `dX`, responder exponent distribution `dY`, and
challenge-key distribution `dK`), proves presampling lemmas (`mskePreChallenger_presample_x`,
`mskePreChallenger_presample_y`, `mskePreChallenger_presample_k`), and establishes the structural
invariant `mskeStructInv`, dead-state monotonicity `mskeDDH_dead1_mono`, and relational coupling
invariant `mskeDDHRel` consumed by `CslibFrontier.Crypto.Protocols.AKE.MSKE.DDHCouple`.
-/

public section

namespace Cslib.Crypto.Protocols.AKE

open Cslib Cslib.Crypto Cslib.Crypto.AKE Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Presampled no-forgery MSKE challenger -/

/-- No-forgery MSKE challenger parameterized by the exponent distributions `dX`, `dY` for the
target `stage` (`0` or `1`) and optional challenge-key distribution `dK`. -/
@[expose] noncomputable def mskePreChallenger (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (stage : Fin 2)
    (dX dY : PMF ℕ) (dK : Option (PMF (List Bool))) :
    MSKEOp × List Bool → StateT MSKEState PMF (List Bool) :=
  mskeSimChallenger F S d pkA skA pkB skB
    (fun st => if st == stage then dX else ProbComp.eval (F.sampleExp n d))
    (fun st => if st == stage then dY else ProbComp.eval (F.sampleExp n d))
    true true dK

/-- When `dX` and `dY` are both `F.sampleExp n d`, `mskePreChallenger` coincides identically with
`simMSKEChallenger ... true true dK`. -/
theorem mskePreChallenger_eq_sim (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (stage : Fin 2)
    (dK : Option (PMF (List Bool))) :
    mskePreChallenger F S n d pkA skA pkB skB stage
      (ProbComp.eval (F.sampleExp n d)) (ProbComp.eval (F.sampleExp n d)) dK =
    simMSKEChallenger F S n d pkA skA pkB skB true true dK := by
  simp only [mskePreChallenger, simMSKEChallenger, ite_self]

/-- Presampling the challenge key `r ← dR` (mapped by `f`) out of `mskePreChallenger`. -/
theorem mskePreChallenger_presample_k (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (stage : Fin 2)
    (dX dY : PMF ℕ) {R : Type} (dR : PMF R) (f : R → List Bool)
    (adversary : MSKEAdversary) :
    ProbOracleComp.runWith
      (mskePreChallenger F S n d pkA skA pkB skB stage dX dY (some (dR.map f)))
      (adversary n []) {} =
    dR.bind fun r => ProbOracleComp.runWith
      (mskePreChallenger F S n d pkA skA pkB skB stage dX dY (some (PMF.pure (f r))))
      (adversary n []) {} :=
  mskeSimChallenger_presample_k F S d pkA skA pkB skB _ _ true true dR f adversary n

private theorem mskeSimChallenger_preserves_not {F : PrimeOrderGroupFamily}
    {S : WordSignatureScheme} {d : F.Desc} {pkA skA pkB skB : List Bool}
    {dX dY : Fin 2 → PMF ℕ} {dK : Option (PMF (List Bool))} {stage : Fin 2} {forY : Bool}
    {op : MSKEOp} {req : List Bool} {s : MSKEState}
    (hnu : ¬(if forY then (s.stageState stage).bFin = true else (s.stageState stage).aInit = true))
    (hne : op ≠ if forY then (if stage == 0 then .sendStage0Respond else .sendStage1Respond)
      else (if stage == 0 then .sendStage0Init else .sendStage1Init))
    {a : List Bool} {s' : MSKEState}
    (hm : (a, s') ∈ (mskeSimChallenger F S d pkA skA pkB skB dX dY true true dK
      (op, req) s).support) :
    ¬(if forY then (s'.stageState stage).bFin = true else (s'.stageState stage).aInit = true) := by
  have hst : stage = 0 ∨ stage = 1 := by fin_cases stage <;> simp
  cases op <;> simp only [mskeSimChallenger, simMSKEInit, simMSKERespond, simMSKEFinish] at hm
  · supp_cases hm
    exact hnu
  · split_ifs at hm <;> supp_cases hm
    · exact hnu
    · cases forY <;> rcases hst with rfl | rfl <;>
        simp_all [MSKEState.stageState, MSKEState.setStageState]
  · split_ifs at hm <;> supp_cases hm
    · exact hnu
    · exact hnu
    · cases forY <;> rcases hst with rfl | rfl <;>
        simp_all [MSKEState.stageState, MSKEState.setStageState]
    · exact hnu
  · split_ifs at hm <;> supp_cases hm
    · exact hnu
    · exact hnu
    · cases forY <;> rcases hst with rfl | rfl <;>
        simp_all [MSKEState.stageState, MSKEState.setStageState]
    · exact hnu
  · split_ifs at hm <;> supp_cases hm
    · exact hnu
    · cases forY <;> rcases hst with rfl | rfl <;>
        simp_all [MSKEState.stageState, MSKEState.setStageState]
  · split_ifs at hm <;> supp_cases hm
    · exact hnu
    · exact hnu
    · cases forY <;> rcases hst with rfl | rfl <;>
        simp_all [MSKEState.stageState, MSKEState.setStageState]
    · exact hnu
  · split_ifs at hm <;> supp_cases hm
    · exact hnu
    · exact hnu
    · cases forY <;> rcases hst with rfl | rfl <;>
        simp_all [MSKEState.stageState, MSKEState.setStageState]
    · exact hnu
  · split_ifs at hm <;> supp_cases hm
    · rcases hsq : decMSKEStageQuery.decode req with ⟨r, st'⟩
      have hst' : st' = 0 ∨ st' = 1 := by fin_cases st' <;> simp
      cases forY <;> rcases hst with rfl | rfl <;> rcases hst' with rfl | rfl <;> cases r <;>
        simp_all [MSKEState.stageState, MSKEState.setStageState, MSKEStageState.markRevealed]
    · exact hnu
  · split_ifs at hm <;> supp_cases hm <;>
      cases forY <;> rcases hst with rfl | rfl <;> simpa [MSKEState.stageState] using hnu
  · split_ifs at hm
    · supp_cases hm
      exact hnu
    · cases dK <;>
        (supp_cases hm
         cases forY <;> rcases hst with rfl | rfl <;> simpa [MSKEState.stageState] using hnu)
    · supp_cases hm
      exact hnu

/-- Presampling the target stage's initiator exponent `x ← dX` out of `mskePreChallenger`. -/
theorem mskePreChallenger_presample_x (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (stage : Fin 2)
    (dX dY : PMF ℕ) (dK : Option (PMF (List Bool)))
    (prog : ProbOracleComp (fun _ : MSKEOp × List Bool => List Bool) Bool) :
    ProbOracleComp.runWith
      (mskePreChallenger F S n d pkA skA pkB skB stage dX dY dK) prog {} =
    dX.bind fun x => ProbOracleComp.runWith
      (mskePreChallenger F S n d pkA skA pkB skB stage (PMF.pure x) dY dK) prog {} := by
  have hst : stage = 0 ∨ stage = 1 := by fin_cases stage <;> simp
  let used (s : MSKEState) : Prop := (s.stageState stage).aInit = true
  refine ProbOracleComp.runWith_presample_once
    (fun law => mskePreChallenger F S n d pkA skA pkB skB stage law dY dK) dX used ?_
    (fun _ q s hu a s' hm =>
      ((mskeSimChallenger_mono _ _ _ _ _ _ _ _ _ _ _ _ q s a s' hm).aInit stage hu).1)
    ?_ prog {} (by rcases hst with rfl | rfl <;> simp [used, MSKEState.stageState])
  · intro d1 d2 ⟨op, req⟩ s hu
    cases op <;> try rfl
    · rcases hst with rfl | rfl
      · simp_all [used, mskePreChallenger, mskeSimChallenger, simMSKEInit, mskeInitBlocked,
          MSKEState.stageState]
      · rfl
    · rcases hst with rfl | rfl
      · rfl
      · simp_all [used, mskePreChallenger, mskeSimChallenger, simMSKEInit, mskeInitBlocked,
          MSKEState.stageState]
  · intro ⟨op, req⟩ s hnu
    cases op <;> try exact Or.inl ⟨fun _ _ => rfl, fun _ _ hm =>
      mskeSimChallenger_preserves_not (forY := false) hnu (by rcases hst with rfl | rfl <;> decide)
        hm⟩
    · rcases hst with rfl | rfl
      · have hblk : mskeInitBlocked s 0 = false := by
          simpa [used, mskeInitBlocked, MSKEState.stageState] using hnu
        refine Or.inr ⟨by simp only [mskePreChallenger, mskeSimChallenger, simMSKEInit, hblk,
          beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind], fun x a s' hm => ?_⟩
        simp only [mskePreChallenger, mskeSimChallenger, simMSKEInit, hblk, beq_self_eq_true,
          Bool.false_eq_true, ↓reduceIte, PMF.pure_bind] at hm
        supp_cases hm
        rfl
      · exact Or.inl ⟨fun _ _ => rfl, fun _ _ hm =>
          mskeSimChallenger_preserves_not (forY := false) hnu (by decide) hm⟩
    · rcases hst with rfl | rfl
      · exact Or.inl ⟨fun _ _ => rfl, fun _ _ hm =>
          mskeSimChallenger_preserves_not (forY := false) hnu (by decide) hm⟩
      · by_cases hblk : mskeInitBlocked s 1 = true
        · refine Or.inl ⟨fun _ _ => by simp only [mskePreChallenger, mskeSimChallenger,
            simMSKEInit, hblk, ↓reduceIte], fun a s' hm => ?_⟩
          simp only [mskePreChallenger, mskeSimChallenger, simMSKEInit, hblk, ↓reduceIte] at hm
          supp_cases hm
          exact hnu
        · refine Or.inr ⟨by simp only [mskePreChallenger, mskeSimChallenger, simMSKEInit,
            ite_eq_right hblk, beq_self_eq_true, ↓reduceIte, PMF.pure_bind], fun x a s' hm => ?_⟩
          simp only [mskePreChallenger, mskeSimChallenger, simMSKEInit, ite_eq_right hblk,
            beq_self_eq_true, ↓reduceIte, PMF.pure_bind] at hm
          supp_cases hm
          rfl

/-- Presampling the target stage's responder exponent `y ← dY` out of `mskePreChallenger`. -/
theorem mskePreChallenger_presample_y (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (stage : Fin 2)
    (dX dY : PMF ℕ) (dK : Option (PMF (List Bool)))
    (prog : ProbOracleComp (fun _ : MSKEOp × List Bool => List Bool) Bool) :
    ProbOracleComp.runWith
      (mskePreChallenger F S n d pkA skA pkB skB stage dX dY dK) prog {} =
    dY.bind fun y => ProbOracleComp.runWith
      (mskePreChallenger F S n d pkA skA pkB skB stage dX (PMF.pure y) dK) prog {} := by
  have hst : stage = 0 ∨ stage = 1 := by fin_cases stage <;> simp
  let used (s : MSKEState) : Prop := (s.stageState stage).bFin = true
  refine ProbOracleComp.runWith_presample_once
    (fun law => mskePreChallenger F S n d pkA skA pkB skB stage dX law dK) dY used ?_
    (fun _ q s hu a s' hm =>
      ((mskeSimChallenger_mono _ _ _ _ _ _ _ _ _ _ _ _ q s a s' hm).bFin stage hu).1)
    ?_ prog {} (by rcases hst with rfl | rfl <;> simp [used, MSKEState.stageState])
  · intro d1 d2 ⟨op, req⟩ s hu
    cases op <;> try rfl
    · rcases hst with rfl | rfl
      · simp_all [used, mskePreChallenger, mskeSimChallenger, simMSKERespond, mskeRespBlocked,
          MSKEState.stageState]
      · rfl
    · rcases hst with rfl | rfl
      · rfl
      · simp_all [used, mskePreChallenger, mskeSimChallenger, simMSKERespond, mskeRespBlocked,
          MSKEState.stageState]
  · intro ⟨op, req⟩ s hnu
    have hResp (st : Fin 2) (hEq : st = stage)
        (hOp : ∀ law, mskePreChallenger F S n d pkA skA pkB skB stage dX law dK (op, req) s =
          simMSKERespond F S d pkA pkB skB law true st req s) :
        ((∀ d1 d2, mskePreChallenger F S n d pkA skA pkB skB stage dX d1 dK (op, req) s =
            mskePreChallenger F S n d pkA skA pkB skB stage dX d2 dK (op, req) s) ∧
          ∀ a s', (a, s') ∈ (mskePreChallenger F S n d pkA skA pkB skB stage dX dY dK
            (op, req) s).support → ¬used s') ∨
        (mskePreChallenger F S n d pkA skA pkB skB stage dX dY dK (op, req) s =
            dY.bind (fun y => mskePreChallenger F S n d pkA skA pkB skB stage dX (PMF.pure y) dK
              (op, req) s) ∧
          ∀ y a s', (a, s') ∈ (mskePreChallenger F S n d pkA skA pkB skB stage dX (PMF.pure y) dK
            (op, req) s).support → used s') := by
      subst hEq
      by_cases hgo : !mskeRespBlocked s st &&
          (encSignedShareMsg (decSignedShareMsg.decode req) == req &&
            S.verify pkA (encMSKEAuthPayload ⟨mskeInitTag st, pkA, pkB, mskeBindRespA s st,
              (decSignedShareMsg.decode req).share, []⟩) (decSignedShareMsg.decode req).sig) &&
          !mskeForgeCondA s st (decSignedShareMsg.decode req).share
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hgo
        refine Or.inr ⟨by simp only [hOp, simMSKERespond, hgo.1.1, hgo.1.2, hgo.2, Bool.true_and,
          Bool.false_eq_true, ↓reduceIte, PMF.pure_bind], fun y a s' hm => ?_⟩
        simp only [hOp, simMSKERespond, hgo.1.1, hgo.1.2, hgo.2, Bool.true_and, Bool.false_eq_true,
          ↓reduceIte, PMF.pure_bind] at hm
        supp_cases hm
        simp [used]
      · refine Or.inl ⟨fun _ _ => by
          simp only [hOp, simMSKERespond]
          split_ifs <;> simp_all, fun a s' hm => ?_⟩
        simp only [hOp, simMSKERespond] at hm
        split_ifs at hm <;> simp_all
    cases op <;> try exact Or.inl ⟨fun _ _ => rfl, fun _ _ hm =>
      mskeSimChallenger_preserves_not (forY := true) hnu (by rcases hst with rfl | rfl <;> decide)
        hm⟩
    · rcases hst with rfl | rfl
      · exact hResp 0 rfl fun _ => by simp [mskePreChallenger, mskeSimChallenger]
      · exact Or.inl ⟨fun _ _ => rfl, fun _ _ hm =>
          mskeSimChallenger_preserves_not (forY := true) hnu (by decide) hm⟩
    · rcases hst with rfl | rfl
      · exact Or.inl ⟨fun _ _ => rfl, fun _ _ hm =>
          mskeSimChallenger_preserves_not (forY := true) hnu (by decide) hm⟩
      · exact hResp 1 rfl fun _ => by simp [mskePreChallenger, mskeSimChallenger]

/-! ### Structural invariant, dead states, and DDH coupling relation -/

/-- Structural state invariant preserved by `mskePreChallenger`: a tested stage/role has finished,
and Stage 1 initiator/responder steps require Stage 0 completion. -/
@[expose] def mskeStructInv (s : MSKEState) : Prop :=
  (s.tested = true → (s.stageState s.testStage).finOf s.testRole = true) ∧
  (s.stage1.aInit = true → s.stage0.aFin = true) ∧
  (s.stage1.bFin = true → s.stage0.bFin = true)

/-- Dead-state predicate for `mskePreChallenger` on target `stage`: either `mskeStructInv` holds
and the test already targets the other stage or fails `mskeFreshBool`, or a reveal/pre-acceptance
corruption already occurred on `stage`. -/
@[expose] def mskeDDHDead1 (stage : Fin 2) (s : MSKEState) : Prop :=
  mskeStructInv s ∧
    ((s.tested = true ∧ (s.testStage ≠ stage ∨ mskeFreshBool s = false)) ∨
      (s.stageState stage).revA = true ∨ (s.stageState stage).revB = true ∨
      ((s.stageState stage).aFin = true ∧ (s.stageState stage).aCorruptAtAccept = true) ∨
      ((s.stageState stage).bFin = true ∧ (s.stageState stage).bCorruptAtAccept = true))

/-- Relational coupling invariant between `mskePreChallenger` (with fixed target-stage exponents
`x`, `y`) and `mskeDDHHandler`. The two states agree identically on all non-target fields and on
all target-stage fields other than `aEph`, `aKey`, and `bKey`, while target-stage shares and keys
match `(uWord, vWord, kWord)`. -/
@[expose] def mskeDDHRel (F : PrimeOrderGroupFamily) (d : F.Desc) (stage : Fin 2)
    (x y : ℕ) (s : MSKEState) (ds : MSKEDDHSimState) : Prop :=
  let α : ZMod (F.order d) := (x : ZMod (F.order d))
  let β : ZMod (F.order d) := (y : ZMod (F.order d))
  let uWord := F.encode d (α • F.generator d)
  let vWord := F.encode d (β • F.generator d)
  let kWord := F.encode d ((α * β) • F.generator d)
  let ss := s.stageState stage
  ds.aborted = false ∧
  mskeStructInv s ∧
  ds.st = s.setStageState stage
    { ss with
      aEph := (ds.st.stageState stage).aEph,
      aKey := (ds.st.stageState stage).aKey,
      bKey := (ds.st.stageState stage).bKey } ∧
  (ss.aInit = true → ss.aEph = encNat x ∧ (decSignedShareMsg.decode ss.aSent).share = uWord) ∧
  (ss.bFin = true → (decSignedShareMsg.decode ss.bSent).share = vWord ∧
    ss.bCorruptAtAccept = false ∧ (decSignedShareMsg.decode ss.bRecv).share = uWord ∧
    ss.bKey = kWord) ∧
  (ss.aFin = true → ss.aCorruptAtAccept = false → ss.aKey = kWord)

/-- Every transition of `mskePreChallenger` preserves `mskeStructInv`. -/
theorem mskeStructInv_pres (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (stage : Fin 2)
    (dX dY : PMF ℕ) (dK : Option (PMF (List Bool)))
    (q : MSKEOp × List Bool) (s : MSKEState) (hSI : mskeStructInv s) (a : List Bool)
    (s' : MSKEState)
    (hm : (a, s') ∈ (mskePreChallenger F S n d pkA skA pkB skB stage dX dY dK q s).support) :
    mskeStructInv s' := by
  dsimp only [mskePreChallenger] at hm
  generalize (fun st : Fin 2 => if st == stage then dX else ProbComp.eval (F.sampleExp n d)) =
    dX' at hm
  generalize (fun st : Fin 2 => if st == stage then dY else ProbComp.eval (F.sampleExp n d)) =
    dY' at hm
  have hmono := mskeSimChallenger_mono _ _ _ _ _ _ _ _ _ _ _ _ q s a s' hm
  have hTested : s.tested = true → (s'.stageState s'.testStage).finOf s'.testRole = true := by
    intro ht
    obtain ⟨_, htr, hts⟩ := hmono.tested ht
    rw [htr, hts]
    have h1 := hSI.1 ht
    cases hrole : s.testRole
    · exact (hmono.aFin s.testStage (by simpa [MSKEStageState.finOf, hrole] using h1)).1
    · exact (hmono.bFin s.testStage (by simpa [MSKEStageState.finOf, hrole] using h1)).1
  have hStep : (s'.tested = true → s.tested = true ∨
        (s'.stageState s'.testStage).finOf s'.testRole = true) ∧
      (s'.stage1.aInit = true → s.stage1.aInit = true ∨ s.stage0.aFin = true) ∧
      (s'.stage1.bFin = true → s.stage1.bFin = true ∨ s.stage0.bFin = true) := by
    rcases q with ⟨op, req⟩
    cases op <;> simp only [mskeSimChallenger, simMSKEInit, simMSKERespond, simMSKEFinish] at hm
    · supp_cases hm
      exact ⟨Or.inl, Or.inl, Or.inl⟩
    · split_ifs at hm <;> supp_cases hm <;> exact ⟨Or.inl, Or.inl, Or.inl⟩
    · split_ifs at hm <;> supp_cases hm <;> exact ⟨Or.inl, Or.inl, Or.inl⟩
    · split_ifs at hm <;> supp_cases hm <;> exact ⟨Or.inl, Or.inl, Or.inl⟩
    · split_ifs at hm with hblk <;> supp_cases hm
      · exact ⟨Or.inl, Or.inl, Or.inl⟩
      · exact ⟨Or.inl, fun _ => Or.inr (by cases h : s.stage0.aFin <;> simp_all [mskeInitBlocked]),
          Or.inl⟩
    · split_ifs at hm with hblk <;> supp_cases hm
      · exact ⟨Or.inl, Or.inl, Or.inl⟩
      · exact ⟨Or.inl, Or.inl, Or.inl⟩
      · exact ⟨Or.inl, Or.inl, fun _ => Or.inr (by
          cases h : s.stage0.bFin <;> simp_all [mskeRespBlocked])⟩
      · exact ⟨Or.inl, Or.inl, Or.inl⟩
    · split_ifs at hm <;> supp_cases hm <;> exact ⟨Or.inl, Or.inl, Or.inl⟩
    · split_ifs at hm <;> supp_cases hm
      · rcases hsq : decMSKEStageQuery.decode req with ⟨r, st'⟩
        have hst' : st' = 0 ∨ st' = 1 := by fin_cases st' <;> simp
        rcases hst' with rfl | rfl <;> cases r <;>
          simp only [MSKEState.setStageState, MSKEState.stageState,
            MSKEStageState.markRevealed, beq_self_eq_true,
            show ((1 : Fin 2) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte] <;>
          exact ⟨Or.inl, Or.inl, Or.inl⟩
      · exact ⟨Or.inl, Or.inl, Or.inl⟩
    · split_ifs at hm <;> supp_cases hm <;> exact ⟨Or.inl, Or.inl, Or.inl⟩
    · split_ifs at hm with _ hfin
      · supp_cases hm
        exact ⟨Or.inl, Or.inl, Or.inl⟩
      · cases dK <;>
          (supp_cases hm
           exact ⟨fun _ => Or.inr hfin, Or.inl, Or.inl⟩)
      · supp_cases hm
        exact ⟨Or.inl, Or.inl, Or.inl⟩
  exact ⟨fun ht => (hStep.1 ht).elim hTested id,
    fun ha => (hmono.aFin 0 ((hStep.2.1 ha).elim hSI.2.1 id)).1,
    fun hb => (hmono.bFin 0 ((hStep.2.2 hb).elim hSI.2.2 id)).1⟩

/-- `mskeDDHDead1` is monotone under all transitions of `mskePreChallenger`. -/
theorem mskeDDH_dead1_mono (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (stage : Fin 2)
    (dX dY : PMF ℕ) (dK : Option (PMF (List Bool)))
    (q : MSKEOp × List Bool) (s : MSKEState) (hdead : mskeDDHDead1 stage s)
    (a : List Bool) (s' : MSKEState)
    (hm : (a, s') ∈ (mskePreChallenger F S n d pkA skA pkB skB stage dX dY dK q s).support) :
    mskeDDHDead1 stage s' := by
  refine ⟨mskeStructInv_pres F S n d pkA skA pkB skB stage dX dY dK q s hdead.1 a s' hm, ?_⟩
  have hmono := mskeSimChallenger_mono _ _ _ _ _ _ _ _ _ _ _ _ q s a s' hm
  rcases hdead.2 with ⟨ht, hne | hnf⟩ | h | h | ⟨hf, hc⟩ | ⟨hf, hc⟩
  · obtain ⟨ht', htr, hts⟩ := hmono.tested ht
    exact Or.inl ⟨ht', Or.inl (hts.trans_ne hne)⟩
  · obtain ⟨ht', htr, hts⟩ := hmono.tested ht
    refine Or.inl ⟨ht', Or.inr ?_⟩
    have hfin := hdead.1.1 ht
    simp only [mskeFreshBool, MSKEStageState.freshBool, hfin, Bool.true_and, htr, hts] at hnf ⊢
    by_cases ha : (s.stageState s.testStage).aFin = true ∧
        (s.stageState s.testStage).aCorruptAtAccept = true
    · obtain ⟨ha1, _, _, ha2⟩ := hmono.aFin s.testStage ha.1
      simp [ha1, ha2, ha.2]
    · by_cases hb : (s.stageState s.testStage).bFin = true ∧
          (s.stageState s.testStage).bCorruptAtAccept = true
      · obtain ⟨hb1, _, _, _, hb2⟩ := hmono.bFin s.testStage hb.1
        simp [hb1, hb2, hb.2]
      · by_cases hra : (s.stageState s.testStage).revA = true
        · simp [hmono.revA s.testStage hra]
        · by_cases hrb : (s.stageState s.testStage).revB = true
          · simp [hmono.revB s.testStage hrb]
          · cases h1 : (s.stageState s.testStage).aFin <;>
              cases h2 : (s.stageState s.testStage).aCorruptAtAccept <;>
              cases h3 : (s.stageState s.testStage).bFin <;>
              cases h4 : (s.stageState s.testStage).bCorruptAtAccept <;>
              cases h5 : (s.stageState s.testStage).revA <;>
              cases h6 : (s.stageState s.testStage).revB <;> simp_all
  · exact Or.inr (Or.inl (hmono.revA stage h))
  · exact Or.inr (Or.inr (Or.inl (hmono.revB stage h)))
  · obtain ⟨hf', _, _, hc'⟩ := hmono.aFin stage hf
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hf', hc'.trans hc⟩)))
  · obtain ⟨hf', _, _, _, hc'⟩ := hmono.bFin stage hf
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hf', hc'.trans hc⟩)))

end Cslib.Crypto.Protocols.AKE
