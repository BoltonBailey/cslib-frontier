/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AKE.MSKE.Forge
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Terminal
import CslibFrontier.Languages.Probabilistic.Presample
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.SuppCases

/-!
# MSKE Hop 1 (`sampleExp` ideal key) and Hop 2 (EUF-CMA forgery elimination)

Defines the unified stage-parameterized hybrid MSKE challenger `mskeSimChallenger` (specialized to
`simMSKEChallenger` and `simMSKEGame`) for `twoStageSignedDH F S`, proves its shared state
monotonicity (`mskeSimChallenger_mono`) and ideal-key presampling (`mskeSimChallenger_presample_k`)
lemmas, and establishes:

* `mskeGame_eq_simMSKEGame`: exact identification with `mskeGame (twoStageSignedDH F S)`.
* `advantage_simMSKEGame_idealKey_le` (Hop 1): switching the ideal key law between uniform group
  elements and `mskeSampleExpKeyLaw` costs at most `1 / 2 ^ n`.
* `advantage_simMSKEGame_forge_le` (Hop 2a/2b): rejecting uncorrupted Alice (`forBob = false`) and
  Bob (`forBob = true`) signature forgeries across Stage 0 and Stage 1 costs at most the EUF-CMA
  success probability of `mskeToEUFCMA`.
-/

public section

namespace Cslib.Crypto.Protocols.AKE

open Cslib Cslib.Crypto Cslib.Crypto.AKE Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Unified hybrid MSKE challenger (`mskeSimChallenger` / `simMSKEChallenger`) -/

/-- Distribution of `F.smul (d, c, g)` where `c ← F.sampleExp n d`. -/
@[expose] noncomputable def mskeSampleExpKeyLaw (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    PMF (List Bool) :=
  (ProbComp.eval (F.sampleExp n d)).map fun c => F.smul (d, c, F.encode d (F.generator d))

/-- Stage-parameterized initiator transition for `mskeSimChallenger`. -/
@[expose] noncomputable def simMSKEInit (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (d : F.Desc) (pkA skA pkB : List Bool) (dX : PMF ℕ) (st : Fin 2) (s : MSKEState) :
    PMF (List Bool × MSKEState) :=
  if mskeInitBlocked s st then PMF.pure ([], s)
  else
    dX.bind fun x =>
      let shX := F.smul (d, x, F.encode d (F.generator d))
      let payload := encMSKEAuthPayload ⟨mskeInitTag st, pkA, pkB, mskeBindInit s st, shX, []⟩
      (ProbComp.eval (S.sign skA payload)).map fun sig =>
        let msg := encSignedShareMsg ⟨shX, sig⟩
        (msg, s.setStageState st
          { s.stageState st with aInit := true, aEph := encNat x, aSent := msg })

/-- Stage-parameterized responder transition for `mskeSimChallenger`. -/
@[expose] noncomputable def simMSKERespond (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (d : F.Desc) (pkA pkB skB : List Bool) (dY : PMF ℕ) (rejectForgeA : Bool) (st : Fin 2)
    (req : List Bool) (s : MSKEState) : PMF (List Bool × MSKEState) :=
  if mskeRespBlocked s st then PMF.pure (encRespondReply ⟨[], false⟩, s)
  else
    let w := decSignedShareMsg.decode req
    let payloadA := encMSKEAuthPayload ⟨mskeInitTag st, pkA, pkB, mskeBindRespA s st, w.share, []⟩
    if encSignedShareMsg w == req && S.verify pkA payloadA w.sig then
      if rejectForgeA && mskeForgeCondA s st w.share then
        PMF.pure (encRespondReply ⟨[], false⟩, s)
      else
        dY.bind fun y =>
          let shY := F.smul (d, y, F.encode d (F.generator d))
          let payloadB :=
            encMSKEAuthPayload ⟨mskeRespTag st, pkA, pkB, mskeBindRespB s st, w.share, shY⟩
          (ProbComp.eval (S.sign skB payloadB)).map fun sig =>
            let msg := encSignedShareMsg ⟨shY, sig⟩
            (encRespondReply ⟨msg, true⟩,
              s.setStageState st
                { s.stageState st with
                  bFin := true, bRecv := req, bSent := msg,
                  bKey := F.smul (d, y, w.share),
                  bCorruptAtAccept := s.corruptA || s.corruptB })
    else PMF.pure (encRespondReply ⟨[], false⟩, s)

/-- Stage-parameterized initiator-finish transition for `mskeSimChallenger`. -/
@[expose] noncomputable def simMSKEFinish (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (d : F.Desc) (pkA pkB : List Bool) (rejectForgeB : Bool) (st : Fin 2)
    (req : List Bool) (s : MSKEState) : PMF (List Bool × MSKEState) :=
  if mskeFinBlocked s st then PMF.pure (encBool false, s)
  else
    let ss := s.stageState st
    let w1 := decSignedShareMsg.decode ss.aSent
    let w2 := decSignedShareMsg.decode req
    let payloadB :=
      encMSKEAuthPayload ⟨mskeRespTag st, pkA, pkB, mskeBindFinB s st, w1.share, w2.share⟩
    if encSignedShareMsg w2 == req && S.verify pkB payloadB w2.sig then
      if rejectForgeB && mskeForgeCondB s st w1.share w2.share then PMF.pure (encBool false, s)
      else
        PMF.pure (encBool true,
          s.setStageState st
            { ss with
              aFin := true, aRecv := req,
              aKey := F.smul (d, ofBits ss.aEph, w2.share),
              aCorruptAtAccept := s.corruptA || s.corruptB })
    else PMF.pure (encBool false, s)

/-- Unified hybrid challenger parameterized by per-stage exponent laws `dX, dY : Fin 2 → PMF ℕ`,
forgery-rejection switches `rejectForgeA, rejectForgeB`, and optional ideal-key law
`idealKeyOpt`. Shared by Hop 1, Hop 2, and Hop 3 (`DDHPre`/`DDHCouple`). -/
@[expose] noncomputable def mskeSimChallenger (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (d : F.Desc) (pkA skA pkB skB : List Bool) (dX dY : Fin 2 → PMF ℕ)
    (rejectForgeA rejectForgeB : Bool) (idealKeyOpt : Option (PMF (List Bool))) :
    MSKEOp × List Bool → StateT MSKEState PMF (List Bool) :=
  fun (op, req) s =>
    match op with
    | .getParams => PMF.pure (encAKEPublic F.Desc F.encDesc ⟨d, pkA, pkB⟩, s)
    | .sendStage0Init => simMSKEInit F S d pkA skA pkB (dX 0) 0 s
    | .sendStage0Respond => simMSKERespond F S d pkA pkB skB (dY 0) rejectForgeA 0 req s
    | .sendStage0Finish => simMSKEFinish F S d pkA pkB rejectForgeB 0 req s
    | .sendStage1Init => simMSKEInit F S d pkA skA pkB (dX 1) 1 s
    | .sendStage1Respond => simMSKERespond F S d pkA pkB skB (dY 1) rejectForgeA 1 req s
    | .sendStage1Finish => simMSKEFinish F S d pkA pkB rejectForgeB 1 req s
    | .revealStage =>
      let sq := decMSKEStageQuery.decode req
      let ss := s.stageState sq.stage
      if ss.finOf sq.role then
        PMF.pure (ss.keyOf sq.role, s.setStageState sq.stage (ss.markRevealed sq.role))
      else PMF.pure ([], s)
    | .corrupt =>
      if decRole.decode req == .left then PMF.pure (skA, { s with corruptA := true })
      else PMF.pure (skB, { s with corruptB := true })
    | .testStage =>
      if s.tested then PMF.pure ([], s)
      else
        let sq := decMSKEStageQuery.decode req
        let ss := s.stageState sq.stage
        if ss.finOf sq.role then
          let s' := { s with tested := true, testRole := sq.role, testStage := sq.stage }
          match idealKeyOpt with
          | some law => law.map fun k => (encSilentOption encBits (some k), s')
          | none => PMF.pure (encSilentOption encBits (some (ss.keyOf sq.role)), s')
        else PMF.pure ([], s)

/-- Specialization of `mskeSimChallenger` using `F.sampleExp n d` for both stages. -/
@[expose] noncomputable def simMSKEChallenger (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (rejectForgeA rejectForgeB : Bool)
    (idealKeyOpt : Option (PMF (List Bool))) :
    MSKEOp × List Bool → StateT MSKEState PMF (List Bool) :=
  mskeSimChallenger F S d pkA skA pkB skB (fun _ => ProbComp.eval (F.sampleExp n d))
    (fun _ => ProbComp.eval (F.sampleExp n d)) rejectForgeA rejectForgeB idealKeyOpt

-- negative-witness: exempt (internal game-hopping hybrid, not exported from MSKE.lean)
/-- Hybrid MSKE game parameterized by `rejectForgeA`, `rejectForgeB`, and `idealKeyOpt`. -/
@[expose] noncomputable def simMSKEGame (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (setup : ℕ → PMF F.Desc) (rejectForgeA rejectForgeB : Bool)
    (idealKeyOpt : F.Desc → Option (PMF (List Bool))) (adversary : MSKEAdversary) (n : ℕ) :
    Game :=
  (setup n).bind fun d =>
    (ProbComp.eval (S.keyGen n)).bind fun (pkA, skA) =>
      (ProbComp.eval (S.keyGen n)).bind fun (pkB, skB) =>
        (ProbOracleComp.runWith
          (simMSKEChallenger F S n d pkA skA pkB skB rejectForgeA rejectForgeB (idealKeyOpt d))
          (adversary n []) {}).map fun out => out.1 && out.2.tested && mskeFreshBool out.2

/-- Monotonicity record capturing every write-once field of `MSKEState` preserved by
`mskeSimChallenger`. -/
structure MSKEStateMono (s s' : MSKEState) : Prop where
  /-- Corruption of Alice is monotone. -/
  corruptA : s.corruptA = true → s'.corruptA = true
  /-- Corruption of Bob is monotone. -/
  corruptB : s.corruptB = true → s'.corruptB = true
  /-- Once `tested = true`, `tested`, `testRole`, and `testStage` stay frozen. -/
  tested : s.tested = true →
    s'.tested = true ∧ s'.testRole = s.testRole ∧ s'.testStage = s.testStage
  /-- Once `aInit = true` at stage `st`, `aInit`, `aEph`, and `aSent` stay frozen. -/
  aInit : ∀ st, (s.stageState st).aInit = true →
    (s'.stageState st).aInit = true ∧ (s'.stageState st).aEph = (s.stageState st).aEph ∧
    (s'.stageState st).aSent = (s.stageState st).aSent
  /-- Once `bFin = true` at stage `st`, `bFin`, `bRecv`, `bSent`, `bKey`, and `bCorruptAtAccept`
  stay frozen. -/
  bFin : ∀ st, (s.stageState st).bFin = true →
    (s'.stageState st).bFin = true ∧ (s'.stageState st).bRecv = (s.stageState st).bRecv ∧
    (s'.stageState st).bSent = (s.stageState st).bSent ∧
    (s'.stageState st).bKey = (s.stageState st).bKey ∧
    (s'.stageState st).bCorruptAtAccept = (s.stageState st).bCorruptAtAccept
  /-- Once `aFin = true` at stage `st`, `aFin`, `aRecv`, `aKey`, and `aCorruptAtAccept` stay
  frozen. -/
  aFin : ∀ st, (s.stageState st).aFin = true →
    (s'.stageState st).aFin = true ∧ (s'.stageState st).aRecv = (s.stageState st).aRecv ∧
    (s'.stageState st).aKey = (s.stageState st).aKey ∧
    (s'.stageState st).aCorruptAtAccept = (s.stageState st).aCorruptAtAccept
  /-- Stage-reveal flags for Alice are monotone. -/
  revA : ∀ st, (s.stageState st).revA = true → (s'.stageState st).revA = true
  /-- Stage-reveal flags for Bob are monotone. -/
  revB : ∀ st, (s.stageState st).revB = true → (s'.stageState st).revB = true

private theorem MSKEStateMono.refl (s : MSKEState) : MSKEStateMono s s :=
  ⟨id, id, fun h => ⟨h, rfl, rfl⟩, fun _ h => ⟨h, rfl, rfl⟩,
    fun _ h => ⟨h, rfl, rfl, rfl, rfl⟩, fun _ h => ⟨h, rfl, rfl, rfl⟩,
    fun _ => id, fun _ => id⟩

private theorem MSKEStateMono.setStageState {s : MSKEState} {st : Fin 2} {ss : MSKEStageState}
    (hI : (s.stageState st).aInit = true →
      ss.aInit = true ∧ ss.aEph = (s.stageState st).aEph ∧ ss.aSent = (s.stageState st).aSent)
    (hB : (s.stageState st).bFin = true →
      ss.bFin = true ∧ ss.bRecv = (s.stageState st).bRecv ∧ ss.bSent = (s.stageState st).bSent ∧
      ss.bKey = (s.stageState st).bKey ∧ ss.bCorruptAtAccept = (s.stageState st).bCorruptAtAccept)
    (hA : (s.stageState st).aFin = true →
      ss.aFin = true ∧ ss.aRecv = (s.stageState st).aRecv ∧ ss.aKey = (s.stageState st).aKey ∧
      ss.aCorruptAtAccept = (s.stageState st).aCorruptAtAccept)
    (hRA : (s.stageState st).revA = true → ss.revA = true)
    (hRB : (s.stageState st).revB = true → ss.revB = true) :
    MSKEStateMono s (s.setStageState st ss) := by
  refine ⟨by simp, by simp, fun h => by simp [h], fun st' h => ?_, fun st' h => ?_,
    fun st' h => ?_, fun st' h => ?_, fun st' h => ?_⟩
  all_goals
    by_cases heq : st' = st
    · subst heq
      simpa only [MSKEState.stageState_setStageState_self] using
        by first | exact hI h | exact hB h | exact hA h | exact hRA h | exact hRB h
    · rw [MSKEState.stageState_setStageState_ne _ (Ne.symm heq)]
      simp [h]

/-- Every transition in the support of `mskeSimChallenger` satisfies `MSKEStateMono`. -/
theorem mskeSimChallenger_mono (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (d : F.Desc) (pkA skA pkB skB : List Bool) (dX dY : Fin 2 → PMF ℕ)
    (rejectForgeA rejectForgeB : Bool) (idealKeyOpt : Option (PMF (List Bool)))
    (q : MSKEOp × List Bool) (s : MSKEState) (a : List Bool) (s' : MSKEState)
    (hm : (a, s') ∈ (mskeSimChallenger F S d pkA skA pkB skB dX dY
      rejectForgeA rejectForgeB idealKeyOpt q s).support) :
    MSKEStateMono s s' := by
  rcases q with ⟨op, req⟩
  cases op with
  | getParams =>
    dsimp only [mskeSimChallenger] at hm
    supp_cases hm
    exact .refl _
  | sendStage0Init | sendStage1Init =>
    dsimp only [mskeSimChallenger, simMSKEInit] at hm
    split_ifs at hm with hblk
    · supp_cases hm
      exact .refl _
    · supp_cases hm
      exact MSKEStateMono.setStageState (fun h => by simp_all [mskeInitBlocked])
        (fun h => ⟨h, rfl, rfl, rfl, rfl⟩) (fun h => ⟨h, rfl, rfl, rfl⟩) id id
  | sendStage0Respond | sendStage1Respond =>
    dsimp only [mskeSimChallenger, simMSKERespond] at hm
    split_ifs at hm with hblk hv hfg
    · supp_cases hm
      exact .refl _
    · supp_cases hm
      exact .refl _
    · supp_cases hm
      exact MSKEStateMono.setStageState (fun h => ⟨h, rfl, rfl⟩)
        (fun h => by simp_all [mskeRespBlocked]) (fun h => ⟨h, rfl, rfl, rfl⟩) id id
    · supp_cases hm
      exact .refl _
  | sendStage0Finish | sendStage1Finish =>
    dsimp only [mskeSimChallenger, simMSKEFinish] at hm
    split_ifs at hm with hblk hv hfg
    · supp_cases hm
      exact .refl _
    · supp_cases hm
      exact .refl _
    · supp_cases hm
      exact MSKEStateMono.setStageState (fun h => ⟨h, rfl, rfl⟩)
        (fun h => ⟨h, rfl, rfl, rfl, rfl⟩) (fun h => by simp_all [mskeFinBlocked]) id id
    · supp_cases hm
      exact .refl _
  | revealStage =>
    dsimp only [mskeSimChallenger] at hm
    split_ifs at hm
    · supp_cases hm
      cases (decMSKEStageQuery.decode req).role <;>
        exact MSKEStateMono.setStageState (fun h => ⟨h, rfl, rfl⟩)
          (fun h => ⟨h, rfl, rfl, rfl, rfl⟩) (fun h => ⟨h, rfl, rfl, rfl⟩)
          (by simp [MSKEStageState.markRevealed]) (by simp [MSKEStageState.markRevealed])
    · supp_cases hm
      exact .refl _
  | corrupt =>
    dsimp only [mskeSimChallenger] at hm
    split_ifs at hm <;> supp_cases hm
    · exact { MSKEStateMono.refl _ with corruptA := fun _ => rfl }
    · exact { MSKEStateMono.refl _ with corruptB := fun _ => rfl }
  | testStage =>
    dsimp only [mskeSimChallenger] at hm
    split_ifs at hm with ht hfin
    · supp_cases hm
      exact .refl _
    · cases idealKeyOpt <;> supp_cases hm <;>
        exact { MSKEStateMono.refl _ with tested := fun h => absurd h ht }
    · supp_cases hm
      exact .refl _

/-- Presampling the one-shot ideal key draw `dK` outside `ProbOracleComp.runWith` for any
`mskeSimChallenger`. Shared by Hop 1 (`advantage_simMSKEGame_idealKey_le`) and Hop 3 (`DDHPre`). -/
theorem mskeSimChallenger_presample_k (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (d : F.Desc) (pkA skA pkB skB : List Bool) (dX dY : Fin 2 → PMF ℕ)
    (rejectForgeA rejectForgeB : Bool) {R : Type} (dR : PMF R) (f : R → List Bool)
    (adversary : MSKEAdversary) (n : ℕ) :
    ProbOracleComp.runWith
      (mskeSimChallenger F S d pkA skA pkB skB dX dY rejectForgeA rejectForgeB
        (some (dR.map f))) (adversary n []) {} =
      dR.bind fun r =>
        ProbOracleComp.runWith
          (mskeSimChallenger F S d pkA skA pkB skB dX dY rejectForgeA rejectForgeB
            (some (PMF.pure (f r)))) (adversary n []) {} := by
  let hParam (dC : PMF R) :=
    mskeSimChallenger F S d pkA skA pkB skB dX dY rejectForgeA rejectForgeB (some (dC.map f))
  have hL := ProbOracleComp.runWith_presample_once hParam dR (fun s => s.tested = true)
    (fun d₁ d₂ ⟨op, _⟩ s ht => by cases op <;> simp [hParam, mskeSimChallenger, ht])
    (fun dC q s ht a s' hm =>
      (mskeSimChallenger_mono _ _ _ _ _ _ _ _ _ _ _ _ q s a s' hm).tested ht |>.1)
    (fun ⟨op, req⟩ s ht => by
      cases op with
      | testStage =>
        have htf : s.tested = false := Bool.eq_false_iff.mpr ht
        by_cases hfin : (s.stageState (decMSKEStageQuery.decode req).stage).finOf
            (decMSKEStageQuery.decode req).role = true
        · refine Or.inr ⟨?_, fun r a s' hm => ?_⟩
          · simp only [hParam, mskeSimChallenger, htf, Bool.false_eq_true, ↓reduceIte, hfin,
              PMF.pure_map, PMF.map_comp, Function.comp_def]
            rfl
          · simp only [hParam, mskeSimChallenger, htf, Bool.false_eq_true, ↓reduceIte, hfin,
              PMF.pure_map] at hm
            supp_cases hm
            rfl
        · refine Or.inl ⟨fun _ _ => by
              simp only [hParam, mskeSimChallenger, htf, Bool.false_eq_true, ↓reduceIte,
                ite_eq_right hfin], fun a s' hm => ?_⟩
          simp only [hParam, mskeSimChallenger, htf, Bool.false_eq_true, ↓reduceIte,
            ite_eq_right hfin] at hm
          supp_cases hm
          exact ht
      | _ =>
        refine Or.inl ⟨fun _ _ => rfl, fun a s' hm => ?_⟩
        dsimp only [hParam, mskeSimChallenger, simMSKEInit, simMSKERespond, simMSKEFinish] at hm
        repeat split_ifs at hm
        all_goals
          supp_cases hm
          simpa using ht)
    (adversary n []) {} (by decide)
  simpa only [hParam, PMF.pure_map] using hL

/-! ### Exact identification and Hop 1 (`sampleExp` ideal key) -/

/-- Exact identification between `mskeGame (twoStageSignedDH F S)` and
`simMSKEGame ... false false`. -/
theorem mskeGame_eq_simMSKEGame (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (setup : ℕ → PMF F.Desc) (ideal : Bool) (adversary : MSKEAdversary) (n : ℕ) :
    mskeGame (twoStageSignedDH F S) setup ideal adversary n =
      simMSKEGame F S setup false false
        (fun d => if ideal then some ((twoStageSignedDH F S).idealKey d) else none)
        adversary n := by
  have hLG : (twoStageSignedDH F S).longTermKeyGen n = S.keyGen n := rfl
  simp only [mskeGame, simMSKEGame, hLG]
  refine congrArg (PMF.bind (setup n)) (funext fun d =>
    congrArg (PMF.bind _) (funext fun ⟨pkA, skA⟩ =>
      congrArg (PMF.bind _) (funext fun ⟨pkB, skB⟩ => ?_)))
  have hStep : mskeChallenger (twoStageSignedDH F S) n d pkA skA pkB skB ideal =
      simMSKEChallenger F S n d pkA skA pkB skB false false
        (if ideal then some ((twoStageSignedDH F S).idealKey d) else none) := by
    funext ⟨op, req⟩ s
    cases op <;>
      simp only [mskeChallenger, simMSKEChallenger, mskeSimChallenger, simMSKEInit,
        simMSKERespond, simMSKEFinish, twoStageSignedDH, mskeInitBlocked, mskeRespBlocked,
        mskeFinBlocked, mskeInitTag, mskeRespTag, mskeBindInit, mskeBindRespA, mskeBindRespB,
        mskeBindFinB, MSKEState.stageState, MSKEState.setStageState, beq_self_eq_true,
        show ((1 : Fin 2) == 0) = false from rfl, show ((0 : Fin 2) == 1) = false from rfl,
        Bool.false_and, Bool.true_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    · split_ifs <;> simp only [ProbComp.eval_bind, ProbComp.eval_pure,
        Function.comp_def, PMF.map, PMF.bind_bind, PMF.pure_bind]
    · split_ifs <;> simp only [ProbComp.eval_bind, ProbComp.eval_pure,
        Function.comp_def, PMF.map, PMF.bind_bind, PMF.pure_bind, ↓reduceIte, Bool.false_eq_true]
    · split_ifs <;> simp only [ProbComp.eval_pure, PMF.pure_map, ↓reduceIte, Bool.false_eq_true]
    · rw [Bool.or_comm (!s.stage0.aFin)]
      split_ifs <;> simp only [ProbComp.eval_bind, ProbComp.eval_pure,
        Function.comp_def, PMF.map, PMF.bind_bind, PMF.pure_bind]
    · rw [Bool.or_comm (!s.stage0.bFin)]
      split_ifs <;> simp only [ProbComp.eval_bind, ProbComp.eval_pure,
        Function.comp_def, PMF.map, PMF.bind_bind, PMF.pure_bind, ↓reduceIte, Bool.false_eq_true]
    · split_ifs <;> simp only [ProbComp.eval_pure, PMF.pure_map, ↓reduceIte, Bool.false_eq_true]
    · cases ideal <;> simp
  rw [hStep]

/-- **Hop 1**: replacing the uniform ideal key distribution with `mskeSampleExpKeyLaw` changes
`simMSKEGame` by at most `1 / 2 ^ n`. -/
theorem advantage_simMSKEGame_idealKey_le (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (setup : ℕ → PMF F.Desc) (rejectForgeA rejectForgeB : Bool)
    (adversary : MSKEAdversary) (n : ℕ) :
    Game.advantage
      (simMSKEGame F S setup rejectForgeA rejectForgeB
        (fun d => some ((twoStageSignedDH F S).idealKey d)) adversary n)
      (simMSKEGame F S setup rejectForgeA rejectForgeB
        (fun d => some (mskeSampleExpKeyLaw F n d)) adversary n) ≤
      1 / (2 : ℝ≥0) ^ n := by
  simp only [simMSKEGame]
  peel_binds d keysA keysB
  rcases keysA with ⟨pkA, skA⟩
  rcases keysB with ⟨pkB, skB⟩
  let f (c : ZMod (F.order d)) : List Bool := F.encode d (c • F.generator d)
  have hUnifEq : (twoStageSignedDH F S).idealKey d =
      (PMF.uniformOfFintype (ZMod (F.order d))).map f := rfl
  have hSampleEq : mskeSampleExpKeyLaw F n d =
      ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).map f := by
    simp only [mskeSampleExpKeyLaw, f, PMF.map_comp, Function.comp_def, F.smul_encode]
  have hL := mskeSimChallenger_presample_k F S d pkA skA pkB skB
    (fun _ => ProbComp.eval (F.sampleExp n d)) (fun _ => ProbComp.eval (F.sampleExp n d))
    rejectForgeA rejectForgeB (PMF.uniformOfFintype (ZMod (F.order d))) f adversary n
  have hR := (mskeSimChallenger_presample_k F S d pkA skA pkB skB
    (fun _ => ProbComp.eval (F.sampleExp n d)) (fun _ => ProbComp.eval (F.sampleExp n d))
    rejectForgeA rejectForgeB
    ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))) f adversary n).trans
    (PMF.bind_map _ _ _)
  have hAdv := F.advantage_bind_sampleExp_le n d fun c =>
    (ProbOracleComp.runWith
      (simMSKEChallenger F S n d pkA skA pkB skB rejectForgeA rejectForgeB (some (PMF.pure (f c))))
      (adversary n []) {}).map fun p => p.1 && p.2.tested && mskeFreshBool p.2
  rw [Game.advantage_comm, ← PMF.map_bind, ← PMF.map_bind] at hAdv
  simpa only [simMSKEChallenger, hUnifEq, hSampleEq, hL, hR, Function.comp_def] using hAdv

/-! ### Hop 2 (EUF-CMA forgery elimination for Alice and Bob) -/

private def mskeForgeFlag (S : WordSignatureScheme) (pkA pkB : List Bool) (forBob : Bool)
    (q : MSKEOp × List Bool) (s : MSKEState) : Bool :=
  match q with
  | (.sendStage0Respond, req) =>
    let w := decSignedShareMsg.decode req
    let pay := encMSKEAuthPayload ⟨mskeInitTag 0, pkA, pkB, mskeBindRespA s 0, w.share, []⟩
    !forBob && !mskeRespBlocked s 0 && (encSignedShareMsg w == req && S.verify pkA pay w.sig) &&
      mskeForgeCondA s 0 w.share
  | (.sendStage1Respond, req) =>
    let w := decSignedShareMsg.decode req
    let pay := encMSKEAuthPayload ⟨mskeInitTag 1, pkA, pkB, mskeBindRespA s 1, w.share, []⟩
    !forBob && !mskeRespBlocked s 1 && (encSignedShareMsg w == req && S.verify pkA pay w.sig) &&
      mskeForgeCondA s 1 w.share
  | (.sendStage0Finish, req) =>
    let w1 := decSignedShareMsg.decode (s.stageState 0).aSent
    let w2 := decSignedShareMsg.decode req
    let pay := encMSKEAuthPayload ⟨mskeRespTag 0, pkA, pkB, mskeBindFinB s 0, w1.share, w2.share⟩
    forBob && !mskeFinBlocked s 0 && (encSignedShareMsg w2 == req && S.verify pkB pay w2.sig) &&
      mskeForgeCondB s 0 w1.share w2.share
  | (.sendStage1Finish, req) =>
    let w1 := decSignedShareMsg.decode (s.stageState 1).aSent
    let w2 := decSignedShareMsg.decode req
    let pay := encMSKEAuthPayload ⟨mskeRespTag 1, pkA, pkB, mskeBindFinB s 1, w1.share, w2.share⟩
    forBob && !mskeFinBlocked s 1 && (encSignedShareMsg w2 == req && S.verify pkB pay w2.sig) &&
      mskeForgeCondB s 1 w1.share w2.share
  | _ => false

private noncomputable def mskeForgeFlagStep (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (forBob ideal rejectTarget : Bool)
    (q : MSKEOp × List Bool) (s : MSKEState) : PMF (List Bool × (MSKEState × Bool)) :=
  (simMSKEChallenger F S n d pkA skA pkB skB (forBob || rejectTarget) (forBob && rejectTarget)
    (if ideal then some (mskeSampleExpKeyLaw F n d) else none) q s).map fun x =>
      (x.1, (x.2, mskeForgeFlag S pkA pkB forBob q s))

private theorem mskeForgeFlagStep_agree_false (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (forBob ideal : Bool)
    (q : MSKEOp × List Bool) (s : MSKEState) (a : List Bool) (s' : MSKEState) :
    mskeForgeFlagStep F S n d pkA skA pkB skB forBob ideal false q s (a, (s', false)) =
      mskeForgeFlagStep F S n d pkA skA pkB skB forBob ideal true q s (a, (s', false)) := by
  by_cases hfl : mskeForgeFlag S pkA pkB forBob q s = true
  · simp only [mskeForgeFlagStep, hfl, PMF.map_apply]
    exact tsum_congr fun _ => by simp
  · refine congrArg (fun μ : PMF (List Bool × MSKEState) =>
        (μ.map fun x => (x.1, (x.2, mskeForgeFlag S pkA pkB forBob q s))) (a, (s', false))) ?_
    rcases q with ⟨op, req⟩
    cases op <;> try rfl
    all_goals cases forBob <;> simp only [simMSKEChallenger, mskeSimChallenger, simMSKERespond,
      simMSKEFinish, mskeForgeFlag, Bool.or_false, Bool.or_true, Bool.false_and, Bool.true_and,
      Bool.not_false] at hfl ⊢
    all_goals split_ifs <;> simp_all

private def mskeLogInv (pkA pkB : List Bool) (forBob : Bool) (s : MSKEState)
    (log : List (List Bool)) : Prop :=
  (s.stage0.aFin = true → s.stage0.aInit = true) ∧
  (s.stage1.aInit = true → s.stage0.aFin = true) ∧
  (s.stage1.bFin = true → s.stage0.bFin = true) ∧
  ∀ m ∈ log,
    if forBob then
      ∃ st : Fin 2, (s.stageState st).bFin = true ∧
        m = encMSKEAuthPayload ⟨mskeRespTag st, pkA, pkB, mskeBindRespB s st,
          (decSignedShareMsg.decode (s.stageState st).bRecv).share,
          (decSignedShareMsg.decode (s.stageState st).bSent).share⟩
    else
      ∃ st : Fin 2, (s.stageState st).aInit = true ∧
        m = encMSKEAuthPayload ⟨mskeInitTag st, pkA, pkB, mskeBindInit s st,
          (decSignedShareMsg.decode (s.stageState st).aSent).share, []⟩

private noncomputable def mskeForgeCombH (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ) (forBob ideal : Bool) (n : ℕ) (d : F.Desc)
    (pkA skA pkB skB : List Bool) :
    MSKEOp × List Bool → StateT (MSKEForgeState × List (List Bool)) PMF (List Bool) :=
  let pkSelf := if forBob then pkB else pkA
  let skSelf := if forBob then skB else skA
  let pkOther := if forBob then pkA else pkB
  let skOther := if forBob then skA else skB
  let ctx : MSKEForgeCtx F := ⟨n, d, pkSelf, pkOther, skOther⟩
  fun q st => (ProbOracleComp.runWith (fun q' log => ProbComp.eval (S.signingOracle skSelf q' log))
    (mskeForgeHandler F S sigBound forBob ideal ctx q st.1) st.2).map
    fun ⟨⟨a, fs'⟩, log'⟩ => (a, fs', log')

private noncomputable def mskeForgeStopH (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (forBob ideal : Bool) :
    MSKEOp × List Bool → StateT (MSKEState × Bool) PMF (List Bool) :=
  fun q st =>
    if st.2 then PMF.pure ([], (st.1, true))
    else mskeForgeFlagStep F S n d pkA skA pkB skB forBob ideal true q st.1

private def mskeForgeDead1 (st : MSKEForgeState × List (List Bool)) : Prop :=
  st.1.aborted = true ∧ st.1.forged = false

private def mskeForgeDead2 (forBob : Bool) (st : MSKEState × Bool) : Prop :=
  (if forBob then st.1.corruptB else st.1.corruptA) = true ∧ st.2 = false

private def mskeForgeRel (S : WordSignatureScheme) (pkA pkB : List Bool) (forBob : Bool)
    (st1 : MSKEForgeState × List (List Bool)) (st2 : MSKEState × Bool) : Prop :=
  let pkSelf := if forBob then pkB else pkA
  st1.1.aborted = false ∧ st1.1.forged = st2.2 ∧
  mskeLogInv pkA pkB forBob st1.1.st st1.2 ∧
  (st1.1.forged = true →
    st1.2.contains st1.1.forgeMsg = false ∧
    S.verify pkSelf st1.1.forgeMsg st1.1.forgeSig = true) ∧
  (st2.2 = false →
    st1.1.st = st2.1 ∧ (if forBob then st2.1.corruptB else st2.1.corruptA) = false)

private def mskeForgeStepGoal (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ) (forBob ideal : Bool) (n : ℕ) (d : F.Desc)
    (pkA skA pkB skB : List Bool) (q : MSKEOp × List Bool)
    (st1 : MSKEForgeState × List (List Bool)) (st2 : MSKEState × Bool) : Prop :=
  let hComb := mskeForgeCombH F S sigBound forBob ideal n d pkA skA pkB skB
  let hStop := mskeForgeStopH F S n d pkA skA pkB skB forBob ideal
  (∃ μ : PMF (List Bool × (MSKEForgeState × List (List Bool)) × (MSKEState × Bool)),
    μ.map (fun (a, s1', _) => (a, s1')) = hComb q st1 ∧
    μ.map (fun (a, _, s2') => (a, s2')) = hStop q st2 ∧
    ∀ a s1' s2', (a, s1', s2') ∈ μ.support →
      mskeForgeRel S pkA pkB forBob s1' s2' ∨
        (mskeForgeDead1 s1' ∧ mskeForgeDead2 forBob s2')) ∨
  ((∀ a s1', (a, s1') ∈ (hComb q st1).support → mskeForgeDead1 s1') ∧
   (∀ a s2', (a, s2') ∈ (hStop q st2).support → mskeForgeDead2 forBob s2'))

private theorem mskeForge_dead2_mono (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (forBob ideal : Bool)
    (q : MSKEOp × List Bool) (st : MSKEState × Bool) (hd : mskeForgeDead2 forBob st)
    (a : List Bool) (st' : MSKEState × Bool)
    (hm : (a, st') ∈ (mskeForgeStopH F S n d pkA skA pkB skB forBob ideal q st).support) :
    mskeForgeDead2 forBob st' := by
  obtain ⟨hcor, hbf⟩ := hd
  simp only [mskeForgeStopH, hbf, Bool.false_eq_true, ↓reduceIte, mskeForgeFlagStep] at hm
  supp_cases hm
  have hmono := mskeSimChallenger_mono _ _ _ _ _ _ _ _ _ _ _ _ q st.1 _ _ ‹_›
  exact ⟨by cases forBob <;> simp_all [hmono.corruptA, hmono.corruptB], by
    rcases q with ⟨op, _⟩
    cases op <;> cases forBob <;>
      simp_all [mskeForgeFlag, mskeForgeCondA, mskeForgeCondB, MSKEState.stageState]⟩

private theorem mskeForgeStep_lift {F : PrimeOrderGroupFamily} {S : WordSignatureScheme}
    {sigBound : ℕ → ℕ → ℕ} {forBob ideal : Bool} {n : ℕ} {d : F.Desc}
    {pkA skA pkB skB : List Bool} {q : MSKEOp × List Bool}
    {fs : MSKEForgeState} {log : List (List Bool)} {bad : Bool}
    (hEq : (mskeForgeCombH F S sigBound forBob ideal n d pkA skA pkB skB q (fs, log)).map
        (fun x => (x.1, (x.2.1.st, x.2.1.forged))) =
      mskeForgeStopH F S n d pkA skA pkB skB forBob ideal q (fs.st, bad))
    (hRel : ∀ a fs' log',
      (a, (fs', log')) ∈
        (mskeForgeCombH F S sigBound forBob ideal n d pkA skA pkB skB q (fs, log)).support →
      mskeForgeRel S pkA pkB forBob (fs', log') (fs'.st, fs'.forged)) :
    mskeForgeStepGoal F S sigBound forBob ideal n d pkA skA pkB skB q (fs, log) (fs.st, bad) := by
  refine Or.inl ⟨(mskeForgeCombH F S sigBound forBob ideal n d pkA skA pkB skB q (fs, log)).map
      fun x => (x.1, x.2, (x.2.1.st, x.2.1.forged)),
    ?_, ?_, fun a s1' s2' hm => ?_⟩
  · rw [PMF.map_comp]
    exact PMF.map_id _
  · rw [PMF.map_comp]
    exact hEq
  · rw [PMF.mem_support_map_iff] at hm
    rcases hm with ⟨⟨a0, ⟨fs', log'⟩⟩, hm0, heq⟩
    cases heq
    exact Or.inl (hRel a0 fs' log' hm0)

private theorem mskeForgeStep_pure {F : PrimeOrderGroupFamily} {S : WordSignatureScheme}
    {sigBound : ℕ → ℕ → ℕ} {forBob ideal : Bool} {n : ℕ} {d : F.Desc}
    {pkA skA pkB skB : List Bool} {q : MSKEOp × List Bool}
    {fs : MSKEForgeState} {log : List (List Bool)} {s : MSKEState} {bad : Bool} (a : List Bool)
    (hbadF : bad = false) (hrel : mskeForgeRel S pkA pkB forBob (fs, log) (s, bad))
    (hC : mskeForgeCombH F S sigBound forBob ideal n d pkA skA pkB skB q (fs, log) =
      PMF.pure (a, (fs, log)))
    (hS : mskeForgeStopH F S n d pkA skA pkB skB forBob ideal q (s, bad) =
      PMF.pure (a, (s, false))) :
    mskeForgeStepGoal F S sigBound forBob ideal n d pkA skA pkB skB q (fs, log) (s, bad) := by
  obtain ⟨rfl, _⟩ := hrel.2.2.2.2 hbadF
  have hfgF : fs.forged = false := hrel.2.1.trans hbadF
  refine mskeForgeStep_lift ?_ fun _ _ _ hm => ?_
  · rw [hC, hS, PMF.pure_map, hfgF]
  · rw [hC] at hm
    supp_cases hm
    simpa only [hfgF, ← hbadF] using hrel

private theorem mskeForge_runWith_sample_sign {F : PrimeOrderGroupFamily}
    {S : WordSignatureScheme} {sigBound : ℕ → ℕ → ℕ} {n : ℕ} {d : F.Desc}
    {skSelf skOther : List Bool} (useOracle : Bool)
    (pay : ℕ → List Bool) (out : ℕ → List Bool → List Bool × MSKEForgeState)
    (log : List (List Bool))
    (hBound : ∀ msg sig, sig ∈ (ProbComp.eval (S.sign skSelf msg)).support →
      sig.length ≤ sigBound n msg.length) :
    (ProbOracleComp.runWith (fun q l => ProbComp.eval (S.signingOracle skSelf q l))
      (do
        let x ← ProbOracleComp.sample (F.sampleExp n d)
        let sig ← if useOracle then
            (List.take (sigBound n (pay x).length)) <$> ProbOracleComp.query ((), pay x)
          else ProbOracleComp.sample (S.sign skOther (pay x))
        pure (out x sig)) log).map (fun ⟨⟨a, fs'⟩, l'⟩ => (a, fs', l')) =
    (ProbComp.eval (F.sampleExp n d)).bind fun x =>
      (ProbComp.eval (S.sign (if useOracle then skSelf else skOther) (pay x))).map fun sig =>
        ((out x sig).1, (out x sig).2, if useOracle then pay x :: log else log) := by
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    PMF.map_bind, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun x => ?_)
  cases useOracle with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure,
      PMF.bind_bind, PMF.pure_bind, Function.comp_def, PMF.map]
  | true =>
    simp only [↓reduceIte, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
      WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
      SignatureScheme.signingOracleOn, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
      PMF.pure_bind, Function.comp_def, Prod.map, id_eq, PMF.map]
    refine PMF.bind_congr_on_support _ _ _ fun sig hsig => ?_
    simp only [List.take_of_length_le (hBound _ sig hsig)]

private theorem mskeLogInv_preserve {pkA pkB : List Bool} {forBob : Bool}
    {s : MSKEState} {log : List (List Bool)} {st : Fin 2} {ss : MSKEStageState}
    (hLog : mskeLogInv pkA pkB forBob s log)
    (hOrd : ((s.setStageState st ss).stage0.aFin = true →
        (s.setStageState st ss).stage0.aInit = true) ∧
      ((s.setStageState st ss).stage1.aInit = true → (s.setStageState st ss).stage0.aFin = true) ∧
      ((s.setStageState st ss).stage1.bFin = true → (s.setStageState st ss).stage0.bFin = true))
    (hKeep : if forBob then
        ss.bFin = (s.stageState st).bFin ∧ ss.bRecv = (s.stageState st).bRecv ∧
        ss.bSent = (s.stageState st).bSent
      else
        ss.aInit = (s.stageState st).aInit ∧ ss.aSent = (s.stageState st).aSent) :
    mskeLogInv pkA pkB forBob (s.setStageState st ss) log := by
  refine ⟨hOrd.1, hOrd.2.1, hOrd.2.2, fun m hm => ?_⟩
  have hM := hLog.2.2.2 m hm
  have hst : st = 0 ∨ st = 1 := by fin_cases st <;> simp
  cases forBob <;>
    (obtain ⟨st', h', hmEq⟩ := hM
     have hst' : st' = 0 ∨ st' = 1 := by fin_cases st' <;> simp
     refine ⟨st', ?_, ?_⟩ <;>
       (rcases hst with rfl | rfl <;> rcases hst' with rfl | rfl <;>
         simp_all [MSKEState.setStageState, MSKEState.stageState, mskeBindInit, mskeBindRespB]))

private theorem mskeLogInv_cons {pkA pkB : List Bool} {forBob : Bool}
    {s : MSKEState} {log : List (List Bool)} {st : Fin 2} {ss : MSKEStageState} {pay : List Bool}
    (hLog : mskeLogInv pkA pkB forBob s log)
    (hOrd : ((s.setStageState st ss).stage0.aFin = true →
        (s.setStageState st ss).stage0.aInit = true) ∧
      ((s.setStageState st ss).stage1.aInit = true → (s.setStageState st ss).stage0.aFin = true) ∧
      ((s.setStageState st ss).stage1.bFin = true → (s.setStageState st ss).stage0.bFin = true))
    (hFresh : if forBob then (s.stageState st).bFin = false ∧ ss.bFin = true ∧
        pay = encMSKEAuthPayload ⟨mskeRespTag st, pkA, pkB,
          mskeBindRespB (s.setStageState st ss) st,
          (decSignedShareMsg.decode ss.bRecv).share, (decSignedShareMsg.decode ss.bSent).share⟩
      else (s.stageState st).aInit = false ∧ ss.aInit = true ∧
        pay = encMSKEAuthPayload ⟨mskeInitTag st, pkA, pkB,
          mskeBindInit (s.setStageState st ss) st,
          (decSignedShareMsg.decode ss.aSent).share, []⟩) :
    mskeLogInv pkA pkB forBob (s.setStageState st ss) (pay :: log) := by
  refine ⟨hOrd.1, hOrd.2.1, hOrd.2.2, fun m hm => ?_⟩
  have hst : st = 0 ∨ st = 1 := by fin_cases st <;> simp
  rcases List.mem_cons.mp hm with rfl | hmOld
  · cases forBob <;> exact ⟨st, by simp [hFresh.2.1], by simp [hFresh.2.2]⟩
  · have hM := hLog.2.2.2 m hmOld
    cases forBob with
    | true =>
      obtain ⟨hF0, _, _⟩ := hFresh
      obtain ⟨st', hb', hmEq⟩ := hM
      have hst' : st' = 0 ∨ st' = 1 := by fin_cases st' <;> simp
      rcases hst with rfl | rfl <;> rcases hst' with rfl | rfl
      · simp [hb'] at hF0
      · have hb0 := hLog.2.2.1 hb'
        simp [MSKEState.stageState, hb0] at hF0
      · exact ⟨0, hb', hmEq⟩
      · simp [hb'] at hF0
    | false =>
      obtain ⟨hF0, _, _⟩ := hFresh
      obtain ⟨st', ha', hmEq⟩ := hM
      have hst' : st' = 0 ∨ st' = 1 := by fin_cases st' <;> simp
      rcases hst with rfl | rfl <;> rcases hst' with rfl | rfl
      · simp [ha'] at hF0
      · have ha0 := hLog.1 (hLog.2.1 ha')
        simp [MSKEState.stageState, ha0] at hF0
      · exact ⟨0, ha', hmEq⟩
      · simp [ha'] at hF0

private theorem mskeLogInv_not_contains {pkA pkB : List Bool} {forBob : Bool} {s : MSKEState}
    {log : List (List Bool)} (hLog : mskeLogInv pkA pkB forBob s log) (st : Fin 2)
    (sh1 sh2 : List Bool)
    (hCond : if forBob then mskeForgeCondB s st sh1 sh2 = true
      else mskeForgeCondA s st sh1 = true) :
    log.contains (if forBob then
      encMSKEAuthPayload ⟨mskeRespTag st, pkA, pkB, mskeBindFinB s st, sh1, sh2⟩
      else encMSKEAuthPayload ⟨mskeInitTag st, pkA, pkB, mskeBindRespA s st, sh1, []⟩) = false := by
  rw [Bool.eq_false_iff]
  intro hmem
  have hM := hLog.2.2.2 _ (List.contains_iff_mem.mp hmem)
  have hst : st = 0 ∨ st = 1 := by fin_cases st <;> simp
  cases forBob with
  | false =>
    obtain ⟨st', ha', hmEq⟩ := hM
    have hInj := encMSKEAuthPayload.injective hmEq
    have hst' : st' = 0 ∨ st' = 1 := by fin_cases st' <;> simp
    have hBind := congrArg MSKEAuthPayload.bindShare hInj
    have hSh := congrArg MSKEAuthPayload.shareA hInj
    rcases hst with rfl | rfl <;> rcases hst' with rfl | rfl
    · simp_all [mskeForgeCondA]
    · simp_all [mskeInitTag]
    · simp_all [mskeInitTag]
    · have ha0 := hLog.1 (hLog.2.1 ha')
      simp_all [mskeForgeCondA, mskeBindRespA, mskeBindInit]
  | true =>
    obtain ⟨st', hb', hmEq⟩ := hM
    have hInj := encMSKEAuthPayload.injective hmEq
    have hst' : st' = 0 ∨ st' = 1 := by fin_cases st' <;> simp
    have hBind := congrArg MSKEAuthPayload.bindShare hInj
    have hShA := congrArg MSKEAuthPayload.shareA hInj
    have hShB := congrArg MSKEAuthPayload.shareB hInj
    rcases hst with rfl | rfl <;> rcases hst' with rfl | rfl
    · simp_all [mskeForgeCondB]
    · simp_all [mskeRespTag]
    · simp_all [mskeRespTag]
    · have hb0 := hLog.2.2.1 hb'
      simp_all [mskeForgeCondB, mskeBindFinB, mskeBindRespB]

private theorem mskeOrd_setStage {s : MSKEState} {st : Fin 2} {ss : MSKEStageState}
    (h0 : s.stage0.aFin = true → s.stage0.aInit = true)
    (h1 : s.stage1.aInit = true → s.stage0.aFin = true)
    (h2 : s.stage1.bFin = true → s.stage0.bFin = true)
    (hA0 : st = 0 → (s.stageState 0).aFin ≠ ss.aFin → ss.aInit = true)
    (hA1 : st = 1 → (s.stageState 1).aInit ≠ ss.aInit → s.stage0.aFin = true)
    (hB1 : st = 1 → (s.stageState 1).bFin ≠ ss.bFin → s.stage0.bFin = true)
    (hMono : ((s.stageState st).aInit = true → ss.aInit = true) ∧
      ((s.stageState st).aFin = true → ss.aFin = true) ∧
      ((s.stageState st).bFin = true → ss.bFin = true)) :
    ((s.setStageState st ss).stage0.aFin = true → (s.setStageState st ss).stage0.aInit = true) ∧
    ((s.setStageState st ss).stage1.aInit = true → (s.setStageState st ss).stage0.aFin = true) ∧
    ((s.setStageState st ss).stage1.bFin = true → (s.setStageState st ss).stage0.bFin = true) := by
  have hst : st = 0 ∨ st = 1 := by fin_cases st <;> simp
  rcases hst with rfl | rfl
  · refine ⟨fun hf => ?_, fun h => hMono.2.1 (h1 h), fun h => hMono.2.2 (h2 h)⟩
    by_cases heq : s.stage0.aFin = ss.aFin
    · exact hMono.1 (h0 (heq.trans hf))
    · exact hA0 rfl heq
  · refine ⟨h0, fun ha => ?_, fun hb => ?_⟩
    · by_cases heq : s.stage1.aInit = ss.aInit
      · exact h1 (heq.trans ha)
      · exact hA1 rfl heq
    · by_cases heq : s.stage1.bFin = ss.bFin
      · exact h2 (heq.trans hb)
      · exact hB1 rfl heq

private theorem mskeLogInv_update {pkA pkB : List Bool} {forBob logThis : Bool}
    {s : MSKEState} {log : List (List Bool)} {st : Fin 2} {ss : MSKEStageState} {pay : List Bool}
    (hLog : mskeLogInv pkA pkB forBob s log)
    (hOrd : ((s.setStageState st ss).stage0.aFin = true →
        (s.setStageState st ss).stage0.aInit = true) ∧
      ((s.setStageState st ss).stage1.aInit = true → (s.setStageState st ss).stage0.aFin = true) ∧
      ((s.setStageState st ss).stage1.bFin = true → (s.setStageState st ss).stage0.bFin = true))
    (hKeep : logThis = false → if forBob then
        ss.bFin = (s.stageState st).bFin ∧ ss.bRecv = (s.stageState st).bRecv ∧
        ss.bSent = (s.stageState st).bSent
      else
        ss.aInit = (s.stageState st).aInit ∧ ss.aSent = (s.stageState st).aSent)
    (hFresh : logThis = true → if forBob then (s.stageState st).bFin = false ∧ ss.bFin = true ∧
        pay = encMSKEAuthPayload ⟨mskeRespTag st, pkA, pkB,
          mskeBindRespB (s.setStageState st ss) st,
          (decSignedShareMsg.decode ss.bRecv).share, (decSignedShareMsg.decode ss.bSent).share⟩
      else (s.stageState st).aInit = false ∧ ss.aInit = true ∧
        pay = encMSKEAuthPayload ⟨mskeInitTag st, pkA, pkB,
          mskeBindInit (s.setStageState st ss) st,
          (decSignedShareMsg.decode ss.aSent).share, []⟩) :
    mskeLogInv pkA pkB forBob (s.setStageState st ss) (if logThis then pay :: log else log) := by
  cases logThis with
  | false => exact mskeLogInv_preserve hLog hOrd (hKeep rfl)
  | true => exact mskeLogInv_cons hLog hOrd (hFresh rfl)

private theorem mskeForge_couple_init {F : PrimeOrderGroupFamily} {S : WordSignatureScheme}
    {sigBound : ℕ → ℕ → ℕ} {forBob ideal : Bool} {n : ℕ} {d : F.Desc}
    {pkA skA pkB skB : List Bool}
    (hBoundSelf : ∀ msg sig,
      sig ∈ (ProbComp.eval (S.sign (if forBob then skB else skA) msg)).support →
        sig.length ≤ sigBound n msg.length)
    (st : Fin 2) (req : List Bool) (fs : MSKEForgeState) (log : List (List Bool))
    (s : MSKEState) (bad : Bool) (hbadF : bad = false)
    (hrel : mskeForgeRel S pkA pkB forBob (fs, log) (s, bad)) :
    mskeForgeStepGoal F S sigBound forBob ideal n d pkA skA pkB skB
      (if st == 0 then .sendStage0Init else .sendStage1Init, req) (fs, log) (s, bad) := by
  dsimp only [mskeForgeRel] at hrel
  obtain ⟨hab, hfg, hLog, hfgOk, hEqS⟩ := hrel
  obtain ⟨rfl, hncSelf⟩ := hEqS hbadF
  have hfgF : fs.forged = false := hfg.trans hbadF
  have hst : st = 0 ∨ st = 1 := by fin_cases st <;> simp
  have hOp : mskeForgeCombH F S sigBound forBob ideal n d pkA skA pkB skB
      (if st == 0 then .sendStage0Init else .sendStage1Init, req) (fs, log) =
      (ProbOracleComp.runWith
        (fun q' l => ProbComp.eval (S.signingOracle (if forBob then skB else skA) q' l))
        (mskeForgeInit F S sigBound forBob st
          ⟨n, d, if forBob then pkB else pkA, if forBob then pkA else pkB,
            if forBob then skA else skB⟩ fs) log).map fun ⟨⟨a, fs'⟩, l'⟩ => (a, fs', l') := by
    rcases hst with rfl | rfl <;> simp only [mskeForgeCombH, mskeForgeHandler, hab, hfgF,
      Bool.or_self, beq_self_eq_true, show ((1 : Fin 2) == 0) = false from rfl, reduceCtorEq,
      beq_iff_eq, Bool.false_eq_true, ↓reduceIte]
  have hStopEq : mskeForgeStopH F S n d pkA skA pkB skB forBob ideal
      (if st == 0 then .sendStage0Init else .sendStage1Init, req) (fs.st, bad) =
      (simMSKEInit F S d pkA skA pkB (ProbComp.eval (F.sampleExp n d)) st fs.st).map
        fun x => (x.1, (x.2, false)) := by
    rcases hst with rfl | rfl <;> simp only [mskeForgeStopH, hbadF, beq_self_eq_true,
      show ((1 : Fin 2) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      mskeForgeFlagStep, mskeForgeFlag, simMSKEChallenger, mskeSimChallenger]
  by_cases hblk : mskeInitBlocked fs.st st = true
  · refine mskeForgeStep_pure [] hbadF ⟨hab, hfg, hLog, hfgOk, hEqS⟩ ?_ ?_
    · rw [hOp]
      simp only [mskeForgeInit, hblk, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map]
    · rw [hStopEq]
      simp only [simMSKEInit, hblk, ↓reduceIte, PMF.pure_map]
  · have hC : mskeForgeCombH F S sigBound forBob ideal n d pkA skA pkB skB
        (if st == 0 then .sendStage0Init else .sendStage1Init, req) (fs, log) =
        (ProbComp.eval (F.sampleExp n d)).bind fun x =>
          let shX := F.smul (d, x, F.encode d (F.generator d))
          let pay := encMSKEAuthPayload ⟨mskeInitTag st, pkA, pkB, mskeBindInit fs.st st, shX, []⟩
          (ProbComp.eval (S.sign skA pay)).map fun sig =>
            let msg := encSignedShareMsg ⟨shX, sig⟩
            (msg, ({ fs with st := (fs.st.setStageState st
                { fs.st.stageState st with aInit := true, aEph := encNat x, aSent := msg }) },
              if forBob then log else pay :: log)) := by
      rw [hOp]
      simp only [mskeForgeInit, ite_eq_right hblk]
      have hS := mskeForge_runWith_sample_sign (F := F) (S := S) (sigBound := sigBound) (n := n)
        (d := d) (skSelf := if forBob then skB else skA) (skOther := if forBob then skA else skB)
        (!forBob) (fun x => encMSKEAuthPayload ⟨mskeInitTag st, pkA, pkB, mskeBindInit fs.st st,
          F.smul (d, x, F.encode d (F.generator d)), []⟩)
        (fun x sig =>
          let msg := encSignedShareMsg ⟨F.smul (d, x, F.encode d (F.generator d)), sig⟩
          (msg, { fs with st := (fs.st.setStageState st
            { fs.st.stageState st with aInit := true, aEph := encNat x, aSent := msg }) }))
        log hBoundSelf
      cases forBob <;> simpa using hS
    refine mskeForgeStep_lift ?_ fun _ _ _ hm => ?_
    · rw [hC, hStopEq]
      simp only [simMSKEInit, ite_eq_right hblk, hfgF, PMF.map_bind, PMF.map_comp,
        Function.comp_def]
    · rw [hC] at hm
      supp_cases hm
      refine ⟨hab, rfl, ?_, by simp [hfgF], fun _ => ⟨rfl, by simpa using hncSelf⟩⟩
      have hLogIf (m : List Bool) : (if forBob = true then log else m :: log) =
          if (!forBob) = true then m :: log else log := by cases forBob <;> rfl
      rw [hLogIf]
      exact mskeLogInv_update (st := st) (logThis := !forBob) hLog
        (mskeOrd_setStage hLog.1 hLog.2.1 hLog.2.2.1 (fun _ _ => rfl)
          (fun h1 _ => by
            subst h1
            cases h : fs.st.stage0.aFin <;> first | rfl | exact absurd hblk (by
              simp [mskeInitBlocked, h]))
          (fun h1 h => absurd (h1 ▸ rfl) h) ⟨fun _ => rfl, id, id⟩)
        (fun h => by
          have hb : forBob = true := by simpa using h
          simp [hb])
        (fun h => by
          have hb : forBob = false := by simpa using h
          simp only [hb, Bool.false_eq_true, ↓reduceIte]
          refine ⟨?_, trivial, by
            rcases hst with rfl | rfl <;> simp [mskeBindInit, MSKEState.setStageState,
              -encSignedShareMsg_apply, decSignedShareMsg.decode_enc]⟩
          rcases hst with rfl | rfl <;>
            simp only [mskeInitBlocked, MSKEState.stageState, Bool.or_eq_true, not_or,
              Bool.not_eq_true] at hblk ⊢ <;> exact hblk.1)

private theorem mskeForge_couple_respond {F : PrimeOrderGroupFamily} {S : WordSignatureScheme}
    {sigBound : ℕ → ℕ → ℕ} {forBob ideal : Bool} {n : ℕ} {d : F.Desc}
    {pkA skA pkB skB : List Bool}
    (hBoundSelf : ∀ msg sig,
      sig ∈ (ProbComp.eval (S.sign (if forBob then skB else skA) msg)).support →
        sig.length ≤ sigBound n msg.length)
    (st : Fin 2) (req : List Bool) (fs : MSKEForgeState) (log : List (List Bool))
    (s : MSKEState) (bad : Bool) (hbadF : bad = false)
    (hrel : mskeForgeRel S pkA pkB forBob (fs, log) (s, bad)) :
    mskeForgeStepGoal F S sigBound forBob ideal n d pkA skA pkB skB
      (if st == 0 then .sendStage0Respond else .sendStage1Respond, req) (fs, log) (s, bad) := by
  dsimp only [mskeForgeRel] at hrel
  obtain ⟨hab, hfg, hLog, hfgOk, hEqS⟩ := hrel
  obtain ⟨rfl, hncSelf⟩ := hEqS hbadF
  have hfgF : fs.forged = false := hfg.trans hbadF
  have hst : st = 0 ∨ st = 1 := by fin_cases st <;> simp
  let w := decSignedShareMsg.decode req
  let payA := encMSKEAuthPayload ⟨mskeInitTag st, pkA, pkB, mskeBindRespA fs.st st, w.share, []⟩
  let empty := encRespondReply ⟨[], false⟩
  have hOp : mskeForgeCombH F S sigBound forBob ideal n d pkA skA pkB skB
      (if st == 0 then .sendStage0Respond else .sendStage1Respond, req) (fs, log) =
      (ProbOracleComp.runWith (fun q' l => ProbComp.eval (S.signingOracle (if forBob then skB else
        skA) q' l)) (mskeForgeRespond F S sigBound forBob st ⟨n, d, if forBob then pkB else pkA,
        if forBob then pkA else pkB, if forBob then skA else skB⟩ req fs) log).map
        fun ⟨⟨a, fs'⟩, l'⟩ => (a, fs', l') := by
    rcases hst with rfl | rfl <;> simp only [mskeForgeCombH, mskeForgeHandler, hab, hfgF,
      Bool.or_self, beq_self_eq_true, show ((1 : Fin 2) == 0) = false from rfl, reduceCtorEq,
      beq_iff_eq, Bool.false_eq_true, ↓reduceIte]
  have hStopEq : mskeForgeStopH F S n d pkA skA pkB skB forBob ideal
      (if st == 0 then .sendStage0Respond else .sendStage1Respond, req) (fs.st, bad) =
      (simMSKERespond F S d pkA pkB skB (ProbComp.eval (F.sampleExp n d)) true st req fs.st).map
        fun x => (x.1, (x.2, !forBob && !mskeRespBlocked fs.st st && (encSignedShareMsg w == req &&
          S.verify pkA payA w.sig) && mskeForgeCondA fs.st st w.share)) := by
    rcases hst with rfl | rfl <;> simp only [mskeForgeStopH, hbadF, beq_self_eq_true,
      show ((1 : Fin 2) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      mskeForgeFlagStep, mskeForgeFlag, simMSKEChallenger, mskeSimChallenger, Bool.or_true, w, payA]
  dsimp only [w, payA] at hStopEq
  by_cases hblk : mskeRespBlocked fs.st st = true
  · exact mskeForgeStep_pure empty hbadF ⟨hab, hfg, hLog, hfgOk, hEqS⟩
      (by simp only [hOp, mskeForgeRespond, hblk, ↓reduceIte, ProbOracleComp.runWith_pure,
        PMF.pure_map, empty])
      (by simp only [hStopEq, simMSKERespond, hblk, Bool.not_true, Bool.and_false, Bool.false_and,
        ↓reduceIte, PMF.pure_map, empty])
  · by_cases hv : (encSignedShareMsg w == req && S.verify pkA payA w.sig) = true
    · by_cases hfa : mskeForgeCondA fs.st st w.share = true
      · cases forBob with
        | true =>
          exact mskeForgeStep_pure empty hbadF ⟨hab, hfg, hLog, hfgOk, hEqS⟩
            (by simp only [hOp, mskeForgeRespond, ite_eq_right hblk, ↓reduceIte, hv, hfa,
              ProbOracleComp.runWith_pure, PMF.pure_map, empty, w, payA])
            (by simp only [hStopEq, simMSKERespond, ite_eq_right hblk, hv, hfa, Bool.true_and,
              Bool.not_true, Bool.false_and, ↓reduceIte, PMF.pure_map, empty, w, payA])
        | false =>
          refine mskeForgeStep_lift (by simp only [hOp, hStopEq, mskeForgeRespond, simMSKERespond,
              hv, hfa, Bool.true_and, Bool.not_false, Bool.eq_false_iff.mpr hblk,
              Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map, w,
              payA]) fun _ _ _ hm => ?_
          simp only [hOp, mskeForgeRespond, ite_eq_right hblk, Bool.false_eq_true, ↓reduceIte,
            hv, hfa, ProbOracleComp.runWith_pure, PMF.pure_map, w, payA] at hm
          supp_cases hm
          exact ⟨hab, rfl, hLog, fun _ => ⟨mskeLogInv_not_contains hLog st w.share [] hfa,
            (Bool.and_eq_true _ _ |>.mp hv).2⟩, fun h => by simp at h⟩
      · let payB (y : ℕ) := encMSKEAuthPayload ⟨mskeRespTag st, pkA, pkB, mskeBindRespB fs.st st,
          w.share, F.smul (d, y, F.encode d (F.generator d))⟩
        let outR (y : ℕ) (sig : List Bool) := (encRespondReply ⟨encSignedShareMsg
          ⟨F.smul (d, y, F.encode d (F.generator d)), sig⟩, true⟩, { fs with st :=
            (fs.st.setStageState st { fs.st.stageState st with
            bFin := true, bRecv := req,
            bSent := encSignedShareMsg ⟨F.smul (d, y, F.encode d (F.generator d)), sig⟩,
            bKey := F.smul (d, y, w.share),
            bCorruptAtAccept := fs.st.corruptA || fs.st.corruptB }) })
        have hS := mskeForge_runWith_sample_sign (F := F) (S := S) (sigBound := sigBound) (n := n)
          (d := d) (skSelf := if forBob then skB else skA) (skOther := if forBob then skA else skB)
          forBob payB outR log hBoundSelf
        have hC : mskeForgeCombH F S sigBound forBob ideal n d pkA skA pkB skB
            (if st == 0 then .sendStage0Respond else .sendStage1Respond, req) (fs, log) =
            (ProbComp.eval (F.sampleExp n d)).bind fun y => (ProbComp.eval (S.sign skB
              (payB y))).map fun sig => ((outR y sig).1, (outR y sig).2,
                if forBob then payB y :: log else log) := by
          cases forBob <;> simpa only [hOp, mskeForgeRespond, ite_eq_right hblk, Bool.false_eq_true,
            ↓reduceIte, hv, ite_eq_right hfa, payA, payB, outR, w] using hS
        refine mskeForgeStep_lift (by simp only [hC, hStopEq, simMSKERespond, ite_eq_right hblk, hv,
            Bool.eq_false_iff.mpr hfa, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hfgF,
            PMF.map_bind, PMF.map_comp, Function.comp_def, outR, payA, payB, w]) fun _ _ _ hm => ?_
        rw [hC] at hm
        supp_cases hm
        dsimp only [outR]
        refine ⟨hab, rfl, mskeLogInv_update (st := st) (logThis := forBob) hLog
          (mskeOrd_setStage hLog.1 hLog.2.1 hLog.2.2.1 (fun h0 h => absurd (h0 ▸ rfl) h)
            (fun h1 h => absurd (h1 ▸ rfl) h) (fun h1 _ => by
              subst h1
              cases h : fs.st.stage0.bFin <;> first | rfl | exact absurd hblk (by
                simp [mskeRespBlocked, h])) ⟨id, id, fun _ => rfl⟩) (fun hb => by simp [hb])
          (fun hb => ?_), by simp [hfgF], fun _ => ⟨rfl, by simpa using hncSelf⟩⟩
        simp only [hb, ↓reduceIte]
        refine ⟨?_, trivial, by rcases hst with rfl | rfl <;> simp [payB, mskeBindRespB,
          MSKEState.setStageState, -encSignedShareMsg_apply, decSignedShareMsg.decode_enc, w]⟩
        rcases hst with rfl | rfl <;> simp only [mskeRespBlocked, MSKEState.stageState,
          Bool.or_eq_true, not_or, Bool.not_eq_true] at hblk ⊢ <;> exact hblk.1
    · dsimp only [w, payA] at hv
      exact mskeForgeStep_pure empty hbadF ⟨hab, hfg, hLog, hfgOk, hEqS⟩
        (by cases forBob <;> simp only [hOp, mskeForgeRespond, ite_eq_right hblk,
          Bool.false_eq_true, ↓reduceIte, ite_eq_right hv, ProbOracleComp.runWith_pure,
          PMF.pure_map, empty])
        (by simp only [hStopEq, simMSKERespond, ite_eq_right hblk, Bool.eq_false_iff.mpr hv,
          Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, PMF.pure_map, empty])

private theorem mskeForge_couple_finish {F : PrimeOrderGroupFamily} {S : WordSignatureScheme}
    {sigBound : ℕ → ℕ → ℕ} {forBob ideal : Bool} {n : ℕ} {d : F.Desc}
    {pkA skA pkB skB : List Bool}
    (st : Fin 2) (req : List Bool) (fs : MSKEForgeState) (log : List (List Bool))
    (s : MSKEState) (bad : Bool) (hbadF : bad = false)
    (hrel : mskeForgeRel S pkA pkB forBob (fs, log) (s, bad)) :
    mskeForgeStepGoal F S sigBound forBob ideal n d pkA skA pkB skB
      (if st == 0 then .sendStage0Finish else .sendStage1Finish, req) (fs, log) (s, bad) := by
  dsimp only [mskeForgeRel] at hrel
  obtain ⟨hab, hfg, hLog, hfgOk, hEqS⟩ := hrel
  obtain ⟨rfl, hncSelf⟩ := hEqS hbadF
  have hfgF : fs.forged = false := hfg.trans hbadF
  have hst : st = 0 ∨ st = 1 := by fin_cases st <;> simp
  let w1 := decSignedShareMsg.decode (fs.st.stageState st).aSent
  let w2 := decSignedShareMsg.decode req
  let payB :=
    encMSKEAuthPayload ⟨mskeRespTag st, pkA, pkB, mskeBindFinB fs.st st, w1.share, w2.share⟩
  have hOp : mskeForgeCombH F S sigBound forBob ideal n d pkA skA pkB skB
      (if st == 0 then .sendStage0Finish else .sendStage1Finish, req) (fs, log) =
      (ProbOracleComp.runWith
        (fun q' l => ProbComp.eval (S.signingOracle (if forBob then skB else skA) q' l))
        (mskeForgeFinish F S forBob st
          ⟨n, d, if forBob then pkB else pkA, if forBob then pkA else pkB,
            if forBob then skA else skB⟩ req fs) log).map fun ⟨⟨a, fs'⟩, l'⟩ => (a, fs', l') := by
    rcases hst with rfl | rfl <;> simp only [mskeForgeCombH, mskeForgeHandler, hab, hfgF,
      Bool.or_self, beq_self_eq_true, show ((1 : Fin 2) == 0) = false from rfl, reduceCtorEq,
      beq_iff_eq, Bool.false_eq_true, ↓reduceIte]
  have hStopEq : mskeForgeStopH F S n d pkA skA pkB skB forBob ideal
      (if st == 0 then .sendStage0Finish else .sendStage1Finish, req) (fs.st, bad) =
      (simMSKEFinish F S d pkA pkB forBob st req fs.st).map fun x =>
        (x.1, (x.2, forBob && !mskeFinBlocked fs.st st &&
          (encSignedShareMsg (decSignedShareMsg.decode req) == req &&
            S.verify pkB (encMSKEAuthPayload ⟨mskeRespTag st, pkA, pkB, mskeBindFinB fs.st st,
              (decSignedShareMsg.decode (fs.st.stageState st).aSent).share,
              (decSignedShareMsg.decode req).share⟩) (decSignedShareMsg.decode req).sig) &&
          mskeForgeCondB fs.st st (decSignedShareMsg.decode (fs.st.stageState st).aSent).share
            (decSignedShareMsg.decode req).share)) := by
    rcases hst with rfl | rfl <;> simp only [mskeForgeStopH, hbadF, beq_self_eq_true,
      show ((1 : Fin 2) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      mskeForgeFlagStep, mskeForgeFlag, simMSKEChallenger, mskeSimChallenger, Bool.and_true]
  by_cases hblk : mskeFinBlocked fs.st st = true
  · refine mskeForgeStep_pure (encBool false) hbadF ⟨hab, hfg, hLog, hfgOk, hEqS⟩ ?_ ?_
    · simp only [hOp, mskeForgeFinish, hblk, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map]
    · simp only [hStopEq, simMSKEFinish, hblk, Bool.not_true, Bool.and_false, Bool.false_and,
        ↓reduceIte, PMF.pure_map]
  · by_cases hv : (encSignedShareMsg w2 == req && S.verify pkB payB w2.sig) = true
    · dsimp only [w1, w2, payB] at hv
      by_cases hfb : (forBob && mskeForgeCondB fs.st st w1.share w2.share) = true
      · dsimp only [w1, w2] at hfb
        obtain ⟨hBTrue, hfcB⟩ := Bool.and_eq_true _ _ |>.mp hfb
        subst hBTrue
        have hC : mskeForgeCombH F S sigBound true ideal n d pkA skA pkB skB
            (if st == 0 then .sendStage0Finish else .sendStage1Finish, req) (fs, log) =
            PMF.pure (encBool false,
              ({ fs with forged := true, forgeMsg := payB, forgeSig := w2.sig }, log)) := by
          simp only [hOp, mskeForgeFinish, ite_eq_right hblk, ↓reduceIte, hv, hfcB,
            Bool.true_and, ProbOracleComp.runWith_pure, PMF.pure_map, w1, w2, payB]
        refine mskeForgeStep_lift ?_ fun _ _ _ hm => ?_
        · simp only [hC, hStopEq, simMSKEFinish, hv, hfcB, Bool.true_and,
            Bool.eq_false_iff.mpr hblk, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
            PMF.pure_map]
        · rw [hC] at hm
          supp_cases hm
          refine ⟨hab, rfl, hLog, fun _ => ⟨?_, (Bool.and_eq_true _ _ |>.mp hv).2⟩,
            fun h => by simp at h⟩
          simpa only [↓reduceIte] using
            mskeLogInv_not_contains hLog st w1.share w2.share (by simpa [w1, w2] using hfcB)
      · dsimp only [w1, w2] at hfb
        have hC : mskeForgeCombH F S sigBound forBob ideal n d pkA skA pkB skB
            (if st == 0 then .sendStage0Finish else .sendStage1Finish, req) (fs, log) =
            PMF.pure (encBool true,
              ({ fs with st := (fs.st.setStageState st { fs.st.stageState st with
                  aFin := true, aRecv := req,
                  aKey := F.smul (d, ofBits (fs.st.stageState st).aEph, w2.share),
                  aCorruptAtAccept := fs.st.corruptA || fs.st.corruptB }) }, log)) := by
          cases forBob <;> simp only [hOp, mskeForgeFinish, ite_eq_right hblk, Bool.false_eq_true,
            ↓reduceIte, hv, ite_eq_right hfb, ProbOracleComp.runWith_pure, PMF.pure_map, w2]
        refine mskeForgeStep_lift ?_ fun _ _ _ hm => ?_
        · have hFlagF : (forBob && !mskeFinBlocked fs.st st && true &&
              mskeForgeCondB fs.st st (decSignedShareMsg.decode (fs.st.stageState st).aSent).share
                (decSignedShareMsg.decode req).share) = false := by
            cases h1 : forBob <;>
              cases h2 : mskeForgeCondB fs.st st
                (decSignedShareMsg.decode (fs.st.stageState st).aSent).share
                (decSignedShareMsg.decode req).share <;> simp_all
          simp only [hC, hStopEq, simMSKEFinish, ite_eq_right hblk, hv, ite_eq_right hfb, hFlagF,
            hfgF, ↓reduceIte, PMF.pure_map, w2]
        · rw [hC] at hm
          supp_cases hm
          refine ⟨hab, rfl, mskeLogInv_preserve hLog ?_ (by cases forBob <;> simp),
            by simp [hfgF], fun _ => ⟨rfl, by simpa using hncSelf⟩⟩
          rcases hst with rfl | rfl
          · refine ⟨fun _ => ?_, fun _ => rfl, hLog.2.2.1⟩
            cases h : fs.st.stage0.aInit
            · simp [mskeFinBlocked, MSKEState.stageState, h] at hblk
            · simpa [MSKEState.setStageState, MSKEState.stageState] using h
          · exact ⟨hLog.1, hLog.2.1, hLog.2.2.1⟩
    · dsimp only [w1, w2, payB] at hv
      refine mskeForgeStep_pure (encBool false) hbadF ⟨hab, hfg, hLog, hfgOk, hEqS⟩ ?_ ?_
      · cases forBob <;> simp only [hOp, mskeForgeFinish, ite_eq_right hblk, Bool.false_eq_true,
          ↓reduceIte, ite_eq_right hv, ProbOracleComp.runWith_pure, PMF.pure_map]
      · simp only [hStopEq, simMSKEFinish, ite_eq_right hblk,
          Bool.eq_false_iff.mpr hv, Bool.and_false, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte, PMF.pure_map]

private theorem mskeForge_couple_oracle {F : PrimeOrderGroupFamily} {S : WordSignatureScheme}
    {sigBound : ℕ → ℕ → ℕ} {forBob ideal : Bool} {n : ℕ} {d : F.Desc}
    {pkA skA pkB skB : List Bool} (op : MSKEOp) (req : List Bool)
    (fs : MSKEForgeState) (log : List (List Bool)) (s : MSKEState) (bad : Bool)
    (hop : op = .getParams ∨ op = .revealStage ∨ op = .corrupt ∨ op = .testStage)
    (hbadF : bad = false) (hrel : mskeForgeRel S pkA pkB forBob (fs, log) (s, bad)) :
    mskeForgeStepGoal F S sigBound forBob ideal n d pkA skA pkB skB
      (op, req) (fs, log) (s, bad) := by
  dsimp only [mskeForgeRel] at hrel
  obtain ⟨hab, hfg, hLog, hfgOk, hEqS⟩ := hrel
  obtain ⟨rfl, hncSelf⟩ := hEqS hbadF
  have hfgF : fs.forged = false := hfg.trans hbadF
  have hRel0 : mskeForgeRel S pkA pkB forBob (fs, log) (fs.st, bad) :=
    ⟨hab, hfg, hLog, hfgOk, hEqS⟩
  cases op with
  | getParams =>
    refine mskeForgeStep_pure (encAKEPublic F.Desc F.encDesc ⟨d, pkA, pkB⟩) hbadF hRel0 ?_ ?_
    · cases forBob <;> simp only [mskeForgeCombH, mskeForgeHandler, hab, hfgF, Bool.or_self,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map]
    · simp only [mskeForgeStopH, hbadF, Bool.false_eq_true, ↓reduceIte, mskeForgeFlagStep,
        mskeForgeFlag, simMSKEChallenger, mskeSimChallenger, PMF.pure_map]
  | revealStage =>
    rcases hsq : decMSKEStageQuery.decode req with ⟨r, st⟩
    by_cases hfin : (fs.st.stageState st).finOf r = true
    · refine mskeForgeStep_lift ?_ fun _ _ _ hm => ?_
      · simp only [mskeForgeCombH, mskeForgeHandler, mskeForgeOracleHandler, mskeForgeStopH,
          mskeForgeFlagStep, mskeForgeFlag, simMSKEChallenger, mskeSimChallenger, hab, hfgF, hbadF,
          Bool.or_self, reduceCtorEq, beq_iff_eq, Bool.false_eq_true, ↓reduceIte,
          hsq, hfin, ProbOracleComp.runWith_pure, PMF.pure_map]
      · simp only [mskeForgeCombH, mskeForgeHandler, mskeForgeOracleHandler, hab, hfgF,
          Bool.or_self, reduceCtorEq, beq_iff_eq, Bool.false_eq_true, ↓reduceIte,
          hsq, hfin, ProbOracleComp.runWith_pure, PMF.pure_map] at hm
        supp_cases hm
        have hst : st = 0 ∨ st = 1 := by fin_cases st <;> simp
        refine ⟨rfl, rfl, mskeLogInv_preserve hLog
          (by rcases hst with rfl | rfl <;> cases r <;> exact ⟨hLog.1, hLog.2.1, hLog.2.2.1⟩)
          (by cases forBob <;> cases r <;> simp [MSKEStageState.markRevealed]),
          by simp, fun _ => ⟨rfl, by simpa using hncSelf⟩⟩
    · refine mskeForgeStep_pure [] hbadF hRel0 ?_ ?_
      · simp only [mskeForgeCombH, mskeForgeHandler, mskeForgeOracleHandler, hab, hfgF,
          Bool.or_self, reduceCtorEq, beq_iff_eq, Bool.false_eq_true, ↓reduceIte,
          hsq, ite_eq_right hfin, ProbOracleComp.runWith_pure, PMF.pure_map]
      · simp only [mskeForgeStopH, hbadF, Bool.false_eq_true, ↓reduceIte, mskeForgeFlagStep,
          mskeForgeFlag, simMSKEChallenger, mskeSimChallenger, hsq, ite_eq_right hfin, PMF.pure_map]
  | corrupt =>
    match hr : decRole.decode req, forBob with
    | .left, false | .right, true =>
      refine Or.inr ⟨fun _ _ hm => ?_, fun _ _ hm => ?_⟩
      · simp only [mskeForgeCombH, mskeForgeHandler, mskeForgeOracleHandler, hab, hfgF,
          Bool.or_self, reduceCtorEq, beq_iff_eq, Bool.false_eq_true,
          Bool.not_false, ↓reduceIte, hr, ProbOracleComp.runWith_pure, PMF.pure_map] at hm
        supp_cases hm
        exact ⟨rfl, rfl⟩
      · simp only [mskeForgeStopH, hbadF, Bool.false_eq_true, ↓reduceIte, mskeForgeFlagStep,
          mskeForgeFlag, simMSKEChallenger, mskeSimChallenger, hr, beq_self_eq_true,
          reduceCtorEq, beq_iff_eq, PMF.pure_map] at hm
        supp_cases hm
        exact ⟨rfl, rfl⟩
    | .left, true | .right, false =>
      refine mskeForgeStep_lift ?_ fun _ _ _ hm => ?_
      · simp only [mskeForgeCombH, mskeForgeHandler, mskeForgeOracleHandler, mskeForgeStopH,
          mskeForgeFlagStep, mskeForgeFlag, simMSKEChallenger, mskeSimChallenger, hab, hfgF, hbadF,
          Bool.or_self, beq_self_eq_true, reduceCtorEq, beq_iff_eq, Bool.false_eq_true,
          Bool.not_true, hr, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map]
      · simp only [mskeForgeCombH, mskeForgeHandler, mskeForgeOracleHandler, hab, hfgF,
          Bool.or_self, reduceCtorEq, beq_iff_eq, Bool.false_eq_true,
          Bool.not_true, hr, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map] at hm
        supp_cases hm
        exact ⟨rfl, rfl, hLog, by simp, fun _ => ⟨rfl, hncSelf⟩⟩
  | testStage =>
    rcases hsq : decMSKEStageQuery.decode req with ⟨r, st⟩
    by_cases ht : fs.st.tested = true
    · refine mskeForgeStep_pure [] hbadF hRel0 ?_ ?_
      · simp only [mskeForgeCombH, mskeForgeHandler, mskeForgeOracleHandler, hab, hfgF, ht,
          Bool.or_self, reduceCtorEq, beq_iff_eq, Bool.false_eq_true, ↓reduceIte,
          ProbOracleComp.runWith_pure, PMF.pure_map]
      · simp only [mskeForgeStopH, hbadF, ht, Bool.false_eq_true, ↓reduceIte, mskeForgeFlagStep,
          mskeForgeFlag, simMSKEChallenger, mskeSimChallenger, PMF.pure_map]
    · by_cases hfin : (fs.st.stageState st).finOf r = true
      · refine mskeForgeStep_lift ?_ fun _ _ _ hm => ?_
        · cases ideal <;>
            simp only [mskeForgeCombH, mskeForgeHandler, mskeForgeOracleHandler, mskeForgeStopH,
              mskeForgeFlagStep, mskeForgeFlag, simMSKEChallenger, mskeSimChallenger,
              mskeSampleExpKeyLaw, hab, hfgF, hbadF, Bool.or_self, reduceCtorEq, beq_iff_eq,
              ite_eq_right ht, hsq, hfin, Bool.false_eq_true, ↓reduceIte,
              ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
              ProbOracleComp.runWith_pure, PMF.bind_bind, PMF.pure_bind,
              Function.comp_def, PMF.map]
        · cases ideal <;>
            (simp only [mskeForgeCombH, mskeForgeHandler, mskeForgeOracleHandler, hab, hfgF,
                Bool.or_self, reduceCtorEq, beq_iff_eq, ite_eq_right ht, hsq, hfin,
                Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_bind,
                ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure,
                PMF.bind_map, PMF.map_bind, PMF.pure_map, Function.comp_def] at hm
             supp_cases hm
             exact ⟨rfl, rfl, hLog, by simp, fun _ => ⟨rfl, hncSelf⟩⟩)
      · refine mskeForgeStep_pure [] hbadF hRel0 ?_ ?_
        · simp only [mskeForgeCombH, mskeForgeHandler, mskeForgeOracleHandler, hab, hfgF,
            Bool.or_self, reduceCtorEq, beq_iff_eq, ite_eq_right ht, hsq, ite_eq_right hfin,
            Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map]
        · simp only [mskeForgeStopH, hbadF, ite_eq_right ht, hsq, ite_eq_right hfin,
            Bool.false_eq_true, ↓reduceIte, mskeForgeFlagStep, mskeForgeFlag, simMSKEChallenger,
            mskeSimChallenger, PMF.pure_map]
  | _ => rcases hop with h | h | h | h <;> cases h

/-- **Hop 2**: rejecting uncorrupted Alice (`forBob = false`) or Bob (`forBob = true`, with Alice
forgeries already rejected) signature forgeries changes `simMSKEGame` by at most the EUF-CMA
success probability of `mskeToEUFCMA`. -/
theorem advantage_simMSKEGame_forge_le (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (setupComp : ℕ → ProbComp F.Desc) (sigBound : ℕ → ℕ → ℕ) (forBob ideal : Bool)
    (adversary : MSKEAdversary) (n : ℕ)
    (hsigBound : ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support → sig.length ≤ sigBound n msg.length) :
    Game.advantage
      (simMSKEGame F S (fun m => ProbComp.eval (setupComp m)) forBob false
        (fun d => if ideal then some (mskeSampleExpKeyLaw F n d) else none) adversary n)
      (simMSKEGame F S (fun m => ProbComp.eval (setupComp m)) true forBob
        (fun d => if ideal then some (mskeSampleExpKeyLaw F n d) else none) adversary n) ≤
      Game.succProbability (ProbComp.eval (S.eufCmaGame
        (mskeToEUFCMA F S setupComp sigBound forBob ideal adversary) n)) := by
  simp only [simMSKEGame, WordSignatureScheme.eufCmaGame, mskeToEUFCMA, ProbComp.eval_bind,
    ProbComp.eval_pure, ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure, pmf_norm]
  rw [PMF.bind_comm (ProbComp.eval (S.keyGen n)) (ProbComp.eval (setupComp n))]
  refine Game.advantage_bind_le_succProbability_bind_on_support _ _ _ _ fun d _ => ?_
  conv_rhs => rw [show ∀ g : _ → _ → Game, (ProbComp.eval (S.keyGen n)).bind (fun a =>
    (ProbComp.eval (S.keyGen n)).bind (g a)) = (ProbComp.eval (S.keyGen n)).bind fun a =>
    (ProbComp.eval (S.keyGen n)).bind fun b => if forBob then g b a else g a b from
      fun _ => by cases forBob <;> first | rfl | exact PMF.bind_comm _ _ _]
  refine Game.advantage_bind_le_succProbability_bind_on_support _ _ _ _ fun ⟨pkA, skA⟩ hA =>
    Game.advantage_bind_le_succProbability_bind_on_support _ _ _ _ fun ⟨pkB, skB⟩ hB => ?_
  have hBnd (m g) (hg : g ∈ (ProbComp.eval (S.sign (if forBob then skB else skA) m)).support) :
      g.length ≤ sigBound n m.length := by
    cases forBob <;> first | exact hsigBound _ hA m g hg | exact hsigBound _ hB m g hg
  let step (rt : Bool) := mskeForgeFlagStep F S n d pkA skA pkB skB forBob ideal rt
  let hStop := mskeForgeStopH F S n d pkA skA pkB skB forBob ideal
  let hComb := mskeForgeCombH F S sigBound forBob ideal n d pkA skA pkB skB
  let outF (p : Bool × MSKEState) : Bool := p.1 && p.2.tested && mskeFreshBool p.2
  let post1 (x : Bool × MSKEForgeState × List (List Bool)) : Bool := x.2.1.forged &&
    !x.2.2.contains x.2.1.forgeMsg &&
    S.verify (if forBob then pkB else pkA) x.2.1.forgeMsg x.2.1.forgeSig
  have hiub01 := ProbOracleComp.identicalUntilBad_withBadFlag (step false) (step true)
    (mskeForgeFlagStep_agree_false F S n d pkA skA pkB skB forBob ideal)
  have hiub1S := ProbOracleComp.IdenticalUntilBad.of_flag
    (first := OracleComp.withBadFlag (step true)) (second := hStop)
    (OracleComp.isFlagMonotone_withBadFlag _)
    (fun _ _ _ hx => (congrArg (fun p : _ × _ × Bool => p.2.2)
      ((PMF.mem_support_pure_iff _ _).mp (by simpa [hStop, mskeForgeStopH] using hx))).trans rfl)
    fun _ _ _ _ => by simp [hStop, mskeForgeStopH, step]
  have hCouple : (ProbOracleComp.runWith hComb (adversary n []) ({}, [])).map post1 =
      (ProbOracleComp.runWith hStop (adversary n []) ({}, false)).map fun x => x.2.2 :=
    ProbOracleComp.runWith_map_eq_of_rel_dead hComb hStop (mskeForgeRel S pkA pkB forBob)
      mskeForgeDead1
      (mskeForgeDead2 forBob) post1 (fun x => x.2.2)
      (fun _ ⟨fs, _⟩ ⟨_, bad⟩ ⟨_, hfg, _, hfgOk, _⟩ => by cases bad <;> simp_all [post1])
      (fun _ _ hd => by simp [post1, hd.2]) (fun _ _ hd => hd.2)
      (fun _ ⟨fs, log⟩ hd _ _ hm => by
        simp only [hComb, mskeForgeCombH, mskeForgeHandler, show fs.aborted = true from hd.1,
          Bool.true_or, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.pure_map] at hm
        exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hm)).2 ▸ hd)
      (mskeForge_dead2_mono F S n d pkA skA pkB skB forBob ideal)
      (fun ⟨op, req⟩ ⟨fs, log⟩ ⟨s, bad⟩ hrel => by
        by_cases hbad : bad = true
        · have hfgT : fs.forged = true := hrel.2.1.trans hbad
          exact Or.inl ⟨PMF.pure ([], (fs, log), (s, true)), by simp [hComb, mskeForgeCombH,
            mskeForgeHandler, hfgT, ProbOracleComp.runWith_pure], by simp [hStop, mskeForgeStopH,
            hbad], fun _ _ _ hm => by
              supp_cases hm
              exact Or.inl ⟨hrel.1, hfgT, hrel.2.2.1, hrel.2.2.2.1, fun h => by simp at h⟩⟩
        · have hF : bad = false := Bool.eq_false_iff.mpr hbad
          cases op with
          | getParams => exact mskeForge_couple_oracle _ req fs log s bad (.inl rfl) hF hrel
          | sendStage0Init => exact mskeForge_couple_init hBnd 0 req fs log s bad hF hrel
          | sendStage0Respond => exact mskeForge_couple_respond hBnd 0 req fs log s bad hF hrel
          | sendStage0Finish => exact mskeForge_couple_finish 0 req fs log s bad hF hrel
          | sendStage1Init => exact mskeForge_couple_init hBnd 1 req fs log s bad hF hrel
          | sendStage1Respond => exact mskeForge_couple_respond hBnd 1 req fs log s bad hF hrel
          | sendStage1Finish => exact mskeForge_couple_finish 1 req fs log s bad hF hrel
          | revealStage | corrupt | testStage =>
            exact mskeForge_couple_oracle _ req fs log s bad (by decide) hF hrel)
      (adversary n []) ({}, []) ({}, false) ⟨rfl, rfl, ⟨by simp, by simp, by simp,
        fun _ h => by simp at h⟩, by simp, fun _ => ⟨rfl, by cases forBob <;> rfl⟩⟩
  have hBind (rt : Bool) : (ProbOracleComp.runWith (OracleComp.withBadFlag (step rt))
      (adversary n []) ({}, false)).bind (PMF.pure ∘ outF ∘ Prod.map id Prod.fst) = _ :=
    (PMF.map_comp _ _ _).symm.trans (congrArg (PMF.map outF)
      (ProbOracleComp.runWith_withBadFlag_map_fst (step rt) _
        (fun _ _ => (PMF.map_comp _ _ _).trans (PMF.map_id _)) (adversary n []) {} false))
  have hAdv := hiub01.advantage_le (adversary n []) ({}, false)
    (PMF.pure ∘ outF ∘ Prod.map id Prod.fst)
  simp only [hBind, hiub01.bad_eq, hiub1S.bad_eq, Bool.or_false, Bool.and_false, Bool.or_true,
    Bool.and_true] at hAdv
  rw [← NNReal.coe_le_coe, Game.coe_succProbability]
  refine hAdv.trans (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_)
  rw [show {x : Bool × MSKEState × Bool | OracleComp.FlagBad x.2} = (fun x => x.2.2) ⁻¹' {true}
      from rfl, ← PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_singleton, ← hCouple]
  cases forBob <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    rw [ProbOracleComp.runWith_run_interpret, PMF.bind_map] <;>
    exact Cslib.Probability.PMF.map_true_mono _ fun x _ hx => by simp_all [post1]

end Cslib.Crypto.Protocols.AKE
