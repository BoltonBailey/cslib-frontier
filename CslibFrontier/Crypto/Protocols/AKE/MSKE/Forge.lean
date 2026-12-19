/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AKE.MSKE.Defs
import CslibFrontier.Computability.Probabilistic.Oracle.BoundedProgress
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Certified EUF-CMA forgery reduction for `twoStageSignedDH` (`MSKE`)

Constructs the stage-parameterized EUF-CMA forger `mskeToEUFCMA` against `twoStageSignedDH F S`
and proves its uniform strict oracle-PPT efficiency certificate `isOraclePPT_mskeToEUFCMA`,
together with the shared stage-indexed protocol helpers reused by the MSKE DDH reduction
(`CslibFrontier.Crypto.Protocols.AKE.MSKE.DDH`).
-/

public section

namespace Cslib.Crypto.Protocols.AKE

open Cslib Cslib.Crypto Cslib.Crypto.AKE Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Shared stage-indexed protocol helpers for `twoStageSignedDH` -/

/-- Domain-separation tag for Alice's initiator message in stage `st : Fin 2`. -/
@[expose] def mskeInitTag (st : Fin 2) : MSKEAuthTag :=
  if st == 0 then .stage0Init else .stage1Init

/-- Domain-separation tag for Bob's responder message in stage `st : Fin 2`. -/
@[expose] def mskeRespTag (st : Fin 2) : MSKEAuthTag :=
  if st == 0 then .stage0Respond else .stage1Respond

/-- Stage-0 transcript share bound into Alice's `stageInit` payload (`[]` in stage 0,
Alice's stage-0 share in stage 1). -/
@[expose] def mskeBindInit (s : MSKEState) (st : Fin 2) : List Bool :=
  if st == 0 then [] else (decSignedShareMsg.decode s.stage0.aSent).share

/-- Stage-0 transcript share bound into Alice's verified message during `stageRespond` (`[]` in
stage 0, Bob's received stage-0 share in stage 1). -/
@[expose] def mskeBindRespA (s : MSKEState) (st : Fin 2) : List Bool :=
  if st == 0 then [] else (decSignedShareMsg.decode s.stage0.bRecv).share

/-- Stage-0 transcript share bound into Bob's `stageRespond` payload (`[]` in stage 0,
Bob's sent stage-0 share in stage 1). -/
@[expose] def mskeBindRespB (s : MSKEState) (st : Fin 2) : List Bool :=
  if st == 0 then [] else (decSignedShareMsg.decode s.stage0.bSent).share

/-- Stage-0 transcript share bound into Bob's verified message during `stageFinish` (`[]` in
stage 0, Alice's received stage-0 share in stage 1). -/
@[expose] def mskeBindFinB (s : MSKEState) (st : Fin 2) : List Bool :=
  if st == 0 then [] else (decSignedShareMsg.decode s.stage0.aRecv).share

/-- Guard checking whether `sendStage{0,1}Init` is blocked in state `s`. -/
@[expose] def mskeInitBlocked (s : MSKEState) (st : Fin 2) : Bool :=
  (s.stageState st).aInit || (st == 1 && !s.stage0.aFin)

/-- Guard checking whether `sendStage{0,1}Respond` is blocked in state `s`. -/
@[expose] def mskeRespBlocked (s : MSKEState) (st : Fin 2) : Bool :=
  (s.stageState st).bFin || (st == 1 && !s.stage0.bFin)

/-- Guard checking whether `sendStage{0,1}Finish` is blocked in state `s`. -/
@[expose] def mskeFinBlocked (s : MSKEState) (st : Fin 2) : Bool :=
  !(s.stageState st).aInit || (s.stageState st).aFin

/-- Forgery condition for Alice's initiator message at stage `st` with incoming share `sh`: Alice is
uncorrupted, and either Alice did not initiate stage `st`, the share differs from Alice's sent
share, or (in stage 1) the bound stage-0 share differs from Alice's stage-0 sent share. -/
@[expose] def mskeForgeCondA (s : MSKEState) (st : Fin 2) (sh : List Bool) : Bool :=
  let ss := s.stageState st
  !s.corruptA &&
    (!ss.aInit ||
      (st == 1 && (!s.stage0.aInit ||
        (decSignedShareMsg.decode s.stage0.bRecv).share !=
          (decSignedShareMsg.decode s.stage0.aSent).share)) ||
      sh != (decSignedShareMsg.decode ss.aSent).share)

/-- Forgery condition for Bob's responder message at stage `st` with Alice's share `sh1` and
incoming share `sh2`: Bob is uncorrupted, and either Bob did not respond in stage `st`, the stage-1
binding share differs, or the initiator/responder shares disagree with Bob's stage transcript. -/
@[expose] def mskeForgeCondB (s : MSKEState) (st : Fin 2) (sh1 sh2 : List Bool) : Bool :=
  let ss := s.stageState st
  !s.corruptB &&
    (!ss.bFin ||
      (st == 1 && (!s.stage0.bFin ||
        (decSignedShareMsg.decode s.stage0.aRecv).share !=
          (decSignedShareMsg.decode s.stage0.bSent).share)) ||
      sh1 != (decSignedShareMsg.decode ss.bRecv).share ||
      sh2 != (decSignedShareMsg.decode ss.bSent).share)

/-- Number of completed protocol steps across both stages (`≤ 6`), used to bound stateful
simulation growth in both the EUF-CMA and DDH reductions. -/
@[expose] def mskeStateProgress (s : MSKEState) : ℕ :=
  s.stage0.aInit.toNat + s.stage0.bFin.toNat + s.stage0.aFin.toNat +
  s.stage1.aInit.toNat + s.stage1.bFin.toNat + s.stage1.aFin.toNat

/-- Every `MSKEState` has at most `6` completed protocol steps. -/
theorem mskeStateProgress_le (s : MSKEState) : mskeStateProgress s ≤ 6 := by
  have hb : ∀ b : Bool, b.toNat ≤ 1 := fun b => by cases b <;> decide
  dsimp only [mskeStateProgress]
  have := hb s.stage0.aInit
  have := hb s.stage0.bFin
  have := hb s.stage0.aFin
  have := hb s.stage1.aInit
  have := hb s.stage1.bFin
  have := hb s.stage1.aFin
  omega

/-- Marking a stage revealed preserves `mskeStateProgress`. -/
@[simp]
theorem mskeStateProgress_markRevealed (s : MSKEState) (st : Fin 2) (r : Role) :
    mskeStateProgress (s.setStageState st ((s.stageState st).markRevealed r)) =
      mskeStateProgress s := by
  fin_cases st <;> cases r <;> rfl

/-- Updating `aInit`, `bFin`, or `aFin` from `false` to `true` at stage `st` strictly increases
`mskeStateProgress`. -/
theorem mskeStateProgress_lt_setStageState (s : MSKEState) (st : Fin 2) {ss : MSKEStageState}
    (h : ((s.stageState st).aInit = false ∧ ss.aInit = true ∧
        ss.bFin = (s.stageState st).bFin ∧ ss.aFin = (s.stageState st).aFin) ∨
      ((s.stageState st).bFin = false ∧ ss.bFin = true ∧
        ss.aInit = (s.stageState st).aInit ∧ ss.aFin = (s.stageState st).aFin) ∨
      ((s.stageState st).aFin = false ∧ ss.aFin = true ∧
        ss.aInit = (s.stageState st).aInit ∧ ss.bFin = (s.stageState st).bFin)) :
    mskeStateProgress s < mskeStateProgress (s.setStageState st ss) := by
  have hst : st = 0 ∨ st = 1 := by fin_cases st <;> simp
  rcases hst with rfl | rfl <;>
    rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
    simp_all [mskeStateProgress, MSKEState.setStageState, MSKEState.stageState]

/-! ### Shared polynomial-time helpers -/

/-- `MSKEStageState.finOf` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_mskeFinOf :
    ComputableInPolyTime (fun p : MSKEStageState × Role => p.1.finOf p.2)
      (encProd encMSKEStageState encRole) encBool := by
  have _ : ComputableInPolyTime (fun r : Role => r == .left) encRole encBool :=
    ComputableInPolyTime.of_finite _
  realize_ppt [MSKEStageState.finOf]

/-- `MSKEStageState.keyOf` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_mskeKeyOf :
    ComputableInPolyTime (fun p : MSKEStageState × Role => p.1.keyOf p.2)
      (encProd encMSKEStageState encRole) encBits := by
  have _ : ComputableInPolyTime (fun r : Role => r == .left) encRole encBool :=
    ComputableInPolyTime.of_finite _
  realize_ppt [MSKEStageState.keyOf]

/-- `MSKEStageState.markRevealed` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_mskeMarkRevealed :
    ComputableInPolyTime (fun p : MSKEStageState × Role => p.1.markRevealed p.2)
      (encProd encMSKEStageState encRole) encMSKEStageState := by
  have _ : ComputableInPolyTime (fun r : Role => r == .left) encRole encBool :=
    ComputableInPolyTime.of_finite _
  realize_ppt [MSKEStageState.markRevealed]

/-- `MSKEState.stageState` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_mskeStageState :
    ComputableInPolyTime (fun p : MSKEState × Fin 2 => p.1.stageState p.2)
      (encProd encMSKEState encFin2) encMSKEStageState := by
  have _ : ComputableInPolyTime (fun k : Fin 2 => k == 0) encFin2 encBool :=
    ComputableInPolyTime.of_finite _
  realize_ppt [MSKEState.stageState]

/-- `MSKEState.setStageState` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_mskeSetStageState :
    ComputableInPolyTime (fun p : MSKEState × Fin 2 × MSKEStageState =>
      p.1.setStageState p.2.1 p.2.2)
      (encProd encMSKEState (encProd encFin2 encMSKEStageState)) encMSKEState := by
  have _ : ComputableInPolyTime (fun k : Fin 2 => k == 0) encFin2 encBool :=
    ComputableInPolyTime.of_finite _
  realize_ppt [MSKEState.setStageState]

/-- `mskeFreshBool` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_mskeFreshBool :
    ComputableInPolyTime mskeFreshBool encMSKEState encBool := by
  realize_ppt [mskeFreshBool, MSKEStageState.freshBool]

/-! ### Certified EUF-CMA forgery reduction (`mskeToEUFCMA`) -/

/-- Context carried by the EUF-CMA forgery reduction against `twoStageSignedDH`. -/
structure MSKEForgeCtx (F : PrimeOrderGroupFamily) where
  /-- Unary security parameter `n`. -/
  n : ℕ
  /-- Public group parameters `d`. -/
  d : F.Desc
  /-- Public key under attack (behind the EUF-CMA signing oracle). -/
  pkSelf : List Bool
  /-- Honest peer's public key. -/
  pkOther : List Bool
  /-- Honest peer's secret signing key. -/
  skOther : List Bool

private enc_structure encMSKEForgeCtx (F : PrimeOrderGroupFamily) : MSKEForgeCtx F where
  n : encUnary, d : F.encDesc, pkSelf : encBits, pkOther : encBits, skOther : encBits

/-- State carried by `mskeForgeHandler`. -/
@[ext]
structure MSKEForgeState where
  /-- Underlying `MSKEState`. -/
  st : MSKEState := {}
  /-- Whether a forgery against `pkSelf` has been captured. -/
  forged : Bool := false
  /-- Forged payload (once `forged = true`). -/
  forgeMsg : List Bool := []
  /-- Forged signature (once `forged = true`). -/
  forgeSig : List Bool := []
  /-- Whether the simulator aborted because the signing-oracle party was corrupted. -/
  aborted : Bool := false
  deriving DecidableEq, Repr

private enc_structure encMSKEForgeState : MSKEForgeState where
  st : encMSKEState, forged : encBool, forgeMsg : encBits, forgeSig : encBits, aborted : encBool

private theorem length_encMSKEForgeState_eq (fs : MSKEForgeState) :
    (encMSKEForgeState fs).length =
      2 * (encMSKEState fs.st).length + 2 * fs.forgeMsg.length + 2 * fs.forgeSig.length + 7 := by
  enc_len [encMSKEForgeState_apply]

/-- Stage-parameterized init sub-handler of `mskeForgeHandler`. -/
@[expose] noncomputable def mskeForgeInit (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ) (forBob : Bool) (st : Fin 2) (ctx : MSKEForgeCtx F)
    (fs : MSKEForgeState) : FunctionOracleComp Unit (List Bool × MSKEForgeState) :=
  let pkA := if forBob then ctx.pkOther else ctx.pkSelf
  let pkB := if forBob then ctx.pkSelf else ctx.pkOther
  let ss := fs.st.stageState st
  if mskeInitBlocked fs.st st then pure ([], fs)
  else do
    let x ← ProbOracleComp.sample (F.sampleExp ctx.n ctx.d)
    let shX := F.smul (ctx.d, x, F.encode ctx.d (F.generator ctx.d))
    let payload :=
      encMSKEAuthPayload ⟨mskeInitTag st, pkA, pkB, mskeBindInit fs.st st, shX, []⟩
    (if forBob then ProbOracleComp.sample (S.sign ctx.skOther payload)
      else (List.take (sigBound ctx.n payload.length)) <$> ProbOracleComp.query ((), payload))
      >>= fun sig =>
        let msg := encSignedShareMsg ⟨shX, sig⟩
        pure (msg,
          { fs with
            st := fs.st.setStageState st
              { ss with aInit := true, aEph := encNat x, aSent := msg } })

/-- Stage-parameterized respond sub-handler of `mskeForgeHandler`. -/
@[expose] noncomputable def mskeForgeRespond (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ) (forBob : Bool) (st : Fin 2) (ctx : MSKEForgeCtx F) (req : List Bool)
    (fs : MSKEForgeState) : FunctionOracleComp Unit (List Bool × MSKEForgeState) :=
  let pkA := if forBob then ctx.pkOther else ctx.pkSelf
  let pkB := if forBob then ctx.pkSelf else ctx.pkOther
  let ss := fs.st.stageState st
  if mskeRespBlocked fs.st st then pure (encRespondReply ⟨[], false⟩, fs)
  else
    let w := decSignedShareMsg.decode req
    let payloadA :=
      encMSKEAuthPayload ⟨mskeInitTag st, pkA, pkB, mskeBindRespA fs.st st, w.share, []⟩
    if encSignedShareMsg w == req && S.verify pkA payloadA w.sig then
      if mskeForgeCondA fs.st st w.share then
        if forBob then pure (encRespondReply ⟨[], false⟩, fs)
        else
          pure (encRespondReply ⟨[], false⟩,
            { fs with forged := true, forgeMsg := payloadA, forgeSig := w.sig })
      else do
        let y ← ProbOracleComp.sample (F.sampleExp ctx.n ctx.d)
        let shY := F.smul (ctx.d, y, F.encode ctx.d (F.generator ctx.d))
        let payloadB :=
          encMSKEAuthPayload ⟨mskeRespTag st, pkA, pkB, mskeBindRespB fs.st st, w.share, shY⟩
        (if forBob then
            (List.take (sigBound ctx.n payloadB.length)) <$> ProbOracleComp.query ((), payloadB)
          else ProbOracleComp.sample (S.sign ctx.skOther payloadB)) >>= fun sig =>
          let msg := encSignedShareMsg ⟨shY, sig⟩
          pure (encRespondReply ⟨msg, true⟩,
            { fs with
              st := fs.st.setStageState st
                { ss with
                  bFin := true, bRecv := req, bSent := msg,
                  bKey := F.smul (ctx.d, y, w.share),
                  bCorruptAtAccept := fs.st.corruptA || fs.st.corruptB } })
    else pure (encRespondReply ⟨[], false⟩, fs)

/-- Stage-parameterized finish sub-handler of `mskeForgeHandler`. -/
@[expose] noncomputable def mskeForgeFinish (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (forBob : Bool) (st : Fin 2) (ctx : MSKEForgeCtx F) (req : List Bool) (fs : MSKEForgeState) :
    FunctionOracleComp Unit (List Bool × MSKEForgeState) :=
  let pkA := if forBob then ctx.pkOther else ctx.pkSelf
  let pkB := if forBob then ctx.pkSelf else ctx.pkOther
  let ss := fs.st.stageState st
  if mskeFinBlocked fs.st st then pure (encBool false, fs)
  else
    let w1 := decSignedShareMsg.decode ss.aSent
    let w2 := decSignedShareMsg.decode req
    let payloadB :=
      encMSKEAuthPayload ⟨mskeRespTag st, pkA, pkB, mskeBindFinB fs.st st, w1.share, w2.share⟩
    if encSignedShareMsg w2 == req && S.verify pkB payloadB w2.sig then
      if forBob && mskeForgeCondB fs.st st w1.share w2.share then
        pure (encBool false,
          { fs with forged := true, forgeMsg := payloadB, forgeSig := w2.sig })
      else
        pure (encBool true,
          { fs with
            st := fs.st.setStageState st
              { ss with
                aFin := true, aRecv := req,
                aKey := F.smul (ctx.d, ofBits ss.aEph, w2.share),
                aCorruptAtAccept := fs.st.corruptA || fs.st.corruptB } })
    else pure (encBool false, fs)

/-- Oracle sub-handler of `mskeForgeHandler` (`revealStage`, `corrupt`, `testStage`). -/
@[expose] noncomputable def mskeForgeOracleHandler (F : PrimeOrderGroupFamily)
    (forBob ideal : Bool) (ctx : MSKEForgeCtx F)
    (q : MSKEOp × List Bool) (fs : MSKEForgeState) :
    FunctionOracleComp Unit (List Bool × MSKEForgeState) :=
  let op := q.1
  let req := q.2
  if op == .revealStage then
    let sq := decMSKEStageQuery.decode req
    let ss := fs.st.stageState sq.stage
    if ss.finOf sq.role then
      pure (ss.keyOf sq.role,
        { fs with st := fs.st.setStageState sq.stage (ss.markRevealed sq.role) })
    else pure ([], fs)
  else if op == .corrupt then
    if decRole.decode req == .left then
      if !forBob then pure ([], { fs with aborted := true })
      else pure (ctx.skOther, { fs with st := { fs.st with corruptA := true } })
    else
      if forBob then pure ([], { fs with aborted := true })
      else pure (ctx.skOther, { fs with st := { fs.st with corruptB := true } })
  else
    if fs.st.tested then pure ([], fs)
    else
      let sq := decMSKEStageQuery.decode req
      let ss := fs.st.stageState sq.stage
      if ss.finOf sq.role then
        let st' := { fs.st with tested := true, testRole := sq.role, testStage := sq.stage }
        if ideal then do
          let c ← ProbOracleComp.sample (F.sampleExp ctx.n ctx.d)
          let k := F.smul (ctx.d, c, F.encode ctx.d (F.generator ctx.d))
          pure (encSilentOption encBits (some k), { fs with st := st' })
        else pure (encSilentOption encBits (some (ss.keyOf sq.role)), { fs with st := st' })
      else pure ([], fs)

/-- Unified EUF-CMA simulation handler for `twoStageSignedDH` (`forBob = false` attacks Alice's
key; `forBob = true` rejects uncorrupted Alice forgeries and attacks Bob's key). -/
@[expose] noncomputable def mskeForgeHandler (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ) (forBob ideal : Bool) (ctx : MSKEForgeCtx F)
    (q : MSKEOp × List Bool) (fs : MSKEForgeState) :
    FunctionOracleComp Unit (List Bool × MSKEForgeState) :=
  if fs.aborted || fs.forged then pure ([], fs)
  else if q.1 == .getParams then
    pure (encAKEPublic F.Desc F.encDesc ⟨ctx.d, if forBob then ctx.pkOther else ctx.pkSelf,
      if forBob then ctx.pkSelf else ctx.pkOther⟩, fs)
  else if q.1 == .sendStage0Init then mskeForgeInit F S sigBound forBob 0 ctx fs
  else if q.1 == .sendStage0Respond then mskeForgeRespond F S sigBound forBob 0 ctx q.2 fs
  else if q.1 == .sendStage0Finish then mskeForgeFinish F S forBob 0 ctx q.2 fs
  else if q.1 == .sendStage1Init then mskeForgeInit F S sigBound forBob 1 ctx fs
  else if q.1 == .sendStage1Respond then mskeForgeRespond F S sigBound forBob 1 ctx q.2 fs
  else if q.1 == .sendStage1Finish then mskeForgeFinish F S forBob 1 ctx q.2 fs
  else mskeForgeOracleHandler F forBob ideal ctx q fs

/-- Unified EUF-CMA forger for `twoStageSignedDH` (`forBob = false` attacks Alice's key;
`forBob = true` rejects uncorrupted Alice forgeries and attacks Bob's key). -/
@[expose] noncomputable def mskeToEUFCMA (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (setupComp : ℕ → ProbComp F.Desc) (sigBound : ℕ → ℕ → ℕ) (forBob ideal : Bool)
    (adversary : MSKEAdversary) : Forger :=
  fun n pkSelf => do
    let d ← ProbOracleComp.sample (setupComp n)
    let keysOther ← ProbOracleComp.sample (S.keyGen n)
    let ctx : MSKEForgeCtx F := ⟨n, d, pkSelf, keysOther.1, keysOther.2⟩
    let out ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (mskeForgeHandler F S sigBound forBob ideal ctx))
      (adversary n [])).run {}
    return (out.2.forgeMsg, out.2.forgeSig)

/-! ### Uniform strict oracle-PPT certificate (`isOraclePPT_mskeToEUFCMA`) -/

private theorem isOraclePPTOn_mskeForgeInit (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ) (forBob : Bool) (st : Fin 2)
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      (encProd encUnary encUnary) encUnary) :
    IsOraclePPTOn (encProd (encMSKEForgeCtx F) encMSKEForgeState)
      (encProd encBits encMSKEForgeState)
      (fun ⟨ctx, fs⟩ => mskeForgeInit F S sigBound forBob st ctx fs) := by
  have _ := decSignedShareMsg.computableInPolyTime
  have _ := F.computableInPolyTime_smul
  have _ := F.computableInPolyTime_encode_generator ComputableInPolyTime.id'
  have _ := F.isPPTOn_sampleExp (ComputableInPolyTime.fst encUnary F.encDesc)
    (ComputableInPolyTime.snd encUnary F.encDesc)
  have _ := S.sign_ppt
  have _ := hsigBound
  have _ := ComputableInPolyTime.encoding_comp (input := encNat) ComputableInPolyTime.id'
  have _ := ComputableInPolyTime.encoding_comp (input := encSignedShareMsg) ComputableInPolyTime.id'
  have _ := ComputableInPolyTime.encoding_comp (input := encMSKEAuthPayload)
    ComputableInPolyTime.id'
  cases forBob <;> fin_cases st <;>
    realize_ppt [mskeForgeInit, mskeInitBlocked, mskeInitTag, mskeBindInit,
      MSKEState.stageState, MSKEState.setStageState]

private theorem isOraclePPTOn_mskeForgeRespond (F : PrimeOrderGroupFamily)
    (S : WordSignatureScheme) (sigBound : ℕ → ℕ → ℕ) (forBob : Bool) (st : Fin 2)
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      (encProd encUnary encUnary) encUnary) :
    IsOraclePPTOn (encProd (encMSKEForgeCtx F) (encProd encBits encMSKEForgeState))
      (encProd encBits encMSKEForgeState)
      (fun ⟨ctx, req, fs⟩ => mskeForgeRespond F S sigBound forBob st ctx req fs) := by
  have _ := decSignedShareMsg.computableInPolyTime
  have _ := F.computableInPolyTime_smul
  have _ := F.computableInPolyTime_encode_generator ComputableInPolyTime.id'
  have _ := F.isPPTOn_sampleExp (ComputableInPolyTime.fst encUnary F.encDesc)
    (ComputableInPolyTime.snd encUnary F.encDesc)
  have _ := S.sign_ppt
  have _ := S.verify_polyTime
  have _ := hsigBound
  have _ := ComputableInPolyTime.encoding_comp (input := encRespondReply)
    ComputableInPolyTime.id'
  have _ := ComputableInPolyTime.encoding_comp (input := encSignedShareMsg) ComputableInPolyTime.id'
  have _ := ComputableInPolyTime.encoding_comp (input := encMSKEAuthPayload)
    ComputableInPolyTime.id'
  cases forBob <;> fin_cases st <;>
    realize_ppt [mskeForgeRespond, mskeRespBlocked, mskeInitTag, mskeRespTag,
      mskeBindRespA, mskeBindRespB, mskeForgeCondA,
      MSKEState.stageState, MSKEState.setStageState]

private theorem isOraclePPTOn_mskeForgeFinish (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (forBob : Bool) (st : Fin 2) :
    IsOraclePPTOn (encProd (encMSKEForgeCtx F) (encProd encBits encMSKEForgeState))
      (encProd encBits encMSKEForgeState)
      (fun ⟨ctx, req, fs⟩ => mskeForgeFinish F S forBob st ctx req fs) := by
  have _ := decSignedShareMsg.computableInPolyTime
  have _ := F.computableInPolyTime_smul
  have _ := S.verify_polyTime
  have _ := Decoder.nat.computableInPolyTime
  have _ := ComputableInPolyTime.encoding_comp (input := encBool) ComputableInPolyTime.id'
  have _ := ComputableInPolyTime.encoding_comp (input := encSignedShareMsg) ComputableInPolyTime.id'
  have _ := ComputableInPolyTime.encoding_comp (input := encMSKEAuthPayload)
    ComputableInPolyTime.id'
  cases forBob <;> fin_cases st <;>
    realize_ppt [mskeForgeFinish, mskeFinBlocked, mskeRespTag, mskeBindFinB, mskeForgeCondB,
      MSKEState.stageState, MSKEState.setStageState]

private theorem isOraclePPTOn_mskeForgeHandler (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ) (forBob ideal : Bool)
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      (encProd encUnary encUnary) encUnary) :
    IsOraclePPTOn
      (encHandlerCall (encMSKEForgeCtx F) (encFinEnum MSKEOp) encMSKEForgeState)
      (encProd encBits encMSKEForgeState)
      (fun ⟨ctx, q, fs⟩ => mskeForgeHandler F S sigBound forBob ideal ctx q fs) := by
  have _ := isOraclePPTOn_mskeForgeInit F S sigBound forBob 0 hsigBound
  have _ := isOraclePPTOn_mskeForgeInit F S sigBound forBob 1 hsigBound
  have _ := isOraclePPTOn_mskeForgeRespond F S sigBound forBob 0 hsigBound
  have _ := isOraclePPTOn_mskeForgeRespond F S sigBound forBob 1 hsigBound
  have _ := isOraclePPTOn_mskeForgeFinish F S forBob 0
  have _ := isOraclePPTOn_mskeForgeFinish F S forBob 1
  have _ := decMSKEStageQuery.computableInPolyTime
  have _ := decRole.computableInPolyTime
  have _ := F.computableInPolyTime_smul
  have _ := F.computableInPolyTime_encode_generator ComputableInPolyTime.id'
  have _ := F.isPPTOn_sampleExp (ComputableInPolyTime.fst encUnary F.encDesc)
    (ComputableInPolyTime.snd encUnary F.encDesc)
  have _ : ∀ o : MSKEOp, ComputableInPolyTime (· == o) (encFinEnum MSKEOp) encBool :=
    fun _ => ComputableInPolyTime.of_finite _
  have _ : ComputableInPolyTime (· == Role.left) encRole encBool :=
    ComputableInPolyTime.of_finite _
  have _ := ComputableInPolyTime.encoding_comp (input := encSilentOption encBits)
    ComputableInPolyTime.id'
  have _ := ComputableInPolyTime.encoding_comp (input := encAKEPublic F.Desc F.encDesc)
    ComputableInPolyTime.id'
  cases forBob <;> cases ideal <;> realize_ppt [mskeForgeHandler, mskeForgeOracleHandler]

private theorem mskeForge_progress_setStage {fs : MSKEForgeState} {st : Fin 2}
    {ss : MSKEStageState}
    (h : ((fs.st.stageState st).aInit = false ∧ ss.aInit = true ∧
            ss.bFin = (fs.st.stageState st).bFin ∧ ss.aFin = (fs.st.stageState st).aFin) ∨
          ((fs.st.stageState st).bFin = false ∧ ss.bFin = true ∧
            ss.aInit = (fs.st.stageState st).aInit ∧ ss.aFin = (fs.st.stageState st).aFin) ∨
          ((fs.st.stageState st).aFin = false ∧ ss.aFin = true ∧
            ss.aInit = (fs.st.stageState st).aInit ∧ ss.bFin = (fs.st.stageState st).bFin)) :
    (mskeStateProgress fs.st + fs.forged.toNat ≤
        mskeStateProgress (fs.st.setStageState st ss) + fs.forged.toNat ∧
        (encMSKEForgeState { fs with st := fs.st.setStageState st ss }).length ≤
          (encMSKEForgeState fs).length) ∨
      mskeStateProgress fs.st + fs.forged.toNat <
        mskeStateProgress (fs.st.setStageState st ss) + fs.forged.toNat :=
  Or.inr (Nat.add_lt_add_right (mskeStateProgress_lt_setStageState fs.st st h) _)

private theorem mskeForgeInit_progress {F : PrimeOrderGroupFamily} {S : WordSignatureScheme}
    {sigBound : ℕ → ℕ → ℕ} {forBob : Bool} (st : Fin 2) (ctx : MSKEForgeCtx F) (fs : MSKEForgeState)
    (res : List Bool × MSKEForgeState)
    (hres : res ∈ OracleComp.support (mskeForgeInit F S sigBound forBob st ctx fs)) :
    (mskeStateProgress fs.st + fs.forged.toNat ≤ mskeStateProgress res.2.st + res.2.forged.toNat ∧
        (encMSKEForgeState res.2).length ≤ (encMSKEForgeState fs).length) ∨
      mskeStateProgress fs.st + fs.forged.toNat <
        mskeStateProgress res.2.st + res.2.forged.toNat := by
  dsimp only [mskeForgeInit] at hres
  by_cases hblk : mskeInitBlocked fs.st st = true
  · rw [ite_eq_left hblk] at hres
    supp_cases hres
    exact Or.inl ⟨le_rfl, le_rfl⟩
  · rw [ite_eq_right hblk] at hres
    rcases OracleComp.mem_supportWith_bind_iff.mp hres with ⟨_, _, hres⟩
    rcases OracleComp.mem_supportWith_bind_iff.mp hres with ⟨_, _, hret⟩
    supp_cases hret
    have ha : (fs.st.stageState st).aInit = false := by
      cases h : (fs.st.stageState st).aInit <;> simp_all [mskeInitBlocked]
    exact mskeForge_progress_setStage (Or.inl ⟨ha, rfl, rfl, rfl⟩)

private theorem mskeForgeRespond_progress {F : PrimeOrderGroupFamily} {S : WordSignatureScheme}
    {sigBound : ℕ → ℕ → ℕ} {forBob : Bool} (st : Fin 2) (ctx : MSKEForgeCtx F) (req : List Bool)
    (fs : MSKEForgeState) (hnf : fs.forged = false) (res : List Bool × MSKEForgeState)
    (hres : res ∈ OracleComp.support (mskeForgeRespond F S sigBound forBob st ctx req fs)) :
    (mskeStateProgress fs.st + fs.forged.toNat ≤ mskeStateProgress res.2.st + res.2.forged.toNat ∧
        (encMSKEForgeState res.2).length ≤ (encMSKEForgeState fs).length) ∨
      mskeStateProgress fs.st + fs.forged.toNat <
        mskeStateProgress res.2.st + res.2.forged.toNat := by
  dsimp only [mskeForgeRespond] at hres
  by_cases hblk : mskeRespBlocked fs.st st = true
  · rw [ite_eq_left hblk] at hres
    supp_cases hres
    exact Or.inl ⟨le_rfl, le_rfl⟩
  · rw [ite_eq_right hblk] at hres
    set w := decSignedShareMsg.decode req
    set pkA := if forBob then ctx.pkOther else ctx.pkSelf
    set pkB := if forBob then ctx.pkSelf else ctx.pkOther
    set payA := encMSKEAuthPayload ⟨mskeInitTag st, pkA, pkB, mskeBindRespA fs.st st, w.share, []⟩
    by_cases hv : (encSignedShareMsg w == req && S.verify pkA payA w.sig) = true
    · rw [ite_eq_left hv] at hres
      by_cases hfg : mskeForgeCondA fs.st st w.share = true
      · rw [ite_eq_left hfg] at hres
        cases forBob <;> simp only [Bool.false_eq_true, ↓reduceIte] at hres <;> supp_cases hres
        · exact Or.inr (by simp [hnf])
        · exact Or.inl ⟨le_rfl, le_rfl⟩
      · rw [ite_eq_right hfg] at hres
        rcases OracleComp.mem_supportWith_bind_iff.mp hres with ⟨_, _, hres⟩
        rcases OracleComp.mem_supportWith_bind_iff.mp hres with ⟨_, _, hret⟩
        supp_cases hret
        have hb : (fs.st.stageState st).bFin = false := by
          cases h : (fs.st.stageState st).bFin <;> simp_all [mskeRespBlocked]
        exact mskeForge_progress_setStage (Or.inr (Or.inl ⟨hb, rfl, rfl, rfl⟩))
    · rw [ite_eq_right hv] at hres
      supp_cases hres
      exact Or.inl ⟨le_rfl, le_rfl⟩

private theorem mskeForgeFinish_progress {F : PrimeOrderGroupFamily} {S : WordSignatureScheme}
    {forBob : Bool} (st : Fin 2) (ctx : MSKEForgeCtx F) (req : List Bool) (fs : MSKEForgeState)
    (hnf : fs.forged = false) (res : List Bool × MSKEForgeState)
    (hres : res ∈ OracleComp.support (mskeForgeFinish F S forBob st ctx req fs)) :
    (mskeStateProgress fs.st + fs.forged.toNat ≤ mskeStateProgress res.2.st + res.2.forged.toNat ∧
        (encMSKEForgeState res.2).length ≤ (encMSKEForgeState fs).length) ∨
      mskeStateProgress fs.st + fs.forged.toNat <
        mskeStateProgress res.2.st + res.2.forged.toNat := by
  dsimp only [mskeForgeFinish] at hres
  by_cases hblk : mskeFinBlocked fs.st st = true
  · rw [ite_eq_left hblk] at hres
    supp_cases hres
    exact Or.inl ⟨le_rfl, le_rfl⟩
  · rw [ite_eq_right hblk] at hres
    set w1 := decSignedShareMsg.decode (fs.st.stageState st).aSent
    set w2 := decSignedShareMsg.decode req
    set pkA := if forBob then ctx.pkOther else ctx.pkSelf
    set pkB := if forBob then ctx.pkSelf else ctx.pkOther
    set payB :=
      encMSKEAuthPayload ⟨mskeRespTag st, pkA, pkB, mskeBindFinB fs.st st, w1.share, w2.share⟩
    by_cases hv : (encSignedShareMsg w2 == req && S.verify pkB payB w2.sig) = true
    · rw [ite_eq_left hv] at hres
      by_cases hfg : (forBob && mskeForgeCondB fs.st st w1.share w2.share) = true
      · rw [ite_eq_left hfg] at hres
        supp_cases hres
        exact Or.inr (by simp [hnf])
      · rw [ite_eq_right hfg] at hres
        supp_cases hres
        have ha : (fs.st.stageState st).aFin = false := by
          cases h : (fs.st.stageState st).aFin <;> simp_all [mskeFinBlocked]
        exact mskeForge_progress_setStage (Or.inr (Or.inr ⟨ha, rfl, rfl, rfl⟩))
    · rw [ite_eq_right hv] at hres
      supp_cases hres
      exact Or.inl ⟨le_rfl, le_rfl⟩

/-- `mskeToEUFCMA` is uniform strict oracle-PPT whenever `setupComp`, `sigBound`, and `adversary`
are. -/
theorem isOraclePPT_mskeToEUFCMA (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (setupComp : ℕ → ProbComp F.Desc) (sigBound : ℕ → ℕ → ℕ) (forBob ideal : Bool)
    (adversary : MSKEAdversary)
    (hsetup : IsPPTOn encUnary F.encDesc setupComp)
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hadv : IsOraclePPT encBool adversary) :
    IsOraclePPT (encProd encBits encBits)
      (mskeToEUFCMA F S setupComp sigBound forBob ideal adversary) := by
  have hrun : IsOraclePPTOn (encMSKEForgeCtx F) (encProd encBool encMSKEForgeState)
      (fun ctx => (OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (mskeForgeHandler F S sigBound forBob ideal ctx))
        (adversary ctx.n [])).run {}) := by
    refine isOraclePPTOn_run_interpret_open_of_bounded_progress
      (input := encMSKEForgeCtx F) (operationEncoding := encFinEnum MSKEOp)
      (stateEncoding := encMSKEForgeState) (prepare := fun ctx => (ctx.n, []))
      (initial := fun _ => {}) (fun fs => mskeStateProgress fs.st + fs.forged.toNat) 7
      hadv.on (by fun_prop) (isOraclePPTOn_mskeForgeHandler F S sigBound forBob ideal hsigBound)
      (by fun_prop)
      (fun fs => Nat.add_le_add (mskeStateProgress_le fs.st)
        (show fs.forged.toNat ≤ 1 by cases fs.forged <;> decide))
      fun ctx ⟨op, req⟩ fs res hres => ?_
    dsimp only [mskeForgeHandler] at hres
    by_cases hstop : (fs.aborted || fs.forged) = true
    · rw [ite_eq_left hstop] at hres
      supp_cases hres
      exact Or.inl ⟨le_rfl, le_rfl⟩
    · rw [ite_eq_right hstop] at hres
      have hnf : fs.forged = false := by cases h : fs.forged <;> simp_all
      cases op <;>
        simp only [reduceCtorEq, beq_self_eq_true, beq_iff_eq, ↓reduceIte] at hres
      · supp_cases hres
        exact Or.inl ⟨le_rfl, le_rfl⟩
      · exact mskeForgeInit_progress 0 ctx fs res hres
      · exact mskeForgeRespond_progress 0 ctx req fs hnf res hres
      · exact mskeForgeFinish_progress 0 ctx req fs hnf res hres
      · exact mskeForgeInit_progress 1 ctx fs res hres
      · exact mskeForgeRespond_progress 1 ctx req fs hnf res hres
      · exact mskeForgeFinish_progress 1 ctx req fs hnf res hres
      · dsimp only [mskeForgeOracleHandler] at hres
        simp only [beq_self_eq_true, ↓reduceIte] at hres
        split_ifs at hres <;> supp_cases hres
        · exact Or.inl ⟨by simp, by
            simp only [length_encMSKEForgeState_eq, MSKEState.length_enc_markRevealed, le_rfl]⟩
        · exact Or.inl ⟨le_rfl, le_rfl⟩
      · dsimp only [mskeForgeOracleHandler] at hres
        simp only [reduceCtorEq, beq_self_eq_true, beq_iff_eq, ↓reduceIte] at hres
        split_ifs at hres <;> supp_cases hres <;>
          exact Or.inl ⟨le_rfl, by
            simp only [length_encMSKEForgeState_eq, MSKEState.length_enc, le_rfl]⟩
      · dsimp only [mskeForgeOracleHandler] at hres
        simp only [reduceCtorEq, beq_iff_eq, ↓reduceIte] at hres
        split_ifs at hres
        · supp_cases hres
          exact Or.inl ⟨le_rfl, le_rfl⟩
        · rcases OracleComp.mem_supportWith_bind_iff.mp hres with ⟨_, _, hret⟩
          supp_cases hret
          exact Or.inl ⟨le_rfl, by
            simp only [length_encMSKEForgeState_eq, MSKEState.length_enc, le_rfl]⟩
        · supp_cases hres
          exact Or.inl ⟨le_rfl, by
            simp only [length_encMSKEForgeState_eq, MSKEState.length_enc, le_rfl]⟩
        · supp_cases hres
          exact Or.inl ⟨le_rfl, le_rfl⟩
  have hfull : IsOraclePPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p : ℕ × List Bool =>
        mskeToEUFCMA F S setupComp sigBound forBob ideal adversary p.1 p.2) := by
    have _ := hsetup
    have _ := S.keyGen_ppt
    have _ := hrun
    realize_ppt [mskeToEUFCMA]
  exact hfull.isOraclePPT

end Cslib.Crypto.Protocols.AKE
