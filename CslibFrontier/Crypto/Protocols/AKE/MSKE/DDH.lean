/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AKE.MSKE.Forge
import CslibFrontier.Computability.Probabilistic.Oracle.BoundedProgress
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Certified 2-stage DDH simulation handler for two-stage signed Diffie–Hellman (`MSKE`)

Constructs the stage-indexed DDH simulation handler `mskeDDHHandler F S ctx` together with its
uniform strict PPT execution certificate `isPPTOn_mskeDDHRun`.

The simulator embeds the DDH challenge `(u, v, w)` into `stage` (`0` or `1`), answers
post-acceptance `corrupt` queries honestly using real long-term signing keys `(pkA, skA)` and
`(pkB, skB)`, executes the complementary stage honestly so cross-stage `revealStage` queries are
answered honestly, and aborts only on events that either falsify `mskeFreshBool` for `stage` or
constitute a signature forgery.
-/

public section

namespace Cslib.Crypto.Protocols.AKE

open Cslib Cslib.Crypto Cslib.Crypto.AKE Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Context, state, and stage-parameterized oracle handlers (`mskeDDHHandler`) -/

/-- Context for the stage-indexed DDH distinguisher `mskeToDDH`. -/
structure MSKEDDHSimCtx (F : PrimeOrderGroupFamily) where
  /-- Unary security parameter `n`. -/
  n : ℕ
  /-- Public group parameters `d`. -/
  d : F.Desc
  /-- Target stage (`0` or `1`) holding the DDH challenge `(u, v, w)`. -/
  stage : Fin 2
  /-- Alice's long-term public key. -/
  pkA : List Bool
  /-- Alice's long-term secret key (real, enabling honest post-acceptance `corrupt`). -/
  skA : List Bool
  /-- Bob's long-term public key. -/
  pkB : List Bool
  /-- Bob's long-term secret key (real, enabling honest post-acceptance `corrupt`). -/
  skB : List Bool
  /-- Encoded DDH challenge element `u`. -/
  uWord : List Bool
  /-- Encoded DDH challenge element `v`. -/
  vWord : List Bool
  /-- Encoded DDH challenge element `w`. -/
  wWord : List Bool

/-- Framing encoding of `MSKEDDHSimCtx F`. -/
enc_structure encMSKEDDHSimCtx (F : PrimeOrderGroupFamily) : MSKEDDHSimCtx F where
  n : encUnary, d : F.encDesc, stage : encFin2, pkA : encBits, skA : encBits,
  pkB : encBits, skB : encBits, uWord : encBits, vWord : encBits, wWord : encBits

/-- State carried by `mskeDDHHandler`. -/
@[ext]
structure MSKEDDHSimState where
  /-- Underlying `MSKEState`. -/
  st : MSKEState := {}
  /-- Whether the simulator aborted (off-target reveal, pre-accept corruption, or forgery). -/
  aborted : Bool := false
  deriving DecidableEq, Repr

/-- Framing encoding of `MSKEDDHSimState`. -/
enc_structure encMSKEDDHSimState : MSKEDDHSimState where
  st : encMSKEState, aborted : encBool

/-- Stage-parameterized initiator handler for `mskeDDHHandler`. -/
@[expose] noncomputable def mskeDDHInit (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (st : Fin 2) (ctx : MSKEDDHSimCtx F) (ds : MSKEDDHSimState) :
    ProbComp (List Bool × MSKEDDHSimState) :=
  if mskeInitBlocked ds.st st then pure ([], ds)
  else if ctx.stage == st then do
    let payload := encMSKEAuthPayload ⟨mskeInitTag st, ctx.pkA, ctx.pkB,
      mskeBindInit ds.st st, ctx.uWord, []⟩
    let sig ← S.sign ctx.skA payload
    let msg := encSignedShareMsg ⟨ctx.uWord, sig⟩
    pure (msg, { ds with st := (ds.st.setStageState st
      { ds.st.stageState st with aInit := true, aSent := msg }) })
  else do
    let x ← F.sampleExp ctx.n ctx.d
    let shX := F.smul (ctx.d, x, F.encode ctx.d (F.generator ctx.d))
    let payload := encMSKEAuthPayload ⟨mskeInitTag st, ctx.pkA, ctx.pkB,
      mskeBindInit ds.st st, shX, []⟩
    let sig ← S.sign ctx.skA payload
    let msg := encSignedShareMsg ⟨shX, sig⟩
    pure (msg, { ds with st := (ds.st.setStageState st
      { ds.st.stageState st with aInit := true, aEph := encNat x, aSent := msg }) })

/-- Stage-parameterized responder handler for `mskeDDHHandler`. -/
@[expose] noncomputable def mskeDDHRespond (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (st : Fin 2) (ctx : MSKEDDHSimCtx F) (req : List Bool) (ds : MSKEDDHSimState) :
    ProbComp (List Bool × MSKEDDHSimState) :=
  if mskeRespBlocked ds.st st then pure (encRespondReply ⟨[], false⟩, ds)
  else
    let w := decSignedShareMsg.decode req
    let payloadA := encMSKEAuthPayload ⟨mskeInitTag st, ctx.pkA, ctx.pkB,
      mskeBindRespA ds.st st, w.share, []⟩
    if encSignedShareMsg w == req && S.verify ctx.pkA payloadA w.sig then
      if mskeForgeCondA ds.st st w.share then pure (encRespondReply ⟨[], false⟩, ds)
      else if ctx.stage == st then
        if ds.st.corruptA || ds.st.corruptB then pure ([], { ds with aborted := true })
        else do
          let payloadB := encMSKEAuthPayload ⟨mskeRespTag st, ctx.pkA, ctx.pkB,
            mskeBindRespB ds.st st, ctx.uWord, ctx.vWord⟩
          let sig ← S.sign ctx.skB payloadB
          let msg := encSignedShareMsg ⟨ctx.vWord, sig⟩
          pure (encRespondReply ⟨msg, true⟩, { ds with st := (ds.st.setStageState st
            { ds.st.stageState st with
              bFin := true, bRecv := req, bSent := msg,
              bKey := ctx.wWord, bCorruptAtAccept := false }) })
      else do
        let y ← F.sampleExp ctx.n ctx.d
        let shY := F.smul (ctx.d, y, F.encode ctx.d (F.generator ctx.d))
        let payloadB := encMSKEAuthPayload ⟨mskeRespTag st, ctx.pkA, ctx.pkB,
          mskeBindRespB ds.st st, w.share, shY⟩
        let sig ← S.sign ctx.skB payloadB
        let msg := encSignedShareMsg ⟨shY, sig⟩
        pure (encRespondReply ⟨msg, true⟩, { ds with st := (ds.st.setStageState st
          { ds.st.stageState st with
            bFin := true, bRecv := req, bSent := msg,
            bKey := F.smul (ctx.d, y, w.share),
            bCorruptAtAccept := ds.st.corruptA || ds.st.corruptB }) })
    else pure (encRespondReply ⟨[], false⟩, ds)

/-- Stage-parameterized initiator-finish handler for `mskeDDHHandler`. -/
@[expose] noncomputable def mskeDDHFinish (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (st : Fin 2) (ctx : MSKEDDHSimCtx F) (req : List Bool) (ds : MSKEDDHSimState) :
    ProbComp (List Bool × MSKEDDHSimState) :=
  if mskeFinBlocked ds.st st then pure (encBool false, ds)
  else
    let w1 := decSignedShareMsg.decode (ds.st.stageState st).aSent
    let w2 := decSignedShareMsg.decode req
    let payloadB := encMSKEAuthPayload ⟨mskeRespTag st, ctx.pkA, ctx.pkB,
      mskeBindFinB ds.st st, w1.share, w2.share⟩
    if encSignedShareMsg w2 == req && S.verify ctx.pkB payloadB w2.sig then
      if mskeForgeCondB ds.st st w1.share w2.share then pure (encBool false, ds)
      else
        let key := if ctx.stage == st then ctx.wWord
          else F.smul (ctx.d, ofBits (ds.st.stageState st).aEph, w2.share)
        pure (encBool true, { ds with st := (ds.st.setStageState st
          { ds.st.stageState st with
            aFin := true, aRecv := req, aKey := key,
            aCorruptAtAccept := ds.st.corruptA || ds.st.corruptB }) })
    else pure (encBool false, ds)

/-- Oracle sub-handler for `mskeDDHHandler` (`revealStage`, `corrupt`, `testStage`). -/
@[expose] noncomputable def mskeDDHOracleHandler (F : PrimeOrderGroupFamily)
    (ctx : MSKEDDHSimCtx F) (q : MSKEOp × List Bool) (ds : MSKEDDHSimState) :
    ProbComp (List Bool × MSKEDDHSimState) :=
  if q.1 == .revealStage then
    let sq := decMSKEStageQuery.decode q.2
    if (ds.st.stageState sq.stage).finOf sq.role then
      if ctx.stage == sq.stage then pure ([], { ds with aborted := true })
      else pure ((ds.st.stageState sq.stage).keyOf sq.role,
        { ds with st :=
          ds.st.setStageState sq.stage ((ds.st.stageState sq.stage).markRevealed sq.role) })
    else pure ([], ds)
  else if q.1 == .corrupt then
    if decRole.decode q.2 == .left then
      pure (ctx.skA, { ds with st := { ds.st with corruptA := true } })
    else
      pure (ctx.skB, { ds with st := { ds.st with corruptB := true } })
  else
    if ds.st.tested then pure ([], ds)
    else
      let sq := decMSKEStageQuery.decode q.2
      let ss := ds.st.stageState sq.stage
      if ss.finOf sq.role then
        let corruptAtAcc := if sq.role == .left then ss.aCorruptAtAccept else ss.bCorruptAtAccept
        if sq.stage != ctx.stage || corruptAtAcc then pure ([], { ds with aborted := true })
        else pure (encSilentOption encBits (some ctx.wWord),
          { ds with st := { ds.st with
            tested := true, testRole := sq.role, testStage := sq.stage } })
      else pure ([], ds)

/-- Probabilistic polynomial-time oracle handler for `mskeToDDH`: embeds `(u, v, w)` into
`ctx.stage`, executes the other stage and all `corrupt` queries honestly with real keys, and aborts
only on events that falsify `mskeFreshBool` for `ctx.stage` or constitute a signature forgery. -/
@[expose] noncomputable def mskeDDHHandler (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (ctx : MSKEDDHSimCtx F) (q : MSKEOp × List Bool) (ds : MSKEDDHSimState) :
    ProbComp (List Bool × MSKEDDHSimState) :=
  if ds.aborted then pure ([], ds)
  else if q.1 == .getParams then pure (encAKEPublic F.Desc F.encDesc ⟨ctx.d, ctx.pkA, ctx.pkB⟩, ds)
  else if q.1 == .sendStage0Init then mskeDDHInit F S 0 ctx ds
  else if q.1 == .sendStage0Respond then mskeDDHRespond F S 0 ctx q.2 ds
  else if q.1 == .sendStage0Finish then mskeDDHFinish F S 0 ctx q.2 ds
  else if q.1 == .sendStage1Init then mskeDDHInit F S 1 ctx ds
  else if q.1 == .sendStage1Respond then mskeDDHRespond F S 1 ctx q.2 ds
  else if q.1 == .sendStage1Finish then mskeDDHFinish F S 1 ctx q.2 ds
  else mskeDDHOracleHandler F ctx q ds

/-! ### Uniform strict PPT certificate (`isPPTOn_mskeDDHRun`) -/

private theorem length_encMSKEDDHSimState_eq (ds : MSKEDDHSimState) :
    (encMSKEDDHSimState ds).length = 2 * (encMSKEState ds.st).length + 2 := by
  have hb : ∀ b : Bool, (encBool b).length = 1 := fun b => by cases b <;> rfl
  simp only [encMSKEDDHSimState_apply, length_encProd, hb]

private theorem isPPTOn_mskeDDHStageOps (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (st : Fin 2) :
    IsPPTOn (encProd (encMSKEDDHSimCtx F) encMSKEDDHSimState)
      (encProd encBits encMSKEDDHSimState) (fun ⟨ctx, ds⟩ => mskeDDHInit F S st ctx ds) ∧
    IsPPTOn (encProd (encMSKEDDHSimCtx F) (encProd encBits encMSKEDDHSimState))
      (encProd encBits encMSKEDDHSimState)
      (fun ⟨ctx, req, ds⟩ => mskeDDHRespond F S st ctx req ds) ∧
    IsPPTOn (encProd (encMSKEDDHSimCtx F) (encProd encBits encMSKEDDHSimState))
      (encProd encBits encMSKEDDHSimState)
      (fun ⟨ctx, req, ds⟩ => mskeDDHFinish F S st ctx req ds) := by
  have _ := decSignedShareMsg.computableInPolyTime
  have _ := F.computableInPolyTime_smul
  have _ := F.computableInPolyTime_encode_generator ComputableInPolyTime.id'
  have _ := F.isPPTOn_sampleExp (ComputableInPolyTime.fst encUnary F.encDesc)
    (ComputableInPolyTime.snd encUnary F.encDesc)
  have _ := S.sign_ppt
  have _ := S.verify_polyTime
  have _ := Decoder.nat.computableInPolyTime
  have _ : ComputableInPolyTime (fun k : Fin 2 => k == st) encFin2 encBool :=
    ComputableInPolyTime.of_finite _
  have _ := ComputableInPolyTime.encoding_comp (input := encNat) ComputableInPolyTime.id'
  have _ := ComputableInPolyTime.encoding_comp (input := encBool) ComputableInPolyTime.id'
  have _ := ComputableInPolyTime.encoding_comp (input := encSignedShareMsg) ComputableInPolyTime.id'
  have _ := ComputableInPolyTime.encoding_comp (input := encMSKEAuthPayload)
    ComputableInPolyTime.id'
  have _ := ComputableInPolyTime.encoding_comp (input := encRespondReply)
    ComputableInPolyTime.id'
  refine ⟨?_, ?_, ?_⟩
  · fin_cases st <;>
      realize_ppt [mskeDDHInit, mskeInitBlocked, mskeInitTag, mskeBindInit,
        MSKEState.stageState, MSKEState.setStageState]
  · fin_cases st <;>
      realize_ppt [mskeDDHRespond, mskeRespBlocked, mskeInitTag, mskeRespTag,
        mskeBindRespA, mskeBindRespB, mskeForgeCondA,
        MSKEState.stageState, MSKEState.setStageState]
  · fin_cases st <;>
      realize_ppt [mskeDDHFinish, mskeFinBlocked, mskeRespTag, mskeBindFinB, mskeForgeCondB,
        MSKEState.stageState, MSKEState.setStageState]

private theorem isPPTOn_mskeDDHHandler (F : PrimeOrderGroupFamily) (S : WordSignatureScheme) :
    IsPPTOn (encHandlerCall (encMSKEDDHSimCtx F) (encFinEnum MSKEOp) encMSKEDDHSimState)
      (encProd encBits encMSKEDDHSimState)
      (fun ⟨ctx, q, ds⟩ => mskeDDHHandler F S ctx q ds) := by
  obtain ⟨_, _, _⟩ := isPPTOn_mskeDDHStageOps F S 0
  obtain ⟨_, _, _⟩ := isPPTOn_mskeDDHStageOps F S 1
  have _ := ComputableInPolyTime.encoding_comp (input := encAKEPublic F.Desc F.encDesc)
    ComputableInPolyTime.id'
  have _ := decMSKEStageQuery.computableInPolyTime
  have _ := decRole.computableInPolyTime
  have _ : ∀ o : MSKEOp, ComputableInPolyTime (· == o) (encFinEnum MSKEOp) encBool :=
    fun _ => ComputableInPolyTime.of_finite _
  have _ : ComputableInPolyTime (· == Role.left) encRole encBool :=
    ComputableInPolyTime.of_finite _
  have _ : ComputableInPolyTime (fun p : Fin 2 × Fin 2 => p.1 == p.2)
      (encProd encFin2 encFin2) encBool := ComputableInPolyTime.of_finite _
  have _ : ComputableInPolyTime (fun p : Fin 2 × Fin 2 => p.1 != p.2)
      (encProd encFin2 encFin2) encBool := ComputableInPolyTime.of_finite _
  have _ := ComputableInPolyTime.encoding_comp (input := encSilentOption encBits)
    ComputableInPolyTime.id'
  realize_ppt [mskeDDHHandler, mskeDDHOracleHandler]

private theorem mskeDDHInit_progress {F : PrimeOrderGroupFamily} {S : WordSignatureScheme}
    (st : Fin 2) (ctx : MSKEDDHSimCtx F) (ds : MSKEDDHSimState)
    (res : List Bool × MSKEDDHSimState)
    (hres : res ∈ (ProbComp.eval (mskeDDHInit F S st ctx ds)).support) :
    (mskeStateProgress ds.st + ds.aborted.toNat ≤
        mskeStateProgress res.2.st + res.2.aborted.toNat ∧
        (encMSKEDDHSimState res.2).length ≤ (encMSKEDDHSimState ds).length) ∨
      mskeStateProgress ds.st + ds.aborted.toNat <
        mskeStateProgress res.2.st + res.2.aborted.toNat := by
  dsimp only [mskeDDHInit] at hres
  by_cases hblk : mskeInitBlocked ds.st st = true
  · rw [ite_eq_left hblk] at hres
    supp_cases hres
    exact Or.inl ⟨le_rfl, le_rfl⟩
  · rw [ite_eq_right hblk] at hres
    have ha : (ds.st.stageState st).aInit = false := by
      cases h : (ds.st.stageState st).aInit <;> simp_all [mskeInitBlocked]
    split_ifs at hres <;>
      (supp_cases hres
       refine Or.inr (Nat.add_lt_add_right (mskeStateProgress_lt_setStageState ds.st st ?_) _)
       exact Or.inl ⟨ha, rfl, rfl, rfl⟩)

private theorem mskeDDHRespond_progress {F : PrimeOrderGroupFamily} {S : WordSignatureScheme}
    (st : Fin 2) (ctx : MSKEDDHSimCtx F) (req : List Bool) (ds : MSKEDDHSimState)
    (hnab : ds.aborted = false) (res : List Bool × MSKEDDHSimState)
    (hres : res ∈ (ProbComp.eval (mskeDDHRespond F S st ctx req ds)).support) :
    (mskeStateProgress ds.st + ds.aborted.toNat ≤
        mskeStateProgress res.2.st + res.2.aborted.toNat ∧
        (encMSKEDDHSimState res.2).length ≤ (encMSKEDDHSimState ds).length) ∨
      mskeStateProgress ds.st + ds.aborted.toNat <
        mskeStateProgress res.2.st + res.2.aborted.toNat := by
  dsimp only [mskeDDHRespond] at hres
  split_ifs at hres with hblk
  · supp_cases hres
    exact Or.inl ⟨le_rfl, le_rfl⟩
  · supp_cases hres
    exact Or.inl ⟨le_rfl, le_rfl⟩
  · supp_cases hres
    exact Or.inr (by simp [hnab])
  · supp_cases hres
    have hb : (ds.st.stageState st).bFin = false := by
      cases h : (ds.st.stageState st).bFin <;> simp_all [mskeRespBlocked]
    refine Or.inr (Nat.add_lt_add_right (mskeStateProgress_lt_setStageState ds.st st ?_) _)
    exact Or.inr (.inl ⟨hb, rfl, rfl, rfl⟩)
  · supp_cases hres
    have hb : (ds.st.stageState st).bFin = false := by
      cases h : (ds.st.stageState st).bFin <;> simp_all [mskeRespBlocked]
    refine Or.inr (Nat.add_lt_add_right (mskeStateProgress_lt_setStageState ds.st st ?_) _)
    exact Or.inr (.inl ⟨hb, rfl, rfl, rfl⟩)
  · supp_cases hres
    exact Or.inl ⟨le_rfl, le_rfl⟩

private theorem mskeDDHFinish_progress {F : PrimeOrderGroupFamily} {S : WordSignatureScheme}
    (st : Fin 2) (ctx : MSKEDDHSimCtx F) (req : List Bool) (ds : MSKEDDHSimState)
    (res : List Bool × MSKEDDHSimState)
    (hres : res ∈ (ProbComp.eval (mskeDDHFinish F S st ctx req ds)).support) :
    (mskeStateProgress ds.st + ds.aborted.toNat ≤
        mskeStateProgress res.2.st + res.2.aborted.toNat ∧
        (encMSKEDDHSimState res.2).length ≤ (encMSKEDDHSimState ds).length) ∨
      mskeStateProgress ds.st + ds.aborted.toNat <
        mskeStateProgress res.2.st + res.2.aborted.toNat := by
  dsimp only [mskeDDHFinish] at hres
  by_cases hblk : mskeFinBlocked ds.st st = true
  · rw [ite_eq_left hblk] at hres
    supp_cases hres
    exact Or.inl ⟨le_rfl, le_rfl⟩
  · rw [ite_eq_right hblk] at hres
    by_cases hv : (encSignedShareMsg (decSignedShareMsg.decode req) == req &&
        S.verify ctx.pkB (encMSKEAuthPayload ⟨mskeRespTag st, ctx.pkA, ctx.pkB,
          mskeBindFinB ds.st st, (decSignedShareMsg.decode (ds.st.stageState st).aSent).share,
          (decSignedShareMsg.decode req).share⟩) (decSignedShareMsg.decode req).sig) = true
    · rw [ite_eq_left hv] at hres
      by_cases hfb : mskeForgeCondB ds.st st
          (decSignedShareMsg.decode (ds.st.stageState st).aSent).share
          (decSignedShareMsg.decode req).share = true
      · rw [ite_eq_left hfb] at hres
        supp_cases hres
        exact Or.inl ⟨le_rfl, le_rfl⟩
      · rw [ite_eq_right hfb] at hres
        supp_cases hres
        have hf : (ds.st.stageState st).aFin = false := by
          cases h : (ds.st.stageState st).aFin <;> simp_all [mskeFinBlocked]
        refine Or.inr (Nat.add_lt_add_right (mskeStateProgress_lt_setStageState ds.st st ?_) _)
        exact Or.inr (.inr ⟨hf, rfl, rfl, rfl⟩)
    · rw [ite_eq_right hv] at hres
      supp_cases hres
      exact Or.inl ⟨le_rfl, le_rfl⟩

/-- Probabilistic computation running `adversary ctx.n []` under `mskeDDHHandler F S ctx` from the
empty `MSKEDDHSimState`. -/
@[expose] noncomputable def mskeDDHRun (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (adversary : MSKEAdversary) (ctx : MSKEDDHSimCtx F) :
    ProbComp (Bool × MSKEDDHSimState) :=
  (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (fun q ds => mskeDDHHandler F S ctx q ds))
    (adversary ctx.n [])).run {}

/-- **Uniform strict PPT certificate for the DDH simulator execution**: for any PPT MSKE
adversary, executing `mskeDDHRun F S adversary` is uniform strict PPT from `encMSKEDDHSimCtx F`. -/
theorem isPPTOn_mskeDDHRun (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (adversary : MSKEAdversary) (hadv : IsOraclePPT encBool adversary) :
    IsPPTOn (encMSKEDDHSimCtx F) (encProd encBool encMSKEDDHSimState)
      (mskeDDHRun F S adversary) := by
  refine isPPTOn_run_interpret_of_bounded_progress
    (fun ds : MSKEDDHSimState => mskeStateProgress ds.st + ds.aborted.toNat) 7
    hadv.on (prepare := fun ctx => (ctx.n, [])) (by realize_ppt)
    (isPPTOn_mskeDDHHandler F S) (initial := fun _ => {}) (by realize_ppt)
    (fun ds => by
      have := mskeStateProgress_le ds.st
      cases ds.aborted <;> simp <;> omega)
    fun ctx ⟨op, req⟩ ds res hres => ?_
  dsimp only [mskeDDHHandler] at hres
  by_cases hab : ds.aborted = true
  · rw [ite_eq_left hab] at hres
    supp_cases hres
    exact Or.inl ⟨le_rfl, le_rfl⟩
  · rw [ite_eq_right hab] at hres
    have hnab : ds.aborted = false := Bool.eq_false_iff.mpr hab
    cases op <;> simp only [reduceCtorEq, beq_self_eq_true, beq_iff_eq, ↓reduceIte] at hres
    · supp_cases hres
      exact Or.inl ⟨le_rfl, le_rfl⟩
    · exact mskeDDHInit_progress 0 ctx ds res hres
    · exact mskeDDHRespond_progress 0 ctx req ds hnab res hres
    · exact mskeDDHFinish_progress 0 ctx req ds res hres
    · exact mskeDDHInit_progress 1 ctx ds res hres
    · exact mskeDDHRespond_progress 1 ctx req ds hnab res hres
    · exact mskeDDHFinish_progress 1 ctx req ds res hres
    · dsimp only [mskeDDHOracleHandler] at hres
      simp only [beq_self_eq_true, ↓reduceIte] at hres
      split_ifs at hres <;> supp_cases hres
      · exact Or.inr (by simp [hnab])
      · exact Or.inl ⟨by simp, by
          simp only [length_encMSKEDDHSimState_eq, MSKEState.length_enc_markRevealed, le_rfl]⟩
      · exact Or.inl ⟨le_rfl, le_rfl⟩
    · dsimp only [mskeDDHOracleHandler] at hres
      simp only [reduceCtorEq, beq_self_eq_true, beq_iff_eq, ↓reduceIte] at hres
      split_ifs at hres <;> supp_cases hres <;>
        exact Or.inl ⟨le_rfl, by
          simp only [length_encMSKEDDHSimState_eq, MSKEState.length_enc, le_rfl]⟩
    · dsimp only [mskeDDHOracleHandler] at hres
      simp only [reduceCtorEq, beq_iff_eq, ↓reduceIte] at hres
      split_ifs at hres <;> supp_cases hres <;>
        first
        | exact Or.inl ⟨le_rfl, by
            simp only [length_encMSKEDDHSimState_eq, MSKEState.length_enc, le_rfl]⟩
        | exact Or.inr (by simp [hnab])

end Cslib.Crypto.Protocols.AKE
