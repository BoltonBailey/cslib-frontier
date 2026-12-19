/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.AKE.Session
public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.WordSignature
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.SuppCases

/-!
# Active single-session-pair 2-stage MSKE definitions and protocol

Formalizes the active single-session-pair, fixed 2-stage multi-stage key exchange (`TwoStageMSKE`)
security game (`mskeRealGame`, `mskeIdealGame`, `TwoStageMSKESecure`) and a
concrete 2-stage signed ephemeral Diffie–Hellman protocol (`twoStageSignedDH`) with honest 2-stage
correctness (`twoStageSignedDH_correct`).

Mathematical background context: M. Fischlin and F. Günther, *Multi-Stage Key Exchange and the Case
of Google's QUIC Protocol*, ACM CCS 2014; compare [BonehShoup2023], §21.9, pp. 885–888.

## Model scope

* **Active single-session-pair, fixed 2-stage security game (`mskeRealGame`, `mskeIdealGame`,
  `TwoStageMSKESecure`)**: active experiment with two honest identities (Alice `.left`, Bob
  `.right`) and two sequential stages (`stage : Fin 2`, where stage `1` binds the stage-`0`
  shares). The adversary may actively inject messages in both stages, reveal stage keys
  (`revealStage`), corrupt either or both parties' long-term signing keys at any time (`corrupt`,
  returning the real signing keys), and issue a single `testStage` query on either party and either
  stage. Stage `i` remains fresh when neither party was corrupted before completing stage `i` and
  neither party's stage-`i` key was revealed; post-acceptance corruption of both parties and reveals
  of stage `1 - i` are both permitted.
* **Concrete instantiation (`twoStageSignedDH`)**: two sequential signed ephemeral DH stages over
  `F : PrimeOrderGroupFamily` and `S : WordSignatureScheme`, where Alice's stage-`1` signature binds
  her stage-`0` share `X₀` and Bob's stage-`1` signature binds his stage-`0` share `Y₀`, with raw
  group-element stage keys (without a key-derivation function or random oracle).

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 10.5 (Attack Game 10.6, Definition 10.8, pp. 410–411),
  Section 13.1 (Attack Game 13.1, Definition 13.2, pp. 529–530), and Section 21.9 (pp. 885–888).
-/

public section

namespace Cslib.Crypto.Protocols.AKE

open Cslib Cslib.Crypto Cslib.Crypto.AKE Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Active single-session-pair 2-stage MSKE protocol and game -/

/-- Two-stage authenticated key exchange protocol over a prime-order group family `F`: Stage 0 runs
an initial 2-message handshake, and Stage 1 runs a key-update 2-message handshake bound to the
Stage 0 transcript. -/
structure MSKEProtocol (F : PrimeOrderGroupFamily) where
  /-- Long-term key generator `(pk, sk)` at security parameter `n`. -/
  longTermKeyGen : ℕ → ProbComp (List Bool × List Bool)
  /-- Stage 0 initiator: `(n, d, pkA, pkB, skA) ↦ (ephA0, msg1_0)`. -/
  stage0Init : ℕ → F.Desc → List Bool → List Bool → List Bool → ProbComp (List Bool × List Bool)
  /-- Stage 0 responder: `(n, d, pkA, pkB, skB, msg1_0) ↦ (msg2_0, keyB0, ok)`. -/
  stage0Respond :
    ℕ → F.Desc → List Bool → List Bool → List Bool → List Bool →
      ProbComp (List Bool × List Bool × Bool)
  /-- Stage 0 initiator finish: `(n, d, pkA, pkB, skA, ephA0, msg1_0, msg2_0) ↦ (keyA0, ok)`. -/
  stage0Finish :
    ℕ → F.Desc → List Bool → List Bool → List Bool → List Bool → List Bool → List Bool →
      ProbComp (List Bool × Bool)
  /-- Stage 1 initiator: `(n, d, pkA, pkB, skA, a0Sent, a0Recv) ↦ (ephA1, msg1_1)`. -/
  stage1Init :
    ℕ → F.Desc → List Bool → List Bool → List Bool → List Bool → List Bool →
      ProbComp (List Bool × List Bool)
  /-- Stage 1 responder: `(n, d, pkA, pkB, skB, b0Recv, b0Sent, msg1_1) ↦ (msg2_1, keyB1, ok)`. -/
  stage1Respond :
    ℕ → F.Desc → List Bool → List Bool → List Bool → List Bool → List Bool → List Bool →
      ProbComp (List Bool × List Bool × Bool)
  /-- Stage 1 initiator finish:
  `(n, d, pkA, pkB, skA, a0Sent, a0Recv, ephA1, msg1_1, msg2_1) ↦ (keyA1, ok)`. -/
  stage1Finish :
    ℕ → F.Desc → List Bool → List Bool → List Bool → List Bool → List Bool → List Bool →
      List Bool → List Bool → ProbComp (List Bool × Bool)
  /-- Ideal per-stage key distribution given public group parameters `d`. -/
  idealKey : F.Desc → PMF (List Bool)

/-- Oracle operations in the active single-session-pair 2-stage MSKE experiment. -/
inductive MSKEOp where
  /-- Fetch public parameters `(d, pkA, pkB)`. -/
  | getParams
  /-- Run Alice's Stage 0 initiation. -/
  | sendStage0Init
  /-- Deliver a Stage 0 message to Bob. -/
  | sendStage0Respond
  /-- Deliver a Stage 0 response to Alice. -/
  | sendStage0Finish
  /-- Run Alice's Stage 1 initiation (requires Alice finished Stage 0). -/
  | sendStage1Init
  /-- Deliver a Stage 1 message to Bob (requires Bob finished Stage 0). -/
  | sendStage1Respond
  /-- Deliver a Stage 1 response to Alice (requires Alice initiated Stage 1). -/
  | sendStage1Finish
  /-- Reveal a party's derived key for a stage (`MSKEStageQuery`). -/
  | revealStage
  /-- Corrupt Alice (`.left`) or Bob (`.right`), returning the real long-term secret key. -/
  | corrupt
  /-- Challenge a party's stage key (`MSKEStageQuery`), at most once. -/
  | testStage
  deriving DecidableEq, Repr

instance : FinEnum MSKEOp :=
  FinEnum.ofList [.getParams, .sendStage0Init, .sendStage0Respond, .sendStage0Finish,
    .sendStage1Init, .sendStage1Respond, .sendStage1Finish, .revealStage, .corrupt, .testStage]
    (by rintro (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) <;> decide)

/-- Active single-session-pair 2-stage MSKE adversary type. -/
abbrev MSKEAdversary := ℕ → List Bool → FunctionOracleComp MSKEOp Bool

/-- Single-bit encoding of `Fin 2`. -/
@[expose] def encFin2 : Fin 2 ↪ List Bool :=
  finTwoEquiv.toEmbedding.trans encBool

/-- Total polynomial-time decoder for `encFin2`. -/
@[expose] def decFin2 : Decoder encFin2 :=
  Decoder.bool.mapEquiv finTwoEquiv

/-- Every `Fin 2` value encodes to a single bit under `encFin2`. -/
@[simp, scoped grind =]
theorem length_encFin2 (k : Fin 2) : (encFin2 k).length = 1 := by
  fin_cases k <;> simp [encFin2, finTwoEquiv]

/-- Query payload selecting `(role, stage)` for `revealStage` and `testStage`. -/
@[ext]
structure MSKEStageQuery where
  /-- Target party role. -/
  role : Role
  /-- Target stage (`0` or `1`). -/
  stage : Fin 2
  deriving DecidableEq, Repr

/-- Framing encoding and total decoder for `MSKEStageQuery`. -/
dec_structure encMSKEStageQuery decMSKEStageQuery : MSKEStageQuery where
  role : decRole, stage : decFin2

/-- Per-stage execution state for one stage (`0` or `1`) of the active 2-stage MSKE experiment. -/
@[ext]
structure MSKEStageState where
  /-- Whether Alice initiated this stage. -/
  aInit : Bool := false
  /-- Whether Alice finished this stage. -/
  aFin : Bool := false
  /-- Alice's ephemeral secret state for this stage. -/
  aEph : List Bool := []
  /-- Alice's outgoing wire message for this stage. -/
  aSent : List Bool := []
  /-- Alice's accepted incoming wire message for this stage. -/
  aRecv : List Bool := []
  /-- Alice's derived key for this stage. -/
  aKey : List Bool := []
  /-- Whether either party was corrupted at or before Alice finished this stage. -/
  aCorruptAtAccept : Bool := false
  /-- Whether Bob finished this stage. -/
  bFin : Bool := false
  /-- Bob's accepted incoming wire message for this stage. -/
  bRecv : List Bool := []
  /-- Bob's outgoing wire message for this stage. -/
  bSent : List Bool := []
  /-- Bob's derived key for this stage. -/
  bKey : List Bool := []
  /-- Whether either party was corrupted at or before Bob finished this stage. -/
  bCorruptAtAccept : Bool := false
  /-- Whether Alice's key for this stage was revealed. -/
  revA : Bool := false
  /-- Whether Bob's key for this stage was revealed. -/
  revB : Bool := false
  deriving DecidableEq, Repr

/-- Framing encoding of `MSKEStageState`. -/
enc_structure encMSKEStageState : MSKEStageState where
  aInit : encBool, aFin : encBool, aEph : encBits, aSent : encBits, aRecv : encBits,
  aKey : encBits, aCorruptAtAccept : encBool, bFin : encBool, bRecv : encBits,
  bSent : encBits, bKey : encBits, bCorruptAtAccept : encBool, revA : encBool, revB : encBool

namespace MSKEStageState

/-- Whether `r` finished this stage. -/
@[expose] def finOf (ss : MSKEStageState) (r : Role) : Bool :=
  if r == .left then ss.aFin else ss.bFin

/-- Derived key of `r` in this stage. -/
@[expose] def keyOf (ss : MSKEStageState) (r : Role) : List Bool :=
  if r == .left then ss.aKey else ss.bKey

/-- Mark `r`'s key for this stage as revealed. -/
@[expose] def markRevealed (ss : MSKEStageState) (r : Role) : MSKEStageState :=
  if r == .left then { ss with revA := true } else { ss with revB := true }

/-- Forward-secret freshness check for role `r` on a single stage state. -/
@[expose] def freshBool (ss : MSKEStageState) (r : Role) : Bool :=
  ss.finOf r && (!ss.aFin || !ss.aCorruptAtAccept) && (!ss.bFin || !ss.bCorruptAtAccept) &&
    !ss.revA && !ss.revB

/-- Bit-length of `encMSKEStageState ss`. -/
private theorem length_enc (ss : MSKEStageState) :
    (encMSKEStageState ss).length =
      2 * (ss.aEph.length + ss.aSent.length + ss.aRecv.length + ss.aKey.length +
        ss.bRecv.length + ss.bSent.length + ss.bKey.length) + 26 := by
  enc_len [encMSKEStageState_apply]

/-- `markRevealed` preserves the encoded bit-length of a stage state. -/
private theorem length_enc_markRevealed (ss : MSKEStageState) (r : Role) :
    (encMSKEStageState (ss.markRevealed r)).length = (encMSKEStageState ss).length := by
  cases r <;> simp only [markRevealed, length_enc, beq_self_eq_true,
    show (Role.right == .left) = false from rfl, Bool.false_eq_true, ↓reduceIte]

end MSKEStageState

/-- Fixed-size challenger state for the active single-session-pair 2-stage MSKE experiment. -/
@[ext]
structure MSKEState where
  /-- Stage 0 execution state. -/
  stage0 : MSKEStageState := {}
  /-- Stage 1 execution state. -/
  stage1 : MSKEStageState := {}
  /-- Whether Alice's long-term key was corrupted. -/
  corruptA : Bool := false
  /-- Whether Bob's long-term key was corrupted. -/
  corruptB : Bool := false
  /-- Whether a `testStage` challenge succeeded. -/
  tested : Bool := false
  /-- Tested party role. -/
  testRole : Role := .left
  /-- Tested stage (`0` or `1`). -/
  testStage : Fin 2 := 0
  deriving DecidableEq, Repr

/-- Framing encoding of `MSKEState`. -/
enc_structure encMSKEState : MSKEState where
  stage0 : encMSKEStageState, stage1 : encMSKEStageState, corruptA : encBool, corruptB : encBool,
  tested : encBool, testRole : encRole, testStage : encFin2

namespace MSKEState

/-- Select the per-stage state of `s` at `st : Fin 2`. -/
@[expose] def stageState (s : MSKEState) (st : Fin 2) : MSKEStageState :=
  if st == 0 then s.stage0 else s.stage1

/-- Update the per-stage state of `s` at `st : Fin 2`. -/
@[expose] def setStageState (s : MSKEState) (st : Fin 2) (ss : MSKEStageState) : MSKEState :=
  if st == 0 then { s with stage0 := ss } else { s with stage1 := ss }

/-- Reading `stageState` after `setStageState` at the same stage returns the written state. -/
@[simp, scoped grind =]
theorem stageState_setStageState_self (s : MSKEState) (st : Fin 2) (ss : MSKEStageState) :
    (s.setStageState st ss).stageState st = ss := by
  fin_cases st <;> rfl

/-- Reading `stageState` after `setStageState` at the opposite stage is unchanged. -/
@[simp, scoped grind =]
theorem stageState_setStageState_ne (s : MSKEState) {st₁ st₂ : Fin 2} (hne : st₁ ≠ st₂)
    (ss : MSKEStageState) :
    (s.setStageState st₁ ss).stageState st₂ = s.stageState st₂ := by
  fin_cases st₁ <;> fin_cases st₂ <;> simp_all [stageState, setStageState]

/-- `setStageState` preserves `corruptA`. -/
@[simp, scoped grind =]
theorem corruptA_setStageState (s : MSKEState) (st : Fin 2) (ss : MSKEStageState) :
    (s.setStageState st ss).corruptA = s.corruptA := by
  fin_cases st <;> rfl

/-- `setStageState` preserves `corruptB`. -/
@[simp, scoped grind =]
theorem corruptB_setStageState (s : MSKEState) (st : Fin 2) (ss : MSKEStageState) :
    (s.setStageState st ss).corruptB = s.corruptB := by
  fin_cases st <;> rfl

/-- `setStageState` preserves `tested`. -/
@[simp, scoped grind =]
theorem tested_setStageState (s : MSKEState) (st : Fin 2) (ss : MSKEStageState) :
    (s.setStageState st ss).tested = s.tested := by
  fin_cases st <;> rfl

/-- `setStageState` preserves `testRole`. -/
@[simp, scoped grind =]
theorem testRole_setStageState (s : MSKEState) (st : Fin 2) (ss : MSKEStageState) :
    (s.setStageState st ss).testRole = s.testRole := by
  fin_cases st <;> rfl

/-- `setStageState` preserves `testStage`. -/
@[simp, scoped grind =]
theorem testStage_setStageState (s : MSKEState) (st : Fin 2) (ss : MSKEStageState) :
    (s.setStageState st ss).testStage = s.testStage := by
  fin_cases st <;> rfl

/-- Bit-length of `encMSKEState s`. -/
theorem length_enc (s : MSKEState) :
    (encMSKEState s).length =
      2 * (encMSKEStageState s.stage0).length + 2 * (encMSKEStageState s.stage1).length + 15 := by
  enc_len [encMSKEState_apply, length_encRole, length_encFin2]

/-- Exact bit-length accounting when updating one stage via `setStageState`. -/
private theorem length_enc_setStageState (s : MSKEState) (st : Fin 2) (ss : MSKEStageState) :
    (encMSKEState (s.setStageState st ss)).length +
        2 * (encMSKEStageState (s.stageState st)).length =
      (encMSKEState s).length + 2 * (encMSKEStageState ss).length := by
  fin_cases st <;> simp [setStageState, stageState] <;> omega

/-- Marking a stage revealed via `setStageState` preserves the encoded bit-length of `MSKEState`. -/
@[scoped grind =]
theorem length_enc_markRevealed (s : MSKEState) (st : Fin 2) (r : Role) :
    (encMSKEState (s.setStageState st ((s.stageState st).markRevealed r))).length =
      (encMSKEState s).length := by
  have h := s.length_enc_setStageState st ((s.stageState st).markRevealed r)
  rw [MSKEStageState.length_enc_markRevealed] at h
  omega

end MSKEState

/-- Forward-secret, stage-independent freshness predicate on `MSKEState`: checks that the tested
stage finished, neither party was corrupted before finishing that stage (post-acceptance corruption
is allowed), and neither party had that stage's key revealed (revealing the other stage is allowed).
-/
@[expose] def mskeFreshBool (s : MSKEState) : Bool :=
  (s.stageState s.testStage).freshBool s.testRole

/-- Stateful challenger for the active single-session-pair 2-stage MSKE experiment (`ideal = false`
returns the real stage key on `testStage`; `ideal = true` returns an independent sample from
`P.idealKey d`). -/
@[expose] noncomputable def mskeChallenger {F : PrimeOrderGroupFamily} (P : MSKEProtocol F)
    (n : ℕ) (d : F.Desc) (pkA skA pkB skB : List Bool) (ideal : Bool) :
    MSKEOp × List Bool → StateT MSKEState PMF (List Bool) :=
  fun (op, req) s =>
    match op with
    | .getParams => PMF.pure (encAKEPublic F.Desc F.encDesc ⟨d, pkA, pkB⟩, s)
    | .sendStage0Init =>
      if s.stage0.aInit then PMF.pure ([], s)
      else
        (ProbComp.eval (P.stage0Init n d pkA pkB skA)).map fun (eph, msg) =>
          (msg, { s with stage0 := { s.stage0 with aInit := true, aEph := eph, aSent := msg } })
    | .sendStage0Respond =>
      if s.stage0.bFin then PMF.pure (encRespondReply ⟨[], false⟩, s)
      else
        (ProbComp.eval (P.stage0Respond n d pkA pkB skB req)).map fun (msg, key, ok) =>
          if ok then
            (encRespondReply ⟨msg, true⟩,
              { s with
                stage0 :=
                  { s.stage0 with
                    bFin := true, bRecv := req, bSent := msg, bKey := key,
                    bCorruptAtAccept := s.corruptA || s.corruptB } })
          else (encRespondReply ⟨[], false⟩, s)
    | .sendStage0Finish =>
      if !s.stage0.aInit || s.stage0.aFin then PMF.pure (encBool false, s)
      else
        (ProbComp.eval (P.stage0Finish n d pkA pkB skA s.stage0.aEph s.stage0.aSent req)).map
          fun (key, ok) =>
            if ok then
              (encBool true,
                { s with
                  stage0 :=
                    { s.stage0 with
                      aFin := true, aRecv := req, aKey := key,
                      aCorruptAtAccept := s.corruptA || s.corruptB } })
            else (encBool false, s)
    | .sendStage1Init =>
      if !s.stage0.aFin || s.stage1.aInit then PMF.pure ([], s)
      else
        (ProbComp.eval (P.stage1Init n d pkA pkB skA s.stage0.aSent s.stage0.aRecv)).map
          fun (eph, msg) =>
            (msg, { s with stage1 := { s.stage1 with aInit := true, aEph := eph, aSent := msg } })
    | .sendStage1Respond =>
      if !s.stage0.bFin || s.stage1.bFin then PMF.pure (encRespondReply ⟨[], false⟩, s)
      else
        (ProbComp.eval (P.stage1Respond n d pkA pkB skB s.stage0.bRecv s.stage0.bSent req)).map
          fun (msg, key, ok) =>
            if ok then
              (encRespondReply ⟨msg, true⟩,
                { s with
                  stage1 :=
                    { s.stage1 with
                      bFin := true, bRecv := req, bSent := msg, bKey := key,
                      bCorruptAtAccept := s.corruptA || s.corruptB } })
            else (encRespondReply ⟨[], false⟩, s)
    | .sendStage1Finish =>
      if !s.stage1.aInit || s.stage1.aFin then PMF.pure (encBool false, s)
      else
        (ProbComp.eval
          (P.stage1Finish n d pkA pkB skA s.stage0.aSent s.stage0.aRecv
            s.stage1.aEph s.stage1.aSent req)).map
          fun (key, ok) =>
            if ok then
              (encBool true,
                { s with
                  stage1 :=
                    { s.stage1 with
                      aFin := true, aRecv := req, aKey := key,
                      aCorruptAtAccept := s.corruptA || s.corruptB } })
            else (encBool false, s)
    | .revealStage =>
      let q := decMSKEStageQuery.decode req
      let ss := s.stageState q.stage
      if ss.finOf q.role then
        PMF.pure (ss.keyOf q.role, s.setStageState q.stage (ss.markRevealed q.role))
      else PMF.pure ([], s)
    | .corrupt =>
      if decRole.decode req == .left then PMF.pure (skA, { s with corruptA := true })
      else PMF.pure (skB, { s with corruptB := true })
    | .testStage =>
      if s.tested then PMF.pure ([], s)
      else
        let q := decMSKEStageQuery.decode req
        let ss := s.stageState q.stage
        if ss.finOf q.role then
          let s' := { s with tested := true, testRole := q.role, testStage := q.stage }
          if ideal then (P.idealKey d).map fun k => (encSilentOption encBits (some k), s')
          else PMF.pure (encSilentOption encBits (some (ss.keyOf q.role)), s')
        else PMF.pure ([], s)

/-- Shared real/ideal single-session-pair 2-stage MSKE experiment outputting
`b && s.tested && mskeFreshBool s`. -/
@[expose] noncomputable def mskeGame {F : PrimeOrderGroupFamily} (P : MSKEProtocol F)
    (setup : ℕ → PMF F.Desc) (ideal : Bool) (adversary : MSKEAdversary) (n : ℕ) : Game :=
  (setup n).bind fun d =>
    (ProbComp.eval (P.longTermKeyGen n)).bind fun (pkA, skA) =>
      (ProbComp.eval (P.longTermKeyGen n)).bind fun (pkB, skB) =>
        (ProbOracleComp.runWith (mskeChallenger P n d pkA skA pkB skB ideal)
          (adversary n []) {}).map fun out => out.1 && out.2.tested && mskeFreshBool out.2

/-- Real single-session-pair 2-stage MSKE game (`ideal = false`). -/
@[expose] noncomputable def mskeRealGame {F : PrimeOrderGroupFamily} (P : MSKEProtocol F)
    (setup : ℕ → PMF F.Desc) (adversary : MSKEAdversary) (n : ℕ) : Game :=
  mskeGame P setup false adversary n

/-- Ideal single-session-pair 2-stage MSKE game (`ideal = true`). -/
@[expose] noncomputable def mskeIdealGame {F : PrimeOrderGroupFamily} (P : MSKEProtocol F)
    (setup : ℕ → PMF F.Desc) (adversary : MSKEAdversary) (n : ℕ) : Game :=
  mskeGame P setup true adversary n

/-- Asymptotic active single-session-pair, fixed 2-stage MSKE security: `mskeRealGame` and
`mskeIdealGame` are indistinguishable for every uniform oracle-PPT adversary (capturing
post-acceptance long-term forward secrecy and cross-stage key independence between stages `0` and
`1` for a single Alice–Bob session pair). -/
@[expose] def TwoStageMSKESecure {F : PrimeOrderGroupFamily} (P : MSKEProtocol F)
    (setup : ℕ → PMF F.Desc) : Prop :=
  Game.Indistinguishable (mskeRealGame P setup) (mskeIdealGame P setup)
    (IsOraclePPT encBool)

/-! ### Concrete 2-stage signed ephemeral Diffie–Hellman (`twoStageSignedDH`) -/

/-- Domain separation tags for the 4 signed messages of `twoStageSignedDH`. -/
inductive MSKEAuthTag where
  /-- Stage 0 initiator message tag. -/
  | stage0Init
  /-- Stage 0 responder message tag. -/
  | stage0Respond
  /-- Stage 1 initiator message tag (bound to Alice's Stage 0 share). -/
  | stage1Init
  /-- Stage 1 responder message tag (bound to Bob's Stage 0 share). -/
  | stage1Respond
  deriving DecidableEq, Repr

instance : FinEnum MSKEAuthTag :=
  FinEnum.ofList [.stage0Init, .stage0Respond, .stage1Init, .stage1Respond]
    (by rintro (_ | _ | _ | _) <;> decide)

/-- Signed payload for `twoStageSignedDH`: `bindShare` carries Alice's Stage 0 share `X₀` in
`stage1Init` and Bob's Stage 0 share `Y₀` in `stage1Respond` (empty in Stage 0). -/
@[ext]
structure MSKEAuthPayload where
  /-- Domain separation tag. -/
  tag : MSKEAuthTag
  /-- Alice's long-term public key. -/
  pkA : List Bool
  /-- Bob's long-term public key. -/
  pkB : List Bool
  /-- Stage-0 binding share (`X₀` for `stage1Init`, `Y₀` for `stage1Respond`, `[]` for Stage 0). -/
  bindShare : List Bool
  /-- Initiator DH share for the current stage. -/
  shareA : List Bool
  /-- Responder DH share for the current stage (`[]` in init flows). -/
  shareB : List Bool
  deriving DecidableEq, Repr

/-- Framing encoding of `MSKEAuthPayload`. -/
enc_structure encMSKEAuthPayload : MSKEAuthPayload where
  tag : (encFinEnum MSKEAuthTag), pkA : encBits, pkB : encBits, bindShare : encBits,
  shareA : encBits, shareB : encBits

/-- **Two-stage signed ephemeral Diffie–Hellman (`twoStageSignedDH`)**: Stage 0 establishes an
authenticated forward-secret key `k₀ = (x₀ * y₀) • g`; Stage 1 binds Alice's Stage 0 share `X₀`
into `stage1Init` and Bob's Stage 0 share `Y₀` into `stage1Respond` to establish an independent
forward-secret key `k₁ = (x₁ * y₁) • g`. -/
@[expose] noncomputable def twoStageSignedDH (F : PrimeOrderGroupFamily)
    (S : WordSignatureScheme) : MSKEProtocol F where
  longTermKeyGen n := S.keyGen n
  stage0Init n d pkA pkB skA := do
    let x ← F.sampleExp n d
    let shX := F.smul (d, x, F.encode d (F.generator d))
    let payload := encMSKEAuthPayload ⟨.stage0Init, pkA, pkB, [], shX, []⟩
    let sig ← S.sign skA payload
    pure (encNat x, encSignedShareMsg ⟨shX, sig⟩)
  stage0Respond n d pkA pkB skB msg1 := do
    let w := decSignedShareMsg.decode msg1
    let payloadA := encMSKEAuthPayload ⟨.stage0Init, pkA, pkB, [], w.share, []⟩
    if encSignedShareMsg w == msg1 && S.verify pkA payloadA w.sig then
      let y ← F.sampleExp n d
      let shY := F.smul (d, y, F.encode d (F.generator d))
      let payloadB := encMSKEAuthPayload ⟨.stage0Respond, pkA, pkB, [], w.share, shY⟩
      let sig ← S.sign skB payloadB
      pure (encSignedShareMsg ⟨shY, sig⟩, F.smul (d, y, w.share), true)
    else pure ([], [], false)
  stage0Finish _ d pkA pkB _ ephA0 msg1 msg2 := do
    let w1 := decSignedShareMsg.decode msg1
    let w2 := decSignedShareMsg.decode msg2
    let payloadB := encMSKEAuthPayload ⟨.stage0Respond, pkA, pkB, [], w1.share, w2.share⟩
    if encSignedShareMsg w2 == msg2 && S.verify pkB payloadB w2.sig then
      pure (F.smul (d, ofBits ephA0, w2.share), true)
    else pure ([], false)
  stage1Init n d pkA pkB skA a0Sent _ := do
    let w0A := decSignedShareMsg.decode a0Sent
    let x ← F.sampleExp n d
    let shX := F.smul (d, x, F.encode d (F.generator d))
    let payload := encMSKEAuthPayload ⟨.stage1Init, pkA, pkB, w0A.share, shX, []⟩
    let sig ← S.sign skA payload
    pure (encNat x, encSignedShareMsg ⟨shX, sig⟩)
  stage1Respond n d pkA pkB skB b0Recv b0Sent msg1 := do
    let w0A := decSignedShareMsg.decode b0Recv
    let w0B := decSignedShareMsg.decode b0Sent
    let w1 := decSignedShareMsg.decode msg1
    let payloadA := encMSKEAuthPayload ⟨.stage1Init, pkA, pkB, w0A.share, w1.share, []⟩
    if encSignedShareMsg w1 == msg1 && S.verify pkA payloadA w1.sig then
      let y ← F.sampleExp n d
      let shY := F.smul (d, y, F.encode d (F.generator d))
      let payloadB := encMSKEAuthPayload ⟨.stage1Respond, pkA, pkB, w0B.share, w1.share, shY⟩
      let sig ← S.sign skB payloadB
      pure (encSignedShareMsg ⟨shY, sig⟩, F.smul (d, y, w1.share), true)
    else pure ([], [], false)
  stage1Finish _ d pkA pkB _ _ a0Recv ephA1 msg1 msg2 := do
    let w0B := decSignedShareMsg.decode a0Recv
    let w1 := decSignedShareMsg.decode msg1
    let w2 := decSignedShareMsg.decode msg2
    let payloadB := encMSKEAuthPayload ⟨.stage1Respond, pkA, pkB, w0B.share, w1.share, w2.share⟩
    if encSignedShareMsg w2 == msg2 && S.verify pkB payloadB w2.sig then
      pure (F.smul (d, ofBits ephA1, w2.share), true)
    else pure ([], false)
  idealKey d := (PMF.uniformOfFintype (ZMod (F.order d))).map fun γ =>
    F.encode d (γ • F.generator d)

/-- **Two-stage correctness of `twoStageSignedDH`**: an honest 2-stage run accepts in both stages
and produces matching stage-0 and stage-1 keys `keyA0 = keyB0` and `keyA1 = keyB1`. -/
theorem twoStageSignedDH_correct (F : PrimeOrderGroupFamily) (S : WordSignatureScheme)
    (n : ℕ) (d : F.Desc) {pkA skA pkB skB ephA0 msgA0 msgB0 keyB0 keyA0 ephA1 msgA1 msgB1 keyB1
      keyA1 : List Bool} {okB0 okA0 okB1 okA1 : Bool}
    (hKA : (pkA, skA) ∈ (ProbComp.eval ((twoStageSignedDH F S).longTermKeyGen n)).support)
    (hKB : (pkB, skB) ∈ (ProbComp.eval ((twoStageSignedDH F S).longTermKeyGen n)).support)
    (hI0 : (ephA0, msgA0) ∈
      (ProbComp.eval ((twoStageSignedDH F S).stage0Init n d pkA pkB skA)).support)
    (hR0 : (msgB0, keyB0, okB0) ∈
      (ProbComp.eval ((twoStageSignedDH F S).stage0Respond n d pkA pkB skB msgA0)).support)
    (hF0 : (keyA0, okA0) ∈
      (ProbComp.eval
        ((twoStageSignedDH F S).stage0Finish n d pkA pkB skA ephA0 msgA0 msgB0)).support)
    (hI1 : (ephA1, msgA1) ∈
      (ProbComp.eval ((twoStageSignedDH F S).stage1Init n d pkA pkB skA msgA0 msgB0)).support)
    (hR1 : (msgB1, keyB1, okB1) ∈
      (ProbComp.eval
        ((twoStageSignedDH F S).stage1Respond n d pkA pkB skB msgA0 msgB0 msgA1)).support)
    (hF1 : (keyA1, okA1) ∈
      (ProbComp.eval
        ((twoStageSignedDH F S).stage1Finish n d pkA pkB skA msgA0 msgB0
          ephA1 msgA1 msgB1)).support) :
    okB0 = true ∧ okA0 = true ∧ keyA0 = keyB0 ∧ okB1 = true ∧ okA1 = true ∧ keyA1 = keyB1 := by
  dsimp only [twoStageSignedDH] at hI0 hR0 hF0 hI1 hR1 hF1
  supp_cases hI0 with ⟨x0, _, sigA0, hsigA0, rfl, rfl⟩
  have hVerA0 := S.verify_sign n pkA skA hKA _ sigA0 hsigA0
  simp only [decSignedShareMsg.decode_enc, beq_self_eq_true, Bool.true_and, hVerA0,
    ↓reduceIte] at hR0
  supp_cases hR0 with ⟨y0, _, sigB0, hsigB0, rfl, rfl, rfl⟩
  have hVerB0 := S.verify_sign n pkB skB hKB _ sigB0 hsigB0
  simp only [decSignedShareMsg.decode_enc, beq_self_eq_true, Bool.true_and, hVerB0,
    ↓reduceIte] at hF0
  supp_cases hF0 with ⟨rfl, rfl⟩
  simp only [decSignedShareMsg.decode_enc] at hI1
  supp_cases hI1 with ⟨x1, _, sigA1, hsigA1, rfl, rfl⟩
  have hVerA1 := S.verify_sign n pkA skA hKA _ sigA1 hsigA1
  simp only [decSignedShareMsg.decode_enc, beq_self_eq_true, Bool.true_and, hVerA1,
    ↓reduceIte] at hR1
  supp_cases hR1 with ⟨y1, _, sigB1, hsigB1, rfl, rfl, rfl⟩
  have hVerB1 := S.verify_sign n pkB skB hKB _ sigB1 hsigB1
  simp only [decSignedShareMsg.decode_enc, beq_self_eq_true, Bool.true_and, hVerB1,
    ↓reduceIte] at hF1
  supp_cases hF1 with ⟨rfl, rfl⟩
  have hx0 : ofBits (encNat x0) = x0 := Decoder.nat.decode_enc x0
  have hx1 : ofBits (encNat x1) = x1 := Decoder.nat.decode_enc x1
  rw [hx0, hx1]
  refine ⟨rfl, rfl, ?_, rfl, rfl, ?_⟩ <;> simp only [F.smul_encode, smul_smul, mul_comm]

end Cslib.Crypto.Protocols.AKE
