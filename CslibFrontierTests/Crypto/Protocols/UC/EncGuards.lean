/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify that private `enc_structure` / `dec_structure` encodings
-- across UC functionalities and constructions match their former nested `encProd` layouts.
import all CslibFrontier.Crypto.Protocols.UC.Constructions.DHKeyExchange.Realize
import all CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Composed.SimulatorCert
import all CslibFrontier.Crypto.Protocols.UC.Constructions.OTPSecureChannel.Certificates
import all CslibFrontier.Crypto.Protocols.UC.Constructions.ROCommitment.Certificates
import all CslibFrontier.Crypto.Protocols.UC.Constructions.UCSymmetricAE.ProtocolPPT
import all CslibFrontier.Crypto.Protocols.UC.Functionality.AnonymousChannel
import all CslibFrontier.Crypto.Protocols.UC.Functionality.AnonymousCreditToken.PPT
import all CslibFrontier.Crypto.Protocols.UC.Functionality.NIZK

/-!
# Encoding word-preservation tests for UC functionalities and constructions

Checked `rfl` equalities verifying that private `enc_structure` and `dec_structure` encodings in
`DHKeyExchange.Realize`, `JointStateSignature.Composed.SimulatorCert`,
`OTPSecureChannel.Certificates`, `ROCommitment.Certificates`, `UCSymmetricAE.ProtocolPPT`,
`Functionality.AnonymousChannel`, `Functionality.AnonymousCreditToken.PPT`, and
`Functionality.NIZK` match their documented nested `encProd` layouts bit-for-bit.
-/

namespace CslibFrontierTests.Crypto.Protocols.UC.EncGuards

open Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM

/-! ### `DHKeyExchange.Realize` -/

example (f : DhFlags) :
    encDhFlags f =
      encProd encBool (encProd encBool (encProd encBool encBool))
        (f.started0, f.started1, f.released0, f.released1) := rfl

example (c : DhCall) :
    encDhCall c =
      encProd (encPPTParam 2)
        (encProd (encFinite (Unit ⊕ Unit)) (encProd encBits encBits))
        (c.param, c.channel, c.req, c.state) := rfl

/-! ### `Functionality.AnonymousChannel` -/

example {n : ℕ} (x : SendReplyIn n) :
    encSendReplyIn n x =
      encProd (encAnonState n) (encProd encNat encBits) (x.state, x.handle, x.payload) := rfl

example {n : ℕ} (x : AnonPartyCall n) :
    encAnonPartyCall n x =
      encProd (encFinEnum (Fin (n + 1))) (encProd anonInputPort.query (encAnonState n))
        (x.party, x.input, x.state) := rfl

/-! ### `Functionality.AnonymousCreditToken.PPT` -/

example (n : ℕ) (party : Fin (n + 1)) (state : ACTState n) :
    encACTPartyState n ⟨party, state⟩ =
      encProd (encFinEnum (Fin (n + 1))) (encACTState n) (party, state) := rfl

example (acc : Bool) (c : List Bool) (a : ℕ) :
    encACTIssueDecided ⟨acc, c, a⟩ =
      encProd encBool (encProd encBits encNat) (acc, c, a) := rfl

example (nid : ℕ) (c : List Bool) (d : ℕ) :
    encACTSpendPending ⟨nid, c, d⟩ =
      encProd encNat (encProd encBits encNat) (nid, c, d) := rfl

example (r? : Option ℕ) (nid : ℕ) (c : List Bool) (d : ℕ) :
    encACTSpendDecided ⟨r?, nid, c, d⟩ =
      encProd (encSilentOption encNat) (encProd encNat (encProd encBits encNat))
        (r?, nid, c, d) := rfl

example (n : ℕ) (ps : ACTPartyState n) (rid : ℕ) (acc : Bool) :
    encACTIssueDecideIn n ⟨ps, rid, acc⟩ =
      encProd (encACTPartyState n) (encProd encNat encBool) (ps, rid, acc) := rfl

example (n : ℕ) (ps : ACTPartyState n) (rid : ℕ) (rf : Option ℕ) :
    encACTSpendRefundIn n ⟨ps, rid, rf⟩ =
      encProd (encACTPartyState n) (encProd encNat (encSilentOption encNat)) (ps, rid, rf) := rfl

/-! ### `Functionality.NIZK` -/

example {n : ℕ} (x : NIZKPartyPairIn n) :
    encNIZKPartyPairIn n x =
      encProd (encFinEnum (Fin (n + 1))) (encProd (encNIZKState n) (encProd encBits encBits))
        (x.party, x.state, x.first, x.second) := rfl

example {n : ℕ} (x : NIZKPollIn n) :
    encNIZKPollIn n x =
      encProd (encFinEnum (Fin (n + 1))) (encProd (encNIZKState n) encNat)
        (x.party, x.state, x.handle) := rfl

example {n : ℕ} (x : NIZKVerdictIn n) :
    encNIZKVerdictIn n x =
      encProd (encNIZKState n) (encProd (encSilentOption encBits) (encProd encBits encBits))
        (x.state, x.wit, x.stmt, x.proof) := rfl

example {n : ℕ} {P : Type} (encP : P ↪ List Bool) (x : NIZKDeliverIn n P) :
    encNIZKDeliverIn n P encP x =
      encProd (encNIZKState n) (encProd encNat encP)
        (x.state, x.handle, x.payload) := rfl

example {n : ℕ} {P E A : Type} (encP : P ↪ List Bool) (encE : E ↪ List Bool)
    (encA : A ↪ List Bool) (x : NIZKDeliverPendIn n P E A) :
    encNIZKDeliverPendIn n P E A encP encE encA x =
      encProd (encNIZKState n) (encProd encNat (encProd encP (encProd encE encA)))
        (x.state, x.handle, x.payload, x.entry, x.arg) := rfl

/-! ### `JointStateSignature.Composed.SimulatorCert` -/

example (x : PlainArg) :
    encPlainArg x =
      encHandlerCall (encPPTParam 2) (encFinite Unit) encBits
        (x.param, x.request, x.state) := rfl

/-! ### `OTPSecureChannel.Certificates` -/

example (C : F2) (s : KeState) (q : KeQ) :
    encKeRoutedIn ⟨C, s, q⟩ =
      encProd encF2 (encProd encKeState keNet.query) (C, (s, q)) := rfl

example (C : F2) (s : PadSimState) (q : SubQ) :
    encStepSubIn ⟨C, s, q⟩ =
      encProd encF2 (encProd encPadSimState padSubPort.query) (C, (s, q)) := rfl

example (p : PPTParam 2) (q : SubQ) (s : PadSimState) :
    encSimCtx ⟨p, q, s⟩ =
      encProd (encPPTParam 2) (encProd padSubPort.query encPadSimState) (p, (q, s)) := rfl

example (p : PPTParam 2) (needs : Bool) (got : Option (List Bool)) (ct : List Bool)
    (s : PadSimState) :
    encMatIn ⟨p, needs, got, ct, s⟩ =
      encProd (encPPTParam 2) (encProd encBool (encProd encOB (encProd encBits encPadSimState)))
        (p, (needs, (got, (ct, s)))) := rfl

example (C : F2) (s : PadSimState) (st : SmtStatus) :
    encObserveIn ⟨C, s, st⟩ =
      encProd encF2 (encProd encPadSimState smtBack.reply) (C, (s, st)) := rfl

example (p : PPTParam 2) (s : PadSimState) (st : SmtStatus) :
    encFetchIn ⟨p, s, st⟩ =
      encProd (encPPTParam 2) (encProd encPadSimState smtBack.reply) (p, (s, st)) := rfl

/-! ### `ROCommitment.Certificates` -/

example (p : PPTParam 2) (s : ROCommitSimState) :
    encCtx ⟨p, s⟩ = encProd (encPPTParam 2) encS (p, s) := rfl

/-! ### `UCSymmetricAE.ProtocolPPT` -/

example {Ctx S : Type} (encCtx : Ctx ↪ List Bool) (encS : S ↪ List Bool) (x : PartyStepIn Ctx S) :
    encPartyStepIn Ctx S encCtx encS x =
      encProd encCtx (encProd encS (encProd (encFinEnum (Fin 2)) (encSum encBits encUnit)))
        (x.ctx, x.state, x.party, x.input) := rfl

end CslibFrontierTests.Crypto.Protocols.UC.EncGuards
