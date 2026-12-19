/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.Hybrid
public import CslibFrontier.Crypto.Computational.PseudorandomFunction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Crypto.Game.UniformListGuess
import CslibFrontier.Crypto.Protocols.Messaging.Common
import CslibFrontier.Probability.BitString.List.Xor
import CslibFrontier.Probability.BitString.UniformSplit
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Continuous Key Agreement and the Double Ratchet

Continuous Key Agreement (`CKA`) and the Double Ratchet after [AlwenCorettiDodis2019]: typed
multi-epoch execution and correctness, the word-level instantiation `wordDoubleRatchet` bridging
typed correctness to the word-level games, computational Forward Secrecy
(`wordDoubleRatchet_forwardSecret`) under `PseudorandomFunctionOver (fun _ => 2) id kdf`, and
1-Epoch Post-Compromise Security healing (`wordDoubleRatchet_pcsOneEpochSecure`) under
`Encryption.KEMINDCPA` and `PseudorandomFunctionOver (fun _ => 2) id kdf` with a certified PPT
reduction (`isPPT_wordPCSToKEMDistinguisher`).

Scope: `wordDoubleRatchet` instantiates `DoubleRatchetScheme.ofKEM (wordKEM keyGen encaps decaps n)`
with `wordDerive` so the exact word-level scheme proved functionally correct
(`wordDoubleRatchet_correct`) is bridged distributionally to the computational games
(`eval_wordFSRealGame_eq_run`, `eval_wordPCSRealGame_eq_run`). The computational games model
passive epoch-boundary compromise and honest ratcheting against uniform strict PPT adversaries
(rather than full adaptive active-adversary immediate decryption of [AlwenCorettiDodis2019]).

## Main definitions

* `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.CKA`,
  `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.CKAState`,
  `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.CKAEpochRecord`,
  `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.kemCKA`: alternating Continuous Key Agreement
  and its KEM instantiation.
* `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.DoubleRatchetScheme`,
  `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.DoubleRatchetState`,
  `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.RootKDFOutput`,
  `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.EpochRecord`,
  `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.RatchetTranscript`,
  `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.DoubleRatchetScheme.ofKEM`: Double Ratchet
  scheme, state, and multi-epoch execution.
* `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.wordDerive`,
  `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.wordDoubleRatchet`: word-level root-KDF
  combiner and `DoubleRatchetScheme` instance built from `Encryption.wordKEM`.
* `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.WordFSView`,
  `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.WordFSAdversary`,
  `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.wordFSRealGame`,
  `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.wordFSIdealGame`: structured Forward Secrecy
  view, typed adversary class, and real/ideal games.
* `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.WordPCSView`,
  `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.WordPCSAdversary`,
  `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.wordPCSRealGame`,
  `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.wordPCSIdealGame`,
  `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.wordPCSToKEMDistinguisher`: structured 1-Epoch
  PCS healing view, typed adversary class, real/ideal games, and KEM IND-CPA reduction.
* `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.PCSLeakage`,
  `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.pcsKeyRecoveryExperiment`: typed 1-Epoch PCS
  key-recovery experiment.

## Main results

* `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.kemCKA_correct`,
  `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.DoubleRatchetScheme.symmetricChain_agree`,
  `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.DoubleRatchetScheme.ofKEM_correct`,
  `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.wordDoubleRatchet_correct`: multi-epoch CKA,
  symmetric chain, and KEM Double Ratchet correctness.
* `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.eval_wordFSRealGame_eq_run`,
  `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.eval_wordPCSRealGame_eq_run`: distributional
  bridges identifying `wordFSRealGame` and `wordPCSRealGame` with 1- and 2-epoch executions of
  `wordDoubleRatchet`.
* `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.wordDoubleRatchet_forwardSecret`: asymptotic
  computational Forward Secrecy of `wordDoubleRatchet` under `PseudorandomFunctionOver`.
* `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.isPPT_wordPCSToKEMDistinguisher`,
  `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.wordDoubleRatchet_pcsOneEpochSecure`: certified
  PPT reduction and asymptotic computational 1-Epoch PCS healing under `Encryption.KEMINDCPA` and
  `PseudorandomFunctionOver`.

## References

* [J. Alwen, S. Coretti, Y. Dodis, *The Double Ratchet: Security Notions, Proofs, and
  Modularization for the Signal Protocol*][AlwenCorettiDodis2019], EUROCRYPT 2019.
-/

public section

namespace Cslib.Crypto.Protocols.Messaging.DoubleRatchet

open Cslib.Crypto Cslib.Crypto.Encryption Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.Messaging
open scoped NNReal

/-! ### Continuous Key Agreement (`CKA`) -/

/-- Alternating (ping-pong) Continuous Key Agreement (`CKA`) with sender states `SendState`,
receiver states `RecvState`, ratchet messages `Msg`, and epoch keys `Key`
(after [AlwenCorettiDodis2019]). -/
structure CKA (SendState RecvState Msg Key : Type) where
  /-- Sample synchronized initial sender and receiver states. -/
  init : ProbComp (SendState × RecvState)
  /-- Advance an epoch as sender, transitioning to a receiver state and outputting `(msg, key)`. -/
  send : SendState → ProbComp (RecvState × Msg × Key)
  /-- Process an incoming ratchet message, transitioning to a sender state and deriving `key`. -/
  receive : RecvState → Msg → Option (SendState × Key)

/-- Joint synchronized state of a two-party CKA execution at an epoch boundary. -/
structure CKAState (SendState RecvState Msg Key : Type) where
  /-- Current active sender's CKA state. -/
  senderState : SendState
  /-- Current active receiver's CKA state. -/
  receiverState : RecvState
  /-- Number of completed CKA epochs. -/
  epoch : ℕ

/-- Record of one completed CKA epoch. -/
structure CKAEpochRecord (Msg Key : Type) where
  /-- Zero-based epoch index. -/
  epoch : ℕ
  /-- Public ratchet message transmitted during this epoch. -/
  msg : Msg
  /-- Epoch key derived by the active sender. -/
  senderKey : Key
  /-- Epoch key derived by the active receiver, or `none` if rejected. -/
  receiverKey : Option Key

namespace CKA

variable {SendState RecvState Msg Key : Type} (cka : CKA SendState RecvState Msg Key)

/-- Execute one alternating CKA epoch from `st`, swapping sender and receiver roles. -/
def step (st : CKAState SendState RecvState Msg Key) :
    ProbComp (Option (CKAState SendState RecvState Msg Key) × CKAEpochRecord Msg Key) := do
  let (nextRecv, msg, sKey) ← cka.send st.senderState
  match cka.receive st.receiverState msg with
  | none => return (none, ⟨st.epoch, msg, sKey, none⟩)
  | some (nextSend, rKey) =>
    return (some ⟨nextSend, nextRecv, st.epoch + 1⟩, ⟨st.epoch, msg, sKey, some rKey⟩)

/-- Run `numEpochs` alternating CKA epochs from `st`, halting early on rejection. -/
def runFrom : ℕ → CKAState SendState RecvState Msg Key →
    ProbComp (Option (CKAState SendState RecvState Msg Key) × List (CKAEpochRecord Msg Key))
  | 0, st => pure (some st, [])
  | k + 1, st => do
    let (nextOpt, rec) ← cka.step st
    match nextOpt with
    | none => return (none, [rec])
    | some nextSt =>
      let (finalOpt, rest) ← runFrom k nextSt
      return (finalOpt, rec :: rest)

/-- Run `numEpochs` alternating CKA epochs from freshly initialized states. -/
def runEpochs (numEpochs : ℕ) :
    ProbComp (Option (CKAState SendState RecvState Msg Key) × List (CKAEpochRecord Msg Key)) := do
  let (s0, r0) ← cka.init
  cka.runFrom numEpochs ⟨s0, r0, 0⟩

/-- A `CKA` is correct if across any number of epochs every receiver step accepts and recovers
the sender's exact epoch key. -/
@[expose] def Correct : Prop :=
  ∀ numEpochs finalOpt records,
    (finalOpt, records) ∈ (ProbComp.eval (cka.runEpochs numEpochs)).support →
      finalOpt.isSome = true ∧ records.length = numEpochs ∧
      ∀ rec ∈ records, rec.receiverKey = some rec.senderKey

/-- Running zero CKA epochs leaves the state unchanged with an empty record list. -/
@[simp, scoped grind =]
theorem runFrom_zero (st : CKAState SendState RecvState Msg Key) :
    cka.runFrom 0 st = pure (some st, []) := by rfl

end CKA

/-! ### KEM-Based Continuous Key Agreement -/

/-- Sender-role state of `kemCKA`: holds only the peer's current public key (no secret key). -/
structure KEMSendState (PK : Type) where
  /-- Peer's current KEM public key used to encapsulate the next epoch key. -/
  peerPublicKey : PK

/-- Receiver-role state of `kemCKA`: holds the party's current KEM secret key. -/
structure KEMRecvState (SK : Type) where
  /-- Own current KEM secret key used to decapsulate the incoming epoch key. -/
  ownSecretKey : SK

/-- Public ratchet message transmitted during one epoch of `kemCKA`. -/
structure KEMCKAMsg (PK CT : Type) where
  /-- KEM ciphertext encapsulating the current epoch key under the peer's public key. -/
  ciphertext : CT
  /-- Fresh KEM public key advertised by the sender for the peer's next epoch. -/
  nextPublicKey : PK

/-- Alternating `CKA` built from any `E : KEM PK SK CT K`. Receiving decapsulates and erases
`ownSecretKey` by transitioning to `KEMSendState`. -/
def kemCKA {PK SK CT K : Type} (E : KEM PK SK CT K) :
    CKA (KEMSendState PK) (KEMRecvState SK) (KEMCKAMsg PK CT) K where
  init := do
    let (pk, sk) ← E.keyGen
    return (⟨pk⟩, ⟨sk⟩)
  send st := do
    let (ct, key) ← E.encaps st.peerPublicKey
    let (nextPK, nextSK) ← E.keyGen
    return (⟨nextSK⟩, ⟨ct, nextPK⟩, key)
  receive st msg :=
    (E.decaps st.ownSecretKey msg.ciphertext).map fun key => (⟨msg.nextPublicKey⟩, key)

private theorem kemCKA_runFrom_correct {PK SK CT K : Type} {E : KEM PK SK CT K} (hE : E.Correct) :
    ∀ numEpochs (st : CKAState (KEMSendState PK) (KEMRecvState SK) (KEMCKAMsg PK CT) K),
      (st.senderState.peerPublicKey, st.receiverState.ownSecretKey) ∈
        (ProbComp.eval E.keyGen).support →
      ∀ finalOpt records,
        (finalOpt, records) ∈ (ProbComp.eval ((kemCKA E).runFrom numEpochs st)).support →
          finalOpt.isSome = true ∧ records.length = numEpochs ∧
          ∀ rec ∈ records, rec.receiverKey = some rec.senderKey
  | 0, _, _, _, _, hmem => by
    supp_cases hmem [CKA.runFrom_zero]
    exact ⟨rfl, rfl, fun _ h => nomatch h⟩
  | k + 1, _, hsync, finalOpt, _, hmem => by
    supp_cases hmem [CKA.runFrom, CKA.step, kemCKA] with
      ⟨⟨nextOpt, rec⟩, ⟨_, ⟨⟨ct, key⟩, hct, ⟨nextPK, nextSK⟩, hnext, rfl⟩, hmatch⟩, hrest⟩
    rw [hE _ hsync _ hct] at hmatch
    supp_cases hmatch [Option.map_some]
    supp_cases hrest with ⟨⟨_, rest⟩, hrun, rfl, rfl⟩
    obtain ⟨hsome, hlen, hrecs⟩ := kemCKA_runFrom_correct hE k _ hnext finalOpt rest hrun
    exact ⟨hsome, by simp [hlen], fun r hr =>
      (List.mem_cons.mp hr).elim (fun h => h ▸ rfl) (hrecs r)⟩

/-- **Multi-epoch `kemCKA` correctness**: for any correct KEM `E`, `kemCKA E` agrees on every
epoch key across any number of alternating epochs. -/
theorem kemCKA_correct {PK SK CT K : Type} {E : KEM PK SK CT K} (hE : E.Correct) :
    (kemCKA E).Correct := by
  intro numEpochs finalOpt records hmem
  supp_cases hmem [CKA.runEpochs, kemCKA] with ⟨⟨s0, r0⟩, ⟨⟨pk, sk⟩, hks, hsr⟩, hrun⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsr
  exact kemCKA_runFrom_correct hE numEpochs _ hks finalOpt records hrun

/-! ### Double Ratchet Syntax and Execution -/

/-- Output bundle of one root-KDF evaluation: next root key, next chain key, and epoch key. -/
structure RootKDFOutput (RootKey ChainKey MsgKey : Type) where
  /-- Next asymmetric epoch's root key. -/
  nextRootKey : RootKey
  /-- Initial symmetric chain key for the epoch. -/
  nextChainKey : ChainKey
  /-- Primary message key derived for this epoch. -/
  epochMsgKey : MsgKey

/-- A Double Ratchet messaging scheme (after [AlwenCorettiDodis2019]) combining an alternating
`CKA`, a root-key derivation `rootKDF`, and a symmetric chain ratchet `chainKDF`. -/
structure DoubleRatchetScheme (SendState RecvState CKAMsg CKAKey RootKey ChainKey MsgKey : Type)
    where
  /-- Underlying alternating Continuous Key Agreement primitive. -/
  cka : CKA SendState RecvState CKAMsg CKAKey
  /-- Sampler for the initial shared root key. -/
  initRootKey : ProbComp RootKey
  /-- Deterministic derivation of the initial chain key from the initial root key. -/
  initChainKey : RootKey → ChainKey
  /-- Root-chain KDF mapping `(rootKey, ckaKey)` to `(nextRootKey, nextChainKey, epochMsgKey)`. -/
  rootKDF : RootKey → CKAKey → RootKDFOutput RootKey ChainKey MsgKey
  /-- Symmetric chain KDF advancing `chainKey` to `(nextChainKey, msgKey)`. -/
  chainKDF : ChainKey → ChainKey × MsgKey

/-- Local Double Ratchet state held by one participant at a given epoch and message index. -/
structure DoubleRatchetState (CKAState RootKey ChainKey : Type) where
  /-- Current asymmetric CKA state. -/
  ckaState : CKAState
  /-- Current root key. -/
  rootKey : RootKey
  /-- Current symmetric chain key. -/
  chainKey : ChainKey
  /-- Current asymmetric ratchet epoch index. -/
  epoch : ℕ
  /-- Number of symmetric chain steps taken in the current epoch. -/
  msgIndex : ℕ

/-- Record of one asymmetric Double Ratchet epoch execution. -/
structure EpochRecord (CKAMsg RootKey ChainKey MsgKey : Type) where
  /-- Zero-based epoch index. -/
  epoch : ℕ
  /-- Public CKA ratchet message sent during this epoch. -/
  ratchetMsg : CKAMsg
  /-- Root key derived by the sender after this epoch. -/
  senderRootKey : RootKey
  /-- Chain key derived by the sender after this epoch. -/
  senderChainKey : ChainKey
  /-- Epoch message key derived by the sender. -/
  senderMsgKey : MsgKey
  /-- Root key derived by the receiver, or `none` if CKA rejected. -/
  receiverRootKey : Option RootKey
  /-- Chain key derived by the receiver, or `none` if CKA rejected. -/
  receiverChainKey : Option ChainKey
  /-- Epoch message key derived by the receiver, or `none` if CKA rejected. -/
  receiverMsgKey : Option MsgKey

/-- Transcript of a multi-epoch Double Ratchet execution. -/
structure RatchetTranscript (CKAMsg RootKey ChainKey MsgKey : Type) where
  /-- Chronological list of epoch records. -/
  records : List (EpochRecord CKAMsg RootKey ChainKey MsgKey)
  /-- Final completed epoch count. -/
  finalEpoch : ℕ

namespace DoubleRatchetScheme

variable {SendState RecvState CKAMsg CKAKey RootKey ChainKey MsgKey : Type}
variable (S : DoubleRatchetScheme SendState RecvState CKAMsg CKAKey RootKey ChainKey MsgKey)

section SymmetricChain

variable {CSt : Type}

/-- Advance one symmetric chain ratchet step, deriving a message key and incrementing `msgIndex`. -/
def symmetricStep (st : DoubleRatchetState CSt RootKey ChainKey) :
    DoubleRatchetState CSt RootKey ChainKey × MsgKey :=
  let stepOut := S.chainKDF st.chainKey
  (⟨st.ckaState, st.rootKey, stepOut.1, st.epoch, st.msgIndex + 1⟩, stepOut.2)

/-- Advance `k` symmetric chain steps, returning the updated state and `k` derived message keys. -/
def symmetricChain : ℕ → DoubleRatchetState CSt RootKey ChainKey →
    DoubleRatchetState CSt RootKey ChainKey × List MsgKey
  | 0, st => (st, [])
  | k + 1, st =>
    let step1 := S.symmetricStep st
    let rest := symmetricChain k step1.1
    (rest.1, step1.2 :: rest.2)

/-- Zero symmetric chain steps leave the state unchanged with no message keys. -/
@[simp, scoped grind =]
theorem symmetricChain_zero (st : DoubleRatchetState CSt RootKey ChainKey) :
    S.symmetricChain 0 st = (st, []) := by rfl

/-- Advancing `k` symmetric chain steps yields exactly `k` message keys. -/
@[simp, scoped grind =]
theorem length_symmetricChain (k : ℕ) (st : DoubleRatchetState CSt RootKey ChainKey) :
    (S.symmetricChain k st).2.length = k := by
  induction k generalizing st with
  | zero => rfl
  | succ k ih => simp only [symmetricChain, List.length_cons, ih]

/-- Advancing `k` symmetric chain steps increments `msgIndex` by `k`. -/
@[simp, scoped grind =]
theorem msgIndex_symmetricChain (k : ℕ) (st : DoubleRatchetState CSt RootKey ChainKey) :
    (S.symmetricChain k st).1.msgIndex = st.msgIndex + k := by
  induction k generalizing st with
  | zero => simp [symmetricChain]
  | succ k ih =>
    simp only [symmetricChain, symmetricStep, ih]
    omega

end SymmetricChain

/-- **Symmetric chain consistency**: two parties holding the same `chainKey` derive identical
message-key sequences of any length `k`, and end with equal chain keys. -/
theorem symmetricChain_agree {CSt₁ CSt₂ : Type} (k : ℕ)
    (st₁ : DoubleRatchetState CSt₁ RootKey ChainKey)
    (st₂ : DoubleRatchetState CSt₂ RootKey ChainKey) (hck : st₁.chainKey = st₂.chainKey) :
    (S.symmetricChain k st₁).2 = (S.symmetricChain k st₂).2 ∧
      (S.symmetricChain k st₁).1.chainKey = (S.symmetricChain k st₂).1.chainKey := by
  induction k generalizing st₁ st₂ with
  | zero => exact ⟨rfl, hck⟩
  | succ k ih =>
    simp only [symmetricChain, symmetricStep, hck]
    have hstep := ih ⟨st₁.ckaState, st₁.rootKey, (S.chainKDF st₂.chainKey).1, st₁.epoch,
      st₁.msgIndex + 1⟩ ⟨st₂.ckaState, st₂.rootKey, (S.chainKDF st₂.chainKey).1, st₂.epoch,
      st₂.msgIndex + 1⟩ rfl
    exact ⟨congrArg _ hstep.1, hstep.2⟩

/-- Sample synchronized initial sender and receiver Double Ratchet states. -/
def initStates :
    ProbComp (DoubleRatchetState SendState RootKey ChainKey ×
      DoubleRatchetState RecvState RootKey ChainKey) := do
  let (s0, r0) ← S.cka.init
  let rk0 ← S.initRootKey
  let ck0 := S.initChainKey rk0
  return (⟨s0, rk0, ck0, 0, 0⟩, ⟨r0, rk0, ck0, 0, 0⟩)

/-- Execute one asymmetric Double Ratchet epoch, advancing `CKA`, updating both parties' root and
chain keys via `rootKDF`, resetting `msgIndex := 0`, and swapping sender/receiver roles. -/
def asymmetricStep (senderSt : DoubleRatchetState SendState RootKey ChainKey)
    (receiverSt : DoubleRatchetState RecvState RootKey ChainKey) :
    ProbComp (Option (DoubleRatchetState SendState RootKey ChainKey ×
      DoubleRatchetState RecvState RootKey ChainKey) ×
      EpochRecord CKAMsg RootKey ChainKey MsgKey) := do
  let (nextRecvCKA, msg, sCKAKey) ← S.cka.send senderSt.ckaState
  let sOut := S.rootKDF senderSt.rootKey sCKAKey
  match S.cka.receive receiverSt.ckaState msg with
  | none => return (none, ⟨senderSt.epoch, msg, sOut.nextRootKey, sOut.nextChainKey,
      sOut.epochMsgKey, none, none, none⟩)
  | some (nextSendCKA, rCKAKey) =>
    let rOut := S.rootKDF receiverSt.rootKey rCKAKey
    return (some (⟨nextSendCKA, rOut.nextRootKey, rOut.nextChainKey, receiverSt.epoch + 1, 0⟩,
        ⟨nextRecvCKA, sOut.nextRootKey, sOut.nextChainKey, senderSt.epoch + 1, 0⟩),
      ⟨senderSt.epoch, msg, sOut.nextRootKey, sOut.nextChainKey, sOut.epochMsgKey,
        some rOut.nextRootKey, some rOut.nextChainKey, some rOut.epochMsgKey⟩)

/-- Run `numEpochs` alternating asymmetric Double Ratchet epochs from `(senderSt, receiverSt)`. -/
def runFrom : ℕ → DoubleRatchetState SendState RootKey ChainKey →
    DoubleRatchetState RecvState RootKey ChainKey →
    ProbComp (Option (DoubleRatchetState SendState RootKey ChainKey ×
      DoubleRatchetState RecvState RootKey ChainKey) ×
      RatchetTranscript CKAMsg RootKey ChainKey MsgKey)
  | 0, sSt, rSt => pure (some (sSt, rSt), ⟨[], sSt.epoch⟩)
  | k + 1, sSt, rSt => do
    let (nextOpt, rec) ← S.asymmetricStep sSt rSt
    match nextOpt with
    | none => return (none, ⟨[rec], sSt.epoch⟩)
    | some (nextS, nextR) =>
      let (finalOpt, tr) ← runFrom k nextS nextR
      return (finalOpt, ⟨rec :: tr.records, tr.finalEpoch⟩)

/-- Running zero asymmetric epochs leaves the states unchanged with an empty transcript. -/
@[simp, scoped grind =]
theorem runFrom_zero (sSt : DoubleRatchetState SendState RootKey ChainKey)
    (rSt : DoubleRatchetState RecvState RootKey ChainKey) :
    S.runFrom 0 sSt rSt = pure (some (sSt, rSt), ⟨[], sSt.epoch⟩) := by rfl

/-- Run `numEpochs` alternating asymmetric Double Ratchet epochs from freshly initialized
states. -/
def runEpochs (numEpochs : ℕ) :
    ProbComp (Option (DoubleRatchetState SendState RootKey ChainKey ×
      DoubleRatchetState RecvState RootKey ChainKey) ×
      RatchetTranscript CKAMsg RootKey ChainKey MsgKey) := do
  let (s0, r0) ← S.initStates
  S.runFrom numEpochs s0 r0

/-- A Double Ratchet scheme is correct if across any number of alternating epochs, no receiver
step rejects and every epoch record has agreeing sender and receiver keys. -/
@[expose] def Correct : Prop :=
  ∀ numEpochs finalOpt tr,
    (finalOpt, tr) ∈ (ProbComp.eval (S.runEpochs numEpochs)).support →
      finalOpt.isSome = true ∧ tr.records.length = numEpochs ∧ tr.finalEpoch = numEpochs ∧
      ∀ rec ∈ tr.records,
        rec.receiverRootKey = some rec.senderRootKey ∧
        rec.receiverChainKey = some rec.senderChainKey ∧
        rec.receiverMsgKey = some rec.senderMsgKey

private theorem runFrom_correct_of_ckaInv (Inv : SendState → RecvState → Prop)
    (hstep : ∀ s r, Inv s r → ∀ nextR msg key,
      (nextR, msg, key) ∈ (ProbComp.eval (S.cka.send s)).support →
        ∃ nextS, S.cka.receive r msg = some (nextS, key) ∧ Inv nextS nextR) :
    ∀ numEpochs sSt rSt, Inv sSt.ckaState rSt.ckaState →
      sSt.rootKey = rSt.rootKey → sSt.epoch = rSt.epoch →
      ∀ finalOpt tr,
        (finalOpt, tr) ∈ (ProbComp.eval (S.runFrom numEpochs sSt rSt)).support →
          finalOpt.isSome = true ∧ tr.records.length = numEpochs ∧
          tr.finalEpoch = sSt.epoch + numEpochs ∧
          ∀ rec ∈ tr.records,
            rec.receiverRootKey = some rec.senderRootKey ∧
            rec.receiverChainKey = some rec.senderChainKey ∧
            rec.receiverMsgKey = some rec.senderMsgKey
  | 0, _, _, _, _, _, _, _, hmem => by
    supp_cases hmem [runFrom_zero]
    exact ⟨rfl, rfl, by simp, fun _ h => nomatch h⟩
  | k + 1, _, _, hinv, hrk, hep, finalOpt, _, hmem => by
    supp_cases hmem [runFrom, asymmetricStep] with
      ⟨⟨nextOpt, rec⟩, ⟨⟨nextR, msg, key⟩, hsend, hmatch⟩, hrest⟩
    obtain ⟨nextS, hrecv, hinvNext⟩ := hstep _ _ hinv nextR msg key hsend
    rw [hrecv] at hmatch
    supp_cases hmatch
    supp_cases hrest with ⟨⟨_, trRest⟩, hrun, rfl, rfl⟩
    obtain ⟨hsome, hlen, hfin, hrecs⟩ :=
      runFrom_correct_of_ckaInv Inv hstep k _ _ hinvNext (by rw [hrk]) (by simp [hep]) finalOpt
        trRest hrun
    refine ⟨hsome, by simp [hlen], ?_, fun r hr =>
      (List.mem_cons.mp hr).elim (fun h => h ▸ by simp [hrk]) (hrecs r)⟩
    dsimp only at hfin ⊢
    omega

/-- Prove `DoubleRatchetScheme.Correct` from an invariant `Inv` on synchronized CKA states. -/
theorem correct_of_ckaInv (Inv : SendState → RecvState → Prop)
    (hinit : ∀ s r, (s, r) ∈ (ProbComp.eval S.cka.init).support → Inv s r)
    (hstep : ∀ s r, Inv s r → ∀ nextR msg key,
      (nextR, msg, key) ∈ (ProbComp.eval (S.cka.send s)).support →
        ∃ nextS, S.cka.receive r msg = some (nextS, key) ∧ Inv nextS nextR) :
    S.Correct := by
  intro numEpochs finalOpt tr hmem
  supp_cases hmem [runEpochs, initStates] with
    ⟨⟨s0, r0⟩, ⟨⟨s, r⟩, hsr, rk0, _, hinitEq⟩, hrun⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hinitEq
  simpa using runFrom_correct_of_ckaInv S Inv hstep numEpochs _ _ (hinit s r hsr) rfl rfl
    finalOpt tr hrun

/-- Construct a `DoubleRatchetScheme` from a `KEM` and explicit root/chain KDFs. -/
def ofKEM {PK SK CT K RootKey ChainKey MsgKey : Type} (E : KEM PK SK CT K)
    (initRootKey : ProbComp RootKey) (initChainKey : RootKey → ChainKey)
    (rootKDF : RootKey → K → RootKDFOutput RootKey ChainKey MsgKey)
    (chainKDF : ChainKey → ChainKey × MsgKey) :
    DoubleRatchetScheme (KEMSendState PK) (KEMRecvState SK) (KEMCKAMsg PK CT) K
      RootKey ChainKey MsgKey :=
  ⟨kemCKA E, initRootKey, initChainKey, rootKDF, chainKDF⟩

/-- **Multi-epoch KEM Double Ratchet correctness**: for any correct KEM `E`, the Double Ratchet
built from `kemCKA E` agrees on root, chain, and message keys across every epoch. -/
theorem ofKEM_correct {PK SK CT K RootKey ChainKey MsgKey : Type} {E : KEM PK SK CT K}
    (hE : E.Correct) (initRootKey : ProbComp RootKey) (initChainKey : RootKey → ChainKey)
    (rootKDF : RootKey → K → RootKDFOutput RootKey ChainKey MsgKey)
    (chainKDF : ChainKey → ChainKey × MsgKey) :
    (ofKEM E initRootKey initChainKey rootKDF chainKDF).Correct := by
  refine correct_of_ckaInv _ (fun s r => (s.peerPublicKey, r.ownSecretKey) ∈
    (ProbComp.eval E.keyGen).support) (fun s r hsr => ?_) (fun s r hinv nextR msg key hsend => ?_)
  · supp_cases hsr [ofKEM, kemCKA] with ⟨⟨pk, sk⟩, hks, rfl, rfl⟩
    exact hks
  · supp_cases hsend [ofKEM, kemCKA] with ⟨⟨ct, k⟩, hct, ⟨nextPK, nextSK⟩, hnext, rfl, rfl, rfl⟩
    exact ⟨⟨nextPK⟩, by simp [ofKEM, kemCKA, hE _ hinv _ hct], hnext⟩

end DoubleRatchetScheme

/-! ### Word-Level Double Ratchet, Views, Bridges, and Computational Security -/

/-- Derive a labeled root-KDF output from `(rootKey, ckaKey)` via XOR-combined PRF evaluation. -/
def wordDerive (kdf : List Bool → List Bool → List Bool) (n : ℕ)
    (rootKey ckaKey tag : List Bool) : List Bool :=
  kdf (BitString.listXor n [rootKey, ckaKey]) tag

/-- Word-level `DoubleRatchetScheme` at security parameter `n` built from `Encryption.wordKEM`
and `wordDerive`, matching `wordFSRealGame` and `wordPCSRealGame`. -/
noncomputable def wordDoubleRatchet
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (kdf : List Bool → List Bool → List Bool) (n : ℕ) :
    DoubleRatchetScheme (KEMSendState (List Bool)) (KEMRecvState (List Bool))
      (KEMCKAMsg (List Bool) (List Bool)) (List Bool) (List Bool) (List Bool) (List Bool) :=
  DoubleRatchetScheme.ofKEM (wordKEM keyGen encaps decaps n)
    (BitString.sampleList n)
    (fun rk => kdf rk [false, true])
    (fun rk ckaKey =>
      ⟨wordDerive kdf n rk ckaKey [false, false],
       wordDerive kdf n rk ckaKey [false, true],
       wordDerive kdf n rk ckaKey [true, false]⟩)
    (fun ck => (kdf ck [false, true], kdf ck [true, false]))

/-- **Word-level Double Ratchet correctness**: `wordDoubleRatchet` satisfies full multi-epoch
`DoubleRatchetScheme.Correct` whenever `wordKEM keyGen encaps decaps n` is correct. -/
theorem wordDoubleRatchet_correct
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {decaps : ℕ → List Bool → List Bool → Option (List Bool)}
    (kdf : List Bool → List Bool → List Bool) (n : ℕ)
    (hKEM : (wordKEM keyGen encaps decaps n).Correct) :
    (wordDoubleRatchet keyGen encaps decaps kdf n).Correct :=
  DoubleRatchetScheme.ofKEM_correct hKEM _ _ _ _

/-- Adversary view in the word-level Double Ratchet Forward Secrecy game. -/
structure WordFSView where
  /-- Epoch-`0` KEM public key. -/
  pk0 : List Bool
  /-- Epoch-`0` KEM ciphertext. -/
  ct0 : List Bool
  /-- Epoch-`1` KEM public key advertised in epoch `0`. -/
  pk1 : List Bool
  /-- Compromised epoch-`1` KEM secret key. -/
  sk1 : List Bool
  /-- Compromised epoch-`1` root key. -/
  rk1 : List Bool
  /-- Compromised epoch-`1` symmetric chain key. -/
  ck1 : List Bool
  /-- Real or uniform challenge epoch-`0` message key. -/
  challengeKey : List Bool

/-- Encoding of `WordFSView` as the framed tuple of its fields. -/
enc_structure encWordFSView : WordFSView where
  pk0 : encBits, ct0 : encBits, pk1 : encBits, sk1 : encBits,
  rk1 : encBits, ck1 : encBits, challengeKey : encBits

/-- Typed adversary for the word-level Double Ratchet Forward Secrecy games. -/
abbrev WordFSAdversary : Type := ℕ → WordFSView → ProbComp Bool

/-- Uniform strict PPT admissibility for `WordFSAdversary` on `(1ⁿ, view)`. -/
@[expose] def WordFSAdversary.IsPPT (A : WordFSAdversary) : Prop :=
  IsPPTOn (encProd encUnary encWordFSView) encBool (fun p => A p.1 p.2)

/-- Adversary view in the word-level Double Ratchet 1-Epoch PCS healing game. -/
structure WordPCSView where
  /-- Compromised epoch-`0` KEM public key. -/
  pk0 : List Bool
  /-- Compromised epoch-`0` KEM secret key. -/
  sk0 : List Bool
  /-- Compromised epoch-`0` root key. -/
  rk0 : List Bool
  /-- Compromised epoch-`0` symmetric chain key. -/
  ck0 : List Bool
  /-- Epoch-`0` KEM ciphertext. -/
  ct0 : List Bool
  /-- Epoch-`1` KEM public key advertised in epoch `0`. -/
  pk1 : List Bool
  /-- Healing epoch-`1` KEM ciphertext. -/
  ct1 : List Bool
  /-- Epoch-`2` KEM public key advertised in epoch `1`. -/
  pk2 : List Bool
  /-- Real or uniform challenge epoch-`1` message key. -/
  challengeKey : List Bool

/-- Encoding of `WordPCSView` as the framed tuple of its fields. -/
enc_structure encWordPCSView : WordPCSView where
  pk0 : encBits, sk0 : encBits, rk0 : encBits, ck0 : encBits, ct0 : encBits,
  pk1 : encBits, ct1 : encBits, pk2 : encBits, challengeKey : encBits

/-- Typed adversary for the word-level Double Ratchet 1-Epoch PCS healing games. -/
abbrev WordPCSAdversary : Type := ℕ → WordPCSView → ProbComp Bool

/-- Uniform strict PPT admissibility for `WordPCSAdversary` on `(1ⁿ, view)`. -/
@[expose] def WordPCSAdversary.IsPPT (A : WordPCSAdversary) : Prop :=
  IsPPTOn (encProd encUnary encWordPCSView) encBool (fun p => A p.1 p.2)

section WordLevel

variable (keyGen : ℕ → ProbComp (List Bool × List Bool))
variable (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
variable (kdf : List Bool → List Bool → List Bool)

/-- Word-level Forward Secrecy real game: leaks epoch-`1` state `(pk₁, sk₁, rk₁, ck₁)` after
erasing `rk₀`, and challenges epoch `0`'s real message key. -/
noncomputable def wordFSRealGame (A : WordFSAdversary) (n : ℕ) : ProbComp Bool := do
  let (pk0, _) ← keyGen n
  let rk0 ← BitString.sampleList n
  let (ckaKey0, ct0) ← encaps n pk0
  let (pk1, sk1) ← keyGen n
  let rk1 := wordDerive kdf n rk0 ckaKey0 [false, false]
  let ck1 := wordDerive kdf n rk0 ckaKey0 [false, true]
  A n ⟨pk0, ct0, pk1, sk1, rk1, ck1, wordDerive kdf n rk0 ckaKey0 [true, false]⟩

/-- Word-level Forward Secrecy ideal game: replaces epoch `0`'s message key with an independent
uniform `n`-bit string. -/
noncomputable def wordFSIdealGame (A : WordFSAdversary) (n : ℕ) : ProbComp Bool := do
  let (pk0, _) ← keyGen n
  let rk0 ← BitString.sampleList n
  let (ckaKey0, ct0) ← encaps n pk0
  let (pk1, sk1) ← keyGen n
  let rk1 := wordDerive kdf n rk0 ckaKey0 [false, false]
  let ck1 := wordDerive kdf n rk0 ckaKey0 [false, true]
  let mkIdeal ← BitString.sampleList n
  A n ⟨pk0, ct0, pk1, sk1, rk1, ck1, mkIdeal⟩

/-- **Typed-to-word Forward Secrecy bridge**: whenever `wordKEM keyGen encaps decaps n` is
correct, running `wordDoubleRatchet`'s `initStates` and one `asymmetricStep` and presenting the
epoch-`1` compromised state with epoch `0`'s transcript and message key has the exact same law as
`wordFSRealGame`. -/
theorem eval_wordFSRealGame_eq_run
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (A : WordFSAdversary) (n : ℕ) (hKEM : (wordKEM keyGen encaps decaps n).Correct) :
    ProbComp.eval (wordFSRealGame keyGen encaps kdf A n) =
      ProbComp.eval (do
        let S := wordDoubleRatchet keyGen encaps decaps kdf n
        let (s0, r0) ← S.initStates
        let (opt1, rec0) ← S.asymmetricStep s0 r0
        match opt1 with
        | none => return false
        | some (_, r1) =>
          A n ⟨s0.ckaState.peerPublicKey, rec0.ratchetMsg.ciphertext,
            rec0.ratchetMsg.nextPublicKey, r1.ckaState.ownSecretKey,
            r1.rootKey, r1.chainKey, rec0.senderMsgKey⟩) := by
  simp only [wordFSRealGame, wordDoubleRatchet, DoubleRatchetScheme.ofKEM,
    DoubleRatchetScheme.initStates, DoubleRatchetScheme.asymmetricStep, kemCKA, wordKEM,
    Prod.fst_swap, Prod.snd_swap, pmf_norm, BitString.eval_sampleList]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun keys0 hkeys0 => ?_
  refine congrArg _ (funext fun rk0 => ?_)
  refine Probability.PMF.bind_congr_on_support _ _ _ fun enc0 henc0 => ?_
  have hencSwap : (enc0.2, enc0.1) ∈ (ProbComp.eval (Prod.swap <$> encaps n keys0.1)).support := by
    simp only [ProbComp.eval_map, PMF.mem_support_map_iff]
    exact ⟨enc0, henc0, rfl⟩
  have hdec : decaps n keys0.2 enc0.2 = some enc0.1 := hKEM keys0 hkeys0 (enc0.2, enc0.1) hencSwap
  simp only [hdec, Option.map_some, pmf_norm]

/-- Word-level 1-Epoch PCS real game: compromises full epoch-`0` state `(pk₀, sk₀, rk₀, ck₀)`,
executes one uncorrupted healing ratchet epoch, and challenges epoch `1`'s real message key. -/
noncomputable def wordPCSRealGame (A : WordPCSAdversary) (n : ℕ) : ProbComp Bool := do
  let (pk0, sk0) ← keyGen n
  let rk0 ← BitString.sampleList n
  let (ckaKey0, ct0) ← encaps n pk0
  let (pk1, _) ← keyGen n
  let (ckaKey1, ct1) ← encaps n pk1
  let (pk2, _) ← keyGen n
  let rk1 := wordDerive kdf n rk0 ckaKey0 [false, false]
  A n ⟨pk0, sk0, rk0, kdf rk0 [false, true], ct0, pk1, ct1, pk2,
    wordDerive kdf n rk1 ckaKey1 [true, false]⟩

/-- Word-level 1-Epoch PCS ideal game: replaces epoch `1`'s message key with an independent
uniform `n`-bit string. -/
noncomputable def wordPCSIdealGame (A : WordPCSAdversary) (n : ℕ) : ProbComp Bool := do
  let (pk0, sk0) ← keyGen n
  let rk0 ← BitString.sampleList n
  let (_, ct0) ← encaps n pk0
  let (pk1, _) ← keyGen n
  let (_, ct1) ← encaps n pk1
  let (pk2, _) ← keyGen n
  let mkIdeal ← BitString.sampleList n
  A n ⟨pk0, sk0, rk0, kdf rk0 [false, true], ct0, pk1, ct1, pk2, mkIdeal⟩

/-- **Typed-to-word 1-Epoch PCS bridge**: whenever `wordKEM keyGen encaps decaps n` is correct,
running `wordDoubleRatchet`'s `initStates` followed by two `asymmetricStep`s and projecting the
compromised epoch-`0` state, both ratchet messages, and epoch `1`'s message key has the exact
same law as `wordPCSRealGame`. -/
theorem eval_wordPCSRealGame_eq_run
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (A : WordPCSAdversary) (n : ℕ) (hKEM : (wordKEM keyGen encaps decaps n).Correct) :
    ProbComp.eval (wordPCSRealGame keyGen encaps kdf A n) =
      ProbComp.eval (do
        let S := wordDoubleRatchet keyGen encaps decaps kdf n
        let (s0, r0) ← S.initStates
        let (opt1, rec0) ← S.asymmetricStep s0 r0
        match opt1 with
        | none => return false
        | some (s1, r1) =>
          let (_, rec1) ← S.asymmetricStep s1 r1
          A n ⟨s0.ckaState.peerPublicKey, r0.ckaState.ownSecretKey, s0.rootKey, s0.chainKey,
            rec0.ratchetMsg.ciphertext, rec0.ratchetMsg.nextPublicKey,
            rec1.ratchetMsg.ciphertext, rec1.ratchetMsg.nextPublicKey, rec1.senderMsgKey⟩) := by
  simp only [wordPCSRealGame, wordDoubleRatchet, DoubleRatchetScheme.ofKEM,
    DoubleRatchetScheme.initStates, DoubleRatchetScheme.asymmetricStep, kemCKA, wordKEM,
    Prod.fst_swap, Prod.snd_swap, pmf_norm, BitString.eval_sampleList]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun keys0 hkeys0 => ?_
  refine congrArg _ (funext fun rk0 => ?_)
  refine Probability.PMF.bind_congr_on_support _ _ _ fun enc0 henc0 => ?_
  have henc0' : (enc0.2, enc0.1) ∈ (ProbComp.eval (Prod.swap <$> encaps n keys0.1)).support := by
    simp only [ProbComp.eval_map, PMF.mem_support_map_iff]
    exact ⟨enc0, henc0, rfl⟩
  have hdec0 : decaps n keys0.2 enc0.2 = some enc0.1 := hKEM keys0 hkeys0 (enc0.2, enc0.1) henc0'
  simp only [hdec0, Option.map_some, Prod.fst_swap, Prod.snd_swap, pmf_norm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun keys1 hkeys1 => ?_
  refine Probability.PMF.bind_congr_on_support _ _ _ fun enc1 henc1 => ?_
  have henc1' : (enc1.2, enc1.1) ∈ (ProbComp.eval (Prod.swap <$> encaps n keys1.1)).support := by
    simp only [ProbComp.eval_map, PMF.mem_support_map_iff]
    exact ⟨enc1, henc1, rfl⟩
  have hdec1 : decaps n keys1.2 enc1.2 = some enc1.1 := hKEM keys1 hkeys1 (enc1.2, enc1.1) henc1'
  simp only [hdec1, Option.map_some, pmf_norm]

/-- Explicit KEM IND-CPA reduction for word-level 1-Epoch PCS healing. -/
noncomputable def wordPCSToKEMDistinguisher (A : WordPCSAdversary) :
    Distinguisher := fun n challenge => do
  let pk1 := undelimit challenge
  let rest := dropDelimited challenge
  let (pk0, sk0) ← keyGen n
  let rk0 ← BitString.sampleList n
  let (ckaKey0, ct0) ← encaps n pk0
  let (pk2, _) ← keyGen n
  let rk1 := wordDerive kdf n rk0 ckaKey0 [false, false]
  A n ⟨pk0, sk0, rk0, kdf rk0 [false, true], ct0, pk1, dropDelimited rest, pk2,
    wordDerive kdf n rk1 (undelimit rest) [true, false]⟩

/-- `wordPCSToKEMDistinguisher` is uniform strict PPT whenever `keyGen`, `encaps`, `kdf`, and `A`
are. -/
theorem isPPT_wordPCSToKEMDistinguisher {keyGen encaps kdf}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2))
    (hkdf : ComputableInPolyTime (fun p : List Bool × List Bool => kdf p.1 p.2)
      (encProd encBits encBits) encBits)
    {A : WordPCSAdversary} (hA : A.IsPPT) :
    IsPPT encBool (wordPCSToKEMDistinguisher keyGen encaps kdf A) := by
  dsimp only [WordPCSAdversary.IsPPT] at hA
  realize_ppt [wordPCSToKEMDistinguisher, wordDerive]

private noncomputable def wordFSGame (useIdeal : Bool) (A : WordFSAdversary) (n : ℕ) :
    ProbComp Bool :=
  if useIdeal then wordFSIdealGame keyGen encaps kdf A n
  else wordFSRealGame keyGen encaps kdf A n

private noncomputable def wordFSPostproc (useIdeal : Bool) (A : WordFSAdversary) :
    Distinguisher := fun n triple => do
  let rk1 := triple.take n
  let rest := triple.drop n
  let mk0 ← if useIdeal then BitString.sampleList n else pure (rest.drop n)
  let (pk0, _) ← keyGen n
  let (_, ct0) ← encaps n pk0
  let (pk1, sk1) ← keyGen n
  A n ⟨pk0, ct0, pk1, sk1, rk1, rest.take n, mk0⟩

private theorem isPPT_wordFSPostproc {keyGen encaps}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2))
    (useIdeal : Bool) {A : WordFSAdversary} (hA : A.IsPPT) :
    IsPPT encBool (wordFSPostproc keyGen encaps useIdeal A) := by
  dsimp only [WordFSAdversary.IsPPT] at hA
  cases useIdeal <;> realize_ppt [wordFSPostproc]

private theorem eval_wordFSGame_eq_prg {kdf}
    (hlen : ∀ key query, query.length = 2 → (kdf key query).length = key.length)
    (useIdeal : Bool) (A : WordFSAdversary) (n : ℕ) :
    ProbComp.eval (wordFSGame keyGen encaps kdf useIdeal A n) =
      distinguishingGame (generatorEnsemble (prgFromPRF kdf (fun _ => 3) (fun _ => 2)
        (fun _ => threeTwoBitTags)) n) (wordFSPostproc keyGen encaps useIdeal A n) := by
  let tail (keys enc : List Bool × List Bool) (rk ck mk : List Bool) : PMF Bool :=
    (ProbComp.eval (keyGen n)).bind fun nk =>
      if useIdeal then
        (BitString.uniformList n).bind fun m =>
          ProbComp.eval (A n ⟨keys.1, enc.2, nk.1, nk.2, rk, ck, m⟩)
      else ProbComp.eval (A n ⟨keys.1, enc.2, nk.1, nk.2, rk, ck, mk⟩)
  trans ((ProbComp.eval (keyGen n)).bind fun keys => (ProbComp.eval (encaps n keys.1)).bind
      fun enc => (BitString.uniformList n).bind fun seed =>
        tail keys enc (kdf seed [false, false]) (kdf seed [false, true]) (kdf seed [true, false]))
  · trans ((ProbComp.eval (keyGen n)).bind fun keys => (ProbComp.eval (encaps n keys.1)).bind
        fun enc => (BitString.uniformList n).bind fun rk0 =>
          tail keys enc (wordDerive kdf n rk0 enc.1 [false, false])
            (wordDerive kdf n rk0 enc.1 [false, true]) (wordDerive kdf n rk0 enc.1 [true, false]))
    · cases useIdeal <;>
        (simp only [tail, wordFSGame, wordFSRealGame, wordFSIdealGame, Bool.false_eq_true,
           ↓reduceIte, pmf_norm, BitString.eval_sampleList]
         pmf_swap)
    · exact congrArg _ (funext fun keys => congrArg _ (funext fun enc =>
        BitString.uniformList_bind_listXor_left n enc.1 fun seed =>
          tail keys enc (kdf seed [false, false]) (kdf seed [false, true])
            (kdf seed [true, false])))
  · symm
    have hpost (seed : List Bool) (hseed : seed ∈ (BitString.uniformList n).support) :
        ProbComp.eval (wordFSPostproc keyGen encaps useIdeal A n
          (prgFromPRF kdf (fun _ => 3) (fun _ => 2) (fun _ => threeTwoBitTags) seed)) =
          (ProbComp.eval (keyGen n)).bind fun keys => (ProbComp.eval (encaps n keys.1)).bind
            fun enc => tail keys enc (kdf seed [false, false]) (kdf seed [false, true])
              (kdf seed [true, false]) := by
      obtain ⟨h0, h1, h2⟩ := prgFromPRF_threeTwoBitTags_split hlen
        (BitString.length_of_mem_support_uniformList hseed)
      cases useIdeal
      · simp only [tail, wordFSPostproc, Bool.false_eq_true, ↓reduceIte, pmf_norm, h0, h1, h2]
      · simp only [tail, wordFSPostproc, ↓reduceIte, pmf_norm, BitString.eval_sampleList, h0, h1]
        pmf_swap
    simp only [distinguishingGame_eq_bind, generatorEnsemble, pmf_norm]
    exact (Probability.PMF.bind_congr_on_support _ _ _ hpost).trans (by pmf_swap)

private theorem eval_wordFSPostproc_uniform_eq (A : WordFSAdversary) (n : ℕ) :
    distinguishingGame (BitString.uniformList (3 * n)) (wordFSPostproc keyGen encaps false A n) =
    distinguishingGame (BitString.uniformList (3 * n)) (wordFSPostproc keyGen encaps true A n) := by
  let f (rk1 ck1 mk0 : List Bool) : PMF Bool :=
    (ProbComp.eval (keyGen n)).bind fun keys => (ProbComp.eval (encaps n keys.1)).bind fun enc =>
      (ProbComp.eval (keyGen n)).bind fun nk =>
        ProbComp.eval (A n ⟨keys.1, enc.2, nk.1, nk.2, rk1, ck1, mk0⟩)
  simp only [distinguishingGame_eq_bind, wordFSPostproc, Bool.false_eq_true, ↓reduceIte,
    pmf_norm, BitString.eval_sampleList]
  rw [show 3 * n = n + (n + n) by omega,
    BitString.uniformList_bind_split3 n n n f,
    BitString.uniformList_bind_split3 n n n
      (fun rk1 ck1 _ => (BitString.uniformList n).bind (f rk1 ck1))]
  simp only [PMF.bind_const]

/-- **Asymptotic computational Forward Secrecy of `wordDoubleRatchet`**: under
`PseudorandomFunctionOver (fun _ => 2) id kdf` alone (requiring no KEM security for epoch `0` since
the erased initial root key `rk₀` is uniform), compromising both parties' full epoch-`1` state
reveals negligible advantage on epoch `0`'s message key against every uniform strict PPT
`WordFSAdversary`. -/
theorem wordDoubleRatchet_forwardSecret {keyGen encaps kdf}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2))
    (hkdf : PseudorandomFunctionOver (fun _ => 2) id kdf) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (wordFSRealGame keyGen encaps kdf A n))
      (fun A n => ProbComp.eval (wordFSIdealGame keyGen encaps kdf A n))
      WordFSAdversary.IsPPT := by
  have hprg := indistinguishable_prgFromPRF hkdf (fun _ => threeTwoBitTags)
    (ComputableInPolyTime.const _) ComputableInPolyTime.id'
  have hstep (b : Bool) : Game.Indistinguishable
      (fun A n => ProbComp.eval (wordFSGame keyGen encaps kdf b A n))
      (fun A n => distinguishingGame (BitString.uniformList (3 * n))
        (wordFSPostproc keyGen encaps b A n)) WordFSAdversary.IsPPT := fun A hA =>
    (hprg _ (isPPT_wordFSPostproc hkeyGen hencaps b hA)).congr fun n => by
      dsimp only
      rw [eval_wordFSGame_eq_prg keyGen encaps hkdf.length_eq b A]
      rfl
  have hmid : Game.Indistinguishable
      (fun A n => distinguishingGame (BitString.uniformList (3 * n))
        (wordFSPostproc keyGen encaps false A n))
      (fun A n => distinguishingGame (BitString.uniformList (3 * n))
        (wordFSPostproc keyGen encaps true A n)) WordFSAdversary.IsPPT := fun A _ =>
    negligible_zero.congr fun n => by
      dsimp only
      rw [eval_wordFSPostproc_uniform_eq, Game.advantage_self]
  exact ((hstep false).trans hmid).trans (hstep true).symm

private noncomputable def wordPCSPostproc (A : WordPCSAdversary) : Distinguisher := fun n mk1 => do
  let (pk0, sk0) ← keyGen n
  let rk0 ← BitString.sampleList n
  let (_, ct0) ← encaps n pk0
  let (pk1, _) ← keyGen n
  let (_, ct1) ← encaps n pk1
  let (pk2, _) ← keyGen n
  A n ⟨pk0, sk0, rk0, kdf rk0 [false, true], ct0, pk1, ct1, pk2, mk1⟩

private theorem isPPT_wordPCSPostproc {keyGen encaps kdf}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2))
    (hkdf : ComputableInPolyTime (fun p : List Bool × List Bool => kdf p.1 p.2)
      (encProd encBits encBits) encBits)
    {A : WordPCSAdversary} (hA : A.IsPPT) :
    IsPPT encBool (wordPCSPostproc keyGen encaps kdf A) := by
  dsimp only [WordPCSAdversary.IsPPT] at hA
  realize_ppt [wordPCSPostproc]

private theorem eval_kemRealGame_wordPCSToKEM (A : WordPCSAdversary) (n : ℕ) :
    ProbComp.eval (kemRealGame keyGen encaps
      (wordPCSToKEMDistinguisher keyGen encaps kdf A) n) =
      ProbComp.eval (wordPCSRealGame keyGen encaps kdf A n) := by
  simp only [kemRealGame, kemRealGameWith, wordPCSToKEMDistinguisher, wordPCSRealGame,
    encKEMChallenge, encProd_apply, encBits_apply, undelimit_delimit_append,
    dropDelimited_delimit_append]
  pmf_swap

private theorem eval_kemIdealGame_wordPCSToKEM_eq_prg (A : WordPCSAdversary) (n : ℕ) :
    ProbComp.eval (kemIdealGame id keyGen encaps
      (wordPCSToKEMDistinguisher keyGen encaps kdf A) n) =
      distinguishingGame
        (generatorEnsemble (fun s => kdf s [true, false]) n)
        (wordPCSPostproc keyGen encaps kdf A n) := by
  simp only [kemIdealGame, kemIdealGameWith, kemRealGameWith, encKEMChallenge, encProd_apply,
    encBits_apply, id_eq, wordPCSToKEMDistinguisher, wordDerive, distinguishingGame_eq_bind,
    generatorEnsemble, wordPCSPostproc, undelimit_delimit_append, dropDelimited_delimit_append,
    pmf_norm, BitString.eval_sampleList]
  trans ((ProbComp.eval (keyGen n)).bind fun keys1 => (ProbComp.eval (encaps n keys1.1)).bind
      fun enc1 => (ProbComp.eval (keyGen n)).bind fun keys0 => (BitString.uniformList n).bind
        fun rk0 => (ProbComp.eval (encaps n keys0.1)).bind fun enc0 =>
          (BitString.uniformList n).bind fun seed => (ProbComp.eval (keyGen n)).bind fun keys2 =>
            ProbComp.eval (A n ⟨keys0.1, keys0.2, rk0, kdf rk0 [false, true], enc0.2,
              keys1.1, enc1.2, keys2.1, kdf seed [true, false]⟩))
  · trans ((ProbComp.eval (keyGen n)).bind fun keys1 => (ProbComp.eval (encaps n keys1.1)).bind
        fun enc1 => (ProbComp.eval (keyGen n)).bind fun keys0 => (BitString.uniformList n).bind
          fun rk0 => (ProbComp.eval (encaps n keys0.1)).bind fun enc0 =>
            (BitString.uniformList n).bind fun cka1 => (ProbComp.eval (keyGen n)).bind fun keys2 =>
              ProbComp.eval (A n ⟨keys0.1, keys0.2, rk0, kdf rk0 [false, true], enc0.2,
                keys1.1, enc1.2, keys2.1,
                kdf (BitString.listXor n [kdf (BitString.listXor n [rk0, enc0.1]) [false, false],
                  cka1]) [true, false]⟩))
    · pmf_swap
    · exact congrArg _ (funext fun keys1 => congrArg _ (funext fun enc1 => congrArg _ (funext
        fun keys0 => congrArg _ (funext fun rk0 => congrArg _ (funext fun enc0 =>
          BitString.uniformList_bind_listXor_right n
            (kdf (BitString.listXor n [rk0, enc0.1]) [false, false]) fun seed =>
              (ProbComp.eval (keyGen n)).bind fun keys2 =>
                ProbComp.eval (A n ⟨keys0.1, keys0.2, rk0, kdf rk0 [false, true], enc0.2,
                  keys1.1, enc1.2, keys2.1, kdf seed [true, false]⟩))))))
  · pmf_swap

private theorem eval_wordPCSPostproc_uniform_eq (A : WordPCSAdversary) (n : ℕ) :
    distinguishingGame (BitString.uniformList n)
      (wordPCSPostproc keyGen encaps kdf A n) =
    ProbComp.eval (wordPCSIdealGame keyGen encaps kdf A n) := by
  simp only [distinguishingGame_eq_bind, wordPCSPostproc, wordPCSIdealGame, pmf_norm,
    BitString.eval_sampleList]
  pmf_swap

/-- **Asymptotic computational 1-Epoch Post-Compromise Security (PCS) Healing**: under
`Encryption.KEMINDCPA` for `(keyGen, encaps)` and `PseudorandomFunctionOver (fun _ => 2) id kdf`,
after full compromise of both parties' epoch-`0` state `(pk₀, sk₀, rk₀, ck₀)`, performing a single
uncorrupted asymmetric CKA ratchet epoch of `wordDoubleRatchet` restores indistinguishability of
epoch `1`'s message key against every uniform strict PPT `WordPCSAdversary`. -/
theorem wordDoubleRatchet_pcsOneEpochSecure {keyGen encaps kdf}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2))
    (hkem : KEMINDCPA id keyGen encaps)
    (hkdf : PseudorandomFunctionOver (fun _ => 2) id kdf) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (wordPCSRealGame keyGen encaps kdf A n))
      (fun A n => ProbComp.eval (wordPCSIdealGame keyGen encaps kdf A n))
      WordPCSAdversary.IsPPT := by
  have hprf := indistinguishable_twoBitPRF hkdf true false
  refine Game.Indistinguishable.trans (middle := fun A n =>
    ProbComp.eval (kemIdealGame id keyGen encaps (wordPCSToKEMDistinguisher keyGen encaps kdf A) n))
    (fun A hA => (hkem _ (isPPT_wordPCSToKEMDistinguisher hkeyGen hencaps hkdf.polyTime hA)).congr
      fun n => by
        dsimp only
        rw [eval_kemRealGame_wordPCSToKEM])
    (fun A hA => (hprf _ (isPPT_wordPCSPostproc hkeyGen hencaps hkdf.polyTime hA)).congr
      fun n => by
        dsimp only
        rw [eval_kemIdealGame_wordPCSToKEM_eq_prg, eval_wordPCSPostproc_uniform_eq])

end WordLevel

/-! ### Typed 1-Epoch PCS Key-Recovery Experiment -/

/-- Adversary leakage in the 1-Epoch PCS key-recovery experiment (without the challenge key). -/
structure PCSLeakage (SendState RecvState CKAMsg RootKey ChainKey : Type) where
  /-- Compromised initial sender state at epoch `0`. -/
  leakedSenderState : DoubleRatchetState SendState RootKey ChainKey
  /-- Compromised initial receiver state at epoch `0`. -/
  leakedReceiverState : DoubleRatchetState RecvState RootKey ChainKey
  /-- Public CKA ratchet message from the compromised epoch `0`. -/
  epochZeroMsg : CKAMsg
  /-- Public CKA ratchet message from the uncorrupted healing epoch `1`. -/
  epochOneMsg : CKAMsg

/-- 1-Epoch PCS key-recovery experiment: attacker wins iff its output equals epoch `1`'s key. -/
def pcsKeyRecoveryExperiment {SendState RecvState CKAMsg CKAKey RootKey ChainKey MsgKey : Type}
    [DecidableEq MsgKey]
    (S : DoubleRatchetScheme SendState RecvState CKAMsg CKAKey RootKey ChainKey MsgKey)
    (A : PCSLeakage SendState RecvState CKAMsg RootKey ChainKey → ProbComp MsgKey) :
    Experiment := do
  let (s0, r0) ← S.initStates
  let (opt1, rec0) ← S.asymmetricStep s0 r0
  match opt1 with
  | none => return false
  | some (s1, r1) =>
    let (_, rec1) ← S.asymmetricStep s1 r1
    let guess ← A ⟨s0, r0, rec0.ratchetMsg, rec1.ratchetMsg⟩
    return decide (guess = rec1.senderMsgKey)

/-! ### Checked Non-Vacuity and Negative Attack Witnesses -/

private noncomputable def otpKEM (n : ℕ) :
    KEM (BitString n) (BitString n) (BitString n) (BitString n) where
  keyGen := do
    let pad ← ProbComp.uniform (BitString n)
    return (pad, pad)
  encaps pk := do
    let key ← ProbComp.uniform (BitString n)
    return (fun i => pk i ^^ key i, key)
  decaps sk ct := some (fun i => sk i ^^ ct i)

private example (n : ℕ) : (otpKEM n).Correct := by
  intro ⟨pk, sk⟩ hks ⟨ct, key⟩ hck
  supp_cases hks [otpKEM]
  supp_cases hck [otpKEM]
  simp only [otpKEM, Option.some.injEq]
  exact funext fun i => by cases sk i <;> cases key i <;> rfl

private def idealFSWitnessKDF (seed tag : List Bool) : List Bool :=
  if tag = [true, false] then seed else []

-- Non-vacuity witness for `wordFSRealGame`: exact `Game.advantage = 0` for all adversaries.
private example (A : WordFSAdversary) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (wordFSRealGame idealWordKeyGen idealWordEncaps idealFSWitnessKDF A n))
      (ProbComp.eval (wordFSIdealGame idealWordKeyGen idealWordEncaps idealFSWitnessKDF A n)) =
      0 := by
  suffices ProbComp.eval (wordFSRealGame idealWordKeyGen idealWordEncaps idealFSWitnessKDF A n) =
      ProbComp.eval (wordFSIdealGame idealWordKeyGen idealWordEncaps idealFSWitnessKDF A n) by
    rw [this, Game.advantage_self]
  simp only [wordFSRealGame, wordFSIdealGame, wordDerive, idealFSWitnessKDF, idealWordEncaps,
    ↓reduceIte, ite_eq_right (by decide : ([false, false] : List Bool) ≠ [true, false]),
    ite_eq_right (by decide : ([false, true] : List Bool) ≠ [true, false]),
    pmf_norm, BitString.eval_sampleList]
  refine congrArg _ (funext fun keys0 => congrArg _ (funext fun rk0 => ?_))
  rw [BitString.uniformList_bind_listXor_right n rk0 (fun mk => (BitString.uniformList n).bind
    fun ct0 => (ProbComp.eval (idealWordKeyGen n)).bind fun keys1 =>
      ProbComp.eval (A n ⟨keys0.1, ct0, keys1.1, keys1.2, [], [], mk⟩)), PMF.bind_const]
  pmf_swap

-- Non-vacuity witness for `wordPCSRealGame`: exact `Game.advantage = 0` for all adversaries.
private example (A : WordPCSAdversary) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (wordPCSRealGame idealWordKeyGen idealWordEncaps (fun s _ => s) A n))
      (ProbComp.eval (wordPCSIdealGame idealWordKeyGen idealWordEncaps (fun s _ => s) A n)) =
      0 := by
  suffices ProbComp.eval (wordPCSRealGame idealWordKeyGen idealWordEncaps (fun s _ => s) A n) =
      ProbComp.eval (wordPCSIdealGame idealWordKeyGen idealWordEncaps (fun s _ => s) A n) by
    rw [this, Game.advantage_self]
  simp only [wordPCSRealGame, wordPCSIdealGame, wordDerive, idealWordEncaps, pmf_norm,
    BitString.eval_sampleList]
  refine congrArg _ (funext fun keys0 => congrArg _ (funext fun rk0 =>
    congrArg _ (funext fun cka0 => congrArg _ (funext fun ct0 =>
      congrArg _ (funext fun keys1 => ?_)))))
  rw [BitString.uniformList_bind_listXor_right n (BitString.listXor n [rk0, cka0]) (fun mk =>
    (BitString.uniformList n).bind fun ct1 => (ProbComp.eval (idealWordKeyGen n)).bind fun keys2 =>
      ProbComp.eval (A n ⟨keys0.1, keys0.2, rk0, rk0, ct0, keys1.1, ct1, keys2.1, mk⟩)),
    PMF.bind_const]
  pmf_swap

private def staticCKA (n : ℕ) : CKA Unit Unit Unit (List Bool) :=
  ⟨pure ((), ()), fun _ => pure ((), (), List.replicate n false),
    fun _ _ => some ((), List.replicate n false)⟩

private noncomputable def staticDoubleRatchet (n : ℕ) :
    DoubleRatchetScheme Unit Unit Unit (List Bool) (List Bool) (List Bool) (List Bool) :=
  ⟨staticCKA n, BitString.sampleList n, id,
    fun rk ckaKey => let next := BitString.listXor n [rk, ckaKey]; ⟨next, next, next⟩,
    fun ck => (ck, ck)⟩

private example (n : ℕ) : (staticDoubleRatchet n).Correct := by
  refine DoubleRatchetScheme.correct_of_ckaInv _ (fun _ _ => True) (fun _ _ _ => trivial)
    (fun _ _ _ nextR msg key hsend => ?_)
  supp_cases hsend [staticDoubleRatchet, staticCKA]
  exact ⟨(), rfl, trivial⟩

private def staticPCSKeyRecoveryAttacker (n : ℕ)
    (leak : PCSLeakage Unit Unit Unit (List Bool) (List Bool)) : ProbComp (List Bool) :=
  let rk1 := BitString.listXor n [leak.leakedSenderState.rootKey, List.replicate n false]
  pure (BitString.listXor n [rk1, List.replicate n false])

-- Negative witness for `pcsKeyRecoveryExperiment`: static ratchet yields advantage 1.
private example (n : ℕ) :
    Game.advantage
      (ProbComp.eval (pcsKeyRecoveryExperiment (staticDoubleRatchet n)
        (staticPCSKeyRecoveryAttacker n)))
      (PMF.pure false) = 1 := by
  suffices ProbComp.eval (pcsKeyRecoveryExperiment (staticDoubleRatchet n)
      (staticPCSKeyRecoveryAttacker n)) = PMF.pure true by
    rw [this, Game.advantage_pure_false, Game.succProbability]
    simp
  simp only [pcsKeyRecoveryExperiment, DoubleRatchetScheme.initStates,
    DoubleRatchetScheme.asymmetricStep, staticDoubleRatchet, staticCKA,
    staticPCSKeyRecoveryAttacker, pmf_norm, BitString.eval_sampleList, decide_true, PMF.bind_const]

private def brokenLeakKDF (seed _tag : List Bool) : List Bool := seed

private def brokenWordFSAttacker : WordFSAdversary := fun _ view =>
  pure (view.rk1 == view.challengeKey)

private theorem isPPT_brokenWordFSAttacker : brokenWordFSAttacker.IsPPT := by
  realize_ppt [WordFSAdversary.IsPPT, brokenWordFSAttacker]

-- Negative witness for `wordFSRealGame` / `wordFSIdealGame` under a non-domain-separated KDF.
private example :
    ¬ Game.Indistinguishable
      (fun A n => ProbComp.eval (wordFSRealGame idealWordKeyGen idealWordEncaps brokenLeakKDF A n))
      (fun A n => ProbComp.eval (wordFSIdealGame idealWordKeyGen idealWordEncaps brokenLeakKDF A n))
      WordFSAdversary.IsPPT := by
  refine Game.not_indistinguishable_of_pure_true_uniformList isPPT_brokenWordFSAttacker
    (fun n => (BitString.uniformList n).bind fun rk0 =>
      (BitString.uniformList n).map fun k0 => BitString.listXor n [rk0, k0])
    (fun _ => id) (fun n target ht => ?_) (fun n => ?_) (fun n => ?_)
  · supp_cases ht
    exact BitString.length_listXor n _
  · simp only [wordFSRealGame, wordDerive, brokenLeakKDF, brokenWordFSAttacker, beq_self_eq_true,
      pmf_norm, PMF.bind_const]
  · simp only [wordFSIdealGame, wordDerive, brokenLeakKDF, brokenWordFSAttacker, idealWordKeyGen,
      idealWordEncaps, id_eq, pmf_norm, BitString.eval_sampleList, PMF.bind_const]

private def brokenWordPCSAttacker (kdf : List Bool → List Bool → List Bool) : WordPCSAdversary :=
  fun n view =>
    let rk1 := wordDerive kdf n view.rk0 (List.replicate n false) [false, false]
    pure (wordDerive kdf n rk1 (List.replicate n false) [true, false] == view.challengeKey)

private theorem isPPT_brokenWordPCSAttacker {kdf : List Bool → List Bool → List Bool}
    (hkdf : ComputableInPolyTime (fun p : List Bool × List Bool => kdf p.1 p.2)
      (encProd encBits encBits) encBits) :
    (brokenWordPCSAttacker kdf).IsPPT := by
  realize_ppt [WordPCSAdversary.IsPPT, brokenWordPCSAttacker, wordDerive]

-- Negative witness for `wordPCSRealGame` / `wordPCSIdealGame` under a static zero-entropy KEM.
private example {kdf : List Bool → List Bool → List Bool}
    (hkdf : ComputableInPolyTime (fun p : List Bool × List Bool => kdf p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = 2 → (kdf key query).length = key.length) :
    ¬ Game.Indistinguishable
      (fun A n => ProbComp.eval (wordPCSRealGame brokenStaticKeyGen brokenStaticEncaps kdf A n))
      (fun A n => ProbComp.eval (wordPCSIdealGame brokenStaticKeyGen brokenStaticEncaps kdf A n))
      WordPCSAdversary.IsPPT := by
  refine Game.not_indistinguishable_of_pure_true_uniformList (isPPT_brokenWordPCSAttacker hkdf)
    BitString.uniformList
    (fun n rk0 => wordDerive kdf n (wordDerive kdf n rk0 (List.replicate n false) [false, false])
      (List.replicate n false) [true, false])
    (fun n rk0 _ => ?_) (fun n => ?_) (fun n => ?_)
  · rw [wordDerive, hlen _ [true, false] rfl, BitString.length_listXor]
  · simp only [wordPCSRealGame, brokenStaticKeyGen, brokenStaticEncaps, brokenWordPCSAttacker,
      beq_self_eq_true, pmf_norm, PMF.bind_const]
  · simp only [wordPCSIdealGame, brokenStaticKeyGen, brokenStaticEncaps, brokenWordPCSAttacker,
      pmf_norm, BitString.eval_sampleList]

end Cslib.Crypto.Protocols.Messaging.DoubleRatchet
