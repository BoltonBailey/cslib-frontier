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
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Continuous Key Agreement and the Double Ratchet

Continuous Key Agreement (`CKA`) and the Double Ratchet after [AlwenCorettiDodis2019]: typed
multi-epoch execution and correctness where every asymmetric epoch steps both `rootKDF` and
`chainKDF`, the word-level instantiation `wordDoubleRatchet` using an explicit keyed root extractor
`rootExtract`, root expansion `expandKDF`, and symmetric chain KDF `chainKDF` (no silent XOR
combiner), distributional bridges to the word-level games, a passive 1-epoch Forward Secrecy step
(`wordDoubleRatchet_passiveOneEpochFS_step`) under left-keyed `PseudorandomFunction rootExtract`
and 2-bit-labeled PRFs `expandKDF`, `chainKDF`, and a passive 1-epoch Post-Compromise Security
healing step (`wordDoubleRatchet_passiveOneEpochPCS_step`) under `Encryption.KEMINDCPA`,
right-keyed `PseudorandomFunction (Function.swap rootExtract)`, `expandKDF`, and `chainKDF`, with
certified PPT and oracle-PPT reductions.

Scope: `wordDoubleRatchet` instantiates `DoubleRatchetScheme.ofKEM (wordKEM keyGen encaps decaps n)`
with `wordRootKDF` and `wordChainKDF` so the exact word-level scheme proved functionally correct
(`wordDoubleRatchet_correct`) is bridged distributionally to the computational games
(`eval_wordFSRealGame_eq_run`, `eval_wordPCSRealGame_eq_run`). Both
`wordDoubleRatchet_passiveOneEpochFS_step` and `wordDoubleRatchet_passiveOneEpochPCS_step` are
**intermediate steps** toward full [AlwenCorettiDodis2019] security: they model passive
epoch-boundary compromise and honest single-epoch ratcheting against uniform strict PPT
adversaries, rather than full adaptive active-adversary immediate decryption with out-of-order
message delivery.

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
  scheme, state, and multi-epoch execution exercising both `rootKDF` and `chainKDF`.
* `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.wordRootKDF`,
  `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.wordChainKDF`,
  `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.wordDoubleRatchet`: word-level extract-and-expand
  root KDF, symmetric chain KDF, and `DoubleRatchetScheme` instance built from `Encryption.wordKEM`.
* `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.WordFSView`,
  `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.WordFSAdversary`,
  `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.wordFSRealGame`,
  `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.wordFSIdealGame`: structured passive 1-epoch
  Forward Secrecy view, adversary class, and games.
* `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.WordPCSView`,
  `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.WordPCSAdversary`,
  `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.wordPCSRealGame`,
  `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.wordPCSIdealGame`,
  `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.wordPCSToKEMDistinguisher`: structured passive
  1-epoch PCS healing view, adversary class, games, and KEM PPT reduction.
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
* `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.wordDoubleRatchet_passiveOneEpochFS_step`:
  passive 1-epoch Forward Secrecy step of `wordDoubleRatchet`.
* `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.isPPT_wordPCSToKEMDistinguisher`,
  `Cslib.Crypto.Protocols.Messaging.DoubleRatchet.wordDoubleRatchet_passiveOneEpochPCS_step`:
  certified KEM PPT reduction and passive 1-epoch PCS healing step under
  `Encryption.KEMINDCPA`, right-keyed `Function.swap rootExtract` PRF, `expandKDF`, and `chainKDF`.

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

/-- Output bundle of one root-KDF evaluation: next root key and initial symmetric chain key for
the new epoch (message keys are derived by stepping `chainKDF`). -/
structure RootKDFOutput (RootKey ChainKey : Type) where
  /-- Next asymmetric epoch's root key. -/
  nextRootKey : RootKey
  /-- Initial symmetric chain key seeding the epoch's symmetric chain ratchet. -/
  initEpochChainKey : ChainKey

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
  /-- Root-chain KDF mapping `(rootKey, ckaKey)` to `(nextRootKey, initEpochChainKey)`. -/
  rootKDF : RootKey → CKAKey → RootKDFOutput RootKey ChainKey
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
@[expose] def symmetricStep (st : DoubleRatchetState CSt RootKey ChainKey) :
    DoubleRatchetState CSt RootKey ChainKey × MsgKey :=
  let stepOut := S.chainKDF st.chainKey
  (⟨st.ckaState, st.rootKey, stepOut.1, st.epoch, st.msgIndex + 1⟩, stepOut.2)

/-- Advance `k` symmetric chain steps, returning the updated state and `k` derived message keys. -/
@[expose] def symmetricChain : ℕ → DoubleRatchetState CSt RootKey ChainKey →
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
@[expose] def initStates :
    ProbComp (DoubleRatchetState SendState RootKey ChainKey ×
      DoubleRatchetState RecvState RootKey ChainKey) := do
  let (s0, r0) ← S.cka.init
  let rk0 ← S.initRootKey
  let ck0 := S.initChainKey rk0
  return (⟨s0, rk0, ck0, 0, 0⟩, ⟨r0, rk0, ck0, 0, 0⟩)

/-- Execute one asymmetric Double Ratchet epoch: advance `CKA`, derive `(nextRootKey,
initEpochChainKey)` via `rootKDF`, step `chainKDF` to obtain `(nextChainKey, msgKey)`, advance
`epoch` with `msgIndex := 1`, and swap sender/receiver roles. -/
@[expose] def asymmetricStep (senderSt : DoubleRatchetState SendState RootKey ChainKey)
    (receiverSt : DoubleRatchetState RecvState RootKey ChainKey) :
    ProbComp (Option (DoubleRatchetState SendState RootKey ChainKey ×
      DoubleRatchetState RecvState RootKey ChainKey) ×
      EpochRecord CKAMsg RootKey ChainKey MsgKey) := do
  let (nextRecvCKA, msg, sCKAKey) ← S.cka.send senderSt.ckaState
  let sRoot := S.rootKDF senderSt.rootKey sCKAKey
  let (sNextCK, sMsgKey) := S.chainKDF sRoot.initEpochChainKey
  match S.cka.receive receiverSt.ckaState msg with
  | none => return (none, ⟨senderSt.epoch, msg, sRoot.nextRootKey, sNextCK,
      sMsgKey, none, none, none⟩)
  | some (nextSendCKA, rCKAKey) =>
    let rRoot := S.rootKDF receiverSt.rootKey rCKAKey
    let (rNextCK, rMsgKey) := S.chainKDF rRoot.initEpochChainKey
    return (some (⟨nextSendCKA, rRoot.nextRootKey, rNextCK, receiverSt.epoch + 1, 1⟩,
        ⟨nextRecvCKA, sRoot.nextRootKey, sNextCK, senderSt.epoch + 1, 1⟩),
      ⟨senderSt.epoch, msg, sRoot.nextRootKey, sNextCK, sMsgKey,
        some rRoot.nextRootKey, some rNextCK, some rMsgKey⟩)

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
    (rootKDF : RootKey → K → RootKDFOutput RootKey ChainKey)
    (chainKDF : ChainKey → ChainKey × MsgKey) :
    DoubleRatchetScheme (KEMSendState PK) (KEMRecvState SK) (KEMCKAMsg PK CT) K
      RootKey ChainKey MsgKey :=
  ⟨kemCKA E, initRootKey, initChainKey, rootKDF, chainKDF⟩

/-- **Multi-epoch KEM Double Ratchet correctness**: for any correct KEM `E`, the Double Ratchet
built from `kemCKA E` agrees on root, chain, and message keys across every epoch. -/
theorem ofKEM_correct {PK SK CT K RootKey ChainKey MsgKey : Type} {E : KEM PK SK CT K}
    (hE : E.Correct) (initRootKey : ProbComp RootKey) (initChainKey : RootKey → ChainKey)
    (rootKDF : RootKey → K → RootKDFOutput RootKey ChainKey)
    (chainKDF : ChainKey → ChainKey × MsgKey) :
    (ofKEM E initRootKey initChainKey rootKDF chainKDF).Correct := by
  refine correct_of_ckaInv _ (fun s r => (s.peerPublicKey, r.ownSecretKey) ∈
    (ProbComp.eval E.keyGen).support) (fun s r hsr => ?_) (fun s r hinv nextR msg key hsend => ?_)
  · supp_cases hsr [ofKEM, kemCKA] with ⟨⟨pk, sk⟩, hks, rfl, rfl⟩
    exact hks
  · supp_cases hsend [ofKEM, kemCKA] with ⟨⟨ct, k⟩, hct, ⟨nextPK, nextSK⟩, hnext, rfl, rfl, rfl⟩
    exact ⟨⟨nextPK⟩, by simp [ofKEM, kemCKA, hE _ hinv _ hct], hnext⟩

end DoubleRatchetScheme

/-! ### Word-Level Double Ratchet, Views, Bridges, and Passive Security Steps -/

/-- Word-level root-KDF evaluation: extract a root PRK via `rootExtract rootKey ckaKey` and expand
`(nextRootKey, initEpochChainKey)` via domain-separated 2-bit tags on `expandKDF`. -/
@[expose] def wordRootKDF (rootExtract expandKDF : List Bool → List Bool → List Bool)
    (rootKey ckaKey : List Bool) : RootKDFOutput (List Bool) (List Bool) :=
  ⟨expandKDF (rootExtract rootKey ckaKey) [false, false],
   expandKDF (rootExtract rootKey ckaKey) [false, true]⟩

/-- Word-level symmetric chain-KDF step: advance `chainKey` to `(nextChainKey, msgKey)` via
domain-separated 2-bit tags on `chainKDF`. -/
@[expose] def wordChainKDF (chainKDF : List Bool → List Bool → List Bool)
    (chainKey : List Bool) : List Bool × List Bool :=
  (chainKDF chainKey [false, true], chainKDF chainKey [true, false])

/-- Word-level `DoubleRatchetScheme` at security parameter `n` built from `Encryption.wordKEM`,
`wordRootKDF`, and `wordChainKDF`, matching `wordFSRealGame` and `wordPCSRealGame`. -/
noncomputable def wordDoubleRatchet
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (rootExtract expandKDF chainKDF : List Bool → List Bool → List Bool) (n : ℕ) :
    DoubleRatchetScheme (KEMSendState (List Bool)) (KEMRecvState (List Bool))
      (KEMCKAMsg (List Bool) (List Bool)) (List Bool) (List Bool) (List Bool) (List Bool) :=
  DoubleRatchetScheme.ofKEM (wordKEM keyGen encaps decaps n)
    (BitString.sampleList n)
    (fun rk => expandKDF rk [false, true])
    (wordRootKDF rootExtract expandKDF)
    (wordChainKDF chainKDF)

/-- **Word-level Double Ratchet correctness**: `wordDoubleRatchet` satisfies full multi-epoch
`DoubleRatchetScheme.Correct` whenever `wordKEM keyGen encaps decaps n` is correct. -/
theorem wordDoubleRatchet_correct
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {decaps : ℕ → List Bool → List Bool → Option (List Bool)}
    (rootExtract expandKDF chainKDF : List Bool → List Bool → List Bool) (n : ℕ)
    (hKEM : (wordKEM keyGen encaps decaps n).Correct) :
    (wordDoubleRatchet keyGen encaps decaps rootExtract expandKDF chainKDF n).Correct :=
  DoubleRatchetScheme.ofKEM_correct hKEM _ _ _ _

/-- Adversary view in the word-level Double Ratchet passive 1-epoch Forward Secrecy game. -/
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
  /-- Compromised epoch-`1` post-`chainKDF` symmetric chain key. -/
  ck1 : List Bool
  /-- Real or uniform challenge epoch-`0` `chainKDF`-derived message key. -/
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

/-- Adversary view in the word-level Double Ratchet passive 1-Epoch PCS healing game. -/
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
  /-- Post-`chainKDF` symmetric chain key after epoch `1`'s message derivation. -/
  ck2 : List Bool
  /-- Real or uniform challenge epoch-`1` `chainKDF`-derived message key. -/
  challengeKey : List Bool

/-- Encoding of `WordPCSView` as the framed tuple of its fields. -/
enc_structure encWordPCSView : WordPCSView where
  pk0 : encBits, sk0 : encBits, rk0 : encBits, ck0 : encBits, ct0 : encBits,
  pk1 : encBits, ct1 : encBits, pk2 : encBits, ck2 : encBits, challengeKey : encBits

/-- Typed adversary for the word-level Double Ratchet 1-Epoch PCS healing games. -/
abbrev WordPCSAdversary : Type := ℕ → WordPCSView → ProbComp Bool

/-- Uniform strict PPT admissibility for `WordPCSAdversary` on `(1ⁿ, view)`. -/
@[expose] def WordPCSAdversary.IsPPT (A : WordPCSAdversary) : Prop :=
  IsPPTOn (encProd encUnary encWordPCSView) encBool (fun p => A p.1 p.2)

private theorem indistinguishable_twoTwoBitPRF {kdf : List Bool → List Bool → List Bool}
    (hkdf : PseudorandomFunctionOver (fun _ => 2) id kdf)
    (t₁ t₂ : List Bool) (h1 : t₁.length = 2) (h2 : t₂.length = 2) (hne : t₁ ≠ t₂) :
    Game.Indistinguishable
      (fun A n => distinguishingGame
        (generatorEnsemble (prgFromPRF kdf (fun _ => 2) (fun _ => 2)
          (fun _ => pairCtxTags t₁ t₂ h1 h2 hne)) n) (A n))
      (fun A n => distinguishingGame (BitString.uniformList (2 * n)) (A n))
      (IsPPT encBool) := fun A hA => by
  simpa only [id_eq] using indistinguishable_prgFromPRF hkdf
    (fun _ => pairCtxTags t₁ t₂ h1 h2 hne) (ComputableInPolyTime.const _)
    ComputableInPolyTime.id' A hA

section WordLevel

variable (keyGen : ℕ → ProbComp (List Bool × List Bool))
variable (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
variable (rootExtract expandKDF chainKDF : List Bool → List Bool → List Bool)

/-- Word-level Forward Secrecy real game: runs one asymmetric+symmetric Double Ratchet epoch via
`wordRootKDF` and `wordChainKDF`, leaks epoch-`1` state `(pk₁, sk₁, rk₁, ck₁)` after erasing `rk₀`
and `initEpochChainKey`, and challenges epoch `0`'s real `chainKDF`-derived message key. -/
@[expose] noncomputable def wordFSRealGame (A : WordFSAdversary) (n : ℕ) : ProbComp Bool := do
  let (pk0, _) ← keyGen n
  let rk0 ← BitString.sampleList n
  let (ckaKey0, ct0) ← encaps n pk0
  let (pk1, sk1) ← keyGen n
  let rootOut := wordRootKDF rootExtract expandKDF rk0 ckaKey0
  let (ck1, mk0) := wordChainKDF chainKDF rootOut.initEpochChainKey
  A n ⟨pk0, ct0, pk1, sk1, rootOut.nextRootKey, ck1, mk0⟩

/-- Word-level Forward Secrecy ideal game: replaces epoch `0`'s `chainKDF`-derived message key
with an independent uniform `n`-bit string. -/
noncomputable def wordFSIdealGame (A : WordFSAdversary) (n : ℕ) : ProbComp Bool := do
  let (pk0, _) ← keyGen n
  let rk0 ← BitString.sampleList n
  let (ckaKey0, ct0) ← encaps n pk0
  let (pk1, sk1) ← keyGen n
  let rootOut := wordRootKDF rootExtract expandKDF rk0 ckaKey0
  let (ck1, _) := wordChainKDF chainKDF rootOut.initEpochChainKey
  let mkIdeal ← BitString.sampleList n
  A n ⟨pk0, ct0, pk1, sk1, rootOut.nextRootKey, ck1, mkIdeal⟩

/-- **Typed-to-word Forward Secrecy bridge**: whenever `wordKEM keyGen encaps decaps n` is
correct, running `wordDoubleRatchet`'s `initStates` and one `asymmetricStep` (exercising both
`wordRootKDF` and `wordChainKDF`) and presenting the epoch-`1` compromised state with epoch `0`'s
transcript and message key has the exact same law as `wordFSRealGame`. -/
theorem eval_wordFSRealGame_eq_run
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (A : WordFSAdversary) (n : ℕ) (hKEM : (wordKEM keyGen encaps decaps n).Correct) :
    ProbComp.eval (wordFSRealGame keyGen encaps rootExtract expandKDF chainKDF A n) =
      ProbComp.eval (do
        let S := wordDoubleRatchet keyGen encaps decaps rootExtract expandKDF chainKDF n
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
executes one uncorrupted KEM-CKA healing ratchet epoch stepping both `wordRootKDF` and
`wordChainKDF`, leaks epoch `1`'s post-`chainKDF` chain key `ck₂`, and challenges epoch `1`'s real
`chainKDF`-derived message key `mk₁`. -/
@[expose] noncomputable def wordPCSRealGame (A : WordPCSAdversary) (n : ℕ) : ProbComp Bool := do
  let (pk0, sk0) ← keyGen n
  let rk0 ← BitString.sampleList n
  let (ckaKey0, ct0) ← encaps n pk0
  let (pk1, _) ← keyGen n
  let (ckaKey1, ct1) ← encaps n pk1
  let (pk2, _) ← keyGen n
  let root0 := wordRootKDF rootExtract expandKDF rk0 ckaKey0
  let root1 := wordRootKDF rootExtract expandKDF root0.nextRootKey ckaKey1
  let (ck2, mk1) := wordChainKDF chainKDF root1.initEpochChainKey
  A n ⟨pk0, sk0, rk0, expandKDF rk0 [false, true], ct0, pk1, ct1, pk2, ck2, mk1⟩

/-- Word-level 1-Epoch PCS ideal game: replaces epoch `1`'s `chainKDF`-derived message key with
an independent uniform `n`-bit string. -/
noncomputable def wordPCSIdealGame (A : WordPCSAdversary) (n : ℕ) : ProbComp Bool := do
  let (pk0, sk0) ← keyGen n
  let rk0 ← BitString.sampleList n
  let (ckaKey0, ct0) ← encaps n pk0
  let (pk1, _) ← keyGen n
  let (ckaKey1, ct1) ← encaps n pk1
  let (pk2, _) ← keyGen n
  let root0 := wordRootKDF rootExtract expandKDF rk0 ckaKey0
  let root1 := wordRootKDF rootExtract expandKDF root0.nextRootKey ckaKey1
  let (ck2, _) := wordChainKDF chainKDF root1.initEpochChainKey
  let mkIdeal ← BitString.sampleList n
  A n ⟨pk0, sk0, rk0, expandKDF rk0 [false, true], ct0, pk1, ct1, pk2, ck2, mkIdeal⟩

/-- **Typed-to-word 1-Epoch PCS bridge**: whenever `wordKEM keyGen encaps decaps n` is correct,
running `wordDoubleRatchet`'s `initStates` followed by two `asymmetricStep`s (exercising both
`wordRootKDF` and `wordChainKDF`) and projecting the compromised epoch-`0` state, both ratchet
messages, epoch `1`'s post-`chainKDF` chain key, and epoch `1`'s message key has the exact same
law as `wordPCSRealGame`. -/
theorem eval_wordPCSRealGame_eq_run
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (A : WordPCSAdversary) (n : ℕ) (hKEM : (wordKEM keyGen encaps decaps n).Correct) :
    ProbComp.eval (wordPCSRealGame keyGen encaps rootExtract expandKDF chainKDF A n) =
      ProbComp.eval (do
        let S := wordDoubleRatchet keyGen encaps decaps rootExtract expandKDF chainKDF n
        let (s0, r0) ← S.initStates
        let (opt1, rec0) ← S.asymmetricStep s0 r0
        match opt1 with
        | none => return false
        | some (s1, r1) =>
          let (_, rec1) ← S.asymmetricStep s1 r1
          A n ⟨s0.ckaState.peerPublicKey, r0.ckaState.ownSecretKey, s0.rootKey, s0.chainKey,
            rec0.ratchetMsg.ciphertext, rec0.ratchetMsg.nextPublicKey,
            rec1.ratchetMsg.ciphertext, rec1.ratchetMsg.nextPublicKey,
            rec1.senderChainKey, rec1.senderMsgKey⟩) := by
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

private structure WordFSAux where
  pk0 : List Bool
  ct0 : List Bool
  pk1 : List Bool
  sk1 : List Bool

private enc_structure encWordFSAux : WordFSAux where
  pk0 : encBits, ct0 : encBits, pk1 : encBits, sk1 : encBits

private noncomputable def wordFSSampleQ (n : ℕ) : ProbComp (WordFSAux × List Bool) := do
  let (pk0, _) ← keyGen n
  let (ckaKey0, ct0) ← encaps n pk0
  let (pk1, sk1) ← keyGen n
  return (⟨pk0, ct0, pk1, sk1⟩, ckaKey0)

private noncomputable def wordFSPost (useIdeal : Bool) (A : WordFSAdversary)
    (n : ℕ) (aux : WordFSAux) (prk0 : List Bool) : ProbComp Bool := do
  let rk1 := expandKDF prk0 [false, false]
  let ckInit0 := expandKDF prk0 [false, true]
  let (ck1, mk0) := wordChainKDF chainKDF ckInit0
  if useIdeal then
    let mkIdeal ← BitString.sampleList n
    A n ⟨aux.pk0, aux.ct0, aux.pk1, aux.sk1, rk1, ck1, mkIdeal⟩
  else
    A n ⟨aux.pk0, aux.ct0, aux.pk1, aux.sk1, rk1, ck1, mk0⟩

private noncomputable def wordFSGame (useIdeal : Bool) (A : WordFSAdversary) (n : ℕ) :
    ProbComp Bool :=
  if useIdeal then wordFSIdealGame keyGen encaps rootExtract expandKDF chainKDF A n
  else wordFSRealGame keyGen encaps rootExtract expandKDF chainKDF A n

private noncomputable def wordFSExpandPost (useIdeal : Bool) (A : WordFSAdversary) :
    Distinguisher := fun n pair => do
  let rk1 := pair.take n
  let (ck1, mk0) := wordChainKDF chainKDF (pair.drop n)
  let (pk0, _) ← keyGen n
  let (_, ct0) ← encaps n pk0
  let (pk1, sk1) ← keyGen n
  let chal ← cond useIdeal (BitString.sampleList n) (pure mk0)
  A n ⟨pk0, ct0, pk1, sk1, rk1, ck1, chal⟩

private theorem isPPT_wordFSExpandPost {keyGen encaps chainKDF}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2))
    (hchainKDF : ComputableInPolyTime (fun p : List Bool × List Bool => chainKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (useIdeal : Bool) {A : WordFSAdversary} (hA : A.IsPPT) :
    IsPPT encBool (wordFSExpandPost keyGen encaps chainKDF useIdeal A) := by
  dsimp only [WordFSAdversary.IsPPT] at hA
  cases useIdeal <;> realize_ppt [wordFSExpandPost, wordChainKDF, cond]

private noncomputable def wordFSChainPost (useIdeal : Bool) (A : WordFSAdversary) :
    Distinguisher := fun n pair => do
  let (pk0, _) ← keyGen n
  let (_, ct0) ← encaps n pk0
  let (pk1, sk1) ← keyGen n
  let rk1 ← BitString.sampleList n
  let chal ← cond useIdeal (BitString.sampleList n) (pure (pair.drop n))
  A n ⟨pk0, ct0, pk1, sk1, rk1, pair.take n, chal⟩

private theorem isPPT_wordFSChainPost {keyGen encaps}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2))
    (useIdeal : Bool) {A : WordFSAdversary} (hA : A.IsPPT) :
    IsPPT encBool (wordFSChainPost keyGen encaps useIdeal A) := by
  dsimp only [WordFSAdversary.IsPPT] at hA
  cases useIdeal <;> realize_ppt [wordFSChainPost, cond]

private theorem eval_wordFSGame_eq_extractReal (useIdeal : Bool) (A : WordFSAdversary) (n : ℕ) :
    ProbComp.eval (wordFSGame keyGen encaps rootExtract expandKDF chainKDF useIdeal A n) =
      ProbComp.eval (do
        let p ← wordFSSampleQ keyGen encaps n
        let k ← BitString.sampleList n
        wordFSPost expandKDF chainKDF useIdeal A n p.1 (rootExtract k p.2)) := by
  cases useIdeal <;>
    (simp only [wordFSGame, wordFSRealGame, wordFSIdealGame, wordFSSampleQ, wordFSPost,
      wordRootKDF, Bool.false_eq_true, ↓reduceIte, pmf_norm, BitString.eval_sampleList]
     pmf_swap)

private theorem eval_wordFSExtractIdeal_eq_expandPRG {expandKDF}
    (hlen : ∀ k q, q.length = 2 → (expandKDF k q).length = k.length)
    (useIdeal : Bool) (A : WordFSAdversary) (n : ℕ) :
    ProbComp.eval (do
        let p ← wordFSSampleQ keyGen encaps n
        let y ← BitString.sampleList n
        wordFSPost expandKDF chainKDF useIdeal A n p.1 y) =
      distinguishingGame (generatorEnsemble (prgFromPRF expandKDF (fun _ => 2) (fun _ => 2)
        (fun _ => pairCtxTags [false, false] [false, true] rfl rfl (by decide))) n)
        (wordFSExpandPost keyGen encaps chainKDF useIdeal A n) := by
  simp only [wordFSSampleQ, wordFSPost, distinguishingGame_eq_bind, generatorEnsemble,
    wordFSExpandPost, pmf_norm, BitString.eval_sampleList]
  symm
  refine (Probability.PMF.bind_congr_on_support _ _ _ fun seed hseed => ?_).trans (by pmf_swap)
  obtain ⟨h0, h1⟩ := prgFromPRF_pairCtxTags_split (ctxLen := fun _ => 2) hlen
    (fun _ => (rfl : [false, false].length = 2)) (fun _ => (rfl : [false, true].length = 2))
    (fun _ => by decide) (BitString.length_of_mem_support_uniformList hseed)
  cases useIdeal <;> simp only [h0, h1, Bool.false_eq_true, ↓reduceIte, Bool.cond_false,
    Bool.cond_true, pmf_norm]

private theorem uniformList_twoMul_drop_eq_fresh (n : ℕ)
    (f : List Bool → List Bool → PMF Bool) :
    (BitString.uniformList (2 * n)).bind (fun w => f (w.take n) (w.drop n)) =
      (BitString.uniformList (2 * n)).bind (fun w =>
        (BitString.uniformList n).bind fun y => f (w.take n) y) := by
  rw [show 2 * n = n + n by omega, BitString.uniformList_bind_split n n f,
    BitString.uniformList_bind_split n n (fun x _ => (BitString.uniformList n).bind fun y => f x y)]
  simp only [PMF.bind_const]

private theorem eval_wordFSExpandUniform_eq_chainPRG {chainKDF}
    (hlen : ∀ k q, q.length = 2 → (chainKDF k q).length = k.length)
    (useIdeal : Bool) (A : WordFSAdversary) (n : ℕ) :
    distinguishingGame (BitString.uniformList (2 * n))
        (wordFSExpandPost keyGen encaps chainKDF useIdeal A n) =
      distinguishingGame (generatorEnsemble (prgFromPRF chainKDF (fun _ => 2) (fun _ => 2)
        (fun _ => pairCtxTags [false, true] [true, false] rfl rfl (by decide))) n)
        (wordFSChainPost keyGen encaps useIdeal A n) := by
  simp only [distinguishingGame_eq_bind, generatorEnsemble, wordFSExpandPost, wordFSChainPost,
    wordChainKDF, pmf_norm, BitString.eval_sampleList]
  rw [show 2 * n = n + n by omega, BitString.uniformList_bind_split n n fun rk1 ckInit =>
      (ProbComp.eval (keyGen n)).bind fun a => (ProbComp.eval (encaps n a.1)).bind fun b =>
        (ProbComp.eval (keyGen n)).bind fun c => (ProbComp.eval (cond useIdeal
          (BitString.sampleList n) (pure (chainKDF ckInit [true, false])))).bind fun chal =>
          ProbComp.eval (A n ⟨a.1, b.2, c.1, c.2, rk1, chainKDF ckInit [false, true], chal⟩),
    PMF.bind_comm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun seed hseed => ?_
  obtain ⟨h0, h1⟩ := prgFromPRF_pairCtxTags_split (ctxLen := fun _ => 2) hlen
    (fun _ => (rfl : [false, true].length = 2)) (fun _ => (rfl : [true, false].length = 2))
    (fun _ => by decide) (BitString.length_of_mem_support_uniformList hseed)
  simp only [h0, h1]
  pmf_swap

private theorem eval_wordFSChainUniform_eq (A : WordFSAdversary) (n : ℕ) :
    distinguishingGame (BitString.uniformList (2 * n))
        (wordFSChainPost keyGen encaps false A n) =
    distinguishingGame (BitString.uniformList (2 * n))
        (wordFSChainPost keyGen encaps true A n) := by
  simp only [distinguishingGame_eq_bind, wordFSChainPost, Bool.cond_false, Bool.cond_true,
    pmf_norm, BitString.eval_sampleList]
  refine (uniformList_twoMul_drop_eq_fresh n (fun ck1 mk0 =>
    (ProbComp.eval (keyGen n)).bind fun keys0 => (ProbComp.eval (encaps n keys0.1)).bind fun enc0 =>
      (ProbComp.eval (keyGen n)).bind fun keys1 => (BitString.uniformList n).bind fun rk1 =>
        ProbComp.eval (A n ⟨keys0.1, enc0.2, keys1.1, keys1.2, rk1, ck1, mk0⟩))).trans ?_
  pmf_swap

/-- **Intermediate Step — Passive 1-Epoch Double Ratchet Forward Secrecy**: falls short of full
adaptive active-adversary Double Ratchet security ([AlwenCorettiDodis2019]) because it models
passive compromise of epoch-`1` state `(pk₁, sk₁, rk₁, ck₁)` after a single honest asymmetric +
symmetric ratchet epoch against a uniform strict PPT `WordFSAdversary`. Under left-keyed
`PseudorandomFunction rootExtract` (requiring no KEM security for epoch `0` since the erased
initial root key `rk₀` is uniform) and 2-bit-labeled PRFs `expandKDF`, `chainKDF`, epoch `0`'s
`chainKDF`-derived message key is indistinguishable from uniform. -/
theorem wordDoubleRatchet_passiveOneEpochFS_step {keyGen encaps rootExtract expandKDF chainKDF}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2))
    (hEncLen : ∀ n, ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∀ enc ∈ (ProbComp.eval (encaps n keys.1)).support, enc.1.length = n)
    (hrootExtract : PseudorandomFunction rootExtract)
    (hexpandKDF : PseudorandomFunctionOver (fun _ => 2) id expandKDF)
    (hchainKDF : PseudorandomFunctionOver (fun _ => 2) id chainKDF) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (wordFSRealGame keyGen encaps rootExtract expandKDF chainKDF A n))
      (fun A n => ProbComp.eval (wordFSIdealGame keyGen encaps rootExtract expandKDF chainKDF A n))
      WordFSAdversary.IsPPT := by
  have hSampleQ : IsPPTOn encUnary (encProd encWordFSAux encBits)
      (wordFSSampleQ keyGen encaps) := by
    realize_ppt [wordFSSampleQ]
  have hQLen : ∀ n, ∀ p ∈ (ProbComp.eval (wordFSSampleQ keyGen encaps n)).support,
      p.2.length = n := fun n p hp => by
    supp_cases hp [wordFSSampleQ] with ⟨keys0, hkeys0, enc0, henc0, _, _, rfl⟩
    exact hEncLen n keys0 hkeys0 enc0 henc0
  have hexpPRG := indistinguishable_twoTwoBitPRF hexpandKDF [false, false] [false, true]
    rfl rfl (by decide)
  have hchPRG := indistinguishable_twoTwoBitPRF hchainKDF [false, true] [true, false]
    rfl rfl (by decide)
  let G0 (b : Bool) (A : WordFSAdversary) (n : ℕ) :=
    ProbComp.eval (wordFSGame keyGen encaps rootExtract expandKDF chainKDF b A n)
  let G1 (b : Bool) (A : WordFSAdversary) (n : ℕ) :=
    distinguishingGame (generatorEnsemble (prgFromPRF expandKDF (fun _ => 2) (fun _ => 2)
      (fun _ => pairCtxTags [false, false] [false, true] rfl rfl (by decide))) n)
      (wordFSExpandPost keyGen encaps chainKDF b A n)
  let G2 (b : Bool) (A : WordFSAdversary) (n : ℕ) :=
    distinguishingGame (generatorEnsemble (prgFromPRF chainKDF (fun _ => 2) (fun _ => 2)
      (fun _ => pairCtxTags [false, true] [true, false] rfl rfl (by decide))) n)
      (wordFSChainPost keyGen encaps b A n)
  let G3 (b : Bool) (A : WordFSAdversary) (n : ℕ) :=
    distinguishingGame (BitString.uniformList (2 * n)) (wordFSChainPost keyGen encaps b A n)
  have hstep (b : Bool) : Game.Indistinguishable (G0 b) (G3 b) WordFSAdversary.IsPPT := by
    have h1 : Game.Indistinguishable (G0 b) (G1 b) WordFSAdversary.IsPPT := fun A hA => by
      dsimp only [WordFSAdversary.IsPPT] at hA
      have hPost : IsPPTOn (encProd encUnary (encProd encWordFSAux encBits)) encBool
          (fun p => wordFSPost expandKDF chainKDF b A p.1 p.2.1 p.2.2) := by
        have _ := hexpandKDF.polyTime
        have _ := hchainKDF.polyTime
        realize_ppt [wordFSPost, wordChainKDF]
      exact (negligible_singleQueryExtractPRF encWordFSAux hrootExtract hSampleQ hPost
        hQLen).congr fun n => by
          dsimp only [G0, G1]
          rw [eval_wordFSGame_eq_extractReal,
            eval_wordFSExtractIdeal_eq_expandPRG keyGen encaps chainKDF hexpandKDF.length_eq]
    have h2 : Game.Indistinguishable (G1 b) (G2 b) WordFSAdversary.IsPPT := fun A hA =>
      (hexpPRG _ (isPPT_wordFSExpandPost hkeyGen hencaps hchainKDF.polyTime b hA)).congr fun n => by
        dsimp only [G1, G2]
        rw [eval_wordFSExpandUniform_eq_chainPRG keyGen encaps hchainKDF.length_eq]
    have h3 : Game.Indistinguishable (G2 b) (G3 b) WordFSAdversary.IsPPT := fun A hA =>
      hchPRG _ (isPPT_wordFSChainPost hkeyGen hencaps b hA)
    exact (h1.trans h2).trans h3
  have hmid : Game.Indistinguishable (G3 false) (G3 true) WordFSAdversary.IsPPT := fun A _ =>
    negligible_zero.congr fun n => by
      dsimp only [G3]
      rw [eval_wordFSChainUniform_eq, Game.advantage_self]
  exact ((hstep false).trans hmid).trans (hstep true).symm

/-- Explicit KEM IND-CPA reduction for word-level passive 1-Epoch PCS healing. -/
noncomputable def wordPCSToKEMDistinguisher (useIdeal : Bool) (A : WordPCSAdversary) :
    Distinguisher := fun n challenge => do
  let pk1 := undelimit challenge
  let rest := dropDelimited challenge
  let (pk0, sk0) ← keyGen n
  let rk0 ← BitString.sampleList n
  let (ckaKey0, ct0) ← encaps n pk0
  let (pk2, _) ← keyGen n
  let rk1 := (wordRootKDF rootExtract expandKDF rk0 ckaKey0).nextRootKey
  let ckInit1 := (wordRootKDF rootExtract expandKDF rk1 (undelimit rest)).initEpochChainKey
  let (ck2, mk1) := wordChainKDF chainKDF ckInit1
  if useIdeal then
    let mkIdeal ← BitString.sampleList n
    A n ⟨pk0, sk0, rk0, expandKDF rk0 [false, true], ct0, pk1, dropDelimited rest, pk2,
      ck2, mkIdeal⟩
  else
    A n ⟨pk0, sk0, rk0, expandKDF rk0 [false, true], ct0, pk1, dropDelimited rest, pk2, ck2, mk1⟩

/-- `wordPCSToKEMDistinguisher` is uniform strict PPT whenever `keyGen`, `encaps`, `rootExtract`,
`expandKDF`, `chainKDF`, and `A` are. -/
theorem isPPT_wordPCSToKEMDistinguisher {keyGen encaps rootExtract expandKDF chainKDF}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2))
    (hrootExtract : ComputableInPolyTime (fun p : List Bool × List Bool => rootExtract p.1 p.2)
      (encProd encBits encBits) encBits)
    (hexpandKDF : ComputableInPolyTime (fun p : List Bool × List Bool => expandKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hchainKDF : ComputableInPolyTime (fun p : List Bool × List Bool => chainKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (useIdeal : Bool) {A : WordPCSAdversary} (hA : A.IsPPT) :
    IsPPT encBool (wordPCSToKEMDistinguisher keyGen encaps rootExtract expandKDF chainKDF
      useIdeal A) := by
  dsimp only [WordPCSAdversary.IsPPT] at hA
  cases useIdeal <;> realize_ppt [wordPCSToKEMDistinguisher, wordRootKDF, wordChainKDF]

private structure WordPCSAux where
  pk0 : List Bool
  sk0 : List Bool
  rk0 : List Bool
  ct0 : List Bool
  pk1 : List Bool
  ct1 : List Bool
  pk2 : List Bool

private enc_structure encWordPCSAux : WordPCSAux where
  pk0 : encBits, sk0 : encBits, rk0 : encBits, ct0 : encBits,
  pk1 : encBits, ct1 : encBits, pk2 : encBits

private noncomputable def wordPCSSampleQ (n : ℕ) : ProbComp (WordPCSAux × List Bool) := do
  let (pk0, sk0) ← keyGen n
  let rk0 ← BitString.sampleList n
  let (ckaKey0, ct0) ← encaps n pk0
  let (pk1, _) ← keyGen n
  let (_, ct1) ← encaps n pk1
  let (pk2, _) ← keyGen n
  let rk1 := (wordRootKDF rootExtract expandKDF rk0 ckaKey0).nextRootKey
  return (⟨pk0, sk0, rk0, ct0, pk1, ct1, pk2⟩, rk1)

private noncomputable def wordPCSExtractPost (useIdeal : Bool) (A : WordPCSAdversary)
    (n : ℕ) (aux : WordPCSAux) (prk1 : List Bool) : ProbComp Bool := do
  let ckInit1 := expandKDF prk1 [false, true]
  let (ck2, mk1) := wordChainKDF chainKDF ckInit1
  if useIdeal then
    let mkIdeal ← BitString.sampleList n
    A n ⟨aux.pk0, aux.sk0, aux.rk0, expandKDF aux.rk0 [false, true], aux.ct0,
      aux.pk1, aux.ct1, aux.pk2, ck2, mkIdeal⟩
  else
    A n ⟨aux.pk0, aux.sk0, aux.rk0, expandKDF aux.rk0 [false, true], aux.ct0,
      aux.pk1, aux.ct1, aux.pk2, ck2, mk1⟩

private def kemKeyLenDistinguisher : Distinguisher :=
  fun n ch => pure ((undelimit (dropDelimited ch)).length == n)

private theorem isPPT_kemKeyLenDistinguisher : IsPPT encBool kemKeyLenDistinguisher := by
  realize_ppt [kemKeyLenDistinguisher]

private theorem negligible_kem_keyLength_ne
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    (hkem : KEMINDCPA id keyGen encaps) :
    Negligible fun n =>
      Game.succProbability ((ProbComp.eval (keyGen n)).bind fun keys =>
        (ProbComp.eval (encaps n keys.1)).bind fun enc =>
          PMF.pure (decide (enc.1.length ≠ n))) := by
  refine (hkem kemKeyLenDistinguisher isPPT_kemKeyLenDistinguisher).congr fun n => ?_
  have hk : ((BitString.uniformList n).bind fun k => PMF.pure (k.length == n)) = PMF.pure true :=
    (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun k hk => by
      simp [BitString.length_of_mem_support_uniformList hk]).trans (PMF.bind_const _ _)
  have hnot (k : ℕ) : (!(k == n)) = decide (k ≠ n) := by by_cases h : k = n <;> simp [h]
  dsimp only
  rw [show ProbComp.eval (kemIdealGame id keyGen encaps kemKeyLenDistinguisher n) = PMF.pure true by
      simp only [kemIdealGame, kemIdealGameWith, kemRealGameWith, kemKeyLenDistinguisher,
        encKEMChallenge, encProd_apply, encBits_apply, undelimit_delimit_append,
        dropDelimited_delimit_append, id_eq, pmf_norm, BitString.eval_sampleList, hk,
        PMF.bind_const],
    Game.advantage_pure_true, ← Game.succProbability_not]
  simp only [kemRealGame, kemRealGameWith, kemKeyLenDistinguisher, encKEMChallenge, encProd_apply,
    encBits_apply, undelimit_delimit_append, dropDelimited_delimit_append, pmf_norm, PMF.pure_map,
    hnot]

private theorem negligible_wordPCSSampleQ_badLen {keyGen encaps rootExtract expandKDF}
    (hkem : KEMINDCPA id keyGen encaps)
    (hrootLen : ∀ k q, q.length = k.length → (Function.swap rootExtract k q).length = k.length)
    (hexpandLen : ∀ k q, q.length = 2 → (expandKDF k q).length = k.length) :
    Negligible fun n =>
      Game.succProbability
        ((ProbComp.eval (wordPCSSampleQ keyGen encaps rootExtract expandKDF n)).bind fun p =>
          PMF.pure (decide (p.2.length ≠ n))) := by
  refine negligible_of_le (negligible_kem_keyLength_ne hkem) fun n =>
    ENNReal.toNNReal_mono (PMF.apply_ne_top _ true) ?_
  simp only [wordPCSSampleQ, pmf_norm, BitString.eval_sampleList]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun keys0 _ => ?_
  rw [PMF.bind_comm (BitString.uniformList n)]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun enc0 _ =>
    Probability.PMF.bind_apply_le_on_support _ fun rk0 hrk0 => ?_
  by_cases hcka : enc0.1.length = n
  · have hprk : (rootExtract rk0 enc0.1).length = n := by
      simpa only [Function.swap, hcka] using hrootLen enc0.1 rk0
        ((BitString.length_of_mem_support_uniformList hrk0).trans hcka.symm)
    simp [wordRootKDF, hexpandLen (rootExtract rk0 enc0.1) [false, false] rfl, hprk]
  · exact (PMF.coe_le_one _ true).trans_eq (by simp [hcka])

private noncomputable def wordPCSGame (useIdeal : Bool) (A : WordPCSAdversary) (n : ℕ) :
    ProbComp Bool :=
  if useIdeal then wordPCSIdealGame keyGen encaps rootExtract expandKDF chainKDF A n
  else wordPCSRealGame keyGen encaps rootExtract expandKDF chainKDF A n

private noncomputable def wordPCSCkInitPost (useIdeal : Bool) (A : WordPCSAdversary) :
    Distinguisher := fun n ckInit1 => do
  let (ck2, mk1) := wordChainKDF chainKDF ckInit1
  let (pk0, sk0) ← keyGen n
  let rk0 ← BitString.sampleList n
  let (_, ct0) ← encaps n pk0
  let (pk1, _) ← keyGen n
  let (_, ct1) ← encaps n pk1
  let (pk2, _) ← keyGen n
  if useIdeal then
    let mkIdeal ← BitString.sampleList n
    A n ⟨pk0, sk0, rk0, expandKDF rk0 [false, true], ct0, pk1, ct1, pk2, ck2, mkIdeal⟩
  else
    A n ⟨pk0, sk0, rk0, expandKDF rk0 [false, true], ct0, pk1, ct1, pk2, ck2, mk1⟩

private theorem isPPT_wordPCSCkInitPost {keyGen encaps expandKDF chainKDF}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2))
    (hexpandKDF : ComputableInPolyTime (fun p : List Bool × List Bool => expandKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hchainKDF : ComputableInPolyTime (fun p : List Bool × List Bool => chainKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (useIdeal : Bool) {A : WordPCSAdversary} (hA : A.IsPPT) :
    IsPPT encBool (wordPCSCkInitPost keyGen encaps expandKDF chainKDF useIdeal A) := by
  dsimp only [WordPCSAdversary.IsPPT] at hA
  cases useIdeal <;> realize_ppt [wordPCSCkInitPost, wordChainKDF]

private noncomputable def wordPCSChainPost (useIdeal : Bool) (A : WordPCSAdversary) :
    Distinguisher := fun n pair => do
  let ck2 := pair.take n
  let mk1 := pair.drop n
  let (pk0, sk0) ← keyGen n
  let rk0 ← BitString.sampleList n
  let (_, ct0) ← encaps n pk0
  let (pk1, _) ← keyGen n
  let (_, ct1) ← encaps n pk1
  let (pk2, _) ← keyGen n
  if useIdeal then
    let mkIdeal ← BitString.sampleList n
    A n ⟨pk0, sk0, rk0, expandKDF rk0 [false, true], ct0, pk1, ct1, pk2, ck2, mkIdeal⟩
  else
    A n ⟨pk0, sk0, rk0, expandKDF rk0 [false, true], ct0, pk1, ct1, pk2, ck2, mk1⟩

private theorem isPPT_wordPCSChainPost {keyGen encaps expandKDF}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2))
    (hexpandKDF : ComputableInPolyTime (fun p : List Bool × List Bool => expandKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (useIdeal : Bool) {A : WordPCSAdversary} (hA : A.IsPPT) :
    IsPPT encBool (wordPCSChainPost keyGen encaps expandKDF useIdeal A) := by
  dsimp only [WordPCSAdversary.IsPPT] at hA
  cases useIdeal <;> realize_ppt [wordPCSChainPost]

private theorem eval_kemRealGame_wordPCSToKEM (useIdeal : Bool) (A : WordPCSAdversary) (n : ℕ) :
    ProbComp.eval (kemRealGame keyGen encaps
      (wordPCSToKEMDistinguisher keyGen encaps rootExtract expandKDF chainKDF useIdeal A) n) =
      ProbComp.eval (wordPCSGame keyGen encaps rootExtract expandKDF chainKDF useIdeal A n) := by
  cases useIdeal <;>
    (simp only [kemRealGame, kemRealGameWith, wordPCSToKEMDistinguisher, wordPCSGame,
      wordPCSRealGame, wordPCSIdealGame, encKEMChallenge, encProd_apply, encBits_apply,
      undelimit_delimit_append, dropDelimited_delimit_append, Bool.false_eq_true, ↓reduceIte]
     pmf_swap)

private theorem eval_kemIdealGame_wordPCSToKEM_eq_extractReal
    (useIdeal : Bool) (A : WordPCSAdversary) (n : ℕ) :
    ProbComp.eval (kemIdealGame id keyGen encaps
      (wordPCSToKEMDistinguisher keyGen encaps rootExtract expandKDF chainKDF useIdeal A) n) =
      ProbComp.eval (do
        let p ← wordPCSSampleQ keyGen encaps rootExtract expandKDF n
        let k ← BitString.sampleList n
        wordPCSExtractPost expandKDF chainKDF useIdeal A n p.1
          (Function.swap rootExtract k p.2)) := by
  cases useIdeal <;>
    (simp only [kemIdealGame, kemIdealGameWith, kemRealGameWith, wordPCSToKEMDistinguisher,
      wordPCSSampleQ, wordPCSExtractPost, wordRootKDF, Function.swap, encKEMChallenge,
      encProd_apply, encBits_apply, undelimit_delimit_append, dropDelimited_delimit_append,
      id_eq, Bool.false_eq_true, ↓reduceIte, pmf_norm, BitString.eval_sampleList]
     pmf_swap)

private theorem eval_wordPCSExtractIdeal_eq_ckInitGen
    (useIdeal : Bool) (A : WordPCSAdversary) (n : ℕ) :
    ProbComp.eval (do
        let p ← wordPCSSampleQ keyGen encaps rootExtract expandKDF n
        let y ← BitString.sampleList n
        wordPCSExtractPost expandKDF chainKDF useIdeal A n p.1 y) =
      distinguishingGame (generatorEnsemble (fun s => expandKDF s [false, true]) n)
        (wordPCSCkInitPost keyGen encaps expandKDF chainKDF useIdeal A n) := by
  cases useIdeal <;>
    (simp only [wordPCSSampleQ, wordPCSExtractPost, distinguishingGame_eq_bind, generatorEnsemble,
      wordPCSCkInitPost, Bool.false_eq_true, ↓reduceIte, pmf_norm, BitString.eval_sampleList]
     pmf_swap)

private theorem eval_wordPCSCkInitUniform_eq_chainPRG {chainKDF}
    (hlen : ∀ k q, q.length = 2 → (chainKDF k q).length = k.length)
    (useIdeal : Bool) (A : WordPCSAdversary) (n : ℕ) :
    distinguishingGame (BitString.uniformList n)
        (wordPCSCkInitPost keyGen encaps expandKDF chainKDF useIdeal A n) =
      distinguishingGame (generatorEnsemble (prgFromPRF chainKDF (fun _ => 2) (fun _ => 2)
        (fun _ => pairCtxTags [false, true] [true, false] rfl rfl (by decide))) n)
        (wordPCSChainPost keyGen encaps expandKDF useIdeal A n) := by
  simp only [distinguishingGame_eq_bind, generatorEnsemble, wordPCSCkInitPost, wordPCSChainPost,
    wordChainKDF, pmf_norm, BitString.eval_sampleList]
  symm
  refine Probability.PMF.bind_congr_on_support _ _ _ fun seed hseed => ?_
  obtain ⟨h0, h1⟩ := prgFromPRF_pairCtxTags_split (ctxLen := fun _ => 2) hlen
    (fun _ => (rfl : [false, true].length = 2)) (fun _ => (rfl : [true, false].length = 2))
    (fun _ => by decide) (BitString.length_of_mem_support_uniformList hseed)
  cases useIdeal <;> simp only [h0, h1, Bool.false_eq_true, ↓reduceIte, pmf_norm]

private theorem eval_wordPCSChainUniform_eq (A : WordPCSAdversary) (n : ℕ) :
    distinguishingGame (BitString.uniformList (2 * n))
        (wordPCSChainPost keyGen encaps expandKDF false A n) =
    distinguishingGame (BitString.uniformList (2 * n))
        (wordPCSChainPost keyGen encaps expandKDF true A n) := by
  simp only [distinguishingGame_eq_bind, wordPCSChainPost, Bool.false_eq_true, ↓reduceIte,
    pmf_norm, BitString.eval_sampleList]
  refine (uniformList_twoMul_drop_eq_fresh n (fun ck2 mk1 =>
    (ProbComp.eval (keyGen n)).bind fun keys0 => (BitString.uniformList n).bind fun rk0 =>
      (ProbComp.eval (encaps n keys0.1)).bind fun enc0 => (ProbComp.eval (keyGen n)).bind fun k1 =>
        (ProbComp.eval (encaps n k1.1)).bind fun e1 => (ProbComp.eval (keyGen n)).bind fun k2 =>
          ProbComp.eval (A n ⟨keys0.1, keys0.2, rk0, expandKDF rk0 [false, true], enc0.2,
            k1.1, e1.2, k2.1, ck2, mk1⟩))).trans ?_
  pmf_swap

/-- **Intermediate Step — Passive 1-Epoch Double Ratchet PCS Healing**: falls short of full
adaptive active-adversary Double Ratchet security ([AlwenCorettiDodis2019]) because it models
passive compromise of epoch-`0` state `(pk₀, sk₀, rk₀, ck₀)` followed by one uncorrupted KEM-CKA +
root/chain healing epoch against a uniform strict PPT `WordPCSAdversary`. Under
`Encryption.KEMINDCPA`, right-keyed `PseudorandomFunction (Function.swap rootExtract)`, and
2-bit-labeled PRFs `expandKDF`, `chainKDF`, epoch `1`'s `chainKDF`-derived message key `mk₁` is
indistinguishable from uniform even given epoch `1`'s updated chain key `ck₂`. -/
theorem wordDoubleRatchet_passiveOneEpochPCS_step {keyGen encaps rootExtract expandKDF chainKDF}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2))
    (hkem : KEMINDCPA id keyGen encaps)
    (hrootExtractR : PseudorandomFunction (Function.swap rootExtract))
    (hexpandKDF : PseudorandomFunctionOver (fun _ => 2) id expandKDF)
    (hchainKDF : PseudorandomFunctionOver (fun _ => 2) id chainKDF) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (wordPCSRealGame keyGen encaps rootExtract expandKDF chainKDF A n))
      (fun A n => ProbComp.eval (wordPCSIdealGame keyGen encaps rootExtract expandKDF chainKDF A n))
      WordPCSAdversary.IsPPT := by
  have _ := hexpandKDF.polyTime
  have _ := hchainKDF.polyTime
  have hExtPoly := polyTime_of_swapPRF hrootExtractR.polyTime
  have hSampleQ : IsPPTOn encUnary (encProd encWordPCSAux encBits)
      (wordPCSSampleQ keyGen encaps rootExtract expandKDF) := by
    realize_ppt [wordPCSSampleQ, wordRootKDF]
  have hBadLen := negligible_wordPCSSampleQ_badLen hkem
    (fun k q hq => by simpa only [id_eq] using hrootExtractR.length_eq k q hq) hexpandKDF.length_eq
  let G0 (b : Bool) (A : WordPCSAdversary) (n : ℕ) :=
    ProbComp.eval (wordPCSGame keyGen encaps rootExtract expandKDF chainKDF b A n)
  let G1 (b : Bool) (A : WordPCSAdversary) (n : ℕ) :=
    ProbComp.eval (kemIdealGame id keyGen encaps
      (wordPCSToKEMDistinguisher keyGen encaps rootExtract expandKDF chainKDF b A) n)
  let G2 (b : Bool) (A : WordPCSAdversary) (n : ℕ) :=
    distinguishingGame (generatorEnsemble (fun s => expandKDF s [false, true]) n)
      (wordPCSCkInitPost keyGen encaps expandKDF chainKDF b A n)
  let G3 (b : Bool) (A : WordPCSAdversary) (n : ℕ) :=
    distinguishingGame (generatorEnsemble (prgFromPRF chainKDF (fun _ => 2) (fun _ => 2)
      (fun _ => pairCtxTags [false, true] [true, false] rfl rfl (by decide))) n)
      (wordPCSChainPost keyGen encaps expandKDF b A n)
  let G4 (b : Bool) (A : WordPCSAdversary) (n : ℕ) :=
    distinguishingGame (BitString.uniformList (2 * n))
      (wordPCSChainPost keyGen encaps expandKDF b A n)
  have hstep (b : Bool) : Game.Indistinguishable (G0 b) (G4 b) WordPCSAdversary.IsPPT := by
    have h1 : Game.Indistinguishable (G0 b) (G1 b) WordPCSAdversary.IsPPT := fun A hA =>
      (hkem _ (isPPT_wordPCSToKEMDistinguisher hkeyGen hencaps hExtPoly hexpandKDF.polyTime
        hchainKDF.polyTime b hA)).congr fun n => by
          simp only [G0, G1, eval_kemRealGame_wordPCSToKEM]
    have h2 : Game.Indistinguishable (G1 b) (G2 b) WordPCSAdversary.IsPPT := fun A hA => by
      dsimp only [WordPCSAdversary.IsPPT] at hA
      exact (negligible_singleQueryExtractPRF_of_badLen encWordPCSAux
        (post := wordPCSExtractPost expandKDF chainKDF b A) hrootExtractR hSampleQ
        (by realize_ppt [wordPCSExtractPost, wordChainKDF]) hBadLen).congr fun n => by
          simp only [G1, G2, eval_kemIdealGame_wordPCSToKEM_eq_extractReal,
            eval_wordPCSExtractIdeal_eq_ckInitGen]
    have h3 : Game.Indistinguishable (G2 b) (G3 b) WordPCSAdversary.IsPPT := fun A hA =>
      (indistinguishable_twoBitPRF hexpandKDF false true _
        (isPPT_wordPCSCkInitPost hkeyGen hencaps hexpandKDF.polyTime hchainKDF.polyTime
          b hA)).congr fun n => by
          simp only [G2, G3,
            eval_wordPCSCkInitUniform_eq_chainPRG keyGen encaps expandKDF hchainKDF.length_eq]
    exact ((h1.trans h2).trans h3).trans fun A hA =>
      indistinguishable_twoTwoBitPRF hchainKDF [false, true] [true, false] rfl rfl (by decide) _
        (isPPT_wordPCSChainPost hkeyGen hencaps hexpandKDF.polyTime b hA)
  have hmid : Game.Indistinguishable (G4 false) (G4 true) WordPCSAdversary.IsPPT := fun A _ =>
    negligible_zero.congr fun n => by
      simp only [G4, eval_wordPCSChainUniform_eq, Game.advantage_self]
  exact ((hstep false).trans hmid).trans (hstep true).symm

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

private def idealExpandWitnessKDF (seed tag : List Bool) : List Bool :=
  if tag = [false, true] then seed else []

private def idealChainWitnessKDF (seed tag : List Bool) : List Bool :=
  if tag = [true, false] then seed else []

-- Non-vacuity witness for `wordFSRealGame`: exact `Game.advantage = 0` for all adversaries.
private example (A : WordFSAdversary) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (wordFSRealGame idealWordKeyGen idealWordEncaps (fun rk _ => rk)
        idealExpandWitnessKDF idealChainWitnessKDF A n))
      (ProbComp.eval (wordFSIdealGame idealWordKeyGen idealWordEncaps (fun rk _ => rk)
        idealExpandWitnessKDF idealChainWitnessKDF A n)) = 0 := by
  suffices ProbComp.eval (wordFSRealGame idealWordKeyGen idealWordEncaps (fun rk _ => rk)
        idealExpandWitnessKDF idealChainWitnessKDF A n) =
      ProbComp.eval (wordFSIdealGame idealWordKeyGen idealWordEncaps (fun rk _ => rk)
        idealExpandWitnessKDF idealChainWitnessKDF A n) by
    rw [this, Game.advantage_self]
  simp only [wordFSRealGame, wordFSIdealGame, wordRootKDF, wordChainKDF, idealExpandWitnessKDF,
    idealChainWitnessKDF, ↓reduceIte,
    ite_eq_right (by decide : ([false, false] : List Bool) ≠ [false, true]),
    ite_eq_right (by decide : ([false, true] : List Bool) ≠ [true, false]),
    pmf_norm, BitString.eval_sampleList, PMF.bind_const]
  pmf_swap

-- Non-vacuity witness for `wordPCSRealGame`: exact `Game.advantage = 0` for all adversaries.
private example (A : WordPCSAdversary) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (wordPCSRealGame idealWordKeyGen idealWordEncaps (fun _ cka => cka)
        idealExpandWitnessKDF idealChainWitnessKDF A n))
      (ProbComp.eval (wordPCSIdealGame idealWordKeyGen idealWordEncaps (fun _ cka => cka)
        idealExpandWitnessKDF idealChainWitnessKDF A n)) = 0 := by
  suffices ProbComp.eval (wordPCSRealGame idealWordKeyGen idealWordEncaps (fun _ cka => cka)
        idealExpandWitnessKDF idealChainWitnessKDF A n) =
      ProbComp.eval (wordPCSIdealGame idealWordKeyGen idealWordEncaps (fun _ cka => cka)
        idealExpandWitnessKDF idealChainWitnessKDF A n) by
    rw [this, Game.advantage_self]
  simp only [wordPCSRealGame, wordPCSIdealGame, wordRootKDF, wordChainKDF, idealWordEncaps,
    idealExpandWitnessKDF, idealChainWitnessKDF, ↓reduceIte,
    ite_eq_right (by decide : ([false, false] : List Bool) ≠ [false, true]),
    ite_eq_right (by decide : ([false, true] : List Bool) ≠ [true, false]),
    pmf_norm, BitString.eval_sampleList, PMF.bind_const]
  pmf_swap

private def staticCKA (n : ℕ) : CKA Unit Unit Unit (List Bool) :=
  ⟨pure ((), ()), fun _ => pure ((), (), List.replicate n false),
    fun _ _ => some ((), List.replicate n false)⟩

private noncomputable def staticDoubleRatchet (n : ℕ) :
    DoubleRatchetScheme Unit Unit Unit (List Bool) (List Bool) (List Bool) (List Bool) :=
  ⟨staticCKA n, BitString.sampleList n, id, fun rk _ => ⟨rk, rk⟩, fun ck => (ck, ck)⟩

private example (n : ℕ) : (staticDoubleRatchet n).Correct := by
  refine DoubleRatchetScheme.correct_of_ckaInv _ (fun _ _ => True) (fun _ _ _ => trivial)
    (fun _ _ _ nextR msg key hsend => ?_)
  supp_cases hsend [staticDoubleRatchet, staticCKA]
  exact ⟨(), rfl, trivial⟩

private def staticPCSKeyRecoveryAttacker
    (leak : PCSLeakage Unit Unit Unit (List Bool) (List Bool)) : ProbComp (List Bool) :=
  pure leak.leakedSenderState.rootKey

-- Negative witness for `pcsKeyRecoveryExperiment`: static ratchet yields advantage 1.
private example (n : ℕ) :
    Game.advantage
      (ProbComp.eval (pcsKeyRecoveryExperiment (staticDoubleRatchet n)
        staticPCSKeyRecoveryAttacker))
      (PMF.pure false) = 1 := by
  suffices ProbComp.eval (pcsKeyRecoveryExperiment (staticDoubleRatchet n)
      staticPCSKeyRecoveryAttacker) = PMF.pure true by
    rw [this, Game.advantage_pure_false, Game.succProbability]
    simp
  simp only [pcsKeyRecoveryExperiment, DoubleRatchetScheme.initStates,
    DoubleRatchetScheme.asymmetricStep, staticDoubleRatchet, staticCKA,
    staticPCSKeyRecoveryAttacker, pmf_norm, BitString.eval_sampleList, decide_true, PMF.bind_const]

private def brokenLeakKDF (seed _tag : List Bool) : List Bool := seed

private def brokenWordFSChainAttacker : WordFSAdversary := fun _ view =>
  pure (view.ck1 == view.challengeKey)

private theorem isPPT_brokenWordFSChainAttacker : brokenWordFSChainAttacker.IsPPT := by
  realize_ppt [WordFSAdversary.IsPPT, brokenWordFSChainAttacker]

-- Negative witness for `wordFSRealGame` / `wordFSIdealGame` when `chainKDF` fails to
-- domain-separate the updated chain key `ck1` from the message key `mk0`.
private example :
    ¬ Game.Indistinguishable
      (fun A n => ProbComp.eval (wordFSRealGame idealWordKeyGen idealWordEncaps (fun rk _ => rk)
        brokenLeakKDF brokenLeakKDF A n))
      (fun A n => ProbComp.eval (wordFSIdealGame idealWordKeyGen idealWordEncaps (fun rk _ => rk)
        brokenLeakKDF brokenLeakKDF A n))
      WordFSAdversary.IsPPT := by
  refine Game.not_indistinguishable_of_pure_true_uniformList isPPT_brokenWordFSChainAttacker
    BitString.uniformList (fun _ => id)
    (fun _ _ ht => BitString.length_of_mem_support_uniformList ht) (fun n => ?_) (fun n => ?_)
  · simp only [wordFSRealGame, wordRootKDF, wordChainKDF, brokenLeakKDF, brokenWordFSChainAttacker,
      beq_self_eq_true, pmf_norm, PMF.bind_const]
  · simp only [wordFSIdealGame, wordRootKDF, wordChainKDF, brokenLeakKDF, brokenWordFSChainAttacker,
      idealWordKeyGen, idealWordEncaps, id_eq, pmf_norm, BitString.eval_sampleList, PMF.bind_const]

private def brokenWordPCSAttacker
    (rootExtract expandKDF chainKDF : List Bool → List Bool → List Bool) : WordPCSAdversary :=
  fun n view =>
    let root0 := wordRootKDF rootExtract expandKDF view.rk0 (List.replicate n false)
    let root1 := wordRootKDF rootExtract expandKDF root0.nextRootKey (List.replicate n false)
    let (_, mk1) := wordChainKDF chainKDF root1.initEpochChainKey
    pure (mk1 == view.challengeKey)

private theorem isPPT_brokenWordPCSAttacker
    {rootExtract expandKDF chainKDF : List Bool → List Bool → List Bool}
    (hrootExtract : ComputableInPolyTime (fun p : List Bool × List Bool => rootExtract p.1 p.2)
      (encProd encBits encBits) encBits)
    (hexpandKDF : ComputableInPolyTime (fun p : List Bool × List Bool => expandKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hchainKDF : ComputableInPolyTime (fun p : List Bool × List Bool => chainKDF p.1 p.2)
      (encProd encBits encBits) encBits) :
    (brokenWordPCSAttacker rootExtract expandKDF chainKDF).IsPPT := by
  realize_ppt [WordPCSAdversary.IsPPT, brokenWordPCSAttacker, wordRootKDF, wordChainKDF]

-- Negative witness for `wordPCSRealGame` / `wordPCSIdealGame` under a static zero-entropy KEM.
private example {rootExtract expandKDF chainKDF : List Bool → List Bool → List Bool}
    (hrootExtract : ComputableInPolyTime (fun p : List Bool × List Bool => rootExtract p.1 p.2)
      (encProd encBits encBits) encBits)
    (hrootLen : ∀ k q, q.length = k.length → (rootExtract k q).length = k.length)
    (hexpandKDF : ComputableInPolyTime (fun p : List Bool × List Bool => expandKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hexpandLen : ∀ key query, query.length = 2 → (expandKDF key query).length = key.length)
    (hchainKDF : ComputableInPolyTime (fun p : List Bool × List Bool => chainKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hchainLen : ∀ key query, query.length = 2 → (chainKDF key query).length = key.length) :
    ¬ Game.Indistinguishable
      (fun A n => ProbComp.eval (wordPCSRealGame brokenStaticKeyGen brokenStaticEncaps
        rootExtract expandKDF chainKDF A n))
      (fun A n => ProbComp.eval (wordPCSIdealGame brokenStaticKeyGen brokenStaticEncaps
        rootExtract expandKDF chainKDF A n))
      WordPCSAdversary.IsPPT := by
  refine Game.not_indistinguishable_of_pure_true_uniformList
    (isPPT_brokenWordPCSAttacker hrootExtract hexpandKDF hchainKDF) BitString.uniformList
    (fun n rk0 =>
      let root0 := wordRootKDF rootExtract expandKDF rk0 (List.replicate n false)
      let root1 := wordRootKDF rootExtract expandKDF root0.nextRootKey (List.replicate n false)
      (wordChainKDF chainKDF root1.initEpochChainKey).2)
    (fun n rk0 hrk0 => ?_) (fun n => ?_) (fun n => ?_)
  · have hlen0 : rk0.length = n := BitString.length_of_mem_support_uniformList hrk0
    let prk0 := rootExtract rk0 (List.replicate n false)
    have hprk0 : prk0.length = n := by
      simpa [prk0, hlen0] using hrootLen rk0 (List.replicate n false) (by simp [hlen0])
    let rk1 := expandKDF prk0 [false, false]
    have hrk1 : rk1.length = n := by
      simpa [rk1, hprk0] using hexpandLen prk0 [false, false] rfl
    let prk1 := rootExtract rk1 (List.replicate n false)
    have hprk1 : prk1.length = n := by
      simpa [prk1, hrk1] using hrootLen rk1 (List.replicate n false) (by simp [hrk1])
    let ck1 := expandKDF prk1 [false, true]
    have hck1 : ck1.length = n := by
      simpa [ck1, hprk1] using hexpandLen prk1 [false, true] rfl
    simpa [wordRootKDF, wordChainKDF, prk0, rk1, prk1, ck1, hck1] using
      hchainLen ck1 [true, false] rfl
  · simp only [wordPCSRealGame, brokenStaticKeyGen, brokenStaticEncaps, brokenWordPCSAttacker,
      beq_self_eq_true, pmf_norm, PMF.bind_const]
  · simp only [wordPCSIdealGame, brokenStaticKeyGen, brokenStaticEncaps, brokenWordPCSAttacker,
      pmf_norm, BitString.eval_sampleList]

end Cslib.Crypto.Protocols.Messaging.DoubleRatchet
