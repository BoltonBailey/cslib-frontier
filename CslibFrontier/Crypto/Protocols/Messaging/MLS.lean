/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.Messaging.TreeKEM
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Crypto.Game.UniformListGuess
import CslibFrontier.Crypto.Protocols.Messaging.Common
import CslibFrontier.Probability.BitString.UniformSplit
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# IETF MLS Epoch Key Schedule and Group Session

Formalization of the IETF Messaging Layer Security (MLS) epoch key schedule and per-member group
session execution after [RFC9420] and [AlwenCorettiDodisTse2020], connecting `TreeKEM` commit
secrets, previous `init_secret`, and `GroupContext` into `joiner_secret` (via an explicit keyed
extractor `extractKDF`, rather than XOR), `epoch_secret`, `application_secret`, `confirmation_key`,
and next `init_secret`.

Scope: stateful multi-member session agreement (`mlsCommitEpoch_group_agreement`) and algebraic
context binding (`mls_groupContext_binding_of_injective`) are proved on typed per-member records
(`GroupContext`, `EpochSecrets`, `MLSSchedule`, `MLSMemberState`), where each member stores only
the shared public ratchet tree plus its own direct-path private keys and `mlsProcessCommit`
validates `groupId` and `epoch + 1`, reads/applies `UpdatePath.pathPublicKeys`, and returns the
updated `MLSMemberState` alongside `EpochSecrets`. The word-level `wordMLSSchedule` instantiates
`MLSSchedule` on `n`-bit secrets with an explicit `extractKDF` combiner so
`mlsCommitEpoch_group_agreement` applies directly to `(wordTreeKEMScheme, wordMLSSchedule)` and
`eval_mlsCommitEpoch_word_eq` bridges two-epoch execution on a height-`m` populated-copath public
ratchet tree to `mlsTreeKEMPCSRealGame`. The computational security theorems
(`mls_singleEpochFS_step`, `mls_treeKEM_passivePCSHealing_step`,
`mls_groupContext_twoContextSep_step`) are **intermediate steps** toward full [RFC9420] /
[AlwenCorettiDodisTse2020] security: they model uniform strict PPT passive distinguishers, fixed
tree height `m`, single-epoch passive compromise and honest healing commits with persistent
singleton-resolution copath KEM keys, right-keyed extraction PRF `PseudorandomFunction
(Function.swap extractKDF)`, and fixed polynomial-time `GroupContext` encodings. PSK injection,
external commits, confirmation-tag MAC verification, fresh direct-path public keys in the
adversary view, Welcome messages, and an active adversary / delivery service remain out of scope.

## Main definitions

* `Cslib.Crypto.Protocols.Messaging.MLS.GroupContext`,
  `Cslib.Crypto.Protocols.Messaging.MLS.EpochSecrets`,
  `Cslib.Crypto.Protocols.Messaging.MLS.MLSSchedule`,
  `Cslib.Crypto.Protocols.Messaging.MLS.MLSSchedule.deriveEpoch`,
  `Cslib.Crypto.Protocols.Messaging.MLS.MLSMemberState`,
  `Cslib.Crypto.Protocols.Messaging.MLS.mlsCommitEpoch`,
  `Cslib.Crypto.Protocols.Messaging.MLS.mlsProcessCommit`: typed MLS key schedule and stateful
  per-member group session transitions.
* `Cslib.Crypto.Protocols.Messaging.MLS.wordMLSSchedule`: word-level `MLSSchedule` instance
  using an explicit `extractKDF` combiner matching the computational MLS games.
* `Cslib.Crypto.Protocols.Messaging.MLS.MLSEpochFSView`,
  `Cslib.Crypto.Protocols.Messaging.MLS.MLSEpochFSAdversary`,
  `Cslib.Crypto.Protocols.Messaging.MLS.mlsEpochFSRealGame`,
  `Cslib.Crypto.Protocols.Messaging.MLS.mlsEpochFSIdealGame`: structured single-epoch MLS Forward
  Secrecy view, typed adversary class, and games.
* `Cslib.Crypto.Protocols.Messaging.MLS.MLSPCSView`,
  `Cslib.Crypto.Protocols.Messaging.MLS.MLSPCSAdversary`,
  `Cslib.Crypto.Protocols.Messaging.MLS.mlsTreeKEMPCSRealGame`,
  `Cslib.Crypto.Protocols.Messaging.MLS.mlsTreeKEMPCSIdealGame`,
  `Cslib.Crypto.Protocols.Messaging.MLS.mlsToTreeKEMDistinguisher`,
  `Cslib.Crypto.Protocols.Messaging.MLS.mlsPostTreeKEMToFSDistinguisher`: structured passive
  TreeKEM + MLS PCS view, typed adversary class, games, and certified PPT reductions.
* `Cslib.Crypto.Protocols.Messaging.MLS.MLSContextSepView`,
  `Cslib.Crypto.Protocols.Messaging.MLS.MLSContextSepAdversary`,
  `Cslib.Crypto.Protocols.Messaging.MLS.mlsContextSepRealGame`,
  `Cslib.Crypto.Protocols.Messaging.MLS.mlsContextSepIdealGame`: structured two-context
  group-context domain separation view, typed adversary class, and games.

## Main results

* `Cslib.Crypto.Protocols.Messaging.MLS.mlsCommitEpoch_group_agreement`,
  `Cslib.Crypto.Protocols.Messaging.MLS.mls_groupContext_binding_of_injective`: stateful
  multi-member session agreement (keys, context, public tree, and local invariants) and algebraic
  group-context binding.
* `Cslib.Crypto.Protocols.Messaging.MLS.eval_mlsCommitEpoch_word_eq`: distributional bridge
  connecting two-epoch `wordTreeKEMScheme` + `wordMLSSchedule` commits to `mlsTreeKEMPCSRealGame`.
* `Cslib.Crypto.Protocols.Messaging.MLS.mls_singleEpochFS_step`: single-epoch passive MLS
  Forward Secrecy step under `PseudorandomFunctionOver`.
* `Cslib.Crypto.Protocols.Messaging.MLS.isPPT_mlsToTreeKEMDistinguisher`,
  `Cslib.Crypto.Protocols.Messaging.MLS.isPPT_mlsPostTreeKEMToFSDistinguisher`,
  `Cslib.Crypto.Protocols.Messaging.MLS.mls_treeKEM_passivePCSHealing_step`: certified PPT
  reductions and passive fixed-height-`m` TreeKEM + MLS PCS healing step.
* `Cslib.Crypto.Protocols.Messaging.MLS.mls_groupContext_twoContextSep_step`: passive two-context
  group-context domain separation step under `PseudorandomFunctionOver`.

## References

* [R. Barnes, B. Beurdouche, R. Robert, J. Millican, E. Omara, K. Cohn-Gordon, *The Messaging
  Layer Security (MLS) Protocol*][RFC9420], RFC 9420, July 2023.
* [J. Alwen, S. Coretti, Y. Dodis, Y. Tselekounis, *Security Analysis and Improvements for the
  IETF MLS Standard for Group Messaging*][AlwenCorettiDodisTse2020], CRYPTO 2020.
-/

public section

namespace Cslib.Crypto.Protocols.Messaging.MLS

open Cslib.Crypto Cslib.Crypto.Encryption Cslib.Crypto.Protocols.Messaging
open Cslib.Crypto.Protocols.Messaging.TreeKEM Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### MLS Group Context, Key Schedule, and Session State -/

@[expose] section GroupContextType

/-- MLS `GroupContext` binding group identity, epoch counter, ratchet-tree hash, and confirmed
transcript hash (after [RFC9420]). -/
@[ext]
structure GroupContext (GroupId TreeHash TranscriptHash : Type) where
  /-- Unique identifier of the MLS group. -/
  groupId : GroupId
  /-- Monotonically increasing epoch counter. -/
  epoch : ℕ
  /-- Hash commitment to the current ratchet tree. -/
  treeHash : TreeHash
  /-- Running hash of the confirmed commit transcript. -/
  confirmedTranscriptHash : TranscriptHash
  deriving DecidableEq

end GroupContextType

/-- Complete set of intermediate and output secrets derived during one MLS epoch ([RFC9420]). -/
structure EpochSecrets (Key : Type) where
  /-- Joiner secret combining previous `init_secret` and TreeKEM `commit_secret`. -/
  joinerSecret : Key
  /-- Epoch secret binding `joiner_secret` to `GroupContext` (erased after expansion). -/
  epochSecret : Key
  /-- Application secret used to encrypt group messages in this epoch. -/
  applicationSecret : Key
  /-- Confirmation key used to authenticate the commit transcript. -/
  confirmationKey : Key
  /-- Next epoch's `init_secret` carried forward across the epoch boundary. -/
  nextInitSecret : Key

/-- Deterministic MLS epoch key schedule parameterized by key and context types ([RFC9420]). -/
structure MLSSchedule (Key Context : Type) where
  /-- Combine previous `init_secret` and TreeKEM `commit_secret` into `joiner_secret`. -/
  extractJoiner : Key → Key → Key
  /-- Bind `joiner_secret` and `GroupContext` into `epoch_secret`. -/
  extractEpoch : Key → Context → Key
  /-- Derive `application_secret` from `epoch_secret`. -/
  deriveApplication : Key → Key
  /-- Derive `confirmation_key` from `epoch_secret`. -/
  deriveConfirmation : Key → Key
  /-- Derive next epoch's `init_secret` from `epoch_secret`. -/
  deriveNextInit : Key → Key

namespace MLSSchedule

variable {Key Context : Type}

/-- Evaluate one full epoch of the MLS key schedule from `(prevInitSecret, commitSecret, ctx)`. -/
@[expose] def deriveEpoch (sched : MLSSchedule Key Context) (prevInitSecret commitSecret : Key)
    (ctx : Context) : EpochSecrets Key :=
  let joiner := sched.extractJoiner prevInitSecret commitSecret
  let epochSec := sched.extractEpoch joiner ctx
  ⟨joiner, epochSec, sched.deriveApplication epochSec, sched.deriveConfirmation epochSec,
    sched.deriveNextInit epochSec⟩

/-- `joinerSecret` field of `deriveEpoch`. -/
@[simp, scoped grind =]
theorem deriveEpoch_joinerSecret (sched : MLSSchedule Key Context)
    (prevInit commitSec : Key) (ctx : Context) :
    (sched.deriveEpoch prevInit commitSec ctx).joinerSecret =
      sched.extractJoiner prevInit commitSec := by rfl

/-- `epochSecret` field of `deriveEpoch`. -/
@[simp, scoped grind =]
theorem deriveEpoch_epochSecret (sched : MLSSchedule Key Context)
    (prevInit commitSec : Key) (ctx : Context) :
    (sched.deriveEpoch prevInit commitSec ctx).epochSecret =
      sched.extractEpoch (sched.extractJoiner prevInit commitSec) ctx := by rfl

/-- `applicationSecret` field of `deriveEpoch`. -/
@[simp, scoped grind =]
theorem deriveEpoch_applicationSecret (sched : MLSSchedule Key Context)
    (prevInit commitSec : Key) (ctx : Context) :
    (sched.deriveEpoch prevInit commitSec ctx).applicationSecret =
      sched.deriveApplication (sched.extractEpoch (sched.extractJoiner prevInit commitSec) ctx) :=
  by rfl

/-- `confirmationKey` field of `deriveEpoch`. -/
@[simp, scoped grind =]
theorem deriveEpoch_confirmationKey (sched : MLSSchedule Key Context)
    (prevInit commitSec : Key) (ctx : Context) :
    (sched.deriveEpoch prevInit commitSec ctx).confirmationKey =
      sched.deriveConfirmation (sched.extractEpoch (sched.extractJoiner prevInit commitSec) ctx) :=
  by rfl

/-- `nextInitSecret` field of `deriveEpoch`. -/
@[simp, scoped grind =]
theorem deriveEpoch_nextInitSecret (sched : MLSSchedule Key Context)
    (prevInit commitSec : Key) (ctx : Context) :
    (sched.deriveEpoch prevInit commitSec ctx).nextInitSecret =
      sched.deriveNextInit (sched.extractEpoch (sched.extractJoiner prevInit commitSec) ctx) :=
  by rfl

end MLSSchedule

/-- Local MLS session state held by one group member across epoch boundaries (after [RFC9420]):
pairs the member's `TreeKEM.MemberState` (shared public ratchet tree plus own direct-path private
secrets only) with `GroupContext`, carried `init_secret`, and derived epoch keys while erasing
`joiner_secret` and `epoch_secret`. -/
structure MLSMemberState (h : ℕ) (PK SK Secret GroupId TreeHash TranscriptHash : Type) where
  /-- Member's local TreeKEM state (public ratchet tree and own direct-path private keys). -/
  memberState : MemberState h PK SK Secret
  /-- Current MLS `GroupContext`. -/
  context : GroupContext GroupId TreeHash TranscriptHash
  /-- Carried `init_secret` for deriving the next epoch. -/
  initSecret : Secret
  /-- Active `application_secret` for the current epoch. -/
  currentAppSecret : Secret
  /-- Active `confirmation_key` for the current epoch. -/
  currentConfirmationKey : Secret

section GroupSession

variable {h : ℕ} {PK SK CT Secret GroupId TreeHash TranscriptHash : Type}

/-- Execute an MLS commit epoch for committing member `st`: run `treeKEMCreateCommit`, advance
`GroupContext.epoch`, evaluate `sched.deriveEpoch`, and erase intermediate `joinerSecret` and
`epochSecret` in the updated `MLSMemberState`. -/
@[expose] def mlsCommitEpoch (S : TreeKEMScheme PK SK CT Secret)
    (sched : MLSSchedule Secret (GroupContext GroupId TreeHash TranscriptHash))
    (st : MLSMemberState h PK SK Secret GroupId TreeHash TranscriptHash)
    (s0 : Secret) (nextTreeHash : TreeHash) (nextTranscriptHash : TranscriptHash) :
    ProbComp (MLSMemberState h PK SK Secret GroupId TreeHash TranscriptHash ×
      TreeCommit h PK CT Secret × GroupContext GroupId TreeHash TranscriptHash) := do
  let (nextMemberSt, commit) ← treeKEMCreateCommit S st.memberState s0
  let nextCtx : GroupContext GroupId TreeHash TranscriptHash :=
    ⟨st.context.groupId, st.context.epoch + 1, nextTreeHash, nextTranscriptHash⟩
  let sec := sched.deriveEpoch st.initSecret commit.commitSecret nextCtx
  let nextSt : MLSMemberState h PK SK Secret GroupId TreeHash TranscriptHash :=
    ⟨nextMemberSt, nextCtx, sec.nextInitSecret, sec.applicationSecret, sec.confirmationKey⟩
  return (nextSt, commit, nextCtx)

/-- Process an incoming MLS commit for receiving member `st`: validate `nextCtx.groupId` and
`nextCtx.epoch = st.context.epoch + 1`, advance `st.memberState` and recover `commitSecret` via
`treeKEMProcessCommit` (applying `upd.pathPublicKeys` and updating shared-ancestor private keys),
evaluate `sched.deriveEpoch`, and return the updated `MLSMemberState` alongside `EpochSecrets`. -/
@[expose] def mlsProcessCommit [DecidableEq PK] [DecidableEq GroupId]
    (S : TreeKEMScheme PK SK CT Secret)
    (sched : MLSSchedule Secret (GroupContext GroupId TreeHash TranscriptHash))
    (st : MLSMemberState h PK SK Secret GroupId TreeHash TranscriptHash)
    (upd : UpdatePath h PK CT)
    (nextCtx : GroupContext GroupId TreeHash TranscriptHash) :
    Option (MLSMemberState h PK SK Secret GroupId TreeHash TranscriptHash × EpochSecrets Secret) :=
  if nextCtx.groupId = st.context.groupId ∧ nextCtx.epoch = st.context.epoch + 1 then
    (treeKEMProcessCommit S st.memberState upd).map fun p =>
      let sec := sched.deriveEpoch st.initSecret p.2 nextCtx
      (⟨p.1, nextCtx, sec.nextInitSecret, sec.applicationSecret, sec.confirmationKey⟩, sec)
  else none

/-- **Stateful End-to-End MLS Group Session Agreement**: if `S` is a correct `TreeKEMScheme` and
`senderSt` and `memberSt` are synchronized at the same public ratchet tree, `GroupContext`, and
`initSecret` with `MemberInvariant S memberSt.memberState.tree memberSt.memberState.priv`, then
after `senderSt` commits via `mlsCommitEpoch`, `memberSt` processes the commit via
`mlsProcessCommit` into an updated state `nextMemberSt` agreeing identically with `nextSenderSt` on
the updated public ratchet tree, `GroupContext`, `initSecret`, `currentAppSecret`, and
`currentConfirmationKey`, while preserving `MemberInvariant` for both parties. -/
theorem mlsCommitEpoch_group_agreement [DecidableEq PK] [DecidableEq GroupId]
    {S : TreeKEMScheme PK SK CT Secret}
    {sched : MLSSchedule Secret (GroupContext GroupId TreeHash TranscriptHash)}
    {senderSt memberSt : MLSMemberState h PK SK Secret GroupId TreeHash TranscriptHash}
    (hS : S.Correct)
    (htree : memberSt.memberState.tree = senderSt.memberState.tree)
    (hctx : memberSt.context = senderSt.context)
    (hinit : memberSt.initSecret = senderSt.initSecret)
    (hne : senderSt.memberState.priv.leaf ≠ memberSt.memberState.priv.leaf)
    (hact : (senderSt.memberState.tree.node
      (leafPos memberSt.memberState.priv.leaf)).isBlank = false)
    (hinv : MemberInvariant S memberSt.memberState.tree memberSt.memberState.priv)
    (s0 : Secret) (nextTreeHash : TreeHash) (nextTranscriptHash : TranscriptHash)
    {nextSenderSt : MLSMemberState h PK SK Secret GroupId TreeHash TranscriptHash}
    {commit : TreeCommit h PK CT Secret}
    {nextCtx : GroupContext GroupId TreeHash TranscriptHash}
    (hcomm : (nextSenderSt, commit, nextCtx) ∈ (ProbComp.eval
      (mlsCommitEpoch S sched senderSt s0 nextTreeHash nextTranscriptHash)).support) :
    (∃ nextMemberSt sec,
      mlsProcessCommit S sched memberSt commit.updatePath nextCtx = some (nextMemberSt, sec) ∧
      nextMemberSt.memberState.tree = nextSenderSt.memberState.tree ∧
      nextMemberSt.context = nextSenderSt.context ∧
      nextMemberSt.initSecret = nextSenderSt.initSecret ∧
      nextMemberSt.currentAppSecret = nextSenderSt.currentAppSecret ∧
      nextMemberSt.currentConfirmationKey = nextSenderSt.currentConfirmationKey ∧
      sec.applicationSecret = nextSenderSt.currentAppSecret ∧
      sec.confirmationKey = nextSenderSt.currentConfirmationKey ∧
      sec.nextInitSecret = nextSenderSt.initSecret ∧
      MemberInvariant S nextMemberSt.memberState.tree nextMemberSt.memberState.priv) ∧
    nextSenderSt.context.epoch = senderSt.context.epoch + 1 ∧
    MemberInvariant S nextSenderSt.memberState.tree nextSenderSt.memberState.priv := by
  supp_cases hcomm [mlsCommitEpoch] with ⟨⟨nextSenderMem, comm⟩, htk, rfl, rfl, rfl⟩
  obtain ⟨⟨nextMem, hproc, htreeEq, hinvMem⟩, hinvSender⟩ :=
    treeKEM_group_key_agreement hS htree hne hact hinv s0 htk
  have hcheck :
      (⟨senderSt.context.groupId, senderSt.context.epoch + 1, nextTreeHash, nextTranscriptHash⟩ :
          GroupContext GroupId TreeHash TranscriptHash).groupId = memberSt.context.groupId ∧
      (⟨senderSt.context.groupId, senderSt.context.epoch + 1, nextTreeHash, nextTranscriptHash⟩ :
          GroupContext GroupId TreeHash TranscriptHash).epoch = memberSt.context.epoch + 1 := by
    simp [hctx]
  set nextCtxVal : GroupContext GroupId TreeHash TranscriptHash :=
    ⟨senderSt.context.groupId, senderSt.context.epoch + 1, nextTreeHash, nextTranscriptHash⟩
  set secMem := sched.deriveEpoch memberSt.initSecret commit.commitSecret nextCtxVal
  have hsecEq : secMem = sched.deriveEpoch senderSt.initSecret commit.commitSecret nextCtxVal := by
    simp only [secMem, hinit]
  refine ⟨⟨⟨nextMem, nextCtxVal, secMem.nextInitSecret, secMem.applicationSecret,
      secMem.confirmationKey⟩, secMem, ?_, htreeEq, rfl, by rw [hsecEq], by rw [hsecEq],
    by rw [hsecEq], by rw [hsecEq], by rw [hsecEq], by rw [hsecEq], hinvMem⟩, rfl, hinvSender⟩
  simp only [mlsProcessCommit, ite_eq_left hcheck, hproc, Option.map_some, secMem, nextCtxVal]

/-- **Algebraic Group-Context Binding**: when `extractEpoch` is injective in the context and
`deriveApplication` is injective, distinct `GroupContext`s always yield distinct
`applicationSecret`s. -/
theorem mls_groupContext_binding_of_injective {Key Context : Type}
    (sched : MLSSchedule Key Context)
    (hctxInj : ∀ joiner, Function.Injective (sched.extractEpoch joiner))
    (happInj : Function.Injective sched.deriveApplication)
    (prevInit commitSec : Key) {ctx₁ ctx₂ : Context} (hne : ctx₁ ≠ ctx₂) :
    (sched.deriveEpoch prevInit commitSec ctx₁).applicationSecret ≠
      (sched.deriveEpoch prevInit commitSec ctx₂).applicationSecret := by
  intro heq
  exact hne (hctxInj _ (happInj heq))

end GroupSession

/-! ### Word-Level MLS Schedule, Structured Views, and Computational Security -/

/-- Word-level `MLSSchedule` at security parameter `n` on `n`-bit secrets and encoded
`GroupContext`s, combining `(prevInit, commitSecret)` via an explicit keyed extractor `extractKDF`
(modeling RFC 9420 `Extract`, after [RFC9420]) and matching `mlsEpochFSRealGame`,
`mlsTreeKEMPCSRealGame`, and `mlsContextSepRealGame`. -/
def wordMLSSchedule {GroupId TreeHash TranscriptHash : Type}
    (encCtx : GroupContext GroupId TreeHash TranscriptHash → List Bool)
    (extractKDF ctxKDF expandKDF : List Bool → List Bool → List Bool)
    (ctxLen : ℕ → ℕ)
    (hextractLen : ∀ k q, q.length = k.length → (extractKDF k q).length = k.length)
    (hctxLen : ∀ k q, q.length = ctxLen k.length → (ctxKDF k q).length = k.length)
    (hexpandLen : ∀ k q, q.length = 2 → (expandKDF k q).length = k.length)
    (n : ℕ) (hctxEnc : ∀ ctx, (encCtx ctx).length = ctxLen n) :
    MLSSchedule { s : List Bool // s.length = n }
      (GroupContext GroupId TreeHash TranscriptHash) where
  extractJoiner prevInit commitSec :=
    ⟨extractKDF prevInit.val commitSec.val, by
      simpa [prevInit.property] using
        hextractLen prevInit.val commitSec.val (by rw [commitSec.property, prevInit.property])⟩
  extractEpoch joiner ctx :=
    ⟨ctxKDF joiner.val (encCtx ctx), by
      simpa [joiner.property] using
        hctxLen joiner.val (encCtx ctx) (by simpa [joiner.property] using hctxEnc ctx)⟩
  deriveApplication epochSec :=
    ⟨expandKDF epochSec.val [false, false], by
      simpa [epochSec.property] using hexpandLen epochSec.val [false, false] rfl⟩
  deriveConfirmation epochSec :=
    ⟨expandKDF epochSec.val [false, true], by
      simpa [epochSec.property] using hexpandLen epochSec.val [false, true] rfl⟩
  deriveNextInit epochSec :=
    ⟨expandKDF epochSec.val [true, false], by
      simpa [epochSec.property] using hexpandLen epochSec.val [true, false] rfl⟩

/-- Adversary view in the word-level MLS epoch Forward Secrecy game. -/
structure MLSEpochFSView where
  /-- Compromised epoch `confirmation_key`. -/
  confirmationKey : List Bool
  /-- Compromised epoch `next_init_secret`. -/
  nextInitSecret : List Bool
  /-- Real or uniform challenge `application_secret`. -/
  challengeAppSecret : List Bool

/-- Encoding of `MLSEpochFSView` as the framed triple of its fields. -/
enc_structure encMLSEpochFSView : MLSEpochFSView where
  confirmationKey : encBits, nextInitSecret : encBits, challengeAppSecret : encBits

/-- Typed adversary for the word-level MLS epoch Forward Secrecy games. -/
abbrev MLSEpochFSAdversary : Type := ℕ → MLSEpochFSView → ProbComp Bool

/-- Uniform strict PPT admissibility for `MLSEpochFSAdversary` on `(1ⁿ, view)`. -/
@[expose] def MLSEpochFSAdversary.IsPPT (A : MLSEpochFSAdversary) : Prop :=
  IsPPTOn (encProd encUnary encMLSEpochFSView) encBool (fun p => A p.1 p.2)

/-- Adversary view in the end-to-end word-level TreeKEM + MLS PCS healing game. -/
structure MLSPCSView where
  /-- Compromised epoch-`t` `init_secret`. -/
  prevInitSecret : List Bool
  /-- Compromised epoch-`t` TreeKEM leaf secret of the updating member. -/
  leakedOldLeaf : List Bool
  /-- Epoch-`t` TreeKEM copath ciphertexts under the persistent copath public keys. -/
  oldCopathEntries : List CopathEntry
  /-- Epoch-`(t + 1)` healing TreeKEM copath ciphertexts. -/
  newCopathEntries : List CopathEntry
  /-- Compromised epoch-`(t + 1)` `confirmation_key`. -/
  confirmationKey : List Bool
  /-- Compromised epoch-`(t + 1)` `next_init_secret`. -/
  nextInitSecret : List Bool
  /-- Real or uniform challenge epoch-`(t + 1)` `application_secret`. -/
  challengeAppSecret : List Bool

/-- Encoding of `MLSPCSView` as the framed tuple of its fields. -/
enc_structure encMLSPCSView : MLSPCSView where
  prevInitSecret : encBits,
  leakedOldLeaf : encBits,
  oldCopathEntries : (encList encCopathEntry),
  newCopathEntries : (encList encCopathEntry),
  confirmationKey : encBits,
  nextInitSecret : encBits,
  challengeAppSecret : encBits

/-- Typed adversary for the end-to-end word-level TreeKEM + MLS PCS healing games. -/
abbrev MLSPCSAdversary : Type := ℕ → MLSPCSView → ProbComp Bool

/-- Uniform strict PPT admissibility for `MLSPCSAdversary` on `(1ⁿ, view)`. -/
@[expose] def MLSPCSAdversary.IsPPT (A : MLSPCSAdversary) : Prop :=
  IsPPTOn (encProd encUnary encMLSPCSView) encBool (fun p => A p.1 p.2)

/-- Adversary view in the word-level MLS group-context domain-separation game. -/
structure MLSContextSepView where
  /-- Epoch secret derived under the first group context (or independent uniform). -/
  epochSecret₁ : List Bool
  /-- Epoch secret derived under the second group context (or independent uniform). -/
  epochSecret₂ : List Bool

/-- Encoding of `MLSContextSepView` as the framed pair of its fields. -/
enc_structure encMLSContextSepView : MLSContextSepView where
  epochSecret₁ : encBits, epochSecret₂ : encBits

/-- Typed adversary for the word-level MLS group-context domain-separation games. -/
abbrev MLSContextSepAdversary : Type := ℕ → MLSContextSepView → ProbComp Bool

/-- Uniform strict PPT admissibility for `MLSContextSepAdversary` on `(1ⁿ, view)`. -/
@[expose] def MLSContextSepAdversary.IsPPT (A : MLSContextSepAdversary) : Prop :=
  IsPPTOn (encProd encUnary encMLSContextSepView) encBool (fun p => A p.1 p.2)

/-! ### Computational MLS Epoch Forward Secrecy -/

/-- MLS Epoch Forward Secrecy real game: erases `epoch_secret` after expansion, leaks
`(confirmationKey, nextInitSecret)`, and challenges the real `application_secret`. -/
noncomputable def mlsEpochFSRealGame (expandKDF : List Bool → List Bool → List Bool)
    (A : MLSEpochFSAdversary) (n : ℕ) : ProbComp Bool := do
  let epochSec ← BitString.sampleList n
  A n ⟨expandKDF epochSec [false, true], expandKDF epochSec [true, false],
    expandKDF epochSec [false, false]⟩

/-- MLS Epoch Forward Secrecy ideal game: replaces `application_secret` with an independent
uniform `n`-bit string. -/
noncomputable def mlsEpochFSIdealGame (expandKDF : List Bool → List Bool → List Bool)
    (A : MLSEpochFSAdversary) (n : ℕ) : ProbComp Bool := do
  let epochSec ← BitString.sampleList n
  let appIdeal ← BitString.sampleList n
  A n ⟨expandKDF epochSec [false, true], expandKDF epochSec [true, false], appIdeal⟩

private noncomputable def mlsEpochFSGame (expandKDF : List Bool → List Bool → List Bool)
    (useIdeal : Bool) (A : MLSEpochFSAdversary) (n : ℕ) : ProbComp Bool :=
  if useIdeal then mlsEpochFSIdealGame expandKDF A n else mlsEpochFSRealGame expandKDF A n

private noncomputable def mlsEpochFSPostproc (useIdeal : Bool) (A : MLSEpochFSAdversary) :
    Distinguisher := fun n triple => do
  let appSec := triple.take n
  let rest := triple.drop n
  if useIdeal then
    let appIdeal ← BitString.sampleList n
    A n ⟨rest.take n, rest.drop n, appIdeal⟩
  else
    A n ⟨rest.take n, rest.drop n, appSec⟩

private theorem isPPT_mlsEpochFSPostproc (useIdeal : Bool) {A : MLSEpochFSAdversary}
    (hA : A.IsPPT) : IsPPT encBool (mlsEpochFSPostproc useIdeal A) := by
  dsimp only [MLSEpochFSAdversary.IsPPT] at hA
  realize_ppt [mlsEpochFSPostproc]

private theorem eval_mlsEpochFSGame_eq_prg {expandKDF : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = 2 → (expandKDF key query).length = key.length)
    (useIdeal : Bool) (A : MLSEpochFSAdversary) (n : ℕ) :
    ProbComp.eval (mlsEpochFSGame expandKDF useIdeal A n) =
      distinguishingGame (generatorEnsemble (prgFromPRF expandKDF (fun _ => 3) (fun _ => 2)
        (fun _ => threeTwoBitTags)) n) (mlsEpochFSPostproc useIdeal A n) := by
  cases useIdeal <;>
    (simp only [mlsEpochFSGame, mlsEpochFSRealGame, mlsEpochFSIdealGame, mlsEpochFSPostproc,
      distinguishingGame_eq_bind, generatorEnsemble, Bool.false_eq_true, ↓reduceIte, pmf_norm,
      BitString.eval_sampleList]
     refine Probability.PMF.bind_congr_on_support _ _ _ fun seed hseed => ?_
     obtain ⟨h0, h1, h2⟩ := prgFromPRF_threeTwoBitTags_split hlen
       (BitString.length_of_mem_support_uniformList hseed)
     simp only [h0, h1, h2])

private theorem eval_mlsEpochFSPostproc_uniform_eq (A : MLSEpochFSAdversary) (n : ℕ) :
    distinguishingGame (BitString.uniformList (3 * n)) (mlsEpochFSPostproc false A n) =
      distinguishingGame (BitString.uniformList (3 * n)) (mlsEpochFSPostproc true A n) := by
  simp only [distinguishingGame_eq_bind, mlsEpochFSPostproc, Bool.false_eq_true, ↓reduceIte,
    ProbComp.eval_bind, BitString.eval_sampleList, PMF.monad_bind_eq_bind]
  rw [show 3 * n = n + (n + n) by omega,
    BitString.uniformList_bind_split3 n n n (fun app conf next =>
      ProbComp.eval (A n ⟨conf, next, app⟩)),
    BitString.uniformList_bind_split3 n n n (fun _ conf next =>
      (BitString.uniformList n).bind fun appIdeal => ProbComp.eval (A n ⟨conf, next, appIdeal⟩)),
    PMF.bind_const]
  pmf_swap

/-- **Intermediate Step — Single-Epoch Passive MLS Forward Secrecy**: falls short of full
multi-epoch active MLS security ([RFC9420], [AlwenCorettiDodisTse2020]) because it considers a
single isolated epoch initialized from a uniform `epoch_secret` against a passive uniform strict
PPT `MLSEpochFSAdversary`. Under `PseudorandomFunctionOver (fun _ => 2) id expandKDF`, erasing
`epoch_secret` after expanding `(application_secret, confirmation_key, next_init_secret)` ensures
that compromising `(confirmation_key, next_init_secret)` yields negligible advantage on
`application_secret`. -/
theorem mls_singleEpochFS_step {expandKDF : List Bool → List Bool → List Bool}
    (hexpand : PseudorandomFunctionOver (fun _ => 2) id expandKDF) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (mlsEpochFSRealGame expandKDF A n))
      (fun A n => ProbComp.eval (mlsEpochFSIdealGame expandKDF A n))
      MLSEpochFSAdversary.IsPPT := by
  have hprg := indistinguishable_prgFromPRF hexpand (fun _ => threeTwoBitTags)
    (ComputableInPolyTime.const _) ComputableInPolyTime.id'
  have hstep (b : Bool) : Game.Indistinguishable
      (fun A n => ProbComp.eval (mlsEpochFSGame expandKDF b A n))
      (fun A n => distinguishingGame (BitString.uniformList (3 * n))
        (mlsEpochFSPostproc b A n)) MLSEpochFSAdversary.IsPPT := fun A hA =>
    (hprg _ (isPPT_mlsEpochFSPostproc b hA)).congr fun n => by
      simp only [id_eq]
      rw [eval_mlsEpochFSGame_eq_prg hexpand.length_eq b A n]
  have hmid : Game.Indistinguishable
      (fun A n => distinguishingGame (BitString.uniformList (3 * n))
        (mlsEpochFSPostproc false A n))
      (fun A n => distinguishingGame (BitString.uniformList (3 * n))
        (mlsEpochFSPostproc true A n)) MLSEpochFSAdversary.IsPPT := fun A _ =>
    negligible_zero.congr fun n => by
      dsimp only
      rw [eval_mlsEpochFSPostproc_uniform_eq, Game.advantage_self]
  exact ((hstep false).trans hmid).trans (hstep true).symm

/-! ### Passive Fixed-Height-`m` TreeKEM + MLS Epoch PCS Healing Step -/

/-- Passive fixed-height-`m` TreeKEM + MLS PCS real game: compromises epoch `t`'s `prevInitSecret`,
`leakedOldLeaf`, and epoch-`t` copath ciphertexts, executes an uncorrupted healing commit
encrypting the iterated path-secret chain `wordPathSecret treeKDF freshLeaf (k + 1)` under the
persistent copath KEM public keys, extracts `joiner_secret = extractKDF prevInit commitSec`,
advances the MLS epoch key schedule bound to `ctxBits n`, leaks
`(confirmationKey, nextInitSecret)`, and challenges epoch `(t + 1)`'s real `applicationSecret`. -/
noncomputable def mlsTreeKEMPCSRealGame (m : ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (treeKDF extractKDF ctxKDF expandKDF : List Bool → List Bool → List Bool)
    (ctxBits : ℕ → List Bool) (A : MLSPCSAdversary) (n : ℕ) : ProbComp Bool := do
  let prevInit ← BitString.sampleList n
  let oldLeaf ← BitString.sampleList n
  let freshLeaf ← BitString.sampleList n
  let (oldEntries, newEntries) ←
    sampleCopathHealingPair keyGen encaps treeKDF n oldLeaf freshLeaf m 0
  let commitSec := treeKDF (wordPathSecret treeKDF freshLeaf m) [true, false]
  let joinerSec := extractKDF prevInit commitSec
  let epochSec := ctxKDF joinerSec (ctxBits n)
  A n ⟨prevInit, oldLeaf, oldEntries, newEntries,
    expandKDF epochSec [false, true], expandKDF epochSec [true, false],
    expandKDF epochSec [false, false]⟩

/-- Passive fixed-height-`m` TreeKEM + MLS PCS ideal game: replaces epoch `(t + 1)`'s
`applicationSecret` with an independent uniform `n`-bit string. -/
noncomputable def mlsTreeKEMPCSIdealGame (m : ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (treeKDF extractKDF ctxKDF expandKDF : List Bool → List Bool → List Bool)
    (ctxBits : ℕ → List Bool) (A : MLSPCSAdversary) (n : ℕ) : ProbComp Bool := do
  let prevInit ← BitString.sampleList n
  let oldLeaf ← BitString.sampleList n
  let freshLeaf ← BitString.sampleList n
  let (oldEntries, newEntries) ←
    sampleCopathHealingPair keyGen encaps treeKDF n oldLeaf freshLeaf m 0
  let commitSec := treeKDF (wordPathSecret treeKDF freshLeaf m) [true, false]
  let joinerSec := extractKDF prevInit commitSec
  let epochSec := ctxKDF joinerSec (ctxBits n)
  let appIdeal ← BitString.sampleList n
  A n ⟨prevInit, oldLeaf, oldEntries, newEntries,
    expandKDF epochSec [false, true], expandKDF epochSec [true, false], appIdeal⟩

private noncomputable def mlsTreeKEMPCSGame (m : ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (treeKDF extractKDF ctxKDF expandKDF : List Bool → List Bool → List Bool)
    (ctxBits : ℕ → List Bool) (useIdeal : Bool) (A : MLSPCSAdversary) (n : ℕ) : ProbComp Bool :=
  if useIdeal then
    mlsTreeKEMPCSIdealGame m keyGen encaps treeKDF extractKDF ctxKDF expandKDF ctxBits A n
  else
    mlsTreeKEMPCSRealGame m keyGen encaps treeKDF extractKDF ctxKDF expandKDF ctxBits A n

/-- Explicit PPT reduction lifting an `MLSPCSAdversary` into a typed `TreeKEMPCSAdversary`. -/
noncomputable def mlsToTreeKEMDistinguisher
    (extractKDF ctxKDF expandKDF : List Bool → List Bool → List Bool)
    (ctxBits : ℕ → List Bool) (useIdeal : Bool) (A : MLSPCSAdversary) :
    TreeKEMPCSAdversary := fun n treeView => do
  let prevInit ← BitString.sampleList n
  let joiner := extractKDF prevInit treeView.challengeCommitSecret
  let epochSec := ctxKDF joiner (ctxBits n)
  let confKey := expandKDF epochSec [false, true]
  let nextInit := expandKDF epochSec [true, false]
  if useIdeal then
    let appIdeal ← BitString.sampleList n
    A n ⟨prevInit, treeView.leakedOldLeaf, treeView.oldCopathEntries, treeView.newCopathEntries,
      confKey, nextInit, appIdeal⟩
  else
    A n ⟨prevInit, treeView.leakedOldLeaf, treeView.oldCopathEntries, treeView.newCopathEntries,
      confKey, nextInit, expandKDF epochSec [false, false]⟩

/-- `mlsToTreeKEMDistinguisher` is uniform strict PPT whenever `extractKDF`, `ctxKDF`, `expandKDF`,
`ctxBits`, and `A` are. -/
theorem isPPT_mlsToTreeKEMDistinguisher
    {extractKDF ctxKDF expandKDF : List Bool → List Bool → List Bool} {ctxBits : ℕ → List Bool}
    (hextractKDF : ComputableInPolyTime (fun p : List Bool × List Bool => extractKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hctxKDF : ComputableInPolyTime (fun p : List Bool × List Bool => ctxKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hexpandKDF : ComputableInPolyTime (fun p : List Bool × List Bool => expandKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hctxBits : ComputableInPolyTime ctxBits encUnary encBits)
    (useIdeal : Bool) {A : MLSPCSAdversary} (hA : A.IsPPT) :
    (mlsToTreeKEMDistinguisher extractKDF ctxKDF expandKDF ctxBits useIdeal A).IsPPT := by
  dsimp only [MLSPCSAdversary.IsPPT] at hA
  realize_ppt [TreeKEMPCSAdversary.IsPPT, mlsToTreeKEMDistinguisher]

private structure MLSExtractAux where
  prevInit : List Bool
  oldLeaf : List Bool
  oldCopathEntries : List CopathEntry
  newCopathEntries : List CopathEntry

private enc_structure encMLSExtractAux : MLSExtractAux where
  prevInit : encBits, oldLeaf : encBits,
  oldCopathEntries : (encList encCopathEntry),
  newCopathEntries : (encList encCopathEntry)

private noncomputable def mlsExtractSampleQ (m : ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (treeKDF : List Bool → List Bool → List Bool)
    (n : ℕ) : ProbComp (MLSExtractAux × List Bool) := do
  let prevInit ← BitString.sampleList n
  let oldLeaf ← BitString.sampleList n
  let freshLeaf ← BitString.sampleList n
  let (oldEntries, newEntries) ←
    sampleCopathHealingPair keyGen encaps treeKDF n oldLeaf freshLeaf m 0
  return (⟨prevInit, oldLeaf, oldEntries, newEntries⟩, prevInit)

private noncomputable def mlsExtractPost
    (ctxKDF expandKDF : List Bool → List Bool → List Bool)
    (ctxBits : ℕ → List Bool) (useIdeal : Bool) (A : MLSPCSAdversary)
    (n : ℕ) (aux : MLSExtractAux) (joinerSec : List Bool) : ProbComp Bool := do
  let epochSec := ctxKDF joinerSec (ctxBits n)
  let confKey := expandKDF epochSec [false, true]
  let nextInit := expandKDF epochSec [true, false]
  if useIdeal then
    let appIdeal ← BitString.sampleList n
    A n ⟨aux.prevInit, aux.oldLeaf, aux.oldCopathEntries, aux.newCopathEntries,
      confKey, nextInit, appIdeal⟩
  else
    A n ⟨aux.prevInit, aux.oldLeaf, aux.oldCopathEntries, aux.newCopathEntries,
      confKey, nextInit, expandKDF epochSec [false, false]⟩

private noncomputable def mlsCtxPostproc (m : ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (treeKDF expandKDF : List Bool → List Bool → List Bool)
    (useIdeal : Bool) (A : MLSPCSAdversary) : Distinguisher := fun n epochSec => do
  let prevInit ← BitString.sampleList n
  let oldLeaf ← BitString.sampleList n
  let freshLeaf ← BitString.sampleList n
  let (oldEntries, newEntries) ←
    sampleCopathHealingPair keyGen encaps treeKDF n oldLeaf freshLeaf m 0
  let confKey := expandKDF epochSec [false, true]
  let nextInit := expandKDF epochSec [true, false]
  if useIdeal then
    let appIdeal ← BitString.sampleList n
    A n ⟨prevInit, oldLeaf, oldEntries, newEntries, confKey, nextInit, appIdeal⟩
  else
    A n ⟨prevInit, oldLeaf, oldEntries, newEntries, confKey, nextInit,
      expandKDF epochSec [false, false]⟩

private theorem isPPT_mlsCtxPostproc (m : ℕ)
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {treeKDF expandKDF : List Bool → List Bool → List Bool}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2))
    (htreeKDF : ComputableInPolyTime (fun p : List Bool × List Bool => treeKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hexpandKDF : ComputableInPolyTime (fun p : List Bool × List Bool => expandKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (useIdeal : Bool) {A : MLSPCSAdversary} (hA : A.IsPPT) :
    IsPPT encBool (mlsCtxPostproc m keyGen encaps treeKDF expandKDF useIdeal A) := by
  dsimp only [MLSPCSAdversary.IsPPT] at hA
  have _ := isPPTOn_sampleCopathHealingPair hkeyGen hencaps htreeKDF 0 m
  realize_ppt [mlsCtxPostproc]

/-- Explicit PPT reduction lifting an `MLSPCSAdversary` into a typed `MLSEpochFSAdversary`. -/
noncomputable def mlsPostTreeKEMToFSDistinguisher (m : ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (treeKDF : List Bool → List Bool → List Bool)
    (A : MLSPCSAdversary) : MLSEpochFSAdversary := fun n fsView => do
  let prevInit ← BitString.sampleList n
  let oldLeaf ← BitString.sampleList n
  let freshLeaf ← BitString.sampleList n
  let (oldEntries, newEntries) ←
    sampleCopathHealingPair keyGen encaps treeKDF n oldLeaf freshLeaf m 0
  A n ⟨prevInit, oldLeaf, oldEntries, newEntries,
    fsView.confirmationKey, fsView.nextInitSecret, fsView.challengeAppSecret⟩

/-- `mlsPostTreeKEMToFSDistinguisher` is uniform strict PPT. -/
theorem isPPT_mlsPostTreeKEMToFSDistinguisher (m : ℕ)
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {treeKDF : List Bool → List Bool → List Bool}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2))
    (htreeKDF : ComputableInPolyTime (fun p : List Bool × List Bool => treeKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    {A : MLSPCSAdversary} (hA : A.IsPPT) :
    (mlsPostTreeKEMToFSDistinguisher m keyGen encaps treeKDF A).IsPPT := by
  dsimp only [MLSPCSAdversary.IsPPT] at hA
  have _ := isPPTOn_sampleCopathHealingPair hkeyGen hencaps htreeKDF 0 m
  realize_ppt [MLSEpochFSAdversary.IsPPT, mlsPostTreeKEMToFSDistinguisher]

private theorem eval_treeKEMReal_mlsToTreeKEM (m : ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (treeKDF extractKDF ctxKDF expandKDF : List Bool → List Bool → List Bool)
    (ctxBits : ℕ → List Bool) (useIdeal : Bool) (A : MLSPCSAdversary) (n : ℕ) :
    ProbComp.eval (treeKEMPCSRealGame keyGen encaps m treeKDF
      (mlsToTreeKEMDistinguisher extractKDF ctxKDF expandKDF ctxBits useIdeal A) n) =
      ProbComp.eval (mlsTreeKEMPCSGame m keyGen encaps treeKDF extractKDF ctxKDF expandKDF
        ctxBits useIdeal A n) := by
  cases useIdeal <;>
    (simp only [treeKEMPCSRealGame, mlsToTreeKEMDistinguisher, mlsTreeKEMPCSGame,
      mlsTreeKEMPCSRealGame, mlsTreeKEMPCSIdealGame, Bool.false_eq_true, ↓reduceIte,
      pmf_norm, BitString.eval_sampleList]
     pmf_swap)

/-- **Typed-to-word TreeKEM + MLS PCS bridge**: running a compromised epoch-`t` TreeKEM commit
followed by an honest epoch-`(t + 1)` `mlsCommitEpoch` on `(wordTreeKEMScheme, wordMLSSchedule)`
over a height-`m` populated-copath public ratchet tree whose next `GroupContext` encodes to
`ctxBits n` has the exact same distribution as `mlsTreeKEMPCSRealGame`. -/
theorem eval_mlsCommitEpoch_word_eq
    {GroupId TreeHash TranscriptHash : Type}
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (deriveKP : ℕ → List Bool → List Bool × List Bool)
    (treeKDF extractKDF ctxKDF expandKDF : List Bool → List Bool → List Bool)
    (ctxLen : ℕ → ℕ)
    (htreeLen : ∀ k q, q.length = 2 → (treeKDF k q).length = k.length)
    (hextractLen : ∀ k q, q.length = k.length → (extractKDF k q).length = k.length)
    (hctxLen : ∀ k q, q.length = ctxLen k.length → (ctxKDF k q).length = k.length)
    (hexpandLen : ∀ k q, q.length = 2 → (expandKDF k q).length = k.length)
    (encCtx : GroupContext GroupId TreeHash TranscriptHash → List Bool)
    (ctxBits : ℕ → List Bool)
    (gid : GroupId) (epoch : ℕ) (th0 th1 : TreeHash) (tr0 tr1 : TranscriptHash)
    (m : ℕ) (sender : LeafIndex m) (A : MLSPCSAdversary) (n : ℕ)
    (hctxEnc : ∀ ctx, (encCtx ctx).length = ctxLen n)
    (hnextCtx : encCtx ⟨gid, epoch + 1, th1, tr1⟩ = ctxBits n) :
    ProbComp.eval (mlsTreeKEMPCSRealGame m keyGen encaps treeKDF extractKDF ctxKDF expandKDF
        ctxBits A n) =
      ProbComp.eval (do
        let oldLeaf ← BitString.sampleList n
        let freshLeaf ← BitString.sampleList n
        let copathKeys ← sampleCopathKeys keyGen n m
        let prevInit ← BitString.sampleList n
        let S := wordTreeKEMScheme encaps decaps deriveKP treeKDF htreeLen n
        let sched := wordMLSSchedule encCtx extractKDF ctxKDF expandKDF ctxLen hextractLen hctxLen
          hexpandLen n hctxEnc
        let mem0 : MemberState m (List Bool) (List Bool) { s : List Bool // s.length = n } :=
          ⟨populatedCopathTree sender (fun k hk => (copathKeys k hk).1), ⟨sender, fun _ _ => none⟩⟩
        let (mem1, cOld) ← treeKEMCreateCommit S mem0
          ⟨List.ofFn (BitString.ofList n oldLeaf), List.length_ofFn⟩
        let st1 : MLSMemberState m (List Bool) (List Bool) { s : List Bool // s.length = n }
            GroupId TreeHash TranscriptHash :=
          ⟨mem1, ⟨gid, epoch, th0, tr0⟩,
            ⟨List.ofFn (BitString.ofList n prevInit), List.length_ofFn⟩,
            ⟨List.replicate n false, List.length_replicate⟩,
            ⟨List.replicate n false, List.length_replicate⟩⟩
        let (nextSt, cNew, _) ← mlsCommitEpoch S sched st1
          ⟨List.ofFn (BitString.ofList n freshLeaf), List.length_ofFn⟩ th1 tr1
        A n ⟨prevInit, oldLeaf, extractUpdatePathEntries copathKeys cOld.updatePath,
          extractUpdatePathEntries copathKeys cNew.updatePath,
          nextSt.currentConfirmationKey.val, nextSt.initSecret.val,
          nextSt.currentAppSecret.val⟩) := by
  have h0 := (eval_treeKEMReal_mlsToTreeKEM m keyGen encaps treeKDF extractKDF ctxKDF expandKDF
    ctxBits false A n).symm
  simp only [mlsTreeKEMPCSGame, Bool.false_eq_true, ↓reduceIte] at h0
  rw [h0, eval_twoEpoch_wordTreeKEM_eq keyGen encaps decaps deriveKP treeKDF htreeLen m sender _ n]
  simp only [mlsToTreeKEMDistinguisher, mlsCommitEpoch, wordMLSSchedule,
    MLSSchedule.deriveEpoch_confirmationKey, MLSSchedule.deriveEpoch_nextInitSecret,
    MLSSchedule.deriveEpoch_applicationSecret, hnextCtx, Bool.false_eq_true, ↓reduceIte,
    pmf_norm, BitString.eval_sampleList]
  symm
  refine congrArg _ (funext fun o => congrArg _ (funext fun f =>
    congrArg _ (funext fun ck => ?_)))
  pmf_hoist (BitString.uniformList n)
  exact Probability.PMF.bind_congr_on_support _ _ _ fun p hp => by
    rw [BitString.ofFn_ofList (BitString.length_of_mem_support_uniformList hp)]

private theorem eval_treeKEMIdeal_mlsToTreeKEM_eq_extractReal (m : ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (treeKDF extractKDF ctxKDF expandKDF : List Bool → List Bool → List Bool)
    (ctxBits : ℕ → List Bool) (useIdeal : Bool) (A : MLSPCSAdversary) (n : ℕ) :
    ProbComp.eval (treeKEMPCSIdealGame keyGen encaps m treeKDF
      (mlsToTreeKEMDistinguisher extractKDF ctxKDF expandKDF ctxBits useIdeal A) n) =
      ProbComp.eval (do
        let p ← mlsExtractSampleQ m keyGen encaps treeKDF n
        let k ← BitString.sampleList n
        mlsExtractPost ctxKDF expandKDF ctxBits useIdeal A n p.1
          (Function.swap extractKDF k p.2)) := by
  cases useIdeal <;>
    (simp only [treeKEMPCSIdealGame, mlsToTreeKEMDistinguisher, mlsExtractSampleQ, mlsExtractPost,
      Function.swap, Bool.false_eq_true, ↓reduceIte, pmf_norm, BitString.eval_sampleList]
     symm
     rw [PMF.bind_comm]
     refine congrArg _ (funext fun oldLeaf => ?_)
     rw [PMF.bind_comm]
     refine congrArg _ (funext fun freshLeaf => ?_)
     rw [PMF.bind_comm]
     refine congrArg _ (funext fun entries => ?_)
     rw [PMF.bind_comm])

private theorem eval_extractIdeal_eq_ctxGen (m : ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (treeKDF ctxKDF expandKDF : List Bool → List Bool → List Bool)
    (ctxBits : ℕ → List Bool) (useIdeal : Bool) (A : MLSPCSAdversary) (n : ℕ) :
    ProbComp.eval (do
        let p ← mlsExtractSampleQ m keyGen encaps treeKDF n
        let y ← BitString.sampleList n
        mlsExtractPost ctxKDF expandKDF ctxBits useIdeal A n p.1 y) =
      distinguishingGame (generatorEnsemble (fun s => ctxKDF s (ctxBits n)) n)
        (mlsCtxPostproc m keyGen encaps treeKDF expandKDF useIdeal A n) := by
  cases useIdeal <;>
    (simp only [mlsExtractSampleQ, mlsExtractPost, distinguishingGame_eq_bind, generatorEnsemble,
      mlsCtxPostproc, Bool.false_eq_true, ↓reduceIte, pmf_norm, BitString.eval_sampleList]
     symm
     rw [PMF.bind_comm]
     refine congrArg _ (funext fun prevInit => ?_)
     rw [PMF.bind_comm]
     refine congrArg _ (funext fun oldLeaf => ?_)
     rw [PMF.bind_comm]
     refine congrArg _ (funext fun freshLeaf => ?_)
     rw [PMF.bind_comm])

private theorem eval_mlsCtxPostproc_uniform_eq_fs (m : ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (treeKDF expandKDF : List Bool → List Bool → List Bool)
    (useIdeal : Bool) (A : MLSPCSAdversary) (n : ℕ) :
    distinguishingGame (BitString.uniformList n)
      (mlsCtxPostproc m keyGen encaps treeKDF expandKDF useIdeal A n) =
    ProbComp.eval (mlsEpochFSGame expandKDF useIdeal
      (mlsPostTreeKEMToFSDistinguisher m keyGen encaps treeKDF A) n) := by
  cases useIdeal
  · simp only [distinguishingGame_eq_bind, mlsCtxPostproc, mlsEpochFSGame,
      mlsEpochFSRealGame, mlsPostTreeKEMToFSDistinguisher, Bool.false_eq_true, ↓reduceIte,
      pmf_norm, BitString.eval_sampleList]
  · simp only [distinguishingGame_eq_bind, mlsCtxPostproc, mlsEpochFSGame,
      mlsEpochFSIdealGame, mlsPostTreeKEMToFSDistinguisher, ↓reduceIte, pmf_norm,
      BitString.eval_sampleList]
    pmf_swap

/-- **Intermediate Step — Passive Fixed-Height-`m` TreeKEM + MLS PCS Healing**: falls short of full
adaptive active-adversary MLS security ([RFC9420], [AlwenCorettiDodisTse2020]) because it fixes
the tree height `m`, models passive epoch-boundary compromise of epoch `t`'s `prevInitSecret`,
updating leaf secret `leakedOldLeaf`, and epoch-`t` copath ciphertexts under persistent
singleton-resolution copath KEM keys followed by one honest healing commit under a fixed
polynomial-time `GroupContext` encoding, and omits PSK injection, external commits, confirmation
MAC verification, Welcome messages, fresh direct-path public keys in the view, and an active
delivery service. Under `KEMINDCPA`, `treeKDF` PRF, right-keyed `Function.swap extractKDF` PRF
(modeling `Extract(init_secret, commit_secret)`), `ctxKDF` PRF, and `expandKDF` PRF, epoch
`(t + 1)`'s `application_secret` is indistinguishable from uniform against all uniform strict PPT
`MLSPCSAdversary`s even when `(confirmation_key, next_init_secret)` are also compromised. -/
theorem mls_treeKEM_passivePCSHealing_step (m : ℕ)
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {treeKDF extractKDF ctxKDF expandKDF : List Bool → List Bool → List Bool}
    {ctxLen : ℕ → ℕ} {ctxBits : ℕ → List Bool}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2))
    (hkem : KEMINDCPA id keyGen encaps)
    (htreeKDF : PseudorandomFunctionOver (fun _ => 2) id treeKDF)
    (hextractKDF : PseudorandomFunction (Function.swap extractKDF))
    (hctxBitsPoly : ComputableInPolyTime ctxBits encUnary encBits)
    (hctxBitsLen : ∀ n, (ctxBits n).length = ctxLen n)
    (hctxKDF : PseudorandomFunctionOver ctxLen id ctxKDF)
    (hexpandKDF : PseudorandomFunctionOver (fun _ => 2) id expandKDF) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (mlsTreeKEMPCSRealGame m keyGen encaps treeKDF extractKDF ctxKDF
        expandKDF ctxBits A n))
      (fun A n => ProbComp.eval (mlsTreeKEMPCSIdealGame m keyGen encaps treeKDF extractKDF ctxKDF
        expandKDF ctxBits A n))
      MLSPCSAdversary.IsPPT := by
  have hExtPoly := polyTime_of_swapPRF hextractKDF.polyTime
  have htk := treeKEM_passivePCSHealing_step m hkeyGen hencaps hkem htreeKDF
  have hctxPRG := indistinguishable_singleQueryPRF hctxKDF hctxBitsPoly hctxBitsLen
  have hSampleQ : IsPPTOn encUnary (encProd encMLSExtractAux encBits)
      (mlsExtractSampleQ m keyGen encaps treeKDF) := by
    have _ := isPPTOn_sampleCopathHealingPair hkeyGen hencaps htreeKDF.polyTime 0 m
    realize_ppt [mlsExtractSampleQ]
  have hQLen : ∀ n, ∀ p ∈ (ProbComp.eval (mlsExtractSampleQ m keyGen encaps treeKDF n)).support,
      p.2.length = n := fun n p hp => by
    supp_cases hp [mlsExtractSampleQ] with ⟨prevInit, hprev, _, _, _, _, _, _, rfl⟩
    exact BitString.length_of_mem_support_uniformList (BitString.eval_sampleList n ▸ hprev)
  let G0 (b : Bool) (A : MLSPCSAdversary) (n : ℕ) :=
    ProbComp.eval (mlsTreeKEMPCSGame m keyGen encaps treeKDF extractKDF ctxKDF expandKDF
      ctxBits b A n)
  let G1 (b : Bool) (A : MLSPCSAdversary) (n : ℕ) :=
    ProbComp.eval (treeKEMPCSIdealGame keyGen encaps m treeKDF
      (mlsToTreeKEMDistinguisher extractKDF ctxKDF expandKDF ctxBits b A) n)
  let G2 (b : Bool) (A : MLSPCSAdversary) (n : ℕ) :=
    distinguishingGame (generatorEnsemble (fun s => ctxKDF s (ctxBits n)) n)
      (mlsCtxPostproc m keyGen encaps treeKDF expandKDF b A n)
  let G3 (b : Bool) (A : MLSPCSAdversary) (n : ℕ) :=
    ProbComp.eval (mlsEpochFSGame expandKDF b
      (mlsPostTreeKEMToFSDistinguisher m keyGen encaps treeKDF A) n)
  have hstep (b : Bool) : Game.Indistinguishable (G0 b) (G3 b) MLSPCSAdversary.IsPPT := by
    have h1 : Game.Indistinguishable (G0 b) (G1 b) MLSPCSAdversary.IsPPT := fun A hA =>
      (htk _ (isPPT_mlsToTreeKEMDistinguisher hExtPoly hctxKDF.polyTime hexpandKDF.polyTime
        hctxBitsPoly b hA)).congr fun n => by
          dsimp only [G0, G1]
          rw [eval_treeKEMReal_mlsToTreeKEM]
    have h2 : Game.Indistinguishable (G1 b) (G2 b) MLSPCSAdversary.IsPPT := fun A hA => by
      dsimp only [MLSPCSAdversary.IsPPT] at hA
      have hPost : IsPPTOn (encProd encUnary (encProd encMLSExtractAux encBits)) encBool
          (fun p => mlsExtractPost ctxKDF expandKDF ctxBits b A p.1 p.2.1 p.2.2) := by
        have _ := hctxKDF.polyTime
        have _ := hexpandKDF.polyTime
        realize_ppt [mlsExtractPost]
      exact (negligible_singleQueryExtractPRF encMLSExtractAux hextractKDF hSampleQ hPost
        hQLen).congr fun n => by
          dsimp only [G1, G2]
          rw [eval_treeKEMIdeal_mlsToTreeKEM_eq_extractReal, eval_extractIdeal_eq_ctxGen]
    have h3 : Game.Indistinguishable (G2 b) (G3 b) MLSPCSAdversary.IsPPT := fun A hA =>
      (hctxPRG _ (isPPT_mlsCtxPostproc m hkeyGen hencaps htreeKDF.polyTime hexpandKDF.polyTime
        b hA)).congr fun n => by
          dsimp only [G2, G3]
          rw [eval_mlsCtxPostproc_uniform_eq_fs]
    exact (h1.trans h2).trans h3
  have hmid : Game.Indistinguishable (G3 false) (G3 true) MLSPCSAdversary.IsPPT := fun A hA =>
    mls_singleEpochFS_step hexpandKDF _
      (isPPT_mlsPostTreeKEMToFSDistinguisher m hkeyGen hencaps htreeKDF.polyTime hA)
  exact ((hstep false).trans hmid).trans (hstep true).symm

/-! ### Computational Group-Context Domain Separation -/

/-- MLS group-context domain-separation real game: derives `(ctxKDF joiner (ctx₁ n),
ctxKDF joiner (ctx₂ n))` from a single uniform `joiner_secret`. -/
noncomputable def mlsContextSepRealGame (ctxKDF : List Bool → List Bool → List Bool)
    (ctx₁ ctx₂ : ℕ → List Bool) (A : MLSContextSepAdversary) (n : ℕ) : ProbComp Bool := do
  let joiner ← BitString.sampleList n
  A n ⟨ctxKDF joiner (ctx₁ n), ctxKDF joiner (ctx₂ n)⟩

/-- MLS group-context domain-separation ideal game: supplies two independent uniform `n`-bit
epoch secrets. -/
noncomputable def mlsContextSepIdealGame (A : MLSContextSepAdversary) (n : ℕ) : ProbComp Bool := do
  let e1 ← BitString.sampleList n
  let e2 ← BitString.sampleList n
  A n ⟨e1, e2⟩

private noncomputable def mlsContextSepPostproc (A : MLSContextSepAdversary) : Distinguisher :=
  fun n pair => A n ⟨pair.take n, pair.drop n⟩

private theorem isPPT_mlsContextSepPostproc {A : MLSContextSepAdversary} (hA : A.IsPPT) :
    IsPPT encBool (mlsContextSepPostproc A) := by
  dsimp only [MLSContextSepAdversary.IsPPT] at hA
  realize_ppt [mlsContextSepPostproc]

/-- **Intermediate Step — Passive Two-Context Group-Context Domain Separation**: falls short of
adaptive multi-context MLS security ([RFC9420]) because it compares two fixed polynomial-time
`GroupContext` families `ctx₁ n ≠ ctx₂ n` under a single uniform `joiner_secret` against a passive
uniform strict PPT `MLSContextSepAdversary`. Under `PseudorandomFunctionOver ctxLen id ctxKDF`,
deriving epoch secrets from the same `joiner_secret` under `ctx₁` and `ctx₂` produces
computationally independent pseudorandom keys. -/
theorem mls_groupContext_twoContextSep_step
    {ctxKDF : List Bool → List Bool → List Bool} {ctxLen : ℕ → ℕ}
    {ctx₁ ctx₂ : ℕ → List Bool}
    (hctxKDF : PseudorandomFunctionOver ctxLen id ctxKDF)
    (hctx₁Poly : ComputableInPolyTime ctx₁ encUnary encBits)
    (hctx₂Poly : ComputableInPolyTime ctx₂ encUnary encBits)
    (h1 : ∀ n, (ctx₁ n).length = ctxLen n) (h2 : ∀ n, (ctx₂ n).length = ctxLen n)
    (hne : ∀ n, ctx₁ n ≠ ctx₂ n) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (mlsContextSepRealGame ctxKDF ctx₁ ctx₂ A n))
      (fun A n => ProbComp.eval (mlsContextSepIdealGame A n))
      MLSContextSepAdversary.IsPPT := by
  let tags (n : ℕ) : Fin 2 ↪ BitString (ctxLen n) :=
    pairCtxTags (ctx₁ n) (ctx₂ n) (h1 n) (h2 n) (hne n)
  have hxPoly : ComputableInPolyTime
      (fun n => List.ofFn fun i : Fin 2 => List.ofFn (tags n i)) encUnary (encList encBits) := by
    have heq : (fun n => List.ofFn fun i : Fin 2 => List.ofFn (tags n i)) =
        fun n => [ctx₁ n, ctx₂ n] := by
      funext n
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, Fin.succ_zero_eq_one,
        pairCtxTags_zero, pairCtxTags_one, BitString.ofFn_ofList (h1 n),
        BitString.ofFn_ofList (h2 n)]
    rw [heq]
    realize_ppt
  have hprg := indistinguishable_prgFromPRF hctxKDF tags hxPoly ComputableInPolyTime.id'
  intro A hA
  refine (hprg _ (isPPT_mlsContextSepPostproc hA)).congr fun n => ?_
  simp only [id_eq]
  have hreal : ProbComp.eval (mlsContextSepRealGame ctxKDF ctx₁ ctx₂ A n) =
      distinguishingGame (generatorEnsemble (prgFromPRF ctxKDF (fun _ => 2) ctxLen tags) n)
        (mlsContextSepPostproc A n) := by
    simp only [mlsContextSepRealGame, mlsContextSepPostproc, distinguishingGame_eq_bind,
      generatorEnsemble, pmf_norm, BitString.eval_sampleList]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun seed hseed => ?_
    have hseedLen := BitString.length_of_mem_support_uniformList hseed
    obtain ⟨h0, h1'⟩ := prgFromPRF_pairCtxTags_split hctxKDF.length_eq h1 h2 hne hseedLen
    rw [h0, h1']
  have hideal : ProbComp.eval (mlsContextSepIdealGame A n) =
      distinguishingGame (BitString.uniformList (2 * n)) (mlsContextSepPostproc A n) := by
    simp only [mlsContextSepIdealGame, mlsContextSepPostproc, distinguishingGame_eq_bind,
      pmf_norm, BitString.eval_sampleList]
    rw [show 2 * n = n + n by omega, BitString.uniformList_bind_split n n
      (fun a b => ProbComp.eval (A n ⟨a, b⟩))]
  rw [hreal, hideal]

/-! ### Checked Non-Vacuity and Negative Attack Witnesses -/

private def idealMLSExpandKDF (seed tag : List Bool) : List Bool :=
  if tag = [false, false] then seed else []

-- Non-vacuity witness for `mlsEpochFSRealGame`: exact `Game.advantage = 0` for all adversaries.
private example (A : MLSEpochFSAdversary) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (mlsEpochFSRealGame idealMLSExpandKDF A n))
      (ProbComp.eval (mlsEpochFSIdealGame idealMLSExpandKDF A n)) = 0 := by
  suffices ProbComp.eval (mlsEpochFSRealGame idealMLSExpandKDF A n) =
      ProbComp.eval (mlsEpochFSIdealGame idealMLSExpandKDF A n) by
    rw [this, Game.advantage_self]
  simp only [mlsEpochFSRealGame, mlsEpochFSIdealGame, idealMLSExpandKDF, ↓reduceIte,
    ite_eq_right (by decide : ([false, true] : List Bool) ≠ [false, false]),
    ite_eq_right (by decide : ([true, false] : List Bool) ≠ [false, false]),
    pmf_norm, BitString.eval_sampleList, PMF.bind_const]

-- Non-vacuity witness for `mlsTreeKEMPCSRealGame`: exact `Game.advantage = 0` for all adversaries.
private example (m : ℕ) (ctxBits : ℕ → List Bool) (A : MLSPCSAdversary) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (mlsTreeKEMPCSRealGame m idealWordKeyGen idealWordEncaps
        (fun s _ => s) (fun _ c => c) (fun j _ => j) idealMLSExpandKDF ctxBits A n))
      (ProbComp.eval (mlsTreeKEMPCSIdealGame m idealWordKeyGen idealWordEncaps
        (fun s _ => s) (fun _ c => c) (fun j _ => j) idealMLSExpandKDF ctxBits A n)) = 0 := by
  suffices ProbComp.eval (mlsTreeKEMPCSRealGame m idealWordKeyGen idealWordEncaps
        (fun s _ => s) (fun _ c => c) (fun j _ => j) idealMLSExpandKDF ctxBits A n) =
      ProbComp.eval (mlsTreeKEMPCSIdealGame m idealWordKeyGen idealWordEncaps
        (fun s _ => s) (fun _ c => c) (fun j _ => j) idealMLSExpandKDF ctxBits A n) by
    rw [this, Game.advantage_self]
  have hid (s : List Bool) : wordPathSecret (fun x _ => x) s m = s := by
    induction m with
    | zero => rfl
    | succ k ih => simpa [wordPathSecret_succ] using ih
  have henc (k : ℕ) (pk : List Bool) :
      ProbComp.eval (idealWordEncaps k pk) =
        (BitString.uniformList k).bind fun key =>
          (BitString.uniformList k).map fun ct => (key, ct) := by
    simp [idealWordEncaps, pmf_norm, BitString.eval_sampleList]
  simp only [mlsTreeKEMPCSRealGame, mlsTreeKEMPCSIdealGame, idealMLSExpandKDF, hid, ↓reduceIte,
    ite_eq_right (by decide : ([false, true] : List Bool) ≠ [false, false]),
    ite_eq_right (by decide : ([true, false] : List Bool) ≠ [false, false]),
    pmf_norm, BitString.eval_sampleList]
  let sc (o : List Bool) :=
    ProbComp.eval (sampleCopathHealingPair idealWordKeyGen idealWordEncaps
      (fun s _ => s) n o [] m 0)
  have hind (o f : List Bool) :
      ProbComp.eval (sampleCopathHealingPair idealWordKeyGen idealWordEncaps
        (fun s _ => s) n o f m 0) = sc o :=
    eval_sampleCopathHealingPair_indep_freshLeaf idealWordKeyGen idealWordEncaps
      (fun k _ => BitString.uniformList k) henc (fun s _ => s) n o f [] m
  simp_rw [hind]
  simp only [PMF.bind_const]
  pmf_swap

-- Non-vacuity check for `mls_groupContext_twoContextSep_step`: concrete polytime distinct contexts
-- satisfy every side hypothesis simultaneously, so `mlsContextSepRealGame` and
-- `mlsContextSepIdealGame` are indistinguishable for all PPT adversaries given any PRF.
-- (For deterministic `ctxKDF` and `n ≥ 1`, information-theoretic `∀ A` zero advantage is
-- impossible since `2 ^ n < 2 ^ (2 * n)`.)
private example {ctxKDF : List Bool → List Bool → List Bool}
    (hctxKDF : PseudorandomFunctionOver (fun n => n + 1) id ctxKDF) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (mlsContextSepRealGame ctxKDF
        (fun n => List.replicate (n + 1) false) (fun n => List.replicate (n + 1) true) A n))
      (fun A n => ProbComp.eval (mlsContextSepIdealGame A n))
      MLSContextSepAdversary.IsPPT :=
  mls_groupContext_twoContextSep_step hctxKDF (by realize_ppt) (by realize_ppt)
    (fun _ => List.length_replicate) (fun _ => List.length_replicate)
    (fun n h => by simpa [List.replicate_succ] using congrArg List.head? h)

private def brokenMLSEpochFSAttacker : MLSEpochFSAdversary := fun _ view =>
  pure (view.confirmationKey == view.challengeAppSecret)

private theorem isPPT_brokenMLSEpochFSAttacker : brokenMLSEpochFSAttacker.IsPPT := by
  realize_ppt [MLSEpochFSAdversary.IsPPT, brokenMLSEpochFSAttacker]

-- Negative witness for `mlsEpochFSRealGame` / `mlsEpochFSIdealGame` on an unseparated expand-KDF.
private example :
    ¬ Game.Indistinguishable
      (fun A n => ProbComp.eval (mlsEpochFSRealGame (fun s _ => s) A n))
      (fun A n => ProbComp.eval (mlsEpochFSIdealGame (fun s _ => s) A n))
      MLSEpochFSAdversary.IsPPT := by
  refine Game.not_indistinguishable_of_pure_true_uniformList isPPT_brokenMLSEpochFSAttacker
    BitString.uniformList (fun _ => id)
    (fun _ _ hx => BitString.length_of_mem_support_uniformList hx) (fun n => ?_) (fun n => ?_)
  · simp only [mlsEpochFSRealGame, brokenMLSEpochFSAttacker, beq_self_eq_true, pmf_norm,
      PMF.bind_const]
  · simp only [mlsEpochFSIdealGame, brokenMLSEpochFSAttacker, id_eq, pmf_norm,
      BitString.eval_sampleList]

private def brokenNoCommitSecretAttacker
    (extractKDF ctxKDF expandKDF : List Bool → List Bool → List Bool)
    (ctxBits : ℕ → List Bool) : MLSPCSAdversary := fun n view =>
  let joiner := extractKDF view.prevInitSecret (List.replicate n false)
  pure (expandKDF (ctxKDF joiner (ctxBits n)) [false, false] == view.challengeAppSecret)

private theorem isPPT_brokenNoCommitSecretAttacker
    {extractKDF ctxKDF expandKDF : List Bool → List Bool → List Bool} {ctxBits : ℕ → List Bool}
    (hextractKDF : ComputableInPolyTime (fun p : List Bool × List Bool => extractKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hctxKDF : ComputableInPolyTime (fun p : List Bool × List Bool => ctxKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hexpandKDF : ComputableInPolyTime (fun p : List Bool × List Bool => expandKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hctxBits : ComputableInPolyTime ctxBits encUnary encBits) :
    (brokenNoCommitSecretAttacker extractKDF ctxKDF expandKDF ctxBits).IsPPT := by
  realize_ppt [MLSPCSAdversary.IsPPT, brokenNoCommitSecretAttacker]

-- Negative witness for `mlsTreeKEMPCSRealGame` / `mlsTreeKEMPCSIdealGame` when `commitSecret` is
-- constant zero (`treeKDF := fun s _ => List.replicate s.length false`).
private example (m : ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    {extractKDF ctxKDF expandKDF : List Bool → List Bool → List Bool}
    {ctxLen : ℕ → ℕ} {ctxBits : ℕ → List Bool}
    (hextractKDF : ComputableInPolyTime (fun p : List Bool × List Bool => extractKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hextractLen : ∀ k q, q.length = k.length → (extractKDF k q).length = k.length)
    (hctxKDF : ComputableInPolyTime (fun p : List Bool × List Bool => ctxKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hctxLen : ∀ k q, q.length = ctxLen k.length → (ctxKDF k q).length = k.length)
    (hexpandKDF : ComputableInPolyTime (fun p : List Bool × List Bool => expandKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hexpandLen : ∀ k q, q.length = 2 → (expandKDF k q).length = k.length)
    (hctxBitsPoly : ComputableInPolyTime ctxBits encUnary encBits)
    (hctxBitsLen : ∀ n, (ctxBits n).length = ctxLen n) :
    ¬ Game.Indistinguishable
      (fun A n => ProbComp.eval (mlsTreeKEMPCSRealGame m keyGen encaps
        (fun s _ => List.replicate s.length false) extractKDF ctxKDF expandKDF ctxBits A n))
      (fun A n => ProbComp.eval (mlsTreeKEMPCSIdealGame m keyGen encaps
        (fun s _ => List.replicate s.length false) extractKDF ctxKDF expandKDF ctxBits A n))
      MLSPCSAdversary.IsPPT := by
  have hzeroPath (n : ℕ) (f : List Bool) (hf : f.length = n) :
      (wordPathSecret (fun s _ => List.replicate s.length false) f m).length = n :=
    length_wordPathSecret (fun k _ _ => List.length_replicate) hf m
  refine Game.not_indistinguishable_of_pure_true_uniformList
    (isPPT_brokenNoCommitSecretAttacker hextractKDF hctxKDF hexpandKDF hctxBitsPoly)
    BitString.uniformList
    (fun n prevInit => expandKDF (ctxKDF (extractKDF prevInit (List.replicate n false)) (ctxBits n))
      [false, false])
    (fun n prevInit hsupp => ?_) (fun n => ?_) (fun n => ?_)
  · have hl := BitString.length_of_mem_support_uniformList hsupp
    have hj : (extractKDF prevInit (List.replicate n false)).length = n := by
      simpa [hl] using hextractLen prevInit (List.replicate n false) (by simp [hl])
    have h1 : (ctxKDF (extractKDF prevInit (List.replicate n false)) (ctxBits n)).length = n := by
      simpa [hj] using hctxLen (extractKDF prevInit (List.replicate n false)) (ctxBits n)
        (by simpa [hj] using hctxBitsLen n)
    simpa [h1] using hexpandLen (ctxKDF (extractKDF prevInit (List.replicate n false)) (ctxBits n))
      [false, false] rfl
  · simp only [mlsTreeKEMPCSRealGame, brokenNoCommitSecretAttacker, pmf_norm,
      BitString.eval_sampleList, PMF.bind_const]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun _ _ =>
      (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun f hf => by
        rw [hzeroPath n f (BitString.length_of_mem_support_uniformList hf), beq_self_eq_true]).trans
        (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
  · simp only [mlsTreeKEMPCSIdealGame, brokenNoCommitSecretAttacker, pmf_norm,
      BitString.eval_sampleList, PMF.bind_const]

private def brokenMLSPCSStaticKEMAttacker
    (treeKDF extractKDF ctxKDF expandKDF : List Bool → List Bool → List Bool)
    (ctxBits : ℕ → List Bool) : MLSPCSAdversary := fun n view =>
  let entry := view.newCopathEntries.headD ⟨[], [], []⟩
  let pathSec1 := BitString.listXor n [List.replicate n false, entry.maskedSecret]
  let joiner := extractKDF view.prevInitSecret (treeKDF pathSec1 [true, false])
  pure (expandKDF (ctxKDF joiner (ctxBits n)) [false, false] == view.challengeAppSecret)

private theorem isPPT_brokenMLSPCSStaticKEMAttacker
    {treeKDF extractKDF ctxKDF expandKDF : List Bool → List Bool → List Bool}
    {ctxBits : ℕ → List Bool}
    (htreeKDF : ComputableInPolyTime (fun p : List Bool × List Bool => treeKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hextractKDF : ComputableInPolyTime (fun p : List Bool × List Bool => extractKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hctxKDF : ComputableInPolyTime (fun p : List Bool × List Bool => ctxKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hexpandKDF : ComputableInPolyTime (fun p : List Bool × List Bool => expandKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hctxBits : ComputableInPolyTime ctxBits encUnary encBits) :
    (brokenMLSPCSStaticKEMAttacker treeKDF extractKDF ctxKDF expandKDF ctxBits).IsPPT := by
  realize_ppt [MLSPCSAdversary.IsPPT, brokenMLSPCSStaticKEMAttacker]

-- Negative witness for `mlsTreeKEMPCSRealGame 1` / `mlsTreeKEMPCSIdealGame 1` under static copath
-- KEM keys (`brokenStaticKeyGen`, `brokenStaticEncaps`).
private example
    {treeKDF extractKDF ctxKDF expandKDF : List Bool → List Bool → List Bool}
    {ctxLen : ℕ → ℕ} {ctxBits : ℕ → List Bool}
    (htreeKDF : ComputableInPolyTime (fun p : List Bool × List Bool => treeKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (htreeLen : ∀ k q, q.length = 2 → (treeKDF k q).length = k.length)
    (hextractKDF : ComputableInPolyTime (fun p : List Bool × List Bool => extractKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hextractLen : ∀ k q, q.length = k.length → (extractKDF k q).length = k.length)
    (hctxKDF : ComputableInPolyTime (fun p : List Bool × List Bool => ctxKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hctxLen : ∀ k q, q.length = ctxLen k.length → (ctxKDF k q).length = k.length)
    (hexpandKDF : ComputableInPolyTime (fun p : List Bool × List Bool => expandKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hexpandLen : ∀ k q, q.length = 2 → (expandKDF k q).length = k.length)
    (hctxBitsPoly : ComputableInPolyTime ctxBits encUnary encBits)
    (hctxBitsLen : ∀ n, (ctxBits n).length = ctxLen n) :
    ¬ Game.Indistinguishable
      (fun A n => ProbComp.eval (mlsTreeKEMPCSRealGame 1 brokenStaticKeyGen brokenStaticEncaps
        treeKDF extractKDF ctxKDF expandKDF ctxBits A n))
      (fun A n => ProbComp.eval (mlsTreeKEMPCSIdealGame 1 brokenStaticKeyGen brokenStaticEncaps
        treeKDF extractKDF ctxKDF expandKDF ctxBits A n))
      MLSPCSAdversary.IsPPT := by
  refine Game.not_indistinguishable_of_pure_true_uniformList
    (isPPT_brokenMLSPCSStaticKEMAttacker htreeKDF hextractKDF hctxKDF hexpandKDF hctxBitsPoly)
    (fun n => (BitString.uniformList n).bind fun p => (BitString.uniformList n).map fun f => (p, f))
    (fun n pf => expandKDF (ctxKDF (extractKDF pf.1
      (treeKDF (treeKDF pf.2 [false, false]) [true, false])) (ctxBits n)) [false, false])
    (fun n pf hpf => ?_) (fun n => ?_) (fun n => ?_)
  · supp_cases hpf with ⟨p, hp, f, hf, rfl⟩
    have hpLen := BitString.length_of_mem_support_uniformList hp
    have hfLen := BitString.length_of_mem_support_uniformList hf
    have hcLen : (treeKDF (treeKDF f [false, false]) [true, false]).length = n := by
      have h1 : (treeKDF f [false, false]).length = n := by
        simpa [hfLen] using htreeLen f [false, false] rfl
      simpa [h1] using htreeLen (treeKDF f [false, false]) [true, false] rfl
    let j := extractKDF p (treeKDF (treeKDF f [false, false]) [true, false])
    have hj : j.length = n := by
      simpa [hpLen] using hextractLen p _ (by rw [hcLen, hpLen])
    have h1 : (ctxKDF j (ctxBits n)).length = n := by
      simpa [hj] using hctxLen j (ctxBits n) (by simpa [hj] using hctxBitsLen n)
    simpa [h1] using hexpandLen (ctxKDF j (ctxBits n)) [false, false] rfl
  · simp only [mlsTreeKEMPCSRealGame, sampleCopathHealingPair, brokenStaticKeyGen,
      brokenStaticEncaps, brokenMLSPCSStaticKEMAttacker, Nat.not_lt_zero, ↓reduceIte,
      List.headD_cons, wordPathSecret_succ, wordPathSecret_zero, pmf_norm,
      BitString.eval_sampleList, PMF.bind_const]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun _ _ =>
      (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun f hf => by
        have h1 : (treeKDF f [false, false]).length = n := by
          simpa [BitString.length_of_mem_support_uniformList hf] using
            htreeLen f [false, false] rfl
        rw [BitString.listXor_pair_self_left_of_length _ h1, beq_self_eq_true]).trans
        (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
  · simp only [mlsTreeKEMPCSIdealGame, sampleCopathHealingPair, brokenStaticKeyGen,
      brokenStaticEncaps, brokenMLSPCSStaticKEMAttacker, Nat.not_lt_zero, ↓reduceIte,
      List.headD_cons, wordPathSecret_succ, wordPathSecret_zero, pmf_norm,
      BitString.eval_sampleList, PMF.bind_const]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun p _ => ?_
    refine Probability.PMF.bind_congr_on_support _ _ _ fun f hf => ?_
    have h1 : (treeKDF f [false, false]).length = n := by
      simpa [BitString.length_of_mem_support_uniformList hf] using htreeLen f [false, false] rfl
    rw [BitString.listXor_pair_self_left_of_length _ h1]

private def brokenNoContextAttacker : MLSContextSepAdversary := fun _ view =>
  pure (view.epochSecret₁ == view.epochSecret₂)

private theorem isPPT_brokenNoContextAttacker : brokenNoContextAttacker.IsPPT := by
  realize_ppt [MLSContextSepAdversary.IsPPT, brokenNoContextAttacker]

-- Negative witness for `mlsContextSepRealGame` / `mlsContextSepIdealGame` when `ctxKDF` ignores
-- `GroupContext`.
private example (ctx₁ ctx₂ : ℕ → List Bool) :
    ¬ Game.Indistinguishable
      (fun A n => ProbComp.eval (mlsContextSepRealGame (fun joiner _ => joiner) ctx₁ ctx₂ A n))
      (fun A n => ProbComp.eval (mlsContextSepIdealGame A n))
      MLSContextSepAdversary.IsPPT := by
  refine Game.not_indistinguishable_of_pure_true_uniformList isPPT_brokenNoContextAttacker
    BitString.uniformList (fun _ => id)
    (fun _ _ hx => BitString.length_of_mem_support_uniformList hx) (fun n => ?_) (fun n => ?_)
  · simp only [mlsContextSepRealGame, brokenNoContextAttacker, beq_self_eq_true, pmf_norm,
      PMF.bind_const]
  · simp only [mlsContextSepIdealGame, brokenNoContextAttacker, id_eq, pmf_norm,
      BitString.eval_sampleList]

private def xorCtxKDF (joiner ctx : List Bool) : List Bool :=
  BitString.listXor joiner.length [joiner, ctx]

-- Attacker non-constancy check for `brokenNoContextAttacker` on `mlsContextSepRealGame`: on
-- `xorCtxKDF` (which is itself insecure against an XOR-difference distinguisher, not a secure
-- PRF witness), `brokenNoContextAttacker` has exact advantage `(2 ^ n)⁻¹` instead of
-- `1 - (2 ^ n)⁻¹`.
private example {ctx₁ ctx₂ : ℕ → List Bool} {n : ℕ}
    (h1 : (ctx₁ n).length = n) (h2 : (ctx₂ n).length = n) (hne : ctx₁ n ≠ ctx₂ n) :
    Game.advantage
      (ProbComp.eval (mlsContextSepRealGame xorCtxKDF ctx₁ ctx₂ brokenNoContextAttacker n))
      (ProbComp.eval (mlsContextSepIdealGame brokenNoContextAttacker n)) =
      (2 ^ n : ℝ≥0)⁻¹ := by
  have hreal : ProbComp.eval (mlsContextSepRealGame xorCtxKDF ctx₁ ctx₂
      brokenNoContextAttacker n) = PMF.pure false := by
    simp only [mlsContextSepRealGame, xorCtxKDF, brokenNoContextAttacker, pmf_norm,
      BitString.eval_sampleList]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure false) fun j hj =>
      ?_).trans (PMF.bind_const _ _)
    have hneq :
        BitString.listXor j.length [j, ctx₁ n] ≠ BitString.listXor j.length [j, ctx₂ n] := by
      rw [BitString.length_of_mem_support_uniformList hj, BitString.listXor_pair_comm n j (ctx₁ n),
        BitString.listXor_pair_comm n j (ctx₂ n)]
      exact mt (BitString.listXor_pair_left_inj h1 h2 j).mp hne
    exact congrArg PMF.pure (beq_eq_false_iff_ne.mpr hneq)
  have hideal : ProbComp.eval (mlsContextSepIdealGame brokenNoContextAttacker n) =
      (BitString.uniformList n).bind fun e1 =>
        (BitString.uniformList n).bind fun e2 => PMF.pure (e1 == e2) := by
    simp only [mlsContextSepIdealGame, brokenNoContextAttacker, pmf_norm, BitString.eval_sampleList]
  rw [hreal, hideal, Game.advantage_comm, Game.advantage_pure_false]
  exact Game.succProbability_bind_uniformList_beq (BitString.uniformList n) n id
    (fun _ hx => BitString.length_of_mem_support_uniformList hx)

end Cslib.Crypto.Protocols.Messaging.MLS
