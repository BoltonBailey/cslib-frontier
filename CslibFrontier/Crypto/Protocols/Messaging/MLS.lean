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
secrets, previous `init_secret`, and `GroupContext` into context-bound `joiner_secret` (via an
explicit keyed extractor `extractKDF` followed by labeled context expansion `ctxKDF`, rather than
XOR), `epoch_secret`, `application_secret`, `confirmation_key`, and next `init_secret`.

Scope: stateful multi-member session agreement (`mlsCommitEpoch_group_agreement`) is proved on
typed per-member records (`GroupContext`, the modeled 5-secret subset `EpochSecrets`,
`MLSSchedule`, `MLSMemberState`), where each member stores only the shared public ratchet tree plus
its own direct-path derived decryption keys (erasing ephemeral TreeKEM path secrets, previous
`init_secret`, `joiner_secret`, and `epoch_secret`, while passive receivers retain their unshared
direct-path decryption keys at levels `j ≤ lcaLevel` until they author their own commit).
`mlsCommitEpoch` propagates `treeKEMCreateCommit`'s active-sender guard and computes
`nextCtx.treeHash` and `nextCtx.confirmedTranscriptHash` from the updated ratchet tree and
`UpdatePath`, while `mlsProcessCommit` rejects self-commits, blank/removed receiver leaves, and
blank/removed sender leaves and validates all four `GroupContext` fields (`groupId`, `epoch + 1`,
`treeHash`, and `confirmedTranscriptHash`). The word-level `wordMLSSchedule` instantiates
`MLSSchedule` on `n`-bit secrets using `extractKDF`, 1-bit-labeled `ctxKDF` (`false :: encCtx ctx`
for `joiner_secret`, `true :: encCtx ctx` for `epoch_secret`), and a fixed-width compressing
`GroupContext` digest `encCtx` (`(encCtx ctx).length = ctxLen n`; because `GroupContext.epoch : ℕ`
is unbounded, `encCtx` cannot be globally injective over nonempty `GroupContext` and requires
collision resistance or a bounded context domain to separate distinct contexts). The computational
theorems (`mls_singleEpochFS_step`, `mls_treeKEM_passivePCSHealing_step`,
`mls_groupContext_twoContextSep_step`) are **intermediate steps** toward full [RFC9420] /
[AlwenCorettiDodisTse2020] security:
* `mls_singleEpochFS_step` bridges a real single-epoch `mlsCommitEpoch` execution on
  `(wordTreeKEMScheme, wordMLSSchedule)` over any copath-agreeing base tree
  (`eval_mlsSingleEpochFS_word_eq`) under **left-keyed** `PseudorandomFunction extractKDF` on the
  erased `prevInitSecret`, `ctxKDF`, and `expandKDF`, exposing the broadcast `UpdatePath`,
  post-commit sender `memberState.priv` keys, and persistent copath decryption keys;
* `mls_treeKEM_passivePCSHealing_step` bridges two consecutive `mlsCommitEpoch` transitions (epoch
  `t` and healing epoch `t + 1`) over any copath-agreeing base tree (`eval_mlsCommitEpoch_word_eq`)
  at fixed height `m`, exposing compromised epoch-`t` secrets, both epochs' broadcast
  `pathPublicKeys` and copath ciphertexts, and transcript-dependent polynomial-time context digests.
Welcome/exporter/sender-data/external/membership/resumption/authenticator epoch secrets, PSK
injection, external commits, confirmation-tag MAC verification, Welcome messages, and an active
delivery service remain out of scope.

## Main definitions

* `Cslib.Crypto.Protocols.Messaging.MLS.GroupContext`,
  `Cslib.Crypto.Protocols.Messaging.MLS.EpochSecrets`,
  `Cslib.Crypto.Protocols.Messaging.MLS.MLSSchedule`,
  `Cslib.Crypto.Protocols.Messaging.MLS.MLSSchedule.deriveEpoch`,
  `Cslib.Crypto.Protocols.Messaging.MLS.MLSMemberState`,
  `Cslib.Crypto.Protocols.Messaging.MLS.mlsCommitEpoch`,
  `Cslib.Crypto.Protocols.Messaging.MLS.mlsProcessCommit`: typed MLS key schedule and hash-checked,
  sender-liveness-guarded stateful per-member group session transitions.
* `Cslib.Crypto.Protocols.Messaging.MLS.wordMLSSchedule`: word-level `MLSSchedule` instance
  using `extractKDF`, fixed-width compressing context digest `encCtx`, and 1-bit-labeled `ctxKDF`
  expansion for `joiner_secret` and `epoch_secret`.
* `Cslib.Crypto.Protocols.Messaging.MLS.MLSCommitTranscript`,
  `Cslib.Crypto.Protocols.Messaging.MLS.MLSEpochFSView`,
  `Cslib.Crypto.Protocols.Messaging.MLS.MLSEpochFSAdversary`,
  `Cslib.Crypto.Protocols.Messaging.MLS.mlsEpochFSRealGame`,
  `Cslib.Crypto.Protocols.Messaging.MLS.mlsEpochFSIdealGame`: single-epoch commit transcript,
  bridged passive forward-secrecy view (including broadcast `UpdatePath` and post-commit sender and
  receiver/copath `memberState.priv` keys), typed adversary class, and games.
* `Cslib.Crypto.Protocols.Messaging.MLS.MLSPCSTranscript`,
  `Cslib.Crypto.Protocols.Messaging.MLS.MLSPCSView`,
  `Cslib.Crypto.Protocols.Messaging.MLS.MLSPCSAdversary`,
  `Cslib.Crypto.Protocols.Messaging.MLS.mlsTreeKEMPCSRealGame`,
  `Cslib.Crypto.Protocols.Messaging.MLS.mlsTreeKEMPCSIdealGame`,
  `Cslib.Crypto.Protocols.Messaging.MLS.mlsToTreeKEMDistinguisher`: public two-epoch commit
  transcript, structured passive TreeKEM + MLS PCS view, typed adversary class, games, and
  certified PPT reduction.
* `Cslib.Crypto.Protocols.Messaging.MLS.MLSContextSepView`,
  `Cslib.Crypto.Protocols.Messaging.MLS.MLSContextSepAdversary`,
  `Cslib.Crypto.Protocols.Messaging.MLS.mlsContextSepRealGame`,
  `Cslib.Crypto.Protocols.Messaging.MLS.mlsContextSepIdealGame`: structured two-context
  group-context domain separation view, typed adversary class, and games.

## Main results

* `Cslib.Crypto.Protocols.Messaging.MLS.mlsCommitEpoch_group_agreement`: stateful
  multi-member session agreement (keys, hash-verified context, public tree, and local
  invariants).
* `Cslib.Crypto.Protocols.Messaging.MLS.eval_mlsSingleEpochFS_word_eq`,
  `Cslib.Crypto.Protocols.Messaging.MLS.mls_singleEpochFS_step`: single-epoch distributional bridge
  and passive fixed-height-`m` MLS forward-secrecy step under left-keyed `PseudorandomFunction
  extractKDF`, `ctxKDF`, and `expandKDF`.
* `Cslib.Crypto.Protocols.Messaging.MLS.eval_mlsCommitEpoch_word_eq`: distributional bridge
  connecting two consecutive `mlsCommitEpoch` transitions on `(wordTreeKEMScheme, wordMLSSchedule)`
  over any copath-agreeing base tree with chained commit-dependent tree/transcript hashes to
  `mlsTreeKEMPCSRealGame`.
* `Cslib.Crypto.Protocols.Messaging.MLS.isPPT_mlsToTreeKEMDistinguisher`,
  `Cslib.Crypto.Protocols.Messaging.MLS.mls_treeKEM_passivePCSHealing_step`: certified PPT
  reduction and passive fixed-height-`m` TreeKEM + MLS PCS healing step across two `mlsCommitEpoch`
  transitions with transcript-dependent `GroupContext`.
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

/-- Modeled 5-secret subset of intermediate and output secrets derived during one MLS epoch (after
[RFC9420]; welcome, exporter, sender-data, external, membership, resumption, and
epoch-authenticator secrets are omitted). -/
structure EpochSecrets (Key : Type) where
  /-- Context-bound joiner secret derived from previous `init_secret`, TreeKEM `commit_secret`,
  and `GroupContext`. -/
  joinerSecret : Key
  /-- Epoch secret binding `joiner_secret` to `GroupContext` (erased after expansion). -/
  epochSecret : Key
  /-- Application secret used to encrypt group messages in this epoch. -/
  applicationSecret : Key
  /-- Confirmation key used to authenticate the commit transcript. -/
  confirmationKey : Key
  /-- Next epoch's `init_secret` carried forward across the epoch boundary. -/
  nextInitSecret : Key

/-- Deterministic MLS epoch key schedule parameterized by key and context types (after
[RFC9420]). -/
structure MLSSchedule (Key Context : Type) where
  /-- Combine previous `init_secret`, TreeKEM `commit_secret`, and `GroupContext` into
  `joiner_secret`. -/
  extractJoiner : Key → Key → Context → Key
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
  let joiner := sched.extractJoiner prevInitSecret commitSecret ctx
  let epochSec := sched.extractEpoch joiner ctx
  ⟨joiner, epochSec, sched.deriveApplication epochSec, sched.deriveConfirmation epochSec,
    sched.deriveNextInit epochSec⟩

/-- `joinerSecret` field of `deriveEpoch`. -/
@[simp, scoped grind =]
theorem deriveEpoch_joinerSecret (sched : MLSSchedule Key Context)
    (prevInit commitSec : Key) (ctx : Context) :
    (sched.deriveEpoch prevInit commitSec ctx).joinerSecret =
      sched.extractJoiner prevInit commitSec ctx := by rfl

/-- `epochSecret` field of `deriveEpoch`. -/
@[simp, scoped grind =]
theorem deriveEpoch_epochSecret (sched : MLSSchedule Key Context)
    (prevInit commitSec : Key) (ctx : Context) :
    (sched.deriveEpoch prevInit commitSec ctx).epochSecret =
      sched.extractEpoch (sched.extractJoiner prevInit commitSec ctx) ctx := by rfl

/-- `applicationSecret` field of `deriveEpoch`. -/
@[simp, scoped grind =]
theorem deriveEpoch_applicationSecret (sched : MLSSchedule Key Context)
    (prevInit commitSec : Key) (ctx : Context) :
    (sched.deriveEpoch prevInit commitSec ctx).applicationSecret =
      sched.deriveApplication
        (sched.extractEpoch (sched.extractJoiner prevInit commitSec ctx) ctx) := by rfl

/-- `confirmationKey` field of `deriveEpoch`. -/
@[simp, scoped grind =]
theorem deriveEpoch_confirmationKey (sched : MLSSchedule Key Context)
    (prevInit commitSec : Key) (ctx : Context) :
    (sched.deriveEpoch prevInit commitSec ctx).confirmationKey =
      sched.deriveConfirmation
        (sched.extractEpoch (sched.extractJoiner prevInit commitSec ctx) ctx) := by rfl

/-- `nextInitSecret` field of `deriveEpoch`. -/
@[simp, scoped grind =]
theorem deriveEpoch_nextInitSecret (sched : MLSSchedule Key Context)
    (prevInit commitSec : Key) (ctx : Context) :
    (sched.deriveEpoch prevInit commitSec ctx).nextInitSecret =
      sched.deriveNextInit
        (sched.extractEpoch (sched.extractJoiner prevInit commitSec ctx) ctx) := by rfl

end MLSSchedule

/-- Local MLS session state held by one group member across epoch boundaries (after [RFC9420]):
pairs the member's `TreeKEM.MemberState` (shared public ratchet tree plus own direct-path derived
decryption secret keys, with ephemeral TreeKEM path secrets erased while passive receivers retain
unshared `directSecret` keys at `j ≤ lcaLevel` until their own next commit) with `GroupContext`,
carried `init_secret`, and derived epoch keys while erasing prior `init_secret`, `joiner_secret`,
and `epoch_secret`. -/
structure MLSMemberState (h : ℕ) (PK SK Secret GroupId TreeHash TranscriptHash : Type) where
  /-- Member's local TreeKEM state (public ratchet tree and own direct-path decryption keys). -/
  memberState : MemberState h PK SK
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

/-- Execute an MLS commit epoch for active committing member `st`: run `treeKEMCreateCommit`
(returning `pure none` if `st`'s leaf is blank or lacks a level-`0` secret key), construct
`nextCtx` locally by incrementing `epoch` and hashing the updated public ratchet tree and
`commit.updatePath` via `(hashTree, hashTranscript)`, evaluate `sched.deriveEpoch`, and erase
ephemeral TreeKEM path secrets, prior `initSecret`, `joinerSecret`, and `epochSecret` in the
updated `MLSMemberState`. -/
@[expose] def mlsCommitEpoch (S : TreeKEMScheme PK SK CT Secret)
    (sched : MLSSchedule Secret (GroupContext GroupId TreeHash TranscriptHash))
    (hashTree : PublicRatchetTree h PK → TreeHash)
    (hashTranscript : TranscriptHash → UpdatePath h PK CT → TranscriptHash)
    (st : MLSMemberState h PK SK Secret GroupId TreeHash TranscriptHash)
    (s0 : Secret) :
    ProbComp (Option (MLSMemberState h PK SK Secret GroupId TreeHash TranscriptHash ×
      TreeCommit h PK CT Secret × GroupContext GroupId TreeHash TranscriptHash)) := do
  match ← treeKEMCreateCommit S st.memberState s0 with
  | none => return none
  | some (nextMemberSt, commit) =>
    let nextCtx : GroupContext GroupId TreeHash TranscriptHash :=
      ⟨st.context.groupId, st.context.epoch + 1, hashTree nextMemberSt.tree,
        hashTranscript st.context.confirmedTranscriptHash commit.updatePath⟩
    let sec := sched.deriveEpoch st.initSecret commit.commitSecret nextCtx
    let nextSt : MLSMemberState h PK SK Secret GroupId TreeHash TranscriptHash :=
      ⟨nextMemberSt, nextCtx, sec.nextInitSecret, sec.applicationSecret, sec.confirmationKey⟩
    return some (nextSt, commit, nextCtx)

/-- Process an incoming MLS commit for receiving member `st`: advance `st.memberState` and recover
`commitSecret` via `treeKEMProcessCommit` (rejecting self-commits, blank/removed receiver leaves,
blank/removed sender leaves, non-resolution targets, and mismatched shared-ancestor
`pathPublicKeys`, while retaining `st`'s unshared `directSecret` decryption keys at `j ≤ lcaLevel`),
verify that `nextCtx` matches `(st.context.groupId, st.context.epoch + 1,
hashTree nextMemberSt.tree, hashTranscript st.context.confirmedTranscriptHash upd)`, evaluate
`sched.deriveEpoch`, and return the updated `MLSMemberState` with prior `initSecret`,
`joinerSecret`, and `epochSecret` erased. -/
@[expose] def mlsProcessCommit [DecidableEq PK] [DecidableEq GroupId]
    [DecidableEq TreeHash] [DecidableEq TranscriptHash]
    (S : TreeKEMScheme PK SK CT Secret)
    (sched : MLSSchedule Secret (GroupContext GroupId TreeHash TranscriptHash))
    (hashTree : PublicRatchetTree h PK → TreeHash)
    (hashTranscript : TranscriptHash → UpdatePath h PK CT → TranscriptHash)
    (st : MLSMemberState h PK SK Secret GroupId TreeHash TranscriptHash)
    (upd : UpdatePath h PK CT)
    (nextCtx : GroupContext GroupId TreeHash TranscriptHash) :
    Option (MLSMemberState h PK SK Secret GroupId TreeHash TranscriptHash) :=
  (treeKEMProcessCommit S st.memberState upd).bind fun p =>
    let expectedCtx : GroupContext GroupId TreeHash TranscriptHash :=
      ⟨st.context.groupId, st.context.epoch + 1, hashTree p.1.tree,
        hashTranscript st.context.confirmedTranscriptHash upd⟩
    if nextCtx = expectedCtx then
      let sec := sched.deriveEpoch st.initSecret p.2 nextCtx
      some ⟨p.1, nextCtx, sec.nextInitSecret, sec.applicationSecret, sec.confirmationKey⟩
    else none

/-- **Stateful MLS Group Session Agreement**: if `S` is a correct `TreeKEMScheme` and `senderSt`
and `memberSt` are synchronized at the same public ratchet tree, `GroupContext`, and `initSecret`
with active receiver leaf and `MemberInvariant`, then whenever `senderSt` commits via
`mlsCommitEpoch`, `memberSt` processes `(commit.updatePath, nextCtx)` via `mlsProcessCommit` into
an updated `MLSMemberState` agreeing identically with `nextSenderSt` on the updated public ratchet
tree, verified `GroupContext`, `initSecret`, `currentAppSecret`, and `currentConfirmationKey`,
while preserving `MemberInvariant` for both parties. -/
theorem mlsCommitEpoch_group_agreement [DecidableEq PK] [DecidableEq GroupId]
    [DecidableEq TreeHash] [DecidableEq TranscriptHash]
    {S : TreeKEMScheme PK SK CT Secret}
    {sched : MLSSchedule Secret (GroupContext GroupId TreeHash TranscriptHash)}
    (hashTree : PublicRatchetTree h PK → TreeHash)
    (hashTranscript : TranscriptHash → UpdatePath h PK CT → TranscriptHash)
    {senderSt memberSt : MLSMemberState h PK SK Secret GroupId TreeHash TranscriptHash}
    (hS : S.Correct)
    (htree : memberSt.memberState.tree = senderSt.memberState.tree)
    (hctx : memberSt.context = senderSt.context)
    (hinit : memberSt.initSecret = senderSt.initSecret)
    (hne : senderSt.memberState.priv.leaf ≠ memberSt.memberState.priv.leaf)
    (hact : (senderSt.memberState.tree.node
      (leafPos memberSt.memberState.priv.leaf)).isBlank = false)
    (hinv : MemberInvariant S memberSt.memberState.tree memberSt.memberState.priv)
    (s0 : Secret)
    {nextSenderSt : MLSMemberState h PK SK Secret GroupId TreeHash TranscriptHash}
    {commit : TreeCommit h PK CT Secret}
    {nextCtx : GroupContext GroupId TreeHash TranscriptHash}
    (hcomm : some (nextSenderSt, commit, nextCtx) ∈ (ProbComp.eval
      (mlsCommitEpoch S sched hashTree hashTranscript senderSt s0)).support) :
    (∃ nextMemberSt,
      mlsProcessCommit S sched hashTree hashTranscript memberSt commit.updatePath nextCtx =
        some nextMemberSt ∧
      nextMemberSt.memberState.tree = nextSenderSt.memberState.tree ∧
      nextMemberSt.context = nextSenderSt.context ∧
      nextMemberSt.initSecret = nextSenderSt.initSecret ∧
      nextMemberSt.currentAppSecret = nextSenderSt.currentAppSecret ∧
      nextMemberSt.currentConfirmationKey = nextSenderSt.currentConfirmationKey ∧
      MemberInvariant S nextMemberSt.memberState.tree nextMemberSt.memberState.priv) ∧
    nextSenderSt.context.epoch = senderSt.context.epoch + 1 ∧
    MemberInvariant S nextSenderSt.memberState.tree nextSenderSt.memberState.priv := by
  simp only [mlsCommitEpoch, pmf_norm, PMF.mem_support_bind_iff] at hcomm
  obtain ⟨opt, htk0, hopt⟩ := hcomm
  cases opt with
  | none =>
    simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff, reduceCtorEq] at hopt
  | some p =>
    rcases p with ⟨nextSenderMem, commit'⟩
    simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq,
      Prod.mk.injEq] at hopt
    obtain ⟨rfl, rfl, rfl⟩ := hopt
    obtain ⟨⟨nextMem, hproc, htreeEq, hinvMem⟩, hinvSender⟩ :=
      treeKEM_group_key_agreement hS htree hne hact hinv s0 htk0
    set nextCtxVal : GroupContext GroupId TreeHash TranscriptHash :=
      ⟨senderSt.context.groupId, senderSt.context.epoch + 1, hashTree nextSenderMem.tree,
        hashTranscript senderSt.context.confirmedTranscriptHash commit.updatePath⟩
    have hctxCheck : nextCtxVal =
        ⟨memberSt.context.groupId, memberSt.context.epoch + 1, hashTree nextMem.tree,
          hashTranscript memberSt.context.confirmedTranscriptHash commit.updatePath⟩ := by
      simp [nextCtxVal, hctx, htreeEq]
    set secMem := sched.deriveEpoch memberSt.initSecret commit.commitSecret nextCtxVal
    have hsecEq : secMem =
        sched.deriveEpoch senderSt.initSecret commit.commitSecret nextCtxVal := by
      simp only [secMem, hinit]
    refine ⟨⟨⟨nextMem, nextCtxVal, secMem.nextInitSecret, secMem.applicationSecret,
        secMem.confirmationKey⟩, ?_, htreeEq, rfl, by rw [hsecEq], by rw [hsecEq],
      by rw [hsecEq], hinvMem⟩, rfl, hinvSender⟩
    simp only [mlsProcessCommit, hproc, Option.bind_some, ite_eq_left hctxCheck, secMem]

end GroupSession

/-! ### Word-Level MLS Schedule, Structured Views, and Computational Security -/

/-- Word-level `MLSSchedule` at security parameter `n` on `n`-bit secrets and a fixed-width
compressing `GroupContext` digest `encCtx` (`(encCtx ctx).length = ctxLen n`): extracts
`prk = extractKDF prevInit commitSecret`, expands context-bound
`joiner_secret = ctxKDF prk (false :: encCtx ctx)` and `epoch_secret = ctxKDF joiner_secret
(true :: encCtx ctx)` with 1-bit domain separation (after [RFC9420]), and expands epoch keys via
`expandKDF`. Because `GroupContext.epoch : ℕ` is unbounded while `ctxLen n` is fixed, `encCtx` is
strictly compressing over nonempty `GroupContext`; separating arbitrary distinct `GroupContext`s
requires collision resistance on `encCtx` (or restricting to a bounded-length context domain). -/
@[expose] def wordMLSSchedule {GroupId TreeHash TranscriptHash : Type}
    (encCtx : GroupContext GroupId TreeHash TranscriptHash → List Bool)
    (extractKDF ctxKDF expandKDF : List Bool → List Bool → List Bool)
    (ctxLen : ℕ → ℕ)
    (hextractLen : ∀ k q, q.length = k.length → (extractKDF k q).length = k.length)
    (hctxLen : ∀ k q, q.length = ctxLen k.length + 1 → (ctxKDF k q).length = k.length)
    (hexpandLen : ∀ k q, q.length = 2 → (expandKDF k q).length = k.length)
    (n : ℕ) (hctxEnc : ∀ ctx, (encCtx ctx).length = ctxLen n) :
    MLSSchedule { s : List Bool // s.length = n }
      (GroupContext GroupId TreeHash TranscriptHash) where
  extractJoiner prevInit commitSec ctx :=
    let prk := extractKDF prevInit.val commitSec.val
    have hprk : prk.length = n := by
      simpa [prevInit.property] using
        hextractLen prevInit.val commitSec.val (by rw [commitSec.property, prevInit.property])
    ⟨ctxKDF prk (false :: encCtx ctx), by
      simpa [hprk] using hctxLen prk (false :: encCtx ctx) (by simp [hprk, hctxEnc ctx])⟩
  extractEpoch joiner ctx :=
    ⟨ctxKDF joiner.val (true :: encCtx ctx), by
      simpa [joiner.property] using
        hctxLen joiner.val (true :: encCtx ctx) (by simp [joiner.property, hctxEnc ctx])⟩
  deriveApplication epochSec :=
    ⟨expandKDF epochSec.val [false, false], by
      simpa [epochSec.property] using hexpandLen epochSec.val [false, false] rfl⟩
  deriveConfirmation epochSec :=
    ⟨expandKDF epochSec.val [false, true], by
      simpa [epochSec.property] using hexpandLen epochSec.val [false, true] rfl⟩
  deriveNextInit epochSec :=
    ⟨expandKDF epochSec.val [true, false], by
      simpa [epochSec.property] using hexpandLen epochSec.val [true, false] rfl⟩

/-- Public single-epoch TreeKEM broadcast commit transcript (`UpdatePath` direct-path public keys
and copath ciphertexts) used to derive an epoch's `GroupContext` digest. -/
structure MLSCommitTranscript where
  /-- Broadcast direct-path public keys (`m + 1` keys, leaf to root). -/
  pathPublicKeys : List (List Bool)
  /-- Broadcast copath ciphertexts (`m` entries, level `m - 1` down to `0`). -/
  copathEntries : List CopathEntry

/-- Encoding of `MLSCommitTranscript` as the framed pair of its fields. -/
enc_structure encMLSCommitTranscript : MLSCommitTranscript where
  pathPublicKeys : (encList encBits),
  copathEntries : (encList encCopathEntry)

/-- Adversary view in the bridged single-epoch passive MLS forward-secrecy game at height `m`:
after erasing `prevInitSecret`, ephemeral TreeKEM path secrets, `joiner_secret`, and
`epoch_secret`, the adversary observes the broadcast `UpdatePath` (`pathPublicKeys`,
`copathEntries`), post-commit sender `memberState.priv` keys (`senderDirectSecretKeys`), persistent
copath decryption secret keys (`copathSecretKeys`, capturing every passive receiver's retained
unshared `memberState.priv` keys at `j ≤ lcaLevel`), `confirmation_key`, and `next_init_secret`,
together with the real or uniform challenge `application_secret`. -/
structure MLSEpochFSView where
  /-- Broadcast `UpdatePath` direct-path public keys (`m + 1` keys, leaf to root). -/
  pathPublicKeys : List (List Bool)
  /-- Broadcast `UpdatePath` copath ciphertexts (`m` entries, level `m - 1` down to `0`). -/
  copathEntries : List CopathEntry
  /-- Post-commit sender `memberState.priv` decryption secret keys (`m + 1` keys, leaf to root). -/
  senderDirectSecretKeys : List (List Bool)
  /-- Persistent copath node decryption secret keys (`m` keys, level `m - 1` down to `0`),
  capturing every passive receiver's retained unshared `memberState.priv` keys. -/
  copathSecretKeys : List (List Bool)
  /-- Compromised post-commit epoch `confirmation_key`. -/
  confirmationKey : List Bool
  /-- Compromised post-commit carried `next_init_secret`. -/
  nextInitSecret : List Bool
  /-- Real or uniform challenge `application_secret`. -/
  challengeAppSecret : List Bool

/-- Encoding of `MLSEpochFSView` as the framed tuple of its fields. -/
enc_structure encMLSEpochFSView : MLSEpochFSView where
  pathPublicKeys : (encList encBits),
  copathEntries : (encList encCopathEntry),
  senderDirectSecretKeys : (encList encBits),
  copathSecretKeys : (encList encBits),
  confirmationKey : encBits,
  nextInitSecret : encBits,
  challengeAppSecret : encBits

/-- Typed adversary for the bridged single-epoch passive MLS forward-secrecy games. -/
abbrev MLSEpochFSAdversary : Type := ℕ → MLSEpochFSView → ProbComp Bool

/-- Uniform strict PPT admissibility for `MLSEpochFSAdversary` on `(1ⁿ, view)`. -/
@[expose] def MLSEpochFSAdversary.IsPPT (A : MLSEpochFSAdversary) : Prop :=
  IsPPTOn (encProd encUnary encMLSEpochFSView) encBool (fun p => A p.1 p.2)

/-- Public two-epoch TreeKEM broadcast transcript available when deriving the healing epoch's
`GroupContext` (`tree_hash` and chained `confirmed_transcript_hash`). -/
structure MLSPCSTranscript where
  /-- Epoch-`t` broadcast direct-path public keys (`m + 1` keys, leaf to root). -/
  oldPathPublicKeys : List (List Bool)
  /-- Epoch-`t` broadcast copath ciphertexts. -/
  oldCopathEntries : List CopathEntry
  /-- Epoch-`(t + 1)` healing broadcast direct-path public keys (`m + 1` keys, leaf to root). -/
  newPathPublicKeys : List (List Bool)
  /-- Epoch-`(t + 1)` healing broadcast copath ciphertexts. -/
  newCopathEntries : List CopathEntry

/-- Encoding of `MLSPCSTranscript` as the framed tuple of its fields. -/
enc_structure encMLSPCSTranscript : MLSPCSTranscript where
  oldPathPublicKeys : (encList encBits),
  oldCopathEntries : (encList encCopathEntry),
  newPathPublicKeys : (encList encBits),
  newCopathEntries : (encList encCopathEntry)

/-- Adversary view in the passive two-epoch word-level TreeKEM + MLS PCS healing game. -/
structure MLSPCSView where
  /-- Compromised pre-epoch-`t` `init_secret` entering epoch `t`'s commit. -/
  leakedPriorInitSecret : List Bool
  /-- Compromised post-epoch-`t` `init_secret` carried into healing epoch `t + 1`. -/
  prevInitSecret : List Bool
  /-- Compromised epoch-`t` TreeKEM leaf secret of the updating member. -/
  leakedOldLeaf : List Bool
  /-- Epoch-`t` broadcast TreeKEM direct-path public keys (`m + 1` keys, leaf to root). -/
  oldPathPublicKeys : List (List Bool)
  /-- Epoch-`t` TreeKEM copath ciphertexts under the persistent copath public keys. -/
  oldCopathEntries : List CopathEntry
  /-- Epoch-`(t + 1)` healing broadcast TreeKEM direct-path public keys (`m + 1` keys). -/
  newPathPublicKeys : List (List Bool)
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
  leakedPriorInitSecret : encBits,
  prevInitSecret : encBits,
  leakedOldLeaf : encBits,
  oldPathPublicKeys : (encList encBits),
  oldCopathEntries : (encList encCopathEntry),
  newPathPublicKeys : (encList encBits),
  newCopathEntries : (encList encCopathEntry),
  confirmationKey : encBits,
  nextInitSecret : encBits,
  challengeAppSecret : encBits

/-- Typed adversary for the passive word-level TreeKEM + MLS PCS healing games. -/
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

/-! ### Shared Private 3-Tag Expand-KDF Separation Helper -/

private noncomputable def expandSepPostproc {Aux : Type}
    (sampleAux : ℕ → ProbComp Aux)
    (post : ℕ → Aux → List Bool → List Bool → List Bool → ProbComp Bool)
    (useIdeal : Bool) : Distinguisher := fun n triple => do
  let aux ← sampleAux n
  let appSec := triple.take n
  let rest := triple.drop n
  if useIdeal then
    let appIdeal ← BitString.sampleList n
    post n aux (rest.take n) (rest.drop n) appIdeal
  else
    post n aux (rest.take n) (rest.drop n) appSec

private noncomputable def expandSepGame {Aux : Type}
    (expandKDF : List Bool → List Bool → List Bool)
    (sampleAux : ℕ → ProbComp Aux)
    (post : ℕ → Aux → List Bool → List Bool → List Bool → ProbComp Bool)
    (useIdeal : Bool) (_ : Unit) (n : ℕ) : PMF Bool :=
  ProbComp.eval (do
    let aux ← sampleAux n
    let epochSec ← BitString.sampleList n
    if useIdeal then
      let appIdeal ← BitString.sampleList n
      post n aux (expandKDF epochSec [false, true]) (expandKDF epochSec [true, false]) appIdeal
    else
      post n aux (expandKDF epochSec [false, true]) (expandKDF epochSec [true, false])
        (expandKDF epochSec [false, false]))

private theorem negligible_threeTagExpandKDF {Aux : Type} (encAux : Aux ↪ List Bool)
    {expandKDF : List Bool → List Bool → List Bool}
    (hexpand : PseudorandomFunctionOver (fun _ => 2) id expandKDF)
    {sampleAux : ℕ → ProbComp Aux}
    {post : ℕ → Aux → List Bool → List Bool → List Bool → ProbComp Bool}
    (hAux : IsPPTOn encUnary encAux sampleAux)
    (hPost : IsPPTOn
      (encProd encUnary (encProd encAux (encProd encBits (encProd encBits encBits)))) encBool
      (fun p => post p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)) :
    Negligible fun n =>
      Game.advantage
        (expandSepGame expandKDF sampleAux post false () n)
        (expandSepGame expandKDF sampleAux post true () n) := by
  have hprg := indistinguishable_prgFromPRF hexpand (fun _ => threeTwoBitTags)
    (ComputableInPolyTime.const _) ComputableInPolyTime.id'
  have hPPT (b : Bool) : IsPPT encBool (expandSepPostproc sampleAux post b) := by
    cases b <;> realize_ppt [expandSepPostproc]
  let U (b : Bool) (_ : Unit) (n : ℕ) :=
    distinguishingGame (BitString.uniformList (3 * n)) (expandSepPostproc sampleAux post b n)
  have hstep (b : Bool) :
      Game.Indistinguishable (expandSepGame expandKDF sampleAux post b) (U b) (fun _ => True) :=
    fun u _ => (hprg (expandSepPostproc sampleAux post b) (hPPT b)).congr fun n => by
      dsimp only [U, id_eq]
      refine congrArg (Game.advantage · _) ?_
      cases b <;>
        (simp only [expandSepGame, expandSepPostproc, distinguishingGame_eq_bind,
          generatorEnsemble, Bool.false_eq_true, ↓reduceIte, pmf_norm, BitString.eval_sampleList]
         rw [PMF.bind_comm]
         refine congrArg _ (funext fun _ => Probability.PMF.bind_congr_on_support _ _ _
           fun s hs => ?_)
         obtain ⟨h0, h1, h2⟩ := prgFromPRF_threeTwoBitTags_split hexpand.length_eq
           (BitString.length_of_mem_support_uniformList hs)
         simp only [h0, h1, h2])
  have hU : U false = U true := funext fun _ => funext fun n => by
    simp only [U, distinguishingGame_eq_bind, expandSepPostproc, Bool.false_eq_true, ↓reduceIte,
      pmf_norm, BitString.eval_sampleList]
    rw [show 3 * n = n + (n + n) by omega,
      BitString.uniformList_bind_split3 n n n (fun app conf next =>
        (ProbComp.eval (sampleAux n)).bind fun aux => ProbComp.eval (post n aux conf next app)),
      BitString.uniformList_bind_split3 n n n (fun _ conf next =>
        (ProbComp.eval (sampleAux n)).bind fun aux =>
          (BitString.uniformList n).bind fun appIdeal =>
            ProbComp.eval (post n aux conf next appIdeal)),
      PMF.bind_const]
    pmf_swap
  exact ((hstep false).trans (hU ▸ (hstep true).symm)) () trivial

private noncomputable def mlsSchedulePost {Aux : Type}
    (expandKDF : List Bool → List Bool → List Bool)
    (view : ℕ → Aux → List Bool → List Bool → List Bool → ProbComp Bool)
    (b : Bool) (n : ℕ) (aux : Aux) (e : List Bool) : ProbComp Bool :=
  if b then do
    let appIdeal ← BitString.sampleList n
    view n aux (expandKDF e [false, true]) (expandKDF e [true, false]) appIdeal
  else
    view n aux (expandKDF e [false, true]) (expandKDF e [true, false])
      (expandKDF e [false, false])

private noncomputable def mlsScheduleSampleQ {Aux : Type}
    (sampleAux : ℕ → ProbComp Aux) (qExt : Aux → List Bool) (n : ℕ) : ProbComp (Aux × List Bool) :=
  do let aux ← sampleAux n; return (aux, qExt aux)

private noncomputable def mlsScheduleStageGame {Aux : Type}
    (extractF ctxKDF expandKDF : List Bool → List Bool → List Bool)
    (sampleAux : ℕ → ProbComp Aux) (qExt : Aux → List Bool) (qCtx : ℕ → Aux → List Bool)
    (view : ℕ → Aux → List Bool → List Bool → List Bool → ProbComp Bool)
    (stage : ℕ) (b : Bool) (_ : Unit) (n : ℕ) : PMF Bool :=
  ProbComp.eval (do
    let aux ← sampleAux n
    let k ← BitString.sampleList n
    let e :=
      if stage = 0 then
        ctxKDF (ctxKDF (extractF k (qExt aux)) (false :: qCtx n aux)) (true :: qCtx n aux)
      else if stage = 1 then
        ctxKDF (ctxKDF k (false :: qCtx n aux)) (true :: qCtx n aux)
      else k
    mlsSchedulePost expandKDF view b n aux e)

private theorem negligible_mlsScheduleStages {Aux : Type} (encAux : Aux ↪ List Bool)
    {ctxLen : ℕ → ℕ} {extractF ctxKDF expandKDF : List Bool → List Bool → List Bool}
    (hextract : PseudorandomFunction extractF)
    (hctxKDF : PseudorandomFunctionOver (fun n => ctxLen n + 1) id ctxKDF)
    (hexpandKDF : PseudorandomFunctionOver (fun _ => 2) id expandKDF)
    {sampleAux : ℕ → ProbComp Aux} {qExt : Aux → List Bool} {qCtx : ℕ → Aux → List Bool}
    {view : ℕ → Aux → List Bool → List Bool → List Bool → ProbComp Bool}
    (hAux : IsPPTOn encUnary encAux sampleAux)
    (hqExtPoly : ComputableInPolyTime qExt encAux encBits)
    (hqExtLen : ∀ n, ∀ aux ∈ (ProbComp.eval (sampleAux n)).support, (qExt aux).length = n)
    (hqCtxPoly : ComputableInPolyTime (fun p : ℕ × Aux => qCtx p.1 p.2)
      (encProd encUnary encAux) encBits)
    (hqCtxLen : ∀ n aux, (qCtx n aux).length = ctxLen n)
    (hView : IsPPTOn
      (encProd encUnary (encProd encAux (encProd encBits (encProd encBits encBits)))) encBool
      (fun p => view p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)) :
    let run (b : Bool) (n : ℕ) :=
      ProbComp.eval (do
        let aux ← sampleAux n
        let k ← BitString.sampleList n
        let ctx := qCtx n aux
        let e := ctxKDF (ctxKDF (extractF k (qExt aux)) (false :: ctx)) (true :: ctx)
        if b then
          let appIdeal ← BitString.sampleList n
          view n aux (expandKDF e [false, true]) (expandKDF e [true, false]) appIdeal
        else
          view n aux (expandKDF e [false, true]) (expandKDF e [true, false])
            (expandKDF e [false, false]))
    Negligible fun n => Game.advantage (run false n) (run true n) := by
  have _ := hctxKDF.polyTime
  have _ := hexpandKDF.polyTime
  let G := mlsScheduleStageGame extractF ctxKDF expandKDF sampleAux qExt qCtx view
  have hQLen : ∀ n, ∀ p ∈ (ProbComp.eval (mlsScheduleSampleQ sampleAux qExt n)).support,
      p.2.length = n := fun n p hp => by
    supp_cases hp [mlsScheduleSampleQ] with ⟨aux, haux, rfl⟩
    exact hqExtLen n aux haux
  have h01 (b : Bool) : Game.Indistinguishable (G 0 b) (G 1 b) (fun _ => True) := fun _ _ =>
    (negligible_singleQueryExtractPRF encAux hextract
      (sampleQ := mlsScheduleSampleQ sampleAux qExt)
      (post := fun n aux prk => mlsSchedulePost expandKDF view b n aux
        (ctxKDF (ctxKDF prk (false :: qCtx n aux)) (true :: qCtx n aux)))
      (by realize_ppt [mlsScheduleSampleQ]) (by cases b <;> realize_ppt [mlsSchedulePost])
      hQLen).congr fun _ => by simp [G, mlsScheduleStageGame, mlsScheduleSampleQ, pmf_norm]
  have h12 (b : Bool) : Game.Indistinguishable (G 1 b) (G 2 b) (fun _ => True) := fun _ _ =>
    (negligible_twoStageLabeledCtxPRF encAux hctxKDF hAux (q := qCtx)
      (post := mlsSchedulePost expandKDF view b) hqCtxPoly hqCtxLen
      (by cases b <;> realize_ppt [mlsSchedulePost])).congr fun _ => rfl
  have hmid : Game.Indistinguishable (G 2 false) (G 2 true) (fun _ => True) := fun _ _ =>
    (negligible_threeTagExpandKDF encAux hexpandKDF hAux (post := view) hView).congr fun _ => by
      simp [G, mlsScheduleStageGame, mlsSchedulePost, expandSepGame]
  simpa only [G, mlsScheduleStageGame, mlsSchedulePost, Bool.false_eq_true, ↓reduceIte] using
    ((((h01 false).trans (h12 false)).trans hmid).trans
      ((h01 true).trans (h12 true)).symm) () trivial

/-! ### Bridged Single-Epoch Passive MLS Forward-Secrecy Step -/

/-- Bridged single-epoch passive MLS forward-secrecy real game at height `m`: starts from an
uncompromised uniform `n`-bit `prevInitSecret` (erased upon advancing the epoch), executes one
`wordTreeKEMScheme` + `wordMLSSchedule` commit with fresh `leafSec` and `m` copath key pairs from
`wordNodeKeyGen deriveKP treeKDF`, leaks the full broadcast `UpdatePath` (`pathPublicKeys`,
`copathEntries`), post-commit sender `memberState.priv` keys (`senderDirectSecretKeys`), persistent
copath decryption secret keys (`copathSecretKeys`, capturing every passive receiver's retained
unshared `memberState.priv` keys), `confirmationKey`, and `nextInitSecret`, and challenges the real
epoch `applicationSecret`. -/
@[expose] noncomputable def mlsEpochFSRealGame (m : ℕ)
    (deriveKP : ℕ → List Bool → List Bool × List Bool)
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (treeKDF extractKDF ctxKDF expandKDF : List Bool → List Bool → List Bool)
    (ctxBits : ℕ → MLSCommitTranscript → List Bool)
    (A : MLSEpochFSAdversary) (n : ℕ) : ProbComp Bool := do
  let prevInit ← BitString.sampleList n
  let leafSec ← BitString.sampleList n
  let (copathEntries, copathSKs) ←
    sampleSingleEpochCopath (wordNodeKeyGen deriveKP treeKDF) encaps treeKDF n leafSec m
  let pathPKs := wordPathPublicKeys deriveKP treeKDF n m leafSec
  let senderSKs := wordDirectSecretKeys deriveKP treeKDF n m leafSec
  let ctx := ctxBits n ⟨pathPKs, copathEntries⟩
  let commitSec := treeKDF (wordPathSecret treeKDF leafSec m) [true, false]
  let joinerSec := ctxKDF (extractKDF prevInit commitSec) (false :: ctx)
  let epochSec := ctxKDF joinerSec (true :: ctx)
  A n ⟨pathPKs, copathEntries, senderSKs, copathSKs,
    expandKDF epochSec [false, true], expandKDF epochSec [true, false],
    expandKDF epochSec [false, false]⟩

/-- Bridged single-epoch passive MLS forward-secrecy ideal game at height `m`: replaces the epoch
`applicationSecret` with an independent uniform `n`-bit string. -/
@[expose] noncomputable def mlsEpochFSIdealGame (m : ℕ)
    (deriveKP : ℕ → List Bool → List Bool × List Bool)
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (treeKDF extractKDF ctxKDF expandKDF : List Bool → List Bool → List Bool)
    (ctxBits : ℕ → MLSCommitTranscript → List Bool)
    (A : MLSEpochFSAdversary) (n : ℕ) : ProbComp Bool := do
  let prevInit ← BitString.sampleList n
  let leafSec ← BitString.sampleList n
  let (copathEntries, copathSKs) ←
    sampleSingleEpochCopath (wordNodeKeyGen deriveKP treeKDF) encaps treeKDF n leafSec m
  let pathPKs := wordPathPublicKeys deriveKP treeKDF n m leafSec
  let senderSKs := wordDirectSecretKeys deriveKP treeKDF n m leafSec
  let ctx := ctxBits n ⟨pathPKs, copathEntries⟩
  let commitSec := treeKDF (wordPathSecret treeKDF leafSec m) [true, false]
  let joinerSec := ctxKDF (extractKDF prevInit commitSec) (false :: ctx)
  let epochSec := ctxKDF joinerSec (true :: ctx)
  let appIdeal ← BitString.sampleList n
  A n ⟨pathPKs, copathEntries, senderSKs, copathSKs,
    expandKDF epochSec [false, true], expandKDF epochSec [true, false], appIdeal⟩

/-- **Typed-to-word single-epoch MLS forward-secrecy bridge**: running a real `mlsCommitEpoch`
transition on `(wordTreeKEMScheme, wordMLSSchedule)` over any height-`m` copath-agreeing base tree
`baseTree` with active committing sender `(baseTree copathSeeds, senderPriv)` and uniform erased
`prevInitSecret`, and exposing the broadcast `UpdatePath`, post-commit sender `memberState.priv`
keys, persistent copath decryption keys, `currentConfirmationKey`, and `initSecret` alongside
`currentAppSecret` has the exact same distribution as `mlsEpochFSRealGame`. -/
theorem eval_mlsSingleEpochFS_word_eq
    {GroupId TreeHash TranscriptHash : Type} {m : ℕ}
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (deriveKP : ℕ → List Bool → List Bool × List Bool)
    (treeKDF extractKDF ctxKDF expandKDF : List Bool → List Bool → List Bool)
    (ctxLen : ℕ → ℕ)
    (htreeLen : ∀ k q, q.length = 2 → (treeKDF k q).length = k.length)
    (hextractLen : ∀ k q, q.length = k.length → (extractKDF k q).length = k.length)
    (hctxLen : ∀ k q, q.length = ctxLen k.length + 1 → (ctxKDF k q).length = k.length)
    (hexpandLen : ∀ k q, q.length = 2 → (expandKDF k q).length = k.length)
    (hashTree : PublicRatchetTree m (List Bool) → TreeHash)
    (hashTranscript : TranscriptHash → UpdatePath m (List Bool) (List Bool × List Bool) →
      TranscriptHash)
    (encCtx : GroupContext GroupId TreeHash TranscriptHash → List Bool)
    (ctxBits : ℕ → MLSCommitTranscript → List Bool)
    (gid : GroupId) (epoch : ℕ) (th0 : TreeHash) (tr0 : TranscriptHash)
    (sender : LeafIndex m) (n : ℕ)
    (app0 conf0 : { s : List Bool // s.length = n })
    (baseTree : ((k : ℕ) → k < m → { s : List Bool // s.length = n }) →
      PublicRatchetTree m (List Bool))
    (senderPriv : MemberPrivateState m (List Bool))
    (hleaf : senderPriv.leaf = sender)
    (hkey : (senderPriv.directSecret 0 (Nat.zero_le m)).isSome = true)
    (hact : ∀ cs, ((baseTree cs).node (leafPos sender)).isBlank = false)
    (hcop : ∀ cs k (hk : k < m),
      (baseTree cs).node (copathNode sender k hk) =
        ⟨some ((wordTreeKEMScheme encaps decaps deriveKP treeKDF htreeLen n).deriveKeyPair
          (cs k hk)).1⟩)
    (A : MLSEpochFSAdversary)
    (hctxEnc : ∀ ctx, (encCtx ctx).length = ctxLen n)
    (hnextCtx :
      ∀ (cs : (k : ℕ) → k < m → { s : List Bool // s.length = n })
        (leafSec : { s : List Bool // s.length = n })
        {nextMem : MemberState m (List Bool) (List Bool)}
        {c : TreeCommit m (List Bool) (List Bool × List Bool)
          { s : List Bool // s.length = n }},
        some (nextMem, c) ∈ (ProbComp.eval (treeKEMCreateCommit
          (wordTreeKEMScheme encaps decaps deriveKP treeKDF htreeLen n)
          ⟨baseTree cs, senderPriv⟩ leafSec)).support →
        encCtx ⟨gid, epoch + 1, hashTree nextMem.tree, hashTranscript tr0 c.updatePath⟩ =
          ctxBits n ⟨extractPathPublicKeys c.updatePath,
            extractUpdatePathEntries (baseTree cs) c.updatePath⟩) :
    ProbComp.eval (mlsEpochFSRealGame m deriveKP encaps treeKDF extractKDF ctxKDF expandKDF
        ctxBits A n) =
      ProbComp.eval (do
        let prevInit ← BitString.sampleList n
        let leafSec ← BitString.sampleList n
        let copathSeeds ← sampleCopathSeeds n m
        match ← mlsCommitEpoch (wordTreeKEMScheme encaps decaps deriveKP treeKDF htreeLen n)
          (wordMLSSchedule encCtx extractKDF ctxKDF expandKDF ctxLen hextractLen hctxLen
            hexpandLen n hctxEnc)
          hashTree hashTranscript
          ⟨⟨baseTree copathSeeds, senderPriv⟩, ⟨gid, epoch, th0, tr0⟩,
            ⟨List.ofFn (BitString.ofList n prevInit), List.length_ofFn⟩, app0, conf0⟩
          ⟨List.ofFn (BitString.ofList n leafSec), List.length_ofFn⟩ with
        | none => return false
        | some (nextSt, c, _) =>
          A n ⟨extractPathPublicKeys c.updatePath,
            extractUpdatePathEntries (baseTree copathSeeds) c.updatePath,
            extractDirectSecretKeys nextSt.memberState.priv,
            extractCopathSecretKeys
              (wordTreeKEMScheme encaps decaps deriveKP treeKDF htreeLen n) m copathSeeds,
            nextSt.currentConfirmationKey.val, nextSt.initSecret.val,
            nextSt.currentAppSecret.val⟩) := by
  simp only [mlsEpochFSRealGame, mlsCommitEpoch, wordMLSSchedule,
    MLSSchedule.deriveEpoch_confirmationKey, MLSSchedule.deriveEpoch_nextInitSecret,
    MLSSchedule.deriveEpoch_applicationSecret, pmf_norm, BitString.eval_sampleList]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun prevInit hprev => ?_
  have hpVal : List.ofFn (BitString.ofList n prevInit) = prevInit :=
    BitString.ofFn_ofList (BitString.length_of_mem_support_uniformList hprev)
  have htk := eval_singleEpoch_wordTreeKEM_eq encaps decaps deriveKP treeKDF htreeLen m sender n
    baseTree senderPriv hleaf hkey hact hcop
    (fun pathPKs copathEntries senderSKs copathSKs commitSec =>
      let ctx := ctxBits n ⟨pathPKs, copathEntries⟩
      let joiner := ctxKDF (extractKDF prevInit commitSec) (false :: ctx)
      let epochSec := ctxKDF joiner (true :: ctx)
      A n ⟨pathPKs, copathEntries, senderSKs, copathSKs,
        expandKDF epochSec [false, true], expandKDF epochSec [true, false],
        expandKDF epochSec [false, false]⟩)
  simp only [pmf_norm, BitString.eval_sampleList] at htk
  rw [htk]
  refine congrArg _ (funext fun leafSec => congrArg _ (funext fun cs => ?_))
  refine Probability.PMF.bind_congr_on_support _ _ _ fun opt hopt => ?_
  cases opt with
  | none =>
    exfalso
    have hcomm := treeKEMCreateCommit_of_active
      (S := wordTreeKEMScheme encaps decaps deriveKP treeKDF htreeLen n)
      (st := ⟨baseTree cs, senderPriv⟩) ⟨List.ofFn (BitString.ofList n leafSec), List.length_ofFn⟩
      (by simpa [hleaf] using hact cs) hkey
    rw [hcomm] at hopt
    simp only [pmf_norm, PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff,
      reduceCtorEq] at hopt
    exact hopt.choose_spec.2
  | some p =>
    rcases p with ⟨nextMem, c⟩
    simp only [pmf_norm, hpVal, hnextCtx cs _ hopt]

private structure MLSFSRunAux where
  transcript : MLSCommitTranscript
  senderSecretKeys : List (List Bool)
  copathSecretKeys : List (List Bool)
  commitSec : List Bool

private enc_structure encMLSFSRunAux : MLSFSRunAux where
  transcript : encMLSCommitTranscript,
  senderSecretKeys : (encList encBits),
  copathSecretKeys : (encList encBits),
  commitSec : encBits

private noncomputable def sampleMLSFSRunAux (m : ℕ)
    (deriveKP : ℕ → List Bool → List Bool × List Bool)
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (treeKDF : List Bool → List Bool → List Bool)
    (n : ℕ) : ProbComp MLSFSRunAux := do
  let leafSec ← BitString.sampleList n
  let (copathEntries, copathSKs) ←
    sampleSingleEpochCopath (wordNodeKeyGen deriveKP treeKDF) encaps treeKDF n leafSec m
  return ⟨⟨wordPathPublicKeys deriveKP treeKDF n m leafSec, copathEntries⟩,
    wordDirectSecretKeys deriveKP treeKDF n m leafSec, copathSKs,
    treeKDF (wordPathSecret treeKDF leafSec m) [true, false]⟩

private theorem isPPTOn_sampleMLSFSRunAux (m : ℕ)
    {deriveKP : ℕ → List Bool → List Bool × List Bool}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {treeKDF : List Bool → List Bool → List Bool}
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2))
    (hderiveKP : ComputableInPolyTime (fun p : ℕ × List Bool => deriveKP p.1 p.2)
      (encProd encUnary encBits) (encProd encBits encBits))
    (htreeKDF : ComputableInPolyTime (fun p : List Bool × List Bool => treeKDF p.1 p.2)
      (encProd encBits encBits) encBits) :
    IsPPTOn encUnary encMLSFSRunAux (sampleMLSFSRunAux m deriveKP encaps treeKDF) := by
  have hkg := isPPTOn_wordNodeKeyGen hderiveKP htreeKDF
  have _ := isPPTOn_sampleSingleEpochCopath hkg hencaps htreeKDF m
  have _ := computableInPolyTime_wordPathPublicKeys hderiveKP htreeKDF m
  have _ := computableInPolyTime_wordDirectSecretKeys hderiveKP htreeKDF m
  have _ := computableInPolyTime_wordPathSecret htreeKDF m
  realize_ppt [sampleMLSFSRunAux]

private theorem length_sampleMLSFSRunAux_commitSec (m : ℕ)
    {deriveKP : ℕ → List Bool → List Bool × List Bool}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {treeKDF : List Bool → List Bool → List Bool}
    (htreeLen : ∀ k q, q.length = 2 → (treeKDF k q).length = k.length)
    (n : ℕ) {aux : MLSFSRunAux}
    (haux : aux ∈ (ProbComp.eval (sampleMLSFSRunAux m deriveKP encaps treeKDF n)).support) :
    aux.commitSec.length = n := by
  supp_cases haux [sampleMLSFSRunAux] with ⟨leafSec, hleaf, _, _, rfl⟩
  have hl := BitString.length_of_mem_support_uniformList (BitString.eval_sampleList n ▸ hleaf)
  have hps := length_wordPathSecret htreeLen hl m
  simpa [hps] using htreeLen (wordPathSecret treeKDF leafSec m) [true, false] rfl

/-- **Intermediate Step: Bridged Single-Epoch Passive MLS Forward Secrecy**: falls short of full
multi-epoch active MLS forward secrecy ([RFC9420], [AlwenCorettiDodisTse2020]) because it models a
single passive epoch at fixed tree height `m` starting from a uniform erased `prevInitSecret`,
without PSK injection, external commits, or active delivery-service tampering. Under **left-keyed**
`PseudorandomFunction extractKDF` on the erased `prevInitSecret`, polynomial-time `ctxBits`,
1-bit-labeled `PseudorandomFunctionOver (fun n => ctxLen n + 1) id ctxKDF`, and
`PseudorandomFunctionOver (fun _ => 2) id expandKDF`, the epoch `application_secret` remains
indistinguishable from uniform against all uniform strict PPT `MLSEpochFSAdversary`s even when the
full broadcast `UpdatePath`, post-commit sender `memberState.priv` keys, all persistent copath
decryption keys (which decrypt `commit_secret` from `UpdatePath`), `confirmation_key`, and
`next_init_secret` are compromised. -/
theorem mls_singleEpochFS_step (m : ℕ)
    {deriveKP : ℕ → List Bool → List Bool × List Bool}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {treeKDF extractKDF ctxKDF expandKDF : List Bool → List Bool → List Bool}
    {ctxLen : ℕ → ℕ} {ctxBits : ℕ → MLSCommitTranscript → List Bool}
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2))
    (hderiveKP : ComputableInPolyTime (fun p : ℕ × List Bool => deriveKP p.1 p.2)
      (encProd encUnary encBits) (encProd encBits encBits))
    (htreeKDFPoly : ComputableInPolyTime (fun p : List Bool × List Bool => treeKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (htreeLen : ∀ k q, q.length = 2 → (treeKDF k q).length = k.length)
    (hextractKDF : PseudorandomFunction extractKDF)
    (hctxBitsPoly : ComputableInPolyTime (fun p : ℕ × MLSCommitTranscript => ctxBits p.1 p.2)
      (encProd encUnary encMLSCommitTranscript) encBits)
    (hctxBitsLen : ∀ n tr, (ctxBits n tr).length = ctxLen n)
    (hctxKDF : PseudorandomFunctionOver (fun n => ctxLen n + 1) id ctxKDF)
    (hexpandKDF : PseudorandomFunctionOver (fun _ => 2) id expandKDF) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (mlsEpochFSRealGame m deriveKP encaps treeKDF extractKDF ctxKDF
        expandKDF ctxBits A n))
      (fun A n => ProbComp.eval (mlsEpochFSIdealGame m deriveKP encaps treeKDF extractKDF ctxKDF
        expandKDF ctxBits A n))
      MLSEpochFSAdversary.IsPPT := fun A hA => by
  dsimp only [MLSEpochFSAdversary.IsPPT] at hA
  have hAuxPPT := isPPTOn_sampleMLSFSRunAux m hencaps hderiveKP htreeKDFPoly
  refine (negligible_mlsScheduleStages encMLSFSRunAux hextractKDF hctxKDF hexpandKDF hAuxPPT
    (qExt := MLSFSRunAux.commitSec) (qCtx := fun n aux => ctxBits n aux.transcript)
    (view := fun n aux c nx ap => A n ⟨aux.transcript.pathPublicKeys,
      aux.transcript.copathEntries, aux.senderSecretKeys, aux.copathSecretKeys, c, nx, ap⟩)
    (by realize_ppt) (fun n _ haux => length_sampleMLSFSRunAux_commitSec m htreeLen n haux)
    (by realize_ppt) (fun n aux => hctxBitsLen n aux.transcript) (by realize_ppt)).congr fun n => ?_
  have hEq (b : Bool) :
      ProbComp.eval (if b then mlsEpochFSIdealGame m deriveKP encaps treeKDF extractKDF ctxKDF
        expandKDF ctxBits A n else mlsEpochFSRealGame m deriveKP encaps treeKDF extractKDF ctxKDF
        expandKDF ctxBits A n) =
      ProbComp.eval (do
        let aux ← sampleMLSFSRunAux m deriveKP encaps treeKDF n
        let k ← BitString.sampleList n
        let ctx := ctxBits n aux.transcript
        let e := ctxKDF (ctxKDF (extractKDF k aux.commitSec) (false :: ctx)) (true :: ctx)
        if b then
          let appIdeal ← BitString.sampleList n
          A n ⟨aux.transcript.pathPublicKeys, aux.transcript.copathEntries, aux.senderSecretKeys,
            aux.copathSecretKeys, expandKDF e [false, true], expandKDF e [true, false], appIdeal⟩
        else
          A n ⟨aux.transcript.pathPublicKeys, aux.transcript.copathEntries, aux.senderSecretKeys,
            aux.copathSecretKeys, expandKDF e [false, true], expandKDF e [true, false],
            expandKDF e [false, false]⟩) := by
    cases b <;>
      (simp only [mlsEpochFSRealGame, mlsEpochFSIdealGame, sampleMLSFSRunAux, Bool.false_eq_true,
        ↓reduceIte, pmf_norm, BitString.eval_sampleList]
       pmf_swap)
  have hF := hEq false
  have hT := hEq true
  simp only [Bool.false_eq_true, ↓reduceIte] at hF hT ⊢
  rw [hF, hT]

/-! ### Passive Fixed-Height-`m` TreeKEM + MLS Two-Epoch PCS Healing Step -/

/-- Passive fixed-height-`m` TreeKEM + MLS two-epoch PCS real game: compromises pre-epoch-`t`
`init0`, epoch `t`'s `oldLeaf` and broadcast `UpdatePath`, derives epoch `t`'s carried
`prevInitSecret` through `wordMLSSchedule` under `oldCtxBits n ⟨oldPKs, oldEntries⟩`, executes an
uncorrupted healing commit exposing `newPathPublicKeys` and `newCopathEntries`, derives the
chained transcript-dependent context `ctx = ctxBits n ⟨oldPKs, oldEntries, newPKs, newEntries⟩`,
extracts `prk = extractKDF prevInit commitSec`, derives context-bound `joinerSec` and `epochSec`,
leaks `(confirmationKey, nextInitSecret)`, and challenges epoch `(t + 1)`'s real
`applicationSecret`. -/
@[expose] noncomputable def mlsTreeKEMPCSRealGame (m : ℕ)
    (deriveKP : ℕ → List Bool → List Bool × List Bool)
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (treeKDF extractKDF ctxKDF expandKDF : List Bool → List Bool → List Bool)
    (oldCtxBits : ℕ → MLSCommitTranscript → List Bool)
    (ctxBits : ℕ → MLSPCSTranscript → List Bool)
    (A : MLSPCSAdversary) (n : ℕ) : ProbComp Bool := do
  let init0 ← BitString.sampleList n
  let oldLeaf ← BitString.sampleList n
  let freshLeaf ← BitString.sampleList n
  let (oldEntries, newEntries) ←
    sampleCopathHealingPair (wordNodeKeyGen deriveKP treeKDF) encaps treeKDF n
      oldLeaf freshLeaf m 0
  let oldPKs := wordPathPublicKeys deriveKP treeKDF n m oldLeaf
  let newPKs := wordPathPublicKeys deriveKP treeKDF n m freshLeaf
  let oldCtx := oldCtxBits n ⟨oldPKs, oldEntries⟩
  let oldCommitSec := treeKDF (wordPathSecret treeKDF oldLeaf m) [true, false]
  let oldJoiner := ctxKDF (extractKDF init0 oldCommitSec) (false :: oldCtx)
  let oldEpoch := ctxKDF oldJoiner (true :: oldCtx)
  let prevInit := expandKDF oldEpoch [true, false]
  let ctx := ctxBits n ⟨oldPKs, oldEntries, newPKs, newEntries⟩
  let commitSec := treeKDF (wordPathSecret treeKDF freshLeaf m) [true, false]
  let joinerSec := ctxKDF (extractKDF prevInit commitSec) (false :: ctx)
  let epochSec := ctxKDF joinerSec (true :: ctx)
  A n ⟨init0, prevInit, oldLeaf, oldPKs, oldEntries, newPKs, newEntries,
    expandKDF epochSec [false, true], expandKDF epochSec [true, false],
    expandKDF epochSec [false, false]⟩

/-- Passive fixed-height-`m` TreeKEM + MLS two-epoch PCS ideal game: replaces epoch `(t + 1)`'s
`applicationSecret` with an independent uniform `n`-bit string. -/
@[expose] noncomputable def mlsTreeKEMPCSIdealGame (m : ℕ)
    (deriveKP : ℕ → List Bool → List Bool × List Bool)
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (treeKDF extractKDF ctxKDF expandKDF : List Bool → List Bool → List Bool)
    (oldCtxBits : ℕ → MLSCommitTranscript → List Bool)
    (ctxBits : ℕ → MLSPCSTranscript → List Bool)
    (A : MLSPCSAdversary) (n : ℕ) : ProbComp Bool := do
  let init0 ← BitString.sampleList n
  let oldLeaf ← BitString.sampleList n
  let freshLeaf ← BitString.sampleList n
  let (oldEntries, newEntries) ←
    sampleCopathHealingPair (wordNodeKeyGen deriveKP treeKDF) encaps treeKDF n
      oldLeaf freshLeaf m 0
  let oldPKs := wordPathPublicKeys deriveKP treeKDF n m oldLeaf
  let newPKs := wordPathPublicKeys deriveKP treeKDF n m freshLeaf
  let oldCtx := oldCtxBits n ⟨oldPKs, oldEntries⟩
  let oldCommitSec := treeKDF (wordPathSecret treeKDF oldLeaf m) [true, false]
  let oldJoiner := ctxKDF (extractKDF init0 oldCommitSec) (false :: oldCtx)
  let oldEpoch := ctxKDF oldJoiner (true :: oldCtx)
  let prevInit := expandKDF oldEpoch [true, false]
  let ctx := ctxBits n ⟨oldPKs, oldEntries, newPKs, newEntries⟩
  let commitSec := treeKDF (wordPathSecret treeKDF freshLeaf m) [true, false]
  let joinerSec := ctxKDF (extractKDF prevInit commitSec) (false :: ctx)
  let epochSec := ctxKDF joinerSec (true :: ctx)
  let appIdeal ← BitString.sampleList n
  A n ⟨init0, prevInit, oldLeaf, oldPKs, oldEntries, newPKs, newEntries,
    expandKDF epochSec [false, true], expandKDF epochSec [true, false], appIdeal⟩

private noncomputable def mlsTreeKEMPCSGame (m : ℕ)
    (deriveKP : ℕ → List Bool → List Bool × List Bool)
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (treeKDF extractKDF ctxKDF expandKDF : List Bool → List Bool → List Bool)
    (oldCtxBits : ℕ → MLSCommitTranscript → List Bool)
    (ctxBits : ℕ → MLSPCSTranscript → List Bool)
    (useIdeal : Bool) (A : MLSPCSAdversary) (n : ℕ) : ProbComp Bool :=
  if useIdeal then
    mlsTreeKEMPCSIdealGame m deriveKP encaps treeKDF extractKDF ctxKDF expandKDF oldCtxBits ctxBits
      A n
  else
    mlsTreeKEMPCSRealGame m deriveKP encaps treeKDF extractKDF ctxKDF expandKDF oldCtxBits ctxBits
      A n

/-- Explicit PPT reduction lifting an `MLSPCSAdversary` into a typed `TreeKEMPCSAdversary`. -/
noncomputable def mlsToTreeKEMDistinguisher (m : ℕ)
    (treeKDF extractKDF ctxKDF expandKDF : List Bool → List Bool → List Bool)
    (oldCtxBits : ℕ → MLSCommitTranscript → List Bool)
    (ctxBits : ℕ → MLSPCSTranscript → List Bool) (useIdeal : Bool) (A : MLSPCSAdversary) :
    TreeKEMPCSAdversary := fun n treeView => do
  let init0 ← BitString.sampleList n
  let oldCtx := oldCtxBits n ⟨treeView.oldPathPublicKeys, treeView.oldCopathEntries⟩
  let oldCommit := treeKDF (wordPathSecret treeKDF treeView.leakedOldLeaf m) [true, false]
  let oldJoiner := ctxKDF (extractKDF init0 oldCommit) (false :: oldCtx)
  let oldEpoch := ctxKDF oldJoiner (true :: oldCtx)
  let prevInit := expandKDF oldEpoch [true, false]
  let ctx := ctxBits n ⟨treeView.oldPathPublicKeys, treeView.oldCopathEntries,
    treeView.newPathPublicKeys, treeView.newCopathEntries⟩
  let joiner := ctxKDF (extractKDF prevInit treeView.challengeCommitSecret) (false :: ctx)
  let epochSec := ctxKDF joiner (true :: ctx)
  let confKey := expandKDF epochSec [false, true]
  let nextInit := expandKDF epochSec [true, false]
  if useIdeal then
    let appIdeal ← BitString.sampleList n
    A n ⟨init0, prevInit, treeView.leakedOldLeaf, treeView.oldPathPublicKeys,
      treeView.oldCopathEntries, treeView.newPathPublicKeys, treeView.newCopathEntries, confKey,
      nextInit, appIdeal⟩
  else
    A n ⟨init0, prevInit, treeView.leakedOldLeaf, treeView.oldPathPublicKeys,
      treeView.oldCopathEntries, treeView.newPathPublicKeys, treeView.newCopathEntries, confKey,
      nextInit, expandKDF epochSec [false, false]⟩

/-- `mlsToTreeKEMDistinguisher` is uniform strict PPT whenever `treeKDF`, `extractKDF`, `ctxKDF`,
`expandKDF`, `oldCtxBits`, `ctxBits`, and `A` are. -/
theorem isPPT_mlsToTreeKEMDistinguisher (m : ℕ)
    {treeKDF extractKDF ctxKDF expandKDF : List Bool → List Bool → List Bool}
    {oldCtxBits : ℕ → MLSCommitTranscript → List Bool}
    {ctxBits : ℕ → MLSPCSTranscript → List Bool}
    (htreeKDF : ComputableInPolyTime (fun p : List Bool × List Bool => treeKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hextractKDF : ComputableInPolyTime (fun p : List Bool × List Bool => extractKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hctxKDF : ComputableInPolyTime (fun p : List Bool × List Bool => ctxKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hexpandKDF : ComputableInPolyTime (fun p : List Bool × List Bool => expandKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (holdCtxBits : ComputableInPolyTime (fun p : ℕ × MLSCommitTranscript => oldCtxBits p.1 p.2)
      (encProd encUnary encMLSCommitTranscript) encBits)
    (hctxBits : ComputableInPolyTime (fun p : ℕ × MLSPCSTranscript => ctxBits p.1 p.2)
      (encProd encUnary encMLSPCSTranscript) encBits)
    (useIdeal : Bool) {A : MLSPCSAdversary} (hA : A.IsPPT) :
    (mlsToTreeKEMDistinguisher m treeKDF extractKDF ctxKDF expandKDF oldCtxBits ctxBits useIdeal
      A).IsPPT := by
  dsimp only [MLSPCSAdversary.IsPPT] at hA
  have _ := computableInPolyTime_wordPathSecret htreeKDF m
  cases useIdeal <;> realize_ppt [TreeKEMPCSAdversary.IsPPT, mlsToTreeKEMDistinguisher]

private structure MLSRunAux where
  init0 : List Bool
  prevInit : List Bool
  oldLeaf : List Bool
  transcript : MLSPCSTranscript

private enc_structure encMLSRunAux : MLSRunAux where
  init0 : encBits, prevInit : encBits, oldLeaf : encBits, transcript : encMLSPCSTranscript

private noncomputable def sampleMLSRunAux (m : ℕ)
    (deriveKP : ℕ → List Bool → List Bool × List Bool)
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (treeKDF extractKDF ctxKDF expandKDF : List Bool → List Bool → List Bool)
    (oldCtxBits : ℕ → MLSCommitTranscript → List Bool)
    (n : ℕ) : ProbComp MLSRunAux := do
  let init0 ← BitString.sampleList n
  let oldLeaf ← BitString.sampleList n
  let freshLeaf ← BitString.sampleList n
  let (oldEntries, newEntries) ←
    sampleCopathHealingPair (wordNodeKeyGen deriveKP treeKDF) encaps treeKDF n
      oldLeaf freshLeaf m 0
  let oldPKs := wordPathPublicKeys deriveKP treeKDF n m oldLeaf
  let oldCtx := oldCtxBits n ⟨oldPKs, oldEntries⟩
  let oldCommit := treeKDF (wordPathSecret treeKDF oldLeaf m) [true, false]
  let oldJoiner := ctxKDF (extractKDF init0 oldCommit) (false :: oldCtx)
  let oldEpoch := ctxKDF oldJoiner (true :: oldCtx)
  let prevInit := expandKDF oldEpoch [true, false]
  return ⟨init0, prevInit, oldLeaf,
    ⟨oldPKs, oldEntries, wordPathPublicKeys deriveKP treeKDF n m freshLeaf, newEntries⟩⟩

private theorem isPPTOn_sampleMLSRunAux (m : ℕ)
    {deriveKP : ℕ → List Bool → List Bool × List Bool}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {treeKDF extractKDF ctxKDF expandKDF : List Bool → List Bool → List Bool}
    {oldCtxBits : ℕ → MLSCommitTranscript → List Bool}
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2))
    (hderiveKP : ComputableInPolyTime (fun p : ℕ × List Bool => deriveKP p.1 p.2)
      (encProd encUnary encBits) (encProd encBits encBits))
    (htreeKDF : ComputableInPolyTime (fun p : List Bool × List Bool => treeKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hextractKDF : ComputableInPolyTime (fun p : List Bool × List Bool => extractKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hctxKDF : ComputableInPolyTime (fun p : List Bool × List Bool => ctxKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hexpandKDF : ComputableInPolyTime (fun p : List Bool × List Bool => expandKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (holdCtxBits : ComputableInPolyTime (fun p : ℕ × MLSCommitTranscript => oldCtxBits p.1 p.2)
      (encProd encUnary encMLSCommitTranscript) encBits) :
    IsPPTOn encUnary encMLSRunAux
      (sampleMLSRunAux m deriveKP encaps treeKDF extractKDF ctxKDF expandKDF oldCtxBits) := by
  have hkg := isPPTOn_wordNodeKeyGen hderiveKP htreeKDF
  have _ := isPPTOn_sampleCopathHealingPair hkg hencaps htreeKDF 0 m
  have _ := computableInPolyTime_wordPathPublicKeys hderiveKP htreeKDF m
  have _ := computableInPolyTime_wordPathSecret htreeKDF m
  realize_ppt [sampleMLSRunAux]

private theorem length_sampleMLSRunAux_prevInit (m : ℕ)
    {deriveKP : ℕ → List Bool → List Bool × List Bool}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {treeKDF extractKDF ctxKDF expandKDF : List Bool → List Bool → List Bool}
    {oldCtxLen : ℕ → ℕ} {oldCtxBits : ℕ → MLSCommitTranscript → List Bool}
    (htreeLen : ∀ k q, q.length = 2 → (treeKDF k q).length = k.length)
    (hextractLen : ∀ k q, q.length = k.length → (extractKDF k q).length = k.length)
    (hctxLen : ∀ k q, q.length = oldCtxLen k.length + 1 → (ctxKDF k q).length = k.length)
    (hexpandLen : ∀ k q, q.length = 2 → (expandKDF k q).length = k.length)
    (holdCtxBitsLen : ∀ n tr, (oldCtxBits n tr).length = oldCtxLen n)
    (n : ℕ) {aux : MLSRunAux}
    (haux : aux ∈ (ProbComp.eval (sampleMLSRunAux m deriveKP encaps treeKDF extractKDF ctxKDF
      expandKDF oldCtxBits n)).support) :
    aux.prevInit.length = n := by
  supp_cases haux [sampleMLSRunAux] with ⟨init0, hi0, oldLeaf, ho, _, _, entries, _, rfl⟩
  have hiLen := BitString.length_of_mem_support_uniformList (BitString.eval_sampleList n ▸ hi0)
  have hoLen := BitString.length_of_mem_support_uniformList (BitString.eval_sampleList n ▸ ho)
  have hps := length_wordPathSecret htreeLen hoLen m
  let oldCommit := treeKDF (wordPathSecret treeKDF oldLeaf m) [true, false]
  have hcLen : oldCommit.length = n := by
    simpa [oldCommit, hps] using htreeLen (wordPathSecret treeKDF oldLeaf m) [true, false] rfl
  let prk := extractKDF init0 oldCommit
  have hprk : prk.length = n := by
    simpa [prk, hiLen] using hextractLen init0 oldCommit (hcLen.trans hiLen.symm)
  let oldCtx := oldCtxBits n ⟨wordPathPublicKeys deriveKP treeKDF n m oldLeaf, entries.1⟩
  let j := ctxKDF prk (false :: oldCtx)
  have hj : j.length = n := by
    simpa [j, hprk] using hctxLen prk (false :: oldCtx) (by simp [hprk, oldCtx, holdCtxBitsLen])
  let e := ctxKDF j (true :: oldCtx)
  have he : e.length = n := by
    simpa [e, hj] using hctxLen j (true :: oldCtx) (by simp [hj, oldCtx, holdCtxBitsLen])
  simpa [e, he] using hexpandLen e [true, false] rfl

private noncomputable def mlsRunFinalPost
    (expandKDF : List Bool → List Bool → List Bool)
    (useIdeal : Bool) (A : MLSPCSAdversary)
    (n : ℕ) (aux : MLSRunAux) (epochSec : List Bool) : ProbComp Bool := do
  let confKey := expandKDF epochSec [false, true]
  let nextInit := expandKDF epochSec [true, false]
  if useIdeal then
    let appIdeal ← BitString.sampleList n
    A n ⟨aux.init0, aux.prevInit, aux.oldLeaf, aux.transcript.oldPathPublicKeys,
      aux.transcript.oldCopathEntries, aux.transcript.newPathPublicKeys,
      aux.transcript.newCopathEntries, confKey, nextInit, appIdeal⟩
  else
    A n ⟨aux.init0, aux.prevInit, aux.oldLeaf, aux.transcript.oldPathPublicKeys,
      aux.transcript.oldCopathEntries, aux.transcript.newPathPublicKeys,
      aux.transcript.newCopathEntries, confKey, nextInit, expandKDF epochSec [false, false]⟩

private theorem eval_treeKEMReal_mlsToTreeKEM (m : ℕ)
    (deriveKP : ℕ → List Bool → List Bool × List Bool)
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (treeKDF extractKDF ctxKDF expandKDF : List Bool → List Bool → List Bool)
    (oldCtxBits : ℕ → MLSCommitTranscript → List Bool)
    (ctxBits : ℕ → MLSPCSTranscript → List Bool)
    (useIdeal : Bool) (A : MLSPCSAdversary) (n : ℕ) :
    ProbComp.eval (treeKEMPCSRealGame deriveKP encaps m treeKDF
      (mlsToTreeKEMDistinguisher m treeKDF extractKDF ctxKDF expandKDF oldCtxBits ctxBits useIdeal
        A) n) =
      ProbComp.eval (mlsTreeKEMPCSGame m deriveKP encaps treeKDF extractKDF ctxKDF expandKDF
        oldCtxBits ctxBits useIdeal A n) := by
  cases useIdeal <;>
    (simp only [treeKEMPCSRealGame, mlsToTreeKEMDistinguisher, mlsTreeKEMPCSGame,
      mlsTreeKEMPCSRealGame, mlsTreeKEMPCSIdealGame, Bool.false_eq_true, ↓reduceIte,
      pmf_norm, BitString.eval_sampleList]
     pmf_swap)

/-- **Typed-to-word TreeKEM + MLS two-epoch PCS bridge**: running two consecutive `mlsCommitEpoch`
transitions (epoch `t` followed by healing epoch `t + 1`) on `(wordTreeKEMScheme, wordMLSSchedule)`
over any height-`m` copath-agreeing base tree `baseTree` with active committing sender
`(baseTree copathSeeds, senderPriv)`, deriving `st1.initSecret` and `st1.context` through epoch
`t`'s `mlsCommitEpoch` and chaining them into epoch `(t + 1)`'s `mlsCommitEpoch`, has the exact
same distribution as `mlsTreeKEMPCSRealGame`. -/
theorem eval_mlsCommitEpoch_word_eq
    {GroupId TreeHash TranscriptHash : Type} {m : ℕ}
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (deriveKP : ℕ → List Bool → List Bool × List Bool)
    (treeKDF extractKDF ctxKDF expandKDF : List Bool → List Bool → List Bool)
    (ctxLen : ℕ → ℕ)
    (htreeLen : ∀ k q, q.length = 2 → (treeKDF k q).length = k.length)
    (hextractLen : ∀ k q, q.length = k.length → (extractKDF k q).length = k.length)
    (hctxLen : ∀ k q, q.length = ctxLen k.length + 1 → (ctxKDF k q).length = k.length)
    (hexpandLen : ∀ k q, q.length = 2 → (expandKDF k q).length = k.length)
    (hashTree : PublicRatchetTree m (List Bool) → TreeHash)
    (hashTranscript : TranscriptHash → UpdatePath m (List Bool) (List Bool × List Bool) →
      TranscriptHash)
    (encCtx : GroupContext GroupId TreeHash TranscriptHash → List Bool)
    (oldCtxBits : ℕ → MLSCommitTranscript → List Bool)
    (ctxBits : ℕ → MLSPCSTranscript → List Bool)
    (gid : GroupId) (epoch : ℕ) (th0 : TreeHash) (tr0 : TranscriptHash)
    (sender : LeafIndex m) (n : ℕ)
    (app0 conf0 : { s : List Bool // s.length = n })
    (baseTree : ((k : ℕ) → k < m → { s : List Bool // s.length = n }) →
      PublicRatchetTree m (List Bool))
    (senderPriv : MemberPrivateState m (List Bool))
    (hleaf : senderPriv.leaf = sender)
    (hkey : (senderPriv.directSecret 0 (Nat.zero_le m)).isSome = true)
    (hact : ∀ cs, ((baseTree cs).node (leafPos sender)).isBlank = false)
    (hcop : ∀ cs k (hk : k < m),
      (baseTree cs).node (copathNode sender k hk) =
        ⟨some ((wordTreeKEMScheme encaps decaps deriveKP treeKDF htreeLen n).deriveKeyPair
          (cs k hk)).1⟩)
    (A : MLSPCSAdversary)
    (hctxEnc : ∀ ctx, (encCtx ctx).length = ctxLen n)
    (holdCtx :
      ∀ (cs : (k : ℕ) → k < m → { s : List Bool // s.length = n })
        (oldSec : { s : List Bool // s.length = n })
        {mem1 : MemberState m (List Bool) (List Bool)}
        {cOld : TreeCommit m (List Bool) (List Bool × List Bool)
          { s : List Bool // s.length = n }},
        some (mem1, cOld) ∈ (ProbComp.eval (treeKEMCreateCommit
          (wordTreeKEMScheme encaps decaps deriveKP treeKDF htreeLen n)
          ⟨baseTree cs, senderPriv⟩ oldSec)).support →
        encCtx ⟨gid, epoch + 1, hashTree mem1.tree, hashTranscript tr0 cOld.updatePath⟩ =
          oldCtxBits n ⟨extractPathPublicKeys cOld.updatePath,
            extractUpdatePathEntries (baseTree cs) cOld.updatePath⟩)
    (hnextCtx :
      ∀ (cs : (k : ℕ) → k < m → { s : List Bool // s.length = n })
        (oldSec freshSec : { s : List Bool // s.length = n })
        {mem1 mem2 : MemberState m (List Bool) (List Bool)}
        {cOld cNew : TreeCommit m (List Bool) (List Bool × List Bool)
          { s : List Bool // s.length = n }},
        some (mem1, cOld) ∈ (ProbComp.eval (treeKEMCreateCommit
          (wordTreeKEMScheme encaps decaps deriveKP treeKDF htreeLen n)
          ⟨baseTree cs, senderPriv⟩ oldSec)).support →
        some (mem2, cNew) ∈ (ProbComp.eval (treeKEMCreateCommit
          (wordTreeKEMScheme encaps decaps deriveKP treeKDF htreeLen n)
          mem1 freshSec)).support →
        encCtx ⟨gid, epoch + 1 + 1, hashTree mem2.tree,
          hashTranscript (hashTranscript tr0 cOld.updatePath) cNew.updatePath⟩ =
          ctxBits n ⟨extractPathPublicKeys cOld.updatePath,
            extractUpdatePathEntries (baseTree cs) cOld.updatePath,
            extractPathPublicKeys cNew.updatePath,
            extractUpdatePathEntries mem1.tree cNew.updatePath⟩) :
    ProbComp.eval (mlsTreeKEMPCSRealGame m deriveKP encaps treeKDF extractKDF ctxKDF expandKDF
        oldCtxBits ctxBits A n) =
      ProbComp.eval (do
        let init0 ← BitString.sampleList n
        let oldLeaf ← BitString.sampleList n
        let freshLeaf ← BitString.sampleList n
        let copathSeeds ← sampleCopathSeeds n m
        match ← mlsCommitEpoch (wordTreeKEMScheme encaps decaps deriveKP treeKDF htreeLen n)
          (wordMLSSchedule encCtx extractKDF ctxKDF expandKDF ctxLen hextractLen hctxLen
            hexpandLen n hctxEnc)
          hashTree hashTranscript
          ⟨⟨baseTree copathSeeds, senderPriv⟩, ⟨gid, epoch, th0, tr0⟩,
            ⟨List.ofFn (BitString.ofList n init0), List.length_ofFn⟩, app0, conf0⟩
          ⟨List.ofFn (BitString.ofList n oldLeaf), List.length_ofFn⟩ with
        | none => return false
        | some (st1, cOld, _) =>
          match ← mlsCommitEpoch (wordTreeKEMScheme encaps decaps deriveKP treeKDF htreeLen n)
            (wordMLSSchedule encCtx extractKDF ctxKDF expandKDF ctxLen hextractLen hctxLen
              hexpandLen n hctxEnc)
            hashTree hashTranscript st1
            ⟨List.ofFn (BitString.ofList n freshLeaf), List.length_ofFn⟩ with
          | none => return false
          | some (nextSt, cNew, _) =>
            A n ⟨init0, st1.initSecret.val, oldLeaf, extractPathPublicKeys cOld.updatePath,
              extractUpdatePathEntries (baseTree copathSeeds) cOld.updatePath,
              extractPathPublicKeys cNew.updatePath,
              extractUpdatePathEntries st1.memberState.tree cNew.updatePath,
              nextSt.currentConfirmationKey.val, nextSt.initSecret.val,
              nextSt.currentAppSecret.val⟩) := by
  have h0 := (eval_treeKEMReal_mlsToTreeKEM m deriveKP encaps treeKDF extractKDF ctxKDF expandKDF
    oldCtxBits ctxBits false A n).symm
  simp only [mlsTreeKEMPCSGame, Bool.false_eq_true, ↓reduceIte] at h0
  rw [h0, eval_twoEpoch_wordTreeKEM_eq encaps decaps deriveKP treeKDF htreeLen m sender n
    baseTree senderPriv hleaf hkey hact hcop _]
  simp only [mlsToTreeKEMDistinguisher, mlsCommitEpoch, wordMLSSchedule,
    MLSSchedule.deriveEpoch_confirmationKey, MLSSchedule.deriveEpoch_nextInitSecret,
    MLSSchedule.deriveEpoch_applicationSecret, Bool.false_eq_true, ↓reduceIte,
    pmf_norm, BitString.eval_sampleList]
  rw [eq_comm, PMF.bind_comm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun o ho => ?_
  have hoVal : List.ofFn (BitString.ofList n o) = o :=
    BitString.ofFn_ofList (BitString.length_of_mem_support_uniformList ho)
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun f => ?_)
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun cs => ?_)
  rw [PMF.bind_comm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun opt1 hc1 => ?_
  cases opt1 with
  | none => simp only [pmf_norm, PMF.bind_const]
  | some p1 =>
    rcases p1 with ⟨mem1, cOld⟩
    simp only [pmf_norm]
    rw [PMF.bind_comm]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun opt2 hc2 => ?_
    cases opt2 with
    | none => simp only [pmf_norm, PMF.bind_const]
    | some p2 =>
      rcases p2 with ⟨mem2, cNew⟩
      simp only [pmf_norm, BitString.eval_sampleList]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun init0 hi0 => ?_
      have hiVal : List.ofFn (BitString.ofList n init0) = init0 :=
        BitString.ofFn_ofList (BitString.length_of_mem_support_uniformList hi0)
      let S := wordTreeKEMScheme encaps decaps deriveKP treeKDF htreeLen n
      obtain ⟨_, _, _, _, _, hcommOld⟩ := (mem_support_treeKEMCreateCommit_some_iff (S := S)).mp hc1
      have hcsOld : cOld.commitSecret.val = treeKDF (wordPathSecret treeKDF o m) [true, false] := by
        rw [hcommOld]
        change treeKDF (pathSecretAt S ⟨List.ofFn (BitString.ofList n o), List.length_ofFn⟩ m).val
          [true, false] = _
        rw [val_pathSecretAt_wordTreeKEMScheme]
        dsimp only
        rw [hoVal]
      simp only [hiVal, holdCtx cs _ hc1, hnextCtx cs _ _ hc1 hc2, hcsOld]

private theorem eval_treeKEMIdeal_mlsToTreeKEM_eq_extractReal (m : ℕ)
    (deriveKP : ℕ → List Bool → List Bool × List Bool)
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (treeKDF extractKDF ctxKDF expandKDF : List Bool → List Bool → List Bool)
    (oldCtxBits : ℕ → MLSCommitTranscript → List Bool)
    (ctxBits : ℕ → MLSPCSTranscript → List Bool)
    (useIdeal : Bool) (A : MLSPCSAdversary) (n : ℕ) :
    ProbComp.eval (treeKEMPCSIdealGame deriveKP encaps m treeKDF
      (mlsToTreeKEMDistinguisher m treeKDF extractKDF ctxKDF expandKDF oldCtxBits ctxBits useIdeal
        A) n) =
      ProbComp.eval (do
        let aux ←
          sampleMLSRunAux m deriveKP encaps treeKDF extractKDF ctxKDF expandKDF oldCtxBits n
        let k ← BitString.sampleList n
        let ctx := ctxBits n aux.transcript
        mlsRunFinalPost expandKDF useIdeal A n aux
          (ctxKDF (ctxKDF (Function.swap extractKDF k aux.prevInit) (false :: ctx))
            (true :: ctx))) := by
  cases useIdeal <;>
    (simp only [treeKEMPCSIdealGame, mlsToTreeKEMDistinguisher, sampleMLSRunAux, mlsRunFinalPost,
      Function.swap, Bool.false_eq_true, ↓reduceIte, pmf_norm, BitString.eval_sampleList]
     rw [eq_comm, PMF.bind_comm]
     refine congrArg _ (funext fun _ => ?_)
     rw [PMF.bind_comm]
     refine congrArg _ (funext fun _ => ?_)
     pmf_swap)

/-- **Intermediate Step: Passive Fixed-Height-`m` TreeKEM + MLS PCS Healing**: falls short of full
adaptive active-adversary MLS security ([RFC9420], [AlwenCorettiDodisTse2020]) because it fixes
the tree height `m`, models passive epoch-boundary compromise of pre-epoch-`t` `init_secret`,
epoch-`t` carried `prevInitSecret`, updating leaf secret `leakedOldLeaf`, and epoch-`t` broadcast
`UpdatePath` under persistent singleton-resolution copath KEM keys followed by one honest healing
commit exposing `newPathPublicKeys` and `newCopathEntries`, and omits PSK injection, external
commits, confirmation MAC verification, Welcome messages, and an active delivery service. Under
`KEMINDCPA` (with `keyGen` tied to `deriveKP` on a uniform `n`-bit seed), `treeKDF` PRF,
right-keyed `Function.swap extractKDF` PRF, transcript-dependent polynomial-time `oldCtxBits` and
`ctxBits`, 1-bit-labeled `ctxKDF` PRF, and `expandKDF` PRF, epoch `(t + 1)`'s `application_secret`
is indistinguishable from uniform against all uniform strict PPT `MLSPCSAdversary`s even when
`(confirmation_key, next_init_secret)` are also compromised. -/
theorem mls_treeKEM_passivePCSHealing_step (m : ℕ)
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {deriveKP : ℕ → List Bool → List Bool × List Bool}
    {treeKDF extractKDF ctxKDF expandKDF : List Bool → List Bool → List Bool}
    {ctxLen : ℕ → ℕ}
    {oldCtxBits : ℕ → MLSCommitTranscript → List Bool}
    {ctxBits : ℕ → MLSPCSTranscript → List Bool}
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2))
    (hderiveKP : ComputableInPolyTime (fun p : ℕ × List Bool => deriveKP p.1 p.2)
      (encProd encUnary encBits) (encProd encBits encBits))
    (hkeyGenEq : ∀ n, ProbComp.eval (keyGen n) = (BitString.uniformList n).map (deriveKP n))
    (hkem : KEMINDCPA id keyGen encaps)
    (htreeKDF : PseudorandomFunctionOver (fun _ => 2) id treeKDF)
    (hextractKDF : PseudorandomFunction (Function.swap extractKDF))
    (holdCtxBitsPoly : ComputableInPolyTime (fun p : ℕ × MLSCommitTranscript => oldCtxBits p.1 p.2)
      (encProd encUnary encMLSCommitTranscript) encBits)
    (holdCtxBitsLen : ∀ n tr, (oldCtxBits n tr).length = ctxLen n)
    (hctxBitsPoly : ComputableInPolyTime (fun p : ℕ × MLSPCSTranscript => ctxBits p.1 p.2)
      (encProd encUnary encMLSPCSTranscript) encBits)
    (hctxBitsLen : ∀ n tr, (ctxBits n tr).length = ctxLen n)
    (hctxKDF : PseudorandomFunctionOver (fun n => ctxLen n + 1) id ctxKDF)
    (hexpandKDF : PseudorandomFunctionOver (fun _ => 2) id expandKDF) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (mlsTreeKEMPCSRealGame m deriveKP encaps treeKDF extractKDF ctxKDF
        expandKDF oldCtxBits ctxBits A n))
      (fun A n => ProbComp.eval (mlsTreeKEMPCSIdealGame m deriveKP encaps treeKDF extractKDF ctxKDF
        expandKDF oldCtxBits ctxBits A n))
      MLSPCSAdversary.IsPPT := by
  have hExtPoly := polyTime_of_swapPRF hextractKDF.polyTime
  have hextractLen : ∀ k q, q.length = k.length → (extractKDF k q).length = k.length :=
    fun k q hq => by simpa only [Function.swap, id_eq, hq] using hextractKDF.length_eq q k hq.symm
  have hAuxPPT := isPPTOn_sampleMLSRunAux m hencaps hderiveKP htreeKDF.polyTime hExtPoly
    hctxKDF.polyTime hexpandKDF.polyTime holdCtxBitsPoly
  have htk := treeKEM_passivePCSHealing_step m hencaps hderiveKP hkeyGenEq hkem htreeKDF
  let G0 (b : Bool) (A : MLSPCSAdversary) (n : ℕ) :=
    ProbComp.eval (mlsTreeKEMPCSGame m deriveKP encaps treeKDF extractKDF ctxKDF expandKDF
      oldCtxBits ctxBits b A n)
  let G1 (b : Bool) (A : MLSPCSAdversary) (n : ℕ) :=
    ProbComp.eval (treeKEMPCSIdealGame deriveKP encaps m treeKDF
      (mlsToTreeKEMDistinguisher m treeKDF extractKDF ctxKDF expandKDF oldCtxBits ctxBits b A) n)
  have hstep (b : Bool) : Game.Indistinguishable (G0 b) (G1 b) MLSPCSAdversary.IsPPT :=
    fun A hA => (htk _ (isPPT_mlsToTreeKEMDistinguisher m htreeKDF.polyTime hExtPoly
      hctxKDF.polyTime hexpandKDF.polyTime holdCtxBitsPoly hctxBitsPoly b hA)).congr fun n => by
        simp only [G0, G1, eval_treeKEMReal_mlsToTreeKEM]
  have hmid : Game.Indistinguishable (G1 false) (G1 true) MLSPCSAdversary.IsPPT := fun A hA => by
    dsimp only [MLSPCSAdversary.IsPPT] at hA
    refine (negligible_mlsScheduleStages encMLSRunAux hextractKDF hctxKDF hexpandKDF hAuxPPT
      (qExt := MLSRunAux.prevInit) (qCtx := fun n aux => ctxBits n aux.transcript)
      (view := fun n aux c nx ap => A n ⟨aux.init0, aux.prevInit, aux.oldLeaf,
        aux.transcript.oldPathPublicKeys, aux.transcript.oldCopathEntries,
        aux.transcript.newPathPublicKeys, aux.transcript.newCopathEntries, c, nx, ap⟩)
      (by realize_ppt)
      (fun n _ haux => length_sampleMLSRunAux_prevInit m htreeKDF.length_eq hextractLen
        hctxKDF.length_eq hexpandKDF.length_eq holdCtxBitsLen n haux)
      (by realize_ppt) (fun n aux => hctxBitsLen n aux.transcript) (by realize_ppt)).congr
      fun n => ?_
    have hF := eval_treeKEMIdeal_mlsToTreeKEM_eq_extractReal m deriveKP encaps treeKDF extractKDF
      ctxKDF expandKDF oldCtxBits ctxBits false A n
    have hT := eval_treeKEMIdeal_mlsToTreeKEM_eq_extractReal m deriveKP encaps treeKDF extractKDF
      ctxKDF expandKDF oldCtxBits ctxBits true A n
    simp only [G1, mlsRunFinalPost, Bool.false_eq_true, ↓reduceIte] at hF hT ⊢
    rw [hF, hT]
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

/-- **Intermediate Step: Passive Two-Context Group-Context Domain Separation**: falls short of
adaptive multi-context MLS security ([RFC9420]) because it compares two fixed polynomial-time
context-digest families `ctx₁ n ≠ ctx₂ n` under a single uniform `joiner_secret` against a passive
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

-- Non-vacuity witness for bridged `mlsEpochFSRealGame`: exact `Game.advantage = 0` for all
-- adversaries when `extractKDF` passes `prevInitSecret` through to `idealMLSExpandKDF`.
private example (m : ℕ) (deriveKP : ℕ → List Bool → List Bool × List Bool)
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (treeKDF : List Bool → List Bool → List Bool)
    (ctxBits : ℕ → MLSCommitTranscript → List Bool) (A : MLSEpochFSAdversary) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (mlsEpochFSRealGame m deriveKP encaps treeKDF (fun p _ => p) (fun j _ => j)
        idealMLSExpandKDF ctxBits A n))
      (ProbComp.eval (mlsEpochFSIdealGame m deriveKP encaps treeKDF (fun p _ => p) (fun j _ => j)
        idealMLSExpandKDF ctxBits A n)) = 0 := by
  suffices ProbComp.eval (mlsEpochFSRealGame m deriveKP encaps treeKDF (fun p _ => p)
        (fun j _ => j) idealMLSExpandKDF ctxBits A n) =
      ProbComp.eval (mlsEpochFSIdealGame m deriveKP encaps treeKDF (fun p _ => p) (fun j _ => j)
        idealMLSExpandKDF ctxBits A n) by
    rw [this, Game.advantage_self]
  simp only [mlsEpochFSRealGame, mlsEpochFSIdealGame, idealMLSExpandKDF, ↓reduceIte,
    ite_eq_right (by decide : ([false, true] : List Bool) ≠ [false, false]),
    ite_eq_right (by decide : ([true, false] : List Bool) ≠ [false, false]),
    pmf_norm, BitString.eval_sampleList, PMF.bind_const]
  pmf_swap

-- Non-vacuity witness for two-epoch `mlsTreeKEMPCSRealGame` with arbitrary transcript-dependent
-- `oldCtxBits` and `ctxBits`: exact `Game.advantage = 0` for all adversaries.
private example (m : ℕ) (deriveKP : ℕ → List Bool → List Bool × List Bool)
    (oldCtxBits : ℕ → MLSCommitTranscript → List Bool)
    (ctxBits : ℕ → MLSPCSTranscript → List Bool) (A : MLSPCSAdversary) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (mlsTreeKEMPCSRealGame m deriveKP idealWordEncaps idealNodeSepTreeKDF
        (fun _ c => c) (fun j _ => j) idealMLSExpandKDF oldCtxBits ctxBits A n))
      (ProbComp.eval (mlsTreeKEMPCSIdealGame m deriveKP idealWordEncaps idealNodeSepTreeKDF
        (fun _ c => c) (fun j _ => j) idealMLSExpandKDF oldCtxBits ctxBits A n)) = 0 := by
  suffices ProbComp.eval (mlsTreeKEMPCSRealGame m deriveKP idealWordEncaps idealNodeSepTreeKDF
        (fun _ c => c) (fun j _ => j) idealMLSExpandKDF oldCtxBits ctxBits A n) =
      ProbComp.eval (mlsTreeKEMPCSIdealGame m deriveKP idealWordEncaps idealNodeSepTreeKDF
        (fun _ c => c) (fun j _ => j) idealMLSExpandKDF oldCtxBits ctxBits A n) by
    rw [this, Game.advantage_self]
  have hid (s : List Bool) : wordPathSecret idealNodeSepTreeKDF s m = s := by
    induction m with
    | zero => rfl
    | succ k ih => simpa [wordPathSecret_succ, idealNodeSepTreeKDF] using ih
  have hpks (d : ℕ) : ∀ s : List Bool,
      wordPathPublicKeys deriveKP idealNodeSepTreeKDF n d s =
        List.replicate (d + 1) (deriveKP n []).1 := by
    induction d with
    | zero => intro _; simp [wordPathPublicKeys, idealNodeSepTreeKDF]
    | succ d ih =>
      intro s; simp [wordPathPublicKeys, idealNodeSepTreeKDF, ih, List.replicate_succ]
  have henc (k : ℕ) (pk : List Bool) :
      ProbComp.eval (idealWordEncaps k pk) =
        (BitString.uniformList k).bind fun key =>
          (BitString.uniformList k).map fun ct => (key, ct) := by
    simp [idealWordEncaps, pmf_norm, BitString.eval_sampleList]
  simp only [mlsTreeKEMPCSRealGame, mlsTreeKEMPCSIdealGame, idealMLSExpandKDF, hid, hpks,
    idealNodeSepTreeKDF, ↓reduceIte,
    ite_eq_right (by decide : ([true, false] : List Bool) ≠ [false, true]),
    ite_eq_right (by decide : ([false, true] : List Bool) ≠ [false, false]),
    ite_eq_right (by decide : ([true, false] : List Bool) ≠ [false, false]),
    pmf_norm, BitString.eval_sampleList]
  let sc (o : List Bool) :=
    ProbComp.eval (sampleCopathHealingPair (wordNodeKeyGen deriveKP idealNodeSepTreeKDF)
      idealWordEncaps idealNodeSepTreeKDF n o [] m 0)
  have hind (o f : List Bool) :
      ProbComp.eval (sampleCopathHealingPair (wordNodeKeyGen deriveKP idealNodeSepTreeKDF)
        idealWordEncaps idealNodeSepTreeKDF n o f m 0) = sc o :=
    eval_sampleCopathHealingPair_indep_freshLeaf (wordNodeKeyGen deriveKP idealNodeSepTreeKDF)
      idealWordEncaps (fun k _ => BitString.uniformList k) henc idealNodeSepTreeKDF n o f [] m
  simp_rw [hind]
  simp only [PMF.bind_const]
  pmf_swap

-- Positive witness: concrete transcript-dependent `oldCtxBits` and `ctxBits` reading BOTH
-- broadcast public keys and copath ciphertexts instantiate `mls_singleEpochFS_step` and
-- `mls_treeKEM_passivePCSHealing_step` directly.
private def singleCommitCtxBits (n : ℕ) (tr : MLSCommitTranscript) : List Bool :=
  BitString.listXor n [tr.pathPublicKeys.headD [],
    (tr.copathEntries.headD ⟨[], [], []⟩).kemCiphertext]

private def transcriptDepCtxBits (n : ℕ) (tr : MLSPCSTranscript) : List Bool :=
  BitString.listXor n [tr.oldPathPublicKeys.headD [], tr.newPathPublicKeys.headD [],
    (tr.newCopathEntries.headD ⟨[], [], []⟩).kemCiphertext]

private example (m : ℕ)
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {deriveKP : ℕ → List Bool → List Bool × List Bool}
    {treeKDF extractKDF ctxKDF expandKDF : List Bool → List Bool → List Bool}
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2))
    (hderiveKP : ComputableInPolyTime (fun p : ℕ × List Bool => deriveKP p.1 p.2)
      (encProd encUnary encBits) (encProd encBits encBits))
    (hkeyGenEq : ∀ n, ProbComp.eval (keyGen n) = (BitString.uniformList n).map (deriveKP n))
    (hkem : KEMINDCPA id keyGen encaps)
    (htreeKDF : PseudorandomFunctionOver (fun _ => 2) id treeKDF)
    (hextractL : PseudorandomFunction extractKDF)
    (hextractR : PseudorandomFunction (Function.swap extractKDF))
    (hctxKDF : PseudorandomFunctionOver (fun n => n + 1) id ctxKDF)
    (hexpandKDF : PseudorandomFunctionOver (fun _ => 2) id expandKDF) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (mlsEpochFSRealGame m deriveKP encaps treeKDF extractKDF ctxKDF
        expandKDF singleCommitCtxBits A n))
      (fun A n => ProbComp.eval (mlsEpochFSIdealGame m deriveKP encaps treeKDF extractKDF ctxKDF
        expandKDF singleCommitCtxBits A n))
      MLSEpochFSAdversary.IsPPT ∧
    Game.Indistinguishable
      (fun A n => ProbComp.eval (mlsTreeKEMPCSRealGame m deriveKP encaps treeKDF extractKDF ctxKDF
        expandKDF singleCommitCtxBits transcriptDepCtxBits A n))
      (fun A n => ProbComp.eval (mlsTreeKEMPCSIdealGame m deriveKP encaps treeKDF extractKDF ctxKDF
        expandKDF singleCommitCtxBits transcriptDepCtxBits A n))
      MLSPCSAdversary.IsPPT :=
  ⟨mls_singleEpochFS_step m hencaps hderiveKP htreeKDF.polyTime htreeKDF.length_eq hextractL
    (by realize_ppt [singleCommitCtxBits]) (fun n _ => BitString.length_listXor n _) hctxKDF
    hexpandKDF,
   mls_treeKEM_passivePCSHealing_step m hencaps hderiveKP hkeyGenEq hkem htreeKDF hextractR
    (by realize_ppt [singleCommitCtxBits]) (fun n _ => BitString.length_listXor n _)
    (by realize_ppt [transcriptDepCtxBits]) (fun n _ => BitString.length_listXor n _) hctxKDF
    hexpandKDF⟩

-- Positive witness: `wordMLSSchedule` binds `GroupContext` into `joinerSecret`, while
-- fixed-width `encCtx` (`hctxEnc : ∀ ctx, (encCtx ctx).length = ctxLen n`) is necessarily
-- compressing over unbounded `GroupContext.epoch : ℕ` (pigeonhole collision witness on
-- `wordMLSSchedule.deriveEpoch`).
private example {GroupId TreeHash TranscriptHash : Type}
    (gid : GroupId) (th : TreeHash) (tr : TranscriptHash)
    (encCtx : GroupContext GroupId TreeHash TranscriptHash → List Bool)
    (extractKDF ctxKDF expandKDF : List Bool → List Bool → List Bool)
    (ctxLen : ℕ → ℕ)
    (hextractLen : ∀ k q, q.length = k.length → (extractKDF k q).length = k.length)
    (hctxLen : ∀ k q, q.length = ctxLen k.length + 1 → (ctxKDF k q).length = k.length)
    (hexpandLen : ∀ k q, q.length = 2 → (expandKDF k q).length = k.length)
    (n : ℕ) (hctxEnc : ∀ ctx, (encCtx ctx).length = ctxLen n)
    (prevInit commitSec : { s : List Bool // s.length = n }) :
    let sched := wordMLSSchedule encCtx extractKDF ctxKDF expandKDF ctxLen hextractLen hctxLen
      hexpandLen n hctxEnc
    ∃ c₁ c₂ : GroupContext GroupId TreeHash TranscriptHash,
      c₁ ≠ c₂ ∧ encCtx c₁ = encCtx c₂ ∧
      sched.deriveEpoch prevInit commitSec c₁ = sched.deriveEpoch prevInit commitSec c₂ := by
  intro sched
  have hlt : Fintype.card (BitString (ctxLen n)) < Fintype.card (Fin (2 ^ ctxLen n + 1)) := by
    rw [BitString.card, Fintype.card_fin]
    exact Nat.lt_succ_self _
  obtain ⟨e₁, e₂, hne, hmap⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun e : Fin (2 ^ ctxLen n + 1) => BitString.ofList (ctxLen n) (encCtx ⟨gid, e.val, th, tr⟩))
    hlt
  have henc : encCtx ⟨gid, e₁.val, th, tr⟩ = encCtx ⟨gid, e₂.val, th, tr⟩ := by
    rw [← BitString.ofFn_ofList (hctxEnc ⟨gid, e₁.val, th, tr⟩),
      ← BitString.ofFn_ofList (hctxEnc ⟨gid, e₂.val, th, tr⟩), hmap]
  refine ⟨⟨gid, e₁.val, th, tr⟩, ⟨gid, e₂.val, th, tr⟩,
    fun h => hne (Fin.ext (congrArg GroupContext.epoch h)), henc, ?_⟩
  simp only [sched, MLSSchedule.deriveEpoch, wordMLSSchedule]
  congr 1 <;> apply Subtype.ext <;> simp only [henc]

-- Positive & negative witnesses: on a height-2 `populatedCopathTree`, `mlsProcessCommit`
-- accepts a valid commit from `sender = 0` at `member = 2` while rejecting a blank/removed sender,
-- wrong `groupId`, rolled-back `epoch` (`0` vs `6`), mismatched `treeHash`, and mismatched
-- `confirmedTranscriptHash`.
private example :
    let S : TreeKEMScheme ℕ ℕ ℕ ℕ :=
      ⟨(· + 10), fun s => (s + 100, s), (· + 7), fun pk sec => pure (pk + sec),
        fun sk ct => if sk + 100 ≤ ct then some (ct - (sk + 100)) else none⟩
    let sched : MLSSchedule ℕ (GroupContext ℕ ℕ ℕ) :=
      ⟨fun p c ctx => p + c + ctx.epoch,
        fun j ctx => j + ctx.treeHash + ctx.confirmedTranscriptHash,
        (· + 1), (· + 2), (· + 3)⟩
    let hashTree (t : PublicRatchetTree 2 ℕ) : ℕ := ((t.node (rootPos 2)).publicKey).getD 0
    let hashTr (prev : ℕ) (u : UpdatePath 2 ℕ ℕ) : ℕ := prev + u.pathPublicKeys 2 (by decide)
    let sender : LeafIndex 2 := ⟨0, by decide⟩
    let member : LeafIndex 2 := ⟨2, by decide⟩
    let hne : sender ≠ member := by decide
    let t0 := populatedCopathTree S sender (fun k _ => k + 1) (fun ℓ => ℓ.val + 5)
    let memSt : MLSMemberState 2 ℕ ℕ ℕ ℕ ℕ ℕ :=
      ⟨⟨t0, populatedCopathMemberPriv S hne (fun k _ => k + 1) (fun ℓ => ℓ.val + 5)⟩,
        ⟨42, 5, 0, 20⟩, 7, 0, 0⟩
    let memStAfterSenderRemoved : MLSMemberState 2 ℕ ℕ ℕ ℕ ℕ ℕ :=
      ⟨⟨applyRemovePublic t0 sender, applyRemovePrivate memSt.memberState.priv sender⟩,
        ⟨42, 5, 0, 20⟩, 7, 0, 0⟩
    let upd : UpdatePath 2 ℕ ℕ :=
      ⟨sender, fun k _ => 105 + 10 * k,
        fun k _ => if k = 0 then [⟨copathNode sender 0 (by decide), 116⟩]
          else [⟨copathNode sender 1 (by decide), 127⟩]⟩
    let validCtx : GroupContext ℕ ℕ ℕ := ⟨42, 6, 125, 145⟩
    (mlsProcessCommit S sched hashTree hashTr memSt upd validCtx).isSome = true ∧
    mlsProcessCommit S sched hashTree hashTr memStAfterSenderRemoved upd validCtx = none ∧
    mlsProcessCommit S sched hashTree hashTr memSt upd ⟨99, 6, 125, 145⟩ = none ∧
    mlsProcessCommit S sched hashTree hashTr memSt upd ⟨42, 0, 125, 145⟩ = none ∧
    mlsProcessCommit S sched hashTree hashTr memSt upd ⟨42, 6, 999, 145⟩ = none ∧
    mlsProcessCommit S sched hashTree hashTr memSt upd ⟨42, 6, 125, 999⟩ = none := by
  decide

private abbrev WitnessTreeHash : Type := List (List (Option (List Bool)))

private def witnessFullHashTree {h : ℕ} (t : PublicRatchetTree h (List Bool)) : WitnessTreeHash :=
  List.ofFn fun lvl : Fin (h + 1) =>
    List.ofFn fun off : Fin (2 ^ (h - lvl.val)) =>
      (t.node ⟨lvl.val, off.val, Nat.lt_succ_iff.mp lvl.isLt, off.isLt⟩).publicKey

private theorem injective_witnessFullHashTree (h : ℕ) :
    Function.Injective (witnessFullHashTree (h := h)) := by
  intro ⟨n₁⟩ ⟨n₂⟩ heq
  congr 1
  funext ⟨lvl, off, hle, hlt⟩
  have h1 := congrFun (List.ofFn_inj.mp heq) ⟨lvl, Nat.lt_succ_of_le hle⟩
  have h2 := congrFun (List.ofFn_inj.mp h1) ⟨off, hlt⟩
  rcases hA : n₁ ⟨lvl, off, hle, hlt⟩ with ⟨pk₁⟩
  rcases hB : n₂ ⟨lvl, off, hle, hlt⟩ with ⟨pk₂⟩
  exact congrArg PublicTreeNode.mk (by simpa [hA, hB] using h2)

private abbrev WitnessUpdateRecord : Type :=
  ℕ × List (List Bool) × List (List ((ℕ × ℕ) × List Bool × List Bool))

private abbrev WitnessTranscriptHash : Type := List WitnessUpdateRecord

private def witnessEncodeEntry {h : ℕ}
    (e : EncryptedNodeSecret h (List Bool × List Bool)) : (ℕ × ℕ) × List Bool × List Bool :=
  ((e.targetPos.level, e.targetPos.offset), e.ciphertext)

private def witnessFullHashTranscript {h : ℕ} (prev : WitnessTranscriptHash)
    (upd : UpdatePath h (List Bool) (List Bool × List Bool)) : WitnessTranscriptHash :=
  (upd.sender.val,
    List.ofFn (fun i : Fin (h + 1) => upd.pathPublicKeys i.val (Nat.lt_succ_iff.mp i.isLt)),
    List.ofFn (fun i : Fin h =>
      (upd.copathCiphertexts i.val i.isLt).map witnessEncodeEntry)) :: prev

private theorem injective_witnessFullHashTranscript (h : ℕ) :
    Function.Injective (Function.uncurry (witnessFullHashTranscript (h := h))) := by
  rintro ⟨prev₁, ⟨s₁, pk₁, ct₁⟩⟩ ⟨prev₂, ⟨s₂, pk₂, ct₂⟩⟩ heq
  obtain ⟨hrec, rfl⟩ := List.cons.inj heq
  obtain ⟨hs, hrest⟩ := Prod.mk.inj hrec
  obtain ⟨hpks, hcts⟩ := Prod.mk.inj hrest
  obtain rfl : s₁ = s₂ := LeafIndex.ext hs
  have hpkEq : pk₁ = pk₂ := funext fun k => funext fun hk =>
    congrFun (List.ofFn_inj.mp hpks) ⟨k, Nat.lt_succ_of_le hk⟩
  have heInj : Function.Injective (witnessEncodeEntry (h := h)) := by
    rintro ⟨p₁, c₁⟩ ⟨p₂, c₂⟩ he
    obtain ⟨hp, rfl⟩ := Prod.mk.inj he
    obtain ⟨hl, ho⟩ := Prod.mk.inj hp
    exact congrArg (EncryptedNodeSecret.mk · c₁) (NodePos.ext hl ho)
  have hctEq : ct₁ = ct₂ := funext fun k => funext fun hk =>
    List.map_injective_iff.mpr heInj (congrFun (List.ofFn_inj.mp hcts) ⟨k, hk⟩)
  subst hpkEq hctEq
  rfl

private def encWitnessCtx :
    (Bool × ℕ × WitnessTranscriptHash × WitnessTreeHash) ↪ List Bool :=
  let encTH : WitnessTreeHash ↪ List Bool := encList (encList (encSilentOption encBits))
  let encEntry : ((ℕ × ℕ) × List Bool × List Bool) ↪ List Bool :=
    (Function.Embedding.mk (fun ((l, o), (c1, c2)) => (l, o, c1, c2))
      (by rintro ⟨⟨l1, o1⟩, ⟨a1, b1⟩⟩ ⟨⟨l2, o2⟩, ⟨a2, b2⟩⟩ h
          obtain ⟨rfl, h1⟩ := Prod.mk.inj h
          obtain ⟨rfl, h2⟩ := Prod.mk.inj h1
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
          rfl)).trans (encProd encNat (encProd encNat (encProd encBits encBits)))
  let encTR : WitnessTranscriptHash ↪ List Bool :=
    encList (encProd encNat (encProd (encList encBits) (encList (encList encEntry))))
  encProd encBool (encProd encNat (encProd encTR encTH))

private def witnessRawEncCtx (ctx : GroupContext Bool WitnessTreeHash WitnessTranscriptHash) :
    List Bool :=
  encWitnessCtx (ctx.groupId, ctx.epoch, ctx.confirmedTranscriptHash, ctx.treeHash)

private def witnessEncCtx (bound : ℕ)
    (ctx : GroupContext Bool WitnessTreeHash WitnessTranscriptHash) : List Bool :=
  List.ofFn (BitString.ofList (2 * bound + 1) (BitString.padWord bound (witnessRawEncCtx ctx)))

private theorem injOn_witnessEncCtx (bound : ℕ) :
    Set.InjOn (witnessEncCtx bound) { ctx | (witnessRawEncCtx ctx).length ≤ bound } := by
  intro c₁ h₁ c₂ h₂ heq
  have htup := encWitnessCtx.injective
    (BitString.word_eq_of_paddedBits_eq h₁ h₂ (List.ofFn_inj.mp heq))
  obtain ⟨hg, h1⟩ := Prod.mk.inj htup
  obtain ⟨he, h2⟩ := Prod.mk.inj h1
  obtain ⟨htr, hth⟩ := Prod.mk.inj h2
  exact GroupContext.ext hg he hth htr

-- Positive `GroupContext`-to-`mls_groupContext_twoContextSep_step` bridge witness: two distinct
-- `GroupContext`s mapped through the 1-bit-labeled `wordMLSSchedule.extractEpoch` query
-- `true :: witnessEncCtx bound ctx` within `witnessEncCtx`'s injective length bound directly
-- instantiate `mls_groupContext_twoContextSep_step`.
private example {ctxKDF : List Bool → List Bool → List Bool}
    (hctxKDF : PseudorandomFunctionOver (fun _ => 2 * 64 + 2) id ctxKDF) :
    let c₁ : GroupContext Bool WitnessTreeHash WitnessTranscriptHash := ⟨false, 1, [], []⟩
    let c₂ : GroupContext Bool WitnessTreeHash WitnessTranscriptHash := ⟨true, 1, [], []⟩
    Game.Indistinguishable
      (fun A n => ProbComp.eval (mlsContextSepRealGame ctxKDF
        (fun _ => true :: witnessEncCtx 64 c₁) (fun _ => true :: witnessEncCtx 64 c₂) A n))
      (fun A n => ProbComp.eval (mlsContextSepIdealGame A n))
      MLSContextSepAdversary.IsPPT := by
  intro c₁ c₂
  have hne : true :: witnessEncCtx 64 c₁ ≠ true :: witnessEncCtx 64 c₂ := fun h => by
    have hc := injOn_witnessEncCtx 64 (by decide : (witnessRawEncCtx c₁).length ≤ 64)
      (by decide : (witnessRawEncCtx c₂).length ≤ 64) (List.cons.inj h).2
    exact Bool.false_ne_true (congrArg GroupContext.groupId hc)
  exact mls_groupContext_twoContextSep_step hctxKDF
    (ComputableInPolyTime.const _) (ComputableInPolyTime.const _)
    (fun _ => congrArg Nat.succ List.length_ofFn)
    (fun _ => congrArg Nat.succ List.length_ofFn) (fun _ => hne)

private def reconstructCommitTree {m n : ℕ}
    (S : TreeKEMScheme (List Bool) (List Bool) (List Bool × List Bool)
      { s : List Bool // s.length = n })
    (sender : LeafIndex m) (leafSecrets : LeafIndex m → { s : List Bool // s.length = n })
    (tr : MLSCommitTranscript) : PublicRatchetTree m (List Bool) :=
  ⟨fun p =>
    if p = directNode sender p.level p.level_le then
      ⟨some (tr.pathPublicKeys.getD p.level [])⟩
    else if hlt : p.level < m then
      if p = copathNode sender p.level hlt then
        ⟨some (tr.copathEntries.getD (m - 1 - p.level) ⟨[], [], []⟩).publicKey⟩
      else if h0 : p.level = 0 then
        ⟨some (S.deriveKeyPair (leafSecrets ⟨p.offset, by simpa [h0] using p.offset_lt⟩)).1⟩
      else PublicTreeNode.blank
    else if h0 : p.level = 0 then
      ⟨some (S.deriveKeyPair (leafSecrets ⟨p.offset, by simpa [h0] using p.offset_lt⟩)).1⟩
    else PublicTreeNode.blank⟩

private def reconstructCommitUpdatePath {m : ℕ} (sender : LeafIndex m) (tr : MLSCommitTranscript) :
    UpdatePath m (List Bool) (List Bool × List Bool) where
  sender := sender
  pathPublicKeys k _ := tr.pathPublicKeys.getD k []
  copathCiphertexts k hk :=
    let e := tr.copathEntries.getD (m - 1 - k) ⟨[], [], []⟩
    [⟨copathNode sender k hk, (e.kemCiphertext, e.maskedSecret)⟩]

private theorem extractLevelEntries_copath_spec {m n : ℕ}
    (S : TreeKEMScheme (List Bool) (List Bool) (List Bool × List Bool)
      { s : List Bool // s.length = n })
    {tree : PublicRatchetTree m (List Bool)} {sender : LeafIndex m}
    (hcop : ∀ k (hk : k < m), ∃ pk, (tree.node (copathNode sender k hk)).publicKey = some pk)
    (s0 : { s : List Bool // s.length = n }) :
    ∀ j (hj : j ≤ m) {cts},
      cts ∈ (ProbComp.eval (encryptCopathLevels S tree sender s0 j hj)).support →
      ∀ k (hk : k < j),
        let e := (extractLevelEntries tree sender j hj cts).getD (j - 1 - k) ⟨[], [], []⟩
        (tree.node (copathNode sender k (lt_of_lt_of_le hk hj))).publicKey = some e.publicKey ∧
        cts k hk = [⟨copathNode sender k (lt_of_lt_of_le hk hj),
          (e.kemCiphertext, e.maskedSecret)⟩]
  | 0, _, _, _, _, hk => nomatch hk
  | j + 1, hj, _, hcts, k, hk => by
    supp_cases hcts [encryptCopathLevels] with ⟨prev, hprev, lvlCts, hlvl, rfl⟩
    obtain ⟨pk, hpk⟩ := hcop j hj
    have hnb : (tree.node (copathNode sender j hj)).isBlank = false := by
      simp [PublicTreeNode.isBlank, hpk]
    rw [resolution_of_isBlank_false tree hnb, encryptToResolution, encryptToResolution, hpk] at hlvl
    supp_cases hlvl with ⟨ct, _, rfl⟩
    by_cases hkj : k < j
    · have hsub : j + 1 - 1 - k = j - 1 - k + 1 := by omega
      have htrim : (fun i (hi : i < j) => if hlt : i < j then prev i hlt else
          [⟨copathNode sender j hj, ct⟩]) = prev :=
        funext fun _ => funext fun hi => dite_eq_left hi
      simpa only [extractLevelEntries, hsub, List.getD_cons_succ, htrim, dite_eq_left hkj] using
        extractLevelEntries_copath_spec S hcop s0 j (Nat.le_of_lt hj) hprev k hkj
    · obtain rfl : k = j := by omega
      simp [extractLevelEntries, hpk]

private theorem reconstruct_commit_tree_and_upd {m n : ℕ}
    (S : TreeKEMScheme (List Bool) (List Bool) (List Bool × List Bool)
      { s : List Bool // s.length = n })
    (sender : LeafIndex m) (cs : (k : ℕ) → k < m → { s : List Bool // s.length = n })
    (leafSecrets : LeafIndex m → { s : List Bool // s.length = n })
    {base : PublicRatchetTree m (List Bool)} {priv : MemberPrivateState m (List Bool)}
    (hleaf : priv.leaf = sender)
    (hbase : ∀ p, p ≠ directNode sender p.level p.level_le →
      base.node p = (populatedCopathTree S sender cs leafSecrets).node p)
    (sec : { s : List Bool // s.length = n })
    {nextMem : MemberState m (List Bool) (List Bool)}
    {c : TreeCommit m (List Bool) (List Bool × List Bool) { s : List Bool // s.length = n }}
    (hc : some (nextMem, c) ∈ (ProbComp.eval (treeKEMCreateCommit S ⟨base, priv⟩ sec)).support) :
    let tr : MLSCommitTranscript :=
      ⟨extractPathPublicKeys c.updatePath, extractUpdatePathEntries base c.updatePath⟩
    nextMem.tree = reconstructCommitTree S sender leafSecrets tr ∧
    c.updatePath = reconstructCommitUpdatePath sender tr := by
  obtain ⟨_, _, cts, hcts, rfl, rfl⟩ := (mem_support_treeKEMCreateCommit_some_iff (S := S)).mp hc
  dsimp only at hcts ⊢
  rw [hleaf] at hcts ⊢
  set t0 := populatedCopathTree S sender cs leafSecrets
  set upd : UpdatePath m (List Bool) (List Bool × List Bool) :=
    ⟨sender, fun k _ => (S.deriveKeyPair (pathSecretAt S sec k)).1, cts⟩
  have hcopEq (k : ℕ) (hk : k < m) : base.node (copathNode sender k hk) =
      t0.node (copathNode sender k hk) :=
    hbase _ fun h => by
      have hoff := congrArg NodePos.offset h
      simp only [copathNode_offset, copathNode_level, directNode_offset, merkleSibling,
        ForMathlib.Nat.pairSwap] at hoff
      split_ifs at hoff <;> omega
  have hcop : ∀ k (hk : k < m),
      ∃ pk, (base.node (copathNode sender k hk)).publicKey = some pk := fun k hk =>
    ⟨(S.deriveKeyPair (cs k hk)).1, by rw [hcopEq k hk, populatedCopathTree_copathNode]⟩
  have hspec := extractLevelEntries_copath_spec S hcop sec m le_rfl hcts
  have hpkGet (k : ℕ) (hk : k ≤ m) :
      (extractPathPublicKeys upd).getD k [] = upd.pathPublicKeys k hk := by
    rw [extractPathPublicKeys, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      dite_eq_left (Nat.lt_succ_of_le hk)]
    rfl
  refine ⟨?_, ?_⟩
  · apply congrArg PublicRatchetTree.mk
    funext p
    rw [show upd.sender = sender from rfl]
    by_cases hdir : p = directNode sender p.level p.level_le
    · rw [ite_eq_left hdir, ite_eq_left hdir, hpkGet]
    · rw [ite_eq_right hdir, ite_eq_right hdir, hbase p hdir]
      by_cases hlt : p.level < m
      · rw [dite_eq_left hlt]
        by_cases hc' : p = copathNode sender p.level hlt
        · rw [ite_eq_left hc']
          have he := (hspec p.level hlt).1
          rw [hcopEq p.level hlt] at he
          change t0.node p = _
          rw [hc']
          rcases hnode : t0.node (copathNode sender p.level hlt) with ⟨pk0⟩
          rw [hnode] at he
          exact congrArg PublicTreeNode.mk (by simpa [extractUpdatePathEntries] using he)
        · simp [t0, populatedCopathTree, hlt, hc']
      · simp [t0, populatedCopathTree, hlt]
  · refine congrArg₂ (UpdatePath.mk sender) (funext fun k => funext fun hk => (hpkGet k hk).symm)
      (funext fun k => funext fun hk => (hspec k hk).2)

-- Closed positive witness for `eval_mlsCommitEpoch_word_eq` at heights `m = d + 2 ≥ 2`:
-- instantiates the two-`mlsCommitEpoch` bridge on `populatedCopathTree` with globally injective
-- `witnessFullHashTree`, globally injective chained `witnessFullHashTranscript`, and fixed-width
-- `witnessEncCtx bound`, and verifies at `m = 2, n = 1` that post-commit contexts separate
-- distinct non-copath `leafSecrets ⟨2, _⟩` keys.
private example (d bound n : ℕ) (gid : Bool) (epoch : ℕ)
    (th0 : WitnessTreeHash) (tr0 : WitnessTranscriptHash) (sender : LeafIndex (d + 2))
    (leafSecrets : LeafIndex (d + 2) → { s : List Bool // s.length = n })
    (app0 conf0 : { s : List Bool // s.length = n }) (A : MLSPCSAdversary) :
    let encaps (k : ℕ) (pk : List Bool) : ProbComp (List Bool × List Bool) :=
      pure (pk.take k, pk.take k)
    let decaps (k : ℕ) (_ _ : List Bool) : Option (List Bool) := some (List.replicate k false)
    let deriveKP (_ : ℕ) (s : List Bool) : List Bool × List Bool := (s, s)
    let ctxKDF (k q : List Bool) : List Bool := BitString.listXor k.length [k, q.take k.length]
    let ctxLen (_ : ℕ) : ℕ := 2 * bound + 1
    let S := wordTreeKEMScheme encaps decaps deriveKP (fun k _ => k) (fun _ _ _ => rfl) n
    let sched := wordMLSSchedule (witnessEncCtx bound) (fun k _ => k) ctxKDF (fun k _ => k)
      ctxLen (fun _ _ _ => rfl) (fun k _ _ => BitString.length_listXor k.length _)
      (fun _ _ _ => rfl) n (fun _ => List.length_ofFn)
    let senderPriv := applyAddNewPrivate S sender (leafSecrets sender)
    let oldCtxBits : ℕ → MLSCommitTranscript → List Bool := fun _ tr =>
      witnessEncCtx bound ⟨gid, epoch + 1,
        witnessFullHashTree (reconstructCommitTree S sender leafSecrets tr),
        witnessFullHashTranscript tr0 (reconstructCommitUpdatePath sender tr)⟩
    let ctxBits : ℕ → MLSPCSTranscript → List Bool := fun _ tr =>
      let trOld : MLSCommitTranscript := ⟨tr.oldPathPublicKeys, tr.oldCopathEntries⟩
      let trNew : MLSCommitTranscript := ⟨tr.newPathPublicKeys, tr.newCopathEntries⟩
      witnessEncCtx bound ⟨gid, epoch + 1 + 1,
        witnessFullHashTree (reconstructCommitTree S sender leafSecrets trNew),
        witnessFullHashTranscript
          (witnessFullHashTranscript tr0 (reconstructCommitUpdatePath sender trOld))
          (reconstructCommitUpdatePath sender trNew)⟩
    let S2 := wordTreeKEMScheme encaps decaps deriveKP (fun k _ => k) (fun _ _ _ => rfl) 1
    let cs2 : (k : ℕ) → k < 2 → { s : List Bool // s.length = 1 } := fun _ _ => ⟨[false], rfl⟩
    let leafsF : LeafIndex 2 → { s : List Bool // s.length = 1 } := fun _ => ⟨[false], rfl⟩
    let leafsT : LeafIndex 2 → { s : List Bool // s.length = 1 } :=
      fun ℓ => if ℓ = ⟨2, by decide⟩ then ⟨[true], rfl⟩ else ⟨[false], rfl⟩
    let upd2 : UpdatePath 2 (List Bool) (List Bool × List Bool) :=
      ⟨⟨0, by decide⟩, fun _ _ => [false],
        fun k hk => [⟨copathNode ⟨0, by decide⟩ k hk, ([false], [false])⟩]⟩
    let ctxF : GroupContext Bool WitnessTreeHash WitnessTranscriptHash :=
      ⟨true, 1, witnessFullHashTree (applyUpdatePathPublic
        (populatedCopathTree S2 ⟨0, by decide⟩ cs2 leafsF) upd2),
        witnessFullHashTranscript [] upd2⟩
    let ctxT : GroupContext Bool WitnessTreeHash WitnessTranscriptHash :=
      ⟨true, 1, witnessFullHashTree (applyUpdatePathPublic
        (populatedCopathTree S2 ⟨0, by decide⟩ cs2 leafsT) upd2),
        witnessFullHashTranscript [] upd2⟩
    let bound2 := max (witnessRawEncCtx ctxF).length (witnessRawEncCtx ctxT).length
    Function.Injective (witnessFullHashTree (h := d + 2)) ∧
    Function.Injective (Function.uncurry (witnessFullHashTranscript (h := d + 2))) ∧
    Set.InjOn (witnessEncCtx bound) { ctx | (witnessRawEncCtx ctx).length ≤ bound } ∧
    witnessEncCtx bound2 ctxF ≠ witnessEncCtx bound2 ctxT ∧
    ProbComp.eval (mlsTreeKEMPCSRealGame (d + 2) deriveKP encaps (fun k _ => k) (fun k _ => k)
        ctxKDF (fun k _ => k) oldCtxBits ctxBits A n) =
      ProbComp.eval (do
        let init0 ← BitString.sampleList n
        let oldLeaf ← BitString.sampleList n
        let freshLeaf ← BitString.sampleList n
        let copathSeeds ← sampleCopathSeeds n (d + 2)
        match ← mlsCommitEpoch S sched witnessFullHashTree witnessFullHashTranscript
          ⟨⟨populatedCopathTree S sender copathSeeds leafSecrets, senderPriv⟩,
            ⟨gid, epoch, th0, tr0⟩,
            ⟨List.ofFn (BitString.ofList n init0), List.length_ofFn⟩, app0, conf0⟩
          ⟨List.ofFn (BitString.ofList n oldLeaf), List.length_ofFn⟩ with
        | none => return false
        | some (st1, cOld, _) =>
          match ← mlsCommitEpoch S sched witnessFullHashTree witnessFullHashTranscript st1
            ⟨List.ofFn (BitString.ofList n freshLeaf), List.length_ofFn⟩ with
          | none => return false
          | some (nextSt, cNew, _) =>
            A n ⟨init0, st1.initSecret.val, oldLeaf, extractPathPublicKeys cOld.updatePath,
              extractUpdatePathEntries
                (populatedCopathTree S sender copathSeeds leafSecrets) cOld.updatePath,
              extractPathPublicKeys cNew.updatePath,
              extractUpdatePathEntries st1.memberState.tree cNew.updatePath,
              nextSt.currentConfirmationKey.val, nextSt.initSecret.val,
              nextSt.currentAppSecret.val⟩) := by
  intro encaps decaps deriveKP ctxKDF ctxLen S sched senderPriv oldCtxBits ctxBits S2 cs2 leafsF
    leafsT upd2 ctxF ctxT bound2
  refine ⟨injective_witnessFullHashTree (d + 2), injective_witnessFullHashTranscript (d + 2),
    injOn_witnessEncCtx bound, ?_, ?_⟩
  · intro heq
    have hctxEq := injOn_witnessEncCtx bound2 (Nat.le_max_left _ _) (Nat.le_max_right _ _) heq
    have htreeEq := injective_witnessFullHashTree 2 (congrArg GroupContext.treeHash hctxEq)
    have hleafEq := congrArg (fun t => t.node (leafPos ⟨2, by decide⟩)) htreeEq
    exact absurd hleafEq (by decide)
  · rw [eval_mlsCommitEpoch_word_eq encaps decaps deriveKP (fun k _ => k) (fun k _ => k)
      ctxKDF (fun k _ => k) ctxLen (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun k _ _ => BitString.length_listXor k.length _) (fun _ _ _ => rfl)
      witnessFullHashTree witnessFullHashTranscript (witnessEncCtx bound) oldCtxBits ctxBits gid
      epoch th0 tr0 sender n app0 conf0 (fun cs => populatedCopathTree S sender cs leafSecrets)
      senderPriv rfl rfl
      (fun cs => isBlank_populatedCopathTree_leafPos_eq_false S sender sender cs leafSecrets)
      (fun cs k hk => populatedCopathTree_copathNode S sender cs leafSecrets k hk)
      A (fun _ => List.length_ofFn)
      (fun cs oldSec _ _ hc1 => by
        obtain ⟨hTree, hUpd⟩ := reconstruct_commit_tree_and_upd S sender cs leafSecrets rfl
          (fun _ _ => rfl) oldSec hc1
        dsimp only [oldCtxBits, S] at hTree hUpd ⊢
        rw [← hTree, ← hUpd])
      (fun cs oldSec freshSec _ _ _ _ hc1 hc2 => by
        obtain ⟨hTree1, hUpd1⟩ := reconstruct_commit_tree_and_upd S sender cs leafSecrets rfl
          (fun _ _ => rfl) oldSec hc1
        obtain ⟨_, _, _, _, hmem1, hcOld⟩ :=
          (mem_support_treeKEMCreateCommit_some_iff (S := S)).mp hc1
        obtain ⟨hTree2, hUpd2⟩ := reconstruct_commit_tree_and_upd S sender cs leafSecrets
          (by rw [hmem1]; rfl)
          (fun p hp => by
            rw [hmem1]
            simp [applyUpdatePathPublic, senderPriv, applyAddNewPrivate, hp])
          freshSec hc2
        dsimp only [ctxBits, S] at hTree1 hUpd1 hTree2 hUpd2 ⊢
        rw [← hTree2, ← hUpd1, ← hUpd2])]
    refine congrArg ProbComp.eval ?_
    dsimp only [S, sched]
    refine congrArg (Bind.bind _) (funext fun _ => congrArg (Bind.bind _) (funext fun _ =>
      congrArg (Bind.bind _) (funext fun _ => congrArg (Bind.bind _) (funext fun _ =>
        congrArg (Bind.bind _) (funext fun opt1 => ?_)))))
    cases opt1 with
    | none => rfl
    | some p1 =>
      rcases p1 with ⟨_, _, _⟩
      refine congrArg (Bind.bind _) (funext fun opt2 => ?_)
      cases opt2 with
      | none => rfl
      | some p2 =>
        rcases p2 with ⟨_, _, _⟩
        rfl

-- Closed positive bridge witness for `eval_mlsSingleEpochFS_word_eq` at arbitrary height `m`:
-- instantiates the single-epoch `mlsCommitEpoch` forward-secrecy bridge on `populatedCopathTree`
-- paired with active sender `applyAddNewPrivate` (satisfying `MemberInvariant` via
-- `memberInvariant_populatedCopathTree_sender`), a correct `wordTreeKEMScheme`, globally injective
-- `witnessFullHashTree` and `witnessFullHashTranscript`, and fixed-width `witnessEncCtx bound`.
private example (m bound n : ℕ) (gid : Bool) (epoch : ℕ)
    (th0 : WitnessTreeHash) (tr0 : WitnessTranscriptHash) (sender : LeafIndex m)
    (leafSecrets : LeafIndex m → { s : List Bool // s.length = n })
    (app0 conf0 : { s : List Bool // s.length = n }) (A : MLSEpochFSAdversary) :
    let encaps (k : ℕ) (pk : List Bool) : ProbComp (List Bool × List Bool) :=
      pure (pk.take k, pk.take k)
    let decaps (_ : ℕ) (sk ct : List Bool) : Option (List Bool) :=
      if sk = ct then some ct else none
    let deriveKP (_ : ℕ) (s : List Bool) : List Bool × List Bool := (s, s)
    let ctxKDF (k q : List Bool) : List Bool := BitString.listXor k.length [k, q.take k.length]
    let ctxLen (_ : ℕ) : ℕ := 2 * bound + 1
    let S := wordTreeKEMScheme encaps decaps deriveKP (fun k _ => k) (fun _ _ _ => rfl) n
    let sched := wordMLSSchedule (witnessEncCtx bound) (fun k _ => k) ctxKDF (fun k _ => k)
      ctxLen (fun _ _ _ => rfl) (fun k _ _ => BitString.length_listXor k.length _)
      (fun _ _ _ => rfl) n (fun _ => List.length_ofFn)
    let senderPriv := applyAddNewPrivate S sender (leafSecrets sender)
    let ctxBits : ℕ → MLSCommitTranscript → List Bool := fun _ tr =>
      witnessEncCtx bound ⟨gid, epoch + 1,
        witnessFullHashTree (reconstructCommitTree S sender leafSecrets tr),
        witnessFullHashTranscript tr0 (reconstructCommitUpdatePath sender tr)⟩
    S.Correct ∧
    (∀ cs, MemberInvariant S (populatedCopathTree S sender cs leafSecrets) senderPriv) ∧
    ProbComp.eval (mlsEpochFSRealGame m deriveKP encaps (fun k _ => k) (fun k _ => k)
        ctxKDF (fun k _ => k) ctxBits A n) =
      ProbComp.eval (do
        let prevInit ← BitString.sampleList n
        let leafSec ← BitString.sampleList n
        let copathSeeds ← sampleCopathSeeds n m
        match ← mlsCommitEpoch S sched witnessFullHashTree witnessFullHashTranscript
          ⟨⟨populatedCopathTree S sender copathSeeds leafSecrets, senderPriv⟩,
            ⟨gid, epoch, th0, tr0⟩,
            ⟨List.ofFn (BitString.ofList n prevInit), List.length_ofFn⟩, app0, conf0⟩
          ⟨List.ofFn (BitString.ofList n leafSec), List.length_ofFn⟩ with
        | none => return false
        | some (nextSt, c, _) =>
          A n ⟨extractPathPublicKeys c.updatePath,
            extractUpdatePathEntries
              (populatedCopathTree S sender copathSeeds leafSecrets) c.updatePath,
            extractDirectSecretKeys nextSt.memberState.priv,
            extractCopathSecretKeys S m copathSeeds,
            nextSt.currentConfirmationKey.val, nextSt.initSecret.val,
            nextSt.currentAppSecret.val⟩) := by
  intro encaps decaps deriveKP ctxKDF ctxLen S sched senderPriv ctxBits
  refine ⟨wordTreeKEMScheme_correct (fun k _ => k) (fun _ _ _ => rfl) n fun s hs _ _ hm => ?_,
    fun cs => memberInvariant_populatedCopathTree_sender S sender cs leafSecrets, ?_⟩
  · simp only [encaps, deriveKP, List.take_of_length_le hs.le, ProbComp.eval_pure,
      PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    simp [decaps, deriveKP]
  · rw [eval_mlsSingleEpochFS_word_eq encaps decaps deriveKP (fun k _ => k) (fun k _ => k)
      ctxKDF (fun k _ => k) ctxLen (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun k _ _ => BitString.length_listXor k.length _) (fun _ _ _ => rfl)
      witnessFullHashTree witnessFullHashTranscript (witnessEncCtx bound) ctxBits gid
      epoch th0 tr0 sender n app0 conf0 (fun cs => populatedCopathTree S sender cs leafSecrets)
      senderPriv rfl rfl
      (fun cs => isBlank_populatedCopathTree_leafPos_eq_false S sender sender cs leafSecrets)
      (fun cs k hk => populatedCopathTree_copathNode S sender cs leafSecrets k hk)
      A (fun _ => List.length_ofFn)
      (fun cs sec _ _ hc => by
        obtain ⟨hTree, hUpd⟩ := reconstruct_commit_tree_and_upd S sender cs leafSecrets rfl
          (fun _ _ => rfl) sec hc
        dsimp only [ctxBits, S] at hTree hUpd ⊢
        rw [← hTree, ← hUpd])]
    refine congrArg ProbComp.eval ?_
    dsimp only [S, sched]
    refine congrArg (Bind.bind _) (funext fun _ => congrArg (Bind.bind _) (funext fun _ =>
      congrArg (Bind.bind _) (funext fun _ => congrArg (Bind.bind _) (funext fun opt => ?_))))
    cases opt with
    | none => rfl
    | some p => rcases p with ⟨_, _, _⟩; rfl

-- Negative witness 1 for bridged `mlsEpochFSRealGame` / `mlsEpochFSIdealGame`: when `extractKDF`
-- ignores `prevInitSecret` (`fun _ commitSec => commitSec`), a PPT adversary holding a passive
-- receiver's retained post-commit copath decryption key (`view.copathSecretKeys`) decrypts
-- `commitSecret` from the recorded `view.copathEntries` and recovers `applicationSecret` with
-- probability `1` for EVERY correct polytime KEM `(deriveKP, encaps, decaps)`.
private def brokenIgnoreInitExtractFSAttacker
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (treeKDF ctxKDF expandKDF : List Bool → List Bool → List Bool)
    (ctxBits : ℕ → MLSCommitTranscript → List Bool) : MLSEpochFSAdversary := fun n view =>
  let sk0 := view.copathSecretKeys.headD []
  let entry0 := view.copathEntries.headD ⟨[], [], []⟩
  let kemKey := (decaps n sk0 entry0.kemCiphertext).getD []
  let pathSec1 := BitString.listXor n [kemKey, entry0.maskedSecret]
  let commitSec := treeKDF pathSec1 [true, false]
  let ctx := ctxBits n ⟨view.pathPublicKeys, view.copathEntries⟩
  let joiner := ctxKDF commitSec (false :: ctx)
  let epochSec := ctxKDF joiner (true :: ctx)
  pure (expandKDF epochSec [false, false] == view.challengeAppSecret)

private theorem isPPT_brokenIgnoreInitExtractFSAttacker
    {decaps : ℕ → List Bool → List Bool → Option (List Bool)}
    {treeKDF ctxKDF expandKDF : List Bool → List Bool → List Bool}
    {ctxBits : ℕ → MLSCommitTranscript → List Bool}
    (hdecaps : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => decaps p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encBits encBits)) (encOption encBits))
    (htreeKDF : ComputableInPolyTime (fun p : List Bool × List Bool => treeKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hctxKDF : ComputableInPolyTime (fun p : List Bool × List Bool => ctxKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hexpandKDF : ComputableInPolyTime (fun p : List Bool × List Bool => expandKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hctxBits : ComputableInPolyTime (fun p : ℕ × MLSCommitTranscript => ctxBits p.1 p.2)
      (encProd encUnary encMLSCommitTranscript) encBits) :
    (brokenIgnoreInitExtractFSAttacker decaps treeKDF ctxKDF expandKDF ctxBits).IsPPT := by
  realize_ppt [MLSEpochFSAdversary.IsPPT, brokenIgnoreInitExtractFSAttacker]

private example
    {deriveKP : ℕ → List Bool → List Bool × List Bool}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {decaps : ℕ → List Bool → List Bool → Option (List Bool)}
    {treeKDF ctxKDF expandKDF : List Bool → List Bool → List Bool}
    {ctxLen : ℕ → ℕ} {ctxBits : ℕ → MLSCommitTranscript → List Bool}
    (hdecaps : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => decaps p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encBits encBits)) (encOption encBits))
    (hKEM : ∀ n s, s.length = n → ∀ kemKey ct,
      (kemKey, ct) ∈ (ProbComp.eval (encaps n (deriveKP n s).1)).support →
        decaps n (deriveKP n s).2 ct = some kemKey)
    (htreeKDF : ComputableInPolyTime (fun p : List Bool × List Bool => treeKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (htreeLen : ∀ k q, q.length = 2 → (treeKDF k q).length = k.length)
    (hctxKDF : ComputableInPolyTime (fun p : List Bool × List Bool => ctxKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hctxLen : ∀ k q, q.length = ctxLen k.length + 1 → (ctxKDF k q).length = k.length)
    (hexpandKDF : ComputableInPolyTime (fun p : List Bool × List Bool => expandKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hexpandLen : ∀ k q, q.length = 2 → (expandKDF k q).length = k.length)
    (hctxBitsPoly : ComputableInPolyTime (fun p : ℕ × MLSCommitTranscript => ctxBits p.1 p.2)
      (encProd encUnary encMLSCommitTranscript) encBits)
    (hctxBitsLen : ∀ n tr, (ctxBits n tr).length = ctxLen n) :
    ¬ Game.Indistinguishable
      (fun A n => ProbComp.eval (mlsEpochFSRealGame 1 deriveKP encaps treeKDF (fun _ c => c) ctxKDF
        expandKDF ctxBits A n))
      (fun A n => ProbComp.eval (mlsEpochFSIdealGame 1 deriveKP encaps treeKDF (fun _ c => c) ctxKDF
        expandKDF ctxBits A n))
      MLSEpochFSAdversary.IsPPT := by
  refine Game.not_indistinguishable_of_pure_true_uniformList
    (isPPT_brokenIgnoreInitExtractFSAttacker hdecaps htreeKDF hctxKDF hexpandKDF hctxBitsPoly)
    (fun n => ProbComp.eval (sampleMLSFSRunAux 1 deriveKP encaps treeKDF n))
    (fun n aux =>
      let sk0 := aux.copathSecretKeys.headD []
      let entry0 := aux.transcript.copathEntries.headD ⟨[], [], []⟩
      let kemKey := (decaps n sk0 entry0.kemCiphertext).getD []
      let pathSec1 := BitString.listXor n [kemKey, entry0.maskedSecret]
      let commitSec := treeKDF pathSec1 [true, false]
      let ctx := ctxBits n aux.transcript
      expandKDF (ctxKDF (ctxKDF commitSec (false :: ctx)) (true :: ctx)) [false, false])
    (fun n aux hsupp => ?_) (fun n => ?_) (fun n => ?_)
  · let sk0 := aux.copathSecretKeys.headD []
    let entry0 := aux.transcript.copathEntries.headD ⟨[], [], []⟩
    let kemKey := (decaps n sk0 entry0.kemCiphertext).getD []
    let pathSec1 := BitString.listXor n [kemKey, entry0.maskedSecret]
    let commitSec := treeKDF pathSec1 [true, false]
    have hc : commitSec.length = n :=
      (htreeLen pathSec1 [true, false] rfl).trans (BitString.length_listXor n _)
    let ctx := ctxBits n aux.transcript
    let j := ctxKDF commitSec (false :: ctx)
    have hj : j.length = n :=
      (hctxLen commitSec (false :: ctx) (by rw [List.length_cons, hctxBitsLen, hc])).trans hc
    let e := ctxKDF j (true :: ctx)
    have he : e.length = n :=
      (hctxLen j (true :: ctx) (by rw [List.length_cons, hctxBitsLen, hj])).trans hj
    exact (hexpandLen e [false, false] rfl).trans he
  · simp only [mlsEpochFSRealGame, sampleSingleEpochCopath, wordNodeKeyGen,
      brokenIgnoreInitExtractFSAttacker, List.headD_cons, wordPathSecret_succ, wordPathSecret_zero,
      pmf_norm, BitString.eval_sampleList, PMF.bind_const]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun l hl =>
      (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun s hs =>
        (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun ⟨k, ct⟩ hkc => by
          have hsLen : (treeKDF s [false, true]).length = n := by
            simpa [BitString.length_of_mem_support_uniformList hs] using
              htreeLen s [false, true] rfl
          have hlLen : (treeKDF l [false, false]).length = n := by
            simpa [BitString.length_of_mem_support_uniformList hl] using
              htreeLen l [false, false] rfl
          rw [hKEM n (treeKDF s [false, true]) hsLen k ct hkc, Option.getD_some,
            BitString.listXor_pair_self_left_of_length _ hlLen, beq_self_eq_true]).trans
          (PMF.bind_const _ _)).trans (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
  · simp only [mlsEpochFSIdealGame, sampleMLSFSRunAux, brokenIgnoreInitExtractFSAttacker, pmf_norm,
      BitString.eval_sampleList, PMF.bind_const]

-- Negative witness 2 for `mlsEpochFSRealGame` / `mlsEpochFSIdealGame`: unseparated `expandKDF`.
private def brokenMLSEpochFSAttacker : MLSEpochFSAdversary := fun _ view =>
  pure (view.confirmationKey == view.challengeAppSecret)

private theorem isPPT_brokenMLSEpochFSAttacker : brokenMLSEpochFSAttacker.IsPPT := by
  realize_ppt [MLSEpochFSAdversary.IsPPT, brokenMLSEpochFSAttacker]

private example :
    ¬ Game.Indistinguishable
      (fun A n => ProbComp.eval (mlsEpochFSRealGame 0 (fun _ _ => ([], [])) brokenStaticEncaps
        (fun s _ => s) (fun p _ => p) (fun j _ => j) (fun s _ => s) (fun _ _ => []) A n))
      (fun A n => ProbComp.eval (mlsEpochFSIdealGame 0 (fun _ _ => ([], [])) brokenStaticEncaps
        (fun s _ => s) (fun p _ => p) (fun j _ => j) (fun s _ => s) (fun _ _ => []) A n))
      MLSEpochFSAdversary.IsPPT := by
  refine Game.not_indistinguishable_of_pure_true_uniformList isPPT_brokenMLSEpochFSAttacker
    BitString.uniformList (fun _ => id)
    (fun _ _ hx => BitString.length_of_mem_support_uniformList hx) (fun n => ?_) (fun n => ?_)
  · simp only [mlsEpochFSRealGame, sampleSingleEpochCopath, brokenMLSEpochFSAttacker,
      beq_self_eq_true, pmf_norm, PMF.bind_const]
  · simp only [mlsEpochFSIdealGame, sampleSingleEpochCopath, brokenMLSEpochFSAttacker, id_eq,
      pmf_norm, BitString.eval_sampleList, PMF.bind_const]

-- Negative witness: when `extractKDF` ignores `commitSecret` (`fun prev _ => prev`),
-- compromised `prevInitSecret` predicts `joinerSecret`, `epochSecret`, and `applicationSecret`
-- with probability `1` even under `idealWordEncaps`.
private def brokenIgnoreCommitExtractAttacker
    (ctxKDF expandKDF : List Bool → List Bool → List Bool)
    (ctxBits : ℕ → MLSPCSTranscript → List Bool) : MLSPCSAdversary := fun n view =>
  let ctx := ctxBits n ⟨view.oldPathPublicKeys, view.oldCopathEntries,
    view.newPathPublicKeys, view.newCopathEntries⟩
  let joiner := ctxKDF view.prevInitSecret (false :: ctx)
  let epochSec := ctxKDF joiner (true :: ctx)
  pure (expandKDF epochSec [false, false] == view.challengeAppSecret)

private theorem isPPT_brokenIgnoreCommitExtractAttacker
    {ctxKDF expandKDF : List Bool → List Bool → List Bool}
    {ctxBits : ℕ → MLSPCSTranscript → List Bool}
    (hctxKDF : ComputableInPolyTime (fun p : List Bool × List Bool => ctxKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hexpandKDF : ComputableInPolyTime (fun p : List Bool × List Bool => expandKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hctxBits : ComputableInPolyTime (fun p : ℕ × MLSPCSTranscript => ctxBits p.1 p.2)
      (encProd encUnary encMLSPCSTranscript) encBits) :
    (brokenIgnoreCommitExtractAttacker ctxKDF expandKDF ctxBits).IsPPT := by
  realize_ppt [MLSPCSAdversary.IsPPT, brokenIgnoreCommitExtractAttacker]

private example (m : ℕ)
    (deriveKP : ℕ → List Bool → List Bool × List Bool)
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (treeKDF : List Bool → List Bool → List Bool)
    {ctxKDF expandKDF : List Bool → List Bool → List Bool}
    {ctxLen : ℕ → ℕ}
    {oldCtxBits : ℕ → MLSCommitTranscript → List Bool}
    {ctxBits : ℕ → MLSPCSTranscript → List Bool}
    (htreeLen : ∀ k q, q.length = 2 → (treeKDF k q).length = k.length)
    (hctxKDF : ComputableInPolyTime (fun p : List Bool × List Bool => ctxKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hctxLen : ∀ k q, q.length = ctxLen k.length + 1 → (ctxKDF k q).length = k.length)
    (hexpandKDF : ComputableInPolyTime (fun p : List Bool × List Bool => expandKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hexpandLen : ∀ k q, q.length = 2 → (expandKDF k q).length = k.length)
    (holdCtxBitsLen : ∀ n tr, (oldCtxBits n tr).length = ctxLen n)
    (hctxBitsPoly : ComputableInPolyTime (fun p : ℕ × MLSPCSTranscript => ctxBits p.1 p.2)
      (encProd encUnary encMLSPCSTranscript) encBits)
    (hctxBitsLen : ∀ n tr, (ctxBits n tr).length = ctxLen n) :
    ¬ Game.Indistinguishable
      (fun A n => ProbComp.eval (mlsTreeKEMPCSRealGame m deriveKP encaps treeKDF
        (fun prev _ => prev) ctxKDF expandKDF oldCtxBits ctxBits A n))
      (fun A n => ProbComp.eval (mlsTreeKEMPCSIdealGame m deriveKP encaps treeKDF
        (fun prev _ => prev) ctxKDF expandKDF oldCtxBits ctxBits A n))
      MLSPCSAdversary.IsPPT := by
  refine Game.not_indistinguishable_of_pure_true_uniformList
    (isPPT_brokenIgnoreCommitExtractAttacker hctxKDF hexpandKDF hctxBitsPoly)
    (fun n => ProbComp.eval
      (sampleMLSRunAux m deriveKP encaps treeKDF (fun prev _ => prev) ctxKDF expandKDF oldCtxBits
        n))
    (fun n aux =>
      let ctx := ctxBits n aux.transcript
      expandKDF (ctxKDF (ctxKDF aux.prevInit (false :: ctx)) (true :: ctx)) [false, false])
    (fun n aux hsupp => ?_) (fun n => ?_) (fun n => ?_)
  · have hpLen := length_sampleMLSRunAux_prevInit m htreeLen (fun _ _ _ => rfl) hctxLen hexpandLen
      holdCtxBitsLen n hsupp
    let ctx := ctxBits n aux.transcript
    let j := ctxKDF aux.prevInit (false :: ctx)
    have hj : j.length = n := by
      simpa [j, hpLen] using hctxLen aux.prevInit (false :: ctx) (by simp [hpLen, ctx, hctxBitsLen])
    let e := ctxKDF j (true :: ctx)
    have he : e.length = n := by
      simpa [e, hj] using hctxLen j (true :: ctx) (by simp [hj, ctx, hctxBitsLen])
    simpa [j, e, he] using hexpandLen e [false, false] rfl
  · simp only [mlsTreeKEMPCSRealGame, brokenIgnoreCommitExtractAttacker, beq_self_eq_true,
      pmf_norm, PMF.bind_const]
  · simp only [mlsTreeKEMPCSIdealGame, brokenIgnoreCommitExtractAttacker, sampleMLSRunAux,
      pmf_norm, BitString.eval_sampleList]

private def brokenMLSPCSStaticKEMAttacker
    (treeKDF extractKDF ctxKDF expandKDF : List Bool → List Bool → List Bool)
    (ctxBits : ℕ → MLSPCSTranscript → List Bool) : MLSPCSAdversary := fun n view =>
  let entry := view.newCopathEntries.headD ⟨[], [], []⟩
  let pathSec1 := BitString.listXor n [List.replicate n false, entry.maskedSecret]
  let ctx := ctxBits n ⟨view.oldPathPublicKeys, view.oldCopathEntries,
    view.newPathPublicKeys, view.newCopathEntries⟩
  let joiner := ctxKDF (extractKDF view.prevInitSecret (treeKDF pathSec1 [true, false]))
    (false :: ctx)
  let epochSec := ctxKDF joiner (true :: ctx)
  pure (expandKDF epochSec [false, false] == view.challengeAppSecret)

private theorem isPPT_brokenMLSPCSStaticKEMAttacker
    {treeKDF extractKDF ctxKDF expandKDF : List Bool → List Bool → List Bool}
    {ctxBits : ℕ → MLSPCSTranscript → List Bool}
    (htreeKDF : ComputableInPolyTime (fun p : List Bool × List Bool => treeKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hextractKDF : ComputableInPolyTime (fun p : List Bool × List Bool => extractKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hctxKDF : ComputableInPolyTime (fun p : List Bool × List Bool => ctxKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hexpandKDF : ComputableInPolyTime (fun p : List Bool × List Bool => expandKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hctxBits : ComputableInPolyTime (fun p : ℕ × MLSPCSTranscript => ctxBits p.1 p.2)
      (encProd encUnary encMLSPCSTranscript) encBits) :
    (brokenMLSPCSStaticKEMAttacker treeKDF extractKDF ctxKDF expandKDF ctxBits).IsPPT := by
  realize_ppt [MLSPCSAdversary.IsPPT, brokenMLSPCSStaticKEMAttacker]

-- Negative witness for `mlsTreeKEMPCSRealGame 1` / `mlsTreeKEMPCSIdealGame 1` under static copath
-- KEM keys (`deriveKP := fun _ _ => ([], [])`, `brokenStaticEncaps`).
private example
    {treeKDF extractKDF ctxKDF expandKDF : List Bool → List Bool → List Bool}
    {ctxLen : ℕ → ℕ}
    {oldCtxBits : ℕ → MLSCommitTranscript → List Bool}
    {ctxBits : ℕ → MLSPCSTranscript → List Bool}
    (htreeKDF : ComputableInPolyTime (fun p : List Bool × List Bool => treeKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (htreeLen : ∀ k q, q.length = 2 → (treeKDF k q).length = k.length)
    (hextractKDF : ComputableInPolyTime (fun p : List Bool × List Bool => extractKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hextractLen : ∀ k q, q.length = k.length → (extractKDF k q).length = k.length)
    (hctxKDF : ComputableInPolyTime (fun p : List Bool × List Bool => ctxKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hctxLen : ∀ k q, q.length = ctxLen k.length + 1 → (ctxKDF k q).length = k.length)
    (hexpandKDF : ComputableInPolyTime (fun p : List Bool × List Bool => expandKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hexpandLen : ∀ k q, q.length = 2 → (expandKDF k q).length = k.length)
    (holdCtxBitsLen : ∀ n tr, (oldCtxBits n tr).length = ctxLen n)
    (hctxBitsPoly : ComputableInPolyTime (fun p : ℕ × MLSPCSTranscript => ctxBits p.1 p.2)
      (encProd encUnary encMLSPCSTranscript) encBits)
    (hctxBitsLen : ∀ n tr, (ctxBits n tr).length = ctxLen n) :
    ¬ Game.Indistinguishable
      (fun A n => ProbComp.eval (mlsTreeKEMPCSRealGame 1 (fun _ _ => ([], [])) brokenStaticEncaps
        treeKDF extractKDF ctxKDF expandKDF oldCtxBits ctxBits A n))
      (fun A n => ProbComp.eval (mlsTreeKEMPCSIdealGame 1 (fun _ _ => ([], [])) brokenStaticEncaps
        treeKDF extractKDF ctxKDF expandKDF oldCtxBits ctxBits A n))
      MLSPCSAdversary.IsPPT := by
  let sampleAux (n : ℕ) :=
    ProbComp.eval (sampleMLSRunAux 1 (fun _ _ => ([], [])) brokenStaticEncaps treeKDF extractKDF
      ctxKDF expandKDF oldCtxBits n)
  refine Game.not_indistinguishable_of_pure_true_uniformList
    (isPPT_brokenMLSPCSStaticKEMAttacker htreeKDF hextractKDF hctxKDF hexpandKDF hctxBitsPoly)
    sampleAux
    (fun n aux =>
      let entry := aux.transcript.newCopathEntries.headD ⟨[], [], []⟩
      let pathSec1 := BitString.listXor n [List.replicate n false, entry.maskedSecret]
      let ctx := ctxBits n aux.transcript
      let prk := extractKDF aux.prevInit (treeKDF pathSec1 [true, false])
      expandKDF (ctxKDF (ctxKDF prk (false :: ctx)) (true :: ctx)) [false, false])
    (fun n aux haux => ?_) (fun n => ?_) (fun n => ?_)
  · have hpLen := length_sampleMLSRunAux_prevInit 1 htreeLen hextractLen hctxLen hexpandLen
      holdCtxBitsLen n haux
    let entry := aux.transcript.newCopathEntries.headD ⟨[], [], []⟩
    let pathSec1 := BitString.listXor n [List.replicate n false, entry.maskedSecret]
    let commitSec := treeKDF pathSec1 [true, false]
    have hcLen : commitSec.length = n :=
      (htreeLen pathSec1 [true, false] rfl).trans (BitString.length_listXor n _)
    let prk := extractKDF aux.prevInit commitSec
    have hprk : prk.length = n :=
      (hextractLen aux.prevInit commitSec (hcLen.trans hpLen.symm)).trans hpLen
    let ctx := ctxBits n aux.transcript
    let j := ctxKDF prk (false :: ctx)
    have hj : j.length = n :=
      (hctxLen prk (false :: ctx) (by rw [List.length_cons, hctxBitsLen, hprk])).trans hprk
    let e := ctxKDF j (true :: ctx)
    have he : e.length = n :=
      (hctxLen j (true :: ctx) (by rw [List.length_cons, hctxBitsLen, hj])).trans hj
    exact (hexpandLen e [false, false] rfl).trans he
  · simp only [mlsTreeKEMPCSRealGame, sampleCopathHealingPair, wordNodeKeyGen,
      brokenStaticEncaps, brokenMLSPCSStaticKEMAttacker, Nat.not_lt_zero, ↓reduceIte,
      List.headD_cons, wordPathSecret_succ, wordPathSecret_zero, pmf_norm,
      BitString.eval_sampleList, PMF.bind_const]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun _ _ =>
      (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun _ _ =>
        (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun f hf => by
          have h1 : (treeKDF f [false, false]).length = n := by
            simpa [BitString.length_of_mem_support_uniformList hf] using
              htreeLen f [false, false] rfl
          rw [BitString.listXor_pair_self_left_of_length _ h1, beq_self_eq_true]).trans
          (PMF.bind_const _ _)).trans (PMF.bind_const _ _)).trans (PMF.bind_const _ _)
  · simp only [mlsTreeKEMPCSIdealGame, sampleAux, sampleMLSRunAux, brokenMLSPCSStaticKEMAttacker,
      pmf_norm, BitString.eval_sampleList]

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

-- Attacker non-constancy check for `brokenNoContextAttacker` on `mlsContextSepRealGame`.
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
