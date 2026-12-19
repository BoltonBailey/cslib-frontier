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
import CslibFrontier.Probability.BitString.List.Xor
import CslibFrontier.Probability.BitString.UniformSplit
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# IETF MLS Epoch Key Schedule and Group Session

Formalization of the IETF Messaging Layer Security (MLS) epoch key schedule and group session
execution after [RFC9420], connecting `TreeKEM` commit secrets, previous `init_secret`, and
`GroupContext` into `joiner_secret`, `epoch_secret`, `application_secret`, `confirmation_key`, and
next `init_secret`.

Scope: session agreement (`mlsCommitEpoch_group_agreement`) and algebraic context binding
(`mls_groupContext_binding_of_injective`) are proved on typed records (`GroupContext`,
`EpochSecrets`, `MLSSchedule`, `MLSGroupState`). The word-level `wordMLSSchedule` instantiates
`MLSSchedule` on `n`-bit secrets so `mlsCommitEpoch_group_agreement` applies directly to
`(wordTreeKEMScheme, wordMLSSchedule)` and `eval_mlsCommitEpoch_word_eq` bridges two-epoch
execution on a height-`m` populated-copath ratchet tree to `mlsTreeKEMPCSRealGame`. Computational
epoch Forward Secrecy (`mls_epoch_forwardSecret`), end-to-end height-`m` iterated-path-secret
TreeKEM + MLS PCS healing (`mls_treeKEM_pcsHealing_secure`), and group-context domain separation
(`mls_groupContext_domainSeparation`) are proved against uniform strict PPT adversaries under
passive epoch-boundary compromise and honest healing commits. PSK injection, external commits,
confirmation-tag MAC verification, fresh direct-path public keys, and Welcome messages of [RFC9420]
are out of scope.

## Main definitions

* `Cslib.Crypto.Protocols.Messaging.MLS.GroupContext`,
  `Cslib.Crypto.Protocols.Messaging.MLS.EpochSecrets`,
  `Cslib.Crypto.Protocols.Messaging.MLS.MLSSchedule`,
  `Cslib.Crypto.Protocols.Messaging.MLS.MLSSchedule.deriveEpoch`,
  `Cslib.Crypto.Protocols.Messaging.MLS.MLSGroupState`,
  `Cslib.Crypto.Protocols.Messaging.MLS.mlsCommitEpoch`,
  `Cslib.Crypto.Protocols.Messaging.MLS.mlsProcessCommit`: typed MLS key schedule and group
  session transitions.
* `Cslib.Crypto.Protocols.Messaging.MLS.wordMLSSchedule`: word-level `MLSSchedule` instance
  matching the computational MLS games.
* `Cslib.Crypto.Protocols.Messaging.MLS.MLSEpochFSView`,
  `Cslib.Crypto.Protocols.Messaging.MLS.MLSEpochFSAdversary`,
  `Cslib.Crypto.Protocols.Messaging.MLS.mlsEpochFSRealGame`,
  `Cslib.Crypto.Protocols.Messaging.MLS.mlsEpochFSIdealGame`: structured MLS epoch Forward Secrecy
  view, typed adversary class, and games.
* `Cslib.Crypto.Protocols.Messaging.MLS.MLSPCSView`,
  `Cslib.Crypto.Protocols.Messaging.MLS.MLSPCSAdversary`,
  `Cslib.Crypto.Protocols.Messaging.MLS.mlsTreeKEMPCSRealGame`,
  `Cslib.Crypto.Protocols.Messaging.MLS.mlsTreeKEMPCSIdealGame`,
  `Cslib.Crypto.Protocols.Messaging.MLS.mlsToTreeKEMDistinguisher`,
  `Cslib.Crypto.Protocols.Messaging.MLS.mlsPostTreeKEMToFSDistinguisher`: structured end-to-end
  TreeKEM + MLS PCS view, typed adversary class, games, and PPT reductions.
* `Cslib.Crypto.Protocols.Messaging.MLS.MLSContextSepView`,
  `Cslib.Crypto.Protocols.Messaging.MLS.MLSContextSepAdversary`,
  `Cslib.Crypto.Protocols.Messaging.MLS.mlsContextSepRealGame`,
  `Cslib.Crypto.Protocols.Messaging.MLS.mlsContextSepIdealGame`: structured group-context domain
  separation view, typed adversary class, and games.

## Main results

* `Cslib.Crypto.Protocols.Messaging.MLS.mlsCommitEpoch_group_agreement`,
  `Cslib.Crypto.Protocols.Messaging.MLS.mls_groupContext_binding_of_injective`: multi-member
  session agreement and algebraic group-context binding.
* `Cslib.Crypto.Protocols.Messaging.MLS.eval_mlsCommitEpoch_word_eq`: distributional bridge
  connecting two-epoch `wordTreeKEMScheme` + `wordMLSSchedule` commits to `mlsTreeKEMPCSRealGame`.
* `Cslib.Crypto.Protocols.Messaging.MLS.mls_epoch_forwardSecret`: computational MLS epoch Forward
  Secrecy under `PseudorandomFunctionOver`.
* `Cslib.Crypto.Protocols.Messaging.MLS.isPPT_mlsToTreeKEMDistinguisher`,
  `Cslib.Crypto.Protocols.Messaging.MLS.isPPT_mlsPostTreeKEMToFSDistinguisher`,
  `Cslib.Crypto.Protocols.Messaging.MLS.mls_treeKEM_pcsHealing_secure`: certified PPT reductions
  and end-to-end height-`m` iterated-path-secret TreeKEM + MLS PCS healing.
* `Cslib.Crypto.Protocols.Messaging.MLS.mls_groupContext_domainSeparation`: computational
  group-context domain separation under `PseudorandomFunctionOver`.

## References

* [R. Barnes, B. Beurdouche, R. Robert, J. Millican, E. Omara, K. Cohn-Gordon, *The Messaging
  Layer Security (MLS) Protocol*][RFC9420], RFC 9420, July 2023.
-/

public section

namespace Cslib.Crypto.Protocols.Messaging.MLS

open Cslib.Crypto Cslib.Crypto.Encryption Cslib.Crypto.Protocols.Messaging
open Cslib.Crypto.Protocols.Messaging.TreeKEM Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### MLS Group Context, Key Schedule, and Session State -/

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
def deriveEpoch (sched : MLSSchedule Key Context) (prevInitSecret commitSecret : Key)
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

/-- Persistent MLS group state held across epoch boundaries (after [RFC9420]): stores the ratchet
tree, `GroupContext`, carried `init_secret`, and derived epoch keys while erasing `joiner_secret`
and `epoch_secret`. -/
structure MLSGroupState (h : ℕ) (PK SK Secret GroupId TreeHash TranscriptHash : Type) where
  /-- Current TreeKEM ratchet tree. -/
  tree : RatchetTree h PK SK Secret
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

/-- Execute an MLS commit epoch: run `treeKEMCreateCommit`, advance `GroupContext.epoch`, evaluate
`sched.deriveEpoch`, and erase intermediate `joinerSecret` and `epochSecret` in the new state. -/
def mlsCommitEpoch (S : TreeKEMScheme PK SK CT Secret)
    (sched : MLSSchedule Secret (GroupContext GroupId TreeHash TranscriptHash))
    (st : MLSGroupState h PK SK Secret GroupId TreeHash TranscriptHash)
    (sender : LeafIndex h) (s0 : Secret) (nextTreeHash : TreeHash)
    (nextTranscriptHash : TranscriptHash) :
    ProbComp (MLSGroupState h PK SK Secret GroupId TreeHash TranscriptHash ×
      TreeCommit h PK CT Secret × GroupContext GroupId TreeHash TranscriptHash) := do
  let (newTree, commit) ← treeKEMCreateCommit S st.tree sender s0
  let nextCtx : GroupContext GroupId TreeHash TranscriptHash :=
    ⟨st.context.groupId, st.context.epoch + 1, nextTreeHash, nextTranscriptHash⟩
  let sec := sched.deriveEpoch st.initSecret commit.commitSecret nextCtx
  let nextSt : MLSGroupState h PK SK Secret GroupId TreeHash TranscriptHash :=
    ⟨newTree, nextCtx, sec.nextInitSecret, sec.applicationSecret, sec.confirmationKey⟩
  return (nextSt, commit, nextCtx)

/-- Process an incoming MLS commit as active member `member`, recovering `commitSecret` via
`treeKEMProcessCommit` and evaluating `sched.deriveEpoch` under `nextCtx`. -/
def mlsProcessCommit (S : TreeKEMScheme PK SK CT Secret)
    (sched : MLSSchedule Secret (GroupContext GroupId TreeHash TranscriptHash))
    (st : MLSGroupState h PK SK Secret GroupId TreeHash TranscriptHash)
    (member : LeafIndex h) (upd : UpdatePath h PK CT)
    (nextCtx : GroupContext GroupId TreeHash TranscriptHash) :
    Option (EpochSecrets Secret) :=
  (treeKEMProcessCommit S st.tree member upd).map fun commitSec =>
    sched.deriveEpoch st.initSecret commitSec nextCtx

/-- **End-to-End MLS Group Session Agreement**: if `S` is a correct `TreeKEMScheme` and `st.tree`
satisfies `TreeInvariant S`, then every active non-sender member processing a commit produced by
`mlsCommitEpoch` derives the exact same `applicationSecret`, `confirmationKey`, and
`nextInitSecret` as the committing member, and the updated tree preserves `TreeInvariant S`. -/
theorem mlsCommitEpoch_group_agreement {S : TreeKEMScheme PK SK CT Secret}
    {sched : MLSSchedule Secret (GroupContext GroupId TreeHash TranscriptHash)}
    {st : MLSGroupState h PK SK Secret GroupId TreeHash TranscriptHash}
    (hS : S.Correct) (hinv : TreeInvariant S st.tree)
    (sender member : LeafIndex h) (hne : sender ≠ member)
    (hact : (st.tree.node (leafPos member)).isBlank = false)
    (s0 : Secret) (nextTreeHash : TreeHash) (nextTranscriptHash : TranscriptHash)
    {nextSt : MLSGroupState h PK SK Secret GroupId TreeHash TranscriptHash}
    {commit : TreeCommit h PK CT Secret}
    {nextCtx : GroupContext GroupId TreeHash TranscriptHash}
    (hcomm : (nextSt, commit, nextCtx) ∈ (ProbComp.eval
      (mlsCommitEpoch S sched st sender s0 nextTreeHash nextTranscriptHash)).support) :
    (∃ sec, mlsProcessCommit S sched st member commit.updatePath nextCtx = some sec ∧
      sec.applicationSecret = nextSt.currentAppSecret ∧
      sec.confirmationKey = nextSt.currentConfirmationKey ∧
      sec.nextInitSecret = nextSt.initSecret) ∧
    nextSt.context.epoch = st.context.epoch + 1 ∧
    TreeInvariant S nextSt.tree := by
  supp_cases hcomm [mlsCommitEpoch] with ⟨⟨newTree, comm⟩, htk, rfl, rfl, rfl⟩
  obtain ⟨hproc, hinvNext⟩ := treeKEM_group_key_agreement hS hinv sender member hne hact s0 htk
  refine ⟨⟨sched.deriveEpoch st.initSecret commit.commitSecret _, ?_, rfl, rfl, rfl⟩, rfl, hinvNext⟩
  simp only [mlsProcessCommit, hproc, Option.map_some]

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
`GroupContext`s, matching `mlsEpochFSRealGame`, `mlsTreeKEMPCSRealGame`, and
`mlsContextSepRealGame`. -/
def wordMLSSchedule {GroupId TreeHash TranscriptHash : Type}
    (encCtx : GroupContext GroupId TreeHash TranscriptHash → List Bool)
    (ctxKDF expandKDF : List Bool → List Bool → List Bool)
    (ctxLen : ℕ → ℕ)
    (hctxLen : ∀ k q, q.length = ctxLen k.length → (ctxKDF k q).length = k.length)
    (hexpandLen : ∀ k q, q.length = 2 → (expandKDF k q).length = k.length)
    (n : ℕ) (hctxEnc : ∀ ctx, (encCtx ctx).length = ctxLen n) :
    MLSSchedule { s : List Bool // s.length = n }
      (GroupContext GroupId TreeHash TranscriptHash) where
  extractJoiner prevInit commitSec :=
    ⟨BitString.listXor n [prevInit.val, commitSec.val], BitString.length_listXor n _⟩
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

private def pairCtxTags {ctxLen : ℕ} (ctx₁ ctx₂ : List Bool)
    (h1 : ctx₁.length = ctxLen) (h2 : ctx₂.length = ctxLen) (hne : ctx₁ ≠ ctx₂) :
    Fin 2 ↪ BitString ctxLen where
  toFun
    | ⟨0, _⟩ => BitString.ofList ctxLen ctx₁
    | ⟨1, _⟩ => BitString.ofList ctxLen ctx₂
  inj' := by
    intro a b h
    have hneBit : BitString.ofList ctxLen ctx₁ ≠ BitString.ofList ctxLen ctx₂ := fun heq =>
      hne (by rw [← BitString.ofFn_ofList h1, ← BitString.ofFn_ofList h2, heq])
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd h hneBit
    · exact absurd h.symm hneBit
    · rfl

private theorem pairCtxTags_zero {ctxLen : ℕ} (ctx₁ ctx₂ : List Bool)
    (h1 : ctx₁.length = ctxLen) (h2 : ctx₂.length = ctxLen) (hne : ctx₁ ≠ ctx₂) :
    pairCtxTags ctx₁ ctx₂ h1 h2 hne 0 = BitString.ofList ctxLen ctx₁ := rfl

private theorem pairCtxTags_one {ctxLen : ℕ} (ctx₁ ctx₂ : List Bool)
    (h1 : ctx₁.length = ctxLen) (h2 : ctx₂.length = ctxLen) (hne : ctx₁ ≠ ctx₂) :
    pairCtxTags ctx₁ ctx₂ h1 h2 hne (Fin.succ 0) = BitString.ofList ctxLen ctx₂ := rfl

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

/-- **MLS Epoch Forward Secrecy**: under `PseudorandomFunctionOver (fun _ => 2) id expandKDF`,
erasing `epoch_secret` after expanding `(application_secret, confirmation_key, next_init_secret)`
ensures that compromising `(confirmation_key, next_init_secret)` yields negligible advantage on
`application_secret` against every uniform strict PPT `MLSEpochFSAdversary`. -/
theorem mls_epoch_forwardSecret {expandKDF : List Bool → List Bool → List Bool}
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

/-! ### End-to-End Height-`m` TreeKEM + MLS Epoch PCS Healing -/

/-- End-to-end height-`m` TreeKEM + MLS PCS real game: compromises epoch `t`'s `prevInitSecret`,
`leakedOldLeaf`, and epoch-`t` copath ciphertexts, executes an uncorrupted healing commit
encrypting the iterated path-secret chain `wordPathSecret treeKDF freshLeaf (k + 1)` under the
persistent copath KEM public keys, advances the MLS epoch key schedule bound to `ctxBits n`,
leaks `(confirmationKey, nextInitSecret)`, and challenges epoch `(t + 1)`'s real
`applicationSecret`. -/
noncomputable def mlsTreeKEMPCSRealGame (m : ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (treeKDF ctxKDF expandKDF : List Bool → List Bool → List Bool)
    (ctxBits : ℕ → List Bool) (A : MLSPCSAdversary) (n : ℕ) : ProbComp Bool := do
  let prevInit ← BitString.sampleList n
  let oldLeaf ← BitString.sampleList n
  let freshLeaf ← BitString.sampleList n
  let (oldEntries, newEntries) ←
    sampleCopathHealingPair keyGen encaps treeKDF n oldLeaf freshLeaf m 0
  let commitSec := treeKDF (wordPathSecret treeKDF freshLeaf m) [true, false]
  let joinerSec := BitString.listXor n [prevInit, commitSec]
  let epochSec := ctxKDF joinerSec (ctxBits n)
  A n ⟨prevInit, oldLeaf, oldEntries, newEntries,
    expandKDF epochSec [false, true], expandKDF epochSec [true, false],
    expandKDF epochSec [false, false]⟩

/-- End-to-end height-`m` TreeKEM + MLS PCS ideal game: replaces epoch `(t + 1)`'s
`applicationSecret` with an independent uniform `n`-bit string. -/
noncomputable def mlsTreeKEMPCSIdealGame (m : ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (treeKDF ctxKDF expandKDF : List Bool → List Bool → List Bool)
    (ctxBits : ℕ → List Bool) (A : MLSPCSAdversary) (n : ℕ) : ProbComp Bool := do
  let prevInit ← BitString.sampleList n
  let oldLeaf ← BitString.sampleList n
  let freshLeaf ← BitString.sampleList n
  let (oldEntries, newEntries) ←
    sampleCopathHealingPair keyGen encaps treeKDF n oldLeaf freshLeaf m 0
  let commitSec := treeKDF (wordPathSecret treeKDF freshLeaf m) [true, false]
  let joinerSec := BitString.listXor n [prevInit, commitSec]
  let epochSec := ctxKDF joinerSec (ctxBits n)
  let appIdeal ← BitString.sampleList n
  A n ⟨prevInit, oldLeaf, oldEntries, newEntries,
    expandKDF epochSec [false, true], expandKDF epochSec [true, false], appIdeal⟩

private noncomputable def mlsTreeKEMPCSGame (m : ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (treeKDF ctxKDF expandKDF : List Bool → List Bool → List Bool)
    (ctxBits : ℕ → List Bool) (useIdeal : Bool) (A : MLSPCSAdversary) (n : ℕ) : ProbComp Bool :=
  if useIdeal then
    mlsTreeKEMPCSIdealGame m keyGen encaps treeKDF ctxKDF expandKDF ctxBits A n
  else
    mlsTreeKEMPCSRealGame m keyGen encaps treeKDF ctxKDF expandKDF ctxBits A n

/-- Explicit PPT reduction lifting an `MLSPCSAdversary` into a typed `TreeKEMPCSAdversary`. -/
noncomputable def mlsToTreeKEMDistinguisher
    (ctxKDF expandKDF : List Bool → List Bool → List Bool)
    (ctxBits : ℕ → List Bool) (useIdeal : Bool) (A : MLSPCSAdversary) :
    TreeKEMPCSAdversary := fun n treeView => do
  let prevInit ← BitString.sampleList n
  let joiner := BitString.listXor n [prevInit, treeView.challengeCommitSecret]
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

/-- `mlsToTreeKEMDistinguisher` is uniform strict PPT whenever `ctxKDF`, `expandKDF`, `ctxBits`,
and `A` are. -/
theorem isPPT_mlsToTreeKEMDistinguisher
    {ctxKDF expandKDF : List Bool → List Bool → List Bool} {ctxBits : ℕ → List Bool}
    (hctxKDF : ComputableInPolyTime (fun p : List Bool × List Bool => ctxKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hexpandKDF : ComputableInPolyTime (fun p : List Bool × List Bool => expandKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hctxBits : ComputableInPolyTime ctxBits encUnary encBits)
    (useIdeal : Bool) {A : MLSPCSAdversary} (hA : A.IsPPT) :
    (mlsToTreeKEMDistinguisher ctxKDF expandKDF ctxBits useIdeal A).IsPPT := by
  dsimp only [MLSPCSAdversary.IsPPT] at hA
  realize_ppt [TreeKEMPCSAdversary.IsPPT, mlsToTreeKEMDistinguisher]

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
    (treeKDF ctxKDF expandKDF : List Bool → List Bool → List Bool)
    (ctxBits : ℕ → List Bool) (useIdeal : Bool) (A : MLSPCSAdversary) (n : ℕ) :
    ProbComp.eval (treeKEMPCSRealGame keyGen encaps m treeKDF
      (mlsToTreeKEMDistinguisher ctxKDF expandKDF ctxBits useIdeal A) n) =
      ProbComp.eval (mlsTreeKEMPCSGame m keyGen encaps treeKDF ctxKDF expandKDF
        ctxBits useIdeal A n) := by
  cases useIdeal <;>
    (simp only [treeKEMPCSRealGame, mlsToTreeKEMDistinguisher, mlsTreeKEMPCSGame,
      mlsTreeKEMPCSRealGame, mlsTreeKEMPCSIdealGame, Bool.false_eq_true, ↓reduceIte,
      pmf_norm, BitString.eval_sampleList]
     pmf_swap)

/-- **Typed-to-word TreeKEM + MLS PCS bridge**: running a compromised epoch-`t` TreeKEM commit
followed by an honest epoch-`(t + 1)` `mlsCommitEpoch` on `(wordTreeKEMScheme, wordMLSSchedule)`
over a height-`m` populated-copath ratchet tree whose next `GroupContext` encodes to `ctxBits n`
has the exact same distribution as `mlsTreeKEMPCSRealGame`. -/
theorem eval_mlsCommitEpoch_word_eq
    {GroupId TreeHash TranscriptHash : Type}
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (deriveKP : ℕ → List Bool → List Bool × List Bool)
    (treeKDF ctxKDF expandKDF : List Bool → List Bool → List Bool)
    (ctxLen : ℕ → ℕ)
    (htreeLen : ∀ k q, q.length = 2 → (treeKDF k q).length = k.length)
    (hctxLen : ∀ k q, q.length = ctxLen k.length → (ctxKDF k q).length = k.length)
    (hexpandLen : ∀ k q, q.length = 2 → (expandKDF k q).length = k.length)
    (encCtx : GroupContext GroupId TreeHash TranscriptHash → List Bool)
    (ctxBits : ℕ → List Bool)
    (gid : GroupId) (epoch : ℕ) (th0 th1 : TreeHash) (tr0 tr1 : TranscriptHash)
    (m : ℕ) (sender : LeafIndex m) (A : MLSPCSAdversary) (n : ℕ)
    (hctxEnc : ∀ ctx, (encCtx ctx).length = ctxLen n)
    (hnextCtx : encCtx ⟨gid, epoch + 1, th1, tr1⟩ = ctxBits n) :
    ProbComp.eval (mlsTreeKEMPCSRealGame m keyGen encaps treeKDF ctxKDF expandKDF ctxBits A n) =
      ProbComp.eval (do
        let oldLeaf ← BitString.sampleList n
        let freshLeaf ← BitString.sampleList n
        let copathKeys ← sampleCopathKeys keyGen n m
        let prevInit ← BitString.sampleList n
        let S := wordTreeKEMScheme encaps decaps deriveKP treeKDF htreeLen n
        let sched := wordMLSSchedule encCtx ctxKDF expandKDF ctxLen hctxLen hexpandLen n hctxEnc
        let t0 := populatedCopathTree sender copathKeys n
        let (t1, cOld) ← treeKEMCreateCommit S t0 sender
          ⟨BitString.listXor n [oldLeaf, []], BitString.length_listXor n _⟩
        let st1 : MLSGroupState m (List Bool) (List Bool) { s : List Bool // s.length = n }
            GroupId TreeHash TranscriptHash :=
          ⟨t1, ⟨gid, epoch, th0, tr0⟩,
            ⟨BitString.listXor n [prevInit, []], BitString.length_listXor n _⟩,
            ⟨List.replicate n false, List.length_replicate⟩,
            ⟨List.replicate n false, List.length_replicate⟩⟩
        let (nextSt, cNew, _) ← mlsCommitEpoch S sched st1 sender
          ⟨BitString.listXor n [freshLeaf, []], BitString.length_listXor n _⟩ th1 tr1
        A n ⟨prevInit, oldLeaf, extractUpdatePathEntries copathKeys cOld.updatePath,
          extractUpdatePathEntries copathKeys cNew.updatePath,
          nextSt.currentConfirmationKey.val, nextSt.initSecret.val,
          nextSt.currentAppSecret.val⟩) := by
  have h0 := (eval_treeKEMReal_mlsToTreeKEM m keyGen encaps treeKDF ctxKDF expandKDF ctxBits
    false A n).symm
  simp only [mlsTreeKEMPCSGame, Bool.false_eq_true, ↓reduceIte] at h0
  rw [h0, eval_twoEpoch_wordTreeKEM_eq keyGen encaps decaps deriveKP treeKDF htreeLen m sender _ n]
  simp only [mlsToTreeKEMDistinguisher, mlsCommitEpoch, wordMLSSchedule,
    MLSSchedule.deriveEpoch_confirmationKey, MLSSchedule.deriveEpoch_nextInitSecret,
    MLSSchedule.deriveEpoch_applicationSecret, hnextCtx, Bool.false_eq_true, ↓reduceIte,
    pmf_norm, BitString.eval_sampleList]
  have hnil {x : List Bool} (hx : x.length = n) : BitString.listXor n [x, []] = x := by
    rw [BitString.listXor_pair, show BitString.ofList n [] = 0 from funext fun _ => rfl,
      add_zero, BitString.ofFn_ofList hx]
  symm
  refine congrArg _ (funext fun o => congrArg _ (funext fun f =>
    congrArg _ (funext fun ck => ?_)))
  pmf_hoist (BitString.uniformList n)
  exact Probability.PMF.bind_congr_on_support _ _ _ fun p hp => by
    rw [hnil (BitString.length_of_mem_support_uniformList hp)]

private theorem eval_treeKEMIdeal_mlsToTreeKEM_eq_gen (m : ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (treeKDF ctxKDF expandKDF : List Bool → List Bool → List Bool)
    (ctxBits : ℕ → List Bool) (useIdeal : Bool) (A : MLSPCSAdversary) (n : ℕ) :
    ProbComp.eval (treeKEMPCSIdealGame keyGen encaps m treeKDF
      (mlsToTreeKEMDistinguisher ctxKDF expandKDF ctxBits useIdeal A) n) =
      distinguishingGame (generatorEnsemble (fun s => ctxKDF s (ctxBits n)) n)
        (mlsCtxPostproc m keyGen encaps treeKDF expandKDF useIdeal A n) := by
  let app (s : List Bool) : PMF (List Bool) :=
    if useIdeal then BitString.uniformList n else PMF.pure (expandKDF s [false, false])
  let tail (p o : List Bool) (e : List CopathEntry × List CopathEntry) (s : List Bool) : PMF Bool :=
    (app s).bind fun a =>
      ProbComp.eval (A n ⟨p, o, e.1, e.2, expandKDF s [false, true], expandKDF s [true, false], a⟩)
  let sc (o f : List Bool) :=
    ProbComp.eval (sampleCopathHealingPair keyGen encaps treeKDF n o f m 0)
  trans ((BitString.uniformList n).bind fun o => (BitString.uniformList n).bind fun f =>
    (sc o f).bind fun e => (BitString.uniformList n).bind fun p =>
      (BitString.uniformList n).bind fun seed => tail p o e (ctxKDF seed (ctxBits n)))
  · trans ((BitString.uniformList n).bind fun o => (BitString.uniformList n).bind fun f =>
      (sc o f).bind fun e => (BitString.uniformList n).bind fun p =>
        (BitString.uniformList n).bind fun c =>
          tail p o e (ctxKDF (BitString.listXor n [p, c]) (ctxBits n)))
    · cases useIdeal <;>
        (simp only [sc, tail, app, treeKEMPCSIdealGame, mlsToTreeKEMDistinguisher,
          Bool.false_eq_true, ↓reduceIte, pmf_norm, BitString.eval_sampleList]
         pmf_swap)
    · exact congrArg _ (funext fun o => congrArg _ (funext fun f => congrArg _ (funext fun e =>
        congrArg _ (funext fun p => BitString.uniformList_bind_listXor_right n p fun seed =>
          tail p o e (ctxKDF seed (ctxBits n))))))
  · have hm (s : List Bool) :
        ProbComp.eval (mlsCtxPostproc m keyGen encaps treeKDF expandKDF useIdeal A n s) =
          (BitString.uniformList n).bind fun p => (BitString.uniformList n).bind fun o =>
            (BitString.uniformList n).bind fun f => (sc o f).bind fun e => tail p o e s := by
      cases useIdeal <;> simp [sc, tail, app, mlsCtxPostproc, pmf_norm, BitString.eval_sampleList]
    simp only [distinguishingGame_eq_bind, generatorEnsemble, pmf_norm, hm]
    pmf_swap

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

/-- **End-to-End Height-`m` TreeKEM + MLS PCS Healing**: after passive compromise of epoch `t`'s
`prevInitSecret`, updating leaf secret `leakedOldLeaf`, and epoch-`t` copath ciphertexts,
executing an uncorrupted height-`m` iterated-path-secret TreeKEM healing commit and advancing the
MLS epoch key schedule restores indistinguishability of epoch `(t + 1)`'s `application_secret`
against all uniform strict PPT `MLSPCSAdversary`s, even when epoch `(t + 1)`'s
`(confirmation_key, next_init_secret)` are also compromised. -/
theorem mls_treeKEM_pcsHealing_secure (m : ℕ)
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {treeKDF ctxKDF expandKDF : List Bool → List Bool → List Bool}
    {ctxLen : ℕ → ℕ} {ctxBits : ℕ → List Bool}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2))
    (hkem : KEMINDCPA id keyGen encaps)
    (htreeKDF : PseudorandomFunctionOver (fun _ => 2) id treeKDF)
    (hctxBitsPoly : ComputableInPolyTime ctxBits encUnary encBits)
    (hctxBitsLen : ∀ n, (ctxBits n).length = ctxLen n)
    (hctxKDF : PseudorandomFunctionOver ctxLen id ctxKDF)
    (hexpandKDF : PseudorandomFunctionOver (fun _ => 2) id expandKDF) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (mlsTreeKEMPCSRealGame m keyGen encaps treeKDF ctxKDF
        expandKDF ctxBits A n))
      (fun A n => ProbComp.eval (mlsTreeKEMPCSIdealGame m keyGen encaps treeKDF ctxKDF
        expandKDF ctxBits A n))
      MLSPCSAdversary.IsPPT := by
  have htk := treeKEM_pcsHealing_secure m hkeyGen hencaps hkem htreeKDF
  have hctxPRG := indistinguishable_singleQueryPRF hctxKDF hctxBitsPoly hctxBitsLen
  have hstep (b : Bool) : Game.Indistinguishable
      (fun A n => ProbComp.eval (mlsTreeKEMPCSGame m keyGen encaps treeKDF ctxKDF
        expandKDF ctxBits b A n))
      (fun A n => ProbComp.eval (mlsEpochFSGame expandKDF b
        (mlsPostTreeKEMToFSDistinguisher m keyGen encaps treeKDF A) n))
      MLSPCSAdversary.IsPPT :=
    Game.Indistinguishable.trans (middle := fun A n => ProbComp.eval (treeKEMPCSIdealGame keyGen
      encaps m treeKDF (mlsToTreeKEMDistinguisher ctxKDF expandKDF ctxBits b A) n))
      (fun A hA => (htk _ (isPPT_mlsToTreeKEMDistinguisher hctxKDF.polyTime hexpandKDF.polyTime
        hctxBitsPoly b hA)).congr fun n => by
          dsimp only
          rw [eval_treeKEMReal_mlsToTreeKEM])
      (fun A hA => (hctxPRG _ (isPPT_mlsCtxPostproc m hkeyGen hencaps htreeKDF.polyTime
        hexpandKDF.polyTime b hA)).congr fun n => by
          dsimp only
          rw [eval_treeKEMIdeal_mlsToTreeKEM_eq_gen m keyGen encaps treeKDF ctxKDF expandKDF
            ctxBits b A n,
            eval_mlsCtxPostproc_uniform_eq_fs m keyGen encaps treeKDF expandKDF b A n])
  have hmid : Game.Indistinguishable
      (fun A n => ProbComp.eval (mlsEpochFSGame expandKDF false
        (mlsPostTreeKEMToFSDistinguisher m keyGen encaps treeKDF A) n))
      (fun A n => ProbComp.eval (mlsEpochFSGame expandKDF true
        (mlsPostTreeKEMToFSDistinguisher m keyGen encaps treeKDF A) n))
      MLSPCSAdversary.IsPPT := fun A hA =>
    mls_epoch_forwardSecret hexpandKDF _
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

/-- **Computational Group-Context Domain Separation**: under `PseudorandomFunctionOver ctxLen id
ctxKDF`, for any two polynomial-time families of distinct `ctxLen n`-bit `GroupContext` encodings
`ctx₁ n ≠ ctx₂ n`, deriving epoch secrets from the same `joiner_secret` under `ctx₁` and `ctx₂`
produces computationally independent pseudorandom keys. -/
theorem mls_groupContext_domainSeparation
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
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, pairCtxTags_zero, pairCtxTags_one,
        BitString.ofFn_ofList (h1 n), BitString.ofFn_ofList (h2 n)]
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
    have hw : prgFromPRF ctxKDF (fun _ => 2) ctxLen tags seed =
        ctxKDF seed (ctx₁ n) ++ ctxKDF seed (ctx₂ n) := by
      rw [prgFromPRF, hseedLen, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero,
        pairCtxTags_zero, pairCtxTags_one,
        BitString.ofFn_ofList (h1 n), BitString.ofFn_ofList (h2 n)]
      simp
    have hl1 : (ctxKDF seed (ctx₁ n)).length = n := by
      simpa [hseedLen] using hctxKDF.length_eq seed (ctx₁ n) (by simpa [hseedLen] using h1 n)
    rw [hw, List.take_left' hl1, List.drop_left' hl1]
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
        (fun s _ => s) (fun j _ => j) idealMLSExpandKDF ctxBits A n))
      (ProbComp.eval (mlsTreeKEMPCSIdealGame m idealWordKeyGen idealWordEncaps
        (fun s _ => s) (fun j _ => j) idealMLSExpandKDF ctxBits A n)) = 0 := by
  suffices ProbComp.eval (mlsTreeKEMPCSRealGame m idealWordKeyGen idealWordEncaps
        (fun s _ => s) (fun j _ => j) idealMLSExpandKDF ctxBits A n) =
      ProbComp.eval (mlsTreeKEMPCSIdealGame m idealWordKeyGen idealWordEncaps
        (fun s _ => s) (fun j _ => j) idealMLSExpandKDF ctxBits A n) by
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
  trans ((BitString.uniformList n).bind fun prevInit => (BitString.uniformList n).bind fun o =>
    (sc o).bind fun e => (BitString.uniformList n).bind fun f =>
      ProbComp.eval (A n ⟨prevInit, o, e.1, e.2, [], [], BitString.listXor n [prevInit, f]⟩))
  · pmf_swap
  · trans ((BitString.uniformList n).bind fun prevInit => (BitString.uniformList n).bind fun o =>
      (sc o).bind fun e => (BitString.uniformList n).bind fun app =>
        ProbComp.eval (A n ⟨prevInit, o, e.1, e.2, [], [], app⟩))
    · exact congrArg _ (funext fun prevInit => congrArg _ (funext fun o =>
        congrArg _ (funext fun e => BitString.uniformList_bind_listXor_right n prevInit fun app =>
          ProbComp.eval (A n ⟨prevInit, o, e.1, e.2, [], [], app⟩))))
    · pmf_swap

-- Non-vacuity check for `mls_groupContext_domainSeparation`: concrete polytime distinct contexts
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
  mls_groupContext_domainSeparation hctxKDF (by realize_ppt) (by realize_ppt)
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

private def brokenNoCommitSecretAttacker (ctxKDF expandKDF : List Bool → List Bool → List Bool)
    (ctxBits : ℕ → List Bool) : MLSPCSAdversary := fun n view =>
  pure (expandKDF (ctxKDF view.prevInitSecret (ctxBits n)) [false, false] ==
    view.challengeAppSecret)

private theorem isPPT_brokenNoCommitSecretAttacker
    {ctxKDF expandKDF : List Bool → List Bool → List Bool} {ctxBits : ℕ → List Bool}
    (hctxKDF : ComputableInPolyTime (fun p : List Bool × List Bool => ctxKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hexpandKDF : ComputableInPolyTime (fun p : List Bool × List Bool => expandKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hctxBits : ComputableInPolyTime ctxBits encUnary encBits) :
    (brokenNoCommitSecretAttacker ctxKDF expandKDF ctxBits).IsPPT := by
  realize_ppt [MLSPCSAdversary.IsPPT, brokenNoCommitSecretAttacker]

-- Negative witness for `mlsTreeKEMPCSRealGame` / `mlsTreeKEMPCSIdealGame` when `commitSecret` is
-- omitted (`treeKDF := fun _ _ => []`).
private example (m : ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    {ctxKDF expandKDF : List Bool → List Bool → List Bool}
    {ctxLen : ℕ → ℕ} {ctxBits : ℕ → List Bool}
    (hctxKDF : ComputableInPolyTime (fun p : List Bool × List Bool => ctxKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hctxLen : ∀ k q, q.length = ctxLen k.length → (ctxKDF k q).length = k.length)
    (hexpandKDF : ComputableInPolyTime (fun p : List Bool × List Bool => expandKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hexpandLen : ∀ k q, q.length = 2 → (expandKDF k q).length = k.length)
    (hctxBitsPoly : ComputableInPolyTime ctxBits encUnary encBits)
    (hctxBitsLen : ∀ n, (ctxBits n).length = ctxLen n) :
    ¬ Game.Indistinguishable
      (fun A n => ProbComp.eval (mlsTreeKEMPCSRealGame m keyGen encaps (fun _ _ => []) ctxKDF
        expandKDF ctxBits A n))
      (fun A n => ProbComp.eval (mlsTreeKEMPCSIdealGame m keyGen encaps (fun _ _ => []) ctxKDF
        expandKDF ctxBits A n))
      MLSPCSAdversary.IsPPT := by
  refine Game.not_indistinguishable_of_pure_true_uniformList
    (isPPT_brokenNoCommitSecretAttacker hctxKDF hexpandKDF hctxBitsPoly) BitString.uniformList
    (fun n prevInit => expandKDF (ctxKDF prevInit (ctxBits n)) [false, false])
    (fun n prevInit hsupp => ?_) (fun n => ?_) (fun n => ?_)
  · have hl := BitString.length_of_mem_support_uniformList hsupp
    have h1 : (ctxKDF prevInit (ctxBits n)).length = n := by
      simpa [hl] using hctxLen prevInit (ctxBits n) (by simpa [hl] using hctxBitsLen n)
    simpa [h1] using hexpandLen (ctxKDF prevInit (ctxBits n)) [false, false] rfl
  · simp only [mlsTreeKEMPCSRealGame, brokenNoCommitSecretAttacker, pmf_norm,
      BitString.eval_sampleList, PMF.bind_const]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun p hp => ?_).trans
      (PMF.bind_const _ _)
    have hnil : BitString.listXor n [p, []] = p := by
      rw [BitString.listXor_pair, show BitString.ofList n [] = 0 from funext fun _ => rfl,
        add_zero, BitString.ofFn_ofList (BitString.length_of_mem_support_uniformList hp)]
    rw [hnil, beq_self_eq_true]
  · simp only [mlsTreeKEMPCSIdealGame, brokenNoCommitSecretAttacker, pmf_norm,
      BitString.eval_sampleList, PMF.bind_const]

private def brokenMLSPCSStaticKEMAttacker
    (treeKDF ctxKDF expandKDF : List Bool → List Bool → List Bool)
    (ctxBits : ℕ → List Bool) : MLSPCSAdversary := fun n view =>
  let entry := view.newCopathEntries.headD ⟨[], [], []⟩
  let pathSec1 := BitString.listXor n [List.replicate n false, entry.maskedSecret]
  let joiner := BitString.listXor n [view.prevInitSecret, treeKDF pathSec1 [true, false]]
  pure (expandKDF (ctxKDF joiner (ctxBits n)) [false, false] == view.challengeAppSecret)

private theorem isPPT_brokenMLSPCSStaticKEMAttacker
    {treeKDF ctxKDF expandKDF : List Bool → List Bool → List Bool} {ctxBits : ℕ → List Bool}
    (htreeKDF : ComputableInPolyTime (fun p : List Bool × List Bool => treeKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hctxKDF : ComputableInPolyTime (fun p : List Bool × List Bool => ctxKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hexpandKDF : ComputableInPolyTime (fun p : List Bool × List Bool => expandKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hctxBits : ComputableInPolyTime ctxBits encUnary encBits) :
    (brokenMLSPCSStaticKEMAttacker treeKDF ctxKDF expandKDF ctxBits).IsPPT := by
  realize_ppt [MLSPCSAdversary.IsPPT, brokenMLSPCSStaticKEMAttacker]

-- Negative witness for `mlsTreeKEMPCSRealGame 1` / `mlsTreeKEMPCSIdealGame 1` under static copath
-- KEM keys (`brokenStaticKeyGen`, `brokenStaticEncaps`).
private example
    {treeKDF ctxKDF expandKDF : List Bool → List Bool → List Bool}
    {ctxLen : ℕ → ℕ} {ctxBits : ℕ → List Bool}
    (htreeKDF : ComputableInPolyTime (fun p : List Bool × List Bool => treeKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (htreeLen : ∀ k q, q.length = 2 → (treeKDF k q).length = k.length)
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
        treeKDF ctxKDF expandKDF ctxBits A n))
      (fun A n => ProbComp.eval (mlsTreeKEMPCSIdealGame 1 brokenStaticKeyGen brokenStaticEncaps
        treeKDF ctxKDF expandKDF ctxBits A n))
      MLSPCSAdversary.IsPPT := by
  refine Game.not_indistinguishable_of_pure_true_uniformList
    (isPPT_brokenMLSPCSStaticKEMAttacker htreeKDF hctxKDF hexpandKDF hctxBitsPoly)
    (fun n => (BitString.uniformList n).bind fun p => (BitString.uniformList n).map fun f => (p, f))
    (fun n pf => expandKDF (ctxKDF (BitString.listXor n
      [pf.1, treeKDF (treeKDF pf.2 [false, false]) [true, false]]) (ctxBits n)) [false, false])
    (fun n pf _ => ?_) (fun n => ?_) (fun n => ?_)
  · let j := BitString.listXor n [pf.1, treeKDF (treeKDF pf.2 [false, false]) [true, false]]
    have hj : j.length = n := BitString.length_listXor n _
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
