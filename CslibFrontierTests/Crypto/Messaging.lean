/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.KDF.HKDF
import CslibFrontier.Crypto.Protocols.Messaging.DoubleRatchet
import CslibFrontier.Crypto.Protocols.Messaging.MLS
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.SuppCases

/-!
# Messaging Protocols (TreeKEM, MLS, Double Ratchet) Functional and Boundary Tests

Concrete positive, negative, and boundary witnesses verifying:
1. **Stateful TreeKEM and MLS commit processing (`treeKEMCreateCommit`, `treeKEMProcessCommit`,
   `mlsCommitEpoch`, `mlsProcessCommit`):**
   * Receivers genuinely update both their public ratchet tree (`PublicRatchetTree`) and their
     local shared-ancestor private keys (`MemberPrivateState`, with ephemeral path secrets erased),
     enabling a second consecutive epoch committed by another member using its updated state.
   * Invalid commits are rejected (`none` / `pure none`): self-commits, blank/removed or keyless
     committing senders (`treeKEMCreateCommit`, `mlsCommitEpoch`), blank/removed receiver leaves,
     blank/removed `upd.sender` leaves (preventing removed-member resurrection), tampered
     shared-ancestor `UpdatePath.pathPublicKeys`, tampered non-shared leaf `pathPublicKeys 0` under
     full-tree `hashTree` / `hashTranscript`, non-copath shared-ancestor ciphertext targets
     (`rootPos 2`), and wrong-epoch, wrong-`groupId`, wrong-`treeHash`, or
     wrong-`confirmedTranscriptHash` `GroupContext`s.
2. **`UpdatePath.pathPublicKeys` sensitivity and word-level `wordTreeKEMScheme` /
   `wordMLSSchedule` bridge at `m = 2`:**
   * Distinct `pathPublicKeys` on non-shared nodes are genuinely read by `treeKEMProcessCommit`
     and written into the receiver's updated public tree, while full-tree MLS `hashTree` /
     `hashTranscript` reject mismatched non-shared `pathPublicKeys 0` at non-sibling receivers.
   * `wordTreeKEMScheme_correct` succeeds on an `n`-bit-only `deriveKP` (whose `hKEM` premise fails
     off length `n`), domain-separates `[false, true]` node keys from `[false, false]` path secrets
     and `[true, false]` commit secrets, and jointly exercises `mlsCommitEpoch_group_agreement` (for
     non-sibling leaf `ℓ = 2` across two consecutive `mlsCommitEpoch` epochs) together with
     `eval_mlsCommitEpoch_word_eq` (while an unlinked `deriveKP` violates `MemberInvariant` and
     leaks `freshLeaf` via `pathPublicKeys 0`).
3. **RFC 5869 HKDF-SHA256 MLS schedule instantiation (toy unframed encoding):**
   * `MLSSchedule.deriveEpoch` instantiated with `HKDF.hkdfExtractSHA256` and
     `HKDF.hkdfExpandSHA256` (binding `GroupContext` into both `joinerSecret` and `epochSecret`)
     produces 32-byte epoch secrets, differs from XOR on `joinerSecret`, and separates distinct
     `GroupContext` epochs on both `joinerSecret` and `applicationSecret` (kernel-checked via
     `decide +kernel`).
4. **Double Ratchet `chainKDF` and `pcsKeyRecoveryExperiment` liveness checks:**
   * `DoubleRatchetScheme.asymmetricStep` genuinely invokes `chainKDF` (advancing `chainKey`,
     deriving `senderMsgKey`, setting `msgIndex := 1`, and synchronizing with subsequent
     `symmetricChain` steps), and two schemes differing only in `chainKDF` yield distinct outputs.
   * Both `wordFSRealGame` and `wordPCSRealGame` genuinely invoke `chainKDF`: changing only
     `chainKDF` flips the game output from `PMF.pure true` to `PMF.pure false`.
   * `pcsKeyRecoveryExperiment` awards probability `1` against a reject-all `DoubleRatchetScheme`
     (`eval_pcsKeyRecoveryExperiment_of_receive_none`) while evaluating honestly on a correct KEM
     Double Ratchet (`eval_pcsKeyRecoveryExperiment_ofKEM`), where a wrong guess yields
     `PMF.pure false`.
-/

-- This module checks the exported Messaging API and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.Messaging

open Cslib Cslib.Crypto Cslib.Crypto.HKDF Cslib.Probability
open Cslib.Crypto.Protocols.Messaging.TreeKEM
open Cslib.Crypto.Protocols.Messaging.MLS
open Cslib.Crypto.Protocols.Messaging.DoubleRatchet

/-! ## 1. Stateful TreeKEM & MLS Commit Processing, `pathPublicKeys`, and Rejections -/

private def toyTreeKEMScheme : TreeKEMScheme ℕ ℕ ℕ ℕ where
  derivePathSecret s := s + 10
  deriveKeyPair s := (s + 100, s)
  deriveCommitSecret s := s + 7
  encryptPathSecret pk sec := pure (pk + sec)
  decryptPathSecret sk ct := if sk + 100 ≤ ct then some (ct - (sk + 100)) else none

private theorem toyTreeKEMScheme_correct : toyTreeKEMScheme.Correct := by
  intro nodeSec pathSec ct hct
  supp_cases hct [toyTreeKEMScheme]
  simp only [toyTreeKEMScheme, Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]

private def leafAlice : LeafIndex 2 := ⟨0, by decide⟩
private def leafBob : LeafIndex 2 := ⟨1, by decide⟩
private def leafCarol : LeafIndex 2 := ⟨2, by decide⟩

private def initPubTree : PublicRatchetTree 2 ℕ :=
  ⟨fun p =>
    if p = leafPos leafAlice then ⟨some 101⟩
    else if p = leafPos leafBob then ⟨some 102⟩
    else if p = leafPos leafCarol then ⟨some 103⟩
    else PublicTreeNode.blank⟩

private def mkLeafPriv (ℓ : LeafIndex 2) (s0 : ℕ) : MemberPrivateState 2 ℕ :=
  ⟨ℓ, fun k _ => if k = 0 then some ⟨s0⟩ else none⟩

private def aliceSt0 : MemberState 2 ℕ ℕ := ⟨initPubTree, mkLeafPriv leafAlice 1⟩
private def bobSt0 : MemberState 2 ℕ ℕ := ⟨initPubTree, mkLeafPriv leafBob 2⟩
private def carolSt0 : MemberState 2 ℕ ℕ := ⟨initPubTree, mkLeafPriv leafCarol 3⟩

private def toyMLSSchedule : MLSSchedule ℕ (GroupContext ℕ ℕ ℕ) where
  extractJoiner prevInit commitSec ctx := 3 * prevInit + 5 * commitSec + 19 * ctx.epoch + 1
  extractEpoch joiner ctx :=
    joiner + 7 * ctx.groupId + 11 * ctx.epoch + 13 * ctx.treeHash + 17 * ctx.confirmedTranscriptHash
  deriveApplication e := 2 * e + 1
  deriveConfirmation e := 2 * e + 2
  deriveNextInit e := 2 * e + 3

private def toyHashTree (t : PublicRatchetTree 2 ℕ) : ℕ :=
  ((t.node (rootPos 2)).publicKey).getD 10

private def toyHashTranscript (prev : ℕ) (u : UpdatePath 2 ℕ ℕ) : ℕ :=
  prev + u.pathPublicKeys 2 (by decide)

private def initCtx : GroupContext ℕ ℕ ℕ := ⟨42, 0, 10, 20⟩
private def ctx1 : GroupContext ℕ ℕ ℕ := ⟨42, 1, 125, 145⟩
private def ctx2 : GroupContext ℕ ℕ ℕ := ⟨42, 2, 129, 274⟩

private def mlsAlice0 : MLSMemberState 2 ℕ ℕ ℕ ℕ ℕ ℕ := ⟨aliceSt0, initCtx, 7, 0, 0⟩
private def mlsBob0 : MLSMemberState 2 ℕ ℕ ℕ ℕ ℕ ℕ := ⟨bobSt0, initCtx, 7, 0, 0⟩
private def mlsCarol0 : MLSMemberState 2 ℕ ℕ ℕ ℕ ℕ ℕ := ⟨carolSt0, initCtx, 7, 0, 0⟩

-- Concrete UpdatePath matching `treeKEMCreateCommit toyTreeKEMScheme aliceSt0 5`:
-- path secrets: level 0 = 5 (pk 105), level 1 = 15 (pk 115), level 2 = 25 (pk 125), commit = 32.
-- copath(Alice, 0) = leaf Bob (pk 102) -> ct = 102 + 15 = 117.
-- copath(Alice, 1) = right subtree -> resolution = [leaf Carol (pk 103)] -> ct = 103 + 25 = 128.
private def aliceUpd1 : UpdatePath 2 ℕ ℕ where
  sender := leafAlice
  pathPublicKeys
    | 0, _ => 105
    | 1, _ => 115
    | _, _ => 125
  copathCiphertexts
    | 0, _ => [⟨leafPos leafBob, 117⟩]
    | _, _ => [⟨leafPos leafCarol, 128⟩]

private def aliceSt1 : MemberState 2 ℕ ℕ :=
  ⟨applyUpdatePathPublic initPubTree aliceUpd1,
    applyUpdateSenderPrivate toyTreeKEMScheme leafAlice 5⟩

/-- Epoch-1 positive witness: Bob and Carol process Alice's commit, recover `commitSecret = 32`,
update their public ratchet trees to match Alice's new public keys (`105`, `115`, `125`), and
update their private direct-path secret keys on shared ancestors with Alice. -/
theorem treeKEM_epoch1_receiver_state_updates :
    (match treeKEMProcessCommit toyTreeKEMScheme bobSt0 aliceUpd1 with
      | some (bobSt1, cs) =>
        decide (cs = 32 ∧
          (bobSt1.tree.node (leafPos leafAlice)).publicKey = some 105 ∧
          (bobSt1.tree.node (directNode leafBob 1 (by decide))).publicKey = some 115 ∧
          (bobSt1.tree.node (rootPos 2)).publicKey = some 125 ∧
          bobSt1.priv.directSecret 0 (by decide) = some ⟨2⟩ ∧
          bobSt1.priv.directSecret 1 (by decide) = some ⟨15⟩ ∧
          bobSt1.priv.directSecret 2 (by decide) = some ⟨25⟩ ∧
          bobSt1.tree.node (leafPos leafAlice) = aliceSt1.tree.node (leafPos leafAlice) ∧
          bobSt1.tree.node (rootPos 2) = aliceSt1.tree.node (rootPos 2))
      | none => false) = true ∧
    (match treeKEMProcessCommit toyTreeKEMScheme carolSt0 aliceUpd1 with
      | some (carolSt1, cs) =>
        decide (cs = 32 ∧
          (carolSt1.tree.node (leafPos leafAlice)).publicKey = some 105 ∧
          (carolSt1.tree.node (rootPos 2)).publicKey = some 125 ∧
          carolSt1.priv.directSecret 0 (by decide) = some ⟨3⟩ ∧
          carolSt1.priv.directSecret 1 (by decide) = none ∧
          carolSt1.priv.directSecret 2 (by decide) = some ⟨25⟩)
      | none => false) = true := by
  decide

-- Concrete Epoch-2 UpdatePath from Carol (`s0 = 9`) on the UPDATED epoch-1 tree:
-- path secrets: level 0 = 9 (pk 109), level 1 = 19 (pk 119), level 2 = 29 (pk 129), commit = 36.
-- copath(Carol, 0) = leaf Dave (blank -> []); copath(Carol, 1) = (1, 0) (NOW populated with pk 115
-- from Alice's epoch-1 commit!) -> ct = 115 + 29 = 144.
private def carolUpd2 : UpdatePath 2 ℕ ℕ where
  sender := leafCarol
  pathPublicKeys
    | 0, _ => 109
    | 1, _ => 119
    | _, _ => 129
  copathCiphertexts
    | 0, _ => []
    | _, _ => [⟨directNode leafBob 1 (by decide), 144⟩]

/-- Two-epoch MLS chained agreement witness: Bob processes Alice's epoch-1 MLS commit into
`mlsBob1` (updating tree, shared level-1 private key, hash-verified `GroupContext`, and
`initSecret`), then processes Carol's epoch-2 commit encrypted ONLY to the newly installed level-1
shared key `115` and recovers the exact epoch-2 `currentAppSecret` and updated epoch-2 tree! -/
theorem mls_twoEpoch_chained_receiver_update :
    (match mlsProcessCommit toyTreeKEMScheme toyMLSSchedule toyHashTree toyHashTranscript mlsBob0
             aliceUpd1 ctx1,
           mlsProcessCommit toyTreeKEMScheme toyMLSSchedule toyHashTree toyHashTranscript mlsCarol0
             aliceUpd1 ctx1 with
      | some mlsBob1, some mlsCarol1 =>
        match mlsProcessCommit toyTreeKEMScheme toyMLSSchedule toyHashTree toyHashTranscript mlsBob1
                carolUpd2 ctx2 with
        | none => false
        | some mlsBob2 =>
          let expected1 := toyMLSSchedule.deriveEpoch 7 32 ctx1
          let expected2 := toyMLSSchedule.deriveEpoch expected1.nextInitSecret 36 ctx2
          decide (mlsBob1.context = ctx1 ∧
            mlsBob2.context = ctx2 ∧
            mlsBob1.currentAppSecret = expected1.applicationSecret ∧
            mlsCarol1.currentAppSecret = expected1.applicationSecret ∧
            mlsBob2.currentAppSecret = expected2.applicationSecret ∧
            (mlsBob2.memberState.tree.node (leafPos leafCarol)).publicKey = some 109 ∧
            (mlsBob2.memberState.tree.node (rootPos 2)).publicKey = some 129)
      | _, _ => false) = true := by
  decide

/-- Positive `UpdatePath.pathPublicKeys` sensitivity: two commits differing ONLY in the sender's
non-shared leaf `pathPublicKeys 0 _` are both accepted by Bob and yield distinct updated public
trees at `leafPos leafAlice`. -/
theorem treeKEM_pathPublicKeys_updates_public_tree :
    let updA : UpdatePath 2 ℕ ℕ :=
      ⟨leafAlice, fun k hk => if k = 0 then 901 else aliceUpd1.pathPublicKeys k hk,
        aliceUpd1.copathCiphertexts⟩
    let updB : UpdatePath 2 ℕ ℕ :=
      ⟨leafAlice, fun k hk => if k = 0 then 902 else aliceUpd1.pathPublicKeys k hk,
        aliceUpd1.copathCiphertexts⟩
    (match treeKEMProcessCommit toyTreeKEMScheme bobSt0 updA,
           treeKEMProcessCommit toyTreeKEMScheme bobSt0 updB with
      | some (stA, _), some (stB, _) =>
        decide ((stA.tree.node (leafPos leafAlice)).publicKey = some 901 ∧
          (stB.tree.node (leafPos leafAlice)).publicKey = some 902)
      | _, _ => false) = true := by
  decide

/-- Negative/boundary witnesses for TreeKEM and MLS commit rejection:
1. Self-commit is rejected (`none`).
2. Tampered shared-ancestor `pathPublicKeys` (root changed from `125` to `999`) is rejected.
3. Removed member retaining stale pre-removal private keys rejects both a post-removal empty-copath
   commit and `aliceUpd1`, and specifically rejects a valid commit encrypted to a populated copath
   ancestor `(1, 1)` for which Carol still holds the matching decryption key (`isSome = true` when
   `leafPos leafCarol` is active, `isNone = true` when `leafPos leafCarol` alone is blank).
4. Receiver `bobSt1` rejects a crafted `UpdatePath` from `leafAlice` (`k = 0`) whose ciphertext
   targets non-copath shared ancestor `rootPos 2`.
5. `mlsProcessCommit` rejects stale (`epoch = 0`), skipped (`epoch = 2`), wrong-`groupId`,
   wrong-`treeHash`, and wrong-`confirmedTranscriptHash` `GroupContext`s. -/
theorem treeKEM_mls_invalid_commits_rejected :
    let tamperedUpd : UpdatePath 2 ℕ ℕ :=
      ⟨leafAlice, fun k hk => if k = 2 then 999 else aliceUpd1.pathPublicKeys k hk,
        aliceUpd1.copathCiphertexts⟩
    let postRemoveUpd : UpdatePath 2 ℕ ℕ :=
      ⟨leafAlice, aliceUpd1.pathPublicKeys,
        fun k _ => if k = 0 then [⟨leafPos leafBob, 117⟩] else []⟩
    let rootTargetUpd : UpdatePath 2 ℕ ℕ :=
      ⟨leafAlice, aliceUpd1.pathPublicKeys,
        fun k _ => if k = 0 then [⟨rootPos 2, 140⟩] else []⟩
    let updToNode11 : UpdatePath 2 ℕ ℕ :=
      ⟨leafAlice, aliceUpd1.pathPublicKeys,
        fun k _ => if k = 0 then [⟨leafPos leafBob, 117⟩]
          else [⟨directNode leafCarol 1 (by decide), 140⟩]⟩
    let carolPrivWithNode11 : MemberPrivateState 2 ℕ :=
      ⟨leafCarol, fun k _ => if k = 0 then some ⟨3⟩ else if k = 1 then some ⟨15⟩ else none⟩
    let activeCarolWithNode11St : MemberState 2 ℕ ℕ :=
      ⟨⟨fun p => if p = directNode leafCarol 1 (by decide) then ⟨some 115⟩
          else initPubTree.node p⟩, carolPrivWithNode11⟩
    let populatedAncestorBlankCarolSt : MemberState 2 ℕ ℕ :=
      ⟨⟨fun p => if p = leafPos leafCarol then PublicTreeNode.blank
          else activeCarolWithNode11St.tree.node p⟩, carolPrivWithNode11⟩
    let staleCarolSt : MemberState 2 ℕ ℕ :=
      ⟨applyRemovePublic initPubTree leafCarol, carolSt0.priv⟩
    let staleCarolAfterUpdateSt : MemberState 2 ℕ ℕ :=
      ⟨applyUpdatePublic toyTreeKEMScheme staleCarolSt.tree leafAlice 5, carolPrivWithNode11⟩
    (treeKEMProcessCommit toyTreeKEMScheme aliceSt0 aliceUpd1).isNone = true ∧
    (mlsProcessCommit toyTreeKEMScheme toyMLSSchedule toyHashTree toyHashTranscript mlsAlice0
      aliceUpd1 ctx1).isNone = true ∧
    (treeKEMProcessCommit toyTreeKEMScheme bobSt0 tamperedUpd).isNone = true ∧
    (treeKEMProcessCommit toyTreeKEMScheme staleCarolSt postRemoveUpd).isNone = true ∧
    (treeKEMProcessCommit toyTreeKEMScheme staleCarolSt aliceUpd1).isNone = true ∧
    (staleCarolAfterUpdateSt.tree.node (rootPos 2)).isBlank = false ∧
    (treeKEMProcessCommit toyTreeKEMScheme staleCarolAfterUpdateSt aliceUpd1).isNone = true ∧
    (treeKEMProcessCommit toyTreeKEMScheme activeCarolWithNode11St updToNode11).isSome = true ∧
    (treeKEMProcessCommit toyTreeKEMScheme populatedAncestorBlankCarolSt updToNode11).isNone =
      true ∧
    (match treeKEMProcessCommit toyTreeKEMScheme bobSt0 aliceUpd1 with
      | some (bobSt1, _) => (treeKEMProcessCommit toyTreeKEMScheme bobSt1 rootTargetUpd).isNone
      | none => false) = true ∧
    (mlsProcessCommit toyTreeKEMScheme toyMLSSchedule toyHashTree toyHashTranscript mlsBob0
      aliceUpd1 initCtx).isNone = true ∧
    (mlsProcessCommit toyTreeKEMScheme toyMLSSchedule toyHashTree toyHashTranscript mlsBob0
      aliceUpd1 ctx2).isNone = true ∧
    (mlsProcessCommit toyTreeKEMScheme toyMLSSchedule toyHashTree toyHashTranscript mlsBob0
      aliceUpd1 ⟨99, 1, 125, 145⟩).isNone = true ∧
    (mlsProcessCommit toyTreeKEMScheme toyMLSSchedule toyHashTree toyHashTranscript mlsBob0
      aliceUpd1 ⟨42, 1, 999, 145⟩).isNone = true ∧
    (mlsProcessCommit toyTreeKEMScheme toyMLSSchedule toyHashTree toyHashTranscript mlsBob0
      aliceUpd1 ⟨42, 1, 125, 999⟩).isNone = true := by
  decide

/-- Direct instantiation of `treeKEM_group_key_agreement` on `toyTreeKEMScheme` and the separated
`(aliceSt0, bobSt0)` initial state: for any leaf secret `s0` and supported commit
`some (nextAliceSt, commit)` of `treeKEMCreateCommit toyTreeKEMScheme aliceSt0 s0`,
`treeKEMProcessCommit toyTreeKEMScheme bobSt0 commit.updatePath` succeeds with a synchronized
updated state and matching `commit.commitSecret`, preserving `MemberInvariant` for both parties. -/
theorem toyTreeKEM_agreement_instantiated (s0 : ℕ)
    {nextAliceSt : MemberState 2 ℕ ℕ} {commit : TreeCommit 2 ℕ ℕ ℕ}
    (hcomm : some (nextAliceSt, commit) ∈
      (ProbComp.eval (treeKEMCreateCommit toyTreeKEMScheme aliceSt0 s0)).support) :
    (∃ nextBobSt,
      treeKEMProcessCommit toyTreeKEMScheme bobSt0 commit.updatePath =
        some (nextBobSt, commit.commitSecret) ∧
      nextBobSt.tree = nextAliceSt.tree ∧
      MemberInvariant toyTreeKEMScheme nextBobSt.tree nextBobSt.priv) ∧
    MemberInvariant toyTreeKEMScheme nextAliceSt.tree nextAliceSt.priv := by
  have hinvBob : MemberInvariant toyTreeKEMScheme bobSt0.tree bobSt0.priv := ⟨fun k hk pk hpk => by
    have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk3 with rfl | rfl | rfl
    · have hval :
          (bobSt0.tree.node (directNode bobSt0.priv.leaf 0 (by decide))).publicKey = some 102 := by
        decide
      rw [hval, Option.some.injEq] at hpk
      exact ⟨⟨2⟩, 2, rfl, Prod.ext hpk.symm rfl⟩
    · have hval :
          (bobSt0.tree.node (directNode bobSt0.priv.leaf 1 (by decide))).publicKey = none := by
        decide
      exact nomatch hval ▸ hpk
    · have hval :
          (bobSt0.tree.node (directNode bobSt0.priv.leaf 2 (by decide))).publicKey = none := by
        decide
      exact nomatch hval ▸ hpk⟩
  exact treeKEM_group_key_agreement (senderSt := aliceSt0) (memberSt := bobSt0)
    toyTreeKEMScheme_correct rfl (by decide) (by decide) hinvBob s0 hcomm

private def leafDave : LeafIndex 2 := ⟨3, by decide⟩

private def fullHashTree2 (t : PublicRatchetTree 2 ℕ) : List (Option ℕ) :=
  [(t.node (leafPos leafAlice)).publicKey, (t.node (leafPos leafBob)).publicKey,
   (t.node (leafPos leafCarol)).publicKey, (t.node (leafPos leafDave)).publicKey,
   (t.node (directNode leafAlice 1 (by decide))).publicKey,
   (t.node (directNode leafCarol 1 (by decide))).publicKey,
   (t.node (rootPos 2)).publicKey]

private def fullHashTranscript2 (prev : List (ℕ × List ℕ)) (u : UpdatePath 2 ℕ ℕ) :
    List (ℕ × List ℕ) :=
  (u.sender.val, [u.pathPublicKeys 0 (by decide), u.pathPublicKeys 1 (by decide),
    u.pathPublicKeys 2 (by decide)]) :: prev

/-- Removed-sender commit & resurrection rejection plus full-tree `GroupContext` binding witness:
1. After removing `leafCarol` via `applyRemovePublic` and `applyRemovePrivate`, Carol's
   `treeKEMCreateCommit` and `mlsCommitEpoch` return `PMF.pure none`; the two
   `treeKEMCreateCommit` guards are isolated independently (`⟨removedTree, carolSt0.priv⟩` with
   blank leaf and intact level-`0` key, and `⟨initPubTree, ⟨leafCarol, fun _ _ => none⟩⟩` with
   active leaf and missing level-`0` key), and active Bob rejects every forged `UpdatePath`
   claiming `upd.sender = leafCarol` in `treeKEMProcessCommit` and (for every `GroupContext`) in
   `mlsProcessCommit`.
2. Under full-tree `fullHashTree2` and `fullHashTranscript2` at `h = 2`, non-sibling active
   receivers Carol (`leaf 2`) and Dave (`leaf 3`, `lcaLevel 0 2 = lcaLevel 0 3 = 1`) both accept
   `honestAliceUpd4` under `expectedNextCtx4` and derive matching `EpochSecrets` and
   `fullHashTree2` digests, while `mlsProcessCommit` rejects `tamperedLeaf0Upd4` tampering solely
   with Alice's non-shared leaf key `pathPublicKeys 0` (`999 ≠ 105`) under `expectedNextCtx4`. -/
theorem removed_sender_and_nonshared_leaf_tamper_rejected :
    let removedTree := applyRemovePublic initPubTree leafCarol
    let bobAfterRemove : MemberState 2 ℕ ℕ :=
      ⟨removedTree, applyRemovePrivate bobSt0.priv leafCarol⟩
    let carolAfterRemove : MemberState 2 ℕ ℕ :=
      ⟨removedTree, applyRemovePrivate carolSt0.priv leafCarol⟩
    let carolBlankWithKey : MemberState 2 ℕ ℕ := ⟨removedTree, carolSt0.priv⟩
    let carolActiveNoKey : MemberState 2 ℕ ℕ := ⟨initPubTree, ⟨leafCarol, fun _ _ => none⟩⟩
    let mlsBobAfterRemove : MLSMemberState 2 ℕ ℕ ℕ ℕ ℕ ℕ := ⟨bobAfterRemove, initCtx, 7, 0, 0⟩
    let mlsCarolAfterRemove : MLSMemberState 2 ℕ ℕ ℕ ℕ ℕ ℕ := ⟨carolAfterRemove, initCtx, 7, 0, 0⟩
    let tree4 := populatedCopathTree toyTreeKEMScheme leafAlice (fun k _ => k + 1)
      (fun ℓ => ℓ.val + 1)
    let schedFull : MLSSchedule ℕ (GroupContext ℕ (List (Option ℕ)) (List (ℕ × List ℕ))) :=
      ⟨fun p c ctx => p + c + ctx.epoch,
        fun j ctx => j + ctx.treeHash.length + ctx.confirmedTranscriptHash.length,
        (· + 1), (· + 2), (· + 3)⟩
    let ctx0 : GroupContext ℕ (List (Option ℕ)) (List (ℕ × List ℕ)) :=
      ⟨42, 0, fullHashTree2 tree4, []⟩
    let stCarol4 : MLSMemberState 2 ℕ ℕ ℕ ℕ (List (Option ℕ)) (List (ℕ × List ℕ)) :=
      ⟨⟨tree4, populatedCopathMemberPriv toyTreeKEMScheme (by decide : leafAlice ≠ leafCarol)
          (fun k _ => k + 1) (fun ℓ => ℓ.val + 1)⟩, ctx0, 7, 0, 0⟩
    let stDave4 : MLSMemberState 2 ℕ ℕ ℕ ℕ (List (Option ℕ)) (List (ℕ × List ℕ)) :=
      ⟨⟨tree4, populatedCopathMemberPriv toyTreeKEMScheme (by decide : leafAlice ≠ leafDave)
          (fun k _ => k + 1) (fun ℓ => ℓ.val + 1)⟩, ctx0, 7, 0, 0⟩
    let honestAliceUpd4 : UpdatePath 2 ℕ ℕ :=
      ⟨leafAlice, fun k _ => 105 + 10 * k,
        fun k _ => if k = 0 then [⟨copathNode leafAlice 0 (by decide), 116⟩]
          else [⟨copathNode leafAlice 1 (by decide), 127⟩]⟩
    let tamperedLeaf0Upd4 : UpdatePath 2 ℕ ℕ :=
      ⟨leafAlice, fun k hk => if k = 0 then 999 else honestAliceUpd4.pathPublicKeys k hk,
        honestAliceUpd4.copathCiphertexts⟩
    let expectedNextCtx4 : GroupContext ℕ (List (Option ℕ)) (List (ℕ × List ℕ)) :=
      ⟨42, 1, fullHashTree2 (applyUpdatePathPublic tree4 honestAliceUpd4),
        fullHashTranscript2 [] honestAliceUpd4⟩
    ProbComp.eval (treeKEMCreateCommit toyTreeKEMScheme carolAfterRemove 9) = PMF.pure none ∧
    (carolBlankWithKey.priv.directSecret 0 (by decide)).isSome = true ∧
    ProbComp.eval (treeKEMCreateCommit toyTreeKEMScheme carolBlankWithKey 9) = PMF.pure none ∧
    (carolActiveNoKey.tree.node (leafPos leafCarol)).isBlank = false ∧
    ProbComp.eval (treeKEMCreateCommit toyTreeKEMScheme carolActiveNoKey 9) = PMF.pure none ∧
    ProbComp.eval (mlsCommitEpoch toyTreeKEMScheme toyMLSSchedule toyHashTree toyHashTranscript
      mlsCarolAfterRemove 9) = PMF.pure none ∧
    (bobAfterRemove.tree.node (leafPos leafBob)).isBlank = false ∧
    (∀ upd : UpdatePath 2 ℕ ℕ, upd.sender = leafCarol →
      treeKEMProcessCommit toyTreeKEMScheme bobAfterRemove upd = none) ∧
    (∀ (upd : UpdatePath 2 ℕ ℕ) (ctx : GroupContext ℕ ℕ ℕ), upd.sender = leafCarol →
      mlsProcessCommit toyTreeKEMScheme toyMLSSchedule toyHashTree toyHashTranscript
        mlsBobAfterRemove upd ctx = none) ∧
    (match mlsProcessCommit toyTreeKEMScheme schedFull fullHashTree2 fullHashTranscript2 stCarol4
             honestAliceUpd4 expectedNextCtx4,
           mlsProcessCommit toyTreeKEMScheme schedFull fullHashTree2 fullHashTranscript2 stDave4
             honestAliceUpd4 expectedNextCtx4 with
      | some c1, some d1 =>
        let exp := schedFull.deriveEpoch 7 32 expectedNextCtx4
        decide (c1.currentAppSecret = exp.applicationSecret ∧
          d1.currentAppSecret = exp.applicationSecret ∧
          c1.currentConfirmationKey = exp.confirmationKey ∧
          d1.currentConfirmationKey = exp.confirmationKey ∧
          c1.initSecret = exp.nextInitSecret ∧
          d1.initSecret = exp.nextInitSecret ∧
          fullHashTree2 c1.memberState.tree = expectedNextCtx4.treeHash ∧
          fullHashTree2 d1.memberState.tree = expectedNextCtx4.treeHash)
      | _, _ => false) = true ∧
    mlsProcessCommit toyTreeKEMScheme schedFull fullHashTree2 fullHashTranscript2 stCarol4
      tamperedLeaf0Upd4 expectedNextCtx4 = none ∧
    mlsProcessCommit toyTreeKEMScheme schedFull fullHashTree2 fullHashTranscript2 stDave4
      tamperedLeaf0Upd4 expectedNextCtx4 = none := by
  intro removedTree bobAfterRemove carolAfterRemove carolBlankWithKey carolActiveNoKey
    mlsBobAfterRemove mlsCarolAfterRemove tree4 schedFull ctx0 stCarol4 stDave4
    honestAliceUpd4 tamperedLeaf0Upd4 expectedNextCtx4
  have htkRej : ∀ upd : UpdatePath 2 ℕ ℕ, upd.sender = leafCarol →
      treeKEMProcessCommit toyTreeKEMScheme bobAfterRemove upd = none := by
    intro upd hupd
    unfold treeKEMProcessCommit
    have hne : upd.sender ≠ bobAfterRemove.priv.leaf := by
      rw [hupd]
      decide
    have hbl : ((bobAfterRemove.tree.node (leafPos bobAfterRemove.priv.leaf)).isBlank ||
        (bobAfterRemove.tree.node (leafPos upd.sender)).isBlank) = true := by
      rw [hupd]
      decide
    rw [dite_eq_right hne, ite_eq_left hbl]
  have hblCarol : (removedTree.node (leafPos leafCarol)).isBlank = true := by decide
  refine ⟨?_, rfl, ?_, rfl, rfl, ?_, rfl, htkRej, ?_, by decide, by decide, by decide⟩
  · simp [treeKEMCreateCommit, carolAfterRemove, applyRemovePrivate, carolSt0, mkLeafPriv,
      hblCarol, ProbComp.eval_pure]
  · simp [treeKEMCreateCommit, carolBlankWithKey, carolSt0, mkLeafPriv, hblCarol,
      ProbComp.eval_pure]
  · simp [mlsCommitEpoch, treeKEMCreateCommit, mlsCarolAfterRemove, carolAfterRemove,
      applyRemovePrivate, carolSt0, mkLeafPriv, hblCarol, pmf_norm]
  · intro upd ctx hupd
    simp only [mlsProcessCommit, mlsBobAfterRemove, htkRej upd hupd, Option.bind_none]

/-! ## 1b. Word-Level `wordTreeKEMScheme` and `wordMLSSchedule` Joint `m = 2` Bridge -/

private def strictLenDeriveKP (n : ℕ) (s : List Bool) : List Bool × List Bool :=
  if s.length = n then (s, s) else ([], [])

private def strictLenEncaps (_n : ℕ) (pk : List Bool) : ProbComp (List Bool × List Bool) :=
  pure (pk, pk)

private def strictLenDecaps (n : ℕ) (sk ct : List Bool) : Option (List Bool) :=
  if sk.length = n ∧ sk = ct then some ct else none

private def xorTwoBitTreeKDF (s tag : List Bool) : List Bool :=
  BitString.listXor s.length [s, tag.take s.length]

private theorem xorTwoBitTreeKDF_len (k q : List Bool) (_hq : q.length = 2) :
    (xorTwoBitTreeKDF k q).length = k.length :=
  BitString.length_listXor k.length _

private theorem strictLenWordTreeKEMScheme_correct (n : ℕ) :
    (wordTreeKEMScheme strictLenEncaps strictLenDecaps strictLenDeriveKP
      xorTwoBitTreeKDF xorTwoBitTreeKDF_len n).Correct :=
  wordTreeKEMScheme_correct xorTwoBitTreeKDF xorTwoBitTreeKDF_len n fun s hs _ _ hmem => by
    simp only [strictLenEncaps, strictLenDeriveKP, hs, ↓reduceIte, ProbComp.eval_pure,
      PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨rfl, rfl⟩ := hmem
    simp [strictLenDecaps, strictLenDeriveKP, hs]

/-- Positive & boundary witness for `wordTreeKEMScheme_correct` and 2-bit domain separation:
`strictLenDeriveKP` satisfies `hKEM` only on `n`-bit seeds (failing at `s = []` when `n = 2`), yet
`wordTreeKEMScheme_correct` succeeds, and `deriveKP 2 (xorTwoBitTreeKDF s [false, true])` outputs a
node public key distinct from both `wordPathSecret xorTwoBitTreeKDF s 0` and `commitSecret`
(`xorTwoBitTreeKDF s [true, false]`). Conversely, an unlinked `deriveKP` (`(true :: s, s)`) versus a
`false :: ·`-prefixed `keyGen` violates `MemberInvariant` on `false`-prefixed copath keys while
broadcasting `true :: xorTwoBitTreeKDF freshLeaf [false, true]` in `pathPublicKeys 0`. -/
theorem wordTreeKEMScheme_strictLen_and_domainSep_witness :
    let S := wordTreeKEMScheme strictLenEncaps strictLenDecaps strictLenDeriveKP
      xorTwoBitTreeKDF xorTwoBitTreeKDF_len 2
    let s0 : { s : List Bool // s.length = 2 } := ⟨[false, false], rfl⟩
    let badTree : PublicRatchetTree 1 (List Bool) := ⟨fun _ => ⟨some [false, true, false]⟩⟩
    let badPriv : MemberPrivateState 1 (List Bool) :=
      ⟨⟨1, by decide⟩, fun _ _ => some ⟨[true, false]⟩⟩
    let SUnlinked := wordTreeKEMScheme strictLenEncaps strictLenDecaps
      (fun _ s => (true :: s, s)) (fun k _ => k) (fun _ _ _ => rfl) 2
    S.Correct ∧
    strictLenDecaps 2 (strictLenDeriveKP 2 []).2 [] = none ∧
    (S.deriveKeyPair s0).1 ≠ wordPathSecret xorTwoBitTreeKDF s0.val 0 ∧
    (S.deriveKeyPair s0).1 ≠ (S.deriveCommitSecret s0).val ∧
    ¬ MemberInvariant SUnlinked badTree badPriv ∧
    ((SUnlinked.deriveKeyPair ⟨[true, false], rfl⟩).1).tail = [true, false] := by
  refine ⟨strictLenWordTreeKEMScheme_correct 2,
    by decide, by decide, by decide, fun hinv => ?_, by decide⟩
  obtain ⟨ns, sec, _, hkp⟩ := hinv.directKeyConsistent 0 (by decide) [false, true, false] rfl
  have hhead := congrArg List.head? (congrArg Prod.fst hkp)
  simp [wordTreeKEMScheme] at hhead

/-- Joint positive `m = 2` witness linking `wordTreeKEMScheme_correct`, `wordMLSSchedule`,
`populatedCopathTree`, two-epoch `mlsCommitEpoch_group_agreement` for non-sibling receiver
`leafCarol` (`ℓ = 2`, `lcaLevel 0 2 = 1`), and the two-epoch distributional bridge
`eval_mlsCommitEpoch_word_eq`. -/
theorem wordMLS_joint_m2_agreement_and_bridge_witness (n : ℕ)
    (copathSeeds : (k : ℕ) → k < 2 → { s : List Bool // s.length = n })
    (leafSecrets : LeafIndex 2 → { s : List Bool // s.length = n })
    (init0 app0 conf0 oldSec freshSec : { s : List Bool // s.length = n })
    (A : MLSPCSAdversary) :
    let S := wordTreeKEMScheme strictLenEncaps strictLenDecaps strictLenDeriveKP
      xorTwoBitTreeKDF xorTwoBitTreeKDF_len n
    let encCtx (_ : GroupContext Unit Unit Unit) : List Bool := List.replicate n false
    let ctxKDF (k q : List Bool) : List Bool := BitString.listXor k.length [k, q.take k.length]
    let sched := wordMLSSchedule encCtx (fun p c => BitString.listXor p.length [p, c]) ctxKDF
      xorTwoBitTreeKDF id (fun k _ _ => BitString.length_listXor k.length _)
      (fun k _ _ => BitString.length_listXor k.length _) xorTwoBitTreeKDF_len n
      (fun _ => List.length_replicate)
    let t0 := populatedCopathTree S leafAlice copathSeeds leafSecrets
    let senderPriv := applyAddNewPrivate S leafAlice (leafSecrets leafAlice)
    let senderMLS0 : MLSMemberState 2 (List Bool) (List Bool) { s : List Bool // s.length = n }
        Unit Unit Unit := ⟨⟨t0, senderPriv⟩, ⟨(), 0, (), ()⟩, init0, app0, conf0⟩
    let carolMLS0 : MLSMemberState 2 (List Bool) (List Bool) { s : List Bool // s.length = n }
        Unit Unit Unit :=
      ⟨⟨t0, populatedCopathMemberPriv S (by decide : leafAlice ≠ leafCarol) copathSeeds
          leafSecrets⟩, ⟨(), 0, (), ()⟩, init0, app0, conf0⟩
    (∀ {st1 st2 c1 c2 ctx1 ctx2},
      some (st1, c1, ctx1) ∈
        (ProbComp.eval (mlsCommitEpoch S sched (fun _ => ()) (fun _ _ => ()) senderMLS0
          oldSec)).support →
      some (st2, c2, ctx2) ∈
        (ProbComp.eval (mlsCommitEpoch S sched (fun _ => ()) (fun _ _ => ()) st1
          freshSec)).support →
      ∃ carol1 carol2,
        mlsProcessCommit S sched (fun _ => ()) (fun _ _ => ()) carolMLS0 c1.updatePath ctx1 =
          some carol1 ∧
        mlsProcessCommit S sched (fun _ => ()) (fun _ _ => ()) carol1 c2.updatePath ctx2 =
          some carol2 ∧
        carol2.currentAppSecret = st2.currentAppSecret ∧
        carol2.memberState.tree = st2.memberState.tree ∧
        MemberInvariant S carol2.memberState.tree carol2.memberState.priv) ∧
    ProbComp.eval (mlsTreeKEMPCSRealGame 2 strictLenDeriveKP strictLenEncaps xorTwoBitTreeKDF
        (fun p c => BitString.listXor p.length [p, c]) ctxKDF xorTwoBitTreeKDF
        (fun k _ => List.replicate k false) (fun k _ => List.replicate k false) A n) =
      ProbComp.eval (do
        let i0 ← BitString.sampleList n
        let oL ← BitString.sampleList n
        let fL ← BitString.sampleList n
        let cs ← sampleCopathSeeds n 2
        match ← mlsCommitEpoch S sched (fun _ => ()) (fun _ _ => ())
          ⟨⟨populatedCopathTree S leafAlice cs leafSecrets, senderPriv⟩, ⟨(), 0, (), ()⟩,
            ⟨List.ofFn (BitString.ofList n i0), List.length_ofFn⟩, app0, conf0⟩
          ⟨List.ofFn (BitString.ofList n oL), List.length_ofFn⟩ with
        | none => return false
        | some (st1, cOld, _) =>
          match ← mlsCommitEpoch S sched (fun _ => ()) (fun _ _ => ()) st1
            ⟨List.ofFn (BitString.ofList n fL), List.length_ofFn⟩ with
          | none => return false
          | some (nextSt, cNew, _) =>
            A n ⟨i0, st1.initSecret.val, oL, extractPathPublicKeys cOld.updatePath,
              extractUpdatePathEntries
                (populatedCopathTree S leafAlice cs leafSecrets) cOld.updatePath,
              extractPathPublicKeys cNew.updatePath,
              extractUpdatePathEntries st1.memberState.tree cNew.updatePath,
              nextSt.currentConfirmationKey.val, nextSt.initSecret.val,
              nextSt.currentAppSecret.val⟩) := by
  intro S encCtx ctxKDF sched t0 senderPriv senderMLS0 carolMLS0
  have hS : S.Correct := strictLenWordTreeKEMScheme_correct n
  refine ⟨?_, ?_⟩
  · intro st1 st2 c1 c2 ctx1 ctx2 hc1 hc2
    have hact0 := isBlank_populatedCopathTree_leafPos_eq_false S leafAlice leafCarol copathSeeds
      leafSecrets
    have hinv0 := memberInvariant_populatedCopathTree S (by decide : leafAlice ≠ leafCarol)
      copathSeeds leafSecrets
    obtain ⟨⟨carol1, hp1, htr1, hctx1, hinit1, _, _, hinv1⟩, _, _⟩ :=
      mlsCommitEpoch_group_agreement (senderSt := senderMLS0) (memberSt := carolMLS0)
        (fun _ => ()) (fun _ _ => ()) hS rfl rfl rfl
        (by decide : leafAlice ≠ leafCarol) hact0 hinv0 oldSec hc1
    have hcarolLeaf : carol1.memberState.priv.leaf = leafCarol := by
      simp only [mlsProcessCommit, treeKEMProcessCommit, Option.bind_eq_some_iff] at hp1
      obtain ⟨_, htk, hif⟩ := hp1
      split_ifs at htk hif
      simp only [Option.bind_eq_some_iff] at htk
      obtain ⟨_, _, _, _, _, _, hchk⟩ := htk
      split_ifs at hchk
      exact Option.some.inj hif ▸ congrArg (fun x => x.1.priv.leaf) (Option.some.inj hchk).symm
    have hst1Leaf : st1.memberState.priv.leaf = leafAlice ∧
        (st1.memberState.tree.node (leafPos leafCarol)).isBlank = false := by
      supp_cases hc1 [mlsCommitEpoch] with ⟨none | ⟨m1, cm1⟩, htk1, hopt⟩
      · simp [ProbComp.eval_pure] at hopt
      · supp_cases hopt
        obtain ⟨_, _, _, _, rfl, _⟩ := (mem_support_treeKEMCreateCommit_some_iff (S := S)).mp htk1
        exact ⟨rfl, by simpa [applyUpdatePathPublic, senderMLS0, senderPriv, applyAddNewPrivate,
          t0, (by decide : leafPos leafCarol ≠ leafPos leafAlice)] using hact0⟩
    obtain ⟨⟨carol2, hp2, htr2, _, _, happ2, _, hinv2⟩, _, _⟩ :=
      mlsCommitEpoch_group_agreement (fun _ => ()) (fun _ _ => ()) hS htr1 hctx1 hinit1
        (hst1Leaf.1 ▸ hcarolLeaf ▸ (by decide : leafAlice ≠ leafCarol))
        (hcarolLeaf ▸ hst1Leaf.2) hinv1 freshSec hc2
    exact ⟨carol1, carol2, hp1, hp2, happ2, htr2, hinv2⟩
  · rw [eval_mlsCommitEpoch_word_eq _ strictLenDecaps _ _ _ _ _ id xorTwoBitTreeKDF_len
      (fun _ _ _ => BitString.length_listXor _ _) (fun _ _ _ => BitString.length_listXor _ _)
      xorTwoBitTreeKDF_len (fun _ => ()) (fun _ _ => ()) encCtx _ _ () 0 () () leafAlice _
      app0 conf0 (fun cs => populatedCopathTree S leafAlice cs leafSecrets) senderPriv rfl rfl
      (fun cs => isBlank_populatedCopathTree_leafPos_eq_false S leafAlice leafAlice cs leafSecrets)
      (fun cs k hk => populatedCopathTree_copathNode S leafAlice cs leafSecrets k hk) _
      (fun _ => List.length_replicate) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ _ => rfl)]
    exact congrArg ProbComp.eval (congrArg (Bind.bind _) (funext fun _ =>
      congrArg (Bind.bind _) (funext fun _ => congrArg (Bind.bind _) (funext fun _ =>
        congrArg (Bind.bind _) (funext fun _ => congrArg (Bind.bind _) (funext fun
          | none => rfl
          | some (_, _, _) => congrArg (Bind.bind _) (funext fun
              | none => rfl | some (_, _, _) => rfl)))))))

/-! ## 2. Concrete RFC 5869 HKDF-SHA256 MLS Key-Schedule Instantiation -/

private def hkdfExpand32 (prk info : List Byte) : List Byte :=
  (hkdfExpandSHA256 prk info 32).get ((hkdfExpandSHA256_isSome_iff ..).mpr (by decide))

private def encodeToyCtx (ctx : GroupContext (List Byte) (List Byte) (List Byte)) : List Byte :=
  ctx.groupId ++ [⟨ctx.epoch % 256, Nat.mod_lt _ (by decide)⟩] ++
    ctx.treeHash ++ ctx.confirmedTranscriptHash

/-- Toy RFC 5869 `HKDF-SHA256` instantiation of `MLSSchedule` binding `GroupContext` into both
`joinerSecret` (`0x00` label) and `epochSecret` (`0x01` label) via `hkdfExpandSHA256`; this is a
minimal unframed test encoding, not the RFC 9420 `ExpandWithLabel`/`KDFLabel` wire format. -/
private def hkdfMLSSchedule :
    MLSSchedule (List Byte) (GroupContext (List Byte) (List Byte) (List Byte)) where
  extractJoiner prevInit commitSec ctx :=
    hkdfExpand32 (hkdfExtractSHA256 prevInit commitSec) ([0x00] ++ encodeToyCtx ctx)
  extractEpoch joiner ctx := hkdfExpand32 joiner ([0x01] ++ encodeToyCtx ctx)
  deriveApplication epochSec := hkdfExpand32 epochSec [0x02]
  deriveConfirmation epochSec := hkdfExpand32 epochSec [0x03]
  deriveNextInit epochSec := hkdfExpand32 epochSec [0x04]

/-- Kernel-verified concrete RFC 5869 `HKDF-SHA256` MLS key-schedule witness (under the toy
unframed `hkdfMLSSchedule` encoding): `joinerSecret` has 32 bytes, differs from bytewise XOR of
`(prevInit, commitSecret)`, and distinct `GroupContext` epochs produce distinct 32-byte
`joinerSecret`s and `applicationSecret`s. -/
theorem mls_hkdfSHA256_schedule_concrete :
    let prevInit : List Byte := List.replicate 32 0x11
    let commitSec : List Byte := List.replicate 32 0x22
    let ctxA : GroupContext (List Byte) (List Byte) (List Byte) := ⟨[0x01], 1, [0xaa], [0xbb]⟩
    let ctxB : GroupContext (List Byte) (List Byte) (List Byte) := ⟨[0x01], 2, [0xaa], [0xbb]⟩
    let secA := hkdfMLSSchedule.deriveEpoch prevInit commitSec ctxA
    let secB := hkdfMLSSchedule.deriveEpoch prevInit commitSec ctxB
    secA.joinerSecret.length = 32 ∧
    secA.applicationSecret.length = 32 ∧
    secA.joinerSecret ≠ List.replicate 32 0x33 ∧
    secA.joinerSecret ≠ secB.joinerSecret ∧
    secA.applicationSecret ≠ secB.applicationSecret ∧
    secA.applicationSecret ≠ secA.confirmationKey ∧
    secA.applicationSecret ≠ secA.nextInitSecret := by
  decide +kernel

/-! ## 3. Double Ratchet `chainKDF` Advancement and Sensitivity Witnesses -/

private def detCKA : CKA ℕ ℕ ℕ ℕ where
  init := pure (10, 10)
  send s := pure (s + 1, s, s + 5)
  receive r msg := if r = msg then some (r + 1, r + 5) else none

private def toyDRScheme (chainKDF : ℕ → ℕ × ℕ) :
    DoubleRatchetScheme ℕ ℕ ℕ ℕ ℕ ℕ ℕ where
  cka := detCKA
  initRootKey := pure 100
  initChainKey := pure 101
  rootKDF rk ckaKey := ⟨rk + ckaKey, rk + 2 * ckaKey⟩
  chainKDF := chainKDF

private def chainKDF1 (ck : ℕ) : ℕ × ℕ := (ck + 3, ck + 100)
private def chainKDF2 (ck : ℕ) : ℕ × ℕ := (ck + 5, ck + 200)

/-- Positive and sensitivity witness for `DoubleRatchetScheme.asymmetricStep` and `symmetricChain`:
1. `asymmetricStep` genuinely calls `chainKDF` on `rootKDF`'s `initEpochChainKey` (`130`),
   advancing `chainKey` to `133 ≠ 130`, deriving `senderMsgKey = 230`, setting `msgIndex = 1`, and
   agreeing identically between sender and receiver.
2. Subsequent `symmetricChain 2` continues advancing `chainKey` (`133 → 136 → 139`) and derives
   distinct agreeing message keys `[233, 236]`.
3. Replacing ONLY `chainKDF` (`chainKDF1` vs `chainKDF2`) while keeping `cka` and `rootKDF`
   identical changes BOTH `senderChainKey` (`133` vs `135`) and `senderMsgKey` (`230` vs `330`). -/
theorem doubleRatchet_asymmetricStep_exercises_chainKDF :
    let s0 : DoubleRatchetState ℕ ℕ ℕ := ⟨10, 100, 101, 0, 0⟩
    let r0 : DoubleRatchetState ℕ ℕ ℕ := ⟨10, 100, 101, 0, 0⟩
    let S1 := toyDRScheme chainKDF1
    let S2 := toyDRScheme chainKDF2
    let exp1 : ProbComp Bool := do
      let (opt1, rec1) ← S1.asymmetricStep s0 r0
      let (opt2, rec2) ← S2.asymmetricStep s0 r0
      match opt1, opt2 with
      | some (nextS1, nextR1), some _ =>
        let (symS, keysS) := S1.symmetricChain 2 nextS1
        let (symR, keysR) := S1.symmetricChain 2 nextR1
        return decide (
          rec1.senderRootKey = 115 ∧
          rec1.senderChainKey = 133 ∧
          rec1.senderMsgKey = 230 ∧
          rec1.receiverChainKey = some 133 ∧
          rec1.receiverMsgKey = some 230 ∧
          nextS1.msgIndex = 1 ∧
          nextR1.msgIndex = 1 ∧
          keysS = [233, 236] ∧
          keysS = keysR ∧
          symS.chainKey = 139 ∧
          symS.chainKey = symR.chainKey ∧
          rec1.senderChainKey ≠ rec2.senderChainKey ∧
          rec1.senderMsgKey ≠ rec2.senderMsgKey)
      | _, _ => return false
    ProbComp.eval exp1 = PMF.pure true := by
  simp only [toyDRScheme, detCKA, chainKDF1, chainKDF2, DoubleRatchetScheme.asymmetricStep,
    DoubleRatchetScheme.symmetricChain, DoubleRatchetScheme.symmetricStep, ↓reduceIte, pmf_norm]
  rfl

private def detKeyGen (_n : ℕ) : ProbComp (List Bool × List Bool) := pure ([false], [false])
private def detEncaps (_n : ℕ) (_pk : List Bool) : ProbComp (List Bool × List Bool) :=
  pure ([false], [false])

private def checkHeadTrueFS : WordFSAdversary := fun _ view =>
  pure (view.challengeKey == [true])

private def checkHeadTruePCS : WordPCSAdversary := fun _ view =>
  pure (view.challengeKey == [true])

/-- Sensitivity witness for `wordFSRealGame` and `wordPCSRealGame`: keeping `keyGen`, `encaps`,
`rootExtract`, and `expandKDF` fixed and changing ONLY `chainKDF` (`fun _ _ => [true]` vs
`fun _ _ => [false]`) flips both games from `PMF.pure true` to `PMF.pure false`. -/
theorem wordFS_wordPCS_realGames_depend_on_chainKDF :
    ProbComp.eval (wordFSRealGame detKeyGen detEncaps (fun _ _ => [false]) (fun _ _ => [false])
      (fun _ _ => [true]) checkHeadTrueFS 1) = PMF.pure true ∧
    ProbComp.eval (wordFSRealGame detKeyGen detEncaps (fun _ _ => [false]) (fun _ _ => [false])
      (fun _ _ => [false]) checkHeadTrueFS 1) = PMF.pure false ∧
    ProbComp.eval (wordPCSRealGame detKeyGen detEncaps (fun _ _ => [false]) (fun _ _ => [false])
      (fun _ _ => [true]) checkHeadTruePCS 1) = PMF.pure true ∧
    ProbComp.eval (wordPCSRealGame detKeyGen detEncaps (fun _ _ => [false]) (fun _ _ => [false])
      (fun _ _ => [false]) checkHeadTruePCS 1) = PMF.pure false := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [wordFSRealGame, wordPCSRealGame, wordChainKDF, detKeyGen, detEncaps,
      checkHeadTrueFS, checkHeadTruePCS, pmf_norm, PMF.map, PMF.bind_const]

/-- External-caller liveness and soundness witness for `pcsKeyRecoveryExperiment`: a reject-all
Double Ratchet awards `PMF.pure true` (`Game.succProbability = 1`) to every adversary, whereas on
a correct KEM Double Ratchet an incorrect guess yields `PMF.pure false` (`Game.succProbability = 0`)
and the matching guess yields `PMF.pure true`. -/
theorem pcsKeyRecoveryExperiment_rejectAll_and_correctKEM
    (A : PCSLeakage Unit Unit Unit (List Bool) (List Bool) → ProbComp (List Bool)) :
    let rejectAll : DoubleRatchetScheme Unit Unit Unit Unit (List Bool) (List Bool) (List Bool) :=
      ⟨⟨pure ((), ()), fun _ => pure ((), (), ()), fun _ _ => none⟩,
        pure [], pure [], fun _ _ => ⟨[], []⟩, fun _ => ([], [])⟩
    let drKEM : KEM Bool Bool Bool Bool :=
      ⟨pure (true, true), fun pk => pure (pk, true),
        fun sk ct => if sk = ct then some true else none⟩
    let honestKEM := DoubleRatchetScheme.ofKEM drKEM (pure false) (pure false)
      (fun _ k => ⟨k, k⟩) (fun ck => (ck, ck))
    ProbComp.eval (pcsKeyRecoveryExperiment rejectAll A) = PMF.pure true ∧
    Game.succProbability (ProbComp.eval (pcsKeyRecoveryExperiment rejectAll A)) = 1 ∧
    ProbComp.eval (pcsKeyRecoveryExperiment honestKEM (fun _ => pure false)) = PMF.pure false ∧
    ProbComp.eval (pcsKeyRecoveryExperiment honestKEM (fun _ => pure true)) = PMF.pure true := by
  intro rejectAll drKEM honestKEM
  have hrej : ProbComp.eval (pcsKeyRecoveryExperiment rejectAll A) = PMF.pure true :=
    eval_pcsKeyRecoveryExperiment_of_receive_none (fun _ _ => rfl) A
  have hkem : drKEM.Correct := fun ⟨_, _⟩ hks ⟨_, _⟩ hck => by
    supp_cases hks [drKEM]
    supp_cases hck [drKEM]
    rfl
  refine ⟨hrej, by rw [hrej, Game.succProbability]; simp, ?_, ?_⟩
  · rw [eval_pcsKeyRecoveryExperiment_ofKEM hkem]
    simp only [drKEM, pmf_norm, Bool.false_eq_true, decide_false]
  · rw [eval_pcsKeyRecoveryExperiment_ofKEM hkem]
    simp only [drKEM, pmf_norm, decide_true]

end CslibFrontierTests.Crypto.Messaging
