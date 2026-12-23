/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.Hybrid
public import CslibFrontier.Crypto.Computational.PseudorandomFunction
public import CslibFrontier.Crypto.Primitives.MerkleIndex
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Crypto.Game.UniformListGuess
import CslibFrontier.Crypto.Protocols.Messaging.Common
import CslibFrontier.Probability.BitString.List.Xor
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# TreeKEM and Continuous Group Key Agreement (`CGKA`)

TreeKEM public ratchet trees (`PublicRatchetTree`) separated from per-member private direct-path
state (`MemberPrivateState`, `MemberState`), subtree resolution, direct-path / copath indexing
(reusing `Cslib.Crypto.merkleSibling` from `CslibFrontier.Crypto.Primitives.MerkleIndex`),
`UpdatePath.pathPublicKeys` validation and public-tree installation, stateful commit creation and
processing, per-member invariant preservation across `Update`, `Add`, `Remove`, and incoming
commits, multi-member group-key agreement consistency, the word-level `wordTreeKEMScheme`
instantiation bridging typed commits to the computational game, and a passive fixed-height-`m`
iterated-path-secret PCS healing step (`treeKEM_passivePCSHealing_step`) after [RFC9420] and
[AlwenCorettiDodisTse2020].

Scope: correctness, state synchronization, and invariant preservation are proved on typed complete
height-`h` binary trees (`TreeKEMScheme`, `PublicRatchetTree`, `MemberPrivateState`, `MemberState`,
`2 ^ h` leaves), where the public ratchet tree stores only node public keys (or blanks) and each
member stores private secrets exclusively along its own direct path. Processing a commit reads and
applies `UpdatePath.pathPublicKeys` across the sender's direct path, checks public-key consistency
on shared ancestors, updates the receiver's shared-ancestor private keys, and returns the updated
`MemberState` alongside the derived `commitSecret`. The word-level `wordTreeKEMScheme`
instantiates `TreeKEMScheme` on `n`-bit secrets with KEM-OTP copath encryption and `treeKDF`
path-secret / commit-secret derivation (`wordTreeKEMScheme_correct`). The computational theorem
`treeKEM_passivePCSHealing_step` is an **intermediate step** toward TreeKEM / CGKA post-compromise
security: it fixes the tree height `m`, models passive epoch-boundary compromise of the updating
leaf's prior secret `leakedOldLeaf` and prior copath ciphertexts under persistent uncompromised
singleton-resolution height-`m` copath KEM public keys, followed by one uncorrupted healing commit
encrypting `wordPathSecret treeKDF freshLeaf (k + 1)` at each copath level `k < m` and deriving
`commitSecret = treeKDF (wordPathSecret treeKDF freshLeaf m) [true, false]`
(`eval_twoEpoch_wordTreeKEM_eq`). Fresh direct-path public keys `pathPublicKeys` in the adversary
view (which would require key-derivation pseudorandomness beyond `KEMINDCPA`), non-singleton copath
resolutions in the computational game, dynamic left-balanced tree growth, adaptive malicious
proposals, an active delivery service, and HPKE authenticated metadata remain out of scope.

## Main definitions

* `Cslib.Crypto.Protocols.Messaging.TreeKEM.LeafIndex`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.NodePos`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.directNode`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.copathNode`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.lcaLevel`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.isAncestor`: ratchet-tree coordinates and LCA level.
* `Cslib.Crypto.Protocols.Messaging.TreeKEM.PublicTreeNode`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.PublicRatchetTree`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.resolution`: public ratchet trees (public keys only)
  and subtree resolution.
* `Cslib.Crypto.Protocols.Messaging.TreeKEM.NodeSecret`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.MemberPrivateState`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.MemberState`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.MemberInvariant`: per-member direct-path private state
  and consistency invariant against a public ratchet tree.
* `Cslib.Crypto.Protocols.Messaging.TreeKEM.TreeKEMScheme`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.UpdatePath`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.TreeCommit`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.applyUpdatePathPublic`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.applyUpdatePublic`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.applyUpdateSenderPrivate`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.applyUpdateReceiverPrivate`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.checkSharedPathPublicKeys`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.applyAddPublic`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.applyAddNewPrivate`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.applyAddExistingPrivate`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.applyRemovePublic`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.applyRemovePrivate`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.treeKEMCreateCommit`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.treeKEMProcessCommit`: typed stateful TreeKEM
  operations.
* `Cslib.Crypto.Protocols.Messaging.TreeKEM.wordPathSecret`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.wordTreeKEMScheme`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.populatedCopathTree`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.CopathEntry`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.TreeKEMPCSView`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.TreeKEMPCSAdversary`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.sampleCopathHealingPair`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.treeKEMPCSRealGame`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.treeKEMPCSIdealGame`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.treeKEMHybridToKEMDistinguisher`: word-level
  iterated-path-secret TreeKEM instance, structured PCS view, games, and KEM hybrid reduction.

## Main results

* `Cslib.Crypto.Protocols.Messaging.TreeKEM.mem_resolution_spec`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.exists_mem_resolution_of_active_leaf`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.applyRemovePublic_excludes_from_resolution`: resolution
  soundness, active-leaf coverage, and removed-member exclusion.
* `Cslib.Crypto.Protocols.Messaging.TreeKEM.memberInvariant_applyUpdateSender`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.memberInvariant_applyAddNew`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.memberInvariant_applyAddExisting`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.memberInvariant_applyRemove`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.treeKEM_processCommit_preserves_invariant`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.treeKEM_group_key_agreement`: per-member invariant
  preservation and stateful multi-member group-key and public-tree agreement.
* `Cslib.Crypto.Protocols.Messaging.TreeKEM.wordTreeKEMScheme_correct`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.eval_twoEpoch_wordTreeKEM_eq`: word-level TreeKEM
  correctness and two-epoch typed-to-word distributional bridge.
* `Cslib.Crypto.Protocols.Messaging.TreeKEM.isPPTOn_sampleCopathHealingPair`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.isPPT_treeKEMHybridToKEMDistinguisher`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.treeKEM_passivePCSHealing_step`: certified PPT
  reductions and passive fixed-height-`m` iterated-path-secret TreeKEM PCS healing step under
  `Encryption.KEMINDCPA` and `PseudorandomFunctionOver`.

## References

* [R. Barnes et al., *The Messaging Layer Security (MLS) Protocol*][RFC9420], RFC 9420.
* [J. Alwen, S. Coretti, Y. Dodis, Y. Tselekounis, *Security Analysis and Improvements for the
  IETF MLS Standard for Group Messaging*][AlwenCorettiDodisTse2020], CRYPTO 2020.
-/

public section

namespace Cslib.Crypto.Protocols.Messaging.TreeKEM

open Cslib.Crypto Cslib.Crypto.Encryption Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.Messaging
open scoped NNReal

/-! ### Ratchet Tree Coordinates, Direct Path, Copath, and LCA -/

@[expose] section TreeKEMCoords

/-- Index of a group member's leaf in a height-`h` binary ratchet tree (`2 ^ h` leaves). -/
@[ext]
structure LeafIndex (h : ℕ) where
  /-- Zero-based leaf index (`0 ≤ val < 2 ^ h`). -/
  val : ℕ
  /-- Upper bound ensuring the leaf lies inside the height-`h` tree. -/
  isLt : val < 2 ^ h
  deriving DecidableEq

scoped grind_pattern LeafIndex.isLt => self.val

/-- Position of a node in a complete binary ratchet tree of height `h`, given by its `level`
(`0` at leaves, `h` at root) and level-relative `offset < 2 ^ (h - level)`. -/
@[ext]
structure NodePos (h : ℕ) where
  /-- Height above the leaf layer (`0 ≤ level ≤ h`). -/
  level : ℕ
  /-- Zero-based horizontal index at `level` (`0 ≤ offset < 2 ^ (h - level)`). -/
  offset : ℕ
  /-- Level does not exceed the tree height `h`. -/
  level_le : level ≤ h
  /-- Offset is within the `2 ^ (h - level)` nodes at `level`. -/
  offset_lt : offset < 2 ^ (h - level)
  deriving DecidableEq

end TreeKEMCoords

scoped grind_pattern NodePos.level_le => self.level
scoped grind_pattern NodePos.offset_lt => self.offset

/-- Leaf position at level `0` corresponding to `ℓ : LeafIndex h`. -/
@[expose] def leafPos {h : ℕ} (ℓ : LeafIndex h) : NodePos h :=
  ⟨0, ℓ.val, Nat.zero_le h, by simpa using ℓ.isLt⟩

/-- Unique root position `(h, 0)` of a height-`h` ratchet tree. -/
@[expose] def rootPos (h : ℕ) : NodePos h := ⟨h, 0, le_rfl, by simp⟩

/-- Level of `leafPos ℓ` is `0`. -/
@[simp, scoped grind =]
theorem leafPos_level {h : ℕ} (ℓ : LeafIndex h) : (leafPos ℓ).level = 0 := by rfl

/-- Offset of `leafPos ℓ` is `ℓ.val`. -/
@[simp, scoped grind =]
theorem leafPos_offset {h : ℕ} (ℓ : LeafIndex h) : (leafPos ℓ).offset = ℓ.val := by rfl

/-- Parent position of a non-root node `p` (`p.level < h`). -/
@[expose] def parent {h : ℕ} (p : NodePos h) (hp : p.level < h) : NodePos h :=
  ⟨p.level + 1, p.offset / 2, hp, by
    have hlt := p.offset_lt
    rw [show h - p.level = (h - (p.level + 1)) + 1 by omega, Nat.pow_succ] at hlt
    exact Nat.div_lt_of_lt_mul (by omega)⟩

/-- Sibling position of a non-root node `p` (`p.level < h`), using `Cslib.Crypto.merkleSibling`. -/
@[expose] def sibling {h : ℕ} (p : NodePos h) (hp : p.level < h) : NodePos h :=
  ⟨p.level, merkleSibling p.offset, p.level_le, merkleSibling_lt hp p.offset_lt⟩

/-- Left child of an interior node `p` (`0 < p.level`). -/
@[expose] def leftChild {h : ℕ} (p : NodePos h) (hp : 0 < p.level) : NodePos h :=
  ⟨p.level - 1, 2 * p.offset, by have := p.level_le; omega, by
    have hle := p.level_le
    have hlt : 2 * p.offset + 1 < 2 ^ (h - (p.level - 1)) := by
      have hsub : p.level - 1 + 1 = p.level := by omega
      exact two_mul_lt_pow_sub (h := h) (l := p.level - 1) (by omega) (hsub ▸ p.offset_lt)
    omega⟩

/-- Right child of an interior node `p` (`0 < p.level`). -/
@[expose] def rightChild {h : ℕ} (p : NodePos h) (hp : 0 < p.level) : NodePos h :=
  ⟨p.level - 1, 2 * p.offset + 1, by have := p.level_le; omega, by
    have hle := p.level_le
    have hsub : p.level - 1 + 1 = p.level := by omega
    exact two_mul_lt_pow_sub (h := h) (l := p.level - 1) (by omega) (hsub ▸ p.offset_lt)⟩

/-- Node at level `k ≤ h` on the direct path from leaf `ℓ` to the root. -/
@[expose] def directNode {h : ℕ} (ℓ : LeafIndex h) (k : ℕ) (hk : k ≤ h) : NodePos h :=
  ⟨k, ℓ.val / 2 ^ k, hk, div_two_pow_lt ℓ.isLt⟩

/-- Node at level `k < h` on the copath of leaf `ℓ` (sibling of `directNode ℓ k`). -/
@[expose] def copathNode {h : ℕ} (ℓ : LeafIndex h) (k : ℕ) (hk : k < h) : NodePos h :=
  sibling (directNode ℓ k (Nat.le_of_lt hk)) hk

/-- Level of `directNode ℓ k hk` is `k`. -/
@[simp, scoped grind =]
theorem directNode_level {h : ℕ} (ℓ : LeafIndex h) (k : ℕ) (hk : k ≤ h) :
    (directNode ℓ k hk).level = k := by rfl

/-- Offset of `directNode ℓ k hk` is `ℓ.val / 2 ^ k`. -/
@[simp, scoped grind =]
theorem directNode_offset {h : ℕ} (ℓ : LeafIndex h) (k : ℕ) (hk : k ≤ h) :
    (directNode ℓ k hk).offset = ℓ.val / 2 ^ k := by rfl

/-- Level of `copathNode ℓ k hk` is `k`. -/
@[simp, scoped grind =]
theorem copathNode_level {h : ℕ} (ℓ : LeafIndex h) (k : ℕ) (hk : k < h) :
    (copathNode ℓ k hk).level = k := by rfl

/-- Offset of `copathNode ℓ k hk` is `merkleSibling (ℓ.val / 2 ^ k)`. -/
@[simp, scoped grind =]
theorem copathNode_offset {h : ℕ} (ℓ : LeafIndex h) (k : ℕ) (hk : k < h) :
    (copathNode ℓ k hk).offset = merkleSibling (ℓ.val / 2 ^ k) := by rfl

/-- Level `0` of `directNode ℓ` is `leafPos ℓ`. -/
@[simp, scoped grind =]
theorem directNode_zero {h : ℕ} (ℓ : LeafIndex h) :
    directNode ℓ 0 (Nat.zero_le h) = leafPos ℓ := by ext <;> simp

/-- Level `h` of `directNode ℓ` is `rootPos h`. -/
@[simp, scoped grind =]
theorem directNode_top {h : ℕ} (ℓ : LeafIndex h) : directNode ℓ h le_rfl = rootPos h :=
  NodePos.ext rfl (by simp [rootPos, Nat.div_eq_of_lt ℓ.isLt])

/-- The parent of `directNode ℓ k` is `directNode ℓ (k + 1)`. -/
@[simp, scoped grind =]
theorem parent_directNode {h : ℕ} (ℓ : LeafIndex h) (k : ℕ) (hk : k < h) :
    parent (directNode ℓ k (Nat.le_of_lt hk)) hk = directNode ℓ (k + 1) hk :=
  NodePos.ext rfl (by simp [parent, Nat.div_div_eq_div_mul, Nat.pow_succ])

/-- Direct path of leaf `ℓ` from level `0` up to level `h` (length `h + 1`). -/
@[expose] def directPath {h : ℕ} (ℓ : LeafIndex h) : List (NodePos h) :=
  List.ofFn fun i : Fin (h + 1) => directNode ℓ i.val (Nat.lt_succ_iff.mp i.isLt)

/-- Copath of leaf `ℓ` from level `0` up to level `h - 1` (length `h`). -/
@[expose] def copath {h : ℕ} (ℓ : LeafIndex h) : List (NodePos h) :=
  List.ofFn fun i : Fin h => copathNode ℓ i.val i.isLt

/-- Length of `directPath ℓ` is `h + 1`. -/
@[simp, scoped grind =]
theorem length_directPath {h : ℕ} (ℓ : LeafIndex h) : (directPath ℓ).length = h + 1 := by
  simp [directPath]

/-- Length of `copath ℓ` is `h`. -/
@[simp, scoped grind =]
theorem length_copath {h : ℕ} (ℓ : LeafIndex h) : (copath ℓ).length = h := by simp [copath]

/-- `anc` is an ancestor of (or equal to) `desc` in the height-`h` binary tree. -/
@[expose] def isAncestor {h : ℕ} (anc desc : NodePos h) : Prop :=
  desc.level ≤ anc.level ∧ desc.offset / 2 ^ (anc.level - desc.level) = anc.offset

instance {h : ℕ} (anc desc : NodePos h) : Decidable (isAncestor anc desc) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Ancestry is reflexive. -/
@[simp, scoped grind .]
theorem isAncestor_refl {h : ℕ} (p : NodePos h) : isAncestor p p := ⟨le_rfl, by simp⟩

/-- Ancestry is transitive. -/
theorem isAncestor_trans {h : ℕ} {a b c : NodePos h}
    (hab : isAncestor a b) (hbc : isAncestor b c) : isAncestor a c := by
  refine ⟨hbc.1.trans hab.1, ?_⟩
  have hle₁ := hab.1
  have hle₂ := hbc.1
  rw [show a.level - c.level = (b.level - c.level) + (a.level - b.level) by omega,
    Nat.pow_add, ← Nat.div_div_eq_div_mul, hbc.2, hab.2]

private theorem isAncestor_children {h : ℕ} {p : NodePos h} (hp : 0 < p.level) :
    isAncestor p (leftChild p hp) ∧ isAncestor p (rightChild p hp) := by
  have hsub : p.level - (p.level - 1) = 1 := by omega
  exact ⟨⟨by simp [leftChild], by simp [leftChild, hsub]⟩,
    ⟨by simp [rightChild], by simp only [rightChild, hsub, Nat.pow_one]; omega⟩⟩

/-- Every node on `directPath ℓ` is an ancestor of `leafPos ℓ`. -/
theorem isAncestor_directNode_leafPos {h : ℕ} (ℓ : LeafIndex h) (k : ℕ) (hk : k ≤ h) :
    isAncestor (directNode ℓ k hk) (leafPos ℓ) := ⟨Nat.zero_le k, by simp⟩

/-- Any ancestor `p` of `leafPos ℓ` equals `directNode ℓ p.level p.level_le`. -/
theorem eq_directNode_of_isAncestor_leafPos {h : ℕ} {p : NodePos h} {ℓ : LeafIndex h}
    (hanc : isAncestor p (leafPos ℓ)) : p = directNode ℓ p.level p.level_le :=
  NodePos.ext rfl (by simpa [isAncestor] using hanc.2.symm)

/-- Every strict descendant of an interior node `p` lies in `leftChild p` or `rightChild p`. -/
theorem isAncestor_child_of_lt {h : ℕ} {p desc : NodePos h} (hp : 0 < p.level)
    (hanc : isAncestor p desc) (hlt : desc.level < p.level) :
    isAncestor (leftChild p hp) desc ∨ isAncestor (rightChild p hp) desc := by
  have hdiv : (desc.offset / 2 ^ (p.level - 1 - desc.level)) / 2 = p.offset := by
    rw [Nat.div_div_eq_div_mul, show 2 ^ (p.level - 1 - desc.level) * 2 =
      2 ^ (p.level - desc.level) by rw [show p.level - desc.level =
        (p.level - 1 - desc.level) + 1 by omega, Nat.pow_succ], hanc.2]
  set q := desc.offset / 2 ^ (p.level - 1 - desc.level)
  rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
  · refine Or.inl ⟨by simp [leftChild]; omega, ?_⟩
    exact show q = 2 * p.offset by omega
  · refine Or.inr ⟨by simp [rightChild]; omega, ?_⟩
    exact show q = 2 * p.offset + 1 by omega

/-- Highest level `< m` at which `x` and `y` differ in binary prefix. -/
@[expose] def lcaLevelAux (x y : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if x / 2 ^ k = y / 2 ^ k then lcaLevelAux x y k else k

private theorem lcaLevelAux_spec (x y : ℕ) :
    ∀ m, x ≠ y → x / 2 ^ m = y / 2 ^ m →
      let k := lcaLevelAux x y m
      k < m ∧ x / 2 ^ k ≠ y / 2 ^ k ∧ ∀ j, k < j → j ≤ m → x / 2 ^ j = y / 2 ^ j
  | 0, hne, h0 => absurd (by simpa using h0) hne
  | m + 1, hne, htop => by
    by_cases heq : x / 2 ^ m = y / 2 ^ m
    · simp only [lcaLevelAux, ite_eq_left heq]
      obtain ⟨hlt, hneq, hgt⟩ := lcaLevelAux_spec x y m hne heq
      exact ⟨Nat.lt_succ_of_lt hlt, hneq, fun j hj hjm => (Nat.eq_or_lt_of_le hjm).elim
        (fun h => h ▸ htop) (fun h => hgt j hj (Nat.lt_succ_iff.mp h))⟩
    · simp only [lcaLevelAux, ite_eq_right heq]
      exact ⟨Nat.lt_succ_self m, heq, fun j hj hjm => (show j = m + 1 by omega) ▸ htop⟩

/-- Highest level `< h` where distinct leaves `ℓ₁, ℓ₂` have distinct direct-path nodes. -/
@[expose] def lcaLevel {h : ℕ} (ℓ₁ ℓ₂ : LeafIndex h) : ℕ := lcaLevelAux ℓ₁.val ℓ₂.val h

private theorem lcaLevel_spec {h : ℕ} {ℓ₁ ℓ₂ : LeafIndex h} (hne : ℓ₁ ≠ ℓ₂) :
    let k := lcaLevel ℓ₁ ℓ₂
    k < h ∧ ℓ₁.val / 2 ^ k ≠ ℓ₂.val / 2 ^ k ∧
    ∀ j, k < j → j ≤ h → ℓ₁.val / 2 ^ j = ℓ₂.val / 2 ^ j :=
  lcaLevelAux_spec ℓ₁.val ℓ₂.val h (fun hv => hne (LeafIndex.ext hv))
    (by rw [Nat.div_eq_of_lt ℓ₁.isLt, Nat.div_eq_of_lt ℓ₂.isLt])

/-- `lcaLevel ℓ₁ ℓ₂ < h` whenever `ℓ₁ ≠ ℓ₂`. -/
theorem lcaLevel_lt {h : ℕ} {ℓ₁ ℓ₂ : LeafIndex h} (hne : ℓ₁ ≠ ℓ₂) : lcaLevel ℓ₁ ℓ₂ < h :=
  (lcaLevel_spec hne).1

/-- At `k = lcaLevel ℓ₁ ℓ₂`, leaf `ℓ₂`'s direct-path node equals leaf `ℓ₁`'s copath node. -/
theorem directNode_eq_copathNode_lcaLevel {h : ℕ} {ℓ₁ ℓ₂ : LeafIndex h} (hne : ℓ₁ ≠ ℓ₂) :
    directNode ℓ₂ (lcaLevel ℓ₁ ℓ₂) (Nat.le_of_lt (lcaLevel_lt hne)) =
      copathNode ℓ₁ (lcaLevel ℓ₁ ℓ₂) (lcaLevel_lt hne) := by
  obtain ⟨hlt, hneq, hgt⟩ := lcaLevel_spec hne
  have hdiv : (ℓ₁.val / 2 ^ lcaLevel ℓ₁ ℓ₂) / 2 = (ℓ₂.val / 2 ^ lcaLevel ℓ₁ ℓ₂) / 2 := by
    simpa [Nat.div_div_eq_div_mul, Nat.pow_succ] using hgt _ (Nat.lt_succ_self _) hlt
  refine NodePos.ext rfl ?_
  simp only [directNode_offset, copathNode_offset, merkleSibling]
  generalize ℓ₁.val / 2 ^ lcaLevel ℓ₁ ℓ₂ = a at hdiv hneq ⊢
  generalize ℓ₂.val / 2 ^ lcaLevel ℓ₁ ℓ₂ = b at hdiv hneq ⊢
  split_ifs <;> omega

/-- For distinct leaves `ℓ₁ ≠ ℓ₂` and any level `j ≤ h`, their direct-path nodes at level `j`
coincide if and only if `lcaLevel ℓ₁ ℓ₂ < j`. -/
theorem directNode_eq_iff_lcaLevel_lt {h : ℕ} {ℓ₁ ℓ₂ : LeafIndex h} (hne : ℓ₁ ≠ ℓ₂)
    {j : ℕ} (hj : j ≤ h) :
    directNode ℓ₁ j hj = directNode ℓ₂ j hj ↔ lcaLevel ℓ₁ ℓ₂ < j := by
  obtain ⟨_, hneq, hgt⟩ := lcaLevel_spec hne
  constructor
  · intro heq
    by_contra hle
    have hjk : j ≤ lcaLevel ℓ₁ ℓ₂ := Nat.le_of_not_lt hle
    have hoff : ℓ₁.val / 2 ^ j = ℓ₂.val / 2 ^ j := congrArg NodePos.offset heq
    apply hneq
    rw [show lcaLevel ℓ₁ ℓ₂ = j + (lcaLevel ℓ₁ ℓ₂ - j) by omega, Nat.pow_add,
      ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hoff]
  · intro hlt
    exact NodePos.ext rfl (hgt j hlt hj)

/-! ### Public Ratchet Tree, Resolution, and Per-Member Private State -/

@[expose] section TreeNodes

/-- A single node in a public TreeKEM ratchet tree: either populated with a public key (`some pk`)
or blank (`none`). Private secrets are never stored in the public tree. -/
structure PublicTreeNode (PK : Type) where
  /-- Populated node public key, or `none` if the node is blank. -/
  publicKey : Option PK
  deriving DecidableEq

/-- Blank public ratchet-tree node (`publicKey = none`). -/
def PublicTreeNode.blank {PK : Type} : PublicTreeNode PK := ⟨none⟩

/-- Whether a public ratchet-tree node is blank. -/
def PublicTreeNode.isBlank {PK : Type} (n : PublicTreeNode PK) : Bool :=
  n.publicKey.isNone

/-- `PublicTreeNode.blank` is blank. -/
@[simp, scoped grind =]
theorem PublicTreeNode.isBlank_blank {PK : Type} :
    (PublicTreeNode.blank (PK := PK)).isBlank = true := by rfl

/-- A populated public node is not blank. -/
@[simp, scoped grind =]
theorem PublicTreeNode.isBlank_some {PK : Type} (pk : PK) :
    (PublicTreeNode.mk (some pk)).isBlank = false := by rfl

/-- Complete binary public ratchet tree of height `h` assigning a `PublicTreeNode PK` (public key
only, or blank) to each `NodePos h`. -/
structure PublicRatchetTree (h : ℕ) (PK : Type) where
  /-- Lookup function returning the public node stored at position `p`. -/
  node : NodePos h → PublicTreeNode PK

/-- Private key material held locally by a member for a populated node on its own direct path. -/
structure NodeSecret (SK Secret : Type) where
  /-- Path secret from which this node's key pair was derived. -/
  pathSecret : Secret
  /-- Secret decryption key derived from `pathSecret`. -/
  secretKey : SK
  deriving DecidableEq

end TreeNodes

/-- Private TreeKEM state owned by a single group member `leaf`: stores only secret material along
`leaf`'s own direct path (`0 ≤ k ≤ h`), never any other member's keys. -/
structure MemberPrivateState (h : ℕ) (SK Secret : Type) where
  /-- Leaf index owned by this member. -/
  leaf : LeafIndex h
  /-- Local private key material at level `k ≤ h` on `leaf`'s direct path (`none` if blank). -/
  directSecret : (k : ℕ) → k ≤ h → Option (NodeSecret SK Secret)

/-- Full local TreeKEM state of a single group member: its copy of the public ratchet tree paired
with its own direct-path private state. -/
structure MemberState (h : ℕ) (PK SK Secret : Type) where
  /-- Shared public ratchet tree (public keys and blanks only). -/
  tree : PublicRatchetTree h PK
  /-- Member's own leaf index and private direct-path secrets. -/
  priv : MemberPrivateState h SK Secret

section Resolution

variable {h : ℕ} {PK : Type}

/-- Recursive helper computing the resolution of a node at level `lvl`. -/
@[expose] def resolutionAux (tree : PublicRatchetTree h PK) :
    ∀ lvl, (p : NodePos h) → p.level = lvl → List (NodePos h)
  | 0, p, _ => if (tree.node p).isBlank then [] else [p]
  | k + 1, p, hp =>
    if (tree.node p).isBlank then
      let hpos : 0 < p.level := by omega
      resolutionAux tree k (leftChild p hpos) (by simp [leftChild, hp]) ++
      resolutionAux tree k (rightChild p hpos) (by simp [rightChild, hp])
    else [p]

/-- Resolution of node `p` in `tree` (after [RFC9420]). -/
@[expose] def resolution (tree : PublicRatchetTree h PK) (p : NodePos h) : List (NodePos h) :=
  resolutionAux tree p.level p rfl

private theorem resolutionAux_of_isBlank_false (tree : PublicRatchetTree h PK) :
    ∀ lvl (p : NodePos h) (hp : p.level = lvl), (tree.node p).isBlank = false →
      resolutionAux tree lvl p hp = [p]
  | 0, _, _, hnb => by simp [resolutionAux, hnb]
  | _ + 1, _, _, hnb => by simp [resolutionAux, hnb]

/-- The resolution of any non-blank node `p` is the singleton `[p]`. -/
@[simp, scoped grind =]
theorem resolution_of_isBlank_false (tree : PublicRatchetTree h PK) {p : NodePos h}
    (hnb : (tree.node p).isBlank = false) :
    resolution tree p = [p] :=
  resolutionAux_of_isBlank_false tree p.level p rfl hnb

private theorem mem_resolutionAux_spec (tree : PublicRatchetTree h PK) :
    ∀ lvl (p : NodePos h) (hp : p.level = lvl) (q : NodePos h),
      q ∈ resolutionAux tree lvl p hp → (tree.node q).isBlank = false ∧ isAncestor p q
  | 0, p, _, q, hq => by
    simp only [resolutionAux] at hq
    split_ifs at hq with hb
    · cases hq
    · obtain rfl := List.mem_singleton.mp hq
      exact ⟨Bool.eq_false_iff.mpr hb, isAncestor_refl q⟩
  | k + 1, p, hp, q, hq => by
    simp only [resolutionAux] at hq
    split_ifs at hq with hb
    · rcases List.mem_append.mp hq with hL | hR
      · obtain ⟨hnb, ha⟩ := mem_resolutionAux_spec tree k _ _ q hL
        exact ⟨hnb, isAncestor_trans (isAncestor_children (p := p) (by omega)).1 ha⟩
      · obtain ⟨hnb, ha⟩ := mem_resolutionAux_spec tree k _ _ q hR
        exact ⟨hnb, isAncestor_trans (isAncestor_children (p := p) (by omega)).2 ha⟩
    · obtain rfl := List.mem_singleton.mp hq
      exact ⟨Bool.eq_false_iff.mpr hb, isAncestor_refl q⟩

/-- **Resolution soundness**: every `q ∈ resolution tree p` is non-blank and in `p`'s subtree. -/
theorem mem_resolution_spec (tree : PublicRatchetTree h PK) {p q : NodePos h}
    (hq : q ∈ resolution tree p) : (tree.node q).isBlank = false ∧ isAncestor p q :=
  mem_resolutionAux_spec tree p.level p rfl q hq

private theorem exists_mem_resolutionAux_of_active (tree : PublicRatchetTree h PK)
    (ℓ : LeafIndex h) (hact : (tree.node (leafPos ℓ)).isBlank = false) :
    ∀ lvl (p : NodePos h) (hp : p.level = lvl),
      isAncestor p (leafPos ℓ) → ∃ q ∈ resolutionAux tree lvl p hp, isAncestor q (leafPos ℓ)
  | 0, p, hp, hanc => by
    obtain rfl : p = leafPos ℓ := by simpa [hp] using eq_directNode_of_isAncestor_leafPos hanc
    exact ⟨leafPos ℓ, by simp [resolutionAux, hact], isAncestor_refl _⟩
  | k + 1, p, hp, hanc => by
    simp only [resolutionAux]
    split_ifs with hb
    · rcases isAncestor_child_of_lt (by omega : 0 < p.level) hanc (by simp [hp]) with hL | hR
      · obtain ⟨q, hq, ha⟩ :=
          exists_mem_resolutionAux_of_active tree ℓ hact k _ (by simp [leftChild, hp]) hL
        exact ⟨q, List.mem_append_left _ hq, ha⟩
      · obtain ⟨q, hq, ha⟩ :=
          exists_mem_resolutionAux_of_active tree ℓ hact k _ (by simp [rightChild, hp]) hR
        exact ⟨q, List.mem_append_right _ hq, ha⟩
    · exact ⟨p, List.mem_singleton_self _, hanc⟩

/-- **Resolution coverage**: every active leaf `ℓ` under `p` has a populated ancestor in
`resolution tree p`. -/
theorem exists_mem_resolution_of_active_leaf (tree : PublicRatchetTree h PK) {ℓ : LeafIndex h}
    (hact : (tree.node (leafPos ℓ)).isBlank = false) {p : NodePos h}
    (hanc : isAncestor p (leafPos ℓ)) : ∃ q ∈ resolution tree p, isAncestor q (leafPos ℓ) :=
  exists_mem_resolutionAux_of_active tree ℓ hact p.level p rfl hanc

/-- **Removed-leaf exclusion**: if `directPath ℓ` is all blank, no node in `resolution tree p` is
an ancestor of `leafPos ℓ`. -/
theorem not_isAncestor_mem_resolution_of_blank_directPath (tree : PublicRatchetTree h PK)
    {ℓ : LeafIndex h} (hblank : ∀ k (hk : k ≤ h), (tree.node (directNode ℓ k hk)).isBlank = true)
    (p q : NodePos h) (hq : q ∈ resolution tree p) : ¬ isAncestor q (leafPos ℓ) := fun hanc => by
  have hnb := (mem_resolution_spec tree hq).1
  rw [eq_directNode_of_isAncestor_leafPos hanc, hblank q.level q.level_le] at hnb
  cases hnb

end Resolution

/-! ### TreeKEM Operations, Per-Member Invariants, and Stateful Group-Key Agreement -/

/-- Cryptographic primitives parameterizing a TreeKEM protocol (after [RFC9420]). -/
structure TreeKEMScheme (PK SK CT Secret : Type) where
  /-- Path-secret derivation function stepping one level up the direct path. -/
  derivePathSecret : Secret → Secret
  /-- Deterministic node key-pair derivation from a node's path secret. -/
  deriveKeyPair : Secret → PK × SK
  /-- Commit-secret derivation from the root path secret. -/
  deriveCommitSecret : Secret → Secret
  /-- Encrypt a path secret under a resolution node's public key. -/
  encryptPathSecret : PK → Secret → ProbComp CT
  /-- Decrypt an encrypted path secret using the node's secret key. -/
  decryptPathSecret : SK → CT → Option Secret

/-- A `TreeKEMScheme` is correct if decrypting any supported ciphertext under the matching derived
secret key recovers the encrypted path secret. -/
@[expose] def TreeKEMScheme.Correct {PK SK CT Secret : Type}
    (S : TreeKEMScheme PK SK CT Secret) : Prop :=
  ∀ nodeSecret pathSecret ct,
    ct ∈ (ProbComp.eval (S.encryptPathSecret (S.deriveKeyPair nodeSecret).1 pathSecret)).support →
      S.decryptPathSecret (S.deriveKeyPair nodeSecret).2 ct = some pathSecret

/-- Per-member ratchet-tree consistency invariant: every non-blank node on `priv.leaf`'s direct
path in the public ratchet tree `tree` has a corresponding local `NodeSecret` in `priv` whose
derived key pair `(pk, sk) = S.deriveKeyPair pathSecret` matches both `tree` and `priv`. -/
structure MemberInvariant {h : ℕ} {PK SK CT Secret : Type}
    (S : TreeKEMScheme PK SK CT Secret) (tree : PublicRatchetTree h PK)
    (priv : MemberPrivateState h SK Secret) : Prop where
  /-- Every populated node on `priv.leaf`'s direct path matches a local secret in `priv`. -/
  directKeyConsistent : ∀ k (hk : k ≤ h) pk,
    (tree.node (directNode priv.leaf k hk)).publicKey = some pk →
      ∃ ns, priv.directSecret k hk = some ns ∧
        pk = (S.deriveKeyPair ns.pathSecret).1 ∧
        ns.secretKey = (S.deriveKeyPair ns.pathSecret).2

/-- Encrypted path secret targeted at a specific resolution node position. -/
structure EncryptedNodeSecret (h : ℕ) (CT : Type) where
  /-- Resolution node position whose public key encrypted this ciphertext. -/
  targetPos : NodePos h
  /-- Encrypted path secret for `targetPos`. -/
  ciphertext : CT

/-- Public `UpdatePath` broadcast by an updating group member (after [RFC9420]). -/
structure UpdatePath (h : ℕ) (PK CT : Type) where
  /-- Leaf index of the updating member. -/
  sender : LeafIndex h
  /-- New public keys along `directPath sender` (level `0` through `h`). -/
  pathPublicKeys : (k : ℕ) → k ≤ h → PK
  /-- Encrypted path secrets for each copath level's resolution (`0 ≤ k < h`). -/
  copathCiphertexts : (k : ℕ) → k < h → List (EncryptedNodeSecret h CT)

/-- Output of a TreeKEM commit: public `UpdatePath` and root `commitSecret`. -/
structure TreeCommit (h : ℕ) (PK CT Secret : Type) where
  /-- Broadcast update path carrying fresh direct-path public keys and copath ciphertexts. -/
  updatePath : UpdatePath h PK CT
  /-- Root commit secret shared by all active group members. -/
  commitSecret : Secret

section TreeOps

variable {h : ℕ} {PK SK CT Secret : Type}

/-- Apply an incoming `UpdatePath`'s public keys (`upd.pathPublicKeys`) along `upd.sender`'s
direct path in the public ratchet tree, leaving all other nodes unchanged. -/
@[expose] def applyUpdatePathPublic (tree : PublicRatchetTree h PK)
    (upd : UpdatePath h PK CT) : PublicRatchetTree h PK :=
  ⟨fun p => if p = directNode upd.sender p.level p.level_le then
    ⟨some (upd.pathPublicKeys p.level p.level_le)⟩ else tree.node p⟩

/-- `applyUpdatePathPublic` installs `upd.pathPublicKeys k hk` at `directNode upd.sender k hk`. -/
@[simp]
theorem applyUpdatePathPublic_directNode (tree : PublicRatchetTree h PK)
    (upd : UpdatePath h PK CT) (k : ℕ) (hk : k ≤ h) :
    (applyUpdatePathPublic tree upd).node (directNode upd.sender k hk) =
      ⟨some (upd.pathPublicKeys k hk)⟩ := by
  simp [applyUpdatePathPublic]

private theorem copathNode_ne_directNode (sender : LeafIndex h) (k : ℕ) (hk : k < h) :
    copathNode sender k hk ≠ directNode sender k (Nat.le_of_lt hk) := fun heq => by
  have hoff := congrArg NodePos.offset heq
  simp only [copathNode_offset, directNode_offset, merkleSibling] at hoff
  split_ifs at hoff <;> omega

/-- `applyUpdatePathPublic` leaves every node on `upd.sender`'s copath unchanged. -/
@[simp]
theorem applyUpdatePathPublic_copathNode (tree : PublicRatchetTree h PK)
    (upd : UpdatePath h PK CT) (k : ℕ) (hk : k < h) :
    (applyUpdatePathPublic tree upd).node (copathNode upd.sender k hk) =
      tree.node (copathNode upd.sender k hk) := by
  simp only [applyUpdatePathPublic, copathNode_level,
    ite_eq_right (copathNode_ne_directNode upd.sender k hk)]

section OpsDefs

variable (S : TreeKEMScheme PK SK CT Secret)

/-- `k`-fold path secret derived from a leaf secret `s0`. -/
@[expose] def pathSecretAt (s0 : Secret) (k : ℕ) : Secret := S.derivePathSecret^[k] s0

/-- Advancing `pathSecretAt` by `d` additional levels equals `pathSecretAt` at `k + d`. -/
@[simp, scoped grind =]
theorem iterate_derivePathSecret_pathSecretAt (s0 : Secret) (k d : ℕ) :
    S.derivePathSecret^[d] (pathSecretAt S s0 k) = pathSecretAt S s0 (k + d) := by
  simp only [pathSecretAt, ← Function.iterate_add_apply, Nat.add_comm]

/-- Update the public ratchet tree along `sender`'s direct path using derived public keys from
leaf secret `s0`. -/
@[expose] def applyUpdatePublic (tree : PublicRatchetTree h PK) (sender : LeafIndex h)
    (s0 : Secret) : PublicRatchetTree h PK :=
  ⟨fun p => if p = directNode sender p.level p.level_le then
    ⟨some (S.deriveKeyPair (pathSecretAt S s0 p.level)).1⟩ else tree.node p⟩

/-- `applyUpdatePublic` leaves every node on `sender`'s copath unchanged. -/
@[simp, scoped grind =]
theorem applyUpdatePublic_copathNode (tree : PublicRatchetTree h PK) (sender : LeafIndex h)
    (s0 : Secret) (k : ℕ) (hk : k < h) :
    (applyUpdatePublic S tree sender s0).node (copathNode sender k hk) =
      tree.node (copathNode sender k hk) := by
  simp only [applyUpdatePublic, copathNode_level,
    ite_eq_right (copathNode_ne_directNode sender k hk)]

/-- Fresh private direct-path state derived by `sender` from leaf secret `s0`. -/
@[expose] def applyUpdateSenderPrivate (sender : LeafIndex h) (s0 : Secret) :
    MemberPrivateState h SK Secret :=
  ⟨sender, fun k _ =>
    let sec := pathSecretAt S s0 k
    some ⟨sec, (S.deriveKeyPair sec).2⟩⟩

/-- Update a receiver's private direct-path state after decrypting the shared-ancestor path secret
`sharedBaseSecret` at level `k + 1` (above `k = lcaLevel sender priv.leaf`). -/
@[expose] def applyUpdateReceiverPrivate (priv : MemberPrivateState h SK Secret) (k : ℕ)
    (sharedBaseSecret : Secret) : MemberPrivateState h SK Secret :=
  ⟨priv.leaf, fun j hj =>
    if k < j then
      let sec := S.derivePathSecret^[j - (k + 1)] sharedBaseSecret
      some ⟨sec, (S.deriveKeyPair sec).2⟩
    else priv.directSecret j hj⟩

/-- Verify that every shared-ancestor public key in `upd.pathPublicKeys` (levels `k < j ≤ h`)
matches the key pair derived from the decrypted path secret `sharedBaseSecret` at level `k + 1`. -/
@[expose] def checkSharedPathPublicKeys [DecidableEq PK] (upd : UpdatePath h PK CT) (k : ℕ)
    (sharedBaseSecret : Secret) : Bool :=
  (List.finRange (h + 1)).all fun j =>
    if k < j.val then
      decide ((S.deriveKeyPair (S.derivePathSecret^[j.val - (k + 1)] sharedBaseSecret)).1 =
        upd.pathPublicKeys j.val (Nat.lt_succ_iff.mp j.isLt))
    else true

/-- Fresh private state for a newly added leaf `newLeaf` initialized with leaf secret `s0`
(strict ancestors blank). -/
@[expose] def applyAddNewPrivate (newLeaf : LeafIndex h) (s0 : Secret) :
    MemberPrivateState h SK Secret :=
  ⟨newLeaf, fun k _ => if k = 0 then some ⟨s0, (S.deriveKeyPair s0).2⟩ else none⟩

/-- Encrypt `secret` to every populated public node in `targets`, collecting
`(targetPos, ciphertext)`. Reads only public keys from `tree`. -/
@[expose] def encryptToResolution (tree : PublicRatchetTree h PK) (secret : Secret) :
    List (NodePos h) → ProbComp (List (EncryptedNodeSecret h CT))
  | [] => pure []
  | p :: ps => do
    let rest ← encryptToResolution tree secret ps
    match (tree.node p).publicKey with
    | none => return rest
    | some pk => return ⟨p, ← S.encryptPathSecret pk secret⟩ :: rest

/-- Recursively encrypt copath levels `0, ..., m - 1` for `sender` updating with `s0`, using only
public keys in `tree`. -/
@[expose] def encryptCopathLevels (tree : PublicRatchetTree h PK) (sender : LeafIndex h)
    (s0 : Secret) :
    (m : ℕ) → m ≤ h → ProbComp ((k : ℕ) → k < m → List (EncryptedNodeSecret h CT))
  | 0, _ => pure fun _ hk => nomatch hk
  | m + 1, hm => do
    let prev ← encryptCopathLevels tree sender s0 m (Nat.le_of_lt hm)
    let lvlCts ← encryptToResolution S tree (pathSecretAt S s0 (m + 1))
      (resolution tree (copathNode sender m hm))
    return fun k _ => if hlt : k < m then prev k hlt else lvlCts

/-- Create a TreeKEM update commit for `st.priv.leaf` with fresh leaf secret `s0`, returning the
sender's updated `MemberState` (updated public tree and own direct-path secrets) together with
the broadcast `TreeCommit`. -/
@[expose] def treeKEMCreateCommit (st : MemberState h PK SK Secret) (s0 : Secret) :
    ProbComp (MemberState h PK SK Secret × TreeCommit h PK CT Secret) := do
  let sender := st.priv.leaf
  let cts ← encryptCopathLevels S st.tree sender s0 h le_rfl
  let upd : UpdatePath h PK CT :=
    ⟨sender, fun k _ => (S.deriveKeyPair (pathSecretAt S s0 k)).1, cts⟩
  let nextSt : MemberState h PK SK Secret :=
    ⟨applyUpdatePathPublic st.tree upd, applyUpdateSenderPrivate S sender s0⟩
  return (nextSt, ⟨upd, S.deriveCommitSecret (pathSecretAt S s0 h)⟩)

/-- Process an incoming `UpdatePath` from `upd.sender` using member `st`'s local private state:
decrypts the copath ciphertext targeted at its populated ancestor in the copath resolution using
`st.priv`, verifies `upd.pathPublicKeys` on all shared ancestors, installs `upd.pathPublicKeys`
into the public tree, updates `st.priv` on shared ancestors, and returns the updated `MemberState`
paired with the derived root commit secret. -/
@[expose] def treeKEMProcessCommit [DecidableEq PK] (st : MemberState h PK SK Secret)
    (upd : UpdatePath h PK CT) : Option (MemberState h PK SK Secret × Secret) :=
  if hne : upd.sender = st.priv.leaf then none
  else
    let k := lcaLevel upd.sender st.priv.leaf
    let res := resolution st.tree (copathNode upd.sender k (lcaLevel_lt hne))
    ((upd.copathCiphertexts k (lcaLevel_lt hne)).find?
      (fun e => decide (isAncestor e.targetPos (leafPos st.priv.leaf) ∧ e.targetPos ∈ res))).bind
      fun entry =>
      (st.priv.directSecret entry.targetPos.level entry.targetPos.level_le).bind fun ns =>
        (S.decryptPathSecret ns.secretKey entry.ciphertext).bind fun sec =>
          if checkSharedPathPublicKeys S upd k sec then
            let nextTree := applyUpdatePathPublic st.tree upd
            let nextPriv := applyUpdateReceiverPrivate S st.priv k sec
            some (⟨nextTree, nextPriv⟩, S.deriveCommitSecret (S.derivePathSecret^[h - (k + 1)] sec))
          else none

end OpsDefs

/-- Apply a TreeKEM `Add` to the public ratchet tree, populating `leafPos newLeaf` with `pk0` and
blanking strict ancestors. -/
@[expose] def applyAddPublic (tree : PublicRatchetTree h PK) (newLeaf : LeafIndex h) (pk0 : PK) :
    PublicRatchetTree h PK :=
  ⟨fun p => if p = leafPos newLeaf then ⟨some pk0⟩
    else if p = directNode newLeaf p.level p.level_le then PublicTreeNode.blank else tree.node p⟩

/-- Update an existing member's private direct-path state on `Add newLeaf`, blanking all shared
strict ancestors that `applyAddPublic` blanks. -/
@[expose] def applyAddExistingPrivate (priv : MemberPrivateState h SK Secret)
    (newLeaf : LeafIndex h) : MemberPrivateState h SK Secret :=
  ⟨priv.leaf, fun k hk =>
    if 0 < k ∧ directNode priv.leaf k hk = directNode newLeaf k hk then none
    else priv.directSecret k hk⟩

/-- Apply a TreeKEM `Remove` to the public ratchet tree, blanking `removedLeaf` and its entire
direct path (after [RFC9420]). -/
@[expose] def applyRemovePublic (tree : PublicRatchetTree h PK) (removedLeaf : LeafIndex h) :
    PublicRatchetTree h PK :=
  ⟨fun p => if p = directNode removedLeaf p.level p.level_le then PublicTreeNode.blank
    else tree.node p⟩

/-- Update a member's private direct-path state on `Remove removedLeaf`, erasing any private secret
whose node was blanked along `removedLeaf`'s direct path. -/
@[expose] def applyRemovePrivate (priv : MemberPrivateState h SK Secret)
    (removedLeaf : LeafIndex h) : MemberPrivateState h SK Secret :=
  ⟨priv.leaf, fun k hk =>
    if directNode priv.leaf k hk = directNode removedLeaf k hk then none
    else priv.directSecret k hk⟩

/-- After `applyRemovePublic tree removedLeaf`, every node on `directPath removedLeaf` is blank. -/
theorem applyRemovePublic_blanks_directPath (tree : PublicRatchetTree h PK)
    (removedLeaf : LeafIndex h) (k : ℕ) (hk : k ≤ h) :
    ((applyRemovePublic tree removedLeaf).node (directNode removedLeaf k hk)).isBlank = true := by
  simp [applyRemovePublic]

/-- `applyRemovePublic` excludes `removedLeaf` from every future subtree resolution. -/
theorem applyRemovePublic_excludes_from_resolution (tree : PublicRatchetTree h PK)
    (removedLeaf : LeafIndex h) (p q : NodePos h)
    (hq : q ∈ resolution (applyRemovePublic tree removedLeaf) p) :
    ¬ isAncestor q (leafPos removedLeaf) :=
  not_isAncestor_mem_resolution_of_blank_directPath _
    (applyRemovePublic_blanks_directPath _ _) p q hq

section OpsTheorems

variable {S : TreeKEMScheme PK SK CT Secret} {tree : PublicRatchetTree h PK}

/-- The sender's updated public tree and private direct-path state always satisfy
`MemberInvariant`. -/
theorem memberInvariant_applyUpdateSender (sender : LeafIndex h) (s0 : Secret) :
    MemberInvariant S (applyUpdatePublic S tree sender s0)
      (applyUpdateSenderPrivate S sender s0) := ⟨fun k hk pk hpk => by
  simp only [applyUpdatePublic, applyUpdateSenderPrivate, directNode_level, ↓reduceIte,
    Option.some.injEq] at hpk
  exact ⟨⟨pathSecretAt S s0 k, (S.deriveKeyPair (pathSecretAt S s0 k)).2⟩, rfl, hpk.symm, rfl⟩⟩

/-- A newly added leaf's initial private state satisfies `MemberInvariant` against
`applyAddPublic`. -/
theorem memberInvariant_applyAddNew (newLeaf : LeafIndex h) (s0 : Secret) :
    MemberInvariant S (applyAddPublic tree newLeaf (S.deriveKeyPair s0).1)
      (applyAddNewPrivate S newLeaf s0) := ⟨fun k hk pk hpk => by
  simp only [applyAddPublic, applyAddNewPrivate] at hpk
  by_cases h0 : k = 0
  · subst h0
    simp only [directNode_zero, ↓reduceIte, Option.some.injEq] at hpk
    exact ⟨⟨s0, (S.deriveKeyPair s0).2⟩, by simp [applyAddNewPrivate], hpk.symm, rfl⟩
  · have hne : directNode newLeaf k hk ≠ leafPos newLeaf := fun heq =>
      h0 (by simpa using congrArg NodePos.level heq)
    simp only [ite_eq_right hne, directNode_level, ↓reduceIte, PublicTreeNode.blank] at hpk
    cases hpk⟩

/-- An existing member (`priv.leaf ≠ newLeaf`) preserves `MemberInvariant` under `applyAddPublic`
and `applyAddExistingPrivate`. -/
theorem memberInvariant_applyAddExisting {priv : MemberPrivateState h SK Secret}
    (hinv : MemberInvariant S tree priv) {newLeaf : LeafIndex h} (hne : priv.leaf ≠ newLeaf)
    (pk0 : PK) :
    MemberInvariant S (applyAddPublic tree newLeaf pk0)
      (applyAddExistingPrivate priv newLeaf) := ⟨fun k hk pk hpk => by
  simp only [applyAddPublic, applyAddExistingPrivate, directNode_level] at hpk
  have hneLeaf : directNode priv.leaf k hk ≠ leafPos newLeaf := fun heq => by
    have hk0 : k = 0 := by simpa using congrArg NodePos.level heq
    subst hk0
    exact hne (LeafIndex.ext (by simpa using congrArg NodePos.offset heq))
  simp only [ite_eq_right hneLeaf] at hpk
  by_cases hshared : directNode priv.leaf k hk = directNode newLeaf k hk
  · simp only [ite_eq_left hshared, PublicTreeNode.blank] at hpk
    cases hpk
  · simp only [ite_eq_right hshared] at hpk
    obtain ⟨ns, hns, hpkEq, hskEq⟩ := hinv.directKeyConsistent k hk pk hpk
    exact ⟨ns, by simp [applyAddExistingPrivate, hshared, hns], hpkEq, hskEq⟩⟩

/-- `applyRemovePublic` and `applyRemovePrivate` preserve `MemberInvariant`. -/
theorem memberInvariant_applyRemove {priv : MemberPrivateState h SK Secret}
    (hinv : MemberInvariant S tree priv) (removedLeaf : LeafIndex h) :
    MemberInvariant S (applyRemovePublic tree removedLeaf)
      (applyRemovePrivate priv removedLeaf) := ⟨fun k hk pk hpk => by
  simp only [applyRemovePublic, applyRemovePrivate, directNode_level] at hpk
  by_cases hshared : directNode priv.leaf k hk = directNode removedLeaf k hk
  · simp only [ite_eq_left hshared, PublicTreeNode.blank] at hpk
    cases hpk
  · simp only [ite_eq_right hshared] at hpk
    obtain ⟨ns, hns, hpkEq, hskEq⟩ := hinv.directKeyConsistent k hk pk hpk
    exact ⟨ns, by simp [applyRemovePrivate, hshared, hns], hpkEq, hskEq⟩⟩

/-- **Arbitrary-commit invariant preservation**: whenever `treeKEMProcessCommit` accepts an
incoming `UpdatePath`, the updated receiver `MemberState` preserves `MemberInvariant`. -/
theorem treeKEM_processCommit_preserves_invariant [DecidableEq PK]
    {st nextSt : MemberState h PK SK Secret} {upd : UpdatePath h PK CT} {commitSec : Secret}
    (hinv : MemberInvariant S st.tree st.priv)
    (hproc : treeKEMProcessCommit S st upd = some (nextSt, commitSec)) :
    MemberInvariant S nextSt.tree nextSt.priv := by
  unfold treeKEMProcessCommit at hproc
  split_ifs at hproc with hne
  obtain ⟨entry, _, hbind1⟩ := Option.bind_eq_some_iff.mp hproc
  obtain ⟨ns, _, hbind2⟩ := Option.bind_eq_some_iff.mp hbind1
  obtain ⟨sec, _, hcheck⟩ := Option.bind_eq_some_iff.mp hbind2
  split_ifs at hcheck with hok
  obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hcheck)
  have hall : ∀ j : Fin (h + 1), lcaLevel upd.sender st.priv.leaf < j.val →
      (S.deriveKeyPair (S.derivePathSecret^[j.val - (lcaLevel upd.sender st.priv.leaf + 1)] sec)).1
        = upd.pathPublicKeys j.val (Nat.lt_succ_iff.mp j.isLt) := fun j hj => by
    have hmem := (List.all_eq_true.mp hok) j (List.mem_finRange j)
    simpa only [ite_eq_left hj, decide_eq_true_eq] using hmem
  refine ⟨fun j hj pk hpk => ?_⟩
  simp only [applyUpdatePathPublic, applyUpdateReceiverPrivate, directNode_level] at hpk ⊢
  by_cases hgt : lcaLevel upd.sender st.priv.leaf < j
  · have heq : directNode st.priv.leaf j hj = directNode upd.sender j hj :=
      ((directNode_eq_iff_lcaLevel_lt hne hj).mpr hgt).symm
    simp only [ite_eq_left heq, Option.some.injEq] at hpk
    let secJ := S.derivePathSecret^[j - (lcaLevel upd.sender st.priv.leaf + 1)] sec
    refine ⟨⟨secJ, (S.deriveKeyPair secJ).2⟩, by simp only [ite_eq_left hgt]; rfl, ?_, rfl⟩
    exact hpk.symm.trans (hall ⟨j, Nat.lt_succ_of_le hj⟩ hgt).symm
  · have hneq : directNode st.priv.leaf j hj ≠ directNode upd.sender j hj := fun h =>
      hgt ((directNode_eq_iff_lcaLevel_lt hne hj).mp h.symm)
    simp only [ite_eq_right hneq] at hpk
    obtain ⟨ns', hns', hpkEq, hskEq⟩ := hinv.directKeyConsistent j hj pk hpk
    exact ⟨ns', by simp only [ite_eq_right hgt, hns'], hpkEq, hskEq⟩

private theorem encryptToResolution_spec (secret : Secret) : ∀ targets cts,
      cts ∈ (ProbComp.eval (encryptToResolution S tree secret targets)).support →
        (∀ e ∈ cts, ∃ pk, (tree.node e.targetPos).publicKey = some pk ∧
          e.ciphertext ∈ (ProbComp.eval (S.encryptPathSecret pk secret)).support) ∧
        (∀ q ∈ targets, (tree.node q).isBlank = false → ∃ e ∈ cts, e.targetPos = q)
  | [], _, hcts => by
    supp_cases hcts [encryptToResolution]
    exact ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩
  | p :: ps, _, hcts => by
    supp_cases hcts [encryptToResolution] with ⟨rest, hrest, hstep⟩
    obtain ⟨hall, hex⟩ := encryptToResolution_spec secret ps rest hrest
    cases hnode : (tree.node p).publicKey with
    | none =>
      rw [hnode] at hstep
      supp_cases hstep
      exact ⟨hall, fun q hq hnb => (List.mem_cons.mp hq).elim
        (fun h => by simp [h, PublicTreeNode.isBlank, hnode] at hnb) (fun h => hex q h hnb)⟩
    | some pk =>
      rw [hnode] at hstep
      supp_cases hstep with ⟨ct, hct, rfl⟩
      refine ⟨fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ ⟨pk, hnode, hct⟩) (hall e),
        fun q hq hnb => (List.mem_cons.mp hq).elim (fun h => ⟨⟨p, ct⟩, List.mem_cons_self, h.symm⟩)
          (fun h => let ⟨e, he, hp⟩ := hex q h hnb; ⟨e, List.mem_cons_of_mem _ he, hp⟩)⟩

private theorem encryptCopathLevels_spec (sender : LeafIndex h) (s0 : Secret) :
    ∀ m (hm : m ≤ h) cts,
      cts ∈ (ProbComp.eval (encryptCopathLevels S tree sender s0 m hm)).support →
        ∀ k (hk : k < m),
          (∀ e ∈ cts k hk, ∃ pk, (tree.node e.targetPos).publicKey = some pk ∧
            e.ciphertext ∈ (ProbComp.eval
              (S.encryptPathSecret pk (pathSecretAt S s0 (k + 1)))).support) ∧
          (∀ q ∈ resolution tree (copathNode sender k (lt_of_lt_of_le hk hm)),
            (tree.node q).isBlank = false → ∃ e ∈ cts k hk, e.targetPos = q)
  | 0, _, _, _, _, hk => nomatch hk
  | m + 1, hm, _, hcts, k, hk => by
    supp_cases hcts [encryptCopathLevels] with ⟨prev, hprev, lvlCts, hlvl, rfl⟩
    by_cases hlt : k < m
    · simp only [dite_eq_left hlt]
      exact encryptCopathLevels_spec sender s0 m (Nat.le_of_lt hm) prev hprev k hlt
    · obtain rfl : k = m := by omega
      simp only [dite_eq_right hlt]
      exact encryptToResolution_spec _ _ lvlCts hlvl

private theorem processCommit_of_mem_resolution [DecidableEq PK] (hS : S.Correct)
    {senderSt memberSt nextSenderSt : MemberState h PK SK Secret}
    (htree : memberSt.tree = senderSt.tree)
    (hne : senderSt.priv.leaf ≠ memberSt.priv.leaf)
    (hinv : MemberInvariant S memberSt.tree memberSt.priv) (s0 : Secret)
    {q : NodePos h}
    (hqRes : q ∈ resolution senderSt.tree
      (copathNode senderSt.priv.leaf (lcaLevel senderSt.priv.leaf memberSt.priv.leaf)
        (lcaLevel_lt hne)))
    (hqAnc : isAncestor q (leafPos memberSt.priv.leaf))
    {commit : TreeCommit h PK CT Secret}
    (hcomm : (nextSenderSt, commit) ∈
      (ProbComp.eval (treeKEMCreateCommit S senderSt s0)).support) :
    (∃ nextMemberSt,
      treeKEMProcessCommit S memberSt commit.updatePath = some (nextMemberSt, commit.commitSecret) ∧
      nextMemberSt.tree = nextSenderSt.tree ∧
      MemberInvariant S nextMemberSt.tree nextMemberSt.priv) ∧
    MemberInvariant S nextSenderSt.tree nextSenderSt.priv := by
  supp_cases hcomm [treeKEMCreateCommit] with ⟨cts, hcts, rfl, rfl⟩
  set sender := senderSt.priv.leaf
  set member := memberSt.priv.leaf
  set k := lcaLevel sender member
  have hk : k < h := lcaLevel_lt hne
  obtain ⟨hall, hex⟩ := encryptCopathLevels_spec sender s0 h le_rfl cts hcts k hk
  obtain ⟨e₀, he₀, hpos₀⟩ := hex q hqRes (mem_resolution_spec senderSt.tree hqRes).1
  have hfindSome : (cts k hk).find?
      (fun e => decide (isAncestor e.targetPos (leafPos member) ∧
        e.targetPos ∈ resolution memberSt.tree (copathNode sender k hk))) ≠ none := by
    rw [ne_eq, List.find?_eq_none]
    push Not
    exact ⟨e₀, he₀, by simpa only [hpos₀, hqAnc, htree, true_and, decide_eq_true_eq] using hqRes⟩
  obtain ⟨entry, hentry⟩ := Option.ne_none_iff_exists'.mp hfindSome
  obtain ⟨pk, hpkNode, hctSupp⟩ := hall entry (List.mem_of_find?_eq_some hentry)
  have hentryAnc : isAncestor entry.targetPos (leafPos member) := by
    have hsome := List.find?_some hentry
    exact (decide_eq_true_eq.mp hsome).1
  have hentryPos :
      entry.targetPos = directNode member entry.targetPos.level entry.targetPos.level_le :=
    eq_directNode_of_isAncestor_leafPos hentryAnc
  have hpkMem : (memberSt.tree.node (directNode member entry.targetPos.level
      entry.targetPos.level_le)).publicKey = some pk := by
    rw [htree, ← hentryPos, hpkNode]
  obtain ⟨ns, hns, hpkEq, hskEq⟩ := hinv.directKeyConsistent _ _ pk hpkMem
  have hdec :
      S.decryptPathSecret ns.secretKey entry.ciphertext = some (pathSecretAt S s0 (k + 1)) := by
    rw [hpkEq] at hctSupp
    rw [hskEq]
    exact hS ns.pathSecret (pathSecretAt S s0 (k + 1)) entry.ciphertext hctSupp
  set upd : UpdatePath h PK CT :=
    ⟨sender, fun j _ => (S.deriveKeyPair (pathSecretAt S s0 j)).1, cts⟩
  have hcheck : checkSharedPathPublicKeys S upd k (pathSecretAt S s0 (k + 1)) = true := by
    rw [checkSharedPathPublicKeys, List.all_eq_true]
    intro j _
    split_ifs with hlt
    · simp only [upd, iterate_derivePathSecret_pathSecretAt,
        show k + 1 + (j.val - (k + 1)) = j.val by omega, decide_true]
    · rfl
  have hproc : treeKEMProcessCommit S memberSt upd =
      some (⟨applyUpdatePathPublic memberSt.tree upd,
        applyUpdateReceiverPrivate S memberSt.priv k (pathSecretAt S s0 (k + 1))⟩,
        S.deriveCommitSecret (pathSecretAt S s0 h)) := by
    unfold treeKEMProcessCommit
    rw [dite_eq_right hne]
    simp only [show upd.sender = sender from rfl, show memberSt.priv.leaf = member from rfl,
      show lcaLevel sender member = k from rfl, show upd.copathCiphertexts = cts from rfl,
      hentry, Option.bind_some, hns, hdec, ite_eq_left hcheck,
      iterate_derivePathSecret_pathSecretAt, show k + 1 + (h - (k + 1)) = h by omega]
  refine ⟨⟨_, hproc, by rw [htree], treeKEM_processCommit_preserves_invariant hinv hproc⟩, ?_⟩
  exact memberInvariant_applyUpdateSender (tree := senderSt.tree) sender s0

/-- **Stateful TreeKEM Group-Key and Public-Tree Agreement**: on any shared public ratchet tree,
if `senderSt` creates a commit with leaf secret `s0`, then every active non-sender member
`memberSt` satisfying `MemberInvariant` processes `commit.updatePath` into an updated state
`nextMemberSt` that recovers the exact `commitSecret`, agrees identically with `nextSenderSt.tree`
on the updated public ratchet tree, and preserves `MemberInvariant` for both sender and receiver. -/
theorem treeKEM_group_key_agreement [DecidableEq PK] (hS : S.Correct)
    {senderSt memberSt nextSenderSt : MemberState h PK SK Secret}
    (htree : memberSt.tree = senderSt.tree)
    (hne : senderSt.priv.leaf ≠ memberSt.priv.leaf)
    (hact : (senderSt.tree.node (leafPos memberSt.priv.leaf)).isBlank = false)
    (hinv : MemberInvariant S memberSt.tree memberSt.priv) (s0 : Secret)
    {commit : TreeCommit h PK CT Secret}
    (hcomm : (nextSenderSt, commit) ∈
      (ProbComp.eval (treeKEMCreateCommit S senderSt s0)).support) :
    (∃ nextMemberSt,
      treeKEMProcessCommit S memberSt commit.updatePath = some (nextMemberSt, commit.commitSecret) ∧
      nextMemberSt.tree = nextSenderSt.tree ∧
      MemberInvariant S nextMemberSt.tree nextMemberSt.priv) ∧
    MemberInvariant S nextSenderSt.tree nextSenderSt.priv := by
  have hancCop : isAncestor
      (copathNode senderSt.priv.leaf (lcaLevel senderSt.priv.leaf memberSt.priv.leaf)
        (lcaLevel_lt hne)) (leafPos memberSt.priv.leaf) :=
    (directNode_eq_copathNode_lcaLevel hne) ▸
      isAncestor_directNode_leafPos memberSt.priv.leaf _ (Nat.le_of_lt (lcaLevel_lt hne))
  obtain ⟨q, hqRes, hqAnc⟩ := exists_mem_resolution_of_active_leaf senderSt.tree hact hancCop
  exact processCommit_of_mem_resolution hS htree hne hinv s0 hqRes hqAnc hcomm

end OpsTheorems

end TreeOps

/-! ### Word-Level Iterated Path-Secret Chain, Typed Bridge, and PCS Healing Game -/

/-- `k`-fold word-level path secret derived along a TreeKEM direct path via `treeKDF · [false,
false]`. -/
@[expose] def wordPathSecret (treeKDF : List Bool → List Bool → List Bool)
    (s0 : List Bool) (k : ℕ) : List Bool :=
  (fun s => treeKDF s [false, false])^[k] s0

/-- Level `0` of `wordPathSecret` is the leaf secret `s0`. -/
@[simp, scoped grind =]
theorem wordPathSecret_zero (treeKDF : List Bool → List Bool → List Bool) (s0 : List Bool) :
    wordPathSecret treeKDF s0 0 = s0 := rfl

/-- Stepping `wordPathSecret` by one level applies `treeKDF · [false, false]`. -/
@[simp, scoped grind =]
theorem wordPathSecret_succ (treeKDF : List Bool → List Bool → List Bool)
    (s0 : List Bool) (k : ℕ) :
    wordPathSecret treeKDF s0 (k + 1) = treeKDF (wordPathSecret treeKDF s0 k) [false, false] :=
  Function.iterate_succ_apply' _ k s0

/-- Length-preserving `treeKDF` preserves bitstring width across all levels of `wordPathSecret`. -/
theorem length_wordPathSecret {treeKDF : List Bool → List Bool → List Bool}
    (hlen : ∀ key query, query.length = 2 → (treeKDF key query).length = key.length)
    {n : ℕ} {s0 : List Bool} (hs0 : s0.length = n) (k : ℕ) :
    (wordPathSecret treeKDF s0 k).length = n := by
  induction k with
  | zero => exact hs0
  | succ k ih => simpa [ih] using hlen (wordPathSecret treeKDF s0 k) [false, false] rfl

/-- For fixed depth `k`, `wordPathSecret treeKDF · k` is computable in polynomial time whenever
`treeKDF` is. -/
theorem computableInPolyTime_wordPathSecret {treeKDF : List Bool → List Bool → List Bool}
    (hkdf : ComputableInPolyTime (fun p : List Bool × List Bool => treeKDF p.1 p.2)
      (encProd encBits encBits) encBits) : ∀ k : ℕ,
    ComputableInPolyTime (fun s => wordPathSecret treeKDF s k) encBits encBits
  | 0 => ComputableInPolyTime.id'
  | k + 1 => by
    have _ := computableInPolyTime_wordPathSecret hkdf k
    have heq : (fun s => wordPathSecret treeKDF s (k + 1)) =
        fun s => treeKDF (wordPathSecret treeKDF s k) [false, false] :=
      funext fun s => wordPathSecret_succ treeKDF s k
    rw [heq]
    realize_ppt

/-- One encrypted copath entry in the word-level TreeKEM healing game. -/
structure CopathEntry where
  /-- Persistent copath node's KEM public key. -/
  publicKey : List Bool
  /-- KEM ciphertext encapsulating the masking key under `publicKey`. -/
  kemCiphertext : List Bool
  /-- Level path secret masked by XOR with the KEM key (or ideal mask). -/
  maskedSecret : List Bool

/-- Encoding of `CopathEntry` as the framed triple of its fields. -/
enc_structure encCopathEntry : CopathEntry where
  publicKey : encBits, kemCiphertext : encBits, maskedSecret : encBits

/-- Adversary view in the word-level height-`m` TreeKEM PCS healing game: compromised prior leaf
secret, prior-epoch copath ciphertexts, healing-epoch copath ciphertexts under the same persistent
copath KEM public keys, and challenge root commit secret. -/
structure TreeKEMPCSView where
  /-- Compromised epoch-`t` leaf secret of the updating member. -/
  leakedOldLeaf : List Bool
  /-- Epoch-`t` copath ciphertexts encrypting `wordPathSecret treeKDF leakedOldLeaf (k + 1)`. -/
  oldCopathEntries : List CopathEntry
  /-- Epoch-`(t + 1)` healing copath ciphertexts encrypting
  `wordPathSecret treeKDF freshLeaf (k + 1)` under the same copath public keys. -/
  newCopathEntries : List CopathEntry
  /-- Real or uniform challenge epoch-`(t + 1)` root commit secret. -/
  challengeCommitSecret : List Bool

/-- Encoding of `TreeKEMPCSView` as the framed tuple of its fields. -/
enc_structure encTreeKEMPCSView : TreeKEMPCSView where
  leakedOldLeaf : encBits,
  oldCopathEntries : (encList encCopathEntry),
  newCopathEntries : (encList encCopathEntry),
  challengeCommitSecret : encBits

/-- Typed adversary for the word-level TreeKEM PCS healing games. -/
abbrev TreeKEMPCSAdversary : Type := ℕ → TreeKEMPCSView → ProbComp Bool

/-- Uniform strict PPT admissibility for `TreeKEMPCSAdversary` on `(1ⁿ, view)`. -/
@[expose] def TreeKEMPCSAdversary.IsPPT (A : TreeKEMPCSAdversary) : Prop :=
  IsPPTOn (encProd encUnary encTreeKEMPCSView) encBool (fun p => A p.1 p.2)

/-- Word-level `TreeKEMScheme` at security parameter `n` on `n`-bit secrets, using
`treeKDF · [false, false]` for path-secret derivation, `treeKDF · [true, false]` for
commit-secret derivation, and KEM-OTP (`encaps` + `BitString.listXor`) for copath encryption. -/
@[expose] def wordTreeKEMScheme
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (deriveKP : ℕ → List Bool → List Bool × List Bool)
    (treeKDF : List Bool → List Bool → List Bool)
    (hlen : ∀ key query, query.length = 2 → (treeKDF key query).length = key.length) (n : ℕ) :
    TreeKEMScheme (List Bool) (List Bool) (List Bool × List Bool)
      { s : List Bool // s.length = n } where
  derivePathSecret s :=
    ⟨treeKDF s.val [false, false], by simpa [s.property] using hlen s.val [false, false] rfl⟩
  deriveKeyPair s := deriveKP n s.val
  deriveCommitSecret s :=
    ⟨treeKDF s.val [true, false], by simpa [s.property] using hlen s.val [true, false] rfl⟩
  encryptPathSecret pk s := do
    let (kemKey, ct) ← encaps n pk
    return (ct, BitString.listXor n [kemKey, s.val])
  decryptPathSecret sk ct :=
    (decaps n sk ct.1).map fun kemKey =>
      ⟨BitString.listXor n [kemKey, ct.2], BitString.length_listXor n _⟩

/-- **Word-level TreeKEM correctness**: `wordTreeKEMScheme` satisfies `TreeKEMScheme.Correct`
whenever `decaps n` inverts `encaps n` on key pairs produced by `deriveKP n`. -/
theorem wordTreeKEMScheme_correct
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {decaps : ℕ → List Bool → List Bool → Option (List Bool)}
    {deriveKP : ℕ → List Bool → List Bool × List Bool}
    (treeKDF : List Bool → List Bool → List Bool)
    (hlen : ∀ key query, query.length = 2 → (treeKDF key query).length = key.length) (n : ℕ)
    (hKEM : ∀ s kemKey ct, (kemKey, ct) ∈ (ProbComp.eval (encaps n (deriveKP n s).1)).support →
      decaps n (deriveKP n s).2 ct = some kemKey) :
    (wordTreeKEMScheme encaps decaps deriveKP treeKDF hlen n).Correct := by
  intro nodeSec pathSec ct hct
  supp_cases hct [wordTreeKEMScheme] with ⟨⟨kemKey, kemCt⟩, hmem, rfl⟩
  simp only [wordTreeKEMScheme, hKEM nodeSec.val kemKey kemCt hmem, Option.map_some,
    Option.some.injEq]
  exact Subtype.ext (BitString.listXor_pair_self_left_of_length kemKey pathSec.property)

/-- `pathSecretAt` on `wordTreeKEMScheme` agrees with `wordPathSecret`. -/
@[simp, scoped grind =]
theorem val_pathSecretAt_wordTreeKEMScheme
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (deriveKP : ℕ → List Bool → List Bool × List Bool)
    (treeKDF : List Bool → List Bool → List Bool)
    (hlen : ∀ key query, query.length = 2 → (treeKDF key query).length = key.length)
    (n : ℕ) (s0 : { s : List Bool // s.length = n }) (k : ℕ) :
    (pathSecretAt (wordTreeKEMScheme encaps decaps deriveKP treeKDF hlen n) s0 k).val =
      wordPathSecret treeKDF s0.val k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [pathSecretAt, Function.iterate_succ_apply', wordTreeKEMScheme, wordPathSecret_succ]
    exact congrArg (fun x => treeKDF x [false, false]) ih

/-- Height-`h` public ratchet tree whose `h` copath nodes of `sender` are populated with public
keys `copathPublicKeys` (storing no secret keys or path secrets). -/
@[expose] def populatedCopathTree {h : ℕ} (sender : LeafIndex h)
    (copathPublicKeys : (k : ℕ) → k < h → List Bool) : PublicRatchetTree h (List Bool) :=
  ⟨fun p =>
    if hlt : p.level < h then
      if p = copathNode sender p.level hlt then ⟨some (copathPublicKeys p.level hlt)⟩
      else PublicTreeNode.blank
    else PublicTreeNode.blank⟩

private structure CopathChallengeInput where
  secParam : ℕ
  oldLeaf : List Bool
  freshLeaf : List Bool
  pkCh : List Bool
  keyCh : List Bool
  ctCh : List Bool

private enc_structure encCopathChallengeInput : CopathChallengeInput where
  secParam : encUnary, oldLeaf : encBits, freshLeaf : encBits,
  pkCh : encBits, keyCh : encBits, ctCh : encBits

section ComputationalPCS

variable (keyGen : ℕ → ProbComp (List Bool × List Bool))
variable (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))

/-- Sample `m` persistent copath KEM public keys and encrypt both the compromised epoch-`t`
path-secret chain `wordPathSecret treeKDF oldLeaf (k + 1)` (under real KEM keys) and the healing
epoch-`(t + 1)` path-secret chain `wordPathSecret treeKDF freshLeaf (k + 1)` (using real KEM keys
for `k ≥ j` and independent uniform masks for `k < j`). -/
@[expose] noncomputable def sampleCopathHealingPair
    (treeKDF : List Bool → List Bool → List Bool)
    (n : ℕ) (oldLeaf freshLeaf : List Bool) :
    ℕ → ℕ → ProbComp (List CopathEntry × List CopathEntry)
  | 0, _ => pure ([], [])
  | m + 1, j => do
    let (oldRest, newRest) ← sampleCopathHealingPair treeKDF n oldLeaf freshLeaf m j
    let (pk, _) ← keyGen n
    let (oldKey, oldCt) ← encaps n pk
    let oldEntry : CopathEntry :=
      ⟨pk, oldCt, BitString.listXor n [oldKey, wordPathSecret treeKDF oldLeaf (m + 1)]⟩
    let (newKey, newCt) ← encaps n pk
    let newPathSec := wordPathSecret treeKDF freshLeaf (m + 1)
    if m < j then
      let mask ← BitString.sampleList n
      return (oldEntry :: oldRest,
        ⟨pk, newCt, BitString.listXor n [mask, newPathSec]⟩ :: newRest)
    else
      return (oldEntry :: oldRest,
        ⟨pk, newCt, BitString.listXor n [newKey, newPathSec]⟩ :: newRest)

/-- Canonical word-level height-`m` TreeKEM PCS real game: compromises `oldLeaf` and epoch-`t`
copath ciphertexts, executes a healing commit encrypting the iterated path-secret chain
`wordPathSecret treeKDF freshLeaf (k + 1)` under the same persistent copath KEM keys, and
challenges the real root commit secret `treeKDF (wordPathSecret treeKDF freshLeaf m) [true,
false]`. -/
@[expose] noncomputable def treeKEMPCSRealGame (m : ℕ)
    (treeKDF : List Bool → List Bool → List Bool)
    (A : TreeKEMPCSAdversary) (n : ℕ) : ProbComp Bool := do
  let oldLeaf ← BitString.sampleList n
  let freshLeaf ← BitString.sampleList n
  let (oldEntries, newEntries) ←
    sampleCopathHealingPair keyGen encaps treeKDF n oldLeaf freshLeaf m 0
  A n ⟨oldLeaf, oldEntries, newEntries,
    treeKDF (wordPathSecret treeKDF freshLeaf m) [true, false]⟩

/-- Canonical word-level height-`m` TreeKEM PCS ideal game: replaces the root commit secret with
an independent uniform `n`-bit string. -/
@[expose] noncomputable def treeKEMPCSIdealGame (m : ℕ)
    (treeKDF : List Bool → List Bool → List Bool)
    (A : TreeKEMPCSAdversary) (n : ℕ) : ProbComp Bool := do
  let oldLeaf ← BitString.sampleList n
  let freshLeaf ← BitString.sampleList n
  let (oldEntries, newEntries) ←
    sampleCopathHealingPair keyGen encaps treeKDF n oldLeaf freshLeaf m 0
  let commitIdeal ← BitString.sampleList n
  A n ⟨oldLeaf, oldEntries, newEntries, commitIdeal⟩

private noncomputable def treeKEMHybridGame (m j : ℕ)
    (treeKDF : List Bool → List Bool → List Bool)
    (useIdeal : Bool) (A : TreeKEMPCSAdversary) (n : ℕ) : ProbComp Bool := do
  let oldLeaf ← BitString.sampleList n
  let freshLeaf ← BitString.sampleList n
  let (oldEntries, newEntries) ←
    sampleCopathHealingPair keyGen encaps treeKDF n oldLeaf freshLeaf m j
  if useIdeal then
    let commitIdeal ← BitString.sampleList n
    A n ⟨oldLeaf, oldEntries, newEntries, commitIdeal⟩
  else
    A n ⟨oldLeaf, oldEntries, newEntries,
      treeKDF (wordPathSecret treeKDF freshLeaf m) [true, false]⟩

private noncomputable def sampleCopathWithChallenge
    (treeKDF : List Bool → List Bool → List Bool)
    (inp : CopathChallengeInput) (target : ℕ) :
    ℕ → ProbComp (List CopathEntry × List CopathEntry)
  | 0 => pure ([], [])
  | m + 1 => do
    let (oldRest, newRest) ← sampleCopathWithChallenge treeKDF inp target m
    let oldPathSec := wordPathSecret treeKDF inp.oldLeaf (m + 1)
    let newPathSec := wordPathSecret treeKDF inp.freshLeaf (m + 1)
    if m = target then
      let (oldKey, oldCt) ← encaps inp.secParam inp.pkCh
      let oldEntry : CopathEntry :=
        ⟨inp.pkCh, oldCt, BitString.listXor inp.secParam [oldKey, oldPathSec]⟩
      let newEntry : CopathEntry :=
        ⟨inp.pkCh, inp.ctCh, BitString.listXor inp.secParam [inp.keyCh, newPathSec]⟩
      return (oldEntry :: oldRest, newEntry :: newRest)
    else
      let (pk, _) ← keyGen inp.secParam
      let (oldKey, oldCt) ← encaps inp.secParam pk
      let oldEntry : CopathEntry :=
        ⟨pk, oldCt, BitString.listXor inp.secParam [oldKey, oldPathSec]⟩
      let (newKey, newCt) ← encaps inp.secParam pk
      if m < target then
        let mask ← BitString.sampleList inp.secParam
        return (oldEntry :: oldRest,
          ⟨pk, newCt, BitString.listXor inp.secParam [mask, newPathSec]⟩ :: newRest)
      else
        return (oldEntry :: oldRest,
          ⟨pk, newCt, BitString.listXor inp.secParam [newKey, newPathSec]⟩ :: newRest)

/-- Explicit KEM IND-CPA hybrid distinguisher at copath level `target < m`. -/
noncomputable def treeKEMHybridToKEMDistinguisher (m target : ℕ)
    (treeKDF : List Bool → List Bool → List Bool) (useIdeal : Bool)
    (A : TreeKEMPCSAdversary) : Distinguisher := fun n challenge => do
  let rest := dropDelimited challenge
  let oldLeaf ← BitString.sampleList n
  let freshLeaf ← BitString.sampleList n
  let inp : CopathChallengeInput :=
    ⟨n, oldLeaf, freshLeaf, undelimit challenge, undelimit rest, dropDelimited rest⟩
  let (oldEntries, newEntries) ← sampleCopathWithChallenge keyGen encaps treeKDF inp target m
  if useIdeal then
    let commitIdeal ← BitString.sampleList n
    A n ⟨oldLeaf, oldEntries, newEntries, commitIdeal⟩
  else
    A n ⟨oldLeaf, oldEntries, newEntries,
      treeKDF (wordPathSecret treeKDF freshLeaf m) [true, false]⟩

/-- Extract the copath ciphertext entries of level ciphertexts `cts` along `copathKeys` from level
`m - 1` down to `0`, matching `sampleCopathHealingPair`. -/
@[expose] def extractLevelEntries {h : ℕ}
    (copathKeys : (k : ℕ) → k < h → List Bool × List Bool) :
    (m : ℕ) → (hm : m ≤ h) →
    ((k : ℕ) → k < m → List (EncryptedNodeSecret h (List Bool × List Bool))) →
    List CopathEntry
  | 0, _, _ => []
  | m + 1, hm, cts =>
    let ctPair := (cts m (Nat.lt_succ_self m)).headD ⟨rootPos h, ([], [])⟩
    ⟨(copathKeys m hm).1, ctPair.ciphertext.1, ctPair.ciphertext.2⟩ ::
      extractLevelEntries copathKeys m (Nat.le_of_lt hm) (fun k hk => cts k (Nat.lt_succ_of_lt hk))

/-- Extract the copath ciphertext entries of an `UpdatePath` along `copathKeys` from level `h - 1`
down to `0`, matching `sampleCopathHealingPair`. -/
@[expose] def extractUpdatePathEntries {h : ℕ}
    (copathKeys : (k : ℕ) → k < h → List Bool × List Bool)
    (upd : UpdatePath h (List Bool) (List Bool × List Bool)) : List CopathEntry :=
  extractLevelEntries copathKeys h le_rfl upd.copathCiphertexts

/-- Sample `m` independent copath KEM key pairs from `keyGen n`. -/
@[expose] noncomputable def sampleCopathKeys (n : ℕ) :
    (m : ℕ) → ProbComp ((k : ℕ) → k < m → List Bool × List Bool)
  | 0 => pure fun _ hk => nomatch hk
  | m + 1 => do
    let prev ← sampleCopathKeys n m
    let kp ← keyGen n
    return fun k _ => if hlt : k < m then prev k hlt else kp

private theorem encryptCopathLevels_congr_copath {h : ℕ} {PK SK CT Secret : Type}
    (S : TreeKEMScheme PK SK CT Secret) {t₁ t₂ : PublicRatchetTree h PK}
    (sender : LeafIndex h) (s0 : Secret) :
    ∀ m (hm : m ≤ h),
      (∀ k (hk : k < m), t₁.node (copathNode sender k (lt_of_lt_of_le hk hm)) =
        t₂.node (copathNode sender k (lt_of_lt_of_le hk hm)) ∧
        (t₁.node (copathNode sender k (lt_of_lt_of_le hk hm))).isBlank = false) →
      encryptCopathLevels S t₁ sender s0 m hm = encryptCopathLevels S t₂ sender s0 m hm
  | 0, _, _ => rfl
  | m + 1, hm, hEq => by
    obtain ⟨hnode, hnb1⟩ := hEq m (Nat.lt_succ_self m)
    have hnb2 : (t₂.node (copathNode sender m hm)).isBlank = false := hnode ▸ hnb1
    have ih := encryptCopathLevels_congr_copath S sender s0 m (Nat.le_of_lt hm)
      fun k hk => hEq k (Nat.lt_succ_of_lt hk)
    simp only [encryptCopathLevels, ih, resolution_of_isBlank_false _ hnb1,
      resolution_of_isBlank_false _ hnb2, encryptToResolution, hnode]

private theorem extractLevelEntries_congr {h : ℕ}
    {ck₁ ck₂ : (k : ℕ) → k < h → List Bool × List Bool} :
    ∀ m (hm : m ≤ h)
      (cts : (k : ℕ) → k < m → List (EncryptedNodeSecret h (List Bool × List Bool))),
      (∀ k (hk : k < m), ck₁ k (lt_of_lt_of_le hk hm) = ck₂ k (lt_of_lt_of_le hk hm)) →
      extractLevelEntries ck₁ m hm cts = extractLevelEntries ck₂ m hm cts
  | 0, _, _, _ => rfl
  | m + 1, hm, cts, hEq => by
    simp only [extractLevelEntries, hEq m (Nat.lt_succ_self m),
      extractLevelEntries_congr m (Nat.le_of_lt hm) _ fun k hk => hEq k (Nat.lt_succ_of_lt hk)]

private theorem eval_sampleCopathKeys_levels
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (deriveKP : ℕ → List Bool → List Bool × List Bool)
    (treeKDF : List Bool → List Bool → List Bool)
    (hlen : ∀ key query, query.length = 2 → (treeKDF key query).length = key.length)
    (n : ℕ) (oldLeaf freshLeaf : { s : List Bool // s.length = n }) {h : ℕ}
    (sender : LeafIndex h) :
    ∀ (m : ℕ) (hm : m ≤ h) (tail : (k : ℕ) → k < h → List Bool × List Bool),
      (ProbComp.eval (do
        let prefixKeys ← sampleCopathKeys keyGen n m
        let ck : (k : ℕ) → k < h → List Bool × List Bool :=
          fun k hk => if hlt : k < m then prefixKeys k hlt else tail k hk
        let S := wordTreeKEMScheme encaps decaps deriveKP treeKDF hlen n
        let t0 := populatedCopathTree sender (fun k hk => (ck k hk).1)
        let ctsOld ← encryptCopathLevels S t0 sender oldLeaf m hm
        let ctsNew ← encryptCopathLevels S t0 sender freshLeaf m hm
        return (extractLevelEntries ck m hm ctsOld, extractLevelEntries ck m hm ctsNew))) =
      ProbComp.eval (sampleCopathHealingPair keyGen encaps treeKDF n
        oldLeaf.val freshLeaf.val m 0)
  | 0, _, _ => by
    simp [sampleCopathKeys, encryptCopathLevels, extractLevelEntries, sampleCopathHealingPair]
  | m + 1, hm, tail => by
    simp only [sampleCopathHealingPair, Nat.not_lt_zero, ↓reduceIte, ProbComp.eval_bind]
    rw [← eval_sampleCopathKeys_levels decaps deriveKP treeKDF hlen n oldLeaf freshLeaf sender
      m (Nat.le_of_lt hm) tail]
    simp only [sampleCopathKeys, encryptCopathLevels, pmf_norm]
    refine congrArg _ (funext fun prefixKeys => ?_)
    have hcongr (kp : List Bool × List Bool) (s : { s : List Bool // s.length = n }) :
        encryptCopathLevels (wordTreeKEMScheme encaps decaps deriveKP treeKDF hlen n)
          (populatedCopathTree sender (fun k hk => (if hlt : k < m + 1 then
            (if hlt' : k < m then prefixKeys k hlt' else kp) else tail k hk).1))
          sender s m (Nat.le_of_lt hm) =
        encryptCopathLevels (wordTreeKEMScheme encaps decaps deriveKP treeKDF hlen n)
          (populatedCopathTree sender (fun k hk => (if hlt' : k < m then prefixKeys k hlt'
            else tail k hk).1))
          sender s m (Nat.le_of_lt hm) :=
      encryptCopathLevels_congr_copath _ sender s m (Nat.le_of_lt hm) fun k hk => by
        simp [populatedCopathTree, PublicTreeNode.isBlank, hk, hk.le,
          lt_of_lt_of_le hk (Nat.le_of_lt hm)]
    have hltH : m < h := hm
    have htop (kp : List Bool × List Bool) :
        ((populatedCopathTree sender (fun k hk => (if hlt : k < m + 1 then
            (if hlt' : k < m then prefixKeys k hlt' else kp) else tail k hk).1)).node
          (copathNode sender m hm)).isBlank = false := by
      simp [populatedCopathTree, PublicTreeNode.isBlank, hltH]
    have hcont (kp : List Bool × List Bool) :
        ((populatedCopathTree sender (fun k hk => (if hlt : k < m + 1 then
            (if hlt' : k < m then prefixKeys k hlt' else kp) else tail k hk).1)).node
          (copathNode sender m hm)).publicKey = some kp.1 := by
      simp [populatedCopathTree, hltH]
    have hextr (kp : List Bool × List Bool)
        (cts : (k : ℕ) → k < m → List (EncryptedNodeSecret h (List Bool × List Bool))) :
        extractLevelEntries (fun k hk => if hlt : k < m + 1 then
            (if hlt' : k < m then prefixKeys k hlt' else kp) else tail k hk)
          m (Nat.le_of_lt hm) cts =
        extractLevelEntries (fun k hk => if hlt' : k < m then prefixKeys k hlt' else tail k hk)
          m (Nat.le_of_lt hm) cts :=
      extractLevelEntries_congr m (Nat.le_of_lt hm) cts fun k hk => by
        simp [hk, hk.le]
    have htrim {α : Type} (prev : (k : ℕ) → k < m → α) (lvl : α) :
        (fun k (hk : k < m) => if hlt : k < m then prev k hlt else lvl) = prev := by
      funext k hk; simp [hk]
    simp_rw [hcongr, fun kp => resolution_of_isBlank_false _ (htop kp), encryptToResolution, hcont]
    simp only [extractLevelEntries, Nat.lt_succ_self, Nat.lt_irrefl, ↓reduceDIte, htrim, hextr]
    have hps (s : { s : List Bool // s.length = n }) :
        (pathSecretAt (wordTreeKEMScheme encaps decaps deriveKP treeKDF hlen n) s (m + 1)).val =
          wordPathSecret treeKDF s.val (m + 1) :=
      val_pathSecretAt_wordTreeKEMScheme encaps decaps deriveKP treeKDF hlen n s (m + 1)
    have hS : (wordTreeKEMScheme encaps decaps deriveKP treeKDF hlen n).encryptPathSecret =
        fun pk s => do
          let (kemKey, ct) ← encaps n pk
          return (ct, BitString.listXor n [kemKey, s.val]) := rfl
    simp only [hS, hps, pmf_norm]
    pmf_swap

/-- **Typed-to-word TreeKEM PCS bridge**: on a height-`m` public ratchet tree whose `m` copath
nodes of `sender` hold independent persistent KEM public keys from `keyGen n`, running two
consecutive epochs of `treeKEMCreateCommit` on `wordTreeKEMScheme` (compromised epoch `t` with
`oldLeaf`, followed by healing epoch `t + 1` with `freshLeaf` on the updated `MemberState`) and
presenting `(oldLeaf, oldCopathEntries, newCopathEntries, commitSecret)` to `A` has the exact same
distribution as `treeKEMPCSRealGame`. -/
theorem eval_twoEpoch_wordTreeKEM_eq
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (deriveKP : ℕ → List Bool → List Bool × List Bool)
    (treeKDF : List Bool → List Bool → List Bool)
    (hlen : ∀ key query, query.length = 2 → (treeKDF key query).length = key.length)
    (m : ℕ) (sender : LeafIndex m) (A : TreeKEMPCSAdversary) (n : ℕ) :
    ProbComp.eval (treeKEMPCSRealGame keyGen encaps m treeKDF A n) =
      ProbComp.eval (do
        let oldLeaf ← BitString.sampleList n
        let freshLeaf ← BitString.sampleList n
        let copathKeys ← sampleCopathKeys keyGen n m
        let S := wordTreeKEMScheme encaps decaps deriveKP treeKDF hlen n
        let st0 : MemberState m (List Bool) (List Bool) { s : List Bool // s.length = n } :=
          ⟨populatedCopathTree sender (fun k hk => (copathKeys k hk).1), ⟨sender, fun _ _ => none⟩⟩
        let (st1, cOld) ← treeKEMCreateCommit S st0
          ⟨List.ofFn (BitString.ofList n oldLeaf), List.length_ofFn⟩
        let (_, cNew) ← treeKEMCreateCommit S st1
          ⟨List.ofFn (BitString.ofList n freshLeaf), List.length_ofFn⟩
        A n ⟨oldLeaf, extractUpdatePathEntries copathKeys cOld.updatePath,
          extractUpdatePathEntries copathKeys cNew.updatePath, cNew.commitSecret.val⟩) := by
  simp only [treeKEMPCSRealGame, pmf_norm, BitString.eval_sampleList]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun oldLeaf hold => ?_
  refine Probability.PMF.bind_congr_on_support _ _ _ fun freshLeaf hfresh => ?_
  let oSub : { s : List Bool // s.length = n } :=
    ⟨List.ofFn (BitString.ofList n oldLeaf), List.length_ofFn⟩
  let fSub : { s : List Bool // s.length = n } :=
    ⟨List.ofFn (BitString.ofList n freshLeaf), List.length_ofFn⟩
  have h1 := eval_sampleCopathKeys_levels keyGen encaps decaps deriveKP treeKDF hlen n oSub fSub
    sender m le_rfl (fun _ _ => ([], []))
  have hck (ck : (k : ℕ) → k < m → List Bool × List Bool) :
      (fun k (hk : k < m) => if hlt : k < m then ck k hlt else ([], [])) = ck :=
    funext fun _ => funext fun hk => dite_eq_left hk
  have hck1 (ck : (k : ℕ) → k < m → List Bool × List Bool) :
      (fun k (hk : k < m) => (if hlt : k < m then ck k hlt else ([], [])).1) =
        fun k hk => (ck k hk).1 :=
    funext fun _ => funext fun hk => congrArg Prod.fst (dite_eq_left hk)
  simp only [hck, hck1] at h1
  have hoVal : oSub.val = oldLeaf :=
    BitString.ofFn_ofList (BitString.length_of_mem_support_uniformList hold)
  have hfVal : fSub.val = freshLeaf :=
    BitString.ofFn_ofList (BitString.length_of_mem_support_uniformList hfresh)
  rw [hoVal, hfVal] at h1
  have h2 := congrArg (fun p => p.bind fun q =>
    ProbComp.eval (A n ⟨oldLeaf, q.1, q.2, treeKDF (wordPathSecret treeKDF freshLeaf m)
      [true, false]⟩)) h1.symm
  refine h2.trans ?_
  simp only [treeKEMCreateCommit, extractUpdatePathEntries, applyUpdateSenderPrivate, pmf_norm]
  refine congrArg _ (funext fun ck => ?_)
  have hupd (ctsOld : (k : ℕ) → k < m → List (EncryptedNodeSecret m (List Bool × List Bool))) :
      encryptCopathLevels (wordTreeKEMScheme encaps decaps deriveKP treeKDF hlen n)
        (applyUpdatePathPublic (populatedCopathTree sender (fun k hk => (ck k hk).1))
          ⟨sender, fun k _ =>
            ((wordTreeKEMScheme encaps decaps deriveKP treeKDF hlen n).deriveKeyPair
              (pathSecretAt (wordTreeKEMScheme encaps decaps deriveKP treeKDF hlen n) oSub k)).1,
            ctsOld⟩)
        sender fSub m le_rfl =
      encryptCopathLevels (wordTreeKEMScheme encaps decaps deriveKP treeKDF hlen n)
        (populatedCopathTree sender (fun k hk => (ck k hk).1)) sender fSub m le_rfl :=
    encryptCopathLevels_congr_copath _ sender fSub m le_rfl fun k hk => by
      have hcop := applyUpdatePathPublic_copathNode
        (populatedCopathTree sender (fun j hj => (ck j hj).1))
        ⟨sender, fun j _ => ((wordTreeKEMScheme encaps decaps deriveKP treeKDF hlen n).deriveKeyPair
          (pathSecretAt (wordTreeKEMScheme encaps decaps deriveKP treeKDF hlen n) oSub j)).1,
          ctsOld⟩ k hk
      rw [hcop]
      exact ⟨rfl, by simp [populatedCopathTree, PublicTreeNode.isBlank, hk]⟩
  have hcs : ((wordTreeKEMScheme encaps decaps deriveKP treeKDF hlen n).deriveCommitSecret
      (pathSecretAt (wordTreeKEMScheme encaps decaps deriveKP treeKDF hlen n) fSub m)).val =
      treeKDF (wordPathSecret treeKDF freshLeaf m) [true, false] := by
    change treeKDF
      (pathSecretAt (wordTreeKEMScheme encaps decaps deriveKP treeKDF hlen n) fSub m).val
      [true, false] = _
    rw [val_pathSecretAt_wordTreeKEMScheme, hfVal]
  refine congrArg _ (funext fun ctsOld => ?_)
  rw [hupd ctsOld]
  refine congrArg _ (funext fun ctsNew => ?_)
  rw [hcs]

private theorem sampleCopathHealingPair_eq_of_le (treeKDF : List Bool → List Bool → List Bool)
    (n : ℕ) (oldLeaf freshLeaf : List Bool) :
    ∀ m j₁ j₂, m ≤ j₁ → m ≤ j₂ →
      sampleCopathHealingPair keyGen encaps treeKDF n oldLeaf freshLeaf m j₁ =
        sampleCopathHealingPair keyGen encaps treeKDF n oldLeaf freshLeaf m j₂
  | 0, _, _, _, _ => rfl
  | m + 1, j₁, j₂, h1, h2 => by
    simp only [sampleCopathHealingPair, ite_eq_left (by omega : m < j₁),
      ite_eq_left (by omega : m < j₂),
      sampleCopathHealingPair_eq_of_le treeKDF n oldLeaf freshLeaf m j₁ j₂ (by omega) (by omega)]

private theorem eval_sampleCopathWithChallenge_of_le (treeKDF : List Bool → List Bool → List Bool)
    (inp : CopathChallengeInput) (target : ℕ) :
    ∀ m, m ≤ target →
      ProbComp.eval (sampleCopathWithChallenge keyGen encaps treeKDF inp target m) =
        ProbComp.eval (sampleCopathHealingPair keyGen encaps treeKDF inp.secParam
          inp.oldLeaf inp.freshLeaf m target)
  | 0, _ => rfl
  | m + 1, hm => by
    simp only [sampleCopathWithChallenge, sampleCopathHealingPair,
      ite_eq_right (by omega : m ≠ target), ite_eq_left (by omega : m < target),
      ProbComp.eval_bind,
      eval_sampleCopathWithChallenge_of_le treeKDF inp target m (by omega)]

private theorem eval_bind_sampleCopathWithChallenge (treeKDF : List Bool → List Bool → List Bool)
    (ideal : Bool) (n : ℕ) (oldLeaf freshLeaf : List Bool) (target : ℕ) : ∀ m, target < m →
      ((ProbComp.eval (keyGen n)).bind fun keys => (ProbComp.eval (encaps n keys.1)).bind fun enc =>
        if ideal then (BitString.uniformList n).bind fun keyIdeal =>
          ProbComp.eval (sampleCopathWithChallenge keyGen encaps treeKDF
            ⟨n, oldLeaf, freshLeaf, keys.1, keyIdeal, enc.2⟩ target m)
        else ProbComp.eval (sampleCopathWithChallenge keyGen encaps treeKDF
          ⟨n, oldLeaf, freshLeaf, keys.1, enc.1, enc.2⟩ target m)) =
      ProbComp.eval (sampleCopathHealingPair keyGen encaps treeKDF n oldLeaf freshLeaf m
        (if ideal then target + 1 else target))
  | 0, h => nomatch h
  | m + 1, hm => by
    by_cases hmt : m = target
    · subst hmt
      cases ideal
      · simp only [sampleCopathWithChallenge, sampleCopathHealingPair, Bool.false_eq_true,
          ↓reduceIte, Nat.lt_irrefl, pmf_norm]
        simp_rw [eval_sampleCopathWithChallenge_of_le keyGen encaps treeKDF _ m m le_rfl]
        pmf_swap
      · simp only [sampleCopathWithChallenge, sampleCopathHealingPair, ↓reduceIte,
          Nat.lt_succ_self, pmf_norm, BitString.eval_sampleList]
        simp_rw [eval_sampleCopathWithChallenge_of_le keyGen encaps treeKDF _ m m le_rfl,
          sampleCopathHealingPair_eq_of_le keyGen encaps treeKDF n oldLeaf freshLeaf m m (m + 1)
            le_rfl (Nat.le_succ m)]
        pmf_swap
    · have ih :=
        eval_bind_sampleCopathWithChallenge treeKDF ideal n oldLeaf freshLeaf target m (by omega)
      cases ideal <;>
        (simp only [sampleCopathWithChallenge, sampleCopathHealingPair, ite_eq_right hmt,
          ite_eq_right (by omega : ¬ m < target), ite_eq_right (by omega : ¬ m < target + 1),
          Bool.false_eq_true, ↓reduceIte, pmf_norm] at ih ⊢
         rw [← ih]
         pmf_swap)

private theorem eval_kemGame_treeKEMHybrid (treeKDF : List Bool → List Bool → List Bool)
    (ideal : Bool) {m target : ℕ} (ht : target < m)
    (useIdeal : Bool) (A : TreeKEMPCSAdversary) (n : ℕ) :
    (if ideal then ProbComp.eval (kemIdealGame id keyGen encaps
        (treeKEMHybridToKEMDistinguisher keyGen encaps m target treeKDF useIdeal A) n)
      else ProbComp.eval (kemRealGame keyGen encaps
        (treeKEMHybridToKEMDistinguisher keyGen encaps m target treeKDF useIdeal A) n)) =
    ProbComp.eval (treeKEMHybridGame keyGen encaps m (if ideal then target + 1 else target)
      treeKDF useIdeal A n) := by
  have hstep (o f : List Bool) :=
    eval_bind_sampleCopathWithChallenge keyGen encaps treeKDF ideal n o f target m ht
  cases ideal <;> cases useIdeal <;>
    (simp only [kemRealGame, kemIdealGame, kemIdealGameWith, kemRealGameWith,
      treeKEMHybridToKEMDistinguisher, treeKEMHybridGame, encKEMChallenge, encProd_apply,
      encBits_apply, undelimit_delimit_append, dropDelimited_delimit_append, id_eq,
      Bool.false_eq_true, ↓reduceIte, pmf_norm, BitString.eval_sampleList] at hstep ⊢
     simp_rw [← hstep, PMF.bind_bind]
     pmf_swap)

private theorem eval_sampleCopathHealingPair_full_eq_nil
    (treeKDF : List Bool → List Bool → List Bool) (n : ℕ) (oldLeaf freshLeaf : List Bool) : ∀ m,
    ProbComp.eval (sampleCopathHealingPair keyGen encaps treeKDF n oldLeaf freshLeaf m m) =
      ProbComp.eval (sampleCopathHealingPair keyGen encaps treeKDF n oldLeaf [] m m)
  | 0 => rfl
  | m + 1 => by
    simp only [sampleCopathHealingPair, ite_eq_left (by omega : m < m + 1),
      sampleCopathHealingPair_eq_of_le keyGen encaps treeKDF n oldLeaf freshLeaf m (m + 1) m
        (Nat.le_succ m) le_rfl,
      sampleCopathHealingPair_eq_of_le keyGen encaps treeKDF n oldLeaf [] m (m + 1) m
        (Nat.le_succ m) le_rfl,
      pmf_norm, BitString.eval_sampleList,
      eval_sampleCopathHealingPair_full_eq_nil treeKDF n oldLeaf freshLeaf m]
    refine congrArg _ (funext fun r => congrArg _ (funext fun k => congrArg _ (funext fun eOld =>
      congrArg _ (funext fun eNew => ?_))))
    let f (x : List Bool) :=
      PMF.pure ((⟨k.1, eOld.2, BitString.listXor n [eOld.1,
        wordPathSecret treeKDF oldLeaf (m + 1)]⟩ : CopathEntry) :: r.1,
        (⟨k.1, eNew.2, x⟩ : CopathEntry) :: r.2)
    exact (BitString.uniformList_bind_listXor_left n _ f).trans
      (BitString.uniformList_bind_listXor_left n _ f).symm

/-- When `encaps` outputs an independent uniform `n`-bit key (as in idealized non-vacuity
witnesses), `sampleCopathHealingPair` at `j = 0` is independent of `freshLeaf`. -/
theorem eval_sampleCopathHealingPair_indep_freshLeaf
    (ctDist : ℕ → List Bool → PMF (List Bool))
    (hencaps : ∀ n pk, ProbComp.eval (encaps n pk) =
      (BitString.uniformList n).bind fun k => (ctDist n pk).map fun ct => (k, ct))
    (treeKDF : List Bool → List Bool → List Bool)
    (n : ℕ) (oldLeaf fresh₁ fresh₂ : List Bool) : ∀ m,
    ProbComp.eval (sampleCopathHealingPair keyGen encaps treeKDF n oldLeaf fresh₁ m 0) =
      ProbComp.eval (sampleCopathHealingPair keyGen encaps treeKDF n oldLeaf fresh₂ m 0)
  | 0 => rfl
  | k + 1 => by
    simp only [sampleCopathHealingPair, Nat.not_lt_zero, ↓reduceIte, pmf_norm, hencaps,
      eval_sampleCopathHealingPair_indep_freshLeaf ctDist hencaps treeKDF n oldLeaf fresh₁ fresh₂ k]
    refine congrArg _ (funext fun r => congrArg _ (funext fun kp => congrArg _ (funext fun ok =>
      congrArg _ (funext fun oct => ?_))))
    let f (x : List Bool) := (ctDist n kp.1).bind fun nct =>
      PMF.pure ((⟨kp.1, oct, BitString.listXor n [ok,
        wordPathSecret treeKDF oldLeaf (k + 1)]⟩ : CopathEntry) :: r.1,
        (⟨kp.1, nct, x⟩ : CopathEntry) :: r.2)
    exact (BitString.uniformList_bind_listXor_left n _ f).trans
      (BitString.uniformList_bind_listXor_left n _ f).symm

private noncomputable def treeKEMPCSPostproc (m : ℕ)
    (treeKDF : List Bool → List Bool → List Bool) (A : TreeKEMPCSAdversary) :
    Distinguisher := fun n commitSec => do
  let oldLeaf ← BitString.sampleList n
  let (oldEntries, newEntries) ←
    sampleCopathHealingPair keyGen encaps treeKDF n oldLeaf [] m m
  A n ⟨oldLeaf, oldEntries, newEntries, commitSec⟩

private noncomputable def treeKEMPathPostproc (m : ℕ)
    (treeKDF : List Bool → List Bool → List Bool) (A : TreeKEMPCSAdversary) :
    Distinguisher := fun n rootPathSec =>
  treeKEMPCSPostproc keyGen encaps m treeKDF A n (treeKDF rootPathSec [true, false])

end ComputationalPCS

section ComputationalPCSSecurity

variable {keyGen : ℕ → ProbComp (List Bool × List Bool)}
variable {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}

/-- `sampleCopathHealingPair` is uniform strict PPT for fixed tree height `m` and threshold `j`. -/
theorem isPPTOn_sampleCopathHealingPair
    {treeKDF : List Bool → List Bool → List Bool}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2))
    (hkdf : ComputableInPolyTime (fun p : List Bool × List Bool => treeKDF p.1 p.2)
      (encProd encBits encBits) encBits) (j : ℕ) : ∀ m,
    IsPPTOn (encProd encUnary (encProd encBits encBits))
      (encProd (encList encCopathEntry) (encList encCopathEntry))
      (fun p => sampleCopathHealingPair keyGen encaps treeKDF p.1 p.2.1 p.2.2 m j)
  | 0 => by realize_ppt [sampleCopathHealingPair]
  | m + 1 => by
    have _ := isPPTOn_sampleCopathHealingPair hkeyGen hencaps hkdf j m
    have _ := computableInPolyTime_wordPathSecret hkdf (m + 1)
    realize_ppt [sampleCopathHealingPair]

section PrivatePPT

variable (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
variable (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
  (fun p => encaps p.1 p.2))
include hkeyGen hencaps

private theorem isPPTOn_sampleCopathWithChallenge
    {treeKDF : List Bool → List Bool → List Bool}
    (hkdf : ComputableInPolyTime (fun p : List Bool × List Bool => treeKDF p.1 p.2)
      (encProd encBits encBits) encBits) (target : ℕ) : ∀ m,
    IsPPTOn encCopathChallengeInput (encProd (encList encCopathEntry) (encList encCopathEntry))
      (fun inp => sampleCopathWithChallenge keyGen encaps treeKDF inp target m)
  | 0 => by realize_ppt [sampleCopathWithChallenge]
  | m + 1 => by
    have _ := isPPTOn_sampleCopathWithChallenge hkdf target m
    have _ := computableInPolyTime_wordPathSecret hkdf (m + 1)
    realize_ppt [sampleCopathWithChallenge]

private theorem isPPT_treeKEMPCSPostproc (m : ℕ)
    {treeKDF : List Bool → List Bool → List Bool}
    (hkdf : ComputableInPolyTime (fun p : List Bool × List Bool => treeKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    {A : TreeKEMPCSAdversary} (hA : A.IsPPT) :
    IsPPT encBool (treeKEMPCSPostproc keyGen encaps m treeKDF A) := by
  dsimp only [TreeKEMPCSAdversary.IsPPT] at hA
  have _ := isPPTOn_sampleCopathHealingPair hkeyGen hencaps hkdf m m
  realize_ppt [treeKEMPCSPostproc]

private theorem isPPT_treeKEMPathPostproc (m : ℕ)
    {treeKDF : List Bool → List Bool → List Bool}
    (hkdf : ComputableInPolyTime (fun p : List Bool × List Bool => treeKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    {A : TreeKEMPCSAdversary} (hA : A.IsPPT) :
    IsPPT encBool (treeKEMPathPostproc keyGen encaps m treeKDF A) := by
  have _ := isPPT_treeKEMPCSPostproc hkeyGen hencaps m hkdf hA
  realize_ppt [treeKEMPathPostproc]

/-- `treeKEMHybridToKEMDistinguisher` is uniform strict PPT for every fixed `m` and `target`. -/
theorem isPPT_treeKEMHybridToKEMDistinguisher (m target : ℕ)
    {treeKDF : List Bool → List Bool → List Bool}
    (hkdf : ComputableInPolyTime (fun p : List Bool × List Bool => treeKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (useIdeal : Bool) {A : TreeKEMPCSAdversary} (hA : A.IsPPT) :
    IsPPT encBool
      (treeKEMHybridToKEMDistinguisher keyGen encaps m target treeKDF useIdeal A) := by
  dsimp only [TreeKEMPCSAdversary.IsPPT] at hA
  have _ := isPPTOn_sampleCopathWithChallenge hkeyGen hencaps hkdf target m
  have _ := computableInPolyTime_wordPathSecret hkdf m
  realize_ppt [treeKEMHybridToKEMDistinguisher]

private theorem treeKEMHybrid_walk (m : ℕ) {treeKDF : List Bool → List Bool → List Bool}
    (hkem : KEMINDCPA id keyGen encaps)
    (hkdfPoly : ComputableInPolyTime (fun p : List Bool × List Bool => treeKDF p.1 p.2)
      (encProd encBits encBits) encBits) (useIdeal : Bool) : ∀ j, j ≤ m →
      Game.Indistinguishable
        (fun A n => ProbComp.eval (treeKEMHybridGame keyGen encaps m 0 treeKDF useIdeal A n))
        (fun A n => ProbComp.eval (treeKEMHybridGame keyGen encaps m j treeKDF useIdeal A n))
        TreeKEMPCSAdversary.IsPPT
  | 0, _ => Game.Indistinguishable.refl _ _
  | j + 1, hj =>
    (treeKEMHybrid_walk m hkem hkdfPoly useIdeal j (Nat.le_of_lt hj)).trans
      fun A hA => (hkem _ (isPPT_treeKEMHybridToKEMDistinguisher hkeyGen hencaps m j hkdfPoly
        useIdeal hA)).congr fun n => by
          have h0 := eval_kemGame_treeKEMHybrid keyGen encaps treeKDF false hj useIdeal A n
          have h1 := eval_kemGame_treeKEMHybrid keyGen encaps treeKDF true hj useIdeal A n
          simp only [Bool.false_eq_true, ↓reduceIte] at h0 h1
          dsimp only
          rw [h0, h1]

end PrivatePPT

/-- **Intermediate Step — Passive Fixed-Height-`m` TreeKEM PCS Healing**: falls short of full
adaptive active-adversary CGKA security ([RFC9420], [AlwenCorettiDodisTse2020]) because it fixes
the tree height `m : ℕ`, models passive epoch-boundary compromise of the updating leaf's prior
secret `leakedOldLeaf` and epoch-`t` copath ciphertexts under persistent uncompromised
singleton-resolution copath KEM public keys, omits fresh direct-path public keys from the
adversary view, and omits an active delivery service and malicious proposals. Under
`Encryption.KEMINDCPA` for `(keyGen, encaps)` and `PseudorandomFunctionOver (fun _ => 2) id
treeKDF`, executing an uncorrupted healing commit encrypting `wordPathSecret treeKDF freshLeaf
(k + 1)` under the `m` persistent copath KEM public keys restores indistinguishability of the root
commit secret `treeKDF (wordPathSecret treeKDF freshLeaf m) [true, false]` against every uniform
strict PPT `TreeKEMPCSAdversary`. -/
theorem treeKEM_passivePCSHealing_step (m : ℕ) {treeKDF : List Bool → List Bool → List Bool}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2)) (hkem : KEMINDCPA id keyGen encaps)
    (hkdf : PseudorandomFunctionOver (fun _ => 2) id treeKDF) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (treeKEMPCSRealGame keyGen encaps m treeKDF A n))
      (fun A n => ProbComp.eval (treeKEMPCSIdealGame keyGen encaps m treeKDF A n))
      TreeKEMPCSAdversary.IsPPT := by
  have hpath := indistinguishable_iterate_twoBitPRF hkdf false false m
  have hcomm := indistinguishable_twoBitPRF hkdf true false
  have hmid1 : Game.Indistinguishable
      (fun A n => ProbComp.eval (treeKEMHybridGame keyGen encaps m m treeKDF false A n))
      (fun A n => distinguishingGame (generatorEnsemble (fun s => treeKDF s [true, false]) n)
        (treeKEMPCSPostproc keyGen encaps m treeKDF A n))
      TreeKEMPCSAdversary.IsPPT := fun A hA =>
    (hpath _ (isPPT_treeKEMPathPostproc hkeyGen hencaps m hkdf.polyTime hA)).congr fun n => by
      have hL : ProbComp.eval (treeKEMHybridGame keyGen encaps m m treeKDF false A n) =
          distinguishingGame (generatorEnsemble (fun s => wordPathSecret treeKDF s m) n)
            (treeKEMPathPostproc keyGen encaps m treeKDF A n) := by
        simp only [treeKEMHybridGame, Bool.false_eq_true, ↓reduceIte, distinguishingGame_eq_bind,
          generatorEnsemble, treeKEMPathPostproc, treeKEMPCSPostproc, pmf_norm,
          BitString.eval_sampleList]
        simp_rw [eval_sampleCopathHealingPair_full_eq_nil]
        pmf_swap
      have hR : distinguishingGame (BitString.uniformList n)
          (treeKEMPathPostproc keyGen encaps m treeKDF A n) =
          distinguishingGame (generatorEnsemble (fun s => treeKDF s [true, false]) n)
            (treeKEMPCSPostproc keyGen encaps m treeKDF A n) := by
        simp only [distinguishingGame_eq_bind, generatorEnsemble, treeKEMPathPostproc, pmf_norm]
      dsimp only
      rw [hL, hR]
      rfl
  have hmid2 : Game.Indistinguishable
      (fun A n => distinguishingGame (generatorEnsemble (fun s => treeKDF s [true, false]) n)
        (treeKEMPCSPostproc keyGen encaps m treeKDF A n))
      (fun A n => ProbComp.eval (treeKEMHybridGame keyGen encaps m m treeKDF true A n))
      TreeKEMPCSAdversary.IsPPT := fun A hA =>
    (hcomm _ (isPPT_treeKEMPCSPostproc hkeyGen hencaps m hkdf.polyTime hA)).congr fun n => by
      have hR : ProbComp.eval (treeKEMHybridGame keyGen encaps m m treeKDF true A n) =
          distinguishingGame (BitString.uniformList n)
            (treeKEMPCSPostproc keyGen encaps m treeKDF A n) := by
        simp only [treeKEMHybridGame, ↓reduceIte, distinguishingGame_eq_bind, treeKEMPCSPostproc,
          pmf_norm, BitString.eval_sampleList]
        simp_rw [eval_sampleCopathHealingPair_full_eq_nil]
        pmf_swap
      dsimp only
      rw [hR]
  have hrealEq (A : TreeKEMPCSAdversary) (n : ℕ) :
      treeKEMPCSRealGame keyGen encaps m treeKDF A n =
        treeKEMHybridGame keyGen encaps m 0 treeKDF false A n := rfl
  have hidealEq (A : TreeKEMPCSAdversary) (n : ℕ) :
      treeKEMPCSIdealGame keyGen encaps m treeKDF A n =
        treeKEMHybridGame keyGen encaps m 0 treeKDF true A n := rfl
  simp_rw [hrealEq, hidealEq]
  exact (((treeKEMHybrid_walk hkeyGen hencaps m hkem hkdf.polyTime false m le_rfl).trans
    hmid1).trans hmid2).trans
    (treeKEMHybrid_walk hkeyGen hencaps m hkem hkdf.polyTime true m le_rfl).symm

end ComputationalPCSSecurity

/-! ### Checked Non-Vacuity and Negative Attack Witnesses -/

private def otpTreeKEMScheme (n : ℕ) :
    TreeKEMScheme (BitString n) (BitString n) (BitString n) (BitString n) :=
  ⟨id, fun s => (s, s), id, fun pk s => pure (fun i => pk i ^^ s i),
    fun sk ct => some (fun i => sk i ^^ ct i)⟩

private example (n : ℕ) : (otpTreeKEMScheme n).Correct := by
  intro nodeSec pathSec ct hct
  supp_cases hct [otpTreeKEMScheme]
  simp only [otpTreeKEMScheme, Option.some.injEq]
  exact funext fun i => by cases nodeSec i <;> cases pathSec i <;> rfl

-- Non-vacuity witness for `treeKEMPCSRealGame`: exact `Game.advantage = 0` for all adversaries.
private example (m : ℕ) (A : TreeKEMPCSAdversary) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (treeKEMPCSRealGame idealWordKeyGen idealWordEncaps m (fun s _ => s) A n))
      (ProbComp.eval (treeKEMPCSIdealGame idealWordKeyGen idealWordEncaps m (fun s _ => s) A n)) =
      0 := by
  suffices ProbComp.eval
      (treeKEMPCSRealGame idealWordKeyGen idealWordEncaps m (fun s _ => s) A n) =
      ProbComp.eval (treeKEMPCSIdealGame idealWordKeyGen idealWordEncaps m (fun s _ => s) A n) by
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
  simp only [treeKEMPCSRealGame, treeKEMPCSIdealGame, hid, pmf_norm, BitString.eval_sampleList]
  refine congrArg _ (funext fun oldLeaf => ?_)
  simp_rw [eval_sampleCopathHealingPair_indep_freshLeaf idealWordKeyGen idealWordEncaps
    (fun k _ => BitString.uniformList k) henc (fun s _ => s) n oldLeaf _ [] m]
  pmf_swap

private def brokenTreeKEMPCSAttacker (treeKDF : List Bool → List Bool → List Bool) :
    TreeKEMPCSAdversary := fun n view =>
  let entry := view.newCopathEntries.headD ⟨[], [], []⟩
  let pathSec1 := BitString.listXor n [List.replicate n false, entry.maskedSecret]
  pure (treeKDF pathSec1 [true, false] == view.challengeCommitSecret)

private theorem isPPT_brokenTreeKEMPCSAttacker {treeKDF : List Bool → List Bool → List Bool}
    (hkdf : ComputableInPolyTime (fun p : List Bool × List Bool => treeKDF p.1 p.2)
      (encProd encBits encBits) encBits) :
    (brokenTreeKEMPCSAttacker treeKDF).IsPPT := by
  realize_ppt [TreeKEMPCSAdversary.IsPPT, brokenTreeKEMPCSAttacker]

-- Negative witness for `treeKEMPCSRealGame` / `treeKEMPCSIdealGame` under static copath KEM keys.
private example {treeKDF : List Bool → List Bool → List Bool}
    (hkdf : ComputableInPolyTime (fun p : List Bool × List Bool => treeKDF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hlen : ∀ key query, query.length = 2 → (treeKDF key query).length = key.length) :
    ¬ Game.Indistinguishable
      (fun A n => ProbComp.eval (treeKEMPCSRealGame brokenStaticKeyGen brokenStaticEncaps 1
        treeKDF A n))
      (fun A n => ProbComp.eval (treeKEMPCSIdealGame brokenStaticKeyGen brokenStaticEncaps 1
        treeKDF A n))
      TreeKEMPCSAdversary.IsPPT := by
  refine Game.not_indistinguishable_of_pure_true_uniformList (isPPT_brokenTreeKEMPCSAttacker hkdf)
    BitString.uniformList
    (fun _ fresh => treeKDF (treeKDF fresh [false, false]) [true, false])
    (fun n fresh hf => ?_) (fun n => ?_) (fun n => ?_)
  · have h1 : (treeKDF fresh [false, false]).length = n := by
      simpa [BitString.length_of_mem_support_uniformList hf] using hlen fresh [false, false] rfl
    simpa [h1] using hlen (treeKDF fresh [false, false]) [true, false] rfl
  · simp only [treeKEMPCSRealGame, sampleCopathHealingPair, brokenStaticKeyGen, brokenStaticEncaps,
      brokenTreeKEMPCSAttacker, Nat.not_lt_zero, ↓reduceIte, List.headD_cons, wordPathSecret_succ,
      wordPathSecret_zero, pmf_norm, BitString.eval_sampleList, PMF.bind_const]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun f hf => ?_).trans
      (PMF.bind_const _ _)
    have h1 : (treeKDF f [false, false]).length = n := by
      simpa [BitString.length_of_mem_support_uniformList hf] using hlen f [false, false] rfl
    rw [BitString.listXor_pair_self_left_of_length _ h1, beq_self_eq_true]
  · simp only [treeKEMPCSIdealGame, sampleCopathHealingPair, brokenStaticKeyGen,
      brokenStaticEncaps, brokenTreeKEMPCSAttacker, Nat.not_lt_zero, ↓reduceIte, List.headD_cons,
      wordPathSecret_succ, wordPathSecret_zero, pmf_norm, BitString.eval_sampleList, PMF.bind_const]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun f hf => ?_
    have h1 : (treeKDF f [false, false]).length = n := by
      simpa [BitString.length_of_mem_support_uniformList hf] using hlen f [false, false] rfl
    rw [BitString.listXor_pair_self_left_of_length _ h1]

private def brokenNoBlankRemove {h : ℕ} {PK : Type} (tree : PublicRatchetTree h PK)
    (removedLeaf : LeafIndex h) : PublicRatchetTree h PK :=
  ⟨fun p => if p = leafPos removedLeaf then PublicTreeNode.blank else tree.node p⟩

-- Negative witness for omitting direct-path blanking during `Remove`: removed leaf `0`, retaining
-- its pre-removal private state, still recovers leaf `2`'s commit secret with advantage `1`.
private example {PK SK CT Secret : Type} [DecidableEq PK] [DecidableEq Secret]
    {S : TreeKEMScheme PK SK CT Secret} (hS : S.Correct)
    {tree : PublicRatchetTree 2 PK} {removedPriv : MemberPrivateState 2 SK Secret}
    (hleaf : removedPriv.leaf = ⟨0, by decide⟩)
    (hinv : MemberInvariant S tree removedPriv)
    (hparentPop : (tree.node (directNode ⟨0, by decide⟩ 1 (by decide))).isBlank = false)
    (s0 : Secret) :
    let removedLeaf : LeafIndex 2 := ⟨0, by decide⟩
    let updater : LeafIndex 2 := ⟨2, by decide⟩
    let brokenTree := brokenNoBlankRemove tree removedLeaf
    let senderSt : MemberState 2 PK SK Secret := ⟨brokenTree, ⟨updater, fun _ _ => none⟩⟩
    let removedSt : MemberState 2 PK SK Secret := ⟨brokenTree, removedPriv⟩
    let exp : Experiment := do
      let (_, commit) ← treeKEMCreateCommit S senderSt s0
      return decide ((treeKEMProcessCommit S removedSt commit.updatePath).map Prod.snd =
        some commit.commitSecret)
    Game.advantage (ProbComp.eval exp) (PMF.pure false) = 1 := by
  intro removedLeaf updater brokenTree senderSt removedSt exp
  have hinvBroken : MemberInvariant S brokenTree removedPriv := ⟨fun k hk pk hpk => by
    simp only [brokenTree, brokenNoBlankRemove] at hpk
    split_ifs at hpk
    · simp [PublicTreeNode.blank] at hpk
    · exact hinv.directKeyConsistent k hk pk hpk⟩
  have hne : senderSt.priv.leaf ≠ removedSt.priv.leaf := by
    change updater ≠ removedPriv.leaf
    rw [hleaf]
    decide
  have hparPos : copathNode senderSt.priv.leaf (lcaLevel senderSt.priv.leaf removedSt.priv.leaf)
      (lcaLevel_lt hne) = directNode removedSt.priv.leaf 1 (by decide) := by
    rw [← directNode_eq_copathNode_lcaLevel hne]
    ext <;> simp [senderSt, removedSt, updater, hleaf, lcaLevel, lcaLevelAux]
  have hresMem : directNode removedSt.priv.leaf 1 (by decide) ∈ resolution brokenTree
      (copathNode senderSt.priv.leaf (lcaLevel senderSt.priv.leaf removedSt.priv.leaf)
        (lcaLevel_lt hne)) := by
    have hnotLeaf : directNode removedLeaf 1 (by decide) ≠ leafPos removedLeaf := fun h => by
      simpa using congrArg NodePos.level h
    have hpop :
        (brokenTree.node (directNode removedSt.priv.leaf 1 (by decide))).isBlank = false := by
      change (brokenTree.node (directNode removedPriv.leaf 1 (by decide))).isBlank = false
      rw [hleaf]
      simpa [brokenTree, brokenNoBlankRemove, removedLeaf, hnotLeaf] using hparentPop
    rw [hparPos, resolution_of_isBlank_false _ hpop]
    exact List.mem_singleton_self _
  have heq : ProbComp.eval exp = PMF.pure true := by
    simp only [exp, ProbComp.eval_bind, ProbComp.eval_pure]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun x hx => ?_).trans
      (PMF.bind_const _ _)
    obtain ⟨_, hproc, _, _⟩ := (processCommit_of_mem_resolution hS (senderSt := senderSt)
      (memberSt := removedSt) rfl hne hinvBroken s0 hresMem
      (isAncestor_directNode_leafPos removedSt.priv.leaf 1 (by decide)) hx).1
    simp [hproc]
  rw [heq, Game.advantage_pure_false, Game.succProbability]
  simp

end Cslib.Crypto.Protocols.Messaging.TreeKEM
