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

TreeKEM ratchet trees, resolution, direct-path / copath indexing (reusing
`Cslib.Crypto.merkleSibling` from `CslibFrontier.Crypto.Primitives.MerkleIndex`), invariant
preservation across `Update`, `Add`, and `Remove`, multi-member group-key agreement consistency,
the word-level `wordTreeKEMScheme` instantiation bridging typed commits to the computational game,
and computational height-`m` iterated-path-secret PCS healing (`treeKEM_pcsHealing_secure`) after
[RFC9420] and [AlwenCorettiDodisTse2020].

Scope: correctness and invariant preservation are proved on typed complete height-`h` binary trees
(`TreeKEMScheme`, `RatchetTree`, `2 ^ h` leaves). The word-level `wordTreeKEMScheme` instantiates
`TreeKEMScheme` on `n`-bit secrets with KEM-OTP copath encryption and `treeKDF` path-secret /
commit-secret derivation (`wordTreeKEMScheme_correct`). The computational PCS healing game
(`treeKEMPCSRealGame` / `treeKEMPCSIdealGame`) models passive epoch-boundary compromise of the
updating leaf's prior secret `leakedOldLeaf` and prior copath ciphertexts under persistent
uncompromised height-`m` copath KEM public keys, followed by an uncorrupted healing commit
encrypting the iterated path-secret chain `wordPathSecret treeKDF freshLeaf (k + 1)` at each
copath level `k < m` and deriving `commitSecret = treeKDF (wordPathSecret treeKDF freshLeaf m)
[true, false]` (`eval_twoEpoch_wordTreeKEM_eq`). Fresh direct-path public keys `pathPublicKeys`
(which would require key-derivation pseudorandomness beyond `KEMINDCPA`), non-singleton copath
resolutions, dynamic left-balanced tree growth, adaptive malicious proposals, and HPKE
authenticated metadata are out of scope.

## Main definitions

* `Cslib.Crypto.Protocols.Messaging.TreeKEM.LeafIndex`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.NodePos`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.directNode`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.copathNode`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.lcaLevel`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.isAncestor`: ratchet-tree coordinates and LCA level.
* `Cslib.Crypto.Protocols.Messaging.TreeKEM.NodeKeyPair`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.TreeNode`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.RatchetTree`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.resolution`: ratchet trees and subtree resolution.
* `Cslib.Crypto.Protocols.Messaging.TreeKEM.TreeKEMScheme`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.TreeInvariant`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.UpdatePath`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.TreeCommit`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.applyUpdate`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.applyAdd`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.applyRemove`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.treeKEMCreateCommit`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.treeKEMProcessCommit`: typed TreeKEM operations.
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
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.applyRemove_excludes_from_resolution`: resolution
  soundness, active-leaf coverage, and removed-member exclusion.
* `Cslib.Crypto.Protocols.Messaging.TreeKEM.treeInvariant_applyUpdate`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.treeInvariant_applyAdd`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.treeInvariant_applyRemove`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.treeKEM_group_key_agreement`: invariant preservation
  and multi-member group-key agreement consistency.
* `Cslib.Crypto.Protocols.Messaging.TreeKEM.wordTreeKEMScheme_correct`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.eval_twoEpoch_wordTreeKEM_eq`: word-level TreeKEM
  correctness and two-epoch typed-to-word distributional bridge.
* `Cslib.Crypto.Protocols.Messaging.TreeKEM.isPPTOn_sampleCopathHealingPair`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.isPPT_treeKEMHybridToKEMDistinguisher`,
  `Cslib.Crypto.Protocols.Messaging.TreeKEM.treeKEM_pcsHealing_secure`: certified PPT reductions
  and asymptotic height-`m` iterated-path-secret TreeKEM PCS healing under `Encryption.KEMINDCPA`
  and `PseudorandomFunctionOver`.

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

scoped grind_pattern NodePos.level_le => self.level
scoped grind_pattern NodePos.offset_lt => self.offset

/-- Leaf position at level `0` corresponding to `ℓ : LeafIndex h`. -/
def leafPos {h : ℕ} (ℓ : LeafIndex h) : NodePos h :=
  ⟨0, ℓ.val, Nat.zero_le h, by simpa using ℓ.isLt⟩

/-- Unique root position `(h, 0)` of a height-`h` ratchet tree. -/
def rootPos (h : ℕ) : NodePos h := ⟨h, 0, le_rfl, by simp⟩

/-- Level of `leafPos ℓ` is `0`. -/
@[simp, scoped grind =]
theorem leafPos_level {h : ℕ} (ℓ : LeafIndex h) : (leafPos ℓ).level = 0 := by rfl

/-- Offset of `leafPos ℓ` is `ℓ.val`. -/
@[simp, scoped grind =]
theorem leafPos_offset {h : ℕ} (ℓ : LeafIndex h) : (leafPos ℓ).offset = ℓ.val := by rfl

/-- Parent position of a non-root node `p` (`p.level < h`). -/
def parent {h : ℕ} (p : NodePos h) (hp : p.level < h) : NodePos h :=
  ⟨p.level + 1, p.offset / 2, hp, by
    have hlt := p.offset_lt
    rw [show h - p.level = (h - (p.level + 1)) + 1 by omega, Nat.pow_succ] at hlt
    exact Nat.div_lt_of_lt_mul (by omega)⟩

/-- Sibling position of a non-root node `p` (`p.level < h`), using `Cslib.Crypto.merkleSibling`. -/
def sibling {h : ℕ} (p : NodePos h) (hp : p.level < h) : NodePos h :=
  ⟨p.level, merkleSibling p.offset, p.level_le, merkleSibling_lt hp p.offset_lt⟩

/-- Left child of an interior node `p` (`0 < p.level`). -/
def leftChild {h : ℕ} (p : NodePos h) (hp : 0 < p.level) : NodePos h :=
  ⟨p.level - 1, 2 * p.offset, by have := p.level_le; omega, by
    have hle := p.level_le
    have hlt : 2 * p.offset + 1 < 2 ^ (h - (p.level - 1)) := by
      have hsub : p.level - 1 + 1 = p.level := by omega
      exact two_mul_lt_pow_sub (h := h) (l := p.level - 1) (by omega) (hsub ▸ p.offset_lt)
    omega⟩

/-- Right child of an interior node `p` (`0 < p.level`). -/
def rightChild {h : ℕ} (p : NodePos h) (hp : 0 < p.level) : NodePos h :=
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
def directPath {h : ℕ} (ℓ : LeafIndex h) : List (NodePos h) :=
  List.ofFn fun i : Fin (h + 1) => directNode ℓ i.val (Nat.lt_succ_iff.mp i.isLt)

/-- Copath of leaf `ℓ` from level `0` up to level `h - 1` (length `h`). -/
def copath {h : ℕ} (ℓ : LeafIndex h) : List (NodePos h) :=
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

private def lcaLevelAux (x y : ℕ) : ℕ → ℕ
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
def lcaLevel {h : ℕ} (ℓ₁ ℓ₂ : LeafIndex h) : ℕ := lcaLevelAux ℓ₁.val ℓ₂.val h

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

/-! ### Ratchet Tree, Resolution, and Invariant Preservation -/

/-- Key material stored in a populated node of a TreeKEM ratchet tree. -/
structure NodeKeyPair (PK SK Secret : Type) where
  /-- Path secret associated with this node. -/
  pathSecret : Secret
  /-- Public key derived from `pathSecret`. -/
  publicKey : PK
  /-- Secret key derived from `pathSecret`. -/
  secretKey : SK

/-- A single node in a ratchet tree: either populated (`some kp`) or blank (`none`). -/
structure TreeNode (PK SK Secret : Type) where
  /-- Populated key pair or `none` if the node is blank. -/
  content : Option (NodeKeyPair PK SK Secret)

/-- Blank ratchet-tree node (`content = none`). -/
@[expose] def TreeNode.blank {PK SK Secret : Type} : TreeNode PK SK Secret := ⟨none⟩

/-- Whether a ratchet-tree node is blank. -/
@[expose] def TreeNode.isBlank {PK SK Secret : Type} (n : TreeNode PK SK Secret) : Bool :=
  n.content.isNone

/-- `TreeNode.blank` is blank. -/
@[simp, scoped grind =]
theorem TreeNode.isBlank_blank {PK SK Secret : Type} :
    (TreeNode.blank (PK := PK) (SK := SK) (Secret := Secret)).isBlank = true := by rfl

/-- A populated node is not blank. -/
@[simp, scoped grind =]
theorem TreeNode.isBlank_some {PK SK Secret : Type} (kp : NodeKeyPair PK SK Secret) :
    (TreeNode.mk (some kp)).isBlank = false := by rfl

/-- Complete binary ratchet tree of height `h` assigning a `TreeNode` to each `NodePos h`. -/
structure RatchetTree (h : ℕ) (PK SK Secret : Type) where
  /-- Lookup function returning the node stored at position `p`. -/
  node : NodePos h → TreeNode PK SK Secret

section Resolution

variable {h : ℕ} {PK SK Secret : Type}

private def resolutionAux (tree : RatchetTree h PK SK Secret) :
    ∀ lvl, (p : NodePos h) → p.level = lvl → List (NodePos h)
  | 0, p, _ => if (tree.node p).isBlank then [] else [p]
  | k + 1, p, hp =>
    if (tree.node p).isBlank then
      let hpos : 0 < p.level := by omega
      resolutionAux tree k (leftChild p hpos) (by simp [leftChild, hp]) ++
      resolutionAux tree k (rightChild p hpos) (by simp [rightChild, hp])
    else [p]

/-- Resolution of node `p` in `tree` (after [RFC9420]). -/
def resolution (tree : RatchetTree h PK SK Secret) (p : NodePos h) : List (NodePos h) :=
  resolutionAux tree p.level p rfl

private theorem resolutionAux_of_isBlank_false (tree : RatchetTree h PK SK Secret) :
    ∀ lvl (p : NodePos h) (hp : p.level = lvl), (tree.node p).isBlank = false →
      resolutionAux tree lvl p hp = [p]
  | 0, _, _, hnb => by simp [resolutionAux, hnb]
  | _ + 1, _, _, hnb => by simp [resolutionAux, hnb]

/-- The resolution of any non-blank node `p` is the singleton `[p]`. -/
@[simp, scoped grind =]
theorem resolution_of_isBlank_false (tree : RatchetTree h PK SK Secret) {p : NodePos h}
    (hnb : (tree.node p).isBlank = false) :
    resolution tree p = [p] :=
  resolutionAux_of_isBlank_false tree p.level p rfl hnb

private theorem mem_resolutionAux_spec (tree : RatchetTree h PK SK Secret) :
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
theorem mem_resolution_spec (tree : RatchetTree h PK SK Secret) {p q : NodePos h}
    (hq : q ∈ resolution tree p) : (tree.node q).isBlank = false ∧ isAncestor p q :=
  mem_resolutionAux_spec tree p.level p rfl q hq

private theorem exists_mem_resolutionAux_of_active (tree : RatchetTree h PK SK Secret)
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
theorem exists_mem_resolution_of_active_leaf (tree : RatchetTree h PK SK Secret) {ℓ : LeafIndex h}
    (hact : (tree.node (leafPos ℓ)).isBlank = false) {p : NodePos h}
    (hanc : isAncestor p (leafPos ℓ)) : ∃ q ∈ resolution tree p, isAncestor q (leafPos ℓ) :=
  exists_mem_resolutionAux_of_active tree ℓ hact p.level p rfl hanc

/-- **Removed-leaf exclusion**: if `directPath ℓ` is all blank, no node in `resolution tree p` is
an ancestor of `leafPos ℓ`. -/
theorem not_isAncestor_mem_resolution_of_blank_directPath (tree : RatchetTree h PK SK Secret)
    {ℓ : LeafIndex h} (hblank : ∀ k (hk : k ≤ h), (tree.node (directNode ℓ k hk)).isBlank = true)
    (p q : NodePos h) (hq : q ∈ resolution tree p) : ¬ isAncestor q (leafPos ℓ) := fun hanc => by
  have hnb := (mem_resolution_spec tree hq).1
  rw [eq_directNode_of_isAncestor_leafPos hanc, hblank q.level q.level_le] at hnb
  cases hnb

end Resolution

/-! ### TreeKEM Operations, Invariants, and Group-Key Agreement -/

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

/-- Ratchet-tree invariant: every populated node's key pair matches `S.deriveKeyPair pathSecret`. -/
structure TreeInvariant {h : ℕ} {PK SK Secret CT : Type}
    (S : TreeKEMScheme PK SK CT Secret) (tree : RatchetTree h PK SK Secret) : Prop where
  /-- Every populated node has consistent `(publicKey, secretKey) = S.deriveKeyPair pathSecret`. -/
  keyPairConsistent : ∀ p kp, (tree.node p).content = some kp →
    (kp.publicKey, kp.secretKey) = S.deriveKeyPair kp.pathSecret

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

section OpsDefs

variable (S : TreeKEMScheme PK SK CT Secret)

/-- `k`-fold path secret derived from a leaf secret `s0`. -/
@[expose] def pathSecretAt (s0 : Secret) (k : ℕ) : Secret := S.derivePathSecret^[k] s0

/-- Advancing `pathSecretAt` by `d` additional levels equals `pathSecretAt` at `k + d`. -/
@[simp, scoped grind =]
theorem iterate_derivePathSecret_pathSecretAt (s0 : Secret) (k d : ℕ) :
    S.derivePathSecret^[d] (pathSecretAt S s0 k) = pathSecretAt S s0 (k + d) := by
  simp only [pathSecretAt, ← Function.iterate_add_apply, Nat.add_comm]

/-- Apply a TreeKEM `Update` by `sender` with leaf secret `s0`. -/
@[expose] def applyUpdate (tree : RatchetTree h PK SK Secret) (sender : LeafIndex h)
    (s0 : Secret) : RatchetTree h PK SK Secret :=
  ⟨fun p => if p = directNode sender p.level p.level_le then
    let sec := pathSecretAt S s0 p.level
    ⟨some ⟨sec, (S.deriveKeyPair sec).1, (S.deriveKeyPair sec).2⟩⟩ else tree.node p⟩

/-- `applyUpdate` leaves every node on `sender`'s copath unchanged. -/
@[simp, scoped grind =]
theorem applyUpdate_copathNode (tree : RatchetTree h PK SK Secret) (sender : LeafIndex h)
    (s0 : Secret) (k : ℕ) (hk : k < h) :
    (applyUpdate S tree sender s0).node (copathNode sender k hk) =
      tree.node (copathNode sender k hk) := by
  have hne : copathNode sender k hk ≠ directNode sender k (Nat.le_of_lt hk) := fun heq => by
    have hoff := congrArg NodePos.offset heq
    simp only [copathNode_offset, directNode_offset, merkleSibling] at hoff
    split_ifs at hoff <;> omega
  simp only [applyUpdate, copathNode_level, ite_eq_right hne]

/-- Apply a TreeKEM `Add` populating leaf `newLeaf` with `s0` and blanking strict ancestors. -/
def applyAdd (tree : RatchetTree h PK SK Secret) (newLeaf : LeafIndex h) (s0 : Secret) :
    RatchetTree h PK SK Secret :=
  ⟨fun p => if p = leafPos newLeaf then ⟨some ⟨s0, (S.deriveKeyPair s0).1, (S.deriveKeyPair s0).2⟩⟩
    else if p = directNode newLeaf p.level p.level_le then TreeNode.blank else tree.node p⟩

/-- Encrypt `secret` to every populated node in `targets`, collecting `(targetPos, ciphertext)`. -/
@[expose] def encryptToResolution (tree : RatchetTree h PK SK Secret) (secret : Secret) :
    List (NodePos h) → ProbComp (List (EncryptedNodeSecret h CT))
  | [] => pure []
  | p :: ps => do
    let rest ← encryptToResolution tree secret ps
    match (tree.node p).content with
    | none => return rest
    | some kp => return ⟨p, ← S.encryptPathSecret kp.publicKey secret⟩ :: rest

/-- Recursively encrypt copath levels `0, ..., m - 1` for `sender` updating with `s0`. -/
@[expose] def encryptCopathLevels (tree : RatchetTree h PK SK Secret) (sender : LeafIndex h)
    (s0 : Secret) :
    (m : ℕ) → m ≤ h → ProbComp ((k : ℕ) → k < m → List (EncryptedNodeSecret h CT))
  | 0, _ => pure fun _ hk => nomatch hk
  | m + 1, hm => do
    let prev ← encryptCopathLevels tree sender s0 m (Nat.le_of_lt hm)
    let lvlCts ← encryptToResolution S tree (pathSecretAt S s0 (m + 1))
      (resolution tree (copathNode sender m hm))
    return fun k _ => if hlt : k < m then prev k hlt else lvlCts

/-- Create a TreeKEM update commit for `sender` with fresh leaf secret `s0`. -/
@[expose] def treeKEMCreateCommit (tree : RatchetTree h PK SK Secret) (sender : LeafIndex h)
    (s0 : Secret) : ProbComp (RatchetTree h PK SK Secret × TreeCommit h PK CT Secret) := do
  let cts ← encryptCopathLevels S tree sender s0 h le_rfl
  let upd : UpdatePath h PK CT :=
    ⟨sender, fun k _ => (S.deriveKeyPair (pathSecretAt S s0 k)).1, cts⟩
  return (applyUpdate S tree sender s0, ⟨upd, S.deriveCommitSecret (pathSecretAt S s0 h)⟩)

/-- Active member `member` processes an incoming `UpdatePath` from `upd.sender`, decrypting the
copath ciphertext targeted at its populated ancestor and deriving the root commit secret. -/
def treeKEMProcessCommit (tree : RatchetTree h PK SK Secret) (member : LeafIndex h)
    (upd : UpdatePath h PK CT) : Option Secret :=
  if hne : upd.sender = member then none
  else
    let k := lcaLevel upd.sender member
    ((upd.copathCiphertexts k (lcaLevel_lt hne)).find?
      (fun e => decide (isAncestor e.targetPos (leafPos member)))).bind fun entry =>
      (tree.node entry.targetPos).content.bind fun kp =>
        (S.decryptPathSecret kp.secretKey entry.ciphertext).map fun sec =>
          S.deriveCommitSecret (S.derivePathSecret^[h - (k + 1)] sec)

end OpsDefs

/-- Apply a TreeKEM `Remove` blanking `removedLeaf` and its entire direct path ([RFC9420]). -/
def applyRemove (tree : RatchetTree h PK SK Secret) (removedLeaf : LeafIndex h) :
    RatchetTree h PK SK Secret :=
  ⟨fun p => if p = directNode removedLeaf p.level p.level_le then TreeNode.blank else tree.node p⟩

/-- After `applyRemove tree removedLeaf`, every node on `directPath removedLeaf` is blank. -/
theorem applyRemove_blanks_directPath (tree : RatchetTree h PK SK Secret)
    (removedLeaf : LeafIndex h) (k : ℕ) (hk : k ≤ h) :
    ((applyRemove tree removedLeaf).node (directNode removedLeaf k hk)).isBlank = true := by
  simp [applyRemove]

/-- `applyRemove` excludes `removedLeaf` from every future subtree resolution. -/
theorem applyRemove_excludes_from_resolution (tree : RatchetTree h PK SK Secret)
    (removedLeaf : LeafIndex h) (p q : NodePos h)
    (hq : q ∈ resolution (applyRemove tree removedLeaf) p) :
    ¬ isAncestor q (leafPos removedLeaf) :=
  not_isAncestor_mem_resolution_of_blank_directPath _ (applyRemove_blanks_directPath _ _) p q hq

section OpsTheorems

variable {S : TreeKEMScheme PK SK CT Secret} {tree : RatchetTree h PK SK Secret}

/-- `applyUpdate` preserves `TreeInvariant`. -/
theorem treeInvariant_applyUpdate (hinv : TreeInvariant S tree) (sender : LeafIndex h)
    (s0 : Secret) : TreeInvariant S (applyUpdate S tree sender s0) := ⟨fun p kp hkp => by
  simp only [applyUpdate] at hkp
  split_ifs at hkp
  · exact (Option.some.inj hkp) ▸ rfl
  · exact hinv.keyPairConsistent p kp hkp⟩

/-- `applyAdd` preserves `TreeInvariant`. -/
theorem treeInvariant_applyAdd (hinv : TreeInvariant S tree) (newLeaf : LeafIndex h) (s0 : Secret) :
    TreeInvariant S (applyAdd S tree newLeaf s0) := ⟨fun p kp hkp => by
  simp only [applyAdd] at hkp
  split_ifs at hkp
  · exact (Option.some.inj hkp) ▸ rfl
  · simp [TreeNode.blank] at hkp
  · exact hinv.keyPairConsistent p kp hkp⟩

/-- `applyRemove` preserves `TreeInvariant`. -/
theorem treeInvariant_applyRemove (hinv : TreeInvariant S tree) (removedLeaf : LeafIndex h) :
    TreeInvariant S (applyRemove tree removedLeaf) := ⟨fun p kp hkp => by
  simp only [applyRemove] at hkp
  split_ifs at hkp
  · simp [TreeNode.blank] at hkp
  · exact hinv.keyPairConsistent p kp hkp⟩

private theorem encryptToResolution_spec (hS : S.Correct) (hinv : TreeInvariant S tree)
    (secret : Secret) : ∀ targets cts,
      cts ∈ (ProbComp.eval (encryptToResolution S tree secret targets)).support →
        (∀ e ∈ cts, ∃ kp, (tree.node e.targetPos).content = some kp ∧
          S.decryptPathSecret kp.secretKey e.ciphertext = some secret) ∧
        (∀ q ∈ targets, (tree.node q).isBlank = false → ∃ e ∈ cts, e.targetPos = q)
  | [], _, hcts => by
    supp_cases hcts [encryptToResolution]
    exact ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩
  | p :: ps, _, hcts => by
    supp_cases hcts [encryptToResolution] with ⟨rest, hrest, hstep⟩
    obtain ⟨hall, hex⟩ := encryptToResolution_spec hS hinv secret ps rest hrest
    cases hnode : (tree.node p).content with
    | none =>
      rw [hnode] at hstep
      supp_cases hstep
      exact ⟨hall, fun q hq hnb => (List.mem_cons.mp hq).elim
        (fun h => by simp [h, TreeNode.isBlank, hnode] at hnb) (fun h => hex q h hnb)⟩
    | some kp =>
      rw [hnode] at hstep
      supp_cases hstep with ⟨ct, hct, rfl⟩
      have hkp := hinv.keyPairConsistent p kp hnode
      have hdec : S.decryptPathSecret kp.secretKey ct = some secret := by
        have hpk : kp.publicKey = (S.deriveKeyPair kp.pathSecret).1 := congrArg Prod.fst hkp
        have hsk : kp.secretKey = (S.deriveKeyPair kp.pathSecret).2 := congrArg Prod.snd hkp
        rw [hpk] at hct
        rw [hsk]
        exact hS kp.pathSecret secret ct hct
      refine ⟨fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ ⟨kp, hnode, hdec⟩) (hall e),
        fun q hq hnb => (List.mem_cons.mp hq).elim (fun h => ⟨⟨p, ct⟩, List.mem_cons_self, h.symm⟩)
          (fun h => let ⟨e, he, hp⟩ := hex q h hnb; ⟨e, List.mem_cons_of_mem _ he, hp⟩)⟩

private theorem encryptCopathLevels_spec (hS : S.Correct) (hinv : TreeInvariant S tree)
    (sender : LeafIndex h) (s0 : Secret) : ∀ m (hm : m ≤ h) cts,
      cts ∈ (ProbComp.eval (encryptCopathLevels S tree sender s0 m hm)).support →
        ∀ k (hk : k < m),
          (∀ e ∈ cts k hk, ∃ kp, (tree.node e.targetPos).content = some kp ∧
            S.decryptPathSecret kp.secretKey e.ciphertext = some (pathSecretAt S s0 (k + 1))) ∧
          (∀ q ∈ resolution tree (copathNode sender k (lt_of_lt_of_le hk hm)),
            (tree.node q).isBlank = false → ∃ e ∈ cts k hk, e.targetPos = q)
  | 0, _, _, _, _, hk => nomatch hk
  | m + 1, hm, _, hcts, k, hk => by
    supp_cases hcts [encryptCopathLevels] with ⟨prev, hprev, lvlCts, hlvl, rfl⟩
    by_cases hlt : k < m
    · simp only [dite_eq_left hlt]
      exact encryptCopathLevels_spec hS hinv sender s0 m (Nat.le_of_lt hm) prev hprev k hlt
    · obtain rfl : k = m := by omega
      simp only [dite_eq_right hlt]
      exact encryptToResolution_spec hS hinv _ _ lvlCts hlvl

private theorem processCommit_of_mem_resolution (hS : S.Correct) (hinv : TreeInvariant S tree)
    {sender member : LeafIndex h} (hne : sender ≠ member) (s0 : Secret)
    {q : NodePos h} (hqRes : q ∈ resolution tree (copathNode sender (lcaLevel sender member)
      (lcaLevel_lt hne))) (hqAnc : isAncestor q (leafPos member))
    {newTree : RatchetTree h PK SK Secret} {commit : TreeCommit h PK CT Secret}
    (hcomm : (newTree, commit) ∈ (ProbComp.eval (treeKEMCreateCommit S tree sender s0)).support) :
    treeKEMProcessCommit S tree member commit.updatePath = some commit.commitSecret ∧
      TreeInvariant S newTree := by
  supp_cases hcomm [treeKEMCreateCommit] with ⟨cts, hcts, rfl, rfl⟩
  refine ⟨?_, treeInvariant_applyUpdate hinv sender s0⟩
  simp only [treeKEMProcessCommit, dite_eq_right hne]
  set k := lcaLevel sender member
  have hk : k < h := lcaLevel_lt hne
  obtain ⟨hall, hex⟩ := encryptCopathLevels_spec hS hinv sender s0 h le_rfl cts hcts k hk
  obtain ⟨e₀, he₀, hpos₀⟩ := hex q hqRes (mem_resolution_spec tree hqRes).1
  have hfindSome : (cts k hk).find? (fun e => decide (isAncestor e.targetPos (leafPos member)))
      ≠ none := by
    rw [ne_eq, List.find?_eq_none]
    push Not
    exact ⟨e₀, he₀, by simp [hpos₀, hqAnc]⟩
  obtain ⟨entry, hentry⟩ := Option.ne_none_iff_exists'.mp hfindSome
  obtain ⟨kp, hkpNode, hdec⟩ := hall entry (List.mem_of_find?_eq_some hentry)
  rw [hentry]
  simp only [hkpNode, Option.bind_some, hdec, Option.map_some]
  rw [iterate_derivePathSecret_pathSecretAt, show k + 1 + (h - (k + 1)) = h by omega]

/-- **TreeKEM Group-Key Agreement Consistency**: on any ratchet tree satisfying `TreeInvariant`,
after `sender` creates a commit with leaf secret `s0`, every unremoved active member
`member ≠ sender` derives the sender's exact root `commitSecret`, and the updated tree preserves
`TreeInvariant`. -/
theorem treeKEM_group_key_agreement (hS : S.Correct) (hinv : TreeInvariant S tree)
    (sender member : LeafIndex h) (hne : sender ≠ member)
    (hact : (tree.node (leafPos member)).isBlank = false)
    (s0 : Secret) {newTree : RatchetTree h PK SK Secret} {commit : TreeCommit h PK CT Secret}
    (hcomm : (newTree, commit) ∈ (ProbComp.eval (treeKEMCreateCommit S tree sender s0)).support) :
    treeKEMProcessCommit S tree member commit.updatePath = some commit.commitSecret ∧
      TreeInvariant S newTree := by
  have hancCop : isAncestor (copathNode sender (lcaLevel sender member) (lcaLevel_lt hne))
      (leafPos member) :=
    (directNode_eq_copathNode_lcaLevel hne) ▸
      isAncestor_directNode_leafPos member _ (Nat.le_of_lt (lcaLevel_lt hne))
  obtain ⟨q, hqRes, hqAnc⟩ := exists_mem_resolution_of_active_leaf tree hact hancCop
  exact processCommit_of_mem_resolution hS hinv hne s0 hqRes hqAnc hcomm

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

/-- Height-`h` ratchet tree whose `h` copath nodes of `sender` are populated with `copathKeys`. -/
@[expose] def populatedCopathTree {h : ℕ} (sender : LeafIndex h)
    (copathKeys : (k : ℕ) → k < h → List Bool × List Bool)
    (n : ℕ) : RatchetTree h (List Bool) (List Bool) { s : List Bool // s.length = n } :=
  ⟨fun p =>
    if hlt : p.level < h then
      if p = copathNode sender p.level hlt then
        ⟨some ⟨⟨List.replicate n false, List.length_replicate⟩,
          (copathKeys p.level hlt).1, (copathKeys p.level hlt).2⟩⟩
      else TreeNode.blank
    else TreeNode.blank⟩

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
    (S : TreeKEMScheme PK SK CT Secret) {t₁ t₂ : RatchetTree h PK SK Secret}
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
        let t0 := populatedCopathTree sender ck n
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
          (populatedCopathTree sender (fun k hk => if hlt : k < m + 1 then
            (if hlt' : k < m then prefixKeys k hlt' else kp) else tail k hk) n)
          sender s m (Nat.le_of_lt hm) =
        encryptCopathLevels (wordTreeKEMScheme encaps decaps deriveKP treeKDF hlen n)
          (populatedCopathTree sender (fun k hk => if hlt' : k < m then prefixKeys k hlt'
            else tail k hk) n)
          sender s m (Nat.le_of_lt hm) :=
      encryptCopathLevels_congr_copath _ sender s m (Nat.le_of_lt hm) fun k hk => by
        simp [populatedCopathTree, TreeNode.isBlank, hk, hk.le,
          lt_of_lt_of_le hk (Nat.le_of_lt hm)]
    have hltH : m < h := hm
    have htop (kp : List Bool × List Bool) :
        ((populatedCopathTree sender (fun k hk => if hlt : k < m + 1 then
            (if hlt' : k < m then prefixKeys k hlt' else kp) else tail k hk) n).node
          (copathNode sender m hm)).isBlank = false := by
      simp [populatedCopathTree, TreeNode.isBlank, hltH]
    have hcont (kp : List Bool × List Bool) :
        ((populatedCopathTree sender (fun k hk => if hlt : k < m + 1 then
            (if hlt' : k < m then prefixKeys k hlt' else kp) else tail k hk) n).node
          (copathNode sender m hm)).content =
          some ⟨⟨List.replicate n false, List.length_replicate⟩, kp.1, kp.2⟩ := by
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

/-- **Typed-to-word TreeKEM PCS bridge**: on a height-`m` ratchet tree whose `m` copath nodes of
`sender` hold independent persistent KEM key pairs from `keyGen n`, running two consecutive
epochs of `treeKEMCreateCommit` on `wordTreeKEMScheme` (compromised epoch `t` with `oldLeaf`,
followed by healing epoch `t + 1` with `freshLeaf` on the updated tree) and presenting
`(oldLeaf, oldCopathEntries, newCopathEntries, commitSecret)` to `A` has the exact same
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
        let t0 := populatedCopathTree sender copathKeys n
        let (t1, cOld) ← treeKEMCreateCommit S t0 sender
          ⟨BitString.listXor n [oldLeaf, []], BitString.length_listXor n _⟩
        let (_, cNew) ← treeKEMCreateCommit S t1 sender
          ⟨BitString.listXor n [freshLeaf, []], BitString.length_listXor n _⟩
        A n ⟨oldLeaf, extractUpdatePathEntries copathKeys cOld.updatePath,
          extractUpdatePathEntries copathKeys cNew.updatePath, cNew.commitSecret.val⟩) := by
  simp only [treeKEMPCSRealGame, pmf_norm, BitString.eval_sampleList]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun oldLeaf hold => ?_
  refine Probability.PMF.bind_congr_on_support _ _ _ fun freshLeaf hfresh => ?_
  have hnil {x : List Bool} (hx : x.length = n) : BitString.listXor n [x, []] = x := by
    rw [BitString.listXor_pair, show BitString.ofList n [] = 0 from funext fun _ => rfl,
      add_zero, BitString.ofFn_ofList hx]
  let oSub : { s : List Bool // s.length = n } :=
    ⟨BitString.listXor n [oldLeaf, []], BitString.length_listXor n _⟩
  let fSub : { s : List Bool // s.length = n } :=
    ⟨BitString.listXor n [freshLeaf, []], BitString.length_listXor n _⟩
  have h1 := eval_sampleCopathKeys_levels keyGen encaps decaps deriveKP treeKDF hlen n oSub fSub
    sender m le_rfl (fun _ _ => ([], []))
  have hck (ck : (k : ℕ) → k < m → List Bool × List Bool) :
      (fun k (hk : k < m) => if hlt : k < m then ck k hlt else ([], [])) = ck := by
    funext k hk; simp [hk]
  simp only [hck] at h1
  have hoVal : oSub.val = oldLeaf := hnil (BitString.length_of_mem_support_uniformList hold)
  have hfVal : fSub.val = freshLeaf := hnil (BitString.length_of_mem_support_uniformList hfresh)
  rw [hoVal, hfVal] at h1
  have h2 := congrArg (fun p => p.bind fun q =>
    ProbComp.eval (A n ⟨oldLeaf, q.1, q.2, treeKDF (wordPathSecret treeKDF freshLeaf m)
      [true, false]⟩)) h1.symm
  refine h2.trans ?_
  simp only [treeKEMCreateCommit, extractUpdatePathEntries, pmf_norm]
  refine congrArg _ (funext fun ck => ?_)
  have hupd : encryptCopathLevels (wordTreeKEMScheme encaps decaps deriveKP treeKDF hlen n)
      (applyUpdate (wordTreeKEMScheme encaps decaps deriveKP treeKDF hlen n)
        (populatedCopathTree sender ck n) sender oSub) sender fSub m le_rfl =
      encryptCopathLevels (wordTreeKEMScheme encaps decaps deriveKP treeKDF hlen n)
        (populatedCopathTree sender ck n) sender fSub m le_rfl :=
    encryptCopathLevels_congr_copath _ sender fSub m le_rfl fun k hk => by
      simp [applyUpdate_copathNode, populatedCopathTree, TreeNode.isBlank, hk]
  have hcs : ((wordTreeKEMScheme encaps decaps deriveKP treeKDF hlen n).deriveCommitSecret
      (pathSecretAt (wordTreeKEMScheme encaps decaps deriveKP treeKDF hlen n) fSub m)).val =
      treeKDF (wordPathSecret treeKDF freshLeaf m) [true, false] := by
    change treeKDF
      (pathSecretAt (wordTreeKEMScheme encaps decaps deriveKP treeKDF hlen n) fSub m).val
      [true, false] = _
    rw [val_pathSecretAt_wordTreeKEMScheme, hfVal]
  change _ = (ProbComp.eval (encryptCopathLevels _ _ _ oSub m le_rfl)).bind fun ctsOld =>
    (ProbComp.eval (encryptCopathLevels _ _ _ fSub m le_rfl)).bind fun ctsNew =>
      ProbComp.eval (A n ⟨oldLeaf, extractLevelEntries ck m le_rfl ctsOld,
        extractLevelEntries ck m le_rfl ctsNew,
        ((wordTreeKEMScheme encaps decaps deriveKP treeKDF hlen n).deriveCommitSecret
          (pathSecretAt _ fSub m)).val⟩)
  rw [hupd, hcs]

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

/-- **Height-`m` Iterated-Path-Secret TreeKEM Computational PCS Healing**: for any fixed tree
height `m : ℕ`, under `Encryption.KEMINDCPA` for `(keyGen, encaps)` and
`PseudorandomFunctionOver (fun _ => 2) id treeKDF`, after passive compromise of the updating leaf's
prior secret `leakedOldLeaf` and epoch-`t` copath ciphertexts, executing an uncorrupted healing
commit encrypting the iterated path-secret chain `wordPathSecret treeKDF freshLeaf (k + 1)` under
the `m` persistent copath KEM public keys restores indistinguishability of the root commit secret
`treeKDF (wordPathSecret treeKDF freshLeaf m) [true, false]` against every uniform strict PPT
`TreeKEMPCSAdversary`. -/
theorem treeKEM_pcsHealing_secure (m : ℕ) {treeKDF : List Bool → List Bool → List Bool}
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

private def brokenNoBlankRemove {h : ℕ} {PK SK Secret : Type} (tree : RatchetTree h PK SK Secret)
    (removedLeaf : LeafIndex h) : RatchetTree h PK SK Secret :=
  ⟨fun p => if p = leafPos removedLeaf then TreeNode.blank else tree.node p⟩

-- Negative witness for omitting direct-path blanking during `Remove`: removed leaf `0` still
-- recovers leaf `2`'s commit secret with advantage `1`.
private example {PK SK CT Secret : Type} [DecidableEq Secret]
    {S : TreeKEMScheme PK SK CT Secret} (hS : S.Correct)
    {tree : RatchetTree 2 PK SK Secret} (hinv : TreeInvariant S tree)
    (hparentPop : (tree.node (directNode ⟨0, by decide⟩ 1 (by decide))).isBlank = false)
    (s0 : Secret) :
    let removedLeaf : LeafIndex 2 := ⟨0, by decide⟩
    let updater : LeafIndex 2 := ⟨2, by decide⟩
    let brokenTree := brokenNoBlankRemove tree removedLeaf
    let exp : Experiment := do
      let (_, commit) ← treeKEMCreateCommit S brokenTree updater s0
      return decide (treeKEMProcessCommit S brokenTree removedLeaf commit.updatePath =
        some commit.commitSecret)
    Game.advantage (ProbComp.eval exp) (PMF.pure false) = 1 := by
  intro removedLeaf updater brokenTree exp
  have hinvBroken : TreeInvariant S brokenTree := ⟨fun p kp hkp => by
    simp only [brokenTree, brokenNoBlankRemove] at hkp
    split_ifs at hkp
    · simp [TreeNode.blank] at hkp
    · exact hinv.keyPairConsistent p kp hkp⟩
  have hne : updater ≠ removedLeaf := by decide
  have hparPos : copathNode updater (lcaLevel updater removedLeaf) (lcaLevel_lt hne) =
      directNode removedLeaf 1 (by decide) := by
    rw [← directNode_eq_copathNode_lcaLevel hne]
    ext <;> simp [updater, removedLeaf, lcaLevel, lcaLevelAux]
  have hresMem : directNode removedLeaf 1 (by decide) ∈ resolution brokenTree
      (copathNode updater (lcaLevel updater removedLeaf) (lcaLevel_lt hne)) := by
    have hnotLeaf : directNode removedLeaf 1 (by decide) ≠ leafPos removedLeaf := fun h => by
      simpa using congrArg NodePos.level h
    have hpop : (brokenTree.node (directNode removedLeaf 1 (by decide))).isBlank = false := by
      simpa [brokenTree, brokenNoBlankRemove, hnotLeaf] using hparentPop
    rw [hparPos, resolution_of_isBlank_false _ hpop]
    exact List.mem_singleton_self _
  have heq : ProbComp.eval exp = PMF.pure true := by
    simp only [exp, ProbComp.eval_bind, ProbComp.eval_pure]
    refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun x hx => ?_).trans
      (PMF.bind_const _ _)
    simp [(processCommit_of_mem_resolution hS hinvBroken hne s0 hresMem
      (isAncestor_directNode_leafPos removedLeaf 1 (by decide)) hx).1]
  rw [heq, Game.advantage_pure_false, Game.succProbability]
  simp

end Cslib.Crypto.Protocols.Messaging.TreeKEM
