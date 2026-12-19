/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Primitives.VRF
public import CslibFrontier.Crypto.Protocols.DLEQVRF
public import CslibFrontier.Crypto.Protocols.DLEQVRF.Security
public import CslibFrontier.Crypto.Protocols.Transparency.Common
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Crypto.Protocols.TLog.Security
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.List.GetD

/-!
# IETF Key Transparency (`draft-ietf-keytrans-protocol`): VRF-Indexed Sparse Prefix Tree & Epoch Log

This module formalizes an original clean-core architectural model inspired by IETF Key Transparency
(`draft-ietf-keytrans-protocol`, exact draft wire format / section numbers: locator not verified),
rather than a wire-format transcription. It combines:

1. **Sparse binary prefix tree (`SparsePrefixTree`, `ptRoot`, `ptLookup`, `ptInsert`, `ptProof`,
   `verifyPrefixProof`):** fixed-depth `depth`-bit binary trie committing to
   `Option (List UInt8)`
   key-data commitment per VRF index, with pairwise disjoint byte domain tags:
   * Empty leaf (`0x10`): `ptEmptyLeafInput := [0x10]`
   * Populated leaf (`0x11`): `ptLeafInput val := 0x11 :: val`
   * Interior branch (`0x12`): `ptNodeInput toBytes l r := 0x12 :: (toBytes l ++ toBytes r)`
   Both inclusion (`some val`) and non-inclusion (`none`) proofs verify under the same unified
   `verifyPrefixProof` (`verifyPrefixProof_ptProof`), and any two accepted prefix proofs for the
   same index with differing outcomes `res₁ ≠ res₂` (covering both `some v₁ ≠ some v₂` and
   `some v ≠ none`) deterministically yield an explicit hash collision via `extractPrefixCollision`.
2. **Epoch transparency log commitment (`ktEpochRoots`, `ktLogRoot`, `KTLookupReceipt`,
   `ktBuildLookupReceipt`, `ktVerifyLookup`):** each epoch's sparse prefix-tree root is serialized
   into an RFC 9162 transparency log (`TLog.mth`, `TLog.inclusionProof`, `TLog.verifyInclusion`).
   A `KTLookupReceipt` bundles a VRF index and proof, the epoch prefix-tree root, its RFC 9162
   epoch-log inclusion proof, and its sparse prefix-tree inclusion/non-inclusion sibling path.
3. **Directory binding & equivocation-free lookup reductions (`ktDirectoryEquivocationGame`,
   `KTDirectoryBinding`, `vrfUniquenessGame`):**
   * **General computational two-event reduction (`succProbability_ktDirectoryEquivocationGame_le`,
     `ktDirectoryBinding_of_vrfUniqueness_and_collisionResistant`):** any adversary producing two
     verified `KTLookupReceipt`s for the same `(vrfPK, label, epoch, numEpochs, logRoot)` with
     differing outcomes `value₁ ≠ value₂` is reduced via explicit certified uniform strict-PPT
     reductions `ktEquivocatorToVRFUniquenessBreaker` and `ktEquivocatorToCollisionFinder` to VRF
     uniqueness + `Cslib.Crypto.CollisionResistantForOn`.
   * **Perfect VRF uniqueness specialization
     (`ktDirectoryBinding_of_uniqueVRF_and_collisionResistant`):**
     when the VRF satisfies `Cslib.Crypto.VRF.UniqueOn`, VRF-index equivocation has probability `0`,
     giving a zero-loss strict-PPT reduction directly to `CollisionResistantForOn`.
4. **Reusable `DLEQVRF` instantiation (`CslibFrontier.Crypto.Protocols.DLEQVRF` &
   `DLEQVRF.Security`):**
   * Adaptive multi-proof ROM wrong-index bound (`ktDLEQVRF_adaptive_wrongIndex_soundness_rom_le`)
     bounding the probability that a forged proof redirects a label's `dleqKTIndex`, derived from
     `DLEQVRF.dleqVRF_adaptive_honestKey_wrongOutput_soundness_rom_le`.
   * Word-level `PrimeOrderGroupFamily` completeness (`dleqVRF_kt_word_complete`), showing that
     `DLEQVRF.dleqVRFEval` composed with `ktBuildLookupReceipt` passes `DLEQVRF.dleqVRFVerify`,
     `TLog.verifyInclusion`, and `verifyPrefixProof` with probability `1`.

## Main definitions

* `Cslib.Crypto.Protocols.Transparency.SparsePrefixTree`,
  `Cslib.Crypto.Protocols.Transparency.ptRoot`,
  `Cslib.Crypto.Protocols.Transparency.ptLookup`,
  `Cslib.Crypto.Protocols.Transparency.ptInsert`,
  `Cslib.Crypto.Protocols.Transparency.ptProof`,
  `Cslib.Crypto.Protocols.Transparency.verifyPrefixProof`,
  `Cslib.Crypto.Protocols.Transparency.extractPrefixCollision`: sparse binary prefix tree,
  inclusion/non-inclusion proofs, and two-proof collision extractor.
* `Cslib.Crypto.Protocols.Transparency.KTLookupReceipt`,
  `Cslib.Crypto.Protocols.Transparency.ktEpochRoots`,
  `Cslib.Crypto.Protocols.Transparency.ktLogRoot`,
  `Cslib.Crypto.Protocols.Transparency.ktBuildLookupReceipt`,
  `Cslib.Crypto.Protocols.Transparency.ktVerifyLookup`,
  `Cslib.Crypto.Protocols.Transparency.extractKTEquivocationCollision`: Key Transparency epoch-log
  directory commitment, lookup receipt verification, and collision extractor.
* `Cslib.Crypto.Protocols.Transparency.VRFUniquenessOutput`,
  `Cslib.Crypto.Protocols.Transparency.vrfUniquenessGame`,
  `Cslib.Crypto.Protocols.Transparency.KTDirectoryEquivocationOutput`,
  `Cslib.Crypto.Protocols.Transparency.ktDirectoryEquivocationGame`,
  `Cslib.Crypto.Protocols.Transparency.KTDirectoryBinding`,
  `Cslib.Crypto.Protocols.Transparency.ktEquivocatorToVRFUniquenessBreaker`,
  `Cslib.Crypto.Protocols.Transparency.ktEquivocatorToCollisionFinder`: VRF uniqueness and Key
  Transparency directory-binding games and certified reductions.

## Main results

* `Cslib.Crypto.Protocols.Transparency.ptLookup_insert_self`,
  `Cslib.Crypto.Protocols.Transparency.ptLookup_insert_ne`,
  `Cslib.Crypto.Protocols.Transparency.verifyPrefixProof_ptProof`,
  `Cslib.Crypto.Protocols.Transparency.ktVerifyLookup_ktBuildLookupReceipt`: functional
  correctness and completeness of sparse prefix-tree and Key Transparency inclusion/non-inclusion
  receipts.
* `Cslib.Crypto.Protocols.Transparency.extractPrefixCollision_spec`,
  `Cslib.Crypto.Protocols.Transparency.extractKTEquivocationCollision_spec`: deterministic collision
  extraction for prefix-tree and same-index Key Transparency equivocations.
* `Cslib.Crypto.Protocols.Transparency.succProbability_ktDirectoryEquivocationGame_le`,
  `Cslib.Crypto.Protocols.Transparency.isPPTOn_ktEquivocatorToVRFUniquenessBreaker`,
  `Cslib.Crypto.Protocols.Transparency.isPPTOn_ktEquivocatorToCollisionFinder`,
  `Cslib.Crypto.Protocols.Transparency.ktDirectoryBinding_of_vrfUniqueness_and_collisionResistant`,
  `Cslib.Crypto.Protocols.Transparency.ktDirectoryBinding_of_uniqueVRF_and_collisionResistant`:
  concrete and asymptotic strict-PPT directory-binding reductions from VRF uniqueness + CRHF.
* `Cslib.Crypto.Protocols.Transparency.ktDLEQVRF_adaptive_wrongIndex_soundness_rom_le`,
  `Cslib.Crypto.Protocols.Transparency.dleqVRF_kt_word_complete`: `DLEQVRF` integration theorems.

## References

* IETF Key Transparency Protocol (`draft-ietf-keytrans-protocol`, locator not verified),
  VRF-indexed prefix tree and epoch transparency log commitment architecture.
* [B. Laurie, E. Messeri, R. Stradling, *Certificate Transparency Version 2.0*,
  RFC 9162][RFC9162], Section 2.1.3.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 8.1.1 and 19.5.2.
-/

public section

namespace Cslib.Crypto.Protocols.Transparency

open Cslib.Crypto Cslib.Crypto.Protocols.TLog Cslib.Crypto.Protocols.DLEQVRF
open Cslib.Crypto.Protocols.SigmaProtocol Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Domain-separated sparse binary prefix tree (`draft-ietf-keytrans-protocol`) -/

/-- Domain-separated empty-leaf preimage (`0x10`) for the Key Transparency sparse prefix tree. -/
@[expose] def ptEmptyLeafInput : List UInt8 := [0x10]

/-- Domain-separated populated-leaf preimage (`0x11 || val`) for the Key Transparency sparse prefix
tree. -/
@[expose] def ptLeafInput (val : List UInt8) : List UInt8 := 0x11 :: val

/-- Domain-separated interior-branch preimage (`0x12 || toBytes l || toBytes r`) for the Key
Transparency sparse prefix tree. -/
@[expose] def ptNodeInput {D : Type} (toBytes : D → List UInt8) (l r : D) : List UInt8 :=
  0x12 :: (toBytes l ++ toBytes r)

/-- Unified optional-leaf preimage: `none ↦ [0x10]`, `some val ↦ 0x11 :: val`. -/
@[expose] def ptLeafPreimage : Option (List UInt8) → List UInt8
  | none => ptEmptyLeafInput
  | some val => ptLeafInput val

/-- Domain-separated prefix-tree interior node hash. -/
@[expose] def ptNodeHash {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (l r : D) : D :=
  H (ptNodeInput toBytes l r)

/-- Optional-leaf preimage framing is injective, separating `none` from `some val` as well as
distinct values `some v₁ ≠ some v₂`. -/
theorem ptLeafPreimage_injective : Function.Injective ptLeafPreimage := by
  intro a b h
  cases a <;> cases b
  · rfl
  · have hbyte : (0x10 : UInt8) = 0x11 := List.head_eq_of_cons_eq h
    exact absurd hbyte (by decide)
  · have hbyte : (0x11 : UInt8) = 0x10 := List.head_eq_of_cons_eq h
    exact absurd hbyte (by decide)
  · exact congrArg some (List.tail_eq_of_cons_eq h)

/-- Injectivity of `ptNodeInput` under `DigestPairInjective`. -/
theorem ptNodeInput_inj {D : Type} {H : List UInt8 → D} {toBytes : D → List UInt8}
    (hpair : DigestPairInjective H toBytes) {l₁ r₁ l₂ r₂ : D}
    (hmatch :
      (∃ x, (toBytes l₁).length = (toBytes (H x)).length) ∧
        (∃ y, (toBytes l₂).length = (toBytes (H y)).length) ∨
      (∃ x, (toBytes r₁).length = (toBytes (H x)).length) ∧
        (∃ y, (toBytes r₂).length = (toBytes (H y)).length))
    (heq : ptNodeInput toBytes l₁ r₁ = ptNodeInput toBytes l₂ r₂) : l₁ = l₂ ∧ r₁ = r₂ :=
  hpair hmatch (List.tail_eq_of_cons_eq heq)

/-- Canonical sparse binary prefix tree storing optional byte-string key commitments at depth-`d`
binary VRF indices (`false` = left child, `true` = right child). -/
inductive SparsePrefixTree where
  /-- Empty subtree (all entries absent). -/
  | empty : SparsePrefixTree
  /-- Leaf entry storing a byte-string commitment `val`. -/
  | leaf (val : List UInt8) : SparsePrefixTree
  /-- Interior binary branch splitting on the next index bit. -/
  | branch (left right : SparsePrefixTree) : SparsePrefixTree
  deriving DecidableEq, Repr, Inhabited

/-- Canonical digest of an all-empty sparse prefix subtree of height `h`. -/
@[expose] def ptEmptyAt {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8) : ℕ → D
  | 0 => H ptEmptyLeafInput
  | h + 1 => ptNodeHash H toBytes (ptEmptyAt H toBytes h) (ptEmptyAt H toBytes h)

/-- Root digest of a `SparsePrefixTree` evaluated at height `depth`. -/
@[expose] def ptRoot {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8) :
    ℕ → SparsePrefixTree → D
  | h, .empty => ptEmptyAt H toBytes h
  | 0, .leaf val => H (ptLeafInput val)
  | h + 1, .leaf _ => ptEmptyAt H toBytes (h + 1)
  | 0, .branch _ _ => H ptEmptyLeafInput
  | h + 1, .branch l r => ptNodeHash H toBytes (ptRoot H toBytes h l) (ptRoot H toBytes h r)

/-- Look up a `depth`-bit binary index `idx` in a `SparsePrefixTree`. -/
@[expose] def ptLookup : ℕ → SparsePrefixTree → List Bool → Option (List UInt8)
  | _, .empty, _ => none
  | 0, .leaf val, [] => some val
  | _, .leaf _, _ => none
  | 0, .branch _ _, _ => none
  | h + 1, .branch l r, b :: bs =>
    if b then ptLookup h r bs else ptLookup h l bs
  | _ + 1, .branch _ _, [] => none

/-- Lookup in an empty sparse prefix tree always returns `none`. -/
@[simp, scoped grind =]
theorem ptLookup_empty (depth : ℕ) (idx : List Bool) :
    ptLookup depth .empty idx = none := by
  cases depth <;> rfl

/-- Insert (or update) `(idx, val)` in a `SparsePrefixTree` of depth `depth`. -/
@[expose] def ptInsert : ℕ → SparsePrefixTree → List Bool → List UInt8 → SparsePrefixTree
  | 0, _, _, val => .leaf val
  | _ + 1, t, [], _ => t
  | h + 1, .empty, b :: bs, val =>
    if b then .branch .empty (ptInsert h .empty bs val)
    else .branch (ptInsert h .empty bs val) .empty
  | h + 1, .leaf _, b :: bs, val =>
    if b then .branch .empty (ptInsert h .empty bs val)
    else .branch (ptInsert h .empty bs val) .empty
  | h + 1, .branch l r, b :: bs, val =>
    if b then .branch l (ptInsert h r bs val)
    else .branch (ptInsert h l bs val) r

/-- Looking up an inserted `depth`-bit index returns `some val`. -/
@[simp, scoped grind =]
theorem ptLookup_insert_self :
    ∀ (depth : ℕ) (t : SparsePrefixTree) (idx : List Bool) (val : List UInt8),
      idx.length = depth → ptLookup depth (ptInsert depth t idx val) idx = some val
  | 0, _, [], _, _ => rfl
  | 0, _, _ :: _, _, h => by simp at h
  | h + 1, _, [], _, hlen => by simp at hlen
  | h + 1, .empty, b :: bs, val, hlen => by
    cases b <;> simpa [ptInsert, ptLookup] using
      ptLookup_insert_self h .empty bs val (by simpa using hlen)
  | h + 1, .leaf _, b :: bs, val, hlen => by
    cases b <;> simpa [ptInsert, ptLookup] using
      ptLookup_insert_self h .empty bs val (by simpa using hlen)
  | h + 1, .branch l r, b :: bs, val, hlen => by
    cases b
    · simpa [ptInsert, ptLookup] using ptLookup_insert_self h l bs val (by simpa using hlen)
    · simpa [ptInsert, ptLookup] using ptLookup_insert_self h r bs val (by simpa using hlen)

/-- Inserting at `idx₁` does not alter `ptLookup` at any distinct `idx₂ ≠ idx₁`. -/
theorem ptLookup_insert_ne :
    ∀ (depth : ℕ) (t : SparsePrefixTree) (idx₁ idx₂ : List Bool) (val : List UInt8),
      idx₁.length = depth → idx₂.length = depth → idx₁ ≠ idx₂ →
      ptLookup depth (ptInsert depth t idx₁ val) idx₂ = ptLookup depth t idx₂
  | 0, _, [], [], _, _, _, hne => absurd rfl hne
  | 0, _, _ :: _, _, _, h1, _, _ => by simp at h1
  | 0, _, _, _ :: _, _, _, h2, _ => by simp at h2
  | h + 1, _, [], _, _, h1, _, _ => by simp at h1
  | h + 1, _, _, [], _, _, h2, _ => by simp at h2
  | h + 1, .empty, b₁ :: bs₁, b₂ :: bs₂, val, h1, h2, hne => by
    cases b₁ <;> cases b₂ <;> simp only [ptInsert, ptLookup, Bool.false_eq_true, ↓reduceIte]
    · simpa only [ptLookup_empty] using
        ptLookup_insert_ne h .empty bs₁ bs₂ val (by simpa using h1) (by simpa using h2)
          (fun e => hne (congrArg (false :: ·) e))
    · simpa only [ptLookup_empty] using
        ptLookup_insert_ne h .empty bs₁ bs₂ val (by simpa using h1) (by simpa using h2)
          (fun e => hne (congrArg (true :: ·) e))
  | h + 1, .leaf _, b₁ :: bs₁, b₂ :: bs₂, val, h1, h2, hne => by
    cases b₁ <;> cases b₂ <;> simp only [ptInsert, ptLookup, Bool.false_eq_true, ↓reduceIte]
    · simpa only [ptLookup_empty] using
        ptLookup_insert_ne h .empty bs₁ bs₂ val (by simpa using h1) (by simpa using h2)
          (fun e => hne (congrArg (false :: ·) e))
    · simpa only [ptLookup_empty] using
        ptLookup_insert_ne h .empty bs₁ bs₂ val (by simpa using h1) (by simpa using h2)
          (fun e => hne (congrArg (true :: ·) e))
  | h + 1, .branch l r, b₁ :: bs₁, b₂ :: bs₂, val, h1, h2, hne => by
    cases b₁ <;> cases b₂ <;> simp only [ptInsert, ptLookup, Bool.false_eq_true, ↓reduceIte]
    · exact ptLookup_insert_ne h l bs₁ bs₂ val (by simpa using h1) (by simpa using h2)
        (fun e => hne (congrArg (false :: ·) e))
    · exact ptLookup_insert_ne h r bs₁ bs₂ val (by simpa using h1) (by simpa using h2)
        (fun e => hne (congrArg (true :: ·) e))

/-- Generate the bottom-up sibling hash path (from leaf level `0` up to root level `depth - 1`) for
`idx` in a `SparsePrefixTree` of depth `depth`, serving uniformly for both inclusion (`some val`)
and non-inclusion (`none`) proofs. -/
@[expose] def ptProof {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8) :
    ℕ → SparsePrefixTree → List Bool → List D
  | 0, _, _ => []
  | _ + 1, _, [] => []
  | h + 1, .empty, _ :: bs =>
    ptProof H toBytes h .empty bs ++ [ptEmptyAt H toBytes h]
  | h + 1, .leaf _, _ :: bs =>
    ptProof H toBytes h .empty bs ++ [ptEmptyAt H toBytes h]
  | h + 1, .branch l r, b :: bs =>
    if b then ptProof H toBytes h r bs ++ [ptRoot H toBytes h l]
    else ptProof H toBytes h l bs ++ [ptRoot H toBytes h r]

/-- Exact length of `ptProof`: equals `depth` whenever `idx.length = depth`. -/
@[simp, scoped grind =]
theorem length_ptProof {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8) :
    ∀ (depth : ℕ) (t : SparsePrefixTree) (idx : List Bool),
      idx.length = depth → (ptProof H toBytes depth t idx).length = depth
  | 0, _, _, _ => rfl
  | _ + 1, _, [], hlen => by simp at hlen
  | h + 1, .empty, _ :: bs, hlen => by
    simp [ptProof, length_ptProof H toBytes h .empty bs (by simpa using hlen)]
  | h + 1, .leaf _, _ :: bs, hlen => by
    simp [ptProof, length_ptProof H toBytes h .empty bs (by simpa using hlen)]
  | h + 1, .branch l r, b :: bs, hlen => by
    cases b
    · simp [ptProof, length_ptProof H toBytes h l bs (by simpa using hlen)]
    · simp [ptProof, length_ptProof H toBytes h r bs (by simpa using hlen)]

/-- Bottom-up prefix-tree fold along reversed index bits `idx.reverse` paired with sibling hashes
`siblings`. -/
@[expose] def ptFoldProof {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (idx : List Bool) (cur : D) (siblings : List D) : D :=
  (idx.reverse.zip siblings).foldl
    (fun acc bs => if bs.1 then ptNodeHash H toBytes bs.2 acc else ptNodeHash H toBytes acc bs.2)
    cur

/-- Verify a Key Transparency sparse prefix-tree inclusion (`result = some val`) or non-inclusion
(`result = none`) proof for `idx` against `(depth, root)`. -/
@[expose] def verifyPrefixProof {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (depth : ℕ) (idx : List Bool)
    (result : Option (List UInt8)) (siblings : List D) (root : D) : Bool :=
  (idx.length == depth) && (siblings.length == depth) &&
    (ptFoldProof H toBytes idx (H (ptLeafPreimage result)) siblings == root)

private theorem ptFoldProof_cons_append {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (b : Bool) (bs : List Bool) (cur sib : D) (rest : List D) (hlen : bs.length = rest.length) :
    ptFoldProof H toBytes (b :: bs) cur (rest ++ [sib]) =
      if b then ptNodeHash H toBytes sib (ptFoldProof H toBytes bs cur rest)
      else ptNodeHash H toBytes (ptFoldProof H toBytes bs cur rest) sib := by
  unfold ptFoldProof
  rw [List.reverse_cons, List.zip_append (by simp [hlen])]
  simp [List.foldl_append]

/-- **Completeness of Key Transparency sparse prefix-tree proofs (both inclusion and
non-inclusion)**: for any `SparsePrefixTree` and any `depth`-bit index `idx`, `ptProof` verifies
`ptLookup depth t idx` (whether `some val` or `none`) against `ptRoot H toBytes depth t`. -/
theorem verifyPrefixProof_ptProof {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (depth : ℕ) (t : SparsePrefixTree) (idx : List Bool)
    (hlen : idx.length = depth) :
    verifyPrefixProof H toBytes depth idx (ptLookup depth t idx)
      (ptProof H toBytes depth t idx) (ptRoot H toBytes depth t) = true := by
  have hfold : ∀ (d : ℕ) (tr : SparsePrefixTree) (ix : List Bool), ix.length = d →
      ptFoldProof H toBytes ix (H (ptLeafPreimage (ptLookup d tr ix)))
        (ptProof H toBytes d tr ix) = ptRoot H toBytes d tr := by
    intro d
    induction d with
    | zero =>
      intro tr ix hix
      obtain rfl : ix = [] := List.eq_nil_of_length_eq_zero hix
      cases tr <;> rfl
    | succ h ih =>
      intro tr ix hix
      match ix with
      | [] => simp at hix
      | b :: bs =>
        have hbs : bs.length = h := by simpa using hix
        cases tr with
        | empty =>
          simp only [ptLookup, ptProof, ptRoot, ptEmptyAt]
          rw [ptFoldProof_cons_append H toBytes b bs _ _ _
            (by rw [hbs, length_ptProof _ _ _ _ _ hbs])]
          have hrec := ih .empty bs hbs
          simp only [ptLookup, ptRoot] at hrec
          cases b <;> simp [hrec]
        | leaf val =>
          simp only [ptLookup, ptProof, ptRoot, ptEmptyAt]
          rw [ptFoldProof_cons_append H toBytes b bs _ _ _
            (by rw [hbs, length_ptProof _ _ _ _ _ hbs])]
          have hrec := ih .empty bs hbs
          simp only [ptLookup, ptRoot] at hrec
          cases b <;> simp [hrec]
        | branch l r =>
          cases b
          · simp only [ptLookup, Bool.false_eq_true, ↓reduceIte, ptProof, ptRoot]
            rw [ptFoldProof_cons_append H toBytes false bs _ _ _
              (by rw [hbs, length_ptProof _ _ _ _ _ hbs])]
            simp [ih l bs hbs]
          · simp only [ptLookup, ↓reduceIte, ptProof, ptRoot]
            rw [ptFoldProof_cons_append H toBytes true bs _ _ _
              (by rw [hbs, length_ptProof _ _ _ _ _ hbs])]
            simp [ih r bs hbs]
  unfold verifyPrefixProof
  simp [hlen, length_ptProof H toBytes depth t idx hlen, hfold depth t idx hlen]

/-! ### Explicit two-proof prefix-tree collision extraction and polytime certificate -/

private structure PrefixColState (D : Type) where
  d₁ : D
  d₂ : D
  found : Option (List UInt8 × List UInt8)

private enc_structure encPrefixColState (D : Type) (encD : D ↪ List Bool) :
    PrefixColState D where
  d₁ : encD, d₂ : encD, found : encByteCollisionOption

private def prefixColStep {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (st : PrefixColState D) (elem : Bool × D × D) :
    PrefixColState D :=
  if st.found.isSome then st
  else
    let u₁ := if elem.1 then ptNodeInput toBytes elem.2.1 st.d₁
              else ptNodeInput toBytes st.d₁ elem.2.1
    let u₂ := if elem.1 then ptNodeInput toBytes elem.2.2 st.d₂
              else ptNodeInput toBytes st.d₂ elem.2.2
    let n₁ := H u₁
    let n₂ := H u₂
    let col := if u₁ ≠ u₂ ∧ n₁ = n₂ then some (u₁, u₂) else none
    ⟨n₁, n₂, col⟩

/-- Deterministically extract an explicit hash collision `(u, v)` (`u ≠ v ∧ H u = H v`) from two
verified sparse prefix-tree proofs for the same index `idx` with differing lookup results
`res₁ ≠ res₂` (covering both equivocating keys `some v₁ ≠ some v₂` and inclusion-vs-non-inclusion
`some v ≠ none`). -/
def extractPrefixCollision {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (idx : List Bool) (res₁ res₂ : Option (List UInt8))
    (sibs₁ sibs₂ : List D) : Option (List UInt8 × List UInt8) :=
  let u₁ := ptLeafPreimage res₁
  let u₂ := ptLeafPreimage res₂
  let d₁ := H u₁
  let d₂ := H u₂
  let initFound := if u₁ ≠ u₂ ∧ d₁ = d₂ then some (u₁, u₂) else none
  ((idx.reverse.zip (sibs₁.zip sibs₂)).foldl (prefixColStep H toBytes) ⟨d₁, d₂, initFound⟩).found

private theorem foldl_prefixColStep_found_some {D : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (xs : List (Bool × D × D)) (st : PrefixColState D)
    {col : List UInt8 × List UInt8} (h : st.found = some col) :
    (xs.foldl (prefixColStep H toBytes) st).found = some col := by
  induction xs generalizing st with
  | nil => exact h
  | cons x rest ih =>
    simp only [List.foldl_cons, prefixColStep, h, Option.isSome_some, ↓reduceIte]
    exact ih _ h

private theorem foldl_prefixColStep_spec {D : Type} [DecidableEq D] {H : List UInt8 → D}
    {toBytes : D → List UInt8} (hpair : DigestPairInjective H toBytes) :
    ∀ (bits : List Bool) (s₁ s₂ : List D) (d₁ d₂ : D),
      bits.length = s₁.length → bits.length = s₂.length →
      (∃ w₁, d₁ = H w₁) → (∃ w₂, d₂ = H w₂) → d₁ ≠ d₂ →
      (bits.zip s₁).foldl
        (fun acc bs =>
          if bs.1 then ptNodeHash H toBytes bs.2 acc else ptNodeHash H toBytes acc bs.2)
        d₁ =
      (bits.zip s₂).foldl
        (fun acc bs =>
          if bs.1 then ptNodeHash H toBytes bs.2 acc else ptNodeHash H toBytes acc bs.2)
        d₂ →
      ∃ u v, ((bits.zip (s₁.zip s₂)).foldl (prefixColStep H toBytes) ⟨d₁, d₂, none⟩).found =
        some (u, v) ∧ u ≠ v ∧ H u = H v
  | [], [], [], d₁, d₂, _, _, _, _, hne, heq => absurd heq hne
  | [], _ :: _, _, _, _, h1, _, _, _, _, _ => by simp at h1
  | [], _, _ :: _, _, _, _, h2, _, _, _, _ => by simp at h2
  | _ :: _, [], _, _, _, h1, _, _, _, _, _ => by simp at h1
  | _ :: _, _, [], _, _, _, h2, _, _, _, _ => by simp at h2
  | b :: bs, x₁ :: t₁, x₂ :: t₂, d₁, d₂, h1, h2, ⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩, hne, heq => by
    simp only [List.zip_cons_cons, List.foldl_cons, prefixColStep, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte] at heq ⊢
    set u₁ := if b then ptNodeInput toBytes x₁ d₁ else ptNodeInput toBytes d₁ x₁
    set u₂ := if b then ptNodeInput toBytes x₂ d₂ else ptNodeInput toBytes d₂ x₂
    have hu_ne : u₁ ≠ u₂ := by
      cases b
      · simp only [u₁, u₂, Bool.false_eq_true, ↓reduceIte]
        exact fun hEq => hne (ptNodeInput_inj hpair
          (Or.inl ⟨⟨w₁, congrArg (List.length ∘ toBytes) hw₁⟩,
            ⟨w₂, congrArg (List.length ∘ toBytes) hw₂⟩⟩) hEq).1
      · simp only [u₁, u₂, ↓reduceIte]
        exact fun hEq => hne (ptNodeInput_inj hpair
          (Or.inr ⟨⟨w₁, congrArg (List.length ∘ toBytes) hw₁⟩,
            ⟨w₂, congrArg (List.length ∘ toBytes) hw₂⟩⟩) hEq).2
    have heq' : (bs.zip t₁).foldl (fun acc p =>
          if p.1 then ptNodeHash H toBytes p.2 acc else ptNodeHash H toBytes acc p.2) (H u₁) =
        (bs.zip t₂).foldl (fun acc p =>
          if p.1 then ptNodeHash H toBytes p.2 acc else ptNodeHash H toBytes acc p.2) (H u₂) := by
      cases b <;> simpa only [u₁, u₂, Bool.false_eq_true, ↓reduceIte, ptNodeHash] using heq
    by_cases hH : H u₁ = H u₂
    · refine ⟨u₁, u₂, ?_, hu_ne, hH⟩
      exact foldl_prefixColStep_found_some H toBytes _ _ (by simp [hu_ne, hH])
    · have hnone : (if u₁ ≠ u₂ ∧ H u₁ = H u₂ then some (u₁, u₂) else none) = none := by
        simp [hH]
      rw [hnone]
      exact foldl_prefixColStep_spec hpair bs t₁ t₂ (H u₁) (H u₂) (by simpa using h1)
        (by simpa using h2) ⟨_, rfl⟩ ⟨_, rfl⟩ hH heq'

/-- **Soundness of Key Transparency prefix-tree binding**: any two accepted prefix proofs for the
same `idx` and `root` with `res₁ ≠ res₂` yield an explicit `H`-collision via
`extractPrefixCollision`. -/
theorem extractPrefixCollision_spec {D : Type} [DecidableEq D] {H : List UInt8 → D}
    {toBytes : D → List UInt8} (hpair : DigestPairInjective H toBytes)
    {depth : ℕ} {idx : List Bool} {res₁ res₂ : Option (List UInt8)}
    {sibs₁ sibs₂ : List D} {root : D} (hne : res₁ ≠ res₂)
    (h1 : verifyPrefixProof H toBytes depth idx res₁ sibs₁ root = true)
    (h2 : verifyPrefixProof H toBytes depth idx res₂ sibs₂ root = true) :
    ∃ u v, extractPrefixCollision H toBytes idx res₁ res₂ sibs₁ sibs₂ = some (u, v) ∧
      u ≠ v ∧ H u = H v := by
  unfold verifyPrefixProof at h1 h2
  simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2
  obtain ⟨⟨hidx, hs1⟩, hf1⟩ := h1
  obtain ⟨⟨_, hs2⟩, hf2⟩ := h2
  have hu_ne : ptLeafPreimage res₁ ≠ ptLeafPreimage res₂ := ptLeafPreimage_injective.ne hne
  unfold extractPrefixCollision
  dsimp only
  by_cases hH : H (ptLeafPreimage res₁) = H (ptLeafPreimage res₂)
  · refine ⟨ptLeafPreimage res₁, ptLeafPreimage res₂, ?_, hu_ne, hH⟩
    exact foldl_prefixColStep_found_some H toBytes _ _ (by simp [hu_ne, hH])
  · have hnone : (if ptLeafPreimage res₁ ≠ ptLeafPreimage res₂ ∧
        H (ptLeafPreimage res₁) = H (ptLeafPreimage res₂) then
        some (ptLeafPreimage res₁, ptLeafPreimage res₂) else none) = none := by
      simp [hH]
    rw [hnone]
    exact foldl_prefixColStep_spec hpair idx.reverse sibs₁ sibs₂ _ _
      (by simp [hidx, hs1]) (by simp [hidx, hs2]) ⟨_, rfl⟩ ⟨_, rfl⟩ hH (hf1.trans hf2.symm)

private structure PrefixColIn (Param D : Type) where
  param : Param
  idx : List Bool
  res₁ : Option (List UInt8)
  res₂ : Option (List UInt8)
  sibs₁ : List D
  sibs₂ : List D

private enc_structure encPrefixColIn (Param : Type) (encParam : Param ↪ List Bool)
    (D : Type) (encD : D ↪ List Bool) : PrefixColIn Param D where
  param : encParam, idx : encBits, res₁ : (encSilentOption encUInt8List),
  res₂ : (encSilentOption encUInt8List), sibs₁ : (encList encD), sibs₂ : (encList encD)

private theorem computableInPolyTime_ptLeafPreimage :
    ComputableInPolyTime ptLeafPreimage (encSilentOption encUInt8List) encUInt8List := by
  have hcons : ComputableInPolyTime (fun x : List UInt8 => 0x11 :: x) encUInt8List encUInt8List :=
    ComputableInPolyTime.uint8List_cons' (.const 0x11) .id'
  have hopt : ComputableInPolyTime
      (fun o : Option (List UInt8) => o.elim [0x10] (fun v => 0x11 :: v))
      (encSilentOption encUInt8List) encUInt8List := by
    have _ := hcons
    realize_ppt
  exact hopt.of_enc_eq fun o => by cases o <;> rfl

private theorem computableInPolyTime_prefixColStep {Param D : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List) :
    ComputableInPolyTime
      (fun q : (Param × PrefixColState D) × (Bool × D × D) =>
        prefixColStep (byteHash H q.1.1) toBytes q.1.2 q.2)
      (encProd (encProd encParam (encPrefixColState D encD))
        (encProd encBool (encProd encD encD)))
      (encPrefixColState D encD) := by
  let encStep := encProd (encProd encParam (encPrefixColState D encD))
    (encProd encBool (encProd encD encD))
  have hcond : ∀ {s d : ((Param × PrefixColState D) × (Bool × D × D)) → D},
      ComputableInPolyTime s encStep encD → ComputableInPolyTime d encStep encD →
      ComputableInPolyTime
        (fun q => if q.2.1 then ptNodeInput toBytes (s q) (d q)
                  else ptNodeInput toBytes (d q) (s q)) encStep encUInt8List := by
    intro s d hs hd
    have _ := htoBytes.comp hs; have _ := htoBytes.comp hd
    realize_ppt [ptNodeInput]
  have hu1 := hcond (s := fun q => q.2.2.1) (d := fun q => q.1.2.d₁)
    (by realize_ppt) (by realize_ppt)
  have hu2 := hcond (s := fun q => q.2.2.2) (d := fun q => q.1.2.d₂)
    (by realize_ppt) (by realize_ppt)
  have _ := computableInPolyTime_byteHash hH (d := fun q => q.1.1) (by realize_ppt) hu1
  have _ := computableInPolyTime_byteHash hH (d := fun q => q.1.1) (by realize_ppt) hu2
  realize_ppt [prefixColStep]

private theorem prefixColState_inv_step {Param D : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    {poly qBytes : Polynomial ℕ}
    (hpoly : ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (hqBytes : ∀ a, (encUInt8List (toBytes a)).length ≤ qBytes.eval (encD a).length)
    (x : PrefixColIn Param D) (st : PrefixColState D) (elem : Bool × D × D)
    (hmem : elem ∈ x.idx.reverse.zip (x.sibs₁.zip x.sibs₂))
    (hinv :
      let B := max (poly.eval (encParam x.param).length)
        ((encList encD x.sibs₁).length + (encList encD x.sibs₂).length)
      let U := 2 * qBytes.eval B + (encSilentOption encUInt8List x.res₁).length +
        (encSilentOption encUInt8List x.res₂).length + 16
      (encD st.d₁).length ≤ B ∧ (encD st.d₂).length ≤ B ∧
      match st.found with
      | none => True
      | some (u, v) => (encUInt8List u).length ≤ U ∧ (encUInt8List v).length ≤ U) :
    let B := max (poly.eval (encParam x.param).length)
      ((encList encD x.sibs₁).length + (encList encD x.sibs₂).length)
    let U := 2 * qBytes.eval B + (encSilentOption encUInt8List x.res₁).length +
      (encSilentOption encUInt8List x.res₂).length + 16
    let st' := prefixColStep (byteHash H x.param) toBytes st elem
    (encD st'.d₁).length ≤ B ∧ (encD st'.d₂).length ≤ B ∧
    match st'.found with
    | none => True
    | some (u, v) => (encUInt8List u).length ≤ U ∧ (encUInt8List v).length ≤ U := by
  dsimp only at hinv ⊢
  set B := max (poly.eval (encParam x.param).length)
    ((encList encD x.sibs₁).length + (encList encD x.sibs₂).length)
  obtain ⟨hzip1, hzip2⟩ := length_enc_fst_snd_of_mem_zip encD (List.of_mem_zip hmem).2
  have hs1 : (encD elem.2.1).length ≤ B := hzip1.trans (le_max_right _ _)
  have hs2 : (encD elem.2.2).length ≤ B := hzip2.trans (le_max_right _ _)
  unfold prefixColStep
  by_cases hsome : st.found.isSome = true
  · rw [ite_eq_left hsome]
    exact hinv
  · rw [ite_eq_right hsome]
    refine ⟨(hpoly x.param _).trans (le_max_left _ _),
      (hpoly x.param _).trans (le_max_left _ _), ?_⟩
    have hnd : ∀ a b, (encD a).length ≤ B → (encD b).length ≤ B →
        (encUInt8List (ptNodeInput toBytes a b)).length ≤ 2 * qBytes.eval B + 8 :=
      fun a b ha hb => by
      have := (hqBytes a).trans (Polynomial.eval_mono qBytes ha)
      have := (hqBytes b).trans (Polynomial.eval_mono qBytes hb)
      simp only [ptNodeInput, encUInt8List_cons, encUInt8List_append, List.length_append,
        length_encUInt8]
      omega
    dsimp only
    cases elem.1 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs
    · have := hnd st.d₁ elem.2.1 hinv.1 hs1
      have := hnd st.d₂ elem.2.2 hinv.2.1 hs2
      omega
    · trivial
    · have := hnd elem.2.1 st.d₁ hs1 hinv.1
      have := hnd elem.2.2 st.d₂ hs2 hinv.2.1
      omega
    · trivial

private theorem length_encUInt8List_ptLeafPreimage_le (o : Option (List UInt8)) :
    (encUInt8List (ptLeafPreimage o)).length ≤ (encSilentOption encUInt8List o).length + 8 := by
  cases o with
  | none => simp [ptLeafPreimage, ptEmptyLeafInput, encSilentOption_none]
  | some v =>
    simp only [ptLeafPreimage, ptLeafInput, encUInt8List_cons, encSilentOption_some,
      List.length_append, List.length_cons, length_encUInt8]
    omega

private theorem computableInPolyTime_extractPrefixCollision_in {Param D : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List) :
    ComputableInPolyTime
      (fun x : PrefixColIn Param D =>
        extractPrefixCollision (byteHash H x.param) toBytes
          x.idx x.res₁ x.res₂ x.sibs₁ x.sibs₂)
      (encPrefixColIn Param encParam D encD) encByteCollisionOption := by
  obtain ⟨poly, hpoly⟩ := hDlen
  obtain ⟨qBytes, hqBytes⟩ := htoBytes.polyBounded_length.exists_polynomial
  let encI := encPrefixColIn Param encParam D encD
  let B := fun x : PrefixColIn Param D =>
    max (poly.eval (encParam x.param).length)
      ((encList encD x.sibs₁).length + (encList encD x.sibs₂).length)
  let U := fun x : PrefixColIn Param D =>
    2 * qBytes.eval (B x) + (encSilentOption encUInt8List x.res₁).length +
      (encSilentOption encUInt8List x.res₂).length + 16
  have hinit : ComputableInPolyTime
      (fun x : PrefixColIn Param D =>
        let u₁ := ptLeafPreimage x.res₁
        let u₂ := ptLeafPreimage x.res₂
        let d₁ := byteHash H x.param u₁
        let d₂ := byteHash H x.param u₂
        ({ d₁, d₂, found := if u₁ ≠ u₂ ∧ d₁ = d₂ then some (u₁, u₂) else none } :
          PrefixColState D)) encI (encPrefixColState D encD) := by
    have hp1 := computableInPolyTime_ptLeafPreimage.comp
      (encPrefixColIn_res₁_polyTime Param encParam D encD .id')
    have hp2 := computableInPolyTime_ptLeafPreimage.comp
      (encPrefixColIn_res₂_polyTime Param encParam D encD .id')
    have _ := computableInPolyTime_byteHash hH (d := fun x : PrefixColIn Param D => x.param)
      (by realize_ppt) hp1
    have _ := computableInPolyTime_byteHash hH (d := fun x : PrefixColIn Param D => x.param)
      (by realize_ppt) hp2
    realize_ppt
  have hzip : ComputableInPolyTime
      (fun x : PrefixColIn Param D => x.idx.reverse.zip (x.sibs₁.zip x.sibs₂))
      encI (encList (encProd encBool (encProd encD encD))) := by
    have _ := ComputableInDegree.bitsToList.computableInPolyTime.comp
      (encIn := encI) (g := fun x : PrefixColIn Param D => x.idx.reverse) (by realize_ppt)
    realize_ppt
  have hfold := ComputableInPolyTime.foldlWith_inv
    (encIn := encI) (encA := encProd encBool (encProd encD encD))
    (encL := encList (encProd encBool (encProd encD encD)))
    (encP := encParam) (encB := encPrefixColState D encD)
    (par := fun x => x.param) (list := fun x => x.idx.reverse.zip (x.sibs₁.zip x.sibs₂))
    (init := fun x =>
      let u₁ := ptLeafPreimage x.res₁
      let u₂ := ptLeafPreimage x.res₂
      let d₁ := byteHash H x.param u₁
      let d₂ := byteHash H x.param u₂
      ⟨d₁, d₂, if u₁ ≠ u₂ ∧ d₁ = d₂ then some (u₁, u₂) else none⟩)
    (step := fun d st elem => prefixColStep (byteHash H d) toBytes st elem)
    (by realize_ppt) hzip hinit (computableInPolyTime_prefixColStep hH htoBytes)
    (fun x st => (encD st.d₁).length ≤ B x ∧ (encD st.d₂).length ≤ B x ∧
      match st.found with
      | none => True
      | some (u, v) => (encUInt8List u).length ≤ U x ∧ (encUInt8List v).length ≤ U x)
    (fun x => by
      refine ⟨(hpoly x.param _).trans (le_max_left _ _),
        (hpoly x.param _).trans (le_max_left _ _), ?_⟩
      dsimp only
      split_ifs
      · have := length_encUInt8List_ptLeafPreimage_le x.res₁
        have := length_encUInt8List_ptLeafPreimage_le x.res₂
        dsimp only [U]; omega
      · trivial)
    (fun x st elem hmem hinv => prefixColState_inv_step hpoly hqBytes x st elem hmem hinv)
    (size := fun x => 4 * B x + 3 * U x + 16)
    (by
      have hpolyB := PolyBounded.of_polynomiallyBounded_comp
        (Cslib.PolynomiallyBounded.polynomial_eval poly)
        (encPrefixColIn_param_polyTime Param encParam D encD .id').polyBounded_length
      have hB : PolyBounded (fun x => (encI x).length) B := by
        dsimp only [B]
        growth_poly [hpolyB,
          (encPrefixColIn_sibs₁_polyTime Param encParam D encD .id').polyBounded_length,
          (encPrefixColIn_sibs₂_polyTime Param encParam D encD .id').polyBounded_length]
      have hU : PolyBounded (fun x => (encI x).length) U := by
        dsimp only [U]
        growth_poly [PolyBounded.of_polynomiallyBounded_comp
            (Cslib.PolynomiallyBounded.polynomial_eval qBytes) hB,
          (encPrefixColIn_res₁_polyTime Param encParam D encD .id').polyBounded_length,
          (encPrefixColIn_res₂_polyTime Param encParam D encD .id').polyBounded_length]
      growth_poly [hB, hU])
    (fun x st ⟨hd1, hd2, hfd⟩ => by
      have := length_encByteCollisionOption_le (U := U x) hfd
      simp only [encPrefixColState_apply]; enc_len)
  exact (encPrefixColState_found_polyTime D encD .id').comp hfold

/-- `extractPrefixCollision` is computable in polynomial time whenever `H` and `toBytes` are
computable in polynomial time and `H`'s encoded digests are polynomially bounded in `encParam d`. -/
@[program_certificate]
theorem computableInPolyTime_extractPrefixCollision {γ Param D : Type} [DecidableEq D]
    {encIn : γ ↪ List Bool} {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List)
    {d : γ → Param} {idx : γ → List Bool} {res₁ res₂ : γ → Option (List UInt8)}
    {sibs₁ sibs₂ : γ → List D}
    (hd : ComputableInPolyTime d encIn encParam)
    (hidx : ComputableInPolyTime idx encIn encBits)
    (hres₁ : ComputableInPolyTime res₁ encIn (encSilentOption encUInt8List))
    (hres₂ : ComputableInPolyTime res₂ encIn (encSilentOption encUInt8List))
    (hsibs₁ : ComputableInPolyTime sibs₁ encIn (encList encD))
    (hsibs₂ : ComputableInPolyTime sibs₂ encIn (encList encD)) :
    ComputableInPolyTime
      (fun x => extractPrefixCollision (byteHash H (d x)) toBytes
        (idx x) (res₁ x) (res₂ x) (sibs₁ x) (sibs₂ x))
      encIn encByteCollisionOption :=
  (computableInPolyTime_extractPrefixCollision_in hH hDlen htoBytes).comp
    (encPrefixColIn_mk_polyTime Param encParam D encD hd hidx hres₁ hres₂ hsibs₁ hsibs₂)

/-! ### Epoch-logged Key Transparency directory receipts and completeness -/

/-- Serialized epoch prefix-tree roots committed to the Key Transparency epoch log. -/
@[expose] def ktEpochRoots {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (depth : ℕ) (epochs : List SparsePrefixTree) : List (List UInt8) :=
  epochs.map fun t => toBytes (ptRoot H toBytes depth t)

/-- RFC 9162 Merkle log root committing to a chronological sequence of Key Transparency epoch
prefix-tree roots. -/
@[expose] def ktLogRoot {D : Type} (H : List UInt8 → D) (toBytes : D → List UInt8)
    (depth : ℕ) (epochs : List SparsePrefixTree) : D :=
  mth H toBytes (ktEpochRoots H toBytes depth epochs)

/-- A Key Transparency lookup receipt for a label at a given epoch, bundling the VRF output index,
VRF proof, epoch prefix-tree root, RFC 9162 epoch-log inclusion proof, and sparse prefix-tree
inclusion/non-inclusion sibling path. -/
@[ext]
structure KTLookupReceipt (D VRFProof : Type) where
  /-- Fixed-depth binary VRF index `VRF(sk, label)`. -/
  vrfIndex : List Bool
  /-- VRF proof certifying `vrfIndex` for `label` under `vrfPK`. -/
  vrfProof : VRFProof
  /-- Claimed sparse prefix-tree root at the target epoch. -/
  epochTreeRoot : D
  /-- RFC 9162 inclusion proof binding `toBytes epochTreeRoot` into the epoch log root. -/
  epochLogProof : List D
  /-- Sparse prefix-tree sibling path binding `(vrfIndex, valueOpt)` to `epochTreeRoot`. -/
  prefixSiblings : List D
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `KTLookupReceipt D VRFProof`. -/
enc_structure encKTLookupReceipt (D : Type) (encD : D ↪ List Bool)
    (VRFProof : Type) (encVRFProof : VRFProof ↪ List Bool) :
    KTLookupReceipt D VRFProof where
  vrfIndex : encBits, vrfProof : encVRFProof, epochTreeRoot : encD,
  epochLogProof : (encList encD), prefixSiblings : (encList encD)

/-- Build a Key Transparency lookup receipt for `(vrfIndex, vrfProof)` at `epoch`. -/
@[expose] def ktBuildLookupReceipt {D VRFProof : Type} (H : List UInt8 → D)
    (toBytes : D → List UInt8) (depth : ℕ) (epochs : List SparsePrefixTree) (epoch : ℕ)
    (vrfIndex : List Bool) (vrfProof : VRFProof) : KTLookupReceipt D VRFProof :=
  let tree := epochs.getD epoch .empty
  let epochTreeRoot := ptRoot H toBytes depth tree
  let epochLogProof := inclusionProof H toBytes (ktEpochRoots H toBytes depth epochs) epoch
  let prefixSiblings := ptProof H toBytes depth tree vrfIndex
  { vrfIndex, vrfProof, epochTreeRoot, epochLogProof, prefixSiblings }

/-- Verify a Key Transparency lookup receipt against VRF verification predicate `vrfVerify`,
`vrfPK`, `label`, `epoch`, `numEpochs`, `logRoot`, and claimed lookup outcome `valueOpt`. -/
@[expose] def ktVerifyLookup {D PK VRFProof : Type} [DecidableEq D]
    (H : List UInt8 → D) (toBytes : D → List UInt8) (depth : ℕ)
    (vrfVerify : PK → List UInt8 → List Bool → VRFProof → Bool)
    (vrfPK : PK) (label : List UInt8) (epoch numEpochs : ℕ) (logRoot : D)
    (valueOpt : Option (List UInt8)) (receipt : KTLookupReceipt D VRFProof) : Bool :=
  vrfVerify vrfPK label receipt.vrfIndex receipt.vrfProof &&
    verifyInclusion H toBytes epoch numEpochs (toBytes receipt.epochTreeRoot)
      receipt.epochLogProof logRoot &&
    verifyPrefixProof H toBytes depth receipt.vrfIndex valueOpt
      receipt.prefixSiblings receipt.epochTreeRoot

/-- **Completeness of Key Transparency lookup receipts (inclusion and non-inclusion)**: given a
valid VRF evaluation `(vrfIndex, vrfProof)` of length `depth` and any `epoch < epochs.length`,
`ktBuildLookupReceipt` passes `ktVerifyLookup` for `ptLookup depth epochs[epoch] vrfIndex` against
`ktLogRoot H toBytes depth epochs`. -/
theorem ktVerifyLookup_ktBuildLookupReceipt {D PK VRFProof : Type} [DecidableEq D]
    (H : List UInt8 → D) (toBytes : D → List UInt8) (depth : ℕ)
    (vrfVerify : PK → List UInt8 → List Bool → VRFProof → Bool)
    (vrfPK : PK) (label : List UInt8) (epochs : List SparsePrefixTree)
    {epoch : ℕ} (he : epoch < epochs.length)
    (vrfIndex : List Bool) (vrfProof : VRFProof)
    (hlen : vrfIndex.length = depth)
    (hvrf : vrfVerify vrfPK label vrfIndex vrfProof = true) :
    ktVerifyLookup H toBytes depth vrfVerify vrfPK label epoch epochs.length
      (ktLogRoot H toBytes depth epochs) (ptLookup depth epochs[epoch] vrfIndex)
      (ktBuildLookupReceipt H toBytes depth epochs epoch vrfIndex vrfProof) = true := by
  have hget : epochs.getD epoch .empty = epochs[epoch] := List.getD_eq_getElem epochs .empty he
  have hinc := verifyInclusion_inclusionProof H toBytes (ktEpochRoots H toBytes depth epochs)
    (index := epoch) (by simpa [ktEpochRoots] using he)
  simp only [ktEpochRoots, List.length_map, List.getElem_map] at hinc
  have hpre := verifyPrefixProof_ptProof H toBytes depth epochs[epoch] vrfIndex hlen
  unfold ktVerifyLookup ktBuildLookupReceipt ktLogRoot ktEpochRoots
  simp only [hget, hvrf, hinc, hpre, Bool.and_self]

/-! ### Key Transparency directory-binding & VRF-uniqueness security games and reductions -/

/-- Deterministically extract an explicit hash collision from two verified Key Transparency lookup
receipts sharing the same `(vrfIndex, epoch, numEpochs, logRoot)` while claiming differing lookup
outcomes `value₁ ≠ value₂`. -/
def extractKTEquivocationCollision {D VRFProof : Type} [DecidableEq D] (H : List UInt8 → D)
    (toBytes : D → List UInt8) (epoch numEpochs : ℕ)
    (value₁ value₂ : Option (List UInt8))
    (receipt₁ receipt₂ : KTLookupReceipt D VRFProof) :
    Option (List UInt8 × List UInt8) :=
  if receipt₁.epochTreeRoot ≠ receipt₂.epochTreeRoot then
    extractTwoInclusionCollision H toBytes epoch numEpochs
      (toBytes receipt₁.epochTreeRoot) (toBytes receipt₂.epochTreeRoot)
      receipt₁.epochLogProof receipt₂.epochLogProof
  else
    extractPrefixCollision H toBytes receipt₁.vrfIndex value₁ value₂
      receipt₁.prefixSiblings receipt₂.prefixSiblings

/-- **Deterministic same-index Key Transparency collision extraction**: if two receipts verify
`value₁ ≠ value₂` at the same `(vrfIndex, epoch, numEpochs, logRoot)`, then
`extractKTEquivocationCollision` explicitly constructs an `H`-collision. -/
theorem extractKTEquivocationCollision_spec {D PK VRFProof : Type} [DecidableEq D]
    {H : List UInt8 → D} {toBytes : D → List UInt8} (hpair : DigestPairInjective H toBytes)
    {depth : ℕ} {vrfVerify : PK → List UInt8 → List Bool → VRFProof → Bool}
    {vrfPK : PK} {label : List UInt8} {epoch numEpochs : ℕ} {logRoot : D}
    {value₁ value₂ : Option (List UInt8)} {receipt₁ receipt₂ : KTLookupReceipt D VRFProof}
    (hidx_eq : receipt₁.vrfIndex = receipt₂.vrfIndex) (hne : value₁ ≠ value₂)
    (h1 : ktVerifyLookup H toBytes depth vrfVerify vrfPK label epoch numEpochs logRoot value₁
      receipt₁ = true)
    (h2 : ktVerifyLookup H toBytes depth vrfVerify vrfPK label epoch numEpochs logRoot value₂
      receipt₂ = true) :
    ∃ u v, extractKTEquivocationCollision H toBytes epoch numEpochs value₁ value₂
        receipt₁ receipt₂ = some (u, v) ∧ u ≠ v ∧ H u = H v := by
  unfold ktVerifyLookup at h1 h2
  simp only [Bool.and_eq_true] at h1 h2
  unfold extractKTEquivocationCollision
  by_cases hroot : receipt₁.epochTreeRoot ≠ receipt₂.epochTreeRoot
  · rw [ite_eq_left hroot]
    exact extractTwoInclusionCollision_spec hpair
      ((injective_toBytes_of_digestPairInjective hpair).ne hroot) h1.1.2 h2.1.2
  · rw [ite_eq_right hroot]
    have hroot_eq : receipt₁.epochTreeRoot = receipt₂.epochTreeRoot := not_not.mp hroot
    exact extractPrefixCollision_spec hpair hne h1.2 (hidx_eq ▸ hroot_eq ▸ h2.2)

/-- Output of a VRF uniqueness adversary: a valid public key `vrfPK`, input `label`, and two
accepted `(index, proof)` pairs with `index₁ ≠ index₂`. -/
@[ext]
structure VRFUniquenessOutput (PK VRFProof : Type) where
  /-- Public VRF key. -/
  vrfPK : PK
  /-- Target user label. -/
  label : List UInt8
  /-- First claimed VRF index. -/
  index₁ : List Bool
  /-- First VRF proof. -/
  proof₁ : VRFProof
  /-- Second claimed VRF index. -/
  index₂ : List Bool
  /-- Second VRF proof. -/
  proof₂ : VRFProof
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `VRFUniquenessOutput PK VRFProof`. -/
enc_structure encVRFUniquenessOutput (PK : Type) (encPK : PK ↪ List Bool)
    (VRFProof : Type) (encVRFProof : VRFProof ↪ List Bool) :
    VRFUniquenessOutput PK VRFProof where
  vrfPK : encPK, label : encUInt8List, index₁ : encBits, proof₁ : encVRFProof,
  index₂ : encBits, proof₂ : encVRFProof

/-- A VRF uniqueness breaker receives `(n, d)` and outputs a `VRFUniquenessOutput PK VRFProof`. -/
abbrev VRFUniquenessBreaker (Param PK VRFProof : Type) :=
  ℕ → Param → ProbComp (VRFUniquenessOutput PK VRFProof)

/-- Winning condition for the VRF uniqueness game. -/
@[expose] def isVRFUniquenessBreak {PK VRFProof : Type}
    (vrfValidPK : PK → Bool)
    (vrfVerify : PK → List UInt8 → List Bool → VRFProof → Bool)
    (out : VRFUniquenessOutput PK VRFProof) : Bool :=
  vrfValidPK out.vrfPK && (out.index₁ != out.index₂) &&
    vrfVerify out.vrfPK out.label out.index₁ out.proof₁ &&
    vrfVerify out.vrfPK out.label out.index₂ out.proof₂

/-- **VRF uniqueness security game**: draw `d ← setup n`, run `adversary n d`, and accept when it
outputs two verifying proofs for distinct VRF outputs on the same valid public key and label. -/
@[expose] noncomputable def vrfUniquenessGame {Param PK VRFProof : Type}
    (setup : ℕ → PMF Param) (vrfValidPK : Param → PK → Bool)
    (vrfVerify : Param → PK → List UInt8 → List Bool → VRFProof → Bool)
    (adversary : VRFUniquenessBreaker Param PK VRFProof) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => do
    let out ← adversary n d
    return isVRFUniquenessBreak (vrfValidPK d) (vrfVerify d) out

/-- Output of a Key Transparency directory-binding / lookup-equivocation adversary: a valid VRF
public key, target label, epoch position, epoch log root, two distinct claimed lookup outcomes
`value₁ ≠ value₂`, and two claimed `KTLookupReceipt`s. -/
@[ext]
structure KTDirectoryEquivocationOutput (D PK VRFProof : Type) where
  /-- Public VRF key of the directory. -/
  vrfPK : PK
  /-- Target user label. -/
  label : List UInt8
  /-- Target epoch index (unary). -/
  epoch : ℕ
  /-- Total epoch count in the log (unary). -/
  numEpochs : ℕ
  /-- Committed RFC 9162 epoch-log root. -/
  logRoot : D
  /-- First claimed lookup result (`some val` or `none`). -/
  value₁ : Option (List UInt8)
  /-- Second claimed distinct lookup result. -/
  value₂ : Option (List UInt8)
  /-- First lookup receipt. -/
  receipt₁ : KTLookupReceipt D VRFProof
  /-- Second lookup receipt. -/
  receipt₂ : KTLookupReceipt D VRFProof
  deriving DecidableEq, Repr, Inhabited

/-- Encoding of `KTDirectoryEquivocationOutput D PK VRFProof`. -/
enc_structure encKTDirectoryEquivocationOutput
    (D : Type) (encD : D ↪ List Bool) (PK : Type) (encPK : PK ↪ List Bool)
    (VRFProof : Type) (encVRFProof : VRFProof ↪ List Bool) :
    KTDirectoryEquivocationOutput D PK VRFProof where
  vrfPK : encPK, label : encUInt8List, epoch : encUnary, numEpochs : encUnary,
  logRoot : encD, value₁ : (encSilentOption encUInt8List), value₂ : (encSilentOption encUInt8List),
  receipt₁ : (encKTLookupReceipt D encD VRFProof encVRFProof),
  receipt₂ : (encKTLookupReceipt D encD VRFProof encVRFProof)

/-- A Key Transparency directory-equivocation adversary receives `(n, d)` and outputs a
`KTDirectoryEquivocationOutput D PK VRFProof`. -/
abbrev KTDirectoryEquivocator (Param D PK VRFProof : Type) :=
  ℕ → Param → ProbComp (KTDirectoryEquivocationOutput D PK VRFProof)

/-- Winning condition for the Key Transparency directory-binding / lookup-uniqueness game. -/
@[expose] def isKTDirectoryEquivocation {D PK VRFProof : Type} [DecidableEq D]
    (H : List UInt8 → D) (toBytes : D → List UInt8) (depth : ℕ)
    (vrfValidPK : PK → Bool)
    (vrfVerify : PK → List UInt8 → List Bool → VRFProof → Bool)
    (out : KTDirectoryEquivocationOutput D PK VRFProof) : Bool :=
  vrfValidPK out.vrfPK && (out.value₁ != out.value₂) &&
    ktVerifyLookup H toBytes depth vrfVerify out.vrfPK out.label out.epoch out.numEpochs
      out.logRoot out.value₁ out.receipt₁ &&
    ktVerifyLookup H toBytes depth vrfVerify out.vrfPK out.label out.epoch out.numEpochs
      out.logRoot out.value₂ out.receipt₂

/-- Propositional characterization of `isKTDirectoryEquivocation`. -/
@[simp, scoped grind =]
theorem isKTDirectoryEquivocation_eq_true_iff {D PK VRFProof : Type} [DecidableEq D]
    {H : List UInt8 → D} {toBytes : D → List UInt8} {depth : ℕ}
    {vrfValidPK : PK → Bool} {vrfVerify : PK → List UInt8 → List Bool → VRFProof → Bool}
    {out : KTDirectoryEquivocationOutput D PK VRFProof} :
    isKTDirectoryEquivocation H toBytes depth vrfValidPK vrfVerify out = true ↔
      vrfValidPK out.vrfPK = true ∧ out.value₁ ≠ out.value₂ ∧
      ktVerifyLookup H toBytes depth vrfVerify out.vrfPK out.label out.epoch out.numEpochs
        out.logRoot out.value₁ out.receipt₁ = true ∧
      ktVerifyLookup H toBytes depth vrfVerify out.vrfPK out.label out.epoch out.numEpochs
        out.logRoot out.value₂ out.receipt₂ = true := by
  simp only [isKTDirectoryEquivocation, Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]

/-- **Key Transparency directory-binding & equivocation-free lookup game**: draw `d ← setup n`,
run `adversary n d`, and accept when it equivocates on a single `(vrfPK, label, epoch, logRoot)`. -/
@[expose] noncomputable def ktDirectoryEquivocationGame {Param D PK VRFProof : Type} [DecidableEq D]
    (setup : ℕ → PMF Param) (H : Param → List Bool → D) (toBytes : D → List UInt8) (depth : ℕ)
    (vrfValidPK : Param → PK → Bool)
    (vrfVerify : Param → PK → List UInt8 → List Bool → VRFProof → Bool)
    (adversary : KTDirectoryEquivocator Param D PK VRFProof) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => do
    let out ← adversary n d
    return isKTDirectoryEquivocation (byteHash H d) toBytes depth (vrfValidPK d) (vrfVerify d) out

/-- Asymptotic Key Transparency directory binding (equivocation-free lookup): every uniform strict
PPT `KTDirectoryEquivocator` wins `ktDirectoryEquivocationGame` with negligible probability. -/
abbrev KTDirectoryBinding {Param D PK VRFProof : Type} [DecidableEq D]
    (encParam : Param ↪ List Bool) (encD : D ↪ List Bool) (encPK : PK ↪ List Bool)
    (encVRFProof : VRFProof ↪ List Bool)
    (setup : ℕ → PMF Param) (H : Param → List Bool → D) (toBytes : D → List UInt8) (depth : ℕ)
    (vrfValidPK : Param → PK → Bool)
    (vrfVerify : Param → PK → List UInt8 → List Bool → VRFProof → Bool) : Prop :=
  Game.Indistinguishable
    (ktDirectoryEquivocationGame setup H toBytes depth vrfValidPK vrfVerify)
    (fun _ _ => PMF.pure false)
    (fun adversary =>
      IsPPTOn (encProd encUnary encParam)
        (encKTDirectoryEquivocationOutput D encD PK encPK VRFProof encVRFProof)
        (fun p => adversary p.1 p.2))

/-- Explicit VRF-uniqueness reduction from a `KTDirectoryEquivocator`: project the two VRF index
and proof pairs from the adversary's equivocating lookup receipts. -/
def ktEquivocatorToVRFUniquenessBreaker {Param D PK VRFProof : Type}
    (adversary : KTDirectoryEquivocator Param D PK VRFProof) :
    VRFUniquenessBreaker Param PK VRFProof :=
  fun n d => do
    let out ← adversary n d
    return { vrfPK := out.vrfPK, label := out.label,
             index₁ := out.receipt₁.vrfIndex, proof₁ := out.receipt₁.vrfProof,
             index₂ := out.receipt₂.vrfIndex, proof₂ := out.receipt₂.vrfProof }

/-- Explicit CRHF collision-finding reduction from a `KTDirectoryEquivocator`: run `adversary n d`
and invoke `extractKTEquivocationCollision`. -/
def ktEquivocatorToCollisionFinder {Param D PK VRFProof : Type} [DecidableEq D]
    (H : Param → List Bool → D) (toBytes : D → List UInt8)
    (adversary : KTDirectoryEquivocator Param D PK VRFProof) : CollisionFinderFor Param :=
  fun n d => do
    let out ← adversary n d
    return unwrapCollisionPair (extractKTEquivocationCollision (byteHash H d) toBytes
      out.epoch out.numEpochs out.value₁ out.value₂ out.receipt₁ out.receipt₂)

/-- **Concrete two-event Key Transparency directory-binding bound**: for every security parameter
`n` and adversary, the directory-equivocation probability is bounded by the sum of the VRF
uniqueness-breaking probability and the hash collision-finding probability. -/
theorem succProbability_ktDirectoryEquivocationGame_le {Param D PK VRFProof : Type} [DecidableEq D]
    (setup : ℕ → PMF Param) (H : Param → List Bool → D) (toBytes : D → List UInt8)
    (valid : ℕ → Param → List Bool → Bool) (depth : ℕ)
    (vrfValidPK : Param → PK → Bool)
    (vrfVerify : Param → PK → List UInt8 → List Bool → VRFProof → Bool)
    (hpair : ∀ d, DigestPairInjective (byteHash H d) toBytes)
    (adversary : KTDirectoryEquivocator Param D PK VRFProof) (n : ℕ)
    (hvalid : ∀ d ∈ (setup n).support, ∀ xs : List UInt8, valid n d (encUInt8List xs) = true) :
    Game.succProbability
        (ktDirectoryEquivocationGame setup H toBytes depth vrfValidPK vrfVerify adversary n) ≤
      Game.succProbability
        (vrfUniquenessGame setup vrfValidPK vrfVerify
          (ktEquivocatorToVRFUniquenessBreaker adversary) n) +
      Game.succProbability
        (collisionGameFor (Digest := fun _ => D) setup H valid
          (ktEquivocatorToCollisionFinder H toBytes adversary) n) := by
  rw [← ENNReal.coe_le_coe, ENNReal.coe_add]
  simp only [Game.succProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
  simp only [ktDirectoryEquivocationGame, vrfUniquenessGame, collisionGameFor, Game.withSetup,
    collisionExperiment, ktEquivocatorToVRFUniquenessBreaker, ktEquivocatorToCollisionFinder,
    pmf_norm, PMF.bind_apply, ← tsum_add]
  refine tsum_le_tsum fun d => ?_
  by_cases hd : (setup n) d = 0
  · simp [hd]
  · have hd_supp : d ∈ (setup n).support := (PMF.mem_support_iff _ _).mpr hd
    rw [← mul_add]
    gcongr
    rw [← tsum_add]
    refine tsum_le_tsum fun out => ?_
    rw [← mul_add]
    gcongr
    cases hwin : isKTDirectoryEquivocation (byteHash H d) toBytes depth (vrfValidPK d)
        (vrfVerify d) out
    · simp
    · obtain ⟨hpk, hne, hk1, hk2⟩ := isKTDirectoryEquivocation_eq_true_iff.mp hwin
      by_cases hidx : out.receipt₁.vrfIndex = out.receipt₂.vrfIndex
      · have hcol := isCollisionFor_unwrapCollisionPair (H := H) (valid := valid) (n := n) (d := d)
          (hvalid d hd_supp) (extractKTEquivocationCollision_spec (hpair d) hidx hne hk1 hk2)
        simp [hcol]
      · have hvrf_win : isVRFUniquenessBreak (vrfValidPK d) (vrfVerify d)
            { vrfPK := out.vrfPK, label := out.label,
              index₁ := out.receipt₁.vrfIndex, proof₁ := out.receipt₁.vrfProof,
              index₂ := out.receipt₂.vrfIndex, proof₂ := out.receipt₂.vrfProof } = true := by
          unfold ktVerifyLookup at hk1 hk2
          simp only [Bool.and_eq_true] at hk1 hk2
          simp [isVRFUniquenessBreak, hpk, hidx, hk1.1.1, hk2.1.1]
        simp [hvrf_win]

/-- **PPT efficiency witness for `ktEquivocatorToVRFUniquenessBreaker`**: uniform strict PPT
whenever `adversary` is uniform strict PPT. -/
@[program_certificate]
theorem isPPTOn_ktEquivocatorToVRFUniquenessBreaker {Param D PK VRFProof : Type}
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool} {encPK : PK ↪ List Bool}
    {encVRFProof : VRFProof ↪ List Bool}
    {adversary : KTDirectoryEquivocator Param D PK VRFProof}
    (hAdv : IsPPTOn (encProd encUnary encParam)
      (encKTDirectoryEquivocationOutput D encD PK encPK VRFProof encVRFProof)
      (fun p => adversary p.1 p.2)) :
    IsPPTOn (encProd encUnary encParam) (encVRFUniquenessOutput PK encPK VRFProof encVRFProof)
      (fun p => ktEquivocatorToVRFUniquenessBreaker adversary p.1 p.2) := by
  exact hAdv.map_pair
    (second := fun p : (ℕ × Param) × KTDirectoryEquivocationOutput D PK VRFProof =>
      ({ vrfPK := p.2.vrfPK, label := p.2.label,
         index₁ := p.2.receipt₁.vrfIndex, proof₁ := p.2.receipt₁.vrfProof,
         index₂ := p.2.receipt₂.vrfIndex, proof₂ := p.2.receipt₂.vrfProof } :
        VRFUniquenessOutput PK VRFProof))
    (by realize_ppt)

/-- **PPT efficiency witness for `ktEquivocatorToCollisionFinder`**: uniform strict PPT whenever
`H` and `toBytes` are polynomial-time with polynomially bounded encoded digests and `adversary` is
uniform strict PPT. -/
@[program_certificate]
theorem isPPTOn_ktEquivocatorToCollisionFinder {Param D PK VRFProof : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool} {encPK : PK ↪ List Bool}
    {encVRFProof : VRFProof ↪ List Bool}
    {H : Param → List Bool → D} {toBytes : D → List UInt8}
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List)
    {adversary : KTDirectoryEquivocator Param D PK VRFProof}
    (hAdv : IsPPTOn (encProd encUnary encParam)
      (encKTDirectoryEquivocationOutput D encD PK encPK VRFProof encVRFProof)
      (fun p => adversary p.1 p.2)) :
    IsPPTOn (encProd encUnary encParam) (encProd encBits encBits)
      (fun p => ktEquivocatorToCollisionFinder H toBytes adversary p.1 p.2) := by
  refine hAdv.map_pair (computableInPolyTime_unwrapCollisionPair.comp
    (g := fun p : (ℕ × Param) × KTDirectoryEquivocationOutput D PK VRFProof =>
      extractKTEquivocationCollision (byteHash H p.1.2) toBytes
        p.2.epoch p.2.numEpochs p.2.value₁ p.2.value₂ p.2.receipt₁ p.2.receipt₂) ?_)
  let encStep := encProd (encProd encUnary encParam)
    (encKTDirectoryEquivocationOutput D encD PK encPK VRFProof encVRFProof)
  have hto1 : ComputableInPolyTime
      (fun p : (ℕ × Param) × KTDirectoryEquivocationOutput D PK VRFProof =>
        toBytes p.2.receipt₁.epochTreeRoot) encStep encUInt8List :=
    htoBytes.comp (by realize_ppt)
  have hto2 : ComputableInPolyTime
      (fun p : (ℕ × Param) × KTDirectoryEquivocationOutput D PK VRFProof =>
        toBytes p.2.receipt₂.epochTreeRoot) encStep encUInt8List :=
    htoBytes.comp (by realize_ppt)
  have htwo := computableInPolyTime_extractTwoInclusionCollision
    (encIn := encProd (encProd encUnary encParam)
      (encKTDirectoryEquivocationOutput D encD PK encPK VRFProof encVRFProof))
    hH hDlen htoBytes (d := fun p => p.1.2) (index := fun p => p.2.epoch)
    (size := fun p => p.2.numEpochs) (leaf₁ := fun p => toBytes p.2.receipt₁.epochTreeRoot)
    (leaf₂ := fun p => toBytes p.2.receipt₂.epochTreeRoot)
    (proof₁ := fun p => p.2.receipt₁.epochLogProof) (proof₂ := fun p => p.2.receipt₂.epochLogProof)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) hto1 hto2 (by realize_ppt) (by realize_ppt)
  have hpre := computableInPolyTime_extractPrefixCollision
    (encIn := encProd (encProd encUnary encParam)
      (encKTDirectoryEquivocationOutput D encD PK encPK VRFProof encVRFProof))
    hH hDlen htoBytes (d := fun p => p.1.2) (idx := fun p => p.2.receipt₁.vrfIndex)
    (res₁ := fun p => p.2.value₁) (res₂ := fun p => p.2.value₂)
    (sibs₁ := fun p => p.2.receipt₁.prefixSiblings) (sibs₂ := fun p => p.2.receipt₂.prefixSiblings)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (by realize_ppt)
  realize_ppt [extractKTEquivocationCollision]

/-- **Asymptotic Key Transparency directory binding from computational VRF uniqueness + CRHF**:
combining computational VRF uniqueness (`Game.Indistinguishable (vrfUniquenessGame ...)`) and
`CollisionResistantForOn` yields `KTDirectoryBinding`. -/
theorem ktDirectoryBinding_of_vrfUniqueness_and_collisionResistant
    {Param D PK VRFProof : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {encPK : PK ↪ List Bool} {encVRFProof : VRFProof ↪ List Bool}
    {setup : ℕ → PMF Param} {H : Param → List Bool → D} {toBytes : D → List UInt8}
    {valid : ℕ → Param → List Bool → Bool} {depth : ℕ}
    {vrfValidPK : Param → PK → Bool}
    {vrfVerify : Param → PK → List UInt8 → List Bool → VRFProof → Bool}
    (hVRF : Game.Indistinguishable
      (vrfUniquenessGame setup vrfValidPK vrfVerify)
      (fun _ _ => PMF.pure false)
      (fun breaker =>
        IsPPTOn (encProd encUnary encParam)
          (encVRFUniquenessOutput PK encPK VRFProof encVRFProof)
          (fun p => breaker p.1 p.2)))
    (hCR : CollisionResistantForOn (Digest := fun _ => D) encParam setup H valid)
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List)
    (hpair : ∀ d, DigestPairInjective (byteHash H d) toBytes)
    (hvalid : ∀ᶠ n in Filter.atTop, ∀ d ∈ (setup n).support, ∀ xs : List UInt8,
      valid n d (encUInt8List xs) = true) :
    KTDirectoryBinding encParam encD encPK encVRFProof setup H toBytes depth
      vrfValidPK vrfVerify := by
  refine Game.Indistinguishable.of_negligible_succProbability fun adversary hAdv => ?_
  have hneg1 := Game.Indistinguishable.negligible_succProbability hVRF
    (ktEquivocatorToVRFUniquenessBreaker adversary)
    (isPPTOn_ktEquivocatorToVRFUniquenessBreaker hAdv)
  have hneg2 := hCR.negligible (ktEquivocatorToCollisionFinder H toBytes adversary)
    (isPPTOn_ktEquivocatorToCollisionFinder hH hDlen htoBytes hAdv)
  negligible eventually (hvalid.mono fun n hn =>
    succProbability_ktDirectoryEquivocationGame_le setup H toBytes valid depth vrfValidPK
      vrfVerify hpair adversary n hn)

/-- **Asymptotic Key Transparency directory binding from perfect `VRF.UniqueOn` + CRHF**:
when every parameter's VRF satisfies `Cslib.Crypto.VRF.UniqueOn`, `CollisionResistantForOn` alone
implies `KTDirectoryBinding` with zero VRF-uniqueness loss. -/
theorem ktDirectoryBinding_of_uniqueVRF_and_collisionResistant
    {Param D PK SK VRFProof : Type} [DecidableEq D]
    {encParam : Param ↪ List Bool} {encD : D ↪ List Bool}
    {encPK : PK ↪ List Bool} {encVRFProof : VRFProof ↪ List Bool}
    {setup : ℕ → PMF Param} {H : Param → List Bool → D} {toBytes : D → List UInt8}
    {valid : ℕ → Param → List Bool → Bool} {depth : ℕ}
    {vrf : Param → VRF PK SK (List UInt8) (List Bool) VRFProof}
    {vrfValidPK : Param → PK → Bool}
    (hUnique : ∀ d, (vrf d).UniqueOn (fun pk => vrfValidPK d pk = true))
    (hCR : CollisionResistantForOn (Digest := fun _ => D) encParam setup H valid)
    (hH : ComputableInPolyTime (fun p : Param × List Bool => H p.1 p.2)
      (encProd encParam encBits) encD)
    (hDlen : ∃ poly : Polynomial ℕ, ∀ d x, (encD (H d x)).length ≤ poly.eval (encParam d).length)
    (htoBytes : ComputableInPolyTime toBytes encD encUInt8List)
    (hpair : ∀ d, DigestPairInjective (byteHash H d) toBytes)
    (hvalid : ∀ᶠ n in Filter.atTop, ∀ d ∈ (setup n).support, ∀ xs : List UInt8,
      valid n d (encUInt8List xs) = true) :
    KTDirectoryBinding encParam encD encPK encVRFProof setup H toBytes depth vrfValidPK
      (fun d => (vrf d).verify) := by
  have hVRF0 : Game.Indistinguishable
      (vrfUniquenessGame setup vrfValidPK (fun d => (vrf d).verify))
      (fun _ _ => PMF.pure false)
      (fun breaker =>
        IsPPTOn (encProd encUnary encParam)
          (encVRFUniquenessOutput PK encPK VRFProof encVRFProof)
          (fun p => breaker p.1 p.2)) := by
    refine Game.Indistinguishable.of_negligible_succProbability fun breaker _ => ?_
    have hzero : ∀ n, Game.succProbability
        (vrfUniquenessGame setup vrfValidPK (fun d => (vrf d).verify) breaker n) = 0 := by
      intro n
      have hfalse : ∀ d (out : VRFUniquenessOutput PK VRFProof),
          isVRFUniquenessBreak (vrfValidPK d) (vrf d).verify out = false := fun d out => by
        rw [Bool.eq_false_iff]
        intro hwin
        simp only [isVRFUniquenessBreak, Bool.and_eq_true, bne_iff_ne, ne_eq] at hwin
        exact hwin.1.1.2 (hUnique d out.vrfPK hwin.1.1.1 out.label out.index₁ out.index₂
          out.proof₁ out.proof₂ hwin.1.2 hwin.2)
      simp [vrfUniquenessGame, Game.withSetup, Game.succProbability, hfalse, pmf_norm]
    simp [hzero]
  exact ktDirectoryBinding_of_vrfUniqueness_and_collisionResistant hVRF0 hCR hH hDlen htoBytes
    hpair hvalid

/-! ### Reusable `DLEQVRF` integration for Key Transparency -/

/-- Derive a fixed-depth `depth`-bit Key Transparency prefix-tree index from a serialized VRF
pre-output `γWord` using bit-string hash `indexHash` (padding with `false` if shorter). -/
@[expose] def dleqKTIndex (indexHash : List Bool → List Bool) (depth : ℕ) (γWord : List Bool) :
    List Bool :=
  let bits := indexHash γWord
  (bits ++ List.replicate depth false).take depth

/-- `dleqKTIndex` always produces a bit string of exact length `depth`. -/
@[simp, scoped grind =]
theorem length_dleqKTIndex (indexHash : List Bool → List Bool) (depth : ℕ) (γWord : List Bool) :
    (dleqKTIndex indexHash depth γWord).length = depth := by
  simp [dleqKTIndex]

/-- **Adaptive multi-proof ROM wrong-index soundness for `DLEQVRF`-indexed Key Transparency**:
after `Qp` VRF evaluations and `Qro` RO queries under an honest key `pk = sk • g`, any adaptive ROM
adversary producing a fresh verified proof on a pre-output `w` whose Key Transparency prefix-tree
index `dleqKTIndex indexHash depth (encG w)` differs from
`dleqKTIndex indexHash depth (encG (sk • u))` succeeds with probability at most
`Qp * (Qp + Qro) / q + (Qro + 1) / |C|`. -/
theorem ktDLEQVRF_adaptive_wrongIndex_soundness_rom_le {q : ℕ} {G C : Type} [AddCommGroup G]
    [Module (ZMod q) G] [DecidableEq G] [Fact q.Prime] [Fintype C] [Nonempty C]
    {ι : C ↪ ZMod q} {g : G} (hg : g ≠ 0) (encG : G → List Bool)
    (indexHash : List Bool → List Bool) (depth : ℕ) (sk : ZMod q)
    {A : NIZKSimProver (ZMod q) (G × G × G) (G × G) C (ZMod q)} {Qp Qro : ℕ}
    (hA : A.CallBounded Qp Qro) :
    (Game.succProbability
      (fiatShamirNIZKRealExtGameOn
        (fun (u, v, w) => decide (v = sk • g ∧
          dleqKTIndex indexHash depth (encG w) ≠ dleqKTIndex indexHash depth (encG (sk • u))))
        (chaumPedersen ι g)
        (fun α (u, v, w) => decide (α • g = v ∧ α • u = w)) A) : ℝ) ≤
      Qp * (Qp + Qro) / q + (Qro + 1) / Fintype.card C := by
  have hmono : Game.succProbability
      (fiatShamirNIZKRealExtGameOn
        (fun (u, v, w) => decide (v = sk • g ∧
          dleqKTIndex indexHash depth (encG w) ≠ dleqKTIndex indexHash depth (encG (sk • u))))
        (chaumPedersen ι g)
        (fun α (u, v, w) => decide (α • g = v ∧ α • u = w)) A) ≤
      Game.succProbability
        (fiatShamirNIZKRealExtGameOn
          (fun (u, v, w) => decide (v = sk • g ∧ w ≠ sk • u))
          (chaumPedersen ι g)
          (fun α (u, v, w) => decide (α • g = v ∧ α • u = w)) A) := by
    change ((fiatShamirNIZKRealExtGameOn _ _ _ A) true).toNNReal ≤
      ((fiatShamirNIZKRealExtGameOn _ _ _ A) true).toNNReal
    apply ENNReal.toNNReal_mono (PMF.apply_ne_top _ _)
    simp only [fiatShamirNIZKRealExtGameOn, pmf_norm]
    refine tsum_le_tsum fun s => mul_le_mul_right ?_ _
    refine tsum_le_tsum fun r => mul_le_mul_right ?_ _
    refine tsum_le_tsum fun v => mul_le_mul_right ?_ _
    rcases r with ⟨⟨⟨u, pk, w⟩, prf⟩, ⟨cache, proved⟩⟩
    rcases v with ⟨acc, _⟩
    simp only [PMF.pure_apply]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      apply h2
      have h1' := h1.symm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1'
      symm
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨h1'.1.1.1, fun hw => h1'.1.1.2 (by rw [hw])⟩, h1'.1.2⟩, h1'.2⟩
    · exact bot_le
    · exact le_rfl
  exact (NNReal.coe_le_coe.mpr hmono).trans
    (dleqVRF_adaptive_honestKey_wrongOutput_soundness_rom_le hg sk hA)

/-- **Word-level `DLEQVRF` Key Transparency completeness**: evaluating `DLEQVRF.dleqVRFEval` on an
encoded group input `F.encode d u`, deriving
`vrfIndex := dleqKTIndex indexHash depth evalOut.output`,
and building a `ktBuildLookupReceipt` at `epoch < epochs.length` simultaneously passes
`DLEQVRF.dleqVRFVerify`, `TLog.verifyInclusion`, and `verifyPrefixProof` with probability `1`. -/
theorem dleqVRF_kt_word_complete {D : Type} [DecidableEq D]
    (F : PrimeOrderGroupFamily) (chalLen : ℕ → ℕ) (n : ℕ) (d : F.Desc)
    (H : List UInt8 → D) (toBytes : D → List UInt8)
    (indexHash : List Bool → List Bool) (depth : ℕ)
    (sk : ℕ) (u : F.Carrier d) (epochs : List SparsePrefixTree)
    {epoch : ℕ} (he : epoch < epochs.length) (cache : List (List Bool × List Bool)) :
    ProbComp.eval (do
      let pk := F.encode d ((sk : ZMod (F.order d)) • F.generator d)
      let input := F.encode d u
      let (evalOut, cache') ←
        ((dleqVRFEval F chalLen n d sk input).runState (dleqWordRO (chalLen n))).run cache
      let vrfIndex := dleqKTIndex indexHash depth evalOut.output
      let rcpt := ktBuildLookupReceipt H toBytes depth epochs epoch vrfIndex evalOut.proof
      let (vrfOk, _) ←
        ((dleqVRFVerify F chalLen n d pk input evalOut.output rcpt.vrfProof).runState
          (dleqWordRO (chalLen n))).run cache'
      let logOk := verifyInclusion H toBytes epoch epochs.length (toBytes rcpt.epochTreeRoot)
        rcpt.epochLogProof (ktLogRoot H toBytes depth epochs)
      let preOk := verifyPrefixProof H toBytes depth rcpt.vrfIndex
        (ptLookup depth epochs[epoch] vrfIndex) rcpt.prefixSiblings rcpt.epochTreeRoot
      return vrfOk && logOk && preOk) = PMF.pure true := by
  have hget : epochs.getD epoch .empty = epochs[epoch] := List.getD_eq_getElem epochs .empty he
  have hinc : ∀ (evalOut : DLEQVRFEvalOutput),
      verifyInclusion H toBytes epoch epochs.length
        (toBytes (ptRoot H toBytes depth epochs[epoch]))
        (inclusionProof H toBytes (ktEpochRoots H toBytes depth epochs) epoch)
        (ktLogRoot H toBytes depth epochs) = true := fun _ => by
    have h := verifyInclusion_inclusionProof H toBytes (ktEpochRoots H toBytes depth epochs)
      (index := epoch) (by simpa [ktEpochRoots] using he)
    simpa only [ktEpochRoots, List.length_map, List.getElem_map, ktLogRoot] using h
  have hpre : ∀ (evalOut : DLEQVRFEvalOutput),
      verifyPrefixProof H toBytes depth (dleqKTIndex indexHash depth evalOut.output)
        (ptLookup depth epochs[epoch] (dleqKTIndex indexHash depth evalOut.output))
        (ptProof H toBytes depth epochs[epoch] (dleqKTIndex indexHash depth evalOut.output))
        (ptRoot H toBytes depth epochs[epoch]) = true := fun evalOut =>
    verifyPrefixProof_ptProof H toBytes depth epochs[epoch] _ (length_dleqKTIndex ..)
  have heq_prog :
      (do
        let pk := F.encode d ((sk : ZMod (F.order d)) • F.generator d)
        let input := F.encode d u
        let (evalOut, cache') ←
          ((dleqVRFEval F chalLen n d sk input).runState (dleqWordRO (chalLen n))).run cache
        let vrfIndex := dleqKTIndex indexHash depth evalOut.output
        let rcpt := ktBuildLookupReceipt H toBytes depth epochs epoch vrfIndex evalOut.proof
        let (vrfOk, _) ←
          ((dleqVRFVerify F chalLen n d pk input evalOut.output rcpt.vrfProof).runState
            (dleqWordRO (chalLen n))).run cache'
        let logOk := verifyInclusion H toBytes epoch epochs.length (toBytes rcpt.epochTreeRoot)
          rcpt.epochLogProof (ktLogRoot H toBytes depth epochs)
        let preOk := verifyPrefixProof H toBytes depth rcpt.vrfIndex
          (ptLookup depth epochs[epoch] vrfIndex) rcpt.prefixSiblings rcpt.epochTreeRoot
        return vrfOk && logOk && preOk) =
      (do
        let pk := F.encode d ((sk : ZMod (F.order d)) • F.generator d)
        let input := F.encode d u
        let (evalOut, cache') ←
          ((dleqVRFEval F chalLen n d sk input).runState (dleqWordRO (chalLen n))).run cache
        let (vrfOk, _) ←
          ((dleqVRFVerify F chalLen n d pk input evalOut.output evalOut.proof).runState
            (dleqWordRO (chalLen n))).run cache'
        return vrfOk) := by
    dsimp only
    congr 1
    funext ⟨evalOut, cache'⟩
    simp only [ktBuildLookupReceipt, hget, hinc evalOut, hpre evalOut, Bool.and_true]
  rw [heq_prog]
  exact dleqVRFVerify_of_eval F chalLen n d sk u cache

end Cslib.Crypto.Protocols.Transparency
