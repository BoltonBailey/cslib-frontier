/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.HashSig.WOTSPlus
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind

/-!
# eXtended Merkle Signature Scheme (XMSS and XMSS^MT, RFC 8391 Section 4)

This module formalizes the RFC 8391 stateful hash-based signature scheme `XMSS` (Section 4.1) and
single-path hypertree certification for `XMSS^MT` (Section 4.2) on top of `WOTSPlus.lean`, together
with deterministic collision extraction and checked stateful leaf-reuse attack witnesses. Concrete
CR-based stateful `q`-query `XMSS` `EUF-CMA` reduction lemmas (falling short of RFC 8391's CR-free
`SPR`/`M-eTCR` + `PRF` security), the `SK_SEED` `PRF` derivation hop, and non-uniform
fixed-parameter `of_finite` efficiency certificates (pending a bounded concrete complexity model)
live in `CslibFrontier.Crypto.Protocols.HashSig.XMSS.Security`
(no multi-tree `XMSS^MT` `EUF-CMA` reduction is claimed):

1. **`randHash`, `ltree`, and `ADRS`-tweaked Merkle trees (RFC 8391 Section 4.1):**
   `XMSSHashSpec`, `XMSSParams`, keyed bitmasked `randHash` (Algorithm 7), L-tree compression
   `ltree` (Algorithm 8), `ADRS.hashTree`-tweaked Merkle tree construction (`xmssNode`,
   `xmssTreeRoot`, `xmssAuthPath`, `xmssRootFromLeaf`), path completeness
   (`xmssRootFromLeaf_authPath`), and deterministic Merkle/L-tree collision extraction
   (`extractXMSSNodeCollision`, `extractXMSSNodeCollision_spec`).
2. **Stateful XMSS signer, seed derivation, exhaustion, completeness, and single-path `XMSS^MT`:**
   `XMSSSecretKey` with explicit leaf index `idx`, exhaustion guard (`xmssSign_exhausted`),
   monotonic state transition `idx ↦ idx + 1` (`xmssSign_idx_succ`), `PRF`-based leaf key
   derivation from a master `SK_SEED` (`deriveLeafSKsFromSeed`), honest completeness for every leaf
   `idx < 2 ^ h` (`xmssVerify_xmssSign`), and validated `XMSSMTParams` hypertree verification plus
   single-path stateless certification (`xmssmtLeafIdx`, `xmssmtTreeAddr`, `xmssmtSignPath`,
   `xmssmtSignPath_exhausted`, `xmssmtVerify`, `xmssmtVerify_xmssmtSignPath`). Unlike RFC 8391
   Algorithm 16, `xmssmtSignPath` takes one active tree's leaf-key table per layer and an explicit
   randomizer `r` without caching intermediate tree signatures or mutating secret-key state.
3. **Checked stateful leaf-reuse attack witnesses (`Game.succProbability = 1`,
   `Game.advantage = 1`):** `xmssTreeSig_leaf_reuse_attack_advantage_one` proves an unconditional
   two-digest leaf-reuse forgery on reduced tree signatures `xmssTreeSig`;
   `xmss_multi_leaf_reuse_attack_of_digest_cover` proves full message-level `xmssVerify` forgery
   whenever `k` fixed queries reusing leaf `idx` produce realized `H_msg` digests whose base-`w`
   `msgBytesWithChecksum` digit vectors coordinatewise bound `m*`'s realized digit vector from
   below for all key triples (instantiated on a key-sensitive `H_msg`); and
   `xmss_leaf_reuse_attack_of_universal_hMsg_preimages` /
   `xmssCollision_wins_of_universal_hMsg_preimage` record the degenerate two-message special case
   whose key-independent `H_msg` preimage hypothesis directly breaks `XMSSCollision.wins`.

## References

* A. Huelsing, D. Butin, S. Gazdag, J. Rijneveld, and A. Mohaisen, *XMSS: eXtended Merkle
  Signature Scheme*, IETF RFC 8391 (May 2018), Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.HashSig

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. RFC 8391 Section 4.1 `XMSSHashSpec`, `randHash`, `ltree`, and Merkle tree -/

/-- Hash-function interface for RFC 8391 Section 4 XMSS, extending `WOTSHashSpec` with the
two-block tree hash `H(KEY, M)` (`2n → n` bytes) and randomized message hash `H_msg(KEY, M)`
(`3n`-byte `KEY`, arbitrary `M → n` bytes). -/
structure XMSSHashSpec extends WOTSHashSpec where
  /-- Keyed two-block tree compression function `H(KEY, M)` (RFC 8391 Section 4.1.2). -/
  h : List Byte → List Byte → List Byte
  /-- `H` outputs `n` bytes on `n`-byte keys and `2n`-byte inputs. -/
  h_length : ∀ key msg, key.length = n → msg.length = 2 * n → (h key msg).length = n
  /-- Randomized message hash `H_msg(KEY, M)` (RFC 8391 Section 4.1.2). -/
  hMsg : List Byte → List Byte → List Byte
  /-- `H_msg` outputs `n` bytes on `3n`-byte keys and arbitrary messages. -/
  hMsg_length : ∀ key msg, key.length = 3 * n → (hMsg key msg).length = n

/-- RFC 8391 Section 4.1.1 XMSS parameter set: underlying `WOTSParams` and tree height `h`
(`2 ^ h < 2 ^ 32` so every leaf index fits in the 32-bit `ADRS` word). -/
structure XMSSParams where
  /-- Underlying WOTS+ parameter set. -/
  wots : WOTSParams
  /-- Merkle tree height `h` (`2 ^ h` leaves). -/
  h : ℕ
  /-- Leaf count fits in 32 bits (`OTS address` and `L-tree address`). -/
  h_lt : 2 ^ h < 2 ^ 32

namespace XMSSParams

/-- Standard RFC 8391 Section 5.3 Table 2 `XMSS-SHA2_10_256` (`n = 32, w = 16, h = 10`; OID in
Section 8 Table 7). -/
@[expose] def sha256H10 : XMSSParams :=
  ⟨WOTSParams.sha256W16, 10, by decide⟩

/-- Standard RFC 8391 Section 5.3 Table 2 `XMSS-SHA2_16_256` (`n = 32, w = 16, h = 16`; OID in
Section 8 Table 7). -/
@[expose] def sha256H16 : XMSSParams :=
  ⟨WOTSParams.sha256W16, 16, by decide⟩

end XMSSParams

private example :
    2 ^ XMSSParams.sha256H10.h = 1024 ∧ 2 ^ XMSSParams.sha256H16.h = 65536 := by
  decide

/-- RFC 8391 Algorithm 7 keyed and bitmasked two-block hash `RAND_HASH(LEFT, RIGHT, SEED, ADRS)`. -/
@[expose] def randHash (spec : XMSSHashSpec) (left right seed : List Byte) (adrs : ADRS) :
    List Byte :=
  let key := spec.prf seed (encodeADRS (adrs.setKeyAndMask 0))
  let bm0 := spec.prf seed (encodeADRS (adrs.setKeyAndMask 1))
  let bm1 := spec.prf seed (encodeADRS (adrs.setKeyAndMask 2))
  spec.h key (xorBytes left bm0 ++ xorBytes right bm1)

/-- `randHash` always outputs `spec.n` bytes when `left`, `right`, and `seed` have length
`spec.n`. -/
theorem randHash_length (spec : XMSSHashSpec) {left right seed : List Byte}
    (hl : left.length = spec.n) (hr : right.length = spec.n) (hs : seed.length = spec.n)
    (adrs : ADRS) : (randHash spec left right seed adrs).length = spec.n := by
  unfold randHash
  have hk := spec.prf_length seed _ hs (encodeADRS_length (adrs.setKeyAndMask 0))
  have hb0 := spec.prf_length seed _ hs (encodeADRS_length (adrs.setKeyAndMask 1))
  have hb1 := spec.prf_length seed _ hs (encodeADRS_length (adrs.setKeyAndMask 2))
  refine spec.h_length _ _ hk ?_
  simp only [List.length_append, xorBytes, List.length_zipWith, hl, hr, hb0, hb1, min_self]
  omega

/-- Canonical 32-byte framed encoding of RFC 8391 `ADRS` via `encodeADRS_injective`. -/
abbrev encADRS : ADRS ↪ List Bool :=
  (Function.Embedding.mk encodeADRS encodeADRS_injective).trans encByteString

/-- Candidate collision witness for XMSS collision resistance (`CR`): either an `H_msg` collision
(`isMsgHash = true`, with `3n`-byte keys `firstA, secondA`, `(firstA, firstB) ≠ (secondA, secondB)`,
and equal `spec.hMsg`), or a `randHash` collision at address `adrs` (`isMsgHash = false`, with
`(firstA, firstB) ≠ (secondA, secondB)` of `n`-byte blocks and equal `randHash`). -/
structure XMSSCollision where
  /-- `true` for an `H_msg` collision, `false` for a `randHash` (`ltree`/Merkle) collision. -/
  isMsgHash : Bool
  /-- RFC 8391 `ADRS` at which a `randHash` collision occurs. -/
  adrs : ADRS
  /-- First left/key input. -/
  firstA : List Byte
  /-- First right/message input. -/
  firstB : List Byte
  /-- Second left/key input. -/
  secondA : List Byte
  /-- Second right/message input. -/
  secondB : List Byte
  deriving DecidableEq

/-- Framed encoding of `XMSSCollision`. -/
enc_structure encXMSSCollision : XMSSCollision where
  isMsgHash : encBool,
  adrs : encADRS,
  firstA : encByteString,
  firstB : encByteString,
  secondA : encByteString,
  secondB : encByteString

/-- Verification predicate for an `XMSSCollision` witness under `(spec, seed)`. -/
@[expose] def XMSSCollision.wins (spec : XMSSHashSpec) (seed : List Byte) (c : XMSSCollision) :
    Bool :=
  if c.isMsgHash then
    decide ((c.firstA, c.firstB) ≠ (c.secondA, c.secondB) ∧
      c.firstA.length = 3 * spec.n ∧ c.secondA.length = 3 * spec.n ∧
      spec.hMsg c.firstA c.firstB = spec.hMsg c.secondA c.secondB)
  else
    decide ((c.firstA, c.firstB) ≠ (c.secondA, c.secondB) ∧
      c.firstA.length = spec.n ∧ c.firstB.length = spec.n ∧
      c.secondA.length = spec.n ∧ c.secondB.length = spec.n ∧
      randHash spec c.firstA c.firstB seed c.adrs =
        randHash spec c.secondA c.secondB seed c.adrs)

/-- One horizontal compression pass of RFC 8391 Algorithm 8 (`ltree`), hashing consecutive pairs
with `ADRS` at `(height, idx)` and lifting a trailing odd node unchanged. -/
@[expose] def ltreePairRow (spec : XMSSHashSpec) (seed : List Byte) (adrs : ADRS)
    (height idx : ℕ) : List (List Byte) → List (List Byte)
  | [] => []
  | [x] => [x]
  | x :: y :: rest =>
      let a := (adrs.setTreeHeight (Fin.ofNat (2 ^ 32) height)).setTreeIndex
        (Fin.ofNat (2 ^ 32) idx)
      randHash spec x y seed a :: ltreePairRow spec seed adrs height (idx + 1) rest

private theorem ltreePairRow_length (spec : XMSSHashSpec) (seed : List Byte) (adrs : ADRS)
    (height idx : ℕ) (xs : List (List Byte)) :
    (ltreePairRow spec seed adrs height idx xs).length = (xs.length + 1) / 2 := by
  match xs with
  | [] => rfl
  | [_] => simp [ltreePairRow]
  | _ :: _ :: rest =>
    simp only [ltreePairRow, List.length_cons, ltreePairRow_length spec seed adrs height (idx + 1)
      rest]
    omega

private theorem ltreePairRow_mem_length (spec : XMSSHashSpec) {seed : List Byte}
    (hs : seed.length = spec.n) (adrs : ADRS) (height idx : ℕ) {xs : List (List Byte)}
    (hxs : ∀ x ∈ xs, x.length = spec.n) :
    ∀ y ∈ ltreePairRow spec seed adrs height idx xs, y.length = spec.n := by
  match xs with
  | [] => intro y hy; simp [ltreePairRow] at hy
  | [x] =>
    intro y hy
    simp only [ltreePairRow, List.mem_singleton] at hy
    exact hy ▸ hxs x (List.mem_singleton_self x)
  | x :: y :: rest =>
    intro z hz
    simp only [ltreePairRow, List.mem_cons] at hz
    rcases hz with rfl | hrest
    · exact randHash_length spec (hxs x (by simp)) (hxs y (by simp)) hs _
    · exact ltreePairRow_mem_length spec hs adrs height (idx + 1)
        (fun w hw => hxs w (by simp [hw])) z hrest

/-- Iterated L-tree compression loop (RFC 8391 Algorithm 8). -/
@[expose] def ltreeLoop (spec : XMSSHashSpec) (seed : List Byte) (adrs : ADRS) :
    ℕ → ℕ → List (List Byte) → List Byte
  | _, 0, nodes => nodes.headD []
  | height, fuel + 1, nodes =>
      if nodes.length ≤ 1 then nodes.headD []
      else ltreeLoop spec seed adrs (height + 1) fuel (ltreePairRow spec seed adrs height 0 nodes)

/-- RFC 8391 Algorithm 8 L-tree compression of a `params.len`-block WOTS+ public key to one
`n`-byte Merkle leaf digest. -/
@[expose] def ltree (spec : XMSSHashSpec) (params : WOTSParams) (pk : Fin params.len → List Byte)
    (seed : List Byte) (adrs : ADRS) : List Byte :=
  ltreeLoop spec seed adrs 0 params.len (List.ofFn pk)

private theorem ltreeLoop_length (spec : XMSSHashSpec) {seed : List Byte}
    (hs : seed.length = spec.n) (adrs : ADRS) (height fuel : ℕ) {nodes : List (List Byte)}
    (hne : 0 < nodes.length) (hlen : ∀ x ∈ nodes, x.length = spec.n) :
    (ltreeLoop spec seed adrs height fuel nodes).length = spec.n := by
  induction fuel generalizing height nodes with
  | zero =>
    cases nodes with
    | nil => simp at hne
    | cons a _ => exact hlen a (List.mem_cons_self ..)
  | succ f ih =>
    simp only [ltreeLoop]
    split_ifs
    · cases nodes with
      | nil => simp at hne
      | cons a _ => exact hlen a (List.mem_cons_self ..)
    · refine ih (height + 1) ?_ (ltreePairRow_mem_length spec hs adrs height 0 hlen)
      rw [ltreePairRow_length]
      omega

/-- Every RFC 8391 L-tree root has exact byte length `spec.n`. -/
theorem ltree_length (spec : XMSSHashSpec) (params : WOTSParams) {pk : Fin params.len → List Byte}
    {seed : List Byte} (hpk : ∀ i, (pk i).length = spec.n) (hs : seed.length = spec.n)
    (adrs : ADRS) : (ltree spec params pk seed adrs).length = spec.n := by
  refine ltreeLoop_length spec hs adrs 0 params.len (by simp [params.len_pos]) ?_
  intro x hx
  rw [List.mem_ofFn] at hx
  obtain ⟨i, rfl⟩ := hx
  exact hpk i

private def findPairCollision (spec : XMSSHashSpec) (seed : List Byte) (adrs : ADRS)
    (height idx : ℕ) : List (List Byte) → List (List Byte) → XMSSCollision
  | x₁ :: y₁ :: r₁, x₂ :: y₂ :: r₂ =>
      let a := (adrs.setTreeHeight (Fin.ofNat (2 ^ 32) height)).setTreeIndex
        (Fin.ofNat (2 ^ 32) idx)
      if (x₁, y₁) ≠ (x₂, y₂) then ⟨false, a, x₁, y₁, x₂, y₂⟩
      else findPairCollision spec seed adrs height (idx + 1) r₁ r₂
  | _, _ => ⟨false, adrs, [], [], [], []⟩

private theorem findPairCollision_spec {spec : XMSSHashSpec} {seed : List Byte}
    {adrs : ADRS} {height idx : ℕ} {xs ys : List (List Byte)}
    (hlen : xs.length = ys.length)
    (hxs : ∀ x ∈ xs, x.length = spec.n) (hys : ∀ y ∈ ys, y.length = spec.n)
    (hne : xs ≠ ys)
    (hsame : ltreePairRow spec seed adrs height idx xs =
      ltreePairRow spec seed adrs height idx ys) :
    (findPairCollision spec seed adrs height idx xs ys).wins spec seed = true := by
  match xs, ys with
  | [], [] => exact absurd rfl hne
  | [], _ :: _ => simp at hlen
  | _ :: _, [] => simp at hlen
  | [x], [y] =>
    simp only [ltreePairRow, List.cons.injEq, and_true] at hsame
    exact absurd (congrArg (fun z => [z]) hsame) hne
  | [_], _ :: _ :: _ => simp at hlen
  | _ :: _ :: _, [_] => simp at hlen
  | x₁ :: y₁ :: r₁, x₂ :: y₂ :: r₂ =>
    simp only [ltreePairRow, List.cons.injEq] at hsame
    simp only [findPairCollision]
    by_cases hp : (x₁, y₁) ≠ (x₂, y₂)
    · simp only [ne_eq, hp, not_false_eq_true, ↓reduceIte, XMSSCollision.wins, Bool.false_eq_true,
        decide_eq_true_eq]
      exact ⟨trivial, hxs x₁ (by simp), hxs y₁ (by simp), hys x₂ (by simp), hys y₂ (by simp),
        hsame.1⟩
    · simp only [hp, ↓reduceIte]
      push Not at hp
      obtain ⟨hx, hy⟩ := Prod.mk.inj hp
      subst hx; subst hy
      have hrne : r₁ ≠ r₂ := fun hr => hne (by rw [hr])
      have hrlen : r₁.length = r₂.length := by simp at hlen; omega
      exact findPairCollision_spec hrlen
        (fun w hw => hxs w (by simp [hw])) (fun w hw => hys w (by simp [hw])) hrne hsame.2

private def findLTreeLoopCollision (spec : XMSSHashSpec) (seed : List Byte) (adrs : ADRS) :
    ℕ → ℕ → List (List Byte) → List (List Byte) → XMSSCollision
  | _, 0, _, _ => ⟨false, adrs, [], [], [], []⟩
  | height, fuel + 1, xs, ys =>
      let nx := ltreePairRow spec seed adrs height 0 xs
      let ny := ltreePairRow spec seed adrs height 0 ys
      if nx = ny then findPairCollision spec seed adrs height 0 xs ys
      else findLTreeLoopCollision spec seed adrs (height + 1) fuel nx ny

private theorem findLTreeLoopCollision_spec {spec : XMSSHashSpec} {seed : List Byte}
    (hs : seed.length = spec.n) {adrs : ADRS} {height fuel : ℕ} {xs ys : List (List Byte)}
    (hpos : 0 < xs.length) (hlen : xs.length = ys.length) (hfuel : xs.length ≤ fuel + 1)
    (hxs : ∀ x ∈ xs, x.length = spec.n) (hys : ∀ y ∈ ys, y.length = spec.n)
    (hne : xs ≠ ys)
    (hsame : ltreeLoop spec seed adrs height fuel xs = ltreeLoop spec seed adrs height fuel ys) :
    (findLTreeLoopCollision spec seed adrs height fuel xs ys).wins spec seed = true := by
  have hsing : ∀ {height f} {xs ys : List (List Byte)},
      0 < xs.length → xs.length = ys.length → xs.length ≤ 1 → xs ≠ ys →
      ltreeLoop spec seed adrs height f xs = ltreeLoop spec seed adrs height f ys → False := by
    intro height f xs ys hpos hlen hle1 hne hsame
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (by omega : xs.length = 1)
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp (by omega : ys.length = 1)
    cases f <;> simp only [ltreeLoop, List.length_singleton, le_refl, ↓reduceIte,
      List.headD_cons] at hsame <;> exact hne (congrArg (fun z => [z]) hsame)
  induction fuel generalizing height xs ys with
  | zero => exact (hsing hpos hlen (by omega) hne hsame).elim
  | succ f ih =>
    by_cases hle1 : xs.length ≤ 1
    · exact (hsing hpos hlen hle1 hne hsame).elim
    · have hyle1 : ¬ ys.length ≤ 1 := by omega
      simp only [ltreeLoop, hle1, hyle1, ↓reduceIte] at hsame
      simp only [findLTreeLoopCollision]
      by_cases hnx : ltreePairRow spec seed adrs height 0 xs =
          ltreePairRow spec seed adrs height 0 ys
      · simp only [hnx, ↓reduceIte]
        exact findPairCollision_spec hlen hxs hys hne hnx
      · simp only [hnx, ↓reduceIte]
        refine ih ?_ ?_ ?_ (ltreePairRow_mem_length spec hs adrs height 0 hxs)
          (ltreePairRow_mem_length spec hs adrs height 0 hys) hnx hsame
        · rw [ltreePairRow_length]; omega
        · rw [ltreePairRow_length, ltreePairRow_length, hlen]
        · rw [ltreePairRow_length]; omega

private def extractLTreeCollision (spec : XMSSHashSpec) (params : WOTSParams)
    (pk₁ pk₂ : Fin params.len → List Byte) (seed : List Byte) (adrs : ADRS) : XMSSCollision :=
  findLTreeLoopCollision spec seed adrs 0 params.len (List.ofFn pk₁) (List.ofFn pk₂)

private theorem extractLTreeCollision_spec {spec : XMSSHashSpec} {params : WOTSParams}
    {pk₁ pk₂ : Fin params.len → List Byte} {seed : List Byte}
    (hpk₁ : ∀ i, (pk₁ i).length = spec.n) (hpk₂ : ∀ i, (pk₂ i).length = spec.n)
    (hs : seed.length = spec.n) {adrs : ADRS} (hne : pk₁ ≠ pk₂)
    (hsame : ltree spec params pk₁ seed adrs = ltree spec params pk₂ seed adrs) :
    (extractLTreeCollision spec params pk₁ pk₂ seed adrs).wins spec seed = true :=
  findLTreeLoopCollision_spec hs (by simp [params.len_pos])
    (by simp) (by simp)
    (fun x hx => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact hpk₁ i)
    (fun y hy => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy; exact hpk₂ i)
    (fun h => hne (List.ofFn_injective h)) hsame

/-- Construct the RFC 8391 hash-tree `ADRS` at `(treeHeight, treeIndex)` (`type = 2`, word 4 =
`0`). -/
@[expose] def xmssTreeADRS (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64)) (height idx : ℕ) : ADRS :=
  ADRS.hashTree layer tree (Fin.ofNat (2 ^ 32) height) (Fin.ofNat (2 ^ 32) idx) 0

/-- Bottom-up `ADRS`-tweaked XMSS Merkle tree node at height `level` (`0` = L-tree leaves, `h` =
root) and horizontal index `pos < 2 ^ (h - level)` (RFC 8391 Section 4.1.6). -/
@[expose] def xmssNode (spec : XMSSHashSpec) (params : XMSSParams) (seed : List Byte)
    (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64)) (leaves : Fin (2 ^ params.h) → List Byte) :
    (level : ℕ) → (pos : ℕ) → level ≤ params.h → pos < 2 ^ (params.h - level) → List Byte :=
  merkleNode params.h
    (fun l p _ _ a b => randHash spec a b seed (xmssTreeADRS layer tree l p)) leaves

/-- Every XMSS Merkle node has exact byte length `spec.n`. -/
theorem xmssNode_length (spec : XMSSHashSpec) (params : XMSSParams) {seed : List Byte}
    (hs : seed.length = spec.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    {leaves : Fin (2 ^ params.h) → List Byte} (hlv : ∀ u, (leaves u).length = spec.n)
    (level pos : ℕ) (hle : level ≤ params.h) (hpos : pos < 2 ^ (params.h - level)) :
    (xmssNode spec params seed layer tree leaves level pos hle hpos).length = spec.n :=
  merkleNode_inv (P := fun x : List Byte => x.length = spec.n) params.h _ leaves level pos hle hpos
    hlv (fun _ _ _ _ _ _ ha hb => randHash_length spec ha hb hs _)

/-- RFC 8391 Section 4.1.6 XMSS Merkle root. -/
@[expose] def xmssTreeRoot (spec : XMSSHashSpec) (params : XMSSParams) (seed : List Byte)
    (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64)) (leaves : Fin (2 ^ params.h) → List Byte) :
    List Byte :=
  merkleTreeRoot params.h
    (fun l p _ _ a b => randHash spec a b seed (xmssTreeADRS layer tree l p)) leaves

/-- RFC 8391 Section 4.1.9 XMSS authentication path for leaf `idx`. -/
@[expose] def xmssAuthPath (spec : XMSSHashSpec) (params : XMSSParams) (seed : List Byte)
    (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64)) (leaves : Fin (2 ^ params.h) → List Byte)
    (idx : Fin (2 ^ params.h)) : Fin params.h → List Byte :=
  merkleAuthPath params.h
    (fun l p _ _ a b => randHash spec a b seed (xmssTreeADRS layer tree l p)) leaves idx

/-- Climb `k` levels up an XMSS Merkle authentication path starting from leaf digest `leaf`. -/
@[expose] def xmssClimb (spec : XMSSHashSpec) (params : XMSSParams) (seed : List Byte)
    (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64)) (idx : Fin (2 ^ params.h))
    (leaf : List Byte) (path : Fin params.h → List Byte) :
    (k : ℕ) → k ≤ params.h → List Byte :=
  merkleClimb params.h
    (fun l p _ _ a b => randHash spec a b seed (xmssTreeADRS layer tree l p)) idx leaf path

/-- Reconstruct the XMSS root from leaf index `idx`, L-tree leaf digest `leaf`, and authentication
path `path` (RFC 8391 Algorithm 13). -/
@[expose] def xmssRootFromLeaf (spec : XMSSHashSpec) (params : XMSSParams) (seed : List Byte)
    (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64)) (idx : Fin (2 ^ params.h))
    (leaf : List Byte) (path : Fin params.h → List Byte) : List Byte :=
  xmssClimb spec params seed layer tree idx leaf path params.h (le_refl _)

/-- **XMSS Merkle authentication path completeness**: climbing from any honest L-tree leaf
`leaves idx` along `xmssAuthPath` recovers `xmssTreeRoot`. -/
theorem xmssRootFromLeaf_authPath (spec : XMSSHashSpec) (params : XMSSParams) (seed : List Byte)
    (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64)) (leaves : Fin (2 ^ params.h) → List Byte)
    (idx : Fin (2 ^ params.h)) :
    xmssRootFromLeaf spec params seed layer tree idx (leaves idx)
      (xmssAuthPath spec params seed layer tree leaves idx) =
      xmssTreeRoot spec params seed layer tree leaves := by
  unfold xmssRootFromLeaf xmssClimb xmssAuthPath xmssTreeRoot
  exact merkleClimb_authPath_root params.h _ leaves idx

/-- Deterministic combined L-tree + Merkle collision extractor for XMSS: given a candidate WOTS+
public key `wotsPK ≠ honestPK` and authentication path reconstructing `xmssTreeRoot`, returns a
valid `randHash` collision witness (either inside `ltree` or along the Merkle climb). -/
def extractXMSSNodeCollision (spec : XMSSHashSpec) (params : XMSSParams) (seed : List Byte)
    (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (honestPKs : Fin (2 ^ params.h) → Fin params.wots.len → List Byte)
    (idx : Fin (2 ^ params.h)) (candPK : Fin params.wots.len → List Byte)
    (path : Fin params.h → List Byte) : XMSSCollision :=
  let ltADRS := ADRS.ltree layer tree ⟨idx.val, lt_trans idx.isLt params.h_lt⟩ 0 0 0
  let leaves : Fin (2 ^ params.h) → List Byte := fun u =>
    ltree spec params.wots (honestPKs u) seed
      (ADRS.ltree layer tree ⟨u.val, lt_trans u.isLt params.h_lt⟩ 0 0 0)
  let candLeaf := ltree spec params.wots candPK seed ltADRS
  if candLeaf = leaves idx then
    extractLTreeCollision spec params.wots candPK (honestPKs idx) seed ltADRS
  else
    match findMerkleClimbCollision params.h
        (fun l p _ _ a b => randHash spec a b seed (xmssTreeADRS layer tree l p))
        leaves idx candLeaf path params.h (le_refl _) with
    | none => ⟨false, xmssTreeADRS layer tree 0 0, [], [], [], []⟩
    | some w =>
        ⟨false, xmssTreeADRS layer tree w.level.val (idx.val / 2 ^ (w.level.val + 1)),
          w.candLeft, w.candRight, w.honLeft, w.honRight⟩

/-- **XMSS L-tree + Merkle binding**: any distinct WOTS+ public key `candPK ≠ honestPKs idx` whose
L-tree leaf and authentication path reconstruct `xmssTreeRoot` yields a valid `randHash`
collision. -/
theorem extractXMSSNodeCollision_spec {spec : XMSSHashSpec} {params : XMSSParams}
    {seed : List Byte} (hs : seed.length = spec.n)
    {layer : Fin (2 ^ 32)} {tree : Fin (2 ^ 64)}
    {honestPKs : Fin (2 ^ params.h) → Fin params.wots.len → List Byte}
    (hhon : ∀ u i, (honestPKs u i).length = spec.n)
    {idx : Fin (2 ^ params.h)} {candPK : Fin params.wots.len → List Byte}
    (hcand : ∀ i, (candPK i).length = spec.n)
    {path : Fin params.h → List Byte} (hpath : ∀ l, (path l).length = spec.n)
    (hne : candPK ≠ honestPKs idx)
    (hroot :
      let ltADRS := ADRS.ltree layer tree ⟨idx.val, lt_trans idx.isLt params.h_lt⟩ 0 0 0
      let leaves : Fin (2 ^ params.h) → List Byte := fun u =>
        ltree spec params.wots (honestPKs u) seed
          (ADRS.ltree layer tree ⟨u.val, lt_trans u.isLt params.h_lt⟩ 0 0 0)
      xmssRootFromLeaf spec params seed layer tree idx
        (ltree spec params.wots candPK seed ltADRS) path =
        xmssTreeRoot spec params seed layer tree leaves) :
    (extractXMSSNodeCollision spec params seed layer tree honestPKs idx candPK path).wins spec
        seed = true := by
  unfold extractXMSSNodeCollision
  dsimp only
  split_ifs with hleaf
  · exact extractLTreeCollision_spec hcand (hhon idx) hs hne hleaf
  · have hsame := hroot.trans
      (merkleNode_congr_pos params.h _ _ params.h (Nat.div_eq_of_lt idx.isLt).symm _ _
        (div_two_pow_lt idx.isLt))
    obtain ⟨w, hw, _, hnePair, hcol, hinv⟩ := findMerkleClimbCollision_spec params.h _ _ idx _ path
      params.h (le_refl _) hleaf hsame
    have ⟨hcl, hcr, hhl, hhr⟩ := hinv (P := fun x : List Byte => x.length = spec.n)
      (fun u => ltree_length spec params.wots (hhon u) hs _)
      (ltree_length spec params.wots hcand hs _) (fun l _ => hpath l)
      (fun _ _ _ _ _ _ ha hb => randHash_length spec ha hb hs _)
    rw [hw]
    simp only [XMSSCollision.wins, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
    exact ⟨hnePair, hcl, hcr, hhl, hhr, hcol⟩

/-! ### 2. Stateful XMSS signer, seed derivation, completeness, and `XMSS^MT` -/

/-- RFC 8391 Section 4.1.7 XMSS public key `(root, SEED)`. -/
@[ext]
structure XMSSPublicKey where
  /-- `n`-byte Merkle root. -/
  root : List Byte
  /-- `n`-byte public seed `SEED`. -/
  seed : List Byte
  deriving DecidableEq

/-- RFC 8391 Section 4.2.3 reduced XMSS signature `(wotsSig, authPath)` (reused by both
single-tree `XMSS` and multi-tree `XMSS^MT`). -/
structure ReducedXMSSSig (params : XMSSParams) where
  /-- WOTS+ signature (`len` blocks of `n` bytes). -/
  wotsSig : Fin params.wots.len → List Byte
  /-- Authentication path (`h` blocks of `n` bytes). -/
  authPath : Fin params.h → List Byte

/-- RFC 8391 Section 4.1.8 XMSS signature `(idx, r, sig_ots, auth)`. -/
structure XMSSSignature (params : XMSSParams) where
  /-- Leaf index `idx < 2 ^ h`. -/
  idx : ℕ
  /-- `n`-byte per-message randomizer `r`. -/
  r : List Byte
  /-- Reduced tree signature `(wotsSig, authPath)`. -/
  treeSig : ReducedXMSSSig params

/-- Explicit stateful XMSS secret key tracking leaf counter `idx`, `SK_PRF`, `SEED`, and the
`2 ^ h` per-leaf WOTS+ secret keys. -/
structure XMSSSecretKey (params : XMSSParams) where
  /-- Next unused leaf index `idx` (`0 ≤ idx ≤ 2 ^ h`). -/
  idx : ℕ
  /-- `n`-byte PRF key `SK_PRF` used to derive message randomizers `r`. -/
  skPRF : FixedBytes params.wots.n
  /-- `n`-byte public seed `SEED`. -/
  seed : FixedBytes params.wots.n
  /-- Per-leaf WOTS+ secret keys (`2 ^ h` keys of `len` `n`-byte blocks each). -/
  leafSKs : Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n

/-- RFC 8391 Section 4.1.7 `PRF`-based derivation of all `2 ^ h` leaf WOTS+ secret keys from a
single master `n`-byte `SK_SEED` using pairwise distinct `ADRS.ots` addresses. -/
@[expose] def deriveLeafSKsFromSeed (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (skSeed : FixedBytes params.wots.n) :
    Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n := fun u i =>
  let a := ADRS.ots layer tree ⟨u.val, lt_trans u.isLt params.h_lt⟩
    ⟨i.val, lt_trans i.isLt params.wots.len_lt⟩ 0 0
  FixedBytes.ofListExact (spec.prf skSeed.toList (encodeADRS a))
    ((spec.prf_length _ _ (by rw [FixedBytes.length_toList, hspec]) (encodeADRS_length _)).trans
      hspec)

/-- Honest vector of WOTS+ public keys `pk_0, …, pk_{2^h - 1}` for an XMSS tree. -/
@[expose] def xmssHonestWotsPKs (spec : XMSSHashSpec) (params : XMSSParams)
    (seed : List Byte) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (leafSKs : Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n) :
    Fin (2 ^ params.h) → Fin params.wots.len → List Byte := fun u =>
  wotsGenPK spec.toWOTSHashSpec params.wots (toByteListVec (leafSKs u)) seed
    (ADRS.ots layer tree ⟨u.val, lt_trans u.isLt params.h_lt⟩ 0 0 0)

/-- Honest vector of L-tree leaf digests for an XMSS tree. -/
@[expose] def xmssHonestLeaves (spec : XMSSHashSpec) (params : XMSSParams)
    (seed : List Byte) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (wotsPKs : Fin (2 ^ params.h) → Fin params.wots.len → List Byte) :
    Fin (2 ^ params.h) → List Byte := fun u =>
  ltree spec params.wots (wotsPKs u) seed
    (ADRS.ltree layer tree ⟨u.val, lt_trans u.isLt params.h_lt⟩ 0 0 0)

/-- Derive the RFC 8391 XMSS public key `(root, SEED)` at `(layer, tree)`. -/
@[expose] def xmssGenPK (spec : XMSSHashSpec) (params : XMSSParams) (layer : Fin (2 ^ 32))
    (tree : Fin (2 ^ 64)) (seed : List Byte)
    (leafSKs : Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n) :
    XMSSPublicKey :=
  let wotsPKs := xmssHonestWotsPKs spec params seed layer tree leafSKs
  let leaves := xmssHonestLeaves spec params seed layer tree wotsPKs
  ⟨xmssTreeRoot spec params seed layer tree leaves, seed⟩

/-- RFC 8391 Algorithm 12 randomized message digest `H_msg(r || root || toByte(idx, n), M)`. -/
@[expose] def xmssMessageDigest (spec : XMSSHashSpec) (params : XMSSParams)
    (r root : List Byte) (idx : ℕ) (msg : List Byte) : List Byte :=
  spec.hMsg (r ++ root ++ (natToFixedBytesBE params.wots.n idx).toList) msg

/-- `xmssMessageDigest` produces `spec.n` bytes whenever `r` and `root` have length `spec.n`
(and `spec.n = params.wots.n`). -/
theorem xmssMessageDigest_length (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) {r root : List Byte}
    (hr : r.length = params.wots.n) (hroot : root.length = params.wots.n)
    (idx : ℕ) (msg : List Byte) :
    (xmssMessageDigest spec params r root idx msg).length = spec.n := by
  refine spec.hMsg_length _ _ ?_
  simp only [List.length_append, hr, hroot, FixedBytes.length_toList]
  omega

/-- RFC 8391 Algorithm 11 internal `treeSig`: signs an `n`-byte digest `digest` at leaf `idx`. -/
@[expose] def xmssTreeSig (spec : XMSSHashSpec) (params : XMSSParams)
    (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64)) (seed : List Byte)
    (leafSKs : Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n)
    (idx : Fin (2 ^ params.h)) (digest : List Byte) (hd : digest.length = params.wots.n) :
    ReducedXMSSSig params :=
  let otsADRS := ADRS.ots layer tree ⟨idx.val, lt_trans idx.isLt params.h_lt⟩ 0 0 0
  let wotsSig := wotsSign spec.toWOTSHashSpec params.wots (toByteListVec (leafSKs idx))
    digest hd seed otsADRS
  let leaves := xmssHonestLeaves spec params seed layer tree
    (xmssHonestWotsPKs spec params seed layer tree leafSKs)
  ⟨wotsSig, xmssAuthPath spec params seed layer tree leaves idx⟩

/-- RFC 8391 Algorithm 13 `XMSS_rootFromSig`: reconstructs the tree root from leaf `idx`, `n`-byte
digest `digest`, reduced tree signature `tsig`, and `SEED`. -/
@[expose] def xmssRootFromSig (spec : XMSSHashSpec) (params : XMSSParams)
    (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64)) (idx : Fin (2 ^ params.h))
    (digest : List Byte) (hd : digest.length = params.wots.n) (tsig : ReducedXMSSSig params)
    (seed : List Byte) : List Byte :=
  let otsADRS := ADRS.ots layer tree ⟨idx.val, lt_trans idx.isLt params.h_lt⟩ 0 0 0
  let ltADRS := ADRS.ltree layer tree ⟨idx.val, lt_trans idx.isLt params.h_lt⟩ 0 0 0
  let pkOTS := wotsPKFromSig spec.toWOTSHashSpec params.wots tsig.wotsSig digest hd seed otsADRS
  let leaf := ltree spec params.wots pkOTS seed ltADRS
  xmssRootFromLeaf spec params seed layer tree idx leaf tsig.authPath

/-- **Reduced XMSS tree-signature completeness**: `xmssRootFromSig` on `xmssTreeSig` recovers the
honest XMSS Merkle root. -/
theorem xmssRootFromSig_xmssTreeSig (spec : XMSSHashSpec) (params : XMSSParams)
    (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64)) (seed : List Byte)
    (leafSKs : Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n)
    (idx : Fin (2 ^ params.h)) {digest : List Byte} (hd : digest.length = params.wots.n) :
    xmssRootFromSig spec params layer tree idx digest hd
        (xmssTreeSig spec params layer tree seed leafSKs idx digest hd) seed =
      (xmssGenPK spec params layer tree seed leafSKs).root := by
  simp only [xmssRootFromSig, xmssTreeSig, xmssGenPK, wotsPKFromSig_wotsSign]
  exact xmssRootFromLeaf_authPath spec params seed layer tree
    (xmssHonestLeaves spec params seed layer tree
      (xmssHonestWotsPKs spec params seed layer tree leafSKs)) idx

/-- Digest-equality congruence for `xmssRootFromSig`. -/
theorem xmssRootFromSig_congr_digest (spec : XMSSHashSpec) {params : XMSSParams}
    (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64)) (idx : Fin (2 ^ params.h))
    {d₁ d₂ : List Byte} (h₁ : d₁.length = params.wots.n) (h₂ : d₂.length = params.wots.n)
    (heq : d₁ = d₂) (tsig : ReducedXMSSSig params) (seed : List Byte) :
    xmssRootFromSig spec params layer tree idx d₁ h₁ tsig seed =
      xmssRootFromSig spec params layer tree idx d₂ h₂ tsig seed := by
  subst heq; rfl

/-- Every honest XMSS Merkle public key root has exact byte length `params.wots.n`. -/
theorem xmssGenPK_root_length (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    {seed : List Byte} (hseed : seed.length = params.wots.n)
    (leafSKs : Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n) :
    (xmssGenPK spec params layer tree seed leafSKs).root.length = params.wots.n := by
  have hs : seed.length = spec.n := hseed.trans hspec.symm
  have hlv : ∀ u, (xmssHonestLeaves spec params seed layer tree
      (xmssHonestWotsPKs spec params seed layer tree leafSKs) u).length = spec.n := fun u =>
    ltree_length spec params.wots (fun i =>
      chain_length spec.toWOTSHashSpec (by rw [toByteListVec, FixedBytes.length_toList, hspec])
        hs _ _ _ _) hs _
  exact (xmssNode_length spec params hs layer tree hlv ..).trans hspec

private theorem xmssTreeSig_wotsSig_length (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    {seed : List Byte} (hseed : seed.length = params.wots.n)
    (leafSKs : Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n)
    (idx : Fin (2 ^ params.h)) {digest : List Byte} (hd : digest.length = params.wots.n)
    (i : Fin params.wots.len) :
    ((xmssTreeSig spec params layer tree seed leafSKs idx digest hd).wotsSig i).length =
      params.wots.n :=
  (chain_length spec.toWOTSHashSpec (by rw [toByteListVec, FixedBytes.length_toList, hspec])
    (hseed.trans hspec.symm) _ _ _ _).trans hspec

private theorem xmssTreeSig_authPath_length (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    {seed : List Byte} (hseed : seed.length = params.wots.n)
    (leafSKs : Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n)
    (idx : Fin (2 ^ params.h)) {digest : List Byte} (hd : digest.length = params.wots.n)
    (l : Fin params.h) :
    ((xmssTreeSig spec params layer tree seed leafSKs idx digest hd).authPath l).length =
      params.wots.n := by
  have hs : seed.length = spec.n := hseed.trans hspec.symm
  have hlv : ∀ u, (xmssHonestLeaves spec params seed layer tree
      (xmssHonestWotsPKs spec params seed layer tree leafSKs) u).length = spec.n := fun u =>
    ltree_length spec params.wots (fun i =>
      chain_length spec.toWOTSHashSpec (by rw [toByteListVec, FixedBytes.length_toList, hspec])
        hs _ _ _ _) hs _
  exact (xmssNode_length spec params hs layer tree hlv ..).trans hspec

/-- RFC 8391 Algorithm 12 stateful XMSS signing: returns `none` when `sk.idx ≥ 2 ^ h` (key
exhaustion), otherwise derives `r = PRF(SK_PRF, toByte(idx, 32))`, hashes `M'`, signs leaf `idx`,
and advances `idx ↦ idx + 1`. -/
@[expose] def xmssSign (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (sk : XMSSSecretKey params) (msg : List Byte) :
    Option (XMSSSignature params × XMSSSecretKey params) :=
  if hq : sk.idx < 2 ^ params.h then
    let idxFin : Fin (2 ^ params.h) := ⟨sk.idx, hq⟩
    let root := (xmssGenPK spec params layer tree sk.seed.toList sk.leafSKs).root
    let r := spec.prf sk.skPRF.toList (natToFixedBytesBE 32 sk.idx).toList
    have hrootLen : root.length = params.wots.n :=
      xmssGenPK_root_length spec params hspec layer tree (FixedBytes.length_toList _) sk.leafSKs
    have hrLen : r.length = params.wots.n :=
      (spec.prf_length _ _ (by rw [FixedBytes.length_toList, hspec])
        (FixedBytes.length_toList _)).trans hspec
    let digest := xmssMessageDigest spec params r root sk.idx msg
    have hd : digest.length = params.wots.n :=
      (xmssMessageDigest_length spec params hspec hrLen hrootLen sk.idx msg).trans hspec
    let tsig := xmssTreeSig spec params layer tree sk.seed.toList sk.leafSKs idxFin digest hd
    some (⟨sk.idx, r, tsig⟩, { sk with idx := sk.idx + 1 })
  else
    none

/-- **XMSS exhaustion guard**: signing fails (`none`) whenever `sk.idx ≥ 2 ^ params.h`. -/
theorem xmssSign_exhausted (spec : XMSSHashSpec) {params : XMSSParams}
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (sk : XMSSSecretKey params) (msg : List Byte) (hexh : 2 ^ params.h ≤ sk.idx) :
    xmssSign spec params hspec layer tree sk msg = none := by
  have hnot : ¬ sk.idx < 2 ^ params.h := by omega
  simp only [xmssSign, hnot, ↓reduceDIte]

/-- **XMSS monotonic state update**: whenever `sk.idx < 2 ^ params.h`, signing succeeds at leaf
`idx = sk.idx` and advances `idx ↦ sk.idx + 1`. -/
theorem xmssSign_idx_succ (spec : XMSSHashSpec) {params : XMSSParams}
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (sk : XMSSSecretKey params) (msg : List Byte) (hq : sk.idx < 2 ^ params.h) :
    ∃ sig sk', xmssSign spec params hspec layer tree sk msg = some (sig, sk') ∧
      sig.idx = sk.idx ∧ sk'.idx = sk.idx + 1 := by
  unfold xmssSign
  simp only [hq, ↓reduceDIte]
  exact ⟨_, _, rfl, rfl, rfl⟩

/-- RFC 8391 Algorithm 14 XMSS signature verification. -/
@[expose] def xmssVerify (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (pk : XMSSPublicKey) (msg : List Byte) (sig : XMSSSignature params) : Bool :=
  if hq : sig.idx < 2 ^ params.h then
    if hlen : sig.r.length = params.wots.n ∧ pk.root.length = params.wots.n ∧
        pk.seed.length = params.wots.n then
      let digest := xmssMessageDigest spec params sig.r pk.root sig.idx msg
      have hd : digest.length = params.wots.n :=
        (xmssMessageDigest_length spec params hspec hlen.1 hlen.2.1 sig.idx msg).trans hspec
      decide ((∀ i, (sig.treeSig.wotsSig i).length = params.wots.n) ∧
        (∀ l, (sig.treeSig.authPath l).length = params.wots.n) ∧
        xmssRootFromSig spec params layer tree ⟨sig.idx, hq⟩ digest hd sig.treeSig pk.seed =
          pk.root)
    else false
  else false

private theorem xmssVerify_xmssTreeSig_eq_true (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (seed : FixedBytes params.wots.n)
    (leafSKs : Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n)
    (idx : Fin (2 ^ params.h)) {r : List Byte} (hr : r.length = params.wots.n)
    (msg : List Byte)
    (hd : (xmssMessageDigest spec params r
      (xmssGenPK spec params layer tree seed.toList leafSKs).root idx.val msg).length =
      params.wots.n) :
    xmssVerify spec params hspec layer tree
      (xmssGenPK spec params layer tree seed.toList leafSKs) msg
      ⟨idx.val, r, xmssTreeSig spec params layer tree seed.toList leafSKs idx
        (xmssMessageDigest spec params r
          (xmssGenPK spec params layer tree seed.toList leafSKs).root idx.val msg) hd⟩ = true := by
  have hlen : r.length = params.wots.n ∧
      (xmssGenPK spec params layer tree seed.toList leafSKs).root.length = params.wots.n ∧
      (xmssGenPK spec params layer tree seed.toList leafSKs).seed.length = params.wots.n :=
    ⟨hr, xmssGenPK_root_length spec params hspec layer tree (FixedBytes.length_toList seed) leafSKs,
      FixedBytes.length_toList seed⟩
  simp only [xmssVerify, idx.isLt, hlen, ↓reduceDIte]
  exact decide_eq_true ⟨fun i =>
      xmssTreeSig_wotsSig_length spec params hspec layer tree (FixedBytes.length_toList _)
        leafSKs idx hd i,
    fun l => xmssTreeSig_authPath_length spec params hspec layer tree (FixedBytes.length_toList _)
      leafSKs idx hd l,
    xmssRootFromSig_xmssTreeSig spec params layer tree seed.toList leafSKs idx hd⟩

/-- **XMSS honest completeness**: for every secret key with `sk.idx < 2 ^ params.h` and arbitrary
message `msg`, `xmssSign` returns a signature accepted by `xmssVerify` under `xmssGenPK`. -/
theorem xmssVerify_xmssSign (spec : XMSSHashSpec) {params : XMSSParams}
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (sk : XMSSSecretKey params) (msg : List Byte) (hq : sk.idx < 2 ^ params.h) :
    ∃ sig sk', xmssSign spec params hspec layer tree sk msg = some (sig, sk') ∧
      sk'.idx = sk.idx + 1 ∧
      xmssVerify spec params hspec layer tree
        (xmssGenPK spec params layer tree sk.seed.toList sk.leafSKs) msg sig = true := by
  unfold xmssSign
  simp only [hq, ↓reduceDIte]
  refine ⟨_, _, rfl, rfl, xmssVerify_xmssTreeSig_eq_true spec params hspec layer tree sk.seed
    sk.leafSKs ⟨sk.idx, hq⟩
    ((spec.prf_length _ _ (by rw [FixedBytes.length_toList, hspec])
      (FixedBytes.length_toList _)).trans hspec) msg _⟩

/-- Validated RFC 8391 Section 4.2 multi-tree `XMSS^MT` parameter set (`d = extraLayers + 1`
hypertree layers of height `params.h`), enforcing non-wrapping 32-bit layer addresses, non-wrapping
64-bit per-layer tree addresses, and non-truncating `n`-byte index serialization in `H_msg`. -/
structure XMSSMTParams where
  /-- Per-tree `XMSS` parameter set (tree height `h` per layer). -/
  params : XMSSParams
  /-- Number of upper certification layers `d - 1` (`d = extraLayers + 1` total layers). -/
  extraLayers : ℕ
  /-- Every layer index `0, …, extraLayers` fits strictly inside the 32-bit `ADRS` layer word. -/
  extraLayers_lt : extraLayers < 2 ^ 32
  /-- Per-layer tree addresses fit in 64 bits without modular wraparound. -/
  tree_bits_le : extraLayers * params.h ≤ 64
  /-- Total hypertree index width fits in the `n`-byte `H_msg` index prefix `toByte(idx_sig, n)`. -/
  total_bits_le : (extraLayers + 1) * params.h ≤ 8 * params.wots.n

namespace XMSSMTParams

/-- Total hypertree leaf capacity `2 ^ ((extraLayers + 1) * params.h)`. -/
@[expose] def maxSignatures (mt : XMSSMTParams) : ℕ :=
  2 ^ ((mt.extraLayers + 1) * mt.params.h)

/-- Standard RFC 8391 Section 5.4 Table 4 `XMSSMT-SHA2_20/2_256` (`n = 32, w = 16, h_total = 20,
d = 2`, per-tree `h = 10, extraLayers = 1`; OID in Section 8 Table 8). -/
@[expose] def sha256H20D2 : XMSSMTParams :=
  ⟨XMSSParams.sha256H10, 1, by decide, by decide, by decide⟩

/-- Layer index `l : Fin (mt.extraLayers + 1)` as a non-wrapping 32-bit `ADRS` layer word. -/
@[expose] def layerFin (mt : XMSSMTParams) (l : Fin (mt.extraLayers + 1)) : Fin (2 ^ 32) :=
  ⟨l.val, Nat.lt_of_le_of_lt (Nat.le_of_lt_succ l.isLt) mt.extraLayers_lt⟩

/-- Every valid hypertree index `globalIdx < mt.maxSignatures` yields a non-wrapping 64-bit tree
address `globalIdx / 2 ^ ((l + 1) * h) < 2 ^ 64` at every layer `l`. -/
theorem treeAddr_lt (mt : XMSSMTParams) {globalIdx : ℕ} (hidx : globalIdx < mt.maxSignatures)
    (l : Fin (mt.extraLayers + 1)) :
    globalIdx / 2 ^ ((l.val + 1) * mt.params.h) < 2 ^ 64 := by
  have hl : l.val ≤ mt.extraLayers := Nat.le_of_lt_succ l.isLt
  have hsplit : (mt.extraLayers + 1) * mt.params.h =
      (l.val + 1) * mt.params.h + (mt.extraLayers - l.val) * mt.params.h := by
    rw [← Nat.add_mul]
    exact congrArg (· * mt.params.h) (by omega)
  have hmul : globalIdx <
      2 ^ ((l.val + 1) * mt.params.h) * 2 ^ ((mt.extraLayers - l.val) * mt.params.h) := by
    simpa only [maxSignatures, hsplit, Nat.pow_add] using hidx
  have hdiv : globalIdx / 2 ^ ((l.val + 1) * mt.params.h) <
      2 ^ ((mt.extraLayers - l.val) * mt.params.h) := Nat.div_lt_of_lt_mul hmul
  have hbits : (mt.extraLayers - l.val) * mt.params.h ≤ 64 :=
    (Nat.mul_le_mul_right mt.params.h (Nat.sub_le _ _)).trans mt.tree_bits_le
  exact lt_of_lt_of_le hdiv (Nat.pow_le_pow_right (by decide) hbits)

end XMSSMTParams

/-- Deterministic RFC 8391 Section 4.2 per-layer leaf index extracted from `globalIdx`:
`idx_leaf(l) = (globalIdx / 2 ^ (l * h)) mod 2 ^ h`. -/
@[expose] def xmssmtLeafIdx (mt : XMSSMTParams) (globalIdx : ℕ)
    (l : Fin (mt.extraLayers + 1)) : Fin (2 ^ mt.params.h) :=
  ⟨(globalIdx / 2 ^ (l.val * mt.params.h)) % 2 ^ mt.params.h, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-- Deterministic RFC 8391 Section 4.2 non-wrapping 64-bit per-layer tree address extracted from a
valid `globalIdx < mt.maxSignatures`: `idx_tree(l) = globalIdx / 2 ^ ((l + 1) * h)`. -/
@[expose] def xmssmtTreeAddr (mt : XMSSMTParams) {globalIdx : ℕ}
    (hidx : globalIdx < mt.maxSignatures) (l : Fin (mt.extraLayers + 1)) : Fin (2 ^ 64) :=
  ⟨globalIdx / 2 ^ ((l.val + 1) * mt.params.h), mt.treeAddr_lt hidx l⟩

/-- For any valid hypertree index `globalIdx < mt.maxSignatures`, the top-layer tree address is
fixed to `0` (RFC 8391 Section 4.2). -/
theorem xmssmtTreeAddr_top (mt : XMSSMTParams) {globalIdx : ℕ}
    (hidx : globalIdx < mt.maxSignatures) :
    xmssmtTreeAddr mt hidx ⟨mt.extraLayers, Nat.lt_succ_self _⟩ = 0 := by
  ext
  exact Nat.div_eq_of_lt hidx

/-- RFC 8391 Section 4.2.3 `XMSS^MT` signature across `d = mt.extraLayers + 1` hypertree layers:
carries the hypertree signature index `globalIdx`, the `n`-byte message randomizer `r`, and `d`
reduced XMSS signatures chaining from the message digest at layer `0` up to the single top-level
root at layer `mt.extraLayers` (`tree = 0`). -/
structure XMSSMTSignature (mt : XMSSMTParams) where
  /-- Hypertree signature index `idx_sig` (`0 ≤ globalIdx < mt.maxSignatures` for valid
  signatures). -/
  globalIdx : ℕ
  /-- `n`-byte message randomizer `r`. -/
  r : List Byte
  /-- Reduced XMSS signature at each layer `l`. -/
  layerSig : Fin (mt.extraLayers + 1) → ReducedXMSSSig mt.params

/-- Reconstruct the top-level `XMSS^MT` root by verifying and climbing `k + 1` layers bottom-up
using non-wrapping `mt.layerFin`, `xmssmtTreeAddr`, and `xmssmtLeafIdx` derived from
`sig.globalIdx` (RFC 8391 Algorithm 17), returning `none` if an intermediate root does not have
length `n`. -/
@[expose] def xmssmtClimbRoot (spec : XMSSHashSpec) (mt : XMSSMTParams)
    (seed : List Byte) (sig : XMSSMTSignature mt) (hidx : sig.globalIdx < mt.maxSignatures)
    (digest : List Byte) (hd : digest.length = mt.params.wots.n) :
    (k : ℕ) → k ≤ mt.extraLayers → Option (List Byte)
  | 0, _ =>
      let l0 : Fin (mt.extraLayers + 1) := ⟨0, Nat.zero_lt_succ _⟩
      some (xmssRootFromSig spec mt.params (mt.layerFin l0)
        (xmssmtTreeAddr mt hidx l0) (xmssmtLeafIdx mt sig.globalIdx l0)
        digest hd (sig.layerSig l0) seed)
  | l + 1, hle =>
      match xmssmtClimbRoot spec mt seed sig hidx digest hd l (by omega) with
      | none => none
      | some childRoot =>
          if hcr : childRoot.length = mt.params.wots.n then
            let lFin : Fin (mt.extraLayers + 1) := ⟨l + 1, by omega⟩
            some (xmssRootFromSig spec mt.params (mt.layerFin lFin)
              (xmssmtTreeAddr mt hidx lFin) (xmssmtLeafIdx mt sig.globalIdx lFin)
              childRoot hcr (sig.layerSig lFin) seed)
          else none

/-- RFC 8391 Algorithm 17 `XMSS^MT` verification over `mt.extraLayers + 1` hypertree layers:
enforces `sig.globalIdx < mt.maxSignatures` (with non-wrapping 32-bit layer addresses, 64-bit tree
addresses, and `n`-byte `H_msg` index width guaranteed by `XMSSMTParams`), checks `n`-byte lengths
on `sig.r`, `pk`, and every layer's WOTS+ signature and authentication path, and compares the
climbed top root against `pk.root`. -/
@[expose] def xmssmtVerify (spec : XMSSHashSpec) (mt : XMSSMTParams)
    (hspec : spec.n = mt.params.wots.n) (pk : XMSSPublicKey)
    (msg : List Byte) (sig : XMSSMTSignature mt) : Bool :=
  if hidx : sig.globalIdx < mt.maxSignatures then
    if hlen : sig.r.length = mt.params.wots.n ∧ pk.root.length = mt.params.wots.n ∧
        pk.seed.length = mt.params.wots.n then
      let digest := xmssMessageDigest spec mt.params sig.r pk.root sig.globalIdx msg
      have hd : digest.length = mt.params.wots.n :=
        (xmssMessageDigest_length spec mt.params hspec hlen.1 hlen.2.1 sig.globalIdx msg).trans
          hspec
      match xmssmtClimbRoot spec mt pk.seed sig hidx digest hd mt.extraLayers (le_refl _) with
      | some topRoot =>
          decide ((∀ l i, ((sig.layerSig l).wotsSig i).length = mt.params.wots.n) ∧
            (∀ l j, ((sig.layerSig l).authPath j).length = mt.params.wots.n) ∧
            topRoot = pk.root)
      | none => false
    else false
  else false

/-- Single-path stateless `XMSS^MT` certification helper across `mt.extraLayers + 1` hypertree
layers, returning `none` when `globalIdx ≥ mt.maxSignatures`.

Scope note (deviations from stateful RFC 8391 Section 4.2.4 Algorithm 16):
1. `layerSKs` supplies only the single active tree's leaf-key table along `globalIdx`'s root path
   (rather than indexing distinct subtrees by `(layer, treeAddr)` or deriving leaf keys from
   `SK_SEED`), so callers must supply distinct subtree keys when `globalIdx` crosses a subtree
   boundary and must not reuse a leaf index on two distinct messages or child roots.
2. No `XMSSMTSecretKey` state update or intermediate certification-signature cache is maintained.
3. The per-message randomizer `r` is passed explicitly rather than derived via
   `PRF(SK_PRF, toByte(globalIdx, 32))`.
4. No `XMSS^MT` `EUF-CMA` theorem is proved in `XMSS.Security` (only single-tree `XMSS`). -/
@[expose] def xmssmtSignPath (spec : XMSSHashSpec) (mt : XMSSMTParams)
    (hspec : spec.n = mt.params.wots.n) (seed : FixedBytes mt.params.wots.n)
    (r : FixedBytes mt.params.wots.n) (globalIdx : ℕ)
    (layerSKs : Fin (mt.extraLayers + 1) → Fin (2 ^ mt.params.h) → Fin mt.params.wots.len →
      FixedBytes mt.params.wots.n)
    (msg : List Byte) : Option (XMSSMTSignature mt) :=
  if hidx : globalIdx < mt.maxSignatures then
    let topFin : Fin (mt.extraLayers + 1) := ⟨mt.extraLayers, Nat.lt_succ_self _⟩
    let topRoot := (xmssGenPK spec mt.params (mt.layerFin topFin) 0
      seed.toList (layerSKs topFin)).root
    have htopLen : topRoot.length = mt.params.wots.n :=
      xmssGenPK_root_length spec mt.params hspec _ _ (FixedBytes.length_toList _) (layerSKs topFin)
    have hlenGen : ∀ l : Fin (mt.extraLayers + 1),
        (xmssGenPK spec mt.params (mt.layerFin l) (xmssmtTreeAddr mt hidx l)
          seed.toList (layerSKs l)).root.length = mt.params.wots.n := fun l =>
      xmssGenPK_root_length spec mt.params hspec _ _ (FixedBytes.length_toList _) (layerSKs l)
    let digest := xmssMessageDigest spec mt.params r.toList topRoot globalIdx msg
    have hd : digest.length = mt.params.wots.n :=
      (xmssMessageDigest_length spec mt.params hspec (FixedBytes.length_toList r) htopLen
        globalIdx msg).trans hspec
    let sigs : Fin (mt.extraLayers + 1) → ReducedXMSSSig mt.params := fun l =>
      if _ : l.val = 0 then
        xmssTreeSig spec mt.params (mt.layerFin l) (xmssmtTreeAddr mt hidx l)
          seed.toList (layerSKs l) (xmssmtLeafIdx mt globalIdx l) digest hd
      else
        let prev : Fin (mt.extraLayers + 1) := ⟨l.val - 1, by omega⟩
        let childRoot := (xmssGenPK spec mt.params (mt.layerFin prev)
          (xmssmtTreeAddr mt hidx prev) seed.toList (layerSKs prev)).root
        xmssTreeSig spec mt.params (mt.layerFin l) (xmssmtTreeAddr mt hidx l)
          seed.toList (layerSKs l) (xmssmtLeafIdx mt globalIdx l) childRoot (hlenGen prev)
    some ⟨globalIdx, r.toList, sigs⟩
  else
    none

/-- **`XMSS^MT` single-path exhaustion guard**: `xmssmtSignPath` rejects (`none`) whenever
`globalIdx ≥ mt.maxSignatures`. -/
theorem xmssmtSignPath_exhausted (spec : XMSSHashSpec) (mt : XMSSMTParams)
    (hspec : spec.n = mt.params.wots.n) (seed r : FixedBytes mt.params.wots.n)
    (globalIdx : ℕ) (hexh : mt.maxSignatures ≤ globalIdx)
    (layerSKs : Fin (mt.extraLayers + 1) → Fin (2 ^ mt.params.h) → Fin mt.params.wots.len →
      FixedBytes mt.params.wots.n)
    (msg : List Byte) :
    xmssmtSignPath spec mt hspec seed r globalIdx layerSKs msg = none := by
  have hnot : ¬ globalIdx < mt.maxSignatures := by omega
  simp only [xmssmtSignPath, hnot, ↓reduceDIte]

/-- **Single-path `XMSS^MT` certification completeness**: for any validated `mt : XMSSMTParams` and
hypertree index `globalIdx < mt.maxSignatures`, `xmssmtSignPath` returns `some sig` with
`sig.globalIdx = globalIdx` and `xmssmtVerify` accepts `sig` against the top-level root
(`tree = 0`). -/
theorem xmssmtVerify_xmssmtSignPath (spec : XMSSHashSpec) (mt : XMSSMTParams)
    (hspec : spec.n = mt.params.wots.n) (seed r : FixedBytes mt.params.wots.n)
    (globalIdx : ℕ) (hidx : globalIdx < mt.maxSignatures)
    (layerSKs : Fin (mt.extraLayers + 1) → Fin (2 ^ mt.params.h) → Fin mt.params.wots.len →
      FixedBytes mt.params.wots.n)
    (msg : List Byte) :
    let topFin : Fin (mt.extraLayers + 1) := ⟨mt.extraLayers, Nat.lt_succ_self _⟩
    let pk := xmssGenPK spec mt.params (mt.layerFin topFin) 0 seed.toList (layerSKs topFin)
    ∃ sig, xmssmtSignPath spec mt hspec seed r globalIdx layerSKs msg = some sig ∧
      sig.globalIdx = globalIdx ∧
      xmssmtVerify spec mt hspec pk msg sig = true := by
  let topFin : Fin (mt.extraLayers + 1) := ⟨mt.extraLayers, Nat.lt_succ_self _⟩
  let pk := xmssGenPK spec mt.params (mt.layerFin topFin) 0 seed.toList (layerSKs topFin)
  unfold xmssmtSignPath
  simp only [hidx, ↓reduceDIte]
  refine ⟨_, rfl, rfl, ?_⟩
  let layerRoot (l : Fin (mt.extraLayers + 1)) : List Byte :=
    (xmssGenPK spec mt.params (mt.layerFin l) (xmssmtTreeAddr mt hidx l)
      seed.toList (layerSKs l)).root
  have hrootLen (l : Fin (mt.extraLayers + 1)) : (layerRoot l).length = mt.params.wots.n :=
    xmssGenPK_root_length spec mt.params hspec _ _ (FixedBytes.length_toList _) _
  have hlen : r.toList.length = mt.params.wots.n ∧ pk.root.length = mt.params.wots.n ∧
      pk.seed.length = mt.params.wots.n :=
    ⟨FixedBytes.length_toList r,
      xmssGenPK_root_length spec mt.params hspec _ _ (FixedBytes.length_toList _) (layerSKs topFin),
      FixedBytes.length_toList seed⟩
  have hclimb : ∀ {sigs} {digest : List Byte} {hd : digest.length = mt.params.wots.n}
      {k : ℕ} {hk : k ≤ mt.extraLayers},
      (∀ (l : Fin (mt.extraLayers + 1)) (d : List Byte) (hd' : d.length = mt.params.wots.n),
        d = (if l.val = 0 then digest
          else layerRoot ⟨l.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) l.isLt⟩) →
        xmssRootFromSig spec mt.params (mt.layerFin l) (xmssmtTreeAddr mt hidx l)
          (xmssmtLeafIdx mt globalIdx l) d hd' (sigs l) pk.seed = layerRoot l) →
      xmssmtClimbRoot spec mt pk.seed ⟨globalIdx, r.toList, sigs⟩ hidx digest hd k hk =
        some (layerRoot ⟨k, by omega⟩) := by
    intro sigs digest hd k hk hlayer
    induction k with
    | zero => exact congrArg some (hlayer ⟨0, Nat.zero_lt_succ _⟩ digest hd rfl)
    | succ l ih =>
      simp only [xmssmtClimbRoot, ih (hk := by omega), hrootLen, ↓reduceDIte]
      exact congrArg some (hlayer ⟨l + 1, by omega⟩ _ _ (by simp))
  unfold xmssmtVerify
  rw [dite_eq_left_of_eq_true (eq_true hidx)]
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hlen)]
  rw [hclimb]
  · refine decide_eq_true ⟨fun l i => ?_, fun l j => ?_, ?_⟩
    · split_ifs <;> exact xmssTreeSig_wotsSig_length spec mt.params hspec _ _
        (FixedBytes.length_toList _) _ _ _ i
    · split_ifs <;> exact xmssTreeSig_authPath_length spec mt.params hspec _ _
        (FixedBytes.length_toList _) _ _ _ j
    · simp only [layerRoot, xmssmtTreeAddr_top mt hidx]
  · intro l d hd' hdEq
    subst hdEq
    split_ifs with h0 <;>
      exact xmssRootFromSig_xmssTreeSig spec mt.params _ _ seed.toList _ _ _

/-- Positive completeness witness for `xmssmtSignPath` and `xmssmtVerify` on
`XMSSMTParams.sha256H20D2` at hypertree index `1025` (second layer-0 subtree, leaf `1`). -/
private example :
    ∃ (spec : XMSSHashSpec) (hspec : spec.n = XMSSMTParams.sha256H20D2.params.wots.n)
      (pk : XMSSPublicKey) (sig : XMSSMTSignature XMSSMTParams.sha256H20D2),
      sig.globalIdx = 1025 ∧
      xmssmtVerify spec XMSSMTParams.sha256H20D2 hspec pk [0x42] sig = true := by
  let spec : XMSSHashSpec := {
    n := 32
    f := fun _ x => x
    prf := fun k _ => k
    f_length := fun _ _ _ hx => hx
    prf_length := fun _ _ hk _ => hk
    h := fun _ m => m.take 32
    h_length := fun _ _ _ hm => by simp [hm]
    hMsg := fun k _ => k.take 32
    hMsg_length := fun _ _ hk => by simp [hk]
  }
  let z : FixedBytes 32 := zeroFixedBytes 32
  let sks : Fin 2 → Fin 1024 → Fin 67 → FixedBytes 32 := fun _ _ _ => z
  obtain ⟨sig, _, hidx, hver⟩ := xmssmtVerify_xmssmtSignPath spec XMSSMTParams.sha256H20D2 rfl z z
    1025 (by decide) sks [0x42]
  exact ⟨spec, rfl, _, sig, hidx, hver⟩

/-- Negative exhaustion and parameter-wraparound witnesses for `XMSS^MT`:
(1) `xmssmtSignPath` returns `none` and `xmssmtVerify` returns `false` at the exhaustion boundary
`globalIdx = mt.maxSignatures`; (2) out-of-range configurations that would wrap 64-bit tree
addresses (`h = 16, extraLayers = 5`, `80 > 64`), 32-bit layer addresses (`extraLayers = 2 ^ 32`),
or `n`-byte `H_msg` index serialization (`n = 1, h = 9, extraLayers = 0`, `9 > 8`) cannot inhabit
`XMSSMTParams`. -/
private example (spec : XMSSHashSpec) (mt : XMSSMTParams) (hspec : spec.n = mt.params.wots.n)
    (seed r : FixedBytes mt.params.wots.n) (pk : XMSSPublicKey)
    (layerSKs : Fin (mt.extraLayers + 1) → Fin (2 ^ mt.params.h) → Fin mt.params.wots.len →
      FixedBytes mt.params.wots.n)
    (msg : List Byte) (forged : XMSSMTSignature mt)
    (hforged : forged.globalIdx = mt.maxSignatures) :
    xmssmtSignPath spec mt hspec seed r mt.maxSignatures layerSKs msg = none ∧
      xmssmtVerify spec mt hspec pk msg forged = false ∧
      ¬ (∃ bad : XMSSMTParams, bad.params = XMSSParams.sha256H16 ∧ bad.extraLayers = 5) ∧
      ¬ (∃ bad : XMSSMTParams, bad.extraLayers = 2 ^ 32) ∧
      ¬ (∃ bad : XMSSMTParams,
        bad.params.wots.n = 1 ∧ bad.params.h = 9 ∧ bad.extraLayers = 0) := by
  refine ⟨xmssmtSignPath_exhausted spec mt hspec seed r mt.maxSignatures (le_refl _) layerSKs msg,
    ?_, ?_, ?_, ?_⟩
  · have hnot : ¬ forged.globalIdx < mt.maxSignatures := by omega
    simp only [xmssmtVerify, hnot, ↓reduceDIte]
  · rintro ⟨bad, hp, he⟩
    have htb := bad.tree_bits_le
    rw [hp, he] at htb
    exact absurd htb (by decide)
  · rintro ⟨bad, he⟩
    have hlt := bad.extraLayers_lt
    rw [he] at hlt
    exact Nat.lt_irrefl _ hlt
  · rintro ⟨bad, hn, hh, he⟩
    have htot := bad.total_bits_le
    rw [hn, hh, he] at htot
    exact absurd htot (by decide)

/-- Sample `2 ^ h` independent uniform leaf WOTS+ secret keys. -/
@[expose] noncomputable def sampleXMSSLeafSKs (params : XMSSParams) :
    ProbComp (Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n) :=
  sampleFixedBytesTable (2 ^ params.h) params.wots.len params.wots.n

/-! ### 3. Checked stateful XMSS leaf-reuse attack witnesses (exact advantage = 1) -/

/-- Two-query stateful leaf-reuse game for XMSS reduced tree signatures: the signer signs two
chosen `n`-byte digests `d₀, d₁` using the SAME leaf index `idx < 2 ^ h`, and the attacker attempts
to forge a valid reduced tree signature on a third fresh digest `d* ∉ {d₀, d₁}` at the SAME leaf
`idx`. -/
structure XMSSTreeReuseForger (params : XMSSParams) where
  /-- First chosen `n`-byte digest `d₀`. -/
  d₀ : List Byte
  /-- Second chosen `n`-byte digest `d₁`. -/
  d₁ : List Byte
  /-- Forgery algorithm receiving `(pk, sig₀, sig₁)` and outputting `(d*, sig*)`. -/
  forge : XMSSPublicKey → ReducedXMSSSig params → ReducedXMSSSig params →
    List Byte × ReducedXMSSSig params

/-- XMSS reduced tree-signature leaf-reuse experiment at leaf `idx`. -/
@[expose] noncomputable def xmssTreeLeafReuseGame (spec : XMSSHashSpec) (params : XMSSParams)
    (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64)) (idx : Fin (2 ^ params.h))
    (A : XMSSTreeReuseForger params) : Game :=
  ProbComp.eval do
    let seed ← sampleFixedBytes params.wots.n
    let leafSKs ← sampleXMSSLeafSKs params
    let pk := xmssGenPK spec params layer tree seed.toList leafSKs
    if h₀ : A.d₀.length = params.wots.n then
      if h₁ : A.d₁.length = params.wots.n then
        let sig₀ := xmssTreeSig spec params layer tree seed.toList leafSKs idx A.d₀ h₀
        let sig₁ := xmssTreeSig spec params layer tree seed.toList leafSKs idx A.d₁ h₁
        let (dStar, sigStar) := A.forge pk sig₀ sig₁
        if hd : dStar.length = params.wots.n then
          return decide (dStar ≠ A.d₀ ∧ dStar ≠ A.d₁ ∧
            xmssRootFromSig spec params layer tree idx dStar hd sigStar pk.seed = pk.root)
        else return false
      else return false
    else return false

/-- Explicit deterministic XMSS leaf-reuse attacker: queries `zeroMsg` and `maxMsg` on the reused
leaf `idx`, recovers `leafSKs idx` via `wotsRecoverSK_zero_max`, reuses `sig₀.authPath`, and signs
the fresh digest `freshMsg params.wots.n`. -/
@[expose] def xmssTreeLeafReuseAttacker (spec : XMSSHashSpec) (params : XMSSParams)
    (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64)) (idx : Fin (2 ^ params.h)) :
    XMSSTreeReuseForger params where
  d₀ := zeroMsg params.wots.n
  d₁ := maxMsg params.wots.n
  forge pk sig₀ sig₁ :=
    let otsADRS := ADRS.ots layer tree ⟨idx.val, lt_trans idx.isLt params.h_lt⟩ 0 0 0
    let skRec : Fin params.wots.len → List Byte := fun i =>
      if i.val < params.wots.len₁ then sig₀.wotsSig i else sig₁.wotsSig i
    let wotsStar := wotsSign spec.toWOTSHashSpec params.wots skRec (freshMsg params.wots.n)
      (freshMsg_length params.wots.n_pos) pk.seed otsADRS
    (freshMsg params.wots.n, ⟨wotsStar, sig₀.authPath⟩)

/-- **Checked XMSS tree-signature leaf-reuse attack witness**: reusing ANY leaf index `idx < 2 ^ h`
to sign `zeroMsg` and `maxMsg` allows `xmssTreeLeafReuseAttacker` to recover `leafSKs idx`, reuse
leaf `idx`'s authentication path, and deterministically forge a valid XMSS tree signature on
`freshMsg` with exact `Game.succProbability = 1` and `Game.advantage = 1` against
`PMF.pure false`. -/
theorem xmssTreeSig_leaf_reuse_attack_advantage_one (spec : XMSSHashSpec) (params : XMSSParams)
    (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64)) (idx : Fin (2 ^ params.h)) :
    Game.succProbability (xmssTreeLeafReuseGame spec params layer tree idx
        (xmssTreeLeafReuseAttacker spec params layer tree idx)) = 1 ∧
      Game.advantage (xmssTreeLeafReuseGame spec params layer tree idx
        (xmssTreeLeafReuseAttacker spec params layer tree idx)) (PMF.pure false) = 1 := by
  have hone :
      xmssTreeLeafReuseGame spec params layer tree idx
          (xmssTreeLeafReuseAttacker spec params layer tree idx) = PMF.pure true := by
    simp only [xmssTreeLeafReuseGame, xmssTreeLeafReuseAttacker, zeroMsg_length, maxMsg_length,
      freshMsg_length params.wots.n_pos, ↓reduceDIte, ProbComp.eval_bind, ProbComp.eval_pure]
    refine (PMF.bind_congr_on_support _ _ _ fun seed _ => ?_).trans
      (PMF.bind_const _ (PMF.pure true))
    refine (PMF.bind_congr_on_support _ _ _ fun leafSKs _ => ?_).trans
      (PMF.bind_const _ (PMF.pure true))
    have hrec := wotsRecoverSK_zero_max spec.toWOTSHashSpec params.wots
      (toByteListVec (leafSKs idx)) seed.toList
      (ADRS.ots layer tree ⟨idx.val, lt_trans idx.isLt params.h_lt⟩ 0 0 0)
    refine congrArg PMF.pure (decide_eq_true ⟨freshMsg_ne_zeroMsg _, freshMsg_ne_maxMsg _, ?_⟩)
    have hroot := xmssRootFromSig_xmssTreeSig spec params layer tree seed.toList leafSKs idx
      (freshMsg_length params.wots.n_pos)
    simpa only [xmssTreeSig, xmssGenPK, hrec] using hroot
  exact ⟨by simp only [Game.succProbability, hone, PMF.pure_apply, ↓reduceIte,
      ENNReal.toNNReal_one],
    by simp only [Game.advantage_pure_false, Game.succProbability, hone, PMF.pure_apply, ↓reduceIte,
      ENNReal.toNNReal_one]⟩

/-- Multi-query message-level stateful XMSS leaf-reuse experiment: the signer signs `k` messages
`msgs : Fin k → List Byte` reusing the SAME leaf `idx` (hence the same
`r = PRF(SK_PRF, toByte(idx, 32))`), and `forge` outputs a full `XMSSSignature` on a fresh message
`mStar` (`∀ j, mStar ≠ msgs j`) verified by `xmssVerify`. -/
@[expose] noncomputable def xmssMultiLeafReuseGame (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (idx : Fin (2 ^ params.h)) {k : ℕ} (msgs : Fin k → List Byte) (mStar : List Byte)
    (forge : XMSSPublicKey → (Fin k → XMSSSignature params) → XMSSSignature params) : Game :=
  ProbComp.eval do
    let seed ← sampleFixedBytes params.wots.n
    let skPRF ← sampleFixedBytes params.wots.n
    let leafSKs ← sampleXMSSLeafSKs params
    let pk := xmssGenPK spec params layer tree seed.toList leafSKs
    let r := spec.prf skPRF.toList (natToFixedBytesBE 32 idx.val).toList
    let sigs : Fin k → XMSSSignature params := fun j =>
      let digest := xmssMessageDigest spec params r pk.root idx.val (msgs j)
      have hd : digest.length = params.wots.n :=
        (xmssMessageDigest_length spec params hspec
          ((spec.prf_length _ _ (by rw [FixedBytes.length_toList, hspec])
            (FixedBytes.length_toList _)).trans hspec)
          (xmssGenPK_root_length spec params hspec layer tree (FixedBytes.length_toList _) leafSKs)
          idx.val (msgs j)).trans hspec
      ⟨idx.val, r, xmssTreeSig spec params layer tree seed.toList leafSKs idx digest hd⟩
    let sigStar := forge pk sigs
    return decide (∀ j : Fin k, mStar ≠ msgs j) &&
      xmssVerify spec params hspec layer tree pk mStar sigStar

/-- Select the first query index `j : Fin k` whose base-`w` digit at chain `i` does not exceed
`targetDigit`, falling back to `j₀`. -/
@[expose] def pickCoveringQuery {k : ℕ} (j₀ : Fin k) (digits : Fin k → ℕ) (targetDigit : ℕ) :
    Fin k :=
  ((List.finRange k).find? fun j => decide (digits j ≤ targetDigit)).getD j₀

/-- Whenever some query index `j : Fin k` has `digits j ≤ targetDigit`, `pickCoveringQuery`
returns a query index whose digit does not exceed `targetDigit`. -/
theorem pickCoveringQuery_le {k : ℕ} (j₀ : Fin k) (digits : Fin k → ℕ) (targetDigit : ℕ)
    (hex : ∃ j : Fin k, digits j ≤ targetDigit) :
    digits (pickCoveringQuery j₀ digits targetDigit) ≤ targetDigit := by
  unfold pickCoveringQuery
  cases h : (List.finRange k).find? fun j => decide (digits j ≤ targetDigit) with
  | none =>
    obtain ⟨j, hj⟩ := hex
    exact absurd (decide_eq_true hj)
      (by simpa using List.find?_eq_none.mp h j (List.mem_finRange j))
  | some j =>
    dsimp only [Option.getD]
    exact of_decide_eq_true (List.find?_some (p := fun j => decide (digits j ≤ targetDigit)) h)

/-- Explicit multi-query full-XMSS leaf-reuse forger without `H_msg` inversion: evaluates the
public randomized digests of `msgs` and `mStar` under `(r, pk.root, idx)` from `sigs j₀`, picks for
each WOTS+ chain `i` a query `j` with `d_j(i) ≤ d*(i)`, advances `(sigs j).treeSig.wotsSig i`
forward by `d*(i) - d_j(i)` steps, and reuses `(sigs j₀).treeSig.authPath`. -/
@[expose] def xmssMultiLeafReuseForger (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (idx : Fin (2 ^ params.h)) {k : ℕ} (hk : 0 < k) (msgs : Fin k → List Byte) (mStar : List Byte)
    (pk : XMSSPublicKey) (sigs : Fin k → XMSSSignature params) : XMSSSignature params :=
  let j₀ : Fin k := ⟨0, hk⟩
  let sig₀ := sigs j₀
  if hlen : sig₀.r.length = params.wots.n ∧ pk.root.length = params.wots.n then
    let otsADRS := ADRS.ots layer tree ⟨idx.val, lt_trans idx.isLt params.h_lt⟩ 0 0 0
    let dStar := msgBytesWithChecksum params.wots
      (xmssMessageDigest spec params sig₀.r pk.root idx.val mStar)
      ((xmssMessageDigest_length spec params hspec hlen.1 hlen.2 idx.val mStar).trans hspec)
    let dQuery : Fin k → Fin params.wots.len → Fin params.wots.w := fun j =>
      msgBytesWithChecksum params.wots
        (xmssMessageDigest spec params sig₀.r pk.root idx.val (msgs j))
        ((xmssMessageDigest_length spec params hspec hlen.1 hlen.2 idx.val (msgs j)).trans hspec)
    let wotsStar : Fin params.wots.len → List Byte := fun i =>
      let j := pickCoveringQuery j₀ (fun j => (dQuery j i).val) (dStar i).val
      let dj := (dQuery j i).val
      let ds := (dStar i).val
      if hle : dj ≤ ds then
        chain spec.toWOTSHashSpec ((sigs j).treeSig.wotsSig i) dj (ds - dj) pk.seed
          (wotsChainADRS params.wots otsADRS i)
          (params.wots.chain_bound (by have := (dStar i).isLt; omega))
      else (sigs j).treeSig.wotsSig i
    ⟨idx.val, sig₀.r, ⟨wotsStar, sig₀.treeSig.authPath⟩⟩
  else sig₀

private theorem xmssReuseGame_succ_and_adv_one {params : XMSSParams}
    (f : FixedBytes params.wots.n → FixedBytes params.wots.n →
      (Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n) → ProbComp Bool)
    (hf : ∀ seed skPRF leafSKs, ProbComp.eval (f seed skPRF leafSKs) = PMF.pure true) :
    let g : Game := ProbComp.eval do
      let seed ← sampleFixedBytes params.wots.n
      let skPRF ← sampleFixedBytes params.wots.n
      let leafSKs ← sampleXMSSLeafSKs params
      f seed skPRF leafSKs
    Game.succProbability g = 1 ∧ Game.advantage g (PMF.pure false) = 1 := by
  intro g
  have hone : g = PMF.pure true := by
    simp only [g, ProbComp.eval_bind]
    refine (PMF.bind_congr_on_support _ _ _ fun seed _ =>
      (PMF.bind_congr_on_support _ _ _ fun skPRF _ =>
        (PMF.bind_congr_on_support _ _ _ fun leafSKs _ => hf seed skPRF leafSKs).trans
          (PMF.bind_const _ (PMF.pure true))).trans
        (PMF.bind_const _ (PMF.pure true))).trans (PMF.bind_const _ (PMF.pure true))
  simp only [Game.advantage_pure_false, Game.succProbability, hone, PMF.pure_apply, ↓reduceIte,
    ENNReal.toNNReal_one, and_self]

/-- **Deterministic forgery identity for `xmssMultiLeafReuseForger`**: for fixed
`(seed, r, leafSKs)`, when the realized `msgBytesWithChecksum` base-`w` digit vectors of `msgs`
coordinatewise bound `mStar`'s digit vector from below, `xmssMultiLeafReuseForger` reproduces the
honest `xmssTreeSig` on `mStar`'s realized digest at leaf `idx`. -/
theorem xmssMultiLeafReuseForger_eq_treeSig (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (idx : Fin (2 ^ params.h)) {k : ℕ} (hk : 0 < k) (msgs : Fin k → List Byte) (mStar : List Byte)
    (seed : FixedBytes params.wots.n) (r : List Byte) (hrLen : r.length = params.wots.n)
    (leafSKs : Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n)
    (hcover : ∀ i : Fin params.wots.len,
      let pk := xmssGenPK spec params layer tree seed.toList leafSKs
      ∃ j : Fin k,
        (msgBytesWithChecksum params.wots
          (xmssMessageDigest spec params r pk.root idx.val (msgs j))
          ((xmssMessageDigest_length spec params hspec hrLen
            (xmssGenPK_root_length spec params hspec layer tree (FixedBytes.length_toList _)
              leafSKs) idx.val (msgs j)).trans hspec) i).val ≤
        (msgBytesWithChecksum params.wots
          (xmssMessageDigest spec params r pk.root idx.val mStar)
          ((xmssMessageDigest_length spec params hspec hrLen
            (xmssGenPK_root_length spec params hspec layer tree (FixedBytes.length_toList _)
              leafSKs) idx.val mStar).trans hspec) i).val) :
    let pk := xmssGenPK spec params layer tree seed.toList leafSKs
    let hrootLen :=
      xmssGenPK_root_length spec params hspec layer tree (FixedBytes.length_toList _) leafSKs
    let sigs : Fin k → XMSSSignature params := fun j =>
      ⟨idx.val, r, xmssTreeSig spec params layer tree seed.toList leafSKs idx
        (xmssMessageDigest spec params r pk.root idx.val (msgs j))
        ((xmssMessageDigest_length spec params hspec hrLen hrootLen idx.val (msgs j)).trans hspec)⟩
    xmssMultiLeafReuseForger spec params hspec layer tree idx hk msgs mStar pk sigs =
      ⟨idx.val, r, xmssTreeSig spec params layer tree seed.toList leafSKs idx
        (xmssMessageDigest spec params r pk.root idx.val mStar)
        ((xmssMessageDigest_length spec params hspec hrLen hrootLen idx.val mStar).trans
          hspec)⟩ := by
  intro pk hrootLen sigs
  unfold xmssMultiLeafReuseForger
  rw [dite_eq_left_of_eq_true (eq_true ⟨hrLen, hrootLen⟩)]
  dsimp only [sigs]
  refine congrArg (XMSSSignature.mk idx.val r) (congrArg
    (fun w => ReducedXMSSSig.mk w ((sigs ⟨0, hk⟩).treeSig.authPath)) (funext fun i => ?_))
  let dQ : Fin k → Fin params.wots.len → Fin params.wots.w := fun j =>
    msgBytesWithChecksum params.wots (xmssMessageDigest spec params r pk.root idx.val (msgs j))
      ((xmssMessageDigest_length spec params hspec hrLen hrootLen idx.val (msgs j)).trans hspec)
  let dS := msgBytesWithChecksum params.wots
    (xmssMessageDigest spec params r pk.root idx.val mStar)
    ((xmssMessageDigest_length spec params hspec hrLen hrootLen idx.val mStar).trans hspec)
  let jCov := pickCoveringQuery ⟨0, hk⟩ (fun j => (dQ j i).val) (dS i).val
  have hle : (dQ jCov i).val ≤ (dS i).val := pickCoveringQuery_le ⟨0, hk⟩ _ _ (hcover i)
  rw [dite_eq_left_of_eq_true (eq_true hle)]
  dsimp only [xmssTreeSig, wotsSign]
  have hltS := (dS i).isLt
  have hseed : pk.seed = seed.toList := rfl
  simpa only [hseed, dQ, dS, jCov, toByteListVec, Nat.zero_add, Nat.add_sub_of_le hle] using
    chain_add spec.toWOTSHashSpec ((leafSKs idx) i).toList 0 (dQ jCov i).val
      ((dS i).val - (dQ jCov i).val) seed.toList
      (wotsChainADRS params.wots
        (ADRS.ots layer tree ⟨idx.val, lt_trans idx.isLt params.h_lt⟩ 0 0 0) i)
      (params.wots.chain_bound (by omega))

/-- **Full-XMSS leaf-reuse forgery under pointwise WOTS+ digit dominance (no `H_msg` inversion)**:
for fixed non-adaptive queries `msgs : Fin k → List Byte` (`k > 0`) and fresh target message
`mStar` (`hfresh : ∀ j, mStar ≠ msgs j`), if `hcover` holds universally over all key triples
`(seed, skPRF, leafSKs)` so that the base-`w` message-and-checksum digit vectors
(`msgBytesWithChecksum`) of the realized `H_msg` digests of `msgs` at `(r, pk.root, idx)`
coordinatewise bound `mStar`'s realized digit vector from below (`∀ i, ∃ j, d_j(i) ≤ d*(i)`),
then `xmssMultiLeafReuseForger` deterministically forges a valid full `XMSSSignature` on `mStar`
with `Game.succProbability = 1` and `Game.advantage = 1` against `PMF.pure false`. -/
theorem xmss_multi_leaf_reuse_attack_of_digest_cover (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (idx : Fin (2 ^ params.h)) {k : ℕ} (hk : 0 < k) (msgs : Fin k → List Byte) (mStar : List Byte)
    (hfresh : ∀ j : Fin k, mStar ≠ msgs j)
    (hcover : ∀ (seed skPRF : FixedBytes params.wots.n)
        (leafSKs : Fin (2 ^ params.h) → Fin params.wots.len → FixedBytes params.wots.n)
        (i : Fin params.wots.len),
        let pk := xmssGenPK spec params layer tree seed.toList leafSKs
        let r := spec.prf skPRF.toList (natToFixedBytesBE 32 idx.val).toList
        ∃ j : Fin k,
          (msgBytesWithChecksum params.wots
            (xmssMessageDigest spec params r pk.root idx.val (msgs j))
            ((xmssMessageDigest_length spec params hspec
              ((spec.prf_length _ _ (by rw [FixedBytes.length_toList, hspec])
                (FixedBytes.length_toList _)).trans hspec)
              (xmssGenPK_root_length spec params hspec layer tree (FixedBytes.length_toList _)
                leafSKs) idx.val (msgs j)).trans hspec)
            i).val ≤
          (msgBytesWithChecksum params.wots
            (xmssMessageDigest spec params r pk.root idx.val mStar)
            ((xmssMessageDigest_length spec params hspec
              ((spec.prf_length _ _ (by rw [FixedBytes.length_toList, hspec])
                (FixedBytes.length_toList _)).trans hspec)
              (xmssGenPK_root_length spec params hspec layer tree (FixedBytes.length_toList _)
                leafSKs) idx.val mStar).trans hspec)
            i).val) :
    Game.succProbability (xmssMultiLeafReuseGame spec params hspec layer tree idx msgs mStar
        (xmssMultiLeafReuseForger spec params hspec layer tree idx hk msgs mStar)) = 1 ∧
      Game.advantage (xmssMultiLeafReuseGame spec params hspec layer tree idx msgs mStar
        (xmssMultiLeafReuseForger spec params hspec layer tree idx hk msgs mStar))
        (PMF.pure false) = 1 := by
  refine xmssReuseGame_succ_and_adv_one _ fun seed skPRF leafSKs => ?_
  have hrLen : (spec.prf skPRF.toList (natToFixedBytesBE 32 idx.val).toList).length =
      params.wots.n :=
    (spec.prf_length _ _ (by rw [FixedBytes.length_toList, hspec])
      (FixedBytes.length_toList _)).trans hspec
  simp only [ProbComp.eval_pure, decide_eq_true hfresh, Bool.true_and]
  refine congrArg PMF.pure ?_
  rw [xmssMultiLeafReuseForger_eq_treeSig spec params hspec layer tree idx hk msgs mStar seed _
    hrLen leafSKs (hcover seed skPRF leafSKs)]
  exact xmssVerify_xmssTreeSig_eq_true spec params hspec layer tree seed leafSKs idx hrLen
    mStar _

/-- Two-message special case of full-XMSS leaf reuse when `m₀` and `m₁` are fixed before key
generation. -/
@[expose] noncomputable def xmssFullLeafReuseGame (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (idx : Fin (2 ^ params.h)) (m₀ m₁ mStar : List Byte)
    (forge : XMSSPublicKey → XMSSSignature params → XMSSSignature params → XMSSSignature params) :
    Game :=
  ProbComp.eval do
    let seed ← sampleFixedBytes params.wots.n
    let skPRF ← sampleFixedBytes params.wots.n
    let leafSKs ← sampleXMSSLeafSKs params
    let sk : XMSSSecretKey params := ⟨idx.val, skPRF, seed, leafSKs⟩
    let pk := xmssGenPK spec params layer tree seed.toList leafSKs
    match xmssSign spec params hspec layer tree sk m₀,
          xmssSign spec params hspec layer tree sk m₁ with
    | some (sig₀, _), some (sig₁, _) =>
        let sigStar := forge pk sig₀ sig₁
        return decide (mStar ≠ m₀ ∧ mStar ≠ m₁) &&
          xmssVerify spec params hspec layer tree pk mStar sigStar
    | _, _ => return false

/-- Explicit two-signature full-XMSS leaf-reuse forger for the key-independent preimage special
case (`xmss_leaf_reuse_attack_of_universal_hMsg_preimages`). -/
@[expose] def xmssFullLeafReuseForger (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (idx : Fin (2 ^ params.h)) (mStar : List Byte)
    (pk : XMSSPublicKey) (sig₀ sig₁ : XMSSSignature params) : XMSSSignature params :=
  let otsADRS := ADRS.ots layer tree ⟨idx.val, lt_trans idx.isLt params.h_lt⟩ 0 0 0
  let skRec : Fin params.wots.len → List Byte := fun i =>
    if i.val < params.wots.len₁ then sig₀.treeSig.wotsSig i else sig₁.treeSig.wotsSig i
  if hlen : sig₀.r.length = params.wots.n ∧ pk.root.length = params.wots.n then
    let digest := xmssMessageDigest spec params sig₀.r pk.root idx.val mStar
    have hd : digest.length = params.wots.n :=
      (xmssMessageDigest_length spec params hspec hlen.1 hlen.2 idx.val mStar).trans hspec
    let wotsStar := wotsSign spec.toWOTSHashSpec params.wots skRec digest hd pk.seed otsADRS
    ⟨idx.val, sig₀.r, ⟨wotsStar, sig₀.treeSig.authPath⟩⟩
  else sig₀

/-- **Degenerate two-message full-XMSS leaf-reuse helper under universal `H_msg` preimages**:
requires `hm₀` and `hm₁` to map `m₀` and `m₁` to `zeroMsg` and `maxMsg` simultaneously across all
`3 * spec.n`-byte keys (`r || root || toByte(idx, n)`), which directly breaks `H_msg` collision
resistance in `XMSSCollision.wins` (see `xmssCollision_wins_of_universal_hMsg_preimage`) and fails
for any key-sensitive `H_msg`. For non-degenerate full-XMSS leaf reuse without universal `H_msg`
preimages, use `xmss_multi_leaf_reuse_attack_of_digest_cover` (or
`xmssTreeSig_leaf_reuse_attack_advantage_one` at the tree-digest layer). -/
theorem xmss_leaf_reuse_attack_of_universal_hMsg_preimages (spec : XMSSHashSpec)
    (params : XMSSParams) (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32))
    (tree : Fin (2 ^ 64)) (idx : Fin (2 ^ params.h)) (m₀ m₁ mStar : List Byte)
    (hne₀ : mStar ≠ m₀) (hne₁ : mStar ≠ m₁)
    (hm₀ : ∀ key, key.length = 3 * spec.n → spec.hMsg key m₀ = zeroMsg params.wots.n)
    (hm₁ : ∀ key, key.length = 3 * spec.n → spec.hMsg key m₁ = maxMsg params.wots.n) :
    Game.succProbability (xmssFullLeafReuseGame spec params hspec layer tree idx m₀ m₁ mStar
        (xmssFullLeafReuseForger spec params hspec layer tree idx mStar)) = 1 ∧
      Game.advantage (xmssFullLeafReuseGame spec params hspec layer tree idx m₀ m₁ mStar
        (xmssFullLeafReuseForger spec params hspec layer tree idx mStar)) (PMF.pure false) = 1 := by
  refine xmssReuseGame_succ_and_adv_one _ fun seed skPRF leafSKs => ?_
  simp only [xmssSign, xmssFullLeafReuseForger, idx.isLt, ↓reduceDIte, ProbComp.eval_pure]
  set pk := xmssGenPK spec params layer tree seed.toList leafSKs
  set r := spec.prf skPRF.toList (natToFixedBytesBE 32 idx.val).toList
  have hrootLen : pk.root.length = params.wots.n :=
    xmssGenPK_root_length spec params hspec layer tree (FixedBytes.length_toList _) leafSKs
  have hrLen : r.length = params.wots.n :=
    (spec.prf_length _ _ (by rw [FixedBytes.length_toList, hspec])
      (FixedBytes.length_toList _)).trans hspec
  have hkeyLen : (r ++ pk.root ++ (natToFixedBytesBE params.wots.n idx.val).toList).length =
      3 * spec.n := by
    simp only [List.length_append, hrLen, hrootLen, FixedBytes.length_toList]
    omega
  rw [dite_eq_left_of_eq_true (eq_true ⟨hrLen, hrootLen⟩)]
  have hsig : ∀ (m d : List Byte) (hd : d.length = params.wots.n),
      xmssMessageDigest spec params r pk.root idx.val m = d →
      wotsSign spec.toWOTSHashSpec params.wots (toByteListVec (leafSKs idx))
        (xmssMessageDigest spec params r pk.root idx.val m)
        ((xmssMessageDigest_length spec params hspec hrLen hrootLen idx.val m).trans hspec)
        seed.toList (ADRS.ots layer tree ⟨idx.val, lt_trans idx.isLt params.h_lt⟩ 0 0 0) =
        wotsSign spec.toWOTSHashSpec params.wots (toByteListVec (leafSKs idx)) d hd seed.toList
          (ADRS.ots layer tree ⟨idx.val, lt_trans idx.isLt params.h_lt⟩ 0 0 0) :=
    fun _ _ hd h => wotsSign_congr_msg _ _ _ _ hd h _ _
  have h0 := hsig m₀ _ (zeroMsg_length params.wots.n) (hm₀ _ hkeyLen)
  have h1 := hsig m₁ _ (maxMsg_length params.wots.n) (hm₁ _ hkeyLen)
  have hrec := wotsRecoverSK_zero_max spec.toWOTSHashSpec params.wots
    (toByteListVec (leafSKs idx)) seed.toList
    (ADRS.ots layer tree ⟨idx.val, lt_trans idx.isLt params.h_lt⟩ 0 0 0)
  have hneD : decide (mStar ≠ m₀ ∧ mStar ≠ m₁) = true := decide_eq_true ⟨hne₀, hne₁⟩
  have hdStar : (xmssMessageDigest spec params r pk.root idx.val mStar).length = params.wots.n :=
    (xmssMessageDigest_length spec params hspec hrLen hrootLen idx.val mStar).trans hspec
  dsimp only [xmssTreeSig, pk, r] at h0 h1 hdStar ⊢
  simp only [hneD, Bool.true_and, h0, h1, hrec]
  exact congrArg PMF.pure (xmssVerify_xmssTreeSig_eq_true spec params hspec layer tree seed
    leafSKs idx hrLen mStar hdStar)

/-- **Universal `H_msg` preimage hypothesis breaks `XMSSCollision.wins`**: any message `m₀` mapping
to a key-independent digest `d` across all `3 * spec.n`-byte keys (with `0 < spec.n`) yields an
immediate `H_msg` collision witness (`isMsgHash = true`) accepted by `XMSSCollision.wins` for every
`seed`. -/
theorem xmssCollision_wins_of_universal_hMsg_preimage (spec : XMSSHashSpec) (hn : 0 < spec.n)
    (m₀ d : List Byte)
    (hm₀ : ∀ key, key.length = 3 * spec.n → spec.hMsg key m₀ = d) :
    ∃ c : XMSSCollision, c.isMsgHash = true ∧ ∀ seed, c.wins spec seed = true := by
  let k₀ : List Byte := List.replicate (3 * spec.n) 0
  let k₁ : List Byte := List.replicate (3 * spec.n) 1
  have hne : k₀ ≠ k₁ := fun h =>
    absurd ((List.replicate_inj.mp h).2.resolve_left (by omega)) (by decide)
  refine ⟨⟨true, ADRS.hashTree 0 0 0 0 0, k₀, m₀, k₁, m₀⟩, rfl, fun seed => ?_⟩
  simp only [XMSSCollision.wins, ↓reduceIte, decide_eq_true_eq]
  exact ⟨fun h => hne (Prod.mk.inj h).1, List.length_replicate, List.length_replicate,
    (hm₀ k₀ List.length_replicate).trans (hm₀ k₁ List.length_replicate).symm⟩

/-- Concrete SHA-256-sized `XMSSHashSpec` whose `hMsg` XORs the first key byte with the first
message byte, separating distinct first key bytes while remaining surjective onto
`{0x00^32, 0xff^32}` across 1-byte messages. -/
private abbrev keySensitiveXMSSHashSpec : XMSSHashSpec where
  n := 32
  f := fun _ x => x
  prf := fun k _ => k
  f_length := fun _ _ _ hx => hx
  prf_length := fun _ _ hk _ => hk
  h := fun _ m => m.take 32
  h_length := fun _ _ _ hm => by simp [hm]
  hMsg := fun k m => List.replicate 32 (xorByte (k.headD 0) (m.headD 0))
  hMsg_length := fun _ _ _ => List.length_replicate

/-- Negative witness on `XMSSParams.sha256H10`: `keySensitiveXMSSHashSpec.hMsg` separates `0^{96}`
and `1^{96}` on every message `m₀`, refuting the universal preimage premise `hm₀` of
`xmss_leaf_reuse_attack_of_universal_hMsg_preimages`. -/
private example :
    ∃ (spec : XMSSHashSpec), spec.n = XMSSParams.sha256H10.wots.n ∧
      ∀ m₀, ¬ (∀ key, key.length = 3 * spec.n →
        spec.hMsg key m₀ = zeroMsg XMSSParams.sha256H10.wots.n) := by
  refine ⟨keySensitiveXMSSHashSpec, rfl, fun m₀ hm₀ => ?_⟩
  have h0 := hm₀ (List.replicate 96 0) List.length_replicate
  have h1 := hm₀ (List.replicate 96 1) List.length_replicate
  have heq : xorByte 0 (m₀.headD 0) = xorByte 1 (m₀.headD 0) :=
    (List.cons.inj (h0.trans h1.symm)).1
  have hval := congrArg (fun b : Byte => b.val ^^^ (m₀.headD 0).val) heq
  simp only [xorByte, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at hval
  exact absurd hval (by decide)

/-- Positive witness on `XMSSParams.sha256H10` with `keySensitiveXMSSHashSpec`: reusing leaf `0`
across the `256` 1-byte messages `[j]` deterministically covers every WOTS+ chain digit (`0` on
both message and checksum chains) and achieves `Game.succProbability = 1` in
`xmssMultiLeafReuseGame` on the fresh 2-byte message `[0, 0]`. -/
private example :
    let idx0 : Fin (2 ^ XMSSParams.sha256H10.h) := ⟨0, Nat.two_pow_pos _⟩
    ∃ (spec : XMSSHashSpec) (hspec : spec.n = XMSSParams.sha256H10.wots.n),
      Game.succProbability (xmssMultiLeafReuseGame spec XMSSParams.sha256H10 hspec 0 0
        idx0 (fun j : Fin 256 => [j]) [0, 0]
        (xmssMultiLeafReuseForger spec XMSSParams.sha256H10 hspec 0 0 idx0
          (Nat.zero_lt_succ 255 : 0 < 256) (fun j : Fin 256 => [j]) [0, 0])) = 1 := by
  intro idx0
  refine ⟨keySensitiveXMSSHashSpec, rfl, (xmss_multi_leaf_reuse_attack_of_digest_cover (k := 256)
    keySensitiveXMSSHashSpec XMSSParams.sha256H10 rfl 0 0 idx0 (Nat.zero_lt_succ 255 : 0 < 256)
    (fun j : Fin 256 => [j]) [0, 0] (fun _ h => by simpa using congrArg List.length h) ?_).1⟩
  intro seed skPRF leafSKs i pk r
  let b : Byte := (r ++ pk.root ++
    (natToFixedBytesBE XMSSParams.sha256H10.wots.n idx0.val).toList).headD 0
  by_cases hi : i.val < XMSSParams.sha256H10.wots.len₁
  · refine ⟨b, ?_⟩
    have hb : xorByte b b = 0 := Fin.ext (Nat.xor_self b.val)
    have hdig : xmssMessageDigest keySensitiveXMSSHashSpec XMSSParams.sha256H10 r pk.root idx0.val
        [b] = zeroMsg XMSSParams.sha256H10.wots.n := congrArg (List.replicate 32) hb
    have heq : i = Fin.castAdd XMSSParams.sha256H10.wots.len₂ ⟨i.val, hi⟩ := Fin.ext rfl
    have hdep (d : List Byte) (hd : d.length = XMSSParams.sha256H10.wots.n) :
        d = zeroMsg XMSSParams.sha256H10.wots.n →
          (msgBytesWithChecksum XMSSParams.sha256H10.wots d hd i).val = 0 := by
      rintro rfl
      simp only [msgBytesWithChecksum, msgWithChecksum]
      rw [heq, Fin.append_left]
      exact wotsMsgDigits_zeroMsg XMSSParams.sha256H10.wots ⟨i.val, hi⟩
    rw [hdep _ _ hdig]
    exact Nat.zero_le _
  · refine ⟨xorByte b 0xff, ?_⟩
    have hb : xorByte b (xorByte b 0xff) = 0xff :=
      Fin.ext (by simp only [xorByte, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor])
    have hdig : xmssMessageDigest keySensitiveXMSSHashSpec XMSSParams.sha256H10 r pk.root idx0.val
        [xorByte b 0xff] = maxMsg XMSSParams.sha256H10.wots.n := congrArg (List.replicate 32) hb
    have hj : i.val - XMSSParams.sha256H10.wots.len₁ < XMSSParams.sha256H10.wots.len₂ :=
      Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) i.isLt
    have heq : i = Fin.natAdd XMSSParams.sha256H10.wots.len₁ ⟨_, hj⟩ :=
      Fin.ext (Nat.add_sub_cancel' (Nat.le_of_not_lt hi)).symm
    have hdep (d : List Byte) (hd : d.length = XMSSParams.sha256H10.wots.n) :
        d = maxMsg XMSSParams.sha256H10.wots.n →
          (msgBytesWithChecksum XMSSParams.sha256H10.wots d hd i).val = 0 := by
      rintro rfl
      simp only [msgBytesWithChecksum, msgWithChecksum]
      rw [heq, Fin.append_right]
      exact wotsChecksumDigits_maxMsg XMSSParams.sha256H10.wots ⟨_, hj⟩
    rw [hdep _ _ hdig]
    exact Nat.zero_le _

end Cslib.Crypto.Protocols.HashSig
