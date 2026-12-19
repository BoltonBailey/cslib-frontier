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

This module formalizes the RFC 8391 stateful hash-based signature schemes `XMSS` (Section 4.1) and
multi-tree `XMSS^MT` (Section 4.2) on top of `WOTSPlus.lean`, together with deterministic collision
extraction and checked stateful leaf-reuse attack witnesses. The stateful `q`-query `EUF-CMA`
reduction, `PRF` seed-derivation hop, and strict-PPT efficiency certificates live in
`CslibFrontier.Crypto.Protocols.HashSig.XMSS.Security`:

1. **`randHash`, `ltree`, and `ADRS`-tweaked Merkle trees (RFC 8391 Section 4.1):**
   `XMSSHashSpec`, `XMSSParams`, keyed bitmasked `randHash` (Algorithm 7), L-tree compression
   `ltree` (Algorithm 8), `ADRS.hashTree`-tweaked Merkle tree construction (`xmssNode`,
   `xmssTreeRoot`, `xmssAuthPath`, `xmssRootFromLeaf`), path completeness
   (`xmssRootFromLeaf_authPath`), and deterministic Merkle/L-tree collision extraction
   (`extractXMSSNodeCollision`, `extractXMSSNodeCollision_spec`).
2. **Stateful XMSS signer, seed derivation, exhaustion, completeness, and `XMSS^MT`:**
   `XMSSSecretKey` with explicit leaf index `idx`, exhaustion guard (`xmssSign_exhausted`),
   monotonic state transition `idx ↦ idx + 1` (`xmssSign_idx_succ`), `PRF`-based leaf key
   derivation from a master `SK_SEED` (`deriveLeafSKsFromSeed`), honest completeness for every leaf
   `idx < 2 ^ h` (`xmssVerify_xmssSign`), and RFC 8391 Section 4.2 multi-tree `XMSS^MT`
   certification with deterministic `globalIdx` slicing (`xmssmtLeafIdx`, `xmssmtTreeAddr`,
   `xmssmtSign`, `xmssmtVerify`, `xmssmtVerify_xmssmtSign`).
3. **Checked stateful leaf-reuse attack witnesses (`Game.succProbability = 1`,
   `Game.advantage = 1`):** `xmssTreeSig_leaf_reuse_attack_advantage_one` and
   `xmss_leaf_reuse_attack_advantage_one` prove that reusing ANY leaf index `idx < 2 ^ h` on two
   chosen messages allows an explicit attacker to recover `leafSKs idx`, reuse the leaf's
   authentication path, and deterministically forge a valid XMSS signature on a fresh message `m*`
   with exact success probability `1` and `Game.advantage = 1` against `PMF.pure false`.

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
  /-- Keyed two-block tree compression function `H(KEY, M)` (RFC 8391 Section 4.1.1). -/
  h : List Byte → List Byte → List Byte
  /-- `H` outputs `n` bytes on `n`-byte keys and `2n`-byte inputs. -/
  h_length : ∀ key msg, key.length = n → msg.length = 2 * n → (h key msg).length = n
  /-- Randomized message hash `H_msg(KEY, M)` (RFC 8391 Section 4.1.1). -/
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

/-- Standard RFC 8391 Table 5 `XMSS-SHA2_10_256` (`n = 32, w = 16, h = 10`). -/
@[expose] def sha256H10 : XMSSParams :=
  ⟨WOTSParams.sha256W16, 10, by decide⟩

/-- Standard RFC 8391 Table 5 `XMSS-SHA2_16_256` (`n = 32, w = 16, h = 16`). -/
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

private theorem findPairCollision_spec (spec : XMSSHashSpec) {seed : List Byte}
    (adrs : ADRS) (height idx : ℕ) {xs ys : List (List Byte)}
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
      exact findPairCollision_spec spec adrs height (idx + 1) hrlen
        (fun w hw => hxs w (by simp [hw])) (fun w hw => hys w (by simp [hw])) hrne hsame.2

private def findLTreeLoopCollision (spec : XMSSHashSpec) (seed : List Byte) (adrs : ADRS) :
    ℕ → ℕ → List (List Byte) → List (List Byte) → XMSSCollision
  | _, 0, _, _ => ⟨false, adrs, [], [], [], []⟩
  | height, fuel + 1, xs, ys =>
      let nx := ltreePairRow spec seed adrs height 0 xs
      let ny := ltreePairRow spec seed adrs height 0 ys
      if nx = ny then findPairCollision spec seed adrs height 0 xs ys
      else findLTreeLoopCollision spec seed adrs (height + 1) fuel nx ny

private theorem findLTreeLoopCollision_spec (spec : XMSSHashSpec) {seed : List Byte}
    (hs : seed.length = spec.n) (adrs : ADRS) (height fuel : ℕ) {xs ys : List (List Byte)}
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
        exact findPairCollision_spec spec adrs height 0 hlen hxs hys hne hnx
      · simp only [hnx, ↓reduceIte]
        refine ih (height + 1) ?_ ?_ ?_ (ltreePairRow_mem_length spec hs adrs height 0 hxs)
          (ltreePairRow_mem_length spec hs adrs height 0 hys) hnx hsame
        · rw [ltreePairRow_length]; omega
        · rw [ltreePairRow_length, ltreePairRow_length, hlen]
        · rw [ltreePairRow_length]; omega

private def extractLTreeCollision (spec : XMSSHashSpec) (params : WOTSParams)
    (pk₁ pk₂ : Fin params.len → List Byte) (seed : List Byte) (adrs : ADRS) : XMSSCollision :=
  findLTreeLoopCollision spec seed adrs 0 params.len (List.ofFn pk₁) (List.ofFn pk₂)

private theorem extractLTreeCollision_spec (spec : XMSSHashSpec) (params : WOTSParams)
    {pk₁ pk₂ : Fin params.len → List Byte} {seed : List Byte}
    (hpk₁ : ∀ i, (pk₁ i).length = spec.n) (hpk₂ : ∀ i, (pk₂ i).length = spec.n)
    (hs : seed.length = spec.n) (adrs : ADRS) (hne : pk₁ ≠ pk₂)
    (hsame : ltree spec params pk₁ seed adrs = ltree spec params pk₂ seed adrs) :
    (extractLTreeCollision spec params pk₁ pk₂ seed adrs).wins spec seed = true :=
  findLTreeLoopCollision_spec spec hs adrs 0 params.len (by simp [params.len_pos])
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
    (level : ℕ) → (pos : ℕ) → level ≤ params.h → pos < 2 ^ (params.h - level) → List Byte
  | 0, pos, _, hpos => leaves ⟨pos, by simpa using hpos⟩
  | l + 1, pos, hle, hpos =>
      let hchild := two_mul_lt_pow_sub hle hpos
      let left := xmssNode spec params seed layer tree leaves l (2 * pos) (by omega) (by omega)
      let right := xmssNode spec params seed layer tree leaves l (2 * pos + 1) (by omega) hchild
      randHash spec left right seed (xmssTreeADRS layer tree l pos)

/-- Every XMSS Merkle node has exact byte length `spec.n`. -/
theorem xmssNode_length (spec : XMSSHashSpec) (params : XMSSParams) {seed : List Byte}
    (hs : seed.length = spec.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    {leaves : Fin (2 ^ params.h) → List Byte} (hlv : ∀ u, (leaves u).length = spec.n)
    (level pos : ℕ) (hle : level ≤ params.h) (hpos : pos < 2 ^ (params.h - level)) :
    (xmssNode spec params seed layer tree leaves level pos hle hpos).length = spec.n := by
  induction level generalizing pos with
  | zero => exact hlv _
  | succ l ih =>
    exact randHash_length spec (ih _ (by omega) _) (ih _ (by omega) _) hs _

/-- RFC 8391 Section 4.1.6 XMSS Merkle root. -/
@[expose] def xmssTreeRoot (spec : XMSSHashSpec) (params : XMSSParams) (seed : List Byte)
    (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64)) (leaves : Fin (2 ^ params.h) → List Byte) :
    List Byte :=
  xmssNode spec params seed layer tree leaves params.h 0 (le_refl _) (by simp)

/-- RFC 8391 Section 4.1.9 XMSS authentication path for leaf `idx`. -/
@[expose] def xmssAuthPath (spec : XMSSHashSpec) (params : XMSSParams) (seed : List Byte)
    (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64)) (leaves : Fin (2 ^ params.h) → List Byte)
    (idx : Fin (2 ^ params.h)) : Fin params.h → List Byte := fun l =>
  xmssNode spec params seed layer tree leaves l.val (merkleSibling (idx.val / 2 ^ l.val))
    (Nat.le_of_lt l.isLt) (merkleSibling_lt l.isLt (div_two_pow_lt idx.isLt))

/-- Climb `k` levels up an XMSS Merkle authentication path starting from leaf digest `leaf`. -/
@[expose] def xmssClimb (spec : XMSSHashSpec) (params : XMSSParams) (seed : List Byte)
    (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64)) (idx : Fin (2 ^ params.h))
    (leaf : List Byte) (path : Fin params.h → List Byte) :
    (k : ℕ) → k ≤ params.h → List Byte
  | 0, _ => leaf
  | l + 1, hle =>
      let cur := xmssClimb spec params seed layer tree idx leaf path l (by omega)
      let pos := idx.val / 2 ^ l
      let parentPos := idx.val / 2 ^ (l + 1)
      let adrs := xmssTreeADRS layer tree l parentPos
      let sib := path ⟨l, by omega⟩
      if pos % 2 = 0 then randHash spec cur sib seed adrs
      else randHash spec sib cur seed adrs

/-- Reconstruct the XMSS root from leaf index `idx`, L-tree leaf digest `leaf`, and authentication
path `path` (RFC 8391 Algorithm 13). -/
@[expose] def xmssRootFromLeaf (spec : XMSSHashSpec) (params : XMSSParams) (seed : List Byte)
    (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64)) (idx : Fin (2 ^ params.h))
    (leaf : List Byte) (path : Fin params.h → List Byte) : List Byte :=
  xmssClimb spec params seed layer tree idx leaf path params.h (le_refl _)

private theorem xmssClimb_length (spec : XMSSHashSpec) (params : XMSSParams) {seed : List Byte}
    (hs : seed.length = spec.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (idx : Fin (2 ^ params.h)) {leaf : List Byte} (hleaf : leaf.length = spec.n)
    {path : Fin params.h → List Byte} (hpath : ∀ l, (path l).length = spec.n)
    (k : ℕ) (hk : k ≤ params.h) :
    (xmssClimb spec params seed layer tree idx leaf path k hk).length = spec.n := by
  induction k with
  | zero => exact hleaf
  | succ l ih =>
    simp only [xmssClimb]
    split_ifs
    · exact randHash_length spec (ih (by omega)) (hpath _) hs _
    · exact randHash_length spec (hpath _) (ih (by omega)) hs _

private theorem xmssNode_congr_pos (spec : XMSSHashSpec) (params : XMSSParams) (seed : List Byte)
    (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64)) (leaves : Fin (2 ^ params.h) → List Byte)
    (level : ℕ) {p₁ p₂ : ℕ} (hp : p₁ = p₂) (hle : level ≤ params.h)
    (h₁ : p₁ < 2 ^ (params.h - level)) (h₂ : p₂ < 2 ^ (params.h - level)) :
    xmssNode spec params seed layer tree leaves level p₁ hle h₁ =
      xmssNode spec params seed layer tree leaves level p₂ hle h₂ := by
  subst hp; rfl

private theorem xmssClimb_authPath (spec : XMSSHashSpec) (params : XMSSParams) (seed : List Byte)
    (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64)) (leaves : Fin (2 ^ params.h) → List Byte)
    (idx : Fin (2 ^ params.h)) (k : ℕ) (hk : k ≤ params.h) :
    xmssClimb spec params seed layer tree idx (leaves idx)
      (xmssAuthPath spec params seed layer tree leaves idx) k hk =
      xmssNode spec params seed layer tree leaves k (idx.val / 2 ^ k) hk
        (div_two_pow_lt idx.isLt) := by
  induction k with
  | zero => simp only [xmssClimb, xmssNode, Nat.pow_zero, Nat.div_one]
  | succ l ih =>
    simp only [xmssClimb, xmssNode, xmssAuthPath]
    rw [ih (by omega)]
    exact merkle_parity_step (h := params.h) (l := l) (by omega) idx.isLt
      (fun pos hp => xmssNode spec params seed layer tree leaves l pos (by omega) hp)
      (fun a b => randHash spec a b seed (xmssTreeADRS layer tree l (idx.val / 2 ^ (l + 1))))

/-- **XMSS Merkle authentication path completeness**: climbing from any honest L-tree leaf
`leaves idx` along `xmssAuthPath` recovers `xmssTreeRoot`. -/
theorem xmssRootFromLeaf_authPath (spec : XMSSHashSpec) (params : XMSSParams) (seed : List Byte)
    (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64)) (leaves : Fin (2 ^ params.h) → List Byte)
    (idx : Fin (2 ^ params.h)) :
    xmssRootFromLeaf spec params seed layer tree idx (leaves idx)
      (xmssAuthPath spec params seed layer tree leaves idx) =
      xmssTreeRoot spec params seed layer tree leaves := by
  have h := xmssClimb_authPath spec params seed layer tree leaves idx params.h (le_refl _)
  have hzero : idx.val / 2 ^ params.h = 0 := Nat.div_eq_of_lt idx.isLt
  simpa only [xmssRootFromLeaf, xmssTreeRoot] using
    h.trans (xmssNode_congr_pos spec params seed layer tree leaves params.h hzero _ _ _)

private def findXMSSClimbCollision (spec : XMSSHashSpec) (params : XMSSParams) (seed : List Byte)
    (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64)) (leaves : Fin (2 ^ params.h) → List Byte)
    (idx : Fin (2 ^ params.h)) (leaf : List Byte) (path : Fin params.h → List Byte) :
    (k : ℕ) → k ≤ params.h → XMSSCollision
  | 0, _ => ⟨false, xmssTreeADRS layer tree 0 0, [], [], [], []⟩
  | l + 1, hle =>
      let curL := xmssClimb spec params seed layer tree idx leaf path l (by omega)
      let honL := xmssNode spec params seed layer tree leaves l (idx.val / 2 ^ l) (by omega)
        (div_two_pow_lt idx.isLt)
      if curL = honL then
        findXMSSClimbCollision spec params seed layer tree leaves idx leaf path l (by omega)
      else
        let parentPos := idx.val / 2 ^ (l + 1)
        let adrs := xmssTreeADRS layer tree l parentPos
        let sib := path ⟨l, by omega⟩
        let honSib := xmssAuthPath spec params seed layer tree leaves idx ⟨l, by omega⟩
        if (idx.val / 2 ^ l) % 2 = 0 then ⟨false, adrs, curL, sib, honL, honSib⟩
        else ⟨false, adrs, sib, curL, honSib, honL⟩

private theorem findXMSSClimbCollision_spec (spec : XMSSHashSpec) (params : XMSSParams)
    {seed : List Byte} (hs : seed.length = spec.n)
    (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    {leaves : Fin (2 ^ params.h) → List Byte} (hlv : ∀ u, (leaves u).length = spec.n)
    (idx : Fin (2 ^ params.h)) {leaf : List Byte} (hleaf : leaf.length = spec.n)
    {path : Fin params.h → List Byte} (hpath : ∀ l, (path l).length = spec.n)
    (k : ℕ) (hk : k ≤ params.h) (hdiff0 : leaf ≠ leaves idx)
    (hsame : xmssClimb spec params seed layer tree idx leaf path k hk =
      xmssNode spec params seed layer tree leaves k (idx.val / 2 ^ k) hk
        (div_two_pow_lt idx.isLt)) :
    (findXMSSClimbCollision spec params seed layer tree leaves idx leaf path k hk).wins spec seed =
      true := by
  induction k with
  | zero =>
    exact absurd (by simpa only [xmssClimb, xmssNode, Nat.pow_zero, Nat.div_one] using hsame) hdiff0
  | succ l ih =>
    simp only [findXMSSClimbCollision]
    set curL := xmssClimb spec params seed layer tree idx leaf path l (by omega)
    set honL := xmssNode spec params seed layer tree leaves l (idx.val / 2 ^ l) (by omega)
      (div_two_pow_lt idx.isLt)
    by_cases hcur : curL = honL
    · simp only [hcur, ↓reduceIte]
      exact ih (by omega) hcur
    · simp only [hcur, ↓reduceIte]
      have hhonStep := xmssClimb_authPath spec params seed layer tree leaves idx (l + 1) hk
      simp only [xmssClimb] at hhonStep hsame
      rw [xmssClimb_authPath spec params seed layer tree leaves idx l (by omega)] at hhonStep
      have hcurLen := xmssClimb_length spec params hs layer tree idx hleaf hpath l (by omega)
      have hhonLen := xmssNode_length spec params hs layer tree hlv l (idx.val / 2 ^ l) (by omega)
        (div_two_pow_lt idx.isLt)
      have hhonSibLen :
          (xmssAuthPath spec params seed layer tree leaves idx ⟨l, by omega⟩).length = spec.n :=
        xmssNode_length spec params hs layer tree hlv ..
      by_cases heven : (idx.val / 2 ^ l) % 2 = 0 <;>
        simp only [heven, ↓reduceIte, XMSSCollision.wins, Bool.false_eq_true,
          decide_eq_true_eq] at hsame hhonStep ⊢
      · exact ⟨fun h => hcur (Prod.mk.inj h).1, hcurLen, hpath _, hhonLen, hhonSibLen,
          hsame.trans hhonStep.symm⟩
      · exact ⟨fun h => hcur (Prod.mk.inj h).2, hpath _, hcurLen, hhonSibLen, hhonLen,
          hsame.trans hhonStep.symm⟩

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
    findXMSSClimbCollision spec params seed layer tree leaves idx candLeaf path params.h (le_refl _)

/-- **XMSS L-tree + Merkle binding**: any distinct WOTS+ public key `candPK ≠ honestPKs idx` whose
L-tree leaf and authentication path reconstruct `xmssTreeRoot` yields a valid `randHash`
collision. -/
theorem extractXMSSNodeCollision_spec (spec : XMSSHashSpec) (params : XMSSParams)
    {seed : List Byte} (hs : seed.length = spec.n)
    (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    {honestPKs : Fin (2 ^ params.h) → Fin params.wots.len → List Byte}
    (hhon : ∀ u i, (honestPKs u i).length = spec.n)
    (idx : Fin (2 ^ params.h)) {candPK : Fin params.wots.len → List Byte}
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
  set ltADRS := ADRS.ltree layer tree ⟨idx.val, lt_trans idx.isLt params.h_lt⟩ 0 0 0
  set leaves : Fin (2 ^ params.h) → List Byte := fun u =>
    ltree spec params.wots (honestPKs u) seed
      (ADRS.ltree layer tree ⟨u.val, lt_trans u.isLt params.h_lt⟩ 0 0 0)
  unfold extractXMSSNodeCollision
  by_cases hleaf : ltree spec params.wots candPK seed ltADRS = leaves idx
  · dsimp only [ltADRS, leaves] at hleaf ⊢
    simp only [hleaf, ↓reduceIte]
    exact extractLTreeCollision_spec spec params.wots hcand (hhon idx) hs _ hne hleaf
  · dsimp only [ltADRS, leaves] at hleaf ⊢
    simp only [hleaf, ↓reduceIte]
    have hlv : ∀ u, (leaves u).length = spec.n :=
      fun u => ltree_length spec params.wots (hhon u) hs _
    have hcLen : (ltree spec params.wots candPK seed ltADRS).length = spec.n :=
      ltree_length spec params.wots hcand hs _
    have hzero : idx.val / 2 ^ params.h = 0 := Nat.div_eq_of_lt idx.isLt
    have hsame : xmssClimb spec params seed layer tree idx
        (ltree spec params.wots candPK seed ltADRS) path params.h (le_refl _) =
        xmssNode spec params seed layer tree leaves params.h (idx.val / 2 ^ params.h)
          (le_refl _) (div_two_pow_lt idx.isLt) := by
      simpa only [xmssRootFromLeaf, xmssTreeRoot] using
        hroot.trans (xmssNode_congr_pos spec params seed layer tree leaves params.h
          hzero.symm _ _ _)
    exact findXMSSClimbCollision_spec spec params hs layer tree hlv idx hcLen hpath params.h
      (le_refl _) hleaf hsame

/-! ### 2. Stateful XMSS signer, seed derivation, completeness, and `XMSS^MT` -/

/-- RFC 8391 Section 4.1.7 XMSS public key `(root, SEED)`. -/
@[ext]
structure XMSSPublicKey where
  /-- `n`-byte Merkle root. -/
  root : List Byte
  /-- `n`-byte public seed `SEED`. -/
  seed : List Byte
  deriving DecidableEq

/-- RFC 8391 Section 4.1.9 reduced XMSS tree signature `(wotsSig, authPath)` (reused by both
single-tree `XMSS` and multi-tree `XMSS^MT`). -/
structure ReducedXMSSSig (params : XMSSParams) where
  /-- WOTS+ signature (`len` blocks of `n` bytes). -/
  wotsSig : Fin params.wots.len → List Byte
  /-- Authentication path (`h` blocks of `n` bytes). -/
  authPath : Fin params.h → List Byte

/-- RFC 8391 Section 4.1.9 XMSS signature `(idx, r, sig_ots, auth)`. -/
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
theorem xmssRootFromSig_congr_digest (spec : XMSSHashSpec) (params : XMSSParams)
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
theorem xmssSign_exhausted (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (sk : XMSSSecretKey params) (msg : List Byte) (hexh : 2 ^ params.h ≤ sk.idx) :
    xmssSign spec params hspec layer tree sk msg = none := by
  have hnot : ¬ sk.idx < 2 ^ params.h := by omega
  simp only [xmssSign, hnot, ↓reduceDIte]

/-- **XMSS monotonic state update**: whenever `sk.idx < 2 ^ params.h`, signing succeeds at leaf
`idx = sk.idx` and advances `idx ↦ sk.idx + 1`. -/
theorem xmssSign_idx_succ (spec : XMSSHashSpec) (params : XMSSParams)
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

/-- **XMSS honest completeness**: for every secret key with `sk.idx < 2 ^ params.h` and arbitrary
message `msg`, `xmssSign` returns a signature accepted by `xmssVerify` under `xmssGenPK`. -/
theorem xmssVerify_xmssSign (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (sk : XMSSSecretKey params) (msg : List Byte) (hq : sk.idx < 2 ^ params.h) :
    ∃ sig sk', xmssSign spec params hspec layer tree sk msg = some (sig, sk') ∧
      sk'.idx = sk.idx + 1 ∧
      xmssVerify spec params hspec layer tree
        (xmssGenPK spec params layer tree sk.seed.toList sk.leafSKs) msg sig = true := by
  unfold xmssSign
  simp only [hq, ↓reduceDIte]
  refine ⟨_, _, rfl, rfl, ?_⟩
  have hrootLen :=
    xmssGenPK_root_length spec params hspec layer tree (FixedBytes.length_toList sk.seed) sk.leafSKs
  have hrLen : (spec.prf sk.skPRF.toList (natToFixedBytesBE 32 sk.idx).toList).length =
      params.wots.n :=
    (spec.prf_length _ _ (by rw [FixedBytes.length_toList, hspec])
      (FixedBytes.length_toList _)).trans hspec
  have hlen : (spec.prf sk.skPRF.toList (natToFixedBytesBE 32 sk.idx).toList).length =
      params.wots.n ∧
      (xmssGenPK spec params layer tree sk.seed.toList sk.leafSKs).root.length = params.wots.n ∧
      (xmssGenPK spec params layer tree sk.seed.toList sk.leafSKs).seed.length = params.wots.n :=
    ⟨hrLen, hrootLen, FixedBytes.length_toList _⟩
  simp only [xmssVerify, hq, hlen, ↓reduceDIte]
  refine decide_eq_true ⟨fun i =>
      xmssTreeSig_wotsSig_length spec params hspec layer tree (FixedBytes.length_toList _)
        sk.leafSKs ⟨sk.idx, hq⟩ _ i,
    fun l => xmssTreeSig_authPath_length spec params hspec layer tree (FixedBytes.length_toList _)
      sk.leafSKs ⟨sk.idx, hq⟩ _ l,
    xmssRootFromSig_xmssTreeSig spec params layer tree sk.seed.toList
      sk.leafSKs ⟨sk.idx, hq⟩ _⟩

/-- Deterministic RFC 8391 Section 4.2 per-layer leaf index extracted from `globalIdx`:
`idx_leaf(l) = (globalIdx / 2 ^ (l * h)) mod 2 ^ h`. -/
@[expose] def xmssmtLeafIdx (params : XMSSParams) {extraLayers : ℕ} (globalIdx : ℕ)
    (l : Fin (extraLayers + 1)) : Fin (2 ^ params.h) :=
  ⟨(globalIdx / 2 ^ (l.val * params.h)) % 2 ^ params.h, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-- Deterministic RFC 8391 Section 4.2 per-layer tree address extracted from `globalIdx`:
`idx_tree(l) = globalIdx / 2 ^ ((l + 1) * h)` (reduced modulo `2 ^ 64`). -/
@[expose] def xmssmtTreeAddr (params : XMSSParams) {extraLayers : ℕ} (globalIdx : ℕ)
    (l : Fin (extraLayers + 1)) : Fin (2 ^ 64) :=
  Fin.ofNat (2 ^ 64) (globalIdx / 2 ^ ((l.val + 1) * params.h))

/-- For any valid hypertree index `globalIdx < 2 ^ ((extraLayers + 1) * h)`, the top-layer tree
address is fixed to `0` (RFC 8391 Section 4.2). -/
theorem xmssmtTreeAddr_top (params : XMSSParams) (extraLayers globalIdx : ℕ)
    (hidx : globalIdx < 2 ^ ((extraLayers + 1) * params.h)) :
    xmssmtTreeAddr params globalIdx ⟨extraLayers, Nat.lt_succ_self _⟩ = 0 := by
  simp only [xmssmtTreeAddr, Nat.div_eq_of_lt hidx]
  rfl

/-- RFC 8391 Section 4.2 `XMSS^MT` signature across `d = extraLayers + 1` hypertree layers:
a per-message randomizer `r` and `d` reduced XMSS signatures chaining from the message digest at
layer `0` up to the single top-level root at layer `extraLayers` (`tree = 0`). Per-layer leaf
indices and tree addresses are derived deterministically from `globalIdx`. -/
structure XMSSMTSignature (params : XMSSParams) (extraLayers : ℕ) where
  /-- `n`-byte message randomizer `r`. -/
  r : List Byte
  /-- Reduced XMSS signature at each layer `l`. -/
  layerSig : Fin (extraLayers + 1) → ReducedXMSSSig params

/-- Reconstruct the top-level `XMSS^MT` root by verifying and climbing `k + 1` layers bottom-up
using deterministic `xmssmtTreeAddr` and `xmssmtLeafIdx` derived from `globalIdx` (RFC 8391
Algorithm 17), returning `none` if an intermediate root does not have length `n`. -/
@[expose] def xmssmtClimbRoot (spec : XMSSHashSpec) (params : XMSSParams)
    (extraLayers : ℕ) (seed : List Byte) (globalIdx : ℕ)
    (sig : XMSSMTSignature params extraLayers)
    (digest : List Byte) (hd : digest.length = params.wots.n) :
    (k : ℕ) → k ≤ extraLayers → Option (List Byte)
  | 0, _ =>
      let l0 : Fin (extraLayers + 1) := ⟨0, Nat.zero_lt_succ _⟩
      some (xmssRootFromSig spec params (Fin.ofNat (2 ^ 32) 0)
        (xmssmtTreeAddr params globalIdx l0) (xmssmtLeafIdx params globalIdx l0)
        digest hd (sig.layerSig l0) seed)
  | l + 1, hle =>
      match xmssmtClimbRoot spec params extraLayers seed globalIdx sig digest hd l (by omega) with
      | none => none
      | some childRoot =>
          if hcr : childRoot.length = params.wots.n then
            let lFin : Fin (extraLayers + 1) := ⟨l + 1, by omega⟩
            some (xmssRootFromSig spec params (Fin.ofNat (2 ^ 32) (l + 1))
              (xmssmtTreeAddr params globalIdx lFin) (xmssmtLeafIdx params globalIdx lFin)
              childRoot hcr (sig.layerSig lFin) seed)
          else none

/-- RFC 8391 Algorithm 17 `XMSS^MT` verification over `extraLayers + 1` hypertree layers:
enforces `globalIdx < 2 ^ ((extraLayers + 1) * h)` (fixing top `treeAddr = 0`), checks `n`-byte
lengths on `r`, `pk`, and every layer's WOTS+ signature and authentication path, and compares the
climbed top root against `pk.root`. Note that `xmssmtTreeAddr` reduces per-layer tree indices
modulo `2 ^ 64` (lossless whenever `extraLayers * params.h ≤ 64`, covering RFC 8391's
`h_total ≤ 60`). -/
@[expose] def xmssmtVerify (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (extraLayers : ℕ) (pk : XMSSPublicKey)
    (globalIdx : ℕ) (msg : List Byte) (sig : XMSSMTSignature params extraLayers) : Bool :=
  if _ : globalIdx < 2 ^ ((extraLayers + 1) * params.h) then
    if hlen : sig.r.length = params.wots.n ∧ pk.root.length = params.wots.n ∧
        pk.seed.length = params.wots.n then
      let digest := xmssMessageDigest spec params sig.r pk.root globalIdx msg
      have hd : digest.length = params.wots.n :=
        (xmssMessageDigest_length spec params hspec hlen.1 hlen.2.1 globalIdx msg).trans hspec
      match xmssmtClimbRoot spec params extraLayers pk.seed globalIdx sig digest hd extraLayers
          (le_refl _) with
      | some topRoot =>
          decide ((∀ l i, ((sig.layerSig l).wotsSig i).length = params.wots.n) ∧
            (∀ l j, ((sig.layerSig l).authPath j).length = params.wots.n) ∧
            topRoot = pk.root)
      | none => false
    else false
  else false

/-- Construct an `XMSS^MT` signature across `extraLayers + 1` hypertree layers from per-layer
leaf secret-key tables, deriving each layer's tree address (`mod 2 ^ 64`, lossless whenever
`extraLayers * params.h ≤ 64`, covering RFC 8391's `h_total ≤ 60`) and leaf index deterministically
from `globalIdx` (RFC 8391 Algorithm 16). -/
@[expose] def xmssmtSign (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (extraLayers : ℕ) (seed : FixedBytes params.wots.n)
    (r : FixedBytes params.wots.n) (globalIdx : ℕ)
    (layerSKs : Fin (extraLayers + 1) → Fin (2 ^ params.h) → Fin params.wots.len →
      FixedBytes params.wots.n)
    (msg : List Byte) : XMSSMTSignature params extraLayers :=
  let topFin : Fin (extraLayers + 1) := ⟨extraLayers, Nat.lt_succ_self _⟩
  let topRoot := (xmssGenPK spec params (Fin.ofNat (2 ^ 32) extraLayers) 0
    seed.toList (layerSKs topFin)).root
  have htopLen : topRoot.length = params.wots.n :=
    xmssGenPK_root_length spec params hspec _ _ (FixedBytes.length_toList _) (layerSKs topFin)
  have hlenGen : ∀ l : Fin (extraLayers + 1),
      (xmssGenPK spec params (Fin.ofNat (2 ^ 32) l.val) (xmssmtTreeAddr params globalIdx l)
        seed.toList (layerSKs l)).root.length = params.wots.n := fun l =>
    xmssGenPK_root_length spec params hspec _ _ (FixedBytes.length_toList _) (layerSKs l)
  let digest := xmssMessageDigest spec params r.toList topRoot globalIdx msg
  have hd : digest.length = params.wots.n :=
    (xmssMessageDigest_length spec params hspec (FixedBytes.length_toList r) htopLen
      globalIdx msg).trans hspec
  let sigs : Fin (extraLayers + 1) → ReducedXMSSSig params := fun l =>
    if hl : l.val = 0 then
      xmssTreeSig spec params (Fin.ofNat (2 ^ 32) 0) (xmssmtTreeAddr params globalIdx l)
        seed.toList (layerSKs l) (xmssmtLeafIdx params globalIdx l) digest hd
    else
      let prev : Fin (extraLayers + 1) := ⟨l.val - 1, by omega⟩
      let childRoot := (xmssGenPK spec params (Fin.ofNat (2 ^ 32) prev.val)
        (xmssmtTreeAddr params globalIdx prev) seed.toList (layerSKs prev)).root
      xmssTreeSig spec params (Fin.ofNat (2 ^ 32) l.val) (xmssmtTreeAddr params globalIdx l)
        seed.toList (layerSKs l) (xmssmtLeafIdx params globalIdx l) childRoot (hlenGen prev)
  ⟨r.toList, sigs⟩

/-- **XMSS^MT multi-tree completeness (RFC 8391 Section 4.2)**: for any valid hypertree index
`globalIdx < 2 ^ ((extraLayers + 1) * params.h)`, climbing all `extraLayers + 1` layers of
`xmssmtSign` recovers the top-level root (`tree = 0`) and passes `xmssmtVerify`. -/
theorem xmssmtVerify_xmssmtSign (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (extraLayers : ℕ) (seed r : FixedBytes params.wots.n)
    (globalIdx : ℕ) (hidx : globalIdx < 2 ^ ((extraLayers + 1) * params.h))
    (layerSKs : Fin (extraLayers + 1) → Fin (2 ^ params.h) → Fin params.wots.len →
      FixedBytes params.wots.n)
    (msg : List Byte) :
    let topFin : Fin (extraLayers + 1) := ⟨extraLayers, Nat.lt_succ_self _⟩
    let pk := xmssGenPK spec params (Fin.ofNat (2 ^ 32) extraLayers) 0
      seed.toList (layerSKs topFin)
    xmssmtVerify spec params hspec extraLayers pk globalIdx msg
      (xmssmtSign spec params hspec extraLayers seed r globalIdx layerSKs msg) = true := by
  let topFin : Fin (extraLayers + 1) := ⟨extraLayers, Nat.lt_succ_self _⟩
  let pk := xmssGenPK spec params (Fin.ofNat (2 ^ 32) extraLayers) 0 seed.toList (layerSKs topFin)
  let sig := xmssmtSign spec params hspec extraLayers seed r globalIdx layerSKs msg
  have htopLen : pk.root.length = params.wots.n :=
    xmssGenPK_root_length spec params hspec _ _ (FixedBytes.length_toList _) (layerSKs topFin)
  have hlen : sig.r.length = params.wots.n ∧ pk.root.length = params.wots.n ∧
      pk.seed.length = params.wots.n :=
    ⟨FixedBytes.length_toList r, htopLen, FixedBytes.length_toList seed⟩
  have hclimb : ∀ (k : ℕ) (hk : k ≤ extraLayers) (digest : List Byte)
      (hd : digest.length = params.wots.n),
      digest = xmssMessageDigest spec params r.toList pk.root globalIdx msg →
      xmssmtClimbRoot spec params extraLayers pk.seed globalIdx sig digest hd k hk =
        some (xmssGenPK spec params (Fin.ofNat (2 ^ 32) k)
          (xmssmtTreeAddr params globalIdx (⟨k, by omega⟩ : Fin (extraLayers + 1)))
          seed.toList (layerSKs ⟨k, by omega⟩)).root := by
    intro k hk digest hd hdig
    induction k with
    | zero =>
      simp only [xmssmtClimbRoot, sig, xmssmtSign, ↓reduceDIte]
      subst hdig
      exact congrArg some (xmssRootFromSig_xmssTreeSig spec params _ _ seed.toList _ _ _)
    | succ l ih =>
      simp only [xmssmtClimbRoot]
      rw [ih (by omega)]
      have hcr : (xmssGenPK spec params (Fin.ofNat (2 ^ 32) l)
          (xmssmtTreeAddr params globalIdx (⟨l, by omega⟩ : Fin (extraLayers + 1)))
          seed.toList (layerSKs ⟨l, by omega⟩)).root.length = params.wots.n :=
        xmssGenPK_root_length spec params hspec _ _ (FixedBytes.length_toList _) _
      have hne0 : (⟨l + 1, by omega⟩ : Fin (extraLayers + 1)).val ≠ 0 := by simp
      simp only [hcr, sig, xmssmtSign, hne0, ↓reduceDIte]
      exact congrArg some (xmssRootFromSig_xmssTreeSig spec params _ _ seed.toList _ _ _)
  dsimp only [sig, pk, topFin] at hlen hclimb
  simp only [xmssmtVerify, hidx, hlen, and_self, ↓reduceDIte]
  have htop := hclimb extraLayers (le_refl _) _
    ((xmssMessageDigest_length spec params hspec hlen.1 hlen.2.1 globalIdx msg).trans hspec) rfl
  rw [xmssmtTreeAddr_top params extraLayers globalIdx hidx] at htop
  rw [htop]
  refine decide_eq_true ⟨fun l i => ?_, fun l j => ?_, rfl⟩
  · simp only [xmssmtSign]
    split_ifs <;> exact xmssTreeSig_wotsSig_length spec params hspec _ _
      (FixedBytes.length_toList _) _ _ _ i
  · simp only [xmssmtSign]
    split_ifs <;> exact xmssTreeSig_authPath_length spec params hspec _ _
      (FixedBytes.length_toList _) _ _ _ j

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

/-- Full message-level stateful XMSS leaf-reuse experiment: the signer signs two chosen messages
`m₀, m₁` reusing the SAME leaf `idx` (hence the same `r = PRF(SK_PRF, toByte(idx, 32))`), and the
attacker outputs a full `XMSSSignature` on a fresh message `m* ∉ {m₀, m₁}` verified by
`xmssVerify`. -/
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

/-- Explicit full-XMSS leaf-reuse forger reusing leaf `idx` and `r = sig₀.r`: recovers `leafSKs
idx` from `(sig₀, sig₁)`, computes `M'* = H_msg(r || root || toByte(idx, n), mStar)`, signs `M'*`
with the recovered WOTS+ secret key, and reuses `sig₀.treeSig.authPath`. -/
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

/-- **Checked full-XMSS stateful leaf-reuse attack witness**: whenever an XMSS signer reuses leaf
`idx` on two messages `m₀, m₁` whose randomized digests hit `zeroMsg` and `maxMsg`,
`xmssFullLeafReuseForger` deterministically forges a valid full `XMSSSignature` accepted by
`xmssVerify` on ANY fresh message `mStar ∉ {m₀, m₁}` with exact `Game.succProbability = 1` and
`Game.advantage = 1` against `PMF.pure false`. -/
theorem xmss_leaf_reuse_attack_advantage_one (spec : XMSSHashSpec) (params : XMSSParams)
    (hspec : spec.n = params.wots.n) (layer : Fin (2 ^ 32)) (tree : Fin (2 ^ 64))
    (idx : Fin (2 ^ params.h)) (m₀ m₁ mStar : List Byte)
    (hne₀ : mStar ≠ m₀) (hne₁ : mStar ≠ m₁)
    (hm₀ : ∀ key, key.length = 3 * spec.n → spec.hMsg key m₀ = zeroMsg params.wots.n)
    (hm₁ : ∀ key, key.length = 3 * spec.n → spec.hMsg key m₁ = maxMsg params.wots.n) :
    Game.succProbability (xmssFullLeafReuseGame spec params hspec layer tree idx m₀ m₁ mStar
        (xmssFullLeafReuseForger spec params hspec layer tree idx mStar)) = 1 ∧
      Game.advantage (xmssFullLeafReuseGame spec params hspec layer tree idx m₀ m₁ mStar
        (xmssFullLeafReuseForger spec params hspec layer tree idx mStar)) (PMF.pure false) = 1 := by
  have hone :
      xmssFullLeafReuseGame spec params hspec layer tree idx m₀ m₁ mStar
          (xmssFullLeafReuseForger spec params hspec layer tree idx mStar) = PMF.pure true := by
    simp only [xmssFullLeafReuseGame, ProbComp.eval_bind]
    refine (PMF.bind_congr_on_support _ _ _ fun seed _ => ?_).trans
      (PMF.bind_const _ (PMF.pure true))
    refine (PMF.bind_congr_on_support _ _ _ fun skPRF _ => ?_).trans
      (PMF.bind_const _ (PMF.pure true))
    refine (PMF.bind_congr_on_support _ _ _ fun leafSKs _ => ?_).trans
      (PMF.bind_const _ (PMF.pure true))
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
    have hd₀ : xmssMessageDigest spec params r pk.root idx.val m₀ = zeroMsg params.wots.n :=
      hm₀ _ hkeyLen
    have hd₁ : xmssMessageDigest spec params r pk.root idx.val m₁ = maxMsg params.wots.n :=
      hm₁ _ hkeyLen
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
    have h0 := hsig m₀ _ (zeroMsg_length params.wots.n) hd₀
    have h1 := hsig m₁ _ (maxMsg_length params.wots.n) hd₁
    have hrec := wotsRecoverSK_zero_max spec.toWOTSHashSpec params.wots
      (toByteListVec (leafSKs idx)) seed.toList
      (ADRS.ots layer tree ⟨idx.val, lt_trans idx.isLt params.h_lt⟩ 0 0 0)
    have hlen3 : r.length = params.wots.n ∧ pk.root.length = params.wots.n ∧
        pk.seed.length = params.wots.n := ⟨hrLen, hrootLen, FixedBytes.length_toList _⟩
    have hneD : decide (mStar ≠ m₀ ∧ mStar ≠ m₁) = true := decide_eq_true ⟨hne₀, hne₁⟩
    have hdStar : (xmssMessageDigest spec params r pk.root idx.val mStar).length = params.wots.n :=
      (xmssMessageDigest_length spec params hspec hrLen hrootLen idx.val mStar).trans hspec
    dsimp only [pk, r] at h0 h1 hlen3 hdStar
    simp only [hneD, Bool.true_and, xmssTreeSig, h0, h1, hrec]
    refine congrArg PMF.pure ?_
    simp only [xmssVerify, idx.isLt, hlen3, ↓reduceDIte]
    exact decide_eq_true ⟨fun i =>
        xmssTreeSig_wotsSig_length spec params hspec layer tree (FixedBytes.length_toList _)
          leafSKs idx hdStar i,
      fun l => xmssTreeSig_authPath_length spec params hspec layer tree (FixedBytes.length_toList _)
        leafSKs idx hdStar l,
      xmssRootFromSig_xmssTreeSig spec params layer tree seed.toList leafSKs idx hdStar⟩
  exact ⟨by simp only [Game.succProbability, hone, PMF.pure_apply, ↓reduceIte,
      ENNReal.toNNReal_one],
    by simp only [Game.advantage_pure_false, Game.succProbability, hone, PMF.pure_apply, ↓reduceIte,
      ENNReal.toNNReal_one]⟩

/-- Non-vacuity witness showing the hypotheses of `xmss_leaf_reuse_attack_advantage_one` are
jointly satisfiable on RFC 8391 `XMSS-SHA2_10_256` (`n = 32, w = 16, h = 10`). -/
private example :
    ∃ (spec : XMSSHashSpec) (hspec : spec.n = XMSSParams.sha256H10.wots.n),
      Game.succProbability (xmssFullLeafReuseGame spec XMSSParams.sha256H10 hspec 0 0 ⟨0, by decide⟩
        [0] [1] [2] (xmssFullLeafReuseForger spec XMSSParams.sha256H10 hspec 0 0 ⟨0, by decide⟩
          [2])) = 1 := by
  let spec : XMSSHashSpec := {
    n := 32
    f := fun _ _ => List.replicate 32 0
    prf := fun _ _ => List.replicate 32 0
    f_length := fun _ _ _ _ => List.length_replicate
    prf_length := fun _ _ _ _ => List.length_replicate
    h := fun _ _ => List.replicate 32 0
    h_length := fun _ _ _ _ => List.length_replicate
    hMsg := fun _ m => if m = [0] then zeroMsg 32 else if m = [1] then maxMsg 32 else freshMsg 32
    hMsg_length := fun _ m _ => by
      split_ifs <;> simp [zeroMsg, maxMsg, freshMsg]
  }
  refine ⟨spec, rfl, ?_⟩
  exact (xmss_leaf_reuse_attack_advantage_one spec XMSSParams.sha256H10 rfl 0 0 ⟨0, by decide⟩
    [0] [1] [2] (by decide) (by decide) (fun _ _ => rfl) (fun _ _ => rfl)).1

end Cslib.Crypto.Protocols.HashSig
