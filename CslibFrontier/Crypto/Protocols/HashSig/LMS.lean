/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.HashSig.LMOTS
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BindSum
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# Leighton-Micali Signatures and Hierarchical Signatures (LMS / HSS, RFC 8554 Sections 5-6)

This module formalizes the RFC 8554 stateful hash-based signature scheme `LMS` (Section 5) and
level-bound single-shot `HSS` certificate-chain verification (Section 6) on top of `LMOTS.lean`,
together with a concrete stateful `LMS` `EUF-CMA` security reduction and fixed-parameter strict-PPT
efficiency certificates:

1. **LMS 1-indexed Merkle tree and domain separation (RFC 8554 Section 5.3):** `LMSParams`,
   `lmsLeafHash` (`D_LEAF = 0x8282`), `lmsInternalHash` (`D_INTR = 0x8383`), domain-separation
   theorems (`lmsLeafHashInput_ne_internal`), recursive tree construction (`lmsNode`,
   `lmsTreeRoot`), authentication paths (`lmsAuthPath`, `lmsRootFromLeaf`), exact path
   completeness (`lmsRootFromLeaf_authPath`), and deterministic Merkle collision extraction
   (`extractLMSMerkleCollision`, `extractLMSMerkleCollision_spec`).
2. **Stateful LMS signer and level-bound single-shot HSS certification (RFC 8554 Sections 5-6):**
   `LMSSecretKey` with explicit leaf index `idx`, exhaustion guard (`lmsSign_exhausted`),
   monotonic state transition `idx ↦ idx + 1` (`lmsSign_idx_succ`), honest completeness for every
   leaf `idx < 2 ^ h` (`lmsVerify_lmsSign`), and level-bound single-shot `HSS` certificate-chain
   helpers (`HSSPublicKey` enforcing `1 ≤ levels ≤ 8`, `hssVerify` enforcing `k + 1 = pk.levels`,
   `hssSignSingleShot`, `hssVerify_hssSignSingleShot`). Note: `hssSignSingleShot` is a stateless
   single-shot helper over uniform `LMSParams` (it does not thread updated `LMSSecretKey` state,
   cache intermediate delegation signatures, or rotate exhausted child trees), and no `EUF-CMA`
   security theorem for `HSS` is claimed here.
3. **Stateful `q`-query `EUF-CMA` reduction for `LMS`:** adaptive stateful game (`lmsEufCmaGame`)
   signing sequentially on unused leaves `0, …, q - 1` (`q ≤ 2 ^ h`), explicit Merkle
   collision-resistance (`CR`) reduction (`lmsCollisionFinder`), explicit per-leaf LM-OTS reduction
   (`lmsOTSForgerAt`), concrete bounds (`lms_eufCma_bound` and end-to-end
   `lms_eufCma_concrete_bound` chaining `lmots_oneTime_eufCma_bound`), and fixed-parameter
   strict-PPT certificates (`isPPTOn_lmsCollisionFinder`, `isPPT_lmsOTSForgerAt`).

## References

* D. McGrew, M. Curcio, and S. Fluhrer, *Leighton-Micali Hash-Based Signatures*, IETF RFC 8554
  (April 2019), Sections 5 and 6.
-/

public section

namespace Cslib.Crypto.Protocols.HashSig

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. RFC 8554 Section 5 LMS Merkle tree, domain separation, and collision extraction -/

/-- RFC 8554 Section 5.1 LMS parameter set: an underlying `LMOTSParams` and tree height `h` with
`2 ^ h < 2 ^ 31` so all 1-indexed heap node numbers `1, …, 2^(h+1) - 1` fit in `u32str(r)`. -/
structure LMSParams where
  /-- Underlying LM-OTS one-time signature parameter set. -/
  ots : LMOTSParams
  /-- Merkle tree height `h` (`2 ^ h` one-time keys). -/
  h : ℕ
  /-- `2 ^ h < 2 ^ 31`, guaranteeing every 1-indexed tree node fits in 32 bits. -/
  h_lt : 2 ^ h < 2 ^ 31

namespace LMSParams

/-- Number of leaves `2 ^ h` fits strictly below `2 ^ 32`. -/
theorem two_pow_h_lt (p : LMSParams) : 2 ^ p.h < 2 ^ 32 :=
  lt_trans p.h_lt (by decide)

/-- Every 1-indexed heap node `2 ^ (h - l) + pos` (with `pos < 2 ^ (h - l)`) fits in 32 bits. -/
theorem node_lt (p : LMSParams) {l pos : ℕ} (hpos : pos < 2 ^ (p.h - l)) :
    2 ^ (p.h - l) + pos < 2 ^ 32 := by
  have hle : 2 ^ (p.h - l) ≤ 2 ^ p.h := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have hlt := p.h_lt
  omega

/-- Standard RFC 8554 Table 2 `LMS_SHA256_M32_H5` paired with `LMOTS_SHA256_N32_W4`. -/
@[expose] def sha256M32H5 : LMSParams :=
  ⟨LMOTSParams.sha256N32W4, 5, by decide⟩

/-- Standard RFC 8554 Table 2 `LMS_SHA256_M32_H10` paired with `LMOTS_SHA256_N32_W4`. -/
@[expose] def sha256M32H10 : LMSParams :=
  ⟨LMOTSParams.sha256N32W4, 10, by decide⟩

end LMSParams

private example :
    2 ^ LMSParams.sha256M32H5.h = 32 ∧ 2 ^ LMSParams.sha256M32H10.h = 1024 := by
  decide

/-- RFC 8554 Section 5.3 leaf hash preimage `I || u32str(r) || D_LEAF || OTS_PUB`. -/
@[expose] def lmsLeafHashInput (ident : List Byte) (r : Fin (2 ^ 32)) (otsPK : List Byte) :
    List Byte :=
  ident ++ u32Bytes r ++ lmsDLeaf ++ otsPK

/-- RFC 8554 Section 5.3 internal node hash preimage
`I || u32str(r) || D_INTR || left || right`. -/
@[expose] def lmsInternalHashInput (ident : List Byte) (r : Fin (2 ^ 32))
    (left right : List Byte) : List Byte :=
  ident ++ u32Bytes r ++ lmsDIntr ++ left ++ right

/-- RFC 8554 Section 5.3 leaf hash `T[r] = H(I || u32str(r) || D_LEAF || OTS_PUB)`. -/
@[expose] def lmsLeafHash (spec : LMOTSHashSpec) (ident : List Byte) (r : Fin (2 ^ 32))
    (otsPK : List Byte) : List Byte :=
  spec.h (lmsLeafHashInput ident r otsPK)

/-- RFC 8554 Section 5.3 internal node hash
`T[r] = H(I || u32str(r) || D_INTR || left || right)`. -/
@[expose] def lmsInternalHash (spec : LMOTSHashSpec) (ident : List Byte) (r : Fin (2 ^ 32))
    (left right : List Byte) : List Byte :=
  spec.h (lmsInternalHashInput ident r left right)

/-- **LMS leaf vs. internal domain separation**: on equal-length identifiers `I₁`, `I₂` (in
particular, 16-byte RFC 8554 identifiers), leaf hash inputs (`D_LEAF = 0x8282`) are disjoint from
internal node hash inputs (`D_INTR = 0x8383`). -/
theorem lmsLeafHashInput_ne_internal {ident₁ ident₂ otsPK left right : List Byte}
    (hI : ident₁.length = ident₂.length) (r₁ r₂ : Fin (2 ^ 32)) :
    lmsLeafHashInput ident₁ r₁ otsPK ≠ lmsInternalHashInput ident₂ r₂ left right := by
  intro h
  unfold lmsLeafHashInput lmsInternalHashInput at h
  have htake := congrArg (List.take (ident₁.length + 6)) h
  have h1 : (ident₁ ++ u32Bytes r₁ ++ lmsDLeaf).length = ident₁.length + 6 := by
    simp [lmsDLeaf]
  have h2 : (ident₂ ++ u32Bytes r₂ ++ lmsDIntr).length = ident₁.length + 6 := by
    simp [hI, lmsDIntr]
  rw [List.append_assoc (ident₂ ++ u32Bytes r₂ ++ lmsDIntr),
    List.take_left' h1, List.take_left' h2] at htake
  have hd : lmsDLeaf = lmsDIntr := (List.append_inj' htake (by simp [lmsDLeaf, lmsDIntr])).2
  exact absurd hd (by decide)

/-- Bottom-up 1-indexed LMS Merkle tree node at height `level` (`0` = leaves, `h` = root) and
0-based horizontal index `pos < 2 ^ (h - level)`, carrying RFC 8554 node number
`r = 2 ^ (h - level) + pos`. -/
@[expose] def lmsNode (spec : LMOTSHashSpec) (params : LMSParams) (ident : List Byte)
    (leaves : Fin (2 ^ params.h) → List Byte) :
    (level : ℕ) → (pos : ℕ) → level ≤ params.h → pos < 2 ^ (params.h - level) → List Byte :=
  merkleNode params.h
    (fun l p _ hp => lmsInternalHash spec ident ⟨2 ^ (params.h - (l + 1)) + p, params.node_lt hp⟩)
    (fun u => lmsLeafHash spec ident ⟨2 ^ params.h + u.val, params.node_lt (l := 0) (by simp)⟩
      (leaves u))

/-- Every LMS Merkle tree node has exact byte length `spec.n`. -/
@[simp, scoped grind =] theorem lmsNode_length (spec : LMOTSHashSpec) (params : LMSParams)
    (ident : List Byte) (leaves : Fin (2 ^ params.h) → List Byte)
    (level pos : ℕ) (hle : level ≤ params.h) (hpos : pos < 2 ^ (params.h - level)) :
    (lmsNode spec params ident leaves level pos hle hpos).length = spec.n :=
  merkleNode_inv (P := fun x : List Byte => x.length = spec.n) params.h _ _ level pos hle hpos
    (fun _ => spec.h_length _) (fun _ _ _ _ _ _ _ _ => spec.h_length _)

/-- RFC 8554 Section 5.3 LMS Merkle root `T[1]`. -/
@[expose] def lmsTreeRoot (spec : LMOTSHashSpec) (params : LMSParams) (ident : List Byte)
    (leaves : Fin (2 ^ params.h) → List Byte) : List Byte :=
  merkleTreeRoot params.h
    (fun l p _ hp => lmsInternalHash spec ident ⟨2 ^ (params.h - (l + 1)) + p, params.node_lt hp⟩)
    (fun u => lmsLeafHash spec ident ⟨2 ^ params.h + u.val, params.node_lt (l := 0) (by simp)⟩
      (leaves u))

/-- Every LMS Merkle root has exact byte length `spec.n`. -/
@[simp, scoped grind =] theorem lmsTreeRoot_length (spec : LMOTSHashSpec) (params : LMSParams)
    (ident : List Byte) (leaves : Fin (2 ^ params.h) → List Byte) :
    (lmsTreeRoot spec params ident leaves).length = spec.n :=
  lmsNode_length ..

/-- RFC 8554 Section 5.4 authentication path for leaf `q`: sibling nodes at heights
`0, …, h - 1`. -/
@[expose] def lmsAuthPath (spec : LMOTSHashSpec) (params : LMSParams) (ident : List Byte)
    (leaves : Fin (2 ^ params.h) → List Byte) (q : Fin (2 ^ params.h)) :
    Fin params.h → List Byte :=
  merkleAuthPath params.h
    (fun l p _ hp => lmsInternalHash spec ident ⟨2 ^ (params.h - (l + 1)) + p, params.node_lt hp⟩)
    (fun u => lmsLeafHash spec ident ⟨2 ^ params.h + u.val, params.node_lt (l := 0) (by simp)⟩
      (leaves u)) q

/-- Climb `k` levels up an LMS Merkle authentication path starting from leaf digest `leafHash`. -/
@[expose] def lmsClimb (spec : LMOTSHashSpec) (params : LMSParams) (ident : List Byte)
    (q : Fin (2 ^ params.h)) (leafHash : List Byte) (path : Fin params.h → List Byte) :
    (k : ℕ) → k ≤ params.h → List Byte :=
  merkleClimb params.h
    (fun l p _ hp => lmsInternalHash spec ident ⟨2 ^ (params.h - (l + 1)) + p, params.node_lt hp⟩)
    q leafHash path

/-- Reconstruct the LMS root from leaf index `q`, candidate LM-OTS public key `otsPK`, and
authentication path `path` (RFC 8554 Section 5.4.2 Algorithm 6a). -/
@[expose] def lmsRootFromLeaf (spec : LMOTSHashSpec) (params : LMSParams) (ident : List Byte)
    (q : Fin (2 ^ params.h)) (otsPK : List Byte) (path : Fin params.h → List Byte) : List Byte :=
  let leafR : Fin (2 ^ 32) :=
    ⟨2 ^ params.h + q.val, params.node_lt (l := 0) (by simp)⟩
  lmsClimb spec params ident q (lmsLeafHash spec ident leafR otsPK) path params.h (le_refl _)

/-- **LMS authentication path completeness**: climbing from any honest leaf `leaves q` along
`lmsAuthPath` recovers `lmsTreeRoot`. -/
theorem lmsRootFromLeaf_authPath (spec : LMOTSHashSpec) (params : LMSParams) (ident : List Byte)
    (leaves : Fin (2 ^ params.h) → List Byte) (q : Fin (2 ^ params.h)) :
    lmsRootFromLeaf spec params ident q (leaves q) (lmsAuthPath spec params ident leaves q) =
      lmsTreeRoot spec params ident leaves := by
  simp only [lmsRootFromLeaf, lmsClimb, lmsAuthPath, lmsTreeRoot]
  apply merkleClimb_authPath_root

/-- Deterministic LMS Merkle collision extractor: given a candidate `(q, otsPK', path)` with
`otsPK' ≠ leaves q` whose reconstructed root equals `lmsTreeRoot`, returns two distinct `spec.h`
inputs with equal digest. -/
def extractLMSMerkleCollision (spec : LMOTSHashSpec) (params : LMSParams)
    (ident : List Byte) (leaves : Fin (2 ^ params.h) → List Byte) (q : Fin (2 ^ params.h))
    (otsPK : List Byte) (path : Fin params.h → List Byte) : LMOTSHashCollision :=
  let leafR : Fin (2 ^ 32) := ⟨2 ^ params.h + q.val, params.node_lt (l := 0) (by simp)⟩
  let candLeaf := lmsLeafHash spec ident leafR otsPK
  let honLeaf := lmsLeafHash spec ident leafR (leaves q)
  if candLeaf = honLeaf then
    ⟨lmsLeafHashInput ident leafR otsPK, lmsLeafHashInput ident leafR (leaves q)⟩
  else
    match findMerkleClimbCollision params.h
        (fun l p _ hp =>
          lmsInternalHash spec ident ⟨2 ^ (params.h - (l + 1)) + p, params.node_lt hp⟩)
        (fun u => lmsLeafHash spec ident ⟨2 ^ params.h + u.val, params.node_lt (l := 0) (by simp)⟩
          (leaves u)) q candLeaf path params.h (le_refl _) with
    | none => ⟨[], []⟩
    | some w =>
        let r : Fin (2 ^ 32) := ⟨2 ^ (params.h - (w.level.val + 1)) +
          q.val / 2 ^ (w.level.val + 1), params.node_lt (div_two_pow_lt q.isLt)⟩
        ⟨lmsInternalHashInput ident r w.candLeft w.candRight,
          lmsInternalHashInput ident r w.honLeft w.honRight⟩

/-- **LMS Merkle binding / collision extraction**: any forged leaf opening `(q, otsPK, path)` with
`otsPK ≠ leaves q` that reconstructs `lmsTreeRoot` yields an explicit `spec.h` collision. -/
theorem extractLMSMerkleCollision_spec {spec : LMOTSHashSpec} {params : LMSParams}
    {ident : List Byte} {leaves : Fin (2 ^ params.h) → List Byte} {q : Fin (2 ^ params.h)}
    {otsPK : List Byte} {path : Fin params.h → List Byte}
    (hpath : ∀ l, (path l).length = spec.n)
    (hne : otsPK ≠ leaves q)
    (hroot : lmsRootFromLeaf spec params ident q otsPK path =
      lmsTreeRoot spec params ident leaves) :
    let col := extractLMSMerkleCollision spec params ident leaves q otsPK path
    col.first ≠ col.second ∧ spec.h col.first = spec.h col.second := by
  unfold extractLMSMerkleCollision
  dsimp only
  split_ifs with hleaf
  · exact ⟨fun heq => hne (List.append_cancel_left heq), hleaf⟩
  · have hsame := hroot.trans
      (merkleNode_congr_pos params.h _ _ params.h (Nat.div_eq_of_lt q.isLt).symm _ _
        (div_two_pow_lt q.isLt))
    obtain ⟨w, hw, _, hnePair, hcol, hinv⟩ := findMerkleClimbCollision_spec params.h _ _ q _ path
      params.h (le_refl _) hleaf hsame
    have ⟨hcl, _, hhl, _⟩ := hinv (P := fun x : List Byte => x.length = spec.n)
      (fun _ => spec.h_length _) (spec.h_length _) (fun l _ => hpath l)
      (fun _ _ _ _ _ _ _ _ => spec.h_length _)
    rw [hw]
    dsimp only
    refine ⟨fun heq => hnePair ?_, hcol⟩
    unfold lmsInternalHashInput at heq
    rw [List.append_assoc (ident ++ u32Bytes _ ++ lmsDIntr),
      List.append_assoc (ident ++ u32Bytes _ ++ lmsDIntr)] at heq
    exact Prod.ext_iff.mpr
      (List.append_inj (List.append_cancel_left heq) (hcl.trans hhl.symm))

/-! ### 2. Stateful LMS signer, exhaustion guard, completeness, and HSS certification -/

/-- RFC 8554 Section 5.3 LMS public key `(I, T[1])`. -/
@[ext]
structure LMSPublicKey where
  /-- 16-byte tree identifier `I`. -/
  ident : List Byte
  /-- `n`-byte Merkle root `T[1]`. -/
  root : List Byte
  deriving DecidableEq

/-- RFC 8554 Section 5.4 LMS signature `(q, lmots_signature, path)`. -/
structure LMSSignature (params : LMSParams) where
  /-- Leaf index `q < 2 ^ h`. -/
  q : ℕ
  /-- Underlying LM-OTS signature at `(I, q)`. -/
  otsSig : LMOTSSignature params.ots
  /-- Authentication path of length `h`. -/
  authPath : Fin params.h → List Byte

/-- Explicit stateful LMS secret key tracking the next unused leaf index `idx` (strictly monotonic
`idx ↦ idx + 1`, exhausted once `idx ≥ 2 ^ h`). -/
structure LMSSecretKey (params : LMSParams) where
  /-- 16-byte tree identifier `I`. -/
  ident : FixedBytes 16
  /-- Next unused leaf index `q` (`0 ≤ idx ≤ 2 ^ h`). -/
  idx : ℕ
  /-- Per-leaf LM-OTS secret keys (`2 ^ h` keys of `p` `n`-byte chains each). -/
  leafSKs : Fin (2 ^ params.h) → Fin params.ots.chains → FixedBytes params.ots.n

/-- Honest vector of LM-OTS public keys `K_0, …, K_{2^h - 1}` derived from `leafSKs`. -/
@[expose] def lmsHonestLeaves (spec : LMOTSHashSpec) (params : LMSParams) (ident : List Byte)
    (leafSKs : Fin (2 ^ params.h) → Fin params.ots.chains → FixedBytes params.ots.n) :
    Fin (2 ^ params.h) → List Byte := fun q =>
  lmotsGenPK spec params.ots ident ⟨q.val, lt_trans q.isLt params.two_pow_h_lt⟩
    (toByteListVec (leafSKs q))

/-- Derive the RFC 8554 LMS public key `(I, T[1])` from `(ident, leafSKs)`. -/
@[expose] def lmsGenPK (spec : LMOTSHashSpec) (params : LMSParams) (ident : List Byte)
    (leafSKs : Fin (2 ^ params.h) → Fin params.ots.chains → FixedBytes params.ots.n) :
    LMSPublicKey :=
  ⟨ident, lmsTreeRoot spec params ident (lmsHonestLeaves spec params ident leafSKs)⟩

/-- Stateful RFC 8554 Section 5.4.1 LMS signing: returns `none` when `sk.idx ≥ 2 ^ h` (key
exhaustion), otherwise signs `msg` with leaf `q = sk.idx` and randomizer `C` and advances
`idx ↦ idx + 1`. -/
@[expose] def lmsSign (spec : LMOTSHashSpec) (params : LMSParams)
    (hspec : spec.n = params.ots.n) (sk : LMSSecretKey params) (C : FixedBytes params.ots.n)
    (msg : List Byte) : Option (LMSSignature params × LMSSecretKey params) :=
  if hq : sk.idx < 2 ^ params.h then
    let qIdx : Fin (2 ^ params.h) := ⟨sk.idx, hq⟩
    let q32 : Fin (2 ^ 32) := ⟨sk.idx, lt_trans hq params.two_pow_h_lt⟩
    let otsSig :=
      (lmotsSignFixed spec params.ots hspec sk.ident.toList q32 (sk.leafSKs qIdx) C msg).toByteSig
    let leaves := lmsHonestLeaves spec params sk.ident.toList sk.leafSKs
    let sig : LMSSignature params :=
      ⟨sk.idx, otsSig, lmsAuthPath spec params sk.ident.toList leaves qIdx⟩
    some (sig, { sk with idx := sk.idx + 1 })
  else
    none

/-- **LMS exhaustion guard**: signing fails (`none`) whenever `sk.idx ≥ 2 ^ params.h`. -/
theorem lmsSign_exhausted (spec : LMOTSHashSpec) {params : LMSParams}
    (hspec : spec.n = params.ots.n) (sk : LMSSecretKey params) (C : FixedBytes params.ots.n)
    (msg : List Byte) (hexh : 2 ^ params.h ≤ sk.idx) :
    lmsSign spec params hspec sk C msg = none := by
  have hnot : ¬ sk.idx < 2 ^ params.h := by omega
  simp only [lmsSign, hnot, ↓reduceDIte]

/-- **LMS monotonic state update**: whenever `sk.idx < 2 ^ params.h`, signing succeeds at leaf
`q = sk.idx` and advances the secret-key counter to `sk.idx + 1`. -/
theorem lmsSign_idx_succ (spec : LMOTSHashSpec) {params : LMSParams}
    (hspec : spec.n = params.ots.n) (sk : LMSSecretKey params) (C : FixedBytes params.ots.n)
    (msg : List Byte) (hq : sk.idx < 2 ^ params.h) :
    ∃ sig sk', lmsSign spec params hspec sk C msg = some (sig, sk') ∧
      sig.q = sk.idx ∧ sk'.idx = sk.idx + 1 := by
  refine ⟨⟨sk.idx,
      (lmotsSignFixed spec params.ots hspec sk.ident.toList
        ⟨sk.idx, lt_trans hq params.two_pow_h_lt⟩ (sk.leafSKs ⟨sk.idx, hq⟩) C msg).toByteSig,
      lmsAuthPath spec params sk.ident.toList
        (lmsHonestLeaves spec params sk.ident.toList sk.leafSKs) ⟨sk.idx, hq⟩⟩,
    { sk with idx := sk.idx + 1 }, ?_, rfl, rfl⟩
  simp only [lmsSign, hq, ↓reduceDIte]

/-- RFC 8554 Section 5.4.2 Algorithms 6/6a LMS signature verification, enforcing the mandatory
16-byte tree identifier `pk.ident.length = 16` and leaf bound `sig.q < 2 ^ params.h`. -/
@[expose] def lmsVerify (spec : LMOTSHashSpec) (params : LMSParams)
    (hspec : spec.n = params.ots.n) (pk : LMSPublicKey) (msg : List Byte)
    (sig : LMSSignature params) : Bool :=
  if hq : sig.q < 2 ^ params.h then
    let qIdx : Fin (2 ^ params.h) := ⟨sig.q, hq⟩
    let q32 : Fin (2 ^ 32) := ⟨sig.q, lt_trans hq params.two_pow_h_lt⟩
    let otsPK := lmotsPKFromSig spec params.ots hspec pk.ident q32 sig.otsSig msg
    decide (pk.ident.length = 16 ∧
      sig.otsSig.c.length = params.ots.n ∧
      (∀ i, (sig.otsSig.y i).length = params.ots.n) ∧
      (∀ l, (sig.authPath l).length = params.ots.n) ∧
      lmsRootFromLeaf spec params pk.ident qIdx otsPK sig.authPath = pk.root)
  else
    false

/-- **LMS 16-byte identifier check (RFC 8554 Section 5.3 / Section 5.4.2 Algorithms 6/6a)**:
`lmsVerify` rejects every `LMSPublicKey` with `pk.ident.length ≠ 16`. -/
theorem lmsVerify_eq_false_of_ident_length_ne (spec : LMOTSHashSpec) (params : LMSParams)
    (hspec : spec.n = params.ots.n) {pk : LMSPublicKey} (hident : pk.ident.length ≠ 16)
    (msg : List Byte) (sig : LMSSignature params) :
    lmsVerify spec params hspec pk msg sig = false := by
  by_cases hq : sig.q < 2 ^ params.h <;> simp [lmsVerify, hq, hident]

/-- **LMS honest completeness**: for every secret key with `sk.idx < 2 ^ params.h`, randomizer `C`,
and arbitrary message `msg`, `lmsSign` produces a signature accepted by `lmsVerify` under
`lmsGenPK`. -/
theorem lmsVerify_lmsSign (spec : LMOTSHashSpec) {params : LMSParams}
    (hspec : spec.n = params.ots.n) (sk : LMSSecretKey params) (C : FixedBytes params.ots.n)
    (msg : List Byte) (hq : sk.idx < 2 ^ params.h) :
    ∃ sig sk', lmsSign spec params hspec sk C msg = some (sig, sk') ∧
      sk'.idx = sk.idx + 1 ∧
      lmsVerify spec params hspec (lmsGenPK spec params sk.ident.toList sk.leafSKs) msg sig =
        true := by
  let qIdx : Fin (2 ^ params.h) := ⟨sk.idx, hq⟩
  let q32 : Fin (2 ^ 32) := ⟨sk.idx, lt_trans hq params.two_pow_h_lt⟩
  let otsSig :=
    (lmotsSignFixed spec params.ots hspec sk.ident.toList q32 (sk.leafSKs qIdx) C msg).toByteSig
  refine ⟨⟨sk.idx, otsSig, lmsAuthPath spec params sk.ident.toList
      (lmsHonestLeaves spec params sk.ident.toList sk.leafSKs) qIdx⟩,
    { sk with idx := sk.idx + 1 }, by simp only [lmsSign, hq, ↓reduceDIte, otsSig, qIdx, q32],
    rfl, ?_⟩
  have hotsEq : otsSig = lmotsSign spec params.ots hspec sk.ident.toList q32
      (toByteListVec (sk.leafSKs qIdx)) C.toList msg := by
    simp only [otsSig, LMOTSFixedSig.toByteSig, lmotsSignFixed, lmotsSign, toByteListVec]
    congr 1
    funext i
    exact toList_lmotsChainFixed ..
  have hpkRec : lmotsPKFromSig spec params.ots hspec sk.ident.toList q32 otsSig msg =
      lmsHonestLeaves spec params sk.ident.toList sk.leafSKs qIdx := by
    rw [hotsEq]
    have hv := lmotsVerify_lmotsSign spec params.ots hspec (FixedBytes.length_toList sk.ident) q32
      (sk := toByteListVec (sk.leafSKs qIdx)) (fun i => FixedBytes.length_toList _)
      (FixedBytes.length_toList C) msg
    simp only [lmotsVerify, decide_eq_true_eq] at hv
    exact hv.2.2.2
  simp only [lmsVerify, lmsGenPK, hq, ↓reduceDIte]
  refine decide_eq_true ⟨FixedBytes.length_toList sk.ident, FixedBytes.length_toList C,
    fun i => FixedBytes.length_toList _, fun l => (lmsNode_length ..).trans hspec, ?_⟩
  rw [hpkRec]
  exact lmsRootFromLeaf_authPath spec params sk.ident.toList
    (lmsHonestLeaves spec params sk.ident.toList sk.leafSKs) qIdx

/-- Fixed-parameter byte serialization of an LMS public key (`I || T[1]`) signed by parent levels
in RFC 8554 Section 6 HSS (omitting the RFC 8554 8-byte `type || otstype` header, since `params` is
fixed at the type level). -/
@[expose] def encodeLMSPublicKey (pk : LMSPublicKey) : List Byte :=
  pk.ident ++ pk.root

/-- RFC 8554 Section 6.1 HSS public key `(L, pub[0])` carrying the explicit hierarchy depth
`1 ≤ levels ≤ 8` alongside the top-level `LMSPublicKey`. -/
@[ext]
structure HSSPublicKey where
  /-- Total HSS hierarchy depth `L = Nspk + 1`. -/
  levels : ℕ
  /-- RFC 8554 Section 6.1 requires at least one tree (`1 ≤ L`). -/
  levels_pos : 1 ≤ levels
  /-- RFC 8554 Section 6.1 caps hierarchy depth at eight trees (`L ≤ 8`). -/
  levels_le_eight : levels ≤ 8
  /-- Top-level (`level 0`) LMS public key. -/
  rootPK : LMSPublicKey
  deriving DecidableEq

/-- One parent-level delegation entry `(sig, pk)` certifying child LMS public key `pk` in HSS
(RFC 8554 Section 6.2). -/
structure HSSSignedPublicKey (params : LMSParams) where
  /-- Parent LMS signature over `encodeLMSPublicKey pk`. -/
  sig : LMSSignature params
  /-- Certified child LMS public key. -/
  pk : LMSPublicKey

/-- RFC 8554 Section 6.2 `L`-level HSS signature (`L = extraLevels + 1`): a chain of `extraLevels`
signed intermediate public keys followed by the bottom-level LMS signature on the message. -/
inductive HSSSignature (params : LMSParams) : ℕ → Type where
  /-- Single-level (`L = 1`) leaf LMS signature on the message. -/
  | leaf (sig : LMSSignature params) : HSSSignature params 0
  /-- Delegation step certifying a child LMS public key, followed by a `k`-level sub-signature. -/
  | step {k : ℕ} (deleg : HSSSignedPublicKey params) (rest : HSSSignature params k) :
      HSSSignature params (k + 1)

/-- Recursive certificate-chain verification helper for `hssVerify`. -/
@[expose] def hssVerifyChain (spec : LMOTSHashSpec) (params : LMSParams)
    (hspec : spec.n = params.ots.n) :
    (k : ℕ) → LMSPublicKey → List Byte → HSSSignature params k → Bool
  | 0, rootPK, msg, .leaf sig => lmsVerify spec params hspec rootPK msg sig
  | k + 1, rootPK, msg, .step deleg rest =>
      lmsVerify spec params hspec rootPK (encodeLMSPublicKey deleg.pk) deleg.sig &&
        hssVerifyChain spec params hspec k deleg.pk msg rest

/-- RFC 8554 Section 6.3 HSS verification over an explicit `(k + 1)`-level certificate
chain with uniform `LMSParams` across all levels (and `encodeLMSPublicKey` omitting the 8-byte
type header), enforcing `k + 1 = pk.levels` against `pk : HSSPublicKey` (`1 ≤ pk.levels ≤ 8`) and
mandatory 16-byte tree identifiers (`pk.rootPK.ident.length = 16`, plus `deleg.pk.ident.length = 16`
at every delegated level via `hssVerifyChain` / `lmsVerify`). -/
@[expose] def hssVerify (spec : LMOTSHashSpec) (params : LMSParams)
    (hspec : spec.n = params.ots.n) (k : ℕ) (pk : HSSPublicKey) (msg : List Byte)
    (sig : HSSSignature params k) : Bool :=
  decide (k + 1 = pk.levels ∧ pk.rootPK.ident.length = 16) &&
    hssVerifyChain spec params hspec k pk.rootPK msg sig

/-- **HSS 16-byte root identifier check (RFC 8554 Sections 6.1 and 6.3)**: `hssVerify`
rejects whenever `pk.rootPK.ident.length ≠ 16`. -/
theorem hssVerify_eq_false_of_ident_length_ne (spec : LMOTSHashSpec) (params : LMSParams)
    (hspec : spec.n = params.ots.n) (k : ℕ) {pk : HSSPublicKey}
    (hident : pk.rootPK.ident.length ≠ 16) (msg : List Byte) (sig : HSSSignature params k) :
    hssVerify spec params hspec k pk msg sig = false := by
  simp [hssVerify, hident]

/-- Stateless single-shot certificate-chain assembly over a `(k + 1)`-level HSS key chain
`keys : Fin (k + 1) → LMSSecretKey` with uniform `LMSParams` across all levels and per-level
randomizers `Cs`.

Scope note: unlike stateful RFC 8554 Section 6.2 Algorithm 8, `hssSignSingleShot` discards the
updated `LMSSecretKey`s returned by `lmsSign`, does not cache parent delegation signatures, does not
regenerate exhausted child trees, and does not enforce the RFC 8554 Section 6.1 `k + 1 ≤ 8` depth
cap required by `HSSPublicKey` and `hssVerify` (see `hssVerify_hssSignSingleShot`); callers must
never invoke it twice on the same one-time leaf indices `(keys j).idx`, and no `EUF-CMA` theorem
for `HSS` is claimed in this module. -/
@[expose] def hssSignSingleShot (spec : LMOTSHashSpec) (params : LMSParams)
    (hspec : spec.n = params.ots.n) :
    {k : ℕ} → (Fin (k + 1) → LMSSecretKey params) → (Fin (k + 1) → FixedBytes params.ots.n) →
    List Byte → Option (HSSSignature params k)
  | 0, keys, Cs, msg =>
      match lmsSign spec params hspec (keys 0) (Cs 0) msg with
      | some (sig, _) => some (.leaf sig)
      | none => none
  | _ + 1, keys, Cs, msg =>
      let childPK := lmsGenPK spec params (keys 1).ident.toList (keys 1).leafSKs
      match lmsSign spec params hspec (keys 0) (Cs 0) (encodeLMSPublicKey childPK),
            hssSignSingleShot spec params hspec (fun j => keys j.succ) (fun j => Cs j.succ) msg with
      | some (topSig, _), some restSig => some (.step ⟨topSig, childPK⟩ restSig)
      | _, _ => none

private theorem hssVerifyChain_hssSignSingleShot (spec : LMOTSHashSpec) {params : LMSParams}
    (hspec : spec.n = params.ots.n) {k : ℕ}
    (keys : Fin (k + 1) → LMSSecretKey params) (Cs : Fin (k + 1) → FixedBytes params.ots.n)
    (msg : List Byte) (hvalid : ∀ j : Fin (k + 1), (keys j).idx < 2 ^ params.h) :
    ∃ sig, hssSignSingleShot spec params hspec keys Cs msg = some sig ∧
      hssVerifyChain spec params hspec k
        (lmsGenPK spec params (keys 0).ident.toList (keys 0).leafSKs) msg sig = true := by
  induction k with
  | zero =>
    obtain ⟨sig, _, hsign, _, hver⟩ :=
      lmsVerify_lmsSign spec hspec (keys 0) (Cs 0) msg (hvalid 0)
    exact ⟨.leaf sig, by simp only [hssSignSingleShot, hsign], hver⟩
  | succ k ih =>
    set childPK := lmsGenPK spec params (keys 1).ident.toList (keys 1).leafSKs
    obtain ⟨topSig, _, htopSign, _, htopVer⟩ := lmsVerify_lmsSign spec hspec (keys 0) (Cs 0)
      (encodeLMSPublicKey childPK) (hvalid 0)
    obtain ⟨restSig, hrestSign, hrestVer⟩ :=
      ih (fun j => keys j.succ) (fun j => Cs j.succ) (fun j => hvalid j.succ)
    have hsucc0 : (Fin.succ (0 : Fin (k + 1))) = 1 := rfl
    rw [hsucc0] at hrestVer
    refine ⟨.step ⟨topSig, childPK⟩ restSig, ?_, ?_⟩
    · simp only [hssSignSingleShot]
      rw [htopSign, hrestSign]
    · simp only [hssVerifyChain]
      rw [htopVer, hrestVer, Bool.and_self]

/-- **Single-shot HSS certificate-chain completeness**: for any `(k + 1)`-level HSS key chain with
`k + 1 ≤ 8` whose active keys have `(keys j).idx < 2 ^ params.h`, `hssSignSingleShot` produces an
`HSSSignature` accepted by `hssVerify` under the level-bound `HSSPublicKey` (`levels = k + 1`). -/
theorem hssVerify_hssSignSingleShot (spec : LMOTSHashSpec) {params : LMSParams}
    (hspec : spec.n = params.ots.n) {k : ℕ} (hk : k + 1 ≤ 8)
    (keys : Fin (k + 1) → LMSSecretKey params) (Cs : Fin (k + 1) → FixedBytes params.ots.n)
    (msg : List Byte) (hvalid : ∀ j : Fin (k + 1), (keys j).idx < 2 ^ params.h) :
    let pk : HSSPublicKey :=
      ⟨k + 1, by omega, hk, lmsGenPK spec params (keys 0).ident.toList (keys 0).leafSKs⟩
    ∃ sig, hssSignSingleShot spec params hspec keys Cs msg = some sig ∧
      hssVerify spec params hspec k pk msg sig = true := by
  obtain ⟨sig, hsign, hver⟩ := hssVerifyChain_hssSignSingleShot spec hspec keys Cs msg hvalid
  have hid : (lmsGenPK spec params (keys 0).ident.toList (keys 0).leafSKs).ident.length = 16 :=
    FixedBytes.length_toList _
  exact ⟨sig, hsign, by simp only [hssVerify, hid, and_self, decide_true, Bool.true_and, hver]⟩

/-- Positive and negative witnesses for level-bound `HSSPublicKey` and `hssVerify`:
(1) a 2-level (`L = 2`, `k = 1`) single-shot HSS signature on `LMSParams.sha256M32H5` verifies;
(2) any 2-level `HSSPublicKey` (`pk.levels = 2`) deterministically rejects the level-stripped
1-level signature `(.leaf topSig : HSSSignature params 0)` on `encodeLMSPublicKey childPK`; and
(3) `L = 9` (`k = 8`) cannot inhabit `HSSPublicKey` and is rejected by `hssVerify`. -/
private example :
    let params := LMSParams.sha256M32H5
    (∀ (spec : LMOTSHashSpec) (hspec : spec.n = params.ots.n)
        (keys : Fin 2 → LMSSecretKey params) (Cs : Fin 2 → FixedBytes params.ots.n)
        (msg : List Byte),
      (∀ j, (keys j).idx < 2 ^ params.h) →
      ∃ sig, hssSignSingleShot spec params hspec keys Cs msg = some sig ∧
        hssVerify spec params hspec 1
          ⟨2, by decide, by decide, lmsGenPK spec params (keys 0).ident.toList (keys 0).leafSKs⟩
          msg sig = true) ∧
    (∀ (spec : LMOTSHashSpec) (hspec : spec.n = params.ots.n) (pk : HSSPublicKey)
        (childPK : LMSPublicKey) (topSig : LMSSignature params),
      pk.levels = 2 →
      hssVerify spec params hspec 0 pk (encodeLMSPublicKey childPK) (.leaf topSig) = false) ∧
    (¬ ∃ pk : HSSPublicKey, pk.levels = 9) ∧
    (∀ (spec : LMOTSHashSpec) (hspec : spec.n = params.ots.n) (pk : HSSPublicKey)
        (msg : List Byte) (sig : HSSSignature params 8),
      hssVerify spec params hspec 8 pk msg sig = false) := by
  refine ⟨fun spec hspec keys Cs msg hv =>
    hssVerify_hssSignSingleShot spec hspec (by decide) keys Cs msg hv, ?_, ?_, ?_⟩
  · intro spec hspec pk childPK topSig h2
    simp [hssVerify, h2]
  · rintro ⟨pk, h9⟩
    have := pk.levels_le_eight
    omega
  · intro spec hspec pk msg sig
    have hne : 8 + 1 ≠ pk.levels := by have := pk.levels_le_eight; omega
    simp [hssVerify, hne]

/-- Concrete 15-byte tree-identifier (`I`) negative witnesses for `lmsVerify` and `hssVerify`
(RFC 8554 Sections 5.3, 6.1, and 6.3; universal rejection for arbitrary `ident.length ≠ 16` is
proved by `lmsVerify_eq_false_of_ident_length_ne` and `hssVerify_eq_false_of_ident_length_ne`):
instantiating `badIdent = List.replicate 15 0x42`,
(1) `lmsVerify` rejects `badPK` even when `badSig` is computed directly from `lmsGenPK`,
    `lmotsSignFixed`, and `lmsAuthPath` under `badIdent`;
(2) `hssVerify` rejects a 1-level `HSSPublicKey` with root key `badPK`; and
(3) in a 2-level HSS chain (`k = 1`), `hssVerify` rejects whenever the delegated child public key
    is `badPK` (for arbitrary `okRoot`, `topSig`, `childSig`). -/
private example (spec : LMOTSHashSpec) (params : LMSParams) (hspec : spec.n = params.ots.n)
    (leafSKs : Fin (2 ^ params.h) → Fin params.ots.chains → FixedBytes params.ots.n)
    (c : FixedBytes params.ots.n) (msg : List Byte) :
    let badIdent : List Byte := List.replicate 15 0x42
    let badPK : LMSPublicKey := lmsGenPK spec params badIdent leafSKs
    let q0 : Fin (2 ^ params.h) := ⟨0, Nat.two_pow_pos _⟩
    let q32 : Fin (2 ^ 32) := ⟨0, lt_trans q0.isLt params.two_pow_h_lt⟩
    let badSig : LMSSignature params :=
      ⟨0, (lmotsSignFixed spec params.ots hspec badIdent q32 (leafSKs q0) c msg).toByteSig,
        lmsAuthPath spec params badIdent (lmsHonestLeaves spec params badIdent leafSKs) q0⟩
    lmsVerify spec params hspec badPK msg badSig = false ∧
    hssVerify spec params hspec 0 ⟨1, by decide, by decide, badPK⟩ msg (.leaf badSig) = false ∧
    ∀ (okRoot : LMSPublicKey) (topSig childSig : LMSSignature params),
      hssVerify spec params hspec 1 ⟨2, by decide, by decide, okRoot⟩ msg
        (.step ⟨topSig, badPK⟩ (.leaf childSig)) = false := by
  have hbad : (lmsGenPK spec params (List.replicate 15 0x42) leafSKs).ident.length ≠ 16 := by
    simp [lmsGenPK]
  refine ⟨lmsVerify_eq_false_of_ident_length_ne spec params hspec hbad _ _,
    hssVerify_eq_false_of_ident_length_ne spec params hspec 0 hbad _ _,
    fun okRoot topSig childSig => ?_⟩
  simp only [hssVerify, hssVerifyChain,
    lmsVerify_eq_false_of_ident_length_ne spec params hspec hbad, Bool.and_false]

/-! ### 3. Stateful `q`-query `EUF-CMA` reduction for LMS + PPT efficiency certificates -/

/-- Typed fixed-size LMS signature `(q, otsSig, authPath)` used in probabilistic security games. -/
@[ext]
structure LMSFixedSig (params : LMSParams) where
  /-- Leaf index `q : Fin (2 ^ h)`. -/
  q : Fin (2 ^ params.h)
  /-- Fixed-size LM-OTS signature at leaf `q`. -/
  otsSig : LMOTSFixedSig params.ots
  /-- Fixed-size authentication path (`h` blocks of `params.ots.n` bytes). -/
  authPath : Fin params.h → FixedBytes params.ots.n
  deriving DecidableEq

/-- Framed encoding of `LMSFixedSig`. -/
enc_structure encLMSFixedSig (params : LMSParams) : LMSFixedSig params where
  q : (encFinEnum (Fin (2 ^ params.h))),
  otsSig : (encLMOTSFixedSig params.ots),
  authPath : (encFixedBytesVec params.h params.ots.n)

private theorem finite_lmsFixedSig (params : LMSParams) : Finite (LMSFixedSig params) :=
  have : Finite (LMOTSFixedSig params.ots) := finite_lmotsFixedSig params.ots
  Finite.of_injective (fun s : LMSFixedSig params => (s.q, s.otsSig, s.authPath))
    fun a b h => by cases a; cases b; simp_all

/-- Convert an `LMSFixedSig` to a byte-list `LMSSignature`. -/
@[expose] def LMSFixedSig.toByteSig {params : LMSParams} (s : LMSFixedSig params) :
    LMSSignature params :=
  ⟨s.q.val, s.otsSig.toByteSig, toByteListVec s.authPath⟩

/-- Canonical encoding of all `2 ^ h` leaf LM-OTS secret keys of an LMS tree. -/
abbrev encLMSLeafSKs (params : LMSParams) :
    (Fin (2 ^ params.h) → Fin params.ots.chains → FixedBytes params.ots.n) ↪ List Bool :=
  encFixedBytesTable (2 ^ params.h) params.ots.chains params.ots.n

/-- Sample `2 ^ h` independent uniform leaf LM-OTS secret keys. -/
@[expose] noncomputable def sampleLMSLeafSKs (params : LMSParams) :
    ProbComp (Fin (2 ^ params.h) → Fin params.ots.chains → FixedBytes params.ots.n) :=
  sampleFixedBytesTable (2 ^ params.h) params.ots.chains params.ots.n

/-- Fixed-size LMS root `FixedBytes params.ots.n` from byte-list leaf public keys. -/
@[expose] def lmsTreeRootFixed (spec : LMOTSHashSpec) (params : LMSParams)
    (hspec : spec.n = params.ots.n) (ident : List Byte)
    (leaves : Fin (2 ^ params.h) → List Byte) : FixedBytes params.ots.n :=
  FixedBytes.ofListExact (lmsTreeRoot spec params ident leaves)
    ((lmsTreeRoot_length ..).trans hspec)

/-- Fixed-size LMS authentication path at leaf `q`. -/
@[expose] def lmsAuthPathFixed (spec : LMOTSHashSpec) (params : LMSParams)
    (hspec : spec.n = params.ots.n) (ident : List Byte)
    (leaves : Fin (2 ^ params.h) → List Byte) (q : Fin (2 ^ params.h)) :
    Fin params.h → FixedBytes params.ots.n := fun l =>
  FixedBytes.ofListExact (lmsAuthPath spec params ident leaves q l)
    ((lmsNode_length ..).trans hspec)

/-- Adaptive `q`-query stateful LMS forger: receives the Merkle root `T[1]`, iteratively submits
chosen messages to the stateful LMS signing oracle (which signs leaf `0, 1, …, q - 1` strictly in
order), and outputs a candidate forgery `(m*, sig*)`. -/
structure LMSStatefulForger (params : LMSParams) (State : Type) where
  /-- Initialize internal state from the LMS Merkle root `T[1]`. -/
  init : FixedBytes params.ots.n → ProbComp State
  /-- Produce the next chosen message `m_r` to sign. -/
  queryMsg : State → ProbComp (List Byte × State)
  /-- Absorb the returned LMS signature `sig_r`. -/
  receiveSig : State → LMSFixedSig params → ProbComp State
  /-- Output forgery `(m*, sig*)`. -/
  finish : State → ProbComp (List Byte × LMSFixedSig params)

/-- Uniform strict-PPT admissibility for an `LMSStatefulForger`. -/
structure LMSStatefulForger.IsPPT {params : LMSParams} {State : Type}
    (encState : State ↪ List Bool) (A : LMSStatefulForger params State) : Prop where
  /-- `init` is strict PPT. -/
  init : IsPPTOn (encFixedBytes params.ots.n) encState A.init
  /-- `queryMsg` is strict PPT. -/
  queryMsg : IsPPTOn encState (encProd encByteString encState) A.queryMsg
  /-- `receiveSig` is strict PPT. -/
  receiveSig : IsPPTOn (encProd encState (encLMSFixedSig params)) encState
    (fun p => A.receiveSig p.1 p.2)
  /-- `finish` is strict PPT. -/
  finish : IsPPTOn encState (encProd encByteString (encLMSFixedSig params)) A.finish

/-- One stateful LMS signing round at leaf `qIdx`: queries `A.queryMsg`, signs with fresh
randomizer `C` and `leafSKs qIdx`, feeds the LMS signature to `A.receiveSig`, and returns
`(nextState, msg)`. -/
@[expose] noncomputable def lmsRoundBody (spec : LMOTSHashSpec) (params : LMSParams)
    (hspec : spec.n = params.ots.n) (ident : List Byte)
    (leafSKs : Fin (2 ^ params.h) → Fin params.ots.chains → FixedBytes params.ots.n)
    (leaves : Fin (2 ^ params.h) → List Byte) {State : Type}
    (A : LMSStatefulForger params State) (qIdx : Fin (2 ^ params.h)) (st : State) :
    ProbComp (State × List Byte) := do
  let (msg, st₁) ← A.queryMsg st
  let C ← sampleFixedBytes params.ots.n
  let q32 : Fin (2 ^ 32) := ⟨qIdx.val, lt_trans qIdx.isLt params.two_pow_h_lt⟩
  let otsSig := lmotsSignFixed spec params.ots hspec ident q32 (leafSKs qIdx) C msg
  let authPath := lmsAuthPathFixed spec params hspec ident leaves qIdx
  let st₂ ← A.receiveSig st₁ ⟨qIdx, otsSig, authPath⟩
  return (st₂, msg)

/-- Run `steps` sequential stateful LMS signing rounds starting at leaf `start`, recording all
queried messages in `log`. -/
@[expose] noncomputable def runLMSRounds (spec : LMOTSHashSpec) (params : LMSParams)
    (hspec : spec.n = params.ots.n) (ident : List Byte)
    (leafSKs : Fin (2 ^ params.h) → Fin params.ots.chains → FixedBytes params.ots.n)
    (leaves : Fin (2 ^ params.h) → List Byte) {State : Type}
    (A : LMSStatefulForger params State) (start steps : ℕ) (hbound : start + steps ≤ 2 ^ params.h)
    (st : State) (log : List (Fin (2 ^ params.h) × List Byte)) :
    ProbComp (State × List (Fin (2 ^ params.h) × List Byte)) :=
  runSeqRounds (lmsRoundBody spec params hspec ident leafSKs leaves A)
    (fun qIdx msg log => (qIdx, msg) :: log) start steps hbound st log

/-- Stateful `q`-query `EUF-CMA` game for LMS (`q ≤ 2 ^ h` sequential signing queries on leaves
`0, …, q - 1`). `A` wins iff `m*` was never queried and `lmsVerify` accepts `(m*, sig*)`. -/
@[expose] noncomputable def lmsEufCmaGame (spec : LMOTSHashSpec) (params : LMSParams)
    (hspec : spec.n = params.ots.n) (ident : List Byte) (q : ℕ) (hq : q ≤ 2 ^ params.h)
    {State : Type} (A : LMSStatefulForger params State) : Game :=
  ProbComp.eval do
    let leafSKs ← sampleLMSLeafSKs params
    let leaves := lmsHonestLeaves spec params ident leafSKs
    let root := lmsTreeRootFixed spec params hspec ident leaves
    let st₀ ← A.init root
    let (st, log) ← runLMSRounds spec params hspec ident leafSKs leaves A 0 q (by omega) st₀ []
    let (mStar, sigStar) ← A.finish st
    let pk : LMSPublicKey := ⟨ident, root.toList⟩
    return decide (∀ e ∈ log, e.2 ≠ mStar) &&
      lmsVerify spec params hspec pk mStar sigStar.toByteSig

/-- Explicit LMS Merkle collision-resistance (`CR`) reduction `B_cr(A)`: samples all `2 ^ h` leaf
keys, runs `A` in the stateful game, and applies `extractLMSMerkleCollision` to the forged
signature's reconstructed LM-OTS public key. -/
@[expose] noncomputable def lmsCollisionFinder (spec : LMOTSHashSpec) (params : LMSParams)
    (hspec : spec.n = params.ots.n) (ident : List Byte) (q : ℕ) (hq : q ≤ 2 ^ params.h)
    {State : Type} (A : LMSStatefulForger params State) : Unit → ProbComp LMOTSHashCollision :=
  fun _ => do
    let leafSKs ← sampleLMSLeafSKs params
    let leaves := lmsHonestLeaves spec params ident leafSKs
    let root := lmsTreeRootFixed spec params hspec ident leaves
    let st₀ ← A.init root
    let (st, _) ← runLMSRounds spec params hspec ident leafSKs leaves A 0 q (by omega) st₀ []
    let (mStar, sigStar) ← A.finish st
    let q32 : Fin (2 ^ 32) := ⟨sigStar.q.val, lt_trans sigStar.q.isLt params.two_pow_h_lt⟩
    let otsPK := lmotsPKFromSig spec params.ots hspec ident q32 sigStar.otsSig.toByteSig mStar
    return extractLMSMerkleCollision spec params ident leaves sigStar.q otsPK
      (toByteListVec sigStar.authPath)

/-- Internal state carried between Stage 1 and Stage 2 of `lmsOTSForgerAt`. -/
structure LMSToOTSForgerState (params : LMSParams) (State : Type) where
  /-- Sampled sibling-leaf secret keys (`otherSKs`). -/
  otherSKs : Fin (2 ^ params.h) → Fin params.ots.chains → FixedBytes params.ots.n
  /-- Saved stateful adversary state after leaf `u`'s query (when `u < q`). -/
  advState : State
  /-- Pre-computed forged message `m*` (used when leaf `u ≥ q` is never queried). -/
  precomputedMsg : List Byte
  /-- Pre-computed LM-OTS signature `sig*.otsSig` (used when leaf `u ≥ q`). -/
  precomputedSig : LMOTSFixedSig params.ots

section
variable {State : Type}

/-- Framed encoding of `LMSToOTSForgerState`. -/
enc_structure encLMSToOTSForgerState (params : LMSParams)
    (encState : State ↪ List Bool) : LMSToOTSForgerState params State where
  otherSKs : (encLMSLeafSKs params),
  advState : encState,
  precomputedMsg : encByteString,
  precomputedSig : (encLMOTSFixedSig params.ots)

end

/-- Shared Stage-1 prefix of `lmsOTSForgerAt`: samples sibling leaf keys, plants `pkU` at leaf `u`,
initializes `A` on the resulting root, and runs `steps` signing rounds. -/
@[expose] noncomputable def lmsOTSForgerPrefix (spec : LMOTSHashSpec) (params : LMSParams)
    (hspec : spec.n = params.ots.n) (ident : List Byte) (u : Fin (2 ^ params.h))
    (steps : ℕ) (hsteps : steps ≤ 2 ^ params.h) {State : Type}
    (A : LMSStatefulForger params State) (pkU : FixedBytes params.ots.n) :
    ProbComp ((Fin (2 ^ params.h) → Fin params.ots.chains → FixedBytes params.ots.n) × State) := do
  let otherSKs ← sampleLMSLeafSKs params
  let lv := Function.update (fun v : Fin (2 ^ params.h) =>
    lmotsGenPKFixed spec params.ots hspec ident
      ⟨v.val, lt_trans v.isLt params.two_pow_h_lt⟩ (otherSKs v)) u pkU
  let st₀ ← A.init (lmsTreeRootFixed spec params hspec ident (toByteListVec lv))
  let (st, _) ← runLMSRounds spec params hspec ident otherSKs (toByteListVec lv) A 0 steps
    (by omega) st₀ []
  return (otherSKs, st)

/-- Explicit per-leaf LM-OTS one-time forger `B_ots(u, A)` reducing an LMS forgery at leaf `u` to
the one-time LM-OTS `EUF-CMA` game at `(ident, u)`. -/
@[expose] noncomputable def lmsOTSForgerAt (spec : LMOTSHashSpec) (params : LMSParams)
    (hspec : spec.n = params.ots.n) (ident : List Byte) (q : ℕ) (hq : q ≤ 2 ^ params.h)
    (u : Fin (2 ^ params.h)) {State : Type} (A : LMSStatefulForger params State) :
    LMOTSOneTimeForger params.ots (LMSToOTSForgerState params State) where
  chooseMsg pkU :=
    if hu : u.val < q then do
      let (otherSKs, stU) ← lmsOTSForgerPrefix spec params hspec ident u u.val (by omega) A pkU
      let (mU, stAfterQ) ← A.queryMsg stU
      return (mU, ⟨otherSKs, stAfterQ, [], ⟨zeroFixedBytes _, fun _ => zeroFixedBytes _⟩⟩)
    else do
      let (otherSKs, stEnd) ← lmsOTSForgerPrefix spec params hspec ident u q hq A pkU
      let (mStar, sigStar) ← A.finish stEnd
      return ((0 : Byte) :: mStar, ⟨otherSKs, stEnd, mStar, sigStar.otsSig⟩)
  forge pkU st σU :=
    if hu : u.val < q then do
      let lv := Function.update (fun v : Fin (2 ^ params.h) =>
        lmotsGenPKFixed spec params.ots hspec ident
          ⟨v.val, lt_trans v.isLt params.two_pow_h_lt⟩ (st.otherSKs v)) u pkU
      let authU := lmsAuthPathFixed spec params hspec ident (toByteListVec lv) u
      let stNext ← A.receiveSig st.advState ⟨u, σU, authU⟩
      let (stEnd, _) ← runLMSRounds spec params hspec ident st.otherSKs (toByteListVec lv) A
        (u.val + 1) (q - 1 - u.val) (by omega) stNext []
      let (mStar, sigStar) ← A.finish stEnd
      return (mStar, sigStar.otsSig)
    else
      pure (st.precomputedMsg, st.precomputedSig)

private theorem toByteListVec_update_lmotsGenPKFixed (spec : LMOTSHashSpec) (params : LMSParams)
    (hspec : spec.n = params.ots.n) (ident : List Byte)
    (otherSKs : Fin (2 ^ params.h) → Fin params.ots.chains → FixedBytes params.ots.n)
    (u : Fin (2 ^ params.h)) (skU : Fin params.ots.chains → FixedBytes params.ots.n) :
    toByteListVec (Function.update (fun v : Fin (2 ^ params.h) =>
        lmotsGenPKFixed spec params.ots hspec ident
          ⟨v.val, lt_trans v.isLt params.two_pow_h_lt⟩ (otherSKs v)) u
        (lmotsGenPKFixed spec params.ots hspec ident
          ⟨u.val, lt_trans u.isLt params.two_pow_h_lt⟩ skU)) =
      lmsHonestLeaves spec params ident (Function.update otherSKs u skU) := funext fun v => by
  by_cases hv : v = u
  · subst hv
    simp only [toByteListVec, Function.update_self, lmsHonestLeaves, lmotsGenPKFixed]
    exact FixedBytes.toList_ofListExact _ _
  · simp only [toByteListVec, Function.update_of_ne hv, lmsHonestLeaves, lmotsGenPKFixed]
    exact FixedBytes.toList_ofListExact _ _

private theorem eval_lmotsGame_lmsOTSForgerAt (spec : LMOTSHashSpec) {params : LMSParams}
    (hspec : spec.n = params.ots.n) (ident : List Byte) (q : ℕ) (hq : q ≤ 2 ^ params.h)
    (u : Fin (2 ^ params.h)) {State : Type} (A : LMSStatefulForger params State) :
    lmotsOneTimeEufCmaGame spec params.ots hspec ident
        ⟨u.val, lt_trans u.isLt params.two_pow_h_lt⟩
        (lmsOTSForgerAt spec params hspec ident q hq u A) =
      ProbComp.eval (do
        let leafSKs ← sampleLMSLeafSKs params
        let leaves := lmsHonestLeaves spec params ident leafSKs
        let root := lmsTreeRootFixed spec params hspec ident leaves
        let st₀ ← A.init root
        if hu : u.val < q then do
          let (stU, _) ←
            runLMSRounds spec params hspec ident leafSKs leaves A 0 u.val (by omega) st₀ []
          let (stNext, mU) ← lmsRoundBody spec params hspec ident leafSKs leaves A u stU
          let (stEnd, _) ← runLMSRounds spec params hspec ident leafSKs leaves A (u.val + 1)
            (q - 1 - u.val) (by omega) stNext []
          let (mStar, sigStar) ← A.finish stEnd
          return decide (mStar ≠ mU) &&
            lmotsVerify spec params.ots hspec ident ⟨u.val, lt_trans u.isLt params.two_pow_h_lt⟩
              (leaves u) mStar sigStar.otsSig.toByteSig
        else do
          let (stEnd, _) ←
            runLMSRounds spec params hspec ident leafSKs leaves A 0 q (by omega) st₀ []
          let (mStar, sigStar) ← A.finish stEnd
          return lmotsVerify spec params.ots hspec ident
            ⟨u.val, lt_trans u.isLt params.two_pow_h_lt⟩
            (leaves u) mStar sigStar.otsSig.toByteSig) := by
  conv_rhs =>
    rw [ProbComp.eval_bind, sampleLMSLeafSKs,
      ← eval_sampleFixedBytesTable_update params.ots.chains params.ots.n u]
  simp only [lmotsOneTimeEufCmaGame, lmsOTSForgerAt, lmsOTSForgerPrefix, sampleLMSLeafSKs,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine PMF.bind_congr_on_support _ _ _ fun skU _ => ?_
  have hpkU : ∀ otherSKs, (lmotsGenPKFixed spec params.ots hspec ident
      ⟨u.val, lt_trans u.isLt params.two_pow_h_lt⟩ skU).toList =
      lmsHonestLeaves spec params ident (Function.update otherSKs u skU) u := fun otherSKs => by
    simp only [lmsHonestLeaves, Function.update_self, lmotsGenPKFixed]
    exact FixedBytes.toList_ofListExact _ _
  have hbody : ∀ otherSKs i, i ≠ u →
      lmsRoundBody spec params hspec ident (Function.update otherSKs u skU)
        (lmsHonestLeaves spec params ident (Function.update otherSKs u skU)) A i =
      lmsRoundBody spec params hspec ident otherSKs
        (lmsHonestLeaves spec params ident (Function.update otherSKs u skU)) A i :=
    fun otherSKs i hne => funext fun st => by simp only [lmsRoundBody, Function.update_of_ne hne]
  by_cases hu : u.val < q
  · simp only [hu, ↓reduceDIte, lmsRoundBody, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
      PMF.pure_bind]
    rw [PMF.bind_comm (ProbComp.eval (sampleFixedBytes params.ots.n))]
    refine PMF.bind_congr_on_support _ _ _ fun otherSKs _ => ?_
    simp only [toByteListVec_update_lmotsGenPKFixed, Function.update_self]
    pmf_hoist (ProbComp.eval (sampleFixedBytes params.ots.n))
    refine PMF.bind_congr_on_support _ _ _ fun _ _ =>
      PMF.bind_congr_on_support _ _ _ fun st₀ _ => ?_
    simp only [runLMSRounds]
    rw [runSeqRounds_congr_ne _ (by omega) (Or.inr (by omega)) (hbody otherSKs)]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨_, _⟩ _ =>
      PMF.bind_congr_on_support _ _ _ fun ⟨_, _⟩ _ =>
        PMF.bind_congr_on_support _ _ _ fun _ _ => ?_
    rw [runSeqRounds_congr_ne _ (by omega) (Or.inl (by omega)) (hbody otherSKs)]
    exact PMF.bind_congr_on_support _ _ _ fun ⟨_, _⟩ _ =>
      PMF.bind_congr_on_support _ _ _ fun ⟨_, _⟩ _ => by rw [hpkU otherSKs]
  · simp only [hu, ↓reduceDIte, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind,
      PMF.pure_bind, PMF.bind_const]
    refine PMF.bind_congr_on_support _ _ _ fun otherSKs _ => ?_
    simp only [toByteListVec_update_lmotsGenPKFixed]
    refine PMF.bind_congr_on_support _ _ _ fun st₀ _ => ?_
    simp only [runLMSRounds]
    rw [runSeqRounds_congr_ne _ (by omega) (Or.inr (by omega)) (hbody otherSKs)]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨_, _⟩ _ =>
      PMF.bind_congr_on_support _ _ _ fun ⟨mStar, _⟩ _ => by
        rw [hpkU otherSKs]
        have hne : mStar ≠ (0 : Byte) :: mStar := fun h => by simpa using congrArg List.length h
        simp only [hne, ne_eq, not_false_eq_true, decide_true, Bool.true_and]

private noncomputable def lmsLeafEvent (spec : LMOTSHashSpec) (params : LMSParams)
    (hspec : spec.n = params.ots.n) (ident : List Byte) (q : ℕ) (hq : q ≤ 2 ^ params.h)
    {State : Type} (A : LMSStatefulForger params State) (u : Fin (2 ^ params.h)) : ProbComp Bool :=
  do
    let leafSKs ← sampleLMSLeafSKs params
    let leaves := lmsHonestLeaves spec params ident leafSKs
    let root := lmsTreeRootFixed spec params hspec ident leaves
    let st₀ ← A.init root
    let (st, log) ← runLMSRounds spec params hspec ident leafSKs leaves A 0 q (by omega) st₀ []
    let (mStar, sigStar) ← A.finish st
    let q32 : Fin (2 ^ 32) := ⟨sigStar.q.val, lt_trans sigStar.q.isLt params.two_pow_h_lt⟩
    return decide (ident.length = 16 ∧ sigStar.q = u ∧ (∀ e ∈ log, e.2 ≠ mStar) ∧
      lmotsPKFromSig spec params.ots hspec ident q32 sigStar.otsSig.toByteSig mStar =
        leaves sigStar.q)

private theorem lms_leaf_prob_le_ots (spec : LMOTSHashSpec) {params : LMSParams}
    (hspec : spec.n = params.ots.n) (ident : List Byte) (q : ℕ) (hq : q ≤ 2 ^ params.h)
    {State : Type} (A : LMSStatefulForger params State) (u : Fin (2 ^ params.h)) :
    ProbComp.eval (lmsLeafEvent spec params hspec ident q hq A u) true ≤
      lmotsOneTimeEufCmaGame spec params.ots hspec ident
        ⟨u.val, lt_trans u.isLt params.two_pow_h_lt⟩
        (lmsOTSForgerAt spec params hspec ident q hq u A) true := by
  have hver : ∀ (leaves : Fin (2 ^ params.h) → List Byte) (mStar : List Byte)
      (sigStar : LMSFixedSig params),
      ident.length = 16 → sigStar.q = u → lmotsPKFromSig spec params.ots hspec ident
        ⟨sigStar.q.val, lt_trans sigStar.q.isLt params.two_pow_h_lt⟩
        sigStar.otsSig.toByteSig mStar = leaves sigStar.q →
      lmotsVerify spec params.ots hspec ident ⟨u.val, lt_trans u.isLt params.two_pow_h_lt⟩
        (leaves u) mStar sigStar.otsSig.toByteSig = true := fun _ _ _ hident hqEq hpkEq => by
    simp only [lmotsVerify, hident, LMOTSFixedSig.toByteSig, toByteListVec,
      FixedBytes.length_toList, implies_true, true_and, decide_eq_true_eq]
    simpa only [hqEq, LMOTSFixedSig.toByteSig] using hpkEq
  rw [eval_lmotsGame_lmsOTSForgerAt]
  simp only [lmsLeafEvent, runLMSRounds, ProbComp.eval_bind, ProbComp.eval_pure,
    apply_dite ProbComp.eval]
  refine PMF.bind_apply_mono_on_support _ _ fun leafSKs _ =>
    PMF.bind_apply_mono_on_support _ _ fun st₀ _ => ?_
  refine eval_runSeqRounds_le_leaf (hq := hq)
    (fun (mU : List Byte) (l : List (Fin (2 ^ params.h) × List Byte)) => (u, mU) ∈ l) ?_ ?_ ?_ ?_
  · intro _ _; exact List.mem_cons_self ..
  · intro _ _ _ _ _ _ h; exact List.mem_cons_of_mem _ h
  · intro _ mU _ _ ⟨mStar, sigStar⟩ hmem h
    obtain ⟨hident, hqEq, hfresh, hpkEq⟩ := of_decide_eq_true h
    simp only [decide_eq_true (hfresh (u, mU) hmem).symm,
      hver _ mStar sigStar hident hqEq hpkEq, Bool.and_self]
  · intro _ _ ⟨mStar, sigStar⟩ h
    obtain ⟨hident, hqEq, _, hpkEq⟩ := of_decide_eq_true h
    exact hver _ mStar sigStar hident hqEq hpkEq

/-- **Concrete stateful LMS `EUF-CMA` reduction bound (RFC 8554 Section 5)**: for fixed `params`
and `q ≤ 2 ^ h`, the forgery probability of any `q`-query adaptive stateful LMS adversary is
bounded by the Merkle collision-resistance (`CR`) probability of `lmsCollisionFinder` plus the sum
of the per-leaf one-time LM-OTS forgery probabilities of `lmsOTSForgerAt`. -/
theorem lms_eufCma_bound (spec : LMOTSHashSpec) {params : LMSParams}
    (hspec : spec.n = params.ots.n) (ident : List Byte) (q : ℕ) (hq : q ≤ 2 ^ params.h)
    {State : Type} (A : LMSStatefulForger params State) :
    Game.succProbability (lmsEufCmaGame spec params hspec ident q hq A) ≤
      Game.succProbability
        (lmotsHashCollisionGame spec (lmsCollisionFinder spec params hspec ident q hq A)) +
      ∑ u : Fin (2 ^ params.h),
        Game.succProbability (lmotsOneTimeEufCmaGame spec params.ots hspec ident
          ⟨u.val, lt_trans u.isLt params.two_pow_h_lt⟩
          (lmsOTSForgerAt spec params hspec ident q hq u A)) := by
  refine succProbability_le_add_sum (le_trans ?_ (add_le_add le_rfl (Finset.sum_le_sum fun u _ =>
    lms_leaf_prob_le_ots spec hspec ident q hq A u)))
  simp only [lmsEufCmaGame, lmotsHashCollisionGame, lmsCollisionFinder, lmsLeafEvent,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  refine PMF.bind_apply_le_add_sum _ _ _ _ _ fun leafSKs =>
    PMF.bind_apply_le_add_sum _ _ _ _ _ fun st₀ =>
      PMF.bind_apply_le_add_sum _ _ _ _ _ fun ⟨st, log⟩ =>
        PMF.bind_apply_le_add_sum _ _ _ _ _ fun ⟨mStar, sigStar⟩ =>
          PMF.pure_le_pure_add_sum_decide fun hwin => ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwin
  set leaves := lmsHonestLeaves spec params ident leafSKs
  set q32 : Fin (2 ^ 32) := ⟨sigStar.q.val, lt_trans sigStar.q.isLt params.two_pow_h_lt⟩
  set otsPK := lmotsPKFromSig spec params.ots hspec ident q32 sigStar.otsSig.toByteSig mStar
  have hv := of_decide_eq_true (by
    simpa only [lmsVerify, LMSFixedSig.toByteSig, sigStar.q.isLt, ↓reduceDIte] using hwin.2)
  by_cases hpk : otsPK = leaves sigStar.q
  · exact Or.inr ⟨sigStar.q, hv.1, rfl, hwin.1, hpk⟩
  · exact Or.inl (decide_eq_true (extractLMSMerkleCollision_spec
      (fun _ => by simp only [toByteListVec, FixedBytes.length_toList, hspec]) hpk
      (hv.2.2.2.2.trans (FixedBytes.toList_ofListExact _ _))))

/-- **End-to-end concrete LMS `EUF-CMA` reduction bound**: chaining `lms_eufCma_bound` with
`lmots_oneTime_eufCma_bound` bounds LMS forgery probability directly by Merkle hash collisions,
per-leaf LM-OTS chain-step inversion (with factor `p * (2^w - 1)`), and per-leaf LM-OTS hash
collisions. -/
theorem lms_eufCma_concrete_bound (spec : LMOTSHashSpec) {params : LMSParams}
    (hspec : spec.n = params.ots.n) (ident : List Byte) (q : ℕ) (hq : q ≤ 2 ^ params.h)
    {State : Type} (A : LMSStatefulForger params State) :
    Game.succProbability (lmsEufCmaGame spec params hspec ident q hq A) ≤
      Game.succProbability
        (lmotsHashCollisionGame spec (lmsCollisionFinder spec params hspec ident q hq A)) +
      ∑ u : Fin (2 ^ params.h),
        (((params.ots.chains * (params.ots.base - 1) : ℕ) : ℝ≥0) *
            Game.succProbability (lmotsChainInversionGame spec params.ots hspec ident
              ⟨u.val, lt_trans u.isLt params.two_pow_h_lt⟩
              (lmotsChainInverter spec params.ots hspec ident
                ⟨u.val, lt_trans u.isLt params.two_pow_h_lt⟩
                (lmsOTSForgerAt spec params hspec ident q hq u A))) +
          Game.succProbability (lmotsHashCollisionGame spec
            (lmotsCollisionFinder spec params.ots hspec ident
              ⟨u.val, lt_trans u.isLt params.two_pow_h_lt⟩
              (lmsOTSForgerAt spec params hspec ident q hq u A)))) :=
  (lms_eufCma_bound spec hspec ident q hq A).trans
    (add_le_add le_rfl (Finset.sum_le_sum fun u _ =>
      lmots_oneTime_eufCma_bound spec hspec ident
        ⟨u.val, lt_trans u.isLt params.two_pow_h_lt⟩
        (lmsOTSForgerAt spec params hspec ident q hq u A)))

private theorem computableInPolyTime_lmsFixedSig_mk (spec : LMOTSHashSpec) (params : LMSParams)
    (hspec : spec.n = params.ots.n) (ident : List Byte) (u : Fin (2 ^ params.h)) :
    ComputableInPolyTime
      (fun p : (Fin (2 ^ params.h) → FixedBytes params.ots.n) × LMOTSFixedSig params.ots =>
        (⟨u, p.2, lmsAuthPathFixed spec params hspec ident (toByteListVec p.1) u⟩ :
          LMSFixedSig params))
      (encProd (encFixedBytesVec (2 ^ params.h) params.ots.n) (encLMOTSFixedSig params.ots))
      (encLMSFixedSig params) := by
  have := finite_lmotsFixedSig params.ots
  exact ComputableInPolyTime.of_finite _

private theorem isPPTOn_runLMSRounds (spec : LMOTSHashSpec) {params : LMSParams}
    (hspec : spec.n = params.ots.n) (ident : List Byte)
    (hH : ComputableInPolyTime spec.h encByteString encByteString)
    {State : Type} {encState : State ↪ List Bool}
    {A : LMSStatefulForger params State} (hA : A.IsPPT encState)
    (start steps : ℕ) (hbound : start + steps ≤ 2 ^ params.h) :
    IsPPTOn
      (encProd (encLMSLeafSKs params)
        (encProd (encFixedBytesVec (2 ^ params.h) params.ots.n)
          (encProd encState (encList (encProd (encFinEnum (Fin (2 ^ params.h))) encByteString)))))
      (encProd encState (encList (encProd (encFinEnum (Fin (2 ^ params.h))) encByteString)))
      (fun p => runLMSRounds spec params hspec ident p.1 (toByteListVec p.2.1) A start steps hbound
        p.2.2.1 p.2.2.2) := by
  have := finite_lmsFixedSig params
  have := finite_lmotsFixedSig params.ots
  have := hA.queryMsg
  have := hA.receiveSig
  induction steps generalizing start with
  | zero => unfold runLMSRounds runSeqRounds; realize_ppt
  | succ s ih =>
    let qIdx : Fin (2 ^ params.h) := ⟨start, by omega⟩
    let q32 : Fin (2 ^ 32) := ⟨start, lt_trans (by omega) params.two_pow_h_lt⟩
    let encIn := encProd (encLMSLeafSKs params)
      (encProd (encFixedBytesVec (2 ^ params.h) params.ots.n)
        (encProd encState (encList (encProd (encFinEnum (Fin (2 ^ params.h))) encByteString))))
    have := isPPTOn_sampleFixedBytes (encProd encIn (encProd encByteString encState)) params.ots.n
    have := computableInPolyTime_lmotsSignFixed spec params.ots hspec ident q32 hH
    have := ih (start + 1) (by omega)
    have : ComputableInPolyTime
        (fun l : Fin (2 ^ params.h) → Fin params.ots.chains → FixedBytes params.ots.n => l qIdx)
        (encLMSLeafSKs params) (encFixedBytesVec params.ots.chains params.ots.n) :=
      ComputableInPolyTime.of_finite _
    have := computableInPolyTime_lmsFixedSig_mk spec params hspec ident qIdx
    change IsPPTOn encIn _ fun p => do
      let (st₂, msg) ← (do
        let (msg, st₁) ← A.queryMsg p.2.2.1
        let C ← sampleFixedBytes params.ots.n
        let otsSig := lmotsSignFixed spec params.ots hspec ident q32 (p.1 qIdx) C msg
        let authPath := lmsAuthPathFixed spec params hspec ident (toByteListVec p.2.1) qIdx
        let st₂ ← A.receiveSig st₁ ⟨qIdx, otsSig, authPath⟩
        return (st₂, msg))
      runLMSRounds spec params hspec ident p.1 (toByteListVec p.2.1) A (start + 1) s (by omega)
        st₂ ((qIdx, msg) :: p.2.2.2)
    realize_ppt

private theorem computableInPolyTime_lmsExtractCollision (spec : LMOTSHashSpec) (params : LMSParams)
    (hspec : spec.n = params.ots.n) (ident : List Byte)
    (hH : ComputableInPolyTime spec.h encByteString encByteString) :
    ComputableInPolyTime
      (fun r : (Fin (2 ^ params.h) → FixedBytes params.ots.n) ×
          (List Byte × LMSFixedSig params) =>
        extractLMSMerkleCollision spec params ident (toByteListVec r.1) r.2.2.q
          (lmotsPKFromSig spec params.ots hspec ident
            ⟨r.2.2.q.val, lt_trans r.2.2.q.isLt params.two_pow_h_lt⟩
            r.2.2.otsSig.toByteSig r.2.1)
          (toByteListVec r.2.2.authPath))
      (encProd (encFixedBytesVec (2 ^ params.h) params.ots.n)
        (encProd encByteString (encLMSFixedSig params))) encLMOTSHashCollision := by
  have := finite_lmsFixedSig params
  have := finite_lmotsFixedSig params.ots
  have : ComputableInPolyTime
      (fun s : LMSFixedSig params =>
        ident ++ u32Bytes ⟨s.q.val, lt_trans s.q.isLt params.two_pow_h_lt⟩ ++ lmotsDMesg ++
          s.otsSig.c.toList)
      (encLMSFixedSig params) encByteString := ComputableInPolyTime.of_finite _
  have hQRaw : ComputableInPolyTime
      (fun r : (Fin (2 ^ params.h) → FixedBytes params.ots.n) ×
          (List Byte × LMSFixedSig params) =>
        lmotsMessageHash spec ident ⟨r.2.2.q.val, lt_trans r.2.2.q.isLt params.two_pow_h_lt⟩
          r.2.2.otsSig.c.toList r.2.1)
      (encProd (encFixedBytesVec (2 ^ params.h) params.ots.n)
        (encProd encByteString (encLMSFixedSig params))) encByteString :=
    hH.comp (by realize_ppt)
  have hQFixed := computableInPolyTime_ofListExact hQRaw fun r =>
    (lmotsMessageHash_length ..).trans hspec
  have hFin : ComputableInPolyTime
      (fun t : (Fin (2 ^ params.h) → FixedBytes params.ots.n) ×
          LMSFixedSig params × FixedBytes params.ots.n =>
        let q32 : Fin (2 ^ 32) := ⟨t.2.1.q.val, lt_trans t.2.1.q.isLt params.two_pow_h_lt⟩
        let ends := lmotsReconstructEndsOfDigest spec params.ots ident q32
          (toByteListVec t.2.1.otsSig.y) t.2.2.toList (FixedBytes.length_toList t.2.2)
        extractLMSMerkleCollision spec params ident (toByteListVec t.1) t.2.1.q
          (lmotsPublicKeyHash spec params.ots ident q32 ends) (toByteListVec t.2.1.authPath))
      (encProd (encFixedBytesVec (2 ^ params.h) params.ots.n)
        (encProd (encLMSFixedSig params) (encFixedBytes params.ots.n))) encLMOTSHashCollision :=
    ComputableInPolyTime.of_finite _
  have hComp : ComputableInPolyTime
      (fun r : (Fin (2 ^ params.h) → FixedBytes params.ots.n) ×
          (List Byte × LMSFixedSig params) =>
        (r.1, r.2.2, FixedBytes.ofListExact
          (lmotsMessageHash spec ident ⟨r.2.2.q.val, lt_trans r.2.2.q.isLt params.two_pow_h_lt⟩
            r.2.2.otsSig.c.toList r.2.1) ((lmotsMessageHash_length ..).trans hspec)))
      (encProd (encFixedBytesVec (2 ^ params.h) params.ots.n)
        (encProd encByteString (encLMSFixedSig params)))
      (encProd (encFixedBytesVec (2 ^ params.h) params.ots.n)
        (encProd (encLMSFixedSig params) (encFixedBytes params.ots.n))) := by realize_ppt
  exact (hFin.comp hComp).of_enc_eq fun r => congrArg encLMOTSHashCollision (by
    simp only [Function.comp_def, lmotsPKFromSig, lmotsReconstructEnds, LMOTSFixedSig.toByteSig,
      lmotsReconstructEndsOfDigest_ofListExact])

/-- **Fixed-parameter strict-PPT efficiency certificate for `lmsCollisionFinder`**: requires
`spec.h` polytime on arbitrary `List Byte` inputs (`hH`) and `A.IsPPT`. For fixed `params`,
fixed-size tree/leaf maps use `ComputableInPolyTime.of_finite` (non-uniform in `params`). -/
theorem isPPTOn_lmsCollisionFinder (spec : LMOTSHashSpec) {params : LMSParams}
    (hspec : spec.n = params.ots.n) (ident : List Byte) (q : ℕ) (hq : q ≤ 2 ^ params.h)
    (hH : ComputableInPolyTime spec.h encByteString encByteString)
    {State : Type} {encState : State ↪ List Bool}
    {A : LMSStatefulForger params State} (hA : A.IsPPT encState) :
    IsPPTOn encUnit encLMOTSHashCollision
      (lmsCollisionFinder spec params hspec ident q hq A) := by
  have := finite_lmsFixedSig params
  have := finite_lmotsFixedSig params.ots
  have := isPPTOn_sampleFixedBytesTable encUnit (2 ^ params.h) params.ots.chains params.ots.n
  have := hA.init
  have := hA.finish
  have := isPPTOn_runLMSRounds spec hspec ident hH hA 0 q (by omega)
  have := computableInPolyTime_lmsExtractCollision spec params hspec ident hH
  have hlvEq : ∀ l : Fin (2 ^ params.h) → Fin params.ots.chains → FixedBytes params.ots.n,
      lmsHonestLeaves spec params ident l = toByteListVec fun u : Fin (2 ^ params.h) =>
        lmotsGenPKFixed spec params.ots hspec ident
          ⟨u.val, lt_trans u.isLt params.two_pow_h_lt⟩ (l u) := fun l => funext fun u => by
    simp only [toByteListVec, lmotsGenPKFixed, lmsHonestLeaves]
    exact (FixedBytes.toList_ofListExact _ _).symm
  have : ComputableInPolyTime
      (fun l : Fin (2 ^ params.h) → Fin params.ots.chains → FixedBytes params.ots.n =>
        fun u : Fin (2 ^ params.h) => lmotsGenPKFixed spec params.ots hspec ident
          ⟨u.val, lt_trans u.isLt params.two_pow_h_lt⟩ (l u))
      (encLMSLeafSKs params) (encFixedBytesVec (2 ^ params.h) params.ots.n) :=
    ComputableInPolyTime.of_finite _
  have : ComputableInPolyTime
      (fun l : Fin (2 ^ params.h) → Fin params.ots.chains → FixedBytes params.ots.n =>
        lmsTreeRootFixed spec params hspec ident (toByteListVec fun u : Fin (2 ^ params.h) =>
          lmotsGenPKFixed spec params.ots hspec ident
            ⟨u.val, lt_trans u.isLt params.two_pow_h_lt⟩ (l u)))
      (encLMSLeafSKs params) (encFixedBytes params.ots.n) := ComputableInPolyTime.of_finite _
  have heq : lmsCollisionFinder spec params hspec ident q hq A = fun _ => do
      let leafSKs ← sampleFixedBytesTable (2 ^ params.h) params.ots.chains params.ots.n
      let lv : Fin (2 ^ params.h) → FixedBytes params.ots.n := fun u =>
        lmotsGenPKFixed spec params.ots hspec ident
          ⟨u.val, lt_trans u.isLt params.two_pow_h_lt⟩ (leafSKs u)
      let st₀ ← A.init (lmsTreeRootFixed spec params hspec ident (toByteListVec lv))
      let (st, _) ← runLMSRounds spec params hspec ident leafSKs (toByteListVec lv) A 0 q
        (by omega) st₀ []
      let (mStar, sigStar) ← A.finish st
      let q32 : Fin (2 ^ 32) := ⟨sigStar.q.val, lt_trans sigStar.q.isLt params.two_pow_h_lt⟩
      let otsPK := lmotsPKFromSig spec params.ots hspec ident q32 sigStar.otsSig.toByteSig mStar
      return extractLMSMerkleCollision spec params ident (toByteListVec lv) sigStar.q otsPK
        (toByteListVec sigStar.authPath) := by
    funext _
    simp only [lmsCollisionFinder, sampleLMSLeafSKs, hlvEq]
  rw [heq]; dsimp only; realize_ppt

private theorem computableInPolyTime_lmsUpdatedLeaves (spec : LMOTSHashSpec) (params : LMSParams)
    (hspec : spec.n = params.ots.n) (ident : List Byte) (u : Fin (2 ^ params.h)) :
    ComputableInPolyTime
      (fun p : FixedBytes params.ots.n ×
          (Fin (2 ^ params.h) → Fin params.ots.chains → FixedBytes params.ots.n) =>
        Function.update (fun v : Fin (2 ^ params.h) =>
          lmotsGenPKFixed spec params.ots hspec ident
            ⟨v.val, lt_trans v.isLt params.two_pow_h_lt⟩ (p.2 v)) u p.1)
      (encProd (encFixedBytes params.ots.n) (encLMSLeafSKs params))
      (encFixedBytesVec (2 ^ params.h) params.ots.n) :=
  ComputableInPolyTime.of_finite _

private theorem isPPTOn_lmsOTSForgerPrefix (spec : LMOTSHashSpec) {params : LMSParams}
    (hspec : spec.n = params.ots.n) (ident : List Byte) (u : Fin (2 ^ params.h))
    (steps : ℕ) (hsteps : steps ≤ 2 ^ params.h)
    (hH : ComputableInPolyTime spec.h encByteString encByteString)
    {State : Type} {encState : State ↪ List Bool}
    {A : LMSStatefulForger params State} (hA : A.IsPPT encState) :
    IsPPTOn (encFixedBytes params.ots.n) (encProd (encLMSLeafSKs params) encState)
      (lmsOTSForgerPrefix spec params hspec ident u steps hsteps A) := by
  have := isPPTOn_sampleFixedBytesTable (encFixedBytes params.ots.n) (2 ^ params.h)
    params.ots.chains params.ots.n
  have := hA.init
  have := isPPTOn_runLMSRounds spec hspec ident hH hA 0 steps (by omega)
  have := computableInPolyTime_lmsUpdatedLeaves spec params hspec ident u
  have : ComputableInPolyTime
      (fun p : FixedBytes params.ots.n ×
          (Fin (2 ^ params.h) → Fin params.ots.chains → FixedBytes params.ots.n) =>
        lmsTreeRootFixed spec params hspec ident (toByteListVec
          (Function.update (fun v : Fin (2 ^ params.h) =>
            lmotsGenPKFixed spec params.ots hspec ident
              ⟨v.val, lt_trans v.isLt params.two_pow_h_lt⟩ (p.2 v)) u p.1)))
      (encProd (encFixedBytes params.ots.n) (encLMSLeafSKs params))
      (encFixedBytes params.ots.n) := ComputableInPolyTime.of_finite _
  unfold lmsOTSForgerPrefix sampleLMSLeafSKs
  dsimp only
  realize_ppt

/-- **Fixed-parameter strict-PPT efficiency certificate for `lmsOTSForgerAt`**: requires
`spec.h` polytime on arbitrary `List Byte` inputs (`hH`) and `A.IsPPT`. For fixed `params`,
fixed-size tree/leaf maps use `ComputableInPolyTime.of_finite` (non-uniform in `params`). -/
theorem isPPT_lmsOTSForgerAt (spec : LMOTSHashSpec) {params : LMSParams}
    (hspec : spec.n = params.ots.n) (ident : List Byte) (q : ℕ) (hq : q ≤ 2 ^ params.h)
    (u : Fin (2 ^ params.h)) (hH : ComputableInPolyTime spec.h encByteString encByteString)
    {State : Type} {encState : State ↪ List Bool}
    {A : LMSStatefulForger params State} (hA : A.IsPPT encState) :
    (lmsOTSForgerAt spec params hspec ident q hq u A).IsPPT
      (encLMSToOTSForgerState params encState) := by
  have := finite_lmsFixedSig params
  have := finite_lmotsFixedSig params.ots
  have := hA.queryMsg
  have := hA.receiveSig
  have := hA.finish
  have : ComputableInPolyTime (fun s : LMSFixedSig params => s.otsSig)
      (encLMSFixedSig params) (encLMOTSFixedSig params.ots) := ComputableInPolyTime.of_finite _
  refine ⟨?_, ?_⟩
  · by_cases hu : u.val < q
    · have := isPPTOn_lmsOTSForgerPrefix spec hspec ident u u.val (by omega) hH hA
      simp only [lmsOTSForgerAt, hu, ↓reduceDIte]
      realize_ppt
    · have := isPPTOn_lmsOTSForgerPrefix spec hspec ident u q hq hH hA
      simp only [lmsOTSForgerAt, hu, ↓reduceDIte]
      realize_ppt
  · by_cases hu : u.val < q
    · have := isPPTOn_runLMSRounds spec hspec ident hH hA (u.val + 1) (q - 1 - u.val)
        (by omega)
      have := computableInPolyTime_lmsFixedSig_mk spec params hspec ident u
      have := computableInPolyTime_lmsUpdatedLeaves spec params hspec ident u
      simp only [lmsOTSForgerAt, hu, ↓reduceDIte]
      realize_ppt
    · simp only [lmsOTSForgerAt, hu, ↓reduceDIte]
      realize_ppt

end Cslib.Crypto.Protocols.HashSig
