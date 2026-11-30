/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.IndexedSignature.Seeded
public import CslibFrontier.Crypto.Computational.Signature
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Languages.Probabilistic.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen

/-!
# Stateless tree signatures from an indexed signature scheme

The stateless Merkle signature system of [BonehShoup2023], Section 14.6.3 (Fig. 14.7), over an
indexed signature scheme used at indices `0` and `1`. The signer owns a binary tree of depth
`depth n`. Every node `a ∈ {0, 1}^{< depth n}` holds a key pair of the indexed scheme derived from
a coin function `coins k`: the node's coins are `coins k (keyInput a) budget`, and the coins of the
signature at its index `u` are `coins k (signInput a u) budget`. Deriving both from the secret key
`k` makes every key pair and every internal signature a deterministic function of `k`, so repeated
signatures reuse them ([BonehShoup2023], Section 14.6.2, "The key management problem" and
"Generating internal keys using a PRF"); the indexed scheme's own randomized signer is run on
derived coins through `IndexedSignatureScheme.Seeded` (Exercise 13.6).

To sign `msg`, the signer checks that `msg` has length `n` (returning `[]` otherwise, matching
`SignatureScheme`'s `n`-bit message space), samples a uniform leaf `a₁ ⋯ a_d`, and certifies the
path: the node `a₁ ⋯ a_{i-1}` signs the public key of its child `a₁ ⋯ a_i` at index `a_i` for
`i < d`, and the node `a₁ ⋯ a_{d-1}` signs `msg` at index `a_d`. The signature is the leaf, the
`d - 1` certified child keys with their signatures, and the final signature. Verification
recomputes the chain from the root, checking that the leaf has length `depth n` and the chain
`depth n - 1` certificates. The public key is `(n, root public key)` and the secret key `(n, k)`
with `k` uniform of length `keyLen n`.

The scheme differs from Fig. 14.7 in four labelled ways: the root key pair is derived from `k`
like every other node, rather than sampled by key generation and stored in the secret key; the
tree is binary, using only the indices `0` and `1` of the indexed scheme; the public key carries
`n`, from which verification fixes the depth, which the source leaves to global parameters; and
verification checks the leaf length and the certificate count explicitly. The coins of a node's
signature depend on the node and the index only, not on what is signed.

The coin function is a parameter with a polynomial-time certificate. This module provides the
scheme, its completeness and its efficiency. Its security is [BonehShoup2023], Theorem 14.6,
p. 600, in the binary case `q = 2`.
`CslibFrontier.Crypto.Computational.TreeSignature.Security` instantiates the coins with a
pseudorandom function and proves steps toward that theorem, under a PRF premise stronger than the
source's; the theorem itself is open (#5293).

## Main definitions

* `Cslib.Crypto.TreeSignature.nodeKey`, `Cslib.Crypto.TreeSignature.signAt`: node keys and
  signatures from derived coins.
* `Cslib.Crypto.TreeSignature.CertState`, `Cslib.Crypto.TreeSignature.encCertState`,
  `Cslib.Crypto.TreeSignature.certify`, `Cslib.Crypto.TreeSignature.signWithLeaf`: the
  certification chain, its state encoding and the signature at a leaf.
* `Cslib.Crypto.TreeSignature.keyGen`, `Cslib.Crypto.TreeSignature.sign`,
  `Cslib.Crypto.TreeSignature.verify`, `Cslib.Crypto.TreeSignature.scheme`: the algorithms and
  the signature scheme.

## Main results

* `Cslib.Crypto.TreeSignature.certify_spec`, `Cslib.Crypto.TreeSignature.verify_signWithLeaf`,
  `Cslib.Crypto.TreeSignature.verify_sign`: completeness.
* `Cslib.Crypto.TreeSignature.computableInPolyTime_certify`,
  `Cslib.Crypto.TreeSignature.isPPTOn_keyGen`, `Cslib.Crypto.TreeSignature.isPPTOn_sign`,
  `Cslib.Crypto.TreeSignature.computableInPolyTime_verify`: efficiency.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Sections 14.6.2 and 14.6.3.
-/

@[expose] public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM

namespace TreeSignature

variable (S : IndexedSignatureScheme) (T : S.Seeded)
  (coins : List Bool → List Bool → ℕ → List Bool) (keyLen depth : ℕ → ℕ)

/-! ### Derived keys and signatures -/

/-- The coin request of the key pair at node `path`. -/
def keyInput (path : List Bool) : List Bool := encPair encBool encBits (false, path)

/-- The coin request of the signature at index `u` of node `path`. -/
def signInput (path : List Bool) (u : ℕ) : List Bool :=
  encPair encBool (encPair encBits encUnary) (true, path, u)

/-- The key pair of node `path` at parameter `n` under the secret key `k`. -/
def nodeKey (n : ℕ) (k path : List Bool) : List Bool × List Bool :=
  T.keyGenWith n (coins k (keyInput path) (T.keyGenBudget n))

/-- The signature of `msg` at index `u` by node `path` holding the secret key `sk`, on the coins
derived from `k`. -/
def signAt (k path sk : List Bool) (u : ℕ) (msg : List Bool) : List Bool :=
  T.signWith sk u msg (coins k (signInput path u) (T.signBudget sk u msg))

/-! ### The certification chain -/

/-- The state of the certification chain: the current node, its key pair and the certificates
issued so far, each a child public key with its signature. -/
@[ext]
structure CertState where
  /-- The current tree node. -/
  node : List Bool
  /-- The current node's verification and signing keys. -/
  keyPair : List Bool × List Bool
  /-- The certified child keys and their signatures. -/
  certificates : List (List Bool × List Bool)
  deriving DecidableEq, Repr, Inhabited

/-- One step of the chain: derive the child at `a`, sign its public key at index `a`, and move
to it. -/
def certifyStep (n : ℕ) (k : List Bool) (state : CertState) (a : Bool) : CertState :=
  let ⟨node, (_, sk), certs⟩ := state
  let child := nodeKey S T coins n k (node ++ [a])
  ⟨node ++ [a], child, certs ++ [(child.1, signAt S T coins k node sk a.toNat child.1)]⟩

/-- Certify the path `bits` from the root. -/
def certify (n : ℕ) (k bits : List Bool) : CertState :=
  bits.foldl (certifyStep S T coins n k) ⟨[], nodeKey S T coins n k [], []⟩

/-- A tree signature: the leaf, the certified child keys with their signatures, and the final
signature on the message. -/
def encodeSignature (leaf : List Bool) (certs : List (List Bool × List Bool))
    (last : List Bool) : List Bool :=
  encPair encBits (encPair (encList (encPair encBits encBits)) encBits) (leaf, certs, last)

/-- Read the leaf, the certificates and the final signature of a signature word. -/
def signatureDecoder :
    Decoder (encPair encBits (encPair (encList (encPair encBits encBits)) encBits)) :=
  Decoder.bits.pair ((Decoder.bits.pair Decoder.bits).list.pair Decoder.bits)

/-- Read the parameter and the word of a key: the public key is `(n, root public key)` and the
secret key `(n, k)`. -/
def keyDecoder : Decoder (encPair encUnary encBits) := Decoder.unary.pair Decoder.bits

/-- Sign `msg` at the leaf `leaf`: certify the path to the leaf's parent, which signs `msg` at the
leaf's last bit. -/
def signWithLeaf (n : ℕ) (k leaf msg : List Bool) : List Bool :=
  let ⟨node, (_, sk), certs⟩ := certify S T coins n k leaf.dropLast
  encodeSignature leaf certs (signAt S T coins k node sk (leaf.getLastD false).toNat msg)

/-! ### The algorithms -/

include keyLen in
/-- Key generation: a uniform secret `k` of length `keyLen n`; the public key is the root's. -/
noncomputable def keyGen (n : ℕ) : ProbComp (List Bool × List Bool) := do
  let k ← BitString.sampleList (keyLen n)
  return (encPair encUnary encBits (n, (nodeKey S T coins n k []).1),
    encPair encUnary encBits (n, k))

include depth in
/-- Signing: when `msg` has length `n`, sample a uniform leaf of the depth-`depth n` tree and sign
there; otherwise return `[]`. -/
noncomputable def sign (sk msg : List Bool) : ProbComp (List Bool) :=
  let p := keyDecoder.decode sk
  if msg.length = p.1 then do
    let leaf ← BitString.sampleList (depth p.1)
    return signWithLeaf S T coins p.1 p.2 leaf msg
  else
    pure []

/-- One verification step: check the certificate `(pk', σ)` of the child at `a` under the current
public key, and move to the child. -/
def verifyStep : Bool × List Bool → Bool × (List Bool × List Bool) → Bool × List Bool
  | (ok, pk), (bit, childPk, sig) => (ok && S.verify pk bit.toNat childPk sig, childPk)

/-- Verification: the leaf has length `depth n` with `depth n - 1` certificates, the certificates
chain from the root along the leaf's prefix, and the last certified key signs `msg` at the leaf's
last bit. -/
def verify (pk msg sig : List Bool) : Bool :=
  let p := keyDecoder.decode pk
  let (leaf, certs, last) := signatureDecoder.decode sig
  let r := (leaf.dropLast.zip certs).foldl (verifyStep S) (true, p.2)
  (leaf.length == depth p.1) && (certs.length + 1 == depth p.1) && r.1 &&
    S.verify r.2 (leaf.getLastD false).toNat msg last

/-! ### Completeness -/

variable {S T coins keyLen depth}

theorem certify_append (n : ℕ) (k bits : List Bool) (a : Bool) :
    certify S T coins n k (bits ++ [a]) =
      certifyStep S T coins n k (certify S T coins n k bits) a :=
  List.foldl_concat _ _ _ _

private theorem verify_signAt (n : ℕ) (hcap : 2 ≤ S.capacity n) (k path : List Bool)
    (a : Bool) (msg : List Bool) :
    S.verify (nodeKey S T coins n k path).1 a.toNat msg
      (signAt S T coins k path (nodeKey S T coins n k path).2 a.toNat msg) = true :=
  S.verify_sign n (nodeKey S T coins n k path) (T.keyGenWith_mem_support n _) a.toNat
    (by cases a <;> simp <;> omega) msg _ (T.signWith_mem_support _ _ _ _)

/-- The chain reaches the node `bits` with its key, issues one certificate per bit, and its
certificates verify from the root when both indices are below the capacity. -/
theorem certify_spec (n : ℕ) (hcap : 2 ≤ S.capacity n) (k bits : List Bool) :
    let state := certify S T coins n k bits
    state.node = bits ∧
      state.keyPair = nodeKey S T coins n k bits ∧
      state.certificates.length = bits.length ∧
      (bits.zip state.certificates).foldl (verifyStep S)
        (true, (nodeKey S T coins n k []).1) = (true, (nodeKey S T coins n k bits).1) := by
  induction bits using List.reverseRecOn with
  | nil => simp [certify]
  | append_singleton bits a ih =>
    obtain ⟨hpath, hkey, hlen, hchain⟩ := ih
    dsimp only at hpath hkey hlen hchain ⊢
    rw [certify_append]
    simp only [certifyStep, hpath, hkey, true_and]
    refine ⟨by simp [hlen], ?_⟩
    rw [List.zip_append hlen.symm, List.foldl_append, hchain]
    simp only [List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil, verifyStep,
      Bool.true_and, verify_signAt n hcap k bits a]

/-- **Completeness at a leaf**: a signature at a leaf of length `depth n ≥ 1` verifies under the
public key of the root. -/
theorem verify_signWithLeaf (n : ℕ) (hcap : 2 ≤ S.capacity n) (hdepth : 1 ≤ depth n)
    (k leaf : List Bool) (hleaf : leaf.length = depth n) (msg : List Bool) :
    verify S depth (encPair encUnary encBits (n, (nodeKey S T coins n k []).1)) msg
      (signWithLeaf S T coins n k leaf msg) = true := by
  obtain ⟨hpath, hkey, hlen, hchain⟩ :=
    certify_spec (T := T) (coins := coins) n hcap k leaf.dropLast
  rcases hcert : certify S T coins n k leaf.dropLast with ⟨node, ⟨pk, sk⟩, certs⟩
  rw [hcert] at hpath hkey hlen hchain
  dsimp only at hpath hkey hlen hchain
  simp only [verify, signWithLeaf, hcert, encodeSignature, signatureDecoder.decode_enc,
    keyDecoder.decode_enc, hchain, hpath, hkey, hlen, List.length_dropLast, hleaf,
    Nat.sub_add_cancel hdepth, beq_self_eq_true, Bool.true_and,
    verify_signAt n hcap k leaf.dropLast (leaf.getLastD false) msg]

/-- Every supported key pair is `((n, root public key), (n, k))` for a `k` of length
`keyLen n`. -/
theorem mem_support_keyGen {n : ℕ} {keys : List Bool × List Bool}
    (h : keys ∈ (ProbComp.eval (keyGen S T coins keyLen n)).support) :
    ∃ k, k.length = keyLen n ∧
      keys = (encPair encUnary encBits (n, (nodeKey S T coins n k []).1),
        encPair encUnary encBits (n, k)) := by
  simp only [keyGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff, BitString.eval_sampleList] at h
  obtain ⟨k, hk, rfl⟩ := h
  exact ⟨k, BitString.length_of_mem_support_uniformList hk, rfl⟩

/-- **Completeness**: every honest signature on an `n`-bit message verifies, when the indexed
scheme has at least two indices and the tree has depth at least one. -/
theorem verify_sign (hcap : ∀ n, 2 ≤ S.capacity n) (hdepth : ∀ n, 1 ≤ depth n) (n : ℕ)
    (keys : List Bool × List Bool)
    (hkeys : keys ∈ (ProbComp.eval (keyGen S T coins keyLen n)).support)
    (msg : List Bool) (hmsg : msg.length = n) (sig : List Bool)
    (hsig : sig ∈ (ProbComp.eval (sign S T coins depth keys.2 msg)).support) :
    verify S depth keys.1 msg sig = true := by
  obtain ⟨k, -, rfl⟩ := mem_support_keyGen hkeys
  simp only [sign, keyDecoder.decode_enc, hmsg, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, BitString.eval_sampleList] at hsig
  obtain ⟨leaf, hleaf, rfl⟩ := hsig
  exact verify_signWithLeaf n (hcap n) (hdepth n) k leaf
    (BitString.length_of_mem_support_uniformList hleaf) msg

/-! ### Efficiency -/

section Efficiency

/-- The encoding of a certification-chain state `CertState`: the current tree path `node` framed,
then the node's key pair `keyPair` framed (`pk` framed followed by `sk` unframed), followed by the
list `certificates` of framed `(childPk, sig)` pairs (`childPk` framed followed by `sig` unframed),
with every component a bit word (`encBits`). -/
enc_structure encCertState : CertState where
  node : encBits,
  keyPair : (encPair encBits encBits),
  certificates : (encList (encPair encBits encBits))

attribute [fun_prop] encCertState_node_polyTime encCertState_keyPair_polyTime
  encCertState_certificates_polyTime encCertState_mk_polyTime

variable (hcoins : ComputableInPolyTime
    (fun p : List Bool × List Bool × ℕ => coins p.1 p.2.1 p.2.2)
    (encPair encBits (encPair encBits encUnary)) encBits)

include hcoins in
/-- Node keys are computable in polynomial time from the parameter, the secret and the path. -/
theorem computableInPolyTime_nodeKey :
    ComputableInPolyTime
      (fun (((n, k), path) : (ℕ × List Bool) × List Bool) => nodeKey S T coins n k path)
      (encPair (encPair encUnary encBits) encBits) (encPair encBits encBits) := by
  have hp1 := ComputableInPolyTime.fst (encPair encUnary encBits) encBits
  exact (hp1.fst'.prod ((hp1.snd'.prod
    (((ComputableInPolyTime.const false).prod (.snd _ _)).encoding_comp.prod
      (hp1.fst'.trans T.keyGenBudget_polyTime))).trans hcoins)).trans T.keyGenWith_polyTime

include hcoins in
/-- Node signatures are computable in polynomial time. -/
theorem computableInPolyTime_signAt :
    ComputableInPolyTime
      (fun (((k, path, sk), u, msg) : (List Bool × List Bool × List Bool) × ℕ × List Bool) =>
        signAt S T coins k path sk u msg)
      (encPair (encPair encBits (encPair encBits encBits)) (encPair encUnary encBits)) encBits := by
  have hp1 := ComputableInPolyTime.fst (encPair encBits (encPair encBits encBits))
    (encPair encUnary encBits)
  have hp2 := ComputableInPolyTime.snd (encPair encBits (encPair encBits encBits))
    (encPair encUnary encBits)
  have h2 := hp1.snd'.snd'.prod hp2
  exact (h2.prod ((hp1.fst'.prod
    (((ComputableInPolyTime.const true).prod (hp1.snd'.fst'.prod hp2.fst')).encoding_comp.prod
      (h2.trans T.signBudget_polyTime))).trans hcoins)).trans T.signWith_polyTime

include hcoins in
/-- One chain step is computable in polynomial time. -/
theorem computableInPolyTime_certifyStep :
    ComputableInPolyTime
      (fun ((((n, k), state), a) : ((ℕ × List Bool) × CertState) × Bool) =>
        certifyStep S T coins n k state a)
      (encPair (encPair (encPair encUnary encBits) encCertState) encBool) encCertState := by
  have hp1 := ComputableInPolyTime.fst (encPair (encPair encUnary encBits) encCertState) encBool
  have hnk := hp1.fst'
  have hstate := hp1.snd'
  have hstateNode := encCertState_node_polyTime hstate
  have hstateKey := encCertState_keyPair_polyTime hstate
  have hstateCerts := encCertState_certificates_polyTime hstate
  have hnode := hstateNode.bitsAppend
    ((ComputableInPolyTime.snd _ _).trans (.of_finite fun a : Bool => [a]))
  have hchild := (hnk.prod hnode).trans (computableInPolyTime_nodeKey (T := T) hcoins)
  exact encCertState_mk_polyTime hnode hchild (hstateCerts.listAppend'
    (.cons' (hchild.fst'.prod
      (((hnk.snd'.prod (hstateNode.prod hstateKey.snd')).prod
        (((ComputableInPolyTime.snd _ _).trans (.of_finite Bool.toNat)).prod hchild.fst')).trans
        (computableInPolyTime_signAt (T := T) hcoins)))
      (.const [])))

/-- Parameter and secret key bundled as the left input of `certify`. -/
private structure KeyParam where
  parameter : ℕ
  secret : List Bool

private enc_structure encKeyParam : KeyParam where
  parameter : encUnary,
  secret : encBits

/-- Named input to `certify`: parameter, secret key, and target path. -/
private structure ChainInput where
  key : KeyParam
  bits : List Bool

/-- The encoding of the chain's input: the parameter, the secret and the path. -/
private enc_structure encChainInput : ChainInput where
  key : encKeyParam,
  bits : encBits

omit hcoins in
private theorem length_le_encChainInput (x : ChainInput) :
    x.key.parameter ≤ (encChainInput x).length ∧ x.key.secret.length ≤ (encChainInput x).length ∧
      x.bits.length ≤ (encChainInput x).length := by
  rcases x with ⟨⟨n, k⟩, bits⟩
  enc_len [encChainInput_apply, encKeyParam_apply]

include hcoins in
/-- The chain is computable in polynomial time: every node key and signature on the path is
polynomially bounded, and the chain has one certificate per bit. -/
theorem computableInPolyTime_certify :
    ComputableInPolyTime
      (fun (((n, k), bits) : (ℕ × List Bool) × List Bool) => certify S T coins n k bits)
      (encPair (encPair encUnary encBits) encBits) encCertState := by
  obtain ⟨ck, dk, hnodeLen⟩ :=
    (computableInPolyTime_nodeKey (T := T) hcoins).polyBounded_length.exists_le
  obtain ⟨cs, ds, hsignLen⟩ :=
    (computableInPolyTime_signAt (T := T) hcoins).polyBounded_length.exists_le
  let Bk (x : ChainInput) : ℕ := ck * ((encChainInput x).length + 1) ^ dk
  let Bs (x : ChainInput) : ℕ :=
    cs * (8 * (encChainInput x).length + 3 * Bk x + 11) ^ ds
  have hkeyLe (x : ChainInput) {path : List Bool}
      (hpath : path.length ≤ x.bits.length) :
      (nodeKey S T coins x.key.parameter x.key.secret path).1.length ≤ Bk x ∧
        (nodeKey S T coins x.key.parameter x.key.secret path).2.length ≤ Bk x := by
    have hle : (encChainInput ⟨x.key, path⟩).length ≤ (encChainInput x).length := by
      rcases x with ⟨⟨n, k⟩, bits⟩
      dsimp only at hpath
      enc_len [encChainInput_apply, encKeyParam_apply]
    have h := (hnodeLen ((x.key.parameter, x.key.secret), path)).trans
      (Nat.mul_le_mul_left ck (Nat.pow_le_pow_left (Nat.add_le_add_right hle 1) dk))
    exact ⟨(length_le_encPair_left encBits encBits _).trans h,
      (length_le_encPair_right encBits encBits _).trans h⟩
  have hsigLe (x : ChainInput) {path sk msg : List Bool} {u : ℕ}
      (hpath : path.length ≤ x.bits.length) (hsk : sk.length ≤ Bk x) (hu : u ≤ 1)
      (hmsg : msg.length ≤ Bk x) :
      (signAt S T coins x.key.secret path sk u msg).length ≤ Bs x := by
    have h := hsignLen ((x.key.secret, path, sk), u, msg)
    simp only [length_encPair, encBits_apply, encUnary_apply, List.length_replicate] at h
    have hx := length_le_encChainInput x
    exact h.trans (Nat.mul_le_mul_left cs (Nat.pow_le_pow_left (by omega) ds))
  have hmain : ComputableInPolyTime
      (fun x : ChainInput => certify S T coins x.key.parameter x.key.secret x.bits)
      encChainInput encCertState := by
    refine (ComputableInPolyTime.foldlWith_spec
      (encP := encPair encUnary encBits) (encA := encBool) (encL := encBits)
      (par := fun x : ChainInput => (x.key.parameter, x.key.secret)) (list := ChainInput.bits)
      (init := fun x => (⟨[], nodeKey S T coins x.key.parameter x.key.secret [], []⟩ : CertState))
      (step := fun par state a => certifyStep S T coins par.1 par.2 state a)
      (by fun_prop) (by fun_prop)
      (encCertState_mk_polyTime (.const [])
        ((((by fun_prop : ComputableInPolyTime (fun x : ChainInput =>
            (x.key.parameter, x.key.secret)) encChainInput (encPair encUnary encBits)).prod
          (.const [])).trans (computableInPolyTime_nodeKey (T := T) hcoins)))
        (.const []))
      (computableInPolyTime_certifyStep (T := T) hcoins)
      (fun x consumed state => state.node = consumed ∧
        state.keyPair = nodeKey S T coins x.key.parameter x.key.secret consumed ∧
        state.certificates.length = consumed.length ∧
        ∀ e ∈ state.certificates, e.1.length ≤ Bk x ∧ e.2.length ≤ Bs x)
      (fun x => ⟨rfl, rfl, rfl, by simp⟩) ?_
      (size := fun x => 2 * x.bits.length + 6 * Bk x + 5 +
        x.bits.length * (4 * Bk x + 2 * Bs x + 3))
      ?_ ?_).1
    · rintro x consumed ⟨path, key, certs⟩ a hprefix ⟨hpath, hkey, hlen, hcerts⟩
      dsimp only at hpath hkey hlen hcerts
      have hconsumed : consumed.length + 1 ≤ x.bits.length := by simpa using hprefix.length_le
      subst hpath hkey
      refine ⟨rfl, rfl, by simp [certifyStep, hlen], fun e he => ?_⟩
      simp only [certifyStep, List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact hcerts e he
      · have hk := hkeyLe x (path := path) (by omega)
        have hk' := hkeyLe x (path := path ++ [a]) (by simp; omega)
        exact ⟨hk'.1, hsigLe x (by omega) hk.2 (by cases a <;> simp) hk'.1⟩
    · growth_poly
    · rintro x consumed ⟨path, key, certs⟩ hprefix ⟨hpath, hkey, hlen, hcerts⟩
      dsimp only at hpath hkey hlen hcerts
      have hconsumed : consumed.length ≤ x.bits.length := hprefix.length_le
      have hk := hkeyLe x hconsumed
      have hlist : (encList (encPair encBits encBits) certs).length ≤
          certs.length * (2 * (2 * Bk x + 1 + Bs x) + 1) :=
        length_encList_le _ _ fun e he => by
          have := hcerts e he; simp only [length_encPair, encBits_apply]; omega
      simp only [encCertState_apply, encCertStateFields, length_encPair, encBits_apply, hpath, hkey]
      rw [hlen] at hlist
      have := Nat.mul_le_mul hconsumed
        (show 2 * (2 * Bk x + 1 + Bs x) + 1 ≤ 4 * Bk x + 2 * Bs x + 3 by omega)
      omega
  have hbridge : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => (⟨⟨p.1.1, p.1.2⟩, p.2⟩ : ChainInput))
      (encPair (encPair encUnary encBits) encBits) encChainInput := by fun_prop
  exact (hmain.comp hbridge).of_enc_eq fun _ => rfl

include hcoins in
/-- Signing at a given leaf is computable in polynomial time. -/
theorem computableInPolyTime_signWithLeaf :
    ComputableInPolyTime
      (fun (((n, k), leaf, msg) : (ℕ × List Bool) × List Bool × List Bool) =>
        signWithLeaf S T coins n k leaf msg)
      (encPair (encPair encUnary encBits) (encPair encBits encBits)) encBits := by
  have hp1 := ComputableInPolyTime.fst (encPair encUnary encBits) (encPair encBits encBits)
  have hp2 := ComputableInPolyTime.snd (encPair encUnary encBits) (encPair encBits encBits)
  have hlen1 := hp2.fst'.length_bits_comp.unary_sub' (.const 1)
  have hc := (hp1.prod (hp2.fst'.bitsTakeWithInput hlen1)).trans
    (computableInPolyTime_certify (T := T) hcoins)
  have hcNode := encCertState_node_polyTime hc
  have hcKey := encCertState_keyPair_polyTime hc
  have hcCerts := encCertState_certificates_polyTime hc
  have hsig := ((hp1.snd'.prod (hcNode.prod hcKey.snd')).prod
    (((hp2.fst'.bitsGetDWithInput hlen1 false).trans (.of_finite Bool.toNat)).prod hp2.snd')).trans
    (computableInPolyTime_signAt (T := T) hcoins)
  simpa only [signWithLeaf, encodeSignature, List.dropLast_eq_take, List.getLastD_eq_getLast?,
    List.getLast?_eq_getElem?, ← List.getD_eq_getElem?_getD] using
    (hp2.fst'.prod (hcCerts.prod hsig)).encoding_comp

variable (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
  (hdepth : ComputableInPolyTime depth encUnary encUnary)

include hcoins hkeyLen in
/-- Key generation is uniformly strict PPT. -/
theorem isPPTOn_keyGen :
    IsPPTOn encUnary (encPair encBits encBits) (keyGen S T coins keyLen) := by
  have hp1 := ComputableInPolyTime.fst encUnary encBits
  have hp2 := ComputableInPolyTime.snd encUnary encBits
  exact IsPPTOn.bind_with (left := encBits) (ComputableInPolyTime.sampleList hkeyLen)
    (((hp1.prod (((hp1.prod hp2).prod (.const [])).trans
      (computableInPolyTime_nodeKey (T := T) hcoins)).fst').encoding_comp.prod
      (hp1.prod hp2).encoding_comp).isPPTOn)

include hcoins hdepth in
/-- Signing is uniformly strict PPT. -/
theorem isPPTOn_sign :
    IsPPTOn (encPair encBits encBits) encBits
      (fun p => sign S T coins depth p.1 p.2) := by
  have hk := (ComputableInPolyTime.fst encBits encBits).trans keyDecoder.computableInPolyTime
  have hp1 := ComputableInPolyTime.fst (encPair encBits encBits) encBits
  exact IsPPTOn.ite
    ((ComputableInPolyTime.snd encBits encBits).length_bits_comp.unary_eq' hk.fst')
    (IsPPTOn.bind_with (left := encBits)
      (ComputableInPolyTime.sampleList (hk.fst'.trans hdepth))
      (((hp1.trans hk).prod
        ((ComputableInPolyTime.snd (encPair encBits encBits) encBits).prod hp1.snd')).trans
        (computableInPolyTime_signWithLeaf (T := T) hcoins)).isPPTOn)
    (ComputableInPolyTime.const []).isPPTOn

/-- Input bundle for `chainCheck`. -/
private structure ChainCheckInput where
  root : List Bool
  leaf : List Bool
  certificates : List (List Bool × List Bool)

private enc_structure encChainCheckInput : ChainCheckInput where
  root : encBits,
  leaf : encBits,
  certificates : (encList (encPair encBits encBits))

variable (S) in
/-- The chain check of `verify`: fold the certificates along the leaf's prefix from `root`. -/
private def chainCheck (root leaf : List Bool) (certs : List (List Bool × List Bool)) :
    Bool × List Bool :=
  ((leaf.take (leaf.length - 1)).zip certs).foldl (verifyStep S) (true, root)

omit hcoins in
private theorem computableInPolyTime_chainCheck :
    ComputableInPolyTime
      (fun q : ChainCheckInput => chainCheck S q.root q.leaf q.certificates)
      encChainCheckInput (encPair encBool encBits) := by
  have hzip : ComputableInPolyTime
      (fun q : ChainCheckInput =>
        (q.leaf.take (q.leaf.length - 1)).zip q.certificates)
      encChainCheckInput (encList (encPair encBool (encPair encBits encBits))) :=
    (ComputableInPolyTime.zip encBool (encPair encBits encBits)).comp
      ((ComputableInPolyTime.bitsToList.comp (by fun_prop)).prod (by fun_prop))
  have hstep' : ComputableInPolyTime
      (fun p : (Bool × (Bool × List Bool)) × (Bool × (List Bool × List Bool)) =>
        verifyStep S p.1.2 p.2)
      (encPair (encPair encBool (encPair encBool encBits))
        (encPair encBool (encPair encBits encBits)))
      (encPair encBool encBits) := by
    have hp := ComputableInPolyTime.id'
      (encIn := encPair (encPair encBool (encPair encBool encBits))
        (encPair encBool (encPair encBits encBits)))
    have hst := hp.fst'.snd'
    have he := hp.snd'
    exact ((hst.fst'.bool_and'
      (S.verify_polyTime.comp
        (hst.snd'.prod
          (((ComputableInPolyTime.of_finite Bool.toNat).comp he.fst').prod
            he.snd')))).prod he.snd'.fst').of_enc_eq fun ⟨⟨_, _, _⟩, _, _, _⟩ => rfl
  refine ComputableInPolyTime.foldlWith_of_bounded_growth
    (encP := encBool) (encA := encPair encBool (encPair encBits encBits))
    (encL := encList (encPair encBool (encPair encBits encBits)))
    (par := fun _ => false)
    (list := fun q : ChainCheckInput =>
      (q.leaf.take (q.leaf.length - 1)).zip q.certificates)
    (init := fun q => (true, q.root))
    (step := fun _ state e => verifyStep S state e)
    (.const false) hzip (by fun_prop) hstep'
    (growth := fun q => (encChainCheckInput q).length + 3)
    (PolyBounded.self.add (.const 3)) ?_
  rintro ⟨root, leaf, certs⟩ ⟨ok, curPk⟩ ⟨bit, childPk, sig⟩ he
  have hmem := length_le_encList_of_mem (encPair encBits encBits) (List.of_mem_zip he).2
  have hle : (encList (encPair encBits encBits) certs).length ≤
      (encChainCheckInput ⟨root, leaf, certs⟩).length := by
    enc_len [encChainCheckInput_apply]
  simp only [verifyStep, length_encPair, encBits_apply, encBool_apply, List.length_singleton]
    at hmem ⊢
  omega

omit hcoins in
include hdepth in
/-- Verification is computable in polynomial time. -/
theorem computableInPolyTime_verify :
    ComputableInPolyTime
      (fun ((pk, msg, sig) : List Bool × List Bool × List Bool) => verify S depth pk msg sig)
      (encPair encBits (encPair encBits encBits)) encBool := by
  have hp1 := ComputableInPolyTime.fst encBits (encPair encBits encBits)
  have hp2 := ComputableInPolyTime.snd encBits (encPair encBits encBits)
  have hk := hp1.trans keyDecoder.computableInPolyTime
  have hdp := hk.fst'.trans hdepth
  have hs := hp2.snd'.trans signatureDecoder.computableInPolyTime
  have hleaf := hs.fst'
  have hcerts := hs.snd'.fst'
  have hr := (encChainCheckInput_mk_polyTime hk.snd' hleaf hcerts).trans
    (computableInPolyTime_chainCheck (S := S))
  have hlast := hleaf.bitsGetDWithInput (hleaf.length_bits_comp.unary_sub' (.const 1)) false
  simpa only [verify, chainCheck, List.dropLast_eq_take, List.getLastD_eq_getLast?,
    List.getLast?_eq_getElem?, ← List.getD_eq_getElem?_getD] using
    (((hleaf.length_bits_comp.unary_beq' hdp).bool_and'
      (((hcerts.trans (.length_list _)).unary_add' (.const 1)).unary_beq' hdp)).bool_and'
      hr.fst').bool_and'
      ((hr.snd'.prod ((hlast.trans (.of_finite Bool.toNat)).prod
        (hp2.fst'.prod hs.snd'.snd'))).trans S.verify_polyTime)

end Efficiency

variable (S T coins keyLen depth) in
/-- **The stateless tree signature scheme** ([BonehShoup2023], Section 14.6.3, Fig. 14.7) over an
indexed scheme `S` with at least two indices, seeded by `T`, with node coins from `coins`, secrets
of length `keyLen n` and trees of depth `depth n ≥ 1`. -/
noncomputable def scheme
    (hcoins : ComputableInPolyTime
      (fun ((k, input, length) : List Bool × List Bool × ℕ) => coins k input length)
      (encPair encBits (encPair encBits encUnary)) encBits)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hcap : ∀ n, 2 ≤ S.capacity n) (hdepth_pos : ∀ n, 1 ≤ depth n) : SignatureScheme where
  keyGen := keyGen S T coins keyLen
  sign := sign S T coins depth
  verify := verify S depth
  keyGen_ppt := isPPTOn_keyGen hcoins hkeyLen
  sign_ppt := isPPTOn_sign hcoins hdepth
  verify_polyTime := computableInPolyTime_verify hdepth
  verify_sign n keys hkeys msg hmsg sig hsig :=
    verify_sign hcap hdepth_pos n keys hkeys msg hmsg sig hsig

end TreeSignature

end Cslib.Crypto
