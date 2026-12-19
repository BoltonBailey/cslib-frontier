/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Computational.HashAndSign
public import CslibFrontier.Crypto.Computational.WordSignature
public import CslibFrontier.Crypto.Protocols.CompositeSig.Spec
public import CslibFrontier.Crypto.Protocols.Signature.RandomOracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Hybrid Composite Signature Combiner and EUF-CMA Reductions (RFC 10073)

Formalizes the canonical word-level PQ/T composite signature combiner mirroring LAMPS Composite
ML-DSA ([RFC 10073](https://www.rfc-editor.org/rfc/rfc10073), Sections 2.2, 3.1–3.3, and 9.2.1;
[RFC 10082](https://www.rfc-editor.org/rfc/rfc10082), Section 3) over two arbitrary
`Cslib.Crypto.WordSignatureScheme` components `S₁` (post-quantum) and `S₂` (traditional) and a
keyed polynomial-time pre-hash family `H`:

* **Domain-separated framing (`domainTagBits`, `framedRep`):** encodes the RFC 10073 fixed header
  `Prefix || Label || len(ctx) || ctx` as a big-endian bit string and forms
  `M' = tag ++ H hk msg`. `domainTagBits_append_digest_eq` bridges this bit representation directly
  to `Spec.messageRepresentativeFromDigest`, and `domainTagBits_append_inj` proves global
  cross-algorithm, cross-context injectivity on arbitrary digest bit strings.
* **Canonical `WordSignatureScheme` (`compositeScheme`):** independently generates component key
  pairs `(pk₁, sk₁) ← S₁.keyGen n`, `(pk₂, sk₂) ← S₂.keyGen n`, and a uniform `n`-bit hash key
  `hk ← {0, 1}^n`; signs `M'` with both components; and verifies canonical signature encoding
  together with both component verifications.
* **Hybrid EUF-CMA security (`eufCma_of_left`, `eufCma_of_right`, `eufCma_of_either`):**
  composite signing is `WordSignatureScheme.EUFCMA` if *either* `S₁.EUFCMA` *or* `S₂.EUFCMA` holds
  together with `CollisionResistant H` (RFC 10073, Section 9.2.1), via explicit uniform strict
  oracle-PPT reductions `leftForger` and `rightForger` and collision extractor `eufCollisionFinder`
  with tight loss factor `1`.
* **Typed ROM combiner bridge (`compositeROMScheme`, `compositeROMScheme_correct`):** pairs two
  `ROMSignature.Scheme` components (such as `SigmaProtocol.schnorrROMScheme`, [Schnorr1991]) over a
  shared random oracle with preserved completeness.

## Main definitions

* `Cslib.Crypto.CompositeSig.CompositePK`, `CompositeSK`, `CompositeSigVal` and their binary
  codecs `encCompositePK`/`compositePKDecoder`, `encCompositeSK`/`compositeSKDecoder`,
  `encCompositeSig`/`compositeSigDecoder`.
* `Cslib.Crypto.CompositeSig.domainTagBits`, `Cslib.Crypto.CompositeSig.framedRep`: RFC 10073
  domain-tag bit framing and composite message representative.
* `Cslib.Crypto.CompositeSig.compositeKeyGen`, `compositeSign`, `compositeVerify`,
  `compositeScheme`: canonical `WordSignatureScheme` composite combiner.
* `Cslib.Crypto.CompositeSig.leftForger`, `rightForger`, `eufCollisionFinder`: explicit PPT
  reductions to `S₁`, `S₂`, and `H`.
* `Cslib.Crypto.CompositeSig.compositeROMScheme`: typed ROM signature combiner pairing two
  `ROMSignature.Scheme` components over a shared random oracle.

## Main results

* `Cslib.Crypto.CompositeSig.domainTagBits_append_digest_eq`,
  `Cslib.Crypto.CompositeSig.domainTagBits_append_inj`: bit-exact bridge to L1 RFC 10073 byte
  framing and cross-algorithm injectivity.
* `Cslib.Crypto.CompositeSig.succProbability_eufCmaGame_le_left`,
  `Cslib.Crypto.CompositeSig.succProbability_eufCmaGame_le_right`: tight loss-1 concrete EUF-CMA
  reduction bounds to both component schemes plus `H`.
* `Cslib.Crypto.CompositeSig.isOraclePPT_leftForger`, `isOraclePPT_rightForger`,
  `isPPT_eufCollisionFinder`: uniform strict (oracle-)PPT efficiency witnesses.
* `Cslib.Crypto.CompositeSig.eufCma_of_left`, `eufCma_of_right`, `eufCma_of_either`: hybrid
  asymptotic EUF-CMA security theorems (RFC 10073, Section 9.2.1).
* `Cslib.Crypto.CompositeSig.compositeROMScheme_correct`: completeness for typed ROM composites.

## References

* M. Ounsworth, J. Gray, M. Pala, J. Klaußner, S. Fluhrer,
  *Composite Module-Lattice-Based Digital Signature Algorithm (ML-DSA) for Use in X.509 Public Key
  Infrastructure*, [RFC 10073](https://www.rfc-editor.org/rfc/rfc10073), November 2026,
  Sections 2.2, 3.1–3.3, and 9.2.1.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 13.1 (Attack Game 13.1 and Definition 13.2).
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 13.3 (hash-and-sign paradigm).
-/

@[expose] public section

namespace Cslib.Crypto.CompositeSig

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Domain records and polynomial-time codecs -/

/-- Composite public key bundling the post-quantum public key, traditional public key, and
pre-hash key (corresponding to `SerializePublicKey` plus the keyed pre-hash parameter). -/
structure CompositePK where
  /-- Post-quantum component public key (e.g., ML-DSA). -/
  pqPK : List Bool
  /-- Traditional component public key (e.g., Ed25519 or Schnorr). -/
  tradPK : List Bool
  /-- Uniform public key for the keyed pre-hash family `H`. -/
  hashKey : List Bool
  deriving DecidableEq, Repr

/-- Composite secret key bundling both component signing keys and the pre-hash key. -/
structure CompositeSK where
  /-- Post-quantum component secret key. -/
  pqSK : List Bool
  /-- Traditional component secret key. -/
  tradSK : List Bool
  /-- Uniform public key for the keyed pre-hash family `H`. -/
  hashKey : List Bool
  deriving DecidableEq, Repr

/-- Composite signature value pairing the post-quantum and traditional component signatures. -/
structure CompositeSigVal where
  /-- Post-quantum component signature. -/
  pqSig : List Bool
  /-- Traditional component signature. -/
  tradSig : List Bool
  deriving DecidableEq, Repr

/-- Encoding and total polynomial-time decoder for `CompositePK`. -/
dec_structure encCompositePK compositePKDecoder : CompositePK where
  pqPK : Decoder.bits,
  tradPK : Decoder.bits,
  hashKey : Decoder.bits

/-- Encoding and total polynomial-time decoder for `CompositeSK`. -/
dec_structure encCompositeSK compositeSKDecoder : CompositeSK where
  pqSK : Decoder.bits,
  tradSK : Decoder.bits,
  hashKey : Decoder.bits

/-- Encoding and total polynomial-time decoder for `CompositeSigVal`. -/
dec_structure encCompositeSig compositeSigDecoder : CompositeSigVal where
  pqSig : Decoder.bits,
  tradSig : Decoder.bits

/-! ### Bit-level RFC 10073 domain framing -/

/-- Big-endian bit encoding of the RFC 10073 message-representative header
`Prefix || Label || len(ctx) || ctx`. -/
def domainTagBits (alg : Algorithm) (ctx : List Byte) : List Bool :=
  bytesToBitsBE (compositePrefix ++ alg.label ++ [Fin.ofNat 256 ctx.length] ++ ctx)

/-- Exact bit-level bridge between `domainTagBits` and the L1 RFC 10073 byte-level
`messageRepresentativeFromDigest`. -/
theorem domainTagBits_append_digest_eq {alg : Algorithm} {ctx digest m' : List Byte}
    (h : messageRepresentativeFromDigest alg ctx digest = some m') :
    domainTagBits alg ctx ++ bytesToBitsBE digest = bytesToBitsBE m' := by
  unfold messageRepresentativeFromDigest at h
  split_ifs at h with hctx
  · injection h with hm'
    subst hm'
    rw [domainTagBits, ← bytesToBitsBE_append]

/-- **Cross-algorithm bit-level domain-separation injectivity:** for any valid contexts
(`ctx₁.length ≤ 255`, `ctx₂.length ≤ 255`) and arbitrary digest bit strings `d₁, d₂`, equal
RFC 10073 framed bit representatives determine `(alg, ctx, d)` uniquely. -/
theorem domainTagBits_append_inj {alg₁ alg₂ : Algorithm} {ctx₁ ctx₂ : List Byte}
    {d₁ d₂ : List Bool} (hc₁ : ctx₁.length ≤ 255) (hc₂ : ctx₂.length ≤ 255)
    (h : domainTagBits alg₁ ctx₁ ++ d₁ = domainTagBits alg₂ ctx₂ ++ d₂) :
    alg₁ = alg₂ ∧ ctx₁ = ctx₂ ∧ d₁ = d₂ := by
  have hsplitTag (alg : Algorithm) (ctx : List Byte) (d : List Bool) :
      domainTagBits alg ctx ++ d =
        bytesToBitsBE compositePrefix ++
          (bytesToBitsBE alg.label ++
            (bytesToBitsBE [Fin.ofNat 256 ctx.length] ++ (bytesToBitsBE ctx ++ d))) := by
    simp only [domainTagBits, bytesToBitsBE_append, List.append_assoc]
  rw [hsplitTag, hsplitTag] at h
  have h1 : bytesToBitsBE alg₁.label ++
      (bytesToBitsBE [Fin.ofNat 256 ctx₁.length] ++ (bytesToBitsBE ctx₁ ++ d₁)) =
      bytesToBitsBE alg₂.label ++
      (bytesToBitsBE [Fin.ofNat 256 ctx₂.length] ++ (bytesToBitsBE ctx₂ ++ d₂)) :=
    List.append_cancel_left h
  have halg : alg₁ = alg₂ := by
    by_contra hne
    have hnot (a b : Algorithm) (r₁ r₂ : List Bool) (hab : a ≠ b)
        (hle : a.label.length ≤ b.label.length)
        (heq : bytesToBitsBE a.label ++ r₁ = bytesToBitsBE b.label ++ r₂) : False := by
      have htake := congrArg (List.take (8 * a.label.length)) heq
      have htake₂ : List.take (8 * a.label.length) (bytesToBitsBE b.label) =
          bytesToBitsBE (b.label.take a.label.length) := by
        conv_lhs => rw [← List.take_append_drop a.label.length b.label, bytesToBitsBE_append]
        rw [List.take_left' (by simp [Nat.min_eq_left hle])]
      rw [List.take_left' (length_bytesToBitsBE _),
        List.take_append_of_le_length (by simp [hle]), htake₂] at htake
      exact Algorithm.label_not_prefix_of_ne hab
        (bytesToBitsBE_injective htake ▸ List.take_prefix _ _)
    rcases le_total alg₁.label.length alg₂.label.length with hle | hle
    · exact hnot alg₁ alg₂ _ _ hne hle h1
    · exact hnot alg₂ alg₁ _ _ (Ne.symm hne) hle h1.symm
  subst halg
  have h2 : bytesToBitsBE [Fin.ofNat 256 ctx₁.length] ++ (bytesToBitsBE ctx₁ ++ d₁) =
      bytesToBitsBE [Fin.ofNat 256 ctx₂.length] ++ (bytesToBitsBE ctx₂ ++ d₂) :=
    List.append_cancel_left h1
  obtain ⟨hbyteBits, hrest⟩ := List.append_inj h2 (by simp)
  have hbyte : [Fin.ofNat 256 ctx₁.length] = [Fin.ofNat 256 ctx₂.length] :=
    bytesToBitsBE_injective hbyteBits
  have hlen : ctx₁.length = ctx₂.length := by
    have hv := congrArg Fin.val (List.cons.inj hbyte).1
    simp only [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : ctx₁.length < 256),
      Nat.mod_eq_of_lt (by omega : ctx₂.length < 256)] at hv
    exact hv
  obtain ⟨hctxBits, hd⟩ := List.append_inj hrest (by simp [hlen])
  exact ⟨rfl, bytesToBitsBE_injective hctxBits, hd⟩

/-- Bit-level RFC 10073 framed message representative `tag ++ H hk msg`. -/
def framedRep (tag : List Bool) (H : List Bool → List Bool → List Bool)
    (hk msg : List Bool) : List Bool :=
  tag ++ H hk msg

/-- Equal `framedRep` outputs under the same `tag` yield equal hash digests `H hk m₁ = H hk m₂`. -/
@[simp, scoped grind =] theorem framedRep_eq_iff (tag : List Bool)
    (H : List Bool → List Bool → List Bool) (hk m₁ m₂ : List Bool) :
    framedRep tag H hk m₁ = framedRep tag H hk m₂ ↔ H hk m₁ = H hk m₂ := by
  simp [framedRep]

/-! ### Canonical composite `WordSignatureScheme` -/

section Scheme

variable (S₁ S₂ : WordSignatureScheme) (H : List Bool → List Bool → List Bool) (tag : List Bool)

/-- Composite key generation (RFC 10073, Section 3.1): independently generate `(pk₁, sk₁)` for
`S₁`, `(pk₂, sk₂)` for `S₂`, and a uniform `n`-bit pre-hash key `hk`. -/
noncomputable def compositeKeyGen (n : ℕ) : ProbComp (List Bool × List Bool) := do
  let (pk₁, sk₁) ← S₁.keyGen n
  let (pk₂, sk₂) ← S₂.keyGen n
  let hk ← BitString.sampleList n
  return (encCompositePK ⟨pk₁, pk₂, hk⟩, encCompositeSK ⟨sk₁, sk₂, hk⟩)

/-- Composite signing (RFC 10073, Section 3.2): decode `(sk₁, sk₂, hk)`, compute
`m' = framedRep tag H hk msg`, independently sign `m'` under `S₁` and `S₂`, and serialize
`(σ₁, σ₂)`. -/
def compositeSign (sk msg : List Bool) : ProbComp (List Bool) := do
  let skRec := compositeSKDecoder.decode sk
  let m' := framedRep tag H skRec.hashKey msg
  let σ₁ ← S₁.sign skRec.pqSK m'
  let σ₂ ← S₂.sign skRec.tradSK m'
  return encCompositeSig ⟨σ₁, σ₂⟩

/-- Composite verification (RFC 10073, Section 3.3): decode `(pk₁, pk₂, hk)` and `(σ₁, σ₂)`, check
canonical signature serialization, and verify both `S₁` and `S₂` on
`m' = framedRep tag H hk msg`. -/
def compositeVerify (pk msg sig : List Bool) : Bool :=
  let pkRec := compositePKDecoder.decode pk
  let sigRec := compositeSigDecoder.decode sig
  let m' := framedRep tag H pkRec.hashKey msg
  (sig == encCompositeSig sigRec) && S₁.verify pkRec.pqPK m' sigRec.pqSig &&
    S₂.verify pkRec.tradPK m' sigRec.tradSig

@[scoped grind =] theorem compositeSign_enc (sk₁ sk₂ hk msg : List Bool) :
    compositeSign S₁ S₂ H tag (encCompositeSK ⟨sk₁, sk₂, hk⟩) msg = (do
      let σ₁ ← S₁.sign sk₁ (framedRep tag H hk msg)
      let σ₂ ← S₂.sign sk₂ (framedRep tag H hk msg)
      return encCompositeSig ⟨σ₁, σ₂⟩) := by
  unfold compositeSign
  rw [compositeSKDecoder.decode_enc]

@[scoped grind =] theorem compositeVerify_enc (pk₁ pk₂ hk msg sig : List Bool) :
    compositeVerify S₁ S₂ H tag (encCompositePK ⟨pk₁, pk₂, hk⟩) msg sig =
      let sigRec := compositeSigDecoder.decode sig
      let m' := framedRep tag H hk msg
      (sig == encCompositeSig sigRec) && S₁.verify pk₁ m' sigRec.pqSig &&
        S₂.verify pk₂ m' sigRec.tradSig := by
  unfold compositeVerify
  rw [compositePKDecoder.decode_enc]

@[scoped grind =] theorem compositeVerify_enc_sig (pk₁ pk₂ hk msg σ₁ σ₂ : List Bool) :
    compositeVerify S₁ S₂ H tag (encCompositePK ⟨pk₁, pk₂, hk⟩) msg
        (encCompositeSig ⟨σ₁, σ₂⟩) =
      (S₁.verify pk₁ (framedRep tag H hk msg) σ₁ &&
        S₂.verify pk₂ (framedRep tag H hk msg) σ₂) := by
  unfold compositeVerify
  rw [compositePKDecoder.decode_enc, compositeSigDecoder.decode_enc]
  simp

/-- Support characterization for `compositeKeyGen`. -/
theorem mem_support_compositeKeyGen {n : ℕ} {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (compositeKeyGen S₁ S₂ n)).support) :
    ∃ pk₁ sk₁ pk₂ sk₂ hk,
      (pk₁, sk₁) ∈ (ProbComp.eval (S₁.keyGen n)).support ∧
      (pk₂, sk₂) ∈ (ProbComp.eval (S₂.keyGen n)).support ∧
      hk.length = n ∧
      keys = (encCompositePK ⟨pk₁, pk₂, hk⟩, encCompositeSK ⟨sk₁, sk₂, hk⟩) := by
  supp_cases hkeys [compositeKeyGen, BitString.eval_sampleList] with
    ⟨⟨pk₁, sk₁⟩, h₁, ⟨pk₂, sk₂⟩, h₂, hk, hhk, rfl⟩
  exact ⟨pk₁, sk₁, pk₂, sk₂, hk, h₁, h₂,
    BitString.length_of_mem_support_uniformList hhk, rfl⟩

/-- Constructing a supported composite key pair from supported component keys and hash key. -/
theorem mem_support_compositeKeyGen_mk {n : ℕ} {pk₁ sk₁ pk₂ sk₂ hk : List Bool}
    (hk₁ : (pk₁, sk₁) ∈ (ProbComp.eval (S₁.keyGen n)).support)
    (hk₂ : (pk₂, sk₂) ∈ (ProbComp.eval (S₂.keyGen n)).support)
    (hhk : hk ∈ (BitString.uniformList n).support) :
    (encCompositePK ⟨pk₁, pk₂, hk⟩, encCompositeSK ⟨sk₁, sk₂, hk⟩) ∈
      (ProbComp.eval (compositeKeyGen S₁ S₂ n)).support := by
  simp only [compositeKeyGen, BitString.eval_sampleList, pmf_norm, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff]
  exact ⟨(pk₁, sk₁), hk₁, (pk₂, sk₂), hk₂, hk, hhk, rfl⟩

/-- Constructing a supported composite signature from supported component signatures. -/
theorem mem_support_compositeSign_mk {sk₁ sk₂ hk msg σ₁ σ₂ : List Bool}
    (hσ₁ : σ₁ ∈ (ProbComp.eval (S₁.sign sk₁ (framedRep tag H hk msg))).support)
    (hσ₂ : σ₂ ∈ (ProbComp.eval (S₂.sign sk₂ (framedRep tag H hk msg))).support) :
    encCompositeSig ⟨σ₁, σ₂⟩ ∈
      (ProbComp.eval (compositeSign S₁ S₂ H tag (encCompositeSK ⟨sk₁, sk₂, hk⟩) msg)).support := by
  simp only [compositeSign_enc, pmf_norm, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
  exact ⟨σ₁, hσ₁, σ₂, hσ₂, rfl⟩

/-- Completeness of `compositeSign` / `compositeVerify` (RFC 10073, Sections 3.1–3.3). -/
theorem verify_sign_composite (n : ℕ) (pk sk : List Bool)
    (hkeys : (pk, sk) ∈ (ProbComp.eval (compositeKeyGen S₁ S₂ n)).support)
    (msg sig : List Bool)
    (hsig : sig ∈ (ProbComp.eval (compositeSign S₁ S₂ H tag sk msg)).support) :
    compositeVerify S₁ S₂ H tag pk msg sig = true := by
  rcases mem_support_compositeKeyGen S₁ S₂ hkeys with
    ⟨pk₁, sk₁, pk₂, sk₂, hk, h₁, h₂, _, hpair⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
  rw [compositeSign_enc] at hsig
  supp_cases hsig with ⟨σ₁, hσ₁, σ₂, hσ₂, rfl⟩
  rw [compositeVerify_enc_sig, S₁.verify_sign n pk₁ sk₁ h₁ _ σ₁ hσ₁,
    S₂.verify_sign n pk₂ sk₂ h₂ _ σ₂ hσ₂]
  rfl

@[program_certificate]
theorem isPPTOn_compositeKeyGen :
    IsPPTOn encUnary (encProd encBits encBits) (compositeKeyGen S₁ S₂) := by
  have _ := S₁.keyGen_ppt
  have _ := S₂.keyGen_ppt
  realize_ppt [compositeKeyGen]

@[program_certificate]
theorem isPPTOn_compositeSign
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits) :
    IsPPTOn (encProd encBits encBits) encBits (fun p => compositeSign S₁ S₂ H tag p.1 p.2) := by
  have _ := S₁.sign_ppt
  have _ := S₂.sign_ppt
  realize_ppt [compositeSign, framedRep]

@[fun_prop]
theorem computableInPolyTime_compositeVerify
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits) :
    ComputableInPolyTime (fun ⟨pk, msg, sig⟩ => compositeVerify S₁ S₂ H tag pk msg sig)
      (encProd encBits (encProd encBits encBits)) encBool := by
  have _ := S₁.verify_polyTime
  have _ := S₂.verify_polyTime
  realize_ppt [compositeVerify, framedRep]

/-- Canonical `WordSignatureScheme` for LAMPS-style PQ/T composite signatures with domain tag
`tag` and pre-hash `H`. -/
noncomputable def compositeScheme
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits) : WordSignatureScheme where
  keyGen := compositeKeyGen S₁ S₂
  sign := compositeSign S₁ S₂ H tag
  verify := compositeVerify S₁ S₂ H tag
  keyGen_ppt := isPPTOn_compositeKeyGen S₁ S₂
  sign_ppt := isPPTOn_compositeSign S₁ S₂ H tag hH
  verify_polyTime := computableInPolyTime_compositeVerify S₁ S₂ H tag hH
  verify_sign := verify_sign_composite S₁ S₂ H tag

/-! ### Explicit reductions for hybrid EUF-CMA (and SUF-CMA) security -/

/-- Caller context for simulating `S₂` locally while forwarding `S₁` signing queries externally. -/
private structure SimCaller where
  secParam : ℕ
  extPK : List Bool
  simPK : List Bool
  simSK : List Bool
  hashKey : List Bool

private dec_structure encSimCaller simCallerDecoder : SimCaller where
  secParam : Decoder.unary,
  extPK : Decoder.bits,
  simPK : Decoder.bits,
  simSK : Decoder.bits,
  hashKey : Decoder.bits

/-- Stateless oracle handler for `leftForger`: queries the external `S₁` signing oracle on
`m' = framedRep tag H hk msg` (truncating to `bound n m'.length`), signs `m'` locally under `sk₂`,
and returns `encCompositeSig ⟨σ₁, σ₂⟩`. -/
def leftSigningHandler (S₂ : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (tag sk₂ hk : List Bool) (n : ℕ) (bound : ℕ → ℕ → ℕ)
    (request : Unit × List Bool) : StateT Unit (FunctionOracleComp Unit) (List Bool) := fun _ => do
  let m' := framedRep tag H hk request.2
  let σ₁ ← List.take (bound n m'.length) <$> ProbOracleComp.query ((), m')
  let σ₂ ← ProbOracleComp.sample (S₂.sign sk₂ m')
  return (encCompositeSig ⟨σ₁, σ₂⟩, ())

/-- Stateless oracle handler for `rightForger`: signs `m' = framedRep tag H hk msg` locally under
`sk₁`, queries the external `S₂` signing oracle on `m'` (truncating to `bound n m'.length`), and
returns `encCompositeSig ⟨σ₁, σ₂⟩`. -/
def rightSigningHandler (S₁ : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (tag sk₁ hk : List Bool) (n : ℕ) (bound : ℕ → ℕ → ℕ)
    (request : Unit × List Bool) : StateT Unit (FunctionOracleComp Unit) (List Bool) := fun _ => do
  let m' := framedRep tag H hk request.2
  let σ₁ ← ProbOracleComp.sample (S₁.sign sk₁ m')
  let σ₂ ← List.take (bound n m'.length) <$> ProbOracleComp.query ((), m')
  return (encCompositeSig ⟨σ₁, σ₂⟩, ())

/-- Run a `FunctionOracleComp` against a stateless `Unit`-state handler starting from `()`. -/
def runUnitHandler (handler : Unit × List Bool → StateT Unit (FunctionOracleComp Unit) (List Bool))
    {α : Type} (program : FunctionOracleComp Unit α) : FunctionOracleComp Unit (α × Unit) :=
  (OracleComp.interpret
    (OracleComp.sumHandler
      (fun j => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin j))) handler)
    program).run ()

/-- Run an oracle program against `leftSigningHandler` starting from `()`. -/
def runLeftSim (S₂ : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (tag sk₂ hk : List Bool) (n : ℕ) (bound : ℕ → ℕ → ℕ)
    {α : Type} (program : FunctionOracleComp Unit α) : FunctionOracleComp Unit (α × Unit) :=
  runUnitHandler (leftSigningHandler S₂ H tag sk₂ hk n bound) program

/-- Run an oracle program against `rightSigningHandler` starting from `()`. -/
def runRightSim (S₁ : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (tag sk₁ hk : List Bool) (n : ℕ) (bound : ℕ → ℕ → ℕ)
    {α : Type} (program : FunctionOracleComp Unit α) : FunctionOracleComp Unit (α × Unit) :=
  runUnitHandler (rightSigningHandler S₁ H tag sk₁ hk n bound) program

/-- **Left-component reduction (`S₁`):** given `(n, pk₁)` and oracle access to `S₁.sign sk₁`,
generates fresh `(pk₂, sk₂) ← S₂.keyGen n` and `hk ← {0, 1}^n`, runs `adversary` against
`leftSigningHandler`, and outputs `(framedRep tag H hk mStar, σ₁*)`. Works for both EUF-CMA and
SUF-CMA reductions. -/
noncomputable def leftForger (S₂ : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (tag : List Bool) (bound : ℕ → ℕ → ℕ) (adversary : Forger) : Forger :=
  fun n pk₁ => do
    let (pk₂, sk₂) ← ProbOracleComp.sample (S₂.keyGen n)
    let hk ← ProbOracleComp.sample (BitString.sampleList n)
    let ((mStar, compSig), _) ←
      runLeftSim S₂ H tag sk₂ hk n bound (adversary n (encCompositePK ⟨pk₁, pk₂, hk⟩))
    let sigRec := compositeSigDecoder.decode compSig
    return (framedRep tag H hk mStar, sigRec.pqSig)

/-- **Right-component reduction (`S₂`):** symmetric to `leftForger`, simulating `S₁` locally and
forwarding `S₂` signing queries externally. -/
noncomputable def rightForger (S₁ : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (tag : List Bool) (bound : ℕ → ℕ → ℕ) (adversary : Forger) : Forger :=
  fun n pk₂ => do
    let (pk₁, sk₁) ← ProbOracleComp.sample (S₁.keyGen n)
    let hk ← ProbOracleComp.sample (BitString.sampleList n)
    let ((mStar, compSig), _) ←
      runRightSim S₁ H tag sk₁ hk n bound (adversary n (encCompositePK ⟨pk₁, pk₂, hk⟩))
    let sigRec := compositeSigDecoder.decode compSig
    return (framedRep tag H hk mStar, sigRec.tradSig)

/-- **Pre-hash collision-finding reduction:** given `(n, hk)`, generates fresh keys for both `S₁`
and `S₂`, runs `adversary` against the composite signing oracle, and extracts a colliding message
pair `(mStar, m)` via `HashAndSign.collisionOf`. -/
noncomputable def eufCollisionFinder
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (adversary : Forger) : CollisionFinder :=
  fun n hk => do
    let (pk₁, sk₁) ← S₁.keyGen n
    let (pk₂, sk₂) ← S₂.keyGen n
    let out ← (OracleComp.interpret
      (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifFin j))
        ((compositeScheme S₁ S₂ H tag hH).signingOracle (encCompositeSK ⟨sk₁, sk₂, hk⟩)))
      (adversary n (encCompositePK ⟨pk₁, pk₂, hk⟩))).run []
    return HashAndSign.collisionOf H hk out

/-! ### Uniform strict (oracle-)PPT efficiency witnesses -/

private theorem isOraclePPTOn_leftSigningHandler
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {bound : ℕ → ℕ → ℕ}
    (hbound : ComputableInPolyTime (fun p : ℕ × ℕ => bound p.1 p.2)
      (encProd encUnary encUnary) encUnary) :
    IsOraclePPTOn (Operation := Unit)
      (encProd encSimCaller (encProd (encProd (encFinEnum Unit) encBits) (encFinEnum Unit)))
      (encProd encBits (encFinEnum Unit))
      (fun ⟨c, req, st⟩ =>
        leftSigningHandler S₂ H tag c.simSK c.hashKey c.secParam bound req st) := by
  have _ := S₂.sign_ppt
  realize_ppt [leftSigningHandler, framedRep]

private theorem isOraclePPTOn_rightSigningHandler
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {bound : ℕ → ℕ → ℕ}
    (hbound : ComputableInPolyTime (fun p : ℕ × ℕ => bound p.1 p.2)
      (encProd encUnary encUnary) encUnary) :
    IsOraclePPTOn (Operation := Unit)
      (encProd encSimCaller (encProd (encProd (encFinEnum Unit) encBits) (encFinEnum Unit)))
      (encProd encBits (encFinEnum Unit))
      (fun ⟨c, req, st⟩ =>
        rightSigningHandler S₁ H tag c.simSK c.hashKey c.secParam bound req st) := by
  have _ := S₁.sign_ppt
  realize_ppt [rightSigningHandler, framedRep]

/-- Encoding for the caller tuple `((n, extPK), ((simPK, simSK), hk))` passed to `runLeftSim`
and `runRightSim`. -/
abbrev encSimRunInput :=
  encProd (encProd encUnary encBits) (encProd (encProd encBits encBits) encBits)

private theorem isOraclePPTOn_runUnitHandler_sim
    {prepare : SimCaller → ℕ × List Bool}
    (hprep : ComputableInPolyTime prepare encSimCaller (encProd encUnary encBits))
    {handler : SimCaller → Unit × List Bool → StateT Unit (FunctionOracleComp Unit) (List Bool)}
    (hhandler : IsOraclePPTOn (Operation := Unit)
      (encProd encSimCaller (encProd (encProd (encFinEnum Unit) encBits) (encFinEnum Unit)))
      (encProd encBits (encFinEnum Unit))
      (fun ⟨c, req, st⟩ => handler c req st))
    {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsOraclePPTOn (Operation := Unit) encSimRunInput
      (encProd (encProd encBits encBits) (encFinEnum Unit))
      (fun ⟨⟨n, extPK⟩, ⟨simPK, simSK⟩, hk⟩ =>
        let c : SimCaller := ⟨n, extPK, simPK, simSK, hk⟩
        runUnitHandler (handler c) (adversary (prepare c).1 (prepare c).2)) := by
  have hrun := hadversary.run_interpret_preprocess_open_of_finite
    (input := encSimCaller)
    (operationEncoding := encFinEnum Unit)
    (stateEncoding := encFinEnum Unit)
    (prepare := prepare)
    (handler := handler)
    (initial := fun _ => ())
    hprep hhandler (.const ())
  exact hrun.preprocess
    (input := encSimRunInput)
    (prepare := fun (⟨⟨n, extPK⟩, ⟨simPK, simSK⟩, hk⟩ :
        (ℕ × List Bool) × ((List Bool × List Bool) × List Bool)) =>
      ⟨n, extPK, simPK, simSK, hk⟩)
    (by realize_ppt)

/-- `runLeftSim` preserves uniform strict oracle-PPT when applied to an oracle-PPT adversary. -/
theorem isOraclePPTOn_runLeftSim
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {bound : ℕ → ℕ → ℕ}
    (hbound : ComputableInPolyTime (fun p : ℕ × ℕ => bound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsOraclePPTOn (Operation := Unit) encSimRunInput
      (encProd (encProd encBits encBits) (encFinEnum Unit))
      (fun ⟨⟨n, pk₁⟩, ⟨pk₂, sk₂⟩, hk⟩ =>
        runLeftSim S₂ H tag sk₂ hk n bound (adversary n (encCompositePK ⟨pk₁, pk₂, hk⟩))) :=
  isOraclePPTOn_runUnitHandler_sim
    (prepare := fun c : SimCaller => (c.secParam, encCompositePK ⟨c.extPK, c.simPK, c.hashKey⟩))
    (handler := fun c => leftSigningHandler S₂ H tag c.simSK c.hashKey c.secParam bound)
    (by realize_ppt) (isOraclePPTOn_leftSigningHandler S₂ H tag hH hbound) hadversary

/-- `runRightSim` preserves uniform strict oracle-PPT when applied to an oracle-PPT adversary. -/
theorem isOraclePPTOn_runRightSim
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {bound : ℕ → ℕ → ℕ}
    (hbound : ComputableInPolyTime (fun p : ℕ × ℕ => bound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsOraclePPTOn (Operation := Unit) encSimRunInput
      (encProd (encProd encBits encBits) (encFinEnum Unit))
      (fun ⟨⟨n, pk₂⟩, ⟨pk₁, sk₁⟩, hk⟩ =>
        runRightSim S₁ H tag sk₁ hk n bound (adversary n (encCompositePK ⟨pk₁, pk₂, hk⟩))) :=
  isOraclePPTOn_runUnitHandler_sim
    (prepare := fun c : SimCaller => (c.secParam, encCompositePK ⟨c.simPK, c.extPK, c.hashKey⟩))
    (handler := fun c => rightSigningHandler S₁ H tag c.simSK c.hashKey c.secParam bound)
    (by realize_ppt) (isOraclePPTOn_rightSigningHandler S₁ H tag hH hbound) hadversary

/-- `leftForger` is uniformly strict oracle-PPT whenever `adversary` is oracle-PPT and `H`,
`bound` are polynomial-time. -/
theorem isOraclePPT_leftForger
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {bound : ℕ → ℕ → ℕ}
    (hbound : ComputableInPolyTime (fun p : ℕ × ℕ => bound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsOraclePPT (encProd encBits encBits) (leftForger S₂ H tag bound adversary) := by
  have _ := S₂.keyGen_ppt
  have _ := isOraclePPTOn_runLeftSim S₂ H tag hH hbound hadversary
  realize_ppt [leftForger, framedRep]

/-- `rightForger` is uniformly strict oracle-PPT whenever `adversary` is oracle-PPT and `H`,
`bound` are polynomial-time. -/
theorem isOraclePPT_rightForger
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {bound : ℕ → ℕ → ℕ}
    (hbound : ComputableInPolyTime (fun p : ℕ × ℕ => bound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsOraclePPT (encProd encBits encBits) (rightForger S₁ H tag bound adversary) := by
  have _ := S₁.keyGen_ppt
  have _ := isOraclePPTOn_runRightSim S₁ H tag hH hbound hadversary
  realize_ppt [rightForger, framedRep]

/-- `eufCollisionFinder` is uniformly strict PPT whenever `adversary` is oracle-PPT. -/
@[program_certificate]
theorem isPPT_eufCollisionFinder
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsPPT (encProd encBits encBits) (eufCollisionFinder S₁ S₂ H tag hH adversary) := by
  have _ := S₁.keyGen_ppt
  have _ := S₂.keyGen_ppt
  have hrun := (compositeScheme S₁ S₂ H tag hH).isPPTOn_run_signingOracle hadversary
  dsimp only [ProbOracleComp.runState] at hrun
  have _ := HashAndSign.computableInPolyTime_collisionOf H hH
  realize_ppt [eufCollisionFinder]

/-! ### Oracle simulation lemmas and tight EUF-CMA reduction bounds -/

/-- Generic simulation bridge lifting a single-query equivalence between `compOracle` and a
stateless `Unit`-state handler `handler` interpreted over `extOracle` to full oracle programs. -/
theorem eval_run_unitHandler_sim {SComp SExt α : Type}
    (compOracle : Unit × List Bool → StateT SComp ProbComp (List Bool))
    (extOracle : Unit × List Bool → StateT SExt ProbComp (List Bool))
    (handler : Unit × List Bool → StateT Unit (FunctionOracleComp Unit) (List Bool))
    (f : SComp → SExt) (s₀ : SComp)
    (hstep : ∀ msg st,
      (ProbComp.eval (compOracle ((), msg) st)).map (fun r => (r.1, (), f r.2)) =
        (ProbOracleComp.runWith (fun q state => ProbComp.eval (extOracle q state))
          (handler ((), msg) ()) (f st)).map fun ⟨⟨a, b⟩, c⟩ => (a, b, c))
    (program : FunctionOracleComp Unit α) :
    ProbOracleComp.runWith (fun q state => ProbComp.eval (extOracle q state))
      (runUnitHandler handler program) (f s₀) =
      (ProbComp.eval (ProbOracleComp.runState program compOracle s₀)).map
        (fun r => ((r.1, ()), f r.2)) := by
  rw [ProbOracleComp.runWith_eq_run_interpret, runUnitHandler, ProbOracleComp.runState]
  change _ = PMF.map _ (ProbComp.eval (StateT.run (OracleComp.interpret _ _) s₀))
  rw [ProbOracleComp.eval_run_interpret, ProbOracleComp.run_interpret_run_interpret]
  have hsim := ProbOracleComp.run_interpret_map_state
    (oracle := fun q st => ProbComp.eval (compOracle q st))
    (oracle' := fun q (state : Unit × SExt) =>
      (ProbOracleComp.runWith (fun q' s => ProbComp.eval (extOracle q' s))
        ((handler q).run state.1) state.2).map fun ⟨⟨a, b⟩, c⟩ => (a, b, c))
    (represent := fun st => ((), f st))
    (step := fun ⟨⟨⟩, msg⟩ st => hstep msg st)
    program s₀
  simp only [ProbOracleComp.runWith_eq_run_interpret] at hsim
  rw [← hsim, PMF.map_comp]
  rfl

/-- Interpreting `leftSigningHandler` against `S₁.signingOracle sk₁` has the exact same joint
distribution as running `compositeScheme.signingOracle` while mapping the logged messages along
`framedRep tag H hk`. -/
theorem eval_run_leftSigningHandler
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {n : ℕ} {sk₁ sk₂ hk : List Bool} {bound : ℕ → ℕ → ℕ}
    (hbound : ∀ msg sig, sig ∈ (ProbComp.eval (S₁.sign sk₁ msg)).support →
      sig.length ≤ bound n msg.length)
    {α : Type} (program : FunctionOracleComp Unit α) :
    ProbOracleComp.runWith (fun q state => ProbComp.eval (S₁.signingOracle sk₁ q state))
      (runLeftSim S₂ H tag sk₂ hk n bound program) [] =
      (ProbComp.eval (ProbOracleComp.runState program
        ((compositeScheme S₁ S₂ H tag hH).signingOracle (encCompositeSK ⟨sk₁, sk₂, hk⟩))
        [])).map (fun r => ((r.1, ()), r.2.map (framedRep tag H hk))) := by
  refine eval_run_unitHandler_sim _ _ _ (List.map (framedRep tag H hk)) [] (fun msg queried => ?_)
    program
  simp only [ProbOracleComp.runWith_eq_run_interpret, leftSigningHandler,
    OracleComp.interpret_bind, OracleComp.interpret_map, ProbOracleComp.interpret_query,
    OracleComp.interpret_pure, StateT.run_bind, StateT.run_map, StateT.run_pure,
    ProbOracleComp.run_interpret_sample]
  simp only [StateT.run, WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
    SignatureScheme.signingOracleOn, compositeScheme, compositeSign_enc, ↓reduceIte,
    List.map_cons, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun σ₁ hσ₁ => ?_
  rw [List.take_of_length_le (hbound _ σ₁ hσ₁)]

/-- Symmetric simulation lemma for `rightSigningHandler` against `S₂.signingOracle sk₂`. -/
theorem eval_run_rightSigningHandler
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {n : ℕ} {sk₁ sk₂ hk : List Bool} {bound : ℕ → ℕ → ℕ}
    (hbound : ∀ msg sig, sig ∈ (ProbComp.eval (S₂.sign sk₂ msg)).support →
      sig.length ≤ bound n msg.length)
    {α : Type} (program : FunctionOracleComp Unit α) :
    ProbOracleComp.runWith (fun q state => ProbComp.eval (S₂.signingOracle sk₂ q state))
      (runRightSim S₁ H tag sk₁ hk n bound program) [] =
      (ProbComp.eval (ProbOracleComp.runState program
        ((compositeScheme S₁ S₂ H tag hH).signingOracle (encCompositeSK ⟨sk₁, sk₂, hk⟩))
        [])).map (fun r => ((r.1, ()), r.2.map (framedRep tag H hk))) := by
  refine eval_run_unitHandler_sim _ _ _ (List.map (framedRep tag H hk)) [] (fun msg queried => ?_)
    program
  simp only [ProbOracleComp.runWith_eq_run_interpret, rightSigningHandler,
    OracleComp.interpret_bind, OracleComp.interpret_map, ProbOracleComp.interpret_query,
    OracleComp.interpret_pure, StateT.run_bind, StateT.run_map, StateT.run_pure,
    ProbOracleComp.run_interpret_sample]
  simp only [StateT.run, WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
    SignatureScheme.signingOracleOn, compositeScheme, compositeSign_enc, ↓reduceIte,
    List.map_cons, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun σ₁ _ =>
    PMF.bind_congr_on_support _ _ _ fun σ₂ hσ₂ => ?_
  rw [List.take_of_length_le (hbound _ σ₂ hσ₂)]

/-- Pointwise case-split helper shared by the EUF-CMA and fresh-extraction reduction bounds. -/
theorem euf_pointwise_le (ver₁ ver₂ : Bool) {n : ℕ} {hk mStar sig : List Bool}
    {queried : List (List Bool)} :
    Game.succProbability (PMF.pure (!queried.contains mStar && (ver₁ && ver₂))) ≤
      Game.succProbability (PMF.pure
        (!(queried.map (framedRep tag H hk)).contains (framedRep tag H hk mStar) && ver₁)) +
      Game.succProbability (PMF.pure (isCollision H (fun _ _ => true) n hk
        (HashAndSign.collisionOf H hk ((mStar, sig), queried)).1
        (HashAndSign.collisionOf H hk ((mStar, sig), queried)).2)) := by
  cases hwin : (!queried.contains mStar && (ver₁ && ver₂))
  · simp [Game.succProbability]
  · obtain ⟨hfresh, hver⟩ := Bool.and_eq_true_iff.mp hwin
    obtain ⟨hv₁, _⟩ := Bool.and_eq_true_iff.mp hver
    cases hfind : (queried.find? fun m => H hk m == H hk mStar).isSome
    · have hnotmem : (queried.map (framedRep tag H hk)).contains
          (framedRep tag H hk mStar) = false :=
        Bool.eq_false_iff.mpr fun hmem => by
          obtain ⟨m, hm, hcoll⟩ := List.mem_map.mp (List.contains_iff_mem.mp hmem)
          have hH : H hk m = H hk mStar := (framedRep_eq_iff tag H hk m mStar).mp hcoll
          exact Bool.false_ne_true
            (hfind.symm.trans (List.find?_isSome.mpr ⟨m, hm, beq_iff_eq.mpr hH⟩))
      simp only [hnotmem, hv₁, Bool.not_false, Bool.and_self]
      exact le_add_right le_rfl
    · rw [HashAndSign.isCollision_collisionOf_of_isSome H hfresh hfind]
      exact le_add_left le_rfl

/-- Shared evaluation of `eufCollisionFinder` against `collisionGame` in the canonical
`(k₁, k₂, hk, runComposite)` sampling order. -/
theorem eval_eufCollisionFinder
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (adversary : Forger) (n : ℕ) :
    ProbComp.eval (collisionGame H (fun _ _ => true)
        (eufCollisionFinder S₁ S₂ H tag hH adversary) n) =
      (ProbComp.eval (S₁.keyGen n)).bind fun k₁ =>
        (ProbComp.eval (S₂.keyGen n)).bind fun k₂ =>
          (BitString.uniformList n).bind fun hk =>
            (ProbComp.eval (ProbOracleComp.runState
              (adversary n (encCompositePK ⟨k₁.1, k₂.1, hk⟩))
              ((compositeScheme S₁ S₂ H tag hH).signingOracle (encCompositeSK ⟨k₁.2, k₂.2, hk⟩))
              [])).bind fun out =>
              PMF.pure (isCollision H (fun _ _ => true) n hk
                (HashAndSign.collisionOf H hk out).1 (HashAndSign.collisionOf H hk out).2) := by
  simp only [collisionGame, eufCollisionFinder, ProbOracleComp.runState, StateT.run,
    BitString.eval_sampleList, pmf_norm]
  rw [PMF.bind_comm]
  refine PMF.bind_congr_on_support _ _ _ fun k₁ _ => ?_
  rw [PMF.bind_comm]

/-- Shared evaluation of `S₁.eufCmaGame` for any reduction that samples `(pk₂, sk₂)` and `hk`, runs
`runLeftSim`, and post-processes `(mStar, sig)` via `post hk`. -/
theorem eval_eufCmaGame_leftSim
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {bound : ℕ → ℕ → ℕ} (adversary : Forger)
    (post : List Bool → List Bool × List Bool → List Bool × List Bool) (n : ℕ)
    (hbound : ∀ keys ∈ (ProbComp.eval (S₁.keyGen n)).support,
      ∀ msg sig, sig ∈ (ProbComp.eval (S₁.sign keys.2 msg)).support →
        sig.length ≤ bound n msg.length) :
    ProbComp.eval (S₁.eufCmaGame (fun n pk₁ => do
        let (pk₂, sk₂) ← ProbOracleComp.sample (S₂.keyGen n)
        let hk ← ProbOracleComp.sample (BitString.sampleList n)
        let (out, _) ←
          runLeftSim S₂ H tag sk₂ hk n bound (adversary n (encCompositePK ⟨pk₁, pk₂, hk⟩))
        return post hk out) n) =
      (ProbComp.eval (S₁.keyGen n)).bind fun k₁ =>
        (ProbComp.eval (S₂.keyGen n)).bind fun k₂ =>
          (BitString.uniformList n).bind fun hk =>
            (ProbComp.eval (ProbOracleComp.runState
              (adversary n (encCompositePK ⟨k₁.1, k₂.1, hk⟩))
              ((compositeScheme S₁ S₂ H tag hH).signingOracle (encCompositeSK ⟨k₁.2, k₂.2, hk⟩))
              [])).bind fun ⟨out, queried⟩ =>
              PMF.pure (!(queried.map (framedRep tag H hk)).contains (post hk out).1 &&
                S₁.verify k₁.1 (post hk out).1 (post hk out).2) := by
  simp only [WordSignatureScheme.eufCmaGame, ProbOracleComp.eval_run_interpret,
    OracleComp.interpret_bind, StateT.run_bind, ProbOracleComp.run_interpret_sample,
    OracleComp.interpret_pure, StateT.run_pure, BitString.eval_sampleList, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun k₁ hk₁ =>
    PMF.bind_congr_on_support _ _ _ fun k₂ _ =>
      PMF.bind_congr_on_support _ _ _ fun hk _ => ?_
  have hsim := eval_run_leftSigningHandler S₁ S₂ H tag hH (sk₂ := k₂.2) (hk := hk)
    (hbound k₁ hk₁) (adversary n (encCompositePK ⟨k₁.1, k₂.1, hk⟩))
  rw [ProbOracleComp.runWith_eq_run_interpret] at hsim
  rw [hsim, PMF.bind_map]
  rfl

/-- Symmetric shared evaluation of `S₂.eufCmaGame` for any `runRightSim` reduction. -/
theorem eval_eufCmaGame_rightSim
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {bound : ℕ → ℕ → ℕ} (adversary : Forger)
    (post : List Bool → List Bool × List Bool → List Bool × List Bool) (n : ℕ)
    (hbound : ∀ keys ∈ (ProbComp.eval (S₂.keyGen n)).support,
      ∀ msg sig, sig ∈ (ProbComp.eval (S₂.sign keys.2 msg)).support →
        sig.length ≤ bound n msg.length) :
    ProbComp.eval (S₂.eufCmaGame (fun n pk₂ => do
        let (pk₁, sk₁) ← ProbOracleComp.sample (S₁.keyGen n)
        let hk ← ProbOracleComp.sample (BitString.sampleList n)
        let (out, _) ←
          runRightSim S₁ H tag sk₁ hk n bound (adversary n (encCompositePK ⟨pk₁, pk₂, hk⟩))
        return post hk out) n) =
      (ProbComp.eval (S₁.keyGen n)).bind fun k₁ =>
        (ProbComp.eval (S₂.keyGen n)).bind fun k₂ =>
          (BitString.uniformList n).bind fun hk =>
            (ProbComp.eval (ProbOracleComp.runState
              (adversary n (encCompositePK ⟨k₁.1, k₂.1, hk⟩))
              ((compositeScheme S₁ S₂ H tag hH).signingOracle (encCompositeSK ⟨k₁.2, k₂.2, hk⟩))
              [])).bind fun ⟨out, queried⟩ =>
              PMF.pure (!(queried.map (framedRep tag H hk)).contains (post hk out).1 &&
                S₂.verify k₂.1 (post hk out).1 (post hk out).2) := by
  simp only [WordSignatureScheme.eufCmaGame, ProbOracleComp.eval_run_interpret,
    OracleComp.interpret_bind, StateT.run_bind, ProbOracleComp.run_interpret_sample,
    OracleComp.interpret_pure, StateT.run_pure, BitString.eval_sampleList, pmf_norm]
  rw [PMF.bind_comm]
  refine PMF.bind_congr_on_support _ _ _ fun k₁ _ =>
    PMF.bind_congr_on_support _ _ _ fun k₂ hk₂ =>
      PMF.bind_congr_on_support _ _ _ fun hk _ => ?_
  have hsim := eval_run_rightSigningHandler S₁ S₂ H tag hH (sk₁ := k₁.2) (hk := hk)
    (hbound k₂ hk₂) (adversary n (encCompositePK ⟨k₁.1, k₂.1, hk⟩))
  rw [ProbOracleComp.runWith_eq_run_interpret] at hsim
  rw [hsim, PMF.bind_map]
  rfl

/-- Shared evaluation of `(compositeScheme ...).eufCmaGame` with an arbitrary reassociation of the
conjunction `ver₁ && ver₂`. -/
private theorem eval_composite_eufCmaGame
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (adversary : Forger) (n : ℕ) (isLeft : Bool) :
    ProbComp.eval ((compositeScheme S₁ S₂ H tag hH).eufCmaGame adversary n) =
      (ProbComp.eval (S₁.keyGen n)).bind fun k₁ =>
        (ProbComp.eval (S₂.keyGen n)).bind fun k₂ =>
          (BitString.uniformList n).bind fun hk =>
            (ProbComp.eval (ProbOracleComp.runState
              (adversary n (encCompositePK ⟨k₁.1, k₂.1, hk⟩))
              ((compositeScheme S₁ S₂ H tag hH).signingOracle (encCompositeSK ⟨k₁.2, k₂.2, hk⟩))
              [])).bind fun ⟨⟨mStar, sig⟩, queried⟩ =>
              let v₁ := S₁.verify k₁.1 (framedRep tag H hk mStar)
                (compositeSigDecoder.decode sig).pqSig
              let v₂ := S₂.verify k₂.1 (framedRep tag H hk mStar)
                (compositeSigDecoder.decode sig).tradSig
              let can := sig == encCompositeSig (compositeSigDecoder.decode sig)
              PMF.pure (!queried.contains mStar &&
                (if isLeft then v₁ && (can && v₂) else v₂ && (can && v₁))) := by
  simp only [WordSignatureScheme.eufCmaGame, compositeScheme, compositeKeyGen,
    compositeVerify_enc, ProbOracleComp.runState, BitString.eval_sampleList, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun k₁ _ =>
    PMF.bind_congr_on_support _ _ _ fun k₂ _ =>
      PMF.bind_congr_on_support _ _ _ fun hk _ =>
        PMF.bind_congr_on_support _ _ _ fun ⟨⟨mStar, sig⟩, queried⟩ _ => ?_
  congr 1
  cases isLeft <;>
    cases sig == encCompositeSig (compositeSigDecoder.decode sig) <;>
    cases S₁.verify k₁.1 (framedRep tag H hk mStar) (compositeSigDecoder.decode sig).pqSig <;>
    cases S₂.verify k₂.1 (framedRep tag H hk mStar) (compositeSigDecoder.decode sig).tradSig <;>
    simp

/-- **Concrete EUF-CMA reduction to `S₁` (left/PQ component):** forging against `compositeScheme`
succeeds at most as often as `leftForger` forging against `S₁` plus `eufCollisionFinder` finding a
collision in `H` (RFC 10073, Section 9.2.1). -/
theorem succProbability_eufCmaGame_le_left
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {bound : ℕ → ℕ → ℕ} (adversary : Forger) (n : ℕ)
    (hbound : ∀ keys ∈ (ProbComp.eval (S₁.keyGen n)).support,
      ∀ msg sig, sig ∈ (ProbComp.eval (S₁.sign keys.2 msg)).support →
        sig.length ≤ bound n msg.length) :
    Game.succProbability (ProbComp.eval
        ((compositeScheme S₁ S₂ H tag hH).eufCmaGame adversary n)) ≤
      Game.succProbability (ProbComp.eval
        (S₁.eufCmaGame (leftForger S₂ H tag bound adversary) n)) +
      Game.succProbability (ProbComp.eval
        (collisionGame H (fun _ _ => true)
          (eufCollisionFinder S₁ S₂ H tag hH adversary) n)) := by
  unfold leftForger
  rw [eval_composite_eufCmaGame S₁ S₂ H tag hH adversary n true,
    eval_eufCmaGame_leftSim S₁ S₂ H tag hH adversary
      (fun hk out => (framedRep tag H hk out.1, (compositeSigDecoder.decode out.2).pqSig)) n hbound,
    eval_eufCollisionFinder S₁ S₂ H tag hH adversary n]
  refine Game.succProbability_bind_le_add_on_support _ fun k₁ _ =>
    Game.succProbability_bind_le_add_on_support _ fun k₂ _ =>
      Game.succProbability_bind_le_add_on_support _ fun hk _ =>
        Game.succProbability_bind_le_add_on_support _ fun ⟨⟨mStar, sig⟩, queried⟩ _ =>
          euf_pointwise_le H tag _ _

/-- **Concrete EUF-CMA reduction to `S₂` (right/traditional component):** symmetric to
`succProbability_eufCmaGame_le_left`. -/
theorem succProbability_eufCmaGame_le_right
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {bound : ℕ → ℕ → ℕ} (adversary : Forger) (n : ℕ)
    (hbound : ∀ keys ∈ (ProbComp.eval (S₂.keyGen n)).support,
      ∀ msg sig, sig ∈ (ProbComp.eval (S₂.sign keys.2 msg)).support →
        sig.length ≤ bound n msg.length) :
    Game.succProbability (ProbComp.eval
        ((compositeScheme S₁ S₂ H tag hH).eufCmaGame adversary n)) ≤
      Game.succProbability (ProbComp.eval
        (S₂.eufCmaGame (rightForger S₁ H tag bound adversary) n)) +
      Game.succProbability (ProbComp.eval
        (collisionGame H (fun _ _ => true)
          (eufCollisionFinder S₁ S₂ H tag hH adversary) n)) := by
  unfold rightForger
  rw [eval_composite_eufCmaGame S₁ S₂ H tag hH adversary n false,
    eval_eufCmaGame_rightSim S₁ S₂ H tag hH adversary
      (fun hk out => (framedRep tag H hk out.1, (compositeSigDecoder.decode out.2).tradSig)) n
      hbound,
    eval_eufCollisionFinder S₁ S₂ H tag hH adversary n]
  refine Game.succProbability_bind_le_add_on_support _ fun k₁ _ =>
    Game.succProbability_bind_le_add_on_support _ fun k₂ _ =>
      Game.succProbability_bind_le_add_on_support _ fun hk _ =>
        Game.succProbability_bind_le_add_on_support _ fun ⟨⟨mStar, sig⟩, queried⟩ _ =>
          euf_pointwise_le H tag _ _

/-! ### Asymptotic hybrid EUF-CMA security theorems (RFC 10073 Section 9.2.1) -/

/-- **Hybrid EUF-CMA from the PQ/left component** (RFC 10073, Section 9.2.1): if `S₁` is `EUFCMA`
and `H` is collision-resistant, then `compositeScheme S₁ S₂ H tag hH` is `EUFCMA` regardless of
whether `S₂` is broken. -/
theorem eufCma_of_left
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hS₁ : S₁.EUFCMA) (hCR : CollisionResistant H) :
    (compositeScheme S₁ S₂ H tag hH).EUFCMA := by
  obtain ⟨bound, hboundPoly, hbound⟩ := S₁.toSignatureScheme.exists_sign_length_bound
  apply WordSignatureScheme.EUFCMA.of_negligible
  intro adversary hadversary
  have h₁ := hS₁.negligible (leftForger S₂ H tag bound adversary)
    (isOraclePPT_leftForger S₂ H tag hH hboundPoly hadversary)
  have hcol := hCR.negligible (eufCollisionFinder S₁ S₂ H tag hH adversary)
    (isPPT_eufCollisionFinder S₁ S₂ H tag hH hadversary)
  negligible using fun n =>
    succProbability_eufCmaGame_le_left S₁ S₂ H tag hH adversary n (hbound n)

/-- **Hybrid EUF-CMA from the traditional/right component** (RFC 10073, Section 9.2.1): if `S₂` is
`EUFCMA` and `H` is collision-resistant, then `compositeScheme S₁ S₂ H tag hH` is `EUFCMA`
regardless of whether `S₁` is broken. -/
theorem eufCma_of_right
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hS₂ : S₂.EUFCMA) (hCR : CollisionResistant H) :
    (compositeScheme S₁ S₂ H tag hH).EUFCMA := by
  obtain ⟨bound, hboundPoly, hbound⟩ := S₂.toSignatureScheme.exists_sign_length_bound
  apply WordSignatureScheme.EUFCMA.of_negligible
  intro adversary hadversary
  have h₂ := hS₂.negligible (rightForger S₁ H tag bound adversary)
    (isOraclePPT_rightForger S₁ H tag hH hboundPoly hadversary)
  have hcol := hCR.negligible (eufCollisionFinder S₁ S₂ H tag hH adversary)
    (isPPT_eufCollisionFinder S₁ S₂ H tag hH hadversary)
  negligible using fun n =>
    succProbability_eufCmaGame_le_right S₁ S₂ H tag hH adversary n (hbound n)

/-- **Hybrid EUF-CMA OR-combiner theorem** (RFC 10073, Section 9.2.1): `compositeScheme` is
`EUFCMA` if *either* `S₁` *or* `S₂` is `EUFCMA` and `H` is collision-resistant. -/
theorem eufCma_of_either
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    (hEither : S₁.EUFCMA ∨ S₂.EUFCMA) (hCR : CollisionResistant H) :
    (compositeScheme S₁ S₂ H tag hH).EUFCMA :=
  hEither.elim (fun h₁ => eufCma_of_left S₁ S₂ H tag hH h₁ hCR)
    (fun h₂ => eufCma_of_right S₁ S₂ H tag hH h₂ hCR)

end Scheme

/-! ### Typed ROM signature combiner bridge (compatible with `SchnorrSignature`) -/

section ROMBridge

open Cslib.Crypto.Protocols

/-- Combine two typed random-oracle signature schemes (for example, pairing a PQ ROM scheme with
`SigmaProtocol.schnorrROMScheme`) over a domain-separated sum oracle `Query₁ ⊕ Query₂ → Digest`
and framing map `frame : M → M'`. -/
noncomputable def compositeROMScheme
    {PK₁ SK₁ PK₂ SK₂ M M' Sig₁ Sig₂ Query₁ Query₂ Digest : Type}
    (frame : M → M')
    (S₁ : ROMSignature.Scheme PK₁ SK₁ M' Sig₁ Query₁ Digest)
    (S₂ : ROMSignature.Scheme PK₂ SK₂ M' Sig₂ Query₂ Digest) :
    ROMSignature.Scheme (PK₁ × PK₂) (SK₁ × SK₂) M (Sig₁ × Sig₂) (Query₁ ⊕ Query₂) Digest where
  keyGen := do
    let (pk₁, sk₁) ← S₁.keyGen
    let (pk₂, sk₂) ← S₂.keyGen
    return ((pk₁, pk₂), (sk₁, sk₂))
  SignCoins := S₁.SignCoins × S₂.SignCoins
  signCoins sk m := do
    let c₁ ← S₁.signCoins sk.1 (frame m)
    let c₂ ← S₂.signCoins sk.2 (frame m)
    return (c₁, c₂)
  sign sk m coins := do
    let σ₁ ← OracleComp.interpret
      (fun q => OracleComp.query (spec := fun _ : Query₁ ⊕ Query₂ => Digest) (Sum.inl q))
      (S₁.sign sk.1 (frame m) coins.1)
    let σ₂ ← OracleComp.interpret
      (fun q => OracleComp.query (spec := fun _ : Query₁ ⊕ Query₂ => Digest) (Sum.inr q))
      (S₂.sign sk.2 (frame m) coins.2)
    return (σ₁, σ₂)
  verify pk m sig := do
    let b₁ ← OracleComp.interpret
      (fun q => OracleComp.query (spec := fun _ : Query₁ ⊕ Query₂ => Digest) (Sum.inl q))
      (S₁.verify pk.1 (frame m) sig.1)
    let b₂ ← OracleComp.interpret
      (fun q => OracleComp.query (spec := fun _ : Query₁ ⊕ Query₂ => Digest) (Sum.inr q))
      (S₂.verify pk.2 (frame m) sig.2)
    return (b₁ && b₂)

/-- Filter a sum-oracle cache through a partial channel projection `proj`. -/
private def filterCache {Q Q' D : Type} (proj : Q' → Option Q) :
    List (Q' × D) → List (Q × D)
  | [] => []
  | (q', d) :: tl => match proj q' with
    | some q => (q, d) :: filterCache proj tl
    | none => filterCache proj tl

private theorem lookup_filterCache {Q Q' D : Type} [DecidableEq Q] [DecidableEq Q']
    (inj : Q → Q') (proj : Q' → Option Q) (hproj : ∀ q' q, proj q' = some q ↔ q' = inj q)
    (cache : List (Q' × D)) (q : Q) :
    (filterCache proj cache).lookup q =
      @List.lookup Q' D instBEqOfDecidableEq (inj q) cache := by
  induction cache with
  | nil => rfl
  | cons entry tl ih =>
    rcases entry with ⟨q', d⟩
    simp only [filterCache, List.lookup]
    cases hp : proj q' with
    | none =>
      have hne : inj q ≠ q' := fun h => by
        have := (hproj q' q).mpr h.symm
        rw [hp] at this
        cases this
      simp [BEq.beq, hne, ih]
    | some q₀ =>
      have hq' : q' = inj q₀ := (hproj q' q₀).mp hp
      subst hq'
      simp only [List.lookup]
      by_cases h : q = q₀
      · subst h
        simp [BEq.beq]
      · have hne : inj q ≠ inj q₀ := fun heq =>
          h (Option.some.inj ((hproj (inj q₀) q).mpr heq.symm ▸ hp))
        simp [BEq.beq, h, hne, ih]

private theorem mem_support_mapOracleQuery {Q Q' QOther D α : Type}
    [DecidableEq Q] [DecidableEq Q'] [Fintype D] [Nonempty D]
    (inj : Q → Q') (proj : Q' → Option Q) (other : Q' → Option QOther)
    (hproj : ∀ q' q, proj q' = some q ↔ q' = inj q)
    (hother : ∀ q, other (inj q) = none)
    (prog : OracleComp (fun _ : Q => D) α) :
    ∀ cache res, res ∈ ((OracleComp.interpret (ROMSignature.oracle D)
      (OracleComp.interpret
        (fun q => OracleComp.query (spec := fun _ : Q' => D) (inj q)) prog)).run
        cache).support →
      (res.1, filterCache proj res.2) ∈
        ((OracleComp.interpret (ROMSignature.oracle D) prog).run (filterCache proj cache)).support ∧
      filterCache other res.2 = filterCache other cache := by
  induction prog with
  | pure a =>
    intro cache res hres
    change res ∈ ((OracleComp.interpret (ROMSignature.oracle D)
      (OracleComp.interpret
        (fun q => OracleComp.query (spec := fun _ : Q' => D) (inj q)) (pure a))).run
        cache).support at hres
    change (res.1, filterCache proj res.2) ∈
      ((OracleComp.interpret (ROMSignature.oracle D) (pure a)).run
        (filterCache proj cache)).support ∧
      filterCache other res.2 = filterCache other cache
    simp only [OracleComp.interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure,
      PMF.mem_support_pure_iff] at hres ⊢
    subst hres
    exact ⟨rfl, rfl⟩
  | liftBind q cont ih =>
    intro cache res hres
    have heq : PFunctor.FreeM.liftBind q cont =
        OracleComp.query (spec := fun _ : Q => D) q >>= cont := rfl
    rw [heq] at hres ⊢
    simp only [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
      PMF.monad_bind_eq_bind, PMF.mem_support_bind_iff] at hres ⊢
    obtain ⟨⟨d, cache₁⟩, hq, hcont⟩ := hres
    simp only [ROMSignature.oracle, StateT.run,
      Cslib.RandomOracle.mem_support_memoize_iff] at hq
    have hstep : (d, filterCache proj cache₁) ∈
        (ROMSignature.oracle D q (filterCache proj cache)).support ∧
        filterCache other cache₁ = filterCache other cache := by
      simp only [ROMSignature.oracle, Cslib.RandomOracle.mem_support_memoize_iff,
        lookup_filterCache inj proj hproj]
      rcases hq with ⟨hlook, rfl⟩ | ⟨hlook, hd, rfl⟩
      · exact ⟨Or.inl ⟨hlook, rfl⟩, rfl⟩
      · exact ⟨Or.inr ⟨hlook, hd, by simp [filterCache, (hproj (inj q) q).mpr rfl]⟩,
          by simp [filterCache, hother q]⟩
    obtain ⟨hcont', hkeep⟩ := ih d cache₁ res hcont
    exact ⟨⟨(d, filterCache proj cache₁), hstep.1, hcont'⟩, hkeep.trans hstep.2⟩

/-- Completeness of `compositeROMScheme`: if both component ROM schemes are correct, every honest
composite ROM signature verifies under the domain-separated sum random oracle. -/
theorem compositeROMScheme_correct
    {PK₁ SK₁ PK₂ SK₂ M M' Sig₁ Sig₂ Query₁ Query₂ Digest : Type}
    [DecidableEq Query₁] [DecidableEq Query₂] [Fintype Digest] [Nonempty Digest]
    (frame : M → M')
    {S₁ : ROMSignature.Scheme PK₁ SK₁ M' Sig₁ Query₁ Digest}
    {S₂ : ROMSignature.Scheme PK₂ SK₂ M' Sig₂ Query₂ Digest}
    (h₁ : S₁.Correct) (h₂ : S₂.Correct) :
    (compositeROMScheme frame S₁ S₂).Correct := by
  intro keys hkeys m coins hcoins cache signed hsigned verified hverified
  supp_cases hkeys [compositeROMScheme] with ⟨⟨pk₁, sk₁⟩, hk₁, ⟨pk₂, sk₂⟩, hk₂, rfl⟩
  rcases coins with ⟨c₁, c₂⟩
  change (c₁, c₂) ∈ ((S₁.signCoins sk₁ (frame m)).bind fun c₁₀ =>
    (S₂.signCoins sk₂ (frame m)).bind fun c₂₀ => PMF.pure (c₁₀, c₂₀)).support at hcoins
  supp_cases hcoins with ⟨c₁₀, hc₁, c₂₀, hc₂, hce⟩
  obtain ⟨rfl, rfl⟩ := hce
  simp only [compositeROMScheme, OracleComp.interpret_bind, OracleComp.interpret_pure,
    StateT.run_bind, StateT.run_pure, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure] at hsigned hverified
  supp_cases hsigned with ⟨⟨σ₁, cache₁⟩, hs₁, ⟨σ₂, cache₂⟩, hs₂, rfl⟩
  supp_cases hverified with ⟨⟨b₁, cache₃⟩, hv₁, ⟨b₂, cache₄⟩, hv₂, rfl⟩
  have hL : ∀ (q' : Query₁ ⊕ Query₂) q, q'.getLeft? = some q ↔ q' = Sum.inl q := by
    rintro (a | b) q <;> simp
  have hR : ∀ (q' : Query₁ ⊕ Query₂) q, q'.getRight? = some q ↔ q' = Sum.inr q := by
    rintro (a | b) q <;> simp
  obtain ⟨hs₁L, _⟩ := mem_support_mapOracleQuery Sum.inl Sum.getLeft? Sum.getRight? hL
    (fun _ => rfl) _ cache _ hs₁
  obtain ⟨hs₂R, hcache₂L⟩ := mem_support_mapOracleQuery Sum.inr Sum.getRight? Sum.getLeft? hR
    (fun _ => rfl) _ cache₁ _ hs₂
  obtain ⟨hv₁L, hcache₃R⟩ := mem_support_mapOracleQuery Sum.inl Sum.getLeft? Sum.getRight? hL
    (fun _ => rfl) _ cache₂ _ hv₁
  obtain ⟨hv₂R, _⟩ := mem_support_mapOracleQuery Sum.inr Sum.getRight? Sum.getLeft? hR
    (fun _ => rfl) _ cache₃ _ hv₂
  rw [hcache₂L] at hv₁L
  rw [hcache₃R] at hv₂R
  have hb₁ : b₁ = true := h₁ (pk₁, sk₁) hk₁ (frame m) c₁ hc₁ (filterCache Sum.getLeft? cache)
    (σ₁, filterCache Sum.getLeft? cache₁) hs₁L (b₁, filterCache Sum.getLeft? cache₃) hv₁L
  have hb₂ : b₂ = true := h₂ (pk₂, sk₂) hk₂ (frame m) c₂ hc₂ (filterCache Sum.getRight? cache₁)
    (σ₂, filterCache Sum.getRight? cache₂) hs₂R (b₂, filterCache Sum.getRight? cache₄) hv₂R
  simp [hb₁, hb₂]

end ROMBridge

end Cslib.Crypto.CompositeSig
