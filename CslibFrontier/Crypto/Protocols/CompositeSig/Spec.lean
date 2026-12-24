/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.MLDSA.FIPS204
public import CslibFrontier.Crypto.Primitives.ByteString.Ascii
public import CslibFrontier.Crypto.Primitives.Curves.Ed25519
public import CslibFrontier.Crypto.Primitives.Hash.Keccak
public import CslibFrontier.Crypto.Primitives.Hash.SHA2

/-!
# LAMPS Composite ML-DSA Specification (RFC 10073 / RFC 10082)

Executable byte-level specification and domain-separation framing theorems for IETF LAMPS
Composite ML-DSA for X.509 PKI ([RFC 10073](https://www.rfc-editor.org/rfc/rfc10073)) and CMS
([RFC 10082](https://www.rfc-editor.org/rfc/rfc10082)):

* **Domain prefix and algorithm registry (`compositePrefix`, `PreHash`, `Algorithm`):** the fixed
  32-byte ASCII prefix `"CompositeAlgorithmSignatures2025"` (RFC 10073, Section 2.2), the three
  standardized pre-hash functions `SHA-256`, `SHA-512`, and `SHAKE256/64` (RFC 10073, Section 6;
  RFC 10082, Section 3.4 Table 1), and all 18 IANA-registered Composite ML-DSA combinations
  (`1.3.6.1.5.5.7.6.37` through `1.3.6.1.5.5.7.6.54`, RFC 10073, Sections 6 and 8.2).
* **Message representative framing (`messageRepresentativeFromDigest`, `messageRepresentative`,
  `cmsMessageRepresentative`):** computes
  `M' = Prefix || Label || len(ctx) || ctx || PH(M)` with `len(ctx) ≤ 255` encoded as one unsigned
  byte (RFC 10073, Sections 2.2, 3.2, 3.3, 10.5; RFC 10082, Section 3.3 with empty `ctx`).
* **Wire serialization (`serializePublicKey`, `deserializePublicKey`, `serializePrivateKey`,
  `deserializePrivateKey`, `serializeSignatureValue`, `deserializeSignatureValue`):** fixed-offset
  concatenation and splitting using the FIPS 204 ML-DSA byte widths from RFC 10073, Section 4
  Table 1 (`1312`/`1952`/`2592`, `32`, `2420`/`3309`/`4627`).
* **Concrete ML-DSA + Ed25519 component spec (`signEd25519Component`, `verifyMLDSAEd25519`):**
  exact RFC 10073 Section 3.2–3.3 signing/verification binding `mldsa_ctx = Label` into
  `Cslib.Crypto.MLDSA.FIPS204.verify` ([NISTFIPS204], Algorithm 3) and pairing with
  `Cslib.Crypto.Ed25519` ([JosefssonLiusvaara2017], Section 5.1).

## Main definitions

* `Cslib.Crypto.CompositeSig.compositePrefix`: the 32-byte ASCII domain prefix
  `"CompositeAlgorithmSignatures2025"`.
* `Cslib.Crypto.CompositeSig.PreHash`, `Cslib.Crypto.CompositeSig.PreHash.eval`: standardized
  pre-hash functions (`SHA-256`, `SHA-512`, `SHAKE256/64`).
* `Cslib.Crypto.CompositeSig.Algorithm`: all 18 RFC 10073 / RFC 10082 Composite ML-DSA
  identifiers with OID arc, ASCII label, FIPS 204 level, pre-hash function, Ed25519 predicate
  `Algorithm.isEd25519`, and ML-DSA byte sizes.
* `Cslib.Crypto.CompositeSig.messageRepresentativeFromDigest`,
  `Cslib.Crypto.CompositeSig.messageRepresentative`,
  `Cslib.Crypto.CompositeSig.cmsMessageRepresentative`: composite message representative `M'`.
* `Cslib.Crypto.CompositeSig.isCompositePrefixed`: RFC 10073 Section 9.4 prefix guard predicate.
* `Cslib.Crypto.CompositeSig.serializePublicKey`, `Cslib.Crypto.CompositeSig.deserializePublicKey`,
  `Cslib.Crypto.CompositeSig.serializePrivateKey`,
  `Cslib.Crypto.CompositeSig.deserializePrivateKey`,
  `Cslib.Crypto.CompositeSig.serializeSignatureValue`,
  `Cslib.Crypto.CompositeSig.deserializeSignatureValue`: RFC 10073 Section 4 serialization routines.
* `Cslib.Crypto.CompositeSig.signEd25519Component`,
  `Cslib.Crypto.CompositeSig.verifyMLDSAEd25519`: concrete RFC 10073 ML-DSA + Ed25519 routines.

## Main results

* `Cslib.Crypto.CompositeSig.Algorithm.oidArc_injective`,
  `Cslib.Crypto.CompositeSig.Algorithm.label_injective`,
  `Cslib.Crypto.CompositeSig.Algorithm.label_not_prefix_of_ne`: the 18 RFC 10073 labels are
  pairwise distinct and pairwise prefix-free, with length at most 255 bytes.
* `Cslib.Crypto.CompositeSig.messageRepresentativeFromDigest_injective`: global cross-algorithm,
  cross-context injectivity of `M' = Prefix || Label || len(ctx) || ctx || ph`.
* `Cslib.Crypto.CompositeSig.messageRepresentative_eq_implies_preHash_eq`: collisions in `M'`
  across arbitrary algorithms and contexts force equal algorithm, context, and pre-hash digest.
* `Cslib.Crypto.CompositeSig.isCompositePrefixed_of_messageRepresentativeFromDigest`: every valid
  `M'` satisfies the RFC 10073 Section 9.4 prefix guard.
* `Cslib.Crypto.CompositeSig.deserializePublicKey_eq_some_iff`,
  `Cslib.Crypto.CompositeSig.deserializePrivateKey_eq_some_iff`,
  `Cslib.Crypto.CompositeSig.deserializeSignatureValue_eq_some_iff`,
  `Cslib.Crypto.CompositeSig.deserializePublicKey_serializePublicKey`,
  `Cslib.Crypto.CompositeSig.deserializePrivateKey_serializePrivateKey`,
  `Cslib.Crypto.CompositeSig.deserializeSignatureValue_serializeSignatureValue`: exact
  characterization, non-empty traditional-component guarantee, and round-trip laws for Section 4
  serialization.
* `Cslib.Crypto.CompositeSig.signEd25519Component_eq_some_iff`,
  `Cslib.Crypto.CompositeSig.verify_signEd25519Component`: 32-byte secret-key gating and Ed25519
  component correctness over `M'`.

## References

* M. Ounsworth, J. Gray, M. Pala, J. Klaußner, S. Fluhrer,
  *Composite Module-Lattice-Based Digital Signature Algorithm (ML-DSA) for Use in X.509 Public Key
  Infrastructure*, [RFC 10073](https://www.rfc-editor.org/rfc/rfc10073), November 2026,
  Sections 2.2, 3.1–3.3, 4.1–4.3, 6, 8.2, 9.4, 10.5, and Appendices D–E.
* M. Ounsworth, J. Gray, J. Klaußner, D. Van Geest,
  *Composite Module-Lattice-Based Digital Signature Algorithm (ML-DSA) for Use in the
  Cryptographic Message Syntax (CMS)*, [RFC 10082](https://www.rfc-editor.org/rfc/rfc10082),
  November 2026, Sections 2 and 3.1–3.4.
* [NIST FIPS 204, *Module-Lattice-Based Digital Signature Standard*][NISTFIPS204], Algorithms 2–3.
* [S. Josefsson and I. Liusvaara, *Edwards-Curve Digital Signature Algorithm (EdDSA)*,
  RFC 8032][JosefssonLiusvaara2017], Section 5.1.
-/

public section

namespace Cslib.Crypto.CompositeSig

open Cslib.Crypto

/-! ### Fixed domain prefix and pre-hash functions (RFC 10073 Sections 2.2 and 6) -/

/-- The fixed 32-byte ASCII domain prefix `"CompositeAlgorithmSignatures2025"` defined in
RFC 10073, Section 2.2 (`436F6D706F73697465416C676F726974686D5369676E61747572657332303235`). -/
@[expose] def compositePrefix : List Byte :=
  asciiBytes "CompositeAlgorithmSignatures2025"

/-- `compositePrefix` has length exactly 32 bytes. -/
@[simp, scoped grind =] theorem length_compositePrefix : compositePrefix.length = 32 := by
  decide

/-- The RFC 10073 Section 9.4 prefix guard: returns `true` iff `bytes` starts with the 32-byte
composite domain prefix `compositePrefix`. -/
@[expose] def isCompositePrefixed (bytes : List Byte) : Bool :=
  compositePrefix.isPrefixOf bytes

/-- Pre-hash digest functions used by Composite ML-DSA (RFC 10073, Section 6; RFC 10082,
Section 3.4 Table 1). -/
inductive PreHash where
  /-- SHA-256 producing a 32-byte digest (FIPS 180-4). -/
  | sha256
  /-- SHA-512 producing a 64-byte digest (FIPS 180-4). -/
  | sha512
  /-- SHAKE256 producing a 64-byte digest (FIPS 202). -/
  | shake256_64
  deriving DecidableEq, Repr

namespace PreHash

/-- Digest length in bytes for each RFC 10073 pre-hash function. -/
@[expose] def digestLen : PreHash → ℕ
  | .sha256 => 32
  | .sha512 => 64
  | .shake256_64 => 64

/-- Evaluate the RFC 10073 / RFC 10082 pre-hash function `PH(M)` on a byte message `msg`. -/
@[expose] def eval : PreHash → List Byte → List Byte
  | .sha256, msg => SHA2.sha256Bytes msg
  | .sha512, msg => SHA2.sha512Bytes msg
  | .shake256_64, msg => Keccak.shake256 msg 64

/-- Evaluating a pre-hash function always yields a byte list of its declared digest length. -/
@[simp, scoped grind =] theorem length_eval (ph : PreHash) (msg : List Byte) :
    (ph.eval msg).length = ph.digestLen := by
  cases ph with
  | sha256 => exact SHA2.length_sha256Bytes msg
  | sha512 => exact SHA2.length_sha512Bytes msg
  | shake256_64 => exact Keccak.length_shake256 msg 64

end PreHash

/-! ### Composite ML-DSA algorithm registry (RFC 10073 Sections 6 and 8.2, RFC 10082 Section 2) -/

/-- The 18 IANA-registered LAMPS Composite ML-DSA signature algorithms
(`1.3.6.1.5.5.7.6.37`–`54`; RFC 10073, Sections 6 and 8.2; RFC 10082, Section 2). -/
inductive Algorithm where
  /-- `id-MLDSA44-RSA2048-PSS-SHA256` (`1.3.6.1.5.5.7.6.37`). -/
  | mlDSA44RSA2048PssSHA256
  /-- `id-MLDSA44-RSA2048-PKCS15-SHA256` (`1.3.6.1.5.5.7.6.38`). -/
  | mlDSA44RSA2048Pkcs15SHA256
  /-- `id-MLDSA44-Ed25519-SHA512` (`1.3.6.1.5.5.7.6.39`). -/
  | mlDSA44Ed25519SHA512
  /-- `id-MLDSA44-ECDSA-P256-SHA256` (`1.3.6.1.5.5.7.6.40`). -/
  | mlDSA44ECDSAP256SHA256
  /-- `id-MLDSA65-RSA3072-PSS-SHA512` (`1.3.6.1.5.5.7.6.41`). -/
  | mlDSA65RSA3072PssSHA512
  /-- `id-MLDSA65-RSA3072-PKCS15-SHA512` (`1.3.6.1.5.5.7.6.42`). -/
  | mlDSA65RSA3072Pkcs15SHA512
  /-- `id-MLDSA65-RSA4096-PSS-SHA512` (`1.3.6.1.5.5.7.6.43`). -/
  | mlDSA65RSA4096PssSHA512
  /-- `id-MLDSA65-RSA4096-PKCS15-SHA512` (`1.3.6.1.5.5.7.6.44`). -/
  | mlDSA65RSA4096Pkcs15SHA512
  /-- `id-MLDSA65-ECDSA-P256-SHA512` (`1.3.6.1.5.5.7.6.45`). -/
  | mlDSA65ECDSAP256SHA512
  /-- `id-MLDSA65-ECDSA-P384-SHA512` (`1.3.6.1.5.5.7.6.46`). -/
  | mlDSA65ECDSAP384SHA512
  /-- `id-MLDSA65-ECDSA-brainpoolP256r1-SHA512` (`1.3.6.1.5.5.7.6.47`). -/
  | mlDSA65ECDSABrainpoolP256SHA512
  /-- `id-MLDSA65-Ed25519-SHA512` (`1.3.6.1.5.5.7.6.48`). -/
  | mlDSA65Ed25519SHA512
  /-- `id-MLDSA87-ECDSA-P384-SHA512` (`1.3.6.1.5.5.7.6.49`). -/
  | mlDSA87ECDSAP384SHA512
  /-- `id-MLDSA87-ECDSA-brainpoolP384r1-SHA512` (`1.3.6.1.5.5.7.6.50`). -/
  | mlDSA87ECDSABrainpoolP384SHA512
  /-- `id-MLDSA87-Ed448-SHAKE256` (`1.3.6.1.5.5.7.6.51`). -/
  | mlDSA87Ed448SHAKE256
  /-- `id-MLDSA87-RSA3072-PSS-SHA512` (`1.3.6.1.5.5.7.6.52`). -/
  | mlDSA87RSA3072PssSHA512
  /-- `id-MLDSA87-RSA4096-PSS-SHA512` (`1.3.6.1.5.5.7.6.53`). -/
  | mlDSA87RSA4096PssSHA512
  /-- `id-MLDSA87-ECDSA-P521-SHA512` (`1.3.6.1.5.5.7.6.54`). -/
  | mlDSA87ECDSAP521SHA512
  deriving DecidableEq, Repr

namespace Algorithm

/-- Final arc under `id-pkix-alg` (`1.3.6.1.5.5.7.6.<arc>`, RFC 10073 Section 8.2 Table 5). -/
@[expose] def oidArc : Algorithm → ℕ
  | .mlDSA44RSA2048PssSHA256 => 37
  | .mlDSA44RSA2048Pkcs15SHA256 => 38
  | .mlDSA44Ed25519SHA512 => 39
  | .mlDSA44ECDSAP256SHA256 => 40
  | .mlDSA65RSA3072PssSHA512 => 41
  | .mlDSA65RSA3072Pkcs15SHA512 => 42
  | .mlDSA65RSA4096PssSHA512 => 43
  | .mlDSA65RSA4096Pkcs15SHA512 => 44
  | .mlDSA65ECDSAP256SHA512 => 45
  | .mlDSA65ECDSAP384SHA512 => 46
  | .mlDSA65ECDSABrainpoolP256SHA512 => 47
  | .mlDSA65Ed25519SHA512 => 48
  | .mlDSA87ECDSAP384SHA512 => 49
  | .mlDSA87ECDSABrainpoolP384SHA512 => 50
  | .mlDSA87Ed448SHAKE256 => 51
  | .mlDSA87RSA3072PssSHA512 => 52
  | .mlDSA87RSA4096PssSHA512 => 53
  | .mlDSA87ECDSAP521SHA512 => 54

/-- Exact ASCII signature label string specified in RFC 10073, Section 6. -/
@[expose] def labelString : Algorithm → String
  | .mlDSA44RSA2048PssSHA256 => "COMPSIG-MLDSA44-RSA2048-PSS-SHA256"
  | .mlDSA44RSA2048Pkcs15SHA256 => "COMPSIG-MLDSA44-RSA2048-PKCS15-SHA256"
  | .mlDSA44Ed25519SHA512 => "COMPSIG-MLDSA44-Ed25519-SHA512"
  | .mlDSA44ECDSAP256SHA256 => "COMPSIG-MLDSA44-ECDSA-P256-SHA256"
  | .mlDSA65RSA3072PssSHA512 => "COMPSIG-MLDSA65-RSA3072-PSS-SHA512"
  | .mlDSA65RSA3072Pkcs15SHA512 => "COMPSIG-MLDSA65-RSA3072-PKCS15-SHA512"
  | .mlDSA65RSA4096PssSHA512 => "COMPSIG-MLDSA65-RSA4096-PSS-SHA512"
  | .mlDSA65RSA4096Pkcs15SHA512 => "COMPSIG-MLDSA65-RSA4096-PKCS15-SHA512"
  | .mlDSA65ECDSAP256SHA512 => "COMPSIG-MLDSA65-ECDSA-P256-SHA512"
  | .mlDSA65ECDSAP384SHA512 => "COMPSIG-MLDSA65-ECDSA-P384-SHA512"
  | .mlDSA65ECDSABrainpoolP256SHA512 => "COMPSIG-MLDSA65-ECDSA-BP256-SHA512"
  | .mlDSA65Ed25519SHA512 => "COMPSIG-MLDSA65-Ed25519-SHA512"
  | .mlDSA87ECDSAP384SHA512 => "COMPSIG-MLDSA87-ECDSA-P384-SHA512"
  | .mlDSA87ECDSABrainpoolP384SHA512 => "COMPSIG-MLDSA87-ECDSA-BP384-SHA512"
  | .mlDSA87Ed448SHAKE256 => "COMPSIG-MLDSA87-Ed448-SHAKE256"
  | .mlDSA87RSA3072PssSHA512 => "COMPSIG-MLDSA87-RSA3072-PSS-SHA512"
  | .mlDSA87RSA4096PssSHA512 => "COMPSIG-MLDSA87-RSA4096-PSS-SHA512"
  | .mlDSA87ECDSAP521SHA512 => "COMPSIG-MLDSA87-ECDSA-P521-SHA512"

/-- ASCII byte encoding of `alg.labelString`, used both in `M'` and as `mldsa_ctx`
(RFC 10073, Sections 2.2, 3.2, and 6). -/
@[expose] def label (alg : Algorithm) : List Byte :=
  asciiBytes alg.labelString

/-- Underlying FIPS 204 ML-DSA parameter level for each composite algorithm (RFC 10073,
Section 6). -/
@[expose] def mldsaLevel : Algorithm → MLDSA.FIPS204.Level
  | .mlDSA44RSA2048PssSHA256 | .mlDSA44RSA2048Pkcs15SHA256
  | .mlDSA44Ed25519SHA512 | .mlDSA44ECDSAP256SHA256 => .mlDSA44
  | .mlDSA65RSA3072PssSHA512 | .mlDSA65RSA3072Pkcs15SHA512
  | .mlDSA65RSA4096PssSHA512 | .mlDSA65RSA4096Pkcs15SHA512
  | .mlDSA65ECDSAP256SHA512 | .mlDSA65ECDSAP384SHA512
  | .mlDSA65ECDSABrainpoolP256SHA512 | .mlDSA65Ed25519SHA512 => .mlDSA65
  | .mlDSA87ECDSAP384SHA512 | .mlDSA87ECDSABrainpoolP384SHA512
  | .mlDSA87Ed448SHAKE256 | .mlDSA87RSA3072PssSHA512
  | .mlDSA87RSA4096PssSHA512 | .mlDSA87ECDSAP521SHA512 => .mlDSA87

/-- Pre-hash digest function `PH` assigned to each composite algorithm (RFC 10073, Section 6;
RFC 10082, Section 3.4 Table 1). -/
@[expose] def preHash : Algorithm → PreHash
  | .mlDSA44RSA2048PssSHA256 | .mlDSA44RSA2048Pkcs15SHA256
  | .mlDSA44ECDSAP256SHA256 => .sha256
  | .mlDSA87Ed448SHAKE256 => .shake256_64
  | _ => .sha512

/-- Returns `true` iff `alg` is one of the two RFC 10073 Composite ML-DSA + Ed25519 algorithms
(`id-MLDSA44-Ed25519-SHA512` or `id-MLDSA65-Ed25519-SHA512`). -/
@[expose] def isEd25519 : Algorithm → Bool
  | .mlDSA44Ed25519SHA512 | .mlDSA65Ed25519SHA512 => true
  | _ => false

/-- Fixed byte width of the ML-DSA public key component (RFC 10073, Section 4 Table 1). -/
@[expose] def mldsaPubKeyBytes (alg : Algorithm) : ℕ :=
  match alg.mldsaLevel with
  | .mlDSA44 => 1312
  | .mlDSA65 => 1952
  | .mlDSA87 => 2592

/-- Fixed byte width of the ML-DSA private key seed component (`ξ`, 32 bytes for all levels;
RFC 10073, Section 4 Table 1). -/
@[expose] def mldsaSeedBytes : ℕ := 32

/-- Fixed byte width of the ML-DSA signature component (RFC 10073, Section 4 Table 1). -/
@[expose] def mldsaSigBytes (alg : Algorithm) : ℕ :=
  match alg.mldsaLevel with
  | .mlDSA44 => 2420
  | .mlDSA65 => 3309
  | .mlDSA87 => 4627

/-- The ML-DSA public-key byte width matches FIPS 204's `32 + 320 * k`. -/
theorem mldsaPubKeyBytes_eq_fips204 (alg : Algorithm) :
    alg.mldsaPubKeyBytes = 32 + 320 * alg.mldsaLevel.params.k := by
  cases alg <;> decide

/-- Exhaustive list of all 18 RFC 10073 Composite ML-DSA algorithms. -/
@[expose] def all : List Algorithm :=
  [ .mlDSA44RSA2048PssSHA256, .mlDSA44RSA2048Pkcs15SHA256, .mlDSA44Ed25519SHA512,
    .mlDSA44ECDSAP256SHA256, .mlDSA65RSA3072PssSHA512, .mlDSA65RSA3072Pkcs15SHA512,
    .mlDSA65RSA4096PssSHA512, .mlDSA65RSA4096Pkcs15SHA512, .mlDSA65ECDSAP256SHA512,
    .mlDSA65ECDSAP384SHA512, .mlDSA65ECDSABrainpoolP256SHA512, .mlDSA65Ed25519SHA512,
    .mlDSA87ECDSAP384SHA512, .mlDSA87ECDSABrainpoolP384SHA512, .mlDSA87Ed448SHAKE256,
    .mlDSA87RSA3072PssSHA512, .mlDSA87RSA4096PssSHA512, .mlDSA87ECDSAP521SHA512 ]

/-- Every `Algorithm` appears in `Algorithm.all`. -/
theorem mem_all (alg : Algorithm) : alg ∈ all := by
  cases alg <;> simp [all]

private theorem all_oidArc_inj_check :
    all.all (fun a => all.all (fun b => (a.oidArc != b.oidArc) || (a == b))) = true := by
  decide

/-- Distinct RFC 10073 algorithms have distinct IANA OID arcs. -/
theorem oidArc_injective : Function.Injective oidArc := by
  intro a b h
  have hcheck := List.all_eq_true.mp (List.all_eq_true.mp all_oidArc_inj_check a (mem_all a))
    b (mem_all b)
  simp only [h, bne_self_eq_false, Bool.false_or, beq_iff_eq] at hcheck
  exact hcheck

/-- Every RFC 10073 algorithm label has length at most 255 bytes, so passing `mldsa_ctx = Label`
to FIPS 204 ML-DSA always satisfies Algorithm 2/3's context length guard. -/
theorem label_length_le_255 (alg : Algorithm) : alg.label.length ≤ 255 := by
  cases alg <;> decide

scoped grind_pattern label_length_le_255 => alg.label.length

/-- Every RFC 10073 algorithm label is nonempty (so `mldsa_ctx = Label` is always distinct from
standalone pure ML-DSA's default empty context `ctx = []`, RFC 10073 Section 9.2.3). -/
theorem label_ne_nil (alg : Algorithm) : alg.label ≠ [] := by
  cases alg <;> decide

private theorem all_label_prefix_free_check :
    all.all (fun a => all.all (fun b => (a == b) || !a.label.isPrefixOf b.label)) = true := by
  decide

/-- Distinct RFC 10073 algorithm labels are pairwise prefix-free: no label is a prefix of a
different algorithm's label. -/
theorem label_not_prefix_of_ne {a b : Algorithm} (hab : a ≠ b) : ¬ (a.label <+: b.label) := by
  intro hpre
  have hcheck := List.all_eq_true.mp (List.all_eq_true.mp all_label_prefix_free_check a
    (mem_all a)) b (mem_all b)
  have hpreB : a.label.isPrefixOf b.label = true := List.isPrefixOf_iff_prefix.mpr hpre
  simp only [beq_eq_false_iff_ne.mpr hab, hpreB, Bool.not_true, Bool.or_self] at hcheck
  exact Bool.false_ne_true hcheck

/-- Distinct RFC 10073 algorithms have distinct byte labels. -/
theorem label_injective : Function.Injective label := by
  intro a b h
  by_contra hab
  exact label_not_prefix_of_ne hab (h ▸ List.prefix_refl _)

end Algorithm

/-! ### Message representative `M'` and framing (RFC 10073 Sections 2.2, 3.2, 10.5) -/

/-- Build the Composite ML-DSA message representative
`M' = Prefix || Label || len(ctx) || ctx || ph` from an already-computed pre-hash digest `ph`
(RFC 10073, Sections 2.2 and 10.5; RFC 10082, Section 3.1). Returns `none` when `ctx.length > 255`.
-/
@[expose] def messageRepresentativeFromDigest (alg : Algorithm) (ctx digest : List Byte) :
    Option (List Byte) :=
  if ctx.length ≤ 255 then
    some (compositePrefix ++ alg.label ++ [Fin.ofNat 256 ctx.length] ++ ctx ++ digest)
  else
    none

/-- Build the Composite ML-DSA message representative
`M' = Prefix || Label || len(ctx) || ctx || PH(M)` for raw message `msg` and application context
`ctx` (RFC 10073, Sections 2.2, 3.2, and 3.3). Returns `none` when `ctx.length > 255`. -/
@[expose] def messageRepresentative (alg : Algorithm) (ctx msg : List Byte) : Option (List Byte) :=
  messageRepresentativeFromDigest alg ctx (alg.preHash.eval msg)

/-- RFC 10082 Section 3.3 CMS message representative, fixing the application context `ctx` to the
empty byte string (`len(ctx) = 0x00`). -/
@[expose] def cmsMessageRepresentative (alg : Algorithm) (msg : List Byte) : List Byte :=
  compositePrefix ++ alg.label ++ [0] ++ alg.preHash.eval msg

/-- `messageRepresentativeFromDigest` unfolds to `some (...)` whenever `ctx.length ≤ 255`. -/
@[simp, scoped grind =] theorem messageRepresentativeFromDigest_of_le (alg : Algorithm)
    {ctx : List Byte} (hctx : ctx.length ≤ 255) (digest : List Byte) :
    messageRepresentativeFromDigest alg ctx digest =
      some (compositePrefix ++ alg.label ++ [Fin.ofNat 256 ctx.length] ++ ctx ++ digest) := by
  simp [messageRepresentativeFromDigest, hctx]

/-- `messageRepresentativeFromDigest` rejects contexts longer than 255 bytes. -/
@[simp, scoped grind =] theorem messageRepresentativeFromDigest_of_gt (alg : Algorithm)
    {ctx : List Byte} (hctx : 255 < ctx.length) (digest : List Byte) :
    messageRepresentativeFromDigest alg ctx digest = none := by
  simp [messageRepresentativeFromDigest, Nat.not_le.mpr hctx]

/-- `cmsMessageRepresentative` is `messageRepresentative` with empty context `ctx = []`. -/
@[simp, scoped grind =] theorem messageRepresentative_nil_eq_cms (alg : Algorithm)
    (msg : List Byte) :
    messageRepresentative alg [] msg = some (cmsMessageRepresentative alg msg) := by
  simp [messageRepresentative, cmsMessageRepresentative]

/-- Every valid message representative starts with `compositePrefix` (RFC 10073, Section 9.4). -/
theorem isCompositePrefixed_of_messageRepresentativeFromDigest {alg : Algorithm}
    {ctx digest m' : List Byte}
    (h : messageRepresentativeFromDigest alg ctx digest = some m') :
    isCompositePrefixed m' = true := by
  unfold messageRepresentativeFromDigest at h
  split_ifs at h with hctx
  · injection h with hm'
    subst hm'
    rw [isCompositePrefixed, List.isPrefixOf_iff_prefix]
    refine ⟨alg.label ++ [Fin.ofNat 256 ctx.length] ++ ctx ++ digest, ?_⟩
    simp [List.append_assoc]

/-- Every `cmsMessageRepresentative` starts with `compositePrefix`. -/
@[simp, scoped grind =] theorem isCompositePrefixed_cmsMessageRepresentative (alg : Algorithm)
    (msg : List Byte) :
    isCompositePrefixed (cmsMessageRepresentative alg msg) = true :=
  isCompositePrefixed_of_messageRepresentativeFromDigest (messageRepresentative_nil_eq_cms alg msg)

/-- **Global cross-algorithm framing injectivity:** because `compositePrefix` is fixed, the 18
RFC 10073 labels are pairwise prefix-free, and `len(ctx) ≤ 255` fits unambiguously in one byte,
`messageRepresentativeFromDigest` uniquely determines `(alg, ctx, digest)`. -/
theorem messageRepresentativeFromDigest_injective
    {alg₁ alg₂ : Algorithm} {ctx₁ ctx₂ ph₁ ph₂ m' : List Byte}
    (h₁ : messageRepresentativeFromDigest alg₁ ctx₁ ph₁ = some m')
    (h₂ : messageRepresentativeFromDigest alg₂ ctx₂ ph₂ = some m') :
    alg₁ = alg₂ ∧ ctx₁ = ctx₂ ∧ ph₁ = ph₂ := by
  unfold messageRepresentativeFromDigest at h₁ h₂
  split_ifs at h₁ with hc₁
  split_ifs at h₂ with hc₂
  have hraw : compositePrefix ++ alg₁.label ++ [Fin.ofNat 256 ctx₁.length] ++ ctx₁ ++ ph₁ =
      compositePrefix ++ alg₂.label ++ [Fin.ofNat 256 ctx₂.length] ++ ctx₂ ++ ph₂ := by
    exact Option.some.inj (h₁.trans h₂.symm)
  have htail : alg₁.label ++ ([Fin.ofNat 256 ctx₁.length] ++ ctx₁ ++ ph₁) =
      alg₂.label ++ ([Fin.ofNat 256 ctx₂.length] ++ ctx₂ ++ ph₂) := by
    apply List.append_cancel_left (as := compositePrefix)
    simpa only [List.append_assoc] using hraw
  have halg : alg₁ = alg₂ := by
    by_contra hne
    rcases List.append_eq_append_iff.mp htail with ⟨u, hu, _⟩ | ⟨u, hu, _⟩
    · exact Algorithm.label_not_prefix_of_ne hne ⟨u, hu.symm⟩
    · exact Algorithm.label_not_prefix_of_ne (Ne.symm hne) ⟨u, hu.symm⟩
  subst halg
  have hafter : [Fin.ofNat 256 ctx₁.length] ++ (ctx₁ ++ ph₁) =
      [Fin.ofNat 256 ctx₂.length] ++ (ctx₂ ++ ph₂) := by
    have := List.append_cancel_left htail
    simpa only [List.append_assoc] using this
  have hbyte : Fin.ofNat 256 ctx₁.length = Fin.ofNat 256 ctx₂.length := by
    simpa using congrArg List.head? hafter
  have hlen : ctx₁.length = ctx₂.length := by
    have hv := congrArg Fin.val hbyte
    simp only [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : ctx₁.length < 256),
      Nat.mod_eq_of_lt (by omega : ctx₂.length < 256)] at hv
    exact hv
  have hrest : ctx₁ ++ ph₁ = ctx₂ ++ ph₂ :=
    List.append_cancel_left (as := [Fin.ofNat 256 ctx₁.length]) (hbyte ▸ hafter)
  obtain ⟨hctx, hph⟩ := List.append_inj hrest hlen
  exact ⟨rfl, hctx, hph⟩

/-- **Pre-hash collision extraction from `M'` collisions:** equal composite message representatives
across arbitrary algorithms and contexts force the same algorithm, the same context, and colliding
pre-hash digests `PH(msg₁) = PH(msg₂)`. -/
theorem messageRepresentative_eq_implies_preHash_eq
    {alg₁ alg₂ : Algorithm} {ctx₁ ctx₂ msg₁ msg₂ m' : List Byte}
    (h₁ : messageRepresentative alg₁ ctx₁ msg₁ = some m')
    (h₂ : messageRepresentative alg₂ ctx₂ msg₂ = some m') :
    alg₁ = alg₂ ∧ ctx₁ = ctx₂ ∧ alg₁.preHash.eval msg₁ = alg₂.preHash.eval msg₂ :=
  messageRepresentativeFromDigest_injective h₁ h₂

/-! ### Wire serialization and deserialization (RFC 10073 Section 4) -/

/-- RFC 10073 Section 4.1 public-key serialization: `mldsaPK || tradPK`. -/
@[expose] def serializePublicKey (mldsaPK tradPK : List Byte) : List Byte :=
  mldsaPK ++ tradPK

/-- RFC 10073 Section 4.1 public-key deserialization: split at `alg.mldsaPubKeyBytes`, returning
`none` unless strictly more than `alg.mldsaPubKeyBytes` bytes are present (so both the fixed-width
ML-DSA public key and a non-empty traditional public-key component are present). -/
@[expose] def deserializePublicKey (alg : Algorithm) (bytes : List Byte) :
    Option (List Byte × List Byte) :=
  if alg.mldsaPubKeyBytes < bytes.length then
    some (bytes.take alg.mldsaPubKeyBytes, bytes.drop alg.mldsaPubKeyBytes)
  else
    none

/-- RFC 10073 Section 4.2 private-key serialization: `mldsaSeed || tradSK`. -/
@[expose] def serializePrivateKey (mldsaSeed tradSK : List Byte) : List Byte :=
  mldsaSeed ++ tradSK

/-- RFC 10073 Section 4.2 private-key deserialization: split at the fixed 32-byte ML-DSA seed
length, returning `none` unless strictly more than 32 bytes are present (so both the 32-byte
ML-DSA seed and a non-empty traditional private-key component are present). -/
@[expose] def deserializePrivateKey (bytes : List Byte) : Option (List Byte × List Byte) :=
  if Algorithm.mldsaSeedBytes < bytes.length then
    some (bytes.take Algorithm.mldsaSeedBytes, bytes.drop Algorithm.mldsaSeedBytes)
  else
    none

/-- RFC 10073 Section 4.3 signature serialization: `mldsaSig || tradSig`. -/
@[expose] def serializeSignatureValue (mldsaSig tradSig : List Byte) : List Byte :=
  mldsaSig ++ tradSig

/-- RFC 10073 Section 4.3 signature deserialization: split at `alg.mldsaSigBytes`, returning `none`
unless strictly more than `alg.mldsaSigBytes` bytes are present (so both the fixed-width ML-DSA
signature and a non-empty traditional signature component are present). -/
@[expose] def deserializeSignatureValue (alg : Algorithm) (bytes : List Byte) :
    Option (List Byte × List Byte) :=
  if alg.mldsaSigBytes < bytes.length then
    some (bytes.take alg.mldsaSigBytes, bytes.drop alg.mldsaSigBytes)
  else
    none

private theorem splitFixedPrefix_eq_some_iff (n : ℕ) (bytes left right : List Byte) :
    (if n < bytes.length then some (bytes.take n, bytes.drop n) else none) =
        some (left, right) ↔
      left ++ right = bytes ∧ left.length = n ∧ right ≠ [] := by
  constructor
  · intro h
    split_ifs at h with hlt
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    refine ⟨List.take_append_drop n bytes, List.length_take_of_le (Nat.le_of_lt hlt), ?_⟩
    intro hnil
    have hdrop := congrArg List.length hnil
    rw [List.length_drop, List.length_nil] at hdrop
    omega
  · rintro ⟨rfl, hlen, hright⟩
    have hlt : n < (left ++ right).length := by
      cases right with
      | nil => exact (hright rfl).elim
      | cons _ _ =>
        simp only [List.length_append, List.length_cons, hlen]
        omega
    simp only [hlt, ↓reduceIte, List.take_left' hlen, List.drop_left' hlen]

/-- `deserializePublicKey` succeeds iff `bytes = serializePublicKey mldsaPK tradPK` with
`mldsaPK.length = alg.mldsaPubKeyBytes` and a non-empty traditional public key `tradPK ≠ []`. -/
theorem deserializePublicKey_eq_some_iff (alg : Algorithm)
    (bytes mldsaPK tradPK : List Byte) :
    deserializePublicKey alg bytes = some (mldsaPK, tradPK) ↔
      serializePublicKey mldsaPK tradPK = bytes ∧
      mldsaPK.length = alg.mldsaPubKeyBytes ∧
      tradPK ≠ [] :=
  splitFixedPrefix_eq_some_iff alg.mldsaPubKeyBytes bytes mldsaPK tradPK

/-- `deserializePrivateKey` succeeds iff `bytes = serializePrivateKey mldsaSeed tradSK` with
`mldsaSeed.length = Algorithm.mldsaSeedBytes` and a non-empty traditional key `tradSK ≠ []`. -/
theorem deserializePrivateKey_eq_some_iff (bytes mldsaSeed tradSK : List Byte) :
    deserializePrivateKey bytes = some (mldsaSeed, tradSK) ↔
      serializePrivateKey mldsaSeed tradSK = bytes ∧
      mldsaSeed.length = Algorithm.mldsaSeedBytes ∧
      tradSK ≠ [] :=
  splitFixedPrefix_eq_some_iff Algorithm.mldsaSeedBytes bytes mldsaSeed tradSK

/-- `deserializeSignatureValue` succeeds iff `bytes = serializeSignatureValue mldsaSig tradSig`
with `mldsaSig.length = alg.mldsaSigBytes` and a non-empty traditional signature `tradSig ≠ []`. -/
theorem deserializeSignatureValue_eq_some_iff (alg : Algorithm)
    (bytes mldsaSig tradSig : List Byte) :
    deserializeSignatureValue alg bytes = some (mldsaSig, tradSig) ↔
      serializeSignatureValue mldsaSig tradSig = bytes ∧
      mldsaSig.length = alg.mldsaSigBytes ∧
      tradSig ≠ [] :=
  splitFixedPrefix_eq_some_iff alg.mldsaSigBytes bytes mldsaSig tradSig

/-- Public-key serialization followed by deserialization recovers `(mldsaPK, tradPK)` when
`mldsaPK` has width `alg.mldsaPubKeyBytes` and `tradPK` is non-empty. -/
@[simp, scoped grind =] theorem deserializePublicKey_serializePublicKey (alg : Algorithm)
    {mldsaPK tradPK : List Byte} (h : mldsaPK.length = alg.mldsaPubKeyBytes)
    (htrad : tradPK ≠ []) :
    deserializePublicKey alg (serializePublicKey mldsaPK tradPK) = some (mldsaPK, tradPK) :=
  (deserializePublicKey_eq_some_iff alg _ mldsaPK tradPK).mpr ⟨rfl, h, htrad⟩

/-- Private-key serialization followed by deserialization recovers `(mldsaSeed, tradSK)` when
`mldsaSeed` has width `Algorithm.mldsaSeedBytes` (32 bytes) and `tradSK` is non-empty. -/
@[simp, scoped grind =] theorem deserializePrivateKey_serializePrivateKey
    {mldsaSeed tradSK : List Byte} (h : mldsaSeed.length = Algorithm.mldsaSeedBytes)
    (htrad : tradSK ≠ []) :
    deserializePrivateKey (serializePrivateKey mldsaSeed tradSK) = some (mldsaSeed, tradSK) :=
  (deserializePrivateKey_eq_some_iff _ mldsaSeed tradSK).mpr ⟨rfl, h, htrad⟩

/-- Signature serialization followed by deserialization recovers `(mldsaSig, tradSig)` when
`mldsaSig` has width `alg.mldsaSigBytes` and `tradSig` is non-empty. -/
@[simp, scoped grind =] theorem deserializeSignatureValue_serializeSignatureValue (alg : Algorithm)
    {mldsaSig tradSig : List Byte} (h : mldsaSig.length = alg.mldsaSigBytes)
    (htrad : tradSig ≠ []) :
    deserializeSignatureValue alg (serializeSignatureValue mldsaSig tradSig) =
      some (mldsaSig, tradSig) :=
  (deserializeSignatureValue_eq_some_iff alg _ mldsaSig tradSig).mpr ⟨rfl, h, htrad⟩

/-! ### Concrete RFC 10073 ML-DSA + Ed25519 byte-level signing and verification -/

/-- Compute the Ed25519 component signature over the RFC 10073 message representative `M'`
(`RFC 10073`, Section 3.2 Step 4 and Section 4 for `id-MLDSA44-Ed25519-SHA512` and
`id-MLDSA65-Ed25519-SHA512`; `RFC 8032`, Section 5.1.6). Returns `none` if `alg` is not an Ed25519
composite algorithm (`!alg.isEd25519`), if `tradSK.length ≠ 32`, or if `ctx.length > 255`. -/
@[expose] def signEd25519Component (alg : Algorithm) (tradSK msg ctx : List Byte) :
    Option (List Byte) := do
  if !alg.isEd25519 || tradSK.length != 32 then none
  else
    let m' ← messageRepresentative alg ctx msg
    return Ed25519.sign tradSK m'

/-- Characterization of `signEd25519Component`: signing succeeds iff `alg` is an Ed25519 composite
algorithm, `tradSK` is an exact 32-byte RFC 8032 secret key, and `messageRepresentative` succeeds.
-/
theorem signEd25519Component_eq_some_iff (alg : Algorithm)
    (tradSK msg ctx tradSig : List Byte) :
    signEd25519Component alg tradSK msg ctx = some tradSig ↔
      alg.isEd25519 = true ∧
      tradSK.length = 32 ∧
      ∃ m', messageRepresentative alg ctx msg = some m' ∧
        tradSig = Ed25519.sign tradSK m' := by
  unfold signEd25519Component
  cases halg : alg.isEd25519 with
  | false => simp only [Bool.not_false, Bool.true_or, ↓reduceIte, reduceCtorEq, false_and]
  | true =>
    cases hsk : (tradSK.length != 32) with
    | true =>
      have hne : tradSK.length ≠ 32 := bne_iff_ne.mp hsk
      simp only [Bool.not_true, Bool.false_or, ↓reduceIte, reduceCtorEq, true_and, hne, false_and]
    | false =>
      have heq : tradSK.length = 32 := bne_eq_false_iff_eq.mp hsk
      cases hm : messageRepresentative alg ctx msg with
      | none =>
        simp only [Bool.not_true, Bool.false_or, ↓reduceIte, Option.bind_eq_bind, Option.bind_none,
          reduceCtorEq, true_and, heq, false_iff, not_exists, not_and]
        intro _ h
        cases h
      | some m' =>
        simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
          Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq, true_and, heq,
          exists_eq_left']
        exact eq_comm

/-- Every Ed25519 component signature produced by `signEd25519Component` for an Ed25519 composite
algorithm and 32-byte RFC 8032 secret key verifies under `Ed25519.keygen tradSK` on the RFC 10073
message representative `M'`. -/
theorem verify_signEd25519Component (alg : Algorithm) (tradSK msg ctx : List Byte)
    (halg : alg.isEd25519 = true) (hsk : tradSK.length = 32) (hctx : ctx.length ≤ 255) :
    ∃ m' tradSig,
      messageRepresentative alg ctx msg = some m' ∧
      signEd25519Component alg tradSK msg ctx = some tradSig ∧
      Ed25519.verify (Ed25519.keygen tradSK) m' tradSig = true := by
  have hm : messageRepresentative alg ctx msg =
      some (compositePrefix ++ alg.label ++ [Fin.ofNat 256 ctx.length] ++ ctx ++
        alg.preHash.eval msg) :=
    messageRepresentativeFromDigest_of_le alg hctx _
  refine ⟨_, Ed25519.sign tradSK _, hm, ?_, Ed25519.verify_sign tradSK _⟩
  exact (signEd25519Component_eq_some_iff alg tradSK msg ctx _).mpr ⟨halg, hsk, _, hm, rfl⟩

/-- RFC 10073 Section 3.3 verification for Composite ML-DSA paired with Ed25519
(`id-MLDSA44-Ed25519-SHA512` and `id-MLDSA65-Ed25519-SHA512`). Returns `none` if `!alg.isEd25519`,
`ctx.length > 255`, or FIPS 204 XOF stream exhaustion occurs, `some false` on malformed
serialization or component rejection, and `some true` iff both `MLDSA.FIPS204.verify` (with
`mldsa_ctx = alg.label`) and `Ed25519.verify` accept `M'`. -/
@[expose] def verifyMLDSAEd25519 (alg : Algorithm) (pk msg sig ctx : List Byte) : Option Bool := do
  if !alg.isEd25519 then none
  else
    let m' ← messageRepresentative alg ctx msg
    let some (mldsaPK, tradPK) := deserializePublicKey alg pk | return false
    let some (mldsaSig, tradSig) := deserializeSignatureValue alg sig | return false
    let mldsaOk ← MLDSA.FIPS204.verify alg.mldsaLevel mldsaPK (Keccak.bytesToBitsLE m')
      alg.label mldsaSig
    return mldsaOk && Ed25519.verify tradPK m' tradSig

/-- Conjunction characterization of `verifyMLDSAEd25519`: acceptance requires an Ed25519 composite
algorithm, valid framing `M'`, valid public-key and signature splitting, FIPS 204 ML-DSA acceptance
under `mldsa_ctx = alg.label`, and RFC 8032 Ed25519 acceptance on `M'`. -/
theorem verifyMLDSAEd25519_eq_some_true_iff (alg : Algorithm) (pk msg sig ctx : List Byte) :
    verifyMLDSAEd25519 alg pk msg sig ctx = some true ↔
      alg.isEd25519 = true ∧
      ∃ m' mldsaPK tradPK mldsaSig tradSig,
        messageRepresentative alg ctx msg = some m' ∧
        deserializePublicKey alg pk = some (mldsaPK, tradPK) ∧
        deserializeSignatureValue alg sig = some (mldsaSig, tradSig) ∧
        MLDSA.FIPS204.verify alg.mldsaLevel mldsaPK (Keccak.bytesToBitsLE m')
          alg.label mldsaSig = some true ∧
        Ed25519.verify tradPK m' tradSig = true := by
  unfold verifyMLDSAEd25519
  cases hed : alg.isEd25519 with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
    cases hm : messageRepresentative alg ctx msg with
    | none => simp
    | some m' =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      cases hpk : deserializePublicKey alg pk with
      | none => simp
      | some pkPair =>
        rcases pkPair with ⟨mldsaPK, tradPK⟩
        simp only
        cases hsig : deserializeSignatureValue alg sig with
        | none => simp
        | some sigPair =>
          rcases sigPair with ⟨mldsaSig, tradSig⟩
          simp only
          cases hv : MLDSA.FIPS204.verify alg.mldsaLevel mldsaPK (Keccak.bytesToBitsLE m')
              alg.label mldsaSig with
          | none => simp [hv]
          | some b =>
            cases b <;> simp [hv]

end Cslib.Crypto.CompositeSig
