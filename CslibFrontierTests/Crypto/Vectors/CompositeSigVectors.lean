/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.CompositeSig.Spec

/-!
# Kernel-verified conformance and boundary vectors for LAMPS Composite ML-DSA (RFC 10073 / 10082)

Pure-kernel (`decide` / `decide +kernel`, zero `native_decide`, zero `sorry`, default
`maxHeartbeats`) conformance, registry, framing, serialization, and component-signature vectors
exercising the canonical definitions in `CslibFrontier.Crypto.Protocols.CompositeSig.Spec`
directly.

This module complements (and does not duplicate) the RFC 10073 Appendix D
(`id-MLDSA65-ECDSA-P256-SHA512`) and Appendix E (`id-MLDSA44-Ed25519-SHA512`) checks in
`CslibFrontierTests/Crypto/CompositeMLDSA.lean`, as well as the standalone hash suites in
`CslibFrontierTests/Crypto/{SHA2,Keccak}` and `CslibFrontierTests/Crypto/Vectors/SymmetricAndHash`:

* **Official published constants & digests:**
  - Exact 32-byte ASCII hex of `compositePrefix` (`"CompositeAlgorithmSignatures2025"`, RFC 10073
    Section 2.2, locator not verified) and RFC 10073 Section 9.4 (locator not verified)
    `isCompositePrefixed` positive and near-miss negative boundaries.
  - Exhaustive verification of all 18 IANA-registered entries in `Algorithm.all`
    (`1.3.6.1.5.5.7.6.37`–`54`; RFC 10073 Sections 4, 6, 8.2 and RFC 10082 Sections 2, 3.4,
    locators not verified): exact `oidArc`, ASCII `labelString`/`label`, `mldsaLevel`, `preHash`,
    `isEd25519`, `mldsaPubKeyBytes`, `mldsaSigBytes`, `mldsaSeedBytes`, and pairwise distinctness
    (`Nodup`) of OID arcs and domain labels.
  - Official NIST FIPS 180-4 [NISTFIPS1804] (SHA-256, SHA-512) and FIPS 202 [NISTFIPS202]
    (SHAKE256/64) digests routed through `CompositeSig.PreHash.eval` (exercising the `PreHash`
    dispatch and framing rather than duplicating standalone hash tests, with SHAKE256/64 proved
    purely in Lean's kernel via a single `keccakP1600Rounds24` evaluation).
  - Official RFC 8032 Section 7.1 Test 1 [JosefssonLiusvaara2017] Ed25519 key pair routed through
    `signEd25519Component` for `id-MLDSA65-Ed25519-SHA512`.
* **Spec-derived framing, serialization, and verification boundaries:**
  - `messageRepresentative` and `cmsMessageRepresentative` across all three pre-hash families
    (`.mlDSA44ECDSAP256SHA256`, `.mlDSA65Ed25519SHA512`, `.mlDSA87Ed448SHAKE256`), 255-byte vs.
    256-byte context-length boundaries with non-empty digests, and cross-algorithm domain
    separation.
  - Exact `serializePublicKey`/`deserializePublicKey`, `serializePrivateKey`/
    `deserializePrivateKey`, and `serializeSignatureValue`/`deserializeSignatureValue` round-trips
    across all three FIPS 204 [NISTFIPS204] levels (`ML-DSA-44`, `ML-DSA-65`, `ML-DSA-87`),
    ML-DSA-only truncated (0-byte traditional component) rejections, and `-1` / empty rejection
    boundaries.
  - `signEd25519Component` and `verifyMLDSAEd25519` positive/negative boundaries: non-Ed25519
    algorithm gating (`none`), non-32-byte Ed25519 secret-key rejection (`0`, `16`, `31`, `33`, and
    `64` bytes returning `none`), 256-byte context rejection (`none`), malformed PK/signature
    length rejection (`some false`), invalid ML-DSA signature decoding (`some false`), and 1-bit
    `R`/`S` tamper plus cross-algorithm Ed25519 replay rejection (`false`).
-/

-- This test module verifies the exported CompositeSig API and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.Vectors.CompositeSigVectors

open Cslib Cslib.Crypto Cslib.Crypto.CompositeSig Cslib.Crypto.Keccak

/-! ### 1. Domain prefix (`compositePrefix`) and prefix guard (`isCompositePrefixed`) -/

private def compositePrefixHex : List Byte :=
  [0x43, 0x6f, 0x6d, 0x70, 0x6f, 0x73, 0x69, 0x74, 0x65, 0x41, 0x6c, 0x67,
   0x6f, 0x72, 0x69, 0x74, 0x68, 0x6d, 0x53, 0x69, 0x67, 0x6e, 0x61, 0x74,
   0x75, 0x72, 0x65, 0x73, 0x32, 0x30, 0x32, 0x35]

private def flipByteAt (idx : ℕ) (bs : List Byte) : List Byte :=
  bs.mapIdx fun i b =>
    if i = idx then ⟨b.val ^^^ 1, Nat.xor_lt_two_pow b.isLt (by decide)⟩ else b

/-- RFC 10073 Sections 2.2 and 9.4 (locators not verified): exact 32-byte ASCII hex of
`compositePrefix` (`"CompositeAlgorithmSignatures2025"`), and `isCompositePrefixed` positive
matches vs. empty, 31-byte truncated, and 1-bit-flipped (first, middle, final byte) boundaries. -/
theorem compositeSig_prefix_and_guard_boundaries :
    compositePrefix = compositePrefixHex ∧
    isCompositePrefixed compositePrefixHex = true ∧
    isCompositePrefixed (compositePrefixHex ++ [0x00]) = true ∧
    isCompositePrefixed [] = false ∧
    isCompositePrefixed (compositePrefixHex.take 31) = false ∧
    isCompositePrefixed (flipByteAt 0 compositePrefixHex) = false ∧
    isCompositePrefixed (flipByteAt 15 compositePrefixHex) = false ∧
    isCompositePrefixed (flipByteAt 31 compositePrefixHex) = false := by
  decide +kernel

/-! ### 2. `PreHash.digestLen` and `PreHash.eval` dispatch on NIST FIPS 180-4 / FIPS 202 inputs -/

private def msgABC : List Byte := [0x61, 0x62, 0x63]

private def msg448 : List Byte :=
  asciiBytes "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"

private def sha256AbcExpected : List Byte :=
  [0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea, 0x41, 0x41, 0x40, 0xde,
   0x5d, 0xae, 0x22, 0x23, 0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c,
   0xb4, 0x10, 0xff, 0x61, 0xf2, 0x00, 0x15, 0xad]

private def sha256Msg448Expected : List Byte :=
  [0x24, 0x8d, 0x6a, 0x61, 0xd2, 0x06, 0x38, 0xb8, 0xe5, 0xc0, 0x26, 0x93,
   0x0c, 0x3e, 0x60, 0x39, 0xa3, 0x3c, 0xe4, 0x59, 0x64, 0xff, 0x21, 0x67,
   0xf6, 0xec, 0xed, 0xd4, 0x19, 0xdb, 0x06, 0xc1]

private def sha512AbcExpected : List Byte :=
  [0xdd, 0xaf, 0x35, 0xa1, 0x93, 0x61, 0x7a, 0xba, 0xcc, 0x41, 0x73, 0x49,
   0xae, 0x20, 0x41, 0x31, 0x12, 0xe6, 0xfa, 0x4e, 0x89, 0xa9, 0x7e, 0xa2,
   0x0a, 0x9e, 0xee, 0xe6, 0x4b, 0x55, 0xd3, 0x9a, 0x21, 0x92, 0x99, 0x2a,
   0x27, 0x4f, 0xc1, 0xa8, 0x36, 0xba, 0x3c, 0x23, 0xa3, 0xfe, 0xeb, 0xbd,
   0x45, 0x4d, 0x44, 0x23, 0x64, 0x3c, 0xe8, 0x0e, 0x2a, 0x9a, 0xc9, 0x4f,
   0xa5, 0x4c, 0xa4, 0x9f]

private def sha512Msg448Expected : List Byte :=
  [0x20, 0x4a, 0x8f, 0xc6, 0xdd, 0xa8, 0x2f, 0x0a, 0x0c, 0xed, 0x7b, 0xeb,
   0x8e, 0x08, 0xa4, 0x16, 0x57, 0xc1, 0x6e, 0xf4, 0x68, 0xb2, 0x28, 0xa8,
   0x27, 0x9b, 0xe3, 0x31, 0xa7, 0x03, 0xc3, 0x35, 0x96, 0xfd, 0x15, 0xc1,
   0x3b, 0x1b, 0x07, 0xf9, 0xaa, 0x1d, 0x3b, 0xea, 0x57, 0x78, 0x9c, 0xa0,
   0x31, 0xad, 0x85, 0xc7, 0xa7, 0x1d, 0xd7, 0x03, 0x54, 0xec, 0x63, 0x12,
   0x38, 0xca, 0x34, 0x45]

private def shake256AbcExpected : List Byte :=
  [0x48, 0x33, 0x66, 0x60, 0x13, 0x60, 0xa8, 0x77, 0x1c, 0x68, 0x63, 0x08,
   0x0c, 0xc4, 0x11, 0x4d, 0x8d, 0xb4, 0x45, 0x30, 0xf8, 0xf1, 0xe1, 0xee,
   0x4f, 0x94, 0xea, 0x37, 0xe7, 0x8b, 0x57, 0x39, 0xd5, 0xa1, 0x5b, 0xef,
   0x18, 0x6a, 0x53, 0x86, 0xc7, 0x57, 0x44, 0xc0, 0x52, 0x7e, 0x1f, 0xaa,
   0x9f, 0x87, 0x26, 0xe4, 0x62, 0xa1, 0x2a, 0x4f, 0xeb, 0x06, 0xbd, 0x88,
   0x01, 0xe7, 0x51, 0xe4]

/-- Single-block kernel evaluator for `PreHash.shake256_64.eval`, avoiding per-bit re-evaluation
of `keccakP1600Rounds24` when extracting the 64-byte digest from `toSpongeView`. -/
private theorem shake256_64_of_single_block
    (msg : List Byte) (initState outState : Keccak.State) (expected : List Byte)
    (hRate : bytesToBitsLE msg ++ [true, true, true, true] ++
        pad10star1 (64 * shake256Layout.rateLanes)
          (bytesToBitsLE msg ++ [true, true, true, true]).length =
      List.ofFn (toSpongeView shake256Layout initState).1)
    (hCap : List.ofFn (toSpongeView shake256Layout initState).2 =
      List.replicate (64 * shake256Layout.capacityLanes) false)
    (hPerm : keccakP1600Rounds24 initState = outState)
    (hOut : (rateBytesFor shake256Layout (toSpongeView shake256Layout outState).1).take 64 =
      expected) :
    PreHash.shake256_64.eval msg = expected := by
  have hCapEq : (toSpongeView shake256Layout initState).2 = 0 := by
    apply List.ofFn_injective
    rw [hCap]
    exact (List.ofFn_const (n := 64 * shake256Layout.capacityLanes) false).symm
  have hSpongeEq : ((toSpongeView shake256Layout initState).1,
      (0 : BitString (64 * shake256Layout.capacityLanes))) =
      toSpongeView shake256Layout initState :=
    Prod.ext rfl hCapEq.symm
  have hAbs : Sponge.absorb (keccakP1600Rounds24View shake256Layout)
      [(toSpongeView shake256Layout initState).1] =
      keccakP1600Rounds24View shake256Layout (toSpongeView shake256Layout initState) := by
    have h := Sponge.absorb_concat (keccakP1600Rounds24View shake256Layout) []
      (toSpongeView shake256Layout initState).1
    simp only [List.nil_append, Sponge.absorb_nil, Prod.fst_zero, Prod.snd_zero, zero_add] at h
    rw [h, hSpongeEq]
  have hOne : 64 ⌈/⌉ (8 * shake256Layout.rateLanes) = 1 := by decide
  unfold PreHash.eval shake256 byteXof byteSponge bitSponge
  dsimp only
  rw [hRate, BitString.toBlocks_ofFn (by decide), hOne]
  simp only [squeezeBytesFor, Sponge.hashBlocks, hAbs, Sponge.squeeze, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, keccakP1600Rounds24View, ofSpongeView_toSpongeView,
    hPerm, hOut]

private def shake256AbcInitState : Keccak.State :=
  #v[0x000000001f636261, 0, 0, 0, 0,
     0, 0, 0, 0, 0,
     0, 0, 0, 0, 0,
     0, 0x8000000000000000, 0, 0, 0,
     0, 0, 0, 0, 0]

private def shake256AbcOutState : Keccak.State :=
  #v[0x77a8601360663348, 0x4d11c40c0863681c, 0xeee1f1f83045b48d, 0x39578be737ea944f,
     0x86536a18ef5ba1d5, 0xaa1f7e52c04457c7, 0x4f2aa162e426879f, 0xe451e70188bd06eb,
     0x9729f30412148513, 0x7765c5137a04d39f, 0x7b1570244da6ad24, 0x784d94208628dc3c,
     0x093f9912d9dbcddb, 0x3151e92cfb64f113, 0xfccb516d3e9ad0a2, 0x34635ca7d7202762,
     0x29cca771ecd7a2e8, 0xff609b222f43fb4d, 0x664575277e75143a, 0x9aa7b42669370a43,
     0xcae43a3404676906, 0xe571c02246743630, 0x5ad8169603e010bb, 0x486a3b8c2cd61f27,
     0x145888bbaf5e21c8]

/-- Official NIST FIPS 202 [NISTFIPS202] SHAKE256/64 digest of `"abc"` routed through
`CompositeSig.PreHash.shake256_64.eval`, verified purely in Lean's kernel via single-evaluation
`keccakP1600Rounds24`. -/
theorem compositeSig_preHash_shake256_64_abc :
    PreHash.shake256_64.eval msgABC = shake256AbcExpected :=
  shake256_64_of_single_block msgABC shake256AbcInitState shake256AbcOutState shake256AbcExpected
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- RFC 10073 Section 6 and RFC 10082 Section 3.4 Table 1 (locators not verified):
`PreHash.digestLen` across all three constructors (`32`, `64`, `64`) and `PreHash.eval` dispatch
for `.sha256` and `.sha512` on official NIST FIPS 180-4 [NISTFIPS1804] inputs `"abc"` and 448-bit
`msg448` (paired with `compositeSig_preHash_shake256_64_abc` to cover all `PreHash` cases). -/
theorem compositeSig_preHash_digestLen_and_sha2_dispatch :
    PreHash.sha256.digestLen = 32 ∧
    PreHash.sha512.digestLen = 64 ∧
    PreHash.shake256_64.digestLen = 64 ∧
    PreHash.sha256.eval msgABC = sha256AbcExpected ∧
    PreHash.sha256.eval msg448 = sha256Msg448Expected ∧
    PreHash.sha512.eval msgABC = sha512AbcExpected ∧
    PreHash.sha512.eval msg448 = sha512Msg448Expected := by
  decide +kernel

/-! ### 3. Exhaustive `Algorithm.all` registry (all 18 IANA-registered RFC 10073 algorithms) -/

/-- RFC 10073 Sections 6 and 8.2 Table 5, and RFC 10082 Section 2 (locators not verified):
exhaustive verification of all 18 entries in `Algorithm.all` — exact count (`18`), exact
consecutive IANA OID arcs (`37`–`54`), exact ASCII `labelString` table,
`label = asciiBytes labelString`, and pairwise distinctness (`List.Nodup`) of OID arcs, label
strings, and byte labels. -/
theorem compositeSig_algorithm_registry_oids_labels_and_nodup :
    let expectedLabels : List String :=
      [ "COMPSIG-MLDSA44-RSA2048-PSS-SHA256",
        "COMPSIG-MLDSA44-RSA2048-PKCS15-SHA256",
        "COMPSIG-MLDSA44-Ed25519-SHA512",
        "COMPSIG-MLDSA44-ECDSA-P256-SHA256",
        "COMPSIG-MLDSA65-RSA3072-PSS-SHA512",
        "COMPSIG-MLDSA65-RSA3072-PKCS15-SHA512",
        "COMPSIG-MLDSA65-RSA4096-PSS-SHA512",
        "COMPSIG-MLDSA65-RSA4096-PKCS15-SHA512",
        "COMPSIG-MLDSA65-ECDSA-P256-SHA512",
        "COMPSIG-MLDSA65-ECDSA-P384-SHA512",
        "COMPSIG-MLDSA65-ECDSA-BP256-SHA512",
        "COMPSIG-MLDSA65-Ed25519-SHA512",
        "COMPSIG-MLDSA87-ECDSA-P384-SHA512",
        "COMPSIG-MLDSA87-ECDSA-BP384-SHA512",
        "COMPSIG-MLDSA87-Ed448-SHAKE256",
        "COMPSIG-MLDSA87-RSA3072-PSS-SHA512",
        "COMPSIG-MLDSA87-RSA4096-PSS-SHA512",
        "COMPSIG-MLDSA87-ECDSA-P521-SHA512" ]
    Algorithm.all.length = 18 ∧
    Algorithm.all.map Algorithm.oidArc = List.range' 37 18 ∧
    Algorithm.all.map Algorithm.labelString = expectedLabels ∧
    Algorithm.all.all (fun a => a.label == asciiBytes a.labelString) = true ∧
    (Algorithm.all.map Algorithm.oidArc).Nodup ∧
    (Algorithm.all.map Algorithm.labelString).Nodup ∧
    (Algorithm.all.map Algorithm.label).Nodup := by
  decide +kernel

/-- RFC 10073 Section 4 Table 1 and Section 6; RFC 10082 Section 3.4 Table 1 (locators not
verified): exhaustive verification of `mldsaLevel`, `preHash`, `isEd25519`, `mldsaPubKeyBytes`,
`mldsaSigBytes`, and `mldsaSeedBytes` across all 18 algorithms in `Algorithm.all`. -/
theorem compositeSig_algorithm_registry_levels_prehashes_and_sizes :
    Algorithm.mldsaSeedBytes = 32 ∧
    Algorithm.all.map Algorithm.mldsaLevel =
      [ .mlDSA44, .mlDSA44, .mlDSA44, .mlDSA44,
        .mlDSA65, .mlDSA65, .mlDSA65, .mlDSA65,
        .mlDSA65, .mlDSA65, .mlDSA65, .mlDSA65,
        .mlDSA87, .mlDSA87, .mlDSA87, .mlDSA87, .mlDSA87, .mlDSA87 ] ∧
    Algorithm.all.map Algorithm.preHash =
      [ .sha256, .sha256, .sha512, .sha256,
        .sha512, .sha512, .sha512, .sha512,
        .sha512, .sha512, .sha512, .sha512,
        .sha512, .sha512, .shake256_64, .sha512, .sha512, .sha512 ] ∧
    Algorithm.all.map Algorithm.isEd25519 =
      [ false, false, true, false,
        false, false, false, false,
        false, false, false, true,
        false, false, false, false, false, false ] ∧
    Algorithm.all.map Algorithm.mldsaPubKeyBytes =
      [ 1312, 1312, 1312, 1312,
        1952, 1952, 1952, 1952, 1952, 1952, 1952, 1952,
        2592, 2592, 2592, 2592, 2592, 2592 ] ∧
    Algorithm.all.map Algorithm.mldsaSigBytes =
      [ 2420, 2420, 2420, 2420,
        3309, 3309, 3309, 3309, 3309, 3309, 3309, 3309,
        4627, 4627, 4627, 4627, 4627, 4627 ] := by
  decide

/-! ### 4. Message representatives (`M'`) and cross-algorithm domain separation -/

private def seqBytes (start step count : ℕ) : List Byte :=
  (List.range count).map fun i => ⟨(start + i * step) % 256, Nat.mod_lt _ (by decide)⟩

private def ctxP256 : List Byte := asciiBytes "rfc10073-p256"
private def ctxEd65 : List Byte := asciiBytes "rfc10073-mldsa65"
private def ctxEd448 : List Byte := asciiBytes "rfc10073-ed448"

/-- Spec-derived `messageRepresentative` and `cmsMessageRepresentative` vectors across the
SHA-256 (`.mlDSA44ECDSAP256SHA256`) and SHA-512 (`.mlDSA65Ed25519SHA512`) pre-hash families on
`"abc"`, plus 255-byte non-zero context (`0xff` length octet) vs. 256-byte rejection (`none`) and
cross-algorithm domain separation. -/
theorem compositeSig_messageRepresentative_sha2_and_boundaries :
    let ctx255 := seqBytes 0x01 1 255
    let ctx256 := seqBytes 0x01 1 256
    let dig32 := seqBytes 0xa0 3 32
    messageRepresentative .mlDSA44ECDSAP256SHA256 [] msgABC =
      some (cmsMessageRepresentative .mlDSA44ECDSAP256SHA256 msgABC) ∧
    cmsMessageRepresentative .mlDSA44ECDSAP256SHA256 msgABC =
      compositePrefixHex ++ Algorithm.mlDSA44ECDSAP256SHA256.label ++ [0x00] ++
        sha256AbcExpected ∧
    messageRepresentative .mlDSA44ECDSAP256SHA256 ctxP256 msgABC =
      some (compositePrefixHex ++ Algorithm.mlDSA44ECDSAP256SHA256.label ++
        [0x0d] ++ ctxP256 ++ sha256AbcExpected) ∧
    cmsMessageRepresentative .mlDSA65Ed25519SHA512 msgABC =
      compositePrefixHex ++ Algorithm.mlDSA65Ed25519SHA512.label ++ [0x00] ++
        sha512AbcExpected ∧
    messageRepresentative .mlDSA65Ed25519SHA512 ctxEd65 msgABC =
      some (compositePrefixHex ++ Algorithm.mlDSA65Ed25519SHA512.label ++
        [0x10] ++ ctxEd65 ++ sha512AbcExpected) ∧
    messageRepresentativeFromDigest .mlDSA44RSA2048PssSHA256 ctx255 dig32 =
      some (compositePrefixHex ++ Algorithm.mlDSA44RSA2048PssSHA256.label ++
        [0xff] ++ ctx255 ++ dig32) ∧
    messageRepresentativeFromDigest .mlDSA44RSA2048PssSHA256 ctx256 dig32 = none ∧
    messageRepresentativeFromDigest .mlDSA87Ed448SHAKE256 ctx256 shake256AbcExpected = none ∧
    messageRepresentative .mlDSA44Ed25519SHA512 ctxEd65 msgABC ≠
      messageRepresentative .mlDSA65Ed25519SHA512 ctxEd65 msgABC ∧
    messageRepresentative .mlDSA44RSA2048PssSHA256 ctxP256 msgABC ≠
      messageRepresentative .mlDSA44RSA2048Pkcs15SHA256 ctxP256 msgABC ∧
    messageRepresentative .mlDSA65RSA3072PssSHA512 ctxP256 msgABC ≠
      messageRepresentative .mlDSA87RSA3072PssSHA512 ctxP256 msgABC ∧
    isCompositePrefixed (cmsMessageRepresentative .mlDSA44ECDSAP256SHA256 msgABC) = true := by
  decide +kernel

/-- Spec-derived `messageRepresentative` and `cmsMessageRepresentative` vectors for the
SHAKE256/64 composite algorithm `id-MLDSA87-Ed448-SHAKE256` on `"abc"` (empty and non-empty
context, plus `isCompositePrefixed`), reusing `compositeSig_preHash_shake256_64_abc`. -/
theorem compositeSig_messageRepresentative_shake256_ed448 :
    cmsMessageRepresentative .mlDSA87Ed448SHAKE256 msgABC =
      compositePrefixHex ++ Algorithm.mlDSA87Ed448SHAKE256.label ++ [0x00] ++
        shake256AbcExpected ∧
    messageRepresentative .mlDSA87Ed448SHAKE256 ctxEd448 msgABC =
      some (compositePrefixHex ++ Algorithm.mlDSA87Ed448SHAKE256.label ++
        [0x0e] ++ ctxEd448 ++ shake256AbcExpected) ∧
    isCompositePrefixed (cmsMessageRepresentative .mlDSA87Ed448SHAKE256 msgABC) = true := by
  have hph : Algorithm.mlDSA87Ed448SHAKE256.preHash.eval msgABC = shake256AbcExpected :=
    compositeSig_preHash_shake256_64_abc
  simp only [cmsMessageRepresentative, messageRepresentative, hph]
  decide +kernel

/-! ### 5. Wire serialization round-trips and boundary rejections -/

/-- RFC 10073 Sections 4.1-4.2: exact `serializePublicKey`/`deserializePublicKey` round-trips
across all three FIPS 204 levels (`1312`, `1952`, `2592`) for non-empty traditional public keys,
rejection of ML-DSA-only truncated public keys (`[]` traditional component), short/empty PK
rejections (`1311`, `1951`, `2591`), and `serializePrivateKey`/`deserializePrivateKey` valid
composite round-trip plus 32-byte seed-only and short rejections. -/
theorem compositeSig_key_serialization_all_levels_and_rejections :
    let pk44 := List.replicate 1312 (0x44 : Byte)
    let pk65 := List.replicate 1952 (0x65 : Byte)
    let pk87 := List.replicate 2592 (0x87 : Byte)
    let tradPk := seqBytes 0x10 3 32
    let seed32 := seqBytes 0x20 5 32
    let tradSk := seqBytes 0x90 7 32
    deserializePublicKey .mlDSA44RSA2048PssSHA256 (serializePublicKey pk44 []) = none ∧
    deserializePublicKey .mlDSA44Ed25519SHA512 pk44 = none ∧
    deserializePublicKey .mlDSA44ECDSAP256SHA256 (serializePublicKey pk44 []) = none ∧
    deserializePublicKey .mlDSA44ECDSAP256SHA256 (serializePublicKey pk44 tradPk) =
      some (pk44, tradPk) ∧
    deserializePublicKey .mlDSA65Ed25519SHA512 (serializePublicKey pk65 []) = none ∧
    deserializePublicKey .mlDSA65Ed25519SHA512 (serializePublicKey pk65 tradPk) =
      some (pk65, tradPk) ∧
    deserializePublicKey .mlDSA87Ed448SHAKE256 (serializePublicKey pk87 []) = none ∧
    deserializePublicKey .mlDSA87Ed448SHAKE256 (serializePublicKey pk87 tradPk) =
      some (pk87, tradPk) ∧
    deserializePublicKey .mlDSA44ECDSAP256SHA256 [] = none ∧
    deserializePublicKey .mlDSA44Ed25519SHA512 (List.replicate 1311 (0x44 : Byte)) = none ∧
    deserializePublicKey .mlDSA65Ed25519SHA512 (List.replicate 1951 (0x65 : Byte)) = none ∧
    deserializePublicKey .mlDSA87Ed448SHAKE256 (List.replicate 2591 (0x87 : Byte)) = none ∧
    deserializePrivateKey (serializePrivateKey seed32 []) = none ∧
    deserializePrivateKey (serializePrivateKey seed32 tradSk) = some (seed32, tradSk) ∧
    deserializePrivateKey [] = none ∧
    deserializePrivateKey [0x01] = none ∧
    deserializePrivateKey (List.replicate 31 (0x20 : Byte)) = none := by
  decide +kernel

/-- RFC 10073 Section 4.3: exact `serializeSignatureValue`/`deserializeSignatureValue` round-trips
across all three FIPS 204 levels (`2420`, `3309`, `4627`) for non-empty traditional signatures,
rejection of ML-DSA-only truncated signatures (`[]` traditional component), and empty/`-1`
rejections (`2419`, `3308`, `4626`). -/
theorem compositeSig_signature_serialization_all_levels_and_rejections :
    let sig44 := List.replicate 2420 (0x44 : Byte)
    let sig65 := List.replicate 3309 (0x65 : Byte)
    let sig87 := List.replicate 4627 (0x87 : Byte)
    let tradSig := seqBytes 0x30 1 64
    deserializeSignatureValue .mlDSA44RSA2048PssSHA256 (serializeSignatureValue sig44 []) =
      none ∧
    deserializeSignatureValue .mlDSA44Ed25519SHA512 sig44 = none ∧
    deserializeSignatureValue .mlDSA44ECDSAP256SHA256 (serializeSignatureValue sig44 []) =
      none ∧
    deserializeSignatureValue .mlDSA44ECDSAP256SHA256 (serializeSignatureValue sig44 tradSig) =
      some (sig44, tradSig) ∧
    deserializeSignatureValue .mlDSA65Ed25519SHA512 (serializeSignatureValue sig65 []) =
      none ∧
    deserializeSignatureValue .mlDSA65Ed25519SHA512 (serializeSignatureValue sig65 tradSig) =
      some (sig65, tradSig) ∧
    deserializeSignatureValue .mlDSA87Ed448SHAKE256 (serializeSignatureValue sig87 []) =
      none ∧
    deserializeSignatureValue .mlDSA87Ed448SHAKE256 (serializeSignatureValue sig87 tradSig) =
      some (sig87, tradSig) ∧
    deserializeSignatureValue .mlDSA44ECDSAP256SHA256 [] = none ∧
    deserializeSignatureValue .mlDSA44Ed25519SHA512 (List.replicate 2419 (0x44 : Byte)) = none ∧
    deserializeSignatureValue .mlDSA65Ed25519SHA512 (List.replicate 3308 (0x65 : Byte)) = none ∧
    deserializeSignatureValue .mlDSA87Ed448SHAKE256 (List.replicate 4626 (0x87 : Byte)) = none := by
  decide +kernel

/-! ### 6. RFC 8032 Ed25519 component signing (`signEd25519Component`) and `verifyMLDSAEd25519` -/

/-- Official RFC 8032 Section 7.1 Test 1 secret key [JosefssonLiusvaara2017]. -/
private def rfc8032Test1Sk : List Byte :=
  [0x9d, 0x61, 0xb1, 0x9d, 0xef, 0xfd, 0x5a, 0x60, 0xba, 0x84, 0x4a, 0xf4,
   0x92, 0xec, 0x2c, 0xc4, 0x44, 0x49, 0xc5, 0x69, 0x7b, 0x32, 0x69, 0x19,
   0x70, 0x3b, 0xac, 0x03, 0x1c, 0xae, 0x7f, 0x60]

/-- Official RFC 8032 Section 7.1 Test 1 public key [JosefssonLiusvaara2017]. -/
private def rfc8032Test1Pk : List Byte :=
  [0xd7, 0x5a, 0x98, 0x01, 0x82, 0xb1, 0x0a, 0xb7, 0xd5, 0x4b, 0xfe, 0xd3,
   0xc9, 0x64, 0x07, 0x3a, 0x0e, 0xe1, 0x72, 0xf3, 0xda, 0xa6, 0x23, 0x25,
   0xaf, 0x02, 0x1a, 0x68, 0xf7, 0x07, 0x51, 0x1a]

/-- Independently verified RFC 8032 Ed25519 signature under `rfc8032Test1Sk` over the RFC 10073
`id-MLDSA65-Ed25519-SHA512` representative `M'` for `"abc"` with context `"rfc10073-mldsa65"`. -/
private def mldsa65Ed25519SigAbcCtx : List Byte :=
  [0x0f, 0xae, 0x77, 0xf6, 0x2f, 0xec, 0xc9, 0xd9, 0xa0, 0x80, 0x9d, 0x64,
   0x83, 0xbf, 0x62, 0x46, 0x75, 0x24, 0x8e, 0x71, 0xfc, 0x2b, 0x55, 0x82,
   0x0b, 0x55, 0x35, 0x48, 0x82, 0xa7, 0x2c, 0x27, 0x22, 0xfd, 0xd0, 0x70,
   0x6b, 0xcf, 0xd9, 0xb3, 0x87, 0xa6, 0x90, 0x93, 0x36, 0x89, 0x09, 0xe9,
   0x55, 0xdf, 0x17, 0x49, 0x2f, 0x76, 0xc0, 0x96, 0xe6, 0x3c, 0xde, 0x21,
   0xfc, 0x44, 0xff, 0x0b]

/-- Official RFC 8032 Section 7.1 Test 1 key derivation [JosefssonLiusvaara2017] and RFC 10073
`id-MLDSA65-Ed25519-SHA512` `signEd25519Component` vector on `"abc"` with context
`"rfc10073-mldsa65"`, plus 256-byte context rejection and non-Ed25519 algorithm gating. -/
theorem compositeSig_ed25519_mldsa65_sign_and_gating :
    Ed25519.keygen rfc8032Test1Sk = rfc8032Test1Pk ∧
    signEd25519Component .mlDSA65Ed25519SHA512 rfc8032Test1Sk msgABC ctxEd65 =
      some mldsa65Ed25519SigAbcCtx ∧
    mldsa65Ed25519SigAbcCtx.length = 64 ∧
    signEd25519Component .mlDSA44Ed25519SHA512 rfc8032Test1Sk msgABC (List.replicate 256 0) =
      none ∧
    signEd25519Component .mlDSA65Ed25519SHA512 rfc8032Test1Sk msgABC (List.replicate 256 0) =
      none ∧
    signEd25519Component .mlDSA87Ed448SHAKE256 rfc8032Test1Sk msgABC ctxEd65 = none ∧
    signEd25519Component .mlDSA65RSA3072PssSHA512 rfc8032Test1Sk msgABC ctxEd65 = none ∧
    signEd25519Component .mlDSA87ECDSAP521SHA512 rfc8032Test1Sk msgABC ctxEd65 = none := by
  decide +kernel

/-- RFC 8032 Section 5.1.5 [JosefssonLiusvaara2017] and RFC 10073 Sections 3.2 and 4:
`signEd25519Component` succeeds on 32-byte Ed25519 secret keys and rejects 0-, 16-, 31-, 33-, and
64-byte secret keys on both `id-MLDSA44-Ed25519-SHA512` and `id-MLDSA65-Ed25519-SHA512`. -/
theorem compositeSig_signEd25519Component_secret_key_length_guards :
    (signEd25519Component .mlDSA44Ed25519SHA512 rfc8032Test1Sk msgABC []).isSome = true ∧
    signEd25519Component .mlDSA65Ed25519SHA512 rfc8032Test1Sk msgABC ctxEd65 =
      some mldsa65Ed25519SigAbcCtx ∧
    signEd25519Component .mlDSA44Ed25519SHA512 [] msgABC [] = none ∧
    signEd25519Component .mlDSA44Ed25519SHA512 (List.replicate 16 0x42) msgABC [] = none ∧
    signEd25519Component .mlDSA44Ed25519SHA512 (List.replicate 31 0x42) msgABC [] = none ∧
    signEd25519Component .mlDSA44Ed25519SHA512 (List.replicate 33 0x42) msgABC [] = none ∧
    signEd25519Component .mlDSA44Ed25519SHA512 (List.replicate 64 0x42) msgABC [] = none ∧
    signEd25519Component .mlDSA65Ed25519SHA512 [] msgABC ctxEd65 = none ∧
    signEd25519Component .mlDSA65Ed25519SHA512 (List.replicate 16 0x42) msgABC ctxEd65 = none ∧
    signEd25519Component .mlDSA65Ed25519SHA512 (List.replicate 31 0x42) msgABC ctxEd65 = none ∧
    signEd25519Component .mlDSA65Ed25519SHA512 (List.replicate 33 0x42) msgABC ctxEd65 = none ∧
    signEd25519Component .mlDSA65Ed25519SHA512 (List.replicate 64 0x42) msgABC ctxEd65 = none := by
  decide +kernel

/-- Downstream client check for `verify_signEd25519Component`: on `rfc8032Test1Sk` (32 bytes) and
`ctxEd65` (16 bytes), the component signature verifies under `Ed25519.keygen`. -/
theorem compositeSig_verify_signEd25519Component_rfc8032Test1 :
    ∃ m' tradSig,
      messageRepresentative .mlDSA65Ed25519SHA512 ctxEd65 msgABC = some m' ∧
      signEd25519Component .mlDSA65Ed25519SHA512 rfc8032Test1Sk msgABC ctxEd65 = some tradSig ∧
      Ed25519.verify (Ed25519.keygen rfc8032Test1Sk) m' tradSig = true :=
  verify_signEd25519Component .mlDSA65Ed25519SHA512 rfc8032Test1Sk msgABC ctxEd65
    rfl (by decide) (by decide)

/-- Spec-derived RFC 8032 Ed25519 verification checks on the `id-MLDSA65-Ed25519-SHA512`
component signature: accepts honest framed `M'`, rejects 1-bit tampers in `R` (byte 0) and `S`
(byte 32), and rejects cross-algorithm replay against `id-MLDSA44-Ed25519-SHA512`. -/
theorem compositeSig_ed25519_mldsa65_verify_and_tamper_rejections :
    let m'65 := compositePrefixHex ++ Algorithm.mlDSA65Ed25519SHA512.label ++
      [0x10] ++ ctxEd65 ++ sha512AbcExpected
    let m'44 := compositePrefixHex ++ Algorithm.mlDSA44Ed25519SHA512.label ++
      [0x10] ++ ctxEd65 ++ sha512AbcExpected
    Ed25519.verify rfc8032Test1Pk m'65 mldsa65Ed25519SigAbcCtx = true ∧
    Ed25519.verify rfc8032Test1Pk m'65 (flipByteAt 0 mldsa65Ed25519SigAbcCtx) = false ∧
    Ed25519.verify rfc8032Test1Pk m'65 (flipByteAt 32 mldsa65Ed25519SigAbcCtx) = false ∧
    Ed25519.verify rfc8032Test1Pk m'44 mldsa65Ed25519SigAbcCtx = false := by
  decide +kernel

/-- RFC 10073 Section 3.3 (locator not verified) `verifyMLDSAEd25519` boundary rejections for both
`id-MLDSA44-Ed25519-SHA512` and `id-MLDSA65-Ed25519-SHA512`: non-Ed25519 algorithm (`none`),
256-byte oversized context (`none`), short PK (`1311`/`1951` → `some false`), valid PK + short
signature (`2419`/`3308` → `some false`), and valid-length composite PK + valid-length composite
signature with non-canonical ML-DSA hint bytes (`0xff` endpoints failing FIPS 204 `sigDecode`)
paired with both valid and tampered Ed25519 signatures (`some false`). -/
theorem compositeSig_verifyMLDSAEd25519_boundary_rejections :
    let pk44ValidLen := serializePublicKey (List.replicate 1312 (0x11 : Byte)) rfc8032Test1Pk
    let pk65ValidLen := serializePublicKey (List.replicate 1952 (0x22 : Byte)) rfc8032Test1Pk
    let badMldsaSig44 := List.replicate 2420 (0xff : Byte)
    let badMldsaSig65 := List.replicate 3309 (0xff : Byte)
    verifyMLDSAEd25519 .mlDSA87Ed448SHAKE256 pk65ValidLen msgABC [] [] = none ∧
    verifyMLDSAEd25519 .mlDSA65ECDSAP384SHA512 pk65ValidLen msgABC [] [] = none ∧
    verifyMLDSAEd25519 .mlDSA44Ed25519SHA512 pk44ValidLen msgABC [] (List.replicate 256 0) =
      none ∧
    verifyMLDSAEd25519 .mlDSA44Ed25519SHA512 (List.replicate 1311 0) msgABC
      (serializeSignatureValue badMldsaSig44 mldsa65Ed25519SigAbcCtx) ctxEd65 = some false ∧
    verifyMLDSAEd25519 .mlDSA65Ed25519SHA512 (List.replicate 1951 0) msgABC
      (serializeSignatureValue badMldsaSig65 mldsa65Ed25519SigAbcCtx) ctxEd65 = some false ∧
    verifyMLDSAEd25519 .mlDSA44Ed25519SHA512 pk44ValidLen msgABC
      (List.replicate 2419 0) ctxEd65 = some false ∧
    verifyMLDSAEd25519 .mlDSA65Ed25519SHA512 pk65ValidLen msgABC
      (List.replicate 3308 0) ctxEd65 = some false ∧
    verifyMLDSAEd25519 .mlDSA44Ed25519SHA512 pk44ValidLen msgABC
      (serializeSignatureValue badMldsaSig44 mldsa65Ed25519SigAbcCtx) ctxEd65 = some false ∧
    verifyMLDSAEd25519 .mlDSA65Ed25519SHA512 pk65ValidLen msgABC
      (serializeSignatureValue badMldsaSig65 mldsa65Ed25519SigAbcCtx) ctxEd65 = some false ∧
    verifyMLDSAEd25519 .mlDSA65Ed25519SHA512 pk65ValidLen msgABC
      (serializeSignatureValue badMldsaSig65 (flipByteAt 0 mldsa65Ed25519SigAbcCtx)) ctxEd65 =
      some false := by
  decide +kernel

end CslibFrontierTests.Crypto.Vectors.CompositeSigVectors
