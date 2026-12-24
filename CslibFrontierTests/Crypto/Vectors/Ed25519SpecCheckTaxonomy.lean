/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.EdDSABUFF.Taxonomy

/-!
# RFC 8032 & Chalkias–Garillot–Nikolaenko (`ed25519-speccheck`) Ed25519 Taxonomy Test Vectors

Pure-kernel (`decide` / `decide +kernel` / `rfl`, default `maxHeartbeats`, zero `native_decide`,
zero `sorry`) conformance and policy-divergence test suite directly invoking the canonical
`Cslib.Crypto.Ed25519` and `Cslib.Crypto.Protocols.EdDSABUFF` definitions (zero local
redefinitions).

## Vector provenance

* **Official published vectors:**
  * RFC 8032 ([JosefssonLiusvaara2017], Section 7.1) Ed25519 Test Vector 2 (`msg = [0x72]`) and
    Test Vector 3 (`msg = [0xaf, 0x82]`).
  * Chalkias–Garillot–Nikolaenko (SSR 2020, *Taming the Many EdDSAs*, `ed25519-speccheck`, locator
    not verified) canonical 8-torsion subgroup encodings (`0`, `T₈`, `T₄`, `3•T₈`, `T₂`, `5•T₈`,
    `6•T₈`, `7•T₈`).
* **Spec-derived policy-divergence and encoding-rejection checks:**
  * All mixed-order points (`B + T₈`, `B + T₂`), 4-policy divergence matrix transcripts,
    non-canonical `S + ell25519` / `S + 2 * ell25519` / `S = ell25519` malleation vectors,
    non-canonical `y ≥ p25519` / negative-zero / non-square decoding rejections, and
    `rejectSmallOrderR` isolation transcripts below are spec-derived test cases independently
    cross-checked byte-for-byte in Python against RFC 8032 and `ed25519-speccheck` before pure
    kernel verification in Lean.

## Relationship to existing tests on `main`

This suite complements `CslibFrontierTests.Crypto.Curve25519Vectors` and
`CslibFrontierTests.Crypto.EdDSABUFFECVRFHMAC` with zero overlap:
* `Curve25519Vectors.lean` tests only RFC 8032 Test Vector 1 (`msg = []`) under cofactored
  `Ed25519.verify` and a single `decodePoint` negative-zero check, without touching
  `EdDSABUFF.Taxonomy`.
* `EdDSABUFFECVRFHMAC.lean` contains only two brief `EdDSABUFF.Taxonomy` examples (symbolic `simp`
  classification of `order2Point`/`order4Point`/`order8Point`/`basePoint` and one instantiation of
  `cofactored_accepts_cofactorless_rejects_of_torsion_R` on `sk = 0^32`) alongside ZMod-23 BUFF,
  ECVRF, and HMAC tests.
* This suite adds concrete byte encodings and `isSmallOrderPoint`/`isPrimeOrderPoint` checks for
  all 8 torsion points plus mixed-order `B + T₈` and `B + T₂`, RFC 8032 Test Vectors 2 and 3
  across all four named policies, the full 4-policy divergence matrix (`rfc8032CofactoredPolicy`,
  `rfc8032CofactorlessPolicy`, `strictSubgroupPolicy`, `nonCanonicalSPolicy`), parity-dependent
  mixed-order `A` divergence, non-canonical `S` malleability, non-canonical/invalid point
  rejections in both `A` and `R` positions, and `rejectSmallOrderR` policy separation.
-/

-- This test module verifies concrete vectors and exports no library declarations.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.Vectors.Ed25519SpecCheckTaxonomy

open Cslib.Crypto Cslib.Crypto.Curve25519 Cslib.Crypto.Ed25519 Cslib.Crypto.Protocols.EdDSABUFF

/-! ### Compact 32-byte big-endian hex literal helper and 4-policy matrix evaluator -/

private def b32 (n : ℕ) : List Byte :=
  (List.range 32).map fun i => ⟨(n >>> (8 * (31 - i))) % 256, Nat.mod_lt _ (by decide)⟩

private def policyMatrix4 (pk msg sig : List Byte) : Bool × Bool × Bool × Bool :=
  (verifyWithPolicy rfc8032CofactoredPolicy pk msg sig,
   verifyCofactorless pk msg sig,
   verifyStrict pk msg sig,
   verifyNonCanonicalS pk msg sig)

private def classifyDecoded (bs : List Byte) : Option (Bool × Bool) :=
  (decodePoint bs).map fun P => (isSmallOrderPoint P, isPrimeOrderPoint P)

/-! ### Canonical 8-torsion, prime-order, mixed-order, and RFC 8032 TV2/TV3 byte fixtures -/

private def encZero := b32 0x0100000000000000000000000000000000000000000000000000000000000000
private def encT8_1 := b32 0xc7176a703d4dd84fba3c0b760d10670f2a2053fa2c39ccc64ec7fd7792ac03fa
private def encT8_2 := b32 0x0000000000000000000000000000000000000000000000000000000000000000
private def encT8_3 := b32 0x26e8958fc2b227b045c3f489f2ef98f0d5dfac05d3c63339b13802886d53fc85
private def encT8_4 := b32 0xecffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f
private def encT8_5 := b32 0x26e8958fc2b227b045c3f489f2ef98f0d5dfac05d3c63339b13802886d53fc05
private def encT8_6 := b32 0x0000000000000000000000000000000000000000000000000000000000000080
private def encT8_7 := b32 0xc7176a703d4dd84fba3c0b760d10670f2a2053fa2c39ccc64ec7fd7792ac037a
private def encBase := b32 0x5866666666666666666666666666666666666666666666666666666666666666
private def enc2Base := b32 0xc9a3f86aae465f0e56513864510f3997561fa2c9e85ea21dc2292309f3cd6022
private def encBPlusT8 := b32 0x13661d745ad63221ca5da0456fa618713511dc60668aa464e55b09a20ff7fc1d
private def encBPlusT2 := b32 0x9599999999999999999999999999999999999999999999999999999999999999

-- Official RFC 8032 Section 7.1 Test Vector 2 (`msg = [0x72]`)
private def rfc8032Tv2Sk := b32 0x4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb
private def rfc8032Tv2Pk := b32 0x3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c
private def rfc8032Tv2R := b32 0x92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da
private def rfc8032Tv2S := b32 0x085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00
private def rfc8032Tv2Sig : List Byte := rfc8032Tv2R ++ rfc8032Tv2S

-- Official RFC 8032 Section 7.1 Test Vector 3 (`msg = [0xaf, 0x82]`)
private def rfc8032Tv3Sk := b32 0xc5aa8df43f9f837bedb7442f31dcb7b166d38535076f094b85ce3a2e0b4458f7
private def rfc8032Tv3Pk := b32 0xfc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025
private def rfc8032Tv3R := b32 0x6291d657deec24024827e69c3abe01a30ce548a284743a445e3680d7db5ac3ac
private def rfc8032Tv3S := b32 0x18ff9b538d16f290ae67f760984dc6594a7c15e9716ed28dc027beceea1ec40a
private def rfc8032Tv3Sig : List Byte := rfc8032Tv3R ++ rfc8032Tv3S

-- Spec-derived divergence fixtures
private def scalarZero := b32 0x0000000000000000000000000000000000000000000000000000000000000000
private def scalarEll := b32 0xedd3f55c1a631258d69cf7a2def9de1400000000000000000000000000000010
private def rfc8032Tv2SPlusL :=
  b32 0xf52db7415978abc61b2c2eb6aeebfca0387b2eaeb4302aeeb00d291612bb0c10
private def rfc8032Tv2SPlus2L :=
  b32 0xe201ad9e73dbbd1ef2c825598de5dbb5387b2eaeb4302aeeb00d291612bb0c20
private def encMixedR := b32 0xdae9fb2fe79a041206099d2dacee3975e6830d790d97c8db78c5eb80129525ca
private def scalarMixedR := b32 0x725fe67f3ae604e8a9248956a63c9d418db3f4f46a29f4e82c92a2d1d9aba308
private def scalarMixedAOdd :=
  b32 0x871f39fc478a878afe91321d20bf32fb4a79bf7bed604fa02ca961a71bfba40a
private def scalarMixedAEven :=
  b32 0x541bf1a4990b1ff9cc19b56aa69cb65285d59b9d6d7bfc38f681565ecc2a5601
private def scalarZeroR := b32 0xb3788d29368dde694584e421c96258e396260bba5cba13dd6f8d59f35fb56007

-- Invalid / non-canonical 32-byte point encodings (`ed25519-speccheck`)
private def encInvalidYEqP := b32 0xedffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f
private def encInvalidYMax := b32 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f
private def encInvalidNegZero1 :=
  b32 0x0100000000000000000000000000000000000000000000000000000000000080
private def encInvalidNegZeroM1 :=
  b32 0xecffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
private def encInvalidNonSquare :=
  b32 0x0200000000000000000000000000000000000000000000000000000000000000

private def extT8 : ExtPoint :=
  ⟨order8PointXNat, order8PointYNat, 1, fpMul order8PointXNat order8PointYNat⟩

private theorem extT8_represents : extT8.Represents order8Point := by
  have hx : (order8PointXNat : Fp25519).val = order8PointXNat := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by decide : order8PointXNat < p25519)]
  have hy : (order8PointYNat : Fp25519).val = order8PointYNat := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by decide : order8PointYNat < p25519)]
  simpa [extT8, extOfAffine, order8Point, hx, hy] using extOfAffine_represents order8Point

private def extT2 : ExtPoint := ⟨0, p25519 - 1, 1, fpMul 0 (p25519 - 1)⟩

private theorem extT2_represents : extT2.Represents Ed25519.order2Point := by
  have hy : (-1 : Fp25519).val = p25519 - 1 := by decide
  simpa [extT2, extOfAffine, Ed25519.order2Point, hy] using
    extOfAffine_represents Ed25519.order2Point

private def evalPolicyMatrix4 (pk msg sig : List Byte) : Bool × Bool × Bool × Bool :=
  if pk.length != 32 || sig.length != 64 then (false, false, false, false)
  else
    match decodePoint pk, decodePoint (sig.take 32) with
    | some A, some R =>
      let S := bytesToNatLE (sig.drop 32)
      let canon := !decide (ell25519 ≤ S)
      let k := bytesToNatLE (SHA2.sha512Bytes (sig.take 32 ++ pk ++ msg)) % ell25519
      let SB := extScalarMulBits 253 (S % ell25519) extBasePoint
      let kA := extScalarMulBits 253 k (extOfAffine A)
      let eqCof := extEq (extMul8 SB) (extAdd (extMul8 (extOfAffine R)) (extMul8 kA))
      let eqCfl := extEq SB (extAdd (extOfAffine R) kA)
      let strictOk := canon && eqCfl && !isSmallOrderPoint A && isPrimeOrderPoint A &&
        isPrimeOrderPoint R
      (canon && eqCof, canon && eqCfl, strictOk, eqCof)
    | _, _ => (false, false, false, false)

private theorem policyMatrix4_eq_eval (pk msg sig : List Byte) :
    policyMatrix4 pk msg sig = evalPolicyMatrix4 pk msg sig := by
  unfold policyMatrix4 evalPolicyMatrix4 verifyCofactorless verifyStrict verifyNonCanonicalS
    verifyWithPolicy rfc8032CofactoredPolicy rfc8032CofactorlessPolicy strictSubgroupPolicy
    nonCanonicalSPolicy
  cases (pk.length != 32 || sig.length != 64)
  · dsimp only [Bool.false_eq_true, ↓reduceIte]
    cases decodePoint pk with
    | none => rfl
    | some A =>
      cases decodePoint (sig.take 32) with
      | none => rfl
      | some R =>
        dsimp only [Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
        generalize decide (ell25519 ≤ bytesToNatLE (sig.drop 32)) = hS
        generalize isSmallOrderPoint A = sA
        generalize isPrimeOrderPoint A = pA
        generalize isPrimeOrderPoint R = pR
        generalize extEq (extMul8 _) _ = eqCof
        generalize extEq (extScalarMulBits _ _ _) _ = eqCfl
        cases hS <;> cases sA <;> cases pA <;> cases pR <;> cases eqCof <;> cases eqCfl <;> rfl
  · rfl

/-! ### 1. Exact 8-torsion, prime-order, and mixed-order encodings and subgroup classification -/

/-- Exact 32-byte RFC 8032 / `ed25519-speccheck` encodings of all 8 elements of the 8-torsion
subgroup (`k • order8Point` for `k = 0..7`), confirming `isSmallOrderPoint = true` on all 8 while
`isPrimeOrderPoint = true` holds solely on `0` and `false` on all 7 nonzero torsion points. -/
theorem ed25519_eight_torsion_encodings_and_classification :
    encodePoint (0 : Ed25519Point) = encZero ∧
    encodePoint order8Point = encT8_1 ∧
    encodePoint order4Point = encT8_2 ∧
    encodePoint (3 • order8Point) = encT8_3 ∧
    encodePoint Ed25519.order2Point = encT8_4 ∧
    encodePoint (5 • order8Point) = encT8_5 ∧
    encodePoint (6 • order8Point) = encT8_6 ∧
    encodePoint (7 • order8Point) = encT8_7 ∧
    classifyDecoded encZero = some (true, true) ∧
    classifyDecoded encT8_1 = some (true, false) ∧
    classifyDecoded encT8_2 = some (true, false) ∧
    classifyDecoded encT8_3 = some (true, false) ∧
    classifyDecoded encT8_4 = some (true, false) ∧
    classifyDecoded encT8_5 = some (true, false) ∧
    classifyDecoded encT8_6 = some (true, false) ∧
    classifyDecoded encT8_7 = some (true, false) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, by decide +kernel,
    ?_, ?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · rw [← encodeExtPoint_eq_encodePoint (extScalarMulBits_represents (bits := 3) (by decide)
      extT8_represents)]
    decide +kernel
  · rw [← encodeExtPoint_eq_encodePoint (extScalarMulBits_represents (bits := 3) (by decide)
      extT8_represents)]
    decide +kernel
  · rw [← encodeExtPoint_eq_encodePoint (extScalarMulBits_represents (bits := 3) (by decide)
      extT8_represents)]
    decide +kernel
  · rw [← encodeExtPoint_eq_encodePoint (extScalarMulBits_represents (bits := 3) (by decide)
      extT8_represents)]
    decide +kernel

/-- Exact 32-byte encodings and `isSmallOrderPoint` / `isPrimeOrderPoint` classification of
prime-order `basePoint` and `2 • basePoint` contrasted against mixed-order points
`basePoint + order8Point` and `basePoint + order2Point` (neither small-order nor prime-order). -/
theorem ed25519_prime_and_mixed_order_point_classification :
    encodePoint Ed25519.basePoint = encBase ∧
    encodePoint (2 • Ed25519.basePoint) = enc2Base ∧
    encodePoint (Ed25519.basePoint + order8Point) = encBPlusT8 ∧
    encodePoint (Ed25519.basePoint + Ed25519.order2Point) = encBPlusT2 ∧
    classifyDecoded encBase = some (false, true) ∧
    classifyDecoded enc2Base = some (false, true) ∧
    classifyDecoded encBPlusT8 = some (false, false) ∧
    classifyDecoded encBPlusT2 = some (false, false) := by
  refine ⟨by decide +kernel, ?_, ?_, ?_, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩
  · rw [← encodeExtPoint_eq_encodePoint (extScalarMulBits_represents (bits := 2) (by decide)
      extBasePoint_represents)]
    decide +kernel
  · rw [← encodeExtPoint_eq_encodePoint
      (extAdd_represents extBasePoint_represents extT8_represents)]
    decide +kernel
  · rw [← encodeExtPoint_eq_encodePoint
      (extAdd_represents extBasePoint_represents extT2_represents)]
    decide +kernel

/-! ### 2. Official RFC 8032 Test Vectors 2 & 3 across all four verification policies -/

/-- Official RFC 8032 Section 7.1 Test Vectors 2 (`msg = [0x72]`) and 3 (`msg = [0xaf, 0x82]`):
exact `Ed25519.keygen` and `Ed25519.sign` byte outputs pass `Ed25519.verify` and all four named
verification policies `(true, true, true, true)`, while 1-bit message tampering fails all four
`(false, false, false, false)`. -/
theorem rfc8032_vectors_2_and_3_all_four_policies :
    Ed25519.keygen rfc8032Tv2Sk = rfc8032Tv2Pk ∧
    Ed25519.sign rfc8032Tv2Sk [0x72] = rfc8032Tv2Sig ∧
    Ed25519.verify rfc8032Tv2Pk [0x72] rfc8032Tv2Sig = true ∧
    policyMatrix4 rfc8032Tv2Pk [0x72] rfc8032Tv2Sig = (true, true, true, true) ∧
    policyMatrix4 rfc8032Tv2Pk [0x73] rfc8032Tv2Sig = (false, false, false, false) ∧
    Ed25519.keygen rfc8032Tv3Sk = rfc8032Tv3Pk ∧
    Ed25519.sign rfc8032Tv3Sk [0xaf, 0x82] = rfc8032Tv3Sig ∧
    Ed25519.verify rfc8032Tv3Pk [0xaf, 0x82] rfc8032Tv3Sig = true ∧
    policyMatrix4 rfc8032Tv3Pk [0xaf, 0x82] rfc8032Tv3Sig = (true, true, true, true) ∧
    policyMatrix4 rfc8032Tv3Pk [0xaf, 0x83] rfc8032Tv3Sig = (false, false, false, false) := by
  have hkg2 : Ed25519.keygen rfc8032Tv2Sk = rfc8032Tv2Pk := by decide +kernel
  have hsg2 : Ed25519.sign rfc8032Tv2Sk [0x72] = rfc8032Tv2Sig := by decide +kernel
  have hkg3 : Ed25519.keygen rfc8032Tv3Sk = rfc8032Tv3Pk := by decide +kernel
  have hsg3 : Ed25519.sign rfc8032Tv3Sk [0xaf, 0x82] = rfc8032Tv3Sig := by decide +kernel
  have hm2 : policyMatrix4 rfc8032Tv2Pk [0x72] rfc8032Tv2Sig = (true, true, true, true) := by
    rw [policyMatrix4_eq_eval]; decide +kernel
  have hm2t : policyMatrix4 rfc8032Tv2Pk [0x73] rfc8032Tv2Sig = (false, false, false, false) := by
    rw [policyMatrix4_eq_eval]; decide +kernel
  have hm3 : policyMatrix4 rfc8032Tv3Pk [0xaf, 0x82] rfc8032Tv3Sig = (true, true, true, true) := by
    rw [policyMatrix4_eq_eval]; decide +kernel
  have hm3t :
      policyMatrix4 rfc8032Tv3Pk [0xaf, 0x83] rfc8032Tv3Sig = (false, false, false, false) := by
    rw [policyMatrix4_eq_eval]; decide +kernel
  refine ⟨hkg2, hsg2, ?_, hm2, hm2t, hkg3, hsg3, ?_, hm3, hm3t⟩
  · rw [← verifyWithPolicy_rfc8032Cofactored_eq_verify]
    simpa only [policyMatrix4] using congrArg Prod.fst hm2
  · rw [← verifyWithPolicy_rfc8032Cofactored_eq_verify]
    simpa only [policyMatrix4] using congrArg Prod.fst hm3

/-! ### 3. Chalkias–Garillot–Nikolaenko (`ed25519-speccheck`) 4-policy divergence matrix -/

/-- Small-order `(A, R, S = 0)` policy-divergence matrix and concrete MBS and malicious-key
(both-keys-adversarial) CEO/DEO-style cross-key collision witnesses (standard honest-`pk₁` CEO/DEO
where `pk₁` comes from `Ed25519.keygen` is not broken by small-order keys; see
`speccheck_small_order_outside_keygen_and_honest_sig_rejection`):
* Identity `A = 0, R = 0, S = 0` yields `(true, true, false, true)`, separating `rejectSmallOrderA`
  from `requireSubgroupA` (since `0 ∈ ed25519Subgroup`).
* Unmatched small-order `A = T₈, R = T₂, S = 0` (`k % 8 = 2`) yields `(true, false, false, true)`.
* Matched small-order `A = T₈, R = T₄, S = 0` (`msg = [0x03]`, `k % 8 = 6`, `R + k•A = 0`) yields
  `(true, true, false, true)`, proving cofactorless alone still accepts small-order keys.
* Distinct messages `[0x01]`/`[0x02]` and distinct maliciously chosen small-order keys `T₈`/`T₄`
  verify the identical signature `encT8_4 ++ scalarZero` under cofactored `Ed25519.verify` while
  `verifyStrict` rejects all. -/
theorem speccheck_small_order_divergence_and_buff_matrix :
    let sigZero := encZero ++ scalarZero
    let sigT2 := encT8_4 ++ scalarZero
    let sigT4 := encT8_2 ++ scalarZero
    let msgSpec : List Byte := [0x73, 0x70, 0x65, 0x63, 0x63, 0x68, 0x65, 0x63, 0x6b]
    let subOnlyPol : VerifyPolicy := { strictSubgroupPolicy with rejectSmallOrderA := false }
    policyMatrix4 encZero [0x6d, 0x73, 0x67] sigZero = (true, true, false, true) ∧
    verifyWithPolicy subOnlyPol encZero [0x6d, 0x73, 0x67] sigZero = true ∧
    policyMatrix4 encT8_1 msgSpec sigT2 = (true, false, false, true) ∧
    policyMatrix4 encT8_1 [0x03] sigT4 = (true, true, false, true) ∧
    policyMatrix4 encT8_1 [0x01] sigT2 = (true, false, false, true) ∧
    policyMatrix4 encT8_1 [0x02] sigT2 = (true, false, false, true) ∧
    policyMatrix4 encT8_2 [0x01] sigT2 = (true, false, false, true) := by
  simp only [policyMatrix4_eq_eval]
  decide +kernel

/-- Separation between malicious-key small-order collisions and standard honest-`pk₁` CEO/DEO:
* `smallOrder_key_breaks_mbs_and_maliciousKey_eo` witnesses a cross-key/cross-message collision on
  `(encodePoint 0, encodePoint order2Point)`.
* `encZero`, `encT8_1` (`order8Point`), `encT8_2` (`order4Point`), and `encT8_4` (`order2Point`)
  all lie strictly outside `Ed25519.keygen`'s image (`keygen_ne_encodePoint_of_smallOrder`).
* Honest RFC 8032 TV2 signature `rfc8032Tv2Sig` (`Ed25519.sign rfc8032Tv2Sk [0x72]`) is rejected
  `(false, false, false, false)` under `encZero`, `encT8_1`, `encT8_2`, and `encT8_4`. -/
theorem speccheck_small_order_outside_keygen_and_honest_sig_rejection :
    (encodePoint (0 : Ed25519Point) ≠ encodePoint Ed25519.order2Point ∧
      Ed25519.verify (encodePoint (0 : Ed25519Point)) [0x01]
        (encodePoint (0 : Ed25519Point) ++ natToBytesLE 32 0) = true ∧
      Ed25519.verify (encodePoint Ed25519.order2Point) [0x02]
        (encodePoint (0 : Ed25519Point) ++ natToBytesLE 32 0) = true) ∧
    (∀ sk : List Byte,
      Ed25519.keygen sk ≠ encZero ∧
      Ed25519.keygen sk ≠ encT8_1 ∧
      Ed25519.keygen sk ≠ encT8_2 ∧
      Ed25519.keygen sk ≠ encT8_4) ∧
    policyMatrix4 encZero [0x72] rfc8032Tv2Sig = (false, false, false, false) ∧
    policyMatrix4 encT8_1 [0x72] rfc8032Tv2Sig = (false, false, false, false) ∧
    policyMatrix4 encT8_2 [0x72] rfc8032Tv2Sig = (false, false, false, false) ∧
    policyMatrix4 encT8_4 [0x01] rfc8032Tv2Sig = (false, false, false, false) := by
  have hm := smallOrder_key_breaks_mbs_and_maliciousKey_eo [0x01] [0x02]
  have henc := ed25519_eight_torsion_encodings_and_classification
  refine ⟨⟨hm.1, hm.2.1, hm.2.2.2.2⟩, fun sk => ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨henc.1 ▸ keygen_ne_encodePoint_of_smallOrder sk (smul_zero 8),
      henc.2.1 ▸ keygen_ne_encodePoint_of_smallOrder sk eight_smul_order8Point,
      henc.2.2.1 ▸ keygen_ne_encodePoint_of_smallOrder sk eight_smul_order4Point,
      henc.2.2.2.2.1 ▸ keygen_ne_encodePoint_of_smallOrder sk eight_smul_order2Point⟩
  all_goals rw [policyMatrix4_eq_eval]; decide +kernel

/-- Mixed-order commitment `R' = 5 • B + order8Point` with honest prime-order RFC 8032 TV2 public
key `rfc8032Tv2Pk` and canonical `S = (5 + k * s2) % ell25519`: cofactored and non-canonical-`S`
policies accept while cofactorless and strict policies reject `(true, false, false, true)`. -/
theorem speccheck_mixed_order_R_consensus_split :
    let sigMixedR := encMixedR ++ scalarMixedR
    encodePoint (5 • Ed25519.basePoint + order8Point) = encMixedR ∧
    torsionPerturbedSig rfc8032Tv2Sk [0x72] 5 order8Point = sigMixedR ∧
    classifyDecoded encMixedR = some (false, false) ∧
    policyMatrix4 rfc8032Tv2Pk [0x72] sigMixedR = (true, false, false, true) := by
  have henc : encodePoint (5 • Ed25519.basePoint + order8Point) = encMixedR := by
    rw [← encodeExtPoint_eq_encodePoint (extAdd_represents
      (extScalarMulBits_represents (bits := 3) (by decide) extBasePoint_represents)
      extT8_represents)]
    decide +kernel
  refine ⟨henc, ?_, by decide +kernel, ?_⟩
  · rw [torsionPerturbedSig]
    dsimp only
    rw [henc]
    decide +kernel
  · rw [policyMatrix4_eq_eval]
    decide +kernel

/-- Mixed-order public key `A' = B + order2Point` with prime-order `R = 2 • B` across both
challenge parities:
* Odd challenge (`msg = [0x02]`, `k % 2 = 1`): `(true, false, false, true)` — cofactorless rejects.
* Even challenge (`msg = [0x00]`, `k % 2 = 0`): `(true, true, false, true)` — BOTH cofactored and
  cofactorless (even with `rejectSmallOrderA := true`!) accept mixed-order `A'`, isolating
  `requireSubgroupA := true` in `strictSubgroupPolicy` as the sole rejecting check. -/
theorem speccheck_mixed_order_A_parity_split :
    let sigOdd := enc2Base ++ scalarMixedAOdd
    let sigEven := enc2Base ++ scalarMixedAEven
    let cflNoSmallA : VerifyPolicy := { rfc8032CofactorlessPolicy with rejectSmallOrderA := true }
    policyMatrix4 encBPlusT2 [0x02] sigOdd = (true, false, false, true) ∧
    policyMatrix4 encBPlusT2 [0x00] sigEven = (true, true, false, true) ∧
    verifyWithPolicy cflNoSmallA encBPlusT2 [0x00] sigEven = true := by
  simp only [policyMatrix4_eq_eval]
  decide +kernel

/-- Non-canonical scalar `S ≥ ell25519` malleability matrix: malleating RFC 8032 TV2's canonical
signature to `S + ell25519` or `S + 2 * ell25519` (both `< 2 ^ 256`), as well as the exact
boundary `S = ell25519` on `(0, 0)`, produces `(false, false, false, true)` — rejected by all three
canonical policies and accepted solely by `nonCanonicalSPolicy` / `verifyNonCanonicalS`. -/
theorem speccheck_noncanonical_S_malleability_matrix :
    let sigPlusL := rfc8032Tv2R ++ rfc8032Tv2SPlusL
    let sigPlus2L := rfc8032Tv2R ++ rfc8032Tv2SPlus2L
    let sigEll := encZero ++ scalarEll
    sigPlusL ≠ rfc8032Tv2Sig ∧
    sigPlus2L ≠ rfc8032Tv2Sig ∧
    bytesToNatLE rfc8032Tv2SPlusL = bytesToNatLE rfc8032Tv2S + ell25519 ∧
    bytesToNatLE rfc8032Tv2SPlus2L = bytesToNatLE rfc8032Tv2S + 2 * ell25519 ∧
    bytesToNatLE scalarEll = ell25519 ∧
    policyMatrix4 rfc8032Tv2Pk [0x72] sigPlusL = (false, false, false, true) ∧
    policyMatrix4 rfc8032Tv2Pk [0x72] sigPlus2L = (false, false, false, true) ∧
    policyMatrix4 encZero [] sigEll = (false, false, false, true) := by
  simp only [policyMatrix4_eq_eval]
  decide +kernel

/-- Invalid and non-canonical 32-byte point encodings (`y = p25519`, `y = 2 ^ 255 - 1`, negative
zero `(x = 0, sign = 1)` at `y = 1` and `y = p25519 - 1`, non-square `y = 2`, and wrong byte
lengths) are rejected by `decodePoint = none` and all four policies `(false, false, false, false)`
in both `A` and `R` positions; additionally `A = B, R = 0, S = k` passes all four canonical
policies `(true, true, true, true)` while separating `{ strictSubgroupPolicy with rejectSmallOrderR
:= true } = false`. -/
theorem speccheck_invalid_encodings_and_rejectSmallOrderR :
    let rejSmallRPol : VerifyPolicy := { strictSubgroupPolicy with rejectSmallOrderR := true }
    let sigZeroR := encZero ++ scalarZeroR
    decodePoint encInvalidYEqP = none ∧
    decodePoint encInvalidYMax = none ∧
    decodePoint encInvalidNegZero1 = none ∧
    decodePoint encInvalidNegZeroM1 = none ∧
    decodePoint encInvalidNonSquare = none ∧
    policyMatrix4 encInvalidYEqP [] rfc8032Tv2Sig = (false, false, false, false) ∧
    policyMatrix4 rfc8032Tv2Pk [] (encInvalidYEqP ++ rfc8032Tv2S) = (false, false, false, false) ∧
    policyMatrix4 encInvalidYMax [] rfc8032Tv2Sig = (false, false, false, false) ∧
    policyMatrix4 encInvalidNegZero1 [] rfc8032Tv2Sig = (false, false, false, false) ∧
    policyMatrix4 rfc8032Tv2Pk [] (encInvalidNegZeroM1 ++ rfc8032Tv2S) =
      (false, false, false, false) ∧
    policyMatrix4 encInvalidNonSquare [] rfc8032Tv2Sig = (false, false, false, false) ∧
    policyMatrix4 (rfc8032Tv2Pk.take 31) [0x72] rfc8032Tv2Sig = (false, false, false, false) ∧
    policyMatrix4 rfc8032Tv2Pk [0x72] (rfc8032Tv2Sig.take 63) = (false, false, false, false) ∧
    policyMatrix4 encBase [0x42] sigZeroR = (true, true, true, true) ∧
    verifyWithPolicy rejSmallRPol encBase [0x42] sigZeroR = false := by
  simp only [policyMatrix4_eq_eval]
  decide +kernel

end CslibFrontierTests.Crypto.Vectors.Ed25519SpecCheckTaxonomy
