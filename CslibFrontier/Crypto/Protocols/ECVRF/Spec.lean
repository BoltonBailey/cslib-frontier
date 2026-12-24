/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.Curves.Ed25519
public import CslibFrontier.Crypto.Protocols.EdDSABUFF.Taxonomy
import Mathlib.Tactic.Ring

/-!
# RFC 9381 `ECVRF-EDWARDS25519-SHA512-TAI` Specification and Counterexample

This module formalizes the RFC 9381 ciphersuite `ECVRF-EDWARDS25519-SHA512-TAI` (Section 5.5) over
`CslibFrontier.Crypto.Primitives.Curves.Ed25519`, together with:

1. **Exact L1 specification**: Try-And-Increment `encodeToCurveTAI` with explicit cofactor clearing
   `[8] • P`, RFC 8032-style deterministic nonce generation `ecvrfNonceGeneration`, 16-byte
   challenge generation `ecvrfChallengeGeneration`, 80-byte proof generation `ecvrfProve`, proof
   decoding `ecvrfDecodeProof`, cofactor-cleared `ecvrfProofToHash` (`[8] • Gamma`), and
   `ecvrfVerify`.
2. **Honest completeness**: `ecvrfVerify_ecvrfProve` proves that whenever `encodeToCurveTAI` finds
   a curve point, `ecvrfVerify` accepts the proof produced by `ecvrfProve` and returns
   `ecvrfProofToHash`.
3. **Defensive Counterexample (Missing Cofactor Clearing in `proof_to_hash` Breaks Uniqueness)**:
   `ecvrfVerify_torsionProof_of_even_challenge` proves that adding `Ed25519.order2Point` to `Gamma`
   with any nonce yielding an even 16-byte challenge `c₂` produces a second valid proof `pi₂`
   accepted by `ecvrfVerify`. With RFC 9381's `[8] • Gamma` clearing, both proofs map to the exact
   same output (`ecvrfVerify_torsionProof_of_even_challenge`). When `[8] • ·` is omitted
   (`ecvrfProofToHashUncofactored` / `ecvrfVerifyUncofactored`),
   `ecvrf_uncofactored_breaks_uniqueness` exhibits a concrete kernel-checked witness
   (`sk = 0³²`, `alpha = []`, `k₂ = 3`) with two verifying proofs producing distinct 64-byte VRF
   outputs for the same `(pk, alpha)`.

## Main definitions

* `Cslib.Crypto.Protocols.ECVRF.suiteString`: suite identifier `[0x03]` for
  `ECVRF-EDWARDS25519-SHA512-TAI`.
* `Cslib.Crypto.Protocols.ECVRF.encodeToCurveTAI`,
  `Cslib.Crypto.Protocols.ECVRF.encodeToCurveTAIPoint`,
  `Cslib.Crypto.Protocols.ECVRF.encodeToCurveTAILoopWith`: RFC 9381 Section 5.4.1.1
  Try-And-Increment with `[8] • P` cofactor clearing and small-order identity skip.
* `Cslib.Crypto.Protocols.ECVRF.ecvrfNonceGeneration`,
  `Cslib.Crypto.Protocols.ECVRF.ecvrfChallengeGeneration`,
  `Cslib.Crypto.Protocols.ECVRF.ecvrfProveWithNonce`,
  `Cslib.Crypto.Protocols.ECVRF.ecvrfProve`: RFC 9381 Sections 5.1, 5.4.2.2, and 5.4.3.
* `Cslib.Crypto.Protocols.ECVRF.ecvrfDecodeProof`,
  `Cslib.Crypto.Protocols.ECVRF.ecvrfProofToHash`,
  `Cslib.Crypto.Protocols.ECVRF.ecvrfProofToHashUncofactored`,
  `Cslib.Crypto.Protocols.ECVRF.ecvrfVerify`,
  `Cslib.Crypto.Protocols.ECVRF.ecvrfVerifyUncofactored`: RFC 9381 Sections 5.2, 5.3, and 5.4.4,
  plus the unguarded variant omitting `[8] • Gamma`.
* `Cslib.Crypto.Protocols.ECVRF.ecvrfTorsionProof`: explicit order-2 torsion-perturbed proof
  constructor for the missing-cofactor-clearing counterexample.

## Main results

* `Cslib.Crypto.Protocols.ECVRF.mem_ed25519Subgroup_of_encodeToCurveTAIPoint_eq_some`: every point
  returned by `encodeToCurveTAIPoint` lies in `ed25519Subgroup` and is nonzero.
* `Cslib.Crypto.Protocols.ECVRF.ecvrfVerify_ecvrfProve`: honest completeness of RFC 9381 ECVRF.
* `Cslib.Crypto.Protocols.ECVRF.ecvrfVerify_torsionProof_of_even_challenge`: general torsion-proof
  verification theorem and cofactor-cleared agreement.
* `Cslib.Crypto.Protocols.ECVRF.ecvrf_uncofactored_breaks_uniqueness`: concrete kernel-checked
  defensive counterexample showing omitting `[8] • Gamma` breaks VRF uniqueness.

## References

* S. Goldberg, L. Reyzin, D. Papadopoulos, and J. Včelák, *Verifiable Random Functions (VRFs)*,
  RFC 9381, February 2023 (locator not verified).
* [S. Josefsson and I. Liusvaara, *Edwards-Curve Digital Signature Algorithm (EdDSA)*, RFC 8032,
  January 2017][JosefssonLiusvaara2017], Section 5.1.
-/

public section

namespace Cslib.Crypto.Protocols.ECVRF

open Cslib.Crypto Cslib.Crypto.Ed25519 Cslib.Crypto.Protocols.EdDSABUFF
open Cslib.Crypto.Curve25519 hiding basePoint

/-! ### 1. Extended-coordinate negation, subtraction, and canonical encoding -/

/-- Extended-coordinate negation `-(X, Y, Z, T) = (-X, Y, Z, -T)` on `edwards25519`. -/
@[expose] def extNeg (E : ExtPoint) : ExtPoint :=
  ⟨fpSub 0 E.X, E.Y, E.Z, fpSub 0 E.T⟩

/-- Extended-coordinate subtraction `E₁ - E₂ = E₁ + (-E₂)`. -/
@[expose] def extSub (E₁ E₂ : ExtPoint) : ExtPoint :=
  extAdd E₁ (extNeg E₂)

/-- `extNeg` represents point negation `-P`. -/
theorem extNeg_represents {E : ExtPoint} {P : Ed25519Point} (h : E.Represents P) :
    (extNeg E).Represents (-P) := by
  rcases h with ⟨hZ, hX, hY, hT⟩
  simp only [ExtPoint.Represents, extNeg, natCast_fpSub, Nat.cast_zero, zero_sub, neg_x, neg_y,
    hX, hY, hT]
  exact ⟨hZ, by ring, trivial, by ring⟩

/-- `extSub` represents point subtraction `P - Q`. -/
theorem extSub_represents {E₁ E₂ : ExtPoint} {P Q : Ed25519Point}
    (h₁ : E₁.Represents P) (h₂ : E₂.Represents Q) :
    (extSub E₁ E₂).Represents (P - Q) := by
  simpa only [extSub, sub_eq_add_neg] using extAdd_represents h₁ (extNeg_represents h₂)

/-! ### 2. RFC 9381 `ECVRF-EDWARDS25519-SHA512-TAI` Constants and Algorithms -/

/-- RFC 9381 Section 5.5 suite string `[0x03]` for `ECVRF-EDWARDS25519-SHA512-TAI`. -/
@[expose] def suiteString : List Byte := [0x03]

/-- Domain separation byte `0x01` for `ECVRF_encode_to_curve`. -/
@[expose] def encodeToCurveDomainSep : Byte := 0x01

/-- Domain separation byte `0x02` for `ECVRF_challenge_generation`. -/
@[expose] def challengeDomainSep : Byte := 0x02

/-- Domain separation byte `0x03` for `ECVRF_proof_to_hash`. -/
@[expose] def proofToHashDomainSep : Byte := 0x03

/-- Trailing domain separator byte `0x00` used across RFC 9381 Section 5.4. -/
@[expose] def domainSepBack : Byte := 0x00

/-- Hash-parameterized Try-And-Increment loop returning the cofactor-cleared affine point `8 • P`:
for each counter `ctr < 256`, hashes `suiteString ++ [0x01] ++ pk ++ alpha ++ [ctr, 0x00]` with
`hashFn`, decodes the first 32 bytes, and skips both invalid encodings and small-order points
(`8 • P = 0`) per RFC 9381 Section 5.4.1.1. -/
private def encodeToCurveTAIPointLoopWith (hashFn : List Byte → List Byte)
    (pk alpha : List Byte) : ℕ → ℕ → Option Ed25519Point
  | 0, _ => none
  | fuel + 1, ctr =>
    if hctr : ctr < 256 then
      let hashStr := hashFn
        (suiteString ++ [encodeToCurveDomainSep] ++ pk ++ alpha ++ [⟨ctr, hctr⟩, domainSepBack])
      match decodePoint (hashStr.take 32) with
      | some P =>
        if 8 • P = 0 then encodeToCurveTAIPointLoopWith hashFn pk alpha fuel (ctr + 1)
        else some (8 • P)
      | none => encodeToCurveTAIPointLoopWith hashFn pk alpha fuel (ctr + 1)
    else none

/-- Hash-parameterized RFC 9381 Section 5.4.1.1 Try-And-Increment loop returning the canonical
32-byte encoding of `8 • P` via `extMul8`, skipping invalid encodings and small-order points
(`[8] • P = 0`) and returning `none` when `fuel = 0` or `ctr ≥ 256`. -/
@[expose] def encodeToCurveTAILoopWith (hashFn : List Byte → List Byte)
    (pk alpha : List Byte) : ℕ → ℕ → Option (List Byte)
  | 0, _ => none
  | fuel + 1, ctr =>
    if hctr : ctr < 256 then
      let hashStr := hashFn
        (suiteString ++ [encodeToCurveDomainSep] ++ pk ++ alpha ++ [⟨ctr, hctr⟩, domainSepBack])
      match decodePoint (hashStr.take 32) with
      | some P =>
        let H8 := extMul8 (extOfAffine P)
        if extEq H8 (extOfAffine 0) then
          encodeToCurveTAILoopWith hashFn pk alpha fuel (ctr + 1)
        else some (encodeExtPoint H8)
      | none => encodeToCurveTAILoopWith hashFn pk alpha fuel (ctr + 1)
    else none

/-- RFC 9381 Section 5.4.1.1 Try-And-Increment loop returning the canonical 32-byte encoding of
`8 • P` via `extMul8` under `SHA2.sha512Bytes`. -/
@[expose] def encodeToCurveTAILoop (pk alpha : List Byte) : ℕ → ℕ → Option (List Byte) :=
  encodeToCurveTAILoopWith SHA2.sha512Bytes pk alpha

/-- RFC 9381 Section 5.4.1.1 `ECVRF_encode_to_curve_try_and_increment` returning the nonzero affine
cofactor-cleared point `H = [8] • P ∈ ed25519Subgroup`. -/
def encodeToCurveTAIPoint (pk alpha : List Byte) : Option Ed25519Point :=
  encodeToCurveTAIPointLoopWith SHA2.sha512Bytes pk alpha 256 0

/-- RFC 9381 Section 5.4.1.1 `ECVRF_encode_to_curve_try_and_increment` returning the canonical
32-byte encoding of the nonzero cofactor-cleared point `H = [8] • P`. -/
@[expose] def encodeToCurveTAI (pk alpha : List Byte) : Option (List Byte) :=
  encodeToCurveTAILoop pk alpha 256 0

private lemma encodeToCurveTAILoopWith_eq_map (hashFn : List Byte → List Byte)
    (pk alpha : List Byte) :
    ∀ fuel ctr,
      encodeToCurveTAILoopWith hashFn pk alpha fuel ctr =
        (encodeToCurveTAIPointLoopWith hashFn pk alpha fuel ctr).map encodePoint
  | 0, _ => rfl
  | fuel + 1, ctr => by
    simp only [encodeToCurveTAILoopWith, encodeToCurveTAIPointLoopWith]
    split_ifs with hctr
    · cases decodePoint _ with
      | none => exact encodeToCurveTAILoopWith_eq_map hashFn pk alpha fuel (ctr + 1)
      | some P =>
        have hext : extEq (extMul8 (extOfAffine P)) (extOfAffine 0) = true ↔ 8 • P = 0 :=
          extEq_iff_eq (extMul8_represents (extOfAffine_represents P)) (extOfAffine_represents 0)
        by_cases h0 : 8 • P = 0
        · simp only [hext.mpr h0, h0, ↓reduceIte]
          exact encodeToCurveTAILoopWith_eq_map hashFn pk alpha fuel (ctr + 1)
        · have hfalse : extEq (extMul8 (extOfAffine P)) (extOfAffine 0) = false :=
            Bool.eq_false_iff.mpr (mt hext.mp h0)
          simp only [hfalse, Bool.false_eq_true, h0, ↓reduceIte, Option.map_some, Option.some.injEq]
          exact encodeExtPoint_eq_encodePoint (extMul8_represents (extOfAffine_represents P))
    · rfl

/-- `encodeToCurveTAI` returns the exact `encodePoint` of `encodeToCurveTAIPoint`. -/
@[simp, scoped grind =] theorem encodeToCurveTAI_eq_map_encodePoint (pk alpha : List Byte) :
    encodeToCurveTAI pk alpha = (encodeToCurveTAIPoint pk alpha).map encodePoint :=
  encodeToCurveTAILoopWith_eq_map SHA2.sha512Bytes pk alpha 256 0

private lemma mem_ed25519Subgroup_and_ne_zero_of_taiLoop (hashFn : List Byte → List Byte)
    (pk alpha : List Byte) :
    ∀ fuel ctr {H : Ed25519Point},
      encodeToCurveTAIPointLoopWith hashFn pk alpha fuel ctr = some H →
        H ∈ ed25519Subgroup ∧ H ≠ 0
  | 0, _, _, h => by simp only [encodeToCurveTAIPointLoopWith, reduceCtorEq] at h
  | fuel + 1, ctr, H, h => by
    simp only [encodeToCurveTAIPointLoopWith] at h
    split_ifs at h with hctr
    cases hdec : decodePoint _ with
    | none =>
      rw [hdec] at h
      exact mem_ed25519Subgroup_and_ne_zero_of_taiLoop hashFn pk alpha fuel (ctr + 1) h
    | some P =>
      rw [hdec] at h
      dsimp only at h
      split_ifs at h with h0
      · exact mem_ed25519Subgroup_and_ne_zero_of_taiLoop hashFn pk alpha fuel (ctr + 1) h
      · cases h
        exact ⟨eight_smul_mem_ed25519Subgroup P, h0⟩

/-- Every point produced by `encodeToCurveTAIPoint` lies in the prime-order subgroup
`ed25519Subgroup` and is nonzero (by RFC 9381 Section 5.4.1.1 `[8] • P` cofactor clearing and
identity skip). -/
theorem mem_ed25519Subgroup_of_encodeToCurveTAIPoint_eq_some {pk alpha : List Byte}
    {H : Ed25519Point} (h : encodeToCurveTAIPoint pk alpha = some H) :
    H ∈ ed25519Subgroup ∧ H ≠ 0 :=
  mem_ed25519Subgroup_and_ne_zero_of_taiLoop SHA2.sha512Bytes pk alpha 256 0 h

/-- RFC 9381 Section 5.4.2.2 deterministic nonce generation for `ECVRF-EDWARDS25519-SHA512-TAI`. -/
@[expose] def ecvrfNonceGeneration (sk Henc : List Byte) : ℕ :=
  let hashedSK := SHA2.sha512Bytes sk
  let truncatedHashedSK := hashedSK.drop 32
  bytesToNatLE (SHA2.sha512Bytes (truncatedHashedSK ++ Henc)) % ell25519

/-- RFC 9381 Section 5.4.3 16-byte (128-bit) challenge generation `ECVRF_challenge_generation`. -/
@[expose] def ecvrfChallengeGeneration (pk Henc GammaEnc Uenc Venc : List Byte) : ℕ :=
  let hashStr := SHA2.sha512Bytes
    (suiteString ++ [challengeDomainSep] ++ pk ++ Henc ++ GammaEnc ++ Uenc ++ Venc ++
      [domainSepBack])
  bytesToNatLE (hashStr.take 16)

/-- `ecvrfChallengeGeneration` always returns a 128-bit natural number `< 2 ^ 128`. -/
theorem ecvrfChallengeGeneration_lt_two_pow_128 (pk Henc GammaEnc Uenc Venc : List Byte) :
    ecvrfChallengeGeneration pk Henc GammaEnc Uenc Venc < 2 ^ 128 := by
  have hlen : ((SHA2.sha512Bytes
      (suiteString ++ [challengeDomainSep] ++ pk ++ Henc ++ GammaEnc ++ Uenc ++ Venc ++
        [domainSepBack])).take 16).length = 16 := by
    simp [SHA2.length_sha512Bytes]
  have hlt := bytesToNatLE_lt_pow ((SHA2.sha512Bytes
    (suiteString ++ [challengeDomainSep] ++ pk ++ Henc ++ GammaEnc ++ Uenc ++ Venc ++
      [domainSepBack])).take 16)
  rw [hlen] at hlt
  exact lt_of_lt_of_eq hlt (by decide)

/-- `ecvrfChallengeGeneration` is always strictly less than `ell25519`. -/
theorem ecvrfChallengeGeneration_lt_ell25519 (pk Henc GammaEnc Uenc Venc : List Byte) :
    ecvrfChallengeGeneration pk Henc GammaEnc Uenc Venc < ell25519 :=
  lt_trans (ecvrfChallengeGeneration_lt_two_pow_128 pk Henc GammaEnc Uenc Venc) (by decide)

/-- RFC 9381 Section 5.1 proof generation with explicit nonce scalar `k` (reduced modulo
`ell25519`), returning an 80-byte proof `GammaEnc || natToBytesLE 16 c || natToBytesLE 32 s`. -/
@[expose] def ecvrfProveWithNonce (sk alpha : List Byte) (k : ℕ) : Option (List Byte) :=
  let h := SHA2.sha512Bytes sk
  let x := clampScalar (bytesToNatLE (h.take 32))
  let pk := Ed25519.keygen sk
  let kMod := k % ell25519
  (encodeToCurveTAI pk alpha).bind fun Henc =>
    (decodePoint Henc).bind fun H =>
      let Hext := extOfAffine H
      let GammaEnc := encodeExtPoint (extScalarMulBits 255 x Hext)
      let Uenc := encodeExtPoint (extScalarMulBits 253 kMod extBasePoint)
      let Venc := encodeExtPoint (extScalarMulBits 253 kMod Hext)
      let c := ecvrfChallengeGeneration pk Henc GammaEnc Uenc Venc
      let s := (kMod + c * x) % ell25519
      some (GammaEnc ++ natToBytesLE 16 c ++ natToBytesLE 32 s)

/-- RFC 9381 Section 5.1 `ECVRF_prove` for `ECVRF-EDWARDS25519-SHA512-TAI` using RFC 9381
Section 5.4.2.2 deterministic nonce generation. -/
@[expose] def ecvrfProve (sk alpha : List Byte) : Option (List Byte) :=
  let pk := Ed25519.keygen sk
  (encodeToCurveTAI pk alpha).bind fun Henc =>
    ecvrfProveWithNonce sk alpha (ecvrfNonceGeneration sk Henc)

/-- Every proof returned by `ecvrfProveWithNonce` has length `80` bytes (`32 + 16 + 32`). -/
theorem length_of_ecvrfProveWithNonce_eq_some {sk alpha pi : List Byte} {k : ℕ}
    (h : ecvrfProveWithNonce sk alpha k = some pi) : pi.length = 80 := by
  unfold ecvrfProveWithNonce at h
  dsimp (config := { iota := false }) only at h
  cases h1 : encodeToCurveTAI (Ed25519.keygen sk) alpha with
  | none =>
    rw [h1, Option.bind_none] at h
    cases h
  | some Henc =>
    rw [h1, Option.bind_some] at h
    cases h2 : decodePoint Henc with
    | none =>
      rw [h2, Option.bind_none] at h
      cases h
    | some H =>
      rw [h2, Option.bind_some] at h
      cases h
      simp [List.length_append, length_encodeExtPoint, length_natToBytesLE]

/-- RFC 9381 Section 5.4.4 `ECVRF_decode_proof`: parses an 80-byte proof into `(Gamma, c, s)` and
enforces canonical scalar range `s < ell25519`. -/
@[expose] def ecvrfDecodeProof (pi : List Byte) : Option (Ed25519Point × ℕ × ℕ) :=
  if pi.length != 80 then none
  else
    match decodePoint (pi.take 32) with
    | none => none
    | some Gamma =>
      let c := bytesToNatLE ((pi.drop 32).take 16)
      let s := bytesToNatLE (pi.drop 48)
      if ell25519 ≤ s then none
      else some (Gamma, c, s)

/-- `ecvrfDecodeProof` round-trips every well-formed proof `(Gamma, c, s)` with `c < 2 ^ 128` and
`s < ell25519`. -/
@[scoped grind =] theorem ecvrfDecodeProof_mk (Gamma : Ed25519Point) {c s : ℕ}
    (hc : c < 2 ^ 128) (hs : s < ell25519) :
    ecvrfDecodeProof (encodePoint Gamma ++ natToBytesLE 16 c ++ natToBytesLE 32 s) =
      some (Gamma, c, s) := by
  have hlenG : (encodePoint Gamma).length = 32 := length_encodePoint Gamma
  have hlenC : (natToBytesLE 16 c).length = 16 := length_natToBytesLE 16 c
  have hlenS : (natToBytesLE 32 s).length = 32 := length_natToBytesLE 32 s
  have htot : (encodePoint Gamma ++ natToBytesLE 16 c ++ natToBytesLE 32 s).length = 80 := by
    simp [List.length_append, hlenG, hlenC, hlenS]
  have htake : (encodePoint Gamma ++ natToBytesLE 16 c ++ natToBytesLE 32 s).take 32 =
      encodePoint Gamma := by
    rw [List.append_assoc, List.take_left' hlenG]
  have hdrop32 : (encodePoint Gamma ++ natToBytesLE 16 c ++ natToBytesLE 32 s).drop 32 =
      natToBytesLE 16 c ++ natToBytesLE 32 s := by
    rw [List.append_assoc, List.drop_left' hlenG]
  have hdrop48 : (encodePoint Gamma ++ natToBytesLE 16 c ++ natToBytesLE 32 s).drop 48 =
      natToBytesLE 32 s := by
    have h48 : (encodePoint Gamma ++ natToBytesLE 16 c).length = 48 := by
      simp [List.length_append, hlenG, hlenC]
    rw [List.drop_left' h48]
  have hc_lt : c < 256 ^ 16 := lt_of_lt_of_eq hc (by decide)
  have hs_lt : s < 256 ^ 32 := lt_trans hs (by decide)
  unfold ecvrfDecodeProof
  rw [htot, htake, hdrop32, List.take_left' hlenC, hdrop48]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, decodePoint_encodePoint,
    bytesToNatLE_natToBytesLE, Nat.mod_eq_of_lt hc_lt, Nat.mod_eq_of_lt hs_lt, not_le.mpr hs]

/-- RFC 9381 Section 5.2 `ECVRF_proof_to_hash`: computes the 64-byte VRF hash output with explicit
cofactor clearing `8 • Gamma`. -/
@[expose] def ecvrfProofToHash (pi : List Byte) : Option (List Byte) :=
  match ecvrfDecodeProof pi with
  | none => none
  | some (Gamma, _, _) =>
    let gamma8Enc := encodeExtPoint (extMul8 (extOfAffine Gamma))
    some (SHA2.sha512Bytes
      (suiteString ++ [proofToHashDomainSep] ++ gamma8Enc ++ [domainSepBack]))

/-- Unguarded `ECVRF_proof_to_hash` variant **omitting** `[8] • Gamma` cofactor clearing
(used to state and prove the missing-cofactor-clearing uniqueness counterexample). -/
@[expose] def ecvrfProofToHashUncofactored (pi : List Byte) : Option (List Byte) :=
  match ecvrfDecodeProof pi with
  | none => none
  | some (Gamma, _, _) =>
    some (SHA2.sha512Bytes
      (suiteString ++ [proofToHashDomainSep] ++ encodePoint Gamma ++ [domainSepBack]))

/-- `ecvrfProofToHash` hashes `encodePoint (8 • Gamma)` on every decodable proof. -/
theorem ecvrfProofToHash_of_decode {pi : List Byte} {Gamma : Ed25519Point} {c s : ℕ}
    (hdec : ecvrfDecodeProof pi = some (Gamma, c, s)) :
    ecvrfProofToHash pi =
      some (SHA2.sha512Bytes
        (suiteString ++ [proofToHashDomainSep] ++ encodePoint (8 • Gamma) ++ [domainSepBack])) := by
  simp only [ecvrfProofToHash, hdec]
  rw [encodeExtPoint_eq_encodePoint (extMul8_represents (extOfAffine_represents Gamma))]

/-- RFC 9381 Section 5.3 verification core checking `c = H(pk, H, Gamma, s • B - c • Y,
s • H - c • Gamma)` and returning `true` iff the proof verifies. Note: omits the optional
`ECVRF_validate_key` (`8 • Y ≠ 0`) check of RFC 9381 Section 5.3, matching the malicious-key
uniqueness model in `CslibFrontier.Crypto.Protocols.ECVRF.Security`. -/
@[expose] def ecvrfVerifyCore (pk alpha pi : List Byte) : Bool :=
  if pk.length != 32 then false
  else
    ((decodePoint pk).bind fun Y =>
      (ecvrfDecodeProof pi).bind fun ⟨Gamma, c, s⟩ =>
        (encodeToCurveTAI pk alpha).bind fun Henc =>
          (decodePoint Henc).map fun H =>
            let Uext := extSub (extScalarMulBits 253 s extBasePoint)
              (extScalarMulBits 128 c (extOfAffine Y))
            let Vext := extSub (extScalarMulBits 253 s (extOfAffine H))
              (extScalarMulBits 128 c (extOfAffine Gamma))
            let c' := ecvrfChallengeGeneration pk Henc (encodePoint Gamma)
              (encodeExtPoint Uext) (encodeExtPoint Vext)
            c == c').getD false

/-- RFC 9381 Section 5.3 `ECVRF_verify` for `ECVRF-EDWARDS25519-SHA512-TAI`: returns
`some beta` (using cofactor-cleared `ecvrfProofToHash`) when `ecvrfVerifyCore` accepts, and `none`
otherwise. -/
@[expose] def ecvrfVerify (pk alpha pi : List Byte) : Option (List Byte) :=
  if ecvrfVerifyCore pk alpha pi then ecvrfProofToHash pi else none

/-- Unguarded ECVRF verifier omitting `[8] • Gamma` cofactor clearing in `proof_to_hash`. -/
@[expose] def ecvrfVerifyUncofactored (pk alpha pi : List Byte) : Option (List Byte) :=
  if ecvrfVerifyCore pk alpha pi then ecvrfProofToHashUncofactored pi else none

/-! ### 3. Completeness of RFC 9381 `ECVRF-EDWARDS25519-SHA512-TAI` -/

private lemma keygen_eq_encodeExtPoint (sk : List Byte) :
    Ed25519.keygen sk =
      encodeExtPoint (extScalarMulBits 255
        (clampScalar (bytesToNatLE ((SHA2.sha512Bytes sk).take 32))) extBasePoint) := rfl

private lemma nsmul_mod_ell25519_of_mem_subgroup {P : Ed25519Point} (hP : P ∈ ed25519Subgroup)
    (n : ℕ) : (n % ell25519) • P = n • P := by
  have hall : ell25519 • P = 0 := (mem_ed25519Subgroup_iff_ell25519_smul_eq_zero P).mp hP
  have hdiv := Nat.div_add_mod n ell25519
  conv_rhs => rw [← hdiv]
  rw [add_nsmul, mul_nsmul, hall, smul_zero, zero_add]

private lemma ecvrfVerifyCore_of_eq {pk alpha : List Byte} {Y H Gamma U V : Ed25519Point}
    {c s : ℕ} (hpk : pk = encodePoint Y)
    (htaiEnc : encodeToCurveTAI pk alpha = some (encodePoint H))
    (hc_lt : c < 2 ^ 128) (hs_lt : s < ell25519)
    (hcEq : c = ecvrfChallengeGeneration pk (encodePoint H) (encodePoint Gamma)
      (encodePoint U) (encodePoint V))
    (hUeq : s • basePoint - c • Y = U) (hVeq : s • H - c • Gamma = V) :
    ecvrfVerifyCore pk alpha (encodePoint Gamma ++ natToBytesLE 16 c ++ natToBytesLE 32 s) =
      true := by
  have hs_253 : s < 2 ^ 253 := lt_trans hs_lt ell25519_lt_two_pow_253
  have hUver_rep := extSub_represents
    (extScalarMulBits_represents hs_253 extBasePoint_represents)
    (extScalarMulBits_represents hc_lt (extOfAffine_represents Y))
  have hVver_rep := extSub_represents
    (extScalarMulBits_represents hs_253 (extOfAffine_represents H))
    (extScalarMulBits_represents hc_lt (extOfAffine_represents Gamma))
  unfold ecvrfVerifyCore
  rw [hpk, length_encodePoint]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [decodePoint_encodePoint, Option.bind_some,
    ecvrfDecodeProof_mk Gamma hc_lt hs_lt, Option.bind_some,
    ← hpk, htaiEnc, Option.bind_some,
    decodePoint_encodePoint, Option.map_some, Option.getD_some,
    encodeExtPoint_eq_encodePoint hUver_rep, encodeExtPoint_eq_encodePoint hVver_rep, hUeq, hVeq,
    ← hcEq]
  exact beq_self_eq_true c

/-- Every proof generated by `ecvrfProveWithNonce` (for any nonce `k`) is accepted by
`ecvrfVerifyCore`. -/
theorem ecvrfVerifyCore_ecvrfProveWithNonce {sk alpha : List Byte} {H : Ed25519Point}
    (htai : encodeToCurveTAIPoint (Ed25519.keygen sk) alpha = some H) (k : ℕ) :
    ∃ pi, ecvrfProveWithNonce sk alpha k = some pi ∧
      ecvrfVerifyCore (Ed25519.keygen sk) alpha pi = true := by
  set x := clampScalar (bytesToNatLE ((SHA2.sha512Bytes sk).take 32)) with hx_def
  set pk := Ed25519.keygen sk with hpk_def
  set Y : Ed25519Point := x • basePoint
  have hx_lt : x < 2 ^ 255 := clampScalar_lt_two_pow_255 _
  have hpk : pk = encodePoint Y := by
    rw [hpk_def, keygen_eq_encodeExtPoint]
    exact encodeExtPoint_eq_encodePoint (extScalarMulBits_represents hx_lt extBasePoint_represents)
  have htaiEnc : encodeToCurveTAI pk alpha = some (encodePoint H) := by
    rw [encodeToCurveTAI_eq_map_encodePoint, htai]
    rfl
  have hHsub : H ∈ ed25519Subgroup :=
    (mem_ed25519Subgroup_of_encodeToCurveTAIPoint_eq_some htai).1
  set kMod := k % ell25519 with hkMod_def
  have hk_lt : kMod < 2 ^ 253 := lt_trans (Nat.mod_lt _ ell25519_prime.pos) ell25519_lt_two_pow_253
  set Gamma : Ed25519Point := x • H
  set U : Ed25519Point := kMod • basePoint
  set V : Ed25519Point := kMod • H
  have hG_rep := extScalarMulBits_represents hx_lt (extOfAffine_represents H)
  have hU_rep := extScalarMulBits_represents hk_lt extBasePoint_represents
  have hV_rep := extScalarMulBits_represents hk_lt (extOfAffine_represents H)
  set c := ecvrfChallengeGeneration pk (encodePoint H) (encodePoint Gamma)
    (encodePoint U) (encodePoint V)
  set s := (kMod + c * x) % ell25519
  set pi := encodePoint Gamma ++ natToBytesLE 16 c ++ natToBytesLE 32 s
  have hprove : ecvrfProveWithNonce sk alpha k = some pi := by
    unfold ecvrfProveWithNonce
    dsimp (config := { iota := false }) only
    rw [← hx_def, ← hpk_def, ← hkMod_def, htaiEnc, Option.bind_some,
      decodePoint_encodePoint, Option.bind_some,
      encodeExtPoint_eq_encodePoint hG_rep, encodeExtPoint_eq_encodePoint hU_rep,
      encodeExtPoint_eq_encodePoint hV_rep]
  refine ⟨pi, hprove, ecvrfVerifyCore_of_eq hpk htaiEnc
    (ecvrfChallengeGeneration_lt_two_pow_128 _ _ _ _ _) (Nat.mod_lt _ ell25519_prime.pos) rfl ?_ ?_⟩
  · rw [nsmul_mod_ell25519_of_mem_subgroup (AddSubgroup.mem_zmultiples basePoint), add_nsmul,
      mul_nsmul', add_sub_cancel_right]
  · rw [nsmul_mod_ell25519_of_mem_subgroup hHsub, add_nsmul, mul_nsmul', add_sub_cancel_right]

private lemma ecvrfDecodeProof_of_ecvrfProveWithNonce_eq_some {sk alpha pi : List Byte}
    {H : Ed25519Point} {k : ℕ}
    (htai : encodeToCurveTAIPoint (Ed25519.keygen sk) alpha = some H)
    (h : ecvrfProveWithNonce sk alpha k = some pi) :
    ∃ c s, ecvrfDecodeProof pi =
      some (clampScalar (bytesToNatLE ((SHA2.sha512Bytes sk).take 32)) • H, c, s) := by
  set x := clampScalar (bytesToNatLE ((SHA2.sha512Bytes sk).take 32)) with hx_def
  set kMod := k % ell25519 with hkMod_def
  have hk_lt : kMod < 2 ^ 253 := lt_trans (Nat.mod_lt _ ell25519_prime.pos) ell25519_lt_two_pow_253
  have htaiEnc : encodeToCurveTAI (Ed25519.keygen sk) alpha = some (encodePoint H) := by
    rw [encodeToCurveTAI_eq_map_encodePoint, htai]
    rfl
  have hG_rep : (extScalarMulBits 255 x (extOfAffine H)).Represents (x • H) :=
    extScalarMulBits_represents (clampScalar_lt_two_pow_255 _) (extOfAffine_represents H)
  have hU_rep : (extScalarMulBits 253 kMod extBasePoint).Represents (kMod • basePoint) :=
    extScalarMulBits_represents hk_lt extBasePoint_represents
  have hV_rep : (extScalarMulBits 253 kMod (extOfAffine H)).Represents (kMod • H) :=
    extScalarMulBits_represents hk_lt (extOfAffine_represents H)
  unfold ecvrfProveWithNonce at h
  dsimp (config := { iota := false }) only at h
  rw [← hx_def, ← hkMod_def, htaiEnc, Option.bind_some,
    decodePoint_encodePoint, Option.bind_some,
    encodeExtPoint_eq_encodePoint hG_rep, encodeExtPoint_eq_encodePoint hU_rep,
    encodeExtPoint_eq_encodePoint hV_rep] at h
  have hEq := Option.some.inj h
  rw [← hEq]
  exact ⟨_, _, ecvrfDecodeProof_mk (x • H) (ecvrfChallengeGeneration_lt_two_pow_128 _ _ _ _ _)
    (Nat.mod_lt _ ell25519_prime.pos)⟩

/-- **Completeness of RFC 9381 `ECVRF-EDWARDS25519-SHA512-TAI`**: whenever `encodeToCurveTAIPoint`
succeeds on `(keygen sk, alpha)`, `ecvrfProve sk alpha` produces a proof `pi` that `ecvrfVerify`
accepts, returning `ecvrfProofToHash pi`. -/
theorem ecvrfVerify_ecvrfProve {sk alpha : List Byte} {H : Ed25519Point}
    (htai : encodeToCurveTAIPoint (Ed25519.keygen sk) alpha = some H) :
    ∃ pi, ecvrfProve sk alpha = some pi ∧
      ecvrfVerify (Ed25519.keygen sk) alpha pi = ecvrfProofToHash pi ∧
      (ecvrfVerify (Ed25519.keygen sk) alpha pi).isSome = true := by
  have htaiEnc : encodeToCurveTAI (Ed25519.keygen sk) alpha = some (encodePoint H) := by
    rw [encodeToCurveTAI_eq_map_encodePoint, htai]
    rfl
  obtain ⟨pi, hpi, hver⟩ := ecvrfVerifyCore_ecvrfProveWithNonce htai
    (ecvrfNonceGeneration sk (encodePoint H))
  have hprove : ecvrfProve sk alpha = some pi := by
    simp only [ecvrfProve, htaiEnc, Option.bind_some, hpi]
  obtain ⟨c, s, hdec⟩ := ecvrfDecodeProof_of_ecvrfProveWithNonce_eq_some htai hpi
  refine ⟨pi, hprove, by simp [ecvrfVerify, hver], ?_⟩
  simp only [ecvrfVerify, hver, ↓reduceIte, ecvrfProofToHash_of_decode hdec, Option.isSome_some]

/-! ### 4. Defensive Counterexample: Missing Cofactor Clearing Breaks Uniqueness -/

/-- Explicit torsion-perturbed ECVRF proof using `Gamma₂ = x • H + order2Point` with nonce `k`
(reduced modulo `ell25519`). Whenever the resulting challenge `c₂` is even, this proof passes full
RFC 9381 verification `ecvrfVerifyCore`. -/
@[expose] def ecvrfTorsionProof (sk alpha : List Byte) (k : ℕ) : Option (List Byte) :=
  let h := SHA2.sha512Bytes sk
  let x := clampScalar (bytesToNatLE (h.take 32))
  let pk := Ed25519.keygen sk
  let kMod := k % ell25519
  (encodeToCurveTAI pk alpha).bind fun Henc =>
    (decodePoint Henc).bind fun H =>
      let Hext := extOfAffine H
      let Gamma2Enc :=
        encodeExtPoint (extAdd (extScalarMulBits 255 x Hext) (extOfAffine order2Point))
      let Uenc := encodeExtPoint (extScalarMulBits 253 kMod extBasePoint)
      let Venc := encodeExtPoint (extScalarMulBits 253 kMod Hext)
      let c := ecvrfChallengeGeneration pk Henc Gamma2Enc Uenc Venc
      let s := (kMod + c * x) % ell25519
      some (Gamma2Enc ++ natToBytesLE 16 c ++ natToBytesLE 32 s)

/-- The challenge computed inside `ecvrfTorsionProof` for a given `(sk, alpha, k)`. -/
@[expose] def ecvrfTorsionChallenge (sk alpha : List Byte) (k : ℕ) : Option ℕ :=
  let h := SHA2.sha512Bytes sk
  let x := clampScalar (bytesToNatLE (h.take 32))
  let pk := Ed25519.keygen sk
  let kMod := k % ell25519
  (encodeToCurveTAI pk alpha).bind fun Henc =>
    (decodePoint Henc).bind fun H =>
      let Hext := extOfAffine H
      let Gamma2Enc :=
        encodeExtPoint (extAdd (extScalarMulBits 255 x Hext) (extOfAffine order2Point))
      let Uenc := encodeExtPoint (extScalarMulBits 253 kMod extBasePoint)
      let Venc := encodeExtPoint (extScalarMulBits 253 kMod Hext)
      some (ecvrfChallengeGeneration pk Henc Gamma2Enc Uenc Venc)

private lemma ecvrfTorsion_eval {sk alpha : List Byte} {H : Ed25519Point} {k : ℕ}
    (htai : encodeToCurveTAIPoint (Ed25519.keygen sk) alpha = some H) :
    let x := clampScalar (bytesToNatLE ((SHA2.sha512Bytes sk).take 32))
    let pk := Ed25519.keygen sk
    let kMod := k % ell25519
    let Gamma₂ := x • H + order2Point
    let c₂ := ecvrfChallengeGeneration pk (encodePoint H) (encodePoint Gamma₂)
      (encodePoint (kMod • basePoint)) (encodePoint (kMod • H))
    ecvrfTorsionChallenge sk alpha k = some c₂ ∧
    ecvrfTorsionProof sk alpha k =
      some (encodePoint Gamma₂ ++ natToBytesLE 16 c₂ ++
        natToBytesLE 32 ((kMod + c₂ * x) % ell25519)) := by
  set x := clampScalar (bytesToNatLE ((SHA2.sha512Bytes sk).take 32)) with hx_def
  set kMod := k % ell25519 with hkMod_def
  have hk_lt : kMod < 2 ^ 253 := lt_trans (Nat.mod_lt _ ell25519_prime.pos) ell25519_lt_two_pow_253
  have htaiEnc : encodeToCurveTAI (Ed25519.keygen sk) alpha = some (encodePoint H) := by
    rw [encodeToCurveTAI_eq_map_encodePoint, htai]
    rfl
  have hx_lt : x < 2 ^ 255 := clampScalar_lt_two_pow_255 _
  have hG2 := extAdd_represents
    (extScalarMulBits_represents hx_lt (extOfAffine_represents H))
    (extOfAffine_represents order2Point)
  have hU := extScalarMulBits_represents hk_lt extBasePoint_represents
  have hV := extScalarMulBits_represents hk_lt (extOfAffine_represents H)
  constructor
  · unfold ecvrfTorsionChallenge
    dsimp (config := { iota := false }) only
    rw [← hx_def, ← hkMod_def, htaiEnc, Option.bind_some, decodePoint_encodePoint, Option.bind_some,
      encodeExtPoint_eq_encodePoint hG2, encodeExtPoint_eq_encodePoint hU,
      encodeExtPoint_eq_encodePoint hV]
  · unfold ecvrfTorsionProof
    dsimp (config := { iota := false }) only
    rw [← hx_def, ← hkMod_def, htaiEnc, Option.bind_some, decodePoint_encodePoint, Option.bind_some,
      encodeExtPoint_eq_encodePoint hG2, encodeExtPoint_eq_encodePoint hU,
      encodeExtPoint_eq_encodePoint hV]

/-- **General Torsion-Proof Verification and Cofactor-Clearing Agreement Theorem:**
whenever `encodeToCurveTAIPoint (keygen sk) alpha = some H` and `k` yields an even challenge
`c₂ % 2 = 0` for `Gamma₂ = x • H + order2Point`:
1. `ecvrfTorsionProof sk alpha k` produces a valid 80-byte proof `pi₂` accepted by
   `ecvrfVerifyCore` (because `c₂ • order2Point = 0` for every even `c₂`);
2. With RFC 9381 cofactor clearing `[8] • Gamma`, `ecvrfVerify` outputs the **exact same** 64-byte
   VRF hash as the honest proof `ecvrfProve sk alpha` (uniqueness preserved!);
3. Without cofactor clearing, `ecvrfVerifyUncofactored` accepts BOTH proofs, hashing the distinct
   curve points `encodePoint (x • H)` and `encodePoint (x • H + order2Point)`. -/
theorem ecvrfVerify_torsionProof_of_even_challenge {sk alpha : List Byte} {H : Ed25519Point}
    {k c₂ : ℕ} (htai : encodeToCurveTAIPoint (Ed25519.keygen sk) alpha = some H)
    (hchal : ecvrfTorsionChallenge sk alpha k = some c₂) (heven : c₂ % 2 = 0) :
    ∃ pi₁ pi₂,
      ecvrfProve sk alpha = some pi₁ ∧
      ecvrfTorsionProof sk alpha k = some pi₂ ∧
      pi₁ ≠ pi₂ ∧
      ecvrfVerifyCore (Ed25519.keygen sk) alpha pi₁ = true ∧
      ecvrfVerifyCore (Ed25519.keygen sk) alpha pi₂ = true ∧
      ecvrfVerify (Ed25519.keygen sk) alpha pi₁ = ecvrfVerify (Ed25519.keygen sk) alpha pi₂ := by
  set x := clampScalar (bytesToNatLE ((SHA2.sha512Bytes sk).take 32))
  set pk := Ed25519.keygen sk with hpk_def
  have hpk : pk = encodePoint (x • basePoint) := by
    rw [hpk_def, keygen_eq_encodeExtPoint]
    exact encodeExtPoint_eq_encodePoint
      (extScalarMulBits_represents (clampScalar_lt_two_pow_255 _) extBasePoint_represents)
  have htaiEnc : encodeToCurveTAI pk alpha = some (encodePoint H) := by
    rw [encodeToCurveTAI_eq_map_encodePoint, htai]
    rfl
  obtain ⟨hchal', hpi2⟩ := ecvrfTorsion_eval (k := k) htai
  have hc2Eq : c₂ = ecvrfChallengeGeneration pk (encodePoint H) (encodePoint (x • H + order2Point))
      (encodePoint ((k % ell25519) • basePoint)) (encodePoint ((k % ell25519) • H)) :=
    Option.some.inj (hchal.symm.trans hchal')
  rw [← hc2Eq] at hpi2
  have hc2_lt : c₂ < 2 ^ 128 := hc2Eq ▸ ecvrfChallengeGeneration_lt_two_pow_128 _ _ _ _ _
  set s₂ := (k % ell25519 + c₂ * x) % ell25519
  have hs2_lt : s₂ < ell25519 := Nat.mod_lt _ ell25519_prime.pos
  set pi₂ := encodePoint (x • H + order2Point) ++ natToBytesLE 16 c₂ ++ natToBytesLE 32 s₂
  have hc2_t2 : c₂ • order2Point = 0 := by
    rw [show c₂ = (c₂ / 2) * 2 by omega, mul_nsmul', two_smul_order2Point, smul_zero]
  have hver2 : ecvrfVerifyCore pk alpha pi₂ = true :=
    ecvrfVerifyCore_of_eq hpk htaiEnc hc2_lt hs2_lt hc2Eq
      (by
        rw [nsmul_mod_ell25519_of_mem_subgroup (AddSubgroup.mem_zmultiples basePoint), add_nsmul,
          mul_nsmul', add_sub_cancel_right])
      (by
        rw [nsmul_mod_ell25519_of_mem_subgroup
            (mem_ed25519Subgroup_of_encodeToCurveTAIPoint_eq_some htai).1,
          add_nsmul, mul_nsmul', smul_add, hc2_t2, add_zero, add_sub_cancel_right])
  obtain ⟨pi₁, hpi1_with, hver1⟩ := ecvrfVerifyCore_ecvrfProveWithNonce htai
    (ecvrfNonceGeneration sk (encodePoint H))
  rw [← hpk_def] at hver1
  have hpi1 : ecvrfProve sk alpha = some pi₁ := by
    simp only [ecvrfProve, ← hpk_def, htaiEnc, Option.bind_some, hpi1_with]
  obtain ⟨c₁, s₁, hdec1⟩ := ecvrfDecodeProof_of_ecvrfProveWithNonce_eq_some htai hpi1_with
  have hdec2 := ecvrfDecodeProof_mk (x • H + order2Point) hc2_lt hs2_lt
  have hne : pi₁ ≠ pi₂ := fun heq => by
    rw [heq, hdec2] at hdec1
    exact order2Point_ne_zero (by simpa only [x, add_eq_left] using
      (Prod.mk.inj (Option.some.inj hdec1)).1)
  have hhash : ecvrfProofToHash pi₁ = ecvrfProofToHash pi₂ := by
    rw [ecvrfProofToHash_of_decode hdec1, ecvrfProofToHash_of_decode hdec2,
      show 8 • (x • H + order2Point) = 8 • (x • H) by simp [smul_add, eight_smul_order2Point]]
  exact ⟨pi₁, pi₂, hpi1, hpi2, hne, hver1, hver2,
    by simp only [ecvrfVerify, hver1, hver2, ↓reduceIte, hhash]⟩

/-- Concrete secret key `0³²` for the missing-cofactor-clearing ECVRF uniqueness counterexample. -/
@[expose] def counterexampleSK : List Byte := List.replicate 32 0

private def ceYxNat : ℕ :=
  9639205628789703341510410801487549615560488670885798085067615194958049462616
private def ceYyNat : ℕ :=
  18930617471878267742194159801949745215346600387277955685031939302387136031291
private def ceP0xNat : ℕ :=
  879339536122241168555168915342263955062286383798645877741663879358901692902
private def ceP0yNat : ℕ :=
  32099143748169042478593308017534480482694793133331798030768407287547371267498
private def ceHxNat : ℕ :=
  34542811458723840140202652899047228421073808744484289951467061316927155985161
private def ceHyNat : ℕ :=
  12488636718889915885238400402402769663112189972816235213583463262445136858618
private def ceG1xNat : ℕ :=
  46558341142066771826003545473064756801591028044374169139759535370390621710851
private def ceG1yNat : ℕ :=
  18576480740421493969152136722135650030378017067342013799211143188300376905896
private def ceG2xNat : ℕ :=
  11337703476591325885781947031279197125043964288446112879969256633565943109098
private def ceG2yNat : ℕ :=
  39319563878236603742633355782208303896256975265478268220517648815656187914053
private def ceScalarNat : ℕ :=
  39325648866980652792715009169219496062012184734522019333892538943312776480336
private def ceU2xNat : ℕ :=
  46896733464454938657123544595386787789046198280132665686241321779790909858396
private def ceU2yNat : ℕ :=
  8324843778533443976490377120369201138301417226297555316741202210403726505172
private def ceV2xNat : ℕ :=
  26516912690511508339142607519971394538220133219685712899456403822685177219806
private def ceV2yNat : ℕ :=
  26036965782721180990648443921959146796850167122183099342672493483792851325484
private def ceC2Nat : ℕ := 254860095936750841320665467893692990660

private lemma mkPoint_eq {x y : ℕ}
    (h : y ^ 2 % p25519 = (x ^ 2 + 1 + d25519Nat * x ^ 2 * y ^ 2) % p25519) :
    Equation (x : Fp25519) (y : Fp25519) := by
  simp only [Equation, d25519]
  have hcast : ((y ^ 2 : ℕ) : Fp25519) =
      ((x ^ 2 + 1 + d25519Nat * x ^ 2 * y ^ 2 : ℕ) : Fp25519) :=
    (natCast_fp25519_eq_iff _ _).mpr h
  push_cast at hcast
  linear_combination hcast

private def mkExt (x y : ℕ) : ExtPoint := ⟨x, y, 1, fpMul x y⟩

private lemma mkExt_represents {x y : ℕ} (hx : x < p25519) (hy : y < p25519)
    (heq : Equation (x : Fp25519) (y : Fp25519)) :
    (mkExt x y).Represents ⟨x, y, heq⟩ := by
  have h : extOfAffine ⟨x, y, heq⟩ = mkExt x y := by
    simp [extOfAffine, mkExt, ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy]
  rw [← h]
  exact extOfAffine_represents _

private lemma encodePoint_mkPoint {x y : ℕ} (hx : x < p25519) (hy : y < p25519)
    (heq : Equation (x : Fp25519) (y : Fp25519)) :
    encodePoint ⟨x, y, heq⟩ = natToBytesLE 32 (y + (x % 2) * 2 ^ 255) := by
  simp [encodePoint, ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy]

private def ceY : Ed25519Point := ⟨ceYxNat, ceYyNat, mkPoint_eq (by decide +kernel)⟩
private def ceP0 : Ed25519Point := ⟨ceP0xNat, ceP0yNat, mkPoint_eq (by decide +kernel)⟩
private def ceH : Ed25519Point := ⟨ceHxNat, ceHyNat, mkPoint_eq (by decide +kernel)⟩
private def ceG1 : Ed25519Point := ⟨ceG1xNat, ceG1yNat, mkPoint_eq (by decide +kernel)⟩
private def ceG2 : Ed25519Point := ⟨ceG2xNat, ceG2yNat, mkPoint_eq (by decide +kernel)⟩
private def ceU2 : Ed25519Point := ⟨ceU2xNat, ceU2yNat, mkPoint_eq (by decide +kernel)⟩
private def ceV2 : Ed25519Point := ⟨ceV2xNat, ceV2yNat, mkPoint_eq (by decide +kernel)⟩

private lemma ceY_enc : encodePoint ceY = natToBytesLE 32 (ceYyNat + (ceYxNat % 2) * 2 ^ 255) :=
  encodePoint_mkPoint (by decide) (by decide) _

private lemma ceP0_enc : encodePoint ceP0 = natToBytesLE 32 (ceP0yNat + (ceP0xNat % 2) * 2 ^ 255) :=
  encodePoint_mkPoint (by decide) (by decide) _

private lemma ceH_enc : encodePoint ceH = natToBytesLE 32 (ceHyNat + (ceHxNat % 2) * 2 ^ 255) :=
  encodePoint_mkPoint (by decide) (by decide) _

private lemma ceG1_enc : encodePoint ceG1 = natToBytesLE 32 (ceG1yNat + (ceG1xNat % 2) * 2 ^ 255) :=
  encodePoint_mkPoint (by decide) (by decide) _

private lemma ceG2_enc : encodePoint ceG2 = natToBytesLE 32 (ceG2yNat + (ceG2xNat % 2) * 2 ^ 255) :=
  encodePoint_mkPoint (by decide) (by decide) _

private lemma ceU2_enc : encodePoint ceU2 = natToBytesLE 32 (ceU2yNat + (ceU2xNat % 2) * 2 ^ 255) :=
  encodePoint_mkPoint (by decide) (by decide) _

private lemma ceV2_enc : encodePoint ceV2 = natToBytesLE 32 (ceV2yNat + (ceV2xNat % 2) * 2 ^ 255) :=
  encodePoint_mkPoint (by decide) (by decide) _

private def ceScalar : ℕ :=
  clampScalar (bytesToNatLE ((SHA2.sha512Bytes counterexampleSK).take 32))

private lemma ceScalar_eq : ceScalar = ceScalarNat := by decide +kernel

private lemma ceY_eq : ceScalar • basePoint = ceY := by
  rw [ceScalar_eq]
  exact (extEq_iff_eq (extScalarMulBits_represents (bits := 255) (by decide)
    extBasePoint_represents) (mkExt_represents (by decide) (by decide) _)).mp (by decide +kernel)

private lemma keygen_counterexampleSK_eq : Ed25519.keygen counterexampleSK = encodePoint ceY := by
  rw [keygen_eq_encodeExtPoint,
    encodeExtPoint_eq_encodePoint (extScalarMulBits_represents (clampScalar_lt_two_pow_255 _)
      extBasePoint_represents)]
  exact congrArg encodePoint ceY_eq

private lemma ceH_eq : 8 • ceP0 = ceH :=
  (extEq_iff_eq (extMul8_represents (mkExt_represents (by decide) (by decide) _))
    (mkExt_represents (by decide) (by decide) _)).mp (by decide +kernel)

private lemma ceH_ne_zero : ceH ≠ 0 := by
  intro h
  have hx : (ceHxNat : Fp25519) = 0 := by
    simpa only [ceH, zero_x] using congrArg Ed25519Point.x h
  exact absurd (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff ceHxNat p25519).mp hx))
    (by decide)

private lemma ceTai_eq : encodeToCurveTAIPoint (Ed25519.keygen counterexampleSK) [] = some ceH := by
  rw [keygen_counterexampleSK_eq, encodeToCurveTAIPoint, encodeToCurveTAIPointLoopWith]
  have hlt : (0 : ℕ) < 256 := by decide
  have hbyte : (⟨0, hlt⟩ : Byte) = 0 := rfl
  have hhash : (SHA2.sha512Bytes
      (suiteString ++ [encodeToCurveDomainSep] ++ encodePoint ceY ++ [] ++
        [0, domainSepBack])).take 32 = encodePoint ceP0 := by
    rw [ceY_enc, ceP0_enc]
    decide +kernel
  simp only [hlt, ↓reduceDIte, hbyte, hhash, decodePoint_encodePoint, ceH_eq, ceH_ne_zero,
    ↓reduceIte]

private lemma ceG1_eq : ceScalar • ceH = ceG1 := by
  rw [ceScalar_eq]
  exact (extEq_iff_eq (extScalarMulBits_represents (bits := 255) (by decide)
    (mkExt_represents (by decide) (by decide) _))
    (mkExt_represents (by decide) (by decide) _)).mp (by decide +kernel)

private lemma ceG2_eq : ceG1 + order2Point = ceG2 := by
  have ho2 : (mkExt 0 (p25519 - 1)).Represents order2Point := by
    refine ⟨?_, ?_, ?_⟩
    · simp [mkExt]
    · simp [mkExt, order2Point, fpMul]
    · have hm : ((p25519 - 1 : ℕ) : Fp25519) = -1 := by
        have h : ((p25519 - 1 + 1 : ℕ) : Fp25519) = 0 := by
          rw [Nat.sub_add_cancel (by decide)]
          exact ZMod.natCast_self p25519
        push_cast at h
        linear_combination h
      simp [mkExt, order2Point, hm]
  exact (extEq_iff_eq (extAdd_represents (mkExt_represents (by decide) (by decide) _) ho2)
    (mkExt_represents (by decide) (by decide) _)).mp (by decide +kernel)

private lemma ceU2_eq : 3 • basePoint = ceU2 :=
  (extEq_iff_eq (extScalarMulBits_represents (bits := 2) (by decide)
    extBasePoint_represents) (mkExt_represents (by decide) (by decide) _)).mp (by decide +kernel)

private lemma ceV2_eq : 3 • ceH = ceV2 :=
  (extEq_iff_eq (extScalarMulBits_represents (bits := 2) (by decide)
    (mkExt_represents (by decide) (by decide) _))
    (mkExt_represents (by decide) (by decide) _)).mp (by decide +kernel)

private lemma ceG2_eval :
    clampScalar (bytesToNatLE ((SHA2.sha512Bytes counterexampleSK).take 32)) • ceH + order2Point =
      ceG2 := by
  change ceScalar • ceH + order2Point = ceG2
  rw [ceG1_eq, ceG2_eq]

private lemma ceTorsionChallenge_eq :
    ecvrfTorsionChallenge counterexampleSK [] 3 = some ceC2Nat := by
  have ⟨hchal, _⟩ := ecvrfTorsion_eval (k := 3) ceTai_eq
  rw [hchal, show (3 : ℕ) % ell25519 = 3 by decide, keygen_counterexampleSK_eq, ceG2_eval,
    ceU2_eq, ceV2_eq, ceY_enc, ceH_enc, ceG2_enc, ceU2_enc, ceV2_enc]
  exact congrArg some (by decide +kernel)

/-- **Defensive Counterexample Theorem (Missing Cofactor Clearing in `proof_to_hash` Breaks ECVRF
Uniqueness):** on `ECVRF-EDWARDS25519-SHA512-TAI` with `pk = Ed25519.keygen counterexampleSK` and
`alpha = []`, there exist two distinct proofs `pi₁ ≠ pi₂` such that:
1. BOTH `pi₁` and `pi₂` pass full RFC 9381 verification (`ecvrfVerifyCore`);
2. With RFC 9381 cofactor clearing (`ecvrfVerify`), BOTH return the same 64-byte output `beta`;
3. Without cofactor clearing (`ecvrfVerifyUncofactored`), BOTH verify yet produce **distinct**
   64-byte VRF outputs `beta₁ ≠ beta₂` for the same `(pk, alpha)`. -/
theorem ecvrf_uncofactored_breaks_uniqueness :
    let pk := Ed25519.keygen counterexampleSK
    ∃ pi₁ pi₂ beta beta₁ beta₂,
      pi₁ ≠ pi₂ ∧
      ecvrfVerify pk [] pi₁ = some beta ∧
      ecvrfVerify pk [] pi₂ = some beta ∧
      ecvrfVerifyUncofactored pk [] pi₁ = some beta₁ ∧
      ecvrfVerifyUncofactored pk [] pi₂ = some beta₂ ∧
      beta₁ ≠ beta₂ := by
  intro pk
  obtain ⟨pi₁, pi₂, hpi1, hpi2, hne, hver1, hver2, hveq⟩ :=
    ecvrfVerify_torsionProof_of_even_challenge ceTai_eq ceTorsionChallenge_eq (by decide)
  have htaiEnc : encodeToCurveTAI pk [] = some (encodePoint ceH) := by
    rw [encodeToCurveTAI_eq_map_encodePoint, ceTai_eq]
    rfl
  have hdec1 : ∃ c₁ s₁, ecvrfDecodeProof pi₁ = some (ceG1, c₁, s₁) := by
    simp only [ecvrfProve, show encodeToCurveTAI (Ed25519.keygen counterexampleSK) [] =
      some (encodePoint ceH) from htaiEnc, Option.bind_some] at hpi1
    obtain ⟨c₁, s₁, h⟩ := ecvrfDecodeProof_of_ecvrfProveWithNonce_eq_some ceTai_eq hpi1
    exact ⟨c₁, s₁, by rwa [show clampScalar (bytesToNatLE
      ((SHA2.sha512Bytes counterexampleSK).take 32)) • ceH = ceG1 from ceG1_eq] at h⟩
  have hdec2 : ∃ c₂ s₂, ecvrfDecodeProof pi₂ = some (ceG2, c₂, s₂) := by
    have ⟨_, hpi2'⟩ := ecvrfTorsion_eval (k := 3) ceTai_eq
    have hpi2Eq := Option.some.inj (hpi2.symm.trans hpi2')
    rw [hpi2Eq, ceG2_eval]
    exact ⟨_, _, ecvrfDecodeProof_mk ceG2 (ecvrfChallengeGeneration_lt_two_pow_128 _ _ _ _ _)
      (Nat.mod_lt _ ell25519_prime.pos)⟩
  obtain ⟨c₁, s₁, hdec1⟩ := hdec1
  obtain ⟨c₂, s₂, hdec2⟩ := hdec2
  set beta := SHA2.sha512Bytes
    (suiteString ++ [proofToHashDomainSep] ++ encodePoint (8 • ceG1) ++ [domainSepBack])
  set beta₁ := SHA2.sha512Bytes
    (suiteString ++ [proofToHashDomainSep] ++ encodePoint ceG1 ++ [domainSepBack])
  set beta₂ := SHA2.sha512Bytes
    (suiteString ++ [proofToHashDomainSep] ++ encodePoint ceG2 ++ [domainSepBack])
  have hv1 : ecvrfVerify pk [] pi₁ = some beta := by
    simp only [ecvrfVerify, pk, hver1, ↓reduceIte, ecvrfProofToHash_of_decode hdec1, beta]
  have hu1 : ecvrfVerifyUncofactored pk [] pi₁ = some beta₁ := by
    simp only [ecvrfVerifyUncofactored, pk, hver1, ↓reduceIte, ecvrfProofToHashUncofactored, hdec1,
      beta₁]
  have hu2 : ecvrfVerifyUncofactored pk [] pi₂ = some beta₂ := by
    simp only [ecvrfVerifyUncofactored, pk, hver2, ↓reduceIte, ecvrfProofToHashUncofactored, hdec2,
      beta₂]
  have hneBeta : beta₁ ≠ beta₂ := by
    change SHA2.sha512Bytes (suiteString ++ [proofToHashDomainSep] ++ encodePoint ceG1 ++
        [domainSepBack]) ≠
      SHA2.sha512Bytes (suiteString ++ [proofToHashDomainSep] ++ encodePoint ceG2 ++
        [domainSepBack])
    rw [ceG1_enc, ceG2_enc]
    decide +kernel
  exact ⟨pi₁, pi₂, beta, beta₁, beta₂, hne, hv1, hveq.symm.trans hv1, hu1, hu2, hneBeta⟩

-- Checked positive and boundary/negative witnesses for RFC 9381 Section 5.4.1.1 small-order skip:
-- (1) `encodeToCurveTAIPoint` on `(keygen counterexampleSK, [])` produces a nonzero subgroup point;
-- (2) `encodeToCurveTAILoopWith` skips valid encodings of small-order points (`order8Point` at
--     `ctr = 0` and `0` at `ctr = 1`) to return `encodePoint (8 • basePoint)` at `ctr = 2`;
-- (3) `encodeToCurveTAILoopWith` returns `none` when every candidate decodes to a small-order point
--     or when `ctr ≥ 256`.
private example :
    (∃ H, encodeToCurveTAIPoint (Ed25519.keygen counterexampleSK) [] = some H ∧
      H ∈ ed25519Subgroup ∧ H ≠ 0) ∧
    encodeToCurveTAILoopWith
      (fun inp =>
        if inp.dropLast.getLast? == some 0 then encodePoint order8Point ++ List.replicate 32 0
        else if inp.dropLast.getLast? == some 1 then encodePoint 0 ++ List.replicate 32 0
        else encodePoint basePoint ++ List.replicate 32 0)
      [] [] 4 0 = some (encodeExtPoint (extMul8 (extOfAffine basePoint))) ∧
    encodeToCurveTAILoopWith (fun _ => encodePoint order8Point ++ List.replicate 32 0)
      [] [] 4 0 = none ∧
    encodeToCurveTAILoop [] [] 1 256 = none :=
  ⟨⟨ceH, ceTai_eq, mem_ed25519Subgroup_of_encodeToCurveTAIPoint_eq_some ceTai_eq⟩,
    by decide +kernel, by decide +kernel, rfl⟩

end Cslib.Crypto.Protocols.ECVRF
