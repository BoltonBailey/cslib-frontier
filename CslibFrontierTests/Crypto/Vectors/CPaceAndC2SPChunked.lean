/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.Curves.HashToCurve
import CslibFrontier.Crypto.Primitives.Curves.Ristretto255
import CslibFrontier.Crypto.Protocols.AEAD.Chunked.C2SP
import CslibFrontier.Crypto.Protocols.PAKE.CPace.Spec
import Mathlib.Tactic.LinearCombination

/-!
# Official CPace (`draft-irtf-cfrg-cpace`) and Spec-Derived C2SP Cobblestone & FLOE Test Vectors

Kernel-verified (`decide` / `decide +kernel`, zero `native_decide`, default `maxHeartbeats`)
conformance and boundary checks exercising canonical library definitions in `CPace`, `Ristretto255`,
`P256`, `HashToCurve`, `SHA2`, and `AEAD.Chunked.C2SP` directly (zero local redefinitions; zero
duplication of `CPace/Framing.lean`, `CPace/Spec.lean`, `Chunked/C2SP.lean`, or `age` STREAM):

1. **Published `draft-irtf-cfrg-cpace` (commit `8fb4056e1b9201927d9f651b9970d9d5660c7892`,
   locators not verified):** Appendix B.3 (`CPaceRistretto255` + SHA-512) and Appendix B.5
   (`CPaceP256_XMD:SHA-256_SSWU_NU_` + SHA-256) official generator, DH share, shared secret,
   transcript, and initiator–responder / symmetric `ISK` vectors.
2. **End-to-end `CPace.Spec` & PQ-PAKE Stage-1 wrapper (`draft-vos-cfrg-pqpake`, commit
   `b07674277361`, Appendix B, locator not verified) on a synthetic scalar-map harness:**
   `initiate`/`respond`/`finish`, `finishSymmetric`, `cpaceWrapperInit`/`Respond`/`Finish`,
   mismatched-password divergence, and neutral / non-canonical / odd / truncated peer-share aborts
   over `cpaceR255ScalarMapParams`. Section 4 instantiates `mapToGroup` with a non-standard
   hash-to-scalar `H(bs) • G` stand-in (not `draft-irtf-cfrg-cpace` Section 8.3 / RFC 9496
   `from_uniform_bytes` Elligator2), so its `e2e*` shares and `ISK`s are synthetic test-harness
   outputs rather than official `CPaceRistretto255` wire vectors.
3. **Spec-derived C2SP Cobblestone ([C2SPChunkedEncryption]) & FLOE ([C2SPFLOE]) boundaries:**
   multi-byte `cobblestoneNonce` carries through `cobblestoneMaxChunks - 1`, 16 KiB chunking and
   `cobblestoneHKDFInfo` layouts, `floeAAD` carries through `2^20` rotation, `floeMaxSegments - 1`,
   and `2^64 - 1`, plus `floeConfig` validity and AAD-separated streaming tamper rejections.
-/

-- This test module verifies concrete vectors and exports no public test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.Vectors.CPaceAndC2SPChunked

open Cslib.Crypto Cslib.Crypto.Ed25519 Cslib.Crypto.Ristretto255
open Cslib.Crypto.Protocols.PAKE.CPace Cslib.Crypto.Protocols.AEAD

/-! ### 1. Synthetic scalar-map `CPaceParams` over `Ristretto255` and shared curve helpers -/

/-- Constructive `DecidableEq` on `RistrettoPoint` via injective canonical `encodeField`. -/
private local instance : DecidableEq RistrettoPoint := fun x y =>
  decidable_of_iff (Ristretto255.encodeField x = Ristretto255.encodeField y)
    ⟨fun h => Option.some.inj (by
        rw [← Ristretto255.decodeField_encodeField x, ← Ristretto255.decodeField_encodeField y, h]),
      congrArg Ristretto255.encodeField⟩

/-- Build a unit in `(ZMod ell25519)ˣ` from a concrete scalar and its modular inverse. -/
private def mkEllUnit (a aInv : ℕ) (h1 : (a * aInv) % ell25519 = 1)
    (h2 : (aInv * a) % ell25519 = 1) : (ZMod ell25519)ˣ where
  val := (a : ZMod ell25519)
  inv := (aInv : ZMod ell25519)
  val_inv := by
    have hc := (ZMod.natCast_eq_natCast_iff' (a * aInv) 1 ell25519).mpr (by rw [h1]; decide)
    simpa only [Nat.cast_mul, Nat.cast_one] using hc
  inv_val := by
    have hc := (ZMod.natCast_eq_natCast_iff' (aInv * a) 1 ell25519).mpr (by rw [h2]; decide)
    simpa only [Nat.cast_mul, Nat.cast_one] using hc

/-- Compute `Ristretto255.encode ((k : ZMod ell25519) • quotientMk P)` from an extended
representative `E` of `P.val` using `extScalarMulBits 253` and `decide +kernel`. -/
private theorem ristretto_encode_zmod_smul {E : ExtPoint} {P : evenSubgroup}
    (hE : E.Represents P.val) {k : ℕ} (hk : k < ell25519) {bs : List Byte}
    (hchk : natToBytesLE 32 (encodeExtNat (extScalarMulBits 253 k E)) = bs) :
    Ristretto255.encode ((k : ZMod ell25519) • quotientMk P) = bs := by
  have hRep : (extScalarMulBits 253 k E).Represents (k • P).val := by
    rw [AddSubgroup.coe_nsmul]
    exact extScalarMulBits_represents (lt_trans hk ell25519_lt_two_pow_253) hE
  rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, encode_quotientMk_of_represents hRep, hchk]

/-- Compute `Ristretto255.encode ((m : ZMod ell25519) • Ristretto255.generator)` from
`decide +kernel` on `extScalarMulBits 253 (m % ell25519) extBasePoint`. -/
private theorem ristretto_encode_gen_smul {m : ℕ} {bs : List Byte}
    (hchk : natToBytesLE 32 (encodeExtNat (extScalarMulBits 253 (m % ell25519) extBasePoint)) =
      bs) :
    Ristretto255.encode ((m : ZMod ell25519) • Ristretto255.generator) = bs := by
  have hr : m % ell25519 < ell25519 := Nat.mod_lt m (by decide)
  have hcast : (m : ZMod ell25519) = ((m % ell25519 : ℕ) : ZMod ell25519) :=
    (ZMod.natCast_eq_natCast_iff' m (m % ell25519) ell25519).mpr (by rw [Nat.mod_mod])
  rw [hcast]
  exact ristretto_encode_zmod_smul (P := ⟨Ed25519.basePoint, basePoint_mem_evenSubgroup⟩)
    extBasePoint_represents hr hchk

/-- The neutral `RistrettoPoint` encodes to 32 zero bytes. -/
private theorem ristretto_encode_zero :
    Ristretto255.encode (0 : RistrettoPoint) = List.replicate 32 0 := by
  change Ristretto255.encode (quotientMk 0) = List.replicate 32 0
  rw [encode_quotientMk_of_represents extZero_represents]
  decide +kernel

/-- Any `RistrettoPoint` whose canonical encoding differs from `0x00^32` is nonzero. -/
private theorem ristretto_ne_zero_of_encode_ne {x : RistrettoPoint} {bs : List Byte}
    (hx : Ristretto255.encode x = bs) (hne : bs ≠ List.replicate 32 0) : x ≠ 0 :=
  fun h0 => hne (hx.symm.trans (h0 ▸ ristretto_encode_zero))

/-- Synthetic test-harness `CPaceParams` over `RistrettoPoint`, `ell25519`, and
`SHA2.sha512Bytes` using a non-standard hash-to-scalar stand-in `mapToGroup bs := H(bs) • G`
(NOT `draft-irtf-cfrg-cpace` Section 8.3 / RFC 9496 `from_uniform_bytes` Elligator2). End-to-end
Section 4 outputs (`e2e*`) are synthetic test-harness values rather than official
`CPaceRistretto255` wire vectors; the official Appendix B.3 DH/ISK tests in Section 2 bypass
`mapToGroup` by decoding the published RFC 9496 generator `g` directly via `Ristretto255.decode`.
-/
private def cpaceR255ScalarMapParams : CPaceParams ell25519 RistrettoPoint where
  dsi := asciiBytes "CPaceRistretto255"
  sInBytes := 128
  mapToGroup bs := (bytesToNatLE (SHA2.sha512Bytes bs) : ZMod ell25519) • Ristretto255.generator
  encode := Ristretto255.encode
  encodeShared := Ristretto255.encode
  decode := Ristretto255.decode
  decode_encode := Ristretto255.decode_encode
  hashISK := SHA2.sha512Bytes

/-- Compute `calcGenerator cpaceR255ScalarMapParams inp` from its reduced hash-to-scalar
`s < ell25519`. -/
private theorem cpaceR255_calcGenerator_eq {inp : CPaceInputs} {s : ℕ} (hs : s < ell25519)
    (h : bytesToNatLE (SHA2.sha512Bytes (generatorString cpaceR255ScalarMapParams.dsi
      inp.prs inp.ci inp.sid cpaceR255ScalarMapParams.sInBytes)) % ell25519 = s) :
    calcGenerator cpaceR255ScalarMapParams inp = (s : ZMod ell25519) • Ristretto255.generator := by
  have hcast :
      (bytesToNatLE (SHA2.sha512Bytes (generatorString cpaceR255ScalarMapParams.dsi
        inp.prs inp.ci inp.sid cpaceR255ScalarMapParams.sInBytes)) : ZMod ell25519) =
      (s : ZMod ell25519) :=
    (ZMod.natCast_eq_natCast_iff' _ _ ell25519).mpr (by rw [Nat.mod_eq_of_lt hs]; exact h)
  change _ • Ristretto255.generator = _
  rw [hcast]

/-- Compute `publicShare cpaceR255ScalarMapParams inp u` from `calcGenerator = s • G` and
`u = a`. -/
private theorem cpaceR255_publicShare_eq {inp : CPaceInputs} {u : (ZMod ell25519)ˣ} {s a : ℕ}
    (hGen : calcGenerator cpaceR255ScalarMapParams inp =
      (s : ZMod ell25519) • Ristretto255.generator)
    (hu : (u : ZMod ell25519) = (a : ZMod ell25519)) {bs : List Byte}
    (hchk : natToBytesLE 32
      (encodeExtNat (extScalarMulBits 253 ((a * s) % ell25519) extBasePoint)) = bs) :
    publicShare cpaceR255ScalarMapParams inp u = bs := by
  rw [publicShare, publicShareGroup, hGen]
  change Ristretto255.encode ((u : ZMod ell25519) • _) = bs
  rw [hu, smul_smul, ← Nat.cast_mul]
  exact ristretto_encode_gen_smul hchk

/-- Compute `Ristretto255.encode ((u * v) • calcGenerator cpaceR255ScalarMapParams inp)` from
`calcGenerator = s • G`, `u = a`, and `v = b`. -/
private theorem cpaceR255_sharedKey_eq {inp : CPaceInputs} {u v : (ZMod ell25519)ˣ} {s a b : ℕ}
    (hGen : calcGenerator cpaceR255ScalarMapParams inp =
      (s : ZMod ell25519) • Ristretto255.generator)
    (hu : (u : ZMod ell25519) = (a : ZMod ell25519))
    (hv : (v : ZMod ell25519) = (b : ZMod ell25519)) {bs : List Byte}
    (hchk : natToBytesLE 32
      (encodeExtNat (extScalarMulBits 253 ((a * b * s) % ell25519) extBasePoint)) = bs) :
    cpaceR255ScalarMapParams.encodeShared
      ((u * v) • calcGenerator cpaceR255ScalarMapParams inp) = bs := by
  rw [hGen]
  change Ristretto255.encode (((u : ZMod ell25519) * (v : ZMod ell25519)) • _) = bs
  rw [hu, hv, smul_smul, ← Nat.cast_mul, ← Nat.cast_mul]
  exact ristretto_encode_gen_smul hchk

/-- Any `CPaceInputs` whose `publicShare` differs from `0x00^32` has nonzero `calcGenerator`. -/
private theorem cpaceR255_calcGenerator_ne_zero {inp : CPaceInputs} {u : (ZMod ell25519)ˣ}
    {bs : List Byte} (hShare : publicShare cpaceR255ScalarMapParams inp u = bs)
    (hne : bs ≠ List.replicate 32 0) : calcGenerator cpaceR255ScalarMapParams inp ≠ 0 := fun h0 =>
  hne (by
    rw [← hShare, publicShare, publicShareGroup, h0, Units.smul_def, smul_zero]
    exact ristretto_encode_zero)

/-! ### 2. Official `draft-irtf-cfrg-cpace` Appendix B.3 (`CPaceRistretto255` + SHA-512) -/

private def r255Ci : List Byte :=
  [0x0b] ++ asciiBytes "A_initiator" ++ [0x0b] ++ asciiBytes "B_responder"

private def r255Sid : List Byte :=
  [0x7e, 0x4b, 0x47, 0x91, 0xd6, 0xa8, 0xef, 0x01, 0x9b, 0x93, 0x6c, 0x79, 0xfb, 0x7f, 0x2c, 0x57]
private def r255GenHash : List Byte :=
  [0xda, 0x6d, 0x3d, 0xdc, 0x88, 0x02, 0xfc, 0xa9, 0x05, 0x87, 0x55, 0xff, 0xd3, 0xeb, 0xde, 0x08,
   0xa9, 0xc2, 0xc7, 0x49, 0x45, 0x90, 0x1a, 0x25, 0x84, 0x82, 0xa2, 0x88, 0xb6, 0x66, 0x3a, 0xf0,
   0x6b, 0xf6, 0x45, 0xc9, 0x3c, 0xd1, 0xc5, 0x15, 0x12, 0x30, 0x71, 0x99, 0xc8, 0x0e, 0x84, 0x90,
   0x89, 0x16, 0xd9, 0x83, 0xb3, 0x4a, 0xf7, 0x72, 0x05, 0xf9, 0x08, 0x51, 0xa6, 0x57, 0xee, 0x27]
private def r255GBytes : List Byte :=
  [0x22, 0x2b, 0x6b, 0x19, 0x5f, 0xe8, 0x4b, 0x16, 0x52, 0xba, 0xdb, 0x6f, 0x6a, 0x3a, 0xe3, 0xd2,
   0x43, 0x41, 0xe7, 0x30, 0x69, 0x67, 0xf0, 0xb8, 0x11, 0x5b, 0x40, 0xd5, 0x69, 0x8c, 0x7e, 0x56]
private def r255YaBytes : List Byte :=
  [0xd6, 0xba, 0xc4, 0x80, 0xf2, 0xc3, 0x86, 0xc3, 0x94, 0xef, 0xc7, 0xc4, 0x7a, 0xdb, 0x99, 0x25,
   0xdc, 0xd2, 0x63, 0x0b, 0x64, 0xf2, 0x40, 0xc5, 0x0f, 0x8d, 0x0e, 0xec, 0x48, 0x2b, 0x91, 0x57]
private def r255YbBytes : List Byte :=
  [0x3e, 0xa7, 0xe0, 0xb1, 0x95, 0x60, 0xd7, 0xc0, 0xb0, 0xf5, 0x73, 0x4f, 0x63, 0xb9, 0x55, 0x28,
   0x6d, 0xfa, 0x82, 0x32, 0xb5, 0xeb, 0xe6, 0x33, 0x24, 0xe2, 0xd9, 0xe7, 0x43, 0x3f, 0x72, 0x58]
private def r255KBytes : List Byte :=
  [0x80, 0xb6, 0x9a, 0x8a, 0x76, 0x45, 0x7a, 0xb6, 0xa4, 0xd7, 0xf8, 0x87, 0xa4, 0xbf, 0x6b, 0x55,
   0xa2, 0xf8, 0x0a, 0xc1, 0x9c, 0x33, 0x3f, 0x91, 0x7a, 0x05, 0xfc, 0x98, 0x87, 0xc8, 0xb4, 0x0f]
private def r255IskIR : List Byte :=
  [0xb6, 0x9e, 0xff, 0xbf, 0x61, 0xb5, 0x1d, 0x56, 0x40, 0x1c, 0x0f, 0x65, 0x60, 0x1a, 0xbe, 0x42,
   0x8d, 0xe8, 0x20, 0x6f, 0xea, 0xaf, 0x0e, 0x32, 0x19, 0x88, 0x96, 0xdc, 0xae, 0x7b, 0x35, 0xcd,
   0x2b, 0x38, 0x95, 0x0a, 0x39, 0xdf, 0xd5, 0xd4, 0xa7, 0x91, 0x64, 0x61, 0x4c, 0x29, 0x84, 0xf7,
   0xda, 0xa4, 0x60, 0xb5, 0x88, 0xc1, 0xe8, 0x0c, 0x3f, 0xa2, 0x06, 0x8a, 0xf7, 0x90, 0x04, 0x47]
private def r255IskOC : List Byte :=
  [0x54, 0x41, 0x99, 0xd7, 0x1f, 0x62, 0xf8, 0xd9, 0xa1, 0xfe, 0xe5, 0x57, 0x27, 0xe2, 0x4f, 0xe4,
   0xa4, 0x58, 0x44, 0x59, 0x3c, 0x2b, 0x60, 0x13, 0xc4, 0xfa, 0x39, 0x69, 0xd0, 0xe5, 0xde, 0xbb,
   0x22, 0x44, 0x67, 0x5c, 0x0b, 0x43, 0x39, 0x7c, 0xbb, 0x68, 0xd3, 0x42, 0xb0, 0x1f, 0xc0, 0xf9,
   0x8f, 0xc9, 0x61, 0x46, 0x9a, 0x25, 0x13, 0x4d, 0xe9, 0xf0, 0xf8, 0x13, 0xc1, 0xa5, 0x74, 0x76]

private def r255YaNat : ℕ := 0x86d97f04f3fd5fa77eaa5021fb6eba5fd0d06dc94ef8a2599569e0a70233dda
private def r255YaInvNat : ℕ := 0x50ae173b842ab079a9a2653c7845334ded13580ed05cbad1eb0945e4a39d90c
private def r255YbNat : ℕ := 0xdb800d9629794e23514658459ed7885f32063df693dd86253c31847456b31d2
private def r255YbInvNat : ℕ := 0x16f2ca0e0a7543ed09d4017674621a74a6e991216d1a7b80f447c89119d6605

private def r255YaUnit : (ZMod ell25519)ˣ :=
  mkEllUnit r255YaNat r255YaInvNat (by decide +kernel) (by decide +kernel)
private def r255YbUnit : (ZMod ell25519)ˣ :=
  mkEllUnit r255YbNat r255YbInvNat (by decide +kernel) (by decide +kernel)

private def r255GxNat : ℕ := 0x1ad3bb0ef04b718bdc081962fafe7038cf5a2fe55fa81d9219f9449700b326ce
private def r255GyNat : ℕ := 0x6f8ad0eff8fa62f51f0b30ee3e874167620bc7d6f79f82cabbb413271b6a4f00
private def r255GSqrtNat : ℕ := 0x2f33220e0e1b65ff6e1f84cdef52ad87fc770981658cadea5489db779df3758a

private def r255GPoint : Ed25519Point :=
  ⟨(r255GxNat : Curve25519.Fp25519), (r255GyNat : Curve25519.Fp25519), by
    simp only [Equation, d25519]
    have hcast : ((r255GyNat ^ 2 : ℕ) : Curve25519.Fp25519) =
        ((r255GxNat ^ 2 + 1 +
          d25519Nat * r255GxNat ^ 2 * r255GyNat ^ 2 : ℕ) : Curve25519.Fp25519) :=
      (Curve25519.natCast_fp25519_eq_iff _ _).mpr (by decide +kernel)
    push_cast at hcast
    linear_combination hcast⟩

private def r255GEven : evenSubgroup :=
  ⟨r255GPoint, (mem_evenSubgroup_iff_isSquare r255GPoint).mpr
    ⟨(r255GSqrtNat : Curve25519.Fp25519), by
    have hcast : ((r255GSqrtNat * r255GSqrtNat + r255GyNat ^ 2 : ℕ) : Curve25519.Fp25519) =
        ((1 : ℕ) : Curve25519.Fp25519) :=
      (Curve25519.natCast_fp25519_eq_iff _ _).mpr (by decide +kernel)
    push_cast at hcast
    simp only [r255GPoint]
    linear_combination -hcast⟩⟩

private def r255GExt : ExtPoint := ⟨r255GxNat, r255GyNat, 1, Curve25519.fpMul r255GxNat r255GyNat⟩

private theorem r255GExt_represents : r255GExt.Represents r255GEven.val := by
  have hx : (r255GxNat : Curve25519.Fp25519).val = r255GxNat := ZMod.val_natCast_of_lt (by decide)
  have hy : (r255GyNat : Curve25519.Fp25519).val = r255GyNat := ZMod.val_natCast_of_lt (by decide)
  have heq : extOfAffine r255GEven.val = r255GExt := by
    simp only [extOfAffine, r255GExt, r255GEven, r255GPoint, hx, hy]
  exact heq ▸ extOfAffine_represents _

/-- Official `draft-irtf-cfrg-cpace` Appendix B.3 (`CPaceRistretto255`, locator not verified):
`zpadLen = 100`, 170-byte `generatorString`, 64-byte SHA-512 hash result, and exact IR/OC
transcript and `iskInput` framing lengths and SHA-512 `ISK` digests. -/
theorem cpace_ristretto255_b3_generator_and_transcripts :
    let dsi := asciiBytes "CPaceRistretto255"
    let gs := generatorString dsi (asciiBytes "Password") r255Ci r255Sid 128
    let trIR := transcriptIR r255YaBytes (asciiBytes "ADa") r255YbBytes (asciiBytes "ADb")
    let trOC := transcriptOC r255YaBytes (asciiBytes "ADa") r255YbBytes (asciiBytes "ADb")
    zpadLen dsi (asciiBytes "Password") 128 = 100 ∧
      gs.length = 170 ∧
      SHA2.sha512Bytes gs = r255GenHash ∧
      trIR.length = 74 ∧
      (iskInput dsi r255Sid r255KBytes trIR).length = 146 ∧
      trOC.length = 76 ∧
      (iskInput dsi r255Sid r255KBytes trOC).length = 148 ∧
      SHA2.sha512Bytes (iskInput dsi r255Sid r255KBytes trIR) = r255IskIR ∧
      SHA2.sha512Bytes (iskInput dsi r255Sid r255KBytes trOC) = r255IskOC := by
  decide +kernel

/-- Official `draft-irtf-cfrg-cpace` Appendix B.3 (`CPaceRistretto255`, locator not verified):
decodes the published generator `g` via `Ristretto255.decode`, verifies `Ya = encode (ya • g)`,
`Yb = encode (yb • g)`, both directions of `CPace.scalarMultVfy` producing `K`, and exact 64-byte
`CPace.finish` (IR) and `CPace.finishSymmetric` (OC) `ISK` outputs through
`cpaceR255ScalarMapParams` (bypassing `mapToGroup`). -/
theorem cpace_ristretto255_b3_official_dh_and_isk :
    let g : RistrettoPoint := quotientMk r255GEven
    let stA : InitState ell25519 := ⟨r255YaUnit, ⟨r255YaBytes, asciiBytes "ADa"⟩⟩
    let stB : InitState ell25519 := ⟨r255YbUnit, ⟨r255YbBytes, asciiBytes "ADb"⟩⟩
    Ristretto255.decode r255GBytes = some g ∧
      Ristretto255.encode (r255YaUnit • g) = r255YaBytes ∧
      Ristretto255.encode (r255YbUnit • g) = r255YbBytes ∧
      scalarMultVfy cpaceR255ScalarMapParams r255YaUnit r255YbBytes = some r255KBytes ∧
      scalarMultVfy cpaceR255ScalarMapParams r255YbUnit r255YaBytes = some r255KBytes ∧
      finish cpaceR255ScalarMapParams stA r255Sid stB.msg = some r255IskIR ∧
      finishSymmetric cpaceR255ScalarMapParams stA r255Sid stB.msg = some r255IskOC ∧
      finishSymmetric cpaceR255ScalarMapParams stB r255Sid stA.msg = some r255IskOC := by
  intro g stA stB
  have hgEnc : Ristretto255.encode g = r255GBytes := by
    rw [encode_quotientMk_of_represents r255GExt_represents]
    decide +kernel
  have hgDec : Ristretto255.decode r255GBytes = some g := by
    rw [← hgEnc, Ristretto255.decode_encode]
  have hYa : Ristretto255.encode (r255YaUnit • g) = r255YaBytes :=
    ristretto_encode_zmod_smul r255GExt_represents (by decide) (by decide +kernel)
  have hYb : Ristretto255.encode (r255YbUnit • g) = r255YbBytes :=
    ristretto_encode_zmod_smul r255GExt_represents (by decide) (by decide +kernel)
  have hKmul : ((r255YaNat * r255YbNat : ℕ) : ZMod ell25519) =
      ((811192766331491637114669451409882728653071141761778056866058096972902964488 : ℕ) :
        ZMod ell25519) :=
    (ZMod.natCast_eq_natCast_iff' _ _ ell25519).mpr (by decide +kernel)
  have hK : Ristretto255.encode ((r255YaUnit * r255YbUnit) • g) = r255KBytes := by
    change Ristretto255.encode (((r255YaNat : ZMod ell25519) * (r255YbNat : ZMod ell25519)) • g) =
      r255KBytes
    rw [← Nat.cast_mul, hKmul]
    exact ristretto_encode_zmod_smul r255GExt_represents (by decide) (by decide +kernel)
  have hYaNe : r255YaUnit • g ≠ 0 := ristretto_ne_zero_of_encode_ne hYa (by decide)
  have hYbNe : r255YbUnit • g ≠ 0 := ristretto_ne_zero_of_encode_ne hYb (by decide)
  have hVfyA : scalarMultVfy cpaceR255ScalarMapParams r255YaUnit r255YbBytes = some r255KBytes := by
    rw [← hYb]
    exact (scalarMultVfy_encode_of_ne_zero cpaceR255ScalarMapParams r255YaUnit hYbNe).trans (by
      rw [← mul_smul]; exact congrArg some hK)
  have hVfyB : scalarMultVfy cpaceR255ScalarMapParams r255YbUnit r255YaBytes = some r255KBytes := by
    rw [← hYa]
    exact (scalarMultVfy_encode_of_ne_zero cpaceR255ScalarMapParams r255YbUnit hYaNe).trans (by
      rw [← mul_smul, mul_comm]; exact congrArg some hK)
  have hHashIR : cpaceR255ScalarMapParams.hashISK
      (iskInput cpaceR255ScalarMapParams.dsi r255Sid r255KBytes
        (transcriptIR r255YaBytes (asciiBytes "ADa") r255YbBytes (asciiBytes "ADb"))) =
      r255IskIR := by
    decide +kernel
  have hHashOC : cpaceR255ScalarMapParams.hashISK
      (iskInput cpaceR255ScalarMapParams.dsi r255Sid r255KBytes
        (transcriptOC r255YaBytes (asciiBytes "ADa") r255YbBytes (asciiBytes "ADb"))) =
      r255IskOC := by
    decide +kernel
  refine ⟨hgDec, hYa, hYb, hVfyA, hVfyB, ?_, ?_, ?_⟩
  · rw [finish, hVfyA, Option.map_some, hHashIR]
  · rw [finishSymmetric, hVfyA, Option.map_some, hHashOC]
  · rw [finishSymmetric, hVfyB, Option.map_some, transcriptOC_comm, hHashOC]

/-! ### 3. Official `draft-irtf-cfrg-cpace` Appendix B.5 (`CPaceP256_XMD:SHA-256_SSWU_NU_`) -/

private def p256Sid : List Byte :=
  [0x34, 0xb3, 0x64, 0x54, 0xca, 0xb2, 0xe7, 0x84, 0x2c, 0x38, 0x9f, 0x7d, 0x88, 0xec, 0xb7, 0xdf]
private def p256GBytes : List Byte :=
  [0x04, 0x39, 0xbf, 0xf2, 0xb0, 0x51, 0x70, 0x15, 0x94, 0xd3, 0xe9, 0xc7, 0xe9, 0x3b, 0xe9, 0x21,
   0x3a, 0xf1, 0x5d, 0xb4, 0x22, 0x14, 0xdf, 0xc4, 0xf7, 0xee, 0x92, 0x9a, 0x66, 0x97, 0xf7, 0x74,
   0xd7, 0xba, 0x5f, 0xb2, 0x89, 0xb9, 0x82, 0x39, 0x9e, 0x4a, 0xcd, 0x28, 0x1a, 0x98, 0x8b, 0xf0,
   0x58, 0xea, 0x7f, 0xf6, 0xd7, 0xff, 0x34, 0xfd, 0xb7, 0x21, 0x57, 0xbb, 0x46, 0x4f, 0xf4, 0xaf,
   0x87]
private def p256YaBytes : List Byte :=
  [0x04, 0xcf, 0x55, 0xf0, 0xa5, 0x3a, 0x1b, 0x4c, 0x43, 0x00, 0x2e, 0x1b, 0xe8, 0x17, 0x1f, 0x42,
   0x73, 0x7c, 0xf2, 0x0b, 0x7c, 0xd6, 0x17, 0x7b, 0x90, 0x1e, 0xf9, 0x62, 0xc2, 0xe2, 0xd4, 0x86,
   0xb2, 0xf7, 0x38, 0x26, 0x3c, 0x6d, 0xa5, 0xaa, 0x90, 0x2f, 0xe1, 0x85, 0xae, 0x2c, 0xda, 0x58,
   0x7d, 0xf8, 0xd2, 0x7a, 0x16, 0xfc, 0x19, 0xc3, 0x2a, 0x7b, 0x31, 0xaa, 0xb0, 0x97, 0x91, 0x97,
   0x36]
private def p256YbBytes : List Byte :=
  [0x04, 0x6f, 0x53, 0x8f, 0x9b, 0x8e, 0xb4, 0xe6, 0x28, 0xbc, 0xac, 0xe0, 0xfb, 0xba, 0x7d, 0x36,
   0xfe, 0xa4, 0x4e, 0x98, 0x33, 0x4d, 0x23, 0x3c, 0x22, 0x10, 0x1a, 0x2f, 0x28, 0xeb, 0x3a, 0xfc,
   0x1a, 0x61, 0xb2, 0xbd, 0x14, 0xc0, 0xf1, 0x1b, 0x22, 0x2b, 0x5e, 0xa3, 0x4d, 0xf7, 0x75, 0x6d,
   0x10, 0x4e, 0x2b, 0x5d, 0xa0, 0x9c, 0x9e, 0x8f, 0xfa, 0x33, 0x0c, 0x15, 0x0f, 0x47, 0xe8, 0x4c,
   0xef]
private def p256KBytes : List Byte :=
  [0x9d, 0xd1, 0x52, 0xb6, 0x87, 0xde, 0xd1, 0xe0, 0x71, 0xcc, 0x06, 0x25, 0xbd, 0x1f, 0xff, 0xf4,
   0xc4, 0xcc, 0xd7, 0xd7, 0x7c, 0xb4, 0x98, 0x7c, 0x7d, 0x1e, 0x4e, 0xcb, 0x3a, 0x0d, 0xb8, 0x12]
private def p256IskIR : List Byte :=
  [0xd6, 0x77, 0x04, 0xf1, 0xc6, 0x9b, 0x85, 0x73, 0x6f, 0x27, 0x3e, 0x73, 0x19, 0x8a, 0x79, 0xfe,
   0x5e, 0x4f, 0x60, 0xcb, 0x40, 0x5e, 0x32, 0xf7, 0x08, 0xe0, 0xaf, 0xf5, 0xfd, 0xb5, 0xf9, 0xdb]
private def p256IskOC : List Byte :=
  [0x72, 0x4f, 0xfa, 0x2d, 0xe3, 0x68, 0x5f, 0x12, 0xa1, 0x0b, 0xb2, 0xeb, 0x01, 0x3c, 0xb6, 0xc0,
   0x37, 0x8a, 0xce, 0xf4, 0x0b, 0x78, 0xf5, 0xb2, 0x1d, 0xbd, 0x69, 0xf7, 0x24, 0x78, 0xe3, 0x2b]

private def p256U0 : ℕ := 0x8997726b39e9ce1a567653fc59e496e16d052ea64bd24eb118e27de12283cc37
private def p256Gx : ℕ := 0x39bff2b051701594d3e9c7e93be9213af15db42214dfc4f7ee929a6697f774d7
private def p256Gy : ℕ := 0xba5fb289b982399e4acd281a988bf058ea7ff6d7ff34fdb72157bb464ff4af87
private def p256YaNat : ℕ := 0x37574cfbf1b95ff6a8e2d7be462d4d01e6dde2618f34f4de9df869b24f532c5d
private def p256YbNat : ℕ := 0xe5672fc9eb4e721f41d80181ec4c9fd9886668acc48024d33c82bb102aecba52
private def p256Yax : ℕ := 0xcf55f0a53a1b4c43002e1be8171f42737cf20b7cd6177b901ef962c2e2d486b2
private def p256Yay : ℕ := 0xf738263c6da5aa902fe185ae2cda587df8d27a16fc19c32a7b31aab097919736
private def p256Ybx : ℕ := 0x6f538f9b8eb4e628bcace0fbba7d36fea44e98334d233c22101a2f28eb3afc1a
private def p256Yby : ℕ := 0x61b2bd14c0f11b222b5ea34df7756d104e2b5da09c9e8ffa330c150f47e84cef
private def p256Kx : ℕ := 0x9dd152b687ded1e071cc0625bd1ffff4c4ccd7d77cb4987c7d1e4ecb3a0db812
private def p256Ky : ℕ := 0x12c557090eb74b61836c349003db82882e804a85827688534168c09bb6dc55f2

/-- Compute `P256.encodeUncompressed P` from `P256.toRaw P = some ⟨x, y⟩`. -/
private theorem p256_encodeUncompressed_of_toRaw {P : P256.P256Point} {x y : ℕ}
    (h : P256.toRaw P = some ⟨x, y⟩) :
    P256.encodeUncompressed P =
      0x04 :: ((natToFixedBytesBE 32 x).toList ++ (natToFixedBytesBE 32 y).toList) := by
  cases P with
  | zero => cases h
  | some px py hns =>
    simp only [P256.toRaw, ShortWeierstrassRaw.toRaw_some, Option.some.injEq,
      ShortWeierstrassRaw.RawAffine.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl

/-- Compute `P256.toRaw (k • P)` via `P256.rawSmulAux 256` and `decide +kernel`. -/
private theorem p256_rawSmul_toRaw {k : ℕ} (hk : k < 2 ^ 256) {P : P256.P256Point}
    {px py rx ry : ℕ} (hP : P256.toRaw P = some ⟨px, py⟩)
    (hchk : P256.rawSmulAux 256 k (some ⟨px, py⟩) none = some ⟨rx, ry⟩) :
    P256.toRaw (k • P) = some ⟨rx, ry⟩ := by
  have h := P256.rawSmulAux_toRaw 256 k P 0 hk
  rw [zero_add, hP, show P256.toRaw 0 = none from ShortWeierstrassRaw.toRaw_zero ZMod.val] at h
  exact h.symm.trans hchk

private abbrev p256B5G : P256.P256Point := HashToCurve.mapToCurveSimpleSWUP256 (p256U0 : P256.Fp256)
private theorem p256_b5_g_raw : P256.toRaw p256B5G = some ⟨p256Gx, p256Gy⟩ := by
  rw [HashToCurve.toRaw_mapToCurveSimpleSWUP256, ZMod.val_natCast_of_lt (by decide)]
  exact congrArg some (by decide +kernel)
private theorem p256_b5_ya_raw : P256.toRaw (p256YaNat • p256B5G) = some ⟨p256Yax, p256Yay⟩ :=
  p256_rawSmul_toRaw (by decide) p256_b5_g_raw (by decide +kernel)
private theorem p256_b5_yb_raw : P256.toRaw (p256YbNat • p256B5G) = some ⟨p256Ybx, p256Yby⟩ :=
  p256_rawSmul_toRaw (by decide) p256_b5_g_raw (by decide +kernel)
private theorem p256_b5_k_raw :
    P256.toRaw (p256YaNat • (p256YbNat • p256B5G)) = some ⟨p256Kx, p256Ky⟩ :=
  p256_rawSmul_toRaw (by decide) p256_b5_yb_raw (by decide +kernel)

/-- Official `draft-irtf-cfrg-cpace` Appendix B.5 (`CPaceP256_XMD:SHA-256_SSWU_NU_`, locator not
verified): exercises `generatorString`, `HashToCurve.p256HashToCurveSuite.encodeToCurve`, SEC 1
uncompressed `P256.encodeUncompressed`/`decodeSEC1`, P-256 scalar multiplications `Ya = ya • g`,
`Yb = yb • g`, and `K = ya • Yb`, big-endian x-coordinate extraction `FE2OSP(x(K))`, and exact
32-byte SHA-256 initiator–responder (`transcriptIR`) and symmetric (`transcriptOC`) `ISK`s. -/
theorem cpace_p256_b5_generator_dh_and_isk :
    let dsi := asciiBytes "CPaceP256_XMD:SHA-256_SSWU_NU_"
    let dst := asciiBytes "CPaceP256_XMD:SHA-256_SSWU_NU__DST"
    let gs := generatorString dsi (asciiBytes "Password") r255Ci p256Sid 64
    let g := p256B5G
    zpadLen dsi (asciiBytes "Password") 64 = 23 ∧
      gs.length = 106 ∧
      (HashToCurve.p256HashToCurveSuite dst).encodeToCurve gs = some g ∧
      P256.encodeUncompressed g = p256GBytes ∧
      P256.decodeSEC1 p256GBytes = some g ∧
      P256.encodeUncompressed (p256YaNat • g) = p256YaBytes ∧
      P256.encodeUncompressed (p256YbNat • g) = p256YbBytes ∧
      P256.toRaw (p256YaNat • (p256YbNat • g)) = some ⟨p256Kx, p256Ky⟩ ∧
      (natToFixedBytesBE 32 p256Kx).toList = p256KBytes ∧
      SHA2.sha256Bytes (iskInput dsi p256Sid p256KBytes
        (transcriptIR p256YaBytes (asciiBytes "ADa") p256YbBytes (asciiBytes "ADb"))) =
        p256IskIR ∧
      SHA2.sha256Bytes (iskInput dsi p256Sid p256KBytes
        (transcriptOC p256YaBytes (asciiBytes "ADa") p256YbBytes (asciiBytes "ADb"))) =
        p256IskOC := by
  intro dsi dst gs g
  have hField : HashToCurve.hashToFieldPrime HashToCurve.expandMessageXmdSHA256 P256.p256P 48
      dst gs 1 = some [p256U0] := by decide +kernel
  have hEnc2C : (HashToCurve.p256HashToCurveSuite dst).encodeToCurve gs = some g :=
    congrArg (fun x => match x with
        | some [u0] => some (HashToCurve.mapToCurveSimpleSWUP256 u0)
        | _ => none)
      (congrArg (Option.map (List.map Nat.cast)) hField)
  have hGEnc : P256.encodeUncompressed g = p256GBytes := by
    rw [p256_encodeUncompressed_of_toRaw p256_b5_g_raw]; decide +kernel
  have hYaEnc : P256.encodeUncompressed (p256YaNat • g) = p256YaBytes := by
    rw [p256_encodeUncompressed_of_toRaw p256_b5_ya_raw]; decide +kernel
  have hYbEnc : P256.encodeUncompressed (p256YbNat • g) = p256YbBytes := by
    rw [p256_encodeUncompressed_of_toRaw p256_b5_yb_raw]; decide +kernel
  exact ⟨by decide, by decide, hEnc2C, hGEnc,
    by rw [← hGEnc, P256.decodeSEC1_encodeUncompressed], hYaEnc, hYbEnc, p256_b5_k_raw,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ### 4. End-to-end `CPace.Spec` & PQ-PAKE wrapper checks (synthetic scalar-map harness) -/

private def e2eScGood : ℕ := 0x50dd3f7e04938839fba5d6eb8d9fb8e4a04c0cfdfdb7310496914868308beae
private def e2eScW : ℕ := 0xd3e4d1eac14f24d9da3f323b0b739ba9da9ead7f93eede61586369bbbef5ba9
private def e2eScBad : ℕ := 0xee35d3dcafb8b6be502edc4c16b45b019445c0fb56fde17ce23c8d337b440d6

private def e2eYa1 : List Byte :=
  [0x6a, 0x49, 0x3d, 0x2e, 0x5f, 0xcd, 0x2f, 0x9c, 0x05, 0x91, 0xf1, 0x3c, 0xa0, 0x54, 0xc7, 0xb5,
   0xf7, 0x07, 0x66, 0x1a, 0xee, 0x60, 0x0f, 0x0b, 0x5a, 0xc7, 0x71, 0x8e, 0x9a, 0x46, 0xc2, 0x1b]
private def e2eYb1 : List Byte :=
  [0xda, 0x9d, 0x79, 0x42, 0xc4, 0xf2, 0x9e, 0xd1, 0x6b, 0x33, 0x6b, 0x96, 0xe6, 0xa2, 0x1a, 0xde,
   0xe8, 0x0b, 0x47, 0x75, 0x20, 0x9a, 0x99, 0x3b, 0x94, 0x9e, 0xfa, 0x06, 0xd9, 0x10, 0x30, 0x40]
private def e2eK1 : List Byte :=
  [0x70, 0xdc, 0xa6, 0x40, 0xb1, 0x1e, 0xc4, 0x62, 0xe2, 0x2d, 0xfb, 0x35, 0x82, 0x41, 0x12, 0xb2,
   0x75, 0x3f, 0x54, 0x1c, 0x9a, 0x4d, 0x65, 0x05, 0xb1, 0x1d, 0xf6, 0xad, 0xe4, 0x85, 0x93, 0x4d]
private def e2eIsk1IR : List Byte :=
  [0x6b, 0xb6, 0xb1, 0xb7, 0xea, 0xde, 0x3f, 0xd5, 0x5a, 0x1d, 0xab, 0x65, 0x57, 0x85, 0x5d, 0xef,
   0x87, 0xc2, 0x49, 0x38, 0xb3, 0x99, 0x12, 0x79, 0x56, 0xcb, 0xd9, 0x16, 0xf1, 0x24, 0x13, 0xcc,
   0x4b, 0x8b, 0xe7, 0xf1, 0xaf, 0x60, 0xcb, 0xa2, 0x49, 0x0b, 0x63, 0x1a, 0x27, 0x88, 0x15, 0xaa,
   0x87, 0x78, 0xa6, 0x4f, 0xf2, 0x16, 0xb4, 0x29, 0x6b, 0xb9, 0x18, 0x1a, 0xcc, 0xb5, 0xe2, 0x5a]
private def e2eIsk1OC : List Byte :=
  [0x20, 0x1f, 0xaf, 0x3b, 0xf2, 0x03, 0x2a, 0xbf, 0xcb, 0x2c, 0x89, 0x88, 0xd3, 0x6e, 0xe8, 0x65,
   0xa6, 0x9c, 0xaa, 0xd6, 0x49, 0xba, 0x33, 0x9c, 0x28, 0x64, 0x8a, 0x4d, 0x70, 0x9b, 0xa5, 0x4c,
   0xbc, 0x28, 0x09, 0x99, 0xab, 0xf2, 0xa9, 0xfc, 0xd7, 0x27, 0x67, 0x67, 0x0a, 0x2e, 0x09, 0xd3,
   0x06, 0xc7, 0xbf, 0xb2, 0x28, 0x74, 0x52, 0xd8, 0x22, 0xf1, 0xeb, 0x49, 0x60, 0x1a, 0xff, 0x95]
private def e2eYbBad : List Byte :=
  [0xbc, 0xa2, 0xae, 0x2d, 0x92, 0xea, 0x41, 0xf3, 0x9f, 0xe5, 0x0d, 0x4b, 0x21, 0xe9, 0x20, 0x51,
   0x17, 0xfa, 0x62, 0x7b, 0xc4, 0xd4, 0x77, 0x0d, 0xe3, 0x86, 0x95, 0x8a, 0x94, 0x33, 0x2b, 0x05]
private def e2eKBad : List Byte :=
  [0x88, 0xd0, 0xbb, 0x2d, 0x6e, 0xb9, 0xfa, 0x14, 0x3c, 0xce, 0x36, 0x4b, 0x34, 0xce, 0xe1, 0x50,
   0xd0, 0x59, 0x3a, 0x6b, 0x02, 0xff, 0xbc, 0x36, 0x58, 0xb9, 0xff, 0x08, 0xb5, 0x78, 0x89, 0x25]
private def e2eIskRespBad : List Byte :=
  [0xc6, 0x62, 0x7b, 0x27, 0x21, 0x0e, 0xc8, 0xa9, 0x9b, 0x69, 0xc5, 0x8b, 0x24, 0x2e, 0x90, 0xb2,
   0x4d, 0xea, 0xaf, 0x48, 0x99, 0xc4, 0x01, 0xee, 0x7d, 0xa5, 0x81, 0xe1, 0x3f, 0x9b, 0x93, 0x1c,
   0xeb, 0x34, 0x31, 0x8a, 0xfa, 0xfb, 0x2d, 0x58, 0x42, 0x66, 0xd7, 0xe4, 0x2c, 0xf2, 0xe2, 0x77,
   0xac, 0x4c, 0x70, 0x34, 0x8a, 0xae, 0xb5, 0xc1, 0x2d, 0xf8, 0x16, 0x8b, 0x6d, 0x4f, 0xcc, 0x22]
private def e2eIskInitBad : List Byte :=
  [0x06, 0xb7, 0xb6, 0xe1, 0xcd, 0x2e, 0xf0, 0xa7, 0x9e, 0x6a, 0x48, 0xb6, 0x87, 0xa5, 0xd9, 0xc5,
   0x5c, 0x1c, 0x05, 0x14, 0xd8, 0x01, 0x48, 0xa4, 0x4a, 0x99, 0x6e, 0xdc, 0x86, 0xa1, 0x05, 0x6a,
   0x87, 0x27, 0x2e, 0xa6, 0x61, 0x6e, 0xc0, 0xaf, 0xbf, 0x76, 0x38, 0xf3, 0xbf, 0x21, 0xa7, 0x4c,
   0x6a, 0x38, 0x94, 0x1a, 0x19, 0x53, 0xb8, 0xf6, 0x81, 0x40, 0x48, 0x2c, 0xb8, 0xda, 0x11, 0x86]
private def e2eYaW : List Byte :=
  [0xfc, 0xc6, 0xf0, 0xaf, 0x19, 0x29, 0x35, 0x46, 0x8a, 0xf2, 0x75, 0x60, 0x92, 0x13, 0xf4, 0x55,
   0x31, 0xd0, 0x0c, 0x08, 0xee, 0xaf, 0x87, 0xd3, 0xe7, 0x0b, 0x3f, 0x64, 0x08, 0x20, 0x30, 0x46]
private def e2eYbW : List Byte :=
  [0x2e, 0x2d, 0x0e, 0x93, 0x28, 0x0b, 0xa6, 0x3c, 0x23, 0x45, 0xb7, 0xad, 0xa3, 0xd6, 0x4a, 0xf8,
   0x74, 0x06, 0x8c, 0xb7, 0x1c, 0x5f, 0x4f, 0x90, 0x01, 0xf0, 0xf5, 0x0d, 0xaa, 0x21, 0x20, 0x0e]
private def e2eKW : List Byte :=
  [0xb2, 0xa2, 0x51, 0x33, 0x21, 0xf1, 0xee, 0x3a, 0x96, 0x4d, 0x5e, 0xa0, 0xdb, 0xf3, 0x33, 0xf3,
   0x53, 0xfd, 0xba, 0x04, 0x4b, 0xfe, 0xb5, 0x44, 0xe3, 0x42, 0xe6, 0xe6, 0x61, 0xf1, 0xac, 0x49]
private def e2eIskW : List Byte :=
  [0x03, 0x49, 0xf6, 0x2e, 0x61, 0xce, 0x73, 0x3f, 0x2b, 0x71, 0xa4, 0xf2, 0x0a, 0x8c, 0xa8, 0x9d,
   0x60, 0xc3, 0xf4, 0x69, 0xda, 0x37, 0x4c, 0xd9, 0xfc, 0x96, 0x7c, 0xe1, 0x94, 0x35, 0x00, 0x5d,
   0xf7, 0x3d, 0xce, 0x32, 0x67, 0x21, 0xf6, 0x7d, 0x97, 0xf3, 0x77, 0x3e, 0x8f, 0x89, 0x12, 0x98,
   0xdf, 0x5d, 0xda, 0x9b, 0xf4, 0x3d, 0x61, 0x90, 0xc9, 0x3b, 0xb1, 0x9e, 0x96, 0x62, 0x3e, 0x84]
private def e2eThW : List Byte :=
  [0x98, 0x1b, 0x9b, 0x8c, 0xb0, 0xfa, 0x35, 0x74, 0x91, 0x6b, 0x34, 0x55, 0x72, 0xe9, 0x1e, 0x24,
   0x42, 0x7c, 0x07, 0x18, 0x3b, 0x37, 0x35, 0x81, 0x2a, 0x77, 0xdf, 0x34, 0x5d, 0xf9, 0x73, 0x53,
   0x3d, 0xc8, 0x2a, 0xe1, 0xea, 0xe1, 0x73, 0x83, 0x35, 0x1f, 0x7e, 0xe2, 0xb1, 0x79, 0xd1, 0x7e,
   0xd1, 0x7c, 0xcf, 0xbb, 0x96, 0xde, 0x2e, 0x39, 0x64, 0xad, 0x63, 0x9d, 0x8a, 0xac, 0xf0, 0x94]

/-- Synthetic test-harness PQ-PAKE Appendix B Stage-1 `CPaceWrapperParams` over
`cpaceR255ScalarMapParams` and `SHA2.sha512Bytes` (inherits the non-standard `H(bs) • G` stand-in
`mapToGroup`, so Section 4 `e2e*` values are test-harness outputs rather than official
`CPaceRistretto255` wire vectors). -/
private def cpaceR255Wrapper : CPaceWrapperParams ell25519 RistrettoPoint where
  cpace := cpaceR255ScalarMapParams
  dst := asciiBytes "PQPAKE-CPaceRistretto255"
  transcriptHash pubCtx ya yb := SHA2.sha512Bytes (lvCat [asciiBytes "CPace", pubCtx, ya, yb])
private def e2eInpGood : CPaceInputs := ⟨asciiBytes "Password", r255Ci, r255Sid⟩

private theorem e2e_calcGenerator_good :
    calcGenerator cpaceR255ScalarMapParams e2eInpGood =
      (e2eScGood : ZMod ell25519) • Ristretto255.generator :=
  cpaceR255_calcGenerator_eq (by decide) (by decide +kernel)
private theorem e2e_publicShare_ya_good :
    publicShare cpaceR255ScalarMapParams e2eInpGood r255YaUnit = e2eYa1 :=
  cpaceR255_publicShare_eq e2e_calcGenerator_good rfl (by decide +kernel)

/-- End-to-end `CPace.Spec` initiator–responder (`initiate` → `respond` → `finish`) and symmetric
(`finishSymmetric`) key agreement on `cpaceR255ScalarMapParams`, which uses a synthetic
hash-to-scalar `H(bs) • G` stand-in `mapToGroup` (not RFC 9496 `from_uniform_bytes` Elligator2).
The resulting `e2e*` shares and `ISK`s are synthetic test-harness outputs rather than official
`CPaceRistretto255` wire vectors (confirming IR and OC transcripts produce distinct keys). -/
theorem cpace_ristretto255_end_to_end_ir_and_symmetric :
    let inp := e2eInpGood
    let ada := asciiBytes "ADa"
    let adb := asciiBytes "ADb"
    let stA := initiate cpaceR255ScalarMapParams inp ada r255YaUnit
    let stB := initiate cpaceR255ScalarMapParams inp adb r255YbUnit
    stA.msg.share = e2eYa1 ∧
      stB.msg.share = e2eYb1 ∧
      respond cpaceR255ScalarMapParams inp stA.msg adb r255YbUnit =
        some ⟨e2eIsk1IR, ⟨e2eYb1, adb⟩⟩ ∧
      finish cpaceR255ScalarMapParams stA inp.sid ⟨e2eYb1, adb⟩ = some e2eIsk1IR ∧
      finishSymmetric cpaceR255ScalarMapParams stA inp.sid stB.msg = some e2eIsk1OC ∧
      finishSymmetric cpaceR255ScalarMapParams stB inp.sid stA.msg = some e2eIsk1OC ∧
      e2eIsk1IR ≠ e2eIsk1OC := by
  intro inp ada adb stA stB
  have hYa : publicShare cpaceR255ScalarMapParams inp r255YaUnit = e2eYa1 := e2e_publicShare_ya_good
  have hYb : publicShare cpaceR255ScalarMapParams inp r255YbUnit = e2eYb1 :=
    cpaceR255_publicShare_eq e2e_calcGenerator_good rfl (by decide +kernel)
  have hK : cpaceR255ScalarMapParams.encodeShared
      ((r255YaUnit * r255YbUnit) • calcGenerator cpaceR255ScalarMapParams inp) = e2eK1 :=
    cpaceR255_sharedKey_eq e2e_calcGenerator_good rfl rfl (by decide +kernel)
  have hGNe : calcGenerator cpaceR255ScalarMapParams inp ≠ 0 :=
    cpaceR255_calcGenerator_ne_zero hYa (by decide)
  have hResp := respond_eq_some_of_ne_zero cpaceR255ScalarMapParams inp ada adb
    r255YaUnit r255YbUnit hGNe
  have hFin := finish_eq_some_of_ne_zero cpaceR255ScalarMapParams inp ada adb
    r255YaUnit r255YbUnit hGNe
  have hSymA := finishSymmetric_eq_some_of_ne_zero cpaceR255ScalarMapParams inp ada adb
    r255YaUnit r255YbUnit hGNe
  have hSymB := symmetric_key_agreement cpaceR255ScalarMapParams inp ada adb r255YaUnit r255YbUnit
  have hHashIR : cpaceR255ScalarMapParams.hashISK
      (iskInput cpaceR255ScalarMapParams.dsi inp.sid e2eK1
        (transcriptIR e2eYa1 ada e2eYb1 adb)) = e2eIsk1IR := by decide +kernel
  have hHashOC : cpaceR255ScalarMapParams.hashISK
      (iskInput cpaceR255ScalarMapParams.dsi inp.sid e2eK1
        (transcriptOC e2eYa1 ada e2eYb1 adb)) = e2eIsk1OC := by decide +kernel
  rw [hYa, hYb, hK, hHashIR] at hResp hFin
  rw [hYa, hYb, hK, hHashOC] at hSymA
  exact ⟨hYa, hYb, hResp, hFin, hSymA, hSymB.symm.trans hSymA, by decide⟩

/-- End-to-end PQ-PAKE Appendix B Stage-1 wrapper (`cpaceWrapperInit` → `cpaceWrapperRespond` →
`cpaceWrapperFinish`) key and transcript-hash agreement on `cpaceR255Wrapper` /
`cpaceR255ScalarMapParams`, which uses a synthetic hash-to-scalar `H(bs) • G` stand-in `mapToGroup`
(not RFC 9496 `from_uniform_bytes` Elligator2); `e2eYaW`, `e2eYbW`, `e2eIskW`, and `e2eThW` are
synthetic test-harness outputs rather than official `CPaceRistretto255` wire vectors. -/
theorem cpace_ristretto255_pqpake_wrapper_agreement :
    let prs := asciiBytes "Password"
    let stW := cpaceWrapperInit cpaceR255Wrapper prs r255Sid r255Ci r255YaUnit
    stW.ya = e2eYaW ∧
      cpaceWrapperRespond cpaceR255Wrapper prs r255Sid r255Ci stW.ya r255YbUnit =
        some ⟨e2eIskW, e2eYbW, e2eThW⟩ ∧
      cpaceWrapperFinish cpaceR255Wrapper stW r255Sid e2eYbW = some ⟨e2eIskW, e2eThW⟩ := by
  intro prs stW
  let inpW : CPaceInputs := ⟨prs, cpaceR255Wrapper.dst ++ r255Ci, r255Sid⟩
  have hGenW : calcGenerator cpaceR255ScalarMapParams inpW =
      (e2eScW : ZMod ell25519) • Ristretto255.generator :=
    cpaceR255_calcGenerator_eq (by decide) (by decide +kernel)
  have hYaW : publicShare cpaceR255ScalarMapParams inpW r255YaUnit = e2eYaW :=
    cpaceR255_publicShare_eq hGenW rfl (by decide +kernel)
  have hYbW : publicShare cpaceR255ScalarMapParams inpW r255YbUnit = e2eYbW :=
    cpaceR255_publicShare_eq hGenW rfl (by decide +kernel)
  have hKW : cpaceR255ScalarMapParams.encodeShared
      ((r255YaUnit * r255YbUnit) • calcGenerator cpaceR255ScalarMapParams inpW) = e2eKW :=
    cpaceR255_sharedKey_eq hGenW rfl rfl (by decide +kernel)
  have hGWNe : calcGenerator cpaceR255ScalarMapParams inpW ≠ 0 :=
    cpaceR255_calcGenerator_ne_zero hYaW (by decide)
  have hIskW : cpaceR255ScalarMapParams.hashISK (iskInput cpaceR255ScalarMapParams.dsi r255Sid
      e2eKW (transcriptIR e2eYaW [] e2eYbW [])) = e2eIskW := by decide +kernel
  have hThW : cpaceR255Wrapper.transcriptHash r255Sid e2eYaW e2eYbW = e2eThW := by decide +kernel
  have hR := respond_eq_some_of_ne_zero cpaceR255ScalarMapParams inpW [] []
    r255YaUnit r255YbUnit hGWNe
  have hF := finish_eq_some_of_ne_zero cpaceR255ScalarMapParams inpW [] []
    r255YaUnit r255YbUnit hGWNe
  rw [hYaW, hYbW, hKW, hIskW] at hR hF
  refine ⟨hYaW, ?_, ?_⟩
  · rw [cpaceWrapperRespond]
    change (respond cpaceR255ScalarMapParams inpW
      (initiate cpaceR255ScalarMapParams inpW [] r255YaUnit).msg [] r255YbUnit).map _ = _
    rw [hR, Option.map_some, show stW.ya = e2eYaW from hYaW, hThW]
  · rw [cpaceWrapperFinish]
    change (finish cpaceR255ScalarMapParams
      (initiate cpaceR255ScalarMapParams inpW [] r255YaUnit) r255Sid ⟨e2eYbW, []⟩).map _ = _
    rw [hF, Option.map_some, show stW.ya = e2eYaW from hYaW, hThW]

/-- End-to-end `CPace.Spec` mismatched-password (`"Password"` vs. `"WrongPwd"`) key divergence on
`cpaceR255ScalarMapParams`, which uses a synthetic hash-to-scalar `H(bs) • G` stand-in `mapToGroup`
(not RFC 9496 `from_uniform_bytes` Elligator2); `e2eYbBad`, `e2eIskRespBad`, and `e2eIskInitBad`
are synthetic test-harness outputs rather than official `CPaceRistretto255` wire vectors. -/
theorem cpace_ristretto255_password_mismatch_divergence :
    let ada := asciiBytes "ADa"
    let adb := asciiBytes "ADb"
    let stGood := initiate cpaceR255ScalarMapParams e2eInpGood ada r255YaUnit
    let inpWrong : CPaceInputs := ⟨asciiBytes "WrongPwd", r255Ci, r255Sid⟩
    respond cpaceR255ScalarMapParams inpWrong stGood.msg adb r255YbUnit =
        some ⟨e2eIskRespBad, ⟨e2eYbBad, adb⟩⟩ ∧
      finish cpaceR255ScalarMapParams stGood r255Sid ⟨e2eYbBad, adb⟩ = some e2eIskInitBad ∧
      e2eIskRespBad ≠ e2eIskInitBad := by
  intro ada adb stGood inpWrong
  have hGenBad : calcGenerator cpaceR255ScalarMapParams inpWrong =
      (e2eScBad : ZMod ell25519) • Ristretto255.generator :=
    cpaceR255_calcGenerator_eq (by decide) (by decide +kernel)
  have hYaGood : publicShare cpaceR255ScalarMapParams e2eInpGood r255YaUnit = e2eYa1 :=
    e2e_publicShare_ya_good
  have hYbBad : publicShare cpaceR255ScalarMapParams inpWrong r255YbUnit = e2eYbBad :=
    cpaceR255_publicShare_eq hGenBad rfl (by decide +kernel)
  have hKGood : cpaceR255ScalarMapParams.encodeShared
      (r255YbUnit • publicShareGroup cpaceR255ScalarMapParams e2eInpGood r255YaUnit) = e2eK1 := by
    rw [publicShareGroup, ← mul_smul, mul_comm r255YbUnit r255YaUnit]
    exact cpaceR255_sharedKey_eq e2e_calcGenerator_good rfl rfl (by decide +kernel)
  have hKBad : cpaceR255ScalarMapParams.encodeShared
      (r255YaUnit • publicShareGroup cpaceR255ScalarMapParams inpWrong r255YbUnit) = e2eKBad := by
    rw [publicShareGroup, ← mul_smul]
    exact cpaceR255_sharedKey_eq hGenBad rfl rfl (by decide +kernel)
  have hYaGoodNe : publicShareGroup cpaceR255ScalarMapParams e2eInpGood r255YaUnit ≠ 0 :=
    ristretto_ne_zero_of_encode_ne hYaGood (by decide)
  have hYbBadNe : publicShareGroup cpaceR255ScalarMapParams inpWrong r255YbUnit ≠ 0 :=
    ristretto_ne_zero_of_encode_ne hYbBad (by decide)
  have hHashRespBad : cpaceR255ScalarMapParams.hashISK (iskInput cpaceR255ScalarMapParams.dsi
      r255Sid e2eK1 (transcriptIR e2eYa1 ada e2eYbBad adb)) = e2eIskRespBad := by decide +kernel
  have hHashInitBad : cpaceR255ScalarMapParams.hashISK (iskInput cpaceR255ScalarMapParams.dsi
      r255Sid e2eKBad (transcriptIR e2eYa1 ada e2eYbBad adb)) = e2eIskInitBad := by decide +kernel
  refine ⟨?_, ?_, by decide⟩
  · rw [respond]
    change (scalarMultVfy cpaceR255ScalarMapParams r255YbUnit
      (cpaceR255ScalarMapParams.encode
        (publicShareGroup cpaceR255ScalarMapParams e2eInpGood r255YaUnit))).map _ = _
    rw [scalarMultVfy_encode_of_ne_zero cpaceR255ScalarMapParams r255YbUnit hYaGoodNe,
      Option.map_some, hKGood, hYbBad]
    simp only [stGood, initiate, inpWrong, hYaGood, hHashRespBad]
  · rw [finish, ← hYbBad]
    change (scalarMultVfy cpaceR255ScalarMapParams r255YaUnit
      (cpaceR255ScalarMapParams.encode
        (publicShareGroup cpaceR255ScalarMapParams inpWrong r255YbUnit))).map _ = _
    rw [scalarMultVfy_encode_of_ne_zero cpaceR255ScalarMapParams r255YaUnit hYbBadNe,
      Option.map_some, hKBad]
    simp only [stGood, initiate, hYaGood, hYbBad, hHashInitBad]

/-- Neutral and invalid peer-share abort boundaries on `cpaceR255ScalarMapParams` and
`cpaceR255Wrapper`: the neutral element `0x00^32`, RFC 9496 non-canonical `s = p25519`, odd
`s = 1`, empty `[]`, and 31-byte truncated shares all abort with `none` across `scalarMultVfy`,
`respond`, `finish`, `finishSymmetric`, `cpaceWrapperRespond`, and `cpaceWrapperFinish`. -/
theorem cpace_ristretto255_invalid_and_neutral_share_abort :
    let inp : CPaceInputs := ⟨asciiBytes "Password", r255Ci, r255Sid⟩
    let stA := initiate cpaceR255ScalarMapParams inp (asciiBytes "ADa") r255YaUnit
    let stW := cpaceWrapperInit cpaceR255Wrapper (asciiBytes "Password") r255Sid r255Ci r255YaUnit
    let zeroShare : List Byte := List.replicate 32 0
    let nonCanonP : List Byte := natToBytesLE 32 Curve25519.p25519
    let oddShare : List Byte := 0x01 :: List.replicate 31 0
    let shortShare : List Byte := r255YaBytes.take 31
    scalarMultVfy cpaceR255ScalarMapParams r255YaUnit zeroShare = none ∧
      scalarMultVfy cpaceR255ScalarMapParams r255YaUnit nonCanonP = none ∧
      scalarMultVfy cpaceR255ScalarMapParams r255YaUnit oddShare = none ∧
      scalarMultVfy cpaceR255ScalarMapParams r255YaUnit [] = none ∧
      scalarMultVfy cpaceR255ScalarMapParams r255YaUnit shortShare = none ∧
      respond cpaceR255ScalarMapParams inp ⟨zeroShare, []⟩ [] r255YbUnit = none ∧
      finish cpaceR255ScalarMapParams stA r255Sid ⟨nonCanonP, []⟩ = none ∧
      finishSymmetric cpaceR255ScalarMapParams stA r255Sid ⟨oddShare, []⟩ = none ∧
      cpaceWrapperRespond cpaceR255Wrapper (asciiBytes "Password") r255Sid r255Ci
        zeroShare r255YbUnit = none ∧
      cpaceWrapperFinish cpaceR255Wrapper stW r255Sid shortShare = none := by
  intro inp stA stW zeroShare nonCanonP oddShare shortShare
  have hZeroDec : cpaceR255ScalarMapParams.decode zeroShare = some 0 := by
    change Ristretto255.decode (List.replicate 32 0) = some 0
    rw [← ristretto_encode_zero, Ristretto255.decode_encode]
  have hNonCanon : cpaceR255ScalarMapParams.decode nonCanonP = none :=
    (Ristretto255.decode_eq_none_iff_isElemField_false (by decide)).mpr (by decide +kernel)
  have hOdd : cpaceR255ScalarMapParams.decode oddShare = none :=
    (Ristretto255.decode_eq_none_iff_isElemField_false (by decide)).mpr (by decide +kernel)
  have hNil : cpaceR255ScalarMapParams.decode [] = none :=
    Ristretto255.decode_none_of_length_ne (by decide)
  have hShort : cpaceR255ScalarMapParams.decode shortShare = none :=
    Ristretto255.decode_none_of_length_ne (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (scalarMultVfy_eq_none_iff _ _ _).mpr (Or.inr hZeroDec)
  · exact (scalarMultVfy_eq_none_iff _ _ _).mpr (Or.inl hNonCanon)
  · exact (scalarMultVfy_eq_none_iff _ _ _).mpr (Or.inl hOdd)
  · exact (scalarMultVfy_eq_none_iff _ _ _).mpr (Or.inl hNil)
  · exact (scalarMultVfy_eq_none_iff _ _ _).mpr (Or.inl hShort)
  · exact (respond_eq_none_iff _ _ _ _ _).mpr (Or.inr hZeroDec)
  · exact (finish_eq_none_iff _ _ _ _).mpr (Or.inl hNonCanon)
  · exact (finishSymmetric_eq_none_iff _ _ _ _).mpr (Or.inl hOdd)
  · rw [cpaceWrapperRespond, Option.map_eq_none_iff, respond_eq_none_iff]
    exact Or.inr hZeroDec
  · rw [cpaceWrapperFinish, Option.map_eq_none_iff, finish_eq_none_iff]
    exact Or.inl hShort

/-! ### 5. Spec-derived C2SP Cobblestone (`c2sp.org/chunked-encryption`) boundary checks -/

private def cobBaseNonce : FixedBytes 12 := natToFixedBytesBE 12 0xa1b2c3d4e5f60718293a4b5c
private def cobAllFFNonce : FixedBytes 12 := natToFixedBytesBE 12 0xffffffffffffffffffffffff

/-- Spec-derived C2SP Cobblestone ([C2SPChunkedEncryption], §AEAD usage) `cobblestoneNonce`
boundary vectors: chunk `0` identity, single- and multi-byte carries across bytes `7..11`
(`0xff`, `0x0100`, `0xffff`, `0x010000`, `0x00ffffff`, `0x01000000`, `0xffffffff`,
`0x0100000000`), exact maximum valid index `cobblestoneMaxChunks - 1 = 2^38 - 1` (confirming
7-byte prefix invariance), and all-`0xff` XOR complement at `2^38 - 1`. -/
theorem cobblestone_nonce_carries_prefix_and_max_index :
    let n := cobblestoneNonce cobBaseNonce
    (n 0).toList = [0xa1, 0xb2, 0xc3, 0xd4, 0xe5, 0xf6, 0x07, 0x18, 0x29, 0x3a, 0x4b, 0x5c] ∧
    (n 1).toList = [0xa1, 0xb2, 0xc3, 0xd4, 0xe5, 0xf6, 0x07, 0x18, 0x29, 0x3a, 0x4b, 0x5d] ∧
    (n 0xff).toList = [0xa1, 0xb2, 0xc3, 0xd4, 0xe5, 0xf6, 0x07, 0x18, 0x29, 0x3a, 0x4b, 0xa3] ∧
    (n 0x0100).toList = [0xa1, 0xb2, 0xc3, 0xd4, 0xe5, 0xf6, 0x07, 0x18, 0x29, 0x3a, 0x4a, 0x5c] ∧
    (n 0xffff).toList = [0xa1, 0xb2, 0xc3, 0xd4, 0xe5, 0xf6, 0x07, 0x18, 0x29, 0x3a, 0xb4, 0xa3] ∧
    (n 0x010000).toList = [0xa1, 0xb2, 0xc3, 0xd4, 0xe5, 0xf6, 0x07, 0x18, 0x29, 0x3b, 0x4b, 0x5c] ∧
    (n 0x00ffffff).toList =
      [0xa1, 0xb2, 0xc3, 0xd4, 0xe5, 0xf6, 0x07, 0x18, 0x29, 0xc5, 0xb4, 0xa3] ∧
    (n 0x01000000).toList =
      [0xa1, 0xb2, 0xc3, 0xd4, 0xe5, 0xf6, 0x07, 0x18, 0x28, 0x3a, 0x4b, 0x5c] ∧
    (n 0xffffffff).toList =
      [0xa1, 0xb2, 0xc3, 0xd4, 0xe5, 0xf6, 0x07, 0x18, 0xd6, 0xc5, 0xb4, 0xa3] ∧
    (n 0x0100000000).toList =
      [0xa1, 0xb2, 0xc3, 0xd4, 0xe5, 0xf6, 0x07, 0x19, 0x29, 0x3a, 0x4b, 0x5c] ∧
    (n (cobblestoneMaxChunks - 1)).toList =
      [0xa1, 0xb2, 0xc3, 0xd4, 0xe5, 0xf6, 0x07, 0x27, 0xd6, 0xc5, 0xb4, 0xa3] ∧
    (cobblestoneNonce cobAllFFNonce (cobblestoneMaxChunks - 1)).toList =
      [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xc0, 0x00, 0x00, 0x00, 0x00] := by
  decide +kernel

/-- Spec-derived C2SP Cobblestone ([C2SPChunkedEncryption], §Message chunking) chunk-validity and
canonical 16 KiB (`cobblestoneChunkSize = 16384`) chunking boundaries: non-final chunks require
exact length `16384`, final chunks require strict `< 16384`, and an exact 16 KiB message splits
into `[16384 bytes, []]`. -/
theorem cobblestone_chunk_valid_and_canonical_chunking_boundaries :
    let full := List.replicate cobblestoneChunkSize (0x5a : Byte)
    let shortMax := List.replicate (cobblestoneChunkSize - 1) (0x5a : Byte)
    let over := List.replicate (cobblestoneChunkSize + 1) (0x5a : Byte)
    let cfg := cobblestoneConfig cobBaseNonce
    cobblestoneChunkValid 0 false [] = false ∧
      cobblestoneChunkValid 0 false shortMax = false ∧
      cobblestoneChunkValid 0 false full = true ∧
      cobblestoneChunkValid 0 false over = false ∧
      cobblestoneChunkValid 0 true [] = true ∧
      cobblestoneChunkValid 0 true shortMax = true ∧
      cobblestoneChunkValid 0 true full = false ∧
      cobblestoneChunkValid 0 true over = false ∧
      cfg.validChunks [] = false ∧
      cfg.validChunks [full] = false ∧
      cfg.validChunks [shortMax, [0x01]] = false ∧
      cfg.validChunks [full, full] = false ∧
      cfg.validChunks [over] = false ∧
      cfg.validChunks [shortMax] = true ∧
      cfg.validChunks [full, shortMax] = true ∧
      cobblestoneChunk [] = [[]] ∧
      cobblestoneChunk [0x61, 0x62, 0x63] = [[0x61, 0x62, 0x63]] ∧
      cobblestoneChunk full = [full, []] ∧
      cobblestoneChunk over = [full, [0x5a]] := by
  intro full shortMax over cfg
  have hLenFull : full.length = 16384 := List.length_replicate
  have hLenShort : shortMax.length = 16383 := List.length_replicate
  have hLenOver : over.length = 16385 := List.length_replicate
  have hSplitNil : cobblestoneChunk [] = [[]] :=
    (cobblestoneChunk_unique cobBaseNonce (chunks := [[]]) (by decide)).symm
  have hSplitShort : cobblestoneChunk [0x61, 0x62, 0x63] = [[0x61, 0x62, 0x63]] :=
    (cobblestoneChunk_unique cobBaseNonce (chunks := [[0x61, 0x62, 0x63]]) (by decide)).symm
  have hSplitFull : cobblestoneChunk full = [full, []] := by
    have hv : cfg.validChunks [full, []] = true := by
      simp only [cfg, cobblestoneConfig, ChunkConfig.validChunks, cobblestoneChunkValid,
        List.zipIdx, List.all_cons, List.all_nil, List.isEmpty_cons, List.length_cons,
        List.length_nil, hLenFull]
      decide
    simpa only [List.flatten_cons, List.flatten_nil, List.append_nil] using
      (cobblestoneChunk_unique cobBaseNonce hv).symm
  have hSplitOver : cobblestoneChunk over = [full, [0x5a]] := by
    have hv : cfg.validChunks [full, [0x5a]] = true := by
      simp only [cfg, cobblestoneConfig, ChunkConfig.validChunks, cobblestoneChunkValid,
        List.zipIdx, List.all_cons, List.all_nil, List.isEmpty_cons, List.length_cons,
        List.length_nil, hLenFull]
      decide
    have hflat : ([full, [0x5a]] : List (List Byte)).flatten = over := by
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, full, over]
      rw [← List.replicate_one, ← List.replicate_add]
    simpa only [hflat] using (cobblestoneChunk_unique cobBaseNonce hv).symm
  refine ⟨by decide, ?_, ?_, ?_, by decide, ?_, ?_, ?_, by decide, ?_, ?_, ?_, ?_, ?_, ?_,
    hSplitNil, hSplitShort, hSplitFull, hSplitOver⟩
  all_goals
    simp only [cfg, cobblestoneConfig, ChunkConfig.validChunks, cobblestoneChunkValid,
      List.zipIdx, List.all_cons, List.all_nil, List.isEmpty_cons, List.length_cons,
      List.length_nil, hLenFull, hLenShort, hLenOver]
    decide

/-- Spec-derived C2SP Cobblestone ([C2SPChunkedEncryption], §Key derivation) exact 31-byte
`cobblestoneHKDFPrefix` ASCII hex and 70-byte `cobblestoneHKDFInfo` wire layout with null-byte
separator, 24-byte salt, and context separation. -/
theorem cobblestone_hkdf_prefix_and_info_layout :
    let salt24 : List Byte := [
      0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x0c,
      0x0d, 0x0e, 0x0f, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18
    ]
    let expectedInfo : List Byte :=
      [0x63, 0x32, 0x73, 0x70, 0x2e, 0x6f, 0x72, 0x67, 0x2f, 0x63, 0x68, 0x75, 0x6e, 0x6b,
       0x65, 0x64, 0x2d, 0x65, 0x6e, 0x63, 0x72, 0x79, 0x70, 0x74, 0x69, 0x6f, 0x6e, 0x40,
       0x76, 0x31, 0x2b, 0x41, 0x45, 0x53, 0x2d, 0x32, 0x35, 0x36, 0x2d, 0x47, 0x43, 0x4d,
       0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d,
       0x0e, 0x0f, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18, 0x63, 0x74, 0x78]
    cobblestoneHKDFPrefix = asciiBytes "c2sp.org/chunked-encryption@v1+" ∧
      cobblestoneHKDFPrefix.length = 31 ∧
      cobblestoneHKDFInfo (asciiBytes "AES-256-GCM") salt24 (asciiBytes "ctx") = expectedInfo ∧
      cobblestoneHKDFInfo (asciiBytes "AES-256-GCM") salt24 (asciiBytes "ctx") ≠
        cobblestoneHKDFInfo (asciiBytes "ChaCha20Poly1305") salt24 (asciiBytes "ctx") ∧
      cobblestoneHKDFInfo (asciiBytes "AES-256-GCM") salt24 (asciiBytes "ctx") ≠
        cobblestoneHKDFInfo (asciiBytes "AES-256-GCM") salt24 (asciiBytes "cty") := by
  decide

/-! ### 6. Spec-derived C2SP FLOE (`c2sp.org/FLOE`) boundary checks -/

/-- Minimal AAD-authenticating `NonceCipher` witness over 9-byte FLOE segment AADs: tags each
plaintext with its exact `(ad, nonce)` pair and accepts decryption only on an exact match. -/
private def floeAADCipher :
    NonceCipher Unit (List Byte) (FixedBytes 9) (List Byte × FixedBytes 9 × ℕ) ℕ where
  encrypt _ m ad n := (m, ad, n)
  decrypt := fun _ (m, ad', n') ad n => if ad' == ad && n' == n then some m else none

/-- Spec-derived C2SP FLOE ([C2SPFLOE], §§Parameters and Implementation) 9-byte `floeAAD` vectors
across segment `0`, `1`, byte carries (`255`/`256`, `65535`/`65536`), the `2^20` key-rotation epoch
boundary (`AEAD_ROTATION_MASK = 20`), 32-bit rollover (`2^32 - 1`/`2^32`), exact maximum valid
segment `floeMaxSegments - 1 = 2^40 - 1`, and 64-bit upper limit `2^64 - 1`. -/
theorem floe_aad_segment_and_epoch_boundaries :
    (floeAAD 0 false).toList = [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] ∧
    (floeAAD 0 true).toList = [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01] ∧
    (floeAAD 1 false).toList = [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00] ∧
    (floeAAD 1 true).toList = [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x01] ∧
    (floeAAD 255 false).toList = [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xff, 0x00] ∧
    (floeAAD 256 false).toList = [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00] ∧
    (floeAAD 65535 true).toList = [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xff, 0xff, 0x01] ∧
    (floeAAD 65536 false).toList = [0x00, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00] ∧
    (floeAAD (2 ^ 20 - 1) false).toList = [0x00, 0x00, 0x00, 0x00, 0x00, 0x0f, 0xff, 0xff, 0x00] ∧
    (floeAAD (2 ^ 20) false).toList = [0x00, 0x00, 0x00, 0x00, 0x00, 0x10, 0x00, 0x00, 0x00] ∧
    (floeAAD (2 ^ 32 - 1) true).toList = [0x00, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x01] ∧
    (floeAAD (2 ^ 32) false).toList = [0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00] ∧
    let m := floeMaxSegments - 1
    (floeAAD m false).toList = [0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0xff, 0x00] ∧
    (floeAAD m true).toList = [0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0xff, 0x01] ∧
    (floeAAD (2 ^ 64 - 1) true).toList =
      [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x01] := by
  decide +kernel

/-- Spec-derived C2SP FLOE ([C2SPFLOE], §§FLOE Ciphertext Layout and Implementation) `floeConfig`
segment-validity boundaries (allowing both empty and exact `segPlaintextLen`-byte final segments,
rejecting short non-final and oversized final segments) and AAD-separated streaming/random-access
round-trip, truncation, reordering, suffix duplication, and `floeMaxSegments` cap rejections. -/
theorem floe_config_validity_and_streaming_tamper_boundaries :
    let cfg := floeConfig 4 (fun i _ => i)
    let seg0 : List Byte := [0x10, 0x20, 0x30, 0x40]
    let seg1 : List Byte := [0x50, 0x60, 0x70, 0x80]
    let csFull := chunkEncrypt floeAADCipher cfg () [seg0, seg1]
    let csEmptyFin := chunkEncrypt floeAADCipher cfg () [seg0, []]
    let maxSegCt := floeAADCipher.encrypt () [0xaa]
      (floeAAD (floeMaxSegments - 1) true) (floeMaxSegments - 1)
    let overSegCt := floeAADCipher.encrypt () [0xaa]
      (floeAAD floeMaxSegments true) floeMaxSegments
    cfg.validChunk 0 false [] = false ∧
      cfg.validChunk 0 false [0x01, 0x02, 0x03] = false ∧
      cfg.validChunk 0 false seg0 = true ∧
      cfg.validChunk 0 false [0x01, 0x02, 0x03, 0x04, 0x05] = false ∧
      cfg.validChunk 0 true [] = true ∧
      cfg.validChunk 1 true [] = true ∧
      cfg.validChunk 0 true [0x01, 0x02, 0x03] = true ∧
      cfg.validChunk 0 true seg0 = true ∧
      cfg.validChunk 0 true [0x01, 0x02, 0x03, 0x04, 0x05] = false ∧
      cfg.validChunks [] = false ∧
      cfg.validChunks [[0x01, 0x02, 0x03], [0x04]] = false ∧
      cfg.validChunks [seg0, [0x01, 0x02, 0x03, 0x04, 0x05]] = false ∧
      cfg.validChunks [[]] = true ∧
      cfg.validChunks [seg0] = true ∧
      cfg.validChunks [seg0, seg1] = true ∧
      cfg.validChunks [seg0, []] = true ∧
      chunkDecrypt floeAADCipher cfg () csFull = some [seg0, seg1] ∧
      chunkDecrypt floeAADCipher cfg () csEmptyFin = some [seg0, []] ∧
      chunkDecrypt floeAADCipher cfg () (csFull.take 1) = none ∧
      chunkDecrypt floeAADCipher cfg ()
        [csFull[1]'(by decide), csFull[0]'(by decide)] = none ∧
      chunkDecrypt floeAADCipher cfg ()
        [csFull[0]'(by decide), csFull[1]'(by decide), csFull[1]'(by decide)] = none ∧
      chunkDecryptAt floeAADCipher cfg () (floeMaxSegments - 1) true maxSegCt = some [0xaa] ∧
      chunkDecryptAt floeAADCipher cfg () floeMaxSegments true overSegCt = none := by
  decide +kernel

end CslibFrontierTests.Crypto.Vectors.CPaceAndC2SPChunked
