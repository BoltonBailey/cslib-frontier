/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.Curves.HashToCurve

/-!
# RFC 9380 Appendix J.1.1 (Vectors 3–5) and Appendix K.3 (`SHA-512`) extended test vectors

Pure-kernel (`decide` / `decide +kernel`, zero `native_decide`, zero `sorry`, default
`maxHeartbeats`) conformance suite directly invoking the canonical definitions in
`Cslib.Crypto.HashToCurve` (`expandMessageXmdSHA256`, `expandMessageXmdSHA512`, `normalizeDstXmd`,
`hashToFieldPrime`, `mapToCurveSimpleSWUP256Raw`, `mapToCurveSimpleSWUP256`, `p256HashToCurveSuite`,
`HashToCurveSuite.hashToCurve`, `HashToCurveSuite.encodeToCurve`, and `p256HashToCurveRaw`).

This module complements `CslibFrontierTests.Crypto.P256BLS12Vectors` with zero overlap:
* `CslibFrontierTests.Crypto.P256BLS12Vectors` verifies only RFC 9380 Appendix J.1.1 Vectors 1–2
  (`msg = ""` and `msg = "abc"`), Appendix K.1 (`""` and `"abc"`), Appendix K.2 (256-byte oversize
  DST with SHA-256), Appendix K.3 (`msg = ""`, `lenInBytes = 32`), and `expandMessageXmd` abort
  boundaries (`ell > 255`, `lenInBytes > 65535`). None of those vectors are repeated here.
* This module adds strictly complementary coverage:
  1. **Official RFC 9380 Appendix J.1.1 (`P256_XMD:SHA-256_SSWU_RO_`,
     [FazHernandezScottSullivanWahbyWood2023]) Vectors 3, 4, and 5:**
     * Vector 3 (`msg = "abcdef0123456789"`, 16 bytes),
     * Vector 4 (`msg = "q128_" ++ "q"^128`, 133 bytes — multi-block SHA-256 input),
     * Vector 5 (`msg = "a512_" ++ "a"^512`, 517 bytes — multi-block SHA-256 input),
     each verifying exact `expandMessageXmdSHA256`, `hashToFieldPrime` (`u₀, u₁`),
     `mapToCurveSimpleSWUP256Raw` (`Q₀, Q₁`), `mapToCurveSimpleSWUP256` curve addition
     (`Q₀ + Q₁ = P`), `p256HashToCurveRaw`, and `(p256HashToCurveSuite dstJ11).hashToCurve`.
  2. **Official RFC 9380 Appendix K.3 (`expand_message_xmd(SHA-512)`,
     [FazHernandezScottSullivanWahbyWood2023]) complementary vectors:**
     * `msg = "abc"` at `lenInBytes = 32`,
     * Multi-block SHA-512 squeeze (`lenInBytes = 128`, exercising `b₁ || b₂`) on `msg = ""` and
       `msg = "abc"`.
  3. **Spec-derived RFC 9380 Section 5.3.3 oversized-DST SHA-512, `encodeToCurve` separation, and
     1-bit tamper checks** (independently cross-checked byte-for-byte in Python):
     * 256-byte oversized DST (`> 255` bytes) under SHA-512 exercising `normalizeDstXmd`
       (`oversizeDstPrefix ++ dst`) and `expandMessageXmdSHA512`,
     * Single-map `(p256HashToCurveSuite dstJ11).encodeToCurve` exact evaluation and separation
       from random-oracle `hashToCurve` on Vector 3,
     * 1-bit DST and 1-bit message tamper checks on `P256_XMD:SHA-256_SSWU_RO_` and
       `expandMessageXmdSHA512`.
-/

-- This test module verifies concrete vectors and exports no library declarations.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.Vectors.RFC9380HashToCurveExt

open Cslib.Crypto Cslib.Crypto.P256 Cslib.Crypto.HashToCurve

/-! ### Staged single-evaluation helpers for `expandMessageXmd` and `p256HashToCurveSuite` -/

private theorem expandXmdSHA256_96_eq {msg dst b0 b1 b2 b3 : List Byte}
    (hdst : dst.length ≤ 255)
    (hb0 : SHA2.sha256Bytes (List.replicate 64 0 ++ msg ++ [0x00, 0x60] ++ [0x00] ++
      (dst ++ [⟨dst.length % 256, Nat.mod_lt _ (by decide)⟩])) = b0)
    (hb1 : SHA2.sha256Bytes (b0 ++ [0x01] ++
      (dst ++ [⟨dst.length % 256, Nat.mod_lt _ (by decide)⟩])) = b1)
    (hb2 : SHA2.sha256Bytes (xorBytes b0 b1 ++ [0x02] ++
      (dst ++ [⟨dst.length % 256, Nat.mod_lt _ (by decide)⟩])) = b2)
    (hb3 : SHA2.sha256Bytes (xorBytes b0 b2 ++ [0x03] ++
      (dst ++ [⟨dst.length % 256, Nat.mod_lt _ (by decide)⟩])) = b3)
    (htake : (b1 ++ b2 ++ b3).take 96 = b1 ++ b2 ++ b3) :
    expandMessageXmdSHA256 msg dst 96 = some (b1 ++ b2 ++ b3) := by
  have h1 : ¬ ((96 + 32 - 1) / 32 > 255 ∨ 96 > 65535 ∨ dst.length > 255) := by omega
  have h2 : (((96 + 32 - 1) / 32 == 0) : Bool) = false := by decide
  have hrem : (96 + 32 - 1) / 32 - 1 = 2 := by decide
  have hlib : (i2osp 2 96).getD [] = [0x00, 0x60] := by decide
  have hc2 : (⟨2 % 256, Nat.mod_lt _ (by decide)⟩ : Byte) = 0x02 := rfl
  have hc3 : (⟨(2 + 1) % 256, Nat.mod_lt _ (by decide)⟩ : Byte) = 0x03 := rfl
  simp only [expandMessageXmdSHA256, expandMessageXmd, normalizeDstXmd_of_le _ hdst,
    show ((32 == 0) : Bool) = false by decide, Bool.false_eq_true, ↓reduceIte,
    h1, h2, hrem, hlib, hb0, hb1, expandXmdLoop, hc2, hc3, hb2, hb3, htake]

private theorem expandXmd_twoBlock_eq {hash : List Byte → List Byte} {bIn sIn len : ℕ}
    {msg dst b0 b1 b2 lib : List Byte}
    (hbIn : ((bIn == 0) : Bool) = false)
    (hdst : dst.length ≤ 255)
    (h1 : ¬ ((len + bIn - 1) / bIn > 255 ∨ len > 65535 ∨ dst.length > 255))
    (h2 : (((len + bIn - 1) / bIn == 0) : Bool) = false)
    (hrem : (len + bIn - 1) / bIn - 1 = 1)
    (hlib : (i2osp 2 len).getD [] = lib)
    (hb0 : hash (List.replicate sIn 0 ++ msg ++ lib ++ [0x00] ++
      (dst ++ [⟨dst.length % 256, Nat.mod_lt _ (by decide)⟩])) = b0)
    (hb1 : hash (b0 ++ [0x01] ++
      (dst ++ [⟨dst.length % 256, Nat.mod_lt _ (by decide)⟩])) = b1)
    (hb2 : hash (xorBytes b0 b1 ++ [0x02] ++
      (dst ++ [⟨dst.length % 256, Nat.mod_lt _ (by decide)⟩])) = b2) :
    expandMessageXmd hash bIn sIn msg dst len = some ((b1 ++ b2).take len) := by
  have hc2 : (⟨2 % 256, Nat.mod_lt _ (by decide)⟩ : Byte) = 0x02 := rfl
  simp only [expandMessageXmd, normalizeDstXmd_of_le _ hdst, hbIn, Bool.false_eq_true, ↓reduceIte,
    h1, h2, hrem, hlib, hb0, hb1, expandXmdLoop, hc2, hb2]

private theorem expandXmdSHA512_128_eq {msg dst b0 b1 b2 : List Byte}
    (hdst : dst.length ≤ 255)
    (hb0 : SHA2.sha512Bytes (List.replicate 128 0 ++ msg ++ [0x00, 0x80] ++ [0x00] ++
      (dst ++ [⟨dst.length % 256, Nat.mod_lt _ (by decide)⟩])) = b0)
    (hb1 : SHA2.sha512Bytes (b0 ++ [0x01] ++
      (dst ++ [⟨dst.length % 256, Nat.mod_lt _ (by decide)⟩])) = b1)
    (hb2 : SHA2.sha512Bytes (xorBytes b0 b1 ++ [0x02] ++
      (dst ++ [⟨dst.length % 256, Nat.mod_lt _ (by decide)⟩])) = b2)
    (htake : (b1 ++ b2).take 128 = b1 ++ b2) :
    expandMessageXmdSHA512 msg dst 128 = some (b1 ++ b2) := by
  rw [expandMessageXmdSHA512, expandXmd_twoBlock_eq (by decide) hdst (by omega) (by decide)
    (by decide) (by decide) hb0 hb1 hb2, htake]

private theorem expandXmdSHA512_32_eq {msg dst dstNorm b0 b1 : List Byte}
    (hnd : normalizeDstXmd SHA2.sha512Bytes dst = dstNorm)
    (hnormLen : dstNorm.length ≤ 255)
    (hb0 : SHA2.sha512Bytes (List.replicate 128 0 ++ msg ++ [0x00, 0x20] ++ [0x00] ++
      (dstNorm ++ [⟨dstNorm.length % 256, Nat.mod_lt _ (by decide)⟩])) = b0)
    (hb1 : SHA2.sha512Bytes (b0 ++ [0x01] ++
      (dstNorm ++ [⟨dstNorm.length % 256, Nat.mod_lt _ (by decide)⟩])) = b1) :
    expandMessageXmdSHA512 msg dst 32 = some (b1.take 32) := by
  have h1 : ¬ ((32 + 64 - 1) / 64 > 255 ∨ 32 > 65535 ∨ dstNorm.length > 255) := by omega
  have h2 : (((32 + 64 - 1) / 64 == 0) : Bool) = false := by decide
  have hrem : (32 + 64 - 1) / 64 - 1 = 0 := by decide
  have hlib : (i2osp 2 32).getD [] = [0x00, 0x20] := by decide
  simp only [expandMessageXmdSHA512, expandMessageXmd, hnd,
    show ((64 == 0) : Bool) = false by decide, Bool.false_eq_true, ↓reduceIte,
    h1, h2, hrem, hlib, hb0, hb1, expandXmdLoop]

private theorem p256H2C_of_staged {dst msg : List Byte} {u0 u1 : ℕ}
    {Q0 Q1 P : P256.AffineNat}
    (h2f : hashToFieldPrime expandMessageXmdSHA256 p256P 48 dst msg 2 = some [u0, u1])
    (hu0 : u0 < p256P) (hu1 : u1 < p256P)
    (hq0 : mapToCurveSimpleSWUP256Raw u0 = Q0)
    (hq1 : mapToCurveSimpleSWUP256Raw u1 = Q1)
    (hadd : P256.rawAdd (some Q0) (some Q1) = some P) :
    P256.toRaw (mapToCurveSimpleSWUP256 (u0 : Fp256) + mapToCurveSimpleSWUP256 (u1 : Fp256)) =
      some P ∧
    p256HashToCurveRaw dst msg = some (some P) ∧
    ((p256HashToCurveSuite dst).hashToCurve msg).map P256.toRaw = some (some P) := by
  have hraw : p256HashToCurveRaw dst msg = some (some P) := by
    simp only [p256HashToCurveRaw, h2f, hq0, hq1, hadd]
  refine ⟨?_, hraw, ?_⟩
  · rw [← P256.rawAdd_toRaw, toRaw_mapToCurveSimpleSWUP256, toRaw_mapToCurveSimpleSWUP256,
      ZMod.val_natCast_of_lt hu0, ZMod.val_natCast_of_lt hu1, hq0, hq1, hadd]
  · rw [← p256HashToCurveRaw_eq, hraw]

/-! ### 1. Official RFC 9380 Appendix J.1.1 (`P256_XMD:SHA-256_SSWU_RO_`) Vectors 3, 4, and 5 -/

private def dstJ11 : List Byte :=
  [0x51, 0x55, 0x55, 0x58, 0x2d, 0x56, 0x30, 0x31,
   0x2d, 0x43, 0x53, 0x30, 0x32, 0x2d, 0x77, 0x69,
   0x74, 0x68, 0x2d, 0x50, 0x32, 0x35, 0x36, 0x5f,
   0x58, 0x4d, 0x44, 0x3a, 0x53, 0x48, 0x41, 0x2d,
   0x32, 0x35, 0x36, 0x5f, 0x53, 0x53, 0x57, 0x55,
   0x5f, 0x52, 0x4f, 0x5f]

-- Vector 3: msg = "abcdef0123456789" (16 bytes).
private def j11V3Msg : List Byte :=
  [0x61, 0x62, 0x63, 0x64, 0x65, 0x66, 0x30, 0x31,
   0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39]

private def j11V3B0 : List Byte :=
  [0x7e, 0x08, 0xa9, 0x57, 0x3a, 0x8c, 0x2a, 0xe3,
   0xd0, 0xd8, 0x72, 0x1f, 0x73, 0xb4, 0xca, 0x5a,
   0x24, 0x24, 0x6e, 0x6b, 0xff, 0x6e, 0x2a, 0x27,
   0x26, 0xcd, 0xcd, 0xfb, 0x38, 0xff, 0xd8, 0x38]

private def j11V3B1 : List Byte :=
  [0x66, 0x1a, 0xaa, 0xb6, 0x05, 0xa5, 0xf9, 0x0d,
   0x44, 0x28, 0xb5, 0xf7, 0xa5, 0xda, 0x09, 0x17,
   0xd5, 0x94, 0x37, 0xbe, 0x44, 0x97, 0x36, 0xe4,
   0xc8, 0xb9, 0xd9, 0x34, 0x4f, 0x7f, 0x9a, 0x3e]

private def j11V3B2 : List Byte :=
  [0x7a, 0x0f, 0xc3, 0x23, 0x30, 0x37, 0xcd, 0xbd,
   0x60, 0x33, 0x27, 0x4d, 0x71, 0x55, 0x1c, 0xd3,
   0x31, 0x39, 0x30, 0x73, 0x17, 0xdc, 0x4a, 0xf6,
   0x4a, 0x81, 0x26, 0xbf, 0x80, 0xf3, 0x9b, 0xdf]

private def j11V3B3 : List Byte :=
  [0x7e, 0xa7, 0x76, 0xc2, 0x3f, 0x07, 0x8f, 0xd2,
   0x62, 0xee, 0x78, 0x31, 0x39, 0xc3, 0x7a, 0xfe,
   0x31, 0x42, 0x9c, 0xd1, 0xa1, 0x63, 0x40, 0x60,
   0xe8, 0xb5, 0xca, 0xe7, 0x87, 0x5b, 0x2e, 0xd0]

private def j11V3U0 : ℕ :=
  0x0fad9d125a9477d55cf9357105b0eb3a5c4259809bf87180aa01d651f53d312c

private def j11V3U1 : ℕ :=
  0xb68597377392cd3419d8fcc7d7660948c8403b19ea78bbca4b133c9d2196c0fb

private def j11V3Q0 : P256.AffineNat :=
  ⟨0xa17bdf2965eb88074bc01157e644ed409dac97cfcf0c61c998ed0fa45e79e4a2,
   0x4f1bc80c70d411a3cc1d67aeae6e726f0f311639fee560c7f5a664554e3c9c2e⟩

private def j11V3Q1 : P256.AffineNat :=
  ⟨0x7da48bb67225c1a17d452c983798113f47e438e4202219dd0715f8419b274d66,
   0xb765696b2913e36db3016c47edb99e24b1da30e761a8a3215dc0ec4d8f96e6f9⟩

private def j11V3P : P256.AffineNat :=
  ⟨0x65038ac8f2b1def042a5df0b33b1f4eca6bff7cb0f9c6c1526811864e544ed80,
   0xcad44d40a656e7aff4002a8de287abc8ae0482b5ae825822bb870d6df9b56ca3⟩

private theorem j11_v3_expand_eq :
    expandMessageXmdSHA256 j11V3Msg dstJ11 96 = some (j11V3B1 ++ j11V3B2 ++ j11V3B3) :=
  expandXmdSHA256_96_eq (b0 := j11V3B0) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem j11_v3_h2f_eq :
    hashToFieldPrime expandMessageXmdSHA256 p256P 48 dstJ11 j11V3Msg 2 =
      some [j11V3U0, j11V3U1] := by
  simp only [hashToFieldPrime, show 2 * 48 = 96 by decide, j11_v3_expand_eq]
  decide +kernel

/-- Official RFC 9380 Appendix J.1.1 [FazHernandezScottSullivanWahbyWood2023] Vector 3
(`P256_XMD:SHA-256_SSWU_RO_`, `msg = "abcdef0123456789"`): verifies `expandMessageXmdSHA256`,
`hashToFieldPrime` (`u₀, u₁`), `mapToCurveSimpleSWUP256Raw` (`Q₀, Q₁`), curve addition
`Q₀ + Q₁ = P`, `p256HashToCurveRaw`, and `(p256HashToCurveSuite dstJ11).hashToCurve`. -/
theorem rfc9380_j11_vec3_abcdef0123456789 :
    expandMessageXmdSHA256 j11V3Msg dstJ11 96 = some (j11V3B1 ++ j11V3B2 ++ j11V3B3) ∧
    hashToFieldPrime expandMessageXmdSHA256 p256P 48 dstJ11 j11V3Msg 2 = some [j11V3U0, j11V3U1] ∧
    mapToCurveSimpleSWUP256Raw j11V3U0 = j11V3Q0 ∧
    mapToCurveSimpleSWUP256Raw j11V3U1 = j11V3Q1 ∧
    P256.toRaw (mapToCurveSimpleSWUP256 (j11V3U0 : Fp256) +
      mapToCurveSimpleSWUP256 (j11V3U1 : Fp256)) = some j11V3P ∧
    p256HashToCurveRaw dstJ11 j11V3Msg = some (some j11V3P) ∧
    ((p256HashToCurveSuite dstJ11).hashToCurve j11V3Msg).map P256.toRaw = some (some j11V3P) := by
  have hq0 : mapToCurveSimpleSWUP256Raw j11V3U0 = j11V3Q0 := by decide +kernel
  have hq1 : mapToCurveSimpleSWUP256Raw j11V3U1 = j11V3Q1 := by decide +kernel
  have hadd : P256.rawAdd (some j11V3Q0) (some j11V3Q1) = some j11V3P := by decide +kernel
  obtain ⟨hsum, hraw, hsuite⟩ := p256H2C_of_staged j11_v3_h2f_eq (by decide) (by decide)
    hq0 hq1 hadd
  exact ⟨j11_v3_expand_eq, j11_v3_h2f_eq, hq0, hq1, hsum, hraw, hsuite⟩

-- Vector 4: msg = "q128_" ++ "q"^128 (133 bytes, multi-block SHA-256 input).
private def j11V4Msg : List Byte :=
  [0x71, 0x31, 0x32, 0x38, 0x5f] ++ List.replicate 128 0x71

private def j11V4B0 : List Byte :=
  [0x9b, 0xde, 0x36, 0x82, 0xa7, 0x75, 0xab, 0xdb,
   0xa7, 0xc4, 0xaa, 0x59, 0xe9, 0xcf, 0xbe, 0xc3,
   0x2f, 0x23, 0x79, 0x19, 0xb6, 0x42, 0xd7, 0x84,
   0xbb, 0x3b, 0x69, 0x79, 0x84, 0xe3, 0x1a, 0x2a]

private def j11V4B1 : List Byte :=
  [0x64, 0x3a, 0x06, 0xab, 0x5c, 0x97, 0x82, 0x00,
   0x4f, 0x40, 0x72, 0x57, 0x6b, 0xb5, 0xe9, 0xf7,
   0x90, 0xd7, 0xce, 0xf9, 0x2a, 0x30, 0x04, 0x0d,
   0xbb, 0xa2, 0x09, 0xa0, 0x81, 0xcb, 0x23, 0x28]

private def j11V4B2 : List Byte :=
  [0x09, 0x3b, 0xa2, 0x3d, 0x65, 0xc7, 0xb4, 0x81,
   0x19, 0x2b, 0x4b, 0x18, 0x36, 0xc4, 0x03, 0x76,
   0x1c, 0x7c, 0x1d, 0x61, 0x7b, 0x51, 0x7e, 0x05,
   0xb1, 0xf2, 0xab, 0xe0, 0x77, 0xd6, 0x6e, 0x8e]

private def j11V4B3 : List Byte :=
  [0x96, 0xb2, 0x2f, 0xb4, 0x2b, 0x65, 0xc4, 0x42,
   0x59, 0xad, 0xca, 0x73, 0x45, 0x3c, 0xe4, 0xdc,
   0x08, 0x8c, 0xba, 0x91, 0x2b, 0xc6, 0x0c, 0xb6,
   0x6f, 0x9c, 0xf4, 0x55, 0xd4, 0x72, 0x20, 0x26]

private def j11V4U0 : ℕ :=
  0x3bbc30446f39a7befad080f4d5f32ed116b9534626993d2cc5033f6f8d805919

private def j11V4U1 : ℕ :=
  0x76bb02db019ca9d3c1e02f0c17f8baf617bbdae5c393a81d9ce11e3be1bf1d33

private def j11V4Q0 : P256.AffineNat :=
  ⟨0xc76aaa823aeadeb3f356909cb08f97eee46ecb157c1f56699b5efebddf0e6398,
   0x776a6f45f528a0e8d289a4be12c4fab80762386ec644abf2bffb9b627e4352b1⟩

private def j11V4Q1 : P256.AffineNat :=
  ⟨0x418ac3d85a5ccc4ea8dec14f750a3a9ec8b85176c95a7022f391826794eb5a75,
   0xfd6604f69e9d9d2b74b072d14ea13050db72c932815523305cb9e807cc900aff⟩

private def j11V4P : P256.AffineNat :=
  ⟨0x4be61ee205094282ba8a2042bcb48d88dfbb609301c49aa8b078533dc65a0b5d,
   0x98f8df449a072c4721d241a3b1236d3caccba603f916ca680f4539d2bfb3c29e⟩

/-- Official RFC 9380 Appendix J.1.1 [FazHernandezScottSullivanWahbyWood2023] Vector 4
(`P256_XMD:SHA-256_SSWU_RO_`, `msg = "q128_" ++ "q"^128`, 133 bytes): verifies multi-block
`expandMessageXmdSHA256`, `hashToFieldPrime` (`u₀, u₁`), `mapToCurveSimpleSWUP256Raw` (`Q₀, Q₁`),
curve addition `Q₀ + Q₁ = P`, `p256HashToCurveRaw`, and
`(p256HashToCurveSuite dstJ11).hashToCurve`. -/
theorem rfc9380_j11_vec4_q128 :
    expandMessageXmdSHA256 j11V4Msg dstJ11 96 = some (j11V4B1 ++ j11V4B2 ++ j11V4B3) ∧
    hashToFieldPrime expandMessageXmdSHA256 p256P 48 dstJ11 j11V4Msg 2 = some [j11V4U0, j11V4U1] ∧
    mapToCurveSimpleSWUP256Raw j11V4U0 = j11V4Q0 ∧
    mapToCurveSimpleSWUP256Raw j11V4U1 = j11V4Q1 ∧
    P256.toRaw (mapToCurveSimpleSWUP256 (j11V4U0 : Fp256) +
      mapToCurveSimpleSWUP256 (j11V4U1 : Fp256)) = some j11V4P ∧
    p256HashToCurveRaw dstJ11 j11V4Msg = some (some j11V4P) ∧
    ((p256HashToCurveSuite dstJ11).hashToCurve j11V4Msg).map P256.toRaw = some (some j11V4P) := by
  have hexp : expandMessageXmdSHA256 j11V4Msg dstJ11 96 = some (j11V4B1 ++ j11V4B2 ++ j11V4B3) :=
    expandXmdSHA256_96_eq (b0 := j11V4B0) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h2f : hashToFieldPrime expandMessageXmdSHA256 p256P 48 dstJ11 j11V4Msg 2 =
      some [j11V4U0, j11V4U1] := by
    simp only [hashToFieldPrime, show 2 * 48 = 96 by decide, hexp]
    decide +kernel
  have hq0 : mapToCurveSimpleSWUP256Raw j11V4U0 = j11V4Q0 := by decide +kernel
  have hq1 : mapToCurveSimpleSWUP256Raw j11V4U1 = j11V4Q1 := by decide +kernel
  have hadd : P256.rawAdd (some j11V4Q0) (some j11V4Q1) = some j11V4P := by decide +kernel
  obtain ⟨hsum, hraw, hsuite⟩ := p256H2C_of_staged h2f (by decide) (by decide) hq0 hq1 hadd
  exact ⟨hexp, h2f, hq0, hq1, hsum, hraw, hsuite⟩

-- Vector 5: msg = "a512_" ++ "a"^512 (517 bytes, 10-block SHA-256 input in msg_prime).
private def j11V5Msg : List Byte :=
  [0x61, 0x35, 0x31, 0x32, 0x5f] ++ List.replicate 512 0x61

private def j11V5B0 : List Byte :=
  [0xa5, 0xdf, 0x3d, 0x9c, 0x1c, 0x80, 0x61, 0xf1,
   0x1d, 0x21, 0x48, 0x4d, 0x3e, 0x39, 0x1c, 0x2d,
   0x81, 0x39, 0x5d, 0x06, 0x49, 0xae, 0x70, 0xf5,
   0x29, 0x07, 0xf8, 0x04, 0x0f, 0x93, 0x4d, 0x74]

private def j11V5B1 : List Byte :=
  [0x7a, 0x1b, 0xcc, 0xc4, 0xc2, 0x74, 0x12, 0x6f,
   0x4e, 0xb9, 0xaa, 0xeb, 0x2d, 0x3b, 0xee, 0xc7,
   0x5e, 0x10, 0x86, 0x14, 0x64, 0x2f, 0x4b, 0x60,
   0x78, 0xf3, 0x97, 0x7b, 0x8a, 0xbc, 0x43, 0x24]

private def j11V5B2 : List Byte :=
  [0xc3, 0xd0, 0xd3, 0xa9, 0x42, 0x37, 0x0c, 0x8c,
   0xf9, 0xc9, 0x30, 0xf7, 0xab, 0xd8, 0xd2, 0xff,
   0x93, 0x94, 0xf0, 0x16, 0xf3, 0xd2, 0x58, 0x9a,
   0x5e, 0xfa, 0x34, 0xcb, 0xfc, 0x29, 0xd1, 0x44]

private def j11V5B3 : List Byte :=
  [0xd9, 0x5f, 0x26, 0xf6, 0x3d, 0x52, 0xae, 0x11,
   0xde, 0x17, 0x40, 0x41, 0xc7, 0xcd, 0xae, 0x68,
   0x8f, 0x39, 0x15, 0x8c, 0x0f, 0x4c, 0xdc, 0xf7,
   0x1e, 0xa1, 0x7f, 0xba, 0xed, 0x53, 0x53, 0xf5]

private def j11V5U0 : ℕ :=
  0x4ebc95a6e839b1ae3c63b847798e85cb3c12d3817ec6ebc10af6ee51adb29fec

private def j11V5U1 : ℕ :=
  0x4e21af88e22ea80156aff790750121035b3eefaa96b425a8716e0d20b4e269ee

private def j11V5Q0 : P256.AffineNat :=
  ⟨0xd88b989ee9d1295df413d4456c5c850b8b2fb0f5402cc5c4c7e815412e926db8,
   0xbb4a1edeff506cf16def96afff41b16fc74f6dbd55c2210e5b8f011ba32f4f40⟩

private def j11V5Q1 : P256.AffineNat :=
  ⟨0xa281e34e628f3a4d2a53fa87ff973537d68ad4fbc28d3be5e8d9f6a2571c5a4b,
   0xf6ed88a7aab56a488100e6f1174fa9810b47db13e86be999644922961206e184⟩

private def j11V5P : P256.AffineNat :=
  ⟨0x457ae2981f70ca85d8e24c308b14db22f3e3862c5ea0f652ca38b5e49cd64bc5,
   0xecb9f0eadc9aeed232dabc53235368c1394c78de05dd96893eefa62b0f4757dc⟩

private theorem j11_v5_expand_eq :
    expandMessageXmdSHA256 j11V5Msg dstJ11 96 = some (j11V5B1 ++ j11V5B2 ++ j11V5B3) :=
  expandXmdSHA256_96_eq (b0 := j11V5B0) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem j11_v5_h2f_eq :
    hashToFieldPrime expandMessageXmdSHA256 p256P 48 dstJ11 j11V5Msg 2 =
      some [j11V5U0, j11V5U1] := by
  simp only [hashToFieldPrime, show 2 * 48 = 96 by decide, j11_v5_expand_eq]
  decide +kernel

/-- Official RFC 9380 Appendix J.1.1 [FazHernandezScottSullivanWahbyWood2023] Vector 5
(`P256_XMD:SHA-256_SSWU_RO_`, `msg = "a512_" ++ "a"^512`, 517 bytes): verifies staged 10-block
`expandMessageXmdSHA256`, `hashToFieldPrime` (`u₀, u₁`), `mapToCurveSimpleSWUP256Raw` (`Q₀, Q₁`),
curve addition `Q₀ + Q₁ = P`, `p256HashToCurveRaw`, and
`(p256HashToCurveSuite dstJ11).hashToCurve`. -/
theorem rfc9380_j11_vec5_a512 :
    expandMessageXmdSHA256 j11V5Msg dstJ11 96 = some (j11V5B1 ++ j11V5B2 ++ j11V5B3) ∧
    hashToFieldPrime expandMessageXmdSHA256 p256P 48 dstJ11 j11V5Msg 2 = some [j11V5U0, j11V5U1] ∧
    mapToCurveSimpleSWUP256Raw j11V5U0 = j11V5Q0 ∧
    mapToCurveSimpleSWUP256Raw j11V5U1 = j11V5Q1 ∧
    P256.toRaw (mapToCurveSimpleSWUP256 (j11V5U0 : Fp256) +
      mapToCurveSimpleSWUP256 (j11V5U1 : Fp256)) = some j11V5P ∧
    p256HashToCurveRaw dstJ11 j11V5Msg = some (some j11V5P) ∧
    ((p256HashToCurveSuite dstJ11).hashToCurve j11V5Msg).map P256.toRaw = some (some j11V5P) := by
  have hq0 : mapToCurveSimpleSWUP256Raw j11V5U0 = j11V5Q0 := by decide +kernel
  have hq1 : mapToCurveSimpleSWUP256Raw j11V5U1 = j11V5Q1 := by decide +kernel
  have hadd : P256.rawAdd (some j11V5Q0) (some j11V5Q1) = some j11V5P := by decide +kernel
  obtain ⟨hsum, hraw, hsuite⟩ := p256H2C_of_staged j11_v5_h2f_eq (by decide) (by decide)
    hq0 hq1 hadd
  exact ⟨j11_v5_expand_eq, j11_v5_h2f_eq, hq0, hq1, hsum, hraw, hsuite⟩

/-! ### 2. Official RFC 9380 Appendix K.3 (`expand_message_xmd(SHA-512)`) & oversize-DST SHA-512 -/

private def dstK3 : List Byte :=
  [0x51, 0x55, 0x55, 0x58, 0x2d, 0x56, 0x30, 0x31,
   0x2d, 0x43, 0x53, 0x30, 0x32, 0x2d, 0x77, 0x69,
   0x74, 0x68, 0x2d, 0x65, 0x78, 0x70, 0x61, 0x6e,
   0x64, 0x65, 0x72, 0x2d, 0x53, 0x48, 0x41, 0x35,
   0x31, 0x32, 0x2d, 0x32, 0x35, 0x36]

private def msgAbc : List Byte := [0x61, 0x62, 0x63]

private def k3Abc32Out : List Byte :=
  [0x0d, 0xa7, 0x49, 0xf1, 0x2f, 0xbe, 0x54, 0x83,
   0xeb, 0x06, 0x6a, 0x5f, 0x59, 0x50, 0x55, 0x67,
   0x9b, 0x97, 0x6e, 0x93, 0xab, 0xe9, 0xbe, 0x6f,
   0x0f, 0x63, 0x18, 0xbc, 0xe7, 0xac, 0xa8, 0xdc]

private def k3Empty128B0 : List Byte :=
  [0x6d, 0xa3, 0xac, 0xe8, 0x88, 0xd9, 0x08, 0xc8,
   0xeb, 0xed, 0xdf, 0xb1, 0x16, 0x05, 0x75, 0x7c,
   0x1e, 0xd4, 0x5e, 0x75, 0x41, 0x98, 0x20, 0x86,
   0x4d, 0x0e, 0xad, 0x62, 0xf4, 0xb8, 0xe7, 0x2b,
   0xe4, 0x9c, 0x7e, 0x1c, 0xa7, 0x78, 0x69, 0x8a,
   0x2a, 0xb1, 0x7c, 0xda, 0x4a, 0x3f, 0x32, 0x8a,
   0xdf, 0x30, 0xcf, 0xe7, 0xce, 0x2a, 0x0a, 0x54,
   0x0f, 0x6e, 0x45, 0x8b, 0x02, 0x68, 0xbe, 0x00]

private def k3Empty128B1 : List Byte :=
  [0x41, 0xb0, 0x37, 0xd1, 0x73, 0x4a, 0x5f, 0x8d,
   0xf2, 0x25, 0xdd, 0x8c, 0x7d, 0xe3, 0x8f, 0x85,
   0x1e, 0xfd, 0xb4, 0x5c, 0x37, 0x28, 0x87, 0xbe,
   0x65, 0x52, 0x12, 0xd0, 0x72, 0x51, 0xb9, 0x21,
   0xb0, 0x52, 0xb6, 0x2e, 0xae, 0xd9, 0x9b, 0x46,
   0xf7, 0x2f, 0x2e, 0xf4, 0xcc, 0x96, 0xbf, 0xaf,
   0x25, 0x4e, 0xbb, 0xbe, 0xc0, 0x91, 0xe1, 0xa3,
   0xb9, 0xe4, 0xfb, 0x5e, 0x5b, 0x61, 0x9d, 0x2e]

private def k3Empty128B2 : List Byte :=
  [0x0c, 0x54, 0x14, 0x80, 0x0a, 0x1d, 0x88, 0x2b,
   0x62, 0xbb, 0x5c, 0xd1, 0x77, 0x8f, 0x09, 0x8b,
   0x8e, 0xb6, 0xcb, 0x39, 0x9d, 0x5d, 0x9d, 0x18,
   0xf5, 0xd5, 0x84, 0x2c, 0xf5, 0xd1, 0x3d, 0x7e,
   0xb0, 0x0a, 0x7c, 0xff, 0x85, 0x9b, 0x60, 0x5d,
   0xa6, 0x78, 0xb3, 0x18, 0xbd, 0x0e, 0x65, 0xeb,
   0xff, 0x70, 0xbe, 0xc8, 0x8c, 0x75, 0x3b, 0x15,
   0x9a, 0x80, 0x5d, 0x2c, 0x89, 0xc5, 0x59, 0x61]

private def k3Abc128B0 : List Byte :=
  [0xe7, 0xce, 0x11, 0x5c, 0xef, 0xb9, 0x67, 0xd9,
   0xff, 0x65, 0xe7, 0x33, 0x3e, 0xbe, 0xf1, 0x83,
   0x7f, 0x0e, 0x66, 0xfe, 0xbd, 0x7e, 0x2d, 0xd3,
   0xf8, 0x96, 0x0b, 0xe0, 0x14, 0x64, 0x56, 0x78,
   0xf2, 0xae, 0xc6, 0x46, 0x3a, 0xbd, 0xc7, 0xd5,
   0xfc, 0xd7, 0x0e, 0xa2, 0x37, 0x75, 0x6c, 0x0f,
   0xb0, 0x39, 0x33, 0x37, 0x8a, 0xa2, 0xac, 0x15,
   0x19, 0x97, 0x28, 0xea, 0x1c, 0x7e, 0xf2, 0x07]

private def k3Abc128B1 : List Byte :=
  [0x7f, 0x1d, 0xdd, 0xd1, 0x3c, 0x08, 0xb5, 0x43,
   0xf2, 0xe2, 0x03, 0x7b, 0x14, 0xce, 0xfb, 0x25,
   0x5b, 0x44, 0xc8, 0x3c, 0xc3, 0x97, 0xc1, 0x78,
   0x6d, 0x97, 0x56, 0x53, 0xe3, 0x6a, 0x6b, 0x11,
   0xbd, 0xd7, 0x73, 0x2d, 0x8b, 0x38, 0xad, 0xb4,
   0xa0, 0xed, 0xc2, 0x6a, 0x0c, 0xef, 0x4b, 0xb4,
   0x52, 0x17, 0x13, 0x54, 0x56, 0xe5, 0x8f, 0xbc,
   0xa1, 0x70, 0x3c, 0xd6, 0x03, 0x2c, 0xb1, 0x34]

private def k3Abc128B2 : List Byte :=
  [0x7e, 0xe7, 0x20, 0xb8, 0x79, 0x72, 0xd6, 0x3f,
   0xbf, 0x23, 0x25, 0x87, 0x04, 0x3e, 0xd2, 0x90,
   0x1b, 0xce, 0x7f, 0x22, 0x61, 0x0c, 0x04, 0x19,
   0x75, 0x1c, 0x06, 0x59, 0x22, 0xb4, 0x88, 0x43,
   0x18, 0x51, 0x04, 0x13, 0x10, 0xad, 0x65, 0x9e,
   0x4b, 0x23, 0x52, 0x0e, 0x17, 0x72, 0xab, 0x29,
   0xdc, 0xde, 0xb2, 0x00, 0x22, 0x22, 0xa3, 0x63,
   0xf0, 0xc2, 0xb1, 0xc9, 0x72, 0xb3, 0xef, 0xe1]

/-- Official RFC 9380 Appendix K.3 [FazHernandezScottSullivanWahbyWood2023]
(`expand_message_xmd(SHA-512)`, `DST = "QUUX-V01-CS02-with-expander-SHA512-256"`): verifies
`msg = "abc"` at `lenInBytes = 32` and multi-block 2-round (`b₁ || b₂`) `lenInBytes = 128` outputs
for `msg = ""` and `msg = "abc"`. -/
theorem rfc9380_k3_sha512_abc_and_multiblock :
    expandMessageXmdSHA512 msgAbc dstK3 32 = some k3Abc32Out ∧
    expandMessageXmdSHA512 [] dstK3 128 = some (k3Empty128B1 ++ k3Empty128B2) ∧
    expandMessageXmdSHA512 msgAbc dstK3 128 = some (k3Abc128B1 ++ k3Abc128B2) := by
  refine ⟨by decide +kernel, ?_, ?_⟩
  · exact expandXmdSHA512_128_eq (b0 := k3Empty128B0) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact expandXmdSHA512_128_eq (b0 := k3Abc128B0) (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

-- Spec-derived 256-byte (> 255B) oversized DST for SHA-512:
-- `"QUUX-V01-CS02-with-expander-SHA512-256-long-DST-" ++ "1"^208`.
private def dstK3Long : List Byte :=
  [0x51, 0x55, 0x55, 0x58, 0x2d, 0x56, 0x30, 0x31,
   0x2d, 0x43, 0x53, 0x30, 0x32, 0x2d, 0x77, 0x69,
   0x74, 0x68, 0x2d, 0x65, 0x78, 0x70, 0x61, 0x6e,
   0x64, 0x65, 0x72, 0x2d, 0x53, 0x48, 0x41, 0x35,
   0x31, 0x32, 0x2d, 0x32, 0x35, 0x36, 0x2d, 0x6c,
   0x6f, 0x6e, 0x67, 0x2d, 0x44, 0x53, 0x54, 0x2d] ++ List.replicate 208 0x31

private def dstK3LongNorm : List Byte :=
  [0xcb, 0x17, 0x6b, 0x44, 0x60, 0x52, 0xcb, 0x00,
   0x9a, 0x36, 0x78, 0x94, 0x24, 0x2b, 0xc5, 0xa3,
   0x95, 0xf1, 0x67, 0x62, 0x30, 0xcd, 0xc4, 0x1c,
   0x86, 0x8e, 0x50, 0x9d, 0xe7, 0x1d, 0x72, 0xad,
   0x2c, 0xeb, 0x2e, 0xb6, 0x7f, 0xc7, 0x5e, 0x9f,
   0x4d, 0x0f, 0x74, 0x0a, 0x51, 0x56, 0x31, 0x74,
   0xfa, 0x4b, 0xc3, 0x06, 0xba, 0x6d, 0x62, 0xc2,
   0x40, 0x93, 0x5c, 0xab, 0x29, 0xe9, 0xcb, 0x8d]

private def k3Long32B0 : List Byte :=
  [0xd2, 0x0c, 0xea, 0x91, 0x7f, 0x9d, 0x36, 0x3a,
   0x67, 0x1c, 0x02, 0x52, 0x3e, 0xa6, 0x8a, 0x63,
   0xd0, 0x2b, 0x56, 0xdb, 0xcb, 0x85, 0xc3, 0xe3,
   0x31, 0x60, 0x1a, 0x40, 0xde, 0xa1, 0x96, 0xec,
   0x5d, 0xac, 0x1a, 0x62, 0xf0, 0x6d, 0xec, 0xdd,
   0xe9, 0x19, 0xd9, 0x47, 0x55, 0xeb, 0xbb, 0x8a,
   0x46, 0x23, 0x94, 0xc0, 0x7b, 0xa3, 0x95, 0x84,
   0xd7, 0x26, 0xfa, 0xc6, 0x05, 0xc4, 0x1e, 0x28]

private def k3Long32B1 : List Byte :=
  [0xdb, 0xca, 0x46, 0xd0, 0xbb, 0x03, 0x28, 0xfc,
   0xad, 0xef, 0x19, 0x4e, 0x5a, 0x1c, 0xbb, 0xff,
   0x8f, 0xe1, 0x7e, 0x45, 0x9e, 0xeb, 0xf4, 0xd9,
   0x9f, 0xe7, 0xdc, 0xc9, 0x9d, 0xce, 0x50, 0x43,
   0x12, 0x3c, 0x9e, 0xec, 0x1d, 0xca, 0x59, 0xb5,
   0x97, 0x09, 0xdb, 0x9c, 0xc6, 0x1f, 0x61, 0x54,
   0x34, 0x77, 0x82, 0xe4, 0xa8, 0x60, 0xf3, 0x0d,
   0x53, 0xc9, 0xbf, 0x8e, 0x12, 0x70, 0xa0, 0xe0]

private def k3Long32Out : List Byte := k3Long32B1.take 32

/-- Spec-derived RFC 9380 Section 5.3.3 oversized-DST (`256 > 255` bytes) check under SHA-512:
verifies `normalizeDstXmd SHA2.sha512Bytes` hashes `oversizeDstPrefix ++ dstK3Long` to its 64-byte
digest and agrees with passing the normalized 64-byte DST directly to `expandMessageXmdSHA512`. -/
theorem rfc9380_k3_sha512_oversize_dst_256B :
    dstK3Long.length = 256 ∧
    normalizeDstXmd SHA2.sha512Bytes dstK3Long = dstK3LongNorm ∧
    expandMessageXmdSHA512 [] dstK3Long 32 = some k3Long32Out ∧
    expandMessageXmdSHA512 [] dstK3LongNorm 32 = some k3Long32Out := by
  have hlen : dstK3Long.length = 256 := by
    rw [dstK3Long, List.length_append, List.length_replicate]
    decide
  have hover : ¬ dstK3Long.length ≤ 255 := by rw [hlen]; decide
  have hsha : SHA2.sha512Bytes (oversizeDstPrefix ++ dstK3Long) = dstK3LongNorm := by
    decide +kernel
  have hnorm : normalizeDstXmd SHA2.sha512Bytes dstK3Long = dstK3LongNorm := by
    simp only [normalizeDstXmd, ite_eq_right hover, hsha]
  have hb0 : SHA2.sha512Bytes (List.replicate 128 0 ++ [] ++ [0x00, 0x20] ++ [0x00] ++
      (dstK3LongNorm ++ [⟨dstK3LongNorm.length % 256, Nat.mod_lt _ (by decide)⟩])) =
      k3Long32B0 := by
    decide +kernel
  have hb1 : SHA2.sha512Bytes (k3Long32B0 ++ [0x01] ++
      (dstK3LongNorm ++ [⟨dstK3LongNorm.length % 256, Nat.mod_lt _ (by decide)⟩])) =
      k3Long32B1 := by
    decide +kernel
  have hexpLong : expandMessageXmdSHA512 [] dstK3Long 32 = some k3Long32Out :=
    expandXmdSHA512_32_eq hnorm (by decide) hb0 hb1
  have hexpNorm : expandMessageXmdSHA512 [] dstK3LongNorm 32 = some k3Long32Out :=
    expandXmdSHA512_32_eq (normalizeDstXmd_of_le _ (by decide)) (by decide) hb0 hb1
  exact ⟨hlen, hnorm, hexpLong, hexpNorm⟩

/-! ### 3. Single-map `encodeToCurve` vs. `hashToCurve` separation and 1-bit tamper checks -/

private def j11V3EncB0 : List Byte :=
  [0xb3, 0x51, 0x90, 0x36, 0x45, 0xde, 0x3b, 0xc1,
   0x89, 0xf9, 0x57, 0xfd, 0x6a, 0xcc, 0xcd, 0xa1,
   0x2d, 0x41, 0x4e, 0x4d, 0x48, 0x16, 0x7b, 0x24,
   0xf4, 0x74, 0x00, 0xd3, 0x4a, 0x8c, 0xd5, 0xec]

private def j11V3EncB1 : List Byte :=
  [0x5f, 0x24, 0x8f, 0x6e, 0x00, 0xf2, 0xdd, 0xe4,
   0x06, 0x82, 0x68, 0xc2, 0x3b, 0x54, 0x28, 0x6e,
   0x94, 0xeb, 0x38, 0x32, 0x2d, 0x24, 0xac, 0x03,
   0x59, 0x4c, 0x25, 0x8e, 0x67, 0x35, 0xc9, 0x02]

private def j11V3EncB2 : List Byte :=
  [0xd2, 0x13, 0x6d, 0xca, 0x50, 0x52, 0x37, 0x45,
   0xf5, 0xcc, 0x47, 0x41, 0x0b, 0x53, 0x9b, 0x47,
   0x1a, 0x0d, 0x37, 0xfa, 0x84, 0x77, 0xb4, 0x57,
   0xbc, 0x4d, 0x59, 0x77, 0x18, 0xef, 0x9f, 0x04]

private def j11V3EncU0 : ℕ :=
  0x7027f34deb4e1ad2f934b83c5fc0825d4e85fb76b069a497fd418de6ee059d09

private def j11V3EncQ0 : P256.AffineNat :=
  ⟨0xae050f31707f72bd48d80415e64ffc603cc8df47518a819fcb8966d2c20c4d29,
   0xfaaac5e73f1226d8da6bdae6de202b90be485083d8768d7d27c3659b61a5cced⟩

/-- Spec-derived RFC 9380 Section 3 separation between single-map `encodeToCurve` and random-oracle
`hashToCurve` on Vector 3 (`"abcdef0123456789"`): verifies exact `encodeToCurve` point `j11V3EncQ0`
(with `lenInBytes = 48` domain-separating `u₀` from `hashToCurve`'s `lenInBytes = 96`) and proves
`encodeToCurve ≠ hashToCurve`. -/
theorem rfc9380_encodeToCurve_ne_hashToCurve_vec3 :
    ((p256HashToCurveSuite dstJ11).encodeToCurve j11V3Msg).map P256.toRaw = some (some j11V3EncQ0) ∧
    (p256HashToCurveSuite dstJ11).encodeToCurve j11V3Msg ≠
      (p256HashToCurveSuite dstJ11).hashToCurve j11V3Msg := by
  have hb0 : SHA2.sha256Bytes (List.replicate 64 0 ++ j11V3Msg ++ [0x00, 0x30] ++ [0x00] ++
      (dstJ11 ++ [⟨dstJ11.length % 256, Nat.mod_lt _ (by decide)⟩])) = j11V3EncB0 := by
    decide +kernel
  have hb1 : SHA2.sha256Bytes (j11V3EncB0 ++ [0x01] ++
      (dstJ11 ++ [⟨dstJ11.length % 256, Nat.mod_lt _ (by decide)⟩])) = j11V3EncB1 := by
    decide +kernel
  have hb2 : SHA2.sha256Bytes (xorBytes j11V3EncB0 j11V3EncB1 ++ [0x02] ++
      (dstJ11 ++ [⟨dstJ11.length % 256, Nat.mod_lt _ (by decide)⟩])) = j11V3EncB2 := by
    decide +kernel
  have hexp : expandMessageXmdSHA256 j11V3Msg dstJ11 48 =
      some ((j11V3EncB1 ++ j11V3EncB2).take 48) :=
    expandXmd_twoBlock_eq (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) hb0 hb1 hb2
  have h2f : hashToFieldPrime expandMessageXmdSHA256 p256P 48 dstJ11 j11V3Msg 1 =
      some [j11V3EncU0] := by
    simp only [hashToFieldPrime, show 1 * 48 = 48 by decide, hexp]
    decide +kernel
  have hq0 : mapToCurveSimpleSWUP256Raw j11V3EncU0 = j11V3EncQ0 := by decide +kernel
  have hu0 : j11V3EncU0 < p256P := by decide
  have henc : ((p256HashToCurveSuite dstJ11).encodeToCurve j11V3Msg).map P256.toRaw =
      some (some j11V3EncQ0) := by
    dsimp only [HashToCurveSuite.encodeToCurve, p256HashToCurveSuite]
    rw [h2f]
    change some (P256.toRaw (mapToCurveSimpleSWUP256 (j11V3EncU0 : Fp256))) = some (some j11V3EncQ0)
    rw [toRaw_mapToCurveSimpleSWUP256, ZMod.val_natCast_of_lt hu0, hq0]
  refine ⟨henc, fun heq => ?_⟩
  have hraw := congrArg (Option.map P256.toRaw) heq
  rw [henc, rfc9380_j11_vec3_abcdef0123456789.2.2.2.2.2.2] at hraw
  exact absurd hraw (by decide)

private def dstJ11Flip : List Byte := 0x50 :: dstJ11.tail
private def j11V3MsgFlip : List Byte := 0x60 :: j11V3Msg.tail
private def dstK3Flip : List Byte := 0x50 :: dstK3.tail
private def msgAbcFlip : List Byte := 0x60 :: msgAbc.tail

private def dstFlipB0 : List Byte :=
  [0x87, 0xbc, 0xa5, 0x8d, 0xbe, 0x84, 0x2f, 0xf4,
   0x3d, 0x75, 0x18, 0x12, 0x62, 0x2f, 0xe2, 0x00,
   0x78, 0x79, 0x14, 0xd8, 0x52, 0xaf, 0x4b, 0x21,
   0xa8, 0x9b, 0x07, 0x64, 0x26, 0x31, 0x9e, 0x78]

private def dstFlipB1 : List Byte :=
  [0x34, 0xcc, 0xc7, 0x64, 0xa0, 0x12, 0xe7, 0x77,
   0x00, 0xdc, 0xff, 0x69, 0xff, 0xbb, 0x68, 0x13,
   0xb0, 0x04, 0x54, 0x39, 0x61, 0x01, 0x80, 0xb0,
   0xb6, 0x7b, 0x4b, 0xde, 0x05, 0x33, 0x6b, 0xc0]

private def dstFlipB2 : List Byte :=
  [0xc7, 0x8a, 0xc4, 0x67, 0xc4, 0x6d, 0x57, 0x61,
   0x94, 0x87, 0xbf, 0x01, 0x78, 0xfa, 0x8d, 0x41,
   0xdb, 0x7e, 0xa1, 0xb2, 0xa7, 0xd2, 0x6e, 0x08,
   0x28, 0x40, 0x8d, 0x86, 0x19, 0x05, 0x9e, 0x00]

private def dstFlipB3 : List Byte :=
  [0xb6, 0xc7, 0x8e, 0x1e, 0x79, 0x89, 0x54, 0xcc,
   0x0d, 0x60, 0xe0, 0x12, 0x7c, 0x92, 0xb0, 0x1d,
   0x34, 0x33, 0xcf, 0x45, 0x42, 0x7b, 0xde, 0xfe,
   0xd7, 0x69, 0x90, 0xf3, 0x7b, 0x6a, 0x5d, 0x8f]

private def msgFlipB0 : List Byte :=
  [0xc8, 0x36, 0xeb, 0x4d, 0xd9, 0xd9, 0xf1, 0xca,
   0x22, 0x47, 0x50, 0x05, 0xd2, 0xac, 0x7f, 0x03,
   0x2d, 0x2d, 0x07, 0x5d, 0x9b, 0xe0, 0x42, 0xdc,
   0x2c, 0x30, 0x3a, 0xa3, 0xd2, 0x83, 0xe2, 0xcd]

private def msgFlipB1 : List Byte :=
  [0xbc, 0x9f, 0x06, 0xf4, 0x6c, 0xc9, 0x11, 0x0c,
   0xf4, 0xf9, 0x47, 0x4b, 0xb7, 0xc8, 0x4a, 0x3a,
   0x34, 0x9e, 0x7b, 0x08, 0x8d, 0xf8, 0x82, 0xeb,
   0x58, 0x57, 0x5c, 0xd9, 0xbe, 0xd1, 0x06, 0xa4]

private def msgFlipB2 : List Byte :=
  [0x22, 0xc1, 0xd1, 0xbd, 0x98, 0x7f, 0x86, 0x9b,
   0x9a, 0x86, 0x65, 0xd5, 0x99, 0x50, 0x22, 0xbc,
   0xd9, 0x84, 0xb2, 0x9a, 0xd6, 0x82, 0xc1, 0x0c,
   0x14, 0x44, 0xb9, 0x8e, 0xfb, 0xee, 0x87, 0xbb]

private def msgFlipB3 : List Byte :=
  [0x1b, 0xd8, 0x3d, 0x74, 0xc1, 0x86, 0x31, 0x12,
   0xe5, 0xa0, 0x36, 0x18, 0x6f, 0xef, 0xeb, 0xfd,
   0x75, 0x9b, 0x24, 0x3a, 0xc2, 0xf9, 0x1c, 0xe6,
   0x74, 0x93, 0xaf, 0x71, 0x0b, 0x04, 0xca, 0xc1]

/-- Spec-derived 1-bit DST and message tamper sensitivity checks on RFC 9380
`P256_XMD:SHA-256_SSWU_RO_` (`expandMessageXmdSHA256`, `p256HashToCurveRaw`, and
`HashToCurveSuite.hashToCurve`) and `expandMessageXmdSHA512`. -/
theorem rfc9380_dst_and_msg_bitflip_tamper :
    expandMessageXmdSHA256 j11V3Msg dstJ11Flip 96 ≠ some (j11V3B1 ++ j11V3B2 ++ j11V3B3) ∧
    expandMessageXmdSHA256 j11V3MsgFlip dstJ11 96 ≠ some (j11V3B1 ++ j11V3B2 ++ j11V3B3) ∧
    p256HashToCurveRaw dstJ11Flip j11V3Msg ≠ some (some j11V3P) ∧
    p256HashToCurveRaw dstJ11 j11V3MsgFlip ≠ some (some j11V3P) ∧
    (p256HashToCurveSuite dstJ11Flip).hashToCurve j11V3Msg ≠
      (p256HashToCurveSuite dstJ11).hashToCurve j11V3Msg ∧
    (p256HashToCurveSuite dstJ11).hashToCurve j11V3MsgFlip ≠
      (p256HashToCurveSuite dstJ11).hashToCurve j11V3Msg ∧
    expandMessageXmdSHA512 msgAbc dstK3Flip 32 ≠ some k3Abc32Out ∧
    expandMessageXmdSHA512 msgAbcFlip dstK3 32 ≠ some k3Abc32Out := by
  have hdstExp : expandMessageXmdSHA256 j11V3Msg dstJ11Flip 96 =
      some (dstFlipB1 ++ dstFlipB2 ++ dstFlipB3) :=
    expandXmdSHA256_96_eq (b0 := dstFlipB0) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hmsgExp : expandMessageXmdSHA256 j11V3MsgFlip dstJ11 96 =
      some (msgFlipB1 ++ msgFlipB2 ++ msgFlipB3) :=
    expandXmdSHA256_96_eq (b0 := msgFlipB0) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hdstRaw : p256HashToCurveRaw dstJ11Flip j11V3Msg ≠ some (some j11V3P) := by
    simp only [p256HashToCurveRaw, hashToFieldPrime, show 2 * 48 = 96 by decide, hdstExp]
    decide +kernel
  have hmsgRaw : p256HashToCurveRaw dstJ11 j11V3MsgFlip ≠ some (some j11V3P) := by
    simp only [p256HashToCurveRaw, hashToFieldPrime, show 2 * 48 = 96 by decide, hmsgExp]
    decide +kernel
  refine ⟨by rw [hdstExp]; decide, by rw [hmsgExp]; decide, hdstRaw, hmsgRaw, ?_, ?_,
    by decide +kernel, by decide +kernel⟩
  · intro heq
    have hraw := congrArg (Option.map P256.toRaw) heq
    rw [← p256HashToCurveRaw_eq, ← p256HashToCurveRaw_eq,
      rfc9380_j11_vec3_abcdef0123456789.2.2.2.2.2.1] at hraw
    exact hdstRaw hraw
  · intro heq
    have hraw := congrArg (Option.map P256.toRaw) heq
    rw [← p256HashToCurveRaw_eq, ← p256HashToCurveRaw_eq,
      rfc9380_j11_vec3_abcdef0123456789.2.2.2.2.2.1] at hraw
    exact hmsgRaw hraw

end CslibFrontierTests.Crypto.Vectors.RFC9380HashToCurveExt
