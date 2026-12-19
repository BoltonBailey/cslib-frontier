/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test)

import CslibFrontier.Crypto.Primitives.Curves.BLS12381
import CslibFrontier.Crypto.Primitives.Curves.HashToCurve

/-!
# Verified NIST P-256, BLS12-381, and RFC 9380 test vectors

Official test vectors against the canonical definitions in `Cslib.Crypto.P256`,
`Cslib.Crypto.BLS12381`, and `Cslib.Crypto.HashToCurve`, all proved in the Lean kernel via
`decide` / `decide +kernel` (zero `native_decide`, zero `#guard`, zero `import all`):

* **NIST P-256 (NIST SP 800-186 / FIPS 186-5 / SEC 1 / RFC 6979):** `2 • G`, `3 • G`, RFC 6979
  scalar multiplication `d • G = Q`, SEC 1 compressed and uncompressed encodings of `G`,
  round-trips, and rejection of malformed, non-canonical (`x = p256P`), and off-curve uncompressed
  (`(0, 0)`) and compressed (`x = 1`) byte strings.
* **BLS12-381:** scalar multiples (`2 • G₁`, `3 • G₁`, `2 • G₂`, `3 • G₂`) verified against
  Mathlib's `WeierstrassCurve.Affine.Point` group law.
* **RFC 9380 Hash-to-Curve:** `expandMessageXmd` abort boundaries (`ell > 255`, `len > 65535`),
  end-to-end Appendix K.1 (`expand_message_xmd(SHA-256)`, `len = 32` and `128`), Appendix K.2
  (256-byte oversize DST), Appendix K.3 (`expand_message_xmd(SHA-512)`), and end-to-end Appendix
  J.1.1 (`P256_XMD:SHA-256_SSWU_RO_` `expandMessageXmdSHA256`, `hashToFieldPrime`, Simplified SWU
  `mapToCurveSimpleSWUP256Raw`, point addition `Q₀ + Q₁ = P`, and
  `(p256HashToCurveSuite dstJ11).hashToCurve`) for `msg = ""` and `msg = "abc"`.
-/

-- This test module verifies concrete vectors and exports no library declarations.
set_option linter.privateModule false

namespace P256BLS12Vectors

open Cslib.Crypto Cslib.Crypto.ShortWeierstrassRaw

/-! ### NIST P-256 vectors (FIPS 186-5, SEC 1, RFC 6979) -/

section P256Vectors

open Cslib.Crypto.P256

private def p256_2Gx : ℕ :=
  0x7cf27b188d034f7e8a52380304b51ac3c08969e277f21b35a60b48fc47669978

private def p256_2Gy : ℕ :=
  0x07775510db8ed040293d9ac69f7430dbba7dade63ce982299e04b79d227873d1

private def p256_3Gx : ℕ :=
  0x5ecbe4d1a6330a44c8f7ef951d4bf165e6c6b721efada985fb41661bc6e7fd6c

private def p256_3Gy : ℕ :=
  0x8734640c4998ff7e374b06ce1a64a2ecd82ab036384fb83d9a79b127a27d5032

private def rfc6979_d : ℕ :=
  0xc9afa9d845ba75166b5c215767b1d6934e50c3db36e89b127b8a622b120f6721

private def rfc6979_Qx : ℕ :=
  0x60fed4ba255a9d31c961eb74c6356d68c049b8923b61fa6ce669622e60f29fb6

private def rfc6979_Qy : ℕ :=
  0x7903fe1008b8bc99a41ae9e95628bc64f2f1b20c2d7e9f5177a3c294d4462299

private def p256_x1_rhs : ℕ := (1 + p256ANat + p256BNat) % p256P

private def p256_G_compressed : List Byte := [
    0x03, 0x6b, 0x17, 0xd1, 0xf2, 0xe1, 0x2c, 0x42,
    0x47, 0xf8, 0xbc, 0xe6, 0xe5, 0x63, 0xa4, 0x40,
    0xf2, 0x77, 0x03, 0x7d, 0x81, 0x2d, 0xeb, 0x33,
    0xa0, 0xf4, 0xa1, 0x39, 0x45, 0xd8, 0x98, 0xc2,
    0x96
  ]

private def p256_G_uncompressed : List Byte := [
    0x04, 0x6b, 0x17, 0xd1, 0xf2, 0xe1, 0x2c, 0x42,
    0x47, 0xf8, 0xbc, 0xe6, 0xe5, 0x63, 0xa4, 0x40,
    0xf2, 0x77, 0x03, 0x7d, 0x81, 0x2d, 0xeb, 0x33,
    0xa0, 0xf4, 0xa1, 0x39, 0x45, 0xd8, 0x98, 0xc2,
    0x96, 0x4f, 0xe3, 0x42, 0xe2, 0xfe, 0x1a, 0x7f,
    0x9b, 0x8e, 0xe7, 0xeb, 0x4a, 0x7c, 0x0f, 0x9e,
    0x16, 0x2b, 0xce, 0x33, 0x57, 0x6b, 0x31, 0x5e,
    0xce, 0xcb, 0xb6, 0x40, 0x68, 0x37, 0xbf, 0x51,
    0xf5
  ]

example : P256.toRaw (2 • G) = some ⟨p256_2Gx, p256_2Gy⟩ := by
  have h := rawSmulAux_toRaw 4 2 G 0 (by decide)
  rw [zero_add, toRaw_G] at h
  simp only [P256.toRaw, ShortWeierstrassRaw.toRaw_zero] at h ⊢
  rw [← h]
  decide +kernel

example : P256.toRaw (3 • G) = some ⟨p256_3Gx, p256_3Gy⟩ := by
  have h := rawSmulAux_toRaw 4 3 G 0 (by decide)
  rw [zero_add, toRaw_G] at h
  simp only [P256.toRaw, ShortWeierstrassRaw.toRaw_zero] at h ⊢
  rw [← h]
  decide +kernel

example : P256.toRaw (rfc6979_d • G) = some ⟨rfc6979_Qx, rfc6979_Qy⟩ := by
  have h := rawSmulAux_toRaw 256 rfc6979_d G 0 (by decide)
  rw [zero_add, toRaw_G] at h
  simp only [P256.toRaw, ShortWeierstrassRaw.toRaw_zero] at h ⊢
  rw [← h]
  decide +kernel

private theorem p256_Gx_bytes_eq :
    (natToFixedBytesBE 32 p256GxNat).toList = p256_G_compressed.tail := by
  have h : i2osp 32 p256GxNat = some p256_G_compressed.tail := by decide +kernel
  rw [i2osp_eq_natToFixedBytesBE (by decide)] at h
  exact Option.some.inj h

private theorem p256_Gy_bytes_eq :
    (natToFixedBytesBE 32 p256GyNat).toList = p256_G_uncompressed.drop 33 := by
  have h : i2osp 32 p256GyNat = some (p256_G_uncompressed.drop 33) := by decide +kernel
  rw [i2osp_eq_natToFixedBytesBE (by decide)] at h
  exact Option.some.inj h

private theorem encodeCompressed_G_eq : encodeCompressed G = p256_G_compressed := by
  have hx : p256GxNat < p256P := by decide
  have hy : p256GyNat < p256P := by decide
  simp only [encodeCompressed, G, Gx, Gy, ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy,
    p256_Gx_bytes_eq]
  decide

private theorem encodeUncompressed_G_eq : encodeUncompressed G = p256_G_uncompressed := by
  have hx : p256GxNat < p256P := by decide
  have hy : p256GyNat < p256P := by decide
  simp only [encodeUncompressed, G, Gx, Gy, ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy,
    p256_Gx_bytes_eq, p256_Gy_bytes_eq]
  decide

example : encodeCompressed G = p256_G_compressed := encodeCompressed_G_eq
example : encodeUncompressed G = p256_G_uncompressed := encodeUncompressed_G_eq

example : decodeSEC1 [0x00] = some 0 := by decide

example : decodeSEC1 p256_G_compressed = some G := by
  rw [← encodeCompressed_G_eq, decodeSEC1_encodeCompressed]

example : decodeSEC1 p256_G_uncompressed = some G := by
  rw [← encodeUncompressed_G_eq, decodeSEC1_encodeUncompressed]

-- Malformed / invalid-prefix / wrong-length SEC 1 rejections.
example : decodeSEC1 [] = none := by decide
example : decodeSEC1 [0x05] = none := by decide
example : decodeSEC1 [0x04, 0x00] = none := by decide
example : decodeSEC1 [0x02, 0x00] = none := by decide

-- Non-canonical x = p256P (≥ p256P) compressed encoding rejected.
example : decodeSEC1 (0x02 :: (natToFixedBytesBE 32 p256P).toList) = none := by
  cases h : decodeSEC1 (0x02 :: (natToFixedBytesBE 32 p256P).toList) with
  | none => rfl
  | some P =>
    exfalso
    rcases (decodeSEC1_eq_some_iff _ P).mp h with h0 | h1
    · cases P with
      | zero => simp [encodeUncompressed] at h0
      | some x y _ =>
        simp only [encodeUncompressed, List.cons.injEq] at h0
        exact absurd h0.1 (by decide)
    · cases P with
      | zero => simp [encodeCompressed] at h1
      | some x y _ =>
        simp only [encodeCompressed, List.cons.injEq] at h1
        have hos := congrArg os2ip h1.2
        have hplt : p256P < 256 ^ 32 := p256P_lt_two_pow_256
        have hxlt : x.val < 256 ^ 32 := lt_trans (ZMod.val_lt x) p256P_lt_two_pow_256
        rw [os2ip_natToFixedBytesBE, Nat.mod_eq_of_lt hplt,
          os2ip_natToFixedBytesBE, Nat.mod_eq_of_lt hxlt] at hos
        exact Nat.ne_of_gt (ZMod.val_lt x) hos

-- Off-curve uncompressed point (x = 0, y = 0) rejected (`0² ≠ 0³ - 3·0 + b`).
example : decodeSEC1 (0x04 :: List.replicate 64 0x00) = none := by
  cases h : decodeSEC1 (0x04 :: List.replicate 64 0x00) with
  | none => rfl
  | some P =>
    exfalso
    rcases (decodeSEC1_eq_some_iff _ P).mp h with h0 | h1
    · cases P with
      | zero =>
        have hlen := congrArg List.length h0
        simp [encodeUncompressed] at hlen
      | some x y hns =>
        simp only [encodeUncompressed, List.cons.injEq] at h0
        have htake := congrArg (fun l => os2ip (l.take 32)) h0.2
        have hdrop := congrArg (fun l => os2ip (l.drop 32)) h0.2
        have hxlt : x.val < 256 ^ 32 := lt_trans (ZMod.val_lt x) p256P_lt_two_pow_256
        have hylt : y.val < 256 ^ 32 := lt_trans (ZMod.val_lt y) p256P_lt_two_pow_256
        have hx0 : x.val = 0 := by
          have h00 : os2ip ((List.replicate 64 (0x00 : Byte)).take 32) = 0 := by decide
          rw [h00, List.take_left' (FixedBytes.length_toList _), os2ip_natToFixedBytesBE,
            Nat.mod_eq_of_lt hxlt] at htake
          exact htake.symm
        have hy0 : y.val = 0 := by
          have h00 : os2ip ((List.replicate 64 (0x00 : Byte)).drop 32) = 0 := by decide
          rw [h00, List.drop_left' (FixedBytes.length_toList _), os2ip_natToFixedBytesBE,
            Nat.mod_eq_of_lt hylt] at hdrop
          exact hdrop.symm
        have hxF : x = 0 := ZMod.val_injective p256P (by simpa using hx0)
        have hyF : y = 0 := ZMod.val_injective p256P (by simpa using hy0)
        have heq := (P256Affine_equation_iff x y).mp ((P256Affine_nonsingular_iff x y).mp hns)
        rw [hxF, hyF, p256Cubic] at heq
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          add_zero, zero_add] at heq
        have hb0 : p256BNat % p256P ≠ 0 := by decide
        exact hb0 (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp heq.symm))
    · have hlen := congrArg List.length h1
      cases P with
      | zero => simp [encodeCompressed] at hlen
      | some _ _ _ => simp [encodeCompressed] at hlen

-- Off-curve compressed point (`x = 1`, where `1³ - 3·1 + b` is a non-square in `Fp256`) rejected.
example : decodeSEC1 (0x02 :: (natToFixedBytesBE 32 1).toList) = none := by
  cases h : decodeSEC1 (0x02 :: (natToFixedBytesBE 32 1).toList) with
  | none => rfl
  | some P =>
    exfalso
    rcases (decodeSEC1_eq_some_iff _ P).mp h with h0 | h1
    · have hlen := congrArg List.length h0
      cases P with
      | zero => simp [encodeUncompressed] at hlen
      | some _ _ _ => simp [encodeUncompressed] at hlen
    · cases P with
      | zero => simp [encodeCompressed] at h1
      | some x y hns =>
        simp only [encodeCompressed, List.cons.injEq] at h1
        have hos := congrArg os2ip h1.2
        have hxlt : x.val < 256 ^ 32 := lt_trans (ZMod.val_lt x) p256P_lt_two_pow_256
        have h1lt : (1 : ℕ) < 256 ^ 32 := by decide
        rw [os2ip_natToFixedBytesBE, Nat.mod_eq_of_lt h1lt,
          os2ip_natToFixedBytesBE, Nat.mod_eq_of_lt hxlt] at hos
        have hx1 : x = 1 := ZMod.val_injective p256P (by
          rw [← hos]
          have : (1 : ℕ) < p256P := by decide
          simpa using (ZMod.val_natCast_of_lt this).symm)
        have heq := (P256Affine_equation_iff x y).mp ((P256Affine_nonsingular_iff x y).mp hns)
        rw [hx1, p256Cubic] at heq
        have hsq : IsSquare ((1 : Fp256) ^ 3 + p256A * 1 + p256B) :=
          ⟨y, by rw [← pow_two, heq]⟩
        have hrt := sqrtFp256_sq_of_isSquare hsq
        have hrhs : (p256_x1_rhs : Fp256) = (1 : Fp256) ^ 3 + p256A * 1 + p256B := by
          simp only [p256_x1_rhs, ZMod.natCast_mod, Nat.cast_add, Nat.cast_one, natCast_p256ANat,
            p256B, one_pow, mul_one]
        rw [← hrhs] at hrt
        have hrhs_lt : p256_x1_rhs < p256P := Nat.mod_lt _ p256P_prime.pos
        rw [sqrtFp256, ZMod.val_natCast_of_lt hrhs_lt, pow_two, ← Nat.cast_mul,
          ← ZMod.natCast_mod] at hrt
        have hval := congrArg ZMod.val hrt
        rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ p256P_prime.pos),
          ZMod.val_natCast_of_lt hrhs_lt] at hval
        have hne : (Nat.powMod p256_x1_rhs sqrtExp p256P *
            Nat.powMod p256_x1_rhs sqrtExp p256P) % p256P ≠ p256_x1_rhs := by
          decide +kernel
        exact hne hval

end P256Vectors

/-! ### BLS12-381 vectors (`Fp2`, `G₁`, and `G₂`) -/

section BLS12Vectors

open Cslib.Crypto.BLS12381

private def bls12_2G1x : ℕ :=
  0x572cbea904d67468808c8eb50a9450c9721db309128012543902d0ac358a62ae28f75bb8f1c7c42c39a8c5529bf0f4e

private def bls12_2G1y : ℕ :=
  0x166a9d8cabc673a322fda673779d8e3822ba3ecb8670e461f73bb9021d5fd76a4c56d9d4cd16bd1bba86881979749d28

private def bls12_3G1x : ℕ :=
  0x9ece308f9d1f0131765212deca99697b112d61f9be9a5f1f3780a51335b3ff981747a0b2ca2179b96d2c0c9024e5224

private def bls12_3G1y : ℕ :=
  0x32b80d3a6f5b09f8a84623389c5f80ca69a0cddabc3097f9d9c27310fd43be6e745256c634af45ca3473b0590ae30d1

private def bls12_2G2x0 : ℕ :=
  0x1638533957d540a9d2370f17cc7ed5863bc0b995b8825e0ee1ea1e1e4d00dbae81f14b0bf3611b78c952aacab827a053

private def bls12_2G2x1 : ℕ :=
  0xa4edef9c1ed7f729f520e47730a124fd70662a904ba1074728114d1031e1572c6c886f6b57ec72a6178288c47c33577

private def bls12_2G2y0 : ℕ :=
  0x468fb440d82b0630aeb8dca2b5256789a66da69bf91009cbfe6bd221e47aa8ae88dece9764bf3bd999d95d71e4c9899

private def bls12_2G2y1 : ℕ :=
  0xf6d4552fa65dd2638b361543f887136a43253d9c66c411697003f7a13c308f5422e1aa0a59c8967acdefd8b6e36ccf3

private def bls12_3G2x0 : ℕ :=
  0x122915c824a0857e2ee414a3dccb23ae691ae54329781315a0c75df1c04d6d7a50a030fc866f09d516020ef82324afae

private def bls12_3G2x1 : ℕ :=
  0x9380275bbc8e5dcea7dc4dd7e0550ff2ac480905396eda55062650f8d251c96eb480673937cc6d9d6a44aaa56ca66dc

private def bls12_3G2y0 : ℕ :=
  0xb21da7955969e61010c7a1abc1a6f0136961d1e3b20b1a7326ac738fef5c721479dfd948b52fdf2455e44813ecfd892

private def bls12_3G2y1 : ℕ :=
  0x8f239ba329b3967fe48d718a36cfe5f62a7e42e0bf1c1ed714150a166bfbd6bcf6b3b58b975b9edea56d53f23a0e849

private def bls12_2G2x : Fp2Nat := ⟨bls12_2G2x0, bls12_2G2x1⟩
private def bls12_2G2y : Fp2Nat := ⟨bls12_2G2y0, bls12_2G2y1⟩
private def bls12_3G2x : Fp2Nat := ⟨bls12_3G2x0, bls12_3G2x1⟩
private def bls12_3G2y : Fp2Nat := ⟨bls12_3G2y0, bls12_3G2y1⟩

example : toRaw1 (2 • G1) = some ⟨bls12_2G1x, bls12_2G1y⟩ := by
  have h := rawSmul1Aux_toRaw1 4 2 G1 0 (by decide)
  rw [zero_add, toRaw1_G1] at h
  simp only [toRaw1, ShortWeierstrassRaw.toRaw_zero] at h ⊢
  rw [← h]
  decide +kernel

example : toRaw1 (3 • G1) = some ⟨bls12_3G1x, bls12_3G1y⟩ := by
  have h := rawSmul1Aux_toRaw1 4 3 G1 0 (by decide)
  rw [zero_add, toRaw1_G1] at h
  simp only [toRaw1, ShortWeierstrassRaw.toRaw_zero] at h ⊢
  rw [← h]
  decide +kernel

example : toRaw2 (2 • G2) = some ⟨bls12_2G2x, bls12_2G2y⟩ := by
  have h := rawSmul2Aux_toRaw2 4 2 G2 0 (by decide)
  rw [zero_add, toRaw2_G2] at h
  simp only [toRaw2, ShortWeierstrassRaw.toRaw_zero] at h ⊢
  rw [← h]
  decide +kernel

example : toRaw2 (3 • G2) = some ⟨bls12_3G2x, bls12_3G2y⟩ := by
  have h := rawSmul2Aux_toRaw2 4 3 G2 0 (by decide)
  rw [zero_add, toRaw2_G2] at h
  simp only [toRaw2, ShortWeierstrassRaw.toRaw_zero] at h ⊢
  rw [← h]
  decide +kernel

end BLS12Vectors

/-! ### RFC 9380 Hash-to-Curve vectors (Appendices K.1–K.3 and J.1.1) -/

section RFC9380Vectors

open Cslib.Crypto.P256 Cslib.Crypto.HashToCurve

private def msgEmpty : List Byte := []
private def msgABC : List Byte := [0x61, 0x62, 0x63]

private def dstK1 : List Byte := [
    0x51, 0x55, 0x55, 0x58, 0x2d, 0x56, 0x30, 0x31,
    0x2d, 0x43, 0x53, 0x30, 0x32, 0x2d, 0x77, 0x69,
    0x74, 0x68, 0x2d, 0x65, 0x78, 0x70, 0x61, 0x6e,
    0x64, 0x65, 0x72, 0x2d, 0x53, 0x48, 0x41, 0x32,
    0x35, 0x36, 0x2d, 0x31, 0x32, 0x38
  ]

private def vecK1Empty32 : List Byte := [
    0x68, 0xa9, 0x85, 0xb8, 0x7e, 0xb6, 0xb4, 0x69,
    0x52, 0x12, 0x89, 0x11, 0xf2, 0xa4, 0x41, 0x2b,
    0xbc, 0x30, 0x2a, 0x9d, 0x75, 0x96, 0x67, 0xf8,
    0x7f, 0x7a, 0x21, 0xd8, 0x03, 0xf0, 0x72, 0x35
  ]

private def vecK1ABC32 : List Byte := [
    0xd8, 0xcc, 0xab, 0x23, 0xb5, 0x98, 0x5c, 0xce,
    0xa8, 0x65, 0xc6, 0xc9, 0x7b, 0x6e, 0x5b, 0x83,
    0x50, 0xe7, 0x94, 0xe6, 0x03, 0xb4, 0xb9, 0x79,
    0x02, 0xf5, 0x3a, 0x8a, 0x0d, 0x60, 0x56, 0x15
  ]

private def vecK1Empty128 : List Byte := [
    0xaf, 0x84, 0xc2, 0x7c, 0xcf, 0xd4, 0x5d, 0x41,
    0x91, 0x4f, 0xdf, 0xf5, 0xdf, 0x25, 0x29, 0x3e,
    0x22, 0x1a, 0xfc, 0x53, 0xd8, 0xad, 0x2a, 0xc0,
    0x6d, 0x5e, 0x3e, 0x29, 0x48, 0x5d, 0xad, 0xbe,
    0xe0, 0xd1, 0x21, 0x58, 0x77, 0x13, 0xa3, 0xe0,
    0xdd, 0x4d, 0x5e, 0x69, 0xe9, 0x3e, 0xb7, 0xcd,
    0x4f, 0x5d, 0xf4, 0xcd, 0x10, 0x3e, 0x18, 0x8c,
    0xf6, 0x0c, 0xb0, 0x2e, 0xdc, 0x3e, 0xdf, 0x18,
    0xed, 0xa8, 0x57, 0x6c, 0x41, 0x2b, 0x18, 0xff,
    0xb6, 0x58, 0xe3, 0xdd, 0x6e, 0xc8, 0x49, 0x46,
    0x9b, 0x97, 0x9d, 0x44, 0x4c, 0xf7, 0xb2, 0x69,
    0x11, 0xa0, 0x8e, 0x63, 0xcf, 0x31, 0xf9, 0xdc,
    0xc5, 0x41, 0x70, 0x8d, 0x34, 0x91, 0x18, 0x44,
    0x72, 0xc2, 0xc2, 0x9b, 0xb7, 0x49, 0xd4, 0x28,
    0x6b, 0x00, 0x4c, 0xeb, 0x5e, 0xe6, 0xb9, 0xa7,
    0xfa, 0x5b, 0x64, 0x6c, 0x99, 0x3f, 0x0c, 0xed
  ]

private def dstK2Long : List Byte :=
  [
    0x51, 0x55, 0x55, 0x58, 0x2d, 0x56, 0x30, 0x31,
    0x2d, 0x43, 0x53, 0x30, 0x32, 0x2d, 0x77, 0x69,
    0x74, 0x68, 0x2d, 0x65, 0x78, 0x70, 0x61, 0x6e,
    0x64, 0x65, 0x72, 0x2d, 0x53, 0x48, 0x41, 0x32,
    0x35, 0x36, 0x2d, 0x31, 0x32, 0x38, 0x2d, 0x6c,
    0x6f, 0x6e, 0x67, 0x2d, 0x44, 0x53, 0x54, 0x2d
  ] ++ List.replicate 208 0x31

private def vecK2Empty32 : List Byte := [
    0xe8, 0xdc, 0x0c, 0x8b, 0x68, 0x6b, 0x7e, 0xf2,
    0x07, 0x40, 0x86, 0xfb, 0xdd, 0x2f, 0x30, 0xe3,
    0xf8, 0xbf, 0xbd, 0x3b, 0xdf, 0x17, 0x7f, 0x73,
    0xf0, 0x4b, 0x97, 0xce, 0x61, 0x8a, 0x3e, 0xd3
  ]

private def dstK3 : List Byte := [
    0x51, 0x55, 0x55, 0x58, 0x2d, 0x56, 0x30, 0x31,
    0x2d, 0x43, 0x53, 0x30, 0x32, 0x2d, 0x77, 0x69,
    0x74, 0x68, 0x2d, 0x65, 0x78, 0x70, 0x61, 0x6e,
    0x64, 0x65, 0x72, 0x2d, 0x53, 0x48, 0x41, 0x35,
    0x31, 0x32, 0x2d, 0x32, 0x35, 0x36
  ]

private def vecK3Empty32 : List Byte := [
    0x6b, 0x9a, 0x73, 0x12, 0x41, 0x1d, 0x92, 0xf9,
    0x21, 0xc6, 0xf6, 0x8c, 0xa0, 0xb6, 0x38, 0x07,
    0x30, 0xa1, 0xa4, 0xd9, 0x82, 0xc5, 0x07, 0x21,
    0x1a, 0x90, 0x96, 0x4c, 0x39, 0x41, 0x79, 0xba
  ]

private def dstJ11 : List Byte := [
    0x51, 0x55, 0x55, 0x58, 0x2d, 0x56, 0x30, 0x31,
    0x2d, 0x43, 0x53, 0x30, 0x32, 0x2d, 0x77, 0x69,
    0x74, 0x68, 0x2d, 0x50, 0x32, 0x35, 0x36, 0x5f,
    0x58, 0x4d, 0x44, 0x3a, 0x53, 0x48, 0x41, 0x2d,
    0x32, 0x35, 0x36, 0x5f, 0x53, 0x53, 0x57, 0x55,
    0x5f, 0x52, 0x4f, 0x5f
  ]

private def j11_empty_uniform : List Byte := [
    0xe9, 0xdb, 0x23, 0x39, 0xd6, 0x24, 0x0a, 0xa7,
    0xf9, 0x35, 0xf4, 0xf5, 0xd4, 0xbf, 0xd0, 0x02,
    0x98, 0x92, 0xa0, 0xa7, 0x38, 0x63, 0x95, 0xf6,
    0xc8, 0x0d, 0x1f, 0xbb, 0xdd, 0xfb, 0xbf, 0xe7,
    0x91, 0x1f, 0xb1, 0x90, 0x18, 0x94, 0xd8, 0x64,
    0x8f, 0x91, 0xa1, 0x78, 0x9e, 0x36, 0xae, 0x4c,
    0xc5, 0x45, 0xd0, 0x5b, 0xde, 0x0a, 0x59, 0x1a,
    0x05, 0xd7, 0x1b, 0x00, 0x33, 0xdb, 0x30, 0x0b,
    0xfb, 0x84, 0x16, 0xae, 0x59, 0xfe, 0x22, 0x02,
    0x8d, 0xc0, 0xd7, 0xf5, 0xf6, 0xe8, 0x7e, 0x2d,
    0xc7, 0xda, 0xe2, 0xc6, 0x19, 0x88, 0x27, 0x35,
    0x16, 0x29, 0x2a, 0x08, 0x99, 0xc2, 0x6f, 0xab
  ]

private def j11_abc_uniform : List Byte := [
    0x26, 0x18, 0xa3, 0x7b, 0x4a, 0x06, 0x92, 0x0b,
    0x34, 0x9c, 0x38, 0xa8, 0xf8, 0x64, 0x38, 0x9b,
    0x27, 0x9f, 0x7c, 0x1a, 0xcf, 0xb1, 0x75, 0xa9,
    0x3c, 0x45, 0xe1, 0xc6, 0xb0, 0x37, 0xaa, 0x6a,
    0x6c, 0x4e, 0x89, 0x34, 0xf5, 0xae, 0x70, 0x98,
    0x20, 0x9b, 0x3c, 0xf1, 0x30, 0x3a, 0x3d, 0x29,
    0x4a, 0x48, 0x8a, 0x23, 0x9e, 0x5f, 0xb5, 0xda,
    0xb4, 0xd1, 0xbd, 0x11, 0xb1, 0x8d, 0xd0, 0x17,
    0x6e, 0xb4, 0x97, 0x6a, 0xa1, 0x6b, 0x8b, 0x98,
    0x64, 0x84, 0xe0, 0x8c, 0x71, 0xb5, 0x3a, 0x4c,
    0x91, 0x68, 0xac, 0x6b, 0xca, 0x8d, 0x14, 0x28,
    0xb1, 0xbc, 0x5a, 0x7d, 0xb2, 0x87, 0x43, 0xdb
  ]

-- RFC 9380 Section 5.3.1 abort boundaries (`ell > 255`, `len_in_bytes > 65535`), kernel-checked.
example : dstK2Long.length = 256 := by
  rw [dstK2Long, List.length_append, List.length_replicate]
  decide
example : expandMessageXmdSHA256 msgEmpty dstK1 (255 * 32 + 1) = none := by decide
example : expandMessageXmdSHA512 msgEmpty dstK3 65536 = none := by decide

private theorem expandXmdLoop_step {H : List Byte → List Byte} {b0 dstPrime : List Byte}
    {rem idx : ℕ} {bPrev acc bi : List Byte}
    (hbi : H (xorBytes b0 bPrev ++ [⟨idx % 256, Nat.mod_lt _ (by decide)⟩] ++ dstPrime) = bi) :
    expandXmdLoop H b0 dstPrime (rem + 1) idx bPrev acc =
      expandXmdLoop H b0 dstPrime rem (idx + 1) bi (acc ++ bi) := by
  simp only [expandXmdLoop, hbi]

private theorem expandMessageXmdSHA256_of_b0_b1 {msg dst : List Byte} {lenInBytes rem : ℕ}
    (hdst : dst.length ≤ 255) (hell_le : (lenInBytes + 31) / 32 ≤ 255)
    (hlen_le : lenInBytes ≤ 65535) (hell_pos : 0 < (lenInBytes + 31) / 32)
    (hrem : (lenInBytes + 31) / 32 - 1 = rem)
    {b0 b1 : List Byte}
    (hb0 : SHA2.sha256Bytes (List.replicate 64 0 ++ msg ++
      (i2osp 2 lenInBytes).getD [] ++ [0x00] ++
      (dst ++ [⟨dst.length % 256, Nat.mod_lt _ (by decide)⟩])) = b0)
    (hb1 : SHA2.sha256Bytes (b0 ++ [0x01] ++
      (dst ++ [⟨dst.length % 256, Nat.mod_lt _ (by decide)⟩])) = b1) :
    expandMessageXmdSHA256 msg dst lenInBytes =
      some ((expandXmdLoop SHA2.sha256Bytes b0
        (dst ++ [⟨dst.length % 256, Nat.mod_lt _ (by decide)⟩]) rem 2 b1 b1).take lenInBytes) := by
  have h1 : ¬ ((lenInBytes + 31) / 32 > 255 ∨ lenInBytes > 65535 ∨ dst.length > 255) := by omega
  have h2 : (((lenInBytes + 31) / 32 == 0) : Bool) = false := beq_false_of_ne (by omega)
  have hadd : lenInBytes + 32 - 1 = lenInBytes + 31 := by omega
  simp only [expandMessageXmdSHA256, expandMessageXmd, normalizeDstXmd_of_le _ hdst,
    show ((32 == 0) : Bool) = false by decide, Bool.false_eq_true, ↓reduceIte,
    hadd, h1, h2, hrem, hb0, hb1]

private def b0K1Empty128 : List Byte := [
    0xba, 0xe4, 0x23, 0x92, 0xcd, 0xd9, 0x41, 0x07,
    0x1d, 0x3b, 0x34, 0x89, 0xf5, 0x4d, 0xbd, 0x61,
    0x34, 0x0b, 0x47, 0xce, 0xa1, 0x71, 0x1a, 0x77,
    0x1a, 0x3e, 0xeb, 0xe2, 0xed, 0xca, 0xf5, 0x01
  ]

private def b0J11Empty : List Byte := [
    0xf5, 0xb2, 0xb5, 0x71, 0x5d, 0xd4, 0xfc, 0x74,
    0x29, 0x92, 0xb2, 0xd5, 0xf6, 0xd1, 0xcf, 0x10,
    0xdd, 0xa7, 0xe6, 0x31, 0x11, 0x4d, 0xc0, 0xa2,
    0x03, 0x33, 0x94, 0x57, 0x97, 0xe2, 0x6d, 0xa7
  ]

private def b0J11ABC : List Byte := [
    0xa1, 0x9d, 0x67, 0x9f, 0xc1, 0xdb, 0x7f, 0x0e,
    0x1a, 0x1e, 0xb9, 0xb6, 0x19, 0xc3, 0x40, 0xf7,
    0x40, 0x3d, 0xe1, 0x2c, 0xda, 0x1d, 0xd5, 0x14,
    0x1e, 0x3e, 0xe4, 0xd1, 0x01, 0xf0, 0x06, 0x59
  ]

-- RFC 9380 Appendix K.1, K.2 (256-byte oversize DST), and K.3, kernel-checked via `decide +kernel`.
example : expandMessageXmdSHA256 msgEmpty dstK1 32 = some vecK1Empty32 := by decide +kernel
example : expandMessageXmdSHA256 msgABC dstK1 32 = some vecK1ABC32 := by decide +kernel
example : expandMessageXmdSHA256 msgEmpty dstK2Long 32 = some vecK2Empty32 := by decide +kernel
example : expandMessageXmdSHA512 msgEmpty dstK3 32 = some vecK3Empty32 := by decide +kernel

example : expandMessageXmdSHA256 msgEmpty dstK1 128 = some vecK1Empty128 := by
  have h := expandMessageXmdSHA256_of_b0_b1 (msg := msgEmpty) (dst := dstK1) (lenInBytes := 128)
    (rem := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
    (b0 := b0K1Empty128) (b1 := vecK1Empty128.take 32) (by decide +kernel) (by decide +kernel)
  rw [h, expandXmdLoop_step (bi := (vecK1Empty128.drop 32).take 32) (by decide +kernel),
    expandXmdLoop_step (bi := (vecK1Empty128.drop 64).take 32) (by decide +kernel),
    expandXmdLoop_step (bi := vecK1Empty128.drop 96) (by decide +kernel)]
  decide +kernel

-- RFC 9380 Appendix J.1.1: P256_XMD:SHA-256_SSWU_RO_, msg = "".
private def j11_empty_u0 : ℕ :=
  0xad5342c66a6dd0ff080df1da0ea1c04b96e0330dd89406465eeba11582515009
private def j11_empty_u1 : ℕ :=
  0x8c0f1d43204bd6f6ea70ae8013070a1518b43873bcd850aafa0a9e220e2eea5a
private def j11_empty_Q0 : P256.AffineNat :=
  ⟨0xab640a12220d3ff283510ff3f4b1953d09fad35795140b1c5d64f313967934d5,
   0xdccb558863804a881d4fff3455716c836cef230e5209594ddd33d85c565b19b1⟩
private def j11_empty_Q1 : P256.AffineNat :=
  ⟨0x51cce63c50d972a6e51c61334f0f4875c9ac1cd2d3238412f84e31da7d980ef5,
   0xb45d1a36d00ad90e5ec7840a60a4de411917fbe7c82c3949a6e699e5a1b66aac⟩
private def j11_empty_P : P256.AffineNat :=
  ⟨0x2c15230b26dbc6fc9a37051158c95b79656e17a1a920b11394ca91c44247d3e4,
   0x8a7a74985cc5c776cdfe4b1f19884970453912e9d31528c060be9ab5c43e8415⟩

private theorem j11_empty_expand :
    expandMessageXmdSHA256 msgEmpty dstJ11 96 = some j11_empty_uniform := by
  have h := expandMessageXmdSHA256_of_b0_b1 (msg := msgEmpty) (dst := dstJ11) (lenInBytes := 96)
    (rem := 2) (by decide) (by decide) (by decide) (by decide) (by decide)
    (b0 := b0J11Empty) (b1 := j11_empty_uniform.take 32) (by decide +kernel) (by decide +kernel)
  rw [h, expandXmdLoop_step (bi := (j11_empty_uniform.drop 32).take 32) (by decide +kernel),
    expandXmdLoop_step (bi := j11_empty_uniform.drop 64) (by decide +kernel)]
  decide +kernel

private theorem j11_empty_h2f :
    hashToFieldPrime expandMessageXmdSHA256 p256P 48 dstJ11 msgEmpty 2 =
      some [j11_empty_u0, j11_empty_u1] := by
  simp only [hashToFieldPrime, show 2 * 48 = 96 by decide, j11_empty_expand]
  decide +kernel

example : mapToCurveSimpleSWUP256Raw j11_empty_u0 = j11_empty_Q0 := by decide +kernel
example : mapToCurveSimpleSWUP256Raw j11_empty_u1 = j11_empty_Q1 := by decide +kernel

example : P256.toRaw (mapToCurveSimpleSWUP256 (j11_empty_u0 : Fp256) +
      mapToCurveSimpleSWUP256 (j11_empty_u1 : Fp256)) = some j11_empty_P := by
  have h0 : j11_empty_u0 < p256P := by decide
  have h1 : j11_empty_u1 < p256P := by decide
  rw [← P256.rawAdd_toRaw, toRaw_mapToCurveSimpleSWUP256, toRaw_mapToCurveSimpleSWUP256,
    ZMod.val_natCast_of_lt h0, ZMod.val_natCast_of_lt h1]
  decide +kernel

example : ((p256HashToCurveSuite dstJ11).hashToCurve msgEmpty).map P256.toRaw =
    some (some j11_empty_P) := by
  rw [← p256HashToCurveRaw_eq, p256HashToCurveRaw, j11_empty_h2f]
  decide +kernel

-- RFC 9380 Appendix J.1.1: P256_XMD:SHA-256_SSWU_RO_, msg = "abc".
private def j11_abc_u0 : ℕ :=
  0xafe47f2ea2b10465cc26ac403194dfb68b7f5ee865cda61e9f3e07a537220af1
private def j11_abc_u1 : ℕ :=
  0x379a27833b0bfe6f7bdca08e1e83c760bf9a338ab335542704edcd69ce9e46e0
private def j11_abc_Q0 : P256.AffineNat :=
  ⟨0x5219ad0ddef3cc49b714145e91b2f7de6ce0a7a7dc7406c7726c7e373c58cb48,
   0x7950144e52d30acbec7b624c203b1996c99617d0b61c2442354301b191d93ecf⟩
private def j11_abc_Q1 : P256.AffineNat :=
  ⟨0x019b7cb4efcfeaf39f738fe638e31d375ad6837f58a852d032ff60c69ee3875f,
   0x589a62d2b22357fed5449bc38065b760095ebe6aeac84b01156ee4252715446e⟩
private def j11_abc_P : P256.AffineNat :=
  ⟨0x0bb8b87485551aa43ed54f009230450b492fead5f1cc91658775dac4a3388a0f,
   0x5c41b3d0731a27a7b14bc0bf0ccded2d8751f83493404c84a88e71ffd424212e⟩

private theorem j11_abc_expand :
    expandMessageXmdSHA256 msgABC dstJ11 96 = some j11_abc_uniform := by
  have h := expandMessageXmdSHA256_of_b0_b1 (msg := msgABC) (dst := dstJ11) (lenInBytes := 96)
    (rem := 2) (by decide) (by decide) (by decide) (by decide) (by decide)
    (b0 := b0J11ABC) (b1 := j11_abc_uniform.take 32) (by decide +kernel) (by decide +kernel)
  rw [h, expandXmdLoop_step (bi := (j11_abc_uniform.drop 32).take 32) (by decide +kernel),
    expandXmdLoop_step (bi := j11_abc_uniform.drop 64) (by decide +kernel)]
  decide +kernel

private theorem j11_abc_h2f :
    hashToFieldPrime expandMessageXmdSHA256 p256P 48 dstJ11 msgABC 2 =
      some [j11_abc_u0, j11_abc_u1] := by
  simp only [hashToFieldPrime, show 2 * 48 = 96 by decide, j11_abc_expand]
  decide +kernel

example : mapToCurveSimpleSWUP256Raw j11_abc_u0 = j11_abc_Q0 := by decide +kernel
example : mapToCurveSimpleSWUP256Raw j11_abc_u1 = j11_abc_Q1 := by decide +kernel

example : P256.toRaw (mapToCurveSimpleSWUP256 (j11_abc_u0 : Fp256) +
      mapToCurveSimpleSWUP256 (j11_abc_u1 : Fp256)) = some j11_abc_P := by
  have h0 : j11_abc_u0 < p256P := by decide
  have h1 : j11_abc_u1 < p256P := by decide
  rw [← P256.rawAdd_toRaw, toRaw_mapToCurveSimpleSWUP256, toRaw_mapToCurveSimpleSWUP256,
    ZMod.val_natCast_of_lt h0, ZMod.val_natCast_of_lt h1]
  decide +kernel

example : ((p256HashToCurveSuite dstJ11).hashToCurve msgABC).map P256.toRaw =
    some (some j11_abc_P) := by
  rw [← p256HashToCurveRaw_eq, p256HashToCurveRaw, j11_abc_h2f]
  decide +kernel

end RFC9380Vectors

end P256BLS12Vectors
