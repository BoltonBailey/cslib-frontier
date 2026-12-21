/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.ByteString.BigEndian
import CslibFrontier.Crypto.Primitives.Curves.BLS12381

/-!
# BLS12-381 wire encoding, `Fp2` tower-field arithmetic, and curve parameter test vectors

Pure-kernel conformance suite (`decide` / `decide +kernel`, zero `native_decide`, zero `#guard`,
zero `sorry`, default `maxHeartbeats`) exercising the canonical definitions in
`CslibFrontier.Crypto.Primitives.Curves.BLS12381` ([BarretoLynnScott2002],
[FazHernandezScottSullivanWahbyWood2023] Section 8.8 & Appendix G.3) and
`CslibFrontier.Crypto.Primitives.ByteString.BigEndian` directly, with zero local redefinitions:

1. **Canonical `Cslib.Crypto.BLS12381` bit-string wire encodings and word-level group operations
   (`encodeG1`, `encodeG2`, `decG1Raw`, `decG2Raw`, `wordAdd1`, `wordSmul1`, `wordAdd2`,
   `wordSmul2`):**
   - Exact `encodeG1 () 0 = []`, `encodeG1 () g1Generator`, `encodeG1 () (-g1Generator)`,
     `decG1Raw.decode` round-trips, `encodeG1 () g1Generator ≠ encodeG1 () (-g1Generator)`,
     `wordAdd1` cancellation `(-g1Generator) + g1Generator = 0`, `wordSmul1` doubling, and
     `wordAdd1` non-doubling addition `2 • g1Generator + 3 • g1Generator = 5 • g1Generator`.
   - Exact `encodeG2 () 0 = []`, `encodeG2 () g2Generator`, `encodeG2 () (-g2Generator)`,
     `decG2Raw.decode` round-trips, `wordAdd2` cancellation, and `wordSmul2` doubling.
   - Note: `decG1Raw.decode`/`decG2Raw.decode` round-trips and `wordAdd`/`wordSmul` bit-string
     transport are proved via canonical library bridge lemmas (`decode_enc`, `wordAdd1_encode`,
     `wordSmul1_encode`, `wordAdd2_encode`, `wordSmul2_encode`, `neg_add_cancel`), while the
     underlying 381-bit coordinate arithmetic (`toRaw1`/`toRaw2`, `rawAdd1`/`rawAdd2`,
     `rawSmul1Aux`/`rawSmul2Aux`, `Fp2`, parameter checks, and compressed wire bytes) is
     kernel-reduced via `decide` / `decide +kernel`.
2. **Official ZCash / IETF BLS12-381 compressed wire coordinate and sign-bit conformance
   (`draft-irtf-cfrg-pairing-friendly-curves` / ZCash BLS12-381 serialization spec, locator not
   verified):**
   - Because `BLS12381.lean` defines canonical Turing-machine bit-string encodings (`encodeG1` /
     `encodeG2`) rather than a 48/96-byte ZCash serializer, these theorems directly verify the
     canonical library coordinates (`G1xNat`, `G1yNat`, `toRaw1 (-G1)`, `toRaw1 (2 • G1)`,
     `G2x0Nat`, `G2x1Nat`, `G2y0Nat`, `G2y1Nat`, `toRaw2 (-G2)`) through canonical
     `natToFixedBytesBE 48` / `i2osp 48` and exact lexicographic `y`-sign predicates (`2 * y > p`):
     - 48-byte `G1` identity flag (`0xc0 00..00`), official `G1` generator hex `0x97f1d3a7...c6bb`
       (compression bit `0x80`, `2 * G1yNat < bls12P` so sign bit `0`), `-G1` sign-bit flip
       `0xb7f1d3a7...c6bb` (`2 * (bls12P - G1yNat) > bls12P` while bytes `1..47` stay identical),
       and `2 • G1` compressed 48-byte vector `0xa572cbea...0f4e` (sign bit `1`).
     - 96-byte `G2` identity flag (`0xc0 00..00`), official `G2` generator hex
       `0x93e02b60...21bdb8` (`x.c1 || x.c0`, compression bit `0x80`, `2 * G2y1Nat < bls12P` so
       sign bit `0`), and `-G2` lexicographic sign-bit flip `0xb3e02b60...21bdb8`
       (`2 * (bls12P - G2y1Nat) > bls12P` while bytes `1..95` stay identical).
3. **381-bit `Fp2` tower-field arithmetic (`fp2Add`, `fp2Sub`, `fp2Mul`, `fp2Inv`, `fp2Norm`, and
   algebraic quadratic norm `Fp2.norm`):**
   - `fp2Mul ⟨0, 1⟩ ⟨0, 1⟩ = ⟨bls12P - 1, 0⟩` (`u² = -1 mod bls12P`) and
     `fp2Inv ⟨0, 1⟩ = ⟨0, bls12P - 1⟩`.
   - Exact 381-bit `Fp2Nat` outputs for `fp2Add`, `fp2Sub`, `fp2Mul`, `fp2Inv`, and `fp2Norm` on
     `G2x` and `G2y` coordinates (including `fp2Mul (fp2Inv z) z = ⟨1, 0⟩` and coordinatewise
     reduction of unnormalized inputs `≥ bls12P` via `fp2Norm`).
   - Exact quadratic norm multiplicativity `(G2x * G2y).norm = G2x.norm * G2y.norm` in `Fp381`
     with explicit 381-bit norm values, plus the `E2` twisted curve equation
     `G2y² = G2x³ + 4(1 + u)` verified directly on executable `fp2Mul` and `fp2Add`.
4. **Curve parameter relations and extended `G₁`/`G₂` group arithmetic:**
   - Exact bit-lengths (`2^380 < bls12P < 2^381`, `2^254 < bls12R < 2^255`), modular residues
     (`bls12P % 12 = 7`, `bls12R % 4 = 1`, exact 2-adicity `32` of `bls12R - 1`), exact embedding
     degree `12` (`Nat.powMod bls12P 12 bls12R = 1`, `Nat.powMod bls12P 6 bls12R = bls12R - 1`,
     `Nat.powMod bls12P 4 bls12R ≠ 1`), and Frobenius trace / twist order identity relating
     `bls12P`, `bls12R`, `bls12H2`, and `bls12Z`.
   - Extended group vectors `toRaw1 (-G1)`, `toRaw1 (4 • G1)`, `toRaw1 (5 • G1)`,
     `toRaw1 ((2 • G1) + (3 • G1))`, `toRaw2 (-G2)`, `toRaw2 (4 • G2)`, and `toRaw2 (5 • G2)`.

## Complementarity with existing tests

This module complements `CslibFrontierTests.Crypto.P256BLS12Vectors` and the theorems already
proved in `CslibFrontier.Crypto.Primitives.Curves.BLS12381` (only the underlying `toRaw1 (2 • G1)`
and `toRaw2 (2 • G2)` coordinate witnesses overlap with `P256BLS12Vectors.lean`, here used to verify
`wordSmul1`/`wordSmul2` bit-string outputs and the compressed 48-byte `2 • G1` wire vector):
* `P256BLS12Vectors.lean` checks only raw affine coordinates for `2 • G1`, `3 • G1`, `2 • G2`, and
  `3 • G2`, and does not test `encodeG1`, `encodeG2`, `decG1Raw`, `decG2Raw`, `wordAdd1`,
  `wordSmul1`, `wordAdd2`, `wordSmul2`, ZCash/IETF compressed wire bytes and negation sign bits,
  `fp2Add`/`fp2Sub`/`fp2Mul`/`fp2Inv`/`fp2Norm`/`Fp2.norm`, `4 • G1`/`5 • G1`/`4 • G2`/`5 • G2`,
  or the embedding-degree-12 / 2-adicity / twist-Frobenius parameter relations.

## Vector provenance

Official published BLS12-381 curve parameters and generators come from
[FazHernandezScottSullivanWahbyWood2023] (Section 8.8 & Appendix G.3), and the official 48-byte
`G1` (`0x97f1d3a7...c6bb`) and 96-byte `G2` (`0x93e02b60...21bdb8`) compressed generator hex
strings come from the ZCash / IETF BLS12-381 compressed serialization specification (locator not
verified). All derived `Fp2` outputs, negation bytes, `2 • G1` compressed bytes, and `4 • G` /
`5 • G` coordinates are spec-derived and independently cross-checked in Python before pure-kernel
Lean verification.
-/

-- This test module verifies concrete BLS12-381 vectors and exports no library declarations.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.Vectors.BLS12381WireAndField

open Cslib.Crypto Cslib.Crypto.BLS12381 Cslib.Crypto.ShortWeierstrassRaw

/-! ### Reference 381-bit constants (cross-checked in Python) -/

private def g1NegYNat : ℕ := bls12P - G1yNat
private def g2NegY0Nat : ℕ := bls12P - G2y0Nat
private def g2NegY1Nat : ℕ := bls12P - G2y1Nat

private def g2xRaw : Fp2Nat := ⟨G2x0Nat, G2x1Nat⟩
private def g2yRaw : Fp2Nat := ⟨G2y0Nat, G2y1Nat⟩
private def g2NegYRaw : Fp2Nat := ⟨g2NegY0Nat, g2NegY1Nat⟩

private def twoG1xNat : ℕ :=
  0x572cbea904d67468808c8eb50a9450c9721db309128012543902d0ac358a62ae28f75bb8f1c7c42c39a8c5529bf0f4e

private def twoG1yNat : ℕ :=
  0x166a9d8cabc673a322fda673779d8e3822ba3ecb8670e461f73bb9021d5fd76a4c56d9d4cd16bd1bba86881979749d28

private def twoG2xRaw : Fp2Nat := Fp2Nat.mk
  0x1638533957d540a9d2370f17cc7ed5863bc0b995b8825e0ee1ea1e1e4d00dbae81f14b0bf3611b78c952aacab827a053
  0xa4edef9c1ed7f729f520e47730a124fd70662a904ba1074728114d1031e1572c6c886f6b57ec72a6178288c47c33577

private def twoG2yRaw : Fp2Nat := ⟨
  0x468fb440d82b0630aeb8dca2b5256789a66da69bf91009cbfe6bd221e47aa8ae88dece9764bf3bd999d95d71e4c9899,
  0xf6d4552fa65dd2638b361543f887136a43253d9c66c411697003f7a13c308f5422e1aa0a59c8967acdefd8b6e36ccf3
⟩

private def fourG1xNat : ℕ :=
  0xc9b60d5afcbd5663a8a44b7c5a02f19e9a77ab0a35bd65809bb5c67ec582c897feb04decc694b13e08587f3ff9b5b60

private def fourG1yNat : ℕ :=
  0x143be6d078c2b79a7d4f1d1b21486a030ec93f56aa54e1de880db5a66dd833a652a95bee27c824084006cb5644cbd43f

private def fiveG1xNat : ℕ :=
  0x10e7791fb972fe014159aa33a98622da3cdc98ff707965e536d8636b5fcc5ac7a91a8c46e59a00dca575af0f18fb13dc

private def fiveG1yNat : ℕ :=
  0x16ba437edcc6551e30c10512367494bfb6b01cc6681e8a4c3cd2501832ab5c4abc40b4578b85cbaffbf0bcd70d67c6e2

private def fourG2xRaw : Fp2Nat := ⟨
  0xe7a30979a8853a077454eb63b8dcee75f106221b262886bb8e01b0abb043368da82f60899cc1412e33e4120195fc557,
  0x70227d3f13684fdb7ce31b8065ba3acb35f7bde6fe2ddfefa359f8b35d08a9ab9537b43e24f4ffb720b5a0bda2a82f2
⟩

private def fourG2yRaw : Fp2Nat := ⟨
  0x701377cb7da22789d032737eabcea2b2eee6bb4634c4365864511a43c2caad50422993ccd3e99636eb8a5f189454b18,
  0x782c14e2c4ee61cbe7be6e462a66b2e3509f42d53ff333efc9bfe9a00307cd2f68b007606446d98a75fb808a405d8b9
⟩

private def fiveG2xRaw : Fp2Nat := ⟨
  0x411a5de6730ffece671a9f21d65028cc0f1102378de124562cb1ff49db6f004fcd14d683024b0548eff3d1468df2688,
  0xfb837804dba8213329db46608b6c121d973363c1234a86dd183baff112709cf97096c5e9a1a770ee9d7dc641a894d6
⟩

private def fiveG2yRaw : Fp2Nat := Fp2Nat.mk
  0x19b5e8f5d4a72f2b75811ac084a7f814317360bac52f6aab15eed416b4ef9938e0bdc4865cc2c4d0fd947e7c6925fd14
  0x93567b4228be17ee62d11a254edd041ee4b953bffb8b8c7f925bd6662b4298bac2822b446f5b5de3b893e1be5aa4986

private def g1GenCompressedBytes : List Byte := [
  0x97, 0xf1, 0xd3, 0xa7, 0x31, 0x97, 0xd7, 0x94, 0x26, 0x95, 0x63, 0x8c,
  0x4f, 0xa9, 0xac, 0x0f, 0xc3, 0x68, 0x8c, 0x4f, 0x97, 0x74, 0xb9, 0x05,
  0xa1, 0x4e, 0x3a, 0x3f, 0x17, 0x1b, 0xac, 0x58, 0x6c, 0x55, 0xe8, 0x3f,
  0xf9, 0x7a, 0x1a, 0xef, 0xfb, 0x3a, 0xf0, 0x0a, 0xdb, 0x22, 0xc6, 0xbb
]

private def negG1GenCompressedBytes : List Byte := [
  0xb7, 0xf1, 0xd3, 0xa7, 0x31, 0x97, 0xd7, 0x94, 0x26, 0x95, 0x63, 0x8c,
  0x4f, 0xa9, 0xac, 0x0f, 0xc3, 0x68, 0x8c, 0x4f, 0x97, 0x74, 0xb9, 0x05,
  0xa1, 0x4e, 0x3a, 0x3f, 0x17, 0x1b, 0xac, 0x58, 0x6c, 0x55, 0xe8, 0x3f,
  0xf9, 0x7a, 0x1a, 0xef, 0xfb, 0x3a, 0xf0, 0x0a, 0xdb, 0x22, 0xc6, 0xbb
]

private def twoG1CompressedBytes : List Byte := [
  0xa5, 0x72, 0xcb, 0xea, 0x90, 0x4d, 0x67, 0x46, 0x88, 0x08, 0xc8, 0xeb,
  0x50, 0xa9, 0x45, 0x0c, 0x97, 0x21, 0xdb, 0x30, 0x91, 0x28, 0x01, 0x25,
  0x43, 0x90, 0x2d, 0x0a, 0xc3, 0x58, 0xa6, 0x2a, 0xe2, 0x8f, 0x75, 0xbb,
  0x8f, 0x1c, 0x7c, 0x42, 0xc3, 0x9a, 0x8c, 0x55, 0x29, 0xbf, 0x0f, 0x4e
]

private def g2GenCompressedBytes : List Byte := [
  0x93, 0xe0, 0x2b, 0x60, 0x52, 0x71, 0x9f, 0x60, 0x7d, 0xac, 0xd3, 0xa0,
  0x88, 0x27, 0x4f, 0x65, 0x59, 0x6b, 0xd0, 0xd0, 0x99, 0x20, 0xb6, 0x1a,
  0xb5, 0xda, 0x61, 0xbb, 0xdc, 0x7f, 0x50, 0x49, 0x33, 0x4c, 0xf1, 0x12,
  0x13, 0x94, 0x5d, 0x57, 0xe5, 0xac, 0x7d, 0x05, 0x5d, 0x04, 0x2b, 0x7e,
  0x02, 0x4a, 0xa2, 0xb2, 0xf0, 0x8f, 0x0a, 0x91, 0x26, 0x08, 0x05, 0x27,
  0x2d, 0xc5, 0x10, 0x51, 0xc6, 0xe4, 0x7a, 0xd4, 0xfa, 0x40, 0x3b, 0x02,
  0xb4, 0x51, 0x0b, 0x64, 0x7a, 0xe3, 0xd1, 0x77, 0x0b, 0xac, 0x03, 0x26,
  0xa8, 0x05, 0xbb, 0xef, 0xd4, 0x80, 0x56, 0xc8, 0xc1, 0x21, 0xbd, 0xb8
]

private def negG2GenCompressedBytes : List Byte := [
  0xb3, 0xe0, 0x2b, 0x60, 0x52, 0x71, 0x9f, 0x60, 0x7d, 0xac, 0xd3, 0xa0,
  0x88, 0x27, 0x4f, 0x65, 0x59, 0x6b, 0xd0, 0xd0, 0x99, 0x20, 0xb6, 0x1a,
  0xb5, 0xda, 0x61, 0xbb, 0xdc, 0x7f, 0x50, 0x49, 0x33, 0x4c, 0xf1, 0x12,
  0x13, 0x94, 0x5d, 0x57, 0xe5, 0xac, 0x7d, 0x05, 0x5d, 0x04, 0x2b, 0x7e,
  0x02, 0x4a, 0xa2, 0xb2, 0xf0, 0x8f, 0x0a, 0x91, 0x26, 0x08, 0x05, 0x27,
  0x2d, 0xc5, 0x10, 0x51, 0xc6, 0xe4, 0x7a, 0xd4, 0xfa, 0x40, 0x3b, 0x02,
  0xb4, 0x51, 0x0b, 0x64, 0x7a, 0xe3, 0xd1, 0x77, 0x0b, 0xac, 0x03, 0x26,
  0xa8, 0x05, 0xbb, 0xef, 0xd4, 0x80, 0x56, 0xc8, 0xc1, 0x21, 0xbd, 0xb8
]

private def setTopFlagByte (flag : ℕ) : List Byte → List Byte
  | [] => []
  | b :: bs => ⟨(b.val ||| flag) % 256, Nat.mod_lt _ (by decide)⟩ :: bs

private def natTo48BE (x : ℕ) : List Byte := (natToFixedBytesBE 48 x).toList

private theorem toRaw1_neg_G1 : toRaw1 (-G1) = some ⟨G1xNat, g1NegYNat⟩ := by
  have hx : G1xNat < bls12P := by decide
  have hy : G1yNat < bls12P := by decide
  have hy0 : G1yNat ≠ 0 := by decide
  have hneg : (-G1y).val = g1NegYNat := by
    rw [G1y, ZMod.neg_val]
    have hne : ((G1yNat : Fp381) ≠ 0) := by
      intro h0
      have := (ZMod.natCast_eq_zero_iff G1yNat bls12P).mp h0
      have hmod := Nat.mod_eq_zero_of_dvd this
      rw [Nat.mod_eq_of_lt hy] at hmod
      exact hy0 hmod
    rw [ite_eq_right hne, ZMod.val_natCast_of_lt hy]
    rfl
  change toRaw1 (WeierstrassCurve.Affine.Point.some G1x (E1Affine.negY G1x G1y)
    ((WeierstrassCurve.Affine.nonsingular_neg G1x G1y).mpr G1_nonsingular)) =
    some ⟨G1xNat, g1NegYNat⟩
  simp only [toRaw1, ShortWeierstrassRaw.toRaw_some, WeierstrassCurve.Affine.negY, E1Affine, E1,
    zero_mul, sub_zero, G1x, ZMod.val_natCast_of_lt hx, hneg]

private theorem toRaw2_neg_G2 : toRaw2 (-G2) = some ⟨g2xRaw, g2NegYRaw⟩ := by
  have hx0 : G2x0Nat < bls12P := by decide
  have hx1 : G2x1Nat < bls12P := by decide
  have hy0 : G2y0Nat < bls12P := by decide
  have hy1 : G2y1Nat < bls12P := by decide
  have hy0_ne : ((G2y0Nat : Fp381) ≠ 0) := by
    intro h0
    have hmod := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff G2y0Nat bls12P).mp h0)
    rw [Nat.mod_eq_of_lt hy0] at hmod
    exact (by decide : G2y0Nat ≠ 0) hmod
  have hy1_ne : ((G2y1Nat : Fp381) ≠ 0) := by
    intro h0
    have hmod := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff G2y1Nat bls12P).mp h0)
    rw [Nat.mod_eq_of_lt hy1] at hmod
    exact (by decide : G2y1Nat ≠ 0) hmod
  have hneg0 : (-G2y.c0).val = g2NegY0Nat := by
    rw [G2y, ZMod.neg_val, ite_eq_right hy0_ne, ZMod.val_natCast_of_lt hy0]
    rfl
  have hneg1 : (-G2y.c1).val = g2NegY1Nat := by
    rw [G2y, ZMod.neg_val, ite_eq_right hy1_ne, ZMod.val_natCast_of_lt hy1]
    rfl
  change toRaw2 (WeierstrassCurve.Affine.Point.some G2x (E2Affine.negY G2x G2y)
    ((WeierstrassCurve.Affine.nonsingular_neg G2x G2y).mpr G2_nonsingular)) =
    some ⟨g2xRaw, g2NegYRaw⟩
  simp only [toRaw2, ShortWeierstrassRaw.toRaw_some, WeierstrassCurve.Affine.negY, E2Affine, E2,
    zero_mul, sub_zero, Fp2.toNat, Fp2.neg_c0, Fp2.neg_c1, G2x, ZMod.val_natCast_of_lt hx0,
    ZMod.val_natCast_of_lt hx1, hneg0, hneg1, g2xRaw, g2NegYRaw]

private theorem natTo48BE_eq_of_i2osp {x : ℕ} {bs : List Byte} (hlt : x < 256 ^ 48)
    (hi : i2osp 48 x = some bs) : natTo48BE x = bs := by
  rw [i2osp_eq_natToFixedBytesBE hlt] at hi
  exact Option.some.inj hi

private theorem toRaw1_nsmul_G1_eq (k : ℕ) (hk : k < 2 ^ 4) :
    toRaw1 (k • G1) = rawSmul1Aux 4 k (some ⟨G1xNat, G1yNat⟩) none := by
  have h := rawSmul1Aux_toRaw1 4 k G1 0 hk
  rw [zero_add, toRaw1_G1] at h
  simpa only [toRaw1, ShortWeierstrassRaw.toRaw_zero] using h.symm

private theorem toRaw2_nsmul_G2_eq (k : ℕ) (hk : k < 2 ^ 4) :
    toRaw2 (k • G2) = rawSmul2Aux 4 k (some ⟨g2xRaw, g2yRaw⟩) none := by
  have h := rawSmul2Aux_toRaw2 4 k G2 0 hk
  rw [zero_add, toRaw2_G2] at h
  simpa only [toRaw2, ShortWeierstrassRaw.toRaw_zero, g2xRaw, g2yRaw] using h.symm

private theorem toRaw1_two_G1 : toRaw1 (2 • G1) = some ⟨twoG1xNat, twoG1yNat⟩ := by
  rw [toRaw1_nsmul_G1_eq 2 (by decide)]
  decide +kernel

private theorem toRaw1_two_add_three_G1 :
    toRaw1 ((2 • G1) + (3 • G1)) = some ⟨fiveG1xNat, fiveG1yNat⟩ := by
  rw [← rawAdd1_toRaw1, toRaw1_nsmul_G1_eq 2 (by decide), toRaw1_nsmul_G1_eq 3 (by decide)]
  decide +kernel

/-! ### 1. Canonical `encodeG1`/`encodeG2`, `decG1Raw`/`decG2Raw`, and `wordAdd`/`wordSmul` -/

/-- Canonical `BLS12381.encodeG1`, `decG1Raw`, `wordAdd1`, and `wordSmul1` vectors on `0`,
`g1Generator`, `-g1Generator`, `2 • g1Generator`, and `(2 • g1Generator) + (3 • g1Generator)`:
exact empty identity word, `decG1Raw.decode` round-trips (via `decode_enc`), distinct encodings
for `g1Generator` vs. `-g1Generator`, additive cancellation and non-doubling addition
`2 • g1Generator + 3 • g1Generator = 5 • g1Generator` via `wordAdd1` (`wordAdd1_encode` +
kernel-reduced `rawAdd1`), and scalar doubling via `wordSmul1` (`wordSmul1_encode` +
kernel-reduced `rawSmul1Aux`). -/
theorem bls12381_encodeG1_and_wordOps_vectors :
    encodeG1 () 0 = [] ∧
    decG1Raw.decode (encodeG1 () 0) = none ∧
    encodeG1 () g1Generator = encG1Raw (some ⟨G1xNat, G1yNat⟩) ∧
    encodeG1 () (-g1Generator) = encG1Raw (some ⟨G1xNat, g1NegYNat⟩) ∧
    encodeG1 () g1Generator ≠ encodeG1 () (-g1Generator) ∧
    decG1Raw.decode (encodeG1 () g1Generator) = some ⟨G1xNat, G1yNat⟩ ∧
    decG1Raw.decode (encodeG1 () (-g1Generator)) = some ⟨G1xNat, g1NegYNat⟩ ∧
    wordAdd1 ((), encodeG1 () (-g1Generator), encodeG1 () g1Generator) = [] ∧
    wordSmul1 ((), 2, encodeG1 () g1Generator) = encG1Raw (some ⟨twoG1xNat, twoG1yNat⟩) ∧
    wordAdd1 ((), encodeG1 () (2 • g1Generator), encodeG1 () (3 • g1Generator)) =
      encG1Raw (some ⟨fiveG1xNat, fiveG1yNat⟩) := by
  have h0 : encodeG1 () 0 = [] := by
    simp only [encodeG1, AddSubgroup.coe_zero, toRaw1, ShortWeierstrassRaw.toRaw_zero]
    rfl
  have hg : encodeG1 () g1Generator = encG1Raw (some ⟨G1xNat, G1yNat⟩) := by
    simp only [encodeG1, g1Generator, toRaw1_G1]
  have hng : encodeG1 () (-g1Generator) = encG1Raw (some ⟨G1xNat, g1NegYNat⟩) := by
    simp only [encodeG1, AddSubgroup.coe_neg, g1Generator, toRaw1_neg_G1]
  have hne : encodeG1 () g1Generator ≠ encodeG1 () (-g1Generator) := by
    rw [hg, hng]
    intro h
    have hinj := encG1Raw.injective h
    have hy : G1yNat = g1NegYNat := congrArg RawAffine.y (Option.some.inj hinj)
    exact (by decide : G1yNat ≠ g1NegYNat) hy
  have hadd : wordAdd1 ((), encodeG1 () (-g1Generator), encodeG1 () g1Generator) = [] := by
    rw [wordAdd1_encode, neg_add_cancel, h0]
  have hsmul : wordSmul1 ((), 2, encodeG1 () g1Generator) =
      encG1Raw (some ⟨twoG1xNat, twoG1yNat⟩) := by
    rw [wordSmul1_encode, encodeG1, Nat.cast_smul_eq_nsmul, AddSubgroup.coe_nsmul, g1Generator,
      toRaw1_two_G1]
  have hadd23 : wordAdd1 ((), encodeG1 () (2 • g1Generator), encodeG1 () (3 • g1Generator)) =
      encG1Raw (some ⟨fiveG1xNat, fiveG1yNat⟩) := by
    rw [wordAdd1_encode, encodeG1, AddSubgroup.coe_add, AddSubgroup.coe_nsmul,
      AddSubgroup.coe_nsmul, g1Generator, toRaw1_two_add_three_G1]
  refine ⟨h0, ?_, hg, hng, hne, ?_, ?_, hadd, hsmul, hadd23⟩
  · rw [h0]
    decide
  · rw [hg, decG1Raw.decode_enc]
  · rw [hng, decG1Raw.decode_enc]

/-- Canonical `BLS12381.encodeG2`, `decG2Raw`, `wordAdd2`, and `wordSmul2` vectors on `0`,
`g2Generator`, `-g2Generator`, and `2 • g2Generator`: exact empty identity word, `decG2Raw.decode`
round-trips (via `decode_enc`), distinct encodings for `g2Generator` vs. `-g2Generator`, additive
cancellation via `wordAdd2` (`wordAdd2_encode`), and scalar doubling via `wordSmul2`
(`wordSmul2_encode` + kernel-reduced `rawSmul2Aux`). -/
theorem bls12381_encodeG2_and_wordOps_vectors :
    encodeG2 () 0 = [] ∧
    decG2Raw.decode (encodeG2 () 0) = none ∧
    encodeG2 () g2Generator = encG2Raw (some ⟨g2xRaw, g2yRaw⟩) ∧
    encodeG2 () (-g2Generator) = encG2Raw (some ⟨g2xRaw, g2NegYRaw⟩) ∧
    encodeG2 () g2Generator ≠ encodeG2 () (-g2Generator) ∧
    decG2Raw.decode (encodeG2 () g2Generator) = some ⟨g2xRaw, g2yRaw⟩ ∧
    decG2Raw.decode (encodeG2 () (-g2Generator)) = some ⟨g2xRaw, g2NegYRaw⟩ ∧
    wordAdd2 ((), encodeG2 () (-g2Generator), encodeG2 () g2Generator) = [] ∧
    wordSmul2 ((), 2, encodeG2 () g2Generator) = encG2Raw (some ⟨twoG2xRaw, twoG2yRaw⟩) := by
  have h0 : encodeG2 () 0 = [] := by
    simp only [encodeG2, AddSubgroup.coe_zero, toRaw2, ShortWeierstrassRaw.toRaw_zero]
    rfl
  have hg : encodeG2 () g2Generator = encG2Raw (some ⟨g2xRaw, g2yRaw⟩) := by
    simp only [encodeG2, g2Generator, toRaw2_G2, g2xRaw, g2yRaw]
  have hng : encodeG2 () (-g2Generator) = encG2Raw (some ⟨g2xRaw, g2NegYRaw⟩) := by
    simp only [encodeG2, AddSubgroup.coe_neg, g2Generator, toRaw2_neg_G2]
  have hne : encodeG2 () g2Generator ≠ encodeG2 () (-g2Generator) := by
    rw [hg, hng]
    intro h
    have hinj := encG2Raw.injective h
    have hy : g2yRaw = g2NegYRaw := congrArg RawAffine.y (Option.some.inj hinj)
    exact (by decide : g2yRaw ≠ g2NegYRaw) hy
  have hadd : wordAdd2 ((), encodeG2 () (-g2Generator), encodeG2 () g2Generator) = [] := by
    rw [wordAdd2_encode, neg_add_cancel, h0]
  have hsmul : wordSmul2 ((), 2, encodeG2 () g2Generator) =
      encG2Raw (some ⟨twoG2xRaw, twoG2yRaw⟩) := by
    have h2g2 : toRaw2 (2 • G2) = some ⟨twoG2xRaw, twoG2yRaw⟩ := by
      rw [toRaw2_nsmul_G2_eq 2 (by decide)]
      decide +kernel
    rw [wordSmul2_encode, encodeG2, Nat.cast_smul_eq_nsmul, AddSubgroup.coe_nsmul, g2Generator,
      h2g2]
  refine ⟨h0, ?_, hg, hng, hne, ?_, ?_, hadd, hsmul⟩
  · rw [h0]
    decide
  · rw [hg, decG2Raw.decode_enc]
  · rw [hng, decG2Raw.decode_enc]

/-! ### 2. Official ZCash / IETF 48-byte `G1` & 96-byte `G2` compressed wire conformance -/

/-- Official ZCash / IETF BLS12-381 compressed 48-byte `G1` serialization conformance (locator
not verified) on canonical coordinates `G1xNat`, `G1yNat`, `toRaw1 (-G1)`, and `toRaw1 (2 • G1)`:
identity flag `0xc0 00..00`, official `G1` generator hex `0x97f1d3a7...c6bb` (compression flag
`0x80`, `y`-sign bit `0`), `-G1` sign-bit flip `0xb7f1d3a7...c6bb` (`2 * (p - G1yNat) > p`, same
`x` bytes), and `2 • G1` compressed hex `0xa572cbea...0f4e` (`y`-sign bit `1`). -/
theorem bls12381_zcash_g1_compressed_wire_vectors :
    let inf48 : List Byte := setTopFlagByte 0xc0 (natTo48BE 0)
    inf48.length = 48 ∧
    inf48 = (0xc0 : Byte) :: List.replicate 47 0x00 ∧
    2 * G1yNat < bls12P ∧
    setTopFlagByte 0x80 (natTo48BE G1xNat) = g1GenCompressedBytes ∧
    toRaw1 (-G1) = some ⟨G1xNat, g1NegYNat⟩ ∧
    bls12P < 2 * g1NegYNat ∧
    setTopFlagByte 0xa0 (natTo48BE G1xNat) = negG1GenCompressedBytes ∧
    g1GenCompressedBytes.tail = negG1GenCompressedBytes.tail ∧
    toRaw1 (2 • G1) = some ⟨twoG1xNat, twoG1yNat⟩ ∧
    bls12P < 2 * twoG1yNat ∧
    setTopFlagByte 0xa0 (natTo48BE twoG1xNat) = twoG1CompressedBytes := by
  have h0 : natTo48BE 0 = List.replicate 48 0x00 :=
    natTo48BE_eq_of_i2osp (by decide) (by decide +kernel)
  have hg1 : natTo48BE G1xNat = (0x17 : Byte) :: g1GenCompressedBytes.tail :=
    natTo48BE_eq_of_i2osp (by decide) (by decide +kernel)
  have h2g1 : natTo48BE twoG1xNat = (0x05 : Byte) :: twoG1CompressedBytes.tail :=
    natTo48BE_eq_of_i2osp (by decide) (by decide +kernel)
  refine ⟨?_, ?_, by decide, ?_, toRaw1_neg_G1, by decide, ?_, by decide, toRaw1_two_G1,
    by decide, ?_⟩
  · rw [h0]
    decide
  · rw [h0]
    decide
  · rw [hg1]
    decide
  · rw [hg1]
    decide
  · rw [h2g1]
    decide

/-- Official ZCash / IETF BLS12-381 compressed 96-byte `G2` serialization conformance (locator
not verified) on canonical coordinates `G2x0Nat`, `G2x1Nat`, `G2y0Nat`, `G2y1Nat`, and
`toRaw2 (-G2)`: identity flag `0xc0 00..00`, official `G2` generator hex `0x93e02b60...21bdb8`
(`x.c1 || x.c0`, compression flag `0x80`, `2 * G2y1Nat < bls12P` so lexicographic sign bit `0`),
and `-G2` sign-bit flip `0xb3e02b60...21bdb8` (`2 * (p - G2y1Nat) > p`, bytes `1..95` identical). -/
theorem bls12381_zcash_g2_compressed_wire_vectors :
    let inf96 : List Byte := setTopFlagByte 0xc0 (natTo48BE 0 ++ natTo48BE 0)
    inf96.length = 96 ∧
    inf96 = (0xc0 : Byte) :: List.replicate 95 0x00 ∧
    G2y1Nat ≠ 0 ∧
    2 * G2y1Nat < bls12P ∧
    setTopFlagByte 0x80 (natTo48BE G2x1Nat ++ natTo48BE G2x0Nat) = g2GenCompressedBytes ∧
    toRaw2 (-G2) = some ⟨g2xRaw, g2NegYRaw⟩ ∧
    bls12P < 2 * g2NegY1Nat ∧
    setTopFlagByte 0xa0 (natTo48BE G2x1Nat ++ natTo48BE G2x0Nat) = negG2GenCompressedBytes ∧
    g2GenCompressedBytes.tail = negG2GenCompressedBytes.tail := by
  have h0 : natTo48BE 0 = List.replicate 48 0x00 :=
    natTo48BE_eq_of_i2osp (by decide) (by decide +kernel)
  have hx1 : natTo48BE G2x1Nat = (0x13 : Byte) :: (g2GenCompressedBytes.take 48).tail :=
    natTo48BE_eq_of_i2osp (by decide) (by decide +kernel)
  have hx0 : natTo48BE G2x0Nat = g2GenCompressedBytes.drop 48 :=
    natTo48BE_eq_of_i2osp (by decide) (by decide +kernel)
  refine ⟨?_, ?_, by decide, by decide, ?_, toRaw2_neg_G2, by decide, ?_, by decide⟩
  · rw [h0]
    decide
  · rw [h0]
    decide
  · rw [hx1, hx0]
    decide
  · rw [hx1, hx0]
    decide

/-! ### 3. 381-bit `Fp2` arithmetic (`fp2Add`, `fp2Sub`, `fp2Mul`, `fp2Inv`, `fp2Norm`) -/

private def expectedG2xAddG2y : Fp2Nat := ⟨
  0xf3077da630c78a2b2d1d2ee07f3456c74e2167f86fe0eaa2193a5cdcc44a2a39de6ccf2e3b25e79b613ab4ec9d9e5b9,
  0x19e6f0008118d42cb059a650b3e9daff24a9f94f1ec819c9dc4ef46733ade9f47283fe3970807af9905584654d63a53c
⟩

private def expectedG2xSubG2y : Fp2Nat := ⟨
  0xf65df75b7918319e459df1696e2880e7d5e2aaf61077a1aae3f439c2033f66e981d39591dad1965acec0242b8694062,
  0xdd966c023ca6a944b0000f05c64c3cb8e2da8521379526b8f65cf108550b69df415e3eab6a83fb63b0375a56ca4b1c0
⟩

private def expectedG2xMulG2y : Fp2Nat := Fp2Nat.mk
  0x1642ab1d9a2607fad9bf964bf1310f7e69abb1fee98bca0396efd93d9a99d9941f8cb98df843a4e7b74ae83de28014b8
  0x7b7f0a578356bfecf72b3ff6eeeba201b90f2e58c00337a232aaf6a35d97dde1986d1a3da48376d33dec882226d9dd2

private def expectedInvG2x : Fp2Nat := ⟨
  0x7f307b7704666ef037d2514c9fcee9a8b27c5ff621bc519310888920d6d5556685d8bd76e90f308aba6ca0e5c7ea7bb,
  0x16b5de07318225504b4ffd372d33100c30d2b30e71af154007a37228573c4e02a889b111f3a51103ea67e6a067e3bea8
⟩

private def expectedInvG2y : Fp2Nat := Fp2Nat.mk
  0x18df7b4fa3dcc382c2881813af21a2e11064679eb8ed2db403c92e816163fac8185e855ecfca8850fd279fa8c69cf3bd
  0x96c0b38abf26010d18604dc7eeda5e474ba583bdf73d18bd14d145694170feeecdd8729fd9c983aa68ede71237a17b0

private def expectedNormG2x : ℕ :=
  0xab05912385e08635a9f874b5fc9544f04d9e2627d452fb47de5312136d0435e0fcd61880221e196d33ad6897c877962

private def expectedNormG2y : ℕ :=
  0x177f4c7e782ec0d12acd26fc4d7ecc26f8c50c6f1a9ff1056a0e25d16568a54970a97e0d2b02b7fb4e7c1846be741d3e

private def expectedNormG2xMulG2y : ℕ :=
  0x1212f8d90b883ef1659c878273adec1ea1c45d886c5a43f4a3f5736a57702cf09a462e16dcf28bc6b8795a35c67aec82

/-- 381-bit `Fp2` tower-field arithmetic vectors on `fp2Add`, `fp2Sub`, `fp2Mul`, `fp2Inv`, and
`fp2Norm`: `u² = -1 mod bls12P`, `u⁻¹ = -u`, exact `G2x`/`G2y` sum, difference, product, inverses,
multiplicative-inverse cancellation `fp2Mul (fp2Inv z) z = ⟨1, 0⟩`, coordinatewise reduction
`fp2Norm` on unnormalized inputs `≥ bls12P`, and the `E2` twisted curve equation
`G2y² = G2x³ + 4(1 + u)` evaluated directly via `fp2Mul`/`fp2Add`. -/
theorem bls12381_fp2_arithmetic_and_e2_curve_vectors :
    fp2Mul ⟨0, 1⟩ ⟨0, 1⟩ = ⟨bls12P - 1, 0⟩ ∧
    fp2Inv ⟨0, 1⟩ = ⟨0, bls12P - 1⟩ ∧
    fp2Add g2xRaw g2yRaw = expectedG2xAddG2y ∧
    fp2Sub g2xRaw g2yRaw = expectedG2xSubG2y ∧
    fp2Add (fp2Sub g2xRaw g2yRaw) g2yRaw = g2xRaw ∧
    fp2Mul g2xRaw g2yRaw = expectedG2xMulG2y ∧
    fp2Inv g2xRaw = expectedInvG2x ∧
    fp2Inv g2yRaw = expectedInvG2y ∧
    fp2Mul (fp2Inv g2xRaw) g2xRaw = ⟨1, 0⟩ ∧
    fp2Mul g2xRaw (fp2Inv g2xRaw) = ⟨1, 0⟩ ∧
    fp2Mul (fp2Inv g2yRaw) g2yRaw = ⟨1, 0⟩ ∧
    fp2Norm ⟨bls12P + G2x0Nat, 2 * bls12P + G2x1Nat⟩ = g2xRaw ∧
    fp2Norm ⟨bls12P, bls12P⟩ = ⟨0, 0⟩ ∧
    fp2Mul g2yRaw g2yRaw = fp2Add (fp2Mul (fp2Mul g2xRaw g2xRaw) g2xRaw) ⟨4, 4⟩ := by
  decide +kernel

/-- Quadratic norm `Fp2.norm` (`c0² + c1²` in `Fp381`) concrete 381-bit values and norm
multiplicativity `(G2x * G2y).norm = G2x.norm * G2y.norm` in `Fp381` (together with the raw
modular norm multiplicativity check modulo `bls12P`). -/
theorem bls12381_fp2_quadratic_norm_multiplicativity :
    (G2x0Nat ^ 2 + G2x1Nat ^ 2) % bls12P = expectedNormG2x ∧
    (G2y0Nat ^ 2 + G2y1Nat ^ 2) % bls12P = expectedNormG2y ∧
    (expectedG2xMulG2y.c0 ^ 2 + expectedG2xMulG2y.c1 ^ 2) % bls12P = expectedNormG2xMulG2y ∧
    (expectedNormG2x * expectedNormG2y) % bls12P = expectedNormG2xMulG2y ∧
    G2x.norm = (expectedNormG2x : Fp381) ∧
    G2y.norm = (expectedNormG2y : Fp381) ∧
    (G2x * G2y).norm = G2x.norm * G2y.norm := by
  have hx : (G2x0Nat ^ 2 + G2x1Nat ^ 2) % bls12P = expectedNormG2x := by decide +kernel
  have hy : (G2y0Nat ^ 2 + G2y1Nat ^ 2) % bls12P = expectedNormG2y := by decide +kernel
  have hxy : (expectedG2xMulG2y.c0 ^ 2 + expectedG2xMulG2y.c1 ^ 2) % bls12P =
      expectedNormG2xMulG2y := by decide +kernel
  have hmul : (expectedNormG2x * expectedNormG2y) % bls12P = expectedNormG2xMulG2y := by
    decide +kernel
  have hnx : G2x.norm = (expectedNormG2x : Fp381) := by
    rw [← hx, ZMod.natCast_mod]
    simp only [Fp2.norm, G2x, Nat.cast_add, Nat.cast_pow]
  have hny : G2y.norm = (expectedNormG2y : Fp381) := by
    rw [← hy, ZMod.natCast_mod]
    simp only [Fp2.norm, G2y, Nat.cast_add, Nat.cast_pow]
  have hprod : G2x * G2y = expectedG2xMulG2y.toFp2 := by
    have hraw : fp2Mul g2xRaw g2yRaw = expectedG2xMulG2y := by decide +kernel
    rw [← hraw, fp2Mul_toFp2]
    rfl
  have hnxy : (G2x * G2y).norm = G2x.norm * G2y.norm := by
    rw [hprod, hnx, hny, ← Nat.cast_mul, ← ZMod.natCast_mod, hmul, ← hxy, ZMod.natCast_mod]
    simp only [Fp2.norm, Fp2Nat.toFp2, Nat.cast_add, Nat.cast_pow]
  exact ⟨hx, hy, hxy, hmul, hnx, hny, hnxy⟩

/-! ### 4. Parameter relations and extended `G₁`/`G₂` group arithmetic (`4•G`, `5•G`, negation) -/

private def bls12FrobW : ℤ := 2310096550715768212670172227226928237551693238409523516757

/-- BLS12-381 curve parameter checks complementing `BLS12381.lean`: exact 381-bit and 255-bit
bounds, `bls12P % 12 = 7` (GLV cube-root residue), `bls12R % 4 = 1`, exact 2-adicity `32` of
`bls12R - 1`, exact embedding degree `12` (`ord_r(p) = 12` via `p^12 ≡ 1`, `p^6 ≡ -1`, `p^4 ≢ 1`
mod `r`), and the sextic-twist Frobenius order identity `#E₂(𝔽_{p²}) = h₂ · r`. -/
theorem bls12381_parameter_embedding_degree_and_twoadicity :
    2 ^ 380 < bls12P ∧ bls12P < 2 ^ 381 ∧
    2 ^ 254 < bls12R ∧ bls12R < 2 ^ 255 ∧
    bls12P % 12 = 7 ∧
    bls12R % 4 = 1 ∧
    (bls12R - 1) % 2 ^ 32 = 0 ∧
    (bls12R - 1) % 2 ^ 33 ≠ 0 ∧
    Nat.powMod bls12P 12 bls12R = 1 ∧
    Nat.powMod bls12P 6 bls12R = bls12R - 1 ∧
    Nat.powMod bls12P 4 bls12R ≠ 1 ∧
    3 * bls12FrobW ^ 2 = 4 * (bls12P : ℤ) - (bls12Z + 1) ^ 2 ∧
    2 * ((bls12P : ℤ) ^ 2 + 1 - (bls12H2 : ℤ) * (bls12R : ℤ)) =
      ((bls12Z + 1) ^ 2 - 2 * (bls12P : ℤ)) + 3 * (bls12Z + 1) * bls12FrobW := by
  decide +kernel

/-- Extended `G₁` and `G₂` scalar-multiple and point-addition vectors complementing
`P256BLS12Vectors.lean` (which checks only `2 • G1`, `3 • G1`, `2 • G2`, `3 • G2`): verifies
`rawAdd1` and `rawAdd2` inverse cancellation `(-G) + G = 0`, `4 • G1`, `5 • G1`, non-doubling
addition `(2 • G1) + (3 • G1) = 5 • G1`, `4 • G2`, and `5 • G2`. -/
theorem bls12381_extended_group_arithmetic_vectors :
    rawAdd1 (toRaw1 (-G1)) (toRaw1 G1) = none ∧
    toRaw1 (4 • G1) = some ⟨fourG1xNat, fourG1yNat⟩ ∧
    toRaw1 (5 • G1) = some ⟨fiveG1xNat, fiveG1yNat⟩ ∧
    toRaw1 ((2 • G1) + (3 • G1)) = some ⟨fiveG1xNat, fiveG1yNat⟩ ∧
    rawAdd2 (toRaw2 (-G2)) (toRaw2 G2) = none ∧
    toRaw2 (4 • G2) = some ⟨fourG2xRaw, fourG2yRaw⟩ ∧
    toRaw2 (5 • G2) = some ⟨fiveG2xRaw, fiveG2yRaw⟩ := by
  have hneg1 : rawAdd1 (toRaw1 (-G1)) (toRaw1 G1) = none := by
    rw [toRaw1_neg_G1, toRaw1_G1]
    decide +kernel
  have h4g1 : toRaw1 (4 • G1) = some ⟨fourG1xNat, fourG1yNat⟩ := by
    rw [toRaw1_nsmul_G1_eq 4 (by decide)]
    decide +kernel
  have h5g1 : toRaw1 (5 • G1) = some ⟨fiveG1xNat, fiveG1yNat⟩ := by
    rw [toRaw1_nsmul_G1_eq 5 (by decide)]
    decide +kernel
  have hneg2 : rawAdd2 (toRaw2 (-G2)) (toRaw2 G2) = none := by
    rw [toRaw2_neg_G2, toRaw2_G2]
    decide +kernel
  have h4g2 : toRaw2 (4 • G2) = some ⟨fourG2xRaw, fourG2yRaw⟩ := by
    rw [toRaw2_nsmul_G2_eq 4 (by decide)]
    decide +kernel
  have h5g2 : toRaw2 (5 • G2) = some ⟨fiveG2xRaw, fiveG2yRaw⟩ := by
    rw [toRaw2_nsmul_G2_eq 5 (by decide)]
    decide +kernel
  exact ⟨hneg1, h4g1, h5g1, toRaw1_two_add_three_G1, hneg2, h4g2, h5g2⟩

end CslibFrontierTests.Crypto.Vectors.BLS12381WireAndField
