/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.Encryption.NonceCTR
import CslibFrontier.Crypto.Primitives.BlockCipher.AES.Canright
import CslibFrontier.Crypto.Primitives.BlockCipher.ECB
import CslibFrontier.Crypto.Primitives.BlockCipher.LengthPrependedCBCMAC

/-!
# Adversarial edge-case vectors: AES, block-cipher modes, nonce-CTR, and length-prepended CBC-MAC

Kernel-checked adversarial edge-case theorems for AES S-box / Canright RTL boundaries, ECB
admissibility, end-to-end CBC/OFB/CFB/CTR single-bit malleability and dropped-block truncation,
unscaled/scaled nonce-CTR overlap and wraparound, and length-prepended CBC-MAC defenses, covering
non-duplicated cases beyond `BlockCipherAndModesTests.lean`, `OFBAndLengthCBCMAC.lean`,
`ECBWord.lean`, and `Vectors/SymmetricAndHash.lean`:

* Exhaustive 256-byte absence of AES S-box fixed points and opposite fixed points, unique
  zero-output preimage `0x52`, `GF(2^8)` MSB polynomial reduction (`0x80 • 0x02 = 0x1b`),
  non-canonical `≥ 256` wraparound, and Canright tower-field boundary checks.
* `ECB.admissible` / `ECB.distinctAdmissible` boundary rejections (length mismatch, block limit,
  repeated blocks).
* End-to-end encrypted ciphertext single-bit tamper propagation across CTR, OFB, CBC (body and IV),
  and CFB, plus dropped-block CBC/CFB resynchronization vs. OFB permanent desynchronization.
* Unscaled nonce-CTR counter-interval overlap collision, scaled `nonceCTRCounter` offset wraparound
  at `2 ^ (n - s)`, and `nonceCTRCipher` empty/nonce-tamper checks.
* Concrete `lengthPrependedCbcMac` defeat of the 2-to-4-block extension forgery, empty vs. zero vs.
  1-bit-flipped block separation, and raw `cbcMacBlocks` empty-message IV echo.
-/

-- This test module exercises exported symmetric-mode APIs and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.AdversarialVectors.SymmetricAndModes

open Cslib Cslib.Crypto Cslib.Crypto.AES

/-! ### AES S-box & Canright tower-field boundaries -/

/-- Exhaustive kernel check over all 256 byte values: the AES S-box has neither fixed points
(`sbox b = b`) nor opposite fixed points (`sbox b = b ^^^ 0xff`). -/
theorem aes_sbox_no_fixed_or_opposite_fixed_points :
    (List.range 256).all (fun b => AES.sbox b != b && AES.sbox b != (b ^^^ 0xff)) = true := by
  decide +kernel

/-- Unique zero-output AES S-box preimage (`0x52 ↦ 0x00`) on both `AES.sbox` and `Canright` paths,
and `GF(2^8)` MSB-overflow reduction modulo `x^8 + x^4 + x^3 + x + 1` (`0x1b`). -/
theorem aes_sbox_zeroOutput_preimage_and_msb_reduction :
    AES.sbox 0x52 = 0x00 ∧
      Canright.sbox 0x52 = 0x00 ∧
      Canright.invSbox 0x00 = 0x52 ∧
      AES.xtime 0x80 = 0x1b ∧
      AES.mul 0x80 0x02 = 0x1b ∧
      AES.mul 0xff 0x02 = 0xe5 := by
  decide +kernel

/-- Non-canonical inputs `≥ 256` wrap silently modulo `256` in `AES.mul`, `AES.sbox`, and
`Canright.sbox`. -/
theorem aes_sbox_modular_wraparound_nonCanonical :
    AES.sbox 0x100 = AES.sbox 0x00 ∧
      AES.sbox 0x153 = AES.sbox 0x53 ∧
      Canright.sbox 0x1ff = Canright.sbox 0xff ∧
      AES.mul 0x100 0x53 = 0 := by
  decide +kernel

/-- Canright tower-field zero/all-ones and modular-wraparound edge cases in `inv4`, `inv8`, `mul4`,
and `mvm`. -/
theorem aes_canright_towerField_edges_and_wraparound :
    Canright.inv4 0 = 0 ∧
      Canright.inv8 0 = 0 ∧
      Canright.mul4 0 0xf = 0 ∧
      Canright.mvm 0x00 Canright.A2X = 0 ∧
      Canright.mvm 0x100 Canright.A2X = 0 ∧
      Canright.mvm 0x1ff Canright.A2X = Canright.mvm 0xff Canright.A2X := by
  decide +kernel

/-! ### Concrete 4-bit block permutation fixture for mode and CBC-MAC checks -/

/-- Fixed 4-bit mixing constant `1010₂`. -/
private def mask4 : BitString 4 := ![true, false, true, false]

/-- Cyclic 1-bit index shift on `Fin 4`. -/
private def rotIdx4 : Equiv.Perm (Fin 4) := Equiv.addRight (1 : Fin 4)

/-- Concrete 4-bit block permutation combining cyclic bit rotation with XOR by `mask4` so that
single-bit perturbations in ciphertexts diffuse across bit positions under CBC/CFB chaining. -/
private def rotXorPerm4 : Equiv.Perm (BitString 4) :=
  (Equiv.arrowCongr rotIdx4 (Equiv.refl Bool)).trans (Equiv.addRight mask4)

/-- Concrete 4-bit block `0001₂`. -/
private def blk1 : BitString 4 := ![false, false, false, true]

/-- Concrete 4-bit block `0110₂`. -/
private def blk2 : BitString 4 := ![false, true, true, false]

/-- Concrete 4-bit block `1101₂`. -/
private def blk3 : BitString 4 := ![true, true, false, true]

/-- Concrete 4-bit counter schedule advancing the initial counter modulo `2 ^ 4`. -/
private def modCounter4 (iv : BitString 4) (j : ℕ) : BitString 4 :=
  (BitString.equivFin 4).symm
    ⟨((BitString.equivFin 4 iv).val + j) % 16, Nat.mod_lt _ (by decide)⟩

/-! ### ECB admissibility boundaries -/

/-- ECB challenge admissibility rejects mismatched lengths and oversized messages above `ℓ = 2`,
accepts empty pairs, and `distinctAdmissible` rejects duplicate-block challenges `[0, 0]`. -/
theorem ecb_admissible_boundaries :
    ECB.admissible 2 ([] : List (BitString 4)) [] = true ∧
      ECB.admissible 2 [0] [0, 0] = false ∧
      ECB.admissible 2 [0, 0, 0] [0, 0, 0] = false ∧
      ECB.admissible 2 [0, 0] [0, blk1] = true ∧
      ECB.distinctAdmissible 2 [0, 0] [0, blk1] = false ∧
      ECB.distinctAdmissible 2 [0, blk1] [blk1, blk2] = true := by
  decide

/-! ### End-to-end CBC, OFB, CFB, and CTR tamper and dropped-block truncation -/

/-- Unauthenticated CTR/OFB single-bit malleability on encrypted ciphertexts: flipping bit `0` of
ciphertext block `1` flips bit `0` of decrypted plaintext block `1` while leaving every other bit
and subsequent blocks intact under both CTR and OFB. -/
theorem ctr_ofb_singleBit_malleability :
    let iv : BitString 4 := blk1
    let cCtr := ctrEncryptBlocks rotXorPerm4 modCounter4 iv [blk1, blk2, blk3]
    let cOfb := ofbEncryptBlocks rotXorPerm4 iv [blk1, blk2, blk3]
    let sCtr : ℕ → BitString 4 := fun j => if j = 0 then iv else cCtr.getD (j - 1) 0
    let sOfb : ℕ → BitString 4 := fun j => if j = 0 then iv else cOfb.getD (j - 1) 0
    let tCtr := flipCipherBlockBit sCtr 1 0
    let tOfb := flipCipherBlockBit sOfb 1 0
    maskBlockDecrypt (ctrBlockMask rotXorPerm4 modCounter4) iv tCtr 1 0 = !(blk1 0) ∧
      (∀ k : Fin 4, k ≠ 0 →
        maskBlockDecrypt (ctrBlockMask rotXorPerm4 modCounter4) iv tCtr 1 k = blk1 k) ∧
      maskBlockDecrypt (ctrBlockMask rotXorPerm4 modCounter4) iv tCtr 2 = blk2 ∧
      maskBlockDecrypt (ctrBlockMask rotXorPerm4 modCounter4) iv tCtr 3 = blk3 ∧
      maskBlockDecrypt (ofbBlockMask rotXorPerm4) iv tOfb 1 0 = !(blk1 0) ∧
      (∀ k : Fin 4, k ≠ 0 →
        maskBlockDecrypt (ofbBlockMask rotXorPerm4) iv tOfb 1 k = blk1 k) ∧
      maskBlockDecrypt (ofbBlockMask rotXorPerm4) iv tOfb 2 = blk2 ∧
      maskBlockDecrypt (ofbBlockMask rotXorPerm4) iv tOfb 3 = blk3 := by
  decide

/-- CBC single-bit ciphertext tamper: flipping bit `0` of ciphertext block `1` corrupts block `1`,
flips bit `0` (and no other bit) of decrypted block `2`, and leaves block `3` unchanged. -/
theorem cbc_singleBit_tamper_propagation :
    let iv : BitString 4 := blk1
    let cs := cbcEncryptBlocks rotXorPerm4 iv [blk1, blk2, blk3]
    let stream : ℕ → BitString 4 := fun j => if j = 0 then iv else cs.getD (j - 1) 0
    let tampered := flipCipherBlockBit stream 1 0
    cbcBlockDecrypt rotXorPerm4.symm tampered 1 ≠ blk1 ∧
      cbcBlockDecrypt rotXorPerm4.symm tampered 2 0 = !(blk2 0) ∧
      (∀ k : Fin 4, k ≠ 0 → cbcBlockDecrypt rotXorPerm4.symm tampered 2 k = blk2 k) ∧
      cbcBlockDecrypt rotXorPerm4.symm tampered 3 = blk3 := by
  decide

/-- CBC IV single-bit malleability: flipping bit `0` of the IV flips only bit `0` of decrypted
plaintext block `0` while leaving every other bit and subsequent plaintext blocks untouched. -/
theorem cbc_iv_singleBit_malleability :
    let iv : BitString 4 := blk1
    let iv' : BitString 4 := fun i => if i = 0 then !(iv 0) else iv i
    let cs := cbcEncryptBlocks rotXorPerm4 iv [blk1, blk2, blk3]
    let dec := cbcDecryptBlocks rotXorPerm4.symm iv' cs
    (dec.getD 0 0) 0 = !(blk1 0) ∧
      (∀ k : Fin 4, k ≠ 0 → (dec.getD 0 0) k = blk1 k) ∧
      dec.getD 1 0 = blk2 ∧
      dec.getD 2 0 = blk3 := by
  decide

/-- CFB single-bit ciphertext tamper: flipping bit `0` of ciphertext block `1` flips only bit `0`
of plaintext block `1`, corrupts plaintext block `2`, and leaves block `3` unchanged. -/
theorem cfb_singleBit_tamper_propagation :
    let iv : BitString 4 := blk1
    let cs := cfbEncryptBlocks rotXorPerm4 iv [blk1, blk2, blk3]
    let stream : ℕ → BitString 4 := fun j => if j = 0 then iv else cs.getD (j - 1) 0
    let tampered := flipCipherBlockBit stream 1 0
    cfbBlockDecrypt rotXorPerm4 tampered 1 0 = !(blk1 0) ∧
      (∀ k : Fin 4, k ≠ 0 → cfbBlockDecrypt rotXorPerm4 tampered 1 k = blk1 k) ∧
      cfbBlockDecrypt rotXorPerm4 tampered 2 ≠ blk2 ∧
      cfbBlockDecrypt rotXorPerm4 tampered 3 = blk3 := by
  decide

/-- Dropped-block truncation contrast: dropping ciphertext block `1` allows CBC and CFB to
resynchronize on block `2` (recovering original plaintext block `3`), whereas OFB permanently
desynchronizes block `2`. -/
theorem dropped_block_cbc_cfb_resync_vs_ofb_desync :
    let iv : BitString 4 := blk1
    let cCbc := cbcEncryptBlocks rotXorPerm4 iv [blk1, blk2, blk3]
    let cCfb := cfbEncryptBlocks rotXorPerm4 iv [blk1, blk2, blk3]
    let cOfb := ofbEncryptBlocks rotXorPerm4 iv [blk1, blk2, blk3]
    let sCbc : ℕ → BitString 4 := fun j => if j = 0 then iv else cCbc.getD (j - 1) 0
    let sCfb : ℕ → BitString 4 := fun j => if j = 0 then iv else cCfb.getD (j - 1) 0
    let sOfb : ℕ → BitString 4 := fun j => if j = 0 then iv else cOfb.getD (j - 1) 0
    cbcBlockDecrypt rotXorPerm4.symm (dropCipherBlock sCbc 1) 2 = blk3 ∧
      cfbBlockDecrypt rotXorPerm4 (dropCipherBlock sCfb 1) 2 = blk3 ∧
      maskBlockDecrypt (ofbBlockMask rotXorPerm4) iv (dropCipherBlock sOfb 1) 2 ≠ blk3 := by
  decide

/-! ### Nonce-CTR overlap and counter-wraparound boundaries -/

/-- Unscaled nonce-CTR counter-overlap attack: using the nonce directly as the initial counter
makes block `1` of nonce `0` collide with block `0` of nonce `1`, so XORing those ciphertext
blocks leaks `m0[1] ⊕ m1[0]` directly. -/
theorem unscaledNonceCTR_counterOverlap_collision :
    let f : List Bool → List Bool → List Bool := fun k x => List.zipWith Bool.xor k x
    let k : List Bool := [true, false, true, false]
    let n0 : List Bool := [false, false, false, false]
    let n1 : List Bool := [true, false, false, false]
    let m0 : List Bool := [false, false, false, false, true, true, false, false]
    let m1 : List Bool := [true, false, true, false, false, false, false, false]
    let c0 := (unscaledNonceCTRCipher f 4).encrypt k m0 () n0
    let c1 := (unscaledNonceCTRCipher f 4).encrypt k m1 () n1
    ctrWordCounter 4 n0 1 = ctrWordCounter 4 n1 0 ∧
      List.zipWith Bool.xor (c0.drop 4) (c1.take 4) =
        List.zipWith Bool.xor (m0.drop 4) (m1.take 4) := by
  decide

/-- Scaled nonce-CTR counter wraparound: at `n = 4, s = 2` (2-bit nonce, 2-bit block counter),
offsets `0..3` are pairwise distinct, while offset `4 = 2 ^ (n - s)` silently wraps to offset `0`
and reuses the initial counter block. -/
theorem scaledNonceCTR_blockOffset_wraparound :
    let nonce : List Bool := [true, false]
    ([0, 1, 2, 3].map (nonceCTRCounter 4 2 nonce)).Nodup ∧
      nonceCTRCounter 4 2 nonce 4 = nonceCTRCounter 4 2 nonce 0 := by
  decide

/-- Scaled `nonceCTRCipher` handles empty, zero-nonce, and all-ones-nonce inputs cleanly, and
flipping a single nonce bit alters the ciphertext. -/
theorem scaledNonceCTR_empty_and_nonceTamper :
    let f : List Bool → List Bool → List Bool := fun k x => List.zipWith Bool.xor k x
    let k : List Bool := [true, false, true, false]
    let m : List Bool := [true, true, false, false]
    (nonceCTRCipher f 4 2).decrypt k ((nonceCTRCipher f 4 2).encrypt k [] () [false, false]) ()
        [false, false] = some [] ∧
      (nonceCTRCipher f 4 2).decrypt k ((nonceCTRCipher f 4 2).encrypt k m () [true, true]) ()
        [true, true] = some m ∧
      (nonceCTRCipher f 4 2).encrypt k m () [false, false] ≠
        (nonceCTRCipher f 4 2).encrypt k m () [true, false] := by
  decide

/-! ### Length-prepended CBC-MAC defense and empty-input IV echo -/

/-- Injective 4-bit block-count encoder for variable-length messages of at most `4` blocks. -/
private def lenEnc4 : Fin 5 → BitString 4 := blockCountBlock (n := 4) (L := 4) (by decide)

/-- Length-prepended CBC-MAC defeats the plain 2-block-to-4-block extension forgery: the 2-block
message `[0, 0]` and the forged 4-block extension `[0, 0, t, 0]` are prefix-free after length
prepending and evaluate to distinct tags under `rotXorPerm4`. -/
theorem lengthPrependedCbcMac_defeats_extension_forgery :
    let m2 : LengthPrependedInput 4 4 := ⟨⟨2, by decide⟩, ![0, 0]⟩
    let t := lengthPrependedCbcMac rotXorPerm4 lenEnc4 m2
    let m4 : LengthPrependedInput 4 4 := ⟨⟨4, by decide⟩, ![0, 0, t, 0]⟩
    ¬ (cbcInputBlocks (prependLength lenEnc4 m2)).IsPrefix
        (cbcInputBlocks (prependLength lenEnc4 m4)) ∧
      lengthPrependedCbcMac rotXorPerm4 lenEnc4 m4 ≠ t := by
  decide

/-- Length-prepended CBC-MAC handles the empty 0-block message, separates `[]` from `[0]`, and
changes tag under a single-bit flip in the message block. -/
theorem lengthPrependedCbcMac_empty_and_singleBit_tamper :
    let m0 : LengthPrependedInput 4 4 := ⟨⟨0, by decide⟩, Fin.elim0⟩
    let mZ : LengthPrependedInput 4 4 := ⟨⟨1, by decide⟩, ![0]⟩
    let m1 : LengthPrependedInput 4 4 := ⟨⟨1, by decide⟩, ![blk1]⟩
    lengthPrependedCbcMac rotXorPerm4 lenEnc4 m0 ≠
        lengthPrependedCbcMac rotXorPerm4 lenEnc4 mZ ∧
      lengthPrependedCbcMac rotXorPerm4 lenEnc4 mZ ≠
        lengthPrependedCbcMac rotXorPerm4 lenEnc4 m1 := by
  decide

/-- Raw `cbcMacBlocks` on the empty block list echoes the IV verbatim without invoking the block
function, explaining why `CBCInput` forbids empty inputs and length prepending is required. -/
theorem cbcMacBlocks_empty_echoes_iv :
    cbcMacBlocks rotXorPerm4 blk1 [] = blk1 ∧
      cbcMacBlocks rotXorPerm4 0 [] = 0 ∧
      cbcMacBlocks rotXorPerm4 0 [0] ≠ 0 := by
  decide

end CslibFrontierTests.Crypto.AdversarialVectors.SymmetricAndModes
