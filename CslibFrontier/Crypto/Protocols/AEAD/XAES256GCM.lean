/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitVec
public import CslibFrontier.Crypto.Primitives.PRP.Finite
public import CslibFrontier.Crypto.Protocols.AEAD.NonceExtension
public import Mathlib.Data.BitVec
public import Mathlib.Data.FinEnum
import CslibFrontier.Crypto.Primitives.BlockCipher.AES.Cipher
import CslibFrontier.Crypto.Primitives.ByteString.BigEndian
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.GameHop.ROReprogram
import CslibFrontier.Tactic.RealizePPT

/-!
# XAES-256-GCM extended-nonce key derivation and security reductions

This module formalizes the concrete extended-nonce AEAD construction `c2sp.org/XAES-256-GCM`
([C2SPXAES256GCM]) on top of the generic subkey-derivation nonce-extension engine in
`CslibFrontier.Crypto.Protocols.AEAD.NonceExtension`:

1. **Exact specification framing (`GF(2^128)` doubling and SP 800-108r1 blocks):**
   - `dbl` implements the AES-CMAC `K1` doubling in `GF(2^128)` modulo `x^128 + x^7 + x^2 + x + 1`
     (polynomial constant `dblConst = 0x87#128`), with explicit inverse `undbl`.
   - `blockM1 n₁ = 0x00015800#32 ++ n₁` and `blockM2 n₁ = 0x00025800#32 ++ n₁` encode the two
     16-byte single-block NIST SP 800-108r1 counter-KDF inputs for 96-bit nonce prefix `n₁`.
   - `splitNonce` and `joinNonce` split and reassemble 192-bit nonces `(N[:12], N[12:])`, giving
     `nonceEquiv : BitVec 192 ≃ BitVec 96 × BitVec 96`.
   - `xaesSubkey` derives the 256-bit subkey `E k (blockM1 n₁ ^^^ K1) ++ E k (blockM2 n₁ ^^^ K1)`
     where `K1 = dbl (E k 0#128)`, and `xaes256GcmCipher` instantiates the full 192-bit-nonce
     `NonceCipher` with any 256-bit-key, 96-bit-nonce base AEAD (`baseAead`).

2. **Block distinctness, injectivity, and PRP-to-PRF subkey-derivation security:**
   - `blockM1_ne_blockM2`, `blockM1_injective`, `blockM2_injective`, and `kdfBlock_injective`
     prove that the 2-block KDF inputs never collide across counter values or prefixes.
   - `prfAdvantage_xaesSubkey_le` reduces the `q`-query PRF distinguishing advantage of
     `xaesSubkey E` to the `(2 * q + 1)`-query PRP advantage of the 128-bit block cipher `E` via
     `xaesKdfToBlockCipher`, with concrete switching and zero-block collision loss
     `(2 * q + 1).choose 2 / 2 ^ 128 + (2 * q) / 2 ^ 128`: after PRP/PRF switching, shifting the
     random function by the bijective mask `K1 = dbl (f 0#128)` isolates `f 0#128` as a single
     uniformly-located programmed cache entry, bounded via
     `Cslib.RandomOracle.closeTo_runWith_answer_of_hit_le`.

3. **End-to-end 192-bit-nonce IND-CPA and INT-CTXT bounds and strict oracle-PPT witnesses:**
   - `cpaAdvantage_xaes256GcmCipher_le` and `intCtxtAdvantage_xaes256GcmCipher_le` compose
     `prfAdvantage_xaesSubkey_le` with the Layer-A multi-prefix reductions from
     `NonceExtension` across the 192-bit nonce split.
   - `bitVecPolyCodec`, `isOraclePPTOn_xaesKdfToBlockCipher`,
     `isOraclePPTOn_splitNonceCPAAdversary`, and `isOraclePPTOn_splitNonceIntCtxtAdversary`
     provide direct fixed-parameter strict oracle-PPT certificates under the canonical
     `Turing.MultiTapeTM.encBitVec` encoding.
   - Checked examples verify both official [C2SPXAES256GCM] test vectors (including full
     `xaesSubkey` outputs `Kₓ` on both `MSB₁(L) = 0` and `MSB₁(L) = 1`), instantiate
     `isOraclePPTOn_xaesKdfToBlockCipher` on `bitVecPolyCodec`, and witness non-vacuity of the
     explicit reductions on a concrete finite parameter regime.

## Main definitions

* `Cslib.Crypto.Protocols.AEAD.XAES256GCM.dblConst`: CMAC doubling reduction constant `0x87#128`.
* `Cslib.Crypto.Protocols.AEAD.XAES256GCM.dbl`: `GF(2^128)` CMAC `K1` doubling map.
* `Cslib.Crypto.Protocols.AEAD.XAES256GCM.undbl`: explicit inverse of `dbl`.
* `Cslib.Crypto.Protocols.AEAD.XAES256GCM.m1Header`: 4-byte SP 800-108r1 header `0x00015800#32`.
* `Cslib.Crypto.Protocols.AEAD.XAES256GCM.m2Header`: 4-byte SP 800-108r1 header `0x00025800#32`.
* `Cslib.Crypto.Protocols.AEAD.XAES256GCM.blockM1`: first 16-byte KDF input block `M1(n₁)`.
* `Cslib.Crypto.Protocols.AEAD.XAES256GCM.blockM2`: second 16-byte KDF input block `M2(n₁)`.
* `Cslib.Crypto.Protocols.AEAD.XAES256GCM.kdfBlock`: combined 2-block indexing map.
* `Cslib.Crypto.Protocols.AEAD.XAES256GCM.splitNonce`: split a 192-bit nonce into
  `(N[:12], N[12:])`.
* `Cslib.Crypto.Protocols.AEAD.XAES256GCM.joinNonce`: concatenate `(N[:12], N[12:])` into 192 bits.
* `Cslib.Crypto.Protocols.AEAD.XAES256GCM.nonceEquiv`: bijection
  `BitVec 192 ≃ BitVec 96 × BitVec 96`.
* `Cslib.Crypto.Protocols.AEAD.XAES256GCM.xaesSubkey`: XAES-256-GCM 256-bit subkey KDF.
* `Cslib.Crypto.Protocols.AEAD.XAES256GCM.xaes256GcmCipher`: 192-bit-nonce XAES-256-GCM
  cipher.
* `Cslib.Crypto.Protocols.AEAD.XAES256GCM.xaesKdfToBlockCipher`: KDF-to-block-cipher PRF/PRP
  reduction.
* `Cslib.Crypto.Protocols.AEAD.XAES256GCM.splitNonceCPAAdversary`: 192-bit to split-nonce CPA
  adversary adapter.
* `Cslib.Crypto.Protocols.AEAD.XAES256GCM.splitNonceIntCtxtAdversary`: 192-bit to split-nonce
  INT-CTXT adversary adapter.
* `Cslib.Crypto.Protocols.AEAD.XAES256GCM.bitVecPolyCodec`: concrete fixed-width `PolyCodec`
  instance over `Turing.MultiTapeTM.encBitVec`.

## Main results

* `Cslib.Crypto.Protocols.AEAD.XAES256GCM.dbl_injective`: `dbl` is injective on `BitVec 128`.
* `Cslib.Crypto.Protocols.AEAD.XAES256GCM.dbl_bijective`: `dbl` is bijective on `BitVec 128`.
* `Cslib.Crypto.Protocols.AEAD.XAES256GCM.blockM1_ne_blockM2`: `M1` and `M2` blocks are disjoint
  for all prefixes.
* `Cslib.Crypto.Protocols.AEAD.XAES256GCM.blockM1_injective`: `blockM1` is injective.
* `Cslib.Crypto.Protocols.AEAD.XAES256GCM.blockM2_injective`: `blockM2` is injective.
* `Cslib.Crypto.Protocols.AEAD.XAES256GCM.kdfBlock_injective`: the combined 2-block map is
  injective.
* `Cslib.Crypto.Protocols.AEAD.XAES256GCM.correct_xaes256GcmCipher`: correctness preservation from
  the 96-bit-nonce base AEAD.
* `Cslib.Crypto.Protocols.AEAD.XAES256GCM.isQueryBounded_xaesKdfToBlockCipher`: `q` KDF queries
  become at most `2 * q + 1` block-cipher queries.
* `Cslib.Crypto.Protocols.AEAD.XAES256GCM.prfAdvantage_xaesSubkey_le`: concrete PRP-to-PRF bound
  for `xaesSubkey`.
* `Cslib.Crypto.Protocols.AEAD.XAES256GCM.cpaAdvantage_xaes256GcmCipher_le`: end-to-end 192-bit
  IND-CPA security reduction for `xaes256GcmCipher`.
* `Cslib.Crypto.Protocols.AEAD.XAES256GCM.intCtxtAdvantage_xaes256GcmCipher_le`: end-to-end 192-bit
  INT-CTXT security reduction for `xaes256GcmCipher`.
* `Cslib.Crypto.Protocols.AEAD.XAES256GCM.bitVecPolyCodec_decodeReply_encodeReply`,
  `Cslib.Crypto.Protocols.AEAD.XAES256GCM.bitVecPolyCodec_length_encodeReply_le`: reply
  round-trip and length-cap interface lemmas for `bitVecPolyCodec`.
* `Cslib.Crypto.Protocols.AEAD.XAES256GCM.isOraclePPTOn_xaesKdfToBlockCipher`: fixed-parameter
  strict oracle-PPT certificate for `xaesKdfToBlockCipher`.
* `Cslib.Crypto.Protocols.AEAD.XAES256GCM.isOraclePPTOn_splitNonceCPAAdversary`: fixed-parameter
  strict oracle-PPT certificate for `splitNonceCPAAdversary`.
* `Cslib.Crypto.Protocols.AEAD.XAES256GCM.isOraclePPTOn_splitNonceIntCtxtAdversary`: fixed-parameter
  strict oracle-PPT certificate for `splitNonceIntCtxtAdversary`.

## References

* [F. Valsorda, C2SP Contributors, *The XAES-256-GCM Extended-Nonce AEAD*][C2SPXAES256GCM]
  (2026, commit `036496465e60816d209d67dbf550e5f3d7c79d81`), Sections "Overview",
  "Detailed key derivation algorithm", and "Test vectors".
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Section 4.4.3
  (Theorem 4.4) and Section 9.5 (Attack Game 9.3).
-/

public section

namespace Cslib.Crypto.Protocols.AEAD.XAES256GCM

open Cslib.Crypto Cslib.Crypto.Protocols.AEAD Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. GF(2^128) doubling, SP 800-108r1 blocks, and 192-bit nonce framing -/

section Framing

/-- Reduction polynomial constant `0x87` for doubling in `GF(2^128)` (NIST SP 800-38B, Section 5.3
(used in Section 6.1); [C2SPXAES256GCM], Step 2). -/
@[expose] def dblConst : BitVec 128 := 0x87#128

/-- AES-CMAC `K1` doubling in `GF(2^128)` ([C2SPXAES256GCM], Step 2): left-shift by 1 bit and XOR
with `0x87` when the most significant bit is `1`. -/
@[expose] def dbl (L : BitVec 128) : BitVec 128 :=
  if L.msb then (L <<< 1) ^^^ dblConst else L <<< 1

/-- Explicit inverse of `dbl` in `GF(2^128)`: when the least significant bit is `1`, cancel
`0x87`, right-shift by 1, and restore the top bit `1`; otherwise right-shift by 1. -/
@[expose] def undbl (y : BitVec 128) : BitVec 128 :=
  if y.getLsbD 0 then ((y ^^^ dblConst) >>> 1) ||| (1#128 <<< 127) else y >>> 1

/-- Doubling a block whose MSB is `false` is a plain 1-bit left shift. -/
@[simp, scoped grind =]
theorem dbl_msb_false {L : BitVec 128} (h : L.msb = false) : dbl L = L <<< 1 := by
  simp [dbl, h]

/-- Doubling a block whose MSB is `true` shifts left by 1 bit and XORs with `dblConst`. -/
@[simp, scoped grind =]
theorem dbl_msb_true {L : BitVec 128} (h : L.msb = true) : dbl L = (L <<< 1) ^^^ dblConst := by
  simp [dbl, h]

/-- The least significant bit of `dbl L` records the most significant bit of `L`. -/
@[scoped grind =]
theorem getLsbD_dbl_zero (L : BitVec 128) : (dbl L).getLsbD 0 = L.msb := by
  unfold dbl dblConst
  cases h : L.msb <;> simp

private theorem shiftLeft_ushiftRight_one {x : BitVec 128} (h0 : x.getLsbD 0 = false) :
    (x >>> 1) <<< 1 = x :=
  BitVec.eq_of_getLsbD_eq fun i hi => by
    cases i with
    | zero => simpa using h0.symm
    | succ k => simp [Nat.add_comm, hi]

/-- `undbl` is a left inverse of `dbl` on `BitVec 128`. -/
@[simp, scoped grind =]
theorem undbl_dbl (L : BitVec 128) : undbl (dbl L) = L :=
  BitVec.eq_of_getLsbD_eq fun i hi => by
    unfold undbl
    rw [getLsbD_dbl_zero]
    by_cases htop : i = 127
    · subst htop
      cases hmsb : L.msb <;> simpa [dbl, BitVec.msb_eq_getLsbD_last, hmsb] using hmsb.symm
    · cases hmsb : L.msb
      · simp [hmsb, BitVec.getLsbD_eq_getElem hi, show 1 + i < 128 by omega]
      · simp only [↓reduceIte, dbl_msb_true hmsb, BitVec.xor_assoc, BitVec.xor_self,
          BitVec.xor_zero, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
        simp [show 1 + i < 128 by omega, show i < 127 by omega]

/-- `undbl` is a right inverse of `dbl` on `BitVec 128`. -/
@[simp, scoped grind =]
theorem dbl_undbl (y : BitVec 128) : dbl (undbl y) = y := by
  unfold undbl
  cases h0 : y.getLsbD 0
  · simpa [show (y >>> 1).msb = false by simp [BitVec.msb_eq_getLsbD_last]] using
      shiftLeft_ushiftRight_one h0
  · have hmsb : (((y ^^^ dblConst) >>> 1) ||| (1#128 <<< 127)).msb = true := by
      simp [BitVec.msb_eq_getLsbD_last]
    have hz : (y ^^^ dblConst).getLsbD 0 = false := by simp [h0, dblConst]
    simp only [↓reduceIte]
    rw [dbl_msb_true hmsb, BitVec.shiftLeft_or_distrib, show (1#128 <<< 127) <<< 1 = 0#128 from rfl,
      BitVec.or_zero, shiftLeft_ushiftRight_one hz, BitVec.xor_assoc, BitVec.xor_self,
      BitVec.xor_zero]

/-- `dbl` is injective on `BitVec 128`. -/
theorem dbl_injective : Function.Injective dbl :=
  Function.LeftInverse.injective undbl_dbl

/-- `dbl` is bijective on `BitVec 128`. -/
theorem dbl_bijective : Function.Bijective dbl :=
  ⟨dbl_injective, Function.RightInverse.surjective dbl_undbl⟩

/-- 4-byte SP 800-108r1 header `0x00 || 0x01 || 'X' || 0x00` for KDF block `M1`
([C2SPXAES256GCM], Step 3). -/
@[expose] def m1Header : BitVec 32 := 0x00015800#32

/-- 4-byte SP 800-108r1 header `0x00 || 0x02 || 'X' || 0x00` for KDF block `M2`
([C2SPXAES256GCM], Step 4). -/
@[expose] def m2Header : BitVec 32 := 0x00025800#32

/-- First 16-byte KDF input block `M1(n₁) = 0x00 || 0x01 || 0x58 || 0x00 || n₁`
([C2SPXAES256GCM], Step 3). -/
@[expose] def blockM1 (n₁ : BitVec 96) : BitVec 128 :=
  m1Header ++ n₁

/-- Second 16-byte KDF input block `M2(n₁) = 0x00 || 0x02 || 0x58 || 0x00 || n₁`
([C2SPXAES256GCM], Step 4). -/
@[expose] def blockM2 (n₁ : BitVec 96) : BitVec 128 :=
  m2Header ++ n₁

/-- Combined 2-block indexing map `false ↦ M1(n₁)`, `true ↦ M2(n₁)`. -/
@[expose] def kdfBlock (p : BitVec 96 × Bool) : BitVec 128 :=
  if p.2 then blockM2 p.1 else blockM1 p.1

/-- Index `false` selects the first KDF input block `blockM1 n₁`. -/
@[simp, scoped grind =]
theorem kdfBlock_false (n₁ : BitVec 96) : kdfBlock (n₁, false) = blockM1 n₁ := rfl

/-- Index `true` selects the second KDF input block `blockM2 n₁`. -/
@[simp, scoped grind =]
theorem kdfBlock_true (n₁ : BitVec 96) : kdfBlock (n₁, true) = blockM2 n₁ := rfl

private def bitVecAppendEquiv (n m : ℕ) : BitVec (n + m) ≃ BitVec n × BitVec m where
  toFun x := (x.extractLsb' m n, x.extractLsb' 0 m)
  invFun p := p.1 ++ p.2
  left_inv x := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    rw [BitVec.getElem_append (x := x.extractLsb' m n) (y := x.extractLsb' 0 m) (i := i) hi]
    split_ifs with hm
    · simp only [BitVec.getElem_extractLsb', Nat.zero_add, BitVec.getLsbD_eq_getElem hi]
    · have hadd : m + (i - m) = i := by omega
      simp only [BitVec.getElem_extractLsb', hadd, BitVec.getLsbD_eq_getElem hi]
  right_inv := fun ⟨a, b⟩ => by
    apply Prod.ext <;> apply BitVec.eq_of_getElem_eq <;> intro i hi
    · simp only [BitVec.getElem_extractLsb',
        BitVec.getLsbD_eq_getElem (by omega : m + i < n + m),
        BitVec.getElem_append (x := a) (y := b) (i := m + i) (by omega),
        show ¬(m + i < m) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
    · simp only [BitVec.getElem_extractLsb', Nat.zero_add,
        BitVec.getLsbD_eq_getElem (by omega : i < n + m),
        BitVec.getElem_append (x := a) (y := b) (i := i) (by omega), hi, ↓reduceDIte]

/-- `M1` and `M2` are disjoint for all 96-bit nonce prefixes because counter byte 1 differs
(`0x01` vs `0x02`, i.e., bit 112 is `true` in `M1` and `false` in `M2`). -/
theorem blockM1_ne_blockM2 (n₁ n₁' : BitVec 96) : blockM1 n₁ ≠ blockM2 n₁' :=
  fun h => absurd (Prod.mk.inj ((bitVecAppendEquiv 32 96).symm.injective h)).1 (by decide)

/-- `blockM1` is injective on 96-bit nonce prefixes. -/
theorem blockM1_injective : Function.Injective blockM1 :=
  fun _ _ h => (Prod.mk.inj ((bitVecAppendEquiv 32 96).symm.injective h)).2

/-- `blockM2` is injective on 96-bit nonce prefixes. -/
theorem blockM2_injective : Function.Injective blockM2 :=
  fun _ _ h => (Prod.mk.inj ((bitVecAppendEquiv 32 96).symm.injective h)).2

/-- The combined 2-block KDF input map `(n₁, b) ↦ M_{b+1}(n₁)` is injective: neither distinct
prefixes nor the two counter blocks ever collide. -/
theorem kdfBlock_injective : Function.Injective kdfBlock := by
  rintro ⟨a, _ | _⟩ ⟨c, _ | _⟩ h
  · exact Prod.ext (blockM1_injective h) rfl
  · exact absurd h (blockM1_ne_blockM2 a c)
  · exact absurd h.symm (blockM1_ne_blockM2 c a)
  · exact Prod.ext (blockM2_injective h) rfl

/-- Split a 192-bit XAES-256-GCM nonce `N` into its first 12 bytes `N[:12]` (high 96 bits) and
last 12 bytes `N[12:]` (low 96 bits) ([C2SPXAES256GCM], Steps 3–6). -/
@[expose] def splitNonce (n : BitVec 192) : BitVec 96 × BitVec 96 :=
  (n.extractLsb' 96 96, n.extractLsb' 0 96)

/-- Concatenate a 96-bit prefix `N[:12]` and a 96-bit suffix `N[12:]` into a 192-bit nonce. -/
@[expose] def joinNonce (p : BitVec 96 × BitVec 96) : BitVec 192 :=
  p.1 ++ p.2

/-- Splitting a joined `(N[:12], N[12:])` pair recovers the original pair. -/
@[simp, scoped grind =]
theorem splitNonce_joinNonce (p : BitVec 96 × BitVec 96) : splitNonce (joinNonce p) = p :=
  (bitVecAppendEquiv 96 96).right_inv p

/-- Rejoining the split halves of a 192-bit nonce recovers the original nonce. -/
@[simp, scoped grind =]
theorem joinNonce_splitNonce (n : BitVec 192) : joinNonce (splitNonce n) = n :=
  (bitVecAppendEquiv 96 96).left_inv n

/-- Bijection between 192-bit flat nonces and `(N[:12], N[12:])` pairs. -/
@[expose] def nonceEquiv : BitVec 192 ≃ BitVec 96 × BitVec 96 where
  toFun := splitNonce
  invFun := joinNonce
  left_inv := joinNonce_splitNonce
  right_inv := splitNonce_joinNonce

/-- The XAES-256-GCM 256-bit subkey derivation function ([C2SPXAES256GCM], Steps 1–5):
given a 256-bit-key, 128-bit-block cipher `E`, key `k`, and 96-bit nonce prefix `n₁`, computes
`L = E k 0^128`, `K1 = dbl L`, and `Kₓ = E k (M1(n₁) ⊕ K1) ‖ E k (M2(n₁) ⊕ K1)`. -/
@[expose] def xaesSubkey (E : BitVec 256 → BitVec 128 → BitVec 128) (k : BitVec 256)
    (n₁ : BitVec 96) : BitVec 256 :=
  let K1 := dbl (E k 0#128)
  E k (blockM1 n₁ ^^^ K1) ++ E k (blockM2 n₁ ^^^ K1)

/-- The 192-bit-nonce XAES-256-GCM AEAD ([C2SPXAES256GCM], Section "Detailed key derivation
algorithm"): splits the 192-bit nonce `n` via `splitNonce`, derives the 256-bit subkey via
`xaesSubkey E`, and invokes the 96-bit-nonce base AEAD `baseAead` (e.g., AES-256-GCM). -/
@[expose] def xaes256GcmCipher {M D C : Type} (E : BitVec 256 → BitVec 128 → BitVec 128)
    (baseAead : NonceCipher (BitVec 256) M D C (BitVec 96)) :
    NonceCipher (BitVec 256) M D C (BitVec 192) where
  encrypt k m d n := (extendNonceCipher (xaesSubkey E) baseAead).encrypt k m d (splitNonce n)
  decrypt k c d n := (extendNonceCipher (xaesSubkey E) baseAead).decrypt k c d (splitNonce n)

/-- Encryption under `xaes256GcmCipher` splits `n`, derives the subkey, and calls `baseAead`. -/
@[simp, scoped grind =]
theorem xaes256GcmCipher_encrypt {M D C : Type} (E : BitVec 256 → BitVec 128 → BitVec 128)
    (baseAead : NonceCipher (BitVec 256) M D C (BitVec 96)) (k : BitVec 256) (m : M) (d : D)
    (n : BitVec 192) :
    (xaes256GcmCipher E baseAead).encrypt k m d n =
      baseAead.encrypt (xaesSubkey E k (splitNonce n).1) m d (splitNonce n).2 := rfl

/-- Decryption under `xaes256GcmCipher` splits `n`, derives the subkey, and calls `baseAead`. -/
@[simp, scoped grind =]
theorem xaes256GcmCipher_decrypt {M D C : Type} (E : BitVec 256 → BitVec 128 → BitVec 128)
    (baseAead : NonceCipher (BitVec 256) M D C (BitVec 96)) (k : BitVec 256) (c : C) (d : D)
    (n : BitVec 192) :
    (xaes256GcmCipher E baseAead).decrypt k c d n =
      baseAead.decrypt (xaesSubkey E k (splitNonce n).1) c d (splitNonce n).2 := rfl

/-- Correctness of `xaes256GcmCipher` follows directly from correctness of `baseAead`. -/
theorem correct_xaes256GcmCipher {M D C : Type} {E : BitVec 256 → BitVec 128 → BitVec 128}
    {baseAead : NonceCipher (BitVec 256) M D C (BitVec 96)} (hE : baseAead.Correct) :
    (xaes256GcmCipher E baseAead).Correct :=
  fun k m d n => correct_extendNonceCipher (kdf := xaesSubkey E) hE k m d (splitNonce n)

end Framing

/-! ### 2. PRP-to-PRF reduction for `xaesSubkey` -/

section SubkeyPRF

/-- Reduction from PRF security of `xaesSubkey` to PRP/PRF security of the underlying 128-bit block
cipher: queries `0#128` once to obtain `L`, computes `K1 = dbl L`, and answers each 96-bit prefix
query `n₁` by querying `blockM1 n₁ ^^^ K1` and `blockM2 n₁ ^^^ K1` and concatenating the two
128-bit replies. -/
@[expose] def xaesKdfToBlockCipher (A : PRF.Adversary (BitVec 96) (BitVec 256)) :
    PRF.Adversary (BitVec 128) (BitVec 128) :=
  (do
    let L ← ProbOracleComp.query (spec := fun _ : BitVec 128 => BitVec 128) 0#128
    let K1 := dbl L
    ProbOracleComp.simulate (fun n₁ => do
      let y₁ ← ProbOracleComp.query (spec := fun _ : BitVec 128 => BitVec 128) (blockM1 n₁ ^^^ K1)
      let y₂ ← ProbOracleComp.query (spec := fun _ : BitVec 128 => BitVec 128) (blockM2 n₁ ^^^ K1)
      return y₁ ++ y₂) A : ProbOracleComp (fun _ : BitVec 128 => BitVec 128) Bool)

private theorem isQueryBounded_twoBlockSim {q : ℕ} (f₁ f₂ : BitVec 96 → BitVec 128)
    {A : PRF.Adversary (BitVec 96) (BitVec 256)} (hQ : A.IsQueryBounded q) :
    (ProbOracleComp.simulate (fun n₁ => do
      let y₁ ← ProbOracleComp.query (spec := fun _ : BitVec 128 => BitVec 128) (f₁ n₁)
      let y₂ ← ProbOracleComp.query (spec := fun _ : BitVec 128 => BitVec 128) (f₂ n₁)
      return y₁ ++ y₂) A).IsQueryBounded (2 * q) := by
  have hQ2 := hQ.mul_of_le (c := 2) (cost' := Sum.elim (fun _ => 0) (fun _ : BitVec 96 => 2))
    fun x => by cases x <;> simp
  simpa only [mul_comm] using ProbOracleComp.isCostBounded_simulate (coinCost := fun _ => 0)
    (cost := fun _ => 2) (cost' := fun _ => 1)
    (fun _ => (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0) hQ2

/-- Query budget of `xaesKdfToBlockCipher`: one query for `L = E_K(0^128)` plus two block-cipher
queries per subkey query of `A`. -/
theorem isQueryBounded_xaesKdfToBlockCipher {q : ℕ}
    {A : PRF.Adversary (BitVec 96) (BitVec 256)} (hQ : A.IsQueryBounded q) :
    (xaesKdfToBlockCipher A).IsQueryBounded (2 * q + 1) := by
  simpa only [xaesKdfToBlockCipher, Nat.add_comm] using
    (ProbOracleComp.IsQueryBounded.query (spec := fun _ : BitVec 128 => BitVec 128) 0#128).bind
      fun L => isQueryBounded_twoBlockSim (blockM1 · ^^^ dbl L) (blockM2 · ^^^ dbl L) hQ

private def staticKdfProg (A : PRF.Adversary (BitVec 96) (BitVec 256)) :
    PRF.Adversary (BitVec 128) (BitVec 128) :=
  ProbOracleComp.simulate (fun n₁ => do
    let y₁ ← ProbOracleComp.query (spec := fun _ : BitVec 128 => BitVec 128) (blockM1 n₁)
    let y₂ ← ProbOracleComp.query (spec := fun _ : BitVec 128 => BitVec 128) (blockM2 n₁)
    return y₁ ++ y₂) A

private theorem isQueryBounded_staticKdfProg {q : ℕ}
    {A : PRF.Adversary (BitVec 96) (BitVec 256)} (hQ : A.IsQueryBounded q) :
    (staticKdfProg A).IsQueryBounded (2 * q) :=
  isQueryBounded_twoBlockSim blockM1 blockM2 hQ

private theorem eval_realExperiment_xaesSubkey (E : BitVec 256 → BitVec 128 → BitVec 128)
    (A : PRF.Adversary (BitVec 96) (BitVec 256)) :
    ProbComp.eval (PRF.realExperiment (xaesSubkey E) A) =
      ProbComp.eval (PRF.realExperiment E (xaesKdfToBlockCipher A)) := by
  simp only [PRF.realExperiment, xaesKdfToBlockCipher, ProbComp.eval_bind]
  refine congrArg (PMF.bind _) (funext fun k => ?_)
  simp only [ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbOracleComp.run_simulate,
    ProbOracleComp.run_pure, pure_bind, xaesSubkey]

private theorem card_bitVec_eq (w : ℕ) : Fintype.card (BitVec w) = 2 ^ w :=
  FinEnum.card_eq_fintypeCard.symm.trans (FinEnum.card_bitVec w)

private theorem runWith_simulate_query_eq_map {Q₁ Q₂ R σ₁ σ₂ α : Type}
    (qMap : Q₁ → Q₂) (o₁ : Q₁ → σ₁ → PMF (R × σ₁)) (o₂ : Q₂ → σ₂ → PMF (R × σ₂))
    (f : σ₁ → σ₂) (hstep : ∀ q s, (o₁ q s).map (Prod.map id f) = o₂ (qMap q) (f s))
    (A : ProbOracleComp (fun _ : Q₁ => R) α) (s : σ₁) :
    ProbOracleComp.runWith o₂
      (ProbOracleComp.simulate
        (fun q => ProbOracleComp.query (spec := fun _ : Q₂ => R) (qMap q)) A)
      (f s) =
    (ProbOracleComp.runWith o₁ A s).map (Prod.map id f) := by
  rw [ProbOracleComp.runWith_simulate, show (fun q => ProbOracleComp.runWith o₂
      (ProbOracleComp.query (spec := fun _ : Q₂ => R) (qMap q))) = fun q => o₂ (qMap q) from
    funext fun q => funext (ProbOracleComp.runWith_query o₂ (qMap q))]
  exact (ProbOracleComp.runWith_map_state o₁ (fun q => o₂ (qMap q)) f hstep A s).symm

private theorem eval_staticKdfProg_ideal (A : PRF.Adversary (BitVec 96) (BitVec 256)) :
    (ProbOracleComp.runWith (RandomOracle.answer fun _ => PMF.uniformOfFintype (BitVec 128))
      (staticKdfProg A) (fun _ => none)).map Prod.fst =
      ProbComp.eval (PRF.idealExperiment A) := by
  rw [← RandomOracle.uniform_interpret_prob_eq_lazy, PMF.monad_bind_eq_bind,
    PRF.eval_idealExperiment]
  let e := bitVecAppendEquiv 128 128
  let packEquiv : (BitVec 96 × Bool → BitVec 128) ≃ (BitVec 96 → BitVec 256) :=
    { toFun := fun g n₁ => g (n₁, false) ++ g (n₁, true)
      invFun := fun h p => if p.2 then (e (h p.1)).2 else (e (h p.1)).1
      left_inv := fun g => funext fun ⟨n₁, b⟩ => by
        cases b
        · exact congrArg Prod.fst (e.right_inv (g (n₁, false), g (n₁, true)))
        · exact congrArg Prod.snd (e.right_inv (g (n₁, false), g (n₁, true)))
      right_inv := fun h => funext fun n₁ => e.left_inv (h n₁) }
  rw [← PMF.uniformOfFintype_map_equiv packEquiv,
    ← PMF.uniformOfFintype_map_comp kdfBlock_injective, PMF.map_comp, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun f => ?_)
  simp only [Function.comp_def, packEquiv, Equiv.coe_fn_mk, kdfBlock_false, kdfBlock_true,
    ← OracleComp.evalWith_eq_interpret, staticKdfProg, runWith_norm, pmf_norm]

private theorem advantage_ideal_xaesKdfToBlockCipher_le {q : ℕ}
    {A : PRF.Adversary (BitVec 96) (BitVec 256)} (hQ : A.IsQueryBounded q) :
    Game.advantage (ProbComp.eval (PRF.idealExperiment (xaesKdfToBlockCipher A)))
      (ProbComp.eval (PRF.idealExperiment A)) ≤ (2 * q : ℝ≥0) / 2 ^ 128 := by
  have hlazy : ProbComp.eval (PRF.idealExperiment (xaesKdfToBlockCipher A)) =
      (PMF.uniformOfFintype (BitVec 128)).bind fun L =>
        (ProbOracleComp.runWith (RandomOracle.answer fun _ => PMF.uniformOfFintype (BitVec 128))
          (staticKdfProg A) (Function.update (fun _ => none) (dbl L) (some L))).map Prod.fst := by
    rw [PRF.eval_idealExperiment, ← PMF.monad_bind_eq_bind,
      RandomOracle.uniform_interpret_prob_eq_lazy, xaesKdfToBlockCipher,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      show RandomOracle.answer (fun _ => PMF.uniformOfFintype (BitVec 128)) 0#128 (fun _ => none) =
        (PMF.uniformOfFintype (BitVec 128)).map
          fun L => (L, Function.update (fun _ => none) 0#128 (some L)) from rfl,
      PMF.map_bind, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun L => ?_)
    let shift (c : RandomOracle.Cache (fun _ : BitVec 128 => BitVec 128)) (u : BitVec 128) :=
      c (u ^^^ dbl L)
    have hxor (a b : BitVec 128) : a ^^^ dbl L = b ↔ a = b ^^^ dbl L :=
      ⟨fun h => by simpa [BitVec.xor_assoc] using congrArg (· ^^^ dbl L) h,
        fun h => by simp [h, BitVec.xor_assoc]⟩
    rw [Function.comp_apply, show ProbOracleComp.simulate _ A =
      ProbOracleComp.simulate (fun u =>
        ProbOracleComp.query (spec := fun _ : BitVec 128 => BitVec 128) (u ^^^ dbl L))
        (staticKdfProg A) from by
      simp only [staticKdfProg, ProbOracleComp.simulate_simulate, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure],
      show Function.update (fun _ => none) 0#128 (some L) =
        shift (Function.update (fun _ => none) (dbl L) (some L)) from
        funext fun u => by simp [shift, Function.update_apply, hxor],
      runWith_simulate_query_eq_map (· ^^^ dbl L)
        (RandomOracle.answer fun _ => PMF.uniformOfFintype (BitVec 128)) _ shift (fun q c => by
          unfold RandomOracle.answer
          rw [show shift c (q ^^^ dbl L) = c q from congrArg c ((hxor _ _).mpr rfl)]
          cases c q
          · simp only [PMF.map_comp, Function.comp_def]
            exact congrArg (PMF.map · _) (funext fun v => Prod.ext rfl (funext fun u => by
              simp [shift, Function.update_apply, hxor]))
          · simp) (staticKdfProg A),
      PMF.map_comp]
    rfl
  rw [← Game.closeTo_iff_advantage_le, hlazy, ← eval_staticKdfProg_ideal]
  have hhit (u : BitVec 128) : (PMF.uniformOfFintype (BitVec 128)).toOuterMeasure
      {L | u ∈ ({dbl L} : Set (BitVec 128))} ≤ (2 ^ 128 : ℝ≥0∞)⁻¹ := by
    rw [show {L : BitVec 128 | u ∈ ({dbl L} : Set (BitVec 128))} = {undbl u} from
        Set.ext fun L => ⟨fun (h : u = dbl L) => show L = undbl u by rw [h, undbl_dbl],
          fun (h : L = undbl u) => show u = dbl L by rw [h, dbl_undbl]⟩,
      PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, card_bitVec_eq]
    simp only [Nat.cast_pow, Nat.cast_ofNat, le_refl]
  ro_reprogram (fun L => {dbl L}) using
    [fun L _ u hu => Function.update_of_ne hu _ _, hhit, isQueryBounded_staticKdfProg hQ]

/-- **Concrete PRP-to-PRF security reduction for `xaesSubkey`** ([C2SPXAES256GCM]): for any
block cipher `E : BitVec 256 → Equiv.Perm (BitVec 128)` and any `q`-query PRF adversary `A`, the
PRF distinguishing advantage of `xaesSubkey E` is bounded by the `(2 * q + 1)`-query PRP advantage
of `E` via `xaesKdfToBlockCipher`, plus the PRP/PRF switching term `(2 * q + 1).choose 2 / 2 ^ 128`
and the zero-block mask-collision term `(2 * q) / 2 ^ 128`. -/
theorem prfAdvantage_xaesSubkey_le (E : BitVec 256 → Equiv.Perm (BitVec 128)) {q : ℕ}
    {A : PRF.Adversary (BitVec 96) (BitVec 256)} (hQ : A.IsQueryBounded q) :
    PRF.advantage (xaesSubkey (fun k => ⇑(E k))) A ≤
      PRP.advantage E (xaesKdfToBlockCipher A) +
        ((2 * q + 1).choose 2 : ℝ≥0) / 2 ^ 128 + (2 * q : ℝ≥0) / 2 ^ 128 := by
  rw [PRF.advantage, eval_realExperiment_xaesSubkey]
  refine (Game.advantage_triangle _ _ _).trans
    (add_le_add ?_ (advantage_ideal_xaesKdfToBlockCipher_le hQ))
  rw [← NNReal.coe_le_coe]
  simpa only [card_bitVec_eq, NNReal.coe_add, NNReal.coe_div, NNReal.coe_natCast,
    NNReal.coe_pow, NNReal.coe_ofNat, Nat.cast_pow, Nat.cast_ofNat] using
    PRP.prfAdvantage_le_advantage_add E (isQueryBounded_xaesKdfToBlockCipher hQ)

end SubkeyPRF

/-! ### 3. End-to-end 192-bit-nonce IND-CPA and INT-CTXT reductions -/

section EndToEnd

variable {M D C : Type}

/-- Prefix extractor for 192-bit CPA queries: extracts `N[:12] = (splitNonce n).1`. -/
@[expose] def xaesCPAQueryPrefix : MessagePair M × D × BitVec 192 → BitVec 96
  | (_, _, n) => (splitNonce n).1

/-- Prefix extractor for 192-bit INT-CTXT encryption queries: extracts `N[:12]`. -/
@[expose] def xaesEncQueryPrefix (q : NonceCipher.EncQuery M D (BitVec 192)) : BitVec 96 :=
  (splitNonce q.nonce).1

/-- Optional prefix extractor for 192-bit candidate forgeries: extracts `N[:12]`. -/
@[expose] def xaesForgeryPrefix (out : Option (NonceCipher.Forgery C D (BitVec 192))) :
    Option (BitVec 96) :=
  out.map fun f => (splitNonce f.nonce).1

/-- Stateless adapter translating a 192-bit-nonce CPA adversary to the split-nonce
`(BitVec 96 × BitVec 96)` interface. -/
@[expose] def splitNonceCPAAdversary
    (A : ProbOracleComp (fun _ : MessagePair M × D × BitVec 192 => Option C) Bool) :
    ProbOracleComp (fun _ : MessagePair M × D × (BitVec 96 × BitVec 96) => Option C) Bool :=
  ProbOracleComp.simulate (fun (pair, d, n) =>
    ProbOracleComp.query (spec := fun _ : MessagePair M × D × (BitVec 96 × BitVec 96) => Option C)
      (pair, d, splitNonce n)) A

/-- Stateless adapter translating a 192-bit-nonce INT-CTXT adversary to the split-nonce
`(BitVec 96 × BitVec 96)` interface. -/
@[expose] def splitNonceIntCtxtAdversary
    (A : ProbOracleComp (fun _ : NonceCipher.EncQuery M D (BitVec 192) => Option C)
      (Option (NonceCipher.Forgery C D (BitVec 192)))) :
    ProbOracleComp (fun _ : NonceCipher.EncQuery M D (BitVec 96 × BitVec 96) => Option C)
      (Option (NonceCipher.Forgery C D (BitVec 96 × BitVec 96))) :=
  (fun out => out.map fun f => ⟨f.ct, f.ad, splitNonce f.nonce⟩) <$>
    ProbOracleComp.simulate (fun q =>
      ProbOracleComp.query
        (spec := fun _ : NonceCipher.EncQuery M D (BitVec 96 × BitVec 96) => Option C)
        ⟨q.msg, q.ad, splitNonce q.nonce⟩) A

/-- `splitNonceCPAAdversary` preserves query budgets. -/
theorem isQueryBounded_splitNonceCPAAdversary {Q : ℕ}
    {A : ProbOracleComp (fun _ : MessagePair M × D × BitVec 192 => Option C) Bool}
    (hQ : A.IsQueryBounded Q) : (splitNonceCPAAdversary A).IsQueryBounded Q := by
  unfold splitNonceCPAAdversary
  exact hQ.simulate fun (pair, d, n) => ProbOracleComp.IsQueryBounded.query
    (spec := fun _ : MessagePair M × D × (BitVec 96 × BitVec 96) => Option C)
    (pair, d, splitNonce n)

/-- `splitNonceIntCtxtAdversary` preserves query budgets. -/
theorem isQueryBounded_splitNonceIntCtxtAdversary {Q : ℕ}
    {A : ProbOracleComp (fun _ : NonceCipher.EncQuery M D (BitVec 192) => Option C)
      (Option (NonceCipher.Forgery C D (BitVec 192)))}
    (hQ : A.IsQueryBounded Q) : (splitNonceIntCtxtAdversary A).IsQueryBounded Q := by
  unfold splitNonceIntCtxtAdversary
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr <|
    hQ.simulate fun q => ProbOracleComp.IsQueryBounded.query
      (spec := fun _ : NonceCipher.EncQuery M D (BitVec 96 × BitVec 96) => Option C)
      ⟨q.msg, q.ad, splitNonce q.nonce⟩

private theorem prefixBudgeted_map_simulate_query {N₁ Q₁ Q₂ R α β : Type}
    {prefix₁ : Q₁ → N₁} {out₁ : α → Option N₁} (prefix₂ : Q₂ → N₁) (out₂ : β → Option N₁)
    {seen : List N₁} {q₁ : ℕ} {A : ProbOracleComp (fun _ : Q₁ => R) α}
    (hbud : PrefixBudgeted prefix₁ out₁ seen q₁ A) (qMap : Q₁ → Q₂) (outMap : α → β)
    (hq : ∀ q, prefix₂ (qMap q) = prefix₁ q) (ho : ∀ a, out₂ (outMap a) = out₁ a) :
    PrefixBudgeted prefix₂ out₂ seen q₁
      (outMap <$> ProbOracleComp.simulate
        (fun q => ProbOracleComp.query (spec := fun _ : Q₂ => R) (qMap q)) A) := by
  rw [map_eq_bind_pure_comp]
  induction hbud with
  | pureSeen ha =>
    simpa only [ProbOracleComp.simulate_pure, pure_bind, Function.comp_apply] using
      .pureSeen fun p hp => ha p (ho _ ▸ hp)
  | pureFresh => simpa only [ProbOracleComp.simulate_pure, pure_bind] using .pureFresh
  | sample _ ih =>
    simpa only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample, bind_assoc] using
      .sample ih
  | querySeen hmem _ ih =>
    simpa only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, bind_assoc] using
      .querySeen (hq _ ▸ hmem) ih
  | queryFresh _ ih =>
    simpa only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, bind_assoc] using
      .queryFresh (hq _ ▸ ih)

/-- `splitNonceCPAAdversary` preserves adaptive distinct-prefix budgets. -/
theorem prefixBudgeted_splitNonceCPAAdversary {seen : List (BitVec 96)} {q₁ : ℕ}
    {A : ProbOracleComp (fun _ : MessagePair M × D × BitVec 192 => Option C) Bool}
    (hbud : PrefixBudgeted xaesCPAQueryPrefix (fun _ => none) seen q₁ A) :
    PrefixBudgeted cpaQueryPrefix (fun _ => none) seen q₁ (splitNonceCPAAdversary A) := by
  simpa only [splitNonceCPAAdversary, id_map] using
    prefixBudgeted_map_simulate_query cpaQueryPrefix (fun _ => none) hbud
      (fun (pair, d, n) => (pair, d, splitNonce n)) id (fun _ => rfl) (fun _ => rfl)

/-- `splitNonceIntCtxtAdversary` preserves adaptive distinct-prefix budgets. -/
theorem prefixBudgeted_splitNonceIntCtxtAdversary {seen : List (BitVec 96)} {q₁ : ℕ}
    {A : ProbOracleComp (fun _ : NonceCipher.EncQuery M D (BitVec 192) => Option C)
      (Option (NonceCipher.Forgery C D (BitVec 192)))}
    (hbud : PrefixBudgeted xaesEncQueryPrefix xaesForgeryPrefix seen q₁ A) :
    PrefixBudgeted encQueryPrefix forgeryPrefix seen q₁ (splitNonceIntCtxtAdversary A) :=
  prefixBudgeted_map_simulate_query encQueryPrefix forgeryPrefix hbud
    (fun q => ⟨q.msg, q.ad, splitNonce q.nonce⟩)
    (Option.map fun f => ⟨f.ct, f.ad, splitNonce f.nonce⟩)
    (fun _ => rfl) (fun a => by cases a <;> rfl)

private theorem splitNonce_injective : Function.Injective splitNonce :=
  nonceEquiv.injective

private theorem cpaAdvantage_xaes256GcmCipher_eq
    (E : BitVec 256 → BitVec 128 → BitVec 128)
    (baseAead : NonceCipher (BitVec 256) M D C (BitVec 96))
    (valid : M → M → Bool) (validN₁ validN₂ : BitVec 96 → Bool)
    (A : ProbOracleComp (fun _ : MessagePair M × D × BitVec 192 => Option C) Bool) :
    (xaes256GcmCipher E baseAead).cpaAdvantage (ProbComp.uniform (BitVec 256)) valid
        (fun n => validNoncePair validN₁ validN₂ (splitNonce n)) A =
      (extendNonceCipher (xaesSubkey E) baseAead).cpaAdvantage (ProbComp.uniform (BitVec 256))
        valid (validNoncePair validN₁ validN₂) (splitNonceCPAAdversary A) := by
  have hexp (b : Bool) :
      ProbComp.eval ((xaes256GcmCipher E baseAead).cpaExperiment (ProbComp.uniform (BitVec 256))
        valid (fun n => validNoncePair validN₁ validN₂ (splitNonce n)) A b) =
      ProbComp.eval ((extendNonceCipher (xaesSubkey E) baseAead).cpaExperiment
        (ProbComp.uniform (BitVec 256)) valid (validNoncePair validN₁ validN₂)
        (splitNonceCPAAdversary A) b) := by
    simp only [NonceCipher.eval_cpaExperiment]
    refine congrArg (PMF.bind _) (funext fun k => ?_)
    let f (s : Bool × List (BitVec 192)) := (s.1, s.2.map splitNonce)
    rw [splitNonceCPAAdversary, show (true, ([] : List (BitVec 96 × BitVec 96))) = f (true, [])
        from rfl,
      runWith_simulate_query_eq_map _
        (fun q s => ProbComp.eval ((xaes256GcmCipher E baseAead).cpaOracle valid
          (fun n => validNoncePair validN₁ validN₂ (splitNonce n)) k b q s))
        _ f (fun ⟨_, _, _⟩ ⟨_, _⟩ => by
          simp only [NonceCipher.cpaOracle, f, List.mem_map_of_injective splitNonce_injective]
          split_ifs <;> simp [extendNonceCipher]) A (true, []), PMF.map_comp]
    rfl
  simp only [NonceCipher.cpaAdvantage, hexp]

private theorem intCtxtAdvantage_xaes256GcmCipher_eq [DecidableEq C] [DecidableEq D]
    (E : BitVec 256 → BitVec 128 → BitVec 128)
    (baseAead : NonceCipher (BitVec 256) M D C (BitVec 96))
    (validMsg : M → Bool) (validN₁ validN₂ : BitVec 96 → Bool)
    (A : ProbOracleComp (fun _ : NonceCipher.EncQuery M D (BitVec 192) => Option C)
      (Option (NonceCipher.Forgery C D (BitVec 192)))) :
    (xaes256GcmCipher E baseAead).intCtxtAdvantage (ProbComp.uniform (BitVec 256)) validMsg
        (fun n => validNoncePair validN₁ validN₂ (splitNonce n)) A =
      (extendNonceCipher (xaesSubkey E) baseAead).intCtxtAdvantage (ProbComp.uniform (BitVec 256))
        validMsg (validNoncePair validN₁ validN₂) (splitNonceIntCtxtAdversary A) := by
  simp only [NonceCipher.intCtxtAdvantage, NonceCipher.eval_intCtxtExperiment]
  congr 2
  funext k
  let mapF (f : NonceCipher.Forgery C D (BitVec 192)) :
      NonceCipher.Forgery C D (BitVec 96 × BitVec 96) := ⟨f.ct, f.ad, splitNonce f.nonce⟩
  let f (st : NonceCipher.IntCtxtState C D (BitVec 192)) :
      NonceCipher.IntCtxtState C D (BitVec 96 × BitVec 96) :=
    ⟨st.ok, st.seen.map splitNonce, st.log.map mapF⟩
  rw [splitNonceIntCtxtAdversary, ProbOracleComp.runWith_map, PMF.map_comp,
    show (⟨true, [], []⟩ : NonceCipher.IntCtxtState C D (BitVec 96 × BitVec 96)) =
      f ⟨true, [], []⟩ from rfl,
    runWith_simulate_query_eq_map _
      (fun q s => ProbComp.eval ((xaes256GcmCipher E baseAead).intCtxtOracle validMsg
        (fun n => validNoncePair validN₁ validN₂ (splitNonce n)) k q s))
      _ f (fun _ _ => by
        simp only [NonceCipher.intCtxtOracle, f, mapF,
          List.mem_map_of_injective splitNonce_injective]
        split_ifs <;> simp [extendNonceCipher]) A ⟨true, [], []⟩, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun ⟨out, st⟩ => ?_)
  have hmapF : Function.Injective mapF := fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by
    simp only [mapF, NonceCipher.Forgery.mk.injEq] at h
    simp [h.1, h.2.1, splitNonce_injective h.2.2]
  cases out <;> simp [NonceCipher.intCtxtWins, f, mapF, extendNonceCipher,
    List.mem_map_of_injective hmapF]

/-- **End-to-end 192-bit-nonce IND-CPA security reduction for `xaes256GcmCipher`**
([C2SPXAES256GCM]): for any block cipher `E : BitVec 256 → Equiv.Perm (BitVec 128)`, any
96-bit-nonce base AEAD `baseAead`, and any adaptive adversary `A` touching at most `q₁` distinct
96-bit nonce prefixes `N[:12]`, the IND-CPA advantage of `xaes256GcmCipher E baseAead` is bounded
by the `(2 * q₁ + 1)`-query PRP advantages of `E` on both challenge bits plus the concrete
switching/mask-collision loss `2 * ((2 * q₁ + 1).choose 2 / 2 ^ 128 + (2 * q₁) / 2 ^ 128)` plus
the sum over `q₁` slots of the single-user IND-CPA advantages of `baseAead`. -/
theorem cpaAdvantage_xaes256GcmCipher_le (E : BitVec 256 → Equiv.Perm (BitVec 128))
    (baseAead : NonceCipher (BitVec 256) M D C (BitVec 96))
    (valid : M → M → Bool) (validN₁ validN₂ : BitVec 96 → Bool)
    {sampleKey' : ProbComp (BitVec 256)}
    (hSample : ProbComp.eval sampleKey' = PMF.uniformOfFintype (BitVec 256))
    {q₁ : ℕ} {A : ProbOracleComp (fun _ : MessagePair M × D × BitVec 192 => Option C) Bool}
    (hA : PrefixBudgeted xaesCPAQueryPrefix (fun _ => none) [] q₁ A) :
    (xaes256GcmCipher (fun k => ⇑(E k)) baseAead).cpaAdvantage (ProbComp.uniform (BitVec 256))
        valid (fun n => validNoncePair validN₁ validN₂ (splitNonce n)) A ≤
      PRP.advantage E (xaesKdfToBlockCipher
          (kdfCPAReduction baseAead valid validN₁ validN₂ false (splitNonceCPAAdversary A))) +
        PRP.advantage E (xaesKdfToBlockCipher
          (kdfCPAReduction baseAead valid validN₁ validN₂ true (splitNonceCPAAdversary A))) +
        2 * (((2 * q₁ + 1).choose 2 : ℝ≥0) / 2 ^ 128 + (2 * q₁ : ℝ≥0) / 2 ^ 128) +
        ∑ j ∈ Finset.range q₁,
          baseAead.cpaAdvantage sampleKey' valid validN₂
            (hybridCPAReduction baseAead valid validN₁ validN₂ sampleKey' j
              (splitNonceCPAAdversary A)) := by
  rw [cpaAdvantage_xaes256GcmCipher_eq]
  have hbud := prefixBudgeted_splitNonceCPAAdversary hA
  exact (cpaAdvantage_extendNonceCipher_le (xaesSubkey (fun k => ⇑(E k))) baseAead valid validN₁
      validN₂ hSample hbud).trans <|
    add_le_add ((add_le_add
      (prfAdvantage_xaesSubkey_le E (isQueryBounded_kdfCPAReduction _ _ _ _ false hbud))
      (prfAdvantage_xaesSubkey_le E (isQueryBounded_kdfCPAReduction _ _ _ _ true hbud))).trans_eq
      (by ring)) le_rfl

/-- **End-to-end 192-bit-nonce INT-CTXT security reduction for `xaes256GcmCipher`**
([C2SPXAES256GCM]): for any block cipher `E : BitVec 256 → Equiv.Perm (BitVec 128)`, any
96-bit-nonce base AEAD `baseAead`, and any adaptive adversary `A` touching at most `q₁` distinct
96-bit nonce prefixes across its encryption queries and candidate forgery, the INT-CTXT forgery
probability of `xaes256GcmCipher E baseAead` is bounded by the `(2 * q₁ + 1)`-query PRP advantage
of `E`, plus `(2 * q₁ + 1).choose 2 / 2 ^ 128 + (2 * q₁) / 2 ^ 128`, plus the sum over `q₁` slots
of the single-user INT-CTXT forgery probabilities of `baseAead`. -/
theorem intCtxtAdvantage_xaes256GcmCipher_le [DecidableEq C] [DecidableEq D]
    (E : BitVec 256 → Equiv.Perm (BitVec 128))
    (baseAead : NonceCipher (BitVec 256) M D C (BitVec 96))
    (validMsg : M → Bool) (validN₁ validN₂ : BitVec 96 → Bool)
    {sampleKey' : ProbComp (BitVec 256)}
    (hSample : ProbComp.eval sampleKey' = PMF.uniformOfFintype (BitVec 256))
    {q₁ : ℕ}
    {A : ProbOracleComp (fun _ : NonceCipher.EncQuery M D (BitVec 192) => Option C)
      (Option (NonceCipher.Forgery C D (BitVec 192)))}
    (hA : PrefixBudgeted xaesEncQueryPrefix xaesForgeryPrefix [] q₁ A) :
    (xaes256GcmCipher (fun k => ⇑(E k)) baseAead).intCtxtAdvantage (ProbComp.uniform (BitVec 256))
        validMsg (fun n => validNoncePair validN₁ validN₂ (splitNonce n)) A ≤
      PRP.advantage E (xaesKdfToBlockCipher
          (kdfIntCtxtReduction baseAead validMsg validN₁ validN₂ (splitNonceIntCtxtAdversary A))) +
        ((2 * q₁ + 1).choose 2 : ℝ≥0) / 2 ^ 128 + (2 * q₁ : ℝ≥0) / 2 ^ 128 +
        ∑ j ∈ Finset.range q₁,
          baseAead.intCtxtAdvantage sampleKey' validMsg validN₂
            (slotIntCtxtReduction baseAead validMsg validN₁ validN₂ sampleKey' j
              (splitNonceIntCtxtAdversary A)) := by
  rw [intCtxtAdvantage_xaes256GcmCipher_eq]
  have hbud := prefixBudgeted_splitNonceIntCtxtAdversary hA
  exact (intCtxtAdvantage_extendNonceCipher_le (xaesSubkey (fun k => ⇑(E k))) baseAead validMsg
      validN₁ validN₂ hSample hbud).trans <|
    add_le_add (prfAdvantage_xaesSubkey_le E
      (isQueryBounded_kdfIntCtxtReduction _ _ _ _ hbud)) le_rfl

end EndToEnd

/-! ### 4. Fixed-parameter strict oracle-PPT certificates -/

section Efficiency

open scoped NonceCipher

/-- Concrete fixed-width `PolyCodec` over `Turing.MultiTapeTM.encBitVec`: accepts `wIn`-bit word
queries and decodes `wOut`-bit word replies on the single word channel `Unit`. -/
@[expose] def bitVecPolyCodec (wIn wOut : ℕ) :
    PolyCodec (BitVec wIn) (BitVec wOut) (encBitVec wIn) (encBitVec wOut) where
  codec :=
    { encodeQuery := fun q => ((), encBitVec wIn q)
      decodeQuery := fun req => decBitVec wIn req.2
      decodeQuery_eq_some_iff := fun ⟨⟨⟩, bits⟩ q => by
        rw [decBitVec_eq_some_iff]
        simp only [Prod.mk.injEq, true_and, eq_comm]
      encodeReply := fun _ => encBitVec wOut }
  hDecodeQuery := (ComputableInPolyTime.decBitVec wIn).comp (ComputableInPolyTime.snd _ _)
  hEncodeQuery := (ComputableInPolyTime.const ()).prod (ComputableInPolyTime.of_eq fun _ => rfl)
  hEncodeReply := ComputableInPolyTime.encoding_comp (ComputableInPolyTime.snd _ _)
  replyCap := fun _ => wOut
  decodeReply := fun _ bits => (Decoder.bitVec wOut).decode bits
  hReplyCap := ComputableInPolyTime.const wOut
  hDecodeReply := (Decoder.bitVec wOut).computableInPolyTime.comp (ComputableInPolyTime.snd _ _)
  defaultQuery := 0#wIn

/-- Decoding an encoded reply under `bitVecPolyCodec` recovers the original bitvector. -/
@[simp, scoped grind =]
theorem bitVecPolyCodec_decodeReply_encodeReply (wIn wOut : ℕ) (q : BitVec wIn) (r : BitVec wOut) :
    (bitVecPolyCodec wIn wOut).decodeReply q ((bitVecPolyCodec wIn wOut).codec.encodeReply q r) =
      r :=
  Decoder.bitVec_decode_enc wOut r

/-- Every encoded fixed-width reply under `bitVecPolyCodec` fits within `replyCap`. -/
@[simp]
theorem bitVecPolyCodec_length_encodeReply_le (wIn wOut : ℕ) (q : BitVec wIn) (r : BitVec wOut) :
    ((bitVecPolyCodec wIn wOut).codec.encodeReply q r).length ≤
      (bitVecPolyCodec wIn wOut).replyCap q :=
  le_of_eq (length_encBitVec wOut r)

private theorem computableInPolyTime_dbl :
    ComputableInPolyTime dbl (encBitVec 128) (encBitVec 128) := by
  refine (by realize_ppt : ComputableInPolyTime (fun L : BitVec 128 =>
      if L.getLsbD 127 then (L.extractLsb' 0 127 ++ 0#1) ^^^ dblConst
      else L.extractLsb' 0 127 ++ 0#1) (encBitVec 128) (encBitVec 128)).of_enc_eq fun L =>
    congrArg (encBitVec 128) ?_
  have hshift : L.extractLsb' 0 127 ++ 0#1 = L <<< 1 := BitVec.eq_of_getElem_eq fun i hi => by
    rw [BitVec.getElem_append (x := L.extractLsb' 0 127) (y := 0#1) (i := i) hi]
    cases i with
    | zero => simp
    | succ k => simp [BitVec.getElem_extractLsb', BitVec.getLsbD_eq_getElem (by omega : k < 128)]
  simp [dbl, BitVec.msb_eq_getLsbD_last, hshift]

private theorem computableInPolyTime_blockM1 :
    ComputableInPolyTime blockM1 (encBitVec 96) (encBitVec 128) := by
  unfold blockM1
  realize_ppt

private theorem computableInPolyTime_blockM2 :
    ComputableInPolyTime blockM2 (encBitVec 96) (encBitVec 128) := by
  unfold blockM2
  realize_ppt

private theorem computableInPolyTime_splitNonce :
    ComputableInPolyTime splitNonce (encBitVec 192) (encProd (encBitVec 96) (encBitVec 96)) := by
  unfold splitNonce
  realize_ppt

private theorem isOraclePPTOn_toWord_simulate_query {Q₁ Q₂ R α : Type}
    {encQ₁ : Q₁ ↪ List Bool} {encQ₂ : Q₂ ↪ List Bool} {encR : R ↪ List Bool}
    {encOut : α ↪ List Bool}
    (pcIn : PolyCodec Q₁ R encQ₁ encR) (pcOut : PolyCodec Q₂ R encQ₂ encR)
    {qMap : Q₁ → Q₂} (hqMap : ComputableInPolyTime qMap encQ₁ encQ₂)
    {AWord : FunctionOracleComp Unit α} (hA : IsOraclePPTOn encUnit encOut fun _ => AWord) :
    IsOraclePPTOn encUnit encOut fun _ =>
      pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (ProbOracleComp.simulate (fun q =>
          ProbOracleComp.query (spec := fun _ : Q₂ => R) (qMap q)) (pcIn.codec.adapt AWord)) :=
  isOraclePPTOn_toWord_simulate_adapt pcIn pcOut hA (.const ())
    (((IsOraclePPTOn.queryWord pcOut.codec pcOut.hEncodeQuery pcOut.hReplyCap
      pcOut.hDecodeReply).preprocess (hqMap.comp (.snd _ _))).of_eq
        fun _ => by simp only [OracleCodec.toWord_query, Function.comp_def])

/-- **Fixed-parameter strict oracle-PPT certificate for `xaesKdfToBlockCipher`**: translating
`xaesKdfToBlockCipher` to word queries via `PolyCodec` on `encBitVec` preserves `IsOraclePPTOn`. -/
theorem isOraclePPTOn_xaesKdfToBlockCipher
    (pcIn : PolyCodec (BitVec 96) (BitVec 256) (encBitVec 96) (encBitVec 256))
    (pcOut : PolyCodec (BitVec 128) (BitVec 128) (encBitVec 128) (encBitVec 128))
    (AWord : FunctionOracleComp Unit Bool) (hA : IsOraclePPTOn encUnit encBool fun _ => AWord) :
    IsOraclePPTOn encUnit encBool fun _ =>
      pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (xaesKdfToBlockCipher (pcIn.codec.adapt AWord)) := by
  have hQWord := IsOraclePPTOn.queryWord pcOut.codec pcOut.hEncodeQuery pcOut.hReplyCap
    pcOut.hDecodeReply
  have hM1 := computableInPolyTime_blockM1
  have hM2 := computableInPolyTime_blockM2
  let step (K1 : BitVec 128) (n₁ : BitVec 96) :
      ProbOracleComp (fun _ : BitVec 128 => BitVec 128) (BitVec 256) := do
    let y₁ ← ProbOracleComp.query (spec := fun _ : BitVec 128 => BitVec 128) (blockM1 n₁ ^^^ K1)
    let y₂ ← ProbOracleComp.query (spec := fun _ : BitVec 128 => BitVec 128) (blockM2 n₁ ^^^ K1)
    return y₁ ++ y₂
  have hStep : IsOraclePPTOn (encProd (encBitVec 128) (encBitVec 96)) (encBitVec 256) fun p =>
      pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply (step p.1 p.2) :=
    ((hQWord.preprocess (prepare := fun p : BitVec 128 × BitVec 96 => blockM1 p.2 ^^^ p.1)
        (by realize_ppt)).bind_with
      (second := fun p y₁ => (fun y₂ => y₁ ++ y₂) <$>
        pcOut.codec.queryWord pcOut.replyCap pcOut.decodeReply (blockM2 p.2 ^^^ p.1))
      ((hQWord.preprocess (prepare := fun r : (BitVec 128 × BitVec 96) × BitVec 128 =>
          blockM2 r.1.2 ^^^ r.1.1) (by realize_ppt)).map_with
        (output := encBitVec 256) (by realize_ppt))).of_eq fun ⟨_, _⟩ => by
      simp only [step, OracleCodec.toWord_bind, OracleCodec.toWord_query, OracleCodec.toWord_pure,
        map_eq_bind_pure_comp, Function.comp_def]
  exact (((hQWord.preprocess (.const 0#128)).map computableInPolyTime_dbl).bind
    (isOraclePPTOn_toWord_simulate_adapt pcIn pcOut hA (.const ()) hStep)).of_eq fun _ => by
      simp only [xaesKdfToBlockCipher, step, OracleCodec.toWord_bind, OracleCodec.toWord_query,
        map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]

/-- **Fixed-parameter strict oracle-PPT certificate for `splitNonceCPAAdversary`**: splitting
192-bit CPA queries into `(BitVec 96 × BitVec 96)` preserves `IsOraclePPTOn`. -/
theorem isOraclePPTOn_splitNonceCPAAdversary {M D C : Type}
    {encM : M ↪ List Bool} {encD : D ↪ List Bool} {encC : C ↪ List Bool}
    (pcIn : PolyCodec (MessagePair M × D × BitVec 192) (Option C)
      (encProd (encMessagePair encM) (encProd encD (encBitVec 192))) (encSilentOption encC))
    (pcOut : PolyCodec (MessagePair M × D × (BitVec 96 × BitVec 96)) (Option C)
      (encExtCPAQuery encM encD (encBitVec 96) (encBitVec 96))
      (encSilentOption encC))
    (AWord : FunctionOracleComp Unit Bool) (hA : IsOraclePPTOn encUnit encBool fun _ => AWord) :
    IsOraclePPTOn encUnit encBool fun _ =>
      pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (splitNonceCPAAdversary (pcIn.codec.adapt AWord)) := by
  have hSplit := computableInPolyTime_splitNonce
  exact isOraclePPTOn_toWord_simulate_query pcIn pcOut
    (qMap := fun (pair, d, n) => (pair, d, splitNonce n)) (by realize_ppt) hA

/-- **Fixed-parameter strict oracle-PPT certificate for `splitNonceIntCtxtAdversary`**: splitting
192-bit INT-CTXT queries and candidate forgeries into `(BitVec 96 × BitVec 96)` preserves
`IsOraclePPTOn`. -/
theorem isOraclePPTOn_splitNonceIntCtxtAdversary {M D C : Type}
    {encM : M ↪ List Bool} {encD : D ↪ List Bool} {encC : C ↪ List Bool}
    (pcIn : PolyCodec (NonceCipher.EncQuery M D (BitVec 192)) (Option C)
      (NonceCipher.encEncQuery encM encD (encBitVec 192)) (encSilentOption encC))
    (pcOut : PolyCodec (NonceCipher.EncQuery M D (BitVec 96 × BitVec 96)) (Option C)
      (NonceCipher.encEncQuery encM encD (encProd (encBitVec 96) (encBitVec 96)))
      (encSilentOption encC))
    (AWord : FunctionOracleComp Unit (Option (NonceCipher.Forgery C D (BitVec 192))))
    (hA : IsOraclePPTOn encUnit
      (encSilentOption (NonceCipher.encForgery encC encD (encBitVec 192))) fun _ => AWord) :
    IsOraclePPTOn encUnit
      (encSilentOption (NonceCipher.encForgery encC encD (encProd (encBitVec 96) (encBitVec 96))))
      fun _ =>
        pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
          (splitNonceIntCtxtAdversary (pcIn.codec.adapt AWord)) := by
  have hSplit := computableInPolyTime_splitNonce
  refine ((isOraclePPTOn_toWord_simulate_query pcIn pcOut
    (qMap := fun q => ⟨q.msg, q.ad, splitNonce q.nonce⟩) (by realize_ppt) hA).map
    (f := fun out => out.map fun f => ⟨f.ct, f.ad, splitNonce f.nonce⟩)
    (by realize_ppt)).congr fun _ _ _ _ => ?_
  simp only [splitNonceIntCtxtAdversary, OracleCodec.toWord_map]

end Efficiency

/-! ### 5. Specification test vectors and concrete non-vacuity witness -/

section TestVectorsAndWitness

private def aes256BitVec (k : BitVec 256) (x : BitVec 128) : BitVec 128 :=
  BitVec.ofNat 128 (os2ip (AES.aes256Encrypt
    (natToFixedBytesBE 32 k.toNat) (natToFixedBytesBE 16 x.toNat)).toList)

/-- Official [C2SPXAES256GCM] Test Vector 1 (`MSB₁(L) = 0`) and Test Vector 2 (`MSB₁(L) = 1`):
verifies `splitNonce`, `blockM1`, `blockM2`, `blockM1 ≠ blockM2`, `dbl` on both carry branches,
and the complete `xaesSubkey` output `Kₓ` executed directly through canonical
`Cslib.Crypto.AES.aes256Encrypt`. -/
private example :
    let N : BitVec 192 := 0x4142434445464748494a4b4c4d4e4f505152535455565758#192
    splitNonce N = (0x4142434445464748494a4b4c#96, 0x4d4e4f505152535455565758#96) ∧
    blockM1 (splitNonce N).1 = 0x000158004142434445464748494a4b4c#128 ∧
    blockM2 (splitNonce N).1 = 0x000258004142434445464748494a4b4c#128 ∧
    blockM1 (splitNonce N).1 ≠ blockM2 (splitNonce N).1 ∧
    dbl 0x7298caa565031eadc6ce23d23ea66378#128 = 0xe531954aca063d5b8d9c47a47d4cc6f0#128 ∧
    dbl 0x91c08762876dccf9ba204a33768fa5fe#128 = 0x23810ec50edb99f374409466ed1f4b7b#128 ∧
    xaesSubkey aes256BitVec 0x0101010101010101010101010101010101010101010101010101010101010101#256
        (splitNonce N).1 =
      0xc8612c9ed53fe43e8e005b828a1631a0bbcb6ab2f46514ec4f439fcfd0fa969b#256 ∧
    xaesSubkey aes256BitVec 0x0303030303030303030303030303030303030303030303030303030303030303#256
        (splitNonce N).1 =
      0xe9c621d4cdd9b11b00a6427ad7e559aeedd66b3857646677748f8ca796cb3fd8#256 := by
  refine ⟨rfl, rfl, rfl, blockM1_ne_blockM2 _ _, rfl, rfl, by decide +kernel, by decide +kernel⟩

/-- Concrete instantiation of `isOraclePPTOn_xaesKdfToBlockCipher` on `bitVecPolyCodec`, witnessing
that `PolyCodec` is concretely inhabited on `encBitVec` and round-trips through
`OracleCodec.adapt_toWord`. -/
private example (AWord : FunctionOracleComp Unit Bool)
    (hA : IsOraclePPTOn encUnit encBool fun _ => AWord)
    (P : PRF.Adversary (BitVec 128) (BitVec 128)) :
    IsOraclePPTOn encUnit encBool (fun _ =>
      (bitVecPolyCodec 128 128).codec.toWord (bitVecPolyCodec 128 128).replyCap
        (bitVecPolyCodec 128 128).decodeReply
        (xaesKdfToBlockCipher ((bitVecPolyCodec 96 256).codec.adapt AWord))) ∧
    (bitVecPolyCodec 128 128).codec.adapt
      ((bitVecPolyCodec 128 128).codec.toWord (bitVecPolyCodec 128 128).replyCap
        (bitVecPolyCodec 128 128).decodeReply P) = P :=
  ⟨isOraclePPTOn_xaesKdfToBlockCipher (bitVecPolyCodec 96 256) (bitVecPolyCodec 128 128) AWord hA,
    OracleCodec.adapt_toWord (bitVecPolyCodec 128 128).codec
      (bitVecPolyCodec_length_encodeReply_le 128 128)
      (bitVecPolyCodec_decodeReply_encodeReply 128 128) P⟩

private def witnessPerm : BitVec 256 → Equiv.Perm (BitVec 128) :=
  fun _ => Equiv.refl (BitVec 128)

private def witnessOtp256 :
    NonceCipher (BitVec 256) (BitVec 256) Unit (BitVec 256) (BitVec 96) where
  encrypt k m _ _ := m ^^^ k
  decrypt k c _ _ := some (c ^^^ k)

/-- Concrete finite-parameter non-vacuity witness exercising `correct_xaes256GcmCipher`,
`prfAdvantage_xaesSubkey_le`, `cpaAdvantage_xaes256GcmCipher_le`, and
`intCtxtAdvantage_xaes256GcmCipher_le` on a 256-bit XOR one-time pad base cipher, verifying that
the concrete switching and mask-collision overhead is strictly `< 1`. -/
private example :
    (xaes256GcmCipher (fun k => ⇑(witnessPerm k)) witnessOtp256).Correct ∧
    (((2 * 1 + 1).choose 2 : ℝ≥0) / 2 ^ 128 + 2 * ((1 : ℕ) : ℝ≥0) / 2 ^ 128 < 1) ∧
    (2 * (((2 * 1 + 1).choose 2 : ℝ≥0) / 2 ^ 128 + 2 * ((1 : ℕ) : ℝ≥0) / 2 ^ 128) < 1) ∧
    (((2 * 2 + 1).choose 2 : ℝ≥0) / 2 ^ 128 + 2 * ((2 : ℕ) : ℝ≥0) / 2 ^ 128 < 1) ∧
    (∀ (D : PRF.Adversary (BitVec 96) (BitVec 256)), D.IsQueryBounded 1 →
      PRF.advantage (xaesSubkey (fun k => ⇑(witnessPerm k))) D ≤
        PRP.advantage witnessPerm (xaesKdfToBlockCipher D) +
          ((2 * 1 + 1).choose 2 : ℝ≥0) / 2 ^ 128 + 2 * ((1 : ℕ) : ℝ≥0) / 2 ^ 128) ∧
    (∀ (A : ProbOracleComp (fun _ : MessagePair (BitVec 256) × Unit × BitVec 192 =>
        Option (BitVec 256)) Bool),
      A.IsQueryBounded 1 →
      (xaes256GcmCipher (fun k => ⇑(witnessPerm k)) witnessOtp256).cpaAdvantage
          (ProbComp.uniform (BitVec 256)) (fun _ _ => true)
          (fun n => validNoncePair (fun _ => true) (fun _ => true) (splitNonce n)) A ≤
        PRP.advantage witnessPerm (xaesKdfToBlockCipher
            (kdfCPAReduction witnessOtp256 (fun _ _ => true) (fun _ => true) (fun _ => true) false
              (splitNonceCPAAdversary A))) +
          PRP.advantage witnessPerm (xaesKdfToBlockCipher
            (kdfCPAReduction witnessOtp256 (fun _ _ => true) (fun _ => true) (fun _ => true) true
              (splitNonceCPAAdversary A))) +
          2 * (((2 * 1 + 1).choose 2 : ℝ≥0) / 2 ^ 128 + 2 * ((1 : ℕ) : ℝ≥0) / 2 ^ 128) +
          ∑ j ∈ Finset.range 1,
            witnessOtp256.cpaAdvantage (ProbComp.uniform (BitVec 256)) (fun _ _ => true)
              (fun _ => true)
              (hybridCPAReduction witnessOtp256 (fun _ _ => true) (fun _ => true) (fun _ => true)
                (ProbComp.uniform (BitVec 256)) j (splitNonceCPAAdversary A))) ∧
    (∀ (A : ProbOracleComp (fun _ : NonceCipher.EncQuery (BitVec 256) Unit (BitVec 192) =>
        Option (BitVec 256)) (Option (NonceCipher.Forgery (BitVec 256) Unit (BitVec 192)))),
      A.IsQueryBounded 1 →
      (xaes256GcmCipher (fun k => ⇑(witnessPerm k)) witnessOtp256).intCtxtAdvantage
          (ProbComp.uniform (BitVec 256)) (fun _ => true)
          (fun n => validNoncePair (fun _ => true) (fun _ => true) (splitNonce n)) A ≤
        PRP.advantage witnessPerm (xaesKdfToBlockCipher
            (kdfIntCtxtReduction witnessOtp256 (fun _ => true) (fun _ => true) (fun _ => true)
              (splitNonceIntCtxtAdversary A))) +
          ((2 * 2 + 1).choose 2 : ℝ≥0) / 2 ^ 128 + 2 * ((2 : ℕ) : ℝ≥0) / 2 ^ 128 +
          ∑ j ∈ Finset.range 2,
            witnessOtp256.intCtxtAdvantage (ProbComp.uniform (BitVec 256)) (fun _ => true)
              (fun _ => true)
              (slotIntCtxtReduction witnessOtp256 (fun _ => true) (fun _ => true) (fun _ => true)
                (ProbComp.uniform (BitVec 256)) j (splitNonceIntCtxtAdversary A))) := by
  have hcorr : witnessOtp256.Correct := fun k m _ _ => by simp [witnessOtp256, BitVec.xor_assoc]
  have hch : (2 * 1 + 1).choose 2 = 3 := by decide
  have hch2 : (2 * 2 + 1).choose 2 = 10 := by decide
  have hlt1 : ((3 : ℝ≥0) / 2 ^ 128 + 2 * ((1 : ℕ) : ℝ≥0) / 2 ^ 128 < 1) := by
    exact_mod_cast (by norm_num : (3 : ℝ) / 2 ^ 128 + 2 * (1 : ℝ) / 2 ^ 128 < 1)
  have hlt2 : (2 * ((3 : ℝ≥0) / 2 ^ 128 + 2 * ((1 : ℕ) : ℝ≥0) / 2 ^ 128) < 1) := by
    exact_mod_cast (by norm_num : 2 * ((3 : ℝ) / 2 ^ 128 + 2 * (1 : ℝ) / 2 ^ 128) < 1)
  have hlt3 : ((10 : ℝ≥0) / 2 ^ 128 + 2 * ((2 : ℕ) : ℝ≥0) / 2 ^ 128 < 1) := by
    exact_mod_cast (by norm_num : (10 : ℝ) / 2 ^ 128 + 2 * (2 : ℝ) / 2 ^ 128 < 1)
  refine ⟨correct_xaes256GcmCipher hcorr, hch ▸ hlt1, hch ▸ hlt2, hch2 ▸ hlt3,
    fun D hD => prfAdvantage_xaesSubkey_le witnessPerm hD, fun A hQ => ?_, fun A hQ => ?_⟩
  · exact cpaAdvantage_xaes256GcmCipher_le witnessPerm witnessOtp256 (fun _ _ => true)
      (fun _ => true) (fun _ => true) (ProbComp.eval_uniform (BitVec 256))
      (PrefixBudgeted.of_isQueryBounded xaesCPAQueryPrefix hQ)
  · exact intCtxtAdvantage_xaes256GcmCipher_le witnessPerm witnessOtp256 (fun _ => true)
      (fun _ => true) (fun _ => true) (ProbComp.eval_uniform (BitVec 256))
      (PrefixBudgeted.of_isQueryBounded_succ xaesEncQueryPrefix xaesForgeryPrefix hQ)

end TestVectorsAndWitness

end Cslib.Crypto.Protocols.AEAD.XAES256GCM
