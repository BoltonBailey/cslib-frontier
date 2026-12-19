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
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Crypto.Game.CloseTo.RandomOracle
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Probability.Uniform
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

/-- Reduction polynomial constant `0x87` for doubling in `GF(2^128)` (NIST SP 800-38B, Section 6.1;
[C2SPXAES256GCM], Step 2). -/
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

/-- `undbl` is a left inverse of `dbl` on `BitVec 128`. -/
@[simp, scoped grind =]
theorem undbl_dbl (L : BitVec 128) : undbl (dbl L) = L := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  unfold undbl
  rw [getLsbD_dbl_zero]
  cases hmsb : L.msb
  · simp only [Bool.false_eq_true, ↓reduceIte, dbl_msb_false hmsb, BitVec.getElem_ushiftRight,
      BitVec.getLsbD_shiftLeft]
    by_cases htop : i = 127
    · subst htop
      rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_eq_getElem (by omega)] at hmsb
      simp [hmsb]
    · have h1 : 1 + i < 128 := by omega
      simp [h1, BitVec.getLsbD_eq_getElem hi]
  · simp only [↓reduceIte, dbl_msb_true hmsb, BitVec.getElem_or, BitVec.getElem_ushiftRight,
      BitVec.getElem_shiftLeft, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft]
    by_cases htop : i = 127
    · subst htop
      rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_eq_getElem (by omega)] at hmsb
      simp [hmsb]
    · have h1 : 1 + i < 128 := by omega
      have hlt : i < 127 := by omega
      simp [h1, hlt, BitVec.getLsbD_eq_getElem hi]

/-- `undbl` is a right inverse of `dbl` on `BitVec 128`. -/
@[simp, scoped grind =]
theorem dbl_undbl (y : BitVec 128) : dbl (undbl y) = y := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  unfold undbl
  cases h0 : y.getLsbD 0
  · have hmsb : (y >>> 1).msb = false := by
      rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_ushiftRight]
      exact BitVec.getLsbD_of_ge y (1 + (128 - 1)) (by omega)
    simp only [Bool.false_eq_true, ↓reduceIte, dbl_msb_false hmsb, BitVec.getElem_shiftLeft,
      BitVec.getElem_ushiftRight]
    cases i with
    | zero =>
      rw [BitVec.getLsbD_eq_getElem (by omega)] at h0
      simp [h0]
    | succ k =>
      have hsub : 1 + k = k + 1 := by omega
      simp [hsub, BitVec.getLsbD_eq_getElem hi]
  · have hmsb : (((y ^^^ dblConst) >>> 1) ||| (1#128 <<< 127)).msb = true := by
      rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_or,
        BitVec.getElem_shiftLeft]
      simp
    simp only [↓reduceIte, dbl_msb_true hmsb, BitVec.getElem_xor, BitVec.getElem_shiftLeft,
      BitVec.getElem_or, BitVec.getElem_ushiftRight]
    cases i with
    | zero =>
      rw [BitVec.getLsbD_eq_getElem (by omega)] at h0
      have hc0 : dblConst.getLsbD 0 = true := rfl
      rw [BitVec.getLsbD_eq_getElem (by omega)] at hc0
      simp [hc0, h0]
    | succ k =>
      have hlt : k < 127 := by omega
      have hsub : 1 + k = k + 1 := by omega
      simp [hlt, hsub, BitVec.getLsbD_eq_getElem hi]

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

/-- `M1` and `M2` are disjoint for all 96-bit nonce prefixes because counter byte 1 differs
(`0x01` vs `0x02`, i.e., bit 112 is `true` in `M1` and `false` in `M2`). -/
theorem blockM1_ne_blockM2 (n₁ n₁' : BitVec 96) : blockM1 n₁ ≠ blockM2 n₁' := by
  intro h
  have hbit := congrArg (fun x : BitVec 128 => x.getLsbD 112) h
  simp only [blockM1, blockM2, BitVec.getLsbD_append, show ¬(112 < 96) by omega, ↓reduceIte] at hbit
  simp [m1Header, m2Header] at hbit

/-- `blockM1` is injective on 96-bit nonce prefixes. -/
theorem blockM1_injective : Function.Injective blockM1 := by
  intro a b h
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have hbit := congrArg (fun x : BitVec (32 + 96) => x[i]'(by omega)) h
  simpa only [blockM1, BitVec.getElem_append, hi, ↓reduceDIte] using hbit

/-- `blockM2` is injective on 96-bit nonce prefixes. -/
theorem blockM2_injective : Function.Injective blockM2 := by
  intro a b h
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have hbit := congrArg (fun x : BitVec (32 + 96) => x[i]'(by omega)) h
  simpa only [blockM2, BitVec.getElem_append, hi, ↓reduceDIte] using hbit

/-- The combined 2-block KDF input map `(n₁, b) ↦ M_{b+1}(n₁)` is injective: neither distinct
prefixes nor the two counter blocks ever collide. -/
theorem kdfBlock_injective : Function.Injective kdfBlock := by
  rintro ⟨a, b₁⟩ ⟨c, b₂⟩ h
  cases b₁ <;> cases b₂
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

/-- Query budget of `xaesKdfToBlockCipher`: one query for `L = E_K(0^128)` plus two block-cipher
queries per subkey query of `A`. -/
theorem isQueryBounded_xaesKdfToBlockCipher {q : ℕ}
    {A : PRF.Adversary (BitVec 96) (BitVec 256)} (hQ : A.IsQueryBounded q) :
    (xaesKdfToBlockCipher A).IsQueryBounded (2 * q + 1) := by
  have hQ2 : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ : BitVec 96 => 2)) A (q * 2) :=
    hQ.mul_of_le (c := 2) fun x => by cases x <;> simp
  have hsim (K1 : BitVec 128) :
      (ProbOracleComp.simulate (fun n₁ => do
        let y₁ ← ProbOracleComp.query (spec := fun _ : BitVec 128 => BitVec 128)
          (blockM1 n₁ ^^^ K1)
        let y₂ ← ProbOracleComp.query (spec := fun _ : BitVec 128 => BitVec 128)
          (blockM2 n₁ ^^^ K1)
        return y₁ ++ y₂) A).IsQueryBounded (2 * q) := by
    have hstep (n₁ : BitVec 96) :
        (do
          let y₁ ← ProbOracleComp.query (spec := fun _ : BitVec 128 => BitVec 128)
            (blockM1 n₁ ^^^ K1)
          let y₂ ← ProbOracleComp.query (spec := fun _ : BitVec 128 => BitVec 128)
            (blockM2 n₁ ^^^ K1)
          return y₁ ++ y₂).IsQueryBounded 2 :=
      (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
        (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0
    have hmul := ProbOracleComp.isCostBounded_simulate (coinCost := fun _ => 0)
      (cost := fun _ => 2) (cost' := fun _ => 1) hstep hQ2
    simpa only [mul_comm] using hmul
  have h1 := (ProbOracleComp.IsQueryBounded.query
    (spec := fun _ : BitVec 128 => BitVec 128) 0#128).bind fun L => hsim (dbl L)
  simpa only [xaesKdfToBlockCipher, Nat.add_comm] using h1

private def staticKdfProg (A : PRF.Adversary (BitVec 96) (BitVec 256)) :
    PRF.Adversary (BitVec 128) (BitVec 128) :=
  ProbOracleComp.simulate (fun n₁ => do
    let y₁ ← ProbOracleComp.query (spec := fun _ : BitVec 128 => BitVec 128) (blockM1 n₁)
    let y₂ ← ProbOracleComp.query (spec := fun _ : BitVec 128 => BitVec 128) (blockM2 n₁)
    return y₁ ++ y₂) A

private theorem isQueryBounded_staticKdfProg {q : ℕ}
    {A : PRF.Adversary (BitVec 96) (BitVec 256)} (hQ : A.IsQueryBounded q) :
    (staticKdfProg A).IsQueryBounded (2 * q) := by
  have hQ2 : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ : BitVec 96 => 2)) A (q * 2) :=
    hQ.mul_of_le (c := 2) fun x => by cases x <;> simp
  have hstep (n₁ : BitVec 96) :
      (do
        let y₁ ← ProbOracleComp.query (spec := fun _ : BitVec 128 => BitVec 128) (blockM1 n₁)
        let y₂ ← ProbOracleComp.query (spec := fun _ : BitVec 128 => BitVec 128) (blockM2 n₁)
        return y₁ ++ y₂).IsQueryBounded 2 :=
    (ProbOracleComp.IsQueryBounded.query _).bind fun _ =>
      (ProbOracleComp.IsQueryBounded.query _).bind fun _ => .pure _ 0
  simpa only [staticKdfProg, mul_comm] using
    ProbOracleComp.isCostBounded_simulate (coinCost := fun _ => 0)
      (cost := fun _ => 2) (cost' := fun _ => 1) hstep hQ2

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

private theorem runWith_query_eq {Q : Type} {R : Q → Type} {σ : Type}
    (o : (q : Q) → σ → PMF (R q × σ)) (q : Q) :
    ProbOracleComp.runWith o (ProbOracleComp.query (spec := R) q) = o q :=
  funext fun s => ProbOracleComp.runWith_query o q s

private theorem runWith_answer_xorShift (K1 : BitVec 128)
    (P : PRF.Adversary (BitVec 128) (BitVec 128))
    (cache : RandomOracle.Cache (fun _ : BitVec 128 => BitVec 128)) :
    (ProbOracleComp.runWith (RandomOracle.answer fun _ => PMF.uniformOfFintype (BitVec 128))
      (ProbOracleComp.simulate (fun u =>
        ProbOracleComp.query (spec := fun _ : BitVec 128 => BitVec 128) (u ^^^ K1)) P)
      cache).map (fun (out, c') => (out, fun u => c' (u ^^^ K1))) =
    ProbOracleComp.runWith (RandomOracle.answer fun _ => PMF.uniformOfFintype (BitVec 128))
      P (fun u => cache (u ^^^ K1)) := by
  rw [ProbOracleComp.runWith_simulate]
  simp only [runWith_query_eq]
  refine ProbOracleComp.runWith_map_state _ _ (fun c u => c (u ^^^ K1)) (fun q c => ?_) P cache
  unfold RandomOracle.answer
  cases h : c (q ^^^ K1) with
  | some v => simp [h]
  | none =>
    simp only [h, PMF.map_comp, Function.comp_def]
    refine congrArg (PMF.map · (PMF.uniformOfFintype (BitVec 128))) (funext fun v => ?_)
    refine Prod.ext rfl (funext fun u => ?_)
    by_cases hu : u = q
    · subst hu; simp
    · have hne : u ^^^ K1 ≠ q ^^^ K1 := fun heq => hu (by
        have := congrArg (· ^^^ K1) heq
        simpa [BitVec.xor_assoc] using this)
      simp [Function.update_of_ne hu, Function.update_of_ne hne]

private theorem eval_staticKdfProg_ideal (A : PRF.Adversary (BitVec 96) (BitVec 256)) :
    (ProbOracleComp.runWith (RandomOracle.answer fun _ => PMF.uniformOfFintype (BitVec 128))
      (staticKdfProg A) (fun _ => none)).map Prod.fst =
      ProbComp.eval (PRF.idealExperiment A) := by
  have h1 := (RandomOracle.uniform_interpret_prob_eq_lazy (staticKdfProg A)).symm
  simp only [PMF.monad_bind_eq_bind] at h1
  rw [h1, PRF.eval_idealExperiment]
  let pairEquiv : (BitVec 128 × BitVec 128) ≃ BitVec 256 := (bitVecAppendEquiv 128 128).symm
  let packEquiv : (BitVec 96 × Bool → BitVec 128) ≃ (BitVec 96 → BitVec 256) :=
    { toFun := fun g n₁ => pairEquiv (g (n₁, false), g (n₁, true))
      invFun := fun h p => if p.2 then (pairEquiv.symm (h p.1)).2 else (pairEquiv.symm (h p.1)).1
      left_inv := fun g => funext fun ⟨n₁, b⟩ => by cases b <;> simp
      right_inv := fun h => funext fun n₁ => by simp }
  have hpush : (PMF.uniformOfFintype (BitVec 128 → BitVec 128)).map
      (fun f n₁ => f (blockM1 n₁) ++ f (blockM2 n₁)) =
      PMF.uniformOfFintype (BitVec 96 → BitVec 256) := by
    have hcomp : (fun f : BitVec 128 → BitVec 128 => fun n₁ => f (blockM1 n₁) ++ f (blockM2 n₁)) =
        packEquiv ∘ (fun f => f ∘ kdfBlock) := rfl
    rw [hcomp, ← PMF.map_comp,
      PMF.uniformOfFintype_map_comp kdfBlock_injective,
      PMF.uniformOfFintype_map_equiv packEquiv]
  rw [← hpush, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun f => ?_)
  change OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun q => PMF.pure (f q))
      (staticKdfProg A) =
    OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun x =>
      PMF.pure (f (blockM1 x) ++ f (blockM2 x))) A
  have hl : OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun q => PMF.pure (f q))
      (staticKdfProg A) = ProbComp.eval ((staticKdfProg A).run fun q => pure (f q)) :=
    (ProbOracleComp.eval_run (staticKdfProg A) fun q => pure (f q)).symm
  have hr : OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun x =>
      PMF.pure (f (blockM1 x) ++ f (blockM2 x))) A =
      ProbComp.eval (A.run fun x => pure (f (blockM1 x) ++ f (blockM2 x))) :=
    (ProbOracleComp.eval_run A fun x => pure (f (blockM1 x) ++ f (blockM2 x))).symm
  rw [hl, hr]
  simp only [staticKdfProg, ProbOracleComp.run_simulate, ProbOracleComp.run_bind,
    ProbOracleComp.run_query, ProbOracleComp.run_pure, pure_bind]

private theorem advantage_ideal_xaesKdfToBlockCipher_le {q : ℕ}
    {A : PRF.Adversary (BitVec 96) (BitVec 256)} (hQ : A.IsQueryBounded q) :
    Game.advantage (ProbComp.eval (PRF.idealExperiment (xaesKdfToBlockCipher A)))
      (ProbComp.eval (PRF.idealExperiment A)) ≤ (2 * q : ℝ≥0) / 2 ^ 128 := by
  have hlazy : ProbComp.eval (PRF.idealExperiment (xaesKdfToBlockCipher A)) =
      (PMF.uniformOfFintype (BitVec 128)).bind fun L =>
        (ProbOracleComp.runWith (RandomOracle.answer fun _ => PMF.uniformOfFintype (BitVec 128))
          (staticKdfProg A) (Function.update (fun _ => none) (dbl L) (some L))).map Prod.fst := by
    rw [PRF.eval_idealExperiment]
    have h := RandomOracle.uniform_interpret_prob_eq_lazy (xaesKdfToBlockCipher A)
    simp only [PMF.monad_bind_eq_bind] at h
    rw [h]
    simp only [xaesKdfToBlockCipher, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      RandomOracle.answer, PMF.map_bind, PMF.bind_map, Function.comp_def]
    refine congrArg (PMF.bind (PMF.uniformOfFintype (BitVec 128))) (funext fun L => ?_)
    have hprog : ProbOracleComp.simulate (fun n₁ => do
          let y₁ ← ProbOracleComp.query (spec := fun _ : BitVec 128 => BitVec 128)
            (blockM1 n₁ ^^^ dbl L)
          let y₂ ← ProbOracleComp.query (spec := fun _ : BitVec 128 => BitVec 128)
            (blockM2 n₁ ^^^ dbl L)
          return y₁ ++ y₂) A =
        ProbOracleComp.simulate (fun u =>
          ProbOracleComp.query (spec := fun _ : BitVec 128 => BitVec 128) (u ^^^ dbl L))
          (staticKdfProg A) := by
      simp only [staticKdfProg, ProbOracleComp.simulate_simulate, ProbOracleComp.simulate_bind,
        ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure]
    rw [hprog]
    have hsh := congrArg (PMF.map Prod.fst) (runWith_answer_xorShift (dbl L) (staticKdfProg A)
      (Function.update (fun _ => none) 0#128 (some L)))
    simp only [PMF.map_comp, Function.comp_def] at hsh
    rw [hsh]
    congr 2
    funext u
    by_cases hu : u = dbl L
    · subst hu; simp [BitVec.xor_self]
    · have hne : u ^^^ dbl L ≠ 0#128 := fun h0 => hu (by
        have := congrArg (· ^^^ dbl L) h0
        simpa [BitVec.xor_assoc] using this)
      simp [Function.update_of_ne hu, Function.update_of_ne hne]
  have hclose := RandomOracle.closeTo_runWith_answer_of_hit_le
    (fun _ : BitVec 128 => PMF.uniformOfFintype (BitVec 128))
    (PMF.uniformOfFintype (BitVec 128))
    (fun L => Function.update (fun _ => none) (dbl L) (some L))
    (fun _ => none) (fun L => {dbl L}) ((2 ^ 128 : ℝ≥0∞)⁻¹)
    (fun L _ u hu => Function.update_of_ne hu _ _)
    (fun u => by
      have hset : {L : BitVec 128 | u ∈ ({dbl L} : Set (BitVec 128))} = {undbl u} := by
        ext L
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        exact ⟨fun h => by rw [h, undbl_dbl], fun h => by rw [h, dbl_undbl]⟩
      rw [hset, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, card_bitVec_eq]
      simp only [Nat.cast_pow, Nat.cast_ofNat]
      exact le_rfl)
    (staticKdfProg A) (isQueryBounded_staticKdfProg hQ)
  rw [← hlazy, eval_staticKdfProg_ideal] at hclose
  have hcoe := Game.closeTo_iff_coe_advantage_le.mp hclose
  rw [← ENNReal.coe_le_coe]
  refine hcoe.trans_eq ?_
  rw [ENNReal.coe_div (by positivity), ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.coe_ofNat,
    ENNReal.coe_pow, ENNReal.coe_ofNat, div_eq_mul_inv]
  simp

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
  have hswR := PRP.prfAdvantage_le_advantage_add E (isQueryBounded_xaesKdfToBlockCipher hQ)
  rw [card_bitVec_eq] at hswR
  have hsw : PRF.advantage (fun k => ⇑(E k)) (xaesKdfToBlockCipher A) ≤
      PRP.advantage E (xaesKdfToBlockCipher A) + ((2 * q + 1).choose 2 : ℝ≥0) / 2 ^ 128 := by
    rw [← NNReal.coe_le_coe]
    simpa only [NNReal.coe_add, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow,
      NNReal.coe_ofNat, Nat.cast_pow, Nat.cast_ofNat] using hswR
  have htri : PRF.advantage (xaesSubkey (fun k => ⇑(E k))) A ≤
      PRF.advantage (fun k => ⇑(E k)) (xaesKdfToBlockCipher A) +
        Game.advantage (ProbComp.eval (PRF.idealExperiment (xaesKdfToBlockCipher A)))
          (ProbComp.eval (PRF.idealExperiment A)) := by
    unfold PRF.advantage
    rw [eval_realExperiment_xaesSubkey]
    exact Game.advantage_triangle
      (ProbComp.eval (PRF.realExperiment (fun k => ⇑(E k)) (xaesKdfToBlockCipher A)))
      (ProbComp.eval (PRF.idealExperiment (xaesKdfToBlockCipher A)))
      (ProbComp.eval (PRF.idealExperiment A))
  calc PRF.advantage (xaesSubkey (fun k => ⇑(E k))) A
      ≤ PRF.advantage (fun k => ⇑(E k)) (xaesKdfToBlockCipher A) +
          Game.advantage (ProbComp.eval (PRF.idealExperiment (xaesKdfToBlockCipher A)))
            (ProbComp.eval (PRF.idealExperiment A)) := htri
    _ ≤ (PRP.advantage E (xaesKdfToBlockCipher A) + ((2 * q + 1).choose 2 : ℝ≥0) / 2 ^ 128) +
          (2 * q : ℝ≥0) / 2 ^ 128 :=
        add_le_add hsw (advantage_ideal_xaesKdfToBlockCipher_le hQ)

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

/-- `splitNonceCPAAdversary` preserves adaptive distinct-prefix budgets. -/
theorem prefixBudgeted_splitNonceCPAAdversary {seen : List (BitVec 96)} {q₁ : ℕ}
    {A : ProbOracleComp (fun _ : MessagePair M × D × BitVec 192 => Option C) Bool}
    (hbud : PrefixBudgeted xaesCPAQueryPrefix (fun _ => none) seen q₁ A) :
    PrefixBudgeted cpaQueryPrefix (fun _ => none) seen q₁ (splitNonceCPAAdversary A) := by
  induction hbud with
  | pureSeen _ => exact .pureSeen fun _ h => by cases h
  | pureFresh => exact .pureFresh
  | sample _ ih =>
    simpa only [splitNonceCPAAdversary, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_sample] using PrefixBudgeted.sample ih
  | querySeen hmem _ ih =>
    rename_i q _ _ _ _
    rcases q with ⟨pair, d, n⟩
    simp only [splitNonceCPAAdversary, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query]
    exact PrefixBudgeted.querySeen (prefixOf := cpaQueryPrefix)
      (q := (pair, d, splitNonce n)) hmem ih
  | queryFresh _ ih =>
    rename_i q _ _ _ _
    rcases q with ⟨pair, d, n⟩
    simp only [splitNonceCPAAdversary, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query]
    exact PrefixBudgeted.queryFresh (prefixOf := cpaQueryPrefix)
      (q := (pair, d, splitNonce n)) ih

/-- `splitNonceIntCtxtAdversary` preserves adaptive distinct-prefix budgets. -/
theorem prefixBudgeted_splitNonceIntCtxtAdversary {seen : List (BitVec 96)} {q₁ : ℕ}
    {A : ProbOracleComp (fun _ : NonceCipher.EncQuery M D (BitVec 192) => Option C)
      (Option (NonceCipher.Forgery C D (BitVec 192)))}
    (hbud : PrefixBudgeted xaesEncQueryPrefix xaesForgeryPrefix seen q₁ A) :
    PrefixBudgeted encQueryPrefix forgeryPrefix seen q₁ (splitNonceIntCtxtAdversary A) := by
  induction hbud with
  | pureSeen ha =>
    rename_i out _ _
    simp only [splitNonceIntCtxtAdversary, ProbOracleComp.simulate_pure, map_pure]
    refine .pureSeen fun p hp => ha p ?_
    cases out with
    | none => cases hp
    | some f => exact hp
  | pureFresh =>
    simp only [splitNonceIntCtxtAdversary, ProbOracleComp.simulate_pure, map_pure]
    exact .pureFresh
  | sample _ ih =>
    simp only [splitNonceIntCtxtAdversary, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_sample, map_eq_bind_pure_comp, bind_assoc] at ih ⊢
    exact .sample ih
  | querySeen hmem _ ih =>
    simp only [splitNonceIntCtxtAdversary, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, map_eq_bind_pure_comp, bind_assoc] at ih ⊢
    exact .querySeen hmem ih
  | queryFresh _ ih =>
    simp only [splitNonceIntCtxtAdversary, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_query, map_eq_bind_pure_comp, bind_assoc] at ih ⊢
    exact .queryFresh ih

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
    rw [splitNonceCPAAdversary, ProbOracleComp.runWith_simulate]
    simp only [runWith_query_eq]
    have hmap := congrArg (PMF.map fun (g, ok, _) => ok && g) <|
      ProbOracleComp.runWith_map_state
        (fun q s => ProbComp.eval ((xaes256GcmCipher E baseAead).cpaOracle valid
          (fun n => validNoncePair validN₁ validN₂ (splitNonce n)) k b q s))
        (fun q s => ProbComp.eval ((extendNonceCipher (xaesSubkey E) baseAead).cpaOracle valid
          (validNoncePair validN₁ validN₂) k b (q.1, q.2.1, splitNonce q.2.2) s))
        (fun (ok, seen) => (ok, seen.map splitNonce))
        (fun ⟨pair, d, n⟩ ⟨ok, seen⟩ => by
          have hmem : (splitNonce n ∈ seen.map splitNonce) ↔ (n ∈ seen) :=
            ⟨fun h => by
              obtain ⟨m, hm, heq⟩ := List.mem_map.mp h
              exact nonceEquiv.injective heq ▸ hm,
            fun h => List.mem_map.mpr ⟨n, h, rfl⟩⟩
          simp only [NonceCipher.cpaOracle, hmem]
          split_ifs <;> simp [extendNonceCipher])
        A (true, [])
    simpa only [PMF.map_comp, Function.comp_def, List.map_nil] using hmap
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
  have hexp :
      ProbComp.eval ((xaes256GcmCipher E baseAead).intCtxtExperiment (ProbComp.uniform (BitVec 256))
        validMsg (fun n => validNoncePair validN₁ validN₂ (splitNonce n)) A) =
      ProbComp.eval ((extendNonceCipher (xaesSubkey E) baseAead).intCtxtExperiment
        (ProbComp.uniform (BitVec 256)) validMsg (validNoncePair validN₁ validN₂)
        (splitNonceIntCtxtAdversary A)) := by
    simp only [NonceCipher.eval_intCtxtExperiment]
    refine congrArg (PMF.bind _) (funext fun k => ?_)
    let mapForgery (f : NonceCipher.Forgery C D (BitVec 192)) :
        NonceCipher.Forgery C D (BitVec 96 × BitVec 96) :=
      ⟨f.ct, f.ad, splitNonce f.nonce⟩
    have hmapF_inj : Function.Injective mapForgery := by
      rintro ⟨c₁, d₁, n₁⟩ ⟨c₂, d₂, n₂⟩ h
      simp only [mapForgery, NonceCipher.Forgery.mk.injEq] at h
      cases h.1
      cases h.2.1
      rw [nonceEquiv.injective h.2.2]
    rw [splitNonceIntCtxtAdversary, ProbOracleComp.runWith_map, ProbOracleComp.runWith_simulate,
      PMF.map_comp]
    simp only [runWith_query_eq]
    have hmap := ProbOracleComp.runWith_map_state
      (fun q s => ProbComp.eval ((xaes256GcmCipher E baseAead).intCtxtOracle validMsg
        (fun n => validNoncePair validN₁ validN₂ (splitNonce n)) k q s))
      (fun q s => ProbComp.eval ((extendNonceCipher (xaesSubkey E) baseAead).intCtxtOracle validMsg
        (validNoncePair validN₁ validN₂) k ⟨q.msg, q.ad, splitNonce q.nonce⟩ s))
      (fun st => ⟨st.ok, st.seen.map splitNonce, st.log.map mapForgery⟩)
      (fun q st => by
        have hmem : (splitNonce q.nonce ∈ st.seen.map splitNonce) ↔ (q.nonce ∈ st.seen) :=
          ⟨fun h => by
            obtain ⟨m, hm, heq⟩ := List.mem_map.mp h
            exact nonceEquiv.injective heq ▸ hm,
          fun h => List.mem_map.mpr ⟨q.nonce, h, rfl⟩⟩
        simp only [NonceCipher.intCtxtOracle, mapForgery, hmem]
        split_ifs <;> simp [extendNonceCipher])
      A ⟨true, [], []⟩
    have hfinal := congrArg (PMF.map fun (out, st) =>
      (extendNonceCipher (xaesSubkey E) baseAead).intCtxtWins (validNoncePair validN₁ validN₂)
        k (out.map mapForgery) st) hmap
    simp only [PMF.map_comp, Function.comp_def, List.map_nil] at hfinal
    simp only [Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq]
    rw [← hfinal]
    refine congrArg (PMF.map · _) (funext fun ⟨out, st⟩ => ?_)
    cases out with
    | none => rfl
    | some f =>
      have hmemL : (mapForgery f ∈ st.log.map mapForgery) ↔ (f ∈ st.log) :=
        ⟨fun h => by
          obtain ⟨g, hg, heq⟩ := List.mem_map.mp h
          exact hmapF_inj heq ▸ hg,
        fun h => List.mem_map.mpr ⟨f, h, rfl⟩⟩
      simp [NonceCipher.intCtxtWins, mapForgery, hmemL, extendNonceCipher]
  simp only [NonceCipher.intCtxtAdvantage, hexp]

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
  have hbase := cpaAdvantage_extendNonceCipher_le (xaesSubkey (fun k => ⇑(E k))) baseAead
    valid validN₁ validN₂ hSample hbud
  have hprfF := prfAdvantage_xaesSubkey_le E
    (isQueryBounded_kdfCPAReduction baseAead valid validN₁ validN₂ false hbud)
  have hprfT := prfAdvantage_xaesSubkey_le E
    (isQueryBounded_kdfCPAReduction baseAead valid validN₁ validN₂ true hbud)
  refine hbase.trans ?_
  have hsum :
      PRF.advantage (xaesSubkey (fun k => ⇑(E k)))
          (kdfCPAReduction baseAead valid validN₁ validN₂ false (splitNonceCPAAdversary A)) +
        PRF.advantage (xaesSubkey (fun k => ⇑(E k)))
          (kdfCPAReduction baseAead valid validN₁ validN₂ true (splitNonceCPAAdversary A)) ≤
      PRP.advantage E (xaesKdfToBlockCipher
          (kdfCPAReduction baseAead valid validN₁ validN₂ false (splitNonceCPAAdversary A))) +
        PRP.advantage E (xaesKdfToBlockCipher
          (kdfCPAReduction baseAead valid validN₁ validN₂ true (splitNonceCPAAdversary A))) +
        2 * (((2 * q₁ + 1).choose 2 : ℝ≥0) / 2 ^ 128 + (2 * q₁ : ℝ≥0) / 2 ^ 128) := by
    have h2 := add_le_add hprfF hprfT
    refine h2.trans_eq ?_
    ring
  exact add_le_add hsum le_rfl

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
  have hbase := intCtxtAdvantage_extendNonceCipher_le (xaesSubkey (fun k => ⇑(E k))) baseAead
    validMsg validN₁ validN₂ hSample hbud
  have hprf := prfAdvantage_xaesSubkey_le E
    (isQueryBounded_kdfIntCtxtReduction baseAead validMsg validN₁ validN₂ hbud)
  exact hbase.trans (add_le_add hprf le_rfl)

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
  have h : ComputableInPolyTime
      (fun L : BitVec 128 =>
        if L.getLsbD 127 then (L.extractLsb' 0 127 ++ 0#1) ^^^ dblConst
        else L.extractLsb' 0 127 ++ 0#1)
      (encBitVec 128) (encBitVec 128) := by
    realize_ppt
  refine h.of_enc_eq fun L => congrArg (encBitVec 128) ?_
  have hshift : L.extractLsb' 0 127 ++ 0#1 = L <<< 1 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_zero, BitVec.getLsbD_extractLsb',
      Nat.zero_add, BitVec.getLsbD_shiftLeft]
    by_cases h0 : i < 1
    · simp [show i = 0 by omega]
    · simp [h0, show i - 1 < 127 by omega, show i < 128 by omega]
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

private theorem simulate_stateless_functionOracle {Q₁ Q₂ Q₃ R₁ : Type}
    {spec₂ : Q₂ → Type} {spec₃ : Q₃ → Type}
    (c : OracleCodec Unit Q₁ fun _ => R₁)
    (sim : (q : Q₂) → ProbOracleComp spec₃ (spec₂ q))
    (h : Q₁ → ProbOracleComp spec₂ R₁) (req : Unit × List Bool) :
    ProbOracleComp.simulate sim (c.functionOracle (m := ProbOracleComp spec₂) h req) =
      c.functionOracle (m := ProbOracleComp spec₃) (fun q => ProbOracleComp.simulate sim (h q))
        req := by
  unfold OracleCodec.functionOracle
  cases c.decodeQuery req with
  | none => rfl
  | some q => exact ProbOracleComp.simulate_map sim (c.encodeReply q) (h q)

private theorem isOraclePPTOn_stateless_wordAdapter {Q₁ R₁ Q₂ R₂ Caller α : Type}
    {encCaller : Caller ↪ List Bool}
    {encQ₁ : Q₁ ↪ List Bool} {encR₁ : R₁ ↪ List Bool}
    {encQ₂ : Q₂ ↪ List Bool} {encR₂ : R₂ ↪ List Bool}
    (pcIn : PolyCodec Q₁ R₁ encQ₁ encR₁)
    (pcOut : PolyCodec Q₂ R₂ encQ₂ encR₂)
    {outEnc : α ↪ List Bool} {AWord : FunctionOracleComp Unit α}
    (hA : IsOraclePPTOn encUnit outEnc fun _ => AWord)
    {typed : Caller → Q₁ → ProbOracleComp (fun _ : Q₂ => R₂) R₁}
    (htyped : IsOraclePPTOn (encProd encCaller encQ₁) encR₁ fun p =>
      pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply (typed p.1 p.2)) :
    IsOraclePPTOn encCaller outEnc fun a =>
      pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (ProbOracleComp.simulate (typed a) (pcIn.codec.adapt AWord)) := by
  have hHandler : IsOraclePPTOn (encStatelessHandlerCall encCaller (encFinEnum Unit)) encBits
      fun pair => pcIn.codec.functionOracle (m := FunctionOracleComp Unit)
        (fun q => pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply (typed pair.1 q))
        pair.2 := by
    have hDec : ComputableInPolyTime
        (fun p : Caller × (Unit × List Bool) => pcIn.codec.decodeQuery p.2)
        (encStatelessHandlerCall encCaller (encFinEnum Unit)) (encSilentOption encQ₁) :=
      pcIn.hDecodeQuery.comp (ComputableInPolyTime.snd _ _)
    have hNone : IsOraclePPTOn (Operation := Unit)
        (encStatelessHandlerCall encCaller (encFinEnum Unit)) encBits fun _ => pure [] := by
      realize_ppt
    have hSome : IsOraclePPTOn (encProd (encStatelessHandlerCall encCaller (encFinEnum Unit)) encQ₁)
        encBits fun r =>
        pcIn.codec.encodeReply r.2 <$>
          pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply (typed r.1.1 r.2) := by
      have hPre := htyped.preprocess
        (input := encProd (encStatelessHandlerCall encCaller (encFinEnum Unit)) encQ₁)
        (prepare := fun r : (Caller × (Unit × List Bool)) × Q₁ => (r.1.1, r.2))
        (by realize_ppt)
      have hEnc := pcIn.hEncodeReply
      exact hPre.map_with (by realize_ppt)
    refine (IsOraclePPTOn.optionElim hDec
      (onSome := fun p q => pcIn.codec.encodeReply q <$>
        pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply (typed p.1 q))
      hNone hSome).of_eq fun ⟨a, req⟩ => ?_
    unfold OracleCodec.functionOracle
    cases pcIn.codec.decodeQuery req <;> rfl
  refine (hA.isOraclePPTOn_simulate (operationEncoding := encFinEnum Unit)
    (handler := fun a req => pcIn.codec.functionOracle (m := FunctionOracleComp Unit)
      (fun q => pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply (typed a q)) req)
    (.const ()) hHandler).congr fun a _ _ _ => ?_
  refine congrArg (fun p => ProbOracleComp.runWith _ p _) ?_
  simp only [OracleCodec.toWord, OracleCodec.adapt, ProbOracleComp.simulate_simulate,
    simulate_stateless_functionOracle, ProbOracleComp.simulate_query]

/-- **Fixed-parameter strict oracle-PPT certificate for `xaesKdfToBlockCipher`**: translating
`xaesKdfToBlockCipher` to word queries via `PolyCodec` on `encBitVec` preserves `IsOraclePPTOn`. -/
theorem isOraclePPTOn_xaesKdfToBlockCipher
    (pcIn : PolyCodec (BitVec 96) (BitVec 256) (encBitVec 96) (encBitVec 256))
    (pcOut : PolyCodec (BitVec 128) (BitVec 128) (encBitVec 128) (encBitVec 128))
    (AWord : FunctionOracleComp Unit Bool) (hA : IsOraclePPTOn encUnit encBool fun _ => AWord) :
    IsOraclePPTOn encUnit encBool fun _ =>
      pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (xaesKdfToBlockCipher (pcIn.codec.adapt AWord)) := by
  have hQWord : IsOraclePPTOn (encBitVec 128) (encBitVec 128)
      (fun u => pcOut.codec.queryWord pcOut.replyCap pcOut.decodeReply u) :=
    IsOraclePPTOn.queryWord pcOut.codec pcOut.hEncodeQuery pcOut.hReplyCap pcOut.hDecodeReply
  have hInit : IsOraclePPTOn encUnit (encBitVec 128) fun _ =>
      dbl <$> pcOut.codec.queryWord pcOut.replyCap pcOut.decodeReply 0#128 :=
    (hQWord.preprocess (ComputableInPolyTime.const 0#128)).map computableInPolyTime_dbl
  have hM1 := computableInPolyTime_blockM1
  have hM2 := computableInPolyTime_blockM2
  let step (K1 : BitVec 128) (n₁ : BitVec 96) :
      ProbOracleComp (fun _ : BitVec 128 => BitVec 128) (BitVec 256) := do
    let y₁ ← ProbOracleComp.query (spec := fun _ : BitVec 128 => BitVec 128) (blockM1 n₁ ^^^ K1)
    let y₂ ← ProbOracleComp.query (spec := fun _ : BitVec 128 => BitVec 128) (blockM2 n₁ ^^^ K1)
    return y₁ ++ y₂
  have hStep : IsOraclePPTOn (encProd (encBitVec 128) (encBitVec 96)) (encBitVec 256) fun p =>
      pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply (step p.1 p.2) := by
    have h1 : IsOraclePPTOn (encProd (encBitVec 128) (encBitVec 96)) (encBitVec 128) fun p =>
        pcOut.codec.queryWord pcOut.replyCap pcOut.decodeReply (blockM1 p.2 ^^^ p.1) :=
      hQWord.preprocess (by realize_ppt)
    have h2 : IsOraclePPTOn (encProd (encProd (encBitVec 128) (encBitVec 96)) (encBitVec 128))
        (encBitVec 256) fun r =>
        (fun y₂ => r.2 ++ y₂) <$>
          pcOut.codec.queryWord pcOut.replyCap pcOut.decodeReply (blockM2 r.1.2 ^^^ r.1.1) :=
      (hQWord.preprocess
        (prepare := fun r : (BitVec 128 × BitVec 96) × BitVec 128 => blockM2 r.1.2 ^^^ r.1.1)
        (by realize_ppt)).map_with (by realize_ppt)
    refine (h1.bind_with
      (second := fun p y₁ => (fun y₂ => y₁ ++ y₂) <$>
        pcOut.codec.queryWord pcOut.replyCap pcOut.decodeReply (blockM2 p.2 ^^^ p.1))
      h2).of_eq fun ⟨K1, n₁⟩ => ?_
    simp only [step, OracleCodec.toWord_bind, OracleCodec.toWord_query, OracleCodec.toWord_pure,
      map_eq_bind_pure_comp, Function.comp_def]
  have hSim := isOraclePPTOn_stateless_wordAdapter pcIn pcOut hA hStep
  refine (hInit.bind hSim).congr fun _ _ _ _ => ?_
  refine congrArg (fun p => ProbOracleComp.runWith _ p _) ?_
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
  have hQWord : IsOraclePPTOn
      (encExtCPAQuery encM encD (encBitVec 96) (encBitVec 96))
      (encSilentOption encC)
      (fun q => pcOut.codec.queryWord pcOut.replyCap pcOut.decodeReply q) :=
    IsOraclePPTOn.queryWord pcOut.codec pcOut.hEncodeQuery pcOut.hReplyCap pcOut.hDecodeReply
  have hTyped : IsOraclePPTOn
      (encProd encUnit (encProd (encMessagePair encM) (encProd encD (encBitVec 192))))
      (encSilentOption encC) fun p =>
      pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        ((fun (pair, d, n) => ProbOracleComp.query
          (spec := fun _ : MessagePair M × D × (BitVec 96 × BitVec 96) => Option C)
          (pair, d, splitNonce n)) p.2) :=
    (hQWord.preprocess
      (prepare := fun p : Unit × (MessagePair M × D × BitVec 192) =>
        (p.2.1, p.2.2.1, splitNonce p.2.2.2))
      (by realize_ppt)).of_eq fun ⟨_, _, _, _⟩ => by simp only [OracleCodec.toWord_query]
  exact isOraclePPTOn_stateless_wordAdapter pcIn pcOut hA
    (typed := fun (_ : Unit) (pair, d, n) =>
      ProbOracleComp.query
        (spec := fun _ : MessagePair M × D × (BitVec 96 × BitVec 96) => Option C)
        (pair, d, splitNonce n)) hTyped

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
  have hQWord : IsOraclePPTOn
      (NonceCipher.encEncQuery encM encD (encProd (encBitVec 96) (encBitVec 96)))
      (encSilentOption encC)
      (fun q => pcOut.codec.queryWord pcOut.replyCap pcOut.decodeReply q) :=
    IsOraclePPTOn.queryWord pcOut.codec pcOut.hEncodeQuery pcOut.hReplyCap pcOut.hDecodeReply
  have hTyped : IsOraclePPTOn
      (encProd encUnit (NonceCipher.encEncQuery encM encD (encBitVec 192)))
      (encSilentOption encC) fun p =>
      pcOut.codec.toWord pcOut.replyCap pcOut.decodeReply
        (ProbOracleComp.query
          (spec := fun _ : NonceCipher.EncQuery M D (BitVec 96 × BitVec 96) => Option C)
          ⟨p.2.msg, p.2.ad, splitNonce p.2.nonce⟩) :=
    (hQWord.preprocess
      (prepare := fun p : Unit × NonceCipher.EncQuery M D (BitVec 192) =>
        ⟨p.2.msg, p.2.ad, splitNonce p.2.nonce⟩)
      (by realize_ppt)).of_eq fun _ => by simp only [OracleCodec.toWord_query]
  have hSim := isOraclePPTOn_stateless_wordAdapter pcIn pcOut hA
    (typed := fun (_ : Unit) (q : NonceCipher.EncQuery M D (BitVec 192)) =>
      ProbOracleComp.query
        (spec := fun _ : NonceCipher.EncQuery M D (BitVec 96 × BitVec 96) => Option C)
        ⟨q.msg, q.ad, splitNonce q.nonce⟩) hTyped
  refine (hSim.map (f := fun out => out.map fun f => ⟨f.ct, f.ad, splitNonce f.nonce⟩)
    (by realize_ppt)).congr fun _ _ _ _ => ?_
  refine congrArg (fun p => ProbOracleComp.runWith _ p _) ?_
  simp only [splitNonceIntCtxtAdversary, OracleCodec.toWord_map]

end Efficiency

/-! ### 5. Specification test vectors and concrete non-vacuity witness -/

section TestVectorsAndWitness

/-- Official [C2SPXAES256GCM] Test Vector 1 (`MSB₁(L) = 0`) and Test Vector 2 (`MSB₁(L) = 1`):
verifies `splitNonce`, `blockM1`, `blockM2`, `blockM1 ≠ blockM2`, `dbl` on both carry branches,
and the complete `xaesSubkey` output `Kₓ` on 3-point stub block ciphers matching AES-256-ECB on
`0#128`, `M1 ⊕ K1`, and `M2 ⊕ K1`. -/
private example :
    let N : BitVec 192 := 0x4142434445464748494a4b4c4d4e4f505152535455565758#192
    let E₁ : BitVec 256 → BitVec 128 → BitVec 128 := fun _ x =>
      if x = 0#128 then 0x7298caa565031eadc6ce23d23ea66378#128
      else if x = 0xe530cd4a8b447e1fc8da00ec34068dbc#128 then
        0xc8612c9ed53fe43e8e005b828a1631a0#128
      else if x = 0xe533cd4a8b447e1fc8da00ec34068dbc#128 then
        0xbbcb6ab2f46514ec4f439fcfd0fa969b#128
      else 0#128
    let E₂ : BitVec 256 → BitVec 128 → BitVec 128 := fun _ x =>
      if x = 0#128 then 0x91c08762876dccf9ba204a33768fa5fe#128
      else if x = 0x238056c54f99dab73106d32ea4550037#128 then
        0xe9c621d4cdd9b11b00a6427ad7e559ae#128
      else if x = 0x238356c54f99dab73106d32ea4550037#128 then
        0xedd66b3857646677748f8ca796cb3fd8#128
      else 0#128
    splitNonce N = (0x4142434445464748494a4b4c#96, 0x4d4e4f505152535455565758#96) ∧
    blockM1 (splitNonce N).1 = 0x000158004142434445464748494a4b4c#128 ∧
    blockM2 (splitNonce N).1 = 0x000258004142434445464748494a4b4c#128 ∧
    blockM1 (splitNonce N).1 ≠ blockM2 (splitNonce N).1 ∧
    dbl 0x7298caa565031eadc6ce23d23ea66378#128 = 0xe531954aca063d5b8d9c47a47d4cc6f0#128 ∧
    dbl 0x91c08762876dccf9ba204a33768fa5fe#128 = 0x23810ec50edb99f374409466ed1f4b7b#128 ∧
    xaesSubkey E₁ 0x0101010101010101010101010101010101010101010101010101010101010101#256
        (splitNonce N).1 =
      0xc8612c9ed53fe43e8e005b828a1631a0bbcb6ab2f46514ec4f439fcfd0fa969b#256 ∧
    xaesSubkey E₂ 0x0303030303030303030303030303030303030303030303030303030303030303#256
        (splitNonce N).1 =
      0xe9c621d4cdd9b11b00a6427ad7e559aeedd66b3857646677748f8ca796cb3fd8#256 := by
  refine ⟨rfl, rfl, rfl, blockM1_ne_blockM2 _ _, rfl, rfl, by decide, by decide⟩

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
