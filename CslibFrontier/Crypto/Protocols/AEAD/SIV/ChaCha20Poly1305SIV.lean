/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.AEAD.ChaCha20Poly1305
public import CslibFrontier.Crypto.Primitives.ByteString.LittleEndian
public import CslibFrontier.Crypto.Primitives.ByteString.Xor
public import CslibFrontier.Crypto.Protocols.AEAD.SIV
import CslibFrontier.Crypto.Primitives.ByteString.Uniform

/-!
# C2SP ChaCha20-Poly1305-SIV (`c2sp.org/chacha20-poly1305-siv`)

This module formalizes the C2SP `ChaCha20-Poly1305-SIV` (`CCP-SIV`) misuse-resistant,
key-committing AEAD specification ([C2SPChaCha20Poly1305SIV], v0.0.1 by Samuel Lucas, pinned to
`C2SP/C2SP@036496465e60816d209d67dbf550e5f3d7c79d81`) on top of the Layer-A SIV engine
(`CslibFrontier.Crypto.Protocols.AEAD.SIV`) and the canonical RFC 8439 ChaCha20, Poly1305, and
ChaCha20-Poly1305 AEAD framing modules (`CslibFrontier.Crypto.Primitives.StreamCipher.ChaCha20`,
`MAC.Poly1305`, `AEAD.ChaCha20Poly1305`).

## Specification mapping ([C2SPChaCha20Poly1305SIV])

1. **Types and primitive parameters ([C2SPChaCha20Poly1305SIV] lines 82–90):**
   * Fixed-width byte-string types `Key := FixedBytes 32`, `Nonce := FixedBytes 16`,
     `Tag := FixedBytes 32` (`tagLen = 32`), `Poly1305Tag := FixedBytes 16`,
     `ChaChaBlock := FixedBytes 64`, `ChaChaNonce := FixedBytes 12`, and
     `Counter32 := Fin (2 ^ 32)`.
   * Parameterized over any RFC 8439 ChaCha20 64-byte block function
     `ChaChaBlockFn := Key → Counter32 → ChaChaNonce → ChaChaBlock` and raw Poly1305 MAC
     `Poly1305Fn := Key → List Byte → Poly1305Tag`; end-to-end test vectors instantiate these
     directly with canonical `ChaCha20.chacha20Block` (via a 3-line adapter) and
     `Poly1305.poly1305Mac`.

2. **Exact framing, subkey derivation, and RFC 8439 Poly1305 padding (lines 71–81, 123–178):**
   * `splitNonce16` splits a 16-byte nonce or Poly1305 tag into `(ReadLE32(x[0..4]), x[4..16])`
     with inverse `joinNonce16` (`splitNonce16_bijective`).
   * `lo32` (`b[0..32]`) and `hi32` (`b[32..64]`) split each 64-byte ChaCha20 block into halves.
   * Associated data and plaintext are framed with canonical `ChaCha20Poly1305.macInput ad pt`
     (`ad || pad16(ad) || pt || pad16(pt) || LE64(|ad|) || LE64(|pt|)`), proved injective in
     `CslibFrontier.Crypto.Primitives.AEAD.ChaCha20Poly1305` (`macInput_injective` and
     `macInput_injective_of_ciphertext_length_eq`).
   * `ccpSivCipher` instantiates `singleKeySIVCipher` with:
     - `subkeys = ChaCha20(key, ReadLE32(nonce[0..4]), nonce[4..16], allZeros)`
     - `poly1305Tag = Poly1305(subkeys[0..32], ChaCha20Poly1305.macInput ad pt)`
     - `tag = ChaCha20(subkeys[32..64], ReadLE32(poly1305Tag[0..4]),`
       `poly1305Tag[4..16], allZeros)[0..32]`
     - `encKey = ChaCha20(subkeys[32..64], ReadLE32(tag[0..4]), tag[4..16], allZeros)[32..64]`
     - `ciphertext = ChaCha20(encKey, 0, tag[16..28], pt)`
     `ccpSivCipher` is deliberately totalized over arbitrary `List Byte` inputs (beyond the
     specification's `A_MAX = P_MAX = 2 ^ 38` byte limits).
   * `appendTag` / `splitTag` formalize the concatenated `ciphertext || tag` wire layout (line 119).

3. **Correctness and key/context commitment (canonical `NonceCipher` `CMT-1` / `CMT-4`, modeled on
   [BellareHoang2022]; spec lines 42, 196, 226–236):**
   * `correct_ccpSivCipher` and `decrypt_ccpSivCipher_eq_some_iff_encrypt` establish exact
     decryption correctness and decrypt-iff-encrypt equivalence for any `ChaChaBlockFn` and
     `Poly1305Fn`.
   * `ccpSivCipher_cmt2_extract`, `ccpSivCipher_cmt1_extract`, and
     `succProbability_cmt1Experiment_ccpSivCipher_le` prove that every `CMT-2` / canonical
     `NonceCipher.IsCMT1Collision` break against `ccpSivCipher` explicitly extracts a collision in
     either the subkey map `ccpSivSubkeyCommit` (`subkeys[32..64]`) or the tag map
     `ccpSivTagCommit` (`tag[0..32]`).
   * `ccpSivCipher_cmt4_extract` shows unconditionally (with zero length hypotheses) that any
     canonical `NonceCipher.IsCMT4Collision` break yields a collision in `ccpSivSubkeyCommit`,
     `ccpSivTagCommit`, or keyed `poly` on distinct `ChaCha20Poly1305.macInput` framed inputs;
     conversely, `exists_cmt4Collision_of_weakPoly1305` exhibits an explicit `CMT-4` collision when
     Poly1305 is constant on a weak key (instantiated concretely on canonical
     `Poly1305.poly1305Mac` at `clampR (keyR k) = 0`; spec line 236), formalizing why plain
     `ChaCha20-Poly1305-SIV` is not context-committing (lines 42, 226).
   * `hteCcpSivCipher_cmt4_extract` and `succProbability_cmt4Experiment_hteCcpSivCipher_le` prove
     that the Hash-then-Encrypt wrapper `hteCcpSivCipher` ([C2SPChaCha20Poly1305SIV] line 196;
     modeled on [BellareHoang2022]) achieves canonical `NonceCipher.cmt4Experiment` security from
     collision resistance of `hCtx`, `ccpSivSubkeyCommit`, and `ccpSivTagCommit` without relying on
     Poly1305 collision resistance.

4. **Intermediate key-split fixed-length SIV MRAE steps (after [RogawayShrimpton2006]):**
   * `ccpSivSplitCipher` instantiates Layer-A `sivCipher` on fixed-length `FixedBytes aLen` /
     `FixedBytes mLen` inputs with `ccpSivS2VFixed` under key `k₁` and `ccpSivEncFixed` using an
     independent static `tagKey` `k₂` directly (omitting per-nonce `ccpSivTagKey` derivation).
     `mraeCPAAdvantage_ccpSivSplitCipher_le` and `mraeIntCtxtAdvantage_ccpSivSplitCipher_le` are
     intermediate rule-2 steps for this modified key-split model with exact 256-bit forgery floor
     `(2 ^ 256)⁻¹`; a direct single-key multi-nonce MRAE reduction for `ccpSivCipher` remains open.

5. **End-to-end executable RFC 8439 test vectors (lines 298–401):**
   * Section 6 instantiates `ccpSivCipher` directly with canonical `ChaCha20.chacha20Block` and
     `Poly1305.poly1305Mac` and verifies Official C2SP Test Vectors 1 (`0B` AD, `0B` PT), 5 (`12B`
     AD, `114B` PT, exercising non-16-aligned padding and multi-block stream counters `ctr = 0` and
     `ctr = 1`), and 6 (`32B` AD, `32B` PT, plus wire format), as well as tampered-parameter
     rejection across all five parameters (single-bit flips on key, nonce, ciphertext, and tag, and
     empty-AD substitution on associated data).

## Main definitions

* `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.tagLen`: 32-byte tag length constant.
* `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.readLE32`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.writeLE32`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.splitNonce16`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.joinNonce16`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.lo32`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.hi32`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.tagEncKeyInput`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.tagEncNonce`: byte-level framing and
  slicing operations.
* `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.chacha20Encrypt`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.chacha20EncryptFixed`: ChaCha20 XOR stream
  encryption over an abstract 64-byte block function.
* `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.ccpSivSubkeys`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.ccpSivS2V`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.ccpSivStreamEnc`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.ccpSivCipher`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.appendTag`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.splitTag`: exact `ChaCha20-Poly1305-SIV`
  AEAD scheme and wire-format tag concatenation.
* `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.ccpSivSubkeyCommit`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.ccpSivTagCommit`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.hteCcpSivCipher`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.ccpSivSplitCipher`: committing maps,
  Hash-then-Encrypt wrapper, and intermediate key-split fixed-length SIV instantiation.

## Main results

* `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.splitNonce16_bijective`: strict 16-byte
  nonce/tag splitting bijectivity.
* `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.correct_ccpSivCipher`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.decrypt_ccpSivCipher_eq_some_iff_encrypt`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.splitTag_appendTag`: exact correctness and
  wire-format round-trip.
* `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.ccpSivCipher_cmt2_extract`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.ccpSivCipher_cmt1_extract`,
  `succProbability_cmt1Experiment_ccpSivCipher_le`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.ccpSivCipher_cmt4_extract`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.exists_cmt4Collision_of_weakPoly1305`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.hteCcpSivCipher_cmt4_extract`,
  `succProbability_cmt4Experiment_hteCcpSivCipher_le`:
  key commitment, unconditional `CMT-4` trichotomy, weak-key non-`CMT-4` witness, and `HtE`
  context-commitment lifting.
* `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.mraeCPAAdvantage_ccpSivSplitCipher_le`,
  `Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV.mraeIntCtxtAdvantage_ccpSivSplitCipher_le`:
  intermediate key-split fixed-length SIV MRAE-CPA and single-forgery INT-CTXT steps with exact
  256-bit forgery floor `(2 ^ 256)⁻¹`.

## References

* [S. Lucas, *ChaCha20-Poly1305-SIV*, C2SP v0.0.1][C2SPChaCha20Poly1305SIV], Sections "Conventions
  and Definitions" (lines 65–90), "The ChaCha20-Poly1305-SIV Algorithm" (lines 91–178), "Security
  Considerations" (lines 180–239), and "Test Vectors" (lines 298–401).
* [P. Rogaway and T. Shrimpton, *A Provable-Security Treatment of the Key-Wrap Problem*,
  EUROCRYPT 2006][RogawayShrimpton2006], full version (ePrint 2006/221, Aug. 2007), Sections 3–4
  and 7 (Definition 1, Definition 5).
* [M. Bellare and V. T. Hoang, *Efficient Schemes for Committing Authenticated Encryption*,
  EUROCRYPT 2022][BellareHoang2022], full version (July 23, 2024, ePrint 2022/268), Section 3
  (Figure 4 p. 11, Figure 6 & Theorem 3.1 p. 13).
-/

public section

namespace Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV

open Cslib.Crypto Cslib.Crypto.Protocols.AEAD.SIV Cslib.Probability
open scoped NNReal

/-! ### Section 1: Specification byte-string types -/

/-- `T_LEN`: authentication tag length in bytes (32 bytes = 256 bits; [C2SPChaCha20Poly1305SIV]
line 88). -/
@[expose] def tagLen : ℕ := 32

/-- 32-byte (256-bit) encryption or subkey. -/
abbrev Key := FixedBytes 32

/-- 16-byte (128-bit) ChaCha20-Poly1305-SIV nonce. -/
abbrev Nonce := FixedBytes 16

/-- 32-byte (256-bit) ChaCha20-Poly1305-SIV authentication tag. -/
abbrev Tag := FixedBytes 32

/-- 16-byte (128-bit) Poly1305 tag. -/
abbrev Poly1305Tag := FixedBytes 16

/-- 64-byte (512-bit) ChaCha20 block output. -/
abbrev ChaChaBlock := FixedBytes 64

/-- 12-byte (96-bit) RFC 8439 ChaCha20 nonce. -/
abbrev ChaChaNonce := FixedBytes 12

/-- Unsigned 32-bit ChaCha20 block counter (`uint32`). -/
abbrev Counter32 := Fin (2 ^ 32)

/-- Abstract RFC 8439 ChaCha20 single-block function `(key, counter, nonce12) ↦ 64-byte block`
(equivalently `ChaCha20(key, counter, nonce12, ByteArray(64))`). -/
abbrev ChaChaBlockFn := Key → Counter32 → ChaChaNonce → ChaChaBlock

/-- Abstract raw RFC 8439 Poly1305 MAC `(key32, framedMsg) ↦ 16-byte tag`. -/
abbrev Poly1305Fn := Key → List Byte → Poly1305Tag

/-! ### Section 2: `ReadLE32`, exact block/nonce/tag slicing, and ChaCha20 XOR stream -/

/-- `ReadLE32(a)`: little-endian conversion of 4 bytes into an unsigned 32-bit counter
([C2SPChaCha20Poly1305SIV] line 76). -/
@[expose] def readLE32 (b : FixedBytes 4) : Counter32 :=
  ⟨(b 0).val + (b 1).val * 2 ^ 8 + (b 2).val * 2 ^ 16 + (b 3).val * 2 ^ 24,
    by
      have h0 := (b 0).isLt
      have h1 := (b 1).isLt
      have h2 := (b 2).isLt
      have h3 := (b 3).isLt
      omega⟩

/-- `readLE32` agrees with `fixedBytesToNatLE` on 4-byte inputs. -/
theorem readLE32_val (b : FixedBytes 4) : (readLE32 b).val = fixedBytesToNatLE b := by
  simp only [readLE32, fixedBytesToNatLE, Fin.sum_univ_four]
  change (b 0).val + (b 1).val * 2 ^ 8 + (b 2).val * 2 ^ 16 + (b 3).val * 2 ^ 24 =
    (b 0).val * 2 ^ (8 * 0) + (b 1).val * 2 ^ (8 * 1) +
      (b 2).val * 2 ^ (8 * 2) + (b 3).val * 2 ^ (8 * 3)
  omega

/-- Encode an unsigned 32-bit counter into 4 little-endian bytes. -/
@[expose] def writeLE32 (c : Counter32) : FixedBytes 4 :=
  natToFixedBytesLE 4 c.val

/-- `readLE32` left-inverts `writeLE32`. -/
@[simp, scoped grind =]
theorem readLE32_writeLE32 (c : Counter32) : readLE32 (writeLE32 c) = c := by
  apply Fin.ext
  rw [readLE32_val, writeLE32, fixedBytesToNatLE_natToFixedBytesLE c.isLt]

/-- `writeLE32` left-inverts `readLE32`. -/
@[simp, scoped grind =]
theorem writeLE32_readLE32 (b : FixedBytes 4) : writeLE32 (readLE32 b) = b := by
  rw [writeLE32, readLE32_val, natToFixedBytesLE_fixedBytesToNatLE]

/-- Split a 16-byte value `x` into `(ReadLE32(x[0..4]), x[4..16])`, as used for `nonce`,
`poly1305Tag`, and `tag[0..16]` in [C2SPChaCha20Poly1305SIV] lines 125–131. -/
@[expose] def splitNonce16 (x : FixedBytes 16) : Counter32 × ChaChaNonce :=
  (readLE32 fun i : Fin 4 => x ⟨i.val, by omega⟩,
   fun i : Fin 12 => x ⟨4 + i.val, by omega⟩)

/-- Reassemble a 16-byte value from its 32-bit little-endian counter and 12-byte ChaCha20 nonce. -/
@[expose] def joinNonce16 (ctr : Counter32) (n12 : ChaChaNonce) : FixedBytes 16 :=
  fun i => if h : i.val < 4 then writeLE32 ctr ⟨i.val, h⟩ else n12 ⟨i.val - 4, by omega⟩

/-- `joinNonce16` left-inverts `splitNonce16`. -/
@[simp, scoped grind =]
theorem joinNonce16_splitNonce16 (x : FixedBytes 16) :
    joinNonce16 (splitNonce16 x).1 (splitNonce16 x).2 = x := by
  funext i
  dsimp only [joinNonce16, splitNonce16]
  split_ifs with h
  · rw [writeLE32_readLE32]
  · congr 1
    apply Fin.ext
    dsimp only
    omega

/-- `splitNonce16` left-inverts `joinNonce16`. -/
@[simp, scoped grind =]
theorem splitNonce16_joinNonce16 (ctr : Counter32) (n12 : ChaChaNonce) :
    splitNonce16 (joinNonce16 ctr n12) = (ctr, n12) := by
  refine Prod.ext ?_ ?_
  · have h4 : (fun i : Fin 4 => joinNonce16 ctr n12 ⟨i.val, by omega⟩) = writeLE32 ctr := by
      funext i
      simp [joinNonce16, i.isLt]
    dsimp only [splitNonce16]
    rw [h4, readLE32_writeLE32]
  · funext i
    dsimp only [splitNonce16, joinNonce16]
    have hge : ¬ (4 + i.val < 4) := by omega
    simp only [hge, ↓reduceDIte]
    congr 1
    apply Fin.ext
    dsimp only
    omega

/-- `splitNonce16` is a bijection between `FixedBytes 16` and `Counter32 × ChaChaNonce`. -/
theorem splitNonce16_bijective : Function.Bijective splitNonce16 :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun p => joinNonce16 p.1 p.2, joinNonce16_splitNonce16,
      fun ⟨c, n⟩ => splitNonce16_joinNonce16 c n⟩

/-- Lower 32-byte half `b[0..32]` of a 64-byte ChaCha20 block (Poly1305 key / SIV tag). -/
@[expose] def lo32 (b : ChaChaBlock) : Key :=
  fun i => b ⟨i.val, by omega⟩

/-- Upper 32-byte half `b[32..64]` of a 64-byte ChaCha20 block (tag key / encryption key). -/
@[expose] def hi32 (b : ChaChaBlock) : Key :=
  fun i => b ⟨32 + i.val, by omega⟩

/-- First 16 bytes `tag[0..16]` of a 32-byte SIV tag, fed to ChaCha20 to derive `encKey`
([C2SPChaCha20Poly1305SIV] line 131). -/
@[expose] def tagEncKeyInput (t : Tag) : FixedBytes 16 :=
  fun i => t ⟨i.val, by omega⟩

/-- Bytes `tag[16..28]` of a 32-byte SIV tag, used as the 12-byte ChaCha20 encryption nonce
([C2SPChaCha20Poly1305SIV] line 132). -/
@[expose] def tagEncNonce (t : Tag) : ChaChaNonce :=
  fun i => t ⟨16 + i.val, by omega⟩

/-- Single keystream byte at byte offset `idx` produced by RFC 8439 ChaCha20 starting from block
counter `initCtr` and 12-byte nonce `nonce12`. -/
@[expose] def chacha20KeystreamByte (block : ChaChaBlockFn) (key : Key)
    (initCtr : Counter32) (nonce12 : ChaChaNonce) (idx : ℕ) : Byte :=
  let blk := block key ⟨(initCtr.val + idx / 64) % 2 ^ 32, Nat.mod_lt _ (by decide)⟩ nonce12
  blk ⟨idx % 64, Nat.mod_lt _ (by decide)⟩

/-- RFC 8439 ChaCha20 stream encryption (`ChaCha20(key, counter, nonce12, plaintext)`): XORs each
byte of `msg` with the corresponding keystream byte from `block`. -/
@[expose] def chacha20Encrypt (block : ChaChaBlockFn) (key : Key)
    (initCtr : Counter32) (nonce12 : ChaChaNonce) (msg : List Byte) : List Byte :=
  msg.mapIdx fun i b => xorByte b (chacha20KeystreamByte block key initCtr nonce12 i)

/-- ChaCha20 encryption preserves message byte length. -/
@[simp, scoped grind =]
theorem length_chacha20Encrypt (block : ChaChaBlockFn) (key : Key)
    (initCtr : Counter32) (nonce12 : ChaChaNonce) (msg : List Byte) :
    (chacha20Encrypt block key initCtr nonce12 msg).length = msg.length :=
  List.length_mapIdx

/-- ChaCha20 stream encryption is an involution on arbitrary byte lists. -/
@[simp, scoped grind =]
theorem chacha20Encrypt_involutive (block : ChaChaBlockFn) (key : Key)
    (initCtr : Counter32) (nonce12 : ChaChaNonce) (msg : List Byte) :
    chacha20Encrypt block key initCtr nonce12
      (chacha20Encrypt block key initCtr nonce12 msg) = msg := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [chacha20Encrypt, List.getElem_mapIdx, xorByte_cancel_right]

/-- Fixed-length ChaCha20 XOR stream encryption on `FixedBytes mLen`. -/
@[expose] def chacha20EncryptFixed (block : ChaChaBlockFn) (key : Key)
    (initCtr : Counter32) (nonce12 : ChaChaNonce) {mLen : ℕ}
    (msg : FixedBytes mLen) : FixedBytes mLen :=
  fun i => xorByte (msg i) (chacha20KeystreamByte block key initCtr nonce12 i.val)

/-- Fixed-length ChaCha20 stream encryption is an involution. -/
@[simp, scoped grind =]
theorem chacha20EncryptFixed_involutive (block : ChaChaBlockFn) (key : Key)
    (initCtr : Counter32) (nonce12 : ChaChaNonce) {mLen : ℕ} (msg : FixedBytes mLen) :
    chacha20EncryptFixed block key initCtr nonce12
      (chacha20EncryptFixed block key initCtr nonce12 msg) = msg := by
  funext i
  exact xorByte_cancel_right (msg i) _

/-! ### Section 3: Exact `ChaCha20-Poly1305-SIV` construction and wire format -/

section Scheme

variable (block : ChaChaBlockFn) (poly : Poly1305Fn)

/-- Step 1 (subkey derivation, [C2SPChaCha20Poly1305SIV] line 125):
`subkeys = ChaCha20(key, ReadLE32(nonce[0..4]), nonce[4..16], ByteArray(64))`. -/
@[expose] def ccpSivSubkeys (key : Key) (nonce : Nonce) : ChaChaBlock :=
  let (ctr, n12) := splitNonce16 nonce
  block key ctr n12

/-- Poly1305 subkey `subkeys[0..32]` ([C2SPChaCha20Poly1305SIV] line 127). -/
@[expose] def ccpSivPolyKey (key : Key) (nonce : Nonce) : Key :=
  lo32 (ccpSivSubkeys block key nonce)

/-- Tag/encryption subkey `subkeys[32..64]` ([C2SPChaCha20Poly1305SIV] lines 129, 131). -/
@[expose] def ccpSivTagKey (key : Key) (nonce : Nonce) : Key :=
  hi32 (ccpSivSubkeys block key nonce)

/-- Step 2a (Poly1305 authentication tag, [C2SPChaCha20Poly1305SIV] line 127):
`poly1305Tag = Poly1305(subkeys[0..32], ChaCha20Poly1305.macInput ad pt)`. -/
@[expose] def ccpSivPoly1305Tag (key : Key)
    (inp : SIVInput Nonce (List Byte) (List Byte)) : Poly1305Tag :=
  poly (ccpSivPolyKey block key inp.nonce) (ChaCha20Poly1305.macInput inp.ad inp.msg)

/-- Step 2b (tag derivation from `tagKey` and `poly1305Tag`, [C2SPChaCha20Poly1305SIV] line 129):
`tag = ChaCha20(tagKey, ReadLE32(poly1305Tag[0..4]), poly1305Tag[4..16], ByteArray(64))[0..32]`. -/
@[expose] def ccpSivTagFromSubkey (tagKey : Key) (pTag : Poly1305Tag) : Tag :=
  let (ctr, n12) := splitNonce16 pTag
  lo32 (block tagKey ctr n12)

/-- Complete `ChaCha20-Poly1305-SIV` synthetic-IV (`s2v`) tag computation. -/
@[expose] def ccpSivS2V (key : Key) (inp : SIVInput Nonce (List Byte) (List Byte)) : Tag :=
  ccpSivTagFromSubkey block (ccpSivTagKey block key inp.nonce)
    (ccpSivPoly1305Tag block poly key inp)

/-- Step 3a (encryption key derivation from `tagKey` and `tag`, [C2SPChaCha20Poly1305SIV] line 131):
`encKey = ChaCha20(tagKey, ReadLE32(tag[0..4]), tag[4..16], ByteArray(64))[32..64]`. -/
@[expose] def ccpSivEncKeyFromSubkey (tagKey : Key) (tag : Tag) : Key :=
  let (ctr, n12) := splitNonce16 (tagEncKeyInput tag)
  hi32 (block tagKey ctr n12)

/-- Step 3b (stream encryption/decryption, [C2SPChaCha20Poly1305SIV] lines 131–132, 165–166):
derives `encKey` from `(subkeys[32..64], tag[0..16])` and runs
`ChaCha20(encKey, 0, tag[16..28], payload)`. -/
@[expose] def ccpSivStreamEnc (key : Key) (nonce : Nonce) (tag : Tag)
    (payload : List Byte) : List Byte :=
  chacha20Encrypt block
    (ccpSivEncKeyFromSubkey block (ccpSivTagKey block key nonce) tag)
    ⟨0, by decide⟩ (tagEncNonce tag) payload

/-- **Exact `ChaCha20-Poly1305-SIV` AEAD cipher** ([C2SPChaCha20Poly1305SIV] lines 101–178),
expressed directly as a Layer-A `singleKeySIVCipher` returning `(tag, ciphertext)`.

Following standard Lean totalization conventions, `ccpSivCipher` accepts arbitrary `List Byte`
inputs (beyond the specification's `A_MAX = P_MAX = 2 ^ 38` byte limits). -/
@[expose] def ccpSivCipher :
    NonceCipher Key (List Byte) (List Byte) (Tag × List Byte) Nonce :=
  singleKeySIVCipher (ccpSivS2V block poly) (ccpSivStreamEnc block) (ccpSivStreamEnc block)

/-- **Correctness of `ChaCha20-Poly1305-SIV`**: decryption recovers every plaintext encrypted under
the same `(key, nonce, ad)`. -/
theorem correct_ccpSivCipher : (ccpSivCipher block poly).Correct :=
  correct_singleKeySIVCipher (ccpSivS2V block poly) (ccpSivStreamEnc block)
    (ccpSivStreamEnc block) fun _ _ _ m => chacha20Encrypt_involutive block _ _ _ m

/-- **Exact decrypt-iff-encrypt characterization for `ChaCha20-Poly1305-SIV`**: decryption accepts
`(tag, ct)` with `some m` iff encryption of `m` produces `(tag, ct)`. -/
theorem decrypt_ccpSivCipher_eq_some_iff_encrypt (k : Key) (c : Tag × List Byte)
    (d : List Byte) (n : Nonce) (m : List Byte) :
    (ccpSivCipher block poly).decrypt k c d n = some m ↔
      (ccpSivCipher block poly).encrypt k m d n = c :=
  decrypt_singleKeySIVCipher_eq_some_iff_encrypt (ccpSivS2V block poly) (ccpSivStreamEnc block)
    (ccpSivStreamEnc block)
    (fun _ _ _ m => chacha20Encrypt_involutive block _ _ _ m)
    (fun _ _ _ c' => chacha20Encrypt_involutive block _ _ _ c')
    k c d n m

/-- Ciphertext body length equals plaintext length ([C2SPChaCha20Poly1305SIV] line 116). -/
@[simp, scoped grind =]
theorem length_ccpSivCipher_encrypt (k : Key) (m d : List Byte) (n : Nonce) :
    ((ccpSivCipher block poly).encrypt k m d n).2.length = m.length :=
  length_chacha20Encrypt block _ _ _ m

end Scheme

/-- Concatenate `(tag, ciphertext)` into the wire format `ciphertext || tag`
([C2SPChaCha20Poly1305SIV] line 119). -/
@[expose] def appendTag (c : Tag × List Byte) : List Byte :=
  c.2 ++ c.1.toList

/-- Parse a `ciphertext || tag` byte string into `(tag, ciphertext)`, returning `none` if shorter
than `tagLen` (32 bytes). -/
@[expose] def splitTag (ct : List Byte) : Option (Tag × List Byte) :=
  if tagLen ≤ ct.length then
    let bodyLen := ct.length - tagLen
    let body := ct.take bodyLen
    let tagBytes := ct.drop bodyLen
    some (fun i : Fin 32 => tagBytes.getD i.val 0, body)
  else
    none

/-- `splitTag` left-inverts `appendTag`. -/
@[simp, scoped grind =]
theorem splitTag_appendTag (c : Tag × List Byte) : splitTag (appendTag c) = some c := by
  rcases c with ⟨t, body⟩
  have hlen : tagLen ≤ (body ++ t.toList).length := by
    simp [tagLen, FixedBytes.length_toList]
  have hsub : (body ++ t.toList).length - tagLen = body.length := by
    simp [tagLen, FixedBytes.length_toList]
  simp only [splitTag, appendTag, hlen, ↓reduceIte, hsub, List.take_left, List.drop_left,
    Option.some.injEq, Prod.mk.injEq, and_true]
  funext i
  simp only [FixedBytes.toList, List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt,
    ↓reduceDIte, Option.getD_some]

/-- Whenever `splitTag ct = some c`, re-appending recovers `ct`. -/
theorem appendTag_splitTag {ct : List Byte} {c : Tag × List Byte}
    (h : splitTag ct = some c) : appendTag c = ct := by
  unfold splitTag at h
  split_ifs at h with hlen
  · simp only [Option.some.injEq] at h
    subst h
    have hdropLen : (ct.drop (ct.length - tagLen)).length = 32 := by
      simp only [List.length_drop, tagLen] at hlen ⊢
      omega
    have htag : FixedBytes.toList (fun i : Fin 32 => (ct.drop (ct.length - tagLen)).getD i.val 0) =
        ct.drop (ct.length - tagLen) := by
      refine List.ext_getElem (by simp [hdropLen]) fun i hi₁ hi₂ => ?_
      simp only [FixedBytes.toList, List.getElem_ofFn, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi₂, Option.getD_some]
    simp only [appendTag, htag, List.take_append_drop]

/-! ### Section 4: Key commitment (`CMT-1` / `CMT-2`), weak-key non-`CMT-4`, and `HtE` `CMT-4` -/

section Commitment

variable (block : ChaChaBlockFn) (poly : Poly1305Fn)

/-- First commitment stage of `ChaCha20-Poly1305-SIV`: `(key, nonce) ↦ subkeys[32..64]`
([C2SPChaCha20Poly1305SIV] line 226: "The subkey is a commitment of the key and nonce"). -/
@[expose] def ccpSivSubkeyCommit : Key × Nonce → Key :=
  fun p => ccpSivTagKey block p.1 p.2

/-- Second commitment stage of `ChaCha20-Poly1305-SIV`: `(tagKey, poly1305Tag) ↦ tag`
([C2SPChaCha20Poly1305SIV] line 226: "the tag is a commitment of the subkey and Poly1305 tag"). -/
@[expose] def ccpSivTagCommit : Key × Poly1305Tag → Tag :=
  fun p => ccpSivTagFromSubkey block p.1 p.2

/-- **Explicit `CMT-2` collision extraction for `ChaCha20-Poly1305-SIV`**: every `(key, nonce)`
commitment collision explicitly yields a collision in either `ccpSivSubkeyCommit` or
`ccpSivTagCommit`. -/
theorem ccpSivCipher_cmt2_extract {validKey : Key → Bool} {validNonce : Nonce → Bool}
    {col : NonceCipher.CMTCollision Key (List Byte) Nonce (Tag × List Byte)}
    (h : IsCMT2Collision (ccpSivCipher block poly) validKey validNonce col) :
    IsCollision (ccpSivSubkeyCommit block)
        (col.lhs.key, col.lhs.nonce) (col.rhs.key, col.rhs.nonce) ∨
      IsCollision (ccpSivTagCommit block)
        (ccpSivTagKey block col.lhs.key col.lhs.nonce,
          ccpSivPoly1305Tag block poly col.lhs.key
            ⟨col.lhs.nonce, col.lhs.ad,
              ccpSivStreamEnc block col.lhs.key col.lhs.nonce col.ct.1 col.ct.2⟩)
        (ccpSivTagKey block col.rhs.key col.rhs.nonce,
          ccpSivPoly1305Tag block poly col.rhs.key
            ⟨col.rhs.nonce, col.rhs.ad,
              ccpSivStreamEnc block col.rhs.key col.rhs.nonce col.ct.1 col.ct.2⟩) :=
  singleKeySIVCipher_twoStage_cmt2_extract (ccpSivSubkeyCommit block)
    (ccpSivPoly1305Tag block poly) (ccpSivTagCommit block)
    (ccpSivStreamEnc block) (ccpSivStreamEnc block) h

/-- **Explicit `CMT-1` key-commitment collision extraction for `ChaCha20-Poly1305-SIV`**: every
canonical `NonceCipher.IsCMT1Collision` explicitly yields a collision in either
`ccpSivSubkeyCommit` or `ccpSivTagCommit`. -/
theorem ccpSivCipher_cmt1_extract {validKey : Key → Bool} {validNonce : Nonce → Bool}
    {col : NonceCipher.CMTCollision Key (List Byte) Nonce (Tag × List Byte)}
    (h : (ccpSivCipher block poly).IsCMT1Collision validKey validNonce col) :
    IsCollision (ccpSivSubkeyCommit block)
        (col.lhs.key, col.lhs.nonce) (col.rhs.key, col.rhs.nonce) ∨
      IsCollision (ccpSivTagCommit block)
        (ccpSivTagKey block col.lhs.key col.lhs.nonce,
          ccpSivPoly1305Tag block poly col.lhs.key
            ⟨col.lhs.nonce, col.lhs.ad,
              ccpSivStreamEnc block col.lhs.key col.lhs.nonce col.ct.1 col.ct.2⟩)
        (ccpSivTagKey block col.rhs.key col.rhs.nonce,
          ccpSivPoly1305Tag block poly col.rhs.key
            ⟨col.rhs.nonce, col.rhs.ad,
              ccpSivStreamEnc block col.rhs.key col.rhs.nonce col.ct.1 col.ct.2⟩) :=
  ccpSivCipher_cmt2_extract block poly (isCMT2Collision_of_isCMT1Collision h)

/-- **Probabilistic `CMT-1` security bound for `ChaCha20-Poly1305-SIV`** ([C2SPChaCha20Poly1305SIV]
line 226; [BellareHoang2022], full version Section 3, Figure 4, p. 11): any adversary's canonical
`NonceCipher.cmt1Experiment` success probability is bounded in `ℝ≥0` by the sum of its extracted
collision probabilities in `ccpSivSubkeyCommit` and `ccpSivTagCommit`. -/
theorem succProbability_cmt1Experiment_ccpSivCipher_le
    (validKey : Key → Bool) (validNonce : Nonce → Bool)
    (A : ProbComp (NonceCipher.CMTCollision Key (List Byte) Nonce (Tag × List Byte))) :
    Game.succProbability
        (ProbComp.eval ((ccpSivCipher block poly).cmt1Experiment validKey validNonce A)) ≤
      Game.succProbability
        (ProbComp.eval ((fun col => decide (IsCollision (ccpSivSubkeyCommit block)
          (col.lhs.key, col.lhs.nonce) (col.rhs.key, col.rhs.nonce))) <$> A)) +
      Game.succProbability
        (ProbComp.eval ((fun col => decide (IsCollision (ccpSivTagCommit block)
          (ccpSivTagKey block col.lhs.key col.lhs.nonce,
            ccpSivPoly1305Tag block poly col.lhs.key
              ⟨col.lhs.nonce, col.lhs.ad,
                ccpSivStreamEnc block col.lhs.key col.lhs.nonce col.ct.1 col.ct.2⟩)
          (ccpSivTagKey block col.rhs.key col.rhs.nonce,
            ccpSivPoly1305Tag block poly col.rhs.key
              ⟨col.rhs.nonce, col.rhs.ad,
                ccpSivStreamEnc block col.rhs.key col.rhs.nonce col.ct.1 col.ct.2⟩))) <$> A)) :=
  succProbability_cmt1Experiment_le_twoStage_collision (ccpSivSubkeyCommit block)
    (ccpSivPoly1305Tag block poly) (ccpSivTagCommit block)
    (ccpSivStreamEnc block) (ccpSivStreamEnc block) validKey validNonce A

/-- **Unconditional `CMT-4` trichotomy for `ChaCha20-Poly1305-SIV`**: with zero length hypotheses,
every canonical `NonceCipher.IsCMT4Collision` explicitly yields either a collision in
`ccpSivSubkeyCommit`, a collision in `ccpSivTagCommit`, or a keyed `poly` collision on two
strictly distinct RFC 8439 framed inputs (`ChaCha20Poly1305.macInput`). -/
theorem ccpSivCipher_cmt4_extract {validKey : Key → Bool} {validNonce : Nonce → Bool}
    {col : NonceCipher.CMTCollision Key (List Byte) Nonce (Tag × List Byte)}
    (h : (ccpSivCipher block poly).IsCMT4Collision validKey validNonce col) :
    IsCollision (ccpSivSubkeyCommit block)
        (col.lhs.key, col.lhs.nonce) (col.rhs.key, col.rhs.nonce) ∨
      IsCollision (ccpSivTagCommit block)
        (ccpSivTagKey block col.lhs.key col.lhs.nonce,
          ccpSivPoly1305Tag block poly col.lhs.key
            ⟨col.lhs.nonce, col.lhs.ad,
              ccpSivStreamEnc block col.lhs.key col.lhs.nonce col.ct.1 col.ct.2⟩)
        (ccpSivTagKey block col.rhs.key col.rhs.nonce,
          ccpSivPoly1305Tag block poly col.rhs.key
            ⟨col.rhs.nonce, col.rhs.ad,
              ccpSivStreamEnc block col.rhs.key col.rhs.nonce col.ct.1 col.ct.2⟩) ∨
      IsCollision (poly (ccpSivPolyKey block col.lhs.key col.lhs.nonce))
        (ChaCha20Poly1305.macInput col.lhs.ad
          (ccpSivStreamEnc block col.lhs.key col.lhs.nonce col.ct.1 col.ct.2))
        (ChaCha20Poly1305.macInput col.rhs.ad
          (ccpSivStreamEnc block col.rhs.key col.rhs.nonce col.ct.1 col.ct.2)) := by
  by_cases hkn : (col.lhs.key, col.lhs.nonce) ≠ (col.rhs.key, col.rhs.nonce)
  · rw [NonceCipher.isCMT4Collision_iff_ne_claim] at h
    rcases h with ⟨hk₁, hk₂, hn₁, hn₂, _, hd₁, hd₂⟩
    rcases ccpSivCipher_cmt2_extract block poly ⟨hk₁, hk₂, hn₁, hn₂, hkn, hd₁, hd₂⟩ with hsub | htag
    · exact Or.inl hsub
    · exact Or.inr (Or.inl htag)
  · push Not at hkn
    rcases Prod.mk.inj hkn with ⟨hk, hn⟩
    rcases h with ⟨_, _, _, _, m₁, m₂, hm₁, hm₂, hne⟩
    simp only [ccpSivCipher, decrypt_singleKeySIVCipher_eq_some_iff] at hm₁ hm₂
    rcases hm₁ with ⟨rfl, ht₁⟩
    rcases hm₂ with ⟨rfl, ht₂⟩
    by_cases hptag :
        ccpSivPoly1305Tag block poly col.lhs.key
            ⟨col.lhs.nonce, col.lhs.ad,
              ccpSivStreamEnc block col.lhs.key col.lhs.nonce col.ct.1 col.ct.2⟩ =
          ccpSivPoly1305Tag block poly col.rhs.key
            ⟨col.rhs.nonce, col.rhs.ad,
              ccpSivStreamEnc block col.rhs.key col.rhs.nonce col.ct.1 col.ct.2⟩
    · right
      right
      refine ⟨fun hframe => hne ?_, ?_⟩
      · have hlen :
            (ccpSivStreamEnc block col.lhs.key col.lhs.nonce col.ct.1 col.ct.2).length =
            (ccpSivStreamEnc block col.rhs.key col.rhs.nonce col.ct.1 col.ct.2).length := by
          simp [ccpSivStreamEnc]
        obtain ⟨hadEq, _⟩ := ChaCha20Poly1305.macInput_injective_of_ciphertext_length_eq hlen hframe
        simp only [hk, hn, hadEq]
      · simpa only [ccpSivPoly1305Tag, hk, hn] using hptag
    · right
      left
      refine ⟨fun heq => hptag (Prod.mk.inj heq).2, ht₁.trans ht₂.symm⟩

/-- **Non-`CMT-4` witness for weak Poly1305 keys** ([C2SPChaCha20Poly1305SIV] lines 42, 226, 236):
whenever `poly` is constant on the derived Poly1305 subkey `ccpSivPolyKey block k n` (e.g., an
RFC 8439 weak key with `r = 0`), `ccpSivCipher` admits an explicit canonical
`NonceCipher.IsCMT4Collision` with identical `(key, nonce, plaintext)` and distinct associated data
`[] ≠ [0]`, without any collision in ChaCha20. -/
theorem exists_cmt4Collision_of_weakPoly1305 (k : Key) (n : Nonce)
    (hweak : ∀ x y, poly (ccpSivPolyKey block k n) x = poly (ccpSivPolyKey block k n) y) :
    (ccpSivCipher block poly).IsCMT4Collision (fun _ => true) (fun _ => true)
      ⟨(ccpSivCipher block poly).encrypt k [] [] n, ⟨k, [], n⟩, ⟨k, [0], n⟩⟩ := by
  have hct : (ccpSivCipher block poly).encrypt k [] [] n =
      (ccpSivCipher block poly).encrypt k [] [0] n := by
    simp only [ccpSivCipher, singleKeySIVCipher, ccpSivS2V, ccpSivPoly1305Tag,
      hweak (ChaCha20Poly1305.macInput [] []) (ChaCha20Poly1305.macInput [0] [])]
  exact NonceCipher.IsCMT4Collision.of_encrypt_eq (correct_ccpSivCipher block poly)
    rfl rfl rfl rfl (fun h => by simp at h) hct

/-- Empty-AD specialization of `ChaCha20-Poly1305-SIV`, for use inside Hash-then-Encrypt
(`HtE`, [C2SPChaCha20Poly1305SIV] line 196). -/
@[expose] def ccpSivEmptyADCipher :
    NonceCipher Key (List Byte) Unit (Tag × List Byte) Nonce :=
  singleKeySIVCipher
    (fun k inp => ccpSivS2V block poly k ⟨inp.nonce, [], inp.msg⟩)
    (ccpSivStreamEnc block) (ccpSivStreamEnc block)

/-- Bellare–Hoang Hash-then-Encrypt (`HtE`) context-committing wrapper over `ChaCha20-Poly1305-SIV`
([C2SPChaCha20Poly1305SIV] line 196; [BellareHoang2022], full version Section 3, Figure 6, p. 13):
hashes `(key, nonce, ad)` via `hCtx` to a fresh 32-byte key and encrypts with empty AD. -/
@[expose] def hteCcpSivCipher {K D : Type} (hCtx : K → Nonce → D → Key) :
    NonceCipher K (List Byte) D (Tag × List Byte) Nonce :=
  hteCipher (ccpSivEmptyADCipher block poly) hCtx

/-- `hteCcpSivCipher` satisfies decryption correctness. -/
theorem correct_hteCcpSivCipher {K D : Type} (hCtx : K → Nonce → D → Key) :
    (hteCcpSivCipher block poly hCtx).Correct :=
  correct_hteCipher
    (correct_singleKeySIVCipher
      (fun k inp => ccpSivS2V block poly k ⟨inp.nonce, [], inp.msg⟩)
      (ccpSivStreamEnc block) (ccpSivStreamEnc block)
      fun _ _ _ m => chacha20Encrypt_involutive block _ _ _ m)
    hCtx

/-- **Explicit `CMT-4` collision extraction for `hteCcpSivCipher`**: every canonical
`NonceCipher.IsCMT4Collision` yields a collision in `hCtx`, `ccpSivSubkeyCommit`, or
`ccpSivTagCommit` — with zero reliance on Poly1305 collision resistance
([C2SPChaCha20Poly1305SIV] line 196). -/
theorem hteCcpSivCipher_cmt4_extract {K D : Type} (hCtx : K → Nonce → D → Key)
    {validKey : K → Bool} {validNonce : Nonce → Bool}
    {col : NonceCipher.CMTCollision K D Nonce (Tag × List Byte)}
    (h : (hteCcpSivCipher block poly hCtx).IsCMT4Collision validKey validNonce col) :
    IsCollision (fun c : NonceCipher.CMTClaim K D Nonce => hCtx c.key c.nonce c.ad)
        col.lhs col.rhs ∨
      IsCollision (ccpSivSubkeyCommit block)
        (hCtx col.lhs.key col.lhs.nonce col.lhs.ad, col.lhs.nonce)
        (hCtx col.rhs.key col.rhs.nonce col.rhs.ad, col.rhs.nonce) ∨
      IsCollision (ccpSivTagCommit block)
        (ccpSivTagKey block (hCtx col.lhs.key col.lhs.nonce col.lhs.ad) col.lhs.nonce,
          ccpSivPoly1305Tag block poly (hCtx col.lhs.key col.lhs.nonce col.lhs.ad)
            ⟨col.lhs.nonce, [],
              ccpSivStreamEnc block (hCtx col.lhs.key col.lhs.nonce col.lhs.ad)
                col.lhs.nonce col.ct.1 col.ct.2⟩)
        (ccpSivTagKey block (hCtx col.rhs.key col.rhs.nonce col.rhs.ad) col.rhs.nonce,
          ccpSivPoly1305Tag block poly (hCtx col.rhs.key col.rhs.nonce col.rhs.ad)
            ⟨col.rhs.nonce, [],
              ccpSivStreamEnc block (hCtx col.rhs.key col.rhs.nonce col.rhs.ad)
                col.rhs.nonce col.ct.1 col.ct.2⟩) := by
  rcases hteCipher_cmt4_extract (ccpSivEmptyADCipher block poly) hCtx
      (validKey' := fun _ => true) (fun _ _ _ _ _ => rfl) h with hctx | h1
  · exact Or.inl hctx
  · right
    exact singleKeySIVCipher_twoStage_cmt1_extract (ccpSivSubkeyCommit block)
      (fun k inp => ccpSivPoly1305Tag block poly k ⟨inp.nonce, [], inp.msg⟩)
      (ccpSivTagCommit block) (ccpSivStreamEnc block) (ccpSivStreamEnc block) h1

/-- **Probabilistic `CMT-4` security bound for `hteCcpSivCipher`** ([C2SPChaCha20Poly1305SIV]
line 196; [BellareHoang2022], full version Section 3, Theorem 3.1 at `s = 2`, p. 13): bounds
canonical `NonceCipher.cmt4Experiment` success probability in `ℝ≥0` by the sum of extracted
collision probabilities in `hCtx`, `ccpSivSubkeyCommit`, and `ccpSivTagCommit`. -/
theorem succProbability_cmt4Experiment_hteCcpSivCipher_le {K D : Type}
    [DecidableEq K] [DecidableEq D]
    (hCtx : K → Nonce → D → Key)
    (validKey : K → Bool) (validNonce : Nonce → Bool)
    (A : ProbComp (NonceCipher.CMTCollision K D Nonce (Tag × List Byte))) :
    Game.succProbability
        (ProbComp.eval ((hteCcpSivCipher block poly hCtx).cmt4Experiment validKey validNonce A)) ≤
      Game.succProbability
        (ProbComp.eval ((fun col => decide (IsCollision
          (fun c : NonceCipher.CMTClaim K D Nonce => hCtx c.key c.nonce c.ad)
          col.lhs col.rhs)) <$> A)) +
      Game.succProbability
        (ProbComp.eval ((fun col => decide (IsCollision (ccpSivSubkeyCommit block)
          (hCtx col.lhs.key col.lhs.nonce col.lhs.ad, col.lhs.nonce)
          (hCtx col.rhs.key col.rhs.nonce col.rhs.ad, col.rhs.nonce))) <$> A)) +
      Game.succProbability
        (ProbComp.eval ((fun col => decide (IsCollision (ccpSivTagCommit block)
          (ccpSivTagKey block (hCtx col.lhs.key col.lhs.nonce col.lhs.ad) col.lhs.nonce,
            ccpSivPoly1305Tag block poly (hCtx col.lhs.key col.lhs.nonce col.lhs.ad)
              ⟨col.lhs.nonce, [],
                ccpSivStreamEnc block (hCtx col.lhs.key col.lhs.nonce col.lhs.ad)
                  col.lhs.nonce col.ct.1 col.ct.2⟩)
          (ccpSivTagKey block (hCtx col.rhs.key col.rhs.nonce col.rhs.ad) col.rhs.nonce,
            ccpSivPoly1305Tag block poly (hCtx col.rhs.key col.rhs.nonce col.rhs.ad)
              ⟨col.rhs.nonce, [],
                ccpSivStreamEnc block (hCtx col.rhs.key col.rhs.nonce col.rhs.ad)
                  col.rhs.nonce col.ct.1 col.ct.2⟩))) <$> A)) := by
  have h1 := succProbability_cmt4Experiment_hteCipher_le (ccpSivEmptyADCipher block poly) hCtx
    validKey (fun _ => true) validNonce (fun _ _ _ _ _ => rfl) A
  have h2 := succProbability_cmt1Experiment_le_twoStage_collision (ccpSivSubkeyCommit block)
    (fun k inp => ccpSivPoly1305Tag block poly k ⟨inp.nonce, [], inp.msg⟩)
    (ccpSivTagCommit block) (ccpSivStreamEnc block) (ccpSivStreamEnc block)
    (fun _ => true) validNonce (hteToCMT1Collision hCtx <$> A)
  simp only [ProbComp.eval_map, PMF.map_comp, Function.comp_def, hteToCMT1Collision] at h1 h2 ⊢
  calc Game.succProbability
        (ProbComp.eval ((hteCcpSivCipher block poly hCtx).cmt4Experiment validKey validNonce A))
      ≤ _ := h1
    _ ≤ _ := by
        rw [add_assoc]
        exact add_le_add le_rfl h2

end Commitment

/-! ### Section 5: Intermediate key-split fixed-length SIV MRAE steps -/

section SplitMRAE

variable (block : ChaChaBlockFn) (poly : Poly1305Fn)

/-- Fixed-length `ccpSivS2V` on `FixedBytes aLen` associated data and `FixedBytes mLen` messages. -/
@[expose] def ccpSivS2VFixed {aLen mLen : ℕ} (k₁ : Key)
    (inp : SIVInput Nonce (FixedBytes aLen) (FixedBytes mLen)) : Tag :=
  ccpSivS2V block poly k₁ ⟨inp.nonce, inp.ad.toList, inp.msg.toList⟩

/-- Fixed-length ChaCha20 encryption under an independent static `tagKey` `k₂ : Key` (omitting
per-nonce `ccpSivTagKey` derivation) and 32-byte synthetic IV `tag`. -/
@[expose] def ccpSivEncFixed {mLen : ℕ} (k₂ : Key) (tag : Tag)
    (msg : FixedBytes mLen) : FixedBytes mLen :=
  chacha20EncryptFixed block (ccpSivEncKeyFromSubkey block k₂ tag)
    ⟨0, by decide⟩ (tagEncNonce tag) msg

/-- **Intermediate key-split fixed-length SIV model** (a modified step, not the exact single-key
C2SP `ccpSivCipher`): uses `ccpSivS2VFixed` under key `k₁` and `ccpSivEncFixed` using an
independent static `tagKey` `k₂` directly (omitting per-nonce `ccpSivTagKey` derivation). A direct
single-key multi-nonce MRAE reduction for `ccpSivCipher` remains open. -/
@[expose] def ccpSivSplitCipher (aLen mLen : ℕ) :
    NonceCipher (Key × Key) (FixedBytes mLen) (FixedBytes aLen) (Tag × FixedBytes mLen) Nonce :=
  sivCipher (ccpSivS2VFixed block poly) (ccpSivEncFixed block) (ccpSivEncFixed block)

/-- Decryption correctness for the intermediate key-split model `ccpSivSplitCipher`. -/
theorem correct_ccpSivSplitCipher (aLen mLen : ℕ) :
    (ccpSivSplitCipher block poly aLen mLen).Correct :=
  correct_sivCipher (ccpSivS2VFixed block poly) (ccpSivEncFixed block) (ccpSivEncFixed block)
    fun _ _ m => chacha20EncryptFixed_involutive block _ _ _ m

/-- **Intermediate encryption-only MRAE-CPA step for the modified key-split model
`ccpSivSplitCipher`**: falls short of single-key multi-nonce MRAE security for `ccpSivCipher`
(omits per-nonce `ccpSivTagKey` derivation and uses encryption-only left-or-right
`mraeCPAExperiment` on fixed-length inputs; single-key MRAE for `ccpSivCipher` remains open).
Directly instantiates Layer-A `mraeCPAAdvantage_sivCipher_le` using `sivCPAToPRF` and
`sivCPAToIV`. -/
theorem mraeCPAAdvantage_ccpSivSplitCipher_le (aLen mLen : ℕ)
    (sampleK₂ : ProbComp Key)
    (valid : FixedBytes mLen → FixedBytes mLen → Bool) (validNonce : Nonce → Bool)
    (A : MRAECPAAdversary (FixedBytes mLen) (FixedBytes aLen) (Tag × FixedBytes mLen) Nonce) :
    mraeCPAAdvantage (ccpSivSplitCipher block poly aLen mLen)
        (pairKeyGen (ProbComp.uniform Key) sampleK₂) valid validNonce A ≤
      PRF.advantage (ccpSivS2VFixed block poly (aLen := aLen) (mLen := mLen))
        (sivCPAToPRF (ccpSivEncFixed block) sampleK₂ valid validNonce false A) +
      ivCPAAdvantage (ccpSivEncFixed block) sampleK₂ valid (sivCPAToIV valid validNonce A) +
      PRF.advantage (ccpSivS2VFixed block poly (aLen := aLen) (mLen := mLen))
        (sivCPAToPRF (ccpSivEncFixed block) sampleK₂ valid validNonce true A) :=
  mraeCPAAdvantage_sivCipher_le (ccpSivS2VFixed block poly)
    (ccpSivEncFixed block) (ccpSivEncFixed block) sampleK₂ valid validNonce A

/-- **Intermediate single-forgery MRAE INT-CTXT step for the modified key-split model
`ccpSivSplitCipher`**: falls short of single-key multi-nonce MRAE integrity for `ccpSivCipher`
(omits per-nonce `ccpSivTagKey` derivation and uses single-forgery `mraeIntCtxtExperiment` on
fixed-length inputs; single-key MRAE for `ccpSivCipher` remains open). Directly instantiates
Layer-A `mraeIntCtxtAdvantage_sivCipher_le` with exact 256-bit forgery floor `(2 ^ 256 : ℝ≥0)⁻¹`. -/
theorem mraeIntCtxtAdvantage_ccpSivSplitCipher_le (aLen mLen : ℕ)
    (sampleK₂ : ProbComp Key)
    (validMsg : FixedBytes mLen → Bool) (validNonce : Nonce → Bool)
    (A : MRAEIntCtxtAdversary (FixedBytes mLen) (FixedBytes aLen) (Tag × FixedBytes mLen) Nonce) :
    mraeIntCtxtAdvantage (ccpSivSplitCipher block poly aLen mLen)
        (pairKeyGen (ProbComp.uniform Key) sampleK₂) validMsg validNonce A ≤
      PRF.advantage (ccpSivS2VFixed block poly (aLen := aLen) (mLen := mLen))
        (sivIntCtxtToPRF (ccpSivEncFixed block) (ccpSivEncFixed block)
          sampleK₂ validMsg validNonce A) +
      (2 ^ 256 : ℝ≥0)⁻¹ := by
  have h := mraeIntCtxtAdvantage_sivCipher_le (ccpSivS2VFixed block poly)
    (ccpSivEncFixed block) (ccpSivEncFixed block) sampleK₂ validMsg validNonce
    (fun _ _ _ c' => chacha20EncryptFixed_involutive block _ _ _ c') A
  simpa only [ccpSivSplitCipher, FixedBytes.card, show 8 * 32 = 256 from rfl, Nat.cast_pow,
    Nat.cast_ofNat] using h

end SplitMRAE

/-! ### Section 6: Canonical RFC 8439 Instantiation, Weak-Key Witness, and Official Test Vectors -/

/-- 3-line adapter exposing canonical `ChaCha20.chacha20Block` as a `ChaChaBlockFn`. -/
private def rfc8439ChaChaBlock : ChaChaBlockFn := fun k ctr n =>
  let blk := ChaCha20.chacha20Block k ctr.val n
  fun i => blk.getD i.val 0

private theorem poly1305Loop_zero (fuel : ℕ) (msg : List Byte) :
    Poly1305.poly1305Loop 0 fuel 0 msg = 0 := by
  induction fuel generalizing msg with
  | zero => rfl
  | succ n ih =>
    cases msg with
    | nil => rfl
    | cons b bs =>
      simpa only [Poly1305.poly1305Loop, Nat.mul_zero, Nat.zero_mod] using ih ((b :: bs).drop 16)

/-- Concrete weak-key instantiation of `exists_cmt4Collision_of_weakPoly1305` on canonical
`Poly1305.poly1305Mac`: whenever the derived Poly1305 subkey has `clampR (keyR k) = 0`,
`Poly1305.poly1305Mac` is constant and `ccpSivCipher` admits a `CMT-4` collision on `[] ≠ [0]`. -/
private example (k : Key) (n : Nonce) :
    let zeroBlock : ChaChaBlockFn := fun _ _ _ _ => 0
    (ccpSivCipher zeroBlock Poly1305.poly1305Mac).IsCMT4Collision (fun _ => true) (fun _ => true)
      ⟨(ccpSivCipher zeroBlock Poly1305.poly1305Mac).encrypt k [] [] n,
        ⟨k, [], n⟩, ⟨k, [0], n⟩⟩ := by
  intro zeroBlock
  refine exists_cmt4Collision_of_weakPoly1305 zeroBlock Poly1305.poly1305Mac k n fun x y => ?_
  have hr : bytesToNatLE (Poly1305.clampR (Poly1305.keyR
      (ccpSivPolyKey zeroBlock k n))).toList = 0 := by
    have hz : Poly1305.clampR (Poly1305.keyR (ccpSivPolyKey zeroBlock k n)) = fun _ => 0 := by
      funext i
      exact Fin.ext (by simp [Poly1305.clampR, Poly1305.keyR, ccpSivPolyKey, ccpSivSubkeys,
        lo32, zeroBlock])
    rw [hz]
    decide
  simp only [Poly1305.poly1305Mac, Poly1305.poly1305TagNat, hr, poly1305Loop_zero]

private theorem getElem_chacha20Keystream (k : Key) (n : ChaChaNonce) :
    ∀ (blocks counter i : ℕ) (hi : i < 64 * blocks),
      (ChaCha20.chacha20Keystream k n blocks counter)[i]'(by
          rw [ChaCha20.length_chacha20Keystream]; exact hi) =
        (ChaCha20.chacha20Block k (counter + i / 64) n)[i % 64]'(by
          rw [ChaCha20.length_chacha20Block]; exact Nat.mod_lt _ (by decide))
  | 0, _, _, hi => by omega
  | b + 1, ctr, i, hi => by
    simp only [ChaCha20.chacha20Keystream, List.getElem_append, ChaCha20.length_chacha20Block]
    split_ifs with hlt
    · have hd : i / 64 = 0 := Nat.div_eq_of_lt hlt
      have hm : i % 64 = i := Nat.mod_eq_of_lt hlt
      simp only [hd, Nat.add_zero, hm]
    · have hi' : i - 64 < 64 * b := by omega
      rw [getElem_chacha20Keystream k n b (ctr + 1) (i - 64) hi']
      have hd : ctr + 1 + (i - 64) / 64 = ctr + i / 64 := by omega
      have hm : (i - 64) % 64 = i % 64 := by omega
      simp only [hd, hm]

private theorem chacha20Encrypt_rfc8439_eq_canonical (k : Key) (initCtr : Counter32)
    (n : ChaChaNonce) (msg : List Byte) :
    chacha20Encrypt rfc8439ChaChaBlock k initCtr n msg =
      ChaCha20.chacha20Encrypt k initCtr.val n msg := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [length_chacha20Encrypt] at h₁
  have hksLen :
      i < (ChaCha20.chacha20Keystream k n ((msg.length + 63) / 64) initCtr.val).length := by
    rw [ChaCha20.length_chacha20Keystream]; omega
  simp only [chacha20Encrypt, List.getElem_mapIdx, ChaCha20.chacha20Encrypt, xorBytes,
    List.getElem_zipWith]
  congr 1
  simp only [chacha20KeystreamByte, rfc8439ChaChaBlock, ChaCha20.chacha20Block_mod_counter,
    List.getD_eq_getElem?_getD]
  have hmod : i % 64 < (ChaCha20.chacha20Block k (initCtr.val + i / 64) n).length := by
    rw [ChaCha20.length_chacha20Block]; exact Nat.mod_lt _ (by decide)
  rw [List.getElem?_eq_getElem hmod, Option.getD_some,
    getElem_chacha20Keystream k n ((msg.length + 63) / 64) initCtr.val i (by omega)]

private theorem ccpSivStreamEnc_rfc8439_eq (k : Key) (n : Nonce) (tag : Tag)
    (payload : List Byte) :
    ccpSivStreamEnc rfc8439ChaChaBlock k n tag payload =
      ChaCha20.chacha20Encrypt
        (ccpSivEncKeyFromSubkey rfc8439ChaChaBlock (ccpSivTagKey rfc8439ChaChaBlock k n) tag)
        0 (tagEncNonce tag) payload :=
  chacha20Encrypt_rfc8439_eq_canonical _ _ _ _

private def bytesOfList (n : ℕ) (xs : List Byte) : FixedBytes n :=
  fun i => xs.getD i.val 0

private def tvKey : Key := bytesOfList 32 [
  0x1a, 0x1e, 0xa9, 0x53, 0x7e, 0xf6, 0xe0, 0x58, 0x7a, 0xc4, 0xd3, 0x6d,
  0x4c, 0x73, 0xe0, 0x7b, 0x15, 0x26, 0xe1, 0x8b, 0xf5, 0xbb, 0x00, 0x8f,
  0x63, 0xe4, 0xa4, 0x9b, 0x21, 0x78, 0xa8, 0xd2
]

private def tvNonce : Nonce := bytesOfList 16 [
  0x53, 0x0e, 0xe5, 0xe3, 0xda, 0xe7, 0x69, 0x30, 0x17, 0xd2, 0x8e, 0x5d,
  0x7c, 0x69, 0x36, 0xce
]

private def tv1Tag : Tag := bytesOfList 32 [
  0x85, 0xeb, 0xd6, 0xb3, 0xa2, 0xdb, 0xad, 0x07, 0xd4, 0x81, 0x12, 0x83,
  0xaa, 0xf9, 0x77, 0x7a, 0xcf, 0xf5, 0x8b, 0xda, 0xb4, 0x09, 0x39, 0xa1,
  0x32, 0x37, 0xbe, 0x73, 0xd3, 0xdd, 0xd7, 0x3a
]

private def tv5Ad : List Byte := [
  0x50, 0x51, 0x52, 0x53, 0xc0, 0xc1, 0xc2, 0xc3, 0xc4, 0xc5, 0xc6, 0xc7
]

private def tv5Pt : List Byte := [
  0x4c, 0x61, 0x64, 0x69, 0x65, 0x73, 0x20, 0x61, 0x6e, 0x64, 0x20, 0x47,
  0x65, 0x6e, 0x74, 0x6c, 0x65, 0x6d, 0x65, 0x6e, 0x20, 0x6f, 0x66, 0x20,
  0x74, 0x68, 0x65, 0x20, 0x63, 0x6c, 0x61, 0x73, 0x73, 0x20, 0x6f, 0x66,
  0x20, 0x27, 0x39, 0x39, 0x3a, 0x20, 0x49, 0x66, 0x20, 0x49, 0x20, 0x63,
  0x6f, 0x75, 0x6c, 0x64, 0x20, 0x6f, 0x66, 0x66, 0x65, 0x72, 0x20, 0x79,
  0x6f, 0x75, 0x20, 0x6f, 0x6e, 0x6c, 0x79, 0x20, 0x6f, 0x6e, 0x65, 0x20,
  0x74, 0x69, 0x70, 0x20, 0x66, 0x6f, 0x72, 0x20, 0x74, 0x68, 0x65, 0x20,
  0x66, 0x75, 0x74, 0x75, 0x72, 0x65, 0x2c, 0x20, 0x73, 0x75, 0x6e, 0x73,
  0x63, 0x72, 0x65, 0x65, 0x6e, 0x20, 0x77, 0x6f, 0x75, 0x6c, 0x64, 0x20,
  0x62, 0x65, 0x20, 0x69, 0x74, 0x2e
]

private def tv5Ct : List Byte := [
  0x65, 0x04, 0x7a, 0xb0, 0xad, 0xa9, 0x75, 0x74, 0x7e, 0x1a, 0x17, 0x37,
  0xab, 0xd6, 0xcb, 0x0a, 0xeb, 0x12, 0x6b, 0x8e, 0x8f, 0x97, 0x4c, 0x6d,
  0xc0, 0xa4, 0x5e, 0x09, 0x1a, 0x49, 0x92, 0xad, 0x11, 0x90, 0x08, 0x0a,
  0xb2, 0xac, 0xc2, 0xa5, 0xa6, 0x2c, 0x9f, 0xff, 0x72, 0x46, 0x6f, 0x7e,
  0x05, 0x4d, 0x2b, 0x4e, 0x94, 0x74, 0xf0, 0x1d, 0x5b, 0x20, 0x0c, 0xc6,
  0x78, 0x8e, 0x0e, 0x30, 0x35, 0x18, 0x42, 0xfc, 0x05, 0x8f, 0xae, 0xe1,
  0x4f, 0xe9, 0x7f, 0xe7, 0xce, 0xe8, 0xd0, 0xc8, 0x4e, 0x64, 0xfa, 0x1b,
  0x55, 0xc1, 0x9e, 0x65, 0x84, 0x68, 0xd6, 0x03, 0x53, 0x76, 0x61, 0x61,
  0x82, 0xd6, 0xd0, 0x9e, 0x30, 0x66, 0xe9, 0x31, 0x81, 0x34, 0xe4, 0xe2,
  0xbf, 0xad, 0xfd, 0x38, 0x12, 0x56
]

private def tv5Tag : Tag := bytesOfList 32 [
  0xe8, 0x5b, 0x5e, 0x83, 0x8e, 0x89, 0xc8, 0x4d, 0x2f, 0x54, 0x4f, 0x40,
  0xcd, 0x65, 0xbc, 0xcc, 0xfe, 0x6f, 0x44, 0x38, 0xed, 0x63, 0x25, 0xa0,
  0x6d, 0x30, 0x18, 0x81, 0xec, 0x2e, 0x90, 0xd2
]

private def tv6Ad : List Byte := [
  0x28, 0x91, 0xec, 0x11, 0x1a, 0x27, 0xc5, 0x5b, 0x3a, 0x67, 0x57, 0xff,
  0x17, 0x3e, 0xf9, 0xcf, 0xc0, 0x2b, 0xb6, 0x82, 0xbc, 0xee, 0x4a, 0xaa,
  0x31, 0x77, 0x15, 0xb0, 0xb7, 0x89, 0x5a, 0x58
]

private def tv6Pt : List Byte := [
  0xae, 0xad, 0xc4, 0x8d, 0x4a, 0x2e, 0xa7, 0xee, 0x06, 0xf9, 0xf4, 0x1a,
  0x6f, 0xbc, 0xd6, 0x51, 0xac, 0x5d, 0xf1, 0x58, 0x86, 0x0e, 0x14, 0xaf,
  0x1f, 0xb0, 0xeb, 0xbe, 0x0a, 0x04, 0xba, 0xb2
]

private def tv6Ct : List Byte := [
  0x10, 0x28, 0x7f, 0x0d, 0x99, 0x4c, 0xa8, 0xb9, 0x20, 0xdc, 0xed, 0xe7,
  0xce, 0x86, 0xa2, 0x9a, 0x05, 0x5a, 0xc8, 0xe1, 0xc0, 0xca, 0x14, 0xfe,
  0x65, 0x1b, 0xb3, 0x63, 0xa2, 0xaf, 0x7e, 0x03
]

private def tv6Tag : Tag := bytesOfList 32 [
  0x92, 0x83, 0x51, 0x5c, 0x1a, 0x67, 0xbf, 0x92, 0x34, 0x49, 0x40, 0x25,
  0x35, 0x66, 0x84, 0xab, 0xae, 0x83, 0x25, 0xad, 0x5a, 0x2f, 0x7c, 0xe2,
  0x75, 0xac, 0x7f, 0xa4, 0x9d, 0x88, 0xd7, 0x35
]

/-- Official C2SP Test Vector 1 genuine end-to-end encryption and decryption check on
`ccpSivCipher rfc8439ChaChaBlock Poly1305.poly1305Mac` ([C2SPChaCha20Poly1305SIV] lines 307–321). -/
private example :
    let E := ccpSivCipher rfc8439ChaChaBlock Poly1305.poly1305Mac
    E.encrypt tvKey [] [] tvNonce = (tv1Tag, []) ∧
    E.decrypt tvKey (tv1Tag, []) [] tvNonce = some [] := by
  let E := ccpSivCipher rfc8439ChaChaBlock Poly1305.poly1305Mac
  have htag : ccpSivS2V rfc8439ChaChaBlock Poly1305.poly1305Mac tvKey ⟨tvNonce, [], []⟩ =
      tv1Tag := by
    decide +kernel
  have henc : E.encrypt tvKey [] [] tvNonce = (tv1Tag, []) := by
    simp only [E, ccpSivCipher, singleKeySIVCipher, htag, ccpSivStreamEnc, chacha20Encrypt,
      List.mapIdx_nil]
  exact ⟨henc, henc ▸ correct_ccpSivCipher rfc8439ChaChaBlock Poly1305.poly1305Mac
    tvKey [] [] tvNonce⟩

/-- Official C2SP Test Vector 5 genuine end-to-end encryption and decryption check on
`ccpSivCipher rfc8439ChaChaBlock Poly1305.poly1305Mac` (`12`-byte AD, `114`-byte plaintext,
exercising non-16-aligned padding and multi-block ChaCha20 counters `ctr = 0` and `ctr = 1`;
[C2SPChaCha20Poly1305SIV] lines 371–385). -/
private example :
    let E := ccpSivCipher rfc8439ChaChaBlock Poly1305.poly1305Mac
    E.encrypt tvKey tv5Pt tv5Ad tvNonce = (tv5Tag, tv5Ct) ∧
    E.decrypt tvKey (tv5Tag, tv5Ct) tv5Ad tvNonce = some tv5Pt := by
  let E := ccpSivCipher rfc8439ChaChaBlock Poly1305.poly1305Mac
  have htag : ccpSivS2V rfc8439ChaChaBlock Poly1305.poly1305Mac tvKey ⟨tvNonce, tv5Ad, tv5Pt⟩ =
      tv5Tag := by
    decide +kernel
  have hct : ccpSivStreamEnc rfc8439ChaChaBlock tvKey tvNonce tv5Tag tv5Pt = tv5Ct := by
    rw [ccpSivStreamEnc_rfc8439_eq]
    decide +kernel
  have henc : E.encrypt tvKey tv5Pt tv5Ad tvNonce = (tv5Tag, tv5Ct) := by
    simp only [E, ccpSivCipher, singleKeySIVCipher, htag, hct]
  exact ⟨henc, henc ▸ correct_ccpSivCipher rfc8439ChaChaBlock Poly1305.poly1305Mac
    tvKey tv5Pt tv5Ad tvNonce⟩

/-- Official C2SP Test Vector 6 genuine end-to-end encryption, decryption, and wire-format
`appendTag` / `splitTag` check on `ccpSivCipher rfc8439ChaChaBlock Poly1305.poly1305Mac`
([C2SPChaCha20Poly1305SIV] lines 387–401). -/
private example :
    let E := ccpSivCipher rfc8439ChaChaBlock Poly1305.poly1305Mac
    E.encrypt tvKey tv6Pt tv6Ad tvNonce = (tv6Tag, tv6Ct) ∧
    E.decrypt tvKey (tv6Tag, tv6Ct) tv6Ad tvNonce = some tv6Pt ∧
    splitTag (appendTag (tv6Tag, tv6Ct)) = some (tv6Tag, tv6Ct) := by
  let E := ccpSivCipher rfc8439ChaChaBlock Poly1305.poly1305Mac
  have htag : ccpSivS2V rfc8439ChaChaBlock Poly1305.poly1305Mac tvKey ⟨tvNonce, tv6Ad, tv6Pt⟩ =
      tv6Tag := by
    decide +kernel
  have hct : ccpSivStreamEnc rfc8439ChaChaBlock tvKey tvNonce tv6Tag tv6Pt = tv6Ct := by
    rw [ccpSivStreamEnc_rfc8439_eq]
    decide +kernel
  have henc : E.encrypt tvKey tv6Pt tv6Ad tvNonce = (tv6Tag, tv6Ct) := by
    simp only [E, ccpSivCipher, singleKeySIVCipher, htag, hct]
  exact ⟨henc,
    henc ▸ correct_ccpSivCipher rfc8439ChaChaBlock Poly1305.poly1305Mac tvKey tv6Pt tv6Ad tvNonce,
    splitTag_appendTag (tv6Tag, tv6Ct)⟩

/-- Official C2SP tampered-parameter rejection check on Test Vector 6 using canonical RFC 8439
primitives (`ChaCha20.chacha20Block`, `Poly1305.poly1305Mac`): tampering with key, nonce,
associated data, ciphertext, or tag individually causes decryption to return `none`
([C2SPChaCha20Poly1305SIV] lines 302–305). -/
private example :
    let E := ccpSivCipher rfc8439ChaChaBlock Poly1305.poly1305Mac
    let badKey : Key := fun i => if i.val = 0 then xorByte (tvKey i) 1 else tvKey i
    let badNonce : Nonce := fun i => if i.val = 0 then xorByte (tvNonce i) 1 else tvNonce i
    let badTag : Tag := fun i => if i.val = 0 then xorByte (tv6Tag i) 1 else tv6Tag i
    let badCt : List Byte := match tv6Ct with | b :: rest => xorByte b 1 :: rest | [] => []
    E.decrypt badKey (tv6Tag, tv6Ct) tv6Ad tvNonce = none ∧
    E.decrypt tvKey (tv6Tag, tv6Ct) tv6Ad badNonce = none ∧
    E.decrypt tvKey (tv6Tag, tv6Ct) [] tvNonce = none ∧
    E.decrypt tvKey (tv6Tag, badCt) tv6Ad tvNonce = none ∧
    E.decrypt tvKey (badTag, tv6Ct) tv6Ad tvNonce = none := by
  intro E badKey badNonce badTag badCt
  simp only [E, ccpSivCipher, singleKeySIVCipher, ccpSivStreamEnc_rfc8439_eq]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

/-- Non-vacuity check on the 256-bit tag forgery floor of
`mraeIntCtxtAdvantage_ccpSivSplitCipher_le`: `(2 ^ 256 : ℝ≥0)⁻¹ < 1`. -/
private example : ((2 ^ 256 : ℝ≥0)⁻¹ : ℝ≥0) < 1 := by
  norm_num

end Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV
