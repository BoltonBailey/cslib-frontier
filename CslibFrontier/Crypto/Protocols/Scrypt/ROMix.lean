/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.ByteString
public import CslibFrontier.Crypto.Primitives.ByteString.LittleEndian
public import CslibFrontier.Crypto.Primitives.ByteString.Xor
public import CslibFrontier.Crypto.Primitives.Hash.HMAC
public import CslibFrontier.Crypto.Primitives.StreamCipher.ChaCha20
public import Mathlib.Algebra.Order.Floor.Div
import CslibFrontier.Foundations.Data.Nat.CeilDiv

/-!
# RFC 7914 `scrypt` byte specification: `Salsa20/8`, `BlockMix`, `ROMix`, and `PBKDF2-HMAC-SHA256`

This module formalizes the complete byte-level specification of the `scrypt` password-based key
derivation function from [RFC 7914][RFC7914], Sections 2–6, reusing the canonical byte-string,
little-endian, big-endian, XOR, `ChaCha20` 16-word state / 32-bit rotation, and `HMAC-SHA-256`
primitives from `CslibFrontier.Crypto.Primitives`:

* **Section 3 — `Salsa20/8 Core` (`salsaQuarterRound`, `salsaColumnRound`, `salsaRowRound`,
  `salsaDoubleRound`, `salsa20Core8`):** Four double rounds (8 rounds) of the Salsa20 ARX
  permutation on a 16-word 32-bit little-endian state (`ChaCha20.ChaCha20State`), followed by
  feed-forward addition modulo `2 ^ 32` (`ChaCha20.addState`) and 64-byte little-endian
  serialization (`ChaCha20.serializeState`). We also prove exact invertibility of
  `salsaQuarterRound`, `salsaColumnRound`, `salsaRowRound`, and `salsaDoubleRound` on 32-bit
  word states (`IsWord32State`).
* **Section 4 — `scryptBlockMix` (`blockMixWith`, `scryptBlockMix`):** Processes `2 * r` blocks of
  64 bytes with running XOR feedback into `Salsa20/8 Core` and reorders output blocks into even
  indices followed by odd indices, preserving the `128 * r`-byte block width.
* **Section 5 — `scryptROMix` (`integerify`, `romixPhase1`, `romixPhase2`, `romixWith`,
  `scryptROMix`):** Sequentially populates the `N`-entry table `V[i] = H^[i](B)` (Phase 1), then
  performs `N` data-dependent lookups `j = Integerify(X) mod N`, `X ← H(X ⊕ V[j])` (Phase 2).
* **Section 6 — `PBKDF2-HMAC-SHA256` and `scrypt` (`pbkdf2With`, `pbkdf2HMACSHA256`,
  `ValidScryptParams`, `scrypt`):** Instantiates PKCS #5 PBKDF2 ([RFC 2898][RFC2898], Section 5.2)
  with `Cslib.Crypto.HMAC.hmacSHA256Bytes`, proves exact output length and prefix consistency, and
  assembles the full RFC 7914 `scrypt` KDF.

All executable definitions are `@[expose]` so official RFC 7914 Sections 8–12 test vectors reduce
directly in the Lean kernel (`decide +kernel`) on the canonical specification. As a deliberate
model boundary, this module specifies the total byte-level RFC 7914 computation and algebraic
properties; the parallel random oracle cumulative memory-hardness lower and upper bounds for
`ROMix` are proved separately in `CslibFrontier.Crypto.Protocols.Scrypt.PebblingCMC` (online
parallel black pebbling) and `CslibFrontier.Crypto.Protocols.Scrypt.ParallelRO` (parallel random
oracle model).

## Main definitions

* `Cslib.Crypto.Protocols.Scrypt.IsWord32State`, `salsaQuarterRound`, `salsaQuarterRoundInv`,
  `salsaColumnRound`, `salsaRowRound`, `salsaDoubleRound`, `salsaDoubleRoundInv`, `salsa20Core8`
* `Cslib.Crypto.Protocols.Scrypt.splitBlocks`, `evenIndexed`, `oddIndexed`, `blockMixWith`,
  `scryptBlockMix`
* `Cslib.Crypto.Protocols.Scrypt.integerify`, `romixPhase1`, `romixPhase2`,
  `romixWith`, `scryptROMix`
* `Cslib.Crypto.Protocols.Scrypt.pbkdf2Block`, `pbkdf2With`, `pbkdf2HMACSHA256`,
  `ValidScryptParams`, `scrypt`

## Main results

* `Cslib.Crypto.Protocols.Scrypt.salsaQuarterRoundInv_salsaQuarterRound`,
  `salsaQuarterRound_salsaQuarterRoundInv`, `salsaDoubleRoundInv_salsaDoubleRound`,
  `salsaDoubleRound_salsaDoubleRoundInv`: exact ARX bijectivity of Salsa20 rounds on 32-bit states.
* `Cslib.Crypto.Protocols.Scrypt.length_salsa20Core8`, `length_blockMixWith`,
  `length_scryptBlockMix`, `length_romixPhase1_fst`, `romixPhase1_fst_getElem`, `romixPhase1_snd`,
  `length_romixWith`, `length_scryptROMix`, `integerify_mod_pow_eq_take`.
* `Cslib.Crypto.Protocols.Scrypt.length_pbkdf2With`, `length_pbkdf2HMACSHA256`,
  `take_pbkdf2With`, `take_pbkdf2HMACSHA256`, `length_scrypt`.

## References

* [C. Percival and S. Josefsson, *The scrypt Password-Based Key Derivation Function*, RFC 7914,
  August 2016][RFC7914], Sections 2–6 and 8–12.
* [B. Kaliski, *PKCS #5: Password-Based Cryptography Specification Version 2.0*, RFC 2898,
  September 2000][RFC2898], Section 5.2 (background provenance for PBKDF2).
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.Scrypt

open Cslib.Crypto Cslib.Crypto.ChaCha20 Cslib.Crypto.HMAC

/-! ## Section 1: Salsa20/8 Core (RFC 7914, Section 3) -/

/-- Every one of the 16 state words fits in an unsigned 32-bit integer (`< 2 ^ 32`). -/
structure IsWord32State (s : ChaCha20State) : Prop where
  /-- Word 0 fits in 32 bits. -/
  hw0 : s.w0 < 2 ^ 32
  /-- Word 1 fits in 32 bits. -/
  hw1 : s.w1 < 2 ^ 32
  /-- Word 2 fits in 32 bits. -/
  hw2 : s.w2 < 2 ^ 32
  /-- Word 3 fits in 32 bits. -/
  hw3 : s.w3 < 2 ^ 32
  /-- Word 4 fits in 32 bits. -/
  hw4 : s.w4 < 2 ^ 32
  /-- Word 5 fits in 32 bits. -/
  hw5 : s.w5 < 2 ^ 32
  /-- Word 6 fits in 32 bits. -/
  hw6 : s.w6 < 2 ^ 32
  /-- Word 7 fits in 32 bits. -/
  hw7 : s.w7 < 2 ^ 32
  /-- Word 8 fits in 32 bits. -/
  hw8 : s.w8 < 2 ^ 32
  /-- Word 9 fits in 32 bits. -/
  hw9 : s.w9 < 2 ^ 32
  /-- Word 10 fits in 32 bits. -/
  hw10 : s.w10 < 2 ^ 32
  /-- Word 11 fits in 32 bits. -/
  hw11 : s.w11 < 2 ^ 32
  /-- Word 12 fits in 32 bits. -/
  hw12 : s.w12 < 2 ^ 32
  /-- Word 13 fits in 32 bits. -/
  hw13 : s.w13 < 2 ^ 32
  /-- Word 14 fits in 32 bits. -/
  hw14 : s.w14 < 2 ^ 32
  /-- Word 15 fits in 32 bits. -/
  hw15 : s.w15 < 2 ^ 32

/-- Decode four bytes at offset `4 * wordIdx` in `bs` as a little-endian 32-bit word (zero-padded
past the end of `bs`). -/
def loadWordLE32 (bs : List Byte) (wordIdx : ℕ) : ℕ :=
  loadLE32 (bs.getD (4 * wordIdx) 0) (bs.getD (4 * wordIdx + 1) 0)
    (bs.getD (4 * wordIdx + 2) 0) (bs.getD (4 * wordIdx + 3) 0)

/-- `loadWordLE32` always yields a 32-bit unsigned integer (`< 2 ^ 32`). -/
theorem loadWordLE32_lt (bs : List Byte) (wordIdx : ℕ) : loadWordLE32 bs wordIdx < 2 ^ 32 := by
  unfold loadWordLE32 loadLE32
  have h0 := (bs.getD (4 * wordIdx) 0).isLt
  have h1 := (bs.getD (4 * wordIdx + 1) 0).isLt
  have h2 := (bs.getD (4 * wordIdx + 2) 0).isLt
  have h3 := (bs.getD (4 * wordIdx + 3) 0).isLt
  omega

scoped grind_pattern loadWordLE32_lt => loadWordLE32 bs wordIdx

/-- Deserialize 64 little-endian bytes into a 16-word 32-bit state. -/
def loadStateLE (bs : List Byte) : ChaCha20State :=
  { w0 := loadWordLE32 bs 0, w1 := loadWordLE32 bs 1
    w2 := loadWordLE32 bs 2, w3 := loadWordLE32 bs 3
    w4 := loadWordLE32 bs 4, w5 := loadWordLE32 bs 5
    w6 := loadWordLE32 bs 6, w7 := loadWordLE32 bs 7
    w8 := loadWordLE32 bs 8, w9 := loadWordLE32 bs 9
    w10 := loadWordLE32 bs 10, w11 := loadWordLE32 bs 11
    w12 := loadWordLE32 bs 12, w13 := loadWordLE32 bs 13
    w14 := loadWordLE32 bs 14, w15 := loadWordLE32 bs 15 }

/-- Every state loaded by `loadStateLE` satisfies `IsWord32State`. -/
theorem isWord32State_loadStateLE (bs : List Byte) : IsWord32State (loadStateLE bs) :=
  ⟨loadWordLE32_lt _ _, loadWordLE32_lt _ _, loadWordLE32_lt _ _, loadWordLE32_lt _ _,
    loadWordLE32_lt _ _, loadWordLE32_lt _ _, loadWordLE32_lt _ _, loadWordLE32_lt _ _,
    loadWordLE32_lt _ _, loadWordLE32_lt _ _, loadWordLE32_lt _ _, loadWordLE32_lt _ _,
    loadWordLE32_lt _ _, loadWordLE32_lt _ _, loadWordLE32_lt _ _, loadWordLE32_lt _ _⟩

/-- The RFC 7914 Section 3 Salsa20 quarter round on four 32-bit words `(a, b, c, d)`. -/
def salsaQuarterRound (a b c d : ℕ) : QuarterRoundWords :=
  let a := a % 0x100000000
  let b := b % 0x100000000
  let c := c % 0x100000000
  let d := d % 0x100000000
  let b := b ^^^ rotl32 (a + d) 7
  let c := c ^^^ rotl32 (b + a) 9
  let d := d ^^^ rotl32 (c + b) 13
  let a := a ^^^ rotl32 (d + c) 18
  { a, b, c, d }

/-- Exact inverse of `salsaQuarterRound` on 32-bit words. -/
def salsaQuarterRoundInv (a b c d : ℕ) : QuarterRoundWords :=
  let a := a % 0x100000000
  let b := b % 0x100000000
  let c := c % 0x100000000
  let d := d % 0x100000000
  let a := a ^^^ rotl32 (d + c) 18
  let d := d ^^^ rotl32 (c + b) 13
  let c := c ^^^ rotl32 (b + a) 9
  let b := b ^^^ rotl32 (a + d) 7
  { a, b, c, d }

/-- All four output words of `salsaQuarterRound` fit in 32 bits. -/
theorem salsaQuarterRound_lt (a b c d : ℕ) :
    let q := salsaQuarterRound a b c d
    q.a < 2 ^ 32 ∧ q.b < 2 ^ 32 ∧ q.c < 2 ^ 32 ∧ q.d < 2 ^ 32 := by
  dsimp only [salsaQuarterRound]
  have ha : a % 0x100000000 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hb : b % 0x100000000 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hc : c % 0x100000000 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hd : d % 0x100000000 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hb' : (b % 0x100000000) ^^^ rotl32 (a % 0x100000000 + d % 0x100000000) 7 < 2 ^ 32 :=
    Nat.xor_lt_two_pow hb (rotl32_lt _ _)
  refine ⟨Nat.xor_lt_two_pow ha (rotl32_lt _ _), hb',
    Nat.xor_lt_two_pow hc (rotl32_lt _ _), Nat.xor_lt_two_pow hd (rotl32_lt _ _)⟩

/-- All four output words of `salsaQuarterRoundInv` fit in 32 bits. -/
theorem salsaQuarterRoundInv_lt (a b c d : ℕ) :
    let q := salsaQuarterRoundInv a b c d
    q.a < 2 ^ 32 ∧ q.b < 2 ^ 32 ∧ q.c < 2 ^ 32 ∧ q.d < 2 ^ 32 := by
  dsimp only [salsaQuarterRoundInv]
  exact ⟨Nat.xor_lt_two_pow (Nat.mod_lt _ (by decide)) (rotl32_lt _ _),
    Nat.xor_lt_two_pow (Nat.mod_lt _ (by decide)) (rotl32_lt _ _),
    Nat.xor_lt_two_pow (Nat.mod_lt _ (by decide)) (rotl32_lt _ _),
    Nat.xor_lt_two_pow (Nat.mod_lt _ (by decide)) (rotl32_lt _ _)⟩

/-- Left inverse law for `salsaQuarterRound` on 32-bit inputs. -/
theorem salsaQuarterRoundInv_salsaQuarterRound {a b c d : ℕ}
    (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hc : c < 2 ^ 32) (hd : d < 2 ^ 32) :
    let q := salsaQuarterRound a b c d
    salsaQuarterRoundInv q.a q.b q.c q.d = ⟨a, b, c, d⟩ := by
  have hlt := salsaQuarterRound_lt a b c d
  dsimp only [salsaQuarterRound, salsaQuarterRoundInv] at hlt ⊢
  have ha' : a % 0x100000000 = a := Nat.mod_eq_of_lt ha
  have hb' : b % 0x100000000 = b := Nat.mod_eq_of_lt hb
  have hc' : c % 0x100000000 = c := Nat.mod_eq_of_lt hc
  have hd' : d % 0x100000000 = d := Nat.mod_eq_of_lt hd
  have h1 : _ % 0x100000000 = _ := Nat.mod_eq_of_lt hlt.1
  have h2 : _ % 0x100000000 = _ := Nat.mod_eq_of_lt hlt.2.1
  have h3 : _ % 0x100000000 = _ := Nat.mod_eq_of_lt hlt.2.2.1
  have h4 : _ % 0x100000000 = _ := Nat.mod_eq_of_lt hlt.2.2.2
  simp only [ha', hb', hc', hd'] at h1 h2 h3 h4 ⊢
  simp only [h1, h2, h3, h4, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- Right inverse law for `salsaQuarterRound` on 32-bit inputs. -/
theorem salsaQuarterRound_salsaQuarterRoundInv {a b c d : ℕ}
    (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hc : c < 2 ^ 32) (hd : d < 2 ^ 32) :
    let q := salsaQuarterRoundInv a b c d
    salsaQuarterRound q.a q.b q.c q.d = ⟨a, b, c, d⟩ := by
  have hlt := salsaQuarterRoundInv_lt a b c d
  dsimp only [salsaQuarterRound, salsaQuarterRoundInv] at hlt ⊢
  have ha' : a % 0x100000000 = a := Nat.mod_eq_of_lt ha
  have hb' : b % 0x100000000 = b := Nat.mod_eq_of_lt hb
  have hc' : c % 0x100000000 = c := Nat.mod_eq_of_lt hc
  have hd' : d % 0x100000000 = d := Nat.mod_eq_of_lt hd
  have h1 : _ % 0x100000000 = _ := Nat.mod_eq_of_lt hlt.1
  have h2 : _ % 0x100000000 = _ := Nat.mod_eq_of_lt hlt.2.1
  have h3 : _ % 0x100000000 = _ := Nat.mod_eq_of_lt hlt.2.2.1
  have h4 : _ % 0x100000000 = _ := Nat.mod_eq_of_lt hlt.2.2.2
  simp only [ha', hb', hc', hd'] at h1 h2 h3 h4 ⊢
  simp only [h1, h2, h3, h4, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- Salsa20 column round (four disjoint column quarter rounds; RFC 7914 Section 3). -/
def salsaColumnRound (s : ChaCha20State) : ChaCha20State :=
  let c0 := salsaQuarterRound s.w0 s.w4 s.w8 s.w12
  let c1 := salsaQuarterRound s.w5 s.w9 s.w13 s.w1
  let c2 := salsaQuarterRound s.w10 s.w14 s.w2 s.w6
  let c3 := salsaQuarterRound s.w15 s.w3 s.w7 s.w11
  { w0 := c0.a, w1 := c1.d, w2 := c2.c, w3 := c3.b
    w4 := c0.b, w5 := c1.a, w6 := c2.d, w7 := c3.c
    w8 := c0.c, w9 := c1.b, w10 := c2.a, w11 := c3.d
    w12 := c0.d, w13 := c1.c, w14 := c2.b, w15 := c3.a }

/-- Exact inverse of `salsaColumnRound` on 32-bit states. -/
def salsaColumnRoundInv (s : ChaCha20State) : ChaCha20State :=
  let c0 := salsaQuarterRoundInv s.w0 s.w4 s.w8 s.w12
  let c1 := salsaQuarterRoundInv s.w5 s.w9 s.w13 s.w1
  let c2 := salsaQuarterRoundInv s.w10 s.w14 s.w2 s.w6
  let c3 := salsaQuarterRoundInv s.w15 s.w3 s.w7 s.w11
  { w0 := c0.a, w1 := c1.d, w2 := c2.c, w3 := c3.b
    w4 := c0.b, w5 := c1.a, w6 := c2.d, w7 := c3.c
    w8 := c0.c, w9 := c1.b, w10 := c2.a, w11 := c3.d
    w12 := c0.d, w13 := c1.c, w14 := c2.b, w15 := c3.a }

/-- Salsa20 row round (four disjoint row quarter rounds; RFC 7914 Section 3). -/
def salsaRowRound (s : ChaCha20State) : ChaCha20State :=
  let r0 := salsaQuarterRound s.w0 s.w1 s.w2 s.w3
  let r1 := salsaQuarterRound s.w5 s.w6 s.w7 s.w4
  let r2 := salsaQuarterRound s.w10 s.w11 s.w8 s.w9
  let r3 := salsaQuarterRound s.w15 s.w12 s.w13 s.w14
  { w0 := r0.a, w1 := r0.b, w2 := r0.c, w3 := r0.d
    w4 := r1.d, w5 := r1.a, w6 := r1.b, w7 := r1.c
    w8 := r2.c, w9 := r2.d, w10 := r2.a, w11 := r2.b
    w12 := r3.b, w13 := r3.c, w14 := r3.d, w15 := r3.a }

/-- Exact inverse of `salsaRowRound` on 32-bit states. -/
def salsaRowRoundInv (s : ChaCha20State) : ChaCha20State :=
  let r0 := salsaQuarterRoundInv s.w0 s.w1 s.w2 s.w3
  let r1 := salsaQuarterRoundInv s.w5 s.w6 s.w7 s.w4
  let r2 := salsaQuarterRoundInv s.w10 s.w11 s.w8 s.w9
  let r3 := salsaQuarterRoundInv s.w15 s.w12 s.w13 s.w14
  { w0 := r0.a, w1 := r0.b, w2 := r0.c, w3 := r0.d
    w4 := r1.d, w5 := r1.a, w6 := r1.b, w7 := r1.c
    w8 := r2.c, w9 := r2.d, w10 := r2.a, w11 := r2.b
    w12 := r3.b, w13 := r3.c, w14 := r3.d, w15 := r3.a }

/-- One Salsa20 double round: a column round followed by a row round. -/
def salsaDoubleRound (s : ChaCha20State) : ChaCha20State :=
  salsaRowRound (salsaColumnRound s)

/-- Exact inverse of one Salsa20 double round on 32-bit states. -/
def salsaDoubleRoundInv (s : ChaCha20State) : ChaCha20State :=
  salsaColumnRoundInv (salsaRowRoundInv s)

/-- `salsaColumnRound` always outputs a 32-bit word state. -/
theorem isWord32State_salsaColumnRound (s : ChaCha20State) :
    IsWord32State (salsaColumnRound s) := by
  have h0 := salsaQuarterRound_lt s.w0 s.w4 s.w8 s.w12
  have h1 := salsaQuarterRound_lt s.w5 s.w9 s.w13 s.w1
  have h2 := salsaQuarterRound_lt s.w10 s.w14 s.w2 s.w6
  have h3 := salsaQuarterRound_lt s.w15 s.w3 s.w7 s.w11
  exact ⟨h0.1, h1.2.2.2, h2.2.2.1, h3.2.1, h0.2.1, h1.1, h2.2.2.2, h3.2.2.1,
    h0.2.2.1, h1.2.1, h2.1, h3.2.2.2, h0.2.2.2, h1.2.2.1, h2.2.1, h3.1⟩

/-- `salsaRowRoundInv` always outputs a 32-bit word state. -/
theorem isWord32State_salsaRowRoundInv (s : ChaCha20State) :
    IsWord32State (salsaRowRoundInv s) := by
  have h0 := salsaQuarterRoundInv_lt s.w0 s.w1 s.w2 s.w3
  have h1 := salsaQuarterRoundInv_lt s.w5 s.w6 s.w7 s.w4
  have h2 := salsaQuarterRoundInv_lt s.w10 s.w11 s.w8 s.w9
  have h3 := salsaQuarterRoundInv_lt s.w15 s.w12 s.w13 s.w14
  exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2, h1.2.2.2, h1.1, h1.2.1, h1.2.2.1,
    h2.2.2.1, h2.2.2.2, h2.1, h2.2.1, h3.2.1, h3.2.2.1, h3.2.2.2, h3.1⟩

/-- Left inverse law for `salsaColumnRound` on 32-bit states. -/
theorem salsaColumnRoundInv_salsaColumnRound {s : ChaCha20State} (hs : IsWord32State s) :
    salsaColumnRoundInv (salsaColumnRound s) = s := by
  have h0 := salsaQuarterRoundInv_salsaQuarterRound hs.hw0 hs.hw4 hs.hw8 hs.hw12
  have h1 := salsaQuarterRoundInv_salsaQuarterRound hs.hw5 hs.hw9 hs.hw13 hs.hw1
  have h2 := salsaQuarterRoundInv_salsaQuarterRound hs.hw10 hs.hw14 hs.hw2 hs.hw6
  have h3 := salsaQuarterRoundInv_salsaQuarterRound hs.hw15 hs.hw3 hs.hw7 hs.hw11
  cases s
  dsimp only [salsaColumnRoundInv, salsaColumnRound] at *
  simp [h0, h1, h2, h3]

/-- Right inverse law for `salsaColumnRound` on 32-bit states. -/
theorem salsaColumnRound_salsaColumnRoundInv {s : ChaCha20State} (hs : IsWord32State s) :
    salsaColumnRound (salsaColumnRoundInv s) = s := by
  have h0 := salsaQuarterRound_salsaQuarterRoundInv hs.hw0 hs.hw4 hs.hw8 hs.hw12
  have h1 := salsaQuarterRound_salsaQuarterRoundInv hs.hw5 hs.hw9 hs.hw13 hs.hw1
  have h2 := salsaQuarterRound_salsaQuarterRoundInv hs.hw10 hs.hw14 hs.hw2 hs.hw6
  have h3 := salsaQuarterRound_salsaQuarterRoundInv hs.hw15 hs.hw3 hs.hw7 hs.hw11
  cases s
  dsimp only [salsaColumnRoundInv, salsaColumnRound] at *
  simp [h0, h1, h2, h3]

/-- Left inverse law for `salsaRowRound` on 32-bit states. -/
theorem salsaRowRoundInv_salsaRowRound {s : ChaCha20State} (hs : IsWord32State s) :
    salsaRowRoundInv (salsaRowRound s) = s := by
  have h0 := salsaQuarterRoundInv_salsaQuarterRound hs.hw0 hs.hw1 hs.hw2 hs.hw3
  have h1 := salsaQuarterRoundInv_salsaQuarterRound hs.hw5 hs.hw6 hs.hw7 hs.hw4
  have h2 := salsaQuarterRoundInv_salsaQuarterRound hs.hw10 hs.hw11 hs.hw8 hs.hw9
  have h3 := salsaQuarterRoundInv_salsaQuarterRound hs.hw15 hs.hw12 hs.hw13 hs.hw14
  cases s
  dsimp only [salsaRowRoundInv, salsaRowRound] at *
  simp [h0, h1, h2, h3]

/-- Right inverse law for `salsaRowRound` on 32-bit states. -/
theorem salsaRowRound_salsaRowRoundInv {s : ChaCha20State} (hs : IsWord32State s) :
    salsaRowRound (salsaRowRoundInv s) = s := by
  have h0 := salsaQuarterRound_salsaQuarterRoundInv hs.hw0 hs.hw1 hs.hw2 hs.hw3
  have h1 := salsaQuarterRound_salsaQuarterRoundInv hs.hw5 hs.hw6 hs.hw7 hs.hw4
  have h2 := salsaQuarterRound_salsaQuarterRoundInv hs.hw10 hs.hw11 hs.hw8 hs.hw9
  have h3 := salsaQuarterRound_salsaQuarterRoundInv hs.hw15 hs.hw12 hs.hw13 hs.hw14
  cases s
  dsimp only [salsaRowRoundInv, salsaRowRound] at *
  simp [h0, h1, h2, h3]

/-- Left inverse law for `salsaDoubleRound` on 32-bit states. -/
theorem salsaDoubleRoundInv_salsaDoubleRound {s : ChaCha20State} (hs : IsWord32State s) :
    salsaDoubleRoundInv (salsaDoubleRound s) = s := by
  rw [salsaDoubleRoundInv, salsaDoubleRound,
    salsaRowRoundInv_salsaRowRound (isWord32State_salsaColumnRound s),
    salsaColumnRoundInv_salsaColumnRound hs]

/-- Right inverse law for `salsaDoubleRound` on 32-bit states. -/
theorem salsaDoubleRound_salsaDoubleRoundInv {s : ChaCha20State} (hs : IsWord32State s) :
    salsaDoubleRound (salsaDoubleRoundInv s) = s := by
  rw [salsaDoubleRound, salsaDoubleRoundInv,
    salsaColumnRound_salsaColumnRoundInv (isWord32State_salsaRowRoundInv s),
    salsaRowRound_salsaRowRoundInv hs]

/-- The RFC 7914 Section 3 Salsa20/8 Core function on 64-byte blocks: 4 double rounds (8 rounds)
followed by componentwise feed-forward addition modulo `2 ^ 32` and little-endian serialization. -/
def salsa20Core8 (input : List Byte) : List Byte :=
  let init := loadStateLE input
  let working := salsaDoubleRound (salsaDoubleRound (salsaDoubleRound (salsaDoubleRound init)))
  serializeState (addState working init)

/-- `salsa20Core8` always returns exactly 64 bytes. -/
@[simp, scoped grind =] theorem length_salsa20Core8 (input : List Byte) :
    (salsa20Core8 input).length = 64 :=
  length_serializeState _

/-! ## Section 2: `scryptBlockMix` (RFC 7914, Section 4) -/

/-- Split a byte list into `count` consecutive chunks of `blockSize` bytes (structurally recursive
in `count`). -/
def splitBlocks (blockSize : ℕ) : ℕ → List Byte → List (List Byte)
  | 0, _ => []
  | n + 1, bs => bs.take blockSize :: splitBlocks blockSize n (bs.drop blockSize)

/-- `splitBlocks blockSize count bs` always produces `count` chunks. -/
@[simp, scoped grind =] theorem length_splitBlocks (blockSize : ℕ) :
    ∀ (count : ℕ) (bs : List Byte), (splitBlocks blockSize count bs).length = count
  | 0, _ => rfl
  | n + 1, bs => by simp [splitBlocks, length_splitBlocks blockSize n]

/-- Every chunk returned by `splitBlocks blockSize count bs` has exact length `blockSize` whenever
`count * blockSize ≤ bs.length`. -/
theorem mem_splitBlocks_length {blockSize : ℕ} :
    ∀ {count : ℕ} {bs : List Byte}, count * blockSize ≤ bs.length →
      ∀ b ∈ splitBlocks blockSize count bs, b.length = blockSize
  | 0, _, _, _, hb => nomatch hb
  | n + 1, bs, hlen, b, hb => by
    simp only [splitBlocks, List.mem_cons] at hb
    rcases hb with rfl | hb'
    · rw [List.length_take]
      have : blockSize ≤ (n + 1) * blockSize := Nat.le_mul_of_pos_left blockSize (Nat.succ_pos n)
      omega
    · refine mem_splitBlocks_length (bs := bs.drop blockSize) ?_ b hb'
      rw [Nat.succ_mul] at hlen
      rw [List.length_drop]
      omega

/-- Extract elements at even indices `0, 2, 4, …`. -/
def evenIndexed {α : Type*} : List α → List α
  | [] => []
  | [a] => [a]
  | a :: _ :: xs => a :: evenIndexed xs

/-- Extract elements at odd indices `1, 3, 5, …`. -/
def oddIndexed {α : Type*} : List α → List α
  | [] => []
  | [_] => []
  | _ :: b :: xs => b :: oddIndexed xs

/-- Every element of `evenIndexed l` belongs to `l`. -/
theorem mem_of_mem_evenIndexed {α : Type*} : ∀ {l : List α} {x : α}, x ∈ evenIndexed l → x ∈ l
  | [], _, hx => nomatch hx
  | [_], _, hx => by simpa [evenIndexed] using hx
  | a :: b :: xs, x, hx => by
    simp only [evenIndexed, List.mem_cons] at hx ⊢
    rcases hx with rfl | hx'
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (mem_of_mem_evenIndexed hx'))

/-- Every element of `oddIndexed l` belongs to `l`. -/
theorem mem_of_mem_oddIndexed {α : Type*} : ∀ {l : List α} {x : α}, x ∈ oddIndexed l → x ∈ l
  | [], _, hx => nomatch hx
  | [_], _, hx => nomatch hx
  | a :: b :: xs, x, hx => by
    simp only [oddIndexed, List.mem_cons] at hx ⊢
    rcases hx with rfl | hx'
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (mem_of_mem_oddIndexed hx'))

/-- The even- and odd-indexed sublists partition the total length of `l`. -/
@[simp, scoped grind =] theorem length_evenIndexed_add_oddIndexed {α : Type*} :
    ∀ l : List α, (evenIndexed l).length + (oddIndexed l).length = l.length
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: xs => by
    simp only [evenIndexed, oddIndexed, List.length_cons]
    have ih := length_evenIndexed_add_oddIndexed xs
    omega

/-- Sequential XOR-and-hash feedback loop of RFC 7914 Section 4 (`BlockMix` Step 2). -/
def blockMixLoop (H : List Byte → List Byte) : List Byte → List (List Byte) → List (List Byte)
  | _, [] => []
  | x, b :: bs =>
    let y := H (xorBytes x b)
    y :: blockMixLoop H y bs

/-- `blockMixLoop` emits one block per input block. -/
@[simp, scoped grind =] theorem length_blockMixLoop (H : List Byte → List Byte) :
    ∀ (x : List Byte) (bs : List (List Byte)), (blockMixLoop H x bs).length = bs.length
  | _, [] => rfl
  | x, b :: bs => by simp [blockMixLoop, length_blockMixLoop H]

/-- Every output block emitted by `blockMixLoop H` is an output of `H`. -/
theorem mem_blockMixLoop_length {H : List Byte → List Byte} {w : ℕ}
    (hH : ∀ input, (H input).length = w) :
    ∀ (x : List Byte) (bs : List (List Byte)) (y : List Byte),
      y ∈ blockMixLoop H x bs → y.length = w
  | _, [], _, hy => nomatch hy
  | x, b :: bs, y, hy => by
    simp only [blockMixLoop, List.mem_cons] at hy
    rcases hy with rfl | hy'
    · exact hH _
    · exact mem_blockMixLoop_length hH _ bs y hy'

/-- Generic `BlockMix` parameterized by a 64-byte hash function `H` (RFC 7914, Section 4). -/
def blockMixWith (H : List Byte → List Byte) (r : ℕ) (B : List Byte) : List Byte :=
  let blocks := splitBlocks 64 (2 * r) B
  let x0 := blocks.getD (2 * r - 1) (List.replicate 64 0)
  let ys := blockMixLoop H x0 blocks
  (evenIndexed ys ++ oddIndexed ys).flatten

/-- `blockMixWith H r B` always returns `128 * r` bytes whenever `H` returns 64-byte outputs. -/
theorem length_blockMixWith {H : List Byte → List Byte}
    (hH : ∀ input, (H input).length = 64) (r : ℕ) (B : List Byte) :
    (blockMixWith H r B).length = 128 * r := by
  unfold blockMixWith
  set blocks := splitBlocks 64 (2 * r) B
  set x0 := blocks.getD (2 * r - 1) (List.replicate 64 0)
  set ys := blockMixLoop H x0 blocks
  have hmem : ∀ y ∈ evenIndexed ys ++ oddIndexed ys, y.length = 64 := by
    intro y hy
    rcases List.mem_append.mp hy with h1 | h2
    · exact mem_blockMixLoop_length hH x0 blocks y (mem_of_mem_evenIndexed h1)
    · exact mem_blockMixLoop_length hH x0 blocks y (mem_of_mem_oddIndexed h2)
  have hmap : (evenIndexed ys ++ oddIndexed ys).map List.length =
      List.replicate (evenIndexed ys ++ oddIndexed ys).length 64 :=
    List.eq_replicate_iff.mpr ⟨by simp, fun _ hn => by
      rcases List.mem_map.mp hn with ⟨y, hy, rfl⟩
      exact hmem y hy⟩
  rw [List.length_flatten, hmap, List.sum_replicate, smul_eq_mul, List.length_append,
    length_evenIndexed_add_oddIndexed]
  simp only [ys, blocks, length_blockMixLoop, length_splitBlocks]
  omega

/-- The RFC 7914 Section 4 `scryptBlockMix` function (`blockMixWith salsa20Core8`). -/
def scryptBlockMix (r : ℕ) (B : List Byte) : List Byte :=
  blockMixWith salsa20Core8 r B

/-- `scryptBlockMix r B` always outputs `128 * r` bytes. -/
@[simp, scoped grind =] theorem length_scryptBlockMix (r : ℕ) (B : List Byte) :
    (scryptBlockMix r B).length = 128 * r :=
  length_blockMixWith length_salsa20Core8 r B

/-! ## Section 3: `scryptROMix` (RFC 7914, Section 5) -/

/-- RFC 7914 Section 5 `Integerify`: interprets the final 64-byte sub-block `B[2 * r - 1]` of a
`128 * r`-byte block `B` as a little-endian unsigned integer. -/
def integerify (r : ℕ) (B : List Byte) : ℕ :=
  bytesToNatLE ((B.drop (64 * (2 * r - 1))).take 64)

/-- Taking `bytesToNatLE` modulo `256 ^ m` depends only on the first `m` bytes. -/
private theorem bytesToNatLE_mod_pow_eq_take :
    ∀ (m : ℕ) (bs : List Byte), bytesToNatLE bs % 256 ^ m = bytesToNatLE (bs.take m)
  | 0, _ => by simp [Nat.mod_one]
  | m + 1, [] => by simp
  | m + 1, b :: bs => by
    have hpow : 256 ^ (m + 1) = 256 * 256 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    have hdiv : bytesToNatLE bs =
        256 ^ m * (bytesToNatLE bs / 256 ^ m) + bytesToNatLE (bs.take m) := by
      rw [← bytesToNatLE_mod_pow_eq_take m bs, Nat.div_add_mod]
    have hsplit : b.val + 256 * bytesToNatLE bs =
        (b.val + 256 * bytesToNatLE (bs.take m)) +
          (256 * 256 ^ m) * (bytesToNatLE bs / 256 ^ m) := by
      conv_lhs => rw [hdiv]
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_left_comm, Nat.add_comm]
    have hlt : b.val + 256 * bytesToNatLE (bs.take m) < 256 * 256 ^ m := by
      have h1 : bytesToNatLE (bs.take m) < 256 ^ m :=
        (bytesToNatLE_lt_pow _).trans_le
          (Nat.pow_le_pow_right (by decide : 1 ≤ 256) (List.length_take_le m bs))
      have h2 := b.isLt
      omega
    rw [List.take_succ_cons, bytesToNatLE_cons, bytesToNatLE_cons, hpow, hsplit,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- For any byte-aligned modulus `256 ^ m`, `integerify r B % 256 ^ m` depends only on the first
`m` bytes of the final 64-byte sub-block `B[2 * r - 1]`. -/
theorem integerify_mod_pow_eq_take (r m : ℕ) (B : List Byte) :
    integerify r B % 256 ^ m = bytesToNatLE (((B.drop (64 * (2 * r - 1))).take 64).take m) :=
  bytesToNatLE_mod_pow_eq_take m _

/-- Phase 1 of `ROMix`: builds the table `[B, H(B), …, H^[N-1](B)]` and final state `H^[N](B)`
in a single `N`-evaluation pass. -/
def romixPhase1 (H : List Byte → List Byte) : ℕ → List Byte → List (List Byte) × List Byte
  | 0, x => ([], x)
  | n + 1, x =>
    let rest := romixPhase1 H n (H x)
    (x :: rest.1, rest.2)

/-- The table `V` produced by Phase 1 has exact length `N`. -/
@[simp, scoped grind =] theorem length_romixPhase1_fst (H : List Byte → List Byte) :
    ∀ (N : ℕ) (B : List Byte), (romixPhase1 H N B).1.length = N
  | 0, _ => rfl
  | n + 1, B => by simp [romixPhase1, length_romixPhase1_fst H n]

/-- Entry `i < N` of the Phase-1 table is `H^[i] B`. -/
@[simp, scoped grind =] theorem romixPhase1_fst_getElem (H : List Byte → List Byte) :
    ∀ {N : ℕ} (B : List Byte) {i : ℕ} (hi : i < (romixPhase1 H N B).1.length),
      (romixPhase1 H N B).1[i] = H^[i] B
  | 0, _, _, hi => absurd hi (by simp)
  | n + 1, B, 0, _ => rfl
  | n + 1, B, i + 1, hi => by
    simp only [romixPhase1, List.getElem_cons_succ, Function.iterate_succ_apply]
    exact romixPhase1_fst_getElem H (H B) (by simpa [romixPhase1] using hi)

/-- The final state returned by Phase 1 is `H^[N] B`. -/
@[simp, scoped grind =] theorem romixPhase1_snd (H : List Byte → List Byte) :
    ∀ (N : ℕ) (B : List Byte), (romixPhase1 H N B).2 = H^[N] B
  | 0, _ => rfl
  | n + 1, B => by
    simp only [romixPhase1, Function.iterate_succ_apply]
    exact romixPhase1_snd H n (H B)

/-- Phase 2 of `ROMix`: performs `k` sequential data-dependent lookups into table `V` of size `N`
via `j = idx X % N`, updating `X ← H(X ⊕ V[j])`. -/
def romixPhase2 (H : List Byte → List Byte) (idx : List Byte → ℕ)
    (V : List (List Byte)) (N : ℕ) : ℕ → List Byte → List Byte
  | 0, x => x
  | k + 1, x =>
    let j := idx x % N
    let vj := V.getD j []
    romixPhase2 H idx V N k (H (xorBytes x vj))

/-- `romixPhase2` outputs a block of length `w` whenever `k > 0` and `H` always outputs length
`w`. -/
theorem length_romixPhase2 {H : List Byte → List Byte} {w : ℕ}
    (hH : ∀ input, (H input).length = w) (idx : List Byte → ℕ)
    (V : List (List Byte)) (N : ℕ) :
    ∀ {k : ℕ}, 0 < k → ∀ (x : List Byte), (romixPhase2 H idx V N k x).length = w
  | 0, hk, _ => absurd hk (Nat.lt_irrefl 0)
  | 1, _, x => by simpa [romixPhase2] using hH _
  | k + 2, _, x => length_romixPhase2 hH idx V N (Nat.succ_pos k) _

/-- Generic `ROMix` parameterized by a hash function `H` and index projection `idx`
(RFC 7914, Section 5). -/
def romixWith (H : List Byte → List Byte) (idx : List Byte → ℕ) (N : ℕ) (B : List Byte) :
    List Byte :=
  let p1 := romixPhase1 H N B
  romixPhase2 H idx p1.1 N N p1.2

/-- `romixWith` outputs a block of length `w` whenever `0 < N` and `H` always outputs length
`w`. -/
theorem length_romixWith {H : List Byte → List Byte} {w : ℕ}
    (hH : ∀ input, (H input).length = w) (idx : List Byte → ℕ) {N : ℕ} (hN : 0 < N)
    (B : List Byte) : (romixWith H idx N B).length = w :=
  length_romixPhase2 hH idx _ N hN _

/-- The RFC 7914 Section 5 `scryptROMix` function. -/
def scryptROMix (r N : ℕ) (B : List Byte) : List Byte :=
  romixWith (scryptBlockMix r) (integerify r) N B

/-- `scryptROMix r N B` outputs exact length `128 * r` whenever `0 < N`. -/
@[simp, scoped grind =] theorem length_scryptROMix (r : ℕ) {N : ℕ} (hN : 0 < N) (B : List Byte) :
    (scryptROMix r N B).length = 128 * r :=
  length_romixWith (length_scryptBlockMix r) (integerify r) hN B

/-! ## Section 4: `PBKDF2-HMAC-SHA256` and `scrypt` (RFC 7914, Sections 2 and 6) -/

/-- Inner XOR-iteration loop for one PBKDF2 block `T_i = U_1 ⊕ U_2 ⊕ … ⊕ U_c`. -/
def pbkdf2BlockIter (prf : List Byte → List Byte → List Byte) (password : List Byte) :
    ℕ → List Byte → List Byte → List Byte
  | 0, _, acc => acc
  | k + 1, uPrev, acc =>
    let uNext := prf password uPrev
    pbkdf2BlockIter prf password k uNext (xorBytes acc uNext)

/-- `pbkdf2BlockIter` preserves the `hLen`-byte block length when `prf` outputs `hLen` bytes. -/
theorem length_pbkdf2BlockIter {prf : List Byte → List Byte → List Byte} {hLen : ℕ}
    (hprf : ∀ key msg, (prf key msg).length = hLen) (password : List Byte) :
    ∀ (k : ℕ) (uPrev acc : List Byte), acc.length = hLen →
      (pbkdf2BlockIter prf password k uPrev acc).length = hLen
  | 0, _, _, hacc => hacc
  | k + 1, uPrev, acc, hacc =>
    length_pbkdf2BlockIter hprf password k (prf password uPrev)
      (xorBytes acc (prf password uPrev))
      (by rw [xorBytes_length, hacc, hprf, min_self])

/-- One PBKDF2 output block `F(P, S, c, blockIdx)` (RFC 2898 Section 5.2), with 1-based
`blockIdx` encoded as 4 big-endian bytes (`INT_32_BE`). -/
def pbkdf2Block (prf : List Byte → List Byte → List Byte) (password salt : List Byte)
    (c blockIdx : ℕ) : List Byte :=
  match c with
  | 0 => []
  | c' + 1 =>
    let u1 := prf password (salt ++ (natToFixedBytesBE 4 blockIdx).toList)
    pbkdf2BlockIter prf password c' u1 u1

/-- Every PBKDF2 block with `0 < c` has exact length `hLen`. -/
theorem length_pbkdf2Block {prf : List Byte → List Byte → List Byte} {hLen : ℕ}
    (hprf : ∀ key msg, (prf key msg).length = hLen) (password salt : List Byte)
    {c : ℕ} (hc : 0 < c) (blockIdx : ℕ) :
    (pbkdf2Block prf password salt c blockIdx).length = hLen := by
  cases c with
  | zero => exact absurd hc (Nat.lt_irrefl 0)
  | succ c' =>
    exact length_pbkdf2BlockIter hprf password c' _ _ (hprf _ _)

/-- Generic PBKDF2 (RFC 2898, Section 5.2) parameterized by PRF `prf` with output width `hLen`. -/
def pbkdf2With (prf : List Byte → List Byte → List Byte) (hLen : ℕ)
    (password salt : List Byte) (c dkLen : ℕ) : List Byte :=
  let numBlocks := dkLen ⌈/⌉ hLen
  let stream := (List.range numBlocks).flatMap fun i =>
    pbkdf2Block prf password salt c (i + 1)
  stream.take dkLen

/-- `pbkdf2With` returns exact length `dkLen` whenever `0 < hLen` and `0 < c`. -/
theorem length_pbkdf2With {prf : List Byte → List Byte → List Byte} {hLen : ℕ}
    (hh : 0 < hLen) (hprf : ∀ key msg, (prf key msg).length = hLen)
    (password salt : List Byte) {c : ℕ} (hc : 0 < c) (dkLen : ℕ) :
    (pbkdf2With prf hLen password salt c dkLen).length = dkLen := by
  unfold pbkdf2With
  rw [List.length_take]
  have hstream :
      ((List.range (dkLen ⌈/⌉ hLen)).flatMap fun i =>
        pbkdf2Block prf password salt c (i + 1)).length = (dkLen ⌈/⌉ hLen) * hLen := by
    rw [List.length_flatMap]
    have hmap : ((List.range (dkLen ⌈/⌉ hLen)).map fun i =>
        (pbkdf2Block prf password salt c (i + 1)).length) =
        List.replicate (dkLen ⌈/⌉ hLen) hLen :=
      List.eq_replicate_iff.mpr ⟨by simp, fun _ hn => by
        rcases List.mem_map.mp hn with ⟨i, -, rfl⟩
        exact length_pbkdf2Block hprf password salt hc (i + 1)⟩
    rw [hmap, List.sum_replicate, smul_eq_mul]
  rw [hstream]
  exact Nat.min_eq_left (Nat.le_ceilDiv_mul hh)

/-- Prefix consistency of `pbkdf2With`: requesting `shorter ≤ longer` bytes yields the exact
`shorter`-byte prefix of the longer output. -/
theorem take_pbkdf2With {prf : List Byte → List Byte → List Byte} {hLen : ℕ}
    (hh : 0 < hLen) (hprf : ∀ key msg, (prf key msg).length = hLen)
    (password salt : List Byte) {c : ℕ} (hc : 0 < c) {shorter longer : ℕ}
    (hle : shorter ≤ longer) :
    (pbkdf2With prf hLen password salt c longer).take shorter =
      pbkdf2With prf hLen password salt c shorter := by
  unfold pbkdf2With
  rw [List.take_take, Nat.min_eq_left hle]
  have hblocks : shorter ⌈/⌉ hLen ≤ longer ⌈/⌉ hLen :=
    (Nat.ceilDiv_le_iff hh).2 (hle.trans (Nat.le_ceilDiv_mul hh))
  obtain ⟨extra, hextra⟩ := Nat.exists_eq_add_of_le hblocks
  rw [hextra, List.range_add, List.flatMap_append]
  have hpref_len :
      shorter ≤ ((List.range (shorter ⌈/⌉ hLen)).flatMap fun i =>
        pbkdf2Block prf password salt c (i + 1)).length := by
    rw [List.length_flatMap]
    have hmap : ((List.range (shorter ⌈/⌉ hLen)).map fun i =>
        (pbkdf2Block prf password salt c (i + 1)).length) =
        List.replicate (shorter ⌈/⌉ hLen) hLen :=
      List.eq_replicate_iff.mpr ⟨by simp, fun _ hn => by
        rcases List.mem_map.mp hn with ⟨i, -, rfl⟩
        exact length_pbkdf2Block hprf password salt hc (i + 1)⟩
    rw [hmap, List.sum_replicate, smul_eq_mul]
    exact Nat.le_ceilDiv_mul hh
  exact List.take_append_of_le_length hpref_len

/-- `PBKDF2-HMAC-SHA-256` built directly atop `Cslib.Crypto.HMAC.hmacSHA256Bytes`
(RFC 7914, Section 6). -/
def pbkdf2HMACSHA256 (password salt : List Byte) (c dkLen : ℕ) : List Byte :=
  pbkdf2With hmacSHA256Bytes 32 password salt c dkLen

/-- `pbkdf2HMACSHA256` always outputs `dkLen` bytes when `0 < c`. -/
@[simp, scoped grind =] theorem length_pbkdf2HMACSHA256 (password salt : List Byte)
    {c : ℕ} (hc : 0 < c) (dkLen : ℕ) :
    (pbkdf2HMACSHA256 password salt c dkLen).length = dkLen :=
  length_pbkdf2With (by decide) length_hmacSHA256Bytes password salt hc dkLen

/-- Prefix consistency of `pbkdf2HMACSHA256`. -/
theorem take_pbkdf2HMACSHA256 (password salt : List Byte) {c : ℕ} (hc : 0 < c)
    {shorter longer : ℕ} (hle : shorter ≤ longer) :
    (pbkdf2HMACSHA256 password salt c longer).take shorter =
      pbkdf2HMACSHA256 password salt c shorter :=
  take_pbkdf2With (by decide) length_hmacSHA256Bytes password salt hc hle

/-- RFC 7914 Sections 2 and 6 parameter validity predicate: `N > 1` is a power of `2` strictly
below `2 ^ (16 * r)`, `r, p, dkLen > 0`, and `p * (128 * r)` and `dkLen` fit within the
PBKDF2-HMAC-SHA-256 32-bit block-counter domain `(2 ^ 32 - 1) * 32`. -/
def ValidScryptParams (N r p dkLen : ℕ) : Prop :=
  1 < N ∧ (∃ k, N = 2 ^ k) ∧ N < 2 ^ (16 * r) ∧ 0 < r ∧ 0 < p ∧
    p * (128 * r) ≤ (2 ^ 32 - 1) * 32 ∧ 0 < dkLen ∧ dkLen ≤ (2 ^ 32 - 1) * 32

/-- The RFC 7914 Section 6 `scrypt` password-based key derivation function. -/
def scrypt (password salt : List Byte) (N r p dkLen : ℕ) : List Byte :=
  let blockLen := 128 * r
  let initBytes := pbkdf2HMACSHA256 password salt 1 (p * blockLen)
  let blocks := splitBlocks blockLen p initBytes
  let mixed := (blocks.map (scryptROMix r N)).flatten
  pbkdf2HMACSHA256 password mixed 1 dkLen

/-- `scrypt` always outputs a derived key of exact length `dkLen`. -/
@[simp, scoped grind =] theorem length_scrypt (password salt : List Byte) (N r p dkLen : ℕ) :
    (scrypt password salt N r p dkLen).length = dkLen :=
  length_pbkdf2HMACSHA256 password _ (by decide) dkLen

end Cslib.Crypto.Protocols.Scrypt
