/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.ByteString
public import CslibFrontier.Crypto.Primitives.ByteString.Xor

/-!
# ChaCha20 stream cipher (RFC 8439)

This module formalizes the IETF ChaCha20 block function and stream cipher from [RFC8439],
Sections 2.1–2.4, over `Cslib.Crypto.Byte` and `Cslib.Crypto.FixedBytes`.

The 16-word internal state is represented as the flat structure
`Cslib.Crypto.ChaCha20.ChaCha20State` with 32-bit words stored in `ℕ` modulo `2 ^ 32`, and
multi-block keystream generation (`Cslib.Crypto.ChaCha20.chacha20Keystream`) is defined by
structural recursion over the block count and XORed with `Cslib.Crypto.xorBytes` so that kernel
`decide` reduces concrete RFC 8439 evaluations directly without well-founded recursion overhead.

As a deliberate model boundary, this module is a total executable byte-level specification of
[RFC8439], Sections 2.1–2.4 (reducing the `ℕ` block counter modulo `2 ^ 32` when initializing the
state); it does not model constant-time execution, machine cost, or a computational PRF/CPA
security proof.

## Main definitions

* `Cslib.Crypto.ChaCha20.QuarterRoundWords`: four 32-bit words output by a quarter round.
* `Cslib.Crypto.ChaCha20.ChaCha20State`: the 16-word (4 × 4) ChaCha20 matrix state.
* `Cslib.Crypto.ChaCha20.quarterRound`: the RFC 8439 Section 2.1 quarter round.
* `Cslib.Crypto.ChaCha20.innerBlock`: one double round (four column and four diagonal quarter
  rounds; RFC 8439 Section 2.3.1).
* `Cslib.Crypto.ChaCha20.chacha20Block`: the 20-round ChaCha20 block function producing 64
  little-endian keystream bytes (RFC 8439 Section 2.3).
* `Cslib.Crypto.ChaCha20.chacha20Keystream`: structurally recursive multi-block ChaCha20 keystream
  generator.
* `Cslib.Crypto.ChaCha20.chacha20Encrypt`: the RFC 8439 Section 2.4 stream-XOR encryption and
  decryption function.

## Main results

* `Cslib.Crypto.ChaCha20.length_chacha20Block`: every ChaCha20 keystream block has length `64`.
* `Cslib.Crypto.ChaCha20.length_chacha20Encrypt`: ChaCha20 encryption preserves message length.
* `Cslib.Crypto.ChaCha20.chacha20Encrypt_involutive`: applying `chacha20Encrypt` twice with the
  same key, initial counter, and nonce recovers the original plaintext byte list.
* `Cslib.Crypto.ChaCha20.chacha20Encrypt_append_of_mod_eq_zero`: encryption splits across any
  64-byte-aligned prefix by advancing the block counter.

## References

* [Y. Nir and A. Langley, *ChaCha20 and Poly1305 for IETF Protocols*, RFC 8439, June 2018][RFC8439],
  Sections 2.1–2.4.
-/

@[expose] public section

namespace Cslib.Crypto.ChaCha20

open Cslib.Crypto

/-- The four 32-bit words returned by a single ChaCha20 quarter round. -/
@[ext]
structure QuarterRoundWords where
  /-- First word `a`. -/
  a : ℕ
  /-- Second word `b`. -/
  b : ℕ
  /-- Third word `c`. -/
  c : ℕ
  /-- Fourth word `d`. -/
  d : ℕ
  deriving DecidableEq, Repr

/-- The 16-word ChaCha20 4 × 4 matrix state in row-major index order `w0` through `w15`. -/
@[ext]
structure ChaCha20State where
  /-- Word 0 (row 0, column 0; constant `"expa"`). -/
  w0 : ℕ
  /-- Word 1 (row 0, column 1; constant `"nd 3"`). -/
  w1 : ℕ
  /-- Word 2 (row 0, column 2; constant `"2-by"`). -/
  w2 : ℕ
  /-- Word 3 (row 0, column 3; constant `"te k"`). -/
  w3 : ℕ
  /-- Word 4 (key word 0). -/
  w4 : ℕ
  /-- Word 5 (key word 1). -/
  w5 : ℕ
  /-- Word 6 (key word 2). -/
  w6 : ℕ
  /-- Word 7 (key word 3). -/
  w7 : ℕ
  /-- Word 8 (key word 4). -/
  w8 : ℕ
  /-- Word 9 (key word 5). -/
  w9 : ℕ
  /-- Word 10 (key word 6). -/
  w10 : ℕ
  /-- Word 11 (key word 7). -/
  w11 : ℕ
  /-- Word 12 (32-bit block counter). -/
  w12 : ℕ
  /-- Word 13 (nonce word 0). -/
  w13 : ℕ
  /-- Word 14 (nonce word 1). -/
  w14 : ℕ
  /-- Word 15 (nonce word 2). -/
  w15 : ℕ
  deriving DecidableEq, Repr

/-- 32-bit circular left rotation by `k` bits (`0 < k < 32`) on the low 32 bits of `x`. -/
def rotl32 (x k : ℕ) : ℕ :=
  let v := x % 0x100000000
  ((v <<< k) % 0x100000000) ||| (v >>> (32 - k))

/-- `rotl32 x k` always fits in 32 bits. -/
theorem rotl32_lt (x k : ℕ) : rotl32 x k < 2 ^ 32 := by
  unfold rotl32
  have h1 : ((x % 0x100000000) <<< k) % 0x100000000 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have h2 : (x % 0x100000000) >>> (32 - k) < 2 ^ 32 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (by decide))
  exact Nat.or_lt_two_pow h1 h2

scoped grind_pattern rotl32_lt => rotl32 x k

/-- The RFC 8439 Section 2.1 ChaCha20 quarter round on four 32-bit words. -/
def quarterRound (a b c d : ℕ) : QuarterRoundWords :=
  let a := a % 0x100000000
  let b := b % 0x100000000
  let c := c % 0x100000000
  let d := d % 0x100000000
  let a := (a + b) % 0x100000000
  let d := rotl32 (d ^^^ a) 16
  let c := (c + d) % 0x100000000
  let b := rotl32 (b ^^^ c) 12
  let a := (a + b) % 0x100000000
  let d := rotl32 (d ^^^ a) 8
  let c := (c + d) % 0x100000000
  let b := rotl32 (b ^^^ c) 7
  { a, b, c, d }

/-- One ChaCha20 inner block (two rounds: four column quarter rounds followed by four diagonal
quarter rounds; RFC 8439 Section 2.3.1). -/
def innerBlock (s : ChaCha20State) : ChaCha20State :=
  let c0 := quarterRound s.w0 s.w4 s.w8 s.w12
  let c1 := quarterRound s.w1 s.w5 s.w9 s.w13
  let c2 := quarterRound s.w2 s.w6 s.w10 s.w14
  let c3 := quarterRound s.w3 s.w7 s.w11 s.w15
  let d0 := quarterRound c0.a c1.b c2.c c3.d
  let d1 := quarterRound c1.a c2.b c3.c c0.d
  let d2 := quarterRound c2.a c3.b c0.c c1.d
  let d3 := quarterRound c3.a c0.b c1.c c2.d
  { w0 := d0.a, w1 := d1.a, w2 := d2.a, w3 := d3.a
    w4 := d3.b, w5 := d0.b, w6 := d1.b, w7 := d2.b
    w8 := d2.c, w9 := d3.c, w10 := d0.c, w11 := d1.c
    w12 := d1.d, w13 := d2.d, w14 := d3.d, w15 := d0.d }

/-- Apply `innerBlock` `n` times (10 iterations yield the 20 ChaCha20 rounds). -/
def iterInnerBlock : ℕ → ChaCha20State → ChaCha20State
  | 0, s => s
  | n + 1, s => iterInnerBlock n (innerBlock s)

/-- Componentwise addition modulo `2 ^ 32` of two ChaCha20 states. -/
def addState (s t : ChaCha20State) : ChaCha20State :=
  { w0 := (s.w0 + t.w0) % 0x100000000
    w1 := (s.w1 + t.w1) % 0x100000000
    w2 := (s.w2 + t.w2) % 0x100000000
    w3 := (s.w3 + t.w3) % 0x100000000
    w4 := (s.w4 + t.w4) % 0x100000000
    w5 := (s.w5 + t.w5) % 0x100000000
    w6 := (s.w6 + t.w6) % 0x100000000
    w7 := (s.w7 + t.w7) % 0x100000000
    w8 := (s.w8 + t.w8) % 0x100000000
    w9 := (s.w9 + t.w9) % 0x100000000
    w10 := (s.w10 + t.w10) % 0x100000000
    w11 := (s.w11 + t.w11) % 0x100000000
    w12 := (s.w12 + t.w12) % 0x100000000
    w13 := (s.w13 + t.w13) % 0x100000000
    w14 := (s.w14 + t.w14) % 0x100000000
    w15 := (s.w15 + t.w15) % 0x100000000 }

/-- Decode four little-endian bytes as a 32-bit unsigned integer. -/
def loadLE32 (b0 b1 b2 b3 : Byte) : ℕ :=
  b0.val + 256 * (b1.val + 256 * (b2.val + 256 * b3.val))

/-- Encode the low 32 bits of `x` as four little-endian bytes. -/
def storeLE32 (x : ℕ) : List Byte :=
  [⟨x % 256, Nat.mod_lt _ (by decide)⟩,
   ⟨(x / 256) % 256, Nat.mod_lt _ (by decide)⟩,
   ⟨(x / 65536) % 256, Nat.mod_lt _ (by decide)⟩,
   ⟨(x / 16777216) % 256, Nat.mod_lt _ (by decide)⟩]

/-- Construct the initial 16-word ChaCha20 state from a 32-byte key, 32-bit block counter, and
12-byte nonce (RFC 8439 Section 2.3). -/
def initState (key : FixedBytes 32) (counter : ℕ) (nonce : FixedBytes 12) : ChaCha20State :=
  { w0 := 0x61707865
    w1 := 0x3320646e
    w2 := 0x79622d32
    w3 := 0x6b206574
    w4 := loadLE32 (key ⟨0, by decide⟩) (key ⟨1, by decide⟩)
      (key ⟨2, by decide⟩) (key ⟨3, by decide⟩)
    w5 := loadLE32 (key ⟨4, by decide⟩) (key ⟨5, by decide⟩)
      (key ⟨6, by decide⟩) (key ⟨7, by decide⟩)
    w6 := loadLE32 (key ⟨8, by decide⟩) (key ⟨9, by decide⟩)
      (key ⟨10, by decide⟩) (key ⟨11, by decide⟩)
    w7 := loadLE32 (key ⟨12, by decide⟩) (key ⟨13, by decide⟩)
      (key ⟨14, by decide⟩) (key ⟨15, by decide⟩)
    w8 := loadLE32 (key ⟨16, by decide⟩) (key ⟨17, by decide⟩)
      (key ⟨18, by decide⟩) (key ⟨19, by decide⟩)
    w9 := loadLE32 (key ⟨20, by decide⟩) (key ⟨21, by decide⟩)
      (key ⟨22, by decide⟩) (key ⟨23, by decide⟩)
    w10 := loadLE32 (key ⟨24, by decide⟩) (key ⟨25, by decide⟩)
      (key ⟨26, by decide⟩) (key ⟨27, by decide⟩)
    w11 := loadLE32 (key ⟨28, by decide⟩) (key ⟨29, by decide⟩)
      (key ⟨30, by decide⟩) (key ⟨31, by decide⟩)
    w12 := counter % 0x100000000
    w13 := loadLE32 (nonce ⟨0, by decide⟩) (nonce ⟨1, by decide⟩)
      (nonce ⟨2, by decide⟩) (nonce ⟨3, by decide⟩)
    w14 := loadLE32 (nonce ⟨4, by decide⟩) (nonce ⟨5, by decide⟩)
      (nonce ⟨6, by decide⟩) (nonce ⟨7, by decide⟩)
    w15 := loadLE32 (nonce ⟨8, by decide⟩) (nonce ⟨9, by decide⟩)
      (nonce ⟨10, by decide⟩) (nonce ⟨11, by decide⟩) }

/-- Serialize a 16-word ChaCha20 state as 64 little-endian bytes (RFC 8439 Section 2.3). -/
def serializeState (s : ChaCha20State) : List Byte :=
  storeLE32 s.w0 ++ storeLE32 s.w1 ++ storeLE32 s.w2 ++ storeLE32 s.w3 ++
    storeLE32 s.w4 ++ storeLE32 s.w5 ++ storeLE32 s.w6 ++ storeLE32 s.w7 ++
    storeLE32 s.w8 ++ storeLE32 s.w9 ++ storeLE32 s.w10 ++ storeLE32 s.w11 ++
    storeLE32 s.w12 ++ storeLE32 s.w13 ++ storeLE32 s.w14 ++ storeLE32 s.w15

/-- Serializing any ChaCha20 state always yields exactly 64 bytes. -/
@[simp, scoped grind =] theorem length_serializeState (s : ChaCha20State) :
    (serializeState s).length = 64 := by
  simp [serializeState, storeLE32]

/-- The RFC 8439 Section 2.3 ChaCha20 block function: 20 rounds (10 double rounds), addition with
the initial state modulo `2 ^ 32`, and little-endian 64-byte serialization. -/
def chacha20Block (key : FixedBytes 32) (counter : ℕ) (nonce : FixedBytes 12) : List Byte :=
  let init := initState key counter nonce
  let working := iterInnerBlock 10 init
  serializeState (addState working init)

/-- Every ChaCha20 keystream block has exact length 64 bytes. -/
@[simp, scoped grind =] theorem length_chacha20Block (key : FixedBytes 32) (counter : ℕ)
    (nonce : FixedBytes 12) : (chacha20Block key counter nonce).length = 64 :=
  length_serializeState _

/-- `chacha20Block` depends on the block counter only modulo `2 ^ 32`. -/
@[simp, scoped grind =] theorem chacha20Block_mod_counter (key : FixedBytes 32) (counter : ℕ)
    (nonce : FixedBytes 12) :
    chacha20Block key (counter % 2 ^ 32) nonce = chacha20Block key counter nonce := by
  simp [chacha20Block, initState]

/-- Generate `blocks` consecutive 64-byte ChaCha20 keystream blocks starting at `counter`. -/
def chacha20Keystream (key : FixedBytes 32) (nonce : FixedBytes 12) : ℕ → ℕ → List Byte
  | 0, _ => []
  | n + 1, counter => chacha20Block key counter nonce ++ chacha20Keystream key nonce n (counter + 1)

/-- `chacha20Keystream` emits `64 * blocks` bytes. -/
@[simp, scoped grind =] theorem length_chacha20Keystream (key : FixedBytes 32)
    (nonce : FixedBytes 12) :
    ∀ (blocks counter : ℕ), (chacha20Keystream key nonce blocks counter).length = 64 * blocks
  | 0, _ => rfl
  | n + 1, counter => by
    simp only [chacha20Keystream, List.length_append, length_chacha20Block,
      length_chacha20Keystream key nonce n (counter + 1)]
    omega

/-- Splitting a keystream across `m + n` blocks advances the block counter by `m`. -/
theorem chacha20Keystream_add (key : FixedBytes 32) (nonce : FixedBytes 12) :
    ∀ (m n counter : ℕ),
      chacha20Keystream key nonce (m + n) counter =
        chacha20Keystream key nonce m counter ++ chacha20Keystream key nonce n (counter + m)
  | 0, _, _ => by simp [chacha20Keystream]
  | m + 1, n, counter => by
    rw [Nat.add_right_comm]
    simp only [chacha20Keystream, List.append_assoc,
      chacha20Keystream_add key nonce m n (counter + 1)]
    rw [show counter + 1 + m = counter + (m + 1) by omega]

/-- The RFC 8439 Section 2.4 ChaCha20 encryption (and decryption) function: XORs `plaintext` with
the keystream generated from `key`, starting block `counter`, and `nonce`. -/
def chacha20Encrypt (key : FixedBytes 32) (counter : ℕ) (nonce : FixedBytes 12)
    (plaintext : List Byte) : List Byte :=
  xorBytes plaintext (chacha20Keystream key nonce ((plaintext.length + 63) / 64) counter)

/-- Encrypting the empty byte list yields the empty byte list. -/
@[simp, scoped grind =] theorem chacha20Encrypt_nil (key : FixedBytes 32) (counter : ℕ)
    (nonce : FixedBytes 12) : chacha20Encrypt key counter nonce [] = [] := rfl

/-- ChaCha20 encryption preserves the length of the byte list. -/
@[simp, scoped grind =] theorem length_chacha20Encrypt (key : FixedBytes 32) (counter : ℕ)
    (nonce : FixedBytes 12) (plaintext : List Byte) :
    (chacha20Encrypt key counter nonce plaintext).length = plaintext.length := by
  simp only [chacha20Encrypt, xorBytes_length, length_chacha20Keystream]
  omega

/-- **ChaCha20 encryption is an involution**: encrypting twice with the same key, initial counter,
and nonce recovers the original plaintext. -/
@[simp, scoped grind =] theorem chacha20Encrypt_involutive (key : FixedBytes 32) (counter : ℕ)
    (nonce : FixedBytes 12) (plaintext : List Byte) :
    chacha20Encrypt key counter nonce (chacha20Encrypt key counter nonce plaintext) =
      plaintext := by
  unfold chacha20Encrypt
  have hlen : (xorBytes plaintext
      (chacha20Keystream key nonce ((plaintext.length + 63) / 64) counter)).length =
      plaintext.length := by
    simp only [xorBytes_length, length_chacha20Keystream]
    omega
  rw [hlen]
  exact xorBytes_cancel_right (by rw [length_chacha20Keystream]; omega)

/-- On messages of at most one 64-byte block, `chacha20Encrypt` XORs directly with the single
keystream block `chacha20Block key counter nonce`. -/
@[scoped grind =] theorem chacha20Encrypt_eq_xorBytes_of_length_le (key : FixedBytes 32)
    (counter : ℕ) (nonce : FixedBytes 12) {plaintext : List Byte} (h : plaintext.length ≤ 64) :
    chacha20Encrypt key counter nonce plaintext =
      xorBytes plaintext (chacha20Block key counter nonce) := by
  cases plaintext with
  | nil => rfl
  | cons b bs =>
    have hfuel : ((b :: bs).length + 63) / 64 = 1 := by
      simp only [List.length_cons] at h ⊢
      omega
    unfold chacha20Encrypt
    rw [hfuel]
    simp [chacha20Keystream]

/-- **Block-aligned chunking law**: encrypting a concatenation whose prefix is a multiple of 64
bytes equals encrypting the prefix at `counter` followed by encrypting the suffix at
`counter + prefixBytes.length / 64`. -/
@[scoped grind =] theorem chacha20Encrypt_append_of_mod_eq_zero (key : FixedBytes 32)
    (counter : ℕ) (nonce : FixedBytes 12) {prefixBytes suffixBytes : List Byte}
    (hmod : prefixBytes.length % 64 = 0) :
    chacha20Encrypt key counter nonce (prefixBytes ++ suffixBytes) =
      chacha20Encrypt key counter nonce prefixBytes ++
        chacha20Encrypt key (counter + prefixBytes.length / 64) nonce suffixBytes := by
  set k := prefixBytes.length / 64
  have hlen : prefixBytes.length = 64 * k := by omega
  have hfuel_p : (prefixBytes.length + 63) / 64 = k := by omega
  have hfuel_all : ((prefixBytes ++ suffixBytes).length + 63) / 64 =
      k + (suffixBytes.length + 63) / 64 := by
    simp only [List.length_append]
    omega
  unfold chacha20Encrypt
  rw [hfuel_all, hfuel_p, chacha20Keystream_add]
  exact xorBytes_append suffixBytes
    (chacha20Keystream key nonce ((suffixBytes.length + 63) / 64) (counter + k))
    (by rw [length_chacha20Keystream, hlen])

/-- RFC 8439 Section 2.1.1 quarter-round test vector. -/
private example :
    quarterRound 0x11111111 0x01020304 0x9b8d6f43 0x01234567 =
      { a := 0xea2a92f4, b := 0xcb1cf8ce, c := 0x4581472e, d := 0x5881c4bb } := by
  decide

end Cslib.Crypto.ChaCha20
