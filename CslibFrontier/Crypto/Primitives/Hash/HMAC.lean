/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Hash.SHA2

/-!
# HMAC with SHA-256 and SHA-512

This module transcribes the keyed-hash message authentication code of FIPS 198-1 (July 2008)
[NISTFIPS1981], instantiated with the SHA-256 and SHA-512 functions of
`CslibFrontier.Crypto.Primitives.Hash.SHA2`. With `B` the block size of the hash in bytes (64 for
SHA-256 and 128 for SHA-512), the source reads as follows.

* Section 2.3: `ipad` is the byte `0x36` repeated `B` times, and `opad` is the byte `0x5c`
  repeated `B` times.
* Section 3 and Table 1, steps 1--3: the `B`-byte key `K0` is the key itself when it has `B`
  bytes, the key followed by zero bytes when it is shorter, and the digest of the key followed
  by zero bytes when it is longer.
* Section 4 and Table 1, steps 4--9: the result is
  `H((K0 xor opad) || H((K0 xor ipad) || text))`.

`hmacSHA256` and `hmacSHA512` return the full 32-byte or 64-byte digest, and `hmacSHA256Bytes` /
`hmacSHA512Bytes` return the exact same digests as byte lists with a single evaluation of the
outer hash. Section 5 of the source, on truncation, is not transcribed: an application that
prescribes truncation applies it to the result.

The functions are total, as the SHA-2 functions are. The source's computation is defined when its
hash inputs are inside the SHA-2 message-length domain, fewer than `2^61` bytes for SHA-256 and
fewer than `2^125` bytes for SHA-512. That is two conditions: a key longer than `B` bytes, which
is hashed, is inside the domain, and so is the inner hash input of `B + text.length` bytes. The
second is the bound of Section 2.3 on the text, fewer than `2^B - 8B` bits. On such inputs the
functions are the source's HMAC. On all others they are the same expression over the total SHA-2
functions, which write the bit length of their input modulo `2^64` or `2^128` into the padding.

The first property beyond the transcription is the zero-padding rule of Table 1, step 3, proved
as a law of the final functions: appending zero bytes to a key does not change the result while
the extended key still fits in one block, including when it fills the block exactly. Nothing else
is proved about these functions. In particular there is no proof of agreement with an independent
model of FIPS 198-1, and no statement that HMAC is a pseudorandom function or a secure message
authentication code. The definitions are executable specifications, not constant-time or
machine-costed implementations.

The test module `CslibFrontierTests.Crypto.HMACMGF1` evaluates both functions on test cases 1 and
6 of RFC 4231, Sections 4.2 and 4.7 [RFC4231] (a 20-byte key and a 131-byte key), and on a key of
exactly one block for each hash.

## Main definitions

* `Cslib.Crypto.HMAC.hmacSHA256`, `hmacSHA512`: full-length SHA-2 HMAC functions.
* `Cslib.Crypto.HMAC.hmacSHA256Bytes`, `hmacSHA512Bytes`: the same digests as byte lists.

## Main results

* `Cslib.Crypto.HMAC.hmacSHA256Bytes_eq_toList`, `hmacSHA512Bytes_eq_toList`: `hmacSHA256Bytes`
  and `hmacSHA512Bytes` agree with `(hmacSHA256 _ _).toList` and `(hmacSHA512 _ _).toList`.
* `Cslib.Crypto.HMAC.length_hmacSHA256Bytes`, `length_hmacSHA512Bytes`: byte-list tag lengths.
* `Cslib.Crypto.HMAC.hmacSHA256_append_zeros`, `hmacSHA512_append_zeros`: adding zero bytes
  to a key that remains at most one hash block does not change HMAC.

## References

* [National Institute of Standards and Technology, *The Keyed-Hash Message Authentication Code
  (HMAC)*, FIPS PUB 198-1, July 2008][NISTFIPS1981], Sections 2.3, 3 and 4 and Table 1.
* [M. Nystrom, *Identifiers and Test Vectors for HMAC-SHA-224, HMAC-SHA-256, HMAC-SHA-384, and
  HMAC-SHA-512*, RFC 4231, December 2005][RFC4231], Sections 4.2 and 4.7.
-/

@[expose] public section

namespace Cslib.Crypto.HMAC

open Cslib.Crypto

namespace Internal

/-- The `blockBytes`-byte key block `K0` of FIPS 198-1, Table 1, steps 1--3: hash keys longer than
one block, then pad with zero bytes to one full block. -/
def keyBlockList (hash : List Byte → List Byte) (blockBytes : ℕ) (key : List Byte) :
    List Byte :=
  let km := if blockBytes < key.length then hash key else key
  km ++ List.replicate (blockBytes - km.length) 0

/-- Compute `(K0 xor 0x36, K0 xor 0x5c)` in a single pass over the padded key block. -/
def xorBothPads : List Byte → List Byte × List Byte
  | [] => ([], [])
  | b :: bs =>
    let (ip, op) := xorBothPads bs
    (⟨b.val ^^^ 0x36, Nat.xor_lt_two_pow b.isLt (by decide)⟩ :: ip,
      ⟨b.val ^^^ 0x5c, Nat.xor_lt_two_pow b.isLt (by decide)⟩ :: op)

/-- The outer hash input `(K0 xor 0x5c) || hash ((K0 xor 0x36) || text)`. -/
def hmacOuterInput (hash : List Byte → List Byte) (blockBytes : ℕ)
    (key text : List Byte) : List Byte :=
  let (innerPad, outerPad) := xorBothPads (keyBlockList hash blockBytes key)
  outerPad ++ hash (innerPad ++ text)

end Internal

/-- HMAC of FIPS 198-1 with SHA-256, returning all 32 digest bytes as a byte list. -/
def hmacSHA256Bytes (key text : List Byte) : List Byte :=
  SHA2.sha256Bytes (Internal.hmacOuterInput SHA2.sha256Bytes 64 key text)

/-- HMAC of FIPS 198-1 with SHA-512, returning all 64 digest bytes as a byte list. -/
def hmacSHA512Bytes (key text : List Byte) : List Byte :=
  SHA2.sha512Bytes (Internal.hmacOuterInput SHA2.sha512Bytes 128 key text)

/-- HMAC of FIPS 198-1 with SHA-256, returning all 32 digest bytes. This is the source's function
when both hash inputs that depend on the arguments are inside the SHA-256 domain
`SHA2.ValidSHA256Input`: a key longer than 64 bytes, which is hashed, has `key.length < 2^61`, and
the inner hash input has `64 + text.length < 2^61`. On all other inputs it is the same expression
over the total `SHA2.sha256`, which writes the bit length of its input modulo `2^64` into the
padding. The key digest and the inner digest are the byte lists `SHA2.sha256Bytes`, which are the
bytes of `SHA2.sha256` (`SHA2.sha256Bytes_eq_toList`). -/
def hmacSHA256 (key text : List Byte) : FixedBytes 32 :=
  SHA2.sha256 (Internal.hmacOuterInput SHA2.sha256Bytes 64 key text)

/-- HMAC of FIPS 198-1 with SHA-512, returning all 64 digest bytes. This is the source's function
when both hash inputs that depend on the arguments are inside the SHA-512 domain
`SHA2.ValidSHA512Input`: a key longer than 128 bytes, which is hashed, has `key.length < 2^125`,
and the inner hash input has `128 + text.length < 2^125`. On all other inputs it is the same
expression over the total `SHA2.sha512`, which writes the bit length of its input modulo `2^128`
into the padding. The key digest and the inner digest are the byte lists `SHA2.sha512Bytes`, which
are the bytes of `SHA2.sha512` (`SHA2.sha512Bytes_eq_toList`). -/
def hmacSHA512 (key text : List Byte) : FixedBytes 64 :=
  SHA2.sha512 (Internal.hmacOuterInput SHA2.sha512Bytes 128 key text)

/-- `hmacSHA256Bytes` lists the bytes of `hmacSHA256`. -/
theorem hmacSHA256Bytes_eq_toList (key text : List Byte) :
    hmacSHA256Bytes key text = (hmacSHA256 key text).toList :=
  SHA2.sha256Bytes_eq_toList _

/-- `hmacSHA512Bytes` lists the bytes of `hmacSHA512`. -/
theorem hmacSHA512Bytes_eq_toList (key text : List Byte) :
    hmacSHA512Bytes key text = (hmacSHA512 key text).toList :=
  SHA2.sha512Bytes_eq_toList _

/-- `hmacSHA256Bytes` always returns 32 bytes. -/
@[simp, scoped grind =] theorem length_hmacSHA256Bytes (key text : List Byte) :
    (hmacSHA256Bytes key text).length = 32 :=
  SHA2.length_sha256Bytes _

/-- `hmacSHA512Bytes` always returns 64 bytes. -/
@[simp, scoped grind =] theorem length_hmacSHA512Bytes (key text : List Byte) :
    (hmacSHA512Bytes key text).length = 64 :=
  SHA2.length_sha512Bytes _

/-- Zero bytes appended to a key that still fits in one block do not change `K0`. -/
private theorem keyBlockList_append_zeros (hash : List Byte → List Byte)
    {blockBytes : ℕ} (key : List Byte) (padding : ℕ) (h : key.length + padding ≤ blockBytes) :
    Internal.keyBlockList hash blockBytes (key ++ List.replicate padding 0) =
      Internal.keyBlockList hash blockBytes key := by
  have hkey : ¬ blockBytes < key.length := by omega
  have hextended : ¬ blockBytes < (key ++ List.replicate padding 0).length := by simp; omega
  dsimp only [Internal.keyBlockList]
  rw [ite_eq_right hextended, ite_eq_right hkey, List.length_append, List.length_replicate,
    List.append_assoc, ← List.replicate_add]
  congr 2
  omega

/-- Appending zero bytes to a SHA-256 HMAC key does not change the result while the extended key
still fits in one 64-byte SHA-256 block. -/
theorem hmacSHA256_append_zeros (key text : List Byte) (padding : ℕ)
    (h : key.length + padding ≤ 64) :
    hmacSHA256 (key ++ List.replicate padding 0) text = hmacSHA256 key text := by
  rw [hmacSHA256, hmacSHA256, Internal.hmacOuterInput, Internal.hmacOuterInput,
    keyBlockList_append_zeros SHA2.sha256Bytes key padding h]

/-- Appending zero bytes to a SHA-512 HMAC key does not change the result while the extended key
still fits in one 128-byte SHA-512 block. -/
theorem hmacSHA512_append_zeros (key text : List Byte) (padding : ℕ)
    (h : key.length + padding ≤ 128) :
    hmacSHA512 (key ++ List.replicate padding 0) text = hmacSHA512 key text := by
  rw [hmacSHA512, hmacSHA512, Internal.hmacOuterInput, Internal.hmacOuterInput,
    keyBlockList_append_zeros SHA2.sha512Bytes key padding h]

end Cslib.Crypto.HMAC
