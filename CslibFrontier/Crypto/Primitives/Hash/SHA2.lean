/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.ByteString

/-!
# SHA-256, SHA-384, and SHA-512

This module implements the byte-aligned SHA-256, SHA-384, and SHA-512 hash functions from
[NIST FIPS 180-4][NISTFIPS1804]. Public word and state types use `BitVec 32` and `BitVec 64`,
while internal round arithmetic operates on explicitly masked 32-bit and 64-bit natural numbers so
that the canonical functions reduce directly in the Lean kernel (e.g. via `decide +kernel`) with
the exact modular semantics required by Sections 4 and 6. Input bytes are parsed big-endian,
padding uses the 64-bit or 128-bit big-endian message-length field from Section 5.1, and the output
types record the 32-byte, 48-byte, or 64-byte digest length. SHA-384 reuses SHA-512 padding,
compression, and the `ValidSHA512Input` (`ℓ < 2^128`) domain with the Section 5.3.4 initial hash
value and truncates the final state to its first six 64-bit words (48 bytes).

The public input predicates record the source domains `ℓ < 2^64` for SHA-256 and `ℓ < 2^128`
for SHA-384 and SHA-512, specialized to byte-aligned messages. The hash functions are total
executable extensions; callers that specify standard-domain inputs can use those predicates
separately. `sha256Bytes`, `sha384Bytes`, and `sha512Bytes` are the same digests as byte lists.
When executed they compute the hash state once, whereas enumerating the bytes of the
function-valued `sha256`, `sha384`, or `sha512` result computes it once for each byte.
As a deliberate model boundary, this module is an executable specification of FIPS 180-4; it does
not formalize an independent FIPS reference model, a constant-time or machine-costed
implementation, a cryptographic security proof, or a claim of NIST validation.

## Main definitions

* `Cslib.Crypto.SHA2.ValidSHA256Input`, `ValidSHA512Input`: FIPS 180-4 message-length domains.
* `Cslib.Crypto.SHA2.sha256InitialState`, `sha384InitialState`, `sha512InitialState`:
  FIPS 180-4 Section 5.3 initial chaining states.
* `Cslib.Crypto.SHA2.sha256Pad`, `sha512Pad`: byte-aligned Section 5.1 padding.
* `Cslib.Crypto.SHA2.sha256Compress`, `sha512Compress`: one-block compression functions.
* `Cslib.Crypto.SHA2.sha256`, `sha384`, `sha512`: typed 32-byte, 48-byte, and 64-byte digests.
* `Cslib.Crypto.SHA2.sha256Bytes`, `sha384Bytes`, `sha512Bytes`: the same digests as byte lists.

## Main results

* `Cslib.Crypto.SHA2.sha256Pad_length_mod`, `sha512Pad_length_mod`: padding produces a whole
  number of compression blocks.
* `Cslib.Crypto.SHA2.length_sha256Bytes`, `length_sha384Bytes`, `length_sha512Bytes`: byte-list
  digest lengths.
* `Cslib.Crypto.SHA2.sha256Bytes_eq_toList`, `sha384Bytes_eq_toList`, `sha512Bytes_eq_toList`:
  `sha256Bytes`/`sha384Bytes`/`sha512Bytes` agree with `(sha256 _).toList`, `(sha384 _).toList`,
  and `(sha512 _).toList`.

## References

* [National Institute of Standards and Technology, *Secure Hash Standard*, FIPS PUB 180-4,
  August 2015][NISTFIPS1804], Sections 4.1.2--4.2.3, 5.1--5.3, 6.2, 6.4, and 6.5.
-/

@[expose] public section

namespace Cslib.Crypto.SHA2

open Cslib.Crypto

/-- A SHA-256 word. -/
abbrev Word32 := BitVec 32

/-- A SHA-512 word. -/
abbrev Word64 := BitVec 64

/-- The eight-word SHA-256 chaining state. -/
abbrev SHA256State := Vector Word32 8

/-- The eight-word SHA-512 chaining state. -/
abbrev SHA512State := Vector Word64 8

/-- The FIPS 180-4 SHA-256 domain for a byte-aligned message: its bit length is below `2^64`. -/
def ValidSHA256Input (input : List Byte) : Prop := input.length < 2 ^ 61

/-- The FIPS 180-4 SHA-512 domain for a byte-aligned message: its bit length is below `2^128`. -/
def ValidSHA512Input (input : List Byte) : Prop := input.length < 2 ^ 125

instance (input : List Byte) : Decidable (ValidSHA256Input input) := by
  unfold ValidSHA256Input
  infer_instance

instance (input : List Byte) : Decidable (ValidSHA512Input input) := by
  unfold ValidSHA512Input
  infer_instance

namespace Internal

/-- Truncate a natural number to its low 8 bits as a `Byte`. -/
def toByte (n : ℕ) : Byte :=
  ⟨n &&& 0xff, by have := Nat.and_le_right (n := n) (m := 0xff); omega⟩

/-- Accumulator loop encoding the low `8 * k` bits of `v` in big-endian byte order. -/
def natBytesBEAux : ℕ → ℕ → List Byte → List Byte
  | 0, _, acc => acc
  | k + 1, v, acc => natBytesBEAux k (v >>> 8) (toByte v :: acc)

/-- Encode the low `8 * n` bits of `value` as `n` big-endian bytes. -/
def natBytesBE (n value : ℕ) : List Byte :=
  natBytesBEAux n value []

/-- The 64 SHA-256 round constants (FIPS 180-4, Section 4.2.2) as raw 32-bit naturals. -/
def sha256KNat : List ℕ :=
  [0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5,
    0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3,
    0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc,
    0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
    0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
    0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3,
    0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5,
    0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208,
    0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- The 80 SHA-512 round constants (FIPS 180-4, Section 4.2.3) as raw 64-bit naturals. -/
def sha512KNat : List ℕ :=
  [0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
    0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
    0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
    0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
    0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
    0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
    0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
    0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70,
    0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
    0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
    0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
    0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
    0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
    0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
    0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
    0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
    0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
    0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
    0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
    0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817]

/-- The SHA-256 initial hash words (FIPS 180-4, Section 5.3.3) as raw 32-bit naturals. -/
def sha256InitNat : List ℕ :=
  [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
    0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

/-- The SHA-384 initial hash words (FIPS 180-4, Section 5.3.4) as raw 64-bit naturals. -/
def sha384InitNat : List ℕ :=
  [0xcbbb9d5dc1059ed8, 0x629a292a367cd507,
    0x9159015a3070dd17, 0x152fecd8f70e5939,
    0x67332667ffc00b31, 0x8eb44a8768581511,
    0xdb0c2e0d64f98fa7, 0x47b5481dbefa4fa4]

/-- The SHA-512 initial hash words (FIPS 180-4, Section 5.3.5) as raw 64-bit naturals. -/
def sha512InitNat : List ℕ :=
  [0x6a09e667f3bcc908, 0xbb67ae8584caa73b,
    0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
    0x510e527fade682d1, 0x9b05688c2b3e6c1f,
    0x1f83d9abfb41bd6b, 0x5be0cd19137e2179]

/-- Expand a reversed 16-word SHA-256 block into the 64-word message schedule.
Precondition: every word in `rev` is a 32-bit natural (`< 2 ^ 32`), so the unmasked logical right
shifts `w15 >>> 3` and `w2 >>> 10` match 32-bit `BitVec` right shifts. -/
def sha256ScheduleRev : ℕ → List ℕ → List ℕ
  | 0, rev => rev.reverse
  | n + 1, rev =>
    match rev with
    | w1 :: w2 :: w3 :: w4 :: w5 :: w6 :: w7 :: w8 ::
      w9 :: w10 :: w11 :: w12 :: w13 :: w14 :: w15 :: w16 :: rest =>
      let s0 := (((w15 >>> 7) ||| (w15 <<< 25)) &&& 0xffffffff) ^^^
        (((w15 >>> 18) ||| (w15 <<< 14)) &&& 0xffffffff) ^^^ (w15 >>> 3)
      let s1 := (((w2 >>> 17) ||| (w2 <<< 15)) &&& 0xffffffff) ^^^
        (((w2 >>> 19) ||| (w2 <<< 13)) &&& 0xffffffff) ^^^ (w2 >>> 10)
      let w := (s1 + w7 + s0 + w16) &&& 0xffffffff
      sha256ScheduleRev n
        (w :: w1 :: w2 :: w3 :: w4 :: w5 :: w6 :: w7 :: w8 ::
          w9 :: w10 :: w11 :: w12 :: w13 :: w14 :: w15 :: w16 :: rest)
    | _ => rev.reverse

/-- Expand a reversed 16-word SHA-512 block into the 80-word message schedule.
Precondition: every word in `rev` is a 64-bit natural (`< 2 ^ 64`), so the unmasked logical right
shifts `w15 >>> 7` and `w2 >>> 6` match 64-bit `BitVec` right shifts. -/
def sha512ScheduleRev : ℕ → List ℕ → List ℕ
  | 0, rev => rev.reverse
  | n + 1, rev =>
    match rev with
    | w1 :: w2 :: w3 :: w4 :: w5 :: w6 :: w7 :: w8 ::
      w9 :: w10 :: w11 :: w12 :: w13 :: w14 :: w15 :: w16 :: rest =>
      let s0 := (((w15 >>> 1) ||| (w15 <<< 63)) &&& 0xffffffffffffffff) ^^^
        (((w15 >>> 8) ||| (w15 <<< 56)) &&& 0xffffffffffffffff) ^^^ (w15 >>> 7)
      let s1 := (((w2 >>> 19) ||| (w2 <<< 45)) &&& 0xffffffffffffffff) ^^^
        (((w2 >>> 61) ||| (w2 <<< 3)) &&& 0xffffffffffffffff) ^^^ (w2 >>> 6)
      let w := (s1 + w7 + s0 + w16) &&& 0xffffffffffffffff
      sha512ScheduleRev n
        (w :: w1 :: w2 :: w3 :: w4 :: w5 :: w6 :: w7 :: w8 ::
          w9 :: w10 :: w11 :: w12 :: w13 :: w14 :: w15 :: w16 :: rest)
    | _ => rev.reverse

/-- Run the SHA-256 compression rounds on eight 32-bit working variables.
Precondition: all working variables, constants, and schedule words are `< 2 ^ 32`. -/
def sha256Rounds : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ
  | a, b, c, d, e, f, g, h, k :: ks, w :: ws =>
    let s1 := (((e >>> 6) ||| (e <<< 26)) &&& 0xffffffff) ^^^
      (((e >>> 11) ||| (e <<< 21)) &&& 0xffffffff) ^^^
      (((e >>> 25) ||| (e <<< 7)) &&& 0xffffffff)
    let ch := (e &&& f) ^^^ ((e ^^^ 0xffffffff) &&& g)
    let t1 := (h + s1 + ch + k + w) &&& 0xffffffff
    let s0 := (((a >>> 2) ||| (a <<< 30)) &&& 0xffffffff) ^^^
      (((a >>> 13) ||| (a <<< 19)) &&& 0xffffffff) ^^^
      (((a >>> 22) ||| (a <<< 10)) &&& 0xffffffff)
    let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
    let t2 := (s0 + maj) &&& 0xffffffff
    sha256Rounds ((t1 + t2) &&& 0xffffffff) a b c ((d + t1) &&& 0xffffffff) e f g ks ws
  | a, b, c, d, e, f, g, h, _, _ => [a, b, c, d, e, f, g, h]

/-- Run the SHA-512 compression rounds on eight 64-bit working variables.
Precondition: all working variables, constants, and schedule words are `< 2 ^ 64`. -/
def sha512Rounds : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ
  | a, b, c, d, e, f, g, h, k :: ks, w :: ws =>
    let s1 := (((e >>> 14) ||| (e <<< 50)) &&& 0xffffffffffffffff) ^^^
      (((e >>> 18) ||| (e <<< 46)) &&& 0xffffffffffffffff) ^^^
      (((e >>> 41) ||| (e <<< 23)) &&& 0xffffffffffffffff)
    let ch := (e &&& f) ^^^ ((e ^^^ 0xffffffffffffffff) &&& g)
    let t1 := (h + s1 + ch + k + w) &&& 0xffffffffffffffff
    let s0 := (((a >>> 28) ||| (a <<< 36)) &&& 0xffffffffffffffff) ^^^
      (((a >>> 34) ||| (a <<< 30)) &&& 0xffffffffffffffff) ^^^
      (((a >>> 39) ||| (a <<< 25)) &&& 0xffffffffffffffff)
    let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
    let t2 := (s0 + maj) &&& 0xffffffffffffffff
    sha512Rounds ((t1 + t2) &&& 0xffffffffffffffff) a b c
      ((d + t1) &&& 0xffffffffffffffff) e f g ks ws
  | a, b, c, d, e, f, g, h, _, _ => [a, b, c, d, e, f, g, h]

/-- One SHA-256 block compression on raw 32-bit state words and a reversed 16-word block. -/
def sha256CompressNat (st : List ℕ) (w16rev : List ℕ) : List ℕ :=
  match st with
  | [a, b, c, d, e, f, g, h] =>
    let ws := sha256ScheduleRev 48 w16rev
    match sha256Rounds a b c d e f g h sha256KNat ws with
    | [a', b', c', d', e', f', g', h'] =>
      [(a + a') &&& 0xffffffff, (b + b') &&& 0xffffffff,
        (c + c') &&& 0xffffffff, (d + d') &&& 0xffffffff,
        (e + e') &&& 0xffffffff, (f + f') &&& 0xffffffff,
        (g + g') &&& 0xffffffff, (h + h') &&& 0xffffffff]
    | _ => st
  | _ => st

/-- One SHA-512 block compression on raw 64-bit state words and a reversed 16-word block. -/
def sha512CompressNat (st : List ℕ) (w16rev : List ℕ) : List ℕ :=
  match st with
  | [a, b, c, d, e, f, g, h] =>
    let ws := sha512ScheduleRev 64 w16rev
    match sha512Rounds a b c d e f g h sha512KNat ws with
    | [a', b', c', d', e', f', g', h'] =>
      [(a + a') &&& 0xffffffffffffffff, (b + b') &&& 0xffffffffffffffff,
        (c + c') &&& 0xffffffffffffffff, (d + d') &&& 0xffffffffffffffff,
        (e + e') &&& 0xffffffffffffffff, (f + f') &&& 0xffffffffffffffff,
        (g + g') &&& 0xffffffffffffffff, (h + h') &&& 0xffffffffffffffff]
    | _ => st
  | _ => st

/-- Parse `n` big-endian 32-bit words from a byte list into a reversed accumulator. -/
def takeWords32Rev : ℕ → List Byte → List ℕ → List ℕ × List Byte
  | 0, bs, acc => (acc, bs)
  | n + 1, b0 :: b1 :: b2 :: b3 :: rest, acc =>
    let w := (b0.val <<< 24) ||| (b1.val <<< 16) ||| (b2.val <<< 8) ||| b3.val
    takeWords32Rev n rest (w :: acc)
  | _, bs, acc => (acc, bs)

/-- Parse `n` big-endian 64-bit words from a byte list into a reversed accumulator. -/
def takeWords64Rev : ℕ → List Byte → List ℕ → List ℕ × List Byte
  | 0, bs, acc => (acc, bs)
  | n + 1, b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest, acc =>
    let w := (b0.val <<< 56) ||| (b1.val <<< 48) ||| (b2.val <<< 40) ||| (b3.val <<< 32) |||
      (b4.val <<< 24) ||| (b5.val <<< 16) ||| (b6.val <<< 8) ||| b7.val
    takeWords64Rev n rest (w :: acc)
  | _, bs, acc => (acc, bs)

/-- Iterate SHA-256 block compression over `n` consecutive 64-byte blocks. -/
def sha256BlocksLoop : ℕ → List ℕ → List Byte → List ℕ
  | 0, st, _ => st
  | n + 1, st, bs =>
    let (w16rev, rest) := takeWords32Rev 16 bs []
    sha256BlocksLoop n (sha256CompressNat st w16rev) rest

/-- Iterate SHA-512 block compression over `n` consecutive 128-byte blocks. -/
def sha512BlocksLoop : ℕ → List ℕ → List Byte → List ℕ
  | 0, st, _ => st
  | n + 1, st, bs =>
    let (w16rev, rest) := takeWords64Rev 16 bs []
    sha512BlocksLoop n (sha512CompressNat st w16rev) rest

/-- Serialize one 32-bit word as four big-endian bytes. -/
def word32ToBytes (w : ℕ) : List Byte :=
  [toByte (w >>> 24), toByte (w >>> 16), toByte (w >>> 8), toByte w]

/-- Serialize one 64-bit word as eight big-endian bytes. -/
def word64ToBytes (w : ℕ) : List Byte :=
  [toByte (w >>> 56), toByte (w >>> 48), toByte (w >>> 40), toByte (w >>> 32),
    toByte (w >>> 24), toByte (w >>> 16), toByte (w >>> 8), toByte w]

end Internal

private theorem length_natBytesBEAux (k v : ℕ) (acc : List Byte) :
    (Internal.natBytesBEAux k v acc).length = k + acc.length := by
  induction k generalizing v acc with
  | zero => simp [Internal.natBytesBEAux]
  | succ k ih =>
    simp only [Internal.natBytesBEAux, ih, List.length_cons]
    omega

private theorem length_natBytesBE (n value : ℕ) : (Internal.natBytesBE n value).length = n := by
  simpa [Internal.natBytesBE] using length_natBytesBEAux n value []

private theorem length_sha256CompressNat (st w16rev : List ℕ) (h : st.length = 8) :
    (Internal.sha256CompressNat st w16rev).length = 8 := by
  unfold Internal.sha256CompressNat
  split
  · dsimp only; split <;> rfl
  · exact h

private theorem length_sha512CompressNat (st w16rev : List ℕ) (h : st.length = 8) :
    (Internal.sha512CompressNat st w16rev).length = 8 := by
  unfold Internal.sha512CompressNat
  split
  · dsimp only; split <;> rfl
  · exact h

private theorem length_sha256BlocksLoop (n : ℕ) (st : List ℕ) (bs : List Byte)
    (h : st.length = 8) : (Internal.sha256BlocksLoop n st bs).length = 8 := by
  induction n generalizing st bs with
  | zero => exact h
  | succ n ih => exact ih _ _ (length_sha256CompressNat st _ h)

private theorem length_sha512BlocksLoop (n : ℕ) (st : List ℕ) (bs : List Byte)
    (h : st.length = 8) : (Internal.sha512BlocksLoop n st bs).length = 8 := by
  induction n generalizing st bs with
  | zero => exact h
  | succ n ih => exact ih _ _ (length_sha512CompressNat st _ h)

/-- The 64 SHA-256 round constants from FIPS 180-4, Section 4.2.2. -/
def sha256Constants : List Word32 :=
  Internal.sha256KNat.map (BitVec.ofNat 32)

/-- The 80 SHA-512 round constants from FIPS 180-4, Section 4.2.3. -/
def sha512Constants : List Word64 :=
  Internal.sha512KNat.map (BitVec.ofNat 64)

/-- The SHA-256 initial hash value from FIPS 180-4, Section 5.3.3. -/
def sha256InitialState : SHA256State := Vector.ofFn fun i =>
  BitVec.ofNat 32 (Internal.sha256InitNat.getD i.val 0)

/-- The SHA-384 initial hash value from FIPS 180-4, Section 5.3.4. -/
def sha384InitialState : SHA512State := Vector.ofFn fun i =>
  BitVec.ofNat 64 (Internal.sha384InitNat.getD i.val 0)

/-- The SHA-512 initial hash value from FIPS 180-4, Section 5.3.5. -/
def sha512InitialState : SHA512State := Vector.ofFn fun i =>
  BitVec.ofNat 64 (Internal.sha512InitNat.getD i.val 0)

/-- One SHA-256 compression step on an exact 64-byte block (FIPS 180-4, Section 6.2.2). -/
def sha256Compress (state : SHA256State) (block : FixedBytes 64) : SHA256State :=
  let st := [state.get 0, state.get 1, state.get 2, state.get 3,
    state.get 4, state.get 5, state.get 6, state.get 7].map BitVec.toNat
  let w16rev := (List.ofFn fun i : Fin 16 =>
    ((block ⟨4 * i, by omega⟩).val <<< 24) |||
    ((block ⟨4 * i + 1, by omega⟩).val <<< 16) |||
    ((block ⟨4 * i + 2, by omega⟩).val <<< 8) |||
    (block ⟨4 * i + 3, by omega⟩).val).reverse
  let words := Internal.sha256CompressNat st w16rev
  Vector.ofFn fun i => BitVec.ofNat 32 (words.getD i.val 0)

/-- One SHA-512 compression step on an exact 128-byte block (FIPS 180-4, Section 6.4.2). -/
def sha512Compress (state : SHA512State) (block : FixedBytes 128) : SHA512State :=
  let st := [state.get 0, state.get 1, state.get 2, state.get 3,
    state.get 4, state.get 5, state.get 6, state.get 7].map BitVec.toNat
  let w16rev := (List.ofFn fun i : Fin 16 =>
    ((block ⟨8 * i, by omega⟩).val <<< 56) |||
    ((block ⟨8 * i + 1, by omega⟩).val <<< 48) |||
    ((block ⟨8 * i + 2, by omega⟩).val <<< 40) |||
    ((block ⟨8 * i + 3, by omega⟩).val <<< 32) |||
    ((block ⟨8 * i + 4, by omega⟩).val <<< 24) |||
    ((block ⟨8 * i + 5, by omega⟩).val <<< 16) |||
    ((block ⟨8 * i + 6, by omega⟩).val <<< 8) |||
    (block ⟨8 * i + 7, by omega⟩).val).reverse
  let words := Internal.sha512CompressNat st w16rev
  Vector.ofFn fun i => BitVec.ofNat 64 (words.getD i.val 0)

/-- Byte-aligned SHA-256 padding from FIPS 180-4, Section 5.1.1. -/
def sha256Pad (input : List Byte) : List Byte :=
  let zeroBytes := (56 + 64 - (input.length + 1) % 64) % 64
  input ++ [0x80] ++ List.replicate zeroBytes 0 ++ Internal.natBytesBE 8 (8 * input.length)

/-- Byte-aligned SHA-512 padding from FIPS 180-4, Section 5.1.2. -/
def sha512Pad (input : List Byte) : List Byte :=
  let zeroBytes := (112 + 128 - (input.length + 1) % 128) % 128
  input ++ [0x80] ++ List.replicate zeroBytes 0 ++ Internal.natBytesBE 16 (8 * input.length)

/-- SHA-256 padding produces a whole number of 64-byte blocks. -/
@[simp] theorem sha256Pad_length_mod (input : List Byte) :
    (sha256Pad input).length % 64 = 0 := by
  simp only [sha256Pad, List.length_append, List.length_cons, List.length_nil,
    List.length_replicate, length_natBytesBE]
  omega

/-- SHA-512 padding produces a whole number of 128-byte blocks. -/
@[simp] theorem sha512Pad_length_mod (input : List Byte) :
    (sha512Pad input).length % 128 = 0 := by
  simp only [sha512Pad, List.length_append, List.length_cons, List.length_nil,
    List.length_replicate, length_natBytesBE]
  omega

/-- The 32 bytes of the SHA-256 digest as a list. Execution computes the hash state once. -/
def sha256Bytes (input : List Byte) : List Byte :=
  let padded := sha256Pad input
  (Internal.sha256BlocksLoop (padded.length / 64) Internal.sha256InitNat padded).flatMap
    Internal.word32ToBytes

/-- The 48 bytes of the SHA-384 digest as a list (FIPS 180-4, Section 6.5). Execution computes the
hash state once. -/
def sha384Bytes (input : List Byte) : List Byte :=
  let padded := sha512Pad input
  ((Internal.sha512BlocksLoop (padded.length / 128) Internal.sha384InitNat padded).take 6).flatMap
    Internal.word64ToBytes

/-- The 64 bytes of the SHA-512 digest as a list. Execution computes the hash state once. -/
def sha512Bytes (input : List Byte) : List Byte :=
  let padded := sha512Pad input
  (Internal.sha512BlocksLoop (padded.length / 128) Internal.sha512InitNat padded).flatMap
    Internal.word64ToBytes

/-- `sha256Bytes` always returns 32 bytes. -/
@[simp, scoped grind =] theorem length_sha256Bytes (input : List Byte) :
    (sha256Bytes input).length = 32 := by
  have hlen : (Internal.sha256BlocksLoop ((sha256Pad input).length / 64) Internal.sha256InitNat
      (sha256Pad input)).length = 8 :=
    length_sha256BlocksLoop _ _ _ rfl
  simp [sha256Bytes, List.length_flatMap, Internal.word32ToBytes, hlen]

/-- `sha384Bytes` always returns 48 bytes. -/
@[simp, scoped grind =] theorem length_sha384Bytes (input : List Byte) :
    (sha384Bytes input).length = 48 := by
  have hlen : (Internal.sha512BlocksLoop ((sha512Pad input).length / 128) Internal.sha384InitNat
      (sha512Pad input)).length = 8 :=
    length_sha512BlocksLoop _ _ _ rfl
  simp [sha384Bytes, List.length_flatMap, Internal.word64ToBytes, hlen]

/-- `sha512Bytes` always returns 64 bytes. -/
@[simp, scoped grind =] theorem length_sha512Bytes (input : List Byte) :
    (sha512Bytes input).length = 64 := by
  have hlen : (Internal.sha512BlocksLoop ((sha512Pad input).length / 128) Internal.sha512InitNat
      (sha512Pad input)).length = 8 :=
    length_sha512BlocksLoop _ _ _ rfl
  simp [sha512Bytes, List.length_flatMap, Internal.word64ToBytes, hlen]

/-- SHA-256 digest computation on a byte-aligned message. `ValidSHA256Input` records the standard
input domain separately. -/
def sha256 (input : List Byte) : FixedBytes 32 :=
  let bytes := sha256Bytes input
  fun i => bytes.getD i.val 0

/-- SHA-384 digest computation on a byte-aligned message (FIPS 180-4, Section 6.5).
`ValidSHA512Input` records the standard `ℓ < 2^128` input domain separately. -/
def sha384 (input : List Byte) : FixedBytes 48 :=
  let bytes := sha384Bytes input
  fun i => bytes.getD i.val 0

/-- SHA-512 digest computation on a byte-aligned message. `ValidSHA512Input` records the standard
input domain separately. -/
def sha512 (input : List Byte) : FixedBytes 64 :=
  let bytes := sha512Bytes input
  fun i => bytes.getD i.val 0

private theorem list_eq_toList_getD {n : ℕ} (xs : List Byte) (h : xs.length = n) :
    xs = (FixedBytes.toList (n := n) (fun i => xs.getD i.val 0)) := by
  refine List.ext_getElem (by simp [h]) fun i hi _ => ?_
  simp [FixedBytes.toList, hi]

/-- `sha256Bytes` lists the bytes of `sha256`. -/
theorem sha256Bytes_eq_toList (input : List Byte) : sha256Bytes input = (sha256 input).toList :=
  list_eq_toList_getD (sha256Bytes input) (length_sha256Bytes input)

/-- `sha384Bytes` lists the bytes of `sha384`. -/
theorem sha384Bytes_eq_toList (input : List Byte) : sha384Bytes input = (sha384 input).toList :=
  list_eq_toList_getD (sha384Bytes input) (length_sha384Bytes input)

/-- `sha512Bytes` lists the bytes of `sha512`. -/
theorem sha512Bytes_eq_toList (input : List Byte) : sha512Bytes input = (sha512 input).toList :=
  list_eq_toList_getD (sha512Bytes input) (length_sha512Bytes input)

end Cslib.Crypto.SHA2
