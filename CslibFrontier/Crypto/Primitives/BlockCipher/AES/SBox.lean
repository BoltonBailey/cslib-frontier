/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# The AES S-box

The S-box of AES (FIPS 197, Section 5.1.1). A byte is a natural number `b < 256`, bit `i` being the
coefficient of `x ^ i`; the operations are Boolean operations on natural numbers, which the kernel
computes directly, so `decide +kernel` checks statements about all `256` bytes.

* `Cslib.Crypto.AES.mul`: multiplication in `GF(2⁸)`, the product of polynomials modulo
  `m(x) = x⁸ + x⁴ + x³ + x + 1` (FIPS 197, Section 4.2, Eq. (4.3)), computed by shifts and
  additions; `Cslib.Crypto.AES.inv`: the power `b ^ 254`, which is `b⁻¹` for `b ≠ 0`
  (`Cslib.Crypto.AES.mul_inv`) and `0` for `b = 0` (`Cslib.Crypto.AES.inv_zero`), as Eq. (5.2)
  requires;
* `Cslib.Crypto.AES.affine`: the affine transformation of Eq. (5.3),
  `b'ᵢ = b̃ᵢ ⊕ b̃₍ᵢ₊₄₎ ⊕ b̃₍ᵢ₊₅₎ ⊕ b̃₍ᵢ₊₆₎ ⊕ b̃₍ᵢ₊₇₎ ⊕ cᵢ` (indices modulo `8`) with `c = {63}`;
* `Cslib.Crypto.AES.sbox = affine ∘ inv`.

The standard also lists the S-box as a table (FIPS 197, Table 4), transcribed in
`Cslib.Crypto.AES.sboxTable`; the kernel checks that the definition and the table agree on all
bytes (`Cslib.Crypto.AES.sbox_eq_sboxTable`), so neither is trusted alone.

**Why not `Cslib.GF256`.** The library's `Cslib.GF256`
(`CslibFrontier.Computability.Machines.Turing.MultiTape.Native.GF256`) implements the same field,
with refinement theorems to `Cslib.BinaryField 8`, but computes on lists of bits and imports the
Turing-machine compiler. In the kernel, checking that `Cslib.Crypto.AES.inv` agrees with
`Cslib.GF256.inv` on the 256 bytes takes about 86 s and 10 GB, and the products of 16 × 256 pairs
take over 3 minutes; the checks here, and the netlist checks built on them, need the
natural-number arithmetic, which checks all 256 bytes in seconds. `mul` and `inv` are validated
by `Cslib.Crypto.AES.mul_inv`, `Cslib.Crypto.AES.inv_zero` and the agreement with Table 4, not by
an isomorphism to `Cslib.BinaryField 8`.

Every operation reads only the low 8 bits of a byte (`Cslib.Crypto.AES.sbox_mod`), so statements
about all natural numbers follow from the 256 bytes.

## Main definitions

* `Cslib.Crypto.AES.mul`, `Cslib.Crypto.AES.inv`, `Cslib.Crypto.AES.affine`,
  `Cslib.Crypto.AES.sbox`, `Cslib.Crypto.AES.sboxTable`.

## Main results

* `Cslib.Crypto.AES.sbox_eq_sboxTable`, `Cslib.Crypto.AES.mul_inv`, `Cslib.Crypto.AES.inv_zero`,
  `Cslib.Crypto.AES.inv_mod`, `Cslib.Crypto.AES.sbox_mod`.

## References

* National Institute of Standards and Technology, *Advanced Encryption Standard (AES)*, FIPS 197
  (2001, updated 2023), [NIST2023FIPS197].
-/

@[expose] public section

namespace Cslib.Crypto.AES

/-- Multiplication by `x` in `GF(2⁸)`: a left shift, reduced by `m(x)` when bit `7` is set. -/
def xtime (a : ℕ) : ℕ := ((a <<< 1) ^^^ (if a.testBit 7 then 0x11B else 0)) % 256

/-- Shift-and-add multiplication with `n` steps: the low `n` bits of `b` times `a`, modulo
`m(x)`. -/
def mulAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n + 1, a, b => (if b.testBit 0 then a else 0) ^^^ mulAux n (xtime a) (b >>> 1)

/-- **Multiplication in `GF(2⁸)`**, the AES field, of two bytes. -/
def mul (a b : ℕ) : ℕ := mulAux 8 (a % 256) b

/-- Repeated squaring: from `s = a ^ (2 ^ k)` and `acc`, `n` steps multiply `acc` by
`a ^ (2 ^ (k + 1))`, …, `a ^ (2 ^ (k + n))`. -/
def sqChain : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | n + 1, s, acc => sqChain n (mul s s) (mul acc (mul s s))

/-- `a ^ 254 = a ^ 2 • a ^ 4 • ⋯ • a ^ 128`: the inverse of a nonzero byte `a`, and `0` for
`a = 0`. -/
def inv (a : ℕ) : ℕ := sqChain 7 a 1

/-- The byte `b` (its low 8 bits) rotated right by `k < 8` places: bit `i` of the result is bit
`i + k` (modulo `8`) of `b`. -/
def rotr (b k : ℕ) : ℕ := (((b % 256) >>> k) ||| ((b % 256) <<< (8 - k))) % 256

/-- The affine transformation of the S-box (FIPS 197, Eq. (5.3)). -/
def affine (b : ℕ) : ℕ :=
  b % 256 ^^^ rotr b 4 ^^^ rotr b 5 ^^^ rotr b 6 ^^^ rotr b 7 ^^^ 0x63

/-- **The AES S-box**: the inverse in `GF(2⁸)` (with `0 ↦ 0`), then the affine transformation. -/
def sbox (b : ℕ) : ℕ := affine (inv b)

/-- The S-box as listed in FIPS 197, Table 4: entry `16 x + y` is the value at row `x`,
column `y`. -/
def sboxTable : List ℕ := [
  0x63, 0x7C, 0x77, 0x7B, 0xF2, 0x6B, 0x6F, 0xC5, 0x30, 0x01, 0x67, 0x2B, 0xFE, 0xD7, 0xAB, 0x76,
  0xCA, 0x82, 0xC9, 0x7D, 0xFA, 0x59, 0x47, 0xF0, 0xAD, 0xD4, 0xA2, 0xAF, 0x9C, 0xA4, 0x72, 0xC0,
  0xB7, 0xFD, 0x93, 0x26, 0x36, 0x3F, 0xF7, 0xCC, 0x34, 0xA5, 0xE5, 0xF1, 0x71, 0xD8, 0x31, 0x15,
  0x04, 0xC7, 0x23, 0xC3, 0x18, 0x96, 0x05, 0x9A, 0x07, 0x12, 0x80, 0xE2, 0xEB, 0x27, 0xB2, 0x75,
  0x09, 0x83, 0x2C, 0x1A, 0x1B, 0x6E, 0x5A, 0xA0, 0x52, 0x3B, 0xD6, 0xB3, 0x29, 0xE3, 0x2F, 0x84,
  0x53, 0xD1, 0x00, 0xED, 0x20, 0xFC, 0xB1, 0x5B, 0x6A, 0xCB, 0xBE, 0x39, 0x4A, 0x4C, 0x58, 0xCF,
  0xD0, 0xEF, 0xAA, 0xFB, 0x43, 0x4D, 0x33, 0x85, 0x45, 0xF9, 0x02, 0x7F, 0x50, 0x3C, 0x9F, 0xA8,
  0x51, 0xA3, 0x40, 0x8F, 0x92, 0x9D, 0x38, 0xF5, 0xBC, 0xB6, 0xDA, 0x21, 0x10, 0xFF, 0xF3, 0xD2,
  0xCD, 0x0C, 0x13, 0xEC, 0x5F, 0x97, 0x44, 0x17, 0xC4, 0xA7, 0x7E, 0x3D, 0x64, 0x5D, 0x19, 0x73,
  0x60, 0x81, 0x4F, 0xDC, 0x22, 0x2A, 0x90, 0x88, 0x46, 0xEE, 0xB8, 0x14, 0xDE, 0x5E, 0x0B, 0xDB,
  0xE0, 0x32, 0x3A, 0x0A, 0x49, 0x06, 0x24, 0x5C, 0xC2, 0xD3, 0xAC, 0x62, 0x91, 0x95, 0xE4, 0x79,
  0xE7, 0xC8, 0x37, 0x6D, 0x8D, 0xD5, 0x4E, 0xA9, 0x6C, 0x56, 0xF4, 0xEA, 0x65, 0x7A, 0xAE, 0x08,
  0xBA, 0x78, 0x25, 0x2E, 0x1C, 0xA6, 0xB4, 0xC6, 0xE8, 0xDD, 0x74, 0x1F, 0x4B, 0xBD, 0x8B, 0x8A,
  0x70, 0x3E, 0xB5, 0x66, 0x48, 0x03, 0xF6, 0x0E, 0x61, 0x35, 0x57, 0xB9, 0x86, 0xC1, 0x1D, 0x9E,
  0xE1, 0xF8, 0x98, 0x11, 0x69, 0xD9, 0x8E, 0x94, 0x9B, 0x1E, 0x87, 0xE9, 0xCE, 0x55, 0x28, 0xDF,
  0x8C, 0xA1, 0x89, 0x0D, 0xBF, 0xE6, 0x42, 0x68, 0x41, 0x99, 0x2D, 0x0F, 0xB0, 0x54, 0xBB, 0x16]

/-- `inv` is the inverse: `a • a⁻¹ = 1` for every nonzero byte. -/
theorem mul_inv {a : ℕ} (ha : a < 256) (h0 : a ≠ 0) : mul a (inv a) = 1 := by
  have h : (List.range 256).all (fun n => n == 0 || mul n (inv n) == 1) = true := by
    decide +kernel
  have := List.all_eq_true.1 h a (List.mem_range.2 ha)
  simpa [h0] using this

/-- `inv 0 = 0`, as FIPS 197, Eq. (5.2), requires. -/
theorem inv_zero : inv 0 = 0 := by decide +kernel

/-- **The definition agrees with the table** of FIPS 197 on every byte. -/
theorem sbox_eq_sboxTable {b : ℕ} (hb : b < 256) : sbox b = sboxTable.getD b 0 := by
  have h : (List.range 256).all (fun n => sbox n == sboxTable.getD n 0) = true := by
    decide +kernel
  simpa using List.all_eq_true.1 h b (List.mem_range.2 hb)

/-- The worked example of FIPS 197, Section 5.1.1: `{53}` is substituted by `{ed}`. -/
private example : sbox 0x53 = 0xED := by decide +kernel

/-- Shift-and-add multiplication reads only the low `n` bits of `b`. -/
private theorem mulAux_mod : ∀ (n a b : ℕ), mulAux n a b = mulAux n a (b % 2 ^ n)
  | 0, _, _ => rfl
  | n + 1, a, b => by
    have hb : (b >>> 1) % 2 ^ n = ((b % 2 ^ (n + 1)) >>> 1) % 2 ^ n := by
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
      by_cases hi : i < n
      · simp [hi, show 1 + i < n + 1 by omega]
      · simp [hi]
    simp only [mulAux, Nat.testBit_mod_two_pow, show 0 < n + 1 by omega, decide_true,
      Bool.true_and]
    rw [mulAux_mod n _ (b >>> 1), mulAux_mod n _ ((b % 2 ^ (n + 1)) >>> 1), hb]

/-- Multiplication reads only the low 8 bits of each factor. -/
private theorem mul_mod (a b : ℕ) : mul a b = mul (a % 256) (b % 256) := by
  simp only [mul, Nat.mod_mod]
  exact mulAux_mod 8 _ b

/-- The inverse reads only the low 8 bits. -/
theorem inv_mod (a : ℕ) : inv a = inv (a % 256) := by
  change sqChain 6 (mul a a) (mul 1 (mul a a)) =
    sqChain 6 (mul (a % 256) (a % 256)) (mul 1 (mul (a % 256) (a % 256)))
  rw [mul_mod a a]

/-- **The S-box reads only the low 8 bits**: `sbox b = sbox (b % 256)` for every `b`. -/
theorem sbox_mod (b : ℕ) : sbox b = sbox (b % 256) := by
  rw [sbox, sbox, inv_mod b]

end Cslib.Crypto.AES
