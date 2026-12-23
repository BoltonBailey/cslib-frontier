/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.ByteString.BigEndian
public import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.Decidable
public import CslibFrontier.Init
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Shared SEC 1 Point Serialization and `p ≡ 3 (mod 4)` Square Roots for Short-Weierstrass Curves

Provides reusable `p ≡ 3 (mod 4)` prime-field square-root extraction (`sqrt3Mod4`), canonical
SEC 1 point serialization (`encodeUncompressed`, `encodeCompressed`, `decodeSEC1`) with two-sided
round-trip and rejection characterizations (`decodeSEC1_eq_some_iff`), and fixed-width big-endian
`x`-coordinate serialization (`encodeXCoord`, with exact `{P, -P}` fiber theorem
`encodeXCoord_eq_iff`) for any short-Weierstrass curve `y² = x³ + a x + b` over `ZMod p` with
`p ≡ 3 (mod 4)` and `p ≤ 256 ^ coordLen` (such as NIST P-256 and NIST P-384).

## Main definitions

* `Cslib.Crypto.ShortWeierstrassSEC1.sqrtExp3Mod4`,
  `Cslib.Crypto.ShortWeierstrassSEC1.sqrt3Mod4`: `p ≡ 3 (mod 4)` square-root exponent and
  candidate square root in `ZMod p`.
* `Cslib.Crypto.ShortWeierstrassSEC1.encodeUncompressed`,
  `Cslib.Crypto.ShortWeierstrassSEC1.encodeCompressed`,
  `Cslib.Crypto.ShortWeierstrassSEC1.decodeSEC1`: canonical SEC 1 uncompressed, compressed, and
  infinity octet-string codecs.
* `Cslib.Crypto.ShortWeierstrassSEC1.encodeXCoord`: fixed-width big-endian `x`-coordinate
  serializer (returning `none` for infinity).

## Main results

* `Cslib.Crypto.ShortWeierstrassSEC1.sqrt3Mod4_eq_pow`,
  `Cslib.Crypto.ShortWeierstrassSEC1.sqrt3Mod4_sq_of_isSquare`,
  `Cslib.Crypto.ShortWeierstrassSEC1.isSquare_iff_sqrt3Mod4_sq`: exact square-root correctness for
  primes `p ≡ 3 (mod 4)`.
* `Cslib.Crypto.ShortWeierstrassSEC1.decodeSEC1_encodeUncompressed`,
  `Cslib.Crypto.ShortWeierstrassSEC1.decodeSEC1_encodeCompressed`,
  `Cslib.Crypto.ShortWeierstrassSEC1.decodeSEC1_eq_some_iff`: canonical SEC 1 round-trip and
  invalid-input rejection theorems.
* `Cslib.Crypto.ShortWeierstrassSEC1.encodeXCoord_eq_iff`: exact `{P, -P}` fiber characterization
  for `encodeXCoord`.

## References

* Standards for Efficient Cryptography Group (SECG), *SEC 1: Elliptic Curve Cryptography*,
  Version 2.0, Sections 2.3.3–2.3.4.
* [L. Chen, D. Moody, A. Regenscheid, A. Robinson, and K. Randall, *Recommendations for Discrete
  Logarithm-based Cryptography: Elliptic Curve Domain Parameters*, NIST SP 800-186, February
  2023][NISTSP800186], Sections 3.2.1.3–3.2.1.4.
-/

public section

namespace Cslib.Crypto.ShortWeierstrassSEC1

open Cslib.Crypto

/-! ### Square roots in `ZMod p` for primes `p ≡ 3 (mod 4)` -/

/-- Square-root exponent `(p + 1) / 4` for a prime `p ≡ 3 (mod 4)`. -/
@[expose] def sqrtExp3Mod4 (p : ℕ) : ℕ := (p + 1) / 4

/-- Candidate square root `a ^ ((p + 1) / 4)` in `ZMod p`, evaluated via `Nat.powMod`. -/
@[expose] def sqrt3Mod4 (p : ℕ) (a : ZMod p) : ZMod p :=
  (Nat.powMod a.val (sqrtExp3Mod4 p) p : ZMod p)

/-- `sqrt3Mod4 p a` equals `a ^ sqrtExp3Mod4 p` in `ZMod p`. -/
theorem sqrt3Mod4_eq_pow (p : ℕ) [NeZero p] (a : ZMod p) : sqrt3Mod4 p a = a ^ sqrtExp3Mod4 p := by
  rw [sqrt3Mod4, Nat.powMod_def, ZMod.natCast_mod, Nat.cast_pow, ZMod.natCast_zmod_val]

/-- Whenever `p` is prime with `p % 4 = 3` and `a : ZMod p` is a square,
`(sqrt3Mod4 p a) ^ 2 = a`. -/
theorem sqrt3Mod4_sq_of_isSquare {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) {a : ZMod p}
    (ha : IsSquare a) : (sqrt3Mod4 p a) ^ 2 = a := by
  obtain ⟨r, rfl⟩ := ha
  rw [sqrt3Mod4_eq_pow, ← pow_two, ← pow_mul, ← pow_mul]
  have hge3 : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    omega
  have hexp : 2 * (sqrtExp3Mod4 p * 2) = (p - 1) + 2 := by
    dsimp only [sqrtExp3Mod4]
    omega
  rcases eq_or_ne r 0 with rfl | hr
  · rw [zero_pow (by omega : 2 * (sqrtExp3Mod4 p * 2) ≠ 0), zero_pow (by decide : 2 ≠ 0)]
  · rw [hexp, pow_add, ZMod.pow_card_sub_one_eq_one hr, one_mul]

/-- For a prime `p ≡ 3 (mod 4)`, `a : ZMod p` is a square iff `(sqrt3Mod4 p a) ^ 2 = a`. -/
theorem isSquare_iff_sqrt3Mod4_sq {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) (a : ZMod p) :
    IsSquare a ↔ (sqrt3Mod4 p a) ^ 2 = a :=
  ⟨sqrt3Mod4_sq_of_isSquare hp, fun h => ⟨sqrt3Mod4 p a, by rw [← pow_two, h]⟩⟩

/-! ### Canonical SEC 1 point serialization and `x`-coordinate extraction -/

private theorem short_equation_iff {p : ℕ} {a b : ZMod p} (x y : ZMod p) :
    (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Equation x y ↔
      y ^ 2 = x ^ 3 + a * x + b := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [zero_mul, add_zero]

private theorem os2ip_coord {p coordLen : ℕ} [NeZero p] (hple : p ≤ 256 ^ coordLen) (x : ZMod p) :
    os2ip (natToFixedBytesBE coordLen x.val).toList = x.val := by
  rw [os2ip_natToFixedBytesBE, Nat.mod_eq_of_lt (lt_of_lt_of_le (ZMod.val_lt x) hple)]

private theorem coord_bytes_of_os2ip {p coordLen : ℕ} (hple : p ≤ 256 ^ coordLen)
    {bs : List Byte} (hlen : bs.length = coordLen) (hlt : os2ip bs < p) :
    (natToFixedBytesBE coordLen (os2ip bs : ZMod p).val).toList = bs := by
  rw [ZMod.val_natCast_of_lt hlt]
  exact os2ip_injective_of_length_eq (by simp [hlen])
    (by rw [os2ip_natToFixedBytesBE, Nat.mod_eq_of_lt (lt_of_lt_of_le hlt hple)])

private theorem neg_parity_ne {p : ℕ} [NeZero p] (hpodd : p % 2 = 1) {y : ZMod p} (hy : y ≠ 0) :
    (-y).val % 2 ≠ y.val % 2 := by
  have hpos : 0 < y.val := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero y).mp hy)
  have hlt : y.val < p := ZMod.val_lt y
  have hneg : (-y).val = p - y.val := by
    rw [ZMod.neg_val' y, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Canonical SEC 1 uncompressed point encoding: `[0x00]` for infinity, `0x04 || x || y`
(`2 * coordLen + 1` bytes) for finite affine points on `y² = x³ + a x + b`. -/
@[expose] def encodeUncompressed (coordLen : ℕ) {p : ℕ} {a b : ZMod p}
    (P : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point) : List Byte :=
  P.casesOn [0x00] fun x y _ =>
    0x04 :: ((natToFixedBytesBE coordLen x.val).toList ++
      (natToFixedBytesBE coordLen y.val).toList)

/-- Canonical SEC 1 compressed point encoding: `[0x00]` for infinity, `(0x02 | 0x03) || x`
(`coordLen + 1` bytes) for finite affine points, where `0x02` denotes even `y.val` and `0x03`
denotes odd. -/
@[expose] def encodeCompressed (coordLen : ℕ) {p : ℕ} {a b : ZMod p}
    (P : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point) : List Byte :=
  P.casesOn [0x00] fun x y _ =>
    (if y.val % 2 == 0 then 0x02 else 0x03) :: (natToFixedBytesBE coordLen x.val).toList

/-- `encodeUncompressed coordLen 0 = [0x00]`. -/
@[simp, scoped grind =] theorem encodeUncompressed_zero (coordLen : ℕ) {p : ℕ} {a b : ZMod p} :
    encodeUncompressed coordLen (0 : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point) =
      [0x00] := rfl

/-- `encodeCompressed coordLen 0 = [0x00]`. -/
@[simp, scoped grind =] theorem encodeCompressed_zero (coordLen : ℕ) {p : ℕ} {a b : ZMod p} :
    encodeCompressed coordLen (0 : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point) =
      [0x00] := rfl

/-- Byte length of `encodeUncompressed`: `1` for infinity and `2 * coordLen + 1` for finite points.
-/
theorem encodeUncompressed_length (coordLen : ℕ) {p : ℕ} {a b : ZMod p}
    (P : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point) :
    (encodeUncompressed coordLen P).length = if P = 0 then 1 else 2 * coordLen + 1 := by
  cases P with
  | zero => rfl
  | some _ _ _ =>
    simp only [encodeUncompressed, List.length_cons, List.length_append, FixedBytes.length_toList,
      reduceCtorEq, ↓reduceIte, two_mul]

/-- Byte length of `encodeCompressed`: `1` for infinity and `coordLen + 1` for finite points. -/
theorem encodeCompressed_length (coordLen : ℕ) {p : ℕ} {a b : ZMod p}
    (P : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point) :
    (encodeCompressed coordLen P).length = if P = 0 then 1 else coordLen + 1 := by
  cases P with
  | zero => rfl
  | some _ _ _ => simp [encodeCompressed]

/-- Canonical SEC 1 point decoder for `y² = x³ + a x + b` over `ZMod p`, accepting `[0x00]`,
`(coordLen + 1)`-byte compressed encodings (`0x02`/`0x03`), and `(2 * coordLen + 1)`-byte
uncompressed encodings (`0x04`), rejecting non-canonical coordinates (`≥ p`), off-curve or singular
coordinates, and malformed prefixes or lengths. -/
@[expose] def decodeSEC1 (coordLen : ℕ) {p : ℕ} {a b : ZMod p} :
    List Byte → Option (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point
  | [] => none
  | tag :: rest =>
    let W : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, a, b⟩
    if tag == 0x00 && rest.isEmpty then some 0
    else if tag == 0x04 then
      if rest.length == 2 * coordLen then
        if os2ip (rest.take coordLen) < p ∧ os2ip (rest.drop coordLen) < p then
          let x : ZMod p := (os2ip (rest.take coordLen) : ZMod p)
          let y : ZMod p := (os2ip (rest.drop coordLen) : ZMod p)
          if hns : W.toAffine.Nonsingular x y then some (.some x y hns) else none
        else none
      else none
    else if tag == 0x02 || tag == 0x03 then
      if rest.length == coordLen then
        if os2ip rest < p then
          let x : ZMod p := (os2ip rest : ZMod p)
          let rhs : ZMod p := x ^ 3 + a * x + b
          let y0 : ZMod p := sqrt3Mod4 p rhs
          if y0 ^ 2 = rhs then
            let wantOdd : Bool := tag == 0x03
            let y : ZMod p := if (y0.val % 2 == 1) == wantOdd then y0 else -y0
            if (y.val % 2 == 1) == wantOdd then
              if hns : W.toAffine.Nonsingular x y then some (.some x y hns) else none
            else none
          else none
        else none
      else none
    else none

/-- The empty byte list is rejected by `decodeSEC1`. -/
@[simp, scoped grind =] theorem decodeSEC1_nil (coordLen : ℕ) {p : ℕ} {a b : ZMod p} :
    decodeSEC1 (a := a) (b := b) coordLen [] = none := rfl

/-- Decoding an uncompressed SEC 1 encoding always recovers the exact point. -/
@[simp, scoped grind =] theorem decodeSEC1_encodeUncompressed (coordLen : ℕ) {p : ℕ} [NeZero p]
    (hple : p ≤ 256 ^ coordLen) {a b : ZMod p}
    (P : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point) :
    decodeSEC1 coordLen (encodeUncompressed coordLen P) = some P := by
  cases P with
  | zero =>
    change decodeSEC1 coordLen [0x00] = some 0
    simp [decodeSEC1]
  | some x y h =>
    have h04 : ((0x04 : Byte) == 0x00) = false := by decide
    have hlen : ((natToFixedBytesBE coordLen x.val).toList ++
        (natToFixedBytesBE coordLen y.val).toList).length = 2 * coordLen := by
      simp [two_mul]
    simp only [encodeUncompressed, decodeSEC1, h04, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      beq_self_eq_true, hlen, List.take_left', List.drop_left', FixedBytes.length_toList,
      os2ip_coord hple, ZMod.val_lt, and_self, ZMod.natCast_zmod_val, h, ↓reduceDIte]

private theorem pick_parity_root {p : ℕ} [Fact p.Prime] (hpodd : p % 2 = 1) {y y0 : ZMod p}
    (hsq : y0 ^ 2 = y ^ 2) :
    (if ((y0.val % 2 == 1) == (y.val % 2 == 1)) = true then y0 else -y0) = y := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
  · simp
  · rcases eq_or_ne y 0 with rfl | hy
    · simp
    · have hne := neg_parity_ne hpodd hy
      have h1 : (-y).val % 2 < 2 := Nat.mod_lt _ (by decide)
      have h2 : y.val % 2 < 2 := Nat.mod_lt _ (by decide)
      have hbf : (((-y).val % 2 == 1) == (y.val % 2 == 1)) = false := by
        rw [beq_eq_false_iff_ne]
        intro heq
        have hiff : (-y).val % 2 = 1 ↔ y.val % 2 = 1 :=
          eq_iff_iff.mp (by simpa only [beq_iff_eq] using congrArg (· = true) heq)
        omega
      simp [hbf]

/-- Decoding a compressed SEC 1 encoding always recovers the exact point when `p ≡ 3 (mod 4)`. -/
@[simp, scoped grind =] theorem decodeSEC1_encodeCompressed (coordLen : ℕ) {p : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 3) (hple : p ≤ 256 ^ coordLen) {a b : ZMod p}
    (P : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point) :
    decodeSEC1 coordLen (encodeCompressed coordLen P) = some P := by
  cases P with
  | zero =>
    change decodeSEC1 coordLen [0x00] = some 0
    simp [decodeSEC1]
  | some x y h =>
    have heq : y ^ 2 = x ^ 3 + a * x + b := (short_equation_iff x y).mp h.1
    have hsq : (sqrt3Mod4 p (x ^ 3 + a * x + b)) ^ 2 = x ^ 3 + a * x + b :=
      sqrt3Mod4_sq_of_isSquare hp4 ⟨y, by rw [← pow_two, heq]⟩
    have hpick := pick_parity_root (by omega : p % 2 = 1) (hsq.trans heq.symm)
    by_cases hev : y.val % 2 = 0
    · have hwant : ((0x02 : Byte) == 0x03) = (0 == 1) := by decide
      rw [hev] at hpick
      simp only [encodeCompressed, hev, beq_self_eq_true, ↓reduceIte, decodeSEC1,
        show ((0x02 : Byte) == 0x00) = false by decide,
        show ((0x02 : Byte) == 0x04) = false by decide, Bool.false_and, Bool.false_eq_true,
        Bool.true_or, FixedBytes.length_toList, os2ip_coord hple, ZMod.val_lt,
        ZMod.natCast_zmod_val, hsq, ↓reduceDIte, hwant, hpick, h]
    · have hodd : y.val % 2 = 1 := by omega
      rw [hodd, beq_self_eq_true] at hpick
      simp only [encodeCompressed, hodd, show (1 == 0) = false by decide, Bool.false_eq_true,
        ↓reduceIte, decodeSEC1, show ((0x03 : Byte) == 0x00) = false by decide,
        show ((0x03 : Byte) == 0x04) = false by decide,
        show ((0x03 : Byte) == 0x02) = false by decide, Bool.false_and, Bool.false_or,
        beq_self_eq_true, FixedBytes.length_toList, os2ip_coord hple, ZMod.val_lt,
        ZMod.natCast_zmod_val, hsq, ↓reduceDIte, hpick, h]

private theorem sec1Tag_eq_of_parity {p : ℕ} {t : Byte} {y : ZMod p} (ht : t = 0x02 ∨ t = 0x03)
    (hp : ((y.val % 2 == 1) == (t == 0x03)) = true) :
    t = if (y.val % 2 == 0) = true then 0x02 else 0x03 := by
  rcases ht with rfl | rfl
  · have hne1 : y.val % 2 ≠ 1 := by
      simpa [show ((0x02 : Byte) == 0x03) = false by decide] using hp
    have hev : y.val % 2 = 0 := by omega
    simp [hev]
  · have h1 : y.val % 2 = 1 := by
      simpa [show ((0x03 : Byte) == 0x03) = true by decide] using hp
    have hne0 : ¬(y.val % 2 = 0) := by omega
    simp [hne0]

/-- Complete characterization of `decodeSEC1`: a byte string decodes to `P` if and only if it is
the canonical uncompressed or canonical compressed SEC 1 encoding of `P`. Every malformed,
non-canonical (`≥ p`), wrong-length, or off-curve byte string is rejected (`none`). -/
theorem decodeSEC1_eq_some_iff (coordLen : ℕ) {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    (hple : p ≤ 256 ^ coordLen) {a b : ZMod p} (bs : List Byte)
    (P : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point) :
    decodeSEC1 coordLen bs = some P ↔
      bs = encodeUncompressed coordLen P ∨ bs = encodeCompressed coordLen P := by
  constructor
  · intro h
    cases bs with
    | nil => simp [decodeSEC1] at h
    | cons tag rest =>
      dsimp only [decodeSEC1] at h
      split_ifs at h with h00 h04 hlen4 hlt4 hns4 htag hlen2 hlt2 hsq2 hsel2 hpar2 hns2
      · simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h00
        rcases h00 with ⟨rfl, rfl⟩
        cases h
        exact Or.inl rfl
      · cases h
        left
        have hlen : rest.length = 2 * coordLen := beq_iff_eq.mp hlen4
        have hx := coord_bytes_of_os2ip hple (by simp [hlen]; omega) hlt4.1
        have hy := coord_bytes_of_os2ip hple (by simp [hlen]; omega) hlt4.2
        simp only [beq_iff_eq.mp h04, encodeUncompressed, hx, hy, List.take_append_drop]
      all_goals
        cases h
        right
        have ht : tag = 0x02 ∨ tag = 0x03 := by
          simpa only [Bool.or_eq_true, beq_iff_eq] using htag
        have hx := coord_bytes_of_os2ip hple (beq_iff_eq.mp hlen2) hlt2
        simp only [encodeCompressed, hx, List.cons.injEq, and_true]
        exact sec1Tag_eq_of_parity ht ‹_›
  · rintro (rfl | rfl)
    · exact decodeSEC1_encodeUncompressed coordLen hple P
    · exact decodeSEC1_encodeCompressed coordLen hp4 hple P

/-- Serialize the `x`-coordinate of a finite short-Weierstrass point as `coordLen` big-endian
bytes, returning `none` for the point at infinity `0`. -/
@[expose] def encodeXCoord (coordLen : ℕ) {p : ℕ} {a b : ZMod p}
    (P : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point) : Option (List Byte) :=
  P.casesOn none fun x _ _ => some (natToFixedBytesBE coordLen x.val).toList

/-- `encodeXCoord coordLen 0 = none`. -/
@[simp, scoped grind =] theorem encodeXCoord_zero (coordLen : ℕ) {p : ℕ} {a b : ZMod p} :
    encodeXCoord coordLen (0 : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point) =
      none := rfl

/-- `encodeXCoord` returns `none` if and only if `P` is the point at infinity `0`. -/
theorem encodeXCoord_eq_none_iff (coordLen : ℕ) {p : ℕ} {a b : ZMod p}
    (P : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point) :
    encodeXCoord coordLen P = none ↔ P = 0 := by
  cases P with
  | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | some _ _ _ => simp [encodeXCoord]

/-- Every output of `encodeXCoord coordLen` has exact length `coordLen`. -/
theorem length_encodeXCoord (coordLen : ℕ) {p : ℕ} {a b : ZMod p}
    {P : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point} {bs : List Byte}
    (h : encodeXCoord coordLen P = some bs) : bs.length = coordLen := by
  cases P with
  | zero => simp [encodeXCoord] at h
  | some _ _ _ =>
    cases h
    exact FixedBytes.length_toList _

/-- Negating a short-Weierstrass point preserves its `x`-coordinate encoding. -/
@[simp, scoped grind =] theorem encodeXCoord_neg (coordLen : ℕ) {p : ℕ} {a b : ZMod p}
    (P : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point) :
    encodeXCoord coordLen (-P) = encodeXCoord coordLen P := by
  cases P with
  | zero => rfl
  | some _ _ _ =>
    rw [WeierstrassCurve.Affine.Point.neg_some]
    rfl

/-- Two short-Weierstrass points share the same `x`-coordinate serialization if and only if they
are equal or additive inverses (`k = 2` preimage characterization for encoded Diffie–Hellman). -/
theorem encodeXCoord_eq_iff (coordLen : ℕ) {p : ℕ} [Fact p.Prime] (hple : p ≤ 256 ^ coordLen)
    {a b : ZMod p} (P Q : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.Point) :
    encodeXCoord coordLen P = encodeXCoord coordLen Q ↔ P = Q ∨ P = -Q := by
  constructor
  · intro h
    cases P with
    | zero =>
      cases Q with
      | zero => exact Or.inl rfl
      | some _ _ _ => simp [encodeXCoord] at h
    | some x₁ y₁ h₁ =>
      cases Q with
      | zero => simp [encodeXCoord] at h
      | some x₂ y₂ h₂ =>
        simp only [encodeXCoord, Option.some.injEq] at h
        have hx : x₁ = x₂ := by
          have hos := congrArg os2ip h
          rw [os2ip_coord hple, os2ip_coord hple] at hos
          exact ZMod.val_injective p hos
        subst hx
        have heq₁ := (short_equation_iff x₁ y₁).mp h₁.1
        have heq₂ := (short_equation_iff x₁ y₂).mp h₂.1
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (heq₁.trans heq₂.symm) with rfl | rfl
        · exact Or.inl rfl
        · right
          rw [WeierstrassCurve.Affine.Point.neg_some]
          have hnegY : (⟨0, 0, 0, a, b⟩ : WeierstrassCurve (ZMod p)).toAffine.negY x₁ y₂ = -y₂ := by
            simp [WeierstrassCurve.Affine.negY]
          exact (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mpr ⟨rfl, hnegY.symm⟩
  · rintro (rfl | rfl) <;> grind

end Cslib.Crypto.ShortWeierstrassSEC1
