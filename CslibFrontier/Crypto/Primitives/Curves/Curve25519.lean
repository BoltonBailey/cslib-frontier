/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.ByteString.LittleEndian
public import CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.Montgomery
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.NumberTheory.Primality.Pratt
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Curve25519 and the X25519 Diffie–Hellman function

This module formalizes the Montgomery curve `curve25519` and the `X25519` Diffie–Hellman function
specified in RFC 7748 [LangleyHamburgTurner2016], Sections 4.1, 5, and 6.1.

The underlying prime `p25519 = 2 ^ 255 - 19` is kernel-verified prime via `Cslib.Pratt`
(`p25519_prime`), giving the finite field `Fp25519 := ZMod p25519`. The Montgomery curve
`v² = u³ + 486662 u² + u` is instantiated directly on
`Cslib.ForMathlib.MontgomeryCurve Fp25519` (`curve25519`),
together with its canonical base point `(9, basePointV)`.

The executable RFC 7748 Section 5 codecs (`clampScalar`, `clampScalarBytes`, `decodeScalar25519`,
`decodeUCoordinate`, `encodeUCoordinate`, reusing `Cslib.Crypto.bytesToNatLE` and
`Cslib.Crypto.natToBytesLE`) and constant-structure Montgomery ladder (`montgomeryLadder`,
`x25519`, `x25519KeyGen`) operate over `Nat` arithmetic modulo `p25519` using `Nat.powMod` so that
official RFC 7748 test vectors evaluate directly in the kernel. Every step of the Montgomery
ladder is proved to preserve the projective `u`-coordinate representation `RepresentsU` on
`curve25519.toWeierstrass.toAffine.Point`, establishing `montgomeryLadder_eq_uCoord`:
for every scalar `k` and every point `P` on `curve25519.toWeierstrass.toAffine.Point` (including
the identity `0` and the 2-torsion point `(0, 0)`), `montgomeryLadder k (uCoord P).val` computes
the exact `u`-coordinate of `(k % 2 ^ 255) • P`. From this follow unconditional ladder
commutativity (`montgomeryLadder_comm_of_point`) and unconditional X25519 Diffie–Hellman
commutativity (`x25519_dh_comm`).

## Main definitions

* `Cslib.Crypto.Curve25519.p25519`, `Cslib.Crypto.Curve25519.Fp25519`: the Curve25519 prime
  `2 ^ 255 - 19` and its prime field `ZMod p25519`.
* `Cslib.Crypto.Curve25519.fpAdd`, `Cslib.Crypto.Curve25519.fpSub`,
  `Cslib.Crypto.Curve25519.fpMul`, `Cslib.Crypto.Curve25519.fpSq`,
  `Cslib.Crypto.Curve25519.fpPow`, `Cslib.Crypto.Curve25519.fpInv`: executable `Nat` arithmetic
  modulo `p25519`.
* `Cslib.Crypto.Curve25519.curve25519`, `Cslib.Crypto.Curve25519.basePoint`,
  `Cslib.Crypto.Curve25519.basePointWeierstrass`: the Curve25519 Montgomery curve and its
  RFC 7748 Section 4.1 base point.
* `Cslib.Crypto.Curve25519.clampScalar`, `Cslib.Crypto.Curve25519.clampScalarBytes`,
  `Cslib.Crypto.Curve25519.decodeScalar25519`, `Cslib.Crypto.Curve25519.decodeUCoordinate`,
  `Cslib.Crypto.Curve25519.encodeUCoordinate`: RFC 7748 Section 5 scalar clamping and
  `u`-coordinate serialization.
* `Cslib.Crypto.Curve25519.LadderState`, `Cslib.Crypto.Curve25519.ladderStep`,
  `Cslib.Crypto.Curve25519.montgomeryLadder`, `Cslib.Crypto.Curve25519.x25519Base`,
  `Cslib.Crypto.Curve25519.x25519`, `Cslib.Crypto.Curve25519.x25519KeyGen`: RFC 7748 Sections 5
  and 6.1 Montgomery ladder and X25519 Diffie–Hellman operations.
* `Cslib.Crypto.Curve25519.uCoord`, `Cslib.Crypto.Curve25519.RepresentsU`: `u`-coordinate
  projection and projective ladder invariant on `curve25519.toWeierstrass.toAffine.Point`.

## Main results

* `Cslib.Crypto.Curve25519.p25519_prime`: kernel-checked Pratt primality proof of `2 ^ 255 - 19`.
* `Cslib.Crypto.Curve25519.clampScalar_dvd_eight`, `Cslib.Crypto.Curve25519.clampScalar_form`,
  `Cslib.Crypto.Curve25519.bytesToNatLE_clampScalarBytes`: RFC 7748 Section 5 clamping invariants
  and byte/integer agreement.
* `Cslib.Crypto.Curve25519.decodeUCoordinate_encodeUCoordinate`: round-trip law for `u`-coordinate
  encoding and decoding.
* `Cslib.Crypto.Curve25519.montgomeryLadder_eq_uCoord`: the Montgomery ladder computes the exact
  `u`-coordinate of `(k % 2 ^ 255) • P` for every `P : curve25519.toWeierstrass.toAffine.Point`.
* `Cslib.Crypto.Curve25519.montgomeryLadder_comm_of_point`,
  `Cslib.Crypto.Curve25519.montgomeryLadder_comm_all`,
  `Cslib.Crypto.Curve25519.x25519_dh_comm`: unconditional Diffie–Hellman commutativity of
  `montgomeryLadder` (on both curve and quadratic twist) and `x25519`.

## References

* [A. Langley, M. Hamburg and S. Turner, *Elliptic Curves for Security*, RFC 7748,
  January 2016][LangleyHamburgTurner2016], Sections 4.1 (with
  [Errata ID 4730](https://www.rfc-editor.org/errata/eid4730)), 5, and 6.1.
-/

public section

namespace Cslib.Crypto.Curve25519

open Cslib.Crypto WeierstrassCurve Cslib.ForMathlib.WeierstrassCurve
open Cslib.ForMathlib (MontgomeryCurve)

/-! ### Prime field `Fp25519` -/

/-- The Curve25519 field prime `p = 2 ^ 255 - 19` ([LangleyHamburgTurner2016], Section 4.1). -/
@[expose] def p25519 : ℕ := 2 ^ 255 - 19

/-- 53-step Pratt primality certificate for `p25519 = 2 ^ 255 - 19`. -/
private def p25519PrattCert : List Cslib.Pratt.Step :=
  [ ⟨2, 1, []⟩,
    ⟨3, 2, [2]⟩,
    ⟨17, 3, [2, 2, 2, 2]⟩,
    ⟨7, 3, [2, 3]⟩,
    ⟨239, 7, [2, 7, 17]⟩,
    ⟨479, 13, [2, 239]⟩,
    ⟨32573, 2, [2, 2, 17, 479]⟩,
    ⟨65147, 2, [2, 32573]⟩,
    ⟨5, 2, [2, 2]⟩,
    ⟨11, 2, [2, 5]⟩,
    ⟨353, 3, [2, 2, 2, 2, 2, 11]⟩,
    ⟨29, 2, [2, 2, 7]⟩,
    ⟨59, 2, [2, 29]⟩,
    ⟨487, 3, [2, 3, 3, 3, 3, 3]⟩,
    ⟨57467, 2, [2, 59, 487]⟩,
    ⟨13, 2, [2, 2, 3]⟩,
    ⟨131, 2, [2, 5, 13]⟩,
    ⟨132049, 26, [2, 2, 2, 2, 3, 3, 7, 131]⟩,
    ⟨43, 3, [2, 3, 7]⟩,
    ⟨23, 5, [2, 11]⟩,
    ⟨3727, 3, [2, 3, 3, 3, 3, 23]⟩,
    ⟨1923133, 2, [2, 2, 3, 43, 3727]⟩,
    ⟨31, 3, [2, 3, 5]⟩,
    ⟨53, 2, [2, 2, 13]⟩,
    ⟨107, 2, [2, 53]⟩,
    ⟨37, 2, [2, 2, 3, 3]⟩,
    ⟨223, 3, [2, 3, 37]⟩,
    ⟨173, 2, [2, 2, 43]⟩,
    ⟨4153, 5, [2, 2, 2, 3, 173]⟩,
    ⟨41, 6, [2, 2, 2, 5]⟩,
    ⟨1723, 3, [2, 3, 7, 41]⟩,
    ⟨430751, 17, [2, 5, 5, 5, 1723]⟩,
    ⟨31757755568855353, 10, [2, 2, 2, 3, 31, 107, 223, 4153, 430751]⟩,
    ⟨19, 2, [2, 3, 3]⟩,
    ⟨83, 2, [2, 41]⟩,
    ⟨9463, 3, [2, 3, 19, 83]⟩,
    ⟨37853, 2, [2, 2, 9463]⟩,
    ⟨75707, 2, [2, 37853]⟩,
    ⟨2437, 2, [2, 2, 3, 7, 29]⟩,
    ⟨97, 5, [2, 2, 2, 2, 2, 3]⟩,
    ⟨419, 2, [2, 11, 19]⟩,
    ⟨569003, 2, [2, 7, 97, 419]⟩,
    ⟨2773320623, 5, [2, 2437, 569003]⟩,
    ⟨72106336199, 7, [2, 13, 2773320623]⟩,
    ⟨47, 5, [2, 23]⟩,
    ⟨127, 3, [2, 3, 3, 7]⟩,
    ⟨103, 5, [2, 3, 17]⟩,
    ⟨991, 6, [2, 3, 3, 5, 11]⟩,
    ⟨8574133, 2, [2, 2, 3, 7, 103, 991]⟩,
    ⟨1919519569386763, 2, [2, 3, 7, 19, 47, 47, 127, 8574133]⟩,
    ⟨75445702479781427272750846543864801, 7,
      [2, 2, 2, 2, 2, 3, 3, 5, 5, 75707, 72106336199, 1919519569386763]⟩,
    ⟨74058212732561358302231226437062788676166966415465897661863160754340907, 2,
      [2, 3, 353, 57467, 132049, 1923133, 31757755568855353,
        75445702479781427272750846543864801]⟩,
    ⟨57896044618658097711785492504343953926634992332820282019728792003956564819949, 2,
      [2, 2, 3, 65147,
        74058212732561358302231226437062788676166966415465897661863160754340907]⟩ ]

/-- Kernel-verified primality of `p25519 = 2 ^ 255 - 19` via `Cslib.Pratt`. -/
theorem p25519_prime : Nat.Prime p25519 :=
  Cslib.Pratt.prime_of_certifies (cert := p25519PrattCert) (by decide +kernel)

/-- `Fact` instance for primality of `p25519`, supplying `Field (ZMod p25519)`. -/
instance instFactPrimeP25519 : Fact p25519.Prime := ⟨p25519_prime⟩

/-- `NeZero` instance for `p25519`. -/
instance instNeZeroP25519 : NeZero p25519 := ⟨p25519_prime.ne_zero⟩

/-- The Curve25519 prime field `GF(2 ^ 255 - 19)`. -/
abbrev Fp25519 : Type := ZMod p25519

/-- `p25519` is positive. -/
theorem p25519_pos : 0 < p25519 := p25519_prime.pos

/-- `p25519` is congruent to `5` modulo `8`. -/
theorem p25519_mod_eight : p25519 % 8 = 5 := by decide

/-- `p25519` is odd. -/
theorem p25519_odd : p25519 % 2 = 1 := by decide

/-- `p25519 < 2 ^ 255`. -/
theorem p25519_lt_two_pow_255 : p25519 < 2 ^ 255 := by decide

/-- `2 ≠ 0` in `Fp25519`. -/
theorem two_ne_zero_fp25519 : (2 : Fp25519) ≠ 0 := by
  intro h
  have hdvd : p25519 ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p25519).mp h
  have hle : p25519 ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  exact absurd hle (by decide)

/-- `4 ≠ 0` in `Fp25519`. -/
theorem four_ne_zero_fp25519 : (4 : Fp25519) ≠ 0 := by
  rw [show (4 : Fp25519) = 2 * 2 by ring]
  exact mul_ne_zero two_ne_zero_fp25519 two_ne_zero_fp25519

/-- Negation flips the parity of the canonical representative of any nonzero `a : Fp25519`. -/
theorem neg_val_parity_fp25519 {a : Fp25519} (ha : a ≠ 0) :
    (-a).val % 2 = 1 - a.val % 2 := by
  have hval : (-a).val = p25519 - a.val := by
    rw [ZMod.neg_val]
    simp [ha]
  have hlt : a.val < p25519 := a.val_lt
  have hodd : p25519 % 2 = 1 := p25519_odd
  omega

/-- The characteristic of `Fp25519` is `p25519`. -/
theorem ringChar_fp25519 : ringChar Fp25519 = p25519 := ZMod.ringChar_zmod_n p25519

/-- Helper: `Nat` values congruent modulo `p25519` have equal casts in `Fp25519`. -/
theorem natCast_fp25519_eq_iff (a b : ℕ) :
    (a : Fp25519) = (b : Fp25519) ↔ a % p25519 = b % p25519 :=
  ZMod.natCast_eq_natCast_iff' a b p25519

/-! ### Executable `Nat` field arithmetic modulo `p25519` -/

/-- Addition modulo `p25519` on `Nat`. -/
@[expose] def fpAdd (a b : ℕ) : ℕ := (a + b) % p25519

/-- Subtraction modulo `p25519` on `Nat`. -/
@[expose] def fpSub (a b : ℕ) : ℕ := (a % p25519 + p25519 - b % p25519) % p25519

/-- Multiplication modulo `p25519` on `Nat`. -/
@[expose] def fpMul (a b : ℕ) : ℕ := (a * b) % p25519

/-- Squaring modulo `p25519` on `Nat`. -/
@[expose] def fpSq (a : ℕ) : ℕ := (a * a) % p25519

/-- Modular exponentiation modulo `p25519` using `Nat.powMod`. -/
@[expose] def fpPow (a e : ℕ) : ℕ := Nat.powMod a e p25519

/-- Modular inversion modulo `p25519` via Fermat's little theorem `a ^ (p - 2) mod p`, mapping
`0` to `0` in agreement with `ZMod` field inversion. -/
@[expose] def fpInv (a : ℕ) : ℕ := Nat.powMod a (p25519 - 2) p25519

/-- `fpAdd a b` lies strictly below `p25519`. -/
theorem fpAdd_lt (a b : ℕ) : fpAdd a b < p25519 := Nat.mod_lt _ p25519_pos

/-- `fpSub a b` lies strictly below `p25519`. -/
theorem fpSub_lt (a b : ℕ) : fpSub a b < p25519 := Nat.mod_lt _ p25519_pos

/-- `fpMul a b` lies strictly below `p25519`. -/
theorem fpMul_lt (a b : ℕ) : fpMul a b < p25519 := Nat.mod_lt _ p25519_pos

/-- `fpSq a` lies strictly below `p25519`. -/
theorem fpSq_lt (a : ℕ) : fpSq a < p25519 := Nat.mod_lt _ p25519_pos

/-- `fpPow a e` lies strictly below `p25519`. -/
theorem fpPow_lt (a e : ℕ) : fpPow a e < p25519 := by
  rw [fpPow, Nat.powMod_def]
  exact Nat.mod_lt _ p25519_pos

/-- `fpInv a` lies strictly below `p25519`. -/
theorem fpInv_lt (a : ℕ) : fpInv a < p25519 := fpPow_lt a (p25519 - 2)

scoped grind_pattern fpAdd_lt => fpAdd a b
scoped grind_pattern fpSub_lt => fpSub a b
scoped grind_pattern fpMul_lt => fpMul a b
scoped grind_pattern fpSq_lt => fpSq a
scoped grind_pattern fpPow_lt => fpPow a e
scoped grind_pattern fpInv_lt => fpInv a

/-- Casting `fpAdd a b` to `Fp25519` equals `(a : Fp25519) + (b : Fp25519)`. -/
@[simp, scoped grind =] theorem natCast_fpAdd (a b : ℕ) :
    ((fpAdd a b : ℕ) : Fp25519) = (a : Fp25519) + (b : Fp25519) := by
  simp only [fpAdd, ZMod.natCast_mod, Nat.cast_add]

/-- Casting `fpSub a b` to `Fp25519` equals `(a : Fp25519) - (b : Fp25519)`. -/
@[simp, scoped grind =] theorem natCast_fpSub (a b : ℕ) :
    ((fpSub a b : ℕ) : Fp25519) = (a : Fp25519) - (b : Fp25519) := by
  have hle : b % p25519 ≤ a % p25519 + p25519 :=
    le_trans (Nat.le_of_lt (Nat.mod_lt b p25519_pos)) (Nat.le_add_left _ _)
  simp only [fpSub, ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero]

/-- For nonzero canonical `a < p25519`, `fpSub 0 a = p25519 - a`. -/
theorem fpSub_zero_val {a : ℕ} (ha : a < p25519) (hne : a ≠ 0) :
    fpSub 0 a = p25519 - a := by
  unfold fpSub
  rw [Nat.zero_mod, Nat.zero_add, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega)]

/-- Casting `fpMul a b` to `Fp25519` equals `(a : Fp25519) * (b : Fp25519)`. -/
@[simp, scoped grind =] theorem natCast_fpMul (a b : ℕ) :
    ((fpMul a b : ℕ) : Fp25519) = (a : Fp25519) * (b : Fp25519) := by
  simp only [fpMul, ZMod.natCast_mod, Nat.cast_mul]

/-- Casting `fpSq a` to `Fp25519` equals `(a : Fp25519) ^ 2`. -/
@[simp, scoped grind =] theorem natCast_fpSq (a : ℕ) :
    ((fpSq a : ℕ) : Fp25519) = (a : Fp25519) ^ 2 := by
  simp only [fpSq, ZMod.natCast_mod, Nat.cast_mul, sq]

/-- Casting `fpPow a e` to `Fp25519` equals `(a : Fp25519) ^ e`. -/
@[simp, scoped grind =] theorem natCast_fpPow (a e : ℕ) :
    ((fpPow a e : ℕ) : Fp25519) = (a : Fp25519) ^ e := by
  simp only [fpPow, Nat.powMod_def, ZMod.natCast_mod, Nat.cast_pow]

/-- If `Nat.powMod a ((p25519 - 1) / 2) p25519 = p25519 - 1`, then
`(a : Fp25519) ^ ((p25519 - 1) / 2) = -1`. -/
theorem euler_neg_one_of_powMod {a : ℕ}
    (h : Nat.powMod a ((p25519 - 1) / 2) p25519 = p25519 - 1) :
    (a : Fp25519) ^ ((p25519 - 1) / 2) = -1 := by
  have h1 : ((Nat.powMod a ((p25519 - 1) / 2) p25519 : ℕ) : Fp25519) =
      ((p25519 - 1 : ℕ) : Fp25519) := congrArg Nat.cast h
  rw [Nat.powMod_def, ZMod.natCast_mod, Nat.cast_pow,
    Nat.cast_sub (by decide : 1 ≤ p25519), ZMod.natCast_self, Nat.cast_one, zero_sub] at h1
  exact h1

/-- Casting `fpInv a` to `Fp25519` equals `(a : Fp25519)⁻¹` for every `a : ℕ` (including `0`). -/
@[simp, scoped grind =] theorem natCast_fpInv (a : ℕ) :
    ((fpInv a : ℕ) : Fp25519) = (a : Fp25519)⁻¹ := by
  change ((fpPow a (p25519 - 2) : ℕ) : Fp25519) = (a : Fp25519)⁻¹
  rw [natCast_fpPow]
  by_cases ha : (a : Fp25519) = 0
  · rw [ha, inv_zero, zero_pow (by decide : p25519 - 2 ≠ 0)]
  · have h1 : (a : Fp25519) * (a : Fp25519) ^ (p25519 - 2) = 1 := by
      calc (a : Fp25519) * (a : Fp25519) ^ (p25519 - 2)
          = (a : Fp25519) ^ (1 + (p25519 - 2)) := by rw [pow_add, pow_one]
        _ = (a : Fp25519) ^ (p25519 - 1) := by congr 1
        _ = 1 := ZMod.pow_card_sub_one_eq_one ha
    exact (inv_eq_of_mul_eq_one_right h1).symm

/-! ### The Montgomery curve `curve25519` -/

/-- The Montgomery coefficient `A = 486662` of `curve25519`
([LangleyHamburgTurner2016], Section 4.1). -/
@[expose] def montgomeryA : ℕ := 486662

/-- The Montgomery ladder constant `a24 = (A - 2) / 4 = 121665`
([LangleyHamburgTurner2016], Section 5). -/
@[expose] def a24 : ℕ := 121665

/-- `4 * a24 + 2 = montgomeryA`. -/
theorem four_mul_a24_add_two : 4 * a24 + 2 = montgomeryA := by decide

/-- The Montgomery curve `curve25519`: `v² = u³ + 486662 u² + u` over `Fp25519`
([LangleyHamburgTurner2016], Section 4.1). -/
@[expose] def curve25519 : MontgomeryCurve Fp25519 where
  A := (montgomeryA : Fp25519)
  B := 1
  nondegenerate := by
    rw [one_mul]
    intro h
    have hval : (montgomeryA ^ 2 - 4 : ℕ) % p25519 = 0 := by
      have hcast : ((montgomeryA ^ 2 - 4 : ℕ) : Fp25519) = 0 := by
        rw [Nat.cast_sub (by decide : 4 ≤ montgomeryA ^ 2), Nat.cast_pow, Nat.cast_ofNat]
        exact h
      exact (ZMod.natCast_eq_zero_iff _ _).mp hcast |> Nat.mod_eq_zero_of_dvd
    exact absurd hval (by decide)

/-- The `u`-coordinate `9` of the Curve25519 base point
([LangleyHamburgTurner2016], Section 4.1). -/
@[expose] def basePointU : ℕ := 9

/-- The `v`-coordinate of the Curve25519 base point ([LangleyHamburgTurner2016], Section 4.1,
as corrected by [RFC 7748 Errata ID 4730](https://www.rfc-editor.org/errata/eid4730)). -/
@[expose] def basePointV : ℕ :=
  43114425171068552920764898935933967039370386198203806730763910166200978582548

/-- `(basePointU, basePointV)` lies on `curve25519`. -/
theorem basePoint_equation : curve25519.Equation (basePointU : Fp25519) (basePointV : Fp25519) := by
  simp only [MontgomeryCurve.Equation, curve25519, one_mul]
  rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_add,
    ← Nat.cast_add, natCast_fp25519_eq_iff]
  decide +kernel

/-- The canonical Curve25519 base point `(9, basePointV)` on `curve25519`. -/
@[expose] def basePoint : curve25519.Point :=
  .some (basePointU : Fp25519) (basePointV : Fp25519) basePoint_equation

/-- `curve25519.toWeierstrass` is an elliptic curve over `Fp25519`. -/
instance instIsEllipticCurve25519 : curve25519.toWeierstrass.IsElliptic :=
  curve25519.isElliptic_toWeierstrass two_ne_zero_fp25519

/-- The Curve25519 base point as an affine point on `curve25519.toWeierstrass`. -/
@[expose] def basePointWeierstrass : curve25519.toWeierstrass.toAffine.Point :=
  .some (basePointU : Fp25519) (basePointV : Fp25519)
    (by
      have h := curve25519.toWeierstrass_nonsingular_div two_ne_zero_fp25519 basePoint_equation
      simpa only [curve25519, div_one] using h)

/-- `curve25519.toWeierstrass` equals
`Cslib.ForMathlib.WeierstrassCurve.ofCubic (montgomeryA : Fp25519) 1 0`. -/
theorem toWeierstrass_eq_ofCubic :
    curve25519.toWeierstrass =
      Cslib.ForMathlib.WeierstrassCurve.ofCubic (montgomeryA : Fp25519) 1 0 := by
  rw [MontgomeryCurve.toWeierstrass_eq_quadraticTwist]
  change Cslib.ForMathlib.WeierstrassCurve.quadraticTwist
    (Cslib.ForMathlib.WeierstrassCurve.ofCubic (montgomeryA : Fp25519) 1 0) (1 : Fp25519)⁻¹ = _
  rw [inv_one, Cslib.ForMathlib.WeierstrassCurve.quadraticTwist_one]

/-- `montgomeryA + 2 ≠ 0` in `Fp25519`. -/
theorem montgomeryA_add_two_ne_zero : ((montgomeryA : Fp25519) + 2) ≠ 0 := by
  intro h
  have h1 : (montgomeryA + 2 : ℕ) % p25519 = 0 :=
    Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp (by exact_mod_cast h))
  exact absurd h1 (by decide)

/-- `montgomeryA - 2 ≠ 0` in `Fp25519`. -/
theorem montgomeryA_sub_two_ne_zero : ((montgomeryA : Fp25519) - 2) ≠ 0 := by
  intro h
  have h1 : (montgomeryA - 2 : ℕ) % p25519 = 0 :=
    Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp (by
      rw [Nat.cast_sub (by decide : 2 ≤ montgomeryA), Nat.cast_ofNat]
      exact h))
  exact absurd h1 (by decide)

/-! ### RFC 7748 Section 5 scalar clamping and `u`-coordinate codecs -/

/-- RFC 7748 Section 5 scalar clamping on integers: clears bits `0, 1, 2` and bit `255` and sets
bit `254`, producing `2 ^ 254 + 8 * m` with `0 ≤ m < 2 ^ 251`. -/
@[expose] def clampScalar (k : ℕ) : ℕ :=
  2 ^ 254 + 8 * ((k % 2 ^ 254) / 8)

/-- Byte-0 clamping mask (`b &&& 248`, clearing the three least significant bits). -/
@[expose] def clampByte0 (b : Byte) : Byte :=
  ⟨b.val / 8 * 8, by omega⟩

/-- Byte-31 clamping mask (`(b &&& 127) ||| 64`, clearing bit 7 and setting bit 6). -/
@[expose] def clampByte31 (b : Byte) : Byte :=
  ⟨b.val % 64 + 64, by omega⟩

/-- Byte-level RFC 7748 Section 5 scalar clamping on a 32-byte list. -/
@[expose] def clampScalarBytes (k : List Byte) : List Byte :=
  k.mapIdx fun i b =>
    if i = 0 then clampByte0 b
    else if i = 31 then clampByte31 b
    else b

/-- `clampByte0` agrees with bitwise `b &&& 248`. -/
theorem clampByte0_val_eq_land (b : Byte) : (clampByte0 b).val = b.val &&& 248 := by
  fin_cases b <;> decide

/-- `clampByte31` agrees with bitwise `(b &&& 127) ||| 64`. -/
theorem clampByte31_val_eq_land_lor (b : Byte) :
    (clampByte31 b).val = (b.val &&& 127) ||| 64 := by
  fin_cases b <;> decide

/-- `clampScalarBytes` preserves list length. -/
@[simp, scoped grind =] theorem length_clampScalarBytes (k : List Byte) :
    (clampScalarBytes k).length = k.length := by
  simp [clampScalarBytes]

/-- `clampScalar k` is always divisible by `8`. -/
theorem clampScalar_dvd_eight (k : ℕ) : 8 ∣ clampScalar k := by
  unfold clampScalar
  have h254 : 8 ∣ 2 ^ 254 := ⟨2 ^ 251, by decide⟩
  exact Nat.dvd_add h254 (Nat.dvd_mul_right 8 _)

/-- `clampScalar k` is at least `2 ^ 254`. -/
theorem two_pow_254_le_clampScalar (k : ℕ) : 2 ^ 254 ≤ clampScalar k :=
  Nat.le_add_right _ _

/-- `clampScalar k` is strictly below `2 ^ 255`. -/
theorem clampScalar_lt_two_pow_255 (k : ℕ) : clampScalar k < 2 ^ 255 := by
  unfold clampScalar
  have hmod : k % 2 ^ 254 < 2 ^ 254 := Nat.mod_lt _ (by positivity)
  have hdiv : 8 * ((k % 2 ^ 254) / 8) < 2 ^ 254 := by omega
  have h255 : 2 ^ 255 = 2 ^ 254 + 2 ^ 254 := by decide
  omega

scoped grind_pattern two_pow_254_le_clampScalar => clampScalar k
scoped grind_pattern clampScalar_lt_two_pow_255 => clampScalar k

/-- `clampScalar` is idempotent. -/
@[simp, scoped grind =] theorem clampScalar_idempotent (k : ℕ) :
    clampScalar (clampScalar k) = clampScalar k := by
  unfold clampScalar
  have hmod : k % 2 ^ 254 < 2 ^ 254 := Nat.mod_lt _ (by positivity)
  have hlt : 8 * ((k % 2 ^ 254) / 8) < 2 ^ 254 := by omega
  rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt, Nat.mul_div_right _ (by decide : 0 < 8)]

/-- RFC 7748 Section 5 characterization: `clampScalar k = 2 ^ 254 + 8 * m` for `m < 2 ^ 251`. -/
theorem clampScalar_form (k : ℕ) : ∃ m < 2 ^ 251, clampScalar k = 2 ^ 254 + 8 * m := by
  refine ⟨(k % 2 ^ 254) / 8, ?_, rfl⟩
  have hmod : k % 2 ^ 254 < 2 ^ 254 := Nat.mod_lt _ (by positivity)
  have h254 : 2 ^ 254 = 8 * 2 ^ 251 := by decide
  omega

/-- Byte-level `clampScalarBytes` and integer-level `clampScalar` agree on every 32-byte key. -/
theorem bytesToNatLE_clampScalarBytes {k : List Byte} (hk : k.length = 32) :
    bytesToNatLE (clampScalarBytes k) = clampScalar (bytesToNatLE k) := by
  have hk0 : k ≠ [] := by intro h; simp [h] at hk
  obtain ⟨b0, rest, rfl⟩ := List.exists_cons_of_ne_nil hk0
  have hrest_len : rest.length = 31 := by simpa using hk
  have hrest_ne : rest ≠ [] := by intro h; simp [h] at hrest_len
  rcases List.eq_nil_or_concat rest with hnil | ⟨mid, b31, rfl⟩
  · exact absurd hnil hrest_ne
  rw [List.concat_eq_append] at hk hrest_len ⊢
  have hmid_len : mid.length = 30 := by simpa using hrest_len
  have hmap : clampScalarBytes (b0 :: (mid ++ [b31])) =
      clampByte0 b0 :: (mid ++ [clampByte31 b31]) := by
    apply List.ext_getElem
    · simp [clampScalarBytes, hmid_len]
    · intro i hi1 hi2
      simp only [clampScalarBytes, List.getElem_mapIdx]
      rcases i with _ | j
      · simp
      · by_cases hj : j < 30
        · have hj' : j < mid.length := by omega
          simp [hj', show j + 1 ≠ 31 by omega, List.getElem_append_left]
        · have hj30 : j = 30 := by
            simp only [List.length_cons, List.length_append, List.length_nil, hmid_len] at hi2
            omega
          subst hj30
          simp [hmid_len, List.getElem_append_right]
  rw [hmap]
  simp only [bytesToNatLE_cons, bytesToNatLE_append, bytesToNatLE_nil,
    mul_zero, add_zero, hmid_len, clampByte0, clampByte31, clampScalar]
  have hb0 : b0.val < 256 := b0.isLt
  have hb31 : b31.val < 256 := b31.isLt
  have hmid : bytesToNatLE mid < 256 ^ 30 := by
    simpa [hmid_len] using bytesToNatLE_lt_pow mid
  have h254 : (2 : ℕ) ^ 254 = 256 * 256 ^ 30 * 64 := by decide
  have hpow : 256 * (bytesToNatLE mid + 256 ^ 30 * b31.val) =
      256 * bytesToNatLE mid + 256 * 256 ^ 30 * b31.val := by ring
  have hlow : b0.val + 256 * bytesToNatLE mid + 256 * 256 ^ 30 * (b31.val % 64) <
      2 ^ 254 := by
    have h1 : b31.val % 64 < 64 := Nat.mod_lt _ (by decide)
    omega
  have hmod : (b0.val + 256 * (bytesToNatLE mid + 256 ^ 30 * b31.val)) % 2 ^ 254 =
      b0.val + 256 * bytesToNatLE mid + 256 * 256 ^ 30 * (b31.val % 64) := by
    have hsplit : b0.val + 256 * (bytesToNatLE mid + 256 ^ 30 * b31.val) =
        (b0.val + 256 * bytesToNatLE mid + 256 * 256 ^ 30 * (b31.val % 64)) +
          2 ^ 254 * (b31.val / 64) := by
      rw [hpow, h254]
      have := Nat.div_add_mod b31.val 64
      nlinarith
    rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlow]
  rw [hmod]
  have hdiv8 : (b0.val + 256 * bytesToNatLE mid +
      256 * 256 ^ 30 * (b31.val % 64)) / 8 =
      b0.val / 8 + 32 * bytesToNatLE mid + 32 * 256 ^ 30 * (b31.val % 64) := by
    have heq : b0.val + 256 * bytesToNatLE mid + 256 * 256 ^ 30 * (b31.val % 64) =
        b0.val + 8 * (32 * bytesToNatLE mid + 32 * 256 ^ 30 * (b31.val % 64)) := by ring
    rw [heq, Nat.add_mul_div_left _ _ (by decide : 0 < 8)]
    ring
  rw [hdiv8, h254]
  ring

/-- Decode a 32-byte scalar with RFC 7748 Section 5 clamping. -/
@[expose] def decodeScalar25519 (k : List Byte) : ℕ :=
  clampScalar (bytesToNatLE k)

/-- Decode a 32-byte Curve25519 `u`-coordinate, masking the most significant bit (bit 255) and
reducing modulo `p25519` ([LangleyHamburgTurner2016], Section 5). -/
@[expose] def decodeUCoordinate (u : List Byte) : ℕ :=
  (bytesToNatLE u % 2 ^ 255) % p25519

/-- Encode a Curve25519 `u`-coordinate as 32 little-endian bytes, reduced modulo `p25519`
([LangleyHamburgTurner2016], Section 5). -/
@[expose] def encodeUCoordinate (u : ℕ) : List Byte :=
  natToBytesLE 32 (u % p25519)

/-- `encodeUCoordinate u` always has length `32`. -/
@[simp, scoped grind =] theorem length_encodeUCoordinate (u : ℕ) :
    (encodeUCoordinate u).length = 32 :=
  length_natToBytesLE 32 (u % p25519)

/-- `decodeUCoordinate u` always lies strictly below `p25519`. -/
theorem decodeUCoordinate_lt (u : List Byte) : decodeUCoordinate u < p25519 :=
  Nat.mod_lt _ p25519_pos

scoped grind_pattern decodeUCoordinate_lt => decodeUCoordinate u

/-- The encoded `u`-coordinate always has its most significant bit (bit 255) cleared. -/
theorem bytesToNatLE_encodeUCoordinate_lt (u : ℕ) :
    bytesToNatLE (encodeUCoordinate u) < 2 ^ 255 := by
  rw [encodeUCoordinate, bytesToNatLE_natToBytesLE]
  have h1 : u % p25519 < p25519 := Nat.mod_lt _ p25519_pos
  have h2 : p25519 < 256 ^ 32 := by decide
  rw [Nat.mod_eq_of_lt (lt_trans h1 h2)]
  exact lt_trans h1 p25519_lt_two_pow_255

/-- Round-trip: decoding an encoded `u`-coordinate recovers `u % p25519`. -/
@[simp, scoped grind =] theorem decodeUCoordinate_encodeUCoordinate (u : ℕ) :
    decodeUCoordinate (encodeUCoordinate u) = u % p25519 := by
  rw [decodeUCoordinate, Nat.mod_eq_of_lt (bytesToNatLE_encodeUCoordinate_lt u)]
  rw [encodeUCoordinate, bytesToNatLE_natToBytesLE]
  have h1 : u % p25519 < p25519 := Nat.mod_lt _ p25519_pos
  have h2 : p25519 < 256 ^ 32 := by decide
  rw [Nat.mod_eq_of_lt (lt_trans h1 h2), Nat.mod_eq_of_lt h1]

/-- `decodeUCoordinate` ignores bit 255 (high bit of byte 31). -/
theorem decodeUCoordinate_mask_msb (n : ℕ) :
    decodeUCoordinate (natToBytesLE 32 (n + 2 ^ 255)) =
      decodeUCoordinate (natToBytesLE 32 n) := by
  have h256 : (256 : ℕ) ^ 32 = 2 * 2 ^ 255 := by decide
  simp only [decodeUCoordinate, bytesToNatLE_natToBytesLE]
  have hdiv : 2 ^ 255 ∣ 256 ^ 32 := ⟨2, h256⟩
  rw [Nat.mod_mod_of_dvd _ hdiv, Nat.mod_mod_of_dvd _ hdiv, Nat.add_mod_right]

/-! ### RFC 7748 Section 5 Montgomery ladder and X25519 -/

/-- State of the RFC 7748 Section 5 Montgomery ladder: projective coordinates `(x2 : z2)` and
`(x3 : z3)` together with the running swap bit `swap`. -/
structure LadderState where
  /-- Projective `X` coordinate of the first ladder point. -/
  x2 : ℕ
  /-- Projective `Z` coordinate of the first ladder point. -/
  z2 : ℕ
  /-- Projective `X` coordinate of the second ladder point. -/
  x3 : ℕ
  /-- Projective `Z` coordinate of the second ladder point. -/
  z3 : ℕ
  /-- Conditional-swap parity bit tracked across iterations. -/
  swap : Bool
  deriving DecidableEq, Repr

/-- Conditionally swap `(x2, z2)` and `(x3, z3)` in `LadderState`. -/
@[expose] def cswapState (cond : Bool) (st : LadderState) : LadderState :=
  if cond then ⟨st.x3, st.z3, st.x2, st.z2, st.swap⟩ else st

/-- One bit-step of the RFC 7748 Section 5 Montgomery ladder for base `x1` and scalar bit `kt`. -/
@[expose] def ladderStep (x1 : ℕ) (st : LadderState) (kt : Bool) : LadderState :=
  let sw := st.swap != kt
  let st' := cswapState sw st
  let A := fpAdd st'.x2 st'.z2
  let AA := fpSq A
  let B := fpSub st'.x2 st'.z2
  let BB := fpSq B
  let E := fpSub AA BB
  let C := fpAdd st'.x3 st'.z3
  let D := fpSub st'.x3 st'.z3
  let DA := fpMul D A
  let CB := fpMul C B
  let x3' := fpSq (fpAdd DA CB)
  let z3' := fpMul x1 (fpSq (fpSub DA CB))
  let x2' := fpMul AA BB
  let z2' := fpMul E (fpAdd AA (fpMul a24 E))
  ⟨x2', z2', x3', z3', kt⟩

/-- Run `n` steps of the Montgomery ladder from bit `n - 1` down to bit `0`. -/
@[expose] def ladderLoop (x1 k : ℕ) : ℕ → LadderState → LadderState
  | 0, st => st
  | t + 1, st => ladderLoop x1 k t (ladderStep x1 st (k.testBit t))

/-- RFC 7748 Section 5 Montgomery ladder computing the `u`-coordinate of `[k % 2 ^ 255] P(u)`
modulo `p25519`. -/
@[expose] def montgomeryLadder (k u : ℕ) : ℕ :=
  let uMod := u % p25519
  let init : LadderState := ⟨1, 0, uMod, 1, false⟩
  let finalSt := ladderLoop uMod k 255 init
  let res := cswapState finalSt.swap finalSt
  fpMul res.x2 (fpInv res.z2)

/-- `montgomeryLadder k u` always lies strictly below `p25519`. -/
theorem montgomeryLadder_lt (k u : ℕ) : montgomeryLadder k u < p25519 :=
  fpMul_lt _ _

scoped grind_pattern montgomeryLadder_lt => montgomeryLadder k u

/-- Reducing `u` modulo `p25519` leaves `montgomeryLadder k u` unchanged. -/
@[simp, scoped grind =] theorem montgomeryLadder_mod_u (k u : ℕ) :
    montgomeryLadder k (u % p25519) = montgomeryLadder k u := by
  simp [montgomeryLadder]

/-- The 32-byte encoding of the X25519 base point `u = 9`
([LangleyHamburgTurner2016], Section 6.1). -/
@[expose] def x25519Base : List Byte := encodeUCoordinate basePointU

/-- The RFC 7748 Section 5 `X25519(k, u)` scalar-multiplication function on 32-byte strings. -/
@[expose] def x25519 (k u : List Byte) : List Byte :=
  encodeUCoordinate (montgomeryLadder (decodeScalar25519 k) (decodeUCoordinate u))

/-- RFC 7748 Section 6.1 X25519 public-key derivation `X25519(sk, 9)`. -/
@[expose] def x25519KeyGen (sk : List Byte) : List Byte :=
  x25519 sk x25519Base

/-- `x25519 k u` always produces a 32-byte string. -/
@[simp, scoped grind =] theorem length_x25519 (k u : List Byte) :
    (x25519 k u).length = 32 :=
  length_encodeUCoordinate _

/-- `x25519KeyGen sk` always produces a 32-byte public key. -/
@[simp, scoped grind =] theorem length_x25519KeyGen (sk : List Byte) :
    (x25519KeyGen sk).length = 32 :=
  length_x25519 _ _

/-- The 32-byte all-zero string rejected by X25519 `ElementToSharedSecret`
([LangleyHamburgTurner2016], Section 6.1). -/
@[expose] def allZero32 : List Byte := List.replicate 32 0x00

/-- `encodeUCoordinate u = allZero32` if and only if `u ≡ 0 (mod p25519)`. -/
theorem encodeUCoordinate_eq_allZero32_iff (u : ℕ) :
    encodeUCoordinate u = allZero32 ↔ u % p25519 = 0 := by
  constructor
  · intro h
    have hd := congrArg decodeUCoordinate h
    have hz : decodeUCoordinate allZero32 = 0 := by decide
    rwa [decodeUCoordinate_encodeUCoordinate, hz] at hd
  · intro h
    rw [encodeUCoordinate, h]
    decide

/-! ### Algebraic soundness of the Montgomery ladder (parameterized over `B ≠ 0`) -/

/-- The quadratic twist `B v² = u³ + 486662 u² + u` of `curve25519` for any `B ≠ 0`. -/
private def curve25519OfB (B : Fp25519) (hB : B ≠ 0) : MontgomeryCurve Fp25519 where
  A := (montgomeryA : Fp25519)
  B := B
  nondegenerate := mul_ne_zero hB curve25519.discr_ne_zero

/-- The Montgomery `u`-coordinate `M.B * x` on `M.toWeierstrass.toAffine.Point` (sending `0` to
`0`). For `M = curve25519` (`M.B = 1`), this agrees with `uCoord`. -/
private def uCoordOf (M : MontgomeryCurve Fp25519) : M.toWeierstrass.toAffine.Point → Fp25519
  | 0 => 0
  | .some x _ _ => M.B * x

private theorem uCoordOf_zero (M : MontgomeryCurve Fp25519) : uCoordOf M 0 = 0 := rfl

private theorem uCoordOf_some {M : MontgomeryCurve Fp25519} {x y : Fp25519}
    (h : M.toWeierstrass.toAffine.Nonsingular x y) : uCoordOf M (.some x y h) = M.B * x := rfl

private theorem uCoordOf_neg {M : MontgomeryCurve Fp25519} (P : M.toWeierstrass.toAffine.Point) :
    uCoordOf M (-P) = uCoordOf M P := by
  cases P <;> rfl

/-- Projective `u`-coordinate representation invariant on any Montgomery curve `M` over `Fp25519`:
`(X : Z)` represents `0` when `X ≠ 0 ∧ Z = 0`, and represents `.some x y h` when
`Z ≠ 0 ∧ X = (M.B * x) * Z`. -/
private def RepresentsUOf (M : MontgomeryCurve Fp25519) (X Z : Fp25519) :
    M.toWeierstrass.toAffine.Point → Prop
  | 0 => X ≠ 0 ∧ Z = 0
  | .some x _ _ => Z ≠ 0 ∧ X = (M.B * x) * Z

private theorem mul_inv_eq_uCoordOf {M : MontgomeryCurve Fp25519} {X Z : Fp25519}
    {Q : M.toWeierstrass.toAffine.Point} (h : RepresentsUOf M X Z Q) :
    X * Z⁻¹ = uCoordOf M Q := by
  cases Q with
  | zero =>
    change X * Z⁻¹ = uCoordOf M 0
    simp [uCoordOf_zero, h.2]
  | some x y hns =>
    rw [uCoordOf_some, h.2, mul_inv_cancel_right₀ h.1]

private theorem toWeierstrass_negY_ofB (M : MontgomeryCurve Fp25519) (x y : Fp25519) :
    M.toWeierstrass.toAffine.negY x y = -y := by
  simp [Affine.negY, M.toWeierstrass_eq_quadraticTwist, quadraticTwist]

private theorem toWeierstrass_addX_ofB (M : MontgomeryCurve Fp25519) (x₁ x₂ lam : Fp25519) :
    M.toWeierstrass.toAffine.addX x₁ x₂ lam = lam ^ 2 - x₁ - x₂ - M.A / M.B := by
  simp only [Affine.addX, M.toWeierstrass_eq_quadraticTwist, quadraticTwist,
    WeierstrassCurve.toAffine, ofCubic_a₁, ofCubic_a₂, zero_mul, add_zero, div_eq_mul_inv]
  ring

private theorem toWeierstrass_slope_of_ne_ofB (M : MontgomeryCurve Fp25519)
    {x₁ x₂ y₁ y₂ : Fp25519} (hne : x₁ ≠ x₂) :
    M.toWeierstrass.toAffine.slope x₁ x₂ y₁ y₂ = (y₂ - y₁) / (x₂ - x₁) := by
  rw [Affine.slope_of_X_ne hne]
  field_simp [sub_ne_zero.mpr hne, sub_ne_zero.mpr hne.symm]
  ring

private theorem toWeierstrass_slope_double_ofB (M : MontgomeryCurve Fp25519)
    {x y : Fp25519} (hy : y ≠ 0) :
    M.toWeierstrass.toAffine.slope x x y y =
      (3 * x ^ 2 + 2 * (M.A / M.B) * x + 1 / M.B ^ 2) / (2 * y) := by
  have hne : y ≠ M.toWeierstrass.toAffine.negY x y := by
    rw [toWeierstrass_negY_ofB]
    exact fun h => mul_ne_zero two_ne_zero_fp25519 hy (by linear_combination h)
  rw [Affine.slope_of_Y_ne rfl hne]
  simp only [M.toWeierstrass_eq_quadraticTwist, quadraticTwist, WeierstrassCurve.toAffine,
    ofCubic_a₁, ofCubic_a₂, ofCubic_a₃, ofCubic_a₄, Affine.negY, zero_mul, sub_zero,
    div_eq_mul_inv, inv_pow, sub_neg_eq_add, ← two_mul]
  ring

private theorem toWeierstrass_addX_double_ofB (M : MontgomeryCurve Fp25519) {x y : Fp25519}
    (heq : M.toWeierstrass.toAffine.Equation x y) (hy : y ≠ 0) :
    M.B * M.toWeierstrass.toAffine.addX x x (M.toWeierstrass.toAffine.slope x x y y) =
      ((M.B * x) ^ 2 - 1) ^ 2 / (4 * M.B * (M.B * y) ^ 2) := by
  have hB : M.B ≠ 0 := M.B_ne_zero
  have heq' : M.B * (M.B * y) ^ 2 = (M.B * x) ^ 3 + M.A * (M.B * x) ^ 2 + M.B * x :=
    (M.equation_iff_toWeierstrass x y).mpr heq
  rw [toWeierstrass_addX_ofB, toWeierstrass_slope_double_ofB M hy]
  have hden : 4 * M.B * (M.B * y) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero four_ne_zero_fp25519 hB) (pow_ne_zero 2 (mul_ne_zero hB hy))
  have hslope : (3 * x ^ 2 + 2 * (M.A / M.B) * x + 1 / M.B ^ 2) / (2 * y) =
      (3 * (M.B * x) ^ 2 + 2 * M.A * (M.B * x) + 1) / (2 * M.B ^ 2 * y) := by
    field_simp [hB, hy, two_ne_zero_fp25519]
  rw [hslope, eq_div_iff hden]
  have hmul : (M.B * (((3 * (M.B * x) ^ 2 + 2 * M.A * (M.B * x) + 1) / (2 * M.B ^ 2 * y)) ^ 2 -
      x - x - M.A / M.B)) * (4 * M.B * (M.B * y) ^ 2) =
      (3 * (M.B * x) ^ 2 + 2 * M.A * (M.B * x) + 1) ^ 2 -
        (8 * (M.B * x) + 4 * M.A) * (M.B * (M.B * y) ^ 2) := by
    field_simp [hB, hy, two_ne_zero_fp25519]
    ring
  rw [hmul, heq']
  ring

/-- The `u`-coordinate projection on `curve25519.toWeierstrass.toAffine.Point`, sending the point
at infinity `0` to `0`. -/
@[expose] def uCoord : curve25519.toWeierstrass.toAffine.Point → Fp25519
  | 0 => 0
  | .some u _ _ => u

/-- `uCoord 0 = 0`. -/
@[simp, scoped grind =] theorem uCoord_zero : uCoord 0 = 0 := rfl

/-- `uCoord (.some u v h) = u`. -/
@[simp, scoped grind =] theorem uCoord_some {u v : Fp25519}
    (h : curve25519.toWeierstrass.toAffine.Nonsingular u v) :
    uCoord (.some u v h) = u := rfl

/-- `uCoord (-P) = uCoord P`. -/
@[simp, scoped grind =] theorem uCoord_neg (P : curve25519.toWeierstrass.toAffine.Point) :
    uCoord (-P) = uCoord P := by
  cases P <;> rfl

private theorem uCoordOf_curve25519 (P : curve25519.toWeierstrass.toAffine.Point) :
    uCoordOf curve25519 P = uCoord P := by
  cases P <;> simp [uCoordOf, uCoord, curve25519]

/-- Projective `u`-coordinate representation invariant for `curve25519.toWeierstrass.toAffine`:
`(X : Z)` represents `0` when `X ≠ 0 ∧ Z = 0`, and represents `.some u v h` when
`Z ≠ 0 ∧ X = u * Z`. -/
@[expose] def RepresentsU (X Z : Fp25519) : curve25519.toWeierstrass.toAffine.Point → Prop
  | 0 => X ≠ 0 ∧ Z = 0
  | .some u _ _ => Z ≠ 0 ∧ X = u * Z

/-- If `(X : Z)` represents `Q`, then `X * Z⁻¹ = uCoord Q`. -/
theorem mul_inv_eq_uCoord_of_representsU {X Z : Fp25519}
    {Q : curve25519.toWeierstrass.toAffine.Point} (h : RepresentsU X Z Q) :
    X * Z⁻¹ = uCoord Q := by
  rw [← uCoordOf_curve25519]
  exact mul_inv_eq_uCoordOf (by cases Q <;> simpa [RepresentsUOf, RepresentsU, curve25519] using h)

/-- Negation on `curve25519.toWeierstrass.toAffine` acts as `(u, v) ↦ (u, -v)`. -/
theorem toWeierstrass_negY (u v : Fp25519) :
    curve25519.toWeierstrass.toAffine.negY u v = -v :=
  toWeierstrass_negY_ofB curve25519 u v

/-- Affine equation of `curve25519.toWeierstrass`: `v² = u³ + A u² + u`. -/
theorem toWeierstrass_equation_iff (u v : Fp25519) :
    curve25519.toWeierstrass.toAffine.Equation u v ↔
      v ^ 2 = u ^ 3 + (montgomeryA : Fp25519) * u ^ 2 + u := by
  rw [← curve25519.equation_iff_toWeierstrass u v]
  simp [MontgomeryCurve.Equation, curve25519]

/-- Affine `addX` formula on `curve25519.toWeierstrass`. -/
theorem toWeierstrass_addX (u₁ u₂ lam : Fp25519) :
    curve25519.toWeierstrass.toAffine.addX u₁ u₂ lam =
      lam ^ 2 - u₁ - u₂ - (montgomeryA : Fp25519) := by
  simpa [curve25519] using toWeierstrass_addX_ofB curve25519 u₁ u₂ lam

/-- Affine `addY` formula on `curve25519.toWeierstrass`. -/
theorem toWeierstrass_addY (u₁ u₂ v₁ lam : Fp25519) :
    curve25519.toWeierstrass.toAffine.addY u₁ u₂ v₁ lam =
      -(lam * (curve25519.toWeierstrass.toAffine.addX u₁ u₂ lam - u₁) + v₁) := by
  simp [Affine.addY, Affine.negAddY, Affine.negY, toWeierstrass_eq_ofCubic]

/-- Chord slope `(v₂ - v₁) / (u₂ - u₁)` on `curve25519.toWeierstrass` for `u₁ ≠ u₂`. -/
theorem toWeierstrass_slope_of_ne {u₁ u₂ v₁ v₂ : Fp25519} (hne : u₁ ≠ u₂) :
    curve25519.toWeierstrass.toAffine.slope u₁ u₂ v₁ v₂ = (v₂ - v₁) / (u₂ - u₁) :=
  toWeierstrass_slope_of_ne_ofB curve25519 hne

/-- Tangent slope `(3 u² + 2 A u + 1) / (2 v)` on `curve25519.toWeierstrass` for `v ≠ 0`. -/
theorem toWeierstrass_slope_double {u v : Fp25519} (hv : v ≠ 0) :
    curve25519.toWeierstrass.toAffine.slope u u v v =
      (3 * u ^ 2 + 2 * (montgomeryA : Fp25519) * u + 1) / (2 * v) := by
  simpa [curve25519] using toWeierstrass_slope_double_ofB curve25519 hv

/-- Doubling `u`-coordinate formula `(u² - 1)² / (4 v²)` on `curve25519.toWeierstrass`. -/
theorem toWeierstrass_addX_double {u v : Fp25519}
    (heq : curve25519.toWeierstrass.toAffine.Equation u v) (hv : v ≠ 0) :
    curve25519.toWeierstrass.toAffine.addX u u
      (curve25519.toWeierstrass.toAffine.slope u u v v) = (u ^ 2 - 1) ^ 2 / (4 * v ^ 2) := by
  simpa [curve25519] using toWeierstrass_addX_double_ofB curve25519 heq hv

/-- The Montgomery ladder doubling formula preserves `RepresentsUOf M` for every Montgomery curve
`M` over `Fp25519` with `M.A = montgomeryA` (covering both `curve25519` and its twist). -/
private lemma ladderDouble_represents_ofB {M : MontgomeryCurve Fp25519}
    (hA : M.A = (montgomeryA : Fp25519)) {X Z : Fp25519}
    {P : M.toWeierstrass.toAffine.Point} (hP : RepresentsUOf M X Z P) :
    let A := X + Z
    let AA := A ^ 2
    let B := X - Z
    let BB := B ^ 2
    let E := AA - BB
    RepresentsUOf M (AA * BB) (E * (AA + (a24 : Fp25519) * E)) (P + P) := by
  intro A AA B BB E
  have hB : M.B ≠ 0 := M.B_ne_zero
  have h4a24 : (4 : Fp25519) * (a24 : Fp25519) + 2 = (montgomeryA : Fp25519) := by
    simpa using congrArg (Nat.cast (R := Fp25519)) four_mul_a24_add_two
  have hX' : AA * BB = (X ^ 2 - Z ^ 2) ^ 2 := by dsimp [AA, BB, A, B]; ring
  have hZ' : E * (AA + (a24 : Fp25519) * E) =
      4 * X * Z * (X ^ 2 + (montgomeryA : Fp25519) * X * Z + Z ^ 2) := by
    dsimp [E, AA, BB, A, B]
    linear_combination 4 * X ^ 2 * Z ^ 2 * h4a24
  cases P with
  | zero =>
    change RepresentsUOf M (AA * BB) (E * (AA + (a24 : Fp25519) * E)) (0 + 0)
    rw [add_zero]
    rcases hP with ⟨hX0, rfl⟩
    exact ⟨by rw [hX']; simp [hX0], by rw [hZ']; simp⟩
  | some x y hns =>
    rcases hP with ⟨hZ0, rfl⟩
    set u := M.B * x
    have heq : M.B * (M.B * y) ^ 2 = u ^ 3 + (montgomeryA : Fp25519) * u ^ 2 + u := by
      simpa [MontgomeryCurve.Equation, u, hA] using (M.equation_iff_toWeierstrass x y).mpr hns.1
    by_cases hy : y = 0
    · rw [Affine.Point.add_of_Y_eq rfl (by rw [toWeierstrass_negY_ofB, hy, neg_zero])]
      have hcub : u * (u ^ 2 + (montgomeryA : Fp25519) * u + 1) = 0 := by
        linear_combination -heq + M.B ^ 3 * y * hy
      refine ⟨?_, by rw [hZ']; linear_combination 4 * Z ^ 4 * hcub⟩
      have hu1 : u ^ 2 - 1 ≠ 0 := fun hu1 => by
        rcases sq_eq_one_iff.mp (sub_eq_zero.mp hu1) with hu | hu <;> rw [hu] at hcub
        · exact montgomeryA_add_two_ne_zero (by linear_combination hcub)
        · exact montgomeryA_sub_two_ne_zero (by linear_combination hcub)
      rw [hX', show (u * Z) ^ 2 - Z ^ 2 = (u ^ 2 - 1) * Z ^ 2 by ring]
      exact pow_ne_zero 2 (mul_ne_zero hu1 (pow_ne_zero 2 hZ0))
    · have hne : y ≠ M.toWeierstrass.toAffine.negY x y := by
        rw [toWeierstrass_negY_ofB]
        exact fun h => mul_ne_zero two_ne_zero_fp25519 hy (by linear_combination h)
      rw [Affine.Point.add_some (fun ⟨_, h⟩ => hne h)]
      have hZval : E * (AA + (a24 : Fp25519) * E) = 4 * M.B * (M.B * y) ^ 2 * Z ^ 4 := by
        rw [hZ']
        linear_combination -4 * Z ^ 4 * heq
      have hden : 4 * M.B * (M.B * y) ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero four_ne_zero_fp25519 hB) (pow_ne_zero 2 (mul_ne_zero hB hy))
      refine ⟨by rw [hZval]; exact mul_ne_zero hden (pow_ne_zero 4 hZ0), ?_⟩
      rw [toWeierstrass_addX_double_ofB M hns.1 hy, hX', hZval]
      field_simp [hden, four_ne_zero_fp25519]
      dsimp only [u]
      ring

/-- Differential-addition `u`-coordinate identity on any Montgomery curve `M` over `Fp25519`. -/
private theorem diffAdd_uCoordOf_identity {M : MontgomeryCurve Fp25519} {x₂ y₂ x₃ y₃ : Fp25519}
    (h₂ : M.toWeierstrass.toAffine.Nonsingular x₂ y₂)
    (h₃ : M.toWeierstrass.toAffine.Nonsingular x₃ y₃) (hne : x₂ ≠ x₃) :
    uCoordOf M (Affine.Point.some x₂ y₂ h₂ + Affine.Point.some x₃ y₃ h₃) *
      uCoordOf M (Affine.Point.some x₃ y₃ h₃ - Affine.Point.some x₂ y₂ h₂) *
      (M.B * x₃ - M.B * x₂) ^ 2 = (M.B * x₂ * (M.B * x₃) - 1) ^ 2 := by
  have hB : M.B ≠ 0 := M.B_ne_zero
  set u₂ := M.B * x₂
  set v₂ := M.B * y₂
  set u₃ := M.B * x₃
  set v₃ := M.B * y₃
  have heq₂ : M.B * v₂ ^ 2 = u₂ ^ 3 + M.A * u₂ ^ 2 + u₂ :=
    (M.equation_iff_toWeierstrass x₂ y₂).mpr h₂.1
  have heq₃ : M.B * v₃ ^ 2 = u₃ ^ 3 + M.A * u₃ ^ 2 + u₃ :=
    (M.equation_iff_toWeierstrass x₃ y₃).mpr h₃.1
  have hu_ne : u₂ ≠ u₃ := fun h => hne (mul_left_cancel₀ hB h)
  have hplus : uCoordOf M (Affine.Point.some x₂ y₂ h₂ + Affine.Point.some x₃ y₃ h₃) =
      M.B * ((v₃ - v₂) / (u₃ - u₂)) ^ 2 - u₂ - u₃ - M.A := by
    rw [Affine.Point.add_some (fun ⟨h, _⟩ => hne h), uCoordOf_some, toWeierstrass_addX_ofB,
      toWeierstrass_slope_of_ne_ofB M hne]
    dsimp only [u₂, v₂, u₃, v₃]
    field_simp [hB, sub_ne_zero.mpr hne, sub_ne_zero.mpr hne.symm]
  have hminus : uCoordOf M (Affine.Point.some x₃ y₃ h₃ - Affine.Point.some x₂ y₂ h₂) =
      M.B * ((-v₂ - v₃) / (u₂ - u₃)) ^ 2 - u₃ - u₂ - M.A := by
    rw [sub_eq_add_neg, Affine.Point.neg_some,
      Affine.Point.add_some (fun ⟨h, _⟩ => hne.symm h), uCoordOf_some, toWeierstrass_addX_ofB,
      toWeierstrass_slope_of_ne_ofB M hne.symm, toWeierstrass_negY_ofB]
    dsimp only [u₂, v₂, u₃, v₃]
    field_simp [hB, sub_ne_zero.mpr hne, sub_ne_zero.mpr hne.symm]
  rw [hplus, hminus]
  field_simp [sub_ne_zero.mpr hu_ne, sub_ne_zero.mpr hu_ne.symm]
  trans (M.B * v₂ ^ 2 + M.B * v₃ ^ 2 - (M.A + u₂ + u₃) * (u₂ - u₃) ^ 2) ^ 2 -
      4 * (M.B * v₂ ^ 2) * (M.B * v₃ ^ 2)
  · ring
  · rw [heq₂, heq₃]
    ring

/-- Differential-addition identity on `curve25519.toWeierstrass.toAffine`: for affine points
`P = (u₂, v₂)` and `Q = (u₃, v₃)` with `u₂ ≠ u₃`,
`u(P + Q) * u(Q - P) * (u₃ - u₂)² = (u₂ * u₃ - 1)²`. -/
theorem diffAdd_uCoord_identity {u₂ v₂ u₃ v₃ : Fp25519}
    (h₂ : curve25519.toWeierstrass.toAffine.Nonsingular u₂ v₂)
    (h₃ : curve25519.toWeierstrass.toAffine.Nonsingular u₃ v₃)
    (hne : u₂ ≠ u₃) :
    uCoord (Affine.Point.some u₂ v₂ h₂ + Affine.Point.some u₃ v₃ h₃) *
      uCoord (Affine.Point.some u₃ v₃ h₃ - Affine.Point.some u₂ v₂ h₂) * (u₃ - u₂) ^ 2 =
      (u₂ * u₃ - 1) ^ 2 := by
  rw [← uCoordOf_curve25519, ← uCoordOf_curve25519]
  have hid := diffAdd_uCoordOf_identity (M := curve25519) h₂ h₃ hne
  simpa only [show curve25519.B = 1 from rfl, one_mul] using hid

private lemma ladderDiffAdd_zero_case {M : MontgomeryCurve Fp25519} {Xa Xb Zb u₁ x y : Fp25519}
    {hns : M.toWeierstrass.toAffine.Nonsingular x y} (hu₁ : u₁ ≠ 0) (hXa : Xa ≠ 0)
    (hZb : Zb ≠ 0) (hXb : Xb = M.B * x * Zb) (hu : M.B * x = u₁) :
    RepresentsUOf M (4 * (Xa * Xb - 0 * Zb) ^ 2) (4 * u₁ * (Xa * Zb - 0 * Xb) ^ 2)
      (.some x y hns) := by
  dsimp only [RepresentsUOf]
  rw [hXb, hu]
  refine ⟨?_, by ring⟩
  rw [show Xa * Zb - 0 * (u₁ * Zb) = Xa * Zb by ring]
  exact mul_ne_zero (mul_ne_zero four_ne_zero_fp25519 hu₁) (pow_ne_zero 2 (mul_ne_zero hXa hZb))

private lemma ladderDiffAdd_same_x {M : MontgomeryCurve Fp25519}
    (hA : M.A = (montgomeryA : Fp25519)) {Z₂ Z₃ u₁ x₂ y₂ y₃ : Fp25519}
    {h₂ : M.toWeierstrass.toAffine.Nonsingular x₂ y₂}
    {h₃ : M.toWeierstrass.toAffine.Nonsingular x₂ y₃}
    (hu₁ : u₁ ≠ 0) (hZ₂ : Z₂ ≠ 0) (hZ₃ : Z₃ ≠ 0)
    (huDiff : uCoordOf M (.some x₂ y₃ h₃ - .some x₂ y₂ h₂) = u₁) :
    RepresentsUOf M (4 * (M.B * x₂ * Z₂ * (M.B * x₂ * Z₃) - Z₂ * Z₃) ^ 2)
      (4 * u₁ * (M.B * x₂ * Z₂ * Z₃ - Z₂ * (M.B * x₂ * Z₃)) ^ 2)
      (.some x₂ y₂ h₂ + .some x₂ y₃ h₃) := by
  have hy3 : y₃ ^ 2 = y₂ ^ 2 := mul_left_cancel₀ (pow_ne_zero 3 M.B_ne_zero) <| by
    have e2 : M.B * (M.B * y₂) ^ 2 = _ := (M.equation_iff_toWeierstrass x₂ y₂).mpr h₂.1
    have e3 : M.B * (M.B * y₃) ^ 2 = _ := (M.equation_iff_toWeierstrass x₂ y₃).mpr h₃.1
    linear_combination e3 - e2
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy3 with rfl | rfl
  · rw [sub_self, uCoordOf_zero] at huDiff; exact absurd huDiff.symm hu₁
  · rw [Affine.Point.add_of_Y_eq rfl (by rw [toWeierstrass_negY_ofB, neg_neg])]
    have hu_sq : (M.B * x₂) ^ 2 - 1 ≠ 0 := fun hsq1 => by
      have hdbl := mul_inv_eq_uCoordOf (ladderDouble_represents_ofB hA (X := M.B * x₂) (Z := 1)
        (P := .some x₂ y₂ h₂) ⟨one_ne_zero, by ring⟩)
      have h2P : -((.some x₂ y₂ h₂ : M.toWeierstrass.toAffine.Point) + .some x₂ y₂ h₂) =
          .some x₂ (-y₂) h₃ - .some x₂ y₂ h₂ := by
        rw [show (Affine.Point.some x₂ (-y₂) h₃ : M.toWeierstrass.toAffine.Point) =
          -(.some x₂ y₂ h₂) by simp only [Affine.Point.neg_some, toWeierstrass_negY_ofB]]; abel
      rw [(uCoordOf_neg _).symm.trans ((congrArg (uCoordOf M) h2P).trans huDiff),
        show (M.B * x₂ + 1) ^ 2 * (M.B * x₂ - 1) ^ 2 = ((M.B * x₂) ^ 2 - 1) ^ 2 by ring,
        hsq1, zero_pow two_ne_zero, zero_mul] at hdbl
      exact hu₁ hdbl.symm
    refine ⟨?_, by ring⟩
    rw [show M.B * x₂ * Z₂ * (M.B * x₂ * Z₃) - Z₂ * Z₃ = ((M.B * x₂) ^ 2 - 1) * (Z₂ * Z₃) by ring]
    exact mul_ne_zero four_ne_zero_fp25519 (pow_ne_zero 2 (mul_ne_zero hu_sq (mul_ne_zero hZ₂ hZ₃)))

/-- The Montgomery ladder differential-addition formula preserves `RepresentsUOf M` whenever
`Q - P = ± P₁` for an affine point `P₁ = (x₁, y₁)` with `u₁ = M.B * x₁ ≠ 0`. -/
private lemma ladderDiffAdd_represents_ofB {M : MontgomeryCurve Fp25519}
    (hA : M.A = (montgomeryA : Fp25519)) {X₂ Z₂ X₃ Z₃ x₁ y₁ : Fp25519}
    {P Q : M.toWeierstrass.toAffine.Point}
    (h₁ : M.toWeierstrass.toAffine.Nonsingular x₁ y₁) (hu₁ : M.B * x₁ ≠ 0)
    (hP : RepresentsUOf M X₂ Z₂ P) (hQ : RepresentsUOf M X₃ Z₃ Q)
    (hdiff : Q - P = .some x₁ y₁ h₁ ∨ Q - P = -(.some x₁ y₁ h₁)) :
    let A := X₂ + Z₂
    let B := X₂ - Z₂
    let C := X₃ + Z₃
    let D := X₃ - Z₃
    let DA := D * A
    let CB := C * B
    RepresentsUOf M ((DA + CB) ^ 2) ((M.B * x₁) * (DA - CB) ^ 2) (P + Q) := by
  intro A B C D DA CB; dsimp only [DA, CB, A, B, C, D]
  rw [show ((X₃ - Z₃) * (X₂ + Z₂) + (X₃ + Z₃) * (X₂ - Z₂)) ^ 2 =
        4 * (X₂ * X₃ - Z₂ * Z₃) ^ 2 by ring,
      show (M.B * x₁) * ((X₃ - Z₃) * (X₂ + Z₂) - (X₃ + Z₃) * (X₂ - Z₂)) ^ 2 =
        4 * (M.B * x₁) * (X₂ * Z₃ - Z₂ * X₃) ^ 2 by ring]
  have huDiff : uCoordOf M (Q - P) = M.B * x₁ :=
    hdiff.elim (fun h => h ▸ rfl) fun h => h ▸ uCoordOf_neg _
  cases P with
  | zero =>
    change RepresentsUOf M _ _ (0 + Q); rw [zero_add]; rcases hP with ⟨hX₂, rfl⟩
    cases Q with
    | zero => exact absurd ((sub_self (0 : M.toWeierstrass.toAffine.Point) ▸ huDiff).symm) hu₁
    | some x₃ y₃ h₃ =>
      exact ladderDiffAdd_zero_case hu₁ hX₂ hQ.1 hQ.2 (by
        change uCoordOf M (.some x₃ y₃ h₃ - 0) = _ at huDiff
        rwa [sub_zero, uCoordOf_some] at huDiff)
  | some x₂ y₂ h₂ =>
    cases Q with
    | zero =>
      change RepresentsUOf M _ _ (.some x₂ y₂ h₂ + 0); rw [add_zero]; rcases hQ with ⟨hX₃, rfl⟩
      rw [show X₂ * X₃ - Z₂ * 0 = X₃ * X₂ - 0 * Z₂ by ring,
        show (X₂ * 0 - Z₂ * X₃) ^ 2 = (X₃ * Z₂ - 0 * X₂) ^ 2 by ring]
      exact ladderDiffAdd_zero_case hu₁ hX₃ hP.1 hP.2 (by
        change uCoordOf M (0 - .some x₂ y₂ h₂) = _ at huDiff
        rwa [zero_sub, uCoordOf_neg, uCoordOf_some] at huDiff)
    | some x₃ y₃ h₃ =>
      rcases hP with ⟨hZ₂, rfl⟩; rcases hQ with ⟨hZ₃, rfl⟩
      by_cases hx23 : x₂ = x₃
      · subst hx23; exact ladderDiffAdd_same_x hA hu₁ hZ₂ hZ₃ huDiff
      · have hid := diffAdd_uCoordOf_identity h₂ h₃ hx23
        rw [Affine.Point.add_some (fun ⟨h, _⟩ => hx23 h)] at hid ⊢
        rw [huDiff, uCoordOf_some] at hid
        refine ⟨?_, by linear_combination -4 * (Z₂ * Z₃) ^ 2 * hid⟩
        rw [show M.B * x₂ * Z₂ * Z₃ - Z₂ * (M.B * x₃ * Z₃) =
            (M.B * (x₂ - x₃)) * (Z₂ * Z₃) by ring]
        exact mul_ne_zero (mul_ne_zero four_ne_zero_fp25519 hu₁)
          (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero M.B_ne_zero (sub_ne_zero.mpr hx23))
            (mul_ne_zero hZ₂ hZ₃)))

/-- Unswapped pair of projective points held in a `LadderState` (accounting for `st.swap`). -/
private def ladderInvariantOf (M : MontgomeryCurve Fp25519) (P₁ : M.toWeierstrass.toAffine.Point)
    (m : ℕ) (st : LadderState) : Prop :=
  let s := cswapState st.swap st
  RepresentsUOf M (s.x2 : Fp25519) (s.z2 : Fp25519) (m • P₁) ∧
    RepresentsUOf M (s.x3 : Fp25519) (s.z3 : Fp25519) ((m + 1) • P₁)

private lemma ladderStep_preserves_invariant_ofB {M : MontgomeryCurve Fp25519}
    (hA : M.A = (montgomeryA : Fp25519)) {x₁ y₁ : Fp25519}
    (h₁ : M.toWeierstrass.toAffine.Nonsingular x₁ y₁) (hu₁ : M.B * x₁ ≠ 0)
    (m : ℕ) (st : LadderState) (kt : Bool)
    (hinv : ladderInvariantOf M (.some x₁ y₁ h₁) m st) :
    ladderInvariantOf M (.some x₁ y₁ h₁) (2 * m + kt.toNat)
      (ladderStep (M.B * x₁).val st kt) := by
  have hcswap : cswapState (st.swap != kt) st = cswapState kt (cswapState st.swap st) := by
    cases st.swap <;> cases kt <;> rfl
  rcases hinv with ⟨hR0, hR1⟩
  have hcast : (((M.B * x₁).val : ℕ) : Fp25519) = M.B * x₁ := ZMod.natCast_zmod_val _
  dsimp only [ladderInvariantOf, ladderStep]
  rw [hcswap]
  cases kt
  · simp only [cswapState, Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, add_zero,
      natCast_fpMul, natCast_fpSq, natCast_fpAdd, natCast_fpSub, hcast]
    refine ⟨?_, ?_⟩
    · rw [two_mul, add_nsmul]
      exact ladderDouble_represents_ofB hA hR0
    · rw [show 2 * m + 1 = m + (m + 1) by omega, add_nsmul]
      exact ladderDiffAdd_represents_ofB hA h₁ hu₁ hR0 hR1
        (Or.inl (by rw [add_nsmul, one_nsmul, add_sub_cancel_left]))
  · simp only [cswapState, ↓reduceIte, Bool.toNat_true, natCast_fpMul, natCast_fpSq,
      natCast_fpAdd, natCast_fpSub, hcast]
    refine ⟨?_, ?_⟩
    · rw [show 2 * m + 1 = (m + 1) + m by omega, add_nsmul]
      exact ladderDiffAdd_represents_ofB hA h₁ hu₁ hR1 hR0
        (Or.inr (by rw [add_nsmul, one_nsmul, sub_add_cancel_left]))
    · rw [show 2 * m + 1 + 1 = (m + 1) + (m + 1) by omega, add_nsmul]
      exact ladderDouble_represents_ofB hA hR1

private lemma ladderLoop_preserves_invariant_ofB {M : MontgomeryCurve Fp25519}
    (hA : M.A = (montgomeryA : Fp25519)) {x₁ y₁ : Fp25519}
    (h₁ : M.toWeierstrass.toAffine.Nonsingular x₁ y₁) (hu₁ : M.B * x₁ ≠ 0) (k : ℕ) :
    ∀ (n m : ℕ) (st : LadderState),
    ladderInvariantOf M (.some x₁ y₁ h₁) m st →
    ladderInvariantOf M (.some x₁ y₁ h₁) (m * 2 ^ n + k % 2 ^ n)
      (ladderLoop (M.B * x₁).val k n st)
  | 0, m, st, hinv => by simpa [ladderLoop, Nat.mod_one] using hinv
  | t + 1, m, st, hinv => by
    have htb : (k.testBit t).toNat = k / 2 ^ t % 2 := by
      rcases Nat.mod_two_eq_zero_or_one (k / 2 ^ t) with h | h <;>
        simp [Nat.testBit_eq_decide_div_mod_eq, h]
    have hidx : (2 * m + (k.testBit t).toNat) * 2 ^ t + k % 2 ^ t =
        m * 2 ^ (t + 1) + k % 2 ^ (t + 1) := by
      rw [htb, Nat.pow_succ, Nat.mod_mul]
      ring
    rw [ladderLoop, ← hidx]
    exact ladderLoop_preserves_invariant_ofB hA h₁ hu₁ k t _ _
      (ladderStep_preserves_invariant_ofB hA h₁ hu₁ m st (k.testBit t) hinv)

/-- The Montgomery ladder on `u = 0` always outputs `0` (for every scalar `k : ℕ`). -/
@[simp, scoped grind =] theorem montgomeryLadder_zero_right (k : ℕ) :
    montgomeryLadder k 0 = 0 := by
  have hstep_z2_zero : ∀ (st : LadderState) (kt : Bool),
      (cswapState (st.swap != kt) st).z2 = 0 →
      (ladderStep 0 st kt).z2 = 0 ∧ (ladderStep 0 st kt).z3 = 0 := by
    intro st kt hz'
    have hE : fpSub (fpSq (fpAdd (cswapState (st.swap != kt) st).x2 0))
        (fpSq (fpSub (cswapState (st.swap != kt) st).x2 0)) = 0 := by
      have hcast : ((fpSub (fpSq (fpAdd (cswapState (st.swap != kt) st).x2 0))
          (fpSq (fpSub (cswapState (st.swap != kt) st).x2 0)) : ℕ) : Fp25519) = 0 := by
        simp only [natCast_fpSub, natCast_fpSq, natCast_fpAdd, Nat.cast_zero, add_zero, sub_zero,
          sub_self]
      have hval := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast, Nat.mod_eq_of_lt (fpSub_lt _ _), ZMod.val_zero] at hval
    simp only [ladderStep, hz', hE, fpMul, Nat.zero_mul, Nat.zero_mod, and_self]
  have hloop_zero : ∀ (n : ℕ) (st : LadderState),
      st.z2 = 0 → st.z3 = 0 →
      (ladderLoop 0 k n st).z2 = 0 ∧ (ladderLoop 0 k n st).z3 = 0 := by
    intro n
    induction n with
    | zero =>
      intro st h2 h3
      exact ⟨h2, h3⟩
    | succ t ih =>
      intro st h2 h3
      rw [ladderLoop]
      have hz' : (cswapState (st.swap != k.testBit t) st).z2 = 0 := by
        unfold cswapState
        split_ifs <;> assumption
      exact ih _ (hstep_z2_zero st _ hz').1 (hstep_z2_zero st _ hz').2
  have hfirst : ∀ t : ℕ, (ladderStep 0 ⟨1, 0, 0, 1, false⟩ (k.testBit t)).z2 = 0 ∧
      (ladderStep 0 ⟨1, 0, 0, 1, false⟩ (k.testBit t)).z3 = 0 := by
    intro t
    cases k.testBit t
    · exact hstep_z2_zero ⟨1, 0, 0, 1, false⟩ false rfl
    · have hE : fpSub (fpSq (fpAdd 0 1)) (fpSq (fpSub 0 1)) = 0 := by
        have hcast : ((fpSub (fpSq (fpAdd 0 1)) (fpSq (fpSub 0 1)) : ℕ) : Fp25519) = 0 := by
          simp only [natCast_fpSub, natCast_fpSq, natCast_fpAdd, Nat.cast_zero, Nat.cast_one,
            zero_add, zero_sub, one_pow, neg_sq, sub_self]
        have hval := congrArg ZMod.val hcast
        rwa [ZMod.val_natCast, Nat.mod_eq_of_lt (fpSub_lt _ _), ZMod.val_zero] at hval
      have hsw : cswapState (false != true) ⟨1, 0, 0, 1, false⟩ = ⟨0, 1, 1, 0, false⟩ := rfl
      simp only [ladderStep, hsw, hE, fpMul, Nat.zero_mul, Nat.zero_mod, and_self]
  have hloop_init : ∀ n : ℕ, 0 < n → (ladderLoop 0 k n ⟨1, 0, 0, 1, false⟩).z2 = 0 ∧
      (ladderLoop 0 k n ⟨1, 0, 0, 1, false⟩).z3 = 0 := by
    intro n hn
    cases n with
    | zero => omega
    | succ m =>
      rw [ladderLoop]
      exact hloop_zero m _ (hfirst m).1 (hfirst m).2
  have hfpInv0 : fpInv 0 = 0 := by
    have h := congrArg ZMod.val (natCast_fpInv 0)
    simpa only [Nat.cast_zero, inv_zero, ZMod.val_zero, ZMod.val_natCast,
      Nat.mod_eq_of_lt (fpInv_lt 0)] using h
  have hfinish : ∀ st : LadderState, st.z2 = 0 → st.z3 = 0 →
      fpMul (cswapState st.swap st).x2 (fpInv (cswapState st.swap st).z2) = 0 := by
    intro st h2 h3
    have hz : (cswapState st.swap st).z2 = 0 := by
      unfold cswapState
      split_ifs
      · exact h3
      · exact h2
    rw [hz, hfpInv0, fpMul, Nat.mul_zero, Nat.zero_mod]
  have hfinal := hloop_init 255 (by decide)
  unfold montgomeryLadder
  simp only [Nat.zero_mod]
  exact hfinish _ hfinal.1 hfinal.2

/-- Soundness of the RFC 7748 Montgomery ladder on any Montgomery curve `M` over `Fp25519` with
`M.A = montgomeryA` (covering both `curve25519` and its quadratic twists). -/
private theorem montgomeryLadder_eq_uCoordOf {M : MontgomeryCurve Fp25519}
    (hA : M.A = (montgomeryA : Fp25519)) (P : M.toWeierstrass.toAffine.Point) (k : ℕ) :
    (montgomeryLadder k (uCoordOf M P).val : Fp25519) = uCoordOf M ((k % 2 ^ 255) • P) := by
  cases P with
  | zero =>
    change (montgomeryLadder k (uCoordOf M 0).val : Fp25519) = uCoordOf M ((k % 2 ^ 255) • 0)
    simp [uCoordOf_zero]
  | some x₁ y₁ h₁ =>
    rw [uCoordOf_some]
    by_cases hu₁ : M.B * x₁ = 0
    · have hx₁ : x₁ = 0 := (mul_eq_zero.mp hu₁).resolve_left M.B_ne_zero
      subst hx₁
      have heq := (M.equation_iff_toWeierstrass 0 y₁).mpr h₁.1
      change M.B * (M.B * y₁) ^ 2 = _ at heq
      have hy₁ : y₁ = 0 := by
        have hby : (M.B * y₁) ^ 2 = 0 :=
          (mul_eq_zero.mp (by linear_combination heq : M.B * (M.B * y₁) ^ 2 = 0)).resolve_left
            M.B_ne_zero
        exact (mul_eq_zero.mp (sq_eq_zero_iff.mp hby)).resolve_left M.B_ne_zero
      subst hy₁
      have h2 : (Affine.Point.some 0 0 h₁ : M.toWeierstrass.toAffine.Point) + .some 0 0 h₁ = 0 :=
        Affine.Point.add_of_Y_eq rfl (by rw [toWeierstrass_negY_ofB]; ring)
      have hord : ∀ n : ℕ,
          uCoordOf M (n • (.some 0 0 h₁ : M.toWeierstrass.toAffine.Point)) = 0 := by
        intro n
        have hmod : n • (.some 0 0 h₁ : M.toWeierstrass.toAffine.Point) =
            (n % 2) • (.some 0 0 h₁) := by
          conv_lhs => rw [← Nat.div_add_mod n 2]
          rw [add_nsmul, mul_nsmul, two_nsmul, h2, nsmul_zero, zero_add]
        rw [hmod]
        rcases Nat.mod_two_eq_zero_or_one n with h | h <;>
          simp [h, uCoordOf_zero, uCoordOf_some]
      rw [mul_zero, ZMod.val_zero, montgomeryLadder_zero_right, Nat.cast_zero, hord]
    · have hinit : ladderInvariantOf M (.some x₁ y₁ h₁) 0 ⟨1, 0, (M.B * x₁).val, 1, false⟩ := by
        simp only [ladderInvariantOf, cswapState, Bool.false_eq_true, ↓reduceIte, zero_nsmul,
          zero_add, one_nsmul, RepresentsUOf, Nat.cast_one, Nat.cast_zero, ZMod.natCast_zmod_val,
          mul_one]
        exact ⟨⟨one_ne_zero, trivial⟩, ⟨one_ne_zero, trivial⟩⟩
      have hloop := ladderLoop_preserves_invariant_ofB hA h₁ hu₁ k 255 0 _ hinit
      simp only [zero_mul, zero_add] at hloop
      simp only [montgomeryLadder, Nat.mod_eq_of_lt (ZMod.val_lt _), natCast_fpMul, natCast_fpInv]
      exact mul_inv_eq_uCoordOf hloop.1

/-- **Soundness of the RFC 7748 Montgomery ladder**: for any point
`P : curve25519.toWeierstrass.toAffine.Point` (including `0` and the 2-torsion point `(0, 0)`) and
any scalar `k : ℕ`, `montgomeryLadder k (uCoord P).val` computes the exact `u`-coordinate of
`(k % 2 ^ 255) • P`. -/
theorem montgomeryLadder_eq_uCoord (P : curve25519.toWeierstrass.toAffine.Point) (k : ℕ) :
    (montgomeryLadder k (uCoord P).val : Fp25519) = uCoord ((k % 2 ^ 255) • P) := by
  simpa only [uCoordOf_curve25519] using montgomeryLadder_eq_uCoordOf (M := curve25519) rfl P k

private theorem isSquare_or_isSquare_div_two (c : Fp25519) : IsSquare c ∨ IsSquare (c / 2) := by
  by_cases hc : c = 0
  · left; exact hc ▸ IsSquare.zero
  · have hdiv : p25519 / 2 = (p25519 - 1) / 2 := by decide
    have h2e : (2 : Fp25519) ^ ((p25519 - 1) / 2) = -1 :=
      euler_neg_one_of_powMod (a := 2) (by decide +kernel)
    have hsq : (c ^ ((p25519 - 1) / 2)) ^ 2 = 1 := by
      rw [← pow_mul, show (p25519 - 1) / 2 * 2 = p25519 - 1 by decide]
      exact ZMod.pow_card_sub_one_eq_one hc
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · left; exact (ZMod.euler_criterion p25519 hc).mpr (by rwa [hdiv])
    · right
      have hc2ne : c / 2 ≠ 0 := div_ne_zero hc two_ne_zero_fp25519
      refine (ZMod.euler_criterion p25519 hc2ne).mpr ?_
      rw [hdiv, div_pow, hm1, h2e, div_self (neg_ne_zero.mpr one_ne_zero)]

/-- **Unconditional commutativity of the RFC 7748 Montgomery ladder**: for EVERY `u : ℕ` (whether
on `curve25519` or on its quadratic twist `2 v² = u³ + A u² + u`) and arbitrary scalars `a, b : ℕ`,
`montgomeryLadder a (montgomeryLadder b u) = montgomeryLadder b (montgomeryLadder a u)`. -/
theorem montgomeryLadder_comm_all (a b u : ℕ) :
    montgomeryLadder a (montgomeryLadder b u) = montgomeryLadder b (montgomeryLadder a u) := by
  have hu : (u : Fp25519).val = u % p25519 := ZMod.val_natCast (n := p25519) u
  rw [← montgomeryLadder_mod_u b u, ← montgomeryLadder_mod_u a u, ← hu]
  have hcommOf : ∀ (M : MontgomeryCurve Fp25519), M.A = (montgomeryA : Fp25519) →
      ∀ P : M.toWeierstrass.toAffine.Point,
        montgomeryLadder a (montgomeryLadder b (uCoordOf M P).val) =
          montgomeryLadder b (montgomeryLadder a (uCoordOf M P).val) := fun M hA P => by
    have hval (k : ℕ) (Q : M.toWeierstrass.toAffine.Point) :
        montgomeryLadder k (uCoordOf M Q).val = (uCoordOf M ((k % 2 ^ 255) • Q)).val := by
      have h := congrArg ZMod.val (montgomeryLadder_eq_uCoordOf hA Q k)
      rwa [ZMod.val_natCast, Nat.mod_eq_of_lt (montgomeryLadder_lt _ _)] at h
    rw [hval b P, hval a ((b % 2 ^ 255) • P), hval a P, hval b ((a % 2 ^ 255) • P),
      ← mul_nsmul', ← mul_nsmul', mul_comm]
  set uF : Fp25519 := (u : Fp25519)
  rcases isSquare_or_isSquare_div_two (uF ^ 3 + (montgomeryA : Fp25519) * uF ^ 2 + uF) with
    ⟨v, hv⟩ | ⟨v, hv⟩
  · have hEq : curve25519.toWeierstrass.toAffine.Equation uF v :=
      (toWeierstrass_equation_iff uF v).mpr (by rw [sq, hv])
    have hP : uCoordOf curve25519 (.some uF v (Affine.equation_iff_nonsingular.mp hEq)) = uF := by
      simp [uCoordOf, curve25519]
    rw [← hP]
    exact hcommOf curve25519 rfl _
  · let tw := curve25519OfB 2 two_ne_zero_fp25519
    have _ : tw.toWeierstrass.IsElliptic := tw.isElliptic_toWeierstrass two_ne_zero_fp25519
    have hEq : tw.Equation uF v := by
      change 2 * v ^ 2 = uF ^ 3 + (montgomeryA : Fp25519) * uF ^ 2 + uF
      rw [show v ^ 2 = v * v from sq v, ← hv, mul_div_cancel₀ _ two_ne_zero_fp25519]
    have hP : uCoordOf tw (tw.toWeierstrassEquiv two_ne_zero_fp25519 (.some uF v hEq)) = uF := by
      rw [MontgomeryCurve.toWeierstrassEquiv_some, uCoordOf_some]
      exact mul_div_cancel₀ uF two_ne_zero_fp25519
    rw [← hP]
    exact hcommOf tw rfl _

/-- **Unconditional Diffie–Hellman commutativity of `montgomeryLadder`**: for every point
`P : curve25519.toWeierstrass.toAffine.Point` and arbitrary scalars `a, b : ℕ`,
`montgomeryLadder a (montgomeryLadder b (uCoord P).val) =
montgomeryLadder b (montgomeryLadder a (uCoord P).val)`. -/
theorem montgomeryLadder_comm_of_point (P : curve25519.toWeierstrass.toAffine.Point) (a b : ℕ) :
    montgomeryLadder a (montgomeryLadder b (uCoord P).val) =
      montgomeryLadder b (montgomeryLadder a (uCoord P).val) :=
  montgomeryLadder_comm_all a b (uCoord P).val

/-- **Unconditional X25519 Diffie–Hellman commutativity**: for any two byte-list secret keys
`aliceSk` and `bobSk`, `x25519 aliceSk (x25519KeyGen bobSk) = x25519 bobSk (x25519KeyGen aliceSk)`
([LangleyHamburgTurner2016], Section 6.1). -/
theorem x25519_dh_comm (aliceSk bobSk : List Byte) :
    x25519 aliceSk (x25519KeyGen bobSk) = x25519 bobSk (x25519KeyGen aliceSk) := by
  have hcomm := montgomeryLadder_comm_of_point basePointWeierstrass
    (decodeScalar25519 aliceSk) (decodeScalar25519 bobSk)
  have h9 : (uCoord basePointWeierstrass).val = basePointU := by
    rw [basePointWeierstrass, uCoord_some, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by decide : basePointU < p25519)]
  rw [h9] at hcomm
  simp only [x25519KeyGen, x25519, x25519Base, decodeUCoordinate_encodeUCoordinate,
    montgomeryLadder_mod_u, hcomm]

end Cslib.Crypto.Curve25519
