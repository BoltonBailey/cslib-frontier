/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import CslibFrontier.Crypto.Computational.DiscreteLog
public import CslibFrontier.Init
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Foundations.FieldTheory.Finite.Basic
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Shared Executable Short-Weierstrass Curve Arithmetic

Reusable executable arithmetic, group-law equivalence proofs, double-and-add scalar multiplication,
and polynomial-time word-level certificates for short-Weierstrass elliptic curves
`y² = x³ + a * x + b` over any field `K` equipped with a raw computable representation `R`
(such as `ZMod p` represented in `ℕ` for NIST P-256 and BLS12-381 `E₁`, or `𝔽_{p²}` represented
by pairs of natural numbers for BLS12-381 `E₂`).

## Main definitions

* `Cslib.Crypto.ShortWeierstrassRaw.modSub`, `modInv`: modular subtraction and Fermat inversion
  in `ℕ` modulo a prime `p`.
* `Cslib.Crypto.ShortWeierstrassRaw.RawAffine`, `encRawAffine`, `decRawAffine`, `encRawPoint`,
  `decRawPoint`, `RawPointBounded`: raw affine point representation, bit-string encoding, total
  decoder, and canonical coordinate-bound invariant.
* `Cslib.Crypto.ShortWeierstrassRaw.RawFieldOps`, `RawFieldSpec`, `RawFieldPPT`: executable raw
  field operations, algebraic specification against a `Field K`, and polynomial-time witness bundle.
* `Cslib.Crypto.ShortWeierstrassRaw.primeFieldOps`, `primeFieldSpec`, `primeFieldPPT`: canonical
  prime-field instantiation for `ZMod p` in `ℕ`.
* `Cslib.Crypto.ShortWeierstrassRaw.toRaw`, `rawNorm`, `rawAdd`, `rawSmul`, `rawSmulAux`,
  `wordAdd`, `wordSmul`, `isOnShortWeierstrassRaw`, `decodeCofactorOneSubgroup`: generic coordinate
  extraction, short-Weierstrass point addition, MSB-first and fuel-bounded LSB-first scalar
  multiplication, word-level group operations, canonical on-curve membership check, and cofactor-1
  subgroup decoding.

## Main results

* `Cslib.Crypto.ShortWeierstrassRaw.natCast_modSub`, `natCast_modInv`,
  `computableInPolyTime_modSub`, `computableInPolyTime_modInv`: correctness and polynomial-time
  certificates for modular subtraction and Fermat inversion.
* `Cslib.Crypto.ShortWeierstrassRaw.toRaw_injective`, `rawAdd_toRaw`, `rawSmul_toRaw`,
  `rawSmulAux_toRaw`: exact agreement between executable short-Weierstrass arithmetic and Mathlib's
  `WeierstrassCurve.Affine.Point` group law.
* `Cslib.Crypto.ShortWeierstrassRaw.length_encRawPoint_of_bounded`, `computableInPolyTime_rawNorm`,
  `computableInPolyTime_rawAdd`, `computableInPolyTime_wordAdd`, `computableInPolyTime_wordSmul`,
  `computableInPolyTime_isOnShortWeierstrassRaw`,
  `Cslib.Crypto.ShortWeierstrassRaw.decodeCofactorOneSubgroup_encode`,
  `Cslib.Crypto.ShortWeierstrassRaw.encode_eq_of_decodeCofactorOneSubgroup_eq_some`: encoded-length
  bounds, polynomial-time certificates for curve arithmetic and membership, and cofactor-1 subgroup
  decode round-trip and canonicality laws.
-/

public section

namespace Cslib.Crypto.ShortWeierstrassRaw

open Cslib.Crypto Turing.MultiTapeTM

/-! ### Modular arithmetic in `ℕ` modulo `p` -/

/-- Modular subtraction `(x % p + p - y % p) % p` in `ℕ` modulo `p`. -/
@[expose] def modSub (p x y : ℕ) : ℕ :=
  (x % p + p - y % p) % p

/-- Modular multiplicative inverse in `ℕ` modulo a prime `p` via Fermat's little theorem
(`Nat.powMod (x % p) (p - 2) p`). -/
@[expose] def modInv (p x : ℕ) : ℕ :=
  Nat.powMod (x % p) (p - 2) p

/-- `modSub p x y` is always strictly below `p` whenever `0 < p`. -/
theorem modSub_lt {p : ℕ} (hp : 0 < p) (x y : ℕ) : modSub p x y < p :=
  Nat.mod_lt _ hp

scoped grind_pattern modSub_lt => modSub p x y

/-- `modSub p x y` casts to `(x : ZMod p) - (y : ZMod p)`. -/
@[simp, scoped grind =] theorem natCast_modSub {p : ℕ} [NeZero p] (x y : ℕ) :
    (modSub p x y : ZMod p) = (x : ZMod p) - (y : ZMod p) := by
  have hle : y % p ≤ x % p + p :=
    Nat.le_trans (Nat.le_of_lt (Nat.mod_lt y (NeZero.pos p))) (Nat.le_add_left _ _)
  simp only [modSub, ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero]

/-- `modInv p x` casts to `(x : ZMod p)⁻¹` for every `x` with `(x : ZMod p) ≠ 0`. -/
theorem natCast_modInv {p : ℕ} [Fact p.Prime] {x : ℕ} (hx : (x : ZMod p) ≠ 0) :
    (modInv p x : ZMod p) = (x : ZMod p)⁻¹ := by
  simp only [modInv, Nat.powMod_def, ZMod.natCast_mod, Nat.cast_pow]
  exact Cslib.ForMathlib.ZMod.pow_card_sub_two_eq_inv hx

/-- Modular subtraction modulo a fixed `p` is computable in polynomial time. -/
theorem computableInPolyTime_modSub (p : ℕ) :
    ComputableInPolyTime (fun q : ℕ × ℕ => modSub p q.1 q.2) (encProd encNat encNat) encNat := by
  have _ : ComputableInPolyTime (fun _ : ℕ × ℕ => p) (encProd encNat encNat) encNat := .const p
  realize_ppt [modSub]

/-- Fermat modular inversion modulo a fixed positive `p` is computable in polynomial time. -/
theorem computableInPolyTime_modInv {p : ℕ} (hp : 0 < p) :
    ComputableInPolyTime (modInv p) encNat encNat := by
  have hmod : ComputableInPolyTime (fun x : ℕ => x % p) encNat encNat := by
    have _ : ComputableInPolyTime (fun _ : ℕ => p) encNat encNat := .const p
    realize_ppt
  have hpow : ComputableInPolyTime (fun x : ℕ => (x % p) ^ (p - 2) % p) encNat encNat :=
    ComputableInPolyTime.binary_powMod hmod (.const (p - 2)) (.const p) fun _ => hp
  exact hpow.of_enc_eq fun x => congrArg encNat (by simp [modInv, Nat.powMod_def])

/-! ### Raw affine points, encodings, and length bounds -/

/-- Affine coordinates `(x, y)` over a raw coordinate representation `R`. -/
@[ext] structure RawAffine (R : Type) where
  /-- Affine `x`-coordinate. -/
  x : R
  /-- Affine `y`-coordinate. -/
  y : R
  deriving Repr

instance {R : Type} [DecidableEq R] : DecidableEq (RawAffine R)
  | ⟨x₁, y₁⟩, ⟨x₂, y₂⟩ =>
    if hx : x₁ = x₂ then
      if hy : y₁ = y₂ then isTrue (by subst hx; subst hy; rfl)
      else isFalse fun h => hy (congrArg RawAffine.y h)
    else isFalse fun h => hx (congrArg RawAffine.x h)

/-- Bit-string encoding of `RawAffine R`: framed `encR x` followed by unframed `encR y`. -/
enc_structure encRawAffine (R : Type) (encR : R ↪ List Bool) : RawAffine R where
  x : encR, y : encR

/-- Total polynomial-time decoder inverting `encRawAffine R encR`. -/
@[expose] def decRawAffine {R : Type} {encR : R ↪ List Bool} (decR : Decoder encR) :
    Decoder (encRawAffine R encR) :=
  (Decoder.pair decR decR).map (fun p => ⟨p.1, p.2⟩) (fun s => (s.x, s.y))
    (fun _ => rfl) (fun _ => rfl)

/-- Bit-string encoding of `Option (RawAffine R)`: empty word for `none` (infinity), `true ::`
followed by `encRawAffine R encR` for `some P`. -/
abbrev encRawPoint (R : Type) (encR : R ↪ List Bool) : Option (RawAffine R) ↪ List Bool :=
  encSilentOption (encRawAffine R encR)

/-- Total polynomial-time decoder inverting `encRawPoint R encR`. -/
abbrev decRawPoint {R : Type} {encR : R ↪ List Bool} (decR : Decoder encR) :
    Decoder (encRawPoint R encR) :=
  Decoder.option (decRawAffine decR)

/-- Coordinate-bound invariant lifted from `B : R → Prop` to `Option (RawAffine R)`. -/
@[expose] def RawPointBounded {R : Type} (B : R → Prop) : Option (RawAffine R) → Prop
  | none => True
  | some P => B P.x ∧ B P.y

/-- Encoded bit-length bound for any `RawPointBounded B` point whose bounded coordinates encode
within `C` bits. -/
theorem length_encRawPoint_of_bounded {R : Type} {encR : R ↪ List Bool}
    {B : R → Prop} {C : ℕ} (hB : ∀ r, B r → (encR r).length ≤ C)
    {P : Option (RawAffine R)} (h : RawPointBounded B P) :
    (encRawPoint R encR P).length ≤ (2 * C + 1) + C + 1 := by
  apply length_encOption_le (encRawAffine R encR)
  intro A hA
  subst hA
  have hx : (encR A.x).length ≤ C := hB A.x h.1
  have hy : (encR A.y).length ≤ C := hB A.y h.2
  enc_len [encRawAffine_apply]

/-! ### Generic executable field operations and short-Weierstrass addition -/

/-- Pure executable operations for a raw field coordinate type `R` (separated from algebraic proofs
so kernel reduction via `decide +kernel` only evaluates primitive operations). -/
structure RawFieldOps (R : Type) where
  /-- Reduce a raw coordinate into canonical form. -/
  norm : R → R
  /-- Canonical zero representative. -/
  zero : R
  /-- Raw representative of `2`. -/
  two : R
  /-- Raw representative of `3`. -/
  three : R
  /-- Raw field addition. -/
  add : R → R → R
  /-- Raw field subtraction. -/
  sub : R → R → R
  /-- Raw field multiplication. -/
  mul : R → R → R
  /-- Raw field multiplicative inverse (valid on nonzero elements). -/
  inv : R → R

/-- Algebraic specification tying `ops : RawFieldOps R` to a mathematical `Field K`. -/
structure RawFieldSpec (K R : Type) [Field K] [DecidableEq R] (ops : RawFieldOps R) where
  /-- Coerce a raw coordinate into `K`. -/
  toField : R → K
  /-- Extract the canonical raw coordinate of a field element. -/
  ofField : K → R
  /-- Canonical coordinate-range invariant. -/
  Bounded : R → Prop
  /-- `toField` left-inverts `ofField`. -/
  toField_ofField : ∀ x, toField (ofField x) = x
  /-- Canonical coordinates satisfy `Bounded`. -/
  bounded_ofField : ∀ x, Bounded (ofField x)
  /-- `ops.norm` produces bounded coordinates. -/
  bounded_norm : ∀ x, Bounded (ops.norm x)
  /-- `ops.norm` fixes bounded coordinates. -/
  norm_eq_self : ∀ {x}, Bounded x → ops.norm x = x
  /-- `ops.sub` produces bounded coordinates. -/
  bounded_sub : ∀ x y, Bounded (ops.sub x y)
  /-- `ops.two` casts to `2 : K`. -/
  toField_two : toField ops.two = 2
  /-- `ops.three` casts to `3 : K`. -/
  toField_three : toField ops.three = 3
  /-- `ops.add` agrees with addition in `K`. -/
  toField_add : ∀ x y, toField (ops.add x y) = toField x + toField y
  /-- `ops.sub` agrees with subtraction in `K`. -/
  toField_sub : ∀ x y, toField (ops.sub x y) = toField x - toField y
  /-- `ops.mul` agrees with multiplication in `K`. -/
  toField_mul : ∀ x y, toField (ops.mul x y) = toField x * toField y
  /-- `ops.inv` agrees with inversion in `K` on nonzero elements. -/
  toField_inv : ∀ {x}, toField x ≠ 0 → toField (ops.inv x) = (toField x)⁻¹
  /-- Testing `ops.add (ofField x) (ofField y) = ops.zero` decides `x = -y`. -/
  add_eq_zero_iff : ∀ {x y : K}, ops.add (ofField x) (ofField y) = ops.zero ↔ x = -y
  /-- `ofField` left-inverts `toField` on bounded coordinates. -/
  ofField_toField_of_bounded : ∀ {x : R}, Bounded x → ofField (toField x) = x

/-- `ofField` is injective for any `RawFieldSpec`. -/
theorem RawFieldSpec.ofField_injective {K R : Type} [Field K] [DecidableEq R]
    {ops : RawFieldOps R} (S : RawFieldSpec K R ops) : Function.Injective S.ofField :=
  fun x y h => by rw [← S.toField_ofField x, ← S.toField_ofField y, h]

/-- Canonical prime-field operations on `ℕ` modulo `p`. -/
@[expose] def primeFieldOps (p : ℕ) : RawFieldOps ℕ where
  norm x := x % p
  zero := 0
  two := 2
  three := 3
  add x y := (x + y) % p
  sub := modSub p
  mul x y := (x * y) % p
  inv := modInv p

/-- Algebraic specification for `primeFieldOps p` against `ZMod p`. -/
@[expose] def primeFieldSpec (p : ℕ) [Fact p.Prime] :
    RawFieldSpec (ZMod p) ℕ (primeFieldOps p) where
  toField n := (n : ZMod p)
  ofField x := x.val
  Bounded n := n < p
  toField_ofField x := ZMod.natCast_zmod_val x
  bounded_ofField x := ZMod.val_lt x
  bounded_norm x := Nat.mod_lt x (Fact.out : p.Prime).pos
  norm_eq_self h := Nat.mod_eq_of_lt h
  bounded_sub x y := modSub_lt (Fact.out : p.Prime).pos x y
  toField_two := Nat.cast_ofNat
  toField_three := Nat.cast_ofNat
  toField_add x y := by simp [primeFieldOps, ZMod.natCast_mod]
  toField_sub x y := natCast_modSub x y
  toField_mul x y := by simp [primeFieldOps, ZMod.natCast_mod]
  toField_inv hx := natCast_modInv hx
  add_eq_zero_iff := by
    intro x y
    simp only [primeFieldOps, eq_neg_iff_add_eq_zero, ← Nat.dvd_iff_mod_eq_zero,
      ← ZMod.natCast_eq_zero_iff, Nat.cast_add, ZMod.natCast_zmod_val]
  ofField_toField_of_bounded h := ZMod.val_natCast_of_lt h

/-- Extract canonical raw coordinates from an affine point on `W`. -/
@[expose] def toRaw {K R : Type} [CommRing K] {W : WeierstrassCurve K} (ofField : K → R) :
    W.toAffine.Point → Option (RawAffine R)
  | 0 => none
  | .some x y _ => some ⟨ofField x, ofField y⟩

/-- `toRaw` sends the identity point to `none`. -/
@[simp, scoped grind =] theorem toRaw_zero {K R : Type} [CommRing K] {W : WeierstrassCurve K}
    (ofField : K → R) : toRaw (W := W) ofField 0 = none := rfl

/-- `toRaw` sends a finite point `some x y h` to `some ⟨ofField x, ofField y⟩`. -/
@[simp, scoped grind =] theorem toRaw_some {K R : Type} [CommRing K] {W : WeierstrassCurve K}
    (ofField : K → R) (x y : K) (h : W.toAffine.Nonsingular x y) :
    toRaw (W := W) ofField (.some x y h) = some ⟨ofField x, ofField y⟩ := rfl

/-- `toRaw ofField` is injective whenever `ofField` is injective. -/
theorem toRaw_injective {K R : Type} [CommRing K] {W : WeierstrassCurve K} {ofField : K → R}
    (hof : Function.Injective ofField) : Function.Injective (toRaw (W := W) ofField) := by
  intro P Q h
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some _ _ _ => simp [toRaw] at h
  | some x₁ y₁ _ =>
    cases Q with
    | zero => simp [toRaw] at h
    | some x₂ y₂ _ =>
      simp only [toRaw_some, Option.some.injEq, RawAffine.mk.injEq] at h
      have hx : x₁ = x₂ := hof h.1
      have hy : y₁ = y₂ := hof h.2
      subst hx; subst hy; rfl

/-- Normalize raw point coordinates via `ops.norm`. -/
@[expose] def rawNorm {R : Type} (ops : RawFieldOps R) :
    Option (RawAffine R) → Option (RawAffine R)
  | none => none
  | some P => some ⟨ops.norm P.x, ops.norm P.y⟩

/-- `rawNorm` always produces `RawPointBounded S.Bounded` outputs. -/
theorem rawPointBounded_rawNorm {K R : Type} [Field K] [DecidableEq R] {ops : RawFieldOps R}
    (S : RawFieldSpec K R ops) (P : Option (RawAffine R)) :
    RawPointBounded S.Bounded (rawNorm ops P) := by
  cases P with
  | none => trivial
  | some P => exact ⟨S.bounded_norm P.x, S.bounded_norm P.y⟩

/-- `rawNorm` fixes any `RawPointBounded S.Bounded` point. -/
theorem rawNorm_eq_self {K R : Type} [Field K] [DecidableEq R] {ops : RawFieldOps R}
    (S : RawFieldSpec K R ops) {P : Option (RawAffine R)} (h : RawPointBounded S.Bounded P) :
    rawNorm ops P = P := by
  cases P with
  | none => rfl
  | some P =>
    simp only [rawNorm, Option.some.injEq]
    exact RawAffine.ext (S.norm_eq_self h.1) (S.norm_eq_self h.2)

/-- `rawNorm` fixes `toRaw S.ofField P` for every curve point `P`. -/
theorem rawNorm_toRaw {K R : Type} [Field K] [DecidableEq R] {ops : RawFieldOps R}
    (S : RawFieldSpec K R ops) {W : WeierstrassCurve K} (P : W.toAffine.Point) :
    rawNorm ops (toRaw S.ofField P) = toRaw S.ofField P := by
  apply rawNorm_eq_self S
  cases P with
  | zero => trivial
  | some x y _ => exact ⟨S.bounded_ofField x, S.bounded_ofField y⟩

/-- Compute the short-Weierstrass affine sum `(x₃, y₃)` from `(x₁, y₁, x₂)` and slope `lam`. -/
@[expose] def rawAddFromSlope {R : Type} (ops : RawFieldOps R) (x1 y1 x2 lam : R) :
    Option (RawAffine R) :=
  let x3 := ops.sub (ops.sub (ops.mul lam lam) x1) x2
  let y3 := ops.sub (ops.mul lam (ops.sub x1 x3)) y1
  some ⟨x3, y3⟩

/-- Tangent slope `(3x₁² + a) / (2y₁)` in `ops`. -/
@[expose] def rawDoubleSlope {R : Type} (ops : RawFieldOps R) (aRaw x1 y1 : R) : R :=
  ops.mul (ops.add (ops.mul ops.three (ops.mul x1 x1)) aRaw) (ops.inv (ops.mul ops.two y1))

/-- Secant slope `(y₁ - y₂) / (x₁ - x₂)` in `ops`. -/
@[expose] def rawSecantSlope {R : Type} (ops : RawFieldOps R) (x1 y1 x2 y2 : R) : R :=
  ops.mul (ops.sub y1 y2) (ops.inv (ops.sub x1 x2))

/-- Executable short-Weierstrass addition of two finite affine points in `ops`. -/
@[expose] def rawAddAffine {R : Type} [BEq R] (ops : RawFieldOps R) (aRaw : R)
    (P Q : RawAffine R) : Option (RawAffine R) :=
  let x1 := ops.norm P.x
  let y1 := ops.norm P.y
  let x2 := ops.norm Q.x
  let y2 := ops.norm Q.y
  if x1 == x2 then
    if ops.add y1 y2 == ops.zero then none
    else rawAddFromSlope ops x1 y1 x2 (rawDoubleSlope ops aRaw x1 y1)
  else
    rawAddFromSlope ops x1 y1 x2 (rawSecantSlope ops x1 y1 x2 y2)

/-- Executable short-Weierstrass addition on `Option (RawAffine R)`. -/
@[expose] def rawAdd {R : Type} [BEq R] (ops : RawFieldOps R) (aRaw : R) :
    Option (RawAffine R) → Option (RawAffine R) → Option (RawAffine R)
  | none, Q => rawNorm ops Q
  | P, none => rawNorm ops P
  | some P, some Q => rawAddAffine ops aRaw P Q

/-- Adding `none` on the left normalizes the right operand. -/
@[simp, scoped grind =] theorem rawAdd_none_left {R : Type} [BEq R] (ops : RawFieldOps R) (aRaw : R)
    (Q : Option (RawAffine R)) : rawAdd ops aRaw none Q = rawNorm ops Q := rfl

/-- Adding `none` on the right normalizes the left operand. -/
@[simp, scoped grind =] theorem rawAdd_none_right {R : Type} [BEq R] (ops : RawFieldOps R)
    (aRaw : R) (P : Option (RawAffine R)) : rawAdd ops aRaw P none = rawNorm ops P := by
  cases P <;> rfl

/-- `rawAdd` always produces `RawPointBounded S.Bounded` outputs. -/
theorem rawPointBounded_rawAdd {K R : Type} [Field K] [DecidableEq R] {ops : RawFieldOps R}
    (S : RawFieldSpec K R ops) (aRaw : R) (P Q : Option (RawAffine R)) :
    RawPointBounded S.Bounded (rawAdd ops aRaw P Q) := by
  cases P with
  | none => exact rawPointBounded_rawNorm S Q
  | some P =>
    cases Q with
    | none => exact rawPointBounded_rawNorm S (some P)
    | some Q =>
      dsimp only [rawAdd, rawAddAffine, rawAddFromSlope]
      split_ifs
      · trivial
      · exact ⟨S.bounded_sub _ _, S.bounded_sub _ _⟩
      · exact ⟨S.bounded_sub _ _, S.bounded_sub _ _⟩

private theorem rawAddFromSlope_eq {K R : Type} [Field K] [DecidableEq K] [DecidableEq R]
    {ops : RawFieldOps R} (S : RawFieldSpec K R ops) {W : WeierstrassCurve K}
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
    {x₁ y₁ x₂ y₂ : K} {lam : R} (hlam : S.toField lam = W.toAffine.slope x₁ x₂ y₁ y₂) :
    rawAddFromSlope ops (S.ofField x₁) (S.ofField y₁) (S.ofField x₂) lam =
      some ⟨S.ofField (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂)),
        S.ofField (W.toAffine.addY x₁ x₂ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂))⟩ := by
  dsimp only [rawAddFromSlope]
  set x3 := ops.sub (ops.sub (ops.mul lam lam) (S.ofField x₁)) (S.ofField x₂)
  set y3 := ops.sub (ops.mul lam (ops.sub (S.ofField x₁) x3)) (S.ofField y₁)
  have hx3 : S.toField x3 = W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) := by
    simp only [x3, S.toField_sub, S.toField_mul, S.toField_ofField, hlam,
      WeierstrassCurve.Affine.addX, WeierstrassCurve.toAffine, ha₁, ha₂]
    ring
  have hy3 : S.toField y3 = W.toAffine.addY x₁ x₂ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂) := by
    simp only [y3, S.toField_sub, S.toField_mul, S.toField_ofField, hlam, hx3,
      WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.toAffine, ha₁, ha₃]
    ring
  rw [← hx3, ← hy3, S.ofField_toField_of_bounded (S.bounded_sub _ _),
    S.ofField_toField_of_bounded (S.bounded_sub _ _)]

/-- `rawAdd ops aRaw` agrees with Mathlib's `WeierstrassCurve.Affine.Point` addition on any
short-Weierstrass curve `W` with `a₁ = a₂ = a₃ = 0` and `a₄ = S.toField aRaw`. -/
theorem rawAdd_toRaw {K R : Type} [Field K] [DecidableEq K] [DecidableEq R] {ops : RawFieldOps R}
    (S : RawFieldSpec K R ops) {W : WeierstrassCurve K} {aRaw : R}
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0) (ha₄ : W.a₄ = S.toField aRaw)
    (P Q : W.toAffine.Point) :
    rawAdd ops aRaw (toRaw S.ofField P) (toRaw S.ofField Q) = toRaw S.ofField (P + Q) := by
  cases P with
  | zero =>
    change rawAdd ops aRaw none (toRaw S.ofField Q) = toRaw S.ofField (0 + Q)
    rw [rawAdd_none_left, zero_add, rawNorm_toRaw S]
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      change rawAdd ops aRaw (toRaw S.ofField (.some x₁ y₁ h₁)) none =
        toRaw S.ofField (.some x₁ y₁ h₁ + 0)
      rw [rawAdd_none_right, add_zero, rawNorm_toRaw S]
    | some x₂ y₂ h₂ =>
      have hnegY : W.toAffine.negY x₂ y₂ = -y₂ := by
        simp [WeierstrassCurve.Affine.negY, WeierstrassCurve.toAffine, ha₁, ha₃]
      have hnorm : ∀ z : K, ops.norm (S.ofField z) = S.ofField z :=
        fun z => S.norm_eq_self (S.bounded_ofField z)
      by_cases hxeq : x₁ = x₂
      · have hxeq_r : S.ofField x₁ = S.ofField x₂ := congrArg S.ofField hxeq
        by_cases hyeq : y₁ = -y₂
        · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxeq (by rw [hnegY]; exact hyeq),
            toRaw_zero]
          simp [rawAdd, rawAddAffine, hnorm, hxeq_r, S.add_eq_zero_iff.mpr hyeq]
        · have hyne : ops.add (S.ofField y₁) (S.ofField y₂) ≠ ops.zero :=
            fun h => hyeq (S.add_eq_zero_iff.mp h)
          rw [WeierstrassCurve.Affine.Point.add_some fun h => hyeq (hnegY ▸ h.2)]
          have hy12 : y₁ = y₂ :=
            WeierstrassCurve.Affine.Y_eq_of_Y_ne h₁.1 h₂.1 hxeq (by rwa [hnegY])
          have hden_ne : S.toField (ops.mul ops.two (S.ofField y₁)) ≠ 0 := by
            rw [S.toField_mul, S.toField_two, S.toField_ofField]
            intro h0
            exact hyeq (hy12 ▸ eq_neg_of_add_eq_zero_left (by linear_combination h0))
          have hlam : S.toField (rawDoubleSlope ops aRaw (S.ofField x₁) (S.ofField y₁)) =
              W.toAffine.slope x₁ x₂ y₁ y₂ := by
            rw [WeierstrassCurve.Affine.slope_of_Y_ne hxeq (by rwa [hnegY])]
            simp only [rawDoubleSlope, S.toField_mul, S.toField_add, S.toField_inv hden_ne,
              S.toField_two, S.toField_three, S.toField_ofField, WeierstrassCurve.Affine.negY,
              WeierstrassCurve.toAffine, ha₁, ha₂, ha₃, ha₄,
              zero_mul, mul_zero, add_zero, sub_zero, sub_neg_eq_add, two_mul, div_eq_mul_inv]
            ring
          simp only [toRaw_some, rawAdd, rawAddAffine, hnorm]
          rw [ite_eq_left (beq_iff_eq.mpr hxeq_r), ite_eq_right (by simp [hyne])]
          exact rawAddFromSlope_eq S ha₁ ha₂ ha₃ hlam
      · have hxne_r : S.ofField x₁ ≠ S.ofField x₂ := fun h => hxeq (S.ofField_injective h)
        rw [WeierstrassCurve.Affine.Point.add_some fun h => hxeq h.1]
        have hden_ne : S.toField (ops.sub (S.ofField x₁) (S.ofField x₂)) ≠ 0 := by
          rw [S.toField_sub, S.toField_ofField, S.toField_ofField, sub_ne_zero]
          exact hxeq
        have hlam :
            S.toField (rawSecantSlope ops (S.ofField x₁) (S.ofField y₁)
              (S.ofField x₂) (S.ofField y₂)) = W.toAffine.slope x₁ x₂ y₁ y₂ := by
          simp only [rawSecantSlope, S.toField_mul, S.toField_sub, S.toField_inv hden_ne,
            S.toField_ofField, WeierstrassCurve.Affine.slope_of_X_ne hxeq, div_eq_mul_inv]
        simp only [toRaw_some, rawAdd, rawAddAffine, hnorm, beq_iff_eq, hxne_r, ↓reduceIte]
        exact rawAddFromSlope_eq S ha₁ ha₂ ha₃ hlam

/-! ### Generic double-and-add scalar multiplication and cyclic-order helper -/

/-- One MSB-first double-and-add step over any raw point addition `add`. -/
@[expose] def rawSmulStep {α : Type*} (add : α → α → α) (base acc : α) (bit : Bool) : α :=
  let dbl := add acc acc
  if bit then add dbl base else dbl

/-- Executable MSB-first scalar multiplication over any raw point addition `add`, normalizer
`norm`, and identity `zeroRaw`. -/
@[expose] def rawSmul {α : Type*} (add : α → α → α) (norm : α → α) (zeroRaw : α)
    (k : ℕ) (P : α) : α :=
  k.bits.reverse.foldl (rawSmulStep add (norm P)) zeroRaw

/-- Multiplying by scalar `0` returns `zeroRaw`. -/
@[simp, scoped grind =] theorem rawSmul_zero {α : Type*} (add : α → α → α) (norm : α → α)
    (zeroRaw : α) (P : α) : rawSmul add norm zeroRaw 0 P = zeroRaw := rfl

private theorem foldl_rawSmulStep {G α : Type*} [AddCommGroup G]
    {add : α → α → α} {norm : α → α} {zeroRaw : α} {toRaw : G → α}
    (hzero : toRaw 0 = zeroRaw)
    (hnorm : ∀ P, norm (toRaw P) = toRaw P)
    (hadd : ∀ P Q, add (toRaw P) (toRaw Q) = toRaw (P + Q))
    (P : G) (ws : List Bool) :
    ws.foldl (rawSmulStep add (norm (toRaw P))) zeroRaw =
      toRaw (Cslib.BitString.binaryValue ws • P) := by
  induction ws using List.reverseRecOn with
  | nil => simp [Cslib.BitString.binaryValue, hzero]
  | append_singleton ws b ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih, rawSmulStep,
      hnorm P, hadd, Cslib.BitString.binaryValue_snoc]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, add_zero]
      rw [← two_nsmul, ← mul_nsmul']
    | true =>
      simp only [↓reduceIte, Bool.toNat_true, hadd]
      rw [add_nsmul, one_nsmul, mul_nsmul', two_nsmul]

/-- `rawSmul` agrees with `k • P` for any `toRaw` homomorphism preserving `0`, `+`, and fixed by
`norm`. -/
theorem rawSmul_toRaw {G α : Type*} [AddCommGroup G]
    {add : α → α → α} {norm : α → α} {zeroRaw : α} {toRaw : G → α}
    (hzero : toRaw 0 = zeroRaw)
    (hnorm : ∀ P, norm (toRaw P) = toRaw P)
    (hadd : ∀ P Q, add (toRaw P) (toRaw Q) = toRaw (P + Q))
    (k : ℕ) (P : G) :
    rawSmul add norm zeroRaw k (toRaw P) = toRaw (k • P) := by
  rw [rawSmul, foldl_rawSmulStep hzero hnorm hadd, Cslib.BitString.binaryValue_reverse_bits]

/-- Fuel-bounded LSB-first scalar multiplication over any raw point addition `add`, designed for
fast kernel reduction via `decide +kernel`. -/
@[expose] def rawSmulAux {α : Type*} (add : α → α → α) : ℕ → ℕ → α → α → α
  | 0, _, _, acc => acc
  | fuel + 1, k, cur, acc =>
    if k == 0 then acc
    else
      let acc' := if k % 2 == 1 then add acc cur else acc
      rawSmulAux add fuel (k / 2) (add cur cur) acc'

/-- `rawSmulAux` agrees with `acc + k • cur` whenever `k < 2 ^ fuel`. -/
theorem rawSmulAux_toRaw {G α : Type*} [AddCommGroup G]
    {add : α → α → α} {toRaw : G → α}
    (hadd : ∀ P Q, add (toRaw P) (toRaw Q) = toRaw (P + Q)) :
    ∀ (fuel k : ℕ) (cur acc : G),
      k < 2 ^ fuel → rawSmulAux add fuel k (toRaw cur) (toRaw acc) = toRaw (acc + k • cur)
  | 0, k, cur, acc, hk => by
    have hk0 : k = 0 := by omega
    subst hk0
    simp [rawSmulAux]
  | fuel + 1, k, cur, acc, hk => by
    unfold rawSmulAux
    by_cases hk0 : k = 0
    · subst hk0
      simp
    · have hkdiv : k / 2 < 2 ^ fuel := by
        rw [Nat.pow_succ] at hk
        omega
      have hdivmod : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
      simp only [beq_iff_eq, hk0, ↓reduceIte]
      split_ifs with hodd
      · rw [hadd, hadd, rawSmulAux_toRaw hadd fuel (k / 2) (cur + cur) (acc + cur) hkdiv]
        congr 1
        conv_rhs => rw [hdivmod, hodd]
        rw [add_nsmul, one_nsmul, nsmul_add, mul_nsmul', two_nsmul]
        abel
      · have heven : k % 2 = 0 := by omega
        rw [hadd, rawSmulAux_toRaw hadd fuel (k / 2) (cur + cur) acc hkdiv]
        congr 1
        conv_rhs => rw [hdivmod, heven]
        rw [add_zero, nsmul_add, mul_nsmul', two_nsmul]

/-- Every element of the cyclic subgroup `AddSubgroup.zmultiples g` is annihilated by any `n`
annihilating `g`. -/
theorem nsmul_zmultiples_eq_zero {G : Type*} [AddCommGroup G] {g : G} {n : ℕ}
    (hg : n • g = 0) (x : AddSubgroup.zmultiples g) : n • x = 0 := by
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp x.property
  ext
  rw [AddSubgroup.coe_nsmul, ← hk, ZeroMemClass.coe_zero, ← natCast_zsmul, smul_comm,
    natCast_zsmul, hg]
  exact smul_zero (M := ℤ) (A := G) k

/-! ### Generic polynomial-time certificates for raw and word-level group operations -/

/-- Polynomial-time certificates for the primitive operations of a `RawFieldOps R`. -/
structure RawFieldPPT {R : Type} (ops : RawFieldOps R) (encR : R ↪ List Bool) : Prop where
  /-- `ops.norm` is computable in polynomial time. -/
  norm : ComputableInPolyTime ops.norm encR encR
  /-- `ops.add` is computable in polynomial time. -/
  add : ComputableInPolyTime (fun p : R × R => ops.add p.1 p.2) (encProd encR encR) encR
  /-- `ops.sub` is computable in polynomial time. -/
  sub : ComputableInPolyTime (fun p : R × R => ops.sub p.1 p.2) (encProd encR encR) encR
  /-- `ops.mul` is computable in polynomial time. -/
  mul : ComputableInPolyTime (fun p : R × R => ops.mul p.1 p.2) (encProd encR encR) encR
  /-- `ops.inv` is computable in polynomial time. -/
  inv : ComputableInPolyTime ops.inv encR encR

/-- Polynomial-time certificate bundle for `primeFieldOps p` (for any `0 < p`). -/
theorem primeFieldPPT {p : ℕ} (hp : 0 < p) : RawFieldPPT (primeFieldOps p) encNat where
  norm := by
    have _ : ComputableInPolyTime (fun _ : ℕ => p) encNat encNat := .const p
    realize_ppt [primeFieldOps]
  add := by
    have _ : ComputableInPolyTime (fun _ : ℕ × ℕ => p) (encProd encNat encNat) encNat := .const p
    realize_ppt [primeFieldOps]
  sub := computableInPolyTime_modSub p
  mul := by
    have _ : ComputableInPolyTime (fun _ : ℕ × ℕ => p) (encProd encNat encNat) encNat := .const p
    realize_ppt [primeFieldOps]
  inv := computableInPolyTime_modInv hp

/-- `rawNorm ops` is computable in polynomial time whenever `ops` has a `RawFieldPPT` bundle. -/
theorem computableInPolyTime_rawNorm {R : Type} {ops : RawFieldOps R} {encR : R ↪ List Bool}
    (h : RawFieldPPT ops encR) :
    ComputableInPolyTime (rawNorm ops) (encRawPoint R encR) (encRawPoint R encR) := by
  have _ := h.norm
  realize_ppt [rawNorm]

private theorem computableInPolyTime_rawAddFromSlope {R : Type} {ops : RawFieldOps R}
    {encR : R ↪ List Bool} (h : RawFieldPPT ops encR) :
    ComputableInPolyTime
      (fun p : RawAffine R × RawAffine R => rawAddFromSlope ops p.1.x p.1.y p.2.x p.2.y)
      (encProd (encRawAffine R encR) (encRawAffine R encR)) (encRawPoint R encR) := by
  have _ := h.sub
  have _ := h.mul
  realize_ppt [rawAddFromSlope]

private theorem computableInPolyTime_rawDoubleSlope {R : Type} {ops : RawFieldOps R}
    {encR : R ↪ List Bool} (h : RawFieldPPT ops encR) (aRaw : R) :
    ComputableInPolyTime (fun P : RawAffine R => rawDoubleSlope ops aRaw P.x P.y)
      (encRawAffine R encR) encR := by
  have _ := h.add
  have _ := h.mul
  have _ := h.inv
  have _ : ComputableInPolyTime (fun _ : RawAffine R => ops.two) (encRawAffine R encR) encR :=
    .const ops.two
  have _ : ComputableInPolyTime (fun _ : RawAffine R => ops.three) (encRawAffine R encR) encR :=
    .const ops.three
  have _ : ComputableInPolyTime (fun _ : RawAffine R => aRaw) (encRawAffine R encR) encR :=
    .const aRaw
  realize_ppt [rawDoubleSlope]

private theorem computableInPolyTime_rawSecantSlope {R : Type} {ops : RawFieldOps R}
    {encR : R ↪ List Bool} (h : RawFieldPPT ops encR) :
    ComputableInPolyTime
      (fun p : RawAffine R × RawAffine R => rawSecantSlope ops p.1.x p.1.y p.2.x p.2.y)
      (encProd (encRawAffine R encR) (encRawAffine R encR)) encR := by
  have _ := h.sub
  have _ := h.mul
  have _ := h.inv
  realize_ppt [rawSecantSlope]

private theorem computableInPolyTime_rawAddAffine {R : Type} [DecidableEq R] {ops : RawFieldOps R}
    {encR : R ↪ List Bool} (h : RawFieldPPT ops encR) (aRaw : R) :
    ComputableInPolyTime (fun p : RawAffine R × RawAffine R => rawAddAffine ops aRaw p.1 p.2)
      (encProd (encRawAffine R encR) (encRawAffine R encR)) (encRawPoint R encR) := by
  have _ := h.norm
  have _ := h.add
  let encPair := encProd (encRawAffine R encR) (encRawAffine R encR)
  have harg1 : ComputableInPolyTime
      (fun p : RawAffine R × RawAffine R => RawAffine.mk (ops.norm p.1.x) (ops.norm p.1.y))
      encPair (encRawAffine R encR) := by realize_ppt
  have harg2 : ComputableInPolyTime
      (fun p : RawAffine R × RawAffine R => RawAffine.mk (ops.norm p.2.x) (ops.norm p.2.y))
      encPair (encRawAffine R encR) := by realize_ppt
  have hdbl := (computableInPolyTime_rawDoubleSlope h aRaw).comp harg1
  have hsec := (computableInPolyTime_rawSecantSlope h).comp (harg1.prod harg2)
  have hdblPair : ComputableInPolyTime
      (fun p : RawAffine R × RawAffine R =>
        RawAffine.mk (ops.norm p.2.x) (rawDoubleSlope ops aRaw (ops.norm p.1.x) (ops.norm p.1.y)))
      encPair (encRawAffine R encR) := by
    have _ := hdbl
    realize_ppt
  have hsecPair : ComputableInPolyTime
      (fun p : RawAffine R × RawAffine R =>
        RawAffine.mk (ops.norm p.2.x)
          (rawSecantSlope ops (ops.norm p.1.x) (ops.norm p.1.y)
            (ops.norm p.2.x) (ops.norm p.2.y)))
      encPair (encRawAffine R encR) := by
    have _ := hsec
    realize_ppt
  have hbranchDbl := (computableInPolyTime_rawAddFromSlope h).comp (harg1.prod hdblPair)
  have hbranchSec := (computableInPolyTime_rawAddFromSlope h).comp (harg1.prod hsecPair)
  have hcEqX : ComputableInPolyTime
      (fun p : RawAffine R × RawAffine R => ops.norm p.1.x == ops.norm p.2.x)
      encPair encBool :=
    ComputableInPolyTime.beq (by realize_ppt) (by realize_ppt)
  have hcSumY : ComputableInPolyTime
      (fun p : RawAffine R × RawAffine R => ops.add (ops.norm p.1.y) (ops.norm p.2.y) == ops.zero)
      encPair encBool :=
    ComputableInPolyTime.beq (by realize_ppt) (.const ops.zero)
  exact (hcEqX.ite (hcSumY.ite (.const none) hbranchDbl) hbranchSec).of_enc_eq fun _ => by
    simp only [rawAddAffine, Function.comp_def]

/-- `rawAdd ops aRaw` is computable in polynomial time whenever `ops` has a `RawFieldPPT` bundle. -/
theorem computableInPolyTime_rawAdd {R : Type} [DecidableEq R] {ops : RawFieldOps R}
    {encR : R ↪ List Bool} (h : RawFieldPPT ops encR) (aRaw : R) :
    ComputableInPolyTime
      (fun p : Option (RawAffine R) × Option (RawAffine R) => rawAdd ops aRaw p.1 p.2)
      (encProd (encRawPoint R encR) (encRawPoint R encR)) (encRawPoint R encR) := by
  have _ := computableInPolyTime_rawNorm h
  have _ := computableInPolyTime_rawAddAffine h aRaw
  realize_ppt [rawAdd]

/-- Generic word-level addition on `encRaw`-encoded raw points. -/
@[expose] def wordAdd {α : Type} {encRaw : α ↪ List Bool} (decRaw : Decoder encRaw)
    (add : α → α → α) : Unit × List Bool × List Bool → List Bool
  | (_, w₁, w₂) => encRaw (add (decRaw.decode w₁) (decRaw.decode w₂))

/-- Evaluation of `wordAdd` on a concrete tuple `(d, w₁, w₂)`. -/
@[simp, scoped grind =] theorem wordAdd_apply {α : Type} {encRaw : α ↪ List Bool}
    (decRaw : Decoder encRaw) (add : α → α → α) (d : Unit) (w₁ w₂ : List Bool) :
    wordAdd decRaw add (d, w₁, w₂) = encRaw (add (decRaw.decode w₁) (decRaw.decode w₂)) := rfl

/-- Generic word-level scalar multiplication on `encRaw`-encoded raw points. -/
@[expose] def wordSmul {α : Type} {encRaw : α ↪ List Bool} (decRaw : Decoder encRaw)
    (add : α → α → α) (norm : α → α) (zeroRaw : α) : Unit × ℕ × List Bool → List Bool
  | (_, a, w) => encRaw (rawSmul add norm zeroRaw a (decRaw.decode w))

/-- Evaluation of `wordSmul` on a concrete tuple `(d, a, w)`. -/
@[simp, scoped grind =] theorem wordSmul_apply {α : Type} {encRaw : α ↪ List Bool}
    (decRaw : Decoder encRaw) (add : α → α → α) (norm : α → α) (zeroRaw : α)
    (d : Unit) (a : ℕ) (w : List Bool) :
    wordSmul decRaw add norm zeroRaw (d, a, w) =
      encRaw (rawSmul add norm zeroRaw a (decRaw.decode w)) := rfl

/-- Any polynomial-time raw addition lifts to polynomial-time `wordAdd` via `decRaw`. -/
theorem computableInPolyTime_wordAdd {α : Type} {encRaw : α ↪ List Bool}
    (decRaw : Decoder encRaw) {add : α → α → α}
    (hadd : ComputableInPolyTime (fun p : α × α => add p.1 p.2) (encProd encRaw encRaw) encRaw) :
    ComputableInPolyTime (wordAdd decRaw add) (encDescBitsPair encUnit) encBits := by
  have hdec1 :
      ComputableInPolyTime (fun p : Unit × List Bool × List Bool => decRaw.decode p.2.1)
        (encDescBitsPair encUnit) encRaw :=
    decRaw.computableInPolyTime.comp (by realize_ppt)
  have hdec2 :
      ComputableInPolyTime (fun p : Unit × List Bool × List Bool => decRaw.decode p.2.2)
        (encDescBitsPair encUnit) encRaw :=
    decRaw.computableInPolyTime.comp (by realize_ppt)
  exact (hadd.comp (hdec1.prod hdec2)).of_enc_eq fun _ => rfl

/-- Any polynomial-time raw addition and normalizer preserving a size-bounded invariant lifts to
polynomial-time `wordSmul` via `decRaw`. -/
theorem computableInPolyTime_wordSmul {α : Type} {encRaw : α ↪ List Bool}
    (decRaw : Decoder encRaw) {add : α → α → α} {norm : α → α} {zeroRaw : α}
    (hadd : ComputableInPolyTime (fun p : α × α => add p.1 p.2) (encProd encRaw encRaw) encRaw)
    (hnorm : ComputableInPolyTime norm encRaw encRaw)
    (inv : α → Prop) (hzero : inv zeroRaw)
    (hadd_inv : ∀ x y, inv (add x y))
    (C : ℕ) (hbound : ∀ x, inv x → (encRaw x).length ≤ C) :
    ComputableInPolyTime (wordSmul decRaw add norm zeroRaw)
      (encProd encUnit (encProd encNat encBits)) encBits := by
  have hstep : ComputableInPolyTime
      (fun p : (α × α) × Bool => rawSmulStep add p.1.1 p.1.2 p.2)
      (encProd (encProd encRaw encRaw) encBool) encRaw := by
    have _ := hadd
    realize_ppt [rawSmulStep]
  have hpar : ComputableInPolyTime
      (fun p : Unit × ℕ × List Bool => norm (decRaw.decode p.2.2))
      (encProd encUnit (encProd encNat encBits)) encRaw :=
    hnorm.comp (decRaw.computableInPolyTime.comp (by realize_ppt))
  have hlist : ComputableInPolyTime
      (fun p : Unit × ℕ × List Bool => p.2.1.bits.reverse)
      (encProd encUnit (encProd encNat encBits)) encBits := by
    realize_ppt
  have hfold : ComputableInPolyTime
      (fun p : Unit × ℕ × List Bool =>
        p.2.1.bits.reverse.foldl (rawSmulStep add (norm (decRaw.decode p.2.2))) zeroRaw)
      (encProd encUnit (encProd encNat encBits)) encRaw :=
    ComputableInPolyTime.foldlWith_inv
      (encP := encRaw) (encA := encBool) (encL := encBits) (encB := encRaw)
      hpar hlist (.const zeroRaw) hstep
      (inv := fun _ acc => inv acc)
      (hbase := fun _ => hzero)
      (hstep_inv := fun _ acc b _ _ => by
        dsimp only [rawSmulStep]
        split_ifs <;> exact hadd_inv _ _)
      (size := fun _ => C)
      (hsize := PolyBounded.const C)
      (hbound := fun _ acc hacc => hbound acc hacc)
  exact hfold.of_enc_eq fun _ => rfl

/-- Polynomial-time certificate for prime-field short-Weierstrass word-level scalar
multiplication modulo `p`. -/
theorem computableInPolyTime_wordSmul_prime {p : ℕ} [Fact p.Prime] (aRaw : ℕ) :
    ComputableInPolyTime
      (wordSmul (decRawPoint Decoder.nat) (rawAdd (primeFieldOps p) aRaw)
        (rawNorm (primeFieldOps p)) none)
      (encProd encUnit (encProd encNat encBits)) encBits :=
  computableInPolyTime_wordSmul (decRawPoint Decoder.nat)
    (computableInPolyTime_rawAdd (primeFieldPPT (Fact.out : p.Prime).pos) aRaw)
    (computableInPolyTime_rawNorm (primeFieldPPT (Fact.out : p.Prime).pos))
    (RawPointBounded (primeFieldSpec p).Bounded) trivial
    (rawPointBounded_rawAdd (primeFieldSpec p) aRaw)
    ((2 * (encNat p).length + 1) + (encNat p).length + 1)
    fun _ h => length_encRawPoint_of_bounded
      (fun _ hr => length_encNat_mono (Nat.le_of_lt hr)) h

/-- Canonical membership check for `encRawPoint`-encoded points on the short-Weierstrass curve
`y² ≡ x³ + a x + b (mod p)` over `ZMod p`: verifies canonical encoding, reduced coordinates
`< p`, and the short-Weierstrass curve equation (with `none` representing infinity). -/
@[expose] def isOnShortWeierstrassRaw (p a b : ℕ) (q : Unit × List Bool) : Bool :=
  let w := q.2
  let raw := (decRawPoint Decoder.nat).decode w
  (encRawPoint ℕ encNat raw == w) &&
    match raw with
    | none => true
    | some P =>
      decide (P.x < p ∧ P.y < p ∧
        P.y * P.y % p = (P.x * P.x * P.x + a * P.x + b) % p)

/-- Polynomial-time certificate for `isOnShortWeierstrassRaw p a b`. -/
theorem computableInPolyTime_isOnShortWeierstrassRaw (p a b : ℕ) :
    ComputableInPolyTime (isOnShortWeierstrassRaw p a b) (encProd encUnit encBits) encBool := by
  have hdec :
      ComputableInPolyTime (fun q : Unit × List Bool => (decRawPoint Decoder.nat).decode q.2)
        (encProd encUnit encBits) (encRawPoint ℕ encNat) :=
    (decRawPoint Decoder.nat).computableInPolyTime.comp (by realize_ppt)
  have henc : ComputableInPolyTime
      (fun q : Unit × List Bool => encRawPoint ℕ encNat ((decRawPoint Decoder.nat).decode q.2))
      (encProd encUnit encBits) encBits :=
    hdec.of_enc_eq fun _ => rfl
  have hcheck : ComputableInPolyTime
      (fun P : RawAffine ℕ =>
        decide (P.x < p ∧ P.y < p ∧ P.y * P.y % p = (P.x * P.x * P.x + a * P.x + b) % p))
      (encRawAffine ℕ encNat) encBool := by
    have _ : ComputableInPolyTime (fun _ : RawAffine ℕ => p) (encRawAffine ℕ encNat) encNat :=
      .const p
    have _ : ComputableInPolyTime (fun _ : RawAffine ℕ => a) (encRawAffine ℕ encNat) encNat :=
      .const a
    have _ : ComputableInPolyTime (fun _ : RawAffine ℕ => b) (encRawAffine ℕ encNat) encNat :=
      .const b
    realize_ppt
  have _ := hdec
  have _ := henc
  have _ := hcheck
  realize_ppt [isOnShortWeierstrassRaw]

/-! ### Generic cofactor-1 prime-field short-Weierstrass subgroup decoder -/

/-- Canonical decoder for `encRawPoint`-encoded elements of a cofactor-1 prime-field
short-Weierstrass curve `y² = x³ + a x + b` over `ZMod p`, rejecting every non-canonical or
off-curve word. -/
def decodeCofactorOneSubgroup {p aNat bNat : ℕ} [Fact p.Prime] {W : WeierstrassCurve (ZMod p)}
    [W.IsElliptic] (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
    (ha₄ : W.a₄ = (aNat : ZMod p)) (ha₆ : W.a₆ = (bNat : ZMod p))
    {G : W.toAffine.Point} (hmem : ∀ P, P ∈ AddSubgroup.zmultiples G)
    (_ : Unit) (w : List Bool) : Option (AddSubgroup.zmultiples G) :=
  if h : isOnShortWeierstrassRaw p aNat bNat ((), w) = true then
    match hraw : (decRawPoint Decoder.nat).decode w with
    | none => some 0
    | some P =>
      have hcurve : P.x < p ∧ P.y < p ∧
          P.y * P.y % p = (P.x * P.x * P.x + aNat * P.x + bNat) % p := by
        simp only [isOnShortWeierstrassRaw, hraw, Bool.and_eq_true, decide_eq_true_eq] at h
        exact h.2
      have hEq : W.toAffine.Equation (P.x : ZMod p) (P.y : ZMod p) := by
        rw [WeierstrassCurve.Affine.equation_iff]
        simp only [WeierstrassCurve.toAffine, ha₁, ha₂, ha₃, ha₄, ha₆, zero_mul, add_zero]
        have hcast := (ZMod.natCast_eq_natCast_iff' _ _ p).mpr hcurve.2.2
        simpa [pow_two, pow_succ, Nat.cast_add, Nat.cast_mul] using hcast
      let pt : W.toAffine.Point :=
        .some (P.x : ZMod p) (P.y : ZMod p)
          (WeierstrassCurve.Affine.equation_iff_nonsingular.mp hEq)
      some ⟨pt, hmem pt⟩
  else none

/-- `decodeCofactorOneSubgroup` accepts only canonical `encRawPoint` encodings. -/
theorem encode_eq_of_decodeCofactorOneSubgroup_eq_some {p aNat bNat : ℕ} [Fact p.Prime]
    {W : WeierstrassCurve (ZMod p)} [W.IsElliptic]
    {ha₁ : W.a₁ = 0} {ha₂ : W.a₂ = 0} {ha₃ : W.a₃ = 0}
    {ha₄ : W.a₄ = (aNat : ZMod p)} {ha₆ : W.a₆ = (bNat : ZMod p)}
    {G : W.toAffine.Point} {hmem : ∀ P, P ∈ AddSubgroup.zmultiples G}
    {d : Unit} {w : List Bool} {x : AddSubgroup.zmultiples G}
    (h : decodeCofactorOneSubgroup ha₁ ha₂ ha₃ ha₄ ha₆ hmem d w = some x) :
    w = encRawPoint ℕ encNat (toRaw ZMod.val x.val) := by
  by_cases he : isOnShortWeierstrassRaw p aNat bNat ((), w) = true
  · simp only [decodeCofactorOneSubgroup, he, ↓reduceDIte] at h
    split at h
    · next hraw =>
      cases h
      simp only [isOnShortWeierstrassRaw, hraw, Bool.and_eq_true, beq_iff_eq] at he
      exact he.1.symm
    · next P hraw =>
      cases h
      simp only [isOnShortWeierstrassRaw, hraw, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at he
      refine he.1.symm.trans (congrArg (encRawPoint ℕ encNat) ?_)
      simp [toRaw, ZMod.val_natCast_of_lt he.2.1, ZMod.val_natCast_of_lt he.2.2.1]
  · simp [decodeCofactorOneSubgroup, he] at h

/-- Every encoded point on a short-Weierstrass curve over `ZMod p` passes
`isOnShortWeierstrassRaw`. -/
theorem isOnShortWeierstrassRaw_encode {p aNat bNat : ℕ} [NeZero p]
    {W : WeierstrassCurve (ZMod p)} (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
    (ha₄ : W.a₄ = (aNat : ZMod p)) (ha₆ : W.a₆ = (bNat : ZMod p))
    (d : Unit) (P : W.toAffine.Point) :
    isOnShortWeierstrassRaw p aNat bNat (d, encRawPoint ℕ encNat (toRaw ZMod.val P)) = true := by
  cases P with
  | zero =>
    have h0 : toRaw (W := W) ZMod.val .zero = none := rfl
    simp only [isOnShortWeierstrassRaw, h0, (decRawPoint Decoder.nat).decode_enc,
      beq_self_eq_true, Bool.true_and]
  | some x y hns =>
    have heq := (WeierstrassCurve.Affine.equation_iff x y).mp hns.1
    simp only [WeierstrassCurve.toAffine, ha₁, ha₂, ha₃, ha₄, ha₆, zero_mul, add_zero] at heq
    have hmod : y.val * y.val % p = (x.val * x.val * x.val + aNat * x.val + bNat) % p := by
      rw [← ZMod.natCast_eq_natCast_iff']
      simpa [pow_two, pow_succ, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] using heq
    simp only [isOnShortWeierstrassRaw, (decRawPoint Decoder.nat).decode_enc, toRaw_some,
      beq_self_eq_true, Bool.true_and, decide_eq_true_eq]
    exact ⟨ZMod.val_lt x, ZMod.val_lt y, hmod⟩

/-- Decoding an encoded subgroup element recovers it. -/
theorem decodeCofactorOneSubgroup_encode {p aNat bNat : ℕ} [Fact p.Prime]
    {W : WeierstrassCurve (ZMod p)} [W.IsElliptic]
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
    (ha₄ : W.a₄ = (aNat : ZMod p)) (ha₆ : W.a₆ = (bNat : ZMod p))
    {G : W.toAffine.Point} (hmem : ∀ P, P ∈ AddSubgroup.zmultiples G)
    (d : Unit) (x : AddSubgroup.zmultiples G) :
    decodeCofactorOneSubgroup ha₁ ha₂ ha₃ ha₄ ha₆ hmem d
      (encRawPoint ℕ encNat (toRaw ZMod.val x.val)) = some x := by
  cases h : decodeCofactorOneSubgroup ha₁ ha₂ ha₃ ha₄ ha₆ hmem d
      (encRawPoint ℕ encNat (toRaw ZMod.val x.val)) with
  | none =>
    simp only [decodeCofactorOneSubgroup,
      isOnShortWeierstrassRaw_encode ha₁ ha₂ ha₃ ha₄ ha₆ () x.val, ↓reduceDIte] at h
    split at h <;> cases h
  | some y =>
    have henc := encode_eq_of_decodeCofactorOneSubgroup_eq_some h
    exact congrArg some (Subtype.ext (toRaw_injective (ZMod.val_injective p)
      ((encRawPoint ℕ encNat).injective henc.symm)))

/-- `(decodeCofactorOneSubgroup ... q.1 q.2).isSome` agrees with
`isOnShortWeierstrassRaw p aNat bNat q`. -/
@[simp] theorem isSome_decodeCofactorOneSubgroup_eq {p aNat bNat : ℕ} [Fact p.Prime]
    {W : WeierstrassCurve (ZMod p)} [W.IsElliptic]
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
    (ha₄ : W.a₄ = (aNat : ZMod p)) (ha₆ : W.a₆ = (bNat : ZMod p))
    {G : W.toAffine.Point} (hmem : ∀ P, P ∈ AddSubgroup.zmultiples G) (q : Unit × List Bool) :
    (decodeCofactorOneSubgroup ha₁ ha₂ ha₃ ha₄ ha₆ hmem q.1 q.2).isSome =
      isOnShortWeierstrassRaw p aNat bNat q := by
  rcases q with ⟨⟨⟩, w⟩
  by_cases h : isOnShortWeierstrassRaw p aNat bNat ((), w) = true
  · simp only [decodeCofactorOneSubgroup, h, ↓reduceDIte]
    split <;> rfl
  · simp [decodeCofactorOneSubgroup, h]

end Cslib.Crypto.ShortWeierstrassRaw
