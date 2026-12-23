/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Int.Interval

import Mathlib.Algebra.Quaternion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hurwitz Integer Quaternions

Computable (`0` `noncomputable` public definitions) formalization of the maximal order of Hurwitz
integer quaternions with a zero-`Real`, zero-`Complex` public import closure:

* Doubled-coordinate representation `HurwitzQuat` encoding `(s + x 𝐢 + y 𝐣 + z 𝐤) / 2` with
  `s ≡ x ≡ y ≡ z (mod 2)` (`2 ℤ⁴` = Lipschitz integers; `(2 ℤ + 1)⁴` = half-integers).
* Ring structure `instRingHurwitzQuat` with explicit Hamilton coordinate specification
  `hurwitzQuat_ring_spec`, conjugation `hurwitzConj`, reduced norm `hurwitzNorm`, norm
  multiplicativity `hurwitzNorm_mul`, and zero-divisor-free cancellation.
* Norm-Euclidean left-ideal division `hurwitzQuat_left_div` and explicit enumeration of all `24`
  Hurwitz units `hurwitzUnits` (`card_hurwitzUnits_and_mem`, A. Hurwitz 1896).

## Main definitions

* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.HurwitzQuat`: doubled-coordinate Hurwitz integer
  quaternion type.
* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.instRingHurwitzQuat`: computable `Ring`
  structure on `HurwitzQuat`.
* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.hurwitzNorm`: computable reduced quaternion
  norm `(s² + x² + y² + z²) / 4 ∈ ℕ`.
* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.hurwitzConj`: quaternion conjugation on
  `HurwitzQuat`.
* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.hurwitzUnits`: computable `Finset` of all `24`
  Hurwitz units.

## Main results

* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.hurwitzQuat_ring_spec`: explicit Hamilton
  coordinate specification for `instRingHurwitzQuat`.
* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.hurwitzNorm_mul`: multiplicativity of
  `hurwitzNorm`.
* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.hurwitzQuat_left_div`: norm-Euclidean left
  division (so every left ideal is principal).
* `Cslib.NumberTheory.QuadraticFormsAndFourSquares.card_hurwitzUnits_and_mem`: exact cardinality
  (`24`) and norm-`1` characterization of `hurwitzUnits`.

## Implementation notes

Ring laws, norm multiplicativity, conjugation identities, and zero-divisor freedom are transferred
from Mathlib's rational quaternion algebra `ℍ[ℚ]` via the private injective embedding
`toQuatRat`, keeping `Mathlib.Algebra.Quaternion` a private import and all public definitions
computable. Multiplication parity witnesses are bundled in the private `Prop`-valued structure
`HurwitzMulParity` so coordinate projections remain named and readable.

## References

* A. Hurwitz, *Ueber die Zahlentheorie der Quaternionen*, Nachr. Ges. Wiss. Göttingen Math.-Phys.
  Kl. (1896), 313–340.
-/

public section

namespace Cslib.NumberTheory.QuadraticFormsAndFourSquares

open scoped Quaternion

/-! ### Doubled-coordinate Hurwitz quaternions and ring structure -/

/-- Doubled-coordinate Hurwitz integer quaternion `(s + x 𝐢 + y 𝐣 + z 𝐤) / 2` with
`s ≡ x ≡ y ≡ z (mod 2)` (`2 ℤ⁴` = Lipschitz integers; `(2 ℤ + 1)⁴` = half-integers). -/
structure HurwitzQuat where
  /-- Doubled real coordinate `s`. -/
  s : ℤ
  /-- Doubled `𝐢`-coordinate `x`. -/
  x : ℤ
  /-- Doubled `𝐣`-coordinate `y`. -/
  y : ℤ
  /-- Doubled `𝐤`-coordinate `z`. -/
  z : ℤ
  /-- Parity agreement `s ≡ x (mod 2)`. -/
  hx : s % 2 = x % 2
  /-- Parity agreement `s ≡ y (mod 2)`. -/
  hy : s % 2 = y % 2
  /-- Parity agreement `s ≡ z (mod 2)`. -/
  hz : s % 2 = z % 2
  deriving DecidableEq

/-- Extensionality for `HurwitzQuat`: equality is determined by the four doubled coordinates. -/
@[ext] theorem HurwitzQuat.ext {p q : HurwitzQuat}
    (hs : p.s = q.s) (hx : p.x = q.x) (hy : p.y = q.y) (hz : p.z = q.z) : p = q := by
  cases p
  cases q
  dsimp only at hs hx hy hz
  subst hs hx hy hz
  rfl

private theorem add_mod_two_congr {a b c d : ℤ} (h1 : a % 2 = b % 2) (h2 : c % 2 = d % 2) :
    (a + c) % 2 = (b + d) % 2 := by
  omega

private theorem neg_mod_two_congr {a b : ℤ} (h : a % 2 = b % 2) : (-a) % 2 = (-b) % 2 := by
  omega

private theorem sub_mod_two_congr {a b c d : ℤ} (h1 : a % 2 = b % 2) (h2 : c % 2 = d % 2) :
    (a - c) % 2 = (b - d) % 2 := by
  omega

private theorem mul_mod_two_congr (n a b : ℤ) (h : a % 2 = b % 2) :
    (n * a) % 2 = (n * b) % 2 := by
  rw [Int.mul_emod, h, ← Int.mul_emod]

private theorem hurwitz_coords_div_two (q : HurwitzQuat) :
    ∃ s₁ x₁ y₁ z₁ : ℤ, q.s = 2 * s₁ + q.s % 2 ∧ q.x = 2 * x₁ + q.s % 2 ∧
      q.y = 2 * y₁ + q.s % 2 ∧ q.z = 2 * z₁ + q.s % 2 :=
  ⟨q.s / 2, q.x / 2, q.y / 2, q.z / 2,
    by omega,
    by have := q.hx
       omega,
    by have := q.hy
       omega,
    by have := q.hz
       omega⟩

/-- Evenness and shared parity of the doubled Hamilton product coordinates of `p` and `q`. -/
private structure HurwitzMulParity (p q : HurwitzQuat) : Prop where
  even_s : (p.s * q.s - p.x * q.x - p.y * q.y - p.z * q.z) % 2 = 0
  even_x : (p.s * q.x + p.x * q.s + p.y * q.z - p.z * q.y) % 2 = 0
  even_y : (p.s * q.y - p.x * q.z + p.y * q.s + p.z * q.x) % 2 = 0
  even_z : (p.s * q.z + p.x * q.y - p.y * q.x + p.z * q.s) % 2 = 0
  hx : ((p.s * q.s - p.x * q.x - p.y * q.y - p.z * q.z) / 2) % 2 =
    ((p.s * q.x + p.x * q.s + p.y * q.z - p.z * q.y) / 2) % 2
  hy : ((p.s * q.s - p.x * q.x - p.y * q.y - p.z * q.z) / 2) % 2 =
    ((p.s * q.y - p.x * q.z + p.y * q.s + p.z * q.x) / 2) % 2
  hz : ((p.s * q.s - p.x * q.x - p.y * q.y - p.z * q.z) / 2) % 2 =
    ((p.s * q.z + p.x * q.y - p.y * q.x + p.z * q.s) / 2) % 2

private theorem hurwitz_mul_parity (p q : HurwitzQuat) : HurwitzMulParity p q := by
  obtain ⟨s₁, x₁, y₁, z₁, hs₁, hx₁, hy₁, hz₁⟩ := hurwitz_coords_div_two p
  obtain ⟨s₂, x₂, y₂, z₂, hs₂, hx₂, hy₂, hz₂⟩ := hurwitz_coords_div_two q
  set r₁ := p.s % 2
  set r₂ := q.s % 2
  have e0 : p.s * q.s - p.x * q.x - p.y * q.y - p.z * q.z =
      2 * (2 * (s₁ * s₂ - x₁ * x₂ - y₁ * y₂ - z₁ * z₂) +
        r₂ * (s₁ - x₁ - y₁ - z₁) + r₁ * (s₂ - x₂ - y₂ - z₂) - r₁ * r₂) := by
    rw [hs₁, hx₁, hy₁, hz₁, hs₂, hx₂, hy₂, hz₂]
    ring
  have d1 : (p.s * q.x + p.x * q.s + p.y * q.z - p.z * q.y) -
      (p.s * q.s - p.x * q.x - p.y * q.y - p.z * q.z) =
      4 * ((s₁ * x₂ + x₁ * s₂ + y₁ * z₂ - z₁ * y₂) - (s₁ * s₂ - x₁ * x₂ - y₁ * y₂ - z₁ * z₂) +
        r₂ * (x₁ + y₁) + r₁ * (x₂ + z₂) + r₁ * r₂) := by
    rw [hs₁, hx₁, hy₁, hz₁, hs₂, hx₂, hy₂, hz₂]
    ring
  have d2 : (p.s * q.y - p.x * q.z + p.y * q.s + p.z * q.x) -
      (p.s * q.s - p.x * q.x - p.y * q.y - p.z * q.z) =
      4 * ((s₁ * y₂ - x₁ * z₂ + y₁ * s₂ + z₁ * x₂) - (s₁ * s₂ - x₁ * x₂ - y₁ * y₂ - z₁ * z₂) +
        r₂ * (y₁ + z₁) + r₁ * (x₂ + y₂) + r₁ * r₂) := by
    rw [hs₁, hx₁, hy₁, hz₁, hs₂, hx₂, hy₂, hz₂]
    ring
  have d3 : (p.s * q.z + p.x * q.y - p.y * q.x + p.z * q.s) -
      (p.s * q.s - p.x * q.x - p.y * q.y - p.z * q.z) =
      4 * ((s₁ * z₂ + x₁ * y₂ - y₁ * x₂ + z₁ * s₂) - (s₁ * s₂ - x₁ * x₂ - y₁ * y₂ - z₁ * z₂) +
        r₂ * (x₁ + z₁) + r₁ * (y₂ + z₂) + r₁ * r₂) := by
    rw [hs₁, hx₁, hy₁, hz₁, hs₂, hx₂, hy₂, hz₂]
    ring
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private def toQuatRat (q : HurwitzQuat) : ℍ[ℚ] :=
  ⟨(q.s : ℚ) / 2, (q.x : ℚ) / 2, (q.y : ℚ) / 2, (q.z : ℚ) / 2⟩

private theorem toQuatRat_injective : Function.Injective toQuatRat := by
  intro p q h
  have hs : (p.s : ℚ) / 2 = (q.s : ℚ) / 2 := congrArg QuaternionAlgebra.re h
  have hx : (p.x : ℚ) / 2 = (q.x : ℚ) / 2 := congrArg QuaternionAlgebra.imI h
  have hy : (p.y : ℚ) / 2 = (q.y : ℚ) / 2 := congrArg QuaternionAlgebra.imJ h
  have hz : (p.z : ℚ) / 2 = (q.z : ℚ) / 2 := congrArg QuaternionAlgebra.imK h
  exact HurwitzQuat.ext
    (by exact_mod_cast (by linarith only [hs] : (p.s : ℚ) = q.s))
    (by exact_mod_cast (by linarith only [hx] : (p.x : ℚ) = q.x))
    (by exact_mod_cast (by linarith only [hy] : (p.y : ℚ) = q.y))
    (by exact_mod_cast (by linarith only [hz] : (p.z : ℚ) = q.z))

private def hurwitzMul (p q : HurwitzQuat) : HurwitzQuat :=
  ⟨(p.s * q.s - p.x * q.x - p.y * q.y - p.z * q.z) / 2,
   (p.s * q.x + p.x * q.s + p.y * q.z - p.z * q.y) / 2,
   (p.s * q.y - p.x * q.z + p.y * q.s + p.z * q.x) / 2,
   (p.s * q.z + p.x * q.y - p.y * q.x + p.z * q.s) / 2,
   (hurwitz_mul_parity p q).hx,
   (hurwitz_mul_parity p q).hy,
   (hurwitz_mul_parity p q).hz⟩

private theorem two_mul_hurwitzMul_coords (p q : HurwitzQuat) :
    2 * (hurwitzMul p q).s = p.s * q.s - p.x * q.x - p.y * q.y - p.z * q.z ∧
    2 * (hurwitzMul p q).x = p.s * q.x + p.x * q.s + p.y * q.z - p.z * q.y ∧
    2 * (hurwitzMul p q).y = p.s * q.y - p.x * q.z + p.y * q.s + p.z * q.x ∧
    2 * (hurwitzMul p q).z = p.s * q.z + p.x * q.y - p.y * q.x + p.z * q.s := by
  have hp := hurwitz_mul_parity p q
  exact ⟨Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hp.even_s),
    Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hp.even_x),
    Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hp.even_y),
    Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hp.even_z)⟩

private theorem toQuatRat_hurwitzMul (p q : HurwitzQuat) :
    toQuatRat (hurwitzMul p q) = toQuatRat p * toQuatRat q := by
  obtain ⟨hs, hx, hy, hz⟩ := two_mul_hurwitzMul_coords p q
  have hsQ : 2 * ((hurwitzMul p q).s : ℚ) =
      (p.s : ℚ) * q.s - p.x * q.x - p.y * q.y - p.z * q.z := by exact_mod_cast hs
  have hxQ : 2 * ((hurwitzMul p q).x : ℚ) =
      (p.s : ℚ) * q.x + p.x * q.s + p.y * q.z - p.z * q.y := by exact_mod_cast hx
  have hyQ : 2 * ((hurwitzMul p q).y : ℚ) =
      (p.s : ℚ) * q.y - p.x * q.z + p.y * q.s + p.z * q.x := by exact_mod_cast hy
  have hzQ : 2 * ((hurwitzMul p q).z : ℚ) =
      (p.s : ℚ) * q.z + p.x * q.y - p.y * q.x + p.z * q.s := by exact_mod_cast hz
  ext <;> simp only [toQuatRat, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul] <;> linarith only [hsQ, hxQ, hyQ, hzQ]

private theorem toQuatRat_div_two_double (n : ℤ) : ((2 * n : ℤ) : ℚ) / 2 = (n : ℚ) := by
  push_cast
  ring

private theorem toQuatRat_one_coords :
    toQuatRat ⟨2, 0, 0, 0, rfl, rfl, rfl⟩ = 1 := by
  ext <;> first
    | exact (by norm_num : ((2 : ℤ) : ℚ) / 2 = 1)
    | exact (by norm_num : ((0 : ℤ) : ℚ) / 2 = 0)

private theorem toQuatRat_zero_coords :
    toQuatRat ⟨0, 0, 0, 0, rfl, rfl, rfl⟩ = 0 := by
  ext <;> exact (by norm_num : ((0 : ℤ) : ℚ) / 2 = 0)

@[instance_reducible]
private def hurwitzRingAux : Ring HurwitzQuat :=
  letI : Zero HurwitzQuat := ⟨⟨0, 0, 0, 0, rfl, rfl, rfl⟩⟩
  letI : One HurwitzQuat := ⟨⟨2, 0, 0, 0, rfl, rfl, rfl⟩⟩
  letI : Add HurwitzQuat := ⟨fun p q => ⟨p.s + q.s, p.x + q.x, p.y + q.y, p.z + q.z,
    add_mod_two_congr p.hx q.hx,
    add_mod_two_congr p.hy q.hy,
    add_mod_two_congr p.hz q.hz⟩⟩
  letI : Neg HurwitzQuat := ⟨fun p => ⟨-p.s, -p.x, -p.y, -p.z,
    neg_mod_two_congr p.hx, neg_mod_two_congr p.hy, neg_mod_two_congr p.hz⟩⟩
  letI : Sub HurwitzQuat := ⟨fun p q => ⟨p.s - q.s, p.x - q.x, p.y - q.y, p.z - q.z,
    sub_mod_two_congr p.hx q.hx,
    sub_mod_two_congr p.hy q.hy,
    sub_mod_two_congr p.hz q.hz⟩⟩
  letI : Mul HurwitzQuat := ⟨hurwitzMul⟩
  letI : SMul ℕ HurwitzQuat := ⟨fun n p => ⟨(n : ℤ) * p.s, (n : ℤ) * p.x, (n : ℤ) * p.y,
    (n : ℤ) * p.z,
    mul_mod_two_congr (n : ℤ) p.s p.x p.hx,
    mul_mod_two_congr (n : ℤ) p.s p.y p.hy,
    mul_mod_two_congr (n : ℤ) p.s p.z p.hz⟩⟩
  letI : SMul ℤ HurwitzQuat := ⟨fun n p => ⟨n * p.s, n * p.x, n * p.y, n * p.z,
    mul_mod_two_congr n p.s p.x p.hx,
    mul_mod_two_congr n p.s p.y p.hy,
    mul_mod_two_congr n p.s p.z p.hz⟩⟩
  letI : Pow HurwitzQuat ℕ := ⟨fun x n => npowRec n x⟩
  letI : NatCast HurwitzQuat := ⟨fun n => ⟨2 * (n : ℤ), 0, 0, 0, by omega, by omega, by omega⟩⟩
  letI : IntCast HurwitzQuat := ⟨fun n => ⟨2 * n, 0, 0, 0, by omega, by omega, by omega⟩⟩
  toQuatRat_injective.ring toQuatRat
    toQuatRat_zero_coords
    toQuatRat_one_coords
    (fun _ _ => by ext <;> exact (congrArg (· / 2) (Int.cast_add _ _)).trans (add_div _ _ 2))
    toQuatRat_hurwitzMul
    (fun _ => by ext <;> exact (congrArg (· / 2) (Int.cast_neg _)).trans (neg_div 2 _))
    (fun _ _ => by ext <;> exact (congrArg (· / 2) (Int.cast_sub _ _)).trans (sub_div _ _ 2))
    (fun n _ => by
      rw [nsmul_eq_mul, ← Quaternion.coe_natCast, Quaternion.coe_mul_eq_smul]
      ext <;> exact
        (congrArg (· / (2 : ℚ))
          ((Int.cast_mul (n : ℤ) _).trans (congrArg (· * _) (Int.cast_natCast n)))).trans
          (mul_div_assoc (n : ℚ) _ 2))
    (fun n _ => by
      rw [zsmul_eq_mul, ← Quaternion.coe_intCast, Quaternion.coe_mul_eq_smul]
      ext <;> exact (congrArg (· / 2) (Int.cast_mul n _)).trans (mul_div_assoc _ _ 2))
    (fun p n => by
      induction n with
      | zero => exact toQuatRat_one_coords
      | succ n ih => exact (toQuatRat_hurwitzMul (p ^ n) p).trans (by rw [ih, pow_succ]))
    (fun n => by
      ext <;> first
        | exact (toQuatRat_div_two_double (n : ℤ)).trans (Int.cast_natCast n)
        | exact (by norm_num : ((0 : ℤ) : ℚ) / 2 = 0))
    (fun n => by
      ext <;> first
        | exact toQuatRat_div_two_double n
        | exact (by norm_num : ((0 : ℤ) : ℚ) / 2 = 0))

/-- Ring structure on `HurwitzQuat` with Hamilton quaternion multiplication in doubled
coordinates. -/
instance instRingHurwitzQuat : Ring HurwitzQuat where
  add p q := ⟨p.s + q.s, p.x + q.x, p.y + q.y, p.z + q.z,
    by exact add_mod_two_congr p.hx q.hx,
    by exact add_mod_two_congr p.hy q.hy,
    by exact add_mod_two_congr p.hz q.hz⟩
  zero := ⟨0, 0, 0, 0, rfl, rfl, rfl⟩
  neg p := ⟨-p.s, -p.x, -p.y, -p.z,
    by exact neg_mod_two_congr p.hx,
    by exact neg_mod_two_congr p.hy,
    by exact neg_mod_two_congr p.hz⟩
  sub p q := ⟨p.s - q.s, p.x - q.x, p.y - q.y, p.z - q.z,
    by exact sub_mod_two_congr p.hx q.hx,
    by exact sub_mod_two_congr p.hy q.hy,
    by exact sub_mod_two_congr p.hz q.hz⟩
  one := ⟨2, 0, 0, 0, rfl, rfl, rfl⟩
  mul p q :=
    ⟨(p.s * q.s - p.x * q.x - p.y * q.y - p.z * q.z) / 2,
     (p.s * q.x + p.x * q.s + p.y * q.z - p.z * q.y) / 2,
     (p.s * q.y - p.x * q.z + p.y * q.s + p.z * q.x) / 2,
     (p.s * q.z + p.x * q.y - p.y * q.x + p.z * q.s) / 2,
     by exact (hurwitz_mul_parity p q).hx,
     by exact (hurwitz_mul_parity p q).hy,
     by exact (hurwitz_mul_parity p q).hz⟩
  nsmul n p := ⟨(n : ℤ) * p.s, (n : ℤ) * p.x, (n : ℤ) * p.y, (n : ℤ) * p.z,
    by exact mul_mod_two_congr (n : ℤ) p.s p.x p.hx,
    by exact mul_mod_two_congr (n : ℤ) p.s p.y p.hy,
    by exact mul_mod_two_congr (n : ℤ) p.s p.z p.hz⟩
  zsmul n p := ⟨n * p.s, n * p.x, n * p.y, n * p.z,
    by exact mul_mod_two_congr n p.s p.x p.hx,
    by exact mul_mod_two_congr n p.s p.y p.hy,
    by exact mul_mod_two_congr n p.s p.z p.hz⟩
  natCast n := ⟨2 * (n : ℤ), 0, 0, 0, by omega, by omega, by omega⟩
  intCast n := ⟨2 * n, 0, 0, 0, by omega, by omega, by omega⟩
  nsmul_zero := by exact hurwitzRingAux.nsmul_zero
  nsmul_succ := by exact hurwitzRingAux.nsmul_succ
  zsmul_zero' := by exact hurwitzRingAux.zsmul_zero'
  zsmul_succ' := by exact hurwitzRingAux.zsmul_succ'
  zsmul_neg' := by exact hurwitzRingAux.zsmul_neg'
  add_assoc := by exact hurwitzRingAux.add_assoc
  zero_add := by exact hurwitzRingAux.zero_add
  add_zero := by exact hurwitzRingAux.add_zero
  add_comm := by exact hurwitzRingAux.add_comm
  sub_eq_add_neg := by exact hurwitzRingAux.sub_eq_add_neg
  neg_add_cancel := by exact hurwitzRingAux.neg_add_cancel
  zero_mul := by exact hurwitzRingAux.zero_mul
  mul_zero := by exact hurwitzRingAux.mul_zero
  one_mul := by exact hurwitzRingAux.one_mul
  mul_one := by exact hurwitzRingAux.mul_one
  left_distrib := by exact hurwitzRingAux.left_distrib
  right_distrib := by exact hurwitzRingAux.right_distrib
  mul_assoc := by exact hurwitzRingAux.mul_assoc
  natCast_zero := by exact hurwitzRingAux.natCast_zero
  natCast_succ := by exact hurwitzRingAux.natCast_succ
  intCast_ofNat := by exact hurwitzRingAux.intCast_ofNat
  intCast_negSucc := by exact hurwitzRingAux.intCast_negSucc

/-- Doubled-coordinate multiplication formulas for `p * q` in `HurwitzQuat`. -/
theorem two_mul_hurwitzMul (p q : HurwitzQuat) :
    2 * (p * q).s = p.s * q.s - p.x * q.x - p.y * q.y - p.z * q.z ∧
    2 * (p * q).x = p.s * q.x + p.x * q.s + p.y * q.z - p.z * q.y ∧
    2 * (p * q).y = p.s * q.y - p.x * q.z + p.y * q.s + p.z * q.x ∧
    2 * (p * q).z = p.s * q.z + p.x * q.y - p.y * q.x + p.z * q.s :=
  two_mul_hurwitzMul_coords p q

private theorem toQuatRat_zero : toQuatRat 0 = 0 :=
  toQuatRat_zero_coords

private theorem toQuatRat_mul (p q : HurwitzQuat) :
    toQuatRat (p * q) = toQuatRat p * toQuatRat q :=
  toQuatRat_hurwitzMul p q

private theorem toQuatRat_natCast (n : ℕ) : toQuatRat (n : HurwitzQuat) = (n : ℍ[ℚ]) := by
  ext <;> first
    | exact (toQuatRat_div_two_double (n : ℤ)).trans (Int.cast_natCast n)
    | exact (by norm_num : ((0 : ℤ) : ℚ) / 2 = 0)

/-- Explicit Hamilton-quaternion coordinate specification for `instRingHurwitzQuat`. -/
theorem hurwitzQuat_ring_spec (p q : HurwitzQuat) :
    (0 : HurwitzQuat).s = 0 ∧ (0 : HurwitzQuat).x = 0 ∧
    (0 : HurwitzQuat).y = 0 ∧ (0 : HurwitzQuat).z = 0 ∧
    (1 : HurwitzQuat).s = 2 ∧ (1 : HurwitzQuat).x = 0 ∧
    (1 : HurwitzQuat).y = 0 ∧ (1 : HurwitzQuat).z = 0 ∧
    (p + q).s = p.s + q.s ∧ (p + q).x = p.x + q.x ∧
    (p + q).y = p.y + q.y ∧ (p + q).z = p.z + q.z ∧
    2 * (p * q).s = p.s * q.s - p.x * q.x - p.y * q.y - p.z * q.z ∧
    2 * (p * q).x = p.s * q.x + p.x * q.s + p.y * q.z - p.z * q.y ∧
    2 * (p * q).y = p.s * q.y - p.x * q.z + p.y * q.s + p.z * q.x ∧
    2 * (p * q).z = p.s * q.z + p.x * q.y - p.y * q.x + p.z * q.s := by
  obtain ⟨hs, hx, hy, hz⟩ := two_mul_hurwitzMul p q
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs, hx, hy, hz⟩

/-! ### Reduced norm, conjugation, and cancellation -/

/-- Reduced quaternion norm `(s² + x² + y² + z²) / 4 ∈ ℕ` (strictly multiplicative). -/
@[expose] def hurwitzNorm (q : HurwitzQuat) : ℕ :=
  ((q.s ^ 2 + q.x ^ 2 + q.y ^ 2 + q.z ^ 2) / 4).toNat

/-- Coordinate identity `4 * hurwitzNorm q = q.s² + q.x² + q.y² + q.z²`. -/
theorem four_mul_hurwitzNorm (q : HurwitzQuat) :
    4 * (hurwitzNorm q : ℤ) = q.s ^ 2 + q.x ^ 2 + q.y ^ 2 + q.z ^ 2 := by
  have hpar4 : (q.s ^ 2 + q.x ^ 2 + q.y ^ 2 + q.z ^ 2) % 4 = 0 := by
    obtain ⟨s₁, x₁, y₁, z₁, hs₁, hx₁, hy₁, hz₁⟩ := hurwitz_coords_div_two q
    set r := q.s % 2
    have hr : r ^ 2 = r := by
      have h01 : r = 0 ∨ r = 1 := by omega
      rcases h01 with h | h <;> rw [h] <;> decide
    have hid : q.s ^ 2 + q.x ^ 2 + q.y ^ 2 + q.z ^ 2 =
        4 * (s₁ ^ 2 + x₁ ^ 2 + y₁ ^ 2 + z₁ ^ 2 + r * (s₁ + x₁ + y₁ + z₁) + r ^ 2) := by
      rw [hs₁, hx₁, hy₁, hz₁]
      ring
    omega
  have hnn : 0 ≤ q.s ^ 2 + q.x ^ 2 + q.y ^ 2 + q.z ^ 2 := by
    nlinarith only [sq_nonneg q.s, sq_nonneg q.x, sq_nonneg q.y, sq_nonneg q.z]
  dsimp only [hurwitzNorm]
  have hdiv_nn : 0 ≤ (q.s ^ 2 + q.x ^ 2 + q.y ^ 2 + q.z ^ 2) / 4 := Int.ediv_nonneg hnn (by decide)
  rw [Int.toNat_of_nonneg hdiv_nn]
  omega

private theorem normSq_toQuatRat (q : HurwitzQuat) :
    Quaternion.normSq (toQuatRat q) = (hurwitzNorm q : ℚ) := by
  have h4 : 4 * (hurwitzNorm q : ℚ) = (q.s : ℚ) ^ 2 + q.x ^ 2 + q.y ^ 2 + q.z ^ 2 := by
    exact_mod_cast four_mul_hurwitzNorm q
  rw [Quaternion.normSq_def']
  dsimp only [toQuatRat]
  linarith only [h4]

/-- Multiplicativity of the reduced Hurwitz quaternion norm. -/
theorem hurwitzNorm_mul (p q : HurwitzQuat) :
    hurwitzNorm (p * q) = hurwitzNorm p * hurwitzNorm q := by
  exact_mod_cast (by
    rw [← normSq_toQuatRat, toQuatRat_mul, map_mul, normSq_toQuatRat, normSq_toQuatRat] :
    (hurwitzNorm (p * q) : ℚ) = (hurwitzNorm p : ℚ) * (hurwitzNorm q : ℚ))

/-- Quaternion conjugation `(s, x, y, z) ↦ (s, -x, -y, -z)` on `HurwitzQuat`. -/
@[expose] def hurwitzConj (q : HurwitzQuat) : HurwitzQuat :=
  ⟨q.s, -q.x, -q.y, -q.z,
    by have := q.hx
       omega,
    by have := q.hy
       omega,
    by have := q.hz
       omega⟩

private theorem toQuatRat_conj (q : HurwitzQuat) :
    toQuatRat (hurwitzConj q) = star (toQuatRat q) := by
  ext <;> simp [toQuatRat, hurwitzConj, neg_div]

/-- Conjugation preserves the reduced Hurwitz quaternion norm. -/
theorem hurwitzNorm_conj (q : HurwitzQuat) : hurwitzNorm (hurwitzConj q) = hurwitzNorm q := by
  exact_mod_cast (by
    rw [← normSq_toQuatRat, toQuatRat_conj, Quaternion.normSq_star, normSq_toQuatRat] :
    (hurwitzNorm (hurwitzConj q) : ℚ) = hurwitzNorm q)

/-- The reduced norm vanishes iff the Hurwitz quaternion is `0`. -/
theorem hurwitzNorm_eq_zero_iff (q : HurwitzQuat) : hurwitzNorm q = 0 ↔ q = 0 := by
  rw [← Nat.cast_eq_zero (R := ℚ), ← normSq_toQuatRat, Quaternion.normSq_eq_zero,
    ← toQuatRat_zero, toQuatRat_injective.eq_iff]

/-- The reduced norm of a natural-number scalar `n : HurwitzQuat` is `n²`. -/
theorem hurwitzNorm_natCast (n : ℕ) : hurwitzNorm (n : HurwitzQuat) = n ^ 2 := by
  exact_mod_cast (by
    rw [← normSq_toQuatRat, toQuatRat_natCast, Quaternion.normSq_natCast] :
    (hurwitzNorm (n : HurwitzQuat) : ℚ) = (n : ℚ) ^ 2)

private theorem hurwitz_mul_natCast_coords (q : HurwitzQuat) (n : ℕ) :
    (q * (n : HurwitzQuat)).s = (n : ℤ) * q.s ∧
    (q * (n : HurwitzQuat)).x = (n : ℤ) * q.x ∧
    (q * (n : HurwitzQuat)).y = (n : ℤ) * q.y ∧
    (q * (n : HurwitzQuat)).z = (n : ℤ) * q.z := by
  obtain ⟨hs, hx, hy, hz⟩ := two_mul_hurwitzMul q (n : HurwitzQuat)
  have hns : (n : HurwitzQuat).s = 2 * (n : ℤ) := rfl
  have hnx : (n : HurwitzQuat).x = 0 := rfl
  have hny : (n : HurwitzQuat).y = 0 := rfl
  have hnz : (n : HurwitzQuat).z = 0 := rfl
  rw [hns, hnx, hny, hnz] at hs hx hy hz
  exact ⟨by linarith only [hs], by linarith only [hx], by linarith only [hy], by linarith only [hz]⟩

/-- Left multiplication by a natural scalar scales all four doubled coordinates by `n`. -/
theorem hurwitz_natCast_mul_coords (q : HurwitzQuat) (n : ℕ) :
    ((n : HurwitzQuat) * q).s = (n : ℤ) * q.s ∧
    ((n : HurwitzQuat) * q).x = (n : ℤ) * q.x ∧
    ((n : HurwitzQuat) * q).y = (n : ℤ) * q.y ∧
    ((n : HurwitzQuat) * q).z = (n : ℤ) * q.z := by
  rw [(Nat.cast_commute n q).eq]
  exact hurwitz_mul_natCast_coords q n

/-- A nonzero natural scalar embeds as a nonzero Hurwitz quaternion. -/
theorem hurwitz_natCast_ne_zero {n : ℕ} (hn : n ≠ 0) : (n : HurwitzQuat) ≠ 0 := by
  intro h0
  have hs := congrArg HurwitzQuat.s h0
  change 2 * (n : ℤ) = 0 at hs
  omega

/-- Norm identity `q * hurwitzConj q = hurwitzNorm q`. -/
theorem hurwitz_mul_conj (q : HurwitzQuat) : q * hurwitzConj q = (hurwitzNorm q : HurwitzQuat) :=
  toQuatRat_injective <| by
    rw [toQuatRat_mul, toQuatRat_conj, Quaternion.self_mul_star, normSq_toQuatRat,
      toQuatRat_natCast, Quaternion.coe_natCast]

/-- Norm identity `hurwitzConj q * q = hurwitzNorm q`. -/
theorem hurwitz_conj_mul (q : HurwitzQuat) : hurwitzConj q * q = (hurwitzNorm q : HurwitzQuat) :=
  toQuatRat_injective <| by
    rw [toQuatRat_mul, toQuatRat_conj, Quaternion.star_mul_self, normSq_toQuatRat,
      toQuatRat_natCast, Quaternion.coe_natCast]

private theorem hurwitz_eq_zero_of_mul_zero {u v : HurwitzQuat} (h : u * v = 0) :
    u = 0 ∨ v = 0 := by
  have h' : toQuatRat u * toQuatRat v = 0 := by rw [← toQuatRat_mul, h, toQuatRat_zero]
  exact (mul_eq_zero.mp h').imp
    (fun hu => toQuatRat_injective (hu.trans toQuatRat_zero.symm))
    (fun hv => toQuatRat_injective (hv.trans toQuatRat_zero.symm))

/-- Right cancellation by any nonzero Hurwitz quaternion. -/
theorem hurwitz_mul_right_cancel {a b c : HurwitzQuat} (hc : c ≠ 0) (h : a * c = b * c) :
    a = b :=
  sub_eq_zero.mp ((hurwitz_eq_zero_of_mul_zero (by rw [sub_mul, h, sub_self])).resolve_right hc)

/-- Left cancellation by any nonzero Hurwitz quaternion. -/
theorem hurwitz_mul_left_cancel {a b c : HurwitzQuat} (ha : a ≠ 0) (h : a * b = a * c) :
    b = c :=
  sub_eq_zero.mp ((hurwitz_eq_zero_of_mul_zero (by rw [mul_sub, h, sub_self])).resolve_left ha)

/-! ### Norm-Euclidean left division and the 24 Hurwitz units -/

/-- Norm-Euclidean left-ideal (right-quotient) division in `HurwitzQuat`: for `b ≠ 0`,
`∃ q r, a = q * b + r ∧ hurwitzNorm r < hurwitzNorm b` (so every left ideal of `HurwitzQuat` is
principal). -/
theorem hurwitzQuat_left_div (a : HurwitzQuat) {b : HurwitzQuat} (hb : b ≠ 0) :
    ∃ q r : HurwitzQuat, a = q * b + r ∧ hurwitzNorm r < hurwitzNorm b := by
  -- Phase 1: Reduce `a * b̄` coordinatewise modulo `2 N` into `[-N, N)`.
  have hNb_pos : 1 ≤ hurwitzNorm b := by
    have hne : hurwitzNorm b ≠ 0 := fun h0 => hb ((hurwitzNorm_eq_zero_iff b).mp h0)
    omega
  set N : ℤ := (hurwitzNorm b : ℤ)
  have hN_pos : 0 < N := by omega
  set w : HurwitzQuat := a * hurwitzConj b
  set ms : ℤ := (w.s + N) / (2 * N)
  set mx : ℤ := (w.x + N) / (2 * N)
  set my : ℤ := (w.y + N) / (2 * N)
  set mz : ℤ := (w.z + N) / (2 * N)
  set rs : ℤ := w.s - 2 * N * ms
  set rx : ℤ := w.x - 2 * N * mx
  set ry : ℤ := w.y - 2 * N * my
  set rz : ℤ := w.z - 2 * N * mz
  have hrem_b : ∀ c : ℤ, -N ≤ c - 2 * N * ((c + N) / (2 * N)) ∧
      c - 2 * N * ((c + N) / (2 * N)) < N := fun c => by
    have h2N : 0 < 2 * N := by omega
    have hnn := Int.emod_nonneg (c + N) (ne_of_gt h2N)
    have hlt := Int.emod_lt_of_pos (c + N) h2N
    have hdiv := Int.mul_ediv_add_emod (c + N) (2 * N)
    constructor <;> linarith only [hnn, hlt, hdiv]
  have hrs := hrem_b w.s
  have hrx := hrem_b w.x
  have hry := hrem_b w.y
  have hrz := hrem_b w.z
  by_cases hall : rs = -N ∧ rx = -N ∧ ry = -N ∧ rz = -N
  · -- Phase 2a: All four remainders hit `-N`; pick the half-integer quotient for exact division.
    obtain ⟨h1, h2, h3, h4⟩ := hall
    set q : HurwitzQuat := ⟨2 * ms - 1, 2 * mx - 1, 2 * my - 1, 2 * mz - 1,
      by omega, by omega, by omega⟩
    refine ⟨q, 0, ?_, ((hurwitzNorm_eq_zero_iff 0).mpr rfl).symm ▸ hNb_pos⟩
    rw [add_zero]
    have hconj_ne : hurwitzConj b ≠ 0 := fun h0 =>
      (by omega : hurwitzNorm b ≠ 0) (hurwitzNorm_conj b ▸ h0 ▸ (hurwitzNorm_eq_zero_iff 0).mpr rfl)
    apply hurwitz_mul_right_cancel hconj_ne
    rw [mul_assoc, hurwitz_mul_conj]
    obtain ⟨qs, qx, qy, qz⟩ := hurwitz_mul_natCast_coords q (hurwitzNorm b)
    dsimp only [q, N, rs, rx, ry, rz] at qs qx qy qz h1 h2 h3 h4
    exact HurwitzQuat.ext (by linarith only [qs, h1]) (by linarith only [qx, h2])
      (by linarith only [qy, h3]) (by linarith only [qz, h4])
  · -- Phase 2b: At least one remainder strictly beats `-N`; the Lipschitz quotient has norm `< N`.
    set q : HurwitzQuat := ⟨2 * ms, 2 * mx, 2 * my, 2 * mz, by omega, by omega, by omega⟩
    set r : HurwitzQuat := a - q * b
    refine ⟨q, r, (add_sub_cancel _ _).symm, ?_⟩
    have hrw : r * hurwitzConj b = w - q * (hurwitzNorm b : HurwitzQuat) := by
      dsimp only [r, w]
      rw [sub_mul, mul_assoc, hurwitz_mul_conj]
    obtain ⟨qs, qx, qy, qz⟩ := hurwitz_mul_natCast_coords q (hurwitzNorm b)
    have hsq_le : ∀ c : ℤ, -N ≤ c → c < N → c ^ 2 ≤ N ^ 2 := fun c hlo hhi => by
      nlinarith only [hlo, hhi]
    have hsq_lt : ∀ c : ℤ, -N ≤ c → c < N → c ≠ -N → c ^ 2 < N ^ 2 := fun c hlo hhi hne => by
      have hgt : -N < c := lt_of_le_of_ne hlo (Ne.symm hne)
      nlinarith only [hgt, hhi]
    have hsum_lt : rs ^ 2 + rx ^ 2 + ry ^ 2 + rz ^ 2 < 4 * N ^ 2 := by
      have hs_le := hsq_le rs hrs.left hrs.right
      have hx_le := hsq_le rx hrx.left hrx.right
      have hy_le := hsq_le ry hry.left hry.right
      have hz_le := hsq_le rz hrz.left hrz.right
      by_cases h1 : rs = -N
      · by_cases h2 : rx = -N
        · by_cases h3 : ry = -N
          · have h4 : rz ≠ -N := fun h4 => hall ⟨h1, h2, h3, h4⟩
            linarith only [hs_le, hx_le, hy_le, hsq_lt rz hrz.left hrz.right h4]
          · linarith only [hs_le, hx_le, hsq_lt ry hry.left hry.right h3, hz_le]
        · linarith only [hs_le, hsq_lt rx hrx.left hrx.right h2, hy_le, hz_le]
      · linarith only [hsq_lt rs hrs.left hrs.right h1, hx_le, hy_le, hz_le]
    have h4mul : 4 * (hurwitzNorm r : ℤ) * N = rs ^ 2 + rx ^ 2 + ry ^ 2 + rz ^ 2 := by
      have h4 := four_mul_hurwitzNorm (r * hurwitzConj b)
      rw [hurwitzNorm_mul, hurwitzNorm_conj, hrw] at h4
      change 4 * ((hurwitzNorm r * hurwitzNorm b : ℕ) : ℤ) =
        (w.s - (q * (hurwitzNorm b : HurwitzQuat)).s) ^ 2 +
        (w.x - (q * (hurwitzNorm b : HurwitzQuat)).x) ^ 2 +
        (w.y - (q * (hurwitzNorm b : HurwitzQuat)).y) ^ 2 +
        (w.z - (q * (hurwitzNorm b : HurwitzQuat)).z) ^ 2 at h4
      rw [qs, qx, qy, qz] at h4
      dsimp only [q, N, rs, rx, ry, rz] at h4 ⊢
      push_cast at h4
      linarith only [h4]
    have hltZ : (hurwitzNorm r : ℤ) < (hurwitzNorm b : ℤ) :=
      lt_of_mul_lt_mul_right (by linarith only [h4mul, hsum_lt] :
        (hurwitzNorm r : ℤ) * (4 * N) < N * (4 * N)) (by omega)
    exact_mod_cast hltZ

/-- Computable `Finset` of all `24` Hurwitz units (`hurwitzNorm u = 1`). -/
@[expose] def hurwitzUnits : Finset HurwitzQuat :=
  { ⟨2, 0, 0, 0, rfl, rfl, rfl⟩, ⟨-2, 0, 0, 0, rfl, rfl, rfl⟩,
    ⟨0, 2, 0, 0, rfl, rfl, rfl⟩, ⟨0, -2, 0, 0, rfl, rfl, rfl⟩,
    ⟨0, 0, 2, 0, rfl, rfl, rfl⟩, ⟨0, 0, -2, 0, rfl, rfl, rfl⟩,
    ⟨0, 0, 0, 2, rfl, rfl, rfl⟩, ⟨0, 0, 0, -2, rfl, rfl, rfl⟩,
    ⟨1, 1, 1, 1, rfl, rfl, rfl⟩, ⟨1, 1, 1, -1, rfl, rfl, rfl⟩,
    ⟨1, 1, -1, 1, rfl, rfl, rfl⟩, ⟨1, 1, -1, -1, rfl, rfl, rfl⟩,
    ⟨1, -1, 1, 1, rfl, rfl, rfl⟩, ⟨1, -1, 1, -1, rfl, rfl, rfl⟩,
    ⟨1, -1, -1, 1, rfl, rfl, rfl⟩, ⟨1, -1, -1, -1, rfl, rfl, rfl⟩,
    ⟨-1, 1, 1, 1, rfl, rfl, rfl⟩, ⟨-1, 1, 1, -1, rfl, rfl, rfl⟩,
    ⟨-1, 1, -1, 1, rfl, rfl, rfl⟩, ⟨-1, 1, -1, -1, rfl, rfl, rfl⟩,
    ⟨-1, -1, 1, 1, rfl, rfl, rfl⟩, ⟨-1, -1, 1, -1, rfl, rfl, rfl⟩,
    ⟨-1, -1, -1, 1, rfl, rfl, rfl⟩, ⟨-1, -1, -1, -1, rfl, rfl, rfl⟩ }

private def hurwitzUnitCoordsBox : Finset (ℤ × ℤ × ℤ × ℤ) :=
  let B := Finset.Icc (-2 : ℤ) 2
  (B ×ˢ B ×ˢ B ×ˢ B).filter fun (s, x, y, z) =>
    s % 2 = x % 2 ∧ s % 2 = y % 2 ∧ s % 2 = z % 2 ∧ s ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 4

/-- Exact cardinality (`24`) and norm-`1` characterization of `hurwitzUnits`. -/
theorem card_hurwitzUnits_and_mem :
    hurwitzUnits.card = 24 ∧ ∀ u : HurwitzQuat, u ∈ hurwitzUnits ↔ hurwitzNorm u = 1 := by
  have hbox_sub : hurwitzUnitCoordsBox ⊆
      hurwitzUnits.image (fun q => (q.s, q.x, q.y, q.z)) := by decide
  have hall_norm : ∀ v ∈ hurwitzUnits, hurwitzNorm v = 1 := by decide
  refine ⟨by decide, fun u => ⟨hall_norm u, fun hnorm => ?_⟩⟩
  have h4 : u.s ^ 2 + u.x ^ 2 + u.y ^ 2 + u.z ^ 2 = 4 := by
    simpa only [hnorm, Nat.cast_one, mul_one] using (four_mul_hurwitzNorm u).symm
  have hmemB : ∀ t : ℤ, t ^ 2 ≤ 4 → t ∈ Finset.Icc (-2 : ℤ) 2 := fun t ht =>
    Finset.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩
  have hbox : (u.s, u.x, u.y, u.z) ∈ hurwitzUnitCoordsBox := Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr
      ⟨hmemB _ (by nlinarith [sq_nonneg u.x, sq_nonneg u.y, sq_nonneg u.z]),
       Finset.mem_product.mpr
        ⟨hmemB _ (by nlinarith [sq_nonneg u.s, sq_nonneg u.y, sq_nonneg u.z]),
         Finset.mem_product.mpr
          ⟨hmemB _ (by nlinarith [sq_nonneg u.s, sq_nonneg u.x, sq_nonneg u.z]),
           hmemB _ (by nlinarith [sq_nonneg u.s, sq_nonneg u.x, sq_nonneg u.y])⟩⟩⟩,
     u.hx, u.hy, u.hz, h4⟩
  rcases Finset.mem_image.mp (hbox_sub hbox) with ⟨v, hv, hcoords⟩
  simp only [Prod.mk.injEq] at hcoords
  exact HurwitzQuat.ext hcoords.1.symm hcoords.2.1.symm hcoords.2.2.1.symm hcoords.2.2.2.symm ▸ hv

/-- Exactly `8` of the `24` Hurwitz units are Lipschitz integers (`v.s % 2 = 0`). -/
theorem card_hurwitzUnits_even :
    (hurwitzUnits.filter fun v => v.s % 2 = 0).card = 8 := by
  decide

end Cslib.NumberTheory.QuadraticFormsAndFourSquares
