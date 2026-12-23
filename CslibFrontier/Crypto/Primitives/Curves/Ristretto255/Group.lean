/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.Curves.Ed25519
public import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The ristretto255 prime-order quotient group

This module formalizes the RFC 9496 [deValenceGriggTankersleyValsorda2023] Sections 4.1–4.2 and
4.3.3 foundations for `ristretto255`: the constant `invSqrtAMinusD`, the ratio square-root
algorithm `sqrtRatioM1Nat` (`SQRT_RATIO_M1`), the 4-torsion subgroup `fourTorsion`, the even
subgroup `evenSubgroup = [2] Ed25519Point` (`P ∈ evenSubgroup ↔ IsSquare (1 - P.y ^ 2)`), the
equivalence relation `RistrettoRel`, and the prime-order quotient group
`RistrettoPoint := evenSubgroup ⧸ fourTorsionInEven` of exact cardinality `ell25519`.

## Main definitions

* `Cslib.Crypto.Ristretto255.invSqrtAMinusD`, `Cslib.Crypto.Ristretto255.sqrtRatioM1Nat`:
  RFC 9496 Sections 4.1–4.2 constant and ratio square-root algorithm.
* `Cslib.Crypto.Ristretto255.fourTorsion`, `Cslib.Crypto.Ristretto255.evenSubgroup`,
  `Cslib.Crypto.Ristretto255.RistrettoRel`, `Cslib.Crypto.Ristretto255.RistrettoPoint`,
  `Cslib.Crypto.Ristretto255.generator`, `Cslib.Crypto.Ristretto255.ed25519SubgroupEquivRistretto`:
  4-torsion subgroup, even subgroup, equivalence relation, prime-order quotient group, canonical
  generator, and explicit isomorphism from `Ed25519.Ed25519Subgroup`.

## Main results

* `Cslib.Crypto.Ristretto255.sqrtRatioM1Nat_spec_nonzero`: full specification of `SQRT_RATIO_M1`.
* `Cslib.Crypto.Ristretto255.ristrettoRel_iff_sub_mem_fourTorsion`: equivalence of `RistrettoRel`
  with cosets of `fourTorsion`.
* `Cslib.Crypto.Ristretto255.mem_evenSubgroup_iff_isSquare`: algebraic characterization of
  `evenSubgroup`.
* `Cslib.Crypto.Ristretto255.natCard_ristrettoPoint`,
  `Cslib.Crypto.Ristretto255.uCoord_toWeierstrass_eq_zero_iff`: exact prime cardinality `ell25519`
  and coincidence of zero Montgomery `u`-coordinate with the identity on `Ed25519Subgroup`.

## References

* [H. de Valence, J. Grigg, M. Hamburg, I. Lovecruft, G. Tankersley and F. Valsorda,
  *The ristretto255 and decaf448 Groups*, RFC 9496,
  December 2023][deValenceGriggTankersleyValsorda2023], Sections 4.1–4.3.
-/

public section

namespace Cslib.Crypto.Ristretto255

open Cslib.Crypto Cslib.Crypto.Curve25519 Cslib.Crypto.Ed25519 WeierstrassCurve

/-! ### RFC 9496 Section 4.1 constants and sign helpers -/

/-- RFC 9496 Section 4.1 constant `INVSQRT_A_MINUS_D = sqrt(1 / (-1 - d25519)) mod p25519`. -/
@[expose] def invSqrtAMinusDNat : ℕ :=
  54469307008909316920995813868745141605393597292927456921205312896311721017578

/-- `INVSQRT_A_MINUS_D` in `Fp25519`. -/
@[expose] def invSqrtAMinusD : Fp25519 := (invSqrtAMinusDNat : Fp25519)

/-- `invSqrtAMinusDNat < p25519`. -/
theorem invSqrtAMinusDNat_lt : invSqrtAMinusDNat < p25519 := by decide

/-- `invSqrtAMinusD ^ 2 * (-1 - d25519) = 1` in `Fp25519`. -/
theorem invSqrtAMinusD_sq : invSqrtAMinusD ^ 2 * (-1 - d25519) = 1 := by
  have hcast : ((invSqrtAMinusDNat ^ 2 * (1 + d25519Nat) + 1 : ℕ) : Fp25519) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero (by decide +kernel))
  push_cast at hcast
  rw [invSqrtAMinusD, d25519]
  linear_combination -hcast

/-- `invSqrtAMinusD ≠ 0`. -/
theorem invSqrtAMinusD_ne_zero : invSqrtAMinusD ≠ 0 := fun h => by
  have h1 := invSqrtAMinusD_sq
  rw [h, zero_pow two_ne_zero, zero_mul] at h1
  exact zero_ne_one h1

/-- `-1 - d25519 ≠ 0` in `Fp25519`. -/
theorem neg_one_sub_d25519_ne_zero : (-1 : Fp25519) - d25519 ≠ 0 := fun h => by
  have h1 := invSqrtAMinusD_sq
  rw [h, mul_zero] at h1
  exact zero_ne_one h1

/-- RFC 9496 Section 2.1 sign predicate `IS_NEGATIVE`: `true` iff the canonical representative in
`[0, p25519)` is odd. -/
@[expose] def isNeg (a : Fp25519) : Bool := a.val % 2 == 1

/-- `0` is non-negative (`isNeg 0 = false`). -/
@[simp, scoped grind =] theorem isNeg_zero : isNeg 0 = false := by simp [isNeg]

/-- For a canonical representative `n < p25519`, `isNeg (n : Fp25519)` is `n % 2 == 1`. -/
@[simp, scoped grind =] theorem isNeg_natCast_of_lt {n : ℕ} (hn : n < p25519) :
    isNeg (n : Fp25519) = (n % 2 == 1) := by
  simp only [isNeg, ZMod.val_natCast, Nat.mod_eq_of_lt hn]

/-- Negation flips `isNeg` for every nonzero field element. -/
theorem isNeg_neg {a : Fp25519} (ha : a ≠ 0) : isNeg (-a) = !isNeg a := by
  simp only [isNeg, neg_val_parity_fp25519 ha]
  have hmod2 : a.val % 2 < 2 := Nat.mod_lt _ (by decide)
  interval_cases a.val % 2 <;> decide

/-- Two non-negative field elements with equal squares are equal. -/
theorem eq_of_sq_eq_of_isNeg_false {a b : Fp25519} (hsq : a ^ 2 = b ^ 2)
    (ha : isNeg a = false) (hb : isNeg b = false) : a = b := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
  · rfl
  · by_cases hb0 : b = 0
    · simp [hb0]
    · rw [isNeg_neg hb0, hb] at ha
      exact absurd ha (by decide)

/-- Non-negative field representative `CT_ABS(a)` modulo `p25519`. -/
@[expose] def fpAbsNat (a : ℕ) : ℕ :=
  let r := a % p25519
  if r % 2 = 1 then fpSub 0 r else r

/-- `fpAbsNat a < p25519`. -/
theorem fpAbsNat_lt (a : ℕ) : fpAbsNat a < p25519 := by
  dsimp only [fpAbsNat]
  split_ifs
  · exact fpSub_lt 0 _
  · exact Nat.mod_lt a p25519_prime.pos

/-- `fpAbsNat a` is always even (`% 2 = 0`). -/
@[simp, scoped grind =] theorem fpAbsNat_mod_two (a : ℕ) : fpAbsNat a % 2 = 0 := by
  dsimp only [fpAbsNat]
  split_ifs with h
  · have hlt : a % p25519 < p25519 := Nat.mod_lt a p25519_prime.pos
    rw [fpSub_zero_val hlt (by omega)]
    have hodd : p25519 % 2 = 1 := p25519_odd
    omega
  · omega

/-- Casting `fpAbsNat a` to `Fp25519` gives a non-negative element (`isNeg = false`). -/
@[simp, scoped grind =] theorem isNeg_natCast_fpAbsNat (a : ℕ) :
    isNeg (fpAbsNat a : Fp25519) = false := by
  simp only [isNeg_natCast_of_lt (fpAbsNat_lt a), fpAbsNat_mod_two]
  decide

/-- `(fpAbsNat a : Fp25519) ^ 2 = (a : Fp25519) ^ 2`. -/
@[simp, scoped grind =] theorem natCast_fpAbsNat_sq (a : ℕ) :
    (fpAbsNat a : Fp25519) ^ 2 = (a : Fp25519) ^ 2 := by
  dsimp only [fpAbsNat]
  split_ifs <;> simp [ZMod.natCast_mod]

/-! ### RFC 9496 Section 4.2 `SQRT_RATIO_M1` -/

/-- RFC 9496 Section 4.2 `SQRT_RATIO_M1(u, v)` on natural representatives modulo `p25519`. -/
@[expose] def sqrtRatioM1Nat (u v : ℕ) : Bool × ℕ :=
  let uMod := u % p25519
  let vMod := v % p25519
  let v3 := fpMul (fpSq vMod) vMod
  let v7 := fpMul (fpMul v3 v3) vMod
  let r := fpMul (fpMul uMod v3) (fpPow (fpMul uMod v7) decodeExp)
  let check := fpMul vMod (fpSq r)
  let correctSign := check == uMod
  let flippedSign := check == fpSub 0 uMod
  let flippedSignI := check == fpMul (fpSub 0 uMod) sqrtMinusOneNat
  let rPrime := fpMul sqrtMinusOneNat r
  let rSel := if flippedSign || flippedSignI then rPrime else r
  let rAbs := fpAbsNat rSel
  let wasSq := correctSign || flippedSign
  (wasSq, rAbs)

/-- The returned root of `sqrtRatioM1Nat` is strictly below `p25519`. -/
theorem sqrtRatioM1Nat_snd_lt (u v : ℕ) : (sqrtRatioM1Nat u v).2 < p25519 := fpAbsNat_lt _

/-- The returned root of `sqrtRatioM1Nat` is even (non-negative). -/
@[simp, scoped grind =] theorem sqrtRatioM1Nat_snd_mod_two (u v : ℕ) :
    (sqrtRatioM1Nat u v).2 % 2 = 0 := fpAbsNat_mod_two _

/-- `sqrtRatioM1Nat` on `u ≡ 0 (mod p25519)` returns `(true, 0)`. -/
theorem sqrtRatioM1Nat_zero_left {u : ℕ} (v : ℕ) (hu : (u : Fp25519) = 0) :
    sqrtRatioM1Nat u v = (true, 0) := by
  have hu0 : u % p25519 = 0 := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff u p25519).mp hu)
  simp [sqrtRatioM1Nat, hu0, fpMul, fpSq, fpSub, fpAbsNat]

/-- `sqrtRatioM1Nat` on `u ≢ 0` and `v ≡ 0 (mod p25519)` returns `(false, 0)`. -/
theorem sqrtRatioM1Nat_zero_right {u v : ℕ} (hu : (u : Fp25519) ≠ 0) (hv : (v : Fp25519) = 0) :
    sqrtRatioM1Nat u v = (false, 0) := by
  have hv0 : v % p25519 = 0 := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff v p25519).mp hv)
  have hu_ne : u % p25519 ≠ 0 := fun h =>
    hu ((ZMod.natCast_eq_zero_iff u p25519).mpr (Nat.dvd_of_mod_eq_zero h))
  have hnu_ne : fpSub 0 (u % p25519) ≠ 0 := fun h => hu (by
    have hcast : ((fpSub 0 (u % p25519) : ℕ) : Fp25519) = 0 := by rw [h, Nat.cast_zero]
    simpa only [natCast_fpSub, Nat.cast_zero, zero_sub, ZMod.natCast_mod, neg_eq_zero] using hcast)
  simp [sqrtRatioM1Nat, hv0, fpMul, fpSq, fpAbsNat, hu_ne.symm, hnu_ne.symm]

/-- Complete specification of `sqrtRatioM1Nat` for nonzero `u` and `v` in `Fp25519`:
`was_square = true ↔ IsSquare (u / v)`, when `was_square = true` then `v * r² = u`, and when
`was_square = false` then `v * r² = sqrtMinusOne * u`. -/
theorem sqrtRatioM1Nat_spec_nonzero {u v : ℕ} (hu : (u : Fp25519) ≠ 0) (hv : (v : Fp25519) ≠ 0) :
    ((sqrtRatioM1Nat u v).1 = true ↔ IsSquare ((u : Fp25519) / (v : Fp25519))) ∧
    ((sqrtRatioM1Nat u v).1 = true →
      (v : Fp25519) * ((sqrtRatioM1Nat u v).2 : Fp25519) ^ 2 = (u : Fp25519)) ∧
    ((sqrtRatioM1Nat u v).1 = false →
      (v : Fp25519) * ((sqrtRatioM1Nat u v).2 : Fp25519) ^ 2 =
        sqrtMinusOne * (u : Fp25519)) := by
  set uMod := u % p25519
  set vMod := v % p25519
  set v3 := fpMul (fpSq vMod) vMod
  set v7 := fpMul (fpMul v3 v3) vMod
  set r := fpMul (fpMul uMod v3) (fpPow (fpMul uMod v7) decodeExp)
  set check := fpMul vMod (fpSq r)
  set U : Fp25519 := (u : Fp25519)
  set V : Fp25519 := (v : Fp25519)
  set e4 := (p25519 - 1) / 4
  set c : Fp25519 := (U * V ^ 7) ^ e4
  have hu_eq : (uMod : Fp25519) = U := ZMod.natCast_mod u p25519
  have hv_eq : (vMod : Fp25519) = V := ZMod.natCast_mod v p25519
  have hv3_eq : (v3 : Fp25519) = V ^ 3 := by
    simp only [v3, natCast_fpMul, natCast_fpSq, hv_eq]; ring
  have hv7_eq : (v7 : Fp25519) = V ^ 7 := by
    simp only [v7, natCast_fpMul, hv3_eq, hv_eq]; ring
  have hcheck_cast : (check : Fp25519) = U * c := by
    simpa only [check, r, natCast_fpMul, natCast_fpSq, natCast_fpPow, hu_eq, hv_eq, hv3_eq,
      hv7_eq] using sqrtRatioCand_mul_sq U V
  have hvr2 : V * (r : Fp25519) ^ 2 = U * c := by
    simpa only [check, natCast_fpMul, natCast_fpSq, hv_eq] using hcheck_cast
  have hc2 : c ^ 2 = 1 ∨ c ^ 2 = -1 := sq_eq_one_iff.mp (by
    dsimp only [c]
    rw [← pow_mul, ← pow_mul, show e4 * (2 * 2) = p25519 - 1 by decide]
    exact ZMod.pow_card_sub_one_eq_one (mul_ne_zero hu (pow_ne_zero 7 hv)))
  have hcheck_eq_iff : ∀ (w : ℕ), w < p25519 →
      ((check == w) = true ↔ (check : Fp25519) = (w : Fp25519)) := fun w hw => by
    rw [beq_iff_eq, natCast_fp25519_eq_iff, Nat.mod_eq_of_lt (fpMul_lt _ _), Nat.mod_eq_of_lt hw]
  have h1 : (check == uMod) = true ↔ c = 1 := by
    rw [hcheck_eq_iff uMod (Nat.mod_lt _ p25519_prime.pos), hcheck_cast, hu_eq, mul_eq_left₀ hu]
  have h2 : (check == fpSub 0 uMod) = true ↔ c = -1 := by
    rw [hcheck_eq_iff (fpSub 0 uMod) (fpSub_lt _ _), hcheck_cast, natCast_fpSub, Nat.cast_zero,
      zero_sub, hu_eq, show -U = U * -1 by ring, mul_right_inj' hu]
  have h3 : (check == fpMul (fpSub 0 uMod) sqrtMinusOneNat) = true ↔ c = -sqrtMinusOne := by
    rw [hcheck_eq_iff _ (fpMul_lt _ _), hcheck_cast, natCast_fpMul, natCast_fpSub, Nat.cast_zero,
      zero_sub, hu_eq]
    change U * c = -U * sqrtMinusOne ↔ c = -sqrtMinusOne
    rw [show -U * sqrtMinusOne = U * (-sqrtMinusOne) by ring, mul_right_inj' hu]
  have hwasSq : (sqrtRatioM1Nat u v).1 = true ↔ c ^ 2 = 1 := by
    change ((check == uMod) || (check == fpSub 0 uMod)) = true ↔ c ^ 2 = 1
    simp only [Bool.or_eq_true, h1, h2, sq_eq_one_iff]
  set rot := (check == fpSub 0 uMod) || (check == fpMul (fpSub 0 uMod) sqrtMinusOneNat)
  have hrot : rot = true ↔ c = -1 ∨ c = -sqrtMinusOne := by
    simp only [rot, Bool.or_eq_true, h2, h3]
  have hvr_rot : ∀ (b : Bool), rot = b →
      V * ((sqrtRatioM1Nat u v).2 : Fp25519) ^ 2 = if b then -(U * c) else U * c := by
    intro b hb
    change V * (fpAbsNat (if rot then fpMul sqrtMinusOneNat r else r) : Fp25519) ^ 2 = _
    rw [hb]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, natCast_fpAbsNat_sq, hvr2]
    · simp only [↓reduceIte, natCast_fpAbsNat_sq, natCast_fpMul, mul_pow]
      change V * (sqrtMinusOne ^ 2 * (r : Fp25519) ^ 2) = -(U * c)
      rw [sqrtMinusOne_sq]
      linear_combination -hvr2
  have h_one_ne_neg_one : (1 : Fp25519) ≠ -1 := fun h =>
    two_ne_zero_fp25519 (by linear_combination h)
  have h_i_ne_ni : sqrtMinusOne ≠ -sqrtMinusOne := fun h =>
    mul_ne_zero two_ne_zero_fp25519 sqrtMinusOne_ne_zero (by linear_combination h)
  have htrue : (sqrtRatioM1Nat u v).1 = true →
      V * ((sqrtRatioM1Nat u v).2 : Fp25519) ^ 2 = U := fun hw => by
    rcases sq_eq_one_iff.mp (hwasSq.mp hw) with hc | hc
    · have hrf : rot = false := Bool.eq_false_iff.mpr fun h => (hrot.mp h).elim
        (fun h' => h_one_ne_neg_one (hc.symm.trans h'))
        (fun h' => h_one_ne_neg_one (by
          simpa only [hc, one_pow, neg_sq, sqrtMinusOne_sq] using
            (congrArg (· ^ 2) h' : c ^ 2 = (-sqrtMinusOne) ^ 2)))
      simpa only [hc, Bool.false_eq_true, ↓reduceIte, mul_one] using hvr_rot false hrf
    · simpa only [hc, ↓reduceIte, mul_neg_one, neg_neg] using hvr_rot true (hrot.mpr (Or.inl hc))
  have hfalse : (sqrtRatioM1Nat u v).1 = false →
      V * ((sqrtRatioM1Nat u v).2 : Fp25519) ^ 2 = sqrtMinusOne * U := fun hw => by
    have hc2_m1 : c ^ 2 = -1 :=
      hc2.resolve_left fun h => Bool.noConfusion (hw.symm.trans (hwasSq.mpr h))
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hc2_m1.trans sqrtMinusOne_sq.symm) with hc | hc
    · have hrf : rot = false := Bool.eq_false_iff.mpr fun h => (hrot.mp h).elim
        (fun h' => h_one_ne_neg_one (by
          simpa only [hc2_m1, neg_sq, one_pow] using
            (congrArg (· ^ 2) h'.symm : (-1 : Fp25519) ^ 2 = c ^ 2)))
        (fun h' => h_i_ne_ni (hc.symm.trans h'))
      simpa only [hc, Bool.false_eq_true, ↓reduceIte, mul_comm] using hvr_rot false hrf
    · simpa only [hc, ↓reduceIte, mul_neg, neg_neg, mul_comm] using
        hvr_rot true (hrot.mpr (Or.inr hc))
  refine ⟨⟨fun hw => ⟨((sqrtRatioM1Nat u v).2 : Fp25519), ?_⟩, fun ⟨w, hw⟩ => ?_⟩, htrue, hfalse⟩
  · rw [div_eq_iff hv]
    linear_combination -(htrue hw)
  · by_contra hne
    have hc2_m1 : c ^ 2 = -1 := hc2.resolve_left fun h => hne (hwasSq.mpr h)
    have heuler : (U * V ^ 7) ^ ((p25519 - 1) / 2) = -1 := by
      dsimp only [c] at hc2_m1
      rwa [← pow_mul, show e4 * 2 = (p25519 - 1) / 2 by decide] at hc2_m1
    refine not_isSquare_of_euler_neg_one heuler ⟨w * V ^ 4, ?_⟩
    rw [(div_eq_iff hv).mp hw]
    ring

/-- Whenever `(sqrtRatioM1Nat u v).1 = true`, the returned root `r` satisfies `v * r² = u`. -/
theorem sqrtRatioM1Nat_mul_sq_of_true {u v : ℕ} (h : (sqrtRatioM1Nat u v).1 = true) :
    (v : Fp25519) * ((sqrtRatioM1Nat u v).2 : Fp25519) ^ 2 = (u : Fp25519) := by
  by_cases hu : (u : Fp25519) = 0
  · rw [sqrtRatioM1Nat_zero_left v hu, hu]
    simp
  · by_cases hv : (v : Fp25519) = 0
    · rw [sqrtRatioM1Nat_zero_right hu hv] at h
      exact absurd h (by decide)
    · exact (sqrtRatioM1Nat_spec_nonzero hu hv).2.1 h

/-! ### 4-torsion subgroup, even subgroup `[2] E`, and quotient `RistrettoPoint` -/

/-- The 4-torsion generator `T₄ = (sqrt(-1), 0)` on `edwards25519`. -/
@[expose] def fourTorsionPoint : Ed25519Point := ⟨sqrtMinusOne, 0, by simp [Equation]⟩

/-- Adding `fourTorsionPoint` rotates `(x, y) ↦ (sqrtMinusOne * y, sqrtMinusOne * x)`. -/
theorem add_fourTorsionPoint (P : Ed25519Point) :
    P + fourTorsionPoint =
      ⟨sqrtMinusOne * P.y, sqrtMinusOne * P.x, by
        have heq : -P.x ^ 2 + P.y ^ 2 = 1 + d25519 * P.x ^ 2 * P.y ^ 2 := P.eq
        simp only [Equation, mul_pow, sqrtMinusOne_sq]
        linear_combination heq⟩ := by
  ext
  · simp [fourTorsionPoint]
  · simp [fourTorsionPoint]
    ring

/-- Adding `order2Point` negates both coordinates: `(x, y) ↦ (-x, -y)`. -/
theorem add_order2Point (P : Ed25519Point) :
    P + order2Point = ⟨-P.x, -P.y, by simpa [Equation] using P.eq⟩ := by
  ext <;> simp [order2Point]

/-- `fourTorsionPoint + fourTorsionPoint = order2Point`. -/
theorem fourTorsionPoint_add_self : fourTorsionPoint + fourTorsionPoint = order2Point := by
  ext
  · simp [fourTorsionPoint, order2Point]
  · simp [fourTorsionPoint, order2Point, ← sq]

/-- `4 • fourTorsionPoint = 0`. -/
theorem four_smul_fourTorsionPoint : 4 • fourTorsionPoint = 0 := by
  simp only [show (4 : ℕ) = 2 * 2 by rfl, mul_nsmul, two_nsmul, fourTorsionPoint_add_self]
  ext <;> simp [order2Point]

/-- The additive order of `fourTorsionPoint` is `4`. -/
theorem addOrderOf_fourTorsionPoint : addOrderOf fourTorsionPoint = 4 := by
  have hdvd : addOrderOf fourTorsionPoint ∣ 4 :=
    addOrderOf_dvd_of_nsmul_eq_zero four_smul_fourTorsionPoint
  have hpos : 0 < addOrderOf fourTorsionPoint :=
    addOrderOf_pos_iff.mpr (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨4, by decide, four_smul_fourTorsionPoint⟩)
  have hle : addOrderOf fourTorsionPoint ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  interval_cases h : addOrderOf fourTorsionPoint
  · have h0 : fourTorsionPoint = 0 := by
      have h1 := addOrderOf_nsmul_eq_zero fourTorsionPoint
      rw [h, one_nsmul] at h1
      exact h1
    exact absurd (congrArg Ed25519Point.x h0) sqrtMinusOne_ne_zero
  · have h2 : 2 • fourTorsionPoint = 0 := by
      have h1 := addOrderOf_nsmul_eq_zero fourTorsionPoint
      rwa [h] at h1
    rw [two_nsmul, fourTorsionPoint_add_self] at h2
    have hy := congrArg Ed25519Point.y h2
    simp only [order2Point, zero_y] at hy
    exact absurd (by linear_combination hy.symm : (2 : Fp25519) = 0) two_ne_zero_fp25519
  · exact absurd hdvd (by decide)
  · rfl

/-- The 4-torsion subgroup `E[4] = ⟨(sqrtMinusOne, 0)⟩` of `Ed25519Point`. -/
@[expose] def fourTorsion : AddSubgroup Ed25519Point := AddSubgroup.zmultiples fourTorsionPoint

/-- `fourTorsion` has cardinality `4`. -/
theorem natCard_fourTorsion : Nat.card fourTorsion = 4 := by
  rw [fourTorsion, Nat.card_zmultiples, addOrderOf_fourTorsionPoint]

private lemma fourTorsion_cases_of_xy {T : Ed25519Point} (hxy : T.x = 0 ∨ T.y = 0) :
    T = 0 ∨ T = order2Point ∨ T = fourTorsionPoint ∨ T = -fourTorsionPoint := by
  have hEq : -T.x ^ 2 + T.y ^ 2 = 1 + d25519 * T.x ^ 2 * T.y ^ 2 := T.eq
  rcases hxy with hx | hy
  · rw [hx, zero_pow two_ne_zero, neg_zero, zero_add, mul_zero, zero_mul, add_zero] at hEq
    rcases mul_eq_zero.mp (by linear_combination hEq : (T.y - 1) * (T.y + 1) = 0) with h | h
    · exact Or.inl (Ed25519Point.ext hx (by simp only [zero_y]; linear_combination h))
    · exact Or.inr (Or.inl (Ed25519Point.ext hx (by simp only [order2Point]; linear_combination h)))
  · rw [hy, zero_pow two_ne_zero, add_zero, mul_zero, add_zero] at hEq
    have hfac : (T.x - sqrtMinusOne) * (T.x + sqrtMinusOne) = 0 := by
      linear_combination -hEq - sqrtMinusOne_sq
    rcases mul_eq_zero.mp hfac with h | h
    · exact Or.inr (Or.inr (Or.inl
        (Ed25519Point.ext (by simp only [fourTorsionPoint]; linear_combination h) hy)))
    · exact Or.inr (Or.inr (Or.inr
        (Ed25519Point.ext (by simp only [neg_x, fourTorsionPoint]; linear_combination h) hy)))

/-- Exact coordinate characterization of `fourTorsion`: `T ∈ E[4] ↔ T.x = 0 ∨ T.y = 0`. -/
theorem mem_fourTorsion_iff (T : Ed25519Point) : T ∈ fourTorsion ↔ T.x = 0 ∨ T.y = 0 := by
  constructor
  · intro hT
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hT
    have hmod : k • fourTorsionPoint = ((k % 4).toNat) • fourTorsionPoint := by
      have h4z : (4 : ℤ) • fourTorsionPoint = 0 := by exact_mod_cast four_smul_fourTorsionPoint
      calc k • fourTorsionPoint
          = (4 * (k / 4) + k % 4) • fourTorsionPoint := by rw [Int.mul_ediv_add_emod k 4]
        _ = (k / 4) • ((4 : ℤ) • fourTorsionPoint) + (k % 4) • fourTorsionPoint := by
              rw [add_zsmul, mul_comm, mul_zsmul]
        _ = (k % 4) • fourTorsionPoint := by rw [h4z, zsmul_zero, zero_add]
        _ = ((k % 4).toNat) • fourTorsionPoint := by
              rw [← natCast_zsmul, Int.toNat_of_nonneg (Int.emod_nonneg k (by decide))]
    rw [hmod]
    have hlt : (k % 4).toNat < 4 := by
      have := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 4)
      have := Int.emod_nonneg k (by decide : (4 : ℤ) ≠ 0)
      omega
    interval_cases (k % 4).toNat
    · left
      simp
    · right
      simp [fourTorsionPoint]
    · left
      rw [two_nsmul, fourTorsionPoint_add_self]
      rfl
    · right
      rw [show (3 : ℕ) = 2 + 1 by rfl, add_nsmul, two_nsmul, fourTorsionPoint_add_self, one_nsmul,
        add_comm, add_order2Point]
      simp [fourTorsionPoint]
  · intro hxy
    rcases fourTorsion_cases_of_xy hxy with rfl | rfl | rfl | rfl
    · exact zero_mem _
    · rw [← fourTorsionPoint_add_self, ← two_nsmul]
      exact nsmul_mem (AddSubgroup.mem_zmultiples fourTorsionPoint) 2
    · exact AddSubgroup.mem_zmultiples fourTorsionPoint
    · exact neg_mem (AddSubgroup.mem_zmultiples fourTorsionPoint)

/-- Explicit enumeration of the 4 elements of `fourTorsion`. -/
theorem mem_fourTorsion_cases {T : Ed25519Point} (hT : T ∈ fourTorsion) :
    T = 0 ∨ T = order2Point ∨ T = fourTorsionPoint ∨ T = -fourTorsionPoint :=
  fourTorsion_cases_of_xy ((mem_fourTorsion_iff T).mp hT)

/-- RFC 9496 Section 4.3.3 equivalence relation on `Ed25519Point`:
`P.x * Q.y = P.y * Q.x ∨ P.y * Q.y = P.x * Q.x`. -/
@[expose] def RistrettoRel (P Q : Ed25519Point) : Prop :=
  P.x * Q.y = P.y * Q.x ∨ P.y * Q.y = P.x * Q.x

instance (P Q : Ed25519Point) : Decidable (RistrettoRel P Q) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- RFC 9496 Section 4.3.3 equivalence matches coset equivalence modulo `fourTorsion`:
`RistrettoRel P Q ↔ Q - P ∈ fourTorsion`. -/
theorem ristrettoRel_iff_sub_mem_fourTorsion (P Q : Ed25519Point) :
    RistrettoRel P Q ↔ Q - P ∈ fourTorsion := by
  rw [mem_fourTorsion_iff, sub_eq_add_neg, add_x, add_y, neg_x, neg_y]
  have hden := denom_ne_zero Q (-P)
  simp only [neg_x, neg_y] at hden
  rw [div_eq_zero_iff, div_eq_zero_iff]
  simp only [hden.1, hden.2, or_false, RistrettoRel]
  constructor
  · rintro (h | h)
    · left
      linear_combination -h
    · right
      linear_combination h
  · rintro (h | h)
    · left
      linear_combination -h
    · right
      linear_combination h

/-- `RistrettoRel` is symmetric. -/
theorem ristrettoRel_symm {P Q : Ed25519Point} (h : RistrettoRel P Q) : RistrettoRel Q P := by
  rw [ristrettoRel_iff_sub_mem_fourTorsion] at h ⊢
  simpa only [neg_sub] using neg_mem h

/-- Non-membership in `fourTorsion` is preserved by `RistrettoRel`. -/
theorem not_mem_fourTorsion_of_ristrettoRel {P Q : Ed25519Point}
    (hP : P ∉ fourTorsion) (hrel : RistrettoRel P Q) : Q ∉ fourTorsion := fun hQ =>
  hP (by simpa using sub_mem hQ ((ristrettoRel_iff_sub_mem_fourTorsion P Q).mp hrel))

/-- Algebraic identity `(1 - P.y²) * (1 + P.x²) = (-1 - d25519) * P.x² * P.y²` on `edwards25519`. -/
theorem one_sub_y_sq_mul_one_add_x_sq (P : Ed25519Point) :
    (1 - P.y ^ 2) * (1 + P.x ^ 2) = (-1 - d25519) * P.x ^ 2 * P.y ^ 2 := by
  have heq : -P.x ^ 2 + P.y ^ 2 = 1 + d25519 * P.x ^ 2 * P.y ^ 2 := P.eq
  linear_combination -heq

/-- The doubling endomorphism `P ↦ P + P` on `Ed25519Point`. -/
@[expose] def doublingHom : Ed25519Point →+ Ed25519Point where
  toFun P := P + P
  map_zero' := add_zero 0
  map_add' P Q := by abel

/-- The even subgroup `[2] Ed25519Point` (image of `doublingHom`). -/
@[expose] def evenSubgroup : AddSubgroup Ed25519Point := doublingHom.range

/-- Exact characterization of the kernel of doubling: `{0, order2Point}`. -/
theorem mem_doublingHom_ker_iff (P : Ed25519Point) :
    P ∈ doublingHom.ker ↔ P = 0 ∨ P = order2Point := by
  simp only [AddMonoidHom.mem_ker, doublingHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  constructor
  · intro h
    have hneg : P = -P := eq_neg_of_add_eq_zero_left h
    have hx0 : P.x = 0 := by
      have hx := congrArg Ed25519Point.x hneg
      simp only [neg_x] at hx
      exact (mul_eq_zero.mp (by linear_combination hx : (2 : Fp25519) * P.x = 0)).resolve_left
        two_ne_zero_fp25519
    have heq := P.eq
    simp only [Equation, hx0, zero_pow two_ne_zero, neg_zero, zero_add, mul_zero, zero_mul,
      add_zero] at heq
    have hfac : (P.y - 1) * (P.y + 1) = 0 := by linear_combination heq
    rcases mul_eq_zero.mp hfac with hy | hy
    · exact Or.inl (Ed25519Point.ext hx0 (by simp only [zero_y]; linear_combination hy))
    · exact Or.inr (Ed25519Point.ext hx0 (by simp only [order2Point]; linear_combination hy))
  · rintro (rfl | rfl)
    · exact add_zero 0
    · ext <;> simp [order2Point]

/-- `doublingHom.ker` has cardinality `2`. -/
theorem natCard_doublingHom_ker : Nat.card doublingHom.ker = 2 := by
  have hne : (0 : Ed25519Point) ≠ order2Point := fun h => by
    have hy := congrArg Ed25519Point.y h
    simp only [zero_y, order2Point] at hy
    exact two_ne_zero_fp25519 (by linear_combination hy)
  let e : Bool ≃ doublingHom.ker :=
    { toFun := fun b => if b then ⟨order2Point, (mem_doublingHom_ker_iff _).mpr (Or.inr rfl)⟩
        else ⟨0, zero_mem _⟩
      invFun := fun P => decide (P.val = order2Point)
      left_inv := fun b => by cases b <;> simp [hne]
      right_inv := fun ⟨P, hP⟩ => by
        rcases (mem_doublingHom_ker_iff P).mp hP with rfl | rfl <;> simp [hne] }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- The even subgroup `[2] Ed25519Point` has cardinality `4 * ell25519`. -/
theorem natCard_evenSubgroup : Nat.card evenSubgroup = 4 * ell25519 := by
  have h := AddSubgroup.card_ker_mul_card_range doublingHom
  rw [natCard_doublingHom_ker, natCard_ed25519Point] at h
  change Nat.card doublingHom.range = 4 * ell25519
  omega

/-- The even subgroup `[2] Ed25519Point` has index `2` in `Ed25519Point`. -/
theorem evenSubgroup_index : evenSubgroup.index = 2 := by
  have h := evenSubgroup.card_mul_index
  rw [natCard_evenSubgroup, natCard_ed25519Point] at h
  have hpos : 0 < 4 * ell25519 := Nat.mul_pos (by decide) ell25519_prime.pos
  nlinarith

/-- The `x`-coordinate of an explicit 8-torsion point `T₈` with `2 • T₈ = fourTorsionPoint`. -/
private def eightTorsionXNat : ℕ :=
  43496726750457979451437558183816721346016168361625936758514574428539776020131

/-- The `y`-coordinate of `T₈`. -/
private def eightTorsionYNat : ℕ :=
  55188659117513257062467267217118295137698188065244968500265048394206261417927

private def eightTorsionPoint : Ed25519Point :=
  ⟨(eightTorsionXNat : Fp25519), (eightTorsionYNat : Fp25519), by
    simp only [Equation, d25519]
    have hcast : ((eightTorsionYNat ^ 2 : ℕ) : Fp25519) =
        ((eightTorsionXNat ^ 2 + 1 +
          d25519Nat * eightTorsionXNat ^ 2 * eightTorsionYNat ^ 2 : ℕ) : Fp25519) :=
      (natCast_fp25519_eq_iff _ _).mpr (by decide +kernel)
    push_cast at hcast
    linear_combination hcast⟩

private theorem eightTorsionPoint_add_self :
    eightTorsionPoint + eightTorsionPoint = fourTorsionPoint := by
  have hden := denom_ne_zero eightTorsionPoint eightTorsionPoint
  simp only [eightTorsionPoint, d25519] at hden
  ext
  · simp only [add_x, fourTorsionPoint, eightTorsionPoint, d25519, sqrtMinusOne]
    rw [div_eq_iff hden.1]
    have hcast : ((2 * eightTorsionXNat * eightTorsionYNat : ℕ) : Fp25519) =
        ((sqrtMinusOneNat *
          (1 + d25519Nat * eightTorsionXNat ^ 2 * eightTorsionYNat ^ 2) : ℕ) : Fp25519) :=
      (natCast_fp25519_eq_iff _ _).mpr (by decide +kernel)
    push_cast at hcast
    linear_combination hcast
  · simp only [add_y, fourTorsionPoint, eightTorsionPoint, d25519]
    rw [div_eq_iff hden.2, zero_mul]
    have hcast : ((eightTorsionYNat ^ 2 + eightTorsionXNat ^ 2 : ℕ) : Fp25519) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero (by decide +kernel))
    push_cast at hcast
    linear_combination hcast

private theorem not_isSquare_one_sub_eightTorsionPoint_y_sq :
    ¬ IsSquare (1 - eightTorsionPoint.y ^ 2) := by
  have hcast : ((fpSub 1 (fpSq eightTorsionYNat) : ℕ) : Fp25519) =
      1 - eightTorsionPoint.y ^ 2 := by
    simp only [eightTorsionPoint, natCast_fpSub, natCast_fpSq, Nat.cast_one]
  rw [← hcast]
  exact not_isSquare_of_euler_neg_one (euler_neg_one_of_powMod (by decide +kernel))

/-- `fourTorsion` is contained in `evenSubgroup`. -/
theorem fourTorsion_le_evenSubgroup : fourTorsion ≤ evenSubgroup := by
  rw [fourTorsion, AddSubgroup.zmultiples_le]
  exact ⟨eightTorsionPoint, eightTorsionPoint_add_self⟩

/-- `Ed25519.basePoint` lies in `evenSubgroup`. -/
theorem basePoint_mem_evenSubgroup : Ed25519.basePoint ∈ evenSubgroup := by
  refine ⟨((ell25519 + 1) / 2) • Ed25519.basePoint, ?_⟩
  change ((ell25519 + 1) / 2) • Ed25519.basePoint + ((ell25519 + 1) / 2) • Ed25519.basePoint =
    Ed25519.basePoint
  rw [← add_nsmul, show (ell25519 + 1) / 2 + (ell25519 + 1) / 2 = ell25519 + 1 by decide,
    add_nsmul, ell25519_smul_basePoint, one_nsmul, zero_add]

/-- Every point in `evenSubgroup` satisfies `IsSquare (1 - P.y ^ 2)`. -/
theorem isSquare_one_sub_y_sq_of_mem_evenSubgroup {P : Ed25519Point} (hP : P ∈ evenSubgroup) :
    IsSquare (1 - P.y ^ 2) := by
  rcases hP with ⟨Q, rfl⟩
  change IsSquare (1 - (Q + Q).y ^ 2)
  have hden := (denom_ne_zero Q Q).2
  have heq : -Q.x ^ 2 + Q.y ^ 2 = 1 + d25519 * Q.x ^ 2 * Q.y ^ 2 := Q.eq
  refine ⟨2 * Q.x * Q.y / (invSqrtAMinusD * (1 - d25519 * Q.x ^ 2 * Q.y ^ 2)), ?_⟩
  simp only [add_y]
  have hden_eq : 1 - d25519 * Q.x ^ 2 * Q.y ^ 2 ≠ 0 := by
    convert hden using 1
    ring
  rw [show Q.y * Q.y = Q.y ^ 2 by ring, show Q.x * Q.x = Q.x ^ 2 by ring,
    show d25519 * Q.x * Q.x * Q.y * Q.y = d25519 * Q.x ^ 2 * Q.y ^ 2 by ring]
  have hsq : 1 - d25519 * Q.x ^ 2 * Q.y ^ 2 = 2 + Q.x ^ 2 - Q.y ^ 2 := by linear_combination heq
  have hdiff : (1 - d25519 * Q.x ^ 2 * Q.y ^ 2) ^ 2 - (Q.y ^ 2 + Q.x ^ 2) ^ 2 =
      4 * (1 - Q.y ^ 2) * (1 + Q.x ^ 2) := by rw [hsq]; ring
  rw [div_pow, one_sub_div (pow_ne_zero 2 hden_eq), hdiff, mul_assoc 4,
    one_sub_y_sq_mul_one_add_x_sq]
  field_simp [hden_eq, invSqrtAMinusD_ne_zero]
  linear_combination 4 * Q.x ^ 2 * Q.y ^ 2 * invSqrtAMinusD_sq

private lemma vieta_mul_isSquare {u₁ v₁ u₂ v₂ : Fp25519}
    (h₁ : curve25519.toWeierstrass.toAffine.Nonsingular u₁ v₁)
    (h₂ : curve25519.toWeierstrass.toAffine.Nonsingular u₂ v₂)
    (hne : u₁ ≠ u₂) :
    IsSquare (u₁ * u₂ *
      curve25519.toWeierstrass.toAffine.addX u₁ u₂
        (curve25519.toWeierstrass.toAffine.slope u₁ u₂ v₁ v₂)) := by
  have heq₁ := (Curve25519.toWeierstrass_equation_iff u₁ v₁).mp h₁.1
  have heq₂ := (Curve25519.toWeierstrass_equation_iff u₂ v₂).mp h₂.1
  rw [toWeierstrass_addX, toWeierstrass_slope_of_ne hne]
  refine ⟨(v₁ * u₂ - v₂ * u₁) / (u₂ - u₁), ?_⟩
  field_simp [sub_ne_zero.mpr hne.symm]
  linear_combination (u₁ * u₂ - u₂ ^ 2) * heq₁ + (u₁ * u₂ - u₁ ^ 2) * heq₂

/-- Exact algebraic characterization of `evenSubgroup`: `P ∈ evenSubgroup ↔ IsSquare (1 - P.y ^ 2)`.
-/
theorem mem_evenSubgroup_iff_isSquare (P : Ed25519Point) :
    P ∈ evenSubgroup ↔ IsSquare (1 - P.y ^ 2) := by
  refine ⟨isSquare_one_sub_y_sq_of_mem_evenSubgroup, fun hsq => ?_⟩
  by_contra hnot
  have hT8_not : eightTorsionPoint ∉ evenSubgroup := fun h =>
    not_isSquare_one_sub_eightTorsionPoint_y_sq (isSquare_one_sub_y_sq_of_mem_evenSubgroup h)
  have hP_sub_T8 : P - eightTorsionPoint ∈ evenSubgroup := by
    rw [sub_eq_add_neg, AddSubgroup.add_mem_iff_of_index_two evenSubgroup_index, neg_mem_iff]
    exact iff_of_false hnot hT8_not
  set R := P - eightTorsionPoint
  have hP_eq : P = R + eightTorsionPoint := by dsimp only [R]; abel
  have hu_sq : ∀ Q : Ed25519Point, Q.y ≠ 1 →
      (IsSquare (1 - Q.y ^ 2) ↔ IsSquare ((1 + Q.y) / (1 - Q.y))) := fun Q hy1 => by
    have h1my : 1 - Q.y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy1)
    rw [show 1 - Q.y ^ 2 = ((1 + Q.y) / (1 - Q.y)) * (1 - Q.y) ^ 2 by field_simp [h1my]; ring]
    exact ⟨fun ⟨a, ha⟩ => ⟨a / (1 - Q.y), by field_simp [h1my] at ha ⊢; linear_combination ha⟩,
      fun ⟨a, ha⟩ => ⟨a * (1 - Q.y), by linear_combination (1 - Q.y) ^ 2 * ha⟩⟩
  have hT8_y1 : eightTorsionPoint.y ≠ 1 := fun h =>
    not_isSquare_one_sub_eightTorsionPoint_y_sq (by rw [h, one_pow, sub_self]; exact IsSquare.zero)
  have hT8_x0 : eightTorsionPoint.x ≠ 0 := fun h =>
    hT8_not (fourTorsion_le_evenSubgroup ((mem_fourTorsion_iff _).mpr (Or.inl h)))
  have hT8_not_u : ¬ IsSquare ((1 + eightTorsionPoint.y) / (1 - eightTorsionPoint.y)) :=
    fun h => not_isSquare_one_sub_eightTorsionPoint_y_sq ((hu_sq eightTorsionPoint hT8_y1).mpr h)
  by_cases hRx : R.x = 0
  · rcases fourTorsion_cases_of_xy (Or.inl hRx) with hR | hR | hR | hR
    · rw [hP_eq, hR, zero_add] at hsq
      exact not_isSquare_one_sub_eightTorsionPoint_y_sq hsq
    · rw [hP_eq, hR, add_comm, add_order2Point] at hsq
      exact not_isSquare_one_sub_eightTorsionPoint_y_sq
        (by simpa only [neg_sq] using hsq)
    · rw [hR] at hRx
      exact sqrtMinusOne_ne_zero hRx
    · rw [hR] at hRx
      exact neg_ne_zero.mpr sqrtMinusOne_ne_zero hRx
  · have hRy1 : R.y ≠ 1 := fun hy => hRx (x_eq_zero_of_y_sq_eq_one (by rw [hy, one_pow]))
    have hPy1 : P.y ≠ 1 := fun hy => hnot (by
      have hP0 : P = 0 := Ed25519Point.ext (x_eq_zero_of_y_sq_eq_one (by rw [hy, one_pow])) hy
      exact hP0 ▸ zero_mem _)
    have hPx0 : P.x ≠ 0 := fun hx =>
      hnot (fourTorsion_le_evenSubgroup ((mem_fourTorsion_iff P).mpr (Or.inl hx)))
    have hRu_sq : IsSquare ((1 + R.y) / (1 - R.y)) :=
      (hu_sq R hRy1).mp (isSquare_one_sub_y_sq_of_mem_evenSubgroup hP_sub_T8)
    have hPu_sq : IsSquare ((1 + P.y) / (1 - P.y)) := (hu_sq P hPy1).mp hsq
    have hu_ne : (1 + R.y) / (1 - R.y) ≠ (1 + eightTorsionPoint.y) / (1 - eightTorsionPoint.y) :=
      fun heq => hT8_not_u (heq ▸ hRu_sq)
    have h1py_ne : ∀ Q : Ed25519Point, Q.x ≠ 0 → 1 + Q.y ≠ 0 := fun Q hQx h =>
      hQx (x_eq_zero_of_y_sq_eq_one (by linear_combination (Q.y - 1) * h))
    have hRu_ne : (1 + R.y) / (1 - R.y) ≠ 0 :=
      div_ne_zero (h1py_ne R hRx) (sub_ne_zero.mpr (Ne.symm hRy1))
    have hPu_ne : (1 + P.y) / (1 - P.y) ≠ 0 :=
      div_ne_zero (h1py_ne P hPx0) (sub_ne_zero.mpr (Ne.symm hPy1))
    have hW_some : ∀ Q : Ed25519Point, Q.y ≠ 1 → Q.x ≠ 0 →
        ∃ v hns, toWeierstrass Q = Affine.Point.some ((1 + Q.y) / (1 - Q.y)) v hns := by
      intro Q hy hx
      rcases hWQ : toWeierstrass Q with _ | ⟨u, v, hns⟩
      · simp [toWeierstrass, hy, hx] at hWQ
      · simp only [toWeierstrass, hy, hx, ↓reduceDIte, Affine.Point.some.injEq] at hWQ
        exact ⟨v, hWQ.1 ▸ hns, by simp [hWQ.1]⟩
    obtain ⟨v₁, hns₁, hWR⟩ := hW_some R hRy1 hRx
    obtain ⟨v₂, hns₂, hWT⟩ := hW_some eightTorsionPoint hT8_y1 hT8_x0
    obtain ⟨v₃, hns₃, hWP⟩ := hW_some P hPy1 hPx0
    have hWadd : toWeierstrass P = toWeierstrass R + toWeierstrass eightTorsionPoint := by
      have h := toWeierstrassAddEquiv.map_add R eightTorsionPoint
      rwa [← hP_eq] at h
    rw [hWR, hWT, hWP, Affine.Point.add_some (fun ⟨h, _⟩ => hu_ne h)] at hWadd
    have hu3_eq := ((Affine.Point.some.injEq _ _ _ _ _ _).mp hWadd).left
    rcases hRu_sq with ⟨a, ha⟩
    rcases hPu_sq with ⟨b, hb⟩
    rcases hu3_eq ▸ vieta_mul_isSquare hns₁ hns₂ hu_ne with ⟨c, hc⟩
    have ha0 : a ≠ 0 := fun h => hRu_ne (by rw [ha, h, mul_zero])
    have hb0 : b ≠ 0 := fun h => hPu_ne (by rw [hb, h, mul_zero])
    refine hT8_not_u ⟨c / (a * b), ?_⟩
    rw [ha, hb] at hc
    field_simp [ha0, hb0, sub_ne_zero.mpr (Ne.symm hT8_y1)] at hc ⊢
    linear_combination hc

/-- `fourTorsion` regarded as an additive subgroup of `evenSubgroup`. -/
@[expose] def fourTorsionInEven : AddSubgroup evenSubgroup := fourTorsion.addSubgroupOf evenSubgroup

/-- `fourTorsionInEven` has cardinality `4`. -/
theorem natCard_fourTorsionInEven : Nat.card fourTorsionInEven = 4 := by
  let e : fourTorsionInEven ≃ fourTorsion :=
    { toFun := fun ⟨⟨P, _⟩, hP⟩ => ⟨P, hP⟩
      invFun := fun ⟨P, hP⟩ => ⟨⟨P, fourTorsion_le_evenSubgroup hP⟩, hP⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  rw [Nat.card_congr e, natCard_fourTorsion]

/-- The `ristretto255` prime-order quotient group `evenSubgroup ⧸ fourTorsionInEven`
([deValenceGriggTankersleyValsorda2023], Section 4). -/
abbrev RistrettoPoint : Type := evenSubgroup ⧸ fourTorsionInEven

/-- Canonical quotient projection `evenSubgroup →+ RistrettoPoint`. -/
@[expose] def quotientMk : evenSubgroup →+ RistrettoPoint := QuotientAddGroup.mk' fourTorsionInEven

/-- `RistrettoPoint` has exact prime cardinality `ell25519`. -/
theorem natCard_ristrettoPoint : Nat.card RistrettoPoint = ell25519 := by
  have h := fourTorsionInEven.card_mul_index
  rw [natCard_fourTorsionInEven, natCard_evenSubgroup] at h
  change fourTorsionInEven.index = ell25519
  omega

/-- Every `RistrettoPoint` is annihilated by `ell25519`. -/
theorem ell25519_smul (x : RistrettoPoint) : ell25519 • x = 0 := by
  rw [← natCard_ristrettoPoint]
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard x)

/-- `RistrettoPoint` is a `ZMod ell25519`-module. -/
instance instModuleZModRistrettoPoint : Module (ZMod ell25519) RistrettoPoint :=
  AddCommMonoid.zmodModule ell25519_smul

/-- Two even points represent the same `RistrettoPoint` iff they satisfy `RistrettoRel`. -/
theorem quotientMk_eq_iff_ristrettoRel (P Q : evenSubgroup) :
    quotientMk P = quotientMk Q ↔ RistrettoRel P.val Q.val := by
  rw [quotientMk, QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq,
    ristrettoRel_iff_sub_mem_fourTorsion]
  change -P + Q ∈ fourTorsionInEven ↔ Q.val - P.val ∈ fourTorsion
  simp [fourTorsionInEven, AddSubgroup.mem_addSubgroupOf, sub_eq_add_neg, add_comm]

/-- The canonical `ristretto255` generator represented by `Ed25519.basePoint`
([deValenceGriggTankersleyValsorda2023], Section 4). -/
@[expose] def generator : RistrettoPoint :=
  quotientMk ⟨Ed25519.basePoint, basePoint_mem_evenSubgroup⟩

/-- `generator ≠ 0`. -/
theorem generator_ne_zero : generator ≠ 0 := by
  intro h
  have hmem : Ed25519.basePoint ∈ fourTorsion := by
    have h0 : quotientMk ⟨Ed25519.basePoint, basePoint_mem_evenSubgroup⟩ = quotientMk 0 := by
      simpa [generator] using h
    have hrel := (quotientMk_eq_iff_ristrettoRel _ _).mp h0
    have hsub := (ristrettoRel_iff_sub_mem_fourTorsion _ _).mp hrel
    simpa using neg_mem hsub
  rcases (mem_fourTorsion_iff Ed25519.basePoint).mp hmem with hx | hy
  · exact absurd (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff basePointXNat p25519).mp hx))
      (by decide)
  · exact absurd (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff basePointYNat p25519).mp hy))
      (by decide)

/-! ### Explicit isomorphism `Ed25519Subgroup ≃+ RistrettoPoint` -/

/-- `Ed25519Subgroup` is contained in `evenSubgroup`. -/
theorem ed25519Subgroup_le_evenSubgroup :
    AddSubgroup.zmultiples Ed25519.basePoint ≤ evenSubgroup := by
  rw [AddSubgroup.zmultiples_le]
  exact basePoint_mem_evenSubgroup

private theorem ed25519Subgroup_inter_fourTorsion {P : Ed25519Point}
    (hsub : P ∈ AddSubgroup.zmultiples Ed25519.basePoint) (h4 : P ∈ fourTorsion) : P = 0 := by
  have h4P : 4 • P = 0 := by
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp h4
    rw [← natCast_zsmul, ← mul_zsmul, mul_comm, mul_zsmul, natCast_zsmul,
      four_smul_fourTorsionPoint, zsmul_zero]
  have hellP : ell25519 • P = 0 := (mem_ed25519Subgroup_iff P).mp hsub
  have hid : ((3 * ell25519 + 1) / 4) * 4 = 3 * ell25519 + 1 := by decide
  calc P = (3 * ell25519 + 1) • P := by
        rw [add_nsmul, mul_nsmul', hellP, smul_zero, one_nsmul, zero_add]
    _ = ((3 * ell25519 + 1) / 4) • (4 • P) := by
          conv_lhs => rw [← hid, mul_nsmul']
    _ = 0 := by rw [h4P, smul_zero]

private def ed25519ToRistrettoHom : Ed25519Subgroup →+ RistrettoPoint :=
  quotientMk.comp (AddSubgroup.inclusion ed25519Subgroup_le_evenSubgroup)

private theorem ed25519ToRistrettoHom_bijective : Function.Bijective ed25519ToRistrettoHom := by
  have hinj : Function.Injective ed25519ToRistrettoHom := by
    intro P Q h
    have hsub : Q.val - P.val ∈ fourTorsion :=
      (ristrettoRel_iff_sub_mem_fourTorsion _ _).mp
        ((quotientMk_eq_iff_ristrettoRel _ _).mp h)
    have h0 := ed25519Subgroup_inter_fourTorsion (sub_mem Q.property P.property) hsub
    exact Subtype.ext (sub_eq_zero.mp h0).symm
  have _ : Finite Ed25519Subgroup :=
    Nat.finite_of_card_ne_zero (by rw [natCard_ed25519Subgroup]; exact ell25519_prime.ne_zero)
  have _ : Finite RistrettoPoint :=
    Nat.finite_of_card_ne_zero (by rw [natCard_ristrettoPoint]; exact ell25519_prime.ne_zero)
  have _ : Fintype Ed25519Subgroup := Fintype.ofFinite Ed25519Subgroup
  have _ : Fintype RistrettoPoint := Fintype.ofFinite RistrettoPoint
  have hcard : Fintype.card Ed25519Subgroup = Fintype.card RistrettoPoint := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      natCard_ed25519Subgroup, natCard_ristrettoPoint]
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩

/-- Explicit additive group isomorphism between the Curve25519 prime-order subgroup
`Ed25519.Ed25519Subgroup` and `Ristretto255.RistrettoPoint`. -/
noncomputable def ed25519SubgroupEquivRistretto : Ed25519Subgroup ≃+ RistrettoPoint :=
  AddEquiv.ofBijective ed25519ToRistrettoHom ed25519ToRistrettoHom_bijective

/-- `ed25519SubgroupEquivRistretto` acts as `quotientMk` via `ed25519Subgroup_le_evenSubgroup`. -/
@[simp, scoped grind =] theorem ed25519SubgroupEquivRistretto_apply (P : Ed25519Subgroup) :
    ed25519SubgroupEquivRistretto P =
      quotientMk ⟨P.val, ed25519Subgroup_le_evenSubgroup P.property⟩ := by rfl

/-- `ed25519SubgroupEquivRistretto` maps `Ed25519.basePoint` to `Ristretto255.generator`. -/
@[scoped grind =] theorem ed25519SubgroupEquivRistretto_basePoint :
    ed25519SubgroupEquivRistretto ⟨Ed25519.basePoint, AddSubgroup.mem_zmultiples _⟩ =
      generator := by rfl

/-- On the Curve25519 prime-order subgroup `Ed25519Subgroup`, having zero Montgomery
`u`-coordinate coincides with being the identity in `RistrettoPoint` (`order2Point` lies outside
the prime-order subgroup). -/
theorem uCoord_toWeierstrass_eq_zero_iff (P : Ed25519Subgroup) :
    uCoord (toWeierstrass P.val) = 0 ↔ ed25519SubgroupEquivRistretto P = 0 := by
  rw [map_eq_zero_iff ed25519SubgroupEquivRistretto ed25519SubgroupEquivRistretto.injective,
    uCoord_toWeierstrass_eq_zero_iff_zero_or_order2]
  constructor
  · rintro (h0 | h2)
    · exact Subtype.ext h0
    · exfalso
      have hord4 : order2Point ∈ fourTorsion := (mem_fourTorsion_iff order2Point).mpr (Or.inl rfl)
      have h0 := ed25519Subgroup_inter_fourTorsion (h2 ▸ P.property) hord4
      have hy := congrArg Ed25519Point.y h0
      simp only [order2Point, zero_y] at hy
      exact two_ne_zero_fp25519 (by linear_combination -hy)
  · intro h
    left
    exact congrArg Subtype.val h

end Cslib.Crypto.Ristretto255
