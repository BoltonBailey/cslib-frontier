/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.Curves.Ed25519
import Mathlib.Tactic.LinearCombination

/-!
# RFC 8032 Ed25519 Verification Taxonomy, Torsion Subgroup, and Divergence Witnesses

This module formalizes the RFC 8032 Ed25519 verification taxonomy over
`CslibFrontier.Crypto.Primitives.Curves.Ed25519`, following the Chalkias–Garillot–Nikolaenko
classification of cofactored vs. cofactorless verification equations, canonical scalar bounds
(`S < ell25519`), and small-order / prime-order subgroup checks, together with machine-checked
defensive counterexample theorems demonstrating each verification pitfall.

## Main definitions

* `Cslib.Crypto.Protocols.EdDSABUFF.order4Point`,
  `Cslib.Crypto.Protocols.EdDSABUFF.order8Point`: concrete affine points of exact additive order
  `4` and `8` on `edwards25519` complementing `Ed25519.order2Point`.
* `Cslib.Crypto.Protocols.EdDSABUFF.ed25519Subgroup`: the prime-order cyclic `AddSubgroup`
  `AddSubgroup.zmultiples Ed25519.basePoint`.
* `Cslib.Crypto.Protocols.EdDSABUFF.isPrimeOrderPoint`,
  `Cslib.Crypto.Protocols.EdDSABUFF.isSmallOrderPoint`: executable subgroup and small-order
  predicates on `Ed25519Point`.
* `Cslib.Crypto.Protocols.EdDSABUFF.VerifyEquation`,
  `Cslib.Crypto.Protocols.EdDSABUFF.VerifyPolicy`,
  `Cslib.Crypto.Protocols.EdDSABUFF.verifyWithPolicy`: parameterized RFC 8032 Ed25519 verifier
  covering cofactored (`8 • (S • B) = 8 • R + 8 • (k • A)`), cofactorless (`S • B = R + k • A`),
  canonical vs. non-canonical `S`, small-order rejection, and prime-order subgroup checks.
* `Cslib.Crypto.Protocols.EdDSABUFF.rfc8032CofactoredPolicy`,
  `Cslib.Crypto.Protocols.EdDSABUFF.rfc8032CofactorlessPolicy`,
  `Cslib.Crypto.Protocols.EdDSABUFF.strictSubgroupPolicy`,
  `Cslib.Crypto.Protocols.EdDSABUFF.nonCanonicalSPolicy`: canonical named verification policies
  and their executable shorthands `verifyCofactorless`, `verifyStrict`, and `verifyNonCanonicalS`.

## Main results

* `Cslib.Crypto.Protocols.EdDSABUFF.addOrderOf_order2Point`,
  `Cslib.Crypto.Protocols.EdDSABUFF.addOrderOf_order4Point`,
  `Cslib.Crypto.Protocols.EdDSABUFF.addOrderOf_order8Point`: exact orders `2`, `4`, and `8` of the
  concrete torsion points.
* `Cslib.Crypto.Protocols.EdDSABUFF.mem_ed25519Subgroup_iff_ell25519_smul_eq_zero`,
  `Cslib.Crypto.Protocols.EdDSABUFF.eight_smul_mem_ed25519Subgroup`,
  `Cslib.Crypto.Protocols.EdDSABUFF.eight_smul_eq_iff_of_mem_subgroup`: exact characterization of
  the prime-order subgroup `ed25519Subgroup` as the `ell25519`-torsion subgroup and injectivity of
  cofactor multiplication `8 • ·` on `ed25519Subgroup`.
* `Cslib.Crypto.Protocols.EdDSABUFF.verifyWithPolicy_rfc8032Cofactored_eq_verify`: exact agreement
  of `verifyWithPolicy rfc8032CofactoredPolicy` with `Ed25519.verify`.
* `Cslib.Crypto.Protocols.EdDSABUFF.verifyCofactorless_sign`,
  `Cslib.Crypto.Protocols.EdDSABUFF.verifyStrict_sign`: honest `Ed25519.sign` signatures pass both
  cofactorless verification and strict subgroup verification unconditionally.
* `Cslib.Crypto.Protocols.EdDSABUFF.verifyCofactored_iff_verifyCofactorless_of_subgroup`: on
  prime-order points `A, R ∈ ed25519Subgroup`, cofactored and cofactorless verification coincide.
* **Defensive Counterexample Theorems:**
  * `Cslib.Crypto.Protocols.EdDSABUFF.cofactored_accepts_cofactorless_rejects_of_torsion_R`:
    explicit consensus-split divergence witness showing that for every `(sk, msg)` and every
    nonzero `8`-torsion point `T`, a torsion-perturbed `R` yields a canonical signature accepted by
    `Ed25519.verify` (cofactored) and rejected by `verifyCofactorless`.
  * `Cslib.Crypto.Protocols.EdDSABUFF.cofactored_accepts_cofactorless_rejects_of_torsion_A`:
    torsion-perturbed public key `A + order2Point` with odd challenge `k` accepted by cofactored
    verification and rejected by cofactorless verification.
  * `Cslib.Crypto.Protocols.EdDSABUFF.nonCanonical_S_malleability`: omitting `S < ell25519` lets
    any third party transform any valid signature `(R, S)` into a distinct valid signature
    `(R, S + ell25519)`, breaking SUF-CMA.
  * `Cslib.Crypto.Protocols.EdDSABUFF.smallOrder_key_breaks_mbs_and_maliciousKey_eo`,
    `Cslib.Crypto.Protocols.EdDSABUFF.keygen_ne_encodePoint_of_smallOrder`: unguarded cofactored
    `Ed25519.verify` accepts the same signature under distinct small-order public keys and across
    arbitrary distinct messages, breaking MBS and malicious-key (both-keys-adversarial) CEO/DEO,
    while every small-order key lies outside `Ed25519.keygen`'s image (so standard honest-`pk₁`
    CEO/DEO is not broken by small-order keys).

## References

* [S. Josefsson and I. Liusvaara, *Edwards-Curve Digital Signature Algorithm (EdDSA)*, RFC 8032,
  January 2017][JosefssonLiusvaara2017], Sections 3 and 5.1.
* K. Chalkias, F. Garillot, and V. Nikolaenko, *Taming the Many EdDSAs*, SSR 2020 (locator not
  verified).
* J. Brendel, C. Cremers, D. Jackson, and M. Zhao, *The Provable Security of Ed25519: Theory and
  Practice*, IEEE S&P 2021 (locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.EdDSABUFF

open Cslib.Crypto Cslib.Crypto.Ed25519
open Cslib.Crypto.Curve25519 hiding basePoint

/-! ### 1. Exact 8-torsion points and prime-order subgroup characterization -/

/-- The prime-order cyclic subgroup `⟨Ed25519.basePoint⟩` as an `AddSubgroup Ed25519Point`. -/
abbrev ed25519Subgroup : AddSubgroup Ed25519Point := AddSubgroup.zmultiples basePoint

/-- `order2Point ≠ 0` on `edwards25519`. -/
theorem order2Point_ne_zero : order2Point ≠ 0 := by
  intro h
  have hy := congrArg Ed25519Point.y h
  simp only [order2Point, zero_y] at hy
  exact two_ne_zero_fp25519 (by linear_combination -hy)

/-- `2 • order2Point = 0` on `edwards25519`. -/
@[simp, scoped grind =] theorem two_smul_order2Point : 2 • order2Point = 0 := by
  rw [two_nsmul]
  ext <;> simp [order2Point]

/-- `8 • order2Point = 0` on `edwards25519`. -/
@[simp, scoped grind =] theorem eight_smul_order2Point : 8 • order2Point = 0 := by
  rw [show (8 : ℕ) = 4 * 2 by rfl, mul_nsmul', two_smul_order2Point, smul_zero]

/-- Exact additive order of `order2Point` is `2`. -/
theorem addOrderOf_order2Point : addOrderOf order2Point = 2 :=
  addOrderOf_eq_prime two_smul_order2Point order2Point_ne_zero

/-- Concrete affine point `(sqrt(-1), 0)` of exact additive order `4` on `edwards25519`. -/
@[expose] def order4Point : Ed25519Point where
  x := sqrtMinusOne
  y := 0
  eq := by
    simp only [Equation, sqrtMinusOne_sq, neg_neg, zero_pow two_ne_zero, add_zero, mul_zero]

/-- `order4Point ≠ 0`. -/
theorem order4Point_ne_zero : order4Point ≠ 0 := by
  intro h
  have hy := congrArg Ed25519Point.y h
  simp only [order4Point, zero_y] at hy
  exact zero_ne_one hy

/-- `2 • order4Point = order2Point`. -/
@[simp, scoped grind =] theorem two_smul_order4Point : 2 • order4Point = order2Point := by
  rw [two_nsmul]
  ext
  · simp [order4Point, order2Point]
  · simp only [add_y, order4Point, order2Point, mul_zero, zero_add, sub_zero, div_one]
    rw [← sq, sqrtMinusOne_sq]

/-- `4 • order4Point = 0`. -/
@[simp, scoped grind =] theorem four_smul_order4Point : 4 • order4Point = 0 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, mul_nsmul', two_smul_order4Point, two_smul_order2Point]

/-- `8 • order4Point = 0`. -/
@[simp, scoped grind =] theorem eight_smul_order4Point : 8 • order4Point = 0 := by
  rw [show (8 : ℕ) = 2 * 4 by rfl, mul_nsmul', four_smul_order4Point, smul_zero]

/-- Exact additive order of `order4Point` is `4`. -/
theorem addOrderOf_order4Point : addOrderOf order4Point = 4 := by
  have hdvd : addOrderOf order4Point ∣ 4 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mpr four_smul_order4Point
  have hpos : 0 < addOrderOf order4Point :=
    addOrderOf_pos_iff.mpr
      (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨4, by decide, four_smul_order4Point⟩)
  have hne1 : addOrderOf order4Point ≠ 1 := by
    intro h1
    have hz : 1 • order4Point = 0 := h1 ▸ addOrderOf_nsmul_eq_zero order4Point
    exact order4Point_ne_zero (by simpa only [one_nsmul] using hz)
  have hne2 : addOrderOf order4Point ≠ 2 := by
    intro h2
    have hz : 2 • order4Point = 0 := h2 ▸ addOrderOf_nsmul_eq_zero order4Point
    rw [two_smul_order4Point] at hz
    exact order2Point_ne_zero hz
  have hle : addOrderOf order4Point ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  have hcases : addOrderOf order4Point = 1 ∨ addOrderOf order4Point = 2 ∨
      addOrderOf order4Point = 3 ∨ addOrderOf order4Point = 4 := by omega
  rcases hcases with h | h | h | h
  · exact absurd h hne1
  · exact absurd h hne2
  · rw [h] at hdvd; exact absurd hdvd (by decide)
  · exact h

/-- Canonical integer `x`-coordinate of an order-8 torsion generator on `edwards25519`. -/
@[expose] def order8PointXNat : ℕ :=
  43496726750457979451437558183816721346016168361625936758514574428539776020131

/-- Canonical integer `y`-coordinate of an order-8 torsion generator on `edwards25519`. -/
@[expose] def order8PointYNat : ℕ :=
  55188659117513257062467267217118295137698188065244968500265048394206261417927

/-- `(order8PointXNat, order8PointYNat)` lies on `edwards25519`. -/
theorem order8Point_equation :
    Equation (order8PointXNat : Fp25519) (order8PointYNat : Fp25519) := by
  simp only [Equation, d25519]
  have hmod : (order8PointYNat ^ 2) % p25519 =
      (order8PointXNat ^ 2 + 1 +
        d25519Nat * order8PointXNat ^ 2 * order8PointYNat ^ 2) % p25519 := by
    decide +kernel
  have hcast : ((order8PointYNat ^ 2 : ℕ) : Fp25519) =
      ((order8PointXNat ^ 2 + 1 +
        d25519Nat * order8PointXNat ^ 2 * order8PointYNat ^ 2 : ℕ) : Fp25519) :=
    (natCast_fp25519_eq_iff _ _).mpr hmod
  push_cast at hcast
  linear_combination hcast

/-- Concrete affine generator `T₈` of exact additive order `8` on `edwards25519` satisfying
`2 • T₈ = order4Point`, `4 • T₈ = order2Point`, and `8 • T₈ = 0`. -/
@[expose] def order8Point : Ed25519Point :=
  ⟨(order8PointXNat : Fp25519), (order8PointYNat : Fp25519), order8Point_equation⟩

/-- `2 • order8Point = order4Point`. -/
@[simp, scoped grind =] theorem two_smul_order8Point : 2 • order8Point = order4Point := by
  have hrep : (extAdd (extOfAffine order8Point) (extOfAffine order8Point)).Represents
      (order8Point + order8Point) :=
    extAdd_represents (extOfAffine_represents order8Point) (extOfAffine_represents order8Point)
  rw [two_nsmul]
  refine (extEq_iff_eq hrep (extOfAffine_represents order4Point)).mp ?_
  have hx8 : (order8PointXNat : Fp25519).val = order8PointXNat := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by decide : order8PointXNat < p25519)]
  have hy8 : (order8PointYNat : Fp25519).val = order8PointYNat := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by decide : order8PointYNat < p25519)]
  have hx4 : sqrtMinusOne.val = sqrtMinusOneNat := by
    rw [sqrtMinusOne, ZMod.val_natCast, Nat.mod_eq_of_lt sqrtMinusOneNat_lt]
  have hy4 : (0 : Fp25519).val = 0 := rfl
  simp only [extOfAffine, order8Point, order4Point, hx8, hy8, hx4, hy4]
  decide +kernel

/-- `4 • order8Point = order2Point`. -/
@[simp, scoped grind =] theorem four_smul_order8Point : 4 • order8Point = order2Point := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, mul_nsmul', two_smul_order8Point, two_smul_order4Point]

/-- `8 • order8Point = 0`. -/
@[simp, scoped grind =] theorem eight_smul_order8Point : 8 • order8Point = 0 := by
  rw [show (8 : ℕ) = 2 * 4 by rfl, mul_nsmul', four_smul_order8Point, two_smul_order2Point]

/-- `order8Point ≠ 0`. -/
theorem order8Point_ne_zero : order8Point ≠ 0 := by
  intro h
  have h4 := congrArg (4 • ·) h
  rw [four_smul_order8Point, smul_zero] at h4
  exact order2Point_ne_zero h4

/-- Exact additive order of `order8Point` is `8`. -/
theorem addOrderOf_order8Point : addOrderOf order8Point = 8 := by
  have hdvd : addOrderOf order8Point ∣ 8 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mpr eight_smul_order8Point
  have hpos : 0 < addOrderOf order8Point :=
    addOrderOf_pos_iff.mpr
      (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨8, by decide, eight_smul_order8Point⟩)
  have hle : addOrderOf order8Point ≤ 8 := Nat.le_of_dvd (by decide) hdvd
  have hne4 : ¬ (addOrderOf order8Point ∣ 4) := by
    intro h4
    have hz : 4 • order8Point = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp h4
    rw [four_smul_order8Point] at hz
    exact order2Point_ne_zero hz
  have hcases : addOrderOf order8Point = 1 ∨ addOrderOf order8Point = 2 ∨
      addOrderOf order8Point = 4 ∨ addOrderOf order8Point = 8 := by
    have : ∀ k ≤ 8, 0 < k → k ∣ 8 → k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8 := by decide
    exact this _ hle hpos hdvd
  rcases hcases with h | h | h | h
  · exact absurd (by rw [h]; exact ⟨4, by decide⟩) hne4
  · exact absurd (by rw [h]; exact ⟨2, by decide⟩) hne4
  · exact absurd (by rw [h]) hne4
  · exact h

/-! ### 2. Prime-order subgroup characterization and cofactor clearing -/

/-- `8` and `ell25519` are coprime. -/
theorem coprime_eight_ell25519 : Nat.Coprime 8 ell25519 := by decide

/-- The subgroup of points annihilated by `ell25519` coincides with
`ed25519Subgroup = AddSubgroup.zmultiples basePoint`. -/
theorem mem_ed25519Subgroup_iff_ell25519_smul_eq_zero (P : Ed25519Point) :
    P ∈ ed25519Subgroup ↔ ell25519 • P = 0 := by
  constructor
  · intro hP
    exact congrArg Subtype.val (ell25519_smul_subgroup ⟨P, hP⟩)
  · intro hP
    let K : AddSubgroup Ed25519Point :=
      { carrier := {Q | ell25519 • Q = 0}
        add_mem' := fun {a b} ha hb => by
          change ell25519 • (a + b) = 0
          rw [smul_add, ha, hb, add_zero]
        zero_mem' := by change ell25519 • (0 : Ed25519Point) = 0; simp
        neg_mem' := fun {a} ha => by
          change ell25519 • (-a) = 0
          rw [smul_neg, ha, neg_zero] }
    have hle : ed25519Subgroup ≤ K := fun Q hQ =>
      congrArg Subtype.val (ell25519_smul_subgroup ⟨Q, hQ⟩)
    have hcard_dvd : Nat.card K ∣ 8 * ell25519 := by
      rw [← natCard_ed25519Point]
      exact ⟨K.index, (AddSubgroup.card_mul_index K).symm⟩
    have hsub_dvd : ell25519 ∣ Nat.card K := by
      rw [← natCard_ed25519Subgroup]
      exact AddSubgroup.card_dvd_of_le hle
    have hodd : ¬ (2 ∣ Nat.card K) := by
      intro h2
      let _ : Fintype K := Fintype.ofFinite K
      have h2' : 2 ∣ Fintype.card K := by rwa [Nat.card_eq_fintype_card] at h2
      obtain ⟨⟨Q, hQ⟩, hord⟩ := exists_prime_addOrderOf_dvd_card 2 h2'
      have hordQ : addOrderOf Q = 2 := by simpa [AddSubgroup.addOrderOf_coe] using hord
      have hdvd2 : 2 ∣ ell25519 := hordQ ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr hQ
      exact absurd hdvd2 (by decide)
    have hcard_eq : Nat.card K = ell25519 := by
      obtain ⟨m, hm⟩ := hsub_dvd
      have hm_dvd : m ∣ 8 := by
        rw [hm, mul_comm ell25519 m] at hcard_dvd
        exact (mul_dvd_mul_iff_right ell25519_prime.ne_zero).mp hcard_dvd
      have hm_odd : ¬ (2 ∣ m) := fun h2 => hodd (hm ▸ dvd_mul_of_dvd_right h2 _)
      have hm_pos : 0 < m := by
        have hpos : 0 < Nat.card K := Nat.card_pos
        rw [hm] at hpos
        exact Nat.pos_of_mul_pos_left hpos
      have hm1 : m = 1 := by
        have : ∀ k ≤ 8, 0 < k → k ∣ 8 → ¬ (2 ∣ k) → k = 1 := by decide
        exact this m (Nat.le_of_dvd (by decide) hm_dvd) hm_pos hm_dvd hm_odd
      rw [hm, hm1, mul_one]
    have hEq : ed25519Subgroup = K :=
      AddSubgroup.eq_of_le_of_card_ge hle (by rw [hcard_eq, natCard_ed25519Subgroup])
    rw [hEq]
    exact hP

/-- Multiplying any `Ed25519Point` by the cofactor `8` lands in `ed25519Subgroup`. -/
theorem eight_smul_mem_ed25519Subgroup (P : Ed25519Point) : 8 • P ∈ ed25519Subgroup := by
  rw [mem_ed25519Subgroup_iff_ell25519_smul_eq_zero, ← mul_nsmul', mul_comm,
    eight_mul_ell25519_smul]

/-- Every point `P : Ed25519Point` has a scalar `x : ZMod ell25519` with
`8 • P = x.val • basePoint`. -/
theorem exists_zmod_eight_smul_eq (P : Ed25519Point) :
    ∃ x : ZMod ell25519, 8 • P = x.val • basePoint := by
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (eight_smul_mem_ed25519Subgroup P)
  refine ⟨(k : ZMod ell25519), ?_⟩
  have hmod : ((k : ZMod ell25519).val : ℤ) ≡ k [ZMOD (ell25519 : ℤ)] := by
    rw [Int.modEq_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hmod
  have hk_eq : k = ((k : ZMod ell25519).val : ℤ) + t * (ell25519 : ℤ) := by linarith
  rw [← hk]
  conv_lhs => rw [hk_eq]
  rw [add_zsmul, mul_zsmul, natCast_zsmul, natCast_zsmul, ell25519_smul_basePoint, zsmul_zero,
    add_zero]

/-- On `ed25519Subgroup`, multiplication by `8` is injective: `8 • P = 8 • Q ↔ P = Q`. -/
theorem eight_smul_eq_iff_of_mem_subgroup {P Q : Ed25519Point}
    (hP : P ∈ ed25519Subgroup) (hQ : Q ∈ ed25519Subgroup) :
    8 • P = 8 • Q ↔ P = Q := by
  constructor
  · intro h8
    have hdiff : P - Q ∈ ed25519Subgroup := AddSubgroup.sub_mem _ hP hQ
    have h8diff : 8 • (P - Q) = 0 := by rw [smul_sub, h8, sub_self]
    have helldiff : ell25519 • (P - Q) = 0 :=
      (mem_ed25519Subgroup_iff_ell25519_smul_eq_zero _).mp hdiff
    have hord8 : addOrderOf (P - Q) ∣ 8 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h8diff
    have hordL : addOrderOf (P - Q) ∣ ell25519 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr helldiff
    have hord1 : addOrderOf (P - Q) = 1 :=
      Nat.dvd_one.mp (coprime_eight_ell25519.gcd_eq_one ▸ Nat.dvd_gcd hord8 hordL)
    have h1 : 1 • (P - Q) = 0 := hord1 ▸ addOrderOf_nsmul_eq_zero (P - Q)
    exact sub_eq_zero.mp (by simpa only [one_nsmul] using h1)
  · intro h; rw [h]

/-- Executable check whether an `Ed25519Point` has small order (`8 • P = 0`). -/
@[expose] def isSmallOrderPoint (P : Ed25519Point) : Bool :=
  extEq (extMul8 (extOfAffine P)) extZero

/-- `isSmallOrderPoint P = true ↔ 8 • P = 0`. -/
@[simp, scoped grind =] theorem isSmallOrderPoint_eq_true_iff (P : Ed25519Point) :
    isSmallOrderPoint P = true ↔ 8 • P = 0 :=
  extEq_iff_eq (extMul8_represents (extOfAffine_represents P)) extZero_represents

/-- Executable check whether an `Ed25519Point` lies in `ed25519Subgroup` (`ell25519 • P = 0`). -/
@[expose] def isPrimeOrderPoint (P : Ed25519Point) : Bool :=
  extEq (extScalarMulBits 253 ell25519 (extOfAffine P)) extZero

/-- `isPrimeOrderPoint P = true ↔ P ∈ ed25519Subgroup`. -/
@[simp, scoped grind =] theorem isPrimeOrderPoint_eq_true_iff (P : Ed25519Point) :
    isPrimeOrderPoint P = true ↔ P ∈ ed25519Subgroup := by
  rw [isPrimeOrderPoint,
    extEq_iff_eq (extScalarMulBits_represents ell25519_lt_two_pow_253 (extOfAffine_represents P))
      extZero_represents,
    mem_ed25519Subgroup_iff_ell25519_smul_eq_zero]

/-- `basePoint` lies in `ed25519Subgroup` and is not a small-order point. -/
theorem basePoint_not_smallOrder : 8 • basePoint ≠ 0 := by
  intro h8
  have h0 : 8 • basePoint = 8 • (0 : Ed25519Point) := by simpa using h8
  exact basePoint_ne_zero ((eight_smul_eq_iff_of_mem_subgroup
    (AddSubgroup.mem_zmultiples basePoint) (AddSubgroup.zero_mem _)).mp h0)

/-- Any nonzero 8-torsion point is NOT in `ed25519Subgroup`. -/
theorem not_mem_ed25519Subgroup_of_torsion {T : Ed25519Point} (h8 : 8 • T = 0) (hne : T ≠ 0) :
    T ∉ ed25519Subgroup := by
  intro hmem
  exact hne ((eight_smul_eq_iff_of_mem_subgroup hmem (AddSubgroup.zero_mem _)).mp
    (by simpa using h8))

/-! ### 3. RFC 8032 Ed25519 Verification Taxonomy -/

/-- Verification equation flavor in the RFC 8032 / Chalkias–Garillot–Nikolaenko taxonomy:
cofactored (`8 • (S • B) = 8 • R + 8 • (k • A)`) vs. cofactorless (`S • B = R + k • A`). -/
inductive VerifyEquation where
  /-- RFC 8032 Section 5.1.7 cofactored check `[8][S] B = [8] R + [8][k] A`. -/
  | cofactored
  /-- Cofactorless check `[S] B = R + [k] A`. -/
  | cofactorless
  deriving DecidableEq, Repr

/-- Parameterized RFC 8032 Ed25519 verification policy capturing the major real-world library
variants (RFC 8032 cofactored, cofactorless, strict subgroup, and non-canonical `S`). -/
structure VerifyPolicy where
  /-- Whether to check the cofactored or cofactorless group equation. -/
  equation : VerifyEquation
  /-- Whether to reject non-canonical `S ≥ ell25519` (mandatory in RFC 8032 Section 5.1.7). -/
  checkCanonicalS : Bool
  /-- Whether to reject small-order public keys (`8 • A = 0`). -/
  rejectSmallOrderA : Bool
  /-- Whether to reject small-order commitments (`8 • R = 0`). -/
  rejectSmallOrderR : Bool
  /-- Whether to require prime-order subgroup membership `A ∈ ed25519Subgroup`. -/
  requireSubgroupA : Bool
  /-- Whether to require prime-order subgroup membership `R ∈ ed25519Subgroup`. -/
  requireSubgroupR : Bool
  deriving DecidableEq, Repr

/-- RFC 8032 Section 5.1.7 cofactored verification policy (matches `Ed25519.verify`). -/
@[expose] def rfc8032CofactoredPolicy : VerifyPolicy :=
  { equation := .cofactored
    checkCanonicalS := true
    rejectSmallOrderA := false
    rejectSmallOrderR := false
    requireSubgroupA := false
    requireSubgroupR := false }

/-- Cofactorless RFC 8032 verification policy (`[S] B = R + [k] A`, canonical `S < ell25519`). -/
@[expose] def rfc8032CofactorlessPolicy : VerifyPolicy :=
  { equation := .cofactorless
    checkCanonicalS := true
    rejectSmallOrderA := false
    rejectSmallOrderR := false
    requireSubgroupA := false
    requireSubgroupR := false }

/-- Strict subgroup-checked verification policy (cofactorless, canonical `S < ell25519`, rejecting
small-order `A` and requiring `A, R ∈ ed25519Subgroup`). -/
@[expose] def strictSubgroupPolicy : VerifyPolicy :=
  { equation := .cofactorless
    checkCanonicalS := true
    rejectSmallOrderA := true
    rejectSmallOrderR := false
    requireSubgroupA := true
    requireSubgroupR := true }

/-- Permissive non-canonical-`S` policy (cofactored equation, omitting `S < ell25519`). -/
@[expose] def nonCanonicalSPolicy : VerifyPolicy :=
  { equation := .cofactored
    checkCanonicalS := false
    rejectSmallOrderA := false
    rejectSmallOrderR := false
    requireSubgroupA := false
    requireSubgroupR := false }

/-- Executable RFC 8032 Ed25519 verifier parameterized by `VerifyPolicy`.

In `.cofactorless` mode this reduces `k := SHA512(R ∥ A ∥ M) % ell25519` before computing
`[k] A` (matching RFC 8032's reference implementation `sha512_modq` and agreeing with unreduced
512-bit `k` whenever `A ∈ ed25519Subgroup`). -/
@[expose] def verifyWithPolicy (pol : VerifyPolicy) (pk msg sig : List Byte) : Bool :=
  if pk.length != 32 || sig.length != 64 then false
  else
    match decodePoint pk, decodePoint (sig.take 32) with
    | some A, some R =>
      let S := bytesToNatLE (sig.drop 32)
      if pol.checkCanonicalS && decide (ell25519 ≤ S) then false
      else if pol.rejectSmallOrderA && isSmallOrderPoint A then false
      else if pol.rejectSmallOrderR && isSmallOrderPoint R then false
      else if pol.requireSubgroupA && !isPrimeOrderPoint A then false
      else if pol.requireSubgroupR && !isPrimeOrderPoint R then false
      else
        let k := bytesToNatLE (SHA2.sha512Bytes (sig.take 32 ++ pk ++ msg)) % ell25519
        let Sred := S % ell25519
        match pol.equation with
        | .cofactored =>
          let lhs := extMul8 (extScalarMulBits 253 Sred extBasePoint)
          let rhs := extAdd (extMul8 (extOfAffine R))
            (extMul8 (extScalarMulBits 253 k (extOfAffine A)))
          extEq lhs rhs
        | .cofactorless =>
          let lhs := extScalarMulBits 253 Sred extBasePoint
          let rhs := extAdd (extOfAffine R) (extScalarMulBits 253 k (extOfAffine A))
          extEq lhs rhs
    | _, _ => false

/-- Cofactorless RFC 8032 Ed25519 verifier (`verifyWithPolicy rfc8032CofactorlessPolicy`). -/
@[expose] def verifyCofactorless (pk msg sig : List Byte) : Bool :=
  verifyWithPolicy rfc8032CofactorlessPolicy pk msg sig

/-- Strict subgroup-checked Ed25519 verifier (`verifyWithPolicy strictSubgroupPolicy`). -/
@[expose] def verifyStrict (pk msg sig : List Byte) : Bool :=
  verifyWithPolicy strictSubgroupPolicy pk msg sig

/-- Non-canonical-`S` cofactored verifier (`verifyWithPolicy nonCanonicalSPolicy`). -/
@[expose] def verifyNonCanonicalS (pk msg sig : List Byte) : Bool :=
  verifyWithPolicy nonCanonicalSPolicy pk msg sig

/-- `verifyWithPolicy rfc8032CofactoredPolicy` agrees identically with `Ed25519.verify` on every
input. -/
@[simp, scoped grind =] theorem verifyWithPolicy_rfc8032Cofactored_eq_verify
    (pk msg sig : List Byte) :
    verifyWithPolicy rfc8032CofactoredPolicy pk msg sig = Ed25519.verify pk msg sig := by
  unfold verifyWithPolicy Ed25519.verify rfc8032CofactoredPolicy
  split_ifs with hlen
  · rfl
  · cases decodePoint pk with
    | none => rfl
    | some A =>
      cases decodePoint (sig.take 32) with
      | none => rfl
      | some R =>
        dsimp only [Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        by_cases hS : ell25519 ≤ bytesToNatLE (sig.drop 32)
        · simp [hS]
        · have hlt : bytesToNatLE (sig.drop 32) < ell25519 := Nat.lt_of_not_ge hS
          simp [hS, Nat.mod_eq_of_lt hlt]

private lemma verifyEquation_extEq_iff (A R : Ed25519Point)
    (S k : ℕ) (hk : k < 2 ^ 253) (eqMode : VerifyEquation) :
    (match eqMode with
      | .cofactored =>
        extEq (extMul8 (extScalarMulBits 253 (S % ell25519) extBasePoint))
          (extAdd (extMul8 (extOfAffine R))
            (extMul8 (extScalarMulBits 253 k (extOfAffine A))))
      | .cofactorless =>
        extEq (extScalarMulBits 253 (S % ell25519) extBasePoint)
          (extAdd (extOfAffine R) (extScalarMulBits 253 k (extOfAffine A)))) = true ↔
    (match eqMode with
      | .cofactored => 8 • ((S % ell25519) • basePoint) = 8 • R + 8 • (k • A)
      | .cofactorless => (S % ell25519) • basePoint = R + k • A) := by
  have hSred : S % ell25519 < 2 ^ 253 :=
    lt_trans (Nat.mod_lt _ ell25519_prime.pos) ell25519_lt_two_pow_253
  cases eqMode with
  | cofactored =>
    exact extEq_iff_eq
      (extMul8_represents (extScalarMulBits_represents hSred extBasePoint_represents))
      (extAdd_represents (extMul8_represents (extOfAffine_represents R))
        (extMul8_represents (extScalarMulBits_represents hk (extOfAffine_represents A))))
  | cofactorless =>
    exact extEq_iff_eq
      (extScalarMulBits_represents hSred extBasePoint_represents)
      (extAdd_represents (extOfAffine_represents R)
        (extScalarMulBits_represents hk (extOfAffine_represents A)))

/-- Algebraic specification of `verifyWithPolicy`: characterizes acceptance in terms of decoded
points `A, R`, scalar `S`, challenge `k`, policy checks, and the group equation in `Ed25519Point`.
-/
theorem verifyWithPolicy_eq_true_iff (pol : VerifyPolicy) (pk msg sig : List Byte) :
    verifyWithPolicy pol pk msg sig = true ↔
      pk.length = 32 ∧ sig.length = 64 ∧
      ∃ A R : Ed25519Point,
        decodePoint pk = some A ∧
        decodePoint (sig.take 32) = some R ∧
        let S := bytesToNatLE (sig.drop 32)
        let k := bytesToNatLE (SHA2.sha512Bytes (sig.take 32 ++ pk ++ msg)) % ell25519
        (pol.checkCanonicalS = true → S < ell25519) ∧
        (pol.rejectSmallOrderA = true → 8 • A ≠ 0) ∧
        (pol.rejectSmallOrderR = true → 8 • R ≠ 0) ∧
        (pol.requireSubgroupA = true → A ∈ ed25519Subgroup) ∧
        (pol.requireSubgroupR = true → R ∈ ed25519Subgroup) ∧
        match pol.equation with
        | .cofactored => 8 • ((S % ell25519) • basePoint) = 8 • R + 8 • (k • A)
        | .cofactorless => (S % ell25519) • basePoint = R + k • A := by
  unfold verifyWithPolicy
  by_cases hlen : pk.length = 32 ∧ sig.length = 64
  · obtain ⟨hpk, hsig⟩ := hlen
    simp only [hpk, hsig, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      true_and]
    cases hA : decodePoint pk with
    | none => simp
    | some A =>
      cases hR : decodePoint (sig.take 32) with
      | none => simp
      | some R =>
        simp only [Option.some.injEq, exists_and_left, exists_eq_left']
        set S := bytesToNatLE (sig.drop 32)
        set k := bytesToNatLE (SHA2.sha512Bytes (sig.take 32 ++ pk ++ msg)) % ell25519
        have hk253 : k < 2 ^ 253 :=
          lt_trans (Nat.mod_lt _ ell25519_prime.pos) ell25519_lt_two_pow_253
        have heq_iff := verifyEquation_extEq_iff A R S k hk253 pol.equation
        split_ifs with h1 h2 h3 h4 h5
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
          exact iff_of_false id fun h => not_lt_of_ge h1.2 (h.1 h1.1)
        · simp only [Bool.and_eq_true, isSmallOrderPoint_eq_true_iff] at h2
          exact iff_of_false id fun h => h.2.1 h2.1 h2.2
        · simp only [Bool.and_eq_true, isSmallOrderPoint_eq_true_iff] at h3
          exact iff_of_false id fun h => h.2.2.1 h3.1 h3.2
        · simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
            isPrimeOrderPoint_eq_true_iff] at h4
          exact iff_of_false id fun h => h4.2 (h.2.2.2.1 h4.1)
        · simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
            isPrimeOrderPoint_eq_true_iff] at h5
          exact iff_of_false id fun h => h5.2 (h.2.2.2.2.1 h5.1)
        · refine heq_iff.trans ?_
          simp only [Bool.and_eq_true, decide_eq_true_eq, isSmallOrderPoint_eq_true_iff,
            Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
            isPrimeOrderPoint_eq_true_iff] at h1 h2 h3 h4 h5
          exact ⟨fun hEq => ⟨fun hc => Nat.lt_of_not_ge fun hge => h1 ⟨hc, hge⟩,
            fun hc h0 => h2 ⟨hc, h0⟩, fun hc h0 => h3 ⟨hc, h0⟩,
            fun hc => by_contra fun hnot => h4 ⟨hc, hnot⟩,
            fun hc => by_contra fun hnot => h5 ⟨hc, hnot⟩, hEq⟩,
            fun h => h.2.2.2.2.2⟩
  · have hcond : (pk.length != 32 || sig.length != 64) = true := by
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq]
      by_contra h
      push Not at h
      exact hlen h
    simp only [hcond, ↓reduceIte, Bool.false_eq_true, false_iff]
    exact fun ⟨h1, h2, _⟩ => hlen ⟨h1, h2⟩

/-- Cofactorless acceptance always implies cofactored acceptance (`verifyCofactorless → verify`). -/
theorem verify_of_verifyCofactorless {pk msg sig : List Byte}
    (h : verifyCofactorless pk msg sig = true) : Ed25519.verify pk msg sig = true := by
  rw [← verifyWithPolicy_rfc8032Cofactored_eq_verify, verifyWithPolicy_eq_true_iff]
  rw [verifyCofactorless, verifyWithPolicy_eq_true_iff] at h
  obtain ⟨hpk, hsig, A, R, hA, hR, hS, _, _, _, _, hEq⟩ := h
  refine ⟨hpk, hsig, A, R, hA, hR, hS, by simp [rfc8032CofactoredPolicy],
    by simp [rfc8032CofactoredPolicy], by simp [rfc8032CofactoredPolicy],
    by simp [rfc8032CofactoredPolicy], ?_⟩
  change 8 • _ = 8 • R + 8 • _
  rw [← smul_add]
  exact congrArg (8 • ·) hEq

/-- Strict subgroup-checked acceptance implies cofactorless acceptance. -/
theorem verifyCofactorless_of_verifyStrict {pk msg sig : List Byte}
    (h : verifyStrict pk msg sig = true) : verifyCofactorless pk msg sig = true := by
  rw [verifyCofactorless, verifyWithPolicy_eq_true_iff]
  rw [verifyStrict, verifyWithPolicy_eq_true_iff] at h
  obtain ⟨hpk, hsig, A, R, hA, hR, hS, _, _, _, _, hEq⟩ := h
  exact ⟨hpk, hsig, A, R, hA, hR, hS, by simp [rfc8032CofactorlessPolicy],
    by simp [rfc8032CofactorlessPolicy], by simp [rfc8032CofactorlessPolicy],
    by simp [rfc8032CofactorlessPolicy], hEq⟩

/-- On prime-order points `A, R ∈ ed25519Subgroup`, cofactored `Ed25519.verify` and cofactorless
`verifyCofactorless` are strictly equivalent. -/
theorem verifyCofactored_iff_verifyCofactorless_of_subgroup {pk msg sig : List Byte}
    {A R : Ed25519Point} (hA : decodePoint pk = some A) (hR : decodePoint (sig.take 32) = some R)
    (hAsub : A ∈ ed25519Subgroup) (hRsub : R ∈ ed25519Subgroup) :
    Ed25519.verify pk msg sig = true ↔ verifyCofactorless pk msg sig = true := by
  constructor
  · intro h
    rw [← verifyWithPolicy_rfc8032Cofactored_eq_verify, verifyWithPolicy_eq_true_iff] at h
    rw [verifyCofactorless, verifyWithPolicy_eq_true_iff]
    obtain ⟨hpk, hsig, A', R', hA', hR', hS, _, _, _, _, hEq⟩ := h
    have hAA : A' = A := Option.some.inj (hA'.symm.trans hA)
    have hRR : R' = R := Option.some.inj (hR'.symm.trans hR)
    rw [hAA, hRR] at hEq
    refine ⟨hpk, hsig, A, R, hA, hR, hS, by simp [rfc8032CofactorlessPolicy],
      by simp [rfc8032CofactorlessPolicy], by simp [rfc8032CofactorlessPolicy],
      by simp [rfc8032CofactorlessPolicy], ?_⟩
    set S := bytesToNatLE (sig.drop 32)
    set k := bytesToNatLE (SHA2.sha512Bytes (sig.take 32 ++ pk ++ msg)) % ell25519
    have hL : (S % ell25519) • basePoint ∈ ed25519Subgroup :=
      AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples basePoint) _
    have hR' : R + k • A ∈ ed25519Subgroup :=
      AddSubgroup.add_mem _ hRsub (AddSubgroup.nsmul_mem _ hAsub _)
    refine (eight_smul_eq_iff_of_mem_subgroup hL hR').mp ?_
    simpa only [rfc8032CofactoredPolicy, smul_add] using hEq
  · exact verify_of_verifyCofactorless

/-- Encode an extended twisted Edwards point to 32 bytes (RFC 8032 Section 5.1.2). -/
@[expose] def encodeExtPoint (E : ExtPoint) : List Byte :=
  let zInv := fpInv E.Z
  let x := fpMul E.X zInv
  let y := fpMul E.Y zInv
  natToBytesLE 32 (y + (x % 2) * 2 ^ 255)

/-- `encodeExtPoint` always produces 32 bytes. -/
@[simp, scoped grind =] theorem length_encodeExtPoint (E : ExtPoint) :
    (encodeExtPoint E).length = 32 := by
  simp [encodeExtPoint, length_natToBytesLE]

/-- `encodeExtPoint E` equals `encodePoint P` whenever `E.Represents P`. -/
theorem encodeExtPoint_eq_encodePoint {E : ExtPoint} {P : Ed25519Point} (h : E.Represents P) :
    encodeExtPoint E = encodePoint P := by
  rcases h with ⟨hZ, hX, hY, _⟩
  have hcoord : ∀ {n : ℕ} {a : Fp25519}, (n : Fp25519) = a * (E.Z : Fp25519) →
      fpMul n (fpInv E.Z) = a.val := by
    intro n a hn
    have hcast : ((fpMul n (fpInv E.Z) : ℕ) : Fp25519) = a := by
      simp [hn, mul_inv_cancel_right₀ hZ]
    have := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast, Nat.mod_eq_of_lt (fpMul_lt _ _)] at this
  unfold encodeExtPoint encodePoint
  dsimp only
  rw [hcoord hX, hcoord hY]

/-- Helper showing that `Ed25519.keygen sk` equals `encodePoint (s • basePoint)`. -/
private lemma keygen_eq_encodePoint (sk : List Byte) :
    Ed25519.keygen sk =
      encodePoint (clampScalar (bytesToNatLE ((SHA2.sha512Bytes sk).take 32)) • basePoint) :=
  encodeExtPoint_eq_encodePoint
    (extScalarMulBits_represents (clampScalar_lt_two_pow_255 _) extBasePoint_represents)

/-- Every honest `Ed25519.sign` signature passes cofactorless verification `verifyCofactorless`. -/
theorem verifyCofactorless_sign (sk msg : List Byte) :
    verifyCofactorless (Ed25519.keygen sk) msg (Ed25519.sign sk msg) = true := by
  have hpk := keygen_eq_encodePoint sk
  set h := SHA2.sha512Bytes sk
  set s := clampScalar (bytesToNatLE (h.take 32))
  set r := bytesToNatLE (SHA2.sha512Bytes (h.drop 32 ++ msg)) % ell25519
  have hr_lt : r < 2 ^ 253 := lt_trans (Nat.mod_lt _ ell25519_prime.pos) ell25519_lt_two_pow_253
  have hRenc : encodeExtPoint (extScalarMulBits 253 r extBasePoint) =
      encodePoint (r • basePoint) :=
    encodeExtPoint_eq_encodePoint (extScalarMulBits_represents hr_lt extBasePoint_represents)
  have hsig_take : (Ed25519.sign sk msg).take 32 = encodePoint (r • basePoint) := by
    unfold Ed25519.sign
    dsimp only
    change (encodeExtPoint (extScalarMulBits 253 r extBasePoint) ++ _).take 32 = _
    rw [hRenc, List.take_left' (length_encodePoint _)]
  exact (verifyCofactored_iff_verifyCofactorless_of_subgroup
    (hpk ▸ decodePoint_encodePoint (s • basePoint))
    (hsig_take ▸ decodePoint_encodePoint (r • basePoint))
    (AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples basePoint) s)
    (AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples basePoint) r)).mp
    (Ed25519.verify_sign sk msg)

/-- Every RFC 8032 clamped scalar produces a nonzero public key `clampScalar k • basePoint ≠ 0`
because `8 ∣ clampScalar k`, `2 ^ 254 ≤ clampScalar k < 2 ^ 255 < 8 * ell25519`, and
`Nat.Coprime 8 ell25519`. -/
theorem clampScalar_smul_basePoint_ne_zero (k : ℕ) : clampScalar k • basePoint ≠ 0 := by
  intro h0
  have hord : addOrderOf basePoint = ell25519 :=
    addOrderOf_eq_prime ell25519_smul_basePoint basePoint_ne_zero
  have hdvdL : ell25519 ∣ clampScalar k := by
    rw [← hord]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr h0
  have hcop : Nat.Coprime 8 ell25519 := by decide
  have hdvd8L : 8 * ell25519 ∣ clampScalar k :=
    hcop.mul_dvd_of_dvd_of_dvd (clampScalar_dvd_eight k) hdvdL
  have hpos : 0 < clampScalar k := lt_of_lt_of_le (by positivity) (two_pow_254_le_clampScalar k)
  have hle : 8 * ell25519 ≤ clampScalar k := Nat.le_of_dvd hpos hdvd8L
  have hlt : clampScalar k < 2 ^ 255 := clampScalar_lt_two_pow_255 k
  have hbound : 2 ^ 255 < 8 * ell25519 := by decide
  omega

/-- Every honest `Ed25519.sign` signature unconditionally passes strict subgroup verification
`verifyStrict`. -/
theorem verifyStrict_sign (sk msg : List Byte) :
    verifyStrict (Ed25519.keygen sk) msg (Ed25519.sign sk msg) = true := by
  have hc := verifyCofactorless_sign sk msg
  rw [verifyCofactorless, verifyWithPolicy_eq_true_iff] at hc
  rw [verifyStrict, verifyWithPolicy_eq_true_iff]
  obtain ⟨hpk, hsig, A, R, hA, hR, hS, _, _, _, _, hEq⟩ := hc
  have hA_eq : A = clampScalar (bytesToNatLE ((SHA2.sha512Bytes sk).take 32)) • basePoint := by
    rw [keygen_eq_encodePoint, decodePoint_encodePoint] at hA
    exact (Option.some.inj hA).symm
  have hAsub : A ∈ ed25519Subgroup :=
    hA_eq ▸ AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples basePoint) _
  have hA8 : 8 • A ≠ 0 := by
    intro h8
    exact clampScalar_smul_basePoint_ne_zero _
      (hA_eq ▸ (eight_smul_eq_iff_of_mem_subgroup hAsub (AddSubgroup.zero_mem _)).mp
        (by simpa using h8))
  set S := bytesToNatLE ((Ed25519.sign sk msg).drop 32)
  set k := bytesToNatLE (SHA2.sha512Bytes
    ((Ed25519.sign sk msg).take 32 ++ Ed25519.keygen sk ++ msg)) % ell25519
  have hRsub : R ∈ ed25519Subgroup := by
    have hR_eq : R = (S % ell25519) • basePoint - k • A := eq_sub_of_add_eq hEq.symm
    rw [hR_eq]
    exact AddSubgroup.sub_mem _
      (AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples basePoint) _)
      (AddSubgroup.nsmul_mem _ hAsub _)
  exact ⟨hpk, hsig, A, R, hA, hR, hS, fun _ => hA8, by simp [strictSubgroupPolicy],
    fun _ => hAsub, fun _ => hRsub, hEq⟩

/-! ### 4. Defensive Counterexamples: Cofactor Divergence, Non-Canonical `S`, and Small-Order -/

/-- Construct a canonical 64-byte signature `(encodePoint (r • B + T), S)` with a torsion-perturbed
commitment `R' = r • B + T` for a secret key `sk`, message `msg`, and torsion offset `T`. -/
@[expose] def torsionPerturbedSig (sk msg : List Byte) (r : ℕ) (T : Ed25519Point) : List Byte :=
  let s := clampScalar (bytesToNatLE ((SHA2.sha512Bytes sk).take 32))
  let pk := Ed25519.keygen sk
  let R' := r • basePoint + T
  let Renc := encodePoint R'
  let k := bytesToNatLE (SHA2.sha512Bytes (Renc ++ pk ++ msg)) % ell25519
  let S := (r + k * s) % ell25519
  Renc ++ natToBytesLE 32 S

/-- `torsionPerturbedSig` always has length `64`. -/
@[simp, scoped grind =] theorem length_torsionPerturbedSig (sk msg : List Byte) (r : ℕ)
    (T : Ed25519Point) : (torsionPerturbedSig sk msg r T).length = 64 := by
  simp [torsionPerturbedSig, List.length_append, length_encodePoint, length_natToBytesLE]

/-- **Defensive Counterexample 1a (Cofactored vs. Cofactorless Consensus Split via Torsion `R`):**
for EVERY honest key `sk`, EVERY message `msg`, EVERY nonce `r`, and EVERY nonzero `8`-torsion
point `T` (such as `order2Point`, `order4Point`, or `order8Point`), `torsionPerturbedSig sk msg r T`
is a canonical 64-byte signature (with `S < ell25519`) that **passes** RFC 8032 cofactored
verification (`Ed25519.verify = true`) while **failing** cofactorless verification
(`verifyCofactorless = false`) — formalizing the Chalkias–Garillot–Nikolaenko consensus-split
divergence witness. -/
theorem cofactored_accepts_cofactorless_rejects_of_torsion_R (sk msg : List Byte) (r : ℕ)
    {T : Ed25519Point} (hT8 : 8 • T = 0) (hTne : T ≠ 0) :
    Ed25519.verify (Ed25519.keygen sk) msg (torsionPerturbedSig sk msg r T) = true ∧
      verifyCofactorless (Ed25519.keygen sk) msg (torsionPerturbedSig sk msg r T) = false := by
  set s := clampScalar (bytesToNatLE ((SHA2.sha512Bytes sk).take 32))
  set A : Ed25519Point := s • basePoint
  set R' : Ed25519Point := r • basePoint + T
  set pk := Ed25519.keygen sk
  set k := bytesToNatLE (SHA2.sha512Bytes (encodePoint R' ++ pk ++ msg)) % ell25519
  set S := (r + k * s) % ell25519
  have hpk_enc : pk = encodePoint A := keygen_eq_encodePoint sk
  have hsig_take : (torsionPerturbedSig sk msg r T).take 32 = encodePoint R' := by
    unfold torsionPerturbedSig
    dsimp only
    rw [List.take_left' (length_encodePoint R')]
  have hS_lt : S < ell25519 := Nat.mod_lt _ ell25519_prime.pos
  have hS_lt256 : S < 256 ^ 32 := lt_trans (lt_trans hS_lt ell25519_lt_two_pow_253) (by decide)
  have hsig_drop : bytesToNatLE ((torsionPerturbedSig sk msg r T).drop 32) = S := by
    unfold torsionPerturbedSig
    dsimp only
    rw [List.drop_left' (length_encodePoint R'), bytesToNatLE_natToBytesLE,
      Nat.mod_eq_of_lt hS_lt256]
  have hS_base : S • basePoint = r • basePoint + k • A := by
    have hdiv := Nat.div_add_mod (r + k * s) ell25519
    calc S • basePoint
        = (ell25519 * ((r + k * s) / ell25519)) • basePoint + S • basePoint := by
            rw [mul_nsmul, ell25519_smul_basePoint, smul_zero, zero_add]
      _ = (ell25519 * ((r + k * s) / ell25519) + S) • basePoint := (add_nsmul _ _ _).symm
      _ = (r + k * s) • basePoint := by rw [hdiv]
      _ = r • basePoint + k • A := by rw [add_nsmul, mul_nsmul']
  constructor
  · rw [← verifyWithPolicy_rfc8032Cofactored_eq_verify, verifyWithPolicy_eq_true_iff]
    refine ⟨length_keygen sk, length_torsionPerturbedSig sk msg r T, A, R',
      hpk_enc ▸ decodePoint_encodePoint A, hsig_take ▸ decodePoint_encodePoint R',
      fun _ => by rwa [hsig_drop], by simp [rfc8032CofactoredPolicy],
      by simp [rfc8032CofactoredPolicy], by simp [rfc8032CofactoredPolicy],
      by simp [rfc8032CofactoredPolicy], ?_⟩
    change 8 • ((bytesToNatLE ((torsionPerturbedSig sk msg r T).drop 32) % ell25519) • basePoint) =
      8 • R' + 8 • ((bytesToNatLE (SHA2.sha512Bytes
        ((torsionPerturbedSig sk msg r T).take 32 ++ pk ++ msg)) % ell25519) • A)
    rw [hsig_drop, hsig_take, Nat.mod_eq_of_lt hS_lt, hS_base, smul_add, smul_add, hT8, add_zero]
  · rw [Bool.eq_false_iff]
    intro hcf
    rw [verifyCofactorless, verifyWithPolicy_eq_true_iff] at hcf
    obtain ⟨_, _, A₁, R₁, hA₁, hR₁, _, _, _, _, _, hEq⟩ := hcf
    rw [hpk_enc, decodePoint_encodePoint] at hA₁
    rw [hsig_take, decodePoint_encodePoint] at hR₁
    obtain rfl : A₁ = A := (Option.some.inj hA₁).symm
    obtain rfl : R₁ = R' := (Option.some.inj hR₁).symm
    change (bytesToNatLE ((torsionPerturbedSig sk msg r T).drop 32) % ell25519) • basePoint =
      R' + (bytesToNatLE (SHA2.sha512Bytes
        ((torsionPerturbedSig sk msg r T).take 32 ++ pk ++ msg)) % ell25519) • A at hEq
    rw [hsig_drop, hsig_take, Nat.mod_eq_of_lt hS_lt, hS_base] at hEq
    change r • basePoint + k • A = R' + k • A at hEq
    have hT0 : T = 0 := by
      have hsub := congrArg (fun X => X - (r • basePoint + k • A)) hEq
      rw [sub_self] at hsub
      calc T = r • basePoint + T + k • A - (r • basePoint + k • A) := by abel
        _ = 0 := hsub.symm
    exact hTne hT0

/-- **Defensive Counterexample 1b (Cofactored vs. Cofactorless Divergence via Torsion-Perturbed
Public Key `A'`):** adding `order2Point` to an honest public key `A = s • basePoint` produces a
valid 32-byte public key `pk' = encodePoint (A + order2Point)` such that for any `(r, msg)` whose
challenge `k` is odd, the canonical signature
`(encodePoint (r • basePoint), (r + k * s) % ell25519)` **passes** cofactored `Ed25519.verify`
while **failing** `verifyCofactorless`. -/
theorem cofactored_accepts_cofactorless_rejects_of_torsion_A (sk msg : List Byte) (r : ℕ)
    (hodd :
      let s := clampScalar (bytesToNatLE ((SHA2.sha512Bytes sk).take 32))
      let pk' := encodePoint (s • basePoint + order2Point)
      let Renc := encodePoint (r • basePoint)
      (bytesToNatLE (SHA2.sha512Bytes (Renc ++ pk' ++ msg)) % ell25519) % 2 = 1) :
    let s := clampScalar (bytesToNatLE ((SHA2.sha512Bytes sk).take 32))
    let pk' := encodePoint (s • basePoint + order2Point)
    let Renc := encodePoint (r • basePoint)
    let k := bytesToNatLE (SHA2.sha512Bytes (Renc ++ pk' ++ msg)) % ell25519
    let sig := Renc ++ natToBytesLE 32 ((r + k * s) % ell25519)
    Ed25519.verify pk' msg sig = true ∧ verifyCofactorless pk' msg sig = false := by
  intro s pk' Renc k sig
  set A : Ed25519Point := s • basePoint
  set A' : Ed25519Point := A + order2Point
  set R : Ed25519Point := r • basePoint
  set S := (r + k * s) % ell25519
  have hS_lt : S < ell25519 := Nat.mod_lt _ ell25519_prime.pos
  have hS_lt256 : S < 256 ^ 32 := lt_trans (lt_trans hS_lt ell25519_lt_two_pow_253) (by decide)
  have hsig_len : sig.length = 64 := by simp [sig, Renc, length_encodePoint, length_natToBytesLE]
  have hsig_take : sig.take 32 = Renc := by
    exact List.take_left' (length_encodePoint R)
  have hsig_drop : bytesToNatLE (sig.drop 32) = S := by
    rw [show sig.drop 32 = natToBytesLE 32 S from List.drop_left' (length_encodePoint R),
      bytesToNatLE_natToBytesLE, Nat.mod_eq_of_lt hS_lt256]
  have hS_base : S • basePoint = R + k • A := by
    have hdiv := Nat.div_add_mod (r + k * s) ell25519
    calc S • basePoint
        = (ell25519 * ((r + k * s) / ell25519)) • basePoint + S • basePoint := by
            rw [mul_nsmul, ell25519_smul_basePoint, smul_zero, zero_add]
      _ = (ell25519 * ((r + k * s) / ell25519) + S) • basePoint := (add_nsmul _ _ _).symm
      _ = (r + k * s) • basePoint := by rw [hdiv]
      _ = R + k • A := by rw [add_nsmul, mul_nsmul']
  have hk_t2 : k • order2Point = order2Point := by
    have hdiv := Nat.div_add_mod k 2
    calc k • order2Point
        = (2 * (k / 2) + k % 2) • order2Point := by rw [hdiv]
      _ = (k / 2) • (2 • order2Point) + (k % 2) • order2Point := by
            rw [add_nsmul, mul_comm 2 (k / 2), mul_nsmul']
      _ = order2Point := by rw [two_smul_order2Point, smul_zero, zero_add, hodd, one_nsmul]
  constructor
  · rw [← verifyWithPolicy_rfc8032Cofactored_eq_verify, verifyWithPolicy_eq_true_iff]
    refine ⟨length_encodePoint A', hsig_len, A', R, decodePoint_encodePoint A',
      hsig_take ▸ decodePoint_encodePoint R, fun _ => by rwa [hsig_drop],
      by simp [rfc8032CofactoredPolicy], by simp [rfc8032CofactoredPolicy],
      by simp [rfc8032CofactoredPolicy], by simp [rfc8032CofactoredPolicy], ?_⟩
    change 8 • ((bytesToNatLE (sig.drop 32) % ell25519) • basePoint) =
      8 • R + 8 • ((bytesToNatLE (SHA2.sha512Bytes (sig.take 32 ++ pk' ++ msg)) % ell25519) • A')
    rw [hsig_drop, hsig_take, Nat.mod_eq_of_lt hS_lt, hS_base, smul_add, smul_add, smul_add,
      hk_t2, eight_smul_order2Point, add_zero]
  · rw [Bool.eq_false_iff]
    intro hcf
    rw [verifyCofactorless, verifyWithPolicy_eq_true_iff] at hcf
    obtain ⟨_, _, A₁, R₁, hA₁, hR₁, _, _, _, _, _, hEq⟩ := hcf
    rw [decodePoint_encodePoint] at hA₁
    rw [hsig_take, decodePoint_encodePoint] at hR₁
    obtain rfl : A₁ = A' := (Option.some.inj hA₁).symm
    obtain rfl : R₁ = R := (Option.some.inj hR₁).symm
    change (bytesToNatLE (sig.drop 32) % ell25519) • basePoint =
      R + (bytesToNatLE (SHA2.sha512Bytes (sig.take 32 ++ pk' ++ msg)) % ell25519) • A' at hEq
    rw [hsig_drop, hsig_take, Nat.mod_eq_of_lt hS_lt, hS_base, smul_add, hk_t2, ← add_assoc] at hEq
    change R + k • A = R + k • A + order2Point at hEq
    have hsub := congrArg (fun X => X - (R + k • A)) hEq
    have h0 : (0 : Ed25519Point) = order2Point := by
      simpa only [sub_self, add_sub_cancel_left] using hsub
    exact order2Point_ne_zero h0.symm

/-- **Defensive Counterexample 1c (Non-Canonical `S` Breaks SUF-CMA):** omitting the `S < ell25519`
canonicality check (`verifyNonCanonicalS`) allows ANY third party (with zero knowledge of `sk`) to
malleate ANY valid signature `sig = R || S` into a **distinct** 64-byte signature
`sig' = R || (S + ell25519)` that also verifies under `verifyNonCanonicalS` on the exact same
`(pk, msg)`. -/
theorem nonCanonical_S_malleability {pk msg sig : List Byte}
    (hvalid : Ed25519.verify pk msg sig = true) :
    let S := bytesToNatLE (sig.drop 32)
    let sig' := sig.take 32 ++ natToBytesLE 32 (S + ell25519)
    sig' ≠ sig ∧ verifyNonCanonicalS pk msg sig' = true := by
  intro S sig'
  rw [← verifyWithPolicy_rfc8032Cofactored_eq_verify, verifyWithPolicy_eq_true_iff] at hvalid
  obtain ⟨hpk, hsig, A, R, hA, hR, hS_lt_fn, _, _, _, _, hEq⟩ := hvalid
  have hS_lt : S < ell25519 := hS_lt_fn rfl
  have hS_plus_lt : S + ell25519 < 256 ^ 32 := by
    have h2L : 2 * ell25519 < 256 ^ 32 := by decide
    omega
  have hlen_take : (sig.take 32).length = 32 := by simp [hsig]
  have hsig'_len : sig'.length = 64 := by simp [sig', hlen_take, length_natToBytesLE]
  have hsig'_take : sig'.take 32 = sig.take 32 := List.take_left' hlen_take
  have hsig'_drop : bytesToNatLE (sig'.drop 32) = S + ell25519 := by
    rw [List.drop_left' hlen_take, bytesToNatLE_natToBytesLE, Nat.mod_eq_of_lt hS_plus_lt]
  constructor
  · intro heq
    have hdrop := congrArg (fun bs => bytesToNatLE (bs.drop 32)) heq
    rw [hsig'_drop] at hdrop
    have : ell25519 = 0 := by omega
    exact ell25519_prime.ne_zero this
  · rw [verifyNonCanonicalS, verifyWithPolicy_eq_true_iff]
    refine ⟨hpk, hsig'_len, A, R, hA, hsig'_take ▸ hR, by simp [nonCanonicalSPolicy],
      by simp [nonCanonicalSPolicy], by simp [nonCanonicalSPolicy],
      by simp [nonCanonicalSPolicy], by simp [nonCanonicalSPolicy], ?_⟩
    change 8 • ((bytesToNatLE (sig'.drop 32) % ell25519) • basePoint) =
      8 • R + 8 • ((bytesToNatLE (SHA2.sha512Bytes (sig'.take 32 ++ pk ++ msg)) % ell25519) • A)
    rw [hsig'_drop, hsig'_take, Nat.add_mod_right]
    exact hEq

/-- **Defensive Counterexample 1d (Small-Order Public Keys Break MBS and Malicious-Key CEO/DEO):**
under unguarded RFC 8032 cofactored verification (`Ed25519.verify`), ANY small-order public key `A`
(`8 • A = 0`) and small-order commitment `R` (`8 • R = 0`) with `S = 0` verify on **EVERY**
message `msg` (requires maliciously chosen `A` outside `Ed25519.keygen`'s image; standard
honest-`pk₁` CEO/DEO is unaffected). -/
theorem smallOrder_key_verifies_every_message {A R : Ed25519Point}
    (hA8 : 8 • A = 0) (hR8 : 8 • R = 0) (msg : List Byte) :
    Ed25519.verify (encodePoint A) msg (encodePoint R ++ natToBytesLE 32 0) = true := by
  rw [← verifyWithPolicy_rfc8032Cofactored_eq_verify, verifyWithPolicy_eq_true_iff]
  have hsig_len : (encodePoint R ++ natToBytesLE 32 0).length = 64 := by
    simp [length_encodePoint, length_natToBytesLE]
  have hsig_take : (encodePoint R ++ natToBytesLE 32 0).take 32 = encodePoint R :=
    List.take_left' (length_encodePoint R)
  have hsig_drop : bytesToNatLE ((encodePoint R ++ natToBytesLE 32 0).drop 32) = 0 := by
    rw [List.drop_left' (length_encodePoint R), bytesToNatLE_natToBytesLE, Nat.zero_mod]
  refine ⟨length_encodePoint A, hsig_len, A, R, decodePoint_encodePoint A,
    hsig_take ▸ decodePoint_encodePoint R, fun _ => by rw [hsig_drop]; exact ell25519_prime.pos,
    by simp [rfc8032CofactoredPolicy], by simp [rfc8032CofactoredPolicy],
    by simp [rfc8032CofactoredPolicy], by simp [rfc8032CofactoredPolicy], ?_⟩
  change 8 • ((bytesToNatLE ((encodePoint R ++ natToBytesLE 32 0).drop 32) % ell25519) •
      basePoint) =
    8 • R + 8 • ((bytesToNatLE (SHA2.sha512Bytes
      ((encodePoint R ++ natToBytesLE 32 0).take 32 ++ encodePoint A ++ msg)) % ell25519) • A)
  rw [hsig_drop, Nat.zero_mod, zero_smul, smul_zero, hR8, zero_add, ← mul_nsmul', mul_comm 8,
    mul_nsmul', hA8, smul_zero]

/-- Explicit MBS and malicious-key (both-keys-adversarial) CEO/DEO failure witness for unguarded
cofactored `Ed25519.verify`: distinct small-order public keys `encodePoint 0 ≠
encodePoint order2Point` (both outside `Ed25519.keygen`'s image, unlike standard honest-`pk₁`
CEO/DEO) accept `encodePoint 0 ++ natToBytesLE 32 0` on any messages `msg₁, msg₂`. -/
theorem smallOrder_key_breaks_mbs_and_maliciousKey_eo (msg₁ msg₂ : List Byte) :
    let pk₁ := encodePoint (0 : Ed25519Point)
    let pk₂ := encodePoint order2Point
    let sig := encodePoint (0 : Ed25519Point) ++ natToBytesLE 32 0
    pk₁ ≠ pk₂ ∧
      Ed25519.verify pk₁ msg₁ sig = true ∧
      Ed25519.verify pk₁ msg₂ sig = true ∧
      Ed25519.verify pk₂ msg₁ sig = true ∧
      Ed25519.verify pk₂ msg₂ sig = true := by
  refine ⟨fun h => order2Point_ne_zero ?_,
    smallOrder_key_verifies_every_message (smul_zero 8) (smul_zero 8) msg₁,
    smallOrder_key_verifies_every_message (smul_zero 8) (smul_zero 8) msg₂,
    smallOrder_key_verifies_every_message eight_smul_order2Point (smul_zero 8) msg₁,
    smallOrder_key_verifies_every_message eight_smul_order2Point (smul_zero 8) msg₂⟩
  have hdec := congrArg decodePoint h
  rw [decodePoint_encodePoint, decodePoint_encodePoint] at hdec
  exact (Option.some.inj hdec).symm

/-- Every honest `Ed25519.keygen sk` public key is distinct from any small-order point encoding
`encodePoint T` (`8 • T = 0`), confirming that small-order cross-key collisions require maliciously
chosen keys rather than breaking standard honest-`pk₁` CEO/DEO. -/
theorem keygen_ne_encodePoint_of_smallOrder (sk : List Byte) {T : Ed25519Point}
    (hT8 : 8 • T = 0) : Ed25519.keygen sk ≠ encodePoint T := by
  intro hEq
  have hv := verifyStrict_sign sk []
  rw [hEq, verifyStrict, verifyWithPolicy_eq_true_iff] at hv
  obtain ⟨_, _, A, _, hA, _, _, hNoSmall, _, _, _, _⟩ := hv
  rw [decodePoint_encodePoint] at hA
  exact hNoSmall rfl ((Option.some.inj hA).symm ▸ hT8)

end Cslib.Crypto.Protocols.EdDSABUFF
