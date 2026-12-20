/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Data/ZMod/Units.lean` for the unit CRT and squares,
-- `Mathlib/FieldTheory/Finite/Basic.lean` for the square count)

public import CslibFrontier.Init
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.Parity
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Units
public import Mathlib.RingTheory.IntegralDomain
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# The Chinese remainder theorem on units, and squares modulo a prime

For coprime `p` and `q`, the Chinese remainder isomorphism `ZMod (p * q) ≃+* ZMod p × ZMod q`
restricts to the unit groups. A unit modulo `p * q` is a square exactly when both of its
components are, and half of the units modulo an odd prime are squares. These facts underlie the
quadratic residuosity assumption and Goldwasser–Micali decryption ([KatzLindell2020],
Section 15.4).

## Main definitions

* `Cslib.ForMathlib.ZMod.unitsChineseRemainder`: `(ZMod (p * q))ˣ ≃* (ZMod p)ˣ × (ZMod q)ˣ` for
  coprime `p`, `q`.

## Main results

* `Cslib.ForMathlib.ZMod.coe_unitsChineseRemainder_fst`,
  `Cslib.ForMathlib.ZMod.coe_unitsChineseRemainder_snd`: the components are the images under the
  Chinese remainder isomorphism.
* `Cslib.ForMathlib.ZMod.units_pow_eq_one_of_sub_one_dvd`: a unit modulo a product `p * q` of
  distinct primes is killed by every common multiple of `p - 1` and `q - 1`.
* `Cslib.ForMathlib.ZMod.units_pow_div_eq_one_of_dvd_sub_one`: in particular, if `d` divides both
  `p - 1` and `q - 1`, such a unit is killed by `(p - 1) * (q - 1) / d`.
* `Cslib.ForMathlib.ZMod.isSquare_iff_unitsChineseRemainder`: a unit modulo `p * q` is a square iff
  both components are.
* `Cslib.ForMathlib.ZMod.two_mul_card_squares_units`,
  `Cslib.ForMathlib.ZMod.card_nonsquares_units`: an odd prime `p` has as many square units as
  nonsquare units, `(p - 1) / 2` of each.
* `Cslib.ForMathlib.ZMod.isSquare_mul_of_not_isSquare_units`: the product of two nonsquare units
  modulo a prime is a square.

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020],
  Section 15.4.
-/

public section

namespace Cslib.ForMathlib.ZMod

open _root_.ZMod

/-- The Chinese remainder theorem on unit groups: `(ZMod (p * q))ˣ ≃* (ZMod p)ˣ × (ZMod q)ˣ` for
coprime `p` and `q`. -/
@[expose] def unitsChineseRemainder {p q : ℕ} (h : p.Coprime q) :
    (ZMod (p * q))ˣ ≃* (ZMod p)ˣ × (ZMod q)ˣ :=
  (Units.mapEquiv (chineseRemainder h).toMulEquiv).trans MulEquiv.prodUnits

/-- The first component of `unitsChineseRemainder h u` is the first component of the Chinese
remainder image of `u`. -/
theorem coe_unitsChineseRemainder_fst {p q : ℕ} (h : p.Coprime q) (u : (ZMod (p * q))ˣ) :
    ((unitsChineseRemainder h u).1 : ZMod p) = (chineseRemainder h (u : ZMod (p * q))).1 :=
  rfl

/-- The second component of `unitsChineseRemainder h u` is the second component of the Chinese
remainder image of `u`. -/
theorem coe_unitsChineseRemainder_snd {p q : ℕ} (h : p.Coprime q) (u : (ZMod (p * q))ˣ) :
    ((unitsChineseRemainder h u).2 : ZMod q) = (chineseRemainder h (u : ZMod (p * q))).2 :=
  rfl

/-- Casting the canonical natural-number representative `u.val.val` to `ZMod p` gives the first
component of `unitsChineseRemainder h u`. -/
theorem natCast_val_eq_unitsChineseRemainder_fst {p q : ℕ} [NeZero p] [NeZero q]
    (h : p.Coprime q) (u : (ZMod (p * q))ˣ) :
    ((u.val.val : ℕ) : ZMod p) = ((unitsChineseRemainder h u).1 : ZMod p) := by
  have hcast := congrArg Prod.fst (map_natCast (chineseRemainder h) u.val.val)
  rw [ZMod.natCast_zmod_val, Prod.fst_natCast] at hcast
  exact hcast.symm

/-- Casting the canonical natural-number representative `u.val.val` to `ZMod q` gives the second
component of `unitsChineseRemainder h u`. -/
theorem natCast_val_eq_unitsChineseRemainder_snd {p q : ℕ} [NeZero p] [NeZero q]
    (h : p.Coprime q) (u : (ZMod (p * q))ˣ) :
    ((u.val.val : ℕ) : ZMod q) = ((unitsChineseRemainder h u).2 : ZMod q) := by
  have hcast := congrArg Prod.snd (map_natCast (chineseRemainder h) u.val.val)
  rw [ZMod.natCast_zmod_val, Prod.snd_natCast] at hcast
  exact hcast.symm

/-- A unit modulo a product `p * q` of distinct primes is killed by every common multiple `e` of
`p - 1` and `q - 1`: both Chinese remainder components of `u ^ e` are `1` by Fermat's little
theorem. -/
theorem units_pow_eq_one_of_sub_one_dvd {p q e : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpe : p - 1 ∣ e) (hqe : q - 1 ∣ e) (u : (ZMod (p * q))ˣ) : u ^ e = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨a, rfl⟩ := hpe
  obtain ⟨b, hb⟩ := hqe
  apply (unitsChineseRemainder ((Nat.coprime_primes hp hq).mpr hpq)).injective
  rw [map_pow, map_one]
  refine Prod.ext ?_ ?_
  · rw [Prod.pow_fst, Prod.fst_one, pow_mul, units_pow_card_sub_one_eq_one, one_pow]
  · rw [Prod.pow_snd, Prod.snd_one, hb, pow_mul, units_pow_card_sub_one_eq_one, one_pow]

/-- If `d` divides both `p - 1` and `q - 1` for distinct primes `p` and `q`, then every unit
modulo `p * q` is killed by `(p - 1) * (q - 1) / d`: the unit group has order
`(p - 1) * (q - 1)`, and a common divisor of the two factors can be removed from the exponent. -/
theorem units_pow_div_eq_one_of_dvd_sub_one {p q d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hdp : d ∣ p - 1) (hdq : d ∣ q - 1) (u : (ZMod (p * q))ˣ) :
    u ^ ((p - 1) * (q - 1) / d) = 1 :=
  units_pow_eq_one_of_sub_one_dvd hp hq hpq ⟨(q - 1) / d, Nat.mul_div_assoc _ hdq⟩
    ⟨(p - 1) / d, by rw [← Nat.div_mul_right_comm hdp, mul_comm]⟩ u

/-- A unit modulo `p * q` is a square iff both of its Chinese remainder components are. -/
theorem isSquare_iff_unitsChineseRemainder {p q : ℕ} (h : p.Coprime q) (u : (ZMod (p * q))ˣ) :
    IsSquare u ↔
      IsSquare (unitsChineseRemainder h u).1 ∧ IsSquare (unitsChineseRemainder h u).2 := by
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨⟨(unitsChineseRemainder h r).1, congrArg Prod.fst (map_mul _ r r)⟩,
      ⟨(unitsChineseRemainder h r).2, congrArg Prod.snd (map_mul _ r r)⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨(unitsChineseRemainder h).symm (a, b), (unitsChineseRemainder h).injective ?_⟩
    rw [map_mul, MulEquiv.apply_symm_apply]
    exact Prod.ext ha hb

/-- Half of the units modulo an odd prime are squares. -/
theorem two_mul_card_squares_units (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    2 * (Finset.univ.filter fun u : (ZMod p)ˣ => IsSquare u).card = Fintype.card (ZMod p)ˣ := by
  have hrange : (Finset.univ.filter fun u : (ZMod p)ˣ => IsSquare u).card =
      Nat.card (powMonoidHom 2 : (ZMod p)ˣ →* (ZMod p)ˣ).range := by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_of_subtype _ fun u => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, MonoidHom.mem_range,
        powMonoidHom_apply, isSquare_iff_exists_sq, eq_comm]).symm
  have hdvd : 2 ∣ p - 1 := by
    have := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two (by omega))
    omega
  rw [hrange, IsCyclic.card_powMonoidHom_range, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient, Nat.totient_prime Fact.out, Nat.gcd_eq_right hdvd]
  omega

/-- An odd prime has as many nonsquare units as square units. -/
theorem card_nonsquares_units (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    (Finset.univ.filter fun u : (ZMod p)ˣ => ¬ IsSquare u).card =
      (Finset.univ.filter fun u : (ZMod p)ˣ => IsSquare u).card := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (p := fun u : (ZMod p)ˣ => IsSquare u)
  rw [Finset.card_univ, ← two_mul_card_squares_units p hp] at h
  omega

/-- The product of two nonsquare units modulo a prime is a square: the quadratic character takes
the value `-1` on each factor. -/
theorem isSquare_mul_of_not_isSquare_units {p : ℕ} [Fact p.Prime] {u v : (ZMod p)ˣ}
    (hu : ¬ IsSquare u) (hv : ¬ IsSquare v) : IsSquare (u * v) := by
  rw [← Units.isSquare_coe_iff] at hu hv ⊢
  rw [← quadraticChar_one_iff_isSquare (u * v).ne_zero, Units.val_mul, map_mul,
    quadraticChar_neg_one_iff_not_isSquare.mpr hu, quadraticChar_neg_one_iff_not_isSquare.mpr hv,
    neg_one_mul, neg_neg]

end Cslib.ForMathlib.ZMod
