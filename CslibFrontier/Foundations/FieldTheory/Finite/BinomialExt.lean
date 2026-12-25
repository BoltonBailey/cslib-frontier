/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import CslibFrontier.Foundations.RingTheory.RootsOfUnity.Principal
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Quartic Binomial Field Extensions and 2-Adic Root-of-Unity Helpers

Algebraic infrastructure for prime-field 2-adic roots of unity, quartic binomial irreducibility,
and an explicit flat 4-coordinate model of quartic binomial extensions (for quadratic binomial
extensions `F[u] / (u ^ 2 - W)`, reuse Mathlib's `QuadraticAlgebra F W 0`):

1. **Modular-power witnesses (`zmod_pow_eq_neg_one_of_powMod`, `zmod_not_isSquare_of_powMod`)**:
   converts a `Nat.powMod a e p = p - 1` certificate into `(a : ZMod p) ^ e = -1` (and via
   Mathlib's `ZMod.euler_criterion`, into `¬ IsSquare (a : ZMod p)` at `e = p / 2`) so kernel
   `decide +kernel` checks for half-order roots of unity and Euler's criterion use `Nat.powMod`.
2. **2-adic primitive roots (`isPrimitiveRoot_two_pow_of_pow_half`, `twoAdicRoot`)**:
   power-of-two primitive-root characterization from `ω ^ (2 ^ k) = -1` and computable descent via
   `Nat.powMod` in `ZMod p` (built on `Cslib.isPrimitiveRoot_pow_two_pow`).
3. **Quartic binomial irreducibility (`irreducible_X_pow_four_sub_C`)**: elementary irreducibility
   of `X ^ 4 - C w` over any field `F` whenever `w` is not a square and `-1` is a square (e.g.,
   prime fields with `p ≡ 1 (mod 4)`).
4. **Explicit quartic extension (`BinomialExt4`)**: universe-polymorphic flat coordinate model
   `F[u] / (u ^ 4 - W)` equipped with `equivProd`, `Fintype`, exact cardinality, diamond-free
   componentwise `SMul`, `CommRing`, `Algebra F`, `CharZero`, characteristic lift `CharP`,
   `AlgEquiv` to Mathlib's `AdjoinRoot` (with public evaluation equations), `IsPrimitiveRoot`
   lifting, and `Field` with explicit quadratic-tower inversion (`0⁻¹ = 0`).

## Main definitions

* `Cslib.twoAdicRoot`: computable `2 ^ k`-th root-of-unity descent via `Nat.powMod`.
* `Cslib.BinomialExt4`, `Cslib.BinomialExt4.towerNorm`, `Cslib.BinomialExt4.adjoinRootEquiv`,
  `Cslib.BinomialExt4.invFn`: explicit degree-4 binomial extension `F[u] / (u ^ 4 - W)`, quartic
  tower norm, isomorphism to `AdjoinRoot (X ^ 4 - C W)`, and explicit quadratic-tower inverse.

## Main results

* `Cslib.zmod_pow_eq_neg_one_of_powMod`, `Cslib.zmod_not_isSquare_of_powMod`: bridge from
  `Nat.powMod` equality to `-1` and non-squareness in `ZMod p`.
* `Cslib.isPrimitiveRoot_two_pow_of_pow_half`, `Cslib.twoAdicRoot_zmod`,
  `Cslib.twoAdicRoot_isPrimitiveRoot`: 2-adic primitive-root criterion and computable descent.
* `Cslib.irreducible_X_pow_four_sub_C`: irreducibility of `X ^ 4 - C w` when `¬ IsSquare w` and
  `IsSquare (-1)`.
* `Cslib.BinomialExt4.card`, `Cslib.BinomialExt4.gen_not_isSquare`,
  `Cslib.BinomialExt4.towerNorm_ne_zero`, `Cslib.BinomialExt4.towerNorm_ne_zero_of_noZeroDivisors`,
  `Cslib.BinomialExt4.mul_invFn_of_towerNorm_ne_zero`: exact cardinality, non-squareness of `gen`
  when `¬ IsSquare (-W)`, non-vanishing tower norm, and right-inverse correctness of `invFn`.

## References

* [R. Lidl and H. Niederreiter, *Finite Fields*][LidlNiederreiter1997], 2nd ed. (locator not
  verified).
* Polygon Zero, *Plonky3* (`BinomialExtensionField`; locator not verified).
-/

@[expose] public section

namespace Cslib

universe u

open Polynomial

/-! ### 1. Modular-Power Witness via `Nat.powMod` -/

/-- Turn a `Nat.powMod` equality `Nat.powMod a e p = p - 1` (for `1 ≤ p`) into
`(a : ZMod p) ^ e = -1`. -/
theorem zmod_pow_eq_neg_one_of_powMod (a e p : ℕ) (hp : 1 ≤ p)
    (h : Nat.powMod a e p = p - 1) : (a : ZMod p) ^ e = -1 := by
  rw [← Nat.cast_pow, ← ZMod.natCast_mod, ← Nat.powMod_def, h]
  have hcast : ((p - 1 : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p) = 0 := by
    rw [← Nat.cast_add, Nat.sub_add_cancel hp, ZMod.natCast_self]
  rw [Nat.cast_one] at hcast
  exact eq_neg_of_add_eq_zero_left hcast

/-- Euler non-square certificate in `ZMod p` for a prime `p` with `(2 : ZMod p) ≠ 0`: if
`Nat.powMod a (p / 2) p = p - 1`, then `(a : ZMod p)` is not a square. -/
theorem zmod_not_isSquare_of_powMod (a p : ℕ) [Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0)
    (h : Nat.powMod a (p / 2) p = p - 1) : ¬ IsSquare (a : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hpow : (a : ZMod p) ^ (p / 2) = -1 :=
    zmod_pow_eq_neg_one_of_powMod a (p / 2) p hp.one_lt.le h
  have ha : (a : ZMod p) ≠ 0 := by
    intro ha0
    have hp2 : p ≠ 2 := by
      rintro rfl
      rw [← Nat.cast_ofNat (n := 2)] at h2
      exact h2 (ZMod.natCast_self 2)
    have hle : 2 ≤ p := hp.two_le
    rw [ha0, zero_pow (by omega : p / 2 ≠ 0)] at hpow
    exact one_ne_zero (neg_eq_zero.mp hpow.symm)
  rw [ZMod.euler_criterion p ha, hpow]
  intro h1
  exact h2 (by linear_combination -h1)

/-! ### 2. 2-Adic Primitive Roots of Unity -/

section TwoAdicRoots

/-- In a commutative ring with `2 ≠ 0`, `ω` is a primitive `2 ^ (k + 1)`-th root of unity whenever
`ω ^ (2 ^ k) = -1`. -/
theorem isPrimitiveRoot_two_pow_of_pow_half {F : Type*} [CommRing F] {ω : F} {k : ℕ}
    (h2 : (2 : F) ≠ 0) (hhalf : ω ^ (2 ^ k) = -1) :
    IsPrimitiveRoot ω (2 ^ (k + 1)) := by
  have hpow : ω ^ (2 ^ (k + 1)) = 1 := by
    rw [pow_succ, pow_mul, hhalf]
    ring
  refine ⟨hpow, fun l hl => ?_⟩
  have hord_dvd_pow : orderOf ω ∣ 2 ^ (k + 1) := orderOf_dvd_of_pow_eq_one hpow
  obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hord_dvd_pow
  have hj_eq_top : j = k + 1 := by
    by_contra hne
    have hdvd_half : orderOf ω ∣ 2 ^ k := by
      rw [hj_eq]
      exact Nat.pow_dvd_pow 2 (by omega)
    have hhalf_one : ω ^ (2 ^ k) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd_half
    exact h2 (by linear_combination -(hhalf.symm.trans hhalf_one))
  rw [hj_eq_top] at hj_eq
  rw [← hj_eq]
  exact orderOf_dvd_of_pow_eq_one hl

/-- `2 ^ k`-th root of unity obtained from a `2 ^ maxAdicity`-th root `omegaMax` modulo `p` by
raising to `2 ^ (maxAdicity - k)` via `Nat.powMod`. -/
def twoAdicRoot (p maxAdicity omegaMax k : ℕ) : ℕ :=
  Nat.powMod omegaMax (2 ^ (maxAdicity - k)) p

/-- Algebraic value of `twoAdicRoot` in `ZMod p`. -/
theorem twoAdicRoot_zmod (p maxAdicity omegaMax k : ℕ) :
    ((twoAdicRoot p maxAdicity omegaMax k : ℕ) : ZMod p) =
      (omegaMax : ZMod p) ^ (2 ^ (maxAdicity - k)) := by
  rw [twoAdicRoot, Nat.powMod_def, ZMod.natCast_mod, Nat.cast_pow]

/-- For any `k ≤ maxAdicity`, `twoAdicRoot` produces a primitive `2 ^ k`-th root of unity in
`ZMod p`. -/
theorem twoAdicRoot_isPrimitiveRoot {p maxAdicity omegaMax k : ℕ}
    (hω : IsPrimitiveRoot (omegaMax : ZMod p) (2 ^ maxAdicity)) (hk : k ≤ maxAdicity) :
    IsPrimitiveRoot ((twoAdicRoot p maxAdicity omegaMax k : ℕ) : ZMod p) (2 ^ k) := by
  have hroot := isPrimitiveRoot_pow_two_pow hω (Nat.sub_le maxAdicity k)
  rw [Nat.sub_sub_self hk] at hroot
  rwa [twoAdicRoot_zmod]

end TwoAdicRoots

/-! ### 3. Quartic Binomial Irreducibility -/

section Irreducibility

private theorem monic_deg_two_eq {F : Type*} [CommRing F] {f : F[X]}
    (hf : f.Monic) (hf2 : f.natDegree = 2) :
    f = Polynomial.X ^ 2 + Polynomial.C (f.coeff 1) * Polynomial.X +
      Polynomial.C (f.coeff 0) := by
  ext n
  match n with
  | 0 =>
    rw [coeff_add, coeff_add, coeff_X_pow, ite_eq_right (by decide), coeff_C_mul, coeff_X_zero,
      coeff_C_zero, mul_zero, add_zero, zero_add]
  | 1 =>
    rw [coeff_add, coeff_add, coeff_X_pow, ite_eq_right (by decide), coeff_C_mul, coeff_X_one,
      coeff_C_of_ne_zero (by decide), mul_one, zero_add, add_zero]
  | 2 =>
    have hlc : f.coeff 2 = 1 := by
      rw [← hf2]
      exact hf.leadingCoeff
    rw [hlc, coeff_add, coeff_add, coeff_X_pow_self, coeff_C_mul,
      coeff_X_of_ne_one (by decide), coeff_C_of_ne_zero (by decide), mul_zero, add_zero, add_zero]
  | n + 3 =>
    have h0 : f.coeff (n + 3) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [h0, coeff_add, coeff_add, coeff_X_pow, ite_eq_right (by omega), coeff_C_mul,
      coeff_X_of_ne_one (by omega), coeff_C_succ, mul_zero, add_zero, add_zero]

private theorem no_quad_factor_X_pow_four_sub_C {F : Type*} [Field F] {w i : F}
    (hnsq : ¬ IsSquare w) (hi : i ^ 2 = -1)
    {f g : F[X]} (hf : f.Monic) (hg : g.Monic) (hf2 : f.natDegree = 2) (hg2 : g.natDegree = 2)
    (hfg : Polynomial.X ^ 4 - Polynomial.C w = f * g) : False := by
  have hfeq := monic_deg_two_eq hf hf2
  have hgeq := monic_deg_two_eq hg hg2
  set a := f.coeff 1
  set b := f.coeff 0
  set c := g.coeff 1
  set d := g.coeff 0
  have hprod : f * g =
      Polynomial.X ^ 4 + Polynomial.C (a + c) * Polynomial.X ^ 3 +
      Polynomial.C (b + d + a * c) * Polynomial.X ^ 2 +
      Polynomial.C (a * d + b * c) * Polynomial.X + Polynomial.C (b * d) := by
    rw [hfeq, hgeq]
    simp only [map_add, map_mul]
    ring
  have hcoeff (k : ℕ) : (if k = 4 then (1 : F) else 0) - (if k = 0 then w else 0) =
      (if k = 4 then 1 else 0) + (if k = 3 then a + c else 0) +
      (if k = 2 then b + d + a * c else 0) + (if k = 1 then a * d + b * c else 0) +
      (if k = 0 then b * d else 0) :=
    calc (if k = 4 then (1 : F) else 0) - (if k = 0 then w else 0)
        = (Polynomial.X ^ 4 - Polynomial.C w).coeff k := by
          rw [coeff_sub, coeff_X_pow, coeff_C]
      _ = _ := by
          rw [hfg, hprod]
          simp only [coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
  have hc3 : (0 : F) = a + c := by simpa using hcoeff 3
  have hc2 : (0 : F) = b + d + a * c := by simpa using hcoeff 2
  have hc1 : (0 : F) = a * d + b * c := by simpa using hcoeff 1
  have hc0 : -w = b * d := by simpa using hcoeff 0
  by_cases ha : a = 0
  · rw [ha, zero_mul, add_zero] at hc2
    exact hnsq ⟨b, by linear_combination -hc0 + b * hc2⟩
  · have hca : c = -a := by linear_combination -hc3
    have hdb : a * (d - b) = 0 := by linear_combination -hc1 - b * hca
    have hd_eq : d = b := sub_eq_zero.mp ((mul_eq_zero.mp hdb).resolve_left ha)
    exact hnsq ⟨i * b, by linear_combination -hc0 - b * hd_eq - b ^ 2 * hi⟩

/-- `X ^ 4 - C w` is irreducible over any field `F` whenever `w` is not a square and `-1` is a
square in `F` (as holds for every prime `p ≡ 1 (mod 4)`). -/
theorem irreducible_X_pow_four_sub_C {F : Type*} [Field F] {w : F}
    (hnsq : ¬ IsSquare w) (hneg : IsSquare (-1 : F)) :
    Irreducible (Polynomial.X ^ 4 - Polynomial.C w : F[X]) := by
  obtain ⟨i, hi⟩ := hneg
  have hi2 : i ^ 2 = -1 := by rw [sq, ← hi]
  have hmon : (Polynomial.X ^ 4 - Polynomial.C w : F[X]).Monic := monic_X_pow_sub_C w (by decide)
  have hdeg : (Polynomial.X ^ 4 - Polynomial.C w : F[X]).natDegree = 4 := natDegree_X_pow_sub_C w
  refine ⟨fun hu => (by decide : (4 : ℕ) ≠ 0) (hdeg.symm.trans (natDegree_eq_zero_of_isUnit hu)),
    fun f g hfg => ?_⟩
  have hf0 : f ≠ 0 := fun hf => hmon.ne_zero (by rw [hfg, hf, zero_mul])
  have hg0 : g ≠ 0 := fun hg => hmon.ne_zero (by rw [hfg, hg, mul_zero])
  have hsum : f.natDegree + g.natDegree = 4 := by rw [← natDegree_mul hf0 hg0, ← hfg, hdeg]
  by_cases hfd : f.natDegree = 0
  · exact Or.inl <| isUnit_iff_degree_eq_zero.mpr ((degree_eq_iff_natDegree_eq hf0).mpr hfd)
  by_cases hgd : g.natDegree = 0
  · exact Or.inr <| isUnit_iff_degree_eq_zero.mpr ((degree_eq_iff_natDegree_eq hg0).mpr hgd)
  exfalso
  have hno_root : ∀ r : F, (Polynomial.X ^ 4 - Polynomial.C w : F[X]).eval r ≠ 0 := by
    intro r hr
    simp only [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hr
    exact hnsq ⟨r ^ 2, by linear_combination -hr⟩
  by_cases hf1 : f.natDegree = 1
  · obtain ⟨r, hr⟩ := exists_root_of_degree_eq_one ((degree_eq_iff_natDegree_eq hf0).mpr hf1)
    exact hno_root r (by rw [hfg, eval_mul, hr, zero_mul])
  by_cases hg1 : g.natDegree = 1
  · obtain ⟨r, hr⟩ := exists_root_of_degree_eq_one ((degree_eq_iff_natDegree_eq hg0).mpr hg1)
    exact hno_root r (by rw [hfg, eval_mul, hr, mul_zero])
  let f' := Polynomial.C f.leadingCoeff⁻¹ * f
  let g' := Polynomial.C g.leadingCoeff⁻¹ * g
  have hlc : f.leadingCoeff * g.leadingCoeff = 1 := by
    rw [← leadingCoeff_mul, ← hfg]
    exact hmon.leadingCoeff
  have hf'm : f'.Monic := by
    rw [Monic.def, leadingCoeff_mul, leadingCoeff_C,
      inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hf0)]
  have hg'm : g'.Monic := by
    rw [Monic.def, leadingCoeff_mul, leadingCoeff_C,
      inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hg0)]
  have hf'2 : f'.natDegree = 2 := by
    rw [natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hf0))]
    omega
  have hg'2 : g'.natDegree = 2 := by
    rw [natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hg0))]
    omega
  have hinv : Polynomial.C (f.leadingCoeff⁻¹ * g.leadingCoeff⁻¹) = (1 : F[X]) := by
    rw [← mul_inv, hlc, inv_one, C_1]
  have hprod : Polynomial.X ^ 4 - Polynomial.C w = f' * g' := by
    rw [hfg, ← one_mul (f * g), ← hinv, map_mul]
    dsimp only [f', g']
    ring
  exact no_quad_factor_X_pow_four_sub_C hnsq hi2 hf'm hg'm hf'2 hg'2 hprod

end Irreducibility

/-! ### 4. Explicit Quartic Binomial Extension `BinomialExt4 F W` -/

/-- Explicit quartic binomial extension `F[u] / (u ^ 4 - W)` with coordinates
`c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3`. -/
@[ext] structure BinomialExt4 (F : Type u) (W : F) where
  /-- Degree-0 coordinate. -/
  c0 : F
  /-- Degree-1 coordinate. -/
  c1 : F
  /-- Degree-2 coordinate. -/
  c2 : F
  /-- Degree-3 coordinate. -/
  c3 : F
  deriving DecidableEq, Repr

namespace BinomialExt4

/-- Equivalence between `BinomialExt4 F W` and `(F × F) × (F × F)`. -/
def equivProd (F : Type u) (W : F) : BinomialExt4 F W ≃ (F × F) × (F × F) where
  toFun x := ((x.c0, x.c1), (x.c2, x.c3))
  invFun
    | ((a, b), (c, d)) => ⟨a, b, c, d⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance {F : Type u} {W : F} [Fintype F] : Fintype (BinomialExt4 F W) :=
  Fintype.ofEquiv ((F × F) × (F × F)) (equivProd F W).symm

/-- Exact cardinality `|BinomialExt4 F W| = |F| ^ 4`. -/
theorem card {F : Type u} {W : F} [Fintype F] :
    Fintype.card (BinomialExt4 F W) = Fintype.card F ^ 4 := by
  rw [Fintype.card_congr (equivProd F W)]
  simp only [Fintype.card_prod]
  ring

section SMul

variable {F : Type u} {W : F} {S : Type*} [SMul S F]

instance instSMul : SMul S (BinomialExt4 F W) :=
  ⟨fun s a => ⟨s • a.c0, s • a.c1, s • a.c2, s • a.c3⟩⟩

/-- Degree-0 coordinate of `s • a`. -/
@[simp] theorem smul_c0 (s : S) (a : BinomialExt4 F W) : (s • a).c0 = s • a.c0 := rfl
/-- Degree-1 coordinate of `s • a`. -/
@[simp] theorem smul_c1 (s : S) (a : BinomialExt4 F W) : (s • a).c1 = s • a.c1 := rfl
/-- Degree-2 coordinate of `s • a`. -/
@[simp] theorem smul_c2 (s : S) (a : BinomialExt4 F W) : (s • a).c2 = s • a.c2 := rfl
/-- Degree-3 coordinate of `s • a`. -/
@[simp] theorem smul_c3 (s : S) (a : BinomialExt4 F W) : (s • a).c3 = s • a.c3 := rfl

end SMul

section CommRing

variable {F : Type u} [CommRing F] {W : F}

instance : Zero (BinomialExt4 F W) := ⟨⟨0, 0, 0, 0⟩⟩
instance : One (BinomialExt4 F W) := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add (BinomialExt4 F W) :=
  ⟨fun a b => ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3⟩⟩
instance : Neg (BinomialExt4 F W) := ⟨fun a => ⟨-a.c0, -a.c1, -a.c2, -a.c3⟩⟩
instance : Sub (BinomialExt4 F W) :=
  ⟨fun a b => ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3⟩⟩
instance : Mul (BinomialExt4 F W) :=
  ⟨fun a b =>
    ⟨a.c0 * b.c0 + W * (a.c1 * b.c3 + (a.c2 * b.c2 + a.c3 * b.c1)),
     a.c0 * b.c1 + a.c1 * b.c0 + W * (a.c2 * b.c3 + a.c3 * b.c2),
     a.c0 * b.c2 + a.c1 * b.c1 + (a.c2 * b.c0 + W * (a.c3 * b.c3)),
     a.c0 * b.c3 + a.c1 * b.c2 + (a.c2 * b.c1 + a.c3 * b.c0)⟩⟩
instance : NatCast (BinomialExt4 F W) := ⟨fun n => ⟨(n : F), 0, 0, 0⟩⟩
instance : IntCast (BinomialExt4 F W) := ⟨fun z => ⟨(z : F), 0, 0, 0⟩⟩

/-- Degree-0 coordinate of `0`. -/
@[simp] theorem zero_c0 : (0 : BinomialExt4 F W).c0 = 0 := rfl
/-- Degree-1 coordinate of `0`. -/
@[simp] theorem zero_c1 : (0 : BinomialExt4 F W).c1 = 0 := rfl
/-- Degree-2 coordinate of `0`. -/
@[simp] theorem zero_c2 : (0 : BinomialExt4 F W).c2 = 0 := rfl
/-- Degree-3 coordinate of `0`. -/
@[simp] theorem zero_c3 : (0 : BinomialExt4 F W).c3 = 0 := rfl
/-- Degree-0 coordinate of `1`. -/
@[simp] theorem one_c0 : (1 : BinomialExt4 F W).c0 = 1 := rfl
/-- Degree-1 coordinate of `1`. -/
@[simp] theorem one_c1 : (1 : BinomialExt4 F W).c1 = 0 := rfl
/-- Degree-2 coordinate of `1`. -/
@[simp] theorem one_c2 : (1 : BinomialExt4 F W).c2 = 0 := rfl
/-- Degree-3 coordinate of `1`. -/
@[simp] theorem one_c3 : (1 : BinomialExt4 F W).c3 = 0 := rfl
/-- Degree-0 coordinate of `a + b`. -/
@[simp] theorem add_c0 (a b : BinomialExt4 F W) : (a + b).c0 = a.c0 + b.c0 := rfl
/-- Degree-1 coordinate of `a + b`. -/
@[simp] theorem add_c1 (a b : BinomialExt4 F W) : (a + b).c1 = a.c1 + b.c1 := rfl
/-- Degree-2 coordinate of `a + b`. -/
@[simp] theorem add_c2 (a b : BinomialExt4 F W) : (a + b).c2 = a.c2 + b.c2 := rfl
/-- Degree-3 coordinate of `a + b`. -/
@[simp] theorem add_c3 (a b : BinomialExt4 F W) : (a + b).c3 = a.c3 + b.c3 := rfl
/-- Degree-0 coordinate of `-a`. -/
@[simp] theorem neg_c0 (a : BinomialExt4 F W) : (-a).c0 = -a.c0 := rfl
/-- Degree-1 coordinate of `-a`. -/
@[simp] theorem neg_c1 (a : BinomialExt4 F W) : (-a).c1 = -a.c1 := rfl
/-- Degree-2 coordinate of `-a`. -/
@[simp] theorem neg_c2 (a : BinomialExt4 F W) : (-a).c2 = -a.c2 := rfl
/-- Degree-3 coordinate of `-a`. -/
@[simp] theorem neg_c3 (a : BinomialExt4 F W) : (-a).c3 = -a.c3 := rfl
/-- Degree-0 coordinate of `a - b`. -/
@[simp] theorem sub_c0 (a b : BinomialExt4 F W) : (a - b).c0 = a.c0 - b.c0 := rfl
/-- Degree-1 coordinate of `a - b`. -/
@[simp] theorem sub_c1 (a b : BinomialExt4 F W) : (a - b).c1 = a.c1 - b.c1 := rfl
/-- Degree-2 coordinate of `a - b`. -/
@[simp] theorem sub_c2 (a b : BinomialExt4 F W) : (a - b).c2 = a.c2 - b.c2 := rfl
/-- Degree-3 coordinate of `a - b`. -/
@[simp] theorem sub_c3 (a b : BinomialExt4 F W) : (a - b).c3 = a.c3 - b.c3 := rfl
/-- Degree-0 coordinate of `a * b`. -/
@[simp] theorem mul_c0 (a b : BinomialExt4 F W) :
    (a * b).c0 = a.c0 * b.c0 + W * (a.c1 * b.c3 + (a.c2 * b.c2 + a.c3 * b.c1)) := rfl
/-- Degree-1 coordinate of `a * b`. -/
@[simp] theorem mul_c1 (a b : BinomialExt4 F W) :
    (a * b).c1 = a.c0 * b.c1 + a.c1 * b.c0 + W * (a.c2 * b.c3 + a.c3 * b.c2) := rfl
/-- Degree-2 coordinate of `a * b`. -/
@[simp] theorem mul_c2 (a b : BinomialExt4 F W) :
    (a * b).c2 = a.c0 * b.c2 + a.c1 * b.c1 + (a.c2 * b.c0 + W * (a.c3 * b.c3)) := rfl
/-- Degree-3 coordinate of `a * b`. -/
@[simp] theorem mul_c3 (a b : BinomialExt4 F W) :
    (a * b).c3 = a.c0 * b.c3 + a.c1 * b.c2 + (a.c2 * b.c1 + a.c3 * b.c0) := rfl
/-- Degree-0 coordinate of `(n : BinomialExt4 F W)`. -/
@[simp] theorem natCast_c0 (n : ℕ) : (n : BinomialExt4 F W).c0 = (n : F) := rfl
/-- Degree-1 coordinate of `(n : BinomialExt4 F W)`. -/
@[simp] theorem natCast_c1 (n : ℕ) : (n : BinomialExt4 F W).c1 = 0 := rfl
/-- Degree-2 coordinate of `(n : BinomialExt4 F W)`. -/
@[simp] theorem natCast_c2 (n : ℕ) : (n : BinomialExt4 F W).c2 = 0 := rfl
/-- Degree-3 coordinate of `(n : BinomialExt4 F W)`. -/
@[simp] theorem natCast_c3 (n : ℕ) : (n : BinomialExt4 F W).c3 = 0 := rfl
/-- Degree-0 coordinate of `(z : BinomialExt4 F W)`. -/
@[simp] theorem intCast_c0 (z : ℤ) : (z : BinomialExt4 F W).c0 = (z : F) := rfl
/-- Degree-1 coordinate of `(z : BinomialExt4 F W)`. -/
@[simp] theorem intCast_c1 (z : ℤ) : (z : BinomialExt4 F W).c1 = 0 := rfl
/-- Degree-2 coordinate of `(z : BinomialExt4 F W)`. -/
@[simp] theorem intCast_c2 (z : ℤ) : (z : BinomialExt4 F W).c2 = 0 := rfl
/-- Degree-3 coordinate of `(z : BinomialExt4 F W)`. -/
@[simp] theorem intCast_c3 (z : ℤ) : (z : BinomialExt4 F W).c3 = 0 := rfl

instance instCommRing : CommRing (BinomialExt4 F W) where
  add_assoc a b c := by ext <;> simp only [add_c0, add_c1, add_c2, add_c3] <;> ring
  zero_add a := by
    ext <;> simp only [add_c0, add_c1, add_c2, add_c3, zero_c0, zero_c1, zero_c2, zero_c3] <;> ring
  add_zero a := by
    ext <;> simp only [add_c0, add_c1, add_c2, add_c3, zero_c0, zero_c1, zero_c2, zero_c3] <;> ring
  nsmul := (· • ·)
  nsmul_zero _ := by ext <;> exact AddMonoid.nsmul_zero _
  nsmul_succ _ _ := by ext <;> exact AddMonoid.nsmul_succ _ _
  add_comm a b := by ext <;> simp only [add_c0, add_c1, add_c2, add_c3] <;> ring
  zsmul := (· • ·)
  zsmul_zero' _ := by ext <;> exact SubNegMonoid.zsmul_zero' _
  zsmul_succ' _ _ := by ext <;> exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by ext <;> exact SubNegMonoid.zsmul_neg' _ _
  neg_add_cancel a := by
    ext <;> simp only [add_c0, add_c1, add_c2, add_c3, neg_c0, neg_c1, neg_c2, neg_c3,
      zero_c0, zero_c1, zero_c2, zero_c3] <;> ring
  sub_eq_add_neg a b := by
    ext <;> simp only [sub_c0, sub_c1, sub_c2, sub_c3, add_c0, add_c1, add_c2, add_c3,
      neg_c0, neg_c1, neg_c2, neg_c3] <;> ring
  mul_assoc a b c := by ext <;> simp only [mul_c0, mul_c1, mul_c2, mul_c3] <;> ring
  one_mul a := by
    ext <;> simp only [mul_c0, mul_c1, mul_c2, mul_c3, one_c0, one_c1, one_c2, one_c3] <;> ring
  mul_one a := by
    ext <;> simp only [mul_c0, mul_c1, mul_c2, mul_c3, one_c0, one_c1, one_c2, one_c3] <;> ring
  zero_mul a := by
    ext <;> simp only [mul_c0, mul_c1, mul_c2, mul_c3, zero_c0, zero_c1, zero_c2, zero_c3] <;> ring
  mul_zero a := by
    ext <;> simp only [mul_c0, mul_c1, mul_c2, mul_c3, zero_c0, zero_c1, zero_c2, zero_c3] <;> ring
  left_distrib a b c := by
    ext <;> simp only [mul_c0, mul_c1, mul_c2, mul_c3, add_c0, add_c1, add_c2, add_c3] <;> ring
  right_distrib a b c := by
    ext <;> simp only [mul_c0, mul_c1, mul_c2, mul_c3, add_c0, add_c1, add_c2, add_c3] <;> ring
  mul_comm a b := by ext <;> simp only [mul_c0, mul_c1, mul_c2, mul_c3] <;> ring
  natCast_zero := by
    ext <;> simp only [natCast_c0, natCast_c1, natCast_c2, natCast_c3,
      Nat.cast_zero, zero_c0, zero_c1, zero_c2, zero_c3]
  natCast_succ n := by
    ext <;> simp only [natCast_c0, natCast_c1, natCast_c2, natCast_c3, Nat.cast_succ,
      add_c0, add_c1, add_c2, add_c3, one_c0, one_c1, one_c2, one_c3, add_zero]
  intCast_ofNat n := by
    ext <;> simp only [intCast_c0, intCast_c1, intCast_c2, intCast_c3,
      natCast_c0, natCast_c1, natCast_c2, natCast_c3, Int.cast_natCast]
  intCast_negSucc n := by
    ext <;> simp only [intCast_c0, intCast_c1, intCast_c2, intCast_c3,
      neg_c0, neg_c1, neg_c2, neg_c3, natCast_c0, natCast_c1, natCast_c2, natCast_c3,
      Int.cast_negSucc, Nat.cast_succ, neg_zero]

instance instAlgebra : Algebra F (BinomialExt4 F W) where
  algebraMap :=
    { toFun := fun a => ⟨a, 0, 0, 0⟩
      map_one' := rfl
      map_mul' := fun a b => by
        ext <;> simp only [mul_c0, mul_c1, mul_c2, mul_c3, mul_zero, zero_mul, add_zero]
      map_zero' := rfl
      map_add' := fun a b => by ext <;> simp only [add_c0, add_c1, add_c2, add_c3, add_zero] }
  commutes' _ x := mul_comm _ x
  smul_def' s x := by
    ext <;> simp only [smul_c0, smul_c1, smul_c2, smul_c3, smul_eq_mul, mul_c0, mul_c1, mul_c2,
      mul_c3, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, zero_mul, mul_zero, add_zero]

/-- Simplification of `algebraMap F (BinomialExt4 F W)`. -/
@[simp] theorem algebraMap_apply (a : F) :
    algebraMap F (BinomialExt4 F W) a = ⟨a, 0, 0, 0⟩ := rfl

/-- `algebraMap F (BinomialExt4 F W)` is injective. -/
theorem algebraMap_injective : Function.Injective (algebraMap F (BinomialExt4 F W)) :=
  fun _ _ h => congrArg BinomialExt4.c0 h

/-- `BinomialExt4 F W` inherits the characteristic of `F`. -/
instance instCharP {p : ℕ} [CharP F p] : CharP (BinomialExt4 F W) p :=
  charP_of_injective_algebraMap algebraMap_injective p

instance [CharZero F] : CharZero (BinomialExt4 F W) where
  cast_injective _ _ h := Nat.cast_injective (congrArg BinomialExt4.c0 h)

/-- Generator `u = ⟨0, 1, 0, 0⟩` of `BinomialExt4 F W`. -/
def gen : BinomialExt4 F W := ⟨0, 1, 0, 0⟩

/-- Defining relation `gen ^ 4 = algebraMap F _ W`. -/
theorem gen_pow_four : (gen (F := F) (W := W)) ^ 4 = algebraMap F (BinomialExt4 F W) W := by
  have h4 : (gen (F := F) (W := W)) ^ 4 = (gen * gen) * (gen * gen) := by ring
  rw [h4]
  ext <;> simp only [gen, mul_c0, mul_c1, mul_c2, mul_c3, algebraMap_apply,
    mul_zero, mul_one, zero_add, add_zero]

/-- Quartic tower norm `(c0 ^ 2 + W * c2 ^ 2 - 2 * W * c1 * c3) ^ 2 -
W * (2 * c0 * c2 - c1 ^ 2 - W * c3 ^ 2) ^ 2`, the scalar denominator inverted by `invFn`. -/
def towerNorm (a : BinomialExt4 F W) : F :=
  let n0 := a.c0 * a.c0 + W * (a.c2 * a.c2) - 2 * W * (a.c1 * a.c3)
  let n1 := 2 * (a.c0 * a.c2) - (a.c1 * a.c1 + W * (a.c3 * a.c3))
  n0 * n0 - W * (n1 * n1)

/-- Non-vanishing of `towerNorm a` for `a ≠ 0` whenever `BinomialExt4 F W` has no nontrivial
zero divisors. -/
theorem towerNorm_ne_zero_of_noZeroDivisors
    (hmul_zero : ∀ x y : BinomialExt4 F W, x * y = 0 → x = 0 ∨ y = 0)
    {a : BinomialExt4 F W} (ha : a ≠ 0) : towerNorm a ≠ 0 := by
  intro hd0
  let n0 := a.c0 * a.c0 + W * (a.c2 * a.c2) - 2 * W * (a.c1 * a.c3)
  let n1 := 2 * (a.c0 * a.c2) - (a.c1 * a.c1 + W * (a.c3 * a.c3))
  let conj1 : BinomialExt4 F W := ⟨a.c0, -a.c1, a.c2, -a.c3⟩
  let mid : BinomialExt4 F W := ⟨n0, 0, n1, 0⟩
  let conj2 : BinomialExt4 F W := ⟨n0, 0, -n1, 0⟩
  have h1 : a * conj1 = mid := by
    ext <;> simp only [mul_c0, mul_c1, mul_c2, mul_c3, conj1, mid, n0, n1] <;> ring
  have h2 : mid * conj2 = 0 := by
    ext <;> simp only [mul_c0, mul_c1, mul_c2, mul_c3, mid, conj2,
      zero_c0, zero_c1, zero_c2, zero_c3]
    · change n0 * n0 - W * (n1 * n1) = 0 at hd0
      linear_combination hd0
    · ring
    · ring
    · ring
  have hmid0 : mid = 0 := by
    rcases hmul_zero mid conj2 h2 with h | h
    · exact h
    · exact BinomialExt4.ext (congrArg BinomialExt4.c0 h : n0 = 0) rfl
        (neg_eq_zero.mp (congrArg BinomialExt4.c2 h : -n1 = 0)) rfl
  rcases hmul_zero a conj1 (h1.trans hmid0) with ha0 | hc0
  · exact ha ha0
  · exact ha (BinomialExt4.ext (congrArg BinomialExt4.c0 hc0 : a.c0 = 0)
      (neg_eq_zero.mp (congrArg BinomialExt4.c1 hc0 : -a.c1 = 0))
      (congrArg BinomialExt4.c2 hc0 : a.c2 = 0)
      (neg_eq_zero.mp (congrArg BinomialExt4.c3 hc0 : -a.c3 = 0)))

/-- The generator `gen` (`gen ^ 4 = algebraMap F _ W`) is not a square in `BinomialExt4 F W`
whenever `-W` is not a square in `F`. -/
theorem gen_not_isSquare (hneg : ¬ IsSquare (-W)) :
    ¬ IsSquare (gen (F := F) (W := W)) := by
  rintro ⟨a, ha⟩
  have hsq : towerNorm (a * a) = towerNorm a ^ 2 := by
    simp only [towerNorm, mul_c0, mul_c1, mul_c2, mul_c3]
    ring
  have hgen : towerNorm (gen (F := F) (W := W)) = -W := by
    simp only [towerNorm, gen]
    ring
  have hn := congrArg towerNorm ha
  rw [hgen, hsq, sq] at hn
  exact hneg ⟨towerNorm a, hn⟩

end CommRing

end BinomialExt4

end Cslib

end

public section

namespace Cslib.BinomialExt4

universe u

open Polynomial

section AdjoinRootEquiv

variable {F : Type u} [CommRing F] {W : F}

private theorem gen_sq_eq : (gen (F := F) (W := W)) ^ 2 = ⟨0, 0, 1, 0⟩ := by
  rw [sq]
  ext <;> simp only [gen, mul_c0, mul_c1, mul_c2, mul_c3, mul_zero, mul_one, zero_add, add_zero]

private theorem gen_cube_eq : (gen (F := F) (W := W)) ^ 3 = ⟨0, 0, 0, 1⟩ := by
  rw [pow_succ, gen_sq_eq]
  ext <;> simp only [gen, mul_c0, mul_c1, mul_c2, mul_c3, mul_zero, mul_one, zero_add, add_zero]

private theorem adjoinRoot_root_pow_four :
    (AdjoinRoot.root (Polynomial.X ^ 4 - Polynomial.C W : F[X])) ^ 4 =
      AdjoinRoot.of (Polynomial.X ^ 4 - Polynomial.C W : F[X]) W := by
  have h0 := AdjoinRoot.eval₂_root (Polynomial.X ^ 4 - Polynomial.C W : F[X])
  simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h0
  exact sub_eq_zero.mp h0

private noncomputable def toAdjoinRoot (x : BinomialExt4 F W) :
    AdjoinRoot (Polynomial.X ^ 4 - Polynomial.C W : F[X]) :=
  let p : F[X] := Polynomial.X ^ 4 - Polynomial.C W
  let r := AdjoinRoot.root p
  AdjoinRoot.of p x.c0 + AdjoinRoot.of p x.c1 * r +
    AdjoinRoot.of p x.c2 * r ^ 2 + AdjoinRoot.of p x.c3 * r ^ 3

private theorem toAdjoinRoot_mul (a b : BinomialExt4 F W) :
    toAdjoinRoot (a * b) = toAdjoinRoot a * toAdjoinRoot b := by
  let p : F[X] := Polynomial.X ^ 4 - Polynomial.C W
  let r := AdjoinRoot.root p
  simp only [toAdjoinRoot, mul_c0, mul_c1, mul_c2, mul_c3, map_add, map_mul]
  linear_combination
    -(AdjoinRoot.of p a.c1 * AdjoinRoot.of p b.c3 +
      AdjoinRoot.of p a.c2 * AdjoinRoot.of p b.c2 +
      AdjoinRoot.of p a.c3 * AdjoinRoot.of p b.c1 +
      (AdjoinRoot.of p a.c2 * AdjoinRoot.of p b.c3 +
        AdjoinRoot.of p a.c3 * AdjoinRoot.of p b.c2) * r +
      AdjoinRoot.of p a.c3 * AdjoinRoot.of p b.c3 * r ^ 2) *
    (adjoinRoot_root_pow_four (F := F) (W := W))

private theorem adjoinRootEquiv_left_inv :
    let p : F[X] := Polynomial.X ^ 4 - Polynomial.C W
    let invHom : AdjoinRoot p →ₐ[F] BinomialExt4 F W :=
      AdjoinRoot.liftAlgHom p (Algebra.ofId F (BinomialExt4 F W)) gen (by
        simp only [p, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, gen_pow_four]
        exact sub_self _)
    ∀ x : BinomialExt4 F W, invHom (toAdjoinRoot x) = x := by
  intro p invHom x
  have hstep : invHom (toAdjoinRoot x) =
      algebraMap F (BinomialExt4 F W) x.c0 +
        algebraMap F (BinomialExt4 F W) x.c1 * gen +
        algebraMap F (BinomialExt4 F W) x.c2 * ⟨0, 0, 1, 0⟩ +
        algebraMap F (BinomialExt4 F W) x.c3 * ⟨0, 0, 0, 1⟩ := by
    simp only [toAdjoinRoot, map_add, map_mul, map_pow, invHom, p,
      AdjoinRoot.liftAlgHom_of, AdjoinRoot.liftAlgHom_root, Algebra.ofId_apply,
      gen_sq_eq, gen_cube_eq]
  rw [hstep]
  ext <;> simp only [gen, add_c0, add_c1, add_c2, add_c3, mul_c0, mul_c1, mul_c2, mul_c3,
    algebraMap_apply, mul_zero, mul_one, zero_add, add_zero]

/-- `F`-algebra equivalence `BinomialExt4 F W ≃ₐ[F] AdjoinRoot (X ^ 4 - C W)`. -/
noncomputable def adjoinRootEquiv :
    BinomialExt4 F W ≃ₐ[F] AdjoinRoot (Polynomial.X ^ 4 - Polynomial.C W : F[X]) :=
  let p : F[X] := Polynomial.X ^ 4 - Polynomial.C W
  let invHom : AdjoinRoot p →ₐ[F] BinomialExt4 F W :=
    AdjoinRoot.liftAlgHom p (Algebra.ofId F (BinomialExt4 F W)) gen (by
      simp only [p, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, gen_pow_four]
      exact sub_self _)
  AlgEquiv.ofAlgHom
    { toFun := toAdjoinRoot
      map_one' := by
        simp only [toAdjoinRoot, one_c0, one_c1, one_c2, one_c3, map_one, map_zero,
          zero_mul, add_zero]
      map_mul' := toAdjoinRoot_mul
      map_zero' := by
        simp only [toAdjoinRoot, zero_c0, zero_c1, zero_c2, zero_c3, map_zero,
          zero_mul, add_zero]
      map_add' := fun a b => by
        simp only [toAdjoinRoot, add_c0, add_c1, add_c2, add_c3, map_add]
        ring
      commutes' := fun c => by
        simp only [toAdjoinRoot, algebraMap_apply, map_zero, zero_mul, add_zero]
        rfl }
    invHom
    (AdjoinRoot.algHom_ext <| by
      change toAdjoinRoot (invHom (AdjoinRoot.root p)) = AdjoinRoot.root p
      rw [AdjoinRoot.liftAlgHom_root]
      simp only [toAdjoinRoot, gen, map_zero, map_one, zero_add, one_mul, zero_mul, add_zero]
      rfl)
    (AlgHom.ext adjoinRootEquiv_left_inv)

/-- Coordinate formula for `adjoinRootEquiv`. -/
theorem adjoinRootEquiv_apply (x : BinomialExt4 F W) :
    adjoinRootEquiv x =
      AdjoinRoot.of (Polynomial.X ^ 4 - Polynomial.C W : F[X]) x.c0 +
      AdjoinRoot.of (Polynomial.X ^ 4 - Polynomial.C W : F[X]) x.c1 *
        AdjoinRoot.root (Polynomial.X ^ 4 - Polynomial.C W : F[X]) +
      AdjoinRoot.of (Polynomial.X ^ 4 - Polynomial.C W : F[X]) x.c2 *
        AdjoinRoot.root (Polynomial.X ^ 4 - Polynomial.C W : F[X]) ^ 2 +
      AdjoinRoot.of (Polynomial.X ^ 4 - Polynomial.C W : F[X]) x.c3 *
        AdjoinRoot.root (Polynomial.X ^ 4 - Polynomial.C W : F[X]) ^ 3 := by
  unfold adjoinRootEquiv
  rfl

/-- `adjoinRootEquiv` sends the canonical generator `gen` to `AdjoinRoot.root`. -/
@[simp] theorem adjoinRootEquiv_gen :
    adjoinRootEquiv (gen (F := F) (W := W)) =
      AdjoinRoot.root (Polynomial.X ^ 4 - Polynomial.C W : F[X]) := by
  simp only [adjoinRootEquiv_apply, gen, map_zero, map_one, zero_add, one_mul, zero_mul, add_zero]

/-- The inverse of `adjoinRootEquiv` sends `AdjoinRoot.root` to `gen`. -/
@[simp] theorem adjoinRootEquiv_symm_root :
    adjoinRootEquiv.symm (AdjoinRoot.root (Polynomial.X ^ 4 - Polynomial.C W : F[X])) =
      gen (F := F) (W := W) :=
  adjoinRootEquiv.symm_apply_eq.mpr adjoinRootEquiv_gen.symm

/-- Lift any primitive `n`-th root of unity from `F` into `BinomialExt4 F W`. -/
theorem isPrimitiveRoot_ofBase {ω : F} {n : ℕ} (hω : IsPrimitiveRoot ω n) :
    IsPrimitiveRoot (algebraMap F (BinomialExt4 F W) ω) n :=
  hω.map_of_injective algebraMap_injective

end AdjoinRootEquiv

end Cslib.BinomialExt4

end

@[expose] public section

namespace Cslib.BinomialExt4

universe u

open Polynomial

section FieldInst

variable {F : Type u} [Field F] {W : F}

instance : NNRatCast (BinomialExt4 F W) where nnratCast q := ⟨(q : F), 0, 0, 0⟩
instance : RatCast (BinomialExt4 F W) where ratCast q := ⟨(q : F), 0, 0, 0⟩

/-- Degree-0 coordinate of `(q : BinomialExt4 F W)` for `q : NNRat`. -/
@[simp] theorem nnratCast_c0 (q : NNRat) : (q : BinomialExt4 F W).c0 = (q : F) := rfl
/-- Degree-1 coordinate of `(q : BinomialExt4 F W)` for `q : NNRat`. -/
@[simp] theorem nnratCast_c1 (q : NNRat) : (q : BinomialExt4 F W).c1 = 0 := rfl
/-- Degree-2 coordinate of `(q : BinomialExt4 F W)` for `q : NNRat`. -/
@[simp] theorem nnratCast_c2 (q : NNRat) : (q : BinomialExt4 F W).c2 = 0 := rfl
/-- Degree-3 coordinate of `(q : BinomialExt4 F W)` for `q : NNRat`. -/
@[simp] theorem nnratCast_c3 (q : NNRat) : (q : BinomialExt4 F W).c3 = 0 := rfl
/-- Degree-0 coordinate of `(q : BinomialExt4 F W)` for `q : ℚ`. -/
@[simp] theorem ratCast_c0 (q : ℚ) : (q : BinomialExt4 F W).c0 = (q : F) := rfl
/-- Degree-1 coordinate of `(q : BinomialExt4 F W)` for `q : ℚ`. -/
@[simp] theorem ratCast_c1 (q : ℚ) : (q : BinomialExt4 F W).c1 = 0 := rfl
/-- Degree-2 coordinate of `(q : BinomialExt4 F W)` for `q : ℚ`. -/
@[simp] theorem ratCast_c2 (q : ℚ) : (q : BinomialExt4 F W).c2 = 0 := rfl
/-- Degree-3 coordinate of `(q : BinomialExt4 F W)` for `q : ℚ`. -/
@[simp] theorem ratCast_c3 (q : ℚ) : (q : BinomialExt4 F W).c3 = 0 := rfl

/-- Explicit branchless quadratic-tower inverse on `BinomialExt4 F W` (sending `0` to `0`). -/
def invFn (a : BinomialExt4 F W) : BinomialExt4 F W :=
  let n0 := a.c0 * a.c0 + W * (a.c2 * a.c2) - 2 * W * (a.c1 * a.c3)
  let n1 := 2 * (a.c0 * a.c2) - (a.c1 * a.c1 + W * (a.c3 * a.c3))
  let di := (towerNorm a)⁻¹
  (⟨a.c0, -a.c1, a.c2, -a.c3⟩ : BinomialExt4 F W) * ⟨n0 * di, 0, (-n1) * di, 0⟩

/-- Value of `invFn` on an embedded base-field element `⟨x, 0, 0, 0⟩`. -/
theorem invFn_mk0 (x : F) :
    invFn (⟨x, 0, 0, 0⟩ : BinomialExt4 F W) = ⟨x⁻¹, 0, 0, 0⟩ := by
  by_cases hx : x = 0
  · subst hx
    ext <;> simp only [invFn, towerNorm, mul_c0, mul_c1, mul_c2, mul_c3, mul_zero, add_zero,
      sub_zero, inv_zero, neg_zero]
  · ext <;> simp only [invFn, towerNorm, mul_c0, mul_c1, mul_c2, mul_c3, mul_zero, zero_mul,
      add_zero, sub_zero, neg_zero]
    refine eq_inv_of_mul_eq_one_right ?_
    have hre : x * (x * (x * x * (x * x * (x * x))⁻¹)) =
        x * x * (x * x) * (x * x * (x * x))⁻¹ := by ring
    rw [hre, mul_inv_cancel₀ (mul_ne_zero (mul_ne_zero hx hx) (mul_ne_zero hx hx))]

/-- `invFn a` is a right inverse of `a` whenever `towerNorm a ≠ 0`. -/
theorem mul_invFn_of_towerNorm_ne_zero {a : BinomialExt4 F W} (hd : towerNorm a ≠ 0) :
    a * invFn a = 1 := by
  have hinv : a * invFn a = ⟨towerNorm a * (towerNorm a)⁻¹, 0, 0, 0⟩ := by
    ext <;> simp only [invFn, mul_c0, mul_c1, mul_c2, mul_c3]
    · simp only [towerNorm]
      ring
    · ring
    · ring
    · ring
  rw [hinv, mul_inv_cancel₀ hd]
  rfl

/-- Non-vanishing of the quartic tower norm `d = n0 ^ 2 - W * n1 ^ 2` for `a ≠ 0` when
`X ^ 4 - C W` is irreducible over `F`. -/
theorem towerNorm_ne_zero [Fact (Irreducible (Polynomial.X ^ 4 - Polynomial.C W : F[X]))]
    {a : BinomialExt4 F W} (ha : a ≠ 0) :
    let n0 := a.c0 * a.c0 + W * (a.c2 * a.c2) - 2 * W * (a.c1 * a.c3)
    let n1 := 2 * (a.c0 * a.c2) - (a.c1 * a.c1 + W * (a.c3 * a.c3))
    n0 * n0 - W * (n1 * n1) ≠ 0 :=
  towerNorm_ne_zero_of_noZeroDivisors (fun x y hxy => by
    have hmap : adjoinRootEquiv x * adjoinRootEquiv y = 0 := by
      rw [← map_mul, hxy, map_zero]
    exact (mul_eq_zero.mp hmap).imp
      (fun hx => adjoinRootEquiv.injective (hx.trans (map_zero _).symm))
      (fun hy => adjoinRootEquiv.injective (hy.trans (map_zero _).symm))) ha

instance instField [Fact (Irreducible (Polynomial.X ^ 4 - Polynomial.C W : F[X]))] :
    Field (BinomialExt4 F W) where
  inv := invFn
  mul_inv_cancel _ ha := mul_invFn_of_towerNorm_ne_zero (towerNorm_ne_zero ha)
  inv_zero := by
    ext <;> simp only [invFn, towerNorm, mul_c0, mul_c1, mul_c2, mul_c3, zero_c0, zero_c1,
      zero_c2, zero_c3, mul_zero, add_zero, sub_zero, inv_zero, neg_zero]
  nnratCast_def q := by
    change (⟨(q : F), 0, 0, 0⟩ : BinomialExt4 F W) =
      ⟨(q.num : F), 0, 0, 0⟩ * invFn ⟨(q.den : F), 0, 0, 0⟩
    rw [NNRat.cast_def, div_eq_mul_inv, invFn_mk0]
    ext <;> simp only [mul_c0, mul_c1, mul_c2, mul_c3, mul_zero, zero_mul, add_zero]
  ratCast_def q := by
    change (⟨(q : F), 0, 0, 0⟩ : BinomialExt4 F W) =
      ⟨(q.num : F), 0, 0, 0⟩ * invFn ⟨(q.den : F), 0, 0, 0⟩
    rw [Rat.cast_def, div_eq_mul_inv, invFn_mk0]
    ext <;> simp only [mul_c0, mul_c1, mul_c2, mul_c3, mul_zero, zero_mul, add_zero]
  nnqsmul := (· • ·)
  nnqsmul_def q a := by
    ext <;> simp only [smul_c0, smul_c1, smul_c2, smul_c3, mul_c0, mul_c1, mul_c2, mul_c3,
      nnratCast_c0, nnratCast_c1, nnratCast_c2, nnratCast_c3, NNRat.smul_def,
      mul_zero, zero_mul, add_zero]
  qsmul := (· • ·)
  qsmul_def q a := by
    ext <;> simp only [smul_c0, smul_c1, smul_c2, smul_c3, mul_c0, mul_c1, mul_c2, mul_c3,
      ratCast_c0, ratCast_c1, ratCast_c2, ratCast_c3, Rat.smul_def,
      mul_zero, zero_mul, add_zero]
  exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg BinomialExt4.c0 h)⟩

end FieldInst

-- Verify `SMul`, `Module`, and `Algebra` instances on `BinomialExt4` are diamond-free.
private example {W : ℤ} :
    (⟨(inferInstance : CommRing (BinomialExt4 ℤ W)).nsmul⟩ : SMul ℕ (BinomialExt4 ℤ W)) =
      instSMul := by
  with_implicit rfl

private example {W : ℤ} :
    (⟨(inferInstance : CommRing (BinomialExt4 ℤ W)).zsmul⟩ : SMul ℤ (BinomialExt4 ℤ W)) =
      instSMul := by
  with_implicit rfl

private example {W : ℤ} :
    AddCommGroup.toIntModule (BinomialExt4 ℤ W) = Algebra.toModule := by
  with_implicit rfl

private example {W : ℚ} [Fact (Irreducible (Polynomial.X ^ 4 - Polynomial.C W : ℚ[X]))] :
    (NNRat.smulDivisionSemiring : SMul NNRat (BinomialExt4 ℚ W)) = instSMul := by
  with_implicit rfl

private example {W : ℚ} [Fact (Irreducible (Polynomial.X ^ 4 - Polynomial.C W : ℚ[X]))] :
    (Rat.smulDivisionRing : SMul ℚ (BinomialExt4 ℚ W)) = instSMul := by
  with_implicit rfl

private example {W : ℚ} [Fact (Irreducible (Polynomial.X ^ 4 - Polynomial.C W : ℚ[X]))] :
    (DivisionRing.toRatAlgebra : Algebra ℚ (BinomialExt4 ℚ W)) = instAlgebra := by
  with_implicit rfl

end Cslib.BinomialExt4
