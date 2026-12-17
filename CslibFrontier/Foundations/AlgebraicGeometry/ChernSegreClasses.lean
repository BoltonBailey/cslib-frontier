/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Exp

import CslibFrontier.Foundations.Data.Multiset.Esymm
import CslibFrontier.Foundations.RingTheory.PowerSeries.Log
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Finsupp.Multiset
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Formal Chern and Segre Classes, Whitney Sum, Splitting Principle, and Characteristic Genera

Pure-algebraic formal power-series infrastructure for formal Chern classes, Segre classes, the
Whitney sum formula, line-bundle tensor twists, split-root Vieta vanishing, algebraic
double-bundle splitting transfer, Hirzebruch multiplicative sequences, Newton's identities and the
formal Chern character, and the universal Todd class over arbitrary commutative rings and
`ℚ`-algebras, without importing `Complex` (`Real` enters transitively via
`Mathlib.NumberTheory.Bernoulli`). Downstream consumers in intersection theory / Riemann–Roch
and `CslibFrontierResults/` registration are tracked in `#17922`.

## Main definitions

* `Cslib.ForMathlib.AlgebraicGeometry.ChernSegre.totalChern`: normalized formal total Chern series
  `1 + ∑_{k ≥ 1} c_k X^k` in `PowerSeries R`.
* `Cslib.ForMathlib.AlgebraicGeometry.ChernSegre.totalSegre`,
  `Cslib.ForMathlib.AlgebraicGeometry.ChernSegre.segreClass`: the formal total Segre series
  `s_t = c_t⁻¹` and its `k`-th Segre class coefficient.
* `Cslib.ForMathlib.AlgebraicGeometry.ChernSegre.extendChern`,
  `Cslib.ForMathlib.AlgebraicGeometry.ChernSegre.whitneyChernTuple`: extension of rank-`r` Chern
  tuples `Fin r → R` to `ℕ → R` (with `0 ↦ 1` and `k > r ↦ 0`) and their Whitney sum convolution.
* `Cslib.ForMathlib.AlgebraicGeometry.ChernSegre.twistChern`: formal Chern classes of a rank-`r`
  twist by a line bundle with first Chern class `l`.
* `Cslib.ForMathlib.AlgebraicGeometry.ChernSegre.splitTotalChern`: total Chern polynomial
  `∏ i, (1 + x_i X)` of a split bundle with Chern roots `x : ι → R`.
* `Cslib.ForMathlib.AlgebraicGeometry.ChernSegre.mulGenus`,
  `Cslib.ForMathlib.AlgebraicGeometry.ChernSegre.universalMulGenus`: Hirzebruch multiplicative
  sequences on Chern roots and their universal extensions to arbitrary rank-`r` Chern tuples.
* `Cslib.ForMathlib.AlgebraicGeometry.ChernSegre.newtonPowerSum`,
  `Cslib.ForMathlib.AlgebraicGeometry.ChernSegre.chernChar`,
  `Cslib.ForMathlib.AlgebraicGeometry.ChernSegre.splitChernChar`: Newton power-sum classes extracted
  from `PowerSeries.logOf (totalChern c)`, the universal Chern character, and the exponential Chern
  character on split roots.
* `Cslib.ForMathlib.AlgebraicGeometry.ChernSegre.splitTodd`,
  `Cslib.ForMathlib.AlgebraicGeometry.ChernSegre.totalTodd`: the split and universal Todd classes
  built from Mathlib's `bernoulli'PowerSeries`.

## Main results

* `Cslib.ForMathlib.AlgebraicGeometry.ChernSegre.segreClass_succ_eq`,
  `totalSegre_totalChern_segreClass`: Segre recursion and Chern–Segre involution.
* `Cslib.ForMathlib.AlgebraicGeometry.ChernSegre.totalSegre_mul`,
  `totalSegre_dual`, `segreClass_dual`: Whitney multiplicativity of Segre classes and dual sign
  laws `s(E^∨)(X) = s(E)(-X)` and `s_k(E^∨) = (-1)^k s_k(E)`.
* `Cslib.ForMathlib.AlgebraicGeometry.ChernSegre.coeff_splitTotalChern`,
  `segreClass_esymm_eq_hsymm`, `splitTotalChern_add_const`,
  `chernPoly_eval_neg_eq_zero`: identification of split Chern and Segre classes with elementary
  and signed complete homogeneous symmetric polynomials, split line-bundle twist formula, and
  split-root Vieta vanishing at `-x_j`.
* `Cslib.ForMathlib.AlgebraicGeometry.ChernSegre.double_splitting_principle`,
  `totalChern_twist_whitney`: algebraic double-bundle splitting transfer and universal Whitney
  compatibility of twists for arbitrary non-split rank-`r₁`, `r₂` Chern tuples.
* `Cslib.ForMathlib.AlgebraicGeometry.ChernSegre.universalMulGenus_esymm`,
  `evalNegHom_universalMulGenus`, `universalMulGenus_whitney`: agreement of Hirzebruch's universal
  multiplicative genus with root products, sign-flip duality, and general Whitney multiplicativity
  without splitting hypotheses.
* `Cslib.ForMathlib.AlgebraicGeometry.ChernSegre.newton_identity_chern`,
  `chernChar_whitney`, `chernChar_esymm`, `splitChernChar_prod`: formal Newton's identities for
  Chern classes, Whitney additivity of `chernChar`, agreement with `splitChernChar`, and tensor
  product multiplicativity on split roots.
* `Cslib.ForMathlib.AlgebraicGeometry.ChernSegre.totalTodd_whitney`,
  `totalTodd_dual`, `coeff_one_totalTodd`, `coeff_two_totalTodd`, `coeff_three_totalTodd`,
  `splitTodd_mul_alternating_exp_neg`: universal Whitney multiplicativity and dual-bundle identity
  `td(E^∨) = exp(-c_1 X) td(E)` for `totalTodd`, explicit low-degree formulas, and the alternating
  exponential product identity for `splitTodd`.

## References

* W. Fulton, *Intersection Theory*, 2nd ed. [Fulton1998], formal Chern and Segre classes,
  Whitney sum formula, and splitting principle.
* F. Hirzebruch, *Topological Methods in Algebraic Geometry*, 3rd ed. (1995 Springer reprint)
  [Hirzebruch1966], multiplicative sequences, Chern character, and Todd genus.
* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed. [Macdonald1995],
  elementary/complete homogeneous symmetric functions and Newton's identities.
-/

assert_not_exists Complex

public section

noncomputable section

namespace Cslib.ForMathlib.AlgebraicGeometry.ChernSegre

open scoped BigOperators
open Finset _root_.PowerSeries

/-! ### 1. Formal Total Chern and Segre Series -/

section ChernSegreSeries

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Normalized formal total Chern series `1 + ∑_{k ≥ 1} c_k X^k` associated with a sequence
`c : ℕ → R`. -/
def totalChern (c : ℕ → R) : PowerSeries R :=
  PowerSeries.mk fun k => if k = 0 then 1 else c k

/-- Coefficient formula for `totalChern c`. -/
theorem coeff_totalChern (c : ℕ → R) (k : ℕ) :
    coeff k (totalChern c) = if k = 0 then 1 else c k := by
  dsimp only [totalChern]
  rw [coeff_mk]

@[simp]
theorem coeff_zero_totalChern (c : ℕ → R) : coeff 0 (totalChern c) = 1 := by
  simp [coeff_totalChern]

@[simp]
theorem constantCoeff_totalChern (c : ℕ → R) : constantCoeff (totalChern c) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_zero_totalChern]

@[simp]
theorem coeff_succ_totalChern (c : ℕ → R) (k : ℕ) :
    coeff (k + 1) (totalChern c) = c (k + 1) := by
  simp [coeff_totalChern]

/-- Coefficient of `totalChern c` at any positive degree `k > 0`. -/
theorem coeff_totalChern_of_pos (c : ℕ → R) {k : ℕ} (hk : 0 < k) :
    coeff k (totalChern c) = c k := by
  simp [coeff_totalChern, hk.ne']

/-- Every normalized total Chern series is a unit in `PowerSeries R`. -/
theorem isUnit_totalChern (c : ℕ → R) : IsUnit (totalChern c) :=
  isUnit_iff_constantCoeff.mpr (by simp)

@[simp]
theorem totalChern_zero : totalChern (0 : ℕ → R) = 1 := by
  ext k
  cases k <;> simp

/-- `totalChern` commutes with coefficient-ring homomorphisms. -/
theorem totalChern_map (f : R →+* S) (c : ℕ → R) :
    (totalChern c).map f = totalChern (f ∘ c) := by
  ext k
  cases k <;> simp

/-- Formal total Segre series `s_t = c_t⁻¹` inverse to `totalChern c`. -/
def totalSegre (c : ℕ → R) : PowerSeries R :=
  invOfUnit (totalChern c) 1

/-- The `k`-th formal Segre class `s_k` associated with `c : ℕ → R`. -/
def segreClass (c : ℕ → R) (k : ℕ) : R :=
  coeff k (totalSegre c)

/-- Definitional coefficient equation relating `totalSegre` and `segreClass`. -/
theorem coeff_totalSegre (c : ℕ → R) (k : ℕ) :
    coeff k (totalSegre c) = segreClass c k := by
  rfl

@[simp]
theorem totalChern_mul_totalSegre (c : ℕ → R) : totalChern c * totalSegre c = 1 := by
  unfold totalSegre
  rw [mul_invOfUnit _ 1 (by simp)]

@[simp]
theorem totalSegre_mul_totalChern (c : ℕ → R) : totalSegre c * totalChern c = 1 := by
  unfold totalSegre
  rw [invOfUnit_mul _ 1 (by simp)]

@[simp]
theorem constantCoeff_totalSegre (c : ℕ → R) : constantCoeff (totalSegre c) = 1 := by
  unfold totalSegre
  rw [constantCoeff_invOfUnit]
  simp

@[simp]
theorem segreClass_zero (c : ℕ → R) : segreClass c 0 = 1 := by
  unfold segreClass
  rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_totalSegre]

/-- `totalSegre c` equals `totalChern (segreClass c)`. -/
theorem totalSegre_eq_totalChern (c : ℕ → R) :
    totalSegre c = totalChern (segreClass c) := by
  ext k
  cases k with
  | zero => simp
  | succ k => simp [coeff_totalSegre]

/-- Vanishing convolution between formal Chern and Segre classes in positive degree `k > 0`. -/
theorem sum_totalChern_mul_segreClass (c : ℕ → R) {k : ℕ} (hk : 0 < k) :
    ∑ p ∈ antidiagonal k, coeff p.1 (totalChern c) * segreClass c p.2 = 0 := by
  have h := congrArg (coeff k) (totalChern_mul_totalSegre c)
  rw [coeff_mul, coeff_one, ite_eq_right hk.ne'] at h
  exact h

/-- Recursive formula expressing `segreClass c (k + 1)` in terms of lower Segre and Chern
classes. -/
theorem segreClass_succ_eq (c : ℕ → R) (k : ℕ) :
    segreClass c (k + 1) = -∑ i ∈ range (k + 1), c (i + 1) * segreClass c (k - i) := by
  have h := sum_totalChern_mul_segreClass c (Nat.succ_pos k)
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ'] at h
  simp only [Nat.sub_zero, coeff_zero_totalChern, one_mul, coeff_succ_totalChern] at h
  have h' : ∑ i ∈ range (k + 1), c (i + 1) * segreClass c (k - i) + segreClass c (k + 1) = 0 := by
    simpa only [Nat.succ_sub_succ] using h
  exact eq_neg_of_add_eq_zero_right h'

@[simp]
theorem segreClass_one (c : ℕ → R) : segreClass c 1 = -c 1 := by
  simp [segreClass_succ_eq]

@[simp]
theorem segreClass_two (c : ℕ → R) : segreClass c 2 = c 1 ^ 2 - c 2 := by
  rw [segreClass_succ_eq, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.zero_add, Nat.sub_zero, Nat.sub_one, Nat.pred_succ, segreClass_one,
    segreClass_zero, mul_one]
  ring

/-- Uniqueness of the multiplicative inverse `totalSegre c` to `totalChern c`. -/
theorem totalSegre_unique {c : ℕ → R} {s : PowerSeries R} (h : totalChern c * s = 1) :
    s = totalSegre c := by
  calc
    s = totalSegre c * totalChern c * s := by rw [totalSegre_mul_totalChern, one_mul]
    _ = totalSegre c * (totalChern c * s) := mul_assoc _ _ _
    _ = totalSegre c := by rw [h, mul_one]

/-- Involution law: the total Segre series of `segreClass c` recovers `totalChern c`. -/
@[simp]
theorem totalSegre_totalChern_segreClass (c : ℕ → R) :
    totalSegre (segreClass c) = totalChern c := by
  symm
  apply totalSegre_unique
  rw [← totalSegre_eq_totalChern, totalSegre_mul_totalChern]

/-- `totalSegre` commutes with coefficient-ring homomorphisms. -/
theorem totalSegre_map (f : R →+* S) (c : ℕ → R) :
    (totalSegre c).map f = totalSegre (f ∘ c) := by
  refine totalSegre_unique (c := f ∘ c) ?_
  rw [← totalChern_map, ← map_mul, totalChern_mul_totalSegre, map_one]

/-- `segreClass` commutes with coefficient-ring homomorphisms. -/
theorem segreClass_map (f : R →+* S) (c : ℕ → R) (k : ℕ) :
    f (segreClass c k) = segreClass (f ∘ c) k := by
  rw [← coeff_totalSegre, ← coeff_map, totalSegre_map, coeff_totalSegre]

end ChernSegreSeries

/-! ### 2. Whitney Sum, Dual Bundles, Rank-r Tuples, and Line-Bundle Twists -/

section WhitneyDualTwist

variable {R : Type*} [CommRing R]

/-- Whitney multiplicativity of formal total Segre series: `s(E ⊕ F) = s(E) · s(F)`. -/
theorem totalSegre_mul (c₁ c₂ : ℕ → R) :
    totalSegre (fun k => coeff k (totalChern c₁ * totalChern c₂)) =
      totalSegre c₁ * totalSegre c₂ := by
  symm
  refine totalSegre_unique (c := fun k => coeff k (totalChern c₁ * totalChern c₂)) ?_
  have hmul : totalChern (fun k => coeff k (totalChern c₁ * totalChern c₂)) =
      totalChern c₁ * totalChern c₂ := by
    ext k
    cases k <;> simp [coeff_zero_eq_constantCoeff_apply]
  rw [hmul]
  calc
    totalChern c₁ * totalChern c₂ * (totalSegre c₁ * totalSegre c₂) =
        (totalChern c₁ * totalSegre c₁) * (totalChern c₂ * totalSegre c₂) := by ring
    _ = 1 := by simp

/-- Whitney convolution formula for individual Segre classes. -/
theorem segreClass_mul (c₁ c₂ : ℕ → R) (k : ℕ) :
    segreClass (fun m => coeff m (totalChern c₁ * totalChern c₂)) k =
      ∑ p ∈ antidiagonal k, segreClass c₁ p.1 * segreClass c₂ p.2 := by
  rw [← coeff_totalSegre, totalSegre_mul, coeff_mul]
  rfl

/-- Quotient relation recovering `totalChern c₂` from
`totalChern c = totalChern c₁ * totalChern c₂`. -/
theorem totalChern_eq_mul_totalSegre_of_mul {c c₁ c₂ : ℕ → R}
    (h : totalChern c = totalChern c₁ * totalChern c₂) :
    totalChern c₂ = totalChern c * totalSegre c₁ := by
  rw [h, mul_assoc, mul_comm (totalChern c₂), ← mul_assoc, totalChern_mul_totalSegre, one_mul]

/-- Dual-bundle sign law for total Chern series: substituting `X ↦ -X` multiplies `c_k` by
`(-1)^k`. -/
theorem totalChern_dual (c : ℕ → R) :
    evalNegHom (totalChern c) = totalChern (fun k => (-1 : R) ^ k * c k) := by
  ext k
  cases k <;> simp [evalNegHom, coeff_rescale]

/-- Dual-bundle sign law for total Segre series: substituting `X ↦ -X` corresponds to negating
odd Chern classes. -/
theorem totalSegre_dual (c : ℕ → R) :
    evalNegHom (totalSegre c) = totalSegre (fun k => (-1 : R) ^ k * c k) := by
  refine totalSegre_unique (c := fun k => (-1 : R) ^ k * c k) ?_
  rw [← totalChern_dual, ← map_mul, totalChern_mul_totalSegre, map_one]

/-- Dual-bundle sign law for `k`-th Segre classes: `s_k(E^∨) = (-1)^k s_k(E)`. -/
theorem segreClass_dual (c : ℕ → R) (k : ℕ) :
    segreClass (fun m => (-1 : R) ^ m * c m) k = (-1 : R) ^ k * segreClass c k := by
  rw [← coeff_totalSegre, ← totalSegre_dual]
  simp [evalNegHom, coeff_rescale, coeff_totalSegre]

/-- Extend a finite rank-`r` Chern tuple `c : Fin r → R` (`c_1, …, c_r`) to `ℕ → R` by setting
`0 ↦ 1`, `k ↦ c (k - 1)` for `1 ≤ k ≤ r`, and `k ↦ 0` for `r < k`. -/
def extendChern {r : ℕ} (c : Fin r → R) (k : ℕ) : R :=
  if h : 1 ≤ k ∧ k ≤ r then c ⟨k - 1, by omega⟩ else if k = 0 then 1 else 0

/-- Definitional equation for `extendChern`. -/
theorem extendChern_apply {r : ℕ} (c : Fin r → R) (k : ℕ) :
    extendChern c k =
      if h : 1 ≤ k ∧ k ≤ r then c ⟨k - 1, by omega⟩ else if k = 0 then 1 else 0 := by
  rfl

@[simp]
theorem extendChern_zero {r : ℕ} (c : Fin r → R) : extendChern c 0 = 1 := by
  unfold extendChern
  simp

@[simp]
theorem extendChern_succ {r : ℕ} (c : Fin r → R) (i : Fin r) :
    extendChern c (i.val + 1) = c i := by
  have hi : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ r := ⟨Nat.succ_pos _, i.isLt⟩
  unfold extendChern
  simp [hi]

/-- `extendChern c k` vanishes above the bundle rank `r`. -/
theorem extendChern_of_gt {r : ℕ} (c : Fin r → R) {k : ℕ} (hk : r < k) :
    extendChern c k = 0 := by
  have h1 : ¬(1 ≤ k ∧ k ≤ r) := by omega
  have h2 : k ≠ 0 := by omega
  unfold extendChern
  simp [h1, h2]

/-- `extendChern` commutes with ring homomorphisms. -/
theorem extendChern_map {S : Type*} [CommRing S] (f : R →+* S) {r : ℕ} (c : Fin r → R) (k : ℕ) :
    f (extendChern c k) = extendChern (f ∘ c) k := by
  unfold extendChern
  split_ifs <;> simp

private theorem comp_extendChern_map {S : Type*} [CommRing S] (f : R →+* S) {r : ℕ}
    (c : Fin r → R) : f ∘ extendChern c = extendChern (f ∘ c) :=
  funext fun k => extendChern_map f c k

/-- Whitney sum of two finite-rank Chern tuples `c₁ : Fin r₁ → R` and `c₂ : Fin r₂ → R` as a
rank-`(r₁ + r₂)` Chern tuple. -/
def whitneyChernTuple {r₁ r₂ : ℕ} (c₁ : Fin r₁ → R) (c₂ : Fin r₂ → R) :
    Fin (r₁ + r₂) → R :=
  fun i => coeff (i.val + 1) (totalChern (extendChern c₁) * totalChern (extendChern c₂))

/-- Definitional coefficient equation for `whitneyChernTuple`. -/
theorem whitneyChernTuple_apply {r₁ r₂ : ℕ} (c₁ : Fin r₁ → R) (c₂ : Fin r₂ → R)
    (i : Fin (r₁ + r₂)) :
    whitneyChernTuple c₁ c₂ i =
      coeff (i.val + 1) (totalChern (extendChern c₁) * totalChern (extendChern c₂)) := by
  rfl

private theorem coeff_totalChern_extend_gt {r : ℕ} (c : Fin r → R) {k : ℕ} (hk : r < k) :
    coeff k (totalChern (extendChern c)) = 0 := by
  cases k with
  | zero => omega
  | succ k => simp [extendChern_of_gt c hk]

/-- The total Chern series of `whitneyChernTuple c₁ c₂` is the product of the individual total
Chern series. -/
theorem totalChern_whitneyChernTuple {r₁ r₂ : ℕ} (c₁ : Fin r₁ → R) (c₂ : Fin r₂ → R) :
    totalChern (extendChern (whitneyChernTuple c₁ c₂)) =
      totalChern (extendChern c₁) * totalChern (extendChern c₂) := by
  ext k
  cases k with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ k =>
    by_cases hk : k + 1 ≤ r₁ + r₂
    · unfold whitneyChernTuple extendChern
      simp [hk]
    · rw [coeff_succ_totalChern, extendChern_of_gt _ (by omega), coeff_mul]
      refine Eq.symm (Finset.sum_eq_zero fun p hp => ?_)
      rw [mem_antidiagonal] at hp
      by_cases h1 : r₁ < p.1
      · rw [coeff_totalChern_extend_gt c₁ h1, zero_mul]
      · rw [coeff_totalChern_extend_gt c₂ (by omega), mul_zero]

/-- `whitneyChernTuple` commutes with ring homomorphisms. -/
theorem whitneyChernTuple_map {S : Type*} [CommRing S] (f : R →+* S) {r₁ r₂ : ℕ}
    (c₁ : Fin r₁ → R) (c₂ : Fin r₂ → R) :
    f ∘ whitneyChernTuple c₁ c₂ = whitneyChernTuple (f ∘ c₁) (f ∘ c₂) := funext fun i => by
  unfold whitneyChernTuple
  simp [← coeff_map, map_mul, totalChern_map, comp_extendChern_map]

/-- Formal `k`-th Chern class of the tensor product `E ⊗ L` of a rank-`r` bundle with Chern
classes `c : ℕ → R` and a line bundle with first Chern class `l : R`. The sum is restricted to
`i ≤ min r k` so higher dummy indices `i > r` do not enter through truncated subtraction. -/
def twistChern (r : ℕ) (c : ℕ → R) (l : R) (k : ℕ) : R :=
  ∑ i ∈ range (min r k + 1),
    ((r - i).choose (k - i) : R) * (if i = 0 then 1 else c i) * l ^ (k - i)

/-- Definitional formula for `twistChern`. -/
theorem twistChern_apply (r : ℕ) (c : ℕ → R) (l : R) (k : ℕ) :
    twistChern r c l k =
      ∑ i ∈ range (min r k + 1),
        ((r - i).choose (k - i) : R) * (if i = 0 then 1 else c i) * l ^ (k - i) := by
  rfl

@[simp]
theorem twistChern_zero (r : ℕ) (c : ℕ → R) (l : R) : twistChern r c l 0 = 1 := by
  unfold twistChern
  simp

@[simp]
theorem twistChern_zero_rank (c : ℕ → R) (l : R) {k : ℕ} (hk : 0 < k) :
    twistChern 0 c l k = 0 := by
  unfold twistChern
  simp [Nat.choose_eq_zero_of_lt hk]

@[simp]
theorem twistChern_one {r : ℕ} (hr : 1 ≤ r) (c : ℕ → R) (l : R) :
    twistChern r c l 1 = c 1 + (r : R) * l := by
  rw [twistChern_apply, Nat.min_eq_right hr, Finset.sum_range_succ, Finset.sum_range_one]
  simp [add_comm]

/-- `twistChern` commutes with ring homomorphisms. -/
theorem twistChern_map {S : Type*} [CommRing S] (f : R →+* S) (r : ℕ) (c : ℕ → R) (l : R)
    (k : ℕ) : f (twistChern r c l k) = twistChern r (f ∘ c) (f l) k := by
  unfold twistChern
  simp only [map_sum, map_mul, map_natCast, map_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

private theorem comp_twistChern_map {S : Type*} [CommRing S] (f : R →+* S) (r : ℕ)
    (c : ℕ → R) (l : R) : f ∘ twistChern r c l = twistChern r (f ∘ c) (f l) :=
  funext fun k => twistChern_map f r c l k

end WhitneyDualTwist

/-! ### 3. Split Bundles, Chern Roots, Segre–`hsymm`, and Split-Root Vieta Vanishing -/

section SplitBundles

variable {R : Type*} [CommRing R]

/-- Formal total Chern polynomial `∏ i, (1 + x_i X)` of a split rank-`|ι|` bundle with Chern
roots `x : ι → R`. -/
def splitTotalChern {ι : Type*} [Fintype ι] (x : ι → R) : PowerSeries R :=
  ∏ i : ι, (1 + C (x i) * X)

/-- Definitional product formula for `splitTotalChern`. -/
theorem splitTotalChern_eq {ι : Type*} [Fintype ι] (x : ι → R) :
    splitTotalChern x = ∏ i : ι, (1 + C (x i) * X) := by
  rfl

/-- The `k`-th coefficient of `splitTotalChern x` is the `k`-th elementary symmetric function of
the Chern roots `x`. -/
theorem coeff_splitTotalChern {ι : Type*} [Fintype ι] (x : ι → R) (k : ℕ) :
    coeff k (splitTotalChern x) = (Finset.univ.val.map x).esymm k := by
  classical
  rw [splitTotalChern_eq, Finset.prod_one_add, map_sum, Finset.esymm_map_val]
  have hterm : ∀ t : Finset ι,
      coeff k (∏ i ∈ t, (C (x i) * X)) =
        if t.card = k then ∏ i ∈ t, x i else 0 := by
    intro t
    have hprod : (∏ i ∈ t, (C (x i) * X : PowerSeries R)) =
        C (∏ i ∈ t, x i) * X ^ t.card := by
      rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_const]
    rw [hprod, coeff_C_mul_X_pow]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rfl
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.powersetCard_eq_filter]

/-- `splitTotalChern x` equals `totalChern` of the elementary symmetric functions of `x`. -/
theorem splitTotalChern_eq_totalChern {ι : Type*} [Fintype ι] (x : ι → R) :
    splitTotalChern x = totalChern (fun k => (Finset.univ.val.map x).esymm k) := by
  ext k
  cases k <;> simp [coeff_splitTotalChern]

/-- `splitTotalChern` turns disjoint sums of root families into products. -/
theorem splitTotalChern_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : ι → R) (y : κ → R) :
    splitTotalChern (Sum.elim x y) = splitTotalChern x * splitTotalChern y := by
  simp [splitTotalChern_eq, Fintype.prod_sum_type]

/-- Negating the Chern roots corresponds to `evalNegHom` (`X ↦ -X`) on `splitTotalChern`. -/
theorem splitTotalChern_neg {ι : Type*} [Fintype ι] (x : ι → R) :
    splitTotalChern (-x) = evalNegHom (splitTotalChern x) := by
  simp only [splitTotalChern_eq, Pi.neg_apply, evalNegHom, map_prod, map_add, map_one, map_mul,
    rescale_X]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hC : rescale (-1 : R) (C (x i)) = C (x i) := by
    ext k
    cases k <;> simp [coeff_rescale]
  have hC1 : (C (-1 : R) : PowerSeries R) = -1 := by rw [map_neg, map_one]
  rw [hC, hC1, map_neg, neg_mul, neg_one_mul, mul_neg]

private theorem one_add_C_mul_X_mul_mk_neg_pow (a : R) :
    (1 + C a * X) * PowerSeries.mk (fun n => (-a) ^ n) = 1 := by
  have h := congrArg (rescale a) (mk_neg_one_pow_mul_one_add_eq_one R)
  rw [map_mul, map_one, rescale_mk, map_add, map_one, rescale_X, mul_comm] at h
  convert h using 2
  ext n
  rw [coeff_mk, coeff_mk, ← mul_pow, mul_neg_one]

/-- Total Segre series of a split bundle factored into geometric series `∑ (-x_i X)^n`. -/
theorem totalSegre_splitTotalChern {ι : Type*} [Fintype ι] (x : ι → R) :
    totalSegre (fun k => (Finset.univ.val.map x).esymm k) =
      ∏ i : ι, PowerSeries.mk fun n => (-x i) ^ n := by
  symm
  refine totalSegre_unique (c := fun k => (Finset.univ.val.map x).esymm k) ?_
  rw [← splitTotalChern_eq_totalChern, splitTotalChern_eq, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => one_add_C_mul_X_mul_mk_neg_pow (x i)

/-- The `k`-th Segre class of the universal elementary symmetric polynomials equals
`(-1)^k * MvPolynomial.hsymm ι R k`. -/
theorem segreClass_esymm_eq_hsymm (ι : Type*) [Fintype ι] [DecidableEq ι] (R : Type*)
    [CommRing R] (k : ℕ) :
    segreClass (fun m => MvPolynomial.esymm ι R m) k =
      (-1 : MvPolynomial ι R) ^ k * MvPolynomial.hsymm ι R k := by
  have hes : (fun m => (Finset.univ.val.map (MvPolynomial.X : ι → MvPolynomial ι R)).esymm m) =
      MvPolynomial.esymm ι R := (MvPolynomial.esymm_eq_multiset_esymm ι R).symm
  rw [← coeff_totalSegre, ← hes, totalSegre_splitTotalChern, coeff_prod]
  simp only [coeff_mk]
  rw [MvPolynomial.hsymm, Finset.mul_sum]
  refine Finset.sum_bij
    (fun l hl => (Sym.equivNatSum ι k).symm ⟨l, by
      simpa [Finsupp.sum_fintype] using (Finset.mem_finsuppAntidiag.mp hl).1⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun l₁ hl₁ l₂ hl₂ h => congrArg Subtype.val ((Sym.equivNatSum ι k).symm.injective h))
    (fun s _ => ⟨(Sym.equivNatSum ι k s : ι →₀ ℕ), Finset.mem_finsuppAntidiag.mpr
      ⟨by
        have hs := (Sym.equivNatSum ι k s).property
        rw [Finsupp.sum_fintype _ (fun _ => id) (fun _ => rfl)] at hs
        exact hs,
        fun _ _ => Finset.mem_univ _⟩, by simp⟩)
    (fun l hl => ?_)
  have hsum : ∑ i : ι, l i = k := (Finset.mem_finsuppAntidiag.mp hl).1
  have hneg : (∏ i : ι, (-MvPolynomial.X i : MvPolynomial ι R) ^ l i) =
      (-1 : MvPolynomial ι R) ^ k * ∏ i : ι, (MvPolynomial.X i : MvPolynomial ι R) ^ l i := by
    have hfac : ∀ i : ι, (-MvPolynomial.X i : MvPolynomial ι R) ^ l i =
        (-1 : MvPolynomial ι R) ^ l i * (MvPolynomial.X i : MvPolynomial ι R) ^ l i :=
      fun i => by rw [← neg_one_mul, mul_pow]
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum]
  have hsym : (((Sym.equivNatSum ι k).symm ⟨l, by
      simpa [Finsupp.sum_fintype] using (Finset.mem_finsuppAntidiag.mp hl).1⟩).val) =
      Finsupp.toMultiset l := rfl
  rw [hneg, hsym, Finsupp.toMultiset_map, Finsupp.prod_toMultiset,
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]

private theorem coeff_one_add_C_mul_X_pow (a : R) (m j : ℕ) :
    coeff j ((1 + C a * X) ^ m) = (m.choose j : R) * a ^ j := by
  have hpoly : (1 + C a * X : PowerSeries R) ^ m =
      rescale a (((1 + Polynomial.X : Polynomial R) ^ m : Polynomial R) : PowerSeries R) := by
    simp [Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X]
  rw [hpoly, coeff_rescale, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow, mul_comm]

private theorem splitTotalChern_add_const_eq {ι : Type*} [Fintype ι] (x : ι → R) (l : R) :
    splitTotalChern (fun i => x i + l) =
      ∑ i ∈ range (Fintype.card ι + 1),
        C ((Finset.univ.val.map x).esymm i) * X ^ i * (1 + C l * X) ^ (Fintype.card ι - i) := by
  let s : Multiset (PowerSeries R) := Finset.univ.val.map fun i => C (x i) * X
  have hvieta := congrArg (Polynomial.evalRingHom (1 + C l * X))
    (Multiset.prod_X_add_C_eq_sum_esymm s)
  have hlhs : Polynomial.evalRingHom (1 + C l * X)
      (s.map fun r => Polynomial.X + Polynomial.C r).prod =
      splitTotalChern (fun i => x i + l) := by
    rw [splitTotalChern_eq, Polynomial.coe_evalRingHom, Polynomial.eval_multiset_prod]
    simp only [s, Multiset.map_map, Function.comp_def, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C, Finset.prod_eq_multiset_prod]
    congr 1
    refine Multiset.map_congr rfl fun i _ => ?_
    rw [map_add]; ring
  have hesymm : ∀ i, s.esymm i = C ((Finset.univ.val.map x).esymm i) * X ^ i := fun i => by
    have hm : s = ((Finset.univ.val.map x).map (C : R →+* PowerSeries R)).map
        ((X : PowerSeries R) • ·) := by
      simp [s, Multiset.map_map, smul_eq_mul, mul_comm]
    have hmap : ((Finset.univ.val.map x).map (C : R →+* PowerSeries R)).esymm i =
        C ((Finset.univ.val.map x).esymm i) := by
      simp [Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map,
        map_multiset_sum, map_multiset_prod]
    rw [hm, ← Multiset.pow_smul_esymm, hmap, smul_eq_mul, mul_comm]
  rw [hlhs] at hvieta
  rw [hvieta, map_sum]
  simp only [s, Multiset.card_map, Finset.card_val, Finset.card_univ, map_mul, map_pow,
    Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X, hesymm]

/-- Line-bundle tensor twist formula for split bundles: adding `l` to every Chern root transforms
the total Chern series via `twistChern`. -/
theorem splitTotalChern_add_const {ι : Type*} [Fintype ι] (x : ι → R) (l : R) :
    splitTotalChern (fun i => x i + l) =
      totalChern (twistChern (Fintype.card ι) (fun k => (Finset.univ.val.map x).esymm k) l) := by
  have hprod := splitTotalChern_add_const_eq x l
  ext k
  cases k with
  | zero =>
    rw [coeff_zero_totalChern, splitTotalChern_eq, coeff_zero_eq_constantCoeff_apply, map_prod]
    exact Finset.prod_eq_one fun i _ => by simp
  | succ k =>
    rw [hprod, map_sum, coeff_succ_totalChern, twistChern_apply]
    have hlhs : ∀ i, coeff (k + 1)
        (C ((Finset.univ.val.map x).esymm i) * X ^ i * (1 + C l * X) ^ (Fintype.card ι - i)) =
        if i ≤ k + 1 then
          ((Fintype.card ι - i).choose (k + 1 - i) : R) *
            (if i = 0 then 1 else (Finset.univ.val.map x).esymm i) * l ^ (k + 1 - i)
        else 0 := by
      intro i
      rw [mul_right_comm _ (X ^ i), coeff_mul_X_pow']
      split_ifs with hk h0
      · subst h0; simp [coeff_one_add_C_mul_X_pow]
      · rw [coeff_C_mul, coeff_one_add_C_mul_X_pow]; ring
      · rfl
    simp_rw [hlhs]
    rw [← Finset.sum_subset (s₁ := range (min (Fintype.card ι) (k + 1) + 1))
      (Finset.range_mono (Nat.succ_le_succ (Nat.min_le_left _ _)))]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i ≤ k + 1 := (Nat.le_of_lt_succ (mem_range.mp hi)).trans (Nat.min_le_right _ _)
      simp [hik]
    · intro i hi hni
      rw [mem_range] at hi hni
      have hnk : ¬ i ≤ k + 1 := by omega
      simp [hnk]

/-- Split-root Vieta vanishing identity (algebraic step toward projective bundle relations,
`#17922`): evaluating `∑_{k=0}^r e_k(x) ξ^{r-k}` at `ξ = -x_j` gives `0`. -/
theorem chernPoly_eval_neg_eq_zero {ι : Type*} [Fintype ι] (x : ι → R) (j : ι) :
    ∑ k ∈ range (Fintype.card ι + 1),
      (Finset.univ.val.map x).esymm k * (-x j) ^ (Fintype.card ι - k) = 0 := by
  have hvieta := congrArg (Polynomial.evalRingHom (-x j))
    (Multiset.prod_X_add_C_eq_sum_esymm (Finset.univ.val.map x))
  have hlhs : Polynomial.evalRingHom (-x j)
      ((Finset.univ.val.map x).map fun r => Polynomial.X + Polynomial.C r).prod = 0 := by
    rw [Polynomial.coe_evalRingHom, Polynomial.eval_multiset_prod]
    simp only [Multiset.map_map, Function.comp_def, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C, ← Finset.prod_eq_multiset_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (neg_add_cancel (x j))
  rw [hlhs, map_sum] at hvieta
  simpa only [Multiset.card_map, Finset.card_val, Finset.card_univ, map_mul, map_pow,
    Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X] using hvieta.symm

end SplitBundles

/-! ### 4. Formal Splitting Principle and Universal Polynomial Transfer -/

section SplittingPrinciple

variable {R : Type*} [CommRing R]

private def doubleEsymmHom (r₁ r₂ : ℕ) (R : Type*) [CommRing R] :
    MvPolynomial (Fin r₁ ⊕ Fin r₂) R →ₐ[R] MvPolynomial (Fin r₁ ⊕ Fin r₂) R :=
  MvPolynomial.aeval (Sum.elim
    (fun i : Fin r₁ => MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin r₁) R (i + 1)))
    (fun j : Fin r₂ => MvPolynomial.rename Sum.inr (MvPolynomial.esymm (Fin r₂) R (j + 1))))

private theorem doubleEsymmHom_injective (r₁ r₂ : ℕ) (R : Type*) [CommRing R] :
    Function.Injective (doubleEsymmHom r₁ r₂ R) := by
  let e := MvPolynomial.sumAlgEquiv R (Fin r₁) (Fin r₂)
  let φ₁ : MvPolynomial (Fin r₁) (MvPolynomial (Fin r₂) R) →ₐ[MvPolynomial (Fin r₂) R]
      MvPolynomial (Fin r₁) (MvPolynomial (Fin r₂) R) :=
    (Subalgebra.val _).comp (MvPolynomial.esymmAlgHom (Fin r₁) (MvPolynomial (Fin r₂) R) r₁)
  let φ₂ : MvPolynomial (Fin r₂) R →ₐ[R] MvPolynomial (Fin r₂) R :=
    (Subalgebra.val _).comp (MvPolynomial.esymmAlgHom (Fin r₂) R r₂)
  let ψ : MvPolynomial (Fin r₁ ⊕ Fin r₂) R →ₐ[R] MvPolynomial (Fin r₁ ⊕ Fin r₂) R :=
    e.symm.toAlgHom.comp ((MvPolynomial.mapAlgHom φ₂).comp ((φ₁.restrictScalars R).comp e.toAlgHom))
  have hψ_eq : ψ = doubleEsymmHom r₁ r₂ R := by
    apply MvPolynomial.algHom_ext
    rintro (i | j)
    · have hX : e (MvPolynomial.X (Sum.inl i)) = MvPolynomial.X i := by simp [e]
      have hinl : e.symm (MvPolynomial.esymm (Fin r₁) (MvPolynomial (Fin r₂) R) (i + 1)) =
          MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin r₁) R (i + 1)) := by
        apply e.injective
        rw [AlgEquiv.apply_symm_apply]
        change _ = (e.toAlgHom.comp (MvPolynomial.rename Sum.inl)) _
        rw [MvPolynomial.sumAlgEquiv_comp_rename_inl, MvPolynomial.mapAlgHom_apply,
          MvPolynomial.map_esymm]
      dsimp only [doubleEsymmHom]
      simpa [ψ, hX, MvPolynomial.esymmAlgHom_apply, MvPolynomial.map_esymm,
        φ₁, φ₂] using hinl
    · have hX : e (MvPolynomial.X (Sum.inr j)) = MvPolynomial.C (MvPolynomial.X j) := by simp [e]
      have hinr : e.symm (MvPolynomial.C (MvPolynomial.esymm (Fin r₂) R (j + 1))) =
          MvPolynomial.rename Sum.inr (MvPolynomial.esymm (Fin r₂) R (j + 1)) := by
        apply e.injective
        rw [AlgEquiv.apply_symm_apply]
        change _ = (e.toAlgHom.comp (MvPolynomial.rename Sum.inr)) _
        rw [MvPolynomial.sumAlgEquiv_comp_rename_inr]
        rfl
      dsimp only [doubleEsymmHom]
      simpa [ψ, hX, MvPolynomial.esymmAlgHom_apply, φ₁, φ₂] using hinr
  rw [← hψ_eq]
  have h1 : Function.Injective φ₁ :=
    Subtype.val_injective.comp (MvPolynomial.esymmAlgHom_fin_injective _ le_rfl)
  have h2 : Function.Injective φ₂ :=
    Subtype.val_injective.comp (MvPolynomial.esymmAlgHom_fin_injective R le_rfl)
  have hmap : Function.Injective (MvPolynomial.mapAlgHom (σ := Fin r₁) φ₂) :=
    MvPolynomial.map_injective (φ₂ : MvPolynomial (Fin r₂) R →+* MvPolynomial (Fin r₂) R) h2
  exact e.symm.injective.comp (hmap.comp (h1.comp e.injective))

/-- Algebraic double-bundle splitting transfer (step toward vector-bundle splitting principles,
`#17922`): two polynomials in formal Chern-class variables `(c₁, c₂)` over `Fin r₁ ⊕ Fin r₂`
are equal if they agree after specializing `c₁` and `c₂` to elementary symmetric polynomials in
separate formal root variables `(x₁, …, x_{r₁})` and `(y₁, …, y_{r₂})`. -/
theorem double_splitting_principle {r₁ r₂ : ℕ} (P Q : MvPolynomial (Fin r₁ ⊕ Fin r₂) R)
    (h : MvPolynomial.aeval (Sum.elim
      (fun i : Fin r₁ => MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin r₁) R (i + 1)))
      (fun j : Fin r₂ => MvPolynomial.rename Sum.inr (MvPolynomial.esymm (Fin r₂) R (j + 1)))) P =
      MvPolynomial.aeval (Sum.elim
        (fun i : Fin r₁ => MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin r₁) R (i + 1)))
        (fun j : Fin r₂ =>
          MvPolynomial.rename Sum.inr (MvPolynomial.esymm (Fin r₂) R (j + 1)))) Q) :
    P = Q :=
  doubleEsymmHom_injective r₁ r₂ R h

private theorem doubleEsymmHom_inl (r₁ r₂ : ℕ) (R : Type*) [CommRing R] :
    (doubleEsymmHom r₁ r₂ R).toRingHom ∘ (fun i : Fin r₁ => MvPolynomial.X (Sum.inl i)) =
      fun i => (Finset.univ.val.map (fun a : Fin r₁ =>
        (MvPolynomial.X (Sum.inl a) : MvPolynomial (Fin r₁ ⊕ Fin r₂) R))).esymm (i.val + 1) :=
  funext fun i => by
    dsimp only [Function.comp_apply, doubleEsymmHom]
    change MvPolynomial.aeval _ (MvPolynomial.X (Sum.inl i)) = _
    rw [MvPolynomial.aeval_X, Sum.elim_inl, Finset.esymm_map_val]
    simp [MvPolynomial.esymm]

private theorem doubleEsymmHom_inr (r₁ r₂ : ℕ) (R : Type*) [CommRing R] :
    (doubleEsymmHom r₁ r₂ R).toRingHom ∘ (fun j : Fin r₂ => MvPolynomial.X (Sum.inr j)) =
      fun j => (Finset.univ.val.map (fun b : Fin r₂ =>
        (MvPolynomial.X (Sum.inr b) : MvPolynomial (Fin r₁ ⊕ Fin r₂) R))).esymm (j.val + 1) :=
  funext fun j => by
    dsimp only [Function.comp_apply, doubleEsymmHom]
    change MvPolynomial.aeval _ (MvPolynomial.X (Sum.inr j)) = _
    rw [MvPolynomial.aeval_X, Sum.elim_inr, Finset.esymm_map_val]
    simp [MvPolynomial.esymm]

private theorem extendChern_esymm_roots {r : ℕ} (x : Fin r → R) (k : ℕ) :
    extendChern (fun i : Fin r => (Finset.univ.val.map x).esymm (i.val + 1)) k =
      (Finset.univ.val.map x).esymm k := by
  unfold extendChern
  split_ifs with hk h0
  · dsimp only; congr 1; omega
  · subst h0; simp
  · have hlt : (Finset.univ.val.map x).card < k := by
      have hgt : r < k := by omega
      simpa using hgt
    exact (Multiset.esymm_of_card_lt hlt).symm

private theorem whitneyChernTuple_esymm_roots {r₁ r₂ : ℕ} (x : Fin r₁ → R) (y : Fin r₂ → R) :
    whitneyChernTuple
      (fun i : Fin r₁ => (Finset.univ.val.map x).esymm (i.val + 1))
      (fun j : Fin r₂ => (Finset.univ.val.map y).esymm (j.val + 1)) =
      fun m => (Finset.univ.val.map (Sum.elim x y)).esymm (m.val + 1) := by
  have hx : extendChern (fun i : Fin r₁ => (Finset.univ.val.map x).esymm (i.val + 1)) =
      fun k => (Finset.univ.val.map x).esymm k := funext (extendChern_esymm_roots x)
  have hy : extendChern (fun j : Fin r₂ => (Finset.univ.val.map y).esymm (j.val + 1)) =
      fun k => (Finset.univ.val.map y).esymm k := funext (extendChern_esymm_roots y)
  funext m
  rw [whitneyChernTuple_apply, hx, hy, ← splitTotalChern_eq_totalChern x,
    ← splitTotalChern_eq_totalChern y, ← splitTotalChern_sum, coeff_splitTotalChern]

private theorem totalChern_twist_whitney_esymm {r₁ r₂ : ℕ} (x : Fin r₁ → R) (y : Fin r₂ → R)
    (l : R) :
    totalChern (twistChern (r₁ + r₂) (extendChern (whitneyChernTuple
        (fun i : Fin r₁ => (Finset.univ.val.map x).esymm (i.val + 1))
        (fun j : Fin r₂ => (Finset.univ.val.map y).esymm (j.val + 1)))) l) =
      totalChern (twistChern r₁ (extendChern
          (fun i : Fin r₁ => (Finset.univ.val.map x).esymm (i.val + 1))) l) *
        totalChern (twistChern r₂ (extendChern
          (fun j : Fin r₂ => (Finset.univ.val.map y).esymm (j.val + 1))) l) := by
  let z : Fin (r₁ + r₂) → R := Sum.elim x y ∘ finSumFinEquiv.symm
  have hzmap : Finset.univ.val.map z = Finset.univ.val.map (Sum.elim x y) := by
    change Finset.univ.val.map (Sum.elim x y ∘ finSumFinEquiv.symm) = _
    rw [← Multiset.map_map]
    exact congrArg (Multiset.map _)
      (congrArg Finset.val (Finset.map_univ_equiv finSumFinEquiv.symm))
  have hxy : extendChern (whitneyChernTuple
      (fun i : Fin r₁ => (Finset.univ.val.map x).esymm (i.val + 1))
      (fun j : Fin r₂ => (Finset.univ.val.map y).esymm (j.val + 1))) =
      fun k => (Finset.univ.val.map (Sum.elim x y)).esymm k := by
    rw [whitneyChernTuple_esymm_roots]
    funext k
    simpa [hzmap] using extendChern_esymm_roots z k
  have h1 := splitTotalChern_add_const x l
  have h2 := splitTotalChern_add_const y l
  have h12 := splitTotalChern_add_const (Sum.elim x y) l
  have hsum : (fun i : Fin r₁ ⊕ Fin r₂ => Sum.elim x y i + l) =
      Sum.elim (fun i => x i + l) (fun j => y j + l) := by
    funext i; rcases i with _ | _ <;> rfl
  simp only [Fintype.card_fin, Fintype.card_sum] at h1 h2 h12
  rw [funext (extendChern_esymm_roots x), funext (extendChern_esymm_roots y), hxy,
    ← h1, ← h2, ← h12, hsum, splitTotalChern_sum]

/-- Universal line-bundle twist compatibility with Whitney sum for arbitrary non-split rank-`r₁`,
`r₂` Chern tuples `c₁, c₂`. -/
theorem totalChern_twist_whitney {r₁ r₂ : ℕ} (c₁ : Fin r₁ → R) (c₂ : Fin r₂ → R) (l : R) :
    totalChern (twistChern (r₁ + r₂) (extendChern (whitneyChernTuple c₁ c₂)) l) =
      totalChern (twistChern r₁ (extendChern c₁) l) *
        totalChern (twistChern r₂ (extendChern c₂) l) := by
  ext k
  let S := MvPolynomial (Fin r₁ ⊕ Fin r₂) R
  let c₁U : Fin r₁ → S := fun i => MvPolynomial.X (Sum.inl i)
  let c₂U : Fin r₂ → S := fun j => MvPolynomial.X (Sum.inr j)
  let ev : S →+* R := (MvPolynomial.aeval (Sum.elim c₁ c₂)).toRingHom
  have hev₁ : ev ∘ c₁U = c₁ := funext fun i => MvPolynomial.aeval_X (Sum.elim c₁ c₂) (Sum.inl i)
  have hev₂ : ev ∘ c₂U = c₂ := funext fun j => MvPolynomial.aeval_X (Sum.elim c₁ c₂) (Sum.inr j)
  have hevl : ev (MvPolynomial.C l) = l := MvPolynomial.aeval_C (Sum.elim c₁ c₂) l
  have hψl : (doubleEsymmHom r₁ r₂ R).toRingHom (MvPolynomial.C l) = MvPolynomial.C l :=
    AlgHom.commutes _ _
  have hU : coeff k (totalChern (twistChern (r₁ + r₂)
        (extendChern (whitneyChernTuple c₁U c₂U)) (MvPolynomial.C l))) =
      coeff k (totalChern (twistChern r₁ (extendChern c₁U) (MvPolynomial.C l)) *
        totalChern (twistChern r₂ (extendChern c₂U) (MvPolynomial.C l))) := by
    apply double_splitting_principle
    change (doubleEsymmHom r₁ r₂ R).toRingHom _ = (doubleEsymmHom r₁ r₂ R).toRingHom _
    simp only [c₁U, c₂U, ← coeff_map, map_mul, totalChern_map, comp_twistChern_map,
      comp_extendChern_map, whitneyChernTuple_map, doubleEsymmHom_inl, doubleEsymmHom_inr, hψl]
    exact congrArg (coeff k) (totalChern_twist_whitney_esymm _ _ _)
  have hev := congrArg ev hU
  simp only [← coeff_map, map_mul, totalChern_map, comp_twistChern_map, comp_extendChern_map,
    whitneyChernTuple_map, hev₁, hev₂, hevl] at hev
  exact hev

end SplittingPrinciple

/-! ### 5. Hirzebruch Multiplicative Sequences -/

section MultiplicativeGenera

variable {R : Type*} [CommRing R]

/-- Hirzebruch multiplicative genus `∏ i, f(x_i X)` associated with a power series `f` and
Chern roots `x : ι → R`. -/
def mulGenus (f : PowerSeries R) {ι : Type*} [Fintype ι] (x : ι → R) :
    PowerSeries R :=
  ∏ i : ι, rescale (x i) f

/-- Definitional product formula for `mulGenus`. -/
theorem mulGenus_eq (f : PowerSeries R) {ι : Type*} [Fintype ι] (x : ι → R) :
    mulGenus f x = ∏ i : ι, rescale (x i) f := by
  rfl

/-- `mulGenus` turns disjoint sums of root families into products. -/
theorem mulGenus_sum (f : PowerSeries R) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : ι → R) (y : κ → R) :
    mulGenus f (Sum.elim x y) = mulGenus f x * mulGenus f y := by
  simp [mulGenus_eq, Fintype.prod_sum_type]

/-- `mulGenus` commutes with coefficient-ring homomorphisms. -/
theorem mulGenus_map {S : Type*} [CommRing S] (φ : R →+* S) (f : PowerSeries R)
    {ι : Type*} [Fintype ι] (x : ι → R) :
    (mulGenus f x).map φ = mulGenus (f.map φ) (φ ∘ x) := by
  simp only [mulGenus_eq, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Function.comp_apply, rescale_map]

private theorem mulGenus_isSymmetric (f : PowerSeries R) (r k : ℕ) :
    (coeff k (mulGenus (f.map MvPolynomial.C)
      (MvPolynomial.X : Fin r → MvPolynomial (Fin r) R))).IsSymmetric := by
  intro e
  change ((MvPolynomial.rename e : MvPolynomial (Fin r) R →ₐ[R] MvPolynomial (Fin r) R).toRingHom)
      _ = _
  rw [← coeff_map, mulGenus_map]
  have hC : (f.map (MvPolynomial.C : R →+* MvPolynomial (Fin r) R)).map
      (MvPolynomial.rename e).toRingHom = f.map MvPolynomial.C := by
    ext n; simp
  rw [hC, mulGenus_eq]
  have hprod : (∏ i : Fin r, rescale (MvPolynomial.rename e (MvPolynomial.X i))
      (f.map MvPolynomial.C)) =
      ∏ i : Fin r, rescale (MvPolynomial.X i) (f.map MvPolynomial.C) := by
    simp_rw [MvPolynomial.rename_X]
    exact Fintype.prod_equiv e _ (fun i => rescale (MvPolynomial.X i) (f.map MvPolynomial.C))
      (fun _ => rfl)
  change coeff k (∏ i : Fin r, rescale (MvPolynomial.rename e (MvPolynomial.X i))
    (f.map MvPolynomial.C)) = _
  rw [hprod, mulGenus_eq]

private def universalMulGenusPoly (f : PowerSeries R) (r k : ℕ) : MvPolynomial (Fin r) R :=
  (MvPolynomial.esymmAlgEquiv (Fin r) R (Fintype.card_fin r)).symm
    ⟨coeff k (mulGenus (f.map MvPolynomial.C) (MvPolynomial.X : Fin r → MvPolynomial (Fin r) R)),
      mulGenus_isSymmetric f r k⟩

private theorem aeval_esymm_universalMulGenusPoly (f : PowerSeries R) (r k : ℕ) :
    MvPolynomial.aeval (fun i : Fin r => MvPolynomial.esymm (Fin r) R (i + 1))
        (universalMulGenusPoly f r k) =
      coeff k (mulGenus (f.map MvPolynomial.C)
        (MvPolynomial.X : Fin r → MvPolynomial (Fin r) R)) := by
  have h := AlgEquiv.apply_symm_apply
    (MvPolynomial.esymmAlgEquiv (Fin r) R (Fintype.card_fin r))
    ⟨coeff k (mulGenus (f.map MvPolynomial.C) (MvPolynomial.X : Fin r → MvPolynomial (Fin r) R)),
      mulGenus_isSymmetric f r k⟩
  dsimp only [universalMulGenusPoly]
  simpa only [MvPolynomial.esymmAlgEquiv_apply,
    MvPolynomial.esymmAlgHom_apply] using congrArg Subtype.val h

private theorem aeval_X_comp_eq {r : ℕ} {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (c : Fin r → S) :
    (MvPolynomial.aeval c : MvPolynomial (Fin r) R →ₐ[R] S).toRingHom ∘ MvPolynomial.X = c :=
  funext fun i => MvPolynomial.aeval_X c i

/-- Universal Hirzebruch multiplicative genus evaluated on an arbitrary rank-`r` Chern tuple
`c : Fin r → R`, obtained by expressing each symmetric coefficient of `∏_{i < r} f(x_i X)` uniquely
as a polynomial in the elementary symmetric polynomials `c_1, …, c_r`. -/
def universalMulGenus (f : PowerSeries R) (r : ℕ) (c : Fin r → R) : PowerSeries R :=
  PowerSeries.mk fun k => MvPolynomial.aeval c (universalMulGenusPoly f r k)

/-- The constant coefficient of `universalMulGenus f r c` is `(constantCoeff f) ^ r`. -/
theorem constantCoeff_universalMulGenus (f : PowerSeries R) (r : ℕ) (c : Fin r → R) :
    constantCoeff (universalMulGenus f r c) = constantCoeff f ^ r := by
  unfold universalMulGenus
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
  have h0 : coeff 0 (mulGenus (f.map MvPolynomial.C)
      (MvPolynomial.X : Fin r → MvPolynomial (Fin r) R)) =
      MvPolynomial.C (constantCoeff f ^ r) := by
    rw [mulGenus_eq, coeff_zero_eq_constantCoeff_apply, map_prod]
    trans ∏ _i : Fin r, MvPolynomial.C (constantCoeff f)
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul, coeff_map,
        coeff_zero_eq_constantCoeff_apply]
    · simp [Finset.prod_const, map_pow]
  have hP : universalMulGenusPoly f r 0 = MvPolynomial.C (constantCoeff f ^ r) := by
    apply MvPolynomial.esymmAlgHom_fin_injective (m := r) (n := r) R le_rfl
    ext1
    simp only [MvPolynomial.esymmAlgHom_apply, aeval_esymm_universalMulGenusPoly, h0,
      MvPolynomial.aeval_C]
    rfl
  rw [hP, MvPolynomial.aeval_C, Algebra.algebraMap_self_apply]

/-- Evaluating `universalMulGenus` on the elementary symmetric polynomials of `x : Fin r → R`
recovers `mulGenus f x`. -/
theorem universalMulGenus_esymm (f : PowerSeries R) (r : ℕ) (x : Fin r → R) :
    universalMulGenus f r (fun i => (Finset.univ.val.map x).esymm (i.val + 1)) = mulGenus f x := by
  ext k
  unfold universalMulGenus
  rw [coeff_mk]
  have hcomp : MvPolynomial.aeval (fun i : Fin r => (Finset.univ.val.map x).esymm (i.val + 1))
      (universalMulGenusPoly f r k) =
      MvPolynomial.aeval x (MvPolynomial.aeval
        (fun i : Fin r => MvPolynomial.esymm (Fin r) R (i.val + 1))
        (universalMulGenusPoly f r k)) := by
    have h := (MvPolynomial.comp_aeval_apply
      (fun i : Fin r => MvPolynomial.esymm (Fin r) R (i.val + 1))
      (MvPolynomial.aeval x) (universalMulGenusPoly f r k)).symm
    have hfn : (MvPolynomial.aeval x ∘ fun i : Fin r => MvPolynomial.esymm (Fin r) R (i.val + 1)) =
        fun i : Fin r => (Finset.univ.val.map x).esymm (i.val + 1) := funext fun i => by
      dsimp only [Function.comp_apply]
      rw [MvPolynomial.aeval_esymm_eq_multiset_esymm]
    rw [← hfn]
    exact h
  rw [hcomp, aeval_esymm_universalMulGenusPoly]
  change ((MvPolynomial.aeval x : MvPolynomial (Fin r) R →ₐ[R] R).toRingHom)
      (coeff k (mulGenus (f.map MvPolynomial.C) MvPolynomial.X)) =
    coeff k (mulGenus f x)
  rw [← coeff_map, mulGenus_map]
  have hC : (f.map MvPolynomial.C).map
      (MvPolynomial.aeval x : MvPolynomial (Fin r) R →ₐ[R] R).toRingHom = f := by
    ext n; simp
  rw [hC, aeval_X_comp_eq x]

/-- `universalMulGenus` commutes with coefficient-ring homomorphisms. -/
theorem universalMulGenus_map {S : Type*} [CommRing S] (φ : R →+* S) (f : PowerSeries R)
    (r : ℕ) (c : Fin r → R) :
    (universalMulGenus f r c).map φ = universalMulGenus (f.map φ) r (φ ∘ c) := by
  ext k
  unfold universalMulGenus
  rw [coeff_map, coeff_mk, coeff_mk]
  have hpoly : MvPolynomial.map φ (universalMulGenusPoly f r k) =
      universalMulGenusPoly (f.map φ) r k := by
    apply MvPolynomial.esymmAlgHom_fin_injective (m := r) (n := r) S le_rfl
    ext1
    simp only [MvPolynomial.esymmAlgHom_apply, aeval_esymm_universalMulGenusPoly]
    have hmap : MvPolynomial.aeval (fun i : Fin r => MvPolynomial.esymm (Fin r) S (i.val + 1))
        (MvPolynomial.map φ (universalMulGenusPoly f r k)) =
        MvPolynomial.map φ (MvPolynomial.aeval
          (fun i : Fin r => MvPolynomial.esymm (Fin r) R (i.val + 1))
          (universalMulGenusPoly f r k)) := by
      simp_rw [MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq,
        ← MvPolynomial.map_esymm (Fin r) R _ φ]
      exact (MvPolynomial.map_eval₂ φ
        (fun i : Fin r => MvPolynomial.esymm (Fin r) R (i.val + 1))
        (universalMulGenusPoly f r k)).symm
    rw [hmap, aeval_esymm_universalMulGenusPoly]
    change (MvPolynomial.map φ) (coeff k (mulGenus (f.map MvPolynomial.C) MvPolynomial.X)) =
      coeff k (mulGenus ((f.map φ).map MvPolynomial.C) MvPolynomial.X)
    rw [← coeff_map, mulGenus_map]
    have hC : (f.map (MvPolynomial.C (σ := Fin r))).map (MvPolynomial.map φ) =
        (f.map φ).map (MvPolynomial.C (σ := Fin r)) := by
      ext n; simp
    have hX : (MvPolynomial.map φ : MvPolynomial (Fin r) R →+* MvPolynomial (Fin r) S) ∘
        MvPolynomial.X = MvPolynomial.X := funext fun i => MvPolynomial.map_X φ i
    rw [hC, hX]
  rw [← hpoly]
  change φ (MvPolynomial.eval c (universalMulGenusPoly f r k)) =
    MvPolynomial.eval (φ ∘ c) (MvPolynomial.map φ (universalMulGenusPoly f r k))
  exact MvPolynomial.map_eval φ c (universalMulGenusPoly f r k)

private theorem aeval_eq_of_esymm {r : ℕ} {S : Type*} [CommRing S]
    (P Q : MvPolynomial (Fin r) S)
    (h : (MvPolynomial.aeval (fun i : Fin r =>
        (Finset.univ.val.map (MvPolynomial.X : Fin r → MvPolynomial (Fin r) S)).esymm
          (i.val + 1))) P =
      (MvPolynomial.aeval (fun i : Fin r =>
        (Finset.univ.val.map (MvPolynomial.X : Fin r → MvPolynomial (Fin r) S)).esymm
          (i.val + 1))) Q)
    (c : Fin r → S) :
    MvPolynomial.aeval c P = MvPolynomial.aeval c Q := by
  have hPQ : P = Q := by
    apply MvPolynomial.esymmAlgHom_fin_injective (m := r) (n := r) S le_rfl
    ext1
    simpa only [MvPolynomial.esymmAlgHom_apply, MvPolynomial.esymm_eq_multiset_esymm] using h
  rw [hPQ]

/-- Sign-flip duality `evalNegHom` (`X ↦ -X`) on `universalMulGenus` negates odd-indexed Chern
classes. -/
theorem evalNegHom_universalMulGenus (f : PowerSeries R) (r : ℕ) (c : Fin r → R) :
    evalNegHom (universalMulGenus f r c) =
      universalMulGenus f r (fun i => (-1 : R) ^ (i.val + 1) * c i) := by
  ext k
  let S := MvPolynomial (Fin r) R
  let fS : PowerSeries S := f.map MvPolynomial.C
  let cU : Fin r → S := MvPolynomial.X
  let LHS : S := coeff k (evalNegHom (universalMulGenus fS r cU))
  let RHS : S := coeff k (universalMulGenus fS r (fun i => (-1 : S) ^ (i.val + 1) * cU i))
  have hevS : fS.map (MvPolynomial.aeval c).toRingHom = f := PowerSeries.ext fun n => by
    exact (MvPolynomial.aeval_C c (coeff n f)).trans (Algebra.algebraMap_self_apply _)
  have hlhs : (MvPolynomial.aeval c).toRingHom LHS =
      coeff k (evalNegHom (universalMulGenus f r c)) := by
    dsimp only [LHS, evalNegHom]
    rw [← coeff_map, ← rescale_map, map_neg, map_one, universalMulGenus_map, hevS,
      aeval_X_comp_eq c]
  have hrhs : (MvPolynomial.aeval c).toRingHom RHS =
      coeff k (universalMulGenus f r (fun i => (-1 : R) ^ (i.val + 1) * c i)) := by
    have hevc : (MvPolynomial.aeval c).toRingHom ∘ (fun i => (-1 : S) ^ (i.val + 1) * cU i) =
        fun i => (-1 : R) ^ (i.val + 1) * c i := funext fun i => by
      dsimp only [Function.comp_apply, cU]
      rw [map_mul, map_pow, map_neg, map_one]
      change (-1 : R) ^ (i.val + 1) * MvPolynomial.aeval c (MvPolynomial.X i) = _
      rw [MvPolynomial.aeval_X]
    simp only [RHS, ← coeff_map, universalMulGenus_map, hevS, hevc]
  rw [← hlhs, ← hrhs]
  change MvPolynomial.aeval c LHS = MvPolynomial.aeval c RHS
  refine aeval_eq_of_esymm LHS RHS ?_ c
  let ψ : S →+* S := (MvPolynomial.aeval (fun i : Fin r =>
    (Finset.univ.val.map (MvPolynomial.X : Fin r → S)).esymm (i.val + 1))).toRingHom
  let x : Fin r → S := MvPolynomial.X
  have hψS : fS.map ψ = fS := PowerSeries.ext fun n => by
    simp only [coeff_map, fS]
    exact AlgHom.commutes _ (coeff n f)
  have hψc : ψ ∘ cU = fun i => (Finset.univ.val.map x).esymm (i.val + 1) :=
    aeval_X_comp_eq _
  have hψneg : ψ ∘ (fun i => (-1 : S) ^ (i.val + 1) * cU i) =
      fun i => (Finset.univ.val.map (-x)).esymm (i.val + 1) := funext fun i => by
    dsimp only [Function.comp_apply, cU]
    rw [map_mul, map_pow, map_neg, map_one]
    change (-1 : S) ^ (i.val + 1) * ψ (MvPolynomial.X i) = _
    have hxi : ψ (MvPolynomial.X i) = (Finset.univ.val.map x).esymm (i.val + 1) :=
      congrFun hψc i
    rw [hxi, ← Multiset.esymm_neg, show (Finset.univ.val.map x).map Neg.neg =
      Finset.univ.val.map (-x) by simp [Function.comp_def]]
  change ψ LHS = ψ RHS
  simp only [LHS, RHS, ← coeff_map, evalNegHom, ← rescale_map, map_neg, map_one,
    universalMulGenus_map, hψS, hψc, hψneg, universalMulGenus_esymm]
  congr 1
  simp only [mulGenus_eq, map_prod, rescale_rescale, Pi.neg_apply, mul_neg_one]

/-- Universal Whitney multiplicativity of `universalMulGenus` for arbitrary non-split rank-`r₁`,
`r₂` Chern tuples `c₁, c₂`. -/
theorem universalMulGenus_whitney (f : PowerSeries R) {r₁ r₂ : ℕ}
    (c₁ : Fin r₁ → R) (c₂ : Fin r₂ → R) :
    universalMulGenus f (r₁ + r₂) (whitneyChernTuple c₁ c₂) =
      universalMulGenus f r₁ c₁ * universalMulGenus f r₂ c₂ := by
  ext k
  let S := MvPolynomial (Fin r₁ ⊕ Fin r₂) R
  let fS : PowerSeries S := f.map MvPolynomial.C
  let c₁U : Fin r₁ → S := fun i => MvPolynomial.X (Sum.inl i)
  let c₂U : Fin r₂ → S := fun j => MvPolynomial.X (Sum.inr j)
  let LHS : S := coeff k (universalMulGenus fS (r₁ + r₂) (whitneyChernTuple c₁U c₂U))
  let RHS : S := coeff k (universalMulGenus fS r₁ c₁U * universalMulGenus fS r₂ c₂U)
  suffices hU : LHS = RHS by
    let ev : S →+* R := (MvPolynomial.aeval (Sum.elim c₁ c₂)).toRingHom
    have hevS : fS.map ev = f := PowerSeries.ext fun n => by
      exact (MvPolynomial.aeval_C _ (coeff n f)).trans (Algebra.algebraMap_self_apply _)
    have hev₁ : ev ∘ c₁U = c₁ := funext fun i => by
      change MvPolynomial.aeval (Sum.elim c₁ c₂) (MvPolynomial.X (Sum.inl i)) = c₁ i
      rw [MvPolynomial.aeval_X, Sum.elim_inl]
    have hev₂ : ev ∘ c₂U = c₂ := funext fun j => by
      change MvPolynomial.aeval (Sum.elim c₁ c₂) (MvPolynomial.X (Sum.inr j)) = c₂ j
      rw [MvPolynomial.aeval_X, Sum.elim_inr]
    have hevw : ev ∘ whitneyChernTuple c₁U c₂U = whitneyChernTuple c₁ c₂ := by
      rw [whitneyChernTuple_map, hev₁, hev₂]
    have hlhs : ev LHS = coeff k (universalMulGenus f (r₁ + r₂) (whitneyChernTuple c₁ c₂)) := by
      simp [LHS, ← coeff_map, universalMulGenus_map, hevS, hevw]
    have hrhs : ev RHS = coeff k (universalMulGenus f r₁ c₁ * universalMulGenus f r₂ c₂) := by
      simp [RHS, ← coeff_map, map_mul, universalMulGenus_map, hevS, hev₁, hev₂]
    rw [← hlhs, ← hrhs, hU]
  apply double_splitting_principle
  let ψ : S →+* S := (doubleEsymmHom r₁ r₂ R).toRingHom
  let x : Fin r₁ → S := fun i => MvPolynomial.X (Sum.inl i)
  let y : Fin r₂ → S := fun j => MvPolynomial.X (Sum.inr j)
  let z : Fin (r₁ + r₂) → S := Sum.elim x y ∘ finSumFinEquiv.symm
  have hψS : fS.map ψ = fS := PowerSeries.ext fun n => by
    simp only [coeff_map, fS]
    exact AlgHom.commutes (doubleEsymmHom r₁ r₂ R) (coeff n f)
  have hψ₁ : ψ ∘ c₁U = fun i => (Finset.univ.val.map x).esymm (i.val + 1) :=
    doubleEsymmHom_inl r₁ r₂ R
  have hψ₂ : ψ ∘ c₂U = fun j => (Finset.univ.val.map y).esymm (j.val + 1) :=
    doubleEsymmHom_inr r₁ r₂ R
  have hm_z : mulGenus fS z = mulGenus fS (Sum.elim x y) :=
    Fintype.prod_equiv finSumFinEquiv.symm _ _ fun _ => rfl
  have hψw : ψ ∘ whitneyChernTuple c₁U c₂U =
      fun m => (Finset.univ.val.map z).esymm (m.val + 1) := by
    rw [whitneyChernTuple_map, hψ₁, hψ₂, whitneyChernTuple_esymm_roots]
    funext m
    congr 1
    simp only [z]
    rw [← Multiset.map_map]
    congr 1
    exact (congrArg Finset.val (Finset.map_univ_equiv finSumFinEquiv.symm)).symm
  change ψ LHS = ψ RHS
  simp only [LHS, RHS, ← coeff_map, map_mul, universalMulGenus_map, hψS, hψ₁, hψ₂, hψw,
    universalMulGenus_esymm, hm_z, ← mulGenus_sum]

end MultiplicativeGenera

/-! ### 6. Newton's Identities and Formal Chern Character -/

section ChernCharacter

open Cslib.ForMathlib.PowerSeries

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Degree-`k` Newton power-sum class extracted from `PowerSeries.logOf (totalChern c)`. -/
def newtonPowerSum (c : ℕ → A) (k : ℕ) : A :=
  (-1 : A) ^ (k + 1) * (k : A) * coeff k (logOf (totalChern c))

@[simp]
theorem newtonPowerSum_zero (c : ℕ → A) : newtonPowerSum c 0 = 0 := by
  unfold newtonPowerSum
  simp

/-- Additivity of `newtonPowerSum` under Whitney sum of Chern series. -/
theorem newtonPowerSum_mul (c₁ c₂ : ℕ → A) (k : ℕ) :
    newtonPowerSum (fun m => coeff m (totalChern c₁ * totalChern c₂)) k =
      newtonPowerSum c₁ k + newtonPowerSum c₂ k := by
  have hmul : totalChern (fun m => coeff m (totalChern c₁ * totalChern c₂)) =
      totalChern c₁ * totalChern c₂ := by
    ext m
    cases m <;> simp [coeff_zero_eq_constantCoeff_apply]
  unfold newtonPowerSum
  rw [hmul, logOf_mul (constantCoeff_totalChern c₁) (constantCoeff_totalChern c₂), map_add,
    mul_add]

/-- On elementary symmetric functions of `x : ι → A`, `newtonPowerSum` evaluates to `∑ i, x i ^ k`
for `k > 0`. -/
theorem newtonPowerSum_esymm {ι : Type*} [Fintype ι] (x : ι → A) {k : ℕ} (hk : 0 < k) :
    newtonPowerSum (fun m => (Finset.univ.val.map x).esymm m) k = ∑ i : ι, x i ^ k := by
  unfold newtonPowerSum
  rw [← splitTotalChern_eq_totalChern, splitTotalChern_eq]
  have hlog : logOf (∏ i : ι, (1 + C (x i) * X)) = ∑ i : ι, rescale (x i) (log A) := by
    classical
    induction (Finset.univ : Finset ι) using Finset.induction with
    | empty => simp [logOf_eq]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, logOf_mul, ih]
      · congr 1
        rw [logOf_eq, add_sub_cancel_left, rescale_eq_subst, Algebra.smul_def, algebraMap_eq]
      · simp
      · rw [map_prod]
        exact Finset.prod_eq_one fun i _ => by simp
  rw [hlog, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_rescale, coeff_log, ite_eq_right hk.ne', ← mul_assoc, mul_comm (_ * _) (x i ^ k),
    mul_assoc]
  have hnat : ((-1 : A) ^ (k + 1) * (k : A) * algebraMap ℚ A ((-1 : ℚ) ^ (k + 1) / k)) = 1 := by
    have hq : (-1 : ℚ) ^ (k + 1) * (k : ℚ) * ((-1 : ℚ) ^ (k + 1) / k) = 1 := by
      have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      have hsq : (-1 : ℚ) ^ (k + 1) * (-1 : ℚ) ^ (k + 1) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      calc
        (-1 : ℚ) ^ (k + 1) * (k : ℚ) * ((-1 : ℚ) ^ (k + 1) / k) =
            ((-1 : ℚ) ^ (k + 1) * (-1 : ℚ) ^ (k + 1)) * ((k : ℚ) / k) := by ring
        _ = 1 := by rw [hsq, div_self hk0, mul_one]
    have hlhs : ((-1 : A) ^ (k + 1) * (k : A) * algebraMap ℚ A ((-1 : ℚ) ^ (k + 1) / k)) =
        algebraMap ℚ A ((-1 : ℚ) ^ (k + 1) * (k : ℚ) * ((-1 : ℚ) ^ (k + 1) / k)) := by
      simp
    rw [hlhs, hq, map_one]
  rw [hnat, mul_one]

/-- Formal power-series Newton identity relating coefficients of `totalChern c` to
`newtonPowerSum c`: `k · c_k = ∑_{i=1}^k (-1)^{i-1} p_i c_{k-i}` for all `k`. -/
theorem newton_identity_chern (c : ℕ → A) (k : ℕ) :
    (k : A) * coeff k (totalChern c) =
      ∑ i ∈ Ico 1 (k + 1), (-1 : A) ^ (i - 1) * newtonPowerSum c i *
        coeff (k - i) (totalChern c) := by
  cases k with
  | zero => simp
  | succ m =>
    have hder := congrArg (coeff m) (derivative_logOf (constantCoeff_totalChern c))
    rw [coeff_mul, coeff_derivative, Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hder
    dsimp only at hder
    rw [Nat.cast_add, Nat.cast_one, Finset.sum_Ico_eq_sum_range, add_tsub_cancel_right,
      mul_comm ((m : A) + 1) (coeff (m + 1) (totalChern c)), ← hder]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold newtonPowerSum
    rw [coeff_derivative, add_comm j 1, show m + 1 - (1 + j) = m - j by omega]
    have hpow : (-1 : A) ^ j * (-1 : A) ^ (j + 2) = 1 := by
      rw [← pow_add, show j + (j + 2) = 2 * (j + 1) by omega, pow_mul, neg_one_sq, one_pow]
    have hsign : (-1 : A) ^ (1 + j - 1) * ((-1 : A) ^ (1 + j + 1) * ((1 + j : ℕ) : A) *
        coeff (1 + j) (logOf (totalChern c))) =
        coeff (j + 1) (logOf (totalChern c)) * ((j : A) + 1) := by
      calc
        (-1 : A) ^ (1 + j - 1) * ((-1 : A) ^ (1 + j + 1) * ((1 + j : ℕ) : A) *
            coeff (1 + j) (logOf (totalChern c))) =
            ((-1 : A) ^ j * (-1 : A) ^ (j + 2)) * (coeff (j + 1) (logOf (totalChern c)) *
              ((j : A) + 1)) := by
          simp only [Nat.cast_add, Nat.cast_one, add_comm 1 j, Nat.add_sub_cancel]
          ring
        _ = coeff (j + 1) (logOf (totalChern c)) * ((j : A) + 1) := by rw [hpow, one_mul]
    rw [hsign]
    simp only [add_comm 1 j]

@[simp]
theorem newtonPowerSum_one (c : ℕ → A) : newtonPowerSum c 1 = c 1 := by
  have h := newton_identity_chern c 1
  rw [show Ico 1 (1 + 1) = {1} by decide, Finset.sum_singleton] at h
  simp only [Nat.cast_one, one_mul, coeff_succ_totalChern, tsub_self, pow_zero,
    coeff_zero_totalChern, mul_one] at h
  exact h.symm

@[simp]
theorem newtonPowerSum_two (c : ℕ → A) : newtonPowerSum c 2 = c 1 ^ 2 - 2 * c 2 := by
  have h := newton_identity_chern c 2
  rw [show Ico 1 (2 + 1) = {1, 2} by decide, Finset.sum_pair (by decide)] at h
  simp only [Nat.cast_ofNat, coeff_succ_totalChern, tsub_self, pow_zero, one_mul,
    coeff_zero_totalChern, mul_one, newtonPowerSum_one] at h
  simp only [Nat.zero_add, Nat.reduceAdd, show (2 : ℕ) - 1 = 1 by rfl, pow_one, neg_one_mul] at h
  linear_combination h

/-- Universal Chern character `ch(r, c) = r + ∑_{k ≥ 1} (p_k / k!) X^k` of a rank-`r` bundle with
Chern classes `c : ℕ → A`. Unlike `twistChern`, this does not truncate `c k` for `k > r`; callers
modeling a rank-`r` tuple pass `extendChern c`. -/
def chernChar (r : ℕ) (c : ℕ → A) : PowerSeries A :=
  PowerSeries.mk fun k =>
    if k = 0 then (r : A) else algebraMap ℚ A (1 / (Nat.factorial k : ℚ)) * newtonPowerSum c k

/-- Coefficient formula for `chernChar r c`. -/
theorem coeff_chernChar (r : ℕ) (c : ℕ → A) (k : ℕ) :
    coeff k (chernChar r c) =
      if k = 0 then (r : A)
      else algebraMap ℚ A (1 / (Nat.factorial k : ℚ)) * newtonPowerSum c k := by
  unfold chernChar
  rw [coeff_mk]

@[simp]
theorem coeff_zero_chernChar (r : ℕ) (c : ℕ → A) : coeff 0 (chernChar r c) = (r : A) := by
  simp [coeff_chernChar]

@[simp]
theorem coeff_succ_chernChar (r : ℕ) (c : ℕ → A) (k : ℕ) :
    coeff (k + 1) (chernChar r c) =
      algebraMap ℚ A (1 / (Nat.factorial (k + 1) : ℚ)) * newtonPowerSum c (k + 1) := by
  simp [coeff_chernChar]

/-- Whitney additivity of `chernChar`: `ch(E ⊕ F) = ch(E) + ch(F)`. -/
theorem chernChar_whitney (r₁ r₂ : ℕ) (c₁ c₂ : ℕ → A) :
    chernChar (r₁ + r₂) (fun k => coeff k (totalChern c₁ * totalChern c₂)) =
      chernChar r₁ c₁ + chernChar r₂ c₂ := by
  ext k
  cases k with
  | zero =>
    rw [map_add, coeff_zero_chernChar, coeff_zero_chernChar, coeff_zero_chernChar, Nat.cast_add]
  | succ k =>
    rw [map_add, coeff_succ_chernChar, coeff_succ_chernChar, coeff_succ_chernChar,
      newtonPowerSum_mul, mul_add]

/-- Degree-`1` coefficient of `chernChar r c` is `c 1`. -/
theorem coeff_one_chernChar (r : ℕ) (c : ℕ → A) : coeff 1 (chernChar r c) = c 1 := by
  change coeff (0 + 1) (chernChar r c) = c 1
  simp

/-- Degree-`2` coefficient of `chernChar r c` is `(1 / 2) * (c 1 ^ 2 - 2 * c 2)`. -/
theorem coeff_two_chernChar (r : ℕ) (c : ℕ → A) :
    coeff 2 (chernChar r c) = algebraMap ℚ A (1 / 2) * (c 1 ^ 2 - 2 * c 2) := by
  change coeff (1 + 1) (chernChar r c) = _
  rw [coeff_succ_chernChar, newtonPowerSum_two]
  congr 2

/-- Exponential Chern character `∑ i, exp(x_i X)` of a split bundle with Chern roots `x : ι → A`. -/
def splitChernChar {ι : Type*} [Fintype ι] (x : ι → A) : PowerSeries A :=
  ∑ i : ι, rescale (x i) (exp A)

/-- Definitional sum formula for `splitChernChar`. -/
theorem splitChernChar_eq {ι : Type*} [Fintype ι] (x : ι → A) :
    splitChernChar x = ∑ i : ι, rescale (x i) (exp A) := by
  rfl

/-- Coefficient of `splitChernChar x` at degree `k`. -/
theorem coeff_splitChernChar {ι : Type*} [Fintype ι] (x : ι → A) (k : ℕ) :
    coeff k (splitChernChar x) =
      algebraMap ℚ A (1 / (Nat.factorial k : ℚ)) * ∑ i : ι, x i ^ k := by
  simp only [splitChernChar_eq, map_sum, coeff_rescale, coeff_exp, ← Finset.sum_mul, mul_comm]

/-- `splitChernChar` turns disjoint sums of root families into sums. -/
theorem splitChernChar_sum {ι κ : Type*} [Fintype ι] [Fintype κ] (x : ι → A) (y : κ → A) :
    splitChernChar (Sum.elim x y) = splitChernChar x + splitChernChar y := by
  simp [splitChernChar_eq, Fintype.sum_sum_type]

/-- Tensor product multiplicativity of `splitChernChar`: `ch(E ⊗ F) = ch(E) · ch(F)` on split
Chern roots. -/
theorem splitChernChar_prod {ι κ : Type*} [Fintype ι] [Fintype κ] (x : ι → A) (y : κ → A) :
    splitChernChar (fun p : ι × κ => x p.1 + y p.2) = splitChernChar x * splitChernChar y := by
  rw [splitChernChar_eq, splitChernChar_eq, splitChernChar_eq, Fintype.sum_prod_type,
    Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (exp_mul_exp_eq_exp_add (x i) (y j)).symm

/-- Negating the Chern roots corresponds to `evalNegHom` (`X ↦ -X`) on `splitChernChar`. -/
theorem splitChernChar_neg {ι : Type*} [Fintype ι] (x : ι → A) :
    splitChernChar (-x) = evalNegHom (splitChernChar x) := by
  simp only [splitChernChar_eq, Pi.neg_apply, evalNegHom, map_sum, rescale_rescale, mul_neg_one]

/-- Agreement of the universal Chern character `chernChar` on elementary symmetric functions of
`x` with `splitChernChar x`. -/
theorem chernChar_esymm {ι : Type*} [Fintype ι] (x : ι → A) :
    chernChar (Fintype.card ι) (fun m => (Finset.univ.val.map x).esymm m) = splitChernChar x := by
  ext k
  cases k with
  | zero =>
    rw [coeff_zero_chernChar, coeff_splitChernChar]
    simp
  | succ k =>
    rw [coeff_succ_chernChar, coeff_splitChernChar, newtonPowerSum_esymm x (Nat.succ_pos k)]

end ChernCharacter

/-! ### 7. Formal Todd Class and Alternating Exponential Product Identity -/

section ToddClass

variable {A : Type*} [CommRing A] [Algebra ℚ A]

private theorem bernoulli'PowerSeries_mul_one_sub_exp_neg :
    bernoulli'PowerSeries A * (1 - evalNegHom (exp A)) = X := by
  have h1 : (exp A - 1) * evalNegHom (exp A) = 1 - evalNegHom (exp A) := by
    rw [sub_mul, one_mul, exp_mul_exp_neg_eq_one]
  rw [← h1, ← mul_assoc, bernoulli'PowerSeries_mul_exp_sub_one, mul_assoc,
    exp_mul_exp_neg_eq_one, mul_one]

private theorem evalNegHom_bernoulli'PowerSeries :
    evalNegHom (bernoulli'PowerSeries A) = evalNegHom (exp A) * bernoulli'PowerSeries A := by
  have hsub : bernoulli'PowerSeries A - X = bernoulliPowerSeries A := by
    ext n
    rcases n with _ | _ | n
    · simp [bernoulli'PowerSeries, bernoulliPowerSeries]
    · simp only [map_sub, bernoulli'PowerSeries, coeff_mk, coeff_X, ↓reduceIte,
        bernoulliPowerSeries]
      rw [← map_one (algebraMap ℚ A), ← map_sub]
      congr 1; norm_num
    · simp [bernoulli'PowerSeries, bernoulliPowerSeries, coeff_X,
        bernoulli_eq_bernoulli'_of_ne_one (by omega : n + 2 ≠ 1)]
  have heval : evalNegHom (bernoulli'PowerSeries A) = bernoulliPowerSeries A := by
    ext n
    simp only [evalNegHom, coeff_rescale, bernoulli'PowerSeries, bernoulliPowerSeries, coeff_mk,
      bernoulli]
    rw [← map_one (algebraMap ℚ A), ← map_neg, ← map_pow, ← map_mul]
    congr 1; ring
  rw [heval, ← hsub]
  linear_combination bernoulli'PowerSeries_mul_one_sub_exp_neg (A := A)

private theorem map_bernoulli'PowerSeries {B : Type*} [CommRing B] [Algebra ℚ B] (φ : A →+* B) :
    (bernoulli'PowerSeries A).map φ = bernoulli'PowerSeries B := by
  ext n
  simp [bernoulli'PowerSeries, RingHom.map_rat_algebraMap]

/-- Split Todd class `∏ i, td(x_i X)` for Chern roots `x : ι → A`. -/
def splitTodd {ι : Type*} [Fintype ι] (x : ι → A) : PowerSeries A :=
  mulGenus (bernoulli'PowerSeries A) x

/-- Definitional equation for `splitTodd` in terms of `mulGenus` and `bernoulli'PowerSeries`. -/
theorem splitTodd_eq {ι : Type*} [Fintype ι] (x : ι → A) :
    splitTodd x = mulGenus (bernoulli'PowerSeries A) x := by
  rfl

/-- Universal Todd class `td(r, c)` of an arbitrary rank-`r` bundle with Chern tuple
`c : Fin r → A`. -/
def totalTodd (r : ℕ) (c : Fin r → A) : PowerSeries A :=
  universalMulGenus (bernoulli'PowerSeries A) r c

/-- Definitional equation relating `totalTodd` to `universalMulGenus` and
`bernoulli'PowerSeries`. -/
theorem totalTodd_eq (r : ℕ) (c : Fin r → A) :
    totalTodd r c = universalMulGenus (bernoulli'PowerSeries A) r c := by
  rfl

/-- Evaluating `totalTodd` on the elementary symmetric functions of `x : Fin r → A` recovers
`splitTodd x`. -/
theorem totalTodd_esymm (r : ℕ) (x : Fin r → A) :
    totalTodd r (fun i => (Finset.univ.val.map x).esymm (i.val + 1)) = splitTodd x :=
  universalMulGenus_esymm (bernoulli'PowerSeries A) r x

/-- Universal Whitney multiplicativity of `totalTodd` for arbitrary non-split rank-`r₁`, `r₂`
Chern tuples `c₁, c₂`. -/
theorem totalTodd_whitney {r₁ r₂ : ℕ} (c₁ : Fin r₁ → A) (c₂ : Fin r₂ → A) :
    totalTodd (r₁ + r₂) (whitneyChernTuple c₁ c₂) = totalTodd r₁ c₁ * totalTodd r₂ c₂ :=
  universalMulGenus_whitney (bernoulli'PowerSeries A) c₁ c₂

/-- `totalTodd` commutes with ring homomorphisms between `ℚ`-algebras. -/
theorem totalTodd_map {B : Type*} [CommRing B] [Algebra ℚ B] (φ : A →+* B) (r : ℕ)
    (c : Fin r → A) : (totalTodd r c).map φ = totalTodd r (φ ∘ c) := by
  rw [totalTodd_eq, universalMulGenus_map, map_bernoulli'PowerSeries, ← totalTodd_eq]

private theorem splitTodd_neg {ι : Type*} [Fintype ι] (x : ι → A) :
    evalNegHom (splitTodd x) = rescale (-∑ i : ι, x i) (exp A) * splitTodd x := by
  classical
  have h1 : evalNegHom (splitTodd x) =
      ∏ i : ι, (rescale (-x i) (exp A) * rescale (x i) (bernoulli'PowerSeries A)) := by
    simp only [splitTodd_eq, mulGenus_eq, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [evalNegHom, rescale_rescale, mul_comm (x i), ← rescale_rescale]
    change rescale (x i) (evalNegHom (bernoulli'PowerSeries A)) = _
    rw [evalNegHom_bernoulli'PowerSeries, map_mul, evalNegHom, rescale_rescale, neg_one_mul]
  rw [h1, Finset.prod_mul_distrib]
  congr 1
  induction (Finset.univ : Finset ι) using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, neg_add, ih, exp_mul_exp_eq_exp_add]

/-- Dual-bundle Todd class identity `td(E^∨) = exp(-c₁ X) · td(E)` for arbitrary rank-`r` Chern
tuples `c : Fin r → A`, where `c_k(E^∨) = (-1)^k c_k(E)`. -/
theorem totalTodd_dual (r : ℕ) (c : Fin r → A) :
    totalTodd r (fun i => (-1 : A) ^ (i.val + 1) * c i) =
      rescale (-extendChern c 1) (exp A) * totalTodd r c := by
  rw [totalTodd_eq, ← evalNegHom_universalMulGenus, ← totalTodd_eq]
  ext k
  let S := MvPolynomial (Fin r) A
  let cU : Fin r → S := MvPolynomial.X
  let LHS : S := coeff k (evalNegHom (totalTodd r cU))
  let RHS : S := coeff k (rescale (-extendChern cU 1) (exp S) * totalTodd r cU)
  have hlhs : (MvPolynomial.aeval c).toRingHom LHS =
      coeff k (evalNegHom (totalTodd r c)) := by
    dsimp only [LHS, evalNegHom]
    rw [← coeff_map, ← rescale_map, map_neg, map_one, totalTodd_map, aeval_X_comp_eq c]
  have hrhs : (MvPolynomial.aeval c).toRingHom RHS =
      coeff k (rescale (-extendChern c 1) (exp A) * totalTodd r c) := by
    dsimp only [RHS]
    rw [← coeff_map, map_mul, ← rescale_map, map_neg, map_exp, totalTodd_map,
      extendChern_map, aeval_X_comp_eq c]
  rw [← hlhs, ← hrhs]
  change MvPolynomial.aeval c LHS = MvPolynomial.aeval c RHS
  refine aeval_eq_of_esymm LHS RHS ?_ c
  let ψ : S →+* S := (MvPolynomial.aeval (fun i : Fin r =>
    (Finset.univ.val.map (MvPolynomial.X : Fin r → S)).esymm (i.val + 1))).toRingHom
  let x : Fin r → S := MvPolynomial.X
  have hψc : ψ ∘ cU = fun i => (Finset.univ.val.map x).esymm (i.val + 1) :=
    aeval_X_comp_eq _
  have hψ1 : ψ (extendChern cU 1) = ∑ i : Fin r, x i := by
    rw [extendChern_map, hψc, extendChern_esymm_roots x 1,
      ← MvPolynomial.esymm_eq_multiset_esymm, MvPolynomial.esymm_one]
  change ψ LHS = ψ RHS
  simp only [LHS, RHS, ← coeff_map, map_mul, evalNegHom, ← rescale_map, map_neg, map_one,
    map_exp, totalTodd_map, hψ1, hψc, totalTodd_esymm]
  exact congrArg (coeff k) (splitTodd_neg x)

private theorem coeff_splitTodd_low {ι : Type*} (x : ι → A) (s : Finset ι) :
    let T := ∏ i ∈ s, rescale (x i) (bernoulli'PowerSeries A)
    let e1 := (s.val.map x).esymm 1
    let e2 := (s.val.map x).esymm 2
    coeff 0 T = 1 ∧
    coeff 1 T = algebraMap ℚ A (1 / 2) * e1 ∧
    coeff 2 T = algebraMap ℚ A (1 / 12) * (e1 ^ 2 + e2) ∧
    coeff 3 T = algebraMap ℚ A (1 / 24) * (e1 * e2) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have he1 := Multiset.esymm_of_card_lt (s := (0 : Multiset A)) (n := 1) (by simp)
    have he2 := Multiset.esymm_of_card_lt (s := (0 : Multiset A)) (n := 2) (by simp)
    refine ⟨by simp, by simp [he1], by simp [he1, he2], by simp [he1, he2]⟩
  | insert a s ha ih =>
    rcases ih with ⟨h0, h1, h2, h3⟩
    have ha1 : ((insert a s).val.map x).esymm 1 = (s.val.map x).esymm 1 + x a := by
      rw [Finset.insert_val_of_notMem ha, Multiset.map_cons,
        Cslib.ForMathlib.Multiset.esymm_cons_succ (x a) _ 0, Multiset.esymm_zero, mul_one]
    have ha2 : ((insert a s).val.map x).esymm 2 =
        (s.val.map x).esymm 2 + x a * (s.val.map x).esymm 1 := by
      rw [Finset.insert_val_of_notMem ha, Multiset.map_cons,
        Cslib.ForMathlib.Multiset.esymm_cons_succ (x a) _ 1]
    rw [Finset.prod_insert ha, ha1, ha2]
    set F := rescale (x a) (bernoulli'PowerSeries A)
    have hF0 : coeff 0 F = 1 := by simp [F, bernoulli'PowerSeries]
    have hF1 : coeff 1 F = algebraMap ℚ A (1 / 2) * x a := by
      simp [F, bernoulli'PowerSeries, one_div, mul_comm]
    have hF2 : coeff 2 F = algebraMap ℚ A (1 / 12) * x a ^ 2 := by
      simp only [F, coeff_rescale, bernoulli'PowerSeries, coeff_mk, bernoulli'_two,
        Nat.factorial_two, Nat.cast_ofNat]
      rw [show (6⁻¹ / (2 : ℚ)) = 1 / 12 by norm_num, mul_comm]
    have hF3 : coeff 3 F = 0 := by simp [F, bernoulli'PowerSeries]
    have q12 : algebraMap ℚ A (1 / 2) * algebraMap ℚ A (1 / 2) =
        algebraMap ℚ A (1 / 12) * 2 + algebraMap ℚ A (1 / 12) := by
      rw [← map_ofNat (algebraMap ℚ A) 2, ← map_mul, ← map_mul, ← map_add]; congr 1; norm_num
    have q24 : algebraMap ℚ A (1 / 2) * algebraMap ℚ A (1 / 12) = algebraMap ℚ A (1 / 24) := by
      rw [← map_mul]; congr 1; norm_num
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [coeff_zero_eq_constantCoeff_apply, map_mul]
      rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, hF0, h0,
        one_mul]
    · rw [coeff_mul, show antidiagonal 1 = {(0, 1), (1, 0)} by decide,
        Finset.sum_pair (by decide), hF0, h1, hF1, h0]; ring
    · rw [coeff_mul, show antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} by decide,
        Finset.sum_insert (by decide), Finset.sum_pair (by decide), hF0, h2, hF1, h1, hF2, h0]
      linear_combination (x a * (s.val.map x).esymm 1) * q12
    · rw [coeff_mul, show antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} by decide,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_pair (by decide), hF0, h3, hF1, h2, hF2, h1, hF3, h0]
      linear_combination (x a * (s.val.map x).esymm 1 ^ 2 + x a * (s.val.map x).esymm 2 +
        x a ^ 2 * (s.val.map x).esymm 1) * q24

/-- Degree-`0` coefficient of `splitTodd x` is `1`. -/
@[simp]
theorem coeff_zero_splitTodd {ι : Type*} [Fintype ι] (x : ι → A) :
    coeff 0 (splitTodd x) = 1 :=
  (coeff_splitTodd_low x Finset.univ).1

/-- Degree-`1` coefficient of `splitTodd x` is `(1 / 2) * e₁(x)`. -/
@[simp]
theorem coeff_one_splitTodd {ι : Type*} [Fintype ι] (x : ι → A) :
    coeff 1 (splitTodd x) = algebraMap ℚ A (1 / 2) * (Finset.univ.val.map x).esymm 1 :=
  (coeff_splitTodd_low x Finset.univ).2.1

/-- Degree-`2` coefficient of `splitTodd x` is `(1 / 12) * (e₁(x)^2 + e₂(x))`. -/
@[simp]
theorem coeff_two_splitTodd {ι : Type*} [Fintype ι] (x : ι → A) :
    coeff 2 (splitTodd x) = algebraMap ℚ A (1 / 12) *
      ((Finset.univ.val.map x).esymm 1 ^ 2 + (Finset.univ.val.map x).esymm 2) :=
  (coeff_splitTodd_low x Finset.univ).2.2.1

/-- Degree-`3` coefficient of `splitTodd x` is `(1 / 24) * (e₁(x) * e₂(x))`. -/
@[simp]
theorem coeff_three_splitTodd {ι : Type*} [Fintype ι] (x : ι → A) :
    coeff 3 (splitTodd x) = algebraMap ℚ A (1 / 24) *
      ((Finset.univ.val.map x).esymm 1 * (Finset.univ.val.map x).esymm 2) :=
  (coeff_splitTodd_low x Finset.univ).2.2.2

private theorem totalTodd_coeff_transfer (r m : ℕ) (P : MvPolynomial (Fin r) A)
    (h : (MvPolynomial.aeval (fun i : Fin r =>
        (Finset.univ.val.map (MvPolynomial.X : Fin r → MvPolynomial (Fin r) A)).esymm
          (i.val + 1))) P =
      coeff m (splitTodd (MvPolynomial.X : Fin r → MvPolynomial (Fin r) A)))
    (c : Fin r → A) :
    coeff m (totalTodd r c) = MvPolynomial.aeval c P := by
  let S := MvPolynomial (Fin r) A
  have hproj : (MvPolynomial.aeval c).toRingHom
      (coeff m (totalTodd r (MvPolynomial.X : Fin r → S))) =
      coeff m (totalTodd r c) := by
    rw [← coeff_map, totalTodd_map, aeval_X_comp_eq c]
  rw [← hproj]
  change MvPolynomial.aeval c (coeff m (totalTodd r (MvPolynomial.X : Fin r → S))) =
    MvPolynomial.aeval c P
  refine aeval_eq_of_esymm (coeff m (totalTodd r (MvPolynomial.X : Fin r → S))) P ?_ c
  let ψ : S →+* S := (MvPolynomial.aeval (fun i : Fin r =>
    (Finset.univ.val.map (MvPolynomial.X : Fin r → S)).esymm (i.val + 1))).toRingHom
  change ψ (coeff m (totalTodd r (MvPolynomial.X : Fin r → S))) = _
  rw [← coeff_map, totalTodd_map, aeval_X_comp_eq, totalTodd_esymm]
  exact h.symm

omit [Algebra ℚ A] in
private theorem extendChern_aeval_esymm (r m : ℕ) :
    MvPolynomial.aeval (fun i : Fin r =>
        (Finset.univ.val.map (MvPolynomial.X : Fin r → MvPolynomial (Fin r) A)).esymm
          (i.val + 1))
      (extendChern (MvPolynomial.X : Fin r → MvPolynomial (Fin r) A) m) =
      (Finset.univ.val.map (MvPolynomial.X : Fin r → MvPolynomial (Fin r) A)).esymm m := by
  change (MvPolynomial.aeval _).toRingHom (extendChern MvPolynomial.X m) = _
  rw [extendChern_map, aeval_X_comp_eq, extendChern_esymm_roots]

/-- Degree-`0` coefficient of `totalTodd r c` is `1`. -/
@[simp]
theorem coeff_zero_totalTodd (r : ℕ) (c : Fin r → A) : coeff 0 (totalTodd r c) = 1 := by
  rw [totalTodd_eq, coeff_zero_eq_constantCoeff_apply, constantCoeff_universalMulGenus]
  simp [bernoulli'PowerSeries]

/-- Degree-`1` coefficient of `totalTodd r c` is `(1 / 2) * c₁`. -/
@[simp]
theorem coeff_one_totalTodd (r : ℕ) (c : Fin r → A) :
    coeff 1 (totalTodd r c) = algebraMap ℚ A (1 / 2) * extendChern c 1 := by
  let S := MvPolynomial (Fin r) A
  have h := totalTodd_coeff_transfer r 1
    (MvPolynomial.C (algebraMap ℚ A (1 / 2)) * extendChern (MvPolynomial.X : Fin r → S) 1)
    (by
      rw [map_mul, MvPolynomial.aeval_C, ← IsScalarTower.algebraMap_apply ℚ A S,
        extendChern_aeval_esymm, coeff_one_splitTodd])
    c
  rw [h, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self_apply]
  change _ * (MvPolynomial.aeval c).toRingHom (extendChern MvPolynomial.X 1) = _
  rw [extendChern_map, aeval_X_comp_eq c]

/-- Degree-`2` coefficient of `totalTodd r c` is `(1 / 12) * (c₁^2 + c₂)`. -/
@[simp]
theorem coeff_two_totalTodd (r : ℕ) (c : Fin r → A) :
    coeff 2 (totalTodd r c) =
      algebraMap ℚ A (1 / 12) * (extendChern c 1 ^ 2 + extendChern c 2) := by
  let S := MvPolynomial (Fin r) A
  have h := totalTodd_coeff_transfer r 2
    (MvPolynomial.C (algebraMap ℚ A (1 / 12)) *
      (extendChern (MvPolynomial.X : Fin r → S) 1 ^ 2 +
        extendChern (MvPolynomial.X : Fin r → S) 2))
    (by
      rw [map_mul, map_add, map_pow, MvPolynomial.aeval_C,
        ← IsScalarTower.algebraMap_apply ℚ A S,
        extendChern_aeval_esymm, extendChern_aeval_esymm, coeff_two_splitTodd])
    c
  rw [h, map_mul, map_add, map_pow, MvPolynomial.aeval_C, Algebra.algebraMap_self_apply]
  change _ * ((MvPolynomial.aeval c).toRingHom (extendChern MvPolynomial.X 1) ^ 2 +
    (MvPolynomial.aeval c).toRingHom (extendChern MvPolynomial.X 2)) = _
  simp only [extendChern_map, aeval_X_comp_eq c]

/-- Degree-`3` coefficient of `totalTodd r c` is `(1 / 24) * (c₁ * c₂)`. -/
@[simp]
theorem coeff_three_totalTodd (r : ℕ) (c : Fin r → A) :
    coeff 3 (totalTodd r c) =
      algebraMap ℚ A (1 / 24) * (extendChern c 1 * extendChern c 2) := by
  let S := MvPolynomial (Fin r) A
  have h := totalTodd_coeff_transfer r 3
    (MvPolynomial.C (algebraMap ℚ A (1 / 24)) *
      (extendChern (MvPolynomial.X : Fin r → S) 1 *
        extendChern (MvPolynomial.X : Fin r → S) 2))
    (by
      rw [map_mul, map_mul, MvPolynomial.aeval_C, ← IsScalarTower.algebraMap_apply ℚ A S,
        extendChern_aeval_esymm, extendChern_aeval_esymm, coeff_three_splitTodd])
    c
  rw [h, map_mul, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self_apply]
  change _ * ((MvPolynomial.aeval c).toRingHom (extendChern MvPolynomial.X 1) *
    (MvPolynomial.aeval c).toRingHom (extendChern MvPolynomial.X 2)) = _
  simp only [extendChern_map, aeval_X_comp_eq c]

/-- Alternating exponential product identity for the split Todd series (algebraic step toward
Hirzebruch Todd-genus / K-theory identities, `#17922`):
`splitTodd x * ∏ i, (1 - exp(-x_i X)) = (∏ i, x_i) X^r`. -/
theorem splitTodd_mul_alternating_exp_neg {ι : Type*} [Fintype ι] (x : ι → A) :
    splitTodd x * (∏ i : ι, (1 - rescale (-x i) (exp A))) =
      C (∏ i : ι, x i) * X ^ Fintype.card ι := by
  rw [splitTodd_eq, mulGenus_eq, ← Finset.prod_mul_distrib]
  have hterm : ∀ i : ι,
      rescale (x i) (bernoulli'PowerSeries A) * (1 - rescale (-x i) (exp A)) =
        C (x i) * X := by
    intro i
    have h := congrArg (rescale (x i)) (bernoulli'PowerSeries_mul_one_sub_exp_neg (A := A))
    rw [map_mul, map_sub, map_one, evalNegHom, rescale_rescale, neg_one_mul, rescale_X] at h
    exact h
  simp_rw [hterm, Finset.prod_mul_distrib, ← map_prod, Finset.prod_const, Finset.card_univ]

/-- Coefficient extraction of `splitTodd_mul_alternating_exp_neg`. -/
theorem coeff_splitTodd_mul_alternating_exp_neg {ι : Type*} [Fintype ι] (x : ι → A) (k : ℕ) :
    coeff k (splitTodd x * (∏ i : ι, (1 - rescale (-x i) (exp A)))) =
      if k = Fintype.card ι then ∏ i : ι, x i else 0 := by
  rw [splitTodd_mul_alternating_exp_neg, coeff_C_mul_X_pow]

end ToddClass

/-! ### 8. Checked Inline Examples -/

section Examples

private example :
    segreClass (fun k : ℕ => if k = 1 then (3 : ℤ) else if k = 2 then 5 else 0) 1 = -3 ∧
    segreClass (fun k : ℕ => if k = 1 then (3 : ℤ) else if k = 2 then 5 else 0) 2 = 4 ∧
    segreClass (fun k : ℕ => if k = 1 then (3 : ℤ) else if k = 2 then 5 else 0) 3 = 3 := by
  have hc3 : (fun k : ℕ => if k = 1 then (3 : ℤ) else if k = 2 then 5 else 0) 3 = 0 := rfl
  refine ⟨by simp, by simp, ?_⟩
  rw [segreClass_succ_eq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.zero_add, Nat.sub_zero, Nat.sub_one, Nat.pred_succ, Nat.sub_self,
    segreClass_zero, mul_one, segreClass_one, segreClass_two, hc3]
  norm_num

private example :
    twistChern 0 (fun _ : ℕ => (99 : ℤ)) 7 1 = 0 ∧
    twistChern 2 (fun k : ℕ => if k = 1 then (3 : ℤ) else if k = 2 then 5 else 0) 2 1 = 7 := by
  refine ⟨twistChern_zero_rank _ _ (by decide), ?_⟩
  rw [twistChern_one (by decide)]
  norm_num

private example :
    let c : Fin 2 → ℚ := ![3, 2]
    coeff 2 (totalTodd 2 c) = 11 / 12 ∧ coeff 3 (totalTodd 2 c) = 1 / 4 := by
  intro c
  have h1 : extendChern c 1 = 3 := extendChern_succ c 0
  have h2 : extendChern c 2 = 2 := extendChern_succ c 1
  simp only [coeff_two_totalTodd, coeff_three_totalTodd, h1, h2, Algebra.algebraMap_self,
    RingHom.id_apply]
  norm_num

private example :
    let c : Fin 1 → ℚ := ![5]
    coeff 2 (totalTodd 1 c) = 25 / 12 ∧ coeff 3 (totalTodd 1 c) = 0 := by
  intro c
  have h1 : extendChern c 1 = 5 := extendChern_succ c 0
  have h2 : extendChern c 2 = 0 := extendChern_of_gt c (by decide)
  simp only [coeff_two_totalTodd, coeff_three_totalTodd, h1, h2, Algebra.algebraMap_self,
    RingHom.id_apply]
  norm_num

private example :
    coeff 2 (splitTodd (![2, 3] : Fin 2 → ℚ) *
      ∏ i : Fin 2, (1 - rescale (-(![2, 3] : Fin 2 → ℚ) i) (exp ℚ))) = 6 := by
  rw [coeff_splitTodd_mul_alternating_exp_neg]
  norm_num

end Examples

end Cslib.ForMathlib.AlgebraicGeometry.ChernSegre

end
