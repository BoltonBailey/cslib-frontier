/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.MacWilliamsGleasonAndMDS.MacWilliams
public import Mathlib.Algebra.Polynomial.Eval.Defs
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Positivity.Finset

/-!
# Self-Dual Codes, Polynomial Homogenization, and Length/Weight Divisibility

This module defines self-dual (`IsSelfDualCode`) and doubly-even binary self-dual (`IsTypeIICode`)
linear codes, develops the univariate/bivariate homogenization bridge (`homog`, `macwSubst`,
`macwPoly`, `weightPoly`) for MacWilliams transformations over `ℤ[X]` and `ℤ[X, Y]`,
and establishes the fundamental weight and length divisibility theorems for Type I, Type II, and
Type III self-dual codes without importing `Real`.

## Main definitions

* `Cslib.Code.MacWilliamsGleason.IsSelfDualCode`: self-dual linear code (`orthoDualCode C = C`).
* `Cslib.Code.MacWilliamsGleason.IsTypeIICode`: binary doubly-even self-dual code (`4 ∣ wt(c)`).
* `Cslib.Code.MacWilliamsGleason.homog`, `Cslib.Code.MacWilliamsGleason.macwSubst`,
  `Cslib.Code.MacWilliamsGleason.macwPoly`, `Cslib.Code.MacWilliamsGleason.weightPoly`:
  homogenization and univariate MacWilliams operators.

## Main results

* `Cslib.Code.MacWilliamsGleason.selfDual_macwPoly`: univariate MacWilliams eigenpolynomial
  equation for every self-dual linear code.
* `Cslib.Code.MacWilliamsGleason.even_weight_of_selfDual_zmod2`: every codeword of a binary
  self-dual code has even Hamming weight.
* `Cslib.Code.MacWilliamsGleason.three_dvd_weight_of_selfDual_zmod3`: every codeword of a ternary
  self-dual code has Hamming weight divisible by `3`.
* `Cslib.Code.MacWilliamsGleason.eight_dvd_of_typeII`: every binary Type II code has length
  divisible by `8`.
* `Cslib.Code.MacWilliamsGleason.four_dvd_of_typeIII`: every ternary Type III self-dual code has
  length divisible by `4`.

## Implementation notes

The length divisibility theorems `8 ∣ n` (Type II) and `4 ∣ n` (Type III) are proved purely over
`ℤ[X]` without complex roots of unity: working modulo the monic quadratic cyclotomic polynomials
`Φ(X) = X^2 + 1` (for Type II, where `Φ ∣ X^4 - 1`) and `Φ(X) = X^2 + X + 1` (for Type III, where
`Φ ∣ X^3 - 1`), the self-dual MacWilliams equation reduces to a divisibility constraint on a
degree-`≤ 1` remainder (`eq_zero_of_monic_deg_two_dvd_deg_le_one`), forcing `4 ∣ k` and `2 ∣ k`
respectively.

## References

* A. M. Gleason, *Weight polynomials of self-dual codes and the MacWilliams identities*, Actes
  Congr. Intern. Math. Nice (1970/1971).
* [F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*]
  [MacWilliamsSloane1977].
-/

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

assert_not_exists Real

public section

namespace Cslib.Code.MacWilliamsGleason

open Finset

universe u

/-- A linear code `C` is self-dual if `orthoDualCode C = C`. -/
@[expose] def IsSelfDualCode {F : Type u} [CommRing F] {n : ℕ}
    (C : Submodule F (Fin n → F)) : Prop :=
  orthoDualCode C = C

/-- A binary linear code `C` is Type II (doubly-even self-dual) if `IsSelfDualCode C` and every
codeword weight is divisible by `4`. -/
@[expose] def IsTypeIICode {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) : Prop :=
  IsSelfDualCode C ∧ ∀ c ∈ C, 4 ∣ vecHammingWeight c

/-! ### Polynomial homogenization and MacWilliams specialization -/

/-- Degree-`N` bivariate homogenization `∑_{w=0}^N p_w X^{N - w} Y^w ∈ ℤ[X, Y]` of `p ∈ ℤ[T]`. -/
@[expose] noncomputable def homog (N : ℕ) (p : Polynomial ℤ) : MvPolynomial (Fin 2) ℤ :=
  ∑ w ∈ range (N + 1),
    MvPolynomial.C (p.coeff w) * MvPolynomial.X 0 ^ (N - w) * MvPolynomial.X 1 ^ w

/-- Dehomogenization `ℤ[X, Y] →ₐ[ℤ] ℤ[T]` sending `(X, Y) ↦ (1, T)`. -/
private noncomputable def dehom : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] Polynomial ℤ :=
  MvPolynomial.aeval ![1, Polynomial.X]

/-- Bivariate `q`-ary MacWilliams linear substitution `(X, Y) ↦ (X + (q - 1)Y, X - Y)`. -/
@[expose] noncomputable def macwSubst (q : ℤ) :
    MvPolynomial (Fin 2) ℤ →ₐ[ℤ] MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.aeval
    ![MvPolynomial.X 0 + MvPolynomial.C (q - 1) * MvPolynomial.X 1,
      MvPolynomial.X 0 - MvPolynomial.X 1]

/-- Univariate degree-`N` MacWilliams transform of `p ∈ ℤ[T]`. -/
@[expose] noncomputable def macwPoly (q : ℤ) (N : ℕ) (p : Polynomial ℤ) : Polynomial ℤ :=
  ∑ w ∈ range (N + 1),
    Polynomial.C (p.coeff w) * (1 + Polynomial.C (q - 1) * Polynomial.X) ^ (N - w) *
      (1 - Polynomial.X) ^ w

/-- Univariate weight enumerator `∑_{w=0}^n A_w(C) T^w ∈ ℤ[T]` of a finite linear code `C`. -/
@[expose] noncomputable def weightPoly {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {n : ℕ} (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)] : Polynomial ℤ :=
  ∑ w ∈ range (n + 1), Polynomial.C (weightCount C w : ℤ) * Polynomial.X ^ w

section WeightPoly

variable {F : Type*} [CommRing F] [Fintype F] [DecidableEq F] {n : ℕ}

/-- For `w ≤ n`, the `w`-th coefficient of `weightPoly C` is `weightCount C w`. -/
theorem coeff_weightPoly_le (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)] {w : ℕ}
    (hw : w ≤ n) : (weightPoly C).coeff w = (weightCount C w : ℤ) := by
  unfold weightPoly
  rw [Polynomial.finsetSum_coeff, sum_eq_single w]
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
  · intro j _ hjw
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with h
    · exact absurd h.symm hjw
    · exact mul_zero _
  · intro hnot
    exact absurd (mem_range.mpr (by omega)) hnot

/-- Coefficients of `weightPoly C` vanish above degree `n`. -/
theorem coeff_weightPoly_gt (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)] (w : ℕ)
    (hw : w > n) : (weightPoly C).coeff w = 0 := by
  unfold weightPoly
  rw [Polynomial.finsetSum_coeff]
  refine sum_eq_zero fun j hj => ?_
  have hj' : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with h
  · omega
  · exact mul_zero _

/-- The homogeneous weight enumerator is the degree-`n` homogenization of `weightPoly C`. -/
theorem homWeightEnum_eq_homog (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)] :
    homWeightEnum C = homog n (weightPoly C) := by
  unfold homWeightEnum homog
  refine sum_congr rfl fun w hw => ?_
  rw [coeff_weightPoly_le C (Nat.lt_succ_iff.mp (mem_range.mp hw))]

end WeightPoly

/-- A polynomial whose coefficients vanish above `N` equals its truncated power expansion. -/
private theorem poly_eq_sum_range {N : ℕ} {p : Polynomial ℤ} (hp : ∀ w > N, p.coeff w = 0) :
    p = ∑ w ∈ range (N + 1), Polynomial.C (p.coeff w) * Polynomial.X ^ w :=
  Polynomial.as_sum_range_C_mul_X_pow' p
    (Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hp))

/-- Dehomogenization is a left inverse to `homog N` on polynomials of degree at most `N`. -/
private theorem dehom_homog {N : ℕ} {p : Polynomial ℤ} (hp : ∀ w > N, p.coeff w = 0) :
    dehom (homog N p) = p := by
  have hsum : dehom (homog N p) =
      ∑ w ∈ range (N + 1), Polynomial.C (p.coeff w) * Polynomial.X ^ w := by
    unfold dehom homog
    rw [map_sum]
    refine sum_congr rfl fun w _ => ?_
    simp
  rw [hsum, ← poly_eq_sum_range hp]

/-- `homog N` preserves addition. -/
theorem homog_add (N : ℕ) (p q : Polynomial ℤ) :
    homog N (p + q) = homog N p + homog N q := by
  simp only [homog, Polynomial.coeff_add, map_add, add_mul, sum_add_distrib]

/-- `homog N` preserves subtraction. -/
theorem homog_sub (N : ℕ) (p q : Polynomial ℤ) :
    homog N (p - q) = homog N p - homog N q := by
  simp only [homog, Polynomial.coeff_sub, map_sub, sub_mul, sum_sub_distrib]

/-- `homog N` commutes with scalar multiplication by `Polynomial.C c`. -/
theorem homog_C_mul (N : ℕ) (c : ℤ) (p : Polynomial ℤ) :
    homog N (Polynomial.C c * p) = MvPolynomial.C c * homog N p := by
  simp only [homog, Polynomial.coeff_C_mul, map_mul, mul_assoc, mul_sum]

/-- `homog N` maps `X^i` (for `i ≤ N`) to `X₀^{N - i} X₁^i`. -/
theorem homog_X_pow {N i : ℕ} (hi : i ≤ N) :
    homog N (Polynomial.X ^ i) = MvPolynomial.X 0 ^ (N - i) * MvPolynomial.X 1 ^ i := by
  unfold homog
  rw [sum_eq_single i]
  · simp only [Polynomial.coeff_X_pow_self, map_one, one_mul]
  · intro w _ hwi
    rw [Polynomial.coeff_X_pow]
    split_ifs with h
    · exact absurd h hwi
    · simp only [map_zero, zero_mul]
  · intro hi'
    exact absurd (mem_range.mpr (by omega)) hi'

private theorem homog_sum {ι : Type*} (s : Finset ι) (N : ℕ) (f : ι → Polynomial ℤ) :
    homog N (∑ i ∈ s, f i) = ∑ i ∈ s, homog N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [homog]
  | insert a s ha ih => rw [sum_insert ha, homog_add, ih, sum_insert ha]

/-- `homog` is multiplicative with respect to adding degree bounds. -/
theorem homog_mul {N₁ N₂ : ℕ} {p q : Polynomial ℤ}
    (hp : ∀ i > N₁, p.coeff i = 0) (hq : ∀ j > N₂, q.coeff j = 0) :
    homog (N₁ + N₂) (p * q) = homog N₁ p * homog N₂ q := by
  conv_lhs => rw [poly_eq_sum_range hp, poly_eq_sum_range hq, sum_mul]
  conv_rhs => rw [poly_eq_sum_range hp, poly_eq_sum_range hq, homog_sum, homog_sum, sum_mul]
  simp only [mul_sum, homog_sum]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  have hi' : i ≤ N₁ := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hj' : j ≤ N₂ := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hterm :
      Polynomial.C (p.coeff i) * Polynomial.X ^ i *
          (Polynomial.C (q.coeff j) * Polynomial.X ^ j) =
        Polynomial.C (p.coeff i * q.coeff j) * Polynomial.X ^ (i + j) := by
    rw [map_mul, pow_add]
    ring
  rw [hterm, homog_C_mul, homog_C_mul, homog_C_mul, homog_X_pow (by omega),
    homog_X_pow hi', homog_X_pow hj', map_mul]
  have hsub : N₁ + N₂ - (i + j) = (N₁ - i) + (N₂ - j) := by omega
  rw [hsub, pow_add, pow_add]
  ring

/-- Product of polynomials vanishing above `N₁` and `N₂` vanishes above `N₁ + N₂`. -/
theorem coeff_mul_gt {N₁ N₂ : ℕ} {p q : Polynomial ℤ}
    (hp : ∀ i > N₁, p.coeff i = 0) (hq : ∀ j > N₂, q.coeff j = 0)
    (w : ℕ) (hw : w > N₁ + N₂) : (p * q).coeff w = 0 := by
  rw [Polynomial.coeff_mul]
  refine sum_eq_zero fun x hx => ?_
  have hsum : x.fst + x.snd = w := mem_antidiagonal.mp hx
  by_cases h1 : x.fst > N₁
  · rw [hp x.fst h1, zero_mul]
  · rw [hq x.snd (by omega), mul_zero]

/-- The `m`-th power of a polynomial vanishing above `d` vanishes above `d * m`. -/
theorem coeff_pow_gt {d : ℕ} {p : Polynomial ℤ} (hp : ∀ i > d, p.coeff i = 0) :
    ∀ (m w : ℕ), w > d * m → (p ^ m).coeff w = 0
  | 0, w, hw => by
      rw [pow_zero, Polynomial.coeff_one]
      split_ifs <;> omega
  | m + 1, w, hw => by
      rw [pow_succ]
      exact coeff_mul_gt (coeff_pow_gt hp m) hp w (by linarith)

/-- `homog` commutes with taking powers when degree bounds scale linearly. -/
theorem homog_pow {d : ℕ} {p : Polynomial ℤ} (hp : ∀ i > d, p.coeff i = 0) (m : ℕ) :
    homog (d * m) (p ^ m) = homog d p ^ m := by
  induction m with
  | zero =>
      have h1 : (1 : Polynomial ℤ) = Polynomial.X ^ 0 := by simp
      rw [Nat.mul_zero, pow_zero, pow_zero, h1, homog_X_pow (le_refl 0)]
      simp
  | succ m ih =>
      have hmul : d * (m + 1) = d * m + d := by ring
      rw [hmul, pow_succ, homog_mul (coeff_pow_gt hp m) hp, ih, pow_succ]

private theorem coeff_linear_pow_gt (a b : ℤ) (k : ℕ) (w : ℕ) (hw : w > k) :
    ((Polynomial.C a + Polynomial.C b * Polynomial.X) ^ k).coeff w = 0 := by
  refine coeff_pow_gt (d := 1) (fun i hi => ?_) k w (by omega)
  rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul, Polynomial.coeff_X]
  split_ifs <;> omega

private theorem homog_one_add_C_mul_X (b : ℤ) :
    homog 1 (1 + Polynomial.C b * Polynomial.X) =
      MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1 := by
  have hX0 : (1 : Polynomial ℤ) = Polynomial.X ^ 0 := by simp
  have hX1 : (Polynomial.X : Polynomial ℤ) = Polynomial.X ^ 1 := by simp
  rw [hX0, homog_add, homog_X_pow (by decide), homog_C_mul, hX1, homog_X_pow (by decide)]
  simp

/-- Coefficients of `macwPoly q N p` vanish above degree `N`. -/
private theorem coeff_macwPoly_gt (q : ℤ) (N : ℕ) (p : Polynomial ℤ) (w : ℕ) (hw : w > N) :
    (macwPoly q N p).coeff w = 0 := by
  unfold macwPoly
  rw [Polynomial.finsetSum_coeff]
  refine sum_eq_zero fun j hj => ?_
  have hj' : j ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [mul_assoc, Polynomial.coeff_C_mul]
  have h1 : ∀ i > N - j, ((1 + Polynomial.C (q - 1) * Polynomial.X) ^ (N - j)).coeff i = 0 := by
    intro i hi
    have hA : (1 + Polynomial.C (q - 1) * Polynomial.X : Polynomial ℤ) =
        Polynomial.C 1 + Polynomial.C (q - 1) * Polynomial.X := by simp
    rw [hA]
    exact coeff_linear_pow_gt 1 (q - 1) (N - j) i hi
  have h2 : ∀ i > j, ((1 - Polynomial.X : Polynomial ℤ) ^ j).coeff i = 0 := by
    intro i hi
    have hB : (1 - Polynomial.X : Polynomial ℤ) =
        Polynomial.C 1 + Polynomial.C (-1) * Polynomial.X := by simp [sub_eq_add_neg]
    rw [hB]
    exact coeff_linear_pow_gt 1 (-1) j i hi
  rw [coeff_mul_gt h1 h2 w (by omega), mul_zero]

/-- Bivariate MacWilliams substitution intertwines with degree-`N` homogenization via `macwPoly`. -/
private theorem macwSubst_homog (q : ℤ) (N : ℕ) (p : Polynomial ℤ) :
    macwSubst q (homog N p) = homog N (macwPoly q N p) := by
  unfold macwPoly
  rw [homog_sum]
  conv_lhs =>
    unfold macwSubst homog
    rw [map_sum]
  refine sum_congr rfl fun w hw => ?_
  have hw' : w ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hw)
  have hlhs_w :
      macwSubst q (MvPolynomial.C (p.coeff w) * MvPolynomial.X 0 ^ (N - w) * MvPolynomial.X 1 ^ w) =
        MvPolynomial.C (p.coeff w) *
          ((MvPolynomial.X 0 + MvPolynomial.C (q - 1) * MvPolynomial.X 1) ^ (N - w) *
            (MvPolynomial.X 0 - MvPolynomial.X 1) ^ w) := by
    unfold macwSubst
    simp [mul_assoc]
  change macwSubst q _ = _
  rw [hlhs_w, mul_assoc, homog_C_mul]
  congr 1
  have hA : (1 + Polynomial.C (q - 1) * Polynomial.X : Polynomial ℤ) =
      Polynomial.C 1 + Polynomial.C (q - 1) * Polynomial.X := by simp
  have hB : (1 - Polynomial.X : Polynomial ℤ) =
      Polynomial.C 1 + Polynomial.C (-1) * Polynomial.X := by simp [sub_eq_add_neg]
  have hdegA : ∀ i > 1, (1 + Polynomial.C (q - 1) * Polynomial.X : Polynomial ℤ).coeff i = 0 := by
    intro i hi
    rw [hA, ← pow_one (Polynomial.C 1 + Polynomial.C (q - 1) * Polynomial.X)]
    exact coeff_linear_pow_gt 1 (q - 1) 1 i hi
  have hdegB : ∀ i > 1, (1 - Polynomial.X : Polynomial ℤ).coeff i = 0 := by
    intro i hi
    rw [hB, ← pow_one (Polynomial.C 1 + Polynomial.C (-1) * Polynomial.X)]
    exact coeff_linear_pow_gt 1 (-1) 1 i hi
  have hN : N = 1 * (N - w) + 1 * w := by omega
  conv_rhs =>
    arg 1
    rw [hN]
  rw [homog_mul (coeff_pow_gt hdegA (N - w)) (coeff_pow_gt hdegB w),
    homog_pow hdegA (N - w), homog_pow hdegB w, homog_one_add_C_mul_X]
  have hhomB : homog 1 (1 - Polynomial.X) = MvPolynomial.X 0 - MvPolynomial.X 1 := by
    have hB' : (1 - Polynomial.X : Polynomial ℤ) = 1 + Polynomial.C (-1) * Polynomial.X := by
      simp [sub_eq_add_neg]
    rw [hB', homog_one_add_C_mul_X]
    simp [sub_eq_add_neg]
  rw [hhomB]

/-- `macwPoly` is multiplicative with respect to adding degree bounds. -/
theorem macwPoly_mul (q : ℤ) {N₁ N₂ : ℕ} {p r : Polynomial ℤ}
    (hp : ∀ i > N₁, p.coeff i = 0) (hr : ∀ j > N₂, r.coeff j = 0) :
    macwPoly q (N₁ + N₂) (p * r) = macwPoly q N₁ p * macwPoly q N₂ r := by
  have h1 := coeff_macwPoly_gt q (N₁ + N₂) (p * r)
  have h2 := coeff_mul_gt (coeff_macwPoly_gt q N₁ p) (coeff_macwPoly_gt q N₂ r)
  rw [← dehom_homog h1, ← macwSubst_homog, homog_mul hp hr, map_mul,
    macwSubst_homog, macwSubst_homog, ← homog_mul (coeff_macwPoly_gt q N₁ p)
      (coeff_macwPoly_gt q N₂ r), dehom_homog h2]

/-- Descends a bivariate MacWilliams eigenpolynomial equation on `homog N p` to `macwPoly`. -/
theorem macwPoly_of_bivariate (q eig : ℤ) (N : ℕ) {p : Polynomial ℤ}
    (hp : ∀ i > N, p.coeff i = 0)
    (hbiv : MvPolynomial.C eig * homog N p = macwSubst q (homog N p)) :
    Polynomial.C eig * p = macwPoly q N p := by
  have hL : ∀ i > N, (Polynomial.C eig * p).coeff i = 0 := by
    intro i hi
    rw [Polynomial.coeff_C_mul, hp i hi, mul_zero]
  rw [← dehom_homog hL, homog_C_mul, hbiv, macwSubst_homog,
    dehom_homog (coeff_macwPoly_gt q N p)]

/-! ### Self-dual MacWilliams specialization and codeword weight divisibility -/

/-- A self-dual linear code satisfies the univariate MacWilliams eigenpolynomial equation and
evaluates to `|C| = q^{dim C}` at `1`. -/
theorem selfDual_macwPoly {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)] (hC : IsSelfDualCode C) :
    Polynomial.C ((Fintype.card F ^ Module.finrank F C : ℕ) : ℤ) * weightPoly C =
      macwPoly (Fintype.card F : ℤ) n (weightPoly C) ∧
    (weightPoly C).eval 1 = ((Fintype.card F ^ Module.finrank F C : ℕ) : ℤ) := by
  classical
  have hm := macwilliams_homWeightEnum C
  rw [homWeightEnum_congr hC, homWeightEnum_eq_homog] at hm
  change MvPolynomial.C ((Fintype.card F ^ Module.finrank F C : ℕ) : ℤ) *
      homog n (weightPoly C) = macwSubst (Fintype.card F : ℤ) (homog n (weightPoly C)) at hm
  rw [← homog_C_mul, macwSubst_homog] at hm
  have hpoly : Polynomial.C ((Fintype.card F ^ Module.finrank F C : ℕ) : ℤ) * weightPoly C =
      macwPoly (Fintype.card F : ℤ) n (weightPoly C) := by
    have hL : ∀ w > n,
        (Polynomial.C ((Fintype.card F ^ Module.finrank F C : ℕ) : ℤ) * weightPoly C).coeff w =
          0 := by
      intro w hw
      rw [Polynomial.coeff_C_mul, coeff_weightPoly_gt C w hw, mul_zero]
    rw [← dehom_homog hL, hm, dehom_homog (coeff_macwPoly_gt _ n _)]
  refine ⟨hpoly, ?_⟩
  have hev0 := congrArg (Polynomial.eval 0) hpoly
  rw [Polynomial.eval_mul, Polynomial.eval_C, ← Polynomial.coeff_zero_eq_eval_zero,
    coeff_weightPoly_le C (Nat.zero_le n), weightCount_zero C, Nat.cast_one,
    mul_one] at hev0
  unfold macwPoly at hev0
  rw [Polynomial.eval_finsetSum] at hev0
  have hrhs :
      (∑ w ∈ range (n + 1),
        (Polynomial.C ((weightPoly C).coeff w) *
          (1 + Polynomial.C ((Fintype.card F : ℤ) - 1) * Polynomial.X) ^ (n - w) *
            (1 - Polynomial.X) ^ w).eval 0) =
      (weightPoly C).eval 1 := by
    conv_rhs => rw [poly_eq_sum_range (coeff_weightPoly_gt C)]
    rw [Polynomial.eval_finsetSum]
    refine sum_congr rfl fun w _ => ?_
    simp
  linarith

/-- A self-dual code of length `n` has dimension `n / 2`, i.e., `2 * finrank F C = n`. -/
theorem finrank_selfDual_two_mul {F : Type*} [Field F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (hC : IsSelfDualCode C) :
    2 * Module.finrank F C = n := by
  have h := (finrank_add_finrank_orthoDualCode_and_bidual C).left
  rw [hC] at h
  omega

private theorem dvd_weight_of_selfDual_zmod {m n : ℕ}
    (hbit : ∀ x : ZMod m, ((if x ≠ 0 then 1 else 0 : ℕ) : ZMod m) = x * x)
    (C : Submodule (ZMod m) (Fin n → ZMod m)) (hC : IsSelfDualCode C)
    {c : Fin n → ZMod m} (hc : c ∈ C) :
    m ∣ vecHammingWeight c := by
  have hdot : dotProduct c c = 0 := by
    have hc' : c ∈ orthoDualCode C := hC.symm ▸ hc
    exact hc' c hc
  have hcast : (vecHammingWeight c : ZMod m) = dotProduct c c := by
    unfold vecHammingWeight dotProduct
    rw [card_filter, Nat.cast_sum]
    exact sum_congr rfl fun i _ => hbit (c i)
  rw [hdot] at hcast
  exact (ZMod.natCast_eq_zero_iff (vecHammingWeight c) m).mp hcast

/-- Every codeword of a binary self-dual linear code has even Hamming weight. -/
theorem even_weight_of_selfDual_zmod2 {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hC : IsSelfDualCode C) {c : Fin n → ZMod 2} (hc : c ∈ C) :
    Even (vecHammingWeight c) :=
  even_iff_two_dvd.mpr (dvd_weight_of_selfDual_zmod (by decide) C hC hc)

/-- Every codeword of a ternary self-dual linear code has Hamming weight divisible by `3`. -/
theorem three_dvd_weight_of_selfDual_zmod3 {n : ℕ} (C : Submodule (ZMod 3) (Fin n → ZMod 3))
    (hC : IsSelfDualCode C) {c : Fin n → ZMod 3} (hc : c ∈ C) :
    3 ∣ vecHammingWeight c :=
  dvd_weight_of_selfDual_zmod (by decide) C hC hc

/-- If every codeword weight in `C` is divisible by `s`, every nonzero coefficient index of
`weightPoly C` is divisible by `s`. -/
theorem dvd_of_coeff_weightPoly_ne_zero {F : Type*} [CommRing F] [Fintype F]
    [DecidableEq F] {n s : ℕ} (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)]
    (hdiv : ∀ c ∈ C, s ∣ vecHammingWeight c) {w : ℕ}
    (hw : (weightPoly C).coeff w ≠ 0) : s ∣ w := by
  by_cases hwn : w ≤ n
  · rw [coeff_weightPoly_le C hwn, Nat.cast_ne_zero] at hw
    unfold weightCount at hw
    rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hw) with ⟨c, hc⟩
    rw [mem_filter] at hc
    exact hc.right.right ▸ hdiv c hc.right.left
  · exact absurd (coeff_weightPoly_gt C w (by omega)) hw

private theorem eq_zero_of_monic_deg_two_dvd_deg_le_one {Φ p : Polynomial ℤ}
    (hmon : Φ.Monic) (hdeg : Φ.natDegree = 2)
    (hp : ∀ i ≥ 2, p.coeff i = 0) (hdvd : Φ ∣ p) : p = 0 := by
  rcases hdvd with ⟨q, rfl⟩
  by_cases hq : q = 0
  · simp only [hq, mul_zero]
  · have hnd : (Φ * q).natDegree = Φ.natDegree + q.natDegree :=
      hmon.natDegree_mul' hq
    have hle : (Φ * q).natDegree ≤ 1 :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => hp i (by omega)
    omega

/-- Reduces the self-dual MacWilliams equation modulo a polynomial `Φ` under which `X^s ≡ 1`,
`(1 - X)^s ≡ A^s`, and `A^2 ≡ B`, yielding `Φ ∣ M * (B^k - M)`. -/
private theorem dvd_selfDual_macw_diff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n s : ℕ} (C : Submodule F (Fin n → F))
    (hC : IsSelfDualCode C) (hdiv : ∀ c ∈ C, s ∣ vecHammingWeight c)
    (Φ B : Polynomial ℤ)
    (hΦX : Φ ∣ Polynomial.X ^ s - 1)
    (hΦM :
      Φ ∣ (1 - Polynomial.X) ^ s -
        (1 + Polynomial.C ((Fintype.card F : ℤ) - 1) * Polynomial.X) ^ s)
    (hΦB :
      Φ ∣ (1 + Polynomial.C ((Fintype.card F : ℤ) - 1) * Polynomial.X) ^ 2 - B) :
    Φ ∣ Polynomial.C ((Fintype.card F ^ Module.finrank F C : ℕ) : ℤ) *
      (B ^ Module.finrank F C -
        Polynomial.C ((Fintype.card F ^ Module.finrank F C : ℕ) : ℤ)) := by
  classical
  obtain ⟨hpoly, heval1⟩ := selfDual_macwPoly C hC
  set k := Module.finrank F C
  set q : ℤ := (Fintype.card F : ℤ)
  set M : ℤ := ((Fintype.card F ^ k : ℕ) : ℤ)
  set A : Polynomial ℤ := 1 + Polynomial.C (q - 1) * Polynomial.X
  have hn : 2 * k = n := finrank_selfDual_two_mul C hC
  have hs_sum : ∑ w ∈ range (n + 1), (weightPoly C).coeff w = M := by
    rw [← heval1]
    conv_rhs => rw [poly_eq_sum_range (coeff_weightPoly_gt C)]
    rw [Polynomial.eval_finsetSum]
    refine sum_congr rfl fun w _ => ?_
    simp
  -- Step 1: modulo `Φ`, `weightPoly C ≡ M` because every nonzero term has `s ∣ w`.
  have hdvd_L : Φ ∣ weightPoly C - Polynomial.C M := by
    have heq : weightPoly C - Polynomial.C M =
        ∑ w ∈ range (n + 1),
          Polynomial.C ((weightPoly C).coeff w) * (Polynomial.X ^ w - 1) := by
      conv_lhs =>
        lhs
        rw [poly_eq_sum_range (coeff_weightPoly_gt C)]
      sum_ring [← hs_sum, map_sum]
    rw [heq]
    refine dvd_sum fun w _ => ?_
    by_cases hw0 : (weightPoly C).coeff w = 0
    · simp only [hw0, map_zero, zero_mul, dvd_zero]
    · rcases dvd_of_coeff_weightPoly_ne_zero C hdiv hw0 with ⟨r, rfl⟩
      have hr := sub_dvd_pow_sub_pow ((Polynomial.X : Polynomial ℤ) ^ s) 1 r
      rw [← pow_mul, one_pow] at hr
      exact dvd_mul_of_dvd_right (dvd_trans hΦX hr) _
  -- Step 2: modulo `Φ`, `macwPoly q n (weightPoly C) ≡ M * A^n ≡ M * B^k`.
  have hdvd_M1 : Φ ∣ macwPoly q n (weightPoly C) - Polynomial.C M * A ^ n := by
    have heq : macwPoly q n (weightPoly C) - Polynomial.C M * A ^ n =
        ∑ w ∈ range (n + 1), Polynomial.C ((weightPoly C).coeff w) *
          A ^ (n - w) * ((1 - Polynomial.X) ^ w - A ^ w) := by
      unfold macwPoly
      rw [← hs_sum, map_sum, sum_mul, ← sum_sub_distrib]
      refine sum_congr rfl fun w hw => ?_
      have hw' : w ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hw)
      have hnw : A ^ n = A ^ (n - w) * A ^ w := by
        rw [← pow_add, Nat.sub_add_cancel hw']
      change Polynomial.C ((weightPoly C).coeff w) * A ^ (n - w) * (1 - Polynomial.X) ^ w -
          Polynomial.C ((weightPoly C).coeff w) * A ^ n = _
      rw [hnw]
      ring
    rw [heq]
    refine dvd_sum fun w _ => ?_
    by_cases hw0 : (weightPoly C).coeff w = 0
    · simp only [hw0, map_zero, zero_mul, dvd_zero]
    · rcases dvd_of_coeff_weightPoly_ne_zero C hdiv hw0 with ⟨r, rfl⟩
      have hr := sub_dvd_pow_sub_pow ((1 - Polynomial.X : Polynomial ℤ) ^ s) (A ^ s) r
      rw [← pow_mul, ← pow_mul] at hr
      exact dvd_mul_of_dvd_right (dvd_trans hΦM hr) _
  have hdvd_M2 : Φ ∣ Polynomial.C M * A ^ n - Polynomial.C M * B ^ k := by
    rw [← mul_sub, ← hn, pow_mul]
    exact dvd_mul_of_dvd_right (dvd_trans hΦB (sub_dvd_pow_sub_pow (A ^ 2) B k)) _
  -- Step 3: combine `M * weightPoly C = macwPoly q n (weightPoly C)` with Steps 1–2.
  have hdvd_R : Φ ∣ macwPoly q n (weightPoly C) - Polynomial.C M * B ^ k := by
    simpa only [sub_add_sub_cancel] using dvd_add hdvd_M1 hdvd_M2
  have hL' : Φ ∣ macwPoly q n (weightPoly C) - Polynomial.C M * Polynomial.C M := by
    rw [← hpoly, ← mul_sub]
    exact dvd_mul_of_dvd_right hdvd_L _
  have hdiff := dvd_sub hL' hdvd_R
  have hsimp :
      (macwPoly q n (weightPoly C) - Polynomial.C M * Polynomial.C M) -
        (macwPoly q n (weightPoly C) - Polynomial.C M * B ^ k) =
      Polynomial.C M * (B ^ k - Polynomial.C M) := by ring
  rwa [hsimp] at hdiff

private theorem four_dvd_of_X_sq_add_one_dvd {k : ℕ} {m : ℤ} (hm_ne : m ≠ 0)
    (hdvd_comb : (Polynomial.X ^ 2 + 1 : Polynomial ℤ) ∣ Polynomial.C m * (Polynomial.X ^ k - 1)) :
    4 ∣ k := by
  let Φ : Polynomial ℤ := Polynomial.X ^ 2 + 1
  have hΦ_mon : Φ.Monic := by
    change (Polynomial.X ^ 2 + Polynomial.C 1 : Polynomial ℤ).Monic
    exact Polynomial.monic_X_pow_add_C 1 (by decide)
  have hΦ_deg : Φ.natDegree = 2 := by
    change (Polynomial.X ^ 2 + Polynomial.C 1 : Polynomial ℤ).natDegree = 2
    exact Polynomial.natDegree_X_pow_add_C
  -- Reduce `X^k - 1` modulo `X^4 - 1` (which is divisible by `Φ = X^2 + 1`) to `k % 4`.
  have hdvd_X4 : ∀ r : ℕ, Φ ∣ Polynomial.X ^ (4 * r) - 1 := by
    intro r
    have h1 : Φ ∣ (Polynomial.X : Polynomial ℤ) ^ 4 - 1 := ⟨Polynomial.X ^ 2 - 1, by ring⟩
    have h2 := sub_dvd_pow_sub_pow ((Polynomial.X : Polynomial ℤ) ^ 4) 1 r
    rw [← pow_mul, one_pow] at h2
    exact dvd_trans h1 h2
  have hk_div : k = 4 * (k / 4) + k % 4 := (Nat.div_add_mod k 4).symm
  have hdvd_rem : Φ ∣ Polynomial.C m * (Polynomial.X ^ (k % 4) - 1) := by
    have hsplit : (Polynomial.X : Polynomial ℤ) ^ k - 1 =
        Polynomial.X ^ (k % 4) * (Polynomial.X ^ (4 * (k / 4)) - 1) +
          (Polynomial.X ^ (k % 4) - 1) := by
      conv_lhs => rw [hk_div, pow_add]
      ring
    rw [hsplit, mul_add, ← mul_assoc] at hdvd_comb
    exact (dvd_add_right (dvd_mul_of_dvd_right (hdvd_X4 (k / 4)) _)).mp hdvd_comb
  -- Eliminate remainders `1, 2, 3` by reducing to a nonzero degree-`≤ 1` multiple of `Φ`.
  have hmod : k % 4 = 0 := by
    have hcases : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hcases with hr | hr | hr | hr
    · exact hr
    · rw [hr] at hdvd_rem
      have h0 := eq_zero_of_monic_deg_two_dvd_deg_le_one hΦ_mon hΦ_deg (fun i hi => by
        rw [pow_one, Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X,
          Polynomial.coeff_one]
        split_ifs <;> omega) hdvd_rem
      have hm0 : -m = 0 := by simpa using congrArg (Polynomial.eval 0) h0
      exact absurd (by linarith : m = 0) hm_ne
    · rw [hr] at hdvd_rem
      have hdvd2 : Φ ∣ Polynomial.C (-2 * m) := by
        have hsp : Polynomial.C m * (Polynomial.X ^ 2 - 1) =
            Φ * Polynomial.C m + Polynomial.C (-2 * m) := by
          dsimp [Φ]
          have hc : Polynomial.C (-2 * m) = -(2 * Polynomial.C m) := by simp
          rw [hc]
          ring
        rw [hsp] at hdvd_rem
        exact (dvd_add_right (dvd_mul_right Φ _)).mp hdvd_rem
      have h0 := eq_zero_of_monic_deg_two_dvd_deg_le_one hΦ_mon hΦ_deg (fun i hi => by
        rw [Polynomial.coeff_C]
        split_ifs <;> omega) hdvd2
      have hev := congrArg (Polynomial.eval 0) h0
      simp only [Polynomial.eval_C, Polynomial.eval_zero] at hev
      exact absurd (by linarith : m = 0) hm_ne
    · rw [hr] at hdvd_rem
      have hdvd3 : Φ ∣ Polynomial.C (-m) * (Polynomial.X + 1) := by
        have hsp : Polynomial.C m * (Polynomial.X ^ 3 - 1) =
            Φ * (Polynomial.C m * Polynomial.X) + Polynomial.C (-m) * (Polynomial.X + 1) := by
          dsimp [Φ]
          rw [map_neg]
          ring
        rw [hsp] at hdvd_rem
        exact (dvd_add_right (dvd_mul_right Φ _)).mp hdvd_rem
      have h0 := eq_zero_of_monic_deg_two_dvd_deg_le_one hΦ_mon hΦ_deg (fun i hi => by
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_X,
          Polynomial.coeff_one]
        split_ifs <;> omega) hdvd3
      have hm0 : -m = 0 := by simpa using congrArg (Polynomial.eval 0) h0
      exact absurd (by linarith : m = 0) hm_ne
  omega

/-- Every binary doubly-even self-dual (Type II) code has length divisible by `8`. -/
theorem eight_dvd_of_typeII {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hC : IsTypeIICode C) : 8 ∣ n := by
  set k := Module.finrank (ZMod 2) C
  have hn : 2 * k = n := finrank_selfDual_two_mul C hC.left
  let Φ : Polynomial ℤ := Polynomial.X ^ 2 + 1
  have hcard2 : (Fintype.card (ZMod 2) : ℤ) = 2 := by decide
  have hdvd_raw := dvd_selfDual_macw_diff C hC.left hC.right Φ (2 * Polynomial.X)
    ⟨Polynomial.X ^ 2 - 1, by
      dsimp [Φ]
      ring⟩
    (by
      rw [hcard2]
      refine ⟨-8 * Polynomial.X, ?_⟩
      dsimp [Φ]
      simp
      ring)
    (by
      rw [hcard2]
      refine ⟨1, ?_⟩
      dsimp [Φ]
      simp
      ring)
  rw [ZMod.card 2] at hdvd_raw
  have hdvd_comb : Φ ∣ Polynomial.C ((2 ^ (2 * k) : ℕ) : ℤ) * (Polynomial.X ^ k - 1) := by
    have hsimp :
        Polynomial.C ((2 ^ k : ℕ) : ℤ) *
          ((2 * Polynomial.X) ^ k - Polynomial.C ((2 ^ k : ℕ) : ℤ)) =
        Polynomial.C ((2 ^ (2 * k) : ℕ) : ℤ) * (Polynomial.X ^ k - 1) := by
      have hp2 : ((2 ^ (2 * k) : ℕ) : ℤ) = ((2 ^ k : ℕ) : ℤ) * ((2 ^ k : ℕ) : ℤ) := by
        rw [← Nat.cast_mul, ← pow_add, two_mul]
      have h2X : (2 * Polynomial.X : Polynomial ℤ) ^ k =
          Polynomial.C ((2 ^ k : ℕ) : ℤ) * Polynomial.X ^ k := by
        rw [mul_pow]
        push_cast
        simp only [map_pow, map_ofNat]
      rw [hp2, map_mul, h2X]
      ring
    rwa [hsimp] at hdvd_raw
  have hk4 : 4 ∣ k := four_dvd_of_X_sq_add_one_dvd (by positivity) hdvd_comb
  omega

/-- Every ternary self-dual (Type III) code has length divisible by `4`. -/
theorem four_dvd_of_typeIII {n : ℕ} (C : Submodule (ZMod 3) (Fin n → ZMod 3))
    (hC : IsSelfDualCode C) : 4 ∣ n := by
  set k := Module.finrank (ZMod 3) C
  have hn : 2 * k = n := finrank_selfDual_two_mul C hC
  let Φ : Polynomial ℤ := Polynomial.X ^ 2 + Polynomial.X + 1
  have hc2 : Φ.coeff 2 = 1 := by
    change (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℤ).coeff 2 = 1
    rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_pow_self,
      Polynomial.coeff_X, Polynomial.coeff_one]
    norm_num
  have hΦ_deg : Φ.natDegree = 2 := by
    have hle : Φ.natDegree ≤ 2 := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
      change (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℤ).coeff i = 0
      rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_one]
      split_ifs <;> omega
    have hge : 2 ≤ Φ.natDegree := Polynomial.le_natDegree_of_ne_zero (by
      rw [hc2]
      decide)
    omega
  have hΦ_mon : Φ.Monic := by
    rw [Polynomial.Monic.def, Polynomial.leadingCoeff, hΦ_deg, hc2]
  have hcard3 : (Fintype.card (ZMod 3) : ℤ) = 3 := by decide
  have hdvd_const := dvd_selfDual_macw_diff C hC
    (fun c hc => three_dvd_weight_of_selfDual_zmod3 C hC hc) Φ (Polynomial.C (-3))
    ⟨Polynomial.X - 1, by
      dsimp [Φ]
      ring⟩
    (by
      rw [hcard3]
      refine ⟨-9 * Polynomial.X, ?_⟩
      dsimp [Φ]
      simp only [map_ofNat]
      ring)
    (by
      rw [hcard3]
      refine ⟨4, ?_⟩
      dsimp [Φ]
      simp only [map_ofNat, map_neg]
      ring)
  rw [ZMod.card 3, ← map_pow, ← map_sub, ← map_mul] at hdvd_const
  have h0 := eq_zero_of_monic_deg_two_dvd_deg_le_one hΦ_mon hΦ_deg
    (fun i hi => by
      rw [Polynomial.coeff_C]
      split_ifs <;> omega) hdvd_const
  have hev := congrArg (Polynomial.eval 0) h0
  simp only [Polynomial.eval_C, Polynomial.eval_zero] at hev
  have hk_even : k % 2 = 0 := by
    by_contra hk_odd
    have hk1 : k % 2 = 1 := by omega
    have hodd : Odd k := Nat.odd_iff.mpr hk1
    have hneg : (-3 : ℤ) ^ k = -((3 ^ k : ℕ) : ℤ) := by
      rw [hodd.neg_pow]
      push_cast
      rfl
    rw [hneg] at hev
    have hpos : (0 : ℤ) < ((3 ^ k : ℕ) : ℤ) := by positivity
    nlinarith
  omega

end Cslib.Code.MacWilliamsGleason
