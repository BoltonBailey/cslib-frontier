/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.MacWilliamsGleasonAndMDS.MacWilliams
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Monic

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

The length divisibility theorems `8 ∣ n` (Type II) and `4 ∣ n` (Type III) are proved purely
algebraically without complex roots of unity: evaluating the self-dual MacWilliams identity at a
primitive `4`-th root of unity `ζ = 2 ∈ ZMod 5` (for Type II) and a primitive `3`-rd root of unity
`ζ = 2 ∈ ZMod 7` (for Type III) via `selfDual_eval₂_root_pow_eq_one` yields `2^k = 1` in `ZMod 5`
and `(-1)^k = 1` in `ZMod 7`, forcing `4 ∣ k` and `2 ∣ k` respectively.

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
  simp [weightPoly, Polynomial.coeff_X_pow, Nat.lt_succ_of_le hw]

/-- Coefficients of `weightPoly C` vanish above degree `n`. -/
theorem coeff_weightPoly_gt (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)] (w : ℕ)
    (hw : w > n) : (weightPoly C).coeff w = 0 := by
  simp [weightPoly, Polynomial.coeff_X_pow, show ¬ w < n + 1 by omega]

/-- The homogeneous weight enumerator is the degree-`n` homogenization of `weightPoly C`. -/
theorem homWeightEnum_eq_homog (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)] :
    homWeightEnum C = homog n (weightPoly C) :=
  sum_congr rfl fun _ hw => by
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
  conv_rhs => rw [poly_eq_sum_range hp]
  simp [dehom, homog]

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
  simp [homog, Polynomial.coeff_X_pow, apply_ite MvPolynomial.C, ite_mul, Nat.lt_succ_of_le hi]

private theorem homog_sum {ι : Type*} (s : Finset ι) (N : ℕ) (f : ι → Polynomial ℤ) :
    homog N (∑ i ∈ s, f i) = ∑ i ∈ s, homog N (f i) := by
  simp only [homog, Polynomial.finsetSum_coeff, map_sum, sum_mul]
  exact sum_comm

/-- `homog` is multiplicative with respect to adding degree bounds. -/
theorem homog_mul {N₁ N₂ : ℕ} {p q : Polynomial ℤ}
    (hp : ∀ i > N₁, p.coeff i = 0) (hq : ∀ j > N₂, q.coeff j = 0) :
    homog (N₁ + N₂) (p * q) = homog N₁ p * homog N₂ q := by
  conv_lhs => rw [poly_eq_sum_range hp, poly_eq_sum_range hq, sum_mul]
  conv_rhs => rw [poly_eq_sum_range hp, poly_eq_sum_range hq, homog_sum, homog_sum, sum_mul]
  simp only [mul_sum, homog_sum]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  have hi' := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hj' := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [mul_mul_mul_comm, ← map_mul, ← pow_add, homog_C_mul, homog_C_mul, homog_C_mul,
    homog_X_pow (by omega), homog_X_pow hi', homog_X_pow hj', map_mul,
    show N₁ + N₂ - (i + j) = (N₁ - i) + (N₂ - j) by omega, pow_add, pow_add]
  ring

/-- Product of polynomials vanishing above `N₁` and `N₂` vanishes above `N₁ + N₂`. -/
theorem coeff_mul_gt {N₁ N₂ : ℕ} {p q : Polynomial ℤ}
    (hp : ∀ i > N₁, p.coeff i = 0) (hq : ∀ j > N₂, q.coeff j = 0)
    (w : ℕ) (hw : w > N₁ + N₂) : (p * q).coeff w = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt <| Polynomial.natDegree_mul_le.trans_lt <|
    (Nat.add_le_add (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hp)
      (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hq)).trans_lt hw

/-- The `m`-th power of a polynomial vanishing above `d` vanishes above `d * m`. -/
theorem coeff_pow_gt {d : ℕ} {p : Polynomial ℤ} (hp : ∀ i > d, p.coeff i = 0) :
    ∀ (m w : ℕ), w > d * m → (p ^ m).coeff w = 0 := fun m _ hw =>
  Polynomial.coeff_eq_zero_of_natDegree_lt <| Polynomial.natDegree_pow_le.trans_lt <|
    (Nat.mul_le_mul_left m (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hp)).trans_lt
      (mul_comm d m ▸ hw)

/-- `homog` commutes with taking powers when degree bounds scale linearly. -/
theorem homog_pow {d : ℕ} {p : Polynomial ℤ} (hp : ∀ i > d, p.coeff i = 0) (m : ℕ) :
    homog (d * m) (p ^ m) = homog d p ^ m := by
  induction m with
  | zero => simp [homog]
  | succ m ih => rw [Nat.mul_succ, pow_succ, homog_mul (coeff_pow_gt hp m) hp, ih, pow_succ]

private theorem coeff_one_add_C_mul_X_gt (b : ℤ) (i : ℕ) (hi : i > 1) :
    (1 + Polynomial.C b * Polynomial.X).coeff i = 0 := by
  simp [Polynomial.coeff_one, Polynomial.coeff_X, show i ≠ 0 by omega, show i ≠ 1 by omega]

private theorem homog_one_add_C_mul_X (b : ℤ) :
    homog 1 (1 + Polynomial.C b * Polynomial.X) =
      MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1 := by
  simp [homog, Finset.sum_range_succ, Polynomial.coeff_one]

/-- Coefficients of `macwPoly q N p` vanish above degree `N`. -/
private theorem coeff_macwPoly_gt (q : ℤ) (N : ℕ) (p : Polynomial ℤ) (w : ℕ) (hw : w > N) :
    (macwPoly q N p).coeff w = 0 := by
  have hsub : (1 - Polynomial.X : Polynomial ℤ) = 1 + Polynomial.C (-1) * Polynomial.X := by
    simp [sub_eq_add_neg]
  rw [macwPoly, Polynomial.finsetSum_coeff]
  refine sum_eq_zero fun j hj => ?_
  have hj' := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [mul_assoc, Polynomial.coeff_C_mul, hsub,
    coeff_mul_gt (coeff_pow_gt (coeff_one_add_C_mul_X_gt _) _)
      (coeff_pow_gt (coeff_one_add_C_mul_X_gt _) _) w (by omega),
    mul_zero]

/-- Bivariate MacWilliams substitution intertwines with degree-`N` homogenization via `macwPoly`. -/
private theorem macwSubst_homog (q : ℤ) (N : ℕ) (p : Polynomial ℤ) :
    macwSubst q (homog N p) = homog N (macwPoly q N p) := by
  have hsub : (1 - Polynomial.X : Polynomial ℤ) = 1 + Polynomial.C (-1) * Polynomial.X := by
    simp [sub_eq_add_neg]
  rw [macwPoly, homog_sum, homog, map_sum]
  refine sum_congr rfl fun w hw => ?_
  have hw' := Nat.lt_succ_iff.mp (mem_range.mp hw)
  rw [mul_assoc (Polynomial.C _), homog_C_mul, hsub,
    show homog N _ = homog (1 * (N - w) + 1 * w) _ from congrArg (homog · _) (by omega),
    homog_mul (coeff_pow_gt (coeff_one_add_C_mul_X_gt _) _)
      (coeff_pow_gt (coeff_one_add_C_mul_X_gt _) _),
    homog_pow (coeff_one_add_C_mul_X_gt _) _, homog_pow (coeff_one_add_C_mul_X_gt _) _,
    homog_one_add_C_mul_X, homog_one_add_C_mul_X]
  simp [macwSubst, sub_eq_add_neg, mul_assoc]

/-- `macwPoly` is multiplicative with respect to adding degree bounds. -/
theorem macwPoly_mul (q : ℤ) {N₁ N₂ : ℕ} {p r : Polynomial ℤ}
    (hp : ∀ i > N₁, p.coeff i = 0) (hr : ∀ j > N₂, r.coeff j = 0) :
    macwPoly q (N₁ + N₂) (p * r) = macwPoly q N₁ p * macwPoly q N₂ r := by
  rw [← dehom_homog (coeff_macwPoly_gt q (N₁ + N₂) (p * r)), ← macwSubst_homog, homog_mul hp hr,
    map_mul, macwSubst_homog, macwSubst_homog,
    ← homog_mul (coeff_macwPoly_gt q N₁ p) (coeff_macwPoly_gt q N₂ r),
    dehom_homog (coeff_mul_gt (coeff_macwPoly_gt q N₁ p) (coeff_macwPoly_gt q N₂ r))]

/-- Descends a bivariate MacWilliams eigenpolynomial equation on `homog N p` to `macwPoly`. -/
theorem macwPoly_of_bivariate (q eig : ℤ) (N : ℕ) {p : Polynomial ℤ}
    (hp : ∀ i > N, p.coeff i = 0)
    (hbiv : MvPolynomial.C eig * homog N p = macwSubst q (homog N p)) :
    Polynomial.C eig * p = macwPoly q N p := by
  rw [← dehom_homog (p := Polynomial.C eig * p) (fun i hi => by simp [hp i hi]), homog_C_mul,
    hbiv, macwSubst_homog, dehom_homog (coeff_macwPoly_gt q N p)]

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
  have hpoly := macwPoly_of_bivariate (Fintype.card F : ℤ) _ n (coeff_weightPoly_gt C) hm
  refine ⟨hpoly, ?_⟩
  have hev := congrArg (Polynomial.eval 0) hpoly
  rw [Polynomial.eval_mul, Polynomial.eval_C, ← Polynomial.coeff_zero_eq_eval_zero,
    coeff_weightPoly_le C (Nat.zero_le n), weightCount_zero, Nat.cast_one, mul_one,
    macwPoly, Polynomial.eval_finsetSum] at hev
  rw [poly_eq_sum_range (coeff_weightPoly_gt C), Polynomial.eval_finsetSum, hev]
  exact sum_congr rfl fun _ _ => by simp

/-- A self-dual code of length `n` has dimension `n / 2`, i.e., `2 * finrank F C = n`. -/
theorem finrank_selfDual_two_mul {F : Type*} [Field F] {n : ℕ}
    (C : Submodule F (Fin n → F)) (hC : IsSelfDualCode C) :
    2 * Module.finrank F C = n := by
  have h := (finrank_add_finrank_orthoDualCode_and_bidual C).1
  rw [hC] at h
  omega

private theorem dvd_weight_of_selfDual_zmod {m n : ℕ}
    (hbit : ∀ x : ZMod m, ((if x ≠ 0 then 1 else 0 : ℕ) : ZMod m) = x * x)
    (C : Submodule (ZMod m) (Fin n → ZMod m)) (hC : IsSelfDualCode C)
    {c : Fin n → ZMod m} (hc : c ∈ C) :
    m ∣ vecHammingWeight c := by
  rw [← ZMod.natCast_eq_zero_iff, vecHammingWeight, card_filter, Nat.cast_sum,
    sum_congr rfl fun i _ => hbit (c i)]
  exact (hC.symm ▸ hc) c hc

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
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hw)
    exact (mem_filter.mp hc).2.2 ▸ hdiv c (mem_filter.mp hc).2.1
  · exact absurd (coeff_weightPoly_gt C w (by omega)) hw

/-- Evaluates `selfDual_macwPoly` at a root `ζ` of unity in a commutative ring `R` where `q = |F|`
is invertible, `ζ^s = 1`, `(1 - ζ)^s = (1 + (q - 1)ζ)^s`, and `(1 + (q - 1)ζ)^2 = c * q`,
yielding `c ^ dim C = 1`. -/
private theorem selfDual_eval₂_root_pow_eq_one {F R : Type*} [Field F] [Fintype F] [DecidableEq F]
    [CommRing R] {n s : ℕ} (C : Submodule F (Fin n → F)) (hC : IsSelfDualCode C)
    (hdiv : ∀ c ∈ C, s ∣ vecHammingWeight c) (ζ c u : R)
    (hζ : ζ ^ s = 1)
    (hM : (1 - ζ) ^ s = (1 + ((Fintype.card F : R) - 1) * ζ) ^ s)
    (hB : (1 + ((Fintype.card F : R) - 1) * ζ) ^ 2 = c * (Fintype.card F : R))
    (hu : (Fintype.card F : R) * u = 1) :
    c ^ Module.finrank F C = 1 := by
  classical
  obtain ⟨hpoly, heval1⟩ := selfDual_macwPoly C hC
  set k := Module.finrank F C
  set q : R := (Fintype.card F : R)
  set a : R := 1 + (q - 1) * ζ
  have hn : 2 * k = n := finrank_selfDual_two_mul C hC
  have hsum : ∑ w ∈ range (n + 1), ((weightPoly C).coeff w : R) = q ^ k := by
    rw [← Nat.cast_pow, ← Int.cast_natCast, ← heval1]
    conv_rhs => rw [poly_eq_sum_range (coeff_weightPoly_gt C)]
    simp [Polynomial.eval_finsetSum]
  have hterm (w : ℕ) : ((weightPoly C).coeff w : R) * ζ ^ w = ((weightPoly C).coeff w : R) ∧
      ((weightPoly C).coeff w : R) * (1 - ζ) ^ w = ((weightPoly C).coeff w : R) * a ^ w := by
    by_cases hw : (weightPoly C).coeff w = 0
    · simp [hw]
    · obtain ⟨r, rfl⟩ := dvd_of_coeff_weightPoly_ne_zero C hdiv hw
      simp [pow_mul, hζ, hM]
  have hev := congrArg (Polynomial.eval₂ (Int.castRingHom R) ζ) hpoly
  conv_lhs at hev =>
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, poly_eq_sum_range (coeff_weightPoly_gt C),
      Polynomial.eval₂_finsetSum]
  conv_rhs at hev =>
    rw [macwPoly, Polynomial.eval₂_finsetSum, sum_congr rfl fun w hw => by
        have hw' := Nat.lt_succ_iff.mp (mem_range.mp hw)
        simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow,
          Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_X,
          Int.coe_castRingHom, Int.cast_sub, Int.cast_natCast, Int.cast_one]
        rw [mul_right_comm, (hterm w).2, mul_assoc, ← pow_add, Nat.add_sub_cancel' hw'],
      ← sum_mul, hsum, ← hn, pow_mul, hB, mul_pow]
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
    Int.coe_castRingHom, Nat.cast_pow, Int.cast_pow, Int.cast_natCast, (hterm _).1, hsum] at hev
  have hqu : q ^ k * u ^ k = 1 := by rw [← mul_pow, hu, one_pow]
  have hcancel (x : R) : x * (q ^ k * u ^ k) ^ 2 = x := by rw [hqu, one_pow, mul_one]
  rw [← hcancel (c ^ k), show c ^ k * (q ^ k * u ^ k) ^ 2 = q ^ k * (c ^ k * q ^ k) * (u ^ k) ^ 2
    by ring, ← hev, show q ^ k * q ^ k * (u ^ k) ^ 2 = 1 * (q ^ k * u ^ k) ^ 2 by ring, hcancel]

/-- Every binary doubly-even self-dual (Type II) code has length divisible by `8`. -/
theorem eight_dvd_of_typeII {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hC : IsTypeIICode C) : 8 ∣ n := by
  set k := Module.finrank (ZMod 2) C
  have hn : 2 * k = n := finrank_selfDual_two_mul C hC.1
  have hpow : (2 : ZMod 5) ^ k = 1 :=
    selfDual_eval₂_root_pow_eq_one C hC.1 hC.2 (2 : ZMod 5) 2 3
      (by decide) (by decide) (by decide) (by decide)
  rw [← Nat.div_add_mod k 4, pow_add, pow_mul, show (2 : ZMod 5) ^ 4 = 1 by decide,
    one_pow, one_mul] at hpow
  have hmod : k % 4 = 0 := by
    by_contra h0
    rcases (by omega : k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with h | h | h <;>
      exact absurd (h ▸ hpow) (by decide)
  omega

/-- Every ternary self-dual (Type III) code has length divisible by `4`. -/
theorem four_dvd_of_typeIII {n : ℕ} (C : Submodule (ZMod 3) (Fin n → ZMod 3))
    (hC : IsSelfDualCode C) : 4 ∣ n := by
  set k := Module.finrank (ZMod 3) C
  have hn : 2 * k = n := finrank_selfDual_two_mul C hC
  have hpow : (-1 : ZMod 7) ^ k = 1 :=
    selfDual_eval₂_root_pow_eq_one C hC (fun c hc => three_dvd_weight_of_selfDual_zmod3 C hC hc)
      (2 : ZMod 7) (-1) 5 (by decide) (by decide) (by decide) (by decide)
  rw [← Nat.div_add_mod k 2, pow_add, pow_mul, show (-1 : ZMod 7) ^ 2 = 1 by decide,
    one_pow, one_mul] at hpow
  have hmod : k % 2 = 0 := by
    by_contra h1
    exact absurd ((show k % 2 = 1 by omega) ▸ hpow) (by decide)
  omega

end Cslib.Code.MacWilliamsGleason
