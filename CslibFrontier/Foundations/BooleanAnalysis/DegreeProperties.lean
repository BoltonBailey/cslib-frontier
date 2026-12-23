/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Degree
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.Mobius
public import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
import CslibFrontier.Foundations.BooleanAnalysis.MeanWeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Multilinear `{0, 1}` representations and Fourier degree invariance

Two companion results on real multilinear representations and Fourier degree from
[O'Donnell, Section 1.7][ODonnell2014]:

* **Real multilinear representation over `{0, 1}`** (Exercise 1.9):
  - uniqueness of the monomial expansion (`BitString.monomial_expansion_unique`, part (b));
  - explicit `{0, 1}` polynomial evaluation `∑_S c_S ∏_{i ∈ S} x_i`
    (`BitString.eval_multilinearExtension_eq_sum_subsetMobius`);
  - integer coefficient bound `|c_S| ≤ 2 ^ #S ≤ 2 ^ n` for Boolean functions
    (`BitString.abs_subsetMobius_bitVal_le`, part (c));
  - the change-of-variables identity `q(x) = 1 / 2 - (1 / 2) p(1 - 2 x)` relating the `{0, 1}`
    multilinear polynomial `q` to the `±1` Fourier polynomial `p`
    (`BitString.eval_multilinearExtension_bitVal_eq_half_sub`, part (d)).
* **Degree invariance and junta-span characterization** (Exercise 1.10):
  - affine rescaling preserves total degree: `totalDegree (a + b f) = totalDegree f` whenever
    `b ≠ 0` (`BitString.totalDegree_const_add_const_mul`, part (a), over any field);
  - `totalDegree f ≤ k` if and only if `f` is a linear combination of functions each depending on
    at most `k` coordinates (`BitString.totalDegree_le_iff_mem_span_dependsOn`, part (b), over any
    commutative ring).

## Main results

* `Cslib.BitString.monomial_expansion_unique`: uniqueness of the `{0, 1}` monomial expansion.
* `Cslib.BitString.eval_multilinearExtension_eq_sum_subsetMobius`: `{0, 1}` multilinear polynomial
  in monomial coordinates.
* `Cslib.BitString.abs_subsetMobius_bitVal_le`: integer coefficient bound `|c_S| ≤ 2 ^ #S`.
* `Cslib.BitString.eval_multilinearExtension_bitVal_eq_half_sub`: `q(x) = 1/2 - 1/2 p(1 - 2x)`.
* `Cslib.BitString.totalDegree_const_add_const_mul`: `deg(a + bf) = deg(f)` for `b ≠ 0`.
* `Cslib.BitString.totalDegree_le_iff_mem_span_dependsOn`: degree `≤ k` iff linear combination of
  `k`-juntas.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset MvPolynomial
open scoped BigOperators

section MonomialRep

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

omit [DecidableEq ι] in
/-- **Uniqueness of the `{0, 1}` multilinear representation**
[O'Donnell, Exercise 1.9(b)][ODonnell2014]: if two linear combinations of cube monomials agree on
the cube, they have the same coefficients. -/
theorem monomial_expansion_unique {c d : Finset ι → R}
    (h : ∑ S : Finset ι, c S • monomial R S = ∑ S : Finset ι, d S • monomial R S) : c = d := by
  classical
  funext U
  have hval (T : Finset ι) :
      (∑ S : Finset ι, c S • monomial R S) (fun i => decide (i ∈ T)) =
      (∑ S : Finset ι, d S • monomial R S) (fun i => decide (i ∈ T)) :=
    congrFun h _
  have hmob := congrArg (fun g => subsetMobius g U) (funext hval)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, subsetMobius_sum,
    subsetMobius_const_mul, subsetMobius_monomial, mul_ite, mul_one, mul_zero,
    sum_ite_eq', mem_univ, ite_true] at hmob
  exact hmob

/-- Evaluating the multilinear extension of `g` at `x : ι → R` equals the monomial sum
`∑_S c_S ∏_{i ∈ S} x_i` where `c_S` is the subset Möbius transform of `g`. -/
theorem eval_multilinearExtension_eq_sum_subsetMobius (g : (ι → Bool) → R) (x : ι → R) :
    eval x (multilinearExtension g) =
      ∑ S : Finset ι, subsetMobius (fun T => g fun i => decide (i ∈ T)) S * ∏ i ∈ S, x i := by
  have hmon (S : Finset ι) :
      eval x (multilinearExtension (monomial R S)) = ∏ i ∈ S, x i := by
    rw [eval_multilinearExtension_eq_sum]
    simp_rw [eval_indicatorPoly_apply]
    have hpt (a : ι → Bool) :
        monomial R S a * ∏ i : ι, (if a i then x i else 1 - x i) =
          ∏ i : ι,
            if i ∈ S then (if a i then x i else 0) else (if a i then x i else 1 - x i) := by
      rw [monomial_apply]
      split_ifs with ha
      · rw [one_mul]
        refine prod_congr rfl fun i _ => ?_
        by_cases hi : i ∈ S
        · simp [hi, ha i hi]
        · simp [hi]
      · rw [zero_mul]
        push Not at ha
        obtain ⟨i₀, hi₀, ha₀⟩ := ha
        have hfalse : a i₀ = false := Bool.eq_false_iff.mpr ha₀
        symm
        exact prod_eq_zero (mem_univ i₀)
          (by simp only [hi₀, ↓reduceIte, hfalse, Bool.false_eq_true])
    simp_rw [hpt]
    rw [← Fintype.prod_sum fun i b =>
      if i ∈ S then (if b = true then x i else 0) else (if b = true then x i else 1 - x i)]
    rw [← prod_filter_mul_prod_filter_not (univ : Finset ι) (· ∈ S)]
    have h1 : ∏ i ∈ univ.filter (· ∈ S), ∑ b : Bool,
        (if i ∈ S then (if b then x i else 0) else (if b then x i else 1 - x i)) =
        ∏ i ∈ S, x i := by
      rw [filter_mem_eq_inter, univ_inter]
      exact prod_congr rfl fun i hi => by simp [hi]
    have h2 : ∏ i ∈ univ.filter (· ∉ S), ∑ b : Bool,
        (if i ∈ S then (if b then x i else 0) else (if b then x i else 1 - x i)) = 1 := by
      refine prod_eq_one fun i hi => ?_
      have hni : i ∉ S := (mem_filter.mp hi).2
      simp [hni]
    rw [h1, h2, mul_one]
  conv_lhs => rw [eq_sum_subsetMobius_smul_monomial g]
  have hlin : ∀ (s : Finset (Finset ι)) (c : Finset ι → R),
      eval x (multilinearExtension (∑ S ∈ s, c S • monomial R S)) =
        ∑ S ∈ s, c S * eval x (multilinearExtension (monomial R S)) := by
    intro s c
    simp only [eval_multilinearExtension_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      sum_mul, mul_sum, mul_assoc]
    exact sum_comm
  rw [hlin]
  exact sum_congr rfl fun S _ => by rw [hmon S]

omit [Fintype ι] in
/-- **Bounded integer coefficients of the `{0, 1}` representation**
[O'Donnell, Exercise 1.9(c)][ODonnell2014]: every monomial coefficient of a Boolean function over
`{0, 1}` is an integer of absolute value at most `2 ^ #S` (and hence in `[-2 ^ n, 2 ^ n]`). -/
theorem abs_subsetMobius_bitVal_le (f : (ι → Bool) → Bool) (S : Finset ι) :
    |subsetMobius (fun T => bitVal ℤ (f fun i => decide (i ∈ T))) S| ≤ (2 : ℤ) ^ #S := by
  rw [subsetMobius]
  calc |∑ T ∈ S.powerset, (-1 : ℤ) ^ (#S - #T) • bitVal ℤ (f fun i => decide (i ∈ T))|
      ≤ ∑ T ∈ S.powerset, |(-1 : ℤ) ^ (#S - #T) • bitVal ℤ (f fun i => decide (i ∈ T))| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _T ∈ S.powerset, (1 : ℤ) := sum_le_sum fun T _ => by
        rw [smul_eq_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        cases f fun i => decide (i ∈ T) <;> simp [bitVal]
    _ = (2 : ℤ) ^ #S := by simp

/-- **Relation between `{0, 1}` and `±1` multilinear polynomials**
[O'Donnell, Exercise 1.9(d)][ODonnell2014]: for every Boolean function `f` and every `x : ι → ℝ`,
`q(x) = 1 / 2 - (1 / 2) p(1 - 2 x)` where `q` is the `{0, 1}` multilinear polynomial and `p` is
the Fourier expansion. -/
theorem eval_multilinearExtension_bitVal_eq_half_sub (f : (ι → Bool) → Bool) (x : ι → ℝ) :
    eval x (multilinearExtension fun a => bitVal ℝ (f a)) =
      1 / 2 - 1 / 2 * ∑ S : Finset ι,
        fourierCoeff (fun a => signVal (f a)) S * ∏ i ∈ S, (1 - 2 * x i) := by
  let μ : ι → ℝ := fun i => 1 - 2 * x i
  have hx : (fun i => (1 - μ i) / 2) = x := funext fun i => by simp only [μ]; ring
  have h1 := sum_meanWeight_mul_eq_eval_multilinearExtension μ (fun a => bitVal ℝ (f a))
  rw [hx] at h1
  have h2 := sum_meanWeight_mul_eq_sum_fourierCoeff μ (fun a => signVal (f a))
  rw [← h1, ← h2]
  have hbit (a : ι → Bool) : bitVal ℝ (f a) = 1 / 2 - 1 / 2 * signVal (f a) := by
    cases f a <;> norm_num [bitVal, signVal]
  calc ∑ a, meanWeight μ a * bitVal ℝ (f a)
      = 1 / 2 * (∑ a, meanWeight μ a) - 1 / 2 * ∑ a, meanWeight μ a * signVal (f a) := by
        rw [mul_sum, mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun a _ => by rw [hbit]; ring
    _ = 1 / 2 - 1 / 2 * ∑ a, meanWeight μ a * signVal (f a) := by
        rw [sum_meanWeight, mul_one]

end MonomialRep

/-! ### Degree invariance and junta-span characterization (Exercise 1.10) -/

/-- **Affine rescaling preserves Fourier/multilinear degree**
[O'Donnell, Exercise 1.10(a)][ODonnell2014]: for any finite coordinate type `ι`, field `F`, `a : F`,
and `b ≠ 0`, `totalDegree (a + b * f) = totalDegree f`. -/
theorem totalDegree_const_add_const_mul {ι F : Type*} [Finite ι] [Field F] (f : (ι → Bool) → F)
    (a : F) {b : F} (hb : b ≠ 0) :
    totalDegree (fun x => a + b * f x) = totalDegree f := by
  set g : (ι → Bool) → F := fun x => a + b * f x
  refine le_antisymm ?_ ?_
  · exact totalDegree_le_of_mem_lowDegree (Submodule.add_mem _ (const_mem_lowDegree _ a)
      (Submodule.smul_mem _ _ (mem_lowDegree_totalDegree f)))
  · have hmem : f ∈ lowDegree F ι (totalDegree g) := by
      have hf : f = b⁻¹ • (g - fun _ => a) :=
        funext fun x => by simp only [g, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; field_simp; ring
      rw [hf]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (mem_lowDegree_totalDegree g)
        (const_mem_lowDegree _ a))
    exact totalDegree_le_of_mem_lowDegree hmem

/-- **Low-degree functions are linear combinations of `k`-juntas**
[O'Donnell, Exercise 1.10(b)][ODonnell2014]: over any commutative ring `R`, a function on a finite
cube has total degree at most `k` if and only if it lies in the `R`-linear span of functions each
depending on at most `k` coordinates. -/
theorem totalDegree_le_iff_mem_span_dependsOn {ι R : Type*} [Finite ι] [CommRing R]
    (f : (ι → Bool) → R) (k : ℕ) :
    totalDegree f ≤ k ↔
      f ∈ Submodule.span R {g : (ι → Bool) → R |
        ∃ S : Finset ι, #S ≤ k ∧ ∀ x y : ι → Bool, (∀ i ∈ S, x i = y i) → g x = g y} := by
  have := Fintype.ofFinite ι
  classical
  rw [totalDegree_le_iff_mem_lowDegree]
  constructor
  · intro hf
    refine Submodule.span_mono ?_ hf
    rintro g ⟨S, hS, rfl⟩
    refine ⟨S, hS, fun x y hxy => ?_⟩
    simp only [monomial_apply]
    congr 1
    exact propext (forall₂_congr fun i hi => by rw [hxy i hi])
  · intro hf
    refine Submodule.span_le.mpr ?_ hf
    rintro g ⟨S, hS, hg⟩
    have hexp : g = ∑ T ∈ S.powerset,
        subsetMobius (fun U => g fun v => decide (v ∈ U)) T • monomial R T := by
      funext x
      rw [eq_sum_subsetMobius_of_local hg x]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, monomial_apply]
      exact sum_congr rfl fun T _ => by congr 1; split_ifs <;> rfl
    rw [hexp]
    refine Submodule.sum_mem _ fun T hT => Submodule.smul_mem _ _ ?_
    exact monomial_mem_lowDegree ((card_le_card (mem_powerset.mp hT)).trans hS)

end Cslib.BitString
