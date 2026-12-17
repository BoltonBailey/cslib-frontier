/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.Polynomial.LagrangeInversion
public import CslibFrontier.Foundations.Data.MvPolynomial.LastVariable
public import CslibFrontier.Foundations.Data.MvPolynomial.Shift
public import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
public import CslibFrontier.Foundations.Data.MvPolynomial.TruncateTotalDegree
public import CslibFrontier.Foundations.Data.Polynomial.InterpolationCoeff
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.RingTheory.MvPolynomial.Ideal
import CslibFrontier.Tactic.NatDegree
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots

/-!
# A closed formula for the low-degree part of a root

Let `P (x, y)` be a polynomial over a field `F` of characteristic zero and `f (x)` a polynomial
with `P (x, f) = 0`.

**Simple root at the origin** (`MvPolynomial.truncateTotalDegree_root_eq`). If `f (0) = 0` and
`a = (∂P/∂y) (0, 0) ≠ 0`, then for every `D`, with `G = y - P / a`,

`f_{≤ D} = (∑ m ∈ {1, …, 2 D + 2}, (1 / m) [y ^ (m - 1)] G ^ m)_{≤ D}`,

where the subscript is the truncation to total degree at most `D`
(`MvPolynomial.truncateTotalDegree`) and `[y ^ j]` is the coefficient of `y ^ j`. This is
Lagrange inversion (`Polynomial.sub_sum_coeff_pow_mem_of_eval_eq`) for the ideal of the
variables, whose `n`-th power consists of the polynomials vanishing to order `n` at the origin
(Mathlib's `MvPolynomial.idealOfVars`). It is the formula for power-series roots of
Bhattacharjee, Kumar, Rai, Ramanathan, Saptharishi and Saraf
[BhattacharjeeEtAl2025, Corollary 3.3 and Theorem 4.1], for a polynomial root and without the
scaling `x ↦ t x`.

**Any root** (`MvPolynomial.exists_shift_eq_truncate_sum_of_root`). For `P ≠ 0` some iterated
`y`-derivative of `P` has `f` as a root with nonvanishing next derivative
(`exists_iterate_derivative_eval_ne_zero`); shifting `x` to a point `x₀` where that derivative
does not vanish at `f`, and `y` by `f (x₀)`, reduces to the first case.

The point of the formula for circuit complexity is that the root is obtained from `P` by
powers, coefficients in `y` and a truncation, with no iteration: a root of a polynomial with a
small formula of constant depth has a small formula of constant depth.

## Main results

* `MvPolynomial.truncateTotalDegree_root_eq`: the formula for a simple root at the origin.
* `MvPolynomial.exists_shift_eq_truncate_sum_of_root`: the formula for any root of a nonzero
  polynomial, after differentiating in `y` and shifting.
* `MvPolynomial.totalDegree_root_le`: a polynomial root in the last variable of a nonzero
  polynomial has total degree at most that of the polynomial.
* `MvPolynomial.sum_homogeneousComponent_eq_sum_lagrange_scale`,
  `MvPolynomial.subsetLowPart_eq_sum_lagrange_scale`,
  `MvPolynomial.lastVariableEquiv_shift`,
  `MvPolynomial.lastVariableEquiv_coeff_of_addLast`,
  `MvPolynomial.degreeOf_last_aeval_addLast_le`,
  `MvPolynomial.lastVariableEquiv_factorial_smul_coeff_of_addLast`: algebraic identities shared by
  formula and circuit root interpolation.

## References

* [S. Bhattacharjee, M. Kumar, S. Rai, V. Ramanathan, R. Saptharishi, S. Saraf, *Closure under
  factorization from a result of Furstenberg*][BhattacharjeeEtAl2025], Corollary 3.3 and
  Theorem 4.1 (unrefereed preprint)
* [Z. Dvir, A. Shpilka, A. Yehudayoff, *Hardness-randomness tradeoffs for bounded depth
  arithmetic circuits*][DvirShpilkaYehudayoff2009], for the reduction of a multiple root to a
  simple one by derivatives and a shift
-/

public section

namespace MvPolynomial

open Finset

variable {σ F : Type*} [Field F]

/-! ### Order of vanishing at the origin -/

/-- A polynomial is in the ideal of the variables exactly when it has no constant term. -/
theorem mem_idealOfVars_iff_constantCoeff {p : MvPolynomial σ F} :
    p ∈ idealOfVars σ F ↔ constantCoeff p = 0 := by
  rw [← pow_one (idealOfVars σ F), mem_pow_idealOfVars_iff', constantCoeff_eq]
  refine ⟨fun hp => hp 0 (by simp), fun hp x hx => ?_⟩
  rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hx
  exact hx ▸ hp

/-- Polynomials that agree to order `d + 1` have the same truncation to degree at most `d`. -/
theorem truncateTotalDegree_eq_of_sub_mem {d : ℕ} {p q : MvPolynomial σ F}
    (h : p - q ∈ idealOfVars σ F ^ (d + 1)) :
    truncateTotalDegree d p = truncateTotalDegree d q := by
  rw [mem_pow_idealOfVars_iff'] at h
  ext x
  rw [coeff_truncateTotalDegree, coeff_truncateTotalDegree]
  split_ifs with hx
  · simpa only [AddMonoidAlgebra.coeff_sub_apply, sub_eq_zero] using h x (Nat.lt_succ_of_le hx)
  · rfl

/-! ### A simple root at the origin -/

/-- **The low-degree part of a simple root at the origin.** Let `P` be a polynomial in `y` over
`F[x]`, in characteristic zero, and `f` a polynomial without constant term with `P (f) = 0`.
If the constant term `a` of the coefficient of `y` in `P` is not zero, then the truncation of
`f` to degree at most `D` is the truncation of
`∑ m ∈ {1, …, 2 D + 2}, (1 / m) [y ^ (m - 1)] (y - P / a) ^ m`. -/
theorem truncateTotalDegree_root_eq [CharZero F] {P : Polynomial (MvPolynomial σ F)}
    {f : MvPolynomial σ F} (hf0 : constantCoeff f = 0) (hroot : P.eval f = 0)
    (ha : constantCoeff (P.coeff 1) ≠ 0) (D : ℕ) :
    truncateTotalDegree D f = truncateTotalDegree D (∑ m ∈ range (2 * (D + 1)),
      ((m : F) + 1)⁻¹ • ((Polynomial.X -
        Polynomial.C (C (constantCoeff (P.coeff 1))⁻¹) * P) ^ (m + 1)).coeff m) := by
  set a := constantCoeff (P.coeff 1) with haa
  set G : Polynomial (MvPolynomial σ F) := Polynomial.X - Polynomial.C (C a⁻¹) * P with hG
  have hP0 : constantCoeff (P.coeff 0) = 0 := by
    simpa only [map_zero, ← Polynomial.eval₂_id, Polynomial.hom_eval₂, RingHom.comp_id, hf0,
      Polynomial.eval₂_at_zero] using congrArg constantCoeff hroot
  have h0 : G.coeff 0 ∈ idealOfVars σ F := by
    rw [mem_idealOfVars_iff_constantCoeff, hG, Polynomial.coeff_sub, Polynomial.coeff_X_zero,
      Polynomial.coeff_C_mul, map_sub, map_zero, map_mul, hP0, mul_zero, sub_zero]
  have h1 : G.coeff 1 ∈ idealOfVars σ F := by
    rw [mem_idealOfVars_iff_constantCoeff, hG, Polynomial.coeff_sub, Polynomial.coeff_X_one,
      Polynomial.coeff_C_mul, map_sub, map_one, map_mul, constantCoeff_C, ← haa,
      inv_mul_cancel₀ ha, sub_self]
  have hfix : G.eval f = f := by
    rw [hG, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_mul, hroot, mul_zero,
      sub_zero]
  exact truncateTotalDegree_eq_of_sub_mem (Polynomial.sub_sum_coeff_pow_mem_of_eval_eq
    (F := F) h0 h1 (mem_idealOfVars_iff_constantCoeff.2 hf0) hfix le_rfl)

/-! ### Any root -/

/-- In characteristic zero a root `f` of a nonzero polynomial `P` is a root of some iterated
derivative of `P` whose next derivative does not vanish at `f`. -/
theorem exists_iterate_derivative_eval_ne_zero [CharZero F] {P : Polynomial (MvPolynomial σ F)}
    (hP : P ≠ 0) {f : MvPolynomial σ F} (hroot : P.eval f = 0) :
    ∃ j : ℕ, (Polynomial.derivative^[j] P).eval f = 0 ∧
      (Polynomial.derivative^[j + 1] P).eval f ≠ 0 := by
  have hk : 0 < P.rootMultiplicity f := (Polynomial.rootMultiplicity_pos hP).2 hroot
  refine ⟨P.rootMultiplicity f - 1,
    (Polynomial.lt_rootMultiplicity_iff_isRoot_iterate_derivative hP).1
      (Nat.sub_lt hk Nat.one_pos) _ le_rfl, fun h0 =>
    lt_irrefl (P.rootMultiplicity f)
      ((Polynomial.lt_rootMultiplicity_iff_isRoot_iterate_derivative hP).2 fun m hm => ?_)⟩
  rcases Nat.lt_or_ge m (P.rootMultiplicity f) with hlt | hge
  · exact (Polynomial.lt_rootMultiplicity_iff_isRoot_iterate_derivative hP).1 hlt m le_rfl
  · exact (show m = P.rootMultiplicity f - 1 + 1 by omega) ▸ h0

/-- **The low-degree part of any root.** Let `P ≠ 0` be a polynomial in `y` over `F[x]`, in
characteristic zero, and `f` a polynomial with `P (f) = 0`. Then for some `j` and some point
`x₀`, with `Q` the `j`-th `y`-derivative of `P` shifted by `x₀` in `x` and by `f (x₀)` in `y`,
the constant term `a` of the coefficient of `y` in `Q` is not zero and, for every `D` at least
the total degree of `f`, `f (x + x₀) = f (x₀) +
(∑ m ∈ {1, …, 2 D + 2}, (1 / m) [y ^ (m - 1)] (y - Q / a) ^ m)_{≤ D}`. -/
theorem exists_shift_eq_truncate_sum_of_root [CharZero F]
    {P : Polynomial (MvPolynomial σ F)} (hP : P ≠ 0) {f : MvPolynomial σ F}
    (hroot : P.eval f = 0) :
    ∃ (j : ℕ) (x₀ : σ → F),
      constantCoeff ((Polynomial.taylor (C (eval x₀ f)) ((Polynomial.derivative^[j] P).map
        (shift x₀ : _ →ₐ[F] _).toRingHom)).coeff 1) ≠ 0 ∧
      ∀ D : ℕ, f.totalDegree ≤ D →
        shift x₀ f = C (eval x₀ f) + truncateTotalDegree D (∑ m ∈ range (2 * (D + 1)),
          ((m : F) + 1)⁻¹ • ((Polynomial.X - Polynomial.C (C (constantCoeff
            ((Polynomial.taylor (C (eval x₀ f)) ((Polynomial.derivative^[j] P).map
              (shift x₀ : _ →ₐ[F] _).toRingHom)).coeff 1))⁻¹) *
            Polynomial.taylor (C (eval x₀ f)) ((Polynomial.derivative^[j] P).map
              (shift x₀ : _ →ₐ[F] _).toRingHom)) ^ (m + 1)).coeff m) := by
  classical
  have : Infinite F := Infinite.of_injective Nat.cast Nat.cast_injective
  obtain ⟨j, hj0, hj1⟩ := exists_iterate_derivative_eval_ne_zero hP hroot
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : σ → F, eval x₀ ((Polynomial.derivative^[j + 1] P).eval f) ≠ 0 := by
    by_contra! hall
    exact hj1 (funext fun x => by rw [hall x, map_zero])
  set φ : MvPolynomial σ F →+* MvPolynomial σ F := (shift x₀ : _ →ₐ[F] _).toRingHom
  have hcc (p : MvPolynomial σ F) : constantCoeff (φ p) = eval x₀ p := by
    rw [constantCoeff_eq]
    exact coeff_zero_shift x₀ p
  have hmapeval (R : Polynomial (MvPolynomial σ F)) :
      (R.map φ).eval (shift x₀ f) = φ (R.eval f) := by
    rw [Polynomial.eval_map]
    exact Polynomial.eval₂_hom φ f
  set α := eval x₀ f
  set Q := Polynomial.taylor (C α) ((Polynomial.derivative^[j] P).map φ) with hQ
  set f₁ := shift x₀ f - C α with hf₁
  have hf₁0 : constantCoeff f₁ = 0 := by
    rw [hf₁, map_sub, constantCoeff_C, sub_eq_zero]
    exact hcc f
  have hQroot : Q.eval f₁ = 0 := by
    rw [hQ, Polynomial.taylor_eval, hf₁, sub_add_cancel, hmapeval, hj0, map_zero]
  have hcceval (R : Polynomial (MvPolynomial σ F)) (z : MvPolynomial σ F) :
      constantCoeff (R.eval z) = (R.map constantCoeff).eval (constantCoeff z) := by
    rw [Polynomial.eval_map, Polynomial.eval₂_hom]
  have hder : constantCoeff (Q.coeff 1) ≠ 0 := by
    rw [hQ, Polynomial.taylor_coeff_one, ← Polynomial.iterate_derivative_map,
      ← Function.iterate_succ_apply' Polynomial.derivative, Polynomial.iterate_derivative_map,
      hcceval, constantCoeff_C, ← show constantCoeff (shift x₀ f) = α from hcc f, ← hcceval,
      hmapeval, hcc]
    exact hx₀
  refine ⟨j, x₀, hder, fun D hD => ?_⟩
  have hdeg : f₁.totalDegree ≤ D := by total_degree [hf₁, shift]
  rw [← truncateTotalDegree_root_eq hf₁0 hQroot hder D, truncateTotalDegree_eq_self hdeg, hf₁,
    add_sub_cancel]

/-! ### Degree bound and interpolation identities for roots -/

/-- The homogeneous components of degree at most `D` sum to the truncation to total degree `D`. -/
theorem sum_homogeneousComponent_eq_truncateTotalDegree (D : ℕ) (p : MvPolynomial σ F) :
    ∑ k ∈ range (D + 1), homogeneousComponent k p = truncateTotalDegree D p := by
  ext d
  simp [coeff_homogeneousComponent, coeff_truncateTotalDegree]

/-- Scaling the variables by `c` multiplies the homogeneous component of degree `k` by `c ^ k`. -/
private theorem aeval_C_mul_X_eq_sum {n r : ℕ} {p : MvPolynomial (Fin n) F}
    (hr : p.totalDegree ≤ r) (c : F) :
    aeval (fun i : Fin n => C c * X i) p =
      ∑ k ∈ range (r + 1), C c ^ k * homogeneousComponent k p := by
  calc aeval (fun i : Fin n => C c * X i) p
      = ∑ s ∈ p.support, C c ^ s.degree * monomial s (p.coeff s) := by
        conv_lhs => rw [← p.support_sum_monomial_coeff, map_sum]
        refine sum_congr rfl fun s _ => ?_
        rw [aeval_monomial, algebraMap_eq, monomial_eq, Finsupp.prod, Finsupp.prod]
        simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, Finsupp.degree_apply]
        ring
    _ = ∑ k ∈ range (r + 1), C c ^ k * homogeneousComponent k p := by
        rw [← sum_fiberwise_of_maps_to
          (fun s hs => mem_range_succ_iff.2 ((le_totalDegree hs).trans hr))]
        refine sum_congr rfl fun k _ => ?_
        rw [homogeneousComponent_apply, mul_sum]
        exact sum_congr rfl fun s hs => by rw [(mem_filter.1 hs).2]

/-- In characteristic zero, the sum of the homogeneous components of degree at most `d` of a
polynomial `p` of total degree at most `r` is a Lagrange linear combination of `p` with its
variables scaled by `0, 1, …, r`. -/
theorem sum_homogeneousComponent_eq_sum_lagrange_scale [CharZero F] {n r : ℕ}
    {p : MvPolynomial (Fin n) F} (hr : p.totalDegree ≤ r) (d : ℕ) :
    ∑ k ∈ range (d + 1), homogeneousComponent k p =
      ∑ j ∈ range (r + 1),
        (∑ i ∈ range (d + 1),
          (Lagrange.basis (range (r + 1)) (fun j : ℕ => (j : F)) j).coeff i) •
          aeval (fun i : Fin n => C (j : F) * X i) p := by
  let Q : Polynomial (MvPolynomial (Fin n) F) :=
    ∑ k ∈ range (r + 1), Polynomial.C (homogeneousComponent k p) * Polynomial.X ^ k
  have hQdeg : Q.natDegree < #(range (r + 1)) := by nat_degree
  have hQcoeff (k : ℕ) : Q.coeff k = homogeneousComponent k p := by
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, sum_ite_eq, mem_range]
    split_ifs with h
    exacts [rfl, (homogeneousComponent_eq_zero _ _ (by omega)).symm]
  have hQeval (c : F) : Q.eval (C c) = aeval (fun i : Fin n => C c * X i) p := by
    rw [aeval_C_mul_X_eq_sum hr, Polynomial.eval_finsetSum]
    exact sum_congr rfl fun k _ => by
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
  simp only [← hQcoeff, Lagrange.coeff_eq_sum_coeff_basis_smul_eval (v := fun j : ℕ => (j : F))
    Nat.cast_injective.injOn hQdeg, algebraMap_eq, hQeval, smul_eq_C_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [map_sum, sum_mul]

/-- Shifting `x` by `x₀` and the last variable `y` by `α` shifts the univariate polynomial by
`α` after shifting its coefficients by `x₀`. -/
theorem lastVariableEquiv_shift {n : ℕ} (x₀ : Fin n → F) (α : F)
    (p : MvPolynomial (Fin (n + 1)) F) :
    lastVariableEquiv F n (shift (Fin.lastCases α x₀) p) =
      Polynomial.taylor (C α) ((lastVariableEquiv F n p).map (shift x₀ : _ →ₐ[F] _).toRingHom) := by
  have h : (lastVariableEquiv F n).toRingHom.comp
      (shift (Fin.lastCases α x₀) : _ →ₐ[F] MvPolynomial (Fin (n + 1)) F).toRingHom =
      (Polynomial.taylorAlgHom (C α)).toRingHom.comp ((Polynomial.mapRingHom
        (shift x₀ : _ →ₐ[F] MvPolynomial (Fin n) F).toRingHom).comp
        (lastVariableEquiv F n).toRingHom) :=
    ringHom_ext (fun a => by simp) fun i => by
      refine Fin.lastCases ?_ (fun k => ?_) i <;>
        simp [lastVariableEquiv_X_last, lastVariableEquiv_X_castSucc, shift_X]
  exact RingHom.congr_fun h p

/-- Substituting `y + t` for the last variable `y` (with `t` a fresh last variable) and extracting
the coefficient of `t ^ j` computes the `j`-th Hasse derivative in `y`. -/
theorem lastVariableEquiv_coeff_of_addLast {n : ℕ}
    {sub : Fin (n + 1) → MvPolynomial (Fin (n + 2)) F}
    (hlast : sub (Fin.last n) = X (Fin.last n).castSucc + X (Fin.last (n + 1)))
    (hcast : ∀ k : Fin n, sub k.castSucc = X k.castSucc.castSucc)
    (j : ℕ) (p : MvPolynomial (Fin (n + 1)) F) :
    lastVariableEquiv F n ((lastVariableEquiv F (n + 1) (aeval sub p)).coeff j) =
      Polynomial.hasseDeriv j (lastVariableEquiv F n p) := by
  have hhom : (Polynomial.mapRingHom (lastVariableEquiv F n).toRingHom).comp
      ((lastVariableEquiv F (n + 1)).toRingHom.comp
        (aeval sub : MvPolynomial (Fin (n + 1)) F →ₐ[F] MvPolynomial (Fin (n + 2)) F).toRingHom) =
      (Polynomial.taylorAlgHom (Polynomial.X :
        Polynomial (MvPolynomial (Fin n) F))).toRingHom.comp
        ((Polynomial.mapRingHom Polynomial.C).comp (lastVariableEquiv F n).toRingHom) :=
    ringHom_ext (fun a => by simp) fun u => by
      refine Fin.lastCases ?_ (fun k => ?_) u
      · simp [hlast, lastVariableEquiv_X_last, lastVariableEquiv_X_castSucc, add_comm]
      · simp [hcast k, lastVariableEquiv_X_castSucc]
  have hj := congrArg (fun q => q.coeff j) (RingHom.congr_fun hhom p)
  simpa only [AlgHom.toRingHom_eq_coe, RingEquiv.toRingHom_eq_coe, AlgEquiv.coe_toRingEquiv,
    RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe, Polynomial.coe_mapRingHom,
    Polynomial.coeff_map, Polynomial.taylorAlgHom_apply, Polynomial.taylor_coeff,
    Polynomial.hasseDeriv_map, Polynomial.eval_map, Polynomial.eval₂_C_X] using hj

/-- Substituting `y + t` for `y` does not increase the degree in the fresh last variable `t` beyond
the original degree in `y`. -/
theorem degreeOf_last_aeval_addLast_le {n : ℕ}
    {sub : Fin (n + 1) → MvPolynomial (Fin (n + 2)) F}
    (hlast : sub (Fin.last n) = X (Fin.last n).castSucc + X (Fin.last (n + 1)))
    (hcast : ∀ k : Fin n, sub k.castSucc = X k.castSucc.castSucc)
    (p : MvPolynomial (Fin (n + 1)) F) :
    (aeval sub p).degreeOf (Fin.last (n + 1)) ≤ p.degreeOf (Fin.last n) := by
  rw [← natDegree_lastVariableEquiv]
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun j hj =>
    (lastVariableEquiv F n).injective ?_
  rw [lastVariableEquiv_coeff_of_addLast hlast hcast j p, map_zero]
  exact Polynomial.hasseDeriv_eq_zero_of_lt_natDegree _ _ (by rwa [natDegree_lastVariableEquiv])

/-- Substituting `y + t` for the last variable `y` (with `t` a fresh last variable) and extracting
`j!` times the coefficient of `t ^ j` computes the `j`-th derivative in `y`. -/
theorem lastVariableEquiv_factorial_smul_coeff_of_addLast {n : ℕ}
    {sub : Fin (n + 1) → MvPolynomial (Fin (n + 2)) F}
    (hlast : sub (Fin.last n) = X (Fin.last n).castSucc + X (Fin.last (n + 1)))
    (hcast : ∀ k : Fin n, sub k.castSucc = X k.castSucc.castSucc)
    (j : ℕ) (p : MvPolynomial (Fin (n + 1)) F) :
    lastVariableEquiv F n ((j.factorial : F) •
      (lastVariableEquiv F (n + 1) (aeval sub p)).coeff j) =
      Polynomial.derivative^[j] (lastVariableEquiv F n p) := by
  rw [smul_eq_C_mul, map_mul, lastVariableEquiv_C,
    lastVariableEquiv_coeff_of_addLast hlast hcast j p, ← Polynomial.factorial_smul_hasseDeriv,
    LinearMap.smul_apply, nsmul_eq_mul, map_natCast, map_natCast]

/-- Arbitrary-node Lagrange interpolation of the `S`-degree-`≤ d` truncation `subsetLowPart S d p`
from scaling the variables in `S` by `r + 1` distinct nodes `nodes : Fin (r + 1) ↪ F`. -/
theorem subsetLowPart_eq_sum_lagrange_scale {n r : ℕ} (nodes : Fin (r + 1) ↪ F)
    (S : Finset (Fin n)) {p : MvPolynomial (Fin n) F}
    (hr : ∀ s ∈ p.support, subsetDegree S s ≤ r) (d : ℕ) :
    subsetLowPart S d p =
      ∑ j : Fin (r + 1),
        C (∑ i ∈ range (d + 1), (Lagrange.basis univ nodes j).coeff i) *
          aeval (fun k => C (if k ∈ S then nodes j else 1) * X k) p := by
  have hcoeff (c : F) (s : Fin n →₀ ℕ) :
      (aeval (fun k => C (if k ∈ S then c else 1) * X k) p).coeff s =
        c ^ subsetDegree S s * p.coeff s := by
    have hmon (t : Fin n →₀ ℕ) :
        aeval (fun k => C (if k ∈ S then c else 1) * X k) (monomial t (p.coeff t)) =
          monomial t (c ^ subsetDegree S t * p.coeff t) := by
      rw [aeval_monomial, algebraMap_eq, monomial_eq, Finsupp.prod, Finsupp.prod]
      simp only [mul_pow, prod_mul_distrib]
      have hcprod :
          (∏ x ∈ t.support, (C (if x ∈ S then c else 1) : MvPolynomial (Fin n) F) ^ t x) =
            C (c ^ subsetDegree S t) := by
        rw [prod_subset (subset_univ _) fun x _ hx => by
            rw [Finsupp.notMem_support_iff.1 hx, pow_zero],
          ← prod_subset (subset_univ S) (fun x _ hx => by simp [hx]),
          subsetDegree, map_pow, ← prod_pow_eq_pow_sum]
        exact prod_congr rfl fun x hx => by simp [hx]
      rw [hcprod, map_mul]
      ring
    conv_lhs => rw [← p.support_sum_monomial_coeff, map_sum]
    rw [coeff_sum]
    simp_rw [hmon, coeff_monomial]
    by_cases hs : s ∈ p.support
    · rw [sum_eq_single s (fun _ _ h => ite_eq_right h.symm) (fun h => absurd hs h),
        ite_eq_left rfl]
    · rw [notMem_support_iff.1 hs, mul_zero, sum_eq_zero]
      intro t ht
      refine ite_eq_right ?_
      rintro rfl
      exact hs ht
  ext s
  rw [coeff_subsetLowPart, coeff_sum]
  simp only [coeff_C_mul, hcoeff]
  by_cases hs : s ∈ p.support
  · have hdeg : ((Polynomial.X : Polynomial F) ^ subsetDegree S s).natDegree <
        #(univ : Finset (Fin (r + 1))) := by
      rw [Polynomial.natDegree_X_pow, card_univ, Fintype.card_fin]
      exact Nat.lt_succ_of_le (hr s hs)
    have hlag (i : ℕ) :
        ∑ j : Fin (r + 1), (Lagrange.basis univ nodes j).coeff i * nodes j ^ subsetDegree S s =
          if i = subsetDegree S s then 1 else 0 := by
      have h := Lagrange.coeff_eq_sum_coeff_basis_smul_eval nodes.injective.injOn hdeg i
      simpa [Polynomial.coeff_X_pow, Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul,
        eq_comm] using h.symm
    have hsum :
        ∑ j : Fin (r + 1),
          (∑ i ∈ range (d + 1), (Lagrange.basis univ nodes j).coeff i) *
            (nodes j ^ subsetDegree S s * p.coeff s) =
        (∑ i ∈ range (d + 1),
          ∑ j : Fin (r + 1),
            (Lagrange.basis univ nodes j).coeff i * nodes j ^ subsetDegree S s) * p.coeff s := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    rw [hsum]
    simp_rw [hlag]
    simp only [sum_ite_eq', mem_range, Nat.lt_succ_iff, ite_mul, one_mul, zero_mul]
  · simp [notMem_support_iff.1 hs]

/-- Multivariate specialization of `exists_shift_eq_truncate_sum_of_root` via
`lastVariableEquiv`. -/
theorem exists_shift_eq_truncate_sum_of_aeval_lastCases [CharZero F] {n : ℕ}
    {Q : MvPolynomial (Fin (n + 1)) F} (hQ : Q ≠ 0) {f : MvPolynomial (Fin n) F}
    (hroot : aeval (Fin.lastCases f X) Q = 0) :
    ∃ (j : ℕ) (x₀ : Fin n → F),
      constantCoeff ((Polynomial.taylor (C (eval x₀ f))
        ((Polynomial.derivative^[j] (lastVariableEquiv F n Q)).map
          (shift x₀ : _ →ₐ[F] _).toRingHom)).coeff 1) ≠ 0 ∧
      ∀ D : ℕ, f.totalDegree ≤ D →
        shift x₀ f = C (eval x₀ f) + truncateTotalDegree D (∑ m ∈ range (2 * (D + 1)),
          ((m : F) + 1)⁻¹ • ((Polynomial.X - Polynomial.C (C (constantCoeff
            ((Polynomial.taylor (C (eval x₀ f))
              ((Polynomial.derivative^[j] (lastVariableEquiv F n Q)).map
                (shift x₀ : _ →ₐ[F] _).toRingHom)).coeff 1))⁻¹) *
            Polynomial.taylor (C (eval x₀ f))
              ((Polynomial.derivative^[j] (lastVariableEquiv F n Q)).map
                (shift x₀ : _ →ₐ[F] _).toRingHom)) ^ (m + 1)).coeff m) :=
  exists_shift_eq_truncate_sum_of_root
    (fun h => hQ ((lastVariableEquiv F n).injective (h.trans (map_zero _).symm)))
    (by rwa [eval_lastVariableEquiv])

/-- Over an integral domain `R`, a polynomial `g` that is a root of a nonzero polynomial `Q` in its
last variable (`Q (x, g) = 0`) has total degree at most `Q.totalDegree`, since the monic linear
factor `y - g (x)` divides `Q` in `R[x][y]`. -/
theorem totalDegree_root_le {R : Type*} [CommRing R] [IsDomain R] {k : ℕ}
    {Q : MvPolynomial (Fin (k + 1)) R} (hQ : Q ≠ 0)
    {g : MvPolynomial (Fin k) R} (hroot : aeval (Fin.lastCases g X) Q = 0) :
    g.totalDegree ≤ Q.totalDegree := by
  have heval : (lastVariableEquiv R k Q).eval g = 0 := by rwa [eval_lastVariableEquiv]
  obtain ⟨H, hH⟩ := Polynomial.dvd_iff_isRoot.mpr heval
  set A : MvPolynomial (Fin (k + 1)) R := X (Fin.last k) - rename Fin.castSucc g
  have hLA : lastVariableEquiv R k A = Polynomial.X - Polynomial.C g := by
    have hren : (lastVariableEquiv R k).toRingHom.comp
        (rename Fin.castSucc : MvPolynomial (Fin k) R →ₐ[R] _).toRingHom = Polynomial.C :=
      ringHom_ext (fun a => by simp) fun i => by simp [lastVariableEquiv_X_castSucc]
    rw [map_sub, lastVariableEquiv_X_last]
    exact congrArg (Polynomial.X - ·) (RingHom.congr_fun hren g)
  have hQeq : Q = A * (lastVariableEquiv R k).symm H := by
    apply (lastVariableEquiv R k).injective
    rw [map_mul, hLA, (lastVariableEquiv R k).apply_symm_apply, hH]
  have hQ0' : A * (lastVariableEquiv R k).symm H ≠ 0 := hQeq ▸ hQ
  have hdegQ : A.totalDegree ≤ Q.totalDegree := by
    rw [hQeq, totalDegree_mul_of_isDomain (left_ne_zero_of_mul hQ0') (right_ne_zero_of_mul hQ0')]
    exact Nat.le_add_right _ _
  have hspec : aeval (Fin.lastCases (0 : MvPolynomial (Fin k) R) X) A = -g := by
    simp only [A, map_sub, aeval_X, Fin.lastCases_last, aeval_rename, zero_sub]
    have hfun : ((fun i => Fin.lastCases (0 : MvPolynomial (Fin k) R) X i) ∘ Fin.castSucc) = X :=
      _root_.funext fun (i : Fin k) => by simp
    rw [hfun, aeval_X_left_apply]
  have hdegG : g.totalDegree ≤ A.totalDegree := by
    rw [← totalDegree_neg, ← hspec]
    refine Cslib.ForMathlib.MvPolynomial.totalDegree_aeval_le (fun u => ?_) A
    refine Fin.lastCases ?_ (fun i => ?_) u
    · simp
    · simpa only [Fin.lastCases_castSucc] using (totalDegree_X i).le
  exact hdegG.trans hdegQ

end MvPolynomial
