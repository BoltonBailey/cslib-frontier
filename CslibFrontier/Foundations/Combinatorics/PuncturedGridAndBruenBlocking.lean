/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Kakeya.MultiplicityMethod
public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Pi
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.MvPolynomial.InterpolateLast
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantitative Combinatorial Nullstellensatz, Punctured Grids, and Bruen Blocking Sets

This module develops characteristic-free quantitative and multiplicity refinements of the
Combinatorial Nullstellensatz atop `Cslib.Combinatorics.Kakeya`'s multivariate Hasse derivatives
and vanishing multiplicities (`mvHasseDeriv`, `VanishesToOrder`):

1. **Product vanishing order and denominator-cleared Schauz–Lasoń grid formula:**
   `vanishesToOrder_prod_ge` bounds the Hasse vanishing order of a finite product by the number of
   vanishing factors over any commutative semiring. Using the exact field-level support-maximal
   Lagrange grid formula (Schauz 2008, Theorem 3.2; Lasoń 2010, Theorem 3),
   `coeff_mul_prod_diff_eq_sum_grid` clears denominators over any integral domain.
2. **Asymmetric punctured-grid multiplicity Nullstellensatz:**
   `ballSerra_punctured_grid_totalDegree` proves the total-degree lower bound of Ball–Serra (2009,
   Theorem 4.1) for a polynomial vanishing to order `t` outside an arbitrary nonempty subgrid
   `∏_i D_i ⊆ ∏_i S_i` and to exact order `s < t` at some `u ∈ ∏_i D_i` over any integral domain.
3. **Greedy grid minimum product and multiplicity nonzero-locus bounds:**
   `gridMinProd` computes the exact minimum product over axis-constrained budgets
   (`gridMinProd_le_prod_and_attained`, `gridMinProd_const`), and
   `gridMinProd_le_card_not_vanishesToOrder` proves a Hasse-multiplicity extension of the
   Alon–Füredi (1993) / Bishnoi–Clark–Potukuchi–Schmitt (2018, Section 2 & Theorem 1.2) grid
   nonzero-locus bound.
4. **Hyperplane covers, Boolean cube, punctured hyperplane covers, and Bruen blocking sets:**
   `alonFuredi_multiplicity_hyperplane_cover` and `two_pow_le_card_booleanCube_uncovered` derive
   multiplicity hyperplane-cover bounds (handling trivial `0 = 0` hyperplanes cleanly).
   `bruen_punctured_hyperplane_cover` proves the `(n + t - 1) * (q - 1) ≤ m` punctured-origin
   affine hyperplane `t`-cover bound and `exists_tight_punctured_hyperplane_cover_one_and_two`
   certifies tightness at `t = 1, 2` for `1 ≤ n` with genuine affine hyperplanes (distinct as
   point sets for `2 ≤ n` at `t = 2`). By affine
   translation and duality, `bruen_brouwerSchrijver_blocking_set` proves the Brouwer–Schrijver
   (1978) / Bruen (1992) point-set `t`-fold `AG(n, q)` blocking-set bound
   `(n + t - 1) * (q - 1) + 1 ≤ #B`, and `exists_tight_brouwerSchrijver_blocking_set` exhibits
   a tight `t = 1` blocking set of size `n * (q - 1) + 1`.

## Main definitions

* `Cslib.CombinatorialNullstellensatz.gridMinProd`: exact minimum product for a positive box size
  vector and degree budget (and `0` if some axis size is `0`).

## Main results

* `Cslib.CombinatorialNullstellensatz.vanishesToOrder_prod_ge`: Hasse vanishing order of a finite
  product.
* `Cslib.CombinatorialNullstellensatz.coeff_mul_prod_diff_eq_sum_grid`: denominator-cleared
  Schauz–Lasoń grid coefficient formula under support-maximality (Schauz 2008, Theorem 3.2;
  Lasoń 2010, Theorem 3).
* `Cslib.CombinatorialNullstellensatz.ballSerra_punctured_grid_totalDegree`: Ball–Serra (2009,
  Theorem 4.1) subgrid-punctured Hasse multiplicity degree lower bound.
* `Cslib.CombinatorialNullstellensatz.gridMinProd_le_prod_and_attained`,
  `Cslib.CombinatorialNullstellensatz.gridMinProd_const`: optimality, attainment, and uniform
  closed form of `gridMinProd`.
* `Cslib.CombinatorialNullstellensatz.gridMinProd_le_card_not_vanishesToOrder`: Hasse-multiplicity
  extension of the Alon–Füredi / BCPS (2018, §2 & Thm. 1.2) grid nonzero-locus lower bound.
* `Cslib.CombinatorialNullstellensatz.alonFuredi_multiplicity_hyperplane_cover`,
  `Cslib.CombinatorialNullstellensatz.two_pow_le_card_booleanCube_uncovered`: multiplicity
  hyperplane-cover lower bounds on finite grids and the Boolean cube.
* `Cslib.CombinatorialNullstellensatz.bruen_punctured_hyperplane_cover`,
  `Cslib.CombinatorialNullstellensatz.exists_tight_punctured_hyperplane_cover_one_and_two`:
  punctured-origin affine hyperplane `t`-cover bound and tight distinct-hyperplane witnesses
  at `t = 1, 2`.
* `Cslib.CombinatorialNullstellensatz.bruen_brouwerSchrijver_blocking_set`,
  `Cslib.CombinatorialNullstellensatz.exists_tight_brouwerSchrijver_blocking_set`: Brouwer–Schrijver
  (1978) / Bruen (1992) point-set `t`-fold `AG(n, q)` blocking-set bound and tight `t = 1` witness.

## References

* A. E. Brouwer and A. Schrijver, *The blocking number of an affine space*, J. Combin. Theory Ser.
  A 24(2), 1978, pp. 251–253.
* A. A. Bruen, *Polynomial multiplicities over finite fields and intersection sets*, J. Combin.
  Theory Ser. A 60(1), 1992, pp. 19–33.
* N. Alon and Z. Füredi, *Covering the cube by affine hyperplanes*, European J. Combin. 14(2),
  1993, pp. 79–83.
* U. Schauz, *Algebraically solvable problems: describing polynomials as equivalent to explicit
  solutions*, Electron. J. Combin. 15(1), 2008, R10, Theorem 3.2.
* S. Ball and O. Serra, *Punctured combinatorial Nullstellensätze*, Combinatorica 29(5), 2009,
  pp. 511–522, Theorem 4.1.
* M. Lasoń, *A generalization of Combinatorial Nullstellensatz*, Electron. J. Combin. 17(1),
  2010, N32, Theorem 3.
* A. Bishnoi, P. L. Clark, A. Potukuchi, and J. R. Schmitt, *On zeros of a polynomial in a finite
  grid*, Combin. Probab. Comput. 27(3), 2018, pp. 310–333, Section 2 and Theorem 1.2.
-/

public section

namespace Cslib.CombinatorialNullstellensatz

open Cslib.Combinatorics.Kakeya Finset MvPolynomial
open scoped BigOperators

/-! ### 1. Product Hasse vanishing order -/

private theorem vanishesToOrder_mul {σ R : Type*} [CommSemiring R]
    {P Q : MvPolynomial σ R} {a : σ → R} {m₁ m₂ : ℕ}
    (hP : VanishesToOrder P a m₁) (hQ : VanishesToOrder Q a m₂) :
    VanishesToOrder (P * Q) a (m₁ + m₂) := by
  classical
  intro α hα
  rw [mvHasseDeriv_mul, map_sum]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.mem_antidiagonal] at hx
  rw [map_mul]
  have hsum : x.fst.sum (fun _ k => k) + x.snd.sum (fun _ k => k) = α.sum (fun _ k => k) := by
    rw [← Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hx]
  by_cases h1 : x.fst.sum (fun _ k => k) < m₁
  · rw [hP x.fst h1, zero_mul]
  · rw [hQ x.snd (by omega), mul_zero]

private theorem vanishesToOrder_one_of_eval_eq_zero {σ R : Type*} [CommSemiring R]
    {P : MvPolynomial σ R} {a : σ → R} (h : MvPolynomial.eval a P = 0) :
    VanishesToOrder P a 1 := by
  intro α hα
  have hα0 : α = 0 := by
    ext i
    simp only [zero_apply]
    have hi : α i ≤ α.sum (fun _ k => k) := by
      by_cases hmem : i ∈ α.support
      · exact Finset.single_le_sum (f := fun j => α j) (fun _ _ => Nat.zero_le _) hmem
      · rw [Finsupp.notMem_support_iff.mp hmem]; exact Nat.zero_le _
    omega
  rw [hα0, mvHasseDeriv_zero_order]
  exact h

/-- Hasse vanishing order of a finite product `∏ j ∈ s, f j` at `a` is at least
`#{j ∈ s | f_j(a) = 0}`. -/
theorem vanishesToOrder_prod_ge {σ ι R : Type*} [CommSemiring R] [DecidableEq R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) (a : σ → R) :
    VanishesToOrder (∏ j ∈ s, f j) a
      (s.filter (fun j => MvPolynomial.eval a (f j) = 0)).card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.filter_empty, Finset.card_empty]
    exact vanishesToOrder_zero 1 a
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.filter_insert]
    by_cases hfj : MvPolynomial.eval a (f j) = 0
    · rw [ite_eq_left hfj, Finset.card_insert_of_notMem (fun h => hj (Finset.mem_filter.mp h).left),
        add_comm]
      exact vanishesToOrder_mul (vanishesToOrder_one_of_eval_eq_zero hfj) ih
    · rw [ite_eq_right hfj]
      simpa only [zero_add] using vanishesToOrder_mul (vanishesToOrder_zero (f j) a) ih

/-! ### 2. Denominator-cleared Schauz–Lasoń grid coefficient formula -/

private theorem prod_pairs_ne_eq_mul {R : Type*} [CommRing R] [DecidableEq R]
    (T : Finset R) {x : R} (hx : x ∈ T) :
    ∏ p ∈ (T ×ˢ T).filter (fun p => p.fst ≠ p.snd), (p.fst - p.snd) =
      (∏ b ∈ T.erase x, (x - b)) *
        ∏ p ∈ (T ×ˢ T).filter (fun p => p.fst ≠ p.snd ∧ p.fst ≠ x), (p.fst - p.snd) := by
  let A := (T ×ˢ T).filter (fun p => p.fst ≠ p.snd)
  let A₁ := A.filter (fun p => p.fst = x)
  let A₂ := A.filter (fun p => p.fst ≠ x)
  have hsplit : ∏ p ∈ A, (p.fst - p.snd) =
      (∏ p ∈ A₁, (p.fst - p.snd)) * (∏ p ∈ A₂, (p.fst - p.snd)) :=
    (Finset.prod_filter_mul_prod_filter_not A (fun p => p.fst = x) (fun p => p.fst - p.snd)).symm
  have hA₂ : A₂ = (T ×ˢ T).filter (fun p => p.fst ≠ p.snd ∧ p.fst ≠ x) := by
    ext p
    simp only [A, A₂, Finset.mem_filter]
    tauto
  have hA₁ : ∏ p ∈ A₁, (p.fst - p.snd) = ∏ b ∈ T.erase x, (x - b) := by
    refine Finset.prod_bij (fun p _ => p.snd) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [A₁, A, Finset.mem_filter, Finset.mem_product] at hp
      exact Finset.mem_erase.mpr ⟨Ne.symm (hp.right ▸ hp.left.right), hp.left.left.right⟩
    · intro p₁ hp₁ p₂ hp₂ hEq
      simp only [A₁, Finset.mem_filter] at hp₁ hp₂
      exact Prod.ext (hp₁.right.trans hp₂.right.symm) hEq
    · intro b hb
      rw [Finset.mem_erase] at hb
      refine ⟨(x, b), ?_, rfl⟩
      simp only [A₁, A, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨⟨hx, hb.right⟩, Ne.symm hb.left⟩, trivial⟩
    · intro p hp
      simp only [A₁, Finset.mem_filter] at hp
      rw [hp.right]
  rw [hsplit, hA₁, hA₂]

/-- Field-level support-maximal Schauz–Lasoń grid coefficient formula via univariate Lagrange
interpolation on each coordinate (Schauz 2008, Theorem 3.2; Lasoń 2010, Theorem 3). -/
private theorem schauz_lason_grid_coeff {K : Type*} [Field K] [DecidableEq K]
    {n : ℕ} (f : MvPolynomial (Fin n) K) (t : Fin n →₀ ℕ) (S : Fin n → Finset K)
    (hmax : ∀ m ∈ f.support, (∀ i : Fin n, t i ≤ m i) → m = t)
    (hcard : ∀ i : Fin n, (S i).card = t i + 1) :
    f.coeff t =
      ∑ a ∈ Fintype.piFinset S,
        MvPolynomial.eval a f / ∏ i : Fin n, ∏ b ∈ (S i).erase (a i), (a i - b) := by
  have h1d : ∀ (i : Fin n) (d : ℕ), d ≤ t i →
      (∑ x ∈ S i, x ^ d / ∏ b ∈ (S i).erase x, (x - b)) = if d = t i then 1 else 0 := by
    intro i d hd
    have hdeg : (Polynomial.X ^ d : Polynomial K).degree < (S i).card := by
      rw [Polynomial.degree_X_pow, hcard i]
      exact_mod_cast Nat.lt_succ_of_le hd
    have h := Lagrange.coeff_eq_sum (s := S i) (v := id) Function.injective_id.injOn hdeg
    rw [hcard i, Nat.add_sub_cancel, Polynomial.coeff_X_pow] at h
    simpa only [id_eq, Polynomial.eval_pow, Polynomial.eval_X, eq_comm] using h.symm
  have hmon : ∀ m : Fin n →₀ ℕ,
      (∑ a ∈ Fintype.piFinset S,
        (∏ i : Fin n, a i ^ m i) / ∏ i : Fin n, ∏ b ∈ (S i).erase (a i), (a i - b)) =
      ∏ i : Fin n, ∑ x ∈ S i, x ^ m i / ∏ b ∈ (S i).erase x, (x - b) := by
    intro m
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.prod_div_distrib]
  have hrhs :
      (∑ a ∈ Fintype.piFinset S,
        MvPolynomial.eval a f / ∏ i : Fin n, ∏ b ∈ (S i).erase (a i), (a i - b)) =
      ∑ m ∈ f.support, f.coeff m *
        ∏ i : Fin n, ∑ x ∈ S i, x ^ m i / ∏ b ∈ (S i).erase x, (x - b) := by
    simp_rw [← hmon]
    sum_ring [MvPolynomial.eval_eq']
  rw [hrhs]
  by_cases ht : t ∈ f.support
  · rw [Finset.sum_eq_single t]
    · have hprod1 : (∏ i : Fin n, ∑ x ∈ S i, x ^ t i / ∏ b ∈ (S i).erase x, (x - b)) = 1 := by
        refine Finset.prod_eq_one fun i _ => ?_
        rw [h1d i (t i) le_rfl, ite_eq_left rfl]
      rw [hprod1, mul_one]
    · intro m hm hmt
      have hnot : ¬ ∀ i : Fin n, t i ≤ m i := fun hle => hmt (hmax m hm hle)
      push Not at hnot
      obtain ⟨i, hi⟩ := hnot
      have hzero : (∏ j : Fin n, ∑ x ∈ S j, x ^ m j / ∏ b ∈ (S j).erase x, (x - b)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        rw [h1d i (m i) (Nat.le_of_lt hi), ite_eq_right (Nat.ne_of_lt hi)]
      rw [hzero, mul_zero]
    · intro hnot; exact absurd ht hnot
  · rw [MvPolynomial.notMem_support_iff.mp ht]
    symm
    refine Finset.sum_eq_zero fun m hm => ?_
    have hmt : m ≠ t := fun h => ht (h ▸ hm)
    have hnot : ¬ ∀ i : Fin n, t i ≤ m i := fun hle => hmt (hmax m hm hle)
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    have hzero : (∏ j : Fin n, ∑ x ∈ S j, x ^ m j / ∏ b ∈ (S j).erase x, (x - b)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [h1d i (m i) (Nat.le_of_lt hi), ite_eq_right (Nat.ne_of_lt hi)]
    rw [hzero, mul_zero]

/-- Denominator-cleared quantitative Combinatorial Nullstellensatz over any integral domain `R`
under support-maximality of `t` (Schauz 2008, Theorem 3.2; Lasoń 2010, Theorem 3). -/
theorem coeff_mul_prod_diff_eq_sum_grid {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]
    {n : ℕ} (f : MvPolynomial (Fin n) R) (t : Fin n → ℕ) (S : Fin n → Finset R)
    (hmax : ∀ m ∈ f.support, (∀ i : Fin n, t i ≤ m i) → m = Finsupp.equivFunOnFinite.symm t)
    (hcard : ∀ i : Fin n, (S i).card = t i + 1) :
    let D : Fin n → R :=
      fun i => ∏ p ∈ (S i ×ˢ S i).filter (fun p => p.fst ≠ p.snd), (p.fst - p.snd)
    f.coeff (Finsupp.equivFunOnFinite.symm t) * (∏ i : Fin n, D i) =
      ∑ a ∈ Fintype.piFinset S,
        MvPolynomial.eval a f * ∏ i : Fin n,
          ∏ p ∈ (S i ×ˢ S i).filter (fun p => p.fst ≠ p.snd ∧ p.fst ≠ a i), (p.fst - p.snd) := by
  classical
  dsimp only
  let K := FractionRing R
  let φ : R →+* K := algebraMap R K
  have hφ : Function.Injective φ := IsFractionRing.injective R K
  apply hφ
  let S' : Fin n → Finset K := fun i => (S i).image φ
  have hcard' : ∀ i : Fin n, (S' i).card = t i + 1 := fun i => by
    rw [Finset.card_image_of_injective _ hφ, hcard i]
  have hmax' : ∀ m ∈ (MvPolynomial.map φ f).support,
      (∀ i : Fin n, t i ≤ m i) → m = Finsupp.equivFunOnFinite.symm t := by
    intro m hm hle
    refine hmax m ?_ hle
    rw [MvPolynomial.mem_support_iff] at hm ⊢
    rw [MvPolynomial.coeff_map] at hm
    exact fun h0 => hm (by rw [h0, map_zero])
  have hlag := schauz_lason_grid_coeff
    (MvPolynomial.map φ f) (Finsupp.equivFunOnFinite.symm t) S'
    (fun m hm hle => hmax' m hm fun i => hle i) hcard'
  rw [MvPolynomial.coeff_map] at hlag
  let D' : Fin n → K :=
    fun i => ∏ p ∈ (S' i ×ˢ S' i).filter (fun p => p.fst ≠ p.snd), (p.fst - p.snd)
  have hD' : ∀ i : Fin n,
      φ (∏ p ∈ (S i ×ˢ S i).filter (fun p => p.fst ≠ p.snd), (p.fst - p.snd)) = D' i := by
    intro i
    rw [map_prod]
    refine Finset.prod_bij (fun p _ => (φ p.fst, φ p.snd)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, S', Finset.mem_image] at hp ⊢
      exact ⟨⟨⟨p.fst, hp.left.left, rfl⟩, ⟨p.snd, hp.left.right, rfl⟩⟩,
        fun h => hp.right (hφ h)⟩
    · intro p₁ _ p₂ _ heq
      exact Prod.ext (hφ (congrArg Prod.fst heq)) (hφ (congrArg Prod.snd heq))
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product, S', Finset.mem_image] at hq
      obtain ⟨⟨⟨x, hx, hqx⟩, ⟨y, hy, hqy⟩⟩, hne⟩ := hq
      refine ⟨(x, y), ?_, Prod.ext hqx hqy⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hx, hy⟩, fun h => hne (by rw [← hqx, ← hqy, h])⟩
    · intro p _; exact map_sub φ p.fst p.snd
  have hLHS :
      φ (f.coeff (Finsupp.equivFunOnFinite.symm t) *
          ∏ i : Fin n, ∏ p ∈ (S i ×ˢ S i).filter (fun p => p.fst ≠ p.snd), (p.fst - p.snd)) =
      (∑ a ∈ Fintype.piFinset S',
          MvPolynomial.eval a (MvPolynomial.map φ f) /
            ∏ i : Fin n, ∏ b ∈ (S' i).erase (a i), (a i - b)) *
        ∏ i : Fin n, D' i := by
    rw [map_mul, map_prod, Finset.prod_congr rfl fun i _ => hD' i, hlag]
  rw [hLHS, Finset.sum_mul, map_sum]
  symm
  refine Finset.sum_bij (fun a _ => φ ∘ a) ?_ ?_ ?_ ?_
  · intro a ha
    rw [Fintype.mem_piFinset] at ha ⊢
    intro i
    exact Finset.mem_image_of_mem φ (ha i)
  · intro a₁ _ a₂ _ heq
    funext i
    exact hφ (congrFun heq i)
  · intro a' ha'
    rw [Fintype.mem_piFinset] at ha'
    have hex : ∀ i : Fin n, ∃ x ∈ S i, φ x = a' i := fun i => Finset.mem_image.mp (ha' i)
    choose a ha_mem ha_eq using hex
    refine ⟨a, Fintype.mem_piFinset.mpr ha_mem, funext ha_eq⟩
  · intro a ha
    rw [Fintype.mem_piFinset] at ha
    rw [map_mul, map_prod, ← MvPolynomial.map_eval φ a f]
    have hprod_eq : ∀ i : Fin n,
        D' i = (∏ b ∈ (S' i).erase (φ (a i)), (φ (a i) - b)) *
          φ (∏ p ∈ (S i ×ˢ S i).filter (fun p => p.fst ≠ p.snd ∧ p.fst ≠ a i),
              (p.fst - p.snd)) := by
      intro i
      dsimp only [D']
      rw [prod_pairs_ne_eq_mul (S' i) (Finset.mem_image_of_mem φ (ha i))]
      congr 1
      rw [map_prod]
      symm
      refine Finset.prod_bij (fun p _ => (φ p.fst, φ p.snd)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, S', Finset.mem_image] at hp ⊢
        exact ⟨⟨⟨p.fst, hp.left.left, rfl⟩, ⟨p.snd, hp.left.right, rfl⟩⟩,
          fun h => hp.right.left (hφ h), fun h => hp.right.right (hφ h)⟩
      · intro p₁ _ p₂ _ heq
        exact Prod.ext (hφ (congrArg Prod.fst heq)) (hφ (congrArg Prod.snd heq))
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_product, S', Finset.mem_image] at hq
        obtain ⟨⟨⟨x, hx, hqx⟩, ⟨y, hy, hqy⟩⟩, hne1, hne2⟩ := hq
        refine ⟨(x, y), ?_, Prod.ext hqx hqy⟩
        simp only [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hx, hy⟩, fun h => hne1 (by rw [← hqx, ← hqy, h]),
          fun h => hne2 (by rw [← hqx, h])⟩
      · intro p _; exact map_sub φ p.fst p.snd
    have hdenom_ne : (∏ i : Fin n, ∏ b ∈ (S' i).erase (φ (a i)), (φ (a i) - b)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun i _ =>
        Finset.prod_ne_zero_iff.mpr fun b hb => ?_
      exact sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hb).left)
    have hD_prod : ∏ i : Fin n, D' i =
        (∏ i : Fin n, ∏ b ∈ (S' i).erase (φ (a i)), (φ (a i) - b)) *
        ∏ i : Fin n,
          φ (∏ p ∈ (S i ×ˢ S i).filter (fun p => p.fst ≠ p.snd ∧ p.fst ≠ a i),
              (p.fst - p.snd)) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => hprod_eq i
    simp only [Function.comp_apply]
    rw [hD_prod]
    field_simp [hdenom_ne]

/-! ### 3. Shared Hasse-derivative and monic last-variable division helpers -/

private theorem mvHasseDeriv_map {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (α : σ →₀ ℕ) (P : MvPolynomial σ R) :
    mvHasseDeriv α (MvPolynomial.map φ P) = MvPolynomial.map φ (mvHasseDeriv α P) := by
  ext γ
  rw [coeff_mvHasseDeriv, MvPolynomial.coeff_map, MvPolynomial.coeff_map, coeff_mvHasseDeriv,
    map_mul, map_natCast]

private theorem vanishesToOrder_map_iff {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    {φ : R →+* S} (hφ : Function.Injective φ) (P : MvPolynomial σ R) (a : σ → R) (m : ℕ) :
    VanishesToOrder (MvPolynomial.map φ P) (φ ∘ a) m ↔ VanishesToOrder P a m := by
  constructor
  · intro h α hα
    have h0 := h α hα
    rw [mvHasseDeriv_map, ← MvPolynomial.map_eval] at h0
    exact hφ (by rw [h0, map_zero])
  · intro h α hα
    rw [mvHasseDeriv_map, ← MvPolynomial.map_eval, h α hα, map_zero]

private theorem vanishesToOrder_add {σ R : Type*} [CommSemiring R]
    {P Q : MvPolynomial σ R} {a : σ → R} {m : ℕ}
    (hP : VanishesToOrder P a m) (hQ : VanishesToOrder Q a m) :
    VanishesToOrder (P + Q) a m := fun α hα => by
  rw [mvHasseDeriv_add, map_add, hP α hα, hQ α hα, add_zero]

private theorem vanishesToOrder_neg {σ R : Type*} [CommRing R]
    {P : MvPolynomial σ R} {a : σ → R} {m : ℕ}
    (hP : VanishesToOrder P a m) : VanishesToOrder (-P) a m := by
  intro α hα
  have hneg : mvHasseDeriv α (-P) = -(mvHasseDeriv α P) := by
    have h := mvHasseDeriv_add α P (-P)
    rw [add_neg_cancel, mvHasseDeriv_zero] at h
    exact eq_neg_of_add_eq_zero_right h.symm
  rw [hneg, map_neg, hP α hα, neg_zero]

private theorem vanishesToOrder_sub {σ R : Type*} [CommRing R]
    {P Q : MvPolynomial σ R} {a : σ → R} {m : ℕ}
    (hP : VanishesToOrder P a m) (hQ : VanishesToOrder Q a m) :
    VanishesToOrder (P - Q) a m := by
  rw [sub_eq_add_neg]
  exact vanishesToOrder_add hP (vanishesToOrder_neg hQ)

private theorem vanishesToOrder_of_mul_ne_zero {σ R : Type*} [CommRing R] [IsDomain R]
    {g Q : MvPolynomial σ R} {a : σ → R} {m : ℕ}
    (h : VanishesToOrder (g * Q) a m) (hg : MvPolynomial.eval a g ≠ 0) :
    VanishesToOrder Q a m := by
  classical
  have haux : ∀ k : ℕ, k < m → ∀ α : σ →₀ ℕ, α.sum (fun _ c => c) = k →
      MvPolynomial.eval a (mvHasseDeriv α Q) = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk α hαk
      have h0 := h α (hαk.symm ▸ hk)
      rw [mvHasseDeriv_mul, map_sum] at h0
      rw [Finset.sum_eq_single (0, α)] at h0
      · rw [map_mul, mvHasseDeriv_zero_order] at h0
        exact (mul_eq_zero.mp h0).resolve_left hg
      · intro x hx hne
        rw [Finset.mem_antidiagonal] at hx
        rw [map_mul]
        have hsum : x.fst.sum (fun _ c => c) + x.snd.sum (fun _ c => c) = k := by
          rw [← Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hx, hαk]
        have hx1_pos : 0 < x.fst.sum (fun _ c => c) := by
          by_contra h0'
          have hfst0 : x.fst = 0 := by
            ext i
            simp only [zero_apply]
            have hi : x.fst i ≤ x.fst.sum (fun _ c => c) := by
              by_cases hmem : i ∈ x.fst.support
              · exact Finset.single_le_sum (f := fun j => x.fst j)
                  (fun _ _ => Nat.zero_le _) hmem
              · rw [Finsupp.notMem_support_iff.mp hmem]; exact Nat.zero_le _
            omega
          apply hne
          exact Prod.ext hfst0 (by simpa [hfst0] using hx)
        have hlt : x.snd.sum (fun _ c => c) < k := by omega
        rw [ih _ hlt (hlt.trans hk) x.snd rfl, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_antidiagonal.mpr (zero_add α)) hnot
  intro α hα
  exact haux (α.sum (fun _ c => c)) hα α rfl

private theorem mvHasseDeriv_X_sub_C {σ R : Type*} [CommRing R] [DecidableEq σ]
    (i : σ) (c : R) (β : σ →₀ ℕ) :
    mvHasseDeriv β (MvPolynomial.X i - MvPolynomial.C c) =
      if β = 0 then MvPolynomial.X i - MvPolynomial.C c
      else if β = Finsupp.single i 1 then 1
      else 0 := by
  by_cases h0 : β = 0
  · subst h0
    rw [mvHasseDeriv_zero_order, ite_eq_left rfl]
  · rw [ite_eq_right h0]
    have hX : mvHasseDeriv β (MvPolynomial.X i : MvPolynomial σ R) =
        if β = Finsupp.single i 1 then 1 else 0 := by
      have h1 : (MvPolynomial.X i : MvPolynomial σ R) =
          MvPolynomial.monomial (Finsupp.single i 1) 1 := rfl
      rw [h1, mvHasseDeriv_monomial]
      by_cases hβ : β = Finsupp.single i 1
      · subst hβ
        rw [ite_eq_left rfl, tsub_self]
        simp only [Nat.choose_self, Finset.prod_const_one, Nat.cast_one, mul_one,
          MvPolynomial.monomial_zero', map_one]
      · rw [ite_eq_right hβ]
        have hzero : ∏ j ∈ β.support, Nat.choose ((Finsupp.single i 1) j) (β j) = 0 := by
          have hex : ∃ j, (Finsupp.single i 1) j < β j := by
            by_contra hall
            push Not at hall
            have hle : ∀ j, β j ≤ (Finsupp.single i 1) j := hall
            have hbi : β i ≤ 1 := by simpa using hle i
            have hne_i : ∀ j, j ≠ i → β j = 0 := fun j hj => by
              have := hle j
              rw [Finsupp.single_eq_of_ne hj] at this
              omega
            rcases Nat.eq_zero_or_pos (β i) with hbi0 | hbi1
            · apply h0; ext j
              by_cases hj : j = i
              · subst hj; exact hbi0
              · exact hne_i j hj
            · apply hβ; ext j
              by_cases hj : j = i
              · subst hj; simp only [Finsupp.single_eq_same]; omega
              · rw [Finsupp.single_eq_of_ne hj]; exact hne_i j hj
          obtain ⟨j, hj⟩ := hex
          have hjmem : j ∈ β.support := Finsupp.mem_support_iff.mpr (by omega)
          exact Finset.prod_eq_zero hjmem (Nat.choose_eq_zero_of_lt hj)
        rw [hzero, Nat.cast_zero, zero_mul, MvPolynomial.monomial_zero]
    have hC : mvHasseDeriv β (MvPolynomial.C c : MvPolynomial σ R) = 0 := by
      have hpos : 0 < β.sum (fun _ k => k) := by
        obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp h0
        have hjmem : j ∈ β.support := Finsupp.mem_support_iff.mpr hj
        have hle := Finset.single_le_sum (f := fun k => β k) (fun _ _ => Nat.zero_le _) hjmem
        exact lt_of_lt_of_le (Nat.pos_of_ne_zero hj) hle
      exact mvHasseDeriv_eq_zero_of_totalDegree_lt
        (by rw [MvPolynomial.totalDegree_C]; exact hpos)
    have hsub : mvHasseDeriv β (MvPolynomial.X i - MvPolynomial.C c) =
        mvHasseDeriv β (MvPolynomial.X i) - mvHasseDeriv β (MvPolynomial.C c) := by
      rw [sub_eq_add_neg, mvHasseDeriv_add]
      have hneg : mvHasseDeriv β (-(MvPolynomial.C c : MvPolynomial σ R)) =
          -mvHasseDeriv β (MvPolynomial.C c) := by
        have h := mvHasseDeriv_add β (MvPolynomial.C c) (-(MvPolynomial.C c))
        rw [add_neg_cancel, mvHasseDeriv_zero] at h
        exact eq_neg_of_add_eq_zero_right h.symm
      rw [hneg, sub_eq_add_neg]
    rw [hsub, hX, hC, sub_zero]

private theorem vanishesToOrder_of_X_sub_C_mul {σ R : Type*} [CommRing R]
    {i : σ} {Q : MvPolynomial σ R} {a : σ → R} {m : ℕ}
    (h : VanishesToOrder ((MvPolynomial.X i - MvPolynomial.C (a i)) * Q) a (m + 1)) :
    VanishesToOrder Q a m := by
  classical
  intro α hα
  let e : σ →₀ ℕ := Finsupp.single i 1
  have hαe : (α + e).sum (fun _ k => k) < m + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    have he : e.sum (fun _ k => k) = 1 := by simp [e]
    omega
  have h0 := h (α + e) hαe
  rw [mvHasseDeriv_mul, map_sum] at h0
  rw [Finset.sum_eq_single (e, α)] at h0
  · rw [mvHasseDeriv_X_sub_C, ite_eq_right (Finsupp.single_ne_zero.mpr (by decide)),
      ite_eq_left rfl, one_mul] at h0
    exact h0
  · intro x hx hne
    rw [Finset.mem_antidiagonal] at hx
    rw [map_mul, mvHasseDeriv_X_sub_C]
    by_cases hx0 : x.fst = 0
    · rw [ite_eq_left hx0, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_self, zero_mul]
    · rw [ite_eq_right hx0]
      by_cases hxe : x.fst = e
      · exfalso
        apply hne
        have hsnd : x.snd = α := by
          have h1 := hx
          rw [hxe, add_comm α e] at h1
          exact add_left_cancel h1
        exact Prod.ext hxe hsnd
      · rw [ite_eq_right hxe, map_zero, zero_mul]
  · intro hnot
    exact absurd (Finset.mem_antidiagonal.mpr (add_comm e α)) hnot

private theorem vanishesToOrder_rename_equiv {σ τ R : Type*} [CommSemiring R]
    (e : σ ≃ τ) (P : MvPolynomial σ R) (a : τ → R) (m : ℕ) :
    VanishesToOrder (MvPolynomial.rename e P) a m ↔ VanishesToOrder P (a ∘ e) m := by
  have hderiv : ∀ β : τ →₀ ℕ,
      mvHasseDeriv β (MvPolynomial.rename e P) =
        MvPolynomial.rename e (mvHasseDeriv (β.comapDomain e e.injective.injOn) P) := by
    intro β
    ext γ
    have hcoeff_ren : ∀ (Q : MvPolynomial σ R) (δ : τ →₀ ℕ),
        (MvPolynomial.rename e Q).coeff δ = Q.coeff (δ.comapDomain e e.injective.injOn) := by
      intro Q δ
      have h1 : δ = Finsupp.mapDomain e (δ.comapDomain e e.injective.injOn) := by
        ext t
        rw [Finsupp.mapDomain_equiv_apply, Finsupp.comapDomain_apply, Equiv.apply_symm_apply]
      conv_lhs => rw [h1]
      exact MvPolynomial.coeff_rename_mapDomain e e.injective Q _
    rw [coeff_mvHasseDeriv, hcoeff_ren, hcoeff_ren, coeff_mvHasseDeriv]
    have hcomap_add : (γ + β).comapDomain e e.injective.injOn =
        γ.comapDomain e e.injective.injOn + β.comapDomain e e.injective.injOn := by
      ext s; simp [Finsupp.comapDomain_apply]
    rw [hcomap_add]
    congr 1; congr 1
    symm
    exact Finset.prod_equiv e (fun s => by simp [Finsupp.mem_support_iff])
      (fun s _ => by simp [Finsupp.comapDomain_apply])
  have hsum_comap : ∀ β : τ →₀ ℕ,
      (β.comapDomain e e.injective.injOn).sum (fun _ k => k) = β.sum (fun _ k => k) := by
    intro β
    rw [Finsupp.sum, Finsupp.sum]
    exact Finset.sum_equiv e (fun s => by simp [Finsupp.mem_support_iff])
      (fun s _ => rfl)
  constructor
  · intro h α hα
    let β := Finsupp.mapDomain e α
    have hcomap : β.comapDomain e e.injective.injOn = α :=
      Finsupp.comapDomain_mapDomain e e.injective α
    have hβ_lt : β.sum (fun _ k => k) < m := by
      rw [← hsum_comap β, hcomap]; exact hα
    have h0 := h β hβ_lt
    rw [hderiv β, hcomap, MvPolynomial.eval_rename] at h0
    exact h0
  · intro h β hβ
    rw [hderiv β, MvPolynomial.eval_rename]
    exact h _ (by rw [hsum_comap]; exact hβ)

private theorem mapDomain_castSucc_apply {m : ℕ} (α' : Fin m →₀ ℕ) (j : Fin m) :
    Finsupp.mapDomain Fin.castSucc α' j.castSucc = α' j :=
  Finsupp.mapDomain_apply' Set.univ α' (Set.subset_univ _)
    (Fin.castSucc_injective m).injOn (Set.mem_univ j)

private theorem mapDomain_castSucc_last {m : ℕ} (α' : Fin m →₀ ℕ) :
    Finsupp.mapDomain Fin.castSucc α' (Fin.last m) = 0 :=
  Finsupp.mapDomain_of_notMem_range α' (Fin.last m) (by
    rintro ⟨j, hj⟩
    exact Fin.castSucc_ne_last j hj)

private theorem mapDomain_comapDomain_castSucc {m : ℕ} (δ : Fin (m + 1) →₀ ℕ)
    (hlast : δ (Fin.last m) = 0) :
    Finsupp.mapDomain Fin.castSucc
      (δ.comapDomain Fin.castSucc (Fin.castSucc_injective m).injOn) = δ := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [hlast, mapDomain_castSucc_last]
  · rw [mapDomain_castSucc_apply, Finsupp.comapDomain_apply]

private theorem mvHasseDeriv_rename_castSucc {m : ℕ} {R : Type*} [CommSemiring R]
    (α : Fin (m + 1) →₀ ℕ) (h : MvPolynomial (Fin m) R) :
    mvHasseDeriv α (MvPolynomial.rename Fin.castSucc h) =
      if α (Fin.last m) = 0 then
        MvPolynomial.rename Fin.castSucc
          (mvHasseDeriv (α.comapDomain Fin.castSucc (Fin.castSucc_injective m).injOn) h)
      else 0 := by
  by_cases hlast : α (Fin.last m) = 0
  · rw [ite_eq_left hlast]
    let α' : Fin m →₀ ℕ := α.comapDomain Fin.castSucc (Fin.castSucc_injective m).injOn
    have hmapα : Finsupp.mapDomain Fin.castSucc α' = α := mapDomain_comapDomain_castSucc α hlast
    ext γ
    rw [coeff_mvHasseDeriv]
    by_cases hγlast : γ (Fin.last m) = 0
    · let γ' : Fin m →₀ ℕ := γ.comapDomain Fin.castSucc (Fin.castSucc_injective m).injOn
      have hmapγ : Finsupp.mapDomain Fin.castSucc γ' = γ := mapDomain_comapDomain_castSucc γ hγlast
      have hsum : γ + α = Finsupp.mapDomain Fin.castSucc (γ' + α') := by
        rw [Finsupp.mapDomain_add, hmapγ, hmapα]
      rw [hsum, MvPolynomial.coeff_rename_mapDomain _ (Fin.castSucc_injective m),
        ← hmapγ, MvPolynomial.coeff_rename_mapDomain _ (Fin.castSucc_injective m),
        coeff_mvHasseDeriv]
      congr 1; congr 1
      symm
      refine Finset.prod_bij (fun j _ => j.castSucc) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finsupp.mem_support_iff] at hj ⊢
        simpa [α', Finsupp.comapDomain_apply] using hj
      · intro j₁ _ j₂ _ heq; exact Fin.castSucc_injective m heq
      · intro i hi
        refine Fin.lastCases (fun hi' => absurd (Finsupp.notMem_support_iff.mpr hlast)
          (not_not.mpr hi')) (fun j hj => ⟨j, ?_, rfl⟩) i hi
        rw [Finsupp.mem_support_iff] at hj ⊢
        simpa [α', Finsupp.comapDomain_apply] using hj
      · intro j _; simp only [γ', Finsupp.comapDomain_apply, mapDomain_castSucc_apply]
    · have hnotin : ∀ δ : Fin (m + 1) →₀ ℕ, δ (Fin.last m) ≠ 0 →
          (MvPolynomial.rename Fin.castSucc (mvHasseDeriv α' h)).coeff δ = 0 ∧
          (MvPolynomial.rename Fin.castSucc h).coeff δ = 0 := by
        intro δ hδ
        have haux : ∀ Q : MvPolynomial (Fin m) R,
            (MvPolynomial.rename Fin.castSucc Q).coeff δ = 0 := by
          intro Q
          rw [MvPolynomial.coeff_rename_eq_zero]
          intro δ' hEq
          have h1 := congrArg (fun f : Fin (m + 1) →₀ ℕ => f (Fin.last m)) hEq
          rw [mapDomain_castSucc_last] at h1
          exact absurd h1.symm hδ
        exact ⟨haux _, haux _⟩
      have h1 := (hnotin γ hγlast).left
      have h2 := (hnotin (γ + α) (by rw [add_apply, hlast, add_zero]; exact hγlast)).right
      rw [h1, h2, mul_zero]
  · rw [ite_eq_right hlast]
    ext γ
    rw [coeff_mvHasseDeriv, AddMonoidAlgebra.coeff_zero, zero_apply]
    have hcoeff0 : (MvPolynomial.rename Fin.castSucc h).coeff (γ + α) = 0 := by
      rw [MvPolynomial.coeff_rename_eq_zero]
      intro δ' hEq
      have h1 := congrArg (fun f : Fin (m + 1) →₀ ℕ => f (Fin.last m)) hEq
      rw [mapDomain_castSucc_last, add_apply] at h1
      omega
    rw [hcoeff0, mul_zero]

private theorem mvHasseDeriv_aeval_X_last {m : ℕ} {R : Type*} [CommSemiring R]
    (α : Fin (m + 1) →₀ ℕ) (q : Polynomial R) :
    (∃ j : Fin m, α j.castSucc ≠ 0) →
      mvHasseDeriv α
        (Polynomial.aeval (MvPolynomial.X (Fin.last m) : MvPolynomial (Fin (m + 1)) R) q) = 0 := by
  intro ⟨j, hj⟩
  ext γ
  rw [coeff_mvHasseDeriv, AddMonoidAlgebra.coeff_zero, zero_apply]
  have hcoeff0 :
      (Polynomial.aeval (MvPolynomial.X (Fin.last m) : MvPolynomial (Fin (m + 1)) R) q).coeff
        (γ + α) = 0 := by
    rw [Polynomial.aeval_eq_sum_range, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
      mul_one, MvPolynomial.coeff_monomial]
    refine ite_eq_right fun heq => ?_
    have h1 := congrArg (fun f : Fin (m + 1) →₀ ℕ => f j.castSucc) heq
    rw [Finsupp.single_eq_of_ne (Fin.castSucc_ne_last j), add_apply] at h1
    omega
  rw [hcoeff0, mul_zero]

private theorem mvHasseDeriv_castSucc_specializeLast {m : ℕ} {R : Type*} [CommSemiring R]
    (α' : Fin m →₀ ℕ) (b : R) (P : MvPolynomial (Fin (m + 1)) R) :
    mvHasseDeriv α' (MvPolynomial.specializeLast b P) =
      MvPolynomial.specializeLast b
        (mvHasseDeriv (Finsupp.mapDomain Fin.castSucc α') P) := by
  let α : Fin (m + 1) →₀ ℕ := Finsupp.mapDomain Fin.castSucc α'
  have hα_last : α (Fin.last m) = 0 := mapDomain_castSucc_last α'
  have hα_cast : ∀ j : Fin m, α j.castSucc = α' j := mapDomain_castSucc_apply α'
  induction P using MvPolynomial.induction_on' with
  | monomial β r =>
    have hspec_mon : ∀ (δ : Fin (m + 1) →₀ ℕ) (c : R),
        MvPolynomial.specializeLast b (MvPolynomial.monomial δ c) =
          MvPolynomial.monomial (δ.comapDomain Fin.castSucc (Fin.castSucc_injective m).injOn)
            (c * b ^ δ (Fin.last m)) := by
      intro δ c
      rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        map_prod, Fin.prod_univ_castSucc]
      simp only [map_pow, MvPolynomial.specializeLast_X_castSucc,
        MvPolynomial.specializeLast_X_last]
      have hC : MvPolynomial.specializeLast b (MvPolynomial.C c : MvPolynomial (Fin (m + 1)) R) =
          MvPolynomial.C c := by
        rw [MvPolynomial.specializeLast_apply, MvPolynomial.lastVariableEquiv_C, Polynomial.eval_C]
      rw [hC, ← map_pow, ← mul_assoc, mul_comm (MvPolynomial.C c), mul_assoc, ← map_mul,
        mul_comm, MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      congr 1
    rw [hspec_mon, mvHasseDeriv_monomial, mvHasseDeriv_monomial, hspec_mon]
    have hcomap_sub : (β - α).comapDomain Fin.castSucc (Fin.castSucc_injective m).injOn =
        β.comapDomain Fin.castSucc (Fin.castSucc_injective m).injOn - α' := by
      ext j
      simp only [Finsupp.comapDomain_apply, Finsupp.tsub_apply, hα_cast]
    have hlast_sub : (β - α) (Fin.last m) = β (Fin.last m) := by
      rw [Finsupp.tsub_apply, hα_last, tsub_zero]
    rw [hcomap_sub, hlast_sub]
    congr 1
    have hprod : ∏ i ∈ α'.support, Nat.choose
        ((β.comapDomain Fin.castSucc (Fin.castSucc_injective m).injOn) i) (α' i) =
        ∏ i ∈ α.support, Nat.choose (β i) (α i) := by
      refine Finset.prod_bij (fun j _ => j.castSucc) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finsupp.mem_support_iff] at hj ⊢
        rw [hα_cast]; exact hj
      · intro j₁ _ j₂ _ heq; exact Fin.castSucc_injective m heq
      · intro i hi
        refine Fin.lastCases (fun hi' => absurd (Finsupp.notMem_support_iff.mpr hα_last)
          (not_not.mpr hi')) (fun j hj => ⟨j, ?_, rfl⟩) i hi
        rw [Finsupp.mem_support_iff] at hj ⊢
        rwa [hα_cast] at hj
      · intro j _; simp [Finsupp.comapDomain_apply, hα_cast]
    rw [hprod]
    ring
  | add p q hp hq =>
    rw [map_add, mvHasseDeriv_add, mvHasseDeriv_add, map_add, hp, hq]

private theorem totalDegree_specializeLast_le {m : ℕ} {R : Type*} [CommSemiring R]
    (b : R) (P : MvPolynomial (Fin (m + 1)) R) :
    (MvPolynomial.specializeLast b P).totalDegree ≤ P.totalDegree := by
  have h1 : MvPolynomial.specializeLast b P =
      MvPolynomial.aeval (Fin.lastCases (MvPolynomial.C b) MvPolynomial.X :
        Fin (m + 1) → MvPolynomial (Fin m) R) P := by
    rw [MvPolynomial.specializeLast_apply, MvPolynomial.eval_lastVariableEquiv]
  rw [h1]
  have hle : ∀ i : Fin (m + 1),
      ((Fin.lastCases (MvPolynomial.C b) MvPolynomial.X :
        Fin (m + 1) → MvPolynomial (Fin m) R) i).totalDegree ≤ 1 := fun i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simpa only [Fin.lastCases_castSucc] using MvPolynomial.totalDegree_X_le (R := R) j
  exact Cslib.ForMathlib.MvPolynomial.totalDegree_aeval_le hle P

private theorem mvHasseDeriv_sum {ι σ R : Type*} [CommSemiring R] (α : σ →₀ ℕ)
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    mvHasseDeriv α (∑ i ∈ s, f i) = ∑ i ∈ s, mvHasseDeriv α (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, mvHasseDeriv_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, mvHasseDeriv_add, ih]

private theorem mvHasseDeriv_C_mul {σ R : Type*} [CommSemiring R] (α : σ →₀ ℕ)
    (r : R) (P : MvPolynomial σ R) :
    mvHasseDeriv α (MvPolynomial.C r * P) = MvPolynomial.C r * mvHasseDeriv α P := by
  simp only [← MvPolynomial.smul_eq_C_mul, mvHasseDeriv_smul]

private theorem vanishesToOrder_snoc_iff {m : ℕ} {R : Type*} [CommSemiring R]
    (Q : MvPolynomial (Fin (m + 1)) R) (x' : Fin m → R) (b : R) (t : ℕ) :
    VanishesToOrder Q (Fin.snoc x' b) t ↔
      ∀ k < t, VanishesToOrder
        (MvPolynomial.specializeLast b (mvHasseDeriv (Finsupp.single (Fin.last m) k) Q))
        x' (t - k) := by
  have hsplit : ∀ (α' : Fin m →₀ ℕ) (k : ℕ),
      MvPolynomial.eval x'
        (mvHasseDeriv α'
          (MvPolynomial.specializeLast b (mvHasseDeriv (Finsupp.single (Fin.last m) k) Q))) =
      MvPolynomial.eval (Fin.snoc x' b)
        (mvHasseDeriv (Finsupp.mapDomain Fin.castSucc α' + Finsupp.single (Fin.last m) k) Q) := by
    intro α' k
    rw [mvHasseDeriv_castSucc_specializeLast, MvPolynomial.eval_specializeLast,
      mvHasseDeriv_mvHasseDeriv]
    have hdisj : ∏ i ∈ (Finsupp.single (Fin.last m) k +
        Finsupp.mapDomain Fin.castSucc α').support,
        Nat.choose ((Finsupp.single (Fin.last m) k) i +
          (Finsupp.mapDomain Fin.castSucc α') i) ((Finsupp.single (Fin.last m) k) i) = 1 := by
      refine Finset.prod_eq_one fun i _ => ?_
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [mapDomain_castSucc_last, add_zero, Nat.choose_self]
      · rw [Finsupp.single_eq_of_ne (Fin.castSucc_ne_last j), zero_add, Nat.choose_zero_right]
    rw [hdisj, Nat.cast_one, one_smul,
      add_comm (Finsupp.single (Fin.last m) k) (Finsupp.mapDomain Fin.castSucc α')]
  constructor
  · intro hQ k hk α' hα'
    rw [hsplit]
    apply hQ
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    have hs : (Finsupp.single (Fin.last m) k).sum (fun _ c => c) = k := by simp
    omega
  · intro h α hα
    let α' : Fin m →₀ ℕ := α.comapDomain Fin.castSucc (Fin.castSucc_injective m).injOn
    let k : ℕ := α (Fin.last m)
    have hα_eq : α = Finsupp.mapDomain Fin.castSucc α' + Finsupp.single (Fin.last m) k := by
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [add_apply, mapDomain_castSucc_last, Finsupp.single_eq_same, zero_add]
      · rw [add_apply, mapDomain_castSucc_apply,
          Finsupp.single_eq_of_ne (Fin.castSucc_ne_last j), add_zero, Finsupp.comapDomain_apply]
    have hsum : α.sum (fun _ c => c) = α'.sum (fun _ c => c) + k := by
      conv_lhs => rw [hα_eq]
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
      simp
    rw [hα_eq, ← hsplit]
    exact h k (by omega) α' (by omega)

private theorem coeff_prod_X_last_sub_top {m : ℕ} {K : Type*} [Field K] (Z : Finset K) :
    (∏ b ∈ Z, (MvPolynomial.X (Fin.last m) - MvPolynomial.C b) :
      MvPolynomial (Fin (m + 1)) K).coeff (Finsupp.single (Fin.last m) Z.card) = 1 ∧
    ∀ γ : Fin (m + 1) →₀ ℕ,
      (∏ b ∈ Z, (MvPolynomial.X (Fin.last m) - MvPolynomial.C b) :
        MvPolynomial (Fin (m + 1)) K).coeff γ ≠ 0 →
      (∀ j : Fin m, γ j.castSucc = 0) ∧ γ (Fin.last m) ≤ Z.card := by
  classical
  let p : Polynomial K := ∏ b ∈ Z, (Polynomial.X - Polynomial.C b)
  have hp_monic : p.Monic :=
    Polynomial.monic_prod_of_monic Z _ fun b _ => Polynomial.monic_X_sub_C b
  have hp_deg : p.natDegree = Z.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun b _ => Polynomial.monic_X_sub_C b)]
    simp
  have hg_form : (∏ b ∈ Z, (MvPolynomial.X (Fin.last m) - MvPolynomial.C b) :
      MvPolynomial (Fin (m + 1)) K) = Polynomial.aeval (MvPolynomial.X (Fin.last m)) p := by
    simp [p]
  have hcoeff_aeval : ∀ γ : Fin (m + 1) →₀ ℕ,
      (Polynomial.aeval (MvPolynomial.X (Fin.last m) : MvPolynomial (Fin (m + 1)) K) p).coeff γ =
        if γ = Finsupp.single (Fin.last m) (γ (Fin.last m)) then
          p.coeff (γ (Fin.last m))
        else 0 := by
    intro γ
    rw [Polynomial.aeval_eq_sum_range, MvPolynomial.coeff_sum]
    have hterm : ∀ k ∈ Finset.range (p.natDegree + 1),
        (p.coeff k • (MvPolynomial.X (Fin.last m) : MvPolynomial (Fin (m + 1)) K) ^ k).coeff γ =
          if Finsupp.single (Fin.last m) k = γ then p.coeff k else 0 := fun k _ => by
      rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
        mul_one, MvPolynomial.coeff_monomial]
      exact if_congr eq_comm rfl rfl
    rw [Finset.sum_congr rfl hterm]
    by_cases hγ : γ = Finsupp.single (Fin.last m) (γ (Fin.last m))
    · rw [ite_eq_left hγ]
      by_cases hle : γ (Fin.last m) ≤ p.natDegree
      · rw [Finset.sum_eq_single (γ (Fin.last m))]
        · rw [ite_eq_left hγ.symm]
        · intro k _ hne
          refine ite_eq_right fun heq => hne ?_
          have h1 := congrArg (fun f : Fin (m + 1) →₀ ℕ => f (Fin.last m)) heq
          simpa using h1
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hnot
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        refine Finset.sum_eq_zero fun k hk => ite_eq_right fun heq => ?_
        have h1 := congrArg (fun f : Fin (m + 1) →₀ ℕ => f (Fin.last m)) heq
        simp only [Finsupp.single_eq_same] at h1
        have hklt := Finset.mem_range.mp hk
        omega
    · rw [ite_eq_right hγ]
      refine Finset.sum_eq_zero fun k _ => ite_eq_right fun heq => hγ ?_
      have h1 : k = γ (Fin.last m) := by
        have := congrArg (fun f : Fin (m + 1) →₀ ℕ => f (Fin.last m)) heq
        simpa using this
      rw [← h1, heq]
  rw [hg_form]
  refine ⟨?_, ?_⟩
  · rw [hcoeff_aeval, Finsupp.single_eq_same, ite_eq_left rfl, ← hp_deg, ← Polynomial.leadingCoeff,
      hp_monic.leadingCoeff]
  · intro γ hγ
    rw [hcoeff_aeval] at hγ
    by_cases hγs : γ = Finsupp.single (Fin.last m) (γ (Fin.last m))
    · rw [ite_eq_left hγs] at hγ
      refine ⟨fun j => by rw [hγs, Finsupp.single_eq_of_ne (Fin.castSucc_ne_last j)], ?_⟩
      by_contra hgt
      exact hγ (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
    · rw [ite_eq_right hγs] at hγ
      exact absurd rfl hγ

private theorem interpolateLast_eq_sum {m : ℕ} {K : Type*} [Field K] [DecidableEq K]
    {Z : Finset K} (hZ : Z.Nonempty) (g : K → MvPolynomial (Fin m) K) :
    MvPolynomial.interpolateLast Z id g =
      ∑ b ∈ Z, MvPolynomial.rename Fin.castSucc (g b) *
        Polynomial.aeval (MvPolynomial.X (Fin.last m)) (Lagrange.basis Z id b) := by
  let e := MvPolynomial.lastVariableEquiv K m
  let rhs : MvPolynomial (Fin (m + 1)) K :=
    ∑ b ∈ Z, MvPolynomial.rename Fin.castSucc (g b) *
      Polynomial.aeval (MvPolynomial.X (Fin.last m)) (Lagrange.basis Z id b)
  have hC_ren : ∀ h : MvPolynomial (Fin m) K,
      e (MvPolynomial.rename Fin.castSucc h) = Polynomial.C h := fun h => by
    induction h using MvPolynomial.induction_on with
    | C r => simp [e]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p j hp => simp [e, map_mul, hp]
  have hmap_aeval : ∀ q : Polynomial K,
      e (Polynomial.aeval (MvPolynomial.X (Fin.last m)) q) = q.map MvPolynomial.C := fun q => by
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ => simp [map_add, hp₁, hp₂]
    | monomial k c =>
      simp only [Polynomial.aeval_monomial, Polynomial.map_monomial, MvPolynomial.algebraMap_eq,
        map_mul, map_pow, e, MvPolynomial.lastVariableEquiv_C,
        MvPolynomial.lastVariableEquiv_X_last, Polynomial.C_mul_X_pow_eq_monomial]
  have he_rhs : e rhs = ∑ b ∈ Z, Polynomial.C (g b) * (Lagrange.basis Z id b).map MvPolynomial.C :=
    by simp only [rhs, map_sum, map_mul, hC_ren, hmap_aeval]
  have hpos : 0 < Z.card := Finset.card_pos.mpr hZ
  have hdeg_lhs : (MvPolynomial.interpolateLast Z id g).degreeOf (Fin.last m) < Z.card :=
    (MvPolynomial.degreeOf_last_interpolateLast_le (Set.injOn_id _) g).trans_lt (by omega)
  have hdeg_rhs : rhs.degreeOf (Fin.last m) < Z.card := by
    rw [← MvPolynomial.natDegree_lastVariableEquiv]
    change (e rhs).natDegree < Z.card
    rw [he_rhs]
    refine (Polynomial.natDegree_sum_le_of_forall_le Z _ fun b hb => ?_).trans_lt
      (by omega : Z.card - 1 < Z.card)
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_C, zero_add,
      Polynomial.natDegree_map_eq_of_injective (MvPolynomial.C_injective (Fin m) K),
      Lagrange.natDegree_basis (Set.injOn_id _) hb]
  refine MvPolynomial.eq_of_specializeLast_eq (Set.injOn_id _) hdeg_lhs hdeg_rhs fun b hb => ?_
  rw [MvPolynomial.specializeLast_interpolateLast (Set.injOn_id _) g hb,
    MvPolynomial.specializeLast_apply]
  change g b = Polynomial.eval (MvPolynomial.C b) (e rhs)
  rw [he_rhs, Polynomial.eval_finsetSum, Finset.sum_eq_single_of_mem b hb]
  · have hev1 : Polynomial.eval b (Lagrange.basis Z id b) = 1 :=
      Lagrange.eval_basis_self (Set.injOn_id _) hb
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map, Polynomial.eval₂_at_apply,
      hev1, map_one, mul_one]
  · intro b' _ hne
    have hev0 : Polynomial.eval b (Lagrange.basis Z id b') = 0 :=
      Lagrange.eval_basis_of_ne (v := id) hne hb
    rw [Polynomial.eval_mul, Polynomial.eval_map, Polynomial.eval₂_at_apply,
      hev0, map_zero, mul_zero]

private theorem vanishesToOrder_interpolateLast {m t : ℕ} {K : Type*} [Field K] [DecidableEq K]
    (P : MvPolynomial (Fin (m + 1)) K) {Z : Finset K} (hZ : Z.Nonempty) (S' : Fin m → Finset K)
    (hvan : ∀ x' ∈ Fintype.piFinset S', ∀ b ∈ Z, VanishesToOrder P (Fin.snoc x' b) t)
    {x' : Fin m → K} (hx' : x' ∈ Fintype.piFinset S') (y : K) :
    VanishesToOrder
      (MvPolynomial.interpolateLast Z id (fun b => MvPolynomial.specializeLast b P))
      (Fin.snoc x' y) t := by
  intro α hα
  rw [interpolateLast_eq_sum hZ, mvHasseDeriv_sum, map_sum]
  refine Finset.sum_eq_zero fun b hb => ?_
  rw [mvHasseDeriv_mul, map_sum]
  refine Finset.sum_eq_zero fun z hz => ?_
  rw [Finset.mem_antidiagonal] at hz
  rw [map_mul, mvHasseDeriv_rename_castSucc]
  by_cases hz1 : z.fst (Fin.last m) = 0
  · rw [ite_eq_left hz1]
    by_cases hz2 : ∃ j : Fin m, z.snd j.castSucc ≠ 0
    · rw [mvHasseDeriv_aeval_X_last z.snd _ hz2, map_zero, mul_zero]
    · let α' : Fin m →₀ ℕ := z.fst.comapDomain Fin.castSucc (Fin.castSucc_injective m).injOn
      have hev : MvPolynomial.eval (Fin.snoc x' y)
          (MvPolynomial.rename Fin.castSucc
            (mvHasseDeriv α' (MvPolynomial.specializeLast b P))) = 0 := by
        rw [MvPolynomial.eval_rename]
        have hcomp : Fin.snoc x' y ∘ Fin.castSucc = x' := funext fun j => by simp
        rw [hcomp, mvHasseDeriv_castSucc_specializeLast, MvPolynomial.eval_specializeLast]
        apply hvan x' hx' b hb
        rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
        have hle1 : α'.sum (fun _ k => k) = z.fst.sum (fun _ k => k) := by
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
            Fin.sum_univ_castSucc, hz1, add_zero]
          rfl
        have hle2 : z.fst.sum (fun _ k => k) ≤ α.sum (fun _ k => k) := by
          rw [← hz, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
          exact Nat.le_add_right _ _
        omega
      rw [hev, zero_mul]
  · rw [ite_eq_right hz1, map_zero, zero_mul]

private theorem divByMonic_prod_X_last_sub {m : ℕ} {K : Type*} [Field K] [DecidableEq K]
    (P : MvPolynomial (Fin (m + 1)) K) (Z : Finset K) :
    ∃ (Q Rem : MvPolynomial (Fin (m + 1)) K),
      P = (∏ b ∈ Z, (MvPolynomial.X (Fin.last m) - MvPolynomial.C b)) * Q + Rem ∧
      (Z = ∅ → Rem = 0) ∧
      (Z.Nonempty →
        Rem = MvPolynomial.interpolateLast Z id (fun b => MvPolynomial.specializeLast b P)) ∧
      (Q ≠ 0 → Q.totalDegree + Z.card ≤ P.totalDegree) := by
  let g : MvPolynomial (Fin (m + 1)) K :=
    ∏ b ∈ Z, (MvPolynomial.X (Fin.last m) - MvPolynomial.C b)
  let e := MvPolynomial.lastVariableEquiv K m
  let gp : Polynomial (MvPolynomial (Fin m) K) := e g
  have hgp_eq : gp = ∏ b ∈ Z, (Polynomial.X - Polynomial.C (MvPolynomial.C b)) := by
    simp only [gp, g, e, map_prod, map_sub, MvPolynomial.lastVariableEquiv_X_last,
      MvPolynomial.lastVariableEquiv_C]
  have hgp_monic : gp.Monic := by
    rw [hgp_eq]
    exact Polynomial.monic_prod_of_monic Z _ fun b _ => Polynomial.monic_X_sub_C _
  have hgp_deg : gp.natDegree = Z.card := by
    rw [hgp_eq, Polynomial.natDegree_prod_of_monic _ _ (fun b _ => Polynomial.monic_X_sub_C _)]
    simp
  let Qp := (e P) /ₘ gp
  let Remp := (e P) %ₘ gp
  let Q := e.symm Qp
  let Rem := e.symm Remp
  have hdiv : P = g * Q + Rem := by
    apply e.injective
    rw [map_add, map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    exact (Polynomial.modByMonic_add_div (e P) gp).symm.trans (add_comm _ _)
  have hRem_deg : Rem.degreeOf (Fin.last m) < Z.card ∨ Z = ∅ := by
    by_cases hZ : Z = ∅
    · exact Or.inr hZ
    · left
      rw [← MvPolynomial.natDegree_lastVariableEquiv, AlgEquiv.apply_symm_apply]
      have hpos : 0 < gp.natDegree := by
        rw [hgp_deg]; exact Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hZ)
      by_cases hR0 : Remp = 0
      · rw [hR0, Polynomial.natDegree_zero]; exact hgp_deg ▸ hpos
      · have hlt := Polynomial.degree_modByMonic_lt (e P) hgp_monic
        rw [Polynomial.degree_eq_natDegree hR0, Polynomial.degree_eq_natDegree hgp_monic.ne_zero,
          hgp_deg] at hlt
        exact_mod_cast hlt
  have hRem_empty : Z = ∅ → Rem = 0 := by
    rintro rfl
    have hgp1 : gp = 1 := by simp [hgp_eq]
    simp only [Rem, Remp, hgp1, Polynomial.modByMonic_one, map_zero]
  have hRem_ne : Z.Nonempty →
      Rem = MvPolynomial.interpolateLast Z id (fun b => MvPolynomial.specializeLast b P) := by
    intro hZ
    have hlt : Rem.degreeOf (Fin.last m) < Z.card :=
      hRem_deg.resolve_right (Finset.ne_empty_iff_nonempty.mpr hZ)
    have hpos : 0 < Z.card := Finset.card_pos.mpr hZ
    have hlag_deg :
        (MvPolynomial.interpolateLast Z id (fun b => MvPolynomial.specializeLast b P)).degreeOf
          (Fin.last m) < Z.card :=
      (MvPolynomial.degreeOf_last_interpolateLast_le (Set.injOn_id _) _).trans_lt (by omega)
    refine MvPolynomial.eq_of_specializeLast_eq (Set.injOn_id _) hlt hlag_deg fun b hb => ?_
    have hspec := congrArg (MvPolynomial.specializeLast b) hdiv
    have hg0 : MvPolynomial.specializeLast b g = 0 := by
      simp only [g, map_prod, map_sub, MvPolynomial.specializeLast_X_last]
      refine Finset.prod_eq_zero hb ?_
      have hC : MvPolynomial.specializeLast b
          (MvPolynomial.C b : MvPolynomial (Fin (m + 1)) K) = MvPolynomial.C b := by
        rw [MvPolynomial.specializeLast_apply, MvPolynomial.lastVariableEquiv_C,
          Polynomial.eval_C]
      rw [hC, sub_self]
    rw [map_add, map_mul, hg0, zero_mul, zero_add] at hspec
    change MvPolynomial.specializeLast b Rem = _
    rw [← hspec, MvPolynomial.specializeLast_interpolateLast (Set.injOn_id _) _ hb]
  refine ⟨Q, Rem, hdiv, hRem_empty, hRem_ne, ?_⟩
  intro hQ
  have hsupp : Q.support.Nonempty := MvPolynomial.support_nonempty.mpr hQ
  obtain ⟨δ, hδ_mem, hδ_max⟩ :=
    Finset.exists_max_image Q.support (fun s : Fin (m + 1) →₀ ℕ => s.sum fun _ k => k) hsupp
  have hδ_deg : δ.sum (fun _ k => k) = Q.totalDegree := by
    refine le_antisymm (MvPolynomial.le_totalDegree hδ_mem) ?_
    rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
    exact hδ_max
  let target : Fin (m + 1) →₀ ℕ := δ + Finsupp.single (Fin.last m) Z.card
  have hRem_coeff : Rem.coeff target = 0 := by
    rcases hRem_deg with hlt | rfl
    · by_contra hne
      have hle := MvPolynomial.le_degreeOf_of_mem_support (Fin.last m)
        (MvPolynomial.mem_support_iff.mpr hne)
      have ht_last : target (Fin.last m) = δ (Fin.last m) + Z.card := by simp [target]
      omega
    · have hgp1 : gp = 1 := by simp [hgp_eq]
      have hRem0 : Rem = 0 := by
        simp only [Rem, Remp, hgp1, Polynomial.modByMonic_one, map_zero]
      rw [hRem0, AddMonoidAlgebra.coeff_zero, zero_apply]
  obtain ⟨hg_top, hg_coeff⟩ := coeff_prod_X_last_sub_top (m := m) Z
  have hP_coeff : P.coeff target = Q.coeff δ := by
    rw [hdiv, AddMonoidAlgebra.coeff_add, add_apply, hRem_coeff, add_zero,
      MvPolynomial.coeff_mul]
    rw [Finset.sum_eq_single (Finsupp.single (Fin.last m) Z.card, δ)]
    · rw [hg_top, one_mul]
    · intro x hx hne
      rw [Finset.mem_antidiagonal] at hx
      by_cases hg0 : g.coeff x.fst = 0
      · rw [hg0, zero_mul]
      · by_cases hQ0 : Q.coeff x.snd = 0
        · rw [hQ0, mul_zero]
        · exfalso
          obtain ⟨hcast0, hleZ⟩ := hg_coeff x.fst hg0
          have hx2_mem : x.snd ∈ Q.support := MvPolynomial.mem_support_iff.mpr hQ0
          have hx2_deg : x.snd.sum (fun _ k => k) ≤ δ.sum (fun _ k => k) := hδ_max x.snd hx2_mem
          have hcast_eq : ∀ j : Fin m, x.snd j.castSucc = δ j.castSucc := fun j => by
            have h1 := congrArg (fun f : Fin (m + 1) →₀ ℕ => f j.castSucc) hx
            simp only [target, add_apply, hcast0 j, zero_add,
              Finsupp.single_eq_of_ne (Fin.castSucc_ne_last j), add_zero] at h1
            exact h1
          have hlast_eq : x.fst (Fin.last m) + x.snd (Fin.last m) = δ (Fin.last m) + Z.card := by
            have h1 := congrArg (fun f : Fin (m + 1) →₀ ℕ => f (Fin.last m)) hx
            simpa [target] using h1
          have hsum_eq : ∀ s : Fin (m + 1) →₀ ℕ,
              s.sum (fun _ k => k) = (∑ j : Fin m, s j.castSucc) + s (Fin.last m) := fun s => by
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_castSucc]
          rw [hsum_eq x.snd, hsum_eq δ, Finset.sum_congr rfl fun j _ => hcast_eq j] at hx2_deg
          have hx2_last : x.snd (Fin.last m) = δ (Fin.last m) := by omega
          have hx1_last : x.fst (Fin.last m) = Z.card := by omega
          have hx1_eq : x.fst = Finsupp.single (Fin.last m) Z.card := by
            ext i
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simp [hx1_last]
            · simp [hcast0 j, Fin.castSucc_ne_last j]
          have hx2_eq : x.snd = δ := by
            ext i
            exact Fin.lastCases hx2_last hcast_eq i
          exact hne (Prod.ext hx1_eq hx2_eq)
    · intro hnot
      have hmem : (Finsupp.single (Fin.last m) Z.card, δ) ∈ Finset.antidiagonal target :=
        Finset.mem_antidiagonal.mpr (add_comm (Finsupp.single (Fin.last m) Z.card) δ)
      exact absurd hmem hnot
  have ht_mem : target ∈ P.support := by
    rw [MvPolynomial.mem_support_iff, hP_coeff]
    exact MvPolynomial.mem_support_iff.mp hδ_mem
  have hle := MvPolynomial.le_totalDegree ht_mem
  have ht_sum : target.sum (fun _ k => k) = Q.totalDegree + Z.card := by
    simp only [target]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hδ_deg]
    simp
  omega

/-! ### 4. Ball–Serra asymmetric punctured-grid multiplicity Nullstellensatz -/

private theorem ballSerra_field_zero {K : Type*} [Field K]
    {n t : ℕ} (ht : 1 ≤ t) (S : Fin n → Finset K) {u : Fin n → K} (hu : ∀ i, u i ∈ S i)
    {P : MvPolynomial (Fin n) K}
    (hvan : ∀ a : Fin n → K, (∀ i, a i ∈ S i) → a ≠ u → VanishesToOrder P a t)
    (hun : MvPolynomial.eval u P ≠ 0) (j : Fin n) :
    (∑ i : Fin n, ((S i).card - 1)) + (t - 1) * ((S j).card - 1) ≤ P.totalDegree := by
  classical
  induction t, ht using Nat.le_induction generalizing S u P j with
  | base =>
    simp only [tsub_self, zero_mul, add_zero]
    by_contra hlt
    push Not at hlt
    let d : Fin n → ℕ := fun i => (S i).card - 1
    have hcard : ∀ i : Fin n, (S i).card = d i + 1 := fun i => by
      have hpos : 1 ≤ (S i).card := Finset.one_le_card.mpr ⟨u i, hu i⟩
      dsimp only [d]; omega
    have hmax : ∀ m ∈ P.support, (∀ i : Fin n, d i ≤ m i) →
        m = Finsupp.equivFunOnFinite.symm d := by
      intro m hm hle
      have hsum_le : ∑ i : Fin n, d i ≤ m.sum (fun _ k => k) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        exact Finset.sum_le_sum fun i _ => hle i
      have hdeg_m : m.sum (fun _ k => k) ≤ P.totalDegree := MvPolynomial.le_totalDegree hm
      dsimp only [d] at hsum_le
      omega
    have hlag := schauz_lason_grid_coeff
      P (Finsupp.equivFunOnFinite.symm d) S
      (fun m hm hle => hmax m hm fun i => hle i) hcard
    have hcoeff0 : P.coeff (Finsupp.equivFunOnFinite.symm d) = 0 := by
      by_contra hne
      have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
      have hsum : (Finsupp.equivFunOnFinite.symm d).sum (fun _ k => k) =
          ∑ i : Fin n, ((S i).card - 1) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        rfl
      rw [hsum] at hle
      omega
    rw [hcoeff0] at hlag
    rw [Finset.sum_eq_single u] at hlag
    · have hdenom_ne : (∏ i : Fin n, ∏ b ∈ (S i).erase (u i), (u i - b)) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun i _ =>
          Finset.prod_ne_zero_iff.mpr fun b hb =>
            sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hb).left)
      exact div_ne_zero hun hdenom_ne hlag.symm
    · intro a ha hau
      have hev0 : MvPolynomial.eval a P = 0 := by
        have h0 := hvan a (Fintype.mem_piFinset.mp ha) hau 0 (by simp)
        simpa only [mvHasseDeriv_zero_order] using h0
      rw [hev0, zero_div]
    · intro hnot
      exact absurd (Fintype.mem_piFinset.mpr hu) hnot
  | succ t ht ih =>
    cases n with
    | zero => exact Fin.elim0 j
    | succ m =>
      let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap j (Fin.last m)
      let P' := MvPolynomial.rename σ P
      let S' : Fin (m + 1) → Finset K := fun i => S (σ i)
      let u' : Fin (m + 1) → K := u ∘ σ
      have hS_sum : ∑ i : Fin (m + 1), ((S' i).card - 1) =
          ∑ i : Fin (m + 1), ((S i).card - 1) :=
        Equiv.sum_comp σ (fun i => (S i).card - 1)
      have hSj : S' (Fin.last m) = S j := by simp [S', σ]
      have hdegP' : P'.totalDegree ≤ P.totalDegree := MvPolynomial.totalDegree_rename_le σ P
      have hu' : ∀ i, u' i ∈ S' i := fun i => hu (σ i)
      have hun' : MvPolynomial.eval u' P' ≠ 0 := by
        rw [MvPolynomial.eval_rename]
        have hcomp : u' ∘ σ = u := by funext i; simp [u', σ]
        rw [hcomp]; exact hun
      have hvan' : ∀ a : Fin (m + 1) → K, (∀ i, a i ∈ S' i) → a ≠ u' →
          VanishesToOrder P' a (t + 1) := by
        intro a ha hau
        rw [vanishesToOrder_rename_equiv]
        apply hvan (a ∘ σ)
        · intro i
          have := ha (σ i)
          simpa [S', σ] using this
        · intro heq
          apply hau
          funext i
          have h1 := congrFun heq (σ i)
          simpa [u', σ] using h1
      let Z : Finset K := (S' (Fin.last m)).erase (u' (Fin.last m))
      have hZ_card : Z.card = (S' (Fin.last m)).card - 1 :=
        Finset.card_erase_of_mem (hu' (Fin.last m))
      obtain ⟨Q, Rem, hdiv, hRem_empty, hRem_ne, hQdeg⟩ := divByMonic_prod_X_last_sub P' Z
      let g : MvPolynomial (Fin (m + 1)) K :=
        ∏ b ∈ Z, (MvPolynomial.X (Fin.last m) - MvPolynomial.C b)
      have hRem_S' : ∀ a : Fin (m + 1) → K, (∀ i, a i ∈ S' i) →
          VanishesToOrder Rem a (t + 1) := by
        intro a ha
        by_cases hZ : Z.Nonempty
        · have ha_snoc : a = Fin.snoc (fun i : Fin m => a i.castSucc) (a (Fin.last m)) :=
            (Fin.snoc_init_self a).symm
          rw [ha_snoc, hRem_ne hZ]
          refine vanishesToOrder_interpolateLast P' hZ (fun i : Fin m => S' i.castSucc)
            (fun x' hx' b hb => ?_) (Fintype.mem_piFinset.mpr fun i => ha i.castSucc)
            (a (Fin.last m))
          apply hvan' (Fin.snoc x' b)
          · intro i
            refine Fin.lastCases ?_ (fun k => ?_) i
            · rw [Fin.snoc_last]; exact Finset.mem_of_mem_erase hb
            · rw [Fin.snoc_castSucc]; exact Fintype.mem_piFinset.mp hx' k
          · intro heq
            have hlast := congrFun heq (Fin.last m)
            rw [Fin.snoc_last] at hlast
            exact (Finset.mem_erase.mp hb).left hlast
        · rw [hRem_empty (Finset.not_nonempty_iff_eq_empty.mp hZ)]
          intro α _; simp
      have hRem_u0 : MvPolynomial.eval u' Rem = 0 := by
        have h0 := hRem_S' u' hu' 0 (by simp)
        simpa only [mvHasseDeriv_zero_order] using h0
      have hQu_ne : MvPolynomial.eval u' Q ≠ 0 := by
        intro hQ0
        apply hun'
        rw [hdiv, map_add, map_mul, hQ0, mul_zero, hRem_u0, add_zero]
      have hQ_ne : Q ≠ 0 := fun h0 => hQu_ne (by rw [h0, map_zero])
      have hQ_van : ∀ a : Fin (m + 1) → K, (∀ i, a i ∈ S' i) → a ≠ u' →
          VanishesToOrder Q a t := by
        intro a ha hau
        have hgQ_van : VanishesToOrder (g * Q) a (t + 1) := by
          have hsub : g * Q = P' - Rem := by rw [hdiv]; ring
          rw [hsub]
          exact vanishesToOrder_sub (hvan' a ha hau) (hRem_S' a ha)
        by_cases halast : a (Fin.last m) = u' (Fin.last m)
        · have hga_ne : MvPolynomial.eval a g ≠ 0 := by
            simp only [g, map_prod, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, halast]
            refine Finset.prod_ne_zero_iff.mpr fun b hb =>
              sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hb).left)
          exact vanishesToOrder_mono (Nat.le_succ t)
            (vanishesToOrder_of_mul_ne_zero hgQ_van hga_ne)
        · have hamem : a (Fin.last m) ∈ Z :=
            Finset.mem_erase.mpr ⟨halast, ha (Fin.last m)⟩
          let g₁ : MvPolynomial (Fin (m + 1)) K :=
            ∏ b ∈ Z.erase (a (Fin.last m)), (MvPolynomial.X (Fin.last m) - MvPolynomial.C b)
          have hg_fac :
              g = g₁ * (MvPolynomial.X (Fin.last m) - MvPolynomial.C (a (Fin.last m))) := by
            rw [mul_comm]
            exact (Finset.mul_prod_erase Z
              (fun b => MvPolynomial.X (Fin.last m) - MvPolynomial.C b) hamem).symm
          have hg₁_ne : MvPolynomial.eval a g₁ ≠ 0 := by
            simp only [g₁, map_prod, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
            refine Finset.prod_ne_zero_iff.mpr fun b hb =>
              sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hb).left)
          rw [hg_fac, mul_assoc] at hgQ_van
          exact vanishesToOrder_of_X_sub_C_mul (vanishesToOrder_of_mul_ne_zero hgQ_van hg₁_ne)
      have hQ_lb := ih S' hu' hQ_van hQu_ne (Fin.last m)
      have hQ_deg_le := hQdeg hQ_ne
      rw [hS_sum, hSj] at hQ_lb
      rw [hZ_card, hSj] at hQ_deg_le
      have hmul : (t + 1 - 1) * ((S j).card - 1) =
          (t - 1) * ((S j).card - 1) + ((S j).card - 1) := by
        rw [Nat.add_sub_cancel]
        have ht1 : t = (t - 1) + 1 := by omega
        conv_lhs => rw [ht1]
        rw [add_mul, one_mul]
      omega

private theorem ballSerra_single_point_totalDegree {R : Type*} [CommRing R] [IsDomain R]
    {n t s : ℕ} (S : Fin n → Finset R) {u : Fin n → R} (hu : ∀ i, u i ∈ S i)
    {P : MvPolynomial (Fin n) R} (hst : s < t)
    (hvan : ∀ a : Fin n → R, (∀ i, a i ∈ S i) → a ≠ u → VanishesToOrder P a t)
    (hus : VanishesToOrder P u s) (hun : ¬ VanishesToOrder P u (s + 1)) (j : Fin n) :
    (∑ i : Fin n, ((S i).card - 1)) + (t - 1 - s) * ((S j).card - 1) + s ≤ P.totalDegree := by
  classical
  have hex : ∃ γ : Fin n →₀ ℕ, γ.sum (fun _ k => k) = s ∧
      MvPolynomial.eval u (mvHasseDeriv γ P) ≠ 0 := by
    unfold VanishesToOrder at hun
    push Not at hun
    obtain ⟨γ, hlt, hne⟩ := hun
    refine ⟨γ, ?_, hne⟩
    by_contra hne_s
    exact hne (hus γ (by omega))
  obtain ⟨γ, hγs, hγ_ne⟩ := hex
  set Q := mvHasseDeriv γ P
  have hs_le : s ≤ P.totalDegree := by
    by_contra hlt
    have hQ0 : Q = 0 := mvHasseDeriv_eq_zero_of_totalDegree_lt (by omega)
    exact hγ_ne (by rw [hQ0, map_zero])
  have hQ_deg : Q.totalDegree + s ≤ P.totalDegree := by
    have hle : Q.totalDegree ≤ P.totalDegree - s := by
      simpa only [Q, hγs] using totalDegree_mvHasseDeriv_le γ P
    omega
  let K := FractionRing R
  let φ : R →+* K := algebraMap R K
  have hφ : Function.Injective φ := IsFractionRing.injective R K
  let S' : Fin n → Finset K := fun i => (S i).image φ
  have hcard' : ∀ i : Fin n, (S' i).card = (S i).card := fun i =>
    Finset.card_image_of_injective _ hφ
  have hQ_van : ∀ a : Fin n → K, (∀ i, a i ∈ S' i) → a ≠ φ ∘ u →
      VanishesToOrder (MvPolynomial.map φ Q) a (t - s) := by
    intro a ha hau
    have hex_a : ∀ i : Fin n, ∃ x ∈ S i, φ x = a i := fun i => Finset.mem_image.mp (ha i)
    choose a₀ ha₀_mem ha₀_eq using hex_a
    have ha_eq : a = φ ∘ a₀ := funext fun i => (ha₀_eq i).symm
    have ha₀_ne : a₀ ≠ u := fun h => hau (by rw [ha_eq, h])
    rw [ha_eq, vanishesToOrder_map_iff hφ]
    simpa only [hγs] using vanishesToOrder_mvHasseDeriv (hvan a₀ ha₀_mem ha₀_ne) γ
  have hQu_ne : MvPolynomial.eval (φ ∘ u) (MvPolynomial.map φ Q) ≠ 0 := by
    rw [← MvPolynomial.map_eval φ u Q]
    exact fun h0 => hγ_ne (hφ (by rw [h0, map_zero]))
  have hlb := ballSerra_field_zero (by omega : 1 ≤ t - s) S'
    (fun i => Finset.mem_image_of_mem φ (hu i)) hQ_van hQu_ne j
  have hdeg_map : (MvPolynomial.map φ Q).totalDegree ≤ Q.totalDegree :=
    MvPolynomial.totalDegree_map_le φ Q
  have hsum_eq : ∑ i : Fin n, ((S' i).card - 1) = ∑ i : Fin n, ((S i).card - 1) :=
    Finset.sum_congr rfl fun i _ => by rw [hcard' i]
  rw [hsum_eq, hcard' j] at hlb
  have hts : t - s - 1 = t - 1 - s := by omega
  rw [hts] at hlb
  omega

/-- Asymmetric punctured-grid Hasse multiplicity Nullstellensatz: degree lower bound of
Ball–Serra (2009, Theorem 4.1) for a polynomial vanishing to order `t` outside any nonempty
subgrid `∏_i D_i ⊆ ∏_i S_i` and to exact order `s < t` at some `u ∈ ∏_i D_i`, over any integral
domain `R` in arbitrary characteristic. -/
theorem ballSerra_punctured_grid_totalDegree {R : Type*} [CommRing R] [IsDomain R]
    {n t s : ℕ} (S D : Fin n → Finset R) (hDS : ∀ i, D i ⊆ S i)
    {u : Fin n → R} (hu : ∀ i, u i ∈ D i)
    {P : MvPolynomial (Fin n) R} (hst : s < t)
    (hvan : ∀ a : Fin n → R, (∀ i, a i ∈ S i) → (∃ i, a i ∉ D i) → VanishesToOrder P a t)
    (hus : VanishesToOrder P u s) (hun : ¬ VanishesToOrder P u (s + 1)) (j : Fin n) :
    (∑ i : Fin n, ((S i).card - (D i).card)) + (t - 1 - s) * ((S j).card - (D j).card) + s ≤
      P.totalDegree := by
  classical
  let T : Fin n → Finset R := fun i => insert (u i) (S i \ D i)
  have huT : ∀ i, u i ∈ T i := fun i => Finset.mem_insert_self _ _
  have hT_card : ∀ i, (T i).card - 1 = (S i).card - (D i).card := fun i => by
    have hnot : u i ∉ S i \ D i := fun h => (Finset.mem_sdiff.mp h).right (hu i)
    rw [Finset.card_insert_of_notMem hnot, Nat.add_sub_cancel,
      Finset.card_sdiff_of_subset (hDS i)]
  have hvanT : ∀ a : Fin n → R, (∀ i, a i ∈ T i) → a ≠ u → VanishesToOrder P a t := by
    intro a ha hau
    have haS : ∀ i, a i ∈ S i := fun i => by
      rcases Finset.mem_insert.mp (ha i) with heq | hsdiff
      · rw [heq]; exact hDS i (hu i)
      · exact (Finset.mem_sdiff.mp hsdiff).left
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hau
    have hk_notD : a k ∉ D k := by
      rcases Finset.mem_insert.mp (ha k) with heq | hsdiff
      · exact absurd heq hk
      · exact (Finset.mem_sdiff.mp hsdiff).right
    exact hvan a haS ⟨k, hk_notD⟩
  have hlb := ballSerra_single_point_totalDegree T huT hst hvanT hus hun j
  have hsum : ∑ i : Fin n, ((T i).card - 1) = ∑ i : Fin n, ((S i).card - (D i).card) :=
    Finset.sum_congr rfl fun i _ => hT_card i
  rw [hsum, hT_card j] at hlb
  exact hlb

/-! ### 5. Greedy grid minimum product (`gridMinProd`) -/

private def sortedMinProd : List ℕ → ℕ → ℕ
  | [], _ => 1
  | s :: rest, d =>
    let take := min d (s - 1)
    (s - take) * sortedMinProd rest (d - take)

/-- Exact minimum product `min {∏ c_i | 1 ≤ c_i ≤ sizes i, ∑ (sizes i - c i) ≤ d}` when
`∀ i, 1 ≤ sizes i` (see `gridMinProd_le_prod_and_attained`); returns `0` if some `sizes i = 0`. -/
def gridMinProd {n : ℕ} (sizes : Fin n → ℕ) (d : ℕ) : ℕ :=
  sortedMinProd (((List.finRange n).map sizes).mergeSort (· ≤ ·)) d

private theorem sortedMinProd_zero (L : List ℕ) : sortedMinProd L 0 = L.prod := by
  induction L with
  | nil => rfl
  | cons s rest ih =>
    simp [sortedMinProd, ih]

private theorem sortedMinProd_antitone (L : List ℕ) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    sortedMinProd L d₂ ≤ sortedMinProd L d₁ := by
  induction L generalizing d₁ d₂ with
  | nil => exact le_rfl
  | cons s rest ih =>
    simp only [sortedMinProd]
    exact Nat.mul_le_mul (Nat.sub_le_sub_left (min_le_min_right _ h) s) (ih (by omega))

private theorem two_elem_greedy_le {a b x y : ℕ} (hab : a ≤ b)
    (hx1 : 1 ≤ x) (hxa : x ≤ a) (hy1 : 1 ≤ y) (hyb : y ≤ b) :
    let B := (a - x) + (b - y)
    let u' := min B (a - 1)
    (a - u') * (b - (B - u')) ≤ x * y := by
  dsimp only
  by_cases hB : (a - x) + (b - y) ≤ a - 1
  · have hu : min ((a - x) + (b - y)) (a - 1) = (a - x) + (b - y) := min_eq_left hB
    rw [hu, tsub_self, tsub_zero]
    have h1 : (a - ((a - x) + (b - y))) + b = x + y := by omega
    have h2 : a - ((a - x) + (b - y)) ≤ x := by omega
    have h3 : a - ((a - x) + (b - y)) ≤ y := by omega
    nlinarith
  · have hu : min ((a - x) + (b - y)) (a - 1) = a - 1 := min_eq_right (by omega)
    rw [hu]
    have h1 : a - (a - 1) = 1 := by omega
    have h2 : b - ((a - x) + (b - y) - (a - 1)) = x + y - 1 := by omega
    rw [h1, h2, one_mul]
    have hx' : x = (x - 1) + 1 := by omega
    have hy' : y = (y - 1) + 1 := by omega
    have hsum : x + y - 1 = (x - 1) + (y - 1) + 1 := by omega
    rw [hsum]
    conv_rhs => rw [hx', hy']
    nlinarith

private theorem sortedMinProd_le_mul_rest :
    ∀ (L : List ℕ) (a x d : ℕ),
      (a :: L).Pairwise (· ≤ ·) → (∀ s ∈ a :: L, 1 ≤ s) →
      1 ≤ x → x ≤ a → a - x ≤ d →
      sortedMinProd (a :: L) d ≤ x * sortedMinProd L (d - (a - x)) := by
  intro L
  induction L with
  | nil =>
    intro a x d _ _ _ hxa hdx
    simp only [sortedMinProd, mul_one]
    have hle : a - x ≤ min d (a - 1) := le_min hdx (by omega)
    calc a - min d (a - 1) ≤ a - (a - x) := Nat.sub_le_sub_left hle a
      _ = x := by omega
  | cons b rest ih =>
    intro a x d hpw hpos hx1 hxa hdx
    have hab : a ≤ b := (List.pairwise_cons.mp hpw).left b (by simp)
    have hpw_b : (b :: rest).Pairwise (· ≤ ·) := (List.pairwise_cons.mp hpw).right
    have hpos_b : ∀ s ∈ b :: rest, 1 ≤ s := fun s hs => hpos s (by simp [hs])
    have hb1 : 1 ≤ b := hpos_b b (by simp)
    set d₁ := a - x
    set d₂ := d - d₁
    set t₂ := min d₂ (b - 1)
    set y := b - t₂
    set d₃ := d₂ - t₂
    have hy1 : 1 ≤ y := by omega
    have hyb : y ≤ b := Nat.sub_le _ _
    have hby : b - y = t₂ := by omega
    set B := d₁ + t₂
    set u' := min B (a - 1)
    set v' := B - u'
    have h2 := two_elem_greedy_le hab hx1 hxa hy1 hyb
    simp only [hby] at h2
    have hrhs : x * sortedMinProd (b :: rest) d₂ = (x * y) * sortedMinProd rest d₃ := by
      simp only [sortedMinProd, t₂, y, d₃, mul_assoc]
    rw [hrhs]
    by_cases hB : a - 1 ≤ B
    · have hu' : u' = a - 1 := min_eq_right hB
      have hmin_d : min d (a - 1) = a - 1 := min_eq_right (by omega)
      have ha1 : a - (a - 1) = 1 := by omega
      have hv'_le : v' ≤ b - 1 := by omega
      have hd_rem : d - (a - 1) = v' + d₃ := by omega
      have hy'1 : 1 ≤ b - v' := by omega
      have hy'b : b - v' ≤ b := Nat.sub_le _ _
      have hstep := ih b (b - v') (v' + d₃) hpw_b hpos_b hy'1 hy'b (by omega)
      have hsub_v : v' + d₃ - (b - (b - v')) = d₃ := by omega
      rw [hsub_v] at hstep
      have h2' : b - v' ≤ x * y := by
        have h2a : (a - u') * (b - v') ≤ x * y := h2
        rw [hu', ha1, one_mul] at h2a
        exact h2a
      calc sortedMinProd (a :: b :: rest) d
          = (a - min d (a - 1)) * sortedMinProd (b :: rest) (d - min d (a - 1)) := rfl
        _ = sortedMinProd (b :: rest) (v' + d₃) := by rw [hmin_d, ha1, one_mul, hd_rem]
        _ ≤ (b - v') * sortedMinProd rest d₃ := hstep
        _ ≤ (x * y) * sortedMinProd rest d₃ := Nat.mul_le_mul_right _ h2'
    · have hB_lt : B < a - 1 := by omega
      have ht2_lt : t₂ < b - 1 := by omega
      have ht2_eq : t₂ = d₂ := by omega
      have hd3 : d₃ = 0 := by omega
      have hB_eq : B = d := by omega
      have hu' : u' = d := by rw [← hB_eq]; exact min_eq_left (by omega)
      have hv' : v' = 0 := by omega
      have hmin_d : min d (a - 1) = d := by omega
      calc sortedMinProd (a :: b :: rest) d
          = (a - d) * sortedMinProd (b :: rest) 0 := by
              dsimp only [sortedMinProd]; rw [hmin_d, tsub_self]
        _ = (a - u') * (b - v') * sortedMinProd rest 0 := by
              rw [hu', hv', tsub_zero, sortedMinProd_zero, sortedMinProd_zero,
                List.prod_cons, mul_assoc]
        _ ≤ (x * y) * sortedMinProd rest d₃ := by
              rw [hd3]
              exact Nat.mul_le_mul_right _ h2

private theorem sortedMinProd_list_opt_and_attained :
    ∀ (L : List ℕ), L.Pairwise (· ≤ ·) → (∀ s ∈ L, 1 ≤ s) → ∀ d : ℕ,
      (∀ (c : List ℕ) (hc : c.length = L.length),
        (∀ k (hk : k < L.length), 1 ≤ c[k]'(hc.symm ▸ hk) ∧ c[k]'(hc.symm ▸ hk) ≤ L[k]) →
        (List.zipWith (· - ·) L c).sum ≤ d →
        sortedMinProd L d ≤ c.prod) ∧
      ∃ (c : List ℕ) (hc : c.length = L.length),
        (∀ k (hk : k < L.length), 1 ≤ c[k]'(hc.symm ▸ hk) ∧ c[k]'(hc.symm ▸ hk) ≤ L[k]) ∧
        (List.zipWith (· - ·) L c).sum ≤ d ∧ c.prod = sortedMinProd L d := by
  intro L
  induction L with
  | nil =>
    intro _ _ d
    refine ⟨fun c hc _ _ => ?_, ⟨[], rfl, fun k hk => absurd hk (Nat.not_lt_zero _), by simp, rfl⟩⟩
    cases c with
    | nil => simp [sortedMinProd]
    | cons _ _ => simp at hc
  | cons a rest ih =>
    intro hpw hpos d
    have hpw_r : rest.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hpw).right
    have hpos_r : ∀ s ∈ rest, 1 ≤ s := fun s hs => hpos s (by simp [hs])
    have ha1 : 1 ≤ a := hpos a (by simp)
    refine ⟨?_, ?_⟩
    · intro c hc hbd hsum
      cases c with
      | nil => simp at hc
      | cons x cRest =>
        have hc' : cRest.length = rest.length := by simpa using hc
        have hx := hbd 0 (Nat.zero_lt_succ _)
        simp only [List.getElem_cons_zero] at hx
        have hsum' : (a - x) + (List.zipWith (· - ·) rest cRest).sum ≤ d := by
          simpa [List.zipWith_cons_cons, List.sum_cons] using hsum
        have hbd_r : ∀ k (hk : k < rest.length),
            1 ≤ cRest[k]'(hc'.symm ▸ hk) ∧ cRest[k]'(hc'.symm ▸ hk) ≤ rest[k] := fun k hk => by
          simpa using hbd (k + 1) (Nat.succ_lt_succ hk)
        have hih := (ih hpw_r hpos_r (d - (a - x))).left cRest hc' hbd_r (by omega)
        calc sortedMinProd (a :: rest) d
            ≤ x * sortedMinProd rest (d - (a - x)) :=
              sortedMinProd_le_mul_rest rest a x d hpw hpos hx.left hx.right (by omega)
          _ ≤ x * cRest.prod := Nat.mul_le_mul_left x hih
          _ = (x :: cRest).prod := rfl
    · set take := min d (a - 1)
      obtain ⟨cRest, hlen, hbd_r, hsum_r, hprod_r⟩ := (ih hpw_r hpos_r (d - take)).right
      refine ⟨(a - take) :: cRest, by simp [hlen], ?_, ?_, ?_⟩
      · intro k hk
        cases k with
        | zero => simp only [List.getElem_cons_zero]; omega
        | succ k' => simpa using hbd_r k' (Nat.lt_of_succ_lt_succ hk)
      · simp only [List.zipWith_cons_cons, List.sum_cons]
        have : a - (a - take) = take := by omega
        omega
      · simp only [List.prod_cons, sortedMinProd, take, hprod_r]

private theorem exists_equiv_of_perm {α : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    ∃ e : Fin l₁.length ≃ Fin l₂.length, ∀ i : Fin l₁.length, l₂.get (e i) = l₁.get i := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | cons x _ ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨(finSuccEquiv _).trans ((Equiv.optionCongr e).trans (finSuccEquiv _).symm), fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simpa using he j
  | swap x y l =>
    let e : Fin (y :: x :: l).length ≃ Fin (x :: y :: l).length :=
      Equiv.swap ⟨0, by simp⟩ ⟨1, by simp⟩
    refine ⟨e, fun i => ?_⟩
    rcases i with ⟨k, hk⟩
    match k with
    | 0 =>
      have h0 : e ⟨0, hk⟩ = ⟨1, by simp⟩ := Equiv.swap_apply_left _ _
      rw [h0]; rfl
    | 1 =>
      have h1 : e ⟨1, hk⟩ = ⟨0, by simp⟩ := Equiv.swap_apply_right _ _
      rw [h1]; rfl
    | k' + 2 =>
      have hne0 : (⟨k' + 2, hk⟩ : Fin (y :: x :: l).length) ≠ ⟨0, by simp⟩ := fun h =>
        Nat.succ_ne_zero _ (congrArg Fin.val h)
      have hne1 : (⟨k' + 2, hk⟩ : Fin (y :: x :: l).length) ≠ ⟨1, by simp⟩ := fun h =>
        Nat.succ_ne_zero _ (Nat.succ.inj (congrArg Fin.val h))
      have heq : e ⟨k' + 2, hk⟩ = ⟨k' + 2, hk⟩ := Equiv.swap_apply_of_ne_of_ne hne0 hne1
      rw [heq]; rfl
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨e₁, he₁⟩ := ih₁
    obtain ⟨e₂, he₂⟩ := ih₂
    exact ⟨e₁.trans e₂, fun i => by rw [Equiv.trans_apply, he₂, he₁]⟩

private theorem exists_perm_sorted {n : ℕ} (sizes : Fin n → ℕ) :
    ∃ σ : Equiv.Perm (Fin n),
      ((List.finRange n).map sizes).mergeSort (· ≤ ·) = (List.finRange n).map (sizes ∘ σ) := by
  set L₁ := (List.finRange n).map sizes
  set L₂ := L₁.mergeSort (· ≤ ·)
  have hperm : L₁.Perm L₂ := (List.mergeSort_perm L₁ (· ≤ ·)).symm
  obtain ⟨e, he⟩ := exists_equiv_of_perm hperm
  have hlen1 : L₁.length = n := by simp [L₁]
  have hlen2 : L₂.length = n := by rw [← hperm.length_eq, hlen1]
  let eFin : Equiv.Perm (Fin n) := (finCongr hlen1).symm.trans (e.trans (finCongr hlen2))
  refine ⟨eFin.symm, ?_⟩
  refine List.ext_getElem (by simp [hlen2]) fun k hk1 hk2 => ?_
  have hk_n : k < n := by rw [← hlen2]; exact hk1
  let idx : Fin n := ⟨k, hk_n⟩
  have h1 := he ((finCongr hlen1).symm (eFin.symm idx))
  have h2 : e ((finCongr hlen1).symm (eFin.symm idx)) = (finCongr hlen2).symm idx := by
    have hcancel : eFin (eFin.symm idx) = idx := eFin.apply_symm_apply idx
    have hstep : (finCongr hlen2) (e ((finCongr hlen1).symm (eFin.symm idx))) = idx := hcancel
    exact (finCongr hlen2).injective (by rw [hstep, Equiv.apply_symm_apply])
  rw [h2] at h1
  simpa [L₁, L₂, idx] using h1

/-- Optimality and attainment of `gridMinProd sizes d`. -/
theorem gridMinProd_le_prod_and_attained {n : ℕ} (sizes : Fin n → ℕ)
    (hpos : ∀ i, 1 ≤ sizes i) (d : ℕ) :
    (∀ c : Fin n → ℕ, (∀ i, 1 ≤ c i ∧ c i ≤ sizes i) →
      (∑ i, (sizes i - c i)) ≤ d → gridMinProd sizes d ≤ ∏ i, c i) ∧
    ∃ c : Fin n → ℕ, (∀ i, 1 ≤ c i ∧ c i ≤ sizes i) ∧
      (∑ i, (sizes i - c i)) ≤ d ∧ ∏ i, c i = gridMinProd sizes d := by
  set L := ((List.finRange n).map sizes).mergeSort (· ≤ ·)
  have hpw : L.Pairwise (· ≤ ·) :=
    List.pairwise_mergeSort' (r := (· ≤ ·)) ((List.finRange n).map sizes)
  have hposL : ∀ s ∈ L, 1 ≤ s := fun s hs => by
    have hs' := (List.mergeSort_perm _ _).mem_iff.mp hs
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hs'
    exact hpos i
  obtain ⟨σ, hσ⟩ := exists_perm_sorted sizes
  have hL_eq : L = (List.finRange n).map (sizes ∘ σ) := hσ
  have hlenL : L.length = n := by rw [hL_eq]; simp
  obtain ⟨hopt, cL, hlen_c, hbd_c, hsum_c, hprod_c⟩ :=
    sortedMinProd_list_opt_and_attained L hpw hposL d
  refine ⟨?_, ?_⟩
  · intro c hbd hsum
    let cList : List ℕ := (List.finRange n).map (c ∘ σ)
    have hlen_cList : cList.length = L.length := by rw [hlenL]; simp [cList]
    have hbd_list : ∀ k (hk : k < L.length),
        1 ≤ cList[k]'(hlen_cList.symm ▸ hk) ∧ cList[k]'(hlen_cList.symm ▸ hk) ≤ L[k] := by
      intro k hk
      have hk_n : k < n := hlenL ▸ hk
      have hLk : L[k] = sizes (σ ⟨k, hk_n⟩) := by simp [hL_eq]
      rw [hLk]
      simpa [cList] using hbd (σ ⟨k, hk_n⟩)
    have hsum_list : (List.zipWith (· - ·) L cList).sum ≤ d := by
      have hzip : List.zipWith (· - ·) L cList =
          (List.finRange n).map (fun i => sizes (σ i) - c (σ i)) := by
        rw [hL_eq]
        refine List.ext_getElem (by simp [cList]) fun k hk1 hk2 => ?_
        simp [cList]
      rw [hzip, ← Fin.sum_univ_def, Equiv.sum_comp σ (fun i => sizes i - c i)]
      exact hsum
    have hprod_list : cList.prod = ∏ i : Fin n, c i := by
      simp only [cList]
      rw [← Fin.prod_univ_def]
      exact Equiv.prod_comp σ c
    rw [← hprod_list]
    exact hopt cList hlen_cList hbd_list hsum_list
  · let c : Fin n → ℕ := fun i => cL[(σ.symm i).val]'(by omega)
    refine ⟨c, ?_, ?_, ?_⟩
    · intro i
      have hk : (σ.symm i).val < L.length := by omega
      have hLk : L[(σ.symm i).val]'hk = sizes i := by
        simp [hL_eq]
      simpa [c, hLk] using hbd_c (σ.symm i).val hk
    · have hzip : List.zipWith (· - ·) L cL =
          (List.finRange n).map (fun i => sizes (σ i) - c (σ i)) := by
        refine List.ext_getElem (by simp [hlenL, hlen_c]) fun k hk1 hk2 => ?_
        have hk_n : k < n := by
          simpa only [List.length_map, List.length_finRange] using hk2
        have hLk : L[k]'(by omega) = sizes (σ ⟨k, hk_n⟩) := by simp [hL_eq]
        simp [c, hLk]
      rw [← Equiv.sum_comp σ (fun i => sizes i - c i), Fin.sum_univ_def, ← hzip]
      exact hsum_c
    · have hcL_eq : cL = (List.finRange n).map (fun i => c (σ i)) := by
        refine List.ext_getElem (by simp [hlen_c, hlenL]) fun k hk1 hk2 => ?_
        simp [c]
      rw [← Equiv.prod_comp σ c, Fin.prod_univ_def, ← hcL_eq]
      exact hprod_c

private theorem sortedMinProd_replicate (q : ℕ) (hq : 2 ≤ q) :
    ∀ n d : ℕ, sortedMinProd (List.replicate n q) d =
      if d < n * (q - 1) then (q - d % (q - 1)) * q ^ (n - 1 - d / (q - 1)) else 1 := by
  intro n
  induction n with
  | zero =>
    intro d
    simp [sortedMinProd]
  | succ n ih =>
    intro d
    rw [List.replicate_succ, sortedMinProd]
    dsimp only
    have hq1 : 0 < q - 1 := by omega
    by_cases hlt : d < q - 1
    · have hmin : min d (q - 1) = d := min_eq_left (Nat.le_of_lt hlt)
      have hlt_all : d < (n + 1) * (q - 1) := by
        calc d < q - 1 := hlt
          _ = 1 * (q - 1) := (one_mul _).symm
          _ ≤ (n + 1) * (q - 1) := Nat.mul_le_mul_right _ (Nat.succ_pos n)
      rw [hmin, tsub_self, sortedMinProd_zero, List.prod_replicate, ite_eq_left hlt_all,
        Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt, Nat.add_sub_cancel, tsub_zero]
    · have hge : q - 1 ≤ d := by omega
      have hmin : min d (q - 1) = q - 1 := min_eq_right hge
      have hqsub : q - (q - 1) = 1 := by omega
      rw [hmin, hqsub, one_mul, ih (d - (q - 1))]
      have hiff : d - (q - 1) < n * (q - 1) ↔ d < (n + 1) * (q - 1) := by
        rw [Nat.add_mul, one_mul]; omega
      by_cases h1 : d - (q - 1) < n * (q - 1)
      · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
        have hmod : (d - (q - 1)) % (q - 1) = d % (q - 1) := (Nat.mod_eq_sub_mod hge).symm
        have hdiv : d / (q - 1) = (d - (q - 1)) / (q - 1) + 1 := Nat.div_eq_sub_div hq1 hge
        rw [hmod, hdiv]
        congr 2
        omega
      · rw [ite_eq_right h1, ite_eq_right (mt hiff.mpr h1)]

/-- Closed form of `gridMinProd` on uniform `q ^ n` grids (`2 ≤ q`). -/
theorem gridMinProd_const {n q : ℕ} (hq : 2 ≤ q) (d : ℕ) :
    gridMinProd (fun _ : Fin n => q) d =
      if d < n * (q - 1) then (q - d % (q - 1)) * q ^ (n - 1 - d / (q - 1)) else 1 := by
  unfold gridMinProd
  have hmap : (List.finRange n).map (fun _ : Fin n => q) = List.replicate n q := by
    refine List.ext_getElem (by simp) fun k hk1 hk2 => by simp
  have hsort : (List.replicate n q).mergeSort (· ≤ ·) = List.replicate n q := by
    have hperm := List.mergeSort_perm (List.replicate n q) (· ≤ ·)
    exact List.eq_replicate_iff.mpr
      ⟨by rw [hperm.length_eq, List.length_replicate],
        fun x hx => List.eq_of_mem_replicate (hperm.mem_iff.mp hx)⟩
  rw [hmap, hsort]
  exact sortedMinProd_replicate q hq n d

private theorem gridMinProd_antitone {n : ℕ} (sizes : Fin n → ℕ) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    gridMinProd sizes d₂ ≤ gridMinProd sizes d₁ :=
  sortedMinProd_antitone _ h

/-! ### 6. Multiplicity Alon–Füredi / BCPS grid nonzero-locus lower bound -/

open scoped Classical in
private theorem gridMinProd_le_card_not_vanishesToOrder_field {K : Type*} [Field K] :
    ∀ {n t : ℕ}, 1 ≤ t → ∀ (S : Fin n → Finset K), (∀ i, (S i).Nonempty) →
      ∀ (P : MvPolynomial (Fin n) K),
        (∃ u ∈ Fintype.piFinset S, ¬ VanishesToOrder P u t) →
        gridMinProd (fun i => (S i).card) (P.totalDegree - (t - 1)) ≤
          ((Fintype.piFinset S).filter (fun a => ¬ VanishesToOrder P a t)).card := by
  intro n
  induction n with
  | zero =>
    intro t _ S _ P ⟨u, hu, hnu⟩
    have h1 : gridMinProd (fun i : Fin 0 => (S i).card) (P.totalDegree - (t - 1)) = 1 := by
      simp [gridMinProd, sortedMinProd]
    rw [h1]
    exact Finset.one_le_card.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hnu⟩⟩
  | succ m ih =>
    intro t ht S hS P ⟨u, hu, hnu⟩
    let snoc : (Fin m → K) → K → (Fin (m + 1) → K) := fun x' b => Fin.snoc x' b
    let S' : Fin m → Finset K := fun i => S i.castSucc
    let Slast : Finset K := S (Fin.last m)
    let U : Finset (Fin (m + 1) → K) :=
      (Fintype.piFinset S).filter (fun a => ¬ VanishesToOrder P a t)
    let B : Finset K := U.image (fun a => a (Fin.last m))
    let Z : Finset K := Slast \ B
    have huU : u ∈ U := Finset.mem_filter.mpr ⟨hu, hnu⟩
    have hB_sub : B ⊆ Slast := by
      intro b hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      exact Fintype.mem_piFinset.mp (Finset.mem_filter.mp ha).left (Fin.last m)
    have hB_ne : B.Nonempty := ⟨u (Fin.last m), Finset.mem_image_of_mem _ huU⟩
    have hZ_card : Z.card = Slast.card - B.card := Finset.card_sdiff_of_subset hB_sub
    have hvanZ : ∀ x' ∈ Fintype.piFinset S', ∀ b ∈ Z, VanishesToOrder P (snoc x' b) t := by
      intro x' hx' b hb
      by_contra hnot
      have hbS : b ∈ Slast := (Finset.mem_sdiff.mp hb).left
      have hsnoc_mem : snoc x' b ∈ Fintype.piFinset S :=
        Fintype.mem_piFinset.mpr fun i => Fin.lastCases (by simpa [snoc] using hbS)
          (fun j => by simpa [snoc] using Fintype.mem_piFinset.mp hx' j) i
      have hlast_eq : snoc x' b (Fin.last m) = b := by simp [snoc]
      have hbB : b ∈ B :=
        Finset.mem_image.mpr ⟨snoc x' b, Finset.mem_filter.mpr ⟨hsnoc_mem, hnot⟩, hlast_eq⟩
      exact (Finset.mem_sdiff.mp hb).right hbB
    obtain ⟨Q, Rem, hdiv, hRem_empty, hRem_ne, hQdeg⟩ := divByMonic_prod_X_last_sub P Z
    let g : MvPolynomial (Fin (m + 1)) K :=
      ∏ b ∈ Z, (MvPolynomial.X (Fin.last m) - MvPolynomial.C b)
    have hRem_S : ∀ x' ∈ Fintype.piFinset S', ∀ y : K, VanishesToOrder Rem (snoc x' y) t := by
      intro x' hx' y
      by_cases hZ : Z.Nonempty
      · exact hRem_ne hZ ▸ vanishesToOrder_interpolateLast P hZ S' hvanZ hx' y
      · rw [hRem_empty (Finset.not_nonempty_iff_eq_empty.mp hZ)]
        intro α _; simp
    have hP_iff_Q : ∀ x' ∈ Fintype.piFinset S', ∀ b ∈ B,
        VanishesToOrder P (snoc x' b) t ↔ VanishesToOrder Q (snoc x' b) t := by
      intro x' hx' b hb
      have hbZ : b ∉ Z := fun h => (Finset.mem_sdiff.mp h).right hb
      have hgb_ne : MvPolynomial.eval (snoc x' b) g ≠ 0 := by
        simp only [g, snoc, map_prod, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
          Fin.snoc_last]
        refine Finset.prod_ne_zero_iff.mpr fun z hz =>
          sub_ne_zero.mpr (fun h => hbZ (h ▸ hz))
      constructor
      · intro hP
        have hgQ : VanishesToOrder (g * Q) (snoc x' b) t := by
          have hsub : g * Q = P - Rem := by rw [hdiv]; ring
          rw [hsub]
          exact vanishesToOrder_sub hP (hRem_S x' hx' b)
        exact vanishesToOrder_of_mul_ne_zero hgQ hgb_ne
      · intro hQ
        rw [hdiv]
        have hgQ : VanishesToOrder (g * Q) (snoc x' b) t := by
          simpa only [zero_add] using vanishesToOrder_mul (vanishesToOrder_zero g _) hQ
        exact vanishesToOrder_add hgQ (hRem_S x' hx' b)
    have hQ_ne : Q ≠ 0 := by
      intro hQ0
      have hu_snoc : u = snoc (fun i : Fin m => u i.castSucc) (u (Fin.last m)) :=
        (Fin.snoc_init_self u).symm
      have hu'_mem : (fun i : Fin m => u i.castSucc) ∈ Fintype.piFinset S' :=
        Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp hu i.castSucc
      have hub_mem : u (Fin.last m) ∈ B := Finset.mem_image_of_mem _ huU
      have hvan_u : VanishesToOrder P u t := by
        rw [hu_snoc, hP_iff_Q _ hu'_mem _ hub_mem, hQ0]
        intro α _; simp
      exact hnu hvan_u
    have hQ_deg_le : Q.totalDegree + Z.card ≤ P.totalDegree := hQdeg hQ_ne
    have hZ_le_D : Z.card ≤ P.totalDegree - (t - 1) := by
      by_cases hZe : Z = ∅
      · rw [hZe, Finset.card_empty]; exact Nat.zero_le _
      · obtain ⟨b₀, hb₀⟩ := Finset.ne_empty_iff_nonempty.mp hZe
        have hx₀_ex : ∀ i : Fin m, ∃ x, x ∈ S' i := fun i => hS i.castSucc
        choose x₀ hx₀ using hx₀_ex
        have hx₀_mem : x₀ ∈ Fintype.piFinset S' := Fintype.mem_piFinset.mpr hx₀
        let a₀ : Fin (m + 1) → K := snoc x₀ b₀
        have hgQ_a0 : VanishesToOrder (g * Q) a₀ t := by
          have hsub : g * Q = P - Rem := by rw [hdiv]; ring
          rw [hsub]
          exact vanishesToOrder_sub (hvanZ x₀ hx₀_mem b₀ hb₀) (hRem_S x₀ hx₀_mem b₀)
        let g₁ : MvPolynomial (Fin (m + 1)) K :=
          ∏ z ∈ Z.erase b₀, (MvPolynomial.X (Fin.last m) - MvPolynomial.C z)
        have hg_fac : g = g₁ * (MvPolynomial.X (Fin.last m) - MvPolynomial.C b₀) := by
          rw [mul_comm]
          exact (Finset.mul_prod_erase Z
            (fun z => MvPolynomial.X (Fin.last m) - MvPolynomial.C z) hb₀).symm
        have hg₁_ne : MvPolynomial.eval a₀ g₁ ≠ 0 := by
          simp only [g₁, a₀, snoc, map_prod, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
            Fin.snoc_last]
          refine Finset.prod_ne_zero_iff.mpr fun z hz =>
            sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hz).left)
        have hQ_a0 : VanishesToOrder Q a₀ (t - 1) := by
          rw [hg_fac, mul_assoc] at hgQ_a0
          have h1 := vanishesToOrder_of_mul_ne_zero hgQ_a0 hg₁_ne
          have ht_eq : t = (t - 1) + 1 := by omega
          rw [ht_eq] at h1
          have ha0_last : a₀ (Fin.last m) = b₀ := by simp [a₀, snoc]
          rw [← ha0_last] at h1
          exact vanishesToOrder_of_X_sub_C_mul h1
        have ht1_le : t - 1 ≤ Q.totalDegree :=
          ((le_vanishingMult_iff hQ_ne a₀ (t - 1)).mpr hQ_a0).trans
            (vanishingMult_le_totalDegree Q a₀)
        omega
    let D := P.totalDegree - (t - 1)
    have hslice : ∀ b ∈ B,
        gridMinProd (fun i : Fin m => (S' i).card) (D - Z.card) ≤
          ((Fintype.piFinset S').filter (fun x' => ¬ VanishesToOrder P (snoc x' b) t)).card := by
      intro b hb
      obtain ⟨a, haU, hab⟩ := Finset.mem_image.mp hb
      have ha_mem := (Finset.mem_filter.mp haU).left
      have ha_nv := (Finset.mem_filter.mp haU).right
      let x₀ : Fin m → K := fun i => a i.castSucc
      have hx₀_mem : x₀ ∈ Fintype.piFinset S' :=
        Fintype.mem_piFinset.mpr fun i => Fintype.mem_piFinset.mp ha_mem i.castSucc
      have ha_eq : a = snoc x₀ b := by
        rw [← hab]; exact (Fin.snoc_init_self a).symm
      rw [ha_eq, hP_iff_Q x₀ hx₀_mem b hb, vanishesToOrder_snoc_iff] at ha_nv
      push Not at ha_nv
      obtain ⟨k, hkt, hnk⟩ := ha_nv
      let Qk := MvPolynomial.specializeLast b (mvHasseDeriv (Finsupp.single (Fin.last m) k) Q)
      have hih := ih (by omega : 1 ≤ t - k) S' (fun i => hS i.castSucc) Qk ⟨x₀, hx₀_mem, hnk⟩
      have hQk_deg : Qk.totalDegree - (t - k - 1) ≤ D - Z.card := by
        have h1 : Qk.totalDegree ≤ (mvHasseDeriv (Finsupp.single (Fin.last m) k) Q).totalDegree :=
          totalDegree_specializeLast_le b _
        have h2 :
            (mvHasseDeriv (Finsupp.single (Fin.last m) k) Q).totalDegree ≤ Q.totalDegree - k := by
          simpa using totalDegree_mvHasseDeriv_le (Finsupp.single (Fin.last m) k) Q
        omega
      have hsub : ((Fintype.piFinset S').filter (fun x' => ¬ VanishesToOrder Qk x' (t - k))) ⊆
          ((Fintype.piFinset S').filter (fun x' => ¬ VanishesToOrder P (snoc x' b) t)) := by
        intro x' hx'
        rw [Finset.mem_filter] at hx' ⊢
        refine ⟨hx'.left, fun hP => hx'.right ?_⟩
        rw [hP_iff_Q x' hx'.left b hb, vanishesToOrder_snoc_iff] at hP
        exact hP k hkt
      exact (gridMinProd_antitone _ hQk_deg).trans (hih.trans (Finset.card_le_card hsub))
    have hcard_eq :
        ∑ b ∈ B, ((Fintype.piFinset S').filter
          (fun x' => ¬ VanishesToOrder P (snoc x' b) t)).card =
        ∑ b ∈ B, (((Fintype.piFinset S').filter
          (fun x' => ¬ VanishesToOrder P (snoc x' b) t)).image (fun x' => snoc x' b)).card := by
      refine Finset.sum_congr rfl fun b _ => (Finset.card_image_of_injective _ ?_).symm
      intro x₁ x₂ heq
      funext i
      have hi := congrFun heq i.castSucc
      simpa [snoc] using hi
    have hU_ge : B.card * gridMinProd (fun i : Fin m => (S' i).card) (D - Z.card) ≤ U.card := by
      calc B.card * gridMinProd (fun i : Fin m => (S' i).card) (D - Z.card)
          = ∑ _b ∈ B, gridMinProd (fun i : Fin m => (S' i).card) (D - Z.card) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ b ∈ B, ((Fintype.piFinset S').filter
              (fun x' => ¬ VanishesToOrder P (snoc x' b) t)).card :=
            Finset.sum_le_sum hslice
        _ = ∑ b ∈ B, (((Fintype.piFinset S').filter
              (fun x' => ¬ VanishesToOrder P (snoc x' b) t)).image
              (fun x' => snoc x' b)).card := hcard_eq
        _ = (B.biUnion fun b => ((Fintype.piFinset S').filter
              (fun x' => ¬ VanishesToOrder P (snoc x' b) t)).image
              (fun x' => snoc x' b)).card := by
            symm
            refine Finset.card_biUnion fun b₁ _ b₂ _ hne => ?_
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro a h₁ h₂
            obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp h₁
            obtain ⟨x₂, _, heq⟩ := Finset.mem_image.mp h₂
            have hlast := congrFun heq (Fin.last m)
            simp only [snoc, Fin.snoc_last] at hlast
            exact hne hlast.symm
        _ ≤ U.card := by
            refine Finset.card_le_card fun a ha => ?_
            obtain ⟨b, hb, ha'⟩ := Finset.mem_biUnion.mp ha
            obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp ha'
            rw [Finset.mem_filter] at hx'
            refine Finset.mem_filter.mpr ⟨?_, hx'.right⟩
            exact Fintype.mem_piFinset.mpr fun i => Fin.lastCases
              (by simpa [snoc] using hB_sub hb)
              (fun j => by simpa [snoc] using Fintype.mem_piFinset.mp hx'.left j) i
    obtain ⟨c', hc'_bd, hc'_sum, hc'_prod⟩ :=
      (gridMinProd_le_prod_and_attained (fun i : Fin m => (S' i).card)
        (fun i => Finset.one_le_card.mpr (hS i.castSucc)) (D - Z.card)).right
    let c : Fin (m + 1) → ℕ := Fin.snoc c' B.card
    have hc_bd : ∀ i : Fin (m + 1), 1 ≤ c i ∧ c i ≤ (S i).card := fun i => by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [c, Fin.snoc_last]
        exact ⟨Finset.one_le_card.mpr hB_ne, Finset.card_le_card hB_sub⟩
      · simpa [c, S'] using hc'_bd j
    have hc_sum : ∑ i : Fin (m + 1), ((S i).card - c i) ≤ D := by
      rw [Fin.sum_univ_castSucc]
      simp only [c, Fin.snoc_castSucc, Fin.snoc_last]
      change (∑ i : Fin m, ((S' i).card - c' i)) + (Slast.card - B.card) ≤ D
      omega
    have hc_prod : ∏ i : Fin (m + 1), c i =
        B.card * gridMinProd (fun i : Fin m => (S' i).card) (D - Z.card) := by
      rw [Fin.prod_univ_castSucc]
      simp only [c, Fin.snoc_castSucc, Fin.snoc_last, hc'_prod, mul_comm]
    have hopt := (gridMinProd_le_prod_and_attained (fun i => (S i).card)
      (fun i => Finset.one_le_card.mpr (hS i)) D).left c hc_bd hc_sum
    rw [hc_prod] at hopt
    exact hopt.trans hU_ge

open scoped Classical in
/-- Hasse-multiplicity extension of the Alon–Füredi (1993) / Bishnoi–Clark–Potukuchi–Schmitt
(2018, Section 2 & Theorem 1.2) grid nonzero-locus lower bound over any integral domain `R`
(matching the exact `gridMinProd` bound at `t = 1` and extending to vanishing order `t ≥ 2` via
Hasse derivatives). -/
theorem gridMinProd_le_card_not_vanishesToOrder {R : Type*} [CommRing R] [IsDomain R]
    {n t : ℕ} (S : Fin n → Finset R) (P : MvPolynomial (Fin n) R)
    (hne : ∃ u ∈ Fintype.piFinset S, ¬ VanishesToOrder P u t) :
    gridMinProd (fun i => (S i).card) (P.totalDegree - (t - 1)) ≤
      ((Fintype.piFinset S).filter (fun a => ¬ VanishesToOrder P a t)).card := by
  let K := FractionRing R
  let φ : R →+* K := algebraMap R K
  have hφ : Function.Injective φ := IsFractionRing.injective R K
  let S' : Fin n → Finset K := fun i => (S i).image φ
  have hcard' : ∀ i : Fin n, (S' i).card = (S i).card := fun i =>
    Finset.card_image_of_injective _ hφ
  obtain ⟨u, hu, hnu⟩ := hne
  have ht : 1 ≤ t := Nat.pos_of_ne_zero fun h0 => hnu (h0 ▸ vanishesToOrder_zero P u)
  have hS' : ∀ i : Fin n, (S' i).Nonempty := fun i =>
    ⟨φ (u i), Finset.mem_image_of_mem φ (Fintype.mem_piFinset.mp hu i)⟩
  have hne' : ∃ u' ∈ Fintype.piFinset S', ¬ VanishesToOrder (MvPolynomial.map φ P) u' t :=
    ⟨φ ∘ u,
      Fintype.mem_piFinset.mpr fun i => Finset.mem_image_of_mem φ (Fintype.mem_piFinset.mp hu i),
      fun h => hnu ((vanishesToOrder_map_iff hφ P u t).mp h)⟩
  have hlb := gridMinProd_le_card_not_vanishesToOrder_field ht S' hS' (MvPolynomial.map φ P) hne'
  have hdeg : (MvPolynomial.map φ P).totalDegree - (t - 1) ≤ P.totalDegree - (t - 1) :=
    Nat.sub_le_sub_right (MvPolynomial.totalDegree_map_le φ P) _
  have hgrid : gridMinProd (fun i => (S i).card) (P.totalDegree - (t - 1)) ≤
      gridMinProd (fun i => (S' i).card) ((MvPolynomial.map φ P).totalDegree - (t - 1)) := by
    have hfun : (fun i => (S' i).card) = (fun i => (S i).card) := funext hcard'
    rw [hfun]
    exact gridMinProd_antitone _ hdeg
  have hcard_eq :
      ((Fintype.piFinset S').filter (fun a => ¬ VanishesToOrder (MvPolynomial.map φ P) a t)).card =
      ((Fintype.piFinset S).filter (fun a => ¬ VanishesToOrder P a t)).card := by
    symm
    refine Finset.card_bij (fun a _ => φ ∘ a) ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter] at ha ⊢
      refine ⟨Fintype.mem_piFinset.mpr fun i =>
        Finset.mem_image_of_mem φ (Fintype.mem_piFinset.mp ha.left i),
        fun h => ha.right ((vanishesToOrder_map_iff hφ P a t).mp h)⟩
    · intro a₁ _ a₂ _ heq
      funext i; exact hφ (congrFun heq i)
    · intro a' ha'
      rw [Finset.mem_filter] at ha'
      have hex : ∀ i : Fin n, ∃ x ∈ S i, φ x = a' i := fun i =>
        Finset.mem_image.mp (Fintype.mem_piFinset.mp ha'.left i)
      choose a ha_mem ha_eq using hex
      have ha_comp : φ ∘ a = a' := funext ha_eq
      refine ⟨a, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ha_mem, ?_⟩, ha_comp⟩
      intro hvan
      exact ha'.right (ha_comp ▸ (vanishesToOrder_map_iff hφ P a t).mpr hvan)
  rw [hcard_eq] at hlb
  exact hgrid.trans hlb

/-! ### 7. Multiplicity hyperplane covers, Boolean cube, and Bruen blocking sets -/

private theorem homogeneousComponent_mul_lowest {σ R : Type*} [CommRing R]
    {p q : MvPolynomial σ R} {d₁ d₂ : ℕ}
    (hp : ∀ α : σ →₀ ℕ, α.sum (fun _ k => k) < d₁ → p.coeff α = 0)
    (hq : ∀ β : σ →₀ ℕ, β.sum (fun _ k => k) < d₂ → q.coeff β = 0) :
    MvPolynomial.homogeneousComponent (d₁ + d₂) (p * q) =
      MvPolynomial.homogeneousComponent d₁ p * MvPolynomial.homogeneousComponent d₂ q := by
  classical
  ext γ
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  change (if γ.sum (fun _ k => k) = d₁ + d₂ then _ else 0) = _
  by_cases hγ : γ.sum (fun _ k => k) = d₁ + d₂
  · rw [ite_eq_left hγ]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
    change p.coeff x.fst * q.coeff x.snd =
      (if x.fst.sum (fun _ k => k) = d₁ then p.coeff x.fst else 0) *
      (if x.snd.sum (fun _ k => k) = d₂ then q.coeff x.snd else 0)
    have hsum : x.fst.sum (fun _ k => k) + x.snd.sum (fun _ k => k) = d₁ + d₂ := by
      rw [← Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hx, hγ]
    by_cases h1 : x.fst.sum (fun _ k => k) = d₁
    · have h2 : x.snd.sum (fun _ k => k) = d₂ := by omega
      rw [ite_eq_left h1, ite_eq_left h2]
    · by_cases hlt1 : x.fst.sum (fun _ k => k) < d₁
      · rw [hp x.fst hlt1, zero_mul, ite_eq_right h1, zero_mul]
      · have hlt2 : x.snd.sum (fun _ k => k) < d₂ := by omega
        rw [hq x.snd hlt2, mul_zero, ite_eq_right (Nat.ne_of_lt hlt2), mul_zero]
  · rw [ite_eq_right hγ]
    symm
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
    change (if x.fst.sum (fun _ k => k) = d₁ then p.coeff x.fst else 0) *
      (if x.snd.sum (fun _ k => k) = d₂ then q.coeff x.snd else 0) = 0
    have hsum : x.fst.sum (fun _ k => k) + x.snd.sum (fun _ k => k) = γ.sum (fun _ k => k) := by
      rw [← Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hx]
    by_cases h1 : x.fst.sum (fun _ k => k) = d₁
    · have h2 : x.snd.sum (fun _ k => k) ≠ d₂ := by omega
      rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

private theorem not_vanishesToOrder_mul_exact {σ R : Type*} [CommRing R] [IsDomain R]
    {P Q : MvPolynomial σ R} {a : σ → R} {m₁ m₂ : ℕ}
    (hP1 : VanishesToOrder P a m₁) (hP2 : ¬ VanishesToOrder P a (m₁ + 1))
    (hQ1 : VanishesToOrder Q a m₂) (hQ2 : ¬ VanishesToOrder Q a (m₂ + 1)) :
    ¬ VanishesToOrder (P * Q) a (m₁ + m₂ + 1) := by
  have hp_low : ∀ α : σ →₀ ℕ, α.sum (fun _ k => k) < m₁ → (MvPolynomial.shift a P).coeff α = 0 :=
    fun α hα => by rw [coeff_shift_eq_eval_mvHasseDeriv]; exact hP1 α hα
  have hq_low : ∀ β : σ →₀ ℕ, β.sum (fun _ k => k) < m₂ → (MvPolynomial.shift a Q).coeff β = 0 :=
    fun β hβ => by rw [coeff_shift_eq_eval_mvHasseDeriv]; exact hQ1 β hβ
  have hcomp_ne : ∀ (F : MvPolynomial σ R) (k : ℕ),
      VanishesToOrder F a k → ¬ VanishesToOrder F a (k + 1) →
      MvPolynomial.homogeneousComponent k (MvPolynomial.shift a F) ≠ 0 := by
    intro F k hF1 hF2
    unfold VanishesToOrder at hF2; push Not at hF2
    obtain ⟨α, hlt, hne⟩ := hF2
    have hdeg : α.sum (fun _ c => c) = k := by
      by_contra hne_k; exact hne (hF1 α (by omega))
    intro h0
    have hc := congrArg (fun f : MvPolynomial σ R => f.coeff α) h0
    rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero,
      zero_apply] at hc
    change (if α.sum (fun _ c => c) = k then (MvPolynomial.shift a F).coeff α else 0) = 0 at hc
    rw [ite_eq_left hdeg, coeff_shift_eq_eval_mvHasseDeriv] at hc
    exact hne hc
  have hp_ne := hcomp_ne P m₁ hP1 hP2
  have hq_ne := hcomp_ne Q m₂ hQ1 hQ2
  have hprod_ne :
      MvPolynomial.homogeneousComponent (m₁ + m₂) (MvPolynomial.shift a (P * Q)) ≠ 0 := by
    rw [map_mul, homogeneousComponent_mul_lowest hp_low hq_low]
    exact mul_ne_zero hp_ne hq_ne
  obtain ⟨γ, hγ⟩ := MvPolynomial.support_nonempty.mpr hprod_ne
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at hγ
  change (if γ.sum (fun _ k => k) = m₁ + m₂ then (MvPolynomial.shift a (P * Q)).coeff γ else 0) ≠ 0
    at hγ
  intro hvan
  by_cases hdeg : γ.sum (fun _ k => k) = m₁ + m₂
  · rw [ite_eq_left hdeg, coeff_shift_eq_eval_mvHasseDeriv] at hγ
    exact hγ (hvan γ (by omega))
  · rw [ite_eq_right hdeg] at hγ
    exact hγ rfl

private theorem affine_poly_totalDegree_le_one {K : Type*} [CommRing K] {n : ℕ}
    (c : Fin n → K) (r : K) :
    ((∑ i : Fin n, MvPolynomial.C (c i) * MvPolynomial.X i) -
      MvPolynomial.C r).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X_le])

private theorem exact_vanishing_prod_affine {K : Type*} [Field K] [DecidableEq K]
    {n m : ℕ} (J : Finset (Fin m)) (coeff : Fin m → Fin n → K) (rhs : Fin m → K)
    (hnontriv : ∀ j ∈ J, coeff j ≠ 0 ∨ rhs j ≠ 0) (u : Fin n → K) :
    let ℓ : Fin m → MvPolynomial (Fin n) K :=
      fun j => (∑ i : Fin n, MvPolynomial.C (coeff j i) * MvPolynomial.X i) - MvPolynomial.C (rhs j)
    let k := (J.filter (fun j => (∑ i : Fin n, coeff j i * u i) = rhs j)).card
    VanishesToOrder (∏ j ∈ J, ℓ j) u k ∧ ¬ VanishesToOrder (∏ j ∈ J, ℓ j) u (k + 1) := by
  induction J using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.filter_empty, Finset.card_empty]
    refine ⟨vanishesToOrder_zero 1 u, fun h => ?_⟩
    have h0 := h 0 (by simp)
    rw [mvHasseDeriv_zero_order, map_one] at h0
    exact one_ne_zero h0
  | insert j s hj ih =>
    dsimp only
    have hs_nt : ∀ j' ∈ s, coeff j' ≠ 0 ∨ rhs j' ≠ 0 :=
      fun j' hj' => hnontriv j' (Finset.mem_insert_of_mem hj')
    obtain ⟨ih1, ih2⟩ := ih hs_nt
    let ℓ : Fin m → MvPolynomial (Fin n) K :=
      fun r => (∑ i : Fin n, MvPolynomial.C (coeff r i) * MvPolynomial.X i) - MvPolynomial.C (rhs r)
    have heval : MvPolynomial.eval u (ℓ j) = (∑ i : Fin n, coeff j i * u i) - rhs j := by
      simp [ℓ]
    rw [Finset.prod_insert hj, Finset.filter_insert]
    by_cases hhit : (∑ i : Fin n, coeff j i * u i) = rhs j
    · rw [ite_eq_left hhit,
        Finset.card_insert_of_notMem (fun h => hj (Finset.mem_filter.mp h).left)]
      have hlj1 : VanishesToOrder (ℓ j) u 1 :=
        vanishesToOrder_one_of_eval_eq_zero (by rw [heval, hhit, sub_self])
      have hlj2 : ¬ VanishesToOrder (ℓ j) u 2 := by
        have hcne : coeff j ≠ 0 := by
          rcases hnontriv j (Finset.mem_insert_self j s) with h | hr
          · exact h
          · intro hc0
            rw [hc0] at hhit
            simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero] at hhit
            exact hr hhit.symm
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hcne
        intro hvan
        have h0 := hvan (Finsupp.single i₀ 1) (by simp)
        have hderiv : mvHasseDeriv (Finsupp.single i₀ 1) (ℓ j) = MvPolynomial.C (coeff j i₀) := by
          have hC0 : mvHasseDeriv (Finsupp.single i₀ 1) (MvPolynomial.C (rhs j) :
              MvPolynomial (Fin n) K) = 0 :=
            mvHasseDeriv_eq_zero_of_totalDegree_lt (by simp)
          have hsub : mvHasseDeriv (Finsupp.single i₀ 1) (ℓ j) =
              mvHasseDeriv (Finsupp.single i₀ 1)
                (∑ i : Fin n, MvPolynomial.C (coeff j i) * MvPolynomial.X i) -
              mvHasseDeriv (Finsupp.single i₀ 1) (MvPolynomial.C (rhs j)) := by
            simp only [ℓ, sub_eq_add_neg, mvHasseDeriv_add]
            have hneg : mvHasseDeriv (Finsupp.single i₀ 1)
                (-(MvPolynomial.C (rhs j) : MvPolynomial (Fin n) K)) =
                -mvHasseDeriv (Finsupp.single i₀ 1) (MvPolynomial.C (rhs j)) := by
              have h := mvHasseDeriv_add (Finsupp.single i₀ 1) (MvPolynomial.C (rhs j))
                (-(MvPolynomial.C (rhs j)))
              rw [add_neg_cancel, mvHasseDeriv_zero] at h
              exact eq_neg_of_add_eq_zero_right h.symm
            rw [hneg]
          rw [hsub, hC0, sub_zero, mvHasseDeriv_sum, Finset.sum_eq_single i₀]
          · rw [mvHasseDeriv_C_mul]
            have hX : mvHasseDeriv (Finsupp.single i₀ 1)
                (MvPolynomial.X i₀ : MvPolynomial (Fin n) K) = 1 := by
              have h1 := mvHasseDeriv_X_sub_C (R := K) i₀ 0 (Finsupp.single i₀ 1)
              simpa [Finsupp.single_ne_zero] using h1
            rw [hX, mul_one]
          · intro i _ hne
            rw [mvHasseDeriv_C_mul]
            have hX : mvHasseDeriv (Finsupp.single i₀ 1)
                (MvPolynomial.X i : MvPolynomial (Fin n) K) = 0 := by
              have h1 := mvHasseDeriv_X_sub_C (R := K) i 0 (Finsupp.single i₀ 1)
              have hne' : Finsupp.single i₀ 1 ≠ Finsupp.single i 1 := fun heq => by
                have := congrArg (fun f : Fin n →₀ ℕ => f i₀) heq
                rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Ne.symm hne)] at this
                omega
              simpa [Finsupp.single_ne_zero, hne'] using h1
            rw [hX, mul_zero]
          · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
        rw [hderiv, MvPolynomial.eval_C] at h0
        exact hi₀ h0
      refine ⟨by rw [add_comm]; exact vanishesToOrder_mul hlj1 ih1, ?_⟩
      have := not_vanishesToOrder_mul_exact hlj1 hlj2 ih1 ih2
      simpa only [add_comm 1] using this
    · rw [ite_eq_right hhit]
      have hlj0 : VanishesToOrder (ℓ j) u 0 := vanishesToOrder_zero (ℓ j) u
      have hlj1 : ¬ VanishesToOrder (ℓ j) u 1 := fun h => by
        have h0 := h 0 (by simp)
        rw [mvHasseDeriv_zero_order, heval] at h0
        exact hhit (sub_eq_zero.mp h0)
      refine ⟨by simpa only [zero_add] using vanishesToOrder_mul hlj0 ih1, ?_⟩
      simpa only [zero_add] using not_vanishesToOrder_mul_exact hlj0 hlj1 ih1 ih2

/-- All-field `t`-fold hyperplane grid uncovered-point lower bound. -/
theorem alonFuredi_multiplicity_hyperplane_cover {K : Type*} [Field K] [DecidableEq K]
    {n m t : ℕ} (S : Fin n → Finset K) (U : Finset (Fin n → K))
    (coeff : Fin m → Fin n → K) (rhs : Fin m → K)
    (hcov : ∀ a ∈ Fintype.piFinset S, a ∉ U →
      t ≤ (univ.filter fun j : Fin m => (∑ i, coeff j i * a i) = rhs j).card)
    (hmiss : ∃ u ∈ Fintype.piFinset S ∩ U,
      (univ.filter fun j : Fin m => (∑ i, coeff j i * u i) = rhs j).card < t) :
    gridMinProd (fun i => (S i).card) (m - (t - 1)) ≤ (Fintype.piFinset S ∩ U).card := by
  classical
  obtain ⟨u, hu_inter, hu_lt⟩ := hmiss
  have huS : u ∈ Fintype.piFinset S := (Finset.mem_inter.mp hu_inter).left
  let J₀ : Finset (Fin m) := univ.filter (fun j => coeff j = 0 ∧ rhs j = 0)
  let J₁ : Finset (Fin m) := univ \ J₀
  have hJ₀_hit : ∀ (a : Fin n → K) (j : Fin m), j ∈ J₀ →
      (∑ i : Fin n, coeff j i * a i) = rhs j := by
    intro a j hj
    obtain ⟨hc, hr⟩ := (Finset.mem_filter.mp hj).right
    simp [hc, hr]
  have hsplit_card : ∀ a : Fin n → K,
      (univ.filter fun j : Fin m => (∑ i, coeff j i * a i) = rhs j).card =
        J₀.card + (J₁.filter fun j : Fin m => (∑ i, coeff j i * a i) = rhs j).card := by
    intro a
    have hdisj : Disjoint J₀ (J₁.filter fun j => (∑ i, coeff j i * a i) = rhs j) :=
      Finset.disjoint_left.mpr fun j hj0 hj1 =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj1).left).right hj0
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, J₁, Finset.mem_sdiff]
    constructor
    · intro h
      by_cases hj0 : j ∈ J₀
      · exact Or.inl hj0
      · exact Or.inr ⟨hj0, h⟩
    · rintro (hj0 | ⟨_, h⟩)
      · exact hJ₀_hit a j hj0
      · exact h
  have hJ₀_lt : J₀.card < t := by
    have := hsplit_card u
    omega
  let t' := t - J₀.card
  let ℓ : Fin m → MvPolynomial (Fin n) K :=
    fun j => (∑ i : Fin n, MvPolynomial.C (coeff j i) * MvPolynomial.X i) - MvPolynomial.C (rhs j)
  let P : MvPolynomial (Fin n) K := ∏ j ∈ J₁, ℓ j
  have hP_deg : P.totalDegree ≤ J₁.card := by
    calc P.totalDegree
        ≤ ∑ j ∈ J₁, (ℓ j).totalDegree := MvPolynomial.totalDegree_finsetProd J₁ ℓ
      _ ≤ ∑ _j ∈ J₁, 1 := Finset.sum_le_sum fun j _ => affine_poly_totalDegree_le_one _ _
      _ = J₁.card := by simp
  have hJ₁_card : J₁.card = m - J₀.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ J₀), Finset.card_univ, Fintype.card_fin]
  have hnt : ∀ j ∈ J₁, coeff j ≠ 0 ∨ rhs j ≠ 0 := by
    intro j hj
    have hnot := (Finset.mem_sdiff.mp hj).right
    simp only [J₀, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or] at hnot
    exact hnot
  have hP_u : ¬ VanishesToOrder P u t' := by
    obtain ⟨_, hnot_exact⟩ := exact_vanishing_prod_affine J₁ coeff rhs hnt u
    have hk_lt : (J₁.filter fun j => (∑ i, coeff j i * u i) = rhs j).card < t' := by
      have := hsplit_card u
      omega
    intro hvan
    exact hnot_exact (vanishesToOrder_mono (Nat.succ_le_of_lt hk_lt) hvan)
  have hlb := gridMinProd_le_card_not_vanishesToOrder S P ⟨u, huS, hP_u⟩
  have hdeg_le : P.totalDegree - (t' - 1) ≤ m - (t - 1) := by omega
  have hsub : (Fintype.piFinset S).filter (fun a => ¬ VanishesToOrder P a t') ⊆
      Fintype.piFinset S ∩ U := by
    intro a ha
    rw [Finset.mem_filter] at ha
    refine Finset.mem_inter.mpr ⟨ha.left, ?_⟩
    by_contra haU
    have hge := hcov a ha.left haU
    have hJ₁_ge : t' ≤ (J₁.filter fun j => MvPolynomial.eval a (ℓ j) = 0).card := by
      have heq_f : J₁.filter (fun j => MvPolynomial.eval a (ℓ j) = 0) =
          J₁.filter (fun j => (∑ i, coeff j i * a i) = rhs j) := by
        refine Finset.filter_congr fun j _ => ?_
        simp [ℓ, sub_eq_zero]
      rw [heq_f]
      have := hsplit_card a
      omega
    exact ha.right (vanishesToOrder_mono hJ₁_ge (vanishesToOrder_prod_ge J₁ ℓ a))
  exact (gridMinProd_antitone _ hdeg_le).trans (hlb.trans (Finset.card_le_card hsub))

/-- All-field `t`-fold hyperplane Boolean-cube uncovered-point bound
`2 ^ (n - (m - (t - 1))) ≤ #U`. -/
theorem two_pow_le_card_booleanCube_uncovered {K : Type*} [Field K] [DecidableEq K]
    {n m t : ℕ} (U : Finset (Fin n → Bool))
    (coeff : Fin m → Fin n → K) (rhs : Fin m → K)
    (hcov : ∀ x : Fin n → Bool, x ∉ U →
      t ≤ (univ.filter fun j : Fin m => (∑ i, coeff j i * ((x i).toNat : K)) = rhs j).card)
    (hmiss : ∃ u ∈ U,
      (univ.filter fun j : Fin m => (∑ i, coeff j i * ((u i).toNat : K)) = rhs j).card < t) :
    2 ^ (n - (m - (t - 1))) ≤ U.card := by
  let S : Fin n → Finset K := fun _ => {0, 1}
  have hScard : ∀ i : Fin n, (S i).card = 2 := fun _ => Finset.card_pair zero_ne_one
  let emb : (Fin n → Bool) → (Fin n → K) := fun x i => ((x i).toNat : K)
  have hemb_inj : Function.Injective emb := by
    intro x₁ x₂ h
    funext i
    have hi := congrFun h i
    cases hx1 : x₁ i <;> cases hx2 : x₂ i
    · rfl
    · simp only [emb, hx1, hx2, Bool.toNat_false, Bool.toNat_true, Nat.cast_zero,
        Nat.cast_one] at hi
      exact absurd hi zero_ne_one
    · simp only [emb, hx1, hx2, Bool.toNat_false, Bool.toNat_true, Nat.cast_zero,
        Nat.cast_one] at hi
      exact absurd hi.symm zero_ne_one
    · rfl
  have hemb_mem : ∀ x : Fin n → Bool, emb x ∈ Fintype.piFinset S := fun x =>
    Fintype.mem_piFinset.mpr fun i => by
      cases hx : x i <;> simp [emb, S, hx]
  have hpi_surj : ∀ a ∈ Fintype.piFinset S, ∃ x : Fin n → Bool, emb x = a := by
    intro a ha
    refine ⟨fun i => decide (a i = 1), funext fun i => ?_⟩
    have hai := Fintype.mem_piFinset.mp ha i
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hai
    rcases hai with h0 | h1
    · simp [emb, h0, zero_ne_one]
    · simp [emb, h1]
  let U' : Finset (Fin n → K) := U.image emb
  have hU'_inter : Fintype.piFinset S ∩ U' = U' :=
    Finset.inter_eq_right.mpr fun a ha => by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
      exact hemb_mem x
  have hcov' : ∀ a ∈ Fintype.piFinset S, a ∉ U' →
      t ≤ (univ.filter fun j : Fin m => (∑ i, coeff j i * a i) = rhs j).card := by
    intro a ha haU'
    obtain ⟨x, rfl⟩ := hpi_surj a ha
    exact hcov x fun hxU => haU' (Finset.mem_image_of_mem emb hxU)
  obtain ⟨u, huU, hu_lt⟩ := hmiss
  have hmiss' : ∃ u' ∈ Fintype.piFinset S ∩ U',
      (univ.filter fun j : Fin m => (∑ i, coeff j i * u' i) = rhs j).card < t :=
    ⟨emb u, Finset.mem_inter.mpr ⟨hemb_mem u, Finset.mem_image_of_mem emb huU⟩, hu_lt⟩
  have hlb := alonFuredi_multiplicity_hyperplane_cover S U' coeff rhs hcov' hmiss'
  rw [hU'_inter, Finset.card_image_of_injective U hemb_inj] at hlb
  have hfun : (fun i : Fin n => (S i).card) = fun _ => 2 := funext hScard
  rw [hfun, gridMinProd_const (by decide : 2 ≤ 2)] at hlb
  by_cases hlt : m - (t - 1) < n * (2 - 1)
  · rw [ite_eq_left hlt] at hlb
    have hpow : (2 - (m - (t - 1)) % (2 - 1)) * 2 ^ (n - 1 - (m - (t - 1)) / (2 - 1)) =
        2 ^ (n - (m - (t - 1))) := by
      simp only [Nat.reduceSub, Nat.mod_one, tsub_zero, Nat.div_one]
      rw [← pow_succ']
      congr 1
      omega
    rwa [hpow] at hlb
  · rw [ite_eq_right hlt] at hlb
    have hzero : n - (m - (t - 1)) = 0 := by omega
    rw [hzero, pow_zero]
    exact hlb

/-- Punctured-origin affine hyperplane `t`-cover lower bound over `AG(n, q)` (Jamison 1977;
Brouwer–Schrijver 1978; Bruen 1992): any family of `m` affine hyperplanes missing `0` that covers
every nonzero point `x ∈ F^n \ {0}` at least `t` times satisfies
`(n + t - 1) * (Fintype.card F - 1) ≤ m`. -/
theorem bruen_punctured_hyperplane_cover {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n m t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) (coeff : Fin m → Fin n → F) (rhs : Fin m → F)
    (hzero : ∀ j : Fin m, rhs j ≠ 0)
    (hcov : ∀ x : Fin n → F, x ≠ 0 →
      t ≤ (univ.filter fun j : Fin m => (∑ i, coeff j i * x i) = rhs j).card) :
    (n + t - 1) * (Fintype.card F - 1) ≤ m := by
  let ℓ : Fin m → MvPolynomial (Fin n) F :=
    fun j => (∑ i : Fin n, MvPolynomial.C (coeff j i) * MvPolynomial.X i) - MvPolynomial.C (rhs j)
  let P : MvPolynomial (Fin n) F := ∏ j : Fin m, ℓ j
  have hP_deg : P.totalDegree ≤ m := by
    calc P.totalDegree
        ≤ ∑ j : Fin m, (ℓ j).totalDegree := MvPolynomial.totalDegree_finsetProd Finset.univ ℓ
      _ ≤ ∑ _j : Fin m, 1 := Finset.sum_le_sum fun j _ => affine_poly_totalDegree_le_one _ _
      _ = m := by simp
  have hvan : ∀ a : Fin n → F, (∀ i, a i ∈ (Finset.univ : Finset F)) →
      (∃ i, a i ∉ ({0} : Finset F)) → VanishesToOrder P a t := by
    intro a _ ⟨i₀, hi₀⟩
    have ha0 : a ≠ 0 := fun h => hi₀ (by rw [h]; exact Finset.mem_singleton_self 0)
    have heq_f : univ.filter (fun j : Fin m => MvPolynomial.eval a (ℓ j) = 0) =
        univ.filter (fun j : Fin m => (∑ i, coeff j i * a i) = rhs j) := by
      refine Finset.filter_congr fun j _ => ?_
      simp [ℓ, sub_eq_zero]
    have hge : t ≤ (univ.filter (fun j : Fin m => MvPolynomial.eval a (ℓ j) = 0)).card := by
      rw [heq_f]; exact hcov a ha0
    exact vanishesToOrder_mono hge (vanishesToOrder_prod_ge Finset.univ ℓ a)
  have hun : ¬ VanishesToOrder P 0 1 := by
    intro h0
    have hev0 := h0 0 (by simp)
    rw [mvHasseDeriv_zero_order] at hev0
    have hevP : MvPolynomial.eval (0 : Fin n → F) P = ∏ j : Fin m, (-rhs j) := by
      simp [P, ℓ]
    rw [hevP] at hev0
    exact (Finset.prod_ne_zero_iff.mpr fun j _ => neg_ne_zero.mpr (hzero j)) hev0
  have hlb := ballSerra_punctured_grid_totalDegree (fun _ : Fin n => (Finset.univ : Finset F))
    (fun _ : Fin n => ({0} : Finset F)) (fun _ => Finset.subset_univ _)
    (u := 0) (fun _ => Finset.mem_singleton_self 0) (by omega : 0 < t) hvan
    (vanishesToOrder_zero P 0) hun ⟨0, hn⟩
  simp only [Finset.card_univ, Finset.card_singleton, Finset.sum_const, Fintype.card_fin,
    smul_eq_mul, tsub_zero, add_zero] at hlb
  have hlhs : (n + t - 1) * (Fintype.card F - 1) =
      n * (Fintype.card F - 1) + (t - 1) * (Fintype.card F - 1) := by
    rw [← add_mul]
    congr 1
    omega
  omega

/-- Exact tightness of the punctured-origin hyperplane `t`-cover bound at `t = 1` and `t = 2`
for `1 ≤ n`, with genuine affine hyperplanes (`coeff j ≠ 0`) that are pairwise distinct as subsets
of `F^n` (for `2 ≤ n` at `t = 2`). -/
theorem exists_tight_punctured_hyperplane_cover_one_and_two (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] {n : ℕ} (hn : 1 ≤ n) :
    (∃ (coeff : Fin (n * (Fintype.card F - 1)) → Fin n → F)
       (rhs : Fin (n * (Fintype.card F - 1)) → F),
      Function.Injective (fun j => {x : Fin n → F | (∑ i, coeff j i * x i) = rhs j}) ∧
      (∀ j, coeff j ≠ 0) ∧
      (∀ j, rhs j ≠ 0) ∧
      ∀ x : Fin n → F, x ≠ 0 → 1 ≤ (univ.filter fun j => (∑ i, coeff j i * x i) = rhs j).card) ∧
    (∃ (coeff : Fin ((n + 1) * (Fintype.card F - 1)) → Fin n → F)
       (rhs : Fin ((n + 1) * (Fintype.card F - 1)) → F),
      (2 ≤ n → Function.Injective (fun j => {x : Fin n → F | (∑ i, coeff j i * x i) = rhs j})) ∧
      (∀ j, coeff j ≠ 0) ∧
      (∀ j, rhs j ≠ 0) ∧
      ∀ x : Fin n → F, x ≠ 0 → 2 ≤ (univ.filter fun j => (∑ i, coeff j i * x i) = rhs j).card) := by
  let nz : Finset F := Finset.univ.erase 0
  have hnz_card : Fintype.card {c : F // c ∈ nz} = Fintype.card F - 1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
  let eNZ : Fin (Fintype.card F - 1) ≃ {c : F // c ∈ nz} :=
    (Fintype.equivFinOfCardEq hnz_card).symm
  have heNZ_ne : ∀ c : Fin (Fintype.card F - 1), (eNZ c).val ≠ 0 := fun c =>
    (Finset.mem_erase.mp (eNZ c).property).left
  have hcoord_sum : ∀ (i : Fin n) (x : Fin n → F),
      (∑ k : Fin n, (Pi.single i (1 : F) : Fin n → F) k * x k) = x i := fun i x => by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hne; simp [Pi.single_eq_of_ne hne]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  have hcoord_eq : ∀ {i₁ i₂ : Fin n} {c₁ c₂ : F}, c₂ ≠ 0 →
      ({x : Fin n → F | x i₁ = c₁} = {x : Fin n → F | x i₂ = c₂}) →
      i₁ = i₂ ∧ c₁ = c₂ := by
    intro i₁ i₂ c₁ c₂ hc₂ hset
    have hiff : ∀ x : Fin n → F, x i₁ = c₁ ↔ x i₂ = c₂ := fun x => Set.ext_iff.mp hset x
    have h1 := (hiff (Pi.single i₁ c₁)).mp (by simp)
    have hi : i₁ = i₂ := by
      by_contra hne
      rw [Pi.single_eq_of_ne (Ne.symm hne)] at h1
      exact hc₂ h1.symm
    subst hi
    rw [Pi.single_eq_same] at h1
    exact ⟨rfl, h1⟩
  have hsingle_ne : ∀ i : Fin n, (Pi.single i (1 : F) : Fin n → F) ≠ 0 := fun i h =>
    (one_ne_zero : (1 : F) ≠ 0) (by simpa using congrFun h i)
  refine ⟨?_, ?_⟩
  · let e₁ : Fin n × Fin (Fintype.card F - 1) ≃ Fin (n * (Fintype.card F - 1)) := finProdFinEquiv
    let coeff₁ : Fin (n * (Fintype.card F - 1)) → Fin n → F :=
      fun j => Pi.single (e₁.symm j).fst (1 : F)
    let rhs₁ : Fin (n * (Fintype.card F - 1)) → F := fun j => (eNZ (e₁.symm j).snd).val
    refine ⟨coeff₁, rhs₁, ?_, fun j => hsingle_ne _, fun j => heNZ_ne _, ?_⟩
    · intro j₁ j₂ hset
      have hset' : {x : Fin n → F | x (e₁.symm j₁).fst = rhs₁ j₁} =
          {x : Fin n → F | x (e₁.symm j₂).fst = rhs₁ j₂} := by
        ext x
        have hx := Set.ext_iff.mp hset x
        simpa only [Set.mem_ofPred_eq, coeff₁, hcoord_sum] using hx
      obtain ⟨hfst, hr⟩ := hcoord_eq (heNZ_ne (e₁.symm j₂).snd) hset'
      have hsnd : (e₁.symm j₁).snd = (e₁.symm j₂).snd := eNZ.injective (Subtype.ext hr)
      exact e₁.symm.injective (Prod.ext hfst hsnd)
    · intro x hx
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
      let c₀ : Fin (Fintype.card F - 1) :=
        eNZ.symm ⟨x i₀, Finset.mem_erase.mpr ⟨hi₀, Finset.mem_univ _⟩⟩
      let j₀ := e₁ (i₀, c₀)
      refine Finset.one_le_card.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simp only [coeff₁, rhs₁, j₀, e₁.symm_apply_apply, c₀, eNZ.apply_symm_apply, hcoord_sum]
  · let e₂ : Fin (n + 1) × Fin (Fintype.card F - 1) ≃ Fin ((n + 1) * (Fintype.card F - 1)) :=
      finProdFinEquiv
    let coeff₂ : Fin ((n + 1) * (Fintype.card F - 1)) → Fin n → F := fun j =>
      Fin.lastCases (fun _ => (1 : F)) (fun i => Pi.single i (1 : F)) (e₂.symm j).fst
    let rhs₂ : Fin ((n + 1) * (Fintype.card F - 1)) → F := fun j => (eNZ (e₂.symm j).snd).val
    refine ⟨coeff₂, rhs₂, ?_, ?_, fun j => heNZ_ne _, ?_⟩
    · intro hn2 j₁ j₂ hset
      have hsum_single : ∀ (i : Fin n) (c : F),
          ∑ k : Fin n, (Pi.single i c : Fin n → F) k = c := fun i c => by
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hne; simp [Pi.single_eq_of_ne hne]
        · intro hnot; exact absurd (Finset.mem_univ i) hnot
      have hne_coord_sum : ∀ (i : Fin n) (c₁ c₂ : F),
          {x : Fin n → F | x i = c₁} ≠ {x : Fin n → F | (∑ k : Fin n, x k) = c₂} := by
        intro i c₁ c₂ heq
        have hiff : ∀ x : Fin n → F, x i = c₁ ↔ (∑ k : Fin n, x k) = c₂ := fun x =>
          Set.ext_iff.mp heq x
        have hne_ex : ∃ i' : Fin n, i' ≠ i := by
          by_cases h0 : i = ⟨0, by omega⟩
          · exact ⟨⟨1, by omega⟩, fun h => by
              rw [h0] at h; exact absurd (congrArg Fin.val h) Nat.one_ne_zero⟩
          · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
        obtain ⟨i', hi'⟩ := hne_ex
        let x₁ : Fin n → F := Pi.single i c₁
        let x₂ : Fin n → F := Pi.single i c₁ + Pi.single i' (1 : F)
        have h1 := (hiff x₁).mp (by simp [x₁])
        have h2 := (hiff x₂).mp (by simp [x₂, Pi.single_eq_of_ne (Ne.symm hi')])
        have hsum1 : ∑ k : Fin n, x₁ k = c₁ := hsum_single i c₁
        have hsum2 : ∑ k : Fin n, x₂ k = c₁ + 1 := by
          simp only [x₂, Pi.add_apply, Finset.sum_add_distrib, hsum_single]
        rw [hsum1] at h1
        rw [hsum2] at h2
        have h10 : (1 : F) = 0 := by
          have : c₁ + 1 = c₁ + 0 := by rw [h2, h1, add_zero]
          exact add_left_cancel this
        exact one_ne_zero h10
      let H : Fin (n + 1) → F → Set (Fin n → F) := fun a c =>
        Fin.lastCases {x : Fin n → F | (∑ k : Fin n, x k) = c}
          (fun i => {x : Fin n → F | x i = c}) a
      have hset_eq : ∀ (a : Fin (n + 1)) (c : F),
          {x : Fin n → F |
            (∑ k : Fin n,
              (Fin.lastCases (fun _ => (1 : F)) (fun i => Pi.single i (1 : F)) a : Fin n → F) k *
                x k) = c} = H a c := fun a c => by
        refine Fin.lastCases ?_ (fun i => ?_) a
        · simp [H, Fin.lastCases_last]
        · ext x; simp [H, Fin.lastCases_castSucc, hcoord_sum]
      have hset' : H (e₂.symm j₁).fst (rhs₂ j₁) = H (e₂.symm j₂).fst (rhs₂ j₂) := by
        rw [← hset_eq, ← hset_eq]
        exact hset
      have hpair : (e₂.symm j₁).fst = (e₂.symm j₂).fst ∧ rhs₂ j₁ = rhs₂ j₂ := by
        generalize ha : (e₂.symm j₁).fst = a at hset' ⊢
        generalize hb : (e₂.symm j₂).fst = b at hset' ⊢
        by_cases ha_last : a = Fin.last n
        · subst ha_last
          by_cases hb_last : b = Fin.last n
          · subst hb_last
            simp only [H, Fin.lastCases_last] at hset'
            have hiff := Set.ext_iff.mp hset' (Pi.single (⟨0, by omega⟩ : Fin n) (rhs₂ j₁))
            have hsum_s : ∑ k : Fin n,
                (Pi.single (⟨0, by omega⟩ : Fin n) (rhs₂ j₁) : Fin n → F) k = rhs₂ j₁ :=
              hsum_single ⟨0, by omega⟩ (rhs₂ j₁)
            simp only [Set.mem_ofPred_eq, hsum_s, true_iff] at hiff
            exact ⟨rfl, hiff⟩
          · obtain ⟨i₂, rfl⟩ := Fin.exists_castSucc_eq.mpr hb_last
            simp only [H, Fin.lastCases_last, Fin.lastCases_castSucc] at hset'
            exact absurd hset'.symm (hne_coord_sum i₂ _ _)
        · obtain ⟨i₁, rfl⟩ := Fin.exists_castSucc_eq.mpr ha_last
          by_cases hb_last : b = Fin.last n
          · subst hb_last
            simp only [H, Fin.lastCases_last, Fin.lastCases_castSucc] at hset'
            exact absurd hset' (hne_coord_sum i₁ _ _)
          · obtain ⟨i₂, rfl⟩ := Fin.exists_castSucc_eq.mpr hb_last
            simp only [H, Fin.lastCases_castSucc] at hset'
            obtain ⟨hi, hr⟩ := hcoord_eq (heNZ_ne (e₂.symm j₂).snd) hset'
            exact ⟨congrArg Fin.castSucc hi, hr⟩
      have hsnd : (e₂.symm j₁).snd = (e₂.symm j₂).snd := eNZ.injective (Subtype.ext hpair.right)
      exact e₂.symm.injective (Prod.ext hpair.left hsnd)
    · intro j
      dsimp only [coeff₂]
      refine Fin.lastCases ?_ (fun i => ?_) (e₂.symm j).fst
      · intro h
        exact (one_ne_zero : (1 : F) ≠ 0) (by simpa [Fin.lastCases_last] using congrFun h ⟨0, hn⟩)
      · rw [Fin.lastCases_castSucc]
        exact hsingle_ne i
    · intro x hx
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
      let mkIdx : ∀ (i : Fin n), x i ≠ 0 → Fin ((n + 1) * (Fintype.card F - 1)) := fun i hi =>
        e₂ (i.castSucc, eNZ.symm ⟨x i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩⟩)
      have hmem_coord : ∀ (i : Fin n) (hi : x i ≠ 0),
          mkIdx i hi ∈ univ.filter fun j => (∑ k, coeff₂ j k * x k) = rhs₂ j := by
        intro i hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [coeff₂, rhs₂, mkIdx, e₂.symm_apply_apply, Fin.lastCases_castSucc,
          eNZ.apply_symm_apply, hcoord_sum]
      let c₀ : Fin (Fintype.card F - 1) :=
        eNZ.symm ⟨x i₀, Finset.mem_erase.mpr ⟨hi₀, Finset.mem_univ _⟩⟩
      let j₀ := mkIdx i₀ hi₀
      have hj₀_mem := hmem_coord i₀ hi₀
      have hcard_two : ∀ j₁, j₁ ∈ (univ.filter fun j => (∑ i, coeff₂ j i * x i) = rhs₂ j) →
          j₀ ≠ j₁ → 2 ≤ (univ.filter fun j => (∑ i, coeff₂ j i * x i) = rhs₂ j).card := by
        intro j₁ hj₁_mem hne
        have hsub : ({j₀, j₁} : Finset _) ⊆
            univ.filter fun j => (∑ i, coeff₂ j i * x i) = rhs₂ j := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl
          · exact hj₀_mem
          · exact hj₁_mem
        calc 2 = ({j₀, j₁} : Finset _).card := (Finset.card_pair hne).symm
          _ ≤ _ := Finset.card_le_card hsub
      by_cases hex2 : ∃ i₁ : Fin n, i₁ ≠ i₀ ∧ x i₁ ≠ 0
      · obtain ⟨i₁, hi₁_ne, hi₁⟩ := hex2
        let j₁ := mkIdx i₁ hi₁
        have hne : j₀ ≠ j₁ := fun h => by
          have := congrArg Prod.fst (e₂.injective h)
          exact hi₁_ne (Fin.castSucc_injective n this).symm
        exact hcard_two j₁ (hmem_coord i₁ hi₁) hne
      · push Not at hex2
        have hsum_x : ∑ i : Fin n, x i = x i₀ := by
          rw [Finset.sum_eq_single i₀]
          · intro i _ hne; exact hex2 i hne
          · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
        let j₁ := e₂ (Fin.last n, c₀)
        have hj₁_mem : j₁ ∈ univ.filter fun j => (∑ i, coeff₂ j i * x i) = rhs₂ j := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [coeff₂, rhs₂, j₁, e₂.symm_apply_apply, Fin.lastCases_last, one_mul,
            c₀, eNZ.apply_symm_apply, hsum_x]
        have hne : j₀ ≠ j₁ := fun h => by
          have := congrArg Prod.fst (e₂.injective h)
          exact Fin.castSucc_ne_last i₀ this
        exact hcard_two j₁ hj₁_mem hne

/-- Brouwer–Schrijver (1978) and Bruen (1992) point-set `t`-fold `AG(n, q)` affine blocking-set
lower bound: any `B : Finset (Fin n → F)` meeting every affine hyperplane
`{x | ∑ i, a i * x i = b}` (`a ≠ 0`) in at least `t` points satisfies
`(n + t - 1) * (Fintype.card F - 1) + 1 ≤ B.card`. -/
theorem bruen_brouwerSchrijver_blocking_set {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) (B : Finset (Fin n → F))
    (hblock : ∀ (a : Fin n → F) (b : F), a ≠ 0 →
      t ≤ (B.filter fun x => (∑ i, a i * x i) = b).card) :
    (n + t - 1) * (Fintype.card F - 1) + 1 ≤ B.card := by
  have ha0 : (Pi.single (⟨0, hn⟩ : Fin n) (1 : F) : Fin n → F) ≠ 0 := fun h => by
    have h1 := congrFun h ⟨0, hn⟩
    simp only [Pi.single_eq_same, Pi.zero_apply] at h1
    exact one_ne_zero h1
  have hB_ne : B.Nonempty := by
    have hpos : 0 < (B.filter fun x =>
        (∑ i, Pi.single (⟨0, hn⟩ : Fin n) (1 : F) i * x i) = 0).card :=
      lt_of_lt_of_le (by omega : 0 < t) (hblock _ 0 ha0)
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hpos
    exact ⟨x₀, (Finset.mem_filter.mp hx₀).left⟩
  obtain ⟨x₀, hx₀⟩ := hB_ne
  let B' : Finset (Fin n → F) := (B.erase x₀).image (fun x => x - x₀)
  have hB'_card : B'.card = B.card - 1 := by
    rw [Finset.card_image_of_injective _ sub_left_injective,
      Finset.card_erase_of_mem hx₀]
  have hB_pos : 1 ≤ B.card := Finset.one_le_card.mpr ⟨x₀, hx₀⟩
  let e : Fin B'.card ≃ {y : Fin n → F // y ∈ B'} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe B')).symm
  let coeff : Fin B'.card → Fin n → F := fun j => (e j).val
  let rhs : Fin B'.card → F := fun _ => (1 : F)
  have hcov : ∀ a : Fin n → F, a ≠ 0 →
      t ≤ (univ.filter fun j : Fin B'.card => (∑ i, coeff j i * a i) = rhs j).card := by
    intro a ha
    let b : F := (∑ i : Fin n, a i * x₀ i) + 1
    have hS_ge : t ≤ (B.filter fun x => (∑ i, a i * x i) = b).card := hblock a b ha
    have hle : (B.filter fun x => (∑ i, a i * x i) = b).card ≤
        (univ.filter fun j : Fin B'.card => (∑ i, coeff j i * a i) = rhs j).card := by
      have hsub : (B.filter fun x => (∑ i, a i * x i) = b).image (fun x => x - x₀) ⊆
          B'.filter fun y => (∑ i, y i * a i) = 1 := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨hxB, hxeq⟩ := Finset.mem_filter.mp hx
        have hne : x ≠ x₀ := by
          rintro rfl
          have h10 : (0 : F) = 1 :=
            add_left_cancel (by rw [add_zero]; exact hxeq)
          exact zero_ne_one h10
        refine Finset.mem_filter.mpr
          ⟨Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hne, hxB⟩), ?_⟩
        have hsum : (∑ i : Fin n, (x - x₀) i * a i) =
            (∑ i : Fin n, a i * x i) - (∑ i : Fin n, a i * x₀ i) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Pi.sub_apply]
          ring
        rw [hsum, hxeq]
        dsimp only [b]
        ring
      have hbij : (B'.filter fun y => (∑ i, y i * a i) = 1).card =
          (univ.filter fun j : Fin B'.card => (∑ i, coeff j i * a i) = rhs j).card := by
        refine Finset.card_bij (fun y hy => e.symm ⟨y, (Finset.mem_filter.mp hy).left⟩) ?_ ?_ ?_
        · intro y hy
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [coeff, rhs, e.apply_symm_apply, (Finset.mem_filter.mp hy).right]
        · intro y₁ _ y₂ _ heq
          exact congrArg Subtype.val (e.symm.injective heq)
        · intro j hj
          refine ⟨(e j).val,
            Finset.mem_filter.mpr ⟨(e j).property, (Finset.mem_filter.mp hj).right⟩, ?_⟩
          exact e.symm_apply_apply j
      calc (B.filter fun x => (∑ i, a i * x i) = b).card
          = ((B.filter fun x => (∑ i, a i * x i) = b).image (fun x => x - x₀)).card :=
            (Finset.card_image_of_injective _ sub_left_injective).symm
        _ ≤ (B'.filter fun y => (∑ i, y i * a i) = 1).card := Finset.card_le_card hsub
        _ = (univ.filter fun j : Fin B'.card => (∑ i, coeff j i * a i) = rhs j).card := hbij
    exact hS_ge.trans hle
  have hlb := bruen_punctured_hyperplane_cover hn ht coeff rhs (fun _ => one_ne_zero) hcov
  omega

/-- Exact tightness of the Brouwer–Schrijver (1978) `t = 1` point-set `AG(n, q)` affine
blocking-set bound: the union of the `n` coordinate axes has cardinality `n * (q - 1) + 1`
and meets every affine hyperplane `{x | ∑ i, a i * x i = b}` (`a ≠ 0`). -/
theorem exists_tight_brouwerSchrijver_blocking_set (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (n : ℕ) :
    ∃ B : Finset (Fin n → F),
      B.card = n * (Fintype.card F - 1) + 1 ∧
      ∀ (a : Fin n → F) (b : F), a ≠ 0 →
        1 ≤ (B.filter fun x => (∑ i, a i * x i) = b).card := by
  let nz : Finset F := Finset.univ.erase 0
  let axis : Fin n → Finset (Fin n → F) := fun i => nz.image (fun c => Pi.single i c)
  let axes : Finset (Fin n → F) := Finset.univ.biUnion axis
  let B : Finset (Fin n → F) := insert (0 : Fin n → F) axes
  have haxis_card : ∀ i : Fin n, (axis i).card = Fintype.card F - 1 := fun i => by
    rw [Finset.card_image_of_injective _ (Pi.single_injective i),
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
  have hdisj : Set.PairwiseDisjoint (Set.univ : Set (Fin n)) axis := by
    intro i₁ _ i₂ _ hne
    refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => ?_
    obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨c₂, _, heq⟩ := Finset.mem_image.mp hx₂
    have h1 := congrFun heq i₁
    rw [Pi.single_eq_of_ne hne, Pi.single_eq_same] at h1
    exact (Finset.mem_erase.mp hc₁).left h1.symm
  have h0_notMem : (0 : Fin n → F) ∉ axes := by
    intro h0
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h0
    obtain ⟨c, hc, heq⟩ := Finset.mem_image.mp hi
    have h1 := congrFun heq i
    simp only [Pi.single_eq_same, Pi.zero_apply] at h1
    exact (Finset.mem_erase.mp hc).left h1
  have hB_card : B.card = n * (Fintype.card F - 1) + 1 := by
    rw [Finset.card_insert_of_notMem h0_notMem,
      Finset.card_biUnion (fun i _ j _ h => hdisj trivial trivial h)]
    simp only [haxis_card, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  refine ⟨B, hB_card, ?_⟩
  intro a b ha
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp ha
  let c : F := b / a i₀
  let x : Fin n → F := Pi.single i₀ c
  have hxB : x ∈ B := by
    by_cases hc : c = 0
    · have hx0 : x = 0 := by simp [x, hc]
      rw [hx0]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨c, Finset.mem_erase.mpr ⟨hc, Finset.mem_univ _⟩, rfl⟩⟩)
  refine Finset.one_le_card.mpr ⟨x, Finset.mem_filter.mpr ⟨hxB, ?_⟩⟩
  rw [Finset.sum_eq_single i₀]
  · simp [x, c, mul_div_cancel₀ _ hi₀]
  · intro i _ hne; simp [x, Pi.single_eq_of_ne hne]
  · intro hnot; exact absurd (Finset.mem_univ i₀) hnot

end Cslib.CombinatorialNullstellensatz
