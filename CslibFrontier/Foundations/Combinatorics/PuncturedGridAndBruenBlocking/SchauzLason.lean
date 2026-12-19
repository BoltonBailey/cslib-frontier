/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Kakeya.MultiplicityMethod.Multiplicity
public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Pi

import CslibFrontier.Foundations.Combinatorics.Additive.CombinatorialNullstellensatzDysonAndRegularSubgraph.GridNullstellensatz
import CslibFrontier.Foundations.Combinatorics.PuncturedGridAndBruenBlocking.Internal
import Mathlib.Tactic.FieldSimp

/-!
# Product Vanishing Order and Denominator-Cleared Schauz–Lasoń Grid Formula

Over any commutative semiring, `vanishesToOrder_prod_ge` lower-bounds the Hasse vanishing order
of a finite product by the number of factors vanishing at the point. Over any integral domain,
`coeff_mul_prod_diff_eq_sum_grid` clears denominators in the support-maximal Schauz–Lasoń
multivariate Lagrange grid formula (Schauz 2008, Theorem 3.2; Lasoń 2010, Theorem 3).

## Main results

* `Cslib.CombinatorialNullstellensatz.vanishesToOrder_prod_ge`: Hasse vanishing order of a finite
  product.
* `Cslib.CombinatorialNullstellensatz.coeff_mul_prod_diff_eq_sum_grid`: denominator-cleared
  Schauz–Lasoń grid coefficient formula under support-maximality (Schauz 2008, Theorem 3.2;
  Lasoń 2010, Theorem 3).
-/

public section

namespace Cslib.CombinatorialNullstellensatz

open Cslib.Combinatorics.Kakeya Finset MvPolynomial
open Cslib.CombinatorialNullstellensatz.Internal
open scoped BigOperators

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
    · rw [ite_eq_left hfj, Finset.card_insert_of_notMem (fun h => hj (Finset.mem_filter.mp h).1),
        add_comm]
      exact vanishesToOrder_mul (vanishesToOrder_one_of_eval_eq_zero hfj) ih
    · rw [ite_eq_right hfj]
      simpa only [zero_add] using vanishesToOrder_mul (vanishesToOrder_zero (f j) a) ih

private theorem prod_pairs_ne_eq_mul {R : Type*} [CommRing R] [DecidableEq R]
    (T : Finset R) {x : R} (hx : x ∈ T) :
    ∏ p ∈ (T ×ˢ T).filter (fun p => p.fst ≠ p.snd), (p.fst - p.snd) =
      (∏ b ∈ T.erase x, (x - b)) *
        ∏ p ∈ (T ×ˢ T).filter (fun p => p.fst ≠ p.snd ∧ p.fst ≠ x), (p.fst - p.snd) := by
  let A := (T ×ˢ T).filter (fun p => p.fst ≠ p.snd)
  rw [← Finset.prod_filter_mul_prod_filter_not A (fun p => p.fst = x)]
  have hA₁ : A.filter (fun p => p.fst = x) = (T.erase x).image (fun b => (x, b)) := by
    ext ⟨u, v⟩
    simp only [A, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨⟨⟨_, hv⟩, hne⟩, rfl⟩
      exact ⟨v, ⟨hne.symm, hv⟩, rfl⟩
    · rintro ⟨b, ⟨hne, hb⟩, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      exact ⟨⟨⟨hx, hb⟩, hne.symm⟩, rfl⟩
  have hA₂ : A.filter (fun p => ¬ p.fst = x) =
      (T ×ˢ T).filter (fun p => p.fst ≠ p.snd ∧ p.fst ≠ x) := by
    ext p
    simp only [A, Finset.mem_filter]
    tauto
  rw [hA₁, hA₂, Finset.prod_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]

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
  have hmax' : ∀ m ∈ (MvPolynomial.map φ f).support,
      (∀ i : Fin n, t i ≤ m i) → m = Finsupp.equivFunOnFinite.symm t := by
    intro m hm hle
    refine hmax m (MvPolynomial.mem_support_iff.mpr fun h0 => ?_) hle
    exact MvPolynomial.mem_support_iff.mp hm (by rw [MvPolynomial.coeff_map, h0, map_zero])
  have hlag := Cslib.Combinatorics.CombinatorialNullstellensatz.schauz_lason_grid_coeff
    (MvPolynomial.map φ f) (Finsupp.equivFunOnFinite.symm t) S'
    (fun m hm hle => hmax' m hm fun i => hle i)
    (fun i => by
      rw [Finset.card_image_of_injective _ hφ, hcard i]
      rfl)
  rw [MvPolynomial.coeff_map] at hlag
  rw [map_mul, hlag, Finset.sum_mul, map_sum]
  symm
  refine Finset.sum_bij (fun a _ => φ ∘ a)
    (fun a ha => Fintype.mem_piFinset.mpr fun i =>
      Finset.mem_image_of_mem φ (Fintype.mem_piFinset.mp ha i))
    (fun _ _ _ _ heq => funext fun i => hφ (congrFun heq i))
    (fun a' ha' => by
      choose a ha_mem ha_eq using fun i => Finset.mem_image.mp (Fintype.mem_piFinset.mp ha' i)
      exact ⟨a, Fintype.mem_piFinset.mpr ha_mem, funext ha_eq⟩)
    fun a ha => ?_
  have hha := Fintype.mem_piFinset.mp ha
  have hD_fac : (∏ i : Fin n, ∏ p ∈ (S i ×ˢ S i).filter (fun p => p.fst ≠ p.snd), (p.fst - p.snd)) =
      (∏ i : Fin n, ∏ b ∈ (S i).erase (a i), (a i - b)) *
      (∏ i : Fin n, ∏ p ∈ (S i ×ˢ S i).filter (fun p => p.fst ≠ p.snd ∧ p.fst ≠ a i),
        (p.fst - p.snd)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => prod_pairs_ne_eq_mul (S i) (hha i)
  have hdenom_map :
      φ (∏ i : Fin n, ∏ b ∈ (S i).erase (a i), (a i - b)) =
        ∏ i : Fin n, ∏ b ∈ (S' i).erase (φ (a i)), (φ (a i) - b) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_prod, ← Finset.image_erase hφ, Finset.prod_image (fun _ _ _ _ h => hφ h)]
    exact Finset.prod_congr rfl fun b _ => map_sub φ (a i) b
  have hdenom_ne : (∏ i : Fin n, ∏ b ∈ (S' i).erase (φ (a i)), (φ (a i) - b)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun b hb =>
      sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hb).1)
  rw [hD_fac, map_mul, map_mul, hdenom_map, ← MvPolynomial.map_eval φ a f]
  simp only [Function.comp_apply]
  field_simp [hdenom_ne]

end Cslib.CombinatorialNullstellensatz
