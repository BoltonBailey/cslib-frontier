/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.PerfectHashFamily.Basic
public import CslibFrontier.Foundations.Data.MvPolynomial.SplitRank
import CslibFrontier.Foundations.Data.MvPolynomial.InitialMonomial
import CslibFrontier.Foundations.Data.MvPolynomial.SubstituteOne
import CslibFrontier.Foundations.Data.MvPolynomial.TranslatedMonomial
import CslibFrontier.Foundations.Data.Nat.Radix.Unique
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount
import CslibFrontier.Tactic.NatDegree
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.MvPolynomial.Tower

/-!
# Concentrating points and explicit sets of concentrating shifts

A point `γ` with coordinates in an `F`-algebra `R` is *concentrating* for `(k, w, δ)`
(`IsConcentrating F γ k w δ`) if no nonzero `R`-combination of `w` shifted polynomials in `k`
variables of individual degree at most `δ` has all its monomials divisible by all `k` variables.
Shifting any nonzero polynomial of individual degree at most `δ` and split rank at most `w` across
every `k`-subset of variables (`MvPolynomial.SplitRankLE`) by a concentrating point produces a
monomial with fewer than `k` variables (`exists_mem_support_shift_card_lt_of_isConcentrating`).

This module develops both the general bounded-degree construction and the multilinear
specialization:

1. **Monomial-coordinate criterion (`eq_zero_of_scale_X_pow_vanishing`):** an initial-monomial
   count shows that scaling variables by powers of `τ` with exponents separating degree-`δ`
   monomials is concentrating for `w < 2 ^ k`, avoiding rank condensers.
2. **Characteristic-free multilinear shift (`exists_mem_support_shift_card_lt`):** a direct
   characteristic-free criterion for multilinear polynomials shifted by a point whose subset
   products are linearly independent over `F`.
3. **Explicit bounded-degree shifts (`seedPoint`, `boundedDegreeShifts`):** over a field of
   characteristic zero, interpolating monomial-coordinate points along a perfect hash family `P`
   via Lagrange basis polynomials produces a concentrating point over `F[τ][s]`
   (`isConcentrating_seedPoint`), and evaluating on a grid gives `boundedDegreeShifts F δ P` of at
   most `(n δ |P| + 1) (n δ (δ + 1) ^ k + 1)` points (`exists_mem_boundedDegreeShifts`,
   `card_boundedDegreeShifts_le`).
4. **Multilinear specialization (`concentratingShifts`):** setting `δ = 1` gives
   `concentratingShifts F P` (`exists_mem_concentratingShifts`, `card_concentratingShifts_le`) and,
   with `Cslib.perfectHashFamily`, a set of size polynomial in `n` and `w`
   (`exists_mem_concentratingShifts_perfectHashFamily`,
   `card_concentratingShifts_perfectHashFamily_le`).

The monomial-coordinate and Lagrange-grid proofs are original to this library; the resulting shift
statements match [ForbesSaptharishiShpilka2014, Theorem 4.1, Lemma 4.4] and
[Shpilka2026, Theorem 2.3 and Corollary 2.4].

## Main definitions

* `IsConcentrating`: the concentrating-point predicate for `(k, w, δ)`.
* `seedPoint`: the concentrating point over `F[τ][s]` built from a perfect hash family.
* `boundedDegreeShifts`: the explicit shift set for individual degree at most `δ`.
* `concentratingShifts`: the multilinear (`δ = 1`) shift set.

## Main results

* `eq_zero_of_scale_X_pow_vanishing`: initial-monomial vanishing criterion for monomial scalings.
* `exists_mem_support_shift_card_lt_of_isConcentrating`: shifting by a concentrating point yields
  a monomial with fewer than `k` variables.
* `exists_mem_support_shift_card_lt`: characteristic-free multilinear concentration under linearly
  independent subset products.
* `isConcentrating_seedPoint`, `exists_mem_boundedDegreeShifts`, `card_boundedDegreeShifts_le`:
  explicit concentrating shifts for bounded individual degree.
* `exists_mem_concentratingShifts`, `card_concentratingShifts_le`,
  `exists_mem_concentratingShifts_perfectHashFamily`,
  `card_concentratingShifts_perfectHashFamily_le`: explicit multilinear concentrating shifts.

## References

* [M. A. Forbes, R. Saptharishi, A. Shpilka, *Pseudorandomness for multilinear read-once
  algebraic branching programs, in any order*][ForbesSaptharishiShpilka2014]
* [A. Shpilka, *Polynomial-size hitting sets for multilinear any-order read-once algebraic
  branching programs and for set-multilinear depth-3 circuits with constant-size variable
  sets*][Shpilka2026], Theorem 2.3 and Corollary 2.4 (unrefereed preprint)
-/

/-! ## Concentrating points -/

@[expose] public section

namespace Cslib.Circuits.Arithmetic

open MvPolynomial

variable {σ R : Type*} (F : Type*) [Field F] [CommRing R] [Algebra F R]

/-- For every set `Y` of `k` variables and polynomials `p i` in the variables of `Y`, a nonzero
combination `∑ i, ρ i • (p i) (X + γ)` of individual degree at most `δ` has a monomial that
misses a variable of `Y`. -/
def IsConcentrating (γ : σ → R) (k w δ : ℕ) : Prop :=
  ∀ Y : Finset σ, Y.card = k → ∀ p : Fin w → MvPolynomial σ F,
    (∀ i, p i ∈ supported F (Y : Set σ)) → ∀ ρ : Fin w → R,
      ∑ i, C (ρ i) * shift γ (p i) ≠ 0 →
        (∀ j, (∑ i, C (ρ i) * shift γ (p i)).degreeOf j ≤ δ) →
          ∃ m ∈ (∑ i, C (ρ i) * shift γ (p i)).support, ∃ j ∈ Y, m j = 0

end Cslib.Circuits.Arithmetic

end

/-! ## Monomial-coordinate concentration via initial monomials -/

public section

namespace Cslib.Circuits.Arithmetic

open Finset MvPolynomial

open scoped Polynomial

variable {σ R : Type*} [CommSemiring R]

/-- The coefficients of a polynomial after scaling each variable `X v` by `c v`. -/
private theorem coeff_aeval_C_mul_X (c : σ → R) (p : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (aeval (fun v => C (c v) * X v) p).coeff m = p.coeff m * m.prod fun v e => c v ^ e := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial m' a =>
    have h : aeval (fun v => C (c v) * X v) (monomial m' a) =
        monomial m' (a * m'.prod fun v e => c v ^ e) := by
      rw [aeval_monomial, algebraMap_eq, monomial_eq (a := a * _), C_mul, mul_assoc]
      simp only [mul_pow, Finsupp.prod_mul, map_finsuppProd, C_pow]
    rw [h, coeff_monomial, coeff_monomial]
    split_ifs with hm
    · rw [hm]
    · rw [zero_mul]
  | add p q hp hq =>
    rw [map_add]
    exact (congrArg₂ (· + ·) hp hq).trans (add_mul _ _ _).symm

/-- **Points with monomial coordinates are concentrating.** Let `w < 2 ^ k`, let `Y` be a set of
`k` variables, and let the weights `E` separate the exponent vectors on `Y` with entries at most
`δ`. Let `H = ∑ i, ρ i • p i` be a combination, with coefficients in `F[τ]`, of `w` polynomials
over `F` in the variables of `Y`, of individual degree at most `δ`. If the scaled polynomial
`H (τ ^ E v • X v)` becomes zero under each substitution `X j ↦ 1`, `j ∈ Y`, then `H = 0`. -/
theorem eq_zero_of_scale_X_pow_vanishing {σ F : Type*} [DecidableEq σ] [Field F] {Y : Finset σ}
    {k w δ : ℕ} (hY : Y.card = k) (hw : w < 2 ^ k) {E : σ → ℕ}
    (hE : Set.InjOn (fun b : σ →₀ ℕ => ∑ j ∈ Y, b j * E j)
      {b | (b.support : Set σ) ⊆ Y ∧ ∀ j, b j ≤ δ})
    {p : Fin w → MvPolynomial σ F} (hp : ∀ i, p i ∈ supported F (Y : Set σ)) (ρ : Fin w → F[X])
    (hdeg : ∀ j, (∑ i, C (ρ i) * map (algebraMap F F[X]) (p i)).degreeOf j ≤ δ)
    (hvan : ∀ j ∈ Y, aeval (Function.update (X : σ → MvPolynomial σ F[X]) j 1)
      (aeval (fun v => C ((Polynomial.X : F[X]) ^ E v) * X v)
        (∑ i, C (ρ i) * map (algebraMap F F[X]) (p i))) = 0) :
    ∑ i, C (ρ i) * map (algebraMap F F[X]) (p i) = 0 := by
  set H : MvPolynomial σ F[X] := ∑ i, C (ρ i) * map (algebraMap F F[X]) (p i) with hH
  set Ht : MvPolynomial σ F[X] := aeval (fun v => C ((Polynomial.X : F[X]) ^ E v) * X v) H with hHt
  set s : (σ →₀ ℕ) → ℕ := fun b => ∑ j ∈ Y, b j * E j with hs
  by_contra hH0
  -- the monomials of `H` are exponent vectors on `Y` with entries at most `δ`
  have hmem : ∀ m ∈ H.support, m ∈ {b : σ →₀ ℕ | (b.support : Set σ) ⊆ Y ∧ ∀ j, b j ≤ δ} := by
    have hsup : H ∈ supported F[X] (Y : Set σ) := sum_mem fun i _ =>
      mul_mem (Subalgebra.algebraMap_mem _ _)
        (mem_supported.2 ((coe_subset.2 (vars_map _ _)).trans (mem_supported.1 (hp i))))
    exact fun m hm =>
      ⟨fun j hj => mem_supported.1 hsup ((mem_vars_iff_mem_support j).2 ⟨m, hm, hj⟩),
      fun j => (monomial_le_degreeOf j hm).trans (hdeg j)⟩
  have hcoeff : ∀ m, Ht.coeff m = H.coeff m * Polynomial.X ^ s m := fun m => by
    rw [hHt, coeff_aeval_C_mul_X]
    by_cases hm : m ∈ H.support
    · congr 1
      simp only [Finsupp.prod, ← pow_mul, prod_pow_eq_pow_sum, hs]
      congr 1
      refine (sum_subset (coe_subset.1 (hmem m hm).1) fun j _ hj => ?_).trans
        (sum_congr rfl fun j _ => mul_comm _ _)
      rw [Finsupp.notMem_support_iff.1 hj, mul_zero]
    · rw [notMem_support_iff.1 hm, zero_mul, zero_mul]
  have hcoeff' : ∀ m t, (Ht.coeff m).coeff (t + s m) = (H.coeff m).coeff t := fun m t => by
    rw [hcoeff, Polynomial.coeff_mul_X_pow]
  -- the least exponent `ν` of `τ` in `Ht`, and the coefficient `H0` of `τ ^ ν`
  have hex : ∃ n m, (Ht.coeff m).coeff n ≠ 0 := by
    obtain ⟨m, hm⟩ := support_nonempty.2 hH0
    have h0 : Ht.coeff m ≠ 0 := by
      rw [hcoeff]
      exact mul_ne_zero (mem_support_iff.1 hm) (pow_ne_zero _ Polynomial.X_ne_zero)
    exact ⟨_, m, Polynomial.leadingCoeff_ne_zero.2 h0⟩
  classical
  set ν := Nat.find hex with hν
  obtain ⟨m₀, hm₀⟩ := Nat.find_spec hex
  have hmin : ∀ m n, (Ht.coeff m).coeff n ≠ 0 → ν ≤ n := fun m n h => Nat.find_min' hex ⟨m, h⟩
  set H0 : MvPolynomial σ F := ∑ m ∈ Ht.support, monomial m ((Ht.coeff m).coeff ν) with hH0def
  have hH0c : ∀ m, H0.coeff m = (Ht.coeff m).coeff ν := fun m => by
    rw [hH0def, coeff_sum]
    simp only [coeff_monomial]
    rw [sum_ite_eq Ht.support m]
    split_ifs with hm
    · rfl
    · rw [notMem_support_iff.1 hm, Polynomial.coeff_zero]
  have hH0sub : H0.support ⊆ Ht.support := fun m hm => by
    rw [mem_support_iff, hH0c] at hm
    exact mem_support_iff.2 fun h => hm (by rw [h, Polynomial.coeff_zero])
  -- `H0` has at least `2 ^ k` monomials
  have hlow : 2 ^ k ≤ H0.support.card := by
    rw [← hY]
    refine two_pow_card_le_card_support (fun h => hm₀ (by rw [← hH0c, h]; rfl)) fun j hj => ?_
    ext m'
    rw [coeff_aeval_update_X_one hH0sub]
    simp_rw [hH0c]
    rw [← Polynomial.finsetSum_coeff, ← coeff_aeval_update_X_one subset_rfl, hvan j hj]
    rfl
  -- `H0` has at most `w` monomials: they are the initial monomials of the polynomials `v b`
  have hb : ∀ b ∈ H0.support, s b ≤ ν ∧ (H.coeff b).coeff (ν - s b) ≠ 0 := fun b hb => by
    rw [mem_support_iff, hH0c, hcoeff, Polynomial.coeff_mul_X_pow'] at hb
    exact ⟨by_contra fun h => hb (ite_eq_right h), fun h => hb (by rw [h, ite_self])⟩
  let v : H0.support → MvPolynomial σ F := fun b => ∑ i, (ρ i).coeff (ν - s b) • p i
  have hvc : ∀ b m, (v b).coeff m = (H.coeff m).coeff (ν - s b) := fun b m => by
    simp [v, hH, coeff_map, Polynomial.coeff_mul_C]
  have hsupp : ∀ m t, (H.coeff m).coeff t ≠ 0 → m ∈ H.support := fun m t h =>
    mem_support_iff.2 fun h0 => h (by rw [h0, Polynomial.coeff_zero])
  have hli : LinearIndependent F v :=
    linearIndependent_of_initial_monomial s Subtype.val_injective
      (fun b => by rw [hvc]; exact (hb b b.property).2) fun b m hm hne => by
        rw [mem_support_iff, hvc] at hm
        have h1 := hmin m _ (by rwa [hcoeff'])
        have h2 := (hb b b.property).1
        refine lt_of_le_of_ne (by omega) fun h => hne ?_
        exact (hE (hmem _ (hsupp _ _ (hb b b.property).2)) (hmem m (hsupp _ _ hm)) h).symm
  have := Module.Finite.span_of_finite F (Set.finite_range p)
  have hup : H0.support.card ≤ w :=
    calc H0.support.card = Module.finrank F (Submodule.span F (Set.range v)) := by
          rw [finrank_span_eq_card hli, Fintype.card_coe]
      _ ≤ Module.finrank F (Submodule.span F (Set.range p)) :=
          Submodule.finrank_mono (Submodule.span_le.2 (by
            rintro _ ⟨b, rfl⟩
            exact sum_mem fun i _ => Submodule.smul_mem _ _
              (Submodule.subset_span (Set.mem_range_self i))))
      _ ≤ w := (finrank_range_le_card p).trans_eq (Fintype.card_fin w)
  omega

end Cslib.Circuits.Arithmetic

end

/-! ## Concentrating points give monomials of small support -/

public section

namespace Cslib.Circuits.Arithmetic

open Finset MvPolynomial

/-- **Small-support concentration at a concentrating point.** If `γ` is concentrating for `k`,
`w`, `δ` and `f` is a nonzero polynomial of individual degree at most `δ` and of split rank at
most `w` across every set of `k` variables, then `f (X + γ)` has a monomial with fewer than `k`
variables. -/
theorem exists_mem_support_shift_card_lt_of_isConcentrating {σ F R : Type*} [Field F]
    [CommRing R] [IsDomain R] [CharZero R] [Algebra F R] {γ : σ → R} {k w δ : ℕ}
    (hγ : IsConcentrating F γ k w δ) {f : MvPolynomial σ F} (hf0 : f ≠ 0)
    (hdeg : ∀ i, f.degreeOf i ≤ δ)
    (hf : ∀ Y : Finset σ, Y.card = k → MvPolynomial.SplitRankLE (Y : Set σ) w f) :
    ∃ m ∈ (MvPolynomial.shift γ f).support, m.support.card < k := by
  classical
  set G : MvPolynomial σ R := shift γ f with hG
  have hG0 : G ≠ 0 := fun h => hf0 (shift_injective (algebraMap F R).injective γ
    (h.trans (map_zero _).symm))
  obtain ⟨m₀, hm₀, hmin⟩ := Finset.exists_min_image G.support (fun m => m.support.card)
    (support_nonempty.2 hG0)
  refine ⟨m₀, hm₀, ?_⟩
  by_contra hk
  obtain ⟨Y, hYM, hYk⟩ := Finset.exists_subset_card_eq (not_lt.1 hk)
  obtain ⟨p, q, hp, hq, hfpq⟩ := hf Y hYk
  -- the part `μ` of `m₀` outside `Y`, as a tuple `α` of variables
  set μ : σ →₀ ℕ := m₀.filter (· ∉ Y) with hμ
  obtain ⟨N, α, hα⟩ := μ.exists_fin_sum_single_one_eq
  have hαY : ∀ i, α i ∉ (Y : Set σ) := fun i hi => by
    have h : μ (α i) = 0 := Finsupp.filter_apply_neg _ _ (not_not.2 (mem_coe.1 hi))
    rw [← hα, sum_apply, Finset.sum_eq_zero_iff] at h
    simpa using h i (mem_univ i)
  -- the derivative along `α` with the variables outside `Y` set to zero, and its monomials
  set S : MvPolynomial σ R :=
    aeval (fun v => if v ∈ (Y : Set σ) then X v else 0) (iteratedPDeriv α G) with hS
  have hcoeff : ∀ m, S.coeff m ≠ 0 ↔ (∀ i ∈ m.support, i ∈ Y) ∧ G.coeff (m + μ) ≠ 0 := fun m => by
    have h := coeff_iteratedPDeriv_ne_zero_iff α G m
    rw [hα] at h
    by_cases hm : ∀ i ∈ m.support, i ∈ (Y : Set σ)
    · rw [hS, coeff_aeval_ite_mem_X_zero, ite_eq_left hm, h]
      exact (and_iff_right fun i hi => mem_coe.1 (hm i hi)).symm
    · rw [hS, coeff_aeval_ite_mem_X_zero, ite_eq_right hm]
      exact iff_of_false (fun h0 => h0 rfl) fun h0 => hm h0.1
  have hS0 : S ≠ 0 := fun h0 => (hcoeff (m₀.filter (· ∈ Y))).2
    ⟨fun j hj => by_contra fun hjY =>
      Finsupp.mem_support_iff.1 hj (Finsupp.filter_apply_neg _ _ hjY), by
      rw [hμ, Finsupp.filter_add_filter_not]
      exact mem_support_iff.1 hm₀⟩ (by rw [h0, AddMonoidAlgebra.coeff_zero, zero_apply])
  have hfull : ∀ m ∈ S.support, ∀ j ∈ Y, m j ≠ 0 := fun m hm j hj hmj => by
    obtain ⟨hmY, hmG⟩ := (hcoeff m).1 (mem_support_iff.1 hm)
    have h1 := hmin _ (mem_support_iff.2 hmG)
    have h2 : (m + μ).support ⊆ Y.erase j ∪ m₀.support \ Y :=
      Finsupp.support_add.trans (union_subset_union
        (fun i hi => mem_erase.2 ⟨fun h => Finsupp.mem_support_iff.1 hi (h ▸ hmj), hmY i hi⟩)
        (by rw [hμ, Finsupp.support_filter]; exact fun i hi => mem_sdiff.2 (mem_filter.1 hi)))
    have h3 := (card_le_card h2).trans (card_union_le _ _)
    rw [card_erase_of_mem hj, card_sdiff_of_subset hYM, hYk] at h3
    have h4 := card_pos.2 ⟨j, hj⟩
    omega
  have hSdeg : ∀ j, S.degreeOf j ≤ δ := fun j => degreeOf_le_iff.2 fun m hm =>
    (le_of_le_of_eq (Nat.le_add_right _ _) (add_apply m μ j).symm).trans
      ((monomial_le_degreeOf j (mem_support_iff.2 ((hcoeff m).1 (mem_support_iff.1 hm)).2)).trans
        ((degreeOf_shift_le γ f j).trans (hdeg j)))
  -- the same operator applied to the decomposition of `f` across `Y`
  have hsum : S = ∑ i, C (constantCoeff (iteratedPDeriv α (shift γ (q i)))) * shift γ (p i) := by
    rw [hS, hG, hfpq]
    simp only [map_sum, map_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [iteratedPDeriv_mul_of_mem_supported (shift_mem_supported (hp i) γ) _ hαY, map_mul,
      mul_comm]
    congr 1
    · rw [← algebraMap_eq, ← aeval_zero]
      exact aeval_congr_of_mem_supported
        (iteratedPDeriv_mem_supported (shift_mem_supported (hq i) γ) α) fun j hj => by
          simp only [show j ∉ (Y : Set σ) from hj, ↓reduceIte, Pi.zero_apply]
    · exact (aeval_congr_of_mem_supported (shift_mem_supported (hp i) γ) fun j hj => by
        simp only [hj, ↓reduceIte]).trans (aeval_X_left_apply _)
  rw [hsum] at hS0 hSdeg hfull
  obtain ⟨m, hm, j, hj, hmj⟩ := hγ Y hYk p hp _ hS0 hSdeg
  exact hfull m hm j hj hmj

end Cslib.Circuits.Arithmetic

end

/-! ## Characteristic-free multilinear shifts -/

public section

namespace Cslib.Circuits.Arithmetic

open Finset MvPolynomial

variable {σ F R : Type*} [Field F] [CommRing R] [IsDomain R] [Algebra F R]

/-- The exponent vector of the product of the variables in `T`. -/
private noncomputable def ind (T : Finset σ) : σ →₀ ℕ := ∑ j ∈ T, Finsupp.single j 1

private theorem ind_apply [DecidableEq σ] (T : Finset σ) (j : σ) :
    ind T j = if j ∈ T then 1 else 0 := by
  simp [ind, Finsupp.single_apply]

/-- **Small-support concentration under a generic shift.** Let `w < 2 ^ k` and let `γ` be a point
such that, for every set `Y` of `k` variables, the products of the coordinates of `γ` over the
subsets of `Y` are linearly independent over `F`. If `f` is a nonzero multilinear polynomial of
split rank at most `w` across every set of `k` variables, then `f (X + γ)` has a monomial with
fewer than `k` variables. -/
theorem exists_mem_support_shift_card_lt {γ : σ → R} {k w : ℕ} (hw : w < 2 ^ k)
    (hγ : ∀ Y : Finset σ, Y.card = k → ∀ c : Finset σ → F,
      ∑ T ∈ Y.powerset, c T • ∏ j ∈ T, γ j = 0 → ∀ T ∈ Y.powerset, c T = 0)
    {f : MvPolynomial σ F} (hf0 : f ≠ 0) (hmul : ∀ i, f.degreeOf i ≤ 1)
    (hf : ∀ Y : Finset σ, Y.card = k → SplitRankLE (Y : Set σ) w f) :
    ∃ m ∈ (shift γ f).support, m.support.card < k := by
  classical
  set G : MvPolynomial σ R := shift γ f with hG
  have hG0 : G ≠ 0 := fun h => hf0 (shift_injective (algebraMap F R).injective γ
    (h.trans (map_zero _).symm))
  obtain ⟨m₀, hm₀, hmin⟩ := Finset.exists_min_image G.support (fun m => m.support.card)
    (support_nonempty.2 hG0)
  refine ⟨m₀, hm₀, ?_⟩
  by_contra hk
  obtain ⟨Y, hYM, hYk⟩ := Finset.exists_subset_card_eq (not_lt.1 hk)
  obtain ⟨p, q, hp, hq, hfpq⟩ := hf Y hYk
  have hGmul : ∀ m ∈ G.support, ∀ i, m i ≤ 1 := fun m hm i =>
    (monomial_le_degreeOf i hm).trans ((degreeOf_shift_le γ f i).trans (hmul i))
  -- the substitution that undoes the shift on `Y`, sets the other variables of `m₀` to `1`,
  -- and the remaining variables to `0`
  let ψ : σ → MvPolynomial σ R := fun j =>
    if j ∈ Y then X j + C (-γ j) else if j ∈ m₀.support then 1 else 0
  have hΨ : aeval ψ G = C (G.coeff m₀) * ∏ j ∈ Y, (X j + C (-γ j)) := by
    rw [aeval_def, eval₂_eq, Finset.sum_eq_single m₀]
    · rw [algebraMap_eq]
      congr 1
      calc ∏ i ∈ m₀.support, ψ i ^ m₀ i = ∏ i ∈ m₀.support, ψ i :=
            Finset.prod_congr rfl fun i hi => by
              have h1 := hGmul m₀ hm₀ i
              have h2 := Finsupp.mem_support_iff.1 hi
              rw [show m₀ i = 1 by omega, pow_one]
        _ = ∏ i ∈ Y, ψ i := (Finset.prod_subset hYM fun i hiM hiY => by
            simp only [ψ, hiY, hiM, ite_true, ite_false]).symm
        _ = ∏ j ∈ Y, (X j + C (-γ j)) :=
            Finset.prod_congr rfl fun i hi => by simp only [ψ, hi, ite_true]
    · intro m hm hne
      obtain ⟨i, hi, hiM⟩ : ∃ i ∈ m.support, i ∉ m₀.support := by
        by_contra hcon
        push Not at hcon
        have hsupp : m.support = m₀.support :=
          Finset.eq_of_subset_of_card_le hcon (hmin m hm)
        refine hne (Finsupp.ext fun j => ?_)
        have h1 := hGmul m hm j
        have h2 := hGmul m₀ hm₀ j
        have h3 : m j ≠ 0 ↔ m₀ j ≠ 0 := by
          rw [← Finsupp.mem_support_iff, ← Finsupp.mem_support_iff, hsupp]
        omega
      rw [Finset.prod_eq_zero hi, mul_zero]
      have hiY : i ∉ Y := fun h => hiM (hYM h)
      simp only [ψ, hiY, hiM, ite_false]
      exact zero_pow (Finsupp.mem_support_iff.1 hi)
    · exact fun h => absurd hm₀ h
  -- the same substitution applied to `f`: the identity on `Y`, constants elsewhere
  have hΦ : aeval ψ G = aeval (fun j => ψ j + C (γ j)) f := by
    have h := DFunLike.congr_fun (comp_aeval (R := F)
      (f := fun i => (X i + C (γ i) : MvPolynomial σ R))
      ((aeval ψ : MvPolynomial σ R →ₐ[R] MvPolynomial σ R).restrictScalars F)) f
    simpa [hG, shift] using h
  let b : σ → R := fun j => (if j ∈ m₀.support then 1 else 0) + γ j
  have hpi : ∀ i, aeval (fun j => ψ j + C (γ j)) (p i) = map (algebraMap F R) (p i) := fun i => by
    rw [← aeval_X_eq_map]
    exact aeval_congr_of_mem_supported (hp i) fun j hj => by
      simp only [ψ, mem_coe.1 hj, ite_true, add_assoc, ← C_add, neg_add_cancel, C_0, add_zero]
  have hqi : ∀ i, aeval (fun j => ψ j + C (γ j)) (q i) = C (aeval b (q i)) := fun i => by
    have h := DFunLike.congr_fun (comp_aeval (R := F) (f := b)
      (IsScalarTower.toAlgHom F R (MvPolynomial σ R))) (q i)
    rw [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', algebraMap_eq] at h
    rw [h]
    exact aeval_congr_of_mem_supported (hq i) fun j hj => by
      have hjY : j ∉ Y := fun h => hj (mem_coe.2 h)
      simp only [ψ, b, hjY, ite_false]
      split_ifs <;> simp
  have hkey : ∑ i, C (aeval b (q i)) * map (algebraMap F R) (p i) =
      C (G.coeff m₀) * ∏ j ∈ Y, (X j + C (-γ j)) := by
    rw [← hΨ, hΦ, hfpq, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, hpi, hqi, mul_comm]
  have hcoef : ∀ T ⊆ Y, ∑ i, aeval b (q i) * algebraMap F R ((p i).coeff (ind (Y \ T))) =
      G.coeff m₀ * ∏ j ∈ T, (-γ j) := fun T hT => by
    have h := congrArg (fun P => P.coeff (ind (Y \ T))) hkey
    have hsupp : (ind (Y \ T)).support ⊆ Y := fun j hj => by
      by_contra hjY
      simp [ind_apply, hjY] at hj
    have hY := coeff_prod_X_add_C_pow Y (fun j => -γ j) (fun _ => 1) (ind (Y \ T))
    simp only [pow_one, ite_eq_left hsupp] at hY
    simp only [coeff_sum, coeff_C_mul, coeff_map, hY] at h
    rw [h]
    congr 1
    refine (prod_subset hT fun j hjY hjT => ?_).symm.trans (prod_congr rfl fun j hj => ?_)
    · simp [ind_apply, hjY, hjT]
    · simp [ind_apply, hj]
  -- a nonzero functional on the multilinear monomials in `Y` that kills every `p i`
  let Λ : (Y.powerset → F) →ₗ[F] (Fin w → F) := LinearMap.pi fun i =>
    ∑ T : Y.powerset, (p i).coeff (ind (Y \ (T : Finset σ))) • LinearMap.proj T
  obtain ⟨c, hc0, hc⟩ := LinearMap.exists_ne_zero_map_eq_zero_of_card_lt Λ
    (by rwa [Fintype.card_coe, Fintype.card_fin, card_powerset, hYk])
  have hΛ : ∀ i, ∑ T : Y.powerset, (p i).coeff (ind (Y \ (T : Finset σ))) * c T = 0 :=
    fun i => by
      have h := congrFun hc i
      simpa [Λ, LinearMap.sum_apply] using h
  have hsum : ∑ T : Y.powerset, c T • ∏ j ∈ (T : Finset σ), (-γ j) = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left (mem_support_iff.1 hm₀)
    calc G.coeff m₀ * ∑ T : Y.powerset, c T • ∏ j ∈ (T : Finset σ), (-γ j)
        = ∑ T : Y.powerset, c T • (G.coeff m₀ * ∏ j ∈ (T : Finset σ), (-γ j)) := by
          sum_ring [Algebra.smul_def]
      _ = ∑ T : Y.powerset, c T •
            ∑ i, aeval b (q i) * algebraMap F R ((p i).coeff (ind (Y \ (T : Finset σ)))) :=
          sum_congr rfl fun T _ => by rw [hcoef T (mem_powerset.1 T.property)]
      _ = ∑ i, algebraMap F R (∑ T : Y.powerset, (p i).coeff (ind (Y \ (T : Finset σ))) * c T) *
            aeval b (q i) := by
          sum_ring [Algebra.smul_def, map_sum, map_mul]
      _ = 0 := by simp only [hΛ, map_zero, zero_mul, sum_const_zero]
  refine hc0 (funext fun T => ?_)
  have h := hγ Y hYk (fun T => if h : T ∈ Y.powerset then (-1) ^ T.card * c ⟨T, h⟩ else 0) ?_
    T T.property
  · simpa using h
  · rw [← hsum, ← Finset.sum_coe_sort Y.powerset]
    refine sum_congr rfl fun T _ => ?_
    simp only [T.property, ↓reduceDIte]
    rw [Finset.prod_neg, mul_comm, mul_smul, Algebra.smul_def ((-1 : F) ^ _)]
    simp

end Cslib.Circuits.Arithmetic

end

/-! ## Explicit concentrating shifts for any individual degree -/

public section

namespace Cslib.Circuits.Arithmetic

open Finset MvPolynomial
open scoped Polynomial


section Specialization

variable {σ F A : Type*} [Field F] [CommRing A]

/-- If every monomial of the shift `H (X + γ)` contains the variable `j`, then the scaled
polynomial `H (γ ⊙ X)` vanishes at `X j = 1`. -/
private theorem aeval_update_aeval_C_mul_X_eq_zero [DecidableEq σ] {γ : σ → A}
    {H : MvPolynomial σ A} {j : σ} (hj : ∀ m ∈ (shift γ H).support, m j ≠ 0) :
    aeval (Function.update (X : σ → MvPolynomial σ A) j 1)
      (aeval (fun v => C (γ v) * X v) H) = 0 := by
  set g : σ → MvPolynomial σ A := fun v => if v = j then 0 else C (γ v) * X v - C (γ v) with hg
  have h0 : aeval g (shift γ H) = 0 := by
    rw [aeval_def, eval₂_eq]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [Finset.prod_eq_zero (Finsupp.mem_support_iff.2 (hj m hm))
      (by simp [hg, hj m hm]), mul_zero]
  rw [← h0, shift, ← AlgHom.comp_apply, ← AlgHom.comp_apply, comp_aeval, comp_aeval]
  congr 2
  funext v
  by_cases hv : v = j <;> simp [hg, hv]

/-- The coefficient extraction behind the lowest-order part: a quotient by `(X - c) ^ i` of a
combination of constants takes at `c` the value of the combination of the `i`-th coefficients of
the expansions around `c`. -/
private theorem eval_eq_sum_taylor_coeff {w i : ℕ} {c : A} {q : A[X]} {ρ : Fin w → A[X]}
    {a : Fin w → A} (h : (Polynomial.X - Polynomial.C c) ^ i * q = ∑ l, ρ l * Polynomial.C (a l)) :
    q.eval c = ∑ l, (Polynomial.taylor c (ρ l)).coeff i * a l := by
  have h' := congrArg (fun r => (Polynomial.taylor c r).coeff i) h
  simp only [Polynomial.taylor_mul, Polynomial.taylor_pow, map_sub, Polynomial.taylor_X,
    Polynomial.taylor_C, add_sub_cancel_right, map_sum, Polynomial.finsetSum_coeff,
    Polynomial.coeff_mul_C] at h'
  rw [← h', ← Polynomial.taylor_coeff_zero, ← Polynomial.coeff_X_pow_mul _ i 0, zero_add]

variable [Algebra F A]

/-- **The lowest-order part at a point.** A nonzero combination `H = ∑ ρ l • p l` over `A[s]` of
polynomials over `F` is `(s - c) ^ i` times a polynomial whose value `H'(c)` at `s = c` is
nonzero, and `H'(c)` is the combination of the `p l` with the `i`-th coefficients of the
expansions of the `ρ l` around `c`. -/
private theorem exists_eq_C_pow_mul {w : ℕ} (c : A) (p : Fin w → MvPolynomial σ F)
    (ρ : Fin w → A[X]) (hH : ∑ l, C (ρ l) * map (algebraMap F A[X]) (p l) ≠ 0) :
    ∃ (i : ℕ) (H' : MvPolynomial σ A[X]),
      ∑ l, C (ρ l) * map (algebraMap F A[X]) (p l) = C ((Polynomial.X - Polynomial.C c) ^ i) * H' ∧
      map (Polynomial.evalRingHom c) H' ≠ 0 ∧
      map (Polynomial.evalRingHom c) H' =
        ∑ l, C ((Polynomial.taylor c (ρ l)).coeff i) * map (algebraMap F A) (p l) := by
  classical
  set H := ∑ l, C (ρ l) * map (algebraMap F A[X]) (p l) with hHdef
  obtain ⟨m₀, hm₀, hmin⟩ := Finset.exists_min_image H.support
    (fun m => (H.coeff m).rootMultiplicity c) (support_nonempty.2 hH)
  set i := (H.coeff m₀).rootMultiplicity c with hi
  obtain ⟨H', hH'⟩ : C ((Polynomial.X - Polynomial.C c) ^ i) ∣ H := by
    refine (C_dvd_iff_dvd_coeff _ _).2 fun m => ?_
    by_cases hm : m ∈ H.support
    · exact (Polynomial.le_rootMultiplicity_iff (mem_support_iff.1 hm)).1 (hmin m hm)
    · rw [notMem_support_iff.1 hm]
      exact dvd_zero _
  have hcoeff : ∀ m, H.coeff m = (Polynomial.X - Polynomial.C c) ^ i * H'.coeff m := fun m => by
    rw [hH', coeff_C_mul]
  refine ⟨i, H', hH', fun h0 => ?_, ?_⟩
  · have hroot : Polynomial.X - Polynomial.C c ∣ H'.coeff m₀ := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, ← Polynomial.coe_evalRingHom,
        ← coeff_map, h0]
      rfl
    have hdvd : (Polynomial.X - Polynomial.C c) ^ (i + 1) ∣ H.coeff m₀ := by
      rw [hcoeff, pow_succ]
      exact mul_dvd_mul_left _ hroot
    exact absurd ((Polynomial.le_rootMultiplicity_iff (mem_support_iff.1 hm₀)).2 hdvd)
      (Nat.not_succ_le_self _)
  · ext m
    have h := hcoeff m
    rw [hHdef, coeff_sum] at h
    simp only [coeff_C_mul, coeff_map, Polynomial.algebraMap_apply] at h
    simp only [coeff_map, coeff_sum, coeff_C_mul, Polynomial.coe_evalRingHom]
    exact eval_eq_sum_taylor_coeff h.symm

end Specialization

variable (F : Type*) [Field F] [CharZero F] {n k : ℕ}

/-- The point built from a family `P` of colourings `Fin n → Fin k` and a degree bound `δ`: its
`j`-th coordinate is `∑ₑ Lₑ(s) τ ^ (δ + 1) ^ hₑ(j)` in `F[τ][s]`, where `hₑ` runs over `P` and
`Lₑ` is the Lagrange basis on the nodes `0, 1, …`. Setting the seed `s` to the `e`-th node leaves
`τ ^ (δ + 1) ^ hₑ(j)`. -/
noncomputable def seedPoint (δ : ℕ) (P : Finset (Fin n → Fin k)) (j : Fin n) : F[X][X] :=
  ∑ e : Fin P.card,
    (Lagrange.basis univ (fun e : Fin P.card => ((e : ℕ) : F)) e).map Polynomial.C *
      Polynomial.C (Polynomial.X ^ (δ + 1) ^ ((P.equivFin.symm e : Fin n → Fin k) j : ℕ))

variable {F}

omit [CharZero F] in
private theorem eval_C_seedPoint (δ : ℕ) (P : Finset (Fin n → Fin k)) (c : F) (j : Fin n) :
    (seedPoint F δ P j).eval (Polynomial.C c) = ∑ e : Fin P.card,
      Polynomial.C ((Lagrange.basis univ (fun e : Fin P.card => ((e : ℕ) : F)) e).eval c) *
        Polynomial.X ^ (δ + 1) ^ ((P.equivFin.symm e : Fin n → Fin k) j : ℕ) := by
  simp only [seedPoint, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_map,
    Polynomial.eval₂_at_apply, Polynomial.eval_C]

private theorem eval_node_seedPoint (δ : ℕ) (P : Finset (Fin n → Fin k)) (e₀ : Fin P.card)
    (j : Fin n) : (seedPoint F δ P j).eval (Polynomial.C ((e₀ : ℕ) : F)) =
      Polynomial.X ^ (δ + 1) ^ ((P.equivFin.symm e₀ : Fin n → Fin k) j : ℕ) := by
  classical
  rw [eval_C_seedPoint, Finset.sum_eq_single e₀]
  · have hinj : Function.Injective fun e : Fin P.card => ((e : ℕ) : F) :=
      Nat.cast_injective.comp Fin.val_injective
    rw [Lagrange.eval_basis_self hinj.injOn (mem_univ _), map_one, one_mul]
  · intro e _ he
    rw [Lagrange.eval_basis_of_ne (v := fun e : Fin P.card => ((e : ℕ) : F)) he (mem_univ _),
      map_zero, zero_mul]
  · exact fun h => absurd (mem_univ _) h

private theorem natDegree_seedPoint_le (δ : ℕ) (P : Finset (Fin n → Fin k)) (j : Fin n) :
    (seedPoint F δ P j).natDegree ≤ P.card := by
  classical
  have hinj : Function.Injective fun e : Fin P.card => ((e : ℕ) : F) :=
    Nat.cast_injective.comp Fin.val_injective
  have _ (e : Fin P.card) := Lagrange.natDegree_basis hinj.injOn (mem_univ e)
  nat_degree [seedPoint]

omit [CharZero F] in
private theorem natDegree_eval_C_seedPoint_le (δ : ℕ) (P : Finset (Fin n → Fin k)) (c : F)
    (j : Fin n) : ((seedPoint F δ P j).eval (Polynomial.C c)).natDegree ≤ (δ + 1) ^ k := by
  nat_degree [eval_C_seedPoint]
  exact Nat.pow_le_pow_right (Nat.succ_pos _) (Fin.is_lt _).le

/-- **The seed point is concentrating.** For a perfect family `P` of colourings with `k` colours
and `w < 2 ^ k`, no nonzero combination of `w` shifts by `seedPoint F δ P` of polynomials in a set
`Y` of `k` variables, of individual degree at most `δ`, has all its monomials divisible by every
variable of `Y`. -/
theorem isConcentrating_seedPoint {P : Finset (Fin n → Fin k)} (hP : IsPerfectHashFamily P k)
    {w : ℕ} (hw : w < 2 ^ k) (δ : ℕ) : IsConcentrating F (seedPoint F δ P) k w δ := by
  classical
  intro Y hY p hp ρ hS hdeg
  by_contra hcon
  push Not at hcon
  obtain ⟨h, hhP, hinj⟩ := hP Y hY
  set e₀ := P.equivFin ⟨h, hhP⟩ with he₀
  have hh : (P.equivFin.symm e₀ : Fin n → Fin k) = h := by rw [he₀, Equiv.symm_apply_apply]
  set γ := seedPoint F δ P with hγ
  set H : MvPolynomial (Fin n) F[X][X] := ∑ i, C (ρ i) * map (algebraMap F F[X][X]) (p i)
    with hHdef
  -- the combination is the shift of `H` over `F[τ][s]`
  have hSH : ∑ i, C (ρ i) * shift γ (p i) = shift γ H := by
    simp only [hHdef, shift, map_sum, map_mul, aeval_C, aeval_map_algebraMap]
    rfl
  rw [hSH] at hS hdeg hcon
  have hH0 : H ≠ 0 := fun h0 => hS (by rw [h0, map_zero])
  have hHdeg : ∀ j, H.degreeOf j ≤ δ := fun j => by
    rw [← shift_neg_shift γ H]
    exact (degreeOf_shift_le _ _ j).trans (hdeg j)
  obtain ⟨i₀, H', hHH', hne, hform⟩ :=
    exists_eq_C_pow_mul (Polynomial.C ((e₀ : ℕ) : F)) p ρ hH0
  rw [← hHdef] at hHH'
  have hC : (C ((Polynomial.X - Polynomial.C (Polynomial.C ((e₀ : ℕ) : F))) ^ i₀) :
      MvPolynomial (Fin n) F[X][X]) ≠ 0 :=
    (C_ne_zero).2 (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))
  refine hne ?_
  rw [hform]
  refine eq_zero_of_scale_X_pow_vanishing (δ := δ) (E := fun v => (δ + 1) ^ (h v : ℕ)) hY hw
    ?_ hp _ ?_ ?_
  · -- the weights separate the monomials in `Y` of individual degree at most `δ`
    rintro b ⟨hbY, hbδ⟩ b' ⟨hbY', hbδ'⟩ hbb'
    have hinj' : Set.InjOn (fun v => (h v : ℕ)) Y := fun a ha a' ha' haa' =>
      hinj ha ha' (Fin.val_injective haa')
    have hYeq := Nat.eq_of_sum_mul_pow_eq hinj' (fun j _ => Nat.lt_succ_of_le (hbδ j))
      (fun j _ => Nat.lt_succ_of_le (hbδ' j)) hbb'
    ext j
    by_cases hj : j ∈ Y
    · exact hYeq j hj
    · rw [Finsupp.notMem_support_iff.1 fun hjb => hj (hbY hjb),
        Finsupp.notMem_support_iff.1 fun hjb => hj (hbY' hjb)]
  · -- the individual degree does not grow
    intro j
    rw [← hform]
    refine degreeOf_le_iff.2 fun m hm => (monomial_le_degreeOf j ?_).trans (hHdeg j)
    rw [mem_support_iff, hHH', coeff_C_mul]
    refine mul_ne_zero (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)) fun h0 => ?_
    exact mem_support_iff.1 (support_map_subset _ _ hm) h0
  · -- the scaled polynomial vanishes at `X j = 1`
    intro j hj
    have hvan := aeval_update_aeval_C_mul_X_eq_zero (γ := γ) (H := H) (j := j)
      fun m hm => hcon m hm j hj
    simp only [hHH', map_mul, aeval_C, algebraMap_eq] at hvan
    have h3 := congrArg (map (Polynomial.evalRingHom (Polynomial.C ((e₀ : ℕ) : F))))
      ((mul_eq_zero.1 hvan).resolve_left hC)
    rw [map_zero, map_aeval_eq_aeval_map_map, map_aeval_eq_aeval_map_map] at h3
    have e1 : (fun i => map (Polynomial.evalRingHom (Polynomial.C ((e₀ : ℕ) : F)))
        (Function.update (X : Fin n → MvPolynomial (Fin n) F[X][X]) j 1 i)) =
        Function.update X j 1 := by
      funext v
      by_cases hv : v = j <;> simp [hv, Function.update_of_ne]
    have e2 : (fun v => map (Polynomial.evalRingHom (Polynomial.C ((e₀ : ℕ) : F)))
        (C (γ v) * X v)) = fun v => C (Polynomial.X ^ (δ + 1) ^ (h v : ℕ) : F[X]) * X v := by
      funext v
      rw [map_mul, map_C, map_X, Polynomial.coe_evalRingHom, hγ, eval_node_seedPoint, hh]
    rwa [e1, e2, hform] at h3

private theorem exists_eval_natCast_ne_zero {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    {q : A[X]} (hq : q ≠ 0) {N : ℕ} (hN : q.natDegree ≤ N) :
    ∃ x ∈ range (N + 1), q.eval (x : A) ≠ 0 := by
  classical
  by_contra! hcon
  refine hq (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' q
    ((range (N + 1)).image Nat.cast) (fun y hy => ?_) ?_)
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    exact hcon x hx
  · rw [card_image_of_injective _ Nat.cast_injective, card_range]
    exact Nat.lt_succ_of_le hN

variable (F) in
open scoped Classical in
/-- The values of the seed point on a grid: an explicit set of shifts of size at most
`(n * δ * P.card + 1) * (n * δ * (δ + 1) ^ k + 1)`. -/
noncomputable def boundedDegreeShifts (δ : ℕ) (P : Finset (Fin n → Fin k)) : Finset (Fin n → F) :=
  (range (n * δ * P.card + 1) ×ˢ range (n * δ * (δ + 1) ^ k + 1)).image fun x j =>
    ((seedPoint F δ P j).eval (Polynomial.C (x.1 : F))).eval (x.2 : F)

/-- **Support-concentrating shifts for any individual degree.** Let `P` be a perfect family of
colourings of `n` variables with `k` colours and `w < 2 ^ k`. Every nonzero polynomial in `n`
variables of individual degree at most `δ` and of split rank at most `w` across every set of `k`
variables has, after shifting by some point of `boundedDegreeShifts F δ P`, a monomial with fewer
than `k` variables. -/
theorem exists_mem_boundedDegreeShifts {P : Finset (Fin n → Fin k)} (hP : IsPerfectHashFamily P k)
    {w δ : ℕ} (hw : w < 2 ^ k) {f : MvPolynomial (Fin n) F} (hf0 : f ≠ 0)
    (hdeg : ∀ i, f.degreeOf i ≤ δ)
    (hf : ∀ Y : Finset (Fin n), Y.card = k → MvPolynomial.SplitRankLE (Y : Set (Fin n)) w f) :
    ∃ a ∈ boundedDegreeShifts F δ P, ∃ m ∈ (MvPolynomial.shift a f).support,
      m.support.card < k := by
  classical
  obtain ⟨m, hm, hmk⟩ := exists_mem_support_shift_card_lt_of_isConcentrating
    (isConcentrating_seedPoint hP hw δ) hf0 hdeg hf
  have ht : f.totalDegree ≤ n * δ :=
    (totalDegree_le_card_mul_of_degreeOf_le hdeg).trans_eq (by rw [Fintype.card_fin])
  obtain ⟨s₀, hs₀, hs⟩ := exists_eval_natCast_ne_zero (mem_support_iff.1 hm)
    (N := n * δ * P.card) ((natDegree_coeff_shift_le _ f (natDegree_seedPoint_le δ P) m).trans
      (Nat.mul_le_mul_right _ ht))
  have h1 : (shift (fun j => (seedPoint F δ P j).eval (Polynomial.C (s₀ : F))) f).coeff m ≠ 0 := by
    have hmap := congrArg (fun q => q.coeff m) (map_shift
      ((Polynomial.aeval (Polynomial.C (s₀ : F)) : F[X][X] →ₐ[F[X]] F[X]).restrictScalars F)
      (seedPoint F δ P) f)
    simp only [coeff_map, RingHom.coe_coe, AlgHom.coe_restrictScalars',
      Polynomial.coe_aeval_eq_eval] at hmap
    rw [← hmap, Polynomial.C_eq_natCast]
    exact hs
  obtain ⟨τ₀, hτ₀, hτ⟩ := exists_eval_natCast_ne_zero h1 (N := n * δ * (δ + 1) ^ k)
    ((natDegree_coeff_shift_le _ f (natDegree_eval_C_seedPoint_le δ P _) m).trans
      (Nat.mul_le_mul_right _ ht))
  refine ⟨fun j => ((seedPoint F δ P j).eval (Polynomial.C (s₀ : F))).eval (τ₀ : F),
    mem_image.2 ⟨(s₀, τ₀), mem_product.2 ⟨hs₀, hτ₀⟩, rfl⟩, m, mem_support_iff.2 ?_, hmk⟩
  have hmap := congrArg (fun q => q.coeff m) (map_shift (Polynomial.aeval (τ₀ : F) : F[X] →ₐ[F] F)
    (fun j => (seedPoint F δ P j).eval (Polynomial.C (s₀ : F))) f)
  simp only [coeff_map, RingHom.coe_coe, Polynomial.coe_aeval_eq_eval] at hmap
  rw [← hmap]
  exact hτ

omit [CharZero F] in
/-- The set of shifts has at most `(n * δ * P.card + 1) * (n * δ * (δ + 1) ^ k + 1)` points. -/
theorem card_boundedDegreeShifts_le (δ : ℕ) (P : Finset (Fin n → Fin k)) :
    (boundedDegreeShifts F δ P).card ≤ (n * δ * P.card + 1) * (n * δ * (δ + 1) ^ k + 1) := by
  classical
  exact card_image_le.trans_eq (by rw [card_product, card_range, card_range])

end Cslib.Circuits.Arithmetic

end

/-! ## Explicit concentrating shifts for multilinear polynomials -/

public section

namespace Cslib.Circuits.Arithmetic

open Finset MvPolynomial

variable (F : Type*) [Field F] [CharZero F] {n k : ℕ}

/-- An explicit set of shifts of size at most `(n * P.card + 1) * (n * 2 ^ k + 1)`: the set
`boundedDegreeShifts F 1 P` for individual degree one. -/
noncomputable def concentratingShifts (P : Finset (Fin n → Fin k)) : Finset (Fin n → F) :=
  boundedDegreeShifts F 1 P

variable {F}

omit [CharZero F] in
/-- The set of shifts has at most `(n * P.card + 1) * (n * 2 ^ k + 1)` points. -/
theorem card_concentratingShifts_le (P : Finset (Fin n → Fin k)) :
    (concentratingShifts F P).card ≤ (n * P.card + 1) * (n * 2 ^ k + 1) := by
  simpa [concentratingShifts] using card_boundedDegreeShifts_le (F := F) 1 P

/-- **Support-concentrating shifts.** Let `P` be a perfect family of colourings of `n` variables
with `k` colours and `w < 2 ^ k`. Every nonzero multilinear polynomial in `n` variables of split
rank at most `w` across every set of `k` variables has, after shifting by some point of
`concentratingShifts F P`, a monomial with fewer than `k` variables. -/
theorem exists_mem_concentratingShifts {P : Finset (Fin n → Fin k)}
    (hP : IsPerfectHashFamily P k) {w : ℕ} (hw : w < 2 ^ k)
    {f : MvPolynomial (Fin n) F} (hf0 : f ≠ 0) (hmul : ∀ i, f.degreeOf i ≤ 1)
    (hf : ∀ Y : Finset (Fin n), Y.card = k → SplitRankLE (Y : Set (Fin n)) w f) :
    ∃ a ∈ concentratingShifts F P, ∃ m ∈ (shift a f).support, m.support.card < k :=
  exists_mem_boundedDegreeShifts hP hw hf0 hmul hf

/-- **Support-concentrating shifts, with the perfect hash family of the library.** Every nonzero
multilinear polynomial in `n` variables of split rank at most `w` across every set of
`⌊lg w⌋ + 1` variables has, after shifting by some point of an explicit set, a monomial with at
most `⌊lg w⌋` variables. -/
theorem exists_mem_concentratingShifts_perfectHashFamily {w : ℕ} {f : MvPolynomial (Fin n) F}
    (hf0 : f ≠ 0) (hmul : ∀ i, f.degreeOf i ≤ 1)
    (hf : ∀ Y : Finset (Fin n), Y.card = Nat.log 2 w + 1 → SplitRankLE (Y : Set (Fin n)) w f) :
    ∃ a ∈ concentratingShifts F (perfectHashFamily n (Nat.log 2 w + 1)),
      ∃ m ∈ (shift a f).support, m.support.card ≤ Nat.log 2 w := by
  obtain ⟨a, ha, m, hm, hmk⟩ := exists_mem_concentratingShifts
    (isPerfectHashFamily_perfectHashFamily n _ (Nat.succ_pos _))
    (Nat.lt_pow_succ_log_self (by norm_num) w) hf0 hmul hf
  exact ⟨a, ha, m, hm, Nat.lt_succ_iff.1 hmk⟩

omit [CharZero F] in
/-- The explicit set of shifts for width `w` has at most
`(n² 2 ^ (25 (⌊lg w⌋ + 1)) + 1) (n 2 ^ (⌊lg w⌋ + 1) + 1)` points, which is polynomial in `n`
and `w`. -/
theorem card_concentratingShifts_perfectHashFamily_le (n w : ℕ) :
    (concentratingShifts F (perfectHashFamily n (Nat.log 2 w + 1))).card ≤
      (n * (n * 2 ^ (25 * (Nat.log 2 w + 1))) + 1) * (n * 2 ^ (Nat.log 2 w + 1) + 1) :=
  (card_concentratingShifts_le _).trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (card_perfectHashFamily_le _ _)) _))

end Cslib.Circuits.Arithmetic

end
