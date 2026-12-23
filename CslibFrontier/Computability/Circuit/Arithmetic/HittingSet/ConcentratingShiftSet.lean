/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.PerfectHashFamily.Basic
public import CslibFrontier.Foundations.Data.MvPolynomial.SplitRank
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.PiLex
import CslibFrontier.Foundations.Data.MvPolynomial.InitialMonomial
import CslibFrontier.Foundations.Data.MvPolynomial.SubstituteOne
import CslibFrontier.Foundations.Data.MvPolynomial.TranslatedMonomial
import CslibFrontier.Foundations.Data.Nat.Radix.Unique
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount
import CslibFrontier.Tactic.NatDegree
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
   `card_boundedDegreeShifts_le`). The colourings of `P` are indexed in lexicographic order
   (`Lex (Fin n → Fin k)`), with explicit evaluation and membership interface lemmas
   `eval_eval_C_seedPoint`, `mem_boundedDegreeShifts`, and `concentratingShifts_eq`.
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
open Cslib.ForMathlib.MvPolynomial (coeff_aeval_update_X_one linearIndependent_of_initial_monomial
  two_pow_card_le_card_support)

open scoped Polynomial

variable {σ R : Type*} [CommSemiring R]

/-- The coefficients of a polynomial after scaling each variable `X v` by `c v`. -/
private theorem coeff_aeval_C_mul_X (c : σ → R) (p : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (aeval (fun v => C (c v) * X v) p).coeff m = p.coeff m * m.prod fun v e => c v ^ e := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial m' a =>
    simp only [aeval_monomial, algebraMap_eq, mul_pow, Finsupp.prod_mul, ← map_pow,
      ← map_finsuppProd, ← monomial_eq, coeff_monomial]
    split_ifs <;> simp [*]
  | add p q hp hq => simp [hp, hq, add_mul]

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
  set H : MvPolynomial σ F[X] := ∑ i, C (ρ i) * map (algebraMap F F[X]) (p i)
  set Ht : MvPolynomial σ F[X] := aeval (fun v => C ((Polynomial.X : F[X]) ^ E v) * X v) H
  set s : (σ →₀ ℕ) → ℕ := fun b => ∑ j ∈ Y, b j * E j
  by_contra hH0
  have hmem {m} (hm : m ∈ H.support) :
      m ∈ {b : σ →₀ ℕ | (b.support : Set σ) ⊆ Y ∧ ∀ j, b j ≤ δ} :=
    ⟨fun j hj => mem_supported.1 (sum_mem fun i _ => mul_mem (Subalgebra.algebraMap_mem _ _)
        (mem_supported.2 ((coe_subset.2 (vars_map _ _)).trans (mem_supported.1 (hp i)))))
        ((mem_vars_iff_mem_support j).2 ⟨m, hm, hj⟩),
      fun j => (monomial_le_degreeOf j hm).trans (hdeg j)⟩
  have hcoeff (m : σ →₀ ℕ) : Ht.coeff m = H.coeff m * Polynomial.X ^ s m := by
    rw [coeff_aeval_C_mul_X]
    by_cases hm : m ∈ H.support
    · simp only [Finsupp.prod, ← pow_mul, prod_pow_eq_pow_sum, s]
      rw [sum_subset (coe_subset.1 (hmem hm).1)
        fun j _ hj => by simp [Finsupp.notMem_support_iff.1 hj]]
      simp_rw [mul_comm]
    · simp [notMem_support_iff.1 hm]
  -- the least exponent `ν` of `τ` in `Ht`, and the coefficient `H0` of `τ ^ ν`
  have hex : ∃ n m, (Ht.coeff m).coeff n ≠ 0 :=
    let ⟨m, hm⟩ := support_nonempty.2 hH0
    ⟨_, m, Polynomial.leadingCoeff_ne_zero.2 <|
      hcoeff m ▸ mul_ne_zero (mem_support_iff.1 hm) (pow_ne_zero _ Polynomial.X_ne_zero)⟩
  classical
  set ν := Nat.find hex
  obtain ⟨m₀, hm₀⟩ := Nat.find_spec hex
  set H0 : MvPolynomial σ F := AddMonoidAlgebra.ofCoeff <|
    Finsupp.mapRange (fun p : F[X] => p.coeff ν) (Polynomial.coeff_zero ν) Ht.coeff
  have hH0c (m : σ →₀ ℕ) : H0.coeff m = (Ht.coeff m).coeff ν :=
    Finsupp.mapRange_apply (hf := Polynomial.coeff_zero ν)
  -- `H0` has at least `2 ^ k` monomials
  have hlow : 2 ^ k ≤ H0.support.card := hY ▸
    two_pow_card_le_card_support (fun h => hm₀ (by rw [← hH0c, h]; rfl)) fun j hj => by
      ext m'
      rw [coeff_aeval_update_X_one (show H0.support ⊆ Ht.support from
        Finsupp.support_mapRange (hf := Polynomial.coeff_zero ν))]
      simp [hH0c, ← Polynomial.finsetSum_coeff, ← coeff_aeval_update_X_one subset_rfl, hvan j hj]
  -- `H0` has at most `w` monomials: they are the initial monomials of the polynomials `v b`
  have hb (b) (hb : b ∈ H0.support) : s b ≤ ν ∧ (H.coeff b).coeff (ν - s b) ≠ 0 := by
    simpa [mem_support_iff, hH0c, hcoeff, Polynomial.coeff_mul_X_pow'] using hb
  let v : H0.support → MvPolynomial σ F := fun b => ∑ i, (ρ i).coeff (ν - s b) • p i
  have hvc (b m) : (v b).coeff m = (H.coeff m).coeff (ν - s b) := by
    simp [v, H, coeff_map, Polynomial.coeff_mul_C]
  have hli : LinearIndependent F v :=
    linearIndependent_of_initial_monomial s Subtype.val_injective
      (fun b => hvc b b ▸ (hb b b.property).2) fun b m hm hne => by
        rw [mem_support_iff, hvc] at hm
        have := Nat.find_min' hex ⟨m, by rwa [hcoeff, Polynomial.coeff_mul_X_pow]⟩
        have := (hb b b.property).1
        refine lt_of_le_of_ne (by omega) fun h => hne (hE
          (hmem (mem_support_iff.2 fun h0 => (hb b b.property).2 (by simp [h0])))
          (hmem (mem_support_iff.2 fun h0 => hm (by simp [h0]))) h).symm
  have := Module.Finite.span_of_finite F (Set.finite_range p)
  exact hw.not_ge <| hlow.trans <| by
    rw [← Fintype.card_coe, ← finrank_span_eq_card hli]
    exact (Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 fun b =>
      sum_mem fun i _ => Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_range_self i))))).trans
      ((finrank_range_le_card p).trans_eq (Fintype.card_fin w))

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
  set G : MvPolynomial σ R := shift γ f
  obtain ⟨m₀, hm₀, hmin⟩ := Finset.exists_min_image G.support (fun m => m.support.card)
    (support_nonempty.2 fun h =>
      hf0 (shift_injective (algebraMap F R).injective γ (by simpa [G] using h)))
  refine ⟨m₀, hm₀, ?_⟩
  by_contra hk
  obtain ⟨Y, hYM, hYk⟩ := Finset.exists_subset_card_eq (not_lt.1 hk)
  obtain ⟨p, q, hp, hq, hfpq⟩ := hf Y hYk
  -- the part `μ` of `m₀` outside `Y`, as a tuple `α` of variables
  set μ : σ →₀ ℕ := m₀.filter (· ∉ Y)
  obtain ⟨N, α, hα⟩ := μ.exists_fin_sum_single_one_eq
  have hαY (i : Fin N) : α i ∉ (Y : Set σ) := fun hi => by
    have h : (∑ k, Finsupp.single (α k) 1) (α i) = 0 :=
      hα.symm ▸ Finsupp.filter_apply_neg _ _ (not_not.2 hi)
    rw [sum_apply, Finset.sum_eq_zero_iff] at h
    simpa using h i (mem_univ i)
  -- the derivative along `α` with the variables outside `Y` set to zero, and its monomials
  set S : MvPolynomial σ R :=
    aeval (fun v => if v ∈ (Y : Set σ) then X v else 0) (iteratedPDeriv α G)
  have hcoeff (m : σ →₀ ℕ) : S.coeff m ≠ 0 ↔ (∀ i ∈ m.support, i ∈ Y) ∧ G.coeff (m + μ) ≠ 0 := by
    simp only [S, coeff_aeval_ite_mem_X_zero]
    split_ifs with hm
    · simpa [coeff_iteratedPDeriv_ne_zero_iff, hα] using fun _ => hm
    · exact iff_of_false (by simp) fun h0 => hm fun i hi => mem_coe.2 (h0.1 i hi)
  have hS0 : S ≠ 0 := fun h0 => (hcoeff (m₀.filter (· ∈ Y))).2
    ⟨fun j hj => (by simpa [Finsupp.filter_apply] using hj : m₀ j ≠ 0 ∧ j ∈ Y).2, by
      simpa [μ, Finsupp.filter_add_filter_not] using mem_support_iff.1 hm₀⟩ (by simp [h0])
  have hSdeg (j : σ) : S.degreeOf j ≤ δ := degreeOf_le_iff.2 fun m hm =>
    (Nat.le_add_right _ _).trans <|
      (monomial_le_degreeOf j (mem_support_iff.2 ((hcoeff m).1 (mem_support_iff.1 hm)).2)).trans
        ((degreeOf_shift_le γ f j).trans (hdeg j))
  have hsum : S = ∑ i, C (constantCoeff (iteratedPDeriv α (shift γ (q i)))) * shift γ (p i) := by
    simp only [S, G, hfpq, map_sum, map_mul]
    exact sum_congr rfl fun i _ => by
      rw [iteratedPDeriv_mul_of_mem_supported (shift_mem_supported (hp i) γ) _ hαY, map_mul,
        mul_comm, aeval_congr_of_mem_supported (shift_mem_supported (hp i) γ) (g₂ := X)
          (fun j hj => by simp [hj]), aeval_X_left_apply,
        aeval_congr_of_mem_supported (iteratedPDeriv_mem_supported (shift_mem_supported (hq i) γ) α)
          (g₂ := 0) (fun j hj => by simp [show j ∉ Y from hj]), aeval_zero, algebraMap_eq]
  obtain ⟨m, hm, j, hj, hmj⟩ := hγ Y hYk p hp _ (hsum ▸ hS0) (hsum ▸ hSdeg)
  obtain ⟨hmY, hmG⟩ := (hcoeff m).1 (mem_support_iff.1 (hsum ▸ hm))
  exact (card_erase_lt_of_mem (hYM hj)).not_ge <| (hmin _ (mem_support_iff.2 hmG)).trans <|
    card_le_card <| Finsupp.support_add.trans <| union_subset
      (fun i hi => mem_erase.2 ⟨fun h => Finsupp.mem_support_iff.1 hi (h ▸ hmj), hYM (hmY i hi)⟩)
      fun i hi => let ⟨hi0, hiY⟩ := mem_filter.1 (Finsupp.support_filter (· ∉ Y) m₀ ▸ hi)
        mem_erase.2 ⟨fun h => hiY (h ▸ hj), hi0⟩

end Cslib.Circuits.Arithmetic

end

/-! ## Characteristic-free multilinear shifts -/

public section

namespace Cslib.Circuits.Arithmetic

open Finset MvPolynomial
open Cslib.ForMathlib.MvPolynomial (coeff_prod_X_add_C_pow)

variable {σ F R : Type*} [Field F] [CommRing R] [IsDomain R] [Algebra F R]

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
  set G : MvPolynomial σ R := shift γ f
  obtain ⟨m₀, hm₀, hmin⟩ := Finset.exists_min_image G.support (fun m => m.support.card)
    (support_nonempty.2 fun h =>
      hf0 (shift_injective (algebraMap F R).injective γ (by simpa [G] using h)))
  refine ⟨m₀, hm₀, ?_⟩
  by_contra hk
  obtain ⟨Y, hYM, hYk⟩ := Finset.exists_subset_card_eq (not_lt.1 hk)
  obtain ⟨p, q, hp, hq, hfpq⟩ := hf Y hYk
  let ind (T : Finset σ) : σ →₀ ℕ := ∑ j ∈ T, Finsupp.single j 1
  have hind (T : Finset σ) (j : σ) : ind T j = if j ∈ T then 1 else 0 := by
    simp [ind, Finsupp.single_apply]
  have hGmul {m} (hm : m ∈ G.support) : m = ind m.support := Finsupp.ext fun j => by
    simp only [hind]
    split_ifs with hj
    · exact le_antisymm
        ((monomial_le_degreeOf j hm).trans ((degreeOf_shift_le γ f j).trans (hmul j)))
        (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hj))
    · exact Finsupp.notMem_support_iff.1 hj
  -- undo the shift on `Y`, set the remaining variables of `m₀` to `1`, and others to `0`
  let ψ : σ → MvPolynomial σ R := fun j =>
    if j ∈ Y then X j + C (-γ j) else if j ∈ m₀.support then 1 else 0
  have hΨ : aeval ψ G = C (G.coeff m₀) * ∏ j ∈ Y, (X j + C (-γ j)) := by
    rw [aeval_def, eval₂_eq, Finset.sum_eq_single m₀ (fun m hm hne => ?_) (fun h => absurd hm₀ h),
      algebraMap_eq,
      ← prod_subset hYM fun i hi hiY => by simp only [ψ, hiY, hi, ↓reduceIte, one_pow]]
    · exact congrArg _ (prod_congr rfl fun i hi => by
        simp only [ψ, hi, ↓reduceIte,
          show m₀ i = 1 by rw [hGmul hm₀, hind, ite_eq_left (hYM hi)], pow_one])
    · obtain ⟨i, hi, hiM⟩ : ∃ i ∈ m.support, i ∉ m₀.support := by
        by_contra! hsub
        exact hne (by rw [hGmul hm, hGmul hm₀, Finset.eq_of_subset_of_card_le hsub (hmin m hm)])
      exact mul_eq_zero_of_right _ (prod_eq_zero hi <| by
        simp only [ψ, show i ∉ Y from fun h => hiM (hYM h), hiM, ↓reduceIte,
          zero_pow (Finsupp.mem_support_iff.1 hi)])
  let b : σ → R := fun j => (if j ∈ m₀.support then 1 else 0) + γ j
  have hkey : ∑ i, C (aeval b (q i)) * map (algebraMap F R) (p i) =
      C (G.coeff m₀) * ∏ j ∈ Y, (X j + C (-γ j)) := by
    rw [← hΨ, show aeval ψ G = aeval (fun j => ψ j + C (γ j)) f from
      (DFunLike.congr_fun (comp_aeval (R := F) (f := fun i => (X i + C (γ i) : MvPolynomial σ R))
        ((aeval ψ : MvPolynomial σ R →ₐ[R] _).restrictScalars F)) f).trans
        (congrArg (fun g => aeval g f) (funext fun j => by simp [algebraMap_eq])), hfpq, map_sum]
    exact sum_congr rfl fun i _ => by
      rw [map_mul, mul_comm,
        aeval_congr_of_mem_supported (hp i) (g₂ := X) (fun j hj => by simp [ψ, mem_coe.1 hj]),
        aeval_X_eq_map,
        aeval_congr_of_mem_supported (hq i) (g₂ := fun j => C (b j)) (fun j hj => by
          simp only [ψ, b, show j ∉ Y from hj, ↓reduceIte, map_add]
          split_ifs <;> simp),
        ← show C (aeval b (q i)) = aeval (fun j => C (b j)) (q i) from by
          simpa [algebraMap_eq] using DFunLike.congr_fun
            (comp_aeval (R := F) (f := b) (IsScalarTower.toAlgHom F R (MvPolynomial σ R))) (q i)]
  have hcoef (T : Y.powerset) :
      ∑ i, aeval b (q i) * algebraMap F R ((p i).coeff (ind (Y \ T))) =
        G.coeff m₀ * ∏ j ∈ (T : Finset σ), (-γ j) := by
    have hsupp : (ind (Y \ (T : Finset σ))).support ⊆ Y := fun j hj =>
      (by simpa [Finsupp.mem_support_iff, hind] using hj : j ∈ Y ∧ j ∉ (T : Finset σ)).1
    have h := congrArg (fun P => P.coeff (ind (Y \ (T : Finset σ)))) hkey
    have hY := coeff_prod_X_add_C_pow Y (fun j => -γ j) (fun _ => 1) (ind (Y \ (T : Finset σ)))
    simp only [coeff_sum, coeff_C_mul, coeff_map, pow_one, ite_eq_left hsupp] at h hY
    rw [h, hY]
    exact congrArg _ ((prod_subset (mem_powerset.1 T.property) fun j hjY hjT => by
      simp [hind, hjY, hjT]).symm.trans (prod_congr rfl fun j hj => by simp [hind, hj]))
  -- a nonzero functional on the multilinear monomials in `Y` that kills every `p i`
  let Λ : (Y.powerset → F) →ₗ[F] (Fin w → F) := LinearMap.pi fun i =>
    ∑ T : Y.powerset, (p i).coeff (ind (Y \ (T : Finset σ))) • LinearMap.proj T
  obtain ⟨c, hc0, hc⟩ := LinearMap.exists_ne_zero_map_eq_zero_of_card_lt Λ
    (by rwa [Fintype.card_coe, Fintype.card_fin, card_powerset, hYk])
  let d : Finset σ → F := fun T => if h : T ∈ Y.powerset then (-1 : F) ^ T.card * c ⟨T, h⟩ else 0
  suffices hsum : ∑ T ∈ Y.powerset, d T • ∏ j ∈ T, γ j = 0 from
    hc0 (funext fun T => by
      simpa [d, T.property, mem_powerset.1 T.property] using hγ Y hYk d hsum T T.property)
  refine (mul_eq_zero.1 ?_).resolve_left (mem_support_iff.1 hm₀)
  rw [← Finset.sum_coe_sort Y.powerset, mul_sum, sum_congr rfl fun (T : Y.powerset) _ => show
    G.coeff m₀ * (d T • ∏ j ∈ (T : Finset σ), γ j) =
      ∑ i, aeval b (q i) * algebraMap F R ((p i).coeff (ind (Y \ T)) * c T) by
    simp only [d, T.property, ↓reduceDIte, Algebra.smul_def, map_mul, map_pow, map_neg, map_one,
      ← mul_assoc, mul_right_comm _ _ (∏ j ∈ (T : Finset σ), γ j), ← Finset.prod_neg,
      ← hcoef T, sum_mul]]
  rw [sum_comm]
  exact sum_eq_zero fun i _ => by
    rw [← mul_sum, ← map_sum,
      show ∑ T : Y.powerset, (p i).coeff (ind (Y \ (T : Finset σ))) * c T = 0 from by
        simpa [Λ, LinearMap.sum_apply] using congrFun hc i, map_zero, mul_zero]

end Cslib.Circuits.Arithmetic

end

/-! ## Explicit concentrating shifts for any individual degree -/

public section

namespace Cslib.Circuits.Arithmetic

open Finset MvPolynomial
open Cslib.ForMathlib.Nat (eq_of_sum_mul_pow_eq)
open scoped Polynomial


section Specialization

variable {σ F A : Type*} [Field F] [CommRing A]

/-- If every monomial of the shift `H (X + γ)` contains the variable `j`, then the scaled
polynomial `H (γ ⊙ X)` vanishes at `X j = 1`. -/
private theorem aeval_update_aeval_C_mul_X_eq_zero [DecidableEq σ] {γ : σ → A}
    {H : MvPolynomial σ A} {j : σ} (hj : ∀ m ∈ (shift γ H).support, m j ≠ 0) :
    aeval (Function.update (X : σ → MvPolynomial σ A) j 1)
      (aeval (fun v => C (γ v) * X v) H) = 0 := by
  set g : σ → MvPolynomial σ A := fun v => if v = j then 0 else C (γ v) * X v - C (γ v)
  have h0 : aeval g (shift γ H) = 0 := by
    rw [aeval_def, eval₂_eq]
    exact sum_eq_zero fun m hm => mul_eq_zero_of_right _
      (prod_eq_zero (Finsupp.mem_support_iff.2 (hj m hm)) (by simp [g, hj m hm]))
  rw [← h0, shift, ← AlgHom.comp_apply, ← AlgHom.comp_apply, comp_aeval, comp_aeval]
  exact congrArg (fun f => aeval f H) (funext fun v => by by_cases hv : v = j <;> simp [g, hv])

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
  set H := ∑ l, C (ρ l) * map (algebraMap F A[X]) (p l)
  obtain ⟨m₀, hm₀, hmin⟩ := Finset.exists_min_image H.support
    (fun m => (H.coeff m).rootMultiplicity c) (support_nonempty.2 hH)
  set i := (H.coeff m₀).rootMultiplicity c
  obtain ⟨H', hH'⟩ : C ((Polynomial.X - Polynomial.C c) ^ i) ∣ H :=
    (C_dvd_iff_dvd_coeff _ _).2 fun m =>
      if hm : m ∈ H.support then
        (Polynomial.le_rootMultiplicity_iff (mem_support_iff.1 hm)).1 (hmin m hm)
      else by simp [notMem_support_iff.1 hm]
  refine ⟨i, H', hH', fun h0 => Nat.not_succ_le_self i
    ((Polynomial.le_rootMultiplicity_iff (mem_support_iff.1 hm₀)).2 <| by
      rw [hH', coeff_C_mul, pow_succ]
      exact mul_dvd_mul_left _ (Polynomial.dvd_iff_isRoot.2 <| by
        simpa [Polynomial.IsRoot.def, ← Polynomial.coe_evalRingHom, ← coeff_map] using
          congrArg (fun P => P.coeff m₀) h0)),
    MvPolynomial.ext _ _ fun m => ?_⟩
  have h := congrArg (fun r => (Polynomial.taylor c r).coeff i)
    (congrArg (fun P => P.coeff m) hH').symm
  simp only [H, coeff_sum, coeff_C_mul, coeff_map, Polynomial.algebraMap_apply,
    Polynomial.taylor_mul, Polynomial.taylor_pow, map_sub, Polynomial.taylor_X,
    Polynomial.taylor_C, add_sub_cancel_right, map_sum, Polynomial.finsetSum_coeff,
    Polynomial.coeff_mul_C] at h
  simp only [coeff_map, coeff_sum, coeff_C_mul, Polynomial.coe_evalRingHom, ← h,
    ← Polynomial.taylor_coeff_zero, ← Polynomial.coeff_X_pow_mul _ i 0, zero_add]

end Specialization

variable (F : Type*) [Field F] [CharZero F] {n k : ℕ}

/-- The point built from a family `P` of colourings `Fin n → Fin k` and a degree bound `δ`: its
`j`-th coordinate is `∑ₑ Lₑ(s) τ ^ (δ + 1) ^ hₑ(j)` in `F[τ][s]`, where `hₑ` runs over `P` in
lexicographic order (`Lex (Fin n → Fin k)`) and `Lₑ` is the Lagrange basis on the nodes `0, 1, …`.
Setting the seed `s` to the `e`-th node leaves `τ ^ (δ + 1) ^ hₑ(j)`. -/
noncomputable def seedPoint (δ : ℕ) (P : Finset (Fin n → Fin k)) (j : Fin n) : F[X][X] :=
  ∑ e : Fin P.card,
    (Lagrange.basis univ (fun e : Fin P.card => ((e : ℕ) : F)) e).map Polynomial.C *
      Polynomial.C (Polynomial.X ^ (δ + 1) ^
        (ofLex ((P.map toLex.toEmbedding).orderEmbOfFin (card_map _) e) j : ℕ))

variable {F}

omit [CharZero F] in
private theorem eval_C_seedPoint (δ : ℕ) (P : Finset (Fin n → Fin k)) (c : F) (j : Fin n) :
    (seedPoint F δ P j).eval (Polynomial.C c) = ∑ e : Fin P.card,
      Polynomial.C ((Lagrange.basis univ (fun e : Fin P.card => ((e : ℕ) : F)) e).eval c) *
        Polynomial.X ^ (δ + 1) ^
          (ofLex ((P.map toLex.toEmbedding).orderEmbOfFin (card_map _) e) j : ℕ) := by
  simp only [seedPoint, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_map,
    Polynomial.eval₂_at_apply, Polynomial.eval_C]

omit [CharZero F] in
/-- Explicit evaluation of `seedPoint F δ P j` at `(s, τ)` using the lexicographically increasing
enumeration of `P`. -/
theorem eval_eval_C_seedPoint (δ : ℕ) (P : Finset (Fin n → Fin k)) (s τ : F) (j : Fin n) :
    ((seedPoint F δ P j).eval (Polynomial.C s)).eval τ =
      ∑ e : Fin P.card,
        (∏ e' ∈ univ.erase e, (s - ((e' : ℕ) : F)) / (((e : ℕ) : F) - ((e' : ℕ) : F))) *
          τ ^ (δ + 1) ^
            (ofLex ((P.map toLex.toEmbedding).orderEmbOfFin (card_map _) e) j : ℕ) := by
  rw [eval_C_seedPoint]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X_pow, Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_X, inv_mul_eq_div]

private theorem eval_node_seedPoint (δ : ℕ) (P : Finset (Fin n → Fin k)) (e₀ : Fin P.card)
    (j : Fin n) : (seedPoint F δ P j).eval (Polynomial.C ((e₀ : ℕ) : F)) =
      Polynomial.X ^ (δ + 1) ^
        (ofLex ((P.map toLex.toEmbedding).orderEmbOfFin (card_map _) e₀) j : ℕ) := by
  classical
  rw [eval_C_seedPoint, Finset.sum_eq_single e₀ (fun e _ he => by
      rw [Lagrange.eval_basis_of_ne (v := fun e : Fin P.card => ((e : ℕ) : F)) he (mem_univ _),
        map_zero, zero_mul]) (by simp),
    Lagrange.eval_basis_self (v := fun e : Fin P.card => ((e : ℕ) : F))
      (Nat.cast_injective.comp Fin.val_injective).injOn (mem_univ _), map_one, one_mul]

private theorem natDegree_seedPoint_le (δ : ℕ) (P : Finset (Fin n → Fin k)) (j : Fin n) :
    (seedPoint F δ P j).natDegree ≤ P.card := by
  classical
  have (e : Fin P.card) :=
    Lagrange.natDegree_basis (v := fun e : Fin P.card => ((e : ℕ) : F))
      (Nat.cast_injective.comp Fin.val_injective).injOn (mem_univ e)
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
  by_contra! hcon
  obtain ⟨h, hhP, hinj⟩ := hP Y hY
  obtain ⟨e₀, he₀⟩ : toLex h ∈
      Set.range ((P.map toLex.toEmbedding).orderEmbOfFin (card_map _)) := by
    rw [range_orderEmbOfFin, mem_coe]
    exact mem_map_of_mem _ hhP
  set γ := seedPoint F δ P
  set H : MvPolynomial (Fin n) F[X][X] := ∑ i, C (ρ i) * map (algebraMap F F[X][X]) (p i)
  rw [show ∑ i, C (ρ i) * shift γ (p i) = shift γ H by
    simp [H, shift, aeval_map_algebraMap]] at hS hdeg hcon
  obtain ⟨i₀, H', hHH', hne, hform⟩ := exists_eq_C_pow_mul (Polynomial.C ((e₀ : ℕ) : F)) p ρ
    fun h0 => hS (by rw [show H = 0 from h0, map_zero])
  refine hne (hform ▸ eq_zero_of_scale_X_pow_vanishing (δ := δ)
    (E := fun v => (δ + 1) ^ (h v : ℕ)) hY hw ?_ hp _ ?_ ?_)
  · -- the weights separate the monomials in `Y` of individual degree at most `δ`
    rintro b ⟨hbY, hbδ⟩ b' ⟨hbY', hbδ'⟩ hbb'
    refine Finsupp.ext fun j => if hj : j ∈ Y then
      eq_of_sum_mul_pow_eq (fun a ha a' ha' h => hinj ha ha' (Fin.val_injective h))
        (fun _ _ => Nat.lt_succ_of_le (hbδ _)) (fun _ _ => Nat.lt_succ_of_le (hbδ' _)) hbb' j hj
      else (Finsupp.notMem_support_iff.1 fun h => hj (hbY h)).trans
        (Finsupp.notMem_support_iff.1 fun h => hj (hbY' h)).symm
  · -- the individual degree does not grow
    intro j
    refine hform ▸ degreeOf_le_iff.2 fun m hm => (monomial_le_degreeOf (f := H) j <| by
      rw [mem_support_iff, show H = _ from hHH', coeff_C_mul]
      exact mul_ne_zero (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _))
        (mem_support_iff.1 (support_map_subset _ _ hm))).trans <|
      shift_neg_shift γ H ▸ (degreeOf_shift_le _ _ j).trans (hdeg j)
  · -- the scaled polynomial vanishes at `X j = 1`
    intro j hj
    have h3 := congrArg (map (Polynomial.evalRingHom (Polynomial.C ((e₀ : ℕ) : F)))) <|
      (mul_eq_zero.1 <| by
        simpa only [show H = _ from hHH', map_mul, aeval_C, algebraMap_eq] using
          aeval_update_aeval_C_mul_X_eq_zero (γ := γ) (H := H) (j := j)
            fun m hm => hcon m hm j hj).resolve_left
        (C_ne_zero.2 (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)))
    rw [map_zero, map_aeval_eq_aeval_map_map, map_aeval_eq_aeval_map_map, hform] at h3
    convert h3 using 2
    · exact congrArg aeval (funext fun v => by
        by_cases hv : v = j <;> simp [hv, Function.update_of_ne])
    · exact congrArg (fun f => aeval f _) (funext fun v => by
        simp only [map_mul, map_C, map_X, Polynomial.coe_evalRingHom, γ, eval_node_seedPoint, he₀,
          ofLex_toLex])

private theorem exists_eval_natCast_ne_zero {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    {q : A[X]} (hq : q ≠ 0) {N : ℕ} (hN : q.natDegree ≤ N) :
    ∃ x ∈ range (N + 1), q.eval (x : A) ≠ 0 := by
  classical
  by_contra! hcon
  exact hq (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' q
    ((range (N + 1)).image Nat.cast) (by simpa using hcon) <| by
      rw [card_image_of_injective _ Nat.cast_injective, card_range]
      exact Nat.lt_succ_of_le hN)

variable (F) in
open scoped Classical in
/-- The values of the seed point on a grid: an explicit set of shifts of size at most
`(n * δ * P.card + 1) * (n * δ * (δ + 1) ^ k + 1)`. -/
noncomputable def boundedDegreeShifts (δ : ℕ) (P : Finset (Fin n → Fin k)) : Finset (Fin n → F) :=
  (range (n * δ * P.card + 1) ×ˢ range (n * δ * (δ + 1) ^ k + 1)).image fun x j =>
    ((seedPoint F δ P j).eval (Polynomial.C (x.1 : F))).eval (x.2 : F)

omit [CharZero F] in
/-- Exact membership characterization of `boundedDegreeShifts F δ P`. -/
theorem mem_boundedDegreeShifts {δ : ℕ} {P : Finset (Fin n → Fin k)} {a : Fin n → F} :
    a ∈ boundedDegreeShifts F δ P ↔
      ∃ s ≤ n * δ * P.card, ∃ τ ≤ n * δ * (δ + 1) ^ k,
        a = fun j => ((seedPoint F δ P j).eval (Polynomial.C (s : F))).eval (τ : F) := by
  classical
  constructor
  · intro ha
    obtain ⟨⟨s, τ⟩, hst, rfl⟩ := mem_image.1 ha
    obtain ⟨hs, hτ⟩ := mem_product.1 hst
    exact ⟨s, Nat.lt_succ_iff.1 (mem_range.1 hs), τ, Nat.lt_succ_iff.1 (mem_range.1 hτ), rfl⟩
  · rintro ⟨s, hs, τ, hτ, rfl⟩
    exact mem_image.2 ⟨(s, τ), mem_product.2
      ⟨mem_range.2 (Nat.lt_succ_of_le hs), mem_range.2 (Nat.lt_succ_of_le hτ)⟩, rfl⟩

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
    simpa [Polynomial.C_eq_natCast] using (congrArg (fun q => q.coeff m) (map_shift
      ((Polynomial.aeval (Polynomial.C (s₀ : F)) : F[X][X] →ₐ[F[X]] F[X]).restrictScalars F)
      (seedPoint F δ P) f)).symm ▸ hs
  obtain ⟨τ₀, hτ₀, hτ⟩ := exists_eval_natCast_ne_zero h1 (N := n * δ * (δ + 1) ^ k)
    ((natDegree_coeff_shift_le _ f (natDegree_eval_C_seedPoint_le δ P _) m).trans
      (Nat.mul_le_mul_right _ ht))
  exact ⟨_, mem_image.2 ⟨(s₀, τ₀), mem_product.2 ⟨hs₀, hτ₀⟩, rfl⟩, m, mem_support_iff.2 <| by
    simpa using (congrArg (fun q => q.coeff m) (map_shift (Polynomial.aeval (τ₀ : F) : F[X] →ₐ[F] F)
      (fun j => (seedPoint F δ P j).eval (Polynomial.C (s₀ : F))) f)).symm ▸ hτ, hmk⟩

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
/-- `concentratingShifts F P` is the degree-one case `boundedDegreeShifts F 1 P`. -/
theorem concentratingShifts_eq (P : Finset (Fin n → Fin k)) :
    concentratingShifts F P = boundedDegreeShifts F 1 P := by rfl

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

private example :
    let h₀ : Fin 2 → Fin 2 := ![0, 1]
    let h₁ : Fin 2 → Fin 2 := ![1, 0]
    let P : Finset (Fin 2 → Fin 2) := {h₀, h₁}
    ((seedPoint ℚ 1 P 0).eval (Polynomial.C 2)).eval 3 = 15 ∧
      ((seedPoint ℚ 1 P 1).eval (Polynomial.C 2)).eval 3 = -3 := by
  intro h₀ h₁ P
  have hcard : P.card = 2 := by decide
  let f : Fin P.card → Lex (Fin 2 → Fin 2) := fun e => if e.val = 0 then toLex h₀ else toLex h₁
  have hf : f = (P.map toLex.toEmbedding).orderEmbOfFin (card_map _) := by
    refine orderEmbOfFin_unique (card_map _) (fun e => ?_) (fun a b hab => ?_)
    · dsimp only [f]
      split_ifs
      · exact mem_map_of_mem _ (by simp [P])
      · exact mem_map_of_mem _ (by simp [P])
    · have ha : a.val = 0 := by omega
      have hb : b.val ≠ 0 := by omega
      dsimp only [f]
      rw [ite_eq_left ha, ite_eq_right hb]
      exact ⟨0, fun j hj => absurd hj (Nat.not_lt_zero _), by decide⟩
  have hsum (j : Fin 2) :
      ((seedPoint ℚ 1 P j).eval (Polynomial.C 2)).eval 3 =
        ∑ e : Fin 2,
          (∏ e' ∈ univ.erase e, ((2 : ℚ) - (e' : ℕ)) / ((e : ℕ) - (e' : ℕ))) *
            (3 : ℚ) ^ 2 ^ ((if e.val = 0 then h₀ else h₁) j : ℕ) := by
    rw [eval_eval_C_seedPoint, ← hf]
    refine Fintype.sum_equiv (finCongr hcard) _ _ fun e => ?_
    congr 1
  have he0 : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have he1 : (univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [hsum 0, hsum 1, Fin.sum_univ_two, Fin.sum_univ_two, he0, he1]
  norm_num [h₀, h₁]

end Cslib.Circuits.Arithmetic

end
